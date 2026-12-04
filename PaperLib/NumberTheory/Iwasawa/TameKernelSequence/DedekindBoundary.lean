module

public import PaperLib.AlgebraicGeometry.Motives.MilnorKTheory
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import TauCeti.RingTheory.DedekindDomain.LocalizationAtPrime

import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.DedekindDomain.SInteger.Unit

/-!
# Dedekind Height-One Tame Residue Maps and the Tame Kernel Localization Sequence

Let $R$ be a Dedekind domain with fraction field $F$, and let $\mathrm{Spec}^{(1)}(R)$ denote the
height-one prime spectrum `IsDedekindDomain.HeightOneSpectrum R`. Following Milnor (1971),
Bass--Tate (1973, LNM 342), and Quillen (1973, LNM 341), for every height-one prime
$v \in \mathrm{Spec}^{(1)}(R)$ the localization $R_v = R_{\mathfrak{p}_v}$ is a discrete valuation
ring inside $F$ with fraction field $F$ and residue field $\kappa(v)$. We construct the local tame
residue homomorphisms $\partial_v : K_2^{\mathrm{M}}(F) \to \mathrm{Add}(\kappa(v)^\times)$, prove
surjectivity, $S$-unit vanishing, and finite support across $\mathrm{Spec}^{(1)}(R)$, assemble the
global and $S$-restricted direct-sum tame boundary homomorphisms, define the integral tame kernel
$K_2^{\mathrm{tame}}(R)$ and $S$-tame kernels $K_2^{\mathrm{tame}}(R_S)$, prove directed exhaustion
over finite sets of primes and exactness of the Bass--Tate localization sequence for $S \subseteq T$
and $S \cup \{v_0\}$, and exhibit concrete arithmetic witnesses over $(\mathbb{Z}, \mathbb{Q})$.

## Main declarations

- `KTheory.DedekindBoundary.milnorKGroupTwo_hom_ext`,
  `KTheory.DedekindBoundary.addSubgroup_eq_top_of_milnorSymbolTwo_mem`: pure-symbol extensionality
  and generation of $K_2^{\mathrm{M}}(F)$.
- `KTheory.DedekindBoundary.heightOneTameHom`,
  `KTheory.DedekindBoundary.heightOneTameHom_milnorSymbolTwo`,
  `KTheory.DedekindBoundary.heightOneTameHom_surjective`,
  `KTheory.DedekindBoundary.exists_localizationUnit_iff_valuation_eq_one`,
  `KTheory.DedekindBoundary.heightOneTameHom_eq_zero_of_mem_unit`: local height-one tame residue
  homomorphisms, surjectivity, and local/$S$-unit vanishing.
- `KTheory.DedekindBoundary.finite_valuation_ne_one`,
  `KTheory.DedekindBoundary.finite_support_heightOneTameHom`: finiteness of ramified height-one
  places for elements of $F^\times$ and classes in $K_2^{\mathrm{M}}(F)$.
- `KTheory.DedekindBoundary.globalTameBoundary`, `KTheory.DedekindBoundary.sTameBoundary`,
  `KTheory.DedekindBoundary.tameKernel`, `KTheory.DedekindBoundary.integralTameKernel`,
  `KTheory.DedekindBoundary.mem_tameKernel_iff`, `KTheory.DedekindBoundary.tameKernel_mono`,
  `KTheory.DedekindBoundary.iSup_finset_tameKernel`: global and $S$-restricted direct-sum tame
  boundary homomorphisms, tame kernels, lattice monotonicity, and directed finite-set exhaustion.
- `KTheory.DedekindBoundary.milnorSymbolTwo_mem_tameKernel_of_mem_unit`,
  `KTheory.DedekindBoundary.tameLocalizationBoundary`,
  `KTheory.DedekindBoundary.singlePrimeLocalizationBoundary`,
  `KTheory.DedekindBoundary.ker_tameLocalizationBoundary`,
  `KTheory.DedekindBoundary.range_inclusion_eq_ker_tameLocalizationBoundary`,
  `KTheory.DedekindBoundary.ker_singlePrimeLocalizationBoundary`: $S$-unit Steinberg symbols and
  exactness of the general and single-prime tame localization sequences.
- `KTheory.DedekindBoundary.milnorSymbolTwo_rat_neg_one_mem_integralTameKernel`,
  `KTheory.DedekindBoundary.milnorSymbolTwo_rat_neg_one_ne_zero`,
  `KTheory.DedekindBoundary.instNontrivialIntegralTameKernelIntRat`,
  `KTheory.DedekindBoundary.intHeightOneThree`,
  `KTheory.DedekindBoundary.milnorSymbolTwo_rat_two_three_notMem_integralTameKernel`,
  `KTheory.DedekindBoundary.milnorSymbolTwo_rat_two_three_mem_tameKernel_three`,
  `KTheory.DedekindBoundary.integralTameKernel_int_rat_lt_tameKernel_three`: nontriviality of
  $K_2^{\mathrm{tame}}(\mathbb{Z})$ and strictness $K_2^{\mathrm{tame}}(\mathbb{Z}) \subsetneq
  K_2^{\mathrm{tame}}(\mathbb{Z}_{\{v_3\}})$ witnessed by $\{-1, -1\}$ and $\{2, 3\}$.
-/

public section

open scoped DirectSum

namespace PaperLib.NumberTheory.Iwasawa.TameKernelSequence.DedekindBoundary

/-! ### Pure-Symbol Extensionality and Generation of $K_2^{\mathrm{M}}(F)$ -/

section PureSymbolGeneration

variable {F : Type*} [Field F]

private def addToAddMulEquiv (B : Type*) [AddCommGroup B] : B ≃+ Additive (Multiplicative B) where
  toFun b := Additive.ofMul (Multiplicative.ofAdd b)
  invFun x := Multiplicative.toAdd (Additive.toMul x)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Over any field $F$ and additive commutative group $B$, two additive homomorphisms
$f, g : K_2^{\mathrm{M}}(F) \to B$ agreeing on every pure symbol $\{a, b\}$ are equal. -/
theorem milnorKGroupTwo_hom_ext {B : Type*} [AddCommGroup B]
    {f g : TauCeti.MilnorKGroup F 2 →+ B}
    (h : ∀ a b : Fˣ, f (TauCeti.milnorSymbolTwo F a b) = g (TauCeti.milnorSymbolTwo F a b)) :
    f = g := by
  let e := addToAddMulEquiv B
  have hcomp : e.toAddMonoidHom.comp f = e.toAddMonoidHom.comp g := by
    apply (TauCeti.milnorKTwoHomEquiv F (Multiplicative B)).injective
    ext a b
    simp only [TauCeti.milnorKTwoHomEquiv_apply, AddMonoidHom.comp_apply]
    rw [h a b]
  ext x
  exact e.injective (DFunLike.congr_fun hcomp x)

/-- Over any field $F$, any additive subgroup $H \le K_2^{\mathrm{M}}(F)$ containing all pure
Steinberg symbols $\{a, b\}$ for $a, b \in F^\times$ equals the whole group
$K_2^{\mathrm{M}}(F)$. -/
theorem addSubgroup_eq_top_of_milnorSymbolTwo_mem
    (H : AddSubgroup (TauCeti.MilnorKGroup F 2))
    (hH : ∀ a b : Fˣ, TauCeti.milnorSymbolTwo F a b ∈ H) :
    H = ⊤ := by
  let q : TauCeti.MilnorKGroup F 2 →+ TauCeti.MilnorKGroup F 2 ⧸ H := QuotientAddGroup.mk' H
  have hq : q = 0 := by
    refine milnorKGroupTwo_hom_ext fun a b ↦ ?_
    rw [AddMonoidHom.zero_apply]
    exact (QuotientAddGroup.eq_zero_iff (TauCeti.milnorSymbolTwo F a b)).mpr (hH a b)
  rw [AddSubgroup.eq_top_iff']
  intro x
  have hx : q x = 0 := by
    rw [hq, AddMonoidHom.zero_apply]
  exact (QuotientAddGroup.eq_zero_iff x).mp hx

end PureSymbolGeneration

/-! ### Finite-Support Direct-Sum Assembly -/

section DirectSumHelper

/-- Assembles a family of additive homomorphisms $\varphi_i : A \to \beta_i$ whose pointwise
support $\{i \mid \varphi_i(x) \neq 0\}$ is finite for every $x \in A$ into a single additive
homomorphism $A \to \bigoplus_i \beta_i$. -/
@[expose]
noncomputable def directSumOfFiniteSupport (ι A : Type*) (β : ι → Type*)
    [AddCommGroup A] [∀ i, AddCommGroup (β i)] (φ : ∀ i, A →+ β i)
    (hfin : ∀ x : A, {i : ι | φ i x ≠ 0}.Finite) :
    A →+ ⨁ i, β i :=
  let : DecidableEq ι := Classical.decEq ι
  AddMonoidHom.mk' (fun x ↦ DirectSum.mk β (hfin x).toFinset (fun i ↦ φ i.1 x)) (by
    intro x y
    ext i
    rw [DirectSum.add_apply]
    have eval_eq : ∀ z : A, DirectSum.mk β (hfin z).toFinset (fun j ↦ φ j.1 z) i = φ i z := by
      intro z
      by_cases hi : i ∈ (hfin z).toFinset
      · exact DirectSum.mk_apply_of_mem hi
      · rw [DirectSum.mk_apply_of_notMem hi]
        symm
        by_contra hne
        exact hi ((hfin z).mem_toFinset.mpr hne)
    rw [eval_eq (x + y), eval_eq x, eval_eq y, map_add])

/-- Coordinate evaluation of `directSumOfFiniteSupport` at index $i$. -/
@[simp, grind =]
theorem directSumOfFiniteSupport_apply (ι A : Type*) (β : ι → Type*)
    [AddCommGroup A] [∀ i, AddCommGroup (β i)] (φ : ∀ i, A →+ β i)
    (hfin : ∀ x : A, {i : ι | φ i x ≠ 0}.Finite) (x : A) (i : ι) :
    directSumOfFiniteSupport ι A β φ hfin x i = φ i x := by
  let : DecidableEq ι := Classical.decEq ι
  change (DirectSum.mk β (hfin x).toFinset (fun j ↦ φ j.1 x)) i = φ i x
  by_cases hi : i ∈ (hfin x).toFinset
  · exact DirectSum.mk_apply_of_mem hi
  · rw [DirectSum.mk_apply_of_notMem hi]
    symm
    by_contra hne
    exact hi ((hfin x).mem_toFinset.mpr hne)

end DirectSumHelper

/-! ### Height-One Localization Tame Homomorphism and Local/$S$-Unit Vanishing -/

section DedekindTameBoundary

variable (R : Type*) [CommRing R] [IsDedekindDomain R]
  (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]

/-- The **height-one tame residue homomorphism**
$\partial_v : K_2^{\mathrm{M}}(F) \to \mathrm{Add}(\kappa(v)^\times)$ attached to a height-one
prime $v \in \mathrm{Spec}^{(1)}(R)$ of a Dedekind domain $R$ with fraction field $F$. -/
@[expose]
noncomputable def heightOneTameHom (v : IsDedekindDomain.HeightOneSpectrum R) :
    TauCeti.MilnorKGroup F 2 →+
      Additive (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))ˣ :=
  TauCeti.milnorKTameHom (Localization.AtPrime v.asIdeal) F

/-- Explicit unfolding of `heightOneTameHom` via
`TauCeti.milnorKTameHom` on `Localization.AtPrime v.asIdeal`. -/
theorem heightOneTameHom_def (v : IsDedekindDomain.HeightOneSpectrum R) :
    heightOneTameHom R F v = TauCeti.milnorKTameHom (Localization.AtPrime v.asIdeal) F :=
  rfl

/-- Evaluation of `heightOneTameHom` on a pure degree-$2$ Milnor symbol
$\{a, b\} \in K_2^{\mathrm{M}}(F)$. -/
@[simp, grind =]
theorem heightOneTameHom_milnorSymbolTwo (v : IsDedekindDomain.HeightOneSpectrum R)
    (a b : Fˣ) :
    heightOneTameHom R F v (TauCeti.milnorSymbolTwo F a b) =
      Additive.ofMul (TauCeti.tameSymbol (Localization.AtPrime v.asIdeal) F a b) :=
  TauCeti.milnorKTameHom_milnorSymbolTwo (Localization.AtPrime v.asIdeal) F a b

/-- For every height-one prime $v \in \mathrm{Spec}^{(1)}(R)$, composing `heightOneTameHom` with
pure Milnor symbols yields a Steinberg symbol into $\kappa(v)^\times$. -/
theorem isSteinbergSymbol_heightOneTameHom (v : IsDedekindDomain.HeightOneSpectrum R) :
    TauCeti.IsSteinbergSymbol (fun a b : Fˣ ↦
      Additive.toMul (heightOneTameHom R F v (TauCeti.milnorSymbolTwo F a b))) := by
  rw [← TauCeti.milnorKTwoHomEquiv_def F (heightOneTameHom R F v)]
  exact (TauCeti.milnorKTwoHomEquiv F _ (heightOneTameHom R F v)).2

/-- For every height-one prime $v \in \mathrm{Spec}^{(1)}(R)$ of a Dedekind domain $R$ with
fraction field $F$, the tame residue homomorphism $\partial_v$ is surjective onto
$\mathrm{Add}(\kappa(v)^\times)$. -/
theorem heightOneTameHom_surjective (v : IsDedekindDomain.HeightOneSpectrum R) :
    Function.Surjective (heightOneTameHom R F v) :=
  TauCeti.milnorKTameHom_surjective (Localization.AtPrime v.asIdeal) F

/-- At any height-one prime $v \in \mathrm{Spec}^{(1)}(R)$, `heightOneTameHom` vanishes on pairs of
units coming from the discrete valuation ring `Localization.AtPrime v.asIdeal`. -/
@[grind =]
theorem heightOneTameHom_units_map (v : IsDedekindDomain.HeightOneSpectrum R)
    (u w : (Localization.AtPrime v.asIdeal)ˣ) :
    heightOneTameHom R F v (TauCeti.milnorSymbolTwo F
      (Units.map (algebraMap (Localization.AtPrime v.asIdeal) F :
        Localization.AtPrime v.asIdeal →* F) u)
      (Units.map (algebraMap (Localization.AtPrime v.asIdeal) F :
        Localization.AtPrime v.asIdeal →* F) w)) = 0 := by
  rw [heightOneTameHom_milnorSymbolTwo, TauCeti.tameSymbol_units_map, ofMul_one]

/-- An element $a \in F^\times$ lifts to a unit of `Localization.AtPrime v.asIdeal` if and only if
its $v$-adic valuation equals $1$. -/
theorem exists_localizationUnit_iff_valuation_eq_one
    (v : IsDedekindDomain.HeightOneSpectrum R) (a : Fˣ) :
    (∃ u : (Localization.AtPrime v.asIdeal)ˣ,
      Units.map (algebraMap (Localization.AtPrime v.asIdeal) F :
        Localization.AtPrime v.asIdeal →* F) u = a) ↔
      v.valuation F (a : F) = 1 := by
  have hv := v.integers_valuation_of_isLocalizationAtPrime
    (Localization.AtPrime v.asIdeal) (K := F)
  constructor
  · rintro ⟨u, rfl⟩
    exact hv.valuation_unit u
  · intro ha
    have ha_le : v.valuation F (a : F) ≤ 1 := ha.le
    have hainv_le : v.valuation F ((a⁻¹ : Fˣ) : F) ≤ 1 := by
      rw [Units.val_inv_eq_inv_val, map_inv₀, ha, inv_one]
    obtain ⟨r, hr⟩ := hv.exists_of_le_one ha_le
    obtain ⟨s, hs⟩ := hv.exists_of_le_one hainv_le
    have hrs : r * s = 1 := by
      apply IsFractionRing.injective (Localization.AtPrime v.asIdeal) F
      rw [map_mul, map_one, hr, hs, Units.val_inv_eq_inv_val, mul_inv_cancel₀ a.ne_zero]
    have hsr : s * r = 1 := by
      rw [mul_comm, hrs]
    refine ⟨⟨r, s, hrs, hsr⟩, ?_⟩
    ext
    exact hr

/-- If $a, b \in F^\times$ both have $v$-adic valuation $1$ at $v \in \mathrm{Spec}^{(1)}(R)$, then
$\partial_v(\{a, b\}) = 0$. -/
theorem heightOneTameHom_eq_zero_of_valuation_eq_one
    (v : IsDedekindDomain.HeightOneSpectrum R) {a b : Fˣ}
    (ha : v.valuation F (a : F) = 1) (hb : v.valuation F (b : F) = 1) :
    heightOneTameHom R F v (TauCeti.milnorSymbolTwo F a b) = 0 := by
  obtain ⟨u, rfl⟩ := (exists_localizationUnit_iff_valuation_eq_one R F v a).mpr ha
  obtain ⟨w, rfl⟩ := (exists_localizationUnit_iff_valuation_eq_one R F v b).mpr hb
  exact heightOneTameHom_units_map R F v u w

/-- If $a, b \in F^\times$ are $S$-units (`a ∈ S.unit F`, `b ∈ S.unit F`) and $v \notin S$, then
$\partial_v(\{a, b\}) = 0$. -/
theorem heightOneTameHom_eq_zero_of_mem_unit
    {S : Set (IsDedekindDomain.HeightOneSpectrum R)} {a b : Fˣ}
    (ha : a ∈ S.unit F) (hb : b ∈ S.unit F)
    {v : IsDedekindDomain.HeightOneSpectrum R} (hv : v ∉ S) :
    heightOneTameHom R F v (TauCeti.milnorSymbolTwo F a b) = 0 :=
  heightOneTameHom_eq_zero_of_valuation_eq_one R F v
    ((Set.mem_unit_iff S F).mp ha v hv)
    ((Set.mem_unit_iff S F).mp hb v hv)

/-- For any global units $u, w \in R^\times$ of a Dedekind domain $R$ and any height-one prime
$v \in \mathrm{Spec}^{(1)}(R)$, the local tame homomorphism vanishes on
$\{\iota^\times(u), \iota^\times(w)\}$. -/
@[grind =]
theorem heightOneTameHom_algebraMap_units
    (v : IsDedekindDomain.HeightOneSpectrum R) (u w : Rˣ) :
    heightOneTameHom R F v (TauCeti.milnorSymbolTwo F
      (Units.map (algebraMap R F : R →* F) u)
      (Units.map (algebraMap R F : R →* F) w)) = 0 := by
  let uLoc : (Localization.AtPrime v.asIdeal)ˣ :=
    Units.map (algebraMap R (Localization.AtPrime v.asIdeal) :
      R →* Localization.AtPrime v.asIdeal) u
  let wLoc : (Localization.AtPrime v.asIdeal)ˣ :=
    Units.map (algebraMap R (Localization.AtPrime v.asIdeal) :
      R →* Localization.AtPrime v.asIdeal) w
  have hu : Units.map (algebraMap (Localization.AtPrime v.asIdeal) F :
      Localization.AtPrime v.asIdeal →* F) uLoc =
      Units.map (algebraMap R F : R →* F) u := by
    ext
    exact (IsScalarTower.algebraMap_apply R (Localization.AtPrime v.asIdeal) F (u : R)).symm
  have hw : Units.map (algebraMap (Localization.AtPrime v.asIdeal) F :
      Localization.AtPrime v.asIdeal →* F) wLoc =
      Units.map (algebraMap R F : R →* F) w := by
    ext
    exact (IsScalarTower.algebraMap_apply R (Localization.AtPrime v.asIdeal) F (w : R)).symm
  rw [← hu, ← hw]
  exact heightOneTameHom_units_map R F v uLoc wLoc

/-! ### Finite Support Across `HeightOneSpectrum R` -/

private lemma finite_valuation_algebraMap_ne_one {r : R} (hr : r ≠ 0) :
    {v : IsDedekindDomain.HeightOneSpectrum R |
      v.valuation F (algebraMap R F r) ≠ 1}.Finite := by
  have hI : Ideal.span ({r} : Set R) ≠ 0 := by
    rwa [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
  refine (Ideal.finite_factors hI).subset ?_
  intro v hv
  have hmem : r ∈ v.asIdeal := by
    by_contra hnot
    exact hv ((v.valuation_eq_one_iff_notMem (K := F)).mpr hnot)
  rw [Set.mem_ofPred_eq, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact hmem

/-- For every nonzero element $a \in F^\times$ of the fraction field of a Dedekind domain $R$, only
finitely many height-one primes $v \in \mathrm{Spec}^{(1)}(R)$ satisfy $|a|_v \neq 1$. -/
theorem finite_valuation_ne_one (a : Fˣ) :
    {v : IsDedekindDomain.HeightOneSpectrum R | v.valuation F (a : F) ≠ 1}.Finite := by
  obtain ⟨r, s, hs, ha_eq⟩ := IsFractionRing.div_surjective (A := R) (a : F)
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hr0 : r ≠ 0 := by
    intro hr
    apply a.ne_zero
    rw [← ha_eq, hr, map_zero, zero_div]
  refine ((finite_valuation_algebraMap_ne_one R F hr0).union
    (finite_valuation_algebraMap_ne_one R F hs0)).subset ?_
  intro v hv
  by_contra hnot
  have hvr : v.valuation F (algebraMap R F r) = 1 := by
    by_contra hne
    exact hnot (Or.inl hne)
  have hvs : v.valuation F (algebraMap R F s) = 1 := by
    by_contra hne
    exact hnot (Or.inr hne)
  apply hv
  rw [← ha_eq, map_div₀, hvr, hvs, div_one]

/-- **Finite Support of Height-One Tame Residue Maps**: for every class $x \in K_2^{\mathrm{M}}(F)$
over the fraction field $F$ of a Dedekind domain $R$, only finitely many height-one primes
$v \in \mathrm{Spec}^{(1)}(R)$ have $\partial_v(x) \neq 0$. -/
theorem finite_support_heightOneTameHom (x : TauCeti.MilnorKGroup F 2) :
    {v : IsDedekindDomain.HeightOneSpectrum R | heightOneTameHom R F v x ≠ 0}.Finite := by
  let H : AddSubgroup (TauCeti.MilnorKGroup F 2) :=
    { carrier := {z | {v : IsDedekindDomain.HeightOneSpectrum R |
        heightOneTameHom R F v z ≠ 0}.Finite}
      zero_mem' := by
        simp
      add_mem' := by
        intro y z hy hz
        refine (hy.union hz).subset ?_
        intro v hv
        by_contra hnot
        have hvy : heightOneTameHom R F v y = 0 := by
          by_contra hne
          exact hnot (Or.inl hne)
        have hvz : heightOneTameHom R F v z = 0 := by
          by_contra hne
          exact hnot (Or.inr hne)
        apply hv
        rw [map_add, hvy, hvz, add_zero]
      neg_mem' := by
        intro y hy
        refine hy.subset ?_
        intro v hv hvy
        apply hv
        rw [map_neg, hvy, neg_zero] }
  have htop : H = ⊤ := by
    refine addSubgroup_eq_top_of_milnorSymbolTwo_mem H fun a b ↦ ?_
    refine ((finite_valuation_ne_one R F a).union (finite_valuation_ne_one R F b)).subset ?_
    intro v hv
    by_contra hnot
    have hva : v.valuation F (a : F) = 1 := by
      by_contra hne
      exact hnot (Or.inl hne)
    have hvb : v.valuation F (b : F) = 1 := by
      by_contra hne
      exact hnot (Or.inr hne)
    exact hv (heightOneTameHom_eq_zero_of_valuation_eq_one R F v hva hvb)
  have hx : x ∈ H := by
    rw [htop]
    trivial
  exact hx

/-! ### Global and $S$-Restricted Direct-Sum Tame Boundary Maps and Tame Kernels -/

/-- The **global tame boundary homomorphism**
$\partial_R : K_2^{\mathrm{M}}(F) \to \bigoplus_{v \in \mathrm{Spec}^{(1)}(R)}
\mathrm{Add}(\kappa(v)^\times)$ assembling all height-one tame residue maps of $R$. -/
@[expose]
noncomputable def globalTameBoundary :
    TauCeti.MilnorKGroup F 2 →+
      ⨁ v : IsDedekindDomain.HeightOneSpectrum R,
        Additive (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))ˣ :=
  directSumOfFiniteSupport
    (IsDedekindDomain.HeightOneSpectrum R)
    (TauCeti.MilnorKGroup F 2)
    (fun v ↦ Additive (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))ˣ)
    (fun v ↦ heightOneTameHom R F v)
    (finite_support_heightOneTameHom R F)

/-- Coordinate evaluation of `globalTameBoundary` at a height-one prime
$v \in \mathrm{Spec}^{(1)}(R)$. -/
@[simp, grind =]
theorem globalTameBoundary_apply (x : TauCeti.MilnorKGroup F 2)
    (v : IsDedekindDomain.HeightOneSpectrum R) :
    globalTameBoundary R F x v = heightOneTameHom R F v x :=
  directSumOfFiniteSupport_apply
    (IsDedekindDomain.HeightOneSpectrum R)
    (TauCeti.MilnorKGroup F 2)
    (fun w ↦ Additive (IsLocalRing.ResidueField (Localization.AtPrime w.asIdeal))ˣ)
    (fun w ↦ heightOneTameHom R F w)
    (finite_support_heightOneTameHom R F) x v

/-- The **$S$-restricted tame boundary homomorphism**
$\partial_{R, S} : K_2^{\mathrm{M}}(F) \to \bigoplus_{v \notin S} \mathrm{Add}(\kappa(v)^\times)$
assembling the height-one tame residue maps at primes outside $S$. -/
@[expose]
noncomputable def sTameBoundary (S : Set (IsDedekindDomain.HeightOneSpectrum R)) :
    TauCeti.MilnorKGroup F 2 →+
      ⨁ v : {v : IsDedekindDomain.HeightOneSpectrum R // v ∉ S},
        Additive (IsLocalRing.ResidueField (Localization.AtPrime v.1.asIdeal))ˣ :=
  directSumOfFiniteSupport
    {v : IsDedekindDomain.HeightOneSpectrum R // v ∉ S}
    (TauCeti.MilnorKGroup F 2)
    (fun v ↦ Additive (IsLocalRing.ResidueField (Localization.AtPrime v.1.asIdeal))ˣ)
    (fun v ↦ heightOneTameHom R F v.1)
    (fun x ↦ ((finite_support_heightOneTameHom R F x).preimage
      Subtype.val_injective.injOn).subset (fun _ h ↦ h))

/-- Coordinate evaluation of `sTameBoundary` at a prime $v \notin S$. -/
@[simp, grind =]
theorem sTameBoundary_apply (S : Set (IsDedekindDomain.HeightOneSpectrum R))
    (x : TauCeti.MilnorKGroup F 2)
    (v : {v : IsDedekindDomain.HeightOneSpectrum R // v ∉ S}) :
    sTameBoundary R F S x v = heightOneTameHom R F v.1 x :=
  directSumOfFiniteSupport_apply
    {v : IsDedekindDomain.HeightOneSpectrum R // v ∉ S}
    (TauCeti.MilnorKGroup F 2)
    (fun w ↦ Additive (IsLocalRing.ResidueField (Localization.AtPrime w.1.asIdeal))ˣ)
    (fun w ↦ heightOneTameHom R F w.1)
    (fun z ↦ ((finite_support_heightOneTameHom R F z).preimage
      Subtype.val_injective.injOn).subset (fun _ h ↦ h)) x v

/-- The **$S$-tame kernel** $K_2^{\mathrm{tame}}(R_S) \le K_2^{\mathrm{M}}(F)$, defined as the
kernel of `sTameBoundary R F S`. -/
@[expose]
noncomputable def tameKernel (S : Set (IsDedekindDomain.HeightOneSpectrum R)) :
    AddSubgroup (TauCeti.MilnorKGroup F 2) :=
  (sTameBoundary R F S).ker

/-- Explicit unfolding of `tameKernel` as `(sTameBoundary R F S).ker`. -/
theorem tameKernel_def (S : Set (IsDedekindDomain.HeightOneSpectrum R)) :
    tameKernel R F S = (sTameBoundary R F S).ker :=
  rfl

/-- The **integral tame kernel** $K_2^{\mathrm{tame}}(R) \le K_2^{\mathrm{M}}(F)$, defined as the
kernel of `globalTameBoundary R F`. -/
@[expose]
noncomputable def integralTameKernel : AddSubgroup (TauCeti.MilnorKGroup F 2) :=
  (globalTameBoundary R F).ker

/-- Explicit unfolding of `integralTameKernel` as
`(globalTameBoundary R F).ker`. -/
theorem integralTameKernel_def : integralTameKernel R F = (globalTameBoundary R F).ker :=
  rfl

/-- Pointwise characterization of membership in `tameKernel R F S`: $x \in K_2^{\mathrm{tame}}(R_S)$
if and only if $\partial_v(x) = 0$ for all $v \notin S$. -/
@[grind =]
theorem mem_tameKernel_iff {S : Set (IsDedekindDomain.HeightOneSpectrum R)}
    {x : TauCeti.MilnorKGroup F 2} :
    x ∈ tameKernel R F S ↔ ∀ v ∉ S, heightOneTameHom R F v x = 0 := by
  rw [tameKernel_def, AddMonoidHom.mem_ker, DirectSum.ext_iff]
  constructor
  · intro h v hv
    simpa only [sTameBoundary_apply, DirectSum.zero_apply] using h ⟨v, hv⟩
  · intro h v
    simpa only [sTameBoundary_apply, DirectSum.zero_apply] using h v.1 v.2

/-- Pointwise characterization of membership in `integralTameKernel R F`:
$x \in K_2^{\mathrm{tame}}(R)$ if and only if $\partial_v(x) = 0$ for every height-one prime
$v \in \mathrm{Spec}^{(1)}(R)$. -/
@[grind =]
theorem mem_integralTameKernel_iff {x : TauCeti.MilnorKGroup F 2} :
    x ∈ integralTameKernel R F ↔
      ∀ v : IsDedekindDomain.HeightOneSpectrum R, heightOneTameHom R F v x = 0 := by
  rw [integralTameKernel_def, AddMonoidHom.mem_ker, DirectSum.ext_iff]
  simp only [globalTameBoundary_apply, DirectSum.zero_apply]

/-- For $S = \emptyset$, the $S$-tame kernel coincides with the integral tame kernel
$K_2^{\mathrm{tame}}(R)$. -/
@[simp, grind =]
theorem tameKernel_empty_eq_integralTameKernel :
    tameKernel R F ∅ = integralTameKernel R F := by
  ext x
  simp [mem_tameKernel_iff, mem_integralTameKernel_iff]

/-- When $S = \mathrm{Spec}^{(1)}(R)$ is the entire height-one spectrum, the $S$-tame kernel equals
the full Milnor group $K_2^{\mathrm{M}}(F)$. -/
@[simp, grind =]
theorem tameKernel_univ_eq_top :
    tameKernel R F Set.univ = ⊤ := by
  ext x
  simp [mem_tameKernel_iff]

/-- Functorial monotonicity of the $S$-tame kernel: $S \subseteq T$ implies
$K_2^{\mathrm{tame}}(R_S) \le K_2^{\mathrm{tame}}(R_T)$. -/
theorem tameKernel_mono {S T : Set (IsDedekindDomain.HeightOneSpectrum R)} (hST : S ⊆ T) :
    tameKernel R F S ≤ tameKernel R F T := by
  intro x hx
  rw [mem_tameKernel_iff] at hx ⊢
  intro v hvT
  exact hx v (fun hvS ↦ hvT (hST hvS))

/-- The integral tame kernel $K_2^{\mathrm{tame}}(R)$ is contained in $K_2^{\mathrm{tame}}(R_S)$ for
every set of primes $S \subseteq \mathrm{Spec}^{(1)}(R)$. -/
theorem integralTameKernel_le_tameKernel (S : Set (IsDedekindDomain.HeightOneSpectrum R)) :
    integralTameKernel R F ≤ tameKernel R F S := by
  rw [← tameKernel_empty_eq_integralTameKernel R F]
  exact tameKernel_mono R F (Set.empty_subset S)

/-- **Directed Finite-Set Exhaustion**: the supremum of $K_2^{\mathrm{tame}}(R_S)$ as $S$ ranges
over all finite subsets of $\mathrm{Spec}^{(1)}(R)$ equals $K_2^{\mathrm{M}}(F)$. -/
theorem iSup_finset_tameKernel :
    (⨆ S : Finset (IsDedekindDomain.HeightOneSpectrum R),
      tameKernel R F (S : Set (IsDedekindDomain.HeightOneSpectrum R))) = ⊤ := by
  classical
  rw [AddSubgroup.eq_top_iff']
  intro x
  let hs := finite_support_heightOneTameHom R F x
  refine AddSubgroup.mem_iSup_of_mem hs.toFinset ?_
  rw [mem_tameKernel_iff]
  intro v hv
  by_contra hne
  exact hv (hs.mem_toFinset.mpr hne)

/-! ### $S$-Unit Steinberg Symbols and the Exact Localization Sequence -/

/-- For any pair of $S$-units $u, w \in \mathcal{O}_{F, S}^\times$ (`S.unit F`), the pure Steinberg
symbol $\{u, w\}$ lies in the $S$-tame kernel $K_2^{\mathrm{tame}}(R_S)$. -/
theorem milnorSymbolTwo_mem_tameKernel_of_mem_unit
    {S : Set (IsDedekindDomain.HeightOneSpectrum R)} {u w : Fˣ}
    (hu : u ∈ S.unit F) (hw : w ∈ S.unit F) :
    TauCeti.milnorSymbolTwo F u w ∈ tameKernel R F S := by
  rw [mem_tameKernel_iff]
  intro v hv
  exact heightOneTameHom_eq_zero_of_mem_unit R F hu hw hv

/-- For any global units $u, w \in R^\times$ of $R$, the Steinberg symbol
$\{\iota^\times(u), \iota^\times(w)\}$ lies in the integral tame kernel $K_2^{\mathrm{tame}}(R)$. -/
theorem milnorSymbolTwo_algebraMap_units_mem_integralTameKernel (u w : Rˣ) :
    TauCeti.milnorSymbolTwo F
      (Units.map (algebraMap R F : R →* F) u)
      (Units.map (algebraMap R F : R →* F) w) ∈ integralTameKernel R F := by
  rw [mem_integralTameKernel_iff]
  intro v
  exact heightOneTameHom_algebraMap_units R F v u w

/-- The **transition tame localization boundary homomorphism**
$\partial_{S, T} : K_2^{\mathrm{tame}}(R_T) \to \bigoplus_{v \in T \setminus S}
\mathrm{Add}(\kappa(v)^\times)$ restricting the local tame residue maps at $T \setminus S$. -/
@[expose]
noncomputable def tameLocalizationBoundary
    (S T : Set (IsDedekindDomain.HeightOneSpectrum R)) :
    tameKernel R F T →+
      ⨁ v : {v : IsDedekindDomain.HeightOneSpectrum R // v ∈ T \ S},
        Additive (IsLocalRing.ResidueField (Localization.AtPrime v.1.asIdeal))ˣ :=
  directSumOfFiniteSupport
    {v : IsDedekindDomain.HeightOneSpectrum R // v ∈ T \ S}
    (tameKernel R F T)
    (fun v ↦ Additive (IsLocalRing.ResidueField (Localization.AtPrime v.1.asIdeal))ˣ)
    (fun v ↦ (heightOneTameHom R F v.1).comp (tameKernel R F T).subtype)
    (fun x ↦ ((finite_support_heightOneTameHom R F x.1).preimage
      Subtype.val_injective.injOn).subset (fun _ h ↦ h))

/-- Coordinate evaluation of `tameLocalizationBoundary` at a prime
$v \in T \setminus S$. -/
@[simp, grind =]
theorem tameLocalizationBoundary_apply
    (S T : Set (IsDedekindDomain.HeightOneSpectrum R)) (x : tameKernel R F T)
    (v : {v : IsDedekindDomain.HeightOneSpectrum R // v ∈ T \ S}) :
    tameLocalizationBoundary R F S T x v = heightOneTameHom R F v.1 x.1 :=
  directSumOfFiniteSupport_apply
    {v : IsDedekindDomain.HeightOneSpectrum R // v ∈ T \ S}
    (tameKernel R F T)
    (fun w ↦ Additive (IsLocalRing.ResidueField (Localization.AtPrime w.1.asIdeal))ˣ)
    (fun w ↦ (heightOneTameHom R F w.1).comp (tameKernel R F T).subtype)
    (fun z ↦ ((finite_support_heightOneTameHom R F z.1).preimage
      Subtype.val_injective.injOn).subset (fun _ h ↦ h)) x v

/-- The **single-prime tame localization boundary homomorphism**
$\partial_{S, v_0} : K_2^{\mathrm{tame}}(R_{S \cup \{v_0\}}) \to \mathrm{Add}(\kappa(v_0)^\times)$
evaluating the local tame residue map at $v_0$. -/
@[expose]
noncomputable def singlePrimeLocalizationBoundary
    (S : Set (IsDedekindDomain.HeightOneSpectrum R))
    (v₀ : IsDedekindDomain.HeightOneSpectrum R) :
    tameKernel R F (insert v₀ S) →+
      Additive (IsLocalRing.ResidueField (Localization.AtPrime v₀.asIdeal))ˣ :=
  (heightOneTameHom R F v₀).comp (tameKernel R F (insert v₀ S)).subtype

/-- Evaluation of `singlePrimeLocalizationBoundary`. -/
@[simp, grind =]
theorem singlePrimeLocalizationBoundary_apply
    (S : Set (IsDedekindDomain.HeightOneSpectrum R))
    (v₀ : IsDedekindDomain.HeightOneSpectrum R)
    (x : tameKernel R F (insert v₀ S)) :
    singlePrimeLocalizationBoundary R F S v₀ x = heightOneTameHom R F v₀ x.1 :=
  rfl

/-- **Exactness of the Tame Localization Sequence (Subgroup Form)**: the kernel of
`tameLocalizationBoundary R F S T` equals `(tameKernel R F S).addSubgroupOf (tameKernel R F T)`. -/
theorem ker_tameLocalizationBoundary
    (S T : Set (IsDedekindDomain.HeightOneSpectrum R)) :
    (tameLocalizationBoundary R F S T).ker =
      (tameKernel R F S).addSubgroupOf (tameKernel R F T) := by
  ext x
  rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, DirectSum.ext_iff, mem_tameKernel_iff]
  constructor
  · intro hx v hvS
    by_cases hvT : v ∈ T
    · have hmem : v ∈ T \ S := ⟨hvT, hvS⟩
      simpa only [tameLocalizationBoundary_apply, DirectSum.zero_apply] using hx ⟨v, hmem⟩
    · exact (mem_tameKernel_iff R F).mp x.2 v hvT
  · intro hx v
    simpa only [tameLocalizationBoundary_apply, DirectSum.zero_apply] using hx v.1 v.2.2

/-- **Exactness of the Tame Localization Sequence (Inclusion-Range Form)**: whenever
$S \subseteq T$, the image of the canonical inclusion $K_2^{\mathrm{tame}}(R_S) \hookrightarrow
K_2^{\mathrm{tame}}(R_T)$ equals the kernel of `tameLocalizationBoundary R F S T`. -/
theorem range_inclusion_eq_ker_tameLocalizationBoundary
    {S T : Set (IsDedekindDomain.HeightOneSpectrum R)} (hST : S ⊆ T) :
    (AddSubgroup.inclusion (tameKernel_mono R F hST)).range =
      (tameLocalizationBoundary R F S T).ker := by
  rw [ker_tameLocalizationBoundary]
  ext x
  rw [AddMonoidHom.mem_range, AddSubgroup.mem_addSubgroupOf]
  constructor
  · rintro ⟨y, rfl⟩
    exact y.2
  · intro hx
    exact ⟨⟨x.1, hx⟩, rfl⟩

/-- **Single-Prime Tame Localization Exactness (Subgroup Form)**: for $v_0 \notin S$, the kernel of
`singlePrimeLocalizationBoundary R F S v₀` equals
`(tameKernel R F S).addSubgroupOf (tameKernel R F (insert v₀ S))`. -/
theorem ker_singlePrimeLocalizationBoundary
    {S : Set (IsDedekindDomain.HeightOneSpectrum R)}
    {v₀ : IsDedekindDomain.HeightOneSpectrum R} (hv₀ : v₀ ∉ S) :
    (singlePrimeLocalizationBoundary R F S v₀).ker =
      (tameKernel R F S).addSubgroupOf (tameKernel R F (insert v₀ S)) := by
  ext x
  rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, singlePrimeLocalizationBoundary_apply,
    mem_tameKernel_iff]
  constructor
  · intro hx v hvS
    by_cases hvv₀ : v = v₀
    · subst hvv₀
      exact hx
    · have hnotIns : v ∉ insert v₀ S := by
        intro hins
        rcases Set.mem_insert_iff.mp hins with h1 | h2
        · exact hvv₀ h1
        · exact hvS h2
      exact (mem_tameKernel_iff R F).mp x.2 v hnotIns
  · intro hx
    exact hx v₀ hv₀

/-- **Single-Prime Tame Localization Exactness (Inclusion-Range Form)**: for $v_0 \notin S$, the
image of $K_2^{\mathrm{tame}}(R_S) \hookrightarrow K_2^{\mathrm{tame}}(R_{S \cup \{v_0\}})$ equals
the kernel of `singlePrimeLocalizationBoundary R F S v₀`. -/
theorem range_inclusion_eq_ker_singlePrimeLocalizationBoundary
    {S : Set (IsDedekindDomain.HeightOneSpectrum R)}
    {v₀ : IsDedekindDomain.HeightOneSpectrum R} (hv₀ : v₀ ∉ S) :
    (AddSubgroup.inclusion (tameKernel_mono R F (Set.subset_insert v₀ S))).range =
      (singlePrimeLocalizationBoundary R F S v₀).ker := by
  rw [ker_singlePrimeLocalizationBoundary R F hv₀]
  ext x
  rw [AddMonoidHom.mem_range, AddSubgroup.mem_addSubgroupOf]
  constructor
  · rintro ⟨y, rfl⟩
    exact y.2
  · intro hx
    exact ⟨⟨x.1, hx⟩, rfl⟩

end DedekindTameBoundary

/-! ### Arithmetic Non-Vacuity Witnesses and Sharpness Counterexamples on $(\mathbb{Z}, \mathbb{Q})$
-/

section IntRatWitnesses

/-- Non-vacuity witness: the pure symbol $\{-1, -1\} \in K_2^{\mathrm{M}}(\mathbb{Q})$ lies in the
integral tame kernel $K_2^{\mathrm{tame}}(\mathbb{Z})$. -/
theorem milnorSymbolTwo_rat_neg_one_mem_integralTameKernel :
    TauCeti.milnorSymbolTwo ℚ (-1) (-1) ∈ integralTameKernel ℤ ℚ := by
  have hneg : (-1 : ℚˣ) = Units.map (algebraMap ℤ ℚ : ℤ →* ℚ) (-1 : ℤˣ) := by
    ext
    simp
  rw [hneg]
  exact milnorSymbolTwo_algebraMap_units_mem_integralTameKernel ℤ ℚ (-1) (-1)

/-- Non-vacuity witness: the pure symbol $\{-1, -1\} \in K_2^{\mathrm{M}}(\mathbb{Q})$ is nonzero,
detected via the real-sign ring homomorphism onto $(\mathbb{Z}/2\mathbb{Z})[X]$. -/
theorem milnorSymbolTwo_rat_neg_one_ne_zero :
    TauCeti.milnorSymbolTwo ℚ (-1) (-1) ≠ 0 := by
  have hsym : TauCeti.milnorSymbol ℚ (fun _ : Fin 2 ↦ (-1 : ℚˣ)) =
      TauCeti.milnorSymbolTwo ℚ (-1) (-1) :=
    TauCeti.milnorSymbol_fin_two ℚ (fun _ : Fin 2 ↦ (-1 : ℚˣ))
  rw [← hsym]
  exact TauCeti.milnorSymbol_neg_one_ne_zero 2

/-- The integral tame kernel $K_2^{\mathrm{tame}}(\mathbb{Z}) \le K_2^{\mathrm{M}}(\mathbb{Q})$ is
nontrivial, witnessed by the order-$2$ class $\{-1, -1\} \neq 0$. -/
instance instNontrivialIntegralTameKernelIntRat : Nontrivial (integralTameKernel ℤ ℚ) := by
  refine ⟨⟨⟨TauCeti.milnorSymbolTwo ℚ (-1) (-1),
    milnorSymbolTwo_rat_neg_one_mem_integralTameKernel⟩, 0, ?_⟩⟩
  intro h
  exact milnorSymbolTwo_rat_neg_one_ne_zero (congrArg Subtype.val h)

/-- The explicit height-one prime ideal $v_3 = (3)\mathbb{Z} \in \mathrm{Spec}^{(1)}(\mathbb{Z})$
of $\mathbb{Z}$. -/
@[expose]
def intHeightOneThree : IsDedekindDomain.HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {(3 : ℤ)}
  isPrime := (Ideal.span_singleton_prime (by decide : (3 : ℤ) ≠ 0)).mpr
    (Nat.prime_iff_prime_int.mp Nat.prime_three)
  ne_bot := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    decide

/-- The underlying prime ideal of `intHeightOneThree` equals
$(3)\mathbb{Z}$. -/
@[simp, grind =]
theorem intHeightOneThree_asIdeal :
    intHeightOneThree.asIdeal = Ideal.span {(3 : ℤ)} :=
  rfl

private lemma milnorSymbolTwo_rat_two_three_eq_neg :
    TauCeti.milnorSymbolTwo ℚ (Units.mk0 2 (by norm_num)) (Units.mk0 3 (by norm_num)) =
      -TauCeti.milnorSymbolTwo ℚ (-1) (Units.mk0 3 (by norm_num)) := by
  let u₂ : ℚˣ := Units.mk0 2 (by norm_num)
  let u₃ : ℚˣ := Units.mk0 3 (by norm_num)
  have h1 : (1 : ℚ) - ((-1 : ℚˣ) * u₂ : ℚˣ) ≠ 0 := by
    change (1 : ℚ) - (-1 : ℚ) * (2 : ℚ) ≠ 0
    norm_num
  have hmk : Units.mk0 ((1 : ℚ) - ((-1 : ℚˣ) * u₂ : ℚˣ)) h1 = u₃ := by
    ext
    change (1 : ℚ) - (-1 : ℚ) * (2 : ℚ) = 3
    norm_num
  have hst := TauCeti.milnorSymbolTwo_steinberg ℚ ((-1 : ℚˣ) * u₂) h1
  rw [hmk, TauCeti.milnorSymbolTwo_mul_left] at hst
  exact eq_neg_of_add_eq_zero_right hst

private lemma heightOneTameHom_intHeightOneThree_neg_one_three_ne_zero :
    heightOneTameHom ℤ ℚ intHeightOneThree
      (TauCeti.milnorSymbolTwo ℚ (-1) (Units.mk0 3 (by norm_num))) ≠ 0 := by
  let R₃ := Localization.AtPrime intHeightOneThree.asIdeal
  have hmem : ((3 : ℕ) : ℤ) ∈ intHeightOneThree.asIdeal := by
    rw [intHeightOneThree_asIdeal, Ideal.mem_span_singleton]
    exact dvd_rfl
  have hirr : Irreducible ((3 : ℕ) : R₃) :=
    intHeightOneThree.irreducible_natCast_localizationAtPrime Nat.prime_three hmem
  have hπ : algebraMap R₃ ℚ ((3 : ℕ) : R₃) ≠ 0 := by
    rw [map_natCast]
    norm_num
  have hneg : (-1 : ℚˣ) = Units.map (algebraMap R₃ ℚ : R₃ →* ℚ) (-1 : R₃ˣ) := by
    ext
    simp
  have hthree : (Units.mk0 3 (by norm_num) : ℚˣ) =
      Units.mk0 (algebraMap R₃ ℚ ((3 : ℕ) : R₃)) hπ := by
    ext
    simp only [Units.val_mk0, map_natCast]
    norm_num
  rw [heightOneTameHom_milnorSymbolTwo, hneg, hthree,
    TauCeti.tameSymbol_unit_irreducible R₃ ℚ (-1 : R₃ˣ) hirr hπ]
  intro hzero
  have hunit_eq :
      Units.map (IsLocalRing.residue R₃ : R₃ →* IsLocalRing.ResidueField R₃) (-1 : R₃ˣ) = 1 :=
    Additive.ofMul.injective hzero
  have hval_eq : IsLocalRing.residue R₃ (-1 : R₃) = 1 :=
    congrArg Units.val hunit_eq
  rw [map_neg, map_one] at hval_eq
  have htwo_zero : (2 : IsLocalRing.ResidueField R₃) = 0 := by
    have hadd := congrArg (fun z : IsLocalRing.ResidueField R₃ ↦ z + 1) hval_eq
    simpa [one_add_one_eq_two] using hadd.symm
  have hthree_mem : ((3 : ℕ) : R₃) ∈ IsLocalRing.maximalIdeal R₃ :=
    (IsLocalRing.mem_maximalIdeal _).mpr hirr.not_isUnit
  have hthree_zero : (3 : IsLocalRing.ResidueField R₃) = 0 := by
    have hres : IsLocalRing.residue R₃ ((3 : ℕ) : R₃) = 0 :=
      (IsLocalRing.residue_eq_zero_iff ((3 : ℕ) : R₃)).mpr hthree_mem
    rw [map_natCast] at hres
    simpa only [Nat.cast_ofNat] using hres
  have hone_zero : (1 : IsLocalRing.ResidueField R₃) = 0 := by
    have hsub : (3 : IsLocalRing.ResidueField R₃) - (2 : IsLocalRing.ResidueField R₃) = 1 := by
      norm_num
    rw [hthree_zero, htwo_zero, sub_zero] at hsub
    exact hsub.symm
  exact one_ne_zero hone_zero

/-- Sharpness witness: the pure symbol $\{2, 3\} \in K_2^{\mathrm{M}}(\mathbb{Q})$ does **not** lie
in the integral tame kernel $K_2^{\mathrm{tame}}(\mathbb{Z})$ because its $3$-adic tame residue is
nontrivial. -/
theorem milnorSymbolTwo_rat_two_three_notMem_integralTameKernel :
    TauCeti.milnorSymbolTwo ℚ (Units.mk0 2 (by norm_num)) (Units.mk0 3 (by norm_num)) ∉
      integralTameKernel ℤ ℚ := by
  intro hmem
  have hv₃ := (mem_integralTameKernel_iff ℤ ℚ).mp hmem intHeightOneThree
  rw [milnorSymbolTwo_rat_two_three_eq_neg, map_neg, neg_eq_zero] at hv₃
  exact heightOneTameHom_intHeightOneThree_neg_one_three_ne_zero hv₃

/-- Sharpness witness: the pure symbol $\{2, 3\} \in K_2^{\mathrm{M}}(\mathbb{Q})$ lies in the
$\{v_3\}$-tame kernel $K_2^{\mathrm{tame}}(\mathbb{Z}_{\{v_3\}})$. -/
theorem milnorSymbolTwo_rat_two_three_mem_tameKernel_three :
    TauCeti.milnorSymbolTwo ℚ (Units.mk0 2 (by norm_num)) (Units.mk0 3 (by norm_num)) ∈
      tameKernel ℤ ℚ {intHeightOneThree} := by
  rw [mem_tameKernel_iff]
  intro v hv
  have hv_ne : v ≠ intHeightOneThree := by
    intro heq
    exact hv (Set.mem_singleton_iff.mpr heq)
  have hnot3 : (3 : ℤ) ∉ v.asIdeal := by
    intro h3mem
    have hmax : intHeightOneThree.asIdeal.IsMaximal :=
      intHeightOneThree.isPrime.isMaximal intHeightOneThree.ne_bot
    have hle : intHeightOneThree.asIdeal ≤ v.asIdeal := by
      rwa [intHeightOneThree_asIdeal, Ideal.span_singleton_le_iff_mem]
    have heq_id : intHeightOneThree.asIdeal = v.asIdeal :=
      hmax.eq_of_le v.isPrime.ne_top hle
    exact hv_ne (IsDedekindDomain.HeightOneSpectrum.ext heq_id.symm)
  have hv_neg_one : v.valuation ℚ ((-1 : ℚˣ) : ℚ) = 1 := by
    have hneg_alg : ((-1 : ℚˣ) : ℚ) = algebraMap ℤ ℚ (-1 : ℤ) := by
      simp
    rw [hneg_alg]
    refine (v.valuation_eq_one_iff_notMem (K := ℚ)).mpr ?_
    intro hmem1
    have htop : v.asIdeal = ⊤ :=
      (Ideal.eq_top_of_isUnit_mem v.asIdeal hmem1 isUnit_neg_one)
    exact v.isPrime.ne_top htop
  have hv_three : v.valuation ℚ ((Units.mk0 3 (by norm_num) : ℚˣ) : ℚ) = 1 := by
    have h3_alg : ((Units.mk0 3 (by norm_num) : ℚˣ) : ℚ) = algebraMap ℤ ℚ (3 : ℤ) := by
      simp
    rw [h3_alg]
    exact (v.valuation_eq_one_iff_notMem (K := ℚ)).mpr hnot3
  rw [milnorSymbolTwo_rat_two_three_eq_neg, map_neg, neg_eq_zero]
  exact heightOneTameHom_eq_zero_of_valuation_eq_one ℤ ℚ v hv_neg_one hv_three

/-- Enlarging $S = \emptyset$ to $S = \{v_3\}$ strictly enlarges the tame kernel over
$(\mathbb{Z}, \mathbb{Q})$:
$K_2^{\mathrm{tame}}(\mathbb{Z}) < K_2^{\mathrm{tame}}(\mathbb{Z}_{\{v_3\}})$. -/
theorem integralTameKernel_int_rat_lt_tameKernel_three :
    integralTameKernel ℤ ℚ < tameKernel ℤ ℚ {intHeightOneThree} := by
  refine lt_of_le_of_ne (integralTameKernel_le_tameKernel ℤ ℚ {intHeightOneThree}) ?_
  intro heq
  apply milnorSymbolTwo_rat_two_three_notMem_integralTameKernel
  rw [heq]
  exact milnorSymbolTwo_rat_two_three_mem_tameKernel_three

end IntRatWitnesses

end PaperLib.NumberTheory.Iwasawa.TameKernelSequence.DedekindBoundary

end
