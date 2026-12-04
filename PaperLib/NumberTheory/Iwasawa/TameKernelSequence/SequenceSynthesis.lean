module

public import PaperLib.NumberTheory.Iwasawa.TameKernelSequence.DedekindBoundary
public import PaperLib.NumberTheory.Iwasawa.TameKernelSequence.RatFiltration
public import PaperLib.NumberTheory.Iwasawa.TameKernelSequence.MooreReciprocity
public import PaperLib.NumberTheory.Iwasawa.TameKernelSequence.SteinbergSymbolBridge
public import PaperLib.NumberTheory.Iwasawa.TameKernelFinite.NormFiltration
public import PaperLib.NumberTheory.Iwasawa.TameKernelFinite.MinkowskiReduction

/-!
# Tame Kernel Localization Sequence, Tate's $K_2(\mathbb{Q})$ Decomposition, and Moore Reciprocity

Following Milnor (1971, *Introduction to Algebraic K-Theory*, §§11–12), Garland (1971, *Annals of
Mathematics* 94), Quillen (1973, *Lecture Notes in Mathematics* 341), and Bass–Tate (1973,
*Lecture Notes in Mathematics* 342), we synthesize the Dedekind $S$-tame localization sequence,
residue-field Milnor $K_2$ vanishing for number fields, Tate's global structure theorem for
$K_2^{\mathrm{M}}(\mathbb{Q})$, Moore quadratic reciprocity on the integral tame kernel
$K_2^{\mathrm{tame}}(\mathbb{Z})$, the Steinberg commutator bridge to algebraic $K_2$, and
Bass–Tate bounded-norm filtration generation under standard Lean axioms.

## Main declarations

- `KTheory.TameKernelSequence.finite_residueField_numberField`,
  `KTheory.TameKernelSequence.subsingleton_residue_milnorKGroup_two`,
  `KTheory.TameKernelSequence.natCard_residue_milnorKGroup_two`,
  `KTheory.TameKernelSequence.residue_milnorToAlgebraicK2Hom_eq_zero`: finiteness of $\kappa(v)$
  and vanishing of $K_2^{\mathrm{M}}(\kappa(v))$ at every height-one prime of $\mathcal{O}_F$.
- `KTheory.TameKernelSequence.numberFieldSTameKernel`,
  `KTheory.TameKernelSequence.numberFieldIntegralTameKernel`,
  `KTheory.TameKernelSequence.ker_numberField_tameLocalizationBoundary`,
  `KTheory.TameKernelSequence.addGroup_fg_numberFieldSTameKernel_iff`,
  `KTheory.TameKernelSequence.finite_numberFieldSTameKernel_iff`,
  `KTheory.TameKernelSequence.sUnitSymbolSubgroup_le_tameKernel`,
  `KTheory.TameKernelSequence.nfNormFiltration_one_le_integralTameKernel`: number-field $S$-tame
  localization sequence, finite-generation / finiteness invariance, and $S$-unit symbol inclusion.
- `KTheory.TameKernelSequence.intHeightOneEquivPrimes`,
  `KTheory.TameKernelSequence.globalTameBoundary_int_rat_surjective`,
  `KTheory.TameKernelSequence.sTameBoundary_int_rat_surjective`,
  `KTheory.TameKernelSequence.tameLocalizationBoundary_int_rat_surjective`,
  `KTheory.TameKernelSequence.singlePrimeLocalizationBoundary_int_rat_surjective`,
  `KTheory.TameKernelSequence.integralTameKernel_int_rat_eq_ratHeightFiltration_one`,
  `KTheory.TameKernelSequence.integralTameKernelIntRatAddEquiv`,
  `KTheory.TameKernelSequence.tateRatGlobalDecompAddEquiv`,
  `KTheory.TameKernelSequence.tateRatGlobalZModAddEquiv`: spectrum bijection, short exactness over
  $(\mathbb{Z}, \mathbb{Q})$, and Tate's global decomposition of $K_2^{\mathrm{M}}(\mathbb{Q})$.
- `KTheory.TameKernelSequence.ratOddHilbertHom_eq_zero_of_mem_integralTameKernel`,
  `KTheory.TameKernelSequence.ratOddHilbertDirectSumHom_eq_zero_of_mem_integralTameKernel`,
  `KTheory.TameKernelSequence.ratRealHilbertHom_eq_ratDyadicHilbertHom_of_mem_integralTameKernel`,
  `KTheory.TameKernelSequence.integralTameKernelDyadicAddEquiv`,
  `KTheory.TameKernelSequence.integralTameKernelToAlgebraicK2Hom`: Moore reciprocity on
  $K_2^{\mathrm{tame}}(\mathbb{Z})$ and Steinberg commutator bridge to algebraic $K_2(F)$.
- `KTheory.TameKernelSequence.exists_mem_nfNormFiltration`,
  `KTheory.TameKernelSequence.exists_finset_nfNormFiltration_le_tameKernel`,
  `KTheory.TameKernelSequence.nfNormFiltration_rat_eq_ratHeightFiltration`,
  `KTheory.TameKernelSequence.nfNormFiltrationRatPrimeGradedEquiv`,
  `KTheory.TameKernelSequence.tameKernel_three_lt_tameKernel_three_five`: Bass–Tate norm-filtration
  cofinality, rational prime-step graded isomorphism, and concrete sharpness witnesses.
-/

public section

open PaperLib.Algebra.KTheory

open PaperLib.NumberTheory.Iwasawa.TameKernelFinite
open scoped DirectSum NumberField commutatorElement

namespace PaperLib.NumberTheory.Iwasawa.TameKernelSequence

/-! ### §1. Residue Milnor $K_2$ Vanishing and the Number-Field Localization Sequence -/

section NumberFieldLocalization

/-- For every number field $F$ and height-one prime $v \in \mathrm{Spec}^{(1)}(\mathcal{O}_F)$,
the residue field $\kappa(v)$ of $(\mathcal{O}_F)_{\mathfrak{p}_v}$ is finite. -/
theorem finite_residueField_numberField (F : Type*) [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    Finite (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal)) := by
  have _ : Finite (𝓞 F ⧸ v.asIdeal) := MinkowskiReduction.finite_quotient_asIdeal F v
  exact Finite.of_equiv (𝓞 F ⧸ v.asIdeal)
    (MinkowskiReduction.quotientAsIdealRingEquivResidueField F v).toEquiv

/-- Scoped finiteness instance on $\kappa(v)$ at any height-one prime $v$ of $\mathcal{O}_F$. -/
scoped instance instFiniteResidueFieldNumberField (F : Type*) [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    Finite (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal)) :=
  finite_residueField_numberField F v

/-- **Residue Milnor $K_2$ Vanishing**: $K_2^{\mathrm{M}}(\kappa(v))$ is a subsingleton,
terminating the Milnor $K$-theory localization sequence at $K_1^{\mathrm{M}}(\kappa(v))$. -/
theorem subsingleton_residue_milnorKGroup_two (F : Type*) [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    Subsingleton
      (TauCeti.MilnorKGroup (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal)) 2) :=
  SteinbergSymbolBridge.subsingleton_milnorKGroup_two_of_finite
    (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))

/-- Scoped subsingleton instance on $K_2^{\mathrm{M}}(\kappa(v))$ for a number field $F$. -/
scoped instance instSubsingletonResidueMilnorKGroupTwo (F : Type*) [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    Subsingleton
      (TauCeti.MilnorKGroup (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal)) 2) :=
  subsingleton_residue_milnorKGroup_two F v

/-- At every height-one prime $v$ of $\mathcal{O}_F$, $K_2^{\mathrm{M}}(\kappa(v))$ has
cardinality $1$. -/
theorem natCard_residue_milnorKGroup_two (F : Type*) [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    Nat.card
      (TauCeti.MilnorKGroup (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal)) 2) = 1 :=
  SteinbergSymbolBridge.natCard_milnorKGroup_two_of_finite
    (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))

/-- At every height-one prime $v$ of $\mathcal{O}_F$, $K_2^{\mathrm{M}}(\kappa(v)) \to
\mathrm{Add}(K_2(\kappa(v)))$ is zero. -/
theorem residue_milnorToAlgebraicK2Hom_eq_zero (F : Type*) [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    SteinbergSymbolBridge.milnorToAlgebraicK2Hom
      (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal)) = 0 :=
  SteinbergSymbolBridge.milnorToAlgebraicK2Hom_eq_zero_of_finite
    (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))

/-- The **$S$-tame kernel** $K_2^{\mathrm{tame}}(\mathcal{O}_{F, S}) \le K_2^{\mathrm{M}}(F)$ of a
number field $F$. -/
@[expose]
noncomputable def numberFieldSTameKernel (F : Type*) [Field F] [NumberField F]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    AddSubgroup (TauCeti.MilnorKGroup F 2) :=
  DedekindBoundary.tameKernel (𝓞 F) F S

/-- Explicit unfolding of `numberFieldSTameKernel`. -/
theorem numberFieldSTameKernel_def (F : Type*) [Field F] [NumberField F]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    numberFieldSTameKernel F S = DedekindBoundary.tameKernel (𝓞 F) F S := rfl

/-- The **integral tame kernel** $K_2^{\mathrm{tame}}(\mathcal{O}_F) \le K_2^{\mathrm{M}}(F)$ of a
number field $F$. -/
@[expose]
noncomputable def numberFieldIntegralTameKernel (F : Type*) [Field F] [NumberField F] :
    AddSubgroup (TauCeti.MilnorKGroup F 2) := DedekindBoundary.integralTameKernel (𝓞 F) F

/-- Explicit unfolding of `numberFieldIntegralTameKernel`. -/
theorem numberFieldIntegralTameKernel_def (F : Type*) [Field F] [NumberField F] :
    numberFieldIntegralTameKernel F = DedekindBoundary.integralTameKernel (𝓞 F) F := rfl

/-- Exactness of `DedekindBoundary.tameLocalizationBoundary (𝓞 F) F S T`. -/
theorem ker_numberField_tameLocalizationBoundary (F : Type*) [Field F] [NumberField F]
    (S T : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    (DedekindBoundary.tameLocalizationBoundary (𝓞 F) F S T).ker =
      (DedekindBoundary.tameKernel (𝓞 F) F S).addSubgroupOf
        (DedekindBoundary.tameKernel (𝓞 F) F T) :=
  DedekindBoundary.ker_tameLocalizationBoundary (𝓞 F) F S T

/-- **Quillen / Bass–Tate Localization Invariance of Finite Generation**: for any finite set $S$ of
height-one primes of $\mathcal{O}_F$, $K_2^{\mathrm{tame}}(\mathcal{O}_{F, S})$ is finitely
generated if and only if $K_2^{\mathrm{tame}}(\mathcal{O}_F)$ is finitely generated. -/
theorem addGroup_fg_numberFieldSTameKernel_iff (F : Type*) [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    AddGroup.FG (numberFieldSTameKernel F (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))) ↔
      AddGroup.FG (numberFieldIntegralTameKernel F) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, numberFieldSTameKernel_def, numberFieldIntegralTameKernel_def,
      DedekindBoundary.tameKernel_empty_eq_integralTameKernel]
  | @insert v₀ S hv₀ ih =>
    have hv₀' : v₀ ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) := by
      simpa using hv₀
    have _ : Finite (Additive (IsLocalRing.ResidueField (Localization.AtPrime v₀.asIdeal))ˣ) :=
      MinkowskiReduction.finite_additive_units_residueField F v₀
    have hstep := MinkowskiReduction.addGroup_fg_iff_of_ker_eq_subgroupOf
      (DedekindBoundary.tameKernel_mono (𝓞 F) F (Set.subset_insert v₀ _))
      (DedekindBoundary.singlePrimeLocalizationBoundary (𝓞 F) F
        (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) v₀)
      (DedekindBoundary.ker_singlePrimeLocalizationBoundary (𝓞 F) F hv₀')
    rw [numberFieldSTameKernel_def, Finset.coe_insert]
    exact hstep.trans ih

/-- **Localization Invariance of Finiteness**: for any finite set $S$ of height-one primes of
$\mathcal{O}_F$, $K_2^{\mathrm{tame}}(\mathcal{O}_{F, S})$ is finite if and only if
$K_2^{\mathrm{tame}}(\mathcal{O}_F)$ is finite. -/
theorem finite_numberFieldSTameKernel_iff (F : Type*) [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    Finite (numberFieldSTameKernel F (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))) ↔
      Finite (numberFieldIntegralTameKernel F) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, numberFieldSTameKernel_def, numberFieldIntegralTameKernel_def,
      DedekindBoundary.tameKernel_empty_eq_integralTameKernel]
  | @insert v₀ S hv₀ ih =>
    have hv₀' : v₀ ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) := by
      simpa using hv₀
    have _ : Finite (Additive (IsLocalRing.ResidueField (Localization.AtPrime v₀.asIdeal))ˣ) :=
      MinkowskiReduction.finite_additive_units_residueField F v₀
    have hstep := MinkowskiReduction.finite_iff_of_ker_eq_subgroupOf
      (DedekindBoundary.tameKernel_mono (𝓞 F) F (Set.subset_insert v₀ _))
      (DedekindBoundary.singlePrimeLocalizationBoundary (𝓞 F) F
        (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) v₀)
      (DedekindBoundary.ker_singlePrimeLocalizationBoundary (𝓞 F) F hv₀')
    rw [numberFieldSTameKernel_def, Finset.coe_insert]
    exact hstep.trans ih

/-- **Divisibility Bound on $S$-Tame Kernel Cardinality**: for any finite set $S$ of height-one
primes of $\mathcal{O}_F$, $\mathrm{card}(K_2^{\mathrm{tame}}(\mathcal{O}_{F, S}))$ divides
$\mathrm{card}(K_2^{\mathrm{tame}}(\mathcal{O}_F)) \cdot
\prod_{v \in S} \mathrm{card}(\kappa(v)^\times)$. -/
theorem natCard_numberFieldSTameKernel_dvd (F : Type*) [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    Nat.card (numberFieldSTameKernel F (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))) ∣
      Nat.card (numberFieldIntegralTameKernel F) *
        ∏ v ∈ S,
          Nat.card (Additive (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))ˣ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, numberFieldSTameKernel_def, numberFieldIntegralTameKernel_def,
      DedekindBoundary.tameKernel_empty_eq_integralTameKernel, Finset.prod_empty, mul_one]
  | @insert v₀ S hv₀ ih =>
    have hv₀' : v₀ ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) := by
      simpa using hv₀
    have hdvd := MinkowskiReduction.card_dvd_mul_of_ker_eq_subgroupOf
      (DedekindBoundary.tameKernel_mono (𝓞 F) F (Set.subset_insert v₀ _))
      (DedekindBoundary.singlePrimeLocalizationBoundary (𝓞 F) F
        (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) v₀)
      (DedekindBoundary.ker_singlePrimeLocalizationBoundary (𝓞 F) F hv₀')
    rw [numberFieldSTameKernel_def, Finset.coe_insert, Finset.prod_insert hv₀, ← mul_assoc,
      mul_right_comm (Nat.card (numberFieldIntegralTameKernel F))]
    exact dvd_trans hdvd (Nat.mul_dvd_mul_right ih _)

/-- For any number field $F$ and finite set $S$ of height-one primes of $\mathcal{O}_F$, the
$S$-unit symbol subgroup $\Sigma_{2, S}(F)$ lies inside `DedekindBoundary.tameKernel (𝓞 F) F S`. -/
theorem sUnitSymbolSubgroup_le_tameKernel (F : Type*) [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    NormFiltration.sUnitSymbolSubgroup F S ≤
      DedekindBoundary.tameKernel (𝓞 F) F
        (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) := by
  rw [NormFiltration.sUnitSymbolSubgroup_def, AddSubgroup.closure_le]
  rintro z ⟨u, w, rfl⟩
  exact DedekindBoundary.milnorSymbolTwo_mem_tameKernel_of_mem_unit (𝓞 F) F u.2 w.2

/-- For any number field $F$, the level-$1$ norm-filtration subgroup `nfNormFiltration F 1` lies
inside `DedekindBoundary.integralTameKernel (𝓞 F) F`. -/
theorem nfNormFiltration_one_le_integralTameKernel (F : Type*) [Field F] [NumberField F] :
    NormFiltration.nfNormFiltration F 1 ≤ DedekindBoundary.integralTameKernel (𝓞 F) F := by
  rw [← NormFiltration.sUnitSymbolSubgroup_empty_eq_nfNormFiltration_one F,
    ← DedekindBoundary.tameKernel_empty_eq_integralTameKernel (𝓞 F) F, ← Finset.coe_empty]
  exact sUnitSymbolSubgroup_le_tameKernel F ∅

end NumberFieldLocalization

/-! ### §2. Spectrum Bijection, Short Exactness over $\mathbb{Q}$, and Tate's Decomposition -/

section IntSpectrumAndTateDecomposition

/-- Height-one prime ideal $(p)\mathbb{Z} \in \mathrm{Spec}^{(1)}(\mathbb{Z})$ attached to a prime
natural number $p$. -/
@[expose]
def intPrimeHeightOne (p : ℕ) (hp : Nat.Prime p) : IsDedekindDomain.HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {(p : ℤ)}
  isPrime := (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp)
  ne_bot := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Int.natCast_ne_zero.mpr hp.ne_zero

/-- Explicit ideal unfolding of `intPrimeHeightOne`. -/
@[simp, grind =]
theorem intPrimeHeightOne_asIdeal (p : ℕ) (hp : Nat.Prime p) :
    (intPrimeHeightOne p hp).asIdeal = Ideal.span {(p : ℤ)} :=
  rfl

/-- Positive prime generator $p \in \mathbb{N}$ of $v \in \mathrm{Spec}^{(1)}(\mathbb{Z})$. -/
@[expose]
noncomputable def intHeightOnePrimeNat (v : IsDedekindDomain.HeightOneSpectrum ℤ) : ℕ :=
  (Submodule.IsPrincipal.generator v.asIdeal).natAbs

/-- For every $v \in \mathrm{Spec}^{(1)}(\mathbb{Z})$, `intHeightOnePrimeNat v` is prime. -/
theorem natPrime_intHeightOnePrimeNat (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    Nat.Prime (intHeightOnePrimeNat v) := by
  let g : ℤ := Submodule.IsPrincipal.generator v.asIdeal
  have hspan : Ideal.span {g} = v.asIdeal :=
    Submodule.IsPrincipal.span_singleton_generator v.asIdeal
  have hg0 : g ≠ 0 := by
    intro h0
    apply v.ne_bot
    rw [← hspan, h0, Ideal.span_singleton_eq_bot]
  have hprime_id : (Ideal.span {g}).IsPrime := by
    rw [hspan]
    exact v.isPrime
  exact Int.prime_iff_natAbs_prime.mp ((Ideal.span_singleton_prime hg0).mp hprime_id)

/-- For every $v \in \mathrm{Spec}^{(1)}(\mathbb{Z})$, `Ideal.span {(intHeightOnePrimeNat v : ℤ)}`
equals `v.asIdeal`. -/
theorem span_intHeightOnePrimeNat_eq_asIdeal (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    Ideal.span {(intHeightOnePrimeNat v : ℤ)} = v.asIdeal := by
  let g : ℤ := Submodule.IsPrincipal.generator v.asIdeal
  have hspan : Ideal.span {g} = v.asIdeal :=
    Submodule.IsPrincipal.span_singleton_generator v.asIdeal
  exact (Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs g).symm).trans hspan

/-- **Explicit Bijection $\mathrm{Spec}^{(1)}(\mathbb{Z}) \simeq \{p : \mathbb{N} \mid
\mathrm{Prime}(p)\}$** sending $v$ to its positive prime generator and $p$ via `.symm` to
$(p)\mathbb{Z}$. -/
@[expose]
noncomputable def intHeightOneEquivPrimes :
    IsDedekindDomain.HeightOneSpectrum ℤ ≃ {p : ℕ // Nat.Prime p} where
  toFun v := ⟨intHeightOnePrimeNat v, natPrime_intHeightOnePrimeNat v⟩
  invFun p := intPrimeHeightOne p.1 p.2
  left_inv v := IsDedekindDomain.HeightOneSpectrum.ext (span_intHeightOnePrimeNat_eq_asIdeal v)
  right_inv p := by
    ext
    dsimp only
    have hspan : Ideal.span {(intHeightOnePrimeNat (intPrimeHeightOne p.1 p.2) : ℤ)} =
        Ideal.span {(p.1 : ℤ)} :=
      span_intHeightOnePrimeNat_eq_asIdeal (intPrimeHeightOne p.1 p.2)
    have hassoc : Associated ((intHeightOnePrimeNat (intPrimeHeightOne p.1 p.2) : ℤ)) (p.1 : ℤ) :=
      Ideal.span_singleton_eq_span_singleton.mp hspan
    exact Nat.dvd_antisymm
      (Int.natCast_dvd_natCast.mp hassoc.dvd)
      (Int.natCast_dvd_natCast.mp hassoc.symm.dvd)

/-- Forward evaluation of `intHeightOneEquivPrimes` on $v \in \mathrm{Spec}^{(1)}(\mathbb{Z})$. -/
@[simp, grind =] theorem intHeightOneEquivPrimes_apply
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    (intHeightOneEquivPrimes v).1 = intHeightOnePrimeNat v := rfl

/-- Inverse evaluation of `intHeightOneEquivPrimes` on a rational prime $p$. -/
@[simp, grind =] theorem intHeightOneEquivPrimes_symm_apply (p : {p : ℕ // Nat.Prime p}) :
    intHeightOneEquivPrimes.symm p = intPrimeHeightOne p.1 p.2 := rfl

/-- Exact agreement between `DedekindBoundary.heightOneTameHom ℤ ℚ` at
`intHeightOneEquivPrimes.symm p` and `TauCeti.ratPrimeTameHom p.1 p.2`. -/
theorem heightOneTameHom_int_rat_symm_eq_ratPrimeTameHom (p : {p : ℕ // Nat.Prime p}) :
    DedekindBoundary.heightOneTameHom ℤ ℚ (intHeightOneEquivPrimes.symm p) =
      TauCeti.ratPrimeTameHom p.1 p.2 := by
  have _ : Fact (Nat.Prime p.1) := ⟨p.2⟩
  have _ : IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {(p.1 : ℤ)})) :=
    TauCeti.instIsDVRAtPrimeInt p.1
  refine DedekindBoundary.milnorKGroupTwo_hom_ext fun a b ↦ ?_
  let P : Ideal ℤ := Ideal.span {(p.1 : ℤ)}
  let R := Localization.AtPrime P
  let alg₁ : Algebra R ℚ := Localization.AtPrime.algebraOfIsFractionRing P
  let alg₂ : Algebra R ℚ := TauCeti.instAlgebraAtPrimeIntRat p.1
  have halg : alg₁ = alg₂ := by
    apply Algebra.algebra_ext
    intro r
    obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl r
    have hmul₁ : @algebraMap R ℚ _ _ alg₁ (IsLocalization.mk' R x s) * (s.1 : ℚ) = (x : ℚ) := by
      have hspec := congrArg (@algebraMap R ℚ _ _ alg₁) (IsLocalization.mk'_spec' R x s)
      have hmap : ∀ z : ℤ, @algebraMap R ℚ _ _ alg₁ (algebraMap ℤ R z) = (z : ℚ) := fun z ↦ by
        rw [← @IsScalarTower.algebraMap_apply ℤ R ℚ _ _ _ _ alg₁ _
          (Localization.AtPrime.isScalarTower_of_isFractionRing P) z, eq_intCast]
      rw [map_mul, hmap, hmap, mul_comm] at hspec
      exact hspec
    have hmul₂ : @algebraMap R ℚ _ _ alg₂ (IsLocalization.mk' R x s) * (s.1 : ℚ) = (x : ℚ) := by
      have hspec := congrArg (@algebraMap R ℚ _ _ alg₂) (IsLocalization.mk'_spec' R x s)
      have hmap : ∀ z : ℤ, @algebraMap R ℚ _ _ alg₂ (algebraMap ℤ R z) = (z : ℚ) :=
        map_intCast ((@algebraMap R ℚ _ _ alg₂).comp (algebraMap ℤ R))
      rw [map_mul, hmap, hmap, mul_comm] at hspec
      exact hspec
    have hs0 : (s.1 : ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero (P.primeCompl_le_nonZeroDivisors s.2))
    exact mul_right_cancel₀ hs0 (hmul₁.trans hmul₂.symm)
  have hL := DedekindBoundary.heightOneTameHom_milnorSymbolTwo ℤ ℚ
    (intHeightOneEquivPrimes.symm p) a b
  have hR := TauCeti.ratPrimeTameHom_milnorSymbolTwo p.1 p.2 a b
  refine (hL.trans ?_).trans hR.symm
  have htame_eq : ∀ {a₁ a₂ : Algebra R ℚ} (_ : a₁ = a₂)
      (i₁ : @IsFractionRing R _ ℚ _ a₁) (i₂ : @IsFractionRing R _ ℚ _ a₂),
      @TauCeti.tameSymbol R _ _ _ ℚ _ a₁ i₁ a b =
        @TauCeti.tameSymbol R _ _ _ ℚ _ a₂ i₂ a b := by
    rintro a₁ _ rfl i₁ i₂
    rw [Subsingleton.elim i₁ i₂]
  exact congrArg Additive.ofMul (htame_eq halg _ _)

/-- Canonical additive equivalence between the local residue-unit group at
`intHeightOneEquivPrimes.symm p` and `Additive (ZMod p.1)ˣ`. -/
@[expose]
noncomputable def ratPrimeResidueUnitsAddEquiv (p : {p : ℕ // Nat.Prime p}) :
    Additive (IsLocalRing.ResidueField
      (Localization.AtPrime (intHeightOneEquivPrimes.symm p).asIdeal))ˣ ≃+
      Additive (ZMod p.1)ˣ :=
  (Units.mapEquiv (RatFiltration.ratPrimeResidueEquiv p.1 p.2).toMulEquiv).toAdditive

/-- Explicit unfolding of `ratPrimeResidueUnitsAddEquiv`. -/
theorem ratPrimeResidueUnitsAddEquiv_def (p : {p : ℕ // Nat.Prime p}) :
    ratPrimeResidueUnitsAddEquiv p =
      (Units.mapEquiv (RatFiltration.ratPrimeResidueEquiv p.1 p.2).toMulEquiv).toAdditive :=
  rfl

/-- Composing `DedekindBoundary.heightOneTameHom ℤ ℚ (intHeightOneEquivPrimes.symm p)` with
`ratPrimeResidueUnitsAddEquiv p` recovers `RatFiltration.ratPrimeZModTameHom p.1 p.2`. -/
theorem ratPrimeResidueUnitsAddEquiv_comp_heightOneTameHom (p : {p : ℕ // Nat.Prime p}) :
    (ratPrimeResidueUnitsAddEquiv p).toAddMonoidHom.comp
      (DedekindBoundary.heightOneTameHom ℤ ℚ (intHeightOneEquivPrimes.symm p)) =
      RatFiltration.ratPrimeZModTameHom p.1 p.2 := by
  rw [ratPrimeResidueUnitsAddEquiv_def, heightOneTameHom_int_rat_symm_eq_ratPrimeTameHom p,
    RatFiltration.ratPrimeZModTameHom_def]
  rfl

/-- Direct-sum homomorphism transporting the Dedekind height-one tame target over $\mathbb{Z}$
onto $\bigoplus_p \mathrm{Add}((\mathbb{Z}/p\mathbb{Z})^\times)$. -/
@[expose]
noncomputable def intTameTargetToZModDirectSum :
    (⨁ v : IsDedekindDomain.HeightOneSpectrum ℤ,
      Additive (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))ˣ) →+
      (⨁ p : {p : ℕ // Nat.Prime p}, Additive (ZMod p.1)ˣ) :=
  DedekindBoundary.directSumOfFiniteSupport
    {p : ℕ // Nat.Prime p}
    (⨁ v : IsDedekindDomain.HeightOneSpectrum ℤ,
      Additive (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))ˣ)
    (fun p ↦ Additive (ZMod p.1)ˣ)
    (fun p ↦ (ratPrimeResidueUnitsAddEquiv p).toAddMonoidHom.comp
      (AddMonoidHom.mk' (fun w ↦ w (intHeightOneEquivPrimes.symm p))
        (fun w₁ w₂ ↦ DirectSum.add_apply w₁ w₂ (intHeightOneEquivPrimes.symm p))))
    (fun w ↦ by
      classical
      refine ((w.support.finite_toSet).preimage
        intHeightOneEquivPrimes.symm.injective.injOn).subset ?_
      intro p hp
      rw [Set.mem_preimage, Finset.mem_coe, DFinsupp.mem_support_toFun]
      intro hw0
      apply hp
      rw [AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply, hw0, map_zero])

/-- Coordinate evaluation of `intTameTargetToZModDirectSum` at a rational prime $p$. -/
@[simp, grind =]
theorem intTameTargetToZModDirectSum_apply
    (w : ⨁ v : IsDedekindDomain.HeightOneSpectrum ℤ,
      Additive (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))ˣ)
    (p : {p : ℕ // Nat.Prime p}) :
    intTameTargetToZModDirectSum w p =
      ratPrimeResidueUnitsAddEquiv p (w (intHeightOneEquivPrimes.symm p)) := by
  rw [intTameTargetToZModDirectSum, DedekindBoundary.directSumOfFiniteSupport_apply]
  rfl

/-- `intTameTargetToZModDirectSum` is bijective. -/
theorem bijective_intTameTargetToZModDirectSum :
    Function.Bijective intTameTargetToZModDirectSum := by
  classical
  refine ⟨?_, ?_⟩
  · rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro w hw
    rw [AddMonoidHom.mem_ker] at hw
    refine DFinsupp.ext fun v ↦ ?_
    obtain ⟨p, rfl⟩ := intHeightOneEquivPrimes.symm.surjective v
    have heval : intTameTargetToZModDirectSum w p = 0 := by
      rw [hw, DirectSum.zero_apply]
    rw [intTameTargetToZModDirectSum_apply] at heval
    rw [DFinsupp.zero_apply]
    exact (ratPrimeResidueUnitsAddEquiv p).injective
      (heval.trans (ratPrimeResidueUnitsAddEquiv p).map_zero.symm)
  · intro g
    let invHom : (⨁ p : {p : ℕ // Nat.Prime p}, Additive (ZMod p.1)ˣ) →+
        (⨁ v : IsDedekindDomain.HeightOneSpectrum ℤ,
          Additive (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))ˣ) :=
      DirectSum.toAddMonoid fun p ↦
        (DirectSum.of
          (fun v : IsDedekindDomain.HeightOneSpectrum ℤ ↦
            Additive (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))ˣ)
          (intHeightOneEquivPrimes.symm p)).comp
          (ratPrimeResidueUnitsAddEquiv p).symm.toAddMonoidHom
    refine ⟨invHom g, ?_⟩
    induction g using DirectSum.induction_on with
    | zero =>
      rw [map_zero, map_zero]
    | of q y =>
      rw [DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply]
      refine DFinsupp.ext fun p ↦ ?_
      rw [intTameTargetToZModDirectSum_apply]
      by_cases hpq : p = q
      · subst hpq
        rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
        exact (ratPrimeResidueUnitsAddEquiv p).apply_symm_apply y
      · have hv_ne : intHeightOneEquivPrimes.symm p ≠ intHeightOneEquivPrimes.symm q := fun h ↦
          hpq (intHeightOneEquivPrimes.symm.injective h)
        rw [DirectSum.of_eq_of_ne _ _ _ hv_ne, DirectSum.of_eq_of_ne _ _ _ hpq, map_zero]
    | add g₁ g₂ ih₁ ih₂ =>
      rw [map_add, map_add, ih₁, ih₂]

/-- Canonical additive equivalence identifying the Dedekind global tame target over $\mathbb{Z}$
with $\bigoplus_{p \text{ prime}} \mathrm{Add}((\mathbb{Z}/p\mathbb{Z})^\times)$. -/
@[expose]
noncomputable def intGlobalTameTargetAddEquiv :
    (⨁ v : IsDedekindDomain.HeightOneSpectrum ℤ,
      Additive (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))ˣ) ≃+
      (⨁ p : {p : ℕ // Nat.Prime p}, Additive (ZMod p.1)ˣ) :=
  AddEquiv.ofBijective intTameTargetToZModDirectSum bijective_intTameTargetToZModDirectSum

/-- Composing `DedekindBoundary.globalTameBoundary ℤ ℚ` with `intGlobalTameTargetAddEquiv`
coincides with `RatFiltration.ratGlobalZModTameHom`. -/
theorem intGlobalTameTargetAddEquiv_comp_globalTameBoundary :
    intGlobalTameTargetAddEquiv.toAddMonoidHom.comp (DedekindBoundary.globalTameBoundary ℤ ℚ) =
      RatFiltration.ratGlobalZModTameHom := by
  refine AddMonoidHom.ext fun x ↦ DFinsupp.ext fun p ↦ ?_
  rw [AddMonoidHom.comp_apply]
  change intTameTargetToZModDirectSum (DedekindBoundary.globalTameBoundary ℤ ℚ x) p = _
  rw [intTameTargetToZModDirectSum_apply, DedekindBoundary.globalTameBoundary_apply,
    RatFiltration.ratGlobalZModTameHom_apply,
    ← ratPrimeResidueUnitsAddEquiv_comp_heightOneTameHom p, AddMonoidHom.comp_apply]
  rfl

/-- **Global Tame Surjectivity over $(\mathbb{Z}, \mathbb{Q})$**: the Dedekind global tame boundary
homomorphism `DedekindBoundary.globalTameBoundary ℤ ℚ` is surjective. -/
theorem globalTameBoundary_int_rat_surjective :
    Function.Surjective (DedekindBoundary.globalTameBoundary ℤ ℚ) := by
  intro y
  obtain ⟨x, hx⟩ :=
    RatFiltration.ratGlobalZModTameHom_surjective (intGlobalTameTargetAddEquiv y)
  refine ⟨x, intGlobalTameTargetAddEquiv.injective ?_⟩
  exact (DFunLike.congr_fun intGlobalTameTargetAddEquiv_comp_globalTameBoundary x).trans hx

private noncomputable def subtypeDirectSumLift
    (P : Set (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    (⨁ v : {v : IsDedekindDomain.HeightOneSpectrum ℤ // v ∈ P},
      Additive (IsLocalRing.ResidueField (Localization.AtPrime v.1.asIdeal))ˣ) →+
      (⨁ v : IsDedekindDomain.HeightOneSpectrum ℤ,
        Additive (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))ˣ) := by
  classical
  exact DedekindBoundary.directSumOfFiniteSupport
    (IsDedekindDomain.HeightOneSpectrum ℤ)
    (⨁ v : {v : IsDedekindDomain.HeightOneSpectrum ℤ // v ∈ P},
      Additive (IsLocalRing.ResidueField (Localization.AtPrime v.1.asIdeal))ˣ)
    (fun u ↦ Additive (IsLocalRing.ResidueField (Localization.AtPrime u.asIdeal))ˣ)
    (fun u ↦ if hu : u ∈ P then
      AddMonoidHom.mk' (fun y ↦ y ⟨u, hu⟩) (fun a b ↦ DirectSum.add_apply a b ⟨u, hu⟩)
    else 0)
    (fun y ↦ by
      refine (y.support.finite_toSet.image Subtype.val).subset ?_
      intro u hu
      by_cases huP : u ∈ P
      · rw [Set.mem_image]
        refine ⟨⟨u, huP⟩, ?_, rfl⟩
        rw [Finset.mem_coe, DFinsupp.mem_support_toFun]
        intro hy0
        apply hu
        simp only [huP, ↓reduceDIte, AddMonoidHom.mk'_apply]
        exact hy0
      · exfalso
        apply hu
        simp only [huP, ↓reduceDIte, AddMonoidHom.zero_apply])

private lemma subtypeDirectSumLift_apply_in (P : Set (IsDedekindDomain.HeightOneSpectrum ℤ))
    (y : ⨁ v : {v : IsDedekindDomain.HeightOneSpectrum ℤ // v ∈ P},
      Additive (IsLocalRing.ResidueField (Localization.AtPrime v.1.asIdeal))ˣ)
    (v : {v : IsDedekindDomain.HeightOneSpectrum ℤ // v ∈ P}) :
    subtypeDirectSumLift P y v.1 = y v := by
  classical
  have hvP : v.1 ∈ P := v.2
  rw [subtypeDirectSumLift, DedekindBoundary.directSumOfFiniteSupport_apply]
  simp only [hvP, ↓reduceDIte, AddMonoidHom.mk'_apply]

private lemma subtypeDirectSumLift_apply_out (P : Set (IsDedekindDomain.HeightOneSpectrum ℤ))
    (y : ⨁ v : {v : IsDedekindDomain.HeightOneSpectrum ℤ // v ∈ P},
      Additive (IsLocalRing.ResidueField (Localization.AtPrime v.1.asIdeal))ˣ)
    {u : IsDedekindDomain.HeightOneSpectrum ℤ} (hu : u ∉ P) :
    subtypeDirectSumLift P y u = 0 := by
  classical
  rw [subtypeDirectSumLift, DedekindBoundary.directSumOfFiniteSupport_apply]
  simp only [hu, ↓reduceDIte, AddMonoidHom.zero_apply]

/-- **$S$-Restricted Tame Surjectivity over $(\mathbb{Z}, \mathbb{Q})$**: for every subset
$S \subseteq \mathrm{Spec}^{(1)}(\mathbb{Z})$, `DedekindBoundary.sTameBoundary ℤ ℚ S` is surjective.
-/
theorem sTameBoundary_int_rat_surjective
    (S : Set (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    Function.Surjective (DedekindBoundary.sTameBoundary ℤ ℚ S) := by
  intro y
  obtain ⟨x, hx⟩ := globalTameBoundary_int_rat_surjective (subtypeDirectSumLift Sᶜ y)
  refine ⟨x, DFinsupp.ext fun v ↦ ?_⟩
  rw [DedekindBoundary.sTameBoundary_apply, ← DedekindBoundary.globalTameBoundary_apply, hx,
    subtypeDirectSumLift_apply_in Sᶜ y v]

/-- **Short Exactness of the Transition Localization Sequence over $(\mathbb{Z}, \mathbb{Q})$**:
whenever $S \subseteq T \subseteq \mathrm{Spec}^{(1)}(\mathbb{Z})$,
`DedekindBoundary.tameLocalizationBoundary ℤ ℚ S T` is surjective. -/
theorem tameLocalizationBoundary_int_rat_surjective
    {S T : Set (IsDedekindDomain.HeightOneSpectrum ℤ)} (hST : S ⊆ T) :
    Function.Surjective (DedekindBoundary.tameLocalizationBoundary ℤ ℚ S T) := by
  intro y
  obtain ⟨x, hx⟩ := globalTameBoundary_int_rat_surjective (subtypeDirectSumLift (T \ S) y)
  have hxT : x ∈ DedekindBoundary.tameKernel ℤ ℚ T := by
    rw [← Set.union_sdiff_cancel hST, DedekindBoundary.mem_tameKernel_iff]
    intro u hu
    have hu_diff : u ∉ T \ S := fun h ↦ hu (Or.inr h)
    rw [← DedekindBoundary.globalTameBoundary_apply, hx]
    exact subtypeDirectSumLift_apply_out (T \ S) y hu_diff
  refine ⟨⟨x, hxT⟩, DFinsupp.ext fun v ↦ ?_⟩
  rw [DedekindBoundary.tameLocalizationBoundary_apply, ← DedekindBoundary.globalTameBoundary_apply,
    hx, subtypeDirectSumLift_apply_in (T \ S) y v]

/-- **Short Exactness of the Single-Prime Localization Sequence over $(\mathbb{Z}, \mathbb{Q})$**:
for $v_0 \notin S$, `DedekindBoundary.singlePrimeLocalizationBoundary ℤ ℚ S v₀` is surjective. -/
theorem singlePrimeLocalizationBoundary_int_rat_surjective
    {S : Set (IsDedekindDomain.HeightOneSpectrum ℤ)}
    {v₀ : IsDedekindDomain.HeightOneSpectrum ℤ} (hv₀ : v₀ ∉ S) :
    Function.Surjective (DedekindBoundary.singlePrimeLocalizationBoundary ℤ ℚ S v₀) := by
  classical
  intro y
  let w₀ : {v : IsDedekindDomain.HeightOneSpectrum ℤ // v ∈ insert v₀ S \ S} :=
    ⟨v₀, Set.mem_insert v₀ S, hv₀⟩
  obtain ⟨x, hx⟩ := tameLocalizationBoundary_int_rat_surjective (Set.subset_insert v₀ S)
    (DirectSum.of
      (fun v : {v : IsDedekindDomain.HeightOneSpectrum ℤ // v ∈ insert v₀ S \ S} ↦
        Additive (IsLocalRing.ResidueField (Localization.AtPrime v.1.asIdeal))ˣ) w₀ y)
  refine ⟨x, ?_⟩
  have heval := DFunLike.congr_fun hx w₀
  rw [DedekindBoundary.tameLocalizationBoundary_apply, DirectSum.of_eq_same] at heval
  exact heval

/-- **Identification of $K_2^{\mathrm{tame}}(\mathbb{Z})$ with $L_1$**: the Dedekind integral tame
kernel `DedekindBoundary.integralTameKernel ℤ ℚ` equals Tate's height-$1$ subgroup
`RatFiltration.ratHeightFiltration 1`. -/
theorem integralTameKernel_int_rat_eq_ratHeightFiltration_one :
    DedekindBoundary.integralTameKernel ℤ ℚ = RatFiltration.ratHeightFiltration 1 := by
  rw [DedekindBoundary.integralTameKernel_def, ← RatFiltration.ker_ratGlobalZModTameHom,
    ← intGlobalTameTargetAddEquiv_comp_globalTameBoundary]
  ext x
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply]
  exact ⟨fun hx ↦ by rw [hx, map_zero], fun hx ↦
    intGlobalTameTargetAddEquiv.injective
      (hx.trans intGlobalTameTargetAddEquiv.map_zero.symm)⟩

private lemma integralTameKernel_int_rat_eq_zmultiples :
    DedekindBoundary.integralTameKernel ℤ ℚ =
      AddSubgroup.zmultiples (TauCeti.milnorSymbolTwo ℚ (-1) (-1)) := by
  rw [integralTameKernel_int_rat_eq_ratHeightFiltration_one,
    RatFiltration.ratHeightFiltration_one_eq_zmultiples, RatFiltration.negOneSym_def]

/-- **Tate's Theorem for $K_2^{\mathrm{tame}}(\mathbb{Z})$**: canonical additive isomorphism
`DedekindBoundary.integralTameKernel ℤ ℚ ≃+ ZMod 2` induced by `MooreReciprocity.ratRealHilbertHom`.
-/
@[expose]
noncomputable def integralTameKernelIntRatAddEquiv :
    DedekindBoundary.integralTameKernel ℤ ℚ ≃+ ZMod 2 :=
  AddEquiv.ofBijective
    (MooreReciprocity.ratRealHilbertHom.comp (DedekindBoundary.integralTameKernel ℤ ℚ).subtype)
    (by
      let g₀ : DedekindBoundary.integralTameKernel ℤ ℚ :=
        ⟨TauCeti.milnorSymbolTwo ℚ (-1) (-1),
          DedekindBoundary.milnorSymbolTwo_rat_neg_one_mem_integralTameKernel⟩
      have hg₀_two : (2 : ℕ) • g₀ = 0 := by
        refine Subtype.ext ?_
        change 2 • TauCeti.milnorSymbolTwo ℚ (-1) (-1) = 0
        rw [← RatFiltration.negOneSym_def]
        exact RatFiltration.two_nsmul_negOneSym
      have hg₀_eval :
          (MooreReciprocity.ratRealHilbertHom.comp
            (DedekindBoundary.integralTameKernel ℤ ℚ).subtype) g₀ = 1 :=
        MooreReciprocity.ratRealHilbertHom_neg_one_neg_one
      refine ⟨?_, ?_⟩
      · rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
        intro x hx
        rw [AddMonoidHom.mem_ker] at hx
        have hx_z : x.1 ∈ AddSubgroup.zmultiples (TauCeti.milnorSymbolTwo ℚ (-1) (-1)) := by
          rw [← integralTameKernel_int_rat_eq_zmultiples]
          exact x.2
        obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hx_z
        have hkx : x = k • g₀ := Subtype.ext hk.symm
        rw [hkx, map_zsmul, hg₀_eval, zsmul_one] at hx
        have hdvd : (2 : ℤ) ∣ k := (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).mp hx
        obtain ⟨m, rfl⟩ := hdvd
        rw [hkx, mul_comm (2 : ℤ) m, mul_smul]
        have h2z : (2 : ℤ) • g₀ = 0 := natCast_zsmul g₀ 2 ▸ hg₀_two
        rw [h2z, smul_zero]
        exact AddSubgroup.zero_mem ⊥
      · intro c
        fin_cases c
        · exact ⟨0, map_zero _⟩
        · exact ⟨g₀, hg₀_eval⟩)

/-- Evaluation of `integralTameKernelIntRatAddEquiv` via `MooreReciprocity.ratRealHilbertHom`. -/
@[simp, grind =] theorem integralTameKernelIntRatAddEquiv_apply
    (x : DedekindBoundary.integralTameKernel ℤ ℚ) :
    integralTameKernelIntRatAddEquiv x = MooreReciprocity.ratRealHilbertHom x.1 := rfl

/-- `integralTameKernelIntRatAddEquiv` maps $\{-1, -1\}$ to $1 \in \mathbb{Z}/2\mathbb{Z}$. -/
theorem integralTameKernelIntRatAddEquiv_neg_one :
    integralTameKernelIntRatAddEquiv
      ⟨TauCeti.milnorSymbolTwo ℚ (-1) (-1),
        DedekindBoundary.milnorSymbolTwo_rat_neg_one_mem_integralTameKernel⟩ = 1 :=
  MooreReciprocity.ratRealHilbertHom_neg_one_neg_one

/-- Exact cardinality $\mathrm{card}(K_2^{\mathrm{tame}}(\mathbb{Z})) = 2$. -/
theorem natCard_integralTameKernel_int_rat :
    Nat.card (DedekindBoundary.integralTameKernel ℤ ℚ) = 2 := by
  rw [Nat.card_congr integralTameKernelIntRatAddEquiv.toEquiv, Nat.card_zmod]

private lemma tameKernel_int_rat_finset_eq_ratSTameKernel
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    DedekindBoundary.tameKernel ℤ ℚ (S : Set (IsDedekindDomain.HeightOneSpectrum ℤ)) =
      RatFiltration.ratSTameKernel (S.map intHeightOneEquivPrimes.toEmbedding) := by
  ext x
  rw [DedekindBoundary.mem_tameKernel_iff, RatFiltration.mem_ratSTameKernel_iff]
  constructor
  · intro hx p hpS
    have hvS : intHeightOneEquivPrimes.symm p ∉
        (S : Set (IsDedekindDomain.HeightOneSpectrum ℤ)) := by
      intro hmem
      apply hpS
      rw [Finset.mem_map]
      exact ⟨intHeightOneEquivPrimes.symm p, hmem, intHeightOneEquivPrimes.apply_symm_apply p⟩
    rw [← ratPrimeResidueUnitsAddEquiv_comp_heightOneTameHom p, AddMonoidHom.comp_apply,
      hx (intHeightOneEquivPrimes.symm p) hvS, map_zero]
  · intro hx v hvS
    obtain ⟨p, rfl⟩ := intHeightOneEquivPrimes.symm.surjective v
    have hpS : p ∉ S.map intHeightOneEquivPrimes.toEmbedding := by
      intro hmem
      rw [Finset.mem_map] at hmem
      obtain ⟨w, hwS, hwp⟩ := hmem
      have hw_eq : w = intHeightOneEquivPrimes.symm p :=
        intHeightOneEquivPrimes.injective
          (hwp.trans (intHeightOneEquivPrimes.apply_symm_apply p).symm)
      exact hvS (hw_eq ▸ hwS)
    have hz : RatFiltration.ratPrimeZModTameHom p.1 p.2 x = 0 := hx p hpS
    rw [← ratPrimeResidueUnitsAddEquiv_comp_heightOneTameHom p, AddMonoidHom.comp_apply] at hz
    exact (ratPrimeResidueUnitsAddEquiv p).injective
      (hz.trans (ratPrimeResidueUnitsAddEquiv p).map_zero.symm)

/-- Exact cardinality formula $\mathrm{card}(K_2^{\mathrm{tame}}(\mathbb{Z}_S)) =
2 \prod_{v \in S} (p_v - 1)$ for every finite subset $S \subseteq \mathrm{Spec}^{(1)}(\mathbb{Z})$.
-/
theorem natCard_tameKernel_int_rat_finset
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    Nat.card (DedekindBoundary.tameKernel ℤ ℚ
      (S : Set (IsDedekindDomain.HeightOneSpectrum ℤ))) =
      2 * ∏ v ∈ S, ((intHeightOneEquivPrimes v).1 - 1) := by
  rw [tameKernel_int_rat_finset_eq_ratSTameKernel S, RatFiltration.card_ratSTameKernel,
    Finset.prod_map]
  rfl

/-- Every finite-prime $S$-tame kernel $K_2^{\mathrm{tame}}(\mathbb{Z}_S)$ over $\mathbb{Z}$ is
finite. -/
theorem finite_tameKernel_int_rat_finset
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    Finite (DedekindBoundary.tameKernel ℤ ℚ
      (S : Set (IsDedekindDomain.HeightOneSpectrum ℤ))) := by
  rw [tameKernel_int_rat_finset_eq_ratSTameKernel S]
  exact RatFiltration.finite_ratSTameKernel _

/-- **Tate's Global Decomposition Theorem for $K_2^{\mathrm{M}}(\mathbb{Q})$ (Dedekind Form)**:
the real archimedean Hilbert homomorphism together with the Dedekind global tame boundary assemble
into an additive group isomorphism
$K_2^{\mathrm{M}}(\mathbb{Q}) \simeq_+ \mathbb{Z}/2\mathbb{Z} \times
\bigoplus_{v \in \mathrm{Spec}^{(1)}(\mathbb{Z})} \mathrm{Add}(\kappa(v)^\times)$. -/
@[expose]
noncomputable def tateRatGlobalDecompAddEquiv :
    TauCeti.MilnorKGroup ℚ 2 ≃+
      ZMod 2 ×
        (⨁ v : IsDedekindDomain.HeightOneSpectrum ℤ,
          Additive (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))ˣ) :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk'
      (fun x ↦ (MooreReciprocity.ratRealHilbertHom x, DedekindBoundary.globalTameBoundary ℤ ℚ x))
      (fun x y ↦ Prod.ext (map_add _ x y) (map_add _ x y)))
    (by
      refine ⟨?_, ?_⟩
      · rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
        intro x hx
        rw [AddMonoidHom.mem_ker] at hx
        have hreal : MooreReciprocity.ratRealHilbertHom x = 0 := congrArg Prod.fst hx
        have htame : DedekindBoundary.globalTameBoundary ℤ ℚ x = 0 := congrArg Prod.snd hx
        have hx_ker : x ∈ DedekindBoundary.integralTameKernel ℤ ℚ := by
          rw [DedekindBoundary.integralTameKernel_def, AddMonoidHom.mem_ker]
          exact htame
        have hzero : integralTameKernelIntRatAddEquiv ⟨x, hx_ker⟩ = 0 := hreal
        have hsub : (⟨x, hx_ker⟩ : DedekindBoundary.integralTameKernel ℤ ℚ) = 0 :=
          integralTameKernelIntRatAddEquiv.injective
            (hzero.trans integralTameKernelIntRatAddEquiv.map_zero.symm)
        exact congrArg Subtype.val hsub
      · rintro ⟨s, y⟩
        obtain ⟨x₀, hx₀⟩ := globalTameBoundary_int_rat_surjective y
        let k : DedekindBoundary.integralTameKernel ℤ ℚ :=
          integralTameKernelIntRatAddEquiv.symm (s - MooreReciprocity.ratRealHilbertHom x₀)
        refine ⟨x₀ + k.1, Prod.ext ?_ ?_⟩
        · change MooreReciprocity.ratRealHilbertHom (x₀ + k.1) = s
          have hk_real : MooreReciprocity.ratRealHilbertHom k.1 =
              s - MooreReciprocity.ratRealHilbertHom x₀ :=
            integralTameKernelIntRatAddEquiv.apply_symm_apply _
          rw [map_add, hk_real, add_sub_cancel]
        · change DedekindBoundary.globalTameBoundary ℤ ℚ (x₀ + k.1) = y
          have hk_tame : DedekindBoundary.globalTameBoundary ℤ ℚ k.1 = 0 := by
            rw [← AddMonoidHom.mem_ker, ← DedekindBoundary.integralTameKernel_def]
            exact k.2
          rw [map_add, hx₀, hk_tame, add_zero])

/-- Explicit formula for `tateRatGlobalDecompAddEquiv` on $x \in K_2^{\mathrm{M}}(\mathbb{Q})$. -/
@[simp, grind =] theorem tateRatGlobalDecompAddEquiv_apply (x : TauCeti.MilnorKGroup ℚ 2) :
    tateRatGlobalDecompAddEquiv x =
      (MooreReciprocity.ratRealHilbertHom x, DedekindBoundary.globalTameBoundary ℤ ℚ x) := rfl

/-- **Tate's Global Decomposition Theorem for $K_2^{\mathrm{M}}(\mathbb{Q})$
($\mathbb{Z}/p\mathbb{Z}$ Form)**: canonical additive group isomorphism
$K_2^{\mathrm{M}}(\mathbb{Q}) \simeq_+ \mathbb{Z}/2\mathbb{Z} \times
\bigoplus_{p \text{ prime}} \mathrm{Add}((\mathbb{Z}/p\mathbb{Z})^\times)$. -/
@[expose]
noncomputable def tateRatGlobalZModAddEquiv :
    TauCeti.MilnorKGroup ℚ 2 ≃+
      ZMod 2 × (⨁ p : {p : ℕ // Nat.Prime p}, Additive (ZMod p.1)ˣ) :=
  tateRatGlobalDecompAddEquiv.trans
    (AddEquiv.prodCongr (AddEquiv.refl (ZMod 2)) intGlobalTameTargetAddEquiv)

/-- Explicit formula for `tateRatGlobalZModAddEquiv` on $x \in K_2^{\mathrm{M}}(\mathbb{Q})$. -/
@[simp, grind =] theorem tateRatGlobalZModAddEquiv_apply (x : TauCeti.MilnorKGroup ℚ 2) :
    tateRatGlobalZModAddEquiv x =
      (MooreReciprocity.ratRealHilbertHom x, RatFiltration.ratGlobalZModTameHom x) :=
  Prod.ext rfl (DFunLike.congr_fun intGlobalTameTargetAddEquiv_comp_globalTameBoundary x)

/-- Under `tateRatGlobalZModAddEquiv`, the torsion symbol $\{-1, -1\}$ corresponds to $(1, 0)$. -/
theorem tateRatGlobalZModAddEquiv_neg_one :
    tateRatGlobalZModAddEquiv (TauCeti.milnorSymbolTwo ℚ (-1) (-1)) = (1, 0) := by
  rw [tateRatGlobalZModAddEquiv_apply, MooreReciprocity.ratRealHilbertHom_neg_one_neg_one]
  refine Prod.ext rfl ?_
  rw [← AddMonoidHom.mem_ker, RatFiltration.ker_ratGlobalZModTameHom,
    ← RatFiltration.negOneSym_def]
  exact RatFiltration.mem_ratHeightFiltration_one_negOneSym

end IntSpectrumAndTateDecomposition

/-! ### §3. Moore's Quadratic Reciprocity on the Tame Kernel and Algebraic $K_2$ Bridge -/

section MooreReciprocityAndAlgebraicK2

/-- **Odd-Prime Hilbert Vanishing on $K_2^{\mathrm{tame}}(\mathbb{Z})$**: for every odd prime $p$
and every $x \in K_2^{\mathrm{tame}}(\mathbb{Z})$,
`MooreReciprocity.ratOddHilbertHom p hp hp2 x = 0`. -/
theorem ratOddHilbertHom_eq_zero_of_mem_integralTameKernel
    (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {x : TauCeti.MilnorKGroup ℚ 2} (hx : x ∈ DedekindBoundary.integralTameKernel ℤ ℚ) :
    MooreReciprocity.ratOddHilbertHom p hp hp2 x = 0 := by
  have htame : DedekindBoundary.heightOneTameHom ℤ ℚ (intHeightOneEquivPrimes.symm ⟨p, hp⟩) x =
      0 :=
    (DedekindBoundary.mem_integralTameKernel_iff ℤ ℚ).mp hx
      (intHeightOneEquivPrimes.symm ⟨p, hp⟩)
  have hzmod : RatFiltration.ratPrimeZModTameHom p hp x = 0 := by
    rw [← ratPrimeResidueUnitsAddEquiv_comp_heightOneTameHom ⟨p, hp⟩, AddMonoidHom.comp_apply,
      htame, map_zero]
  change MooreReciprocity.zmodUnitsQuadHom p hp (RatFiltration.ratPrimeZModTameHom p hp x) = 0
  rw [hzmod, map_zero]

/-- The assembled odd-prime Hilbert direct-sum homomorphism vanishes identically on
`DedekindBoundary.integralTameKernel ℤ ℚ`. -/
theorem ratOddHilbertDirectSumHom_eq_zero_of_mem_integralTameKernel
    {x : TauCeti.MilnorKGroup ℚ 2} (hx : x ∈ DedekindBoundary.integralTameKernel ℤ ℚ) :
    MooreReciprocity.ratOddHilbertDirectSumHom x = 0 := by
  refine DFinsupp.ext fun p ↦ ?_
  rw [MooreReciprocity.ratOddHilbertDirectSumHom_apply, DFinsupp.zero_apply]
  exact ratOddHilbertHom_eq_zero_of_mem_integralTameKernel p.1 p.2.1 p.2.2 hx

private lemma zmodTwo_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  revert a b h
  decide

/-- **Moore Quadratic Reciprocity on $K_2^{\mathrm{tame}}(\mathbb{Z})$**: on the integral tame
kernel `DedekindBoundary.integralTameKernel ℤ ℚ`, the real archimedean Hilbert homomorphism and the
$2$-adic dyadic Hilbert homomorphism agree identically. -/
theorem ratRealHilbertHom_eq_ratDyadicHilbertHom_of_mem_integralTameKernel
    {x : TauCeti.MilnorKGroup ℚ 2} (hx : x ∈ DedekindBoundary.integralTameKernel ℤ ℚ) :
    MooreReciprocity.ratRealHilbertHom x = MooreReciprocity.ratDyadicHilbertHom x := by
  have hmoore : MooreReciprocity.mooreTargetSumHom (MooreReciprocity.ratMooreHilbertHom x) = 0 :=
    DFunLike.congr_fun MooreReciprocity.mooreTargetSumHom_comp_ratMooreHilbertHom x
  rw [MooreReciprocity.mooreTargetSumHom_apply] at hmoore
  change MooreReciprocity.ratRealHilbertHom x + MooreReciprocity.ratDyadicHilbertHom x +
    DFinsupp.sum (MooreReciprocity.ratOddHilbertDirectSumHom x) (fun _ z ↦ z) = 0 at hmoore
  rw [ratOddHilbertDirectSumHom_eq_zero_of_mem_integralTameKernel hx,
    DFinsupp.sum_zero_index, add_zero] at hmoore
  exact zmodTwo_eq_of_add_eq_zero hmoore

/-- Canonical dyadic additive isomorphism `DedekindBoundary.integralTameKernel ℤ ℚ ≃+ ZMod 2`
induced by restricting `MooreReciprocity.ratDyadicHilbertHom`. -/
@[expose]
noncomputable def integralTameKernelDyadicAddEquiv :
    DedekindBoundary.integralTameKernel ℤ ℚ ≃+ ZMod 2 :=
  AddEquiv.ofBijective
    (MooreReciprocity.ratDyadicHilbertHom.comp (DedekindBoundary.integralTameKernel ℤ ℚ).subtype)
    (by
      have heq : MooreReciprocity.ratDyadicHilbertHom.comp
          (DedekindBoundary.integralTameKernel ℤ ℚ).subtype =
          integralTameKernelIntRatAddEquiv.toAddMonoidHom := by
        refine AddMonoidHom.ext fun x ↦ ?_
        exact (ratRealHilbertHom_eq_ratDyadicHilbertHom_of_mem_integralTameKernel x.2).symm
      rw [heq]
      exact integralTameKernelIntRatAddEquiv.bijective)

/-- Evaluation of `integralTameKernelDyadicAddEquiv` via `MooreReciprocity.ratDyadicHilbertHom`. -/
@[simp, grind =] theorem integralTameKernelDyadicAddEquiv_apply
    (x : DedekindBoundary.integralTameKernel ℤ ℚ) :
    integralTameKernelDyadicAddEquiv x = MooreReciprocity.ratDyadicHilbertHom x.1 := rfl

/-- `integralTameKernelDyadicAddEquiv` maps $\{-1, -1\}$ to $1 \in \mathbb{Z}/2\mathbb{Z}$. -/
theorem integralTameKernelDyadicAddEquiv_neg_one :
    integralTameKernelDyadicAddEquiv
      ⟨TauCeti.milnorSymbolTwo ℚ (-1) (-1),
        DedekindBoundary.milnorSymbolTwo_rat_neg_one_mem_integralTameKernel⟩ = 1 :=
  MooreReciprocity.ratDyadicHilbertHom_neg_one_neg_one

/-- Exact equality of the archimedean and dyadic additive isomorphisms
$K_2^{\mathrm{tame}}(\mathbb{Z}) \simeq_+ \mathbb{Z}/2\mathbb{Z}$. -/
theorem integralTameKernelIntRatAddEquiv_eq_dyadicAddEquiv :
    integralTameKernelIntRatAddEquiv = integralTameKernelDyadicAddEquiv := by
  ext x
  exact ratRealHilbertHom_eq_ratDyadicHilbertHom_of_mem_integralTameKernel x.2

/-- Any class in `DedekindBoundary.integralTameKernel ℤ ℚ` at which all local quadratic Hilbert
homomorphisms vanish is zero: $K_2^{\mathrm{tame}}(\mathbb{Z}) \cap \mathrm{ker}(h_{\mathbb{Q}})
= \{0\}$. -/
theorem inf_integralTameKernel_ker_ratMooreHilbertHom_eq_bot :
    DedekindBoundary.integralTameKernel ℤ ℚ ⊓ MooreReciprocity.ratMooreHilbertHom.ker = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨hx_tame, hx_moore⟩
  have hmoore0 : MooreReciprocity.ratMooreHilbertHom x = 0 := hx_moore
  have hreal : MooreReciprocity.ratRealHilbertHom x = 0 := congrArg Prod.fst hmoore0
  have hzero : integralTameKernelIntRatAddEquiv ⟨x, hx_tame⟩ = 0 := hreal
  have hsub : (⟨x, hx_tame⟩ : DedekindBoundary.integralTameKernel ℤ ℚ) = 0 :=
    integralTameKernelIntRatAddEquiv.injective
      (hzero.trans integralTameKernelIntRatAddEquiv.map_zero.symm)
  exact congrArg Subtype.val hsub

/-- Canonical comparison homomorphism restricting `SteinbergSymbolBridge.milnorToAlgebraicK2Hom`
to the Dedekind integral tame kernel $K_2^{\mathrm{tame}}(R) \to \mathrm{Add}(K_2(F))$. -/
@[expose]
noncomputable def integralTameKernelToAlgebraicK2Hom
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F] :
    DedekindBoundary.integralTameKernel R F →+ Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) :=
  (SteinbergSymbolBridge.milnorToAlgebraicK2Hom F).comp
    (DedekindBoundary.integralTameKernel R F).subtype

/-- Explicit unfolding of `integralTameKernelToAlgebraicK2Hom`. -/
theorem integralTameKernelToAlgebraicK2Hom_def
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F] :
    integralTameKernelToAlgebraicK2Hom R F =
      (SteinbergSymbolBridge.milnorToAlgebraicK2Hom F).comp
        (DedekindBoundary.integralTameKernel R F).subtype := rfl

/-- Pointwise evaluation of `integralTameKernelToAlgebraicK2Hom`. -/
@[simp, grind =] theorem integralTameKernelToAlgebraicK2Hom_apply
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
    (x : DedekindBoundary.integralTameKernel R F) :
    integralTameKernelToAlgebraicK2Hom R F x =
      SteinbergSymbolBridge.milnorToAlgebraicK2Hom F x.1 := rfl

/-- Every integral-unit Steinberg symbol $\{\iota^\times(u), \iota^\times(w)\} \in
K_2^{\mathrm{tame}}(R)$ maps under `integralTameKernelToAlgebraicK2Hom R F` to the image of
`SteinbergSymbolBridge.steinbergK2Symbol R u w` under $K_2(R) \to K_2(F)$. -/
theorem integralTameKernelToAlgebraicK2Hom_algebraMap_units
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F] (u w : Rˣ) :
    integralTameKernelToAlgebraicK2Hom R F
      ⟨TauCeti.milnorSymbolTwo F
          (Units.map (algebraMap R F : R →* F) u)
          (Units.map (algebraMap R F : R →* F) w),
        DedekindBoundary.milnorSymbolTwo_algebraMap_units_mem_integralTameKernel R F u w⟩ =
      Additive.ofMul (PaperLib.Algebra.KTheory.AlgebraicK2.map (algebraMap R F)
        (SteinbergSymbolBridge.steinbergK2Symbol R u w)) := by
  rw [integralTameKernelToAlgebraicK2Hom_apply,
    SteinbergSymbolBridge.milnorToAlgebraicK2Hom_milnorSymbolTwo,
    SteinbergSymbolBridge.map_steinbergK2Symbol]

/-- Explicit Steinberg-group diagonal commutator realization of the image of an integral-unit tame
symbol under `integralTameKernelToAlgebraicK2Hom R F` in `PaperLib.Algebra.KTheory.SteinbergGroup
F`. -/
theorem coe_steinbergK2Symbol_algebraMap_units_eq_commutator
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F] (u w : Rˣ) :
    ((Additive.toMul (integralTameKernelToAlgebraicK2Hom R F
      ⟨TauCeti.milnorSymbolTwo F (Units.map (algebraMap R F : R →* F) u)
          (Units.map (algebraMap R F : R →* F) w),
        DedekindBoundary.milnorSymbolTwo_algebraMap_units_mem_integralTameKernel R F u w⟩) :
        PaperLib.Algebra.KTheory.AlgebraicK2 F) : PaperLib.Algebra.KTheory.SteinbergGroup F) =
      ⁅SteinbergSymbolBridge.diagElem F Nat.zero_ne_one (Units.map (algebraMap R F : R →* F) u),
        SteinbergSymbolBridge.diagElem F (by decide : 0 ≠ 2)
          (Units.map (algebraMap R F : R →* F) w)⁆ := by
  rw [integralTameKernelToAlgebraicK2Hom_algebraMap_units, toMul_ofMul,
    SteinbergSymbolBridge.map_steinbergK2Symbol,
    SteinbergSymbolBridge.coe_steinbergK2Symbol_eq_commutator]

/-- Functoriality of `integralTameKernelToAlgebraicK2Hom R F` along any field homomorphism
$\varphi : F \to L$. -/
theorem milnorToAlgebraicK2Hom_comp_milnorKTwoMap_tameKernel
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
    {L : Type*} [Field L] (φ : F →+* L) :
    (MonoidHom.toAdditive (PaperLib.Algebra.KTheory.AlgebraicK2.map φ)).comp
      (integralTameKernelToAlgebraicK2Hom R F) =
      ((SteinbergSymbolBridge.milnorToAlgebraicK2Hom L).comp
        (SteinbergSymbolBridge.milnorKTwoMap φ)).comp
        (DedekindBoundary.integralTameKernel R F).subtype := by
  rw [integralTameKernelToAlgebraicK2Hom_def, ← AddMonoidHom.comp_assoc,
    SteinbergSymbolBridge.milnorToAlgebraicK2Hom_comp_milnorKTwoMap]

end MooreReciprocityAndAlgebraicK2

/-! ### §4. Bass–Tate Bounded-Norm Filtration, Cofinality, and Arithmetic Sharpness -/

section NormFiltrationAndSharpness

/-- **Pointwise Norm-Filtration Exhaustion**: for every number field $F$ and every class
$z \in K_2^{\mathrm{M}}(F)$, there exists $M \in \mathbb{N}$ such that
$z \in \mathrm{nfNormFiltration}(F, M)$. -/
theorem exists_mem_nfNormFiltration (F : Type*) [Field F] [NumberField F]
    (z : TauCeti.MilnorKGroup F 2) :
    ∃ M : ℕ, z ∈ NormFiltration.nfNormFiltration F M := by
  have htop : z ∈ (⨆ M : ℕ, NormFiltration.nfNormFiltration F M) := by
    rw [NormFiltration.iSup_nfNormFiltration F]
    exact AddSubgroup.mem_top z
  exact (AddSubgroup.mem_iSup_of_directed
    (NormFiltration.nfNormFiltration_mono F).directed_le).mp htop

/-- **Mutual Cofinality (Norm-to-$S$-Tame Direction)**: for every number field $F$ and norm bound
$M \in \mathbb{N}$, there exists a finite set $S$ of height-one primes of $\mathcal{O}_F$ such that
`NormFiltration.nfNormFiltration F M ≤ DedekindBoundary.tameKernel (𝓞 F) F S`. -/
theorem exists_finset_nfNormFiltration_le_tameKernel (F : Type*) [Field F] [NumberField F]
    (M : ℕ) :
    ∃ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)),
      NormFiltration.nfNormFiltration F M ≤
        DedekindBoundary.tameKernel (𝓞 F) F
          (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) := by
  classical
  obtain ⟨G₀, hclosure, hfin⟩ := AddGroup.fg_iff.mp (NormFiltration.fg_nfNormFiltration F M)
  let S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :=
    hfin.toFinset.biUnion fun z ↦
      (DedekindBoundary.finite_support_heightOneTameHom (𝓞 F) F z.1).toFinset
  let K : AddSubgroup (NormFiltration.nfNormFiltration F M) :=
    (DedekindBoundary.tameKernel (𝓞 F) F
      (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))).comap
      (NormFiltration.nfNormFiltration F M).subtype
  have hK : G₀ ⊆ (K : Set (NormFiltration.nfNormFiltration F M)) := by
    intro z hz
    change z.1 ∈ DedekindBoundary.tameKernel (𝓞 F) F
      (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    rw [DedekindBoundary.mem_tameKernel_iff]
    intro v hvS
    by_contra hne
    apply hvS
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨z, hfin.mem_toFinset.mpr hz,
      (DedekindBoundary.finite_support_heightOneTameHom (𝓞 F) F z.1).mem_toFinset.mpr hne⟩
  have htop : (⊤ : AddSubgroup (NormFiltration.nfNormFiltration F M)) ≤ K := by
    rw [← hclosure, AddSubgroup.closure_le]
    exact hK
  exact ⟨S, fun x hx ↦ htop (AddSubgroup.mem_top (⟨x, hx⟩ : NormFiltration.nfNormFiltration F M))⟩

private lemma exists_intCast_eq_of_ringOfIntegers_rat (x : 𝓞 ℚ) : ∃ a : ℤ, (a : 𝓞 ℚ) = x := by
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp x.2
  exact ⟨a, Subtype.ext ((eq_intCast (algebraMap ℤ ℚ) a).symm.trans ha)⟩

private lemma natAbs_norm_intCast_rat (a : ℤ) :
    (Algebra.norm ℤ (a : 𝓞 ℚ)).natAbs = a.natAbs := by
  have hemb := MinkowskiReduction.abs_intNorm_eq_prod_embeddings (F := ℚ) (a : 𝓞 ℚ)
  have huniq : Unique (ℚ →+* ℂ) :=
    { default := Rat.castHom ℂ
      uniq := fun φ ↦ RingHom.ext_rat φ (Rat.castHom ℂ) }
  rw [Fintype.prod_unique] at hemb
  have hval : ‖(huniq.default : ℚ →+* ℂ) (algebraMap (𝓞 ℚ) ℚ (a : 𝓞 ℚ))‖ = (a.natAbs : ℝ) := by
    have hcast : (huniq.default : ℚ →+* ℂ) (algebraMap (𝓞 ℚ) ℚ (a : 𝓞 ℚ)) = (a : ℂ) := by
      simp
    rw [hcast, Complex.norm_intCast]
    rcases le_total 0 a with ha | ha
    · have hnat := congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg ha)
      rw [Int.cast_natCast] at hnat
      rw [abs_of_nonneg (by exact_mod_cast ha), hnat]
    · have hnat := congrArg (Int.cast (R := ℝ)) (Int.ofNat_natAbs_of_nonpos ha)
      rw [Int.cast_natCast, Int.cast_neg] at hnat
      rw [abs_of_nonpos (by exact_mod_cast ha), hnat]
  rw [hval] at hemb
  exact Nat.cast_injective (R := ℝ) hemb

/-- **Exact Rational Norm–Height Identification**: for every $M \in \mathbb{N}$,
`NormFiltration.nfNormFiltration ℚ M = RatFiltration.ratHeightFiltration M`. -/
theorem nfNormFiltration_rat_eq_ratHeightFiltration (M : ℕ) :
    NormFiltration.nfNormFiltration ℚ M = RatFiltration.ratHeightFiltration M := by
  refine le_antisymm ?_ ?_
  · rw [NormFiltration.nfNormFiltration_def, AddSubgroup.closure_le]
    rintro z ⟨x, y, hx, hy, hNx, hNy, rfl⟩
    obtain ⟨a, rfl⟩ := exists_intCast_eq_of_ringOfIntegers_rat x
    obtain ⟨b, rfl⟩ := exists_intCast_eq_of_ringOfIntegers_rat y
    have ha0 : a ≠ 0 := fun h0 ↦ hx (by simp [h0])
    have hb0 : b ≠ 0 := fun h0 ↦ hy (by simp [h0])
    rw [natAbs_norm_intCast_rat] at hNx hNy
    have hu : Units.mk0 (algebraMap (𝓞 ℚ) ℚ (a : 𝓞 ℚ)) (by simp [ha0]) =
        Units.mk0 (a : ℚ) (Int.cast_ne_zero.mpr ha0) := Units.ext (by simp)
    have hv : Units.mk0 (algebraMap (𝓞 ℚ) ℚ (b : 𝓞 ℚ)) (by simp [hb0]) =
        Units.mk0 (b : ℚ) (Int.cast_ne_zero.mpr hb0) := Units.ext (by simp)
    rw [hu, hv]
    exact RatFiltration.milnorSymbolTwo_int_mem_ratHeightFiltration ha0 hb0 hNx hNy
  · rw [RatFiltration.ratHeightFiltration_def, AddSubgroup.closure_le]
    rintro z ⟨a, b, ha0, hb0, hma, hmb, rfl⟩
    have hx0 : (a : 𝓞 ℚ) ≠ 0 := fun h ↦ ha0 (by simpa using congrArg (algebraMap (𝓞 ℚ) ℚ) h)
    have hy0 : (b : 𝓞 ℚ) ≠ 0 := fun h ↦ hb0 (by simpa using congrArg (algebraMap (𝓞 ℚ) ℚ) h)
    have hNx : (Algebra.norm ℤ (a : 𝓞 ℚ)).natAbs ≤ M := by
      rwa [natAbs_norm_intCast_rat]
    have hNy : (Algebra.norm ℤ (b : 𝓞 ℚ)).natAbs ≤ M := by
      rwa [natAbs_norm_intCast_rat]
    have hmem := NormFiltration.milnorSymbolTwo_mem_nfNormFiltration hx0 hy0 hNx hNy
      (by simp [ha0]) (by simp [hb0])
    have hu : Units.mk0 (a : ℚ) (Int.cast_ne_zero.mpr ha0) =
        Units.mk0 (algebraMap (𝓞 ℚ) ℚ (a : 𝓞 ℚ)) (by simp [ha0]) := Units.ext (by simp)
    have hv : Units.mk0 (b : ℚ) (Int.cast_ne_zero.mpr hb0) =
        Units.mk0 (algebraMap (𝓞 ℚ) ℚ (b : 𝓞 ℚ)) (by simp [hb0]) := Units.ext (by simp)
    rwa [hu, hv]

/-- Over $\mathbb{Q}$, `NormFiltration.nfNormFiltration ℚ 1` equals
`DedekindBoundary.integralTameKernel ℤ ℚ`. -/
theorem nfNormFiltration_rat_one_eq_integralTameKernel :
    NormFiltration.nfNormFiltration ℚ 1 = DedekindBoundary.integralTameKernel ℤ ℚ := by
  rw [nfNormFiltration_rat_eq_ratHeightFiltration 1,
    integralTameKernel_int_rat_eq_ratHeightFiltration_one]

/-- Composite stability for `NormFiltration.nfNormFiltration ℚ`: if $M \ge 2$ is not prime, then
`NormFiltration.nfNormFiltration ℚ M = NormFiltration.nfNormFiltration ℚ (M - 1)`. -/
theorem nfNormFiltration_rat_eq_sub_one_of_not_prime {M : ℕ} (hM : 2 ≤ M) (hnp : ¬ Nat.Prime M) :
    NormFiltration.nfNormFiltration ℚ M = NormFiltration.nfNormFiltration ℚ (M - 1) := by
  rw [nfNormFiltration_rat_eq_ratHeightFiltration M,
    nfNormFiltration_rat_eq_ratHeightFiltration (M - 1),
    RatFiltration.ratHeightFiltration_eq_sub_one_of_not_prime hM hnp]

/-- **Bass–Tate Prime-Step Graded Isomorphism on `nfNormFiltration ℚ`**: for every prime $p$,
$\mathrm{nfNormFiltration}(\mathbb{Q}, p) / \mathrm{nfNormFiltration}(\mathbb{Q}, p - 1) \simeq_+
\mathrm{Add}((\mathbb{Z}/p\mathbb{Z})^\times)$. -/
@[expose]
noncomputable def nfNormFiltrationRatPrimeGradedEquiv (p : ℕ) (hp : Nat.Prime p) :
    (NormFiltration.nfNormFiltration ℚ p ⧸
      (NormFiltration.nfNormFiltration ℚ (p - 1)).addSubgroupOf
        (NormFiltration.nfNormFiltration ℚ p)) ≃+ Additive (ZMod p)ˣ :=
  AddEquiv.ofBijective
    (QuotientAddGroup.lift
      ((NormFiltration.nfNormFiltration ℚ (p - 1)).addSubgroupOf
        (NormFiltration.nfNormFiltration ℚ p))
      ((RatFiltration.ratPrimeZModTameHom p hp).comp (NormFiltration.nfNormFiltration ℚ p).subtype)
      (fun _ hx ↦ RatFiltration.ratPrimeZModTameHom_eq_zero_of_mem_ratHeightFiltration p hp
        (Nat.sub_lt hp.pos Nat.one_pos)
        ((nfNormFiltration_rat_eq_ratHeightFiltration (p - 1)) ▸ hx)))
    (by
      let NR := (RatFiltration.ratHeightFiltration (p - 1)).addSubgroupOf
        (RatFiltration.ratHeightFiltration p)
      let NN := (NormFiltration.nfNormFiltration ℚ (p - 1)).addSubgroupOf
        (NormFiltration.nfNormFiltration ℚ p)
      refine ⟨?_, ?_⟩
      · rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
        intro q hq
        obtain ⟨⟨x, hxp⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
        have hx_eval : RatFiltration.ratPrimeZModTameHom p hp x = 0 := hq
        have hxp' : x ∈ RatFiltration.ratHeightFiltration p :=
          (nfNormFiltration_rat_eq_ratHeightFiltration p) ▸ hxp
        have hgr0 : RatFiltration.ratPrimeGradedTameHom p hp (QuotientAddGroup.mk ⟨x, hxp'⟩) = 0 :=
          hx_eval
        have hmk0 : QuotientAddGroup.mk' NR ⟨x, hxp'⟩ = 0 :=
          (RatFiltration.bijective_ratPrimeGradedTameHom p hp).1 (hgr0.trans (map_zero _).symm)
        have hxm' : x ∈ RatFiltration.ratHeightFiltration (p - 1) :=
          (QuotientAddGroup.eq_zero_iff (N := NR) (x := ⟨x, hxp'⟩)).mp hmk0
        have hxm : x ∈ NormFiltration.nfNormFiltration ℚ (p - 1) :=
          (nfNormFiltration_rat_eq_ratHeightFiltration (p - 1)).symm ▸ hxm'
        change QuotientAddGroup.mk' NN ⟨x, hxp⟩ = 0
        exact (QuotientAddGroup.eq_zero_iff (N := NN) (x := ⟨x, hxp⟩)).mpr hxm
      · intro y
        obtain ⟨q₀, hq₀⟩ := (RatFiltration.bijective_ratPrimeGradedTameHom p hp).2 y
        obtain ⟨⟨x, hxp'⟩, rfl⟩ := QuotientAddGroup.mk_surjective q₀
        have hxp : x ∈ NormFiltration.nfNormFiltration ℚ p :=
          (nfNormFiltration_rat_eq_ratHeightFiltration p).symm ▸ hxp'
        exact ⟨QuotientAddGroup.mk ⟨x, hxp⟩, hq₀⟩)

/-- Explicit height-one prime ideal $v_5 = (5)\mathbb{Z} \in \mathrm{Spec}^{(1)}(\mathbb{Z})$. -/
@[expose]
def intHeightOneFive : IsDedekindDomain.HeightOneSpectrum ℤ := intPrimeHeightOne 5 (by decide)

/-- Underlying prime ideal of `intHeightOneFive`. -/
@[simp, grind =] theorem intHeightOneFive_asIdeal :
    intHeightOneFive.asIdeal = Ideal.span {(5 : ℤ)} := rfl

/-- Concrete arithmetic witness: $\{5, 3\} \notin K_2^{\mathrm{tame}}(\mathbb{Z}_{\{v_3\}})$
because its $5$-adic tame residue is nontrivial. -/
theorem milnorSymbolTwo_rat_five_three_notMem_tameKernel_three :
    TauCeti.milnorSymbolTwo ℚ (Units.mk0 (5 : ℚ) (by norm_num))
      (Units.mk0 (3 : ℚ) (by norm_num)) ∉
      DedekindBoundary.tameKernel ℤ ℚ {DedekindBoundary.intHeightOneThree} := by
  intro hmem
  have hv5_not : intHeightOneFive ∉
      ({DedekindBoundary.intHeightOneThree} : Set (IsDedekindDomain.HeightOneSpectrum ℤ)) := by
    rw [Set.mem_singleton_iff]
    intro heq
    have hid := congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal heq
    rw [intHeightOneFive_asIdeal, DedekindBoundary.intHeightOneThree_asIdeal] at hid
    have h53 : (3 : ℤ) ∣ (5 : ℤ) := by
      rw [← Ideal.mem_span_singleton, ← hid, Ideal.mem_span_singleton]
    revert h53
    decide
  have hp5 : Nat.Prime 5 := by decide
  have htame0 : DedekindBoundary.heightOneTameHom ℤ ℚ (intHeightOneEquivPrimes.symm ⟨5, hp5⟩)
      (TauCeti.milnorSymbolTwo ℚ (Units.mk0 (5 : ℚ) (by norm_num))
        (Units.mk0 (3 : ℚ) (by norm_num))) = 0 :=
    (DedekindBoundary.mem_tameKernel_iff ℤ ℚ).mp hmem intHeightOneFive hv5_not
  have hzmod0 : RatFiltration.ratPrimeZModTameHom 5 hp5
      (TauCeti.milnorSymbolTwo ℚ (Units.mk0 (5 : ℚ) (by norm_num))
        (Units.mk0 (3 : ℚ) (by norm_num))) = 0 := by
    rw [← ratPrimeResidueUnitsAddEquiv_comp_heightOneTameHom ⟨5, hp5⟩, AddMonoidHom.comp_apply,
      htame0, map_zero]
  have hswap : TauCeti.milnorSymbolTwo ℚ (Units.mk0 (5 : ℚ) (by norm_num))
      (Units.mk0 (3 : ℚ) (by norm_num)) =
      -TauCeti.milnorSymbolTwo ℚ (Units.mk0 ((3 : ℤ) : ℚ) (by norm_num))
        (Units.mk0 ((5 : ℕ) : ℚ) (by norm_num)) :=
    eq_neg_of_add_eq_zero_left
      (TauCeti.milnorSymbolTwo_add_swap ℚ
        (Units.mk0 (5 : ℚ) (by norm_num)) (Units.mk0 (3 : ℚ) (by norm_num)))
  rw [hswap, map_neg, neg_eq_zero] at hzmod0
  have h3_ndvd : ¬ ((5 : ℕ) : ℤ) ∣ (3 : ℤ) := by decide
  rw [RatFiltration.ratPrimeZModTameHom_int_prime 5 hp5 h3_ndvd] at hzmod0
  dsimp only at hzmod0
  have hu3 := Additive.ofMul.injective hzmod0
  have hval3 : ((3 : ℤ) : ZMod 5) = 1 := by
    simpa using congrArg Units.val hu3
  exact (by decide : ((3 : ℤ) : ZMod 5) ≠ 1) hval3

/-- Concrete arithmetic witness: $\{5, 3\} \in K_2^{\mathrm{tame}}(\mathbb{Z}_{\{v_3, v_5\}})$. -/
theorem milnorSymbolTwo_rat_five_three_mem_tameKernel_three_five :
    TauCeti.milnorSymbolTwo ℚ (Units.mk0 (5 : ℚ) (by norm_num))
      (Units.mk0 (3 : ℚ) (by norm_num)) ∈
      DedekindBoundary.tameKernel ℤ ℚ
        {DedekindBoundary.intHeightOneThree, intHeightOneFive} := by
  rw [DedekindBoundary.mem_tameKernel_iff]
  intro v hv
  obtain ⟨p, rfl⟩ := intHeightOneEquivPrimes.symm.surjective v
  have hp3 : p.1 ≠ 3 := by
    intro h3
    apply hv
    left
    have hp_eq : p = ⟨3, Nat.prime_three⟩ := Subtype.ext h3
    rw [hp_eq]
    exact IsDedekindDomain.HeightOneSpectrum.ext rfl
  have hp5 : p.1 ≠ 5 := by
    intro h5
    apply hv
    right
    rw [Set.mem_singleton_iff]
    have hp_eq : p = ⟨5, by decide⟩ := Subtype.ext h5
    rw [hp_eq]
    rfl
  have hnd5 : ¬ (p.1 : ℤ) ∣ (5 : ℤ) := by
    intro hdvd
    have hp_dvd : p.1 ∣ 5 := Int.natCast_dvd_natCast.mp hdvd
    rcases (by decide : Nat.Prime 5).eq_one_or_self_of_dvd p.1 hp_dvd with h1 | h5
    · exact p.2.ne_one h1
    · exact hp5 h5
  have hnd3 : ¬ (p.1 : ℤ) ∣ (3 : ℤ) := by
    intro hdvd
    have hp_dvd : p.1 ∣ 3 := Int.natCast_dvd_natCast.mp hdvd
    rcases Nat.prime_three.eq_one_or_self_of_dvd p.1 hp_dvd with h1 | h3
    · exact p.2.ne_one h1
    · exact hp3 h3
  have hz : RatFiltration.ratPrimeZModTameHom p.1 p.2
      (TauCeti.milnorSymbolTwo ℚ
        (Units.mk0 ((5 : ℤ) : ℚ) (Int.cast_ne_zero.mpr (by decide)))
        (Units.mk0 ((3 : ℤ) : ℚ) (Int.cast_ne_zero.mpr (by decide)))) = 0 :=
    RatFiltration.ratPrimeZModTameHom_int_coprime p.1 p.2 (by decide) (by decide) hnd5 hnd3
  rw [← ratPrimeResidueUnitsAddEquiv_comp_heightOneTameHom p, AddMonoidHom.comp_apply] at hz
  exact (ratPrimeResidueUnitsAddEquiv p).injective
    (hz.trans (ratPrimeResidueUnitsAddEquiv p).map_zero.symm)

/-- Strict localization-tower step $K_2^{\mathrm{tame}}(\mathbb{Z}_{\{v_3\}}) <
K_2^{\mathrm{tame}}(\mathbb{Z}_{\{v_3, v_5\}})$ witnessed by $\{5, 3\}$. -/
theorem tameKernel_three_lt_tameKernel_three_five :
    DedekindBoundary.tameKernel ℤ ℚ {DedekindBoundary.intHeightOneThree} <
      DedekindBoundary.tameKernel ℤ ℚ
        {DedekindBoundary.intHeightOneThree, intHeightOneFive} := by
  refine lt_of_le_of_ne
    (DedekindBoundary.tameKernel_mono ℤ ℚ (fun _ hv ↦ Or.inl hv)) ?_
  intro heq
  apply milnorSymbolTwo_rat_five_three_notMem_tameKernel_three
  rw [heq]
  exact milnorSymbolTwo_rat_five_three_mem_tameKernel_three_five

/-- **Sharpness of Retaining the Real Place on $K_2^{\mathrm{tame}}(\mathbb{Z})$**: omitting the
real archimedean Hilbert invariant breaks Moore reciprocity inside
`DedekindBoundary.integralTameKernel ℤ ℚ`. -/
theorem mooreSumWithoutReal_ne_zero_on_integralTameKernel :
    ∃ x ∈ DedekindBoundary.integralTameKernel ℤ ℚ,
      MooreReciprocity.ratDyadicHilbertHom x +
        DFinsupp.sum (MooreReciprocity.ratOddHilbertDirectSumHom x) (fun _ z ↦ z) ≠ 0 :=
  ⟨TauCeti.milnorSymbolTwo ℚ (-1) (-1),
    DedekindBoundary.milnorSymbolTwo_rat_neg_one_mem_integralTameKernel,
    MooreReciprocity.sum_without_real_neg_one_neg_one_ne_zero⟩

/-- **Sharpness of Retaining the Dyadic Place on $K_2^{\mathrm{tame}}(\mathbb{Z})$**: omitting the
$2$-adic dyadic Hilbert invariant breaks Moore reciprocity inside
`DedekindBoundary.integralTameKernel ℤ ℚ`. -/
theorem mooreSumWithoutDyadic_ne_zero_on_integralTameKernel :
    ∃ x ∈ DedekindBoundary.integralTameKernel ℤ ℚ,
      MooreReciprocity.ratRealHilbertHom x +
        DFinsupp.sum (MooreReciprocity.ratOddHilbertDirectSumHom x) (fun _ z ↦ z) ≠ 0 :=
  ⟨TauCeti.milnorSymbolTwo ℚ (-1) (-1),
    DedekindBoundary.milnorSymbolTwo_rat_neg_one_mem_integralTameKernel,
    MooreReciprocity.sum_without_dyadic_neg_one_neg_one_ne_zero⟩

end NormFiltrationAndSharpness

end PaperLib.NumberTheory.Iwasawa.TameKernelSequence

end
