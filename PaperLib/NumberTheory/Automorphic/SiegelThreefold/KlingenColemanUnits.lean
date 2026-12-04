/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.Padics.MahlerBasis
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Substitution
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenColemanNorm
public import PaperLib.NumberTheory.Iwasawa.StickelbergerSoule.CircularUnitIwasawa
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.LambdaTorsionFiniteness
public import PaperLib.NumberTheory.Padics.DirichletLFunction
public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.MahlerDerivation

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.Measure.Dilation
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.PowerSeries.Restricted
import TauCeti.RingTheory.PowerSeries.Weierstrass.DiscreteValuationRing
import TauCeti.RingTheory.PowerSeries.Weierstrass.Strassmann

/-!
# Coleman Power-Series Uniqueness, Logarithmic Derivative, and Twisted Bernoulli Interpolation

Building on the multiplicative Coleman norm operator in `KlingenColemanNorm`, this module proves
Coleman power-series uniqueness on $\ell$-power roots of unity via Weierstrass preparation,
develops the Coleman logarithmic derivative $D_{\mathrm{col}} = (1 + T)\frac{d}{dT}$ with its
Leibniz rule, twist invariance under $\tau_u : T \mapsto u(1+T) - 1$, and Galois dilation chain
rule under $\sigma_a : T \mapsto (1+T)^a - 1$, establishes Coates–Wiles / Coleman interpolation
matching generalized Bernoulli numbers $B_{k, \psi}$ at all even integer twists $k = 2m + 2 \ge 6$,
and provides concrete $\mathbb{Z}_{11}\llbracket X \rrbracket$ realizations and finite-level
sharpness counterexamples (R. Coleman, *Invent. Math.* **53** (1979), 91–116; J. Coates and A.
Wiles, *Invent. Math.* **39** (1977), 223–251; L. C. Washington, *Introduction to Cyclotomic
Fields*, 2nd ed., GTM **83**, Springer, 1997, Ch. 7 & 13).
-/

public section

open IsLocalRing PowerSeries
open scoped BigOperators Matrix Polynomial PowerSeries

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 2. Coleman Power-Series Uniqueness via Weierstrass Preparation -/

section ColemanUniqueness

/-- Zero set of `f ∈ O⟦X⟧` in a `J`-adically complete `O`-algebra `A`. -/
def colemanUnitAdicEvalZeroSet {O A : Type*} [CommRing O] [CommRing A] [Algebra O A]
    (J : Ideal A) [IsAdicComplete J A] (f : O⟦X⟧) : Set A :=
  {a : A | ∃ ha : a ∈ J, PaperLib.Iwasawa.CoatesLichtenbaumTorsion.adicEval ha f = 0}

/-- **Weierstrass root-count bound in any `J`-adically complete domain extension**: over a complete
DVR `O`, if `A` is an integral domain with injective `algebraMap O A` and `IsAdicComplete J A`,
then any nonzero `f ∈ O⟦X⟧` has finitely many zeros in `J`, at most `f.lambdaInvariant`. -/
theorem colemanUnit_ncard_adicEval_zeroSet_le_lambdaInvariant {O A : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [CommRing A] [IsDomain A] [Algebra O A] (hinj : Function.Injective (algebraMap O A))
    (J : Ideal A) [IsAdicComplete J A] {f : O⟦X⟧} (hf : f ≠ 0) :
    (colemanUnitAdicEvalZeroSet J f).Finite ∧
      (colemanUnitAdicEvalZeroSet J f).ncard ≤ f.lambdaInvariant := by
  classical
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨m, P, w, -, hdeg, hP_dist, hF_eq⟩ :=
    PowerSeries.exists_pow_mul_distinguished_mul_unit hϖ hf
  let PA : A[X] := P.map (algebraMap O A)
  have hPA_mon : PA.Monic := hP_dist.monic.map (algebraMap O A)
  have hsub : colemanUnitAdicEvalZeroSet J f ⊆ (PA.roots.toFinset : Set A) := fun a ⟨ha, hev⟩ ↦ by
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPA_mon.ne_zero,
      Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
    rw [hF_eq, map_mul, map_mul, PaperLib.Iwasawa.CoatesLichtenbaumTorsion.adicEval_C,
      PaperLib.Iwasawa.CoatesLichtenbaumTorsion.adicEval_coe] at hev
    have h1 : algebraMap O A (ϖ ^ m) ≠ 0 :=
      (map_ne_zero_iff (algebraMap O A) hinj).mpr (pow_ne_zero m hϖ.ne_zero)
    have h2 : PaperLib.Iwasawa.CoatesLichtenbaumTorsion.adicEval ha (w : O⟦X⟧) ≠ 0 :=
      (w.isUnit.map (PaperLib.Iwasawa.CoatesLichtenbaumTorsion.adicEval ha)).ne_zero
    exact (mul_eq_zero.mp hev).resolve_left (mul_ne_zero h1 h2)
  have hfin : (colemanUnitAdicEvalZeroSet J f).Finite :=
    (Finset.finite_toSet PA.roots.toFinset).subset hsub
  refine ⟨hfin, ?_⟩
  calc (colemanUnitAdicEvalZeroSet J f).ncard
      ≤ (PA.roots.toFinset : Set A).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = PA.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ PA.roots.card := Multiset.toFinset_card_le _
    _ ≤ PA.natDegree := Polynomial.card_roots' PA
    _ = P.natDegree := hP_dist.monic.natDegree_map (algebraMap O A)
    _ = f.lambdaInvariant := hdeg

/-- **General Coleman uniqueness theorem** in a `J`-adically complete domain extension `A` of a
complete DVR `O`: if `f, g ∈ O⟦X⟧` agree on an infinite set `S ⊆ J`, then `f = g`. -/
theorem colemanUnit_eq_of_infinite_adicEval_eq {O A : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [CommRing A] [IsDomain A] [Algebra O A] (hinj : Function.Injective (algebraMap O A))
    (J : Ideal A) [IsAdicComplete J A] {f g : O⟦X⟧} {S : Set A} (hS : S.Infinite)
    (hSJ : ∀ a ∈ S, a ∈ J)
    (heq : ∀ (a : A) (ha : a ∈ S),
      PaperLib.Iwasawa.CoatesLichtenbaumTorsion.adicEval (hSJ a ha) f =
        PaperLib.Iwasawa.CoatesLichtenbaumTorsion.adicEval (hSJ a ha) g) :
    f = g := by
  by_contra hne
  have hsub : S ⊆ colemanUnitAdicEvalZeroSet J (f - g) := fun a ha ↦
    ⟨hSJ a ha, by rw [map_sub, heq a ha, sub_self]⟩
  exact hS ((colemanUnit_ncard_adicEval_zeroSet_le_lambdaInvariant hinj J
    (sub_ne_zero.mpr hne)).1.subset hsub)

section PadicComplexRoots

/-- Canonical ring inclusion `ℤ_[ℓ] →+* ℂ_[ℓ]`. -/
noncomputable def colemanUnitPadicIntToComplex (ℓ : ℕ) [Fact ℓ.Prime] : ℤ_[ℓ] →+* ℂ_[ℓ] :=
  (algebraMap ℚ_[ℓ] ℂ_[ℓ]).comp PadicInt.Coe.ringHom

/-- The set of all `ℓ`-power roots of unity in `ℂ_[ℓ]` is infinite. -/
theorem colemanUnit_infinite_primePowRootsOfUnity (ℓ : ℕ) [Fact ℓ.Prime] :
    {ζ : ℂ_[ℓ] | ∃ n : ℕ, ζ ^ ℓ ^ n = 1}.Infinite := by
  have hex : ∀ n : ℕ, ∃ ζ : ℂ_[ℓ], IsPrimitiveRoot ζ (ℓ ^ n) := fun n ↦ by
    have hpos : 0 < ℓ ^ n := pow_pos (Fact.out : ℓ.Prime).pos n
    have hdeg : 0 < (Polynomial.cyclotomic (ℓ ^ n) ℂ_[ℓ]).degree := by
      rw [Polynomial.degree_cyclotomic]
      exact_mod_cast Nat.totient_pos.mpr hpos
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic (ℓ ^ n) ℂ_[ℓ])
      (ne_of_gt hdeg)
    exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff (n := ℓ ^ n) (R := ℂ_[ℓ])).mp hζ⟩
  choose ζ hζ using hex
  refine Set.infinite_of_injective_forall_mem (f := ζ) ?_ (fun n ↦ ⟨n, (hζ n).pow_eq_one⟩)
  intro m n hmn
  have hord : orderOf (ζ m) = orderOf (ζ n) := congrArg orderOf hmn
  rw [(hζ m).eq_orderOf.symm, (hζ n).eq_orderOf.symm] at hord
  exact Nat.pow_right_injective (Fact.out : ℓ.Prime).two_le hord

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

/-- Every `ℓ^n`-th root of unity `ζ ∈ ℂ_[ℓ]` lies in the open unit ball around `1`:
`‖ζ - 1‖ < 1`. -/
theorem colemanUnit_norm_sub_one_lt_one_of_pow_prime_pow_eq_one {ζ : ℂ_[ℓ]} {n : ℕ}
    (hζ : ζ ^ ℓ ^ n = 1) : ‖ζ - 1‖ < 1 := by
  have hnorm_one : ‖ζ‖ = 1 := by
    have hp : ‖ζ‖ ^ ℓ ^ n = 1 := by rw [← norm_pow, hζ, norm_one]
    have hpos : 0 < ℓ ^ n := pow_pos (Fact.out : ℓ.Prime).pos n
    have hle1 : ‖ζ‖ ≤ 1 := by
      by_contra hgt
      have h1 : (1 : ℝ) < ‖ζ‖ ^ ℓ ^ n := one_lt_pow₀ (lt_of_not_ge hgt) hpos.ne'
      linarith
    have hge1 : 1 ≤ ‖ζ‖ := by
      by_contra hlt
      have h1 : ‖ζ‖ ^ ℓ ^ n < 1 := pow_lt_one₀ (norm_nonneg ζ) (lt_of_not_ge hlt) hpos.ne'
      linarith
    exact le_antisymm hle1 hge1
  let ζO : 𝓞_ℂ_[ℓ] := ⟨ζ, by
    rw [PadicComplexInt, Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe,
      PadicComplex.valuation_coe, hnorm_one]; simp⟩
  have hres : IsLocalRing.residue 𝓞_ℂ_[ℓ] (ζO - 1) = 0 := by
    apply eq_zero_of_pow_eq_zero (n := ℓ ^ n)
    have hsub_pow : (IsLocalRing.residue 𝓞_ℂ_[ℓ] ζO - 1) ^ ℓ ^ n =
        (IsLocalRing.residue 𝓞_ℂ_[ℓ] ζO) ^ ℓ ^ n - 1 := by
      rw [sub_pow_char_pow, one_pow]
    rw [map_sub, map_one, hsub_pow, ← map_pow]
    have hζO : ζO ^ ℓ ^ n = 1 := Subtype.ext (by simpa [ζO] using hζ)
    rw [hζO, map_one, sub_self]
  have hm := (IsLocalRing.residue_eq_zero_iff (ζO - 1)).1 hres
  have hv := (Valuation.mem_maximalIdeal_iff ℂ_[ℓ] (PadicComplex.valued ℓ).v).1 hm
  rw [← PadicComplex.valuation_coe]
  exact_mod_cast hv

/-- **Weierstrass root-count bound in `𝔪_ℂ_[ℓ]`**: any nonzero `f ∈ ℤ_[ℓ]⟦X⟧` has finitely many
zeros in the open unit ball `{x : ℂ_[ℓ] | ‖x‖ < 1}`, at most `f.lambdaInvariant`. -/
theorem colemanUnit_ncard_openUnitBall_zeroSet_le_lambdaInvariant {f : ℤ_[ℓ]⟦X⟧} (hf : f ≠ 0) :
    let ι := colemanUnitPadicIntToComplex ℓ
    {x : ℂ_[ℓ] | ‖x‖ < 1 ∧ PowerSeries.evalAt (PowerSeries.map ι f) x = 0}.Finite ∧
      {x : ℂ_[ℓ] | ‖x‖ < 1 ∧ PowerSeries.evalAt (PowerSeries.map ι f) x = 0}.ncard ≤
        f.lambdaInvariant := by
  classical
  dsimp only
  let ι := colemanUnitPadicIntToComplex ℓ
  have hι_inj : Function.Injective ι :=
    (algebraMap ℚ_[ℓ] ℂ_[ℓ]).injective.comp (fun _ _ h ↦ PadicInt.coe_inj.mp h)
  obtain ⟨m, P, w, -, hdeg, hP_dist, hF_eq⟩ :=
    PowerSeries.exists_pow_mul_distinguished_mul_unit (PadicInt.irreducible_p (p := ℓ)) hf
  let PC : ℂ_[ℓ][X] := P.map ι
  have hPC_mon : PC.Monic := hP_dist.monic.map ι
  have hrest : ∀ (h : ℤ_[ℓ]⟦X⟧) {x : ℂ_[ℓ]}, ‖x‖ < 1 →
      (PowerSeries.map ι h).IsRestricted ‖x‖ := fun h x hx ↦ by
    rw [PowerSeries.isRestricted_iff']
    refine squeeze_zero_norm' (a := fun n ↦ ‖x‖ ^ n)
      (Filter.Eventually.of_forall fun n ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg x) hx)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg x) n)),
      PowerSeries.coeff_map]
    have hcoeff_le : ‖ι (PowerSeries.coeff n h)‖ ≤ 1 := by
      change ‖algebraMap ℚ_[ℓ] ℂ_[ℓ] ((PowerSeries.coeff n h : ℤ_[ℓ]) : ℚ_[ℓ])‖ ≤ 1
      rw [norm_algebraMap']
      exact PadicInt.norm_le_one _
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg x) n) hcoeff_le
  have hsub : {x : ℂ_[ℓ] | ‖x‖ < 1 ∧ PowerSeries.evalAt (PowerSeries.map ι f) x = 0} ⊆
      (PC.roots.toFinset : Set ℂ_[ℓ]) := by
    rintro x ⟨hx, hev⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPC_mon.ne_zero,
      Polynomial.IsRoot.def]
    have hmap_eq : PowerSeries.map ι f =
        PowerSeries.C (ι ((ℓ : ℤ_[ℓ]) ^ m)) * PowerSeries.map ι (w : ℤ_[ℓ]⟦X⟧) *
          (PC : ℂ_[ℓ]⟦X⟧) := by
      rw [hF_eq, map_mul, map_mul, PowerSeries.map_C, Polynomial.polynomial_map_coe]
    have hrest_C : (PowerSeries.C (ι ((ℓ : ℤ_[ℓ]) ^ m))).IsRestricted ‖x‖ :=
      PowerSeries.isRestricted_C ‖x‖ _
    have hrest_w : (PowerSeries.map ι (w : ℤ_[ℓ]⟦X⟧)).IsRestricted ‖x‖ := hrest w.1 hx
    have hrest_winv : (PowerSeries.map ι (↑w⁻¹ : ℤ_[ℓ]⟦X⟧)).IsRestricted ‖x‖ := hrest w⁻¹.1 hx
    have hrest_PC : (PC : ℂ_[ℓ]⟦X⟧).IsRestricted ‖x‖ :=
      TauCeti.PowerSeries.isRestricted_polynomial PC
    have hw_ne : PowerSeries.evalAt (PowerSeries.map ι (w : ℤ_[ℓ]⟦X⟧)) x ≠ 0 := by
      intro hw0
      have h1 : PowerSeries.evalAt ((PowerSeries.map ι (w : ℤ_[ℓ]⟦X⟧)) *
          (PowerSeries.map ι (↑w⁻¹ : ℤ_[ℓ]⟦X⟧))) x = 1 := by
        rw [← map_mul, Units.mul_inv, map_one, PowerSeries.evalAt_one]
      rw [PowerSeries.IsRestricted.evalAt_mul hrest_w hrest_winv le_rfl, hw0, zero_mul] at h1
      exact zero_ne_one h1
    have hℓm_ne : ι ((ℓ : ℤ_[ℓ]) ^ m) ≠ 0 :=
      (map_ne_zero_iff ι hι_inj).mpr
        (pow_ne_zero m (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero))
    rw [hmap_eq, PowerSeries.IsRestricted.evalAt_mul (hrest_C.mul hrest_w) hrest_PC le_rfl,
      PowerSeries.IsRestricted.evalAt_mul hrest_C hrest_w le_rfl,
      PowerSeries.evalAt_C, PowerSeries.evalAt_coe] at hev
    simpa only [Algebra.algebraMap_self, RingHom.id_apply, Polynomial.aeval_def,
      Polynomial.eval₂_id] using (mul_eq_zero.mp hev).resolve_left (mul_ne_zero hℓm_ne hw_ne)
  have hfin : {x : ℂ_[ℓ] | ‖x‖ < 1 ∧ PowerSeries.evalAt (PowerSeries.map ι f) x = 0}.Finite :=
    (Finset.finite_toSet PC.roots.toFinset).subset hsub
  refine ⟨hfin, ?_⟩
  calc {x : ℂ_[ℓ] | ‖x‖ < 1 ∧ PowerSeries.evalAt (PowerSeries.map ι f) x = 0}.ncard
      ≤ (PC.roots.toFinset : Set ℂ_[ℓ]).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = PC.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ PC.roots.card := Multiset.toFinset_card_le _
    _ ≤ PC.natDegree := Polynomial.card_roots' PC
    _ = P.natDegree := hP_dist.monic.natDegree_map ι
    _ = f.lambdaInvariant := hdeg

/-- **Coleman Power-Series Uniqueness on `ℓ`-power roots of unity**: if two series
`f, g ∈ ℤ_[ℓ]⟦X⟧` evaluate identically at `ζ - 1` for infinitely many `ℓ`-power roots of unity
`ζ ∈ ℂ_[ℓ]`, then `f = g`. -/
theorem colemanUnit_uniqueness_of_infinite_rootsOfUnity {f g : ℤ_[ℓ]⟦X⟧} {S : Set ℂ_[ℓ]}
    (hS : S.Infinite) (hS_roots : ∀ ζ ∈ S, ∃ n : ℕ, ζ ^ ℓ ^ n = 1)
    (heq : ∀ ζ ∈ S,
      PowerSeries.evalAt (PowerSeries.map (colemanUnitPadicIntToComplex ℓ) f) (ζ - 1) =
        PowerSeries.evalAt (PowerSeries.map (colemanUnitPadicIntToComplex ℓ) g) (ζ - 1)) :
    f = g := by
  by_contra hne
  let ι := colemanUnitPadicIntToComplex ℓ
  have hsub : (fun ζ : ℂ_[ℓ] ↦ ζ - 1) '' S ⊆
      {x : ℂ_[ℓ] | ‖x‖ < 1 ∧ PowerSeries.evalAt (PowerSeries.map ι (f - g)) x = 0} := by
    rintro _ ⟨ζ, hζS, rfl⟩
    obtain ⟨n, hn⟩ := hS_roots ζ hζS
    have hx : ‖ζ - 1‖ < 1 := colemanUnit_norm_sub_one_lt_one_of_pow_prime_pow_eq_one hn
    refine ⟨hx, ?_⟩
    have hrest : ∀ h : ℤ_[ℓ]⟦X⟧, (PowerSeries.map ι h).IsRestricted ‖ζ - 1‖ := fun h ↦ by
      rw [PowerSeries.isRestricted_iff']
      refine squeeze_zero_norm' (a := fun k ↦ ‖ζ - 1‖ ^ k)
        (Filter.Eventually.of_forall fun k ↦ ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hx)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) k)),
        PowerSeries.coeff_map]
      have hc : ‖ι (PowerSeries.coeff k h)‖ ≤ 1 := by
        change ‖algebraMap ℚ_[ℓ] ℂ_[ℓ] ((PowerSeries.coeff k h : ℤ_[ℓ]) : ℚ_[ℓ])‖ ≤ 1
        rw [norm_algebraMap']
        exact PadicInt.norm_le_one _
      exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) k) hc
    rw [map_sub, sub_eq_add_neg,
      PowerSeries.IsRestricted.evalAt_add (hrest f) (hrest g).neg le_rfl,
      PowerSeries.evalAt_neg, heq ζ hζS, add_neg_cancel]
  have hinf : ((fun ζ : ℂ_[ℓ] ↦ ζ - 1) '' S).Infinite :=
    hS.image (sub_left_injective.injOn)
  exact hinf ((colemanUnit_ncard_openUnitBall_zeroSet_le_lambdaInvariant
    (sub_ne_zero.mpr hne)).1.subset hsub)

/-- **Finite-level Coleman uniqueness**: over any complete local ring `O` with `(ℓ : O) ∈ 𝔪_O`, if
`f, g ∈ O⟦X⟧` agree at infinitely many levels `n`, then `f = g`. -/
theorem colemanUnit_uniqueness_of_infinite_levels {O : Type*} [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (ℓ : O) ∈ maximalIdeal O) {f g : O⟦X⟧}
    {S : Set ℕ} (hS : S.Infinite)
    (heq : ∀ n ∈ S, TauCeti.Iwasawa.levelCoordinate hp n f =
      TauCeti.Iwasawa.levelCoordinate hp n g) :
    f = g := by
  apply TauCeti.Iwasawa.iwasawaCoordinate_injective hp
  ext m z
  obtain ⟨n, hnS, hmn⟩ := hS.exists_gt m
  have hle : m ≤ n := hmn.le
  simp only [TauCeti.Iwasawa.iwasawaCoordinate_apply]
  rw [← TauCeti.Iwasawa.levelTransition_levelCoordinate hp hle f,
    ← TauCeti.Iwasawa.levelTransition_levelCoordinate hp hle g, heq n hnS]

end PadicComplexRoots

end ColemanUniqueness

/-! ### 3. Coleman Derivative `D_col = (1 + T) d/dT`, Chain Rules, and Bernoulli Interpolation -/

section ColemanDerivative

/-- The **Coleman differential operator** `D_col = (1 + X) d/dX` on `R⟦X⟧`, given by
`PowerSeries.mahlerDerivation R`. -/
noncomputable def colemanUnitDeriv (R : Type*) [CommSemiring R] :
    Derivation R R⟦X⟧ R⟦X⟧ :=
  PowerSeries.mahlerDerivation R

theorem colemanUnit_deriv_apply {R : Type*} [CommSemiring R] (f : R⟦X⟧) :
    colemanUnitDeriv R f = (1 + X) * d⁄dX f :=
  PowerSeries.mahlerDerivation_apply f

/-- **Exact Leibniz rule** for `D_col`: `D_col (f * g) = D_col f * g + f * D_col g`. -/
theorem colemanUnit_deriv_mul {R : Type*} [CommSemiring R] (f g : R⟦X⟧) :
    colemanUnitDeriv R (f * g) =
      colemanUnitDeriv R f * g + f * colemanUnitDeriv R g := by
  rw [(colemanUnitDeriv R).leibniz f g, smul_eq_mul, smul_eq_mul, mul_comm g, add_comm]

/-- Power rule: `D_col ((1 + X)^n) = C n * (1 + X)^n`. -/
theorem colemanUnit_deriv_one_add_X_pow {R : Type*} [CommRing R] (n : ℕ) :
    colemanUnitDeriv R ((1 + X : R⟦X⟧) ^ n) = PowerSeries.C (n : R) * (1 + X : R⟦X⟧) ^ n := by
  induction n with
  | zero => simp [colemanUnitDeriv]
  | succ n ih =>
    rw [pow_succ, colemanUnit_deriv_mul, ih, colemanUnitDeriv, map_add,
      Derivation.map_one_eq_zero, PowerSeries.mahlerDerivation_X, zero_add]
    push_cast
    rw [map_add, map_one]
    ring

/-- Iterated power rule: `D_col^[k] ((1 + X)^n) = C (n^k) * (1 + X)^n`. -/
theorem colemanUnit_iterate_deriv_one_add_X_pow {R : Type*} [CommRing R] (k n : ℕ) :
    (colemanUnitDeriv R)^[k] ((1 + X : R⟦X⟧) ^ n) =
      PowerSeries.C ((n : R) ^ k) * (1 + X : R⟦X⟧) ^ n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, colemanUnit_deriv_mul,
      show colemanUnitDeriv R (PowerSeries.C ((n : R) ^ k)) = 0 from
        PowerSeries.mahlerDerivation_C _,
      zero_mul, zero_add, colemanUnit_deriv_one_add_X_pow, ← mul_assoc, ← map_mul, pow_succ]

/-- **Coleman logarithmic derivative** `u ↦ u⁻¹ * D_col u` on the unit group `R⟦X⟧ˣ`. -/
noncomputable def colemanUnitLogDeriv {R : Type*} [CommRing R] (u : R⟦X⟧ˣ) : R⟦X⟧ :=
  (↑u⁻¹ : R⟦X⟧) * colemanUnitDeriv R (u : R⟦X⟧)

/-- Additivity of the Coleman logarithmic derivative on units:
`logDeriv (u * v) = logDeriv u + logDeriv v`. -/
@[simp]
theorem colemanUnit_logDeriv_mul {R : Type*} [CommRing R] (u v : R⟦X⟧ˣ) :
    colemanUnitLogDeriv (u * v) = colemanUnitLogDeriv u + colemanUnitLogDeriv v := by
  dsimp only [colemanUnitLogDeriv]
  rw [mul_inv_rev, Units.val_mul, Units.val_mul, colemanUnit_deriv_mul]
  have hu : (↑u⁻¹ : R⟦X⟧) * (u : R⟦X⟧) = 1 := Units.inv_mul u
  have hv : (↑v⁻¹ : R⟦X⟧) * (v : R⟦X⟧) = 1 := Units.inv_mul v
  calc (↑v⁻¹ : R⟦X⟧) * (↑u⁻¹ : R⟦X⟧) *
          (colemanUnitDeriv R (u : R⟦X⟧) * (v : R⟦X⟧) +
            (u : R⟦X⟧) * colemanUnitDeriv R (v : R⟦X⟧))
      = ((↑v⁻¹ : R⟦X⟧) * (v : R⟦X⟧)) * ((↑u⁻¹ : R⟦X⟧) * colemanUnitDeriv R (u : R⟦X⟧)) +
          ((↑u⁻¹ : R⟦X⟧) * (u : R⟦X⟧)) * ((↑v⁻¹ : R⟦X⟧) * colemanUnitDeriv R (v : R⟦X⟧)) := by
        ring
    _ = (↑u⁻¹ : R⟦X⟧) * colemanUnitDeriv R (u : R⟦X⟧) +
          (↑v⁻¹ : R⟦X⟧) * colemanUnitDeriv R (v : R⟦X⟧) := by
        rw [hu, hv, one_mul, one_mul]

/-- The Coleman logarithmic derivative of `1 + X ∈ R⟦X⟧ˣ` is `1`. -/
theorem colemanUnit_logDeriv_one_add_X {R : Type*} [CommRing R] :
    let u : R⟦X⟧ˣ := (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp : IsUnit (constantCoeff
      (1 + X : R⟦X⟧)))).unit
    colemanUnitLogDeriv u = 1 := by
  dsimp only [colemanUnitLogDeriv]
  set u : R⟦X⟧ˣ := (PowerSeries.isUnit_iff_constantCoeff.mpr
    (by simp : IsUnit (constantCoeff (1 + X : R⟦X⟧)))).unit
  have hu : (u : R⟦X⟧) = 1 + X := IsUnit.unit_spec _
  rw [hu, colemanUnitDeriv, map_add, Derivation.map_one_eq_zero, PowerSeries.mahlerDerivation_X,
    zero_add, ← hu, Units.inv_mul]

/-! #### Chain Rules under Multiplicative Twist `τ_u` and Galois Dilation `σ_a` -/

private theorem colemanUnit_derivative_mem_ideal_pow {O : Type*} [CommRing O]
    (I : Ideal O⟦X⟧) : ∀ (n : ℕ) {f : O⟦X⟧}, f ∈ I ^ (n + 1) → d⁄dX f ∈ I ^ n := by
  intro n
  induction n with
  | zero => intro _ _; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ n ih =>
    intro f hf
    rw [pow_succ'] at hf
    refine Submodule.mul_induction_on hf (fun a ha b hb ↦ ?_) (fun x y hx hy ↦ ?_)
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine (I ^ (n + 1)).add_mem ?_ ?_
      · rw [pow_succ']
        exact Ideal.mul_mem_mul ha (ih hb)
      · exact Ideal.mul_mem_right _ (I ^ (n + 1)) hb
    · rw [map_add]
      exact (I ^ (n + 1)).add_mem hx hy

/-- **Chain rule for the ordinary derivative under `τ_u : T ↦ u(1 + T) - 1`**: over any complete
local ring `O` and `u ∈ 1 + 𝔪_O`, `d/dX (τ_u f) = C u * τ_u (d/dX f)`. -/
theorem colemanUnit_derivative_twistAlgHom {O : Type*} [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] {u : O} (hu : u - 1 ∈ maximalIdeal O) (f : O⟦X⟧) :
    d⁄dX (PaperLib.Iwasawa.CoatesLichtenbaumTorsion.twistAlgHom hu f) =
      PowerSeries.C u *
        PaperLib.Iwasawa.CoatesLichtenbaumTorsion.twistAlgHom hu (d⁄dX f) := by
  let τ := PaperLib.Iwasawa.CoatesLichtenbaumTorsion.twistAlgHom hu
  let M : Ideal O⟦X⟧ := maximalIdeal O⟦X⟧
  rw [IsHausdorff.eq_iff_smodEq (I := M)]
  intro n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  let P : O[X] := f.trunc (n + 1)
  have hτ_poly : d⁄dX (τ (P : O⟦X⟧)) = PowerSeries.C u * τ (d⁄dX (P : O⟦X⟧)) := by
    have hτ_eq : ∀ Q : O[X], τ (Q : O⟦X⟧) =
        ((Q.comp (Polynomial.C u * (1 + Polynomial.X) - 1) : O[X]) : O⟦X⟧) := fun Q ↦ by
      change PaperLib.Iwasawa.CoatesLichtenbaumTorsion.adicEval _ (Q : O⟦X⟧) = _
      rw [PaperLib.Iwasawa.CoatesLichtenbaumTorsion.adicEval_coe, Polynomial.aeval_eq_sum_range,
        Polynomial.comp, Polynomial.eval₂_eq_sum_range]
      change _ = (Polynomial.coeToPowerSeries.ringHom (R := O)) _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [PaperLib.Iwasawa.CoatesLichtenbaumTorsion.twistSeries_def, Algebra.smul_def,
        PowerSeries.algebraMap_eq]
    rw [hτ_eq P, PowerSeries.derivative_coe, PowerSeries.derivative_coe, hτ_eq P.derivative,
      Polynomial.derivative_comp, map_sub, Polynomial.derivative_one, sub_zero,
      Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add, map_add,
      Polynomial.derivative_one, Polynomial.derivative_X, zero_add, mul_one,
      Polynomial.coe_mul, Polynomial.coe_C, mul_comm]
  have hsub_fP : f - (P : O⟦X⟧) ∈ Ideal.span {(X : O⟦X⟧) ^ (n + 1)} := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    intro d hd
    simp [P, PowerSeries.coeff_trunc, hd]
  have hX_mem : (X : O⟦X⟧) ∈ M := Iwasawa.mem_maximalIdeal_of_constantCoeff_mem (by simp)
  have hτ_map_pow : ∀ k (h : O⟦X⟧), h ∈ M ^ k → τ h ∈ M ^ k := fun k h hh ↦ by
    have hmem : τ h ∈ (M ^ k).map (τ : O⟦X⟧ →+* O⟦X⟧) := Ideal.mem_map_of_mem _ hh
    rw [Ideal.map_pow] at hmem
    refine Ideal.pow_right_mono ?_ k hmem
    rw [Ideal.map_le_iff_le_comap]
    intro z hz
    exact PaperLib.Iwasawa.CoatesLichtenbaumTorsion.adicEval_mem_of_mem_maximalIdeal
      (fun r hr ↦ Iwasawa.mem_maximalIdeal_of_constantCoeff_mem (by simpa using hr))
      (PaperLib.Iwasawa.CoatesLichtenbaumTorsion.twistSeries_mem_maximalIdeal hu) hz
  have hfP_M : f - (P : O⟦X⟧) ∈ M ^ (n + 1) := by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hsub_fP
    rw [hq]
    exact Ideal.mul_mem_right q _ (Ideal.pow_mem_pow hX_mem (n + 1))
  have h1 : d⁄dX (τ f) - d⁄dX (τ (P : O⟦X⟧)) ∈ M ^ n := by
    rw [← map_sub, ← map_sub]
    exact colemanUnit_derivative_mem_ideal_pow M n (hτ_map_pow (n + 1) _ hfP_M)
  have h2 : PowerSeries.C u * τ (d⁄dX f) - PowerSeries.C u * τ (d⁄dX (P : O⟦X⟧)) ∈ M ^ n := by
    rw [← mul_sub, ← map_sub, ← map_sub]
    exact Ideal.mul_mem_left _ _
      (hτ_map_pow n _ (colemanUnit_derivative_mem_ideal_pow M n hfP_M))
  have htot := (M ^ n).sub_mem h1 h2
  rw [hτ_poly, sub_sub_sub_cancel_right] at htot
  exact htot

/-- **Twist invariance of the Coleman derivative**: since `τ_u(1 + T) = u(1 + T)` and
`d/dT (τ_u f) = u · τ_u(d/dT f)`, the operator `D_col = (1 + T) d/dT` commutes strictly with
`τ_u`: `D_col (τ_u f) = τ_u (D_col f)`. -/
theorem colemanUnit_deriv_twistAlgHom {O : Type*} [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] {u : O} (hu : u - 1 ∈ maximalIdeal O) (f : O⟦X⟧) :
    colemanUnitDeriv O (PaperLib.Iwasawa.CoatesLichtenbaumTorsion.twistAlgHom hu f) =
      PaperLib.Iwasawa.CoatesLichtenbaumTorsion.twistAlgHom hu (colemanUnitDeriv O f) := by
  rw [colemanUnit_deriv_apply, colemanUnit_deriv_apply, colemanUnit_derivative_twistAlgHom hu f,
    map_mul, PaperLib.Iwasawa.CoatesLichtenbaumTorsion.twistAlgHom_one_add_X]
  ring

/-- Iterated twist invariance: `D_col^[k] (τ_u f) = τ_u (D_col^[k] f)`. -/
theorem colemanUnit_iterate_deriv_twistAlgHom {O : Type*} [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] {u : O} (hu : u - 1 ∈ maximalIdeal O) (k : ℕ)
    (f : O⟦X⟧) :
    (colemanUnitDeriv O)^[k] (PaperLib.Iwasawa.CoatesLichtenbaumTorsion.twistAlgHom hu f) =
      PaperLib.Iwasawa.CoatesLichtenbaumTorsion.twistAlgHom hu ((colemanUnitDeriv O)^[k] f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      colemanUnit_deriv_twistAlgHom hu f, ih]

/-- Constant-coefficient evaluation formula:
`constantCoeff (D_col^[k] (τ_u f)) = evalAtMaximalIdeal (u - 1) (D_col^[k] f)`. -/
theorem colemanUnit_constantCoeff_iterate_deriv_twistAlgHom {O : Type*} [CommRing O]
    [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] {u : O} (hu : u - 1 ∈ maximalIdeal O)
    (k : ℕ) (f : O⟦X⟧) :
    constantCoeff ((colemanUnitDeriv O)^[k]
        (PaperLib.Iwasawa.CoatesLichtenbaumTorsion.twistAlgHom hu f)) =
      PaperLib.Iwasawa.CoatesLichtenbaumTorsion.evalAtMaximalIdeal hu
        ((colemanUnitDeriv O)^[k] f) := by
  rw [colemanUnit_iterate_deriv_twistAlgHom hu k f,
    ← PaperLib.Iwasawa.CoatesLichtenbaumTorsion.evalAtMaximalIdeal_zero]
  have hcomp := PaperLib.Iwasawa.CoatesLichtenbaumTorsion.comp_adicEval
    (J := maximalIdeal O⟦X⟧) (K := maximalIdeal O)
    (PaperLib.Iwasawa.CoatesLichtenbaumTorsion.twistSeries_mem_maximalIdeal hu)
    (PaperLib.Iwasawa.CoatesLichtenbaumTorsion.evalAtMaximalIdeal (maximalIdeal O).zero_mem)
    (fun z hz ↦ PaperLib.Iwasawa.CoatesLichtenbaumTorsion.evalAtMaximalIdeal_mem_maximalIdeal _ hz)
  have hev := DFunLike.congr_fun hcomp ((colemanUnitDeriv O)^[k] f)
  rw [AlgHom.comp_apply] at hev
  exact hev.trans (PaperLib.Iwasawa.CoatesLichtenbaumTorsion.adicEval_congr (by simp) _ hu _)

/-- **Exact Galois dilation chain rule** for `D_col` under `σ_a : T ↦ (1 + T)^a - 1` (`a : ℕ`):
`D_col (f((1 + T)^a - 1)) = C a * (D_col f)((1 + T)^a - 1)`. -/
theorem colemanUnit_deriv_subst_one_add_X_pow {R : Type*} [CommRing R] (a : ℕ) (f : R⟦X⟧) :
    colemanUnitDeriv R (f.subst ((1 + X : R⟦X⟧) ^ a - 1)) =
      PowerSeries.C (a : R) * (colemanUnitDeriv R f).subst ((1 + X : R⟦X⟧) ^ a - 1) := by
  have hs : HasSubst ((1 + X : R⟦X⟧) ^ a - 1) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [colemanUnit_deriv_apply, colemanUnit_deriv_apply, PowerSeries.derivative_subst hs]
  simp only [← PowerSeries.coe_substAlgHom hs, map_mul, map_add, map_one,
    PowerSeries.substAlgHom_X, add_sub_cancel]
  cases a with
  | zero => simp
  | succ a =>
    rw [map_sub, PowerSeries.derivative_one, sub_zero, PowerSeries.derivative_pow,
      Nat.add_sub_cancel, map_add, PowerSeries.derivative_one, PowerSeries.derivative_X, zero_add,
      mul_one, ← map_natCast PowerSeries.C]
    have hpow : (1 + X : R⟦X⟧) * (1 + X : R⟦X⟧) ^ a = (1 + X : R⟦X⟧) ^ (a + 1) := by
      rw [pow_succ']
    calc (1 + X : R⟦X⟧) * (PowerSeries.substAlgHom hs (d⁄dX f) *
            (PowerSeries.C ((a + 1 : ℕ) : R) * (1 + X) ^ a))
        = PowerSeries.C ((a + 1 : ℕ) : R) * ((1 + X) * (1 + X) ^ a) *
            PowerSeries.substAlgHom hs (d⁄dX f) := by ring
      _ = PowerSeries.C ((a + 1 : ℕ) : R) * ((1 + X) ^ (a + 1) *
            PowerSeries.substAlgHom hs (d⁄dX f)) := by rw [hpow, mul_assoc]

/-- Iterated Galois dilation chain rule:
`D_col^[k] (f((1 + T)^a - 1)) = C (a^k) * (D_col^[k] f)((1 + T)^a - 1)`. -/
theorem colemanUnit_iterate_deriv_subst_one_add_X_pow {R : Type*} [CommRing R] (k a : ℕ)
    (f : R⟦X⟧) :
    (colemanUnitDeriv R)^[k] (f.subst ((1 + X : R⟦X⟧) ^ a - 1)) =
      PowerSeries.C ((a : R) ^ k) *
        ((colemanUnitDeriv R)^[k] f).subst ((1 + X : R⟦X⟧) ^ a - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, colemanUnit_deriv_mul,
      show colemanUnitDeriv R (PowerSeries.C ((a : R) ^ k)) = 0 from
        PowerSeries.mahlerDerivation_C _,
      zero_mul, zero_add, colemanUnit_deriv_subst_one_add_X_pow, ← mul_assoc, ← map_mul, pow_succ]

/-- **Continuous `ℤ_[ℓ]`-dilation chain rule**: for any `a : ℤ_[ℓ]` and `f ∈ ℤ_[ℓ]⟦X⟧`,
`D_col (f((1 + T)^a - 1)) = C a * (D_col f)((1 + T)^a - 1)`. -/
theorem colemanUnit_deriv_subst_binomialSeries {ℓ : ℕ} [Fact ℓ.Prime] (a : ℤ_[ℓ])
    (f : ℤ_[ℓ]⟦X⟧) :
    colemanUnitDeriv ℤ_[ℓ] (f.subst (PowerSeries.binomialSeries ℤ_[ℓ] a - 1)) =
      PowerSeries.C a *
        (colemanUnitDeriv ℤ_[ℓ] f).subst (PowerSeries.binomialSeries ℤ_[ℓ] a - 1) := by
  open scoped PowerSeries.WithPiTopology in
  have hcont_D : Continuous (colemanUnitDeriv ℤ_[ℓ] : ℤ_[ℓ]⟦X⟧ → ℤ_[ℓ]⟦X⟧) := by
    refine continuous_pi_iff.mpr fun d ↦ ?_
    have hd : d = Finsupp.single () (d ()) := Finsupp.ext fun u ↦ by cases u; simp
    have heq : (fun g : ℤ_[ℓ]⟦X⟧ ↦ (colemanUnitDeriv ℤ_[ℓ] g) d) =
        fun g ↦ ((d () + 1 : ℕ) : ℤ_[ℓ]) * PowerSeries.coeff (d () + 1) g +
          (d () : ℤ_[ℓ]) * PowerSeries.coeff (d ()) g :=
      funext fun g ↦ by
        rw [hd]
        change PowerSeries.coeff (d ()) (colemanUnitDeriv ℤ_[ℓ] g) = _
        simpa [colemanUnitDeriv] using PowerSeries.coeff_mahlerDerivation g (d ())
    rw [heq]
    exact (continuous_const.mul (PowerSeries.WithPiTopology.continuous_coeff ℤ_[ℓ] (d () + 1))).add
      (continuous_const.mul (PowerSeries.WithPiTopology.continuous_coeff ℤ_[ℓ] (d ())))
  have hleft : Continuous fun x : ℤ_[ℓ] ↦
      colemanUnitDeriv ℤ_[ℓ] (f.subst (PowerSeries.binomialSeries ℤ_[ℓ] x - 1)) :=
    hcont_D.comp (continuous_const.powerSeries_subst_binomialSeries_sub_one continuous_id)
  have hright : Continuous fun x : ℤ_[ℓ] ↦
      PowerSeries.C x *
        (colemanUnitDeriv ℤ_[ℓ] f).subst (PowerSeries.binomialSeries ℤ_[ℓ] x - 1) :=
    PowerSeries.WithPiTopology.continuous_C.mul
      (continuous_const.powerSeries_subst_binomialSeries_sub_one continuous_id)
  exact congrFun (PadicInt.denseRange_natCast.equalizer hleft hright (funext fun m ↦ by
    simpa only [Function.comp_apply, PowerSeries.binomialSeries_nat] using
      colemanUnit_deriv_subst_one_add_X_pow m f)) a

private lemma colemanUnit_constantCoeff_subst_zero {R : Type*} [CommRing R] {a : R⟦X⟧}
    (ha : constantCoeff a = 0) (f : R⟦X⟧) :
    constantCoeff (f.subst a) = constantCoeff f := by
  rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero ha f,
    Algebra.algebraMap_self, RingHom.id_apply]

/-! #### Generalized Bernoulli Numbers and Twisted `D_col`-Interpolation at `k = 2m + 2 ≥ 6` -/

/-- **Generalized Bernoulli number** `B_{k, ψ} = F^{k - 1} ∑_{a = 1}^F ψ(a) B_k(a / F)` in
`ℂ_[ℓ]` attached to a Dirichlet character `ψ` of modulus `F`. -/
noncomputable def colemanUnitGenBernoulli {ℓ F : ℕ} [Fact ℓ.Prime] (k : ℕ)
    (ψ : DirichletCharacter ℂ_[ℓ] F) : ℂ_[ℓ] :=
  (F : ℂ_[ℓ]) ^ (k - 1) *
    ∑ a ∈ Finset.Icc 1 F,
      ψ (a : ZMod F) * (((Polynomial.bernoulli k).eval ((a : ℚ) / (F : ℚ)) : ℚ) : ℂ_[ℓ])

/-- **Raabe Euler-factor identity for generalized Bernoulli numbers**: for any modulus `F ≥ 1` and
`k ≥ 1`, removing multiples of `ℓ` from the modulus `ℓ * F` extracts the exact Euler factor
`(1 - ψ(ℓ) * ℓ^(k - 1)) * B_{k, ψ}`. -/
theorem colemanUnit_genBernoulli_eulerFactor {ℓ F : ℕ} [hℓ : Fact ℓ.Prime] [NeZero F]
    {k : ℕ} (hk : 1 ≤ k) (ψ : DirichletCharacter ℂ_[ℓ] F) :
    ((ℓ * F : ℕ) : ℂ_[ℓ]) ^ (k - 1) *
        ∑ a ∈ (Finset.Icc 1 (ℓ * F)).filter (fun a ↦ ¬ ℓ ∣ a),
          ψ (a : ZMod F) *
            (((Polynomial.bernoulli k).eval ((a : ℚ) / ((ℓ * F : ℕ) : ℚ)) : ℚ) : ℂ_[ℓ]) =
      (1 - ψ (ℓ : ZMod F) * (ℓ : ℂ_[ℓ]) ^ (k - 1)) * colemanUnitGenBernoulli k ψ := by
  have hℓpos : 0 < ℓ := hℓ.out.pos
  have hFpos : 0 < F := Nat.pos_of_ne_zero (NeZero.ne F)
  have hℓ0 : (ℓ : ℂ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr hℓpos.ne'
  set g : ℕ → ℂ_[ℓ] := fun a ↦
    ψ (a : ZMod F) * (((Polynomial.bernoulli k).eval ((a : ℚ) / ((ℓ * F : ℕ) : ℚ)) : ℚ) : ℂ_[ℓ])
  have hsplit : ∑ a ∈ Finset.Icc 1 (ℓ * F), g a =
      (∑ a ∈ (Finset.Icc 1 (ℓ * F)).filter (fun a ↦ ¬ ℓ ∣ a), g a) +
        ∑ a ∈ (Finset.Icc 1 (ℓ * F)).filter (fun a ↦ ℓ ∣ a), g a :=
    (Finset.sum_filter_not_add_sum_filter (Finset.Icc 1 (ℓ * F)) (fun a ↦ ℓ ∣ a) g).symm
  have hmult : ∑ a ∈ (Finset.Icc 1 (ℓ * F)).filter (fun a ↦ ℓ ∣ a), g a =
      ψ (ℓ : ZMod F) * ∑ b ∈ Finset.Icc 1 F,
        ψ (b : ZMod F) * (((Polynomial.bernoulli k).eval ((b : ℚ) / (F : ℚ)) : ℚ) : ℂ_[ℓ]) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun a _ ↦ a / ℓ) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      obtain ⟨b, rfl⟩ := ha.2
      rw [Nat.mul_div_cancel_left b hℓpos, Finset.mem_Icc]
      exact ⟨by nlinarith, by nlinarith⟩
    · intro a₁ ha₁ a₂ ha₂ hdiv
      obtain ⟨b₁, rfl⟩ := (Finset.mem_filter.mp ha₁).2
      obtain ⟨b₂, rfl⟩ := (Finset.mem_filter.mp ha₂).2
      rw [Nat.mul_div_cancel_left b₁ hℓpos, Nat.mul_div_cancel_left b₂ hℓpos] at hdiv
      rw [hdiv]
    · intro b hb
      rw [Finset.mem_Icc] at hb
      refine ⟨ℓ * b, ?_, Nat.mul_div_cancel_left b hℓpos⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by nlinarith, by nlinarith⟩, dvd_mul_right ℓ b⟩
    · intro a ha
      obtain ⟨b, rfl⟩ := (Finset.mem_filter.mp ha).2
      dsimp only [g]
      rw [Nat.mul_div_cancel_left b hℓpos, Nat.cast_mul, map_mul, mul_assoc]
      congr 2
      have hrat : ((ℓ * b : ℕ) : ℚ) / ((ℓ * F : ℕ) : ℚ) = (b : ℚ) / (F : ℚ) := by
        push_cast
        have hℓq : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓpos.ne'
        exact mul_div_mul_left (b : ℚ) (F : ℚ) hℓq
      rw [hrat]
  have hfull : (ℓ : ℂ_[ℓ]) ^ k * ∑ a ∈ Finset.Icc 1 (ℓ * F), g a =
      (ℓ : ℂ_[ℓ]) * ∑ r ∈ Finset.Icc 1 F,
        ψ (r : ZMod F) * (((Polynomial.bernoulli k).eval ((r : ℚ) / (F : ℚ)) : ℚ) : ℂ_[ℓ]) := by
    have hbij : ∑ a ∈ Finset.Icc 1 (ℓ * F), g a =
        ∑ r ∈ Finset.Icc 1 F, ∑ j ∈ Finset.range ℓ, g (r + j * F) := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun a _ ↦ ((a - 1) % F + 1, (a - 1) / F)) ?_ ?_ ?_ ?_
      · intro a ha
        rw [Finset.mem_Icc] at ha
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
        refine ⟨⟨by omega, by have := Nat.mod_lt (a - 1) hFpos; omega⟩, ?_⟩
        rw [Nat.div_lt_iff_lt_mul hFpos]
        omega
      · intro a₁ ha₁ a₂ ha₂ heq
        rw [Finset.mem_Icc] at ha₁ ha₂
        have hmod : (a₁ - 1) % F = (a₂ - 1) % F := by
          have := congrArg Prod.fst heq; omega
        have hdiv : (a₁ - 1) / F = (a₂ - 1) / F := congrArg Prod.snd heq
        have hmul : F * ((a₁ - 1) / F) = F * ((a₂ - 1) / F) := congrArg (F * ·) hdiv
        have h1 := Nat.div_add_mod (a₁ - 1) F
        have h2 := Nat.div_add_mod (a₂ - 1) F
        omega
      · rintro ⟨r, j⟩ hrj
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hrj
        refine ⟨r + j * F, ?_, ?_⟩
        · rw [Finset.mem_Icc]
          refine ⟨by nlinarith, ?_⟩
          have : j + 1 ≤ ℓ := hrj.2
          nlinarith
        · apply Prod.ext
          · have hsub : r + j * F - 1 = (r - 1) + j * F := by omega
            rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            omega
          · have hsub : r + j * F - 1 = (r - 1) + j * F := by omega
            rw [hsub, Nat.add_mul_div_right _ _ hFpos, Nat.div_eq_of_lt (by omega), zero_add]
      · intro a ha
        rw [Finset.mem_Icc] at ha
        dsimp only
        congr 1
        have h1 := Nat.mod_add_div (a - 1) F
        have hmul_comm : (a - 1) / F * F = F * ((a - 1) / F) := mul_comm _ _
        omega
    rw [hbij, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hψ_per : ∀ j ∈ Finset.range ℓ,
        g (r + j * F) = ψ (r : ZMod F) *
          (((Polynomial.bernoulli k).eval (((r : ℚ) / (F : ℚ) + (j : ℚ)) / (ℓ : ℚ)) : ℚ) :
            ℂ_[ℓ]) := fun j _ ↦ by
      dsimp only [g]
      have hmod : ((r + j * F : ℕ) : ZMod F) = (r : ZMod F) := by
        simp [Nat.cast_add, Nat.cast_mul]
      have hrat : ((r + j * F : ℕ) : ℚ) / ((ℓ * F : ℕ) : ℚ) =
          ((r : ℚ) / (F : ℚ) + (j : ℚ)) / (ℓ : ℚ) := by
        have hFq : (F : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hFpos.ne'
        have hℓq : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓpos.ne'
        push_cast
        field_simp [hFq, hℓq]
      rw [hmod, hrat]
    rw [Finset.sum_congr rfl hψ_per, ← Finset.mul_sum, mul_left_comm]
    have hraabe := congrArg (Rat.cast (K := ℂ_[ℓ]))
      (PadicComplex.bernoulli_mul_eq k ℓ hℓpos ((r : ℚ) / (F : ℚ)))
    simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_sum] at hraabe
    rw [hraabe, mul_left_comm]
  have hfull_div : (ℓ : ℂ_[ℓ]) ^ (k - 1) * ∑ a ∈ Finset.Icc 1 (ℓ * F), g a =
      ∑ r ∈ Finset.Icc 1 F,
        ψ (r : ZMod F) * (((Polynomial.bernoulli k).eval ((r : ℚ) / (F : ℚ)) : ℚ) : ℂ_[ℓ]) := by
    apply mul_left_cancel₀ hℓ0
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk]
    exact hfull
  rw [colemanUnitGenBernoulli, Nat.cast_mul, mul_pow]
  have hsub_eq :
      ∑ a ∈ (Finset.Icc 1 (ℓ * F)).filter (fun a ↦ ¬ ℓ ∣ a), g a =
        (∑ a ∈ Finset.Icc 1 (ℓ * F), g a) -
          ψ (ℓ : ZMod F) * ∑ b ∈ Finset.Icc 1 F,
            ψ (b : ZMod F) *
              (((Polynomial.bernoulli k).eval ((b : ℚ) / (F : ℚ)) : ℚ) : ℂ_[ℓ]) := by
    linear_combination -hsplit - hmult
  rw [hsub_eq, mul_sub]
  calc (ℓ : ℂ_[ℓ]) ^ (k - 1) * (F : ℂ_[ℓ]) ^ (k - 1) * (∑ a ∈ Finset.Icc 1 (ℓ * F), g a) -
          (ℓ : ℂ_[ℓ]) ^ (k - 1) * (F : ℂ_[ℓ]) ^ (k - 1) *
            (ψ (ℓ : ZMod F) * ∑ b ∈ Finset.Icc 1 F,
              ψ (b : ZMod F) *
                (((Polynomial.bernoulli k).eval ((b : ℚ) / (F : ℚ)) : ℚ) : ℂ_[ℓ]))
      = (F : ℂ_[ℓ]) ^ (k - 1) *
            ((ℓ : ℂ_[ℓ]) ^ (k - 1) * ∑ a ∈ Finset.Icc 1 (ℓ * F), g a) -
          (ψ (ℓ : ZMod F) * (ℓ : ℂ_[ℓ]) ^ (k - 1)) *
            ((F : ℂ_[ℓ]) ^ (k - 1) * ∑ b ∈ Finset.Icc 1 F,
              ψ (b : ZMod F) *
                (((Polynomial.bernoulli k).eval ((b : ℚ) / (F : ℚ)) : ℚ) : ℂ_[ℓ])) := by ring
    _ = (1 - ψ (ℓ : ZMod F) * (ℓ : ℂ_[ℓ]) ^ (k - 1)) *
          ((F : ℂ_[ℓ]) ^ (k - 1) * ∑ r ∈ Finset.Icc 1 F,
            ψ (r : ZMod F) *
              (((Polynomial.bernoulli k).eval ((r : ℚ) / (F : ℚ)) : ℚ) : ℂ_[ℓ])) := by
        rw [hfull_div]; ring

/-- **Coates–Wiles / Coleman logarithmic-derivative Bernoulli theorem** for smoothed cyclotomic
units `η_c = ∑_{j=0}^{c-1} (1 + X)^j ∈ ℤ_[ℓ]⟦X⟧ˣ` (`ℓ ∤ c`): for every `k ≥ 2`,
`constantCoeff (D_col^[k - 1] (logDeriv η_c)) = (c^k - 1) * B_k / k` in `ℚ_[ℓ]`. -/
theorem colemanUnit_cyclotomicLogDeriv_bernoulli {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {c : ℕ}
    (hc : ¬ ℓ ∣ c) {k : ℕ} (hk : 2 ≤ k) :
    let u : ℤ_[ℓ]⟦X⟧ˣ :=
      (cycNorm_isUnit_smoothedUnit (O := ℤ_[ℓ])
        (PadicInt.isUnit_natCast_of_coprime (hℓ.out.coprime_iff_not_dvd.mpr hc))).unit
    (((constantCoeff ((colemanUnitDeriv ℤ_[ℓ])^[k - 1] (colemanUnitLogDeriv u)) : ℤ_[ℓ]) :
        ℚ_[ℓ])) =
      (((c : ℚ) ^ k - 1) * bernoulli k / (k : ℚ) : ℚ) := by
  dsimp only
  set u : ℤ_[ℓ]⟦X⟧ˣ :=
    (cycNorm_isUnit_smoothedUnit (O := ℤ_[ℓ])
      (PadicInt.isUnit_natCast_of_coprime (hℓ.out.coprime_iff_not_dvd.mpr hc))).unit
  let ι : ℤ_[ℓ] →+* ℚ_[ℓ] := PadicInt.Coe.ringHom
  let L : ℚ_[ℓ]⟦X⟧ := PowerSeries.map ι (colemanUnitLogDeriv u)
  have hcast : (((constantCoeff ((colemanUnitDeriv ℤ_[ℓ])^[k - 1]
      (colemanUnitLogDeriv u)) : ℤ_[ℓ]) : ℚ_[ℓ])) =
      constantCoeff ((colemanUnitDeriv ℚ_[ℓ])^[k - 1] L) := by
    change ι (constantCoeff _) = _
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_map]
    exact congrArg (PowerSeries.coeff 0)
      (PowerSeries.map_iterate_mahlerDerivation ι (colemanUnitLogDeriv u) (k - 1))
  rw [hcast, show colemanUnitDeriv ℚ_[ℓ] = PowerSeries.mahlerDerivation ℚ_[ℓ] from rfl,
    PowerSeries.constantCoeff_iterate_mahlerDerivation]
  have hs_exp : HasSubst (PowerSeries.exp ℚ_[ℓ] - 1) :=
    PowerSeries.HasSubst.exp_sub_one (A := ℚ_[ℓ])
  let η : ℚ_[ℓ]⟦X⟧ := PowerSeries.map ι (u : ℤ_[ℓ]⟦X⟧)
  have hXη : (X : ℚ_[ℓ]⟦X⟧) * η = (1 + X : ℚ_[ℓ]⟦X⟧) ^ c - 1 := by
    have h1 := congrArg (PowerSeries.map ι) (cycNorm_X_mul_smoothedUnit ℤ_[ℓ] c)
    dsimp only [η]
    rw [show (u : ℤ_[ℓ]⟦X⟧) = cycNormSmoothedUnit ℤ_[ℓ] c from IsUnit.unit_spec _]
    simpa using h1
  have hη_unit : IsUnit η := (u.isUnit).map (PowerSeries.map ι)
  have hL_mul : η * L = colemanUnitDeriv ℚ_[ℓ] η := by
    dsimp only [L, η, colemanUnitLogDeriv]
    rw [← map_mul, ← mul_assoc, Units.mul_inv, one_mul, colemanUnitDeriv, colemanUnitDeriv,
      PowerSeries.map_mahlerDerivation]
  have hdiff_η : (1 + X : ℚ_[ℓ]⟦X⟧) * η + X * (colemanUnitDeriv ℚ_[ℓ] η) =
      PowerSeries.C (c : ℚ_[ℓ]) * (1 + X : ℚ_[ℓ]⟦X⟧) ^ c := by
    have hd := congrArg (colemanUnitDeriv ℚ_[ℓ]) hXη
    rw [colemanUnit_deriv_mul, map_sub, Derivation.map_one_eq_zero, sub_zero,
      show colemanUnitDeriv ℚ_[ℓ] X = 1 + X from PowerSeries.mahlerDerivation_X,
      colemanUnit_deriv_one_add_X_pow] at hd
    exact hd
  have hsubst_Xη : (PowerSeries.exp ℚ_[ℓ] - 1) * η.subst (PowerSeries.exp ℚ_[ℓ] - 1) =
      (PowerSeries.exp ℚ_[ℓ]) ^ c - 1 := by
    have hs := congrArg (PowerSeries.substAlgHom hs_exp) hXη
    simpa only [map_mul, map_sub, map_pow, map_add, map_one, PowerSeries.substAlgHom_X,
      add_sub_cancel, ← PowerSeries.coe_substAlgHom hs_exp] using hs
  have hsubst_diff : PowerSeries.exp ℚ_[ℓ] * η.subst (PowerSeries.exp ℚ_[ℓ] - 1) +
      (PowerSeries.exp ℚ_[ℓ] - 1) *
        (η.subst (PowerSeries.exp ℚ_[ℓ] - 1) * L.subst (PowerSeries.exp ℚ_[ℓ] - 1)) =
      PowerSeries.C (c : ℚ_[ℓ]) * (PowerSeries.exp ℚ_[ℓ]) ^ c := by
    have hs := congrArg (PowerSeries.substAlgHom hs_exp) hdiff_η
    rw [← hL_mul] at hs
    have hC : PowerSeries.substAlgHom hs_exp (PowerSeries.C (c : ℚ_[ℓ])) =
        PowerSeries.C (c : ℚ_[ℓ]) := AlgHom.commutes (PowerSeries.substAlgHom hs_exp) (c : ℚ_[ℓ])
    simpa only [map_add, map_mul, map_pow, map_one, PowerSeries.substAlgHom_X, add_sub_cancel, hC,
      ← PowerSeries.coe_substAlgHom hs_exp] using hs
  have hB1 : bernoulli'PowerSeries ℚ_[ℓ] * (PowerSeries.exp ℚ_[ℓ] - 1) =
      X * PowerSeries.exp ℚ_[ℓ] := bernoulli'PowerSeries_mul_exp_sub_one ℚ_[ℓ]
  have hBc : PowerSeries.rescale (c : ℚ_[ℓ]) (bernoulli'PowerSeries ℚ_[ℓ]) *
      ((PowerSeries.exp ℚ_[ℓ]) ^ c - 1) =
      PowerSeries.C (c : ℚ_[ℓ]) * X * (PowerSeries.exp ℚ_[ℓ]) ^ c := by
    have hr := congrArg (PowerSeries.rescale (c : ℚ_[ℓ])) hB1
    rw [map_mul, map_sub, map_one, map_mul, PowerSeries.rescale_X,
      ← PowerSeries.exp_pow_eq_rescale_exp] at hr
    exact hr
  have hXL_mul : (PowerSeries.exp ℚ_[ℓ] - 1) * η.subst (PowerSeries.exp ℚ_[ℓ] - 1) *
      (X * L.subst (PowerSeries.exp ℚ_[ℓ] - 1)) =
      (PowerSeries.exp ℚ_[ℓ] - 1) * η.subst (PowerSeries.exp ℚ_[ℓ] - 1) *
        (PowerSeries.rescale (c : ℚ_[ℓ]) (bernoulli'PowerSeries ℚ_[ℓ]) -
          bernoulli'PowerSeries ℚ_[ℓ]) := by
    calc (PowerSeries.exp ℚ_[ℓ] - 1) * η.subst (PowerSeries.exp ℚ_[ℓ] - 1) *
            (X * L.subst (PowerSeries.exp ℚ_[ℓ] - 1))
        = X * ((PowerSeries.exp ℚ_[ℓ] - 1) *
            (η.subst (PowerSeries.exp ℚ_[ℓ] - 1) * L.subst (PowerSeries.exp ℚ_[ℓ] - 1))) := by
          ring
      _ = X * (PowerSeries.C (c : ℚ_[ℓ]) * (PowerSeries.exp ℚ_[ℓ]) ^ c -
            PowerSeries.exp ℚ_[ℓ] * η.subst (PowerSeries.exp ℚ_[ℓ] - 1)) := by
          linear_combination X * hsubst_diff
      _ = PowerSeries.C (c : ℚ_[ℓ]) * X * (PowerSeries.exp ℚ_[ℓ]) ^ c -
            (X * PowerSeries.exp ℚ_[ℓ]) * η.subst (PowerSeries.exp ℚ_[ℓ] - 1) := by ring
      _ = PowerSeries.rescale (c : ℚ_[ℓ]) (bernoulli'PowerSeries ℚ_[ℓ]) *
            ((PowerSeries.exp ℚ_[ℓ]) ^ c - 1) -
            (bernoulli'PowerSeries ℚ_[ℓ] * (PowerSeries.exp ℚ_[ℓ] - 1)) *
              η.subst (PowerSeries.exp ℚ_[ℓ] - 1) := by rw [← hBc, ← hB1]
      _ = (PowerSeries.exp ℚ_[ℓ] - 1) * η.subst (PowerSeries.exp ℚ_[ℓ] - 1) *
            (PowerSeries.rescale (c : ℚ_[ℓ]) (bernoulli'PowerSeries ℚ_[ℓ]) -
              bernoulli'PowerSeries ℚ_[ℓ]) := by
          rw [← hsubst_Xη]; ring
  have hexp_ne : PowerSeries.exp ℚ_[ℓ] - 1 ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (PowerSeries.coeff 1) h0
    simp [PowerSeries.coeff_exp] at h1
  have hη_subst_ne : η.subst (PowerSeries.exp ℚ_[ℓ] - 1) ≠ 0 := by
    rw [← PowerSeries.coe_substAlgHom hs_exp]
    exact (hη_unit.map (PowerSeries.substAlgHom hs_exp)).ne_zero
  have hXL : X * L.subst (PowerSeries.exp ℚ_[ℓ] - 1) =
      PowerSeries.rescale (c : ℚ_[ℓ]) (bernoulli'PowerSeries ℚ_[ℓ]) -
        bernoulli'PowerSeries ℚ_[ℓ] :=
    mul_left_cancel₀ (mul_ne_zero hexp_ne hη_subst_ne) hXL_mul
  have hcoeff := congrArg (PowerSeries.coeff k) hXL
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  conv_lhs at hcoeff => rw [hk_eq, PowerSeries.coeff_succ_X_mul]
  rw [map_sub, PowerSeries.coeff_rescale, bernoulli'PowerSeries, PowerSeries.coeff_mk,
    ← bernoulli_eq_bernoulli'_of_ne_one (by omega)] at hcoeff
  rw [hcoeff]
  have hfac : ((k - 1).factorial : ℚ) * ((bernoulli k : ℚ) / (k.factorial : ℚ)) =
      bernoulli k / (k : ℚ) := by
    have hkf : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
      conv_lhs => rw [hk_eq, Nat.factorial_succ]
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_one]; ring
    have hfne : ((k - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hkne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hkf]
    field_simp [hfne, hkne]
  have hrat_eq : ((k - 1).factorial : ℚ_[ℓ]) *
      ((c : ℚ_[ℓ]) ^ k * (algebraMap ℚ ℚ_[ℓ] (bernoulli k / (k.factorial : ℚ))) -
        algebraMap ℚ ℚ_[ℓ] (bernoulli k / (k.factorial : ℚ))) =
      algebraMap ℚ ℚ_[ℓ] ((((c : ℚ) ^ k - 1) * bernoulli k / (k : ℚ))) := by
    have halg : algebraMap ℚ ℚ_[ℓ] ((k - 1).factorial : ℚ) = ((k - 1).factorial : ℚ_[ℓ]) := by
      simp
    have halg_c : algebraMap ℚ ℚ_[ℓ] ((c : ℚ) ^ k) = (c : ℚ_[ℓ]) ^ k := by simp
    rw [← halg, ← halg_c, ← map_mul, ← map_sub, ← map_mul]
    congr 1
    calc ((k - 1).factorial : ℚ) * ((c : ℚ) ^ k * (bernoulli k / (k.factorial : ℚ)) -
              bernoulli k / (k.factorial : ℚ))
        = ((c : ℚ) ^ k - 1) * (((k - 1).factorial : ℚ) * (bernoulli k / (k.factorial : ℚ))) := by
          ring
      _ = ((c : ℚ) ^ k - 1) * (bernoulli k / (k : ℚ)) := by rw [hfac]
      _ = ((c : ℚ) ^ k - 1) * bernoulli k / (k : ℚ) := by ring
  simpa only [Rat.cast_eq_id, eq_ratCast] using hrat_eq

/-- **`ℓ`-depleted Coleman logarithmic derivative at all even twists `k = 2m + 2 ≥ 6`**:
for odd `ℓ`, `ℓ ∤ c`, and `L_c^* = L_c(X) - L_c((1 + X)^ℓ - 1)`,
`constantCoeff (D_col^[k - 1] L_c^*) = (1 - c^k) * L_ℓ(1 - k, ω^k)`
for every even integer twist `k = 2 * m + 2 ≥ 6`. -/
theorem colemanUnit_cyclotomicLogDeriv_even_twist_ge_six {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (hodd : ℓ ≠ 2) {c : ℕ} (hc : ¬ ℓ ∣ c) {m : ℕ} (hm : 2 ≤ m) :
    let k := 2 * m + 2
    let u : ℤ_[ℓ]⟦X⟧ˣ :=
      (cycNorm_isUnit_smoothedUnit (O := ℤ_[ℓ])
        (PadicInt.isUnit_natCast_of_coprime (hℓ.out.coprime_iff_not_dvd.mpr hc))).unit
    let Lstar : ℤ_[ℓ]⟦X⟧ :=
      colemanUnitLogDeriv u - (colemanUnitLogDeriv u).subst ((1 + X : ℤ_[ℓ]⟦X⟧) ^ ℓ - 1)
    6 ≤ k ∧
      (((constantCoeff ((colemanUnitDeriv ℤ_[ℓ])^[k - 1] Lstar) : ℤ_[ℓ]) : ℚ_[ℓ]) : ℂ_[ℓ]) =
        (1 - (c : ℂ_[ℓ]) ^ k) *
          PadicComplex.padicLFunction ℓ (PadicComplex.teichmullerPow ℓ k) (1 - (k : ℂ_[ℓ])) := by
  dsimp only
  set k := 2 * m + 2
  refine ⟨by omega, ?_⟩
  have hk2 : 2 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  set u : ℤ_[ℓ]⟦X⟧ˣ :=
    (cycNorm_isUnit_smoothedUnit (O := ℤ_[ℓ])
      (PadicInt.isUnit_natCast_of_coprime (hℓ.out.coprime_iff_not_dvd.mpr hc))).unit
  have hlin : ∀ (n : ℕ) (a b : ℤ_[ℓ]⟦X⟧),
      (colemanUnitDeriv ℤ_[ℓ])^[n] (a - b) =
        (colemanUnitDeriv ℤ_[ℓ])^[n] a - (colemanUnitDeriv ℤ_[ℓ])^[n] b := by
    intro n
    induction n with
    | zero => intro a b; rfl
    | succ n ih =>
      intro a b
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, map_sub]
  have hsub_const : constantCoeff ((colemanUnitDeriv ℤ_[ℓ])^[k - 1]
      (colemanUnitLogDeriv u - (colemanUnitLogDeriv u).subst ((1 + X : ℤ_[ℓ]⟦X⟧) ^ ℓ - 1))) =
      (1 - (ℓ : ℤ_[ℓ]) ^ (k - 1)) *
        constantCoeff ((colemanUnitDeriv ℤ_[ℓ])^[k - 1] (colemanUnitLogDeriv u)) := by
    rw [hlin, map_sub, colemanUnit_iterate_deriv_subst_one_add_X_pow, map_mul, constantCoeff_C,
      colemanUnit_constantCoeff_subst_zero (by simp)]
    ring
  have hQ : (((constantCoeff ((colemanUnitDeriv ℤ_[ℓ])^[k - 1]
      (colemanUnitLogDeriv u - (colemanUnitLogDeriv u).subst ((1 + X : ℤ_[ℓ]⟦X⟧) ^ ℓ - 1))) :
        ℤ_[ℓ]) : ℚ_[ℓ])) =
      ((((1 - (ℓ : ℚ) ^ (k - 1)) * (((c : ℚ) ^ k - 1) * bernoulli k / (k : ℚ)) : ℚ) : ℚ_[ℓ])) := by
    rw [hsub_const, PadicInt.coe_mul, PadicInt.coe_sub, PadicInt.coe_one, PadicInt.coe_pow,
      PadicInt.coe_natCast, colemanUnit_cyclotomicLogDeriv_bernoulli (ℓ := ℓ) hc hk2]
    push_cast
    ring
  have hLp :=
    PaperLib.NumberTheory.StickelbergerSoule.padicLFunction_teichmullerPow_one_sub_eq_bernoulli
    (p := ℓ) hodd (k : ℤ) hk1 (by simp)
  rw [hQ, hLp]
  have hlift : ∀ q : ℚ, (((q : ℚ_[ℓ]) : ℂ_[ℓ])) = (q : ℂ_[ℓ]) := fun q ↦ by
    change (UniformSpace.Completion.coeRingHom : PadicAlgCl ℓ →+* ℂ_[ℓ])
      (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (q : ℚ_[ℓ])) = (q : ℂ_[ℓ])
    rw [map_ratCast, map_ratCast]
  rw [hlift]
  push_cast
  ring

/-- **Twisted Bernoulli generating power series** `H_ψ ∈ ℂ_[ℓ]⟦X⟧` attached to any nonprincipal
Dirichlet character `ψ : DirichletCharacter ℂ_[ℓ] F` (`F ≥ 1`), characterized by
`((1 + X)^F - 1) * H_ψ = ∑_{a=1}^F ψ(a) (1 + X)^a`. -/
noncomputable def colemanUnitCharBernoulliSeries {ℓ F : ℕ} [Fact ℓ.Prime] [NeZero F]
    (ψ : DirichletCharacter ℂ_[ℓ] F) : ℂ_[ℓ]⟦X⟧ :=
  let num : ℂ_[ℓ]⟦X⟧ :=
    ∑ a ∈ Finset.Icc 1 F, PowerSeries.C (ψ (a : ZMod F)) * (1 + X : ℂ_[ℓ]⟦X⟧) ^ a
  let denUnit : ℂ_[ℓ]⟦X⟧ˣ :=
    (cycNorm_isUnit_smoothedUnit (O := ℂ_[ℓ])
      (IsUnit.mk0 (F : ℂ_[ℓ]) (Nat.cast_ne_zero.mpr (NeZero.ne F)))).unit
  (PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) num) * (↑denUnit⁻¹ : ℂ_[ℓ]⟦X⟧)

/-- **Twisted `D_col`-interpolation matching generalized Bernoulli numbers `B_{k, ψ}`** at every
`k ≥ 1` (and in particular every even integer twist `k = 2m + 2 ≥ 6`): for any nonprincipal
Dirichlet character `ψ : DirichletCharacter ℂ_[ℓ] F` (`∑_{a=1}^F ψ(a) = 0`),
`constantCoeff (D_col^[k - 1] H_ψ) = B_{k, ψ} / k`, and for its `ℓ`-depletion
`H_ψ^* = H_ψ - C (ψ ℓ) * H_ψ((1 + X)^ℓ - 1)`,
`constantCoeff (D_col^[k - 1] H_ψ^*) = (1 - ψ(ℓ) * ℓ^(k - 1)) * B_{k, ψ} / k`. -/
theorem colemanUnit_charBernoulliSeries_eval {ℓ F : ℕ} [Fact ℓ.Prime] [NeZero F]
    {ψ : DirichletCharacter ℂ_[ℓ] F} (hsum0 : ∑ a ∈ Finset.Icc 1 F, ψ (a : ZMod F) = 0)
    {k : ℕ} (hk : 1 ≤ k) :
    let H := colemanUnitCharBernoulliSeries ψ
    let Hstar := H - PowerSeries.C (ψ (ℓ : ZMod F)) * H.subst ((1 + X : ℂ_[ℓ]⟦X⟧) ^ ℓ - 1)
    constantCoeff ((colemanUnitDeriv ℂ_[ℓ])^[k - 1] H) =
        colemanUnitGenBernoulli k ψ / (k : ℂ_[ℓ]) ∧
      constantCoeff ((colemanUnitDeriv ℂ_[ℓ])^[k - 1] Hstar) =
        (1 - ψ (ℓ : ZMod F) * (ℓ : ℂ_[ℓ]) ^ (k - 1)) *
          colemanUnitGenBernoulli k ψ / (k : ℂ_[ℓ]) := by
  dsimp only
  set H := colemanUnitCharBernoulliSeries ψ
  have hF0 : (F : ℂ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne F)
  have hk0 : (k : ℂ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hH_mul : ((1 + X : ℂ_[ℓ]⟦X⟧) ^ F - 1) * H =
      ∑ a ∈ Finset.Icc 1 F, PowerSeries.C (ψ (a : ZMod F)) * (1 + X : ℂ_[ℓ]⟦X⟧) ^ a := by
    let num : ℂ_[ℓ]⟦X⟧ :=
      ∑ a ∈ Finset.Icc 1 F, PowerSeries.C (ψ (a : ZMod F)) * (1 + X : ℂ_[ℓ]⟦X⟧) ^ a
    let denUnit : ℂ_[ℓ]⟦X⟧ˣ :=
      (cycNorm_isUnit_smoothedUnit (O := ℂ_[ℓ]) (IsUnit.mk0 (F : ℂ_[ℓ]) hF0)).unit
    have hden : (denUnit : ℂ_[ℓ]⟦X⟧) = cycNormSmoothedUnit ℂ_[ℓ] F := IsUnit.unit_spec _
    have hnum0 : constantCoeff num = 0 := by simp [num, hsum0]
    have hX_shift : X * (PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) num) = num := by
      ext n
      cases n with
      | zero => simpa using hnum0.symm
      | succ n => simp [PowerSeries.coeff_succ_X_mul]
    calc ((1 + X : ℂ_[ℓ]⟦X⟧) ^ F - 1) * H
        = (X * (denUnit : ℂ_[ℓ]⟦X⟧)) *
            ((PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) num) * (↑denUnit⁻¹ : ℂ_[ℓ]⟦X⟧)) := by
          rw [hden, cycNorm_X_mul_smoothedUnit]; rfl
      _ = (X * (PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) num)) *
            ((denUnit : ℂ_[ℓ]⟦X⟧) * (↑denUnit⁻¹ : ℂ_[ℓ]⟦X⟧)) := by
          ring
      _ = num := by rw [hX_shift, Units.mul_inv, mul_one]
  have hs_exp : HasSubst (PowerSeries.exp ℂ_[ℓ] - 1) :=
    PowerSeries.HasSubst.exp_sub_one (A := ℂ_[ℓ])
  have hsubst_H : ((PowerSeries.exp ℂ_[ℓ]) ^ F - 1) * H.subst (PowerSeries.exp ℂ_[ℓ] - 1) =
      ∑ a ∈ Finset.Icc 1 F, PowerSeries.C (ψ (a : ZMod F)) * (PowerSeries.exp ℂ_[ℓ]) ^ a := by
    have h := congrArg (PowerSeries.substAlgHom hs_exp) hH_mul
    have hC : ∀ r : ℂ_[ℓ], PowerSeries.substAlgHom hs_exp (PowerSeries.C r) = PowerSeries.C r :=
      fun r ↦ AlgHom.commutes (PowerSeries.substAlgHom hs_exp) r
    simpa only [map_mul, map_sub, map_pow, map_add, map_one, map_sum, PowerSeries.substAlgHom_X,
      add_sub_cancel, hC, ← PowerSeries.coe_substAlgHom hs_exp] using h
  let Bser : ℂ_[ℓ]⟦X⟧ := PowerSeries.mk fun n ↦
    (F : ℂ_[ℓ]) ^ n *
      (∑ a ∈ Finset.Icc 1 F,
        ψ (a : ZMod F) * (((Polynomial.bernoulli n).eval ((a : ℚ) / (F : ℚ)) : ℚ) : ℂ_[ℓ])) /
      (n.factorial : ℂ_[ℓ])
  have hBser_mul : Bser * ((PowerSeries.exp ℂ_[ℓ]) ^ F - 1) =
      PowerSeries.C (F : ℂ_[ℓ]) * X *
        ∑ a ∈ Finset.Icc 1 F, PowerSeries.C (ψ (a : ZMod F)) * (PowerSeries.exp ℂ_[ℓ]) ^ a := by
    have hterm : ∀ a ∈ Finset.Icc 1 F,
        PowerSeries.C (ψ (a : ZMod F)) *
          PowerSeries.rescale (F : ℂ_[ℓ])
            (PowerSeries.mk fun n ↦
              Polynomial.aeval (((a : ℚ) / (F : ℚ) : ℚ) : ℂ_[ℓ])
                ((1 / (n.factorial : ℚ)) • Polynomial.bernoulli n)) *
          ((PowerSeries.exp ℂ_[ℓ]) ^ F - 1) =
        PowerSeries.C (F : ℂ_[ℓ]) * X *
          (PowerSeries.C (ψ (a : ZMod F)) * (PowerSeries.exp ℂ_[ℓ]) ^ a) := by
      intro a _
      have hgen := congrArg (PowerSeries.rescale (F : ℂ_[ℓ]))
        (Polynomial.bernoulli_generating_function (A := ℂ_[ℓ]) (((a : ℚ) / (F : ℚ) : ℚ) : ℂ_[ℓ]))
      rw [map_mul, map_sub, map_one, map_mul, PowerSeries.rescale_X,
        ← PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.rescale_rescale] at hgen
      have hFa : (((a : ℚ) / (F : ℚ) : ℚ) : ℂ_[ℓ]) * (F : ℂ_[ℓ]) = (a : ℂ_[ℓ]) := by
        simp only [Rat.cast_div, Rat.cast_natCast]
        exact div_mul_cancel₀ (a : ℂ_[ℓ]) hF0
      rw [hFa, ← PowerSeries.exp_pow_eq_rescale_exp] at hgen
      calc PowerSeries.C (ψ (a : ZMod F)) * _ * ((PowerSeries.exp ℂ_[ℓ]) ^ F - 1)
          = PowerSeries.C (ψ (a : ZMod F)) *
              (PowerSeries.rescale (F : ℂ_[ℓ]) _ * ((PowerSeries.exp ℂ_[ℓ]) ^ F - 1)) := by ring
        _ = PowerSeries.C (ψ (a : ZMod F)) *
              (PowerSeries.C (F : ℂ_[ℓ]) * X * (PowerSeries.exp ℂ_[ℓ]) ^ a) := by rw [hgen]
        _ = PowerSeries.C (F : ℂ_[ℓ]) * X *
              (PowerSeries.C (ψ (a : ZMod F)) * (PowerSeries.exp ℂ_[ℓ]) ^ a) := by ring
    have hsum_eq : Bser = ∑ a ∈ Finset.Icc 1 F,
        PowerSeries.C (ψ (a : ZMod F)) *
          PowerSeries.rescale (F : ℂ_[ℓ])
            (PowerSeries.mk fun n ↦
              Polynomial.aeval (((a : ℚ) / (F : ℚ) : ℚ) : ℂ_[ℓ])
                ((1 / (n.factorial : ℚ)) • Polynomial.bernoulli n)) := by
      ext n
      rw [PowerSeries.coeff_mk, map_sum]
      have hinner : ∀ a ∈ Finset.Icc 1 F,
          PowerSeries.coeff n (PowerSeries.C (ψ (a : ZMod F)) *
            PowerSeries.rescale (F : ℂ_[ℓ])
              (PowerSeries.mk fun m ↦
                Polynomial.aeval (((a : ℚ) / (F : ℚ) : ℚ) : ℂ_[ℓ])
                  ((1 / (m.factorial : ℚ)) • Polynomial.bernoulli m))) =
          (F : ℂ_[ℓ]) ^ n *
            (ψ (a : ZMod F) * (((Polynomial.bernoulli n).eval ((a : ℚ) / (F : ℚ)) : ℚ) : ℂ_[ℓ])) /
            (n.factorial : ℂ_[ℓ]) := fun a _ ↦ by
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_mk,
          Polynomial.smul_eq_C_mul, map_mul, Polynomial.aeval_C, eq_ratCast,
          show Polynomial.aeval (((a : ℚ) / (F : ℚ) : ℚ) : ℂ_[ℓ]) (Polynomial.bernoulli n) =
            (((Polynomial.bernoulli n).eval ((a : ℚ) / (F : ℚ)) : ℚ) : ℂ_[ℓ]) by
            rw [Polynomial.aeval_def,
              show (algebraMap ℚ ℂ_[ℓ]) = Rat.castHom ℂ_[ℓ] from
                RingHom.ext fun q ↦ eq_ratCast (algebraMap ℚ ℂ_[ℓ]) q]
            have h := (Polynomial.hom_eval₂ (Polynomial.bernoulli n) (RingHom.id ℚ)
              (Rat.castHom ℂ_[ℓ]) ((a : ℚ) / (F : ℚ))).symm
            rw [RingHom.comp_id] at h
            exact h]
        push_cast
        ring
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_div, ← Finset.mul_sum]
    rw [hsum_eq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl hterm
  have hexpF_ne : (PowerSeries.exp ℂ_[ℓ]) ^ F - 1 ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (PowerSeries.coeff 1) h0
    rw [PowerSeries.exp_pow_eq_rescale_exp, map_sub, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, PowerSeries.coeff_one] at h1
    simp [hF0] at h1
  have hXH_eq : PowerSeries.C (F : ℂ_[ℓ]) * (X * H.subst (PowerSeries.exp ℂ_[ℓ] - 1)) = Bser := by
    apply mul_right_cancel₀ hexpF_ne
    calc PowerSeries.C (F : ℂ_[ℓ]) * (X * H.subst (PowerSeries.exp ℂ_[ℓ] - 1)) *
            ((PowerSeries.exp ℂ_[ℓ]) ^ F - 1)
        = PowerSeries.C (F : ℂ_[ℓ]) * X *
            (((PowerSeries.exp ℂ_[ℓ]) ^ F - 1) * H.subst (PowerSeries.exp ℂ_[ℓ] - 1)) := by ring
      _ = PowerSeries.C (F : ℂ_[ℓ]) * X *
            ∑ a ∈ Finset.Icc 1 F, PowerSeries.C (ψ (a : ZMod F)) * (PowerSeries.exp ℂ_[ℓ]) ^ a := by
          rw [hsubst_H]
      _ = Bser * ((PowerSeries.exp ℂ_[ℓ]) ^ F - 1) := hBser_mul.symm
  have hmain : constantCoeff ((colemanUnitDeriv ℂ_[ℓ])^[k - 1] H) =
      colemanUnitGenBernoulli k ψ / (k : ℂ_[ℓ]) := by
    rw [show colemanUnitDeriv ℂ_[ℓ] = PowerSeries.mahlerDerivation ℂ_[ℓ] from rfl,
      PowerSeries.constantCoeff_iterate_mahlerDerivation]
    have hcoeff := congrArg (PowerSeries.coeff k) hXH_eq
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    conv_lhs at hcoeff => rw [PowerSeries.coeff_C_mul, hk_eq, PowerSeries.coeff_succ_X_mul]
    rw [PowerSeries.coeff_mk] at hcoeff
    have hkf : (k.factorial : ℂ_[ℓ]) = (k : ℂ_[ℓ]) * ((k - 1).factorial : ℂ_[ℓ]) := by
      conv_lhs => rw [hk_eq, Nat.factorial_succ]
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk, Nat.cast_one]; ring
    have hfac_ne : ((k - 1).factorial : ℂ_[ℓ]) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpowF : (F : ℂ_[ℓ]) ^ k = (F : ℂ_[ℓ]) * (F : ℂ_[ℓ]) ^ (k - 1) := by
      conv_lhs => rw [hk_eq, pow_succ']
    apply mul_left_cancel₀ hF0
    calc (F : ℂ_[ℓ]) * (((k - 1).factorial : ℂ_[ℓ]) *
            PowerSeries.coeff (k - 1) (H.subst (PowerSeries.exp ℂ_[ℓ] - 1)))
        = ((k - 1).factorial : ℂ_[ℓ]) *
            ((F : ℂ_[ℓ]) * PowerSeries.coeff (k - 1) (H.subst (PowerSeries.exp ℂ_[ℓ] - 1))) := by
          ring
      _ = ((k - 1).factorial : ℂ_[ℓ]) *
            ((F : ℂ_[ℓ]) ^ k *
              (∑ a ∈ Finset.Icc 1 F,
                ψ (a : ZMod F) *
                  (((Polynomial.bernoulli k).eval ((a : ℚ) / (F : ℚ)) : ℚ) : ℂ_[ℓ])) /
              (k.factorial : ℂ_[ℓ])) := by rw [hcoeff]
      _ = (F : ℂ_[ℓ]) * (colemanUnitGenBernoulli k ψ / (k : ℂ_[ℓ])) := by
          rw [colemanUnitGenBernoulli, hpowF, hkf]
          field_simp [hF0, hk0, hfac_ne]
  refine ⟨hmain, ?_⟩
  have hlin : ∀ (n : ℕ) (a b : ℂ_[ℓ]⟦X⟧),
      (colemanUnitDeriv ℂ_[ℓ])^[n] (a - b) =
        (colemanUnitDeriv ℂ_[ℓ])^[n] a - (colemanUnitDeriv ℂ_[ℓ])^[n] b := by
    intro n
    induction n with
    | zero => intro a b; rfl
    | succ n ih =>
      intro a b
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, map_sub]
  have hCmul : ∀ (n : ℕ) (α : ℂ_[ℓ]) (g : ℂ_[ℓ]⟦X⟧),
      (colemanUnitDeriv ℂ_[ℓ])^[n] (PowerSeries.C α * g) =
        PowerSeries.C α * (colemanUnitDeriv ℂ_[ℓ])^[n] g := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro α g
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, colemanUnit_deriv_mul,
        show colemanUnitDeriv ℂ_[ℓ] (PowerSeries.C α) = 0 from PowerSeries.mahlerDerivation_C _,
        zero_mul, zero_add]
  rw [hlin, hCmul, colemanUnit_iterate_deriv_subst_one_add_X_pow, map_sub, map_mul, map_mul,
    constantCoeff_C, constantCoeff_C, colemanUnit_constantCoeff_subst_zero (by simp), hmain]
  ring

/-- Specialization of `colemanUnit_charBernoulliSeries_eval` to all even integer twists
`k = 2 * m + 2 ≥ 6`. -/
theorem colemanUnit_charBernoulliSeries_even_twist_ge_six {ℓ F : ℕ} [Fact ℓ.Prime] [NeZero F]
    {ψ : DirichletCharacter ℂ_[ℓ] F} (hsum0 : ∑ a ∈ Finset.Icc 1 F, ψ (a : ZMod F) = 0)
    {m : ℕ} (hm : 2 ≤ m) :
    let k := 2 * m + 2
    let H := colemanUnitCharBernoulliSeries ψ
    let Hstar := H - PowerSeries.C (ψ (ℓ : ZMod F)) * H.subst ((1 + X : ℂ_[ℓ]⟦X⟧) ^ ℓ - 1)
    6 ≤ k ∧
      constantCoeff ((colemanUnitDeriv ℂ_[ℓ])^[k - 1] Hstar) =
        (1 - ψ (ℓ : ZMod F) * (ℓ : ℂ_[ℓ]) ^ (k - 1)) *
          colemanUnitGenBernoulli k ψ / (k : ℂ_[ℓ]) :=
  ⟨by omega, (colemanUnit_charBernoulliSeries_eval hsum0 (by omega : 1 ≤ 2 * m + 2)).2⟩

end ColemanDerivative

/-! ### 4. Ground Realizations over `ℤ_[11]⟦X⟧` and Finite-Level Sharpness -/

section GroundAndSharpness

/-- **Ground realization 1 (`ℓ = 11`, `1 + X`)**: concrete 0-hypothesis verification on
`ℤ_[11]⟦X⟧` that `1 + X` is a unit fixed by `N_coleman`, fixed by `D_col`, with
`logDeriv (1 + X) = 1` and Weierstrass `lambdaInvariant = 0`. -/
theorem colemanUnit_ground_eleven_one_add_X :
    have _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    let hp : (11 : ℤ_[11]) ∈ maximalIdeal ℤ_[11] := (mem_maximalIdeal _).mpr PadicInt.p_nonunit
    let u : ℤ_[11]⟦X⟧ˣ := (PowerSeries.isUnit_iff_constantCoeff.mpr
      (by simp : IsUnit (constantCoeff (1 + X : ℤ_[11]⟦X⟧)))).unit
    cycNormColemanNorm hp (1 + X : ℤ_[11]⟦X⟧) = 1 + X ∧
      colemanUnitDeriv ℤ_[11] (1 + X : ℤ_[11]⟦X⟧) = 1 + X ∧
      colemanUnitLogDeriv u = 1 ∧
      (1 + X : ℤ_[11]⟦X⟧).lambdaInvariant = 0 := by
  let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  let hp : (11 : ℤ_[11]) ∈ maximalIdeal ℤ_[11] := (mem_maximalIdeal _).mpr PadicInt.p_nonunit
  refine ⟨cycNorm_colemanNorm_one_add_X_of_odd hp (by decide), ?_,
    colemanUnit_logDeriv_one_add_X, ?_⟩
  · simpa using colemanUnit_deriv_one_add_X_pow (R := ℤ_[11]) 1
  · exact PowerSeries.lambdaInvariant_eq_zero_of_isUnit
      (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp))

/-- **Ground realization 2 (`ℓ = 11`, `(1 + X)^2 - 1` and smoothed cyclotomic unit `η_2 = 2 + X`)**:
concrete 0-hypothesis verification that `N_coleman((1 + X)^2 - 1) = (1 + X)^2 - 1`,
`N_coleman(η_2) = η_2`, and `constantCoeff (D_col^[5] (logDeriv η_2)) = (2^6 - 1) * B_6 / 6 = 1/4`
at the minimal even twist `k = 6`. -/
theorem colemanUnit_ground_eleven_cyclotomic_unit :
    have _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    let hp : (11 : ℤ_[11]) ∈ maximalIdeal ℤ_[11] := (mem_maximalIdeal _).mpr PadicInt.p_nonunit
    let u2 : ℤ_[11]⟦X⟧ˣ :=
      (cycNorm_isUnit_smoothedUnit (O := ℤ_[11])
        (PadicInt.isUnit_natCast_of_coprime (p := 11) (n := 2) (by decide))).unit
    cycNormColemanNorm hp ((1 + X : ℤ_[11]⟦X⟧) ^ 2 - 1) = (1 + X : ℤ_[11]⟦X⟧) ^ 2 - 1 ∧
      cycNormColemanNorm hp (cycNormSmoothedUnit ℤ_[11] 2) = cycNormSmoothedUnit ℤ_[11] 2 ∧
      (((constantCoeff ((colemanUnitDeriv ℤ_[11])^[5] (colemanUnitLogDeriv u2)) : ℤ_[11]) :
          ℚ_[11])) =
        (((2 : ℚ) ^ 6 - 1) * bernoulli 6 / (6 : ℚ) : ℚ) := by
  let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  let hp : (11 : ℤ_[11]) ∈ maximalIdeal ℤ_[11] := (mem_maximalIdeal _).mpr PadicInt.p_nonunit
  exact ⟨cycNorm_colemanNorm_one_add_X_pow_sub_one hp (by decide) (by decide),
    cycNorm_colemanNorm_smoothedUnit hp (by decide) (by decide),
    colemanUnit_cyclotomicLogDeriv_bernoulli (ℓ := 11) (c := 2) (by decide) (k := 6) (by decide)⟩

/-- **Ground realization 3 (`ℓ = 11`, linear `X - 11` and quadratic `X^2 + 11 X + 11`)**:
concrete 0-hypothesis Weierstrass `lambdaInvariant` and root-count verifications on `ℤ_[11]⟦X⟧`. -/
theorem colemanUnit_ground_eleven_linear_quadratic :
    have _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    let f1 : ℤ_[11]⟦X⟧ := X - PowerSeries.C (11 : ℤ_[11])
    let f2 : ℤ_[11]⟦X⟧ := X ^ 2 + PowerSeries.C (11 : ℤ_[11]) * X + PowerSeries.C (11 : ℤ_[11])
    f1 ≠ 0 ∧ f1.lambdaInvariant = 1 ∧
      PaperLib.Iwasawa.CoatesLichtenbaumTorsion.evalAtMaximalIdeal
        ((mem_maximalIdeal _).mpr (PadicInt.p_nonunit (p := 11))) f1 = 0 ∧
      (colemanUnitAdicEvalZeroSet (maximalIdeal ℤ_[11]) f1).ncard ≤ 1 ∧
      f2 ≠ 0 ∧ f2.lambdaInvariant = 2 ∧
      (colemanUnitAdicEvalZeroSet (maximalIdeal ℤ_[11]) f2).ncard ≤ 2 := by
  let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  let f1 : ℤ_[11]⟦X⟧ := X - PowerSeries.C (11 : ℤ_[11])
  let f2 : ℤ_[11]⟦X⟧ := X ^ 2 + PowerSeries.C (11 : ℤ_[11]) * X + PowerSeries.C (11 : ℤ_[11])
  have hp_mem : (11 : ℤ_[11]) ∈ maximalIdeal ℤ_[11] := (mem_maximalIdeal _).mpr PadicInt.p_nonunit
  have h1_ne : f1 ≠ 0 := fun h0 ↦ by
    have hc := congrArg (PowerSeries.coeff 1) h0
    simp [f1] at hc
  have h2_ne : f2 ≠ 0 := fun h0 ↦ by
    have hc := congrArg (PowerSeries.coeff 2) h0
    simp [f2, PowerSeries.coeff_X_pow] at hc
  have hP1_dist : (Polynomial.X - Polynomial.C (11 : ℤ_[11])).IsDistinguishedAt
      (maximalIdeal ℤ_[11]) := by
    refine ⟨⟨fun {k} hk ↦ ?_⟩, Polynomial.monic_X_sub_C _⟩
    rw [Polynomial.natDegree_X_sub_C] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    simpa using (maximalIdeal ℤ_[11]).neg_mem hp_mem
  have hP2_dist : (Polynomial.X ^ 2 + Polynomial.C (11 : ℤ_[11]) * Polynomial.X +
      Polynomial.C (11 : ℤ_[11])).IsDistinguishedAt (maximalIdeal ℤ_[11]) := by
    have hdeg_lin : (Polynomial.C (11 : ℤ_[11]) * Polynomial.X).degree <
        (Polynomial.X ^ 2 : ℤ_[11][X]).degree := by
      have h1 : (Polynomial.C (11 : ℤ_[11]) * Polynomial.X).degree ≤ 1 :=
        (Polynomial.degree_mul_le _ _).trans <|
          (add_le_add Polynomial.degree_C_le (by simp)).trans_eq (zero_add 1)
      exact h1.trans_lt (by rw [Polynomial.degree_X_pow]; norm_num)
    have hmon : (Polynomial.X ^ 2 + Polynomial.C (11 : ℤ_[11]) * Polynomial.X +
        Polynomial.C (11 : ℤ_[11])).Monic := by
      refine Polynomial.Monic.add_of_left
        (Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2) hdeg_lin) ?_
      refine Polynomial.degree_C_le.trans_lt ?_
      rw [Polynomial.degree_add_eq_left_of_degree_lt hdeg_lin, Polynomial.degree_X_pow]; norm_num
    have hdeg2 : (Polynomial.X ^ 2 + Polynomial.C (11 : ℤ_[11]) * Polynomial.X +
        Polynomial.C (11 : ℤ_[11])).natDegree = 2 := by
      have h1 : (Polynomial.X ^ 2 + Polynomial.C (11 : ℤ_[11]) * Polynomial.X).natDegree = 2 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
          ((Polynomial.natDegree_mul_le).trans_lt (by simp)), Polynomial.natDegree_X_pow]
      have h2 : (Polynomial.C (11 : ℤ_[11])).natDegree <
          (Polynomial.X ^ 2 + Polynomial.C (11 : ℤ_[11]) * Polynomial.X).natDegree := by
        rw [Polynomial.natDegree_C, h1]; norm_num
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h2, h1]
    refine ⟨⟨fun {k} hk ↦ ?_⟩, hmon⟩
    rw [hdeg2] at hk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · simpa using hp_mem
    · simpa [Polynomial.coeff_X_pow] using hp_mem
  have hlam1 : f1.lambdaInvariant = 1 := by
    have hWF : (f1 * 1).IsWeierstrassFactorization (Polynomial.X - Polynomial.C (11 : ℤ_[11])) 1 :=
      ⟨hP1_dist, isUnit_one, by simp [f1]⟩
    have h := hWF.natDegree_eq_lambdaInvariant
    rw [mul_one, Polynomial.natDegree_X_sub_C] at h
    exact h.symm
  have hlam2 : f2.lambdaInvariant = 2 := by
    have hWF : (f2 * 1).IsWeierstrassFactorization
        (Polynomial.X ^ 2 + Polynomial.C (11 : ℤ_[11]) * Polynomial.X +
          Polynomial.C (11 : ℤ_[11])) 1 :=
      ⟨hP2_dist, isUnit_one, by simp [f2]⟩
    have h := hWF.natDegree_eq_lambdaInvariant
    have hdeg2 : (Polynomial.X ^ 2 + Polynomial.C (11 : ℤ_[11]) * Polynomial.X +
        Polynomial.C (11 : ℤ_[11])).natDegree = 2 := by
      have h1 : (Polynomial.X ^ 2 + Polynomial.C (11 : ℤ_[11]) * Polynomial.X).natDegree = 2 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow 2
        · calc (Polynomial.C (11 : ℤ_[11]) * Polynomial.X).natDegree
              ≤ (Polynomial.C (11 : ℤ_[11])).natDegree + (Polynomial.X : ℤ_[11][X]).natDegree :=
                Polynomial.natDegree_mul_le
            _ = 1 := by simp
            _ < (Polynomial.X ^ 2 : ℤ_[11][X]).natDegree := by simp
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact h1
      · rw [Polynomial.natDegree_C, h1]; norm_num
    rw [mul_one, hdeg2] at h
    exact h.symm
  have hev1 : PaperLib.Iwasawa.CoatesLichtenbaumTorsion.evalAtMaximalIdeal hp_mem f1 = 0 := by
    simp [f1]
  have hnc1 := (colemanUnit_ncard_adicEval_zeroSet_le_lambdaInvariant
    (O := ℤ_[11]) (A := ℤ_[11]) Function.injective_id (maximalIdeal ℤ_[11]) h1_ne).2
  have hnc2 := (colemanUnit_ncard_adicEval_zeroSet_le_lambdaInvariant
    (O := ℤ_[11]) (A := ℤ_[11]) Function.injective_id (maximalIdeal ℤ_[11]) h2_ne).2
  rw [hlam1] at hnc1
  rw [hlam2] at hnc2
  exact ⟨h1_ne, hlam1, hev1, hnc1, h2_ne, hlam2, hnc2⟩

/-- **Sharpness counterexample (finite-level evaluation does not determine `f` uniquely)**: for
every prime `ℓ` and every level `n : ℕ`, the nonzero power series `ω_n = (1 + X)^{ℓ^n} - 1`
vanishes at level `n` AND vanishes at `ζ - 1` for EVERY `ℓ^n`-th root of unity `ζ ∈ ℂ_[ℓ]`, yet
`ω_n ≠ 0` in `ℤ_[ℓ]⟦X⟧`. -/
theorem colemanUnit_sharpness_finite_level_nonunique (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (n : ℕ) :
    let hp : (ℓ : ℤ_[ℓ]) ∈ maximalIdeal ℤ_[ℓ] := (mem_maximalIdeal _).mpr PadicInt.p_nonunit
    let ωn : ℤ_[ℓ]⟦X⟧ := (1 + X : ℤ_[ℓ]⟦X⟧) ^ ℓ ^ n - 1
    ωn ≠ 0 ∧
      TauCeti.Iwasawa.levelCoordinate hp n ωn = 0 ∧
      ∀ ζ : ℂ_[ℓ], ζ ^ ℓ ^ n = 1 →
        PowerSeries.evalAt (PowerSeries.map (colemanUnitPadicIntToComplex ℓ) ωn) (ζ - 1) = 0 := by
  dsimp only
  let hp : (ℓ : ℤ_[ℓ]) ∈ maximalIdeal ℤ_[ℓ] := (mem_maximalIdeal _).mpr PadicInt.p_nonunit
  let ωn : ℤ_[ℓ]⟦X⟧ := (1 + X : ℤ_[ℓ]⟦X⟧) ^ ℓ ^ n - 1
  have hne : ωn ≠ 0 := fun h0 ↦ by
    have hc := congrArg (PowerSeries.coeff 1) h0
    have hpow : PowerSeries.coeff 1 ((1 + X : ℤ_[ℓ]⟦X⟧) ^ ℓ ^ n) = ((ℓ ^ n : ℕ) : ℤ_[ℓ]) := by
      have hpoly : ((1 + X : ℤ_[ℓ]⟦X⟧) ^ ℓ ^ n) =
          (((Polynomial.X + 1 : ℤ_[ℓ][X]) ^ ℓ ^ n : ℤ_[ℓ][X]) : ℤ_[ℓ]⟦X⟧) := by
        rw [add_comm (1 : ℤ_[ℓ]⟦X⟧) X, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one,
          Polynomial.coe_X]
      rw [hpoly, Polynomial.coeff_coe, add_pow]
      change (Polynomial.lcoeff ℤ_[ℓ] 1) _ = _
      rw [map_sum, Finset.sum_eq_single 1]
      · change ((Polynomial.X ^ 1 * 1 ^ (ℓ ^ n - 1) * ((ℓ ^ n).choose 1 : ℤ_[ℓ][X])).coeff 1) = _
        rw [pow_one, one_pow, mul_one, Nat.choose_one_right, ← Polynomial.C_eq_natCast,
          Polynomial.coeff_mul_C, Polynomial.coeff_X_one, one_mul]
      · intro k _ hk
        change ((Polynomial.X ^ k * 1 ^ (ℓ ^ n - k) * ((ℓ ^ n).choose k : ℤ_[ℓ][X])).coeff 1) = 0
        rw [one_pow, mul_one, ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C,
          Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hk), zero_mul]
      · intro h
        have hpos : 1 < ℓ ^ n + 1 := Nat.lt_succ_of_le (Nat.one_le_pow n ℓ hℓ.out.pos)
        exact absurd (Finset.mem_range.mpr hpos) h
    rw [map_sub, hpow, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero), sub_zero, map_zero] at hc
    exact Nat.cast_ne_zero.mpr (pow_ne_zero n hℓ.out.ne_zero) hc
  have hlvl : TauCeti.Iwasawa.levelCoordinate hp n ωn = 0 :=
    (TauCeti.Iwasawa.levelCoordinate_eq_zero_iff hp n ωn).mpr dvd_rfl
  refine ⟨hne, hlvl, fun ζ hζ ↦ ?_⟩
  have hcoe : PowerSeries.map (colemanUnitPadicIntToComplex ℓ) ωn =
      (((1 + Polynomial.X : ℂ_[ℓ][X]) ^ ℓ ^ n - 1 : ℂ_[ℓ][X]) : ℂ_[ℓ]⟦X⟧) := by
    rw [Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one,
      Polynomial.coe_X]
    simp [ωn]
  rw [hcoe, PowerSeries.evalAt_coe, Polynomial.aeval_def, Algebra.algebraMap_self,
    Polynomial.eval₂_id, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X, add_sub_cancel, hζ, sub_self]

end GroundAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
