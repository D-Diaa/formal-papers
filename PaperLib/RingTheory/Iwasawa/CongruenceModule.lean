/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Iwasawa.ElementaryUniqueness
public import PaperLib.RingTheory.Iwasawa.FittingCharacteristic

import PaperLib.RingTheory.FittingIdeal.Exact
import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Determinant

/-!
# Congruence Modules, Fitting–Divisor Comparison, and Height-One Cyclicity

Ring-theoretic results on congruence rings, Fitting ideals, and Iwasawa characteristic divisors:

1. **Hida congruence module pushout**: `congruenceIdeal π₁ π₂`, `congruenceIdealRight π₁ π₂`,
   pushout ring isomorphisms `R₁ ⧸ π₁(ker π₂) ≃+* R ⧸ (ker π₁ ⊔ ker π₂) ≃+* R₂ ⧸ π₂(ker π₁)`,
   the linear equivalence `ker π₁ ≃ₗ π₂(ker π₁)`, and a fiber-product witness over `ℤ`.
2. **Fitting–divisor comparison and Cayley–Hamilton specialization**: reverse monotonicity of
   `charDivisor` under `TauCeti.fittingIdeal A _ 0`, vanishing of `Fitt₀` for faithful modules,
   Fitting bounds along `M ↠ (A ⧸ C) ⊗[R] B`, and Cayley–Hamilton nilpotency modulo `P`.
3. **Height-one cyclicity (pseudo-cyclicity) and coprime-divisor pseudo-nullity**:
   `IsPseudoCyclic A M` with permanence properties, height-one local freeness and pseudo-cyclicity
   for rank-one modules with pseudo-null torsion, the coprime-divisor pseudo-nullity criterion, and
   positive/negative witnesses over `ℤ`.

## Main declarations

- `TauCeti.Iwasawa.congruenceIdeal`, `TauCeti.Iwasawa.congruenceIdealRight`,
  `TauCeti.Iwasawa.congruenceQuotientRingEquivOfSup`, `TauCeti.Iwasawa.congruenceQuotientRingEquiv`,
  `TauCeti.Iwasawa.kerCongruenceIdealRightLinearEquiv`, `TauCeti.Iwasawa.intCongruenceSubring`,
  `TauCeti.Iwasawa.intCongruenceSubring_witness`.
- `TauCeti.Iwasawa.charDivisor_le_of_fittingIdeal_zero_le`,
  `TauCeti.Iwasawa.charDivisor_quotient_le_of_fittingIdeal_zero_le`,
  `TauCeti.Iwasawa.fittingIdeal_zero_eq_bot_of_annihilator_eq_bot`,
  `TauCeti.Iwasawa.fittingIdeal_le_of_surjective_quotient_tensorProduct`,
  `TauCeti.Iwasawa.endReduction`,
  `TauCeti.Iwasawa.pow_finrank_mem_smul_top_of_endReduction_eq_zero`,
  `TauCeti.Iwasawa.endReductionLift`, `TauCeti.Iwasawa.ker_endReductionLift_le_nilradical`.
- `TauCeti.Iwasawa.IsPseudoCyclic`, `TauCeti.Iwasawa.IsPseudoCyclic.of_surjective`,
  `TauCeti.Iwasawa.free_and_finrank_localizedModule_atPrime_of_isPseudoNull_torsion`,
  `TauCeti.Iwasawa.isPseudoCyclic_of_torsionFreeRank_eq_one_of_isPseudoNull_torsion`,
  `TauCeti.Iwasawa.isPseudoNull_of_injective_of_disjoint_charDivisor`,
  `TauCeti.Iwasawa.isPseudoCyclic_int_quotient_two`,
  `TauCeti.Iwasawa.not_isPseudoCyclic_int_quotient_two_prod`.
-/

public section

open IsLocalRing
open scoped TensorProduct Polynomial

namespace TauCeti.Iwasawa

/-! ### 1. Hida congruence module pushout for ring splittings -/

section CongruencePushout

variable {R R₁ R₂ : Type*} [CommRing R] [CommRing R₁] [CommRing R₂]

/-- The left congruence ideal $\pi_1(\ker \pi_2) \trianglelefteq R_1$. -/
def congruenceIdeal (π₁ : R →+* R₁) (π₂ : R →+* R₂) : Ideal R₁ := (RingHom.ker π₂).map π₁

/-- The right congruence ideal $\pi_2(\ker \pi_1) \trianglelefteq R_2$. -/
def congruenceIdealRight (π₁ : R →+* R₁) (π₂ : R →+* R₂) : Ideal R₂ := (RingHom.ker π₁).map π₂

/-- Definitional expansion of `congruenceIdeal`. -/
theorem congruenceIdeal_def (π₁ : R →+* R₁) (π₂ : R →+* R₂) :
    congruenceIdeal π₁ π₂ = (RingHom.ker π₂).map π₁ := by rw [congruenceIdeal]

/-- Definitional expansion of `congruenceIdealRight`. -/
theorem congruenceIdealRight_def (π₁ : R →+* R₁) (π₂ : R →+* R₂) :
    congruenceIdealRight π₁ π₂ = (RingHom.ker π₁).map π₂ := by rw [congruenceIdealRight]

/-- Swapping the projections exchanges `congruenceIdealRight` and `congruenceIdeal`. -/
theorem congruenceIdealRight_eq_congruenceIdeal_swap (π₁ : R →+* R₁) (π₂ : R →+* R₂) :
    congruenceIdealRight π₁ π₂ = congruenceIdeal π₂ π₁ := by
  rw [congruenceIdealRight_def, congruenceIdeal_def]

@[simp, grind =]
theorem mem_congruenceIdeal_of_surjective {π₁ : R →+* R₁} {π₂ : R →+* R₂}
    (hπ₁ : Function.Surjective π₁) {x : R₁} :
    x ∈ congruenceIdeal π₁ π₂ ↔ ∃ r : R, π₂ r = 0 ∧ π₁ r = x := by
  rw [congruenceIdeal_def, Ideal.mem_map_iff_of_surjective π₁ hπ₁]
  simp only [RingHom.mem_ker]

@[simp, grind =]
theorem mem_congruenceIdealRight_of_surjective {π₁ : R →+* R₁} {π₂ : R →+* R₂}
    (hπ₂ : Function.Surjective π₂) {y : R₂} :
    y ∈ congruenceIdealRight π₁ π₂ ↔ ∃ r : R, π₁ r = 0 ∧ π₂ r = y := by
  rw [congruenceIdealRight_eq_congruenceIdeal_swap]
  exact mem_congruenceIdeal_of_surjective hπ₂

/-- For surjective $\pi_1$, `(congruenceIdeal π₁ π₂).comap π₁ = ker π₁ ⊔ ker π₂`. -/
theorem comap_congruenceIdeal_of_surjective {π₁ : R →+* R₁} {π₂ : R →+* R₂}
    (hπ₁ : Function.Surjective π₁) :
    (congruenceIdeal π₁ π₂).comap π₁ = RingHom.ker π₁ ⊔ RingHom.ker π₂ := by
  rw [congruenceIdeal_def, Ideal.comap_map_of_surjective π₁ hπ₁,
    ← RingHom.ker_eq_comap_bot, sup_comm]

/-- For surjective $\pi_2$, `(congruenceIdealRight π₁ π₂).comap π₂ = ker π₁ ⊔ ker π₂`. -/
theorem comap_congruenceIdealRight_of_surjective {π₁ : R →+* R₁} {π₂ : R →+* R₂}
    (hπ₂ : Function.Surjective π₂) :
    (congruenceIdealRight π₁ π₂).comap π₂ = RingHom.ker π₁ ⊔ RingHom.ker π₂ := by
  rw [congruenceIdealRight_def, Ideal.comap_map_of_surjective π₂ hπ₂,
    ← RingHom.ker_eq_comap_bot]

/-- The product map $(\pi_1, \pi_2) : R \to R_1 \times R_2$ is injective iff
$\ker \pi_1 \cap \ker \pi_2 = (0)$. -/
theorem injective_prod_iff_ker_inf_ker_eq_bot (π₁ : R →+* R₁) (π₂ : R →+* R₂) :
    Function.Injective (RingHom.prod π₁ π₂) ↔ RingHom.ker π₁ ⊓ RingHom.ker π₂ = ⊥ := by
  rw [injective_iff_map_eq_zero, Submodule.eq_bot_iff]
  exact ⟨fun h r hr ↦ h r (Prod.ext hr.1 hr.2),
    fun h r hr ↦ h r ⟨congrArg Prod.fst hr, congrArg Prod.snd hr⟩⟩

section PushoutEquivs

variable (π₁ : R →+* R₁) (π₂ : R →+* R₂)

/-- Canonical ring isomorphism $R / (\ker \pi_1 + \ker \pi_2) \simeq R_1 / \pi_1(\ker \pi_2)$. -/
noncomputable def congruenceQuotientRingEquivOfSup (hπ₁ : Function.Surjective π₁) :
    (R ⧸ (RingHom.ker π₁ ⊔ RingHom.ker π₂)) ≃+* (R₁ ⧸ congruenceIdeal π₁ π₂) :=
  let q := (Ideal.Quotient.mk (congruenceIdeal π₁ π₂)).comp π₁
  have hker : RingHom.ker q = RingHom.ker π₁ ⊔ RingHom.ker π₂ := by
    rw [RingHom.ker_eq_comap_bot, ← Ideal.comap_comap, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      comap_congruenceIdeal_of_surjective hπ₁]
  (Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective (Ideal.Quotient.mk_surjective.comp hπ₁))

@[simp]
theorem congruenceQuotientRingEquivOfSup_mk (hπ₁ : Function.Surjective π₁) (r : R) :
    congruenceQuotientRingEquivOfSup π₁ π₂ hπ₁ (Ideal.Quotient.mk _ r) =
      Ideal.Quotient.mk (congruenceIdeal π₁ π₂) (π₁ r) := by
  dsimp [congruenceQuotientRingEquivOfSup]

@[simp]
theorem congruenceQuotientRingEquivOfSup_symm_mk (hπ₁ : Function.Surjective π₁) (r : R) :
    (congruenceQuotientRingEquivOfSup π₁ π₂ hπ₁).symm (Ideal.Quotient.mk _ (π₁ r)) =
      Ideal.Quotient.mk (RingHom.ker π₁ ⊔ RingHom.ker π₂) r := by
  rw [← congruenceQuotientRingEquivOfSup_mk π₁ π₂ hπ₁ r]
  exact (congruenceQuotientRingEquivOfSup π₁ π₂ hπ₁).symm_apply_apply _

/-- Canonical ring isomorphism $R / (\ker \pi_1 + \ker \pi_2) \simeq R_2 / \pi_2(\ker \pi_1)$. -/
noncomputable def congruenceQuotientRingEquivRightOfSup (hπ₂ : Function.Surjective π₂) :
    (R ⧸ (RingHom.ker π₁ ⊔ RingHom.ker π₂)) ≃+* (R₂ ⧸ congruenceIdealRight π₁ π₂) :=
  ((Ideal.quotEquivOfEq (sup_comm (RingHom.ker π₁) (RingHom.ker π₂))).trans
    (congruenceQuotientRingEquivOfSup π₂ π₁ hπ₂)).trans
    (Ideal.quotEquivOfEq (congruenceIdealRight_eq_congruenceIdeal_swap π₁ π₂).symm)

@[simp]
theorem congruenceQuotientRingEquivRightOfSup_mk (hπ₂ : Function.Surjective π₂) (r : R) :
    congruenceQuotientRingEquivRightOfSup π₁ π₂ hπ₂ (Ideal.Quotient.mk _ r) =
      Ideal.Quotient.mk (congruenceIdealRight π₁ π₂) (π₂ r) := by
  dsimp [congruenceQuotientRingEquivRightOfSup]
  rw [congruenceQuotientRingEquivOfSup_mk, Ideal.quotEquivOfEq_mk]

@[simp]
theorem congruenceQuotientRingEquivRightOfSup_symm_mk (hπ₂ : Function.Surjective π₂) (r : R) :
    (congruenceQuotientRingEquivRightOfSup π₁ π₂ hπ₂).symm (Ideal.Quotient.mk _ (π₂ r)) =
      Ideal.Quotient.mk (RingHom.ker π₁ ⊔ RingHom.ker π₂) r := by
  rw [← congruenceQuotientRingEquivRightOfSup_mk π₁ π₂ hπ₂ r]
  exact (congruenceQuotientRingEquivRightOfSup π₁ π₂ hπ₂).symm_apply_apply _

/-- **Wiles–Hida congruence module pushout isomorphism**: for surjective $\pi_1, \pi_2$,
$R_1 / \pi_1(\ker \pi_2) \simeq R_2 / \pi_2(\ker \pi_1)$. -/
noncomputable def congruenceQuotientRingEquiv
    (hπ₁ : Function.Surjective π₁) (hπ₂ : Function.Surjective π₂) :
    (R₁ ⧸ congruenceIdeal π₁ π₂) ≃+* (R₂ ⧸ congruenceIdealRight π₁ π₂) :=
  (congruenceQuotientRingEquivOfSup π₁ π₂ hπ₁).symm.trans
    (congruenceQuotientRingEquivRightOfSup π₁ π₂ hπ₂)

@[simp]
theorem congruenceQuotientRingEquiv_mk
    (hπ₁ : Function.Surjective π₁) (hπ₂ : Function.Surjective π₂) (r : R) :
    congruenceQuotientRingEquiv π₁ π₂ hπ₁ hπ₂ (Ideal.Quotient.mk _ (π₁ r)) =
      Ideal.Quotient.mk (congruenceIdealRight π₁ π₂) (π₂ r) := by simp [congruenceQuotientRingEquiv]

@[simp]
theorem congruenceQuotientRingEquiv_symm_mk
    (hπ₁ : Function.Surjective π₁) (hπ₂ : Function.Surjective π₂) (r : R) :
    (congruenceQuotientRingEquiv π₁ π₂ hπ₁ hπ₂).symm (Ideal.Quotient.mk _ (π₂ r)) =
      Ideal.Quotient.mk (congruenceIdeal π₁ π₂) (π₁ r) := by simp [congruenceQuotientRingEquiv]

end PushoutEquivs

section KerEquiv

variable {S : Type*} [CommRing S] [Algebra S R] [Algebra S R₂] (π₁ : R →+* R₁) (π₂ : R →ₐ[S] R₂)
  (hπ₂ : Function.Surjective π₂) (hinj : Function.Injective (RingHom.prod π₁ (π₂ : R →+* R₂)))

/-- **Kernel-to-congruence-ideal linear equivalence**: for surjective $\pi_2 : R \to_S R_2$ with
$(\pi_1, \pi_2)$ injective, $\pi_2$ restricts to $\ker \pi_1 \simeq_S \pi_2(\ker \pi_1)$. -/
noncomputable def kerCongruenceIdealRightLinearEquiv :
    RingHom.ker π₁ ≃ₗ[S] congruenceIdealRight π₁ (π₂ : R →+* R₂) := by
  let f : RingHom.ker π₁ →ₗ[S] congruenceIdealRight π₁ (π₂ : R →+* R₂) :=
    { toFun := fun x ↦ ⟨π₂ x.1, Ideal.mem_map_of_mem (π₂ : R →+* R₂) x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add π₂ x.1 y.1)
      map_smul' := fun s x ↦ Subtype.ext (map_smul π₂ s x.1) }
  refine LinearEquiv.ofBijective f ⟨fun x y hxy ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · exact Subtype.ext <| hinj <| Prod.ext
      (by simp only [RingHom.prod_apply, RingHom.mem_ker.mp x.2, RingHom.mem_ker.mp y.2])
      (congrArg Subtype.val hxy)
  · obtain ⟨r, hr1, hr2⟩ := (mem_congruenceIdealRight_of_surjective hπ₂).mp hy
    exact ⟨⟨r, hr1⟩, Subtype.ext hr2⟩

@[simp]
theorem kerCongruenceIdealRightLinearEquiv_apply (x : RingHom.ker π₁) :
    (kerCongruenceIdealRightLinearEquiv π₁ π₂ hπ₂ hinj x : R₂) = π₂ x.1 := by
  dsimp [kerCongruenceIdealRightLinearEquiv]; rfl

end KerEquiv

section KerEquivAlgebra

variable [Algebra R R₂] (π₁ : R →+* R₁) (hπ₂ : Function.Surjective (algebraMap R R₂))
  (hinj : Function.Injective (RingHom.prod π₁ (algebraMap R R₂)))

/-- $R$-linear specialization of `kerCongruenceIdealRightLinearEquiv` for an $R$-algebra $R_2$. -/
noncomputable def kerCongruenceIdealRightLinearEquivOfAlgebra :
    RingHom.ker π₁ ≃ₗ[R] congruenceIdealRight π₁ (algebraMap R R₂) :=
  kerCongruenceIdealRightLinearEquiv (S := R) π₁ (Algebra.ofId R R₂) hπ₂ hinj

@[simp]
theorem kerCongruenceIdealRightLinearEquivOfAlgebra_apply (x : RingHom.ker π₁) :
    (kerCongruenceIdealRightLinearEquivOfAlgebra π₁ hπ₂ hinj x : R₂) = algebraMap R R₂ x.1 := by
  dsimp [kerCongruenceIdealRightLinearEquivOfAlgebra]; rfl

end KerEquivAlgebra

/-- The fiber-product subring $\{(a, b) \in \mathbb{Z} \times \mathbb{Z} \mid m \mid a - b\}$. -/
def intCongruenceSubring (m : ℤ) : Subring (ℤ × ℤ) where
  carrier := {x : ℤ × ℤ | m ∣ x.1 - x.2}
  mul_mem' {a b} := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦
    ⟨u * b.1 + a.2 * v, by dsimp; linear_combination b.1 * hu + a.2 * hv⟩
  one_mem' := by simp
  add_mem' {a b} := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ⟨u + v, by dsimp; linear_combination hu + hv⟩
  zero_mem' := by simp
  neg_mem' {a} := fun ⟨u, hu⟩ ↦ ⟨-u, by dsimp; linear_combination -hu⟩

/-- `intCongruenceSubring m` is nontrivial, its projections onto $\mathbb{Z}$ are surjective with
injective product, and both congruence ideals equal $(m)$. -/
theorem intCongruenceSubring_witness (m : ℤ) :
    let π₁ := (RingHom.fst ℤ ℤ).comp (intCongruenceSubring m).subtype
    let π₂ := (RingHom.snd ℤ ℤ).comp (intCongruenceSubring m).subtype
    Nontrivial (intCongruenceSubring m) ∧ Function.Surjective π₁ ∧ Function.Surjective π₂ ∧
      Function.Injective (RingHom.prod π₁ π₂) ∧
      congruenceIdeal π₁ π₂ = Ideal.span {m} ∧ congruenceIdealRight π₁ π₂ = Ideal.span {m} := by
  dsimp only
  have h1 : Function.Surjective ((RingHom.fst ℤ ℤ).comp (intCongruenceSubring m).subtype) :=
    fun a ↦ ⟨⟨(a, a), by simp [intCongruenceSubring]⟩, rfl⟩
  have h2 : Function.Surjective ((RingHom.snd ℤ ℤ).comp (intCongruenceSubring m).subtype) :=
    fun a ↦ ⟨⟨(a, a), by simp [intCongruenceSubring]⟩, rfl⟩
  refine ⟨⟨⟨(0, 0), by simp [intCongruenceSubring]⟩, ⟨(1, 1), by simp [intCongruenceSubring]⟩,
      fun h ↦ by have := congrArg (fun x : intCongruenceSubring m ↦ x.1.1) h; norm_num at this⟩,
    h1, h2, fun _ _ h ↦ Subtype.ext (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)), ?_, ?_⟩
  · ext a; rw [mem_congruenceIdeal_of_surjective h1, Ideal.mem_span_singleton]
    refine ⟨fun ⟨⟨⟨x, y⟩, hxy⟩, hy, hx⟩ ↦ ?_,
      fun ha ↦ ⟨⟨(a, 0), by simpa [intCongruenceSubring] using ha⟩, rfl, rfl⟩⟩
    change y = 0 at hy; change x = a at hx; subst hy hx; simpa [intCongruenceSubring] using hxy
  · ext a; rw [mem_congruenceIdealRight_of_surjective h2, Ideal.mem_span_singleton]
    refine ⟨fun ⟨⟨⟨x, y⟩, hxy⟩, hx, hy⟩ ↦ ?_,
      fun ha ↦ ⟨⟨(0, a), by simpa [intCongruenceSubring, dvd_neg] using ha⟩, rfl, rfl⟩⟩
    change x = 0 at hx; change y = a at hy; subst hx hy
    simpa [intCongruenceSubring, dvd_neg] using hxy

/-- For every prime $p$, the congruence quotient of `intCongruenceSubring p` is nontrivial. -/
theorem intCongruenceSubring_quotient_nontrivial {p : ℕ} [Fact p.Prime] :
    Nontrivial (ℤ ⧸ congruenceIdeal ((RingHom.fst ℤ ℤ).comp (intCongruenceSubring (p : ℤ)).subtype)
      ((RingHom.snd ℤ ℤ).comp (intCongruenceSubring (p : ℤ)).subtype)) := by
  rw [(intCongruenceSubring_witness (p : ℤ)).2.2.2.2.1]
  exact Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
    (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).not_isUnit
      (isUnit_of_dvd_one (Ideal.mem_span_singleton.mp ((Ideal.eq_top_iff_one _).mp htop)))

end CongruencePushout

/-! ### 2. Fitting-ideal-to-characteristic-divisor comparison and specialization -/

section FittingDivisorComparison

private lemma nat_le_of_maximalIdeal_pow_le {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {a b : ℕ} (h : maximalIdeal R ^ b ≤ maximalIdeal R ^ a) :
    a ≤ b := by
  have hlen := Module.length_le_of_surjective (Submodule.factor h) (Submodule.factor_surjective h)
  rw [IsDiscreteValuationRing.length_quotient_pow_maximalIdeal,
    IsDiscreteValuationRing.length_quotient_pow_maximalIdeal] at hlen
  exact Nat.cast_le (α := ℕ∞).mp hlen

variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
  {M N : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M]
  [AddCommGroup N] [Module A N] [Module.Finite A N]

/-- **Fitting-ideal monotonicity for characteristic divisors**: over a Noetherian integrally closed
domain $A$, $\mathrm{Fitt}_0^A(M) \le \mathrm{Fitt}_0^A(N)$ implies
$\mathrm{div}_A(N) \le \mathrm{div}_A(M)$. -/
theorem charDivisor_le_of_fittingIdeal_zero_le (hM : Module.IsTorsion A M)
    (hN : Module.IsTorsion A N) (hle : TauCeti.fittingIdeal A M 0 ≤ TauCeti.fittingIdeal A N 0) :
    charDivisor A N ≤ charDivisor A M := by
  intro 𝔭
  by_cases h𝔭 : 𝔭.asIdeal.height = 1
  · let R := Localization.AtPrime 𝔭.asIdeal
    have : IsDiscreteValuationRing R :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one h𝔭 R
    have hmap := Ideal.map_mono (f := algebraMap A R) hle
    rw [map_fittingIdeal_zero_localization_atPrime hM h𝔭,
      map_fittingIdeal_zero_localization_atPrime hN h𝔭,
      Ideal.map_pow, Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal] at hmap
    exact nat_le_of_maximalIdeal_pow_le hmap
  · simp [charDivisor_apply_of_height_ne_one h𝔭]

/-- Finitely generated torsion modules with equal initial Fitting ideals have equal characteristic
divisors. -/
theorem charDivisor_eq_of_fittingIdeal_zero_eq (hM : Module.IsTorsion A M)
    (hN : Module.IsTorsion A N) (heq : TauCeti.fittingIdeal A M 0 = TauCeti.fittingIdeal A N 0) :
    charDivisor A M = charDivisor A N :=
  le_antisymm (charDivisor_le_of_fittingIdeal_zero_le hN hM heq.symm.le)
    (charDivisor_le_of_fittingIdeal_zero_le hM hN heq.le)

/-- **Fitting-ideal-to-characteristic-divisor comparison for cyclic quotients**: if $M$ is finitely
generated torsion and $C \neq \bot$ satisfies $\mathrm{Fitt}_0^A(M) \le C$, then
$\mathrm{div}_A(A / C) \le \mathrm{div}_A(M)$. -/
theorem charDivisor_quotient_le_of_fittingIdeal_zero_le (hM : Module.IsTorsion A M) {C : Ideal A}
    (hC : C ≠ ⊥) (hle : TauCeti.fittingIdeal A M 0 ≤ C) :
    charDivisor A (A ⧸ C) ≤ charDivisor A M := by
  obtain ⟨c, hcC, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  exact charDivisor_le_of_fittingIdeal_zero_le hM
    (Ideal.isTorsion_quotient_of_mem hcC (mem_nonZeroDivisors_of_ne_zero hc0))
    (by simpa only [TauCeti.fittingIdeal_quotient_zero] using hle)

end FittingDivisorComparison

section FittingChainAndFaithfulness

/-- Every finitely generated module with trivial annihilator has $\mathrm{Fitt}_0^R(N) = \bot$. -/
theorem fittingIdeal_zero_eq_bot_of_annihilator_eq_bot {R N : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] [Module.Finite R N] (hN : Module.annihilator R N = ⊥) :
    TauCeti.fittingIdeal R N 0 = ⊥ :=
  le_bot_iff.mp (TauCeti.fittingIdeal_zero_le_annihilator.trans hN.le)

/-- Every finitely generated faithful $R$-module has $\mathrm{Fitt}_0^R(N) = \bot$. -/
theorem fittingIdeal_zero_eq_bot_of_faithfulSMul {R N : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [FaithfulSMul R N] :
    TauCeti.fittingIdeal R N 0 = ⊥ :=
  fittingIdeal_zero_eq_bot_of_annihilator_eq_bot (Module.annihilator_eq_bot.mpr inferInstance)

variable {R A B M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup B] [Module R B] [Module.Finite R B]
  [AddCommGroup M] [Module A M] [Module.Finite A M]

/-- **Fitting ideal bound along base change to a quotient and surjection**: for a surjective
$\varphi : M \twoheadrightarrow (A / C) \otimes_R B$,
$\mathrm{Fitt}_k^A(M) \le \pi_C^{-1}(\mathrm{Fitt}_k^R(B) \cdot (A / C))$. -/
theorem fittingIdeal_le_comap_map_of_surjective_quotient_tensorProduct {C : Ideal A}
    {φ : M →ₗ[A] (A ⧸ C) ⊗[R] B} (hφ : Function.Surjective φ) (k : ℕ) :
    TauCeti.fittingIdeal A M k ≤
      ((TauCeti.fittingIdeal R B k).map (algebraMap R (A ⧸ C))).comap (Ideal.Quotient.mk C) := by
  have : Module.Finite A ((A ⧸ C) ⊗[R] B) := Module.Finite.of_surjective φ hφ
  have h1 := TauCeti.fittingIdeal_le_of_surjective hφ k
  have h2 := TauCeti.comap_fittingIdeal_quotientRing (R := A) (M := (A ⧸ C) ⊗[R] B) C k
  rw [TauCeti.fittingIdeal_baseChange (R := R) (S := A ⧸ C) (M := B) k] at h2
  exact h1.trans (le_sup_left.trans h2.symm.le)

/-- **Base-change Fitting ideal containment**: if $\mathrm{Fitt}_k^R(B) = \bot$ and $M$ surjects
onto $(A / C) \otimes_R B$, then $\mathrm{Fitt}_k^A(M) \le C$. -/
theorem fittingIdeal_le_of_surjective_quotient_tensorProduct {C : Ideal A}
    {φ : M →ₗ[A] (A ⧸ C) ⊗[R] B} (hφ : Function.Surjective φ)
    {k : ℕ} (hB : TauCeti.fittingIdeal R B k = ⊥) :
    TauCeti.fittingIdeal A M k ≤ C := by
  have h := fittingIdeal_le_comap_map_of_surjective_quotient_tensorProduct hφ k
  rwa [hB, Ideal.map_bot, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at h

/-- Combined base-change Fitting and characteristic-divisor lower bound over a Noetherian
integrally closed domain $A$. -/
theorem charDivisor_quotient_le_of_surjective_quotient_tensorProduct [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] (hM : Module.IsTorsion A M) {C : Ideal A}
    (hC : C ≠ ⊥) {φ : M →ₗ[A] (A ⧸ C) ⊗[R] B} (hφ : Function.Surjective φ)
    (hB : TauCeti.fittingIdeal R B 0 = ⊥) :
    charDivisor A (A ⧸ C) ≤ charDivisor A M :=
  charDivisor_quotient_le_of_fittingIdeal_zero_le hM hC
    (fittingIdeal_le_of_surjective_quotient_tensorProduct hφ hB)

end FittingChainAndFaithfulness

section CayleyHamiltonSpecialization

variable {Λ S : Type*} [CommRing Λ] [AddCommGroup S] [Module Λ S]

variable (S) in
/-- Reduction modulo $P \trianglelefteq \Lambda$ of $\Lambda$-linear endomorphisms of $S$. -/
def endReduction (P : Ideal Λ) :
    Module.End Λ S →ₐ[Λ] Module.End (Λ ⧸ P) (S ⧸ (P • (⊤ : Submodule Λ S))) where
  toFun f :=
    have hle : P • (⊤ : Submodule Λ S) ≤ Submodule.comap f (P • (⊤ : Submodule Λ S)) :=
      Submodule.smul_le.mpr fun _ hp _ _ ↦ by
        rw [Submodule.mem_comap, map_smul]; exact Submodule.smul_mem_smul hp Submodule.mem_top
    { toFun := Submodule.mapQ (P • ⊤) (P • ⊤) f hle
      map_add' := map_add _
      map_smul' := fun r x ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
        refine Submodule.Quotient.induction_on _ x fun s ↦ ?_
        change Submodule.mapQ _ _ f hle (Submodule.Quotient.mk (a • s)) =
          Ideal.Quotient.mk P a • Submodule.mapQ _ _ f hle (Submodule.Quotient.mk s)
        rw [Submodule.mapQ_apply, Submodule.mapQ_apply, map_smul, Module.Quotient.mk_smul_mk] }
  map_one' := LinearMap.ext fun x ↦ Submodule.Quotient.induction_on _ x fun _ ↦ rfl
  map_mul' _ _ := LinearMap.ext fun x ↦ Submodule.Quotient.induction_on _ x fun _ ↦ rfl
  map_zero' := LinearMap.ext fun x ↦ Submodule.Quotient.induction_on _ x fun _ ↦ rfl
  map_add' _ _ := LinearMap.ext fun x ↦ Submodule.Quotient.induction_on _ x fun _ ↦ rfl
  commutes' a := LinearMap.ext fun x ↦ Submodule.Quotient.induction_on _ x fun s ↦ by
    change Submodule.Quotient.mk (p := P • (⊤ : Submodule Λ S)) (a • s) =
      Ideal.Quotient.mk P a • Submodule.Quotient.mk (p := P • (⊤ : Submodule Λ S)) s
    rw [Module.Quotient.mk_smul_mk]

@[simp]
theorem endReduction_apply (P : Ideal Λ) (f : Module.End Λ S) (s : S) :
    endReduction S P f (Submodule.Quotient.mk s) = Submodule.Quotient.mk (f s) := by
  dsimp [endReduction]

private lemma basis_repr_mem_of_mem_smul_top {ι : Type*} (b : Module.Basis ι Λ S) (P : Ideal Λ)
    {x : S} (hx : x ∈ P • (⊤ : Submodule Λ S)) (i : ι) : b.repr x i ∈ P :=
  (show P • (⊤ : Submodule Λ S) ≤ Submodule.comap (b.coord i) P from
    Submodule.smul_le.mpr fun _ hp _ _ ↦ by
      rw [Submodule.mem_comap, map_smul, smul_eq_mul]; exact P.mul_mem_right _ hp) hx

/-- **Cayley–Hamilton specialization nilpotency (subalgebra form)**: for a finite free
$\Lambda$-module $S$ and $\Lambda$-subalgebra $H \subseteq \mathrm{End}_\Lambda(S)$, every
$h \in H$ reducing to $0$ on $S / P S$ satisfies $h^{\mathrm{rank}_\Lambda(S)} \in P H$. -/
theorem pow_finrank_mem_smul_top_of_endReduction_eq_zero [Module.Free Λ S] [Module.Finite Λ S]
    (P : Ideal Λ) (H : Subalgebra Λ (Module.End Λ S)) {h : H} (hh : endReduction S P h.1 = 0) :
    h ^ Module.finrank Λ S ∈ P • (⊤ : Submodule Λ H) := by
  rcases subsingleton_or_nontrivial Λ with _ | _
  · have : Subsingleton S := Module.subsingleton Λ S
    have : Subsingleton H := inferInstance
    rw [Subsingleton.elim (h ^ Module.finrank Λ S) 0]; exact Submodule.zero_mem _
  let n := Module.finrank Λ S; let b := Module.finBasis Λ S
  let M : Matrix (Fin n) (Fin n) Λ := LinearMap.toMatrix b b h.1
  have hM_map : M.map (Ideal.Quotient.mk P) = 0 := by
    ext i j
    have h0 : endReduction S P h.1 (Submodule.Quotient.mk (b j)) = 0 := by rw [hh]; rfl
    rw [endReduction_apply, Submodule.Quotient.mk_eq_zero] at h0
    simpa [Matrix.map_apply, M, LinearMap.toMatrix_apply] using
      (Ideal.Quotient.eq_zero_iff_mem).mpr (basis_repr_mem_of_mem_smul_top b P h0 i)
  let χ : Λ[X] := h.1.charpoly
  have hχ_eq : χ = M.charpoly := (LinearMap.charpoly_toMatrix h.1 b).symm
  have hχ_map : χ.map (Ideal.Quotient.mk P) = Polynomial.X ^ n := by
    rw [hχ_eq, ← Matrix.charpoly_map, hM_map, Matrix.charpoly_zero, Fintype.card_fin]
  have hχ_deg : χ.natDegree = n := by
    rw [hχ_eq, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have haeval : Polynomial.aeval h χ = 0 := Subtype.ext <| by
    change H.val (Polynomial.aeval h χ) = 0
    rw [← Polynomial.aeval_algHom_apply H.val h χ]; exact LinearMap.aeval_self_charpoly h.1
  have hsum : Polynomial.aeval h χ = h ^ n + ∑ k ∈ Finset.range n, (χ.coeff k) • h ^ k := by
    rw [Polynomial.aeval_eq_sum_range' (lt_of_eq_of_lt hχ_deg (Nat.lt_succ_self n)),
      Finset.sum_range_succ, add_comm,
      show χ.coeff n = 1 from hχ_deg ▸ h.1.charpoly_monic.leadingCoeff, one_smul]
  rw [eq_neg_of_add_eq_zero_left (hsum.symm.trans haeval)]
  refine neg_mem (Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem_smul ?_ Submodule.mem_top)
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Polynomial.coeff_map, hχ_map, Polynomial.coeff_X_pow]
  simp [(Finset.mem_range.mp hk).ne]

variable {T : Type*} [CommRing T] [Algebra Λ T]

/-- Descended reduction map $T / P T \to \mathrm{End}_{\Lambda / P}(S / P S)$ for
$\rho : T \to \mathrm{End}_\Lambda(S)$. -/
def endReductionLift (ρ : T →ₐ[Λ] Module.End Λ S) (P : Ideal Λ) :
    (T ⧸ P.map (algebraMap Λ T)) →ₐ[Λ]
      Module.End (Λ ⧸ P) (S ⧸ (P • (⊤ : Submodule Λ S))) :=
  Ideal.Quotient.liftₐ (P.map (algebraMap Λ T)) ((endReduction S P).comp ρ) fun t ht ↦ by
    refine RingHom.mem_ker.mp ((Ideal.map_le_iff_le_comap.mpr fun p hp ↦ ?_) ht)
    change endReduction S P (ρ (algebraMap Λ T p)) = 0
    rw [AlgHom.commutes]
    refine LinearMap.ext fun x ↦ Submodule.Quotient.induction_on _ x fun s ↦ ?_
    rw [endReduction_apply, LinearMap.zero_apply, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, one_apply_eq_self, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul hp Submodule.mem_top

@[simp]
theorem endReductionLift_mk (ρ : T →ₐ[Λ] Module.End Λ S) (P : Ideal Λ) (t : T) :
    endReductionLift ρ P (Ideal.Quotient.mk (P.map (algebraMap Λ T)) t) =
      endReduction S P (ρ t) := by dsimp [endReductionLift]; rfl

variable [Module.Free Λ S] [Module.Finite Λ S]

/-- **Cayley–Hamilton specialization power-vanishing**: for injective $\rho$, every element of
$\ker(\mathrm{endReductionLift}\ \rho\ P)$ has $(\mathrm{rank}_\Lambda S)$-th power $0$. -/
theorem pow_finrank_eq_zero_of_mem_ker_endReductionLift {ρ : T →ₐ[Λ] Module.End Λ S}
    (hρ : Function.Injective ρ) (P : Ideal Λ) {x : T ⧸ P.map (algebraMap Λ T)}
    (hx : x ∈ RingHom.ker (endReductionLift ρ P).toRingHom) :
    x ^ Module.finrank Λ S = 0 := by
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
  let e := (AlgEquiv.ofInjective ρ hρ).symm
  have hmem := pow_finrank_mem_smul_top_of_endReduction_eq_zero P ρ.range
    (h := ⟨ρ t, ⟨t, rfl⟩⟩) (by simpa [RingHom.mem_ker] using hx)
  have hmap_le : (P • (⊤ : Submodule Λ ρ.range)).map e.toLinearMap ≤
      (P.map (algebraMap Λ T)).restrictScalars Λ :=
    Submodule.map_le_iff_le_comap.mpr <| Submodule.smul_le.mpr fun p hp y _ ↦ by
      rw [Submodule.mem_comap, map_smul]; change p • e y ∈ P.map (algebraMap Λ T)
      rw [Algebra.smul_def]; exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hp)
  have hval : e ((⟨ρ t, ⟨t, rfl⟩⟩ : ρ.range) ^ Module.finrank Λ S) = t ^ Module.finrank Λ S := by
    rw [map_pow]; congr 1
    exact hρ (congrArg Subtype.val ((AlgEquiv.ofInjective ρ hρ).apply_symm_apply ⟨ρ t, ⟨t, rfl⟩⟩))
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, ← hval]
  exact hmap_le (Submodule.mem_map_of_mem hmem)

/-- **Cayley–Hamilton specialization nilpotency**: the kernel of `endReductionLift ρ P` is
contained in the nilradical of $T / P T$. -/
theorem ker_endReductionLift_le_nilradical {ρ : T →ₐ[Λ] Module.End Λ S}
    (hρ : Function.Injective ρ) (P : Ideal Λ) :
    RingHom.ker (endReductionLift ρ P).toRingHom ≤ nilradical (T ⧸ P.map (algebraMap Λ T)) :=
  fun _ hx ↦ ⟨Module.finrank Λ S, pow_finrank_eq_zero_of_mem_ker_endReductionLift hρ P hx⟩

/-- The corestriction of `endReductionLift ρ P` to its image is surjective with nilpotent kernel. -/
theorem endReductionLift_rangeRestrict_surjective_and_ker_le_nilradical
    {ρ : T →ₐ[Λ] Module.End Λ S} (hρ : Function.Injective ρ) (P : Ideal Λ) :
    Function.Surjective (endReductionLift ρ P).rangeRestrict ∧
      RingHom.ker (endReductionLift ρ P).rangeRestrict.toRingHom ≤
        nilradical (T ⧸ P.map (algebraMap Λ T)) :=
  ⟨AlgHom.rangeRestrict_surjective _, fun _ hx ↦
    ker_endReductionLift_le_nilradical hρ P (congrArg Subtype.val (RingHom.mem_ker.mp hx))⟩

end CayleyHamiltonSpecialization

/-! ### 3. Height-one cyclicity (pseudo-cyclicity) and coprime-divisor pseudo-nullity -/

section PseudoCyclic

variable (A : Type*) [CommRing A] (M : Type*) [AddCommGroup M] [Module A M]

/-- An $A$-module $M$ is *pseudo-cyclic* if $M_{\mathfrak{p}}$ is cyclic over $A_{\mathfrak{p}}$
at every height-one prime ideal $\mathfrak{p} \in \mathrm{Spec}(A)$. -/
def IsPseudoCyclic : Prop :=
  ∀ 𝔭 : PrimeSpectrum A, 𝔭.asIdeal.height = 1 →
    ∃ x : LocalizedModule 𝔭.asIdeal.primeCompl M,
      Submodule.span (Localization.AtPrime 𝔭.asIdeal) {x} = ⊤

variable {A M}

/-- Definitional expansion of `IsPseudoCyclic`. -/
theorem isPseudoCyclic_def :
    IsPseudoCyclic A M = ∀ 𝔭 : PrimeSpectrum A, 𝔭.asIdeal.height = 1 →
      ∃ x : LocalizedModule 𝔭.asIdeal.primeCompl M,
        Submodule.span (Localization.AtPrime 𝔭.asIdeal) {x} = ⊤ := by rw [IsPseudoCyclic]

@[grind =]
theorem isPseudoCyclic_iff :
    IsPseudoCyclic A M ↔ ∀ 𝔭 : PrimeSpectrum A, 𝔭.asIdeal.height = 1 →
      ∃ x : LocalizedModule 𝔭.asIdeal.primeCompl M,
        Submodule.span (Localization.AtPrime 𝔭.asIdeal) {x} = ⊤ := by rw [isPseudoCyclic_def]

/-- Every globally cyclic $A$-module is pseudo-cyclic. -/
theorem isPseudoCyclic_of_cyclic (hM : ∃ x : M, Submodule.span A {x} = ⊤) :
    IsPseudoCyclic A M := by
  obtain ⟨x, hx⟩ := hM
  refine fun 𝔭 _ ↦ ⟨LocalizedModule.mk x 1, eq_top_iff.mpr fun y _ ↦ ?_⟩
  induction y using LocalizedModule.induction_on with | h m s =>
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hx.symm ▸ Submodule.mem_top (x := m))
  exact Submodule.mem_span_singleton.mpr ⟨Localization.mk a s, by
    rw [LocalizedModule.mk_smul_mk, mul_one]⟩

/-- Every subsingleton $A$-module is pseudo-cyclic. -/
theorem isPseudoCyclic_of_subsingleton [Subsingleton M] : IsPseudoCyclic A M :=
  isPseudoCyclic_of_cyclic ⟨0, eq_top_iff.mpr fun y _ ↦
    Submodule.mem_span_singleton.mpr ⟨0, by simp [Subsingleton.elim y 0]⟩⟩

/-- The ring $A$ viewed as a module over itself is pseudo-cyclic. -/
theorem isPseudoCyclic_self : IsPseudoCyclic A A :=
  isPseudoCyclic_of_cyclic ⟨1, eq_top_iff.mpr fun a _ ↦
    Submodule.mem_span_singleton.mpr ⟨a, by simp⟩⟩

private lemma exists_span_singleton_eq_top_of_surjective {R P Q : Type*} [CommRing R]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q] {g : P →ₗ[R] Q}
    (hg : Function.Surjective g) (hP : ∃ x : P, Submodule.span R {x} = ⊤) :
    ∃ y : Q, Submodule.span R {y} = ⊤ := by
  obtain ⟨x, hx⟩ := hP; refine ⟨g x, eq_top_iff.mpr fun y _ ↦ ?_⟩
  obtain ⟨z, rfl⟩ := hg y
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (hx.symm ▸ Submodule.mem_top (x := z))
  exact Submodule.mem_span_singleton.mpr ⟨r, (map_smul g r x).symm⟩

/-- Pseudo-cyclicity is preserved under surjective $A$-linear maps. -/
theorem IsPseudoCyclic.of_surjective {N : Type*} [AddCommGroup N] [Module A N]
    {f : M →ₗ[A] N} (hM : IsPseudoCyclic A M) (hf : Function.Surjective f) :
    IsPseudoCyclic A N := fun 𝔭 h𝔭 ↦
  exists_span_singleton_eq_top_of_surjective (LocalizedModule.map_surjective _ f hf) (hM 𝔭 h𝔭)

/-- Every cyclic quotient $A / I$ is pseudo-cyclic over $A$. -/
theorem isPseudoCyclic_quotient (I : Ideal A) : IsPseudoCyclic A (A ⧸ I) :=
  isPseudoCyclic_self.of_surjective (Submodule.mkQ_surjective I)

/-- Pseudo-cyclicity is invariant under $A$-linear equivalences. -/
theorem _root_.LinearEquiv.isPseudoCyclic_iff {N : Type*} [AddCommGroup N] [Module A N]
    (e : M ≃ₗ[A] N) : IsPseudoCyclic A M ↔ IsPseudoCyclic A N :=
  ⟨fun h ↦ h.of_surjective e.surjective, fun h ↦ h.of_surjective e.symm.surjective⟩

/-- Pseudo-cyclicity is invariant under pseudo-isomorphisms. -/
theorem IsPseudoIsomorphism.isPseudoCyclic_iff {N : Type*} [AddCommGroup N] [Module A N]
    {f : M →ₗ[A] N} (hf : IsPseudoIsomorphism f) :
    IsPseudoCyclic A M ↔ IsPseudoCyclic A N :=
  ⟨fun h 𝔭 h𝔭 ↦ exists_span_singleton_eq_top_of_surjective
      (hf.bijective_localizedModule_map 𝔭 h𝔭.le).surjective (h 𝔭 h𝔭),
    fun h 𝔭 h𝔭 ↦ exists_span_singleton_eq_top_of_surjective
      (LinearEquiv.ofBijective _ (hf.bijective_localizedModule_map 𝔭 h𝔭.le)).symm.surjective
      (h 𝔭 h𝔭)⟩

end PseudoCyclic

section RankOnePseudoCyclic

variable {A M : Type*} [CommRing A] [IsDomain A] [AddCommGroup M] [Module A M]

/-- Over an integral domain $A$, if $T_A(M)$ is pseudo-null, then $M_{\mathfrak{p}}$ is
torsion-free over $A_{\mathfrak{p}}$ at every prime $\mathfrak{p}$ of height at most $1$. -/
theorem isTorsionFree_localizedModule_atPrime_of_isPseudoNull_torsion
    (htors : IsPseudoNull A (Submodule.torsion A M))
    {𝔭 : PrimeSpectrum A} (h𝔭 : 𝔭.asIdeal.height ≤ 1) :
    Module.IsTorsionFree (Localization.AtPrime 𝔭.asIdeal)
      (LocalizedModule 𝔭.asIdeal.primeCompl M) := by
  have : IsDomain (Localization.AtPrime 𝔭.asIdeal) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ 𝔭.asIdeal.primeCompl_le_nonZeroDivisors
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  intro r z hrz
  rcases eq_or_ne r 0 with rfl | hr0
  · exact Or.inl rfl
  · refine Or.inr ?_
    induction r using Localization.induction_on with | H as =>
    rcases as with ⟨a, s⟩
    have ha0 : a ≠ 0 := fun h ↦ hr0 (h ▸ Localization.mk_zero s)
    induction z using LocalizedModule.induction_on with | h m t =>
    rw [LocalizedModule.mk_smul_mk, ← LocalizedModule.zero_mk 1] at hrz
    obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp hrz
    simp only [Submonoid.smul_def, one_smul, smul_zero] at hu
    have hu0 : (u : A) ≠ 0 := fun h ↦ u.2 (h ▸ 𝔭.asIdeal.zero_mem)
    have hm_tors : m ∈ Submodule.torsion A M := (Submodule.mem_torsion_iff m).mpr
      ⟨⟨(u : A) * a, mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hu0 ha0)⟩,
        by rw [Submonoid.smul_def, mul_smul]; exact hu⟩
    obtain ⟨v, hv, hvm⟩ := LocalizedModule.subsingleton_iff.mp
      (htors.subsingleton_localizedModule 𝔭 h𝔭) ⟨m, hm_tors⟩
    rw [← LocalizedModule.zero_mk 1]
    exact LocalizedModule.mk_eq.mpr ⟨⟨v, hv⟩, by
      simp only [Submonoid.smul_def, one_smul, smul_zero]; exact congrArg Subtype.val hvm⟩

private lemma finrank_localizedModule_atPrime_eq_torsionFreeRank (𝔭 : PrimeSpectrum A)
    [Module.Free (Localization.AtPrime 𝔭.asIdeal) (LocalizedModule 𝔭.asIdeal.primeCompl M)]
    [Module.Finite (Localization.AtPrime 𝔭.asIdeal) (LocalizedModule 𝔭.asIdeal.primeCompl M)] :
    Module.finrank (Localization.AtPrime 𝔭.asIdeal) (LocalizedModule 𝔭.asIdeal.primeCompl M) =
      torsionFreeRank A M := by
  let R := Localization.AtPrime 𝔭.asIdeal; let Mₚ := LocalizedModule 𝔭.asIdeal.primeCompl M
  let K := FractionRing A
  have hunit : ∀ s : 𝔭.asIdeal.primeCompl, IsUnit (algebraMap A K s) := fun s ↦
    IsLocalization.map_units K ⟨s.1, 𝔭.asIdeal.primeCompl_le_nonZeroDivisors s.2⟩
  let _ : Algebra R K := (IsLocalization.lift hunit).toAlgebra
  have : IsScalarTower A R K := IsScalarTower.of_algebraMap_eq fun a ↦
    (IsLocalization.lift_eq hunit a).symm
  let e := (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K K)
    (LocalizedModule.isBaseChange 𝔭.asIdeal.primeCompl M).equiv.symm).trans
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange A R K K M).trans
      (LocalizedModule.isBaseChange (nonZeroDivisors A) M).equiv)
  have hfr : Module.finrank K (K ⊗[R] Mₚ) = Module.finrank R Mₚ := by
    rw [Module.finrank_eq_card_basis ((Module.finBasis R Mₚ).baseChange K), Fintype.card_fin]
  rw [← hfr, e.finrank_eq, torsionFreeRank_def]

variable [IsNoetherianRing A] [IsIntegrallyClosed A] [Module.Finite A M]

/-- **Height-one local freeness of modules with pseudo-null torsion**: over a Noetherian integrally
closed domain $A$, if $M$ is finitely generated with pseudo-null torsion, then $M_{\mathfrak{p}}$
is free of rank $\mathrm{rank}_A(M)$ over $A_{\mathfrak{p}}$ at every height-one prime. -/
theorem free_and_finrank_localizedModule_atPrime_of_isPseudoNull_torsion
    (htors : IsPseudoNull A (Submodule.torsion A M))
    {𝔭 : PrimeSpectrum A} (h𝔭 : 𝔭.asIdeal.height = 1) :
    Module.Free (Localization.AtPrime 𝔭.asIdeal) (LocalizedModule 𝔭.asIdeal.primeCompl M) ∧
      Module.finrank (Localization.AtPrime 𝔭.asIdeal) (LocalizedModule 𝔭.asIdeal.primeCompl M) =
        torsionFreeRank A M := by
  let R := Localization.AtPrime 𝔭.asIdeal; let Mₚ := LocalizedModule 𝔭.asIdeal.primeCompl M
  have : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one h𝔭 R
  have : Module.Finite R Mₚ :=
    Module.Finite.equiv (LocalizedModule.isBaseChange 𝔭.asIdeal.primeCompl M).equiv
  have : Module.IsTorsionFree R Mₚ :=
    isTorsionFree_localizedModule_atPrime_of_isPseudoNull_torsion htors h𝔭.le
  have : Module.Free R Mₚ := Module.free_of_finite_type_torsion_free'
  exact ⟨this, finrank_localizedModule_atPrime_eq_torsionFreeRank 𝔭⟩

/-- If $M$ is finitely generated of torsion-free rank $1$ with pseudo-null torsion over a
Noetherian integrally closed domain $A$, then $M_{\mathfrak{p}} \simeq A_{\mathfrak{p}}$ at every
height-one prime $\mathfrak{p}$. -/
theorem nonempty_linearEquiv_localizedModule_atPrime_of_torsionFreeRank_eq_one
    (hrank : torsionFreeRank A M = 1) (htors : IsPseudoNull A (Submodule.torsion A M))
    {𝔭 : PrimeSpectrum A} (h𝔭 : 𝔭.asIdeal.height = 1) :
    Nonempty (LocalizedModule 𝔭.asIdeal.primeCompl M ≃ₗ[Localization.AtPrime 𝔭.asIdeal]
      Localization.AtPrime 𝔭.asIdeal) := by
  let R := Localization.AtPrime 𝔭.asIdeal
  have : Module.Finite R (LocalizedModule 𝔭.asIdeal.primeCompl M) :=
    Module.Finite.equiv (LocalizedModule.isBaseChange 𝔭.asIdeal.primeCompl M).equiv
  obtain ⟨_, hfinrank⟩ := free_and_finrank_localizedModule_atPrime_of_isPseudoNull_torsion htors h𝔭
  exact ⟨(Module.finBasisOfFinrankEq R _ (hfinrank.trans hrank)).equivFun.trans
    (LinearEquiv.funUnique (Fin 1) R R)⟩

/-- **Rank-1 pseudo-null torsion criterion for pseudo-cyclicity**: over a Noetherian integrally
closed domain $A$, every finitely generated $A$-module of torsion-free rank $1$ with pseudo-null
torsion submodule is pseudo-cyclic over $A$. -/
theorem isPseudoCyclic_of_torsionFreeRank_eq_one_of_isPseudoNull_torsion
    (hrank : torsionFreeRank A M = 1) (htors : IsPseudoNull A (Submodule.torsion A M)) :
    IsPseudoCyclic A M := fun 𝔭 h𝔭 ↦ by
  obtain ⟨e⟩ :=
    nonempty_linearEquiv_localizedModule_atPrime_of_torsionFreeRank_eq_one hrank htors h𝔭
  refine ⟨e.symm 1, eq_top_iff.mpr fun y _ ↦ Submodule.mem_span_singleton.mpr ⟨e y, ?_⟩⟩
  rw [← map_smul, smul_eq_mul, mul_one, e.symm_apply_apply]

end RankOnePseudoCyclic

section CoprimeDivisorPseudoNullity

variable {A : Type*} [CommRing A] [IsNoetherianRing A]

/-- Over a Noetherian ring $A$, an injection $T \hookrightarrow M$ into a finitely generated
torsion $A$-module satisfies $\mathrm{div}_A(T) \le \mathrm{div}_A(M)$. -/
theorem charDivisor_le_of_injective {T M : Type*} [AddCommGroup T] [Module A T]
    [AddCommGroup M] [Module A M] [Module.Finite A M] (hM : Module.IsTorsion A M)
    {f : T →ₗ[A] M} (hf : Function.Injective f) : charDivisor A T ≤ charDivisor A M := by
  rw [charDivisor_eq_add_of_exact hM (LinearMap.exact_iff.mpr (Submodule.ker_mkQ _)) hf
    (Submodule.mkQ_surjective _)]
  exact le_self_add

/-- Over a Noetherian ring $A$, a surjection $M \twoheadrightarrow Q$ from a finitely generated
torsion $A$-module satisfies $\mathrm{div}_A(Q) \le \mathrm{div}_A(M)$. -/
theorem charDivisor_le_of_surjective {M Q : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M]
    [AddCommGroup Q] [Module A Q] (hM : Module.IsTorsion A M)
    {f : M →ₗ[A] Q} (hf : Function.Surjective f) : charDivisor A Q ≤ charDivisor A M := by
  rw [charDivisor_eq_add_of_exact hM (LinearMap.exact_iff.mpr (Submodule.range_subtype _).symm)
    (LinearMap.ker f).subtype_injective hf]
  exact le_add_self

/-- **Coprime-divisor torsion pseudo-nullity criterion**: over a Noetherian ring $A$, if $T$
embeds into finitely generated torsion $A$-modules $M_1, M_2$ with
$\mathrm{div}_A(M_1) \sqcap \mathrm{div}_A(M_2) = 0$, then $T$ is pseudo-null over $A$. -/
theorem isPseudoNull_of_injective_of_disjoint_charDivisor
    {T M₁ M₂ : Type*} [AddCommGroup T] [Module A T]
    [AddCommGroup M₁] [Module A M₁] [Module.Finite A M₁]
    [AddCommGroup M₂] [Module A M₂] [Module.Finite A M₂]
    (hM₁ : Module.IsTorsion A M₁) (hM₂ : Module.IsTorsion A M₂)
    {f₁ : T →ₗ[A] M₁} {f₂ : T →ₗ[A] M₂}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (hdisj : charDivisor A M₁ ⊓ charDivisor A M₂ = 0) : IsPseudoNull A T := by
  have : Module.Finite A T := Module.Finite.of_injective f₁ hf₁
  have hT : Module.IsTorsion A T := fun t ↦ by
    obtain ⟨a, ha⟩ := @hM₁ (f₁ t)
    exact ⟨a, hf₁ (by rw [Submonoid.smul_def, map_smul, ← Submonoid.smul_def, ha, map_zero])⟩
  exact (charDivisor_eq_zero_iff hT).mp <| le_antisymm
    (hdisj ▸ le_inf (charDivisor_le_of_injective hM₁ hf₁) (charDivisor_le_of_injective hM₂ hf₂))
    bot_le

end CoprimeDivisorPseudoNullity

section PseudoCyclicWitnesses

private lemma int_smul_quotient_two_eq_zero {a : ℤ} (ha : (2 : ℤ) ∣ a)
    (q : ℤ ⧸ Ideal.span {(2 : ℤ)}) : a • q = 0 := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
  change Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) a * Ideal.Quotient.mk _ b = 0
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact dvd_mul_of_dvd_left ha b

private lemma int_smul_quotient_two_eq_self {a : ℤ} (ha : ¬ (2 : ℤ) ∣ a)
    (q : ℤ ⧸ Ideal.span {(2 : ℤ)}) : a • q = q := by
  have h0 := int_smul_quotient_two_eq_zero (a := a - 1) (by omega) q
  rwa [sub_smul, one_smul, sub_eq_zero] at h0

/-- Positive nontrivial witness: $\mathbb{Z} / (2)$ is nontrivial and pseudo-cyclic over
$\mathbb{Z}$. -/
theorem isPseudoCyclic_int_quotient_two :
    Nontrivial (ℤ ⧸ Ideal.span {(2 : ℤ)}) ∧ IsPseudoCyclic ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) :=
  ⟨Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ by
      have : (2 : ℤ) ∣ 1 := Ideal.mem_span_singleton.mp ((Ideal.eq_top_iff_one _).mp htop); omega,
    isPseudoCyclic_quotient (Ideal.span {(2 : ℤ)})⟩

/-- Negative nontrivial witness: $\mathbb{Z} / (2) \times \mathbb{Z} / (2)$ is nontrivial and not
pseudo-cyclic over $\mathbb{Z}$ (its localization at $(2)$ is not cyclic). -/
theorem not_isPseudoCyclic_int_quotient_two_prod :
    Nontrivial ((ℤ ⧸ Ideal.span {(2 : ℤ)}) × (ℤ ⧸ Ideal.span {(2 : ℤ)})) ∧
      ¬ IsPseudoCyclic ℤ ((ℤ ⧸ Ideal.span {(2 : ℤ)}) × (ℤ ⧸ Ideal.span {(2 : ℤ)})) := by
  have : Nontrivial (ℤ ⧸ Ideal.span {(2 : ℤ)}) := isPseudoCyclic_int_quotient_two.1
  refine ⟨inferInstance, fun hpc ↦ ?_⟩
  let Q := ℤ ⧸ Ideal.span {(2 : ℤ)}
  have hIprime : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
  let 𝔭 : PrimeSpectrum ℤ := ⟨Ideal.span {(2 : ℤ)}, hIprime⟩
  obtain ⟨x, hx⟩ := hpc 𝔭 (Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero (by norm_num)) Int.prime_two.not_isUnit)
  induction x using LocalizedModule.induction_on with | h uv t =>
  rcases uv with ⟨u, v⟩
  let q₀ : Q := Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) 1
  have hq₀ : q₀ ≠ 0 := fun h0 ↦ by
    have : (2 : ℤ) ∣ 1 := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0); omega
  have hodd : ∀ (s : 𝔭.asIdeal.primeCompl) (q : ℤ ⧸ Ideal.span {(2 : ℤ)}), (s : ℤ) • q = q :=
    fun s q ↦ int_smul_quotient_two_eq_self (fun h ↦ s.2 (Ideal.mem_span_singleton.mpr h)) q
  obtain ⟨r₁, hr₁⟩ := Submodule.mem_span_singleton.mp
    (hx.symm ▸ Submodule.mem_top (x := LocalizedModule.mk ((q₀, (0 : Q)) : Q × Q) 1))
  obtain ⟨r₂, hr₂⟩ := Submodule.mem_span_singleton.mp
    (hx.symm ▸ Submodule.mem_top (x := LocalizedModule.mk (((0 : Q), q₀) : Q × Q) 1))
  induction r₁ using Localization.induction_on with | H as₁ =>
  induction r₂ using Localization.induction_on with | H as₂ =>
  rcases as₁ with ⟨a₁, _⟩; rcases as₂ with ⟨a₂, _⟩
  rw [LocalizedModule.mk_smul_mk] at hr₁ hr₂
  obtain ⟨_, hw₁⟩ := LocalizedModule.mk_eq.mp hr₁; obtain ⟨_, hw₂⟩ := LocalizedModule.mk_eq.mp hr₂
  have h1 : a₁ • u = q₀ ∧ a₁ • v = 0 := ⟨by
      simpa only [Submonoid.smul_def, Prod.smul_fst, one_smul, Submonoid.coe_mul, mul_smul, hodd]
        using congrArg Prod.fst hw₁,
    by simpa only [Submonoid.smul_def, Prod.smul_snd, one_smul, Submonoid.coe_mul, mul_smul,
        smul_zero, hodd] using congrArg Prod.snd hw₁⟩
  have h2 : a₂ • v = q₀ := by
    simpa only [Submonoid.smul_def, Prod.smul_snd, one_smul, Submonoid.coe_mul, mul_smul, hodd]
      using congrArg Prod.snd hw₂
  have hv0 : v = 0 := (int_smul_quotient_two_eq_self
    (fun hdvd ↦ hq₀ (h1.1.symm.trans (int_smul_quotient_two_eq_zero hdvd u))) v).symm.trans h1.2
  rw [hv0, smul_zero] at h2; exact hq₀ h2.symm

end PseudoCyclicWitnesses

end TauCeti.Iwasawa
