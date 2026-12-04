/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

import PaperLib.RingTheory.DiscreteValuationRing.TorsionHeight
import Mathlib.Algebra.Module.PID
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.QuotSMulTop
import TauCeti.RingTheory.Length

/-!
# Lengths of Principal Quotients and Torsion-Coinvariant Bounds over PIDs and DVRs

This module develops Jordan–Hölder length formulas for principal quotients and sharp inequalities
comparing torsion submodules `Submodule.torsionBy R M a`, coinvariant quotients `M ⧸ (a • ⊤)`, and
residue-field dimensions over principal ideal domains and discrete valuation rings, building on
`TauCeti.RingTheory.Length` (in particular `TauCeti.length_residueField_eq_one` and
`TauCeti.length_quotient_maximalIdeal_eq_one`) and `Mathlib.RingTheory.OrderOfVanishing.Noetherian`:

1. **Simplicity and Jordan–Hölder length of principal quotients**: simplicity of the residue field
   `IsLocalRing.ResidueField A` over any commutative local ring `A`, simplicity of `R ⧸ (p)` over a
   principal ideal ring for irreducible `p`, the length formula `Module.length R (R ⧸ (p ^ n)) = n`
   over a principal ideal domain, and the discrete valuation ring identities
   `Module.length R (R ⧸ (a)) = IsDiscreteValuationRing.addVal R a = emultiplicity π a` for all
   `a ∈ R` (finite whenever `a ≠ 0`).
2. **Torsion-coinvariant length comparison over PIDs**: equality
   `Module.length R M[a] = Module.length R (M ⧸ a • ⊤)` on finite-length modules, finiteness of
   Jordan–Hölder length for finitely generated torsion modules over a principal ideal domain, and
   the inequality `Module.length R M[a] ≤ Module.length R (M ⧸ a • ⊤)` for all finitely generated
   modules over a principal ideal domain.
3. **Uniformizer-power coinvariant and torsion bounds over DVRs**: subadditivity
   `Module.length R (M ⧸ (π ^ α) • ⊤) ≤ α * Module.length R (M ⧸ π • ⊤)` over any commutative ring,
   the residue-dimension identity
   `Module.length R (M ⧸ π • ⊤) = Module.finrank κ(R) (κ(R) ⊗[R] M)`, and the resulting `ℕ∞`- and
   `ℕ`-valued upper bounds on `M[π ^ α]` and `M ⧸ (π ^ α) • ⊤` for finitely generated modules over a
   discrete valuation ring.

## Main declarations

* `IsLocalRing.instSimpleModuleResidueField`, `Module.isSimpleModule_quotient_span_of_irreducible`,
  `Module.length_quotient_span_pow_of_irreducible`: simplicity of `IsLocalRing.ResidueField A` and
  `R ⧸ Ideal.span {p}`, and length `n` of `R ⧸ Ideal.span {p ^ n}` over a PID.
* `IsDiscreteValuationRing.length_quotient_span_pow`,
  `IsDiscreteValuationRing.length_quotient_span_eq_addVal`,
  `IsDiscreteValuationRing.length_quotient_span_eq_emultiplicity`,
  `IsDiscreteValuationRing.length_quotient_span_ne_top`,
  `IsDiscreteValuationRing.isFiniteLength_quotient_span`: length formulas and finiteness for
  principal quotients over a discrete valuation ring.
* `Module.length_torsionBy_eq_length_quotient_smul_top_of_ne_top`,
  `Module.isFiniteLength_of_isTorsion_of_pid`,
  `Module.length_torsionBy_le_length_quotient_smul_top`,
  `Module.toNat_length_torsionBy_le_toNat_length_quotient_smul_top`: torsion-coinvariant length
  equality on finite-length modules and inequality on finitely generated PID modules.
* `Module.length_quotient_pow_smul_top_le`,
  `IsDiscreteValuationRing.length_quotient_smul_top_eq_finrank_tensorProduct`,
  `IsDiscreteValuationRing.length_quotient_pow_smul_top_le_mul_finrank_tensorProduct`,
  `IsDiscreteValuationRing.length_torsionBy_pow_le_mul_finrank_tensorProduct`,
  `IsDiscreteValuationRing.toNat_length_quotient_pow_le_mul_finrank_tensorProduct`,
  `IsDiscreteValuationRing.toNat_length_torsionBy_pow_le_mul_finrank_tensorProduct`: uniformizer
  coinvariant residue-dimension formula and torsion/coinvariant length bounds over a DVR.
-/

@[expose] public section

/-! ### Self-torsion of rings without zero divisors and lengths of principal quotients -/

section SelfTorsionSemiring

variable {R : Type*} [CommSemiring R] [NoZeroDivisors R]

/-- Over a commutative semiring `R` without zero divisors, for every nonzero `a ∈ R`, the
`a`-torsion submodule `Submodule.torsionBy R R a` of `R` over itself is `⊥`. -/
theorem Submodule.torsionBy_self_eq_bot {a : R} (ha : a ≠ 0) :
    Submodule.torsionBy R R a = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  exact (mul_eq_zero.mp ((Submodule.mem_torsionBy_iff a x).mp hx)).resolve_left ha

end SelfTorsionSemiring

section SelfTorsionRing

variable {R : Type*} [CommRing R] [NoZeroDivisors R]

/-- Over a commutative ring `R` without zero divisors, for every nonzero `a ∈ R`, the `a`-torsion
submodule `Submodule.torsionBy R R a` of `R` over itself has Jordan–Hölder length `0`. -/
theorem Module.length_torsionBy_self_eq_zero {a : R} (ha : a ≠ 0) :
    Module.length R (Submodule.torsionBy R R a) = 0 := by
  rw [Submodule.torsionBy_self_eq_bot ha, Module.length_bot]

end SelfTorsionRing

section LocalRingResidueSimple

variable {A : Type*} [CommRing A] [IsLocalRing A]

namespace IsLocalRing

/-- Over any commutative local ring `A`, the residue field `IsLocalRing.ResidueField A` is a simple
`A`-module (of Jordan–Hölder length `1` by `TauCeti.length_residueField_eq_one`). -/
instance instSimpleModuleResidueField : IsSimpleModule A (IsLocalRing.ResidueField A) :=
  (isSimpleModule_iff_isSimpleModule_of_algebraMap_surjective
    (R := A) (S := IsLocalRing.ResidueField A) (M := IsLocalRing.ResidueField A)
    IsLocalRing.residue_surjective).mpr inferInstance

end IsLocalRing

end LocalRingResidueSimple

section PIRSimpleQuotient

variable {R : Type*} [CommRing R] [IsPrincipalIdealRing R]

/-- Over a commutative principal ideal ring `R`, for any irreducible element `p ∈ R`, the quotient
`R ⧸ Ideal.span {p}` is a simple `R`-module. -/
theorem Module.isSimpleModule_quotient_span_of_irreducible {p : R} (hp : Irreducible p) :
    IsSimpleModule R (R ⧸ Ideal.span {p}) :=
  isSimpleModule_iff_quot_maximal.mpr
    ⟨Ideal.span {p}, PrincipalIdealRing.isMaximal_of_irreducible hp, ⟨LinearEquiv.refl R _⟩⟩

end PIRSimpleQuotient

section PIDCyclicQuotientLength

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- Over a principal ideal domain `R`, for any irreducible element `p ∈ R` and `n : ℕ`, the
Jordan–Hölder length of `R ⧸ Ideal.span {p ^ n}` over `R` equals `(n : ℕ∞)`. -/
theorem Module.length_quotient_span_pow_of_irreducible {p : R} (hp : Irreducible p) (n : ℕ) :
    Module.length R (R ⧸ Ideal.span {p ^ n}) = n := by
  change Ring.ord R (p ^ n) = n
  rw [Ring.ord_pow (mem_nonZeroDivisors_of_ne_zero hp.ne_zero) n, Ring.ord_of_irreducible hp,
    nsmul_one]

end PIDCyclicQuotientLength

section DVRQuotientLength

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

namespace IsDiscreteValuationRing

/-- Over a discrete valuation ring `R`, for any irreducible uniformizer `π ∈ R`, the quotient
`R ⧸ Ideal.span {π}` is a simple `R`-module. -/
theorem isSimpleModule_quotient_span_irreducible {π : R} (hπ : Irreducible π) :
    IsSimpleModule R (R ⧸ Ideal.span {π}) :=
  Module.isSimpleModule_quotient_span_of_irreducible hπ

/-- Over a discrete valuation ring `R`, for any irreducible uniformizer `π ∈ R`, the Jordan–Hölder
length of `R ⧸ Ideal.span {π}` over `R` equals `1`. -/
theorem length_quotient_span_irreducible {π : R} (hπ : Irreducible π) :
    Module.length R (R ⧸ Ideal.span {π}) = 1 :=
  Ring.ord_of_irreducible hπ

/-- Over a discrete valuation ring `R`, for any irreducible uniformizer `π ∈ R` and `n : ℕ`, the
Jordan–Hölder length of `R ⧸ Ideal.span {π ^ n}` over `R` equals `(n : ℕ∞)`. -/
theorem length_quotient_span_pow {π : R} (hπ : Irreducible π) (n : ℕ) :
    Module.length R (R ⧸ Ideal.span {π ^ n}) = n :=
  Module.length_quotient_span_pow_of_irreducible hπ n

/-- Over a discrete valuation ring `R`, for any irreducible uniformizer `π ∈ R` and `n : ℕ`, the
quotient `R ⧸ Ideal.span {π ^ n}` has finite Jordan–Hölder length over `R`. -/
theorem isFiniteLength_quotient_span_pow {π : R} (hπ : Irreducible π) (n : ℕ) :
    IsFiniteLength R (R ⧸ Ideal.span {π ^ n}) := by
  rw [← Module.length_ne_top_iff, length_quotient_span_pow hπ n]
  exact ENat.natCast_ne_top n

/-- Over a discrete valuation ring `R`, for every `a ∈ R`, the Jordan–Hölder length of
`R ⧸ Ideal.span {a}` over `R` equals `IsDiscreteValuationRing.addVal R a`. -/
theorem length_quotient_span_eq_addVal (a : R) :
    Module.length R (R ⧸ Ideal.span {a}) = addVal R a :=
  Ring.ord_eq_addVal a

/-- Over a discrete valuation ring `R` with irreducible uniformizer `π ∈ R`, for every `a ∈ R`, the
Jordan–Hölder length of `R ⧸ Ideal.span {a}` over `R` equals `emultiplicity π a`. -/
theorem length_quotient_span_eq_emultiplicity {π : R} (hπ : Irreducible π) (a : R) :
    Module.length R (R ⧸ Ideal.span {a}) = emultiplicity π a :=
  (length_quotient_span_eq_addVal a).trans (emultiplicity_eq_addVal hπ a).symm

/-- Over a discrete valuation ring `R`, for every nonzero `a ∈ R`, the quotient
`R ⧸ Ideal.span {a}` has finite Jordan–Hölder length `Module.length R (R ⧸ Ideal.span {a}) ≠ ⊤`. -/
theorem length_quotient_span_ne_top {a : R} (ha : a ≠ 0) :
    Module.length R (R ⧸ Ideal.span {a}) ≠ ⊤ := by
  rw [length_quotient_span_eq_addVal a]
  exact mt addVal_eq_top_iff.mp ha

/-- Over a discrete valuation ring `R`, for every nonzero `a ∈ R`, the quotient
`R ⧸ Ideal.span {a}` satisfies `IsFiniteLength R`. -/
theorem isFiniteLength_quotient_span {a : R} (ha : a ≠ 0) :
    IsFiniteLength R (R ⧸ Ideal.span {a}) :=
  Module.length_ne_top_iff.mp (length_quotient_span_ne_top ha)

end IsDiscreteValuationRing

end DVRQuotientLength

/-! ### Torsion and coinvariant length bounds over PIDs and DVRs -/

section TorsionCoinvariantEquivs

open scoped Pointwise

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- If `M` is an `R`-module of finite Jordan–Hölder length over a commutative ring `R`, then for
every `a ∈ R`, the `a`-torsion submodule `Submodule.torsionBy R M a` and the coinvariant quotient
`M ⧸ (a • ⊤)` have equal Jordan–Hölder length over `R`. -/
theorem Module.length_torsionBy_eq_length_quotient_smul_top_of_ne_top (a : R)
    (hfin : Module.length R M ≠ ⊤) :
    Module.length R (Submodule.torsionBy R M a) =
      Module.length R (M ⧸ (a • (⊤ : Submodule R M))) := by
  let f : M →ₗ[R] M := LinearMap.lsmul R M a
  have hker : LinearMap.ker f = Submodule.torsionBy R M a := by
    ext x
    simp [f, Submodule.mem_torsionBy_iff]
  have hran : LinearMap.range f = a • (⊤ : Submodule R M) := TauCeti.range_lsmul_eq_smul_top a
  have hex1 : Module.length R M =
      Module.length R (LinearMap.ker f) + Module.length R (LinearMap.range f) :=
    Module.length_eq_add_of_exact (LinearMap.ker f).subtype f.rangeRestrict
      (Submodule.subtype_injective _) f.surjective_rangeRestrict
      (by
        rw [LinearMap.exact_iff, Submodule.range_subtype]
        ext x
        simp [LinearMap.mem_ker])
  have hex2 : Module.length R M =
      Module.length R (LinearMap.range f) + Module.length R (M ⧸ LinearMap.range f) :=
    Module.length_eq_add_of_exact (LinearMap.range f).subtype (LinearMap.range f).mkQ
      (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
      (LinearMap.exact_subtype_mkQ _)
  have hran_ne : Module.length R (LinearMap.range f) ≠ ⊤ := by
    intro htop
    apply hfin
    rw [hex2, htop, top_add]
  have heq : Module.length R (LinearMap.range f) + Module.length R (LinearMap.ker f) =
      Module.length R (LinearMap.range f) + Module.length R (M ⧸ LinearMap.range f) := by
    rw [add_comm, ← hex1, hex2]
  have hcancel := WithTop.add_left_cancel hran_ne heq
  rwa [hker, (Submodule.quotEquivOfEq _ _ hran).length_eq] at hcancel

private noncomputable def torsionByProdEquiv (a : R) :
    Submodule.torsionBy R (M × N) a ≃ₗ[R]
      Submodule.torsionBy R M a × Submodule.torsionBy R N a where
  toFun x := (⟨x.1.1, (Prod.ext_iff.mp x.2).1⟩, ⟨x.1.2, (Prod.ext_iff.mp x.2).2⟩)
  invFun y := ⟨(y.1.1, y.2.1), Prod.ext y.1.2 y.2.2⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext <;> rfl
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl

private noncomputable def quotientSmulTopProdEquiv (a : R) :
    ((M × N) ⧸ (a • (⊤ : Submodule R (M × N)))) ≃ₗ[R]
      (M ⧸ (a • (⊤ : Submodule R M))) × (N ⧸ (a • (⊤ : Submodule R N))) := by
  let φ : (M × N) →ₗ[R] (M ⧸ (a • (⊤ : Submodule R M))) × (N ⧸ (a • (⊤ : Submodule R N))) :=
    LinearMap.prod ((a • (⊤ : Submodule R M)).mkQ.comp (LinearMap.fst R M N))
      ((a • (⊤ : Submodule R N)).mkQ.comp (LinearMap.snd R M N))
  have hker : a • (⊤ : Submodule R (M × N)) = LinearMap.ker φ := by
    ext ⟨m, n⟩
    change (m, n) ∈ a • (⊤ : Submodule R (M × N)) ↔
      (Submodule.Quotient.mk m, Submodule.Quotient.mk n) =
        ((0 : M ⧸ (a • (⊤ : Submodule R M))), (0 : N ⧸ (a • (⊤ : Submodule R N))))
    rw [Prod.mk.injEq, Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
    simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
    exact ⟨fun ⟨⟨x, y⟩, h⟩ ↦ ⟨⟨x, (Prod.ext_iff.mp h).1⟩, ⟨y, (Prod.ext_iff.mp h).2⟩⟩,
      fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ ⟨(x, y), Prod.ext hx hy⟩⟩
  have hsurj : Function.Surjective φ := by
    rintro ⟨qm, qn⟩
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective (a • (⊤ : Submodule R M)) qm
    obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ qn
    exact ⟨(m, n), rfl⟩
  exact (Submodule.quotEquivOfEq _ _ hker).trans (φ.quotKerEquivOfSurjective hsurj)

end TorsionCoinvariantEquivs

section PIDTorsionLengthBounds

open scoped Pointwise

variable {R M : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [AddCommGroup M] [Module R M]

/-- Every finitely generated torsion module over a principal ideal domain has finite Jordan–Hölder
length `Module.length R M ≠ ⊤`. -/
theorem Module.length_ne_top_of_isTorsion_of_pid [Module.Finite R M] (hM : Module.IsTorsion R M) :
    Module.length R M ≠ ⊤ := by
  obtain ⟨ι, fι, p, hp, e, ⟨equiv⟩⟩ := Module.equiv_directSum_of_isTorsion hM
  let eqv := equiv.trans (DirectSum.linearEquivFunOnFintype R ι fun i ↦ R ⧸ Ideal.span {p i ^ e i})
  rw [eqv.length_eq, Module.length_pi_of_fintype]
  have hterm : ∀ i : ι, Module.length R (R ⧸ Ideal.span {p i ^ e i}) = e i :=
    fun i ↦ Module.length_quotient_span_pow_of_irreducible (hp i) (e i)
  simp_rw [hterm]
  exact ne_of_eq_of_ne (Nat.cast_sum Finset.univ e).symm (ENat.natCast_ne_top _)

/-- Every finitely generated torsion module over a principal ideal domain satisfies
`IsFiniteLength R M`. -/
theorem Module.isFiniteLength_of_isTorsion_of_pid [Module.Finite R M] (hM : Module.IsTorsion R M) :
    IsFiniteLength R M :=
  Module.length_ne_top_iff.mp (Module.length_ne_top_of_isTorsion_of_pid hM)

/-- For a finitely generated module `M` over a principal ideal domain `R` and any nonzero `a ∈ R`,
the coinvariant quotient `M ⧸ (a • ⊤)` has finite Jordan–Hölder length. -/
theorem Module.length_quotient_smul_top_ne_top_of_pid [Module.Finite R M] {a : R} (ha : a ≠ 0) :
    Module.length R (M ⧸ (a • (⊤ : Submodule R M))) ≠ ⊤ := by
  refine Module.length_ne_top_of_isTorsion_of_pid fun q ↦ ?_
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  refine ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, ?_⟩
  change a • (Submodule.Quotient.mk m : M ⧸ (a • (⊤ : Submodule R M))) = 0
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_pointwise_smul m a ⊤ trivial

/-- For a finitely generated module `M` over a principal ideal domain `R` and any nonzero `a ∈ R`,
the `a`-torsion submodule `Submodule.torsionBy R M a` has finite Jordan–Hölder length. -/
theorem Module.length_torsionBy_ne_top_of_pid [Module.Finite R M] {a : R} (ha : a ≠ 0) :
    Module.length R (Submodule.torsionBy R M a) ≠ ⊤ := by
  refine Module.length_ne_top_of_isTorsion_of_pid fun x ↦ ?_
  refine ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, ?_⟩
  ext
  exact x.2

/-- Over a principal ideal domain `R`, for any finitely generated `R`-module `M` and every `a ∈ R`,
the Jordan–Hölder length of `Submodule.torsionBy R M a` is at most that of `M ⧸ (a • ⊤)`. -/
theorem Module.length_torsionBy_le_length_quotient_smul_top [Module.Finite R M] (a : R) :
    Module.length R (Submodule.torsionBy R M a) ≤
      Module.length R (M ⧸ (a • (⊤ : Submodule R M))) := by
  by_cases ha : a = 0
  · subst ha
    have htop : Submodule.torsionBy R M (0 : R) = ⊤ := by ext x; simp
    have hbot : (0 : R) • (⊤ : Submodule R M) = ⊥ := by simp
    rw [htop, hbot, Module.length_top, (Submodule.quotEquivOfEqBot ⊥ rfl).length_eq]
  · obtain ⟨n, ι, fι, p, hp, e, ⟨equiv⟩⟩ := Module.equiv_free_prod_directSum R M
    let F := Fin n → R
    let T := ∀ i : ι, R ⧸ Ideal.span {p i ^ e i}
    let eqv : M ≃ₗ[R] F × T :=
      equiv.trans ((Finsupp.linearEquivFunOnFinite R R (Fin n)).prodCongr
        (DirectSum.linearEquivFunOnFintype R ι fun i ↦ R ⧸ Ideal.span {p i ^ e i}))
    have htor_eq : Module.length R (Submodule.torsionBy R M a) =
        Module.length R (Submodule.torsionBy R F a) +
          Module.length R (Submodule.torsionBy R T a) := by
      have e1 : Submodule.torsionBy R M a ≃ₗ[R] Submodule.torsionBy R (F × T) a :=
        (Submodule.equivMapOfInjective (eqv : M →ₗ[R] F × T) eqv.injective _).trans
          (LinearEquiv.ofEq _ _ (eqv.map_torsionBy a))
      rw [e1.length_eq, (torsionByProdEquiv a).length_eq, Module.length_prod]
    have hquot_eq : Module.length R (M ⧸ (a • (⊤ : Submodule R M))) =
        Module.length R (F ⧸ (a • (⊤ : Submodule R F))) +
          Module.length R (T ⧸ (a • (⊤ : Submodule R T))) := by
      rw [(QuotSMulTop.congr a eqv).length_eq, (quotientSmulTopProdEquiv a).length_eq,
        Module.length_prod]
    have hF : Module.length R (Submodule.torsionBy R F a) = 0 := by
      have hbotF : Submodule.torsionBy R F a = ⊥ :=
        (Submodule.eq_bot_iff _).mpr fun x hx ↦ funext fun j ↦ (Submodule.eq_bot_iff _).mp
          (Submodule.torsionBy_self_eq_bot ha) (x j)
          (congr_fun ((Submodule.mem_torsionBy_iff a x).mp hx) j)
      rw [hbotF, Module.length_bot]
    have hT_fin : Module.length R T ≠ ⊤ := by
      rw [Module.length_pi_of_fintype]
      have hterm : ∀ i : ι, Module.length R (R ⧸ Ideal.span {p i ^ e i}) = e i :=
        fun i ↦ Module.length_quotient_span_pow_of_irreducible (hp i) (e i)
      simp_rw [hterm]
      exact ne_of_eq_of_ne (Nat.cast_sum Finset.univ e).symm (ENat.natCast_ne_top _)
    have hT : Module.length R (Submodule.torsionBy R T a) =
        Module.length R (T ⧸ (a • (⊤ : Submodule R T))) :=
      Module.length_torsionBy_eq_length_quotient_smul_top_of_ne_top a hT_fin
    rw [htor_eq, hquot_eq, hF, hT, zero_add]
    exact le_add_self

/-- For a finitely generated module `M` over a principal ideal domain `R` and any nonzero `a ∈ R`,
the extracted natural-number Jordan–Hölder lengths satisfy
`(Module.length R (Submodule.torsionBy R M a)).toNat ≤ (Module.length R (M ⧸ (a • ⊤))).toNat`. -/
theorem Module.toNat_length_torsionBy_le_toNat_length_quotient_smul_top [Module.Finite R M]
    {a : R} (ha : a ≠ 0) :
    (Module.length R (Submodule.torsionBy R M a)).toNat ≤
      (Module.length R (M ⧸ (a • (⊤ : Submodule R M)))).toNat :=
  ENat.toNat_le_toNat (Module.length_torsionBy_le_length_quotient_smul_top a)
    (Module.length_quotient_smul_top_ne_top_of_pid ha)

end PIDTorsionLengthBounds

section CommRingPowSmulLengthBound

open scoped Pointwise

variable {R : Type*} [CommRing R]

/-- Over any commutative ring `R`, for any `π ∈ R`, `R`-module `M`, and `α : ℕ`, the Jordan–Hölder
length of `M ⧸ ((π ^ α) • ⊤)` is at most `α * Module.length R (M ⧸ (π • ⊤))`. -/
theorem Module.length_quotient_pow_smul_top_le (π : R) (M : Type*) [AddCommGroup M] [Module R M]
    (α : ℕ) :
    Module.length R (M ⧸ ((π ^ α) • (⊤ : Submodule R M))) ≤
      α * Module.length R (M ⧸ (π • (⊤ : Submodule R M))) := by
  induction α with
  | zero =>
    have : Subsingleton (M ⧸ (((π ^ 0) • (⊤ : Submodule R M)))) :=
      Submodule.Quotient.subsingleton_iff.mpr (by simp)
    simp
  | succ α ih =>
    let S : Submodule R M := (π ^ (α + 1)) • ⊤
    let T : Submodule R M := (π ^ α) • ⊤
    have hST : S ≤ T := Submodule.pPow_smul_top_anti π M (Nat.le_succ α)
    have hexact : Module.length R (M ⧸ S) =
        Module.length R (Submodule.map S.mkQ T) + Module.length R (M ⧸ T) := by
      rw [TauCeti.length_quotient_eq_length_map_add_length_quotient_sup T S, sup_eq_right.mpr hST]
    let φ0 : M →ₗ[R] Submodule.map S.mkQ T :=
      { toFun := fun m ↦ ⟨S.mkQ ((π ^ α) • m),
          ⟨(π ^ α) • m, Submodule.smul_mem_pointwise_smul m (π ^ α) ⊤ trivial, rfl⟩⟩
        map_add' := fun x y ↦ by ext; simp [smul_add]
        map_smul' := fun r x ↦ by
          ext
          simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, ← map_smul]
          congr 1
          rw [smul_comm] }
    have hker : π • (⊤ : Submodule R M) ≤ LinearMap.ker φ0 := by
      intro x hx
      rcases (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx with ⟨m, -, rfl⟩
      rw [LinearMap.mem_ker, Subtype.ext_iff]
      change S.mkQ ((π ^ α) • (π • m)) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← mul_smul, ← pow_succ]
      exact Submodule.smul_mem_pointwise_smul m (π ^ (α + 1)) ⊤ trivial
    let ψ : (M ⧸ (π • (⊤ : Submodule R M))) →ₗ[R] Submodule.map S.mkQ T :=
      Submodule.liftQ _ φ0 hker
    have hsurj : Function.Surjective ψ := by
      rintro ⟨y, hy⟩
      rcases Submodule.mem_map.mp hy with ⟨m', hm', rfl⟩
      rcases (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hm' with ⟨m, -, rfl⟩
      exact ⟨Submodule.Quotient.mk m, rfl⟩
    have hstep : Module.length R (Submodule.map S.mkQ T) ≤
        Module.length R (M ⧸ (π • (⊤ : Submodule R M))) :=
      Module.length_le_of_surjective ψ hsurj
    calc
      Module.length R (M ⧸ S) =
          Module.length R (Submodule.map S.mkQ T) + Module.length R (M ⧸ T) := hexact
      _ ≤ Module.length R (M ⧸ (π • (⊤ : Submodule R M))) +
            α * Module.length R (M ⧸ (π • (⊤ : Submodule R M))) := add_le_add hstep ih
      _ = ((α + 1 : ℕ) : ℕ∞) * Module.length R (M ⧸ (π • (⊤ : Submodule R M))) := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

end CommRingPowSmulLengthBound

section DVRTorsionResidueBounds

open TensorProduct
open scoped Pointwise

variable {R M : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup M] [Module R M]

namespace IsDiscreteValuationRing

/-- Over a discrete valuation ring `R` with irreducible uniformizer `π ∈ R`, for any finitely
generated `R`-module `M`, the Jordan–Hölder length of `M ⧸ (π • ⊤)` over `R` equals the
`IsLocalRing.ResidueField R`-dimension of `IsLocalRing.ResidueField R ⊗[R] M`. -/
theorem length_quotient_smul_top_eq_finrank_tensorProduct [Module.Finite R M] {π : R}
    (hπ : Irreducible π) :
    Module.length R (M ⧸ (π • (⊤ : Submodule R M))) =
      Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] M) := by
  have hm : IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) = π • (⊤ : Submodule R M) := by
    simpa [hπ.maximalIdeal_eq, pow_one] using Submodule.span_singleton_pow_smul_top (M := M) π 1
  let eR : (IsLocalRing.ResidueField R ⊗[R] M) ≃ₗ[R] (M ⧸ (π • (⊤ : Submodule R M))) :=
    (TensorProduct.quotTensorEquivQuotSMul M (IsLocalRing.maximalIdeal R)).trans
      (Submodule.quotEquivOfEq _ _ hm)
  have : Module.Finite R (IsLocalRing.ResidueField R ⊗[R] M) := Module.Finite.equiv eR.symm
  have : Module.Finite (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] M) :=
    Module.Finite.of_restrictScalars_finite R _ _
  rw [← eR.length_eq,
    Module.length_eq_of_surjective (S := R) (R := IsLocalRing.ResidueField R)
      IsLocalRing.residue_surjective,
    Module.length_eq_finrank]

/-- Over a discrete valuation ring `R` with irreducible uniformizer `π ∈ R`, for any finitely
generated `R`-module `M` and `α : ℕ`, the Jordan–Hölder length of `M ⧸ ((π ^ α) • ⊤)` over `R` is
at most `(α * Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] M) : ℕ)`.
-/
theorem length_quotient_pow_smul_top_le_mul_finrank_tensorProduct [Module.Finite R M] {π : R}
    (hπ : Irreducible π) (α : ℕ) :
    Module.length R (M ⧸ ((π ^ α) • (⊤ : Submodule R M))) ≤
      (α * Module.finrank (IsLocalRing.ResidueField R)
        (IsLocalRing.ResidueField R ⊗[R] M) : ℕ) := by
  simpa [length_quotient_smul_top_eq_finrank_tensorProduct hπ] using
    Module.length_quotient_pow_smul_top_le π M α

/-- Over a discrete valuation ring `R` with irreducible uniformizer `π ∈ R`, for any finitely
generated `R`-module `M` and `α : ℕ`, the Jordan–Hölder length of `Submodule.torsionBy R M (π ^ α)`
over `R` is at most
`(α * Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] M) : ℕ)`. -/
theorem length_torsionBy_pow_le_mul_finrank_tensorProduct [Module.Finite R M] {π : R}
    (hπ : Irreducible π) (α : ℕ) :
    Module.length R (Submodule.torsionBy R M (π ^ α)) ≤
      (α * Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] M) : ℕ) :=
  (Module.length_torsionBy_le_length_quotient_smul_top (π ^ α)).trans
    (length_quotient_pow_smul_top_le_mul_finrank_tensorProduct hπ α)

/-- Over a discrete valuation ring `R` with irreducible uniformizer `π ∈ R`, for any finitely
generated `R`-module `M` and `α : ℕ`, the extracted natural-number lengths satisfy
`(Module.length R (Submodule.torsionBy R M (π ^ α))).toNat ≤
  (Module.length R (M ⧸ ((π ^ α) • ⊤))).toNat`. -/
theorem toNat_length_torsionBy_pow_le_toNat_length_quotient [Module.Finite R M] {π : R}
    (hπ : Irreducible π) (α : ℕ) :
    (Module.length R (Submodule.torsionBy R M (π ^ α))).toNat ≤
      (Module.length R (M ⧸ ((π ^ α) • (⊤ : Submodule R M)))).toNat :=
  Module.toNat_length_torsionBy_le_toNat_length_quotient_smul_top (pow_ne_zero α hπ.ne_zero)

/-- Over a discrete valuation ring `R` with irreducible uniformizer `π ∈ R`, for any finitely
generated `R`-module `M` and `α : ℕ`, the extracted natural-number length of `M ⧸ ((π ^ α) • ⊤)` is
at most `α * Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] M)`. -/
theorem toNat_length_quotient_pow_le_mul_finrank_tensorProduct [Module.Finite R M] {π : R}
    (hπ : Irreducible π) (α : ℕ) :
    (Module.length R (M ⧸ ((π ^ α) • (⊤ : Submodule R M)))).toNat ≤
      α * Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] M) := by
  simpa using ENat.toNat_le_toNat
    (length_quotient_pow_smul_top_le_mul_finrank_tensorProduct (M := M) hπ α)
    (ENat.natCast_ne_top _)

/-- Over a discrete valuation ring `R` with irreducible uniformizer `π ∈ R`, for any finitely
generated `R`-module `M` and `α : ℕ`, the extracted natural-number length of
`Submodule.torsionBy R M (π ^ α)` is at most
`α * Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] M)`. -/
theorem toNat_length_torsionBy_pow_le_mul_finrank_tensorProduct [Module.Finite R M] {π : R}
    (hπ : Irreducible π) (α : ℕ) :
    (Module.length R (Submodule.torsionBy R M (π ^ α))).toNat ≤
      α * Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] M) :=
  (toNat_length_torsionBy_pow_le_toNat_length_quotient hπ α).trans
    (toNat_length_quotient_pow_le_mul_finrank_tensorProduct hπ α)

end IsDiscreteValuationRing

end DVRTorsionResidueBounds
