/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.ExtensionCocycle
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.RibetLattice
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.CuspidalSelmer.PelCuspidalHecke

import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.NumberTheory.Padics.Module

/-!
# Ribet and Bellaïche–Chenevier Selmer Injections into `plusTateShafarevich`

This module proves the Ribet (1976) and Bellaïche–Chenevier (2009) off-diagonal GMA dual
injection into the conjugate-self-dual plus Shafarevich–Tate module
`plusTateShafarevich ℓ E S hSℓ e`, verifies local unramified and crystalline/split conditions,
establishes unconditional `ℕ∞` Jordan--Hölder length bounds via DVR Matlis duality, and proves
explicitly guarded `ℕ`-valued (`Module.length ≠ ⊤` and `[Finite ...]`) arithmetic length bounds,
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `padicQuotPowToDiv`: canonical injective `ℤ_[ℓ]`-linear embedding
  `ℤ_[ℓ] ⧸ (ℓ ^ N) ↪ PadicQuotientZ ℓ` sending `z mod ℓ ^ N` to `[z / ℓ ^ N]`.
* `pelExtCocycleFun`, `pelExtCocycleZ1`, `pelExtClassH1`: continuous inhomogeneous `1`-cocycle
  and cohomology class in `H¹(G_{E, S}, ℚ_ℓ / ℤ_ℓ(-e))` attached to any `ℤ_[ℓ]`-linear functional
  `φ : OffDiagQuot E_gma I i j →ₗ[ℤ_[ℓ]] PadicQuotientZ ℓ`.
* `pelGmaDualToPlusSha`, `pelGmaMatlisDualToPlusSha`: genuine `ℤ_[ℓ]`-linear homomorphisms
  sending the divisible dual `(OffDiagQuot E_gma I i j →ₗ[ℤ_[ℓ]] PadicQuotientZ ℓ)` and the
  finite-exponent Matlis dual `(OffDiagQuot E_gma I i j →ₗ[ℤ_[ℓ]] (ℤ_[ℓ] ⧸ (ℓ ^ N)))` into
  `plusTateShafarevich ℓ E S hSℓ e`.

## Main results

* `dvr_length_le_length_hom_torsion`, `dvr_length_hom_torsion_eq_length_unconditional`,
  `padicInt_length_le_length_hom_padicQuotientZ`: unconditional DVR Matlis-dual length
  preservation in `ℕ∞` for all `ϖ ^ N`-torsion modules without finite-length hypotheses.
* `pelExtClass_mem_unramifiedOutsideTateShafarevich`, `pelExtClass_unramified_outside_S`,
  `pelExtClass_mem_plusTateShafarevich`: verification of local crystalline/split triviality at
  every `v ∈ S`, unramifiedness outside `S`, and conjugate-self-dual `+1`-eigenspace membership.
* `pelGmaDualToPlusSha_injective`, `pelGmaMatlisDualToPlusSha_injective`: proof of injectivity
  into `plusTateShafarevich` directly from `(h_diag, h_sep, h_gen)` without assuming injectivity.
* `pelOffDiagQuot_length_le_plusSha`, `pelOffDiagQuot_length_ne_top_and_toNat_le_plusSha`,
  `pelOffDiagQuot_pow_le_card_and_log_bound_of_finite`: `ℕ∞` and explicitly guarded `ℕ`/log
  Selmer length bounds.
* `pelAdaptedGma_dualToPlusSha_injective_and_length_le`,
  `pelRibet_nonsplit_class_and_unramified`: direct bridges to `PelCuspidalHecke.pelAdaptedGma`
  and `RibetLattice`.

## References

* J. Bellaïche and G. Chenevier, *Families of Galois Representations and Selmer Groups*,
  Astérisque **324**, Société Mathématique de France (2009), Theorem 1.5.5 and Chapters 8–9,
  doi:10.24033/ast.782.
* K. A. Ribet, *A modular construction of unramified $p$-extensions of $\mathbb{Q}(\mu_p)$*,
  Invent. Math. **34** (1976), 151–162, doi:10.1007/BF01403065.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
  Grundlehren der mathematischen Wissenschaften **323**, Springer (2008),
  doi:10.1007/978-3-540-37889-1.
-/

public section

noncomputable section

open scoped BigOperators NumberField
open IsDedekindDomain NumberField TauCeti
open PaperLib.NumberTheory.Automorphic.CongruenceIdeal
open PaperLib.NumberTheory.Iwasawa.CongruenceIdeal

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.CuspidalSelmer

/-! ### Section 1: Unconditional DVR Matlis-Dual Length Preservation and Divisible Embedding -/

section UnconditionalMatlisDuality

/-- Canonical `ℤ_[ℓ]`-linear embedding `ℤ_[ℓ] ⧸ (ℓ ^ N) → PadicQuotientZ ℓ` sending
`z mod ℓ ^ N` to `[z / ℓ ^ N] ∈ ℚ_[ℓ] ⧸ ℤ_[ℓ]`. -/
@[expose]
def padicQuotPowToDiv (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (N : ℕ) :
    (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ N}) →ₗ[ℤ_[ℓ]] PadicQuotientZ ℓ :=
  Submodule.liftQ (Ideal.span {(ℓ : ℤ_[ℓ]) ^ N})
    { toFun := fun z ↦ Submodule.Quotient.mk ((z : ℚ_[ℓ]) / ((ℓ : ℚ_[ℓ]) ^ N))
      map_add' := fun z₁ z₂ ↦ by
        rw [← Submodule.Quotient.mk_add]
        congr 1
        push_cast
        rw [add_div]
      map_smul' := fun c z ↦ by
        simp only [RingHom.id_apply]
        rw [← Submodule.Quotient.mk_smul]
        congr 1
        change ((c * z : ℤ_[ℓ]) : ℚ_[ℓ]) / (ℓ : ℚ_[ℓ]) ^ N =
          (c : ℚ_[ℓ]) * ((z : ℚ_[ℓ]) / (ℓ : ℚ_[ℓ]) ^ N)
        push_cast
        rw [mul_div_assoc] }
    (by
      intro z hz
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk ((z : ℚ_[ℓ]) / ((ℓ : ℚ_[ℓ]) ^ N)) = (0 : PadicQuotientZ ℓ)
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
      rw [Ideal.mem_span_singleton] at hz
      obtain ⟨w, rfl⟩ := hz
      refine ⟨w, ?_⟩
      have hℓ_ne : ((ℓ : ℚ_[ℓ]) ^ N) ≠ 0 :=
        pow_ne_zero N (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)
      change (w : ℚ_[ℓ]) * 1 = (((ℓ : ℤ_[ℓ]) ^ N * w : ℤ_[ℓ]) : ℚ_[ℓ]) / (ℓ : ℚ_[ℓ]) ^ N
      push_cast
      rw [mul_one, mul_div_cancel_left₀ _ hℓ_ne])

/-- Evaluation of `padicQuotPowToDiv ℓ N` on a coset `Ideal.Quotient.mk _ z`. -/
@[simp]
theorem padicQuotPowToDiv_mk (ℓ : ℕ) [Fact ℓ.Prime] (N : ℕ) (z : ℤ_[ℓ]) :
    padicQuotPowToDiv ℓ N (Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ]) ^ N}) z) =
      Submodule.Quotient.mk ((z : ℚ_[ℓ]) / ((ℓ : ℚ_[ℓ]) ^ N)) :=
  rfl

/-- **Injectivity of the finite-exponent divisible embedding** `ℤ_[ℓ] ⧸ (ℓ ^ N) ↪ ℚ_[ℓ] ⧸ ℤ_[ℓ]`. -/
theorem padicQuotPowToDiv_injective (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (N : ℕ) :
    Function.Injective (padicQuotPowToDiv ℓ N) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [LinearMap.mem_ker, padicQuotPowToDiv_mk, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_span_singleton] at hq
  obtain ⟨w, hw⟩ := hq
  have hℓ_ne : ((ℓ : ℚ_[ℓ]) ^ N) ≠ 0 :=
    pow_ne_zero N (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)
  have hz_coe : (z : ℚ_[ℓ]) = (((ℓ : ℤ_[ℓ]) ^ N * w : ℤ_[ℓ]) : ℚ_[ℓ]) := by
    have h1 : (w : ℚ_[ℓ]) = (z : ℚ_[ℓ]) / (ℓ : ℚ_[ℓ]) ^ N := by simpa [Algebra.smul_def] using hw
    push_cast
    rw [mul_comm, h1, div_mul_cancel₀ _ hℓ_ne]
  have hz_eq : z = (ℓ : ℤ_[ℓ]) ^ N * w := Subtype.val_injective hz_coe
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨w, hz_eq⟩

private lemma exists_functional_vanishing_on_sub_ne_zero {R M : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [AddCommGroup M] [Module R M] {ϖ : R} (hϖ : Irreducible ϖ)
    {N : ℕ} (htor : ∀ m : M, (ϖ ^ N) • m = 0) {A B : Submodule R M} (hAB : A < B) :
    ∃ f : M →ₗ[R] (R ⧸ Ideal.span {ϖ ^ N}), (∀ a ∈ A, f a = 0) ∧ ∃ b ∈ B, f b ≠ 0 := by
  obtain ⟨b, hbB, hbA⟩ := IsConcreteLE.exists_of_lt hAB
  let q : M ⧸ A := Submodule.Quotient.mk b
  have hq0 : q ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    exact hbA
  have htorQ : ∀ y : M ⧸ A, (ϖ ^ N) • y = 0 := fun y ↦ by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective A y
    rw [← Submodule.Quotient.mk_smul, htor m, Submodule.Quotient.mk_zero]
  let annQ : Ideal R := Submodule.annihilator (Submodule.span R {q})
  have hmemN : ϖ ^ N ∈ annQ := by
    rw [Submodule.mem_annihilator_span_singleton]
    exact htorQ q
  have hann_ne_bot : annQ ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    exact ⟨ϖ ^ N, hmemN, pow_ne_zero N hϖ.ne_zero⟩
  obtain ⟨m, hm⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hann_ne_bot hϖ
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [hm_eq, pow_zero, Ideal.span_singleton_one] at hm
    have h1 : (1 : R) ∈ annQ := hm ▸ Submodule.mem_top
    rw [Submodule.mem_annihilator_span_singleton, one_smul] at h1
    exact hq0 h1
  have hmN : m ≤ N := by
    have hdvd : ϖ ^ m ∣ ϖ ^ N := by
      rw [← Ideal.mem_span_singleton, ← hm]
      exact hmemN
    have hval := IsDiscreteValuationRing.addVal_le_iff_dvd.mpr hdvd
    rw [hϖ.addVal_pow m, hϖ.addVal_pow N, Nat.cast_le] at hval
    exact hval
  let evalQ : R →ₗ[R] Submodule.span R {q} :=
    { toFun := fun r ↦ ⟨r • q, Submodule.mem_span_singleton.mpr ⟨r, rfl⟩⟩
      map_add' := fun r₁ r₂ ↦ Subtype.ext (add_smul r₁ r₂ q)
      map_smul' := fun c r ↦ Subtype.ext (mul_smul c r q) }
  have hevalQ_surj : Function.Surjective evalQ := fun ⟨y, hy⟩ ↦ by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨r, Subtype.ext hr⟩
  have hker_evalQ : LinearMap.ker evalQ = Ideal.span {ϖ ^ m} := by
    rw [← hm]
    ext r
    simp only [LinearMap.mem_ker, evalQ, LinearMap.coe_mk, AddHom.coe_mk, Subtype.ext_iff,
      ZeroMemClass.coe_zero, annQ, Submodule.mem_annihilator_span_singleton]
  let gCyc : (R ⧸ Ideal.span {ϖ ^ m}) →ₗ[R] (R ⧸ Ideal.span {ϖ ^ N}) :=
    Submodule.liftQ (Ideal.span {ϖ ^ m})
      ((Ideal.Quotient.mkₐ R (Ideal.span {ϖ ^ N})).toLinearMap.comp
        ((LinearMap.id : R →ₗ[R] R).smulRight (ϖ ^ (N - m))))
      (by
        intro r hr
        rw [LinearMap.mem_ker]
        change Ideal.Quotient.mk (Ideal.span {ϖ ^ N}) (r * ϖ ^ (N - m)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        rw [Ideal.mem_span_singleton] at hr
        obtain ⟨c, rfl⟩ := hr
        refine ⟨c, ?_⟩
        calc ϖ ^ m * c * ϖ ^ (N - m) = (ϖ ^ m * ϖ ^ (N - m)) * c := by ring
          _ = ϖ ^ N * c := by rw [← pow_add, Nat.add_sub_of_le hmN])
  let gSub : Submodule.span R {q} →ₗ[R] (R ⧸ Ideal.span {ϖ ^ N}) :=
    gCyc.comp ((Submodule.quotEquivOfEq (LinearMap.ker evalQ) (Ideal.span {ϖ ^ m})
      hker_evalQ).toLinearMap.comp (evalQ.quotKerEquivOfSurjective hevalQ_surj).symm.toLinearMap)
  have hgSub_q : gSub ⟨q, Submodule.mem_span_singleton_self q⟩ =
      Ideal.Quotient.mk (Ideal.span {ϖ ^ N}) (ϖ ^ (N - m)) := by
    have hsymm : (evalQ.quotKerEquivOfSurjective hevalQ_surj).symm
        ⟨q, Submodule.mem_span_singleton_self q⟩ = Submodule.Quotient.mk (1 : R) := by
      apply (evalQ.quotKerEquivOfSurjective hevalQ_surj).injective
      rw [LinearEquiv.apply_symm_apply]
      apply Subtype.ext
      change q = (1 : R) • q
      rw [one_smul]
    change gCyc (Submodule.quotEquivOfEq _ _ hker_evalQ
      ((evalQ.quotKerEquivOfSurjective hevalQ_surj).symm ⟨q, _⟩)) = _
    rw [hsymm]
    change Ideal.Quotient.mk (Ideal.span {ϖ ^ N}) (1 * ϖ ^ (N - m)) = _
    rw [one_mul]
  obtain ⟨g, hg⟩ := dvr_torsion_hom_extension hϖ htorQ (Submodule.span R {q}).subtype
    (Submodule.subtype_injective _) gSub
  refine ⟨g.comp A.mkQ, fun a ha ↦ ?_, b, hbB, ?_⟩
  · change g (Submodule.Quotient.mk a) = 0
    rw [(Submodule.Quotient.mk_eq_zero A).mpr ha, map_zero]
  · change g q ≠ 0
    have hgq : g q = gSub ⟨q, Submodule.mem_span_singleton_self q⟩ :=
      DFunLike.congr_fun hg ⟨q, Submodule.mem_span_singleton_self q⟩
    rw [hgq, hgSub_q]
    intro h0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
    have hval := IsDiscreteValuationRing.addVal_le_iff_dvd.mpr h0
    rw [hϖ.addVal_pow N, hϖ.addVal_pow (N - m), Nat.cast_le] at hval
    omega

/-- **Unconditional DVR Matlis-Dual Lower Bound**: for EVERY `ϖ ^ N`-torsion module `M` over a
DVR `R` (without assuming finite length or finite generation), every strict chain of submodules
dualizes via Baer extension to a strict chain of annihilator submodules in
`M →ₗ[R] (R ⧸ Ideal.span {ϖ ^ N})`, giving `Module.length R M ≤ Module.length R (M →ₗ[R] S_N)`
in `ℕ∞`. -/
theorem dvr_length_le_length_hom_torsion {R M : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [AddCommGroup M] [Module R M] {ϖ : R} (hϖ : Irreducible ϖ)
    {N : ℕ} (htor : ∀ m : M, (ϖ ^ N) • m = 0) :
    Module.length R M ≤ Module.length R (M →ₗ[R] (R ⧸ Ideal.span {ϖ ^ N})) := by
  rw [← WithBot.coe_le_coe, Module.coe_length, Module.coe_length, Order.krullDim, iSup_le_iff]
  intro s
  let S_N := R ⧸ Ideal.span {ϖ ^ N}
  let ann : Submodule R M → Submodule R (M →ₗ[R] S_N) := fun U ↦
    { carrier := {f | ∀ x ∈ U, f x = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hf hg x hx ↦ by simp [hf x hx, hg x hx]
      smul_mem' := fun c _ hf x hx ↦ by simp [hf x hx] }
  let t : LTSeries (Submodule R (M →ₗ[R] S_N)) :=
    { length := s.length
      toFun := fun k ↦ ann (s (Fin.rev k))
      step := fun i ↦ by
        have hlt_rev : Fin.rev i.succ < Fin.rev i.castSucc :=
          Fin.rev_lt_rev.mpr i.castSucc_lt_succ
        have hAB : s (Fin.rev i.succ) < s (Fin.rev i.castSucc) := s.strictMono hlt_rev
        have hle : ann (s (Fin.rev i.castSucc)) ≤ ann (s (Fin.rev i.succ)) := fun f hf x hx ↦
          hf x (hAB.le hx)
        refine lt_of_le_of_ne hle ?_
        intro hEq
        obtain ⟨f, hfA, b, hbB, hfb⟩ :=
          exists_functional_vanishing_on_sub_ne_zero hϖ htor hAB
        have hf_in : f ∈ ann (s (Fin.rev i.succ)) := hfA
        rw [← hEq] at hf_in
        exact hfb (hf_in b hbB) }
  exact Order.LTSeries.length_le_krullDim t

/-- **Unconditional DVR Matlis-Dual Length Identity in `ℕ∞`**: for every `ϖ ^ N`-torsion module `M`
over a DVR `R` (finite or infinite length),
`Module.length R (M →ₗ[R] (R ⧸ Ideal.span {ϖ ^ N})) = Module.length R M`. -/
theorem dvr_length_hom_torsion_eq_length_unconditional {R M : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [AddCommGroup M] [Module R M] {ϖ : R} (hϖ : Irreducible ϖ)
    {N : ℕ} (htor : ∀ m : M, (ϖ ^ N) • m = 0) :
    Module.length R (M →ₗ[R] (R ⧸ Ideal.span {ϖ ^ N})) = Module.length R M := by
  by_cases hfin : Module.length R M < ⊤
  · exact dvr_length_hom_torsion_eq_length hϖ hfin htor
  · have htop : Module.length R M = ⊤ := eq_top_iff.mpr (not_lt.mp hfin)
    have hge : ⊤ ≤ Module.length R (M →ₗ[R] (R ⧸ Ideal.span {ϖ ^ N})) :=
      htop ▸ dvr_length_le_length_hom_torsion hϖ htor
    rw [htop]
    exact eq_top_iff.mpr hge

/-- **Divisible Dual Length Lower Bound over `ℤ_[ℓ]`**: for every nonzero ideal `I ≠ ⊥` of `ℤ_[ℓ]`
and every `I`-torsion `ℤ_[ℓ]`-module `M`, the `ℤ_[ℓ]`-length of `M` is bounded above by the
`ℤ_[ℓ]`-length of its divisible dual `M →ₗ[ℤ_[ℓ]] PadicQuotientZ ℓ` in `ℕ∞`. -/
theorem padicInt_length_le_length_hom_padicQuotientZ (ℓ : ℕ) [Fact ℓ.Prime] {I : Ideal ℤ_[ℓ]}
    (hI : I ≠ ⊥) {M : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M]
    (hI_tor : ∀ a ∈ I, ∀ m : M, a • m = 0) :
    Module.length ℤ_[ℓ] M ≤ Module.length ℤ_[ℓ] (M →ₗ[ℤ_[ℓ]] PadicQuotientZ ℓ) := by
  obtain ⟨N, hIN⟩ :=
    IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI PadicInt.irreducible_p
  have htor : ∀ m : M, ((ℓ : ℤ_[ℓ]) ^ N) • m = 0 := fun m ↦
    hI_tor _ (hIN ▸ Ideal.mem_span_singleton_self _) m
  have heq := dvr_length_hom_torsion_eq_length_unconditional PadicInt.irreducible_p htor
  let post : (M →ₗ[ℤ_[ℓ]] (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ N})) →ₗ[ℤ_[ℓ]]
      (M →ₗ[ℤ_[ℓ]] PadicQuotientZ ℓ) :=
    LinearMap.llcomp ℤ_[ℓ] M (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ N}) (PadicQuotientZ ℓ)
      (padicQuotPowToDiv ℓ N)
  have hpost_inj : Function.Injective post := fun f₁ f₂ hEq ↦ LinearMap.ext fun m ↦
    padicQuotPowToDiv_injective ℓ N (DFunLike.congr_fun hEq m)
  rw [← heq]
  exact Module.length_le_of_injective post hpost_inj

/-- **Guarded `ENat.toNat` Descent**: if `a ≤ b` in `ℕ∞` and `b ≠ ⊤`, then `a ≠ ⊤` AND
`a.toNat ≤ b.toNat` (preventing the silent `ENat.toNat ⊤ = 0` failure mode). -/
theorem enat_ne_top_and_toNat_le_of_le_of_ne_top {a b : ℕ∞} (hab : a ≤ b) (hb : b ≠ ⊤) :
    a ≠ ⊤ ∧ a.toNat ≤ b.toNat := by
  have ha : a ≠ ⊤ := fun htop ↦ hb (top_unique (htop ▸ hab))
  exact ⟨ha, ENat.toNat_le_toNat hab hb⟩

end UnconditionalMatlisDuality

/-! ### Section 2: GMA Extension Cocycles and Local Unramified / Crystalline Verification -/

section GmaDivisibleCocycles

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type*} [Field E] [NumberField E]
  {S : Set (HeightOneSpectrum (𝓞 E))} {hSℓ : primesAboveSet E ℓ ⊆ S} {e : ℕ}
  {r : ℕ} {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module ℤ_[ℓ] (M i j)]

/-- Universal off-diagonal GMA `1`-cochain in `OffDiagQuot E_gma I i j` normalized by `χ_j⁻¹`. -/
@[expose]
def pelUnivOffDiagCochain (E_gma : GenMatrixAlgebra ℤ_[ℓ] r M) (I : Ideal ℤ_[ℓ])
    (ρ : GmaRepHom E_gma (unramifiedOutsideGaloisGroup E S)) (i j : Fin r)
    (χ_j : unramifiedOutsideGaloisGroup E S →* (ℤ_[ℓ] ⧸ I)ˣ)
    (g : unramifiedOutsideGaloisGroup E S) : OffDiagQuot E_gma I i j :=
  (((χ_j g)⁻¹ : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I) • mkOffDiagQuot E_gma I i j ((ρ.rho g).entry i j)

/-- Universal off-diagonal `1`-cocycle identity inside `OffDiagQuot E_gma I i j` whenever the
ratio of diagonal characters modulo `I` matches the cyclotomic character `χ_cyc ^ (-e)`. -/
theorem pelUnivOffDiagCochain_mul (E_gma : GenMatrixAlgebra ℤ_[ℓ] r M) (I : Ideal ℤ_[ℓ])
    (ρ : GmaRepHom E_gma (unramifiedOutsideGaloisGroup E S)) {i j : Fin r} (hij : i ≠ j)
    (χ_j : unramifiedOutsideGaloisGroup E S →* (ℤ_[ℓ] ⧸ I)ˣ)
    (hDiag_j : ∀ g : unramifiedOutsideGaloisGroup E S,
      ((χ_j g : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I) =
        Ideal.Quotient.mk I (E_gma.diagEquiv j ((ρ.rho g).entry j j)))
    (hRatio : ∀ g : unramifiedOutsideGaloisGroup E S,
      Ideal.Quotient.mk I (E_gma.diagEquiv i ((ρ.rho g).entry i i)) =
        Ideal.Quotient.mk I
          (((unramifiedOutsideCyclotomicChar ℓ E S hSℓ g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) *
          ((χ_j g : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I))
    (g h : unramifiedOutsideGaloisGroup E S) :
    pelUnivOffDiagCochain E_gma I ρ i j χ_j (g * h) =
      (((unramifiedOutsideCyclotomicChar ℓ E S hSℓ g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) •
        pelUnivOffDiagCochain E_gma I ρ i j χ_j h +
      pelUnivOffDiagCochain E_gma I ρ i j χ_j g := by
  unfold pelUnivOffDiagCochain
  rw [mkOffDiagQuot_rep_mul E_gma I ρ hij g h, hRatio g, ← hDiag_j h, smul_add]
  have hinv_mul : (((χ_j (g * h))⁻¹ : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I) =
      (((χ_j g)⁻¹ : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I) * (((χ_j h)⁻¹ : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I) := by
    rw [map_mul, mul_inv, Units.val_mul]
  rw [hinv_mul, smul_smul, smul_smul]
  congr 1
  · change (_ : ℤ_[ℓ] ⧸ I) • mkOffDiagQuot E_gma I i j ((ρ.rho h).entry i j) =
      (algebraMap ℤ_[ℓ] (ℤ_[ℓ] ⧸ I)
        (((unramifiedOutsideCyclotomicChar ℓ E S hSℓ g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]))) •
        ((((χ_j h)⁻¹ : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I) •
          mkOffDiagQuot E_gma I i j ((ρ.rho h).entry i j))
    rw [smul_smul]
    congr 1
    have hcancel : (((χ_j g)⁻¹ : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I) *
        ((χ_j g : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I) = 1 := Units.inv_mul (χ_j g)
    calc (((χ_j g)⁻¹ : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I) * (((χ_j h)⁻¹ : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I) *
          (Ideal.Quotient.mk I
            (((unramifiedOutsideCyclotomicChar ℓ E S hSℓ g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) *
            ((χ_j g : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I))
        = ((((χ_j g)⁻¹ : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I) * ((χ_j g : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I)) *
            Ideal.Quotient.mk I
              (((unramifiedOutsideCyclotomicChar ℓ E S hSℓ g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) *
            (((χ_j h)⁻¹ : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I) := by ring
      _ = Ideal.Quotient.mk I
            (((unramifiedOutsideCyclotomicChar ℓ E S hSℓ g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) *
            (((χ_j h)⁻¹ : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I) := by rw [hcancel, one_mul]
  · congr 1
    rw [mul_assoc, Units.inv_mul, mul_one]

/-- Divisible Tate-twist `1`-cochain attached to any `ℤ_[ℓ]`-linear functional
`φ : OffDiagQuot E_gma I i j →ₗ[ℤ_[ℓ]] PadicQuotientZ ℓ`. -/
@[expose]
def pelExtCocycleFun (E_gma : GenMatrixAlgebra ℤ_[ℓ] r M) (I : Ideal ℤ_[ℓ])
    (hSℓ : primesAboveSet E ℓ ⊆ S) (e : ℕ)
    (ρ : GmaRepHom E_gma (unramifiedOutsideGaloisGroup E S)) (i j : Fin r)
    (χ_j : unramifiedOutsideGaloisGroup E S →* (ℤ_[ℓ] ⧸ I)ˣ)
    (φ : OffDiagQuot E_gma I i j →ₗ[ℤ_[ℓ]] PadicQuotientZ ℓ)
    (g : unramifiedOutsideGaloisGroup E S) :
    DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E S hSℓ) (-(e : ℤ)) :=
  ⟨φ (pelUnivOffDiagCochain E_gma I ρ i j χ_j g)⟩

/-- Continuity and inhomogeneous `1`-cocycle membership of `pelExtCocycleFun` in
`ContCohomology.Z1 (unramifiedOutsideGaloisGroup E S) (DivisiblePadicTateTwist χ_cyc (-e))`. -/
theorem pelExtCocycleFun_mem_Z1 (E_gma : GenMatrixAlgebra ℤ_[ℓ] r M) (I : Ideal ℤ_[ℓ])
    (hSℓ : primesAboveSet E ℓ ⊆ S) (e : ℕ)
    (ρ : GmaRepHom E_gma (unramifiedOutsideGaloisGroup E S)) {i j : Fin r} (hij : i ≠ j)
    (χ_j : unramifiedOutsideGaloisGroup E S →* (ℤ_[ℓ] ⧸ I)ˣ)
    (hDiag_j : ∀ g : unramifiedOutsideGaloisGroup E S,
      ((χ_j g : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I) =
        Ideal.Quotient.mk I (E_gma.diagEquiv j ((ρ.rho g).entry j j)))
    (hRatio : ∀ g : unramifiedOutsideGaloisGroup E S,
      Ideal.Quotient.mk I (E_gma.diagEquiv i ((ρ.rho g).entry i i)) =
        Ideal.Quotient.mk I
          (((unramifiedOutsideCyclotomicChar ℓ E S hSℓ g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) *
          ((χ_j g : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I))
    (hLocConst : IsLocallyConstant (pelUnivOffDiagCochain E_gma I ρ i j χ_j))
    (φ : OffDiagQuot E_gma I i j →ₗ[ℤ_[ℓ]] PadicQuotientZ ℓ) :
    pelExtCocycleFun E_gma I hSℓ e ρ i j χ_j φ ∈
      ContCohomology.Z1 (unramifiedOutsideGaloisGroup E S)
        (DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E S hSℓ) (-(e : ℤ))) := by
  rw [ContCohomology.mem_Z1_iff]
  refine ⟨?_, fun g h ↦ ?_⟩
  · exact (hLocConst.comp fun q ↦
      (⟨φ q⟩ : DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E S hSℓ)
        (-(e : ℤ)))).continuous
  · apply DivisiblePadicTateTwist.ext
    change φ (pelUnivOffDiagCochain E_gma I ρ i j χ_j (g * h)) =
      (((unramifiedOutsideCyclotomicChar ℓ E S hSℓ g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) •
        φ (pelUnivOffDiagCochain E_gma I ρ i j χ_j h) +
      φ (pelUnivOffDiagCochain E_gma I ρ i j χ_j g)
    rw [pelUnivOffDiagCochain_mul (hSℓ := hSℓ) (e := e) E_gma I ρ hij χ_j hDiag_j hRatio g h,
      map_add, LinearMap.map_smul]

/-- Bundled continuous `1`-cocycle in `ContCohomology.Z1 G_{E, S} (ℚ_ℓ / ℤ_ℓ(-e))`. -/
@[expose]
def pelExtCocycleZ1 (E_gma : GenMatrixAlgebra ℤ_[ℓ] r M) (I : Ideal ℤ_[ℓ])
    (hSℓ : primesAboveSet E ℓ ⊆ S) (e : ℕ)
    (ρ : GmaRepHom E_gma (unramifiedOutsideGaloisGroup E S)) {i j : Fin r} (hij : i ≠ j)
    (χ_j : unramifiedOutsideGaloisGroup E S →* (ℤ_[ℓ] ⧸ I)ˣ)
    (hDiag_j : ∀ g : unramifiedOutsideGaloisGroup E S,
      ((χ_j g : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I) =
        Ideal.Quotient.mk I (E_gma.diagEquiv j ((ρ.rho g).entry j j)))
    (hRatio : ∀ g : unramifiedOutsideGaloisGroup E S,
      Ideal.Quotient.mk I (E_gma.diagEquiv i ((ρ.rho g).entry i i)) =
        Ideal.Quotient.mk I
          (((unramifiedOutsideCyclotomicChar ℓ E S hSℓ g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) *
          ((χ_j g : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I))
    (hLocConst : IsLocallyConstant (pelUnivOffDiagCochain E_gma I ρ i j χ_j))
    (φ : OffDiagQuot E_gma I i j →ₗ[ℤ_[ℓ]] PadicQuotientZ ℓ) :
    ContCohomology.Z1 (unramifiedOutsideGaloisGroup E S)
      (DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E S hSℓ) (-(e : ℤ))) :=
  ⟨pelExtCocycleFun E_gma I hSℓ e ρ i j χ_j φ,
    pelExtCocycleFun_mem_Z1 E_gma I hSℓ e ρ hij χ_j hDiag_j hRatio hLocConst φ⟩

/-- Cohomology class in `H¹(G_{E, S}, ℚ_ℓ / ℤ_ℓ(-e))` represented by `pelExtCocycleZ1`. -/
@[expose]
def pelExtClassH1 (E_gma : GenMatrixAlgebra ℤ_[ℓ] r M) (I : Ideal ℤ_[ℓ])
    (hSℓ : primesAboveSet E ℓ ⊆ S) (e : ℕ)
    (ρ : GmaRepHom E_gma (unramifiedOutsideGaloisGroup E S)) {i j : Fin r} (hij : i ≠ j)
    (χ_j : unramifiedOutsideGaloisGroup E S →* (ℤ_[ℓ] ⧸ I)ˣ)
    (hDiag_j : ∀ g : unramifiedOutsideGaloisGroup E S,
      ((χ_j g : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I) =
        Ideal.Quotient.mk I (E_gma.diagEquiv j ((ρ.rho g).entry j j)))
    (hRatio : ∀ g : unramifiedOutsideGaloisGroup E S,
      Ideal.Quotient.mk I (E_gma.diagEquiv i ((ρ.rho g).entry i i)) =
        Ideal.Quotient.mk I
          (((unramifiedOutsideCyclotomicChar ℓ E S hSℓ g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) *
          ((χ_j g : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I))
    (hLocConst : IsLocallyConstant (pelUnivOffDiagCochain E_gma I ρ i j χ_j))
    (φ : OffDiagQuot E_gma I i j →ₗ[ℤ_[ℓ]] PadicQuotientZ ℓ) :
    ContCohomology.H1 (unramifiedOutsideGaloisGroup E S)
      (DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E S hSℓ) (-(e : ℤ))) :=
  QuotientAddGroup.mk (pelExtCocycleZ1 E_gma I hSℓ e ρ hij χ_j hDiag_j hRatio hLocConst φ)

/-- **Local Crystalline / Split Condition at Places `v ∈ S`**: if the universal off-diagonal GMA
cocycle splits locally on every decomposition group `G_{E_v}` (`v ∈ S`), i.e.,
`pelUnivOffDiagCochain (ι_v h) = (χ_cyc(ι_v h)^(-e) - 1) • b_v` for some `b_v`, then for every
`φ : OffDiagQuot E_gma I i j →ₗ[ℤ_[ℓ]] PadicQuotientZ ℓ`, the class `pelExtClassH1 ... φ` lies
in the locally trivial Shafarevich–Tate group `unramifiedOutsideTateShafarevich`. -/
theorem pelExtClass_mem_unramifiedOutsideTateShafarevich
    (E_gma : GenMatrixAlgebra ℤ_[ℓ] r M) (I : Ideal ℤ_[ℓ])
    (hSℓ : primesAboveSet E ℓ ⊆ S) (e : ℕ)
    (ρ : GmaRepHom E_gma (unramifiedOutsideGaloisGroup E S)) {i j : Fin r} (hij : i ≠ j)
    (χ_j : unramifiedOutsideGaloisGroup E S →* (ℤ_[ℓ] ⧸ I)ˣ)
    (hDiag_j : ∀ g : unramifiedOutsideGaloisGroup E S,
      ((χ_j g : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I) =
        Ideal.Quotient.mk I (E_gma.diagEquiv j ((ρ.rho g).entry j j)))
    (hRatio : ∀ g : unramifiedOutsideGaloisGroup E S,
      Ideal.Quotient.mk I (E_gma.diagEquiv i ((ρ.rho g).entry i i)) =
        Ideal.Quotient.mk I
          (((unramifiedOutsideCyclotomicChar ℓ E S hSℓ g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) *
          ((χ_j g : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I))
    (hLocConst : IsLocallyConstant (pelUnivOffDiagCochain E_gma I ρ i j χ_j))
    (hLocalSplit : ∀ v : S, ∃ b : OffDiagQuot E_gma I i j,
      ∀ h : Field.absoluteGaloisGroup (v.1.adicCompletion E),
        pelUnivOffDiagCochain E_gma I ρ i j χ_j
          (unramifiedOutsideMk E S
            (Field.absoluteGaloisGroup.map (algebraMap E (v.1.adicCompletion E)) h)) =
        (((continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion E) h ^ (-(e : ℤ)) :
          ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) • b)
    (φ : OffDiagQuot E_gma I i j →ₗ[ℤ_[ℓ]] PadicQuotientZ ℓ) :
    pelExtClassH1 E_gma I hSℓ e ρ hij χ_j hDiag_j hRatio hLocConst φ ∈
      unramifiedOutsideTateShafarevich ℓ E S hSℓ (-(e : ℤ)) := by
  rw [mem_unramifiedOutsideTateShafarevich_iff]
  intro v
  obtain ⟨b, hb⟩ := hLocalSplit v
  unfold pelExtClassH1
  rw [ContCohomology.explicitMap1_mk, ContCohomology.H1pi_eq_zero_iff, ContCohomology.mem_B1_iff]
  refine ⟨⟨φ b⟩, fun h ↦ DivisiblePadicTateTwist.ext ?_⟩
  rw [ContCohomology.cocyclesMap1_apply]
  change (((continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion E) h ^ (-(e : ℤ)) :
      ℤ_[ℓ]ˣ) : ℤ_[ℓ])) • φ b - φ b =
    φ (pelUnivOffDiagCochain E_gma I ρ i j χ_j
      (unramifiedOutsideMk E S
        (Field.absoluteGaloisGroup.map (algebraMap E (v.1.adicCompletion E)) h)))
  rw [hb h, sub_smul, one_smul, map_sub, LinearMap.map_smul]

/-- **Local Splitting from Off-Diagonal Vanishing at `v ∈ S`**: if `(ρ (ι_v h))_{ij}` lies in
`E_gma.offDiagPathSubmodule I i j` for all `h : G_{E_v}` (for instance, when the local crystalline
or tame representation splits diagonally on `G_{E_v}`), then the local splitting condition
`hLocalSplit` holds with `b = 0`. -/
theorem pelLocalSplit_of_offDiag_mem (E_gma : GenMatrixAlgebra ℤ_[ℓ] r M) (I : Ideal ℤ_[ℓ])
    (ρ : GmaRepHom E_gma (unramifiedOutsideGaloisGroup E S)) (i j : Fin r)
    (χ_j : unramifiedOutsideGaloisGroup E S →* (ℤ_[ℓ] ⧸ I)ˣ) (v : S)
    (hvan : ∀ h : Field.absoluteGaloisGroup (v.1.adicCompletion E),
      (ρ.rho (unramifiedOutsideMk E S
        (Field.absoluteGaloisGroup.map (algebraMap E (v.1.adicCompletion E)) h))).entry i j ∈
          E_gma.offDiagPathSubmodule I i j) :
    ∃ b : OffDiagQuot E_gma I i j,
      ∀ h : Field.absoluteGaloisGroup (v.1.adicCompletion E),
        pelUnivOffDiagCochain E_gma I ρ i j χ_j
          (unramifiedOutsideMk E S
            (Field.absoluteGaloisGroup.map (algebraMap E (v.1.adicCompletion E)) h)) =
        (((continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion E) h ^ (-(e : ℤ)) :
          ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) • b := by
  refine ⟨0, fun h ↦ ?_⟩
  rw [smul_zero, pelUnivOffDiagCochain,
    (mkOffDiagQuot_eq_zero_iff E_gma I i j _).mpr (hvan h), smul_zero]

omit [NumberField E] in
/-- **Local Unramifiedness Outside `S`** (anchoring directly on
`ExtensionCocycle.extClassHom_mem_unramifiedLocalH1`): for any subgroup `Iv ≤ G_E` whose image
under `unramifiedOutsideMk E S` is trivial (in particular, every inertia subgroup at a finite
place `v ∉ S`), the induced algebraic extension class in `TwistedH1` lies in
`unramifiedLocalH1`. -/
theorem pelExtClass_unramified_outside_S (E_gma : GenMatrixAlgebra ℤ_[ℓ] r M) (I : Ideal ℤ_[ℓ])
    (ρ : GmaRepHom E_gma (unramifiedOutsideGaloisGroup E S)) {i j : Fin r} (hij : i ≠ j)
    (χ_i χ_j : unramifiedOutsideGaloisGroup E S →* (ℤ_[ℓ] ⧸ I)ˣ)
    (hχ_i : ∀ g, ((χ_i g : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I) =
      Ideal.Quotient.mk I (E_gma.diagEquiv i ((ρ.rho g).entry i i)))
    (hχ_j : ∀ g, ((χ_j g : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I) =
      Ideal.Quotient.mk I (E_gma.diagEquiv j ((ρ.rho g).entry j j)))
    {N : Type*} [AddCommGroup N] [Module (ℤ_[ℓ] ⧸ I) N]
    (Iv : Subgroup (Field.absoluteGaloisGroup E))
    (hIv : ∀ g ∈ Iv, unramifiedOutsideMk E S g = 1)
    (φ : OffDiagQuot E_gma I i j →ₗ[ℤ_[ℓ] ⧸ I] N) :
    let ρE : GmaRepHom E_gma (Field.absoluteGaloisGroup E) :=
      { rho := fun g ↦ ρ.rho (unramifiedOutsideMk E S g)
        rho_one := by rw [map_one, ρ.rho_one]
        rho_mul := fun g h ↦ by rw [map_mul, ρ.rho_mul] }
    extClassHom E_gma I N ρE i j hij
      (χ_i.comp (unramifiedOutsideMk E S).toMonoidHom)
      (χ_j.comp (unramifiedOutsideMk E S).toMonoidHom)
      (fun g ↦ hχ_i (unramifiedOutsideMk E S g))
      (fun g ↦ hχ_j (unramifiedOutsideMk E S g)) φ ∈
      unramifiedLocalH1 (ℤ_[ℓ] ⧸ I) (Field.absoluteGaloisGroup E) N
        (ratioChar (χ_i.comp (unramifiedOutsideMk E S).toMonoidHom)
          (χ_j.comp (unramifiedOutsideMk E S).toMonoidHom)) Iv := by
  dsimp only
  refine extClassHom_mem_unramifiedLocalH1 E_gma I N _ hij _ _ _ _ Iv ?_ φ
  intro g
  change (ρ.rho (unramifiedOutsideMk E S g.1)).entry i j ∈ E_gma.offDiagPathSubmodule I i j
  rw [hIv g.1 g.2, ρ.rho_one]
  change (if h : i = j then h ▸ E_gma.diagUnit i else 0) ∈ E_gma.offDiagPathSubmodule I i j
  simp [hij]

/-- **Conjugate-Self-Dual `+1`-Eigenspace Membership (`plusTateShafarevich`)**: if the universal
off-diagonal GMA cocycle is invariant modulo a universal coboundary under CM complex conjugation
`cmConjGalContHom E`, then for every `φ : OffDiagQuot E_gma I i j →ₗ[ℤ_[ℓ]] PadicQuotientZ ℓ`,
the locally trivial class `pelExtClassH1 ... φ` lies in `plusTateShafarevich ℓ E S hSℓ e`. -/
theorem pelExtClass_mem_plusTateShafarevich [IsCMField E]
    (E_gma : GenMatrixAlgebra ℤ_[ℓ] r M) (I : Ideal ℤ_[ℓ])
    (hSℓ : primesAboveSet E ℓ ⊆ S) (e : ℕ)
    (ρ : GmaRepHom E_gma (unramifiedOutsideGaloisGroup E S)) {i j : Fin r} (hij : i ≠ j)
    (χ_j : unramifiedOutsideGaloisGroup E S →* (ℤ_[ℓ] ⧸ I)ˣ)
    (hDiag_j : ∀ g : unramifiedOutsideGaloisGroup E S,
      ((χ_j g : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I) =
        Ideal.Quotient.mk I (E_gma.diagEquiv j ((ρ.rho g).entry j j)))
    (hRatio : ∀ g : unramifiedOutsideGaloisGroup E S,
      Ideal.Quotient.mk I (E_gma.diagEquiv i ((ρ.rho g).entry i i)) =
        Ideal.Quotient.mk I
          (((unramifiedOutsideCyclotomicChar ℓ E S hSℓ g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) *
          ((χ_j g : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I))
    (hLocConst : IsLocallyConstant (pelUnivOffDiagCochain E_gma I ρ i j χ_j))
    (hLocalSplit : ∀ v : S, ∃ b : OffDiagQuot E_gma I i j,
      ∀ h : Field.absoluteGaloisGroup (v.1.adicCompletion E),
        pelUnivOffDiagCochain E_gma I ρ i j χ_j
          (unramifiedOutsideMk E S
            (Field.absoluteGaloisGroup.map (algebraMap E (v.1.adicCompletion E)) h)) =
        (((continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion E) h ^ (-(e : ℤ)) :
          ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) • b)
    (hCmPlus : ∃ b_cm : OffDiagQuot E_gma I i j,
      ∀ g : Field.absoluteGaloisGroup E,
        pelUnivOffDiagCochain E_gma I ρ i j χ_j (unramifiedOutsideMk E S (cmConjGalContHom E g)) -
          pelUnivOffDiagCochain E_gma I ρ i j χ_j (unramifiedOutsideMk E S g) =
        (((localCyclotomicCharacter ℓ E g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) • b_cm)
    (φ : OffDiagQuot E_gma I i j →ₗ[ℤ_[ℓ]] PadicQuotientZ ℓ) :
    (⟨pelExtClassH1 E_gma I hSℓ e ρ hij χ_j hDiag_j hRatio hLocConst φ,
      pelExtClass_mem_unramifiedOutsideTateShafarevich E_gma I hSℓ e ρ hij χ_j hDiag_j hRatio
        hLocConst hLocalSplit φ⟩ : tateShafarevichPadicMod ℓ E S hSℓ (-(e : ℤ))) ∈
      plusTateShafarevich ℓ E S hSℓ e := by
  let x : tateShafarevichPadicMod ℓ E S hSℓ (-(e : ℤ)) :=
    ⟨pelExtClassH1 E_gma I hSℓ e ρ hij χ_j hDiag_j hRatio hLocConst φ,
      pelExtClass_mem_unramifiedOutsideTateShafarevich E_gma I hSℓ e ρ hij χ_j hDiag_j hRatio
        hLocConst hLocalSplit φ⟩
  change x ∈ plusTateShafarevich ℓ E S hSℓ e
  rw [mem_plusTateShafarevich_mk_iff (x := x)
    (pelExtCocycleZ1 E_gma I hSℓ e ρ hij χ_j hDiag_j hRatio hLocConst φ) rfl]
  obtain ⟨b_cm, hb_cm⟩ := hCmPlus
  refine ⟨φ b_cm, fun g ↦ ?_⟩
  change (((localCyclotomicCharacter ℓ E g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) • φ b_cm - φ b_cm =
    φ (pelUnivOffDiagCochain E_gma I ρ i j χ_j (unramifiedOutsideMk E S (cmConjGalContHom E g))) -
      φ (pelUnivOffDiagCochain E_gma I ρ i j χ_j (unramifiedOutsideMk E S g))
  rw [← map_sub, hb_cm g, sub_smul, one_smul, map_sub, LinearMap.map_smul]

end GmaDivisibleCocycles

/-! ### Section 3: Genuine Ribet / Bellaïche–Chenevier Injection into `plusTateShafarevich` -/

section PlusShaInjectionAndBounds

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {S : Set (HeightOneSpectrum (𝓞 E))} {hSℓ : primesAboveSet E ℓ ⊆ S} {e : ℕ}
  {r : ℕ} {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module ℤ_[ℓ] (M i j)]

/-- **Ribet / Bellaïche–Chenevier Divisible Dual Selmer Map**: the canonical `ℤ_[ℓ]`-linear map
from the divisible dual `(OffDiagQuot E_gma I i j →ₗ[ℤ_[ℓ]] PadicQuotientZ ℓ)` into the
conjugate-self-dual plus Shafarevich–Tate module `plusTateShafarevich ℓ E S hSℓ e`. -/
@[expose]
def pelGmaDualToPlusSha (E_gma : GenMatrixAlgebra ℤ_[ℓ] r M) (I : Ideal ℤ_[ℓ])
    (hSℓ : primesAboveSet E ℓ ⊆ S) (e : ℕ)
    (ρ : GmaRepHom E_gma (unramifiedOutsideGaloisGroup E S)) {i j : Fin r} (hij : i ≠ j)
    (χ_j : unramifiedOutsideGaloisGroup E S →* (ℤ_[ℓ] ⧸ I)ˣ)
    (hDiag_j : ∀ g : unramifiedOutsideGaloisGroup E S,
      ((χ_j g : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I) =
        Ideal.Quotient.mk I (E_gma.diagEquiv j ((ρ.rho g).entry j j)))
    (hRatio : ∀ g : unramifiedOutsideGaloisGroup E S,
      Ideal.Quotient.mk I (E_gma.diagEquiv i ((ρ.rho g).entry i i)) =
        Ideal.Quotient.mk I
          (((unramifiedOutsideCyclotomicChar ℓ E S hSℓ g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) *
          ((χ_j g : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I))
    (hLocConst : IsLocallyConstant (pelUnivOffDiagCochain E_gma I ρ i j χ_j))
    (hLocalSplit : ∀ v : S, ∃ b : OffDiagQuot E_gma I i j,
      ∀ h : Field.absoluteGaloisGroup (v.1.adicCompletion E),
        pelUnivOffDiagCochain E_gma I ρ i j χ_j
          (unramifiedOutsideMk E S
            (Field.absoluteGaloisGroup.map (algebraMap E (v.1.adicCompletion E)) h)) =
        (((continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion E) h ^ (-(e : ℤ)) :
          ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) • b)
    (hCmPlus : ∃ b_cm : OffDiagQuot E_gma I i j,
      ∀ g : Field.absoluteGaloisGroup E,
        pelUnivOffDiagCochain E_gma I ρ i j χ_j (unramifiedOutsideMk E S (cmConjGalContHom E g)) -
          pelUnivOffDiagCochain E_gma I ρ i j χ_j (unramifiedOutsideMk E S g) =
        (((localCyclotomicCharacter ℓ E g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) • b_cm) :
    (OffDiagQuot E_gma I i j →ₗ[ℤ_[ℓ]] PadicQuotientZ ℓ) →ₗ[ℤ_[ℓ]]
      plusTateShafarevich ℓ E S hSℓ e where
  toFun φ :=
    ⟨⟨pelExtClassH1 E_gma I hSℓ e ρ hij χ_j hDiag_j hRatio hLocConst φ,
      pelExtClass_mem_unramifiedOutsideTateShafarevich E_gma I hSℓ e ρ hij χ_j hDiag_j hRatio
        hLocConst hLocalSplit φ⟩,
      pelExtClass_mem_plusTateShafarevich E_gma I hSℓ e ρ hij χ_j hDiag_j hRatio hLocConst
        hLocalSplit hCmPlus φ⟩
  map_add' φ₁ φ₂ := by
    apply Subtype.ext
    apply Subtype.ext
    change QuotientAddGroup.mk
        (pelExtCocycleZ1 E_gma I hSℓ e ρ hij χ_j hDiag_j hRatio hLocConst (φ₁ + φ₂)) =
      QuotientAddGroup.mk
        (pelExtCocycleZ1 E_gma I hSℓ e ρ hij χ_j hDiag_j hRatio hLocConst φ₁) +
      QuotientAddGroup.mk
        (pelExtCocycleZ1 E_gma I hSℓ e ρ hij χ_j hDiag_j hRatio hLocConst φ₂)
    rw [← QuotientAddGroup.mk_add]
    refine congrArg QuotientAddGroup.mk
      (Subtype.ext (funext fun _ ↦ DivisiblePadicTateTwist.ext rfl))
  map_smul' z φ := by
    apply Subtype.ext
    apply Subtype.ext
    change QuotientAddGroup.mk
        (pelExtCocycleZ1 E_gma I hSℓ e ρ hij χ_j hDiag_j hRatio hLocConst (z • φ)) =
      ContCohomology.explicitMap1 _ _ _ _ (ContinuousMonoidHom.id _) _
        continuous_of_discreteTopology _
        (QuotientAddGroup.mk
          (pelExtCocycleZ1 E_gma I hSℓ e ρ hij χ_j hDiag_j hRatio hLocConst φ))
    rw [ContCohomology.explicitMap1_mk]
    refine congrArg QuotientAddGroup.mk
      (Subtype.ext (funext fun g ↦ DivisiblePadicTateTwist.ext ?_))
    rw [ContCohomology.cocyclesMap1_apply]
    rfl

private lemma isUnit_of_isUnit_quotient_localRing {R : Type*} [CommRing R] [IsLocalRing R]
    {I : Ideal R} (hI_ne_top : I ≠ ⊤) {x : R} (hx : IsUnit (Ideal.Quotient.mk I x)) :
    IsUnit x := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (R ⧸ I)ˣ).1
  have hmem : x * y - 1 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, ← hu, hy, Units.mul_inv,
      sub_self]
  have hle : I ≤ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal hI_ne_top
  have hxy_unit : IsUnit (x * y) := by
    rw [show x * y = 1 + (x * y - 1) by ring]
    refine IsLocalRing.notMem_maximalIdeal.mp fun h1 ↦ ?_
    have h1mem : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
      have hsub := (IsLocalRing.maximalIdeal R).sub_mem h1 (hle hmem)
      rwa [add_sub_cancel_right] at hsub
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      (Ideal.eq_top_of_isUnit_mem _ h1mem isUnit_one)
  exact isUnit_of_mul_isUnit_left hxy_unit

/-- **Injectivity of `pelGmaDualToPlusSha` into `plusTateShafarevich`** (Ribet 1976;
Bellaïche–Chenevier 2009, Theorem 1.5.5 & Chapter 9): proved directly from an adapted separating
element `g₀ ∈ G_{E, S}` satisfying `(h_diag, h_sep)` and off-diagonal `ℤ_[ℓ]`-generation `h_gen`,
without assuming injectivity. -/
theorem pelGmaDualToPlusSha_injective (E_gma : GenMatrixAlgebra ℤ_[ℓ] r M) (I : Ideal ℤ_[ℓ])
    (hSℓ : primesAboveSet E ℓ ⊆ S) (e : ℕ)
    (ρ : GmaRepHom E_gma (unramifiedOutsideGaloisGroup E S)) {i j : Fin r} (hij : i ≠ j)
    (χ_j : unramifiedOutsideGaloisGroup E S →* (ℤ_[ℓ] ⧸ I)ˣ)
    (hDiag_j : ∀ g : unramifiedOutsideGaloisGroup E S,
      ((χ_j g : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I) =
        Ideal.Quotient.mk I (E_gma.diagEquiv j ((ρ.rho g).entry j j)))
    (hRatio : ∀ g : unramifiedOutsideGaloisGroup E S,
      Ideal.Quotient.mk I (E_gma.diagEquiv i ((ρ.rho g).entry i i)) =
        Ideal.Quotient.mk I
          (((unramifiedOutsideCyclotomicChar ℓ E S hSℓ g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) *
          ((χ_j g : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I))
    (hLocConst : IsLocallyConstant (pelUnivOffDiagCochain E_gma I ρ i j χ_j))
    (hLocalSplit : ∀ v : S, ∃ b : OffDiagQuot E_gma I i j,
      ∀ h : Field.absoluteGaloisGroup (v.1.adicCompletion E),
        pelUnivOffDiagCochain E_gma I ρ i j χ_j
          (unramifiedOutsideMk E S
            (Field.absoluteGaloisGroup.map (algebraMap E (v.1.adicCompletion E)) h)) =
        (((continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion E) h ^ (-(e : ℤ)) :
          ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) • b)
    (hCmPlus : ∃ b_cm : OffDiagQuot E_gma I i j,
      ∀ g : Field.absoluteGaloisGroup E,
        pelUnivOffDiagCochain E_gma I ρ i j χ_j (unramifiedOutsideMk E S (cmConjGalContHom E g)) -
          pelUnivOffDiagCochain E_gma I ρ i j χ_j (unramifiedOutsideMk E S g) =
        (((localCyclotomicCharacter ℓ E g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) • b_cm)
    {g₀ : unramifiedOutsideGaloisGroup E S}
    (h_diag : (ρ.rho g₀).entry i j ∈ E_gma.offDiagPathSubmodule I i j)
    (h_sep : IsUnit (Ideal.Quotient.mk I
      ((((unramifiedOutsideCyclotomicChar ℓ E S hSℓ g₀ ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) - 1)))
    (h_gen : Submodule.span ℤ_[ℓ]
      (Set.range fun g : unramifiedOutsideGaloisGroup E S ↦
        mkOffDiagQuot E_gma I i j ((ρ.rho g).entry i j)) = ⊤) :
    Function.Injective (pelGmaDualToPlusSha E_gma I hSℓ e ρ hij χ_j hDiag_j hRatio hLocConst
      hLocalSplit hCmPlus) := by
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  by_cases hI_top : I = ⊤
  · refine LinearMap.ext fun q ↦ ?_
    have hq0 : q = 0 := by
      have h1 : (1 : ℤ_[ℓ]) ∈ I := hI_top ▸ Submodule.mem_top
      have hmk1 : Ideal.Quotient.mk I (1 : ℤ_[ℓ]) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr h1
      calc q = (1 : ℤ_[ℓ] ⧸ I) • q := (one_smul _ q).symm
        _ = (Ideal.Quotient.mk I (1 : ℤ_[ℓ])) • q := rfl
        _ = 0 := by rw [hmk1, zero_smul]
    rw [hq0, map_zero]
    rfl
  · have hφ_class : pelExtClassH1 E_gma I hSℓ e ρ hij χ_j hDiag_j hRatio hLocConst φ = 0 :=
      congrArg (fun x ↦ x.1.1) hφ
    unfold pelExtClassH1 at hφ_class
    rw [ContCohomology.H1pi_eq_zero_iff, ContCohomology.mem_B1_iff] at hφ_class
    obtain ⟨m, hm⟩ := hφ_class
    have hm_val : ∀ g : unramifiedOutsideGaloisGroup E S,
        ((((unramifiedOutsideCyclotomicChar ℓ E S hSℓ g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) - 1) •
          m.val = φ (pelUnivOffDiagCochain E_gma I ρ i j χ_j g) := fun g ↦ by
      have hg := congrArg DivisiblePadicTateTwist.val (hm g)
      change (((unramifiedOutsideCyclotomicChar ℓ E S hSℓ g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) •
        m.val - m.val = φ (pelUnivOffDiagCochain E_gma I ρ i j χ_j g) at hg
      rwa [sub_smul, one_smul]
    have hg0_zero : φ (pelUnivOffDiagCochain E_gma I ρ i j χ_j g₀) = 0 := by
      rw [pelUnivOffDiagCochain, (mkOffDiagQuot_eq_zero_iff E_gma I i j _).mpr h_diag,
        smul_zero, map_zero]
    have hsep_unit : IsUnit ((((unramifiedOutsideCyclotomicChar ℓ E S hSℓ g₀ ^ (-(e : ℤ)) :
        ℤ_[ℓ]ˣ) : ℤ_[ℓ])) - 1) :=
      isUnit_of_isUnit_quotient_localRing hI_top h_sep
    obtain ⟨u, hu⟩ := hsep_unit
    have hm0 : m.val = 0 := by
      have h0 := hm_val g₀
      rw [hg0_zero, ← hu] at h0
      calc m.val = (1 : ℤ_[ℓ]) • m.val := (one_smul _ _).symm
        _ = (((u⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * (u : ℤ_[ℓ])) • m.val := by rw [Units.inv_mul]
        _ = ((u⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • ((u : ℤ_[ℓ]) • m.val) := mul_smul _ _ _
        _ = 0 := by rw [h0, smul_zero]
    have hvan : ∀ g : unramifiedOutsideGaloisGroup E S,
        φ (mkOffDiagQuot E_gma I i j ((ρ.rho g).entry i j)) = 0 := by
      intro g
      have hcoc0 : φ (pelUnivOffDiagCochain E_gma I ρ i j χ_j g) = 0 := by
        rw [← hm_val g, hm0, smul_zero]
      obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective ((χ_j g : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I)
      have hsm : c • pelUnivOffDiagCochain E_gma I ρ i j χ_j g =
          mkOffDiagQuot E_gma I i j ((ρ.rho g).entry i j) := by
        change (Ideal.Quotient.mk I c) •
          ((((χ_j g)⁻¹ : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I) •
            mkOffDiagQuot E_gma I i j ((ρ.rho g).entry i j)) = _
        rw [hc, smul_smul, Units.mul_inv, one_smul]
      rw [← hsm, LinearMap.map_smul, hcoc0, smul_zero]
    have htop_le : (⊤ : Submodule ℤ_[ℓ] (OffDiagQuot E_gma I i j)) ≤ LinearMap.ker φ := by
      rw [← h_gen, Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      exact hvan g
    ext q
    exact htop_le Submodule.mem_top

/-- **Finite-Exponent Matlis Dual Selmer Map**: canonical `ℤ_[ℓ]`-linear homomorphism
`(OffDiagQuot E_gma I i j →ₗ[ℤ_[ℓ]] (ℤ_[ℓ] ⧸ (ℓ ^ N))) →ₗ[ℤ_[ℓ]] plusTateShafarevich ℓ E S hSℓ e`
obtained by composing `pelGmaDualToPlusSha` with `padicQuotPowToDiv ℓ N`. -/
@[expose]
def pelGmaMatlisDualToPlusSha (E_gma : GenMatrixAlgebra ℤ_[ℓ] r M) (I : Ideal ℤ_[ℓ])
    (hSℓ : primesAboveSet E ℓ ⊆ S) (e N : ℕ)
    (ρ : GmaRepHom E_gma (unramifiedOutsideGaloisGroup E S)) {i j : Fin r} (hij : i ≠ j)
    (χ_j : unramifiedOutsideGaloisGroup E S →* (ℤ_[ℓ] ⧸ I)ˣ)
    (hDiag_j : ∀ g : unramifiedOutsideGaloisGroup E S,
      ((χ_j g : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I) =
        Ideal.Quotient.mk I (E_gma.diagEquiv j ((ρ.rho g).entry j j)))
    (hRatio : ∀ g : unramifiedOutsideGaloisGroup E S,
      Ideal.Quotient.mk I (E_gma.diagEquiv i ((ρ.rho g).entry i i)) =
        Ideal.Quotient.mk I
          (((unramifiedOutsideCyclotomicChar ℓ E S hSℓ g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) *
          ((χ_j g : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I))
    (hLocConst : IsLocallyConstant (pelUnivOffDiagCochain E_gma I ρ i j χ_j))
    (hLocalSplit : ∀ v : S, ∃ b : OffDiagQuot E_gma I i j,
      ∀ h : Field.absoluteGaloisGroup (v.1.adicCompletion E),
        pelUnivOffDiagCochain E_gma I ρ i j χ_j
          (unramifiedOutsideMk E S
            (Field.absoluteGaloisGroup.map (algebraMap E (v.1.adicCompletion E)) h)) =
        (((continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion E) h ^ (-(e : ℤ)) :
          ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) • b)
    (hCmPlus : ∃ b_cm : OffDiagQuot E_gma I i j,
      ∀ g : Field.absoluteGaloisGroup E,
        pelUnivOffDiagCochain E_gma I ρ i j χ_j (unramifiedOutsideMk E S (cmConjGalContHom E g)) -
          pelUnivOffDiagCochain E_gma I ρ i j χ_j (unramifiedOutsideMk E S g) =
        (((localCyclotomicCharacter ℓ E g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) • b_cm) :
    (OffDiagQuot E_gma I i j →ₗ[ℤ_[ℓ]] (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ N})) →ₗ[ℤ_[ℓ]]
      plusTateShafarevich ℓ E S hSℓ e :=
  (pelGmaDualToPlusSha E_gma I hSℓ e ρ hij χ_j hDiag_j hRatio hLocConst hLocalSplit hCmPlus).comp
    (LinearMap.llcomp ℤ_[ℓ] (OffDiagQuot E_gma I i j)
      (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ N}) (PadicQuotientZ ℓ) (padicQuotPowToDiv ℓ N))

/-- Injectivity of the finite-exponent Matlis dual Selmer map `pelGmaMatlisDualToPlusSha`. -/
theorem pelGmaMatlisDualToPlusSha_injective (E_gma : GenMatrixAlgebra ℤ_[ℓ] r M) (I : Ideal ℤ_[ℓ])
    (hSℓ : primesAboveSet E ℓ ⊆ S) (e N : ℕ)
    (ρ : GmaRepHom E_gma (unramifiedOutsideGaloisGroup E S)) {i j : Fin r} (hij : i ≠ j)
    (χ_j : unramifiedOutsideGaloisGroup E S →* (ℤ_[ℓ] ⧸ I)ˣ)
    (hDiag_j : ∀ g : unramifiedOutsideGaloisGroup E S,
      ((χ_j g : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I) =
        Ideal.Quotient.mk I (E_gma.diagEquiv j ((ρ.rho g).entry j j)))
    (hRatio : ∀ g : unramifiedOutsideGaloisGroup E S,
      Ideal.Quotient.mk I (E_gma.diagEquiv i ((ρ.rho g).entry i i)) =
        Ideal.Quotient.mk I
          (((unramifiedOutsideCyclotomicChar ℓ E S hSℓ g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) *
          ((χ_j g : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I))
    (hLocConst : IsLocallyConstant (pelUnivOffDiagCochain E_gma I ρ i j χ_j))
    (hLocalSplit : ∀ v : S, ∃ b : OffDiagQuot E_gma I i j,
      ∀ h : Field.absoluteGaloisGroup (v.1.adicCompletion E),
        pelUnivOffDiagCochain E_gma I ρ i j χ_j
          (unramifiedOutsideMk E S
            (Field.absoluteGaloisGroup.map (algebraMap E (v.1.adicCompletion E)) h)) =
        (((continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion E) h ^ (-(e : ℤ)) :
          ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) • b)
    (hCmPlus : ∃ b_cm : OffDiagQuot E_gma I i j,
      ∀ g : Field.absoluteGaloisGroup E,
        pelUnivOffDiagCochain E_gma I ρ i j χ_j (unramifiedOutsideMk E S (cmConjGalContHom E g)) -
          pelUnivOffDiagCochain E_gma I ρ i j χ_j (unramifiedOutsideMk E S g) =
        (((localCyclotomicCharacter ℓ E g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) • b_cm)
    {g₀ : unramifiedOutsideGaloisGroup E S}
    (h_diag : (ρ.rho g₀).entry i j ∈ E_gma.offDiagPathSubmodule I i j)
    (h_sep : IsUnit (Ideal.Quotient.mk I
      ((((unramifiedOutsideCyclotomicChar ℓ E S hSℓ g₀ ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) - 1)))
    (h_gen : Submodule.span ℤ_[ℓ]
      (Set.range fun g : unramifiedOutsideGaloisGroup E S ↦
        mkOffDiagQuot E_gma I i j ((ρ.rho g).entry i j)) = ⊤) :
    Function.Injective (pelGmaMatlisDualToPlusSha E_gma I hSℓ e N ρ hij χ_j hDiag_j hRatio
      hLocConst hLocalSplit hCmPlus) := by
  refine (pelGmaDualToPlusSha_injective E_gma I hSℓ e ρ hij χ_j hDiag_j hRatio hLocConst
    hLocalSplit hCmPlus h_diag h_sep h_gen).comp fun f₁ f₂ hEq ↦ LinearMap.ext fun q ↦
      padicQuotPowToDiv_injective ℓ N (DFunLike.congr_fun hEq q)

/-- **Unconditional `ℕ∞` Off-Diagonal GMA Length Bound by `plusTateShafarevich`**:
for any nonzero ideal `I ≠ ⊥` of `ℤ_[ℓ]`, the Jordan--Hölder `ℤ_[ℓ]`-length of the off-diagonal
quotient `OffDiagQuot E_gma I i j` is bounded above in `ℕ∞` by
`Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e)` — requiring NO finite-length assumption
on either module. -/
theorem pelOffDiagQuot_length_le_plusSha (E_gma : GenMatrixAlgebra ℤ_[ℓ] r M) {I : Ideal ℤ_[ℓ]}
    (hI : I ≠ ⊥) (hSℓ : primesAboveSet E ℓ ⊆ S) (e : ℕ)
    (ρ : GmaRepHom E_gma (unramifiedOutsideGaloisGroup E S)) {i j : Fin r} (hij : i ≠ j)
    (χ_j : unramifiedOutsideGaloisGroup E S →* (ℤ_[ℓ] ⧸ I)ˣ)
    (hDiag_j : ∀ g : unramifiedOutsideGaloisGroup E S,
      ((χ_j g : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I) =
        Ideal.Quotient.mk I (E_gma.diagEquiv j ((ρ.rho g).entry j j)))
    (hRatio : ∀ g : unramifiedOutsideGaloisGroup E S,
      Ideal.Quotient.mk I (E_gma.diagEquiv i ((ρ.rho g).entry i i)) =
        Ideal.Quotient.mk I
          (((unramifiedOutsideCyclotomicChar ℓ E S hSℓ g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) *
          ((χ_j g : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I))
    (hLocConst : IsLocallyConstant (pelUnivOffDiagCochain E_gma I ρ i j χ_j))
    (hLocalSplit : ∀ v : S, ∃ b : OffDiagQuot E_gma I i j,
      ∀ h : Field.absoluteGaloisGroup (v.1.adicCompletion E),
        pelUnivOffDiagCochain E_gma I ρ i j χ_j
          (unramifiedOutsideMk E S
            (Field.absoluteGaloisGroup.map (algebraMap E (v.1.adicCompletion E)) h)) =
        (((continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion E) h ^ (-(e : ℤ)) :
          ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) • b)
    (hCmPlus : ∃ b_cm : OffDiagQuot E_gma I i j,
      ∀ g : Field.absoluteGaloisGroup E,
        pelUnivOffDiagCochain E_gma I ρ i j χ_j (unramifiedOutsideMk E S (cmConjGalContHom E g)) -
          pelUnivOffDiagCochain E_gma I ρ i j χ_j (unramifiedOutsideMk E S g) =
        (((localCyclotomicCharacter ℓ E g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) • b_cm)
    {g₀ : unramifiedOutsideGaloisGroup E S}
    (h_diag : (ρ.rho g₀).entry i j ∈ E_gma.offDiagPathSubmodule I i j)
    (h_sep : IsUnit (Ideal.Quotient.mk I
      ((((unramifiedOutsideCyclotomicChar ℓ E S hSℓ g₀ ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) - 1)))
    (h_gen : Submodule.span ℤ_[ℓ]
      (Set.range fun g : unramifiedOutsideGaloisGroup E S ↦
        mkOffDiagQuot E_gma I i j ((ρ.rho g).entry i j)) = ⊤) :
    Module.length ℤ_[ℓ] (OffDiagQuot E_gma I i j) ≤
      Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e) := by
  have hI_tor : ∀ a ∈ I, ∀ q : OffDiagQuot E_gma I i j, a • q = 0 := fun a ha q ↦ by
    change (Ideal.Quotient.mk I a) • q = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_smul]
  exact (padicInt_length_le_length_hom_padicQuotientZ ℓ hI hI_tor).trans
    (Module.length_le_of_injective _
      (pelGmaDualToPlusSha_injective E_gma I hSℓ e ρ hij χ_j hDiag_j hRatio hLocConst
        hLocalSplit hCmPlus h_diag h_sep h_gen))

/-- **Explicitly Guarded `ℕ`-Valued Selmer Length Bound**: under the explicit finiteness guard
`Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e) ≠ ⊤`, BOTH `OffDiagQuot E_gma I i j` and
`plusTateShafarevich` have finite length (`≠ ⊤`), and their `ENat.toNat` lengths satisfy the
honest `ℕ` inequality. -/
theorem pelOffDiagQuot_length_ne_top_and_toNat_le_plusSha
    (E_gma : GenMatrixAlgebra ℤ_[ℓ] r M) {I : Ideal ℤ_[ℓ]} (hI : I ≠ ⊥)
    (hSℓ : primesAboveSet E ℓ ⊆ S) (e : ℕ)
    (ρ : GmaRepHom E_gma (unramifiedOutsideGaloisGroup E S)) {i j : Fin r} (hij : i ≠ j)
    (χ_j : unramifiedOutsideGaloisGroup E S →* (ℤ_[ℓ] ⧸ I)ˣ)
    (hDiag_j : ∀ g : unramifiedOutsideGaloisGroup E S,
      ((χ_j g : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I) =
        Ideal.Quotient.mk I (E_gma.diagEquiv j ((ρ.rho g).entry j j)))
    (hRatio : ∀ g : unramifiedOutsideGaloisGroup E S,
      Ideal.Quotient.mk I (E_gma.diagEquiv i ((ρ.rho g).entry i i)) =
        Ideal.Quotient.mk I
          (((unramifiedOutsideCyclotomicChar ℓ E S hSℓ g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) *
          ((χ_j g : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I))
    (hLocConst : IsLocallyConstant (pelUnivOffDiagCochain E_gma I ρ i j χ_j))
    (hLocalSplit : ∀ v : S, ∃ b : OffDiagQuot E_gma I i j,
      ∀ h : Field.absoluteGaloisGroup (v.1.adicCompletion E),
        pelUnivOffDiagCochain E_gma I ρ i j χ_j
          (unramifiedOutsideMk E S
            (Field.absoluteGaloisGroup.map (algebraMap E (v.1.adicCompletion E)) h)) =
        (((continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion E) h ^ (-(e : ℤ)) :
          ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) • b)
    (hCmPlus : ∃ b_cm : OffDiagQuot E_gma I i j,
      ∀ g : Field.absoluteGaloisGroup E,
        pelUnivOffDiagCochain E_gma I ρ i j χ_j (unramifiedOutsideMk E S (cmConjGalContHom E g)) -
          pelUnivOffDiagCochain E_gma I ρ i j χ_j (unramifiedOutsideMk E S g) =
        (((localCyclotomicCharacter ℓ E g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) • b_cm)
    {g₀ : unramifiedOutsideGaloisGroup E S}
    (h_diag : (ρ.rho g₀).entry i j ∈ E_gma.offDiagPathSubmodule I i j)
    (h_sep : IsUnit (Ideal.Quotient.mk I
      ((((unramifiedOutsideCyclotomicChar ℓ E S hSℓ g₀ ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) - 1)))
    (h_gen : Submodule.span ℤ_[ℓ]
      (Set.range fun g : unramifiedOutsideGaloisGroup E S ↦
        mkOffDiagQuot E_gma I i j ((ρ.rho g).entry i j)) = ⊤)
    (hShaFin : Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e) ≠ ⊤) :
    Module.length ℤ_[ℓ] (OffDiagQuot E_gma I i j) ≠ ⊤ ∧
      ENat.toNat (Module.length ℤ_[ℓ] (OffDiagQuot E_gma I i j)) ≤
        ENat.toNat (Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e)) :=
  enat_ne_top_and_toNat_le_of_le_of_ne_top
    (pelOffDiagQuot_length_le_plusSha E_gma hI hSℓ e ρ hij χ_j hDiag_j hRatio hLocConst
      hLocalSplit hCmPlus h_diag h_sep h_gen)
    hShaFin

/-- **Guarded Arithmetic Cardinality & Logarithmic Bound under `[Finite Sha]`**: whenever the
ambient $S$-ramified Shafarevich–Tate group `unramifiedOutsideTateShafarevich ℓ E S hSℓ (-e)` is
finite, both `OffDiagQuot` and `plusTateShafarevich` have finite `ℤ_[ℓ]`-length (`≠ ⊤`),
`ℓ ^ len(OffDiagQuot) ≤ |Sha|`, and `log ℓ * len(OffDiagQuot) ≤ log |Sha|`. -/
theorem pelOffDiagQuot_pow_le_card_and_log_bound_of_finite
    (E_gma : GenMatrixAlgebra ℤ_[ℓ] r M) {I : Ideal ℤ_[ℓ]} (hI : I ≠ ⊥)
    (hSℓ : primesAboveSet E ℓ ⊆ S) (e : ℕ)
    [Finite (unramifiedOutsideTateShafarevich ℓ E S hSℓ (-(e : ℤ)))]
    (ρ : GmaRepHom E_gma (unramifiedOutsideGaloisGroup E S)) {i j : Fin r} (hij : i ≠ j)
    (χ_j : unramifiedOutsideGaloisGroup E S →* (ℤ_[ℓ] ⧸ I)ˣ)
    (hDiag_j : ∀ g : unramifiedOutsideGaloisGroup E S,
      ((χ_j g : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I) =
        Ideal.Quotient.mk I (E_gma.diagEquiv j ((ρ.rho g).entry j j)))
    (hRatio : ∀ g : unramifiedOutsideGaloisGroup E S,
      Ideal.Quotient.mk I (E_gma.diagEquiv i ((ρ.rho g).entry i i)) =
        Ideal.Quotient.mk I
          (((unramifiedOutsideCyclotomicChar ℓ E S hSℓ g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) *
          ((χ_j g : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I))
    (hLocConst : IsLocallyConstant (pelUnivOffDiagCochain E_gma I ρ i j χ_j))
    (hLocalSplit : ∀ v : S, ∃ b : OffDiagQuot E_gma I i j,
      ∀ h : Field.absoluteGaloisGroup (v.1.adicCompletion E),
        pelUnivOffDiagCochain E_gma I ρ i j χ_j
          (unramifiedOutsideMk E S
            (Field.absoluteGaloisGroup.map (algebraMap E (v.1.adicCompletion E)) h)) =
        (((continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion E) h ^ (-(e : ℤ)) :
          ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) • b)
    (hCmPlus : ∃ b_cm : OffDiagQuot E_gma I i j,
      ∀ g : Field.absoluteGaloisGroup E,
        pelUnivOffDiagCochain E_gma I ρ i j χ_j (unramifiedOutsideMk E S (cmConjGalContHom E g)) -
          pelUnivOffDiagCochain E_gma I ρ i j χ_j (unramifiedOutsideMk E S g) =
        (((localCyclotomicCharacter ℓ E g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) • b_cm)
    {g₀ : unramifiedOutsideGaloisGroup E S}
    (h_diag : (ρ.rho g₀).entry i j ∈ E_gma.offDiagPathSubmodule I i j)
    (h_sep : IsUnit (Ideal.Quotient.mk I
      ((((unramifiedOutsideCyclotomicChar ℓ E S hSℓ g₀ ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) - 1)))
    (h_gen : Submodule.span ℤ_[ℓ]
      (Set.range fun g : unramifiedOutsideGaloisGroup E S ↦
        mkOffDiagQuot E_gma I i j ((ρ.rho g).entry i j)) = ⊤) :
    Module.length ℤ_[ℓ] (OffDiagQuot E_gma I i j) ≠ ⊤ ∧
      Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e) ≠ ⊤ ∧
      ℓ ^ ENat.toNat (Module.length ℤ_[ℓ] (OffDiagQuot E_gma I i j)) ≤
        Nat.card (unramifiedOutsideTateShafarevich ℓ E S hSℓ (-(e : ℤ))) ∧
      Real.log (ℓ : ℝ) *
          (ENat.toNat (Module.length ℤ_[ℓ] (OffDiagQuot E_gma I i j)) : ℝ) ≤
        Real.log (Nat.card (unramifiedOutsideTateShafarevich ℓ E S hSℓ (-(e : ℤ))) : ℝ) := by
  have hShaFin : Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e) ≠ ⊤ :=
    length_plusTateShafarevich_ne_top ℓ E hSℓ e
  obtain ⟨hOffFin, htoNat_le⟩ := pelOffDiagQuot_length_ne_top_and_toNat_le_plusSha
    E_gma hI hSℓ e ρ hij χ_j hDiag_j hRatio hLocConst hLocalSplit hCmPlus h_diag h_sep h_gen
    hShaFin
  have hℓ_pos : 1 ≤ ℓ := (Fact.out : ℓ.Prime).one_le
  have _ : Finite (tateShafarevichPadicMod ℓ E S hSℓ (-(e : ℤ))) :=
    Finite.of_equiv _ (tateShafarevichPadicModAddEquiv ℓ E S hSℓ (-(e : ℤ))).symm.toEquiv
  have _ : Finite (plusTateShafarevich ℓ E S hSℓ e) := Subtype.finite
  have hpow_le : ℓ ^ ENat.toNat (Module.length ℤ_[ℓ] (OffDiagQuot E_gma I i j)) ≤
      Nat.card (unramifiedOutsideTateShafarevich ℓ E S hSℓ (-(e : ℤ))) := by
    calc ℓ ^ ENat.toNat (Module.length ℤ_[ℓ] (OffDiagQuot E_gma I i j))
        ≤ ℓ ^ ENat.toNat (Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e)) :=
          Nat.pow_le_pow_right hℓ_pos htoNat_le
      _ ≤ Nat.card (plusTateShafarevich ℓ E S hSℓ e) := padicInt_pow_length_le_natCard ℓ _
      _ ≤ Nat.card (tateShafarevichPadicMod ℓ E S hSℓ (-(e : ℤ))) :=
          Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = Nat.card (unramifiedOutsideTateShafarevich ℓ E S hSℓ (-(e : ℤ))) :=
          Nat.card_congr (tateShafarevichPadicModAddEquiv ℓ E S hSℓ (-(e : ℤ))).toEquiv
  have hlog_le : Real.log (ℓ : ℝ) *
        (ENat.toNat (Module.length ℤ_[ℓ] (OffDiagQuot E_gma I i j)) : ℝ) ≤
      Real.log (Nat.card (unramifiedOutsideTateShafarevich ℓ E S hSℓ (-(e : ℤ))) : ℝ) := by
    have hlog_nonneg : 0 ≤ Real.log (ℓ : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Fact.out : ℓ.Prime).one_le)
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr htoNat_le) hlog_nonneg).trans
      (log_mul_length_plusTateShafarevich_le_log_card ℓ E hSℓ e)
  exact ⟨hOffFin, hShaFin, hpow_le, hlog_le⟩

end PlusShaInjectionAndBounds

/-! ### Section 4: Direct Bridges to `PelCuspidalHecke.pelAdaptedGma` and `RibetLattice` -/

section AdaptedGmaAndRibetBridges

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {S : Set (HeightOneSpectrum (𝓞 E))} {hSℓ : primesAboveSet E ℓ ⊆ S} {e : ℕ}

/-- **End-to-End Adapted PEL GMA Selmer Injection**: for any arbitrary-rank `AdaptedGlRep`
`A : AdaptedGlRep ℤ_[ℓ] K (unramifiedOutsideGaloisGroup E S) r` (from `PelCuspidalHecke`),
the three Bellaïche–Chenevier injectivity hypotheses `(h_diag, h_sep, h_gen)` are discharged
automatically from `A`, giving injectivity into `plusTateShafarevich ℓ E S hSℓ e` and the
unconditional `ℕ∞` length bound `Module.length ℤ_[ℓ] (OffDiagQuot (pelAdaptedGma A hinj) I i j) ≤
Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e)`. -/
theorem pelAdaptedGma_dualToPlusSha_injective_and_length_le
    {K : Type*} [CommRing K] [Algebra ℤ_[ℓ] K] {r : ℕ}
    (A : AdaptedGlRep ℤ_[ℓ] K (unramifiedOutsideGaloisGroup E S) r)
    (hinj : Function.Injective (algebraMap ℤ_[ℓ] K)) {I : Ideal ℤ_[ℓ]} (hI : I ≠ ⊥)
    (hSℓ : primesAboveSet E ℓ ⊆ S) (e : ℕ) {i j : Fin r} (hij : i ≠ j)
    (χ_j : unramifiedOutsideGaloisGroup E S →* (ℤ_[ℓ] ⧸ I)ˣ)
    (hDiag_j : ∀ g : unramifiedOutsideGaloisGroup E S,
      ((χ_j g : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I) =
        Ideal.Quotient.mk I
          ((pelAdaptedGma A hinj).diagEquiv j (((pelAdaptedGmaRep A hinj).rho g).entry j j)))
    (hRatio : ∀ g : unramifiedOutsideGaloisGroup E S,
      Ideal.Quotient.mk I
        ((pelAdaptedGma A hinj).diagEquiv i (((pelAdaptedGmaRep A hinj).rho g).entry i i)) =
        Ideal.Quotient.mk I
          (((unramifiedOutsideCyclotomicChar ℓ E S hSℓ g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) *
          ((χ_j g : (ℤ_[ℓ] ⧸ I)ˣ) : ℤ_[ℓ] ⧸ I))
    (hLocConst : IsLocallyConstant
      (pelUnivOffDiagCochain (pelAdaptedGma A hinj) I (pelAdaptedGmaRep A hinj) i j χ_j))
    (hLocalSplit : ∀ v : S, ∃ b : OffDiagQuot (pelAdaptedGma A hinj) I i j,
      ∀ h : Field.absoluteGaloisGroup (v.1.adicCompletion E),
        pelUnivOffDiagCochain (pelAdaptedGma A hinj) I (pelAdaptedGmaRep A hinj) i j χ_j
          (unramifiedOutsideMk E S
            (Field.absoluteGaloisGroup.map (algebraMap E (v.1.adicCompletion E)) h)) =
        (((continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion E) h ^ (-(e : ℤ)) :
          ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) • b)
    (hCmPlus : ∃ b_cm : OffDiagQuot (pelAdaptedGma A hinj) I i j,
      ∀ g : Field.absoluteGaloisGroup E,
        pelUnivOffDiagCochain (pelAdaptedGma A hinj) I (pelAdaptedGmaRep A hinj) i j χ_j
            (unramifiedOutsideMk E S (cmConjGalContHom E g)) -
          pelUnivOffDiagCochain (pelAdaptedGma A hinj) I (pelAdaptedGmaRep A hinj) i j χ_j
            (unramifiedOutsideMk E S g) =
        (((localCyclotomicCharacter ℓ E g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) • b_cm) :
    Function.Injective
      (pelGmaDualToPlusSha (pelAdaptedGma A hinj) I hSℓ e (pelAdaptedGmaRep A hinj) hij χ_j
        hDiag_j hRatio hLocConst hLocalSplit hCmPlus) ∧
    Module.length ℤ_[ℓ] (OffDiagQuot (pelAdaptedGma A hinj) I i j) ≤
      Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e) := by
  have h_diag : ((pelAdaptedGmaRep A hinj).rho A.g0).entry i j ∈
      (pelAdaptedGma A hinj).offDiagPathSubmodule I i j := by
    rw [pelAdaptedGmaRep_g0_offDiag_eq_zero A hinj hij]
    exact Submodule.zero_mem _
  have h_gen := pelAdaptedGma_offDiag_span_top A hinj I i j
  have h_sep : IsUnit (Ideal.Quotient.mk I
      ((((unramifiedOutsideCyclotomicChar ℓ E S hSℓ A.g0 ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) :
        ℤ_[ℓ])) - 1)) := by
    have hEq_g0 := hRatio A.g0
    rw [pelAdaptedGmaRep_g0_diag A hinj i, hDiag_j A.g0,
      pelAdaptedGmaRep_g0_diag A hinj j] at hEq_g0
    have hfac : (Ideal.Quotient.mk I
        ((((unramifiedOutsideCyclotomicChar ℓ E S hSℓ A.g0 ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) - 1)) *
        Ideal.Quotient.mk I (A.diagUnit j : ℤ_[ℓ]) =
        Ideal.Quotient.mk I (A.sepUnit hij : ℤ_[ℓ]) := by
      rw [map_sub, map_one, sub_mul, one_mul, ← hEq_g0, ← map_sub, ← A.sepUnit_coe hij]
    have hprod_unit : IsUnit ((Ideal.Quotient.mk I
        ((((unramifiedOutsideCyclotomicChar ℓ E S hSℓ A.g0 ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) - 1)) *
        Ideal.Quotient.mk I (A.diagUnit j : ℤ_[ℓ])) := by
      rw [hfac]
      exact (A.sepUnit hij).isUnit.map (Ideal.Quotient.mk I)
    exact isUnit_of_mul_isUnit_left hprod_unit
  exact ⟨pelGmaDualToPlusSha_injective (pelAdaptedGma A hinj) I hSℓ e (pelAdaptedGmaRep A hinj)
      hij χ_j hDiag_j hRatio hLocConst hLocalSplit hCmPlus h_diag h_sep h_gen,
    pelOffDiagQuot_length_le_plusSha (pelAdaptedGma A hinj) hI hSℓ e (pelAdaptedGmaRep A hinj)
      hij χ_j hDiag_j hRatio hLocConst hLocalSplit hCmPlus h_diag h_sep h_gen⟩

private lemma pelUnramifiedLocalH1_eq {S Gv N : Type*} [CommRing S] [Group Gv] [AddCommGroup N]
    [Module S N] (χv : Gv →* Sˣ) (Iv : Subgroup Gv) :
    unramifiedLocalH1 S Gv N χv Iv = LinearMap.ker (resTwistedH1 (N := N) χv Iv.subtype) :=
  rfl

private lemma pelResTwistedH1_mk {S G H N : Type*} [CommRing S] [Group G] [Group H]
    [AddCommGroup N] [Module S N] (χ : G →* Sˣ) (ι : H →* G) (c : TwistedCocycle S G N χ) :
    resTwistedH1 (N := N) χ ι (mkTwistedH1 (N := N) χ c) =
      mkTwistedH1 (N := N) (χ.comp ι) (resTwistedCocycle (N := N) χ ι c) :=
  rfl

private lemma pelRibetCohomologyClass_eq {R K G : Type*} [CommRing R] [CommRing K] [Algebra R K]
    [Group G] (A : AdaptedGl2Hom R K G) (hinj : Function.Injective (algebraMap R K)) (m : Ideal R)
    (hred : (ribetGma A hinj).pairIdeal 0 1 ≤ m) :
    ribetCohomologyClass A hinj m hred =
      mkTwistedH1 (N := (ribetUpperModule A) ⧸ (m • (⊤ : Submodule R (ribetUpperModule A))))
        (ratioChar (ribetResChar0 A hinj m hred) (ribetResChar1 A hinj m hred))
        (ribetCocycle A hinj m hred) :=
  rfl

/-- **Ribet 1976 Non-Split Residual Extension Bridge**: for any `K`-irreducible `2`-dimensional
adapted representation `A : AdaptedGl2Hom R K G` over a DVR `R` that is reducible modulo
`m = maximalIdeal R`, Ribet's lattice construction produces a provably nonzero residual extension
class in `H¹(G, (R ⧸ m)(χ̄₁ χ̄₂⁻¹))` which is automatically unramified on every subgroup `Iv ≤ G`
on which `ρ_{01}` vanishes. -/
theorem pelRibet_nonsplit_class_and_unramified {R K G : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [Group G]
    (A : AdaptedGl2Hom R K G) (hinj : Function.Injective (algebraMap R K))
    (hirr : IsIrreducibleGl2 A.rho)
    (hred : (ribetGma A hinj).pairIdeal 0 1 ≤ IsLocalRing.maximalIdeal R)
    (Iv : Subgroup G) (hIv : ∀ g ∈ Iv, (A.rho g : Matrix (Fin 2) (Fin 2) K) 0 1 = 0) :
    ribetDvrCohomologyClass A hinj
        (exists_offDiag_ne_zero_of_isIrreducibleGl2 hirr).1
        (exists_offDiag_ne_zero_of_isIrreducibleGl2 hirr).2 hred ≠ 0 ∧
      ribetCohomologyClass A hinj (IsLocalRing.maximalIdeal R) hred ∈
        unramifiedLocalH1 (R ⧸ IsLocalRing.maximalIdeal R) G
          ((ribetUpperModule A) ⧸
            (IsLocalRing.maximalIdeal R • (⊤ : Submodule R (ribetUpperModule A))))
          (ratioChar (ribetResChar0 A hinj (IsLocalRing.maximalIdeal R) hred)
            (ribetResChar1 A hinj (IsLocalRing.maximalIdeal R) hred)) Iv := by
  refine ⟨ribetDvrCohomologyClass_ne_zero_of_isIrreducibleGl2 A hinj hirr hred, ?_⟩
  rw [pelUnramifiedLocalH1_eq, LinearMap.mem_ker, pelRibetCohomologyClass_eq, pelResTwistedH1_mk]
  set m := IsLocalRing.maximalIdeal R
  have hzero : resTwistedCocycle
      (N := (ribetUpperModule A) ⧸ (m • (⊤ : Submodule R (ribetUpperModule A))))
      (ratioChar (ribetResChar0 A hinj m hred) (ribetResChar1 A hinj m hred))
      Iv.subtype (ribetCocycle A hinj m hred) = 0 := by
    apply Subtype.ext
    funext ⟨g, hg⟩
    change (((ribetResChar1 A hinj m hred g)⁻¹ : (R ⧸ m)ˣ) : R ⧸ m) •
        Submodule.Quotient.mk (ribetUpperGen A g) = 0
    have hgen0 : ribetUpperGen A g = 0 := Subtype.ext (hIv g hg)
    rw [hgen0, Submodule.Quotient.mk_zero, smul_zero]
  rw [hzero, map_zero]

end AdaptedGmaAndRibetBridges

/-! ### Section 5: Non-Vacuity and Guarded-`ENat.toNat` Sharpness Checks -/

section SharpnessAndWitnesses

/-- **Why Explicit `≠ ⊤` Guards Are Mandatory**: on the infinite-length module `ℤ_[5]` over
`ℤ_[5]`, `Module.length ℤ_[5] ℤ_[5] = ⊤` collapses silently to `ENat.toNat ⊤ = 0`, whereas on the
finite-length cyclic torsion quotient `ℤ_[5] ⧸ (5 ^ 2)` the length is `2 ≠ ⊤` and equals the
exact length of its finite-exponent Matlis dual. -/
private example [Fact (Nat.Prime 5)] :
    Module.length ℤ_[5] ℤ_[5] = ⊤ ∧
      ENat.toNat (Module.length ℤ_[5] ℤ_[5]) = 0 ∧
      Module.length ℤ_[5] (ℤ_[5] ⧸ Ideal.span {(5 : ℤ_[5]) ^ 2}) = 2 ∧
      Module.length ℤ_[5] (ℤ_[5] ⧸ Ideal.span {(5 : ℤ_[5]) ^ 2}) ≠ ⊤ ∧
      Module.length ℤ_[5]
        ((ℤ_[5] ⧸ Ideal.span {(5 : ℤ_[5]) ^ 2}) →ₗ[ℤ_[5]]
          (ℤ_[5] ⧸ Ideal.span {(5 : ℤ_[5]) ^ 2})) = 2 ∧
      Function.Injective (padicQuotPowToDiv 5 2) := by
  have htop : Module.length ℤ_[5] ℤ_[5] = ⊤ := dvr_length_self_eq_top ℤ_[5]
  have hlen2 : Module.length ℤ_[5] (ℤ_[5] ⧸ Ideal.span {(5 : ℤ_[5]) ^ 2}) = 2 :=
    dvr_length_quotient_pow_uniformizer (R := ℤ_[5]) PadicInt.irreducible_p 2
  have htor : ∀ q : ℤ_[5] ⧸ Ideal.span {(5 : ℤ_[5]) ^ 2}, (((5 : ℕ) : ℤ_[5]) ^ 2) • q = 0 := by
    intro q
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk (Ideal.span {(5 : ℤ_[5]) ^ 2}) (((5 : ℕ) : ℤ_[5]) ^ 2 * z) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    simpa using Ideal.mul_mem_right z _ (Ideal.mem_span_singleton_self ((5 : ℤ_[5]) ^ 2))
  have hdual : Module.length ℤ_[5]
      ((ℤ_[5] ⧸ Ideal.span {(5 : ℤ_[5]) ^ 2}) →ₗ[ℤ_[5]]
        (ℤ_[5] ⧸ Ideal.span {(5 : ℤ_[5]) ^ 2})) = 2 := by
    have h := dvr_length_hom_torsion_eq_length_unconditional (R := ℤ_[5])
      (M := ℤ_[5] ⧸ Ideal.span {(5 : ℤ_[5]) ^ 2}) PadicInt.irreducible_p htor
    simpa [hlen2] using h
  exact ⟨htop, by rw [htop]; rfl, hlen2, by rw [hlen2]; simp, hdual,
    padicQuotPowToDiv_injective 5 2⟩

end SharpnessAndWitnesses

end PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.CuspidalSelmer
