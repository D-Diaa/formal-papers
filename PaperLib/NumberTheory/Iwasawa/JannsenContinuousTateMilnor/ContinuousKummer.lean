/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.JannsenContinuousTateMilnor.KummerSequences
public import PaperLib.NumberTheory.Iwasawa.JannsenContinuousTateMilnor.PadicCompletion
public import PaperLib.NumberTheory.Iwasawa.JannsenContinuousTateMilnor.UnramifiedSelmer
public import TauCeti.RingTheory.DedekindDomain.SInteger.ClassGroup
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.Basic
import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.NumberField
import TauCeti.RingTheory.DedekindDomain.SInteger.Unit

/-!
# Continuous Kummer Exact Sequence and Isomorphism for `S`-Integers

Let `F` be a number field, `S` a finite set of finite places of `𝓞 F`, and `p` a rational prime
such that no prime outside `S` divides `p`. Setting `R = S.integer F` and letting `G_{F, S}` denote
the maximal Galois group of `F` unramified outside `S`, this module proves the continuous Kummer
exact sequence and isomorphism for `S`-units over `G_{F, S}` under standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.JannsenCohomology.selmerShortExactTower`: the short exact sequence of
  finite towers `0 → Additive (Rˣ ⧸ (Rˣ)^{p^k}) → H¹_cont(G_{F, S}, μ_{p^k}) →`
  `Additive (ClassGroup R)[p^k] → 0`.

## Main results

* `PaperLib.NumberTheory.JannsenCohomology.subsingleton_tateModule_classGroup_sInteger`:
  vanishing `T_p(ClassGroup R) = 0`.
* `PaperLib.NumberTheory.JannsenCohomology.contCohomologyOneUnramifiedPadicTateOneEquivLim`:
  Jannsen's Milnor isomorphism `H¹_cont(G_{F, S}, ℤ_p(1)) ≃+ lim_k H¹_cont(G_{F, S}, μ_{p^k})`.
* `PaperLib.NumberTheory.JannsenCohomology.continuousKummerSUnitsShortExact`:
  exactness of `0 → Additive Rˣ ⊗[ℤ] ℤ_[p] → H¹_cont(G_{F, S}, ℤ_p(1)) → T_p(ClassGroup R) → 0`.
* `PaperLib.NumberTheory.JannsenCohomology.continuousKummerSUnitsEquiv`:
  the continuous Kummer isomorphism `Additive Rˣ ⊗[ℤ] ℤ_[p] ≃+ H¹_cont(G_{F, S}, ℤ_p(1))`.

## References

* J. Tate, *Relations between $K_2$ and Galois cohomology*, Invent. Math. **36** (1976), 257–274.
* U. Jannsen, *Continuous étale cohomology*, Math. Ann. **280** (1988), 207–245.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, Chapter VIII.
-/

public section

noncomputable section

namespace PaperLib.NumberTheory.JannsenCohomology

open CategoryTheory Opposite TauCeti NumberField IsDedekindDomain
open scoped TensorProduct

private def toModuleCatHom {A B : ModuleCat ℤ} (f : A →+ B) : A →ₗ[ℤ] B where
  toFun := f
  map_add' := f.map_add'
  map_smul' r x := by
    dsimp only [RingHom.id_apply]
    induction r using Int.induction_on with
    | zero =>
      rw [@zero_smul ℤ A _ _ A.isModule.toMulActionWithZero.toSMulWithZero,
        @zero_smul ℤ B _ _ B.isModule.toMulActionWithZero.toSMulWithZero, map_zero]
    | succ k ih =>
      rw [@add_smul ℤ A _ _ A.isModule, @add_smul ℤ B _ _ B.isModule,
        @one_smul ℤ A _ A.isModule.toMulAction, @one_smul ℤ B _ B.isModule.toMulAction,
        map_add, ih]
    | pred k ih =>
      rw [@sub_smul ℤ A _ _ A.isModule, @sub_smul ℤ B _ _ B.isModule,
        @one_smul ℤ A _ A.isModule.toMulAction, @one_smul ℤ B _ B.isModule.toMulAction,
        map_sub, ih]

private lemma neZero_prime_pow_ck (p : ℕ) [Fact p.Prime] (k : ℕ) : NeZero (p ^ k) :=
  ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩

private lemma mul_pow_eq_nsmul {G : Type*} [CommGroup G] (n : ℕ) (x : G) :
    Additive.ofMul (x ^ n) = n • Additive.ofMul x := by
  induction n with
  | zero => rw [pow_zero, zero_nsmul]; rfl
  | succ n ih => rw [pow_succ, succ_nsmul, ← ih]; rfl

private lemma mem_pPowSubmodule_additive_iff {G : Type*} [CommGroup G] (p k : ℕ) (x : Additive G) :
    x ∈ pPowSubmodule p (Additive G) k ↔
      x.toMul ∈ (powMonoidHom (p ^ k) : G →* G).range := by
  rw [mem_pPowSubmodule_iff]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y.toMul, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨Additive.ofMul g, ?_⟩⟩
  · have h := congrArg Additive.toMul ((mul_pow_eq_nsmul (p ^ k) y.toMul).trans hy)
    rw [powMonoidHom_apply]; simpa only [toMul_ofMul] using h
  · rw [powMonoidHom_apply] at hg
    rw [← mul_pow_eq_nsmul]; exact Additive.toMul.injective (by simpa only [toMul_ofMul] using hg)

section FiniteLevelSelmerTower

variable {F : Type} [Field F] [NumberField F]
  (τ : ∀ v : HeightOneSpectrum (𝓞 F),
    SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
  (S : Set (HeightOneSpectrum (𝓞 F)))

/-- A prime power `p ^ k` is a unit in any number field `F`. -/
theorem isUnit_prime_pow_numberField (p : ℕ) [Fact p.Prime] (k : ℕ) :
    IsUnit ((p ^ k : ℕ) : F) :=
  isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (pow_ne_zero k (Fact.out : p.Prime).ne_zero))

omit [NumberField F] in
/-- If no prime outside `S` divides `p`, then no prime outside `S` divides `p ^ k`. -/
theorem prime_pow_notMem_ideal_of_notMem {p : ℕ} (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal) (k : ℕ) :
    ∀ v ∉ S, ((p ^ k : ℕ) : 𝓞 F) ∉ v.asIdeal := by
  intro v hv hmem
  rw [Nat.cast_pow] at hmem
  exact hSp v hv (v.isPrime.mem_of_pow_mem k hmem)

/-- Additive equivalence between `Additive (Rˣ ⧸ (Rˣ)^{p^k})` and
`(modPowTower p (Additive Rˣ)).obj (op k)` for `R = S.integer F`. -/
def sUnitModPowEquivModPowTower (p k : ℕ) :
    Additive ((S.integer F)ˣ ⧸ (powMonoidHom (p ^ k) : (S.integer F)ˣ →* (S.integer F)ˣ).range) ≃+
      (modPowTower p (Additive (S.integer F)ˣ)).obj (op k) :=
  let Q := Additive (S.integer F)ˣ ⧸ pPowSubmodule p (Additive (S.integer F)ˣ) k
  let toM : (S.integer F)ˣ →* Multiplicative Q :=
    { toFun := fun u ↦ Multiplicative.ofAdd (Submodule.Quotient.mk (Additive.ofMul u) : Q)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let fwd : Additive ((S.integer F)ˣ ⧸
        (powMonoidHom (p ^ k) : (S.integer F)ˣ →* (S.integer F)ˣ).range) →+ Q :=
    MonoidHom.toAdditive (QuotientGroup.lift _ toM fun u hu ↦ by
      change Multiplicative.ofAdd (Submodule.Quotient.mk (Additive.ofMul u) : Q) = 1
      apply Multiplicative.toAdd.injective
      change (Submodule.Quotient.mk (Additive.ofMul u) : Q) = 0
      rw [Submodule.Quotient.mk_eq_zero, mem_pPowSubmodule_additive_iff]
      simpa only [toMul_ofMul] using hu)
  let mkAdd : Additive (S.integer F)ˣ →+
      Additive ((S.integer F)ˣ ⧸
        (powMonoidHom (p ^ k) : (S.integer F)ˣ →* (S.integer F)ˣ).range) :=
    MonoidHom.toAdditive (QuotientGroup.mk'
      (powMonoidHom (p ^ k) : (S.integer F)ˣ →* (S.integer F)ˣ).range)
  let bwd : Q →+
      Additive ((S.integer F)ˣ ⧸
        (powMonoidHom (p ^ k) : (S.integer F)ˣ →* (S.integer F)ˣ).range) :=
    (Submodule.liftQ (pPowSubmodule p (Additive (S.integer F)ˣ) k)
      mkAdd.toIntLinearMap
      fun x hx ↦ by
        rw [LinearMap.mem_ker]
        apply Additive.toMul.injective
        change (QuotientGroup.mk x.toMul : (S.integer F)ˣ ⧸ _) = 1
        exact (QuotientGroup.eq_one_iff _).2 ((mem_pPowSubmodule_additive_iff p k x).1 hx)
    ).toAddMonoidHom
  AddEquiv.ofBijective fwd (Function.bijective_iff_has_inverse.2 ⟨bwd, fun x ↦ by
    obtain ⟨c, rfl⟩ : ∃ c, Additive.ofMul c = x := ⟨x.toMul, ofMul_toMul x⟩
    induction c using QuotientGroup.induction_on with
    | H u => rfl, fun y ↦ by
    induction y using Submodule.Quotient.induction_on with
    | H a => rfl⟩)

@[simp]
theorem sUnitModPowEquivModPowTower_mk (p k : ℕ) (u : (S.integer F)ˣ) :
    sUnitModPowEquivModPowTower S p k (Additive.ofMul (QuotientGroup.mk u)) =
      (Submodule.Quotient.mk (Additive.ofMul u) :
        Additive (S.integer F)ˣ ⧸ pPowSubmodule p (Additive (S.integer F)ˣ) k) := by
  rfl

private def sUnitQuotEquiv (n : ℕ) :
    ((S.integer F)ˣ ⧸ (powMonoidHom n : (S.integer F)ˣ →* (S.integer F)ˣ).range) ≃*
      (S.unit F ⧸ (powMonoidHom n : S.unit F →* S.unit F).range) :=
  QuotientGroup.congr _ _ (S.unitEquivUnitsInteger F).symm (by
    ext x; simp only [Subgroup.mem_map, MonoidHom.mem_range, powMonoidHom_apply]
    refine ⟨fun ⟨u, ⟨w, hw⟩, hu⟩ ↦ ⟨(S.unitEquivUnitsInteger F).symm w, by
        rw [← map_pow, hw]; exact hu⟩,
      fun ⟨y, hy⟩ ↦ ⟨(S.unitEquivUnitsInteger F y) ^ n, ⟨S.unitEquivUnitsInteger F y, rfl⟩, by
        change (S.unitEquivUnitsInteger F).symm ((S.unitEquivUnitsInteger F y) ^ n) = x
        rw [map_pow, MulEquiv.symm_apply_apply, hy]⟩⟩)

/-- The finite-level left map `Additive (Rˣ ⧸ (Rˣ)^n) →+ H¹_cont(G_{F, S}, μ_n)` in the Kummer
exact sequence for `R = S.integer F`. -/
def finiteLevelKummerLeft {n : ℕ} (hn : IsUnit (n : F)) (hS : ∀ v ∉ S, (n : 𝓞 F) ∉ v.asIdeal) :
    Additive ((S.integer F)ˣ ⧸ (powMonoidHom n : (S.integer F)ˣ →* (S.integer F)ˣ).range) →+
      contCohomology ℤ (GaloisGroupUnramifiedOutside τ S) (UnramifiedKummerCoeff τ S n) 1 :=
  (contCohomologyOneUnramifiedKummerEquivSelmer τ S hn hS).symm.toAddMonoidHom.comp
    (MonoidHom.toAdditive ((selmerGroup.fromSUnitLift F S n).comp (sUnitQuotEquiv S n).toMonoidHom))

/-- The finite-level right map `H¹_cont(G_{F, S}, μ_{p^k}) →+ Additive (ClassGroup R)[p^k]` in the
Kummer exact sequence for `R = S.integer F`. -/
def finiteLevelKummerRight (p : ℕ) [Fact p.Prime] (k : ℕ)
    (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal) :
    contCohomology ℤ (GaloisGroupUnramifiedOutside τ S) (UnramifiedKummerCoeff τ S (p ^ k)) 1 →+
      TateModuleLevel p (Additive (ClassGroup (S.integer F))) k :=
  have := neZero_prime_pow_ck p k
  let toCl : selmerGroup (R := 𝓞 F) (K := F) (S := S) (n := p ^ k) →*
      ClassGroup (S.integer F) := selmerGroup.toClassGroup F S (p ^ k)
  let toTor : Additive (selmerGroup (R := 𝓞 F) (K := F) (S := S) (n := p ^ k)) →+
      TateModuleLevel p (Additive (ClassGroup (S.integer F))) k :=
    { toFun := fun x ↦ ⟨Additive.ofMul (toCl x.toMul), by
        change ((p ^ k : ℕ) : ℤ) • Additive.ofMul (toCl x.toMul) = 0
        rw [natCast_zsmul, ← mul_pow_eq_nsmul]
        have hmem : toCl x.toMul ∈ (powMonoidHom (p ^ k) :
            ClassGroup (S.integer F) →* ClassGroup (S.integer F)).ker := by
          rw [← selmerGroup.range_toClassGroup F S (p ^ k)]; exact ⟨x.toMul, rfl⟩
        exact congrArg Additive.ofMul hmem⟩
      map_zero' := Subtype.ext (congrArg Additive.ofMul (map_one toCl))
      map_add' := fun x y ↦ Subtype.ext (congrArg Additive.ofMul (map_mul toCl x.toMul y.toMul)) }
  toTor.comp (contCohomologyOneUnramifiedKummerEquivSelmer τ S
    (isUnit_prime_pow_numberField (F := F) p k)
    (prime_pow_notMem_ideal_of_notMem S hSp k)).toAddMonoidHom

/-- **Finite-level Kummer short exact sequence** for `R = S.integer F`:
`0 → Additive (Rˣ ⧸ (Rˣ)^{p^k}) → H¹_cont(G_{F, S}, μ_{p^k}) → Additive (ClassGroup R)[p^k] → 0`. -/
theorem finiteLevelKummer_shortExact (p : ℕ) [Fact p.Prime] (k : ℕ)
    (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal) :
    Function.Injective (finiteLevelKummerLeft τ S (isUnit_prime_pow_numberField (F := F) p k)
        (prime_pow_notMem_ideal_of_notMem S hSp k)) ∧
      Function.Exact (finiteLevelKummerLeft τ S (isUnit_prime_pow_numberField (F := F) p k)
        (prime_pow_notMem_ideal_of_notMem S hSp k)) (finiteLevelKummerRight τ S p k hSp) ∧
      Function.Surjective (finiteLevelKummerRight τ S p k hSp) := by
  have := neZero_prime_pow_ck p k
  let eSel := contCohomologyOneUnramifiedKummerEquivSelmer τ S
    (isUnit_prime_pow_numberField (F := F) p k) (prime_pow_notMem_ideal_of_notMem S hSp k)
  refine ⟨?_, ?_, ?_⟩
  · exact eSel.symm.injective.comp
      ((selmerGroup.fromSUnitLift_injective F S (p ^ k)).comp (sUnitQuotEquiv S (p ^ k)).injective)
  · intro x
    refine ⟨fun hx ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
    · have hker : (eSel x).toMul ∈ (selmerGroup.toClassGroup F S (p ^ k)).ker :=
        congrArg (fun z : TateModuleLevel p (Additive (ClassGroup (S.integer F))) k ↦
          (z : Additive (ClassGroup (S.integer F))).toMul) hx
      rw [selmerGroup.ker_toClassGroup, ← selmerGroup.range_fromSUnitLift] at hker
      obtain ⟨q, hq⟩ := hker
      refine ⟨Additive.ofMul ((sUnitQuotEquiv S (p ^ k)).symm q), ?_⟩
      change eSel.symm (Additive.ofMul (selmerGroup.fromSUnitLift F S (p ^ k)
        (sUnitQuotEquiv S (p ^ k) ((sUnitQuotEquiv S (p ^ k)).symm q)))) = x
      rw [MulEquiv.apply_symm_apply, hq, ofMul_toMul, eSel.symm_apply_apply]
    · subst ha
      apply Subtype.ext
      apply Additive.toMul.injective
      change selmerGroup.toClassGroup F S (p ^ k)
        (eSel (eSel.symm (Additive.ofMul
          (selmerGroup.fromSUnitLift F S (p ^ k) (sUnitQuotEquiv S (p ^ k) a.toMul))))).toMul = 1
      rw [eSel.apply_symm_apply, toMul_ofMul]
      have hmem : selmerGroup.fromSUnitLift F S (p ^ k) (sUnitQuotEquiv S (p ^ k) a.toMul) ∈
          (selmerGroup.toClassGroup F S (p ^ k)).ker := by
        rw [selmerGroup.ker_toClassGroup, ← selmerGroup.range_fromSUnitLift]
        exact ⟨_, rfl⟩
      exact hmem
  · rintro ⟨c, hc⟩
    have hmem : c.toMul ∈ (selmerGroup.toClassGroup F S (p ^ k)).range := by
      rw [selmerGroup.range_toClassGroup F S (p ^ k), MonoidHom.mem_ker, powMonoidHom_apply]
      have h0 : p ^ k • c = 0 := by
        have h' : ((p ^ k : ℕ) : ℤ) • c = 0 := hc
        rwa [natCast_zsmul] at h'
      have h1 := congrArg Additive.toMul ((mul_pow_eq_nsmul (p ^ k) c.toMul).trans (by
        simpa only [ofMul_toMul] using h0))
      rw [toMul_ofMul, toMul_zero] at h1
      exact h1
    obtain ⟨y, hy⟩ := hmem
    refine ⟨eSel.symm (Additive.ofMul y), Subtype.ext ?_⟩
    change Additive.ofMul (selmerGroup.toClassGroup F S (p ^ k)
      (eSel (eSel.symm (Additive.ofMul y))).toMul) = c
    rw [eSel.apply_symm_apply, toMul_ofMul, hy, ofMul_toMul]

private lemma toClassGroup_selmerTransition {p : ℕ} [Fact p.Prime] (k : ℕ)
    (y : selmerGroup (R := 𝓞 F) (K := F) (S := S) (n := p ^ (k + 1))) :
    selmerGroup.toClassGroup F S (p ^ k)
        (selmerTransition S (pow_dvd_pow p (Nat.le_succ k)) y) =
      (selmerGroup.toClassGroup F S (p ^ (k + 1)) y) ^ p := by
  obtain ⟨u, rfl⟩ := selmerGroup.fromUnitsNDivisible_surjective F S (p ^ (k + 1)) y
  have hu' : (u : Fˣ) ∈
      TauCeti.AlgebraicGeometry.WeilDivisor.unitsNDivisible (S.integer F) F (p ^ k) := by
    rw [TauCeti.AlgebraicGeometry.WeilDivisor.mem_unitsNDivisible]
    intro v
    exact (Int.ofNat_dvd.2 (pow_dvd_pow p (Nat.le_succ k))).trans
      ((TauCeti.AlgebraicGeometry.WeilDivisor.mem_unitsNDivisible.1 u.2) v)
  have htr : selmerTransition S (pow_dvd_pow p (Nat.le_succ k))
      (selmerGroup.fromUnitsNDivisible F S (p ^ (k + 1)) u) =
      selmerGroup.fromUnitsNDivisible F S (p ^ k) ⟨u.1, hu'⟩ := by
    apply Subtype.ext
    rw [selmerGroup.coe_fromUnitsNDivisible]
    have heq : selmerGroup.fromUnitsNDivisible F S (p ^ (k + 1)) u =
        ⟨QuotientGroup.mk u.1,
          (IsDedekindDomain.mk_mem_selmerGroup_iff_mem_unitsNDivisible F S (p ^ (k + 1)) u.1).2
            u.2⟩ := Subtype.ext (selmerGroup.coe_fromUnitsNDivisible F S (p ^ (k + 1)) u)
    rw [heq]
    exact coe_selmerTransition_mk S (pow_dvd_pow p (Nat.le_succ k)) u.1 _
  rw [htr, selmerGroup.toClassGroup_fromUnitsNDivisible,
    selmerGroup.toClassGroup_fromUnitsNDivisible,
    TauCeti.AlgebraicGeometry.WeilDivisor.nthRootClass_apply,
    TauCeti.AlgebraicGeometry.WeilDivisor.nthRootClass_apply, ← map_pow]
  congr 1
  refine FractionalIdeal.units_ext_count fun v ↦ ?_
  rw [Units.val_pow_eq_pow_val, FractionalIdeal.count_pow,
    TauCeti.AlgebraicGeometry.WeilDivisor.count_nthRootHom,
    TauCeti.AlgebraicGeometry.WeilDivisor.count_nthRootHom,
    TauCeti.AlgebraicGeometry.WeilDivisor.coe_unitsNDivisibleToNDivisible,
    TauCeti.AlgebraicGeometry.WeilDivisor.coe_unitsNDivisibleToNDivisible]
  have hdvd : ((p ^ (k + 1) : ℕ) : ℤ) ∣
      FractionalIdeal.count F v
        ((toPrincipalIdeal (S.integer F) F (u : Fˣ) :
          (FractionalIdeal (nonZeroDivisors (S.integer F)) F)ˣ) :
          FractionalIdeal (nonZeroDivisors (S.integer F)) F) := by
    rw [coe_toPrincipalIdeal]
    exact TauCeti.AlgebraicGeometry.WeilDivisor.mem_unitsNDivisible.1 u.2 v
  obtain ⟨c, hc⟩ := hdvd
  have hpk0 : ((p ^ k : ℕ) : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.2 (pow_ne_zero k (Fact.out : p.Prime).ne_zero)
  have hpk10 : ((p ^ (k + 1) : ℕ) : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.2 (pow_ne_zero (k + 1) (Fact.out : p.Prime).ne_zero)
  rw [hc, Int.mul_ediv_cancel_left c hpk10]
  have hpow : ((p ^ (k + 1) : ℕ) : ℤ) * c = ((p ^ k : ℕ) : ℤ) * ((p : ℤ) * c) := by
    rw [pow_succ, Nat.cast_mul]; ring
  rw [hpow, Int.mul_ediv_cancel_left _ hpk0]

private lemma sUnitModPowEquivModPowTower_symm_mk (p m : ℕ) (u : Additive (S.integer F)ˣ) :
    (sUnitModPowEquivModPowTower S p m).symm
        (Submodule.Quotient.mk u :
          (modPowTower p (Additive (S.integer F)ˣ)).obj (op m)) =
      Additive.ofMul (QuotientGroup.mk u.toMul) := by
  apply (sUnitModPowEquivModPowTower S p m).injective
  rw [(sUnitModPowEquivModPowTower S p m).apply_symm_apply
    (Submodule.Quotient.mk u :
      (modPowTower p (Additive (S.integer F)ˣ)).obj (op m))]
  have h := sUnitModPowEquivModPowTower_mk S p m u.toMul
  simpa only [ofMul_toMul] using h.symm

private def selmerTowerF (p : ℕ) [Fact p.Prime] (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal) :
    modPowTower p (Additive (S.integer F)ˣ) ⟶
      (unramifiedKummerTower τ S p).cochainComplexTower.homology 1 :=
  mkModuleTowerHom
    (F := modPowTower p (Additive (S.integer F)ˣ))
    (G := (unramifiedKummerTower τ S p).cochainComplexTower.homology 1)
    (fun k ↦ toModuleCatHom ((finiteLevelKummerLeft τ S
      (isUnit_prime_pow_numberField (F := F) p k)
      (prime_pow_notMem_ideal_of_notMem S hSp k)).comp
      (sUnitModPowEquivModPowTower S p k).symm.toAddMonoidHom))
    fun k ↦ LinearMap.ext fun x ↦ by
      rw [modPowTower_transition]
      induction x using Submodule.Quotient.induction_on with
      | H u =>
        let e0 := contCohomologyOneUnramifiedKummerEquivSelmer τ S
          (isUnit_prime_pow_numberField (F := F) p k) (prime_pow_notMem_ideal_of_notMem S hSp k)
        let e1 := contCohomologyOneUnramifiedKummerEquivSelmer τ S
          (isUnit_prime_pow_numberField (F := F) p (k + 1))
          (prime_pow_notMem_ideal_of_notMem S hSp (k + 1))
        apply e0.injective
        have hl : e0 ((toModuleCatHom ((finiteLevelKummerLeft τ S
              (isUnit_prime_pow_numberField (F := F) p k)
              (prime_pow_notMem_ideal_of_notMem S hSp k)).comp
              (sUnitModPowEquivModPowTower S p k).symm.toAddMonoidHom) ∘ₗ
            Submodule.factor (pPowSubmodule_le_of_le p (Additive (S.integer F)ˣ) (Nat.le_succ k)))
            (Submodule.Quotient.mk u)) =
            MonoidHom.toAdditive ((selmerGroup.fromSUnitLift F S (p ^ k)).comp
              (sUnitQuotEquiv S (p ^ k)).toMonoidHom)
              (Additive.ofMul (QuotientGroup.mk u.toMul)) := by
          change e0 (finiteLevelKummerLeft τ S _ _
            ((sUnitModPowEquivModPowTower S p k).symm
              (Submodule.Quotient.mk u :
                (modPowTower p (Additive (S.integer F)ˣ)).obj (op k)))) = _
          rw [sUnitModPowEquivModPowTower_symm_mk S p k u]
          exact e0.apply_symm_apply _
        have hr1 : e0 ((((unramifiedKummerTower τ S p).cochainComplexTower.homology 1).transition k
            ∘ₗ toModuleCatHom ((finiteLevelKummerLeft τ S
              (isUnit_prime_pow_numberField (F := F) p (k + 1))
              (prime_pow_notMem_ideal_of_notMem S hSp (k + 1))).comp
              (sUnitModPowEquivModPowTower S p (k + 1)).symm.toAddMonoidHom))
            (Submodule.Quotient.mk u)) =
            (MonoidHom.toAdditive (selmerTransition S (pow_dvd_pow p (Nat.le_succ k))))
              (e1 (finiteLevelKummerLeft τ S (isUnit_prime_pow_numberField (F := F) p (k + 1))
                (prime_pow_notMem_ideal_of_notMem S hSp (k + 1))
                ((sUnitModPowEquivModPowTower S p (k + 1)).symm
                  (Submodule.Quotient.mk u :
                    (modPowTower p (Additive (S.integer F)ˣ)).obj (op (k + 1)))))) :=
          contCohomologyOneUnramifiedKummerEquivSelmer_transition τ S k _
        have hr2 : e1 (finiteLevelKummerLeft τ S (isUnit_prime_pow_numberField (F := F) p (k + 1))
              (prime_pow_notMem_ideal_of_notMem S hSp (k + 1))
              ((sUnitModPowEquivModPowTower S p (k + 1)).symm
                (Submodule.Quotient.mk u :
                  (modPowTower p (Additive (S.integer F)ˣ)).obj (op (k + 1))))) =
            MonoidHom.toAdditive ((selmerGroup.fromSUnitLift F S (p ^ (k + 1))).comp
              (sUnitQuotEquiv S (p ^ (k + 1))).toMonoidHom)
              (Additive.ofMul (QuotientGroup.mk u.toMul)) := by
          rw [sUnitModPowEquivModPowTower_symm_mk S p (k + 1) u]
          exact e1.apply_symm_apply _
        refine hl.trans (Eq.trans ?_ (hr1.trans (congrArg _ hr2)).symm)
        apply Additive.toMul.injective
        apply Subtype.ext
        let w : S.unit F := (S.unitEquivUnitsInteger F).symm u.toMul
        have hq (m : ℕ) : sUnitQuotEquiv S m (QuotientGroup.mk u.toMul) = QuotientGroup.mk w := rfl
        have hfs (m : ℕ) :
            selmerGroup.fromSUnitLift F S m (sUnitQuotEquiv S m (QuotientGroup.mk u.toMul)) =
              selmerGroup.fromSUnit F S m w := by
          rw [hq m, selmerGroup.fromSUnitLift_mk]
        change (selmerGroup.fromSUnitLift F S (p ^ k)
            (sUnitQuotEquiv S (p ^ k) (QuotientGroup.mk u.toMul)) :
            Fˣ ⧸ (powMonoidHom (p ^ k) : Fˣ →* Fˣ).range) =
          (selmerTransition S (pow_dvd_pow p (Nat.le_succ k))
            (selmerGroup.fromSUnitLift F S (p ^ (k + 1))
              (sUnitQuotEquiv S (p ^ (k + 1)) (QuotientGroup.mk u.toMul))) :
            Fˣ ⧸ (powMonoidHom (p ^ k) : Fˣ →* Fˣ).range)
        rw [hfs (p ^ k), hfs (p ^ (k + 1)), selmerGroup.coe_fromSUnit]
        have hmem : (QuotientGroup.mk (w : Fˣ) :
              Fˣ ⧸ (powMonoidHom (p ^ (k + 1)) : Fˣ →* Fˣ).range) ∈
            selmerGroup (R := 𝓞 F) (K := F) (S := S) (n := p ^ (k + 1)) := by
          rw [← selmerGroup.coe_fromSUnit F S (p ^ (k + 1)) w]
          exact (selmerGroup.fromSUnit F S (p ^ (k + 1)) w).2
        have hsub : selmerGroup.fromSUnit F S (p ^ (k + 1)) w = ⟨QuotientGroup.mk (w : Fˣ), hmem⟩ :=
          Subtype.ext (selmerGroup.coe_fromSUnit F S (p ^ (k + 1)) w)
        rw [hsub, coe_selmerTransition_mk]

private def selmerTowerG (p : ℕ) [Fact p.Prime] (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal) :
    (unramifiedKummerTower τ S p).cochainComplexTower.homology 1 ⟶
      tateModuleTower p (Additive (ClassGroup (S.integer F))) :=
  mkModuleTowerHom
    (F := (unramifiedKummerTower τ S p).cochainComplexTower.homology 1)
    (G := tateModuleTower p (Additive (ClassGroup (S.integer F))))
    (fun k ↦ toModuleCatHom (finiteLevelKummerRight τ S p k hSp))
    fun k ↦ LinearMap.ext fun x ↦ Subtype.ext <| by
      rw [tateModuleTower_transition]
      have htr := contCohomologyOneUnramifiedKummerEquivSelmer_transition τ S k
        (hpk := isUnit_prime_pow_numberField (F := F) p k)
        (hpk1 := isUnit_prime_pow_numberField (F := F) p (k + 1))
        (hSk := prime_pow_notMem_ideal_of_notMem S hSp k)
        (hSk1 := prime_pow_notMem_ideal_of_notMem S hSp (k + 1)) x
      change (finiteLevelKummerRight τ S p k hSp
          (((unramifiedKummerTower τ S p).cochainComplexTower.homology 1).transition k x) :
          Additive (ClassGroup (S.integer F))) =
        (tateModuleTransition p (Additive (ClassGroup (S.integer F))) k
          (finiteLevelKummerRight τ S p (k + 1) hSp x) : Additive (ClassGroup (S.integer F)))
      rw [tateModuleTransition_apply]
      change Additive.ofMul (selmerGroup.toClassGroup F S (p ^ k)
          (contCohomologyOneUnramifiedKummerEquivSelmer τ S
            (isUnit_prime_pow_numberField (F := F) p k)
            (prime_pow_notMem_ideal_of_notMem S hSp k)
            (((unramifiedKummerTower τ S p).cochainComplexTower.homology 1).transition k x)
          ).toMul) =
        p • Additive.ofMul (selmerGroup.toClassGroup F S (p ^ (k + 1))
          (contCohomologyOneUnramifiedKummerEquivSelmer τ S
            (isUnit_prime_pow_numberField (F := F) p (k + 1))
            (prime_pow_notMem_ideal_of_notMem S hSp (k + 1)) x).toMul)
      rw [htr]
      change Additive.ofMul (selmerGroup.toClassGroup F S (p ^ k)
          (selmerTransition S (pow_dvd_pow p (Nat.le_succ k)) _)) = _
      rw [toClassGroup_selmerTransition S k, mul_pow_eq_nsmul]

/-- The levelwise short exact sequence of towers of finite abelian groups
`0 → (Rˣ ⧸ (Rˣ)^{p^k}) → H¹_cont(G_{F, S}, μ_{p^k}) → Cl(R)[p^k] → 0` for `R = S.integer F`. -/
def selmerShortExactTower (p : ℕ) [Fact p.Prime] (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal) :
    ShortExactTower (modPowTower p (Additive (S.integer F)ˣ))
      ((unramifiedKummerTower τ S p).cochainComplexTower.homology 1)
      (tateModuleTower p (Additive (ClassGroup (S.integer F)))) where
  f := selmerTowerF τ S p hSp
  g := selmerTowerG τ S p hSp
  hf k := by
    have happ : ((selmerTowerF τ S p hSp).app (op k)).hom =
        toModuleCatHom ((finiteLevelKummerLeft τ S (isUnit_prime_pow_numberField (F := F) p k)
          (prime_pow_notMem_ideal_of_notMem S hSp k)).comp
          (sUnitModPowEquivModPowTower S p k).symm.toAddMonoidHom) :=
      mkModuleTowerHom_app_hom
        (F := modPowTower p (Additive (S.integer F)ˣ))
        (G := (unramifiedKummerTower τ S p).cochainComplexTower.homology 1) _ _ k
    rw [happ]
    exact (finiteLevelKummer_shortExact τ S p k hSp).1.comp
      (sUnitModPowEquivModPowTower S p k).symm.injective
  hfg k := by
    have hfapp : ((selmerTowerF τ S p hSp).app (op k)).hom =
        toModuleCatHom ((finiteLevelKummerLeft τ S (isUnit_prime_pow_numberField (F := F) p k)
          (prime_pow_notMem_ideal_of_notMem S hSp k)).comp
          (sUnitModPowEquivModPowTower S p k).symm.toAddMonoidHom) :=
      mkModuleTowerHom_app_hom
        (F := modPowTower p (Additive (S.integer F)ˣ))
        (G := (unramifiedKummerTower τ S p).cochainComplexTower.homology 1) _ _ k
    have hgapp : ((selmerTowerG τ S p hSp).app (op k)).hom =
        toModuleCatHom (finiteLevelKummerRight τ S p k hSp) :=
      mkModuleTowerHom_app_hom
        (F := (unramifiedKummerTower τ S p).cochainComplexTower.homology 1)
        (G := tateModuleTower p (Additive (ClassGroup (S.integer F)))) _ _ k
    rw [hfapp, hgapp]
    intro x
    let x' : contCohomology ℤ (GaloisGroupUnramifiedOutside τ S)
        (UnramifiedKummerCoeff τ S (p ^ k)) 1 := x
    have hex := (finiteLevelKummer_shortExact τ S p k hSp).2.1 x'
    change finiteLevelKummerRight τ S p k hSp x' = 0 ↔
      x' ∈ Set.range (fun b ↦ finiteLevelKummerLeft τ S (isUnit_prime_pow_numberField (F := F) p k)
        (prime_pow_notMem_ideal_of_notMem S hSp k) ((sUnitModPowEquivModPowTower S p k).symm b))
    rw [hex]
    refine ⟨fun ⟨a, ha⟩ ↦ ⟨sUnitModPowEquivModPowTower S p k a, ?_⟩,
      fun ⟨b, hb⟩ ↦ ⟨(sUnitModPowEquivModPowTower S p k).symm b, hb⟩⟩
    dsimp only
    rwa [AddEquiv.symm_apply_apply]
  hg k := by
    have hgapp : ((selmerTowerG τ S p hSp).app (op k)).hom =
        toModuleCatHom (finiteLevelKummerRight τ S p k hSp) :=
      mkModuleTowerHom_app_hom
        (F := (unramifiedKummerTower τ S p).cochainComplexTower.homology 1)
        (G := tateModuleTower p (Additive (ClassGroup (S.integer F)))) _ _ k
    rw [hgapp]
    exact (finiteLevelKummer_shortExact τ S p k hSp).2.2

/-- Every level of the finite-level Kummer tower `H¹_cont(G_{F, S}, μ_{p^k})` is finite when `S`
is finite and no prime outside `S` divides `p`. -/
theorem finite_contCohomologyOne_unramifiedKummer (p : ℕ) [Fact p.Prime] (k : ℕ) (hS : S.Finite)
    (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal) :
    Finite (contCohomology ℤ (GaloisGroupUnramifiedOutside τ S)
      (UnramifiedKummerCoeff τ S (p ^ k)) 1) := by
  have := neZero_prime_pow_ck p k
  have : Finite (selmerGroup (R := 𝓞 F) (K := F) (S := S) (n := p ^ k)) :=
    IsDedekindDomain.finite_selmerGroup_of_numberField F S (p ^ k) hS
  exact Finite.of_equiv _
    (contCohomologyOneUnramifiedKummerEquivSelmer τ S
      (isUnit_prime_pow_numberField (F := F) p k)
      (prime_pow_notMem_ideal_of_notMem S hSp k)).symm.toEquiv

end FiniteLevelSelmerTower

/-! ## Section 2: Continuous Kummer Exact Sequence and Isomorphism -/

section ContinuousKummerSequence

variable {F : Type} [Field F] [NumberField F]
  (τ : ∀ v : HeightOneSpectrum (𝓞 F),
    SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
  (S : Set (HeightOneSpectrum (𝓞 F)))

/-- The `p`-adic Tate module of the `S`-class group `ClassGroup (S.integer F)` vanishes. -/
theorem subsingleton_tateModule_classGroup_sInteger (p : ℕ) [Fact p.Prime] :
    Subsingleton (TauCeti.TateModule p (Additive (ClassGroup (S.integer F)))) := by
  have : Finite (ClassGroup (S.integer F)) :=
    IsDedekindDomain.finite_integer_classGroup F S
  exact subsingleton_tateModule_of_finite p (Additive (ClassGroup (S.integer F)))

private lemma finite_unramifiedKummerCoeff (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Finite (UnramifiedKummerCoeff τ S (p ^ k)) := by
  have := neZero_prime_pow_ck p k
  have : Finite (rootsOfUnity (p ^ k) (SeparableClosure F)) := inferInstance
  exact Subtype.finite

private lemma unramifiedKummerTower_isMittagLeffler (p : ℕ) [Fact p.Prime] :
    (unramifiedKummerTower τ S p).toModuleTower.IsMittagLeffler := by
  have (k : ℕ) : Finite ((unramifiedKummerTower τ S p).toModuleTower.obj (op k)) :=
    finite_unramifiedKummerCoeff τ S p k
  exact isMittagLeffler_of_finite _

private lemma finite_contCohomologyZero_unramifiedKummer (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Finite (contCohomology ℤ (GaloisGroupUnramifiedOutside τ S)
      (UnramifiedKummerCoeff τ S (p ^ k)) 0) := by
  have : Finite (UnramifiedKummerCoeff τ S (p ^ k)) :=
    finite_unramifiedKummerCoeff τ S p k
  have : Finite (ContCohomology.H0 (GaloisGroupUnramifiedOutside τ S)
      (UnramifiedKummerCoeff τ S (p ^ k))) := Subtype.finite
  exact Finite.of_equiv _
    (contCohomologyZeroEquiv (GaloisGroupUnramifiedOutside τ S)
      (UnramifiedKummerCoeff τ S (p ^ k))).symm.toEquiv

/-- **Jannsen's Milnor isomorphism in degree `1` for `ℤ_p(1)` over `G_{F, S}`**:
since each `H⁰_cont(G_{F, S}, μ_{p^k})` is finite, `lim¹ H⁰ = 0` and
`H¹_cont(G_{F, S}, ℤ_p(1)) ≃+ lim_k H¹_cont(G_{F, S}, μ_{p^k})`. -/
def contCohomologyOneUnramifiedPadicTateOneEquivLim (p : ℕ) [Fact p.Prime] :
    limContCohomology (unramifiedKummerTower τ S p) 1 ≃+
      ((unramifiedKummerTower τ S p).cochainComplexTower.homology 1).lim := by
  have (k : ℕ) : Finite (((unramifiedKummerTower τ S p).cochainComplexTower.homology 0).obj
      (op k)) := finite_contCohomologyZero_unramifiedKummer τ S p k
  exact jannsenMilnorAddEquivOfIsML (unramifiedKummerTower τ S p)
    (unramifiedKummerTower_isMittagLeffler τ S p) 0 (isMittagLeffler_of_finite _)

private lemma module_finite_sUnits (hS : S.Finite) :
    Module.Finite ℤ (Additive (S.integer F)ˣ) := by
  have : Finite S := hS.to_subtype
  have : Group.FG (S.unit F) := Set.unit_fg_of_units S F
  have hfg : Group.FG (S.integer F)ˣ :=
    Group.fg_of_surjective (f := (S.unitEquivUnitsInteger F).toMonoidHom)
      (S.unitEquivUnitsInteger F).surjective
  rw [Module.Finite.iff_addGroup_fg]
  obtain ⟨s, hs_top, hs_fin⟩ := Group.fg_iff.1 hfg
  refine AddGroup.fg_iff.2 ⟨Additive.ofMul '' s, ?_, hs_fin.image _⟩
  rw [eq_top_iff]
  intro x _
  have hx : x.toMul ∈ Subgroup.closure s := by rw [hs_top]; trivial
  have hmem : ∀ g ∈ Subgroup.closure s,
      Additive.ofMul g ∈ AddSubgroup.closure (Additive.ofMul '' s) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem y hy => exact AddSubgroup.subset_closure ⟨y, hy, rfl⟩
    | one => exact AddSubgroup.zero_mem _
    | mul _ _ _ _ ih1 ih2 => exact AddSubgroup.add_mem _ ih1 ih2
    | inv _ _ ih => exact AddSubgroup.neg_mem _ ih
  simpa only [ofMul_toMul] using hmem x.toMul hx

/-- **Continuous Kummer short exact sequence** for `R = S.integer F`:
`0 → Additive Rˣ ⊗[ℤ] ℤ_[p] → H¹_cont(G_{F, S}, ℤ_p(1)) → T_p(ClassGroup R) → 0`. -/
theorem continuousKummerSUnitsShortExact (p : ℕ) [Fact p.Prime] (hS : S.Finite)
    (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal) :
    ∃ (ι : Additive (S.integer F)ˣ ⊗[ℤ] ℤ_[p] →+
        limContCohomology (unramifiedKummerTower τ S p) 1)
      (π : limContCohomology (unramifiedKummerTower τ S p) 1 →+
        TauCeti.TateModule p (Additive (ClassGroup (S.integer F)))),
      Function.Injective ι ∧ Function.Exact ι π ∧ Function.Surjective π := by
  have : Module.Finite ℤ (Additive (S.integer F)ˣ) := module_finite_sUnits S hS
  have hML : (modPowTower p (Additive (S.integer F)ˣ)).IsMittagLeffler :=
    ModuleTower.isMittagLeffler_of_surjective _ fun k x ↦ by
      rw [modPowTower_transition]
      induction x using Submodule.Quotient.induction_on with
      | H m => exact ⟨Submodule.Quotient.mk m, rfl⟩
  exact shortExact_transport
    (f := (ModuleTower.limMap (selmerShortExactTower τ S p hSp).f).toAddMonoidHom)
    (g := (ModuleTower.limMap (selmerShortExactTower τ S p hSp).g).toAddMonoidHom)
    ((selmerShortExactTower τ S p hSp).limShortExact_of_isMittagLeffler hML)
    (fgPadicTensorEquivLim p (Additive (S.integer F)ˣ))
    (contCohomologyOneUnramifiedPadicTateOneEquivLim τ S p)
    (tateModuleTowerLimEquiv p (Additive (ClassGroup (S.integer F))))

/-- **Continuous Kummer isomorphism** for `R = S.integer F`:
since `T_p(ClassGroup R) = 0`, the continuous Kummer sequence yields
`Additive Rˣ ⊗[ℤ] ℤ_[p] ≃+ H¹_cont(G_{F, S}, ℤ_p(1))`. -/
def continuousKummerSUnitsEquiv (p : ℕ) [Fact p.Prime] (hS : S.Finite)
    (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal) :
    Additive (S.integer F)ˣ ⊗[ℤ] ℤ_[p] ≃+
      limContCohomology (unramifiedKummerTower τ S p) 1 :=
  let h := continuousKummerSUnitsShortExact τ S p hS hSp
  let ι := Classical.choose h
  let _π := Classical.choose (Classical.choose_spec h)
  have ⟨hinj, hex, _⟩ := Classical.choose_spec (Classical.choose_spec h)
  have : Subsingleton (TauCeti.TateModule p (Additive (ClassGroup (S.integer F)))) :=
    subsingleton_tateModule_classGroup_sInteger S p
  AddEquiv.ofBijective ι ⟨hinj, fun y ↦ (hex y).1 (Subsingleton.elim _ _)⟩

end ContinuousKummerSequence

end PaperLib.NumberTheory.JannsenCohomology

end
