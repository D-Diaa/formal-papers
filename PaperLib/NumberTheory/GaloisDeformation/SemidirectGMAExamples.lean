module

public import PaperLib.NumberTheory.CrystallineGMASelmerFitting.SemidirectGMAWitness
public import PaperLib.NumberTheory.CrystallineGMASelmerFitting.PuritySelmerBounds
public import PaperLib.NumberTheory.CrystallineGMASelmerFitting.CrystallineSelmerBounds
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.SetTheory.Cardinal.Finite
import PaperLib.RingTheory.RegularLocalRing.PowerSeries

/-!
# Arithmetic Examples for Semidirect Block GMAs and Selmer-Fitting Bounds

This module collects concrete arithmetic instantiations of the semidirect upper-triangular block
GMA `UpperTriGroup R χ` from
`PaperLib.NumberTheory.CrystallineGMASelmerFitting.SemidirectGMAWitness` together with the
multi-place ordinary, crystalline, DVR Fitting-ideal, and Iwasawa characteristic-ideal theorems,
strictly under standard Lean axioms:

* `herbrandRibet_modular_gma_selmer_nonvanishing`,
  `herbrandRibet_mod_five_weight_two_selmer_nonvanishing`: mod-`p` Herbrand–Ribet GMA Selmer
  non-vanishing and rank lower bounds.
* `padicInt_mod_pow_gma_selmer_card_and_fitting`: exact order `p^m` and DVR Fitting-ideal bound
  over `ℤ_[p] ⧸ (p^m)`.
* `padicPowerSeries_iwasawa_charIdeal_le_square`: one-variable Iwasawa `ℤ_[p]⟦X⟧` divisibility
  proving `char_Λ(X_S) ≤ ((X - p)^2)` and `Fitt₀^Λ(X_S) ≤ ((X - p)^2)`.
* `multiPlace_ordinary_gma_selmer_purity_and_fitting`,
  `multiPlace_crystalline_gma_selmer_and_blochKato`: multi-place ordinary purity, DVR Fitting,
  exact-category crystalline Selmer, and Bloch–Kato comparison triple instantiations.
-/

namespace PaperLib.NumberTheory.GaloisDeformation

open _root_.NumberTheory _root_.NumberTheory.CrystallineGMASelmerFitting
open PaperLib.NumberTheory.CrystallineGMASelmerFitting
open _root_.GaloisDeformation IsLocalRing PowerSeries

section Examples

private noncomputable def upperTriSelmerDualEquiv.{u} (Q : Type u) [CommRing Q]
    {H : Type u} [Group H] (χ : H →* Qˣ) :
    Q ≃ₗ[Q]
      (selmerModule (UpperTriGroup.upperTriLoc Q χ)
        (UpperTriGroup.upperTriSelmerStructure Q χ) →ₗ[Q] Q) :=
  let eSel := UpperTriGroup.upperTriSelmerEquiv (R := Q) (χ := χ)
  { toFun := fun q ↦
      { toFun := fun s ↦ q * eSel.symm s
        map_add' := fun _ _ ↦ by rw [map_add, mul_add]
        map_smul' := fun r s ↦ by rw [map_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul]; ring }
    invFun := fun ψ ↦ ψ (eSel 1)
    left_inv := fun q ↦ by change q * eSel.symm (eSel 1) = q; rw [eSel.symm_apply_apply, mul_one]
    right_inv := fun ψ ↦ by
      ext s
      have hs : s = eSel.symm s • eSel 1 := by
        rw [← map_smul, smul_eq_mul, mul_one, eSel.apply_symm_apply]
      change ψ (eSel 1) * eSel.symm s = ψ s
      conv_rhs => rw [hs, map_smul, smul_eq_mul]
      rw [mul_comm]
    map_add' := fun q₁ q₂ ↦ by ext s; exact add_mul q₁ q₂ (eSel.symm s)
    map_smul' := fun r q ↦ by ext s; exact mul_assoc r q (eSel.symm s) }

/-- **Herbrand–Ribet Modular GMA Instantiation (General Odd Prime and Weight)**:
for any prime `p` and weight `k` with `ω^{k-1} ≠ 1` on `I_p = (ZMod p)ˣ` (i.e. `∃ u, u^(k-1) ≠ 1`),
the 2-dimensional block GMA over `𝔽_p = ZMod p` congruent to `1 ⊕ ω^{k-1}` and locally split on
`I_p` yields a nonzero Selmer module with `1 ≤ dim_{𝔽_p} H¹_f`. -/
public theorem herbrandRibet_modular_gma_selmer_nonvanishing (p : ℕ) [Fact p.Prime] (k : ℕ)
    (hχ : ∃ u : (ZMod p)ˣ, u ^ (k - 1) ≠ 1) :
    let χ : (ZMod p)ˣ →* (ZMod p)ˣ :=
      { toFun := fun u ↦ u ^ (k - 1)
        map_one' := one_pow _
        map_mul' := fun _ _ ↦ mul_pow _ _ _ }
    selmerModule (UpperTriGroup.upperTriLoc (ZMod p) χ)
        (UpperTriGroup.upperTriSelmerStructure (ZMod p) χ) ≠ ⊥ ∧
      1 ≤ Module.finrank (ZMod p)
        (selmerModule (UpperTriGroup.upperTriLoc (ZMod p) χ)
          (UpperTriGroup.upperTriSelmerStructure (ZMod p) χ)) := by
  intro χ
  obtain ⟨u₀, hu₀⟩ := hχ
  have hunit : IsUnit ((χ u₀ : ZMod p) - 1) := by
    refine IsUnit.mk0 _ fun h0 ↦ hu₀ ?_
    apply Units.ext
    exact sub_eq_zero.mp h0
  have hsurj := UpperTriGroup.monoidAlgebraLift_surjective (R := ZMod p) (χ := χ) u₀ hunit
  let e := UpperTriGroup.upperTriSelmerEquiv (R := ZMod p) (χ := χ)
  have _ : FiniteDimensional (ZMod p)
      (selmerModule (UpperTriGroup.upperTriLoc (ZMod p) χ)
        (UpperTriGroup.upperTriSelmerStructure (ZMod p) χ)) :=
    Module.Finite.equiv e
  have _ : Nontrivial
      ((⊤ : Submodule (ZMod p) (ZMod p)) ⧸
        (⊥ : Submodule (ZMod p) (⊤ : Submodule (ZMod p) (ZMod p)))) := by
    rw [Submodule.Quotient.nontrivial_iff]
    intro htop
    have h1 : (⟨1, trivial⟩ : (⊤ : Submodule (ZMod p) (ZMod p))) ∈
        (⊥ : Submodule (ZMod p) (⊤ : Submodule (ZMod p) (ZMod p))) :=
      htop ▸ Submodule.mem_top
    exact one_ne_zero (congrArg Subtype.val ((Submodule.mem_bot (ZMod p)).mp h1))
  have hne : selmerModule (UpperTriGroup.upperTriLoc (ZMod p) χ)
      (UpperTriGroup.upperTriSelmerStructure (ZMod p) χ) ≠ ⊥ :=
    selmerModule_ne_bot_of_gma_nontrivial (k := ZMod p) (I := (⊥ : Ideal (ZMod p)))
      Function.injective_id (UpperTriGroup.reducibilityIdeal_top_bot (ZMod p))
      (fun r hr ↦ (Submodule.mem_bot (ZMod p)).mp hr) (UpperTriGroup.gmaRep (χ := χ))
      hsurj (UpperTriGroup.upperTriLoc (ZMod p) χ)
      (UpperTriGroup.upperTriSelmerStructure (ZMod p) χ)
      (⊥ : Submodule (ZMod p) (⊤ : Submodule (ZMod p) (ZMod p)))
      (fun φ _ v ↦ UpperTriGroup.gmaCocycleClass_mem_upperTriSelmerStructure (χ := χ) φ v)
  have hge := finrank_selmerModule_ge_of_gma (k := ZMod p) (I := (⊥ : Ideal (ZMod p)))
    Function.injective_id (UpperTriGroup.reducibilityIdeal_top_bot (ZMod p))
    (fun r hr ↦ (Submodule.mem_bot (ZMod p)).mp hr) (UpperTriGroup.gmaRep (χ := χ))
    (UpperTriGroup.upperTriLoc (ZMod p) χ) (UpperTriGroup.upperTriSelmerStructure (ZMod p) χ)
    hsurj (UpperTriGroup.gmaCocycleClass_mem_upperTriSelmerStructure (χ := χ))
  have hBdim : Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (ZMod p)) = 1 := by
    rw [finrank_top, Module.finrank_self]
  rw [hBdim] at hge
  exact ⟨hne, hge⟩

/-- Concrete Herbrand–Ribet instantiation at `p = 5`, weight `k = 2`. -/
public theorem herbrandRibet_mod_five_weight_two_selmer_nonvanishing :
    let χ : (ZMod 5)ˣ →* (ZMod 5)ˣ := MonoidHom.id (ZMod 5)ˣ
    selmerModule (UpperTriGroup.upperTriLoc (ZMod 5) χ)
        (UpperTriGroup.upperTriSelmerStructure (ZMod 5) χ) ≠ ⊥ ∧
      1 ≤ Module.finrank (ZMod 5)
        (selmerModule (UpperTriGroup.upperTriLoc (ZMod 5) χ)
          (UpperTriGroup.upperTriSelmerStructure (ZMod 5) χ)) := by
  have h2 : ∃ u : (ZMod 5)ˣ, u ^ (2 - 1) ≠ 1 :=
    ⟨Units.mkOfMulEqOne (2 : ZMod 5) (3 : ZMod 5) rfl, fun h ↦
      (by decide : (2 : ZMod 5) ≠ 1) (by simpa using congrArg Units.val h)⟩
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hres := herbrandRibet_modular_gma_selmer_nonvanishing 5 2 h2
  have hχ : ({ toFun := fun u : (ZMod 5)ˣ ↦ u ^ (2 - 1)
               map_one' := one_pow _
               map_mul' := fun _ _ ↦ mul_pow _ _ _ } : (ZMod 5)ˣ →* (ZMod 5)ˣ) =
      MonoidHom.id (ZMod 5)ˣ := MonoidHom.ext fun _ ↦ by simp
  dsimp only at hres ⊢
  rwa [hχ] at hres

private lemma isUnit_two_padicInt {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    IsUnit (2 : ℤ_[p]) := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_ofNat]
  intro h0
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
  have hp_prime : p.Prime := Fact.out
  have hle := Nat.le_of_dvd (by decide) hdvd
  have hge := hp_prime.two_le
  omega

private lemma isUnit_two_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : IsUnit (2 : ZMod p) := by
  refine IsUnit.mk0 _ fun h0 ↦ hp ?_
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
  exact ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left (Fact.out : p.Prime).ne_one

private lemma isUnit_two_padicInt_quot {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (m : ℕ) :
    IsUnit (2 : ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ m}) := by
  simpa [map_ofNat] using (isUnit_two_padicInt (p := p) hp).map
    (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ m}))

private lemma isUnit_neg_two_of_isUnit_two {R : Type*} [CommRing R] (h2 : IsUnit (2 : R)) :
    IsUnit ((-1 : R) - 1) := by
  have heq : (-1 : R) - 1 = -(2 : R) := by ring
  rw [heq]; exact h2.neg

private lemma padicInt_quot_card_and_finite {p : ℕ} [Fact p.Prime] (m : ℕ) :
    Nat.card (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ m}) = p ^ m ∧
      Finite (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ m}) := by
  have hsurj : Function.Surjective (PadicInt.toZModPow m : ℤ_[p] →+* ZMod (p ^ m)) :=
    fun y ↦ ⟨(y.val : ℤ_[p]), by simp⟩
  let eZMod : (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ m}) ≃+* ZMod (p ^ m) :=
    (Ideal.quotEquivOfEq (PadicInt.ker_toZModPow m).symm).trans
      (RingHom.quotientKerEquivOfSurjective hsurj)
  have _ : NeZero (p ^ m) := ⟨pow_ne_zero m (Fact.out : p.Prime).ne_zero⟩
  exact ⟨by rw [Nat.card_congr eZMod.toEquiv, Nat.card_zmod],
    Finite.of_equiv (ZMod (p ^ m)) eZMod.symm.toEquiv⟩

private lemma finite_upperTri_firstCohomology {R H : Type*} [CommRing R] [Group H]
    [Finite R] [Finite H] (χ : H →* Rˣ) :
    Finite (FirstCohomology (UpperTriGroup R χ)
      (BlockGMAAdjoint
        (blockGMADiagLeftRep (S := R) Function.injective_id
          (UpperTriGroup.reducibilityIdeal_top_bot R)
          (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (UpperTriGroup.gmaRep (χ := χ)))
        (blockGMADiagRightRep (S := R) Function.injective_id
          (UpperTriGroup.reducibilityIdeal_top_bot R)
          (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (UpperTriGroup.gmaRep (χ := χ))) R)) := by
  have _ : Finite (UpperTriGroup R χ) := Finite.of_equiv (R × H)
    { toFun := fun p ↦ ⟨p.1, p.2⟩, invFun := fun g ↦ (g.upper, g.diag),
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  have _ : Finite (BlockGMAAdjoint
      (blockGMADiagLeftRep (S := R) Function.injective_id
        (UpperTriGroup.reducibilityIdeal_top_bot R)
        (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (UpperTriGroup.gmaRep (χ := χ)))
      (blockGMADiagRightRep (S := R) Function.injective_id
        (UpperTriGroup.reducibilityIdeal_top_bot R)
        (fun _ hr ↦ (Submodule.mem_bot R).mp hr) (UpperTriGroup.gmaRep (χ := χ))) R) :=
    Finite.of_equiv (Matrix (Fin 1) (Fin 1) R)
      { toFun := BlockGMAAdjoint.ofMatrix, invFun := BlockGMAAdjoint.toMatrix,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  exact Finite.of_surjective (firstCohomologyMk _ _) firstCohomologyMk_surjective

/-- **Higher-Power Mod-`p^m` Selmer System with Exact Order `p^m` and Fitting Bound**:
for any odd prime `p` and any `m : ℕ`, over `Q = ℤ_[p] ⧸ (p^m)`, the concrete two-place
cohomological Selmer system attached to `UpperTriGroup Q χ_sign` satisfies:
(1) `Nat.card Sel_S = p ^ m` (exact order `p^m`),
(2) `Sel_S^* = Hom_Q(Sel_S, Q)` is finite over `ℤ_[p]` with
    `TauCeti.fittingIdeal ℤ_[p] (Sel_S →ₗ[Q] Q) 0 ≤ Ideal.span {p ^ m}`, and
(3) when `0 < m`, `Nontrivial Sel_S`. -/
public theorem padicInt_mod_pow_gma_selmer_card_and_fitting
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (m : ℕ) :
    let Q := ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ m}
    let χ : ℤˣ →* Qˣ := Units.map (Int.castRingHom Q).toMonoidHom
    let Sel := selmerModule (UpperTriGroup.upperTriLoc Q χ)
      (UpperTriGroup.upperTriSelmerStructure Q χ)
    Nat.card Sel = p ^ m ∧
      (∃ (_ : Module.Finite ℤ_[p] (Sel →ₗ[Q] Q)),
        TauCeti.fittingIdeal ℤ_[p] (Sel →ₗ[Q] Q) 0 ≤ Ideal.span {(p : ℤ_[p]) ^ m}) ∧
      (0 < m → Nontrivial Sel) := by
  intro Q χ Sel
  have hu : IsUnit ((χ (-1 : ℤˣ) : Q) - 1) := by
    simpa [χ] using isUnit_neg_two_of_isUnit_two (isUnit_two_padicInt_quot (p := p) hp m)
  let e : Q ≃ₗ[Q] Sel := UpperTriGroup.upperTriSelmerEquiv (R := Q) (χ := χ)
  let eDual : Q ≃ₗ[Q] (Sel →ₗ[Q] Q) := upperTriSelmerDualEquiv Q χ
  obtain ⟨hcardQ, hFinQ⟩ := padicInt_quot_card_and_finite (p := p) m
  have hcardSel : Nat.card Sel = p ^ m := by rw [← Nat.card_congr e.toEquiv, hcardQ]
  have _ : Finite Sel := Finite.of_equiv Q e.toEquiv
  have hFinDual : Module.Finite ℤ_[p] (Sel →ₗ[Q] Q) :=
    Module.Finite.of_surjective (eDual.toLinearMap.restrictScalars ℤ_[p]) eDual.surjective
  have hfit : TauCeti.fittingIdeal ℤ_[p] (Sel →ₗ[Q] Q) 0 ≤
      Ideal.span {(p : ℤ_[p]) ^ m} := by
    have hsurj_gma := UpperTriGroup.monoidAlgebraLift_surjective (R := Q) (χ := χ) (-1 : ℤˣ) hu
    exact fittingIdeal_zero_le_pow_of_gma (O := ℤ_[p]) (PadicInt.irreducible_p (p := p)) m
      Function.injective_id (UpperTriGroup.reducibilityIdeal_top_bot Q)
      (fun r hr ↦ (Submodule.mem_bot Q).mp hr) (UpperTriGroup.gmaRep (χ := χ)) hsurj_gma
      (UpperTriGroup.upperTriLoc Q χ) (UpperTriGroup.upperTriSelmerStructure Q χ)
      (UpperTriGroup.gmaCocycleClass_mem_upperTriSelmerStructure (χ := χ))
      (⊤ : Submodule Q Q).subtype (fun q ↦ ⟨⟨q, trivial⟩, rfl⟩)
      (LinearMap.id : (Sel →ₗ[Q] Q) →ₗ[ℤ_[p]] (Sel →ₗ[Q] Q)) Function.surjective_id
  refine ⟨hcardSel, ⟨hFinDual, hfit⟩, fun hm ↦ ?_⟩
  exact Finite.one_lt_card_iff_nontrivial.mp <|
    hcardSel ▸ one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.ne_of_gt hm)

/-- Helper: over any UFD `Λ`, for any `f ≠ 0` and any height-one prime `𝔭`, there is an
explicit `Λ_𝔭`-linear surjection from `LocalizedModule 𝔭.primeCompl (Λ ⧸ (f))` onto
`Λ_𝔭 ⧸ 𝔪_𝔭 ^ ord_𝔭(f)`. -/
private lemma exists_localizedModule_quotient_surjection
    {Λ : Type*} [CommRing Λ] [IsDomain Λ] [UniqueFactorizationMonoid Λ]
    {f : Λ} (hf : f ≠ 0) (𝔭 : PrimeSpectrum Λ) (h𝔭 : 𝔭.asIdeal.height = 1) :
    let O := Localization.AtPrime 𝔭.asIdeal
    let m := (TauCeti.Iwasawa.heightOneOrder 𝔭.asIdeal f).toNat
    ∃ e : LocalizedModule 𝔭.asIdeal.primeCompl (Λ ⧸ Ideal.span {f}) →ₗ[O]
        (O ⧸ maximalIdeal O ^ m),
      Function.Surjective e := by
  intro O m
  have _ : IsDiscreteValuationRing O := by
    have hprin : 𝔭.asIdeal.IsPrincipal := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one h𝔭
    obtain ⟨p, hp_span0⟩ := hprin
    have hp_span : 𝔭.asIdeal = Ideal.span {p} := hp_span0
    have hne_bot : 𝔭.asIdeal ≠ ⊥ := fun h0 ↦ by simp [h0] at h𝔭
    have hp0 : p ≠ 0 := fun h0 ↦ hne_bot (by rw [hp_span, h0, Ideal.span_singleton_zero])
    have hp_prime : Prime p := (Ideal.span_singleton_prime hp0).mp (hp_span ▸ 𝔭.isPrime)
    let ϖ : O := algebraMap Λ O p
    have hinj : Function.Injective (algebraMap Λ O) :=
      IsLocalization.injective O 𝔭.asIdeal.primeCompl_le_nonZeroDivisors
    have hmax : maximalIdeal O = Ideal.span {ϖ} := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal (I := 𝔭.asIdeal),
        congrArg (Ideal.map (algebraMap Λ O)) hp_span, Ideal.map_span, Set.image_singleton]
    have hϖ0 : ϖ ≠ 0 := fun h0 ↦ hp0 (hinj (h0.trans (map_zero _).symm))
    have hϖ_irr : Irreducible ϖ :=
      IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal ϖ hϖ0 hmax
    refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨ϖ, hϖ_irr, ?_⟩
    intro x hx
    obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq 𝔭.asIdeal.primeCompl x
    have hr0 : r ≠ 0 := fun h0 ↦ hx (by simp [h0, IsLocalization.mk'_zero])
    obtain ⟨n, a, hpa, rfl⟩ := WfDvdMonoid.max_power_factor hr0 hp_prime.irreducible
    have ha_compl : a ∈ 𝔭.asIdeal.primeCompl := fun haP ↦ by
      rw [hp_span] at haP
      exact hpa (Ideal.mem_span_singleton.mp haP)
    have hua : IsUnit (algebraMap Λ O a) := IsLocalization.map_units O ⟨a, ha_compl⟩
    have hus : IsUnit (algebraMap Λ O (s : Λ)) := IsLocalization.map_units O s
    refine ⟨n, hua.unit * hus.unit⁻¹, ?_⟩
    apply mul_left_cancel₀ hus.ne_zero
    calc
      algebraMap Λ O (s : Λ) * (ϖ ^ n * ((hua.unit * hus.unit⁻¹ : Oˣ) : O))
          = ϖ ^ n * algebraMap Λ O a *
              (((hus.unit : Oˣ) : O) * ((hus.unit⁻¹ : Oˣ) : O)) := by
            simp only [Units.val_mul, IsUnit.unit_spec]
            ring
      _ = algebraMap Λ O (p ^ n * a) := by
            rw [Units.mul_inv, mul_one, map_mul, map_pow]
      _ = algebraMap Λ O (s : Λ) * IsLocalization.mk' O (p ^ n * a) s :=
            (IsLocalization.mk'_spec' O (p ^ n * a) s).symm
  let S := 𝔭.asIdeal.primeCompl
  let Q := O ⧸ maximalIdeal O ^ m
  let mkQ : O →+* Q := Ideal.Quotient.mk (maximalIdeal O ^ m)
  have hne_top : TauCeti.Iwasawa.heightOneOrder 𝔭.asIdeal f ≠ ⊤ := by
    rw [ne_eq, TauCeti.Iwasawa.heightOneOrder_eq_top_iff 𝔭.asIdeal]; exact hf
  have hm_mem : algebraMap Λ O f ∈ maximalIdeal O ^ m := by
    rw [← TauCeti.Iwasawa.le_heightOneOrder_iff, ENat.natCast_toNat hne_top]
  let φ : (Λ ⧸ Ideal.span {f}) →+* Q :=
    Ideal.Quotient.lift (Ideal.span {f}) (mkQ.comp (algebraMap Λ O)) fun a ha ↦ by
      obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp ha
      change mkQ (algebraMap Λ O (f * k)) = 0
      rw [map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ hm_mem
  have hφ_smul (a : Λ) (x : Λ ⧸ Ideal.span {f}) :
      φ (a • x) = mkQ (algebraMap Λ O a) * φ x := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    change φ (Ideal.Quotient.mk _ (a * b)) = _
    simp only [φ, Ideal.Quotient.lift_mk, RingHom.comp_apply, map_mul]
  have hφ_smulS (s : S) (x : Λ ⧸ Ideal.span {f}) :
      φ (s • x) = mkQ (algebraMap Λ O s) * φ x := by
    rw [Submonoid.smul_def, hφ_smul]
  let invO (s : S) : O := ↑(IsLocalization.map_units O s).unit⁻¹
  have hinv_mul (s : S) : invO s * algebraMap Λ O s = 1 :=
    (IsLocalization.map_units O s).val_inv_mul
  have hinv_prod (s₁ s₂ : S) : invO (s₁ * s₂) = invO s₁ * invO s₂ := by
    apply (IsLocalization.map_units O (s₁ * s₂)).mul_right_cancel
    rw [hinv_mul]; symm
    calc invO s₁ * invO s₂ * algebraMap Λ O (s₁ * s₂ : S)
        = (invO s₁ * algebraMap Λ O s₁) * (invO s₂ * algebraMap Λ O s₂) := by
          rw [Submonoid.coe_mul, map_mul]; ring
      _ = 1 := by rw [hinv_mul, hinv_mul, one_mul]
  have hmk_eq (a : Λ) (s : S) : Localization.mk a s = algebraMap Λ O a * invO s := by
    apply (IsLocalization.map_units O s).mul_right_cancel
    rw [mul_assoc, hinv_mul, mul_one, Localization.mk_eq_mk', mul_comm]
    exact IsLocalization.mk'_spec' O a s
  have cancel (s : S) : mkQ (invO s) * mkQ (algebraMap Λ O s) = 1 := by
    rw [← map_mul, hinv_mul, map_one]
  let toFun : LocalizedModule S (Λ ⧸ Ideal.span {f}) → Q :=
    fun z ↦ z.liftOn (fun p ↦ mkQ (invO p.2) * φ p.1) fun p₁ p₂ h ↦ by
      obtain ⟨u, hu⟩ := h
      have hφu := congrArg φ hu
      simp only [hφ_smulS] at hφu
      calc mkQ (invO p₁.2) * φ p₁.1
          = (mkQ (invO u) * mkQ (algebraMap Λ O u)) * (mkQ (invO p₂.2) * mkQ (algebraMap Λ O p₂.2))
              * (mkQ (invO p₁.2) * φ p₁.1) := by rw [cancel u, cancel p₂.2, one_mul, one_mul]
        _ = mkQ (invO u) * mkQ (invO p₁.2) * mkQ (invO p₂.2) *
              (mkQ (algebraMap Λ O u) * (mkQ (algebraMap Λ O p₂.2) * φ p₁.1)) := by ring
        _ = mkQ (invO u) * mkQ (invO p₁.2) * mkQ (invO p₂.2) *
              (mkQ (algebraMap Λ O u) * (mkQ (algebraMap Λ O p₁.2) * φ p₂.1)) := by rw [hφu]
        _ = (mkQ (invO u) * mkQ (algebraMap Λ O u)) * (mkQ (invO p₁.2) * mkQ (algebraMap Λ O p₁.2))
              * (mkQ (invO p₂.2) * φ p₂.1) := by ring
        _ = mkQ (invO p₂.2) * φ p₂.1 := by rw [cancel u, cancel p₁.2, one_mul, one_mul]
  let e : LocalizedModule S (Λ ⧸ Ideal.span {f}) →ₗ[O] Q :=
    { toFun := toFun
      map_add' := fun z₁ z₂ ↦ by
        induction z₁ using LocalizedModule.induction_on with | h x₁ s₁ =>
        induction z₂ using LocalizedModule.induction_on with | h x₂ s₂ =>
        rw [LocalizedModule.mk_add_mk]
        change mkQ (invO (s₁ * s₂)) * φ (s₂ • x₁ + s₁ • x₂) =
          mkQ (invO s₁) * φ x₁ + mkQ (invO s₂) * φ x₂
        rw [hinv_prod, map_mul, map_add, hφ_smulS, hφ_smulS]
        calc mkQ (invO s₁) * mkQ (invO s₂) *
              (mkQ (algebraMap Λ O s₂) * φ x₁ + mkQ (algebraMap Λ O s₁) * φ x₂)
            = mkQ (invO s₁) * (mkQ (invO s₂) * mkQ (algebraMap Λ O s₂)) * φ x₁ +
                mkQ (invO s₂) * (mkQ (invO s₁) * mkQ (algebraMap Λ O s₁)) * φ x₂ := by ring
          _ = mkQ (invO s₁) * φ x₁ + mkQ (invO s₂) * φ x₂ := by
              rw [cancel s₁, cancel s₂, mul_one, mul_one]
      map_smul' := fun r z ↦ by
        induction r using Localization.induction_on with | H rs =>
        obtain ⟨a, t⟩ := rs
        induction z using LocalizedModule.induction_on with | h x s =>
        rw [LocalizedModule.mk_smul_mk, RingHom.id_apply]
        change mkQ (invO (t * s)) * φ (a • x) =
          mkQ (Localization.mk a t) * (mkQ (invO s) * φ x)
        rw [hinv_prod, hmk_eq, map_mul, map_mul, hφ_smul]; ring }
  refine ⟨e, fun y ↦ ?_⟩
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  induction z using Localization.induction_on with | H rs =>
  obtain ⟨a, s⟩ := rs
  refine ⟨LocalizedModule.mk (Ideal.Quotient.mk (Ideal.span {f}) a) s, ?_⟩
  change mkQ (invO s) * mkQ (algebraMap Λ O a) = mkQ (Localization.mk a s)
  rw [hmk_eq, map_mul, mul_comm]

private lemma exists_upperTri_heightOne_gma_data
    (O : Type) [CommRing O] [IsLocalRing O] (m : ℕ) (h2O : IsUnit (2 : O))
    {Xloc : Type} [AddCommGroup Xloc] [Module O Xloc]
    (eLoc : Xloc →ₗ[O] (O ⧸ maximalIdeal O ^ m)) (heLoc : Function.Surjective eLoc) :
    let Q := O ⧸ maximalIdeal O ^ m
    ∃ (R K G : Type) (_ : CommRing R) (_ : CommRing K) (_ : Algebra R K)
      (_ : Algebra R Q) (_ : Group G)
      (d₁ d₂ : Type) (_ : Fintype d₁) (_ : Fintype d₂)
      (_ : DecidableEq d₁) (_ : DecidableEq d₂) (_ : Nonempty d₁) (_ : Nonempty d₂)
      (B C : Submodule R K) (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K))
      (hinj : Function.Injective (algebraMap R K))
      (I : Ideal R) (hI : reducibilityIdeal B C ≤ I) (hIQ : ∀ r ∈ I, algebraMap R Q r = 0)
      (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
      (_ : Function.Surjective
        (MonoidAlgebra.lift R (blockGMA d₁ d₂ B C hBC) G
          ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ)))
      (V : Type) (Hloc : V → Type)
      (_ : ∀ v, AddCommMonoid (Hloc v)) (_ : ∀ v, Module Q (Hloc v))
      (loc : ∀ v : V,
        FirstCohomology G
          (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIQ ρ)
            (blockGMADiagRightRep hinj hI hIQ ρ) Q) →ₗ[Q] Hloc v)
      (F : LinearSelmerStructure Q Hloc)
      (_ : ∀ (φ : B →ₗ[R] Q) (v : V),
        loc v (gmaCocycleClass Q hinj hI hIQ ρ φ) ∈ F.localCond v)
      (π : B →ₗ[R] Q) (_ : Function.Surjective π)
      (p : Xloc →ₗ[O] (selmerModule loc F →ₗ[Q] Q)),
      Function.Surjective p := by
  intro Q
  let χ : ℤˣ →* Qˣ := Units.map (Int.castRingHom Q).toMonoidHom
  have h2Q : IsUnit (2 : Q) := by
    simpa [map_ofNat] using h2O.map (Ideal.Quotient.mk (maximalIdeal O ^ m))
  have hu : IsUnit ((χ (-1 : ℤˣ) : Q) - 1) := by
    simpa [χ] using isUnit_neg_two_of_isUnit_two h2Q
  let eDual := upperTriSelmerDualEquiv Q χ
  let pMap : Xloc →ₗ[O]
      (selmerModule (UpperTriGroup.upperTriLoc Q χ)
        (UpperTriGroup.upperTriSelmerStructure Q χ) →ₗ[Q] Q) :=
    (eDual.toLinearMap.restrictScalars O).comp eLoc
  have hpSurj : Function.Surjective pMap := eDual.surjective.comp heLoc
  exact ⟨Q, Q, UpperTriGroup Q χ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Fin 1, Fin 1, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, (⊤ : Submodule Q Q), (⊥ : Submodule Q Q),
    UpperTriGroup.hBC_top_bot Q, Function.injective_id, (⊥ : Ideal Q),
    UpperTriGroup.reducibilityIdeal_top_bot Q, fun r hr ↦ (Submodule.mem_bot Q).mp hr,
    UpperTriGroup.gmaRep (χ := χ),
    UpperTriGroup.monoidAlgebraLift_surjective (R := Q) (χ := χ) (-1 : ℤˣ) hu,
    UpperTriGroup.UpperTriPlace, UpperTriGroup.upperTriHloc Q χ, inferInstance, inferInstance,
    UpperTriGroup.upperTriLoc Q χ, UpperTriGroup.upperTriSelmerStructure Q χ,
    UpperTriGroup.gmaCocycleClass_mem_upperTriSelmerStructure (χ := χ),
    (⊤ : Submodule Q Q).subtype, fun q ↦ ⟨⟨q, trivial⟩, rfl⟩, pMap, hpSurj⟩

/-- **1-Variable Iwasawa `Λ = ℤ_[p]⟦X⟧` Characteristic-Ideal Divisibility Example**:
for any odd prime `p`, on `Λ = ℤ_[p]⟦X⟧` with `L_Eis = (X - C p)^2` and
`X_S = Λ ⧸ Ideal.span {L_Eis}`, instantiating `charIdeal_le_span_of_heightOne_gma_data`
with the concrete two-place GMA `UpperTriGroup Q_𝔭 χ_sign` at every height-one prime `𝔭 | L_Eis`
proves `Nontrivial X_S`, `char_Λ(X_S) ≤ ((X - p)^2)`, and `Fitt₀^Λ(X_S) ≤ ((X - p)^2)`. -/
public theorem padicPowerSeries_iwasawa_charIdeal_le_square (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    let L_Eis : ℤ_[p]⟦X⟧ := (PowerSeries.X - PowerSeries.C (p : ℤ_[p])) ^ 2
    let X_S := ℤ_[p]⟦X⟧ ⧸ Ideal.span {L_Eis}
    Nontrivial X_S ∧
      TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ X_S ≤ Ideal.span {L_Eis} ∧
      TauCeti.fittingIdeal ℤ_[p]⟦X⟧ X_S 0 ≤ Ideal.span {L_Eis} := by
  intro L_Eis X_S
  have _ : UniqueFactorizationMonoid ℤ_[p]⟦X⟧ :=
    PowerSeries.uniqueFactorizationMonoid_of_isRegularLocalRing ℤ_[p]
  have hL_ne : L_Eis ≠ 0 := by
    intro h0
    have hc2 := congrArg (PowerSeries.coeff 2) h0
    have hexp : L_Eis = PowerSeries.X ^ 2 - 2 * PowerSeries.C (p : ℤ_[p]) * PowerSeries.X +
        PowerSeries.C ((p : ℤ_[p]) ^ 2) := by simp only [L_Eis, map_pow]; ring
    rw [hexp, map_add, map_sub, map_zero] at hc2
    have h1 : PowerSeries.coeff 2 (PowerSeries.X ^ 2 : ℤ_[p]⟦X⟧) = 1 := by
      simp [PowerSeries.coeff_X_pow]
    have h2 : PowerSeries.coeff 2 (2 * PowerSeries.C (p : ℤ_[p]) * PowerSeries.X : ℤ_[p]⟦X⟧) =
      0 := by
      have : (2 * PowerSeries.C (p : ℤ_[p]) * PowerSeries.X : ℤ_[p]⟦X⟧) =
          PowerSeries.C (2 * (p : ℤ_[p])) * PowerSeries.X := by rw [map_mul, map_ofNat]
      rw [this, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C]; simp
    have h3 : PowerSeries.coeff 2 (PowerSeries.C ((p : ℤ_[p]) ^ 2) : ℤ_[p]⟦X⟧) = 0 := by
      rw [PowerSeries.coeff_C]; simp
    rw [h1, h2, h3, sub_zero, add_zero] at hc2; exact one_ne_zero hc2
  have hnt : Nontrivial X_S := by
    rw [Submodule.Quotient.nontrivial_iff]; intro htop
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top (x := (1 : ℤ_[p]⟦X⟧)))
    have hc0 := congrArg PowerSeries.constantCoeff hg
    simp only [L_Eis, map_mul, map_pow, map_sub, PowerSeries.constantCoeff_X,
      PowerSeries.constantCoeff_C, zero_sub, neg_sq, map_one] at hc0
    exact PadicInt.irreducible_p.not_isUnit
      (IsUnit.of_mul_eq_one ((p : ℤ_[p]) * PowerSeries.constantCoeff g)
        (by linear_combination -hc0))
  have htor : Module.IsTorsion ℤ_[p]⟦X⟧ X_S := fun x ↦ by
    refine ⟨⟨L_Eis, mem_nonZeroDivisors_of_ne_zero hL_ne⟩, ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨a, rfl⟩)
  refine ⟨hnt, charIdeal_le_span_of_heightOne_gma_data.{0} htor hL_ne fun 𝔭 h𝔭 _ ↦ ?_⟩
  have h2O : IsUnit (2 : Localization.AtPrime 𝔭.asIdeal) := by
    have h2Λ : IsUnit (2 : ℤ_[p]⟦X⟧) := by
      simpa [map_ofNat] using (isUnit_two_padicInt (p := p) hp).map (PowerSeries.C (R := ℤ_[p]))
    simpa [map_ofNat] using h2Λ.map (algebraMap ℤ_[p]⟦X⟧ (Localization.AtPrime 𝔭.asIdeal))
  obtain ⟨eLoc, heLoc⟩ := exists_localizedModule_quotient_surjection hL_ne 𝔭 h𝔭
  exact exists_upperTri_heightOne_gma_data (Localization.AtPrime 𝔭.asIdeal)
    (TauCeti.Iwasawa.heightOneOrder 𝔭.asIdeal L_Eis).toNat h2O eLoc heLoc

private lemma upperTri_tameQRatioDisjoint {S : Type*} [CommRing S] (h2S : IsUnit (2 : S))
    (φ : (⊤ : Submodule S S) →ₗ[S] S) {χ : ℤˣ →* Sˣ}
    (ι : Multiplicative (ZMod 3) →*
      UpperTriGroup S χ × UpperTriGroup (ZMod 3) (MonoidHom.id (ZMod 3)ˣ))
    (hι : ∀ m, ι m = (1, ⟨Multiplicative.toAdd m, 1⟩)) :
    TameQRatioDisjoint (S := S) Function.injective_id (UpperTriGroup.reducibilityIdeal_top_bot S)
      (fun _ hr ↦ (Submodule.mem_bot S).mp hr) (UpperTriGroup.gmaRep (χ := χ))
      (MonoidHom.fst (UpperTriGroup S χ) (UpperTriGroup (ZMod 3) (MonoidHom.id (ZMod 3)ˣ)))
      ι φ := by
  rw [tameQRatioDisjoint_iff]
  let Φ : UpperTriGroup S χ × UpperTriGroup (ZMod 3) (MonoidHom.id (ZMod 3)ˣ) :=
    (1, ⟨0, (-1 : (ZMod 3)ˣ)⟩)
  let t : Multiplicative (ZMod 3) → S := fun m ↦
    if Multiplicative.toAdd m = 0 then 0 else if Multiplicative.toAdd m = 1 then 1 else -1
  let σ : Multiplicative (ZMod 3) := Multiplicative.ofAdd (1 : ZMod 3)
  let σ' : Multiplicative (ZMod 3) := Multiplicative.ofAdd (-1 : ZMod 3)
  have htσ : t σ = 1 := by
    have h10 : (1 : ZMod 3) ≠ 0 := by decide
    simp [t, σ, h10]
  have htσ' : t σ' = -1 := by
    have hm1 : (-1 : ZMod 3) ≠ 1 := by decide
    simp [t, σ', hm1]
  refine ⟨Φ, (-1 : S), t, 0, σ, σ', fun τ ↦ by rw [hι τ]; simp, fun τ ↦ by rw [hι τ]; simp,
    fun τ ↦ by
      rw [hι τ]
      change (gmaCocycle (S := S) Function.injective_id (UpperTriGroup.reducibilityIdeal_top_bot S)
        (fun _ hr ↦ (Submodule.mem_bot S).mp hr) (UpperTriGroup.gmaRep (χ := χ)) φ 1).toMatrix = _
      rw [(isOneCocycle_gmaCocycle Function.injective_id (UpperTriGroup.reducibilityIdeal_top_bot S)
        (fun _ hr ↦ (Submodule.mem_bot S).mp hr) (UpperTriGroup.gmaRep (χ := χ)) φ).map_one,
        smul_zero]
      rfl,
    ?_, by rw [htσ, htσ', mul_one], fun x y hxy ↦ by simpa [htσ] using hxy, ?_⟩
  · rw [hι σ, hι σ']
    refine Prod.ext (by simp [Φ]) (UpperTriGroup.ext ?_ ?_)
    · change (0 * (1 : ZMod 3) + (1 : ZMod 3)) * (((-1 : (ZMod 3)ˣ)⁻¹ : (ZMod 3)ˣ) : ZMod 3) +
        -(0 * (((-1 : (ZMod 3)ˣ)⁻¹ : (ZMod 3)ˣ) : ZMod 3)) = (-1 : ZMod 3)
      simp
    · change (-1 : (ZMod 3)ˣ) * 1 * (-1 : (ZMod 3)ˣ)⁻¹ = 1; simp
  · rw [injective_iff_map_eq_zero]; intro X hX
    apply BlockGMAAdjoint.ext; ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
    have hfst1 : MonoidHom.fst (UpperTriGroup S χ)
        (UpperTriGroup (ZMod 3) (MonoidHom.id (ZMod 3)ˣ)) Φ = 1 := rfl
    have hij := congrArg (fun Z : BlockGMAAdjoint _ _ S ↦ Z.toMatrix 0 0) hX
    simp only [frobTwistedIntertwiner_def, hfst1, map_one, inv_one, Units.val_one,
      BlockGMAAdjoint.toMatrix_sub, BlockGMAAdjoint.toMatrix_smul, BlockGMAAdjoint.toMatrix_zero,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, matMulLeft_apply, matMulRight_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply_eq, one_mul,
      smul_eq_mul] at hij
    have h2x : (2 : S) * X.toMatrix 0 0 = 0 := by
      calc (2 : S) * X.toMatrix 0 0 = X.toMatrix 0 0 - (-1 : S) * X.toMatrix 0 0 := by ring
        _ = 0 := hij
    simpa [mul_zero] using h2S.mul_left_cancel (h2x.trans (mul_zero (2 : S)).symm)

private lemma upperTri_diagHom_neg_one_smul_sub_bijective {S : Type*} [CommRing S]
    (h2S : IsUnit (2 : S))
    (F : OrdinaryFiltration S (UpperTriGroup S (Units.map (Int.castRingHom S).toMonoidHom))
      (PullbackAction
        (MonoidHom.id (UpperTriGroup S (Units.map (Int.castRingHom S).toMonoidHom)))
        (BlockGMAAdjoint
          (blockGMADiagLeftRep (S := S) Function.injective_id
            (UpperTriGroup.reducibilityIdeal_top_bot S)
            (fun _ hr ↦ (Submodule.mem_bot S).mp hr)
            (UpperTriGroup.gmaRep (χ := Units.map (Int.castRingHom S).toMonoidHom)))
          (blockGMADiagRightRep (S := S) Function.injective_id
            (UpperTriGroup.reducibilityIdeal_top_bot S)
            (fun _ hr ↦ (Submodule.mem_bot S).mp hr)
            (UpperTriGroup.gmaRep (χ := Units.map (Int.castRingHom S).toMonoidHom))) S))) :
    Function.Bijective (fun q : OrdinaryQuotient F ↦
      UpperTriGroup.diagHom (R := S) (χ := Units.map (Int.castRingHom S).toMonoidHom)
        (-1 : ℤˣ) • q - q) := by
  let χ : ℤˣ →* Sˣ := Units.map (Int.castRingHom S).toMonoidHom
  let τ : UpperTriGroup S χ := UpperTriGroup.diagHom (R := S) (χ := χ) (-1 : ℤˣ)
  have hD : (blockGMADiagRightRep (S := S) Function.injective_id
      (UpperTriGroup.reducibilityIdeal_top_bot S) (fun _ hr ↦ (Submodule.mem_bot S).mp hr)
      (UpperTriGroup.gmaRep (χ := χ)) τ : Matrix (Fin 1) (Fin 1) S) 0 0 = -1 := by
    simpa [τ, χ] using UpperTriGroup.diagRightRep_apply (R := S) (χ := χ) τ
  have hDinv : ((↑(blockGMADiagRightRep (S := S) Function.injective_id
      (UpperTriGroup.reducibilityIdeal_top_bot S) (fun _ hr ↦ (Submodule.mem_bot S).mp hr)
      (UpperTriGroup.gmaRep (χ := χ)) τ)⁻¹ : Matrix (Fin 1) (Fin 1) S)) 0 0 = -1 := by
    have hm := congrArg (fun Z : Matrix (Fin 1) (Fin 1) S ↦ Z 0 0)
      (Units.mul_inv (blockGMADiagRightRep (S := S) Function.injective_id
        (UpperTriGroup.reducibilityIdeal_top_bot S) (fun _ hr ↦ (Submodule.mem_bot S).mp hr)
        (UpperTriGroup.gmaRep (χ := χ)) τ))
    simp only [Matrix.mul_apply, Matrix.one_apply_eq, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, hD, neg_one_mul] at hm
    exact neg_eq_iff_eq_neg.mp hm
  have hτ_act : ∀ v : PullbackAction (MonoidHom.id (UpperTriGroup S χ))
      (BlockGMAAdjoint
        (blockGMADiagLeftRep (S := S) Function.injective_id
          (UpperTriGroup.reducibilityIdeal_top_bot S)
          (fun _ hr ↦ (Submodule.mem_bot S).mp hr) (UpperTriGroup.gmaRep (χ := χ)))
        (blockGMADiagRightRep (S := S) Function.injective_id
          (UpperTriGroup.reducibilityIdeal_top_bot S)
          (fun _ hr ↦ (Submodule.mem_bot S).mp hr) (UpperTriGroup.gmaRep (χ := χ))) S),
      τ • v = (-1 : S) • v := fun v ↦ by
    apply PullbackAction.ext; apply BlockGMAAdjoint.ext; ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
    rw [PullbackAction.val_smul_group, BlockGMAAdjoint.toMatrix_smul_group,
      PullbackAction.val_smul, BlockGMAAdjoint.toMatrix_smul]
    simp only [MonoidHom.id_apply, matMulLeft_apply, matMulRight_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.smul_apply,
      UpperTriGroup.diagLeftRep_apply, hDinv, one_mul, smul_eq_mul]
  obtain ⟨u, hu⟩ := h2S.neg
  have hformula : ∀ q : OrdinaryQuotient F, τ • q - q = (u : S) • q := fun q ↦ by
    obtain ⟨v, rfl⟩ := F.toQuotient_surjective q
    rw [← F.toQuotient_smul, hτ_act v, map_smul, neg_one_smul, hu,
      show -(2 : S) = (-1 : S) + (-1 : S) by ring, add_smul, neg_one_smul, sub_eq_add_neg]
  refine Function.bijective_iff_has_inverse.mpr ⟨fun q ↦ (↑u⁻¹ : S) • q, fun q ↦ ?_, fun q ↦ ?_⟩
  · change (↑u⁻¹ : S) • (τ • q - q) = q; rw [hformula, ← mul_smul, Units.inv_mul, one_smul]
  · change τ • ((↑u⁻¹ : S) • q) - (↑u⁻¹ : S) • q = q
    rw [hformula, ← mul_smul, Units.mul_inv, one_smul]

/-- **Multi-Place Ordinary Purity & DVR Fitting Example**: for any odd prime `p`
and `m : ℕ`, with nonempty unramified (`I_ur = ℤˣ`), tame (`I_tame = Multiplicative (ZMod 3)`,
`q = -1 ≠ 1`), and `p`-adic (`I_p = ℤˣ`, `filPlus = ⊥`, nontrivial `OrdinaryQuotient`) places,
`UpperTriGroup` satisfies `TameQRatioDisjoint` and instantiates
`ribet_bellaicheChenevier_ordinary_selmer_rank_ge` and
`skinnerUrban_dvr_fitting_and_card_lower_bound`. -/
public theorem multiPlace_ordinary_gma_selmer_purity_and_fitting (p : ℕ) [Fact p.Prime]
    (hp : p ≠ 2) (m : ℕ) :
    let χF : ℤˣ →* (ZMod p)ˣ := Units.map (Int.castRingHom (ZMod p)).toMonoidHom
    let ρF := UpperTriGroup.gmaRep (R := ZMod p) (χ := χF)
    let δF : Unit → UpperTriGroup (ZMod p) χF →* UpperTriGroup (ZMod p) χF :=
      fun _ ↦ MonoidHom.id _
    let ιF : Unit → ℤˣ →* UpperTriGroup (ZMod p) χF :=
      fun _ ↦ UpperTriGroup.diagHom (R := ZMod p) (χ := χF)
    let DtameF := UpperTriGroup (ZMod p) χF × UpperTriGroup (ZMod 3) (MonoidHom.id (ZMod 3)ˣ)
    let δ_tameF : Unit → DtameF →* UpperTriGroup (ZMod p) χF := fun _ ↦ MonoidHom.fst _ _
    let ι_tameF : Unit → Multiplicative (ZMod 3) →* DtameF := fun _ ↦
      { toFun := fun x ↦ (1, ⟨Multiplicative.toAdd x, 1⟩)
        map_one' := rfl
        map_mul' := fun _ _ ↦ Prod.ext (mul_one 1).symm
          (UpperTriGroup.ext (by change _ = _ * 1 + _; rw [mul_one]; exact toAdd_mul _ _)
            (mul_one 1).symm) }
    let FF : ∀ v : Unit, OrdinaryFiltration (ZMod p) (UpperTriGroup (ZMod p) χF)
        (PullbackAction (δF v)
          (BlockGMAAdjoint
            (blockGMADiagLeftRep (S := ZMod p) Function.injective_id
              (UpperTriGroup.reducibilityIdeal_top_bot (ZMod p))
              (fun _ hr ↦ (Submodule.mem_bot (ZMod p)).mp hr) ρF)
            (blockGMADiagRightRep (S := ZMod p) Function.injective_id
              (UpperTriGroup.reducibilityIdeal_top_bot (ZMod p))
              (fun _ hr ↦ (Submodule.mem_bot (ZMod p)).mp hr) ρF) (ZMod p))) :=
      fun _ ↦ { filPlus := ⊥, smul_mem' := fun _ _ hv ↦
        (Submodule.mem_bot (ZMod p)).mpr (by rw [(Submodule.mem_bot (ZMod p)).mp hv, smul_zero]) }
    let SelF := selmerModule
      (gmaMultiPlaceLoc (S := ZMod p) Function.injective_id
        (UpperTriGroup.reducibilityIdeal_top_bot (ZMod p))
        (fun _ hr ↦ (Submodule.mem_bot (ZMod p)).mp hr) ρF (ZMod p) δF δ_tameF δF)
      (gmaOrdinarySelmerStructure (S := ZMod p) Function.injective_id
        (UpperTriGroup.reducibilityIdeal_top_bot (ZMod p))
        (fun _ hr ↦ (Submodule.mem_bot (ZMod p)).mp hr) ρF (ZMod p) δF ιF δ_tameF ι_tameF δF ιF FF)
    let Q := ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ m}
    let χQ : ℤˣ →* Qˣ := Units.map (Int.castRingHom Q).toMonoidHom
    let ρQ := UpperTriGroup.gmaRep (R := Q) (χ := χQ)
    let δQ : Unit → UpperTriGroup Q χQ →* UpperTriGroup Q χQ := fun _ ↦ MonoidHom.id _
    let ιQ : Unit → ℤˣ →* UpperTriGroup Q χQ := fun _ ↦ UpperTriGroup.diagHom (R := Q) (χ := χQ)
    let DtameQ := UpperTriGroup Q χQ × UpperTriGroup (ZMod 3) (MonoidHom.id (ZMod 3)ˣ)
    let δ_tameQ : Unit → DtameQ →* UpperTriGroup Q χQ := fun _ ↦ MonoidHom.fst _ _
    let ι_tameQ : Unit → Multiplicative (ZMod 3) →* DtameQ := fun _ ↦
      { toFun := fun x ↦ (1, ⟨Multiplicative.toAdd x, 1⟩)
        map_one' := rfl
        map_mul' := fun _ _ ↦ Prod.ext (mul_one 1).symm
          (UpperTriGroup.ext (by change _ = _ * 1 + _; rw [mul_one]; exact toAdd_mul _ _)
            (mul_one 1).symm) }
    let FQ : ∀ v : Unit, OrdinaryFiltration Q (UpperTriGroup Q χQ)
        (PullbackAction (δQ v)
          (BlockGMAAdjoint
            (blockGMADiagLeftRep (S := Q) Function.injective_id
              (UpperTriGroup.reducibilityIdeal_top_bot Q)
              (fun _ hr ↦ (Submodule.mem_bot Q).mp hr) ρQ)
            (blockGMADiagRightRep (S := Q) Function.injective_id
              (UpperTriGroup.reducibilityIdeal_top_bot Q)
              (fun _ hr ↦ (Submodule.mem_bot Q).mp hr) ρQ) Q)) :=
      fun _ ↦ { filPlus := ⊥, smul_mem' := fun _ _ hv ↦
        (Submodule.mem_bot Q).mpr (by rw [(Submodule.mem_bot Q).mp hv, smul_zero]) }
    let SelQ := selmerModule
      (gmaMultiPlaceLoc (S := Q) Function.injective_id
        (UpperTriGroup.reducibilityIdeal_top_bot Q)
        (fun _ hr ↦ (Submodule.mem_bot Q).mp hr) ρQ Q δQ δ_tameQ δQ)
      (gmaOrdinarySelmerStructure (S := Q) Function.injective_id
        (UpperTriGroup.reducibilityIdeal_top_bot Q)
        (fun _ hr ↦ (Submodule.mem_bot Q).mp hr) ρQ Q δQ ιQ δ_tameQ ι_tameQ δQ ιQ FQ)
    (∀ φ : (⊤ : Submodule (ZMod p) (ZMod p)) →ₗ[ZMod p] ZMod p,
        TameQRatioDisjoint (S := ZMod p) Function.injective_id
          (UpperTriGroup.reducibilityIdeal_top_bot (ZMod p))
          (fun _ hr ↦ (Submodule.mem_bot (ZMod p)).mp hr) ρF (δ_tameF ()) (ι_tameF ()) φ) ∧
      Nontrivial (OrdinaryQuotient (FF ())) ∧
      SelF ≠ ⊥ ∧ 1 ≤ Module.finrank (ZMod p) SelF ∧
      ∃ _ : Module.Finite ℤ_[p] (SelQ →ₗ[Q] Q),
        TauCeti.fittingIdeal ℤ_[p] (SelQ →ₗ[Q] Q) 0 ≤ Ideal.span {(p : ℤ_[p]) ^ m} ∧
          p ^ m ≤ Nat.card SelQ := by
  intro χF ρF δF ιF DtameF δ_tameF ι_tameF FF SelF Q χQ ρQ δQ ιQ DtameQ δ_tameQ ι_tameQ FQ SelQ
  have h2F := isUnit_two_zmod (p := p) hp
  have huF : IsUnit ((χF (-1 : ℤˣ) : ZMod p) - 1) := by
    simpa [χF] using isUnit_neg_two_of_isUnit_two h2F
  have hsurjF := UpperTriGroup.monoidAlgebraLift_surjective (R := ZMod p) (χ := χF) (-1 : ℤˣ) huF
  have htameF := fun (_ : Unit) (φ : (⊤ : Submodule (ZMod p) (ZMod p)) →ₗ[ZMod p] ZMod p) ↦
    upperTri_tameQRatioDisjoint h2F φ (ι_tameF ()) fun _ ↦ rfl
  have hntFF : Nontrivial (OrdinaryQuotient (FF ())) := by
    refine ⟨⟨(FF ()).toQuotient (PullbackAction.of (BlockGMAAdjoint.ofMatrix 1)), 0, fun h0 ↦ ?_⟩⟩
    rw [OrdinaryFiltration.toQuotient_eq_zero_iff] at h0
    exact one_ne_zero (congrArg (fun z ↦ z.val.toMatrix 0 0) ((Submodule.mem_bot (ZMod p)).mp h0))
  have _ := finite_upperTri_firstCohomology (R := ZMod p) χF
  have _ : FiniteDimensional (ZMod p) SelF := Module.Finite.of_finite
  have hrankF := ribet_bellaicheChenevier_ordinary_selmer_rank_ge (k := ZMod p)
    Function.injective_id (UpperTriGroup.reducibilityIdeal_top_bot (ZMod p))
    (fun _ hr ↦ (Submodule.mem_bot (ZMod p)).mp hr) ρF hsurjF
    (⊥ : Submodule (ZMod p) (⊤ : Submodule (ZMod p) (ZMod p)))
    δF ιF δ_tameF ι_tameF δF ιF FF
    (fun _ σ i j ↦ UpperTriGroup.upperRight_diagHom_eq_zero (R := ZMod p) (χ := χF) σ i j)
    htameF (fun v _ ↦ Or.inr ⟨(-1 : ℤˣ), fun σ ↦ mul_comm _ σ,
      upperTri_diagHom_neg_one_smul_sub_bijective h2F (FF v)⟩)
  have h1le : 1 ≤ Module.finrank (ZMod p) SelF := by
    have hqdim : Module.finrank (ZMod p)
        ((⊤ : Submodule (ZMod p) (ZMod p)) ⧸
          (⊥ : Submodule (ZMod p) (⊤ : Submodule (ZMod p) (ZMod p)))) = 1 := by
      rw [(Submodule.quotEquivOfEqBot _ rfl).finrank_eq, finrank_top, Module.finrank_self]
    exact le_trans (le_of_eq hqdim.symm) hrankF
  have hneF : SelF ≠ ⊥ := fun hbot ↦ by
    have h0 : Module.finrank (ZMod p) SelF = 0 := by rw [hbot]; exact finrank_bot (ZMod p) _
    omega
  have h2Q := isUnit_two_padicInt_quot (p := p) hp m
  have huQ : IsUnit ((χQ (-1 : ℤˣ) : Q) - 1) := by
    simpa [χQ] using isUnit_neg_two_of_isUnit_two h2Q
  have hsurjQ := UpperTriGroup.monoidAlgebraLift_surjective (R := Q) (χ := χQ) (-1 : ℤˣ) huQ
  obtain ⟨hcardQ, hFinQ⟩ := padicInt_quot_card_and_finite (p := p) m
  have _ := finite_upperTri_firstCohomology (R := Q) χQ
  have _ : Finite SelQ := Subtype.finite
  have _ : Finite (SelQ →ₗ[Q] Q) :=
    Finite.of_injective (fun f : SelQ →ₗ[Q] Q ↦ (f : SelQ → Q)) DFunLike.coe_injective
  have hFinDualQ : Module.Finite ℤ_[p] (SelQ →ₗ[Q] Q) := Module.Finite.of_finite
  have hsu := skinnerUrban_dvr_fitting_and_card_lower_bound (O := ℤ_[p])
    (PadicInt.irreducible_p (p := p)) m Function.injective_id
    (UpperTriGroup.reducibilityIdeal_top_bot Q)
    (fun _ hr ↦ (Submodule.mem_bot Q).mp hr) ρQ hsurjQ δQ ιQ δ_tameQ ι_tameQ δQ ιQ FQ
    (fun _ σ i j ↦ UpperTriGroup.upperRight_diagHom_eq_zero (R := Q) (χ := χQ) σ i j)
    (fun _ φ ↦ upperTri_tameQRatioDisjoint h2Q φ (ι_tameQ ()) fun _ ↦ rfl)
    (fun v _ ↦ Or.inr ⟨(-1 : ℤˣ), fun σ ↦ mul_comm _ σ,
      upperTri_diagHom_neg_one_smul_sub_bijective h2Q (FQ v)⟩)
    (⊤ : Submodule Q Q).subtype (fun q ↦ ⟨⟨q, trivial⟩, rfl⟩)
    (LinearMap.id : (SelQ →ₗ[Q] Q) →ₗ[ℤ_[p]] (SelQ →ₗ[Q] Q)) Function.surjective_id
  exact ⟨htameF (), hntFF, hneF, h1le, hFinDualQ, hsu.1, hcardQ ▸ hsu.2 inferInstance⟩

/-- **Multi-Place Crystalline Selmer & Bloch–Kato Triple Example**: for any odd
prime `p`, with nonempty `V_ur = Unit` (`I_ur = ℤˣ`), `V_p = Unit`, non-universal closed exact
category `C_p = trivialOnSubgroupRepCategory` on `UpperTriGroup (ZMod p × ZMod p) χ2` for
`H = ker(δ_p) ≅ ZMod p`, and genuinely nontrivial `PadicHodge.BlochKatoComparisonTriple`
(`Nontrivial H1cris`, `T.h1f ≠ ⊤`, `c ≠ 0`), instantiates
`ribet_bellaicheChenevier_crystalline_selmer_nonvanishing`,
`ribet_bellaicheChenevier_crystalline_selmer_rank_ge`, and
`categorySelmerH1_to_blochKatoComparisonTriple`. -/
public theorem multiPlace_crystalline_gma_selmer_and_blochKato (p : ℕ) [Fact p.Prime]
    (hp : p ≠ 2) :
    let χ : ℤˣ →* (ZMod p)ˣ := Units.map (Int.castRingHom (ZMod p)).toMonoidHom
    let G := UpperTriGroup (ZMod p) χ
    let ρ := UpperTriGroup.gmaRep (R := ZMod p) (χ := χ)
    let χ2 : ℤˣ →* (ZMod p × ZMod p)ˣ :=
      Units.map (RingHom.prod (Int.castRingHom (ZMod p)) (Int.castRingHom (ZMod p))).toMonoidHom
    let Dp := UpperTriGroup (ZMod p × ZMod p) χ2
    let δ_p : Unit → Dp →* G := fun _ ↦
      { toFun := fun g ↦ ⟨g.upper.1, g.diag⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    let H : Subgroup Dp := (δ_p ()).ker
    let C_p : Unit → ExactRepCategory.{0} (ZMod p) Dp :=
      fun _ ↦ trivialOnSubgroupRepCategory.{0} (ZMod p) Dp H
    let δ_ur : Unit → G →* G := fun _ ↦ MonoidHom.id G
    let ι_ur : Unit → ℤˣ →* G := fun _ ↦ UpperTriGroup.diagHom (R := ZMod p) (χ := χ)
    ∃ (h₁ : ∀ v : Unit, (C_p v).mem (MatrixRepSpace (blockGMADiagLeftRep (S := ZMod p)
        Function.injective_id (UpperTriGroup.reducibilityIdeal_top_bot (ZMod p))
        (fun _ hr ↦ (Submodule.mem_bot (ZMod p)).mp hr) (ρ.comp (δ_p v)))))
      (h₂ : ∀ v : Unit, (C_p v).mem (MatrixRepSpace (blockGMADiagRightRep (S := ZMod p)
        Function.injective_id (UpperTriGroup.reducibilityIdeal_top_bot (ZMod p))
        (fun _ hr ↦ (Submodule.mem_bot (ZMod p)).mp hr) (ρ.comp (δ_p v))))),
      let Sel := selmerModule
        (gmaCrystallineLoc (k := ZMod p) Function.injective_id
          (UpperTriGroup.reducibilityIdeal_top_bot (ZMod p))
          (fun _ hr ↦ (Submodule.mem_bot (ZMod p)).mp hr) ρ δ_ur δ_p)
        (gmaCrystallineSelmerStructure (k := ZMod p) Function.injective_id
          (UpperTriGroup.reducibilityIdeal_top_bot (ZMod p))
          (fun _ hr ↦ (Submodule.mem_bot (ZMod p)).mp hr) ρ δ_ur ι_ur δ_p C_p h₁ h₂)
      Sel ≠ ⊥ ∧ 1 ≤ Module.finrank (ZMod p) Sel ∧
        ∃ (H1cris : Type) (_ : AddCommMonoid H1cris) (_ : Module (ZMod p) H1cris)
          (T : PadicHodge.BlochKatoComparisonTriple (ZMod p)
            (FirstCohomology Dp (BlockGMAAdjoint
              (blockGMADiagLeftRep (S := ZMod p) Function.injective_id
                (UpperTriGroup.reducibilityIdeal_top_bot (ZMod p))
                (fun _ hr ↦ (Submodule.mem_bot (ZMod p)).mp hr) (ρ.comp (δ_p ())))
              (blockGMADiagRightRep (S := ZMod p) Function.injective_id
                (UpperTriGroup.reducibilityIdeal_top_bot (ZMod p))
                (fun _ hr ↦ (Submodule.mem_bot (ZMod p)).mp hr) (ρ.comp (δ_p ()))) (ZMod p)))
            H1cris H1cris (fun _ : Unit ↦ H1cris)),
          let c := gmaCocycleClass (S := ZMod p) (ZMod p) Function.injective_id
            (UpperTriGroup.reducibilityIdeal_top_bot (ZMod p))
            (fun _ hr ↦ (Submodule.mem_bot (ZMod p)).mp hr) (ρ.comp (δ_p ()))
            (⊤ : Submodule (ZMod p) (ZMod p)).subtype
          Nontrivial H1cris ∧ T.h1f ≠ ⊤ ∧ c ≠ 0 ∧ c ∈ T.h1f ∧ c ∈ T.h1g := by
  intro χ G ρ χ2 Dp δ_p H C_p δ_ur ι_ur
  have huF : IsUnit ((χ (-1 : ℤˣ) : ZMod p) - 1) := by
    simpa [χ] using isUnit_neg_two_of_isUnit_two (isUnit_two_zmod (p := p) hp)
  have hsurj := UpperTriGroup.monoidAlgebraLift_surjective (R := ZMod p) (χ := χ) (-1 : ℤˣ) huF
  have hI := UpperTriGroup.reducibilityIdeal_top_bot (ZMod p)
  have hIk : ∀ r ∈ (⊥ : Ideal (ZMod p)), algebraMap (ZMod p) (ZMod p) r = 0 :=
    fun r hr ↦ (Submodule.mem_bot (ZMod p)).mp hr
  let ρL := blockGMADiagLeftRep (S := ZMod p) Function.injective_id hI hIk (ρ.comp (δ_p ()))
  let ρR := blockGMADiagRightRep (S := ZMod p) Function.injective_id hI hIk (ρ.comp (δ_p ()))
  have hLcomp : ∀ d : Dp, (ρL d : Matrix (Fin 1) (Fin 1) (ZMod p)) 0 0 = 1 := fun d ↦ by
    rw [coe_blockGMADiagLeftRep]
    simpa [ρ] using UpperTriGroup.diagLeftRep_apply (R := ZMod p) (χ := χ) (δ_p () d)
  have hRcomp : ∀ d : Dp, (ρR d : Matrix (Fin 1) (Fin 1) (ZMod p)) 0 0 = (χ d.diag : ZMod p) :=
    fun d ↦ by
      rw [coe_blockGMADiagRightRep]
      have h := UpperTriGroup.diagRightRep_apply (R := ZMod p) (χ := χ) (δ_p () d)
      rw [coe_blockGMADiagRightRep] at h
      exact h
  have hL1 : ∀ d : Dp, ρL d = 1 := fun d ↦ by
    apply Units.ext; ext i j; rw [Fin.eq_zero i, Fin.eq_zero j, hLcomp d]; rfl
  have hR1 : ∀ d : Dp, d.diag = 1 → ρR d = 1 := fun d hd ↦ by
    apply Units.ext; ext i j; rw [Fin.eq_zero i, Fin.eq_zero j, hRcomp d, hd, map_one]; rfl
  have hRinv : ∀ d : Dp, (↑(ρR d)⁻¹ : Matrix (Fin 1) (Fin 1) (ZMod p)) 0 0 =
    (χ d.diag⁻¹ : ZMod p) :=
    fun d ↦ by
      have hm := congrArg (fun Z : Matrix (Fin 1) (Fin 1) (ZMod p) ↦ Z 0 0) (Units.inv_mul (ρR d))
      simp only [Matrix.mul_apply, Matrix.one_apply_eq, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, hRcomp d] at hm
      have hmul : (χ d.diag : ZMod p) * (χ d.diag⁻¹ : ZMod p) = 1 := by
        rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
      calc _ = _ * ((χ d.diag : ZMod p) * (χ d.diag⁻¹ : ZMod p)) := by rw [hmul, mul_one]
        _ = (_ * (χ d.diag : ZMod p)) * (χ d.diag⁻¹ : ZMod p) := by ring
        _ = (χ d.diag⁻¹ : ZMod p) := by rw [hm, one_mul]
  have h₁ : ∀ v : Unit, (C_p v).mem (MatrixRepSpace (blockGMADiagLeftRep (S := ZMod p)
      Function.injective_id hI hIk (ρ.comp (δ_p v)))) := fun _ ↦ by
    rw [trivialOnSubgroupRepCategory_mem_iff]; intro h x
    apply MatrixRepSpace.ext; rw [MatrixRepSpace.val_smul_group, hL1 h.1]; exact Matrix.one_mulVec _
  have h₂ : ∀ v : Unit, (C_p v).mem (MatrixRepSpace (blockGMADiagRightRep (S := ZMod p)
      Function.injective_id hI hIk (ρ.comp (δ_p v)))) := fun _ ↦ by
    rw [trivialOnSubgroupRepCategory_mem_iff]; intro h x
    apply MatrixRepSpace.ext; rw [MatrixRepSpace.val_smul_group,
      hR1 h.1 (congrArg UpperTriGroup.diag h.2)]; exact Matrix.one_mulVec _
  let J : Submodule (ZMod p) (⊤ : Submodule (ZMod p) (ZMod p)) := ⊥
  have hQ : ∀ v : Unit, (C_p v).mem (GMAQuotientRep (k := ZMod p) Function.injective_id hI hIk
      (ρ.comp (δ_p v)) ((⊤ : Submodule (ZMod p) (ZMod p)) ⧸ J) J.mkQ) := fun _ ↦ by
    rw [trivialOnSubgroupRepCategory_mem_iff]; intro h x
    have h1 : δ_p () h.1 = 1 := h.2
    have hU0 : blockGMAUpperRight (((ρ.comp (δ_p ())) h.1) : blockGMA (Fin 1) (Fin 1)
        (⊤ : Submodule (ZMod p) (ZMod p)) (⊥ : Submodule (ZMod p) (ZMod p))
        (UpperTriGroup.hBC_top_bot (ZMod p))) 0 0 = 0 := by
      have hρ1 : (ρ.comp (δ_p ())) h.1 = 1 := by simp [h1]
      rw [hρ1]; apply Subtype.ext; simp [coe_blockGMAUpperRight]
    apply GMAQuotientRep.ext
    · ext i; rw [Fin.eq_zero i]
      change ∑ j : Fin 1, (ρL h.1 : Matrix (Fin 1) (Fin 1) (ZMod p)) 0 j • x.fst j +
        ∑ j : Fin 1, x.snd j • (J.mkQ (blockGMAUpperRight (((ρ.comp (δ_p ())) h.1) :
          blockGMA (Fin 1) (Fin 1) (⊤ : Submodule (ZMod p) (ZMod p))
            (⊥ : Submodule (ZMod p) (ZMod p)) (UpperTriGroup.hBC_top_bot (ZMod p))) 0 j)) = x.fst 0
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hL1 h.1,
        Units.val_one, Matrix.one_apply_eq, one_smul, hU0, map_zero, smul_zero, add_zero]
    · ext i; rw [Fin.eq_zero i]
      change ∑ j : Fin 1, (ρR h.1 : Matrix (Fin 1) (Fin 1) (ZMod p)) 0 j • x.snd j = x.snd 0
      simp [hR1 h.1 (congrArg UpperTriGroup.diag h1)]
  have hur := fun (_ : Unit) (σ : ℤˣ) (i j : Fin 1) ↦
    UpperTriGroup.upperRight_diagHom_eq_zero (R := ZMod p) (χ := χ) σ i j
  have hntQ : Nontrivial ((⊤ : Submodule (ZMod p) (ZMod p)) ⧸ J) := by
    rw [Submodule.Quotient.nontrivial_iff]; intro htop
    have h1 : (⟨1, trivial⟩ : (⊤ : Submodule (ZMod p) (ZMod p))) ∈ J := htop ▸ Submodule.mem_top
    exact one_ne_zero (congrArg Subtype.val ((Submodule.mem_bot (ZMod p)).mp h1))
  have _ := finite_upperTri_firstCohomology (R := ZMod p) χ
  have _ : FiniteDimensional (ZMod p) (selmerModule
      (gmaCrystallineLoc (k := ZMod p) Function.injective_id hI hIk ρ δ_ur δ_p)
      (gmaCrystallineSelmerStructure (k := ZMod p) Function.injective_id hI hIk ρ
        δ_ur ι_ur δ_p C_p h₁ h₂)) := Module.Finite.of_finite
  have hne := ribet_bellaicheChenevier_crystalline_selmer_nonvanishing (k := ZMod p)
    (hinj := Function.injective_id) (hI := hI) (hIk := hIk) (ρ := ρ)
    (δ_ur := δ_ur) (ι_ur := ι_ur) (δ_p := δ_p) hsurj J C_p h₁ h₂ hQ hur
  have hrank := ribet_bellaicheChenevier_crystalline_selmer_rank_ge (k := ZMod p)
    (hinj := Function.injective_id) (hI := hI) (hIk := hIk) (ρ := ρ)
    (δ_ur := δ_ur) (ι_ur := ι_ur) (δ_p := δ_p) hsurj J C_p h₁ h₂ hQ hur
  have h1le : 1 ≤ Module.finrank (ZMod p) (selmerModule
      (gmaCrystallineLoc (k := ZMod p) Function.injective_id hI hIk ρ δ_ur δ_p)
      (gmaCrystallineSelmerStructure (k := ZMod p) Function.injective_id hI hIk ρ
        δ_ur ι_ur δ_p C_p h₁ h₂)) := by
    have hqdim : Module.finrank (ZMod p) ((⊤ : Submodule (ZMod p) (ZMod p)) ⧸ J) = 1 := by
      rw [(Submodule.quotEquivOfEqBot J rfl).finrank_eq, finrank_top, Module.finrank_self]
    exact le_trans (le_of_eq hqdim.symm) hrank
  let Ad := BlockGMAAdjoint ρL ρR (ZMod p)
  let H1loc := FirstCohomology Dp Ad
  let Lcris := categorySelmerH1 (C_p ()) ρL ρR (h₁ ()) (h₂ ())
  let T : PadicHodge.BlochKatoComparisonTriple (ZMod p) H1loc (H1loc ⧸ Lcris) (H1loc ⧸ Lcris)
      (fun _ : Unit ↦ H1loc ⧸ Lcris) :=
    { mapBe := Lcris.mkQ, mapCris := Lcris.mkQ, mapDR := fun _ ↦ Lcris.mkQ,
      eToCris := LinearMap.id, crisToDR := fun _ ↦ LinearMap.id,
      comp_eToCris := rfl, comp_crisToDR := fun _ ↦ rfl }
  have hcomp : Lcris ≤ T.h1f := by rw [T.h1f_def]; exact (Submodule.ker_mkQ Lcris).ge
  let ψ : ((⊤ : Submodule (ZMod p) (ZMod p)) ⧸ J) →ₗ[ZMod p] ZMod p :=
    (⊤ : Submodule (ZMod p) (ZMod p)).subtype.comp (Submodule.quotEquivOfEqBot J rfl).toLinearMap
  have hbk := categorySelmerH1_to_blochKatoComparisonTriple (C_p ()) Function.injective_id hI hIk
    (ρ.comp (δ_p ())) (h₁ ()) (h₂ ()) T hcomp J.mkQ (hQ ())
    (⊤ : Submodule (ZMod p) (ZMod p)).subtype ψ (fun _ ↦ rfl)
  let cBad : oneCocycleSubmodule (ZMod p) Dp Ad :=
    ⟨fun g ↦ BlockGMAAdjoint.ofMatrix (Matrix.of fun _ _ ↦ g.upper.2 * (χ g.diag⁻¹ : ZMod p)),
     fun g₁ g₂ ↦ by
      apply BlockGMAAdjoint.ext; ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
      rw [BlockGMAAdjoint.toMatrix_add, BlockGMAAdjoint.toMatrix_smul_group]
      simp only [Matrix.add_apply, matMulLeft_apply, matMulRight_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply, hLcomp g₁, hRinv g₁, one_mul,
        smul_eq_mul]
      have hmul : (χ g₂.diag : ZMod p) * (χ g₂.diag⁻¹ : ZMod p) = 1 := by
        rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
      rw [UpperTriGroup.upper_mul, UpperTriGroup.diag_mul, mul_inv_rev, map_mul, Units.val_mul]
      change (g₁.upper.2 * (χ g₂.diag : ZMod p) + g₂.upper.2) *
          ((χ g₂.diag⁻¹ : ZMod p) * (χ g₁.diag⁻¹ : ZMod p)) = _
      calc _ = g₁.upper.2 * ((χ g₂.diag : ZMod p) * (χ g₂.diag⁻¹ : ZMod p)) *
              (χ g₁.diag⁻¹ : ZMod p) +
            (χ g₁.diag⁻¹ : ZMod p) * (g₂.upper.2 * (χ g₂.diag⁻¹ : ZMod p)) := by ring
        _ = _ := by rw [hmul, mul_one]⟩
  have hbad_not_mem : firstCohomologyLinearMk (ZMod p) Dp Ad cBad ∉ Lcris := by
    rw [mem_categorySelmerH1_mk_iff, trivialOnSubgroupRepCategory_mem_iff]; intro htriv
    let h0 : H := ⟨⟨(0, 1), 1⟩, rfl⟩
    let x0 : CocycleExtSpace _ _ cBad := ⟨0, fun _ ↦ 1⟩
    have hact := congrArg (fun z : CocycleExtSpace _ _ cBad ↦ z.fst 0) (htriv h0 x0)
    rw [CocycleExtSpace.fst_smul_group] at hact
    have hR0 := hR1 h0.1 rfl
    simp only [x0, Matrix.mulVec_zero, zero_add, hR0, Units.val_one, Matrix.one_mulVec,
      Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Pi.zero_apply] at hact
    change (1 : ZMod p) * (χ (1 : ℤˣ)⁻¹ : ZMod p) * 1 = 0 at hact
    simp only [inv_one, map_one, Units.val_one, mul_one] at hact
    exact one_ne_zero hact
  have hntCris : Nontrivial (H1loc ⧸ Lcris) :=
    ⟨⟨Lcris.mkQ (firstCohomologyLinearMk (ZMod p) Dp Ad cBad), 0, fun h0 ↦
      hbad_not_mem ((Submodule.Quotient.mk_eq_zero Lcris).mp h0)⟩⟩
  have hh1f_ne_top : T.h1f ≠ ⊤ := fun htop ↦ by
    have hmem : firstCohomologyLinearMk (ZMod p) Dp Ad cBad ∈ T.h1f := htop ▸ Submodule.mem_top
    rw [T.mem_h1f_iff] at hmem
    exact hbad_not_mem ((Submodule.Quotient.mk_eq_zero Lcris).mp hmem)
  have hc_ne : gmaCocycleClass (S := ZMod p) (ZMod p) Function.injective_id hI hIk
      (ρ.comp (δ_p ())) (⊤ : Submodule (ZMod p) (ZMod p)).subtype ≠ 0 := by
    rw [gmaCocycleClass_apply]; intro h0
    rw [firstCohomologyMk_eq_zero_iff_exists] at h0
    obtain ⟨X, hX⟩ := h0
    let g0 : Dp := ⟨(1, 0), 1⟩
    have hXg := congrArg (fun Z : Ad ↦ Z.toMatrix 0 0) (hX g0)
    have hg0_act : g0 • X = X := by
      apply BlockGMAAdjoint.ext; ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
      rw [BlockGMAAdjoint.toMatrix_smul_group, hL1 g0, hR1 g0 rfl, inv_one]
      simp [matMulLeft_apply, matMulRight_apply]
    rw [hg0_act, sub_self, BlockGMAAdjoint.toMatrix_zero, toMatrix_gmaCocycle] at hXg
    simp only [matMulRight_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.map_apply, Matrix.zero_apply] at hXg
    have hUR : (blockGMAUpperRight (((ρ.comp (δ_p ())) g0) : blockGMA (Fin 1) (Fin 1)
        (⊤ : Submodule (ZMod p) (ZMod p)) (⊥ : Submodule (ZMod p) (ZMod p))
        (UpperTriGroup.hBC_top_bot (ZMod p))) 0 0 : ZMod p) = 1 := by
      rw [coe_blockGMAUpperRight]
      simp [ρ, δ_p, UpperTriGroup.coe_gmaRep, g0]; rfl
    change (↑(ρR g0)⁻¹ : Matrix (Fin 1) (Fin 1) (ZMod p)) 0 0 •
      (blockGMAUpperRight (((ρ.comp (δ_p ())) g0) : blockGMA (Fin 1) (Fin 1)
        (⊤ : Submodule (ZMod p) (ZMod p)) (⊥ : Submodule (ZMod p) (ZMod p))
        (UpperTriGroup.hBC_top_bot (ZMod p))) 0 0 : ZMod p) = 0 at hXg
    rw [hUR, hR1 g0 rfl, inv_one] at hXg
    simp at hXg
  exact ⟨h₁, h₂, hne, h1le, H1loc ⧸ Lcris, inferInstance, inferInstance, T,
    hntCris, hh1f_ne_top, hc_ne, hbk.1, hbk.2⟩

end Examples

end PaperLib.NumberTheory.GaloisDeformation
