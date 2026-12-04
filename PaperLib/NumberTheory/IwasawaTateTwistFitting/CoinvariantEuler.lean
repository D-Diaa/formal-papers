module

public import PaperLib.NumberTheory.IwasawaTateTwistFitting.TateTwistAction
public import PaperLib.NumberTheory.IwasawaTateTwistFitting.FittingCharacteristic
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.PowerSeries.Evaluation
public import TauCeti.Algebra.Module.Torsion.EulerQuotient
public import TauCeti.RingTheory.Iwasawa.LevelCoordinate

import Mathlib.Algebra.Module.PID
import Mathlib.RingTheory.FiniteLength
import TauCeti.Algebra.Module.Torsion.Snake
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.PrincipalUnits
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.FittingIdeal.Determinant
import TauCeti.RingTheory.PowerSeries.AdicComplete
import TauCeti.RingTheory.PowerSeries.Evaluation
import TauCeti.RingTheory.PowerSeries.Weierstrass.DiscreteValuationRing
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Twisted Coinvariants, Invariants, Herbrand Ratios, and Level-`n` Euler Quotients

Building on `PaperLib.NumberTheory.IwasawaTateTwistFitting.TateTwistAction` and
`PaperLib.NumberTheory.IwasawaTateTwistFitting.FittingCharacteristic` (using standard Lean
axioms
only), this module proves finiteness, exact length and cardinality formulas, rational Herbrand
ratios, and finite-level (`Γ_n`, `ω_{p,n}`) twisted Euler-quotient theorems for Tate twists
`NumberTheory.IwasawaTateTwistFitting.TateTwist O u hu j M`:

1. **Greenberg's Lemma (`private`)**: self-contained length and finiteness identities at $X = 0$.
2. **Twisted coinvariants, invariants, and rational Herbrand ratios**:
   `NumberTheory.IwasawaTateTwistFitting.quotSMulTopXTateTwistEquiv`,
   `NumberTheory.IwasawaTateTwistFitting.torsionByXTateTwistEquiv`,
   `NumberTheory.IwasawaTateTwistFitting.finite_coinvariant_and_invariant_tateTwist`,
   `NumberTheory.IwasawaTateTwistFitting.eulerChar_length_enat_tateTwist_eq`,
   `NumberTheory.IwasawaTateTwistFitting.eulerChar_length_tateTwist_eq`,
   `NumberTheory.IwasawaTateTwistFitting.natCard_quotSMulTop_tateTwist_eq`,
   `NumberTheory.IwasawaTateTwistFitting.natCard_quotSMulTop_tateTwist_eq_of_pseudoNullFree`,
   `NumberTheory.IwasawaTateTwistFitting.herbrandRatio_tateTwist_eq`,
   `NumberTheory.IwasawaTateTwistFitting.padicInt_herbrandRatio_tateTwist_eq`, and
   `NumberTheory.IwasawaTateTwistFitting.cofinite_finite_coinvariant_tateTwist`.
3. **Level-`n` (`Γ_n`, `ω_{p,n}`) twisted Euler-quotient theorems**:
   `NumberTheory.IwasawaTateTwistFitting.finite_coinvariant_and_invariant_tateTwist_level_iff` and
   `natCard_quotSMulTop_tateTwist_level_div_natCard_torsionBy_eq`.
4. **Witness**: `NumberTheory.IwasawaTateTwistFitting.padicInt_tateTwist_euler_witness` over
   $\mathbb{Z}_p\llbracket X \rrbracket$.
-/

public section

open Filter IsLocalRing PowerSeries Submodule
open scoped Pointwise Polynomial PowerSeries

open Iwasawa (omegaSeries omegaPoly coe_omegaPoly monic_omegaPoly
  omegaSeries_eq_one_add_X_pow_sub_one)

namespace NumberTheory.IwasawaTateTwistFitting

/-! ### 1. Self-Contained Greenberg's Lemma and Shared Quotient Helpers -/

section GreenbergEulerChar

private lemma enat_add_right_cancel {a b c : ℕ∞} (hc : c ≠ ⊤) (h : a + c = b + c) : a = b :=
  le_antisymm ((WithTop.add_le_add_iff_right hc).mp h.le)
    ((WithTop.add_le_add_iff_right hc).mp h.ge)

private lemma addVal_prod_eq_sum {O ι : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (s : Finset ι) (c : ι → O) :
    IsDiscreteValuationRing.addVal O (∏ i ∈ s, c i) =
      ∑ i ∈ s, IsDiscreteValuationRing.addVal O (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, IsDiscreteValuationRing.addVal_mul, ih, Finset.sum_insert hi]

private lemma finite_pi_iff {ι : Type*} [Finite ι] {T : ι → Type*} [∀ i, Inhabited (T i)] :
    Finite (∀ i, T i) ↔ ∀ i, Finite (T i) := by
  classical
  exact ⟨fun _ i ↦ Finite.of_injective (fun x : T i ↦ Function.update (fun _ ↦ default) i x)
    fun x y h ↦ by simpa using congrFun h i, fun _ ↦ Pi.finite⟩

private noncomputable def quotSMulTopPiEquiv {R ι : Type*} [CommRing R] (r : R)
    (Q : ι → Type*) [∀ i, AddCommGroup (Q i)] [∀ i, Module R (Q i)] :
    QuotSMulTop r (∀ i, Q i) ≃ₗ[R] ∀ i, QuotSMulTop r (Q i) := by
  let pMap : (∀ i, Q i) →ₗ[R] ∀ i, QuotSMulTop r (Q i) :=
    LinearMap.pi fun i ↦ (r • (⊤ : Submodule R (Q i))).mkQ ∘ₗ LinearMap.proj i
  have hp_ker : LinearMap.ker pMap = r • (⊤ : Submodule R (∀ i, Q i)) := by
    ext y; simp only [pMap, LinearMap.mem_ker, funext_iff, LinearMap.pi_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, Submodule.mkQ_apply, Pi.zero_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨fun h ↦ ?_, fun ⟨z, _, hz⟩ i ↦ ⟨z i, trivial, hz i⟩⟩
    choose z _ hz using h; exact ⟨z, trivial, hz⟩
  have hp_surj : Function.Surjective pMap := fun q ↦ by
    choose z hz using fun i ↦ Submodule.Quotient.mk_surjective _ (q i); exact ⟨z, funext hz⟩
  exact (Submodule.quotEquivOfEq _ _ hp_ker).symm.trans
    (LinearMap.quotKerEquivOfSurjective pMap hp_surj)

private noncomputable def torsionByPiEquiv {R ι : Type*} [CommRing R] (r : R)
    (Q : ι → Type*) [∀ i, AddCommGroup (Q i)] [∀ i, Module R (Q i)] :
    Submodule.torsionBy R (∀ i, Q i) r ≃ₗ[R] ∀ i, Submodule.torsionBy R (Q i) r :=
  { toFun x i := ⟨x.1 i, (Submodule.mem_torsionBy_iff r (x.1 i)).mpr
      (congrFun ((Submodule.mem_torsionBy_iff r x.1).mp x.2) i)⟩
    invFun y := ⟨fun i ↦ (y i).1, (Submodule.mem_torsionBy_iff r _).mpr <|
      funext fun i ↦ (Submodule.mem_torsionBy_iff r (y i).1).mp (y i).2⟩
    left_inv _ := Subtype.ext rfl, right_inv _ := funext fun _ ↦ Subtype.ext rfl
    map_add' _ _ := rfl, map_smul' _ _ := rfl }

private noncomputable def quotSMulTopQuotSpanMulLeftEquiv (O : Type*) [CommRing O] (g ω : O⟦X⟧) :
    QuotSMulTop ω (O⟦X⟧ ⧸ Ideal.span {g}) ≃ₗ[O]
      (O⟦X⟧ ⧸ Ideal.span {ω}) ⧸
        LinearMap.range (LinearMap.mulLeft O (Ideal.Quotient.mk (Ideal.span {ω}) g)) := by
  let R := O⟦X⟧ ⧸ Ideal.span {ω}
  have hker : (g • (⊤ : Submodule O⟦X⟧ R)).restrictScalars O =
      LinearMap.range (LinearMap.mulLeft O (Ideal.Quotient.mk (Ideal.span {ω}) g)) := by
    ext y; simp only [Submodule.restrictScalars_mem, Submodule.mem_smul_pointwise_iff_exists,
      Submodule.mem_top, true_and, LinearMap.mem_range, LinearMap.mulLeft_apply]; rfl
  exact ((QuotSMulTop.quotSpanSingletonComm ω g).restrictScalars O).trans <|
    (Submodule.Quotient.restrictScalarsEquiv O (g • (⊤ : Submodule O⟦X⟧ R))).symm.trans <|
      Submodule.quotEquivOfEq _ _ hker

private lemma length_range_add_range_of_exact {O A B C : Type*} [CommRing O]
    [AddCommGroup A] [Module O A] [AddCommGroup B] [Module O B] [AddCommGroup C] [Module O C]
    {f : A →ₗ[O] B} {g : B →ₗ[O] C} (hfg : Function.Exact f g) :
    Module.length O (LinearMap.range f) + Module.length O (LinearMap.range g) =
      Module.length O B :=
  (Module.length_eq_add_of_exact (LinearMap.range f).subtype g.rangeRestrict
    (LinearMap.range f).injective_subtype g.surjective_rangeRestrict fun x ↦
      Subtype.ext_iff.trans ((hfg x).trans ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨z, hz⟩ ↦ hz ▸ z.2⟩)).symm

private lemma length_quotSMulTop_eq_length_torsionBy_of_length_ne_top
    {O R N : Type*} [CommRing O] [CommRing R] [Algebra O R]
    [AddCommGroup N] [Module O N] [Module R N] [IsScalarTower O R N]
    (r : R) (hfin : Module.length O N ≠ ⊤) :
    Module.length O (QuotSMulTop r N) = Module.length O (Submodule.torsionBy R N r) ∧
      Module.length O (QuotSMulTop r N) ≠ ⊤ := by
  let μ : N →ₗ[O] N := (DistribSMul.toLinearMap R N r).restrictScalars O
  let S : Submodule R N := r • ⊤
  have hran (x : N) : x ∈ LinearMap.range μ ↔ x ∈ S := by
    simp [μ, S, Submodule.mem_smul_pointwise_iff_exists]
  have hex₁ : Function.Exact ((Submodule.torsionBy R N r).subtype.restrictScalars O)
      μ.rangeRestrict := fun x ↦ Subtype.ext_iff.trans
    ⟨fun hx ↦ ⟨⟨x, (Submodule.mem_torsionBy_iff r x).mpr hx⟩, rfl⟩,
      fun ⟨z, hz⟩ ↦ hz ▸ (Submodule.mem_torsionBy_iff r z.1).mp z.2⟩
  have hlen₁ := Module.length_eq_add_of_exact
    ((Submodule.torsionBy R N r).subtype.restrictScalars O)
    μ.rangeRestrict (Submodule.torsionBy R N r).injective_subtype μ.surjective_rangeRestrict hex₁
  have hlen₂ := Module.length_eq_add_of_exact (S.subtype.restrictScalars O)
    (S.mkQ.restrictScalars O) S.injective_subtype S.mkQ_surjective (LinearMap.exact_subtype_mkQ S)
  let eS : LinearMap.range μ ≃ₗ[O] S :=
    { toFun x := ⟨x.1, (hran x.1).mp x.2⟩, invFun x := ⟨x.1, (hran x.1).mpr x.2⟩,
      map_add' _ _ := rfl, map_smul' _ _ := rfl, left_inv _ := rfl, right_inv _ := rfl }
  have hran_ne_top : Module.length O S ≠ ⊤ := fun htop ↦ hfin (by rw [hlen₂, htop, top_add])
  have heq : Module.length O (QuotSMulTop r N) + Module.length O S =
      Module.length O (Submodule.torsionBy R N r) + Module.length O S := by
    change Module.length O (N ⧸ S) + _ = _; rw [add_comm, ← hlen₂, hlen₁, eS.length_eq]
  refine ⟨enat_add_right_cancel hran_ne_top heq, fun htop ↦ hfin ?_⟩
  rw [hlen₂, add_comm]; change Module.length O (QuotSMulTop r N) + _ = ⊤; rw [htop, top_add]

private lemma length_snake_exact {O R M₁ M₂ M₃ : Type*} [CommRing O] [CommRing R] [Algebra O R]
    [AddCommGroup M₁] [Module O M₁] [Module R M₁] [IsScalarTower O R M₁]
    [AddCommGroup M₂] [Module O M₂] [Module R M₂] [IsScalarTower O R M₂]
    [AddCommGroup M₃] [Module O M₃] [Module R M₃] [IsScalarTower O R M₃]
    (r : R) {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Module.length O (Submodule.torsionBy R M₁ r) +
        Module.length O (Submodule.torsionBy R M₃ r) + Module.length O (QuotSMulTop r M₂) =
      Module.length O (Submodule.torsionBy R M₂ r) +
        Module.length O (QuotSMulTop r M₁) + Module.length O (QuotSMulTop r M₃) := by
  let d₁ := (TauCeti.torsionByMap r f).restrictScalars O
  let d₂ := (TauCeti.torsionByMap r g).restrictScalars O
  let d₃ := (TauCeti.torsionByδ r hfg hf hg).restrictScalars O
  let d₄ := (QuotSMulTop.map r f).restrictScalars O
  let d₅ := (QuotSMulTop.map r g).restrictScalars O
  have s₁ := Module.length_eq_add_of_exact d₁ d₂.rangeRestrict
    (TauCeti.injective_torsionByMap hf) d₂.surjective_rangeRestrict
    fun x ↦ Subtype.ext_iff.trans (TauCeti.exact_torsionByMap hfg hf x)
  have s₂ := (length_range_add_range_of_exact (f := d₂) (g := d₃)
    (TauCeti.exact_torsionByMap_torsionByδ hfg hf hg)).symm
  have s₃ := (length_range_add_range_of_exact (f := d₃) (g := d₄)
    (TauCeti.exact_torsionByδ_quotSMulTop_map hfg hf hg)).symm
  have s₄ := Module.length_eq_add_of_exact (LinearMap.range d₄).subtype d₅
    (LinearMap.range d₄).injective_subtype (QuotSMulTop.map_surjective r hg)
    fun x ↦ (QuotSMulTop.map_exact r hfg hg x).trans
      ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨z, hz⟩ ↦ hz ▸ z.2⟩
  calc Module.length O (Submodule.torsionBy R M₁ r) +
        Module.length O (Submodule.torsionBy R M₃ r) + Module.length O (QuotSMulTop r M₂)
      = (Module.length O (Submodule.torsionBy R M₁ r) + Module.length O (LinearMap.range d₂)) +
          (Module.length O (LinearMap.range d₃) + Module.length O (LinearMap.range d₄)) +
          Module.length O (QuotSMulTop r M₃) := by rw [s₂, s₄]; ac_rfl
    _ = Module.length O (Submodule.torsionBy R M₂ r) +
          Module.length O (QuotSMulTop r M₁) + Module.length O (QuotSMulTop r M₃) := by
        rw [← s₁, ← s₃]

private lemma length_quotSMulTop_eq_add_of_finite_ker_coker_of_torsionBy_eq_bot
    {O R M E : Type*} [CommRing O] [CommRing R] [Algebra O R]
    [AddCommGroup M] [Module O M] [Module R M] [IsScalarTower O R M]
    [AddCommGroup E] [Module O E] [Module R E] [IsScalarTower O R E]
    (r : R) (φ : M →ₗ[R] E) (hker : Module.length O (LinearMap.ker φ) ≠ ⊤)
    (hcoker : Module.length O (E ⧸ LinearMap.range φ) ≠ ⊤)
    (htorsE : Submodule.torsionBy R E r = ⊥) :
    Module.length O (QuotSMulTop r M) =
        Module.length O (Submodule.torsionBy R M r) + Module.length O (QuotSMulTop r E) ∧
      Module.length O (Submodule.torsionBy R M r) ≠ ⊤ := by
  have htors_ran : Submodule.torsionBy R (LinearMap.range φ) r = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun y hy ↦ Subtype.ext <| (Submodule.mem_bot R).mp <|
      htorsE ▸ (Submodule.mem_torsionBy_iff r y.1).mpr
        (congrArg Subtype.val ((Submodule.mem_torsionBy_iff r y).mp hy))
  have hlen_ran0 : Module.length O (Submodule.torsionBy R (LinearMap.range φ) r) = 0 :=
    Module.length_eq_zero_iff.mpr (Submodule.subsingleton_iff_eq_bot.mpr htors_ran)
  have hlen_E0 : Module.length O (Submodule.torsionBy R E r) = 0 :=
    Module.length_eq_zero_iff.mpr (Submodule.subsingleton_iff_eq_bot.mpr htorsE)
  obtain ⟨hker_eq, hker_qfin⟩ := length_quotSMulTop_eq_length_torsionBy_of_length_ne_top r hker
  obtain ⟨hcoker_eq, hcoker_qfin⟩ :=
    length_quotSMulTop_eq_length_torsionBy_of_length_ne_top r hcoker
  have h₁ := length_snake_exact (O := O) r (LinearMap.ker φ).injective_subtype
    φ.exact_subtype_rangeRestrict φ.surjective_rangeRestrict
  rw [hlen_ran0, add_zero, ← hker_eq] at h₁
  have h₁_c : Module.length O (QuotSMulTop r M) =
      Module.length O (Submodule.torsionBy R M r) +
        Module.length O (QuotSMulTop r (LinearMap.range φ)) :=
    enat_add_right_cancel hker_qfin <| by rw [add_comm, h₁]; ac_rfl
  have h₂ := length_snake_exact (O := O) r (LinearMap.range φ).injective_subtype
    (LinearMap.exact_subtype_mkQ (LinearMap.range φ)) (LinearMap.range φ).mkQ_surjective
  rw [hlen_ran0, hlen_E0, zero_add, zero_add, ← hcoker_eq] at h₂
  have h₂_c : Module.length O (QuotSMulTop r E) =
      Module.length O (QuotSMulTop r (LinearMap.range φ)) :=
    enat_add_right_cancel hcoker_qfin (by rw [add_comm, h₂, add_comm])
  have hsub : Submodule.torsionBy R M r ≤ LinearMap.ker φ := fun x hx ↦
    LinearMap.mem_ker.mpr ((Submodule.mem_bot R).mp (htorsE ▸ (Submodule.mem_torsionBy_iff r
      (φ x)).mpr (by rw [← map_smul, (Submodule.mem_torsionBy_iff r x).mp hx, map_zero])))
  exact ⟨h₁_c.trans (h₂_c ▸ rfl), fun htop ↦ hker <| top_le_iff.mp <| htop ▸
    Module.length_le_of_injective ((Submodule.inclusion hsub).restrictScalars O)
      (Submodule.inclusion_injective hsub)⟩

private lemma length_ne_top_of_isPseudoNull {O N : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [AddCommGroup N] [Module O N] [Module O⟦X⟧ N]
    [IsScalarTower O O⟦X⟧ N] (hN : TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ N) :
    Module.length O N ≠ ⊤ := by
  classical
  have : Module.Finite O⟦X⟧ N := hN.finite
  have hrad : maximalIdeal O⟦X⟧ ≤ (Module.annihilator O⟦X⟧ N).radical := by
    rw [Ideal.radical_eq_sInf]; refine le_sInf fun P ⟨hP_le, hP_prime⟩ ↦ ?_
    have hht : 1 < P.height :=
      (TauCeti.Iwasawa.isPseudoNull_iff_annihilator.mp hN) ⟨P, hP_prime⟩ hP_le
    by_contra hne'
    have hle := Ideal.height_add_one_le_of_lt_of_isPrime
      (lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hP_prime.ne_top) fun heq ↦ hne' heq.ge)
    have hmax : (maximalIdeal O⟦X⟧).height = 2 := WithBot.coe_inj.mp <| by
      rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
        TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing]; rfl
    rw [hmax] at hle
    exact absurd ((add_le_add (Order.add_one_le_of_lt hht) le_rfl).trans hle) (by decide)
  obtain ⟨t, ht⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hX_mem : (X : O⟦X⟧) ^ t ∈ Module.annihilator O⟦X⟧ N :=
    ht (Ideal.pow_mem_pow TauCeti.PowerSeries.X_mem_maximalIdeal t)
  have hϖ_mem : (C (ϖ ^ t) : O⟦X⟧) ∈ Module.annihilator O⟦X⟧ N := by
    rw [map_pow]; exact ht (Ideal.pow_mem_pow
      (by rw [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff, Ideal.mem_comap,
            constantCoeff_C]; exact (mem_maximalIdeal ϖ).mpr hϖ.not_isUnit) t)
  have : Module.Finite O (O⟦X⟧ ⧸ Ideal.span {(X : O⟦X⟧) ^ t}) := by
    refine ⟨(Finset.range t).image fun i ↦
        Ideal.Quotient.mk (Ideal.span {(X : O⟦X⟧) ^ t}) ((X : O⟦X⟧) ^ i),
      eq_top_iff.mpr fun q _ ↦ ?_⟩
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q
    let p : O⟦X⟧ := ∑ i ∈ Finset.range t, C (coeff i g) * (X : O⟦X⟧) ^ i
    have hmk : Ideal.Quotient.mk (Ideal.span {(X : O⟦X⟧) ^ t}) g =
        Ideal.Quotient.mk (Ideal.span {(X : O⟦X⟧) ^ t}) p := by
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]
      intro d hd; simp [p, coeff_C_mul, coeff_X_pow, hd]
    rw [hmk]; simp only [p, map_sum]
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    have hsm : Ideal.Quotient.mk (Ideal.span {(X : O⟦X⟧) ^ t}) (C (coeff i g) * (X : O⟦X⟧) ^ i) =
        coeff i g • Ideal.Quotient.mk (Ideal.span {(X : O⟦X⟧) ^ t}) ((X : O⟦X⟧) ^ i) := by
      rw [← PowerSeries.algebraMap_eq, ← Algebra.smul_def]
      exact map_smul (Ideal.Quotient.mkₐ O (Ideal.span {(X : O⟦X⟧) ^ t})) _ _
    rw [hsm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ hi))
  have : Module.Finite (O⟦X⟧ ⧸ Ideal.span {(X : O⟦X⟧) ^ t})
      (QuotSMulTop ((X : O⟦X⟧) ^ t) N) :=
    Module.Finite.of_restrictScalars_finite O⟦X⟧ _ _
  have : Module.Finite O (QuotSMulTop ((X : O⟦X⟧) ^ t) N) :=
    Module.Finite.trans (O⟦X⟧ ⧸ Ideal.span {(X : O⟦X⟧) ^ t}) _
  have hbot : ((X : O⟦X⟧) ^ t) • (⊤ : Submodule O⟦X⟧ N) = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun _ ⟨y, _, hy⟩ ↦ hy ▸ Module.mem_annihilator.mp hX_mem y
  have : Module.Finite O N :=
    Module.Finite.equiv ((Submodule.quotEquivOfEqBot _ hbot).restrictScalars O)
  have hN_tors : Module.IsTorsion O N := fun x ↦
    ⟨⟨ϖ ^ t, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero t hϖ.ne_zero)⟩, by
      change (ϖ ^ t) • x = 0
      rw [← algebraMap_smul O⟦X⟧ (ϖ ^ t) x, algebraMap_eq, Module.mem_annihilator.mp hϖ_mem x]⟩
  exact length_ne_top_iff_finite_and_isTorsion_dvr.mpr ⟨inferInstance, hN_tors⟩

private lemma torsionBy_X_quotient_span_eq_bot {O : Type*} [CommRing O] [IsDomain O]
    {g : O⟦X⟧} (hg0 : g.constantCoeff ≠ 0) :
    Submodule.torsionBy O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {g}) (X : O⟦X⟧) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro q hq; obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [Submodule.mem_torsionBy_iff] at hq
  change Ideal.Quotient.mk (Ideal.span {g}) ((X : O⟦X⟧) * h) = 0 at hq
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
  have hc0 : g.constantCoeff * k.constantCoeff = 0 := by
    have hc := congrArg (constantCoeff (R := O)) hk.symm
    rwa [map_mul, map_mul, constantCoeff_X, zero_mul] at hc
  obtain ⟨k', rfl⟩ : (X : O⟦X⟧) ∣ k := by
    rw [← Ideal.mem_span_singleton, ← PowerSeries.ker_constantCoeff, RingHom.mem_ker]
    exact (mul_eq_zero.mp hc0).resolve_left hg0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨k', mul_left_cancel₀ X_ne_zero (by linear_combination hk)⟩

private noncomputable def quotSMulTopXQuotientSpanEquiv {O : Type*} [CommRing O] (g : O⟦X⟧) :
    QuotSMulTop (X : O⟦X⟧) (O⟦X⟧ ⧸ Ideal.span {g}) ≃ₗ[O] O ⧸ Ideal.span {g.constantCoeff} := by
  let eX : (O⟦X⟧ ⧸ Ideal.span {(X : O⟦X⟧)}) ≃ₐ[O] O :=
    { toFun := Ideal.Quotient.lift _ PowerSeries.constantCoeff fun _ hf ↦ by
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf; simp
      invFun r := Ideal.Quotient.mk _ (PowerSeries.C r)
      left_inv q := by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
        rw [Ideal.Quotient.lift_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
        refine ⟨-(PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) f), ?_⟩
        have h := PowerSeries.eq_X_mul_shift_add_const f; linear_combination -h
      right_inv _ := by simp
      map_mul' a b := by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
        rw [← map_mul (Ideal.Quotient.mk _), Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk,
          Ideal.Quotient.lift_mk, map_mul]
      map_add' a b := by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
        rw [← map_add (Ideal.Quotient.mk _), Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk,
          Ideal.Quotient.lift_mk, map_add]
      commutes' r := by
        rw [IsScalarTower.algebraMap_apply O O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {(X : O⟦X⟧)}),
          Ideal.Quotient.algebraMap_eq, Ideal.Quotient.lift_mk, PowerSeries.algebraMap_eq,
          PowerSeries.constantCoeff_C, Algebra.algebraMap_self, RingHom.id_apply] }
  have heX (s : O⟦X⟧) : eX (Ideal.Quotient.mk (Ideal.span {(X : O⟦X⟧)}) s) = s.constantCoeff :=
    rfl
  have hran : Submodule.map eX.toLinearMap (LinearMap.range (LinearMap.mulLeft O
      (Ideal.Quotient.mk (Ideal.span {(X : O⟦X⟧)}) g))) =
      (Ideal.span {g.constantCoeff} : Submodule O O) := by
    ext r; simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.mulLeft_apply,
      AlgEquiv.toLinearMap_apply, Ideal.mem_span_singleton]
    refine ⟨fun ⟨_, ⟨y, rfl⟩, hy⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
    · obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨h.constantCoeff, by rw [← hy, ← map_mul, ← map_mul, heX, map_mul]⟩
    · exact ⟨eX.symm r, ⟨Ideal.Quotient.mk _ (C a), by
        apply eX.injective; simp [map_mul, heX, ha]⟩, eX.apply_symm_apply r⟩
  exact (quotSMulTopQuotSpanMulLeftEquiv O g X).trans
    (Submodule.Quotient.equiv _ _ eX.toLinearEquiv hran)

private lemma length_quotient_span_eq_addVal {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {δ : O} (hδ : δ ≠ 0) :
    Module.length O (O ⧸ Ideal.span {δ}) = IsDiscreteValuationRing.addVal O δ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨c, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hδ hϖ
  have hI : Ideal.span {(u : O) * ϖ ^ c} = maximalIdeal O ^ c := by
    rw [Ideal.span_singleton_mul_left_unit u.isUnit, ← Ideal.span_singleton_pow,
      ← hϖ.maximalIdeal_eq]
  rw [IsDiscreteValuationRing.addVal_def' u hϖ c, (Submodule.quotEquivOfEq _ _ hI).length_eq,
    IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]

private lemma exists_pseudoIso_pi_quotient_span {O M : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M)
    {f : O⟦X⟧} (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f}) :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → O⟦X⟧), (∀ i, g i ≠ 0) ∧
      Associated f (∏ i : ι, g i) ∧
      ∃ ψ : M →ₗ[O⟦X⟧] (∀ i : ι, O⟦X⟧ ⧸ Ideal.span {g i}),
        TauCeti.Iwasawa.IsPseudoIsomorphism ψ := by
  classical
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨a, b, m, F, n, -, hF, ⟨ψ₀, hψ₀⟩, -, -, -, hchar_elem⟩ :=
    structure_isPseudoIsomorphism_elementary_torsion hϖ hM
  let g : Fin a ⊕ Fin b → O⟦X⟧ :=
    Sum.elim (fun i ↦ C (ϖ ^ m i)) (fun j ↦ ((F j ^ n j : O[X]) : O⟦X⟧))
  have hg_ne (k : Fin a ⊕ Fin b) : g k ≠ 0 := by
    cases k with
    | inl i => exact (map_ne_zero_iff _ C_injective).mpr (pow_ne_zero _ hϖ.ne_zero)
    | inr j =>
      exact fun h0 ↦ ((hF j).1.monic.pow (n j)).ne_zero (Polynomial.coe_eq_zero_iff.mp h0)
  let eSum : ((∀ i : Fin a, O⟦X⟧ ⧸ Ideal.span {C (ϖ ^ m i)}) ×
      (∀ j : Fin b, O⟦X⟧ ⧸ Ideal.span {((F j ^ n j : O[X]) : O⟦X⟧)})) ≃ₗ[O⟦X⟧]
      (∀ k : Fin a ⊕ Fin b, O⟦X⟧ ⧸ Ideal.span {g k}) :=
    { toFun p k := match k with | .inl i => p.1 i | .inr j => p.2 j
      invFun q := (fun i ↦ q (.inl i), fun j ↦ q (.inr j))
      left_inv _ := rfl
      right_inv _ := funext fun k ↦ match k with | .inl _ => rfl | .inr _ => rfl
      map_add' _ _ := funext fun k ↦ match k with | .inl _ => rfl | .inr _ => rfl
      map_smul' _ _ := funext fun k ↦ match k with | .inl _ => rfl | .inr _ => rfl }
  have hprod : (∏ k : Fin a ⊕ Fin b, g k) =
      C (ϖ ^ ∑ i, m i) * ∏ j, ((F j ^ n j : O[X]) : O⟦X⟧) := by
    rw [Fintype.prod_sum_type]; congr 1; simp [g, Finset.prod_pow_eq_pow_sum]
  exact ⟨Fin a ⊕ Fin b, inferInstance, g, hg_ne,
    Ideal.span_singleton_eq_span_singleton.mp (hchar.symm.trans (hchar_elem.trans (by rw [hprod]))),
    eSum.toLinearMap ∘ₗ ψ₀, (TauCeti.Iwasawa.IsPseudoIsomorphism.of_bijective eSum.bijective).comp
      hψ₀⟩

private lemma exists_pseudoIso_pi_quotient_span_of_charIdeal_eq_span
    {O M : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f}) (hf0 : f.constantCoeff ≠ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → O⟦X⟧), (∀ i, (g i).constantCoeff ≠ 0) ∧
      Associated f.constantCoeff (∏ i : ι, (g i).constantCoeff) ∧
      ∃ ψ : M →ₗ[O⟦X⟧] (∀ i : ι, O⟦X⟧ ⧸ Ideal.span {g i}), TauCeti.Iwasawa.IsPseudoIsomorphism ψ ∧
        Submodule.torsionBy O⟦X⟧ (∀ i : ι, O⟦X⟧ ⧸ Ideal.span {g i}) (X : O⟦X⟧) = ⊥ := by
  obtain ⟨ι, _, g, -, ⟨u, hu⟩, ψ, hψ⟩ := exists_pseudoIso_pi_quotient_span hM hchar
  have hgi0 (i : ι) : (g i).constantCoeff ≠ 0 := fun hi0 ↦ hf0 <| by
    have hc := congrArg (constantCoeff (R := O)) hu
    rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ i) hi0] at hc
    exact (mul_eq_zero.mp hc).resolve_right (isUnit_iff_constantCoeff.mp u.isUnit).ne_zero
  have htorsE : Submodule.torsionBy O⟦X⟧ (∀ i : ι, O⟦X⟧ ⧸ Ideal.span {g i}) (X : O⟦X⟧) = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun y hy ↦ funext fun i ↦
      (Submodule.mem_bot O⟦X⟧).mp (torsionBy_X_quotient_span_eq_bot (hgi0 i) ▸
        (Submodule.mem_torsionBy_iff (X : O⟦X⟧) (y i)).mpr
          (congrFun ((Submodule.mem_torsionBy_iff (X : O⟦X⟧) y).mp hy) i))
  exact ⟨ι, inferInstance, g, hgi0, ⟨Units.map (constantCoeff (R := O)).toMonoidHom u, by
    simpa [map_mul, map_prod] using congrArg (constantCoeff (R := O)) hu⟩, ψ, hψ, htorsE⟩

private lemma subsingleton_torsionBy_X_of_pseudoNullFree {O M : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M] [PseudoNullFree O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f}) (hf0 : f.constantCoeff ≠ 0) :
    Subsingleton (Submodule.torsionBy O⟦X⟧ M (X : O⟦X⟧)) := by
  obtain ⟨ι, _, g, -, -, ψ, hψ, htorsE⟩ :=
    exists_pseudoIso_pi_quotient_span_of_charIdeal_eq_span hM hchar hf0
  have hsub : Submodule.torsionBy O⟦X⟧ M (X : O⟦X⟧) ≤ LinearMap.ker ψ := fun x hx ↦
    LinearMap.mem_ker.mpr ((Submodule.mem_bot O⟦X⟧).mp (htorsE ▸ (Submodule.mem_torsionBy_iff _
      (ψ x)).mpr (by rw [← map_smul, (Submodule.mem_torsionBy_iff _ x).mp hx, map_zero])))
  exact subsingleton_of_isPseudoNull_of_pseudoNullFree
    (hψ.isPseudoNull_ker.of_injective (Submodule.inclusion hsub) (inclusion_injective hsub))

private lemma eulerChar_length_enat_eq_addVal_constantCoeff {O M : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M] [Module O M]
    [IsScalarTower O O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f}) (hf0 : f.constantCoeff ≠ 0) :
    Module.length O (M ⧸ (X : O⟦X⟧) • (⊤ : Submodule O⟦X⟧ M)) =
        Module.length O (Submodule.torsionBy O⟦X⟧ M (X : O⟦X⟧)) +
          IsDiscreteValuationRing.addVal O f.constantCoeff ∧
      Module.length O (Submodule.torsionBy O⟦X⟧ M (X : O⟦X⟧)) ≠ ⊤ ∧
      Module.length O (M ⧸ (X : O⟦X⟧) • (⊤ : Submodule O⟦X⟧ M)) ≠ ⊤ := by
  classical
  obtain ⟨ι, _, g, hgi0, hval_assoc, ψ, hψ, htorsE⟩ :=
    exists_pseudoIso_pi_quotient_span_of_charIdeal_eq_span hM hchar hf0
  let ePi : QuotSMulTop (X : O⟦X⟧) (∀ i : ι, O⟦X⟧ ⧸ Ideal.span {g i}) ≃ₗ[O]
      ∀ i : ι, O ⧸ Ideal.span {(g i).constantCoeff} :=
    ((quotSMulTopPiEquiv (X : O⟦X⟧) fun i : ι ↦ O⟦X⟧ ⧸ Ideal.span {g i}).restrictScalars O).trans
      (LinearEquiv.piCongrRight fun i ↦ quotSMulTopXQuotientSpanEquiv (g i))
  have hlenE : Module.length O (QuotSMulTop (X : O⟦X⟧) (∀ i : ι, O⟦X⟧ ⧸ Ideal.span {g i})) =
      IsDiscreteValuationRing.addVal O f.constantCoeff := by
    rw [ePi.length_eq, Module.length_pi_of_fintype,
      (IsDiscreteValuationRing.addVal_eq_iff_associated _ _).mpr hval_assoc,
      addVal_prod_eq_sum Finset.univ]
    exact Finset.sum_congr rfl fun i _ ↦ length_quotient_span_eq_addVal (hgi0 i)
  obtain ⟨heq, htors_fin⟩ := length_quotSMulTop_eq_add_of_finite_ker_coker_of_torsionBy_eq_bot
    (O := O) (X : O⟦X⟧) ψ (length_ne_top_of_isPseudoNull hψ.isPseudoNull_ker)
    (length_ne_top_of_isPseudoNull hψ.isPseudoNull_coker) htorsE
  rw [hlenE] at heq; refine ⟨heq, htors_fin, fun htop ↦ ?_⟩
  rw [heq, ENat.add_eq_top] at htop
  exact htop.elim htors_fin (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hf0)

private lemma eulerChar_length_eq_addVal_constantCoeff {O M : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M] [Module O M]
    [IsScalarTower O O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f}) (hf0 : f.constantCoeff ≠ 0) :
    (Module.length O (M ⧸ (X : O⟦X⟧) • (⊤ : Submodule O⟦X⟧ M))).toNat =
      (Module.length O (Submodule.torsionBy O⟦X⟧ M (X : O⟦X⟧))).toNat +
        (IsDiscreteValuationRing.addVal O f.constantCoeff).toNat := by
  obtain ⟨heq, htors_fin, -⟩ := eulerChar_length_enat_eq_addVal_constantCoeff hM hchar hf0
  rw [heq, ENat.toNat_add htors_fin (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hf0)]

end GreenbergEulerChar

/-! ### 2. Coinvariants, Invariants, Euler Characteristic, and Herbrand Ratios -/

section CoinvariantsAndEuler

section CoinvariantInvariantsEquiv

variable (O : Type*) [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
  (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O) (j : ℤ) (M : Type*) [AddCommGroup M]
  [Module O⟦X⟧ M] [Module O M] [IsScalarTower O O⟦X⟧ M]

/-- Canonical `O`-linear isomorphism identifying the coinvariants `(TateTwist O u hu j M)_Γ`
(`QuotSMulTop X (TateTwist O u hu j M)`) with `QuotSMulTop (1 + X - C (u ^ (-j))) M`. -/
noncomputable def quotSMulTopXTateTwistEquiv :
    QuotSMulTop (PowerSeries.X : O⟦X⟧) (TateTwist O u hu j M) ≃ₗ[O]
      QuotSMulTop (1 + PowerSeries.X - PowerSeries.C ((u ^ (-j) : Oˣ) : O)) M := by
  let σX : O⟦X⟧ := tateTwistAlgEquiv O u hu j PowerSeries.X
  let g : O⟦X⟧ := 1 + PowerSeries.X - PowerSeries.C ((u ^ (-j) : Oˣ) : O)
  let fBase : TateTwist O u hu j M ≃ₗ[O] M :=
    { toFun x := x.ofTateTwist, invFun m := toTateTwist O u hu j m,
      left_inv := toTateTwist_ofTateTwist O u hu j,
      right_inv := ofTateTwist_toTateTwist O u hu j, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hX_map : Submodule.map fBase.toLinearMap (((PowerSeries.X : O⟦X⟧) •
      (⊤ : Submodule O⟦X⟧ (TateTwist O u hu j M))).restrictScalars O) =
      (σX • (⊤ : Submodule O⟦X⟧ M)).restrictScalars O := by
    ext m; simp only [Submodule.mem_map, Submodule.restrictScalars_mem,
      Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
    exact ⟨fun ⟨_, ⟨x, rfl⟩, h⟩ ↦ ⟨x.ofTateTwist, h⟩, fun ⟨n, hn⟩ ↦
      ⟨(PowerSeries.X : O⟦X⟧) • toTateTwist O u hu j n, ⟨_, rfl⟩, by
        change ((PowerSeries.X : O⟦X⟧) • toTateTwist O u hu j n).ofTateTwist = m
        rw [ofTateTwist_smul, ofTateTwist_toTateTwist]; exact hn⟩⟩
  have hσ_eq : (σX • (⊤ : Submodule O⟦X⟧ M)).restrictScalars O =
      (g • (⊤ : Submodule O⟦X⟧ M)).restrictScalars O := by
    have hσ : σX = PowerSeries.C ((u ^ j : Oˣ) : O) * g := tateTwistAlgEquiv_X_eq_mul_sub u hu j
    have hinv : PowerSeries.C ((u ^ (-j) : Oˣ) : O) * σX = g := by
      rw [hσ, ← mul_assoc, ← map_mul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
        Units.val_one, map_one, one_mul]
    ext m; simp only [Submodule.restrictScalars_mem, Submodule.mem_smul_pointwise_iff_exists,
      Submodule.mem_top, true_and]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨PowerSeries.C ((u ^ j : Oˣ) : O) • n, by rw [← hn, hσ, mul_smul,
        smul_comm]⟩, fun ⟨n, hn⟩ ↦ ⟨PowerSeries.C ((u ^ (-j) : Oˣ) : O) • n, by rw [← hn,
        ← mul_smul, mul_comm σX, hinv]⟩⟩
  exact Submodule.Quotient.equiv
    (((PowerSeries.X : O⟦X⟧) • (⊤ : Submodule O⟦X⟧ (TateTwist O u hu j M))).restrictScalars O)
    ((g • (⊤ : Submodule O⟦X⟧ M)).restrictScalars O) fBase (hX_map.trans hσ_eq)

/-- Canonical `O`-linear isomorphism identifying the invariants `(TateTwist O u hu j M)^Γ`
(`Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M) X`) with
`Submodule.torsionBy O⟦X⟧ M (1 + X - C (u ^ (-j)))`. -/
noncomputable def torsionByXTateTwistEquiv :
    Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M) (PowerSeries.X : O⟦X⟧) ≃ₗ[O]
      Submodule.torsionBy O⟦X⟧ M (1 + PowerSeries.X - PowerSeries.C ((u ^ (-j) : Oˣ) : O)) :=
  { toFun x := ⟨x.1.ofTateTwist, by
      rw [Submodule.mem_torsionBy_iff]
      have hx' : (PowerSeries.C ((u ^ j : Oˣ) : O) *
          (1 + PowerSeries.X - PowerSeries.C ((u ^ (-j) : Oˣ) : O))) • x.1.ofTateTwist = 0 :=
        tateTwistAlgEquiv_X_eq_mul_sub u hu j ▸ congrArg TateTwist.ofTateTwist
          ((Submodule.mem_torsionBy_iff _ _).mp x.2)
      have hmul := congrArg (PowerSeries.C ((u ^ (-j) : Oˣ) : O) • ·) hx'
      rwa [smul_zero, ← mul_smul, ← mul_assoc, ← map_mul, ← Units.val_mul, ← zpow_add,
        neg_add_cancel, zpow_zero, Units.val_one, map_one, one_mul] at hmul⟩,
    invFun y := ⟨toTateTwist O u hu j y.1, (Submodule.mem_torsionBy_iff _ _).mpr <| TateTwist.ext
      (by rw [ofTateTwist_smul, ofTateTwist_toTateTwist, ofTateTwist_zero,
        tateTwistAlgEquiv_X_eq_mul_sub, mul_smul, (Submodule.mem_torsionBy_iff _ _).mp y.2,
        smul_zero])⟩,
    left_inv x := Subtype.ext (toTateTwist_ofTateTwist O u hu j x.1),
    right_inv y := Subtype.ext (ofTateTwist_toTateTwist O u hu j y.1),
    map_add' _ _ := rfl, map_smul' _ _ := rfl }

end CoinvariantInvariantsEquiv

section EulerCharacteristicAndCofiniteness

private lemma finite_and_natCard_of_length_ne_top_dvr (O : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Finite (ResidueField O)] (N : Type*) [AddCommGroup N]
    [Module O N] (hN : Module.length O N ≠ ⊤) :
    Finite N ∧ Nat.card N = Nat.card (ResidueField O) ^ (Module.length O N).toNat := by
  have ⟨_, htor⟩ := length_ne_top_iff_finite_and_isTorsion_dvr.mp hN
  exact ⟨finite_of_isTorsion_of_dvr htor, natCard_eq_natCard_residueField_pow_length_dvr htor⟩

private lemma natCard_quotient_span_dvr (O : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {c : O} (hc : c ≠ 0) :
    Nat.card (O ⧸ Ideal.span {c}) =
      Nat.card (ResidueField O) ^ (IsDiscreteValuationRing.addVal O c).toNat := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨n, v, hv⟩ := IsDiscreteValuationRing.associated_pow_irreducible hc hϖ
  have hspan : Ideal.span {c} = maximalIdeal O ^ n := by
    rw [Ideal.span_singleton_eq_span_singleton.mpr ⟨v, hv⟩,
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.span_singleton_pow]
  rw [Nat.card_congr (Ideal.quotEquivOfEq hspan).toEquiv,
    TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow,
    IsDiscreteValuationRing.addVal_def c v⁻¹ hϖ n (by
      rw [← mul_one c, ← Units.mul_inv v, ← mul_assoc, hv, mul_comm]), ENat.toNat_natCast]

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O) (j : ℤ)
  {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]

private lemma tateTwist_tor_char (hM : Module.IsTorsion O⟦X⟧ M) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f}) :
    Module.IsTorsion O⟦X⟧ (TateTwist O u hu j M) ∧
      TauCeti.Iwasawa.charIdeal O⟦X⟧ (TateTwist O u hu j M) =
        Ideal.span {tateTwistAlgEquiv O u hu (-j) f} :=
  ⟨(isTorsion_tateTwist_iff O u hu j M).mpr hM,
   by rw [charIdeal_tateTwist_eq_map, hchar, Ideal.map_span, Set.image_singleton]; rfl⟩

section TwistedXEuler

/-- **Finiteness of twisted coinvariants and invariants** (and vanishing of `M(j)^Γ` when
`M` is pseudo-null-free): if `O` is a complete DVR with finite residue field, `M` is finitely
generated torsion over `O⟦X⟧` with `charIdeal O⟦X⟧ M = Ideal.span {f}`, and
`constantCoeff (tateTwistAlgEquiv O u hu (-j) f) ≠ 0`, then both `M(j)_Γ` and `M(j)^Γ` are
`Finite`, and `Subsingleton (M(j)^Γ)` holds whenever `PseudoNullFree O⟦X⟧ M`. -/
theorem finite_coinvariant_and_invariant_tateTwist [Finite (ResidueField O)]
    [Module.Finite O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f})
    (hfj : PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu (-j) f) ≠ 0) :
    Finite (QuotSMulTop (PowerSeries.X : O⟦X⟧) (TateTwist O u hu j M)) ∧
      Finite (Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M) (PowerSeries.X : O⟦X⟧)) ∧
      (PseudoNullFree O⟦X⟧ M →
        Subsingleton (Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M) (PowerSeries.X : O⟦X⟧))) := by
  let _ : Module O M := Module.compHom M (PowerSeries.C : O →+* O⟦X⟧)
  let _ : IsScalarTower O O⟦X⟧ M := ⟨fun r g m ↦ by
    rw [Algebra.smul_def, PowerSeries.algebraMap_eq, mul_smul]; rfl⟩
  obtain ⟨hT, hcharT⟩ := tateTwist_tor_char u hu j hM hchar
  have hlen := eulerChar_length_enat_eq_addVal_constantCoeff hT hcharT hfj
  refine ⟨(finite_and_natCard_of_length_ne_top_dvr O _ hlen.2.2).1,
    (finite_and_natCard_of_length_ne_top_dvr O _ hlen.2.1).1, fun hPNF ↦ ?_⟩
  have : PseudoNullFree O⟦X⟧ (TateTwist O u hu j M) :=
    (pseudoNullFree_tateTwist_iff O u hu j M).mpr hPNF
  exact subsingleton_torsionBy_X_of_pseudoNullFree hT hcharT hfj

/-- **Euler characteristic length formula for Tate twists (`ℕ∞`)**:
`length O (M(j)_Γ) = length O (M(j)^Γ) + addVal O (constantCoeff (σ_{-j} f))`. -/
theorem eulerChar_length_enat_tateTwist_eq [Module O M] [IsScalarTower O O⟦X⟧ M]
    [Module.Finite O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M)
    {f : O⟦X⟧} (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f})
    (hfj : PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu (-j) f) ≠ 0) :
    Module.length O (QuotSMulTop (PowerSeries.X : O⟦X⟧) (TateTwist O u hu j M)) =
      Module.length O (Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M) (PowerSeries.X : O⟦X⟧)) +
        IsDiscreteValuationRing.addVal O
          (PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu (-j) f)) :=
  (eulerChar_length_enat_eq_addVal_constantCoeff (tateTwist_tor_char u hu j hM hchar).1
    (tateTwist_tor_char u hu j hM hchar).2 hfj).1

/-- **Euler characteristic length formula for Tate twists (`ℕ`)**:
`(length O (M(j)_Γ)).toNat =
  (length O (M(j)^Γ)).toNat + (addVal O (constantCoeff (σ_{-j} f))).toNat`. -/
theorem eulerChar_length_tateTwist_eq [Module O M] [IsScalarTower O O⟦X⟧ M]
    [Module.Finite O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M)
    {f : O⟦X⟧} (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f})
    (hfj : PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu (-j) f) ≠ 0) :
    (Module.length O (QuotSMulTop (PowerSeries.X : O⟦X⟧) (TateTwist O u hu j M))).toNat =
      (Module.length O (Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M)
        (PowerSeries.X : O⟦X⟧))).toNat +
      (IsDiscreteValuationRing.addVal O
        (PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu (-j) f))).toNat :=
  eulerChar_length_eq_addVal_constantCoeff (tateTwist_tor_char u hu j hM hchar).1
    (tateTwist_tor_char u hu j hM hchar).2 hfj

/-- **Exact Euler-characteristic cardinality formula for Tate twists**:
`Nat.card (M(j)_Γ) = Nat.card (M(j)^Γ) * Nat.card (O ⧸ Ideal.span {constantCoeff (σ_{-j} f)})`. -/
theorem natCard_quotSMulTop_tateTwist_eq [Finite (ResidueField O)] [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f})
    (hfj : PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu (-j) f) ≠ 0) :
    Nat.card (QuotSMulTop (PowerSeries.X : O⟦X⟧) (TateTwist O u hu j M)) =
      Nat.card (Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M) (PowerSeries.X : O⟦X⟧)) *
        Nat.card (O ⧸ Ideal.span
          {PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu (-j) f)}) := by
  let _ : Module O M := Module.compHom M (PowerSeries.C : O →+* O⟦X⟧)
  let _ : IsScalarTower O O⟦X⟧ M := ⟨fun r g m ↦ by
    rw [Algebra.smul_def, PowerSeries.algebraMap_eq, mul_smul]; rfl⟩
  obtain ⟨hT, hcharT⟩ := tateTwist_tor_char u hu j hM hchar
  have hlen := eulerChar_length_enat_eq_addVal_constantCoeff hT hcharT hfj
  rw [(finite_and_natCard_of_length_ne_top_dvr O _ hlen.2.2).2,
    (finite_and_natCard_of_length_ne_top_dvr O _ hlen.2.1).2, natCard_quotient_span_dvr O hfj,
    eulerChar_length_eq_addVal_constantCoeff hT hcharT hfj, pow_add]

/-- When `M` is pseudo-null-free and `constantCoeff (σ_{-j} f) ≠ 0`, `M(j)^Γ` is trivial and
`Nat.card (M(j)_Γ) = Nat.card (O ⧸ Ideal.span {constantCoeff (σ_{-j} f)})`. -/
theorem natCard_quotSMulTop_tateTwist_eq_of_pseudoNullFree [Finite (ResidueField O)]
    [Module.Finite O⟦X⟧ M] [PseudoNullFree O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f})
    (hfj : PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu (-j) f) ≠ 0) :
    Nat.card (QuotSMulTop (PowerSeries.X : O⟦X⟧) (TateTwist O u hu j M)) =
      Nat.card (O ⧸ Ideal.span
        {PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu (-j) f)}) := by
  have : Subsingleton (Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M) (PowerSeries.X : O⟦X⟧)) :=
    (finite_coinvariant_and_invariant_tateTwist u hu j hM hchar hfj).2.2 inferInstance
  rw [natCard_quotSMulTop_tateTwist_eq u hu j hM hchar hfj, Nat.card_unique, one_mul]

/-- **Cofiniteness of finite-coinvariant / finite-invariant Tate twists**:
if `O` is a complete DVR with finite residue field, `u : Oˣ` has infinite order, and `M` is
finitely generated torsion over `O⟦X⟧`, then for all but finitely many `j : ℤ`, both
`(TateTwist O u hu j M)_Γ` and `(TateTwist O u hu j M)^Γ` are finite. -/
theorem cofinite_finite_coinvariant_tateTwist [Finite (ResidueField O)]
    (hu_inf : ∀ n : ℕ, 0 < n → u ^ n ≠ 1) [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) :
    Set.Finite {j : ℤ |
      ¬ Finite (QuotSMulTop (PowerSeries.X : O⟦X⟧) (TateTwist O u hu j M)) ∨
      ¬ Finite (Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M) (PowerSeries.X : O⟦X⟧))} := by
  classical
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  let P := TauCeti.Iwasawa.charPoly O M
  let f := PowerSeries.C (ϖ ^ TauCeti.Iwasawa.muInvariant O M) * (P : O⟦X⟧)
  have hchar := TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly hϖ hM
  have hinj : Function.Injective (fun j : ℤ ↦ ((u ^ (-j) : Oˣ) : O) - 1) := fun j₁ j₂ h12 ↦ by
    have hdiff : u ^ (j₂ - j₁) = 1 := by
      have := congrArg (· * u ^ j₂) (Units.ext (sub_left_inj.mp h12))
      rwa [← zpow_add, ← zpow_add, neg_add_cancel, zpow_zero, add_comm (-j₁) j₂, ← sub_eq_add_neg]
        at this
    by_contra hne; rcases Int.lt_trichotomy (j₂ - j₁) 0 with h | h | h
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.neg_nonneg.mpr h.le)
      exact hu_inf n (by omega) (by rw [← zpow_natCast, ← hn, zpow_neg, hdiff, inv_one])
    · exact sub_ne_zero.mpr (Ne.symm hne) h
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h.le
      exact hu_inf n (by omega) (by rwa [hn, zpow_natCast] at hdiff)
  refine ((P.roots.toFinset.finite_toSet).preimage hinj.injOn).subset fun j hj ↦ ?_
  by_contra hjS
  have hfj : PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu (-j) f) ≠ 0 := by
    simp only [f, map_mul, tateTwistAlgEquiv_C, PowerSeries.constantCoeff_C,
      constantCoeff_tateTwistAlgEquiv_coe_poly]
    exact mul_ne_zero (pow_ne_zero _ hϖ.ne_zero) fun hev ↦ hjS (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (TauCeti.Iwasawa.monic_charPoly : P.Monic).ne_zero).mpr hev))
  have hfin := finite_coinvariant_and_invariant_tateTwist u hu j hM hchar hfj
  exact hj.elim (fun h ↦ h hfin.1) (fun h ↦ h hfin.2.1)

end TwistedXEuler

/-- **Rational Herbrand quotient formula for Tate twists**:
`(#M(j)_Γ : ℚ) / #M(j)^Γ = #(O / (constantCoeff (σ_{-j} f)))`. -/
theorem herbrandRatio_tateTwist_eq [Finite (ResidueField O)] [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f})
    (hfj : PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu (-j) f) ≠ 0) :
    (Nat.card (QuotSMulTop (PowerSeries.X : O⟦X⟧) (TateTwist O u hu j M)) : ℚ) /
        Nat.card (Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M) (PowerSeries.X : O⟦X⟧)) =
      Nat.card (O ⧸ Ideal.span {PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu (-j) f)}) := by
  have : Finite (Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M) (PowerSeries.X : O⟦X⟧)) :=
    (finite_coinvariant_and_invariant_tateTwist u hu j hM hchar hfj).2.1
  have hpos : (Nat.card (Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M)
      (PowerSeries.X : O⟦X⟧)) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [natCard_quotSMulTop_tateTwist_eq u hu j hM hchar hfj, Nat.cast_mul,
    mul_div_cancel_left₀ _ hpos]

end EulerCharacteristicAndCofiniteness

/-- **$p$-adic norm Herbrand quotient formula for Tate twists over $\mathbb{Z}_p$**:
`(#M(j)_Γ : ℝ) / #M(j)^Γ = ‖constantCoeff (σ_{-j} f)‖⁻¹`. -/
theorem padicInt_herbrandRatio_tateTwist_eq (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ)
    (hu : (u : ℤ_[p]) - 1 ∈ maximalIdeal ℤ_[p]) (j : ℤ) {M : Type*} [AddCommGroup M]
    [Module ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M] (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M)
    {f : ℤ_[p]⟦X⟧} (hchar : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M = Ideal.span {f})
    (hfj : PowerSeries.constantCoeff (tateTwistAlgEquiv ℤ_[p] u hu (-j) f) ≠ 0) :
    (Nat.card (QuotSMulTop (PowerSeries.X : ℤ_[p]⟦X⟧) (TateTwist ℤ_[p] u hu j M)) : ℝ) /
        Nat.card (Submodule.torsionBy ℤ_[p]⟦X⟧ (TateTwist ℤ_[p] u hu j M)
          (PowerSeries.X : ℤ_[p]⟦X⟧)) =
      ‖PowerSeries.constantCoeff (tateTwistAlgEquiv ℤ_[p] u hu (-j) f)‖⁻¹ := by
  have hq := congrArg ((↑) : ℚ → ℝ) (herbrandRatio_tateTwist_eq u hu j hM hchar hfj)
  simp only [Rat.cast_div, Rat.cast_natCast] at hq
  rw [hq, PadicInt.natCard_quotient_span hfj, PadicInt.norm_eq_zpow_neg_valuation hfj,
    ← zpow_neg, neg_neg, zpow_natCast, Nat.cast_pow]

end CoinvariantsAndEuler

/-! ### 3. Level-`n` (`Γ_n`, `ω_{p,n}`) Twisted Euler-Quotient Theorems -/

section LevelEulerQuotient

private lemma mk_swap_eq {A : Type*} [CommRing A] [IsDomain A] {g ω : A} (hg : g ≠ 0)
    {a₁ a₂ b₁ b₂ : A} (ha : Ideal.Quotient.mk (Ideal.span {g}) a₁ =
      Ideal.Quotient.mk (Ideal.span {g}) a₂) (h₁ : ω * a₁ = g * b₁) (h₂ : ω * a₂ = g * b₂) :
    Ideal.Quotient.mk (Ideal.span {ω}) b₁ = Ideal.Quotient.mk (Ideal.span {ω}) b₂ := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp ha)
  refine Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨c, mul_left_cancel₀ hg ?_⟩)
  calc g * (b₁ - b₂) = ω * a₁ - ω * a₂ := by rw [mul_sub, h₁, h₂]
    _ = ω * (g * c) := by rw [← mul_sub, hc]
    _ = g * (ω * c) := by ring

private lemma exists_mul_of_mem_torsionBy {A : Type*} [CommRing A] {u v : A}
    (x : Submodule.torsionBy A (A ⧸ Ideal.span {u}) v) : ∃ b : A, v * Quotient.out x.1 = u * b :=
  Ideal.mem_span_singleton.mp <| Ideal.Quotient.eq_zero_iff_mem.mp <| by
    have hx := (Submodule.mem_torsionBy_iff v x.1).mp x.2
    rwa [← Quotient.out_eq x.1, Algebra.smul_def] at hx

private noncomputable def torsionByQuotSpanComm {A : Type*} [CommRing A] [IsDomain A]
    {g ω : A} (hg : g ≠ 0) (hω : ω ≠ 0) :
    Submodule.torsionBy A (A ⧸ Ideal.span {g}) ω ≃ₗ[A]
      Submodule.torsionBy A (A ⧸ Ideal.span {ω}) g := by
  classical
  let w (x : Submodule.torsionBy A (A ⧸ Ideal.span {g}) ω) : A :=
    (exists_mul_of_mem_torsionBy x).choose
  have hw (x) : ω * Quotient.out x.1 = g * w x := (exists_mul_of_mem_torsionBy x).choose_spec
  let w' (y : Submodule.torsionBy A (A ⧸ Ideal.span {ω}) g) : A :=
    (exists_mul_of_mem_torsionBy y).choose
  have hw' (y) : g * Quotient.out y.1 = ω * w' y := (exists_mul_of_mem_torsionBy y).choose_spec
  let fwd : Submodule.torsionBy A (A ⧸ Ideal.span {g}) ω →
      Submodule.torsionBy A (A ⧸ Ideal.span {ω}) g := fun x ↦
    ⟨Ideal.Quotient.mk (Ideal.span {ω}) (w x), (Submodule.mem_torsionBy_iff g _).mpr <|
      Ideal.Quotient.eq_zero_iff_mem.mpr <| Ideal.mem_span_singleton.mpr ⟨Quotient.out x.1, by
        change g * w x = ω * Quotient.out x.1; exact (hw x).symm⟩⟩
  let bwd : Submodule.torsionBy A (A ⧸ Ideal.span {ω}) g →
      Submodule.torsionBy A (A ⧸ Ideal.span {g}) ω := fun y ↦
    ⟨Ideal.Quotient.mk (Ideal.span {g}) (w' y), (Submodule.mem_torsionBy_iff ω _).mpr <|
      Ideal.Quotient.eq_zero_iff_mem.mpr <| Ideal.mem_span_singleton.mpr ⟨Quotient.out y.1, by
        change ω * w' y = g * Quotient.out y.1; exact (hw' y).symm⟩⟩
  refine ⟨⟨⟨fwd, fun x y ↦ Subtype.ext ?_⟩, fun r x ↦ Subtype.ext ?_⟩, bwd,
    fun x ↦ Subtype.ext ?_, fun y ↦ Subtype.ext ?_⟩
  · exact mk_swap_eq hg (a₁ := Quotient.out (x + y).1) (a₂ := Quotient.out x.1 + Quotient.out y.1)
      (by rw [Ideal.Quotient.mk_out, map_add, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out]; rfl)
      (hw (x + y)) (by dsimp only; rw [mul_add, hw x, hw y]; ring)
  · exact mk_swap_eq hg (a₁ := Quotient.out (r • x).1) (a₂ := r * Quotient.out x.1)
      (by rw [Ideal.Quotient.mk_out, map_mul, Ideal.Quotient.mk_out]; rfl)
      (hw (r • x))
      (by dsimp only; rw [RingHom.id_apply, smul_eq_mul, mul_left_comm ω r, hw x]; ring)
  · exact (mk_swap_eq hω (Ideal.Quotient.mk_out (fwd x).1) (hw' (fwd x)) (hw x).symm).trans
      (Ideal.Quotient.mk_out x.1)
  · exact (mk_swap_eq hg (Ideal.Quotient.mk_out (bwd y).1) (hw (bwd y)) (hw' y).symm).trans
      (Ideal.Quotient.mk_out y.1)

private noncomputable def levelQuotAlgEquiv (p : ℕ) [Fact p.Prime] {O : Type*} [CommRing O]
    [IsLocalRing O] (hp : (p : O) ∈ maximalIdeal O) [IsAdicComplete (maximalIdeal O) O]
    (n : ℕ) : (O⟦X⟧ ⧸ Ideal.span {omegaSeries p O n}) ≃ₐ[O]
      MonoidAlgebra O (Multiplicative (ZMod (p ^ n))) :=
  (Ideal.quotientEquivAlgOfEq O
    (congrArg (fun x ↦ Ideal.span {x}) (omegaSeries_eq_one_add_X_pow_sub_one p O n))).trans
    (TauCeti.Iwasawa.levelEquiv hp n)

private lemma det_mulLeft_levelQuot (p : ℕ) [Fact p.Prime] {O : Type*} [CommRing O]
    [IsLocalRing O] (hp : (p : O) ∈ maximalIdeal O) [IsAdicComplete (maximalIdeal O) O]
    (n : ℕ) (g : O⟦X⟧) :
    let R_n := O⟦X⟧ ⧸ Ideal.span {omegaSeries p O n}
    LinearMap.det (LinearMap.mulLeft O (Ideal.Quotient.mk (Ideal.span {omegaSeries p O n}) g) :
        R_n →ₗ[O] R_n) = Algebra.norm O (TauCeti.Iwasawa.levelCoordinate hp n g) := by
  let e := levelQuotAlgEquiv p hp n
  have hconj : e.toLinearEquiv.toLinearMap ∘ₗ
      LinearMap.mulLeft O (Ideal.Quotient.mk (Ideal.span {omegaSeries p O n}) g) ∘ₗ
      e.toLinearEquiv.symm.toLinearMap =
      Algebra.lmul O _ (TauCeti.Iwasawa.levelCoordinate hp n g) := by
    refine LinearMap.ext fun y ↦ ?_
    change e (Ideal.Quotient.mk (Ideal.span {omegaSeries p O n}) g * e.symm y) =
      TauCeti.Iwasawa.levelCoordinate hp n g * y
    rw [map_mul, AlgEquiv.apply_symm_apply, show e (Ideal.Quotient.mk _ g) =
      TauCeti.Iwasawa.levelCoordinate hp n g from TauCeti.Iwasawa.levelEquiv_mk hp n g]
  rw [Algebra.norm_apply, ← hconj]
  exact (LinearMap.det_conj (LinearMap.mulLeft O _) e.toLinearEquiv).symm

private lemma quotient_omegaSeries_torsionBy_and_quotSMulTop (p : ℕ) [Fact p.Prime] {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    (hp : (p : O) ∈ maximalIdeal O) [Finite (ResidueField O)] (n : ℕ) {g : O⟦X⟧}
    (hg : g ≠ 0) :
    (Finite (Submodule.torsionBy O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {g}) (omegaSeries p O n)) ↔
        Algebra.norm O (TauCeti.Iwasawa.levelCoordinate hp n g) ≠ 0) ∧
      (Finite (QuotSMulTop (omegaSeries p O n) (O⟦X⟧ ⧸ Ideal.span {g})) ↔
        Algebra.norm O (TauCeti.Iwasawa.levelCoordinate hp n g) ≠ 0) ∧
      (Algebra.norm O (TauCeti.Iwasawa.levelCoordinate hp n g) ≠ 0 →
        Subsingleton (Submodule.torsionBy O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {g}) (omegaSeries p O n)) ∧
        Nat.card (QuotSMulTop (omegaSeries p O n) (O⟦X⟧ ⧸ Ideal.span {g})) =
          Nat.card (O ⧸ Ideal.span
            {Algebra.norm O (TauCeti.Iwasawa.levelCoordinate hp n g)})) := by
  let ω := omegaSeries p O n
  have hω : ω ≠ 0 := fun h0 ↦ by
    rw [show ω = ((omegaPoly p O n : O[X]) : O⟦X⟧) from (coe_omegaPoly p O n).symm] at h0
    exact (monic_omegaPoly p O n).ne_zero (Polynomial.coe_eq_zero_iff.mp h0)
  let R_n := O⟦X⟧ ⧸ Ideal.span {ω}
  let φ : R_n →ₗ[O] R_n := LinearMap.mulLeft O (Ideal.Quotient.mk (Ideal.span {ω}) g)
  let e := levelQuotAlgEquiv p hp n
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  let bMA := MonoidAlgebra.basis (Multiplicative (ZMod (p ^ n))) O
  have : Module.Free O (MonoidAlgebra O (Multiplicative (ZMod (p ^ n)))) :=
    Module.Free.of_basis bMA
  have : Module.Finite O (MonoidAlgebra O (Multiplicative (ZMod (p ^ n)))) :=
    Module.Finite.of_basis bMA
  have : Module.Free O R_n := Module.Free.of_equiv e.symm.toLinearEquiv
  have : Module.Finite O R_n := Module.Finite.equiv e.symm.toLinearEquiv
  have hdet : φ.det = Algebra.norm O (TauCeti.Iwasawa.levelCoordinate hp n g) :=
    det_mulLeft_levelQuot p hp n g
  let eTor := torsionByQuotSpanComm (A := O⟦X⟧) hg hω
  let eCok := quotSMulTopQuotSpanMulLeftEquiv O g ω
  have hker_eq : (Submodule.torsionBy O⟦X⟧ R_n g).restrictScalars O = LinearMap.ker φ := by
    ext x; simp [φ, Submodule.mem_torsionBy_iff]; rfl
  have hker_iff : LinearMap.ker φ = ⊥ ↔ φ.det ≠ 0 :=
    not_ne_iff.symm.trans (not_iff_not.mpr LinearMap.det_eq_zero_iff_ker_ne_bot).symm
  have : Infinite O := TauCeti.IsDiscreteValuationRing.infinite
  have hbot_of_ne (hne : φ.det ≠ 0) : Submodule.torsionBy O⟦X⟧ R_n g = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun x hx ↦ (Submodule.mem_bot _).mp <|
      (hker_iff.mpr hne) ▸ (show x ∈ LinearMap.ker φ from hker_eq ▸ hx)
  have htor_fin_iff : Finite (Submodule.torsionBy O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {g}) ω) ↔
      φ.det ≠ 0 := by
    rw [Equiv.finite_iff eTor.toEquiv]; refine ⟨fun hfin ↦ ?_, fun hne ↦ ?_⟩
    · by_contra h0
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h0)
      have : Module.IsTorsionFree O R_n := (bMA.map e.symm.toLinearEquiv).isTorsionFree
      have hx_mem (r : O) :
          r • x ∈ Submodule.torsionBy O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {ω}) g :=
        hker_eq.ge (Submodule.smul_mem (LinearMap.ker φ) r hx)
      have hinj : Function.Injective (fun r : O ↦
          (⟨r • x, hx_mem r⟩ : Submodule.torsionBy O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {ω}) g)) :=
        fun r₁ r₂ h12 ↦ sub_eq_zero.mp <| (smul_eq_zero.mp
          (by rw [sub_smul, sub_eq_zero]; exact congrArg Subtype.val h12)).resolve_right hx0
      exact False.elim (not_finite_iff_infinite.mpr (Infinite.of_injective _ hinj) hfin)
    · have : Subsingleton (Submodule.torsionBy O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {ω}) g) :=
        Submodule.subsingleton_iff_eq_bot.mpr (hbot_of_ne hne)
      exact inferInstance
  have hfit : TauCeti.fittingIdeal O (R_n ⧸ LinearMap.range φ) 0 = Ideal.span {φ.det} :=
    LinearMap.fittingIdeal_coker_zero_eq_span_det φ
  have hcok_fin_iff : Finite (QuotSMulTop ω (O⟦X⟧ ⧸ Ideal.span {g})) ↔ φ.det ≠ 0 := by
    rw [Equiv.finite_iff eCok.toEquiv]; refine ⟨fun hfin ↦ ?_, fun hne ↦ ?_⟩
    · by_contra h0
      have hntor := fittingIdeal_zero_eq_bot_iff_not_isTorsion.mp (by
        rw [hfit, h0, Ideal.span_singleton_zero])
      rw [Module.IsTorsion] at hntor; push Not at hntor; obtain ⟨q, hq⟩ := hntor
      have hinj : Function.Injective (fun r : O ↦ r • q) := fun r₁ r₂ h12 ↦ by
        by_contra hne
        exact hq ⟨r₁ - r₂, mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr hne)⟩
          (by simpa [Submonoid.smul_def, sub_smul] using sub_eq_zero.mpr h12)
      exact False.elim (not_finite_iff_infinite.mpr (Infinite.of_injective _ hinj) hfin)
    · exact (natCard_quotient_fittingIdeal_zero_dvr (fittingIdeal_zero_ne_bot_iff_isTorsion.mp
        (by rwa [hfit, ne_eq, Ideal.span_singleton_eq_bot]))).1
  refine ⟨hdet ▸ htor_fin_iff, hdet ▸ hcok_fin_iff, fun hne ↦ ?_⟩
  have : Subsingleton (Submodule.torsionBy O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {ω}) g) :=
    Submodule.subsingleton_iff_eq_bot.mpr (hbot_of_ne (hdet ▸ hne))
  have hcard := (natCard_quotient_fittingIdeal_zero_dvr (fittingIdeal_zero_ne_bot_iff_isTorsion.mp
    (by rw [hfit, hdet, ne_eq, Ideal.span_singleton_eq_bot]; exact hne))).2
  rw [hfit, hdet] at hcard
  exact ⟨Equiv.subsingleton eTor.toEquiv, (Nat.card_congr eCok.toEquiv).trans hcard⟩

private lemma natCard_quotient_span_prod_dvr {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ι : Type*} [Fintype ι] {c : ι → O} (hc : ∀ i, c i ≠ 0) :
    Nat.card (O ⧸ Ideal.span {∏ i : ι, c i}) = ∏ i : ι, Nat.card (O ⧸ Ideal.span {c i}) := by
  classical
  have hsum (s : Finset ι) (hs : ∀ i ∈ s, IsDiscreteValuationRing.addVal O (c i) ≠ ⊤) :
      (∑ i ∈ s, IsDiscreteValuationRing.addVal O (c i)).toNat =
        ∑ i ∈ s, (IsDiscreteValuationRing.addVal O (c i)).toNat := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have hne : ∑ x ∈ s, IsDiscreteValuationRing.addVal O (c x) ≠ ⊤ :=
        WithTop.sum_ne_top.mpr fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        ENat.toNat_add (hs i (Finset.mem_insert_self _ _)) hne,
        ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)]
  rw [natCard_quotient_span_dvr O (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hc i),
    addVal_prod_eq_sum Finset.univ,
    hsum Finset.univ fun i _ ↦ IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr (hc i),
    ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ ↦ (natCard_quotient_span_dvr O (hc i)).symm

private lemma level_torsionBy_and_quotSMulTop_of_torsion (p : ℕ) [Fact p.Prime] {O M : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    (hp : (p : O) ∈ maximalIdeal O) [Finite (ResidueField O)] [AddCommGroup M] [Module O⟦X⟧ M]
    [Module.Finite O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f}) (n : ℕ) :
    (Finite (Submodule.torsionBy O⟦X⟧ M (omegaSeries p O n)) ↔
        Algebra.norm O (TauCeti.Iwasawa.levelCoordinate hp n f) ≠ 0) ∧
      (Finite (QuotSMulTop (omegaSeries p O n) M) ↔
        Algebra.norm O (TauCeti.Iwasawa.levelCoordinate hp n f) ≠ 0) ∧
      (Finite (Submodule.torsionBy O⟦X⟧ M (omegaSeries p O n)) →
        (Nat.card (QuotSMulTop (omegaSeries p O n) M) : ℚ) /
            Nat.card (Submodule.torsionBy O⟦X⟧ M (omegaSeries p O n)) =
          Nat.card (O ⧸ Ideal.span {Algebra.norm O (TauCeti.Iwasawa.levelCoordinate hp n f)})) := by
  classical
  obtain ⟨ι, _, g, hg_ne, ⟨v, hv⟩, ψ, hψ⟩ := exists_pseudoIso_pi_quotient_span hM hchar
  have hv_unit : IsUnit (Algebra.norm O (TauCeti.Iwasawa.levelCoordinate hp n (v : O⟦X⟧))) :=
    (v.isUnit.map (TauCeti.Iwasawa.levelCoordinate hp n)).map (Algebra.norm O)
  have hu : Algebra.norm O (TauCeti.Iwasawa.levelCoordinate hp n f) * (hv_unit.unit : O) =
      ∏ i : ι, Algebra.norm O (TauCeti.Iwasawa.levelCoordinate hp n (g i)) := by
    rw [hv_unit.unit_spec, ← map_mul, ← map_mul, hv, map_prod, map_prod]
  let Q (i : ι) := O⟦X⟧ ⧸ Ideal.span {g i}
  let ω := omegaSeries p O n
  have hdim : ringKrullDim O⟦X⟧ = 2 := TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing
  have hnorm_iff : Algebra.norm O (TauCeti.Iwasawa.levelCoordinate hp n f) ≠ 0 ↔
      ∀ i : ι, Algebra.norm O (TauCeti.Iwasawa.levelCoordinate hp n (g i)) ≠ 0 := by
    have hprod_ne : Algebra.norm O (TauCeti.Iwasawa.levelCoordinate hp n f) ≠ 0 ↔
        ∏ i : ι, Algebra.norm O (TauCeti.Iwasawa.levelCoordinate hp n (g i)) ≠ 0 := by
      rw [← hu]; exact ⟨fun hf ↦ mul_ne_zero hf hv_unit.ne_zero, fun hm ↦ left_ne_zero_of_mul hm⟩
    rw [hprod_ne, Finset.prod_ne_zero_iff]
    exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩
  have htor_iff : Finite (Submodule.torsionBy O⟦X⟧ M ω) ↔
      Algebra.norm O (TauCeti.Iwasawa.levelCoordinate hp n f) ≠ 0 := by
    rw [hψ.finite_torsionBy_iff hdim ω, Equiv.finite_iff (torsionByPiEquiv ω Q).toEquiv,
      finite_pi_iff, hnorm_iff]
    exact forall_congr' fun i ↦ (quotient_omegaSeries_torsionBy_and_quotSMulTop p hp n (hg_ne i)).1
  have hcok_iff : Finite (QuotSMulTop ω M) ↔
      Algebra.norm O (TauCeti.Iwasawa.levelCoordinate hp n f) ≠ 0 := by
    rw [hψ.finite_quotSMulTop_iff hdim ω, Equiv.finite_iff (quotSMulTopPiEquiv ω Q).toEquiv,
      finite_pi_iff, hnorm_iff]
    exact forall_congr' fun i ↦
      (quotient_omegaSeries_torsionBy_and_quotSMulTop p hp n (hg_ne i)).2.1
  refine ⟨htor_iff, hcok_iff, fun hfin ↦ ?_⟩
  have hnorm_g (i : ι) : Algebra.norm O (TauCeti.Iwasawa.levelCoordinate hp n (g i)) ≠ 0 :=
    hnorm_iff.mp (htor_iff.mp hfin) i
  have htor_E : Nat.card (Submodule.torsionBy O⟦X⟧ (∀ i, Q i) ω) = 1 := by
    rw [Nat.card_congr (torsionByPiEquiv ω Q).toEquiv, Nat.card_pi]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have : Subsingleton (Submodule.torsionBy O⟦X⟧ (Q i) ω) :=
      ((quotient_omegaSeries_torsionBy_and_quotSMulTop p hp n (hg_ne i)).2.2 (hnorm_g i)).1
    exact Nat.card_unique
  have hcok_E : Nat.card (QuotSMulTop ω (∀ i, Q i)) =
      Nat.card (O ⧸ Ideal.span {Algebra.norm O (TauCeti.Iwasawa.levelCoordinate hp n f)}) := by
    rw [TauCeti.natCard_quotSMulTop_pi ω Q, Finset.prod_congr rfl fun i _ ↦
      ((quotient_omegaSeries_torsionBy_and_quotSMulTop p hp n (hg_ne i)).2.2 (hnorm_g i)).2,
      ← natCard_quotient_span_prod_dvr hnorm_g]
    exact Nat.card_congr (Ideal.quotEquivOfEq (Ideal.span_singleton_eq_span_singleton.mpr
      ⟨hv_unit.unit, hu⟩).symm).toEquiv
  rw [hψ.natCard_quotSMulTop_div_natCard_torsionBy_eq hdim ω, htor_E, hcok_E, Nat.cast_one,
    div_one]

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O) (j : ℤ)
  {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]

/-- **Level-`n` finiteness equivalence for twisted invariants and coinvariants**:
both `M(j)[ω_{p,n}]` and `M(j) / ω_{p,n} M(j)` are finite if and only if
`Algebra.norm O (levelCoordinate hp n (σ_{-j} f)) ≠ 0`. -/
theorem finite_coinvariant_and_invariant_tateTwist_level_iff (p : ℕ) [Fact p.Prime]
    (hp : (p : O) ∈ maximalIdeal O) [Finite (ResidueField O)] [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f}) (n : ℕ) :
    (Finite (Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M) (omegaSeries p O n)) ↔
        Algebra.norm O (TauCeti.Iwasawa.levelCoordinate hp n
          (tateTwistAlgEquiv O u hu (-j) f)) ≠ 0) ∧
      (Finite (QuotSMulTop (omegaSeries p O n) (TateTwist O u hu j M)) ↔
        Algebra.norm O (TauCeti.Iwasawa.levelCoordinate hp n
          (tateTwistAlgEquiv O u hu (-j) f)) ≠ 0) :=
  let h := level_torsionBy_and_quotSMulTop_of_torsion p hp
    (tateTwist_tor_char u hu j hM hchar).1 (tateTwist_tor_char u hu j hM hchar).2 n
  ⟨h.1, h.2.1⟩

/-- **Level-`n` twisted Euler-quotient theorem**: whenever `M(j)[ω_{p,n}]` is finite,
`M(j) / ω_{p,n} M(j)` is finite and `(#(M(j) / ω_{p,n} M(j)) : ℚ) / #M(j)[ω_{p,n}]` equals
`#(O / (Algebra.norm O (levelCoordinate hp n (σ_{-j} f))))`. -/
theorem natCard_quotSMulTop_tateTwist_level_div_natCard_torsionBy_eq (p : ℕ) [Fact p.Prime]
    (hp : (p : O) ∈ maximalIdeal O) [Finite (ResidueField O)] [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f}) (n : ℕ)
    (hfin : Finite (Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M) (omegaSeries p O n))) :
    Finite (QuotSMulTop (omegaSeries p O n) (TateTwist O u hu j M)) ∧
      (Nat.card (QuotSMulTop (omegaSeries p O n) (TateTwist O u hu j M)) : ℚ) /
          Nat.card (Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M) (omegaSeries p O n)) =
        Nat.card (O ⧸ Ideal.span {Algebra.norm O (TauCeti.Iwasawa.levelCoordinate hp n
          (tateTwistAlgEquiv O u hu (-j) f))}) :=
  have h := level_torsionBy_and_quotSMulTop_of_torsion p hp
    (tateTwist_tor_char u hu j hM hchar).1 (tateTwist_tor_char u hu j hM hchar).2 n
  ⟨h.2.1.mpr (h.1.mp hfin), h.2.2 hfin⟩

end LevelEulerQuotient

/-! ### 4. Concrete `[Nontrivial]` Witness over `ℤ_[p]⟦X⟧` -/

section PadicWitness

private lemma padicInt_one_add_sq_infinite_order (p : ℕ) [Fact p.Prime] :
    let u : ℤ_[p]ˣ := (TauCeti.unitsPrincipalMk (f := 2) (by decide)
      (⟨1, by simp⟩ : (p : ℤ_[p]) ^ 2 ∣ (1 + (p : ℤ_[p]) ^ 2) - 1) : ℤ_[p]ˣ)
    ∀ n : ℕ, 0 < n → u ^ n ≠ 1 := by
  let up := TauCeti.unitsPrincipalMk (f := 2) (by decide)
    (⟨1, by simp⟩ : (p : ℤ_[p]) ^ 2 ∣ (1 + (p : ℤ_[p]) ^ 2) - 1)
  have hu1 : (up : ℤ_[p]ˣ) ≠ 1 := fun h1 ↦
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : ℤ_[p]) ≠ 0) <| by
      have hval := congrArg Units.val h1
      rwa [TauCeti.coe_unitsPrincipalMk, Units.val_one, add_eq_left, sq_eq_zero_iff] at hval
  exact fun n hn hp ↦ TauCeti.not_isOfFinOrder_of_mem_unitsPrincipal (by decide) (fun _ ↦ le_rfl)
    up.2 hu1 (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hp⟩)

private lemma padicInt_quotient_p_X_finite_and_card (p : ℕ) [Fact p.Prime] :
    Finite (ℤ_[p]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (p : ℤ_[p]), PowerSeries.X}) ∧
      Nat.card (ℤ_[p]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (p : ℤ_[p]), PowerSeries.X}) = p := by
  have h_eq := Ideal.quotEquivOfEq
    (TauCeti.PowerSeries.maximalIdeal_eq_span_C_X (R := ℤ_[p]) PadicInt.irreducible_p).symm
  have hres : (ℤ_[p]⟦X⟧ ⧸ maximalIdeal ℤ_[p]⟦X⟧) ≃ (ℤ_[p] ⧸ maximalIdeal ℤ_[p]) :=
    { toFun := Ideal.Quotient.lift _ ((Ideal.Quotient.mk (maximalIdeal ℤ_[p])).comp
        PowerSeries.constantCoeff) fun _ hx ↦ by simpa [Ideal.Quotient.eq_zero_iff_mem,
          TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff] using hx,
      invFun := Ideal.Quotient.lift _ ((Ideal.Quotient.mk (maximalIdeal ℤ_[p]⟦X⟧)).comp
        PowerSeries.C) fun _ hr ↦ by simpa [Ideal.Quotient.eq_zero_iff_mem,
          TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff] using hr,
      left_inv q := by obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q; simp [Ideal.Quotient.eq,
        TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff, zero_mem],
      right_inv r := by obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r; simp }
  have : Finite (ℤ_[p] ⧸ maximalIdeal ℤ_[p]) := (inferInstance : Finite (ResidueField ℤ_[p]))
  exact ⟨Finite.of_equiv _ (h_eq.toEquiv.trans hres).symm,
    (Nat.card_congr (h_eq.toEquiv.trans hres)).trans (PadicInt.card_residueField p)⟩

private lemma padicInt_quotient_X_infinite_and_nontrivial (p : ℕ) [Fact p.Prime] :
    Nontrivial (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)}) ∧
      Infinite (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)}) := by
  have hA_Zp : (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)}) ≃ ℤ_[p] :=
    { toFun a := PowerSeries.constantCoeff (Quotient.out a),
      invFun r := Ideal.Quotient.mk _ (PowerSeries.C r),
      left_inv a := (Ideal.Quotient.eq.mpr (by
        rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]; simp)).trans (Quotient.out_eq a),
      right_inv r := sub_eq_zero.mp <| by
        have h := Ideal.Quotient.eq.mp (Quotient.out_eq (Ideal.Quotient.mk
          (Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)}) (PowerSeries.C r)))
        rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff] at h; simpa using h }
  exact ⟨Equiv.nontrivial hA_Zp, Infinite.of_injective hA_Zp.symm hA_Zp.symm.injective⟩

private lemma padicInt_one_add_sq_inv_sub_one_val (p : ℕ) [Fact p.Prime] {u : ℤ_[p]ˣ}
    (hu : (u : ℤ_[p]) - 1 ∈ maximalIdeal ℤ_[p]) (hu_val : (u : ℤ_[p]) = 1 + (p : ℤ_[p]) ^ 2) :
    let c : ℤ_[p] := PowerSeries.constantCoeff
      (tateTwistAlgEquiv ℤ_[p] u hu (-1) (PowerSeries.X : ℤ_[p]⟦X⟧))
    c.valuation = 2 ∧ c ≠ 0 := by
  have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hneg_ne : -(((u ^ (-1 : ℤ) : ℤ_[p]ˣ) : ℤ_[p])) ≠ 0 := neg_ne_zero.mpr (Units.ne_zero _)
  have hneg_val : (-(((u ^ (-1 : ℤ) : ℤ_[p]ˣ) : ℤ_[p]))).valuation = 0 := by
    have hnorm := (PadicInt.isUnit_iff (p := p)).mp (IsUnit.neg (Units.isUnit (u ^ (-1 : ℤ))))
    rw [PadicInt.norm_eq_zpow_neg_valuation hneg_ne] at hnorm; by_contra h0
    exact absurd hnorm (ne_of_lt <| (zpow_zero (p : ℝ)) ▸ zpow_lt_zpow_right₀
      (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt) (by omega))
  have hmul : ((u ^ (-1 : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) - 1 =
      -(((u ^ (-1 : ℤ) : ℤ_[p]ˣ) : ℤ_[p])) * ((p : ℤ_[p]) ^ 2) := by
    have h1 : ((u ^ (-1 : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) * (u : ℤ_[p]) = 1 := by
      rw [← Units.val_mul, zpow_neg_one, inv_mul_cancel, Units.val_one]
    have hp2 : (p : ℤ_[p]) ^ 2 = (u : ℤ_[p]) - 1 := by rw [hu_val, add_sub_cancel_left]
    rw [hp2, neg_mul, mul_sub, mul_one, h1]; ring
  rw [tateTwistAlgEquiv_X, constantCoeff_tateTwistSubstParam, hmul]
  exact ⟨by rw [PadicInt.valuation_mul hneg_ne (pow_ne_zero 2 hp_ne), hneg_val, zero_add,
    PadicInt.valuation_pow, PadicInt.valuation_p, mul_one],
      mul_ne_zero hneg_ne (pow_ne_zero 2 hp_ne)⟩

private lemma smul_idealQuotMk_eq_zero {R : Type*} [CommRing R] {I : Ideal R} (r x : R)
    (hrx : r * x ∈ I) : r • Ideal.Quotient.mk I x = 0 := by
  change r • Submodule.Quotient.mk x = 0
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero]; exact hrx

/-- **Concrete `[Nontrivial]` Tate-twist Euler characteristic witness over
$\mathbb{Z}_p\llbracket X \rrbracket$.** For every prime $p$:
1. $u = 1 + p^2 \in \mathbb{Z}_p^\times$ has infinite order (`u ^ n ≠ 1` for `n > 0`),
2. For $M = \Lambda / (X) \times \Lambda / (p, X)$, $\mathrm{char}_\Lambda(M) = (X)$,
3. At $j = 0$, $M(0)_\Gamma$ is infinite, whereas at $j = 1$, $M(1)_\Gamma$ and $M(1)^\Gamma$ are
   finite with `#M(1)^Γ = p`, `#(ℤ_[p] / (u⁻¹ - 1)) = p^2`, and `#M(1)_Γ = p^3`. -/
theorem padicInt_tateTwist_euler_witness (p : ℕ) [Fact p.Prime] :
    let u : ℤ_[p]ˣ := (TauCeti.unitsPrincipalMk (f := 2) (by decide)
      (⟨1, by simp⟩ : (p : ℤ_[p]) ^ 2 ∣ (1 + (p : ℤ_[p]) ^ 2) - 1) : ℤ_[p]ˣ)
    let hu : (u : ℤ_[p]) - 1 ∈ maximalIdeal ℤ_[p] := by
      rw [TauCeti.coe_unitsPrincipalMk, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
      exact ⟨(p : ℤ_[p]), by simp [sq]⟩
    let M : Type := (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)}) ×
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (p : ℤ_[p]), PowerSeries.X})
    let c : ℤ_[p] := PowerSeries.constantCoeff
      (tateTwistAlgEquiv ℤ_[p] u hu (-1) (PowerSeries.X : ℤ_[p]⟦X⟧))
    Nontrivial M ∧
      (∀ n : ℕ, 0 < n → u ^ n ≠ 1) ∧
      TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M = Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)} ∧
      Infinite (QuotSMulTop (PowerSeries.X : ℤ_[p]⟦X⟧) (TateTwist ℤ_[p] u hu 0 M)) ∧
      Finite (QuotSMulTop (PowerSeries.X : ℤ_[p]⟦X⟧) (TateTwist ℤ_[p] u hu 1 M)) ∧
      Finite (Submodule.torsionBy ℤ_[p]⟦X⟧ (TateTwist ℤ_[p] u hu 1 M)
        (PowerSeries.X : ℤ_[p]⟦X⟧)) ∧
      Nat.card (Submodule.torsionBy ℤ_[p]⟦X⟧ (TateTwist ℤ_[p] u hu 1 M)
        (PowerSeries.X : ℤ_[p]⟦X⟧)) = p ∧
      Nat.card (ℤ_[p] ⧸ Ideal.span {c}) = p ^ 2 ∧
      Nat.card (QuotSMulTop (PowerSeries.X : ℤ_[p]⟦X⟧) (TateTwist ℤ_[p] u hu 1 M)) = p ^ 3 := by
  intro u hu M c
  let A := ℤ_[p]⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)}
  let B := ℤ_[p]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (p : ℤ_[p]), PowerSeries.X}
  have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hu_val : (u : ℤ_[p]) = 1 + (p : ℤ_[p]) ^ 2 := TauCeti.coe_unitsPrincipalMk _ _
  obtain ⟨hB_fin, hB_card⟩ := padicInt_quotient_p_X_finite_and_card p
  obtain ⟨hA_nontriv, hA_inf⟩ := padicInt_quotient_X_infinite_and_nontrivial p
  have hB_pn : TauCeti.Iwasawa.IsPseudoNull ℤ_[p]⟦X⟧ B :=
    (isPseudoNull_iff_finite_powerSeries).mpr hB_fin
  have hX_zero {I : Ideal ℤ_[p]⟦X⟧} (hXI : (PowerSeries.X : ℤ_[p]⟦X⟧) ∈ I) (y : ℤ_[p]⟦X⟧ ⧸ I) :
      (PowerSeries.X : ℤ_[p]⟦X⟧) • y = 0 :=
    Quotient.inductionOn y fun _ ↦ smul_idealQuotMk_eq_zero _ _ (Ideal.mul_mem_right _ _ hXI)
  have hX_A0 : ∀ a : A, (PowerSeries.X : ℤ_[p]⟦X⟧) • a = 0 := hX_zero (Ideal.subset_span (by simp))
  have hX_B0 : ∀ b : B, (PowerSeries.X : ℤ_[p]⟦X⟧) • b = 0 := hX_zero (Ideal.subset_span (by simp))
  have hB_tor : Module.IsTorsion ℤ_[p]⟦X⟧ B := hB_pn.isTorsion
  have hM_tor : Module.IsTorsion ℤ_[p]⟦X⟧ M := fun ⟨a, b⟩ ↦ by
    obtain ⟨⟨x₂, hx₂⟩, h₂⟩ := @hB_tor b
    exact ⟨⟨PowerSeries.X * x₂, mul_mem (mem_nonZeroDivisors_of_ne_zero PowerSeries.X_ne_zero)
      hx₂⟩, Prod.ext (by change (PowerSeries.X * x₂) • a = 0; rw [mul_comm, mul_smul, hX_A0,
        smul_zero]) (by change (PowerSeries.X * x₂) • b = 0; rw [mul_smul]; exact
        smul_eq_zero_of_right _ h₂)⟩
  have hM_char : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M =
      Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)} := by
    rw [TauCeti.Iwasawa.charIdeal_eq_mul_of_exact hM_tor (LinearMap.exact_iff.mpr
        (LinearMap.ker_fst _ A B)) LinearMap.inr_injective LinearMap.fst_surjective,
      hB_pn.charIdeal_eq_top, TauCeti.Iwasawa.charIdeal_quotient_span_singleton
        PowerSeries.X_ne_zero, Ideal.top_mul]
  have h_inf_0 : Infinite (QuotSMulTop (PowerSeries.X : ℤ_[p]⟦X⟧)
      (TateTwist ℤ_[p] u hu 0 M)) := by
    let pX : Submodule ℤ_[p]⟦X⟧ (TateTwist ℤ_[p] u hu 0 M) := (PowerSeries.X : ℤ_[p]⟦X⟧) • ⊤
    have hX_0 : pX = ⊥ := eq_bot_iff.mpr fun x ⟨y, _, hy⟩ ↦ hy ▸ TateTwist.ext (by
      change tateTwistAlgEquiv ℤ_[p] u hu 0 PowerSeries.X • y.ofTateTwist = 0
      rw [tateTwistAlgEquiv_zero_apply]; exact Prod.ext (hX_A0 _) (hX_B0 _))
    have hinj_mk : Function.Injective pX.mkQ := LinearMap.ker_eq_bot.mp (by
      rw [Submodule.ker_mkQ, hX_0])
    have : Infinite A := hA_inf
    exact Infinite.of_injective (fun a : A ↦ pX.mkQ (toTateTwist ℤ_[p] u hu 0 (a, (0 : B))))
      fun _ _ h ↦ by
        have h' := congrArg TateTwist.ofTateTwist (hinj_mk h)
        rw [ofTateTwist_toTateTwist, ofTateTwist_toTateTwist] at h'
        exact congrArg Prod.fst h'
  have hval_const := padicInt_one_add_sq_inv_sub_one_val p hu hu_val
  have hfin1 := finite_coinvariant_and_invariant_tateTwist u hu 1 hM_tor hM_char hval_const.2
  have htor_eq : Submodule.torsionBy ℤ_[p]⟦X⟧ (TateTwist ℤ_[p] u hu 1 M)
      (PowerSeries.X : ℤ_[p]⟦X⟧) ≃ B := by
    have hX_A (a : A) : tateTwistAlgEquiv ℤ_[p] u hu 1 PowerSeries.X • a =
        PowerSeries.C ((u : ℤ_[p]) - 1) • a := by
      rw [tateTwistAlgEquiv_X, tateTwistSubstParam_def, zpow_one, add_smul, mul_smul, hX_A0,
        smul_zero, add_zero]
    have hX_B (b : B) : tateTwistAlgEquiv ℤ_[p] u hu 1 PowerSeries.X • b = 0 := by
      rw [tateTwistAlgEquiv_X, tateTwistSubstParam_def, zpow_one, add_smul, mul_smul, hX_B0,
        smul_zero, add_zero]
      exact Quotient.inductionOn b fun _ ↦ smul_idealQuotMk_eq_zero _ _ (by
        rw [hu_val, add_sub_cancel_left, sq, map_mul, mul_assoc]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    have hsmul_X (x : TateTwist ℤ_[p] u hu 1 M) :
        (PowerSeries.X : ℤ_[p]⟦X⟧) • x = 0 ↔ x.ofTateTwist.1 = 0 := by
      rw [TateTwist.ext_iff, ofTateTwist_smul, ofTateTwist_zero, Prod.ext_iff]
      refine ⟨fun ⟨h1, _⟩ ↦ ?_, fun h1 ↦ ⟨by change _ • x.ofTateTwist.1 = 0; rw [hX_A, h1,
        smul_zero], hX_B x.ofTateTwist.2⟩⟩
      change tateTwistAlgEquiv ℤ_[p] u hu 1 PowerSeries.X • x.ofTateTwist.1 = 0 at h1
      obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective x.ofTateTwist.1; rw [hX_A, ← hf] at h1
      change PowerSeries.C ((u : ℤ_[p]) - 1) • Submodule.Quotient.mk f = 0 at h1
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero,
        Ideal.mem_span_singleton] at h1
      obtain ⟨q, hq⟩ := h1
      have hq0 := congrArg (PowerSeries.constantCoeff (R := ℤ_[p])) hq
      simp only [map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, zero_mul,
        mul_eq_zero] at hq0
      rw [← hf, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
      exact hq0.resolve_left (by rw [hu_val, add_sub_cancel_left]; exact pow_ne_zero 2 hp_ne)
    exact ⟨fun x ↦ x.1.ofTateTwist.2, fun b ↦ ⟨toTateTwist ℤ_[p] u hu 1 (0, b),
        (Submodule.mem_torsionBy_iff _ _).mpr ((hsmul_X _).mpr (by simp))⟩,
      fun x ↦ Subtype.ext (TateTwist.ext (by
        rw [ofTateTwist_toTateTwist]
        exact Prod.ext ((hsmul_X x.1).mp ((Submodule.mem_torsionBy_iff _ _).mp x.2)).symm rfl)),
      fun b ↦ by simp⟩
  have hcard_tor : Nat.card (Submodule.torsionBy ℤ_[p]⟦X⟧ (TateTwist ℤ_[p] u hu 1 M)
      (PowerSeries.X : ℤ_[p]⟦X⟧)) = p := (Nat.card_congr htor_eq).trans hB_card
  have hcard_const : Nat.card (ℤ_[p] ⧸ Ideal.span {c}) = p ^ 2 :=
    (PadicInt.natCard_quotient_span hval_const.2).trans (congrArg (p ^ ·) hval_const.1)
  have hcard_coinv := natCard_quotSMulTop_tateTwist_eq u hu 1 hM_tor hM_char hval_const.2
  exact ⟨inferInstance, padicInt_one_add_sq_infinite_order p, hM_char, h_inf_0, hfin1.1, hfin1.2.1,
    hcard_tor, hcard_const, by rw [hcard_tor, hcard_const] at hcard_coinv; rw [hcard_coinv]; ring⟩

end PadicWitness

end NumberTheory.IwasawaTateTwistFitting
