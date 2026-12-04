module

public import PaperLib.GroupTheory.Torsion.JannsenSaitoDivisible
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length
public import TauCeti.RingTheory.FittingIdeal.Basic
public import TauCeti.RingTheory.Length

import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Determinant
import TauCeti.RingTheory.FittingIdeal.Prod

/-!
# DVR Fitting–Length Duality, Quotient Self-Duality, and Pontryagin Length Bounds

Discrete valuation ring (DVR) Fitting-ideal/length duality, faithful quotient Fitting bounds,
cyclic and finitely generated DVR-quotient self-duality `N ≃ₗ[Q] (N →ₗ[Q] Q)`, adjoint tensor-Hom
identifications, and Pontryagin dual length lower bounds, proved under standard Lean axioms.

## Main declarations

* `GaloisDeformation.isFiniteLength_of_isTorsion_dvr`,
  `GaloisDeformation.length_ne_top_of_isTorsion_dvr`,
  `GaloisDeformation.natCast_toNat_length_of_isTorsion_dvr`,
  `GaloisDeformation.fittingIdeal_zero_eq_pow_maximalIdeal_of_isTorsion`,
  `GaloisDeformation.length_eq_top_of_not_isTorsion_dvr`,
  `GaloisDeformation.fittingIdeal_zero_eq_bot_of_not_isTorsion_dvr`,
  `GaloisDeformation.fittingIdeal_zero_le_pow_maximalIdeal_iff_le_length`,
  `GaloisDeformation.le_length_of_fittingIdeal_zero_le_pow_maximalIdeal`,
  `GaloisDeformation.le_length_of_fittingIdeal_zero_le_span_pow`.
* `GaloisDeformation.fittingIdeal_zero_eq_bot_of_moduleAnnihilator`,
  `GaloisDeformation.fittingIdeal_zero_eq_bot_of_faithfulModule`,
  `GaloisDeformation.fittingIdeal_zero_baseChange_eq_bot_of_faithfulSMul`,
  `GaloisDeformation.homAlgebraQuotientEquivDualTensor`,
  `GaloisDeformation.quotientModuleEquivTensor`,
  `GaloisDeformation.fittingIdeal_zero_dvr_le_pow_of_faithful_quotient`,
  `GaloisDeformation.fittingIdeal_zero_dvr_le_pow_of_faithful_quotient_factor`,
  `GaloisDeformation.fittingIdeal_zero_le_pow_of_surjective_to_faithful_quotient`,
  `GaloisDeformation.fittingIdeal_zero_dvr_le_pow_of_quotient_submodule`,
  `GaloisDeformation.not_baer_trivSqZeroExt_zmod2`.
* `GaloisDeformation.dvrQuotient_quotient_linearEquiv_dual`,
  `GaloisDeformation.dvrQuotient_linearEquiv_dual_of_cyclic`,
  `GaloisDeformation.dvrQuotient_linearEquiv_dual_of_finite`,
  `GaloisDeformation.dvrQuotient_fittingIdeal_and_length_dual_eq`.
* `GaloisDeformation.length_le_length_pontryaginDual`,
  `GaloisDeformation.length_le_length_pontryaginDual_of_injective`,
  `GaloisDeformation.le_length_pontryaginDual_of_dvrQuotient_embedding`.
-/

public section

open IsLocalRing
open scoped TensorProduct

namespace GaloisDeformation

/-! ### 1. DVR Fitting–length equivalence and faithful quotient bounds -/

section DVRFittingLength

private lemma le_of_pow_dvd_pow_irr {O : Type*} [CommRing O] [IsDomain O]
    {ϖ : O} (hϖ : Irreducible ϖ) {k m : ℕ} (hdvd : ϖ ^ k ∣ ϖ ^ m) : k ≤ m := by
  by_contra hlt
  have hmk : 0 < k - m := Nat.sub_pos_of_lt (Nat.lt_of_not_ge hlt)
  obtain ⟨u, hu⟩ := hdvd
  have heq : ϖ ^ m * 1 = ϖ ^ m * (ϖ ^ (k - m) * u) := by
    rw [mul_one, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.le_of_not_ge hlt)]; exact hu
  have hunit : IsUnit (ϖ ^ (k - m)) :=
    isUnit_iff_exists_inv.mpr ⟨u, (mul_left_cancel₀ (pow_ne_zero m hϖ.ne_zero) heq).symm⟩
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hmk.ne'
  rw [ht, pow_succ] at hunit
  exact hϖ.not_isUnit (isUnit_of_mul_isUnit_right hunit)

private lemma pow_maximalIdeal_le_pow_maximalIdeal_iff {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {d m : ℕ} :
    maximalIdeal O ^ d ≤ maximalIdeal O ^ m ↔ m ≤ d := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.span_singleton_pow,
    Ideal.span_singleton_le_span_singleton]
  exact ⟨le_of_pow_dvd_pow_irr hϖ, fun h ↦ pow_dvd_pow ϖ h⟩

private lemma fittingIdeal_pi_zero_aux {R ι : Type*} [CommRing R] [Fintype ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Finite R (M i)] :
    TauCeti.fittingIdeal R (∀ i, M i) 0 = ∏ i : ι, TauCeti.fittingIdeal R (M i) 0 := by
  classical
  have hfin : ∀ s : Finset ι,
      TauCeti.fittingIdeal R (∀ i : s, M i) 0 = ∏ i ∈ s, TauCeti.fittingIdeal R (M i) 0 := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Ideal.one_eq_top, TauCeti.fittingIdeal_zero_eq_top_iff]; infer_instance
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, ← ih]
      let e : (∀ i : (insert a s : Finset ι), M i) ≃ₗ[R] M a × (∀ i : s, M i) :=
        { toFun := fun f ↦ (f ⟨a, Finset.mem_insert_self a s⟩,
            fun i ↦ f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
          invFun := fun p i ↦ if hi : i.1 = a then cast (congrArg M hi.symm) p.1
            else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hi⟩
          left_inv := fun f ↦ funext fun ⟨i, hi⟩ ↦ by
            by_cases hia : i = a; · subst hia; simp
            · simp [hia]
          right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (funext fun i ↦ by
            have hi : i.1 ≠ a := fun h ↦ ha (h ▸ i.2); simp [hi])
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      rw [TauCeti.fittingIdeal_congr e 0, TauCeti.fittingIdeal_prod_zero]
  let eUniv : (∀ i : ι, M i) ≃ₗ[R] (∀ i : (Finset.univ : Finset ι), M i) :=
    { toFun := fun f i ↦ f i.1, invFun := fun f i ↦ f ⟨i, Finset.mem_univ i⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [TauCeti.fittingIdeal_congr eUniv 0, hfin Finset.univ]

private lemma dvr_torsion_length_and_fitting {O M : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [AddCommGroup M] [Module O M] [Module.Finite O M]
    (hM : Module.IsTorsion O M) :
    ∃ d : ℕ, (d : ℕ∞) = Module.length O M ∧
      TauCeti.fittingIdeal O M 0 = maximalIdeal O ^ d := by
  classical
  obtain ⟨ι, _, q, hq, k, ⟨e⟩⟩ := Module.equiv_directSum_of_isTorsion hM
  have hI (i : ι) : O ∙ q i ^ k i = maximalIdeal O ^ k i := by
    rw [Ideal.submodule_span_eq, (hq i).maximalIdeal_eq, Ideal.span_singleton_pow]
  let ePi := e.trans (DirectSum.linearEquivFunOnFintype O ι _)
  have hlen : Module.length O M = (∑ i : ι, k i : ℕ) := by
    rw [ePi.length_eq, Module.length_pi_of_fintype, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(Submodule.quotEquivOfEq _ _ (hI i)).length_eq,
      IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
  refine ⟨∑ i : ι, k i, hlen.symm, ?_⟩
  rw [TauCeti.fittingIdeal_congr ePi 0, fittingIdeal_pi_zero_aux, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [TauCeti.fittingIdeal_congr (Submodule.quotEquivOfEq _ _ (hI i)) 0,
    TauCeti.fittingIdeal_quotient_zero]

/-- A finitely generated torsion module over a discrete valuation ring `O` has finite length. -/
theorem isFiniteLength_of_isTorsion_dvr {O M : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [AddCommGroup M] [Module O M] [Module.Finite O M]
    (hM : Module.IsTorsion O M) : IsFiniteLength O M := by
  obtain ⟨d, hd, _⟩ := dvr_torsion_length_and_fitting hM
  exact Module.length_ne_top_iff.mp (by rw [← hd]; exact WithTop.coe_ne_top)

/-- A finitely generated torsion module over a DVR `O` has finite `ℕ∞` length (`≠ ⊤`). -/
theorem length_ne_top_of_isTorsion_dvr {O M : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [AddCommGroup M] [Module O M] [Module.Finite O M]
    (hM : Module.IsTorsion O M) : Module.length O M ≠ ⊤ :=
  Module.length_ne_top_iff.mpr (isFiniteLength_of_isTorsion_dvr hM)

/-- For a finitely generated torsion module `M` over a DVR `O`,
`((Module.length O M).toNat : ℕ∞) = Module.length O M`. -/
theorem natCast_toNat_length_of_isTorsion_dvr {O M : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [AddCommGroup M] [Module O M] [Module.Finite O M]
    (hM : Module.IsTorsion O M) : ((Module.length O M).toNat : ℕ∞) = Module.length O M :=
  ENat.natCast_toNat (length_ne_top_of_isTorsion_dvr hM)

/-- **DVR Fitting–Length Duality**: for a finitely generated torsion module `M` over a DVR `O`,
`Fitt_0^O(M) = maximalIdeal O ^ (Module.length O M).toNat`. -/
theorem fittingIdeal_zero_eq_pow_maximalIdeal_of_isTorsion {O M : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [AddCommGroup M] [Module O M] [Module.Finite O M]
    (hM : Module.IsTorsion O M) :
    TauCeti.fittingIdeal O M 0 = maximalIdeal O ^ (Module.length O M).toNat := by
  obtain ⟨d, hd, hfit⟩ := dvr_torsion_length_and_fitting hM
  have hd_eq : (Module.length O M).toNat = d := by rw [← hd]; simp
  rw [hd_eq, hfit]

private lemma exists_faithful_element_of_not_isTorsion_domain {O M : Type*} [CommRing O]
    [IsDomain O] [AddCommGroup M] [Module O M] (hM : ¬ Module.IsTorsion O M) :
    ∃ x : M, ∀ r : O, r • x = 0 → r = 0 := by
  by_contra hall; push Not at hall
  exact hM fun x ↦ let ⟨r, hr0, hrne⟩ := hall x; ⟨⟨r, mem_nonZeroDivisors_of_ne_zero hrne⟩, hr0⟩

/-- Any non-torsion module `M` over a DVR `O` has infinite length `⊤`. -/
theorem length_eq_top_of_not_isTorsion_dvr {O M : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [AddCommGroup M] [Module O M]
    (hM : ¬ Module.IsTorsion O M) : Module.length O M = ⊤ := by
  obtain ⟨x, hx⟩ := exists_faithful_element_of_not_isTorsion_domain hM
  have htop : Module.length O O = ⊤ := TauCeti.length_self_eq_top_of_ringKrullDim_pos
    (by rw [IsDiscreteValuationRing.ringKrullDim_eq_one O]; exact zero_lt_one)
  exact eq_top_iff.mpr (htop.symm.trans_le (Module.length_le_of_injective
    (LinearMap.toSpanSingleton O M x) ((injective_iff_map_eq_zero _).mpr hx)))

/-- Any finitely generated non-torsion module `M` over a domain `O` has `Fitt_0^O(M) = ⊥`. -/
theorem fittingIdeal_zero_eq_bot_of_not_isTorsion_dvr {O M : Type*} [CommRing O] [IsDomain O]
    [AddCommGroup M] [Module O M] [Module.Finite O M]
    (hM : ¬ Module.IsTorsion O M) : TauCeti.fittingIdeal O M 0 = ⊥ := by
  obtain ⟨x, hx⟩ := exists_faithful_element_of_not_isTorsion_domain hM
  exact le_bot_iff.mp (TauCeti.fittingIdeal_zero_le_annihilator.trans fun r hr ↦
    hx r (Module.mem_annihilator.mp hr x))

/-- **DVR Fitting–Length Equivalence**: for finitely generated `M` over a DVR `O` and `m : ℕ`,
`Fitt_0^O(M) ≤ maximalIdeal O ^ m ↔ (m : ℕ∞) ≤ Module.length O M`. -/
theorem fittingIdeal_zero_le_pow_maximalIdeal_iff_le_length {O M : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [AddCommGroup M] [Module O M] [Module.Finite O M] (m : ℕ) :
    TauCeti.fittingIdeal O M 0 ≤ maximalIdeal O ^ m ↔ (m : ℕ∞) ≤ Module.length O M := by
  by_cases hM : Module.IsTorsion O M
  · rw [fittingIdeal_zero_eq_pow_maximalIdeal_of_isTorsion hM,
      pow_maximalIdeal_le_pow_maximalIdeal_iff]
    exact ENat.natCast_le_natCast.symm.trans
      (by rw [natCast_toNat_length_of_isTorsion_dvr hM])
  · rw [fittingIdeal_zero_eq_bot_of_not_isTorsion_dvr hM, length_eq_top_of_not_isTorsion_dvr hM]
    simp only [bot_le, le_top]

/-- Over a DVR `O`, `Fitt_0^O(M) ≤ maximalIdeal O ^ m` implies `(m : ℕ∞) ≤ Module.length O M`. -/
theorem le_length_of_fittingIdeal_zero_le_pow_maximalIdeal {O M : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [AddCommGroup M] [Module O M] [Module.Finite O M] {m : ℕ}
    (h : TauCeti.fittingIdeal O M 0 ≤ maximalIdeal O ^ m) : (m : ℕ∞) ≤ Module.length O M :=
  (fittingIdeal_zero_le_pow_maximalIdeal_iff_le_length m).mp h

/-- Over a DVR `O` with uniformizer `ϖ`, `Fitt_0^O(M) ≤ Ideal.span {ϖ ^ m}` implies
`(m : ℕ∞) ≤ Module.length O M`. -/
theorem le_length_of_fittingIdeal_zero_le_span_pow {O M : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) [AddCommGroup M] [Module O M]
    [Module.Finite O M] {m : ℕ} (h : TauCeti.fittingIdeal O M 0 ≤ Ideal.span {ϖ ^ m}) :
    (m : ℕ∞) ≤ Module.length O M := by
  rw [← Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq] at h
  exact le_length_of_fittingIdeal_zero_le_pow_maximalIdeal h

end DVRFittingLength

section FaithfulQuotientFitting

private lemma isBaseChange_id_of_surjective_algebraMap_aux {R S M : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] (hRS : Function.Surjective (algebraMap R S)) :
    IsBaseChange S (LinearMap.id : M →ₗ[R] M) := by
  refine IsBaseChange.of_lift_unique _ fun Q _ _ _ _ f ↦ ⟨{
    toFun := f, map_add' := f.map_add, map_smul' := fun s m ↦ ?_ }, rfl,
    fun g hg ↦ LinearMap.ext fun m ↦ LinearMap.congr_fun hg m⟩
  obtain ⟨r, rfl⟩ := hRS s; change f (algebraMap R S r • m) = algebraMap R S r • f m
  rw [algebraMap_smul, f.map_smul, algebraMap_smul]

private lemma comap_fittingIdeal_of_surjective_algebraMap_aux {R S M : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [Module.Finite S M] (hRS : Function.Surjective (algebraMap R S))
    (k : ℕ) :
    (TauCeti.fittingIdeal S M k).comap (algebraMap R S) =
      (@TauCeti.fittingIdeal R M _ _ _
        ⟨(Module.Finite.fg_top (R := S) (M := M)).restrictScalars_of_surjective hRS⟩ k) ⊔
        RingHom.ker (algebraMap R S) := by
  have : Module.Finite R M :=
    ⟨(Module.Finite.fg_top (R := S) (M := M)).restrictScalars_of_surjective hRS⟩
  rw [(isBaseChange_id_of_surjective_algebraMap_aux hRS).fittingIdeal_eq_map k,
    Ideal.comap_map_of_surjective (algebraMap R S) hRS, ← RingHom.ker_eq_comap_bot]

/-- A finitely generated `T`-module `B` with `Module.annihilator T B = ⊥` satisfies
`Fitt_0^T(B) = ⊥`. -/
theorem fittingIdeal_zero_eq_bot_of_moduleAnnihilator {T B : Type*} [CommRing T]
    [AddCommGroup B] [Module T B] [Module.Finite T B] (hAnn : Module.annihilator T B = ⊥) :
    TauCeti.fittingIdeal T B 0 = ⊥ :=
  le_bot_iff.mp (TauCeti.fittingIdeal_zero_le_annihilator.trans_eq hAnn)

/-- A finitely generated faithful `T`-module `B` (`[FaithfulSMul T B]`) has `Fitt_0^T(B) = ⊥`. -/
theorem fittingIdeal_zero_eq_bot_of_faithfulModule {T B : Type*} [CommRing T]
    [AddCommGroup B] [Module T B] [Module.Finite T B] [FaithfulSMul T B] :
    TauCeti.fittingIdeal T B 0 = ⊥ :=
  fittingIdeal_zero_eq_bot_of_moduleAnnihilator (Module.annihilator_eq_bot.mpr ‹_›)

/-- Base change of a faithful finitely generated `T`-module `B` to any `T`-algebra `Q` has
`Fitt_0^Q(Q ⊗[T] B) = ⊥`. -/
theorem fittingIdeal_zero_baseChange_eq_bot_of_faithfulSMul {T Q B : Type*} [CommRing T]
    [CommRing Q] [Algebra T Q] [AddCommGroup B] [Module T B] [Module.Finite T B]
    [FaithfulSMul T B] :
    TauCeti.fittingIdeal Q (Q ⊗[T] B) 0 = ⊥ := by
  rw [TauCeti.fittingIdeal_baseChange, fittingIdeal_zero_eq_bot_of_faithfulModule, Ideal.map_bot]

/-- Adjunction equivalence `(B →ₗ[T] Q) ≃ₗ[Q] ((Q ⊗[T] B) →ₗ[Q] Q)` for a `T`-algebra `Q` and a
`T`-module `B`. -/
@[expose]
noncomputable def homAlgebraQuotientEquivDualTensor {T Q B : Type*} [CommRing T] [CommRing Q]
    [Algebra T Q] [AddCommGroup B] [Module T B] :
    (B →ₗ[T] Q) ≃ₗ[Q] ((Q ⊗[T] B) →ₗ[Q] Q) where
  toFun f := TensorProduct.AlgebraTensorModule.lift
    { toFun := fun q ↦ q • f
      map_add' := fun _ _ ↦ add_smul _ _ f
      map_smul' := fun _ _ ↦ mul_smul _ _ f }
  invFun ψ :=
    { toFun := fun b ↦ ψ ((1 : Q) ⊗ₜ[T] b)
      map_add' := fun _ _ ↦ by rw [TensorProduct.tmul_add, map_add]
      map_smul' := fun t b ↦ by
        rw [RingHom.id_apply, ← TensorProduct.smul_tmul, ← algebraMap_smul Q t (1 : Q),
          ← TensorProduct.smul_tmul', ψ.map_smul, algebraMap_smul] }
  left_inv f := LinearMap.ext fun b ↦ by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [TensorProduct.AlgebraTensorModule.lift_apply]
    simp
  right_inv ψ := LinearMap.ext fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul q b =>
      dsimp only
      rw [TensorProduct.AlgebraTensorModule.lift_apply]
      change q • ψ ((1 : Q) ⊗ₜ[T] b) = ψ (q ⊗ₜ[T] b)
      rw [← ψ.map_smul, show q • ((1 : Q) ⊗ₜ[T] b) = q ⊗ₜ[T] b from by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  map_add' f₁ f₂ := LinearMap.ext fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul q b => simp [TensorProduct.AlgebraTensorModule.lift_apply]
    | add x y hx hy =>
      simp only [LinearMap.add_apply, map_add, hx, hy]
  map_smul' q₀ f := LinearMap.ext fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul q b =>
      simp [TensorProduct.AlgebraTensorModule.lift_apply, mul_left_comm]
    | add x y hx hy =>
      simp only [RingHom.id_apply, LinearMap.smul_apply, map_add, hx, hy]

@[simp, grind =]
theorem homAlgebraQuotientEquivDualTensor_apply_tmul {T Q B : Type*} [CommRing T] [CommRing Q]
    [Algebra T Q] [AddCommGroup B] [Module T B] (f : B →ₗ[T] Q) (q : Q) (b : B) :
    homAlgebraQuotientEquivDualTensor (Q := Q) f (q ⊗ₜ[T] b) = q * f b := by
  change (TensorProduct.AlgebraTensorModule.lift
    { toFun := fun q ↦ q • f
      map_add' := fun _ _ ↦ add_smul _ _ f
      map_smul' := fun _ _ ↦ mul_smul _ _ f }) (q ⊗ₜ[T] b) = q * f b
  rw [TensorProduct.AlgebraTensorModule.lift_apply]
  simp [smul_eq_mul]

@[simp, grind =]
theorem homAlgebraQuotientEquivDualTensor_symm_apply {T Q B : Type*} [CommRing T] [CommRing Q]
    [Algebra T Q] [AddCommGroup B] [Module T B] (ψ : (Q ⊗[T] B) →ₗ[Q] Q) (b : B) :
    (homAlgebraQuotientEquivDualTensor (Q := Q)).symm ψ b = ψ ((1 : Q) ⊗ₜ[T] b) :=
  rfl

/-- Canonical `T`-linear isomorphism `(B ⧸ (I • ⊤)) ≃ₗ[T] ((T ⧸ I) ⊗[T] B)` for an ideal `I ≤ T`
and a `T`-module `B`. -/
@[expose]
noncomputable def quotientModuleEquivTensor {T B : Type*} [CommRing T] (I : Ideal T)
    [AddCommGroup B] [Module T B] :
    (B ⧸ (I • (⊤ : Submodule T B))) ≃ₗ[T] ((T ⧸ I) ⊗[T] B) :=
  let f : (B ⧸ (I • (⊤ : Submodule T B))) →ₗ[T] ((T ⧸ I) ⊗[T] B) :=
    Submodule.liftQ (I • (⊤ : Submodule T B))
      { toFun b := (1 : T ⧸ I) ⊗ₜ[T] b
        map_add' b₁ b₂ := TensorProduct.tmul_add _ _ _
        map_smul' t b := by
          rw [RingHom.id_apply, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul'] }
      (Submodule.smul_le.mpr fun r hr b _ ↦ by
        rw [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, ← TensorProduct.smul_tmul,
          show r • (1 : T ⧸ I) = 0 from by
            rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq,
              Ideal.Quotient.eq_zero_iff_mem]
            exact hr,
          TensorProduct.zero_tmul])
  let g : ((T ⧸ I) ⊗[T] B) →ₗ[T] (B ⧸ (I • (⊤ : Submodule T B))) :=
    TensorProduct.lift
      ({ toFun := fun q ↦ {
          toFun b := q • Submodule.mkQ (I • (⊤ : Submodule T B)) b
          map_add' _ _ := by rw [map_add, smul_add]
          map_smul' t b := by
            rw [RingHom.id_apply, (Submodule.mkQ (I • (⊤ : Submodule T B))).map_smul,
              smul_comm] }
         map_add' q₁ q₂ := LinearMap.ext fun b ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_smul]
         map_smul' t q := LinearMap.ext fun b ↦ by
          simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
          rw [Algebra.smul_def, mul_smul, algebraMap_smul] } :
        (T ⧸ I) →ₗ[T] (B →ₗ[T] (B ⧸ (I • (⊤ : Submodule T B)))))
  LinearEquiv.ofLinearMap f g
    (LinearMap.ext fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul q b =>
        obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective q
        change f (g (Ideal.Quotient.mk I t ⊗ₜ[T] b)) = Ideal.Quotient.mk I t ⊗ₜ[T] b
        rw [TensorProduct.lift.tmul]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        have hsm : Ideal.Quotient.mk I t • Submodule.mkQ (I • (⊤ : Submodule T B)) b =
            Submodule.mkQ (I • (⊤ : Submodule T B)) (t • b) := by
          rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul, ← (Submodule.mkQ _).map_smul t b]
        rw [hsm]
        dsimp only [f]
        rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
        change (1 : T ⧸ I) ⊗ₜ[T] (t • b) = Ideal.Quotient.mk I t ⊗ₜ[T] b
        rw [← TensorProduct.smul_tmul, ← Ideal.Quotient.algebraMap_eq, Algebra.smul_def, mul_one]
      | add x y hx hy => rw [map_add, map_add, hx, hy])
    (LinearMap.ext fun x ↦ by
      induction x using Submodule.Quotient.induction_on with | H b =>
        change g (f ((I • (⊤ : Submodule T B)).mkQ b)) = (I • (⊤ : Submodule T B)).mkQ b
        dsimp only [f, g]
        rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [TensorProduct.lift.tmul]
        simp only [LinearMap.coe_mk, AddHom.coe_mk, one_smul]
        rfl)

@[simp, grind =]
theorem quotientModuleEquivTensor_apply_mk {T B : Type*} [CommRing T] (I : Ideal T)
    [AddCommGroup B] [Module T B] (b : B) :
    quotientModuleEquivTensor I (Submodule.Quotient.mk b) = (1 : T ⧸ I) ⊗ₜ[T] b := by
  unfold quotientModuleEquivTensor
  change Submodule.liftQ (I • (⊤ : Submodule T B)) _ _ (Submodule.Quotient.mk b) = _
  rw [Submodule.liftQ_apply]
  rfl

@[simp, grind =]
theorem quotientModuleEquivTensor_symm_apply_tmul {T B : Type*} [CommRing T] (I : Ideal T)
    [AddCommGroup B] [Module T B] (q : T ⧸ I) (b : B) :
    (quotientModuleEquivTensor I).symm (q ⊗ₜ[T] b) =
      q • (Submodule.Quotient.mk b : B ⧸ (I • (⊤ : Submodule T B))) := by
  unfold quotientModuleEquivTensor
  change TensorProduct.lift _ (q ⊗ₜ[T] b) = _
  rw [TensorProduct.lift.tmul]
  rfl

private lemma isFinite_quotient_of_surj_tower {O Q M : Type*} [CommRing O] [CommRing Q]
    [Algebra O Q] (hOQ : Function.Surjective (algebraMap O Q)) [AddCommGroup M] [Module O M]
    [Module Q M] [IsScalarTower O Q M] [Module.Finite Q M] : Module.Finite O M :=
  ⟨(Module.Finite.fg_top (R := Q) (M := M)).restrictScalars_of_surjective hOQ⟩

/-- **Cyclic DVR-Quotient Faithful Fitting & Length Bound**: for a DVR `O`, `m : ℕ`,
`Q := O ⧸ maximalIdeal O ^ m`, `[Algebra T Q]`, and finitely generated faithful `T`-module `B`,
`Fitt_0^O(Q ⊗[T] B) ≤ maximalIdeal O ^ m` and `(m : ℕ∞) ≤ Module.length O (Q ⊗[T] B)`. -/
theorem fittingIdeal_zero_dvr_le_pow_of_faithful_quotient
    {O T B : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (m : ℕ)
    [CommRing T] [Algebra T (O ⧸ maximalIdeal O ^ m)]
    [AddCommGroup B] [Module T B] [Module.Finite T B] [FaithfulSMul T B] :
    let Q := O ⧸ maximalIdeal O ^ m
    ∃ (_ : Module O (Q ⊗[T] B)) (_ : IsScalarTower O Q (Q ⊗[T] B))
      (_ : Module.Finite O (Q ⊗[T] B)),
      TauCeti.fittingIdeal O (Q ⊗[T] B) 0 ≤ maximalIdeal O ^ m ∧
        (m : ℕ∞) ≤ Module.length O (Q ⊗[T] B) := by
  intro Q
  let instMod : Module O (Q ⊗[T] B) := Module.compHom (Q ⊗[T] B) (algebraMap O Q)
  let instTow : @IsScalarTower O Q (Q ⊗[T] B) Algebra.toSMul _ instMod.toSMul :=
    { smul_assoc := fun o q x ↦ by
        change ((algebraMap O Q o) * q) • x = (algebraMap O Q o) • (q • x); rw [mul_smul] }
  let instFin : @Module.Finite O (Q ⊗[T] B) _ _ instMod :=
    @isFinite_quotient_of_surj_tower O Q (Q ⊗[T] B) _ _ _ Ideal.Quotient.mk_surjective _
      instMod _ instTow _
  have hcomap := @comap_fittingIdeal_of_surjective_algebraMap_aux O Q (Q ⊗[T] B) _ _ _ _
    instMod _ instTow _ Ideal.Quotient.mk_surjective 0
  rw [fittingIdeal_zero_baseChange_eq_bot_of_faithfulSMul, ← RingHom.ker_eq_comap_bot,
    Ideal.Quotient.algebraMap_eq, Ideal.mk_ker] at hcomap
  have hfit : @TauCeti.fittingIdeal O (Q ⊗[T] B) _ _ instMod instFin 0 ≤ maximalIdeal O ^ m :=
    (le_sup_left : _ ≤ @TauCeti.fittingIdeal O (Q ⊗[T] B) _ _ instMod instFin 0 ⊔
      maximalIdeal O ^ m).trans_eq hcomap.symm
  exact ⟨instMod, instTow, instFin, hfit,
    @le_length_of_fittingIdeal_zero_le_pow_maximalIdeal O (Q ⊗[T] B) _ _ _ _ instMod instFin m hfit⟩

/-- Quotient-factorization version of `fittingIdeal_zero_dvr_le_pow_of_faithful_quotient`. -/
theorem fittingIdeal_zero_dvr_le_pow_of_faithful_quotient_factor
    {O T B : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (m : ℕ)
    [CommRing T] [Algebra O T] (I : Ideal T)
    (π : (T ⧸ I) →ₐ[O] (O ⧸ maximalIdeal O ^ m))
    [AddCommGroup B] [Module T B] [Module.Finite T B] [FaithfulSMul T B] :
    let Q := O ⧸ maximalIdeal O ^ m
    let _ : Algebra T Q := (π.toRingHom.comp (Ideal.Quotient.mk I)).toAlgebra
    ∃ (_ : Module O (Q ⊗[T] B)) (_ : IsScalarTower O Q (Q ⊗[T] B))
      (_ : Module.Finite O (Q ⊗[T] B)),
      TauCeti.fittingIdeal O (Q ⊗[T] B) 0 ≤ maximalIdeal O ^ m ∧
        (m : ℕ∞) ≤ Module.length O (Q ⊗[T] B) := by
  intro Q _; exact fittingIdeal_zero_dvr_le_pow_of_faithful_quotient m

/-- Any finitely generated `O`-module `M` admitting an `O`-linear surjection onto `Q ⊗[T] B`
satisfies `Fitt_0^O(M) ≤ maximalIdeal O ^ m` and `(m : ℕ∞) ≤ Module.length O M`. -/
theorem fittingIdeal_zero_le_pow_of_surjective_to_faithful_quotient
    {O T B M : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (m : ℕ)
    [CommRing T] [Algebra T (O ⧸ maximalIdeal O ^ m)]
    [AddCommGroup B] [Module T B] [Module.Finite T B] [FaithfulSMul T B]
    [AddCommGroup M] [Module O M] [Module.Finite O M]
    (p : M →ₗ[O] ((O ⧸ maximalIdeal O ^ m) ⊗[T] B)) (hp : Function.Surjective p) :
    TauCeti.fittingIdeal O M 0 ≤ maximalIdeal O ^ m ∧ (m : ℕ∞) ≤ Module.length O M := by
  let Q := O ⧸ maximalIdeal O ^ m
  have : Module.Finite O (Q ⊗[T] B) :=
    isFinite_quotient_of_surj_tower (O := O) (Q := Q) (M := Q ⊗[T] B)
      Ideal.Quotient.mk_surjective
  have hcomap := comap_fittingIdeal_of_surjective_algebraMap_aux
    (R := O) (S := Q) (M := Q ⊗[T] B) Ideal.Quotient.mk_surjective 0
  rw [fittingIdeal_zero_baseChange_eq_bot_of_faithfulSMul, ← RingHom.ker_eq_comap_bot,
    Ideal.Quotient.algebraMap_eq, Ideal.mk_ker] at hcomap
  have hfitQ : TauCeti.fittingIdeal O (Q ⊗[T] B) 0 ≤ maximalIdeal O ^ m :=
    (le_sup_left : _ ≤ TauCeti.fittingIdeal O (Q ⊗[T] B) 0 ⊔ maximalIdeal O ^ m).trans_eq
      hcomap.symm
  have hfitM : TauCeti.fittingIdeal O M 0 ≤ maximalIdeal O ^ m :=
    (TauCeti.fittingIdeal_le_of_surjective hp 0).trans hfitQ
  exact ⟨hfitM, le_length_of_fittingIdeal_zero_le_pow_maximalIdeal hfitM⟩

/-- For an `O`-algebra `T`, an ideal `I ≤ T` with `π : (T ⧸ I) →ₐ[O] Q`
(`Q = O ⧸ maximalIdeal O ^ m`), a faithful finitely generated `T`-module `B` (also finite over `O`),
and any `T`-submodule `B' ≤ I • ⊤`, the quotient `B ⧸ B'` satisfies
`Fitt_0^O(B ⧸ B') ≤ maximalIdeal O ^ m` and `(m : ℕ∞) ≤ Module.length O (B ⧸ B')`. -/
theorem fittingIdeal_zero_dvr_le_pow_of_quotient_submodule
    {O T B : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (m : ℕ)
    [CommRing T] [Algebra O T] (I : Ideal T)
    (π : (T ⧸ I) →ₐ[O] (O ⧸ maximalIdeal O ^ m))
    [AddCommGroup B] [Module T B] [Module O B] [IsScalarTower O T B]
    [Module.Finite T B] [Module.Finite O B] [FaithfulSMul T B]
    (B' : Submodule T B) (hB' : B' ≤ I • (⊤ : Submodule T B)) :
    let _ : Module O (B ⧸ B') := Module.compHom (B ⧸ B') (algebraMap O T)
    ∃ (_ : Module.Finite O (B ⧸ B')),
      TauCeti.fittingIdeal O (B ⧸ B') 0 ≤ maximalIdeal O ^ m ∧
        (m : ℕ∞) ≤ Module.length O (B ⧸ B') := by
  let Q := O ⧸ maximalIdeal O ^ m
  let _ : Algebra T Q := (π.toRingHom.comp (Ideal.Quotient.mk I)).toAlgebra
  have hcomp : ∀ o : O,
      algebraMap T Q (algebraMap O T o) = algebraMap O Q o := fun o ↦ by
    change π (Ideal.Quotient.mk I (algebraMap O T o)) = _
    rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply O T (T ⧸ I),
      π.commutes]
  let _ : Module O (B ⧸ B') := Module.compHom (B ⧸ B') (algebraMap O T)
  let mkO : B →ₗ[O] (B ⧸ B') :=
    { toFun := Submodule.mkQ B'
      map_add' := (Submodule.mkQ B').map_add
      map_smul' o b := by
        change Submodule.mkQ B' (o • b) = (algebraMap O T o) • Submodule.mkQ B' b
        rw [← algebraMap_smul T o b, (Submodule.mkQ B').map_smul] }
  have instFin : Module.Finite O (B ⧸ B') :=
    Module.Finite.of_surjective mkO (Submodule.mkQ_surjective B')
  have hπ_surj : Function.Surjective π := fun q ↦ by
    obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨Ideal.Quotient.mk I (algebraMap O T o), ?_⟩
    rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply O T (T ⧸ I),
      π.commutes, Ideal.Quotient.algebraMap_eq]
  let πT : (T ⧸ I) →ₗ[T] Q :=
    { toFun := π
      map_add' := π.map_add
      map_smul' t x := by
        change π (t • x) = (algebraMap T Q t) • π x
        rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul, smul_eq_mul]; rfl }
  let pT : (B ⧸ B') →ₗ[T] (Q ⊗[T] B) :=
    (TensorProduct.map πT (LinearMap.id : B →ₗ[T] B)).comp
      ((quotientModuleEquivTensor I).toLinearMap.comp (Submodule.factor hB'))
  have hpT_surj : Function.Surjective pT :=
    (TensorProduct.map_surjective hπ_surj Function.surjective_id).comp
      ((quotientModuleEquivTensor I).surjective.comp (Submodule.factor_surjective hB'))
  let pO : (B ⧸ B') →ₗ[O] (Q ⊗[T] B) :=
    { toFun := pT
      map_add' := pT.map_add
      map_smul' o x := by
        change pT ((algebraMap O T o) • x) = o • pT x
        rw [pT.map_smul]
        change (algebraMap T Q (algebraMap O T o)) • pT x = o • pT x
        rw [hcomp o, algebraMap_smul] }
  exact ⟨instFin, fittingIdeal_zero_le_pow_of_surjective_to_faithful_quotient m pO hpT_surj⟩

/-- **Non-PID Artinian Local Counterexample**: `R = TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)` is
nontrivial, local, and Artinian, yet `¬ Module.Baer R R`. -/
theorem not_baer_trivSqZeroExt_zmod2 :
    ∃ (R : Type) (_ : CommRing R),
      Nontrivial R ∧ IsLocalRing R ∧ IsArtinianRing R ∧ ¬ Module.Baer R R := by
  let k := ZMod 2; let R := TrivSqZeroExt k (k × k)
  have hnt : Nontrivial R := ⟨⟨TrivSqZeroExt.inl 1, 0, fun h ↦
    one_ne_zero (congrArg TrivSqZeroExt.fst h)⟩⟩
  have inv_eq (x : R) (hx : x.fst = 1) :
      x * (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr x.snd) = 1 := TrivSqZeroExt.ext
    (by rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, hx, add_zero, mul_one, TrivSqZeroExt.fst_one])
    (by rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, add_zero, hx, one_smul, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, TrivSqZeroExt.snd_one,
      MulOpposite.op_one, one_smul]; ext <;> exact CharTwo.add_self_eq_zero _)
  have hloc : IsLocalRing R := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x ↦ by
    rcases (by decide : ∀ a : k, a = 0 ∨ a = 1) x.fst with hx0 | hx1
    · exact Or.inr (isUnit_iff_exists_inv.mpr ⟨_, inv_eq (1 - x)
        (by rw [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one, hx0, sub_zero])⟩)
    · exact Or.inl (isUnit_iff_exists_inv.mpr ⟨_, inv_eq x hx1⟩)
  have _ : Finite R := Finite.of_equiv (k × (k × k))
    { toFun := fun p ↦ TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
      invFun := fun x ↦ (x.fst, x.snd)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext
        (by dsimp only; rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, add_zero])
        (by dsimp only; rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
          TrivSqZeroExt.snd_inr, zero_add])
      right_inv := fun _ ↦ TrivSqZeroExt.ext
        (by dsimp only; rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, add_zero])
        (by dsimp only; rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
          TrivSqZeroExt.snd_inr, zero_add]) }
  refine ⟨R, inferInstance, hnt, hloc, inferInstance, fun hbaer ↦ ?_⟩
  let e₁ : R := TrivSqZeroExt.inr (1, 0); let e₂ : R := TrivSqZeroExt.inr (0, 1)
  let K : Ideal R := Ideal.span {e₁, e₂}
  let g : K →ₗ[R] R :=
    { toFun := fun x ↦ TrivSqZeroExt.inr (x.1.snd.1, 0)
      map_add' := fun _ _ ↦ TrivSqZeroExt.ext
        (by rw [TrivSqZeroExt.fst_inr, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inr,
          TrivSqZeroExt.fst_inr, add_zero])
        (by rw [TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inr,
          TrivSqZeroExt.snd_inr]; rfl)
      map_smul' := fun r x ↦ by
        have hx0 : x.1.fst = 0 := by
          obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp x.2
          have h := congrArg TrivSqZeroExt.fst huv
          rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_mul,
            TrivSqZeroExt.fst_inr, TrivSqZeroExt.fst_inr, mul_zero, mul_zero, add_zero] at h
          exact h.symm
        apply TrivSqZeroExt.ext
        · rw [TrivSqZeroExt.fst_inr, RingHom.id_apply, smul_eq_mul, TrivSqZeroExt.fst_mul,
            TrivSqZeroExt.fst_inr, mul_zero]
        · rw [TrivSqZeroExt.snd_inr, RingHom.id_apply, smul_eq_mul, TrivSqZeroExt.snd_mul,
            TrivSqZeroExt.fst_inr, MulOpposite.op_zero, zero_smul, add_zero, Submodule.coe_smul,
            smul_eq_mul, TrivSqZeroExt.snd_mul, hx0, MulOpposite.op_zero, zero_smul, add_zero,
            TrivSqZeroExt.snd_inr]
          change ((r.fst • x.1.snd).1, (0 : k)) = r.fst • (x.1.snd.1, (0 : k))
          simp [Prod.smul_mk] }
  obtain ⟨φ, hφ⟩ := hbaer K g
  have h1 := congrArg (fun z : R ↦ z.snd.1) (hφ e₁ (Ideal.subset_span (by simp)))
  have h2 := congrArg (fun z : R ↦ z.snd.2) (hφ e₂ (Ideal.subset_span (by simp)))
  rw [show φ e₁ = e₁ * φ 1 by rw [← smul_eq_mul, ← φ.map_smul, smul_eq_mul, mul_one],
    TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, zero_smul, zero_add] at h1
  rw [show φ e₂ = e₂ * φ 1 by rw [← smul_eq_mul, ← φ.map_smul, smul_eq_mul, mul_one],
    TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, zero_smul, zero_add] at h2
  change (MulOpposite.op (φ 1).fst • ((1 : k), (0 : k))).1 = (1 : k) at h1
  change (MulOpposite.op (φ 1).fst • ((0 : k), (1 : k))).2 = (0 : k) at h2
  simp only [Prod.smul_mk, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul] at h1 h2
  exact one_ne_zero (h1.symm.trans h2)

end FaithfulQuotientFitting

/-! ### 2. DVR-quotient self-duality and Pontryagin dual length lower bounds -/

section DVRQuotientSelfDuality

private lemma dvr_pow_dvd_cancel_left {O : Type*} [CommRing O] [IsDomain O]
    {ϖ : O} (hϖ : Irreducible ϖ) {k m : ℕ} (hkm : k ≤ m) {a : O}
    (hdvd : ϖ ^ m ∣ ϖ ^ k * a) : ϖ ^ (m - k) ∣ a := by
  obtain ⟨u, hu⟩ := hdvd
  rw [show ϖ ^ m = ϖ ^ k * ϖ ^ (m - k) by rw [← pow_add, Nat.add_sub_cancel' hkm], mul_assoc] at hu
  exact ⟨u, mul_left_cancel₀ (pow_ne_zero k hϖ.ne_zero) hu⟩

private noncomputable def dvrQuotientDualMap {O : Type*} [CommRing O] (I : Ideal O)
    (J : Ideal (O ⧸ I)) (x₀ : O ⧸ I) (hx₀ : ∀ a ∈ J, a * x₀ = 0) :
    ((O ⧸ I) ⧸ J) →ₗ[O ⧸ I] (((O ⧸ I) ⧸ J) →ₗ[O ⧸ I] (O ⧸ I)) :=
  let Q := O ⧸ I
  let evalMul (q : Q) : (Q ⧸ J) →ₗ[Q] Q :=
    Submodule.liftQ J (LinearMap.mulLeft Q (q * x₀)) fun a ha ↦ by
      rw [LinearMap.mem_ker, LinearMap.mulLeft_apply, mul_assoc, mul_comm x₀ a, hx₀ a ha, mul_zero]
  Submodule.liftQ J
    { toFun := evalMul
      map_add' := fun _ _ ↦ LinearMap.ext fun y ↦ by
        obtain ⟨_, rfl⟩ := Submodule.mkQ_surjective J y; dsimp only [evalMul]
        simp only [LinearMap.add_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
          LinearMap.mulLeft_apply]; ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun y ↦ by
        obtain ⟨_, rfl⟩ := Submodule.mkQ_surjective J y; dsimp only [evalMul]
        simp only [LinearMap.smul_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
          LinearMap.mulLeft_apply, RingHom.id_apply, smul_eq_mul]; ring }
    (fun q hq ↦ LinearMap.ext fun y ↦ by
      obtain ⟨_, rfl⟩ := Submodule.mkQ_surjective J y; change evalMul q (Submodule.mkQ J _) = 0
      dsimp only [evalMul]
      rw [Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.mulLeft_apply, hx₀ q hq, zero_mul])

/-- **Cyclic DVR-Quotient Self-Duality**: over `Q := O ⧸ maximalIdeal O ^ m`, every cyclic
quotient `Q ⧸ J` is `Q`-linearly isomorphic to its `Q`-linear dual `(Q ⧸ J) →ₗ[Q] Q`. -/
theorem dvrQuotient_quotient_linearEquiv_dual {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (m : ℕ) (J : Ideal (O ⧸ maximalIdeal O ^ m)) :
    Nonempty (((O ⧸ maximalIdeal O ^ m) ⧸ J) ≃ₗ[O ⧸ maximalIdeal O ^ m]
      (((O ⧸ maximalIdeal O ^ m) ⧸ J) →ₗ[O ⧸ maximalIdeal O ^ m]
        (O ⧸ maximalIdeal O ^ m))) := by
  classical
  let Q := O ⧸ maximalIdeal O ^ m; let π : O →+* Q := Ideal.Quotient.mk (maximalIdeal O ^ m)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hmax : maximalIdeal O ^ m = Ideal.span {ϖ ^ m} := by
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
  let I : Ideal O := J.comap π
  have hspan_le : Ideal.span {ϖ ^ m} ≤ I := fun a ha ↦ by
    change π a ∈ J; rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hmax ▸ ha)]; exact J.zero_mem
  have hIne : I ≠ ⊥ := fun hbot ↦ pow_ne_zero m hϖ.ne_zero
    (Ideal.mem_bot.mp (hbot ▸ hspan_le (Ideal.mem_span_singleton_self _)))
  obtain ⟨k, hIk⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hIne hϖ
  have hkm : k ≤ m := le_of_pow_dvd_pow_irr hϖ
    (Ideal.mem_span_singleton.mp (hIk ▸ hspan_le (Ideal.mem_span_singleton_self _)))
  have hπk : π (ϖ ^ k) ∈ J := show ϖ ^ k ∈ I from hIk.symm ▸ Ideal.mem_span_singleton_self _
  let x₀ : Q := π (ϖ ^ (m - k))
  have hx₀_kill : ∀ a ∈ J, a * x₀ = 0 := fun a ha ↦ by
    obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp (hIk ▸ ha : o ∈ Ideal.span {ϖ ^ k})
    change π (ϖ ^ k * u) * π (ϖ ^ (m - k)) = 0
    rw [← map_mul, show ϖ ^ k * u * ϖ ^ (m - k) = ϖ ^ m * u by
      rw [mul_right_comm, ← pow_add, Nat.add_sub_cancel' hkm], map_mul,
      Ideal.Quotient.eq_zero_iff_mem.mpr (hmax ▸ Ideal.mem_span_singleton_self _), zero_mul]
  let Φ := dvrQuotientDualMap (maximalIdeal O ^ m) J x₀ hx₀_kill
  refine ⟨LinearEquiv.ofBijective Φ ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_zero]; intro y hy
    obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective J y; obtain ⟨a, rfl⟩ :=
      Ideal.Quotient.mk_surjective q
    have h0 := LinearMap.congr_fun hy (Submodule.mkQ J 1); change π a * x₀ * 1 = 0 at h0
    rw [mul_one, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, hmax, Ideal.mem_span_singleton] at h0
    obtain ⟨u, hu⟩ := h0
    rw [show ϖ ^ m = ϖ ^ (m - k) * ϖ ^ k by rw [← pow_add, Nat.sub_add_cancel hkm], mul_assoc] at hu
    exact (Submodule.Quotient.mk_eq_zero J).mpr (show a ∈ I from hIk.symm ▸
      Ideal.mem_span_singleton.mpr ⟨u, mul_left_cancel₀ (pow_ne_zero (m - k) hϖ.ne_zero)
        (by rw [mul_comm] at hu; exact hu)⟩)
  · intro f; let z : Q := f (Submodule.mkQ J 1)
    have hzkill : π (ϖ ^ k) * z = 0 := by
      have h0 : π (ϖ ^ k) • Submodule.mkQ J (1 : Q) = 0 := by
        rw [← map_smul, smul_eq_mul, mul_one, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero J).mpr hπk]
      have hf0 := congrArg f h0; rwa [map_smul, map_zero, smul_eq_mul] at hf0
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective z
    have hbdvd : ϖ ^ m ∣ ϖ ^ k * b := by
      rw [← Ideal.mem_span_singleton, ← hmax, ← Ideal.Quotient.eq_zero_iff_mem]
      change π (ϖ ^ k * b) = 0; rwa [map_mul, hb]
    obtain ⟨c, hc⟩ := dvr_pow_dvd_cancel_left hϖ hkm hbdvd
    refine ⟨Submodule.mkQ J (π c), LinearMap.ext fun y ↦ ?_⟩
    obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective J y
    rw [show Φ (Submodule.mkQ J (π c)) (Submodule.mkQ J r) = π c * x₀ * r from rfl,
      show Submodule.mkQ J r = r • Submodule.mkQ J 1 by rw [← map_smul, smul_eq_mul, mul_one],
      f.map_smul, smul_eq_mul]
    change π c * x₀ * r = r * z
    have hbc : π b = π c * x₀ := by
      change π b = π c * π (ϖ ^ (m - k)); rw [← map_mul, hc, mul_comm]
    rw [← hb, hbc]; ring

/-- Any cyclic module `N` over `Q = O ⧸ maximalIdeal O ^ m` satisfies
`Nonempty (N ≃ₗ[Q] (N →ₗ[Q] Q))`. -/
theorem dvrQuotient_linearEquiv_dual_of_cyclic {O N : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (m : ℕ) [AddCommGroup N] [Module (O ⧸ maximalIdeal O ^ m) N]
    (hcyc : ∃ x : N, Submodule.span (O ⧸ maximalIdeal O ^ m) {x} = ⊤) :
    Nonempty (N ≃ₗ[O ⧸ maximalIdeal O ^ m] (N →ₗ[O ⧸ maximalIdeal O ^ m]
      (O ⧸ maximalIdeal O ^ m))) := by
  let Q := O ⧸ maximalIdeal O ^ m; obtain ⟨x, hx⟩ := hcyc
  let f : Q →ₗ[Q] N := LinearMap.toSpanSingleton Q N x
  let e₁ : (Q ⧸ LinearMap.ker f) ≃ₗ[Q] N := LinearMap.quotKerEquivOfSurjective f
    (LinearMap.range_eq_top.mp (by rw [LinearMap.range_toSpanSingleton]; exact hx))
  obtain ⟨e₂⟩ := dvrQuotient_quotient_linearEquiv_dual m (LinearMap.ker f)
  exact ⟨e₁.symm.trans (e₂.trans (LinearEquiv.congrLeft Q Q e₁))⟩

private noncomputable def piLinearEquivFunDual {R ι : Type*} [CommSemiring R] [Fintype ι]
    [DecidableEq ι] (M : ι → Type*) (N : Type*) [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] [AddCommMonoid N] [Module R N] :
    ((∀ i : ι, M i) →ₗ[R] N) ≃ₗ[R] (∀ i : ι, M i →ₗ[R] N) where
  toFun f i := f.comp (LinearMap.single R M i)
  invFun g := {
    toFun := fun x ↦ ∑ i : ι, g i (x i),
    map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib],
    map_smul' := fun _ _ ↦ by simp [Finset.smul_sum] }
  left_inv f := LinearMap.ext fun x ↦ by
    conv_rhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]; rfl
  right_inv g := funext fun i ↦ LinearMap.ext fun v ↦ by
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.single_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; rw [Pi.single_eq_of_ne hji, map_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma dvrQuotient_linearEquiv_dual_of_finite_aux {O N : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (m : ℕ) [AddCommGroup N] [Module O N]
    [Module (O ⧸ maximalIdeal O ^ m) N] [IsScalarTower O (O ⧸ maximalIdeal O ^ m) N]
    [Module.Finite (O ⧸ maximalIdeal O ^ m) N] :
    Nonempty (N ≃ₗ[O ⧸ maximalIdeal O ^ m] (N →ₗ[O ⧸ maximalIdeal O ^ m]
      (O ⧸ maximalIdeal O ^ m))) := by
  classical
  let Q := O ⧸ maximalIdeal O ^ m
  rcases eq_or_ne m 0 with rfl | _
  · have _ : Subsingleton Q := by dsimp [Q]; rw [pow_zero, Ideal.one_eq_top]; infer_instance
    have _ : Subsingleton N := Module.subsingleton Q N
    exact ⟨{
      toFun := fun _ ↦ 0, invFun := fun _ ↦ 0,
      left_inv := fun _ ↦ Subsingleton.elim _ _, right_inv := fun _ ↦ Subsingleton.elim _ _,
      map_add' := fun _ _ ↦ Subsingleton.elim _ _, map_smul' := fun _ _ ↦ Subsingleton.elim _ _ }⟩
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hq0 : algebraMap O Q (ϖ ^ m) = 0 := by
    rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem, hϖ.maximalIdeal_eq,
      Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton_self _
  have _ : Module.Finite O N := Module.Finite.trans Q N
  have htor : Module.IsTorsion O N := fun x ↦ ⟨⟨ϖ ^ m, mem_nonZeroDivisors_of_ne_zero
    (pow_ne_zero m hϖ.ne_zero)⟩, by
      change (ϖ ^ m) • x = 0; rw [← algebraMap_smul Q, hq0, zero_smul]⟩
  obtain ⟨ι, _, q, hq, k, ⟨e⟩⟩ := Module.equiv_directSum_of_isTorsion htor
  let ePiO : N ≃ₗ[O] (∀ i : ι, O ⧸ maximalIdeal O ^ k i) :=
    (e.trans (DirectSum.linearEquivFunOnFintype O ι _)).trans
      (LinearEquiv.piCongrRight fun i ↦ Submodule.quotEquivOfEq _ _ (by
        rw [Ideal.submodule_span_eq, (hq i).maximalIdeal_eq, Ideal.span_singleton_pow]))
  have hle_k : ∀ i : ι, maximalIdeal O ^ m ≤ maximalIdeal O ^ k i := fun i ↦ by
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
    have h0 : (ϖ ^ m) • ePiO.symm (Pi.single i (1 : O ⧸ maximalIdeal O ^ k i) :
        ∀ j : ι, O ⧸ maximalIdeal O ^ k j) = 0 := by rw [← algebraMap_smul Q, hq0, zero_smul]
    have hi := congrFun (by simpa using congrArg ePiO h0) i
    simp only [Pi.smul_apply, Pi.single_eq_same, Pi.zero_apply] at hi
    change algebraMap O (O ⧸ maximalIdeal O ^ k i) (ϖ ^ m) * 1 = 0 at hi
    rwa [mul_one, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem,
      hϖ.maximalIdeal_eq] at hi
  let J : ι → Ideal Q := fun i ↦ (maximalIdeal O ^ k i).map (algebraMap O Q)
  let qEquiv (i : ι) : (O ⧸ maximalIdeal O ^ k i) ≃ₗ[O] (Q ⧸ J i) :=
    { toFun := Ideal.Quotient.lift (maximalIdeal O ^ k i)
        ((Ideal.Quotient.mk (J i)).comp (algebraMap O Q)) (fun o ho ↦ by
          rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_map_of_mem _ ho)
      invFun := Ideal.Quotient.lift (J i) (Ideal.Quotient.lift (maximalIdeal O ^ m)
        (Ideal.Quotient.mk (maximalIdeal O ^ k i))
        (fun _ ho ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hle_k i ho)))
        (fun x hx ↦ by
          obtain ⟨o, ho, rfl⟩ := (Ideal.mem_map_iff_of_surjective _
            (Ideal.Quotient.mk_surjective (I := maximalIdeal O ^ m))).mp hx
          exact Ideal.Quotient.eq_zero_iff_mem.mpr ho)
      left_inv := fun x ↦ by obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
      right_inv := fun y ↦ by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
        obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
      map_add' := fun x y ↦ map_add _ x y
      map_smul' := fun o x ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk (J i) (algebraMap O Q (o * a)) =
          o • Ideal.Quotient.mk (J i) (algebraMap O Q a)
        rw [map_mul, ← Algebra.smul_def]
        rfl }
  let eQ_O : N ≃ₗ[O] (∀ i : ι, Q ⧸ J i) := ePiO.trans (LinearEquiv.piCongrRight qEquiv)
  let eQ : N ≃ₗ[Q] (∀ i : ι, Q ⧸ J i) :=
    { toFun := eQ_O, invFun := eQ_O.symm, left_inv := eQ_O.left_inv,
      right_inv := eQ_O.right_inv, map_add' := eQ_O.map_add
      map_smul' := fun q x ↦ by
        obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective q
        rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul, eQ_O.map_smul]
        ext i; exact (algebraMap_smul Q o (eQ_O x i)).symm }
  let eDual := piLinearEquivFunDual (R := Q) (fun i ↦ Q ⧸ J i) Q
  let eSummand : (∀ i : ι, Q ⧸ J i) ≃ₗ[Q] (∀ i : ι, (Q ⧸ J i) →ₗ[Q] Q) :=
    LinearEquiv.piCongrRight fun i ↦
      Classical.choice (dvrQuotient_quotient_linearEquiv_dual m (J i))
  exact ⟨eQ.trans (eSummand.trans (eDual.symm.trans (LinearEquiv.congrLeft Q Q eQ.symm)))⟩

/-- **General DVR-Quotient Self-Duality**: every finitely generated module `N` over
`Q := O ⧸ maximalIdeal O ^ m` satisfies `Nonempty (N ≃ₗ[Q] (N →ₗ[Q] Q))`. -/
theorem dvrQuotient_linearEquiv_dual_of_finite {O N : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (m : ℕ) [AddCommGroup N] [Module (O ⧸ maximalIdeal O ^ m) N]
    [Module.Finite (O ⧸ maximalIdeal O ^ m) N] :
    Nonempty (N ≃ₗ[O ⧸ maximalIdeal O ^ m] (N →ₗ[O ⧸ maximalIdeal O ^ m]
      (O ⧸ maximalIdeal O ^ m))) :=
  @dvrQuotient_linearEquiv_dual_of_finite_aux O N _ _ _ m _
    (Module.compHom N (algebraMap O _)) _ (IsScalarTower.of_compHom O _ N) _

/-- For finitely generated `N` over `Q = O ⧸ maximalIdeal O ^ m`, `N →ₗ[Q] Q` has the same
`O`-Fitting ideal and `O`-length as `N`. -/
theorem dvrQuotient_fittingIdeal_and_length_dual_eq {O N : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (m : ℕ) [AddCommGroup N] [Module O N]
    [Module (O ⧸ maximalIdeal O ^ m) N] [IsScalarTower O (O ⧸ maximalIdeal O ^ m) N]
    [Module.Finite (O ⧸ maximalIdeal O ^ m) N] :
    let Q := O ⧸ maximalIdeal O ^ m
    have _ : Module.Finite O N := Module.Finite.trans (R := O) (O ⧸ maximalIdeal O ^ m) N
    have _ : Module.Finite Q (N →ₗ[Q] Q) :=
      Module.Finite.equiv (Classical.choice (dvrQuotient_linearEquiv_dual_of_finite (O := O) m))
    have _ : Module.Finite O (N →ₗ[Q] Q) :=
      Module.Finite.trans (R := O) (O ⧸ maximalIdeal O ^ m) (N →ₗ[Q] Q)
    TauCeti.fittingIdeal O (N →ₗ[Q] Q) 0 = TauCeti.fittingIdeal O N 0 ∧
      Module.length O (N →ₗ[Q] Q) = Module.length O N := by
  intro Q
  obtain ⟨e⟩ := dvrQuotient_linearEquiv_dual_of_finite (O := O) (N := N) m
  let eO : N ≃ₗ[O] (N →ₗ[Q] Q) := e.restrictScalars O
  have _ : Module.Finite O N := Module.Finite.trans (R := O) (O ⧸ maximalIdeal O ^ m) N
  have _ : Module.Finite Q (N →ₗ[Q] Q) := Module.Finite.equiv e
  have _ : Module.Finite O (N →ₗ[Q] Q) :=
    Module.Finite.trans (R := O) (O ⧸ maximalIdeal O ^ m) (N →ₗ[Q] Q)
  exact ⟨(TauCeti.fittingIdeal_congr eO 0).symm, eO.length_eq.symm⟩

end DVRQuotientSelfDuality

section PontryaginDualLength

/-- **Module Length Lower Bound for Pontryagin Duals**:
`Module.length R M ≤ Module.length R (AddCommGroup.PontryaginDual M)`. -/
theorem length_le_length_pontryaginDual {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] :
    Module.length R M ≤ Module.length R (AddCommGroup.PontryaginDual M) := by
  rw [Module.length_eq_height, Module.length_eq_height, Order.height_le_iff]
  intro l _
  have hmono : StrictMono fun i : Fin (l.length + 1) ↦
      LinearMap.ker (CharacterModule.dual (R := R) (l i.rev).subtype) := by
    intro i j hij
    have hlt : l j.rev < l i.rev := l.strictMono (Fin.rev_lt_rev.mpr hij)
    have hle : LinearMap.ker (CharacterModule.dual (R := R) (l i.rev).subtype) ≤
        LinearMap.ker (CharacterModule.dual (R := R) (l j.rev).subtype) := fun χ hχ ↦ by
      rw [LinearMap.mem_ker] at hχ ⊢; ext ⟨x, hx⟩; exact DFunLike.congr_fun hχ ⟨x, hlt.le hx⟩
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    obtain ⟨x, hx_hi, hx_nlo⟩ := IsConcreteLE.exists_of_lt hlt
    let subLo : Submodule R (l i.rev) := (l j.rev).comap (l i.rev).subtype
    let q : (l i.rev ⧸ subLo) := Submodule.mkQ subLo ⟨x, hx_hi⟩
    have hq0 : q ≠ 0 := by
      dsimp only [q]; rw [ne_eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hx_nlo
    have hex : ∃ ψ : CharacterModule (l i.rev ⧸ subLo), ψ q ≠ 0 := by
      by_contra hall; push Not at hall
      exact hq0 (CharacterModule.eq_zero_of_character_apply hall)
    obtain ⟨ψ, hψ⟩ := hex
    obtain ⟨χ, hχ⟩ := CharacterModule.dual_surjective_of_injective (R := R)
      (l i.rev).subtype (Submodule.subtype_injective _)
      (ψ.comp (Submodule.mkQ subLo).toAddMonoidHom)
    have hχ_lo : χ ∈ LinearMap.ker (CharacterModule.dual (R := R) (l j.rev).subtype) := by
      rw [LinearMap.mem_ker]; ext ⟨y, hy⟩
      have h1 := DFunLike.congr_fun hχ ⟨y, hlt.le hy⟩
      change χ y = ψ (Submodule.mkQ subLo ⟨y, hlt.le hy⟩) at h1
      rwa [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero subLo).mpr hy, map_zero] at h1
    dsimp only at heq; rw [← heq] at hχ_lo
    exact hψ ((DFunLike.congr_fun hχ ⟨x, hx_hi⟩ : χ x = ψ q).symm.trans
      (DFunLike.congr_fun hχ_lo ⟨x, hx_hi⟩ : χ x = 0))
  exact Order.length_le_height
    (p := { length := l.length
            toFun := fun i ↦ LinearMap.ker (CharacterModule.dual (R := R) (l i.rev).subtype)
            step := fun i ↦ hmono (Fin.castSucc_lt_succ (i := i)) }) le_top

/-- **Pontryagin Dual Length Lower Bound from an Injective Linear Map**:
`f : N →ₗ[R] H` injective implies `Module.length R N ≤ Module.length R (PontryaginDual H)`. -/
theorem length_le_length_pontryaginDual_of_injective {R N H : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] [AddCommGroup H] [Module R H]
    (f : N →ₗ[R] H) (hf : Function.Injective f) :
    Module.length R N ≤ Module.length R (AddCommGroup.PontryaginDual H) :=
  (length_le_length_pontryaginDual (R := R) (M := N)).trans
    (Module.length_le_of_surjective (CharacterModule.dual f)
      ((AddCommGroup.PontryaginDual.precomp_surjective_iff_injective f.toAddMonoidHom).mpr hf))

/-- **DVR-Quotient Pontryagin Dual Length Lower Bound**: an embedding `Q →ₗ[Q] H` yields
`(m : ℕ∞) ≤ Module.length O (AddCommGroup.PontryaginDual H)`. -/
theorem le_length_pontryaginDual_of_dvrQuotient_embedding {O H : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (m : ℕ) [AddCommGroup H] [Module O H]
    [Module (O ⧸ maximalIdeal O ^ m) H] [IsScalarTower O (O ⧸ maximalIdeal O ^ m) H]
    (j : (O ⧸ maximalIdeal O ^ m) →ₗ[O ⧸ maximalIdeal O ^ m] H) (hj : Function.Injective j) :
    (m : ℕ∞) ≤ Module.length O (AddCommGroup.PontryaginDual H) := by
  rw [← IsDiscreteValuationRing.length_quotient_pow_maximalIdeal (R := O) m]
  exact length_le_length_pontryaginDual_of_injective (j.restrictScalars O) hj

end PontryaginDualLength

end GaloisDeformation
