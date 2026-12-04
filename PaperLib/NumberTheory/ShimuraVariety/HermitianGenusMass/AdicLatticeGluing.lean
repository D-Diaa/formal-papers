/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.CMGenusMass

import Mathlib.RingTheory.ClassGroup.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.AdicValuation.FaithfullyFlat
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Gluing

/-!
# Dedekind Adic Tensor Equivalence, Local-to-Global Criteria, and Lattice Modification

Let $E / F$ be an extension of number fields and let $V$ be an $E$-vector space with compatible
$F$- and $\mathcal{O}_E$-actions. Following H. Braun (*Ann. of Math.* (2) **42** (1941), 831–868),
G. Shimura (*Euler Products and Eisenstein Series*, CBMS **93**, AMS, 1997, §17), and J. Voight
(*Quaternion Algebras*, GTM **288**, Ch. 9), this module proves under standard Lean axioms (`0`
megatheorems):

1. **Adic integral-to-field tensor equivalence**: `adicTensorEquiv` identifies
   $\mathcal{O}_{F_{\mathfrak{p}}} \otimes_{\mathcal{O}_F} V \simeq_{\mathcal{O}_{F_{\mathfrak{p}}}}
   F_{\mathfrak{p}} \otimes_F V$ (`adicTensorEquiv_tmul`).
2. **Finiteness-free local-to-global Dedekind criteria**: proves the adic base-lattice unfolding
   (`adicBaseLattice_def`), containment (`le_iff_forall_adicBaseLattice_le`), equality
   (`eq_iff_forall_adicBaseLattice_eq`), vector membership
   (`mem_iff_forall_one_tmul_mem_adicBaseLattice`), and adic integrality
   (`mem_ringOfIntegers_iff_forall_adicCompletionIntegers`).
3. **Finite-support local lattice modification and genus isometry realization**: proves
   `exists_fullOELattice_with_local_modifications` and
   `exists_inSameCMHermitianGenus_with_local_isometries`.

-/

public section

noncomputable section

open Finset IsDedekindDomain NumberField UnitaryShimura PaperLib.UnitaryShimura
open scoped NumberField Pointwise TensorProduct WithZero nonZeroDivisors

namespace PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.AdicLatticeGluing
section AdicGluing

private theorem exists_pow_mul_mem_adicCompletionIntegers {F : Type*} [Field F] [NumberField F]
    (𝔭 : HeightOneSpectrum (𝓞 F)) {πK : 𝔭.adicCompletion F}
    (hπK_lt : Valued.v πK < (1 : ℤᵐ⁰)) (x : 𝔭.adicCompletion F) :
    ∃ k : ℕ, πK ^ k * x ∈ 𝔭.adicCompletionIntegers F := by
  by_cases hx0 : x = 0
  · refine ⟨0, ?_⟩
    rw [hx0, mul_zero]
    exact zero_mem _
  · by_cases hπ0 : Valued.v πK = 0
    · refine ⟨1, ?_⟩
      change Valued.v (πK ^ 1 * x) ≤ 1
      rw [pow_one, Valuation.map_mul, hπ0, zero_mul]
      exact zero_le_one
    · have ha_lt : WithZero.log (Valued.v πK) < 0 := by
        have hlt := hπK_lt
        rw [← WithZero.exp_log hπ0, WithZero.exp_lt_one_iff] at hlt
        exact hlt
      have hvx0 : Valued.v x ≠ 0 := (Valuation.ne_zero_iff Valued.v).mpr hx0
      let m : ℕ := (WithZero.log (Valued.v x)).toNat + 1
      refine ⟨m, ?_⟩
      change Valued.v (πK ^ m * x) ≤ 1
      rw [Valuation.map_mul, Valuation.map_pow, ← WithZero.exp_log hπ0,
        ← WithZero.exp_log hvx0, ← WithZero.exp_nsmul, ← WithZero.exp_add,
        WithZero.exp_le_one_iff, nsmul_eq_mul]
      have hlt_m : WithZero.log (Valued.v x) < m := by omega
      nlinarith

/-- Direct `HasQuotient` instance on `R`-submodules at `maxSynthPendingDepth = 1`. -/
scoped instance instHasQuotientSubmoduleSubtype {R V : Type*} [Ring R] [AddCommGroup V]
    [Module R V] (Λ : Submodule R V) : HasQuotient ↥Λ (Submodule R ↥Λ) :=
  Submodule.hasQuotient

/-- Direct `AddCommGroup` instance on `R`-submodule quotients at `maxSynthPendingDepth = 1`. -/
scoped instance instAddCommGroupSubmoduleQuotient {R V : Type*} [Ring R] [AddCommGroup V]
    [Module R V] (Λ : Submodule R V) (p : Submodule R ↥Λ) : AddCommGroup (↥Λ ⧸ p) :=
  Submodule.Quotient.addCommGroup p

/-- Direct `AddCommGroup` instance on submodules of tensor products at
`maxSynthPendingDepth = 1`. -/
scoped instance instAddCommGroupSubmoduleTensor {R M N S : Type*} [CommSemiring R] [Ring S]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] [Module S (M ⊗[R] N)]
    (U : Submodule S (M ⊗[R] N)) : AddCommGroup ↥U :=
  U.addCommGroup

/-- Quotient equality and `quotientRel` characterization for `adicCompletionIntegers`-submodules,
checked once so downstream proofs avoid repeated `ValuationSubring` `whnf` comparisons. -/
theorem adicSubmodule_quotient_eq {F V : Type*} [Field F] [NumberField F]
    [AddCommGroup V] [Module F V] {𝔭 : HeightOneSpectrum (𝓞 F)}
    {Λ : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V)}
    (p : Submodule (𝔭.adicCompletionIntegers F) ↥Λ) {x y : ↥Λ} :
    (Submodule.Quotient.mk (p := p) x = Submodule.Quotient.mk (p := p) y ↔ x - y ∈ p) ∧
    (p.quotientRel x y ↔ x - y ∈ p) :=
  ⟨Submodule.Quotient.eq p, Submodule.quotientRel_def p⟩

private theorem exists_nonzero_ringOfIntegers_mul_mem_adicCompletionIntegers
    (F : Type*) [Field F] [NumberField F] (𝔭 : HeightOneSpectrum (𝓞 F))
    (x : 𝔭.adicCompletion F) :
    ∃ c : (𝓞 F)⁰,
      algebraMap F (𝔭.adicCompletion F) (algebraMap (𝓞 F) F c.1) * x ∈
        𝔭.adicCompletionIntegers F := by
  obtain ⟨π, hπ_mem, hπ_ne⟩ : ∃ π, π ∈ 𝔭.asIdeal ∧ π ≠ 0 := by
    by_contra! hall
    exact 𝔭.ne_bot ((Submodule.eq_bot_iff _).mpr hall)
  let πF : F := algebraMap (𝓞 F) F π
  let πK : 𝔭.adicCompletion F := algebraMap F (𝔭.adicCompletion F) πF
  have hπK_lt : Valued.v πK < (1 : ℤᵐ⁰) := by
    have hval : Valued.v πK = 𝔭.valuation F πF := 𝔭.valuedAdicCompletion_eq_valuation' πF
    rw [hval, 𝔭.valuation_of_algebraMap]
    exact (𝔭.intValuation_lt_one_iff_mem π).mpr hπ_mem
  obtain ⟨n, hn⟩ := exists_pow_mul_mem_adicCompletionIntegers 𝔭 hπK_lt x
  refine ⟨⟨π ^ n, pow_mem (mem_nonZeroDivisors_of_ne_zero hπ_ne) n⟩, ?_⟩
  rwa [map_pow, map_pow]

private theorem exists_common_denom_repr {F V : Type*} [Field F] [NumberField F]
    [AddCommGroup V] [Module F V] [Module (𝓞 F) V] [IsScalarTower (𝓞 F) F V]
    (𝔭 : HeightOneSpectrum (𝓞 F)) (w : 𝔭.adicCompletionIntegers F ⊗[𝓞 F] V) :
    let bF := Module.Basis.ofVectorSpace F V
    ∃ (c : (𝓞 F)⁰) (f : Module.Basis.ofVectorSpaceIndex F V →₀ 𝔭.adicCompletionIntegers F),
      w = f.sum fun i o ↦ o ⊗ₜ[𝓞 F] ((algebraMap (𝓞 F) F c.1)⁻¹ • bF i) := by
  classical
  intro bF
  induction w using TensorProduct.inductionOn with
  | tmul o v =>
    let r : Module.Basis.ofVectorSpaceIndex F V →₀ F := bF.repr v
    have hsurj : ∀ i : Module.Basis.ofVectorSpaceIndex F V,
        ∃ p : 𝓞 F × (𝓞 F)⁰, algebraMap (𝓞 F) F p.1 / algebraMap (𝓞 F) F p.2.1 = r i := fun i ↦ by
      obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj (𝓞 F)⁰ (r i)
      have hs_ne : algebraMap (𝓞 F) F s.1 ≠ 0 :=
        (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)).mpr
          (mem_nonZeroDivisors_iff_ne_zero.mp s.2)
      refine ⟨(a, s), ?_⟩
      rw [div_eq_iff hs_ne]
      exact has.symm
    choose numDen hnumDen using hsurj
    let c : (𝓞 F)⁰ := ∏ i ∈ r.support, (numDen i).2
    have hc_ne : algebraMap (𝓞 F) F c.1 ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp c.2)
    have hmul_mem : ∀ i ∈ r.support, ∃ m : 𝓞 F,
        algebraMap (𝓞 F) F m = algebraMap (𝓞 F) F c.1 * r i := fun i hi ↦ by
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun j ↦ ((numDen j).2 : 𝓞 F)) hi
      have hc_val : (c : 𝓞 F) = ∏ j ∈ r.support, ((numDen j).2 : 𝓞 F) := by simp [c]
      have hs_ne : algebraMap (𝓞 F) F (numDen i).2.1 ≠ 0 :=
        (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)).mpr
          (mem_nonZeroDivisors_iff_ne_zero.mp (numDen i).2.2)
      refine ⟨(numDen i).1 * q, ?_⟩
      rw [← hnumDen i, map_mul, show c.1 = (numDen i).2.1 * q from hc_val.trans hq, map_mul]
      field_simp [hs_ne]
    let coeff : Module.Basis.ofVectorSpaceIndex F V → 𝓞 F := fun i ↦
      if hi : i ∈ r.support then (hmul_mem i hi).choose else 0
    have hcoeff_eq : ∀ i ∈ r.support,
        algebraMap (𝓞 F) F (coeff i) = algebraMap (𝓞 F) F c.1 * r i := fun i hi ↦ by
      simp only [coeff, hi, ↓reduceDIte]
      exact (hmul_mem i hi).choose_spec
    have hv_eq : v = ∑ i ∈ r.support, coeff i • ((algebraMap (𝓞 F) F c.1)⁻¹ • bF i) := by
      conv_lhs => rw [← bF.linearCombination_repr v]
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← algebraMap_smul F (coeff i), smul_smul, hcoeff_eq i hi]
      congr 1
      change r i = algebraMap (𝓞 F) F c.1 * r i * (algebraMap (𝓞 F) F c.1)⁻¹
      field_simp [hc_ne]
    let f : Module.Basis.ofVectorSpaceIndex F V →₀ 𝔭.adicCompletionIntegers F :=
      Finsupp.onFinset r.support (fun i ↦ coeff i • o) (fun i hi ↦ by
        by_contra hnot
        simp only [coeff, hnot, ↓reduceDIte, zero_smul] at hi
        exact hi rfl)
    refine ⟨c, f, ?_⟩
    have hf_supp : f.support ⊆ r.support := Finsupp.support_onFinset_subset
    rw [hv_eq, TensorProduct.tmul_sum, Finsupp.sum]
    symm
    refine (Finset.sum_subset hf_supp (fun i _ hnot ↦ ?_)).trans
      (Finset.sum_congr rfl fun i _ ↦ ?_)
    · rw [Finsupp.notMem_support_iff.mp hnot, TensorProduct.zero_tmul]
    · simp only [f, Finsupp.onFinset_apply]
      exact TensorProduct.smul_tmul (coeff i) o ((algebraMap (𝓞 F) F c.1)⁻¹ • bF i)
  | add x y ihx ihy =>
    obtain ⟨c₁, f₁, rfl⟩ := ihx
    obtain ⟨c₂, f₂, rfl⟩ := ihy
    let c : (𝓞 F)⁰ := c₁ * c₂
    have hc₁_ne : algebraMap (𝓞 F) F c₁.1 ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp c₁.2)
    have hc₂_ne : algebraMap (𝓞 F) F c₂.1 ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp c₂.2)
    let g₁ : Module.Basis.ofVectorSpaceIndex F V →₀ 𝔭.adicCompletionIntegers F :=
      f₁.mapRange (fun o ↦ c₂.1 • o) (smul_zero _)
    let g₂ : Module.Basis.ofVectorSpaceIndex F V →₀ 𝔭.adicCompletionIntegers F :=
      f₂.mapRange (fun o ↦ c₁.1 • o) (smul_zero _)
    refine ⟨c, g₁ + g₂, ?_⟩
    have hzero_tmul : ∀ i : Module.Basis.ofVectorSpaceIndex F V,
        (0 : 𝔭.adicCompletionIntegers F) ⊗ₜ[𝓞 F] ((algebraMap (𝓞 F) F c.1)⁻¹ • bF i) = 0 :=
      fun i ↦ by rw [TensorProduct.zero_tmul]
    have h₁ : f₁.sum (fun i o ↦ o ⊗ₜ[𝓞 F] ((algebraMap (𝓞 F) F c₁.1)⁻¹ • bF i)) =
        g₁.sum (fun i o ↦ o ⊗ₜ[𝓞 F] ((algebraMap (𝓞 F) F c.1)⁻¹ • bF i)) := by
      rw [Finsupp.sum_mapRange_index hzero_tmul]
      refine Finsupp.sum_congr fun i _ ↦ ?_
      have hscale : (algebraMap (𝓞 F) F c₁.1)⁻¹ • bF i =
          c₂.1 • ((algebraMap (𝓞 F) F c.1)⁻¹ • bF i) := by
        rw [← algebraMap_smul F c₂.1, smul_smul]
        congr 1
        change (algebraMap (𝓞 F) F c₁.1)⁻¹ =
          algebraMap (𝓞 F) F c₂.1 * (algebraMap (𝓞 F) F (c₁.1 * c₂.1))⁻¹
        rw [map_mul]
        field_simp [hc₁_ne, hc₂_ne]
      rw [hscale]
      exact (TensorProduct.smul_tmul c₂.1 _ _).symm
    have h₂ : f₂.sum (fun i o ↦ o ⊗ₜ[𝓞 F] ((algebraMap (𝓞 F) F c₂.1)⁻¹ • bF i)) =
        g₂.sum (fun i o ↦ o ⊗ₜ[𝓞 F] ((algebraMap (𝓞 F) F c.1)⁻¹ • bF i)) := by
      rw [Finsupp.sum_mapRange_index hzero_tmul]
      refine Finsupp.sum_congr fun i _ ↦ ?_
      have hscale : (algebraMap (𝓞 F) F c₂.1)⁻¹ • bF i =
          c₁.1 • ((algebraMap (𝓞 F) F c.1)⁻¹ • bF i) := by
        rw [← algebraMap_smul F c₁.1, smul_smul]
        congr 1
        change (algebraMap (𝓞 F) F c₂.1)⁻¹ =
          algebraMap (𝓞 F) F c₁.1 * (algebraMap (𝓞 F) F (c₁.1 * c₂.1))⁻¹
        rw [map_mul]
        field_simp [hc₁_ne, hc₂_ne]
      rw [hscale]
      exact (TensorProduct.smul_tmul c₁.1 _ _).symm
    rw [h₁, h₂, ← Finsupp.sum_add_index' hzero_tmul
      (fun i o₁ o₂ ↦ TensorProduct.add_tmul o₁ o₂ ((algebraMap (𝓞 F) F c.1)⁻¹ • bF i))]

/-- Canonical `R_𝔭`-linear map from `R_𝔭 ⊗[𝓞 F] V` to `F_𝔭 ⊗[F] V`. -/
@[expose]
def adicTensorHom (F V : Type*) [Field F] [NumberField F]
    [AddCommGroup V] [Module F V] [Module (𝓞 F) V] [IsScalarTower (𝓞 F) F V]
    (𝔭 : HeightOneSpectrum (𝓞 F)) :
    (𝔭.adicCompletionIntegers F ⊗[𝓞 F] V) →ₗ[𝔭.adicCompletionIntegers F]
      (𝔭.adicCompletion F ⊗[F] V) :=
  let fwdOF : (𝔭.adicCompletionIntegers F ⊗[𝓞 F] V) →ₗ[𝓞 F] (𝔭.adicCompletion F ⊗[F] V) :=
    TensorProduct.lift
      { toFun := fun o ↦
          { toFun := fun v ↦ (o : 𝔭.adicCompletion F) ⊗ₜ[F] v
            map_add' := fun v₁ v₂ ↦ TensorProduct.tmul_add _ v₁ v₂
            map_smul' := fun r v ↦ by
              dsimp only [RingHom.id_apply]
              rw [← algebraMap_smul F r v, ← TensorProduct.smul_tmul,
                TensorProduct.smul_tmul', Algebra.smul_def, Algebra.smul_def,
                IsScalarTower.algebraMap_apply (𝓞 F) F (𝔭.adicCompletion F), mul_comm] }
        map_add' := fun o₁ o₂ ↦ LinearMap.ext fun v ↦ TensorProduct.add_tmul _ _ v
        map_smul' := fun r o ↦ LinearMap.ext fun v ↦ by
          dsimp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
          rw [TensorProduct.smul_tmul']
          congr 1 }
  { toFun := fwdOF
    map_add' := fwdOF.map_add
    map_smul' := fun c w ↦ by
      dsimp only [RingHom.id_apply]
      induction w using TensorProduct.inductionOn with
      | tmul o v =>
        rw [TensorProduct.smul_tmul']
        change ((c * o : 𝔭.adicCompletionIntegers F) : 𝔭.adicCompletion F) ⊗ₜ[F] v =
          c • ((o : 𝔭.adicCompletion F) ⊗ₜ[F] v)
        rw [TensorProduct.smul_tmul']
        rfl
      | add x y ihx ihy =>
        rw [smul_add, map_add, ihx, ihy, map_add, smul_add] }

private theorem adicTensorHom_tmul (F V : Type*) [Field F] [NumberField F]
    [AddCommGroup V] [Module F V] [Module (𝓞 F) V] [IsScalarTower (𝓞 F) F V]
    (𝔭 : HeightOneSpectrum (𝓞 F)) (o : 𝔭.adicCompletionIntegers F) (v : V) :
    adicTensorHom F V 𝔭 (o ⊗ₜ[𝓞 F] v) = (o : 𝔭.adicCompletion F) ⊗ₜ[F] v :=
  TensorProduct.lift.tmul o v

/-- Canonical $\mathcal{O}_{F_{\mathfrak{p}}}$-linear equivalence between
$\mathcal{O}_{F_{\mathfrak{p}}} \otimes_{\mathcal{O}_F} V$ and $F_{\mathfrak{p}} \otimes_F V$
for an $F$-vector space $V$. -/
@[expose]
def adicTensorEquiv (F V : Type*) [Field F] [NumberField F]
    [AddCommGroup V] [Module F V] [Module (𝓞 F) V] [IsScalarTower (𝓞 F) F V]
    (𝔭 : HeightOneSpectrum (𝓞 F)) :
    (𝔭.adicCompletionIntegers F ⊗[𝓞 F] V) ≃ₗ[𝔭.adicCompletionIntegers F]
      (𝔭.adicCompletion F ⊗[F] V) :=
  LinearEquiv.ofBijective (adicTensorHom F V 𝔭) ⟨by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    classical
    let bF := Module.Basis.ofVectorSpace F V
    obtain ⟨c, f, rfl⟩ := exists_common_denom_repr 𝔭 w
    have hc_ne : algebraMap (𝓞 F) F c.1 ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp c.2)
    have hcK_ne : algebraMap F (𝔭.adicCompletion F) (algebraMap (𝓞 F) F c.1) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap F (𝔭.adicCompletion F)).injective).mpr hc_ne
    have hf_zero : f = 0 := by
      refine Finsupp.ext fun j ↦ Subtype.ext ?_
      let coordBil : 𝔭.adicCompletion F →ₗ[F] V →ₗ[F] 𝔭.adicCompletion F :=
        { toFun := fun a ↦
            { toFun := fun v ↦ a * algebraMap F (𝔭.adicCompletion F) (bF.coord j v)
              map_add' := fun v₁ v₂ ↦ by rw [map_add, map_add, mul_add]
              map_smul' := fun r v ↦ by
                dsimp only [RingHom.id_apply]
                rw [map_smul, smul_eq_mul, map_mul, Algebra.smul_def, mul_left_comm] }
          map_add' := fun a₁ a₂ ↦ LinearMap.ext fun v ↦ add_mul a₁ a₂ _
          map_smul' := fun r a ↦ LinearMap.ext fun v ↦ by
            dsimp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
            rw [Algebra.smul_def, Algebra.smul_def, mul_assoc] }
      let coordMap : (𝔭.adicCompletion F ⊗[F] V) →ₗ[F] 𝔭.adicCompletion F :=
        TensorProduct.lift coordBil
      have h0 : coordMap (adicTensorHom F V 𝔭
          (f.sum fun i o ↦ o ⊗ₜ[𝓞 F] ((algebraMap (𝓞 F) F c.1)⁻¹ • bF i))) = 0 := by
        rw [LinearMap.mem_ker.mp hw, map_zero]
      rw [Finsupp.sum, map_sum, map_sum] at h0
      have hsum_eval :
          (∑ i ∈ f.support, coordMap (adicTensorHom F V 𝔭
            ((f i) ⊗ₜ[𝓞 F] ((algebraMap (𝓞 F) F c.1)⁻¹ • bF i)))) =
          ((f j : 𝔭.adicCompletionIntegers F) : 𝔭.adicCompletion F) *
            (algebraMap F (𝔭.adicCompletion F) (algebraMap (𝓞 F) F c.1))⁻¹ := by
        have hterm : ∀ i : Module.Basis.ofVectorSpaceIndex F V,
            coordMap (adicTensorHom F V 𝔭
              ((f i) ⊗ₜ[𝓞 F] ((algebraMap (𝓞 F) F c.1)⁻¹ • bF i))) =
              if i = j then
                ((f j : 𝔭.adicCompletionIntegers F) : 𝔭.adicCompletion F) *
                  (algebraMap F (𝔭.adicCompletion F) (algebraMap (𝓞 F) F c.1))⁻¹
              else 0 := fun i ↦ by
          rw [adicTensorHom_tmul]
          dsimp only [coordMap]
          rw [TensorProduct.lift.tmul]
          dsimp only [coordBil, LinearMap.coe_mk, AddHom.coe_mk]
          rw [map_smul, bF.coord_apply, bF.repr_self, Finsupp.single_apply]
          split_ifs with hij
          · subst hij
            simp
          · simp
        rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
        by_cases hj : j ∈ f.support
        · rw [Finset.sum_ite_eq' f.support j, ite_eq_left hj]
        · rw [Finset.sum_ite_eq' f.support j, ite_eq_right hj,
            Finsupp.notMem_support_iff.mp hj, ZeroMemClass.coe_zero, zero_mul]
      rw [hsum_eval] at h0
      exact (mul_eq_zero.mp h0).resolve_right (inv_ne_zero hcK_ne)
    rw [hf_zero, Finsupp.sum_zero_index], by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x v =>
      obtain ⟨c, ho⟩ := exists_nonzero_ringOfIntegers_mul_mem_adicCompletionIntegers F 𝔭 x
      have hc_ne : algebraMap (𝓞 F) F c.1 ≠ 0 :=
        (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)).mpr
          (mem_nonZeroDivisors_iff_ne_zero.mp c.2)
      have hcK_ne : algebraMap F (𝔭.adicCompletion F) (algebraMap (𝓞 F) F c.1) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap F (𝔭.adicCompletion F)).injective).mpr hc_ne
      refine ⟨(⟨_, ho⟩ : 𝔭.adicCompletionIntegers F) ⊗ₜ[𝓞 F]
        ((algebraMap (𝓞 F) F c.1)⁻¹ • v), ?_⟩
      rw [adicTensorHom_tmul]
      change (algebraMap F (𝔭.adicCompletion F) (algebraMap (𝓞 F) F c.1) * x) ⊗ₜ[F]
          ((algebraMap (𝓞 F) F c.1)⁻¹ • v) = x ⊗ₜ[F] v
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, map_inv₀,
        inv_mul_cancel_left₀ hcK_ne]
    | add z₁ z₂ ih₁ ih₂ =>
      obtain ⟨w₁, rfl⟩ := ih₁
      obtain ⟨w₂, rfl⟩ := ih₂
      exact ⟨w₁ + w₂, map_add (adicTensorHom F V 𝔭) w₁ w₂⟩⟩

/-- Evaluation of `adicTensorEquiv` on pure tensors. -/
@[scoped simp]
theorem adicTensorEquiv_tmul (F V : Type*) [Field F] [NumberField F]
    [AddCommGroup V] [Module F V] [Module (𝓞 F) V] [IsScalarTower (𝓞 F) F V]
    (𝔭 : HeightOneSpectrum (𝓞 F)) (o : 𝔭.adicCompletionIntegers F) (v : V) :
    adicTensorEquiv F V 𝔭 (o ⊗ₜ[𝓞 F] v) = (o : 𝔭.adicCompletion F) ⊗ₜ[F] v :=
  adicTensorHom_tmul F V 𝔭 o v

/-- `adicTensorEquiv` carries `M.baseChange (𝔭.adicCompletionIntegers F)` onto the
`𝔭.adicCompletionIntegers F`-span of `1 ⊗ₜ v` (`v ∈ M`). -/
theorem map_baseChange_adicCompletionTensorEquiv_of_tower {F V : Type*}
    [Field F] [NumberField F] [AddCommGroup V] [Module F V]
    [Module (𝓞 F) V] [IsScalarTower (𝓞 F) F V]
    (𝔭 : HeightOneSpectrum (𝓞 F)) (M : Submodule (𝓞 F) V) :
    Submodule.map (adicTensorEquiv F V 𝔭).toLinearMap
        (M.baseChange (𝔭.adicCompletionIntegers F)) =
      Submodule.span (𝔭.adicCompletionIntegers F)
        ((fun v : V ↦ (1 : 𝔭.adicCompletion F) ⊗ₜ[F] v) '' (M : Set V)) := by
  rw [Submodule.baseChange_eq_span, Submodule.map_span]
  congr 1
  ext z
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨v, hv, ?_⟩
    rw [LinearEquiv.coe_coe, TensorProduct.mk_apply, adicTensorEquiv_tmul,
      OneMemClass.coe_one]
  · rintro ⟨v, hv, rfl⟩
    refine ⟨(1 : 𝔭.adicCompletionIntegers F) ⊗ₜ[𝓞 F] v, ⟨v, hv, rfl⟩, ?_⟩
    rw [LinearEquiv.coe_coe, adicTensorEquiv_tmul, OneMemClass.coe_one]

/-- Definitional unfolding of `adicBaseLattice F 𝔭 L` as the `𝔭`-adic integral span of
`1 ⊗ₜ L`. -/
theorem adicBaseLattice_def (F : Type*) [Field F] [NumberField F]
    {E : Type*} [Field E] {V : Type*} [AddCommGroup V] [Module F V] [Module (𝓞 E) V]
    (𝔭 : HeightOneSpectrum (𝓞 F)) (L : Submodule (𝓞 E) V) :
    adicBaseLattice F 𝔭 L = Submodule.span (𝔭.adicCompletionIntegers F)
      ((fun v : V ↦ (1 : 𝔭.adicCompletion F) ⊗ₜ[F] v) '' (L : Set V)) := rfl

/-- **Local-to-Global Containment for `adicBaseLattice`**: over a number field `F`, `M₁ ≤ M₂` if
and only if `adicBaseLattice F 𝔭 M₁ ≤ adicBaseLattice F 𝔭 M₂` at every finite place `𝔭` of `F`. -/
theorem le_iff_forall_adicBaseLattice_le {F E V : Type*} [Field F] [NumberField F]
    [Field E] [Algebra F E] [AddCommGroup V] [Module E V] [Module F V]
    [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (M₁ M₂ : Submodule (𝓞 E) V) :
    M₁ ≤ M₂ ↔ ∀ 𝔭 : HeightOneSpectrum (𝓞 F),
      adicBaseLattice F 𝔭 M₁ ≤ adicBaseLattice F 𝔭 M₂ := by
  let _ : Module (𝓞 F) V := Module.compHom V (algebraMap (𝓞 F) F)
  have : IsScalarTower (𝓞 F) F V := ⟨fun r a v ↦ mul_smul (algebraMap (𝓞 F) F r) a v⟩
  have : IsScalarTower (𝓞 F) (𝓞 E) V := ⟨fun r s v ↦ by
    change (r • s) • v = algebraMap (𝓞 F) F r • (s • v)
    rw [Algebra.smul_def, ← algebraMap_smul E, map_mul, mul_smul, algebraMap_smul E s v,
      ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E, IsScalarTower.algebraMap_apply (𝓞 F) F E]
    exact algebraMap_smul E (algebraMap (𝓞 F) F r) (s • v)⟩
  have hle_res : M₁ ≤ M₂ ↔ M₁.restrictScalars (𝓞 F) ≤ M₂.restrictScalars (𝓞 F) := Iff.rfl
  rw [hle_res, TauCeti.le_iff_forall_baseChange_adicCompletionIntegers_le F
    (NumberField.RingOfIntegers.not_isField F)]
  refine forall_congr' fun 𝔭 ↦ ?_
  have hm₁ := map_baseChange_adicCompletionTensorEquiv_of_tower 𝔭 (M₁.restrictScalars (𝓞 F))
  have hm₂ := map_baseChange_adicCompletionTensorEquiv_of_tower 𝔭 (M₂.restrictScalars (𝓞 F))
  rw [Submodule.coe_restrictScalars] at hm₁ hm₂
  rw [adicBaseLattice_def, adicBaseLattice_def, ← hm₁, ← hm₂]
  exact ⟨Submodule.map_mono, fun h x hx ↦ by
    obtain ⟨y, hy, heq⟩ := h ⟨x, hx, rfl⟩
    rwa [(adicTensorEquiv F V 𝔭).injective heq] at hy⟩

/-- **Local-to-Global Equality for `adicBaseLattice`**. -/
theorem eq_iff_forall_adicBaseLattice_eq {F E V : Type*} [Field F] [NumberField F]
    [Field E] [Algebra F E] [AddCommGroup V] [Module E V] [Module F V]
    [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (M₁ M₂ : Submodule (𝓞 E) V) :
    M₁ = M₂ ↔ ∀ 𝔭 : HeightOneSpectrum (𝓞 F),
      adicBaseLattice F 𝔭 M₁ = adicBaseLattice F 𝔭 M₂ := by
  rw [le_antisymm_iff, le_iff_forall_adicBaseLattice_le (F := F) (E := E),
    le_iff_forall_adicBaseLattice_le (F := F) (E := E), ← forall_and]
  exact forall_congr' fun _ ↦ le_antisymm_iff.symm

/-- **Local-to-Global Vector Membership Criterion for `adicBaseLattice`**. -/
theorem mem_iff_forall_one_tmul_mem_adicBaseLattice {F E V : Type*} [Field F] [NumberField F]
    [Field E] [Algebra F E] [AddCommGroup V] [Module E V] [Module F V]
    [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (M : Submodule (𝓞 E) V) (v : V) :
    v ∈ M ↔ ∀ 𝔭 : HeightOneSpectrum (𝓞 F),
      (1 : 𝔭.adicCompletion F) ⊗ₜ[F] v ∈ adicBaseLattice F 𝔭 M := by
  let _ : Module (𝓞 F) V := Module.compHom V (algebraMap (𝓞 F) F)
  have : IsScalarTower (𝓞 F) F V := ⟨fun r a w ↦ mul_smul (algebraMap (𝓞 F) F r) a w⟩
  have : IsScalarTower (𝓞 F) (𝓞 E) V := ⟨fun r s w ↦ by
    change (r • s) • w = algebraMap (𝓞 F) F r • (s • w)
    rw [Algebra.smul_def, ← algebraMap_smul E, map_mul, mul_smul, algebraMap_smul E s w,
      ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E, IsScalarTower.algebraMap_apply (𝓞 F) F E]
    exact algebraMap_smul E (algebraMap (𝓞 F) F r) (s • w)⟩
  have hmem_res : v ∈ M ↔ Submodule.span (𝓞 F) {v} ≤ M.restrictScalars (𝓞 F) := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact Iff.rfl
  rw [hmem_res, TauCeti.le_iff_forall_baseChange_adicCompletionIntegers_le F
    (NumberField.RingOfIntegers.not_isField F)]
  refine forall_congr' fun 𝔭 ↦ ?_
  have hmap_v : Submodule.map (adicTensorEquiv F V 𝔭).toLinearMap
      ((Submodule.span (𝓞 F) {v}).baseChange (𝔭.adicCompletionIntegers F)) =
      Submodule.span (𝔭.adicCompletionIntegers F) {(1 : 𝔭.adicCompletion F) ⊗ₜ[F] v} := by
    rw [Submodule.baseChange_span, Set.image_singleton, Submodule.map_span, Set.image_singleton,
      LinearEquiv.coe_coe, TensorProduct.mk_apply, adicTensorEquiv_tmul,
      OneMemClass.coe_one]
  have hm := map_baseChange_adicCompletionTensorEquiv_of_tower 𝔭 (M.restrictScalars (𝓞 F))
  rw [Submodule.coe_restrictScalars] at hm
  constructor
  · intro h
    have hle := Submodule.map_mono (f := (adicTensorEquiv F V 𝔭).toLinearMap) h
    rw [hmap_v, hm, Submodule.span_singleton_le_iff_mem] at hle
    exact hle
  · intro hv x hx
    have hle : Submodule.span (𝔭.adicCompletionIntegers F)
        {(1 : 𝔭.adicCompletion F) ⊗ₜ[F] v} ≤ adicBaseLattice F 𝔭 M := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact hv
    rw [adicBaseLattice_def, ← hmap_v, ← hm] at hle
    obtain ⟨y, hy, heq⟩ := hle ⟨x, hx, rfl⟩
    rwa [(adicTensorEquiv F V 𝔭).injective heq] at hy

/-- **Local-to-Global Dedekind Adic Integrality Criterion**: an element `x ∈ F` belongs to `𝓞 F`
if and only if `algebraMap F (𝔭.adicCompletion F) x ∈ 𝔭.adicCompletionIntegers F` at every
`𝔭 : HeightOneSpectrum (𝓞 F)`. -/
theorem mem_ringOfIntegers_iff_forall_adicCompletionIntegers {F : Type*} [Field F]
    [NumberField F] (x : F) :
    x ∈ Set.range (algebraMap (𝓞 F) F) ↔
      ∀ 𝔭 : HeightOneSpectrum (𝓞 F),
        algebraMap F (𝔭.adicCompletion F) x ∈ 𝔭.adicCompletionIntegers F := by
  let M : Submodule (𝓞 F) F := 1
  have hxM : x ∈ M ↔ x ∈ Set.range (algebraMap (𝓞 F) F) := Submodule.mem_one
  rw [← hxM, mem_iff_forall_one_tmul_mem_adicBaseLattice (F := F) (E := F) (V := F) M x]
  let mulMap : ∀ 𝔭 : HeightOneSpectrum (𝓞 F),
      (𝔭.adicCompletion F ⊗[F] F) →ₗ[𝔭.adicCompletion F] 𝔭.adicCompletion F := fun 𝔭 ↦
    { toFun := TensorProduct.lift
        ({ toFun := fun a ↦
            ({ toFun := fun b ↦ a * algebraMap F (𝔭.adicCompletion F) b
               map_add' := fun b₁ b₂ ↦ by rw [map_add, mul_add]
               map_smul' := fun c b ↦ by
                 dsimp only [RingHom.id_apply, smul_eq_mul]
                 rw [map_mul, Algebra.smul_def, mul_left_comm] } :
              F →ₗ[F] 𝔭.adicCompletion F)
           map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ add_mul a₁ a₂ _
           map_smul' := fun c a ↦ LinearMap.ext fun b ↦ by
             dsimp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
             rw [Algebra.smul_def, Algebra.smul_def, mul_assoc] } :
          𝔭.adicCompletion F →ₗ[F] F →ₗ[F] 𝔭.adicCompletion F)
      map_add' := map_add _
      map_smul' := fun c z ↦ by
        dsimp only [RingHom.id_apply]
        induction z using TensorProduct.inductionOn with
        | tmul a b =>
          rw [TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.lift.tmul,
            TensorProduct.lift.tmul]
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          change (c * a) * algebraMap F (𝔭.adicCompletion F) b =
            c * (a * algebraMap F (𝔭.adicCompletion F) b)
          rw [mul_assoc]
        | add z₁ z₂ h₁ h₂ =>
          rw [smul_add, map_add, h₁, h₂, map_add, smul_add] }
  have hmul_inj : ∀ 𝔭 : HeightOneSpectrum (𝓞 F), Function.Injective (mulMap 𝔭) := fun 𝔭 ↦ by
    have hleft : ∀ z : 𝔭.adicCompletion F ⊗[F] F,
        (mulMap 𝔭 z) ⊗ₜ[F] (1 : F) = z := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul a b =>
        change (a * algebraMap F (𝔭.adicCompletion F) b) ⊗ₜ[F] (1 : F) = a ⊗ₜ[F] b
        have hb : b = b • (1 : F) := by rw [smul_eq_mul, mul_one]
        conv_rhs => rw [hb]
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_comm]
      | add z₁ z₂ h₁ h₂ =>
        rw [map_add, TensorProduct.add_tmul, h₁, h₂]
    intro z₁ z₂ h
    rw [← hleft z₁, ← hleft z₂, h]
  refine forall_congr' fun 𝔭 ↦ ?_
  have hadic_M : ∀ z : 𝔭.adicCompletion F ⊗[F] F,
      z ∈ adicBaseLattice F 𝔭 M ↔ mulMap 𝔭 z ∈ 𝔭.adicCompletionIntegers F := fun z ↦ by
    constructor
    · intro hz
      rw [adicBaseLattice_def] at hz
      induction hz using Submodule.span_induction with
      | mem _ hu =>
        obtain ⟨y, hy, rfl⟩ := hu
        obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hy
        have hval : mulMap 𝔭 ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] algebraMap (𝓞 F) F r) =
            algebraMap F (𝔭.adicCompletion F) (algebraMap (𝓞 F) F r) := by
          change (1 : 𝔭.adicCompletion F) * _ = _
          rw [one_mul]
        rw [hval,
          HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers]
        exact (algebraMap (𝓞 F) (𝔭.adicCompletionIntegers F) r).2
      | zero =>
        rw [map_zero]
        exact zero_mem _
      | add _ _ _ _ h₁ h₂ =>
        rw [map_add]
        exact add_mem h₁ h₂
      | smul o u _ hu =>
        change mulMap 𝔭 ((o : 𝔭.adicCompletion F) • u) ∈ _
        rw [(mulMap 𝔭).map_smul, smul_eq_mul]
        exact mul_mem o.2 hu
    · intro hz
      have h1 : (1 : F) ∈ M := Submodule.mem_one.mpr ⟨1, map_one _⟩
      have heq : z = (⟨mulMap 𝔭 z, hz⟩ : 𝔭.adicCompletionIntegers F) •
          ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] (1 : F)) :=
        hmul_inj 𝔭 <| by
          change mulMap 𝔭 z = mulMap 𝔭 ((mulMap 𝔭 z) • ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] (1 : F)))
          rw [(mulMap 𝔭).map_smul, smul_eq_mul]
          change mulMap 𝔭 z = mulMap 𝔭 z * ((1 : 𝔭.adicCompletion F) *
            algebraMap F (𝔭.adicCompletion F) 1)
          rw [map_one, mul_one, mul_one]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, h1, rfl⟩)
  rw [hadic_M]
  change (1 : 𝔭.adicCompletion F) * algebraMap F (𝔭.adicCompletion F) x ∈ _ ↔ _
  rw [one_mul]

private theorem exists_nonzero_int_mul_mem_ringOfIntegers {K : Type*} [Field K] [NumberField K]
    (x : K) : ∃ d : ℤ, d ≠ 0 ∧ (d : K) * x ∈ Set.range (algebraMap (𝓞 K) K) := by
  obtain ⟨⟨y, s, d, hd, hsd⟩, hy_eq⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid (𝓞 K) ℤ⁰) x
  refine ⟨d, mem_nonZeroDivisors_iff_ne_zero.mp hd, y, ?_⟩
  have h1 : algebraMap (𝓞 K) K y = x * algebraMap (𝓞 K) K s := hy_eq.symm
  rw [h1, ← hsd, ← IsScalarTower.algebraMap_apply ℤ (𝓞 K) K, eq_intCast, mul_comm]

/-- If an `𝓞 E`-submodule `L` spans `V` over `E`, then `L` spans `V` over the subfield `F`. -/
theorem span_F_eq_top_of_span_E_eq_top {F E V : Type*} [Field F] [Field E] [NumberField E]
    [Algebra F E] [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    {L : Submodule (𝓞 E) V} (hspan_E : Submodule.span E (L : Set V) = ⊤) :
    Submodule.span F (L : Set V) = ⊤ := by
  let SF : Submodule F V := Submodule.span F (L : Set V)
  let SE : Submodule E V :=
    { carrier := SF
      zero_mem' := SF.zero_mem
      add_mem' := SF.add_mem
      smul_mem' := fun a {u} hu ↦ by
        change a • u ∈ SF
        induction hu using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨d, hd, r, hr⟩ := exists_nonzero_int_mul_mem_ringOfIntegers a
          have hrw : r • w ∈ L := L.smul_mem r hw
          have hrel : a • w = ((d : F)⁻¹ : F) • (r • w) := by
            rw [← algebraMap_smul E r w, hr, ← IsScalarTower.algebraMap_smul E ((d : F)⁻¹),
              ← mul_smul, map_inv₀, map_intCast, ← mul_assoc,
              inv_mul_cancel₀ (Int.cast_ne_zero.mpr hd), one_mul]
          rw [hrel]
          exact SF.smul_mem _ (Submodule.subset_span hrw)
        | zero =>
          rw [smul_zero]
          exact SF.zero_mem
        | add _ _ _ _ h₁ h₂ =>
          rw [smul_add]
          exact SF.add_mem h₁ h₂
        | smul c w _ hw =>
          rw [← IsScalarTower.algebraMap_smul E c w, smul_comm,
            IsScalarTower.algebraMap_smul E c]
          exact SF.smul_mem c hw }
  have hSE_top : SE = ⊤ := eq_top_iff.mpr (hspan_E ▸ Submodule.span_le.mpr Submodule.subset_span)
  rw [eq_top_iff]
  intro v _
  have hvSE : v ∈ SE := hSE_top ▸ Submodule.mem_top
  exact hvSE

private theorem adicBaseLattice_smul_mem_of_ringOfIntegers {F E V : Type*} [Field F] [NumberField F]
    [Field E] [Algebra F E] [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (𝔭 : HeightOneSpectrum (𝓞 F)) (L : Submodule (𝓞 E) V) (r : 𝓞 E)
    {z : 𝔭.adicCompletion F ⊗[F] V} (hz : z ∈ adicBaseLattice F 𝔭 L) :
    ((LinearMap.lsmul E V (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange
      (𝔭.adicCompletion F) z ∈ adicBaseLattice F 𝔭 L := by
  let φ := ((LinearMap.lsmul E V (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange
    (𝔭.adicCompletion F)
  change φ z ∈ adicBaseLattice F 𝔭 L
  rw [adicBaseLattice_def] at hz
  induction hz using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨u, huL, rfl⟩ := hu
    change φ ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] u) ∈ adicBaseLattice F 𝔭 L
    rw [LinearMap.baseChange_tmul]
    change (1 : 𝔭.adicCompletion F) ⊗ₜ[F] (algebraMap (𝓞 E) E r • u) ∈ adicBaseLattice F 𝔭 L
    rw [algebraMap_smul E r u]
    exact Submodule.subset_span ⟨r • u, L.smul_mem r huL, rfl⟩
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ =>
    rw [map_add]
    exact Submodule.add_mem _ h₁ h₂
  | smul o w _ hw =>
    change φ ((o : 𝔭.adicCompletion F) • w) ∈ adicBaseLattice F 𝔭 L
    rw [φ.map_smul]
    exact Submodule.smul_mem _ o hw

/-- **Finite-Support Dedekind Adic Lattice Modification**: given a full `𝓞 E`-lattice `L ⊆ V`, a
finite set `S` of height-one primes of `𝓞 F`, and at each `𝔭 ∈ S` an `𝓞_{F,𝔭}`-submodule
`Λ 𝔭 ⊆ F_𝔭 ⊗_F V` that is invariant under `𝓞 E` and commensurable with `adicBaseLattice F 𝔭 L`,
there exists a unique full `𝓞 E`-lattice `M ⊆ V` whose adic base-lattice equals `Λ 𝔭` for `𝔭 ∈ S`
and `adicBaseLattice F 𝔭 L` for `𝔭 ∉ S`. -/
theorem exists_fullOELattice_with_local_modifications
    {F E V : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (L : Submodule (𝓞 E) V) (hfull : IsFullOELattice (E := E) L)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (Λ : ∀ 𝔭 : HeightOneSpectrum (𝓞 F),
      Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V))
    (hOE : ∀ 𝔭 ∈ S, ∀ (r : 𝓞 E) (z : 𝔭.adicCompletion F ⊗[F] V), z ∈ Λ 𝔭 →
      ((LinearMap.lsmul E V (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange
        (𝔭.adicCompletion F) z ∈ Λ 𝔭)
    (hlow : ∀ 𝔭 ∈ S, ∃ c₁ : (𝓞 F)⁰, ∀ u ∈ L,
      (1 : 𝔭.adicCompletion F) ⊗ₜ[F] (algebraMap (𝓞 F) F c₁.1 • u) ∈ Λ 𝔭)
    (hupp : ∀ 𝔭 ∈ S, ∃ c₂ : (𝓞 F)⁰, ∀ z ∈ Λ 𝔭,
      algebraMap F (𝔭.adicCompletion F) (algebraMap (𝓞 F) F c₂.1) • z ∈ adicBaseLattice F 𝔭 L) :
    ∃! M : Submodule (𝓞 E) V, IsFullOELattice (E := E) M ∧
      (∀ 𝔭 ∈ S, adicBaseLattice F 𝔭 M = Λ 𝔭) ∧
      (∀ 𝔭 ∉ S, adicBaseLattice F 𝔭 M = adicBaseLattice F 𝔭 L) := by
  classical
  let _ : Module (𝓞 F) V := Module.compHom V (algebraMap (𝓞 F) F)
  have : IsScalarTower (𝓞 F) F V := ⟨fun r a v ↦ mul_smul (algebraMap (𝓞 F) F r) a v⟩
  have : IsScalarTower (𝓞 F) (𝓞 E) V := ⟨fun r s v ↦ by
    change (r • s) • v = algebraMap (𝓞 F) F r • (s • v)
    rw [Algebra.smul_def, ← algebraMap_smul E, map_mul, mul_smul, algebraMap_smul E s v,
      ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E, IsScalarTower.algebraMap_apply (𝓞 F) F E]
    exact algebraMap_smul E (algebraMap (𝓞 F) F r) (s • v)⟩
  let target : ∀ 𝔭 : HeightOneSpectrum (𝓞 F),
      Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V) :=
    fun 𝔭 ↦ if 𝔭 ∈ S then Λ 𝔭 else adicBaseLattice F 𝔭 L
  let Mloc : ∀ 𝔭 : HeightOneSpectrum (𝓞 F),
      Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletionIntegers F ⊗[𝓞 F] V) :=
    fun 𝔭 ↦ (target 𝔭).comap (adicTensorEquiv F V 𝔭).toLinearMap
  let MF : Submodule (𝓞 F) V := TauCeti.glueCompletions F Mloc
  have hmem_MF : ∀ v : V, v ∈ MF ↔ ∀ 𝔭 : HeightOneSpectrum (𝓞 F),
      (1 : 𝔭.adicCompletion F) ⊗ₜ[F] v ∈ target 𝔭 := fun v ↦ by
    rw [TauCeti.mem_glueCompletions]
    refine forall_congr' fun 𝔭 ↦ ?_
    change adicTensorEquiv F V 𝔭 ((1 : 𝔭.adicCompletionIntegers F) ⊗ₜ[𝓞 F] v) ∈
      target 𝔭 ↔ _
    rw [adicTensorEquiv_tmul, OneMemClass.coe_one]
  let M : Submodule (𝓞 E) V :=
    { carrier := MF
      zero_mem' := MF.zero_mem
      add_mem' := MF.add_mem
      smul_mem' := fun r {v} hv ↦ by
        have hv' : v ∈ MF := hv
        change r • v ∈ MF
        rw [hmem_MF] at hv' ⊢
        intro 𝔭
        have htmul : (1 : 𝔭.adicCompletion F) ⊗ₜ[F] (r • v) =
            ((LinearMap.lsmul E V (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange
              (𝔭.adicCompletion F) ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v) := by
          rw [LinearMap.baseChange_tmul, ← algebraMap_smul E r v]
          rfl
        rw [htmul]
        by_cases h𝔭 : 𝔭 ∈ S
        · simpa only [target, h𝔭, ↓reduceIte] using
            hOE 𝔭 h𝔭 r _ (by simpa only [target, h𝔭, ↓reduceIte] using hv' 𝔭)
        · simpa only [target, h𝔭, ↓reduceIte] using
            adicBaseLattice_smul_mem_of_ringOfIntegers 𝔭 L r
              (by simpa only [target, h𝔭, ↓reduceIte] using hv' 𝔭) }
  have hM_res : M.restrictScalars (𝓞 F) = MF := rfl
  choose c₁_fn hc₁_fn using fun p : S ↦ hlow p.1 p.2
  let C₁ : (𝓞 F)⁰ := ∏ p : S, c₁_fn p
  have hC₁_ne : algebraMap (𝓞 F) F C₁.1 ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp C₁.2)
  have hC₁_mem : ∀ u ∈ L, algebraMap (𝓞 F) F C₁.1 • u ∈ MF := fun u hu ↦ by
    rw [hmem_MF]
    intro 𝔭
    by_cases h𝔭 : 𝔭 ∈ S
    · simp only [target, h𝔭, ↓reduceIte]
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun p : S ↦ (c₁_fn p).1)
        (Finset.mem_univ (⟨𝔭, h𝔭⟩ : S))
      have hC₁_eq : C₁.1 = (c₁_fn ⟨𝔭, h𝔭⟩).1 * q := by simpa [C₁] using hq
      have hqu : algebraMap (𝓞 F) (𝓞 E) q • u ∈ L := L.smul_mem _ hu
      have hsc : algebraMap (𝓞 F) F C₁.1 • u =
          algebraMap (𝓞 F) F (c₁_fn ⟨𝔭, h𝔭⟩).1 • (algebraMap (𝓞 F) (𝓞 E) q • u) := by
        rw [hC₁_eq, map_mul, mul_smul, ← algebraMap_smul E (algebraMap (𝓞 F) (𝓞 E) q) u,
          ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E,
          IsScalarTower.algebraMap_apply (𝓞 F) F E, algebraMap_smul E]
      rw [hsc]
      exact hc₁_fn ⟨𝔭, h𝔭⟩ _ hqu
    · simp only [target, h𝔭, ↓reduceIte]
      have hcu : algebraMap (𝓞 F) (𝓞 E) C₁.1 • u ∈ L := L.smul_mem _ hu
      have hsc : algebraMap (𝓞 F) F C₁.1 • u = algebraMap (𝓞 F) (𝓞 E) C₁.1 • u := by
        rw [← algebraMap_smul E (algebraMap (𝓞 F) (𝓞 E) C₁.1) u,
          ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E,
          IsScalarTower.algebraMap_apply (𝓞 F) F E, algebraMap_smul E]
      rw [hsc]
      exact Submodule.subset_span ⟨_, hcu, rfl⟩
  have hMF_span : Submodule.span F (MF : Set V) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    have hvL : (algebraMap (𝓞 F) F C₁.1)⁻¹ • v ∈ Submodule.span F (L : Set V) :=
      span_F_eq_top_of_span_E_eq_top (F := F) hfull.1 ▸ Submodule.mem_top
    have hmul : ∀ w ∈ Submodule.span F (L : Set V),
        algebraMap (𝓞 F) F C₁.1 • w ∈ Submodule.span F (MF : Set V) := fun w hw ↦ by
      induction hw using Submodule.span_induction with
      | mem u hu => exact Submodule.subset_span (hC₁_mem u hu)
      | zero =>
        rw [smul_zero]
        exact Submodule.zero_mem _
      | add _ _ _ _ h₁ h₂ =>
        rw [smul_add]
        exact Submodule.add_mem _ h₁ h₂
      | smul a u _ hu =>
        rw [smul_comm]
        exact Submodule.smul_mem _ a hu
    simpa only [smul_inv_smul₀ hC₁_ne] using hmul _ hvL
  have hM_span_E : Submodule.span E (M : Set V) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    have hvF : v ∈ Submodule.span F (MF : Set V) := hMF_span ▸ Submodule.mem_top
    induction hvF using Submodule.span_induction with
    | mem u hu => exact Submodule.subset_span hu
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
    | smul a u _ hu =>
      rw [← algebraMap_smul E a u]
      exact Submodule.smul_mem _ _ hu
  have hadic_M : ∀ 𝔭 : HeightOneSpectrum (𝓞 F), adicBaseLattice F 𝔭 M = target 𝔭 := fun 𝔭 ↦ by
    have hbc := TauCeti.baseChange_glueCompletions (L := Mloc) hMF_span 𝔭
    have hm := map_baseChange_adicCompletionTensorEquiv_of_tower 𝔭 (M.restrictScalars (𝓞 F))
    rw [Submodule.coe_restrictScalars, hM_res, hbc] at hm
    rw [adicBaseLattice_def, ← hm]
    ext z
    simp only [Mloc, Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_coe]
    exact ⟨fun ⟨_, hw, hwz⟩ ↦ hwz ▸ hw, fun hz ↦
      ⟨(adicTensorEquiv F V 𝔭).symm z,
        by rwa [LinearEquiv.apply_symm_apply], LinearEquiv.apply_symm_apply _ z⟩⟩
  choose c₂_fn hc₂_fn using fun p : S ↦ hupp p.1 p.2
  let C₂ : (𝓞 F)⁰ := ∏ p : S, c₂_fn p
  have hC₂_ne : algebraMap (𝓞 F) F C₂.1 ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp C₂.2)
  have hC₂_le : ∀ v ∈ M, algebraMap (𝓞 F) (𝓞 E) C₂.1 • v ∈ L := fun v hv ↦ by
    rw [mem_iff_forall_one_tmul_mem_adicBaseLattice (F := F) (E := E)]
    intro 𝔭
    have hv𝔭 : (1 : 𝔭.adicCompletion F) ⊗ₜ[F] v ∈ target 𝔭 := by
      rw [← hadic_M 𝔭]
      exact Submodule.subset_span ⟨v, hv, rfl⟩
    have htmul : (1 : 𝔭.adicCompletion F) ⊗ₜ[F] (algebraMap (𝓞 F) (𝓞 E) C₂.1 • v) =
        algebraMap F (𝔭.adicCompletion F) (algebraMap (𝓞 F) F C₂.1) •
          ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v) := by
      have hv_sc : algebraMap (𝓞 F) (𝓞 E) C₂.1 • v = algebraMap (𝓞 F) F C₂.1 • v := by
        rw [← algebraMap_smul E (algebraMap (𝓞 F) (𝓞 E) C₂.1) v,
          ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E,
          IsScalarTower.algebraMap_apply (𝓞 F) F E, algebraMap_smul E]
      rw [hv_sc, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [htmul]
    by_cases h𝔭 : 𝔭 ∈ S
    · simp only [target, h𝔭, ↓reduceIte] at hv𝔭
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun p : S ↦ (c₂_fn p).1)
        (Finset.mem_univ (⟨𝔭, h𝔭⟩ : S))
      have hC₂_eq : C₂.1 = q * (c₂_fn ⟨𝔭, h𝔭⟩).1 := by simpa [C₂, mul_comm] using hq
      have hqo : algebraMap F (𝔭.adicCompletion F) (algebraMap (𝓞 F) F q) =
          ((algebraMap (𝓞 F) (𝔭.adicCompletionIntegers F) q :
            𝔭.adicCompletionIntegers F) : 𝔭.adicCompletion F) :=
        HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers
          (R := 𝓞 F) (K := F) (v := 𝔭) q
      rw [hC₂_eq, map_mul, map_mul, mul_smul, hqo]
      exact (adicBaseLattice F 𝔭 L).smul_mem
        (algebraMap (𝓞 F) (𝔭.adicCompletionIntegers F) q) (hc₂_fn ⟨𝔭, h𝔭⟩ _ hv𝔭)
    · simp only [target, h𝔭, ↓reduceIte] at hv𝔭
      have hC₂o : algebraMap F (𝔭.adicCompletion F) (algebraMap (𝓞 F) F C₂.1) =
          ((algebraMap (𝓞 F) (𝔭.adicCompletionIntegers F) C₂.1 :
            𝔭.adicCompletionIntegers F) : 𝔭.adicCompletion F) :=
        HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers
          (R := 𝓞 F) (K := F) (v := 𝔭) C₂.1
      rw [hC₂o]
      exact (adicBaseLattice F 𝔭 L).smul_mem
        (algebraMap (𝓞 F) (𝔭.adicCompletionIntegers F) C₂.1) hv𝔭
  let scaleHom : M →ₗ[𝓞 E] L :=
    { toFun := fun x ↦ ⟨algebraMap (𝓞 F) (𝓞 E) C₂.1 • x.1, hC₂_le x.1 x.2⟩
      map_add' := fun x y ↦ Subtype.ext (smul_add _ x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (smul_comm _ r x.1) }
  have hscale_inj : Function.Injective scaleHom := fun x y hxy ↦ Subtype.ext <| by
    have hval := congrArg Subtype.val hxy
    dsimp only [scaleHom, LinearMap.coe_mk, AddHom.coe_mk] at hval
    have hF : ∀ u : V, algebraMap (𝓞 F) (𝓞 E) C₂.1 • u = algebraMap (𝓞 F) F C₂.1 • u := fun u ↦ by
      rw [← algebraMap_smul E (algebraMap (𝓞 F) (𝓞 E) C₂.1) u,
        ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E,
        IsScalarTower.algebraMap_apply (𝓞 F) F E, algebraMap_smul E]
    rw [hF, hF] at hval
    exact (smul_right_inj hC₂_ne).mp hval
  have : Module.Finite (𝓞 E) L := hfull.2
  have hM_fin : Module.Finite (𝓞 E) M := Module.Finite.of_injective scaleHom hscale_inj
  refine ⟨M, ⟨⟨hM_span_E, hM_fin⟩,
    fun 𝔭 h𝔭 ↦ by simpa only [target, h𝔭, ↓reduceIte] using hadic_M 𝔭,
    fun 𝔭 h𝔭 ↦ by simpa only [target, h𝔭, ↓reduceIte] using hadic_M 𝔭⟩, ?_⟩
  rintro M' ⟨_, hS', hnotS'⟩
  rw [eq_iff_forall_adicBaseLattice_eq (F := F) (E := E)]
  intro 𝔭
  rw [hadic_M 𝔭]
  by_cases h𝔭 : 𝔭 ∈ S
  · simp only [target, h𝔭, ↓reduceIte, hS' 𝔭 h𝔭]
  · simp only [target, h𝔭, ↓reduceIte, hnotS' 𝔭 h𝔭]

private theorem exists_prime_only_generator_gluing (F : Type*) [Field F] [NumberField F]
    (𝔭 : HeightOneSpectrum (𝓞 F)) :
    ∃ π₀ : 𝓞 F, π₀ ≠ 0 ∧ π₀ ∈ 𝔭.asIdeal ∧
      ∀ w : HeightOneSpectrum (𝓞 F), w ≠ 𝔭 →
        IsUnit (algebraMap (𝓞 F) (w.adicCompletionIntegers F) π₀) := by
  let h : ℕ := NumberField.classNumber F
  have hh_pos : 0 < h := NumberField.classNumber_pos F
  let I : Ideal (𝓞 F) := 𝔭.asIdeal ^ h
  have hI_ne : I ≠ ⊥ := pow_ne_zero h 𝔭.ne_bot
  have hI_nzd : I ∈ (Ideal (𝓞 F))⁰ := mem_nonZeroDivisors_of_ne_zero hI_ne
  have hpow_one : ClassGroup.mk0 ⟨I, hI_nzd⟩ = 1 := by
    have hmk : (⟨I, hI_nzd⟩ : (Ideal (𝓞 F))⁰) =
        ⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩ ^ h := Subtype.ext rfl
    rw [hmk, map_pow]
    change _ ^ Fintype.card (ClassGroup (𝓞 F)) = 1
    exact pow_card_eq_one
  have hprinc : I.IsPrincipal := (ClassGroup.mk0_eq_one_iff hI_nzd).mp hpow_one
  obtain ⟨π₀, hπ₀_span⟩ := hprinc.principal
  have hπ₀_ne : π₀ ≠ 0 :=
    fun h0 ↦ hI_ne (by rw [hπ₀_span, Submodule.span_singleton_eq_bot.mpr h0])
  have hπ₀_mem_I : π₀ ∈ I := by
    rw [hπ₀_span]
    exact Ideal.subset_span (Set.mem_singleton π₀)
  have hπ₀_mem : π₀ ∈ 𝔭.asIdeal := Ideal.pow_le_self hh_pos.ne' hπ₀_mem_I
  refine ⟨π₀, hπ₀_ne, hπ₀_mem, fun w hw_ne ↦ ?_⟩
  rw [HeightOneSpectrum.isUnit_algebraMap_adicCompletionIntegers_iff]
  intro hw_mem
  have hle : I ≤ w.asIdeal := by
    rw [hπ₀_span, Ideal.span_singleton_le_iff_mem]
    exact hw_mem
  exact hw_ne (HeightOneSpectrum.ext (𝔭.isMaximal.eq_of_le w.isPrime.ne_top
    (w.isPrime.le_of_pow_le hle)).symm)

private theorem exists_pow_smul_mem_adicBaseLattice {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [AddCommGroup V] [Module E V]
    [Module F V] [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    {L : Submodule (𝓞 E) V} (hfull : IsFullOELattice (E := E) L)
    (𝔭 : HeightOneSpectrum (𝓞 F)) {π₀ : 𝓞 F} (hπ₀_mem : π₀ ∈ 𝔭.asIdeal)
    (w : 𝔭.adicCompletion F ⊗[F] V) :
    ∃ k : ℕ, (algebraMap F (𝔭.adicCompletion F) (algebraMap (𝓞 F) F π₀) ^ k) • w ∈
      adicBaseLattice F 𝔭 L := by
  let πF : F := algebraMap (𝓞 F) F π₀
  let πK : 𝔭.adicCompletion F := algebraMap F (𝔭.adicCompletion F) πF
  have hπK_lt : Valued.v πK < (1 : ℤᵐ⁰) := by
    have hval : Valued.v πK = 𝔭.valuation F πF := 𝔭.valuedAdicCompletion_eq_valuation' πF
    rw [hval, 𝔭.valuation_of_algebraMap]
    exact (𝔭.intValuation_lt_one_iff_mem π₀).mpr hπ₀_mem
  have hpow_smul_mem : ∀ (j : ℕ) {z : 𝔭.adicCompletion F ⊗[F] V},
      z ∈ adicBaseLattice F 𝔭 L → (πK ^ j) • z ∈ adicBaseLattice F 𝔭 L := fun j {z} hz ↦ by
    have ho : πK ^ j = ((algebraMap (𝓞 F) (𝔭.adicCompletionIntegers F) (π₀ ^ j) :
        𝔭.adicCompletionIntegers F) : 𝔭.adicCompletion F) := by
      rw [map_pow, Subring.coe_pow]
      exact congrArg (· ^ j)
        (HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers
          (R := 𝓞 F) (K := F) (v := 𝔭) π₀)
    rw [ho]
    exact Submodule.smul_mem _ (algebraMap (𝓞 F) (𝔭.adicCompletionIntegers F) (π₀ ^ j)) hz
  have hspan_F : Submodule.span F (L : Set V) = ⊤ := span_F_eq_top_of_span_E_eq_top hfull.1
  induction w using TensorProduct.inductionOn with
  | tmul s v =>
    have hv_span : v ∈ Submodule.span F (L : Set V) := hspan_F ▸ Submodule.mem_top
    have hex_v : ∃ k₁ : ℕ, (πK ^ k₁) • ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v) ∈
        adicBaseLattice F 𝔭 L := by
      induction hv_span using Submodule.span_induction with
      | mem u hu =>
        refine ⟨0, ?_⟩
        rw [pow_zero, one_smul]
        exact Submodule.subset_span ⟨u, hu, rfl⟩
      | zero =>
        refine ⟨0, ?_⟩
        rw [TensorProduct.tmul_zero, smul_zero]
        exact Submodule.zero_mem _
      | add u₁ u₂ _ _ ih₁ ih₂ =>
        obtain ⟨k₁, hk₁⟩ := ih₁
        obtain ⟨k₂, hk₂⟩ := ih₂
        refine ⟨k₁ + k₂, ?_⟩
        rw [TensorProduct.tmul_add, smul_add]
        exact add_mem (by rw [add_comm, pow_add, mul_smul]
                          exact hpow_smul_mem k₂ hk₁)
          (by rw [pow_add, mul_smul]
              exact hpow_smul_mem k₁ hk₂)
      | smul c u _ ih =>
        obtain ⟨k₁, hk₁⟩ := ih
        obtain ⟨k₂, hk₂⟩ := exists_pow_mul_mem_adicCompletionIntegers 𝔭 hπK_lt
          (algebraMap F (𝔭.adicCompletion F) c)
        refine ⟨k₁ + k₂, ?_⟩
        have hcu : (1 : 𝔭.adicCompletion F) ⊗ₜ[F] (c • u) =
            algebraMap F (𝔭.adicCompletion F) c • ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] u) := by
          rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul]
        have hcoe : (⟨_, hk₂⟩ : 𝔭.adicCompletionIntegers F) •
            ((πK ^ k₁) • ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] u)) =
            (πK ^ k₂ * algebraMap F (𝔭.adicCompletion F) c) •
              ((πK ^ k₁) • ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] u)) := rfl
        have hsc : (πK ^ (k₁ + k₂)) • ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] (c • u)) =
            (⟨_, hk₂⟩ : 𝔭.adicCompletionIntegers F) •
              ((πK ^ k₁) • ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] u)) := by
          rw [hcu, hcoe, smul_smul, smul_smul, pow_add]
          congr 1
          ring
        rw [hsc]
        exact Submodule.smul_mem _ (⟨_, hk₂⟩ : 𝔭.adicCompletionIntegers F) hk₁
    obtain ⟨k₁, hk₁⟩ := hex_v
    obtain ⟨k₂, hk₂⟩ := exists_pow_mul_mem_adicCompletionIntegers 𝔭 hπK_lt s
    refine ⟨k₁ + k₂, ?_⟩
    have hs1 : s ⊗ₜ[F] v = s • ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hcoe : (⟨_, hk₂⟩ : 𝔭.adicCompletionIntegers F) •
        ((πK ^ k₁) • ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v)) =
        (πK ^ k₂ * s) • ((πK ^ k₁) • ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v)) := rfl
    have hst : (πK ^ (k₁ + k₂)) • (s ⊗ₜ[F] v) =
        (⟨_, hk₂⟩ : 𝔭.adicCompletionIntegers F) •
          ((πK ^ k₁) • ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v)) := by
      rw [hs1, hcoe, smul_smul, smul_smul, pow_add]
      congr 1
      ring
    rw [hst]
    exact Submodule.smul_mem _ (⟨_, hk₂⟩ : 𝔭.adicCompletionIntegers F) hk₁
  | add u₁ u₂ ih₁ ih₂ =>
    obtain ⟨k₁, hk₁⟩ := ih₁
    obtain ⟨k₂, hk₂⟩ := ih₂
    refine ⟨k₁ + k₂, ?_⟩
    rw [smul_add]
    exact add_mem (by rw [add_comm, pow_add, mul_smul]
                      exact hpow_smul_mem k₂ hk₁)
      (by rw [pow_add, mul_smul]
          exact hpow_smul_mem k₁ hk₂)

/-- **Local-to-Global Genus Realization of Finite-Support Local Isometries**: given a full
`𝓞 E`-lattice `L ⊆ V`, a finite set `S` of finite places of `F`, and at each `𝔭 ∈ S` an
`F_𝔭`-linear `E`-equivariant `quadFForm`-isometry `g 𝔭`, there exists a unique full `𝓞 E`-lattice
`L' ⊆ V` in `InSameCMHermitianGenus H L L'` matching `(adicBaseLattice F 𝔭 L).map ...` on `S` and
`adicBaseLattice F 𝔭 L` outside `S`. -/
theorem exists_inSameCMHermitianGenus_with_local_isometries
    {F E V : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V]
    [Module F V] [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) (L : Submodule (𝓞 E) V) (hfull : IsFullOELattice (E := E) L)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (g : ∀ 𝔭 : HeightOneSpectrum (𝓞 F),
      (𝔭.adicCompletion F ⊗[F] V) ≃ₗ[𝔭.adicCompletion F] (𝔭.adicCompletion F ⊗[F] V))
    (hcomm : ∀ 𝔭 ∈ S, ∀ a : E,
      (g 𝔭).toLinearMap.comp
          (((LinearMap.lsmul E V a).restrictScalars F).baseChange (𝔭.adicCompletion F)) =
        (((LinearMap.lsmul E V a).restrictScalars F).baseChange (𝔭.adicCompletion F)).comp
          (g 𝔭).toLinearMap)
    (hquad : ∀ 𝔭 ∈ S, ∀ z : 𝔭.adicCompletion F ⊗[F] V,
      H.quadFForm.baseChange (𝔭.adicCompletion F) (g 𝔭 z) =
        H.quadFForm.baseChange (𝔭.adicCompletion F) z) :
    ∃! L' : Submodule (𝓞 E) V, IsFullOELattice (E := E) L' ∧ InSameCMHermitianGenus H L L' ∧
      (∀ 𝔭 ∈ S, adicBaseLattice F 𝔭 L' =
        (adicBaseLattice F 𝔭 L).map
          ((g 𝔭).toLinearMap.restrictScalars (𝔭.adicCompletionIntegers F))) ∧
      (∀ 𝔭 ∉ S, adicBaseLattice F 𝔭 L' = adicBaseLattice F 𝔭 L) := by
  let Λ : ∀ 𝔭 : HeightOneSpectrum (𝓞 F),
      Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V) :=
    fun 𝔭 ↦ (adicBaseLattice F 𝔭 L).map
      ((g 𝔭).toLinearMap.restrictScalars (𝔭.adicCompletionIntegers F))
  have : Module.Finite (𝓞 E) L := hfull.2
  have : IsScalarTower ℤ (𝓞 E) L := ⟨fun n s x ↦ by
    rw [← Int.cast_smul_eq_zsmul (𝓞 E) n s, smul_eq_mul, mul_smul,
      Int.cast_smul_eq_zsmul (𝓞 E) n (s • x)]⟩
  have : Module.Finite ℤ L := Module.Finite.trans (𝓞 E) L
  obtain ⟨m, wZ, hwZ_span⟩ := Module.Finite.exists_fin (R := ℤ) (M := L)
  have hcoe_z : ∀ (n : ℤ) (x : L), (n • x).1 = n • x.1 := fun n x ↦ AddSubgroupClass.coe_zsmul x n
  have hOE : ∀ 𝔭 ∈ S, ∀ (r : 𝓞 E) (z : 𝔭.adicCompletion F ⊗[F] V), z ∈ Λ 𝔭 →
      ((LinearMap.lsmul E V (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange
        (𝔭.adicCompletion F) z ∈ Λ 𝔭 := fun 𝔭 h𝔭 r _ hz ↦ by
    obtain ⟨y, hy, rfl⟩ := hz
    have hc := LinearMap.congr_fun (hcomm 𝔭 h𝔭 (algebraMap (𝓞 E) E r)) y
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hc
    exact ⟨_, adicBaseLattice_smul_mem_of_ringOfIntegers 𝔭 L r hy, hc⟩
  have hlow : ∀ 𝔭 ∈ S, ∃ c₁ : (𝓞 F)⁰, ∀ u ∈ L,
      (1 : 𝔭.adicCompletion F) ⊗ₜ[F] (algebraMap (𝓞 F) F c₁.1 • u) ∈ Λ 𝔭 := fun 𝔭 _ ↦ by
    obtain ⟨π₀, hπ₀_ne, hπ₀_mem, _⟩ := exists_prime_only_generator_gluing F 𝔭
    choose k_fn hk_fn using fun i : Fin m ↦
      exists_pow_smul_mem_adicBaseLattice hfull 𝔭 hπ₀_mem
        ((g 𝔭).symm ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] (wZ i).1))
    let K : ℕ := Finset.univ.sup k_fn
    refine ⟨⟨π₀ ^ K, pow_mem (mem_nonZeroDivisors_of_ne_zero hπ₀_ne) K⟩, fun u hu ↦ ?_⟩
    obtain ⟨cu, hcu⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (hwZ_span ▸ Submodule.mem_top : (⟨u, hu⟩ : L) ∈ _)
    have hu_eq : u = ∑ i ∈ cu.support, (cu i • wZ i).1 := by
      have hv := congrArg Subtype.val hcu
      rw [Finsupp.sum, Submodule.coe_sum] at hv
      exact hv.symm
    rw [hu_eq, Finset.smul_sum, TensorProduct.tmul_sum]
    refine (Λ 𝔭).sum_mem fun i _ ↦ ?_
    have hle_K : k_fn i ≤ K := Finset.le_sup (Finset.mem_univ i)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle_K
    let πK := algebraMap F (𝔭.adicCompletion F) (algebraMap (𝓞 F) F π₀)
    have hpre : (πK ^ K) • (g 𝔭).symm ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] (wZ i).1) ∈
        adicBaseLattice F 𝔭 L := by
      rw [hd, add_comm, pow_add, mul_smul]
      have ho : πK ^ d = ((algebraMap (𝓞 F) (𝔭.adicCompletionIntegers F) (π₀ ^ d) :
          𝔭.adicCompletionIntegers F) : 𝔭.adicCompletion F) := by
        rw [map_pow, Subring.coe_pow]
        exact congrArg (· ^ d)
          (HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers
            (R := 𝓞 F) (K := F) (v := 𝔭) π₀)
      rw [ho]
      exact (adicBaseLattice F 𝔭 L).smul_mem _ (hk_fn i)
    have himg : (1 : 𝔭.adicCompletion F) ⊗ₜ[F] (algebraMap (𝓞 F) F (π₀ ^ K) • (wZ i).1) ∈
        Λ 𝔭 := by
      refine ⟨_, hpre, ?_⟩
      change g 𝔭 ((πK ^ K) • (g 𝔭).symm _) = _
      rw [(g 𝔭).map_smul, (g 𝔭).apply_symm_apply, ← TensorProduct.smul_tmul,
        Algebra.smul_def, mul_one, map_pow, map_pow, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one]
    have hcz : (1 : 𝔭.adicCompletion F) ⊗ₜ[F] (algebraMap (𝓞 F) F (π₀ ^ K) • (cu i • wZ i).1) =
        cu i • ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] (algebraMap (𝓞 F) F (π₀ ^ K) • (wZ i).1)) := by
      rw [hcoe_z, smul_comm (algebraMap (𝓞 F) F (π₀ ^ K)) (cu i),
        ← TensorProduct.mk_apply, map_zsmul, TensorProduct.mk_apply]
    rw [hcz]
    exact zsmul_mem himg (cu i)
  have hupp : ∀ 𝔭 ∈ S, ∃ c₂ : (𝓞 F)⁰, ∀ z ∈ Λ 𝔭,
      algebraMap F (𝔭.adicCompletion F) (algebraMap (𝓞 F) F c₂.1) • z ∈
        adicBaseLattice F 𝔭 L := fun 𝔭 _ ↦ by
    obtain ⟨π₀, hπ₀_ne, hπ₀_mem, _⟩ := exists_prime_only_generator_gluing F 𝔭
    choose k_fn hk_fn using fun i : Fin m ↦
      exists_pow_smul_mem_adicBaseLattice hfull 𝔭 hπ₀_mem
        (g 𝔭 ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] (wZ i).1))
    let K : ℕ := Finset.univ.sup k_fn
    refine ⟨⟨π₀ ^ K, pow_mem (mem_nonZeroDivisors_of_ne_zero hπ₀_ne) K⟩, fun z hz ↦ ?_⟩
    obtain ⟨y, hy, rfl⟩ := hz
    let πK := algebraMap F (𝔭.adicCompletion F) (algebraMap (𝓞 F) F π₀)
    have hπK_pow : algebraMap F (𝔭.adicCompletion F) (algebraMap (𝓞 F) F (π₀ ^ K)) = πK ^ K := by
      rw [map_pow, map_pow]
    rw [hπK_pow]
    change (πK ^ K) • g 𝔭 y ∈ adicBaseLattice F 𝔭 L
    rw [adicBaseLattice_def] at hy
    induction hy using Submodule.span_induction with
    | mem _ hu =>
      obtain ⟨u, huL, rfl⟩ := hu
      obtain ⟨cu, hcu⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
        (hwZ_span ▸ Submodule.mem_top : (⟨u, huL⟩ : L) ∈ _)
      have hu_eq : u = ∑ i ∈ cu.support, (cu i • wZ i).1 := by
        have hv := congrArg Subtype.val hcu
        rw [Finsupp.sum, Submodule.coe_sum] at hv
        exact hv.symm
      dsimp only
      rw [hu_eq, TensorProduct.tmul_sum, map_sum, Finset.smul_sum]
      refine (adicBaseLattice F 𝔭 L).sum_mem fun i _ ↦ ?_
      have hle_K : k_fn i ≤ K := Finset.le_sup (Finset.mem_univ i)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle_K
      have hwi : (πK ^ K) • g 𝔭 ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] (wZ i).1) ∈
          adicBaseLattice F 𝔭 L := by
        rw [hd, add_comm, pow_add, mul_smul]
        have ho : πK ^ d = ((algebraMap (𝓞 F) (𝔭.adicCompletionIntegers F) (π₀ ^ d) :
            𝔭.adicCompletionIntegers F) : 𝔭.adicCompletion F) := by
          rw [map_pow, Subring.coe_pow]
          exact congrArg (· ^ d)
            (HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers
              (R := 𝓞 F) (K := F) (v := 𝔭) π₀)
        rw [ho]
        exact (adicBaseLattice F 𝔭 L).smul_mem _ (hk_fn i)
      have hcz : (πK ^ K) • g 𝔭 ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] (cu i • wZ i).1) =
          cu i • ((πK ^ K) • g 𝔭 ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] (wZ i).1)) := by
        rw [hcoe_z, ← TensorProduct.mk_apply, map_zsmul, TensorProduct.mk_apply, map_zsmul,
          smul_comm]
      rw [hcz]
      exact zsmul_mem hwi (cu i)
    | zero =>
      rw [map_zero, smul_zero]
      exact Submodule.zero_mem _
    | add _ _ _ _ h₁ h₂ =>
      rw [map_add, smul_add]
      exact Submodule.add_mem _ h₁ h₂
    | smul o y₀ _ hy₀ =>
      change (πK ^ K) • g 𝔭 ((o : 𝔭.adicCompletion F) • y₀) ∈ _
      rw [(g 𝔭).map_smul, smul_comm]
      exact (adicBaseLattice F 𝔭 L).smul_mem o hy₀
  obtain ⟨L', ⟨hfull', hS', hnotS'⟩, huniq⟩ :=
    exists_fullOELattice_with_local_modifications L hfull S Λ hOE hlow hupp
  have hgen' : InSameCMHermitianGenus H L L' := fun 𝔭 ↦ by
    by_cases h𝔭 : 𝔭 ∈ S
    · refine ⟨g 𝔭, hcomm 𝔭 h𝔭, hquad 𝔭 h𝔭, fun z ↦ ?_⟩
      rw [hS' 𝔭 h𝔭]
      exact ⟨fun hz ↦ by
        obtain ⟨y, hy, heq⟩ := hz
        rwa [(g 𝔭).injective heq] at hy, fun hz ↦ ⟨z, hz, rfl⟩⟩
    · refine ⟨LinearEquiv.refl _ _, fun _ ↦ rfl, fun _ ↦ rfl, fun z ↦ ?_⟩
      rw [hnotS' 𝔭 h𝔭]
      exact Iff.rfl
  refine ⟨L', ⟨hfull', hgen', hS', hnotS'⟩, fun L'' ⟨hfull'', _, hS'', hnotS''⟩ ↦
    huniq L'' ⟨hfull'', hS'', hnotS''⟩⟩

end AdicGluing

end PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.AdicLatticeGluing
