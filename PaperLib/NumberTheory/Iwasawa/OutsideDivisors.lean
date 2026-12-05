module

public import PaperLib.NumberTheory.Iwasawa.UnramifiedUnits
public import TauCeti.Data.DFinsupp.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.Basic

import Mathlib.RingTheory.Ideal.GoingUp
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.Tower

/-!
# Outside-S Decomposition Stabilizers and Divisor Coinduction

Building on $S$-unit closures and Kummer exact sequences, this module constructs the closed
decomposition stabilizers $D_v \le G_{F, S}$ of chosen primes of the integral closure
$\mathcal{O}_{F_S}$ above primes $v$ of $\mathcal{O}_F$, defines the coinduced outside-$S$ divisor
module $D_{\notin S}(F_S) = \bigoplus_{v \notin S} \mathrm{Coind}_{D_v}^{G_{F, S}}(\mathbb{Z})$,
and proves that normalized unramified valuations outside $S$ descend to an injective
$G_{F, S}$-equivariant homomorphism
$Q_S(F) = F_S^\times / U_S(F_S) \hookrightarrow D_{\notin S}(F_S)$.

## Main declarations

* `Iwasawa.outsideDecompSubgroup`, `Iwasawa.isClosed_outsideDecompSubgroup`: closed decomposition
  stabilizer $D_v \le G_{F, S}$ at a prime $v$ of $\mathcal{O}_F$.
* `Iwasawa.TrivialInt`: discrete trivial integral module $\mathbb{Z}$ for an arbitrary group.
* `Iwasawa.outsideDivisorModule`: the coinduced outside-$S$ divisor module $D_{\notin S}(F_S)$.
* `Iwasawa.sClosureToDivisorHom`, `Iwasawa.sClosureToDivisorHom_injective`: injective
  $G_{F, S}$-equivariant embedding $Q_S(F) \hookrightarrow D_{\notin S}(F_S)$.

-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField TauCeti
  TauCeti.ContCohomology
open scoped NumberField Pointwise Topology nonZeroDivisors

namespace PaperLib.NumberTheory.Iwasawa

universe u

private theorem ker_algebraMap_ringOfIntegers_le {F : Type u} [Field F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (P : Ideal (𝓞 F)) :
    RingHom.ker (algebraMap (𝓞 F) (𝓞 (↥(unramifiedOutsideMaximalField F S)))) ≤ P := by
  intro r hr
  have h0 : r = 0 := by
    have hval : algebraMap F (↥(unramifiedOutsideMaximalField F S)) (algebraMap (𝓞 F) F r) = 0 := by
      have h1 := congrArg (algebraMap (𝓞 (↥(unramifiedOutsideMaximalField F S)))
          (↥(unramifiedOutsideMaximalField F S))) hr
      rw [map_zero,
        ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 (↥(unramifiedOutsideMaximalField F S)))
            (↥(unramifiedOutsideMaximalField F S)),
        IsScalarTower.algebraMap_apply (𝓞 F) F (↥(unramifiedOutsideMaximalField F S))] at h1
      exact h1
    exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)).mp
      ((map_eq_zero_iff _ (algebraMap F ↥(unramifiedOutsideMaximalField F S)).injective).mp hval)
  rw [h0]
  exact P.zero_mem

/-- Chosen prime ideal $\tilde{\mathfrak{p}}_v$ of $\mathcal{O}_{F_S}$ lying over $v$. -/
@[expose]
def chosenPrimeOver (F : Type u) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (v : HeightOneSpectrum (𝓞 F)) :
    Ideal (𝓞 (↥(unramifiedOutsideMaximalField F S))) :=
  Classical.choose <|
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain v.asIdeal
      (by exact ker_algebraMap_ringOfIntegers_le v.asIdeal)

theorem chosenPrimeOver_isPrime (F : Type u) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (v : HeightOneSpectrum (𝓞 F)) :
    (chosenPrimeOver F S v).IsPrime :=
  (Classical.choose_spec <|
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain v.asIdeal
      (by exact ker_algebraMap_ringOfIntegers_le (F := F) (S := S) v.asIdeal)).1

theorem chosenPrimeOver_under (F : Type u) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (v : HeightOneSpectrum (𝓞 F)) :
    (chosenPrimeOver F S v).under (𝓞 F) = v.asIdeal :=
  (Classical.choose_spec <|
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain v.asIdeal
      (by exact ker_algebraMap_ringOfIntegers_le (F := F) (S := S) v.asIdeal)).2

scoped instance instIsPrimeChosenPrimeOver (F : Type u) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (v : HeightOneSpectrum (𝓞 F)) :
    (chosenPrimeOver F S v).IsPrime :=
  chosenPrimeOver_isPrime F S v

scoped instance instLiesOverChosenPrimeOver (F : Type u) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (v : HeightOneSpectrum (𝓞 F)) :
    (chosenPrimeOver F S v).LiesOver v.asIdeal :=
  ⟨(chosenPrimeOver_under F S v).symm⟩

/-- Closed decomposition stabilizer $D_v \le G_{F, S}$ of $\tilde{\mathfrak{p}}_v$. -/
@[expose]
def outsideDecompSubgroup (F : Type u) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (v : HeightOneSpectrum (𝓞 F)) :
    Subgroup (unramifiedOutsideGaloisGroup F S) :=
  MulAction.stabilizer (unramifiedOutsideGaloisGroup F S) (chosenPrimeOver F S v)

/-- Membership characterization for `outsideDecompSubgroup`. -/
@[scoped simp]
theorem mem_outsideDecompSubgroup_iff (F : Type u) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (v : HeightOneSpectrum (𝓞 F))
    (g : unramifiedOutsideGaloisGroup F S) :
    g ∈ outsideDecompSubgroup F S v ↔ g • chosenPrimeOver F S v = chosenPrimeOver F S v :=
  Iff.rfl

/-- `outsideDecompSubgroup F S v` is closed in the Krull topology of $G_{F, S}$. -/
theorem isClosed_outsideDecompSubgroup (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (v : HeightOneSpectrum (𝓞 F)) :
    IsClosed (outsideDecompSubgroup F S v : Set (unramifiedOutsideGaloisGroup F S)) := by
  let htopO : TopologicalSpace (𝓞 (↥(unramifiedOutsideMaximalField F S))) := ⊥
  have hdiscO : DiscreteTopology (𝓞 (↥(unramifiedOutsideMaximalField F S))) := ⟨rfl⟩
  have hcontO : ContinuousSMul (unramifiedOutsideGaloisGroup F S) (𝓞
      (↥(unramifiedOutsideMaximalField F S))) :=
    continuousSMul_iff_stabilizer_isOpen.mpr fun z ↦ by
      have hz : IsIntegral F (z : ↥(unramifiedOutsideMaximalField F S)) :=
        Algebra.IsIntegral.isIntegral (R := F) (z : ↥(unramifiedOutsideMaximalField F S))
      convert hz.isLocallyConstant_apply.isOpen_fiber (z :
          ↥(unramifiedOutsideMaximalField F S)) using 1
      ext g
      simp [MulAction.mem_stabilizer_iff, RingOfIntegers.ext_iff]
  let P := chosenPrimeOver F S v
  have hPmax : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P v.asIdeal
  have heq : (outsideDecompSubgroup F S v : Set (unramifiedOutsideGaloisGroup F S)) =
      ⋂ z ∈ P, (fun g : unramifiedOutsideGaloisGroup F S ↦ g⁻¹ • z) ⁻¹' (P : Set _) := by
    ext g
    simp only [SetLike.mem_coe, outsideDecompSubgroup, MulAction.mem_stabilizer_iff,
      Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro hg z hz
      rw [← Ideal.mem_pointwise_smul_iff_inv_smul_mem, hg]
      exact hz
    · intro hle
      have hsub : P ≤ g • P := fun z hz ↦
        Ideal.mem_pointwise_smul_iff_inv_smul_mem.mpr (hle z hz)
      have hp_smul : (g • P).IsPrime := (inferInstance : P.IsPrime).smul g
      exact (hPmax.eq_of_le (Ideal.IsPrime.ne_top hp_smul) hsub).symm
  rw [heq]
  exact isClosed_biInter fun z _ ↦
    (isClosed_discrete (P : Set (𝓞 (↥(unramifiedOutsideMaximalField F S))))).preimage
      (continuous_inv.smul continuous_const)

/-- Canonical ring embedding $\mathcal{O}_M \to \mathcal{O}_{F_S}$ for $M \subseteq F_S$. -/
@[expose]
def intRingHomOfSubfield {F : Type u} [Field F]
    {S : Set (HeightOneSpectrum (𝓞 F))}
    {M : IntermediateField F (AlgebraicClosure F)}
    (hM_le : M ≤ unramifiedOutsideMaximalField F S) :
    𝓞 M →+* 𝓞 (↥(unramifiedOutsideMaximalField F S)) where
  toFun y :=
    ⟨(⟨((y : M) : AlgebraicClosure F), hM_le (y : M).2⟩ : ↥(unramifiedOutsideMaximalField F S)),
      y.2.map (IntermediateField.inclusion hM_le).toRingHom.toIntAlgHom⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Contraction of $\tilde{\mathfrak{p}}_v$ to $\mathcal{O}_M$ for $M \subseteq F_S$. -/
@[expose]
def contractedPlace {F : Type u} [Field F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (v : HeightOneSpectrum (𝓞 F))
    {M : IntermediateField F (AlgebraicClosure F)}
    (hM_le : M ≤ unramifiedOutsideMaximalField F S) :
    HeightOneSpectrum (𝓞 M) := by
  let Q : Ideal (𝓞 M) := Ideal.comap (intRingHomOfSubfield hM_le) (chosenPrimeOver F S v)
  have hQp : Q.IsPrime := Ideal.comap_isPrime _ _
  have hQ_under : Q.under (𝓞 F) = v.asIdeal := by
    have hcomp : (intRingHomOfSubfield hM_le).comp (algebraMap (𝓞 F) (𝓞 M)) =
        algebraMap (𝓞 F) (𝓞 (↥(unramifiedOutsideMaximalField F S))) := by
      ext r
      change ((algebraMap (𝓞 F) (𝓞 M) r : M) : AlgebraicClosure F) =
        (((algebraMap (𝓞 F) (𝓞 (↥(unramifiedOutsideMaximalField F S))) r :
            𝓞 (↥(unramifiedOutsideMaximalField F S))) :
          ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F)
      rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap,
        ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 M) M,
        ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 (↥(unramifiedOutsideMaximalField F S)))
            (↥(unramifiedOutsideMaximalField F S)),
        IsScalarTower.algebraMap_apply (𝓞 F) F M,
        IsScalarTower.algebraMap_apply (𝓞 F) F (↥(unramifiedOutsideMaximalField F S))]
      rfl
    change Ideal.comap (algebraMap (𝓞 F) (𝓞 M))
      (Ideal.comap (intRingHomOfSubfield hM_le) (chosenPrimeOver F S v)) = v.asIdeal
    rw [Ideal.comap_comap, hcomp]
    exact chosenPrimeOver_under F S v
  have hQ_ne : Q ≠ ⊥ := fun hbot ↦ v.ne_bot (by
    rw [← hQ_under, Ideal.under_def, hbot]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 M)))
  exact ⟨Q, hQp, hQ_ne⟩

theorem contractedPlace_under {F : Type u} [Field F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (v : HeightOneSpectrum (𝓞 F))
    {M : IntermediateField F (AlgebraicClosure F)}
    (hM_le : M ≤ unramifiedOutsideMaximalField F S) :
    (contractedPlace v hM_le).under (𝓞 F) = v := by
  apply HeightOneSpectrum.ext
  have hcomp : (intRingHomOfSubfield hM_le).comp (algebraMap (𝓞 F) (𝓞 M)) =
      algebraMap (𝓞 F) (𝓞 (↥(unramifiedOutsideMaximalField F S))) := by
    ext r
    change ((algebraMap (𝓞 F) (𝓞 M) r : M) : AlgebraicClosure F) =
      (((algebraMap (𝓞 F) (𝓞 (↥(unramifiedOutsideMaximalField F S))) r :
          𝓞 (↥(unramifiedOutsideMaximalField F S))) :
        ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F)
    rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap,
      ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 M) M,
      ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 (↥(unramifiedOutsideMaximalField F S)))
          (↥(unramifiedOutsideMaximalField F S)),
      IsScalarTower.algebraMap_apply (𝓞 F) F M,
      IsScalarTower.algebraMap_apply (𝓞 F) F (↥(unramifiedOutsideMaximalField F S))]
    rfl
  change Ideal.comap (algebraMap (𝓞 F) (𝓞 M))
    (Ideal.comap (intRingHomOfSubfield hM_le) (chosenPrimeOver F S v)) = v.asIdeal
  rw [Ideal.comap_comap, hcomp]
  exact chosenPrimeOver_under F S v

theorem contractedPlace_smul_asIdeal {F : Type u} [Field F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (v : HeightOneSpectrum (𝓞 F))
    {M : IntermediateField F (AlgebraicClosure F)} [IsGalois F M]
    (hM_le : M ≤ unramifiedOutsideMaximalField F S)
    (g : unramifiedOutsideGaloisGroup F S) :
    ((AlgEquiv.restrictNormalHom M
      (galAut (Classical.choose (surjective_unramifiedOutsideMk F S g))))⁻¹ •
        (contractedPlace v hM_le).asIdeal) =
      Ideal.comap (intRingHomOfSubfield hM_le) (g⁻¹ • chosenPrimeOver F S v) := by
  set σ := Classical.choose (surjective_unramifiedOutsideMk F S g)
  have hσ : unramifiedOutsideMk F S σ = g :=
    Classical.choose_spec (surjective_unramifiedOutsideMk F S g)
  let gM : M ≃ₐ[F] M := AlgEquiv.restrictNormalHom M (galAut σ)
  ext y
  rw [Ideal.mem_inv_pointwise_smul_iff, Ideal.mem_comap, Ideal.mem_inv_pointwise_smul_iff]
  have hcomm : intRingHomOfSubfield hM_le (gM • y) = g • intRingHomOfSubfield hM_le y := by
    apply RingOfIntegers.ext
    apply Subtype.ext
    have h1 : (((gM • y : 𝓞 M) : M) : AlgebraicClosure F) =
        (galAut σ) ((y : M) : AlgebraicClosure F) :=
      (galAut σ).restrictNormal_commutes M (y : M)
    have h2 : ((((g • intRingHomOfSubfield hM_le y : 𝓞 (↥(unramifiedOutsideMaximalField F S))) :
        ↥(unramifiedOutsideMaximalField F S))) : AlgebraicClosure F) =
        (galAut σ) ((y : M) : AlgebraicClosure F) := by
      change ((g (⟨((y : M) : AlgebraicClosure F), hM_le (y : M).2⟩ :
          ↥(unramifiedOutsideMaximalField F S))) :
        AlgebraicClosure F) = _
      rw [← hσ, unramifiedOutsideMk_apply]
      exact (galAut σ).restrictNormal_commutes (unramifiedOutsideMaximalField F S) _
    exact h1.trans h2.symm
  change intRingHomOfSubfield hM_le (gM • y) ∈ chosenPrimeOver F S v ↔ _
  rw [hcomm]

/-- Normalized unramified valuation along $\tilde{\mathfrak{p}}_v$ at a prime $v \notin S$. -/
@[expose]
def outsideOrdAt {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (v : HeightOneSpectrum (𝓞 F)) (_hv : v ∉ S)
    (u : (↥(unramifiedOutsideMaximalField F S))ˣ) : ℤ := by
  let hex := exists_galois_unramifiedOutside_pair u.1.2 (unramifiedOutsideMaximalField F S).one_mem
  let M := Classical.choose hex
  have hspec := Classical.choose_spec hex
  have h_inst1 : FiniteDimensional F M := hspec.1.1
  have h_inst2 : NumberField M := NumberField.of_module_finite F M
  have hM_le : M ≤ unramifiedOutsideMaximalField F S := by
    rw [unramifiedOutsideMaximalField_def]
    exact le_sSup hspec.1
  have hu_ne : (⟨(u.1 : AlgebraicClosure F), hspec.2.1⟩ : M) ≠ 0 := fun h0 ↦
    u.ne_zero (Subtype.ext (congrArg (Subtype.val : M → AlgebraicClosure F) h0))
  let uM : Mˣ := Units.mk0 ⟨(u.1 : AlgebraicClosure F), hspec.2.1⟩ hu_ne
  exact -Multiplicative.toAdd ((contractedPlace v hM_le).valuationOfNeZero uM)

/-- `outsideOrdAt` agrees with the normalized valuation on *any* finite Galois subextension
$M / F$ inside $F_S$ containing $u$. -/
theorem outsideOrdAt_eq_of_mem {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ S)
    {M : IntermediateField F (AlgebraicClosure F)} [FiniteDimensional F M] [IsGalois F M]
    [NumberField M]
    (hurM : ∀ v' : HeightOneSpectrum (𝓞 F), v' ∉ S → Algebra.IsUnramifiedIn (𝓞 M) v'.asIdeal)
    (hM_le : M ≤ unramifiedOutsideMaximalField F S)
    (uM : Mˣ) (u : (↥(unramifiedOutsideMaximalField F S))ˣ)
    (hu : ((uM : M) : AlgebraicClosure F) = ((u : ↥(unramifiedOutsideMaximalField F S)) :
        AlgebraicClosure F)) :
    outsideOrdAt v hv u =
      -Multiplicative.toAdd ((contractedPlace v hM_le).valuationOfNeZero uM) := by
  have hstep : ∀ (M₁ M₂ : IntermediateField F (AlgebraicClosure F))
      [FiniteDimensional F M₁] [IsGalois F M₁] [NumberField M₁]
      [FiniteDimensional F M₂] [IsGalois F M₂] [NumberField M₂]
      (_ : ∀ v' ∉ S, Algebra.IsUnramifiedIn (𝓞 M₁) v'.asIdeal)
      (_ : ∀ v' ∉ S, Algebra.IsUnramifiedIn (𝓞 M₂) v'.asIdeal)
      (h₁ : M₁ ≤ unramifiedOutsideMaximalField F S)
      (h₂ : M₂ ≤ unramifiedOutsideMaximalField F S)
      (hle : M₁ ≤ M₂) (x₁ : M₁ˣ) (x₂ : M₂ˣ)
      (_ : ((x₁ : M₁) : AlgebraicClosure F) = ((x₂ : M₂) : AlgebraicClosure F)),
      (contractedPlace v h₁).valuationOfNeZero x₁ =
        (contractedPlace v h₂).valuationOfNeZero x₂ := by
    intro M₁ M₂ _ _ _ _ _ _ hur₁ hur₂ h₁ h₂ hle x₁ x₂ hx
    let inc : M₁ →ₐ[F] M₂ := IntermediateField.inclusion hle
    let mapInt : 𝓞 M₁ →+* 𝓞 M₂ :=
      { toFun := fun r ↦ ⟨inc r.1, r.2.map inc.toRingHom.toIntAlgHom⟩
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    let x_inst3 : Algebra M₁ M₂ := inc.toRingHom.toAlgebra
    let x_inst4 : Algebra (𝓞 M₁) (𝓞 M₂) := mapInt.toAlgebra
    let x_inst5 : Algebra (𝓞 M₁) M₂ := (inc.toRingHom.comp (algebraMap (𝓞 M₁) M₁)).toAlgebra
    have h_inst6 : IsScalarTower F M₁ M₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have h_inst7 : IsScalarTower (𝓞 F) (𝓞 M₁) (𝓞 M₂) :=
      IsScalarTower.of_algebraMap_eq fun r ↦ RingOfIntegers.ext (by
        change inc (algebraMap (𝓞 F) M₁ r) = algebraMap (𝓞 F) M₂ r
        rw [IsScalarTower.algebraMap_apply (𝓞 F) F M₁, inc.commutes]
        rfl)
    have h_inst8 : IsScalarTower (𝓞 M₁) M₁ M₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have h_inst9 : IsScalarTower (𝓞 M₁) (𝓞 M₂) M₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have h_inst10 : Module.IsTorsionFree (𝓞 M₁) (𝓞 M₂) :=
      Module.isTorsionFree_iff_algebraMap_injective.mpr fun a b hab ↦
        RingOfIntegers.ext (inc.injective (congrArg (algebraMap (𝓞 M₂) M₂) hab))
    let w₁ := contractedPlace v h₁
    let w₂ := contractedPlace v h₂
    have h_inst11 : w₂.asIdeal.LiesOver w₁.asIdeal := ⟨by
      ext y
      change intRingHomOfSubfield h₁ y ∈ chosenPrimeOver F S v ↔
        intRingHomOfSubfield h₂ (mapInt y) ∈ chosenPrimeOver F S v
      rfl⟩
    have h_inst12 : Algebra.IsUnramifiedAt (𝓞 F) w₁.asIdeal :=
      hur₁ v hv w₁.asIdeal w₁.isPrime ⟨(congrArg HeightOneSpectrum.asIdeal
        (contractedPlace_under v h₁)).symm⟩
    have h_inst13 : Algebra.IsUnramifiedAt (𝓞 F) w₂.asIdeal :=
      hur₂ v hv w₂.asIdeal w₂.isPrime ⟨(congrArg HeightOneSpectrum.asIdeal
        (contractedPlace_under v h₂)).symm⟩
    have he1 : w₁.asIdeal.ramificationIdx (𝓞 F) = 1 := Ideal.ramificationIdx_eq_one w₁.asIdeal _
    have he2 : w₂.asIdeal.ramificationIdx (𝓞 F) = 1 := Ideal.ramificationIdx_eq_one w₂.asIdeal _
    have he_rel : w₂.asIdeal.ramificationIdx (𝓞 M₁) = 1 :=
      (TauCeti.RamificationInertia.ramificationIdx_eq_one_iff_ramificationIdx_eq
        (R := 𝓞 F) w₁.asIdeal w₂.asIdeal).mpr (he2.trans he1.symm)
    have hval := valuation_liesOver M₂ w₁ w₂ (x₁ : M₁)
    rw [he_rel, pow_one] at hval
    have hx₂_eq : algebraMap M₁ M₂ (x₁ : M₁) = (x₂ : M₂) := Subtype.ext hx
    rw [hx₂_eq] at hval
    exact WithZero.coe_injective
      ((w₁.valuationOfNeZero_eq x₁).trans (hval.trans (w₂.valuationOfNeZero_eq x₂).symm))
  let hex := exists_galois_unramifiedOutside_pair u.1.2 (unramifiedOutsideMaximalField F S).one_mem
  let M₀ := Classical.choose hex
  have hspec := Classical.choose_spec hex
  have h_inst14 : FiniteDimensional F M₀ := hspec.1.1
  have h_inst15 : IsGalois F M₀ := hspec.1.2.1
  have h_inst16 : NumberField M₀ := NumberField.of_module_finite F M₀
  have hM₀_le : M₀ ≤ unramifiedOutsideMaximalField F S := by
    rw [unramifiedOutsideMaximalField_def]
    exact le_sSup hspec.1
  let u₀ : M₀ˣ := Units.mk0 ⟨(u.1 : AlgebraicClosure F), hspec.2.1⟩
    (fun h0 ↦ u.ne_zero (Subtype.ext (congrArg (Subtype.val : M₀ → AlgebraicClosure F) h0)))
  let M₃ : IntermediateField F (AlgebraicClosure F) := M₀ ⊔ M
  have h_inst17 : NumberField M₃ := NumberField.of_module_finite F M₃
  have hur₃ : ∀ v' : HeightOneSpectrum (𝓞 F), v' ∉ S →
      Algebra.IsUnramifiedIn (𝓞 M₃) v'.asIdeal :=
    fun v' hv' ↦ isUnramifiedIn_sup_of_subfields M₀ M (hspec.1.2.2 v' hv') (hurM v' hv')
  have hM₃_le : M₃ ≤ unramifiedOutsideMaximalField F S := sup_le hM₀_le hM_le
  let u₃ : M₃ˣ := Units.map (IntermediateField.inclusion (le_sup_left : M₀ ≤ M₃)).toMonoidHom u₀
  have eq₁ := hstep M₀ M₃ hspec.1.2.2 hur₃ hM₀_le hM₃_le le_sup_left u₀ u₃ rfl
  have eq₂ := hstep M M₃ hurM hur₃ hM_le hM₃_le le_sup_right uM u₃ hu
  change -Multiplicative.toAdd ((contractedPlace v hM₀_le).valuationOfNeZero u₀) = _
  rw [eq₁, eq₂]

private theorem exists_finite_galois_layer_le {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} {x y : AlgebraicClosure F}
    (hx : x ∈ unramifiedOutsideMaximalField F S)
    (hy : y ∈ unramifiedOutsideMaximalField F S) :
    ∃ (M : IntermediateField F (AlgebraicClosure F)) (_ : FiniteDimensional F M)
      (_ : IsGalois F M) (_ : NumberField M),
      (∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 M) v.asIdeal) ∧
      M ≤ unramifiedOutsideMaximalField F S ∧ x ∈ M ∧ y ∈ M := by
  obtain ⟨M, ⟨hfinM, hgalM, hurM⟩, hm₁, hm₂⟩ := exists_galois_unramifiedOutside_pair hx hy
  have h_inst18 : FiniteDimensional F M := hfinM
  have hle : M ≤ unramifiedOutsideMaximalField F S := by
    rw [unramifiedOutsideMaximalField_def]
    exact le_sSup ⟨hfinM, hgalM, hurM⟩
  exact ⟨M, hfinM, hgalM, NumberField.of_module_finite F M, hurM, hle, hm₁, hm₂⟩

theorem outsideOrdAt_mul {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ S)
    (u₁ u₂ : (↥(unramifiedOutsideMaximalField F S))ˣ) :
    outsideOrdAt v hv (u₁ * u₂) = outsideOrdAt v hv u₁ + outsideOrdAt v hv u₂ := by
  obtain ⟨M, _, _, _, hurM, hM_le, hm₁, hm₂⟩ :=
    exists_finite_galois_layer_le u₁.1.2 u₂.1.2
  let x₁ : Mˣ := Units.mk0 ⟨(u₁.1 : AlgebraicClosure F), hm₁⟩
    (fun h0 ↦ u₁.ne_zero (Subtype.ext (congrArg (Subtype.val : M → AlgebraicClosure F) h0)))
  let x₂ : Mˣ := Units.mk0 ⟨(u₂.1 : AlgebraicClosure F), hm₂⟩
    (fun h0 ↦ u₂.ne_zero (Subtype.ext (congrArg (Subtype.val : M → AlgebraicClosure F) h0)))
  rw [outsideOrdAt_eq_of_mem v hv hurM hM_le x₁ u₁ rfl,
    outsideOrdAt_eq_of_mem v hv hurM hM_le x₂ u₂ rfl,
    outsideOrdAt_eq_of_mem v hv hurM hM_le (x₁ * x₂) (u₁ * u₂) rfl,
    map_mul, toAdd_mul, neg_add]

theorem outsideOrdAt_decomp_smul {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ S)
    (δ : outsideDecompSubgroup F S v) (u : (↥(unramifiedOutsideMaximalField F S))ˣ) :
    outsideOrdAt v hv ((δ : unramifiedOutsideGaloisGroup F S) • u) = outsideOrdAt v hv u := by
  obtain ⟨M, _, _, _, hurM, hM_le, hm, -⟩ :=
    exists_finite_galois_layer_le u.1.2 (unramifiedOutsideMaximalField F S).one_mem
  let x : Mˣ := Units.mk0 ⟨(u.1 : AlgebraicClosure F), hm⟩
    (fun h0 ↦ u.ne_zero (Subtype.ext (congrArg (Subtype.val : M → AlgebraicClosure F) h0)))
  set σ := Classical.choose (surjective_unramifiedOutsideMk F S δ.1)
  have hσ : unramifiedOutsideMk F S σ = δ.1 :=
    Classical.choose_spec (surjective_unramifiedOutsideMk F S δ.1)
  let δM : M ≃ₐ[F] M := AlgEquiv.restrictNormalHom M (galAut σ)
  have hx_smul : (((δM • x : Mˣ) : M) : AlgebraicClosure F) =
      (((δ.1 • u : (↥(unramifiedOutsideMaximalField F S))ˣ) :
          ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F) := by
    have h1 : (((δM • x : Mˣ) : M) : AlgebraicClosure F) =
        (galAut σ) ((x : M) : AlgebraicClosure F) :=
      (galAut σ).restrictNormal_commutes M (x : M)
    have h2 : (((δ.1 • u : (↥(unramifiedOutsideMaximalField F S))ˣ) :
        ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F) =
        (galAut σ) ((u : ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F) := by
      rw [← hσ, unramifiedOutsideMk_apply]
      exact (galAut σ).restrictNormal_commutes (unramifiedOutsideMaximalField F S) _
    exact h1.trans h2.symm
  rw [outsideOrdAt_eq_of_mem v hv hurM hM_le (δM • x) (δ.1 • u) hx_smul,
    outsideOrdAt_eq_of_mem v hv hurM hM_le x u rfl]
  have hcom : δM⁻¹ • (contractedPlace v hM_le).asIdeal =
      (contractedPlace v hM_le).asIdeal := by
    refine (contractedPlace_smul_asIdeal v hM_le δ.1).trans ?_
    rw [(outsideDecompSubgroup F S v).inv_mem δ.2]
    rfl
  have hstab : (contractedPlace v hM_le).asIdeal =
      δM • (contractedPlace v hM_le).asIdeal := by
    calc (contractedPlace v hM_le).asIdeal
        = δM • (δM⁻¹ • (contractedPlace v hM_le).asIdeal) := (smul_inv_smul _ _).symm
      _ = δM • (contractedPlace v hM_le).asIdeal := by rw [hcom]
  have hval : (contractedPlace v hM_le).valuationOfNeZero (δM • x) =
      (contractedPlace v hM_le).valuationOfNeZero x := by
    apply WithZero.coe_injective
    rw [valuationOfNeZero_eq, valuationOfNeZero_eq]
    exact valuation_apply_eq_of_asIdeal_eq_smul δM hstab (x : M)
  rw [hval]

/-- Discrete trivial integral module $\mathbb{Z}$ for an arbitrary group $G$. -/
@[scoped ext]
structure TrivialInt (G : Type*) : Type where
  /-- Underlying integer value. -/
  val : ℤ

namespace TrivialInt

section Carrier

variable {G : Type*}

/-- Additive commutative group structure on `TrivialInt G`. -/
scoped instance instAddCommGroup : AddCommGroup (TrivialInt G) :=
  Equiv.addCommGroup ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[scoped simp] theorem val_zero : (0 : TrivialInt G).val = 0 := rfl

@[scoped simp] theorem val_add (x y : TrivialInt G) : (x + y).val = x.val + y.val := rfl

@[scoped simp] theorem val_neg (x : TrivialInt G) : (-x).val = -x.val := rfl

@[scoped simp] theorem val_sub (x y : TrivialInt G) : (x - y).val = x.val - y.val := rfl

@[scoped simp]
theorem val_nsmul (k : ℕ) (x : TrivialInt G) : (k • x).val = k • x.val :=
  map_nsmul (⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩ : TrivialInt G →+ ℤ) k x

scoped instance instIsAddTorsionFree : IsAddTorsionFree (TrivialInt G) where
  eq_of_nsmul_eq_nsmul_of_addCommute _ hn _ _ _ h := TrivialInt.ext <| by
    have hv := congrArg val h
    rw [val_nsmul, val_nsmul, nsmul_eq_mul, nsmul_eq_mul] at hv
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn) hv

/-- Discrete topology on `TrivialInt G`. -/
scoped instance instTopologicalSpace : TopologicalSpace (TrivialInt G) := ⊥

scoped instance instDiscreteTopology : DiscreteTopology (TrivialInt G) := ⟨rfl⟩

scoped instance instIsTopologicalAddGroup : IsTopologicalAddGroup (TrivialInt G) := ⟨⟩

end Carrier

section Action

variable {G : Type*} [Monoid G]

/-- Trivial distributive multiplicative action of `G` on `TrivialInt G`. -/
scoped instance instDistribMulAction : DistribMulAction G (TrivialInt G) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

@[scoped simp] theorem smul_eq_self (g : G) (x : TrivialInt G) : g • x = x := rfl

scoped instance instContinuousSMul [TopologicalSpace G] : ContinuousSMul G (TrivialInt G) :=
  ⟨continuous_snd⟩

end Action

end TrivialInt

attribute [scoped instance] TrivialInt.instAddCommGroup TrivialInt.instIsAddTorsionFree
  TrivialInt.instTopologicalSpace TrivialInt.instDiscreteTopology
  TrivialInt.instIsTopologicalAddGroup TrivialInt.instDistribMulAction
  TrivialInt.instContinuousSMul
attribute [scoped simp] TrivialInt.val_zero TrivialInt.val_add TrivialInt.val_neg
  TrivialInt.val_sub TrivialInt.val_nsmul TrivialInt.smul_eq_self

/-- The outside-$S$ divisor module
$D_{\notin S}(F_S) := \bigoplus_{v \notin S} \mathrm{Coind}_{D_v}^{G_{F, S}}(\mathbb{Z})$ carrying
the discrete topology and coordinatewise right-translation $G_{F, S}$-action. -/
@[scoped ext]
structure outsideDivisorModule (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : Type u where
  /-- Underlying finitely supported family of coinduced functions. -/
  toDFinsupp :
    Π₀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
      DiscreteCoind (unramifiedOutsideGaloisGroup F S) (outsideDecompSubgroup F S v.1)
        (TrivialInt (outsideDecompSubgroup F S v.1))

namespace outsideDivisorModule

variable {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}

/-- Direct-sum additive commutative group structure on `outsideDivisorModule F S`. -/
scoped instance instAddCommGroup : AddCommGroup (outsideDivisorModule F S) :=
  Equiv.addCommGroup ⟨toDFinsupp, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[scoped simp] theorem toDFinsupp_zero : (0 : outsideDivisorModule F S).toDFinsupp = 0 := rfl

@[scoped simp]
theorem toDFinsupp_add (x y : outsideDivisorModule F S) :
    (x + y).toDFinsupp = x.toDFinsupp + y.toDFinsupp := rfl

@[scoped simp]
theorem toDFinsupp_sub (x y : outsideDivisorModule F S) :
    (x - y).toDFinsupp = x.toDFinsupp - y.toDFinsupp := rfl

@[scoped simp]
theorem toDFinsupp_nsmul (k : ℕ) (x : outsideDivisorModule F S) :
    (k • x).toDFinsupp = k • x.toDFinsupp :=
  map_nsmul (⟨⟨toDFinsupp, rfl⟩, fun _ _ ↦ rfl⟩ : outsideDivisorModule F S →+ _) k x

/-- Discrete topology on `outsideDivisorModule F S`. -/
scoped instance instTopologicalSpace : TopologicalSpace (outsideDivisorModule F S) := ⊥

scoped instance instDiscreteTopology : DiscreteTopology (outsideDivisorModule F S) := ⟨rfl⟩

scoped instance instIsTopologicalAddGroup : IsTopologicalAddGroup (outsideDivisorModule F S) := ⟨⟩

/-- Coordinatewise right-translation action of $G_{F, S}$ on `outsideDivisorModule F S`. -/
scoped instance instDistribMulAction :
    DistribMulAction (unramifiedOutsideGaloisGroup F S) (outsideDivisorModule F S) where
  smul g d := ⟨g • d.toDFinsupp⟩
  one_smul d := outsideDivisorModule.ext (one_smul _ d.toDFinsupp)
  mul_smul g h d := outsideDivisorModule.ext (mul_smul g h d.toDFinsupp)
  smul_zero g := outsideDivisorModule.ext (smul_zero g)
  smul_add g x y := outsideDivisorModule.ext (smul_add g x.toDFinsupp y.toDFinsupp)

@[scoped simp]
theorem toDFinsupp_smul_apply (g : unramifiedOutsideGaloisGroup F S)
    (d : outsideDivisorModule F S) (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}) :
    (g • d).toDFinsupp v = g • (d.toDFinsupp v) := rfl

scoped instance instContinuousSMul :
    ContinuousSMul (unramifiedOutsideGaloisGroup F S) (outsideDivisorModule F S) :=
  continuousSMul_iff_stabilizer_isOpen.mpr fun d ↦ by
    classical
    let G := unramifiedOutsideGaloisGroup F S
    have heq : (MulAction.stabilizer G d : Set G) =
        ⋂ v ∈ (d.toDFinsupp.support : Set {v : HeightOneSpectrum (𝓞 F) // v ∉ S}),
          (MulAction.stabilizer G (d.toDFinsupp v) : Set G) := by
      ext g
      simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Set.mem_iInter,
        DFinsupp.mem_support_iff]
      constructor
      · intro hg v _
        exact congrArg (fun x : outsideDivisorModule F S ↦ x.toDFinsupp v) hg
      · intro hg
        ext1
        refine DFinsupp.ext fun v ↦ ?_
        by_cases hv : d.toDFinsupp v = 0
        · change g • d.toDFinsupp v = d.toDFinsupp v
          rw [hv, smul_zero]
        · exact hg v hv
    rw [heq]
    exact d.toDFinsupp.support.finite_toSet.isOpen_biInter fun v _ ↦
      stabilizer_isOpen G (d.toDFinsupp v)

end outsideDivisorModule

attribute [scoped instance] outsideDivisorModule.instAddCommGroup
  outsideDivisorModule.instTopologicalSpace outsideDivisorModule.instDiscreteTopology
  outsideDivisorModule.instIsTopologicalAddGroup outsideDivisorModule.instDistribMulAction
  outsideDivisorModule.instContinuousSMul
attribute [scoped simp] outsideDivisorModule.toDFinsupp_zero
  outsideDivisorModule.toDFinsupp_add outsideDivisorModule.toDFinsupp_sub
  outsideDivisorModule.toDFinsupp_nsmul outsideDivisorModule.toDFinsupp_smul_apply

/-- Finiteness of `{w : HeightOneSpectrum (𝓞 M) | w.valuation M x ≠ 1}` for any unit
$x \in M^\times$. -/
private theorem finite_valuation_ne_one {M : Type u} [Field M] [NumberField M] (x : Mˣ) :
    {w : HeightOneSpectrum (𝓞 M) | w.valuation M (x : M) ≠ 1}.Finite := by
  obtain ⟨a, b, hb_mem, hx_eq⟩ := IsFractionRing.div_surjective (A := 𝓞 M) (x : M)
  have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb_mem
  have ha_ne : a ≠ 0 := fun ha0 ↦ x.ne_zero (by rw [← hx_eq, ha0, map_zero, zero_div])
  have hfin_a : {w : HeightOneSpectrum (𝓞 M) | w.asIdeal ∣ Ideal.span {a}}.Finite :=
    Ideal.finite_factors (Ideal.span_singleton_eq_bot.not.mpr ha_ne)
  have hfin_b : {w : HeightOneSpectrum (𝓞 M) | w.asIdeal ∣ Ideal.span {b}}.Finite :=
    Ideal.finite_factors (Ideal.span_singleton_eq_bot.not.mpr hb_ne)
  refine (hfin_a.union hfin_b).subset fun w hw ↦ ?_
  by_contra hnot
  rcases not_or.mp hnot with ⟨hna, hnb⟩
  have hna' : a ∉ w.asIdeal := fun hm ↦
    hna (Ideal.dvd_span_singleton.mpr hm)
  have hnb' : b ∉ w.asIdeal := fun hm ↦
    hnb (Ideal.dvd_span_singleton.mpr hm)
  have hva : w.valuation M (algebraMap (𝓞 M) M a) = 1 :=
    (w.valuation_eq_one_iff_notMem (K := M)).mpr hna'
  have hvb : w.valuation M (algebraMap (𝓞 M) M b) = 1 :=
    (w.valuation_eq_one_iff_notMem (K := M)).mpr hnb'
  exact hw (by rw [← hx_eq, map_div₀, hva, hvb, div_one])

/-- Coinduced valuation coordinate of a unit $u \in F_S^\times$ at $v \notin S$. -/
@[expose]
def unitToCoindAt {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S})
    (u : SClosureFieldUnitsAdd F S) :
    DiscreteCoind (unramifiedOutsideGaloisGroup F S) (outsideDecompSubgroup F S v.1)
      (TrivialInt (outsideDecompSubgroup F S v.1)) :=
  DiscreteCoind.mk _ _ _ (fun g ↦ ⟨outsideOrdAt v.1 v.2 ((g • u).toMul)⟩)
    ((IsLocallyConstant.iff_continuous _).mpr <|
      (continuous_of_discreteTopology
        (f := fun x : SClosureFieldUnitsAdd F S ↦
          (⟨outsideOrdAt v.1 v.2 x.toMul⟩ : TrivialInt _))).comp
        (continuous_id.smul continuous_const))
    (fun δ g ↦ TrivialInt.ext <| by
      change outsideOrdAt v.1 v.2 (((δ.1 * g) • u).toMul) =
        outsideOrdAt v.1 v.2 ((g • u).toMul)
      rw [SClosureFieldUnitsAdd.toMul_smul, SClosureFieldUnitsAdd.toMul_smul, mul_smul,
        outsideOrdAt_decomp_smul])

theorem hasFiniteSupport_unitToCoindAt {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (u : SClosureFieldUnitsAdd F S) :
    {v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} | unitToCoindAt v u ≠ 0}.Finite := by
  obtain ⟨M, _, _, _, hurM, hM_le, hm, -⟩ :=
    exists_finite_galois_layer_le u.toMul.1.2 (unramifiedOutsideMaximalField F S).one_mem
  let x : Mˣ := Units.mk0 ⟨(u.toMul.1 : AlgebraicClosure F), hm⟩
    (fun h0 ↦ u.toMul.ne_zero (Subtype.ext (congrArg (Subtype.val : M → AlgebraicClosure F) h0)))
  let badF : Set (HeightOneSpectrum (𝓞 F)) :=
    (HeightOneSpectrum.under (𝓞 F)) ''
      {w : HeightOneSpectrum (𝓞 M) | w.valuation M (x : M) ≠ 1}
  have hbadF : badF.Finite := (finite_valuation_ne_one x).image _
  refine (hbadF.preimage Subtype.val_injective.injOn).subset fun v hv ↦ ?_
  by_contra hnot
  apply hv
  refine DiscreteCoind.ext fun g ↦ TrivialInt.ext ?_
  simp only [unitToCoindAt, DiscreteCoind.mk_apply, DiscreteCoind.coe_zero, Pi.zero_apply,
    TrivialInt.val_zero]
  set σ := Classical.choose (surjective_unramifiedOutsideMk F S g)
  have hσ : unramifiedOutsideMk F S σ = g :=
    Classical.choose_spec (surjective_unramifiedOutsideMk F S g)
  let gM : M ≃ₐ[F] M := AlgEquiv.restrictNormalHom M (galAut σ)
  have hx_smul : (((gM • x : Mˣ) : M) : AlgebraicClosure F) =
      (((g • u.toMul : (↥(unramifiedOutsideMaximalField F S))ˣ) :
          ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F) := by
    have h1 : (((gM • x : Mˣ) : M) : AlgebraicClosure F) =
        (galAut σ) ((x : M) : AlgebraicClosure F) :=
      (galAut σ).restrictNormal_commutes M (x : M)
    have h2 : (((g • u.toMul : (↥(unramifiedOutsideMaximalField F S))ˣ) :
        ↥(unramifiedOutsideMaximalField F S)) :
        AlgebraicClosure F) = (galAut σ) ((u.toMul : ↥(unramifiedOutsideMaximalField F S)) : _) :=
            by
      rw [← hσ, unramifiedOutsideMk_apply]
      exact (galAut σ).restrictNormal_commutes (unramifiedOutsideMaximalField F S) _
    exact h1.trans h2.symm
  rw [SClosureFieldUnitsAdd.toMul_smul,
    outsideOrdAt_eq_of_mem v.1 v.2 hurM hM_le (gM • x) (g • u.toMul) hx_smul]
  let w₀ := contractedPlace v.1 hM_le
  have hw₀_lies : w₀.asIdeal.LiesOver v.1.asIdeal :=
    ⟨(congrArg HeightOneSpectrum.asIdeal (contractedPlace_under v.1 hM_le)).symm⟩
  have h_inst19 : w₀.asIdeal.LiesOver v.1.asIdeal := hw₀_lies
  have hwp : (gM⁻¹ • w₀.asIdeal).IsPrime := w₀.isPrime.smul gM⁻¹
  have hwl : (gM⁻¹ • w₀.asIdeal).LiesOver v.1.asIdeal := hw₀_lies.smul gM⁻¹
  let w' : HeightOneSpectrum (𝓞 M) :=
    ⟨gM⁻¹ • w₀.asIdeal, hwp, fun hbot ↦ v.1.ne_bot (by
      rw [hwl.over, Ideal.under_def, hbot]
      exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 M)))⟩
  have hw'_under : w'.under (𝓞 F) = v.1 := HeightOneSpectrum.ext hwl.over.symm
  have hw'_val : w'.valuation M (x : M) = 1 := by
    by_contra hne
    exact hnot ⟨w', hne, hw'_under⟩
  have hsmul_val : w₀.valuation M ((gM • x : Mˣ) : M) = 1 :=
    (valuation_apply_eq_of_asIdeal_eq_smul (w := w') (w' := w₀) gM
      (smul_inv_smul gM w₀.asIdeal).symm (x : M)).trans hw'_val
  rw [(w₀.valuationOfNeZero_eq_one_iff (gM • x)).mpr hsmul_val, toAdd_one, neg_zero]

/-- Outside-$S$ divisor homomorphism on $F_S^\times$ prior to quotienting by $U_S(F_S)$. -/
@[expose]
def sClosureUnitsToDivisorRaw (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    SClosureFieldUnitsAdd F S →+[unramifiedOutsideGaloisGroup F S] outsideDivisorModule F S where
  toFun u :=
    ⟨DFinsupp.ofSupportFinite (fun v ↦ unitToCoindAt v u) (hasFiniteSupport_unitToCoindAt u)⟩
  map_zero' := by
    ext1
    refine DFinsupp.ext fun v ↦ DiscreteCoind.ext fun g ↦ TrivialInt.ext ?_
    simp only [outsideDivisorModule.toDFinsupp_zero, DFinsupp.ofSupportFinite_apply,
      DFinsupp.zero_apply, DiscreteCoind.coe_zero, Pi.zero_apply, unitToCoindAt,
      DiscreteCoind.mk_apply, TrivialInt.val_zero, smul_zero, SClosureFieldUnitsAdd.toMul_zero]
    obtain ⟨M, ⟨hfinM, hgalM, hurM⟩, -, -⟩ :=
      exists_galois_unramifiedOutside_pair
        (unramifiedOutsideMaximalField F S).one_mem
        (unramifiedOutsideMaximalField F S).one_mem
    have h_inst20 : FiniteDimensional F M := hfinM
    have h_inst21 : IsGalois F M := hgalM
    have h_inst22 : NumberField M := NumberField.of_module_finite F M
    have hM_le : M ≤ unramifiedOutsideMaximalField F S := by
      rw [unramifiedOutsideMaximalField_def]
      exact le_sSup ⟨hfinM, hgalM, hurM⟩
    rw [outsideOrdAt_eq_of_mem v.1 v.2 hurM hM_le 1 1 rfl, map_one, toAdd_one, neg_zero]
  map_add' u₁ u₂ := by
    ext1
    refine DFinsupp.ext fun v ↦ DiscreteCoind.ext fun g ↦ TrivialInt.ext ?_
    simp only [outsideDivisorModule.toDFinsupp_add, DFinsupp.ofSupportFinite_apply,
      DFinsupp.add_apply, DiscreteCoind.coe_add, Pi.add_apply, unitToCoindAt,
      DiscreteCoind.mk_apply, TrivialInt.val_add, smul_add, SClosureFieldUnitsAdd.toMul_add]
    exact outsideOrdAt_mul v.1 v.2 ((g • u₁).toMul) ((g • u₂).toMul)
  map_smul' h u := by
    ext1
    refine DFinsupp.ext fun v ↦ DiscreteCoind.ext fun g ↦ TrivialInt.ext ?_
    simp only [outsideDivisorModule.toDFinsupp_smul_apply, DFinsupp.ofSupportFinite_apply,
      DiscreteCoind.coe_smul, unitToCoindAt, DiscreteCoind.mk_apply, mul_smul]
    rfl

@[scoped simp]
theorem sClosureUnitsToDivisorRaw_apply {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (u : SClosureFieldUnitsAdd F S)
    (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}) (g : unramifiedOutsideGaloisGroup F S) :
    (((sClosureUnitsToDivisorRaw F S u).toDFinsupp v) g).val =
      outsideOrdAt v.1 v.2 ((g • u).toMul) := by
  change (((DFinsupp.ofSupportFinite (fun v' ↦ unitToCoindAt v' u)
    (hasFiniteSupport_unitToCoindAt u)) v) g).val = _
  rw [DFinsupp.ofSupportFinite_apply]
  rfl

theorem ker_sClosureUnitsToDivisorRaw (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (u : SClosureFieldUnitsAdd F S) :
    sClosureUnitsToDivisorRaw F S u = 0 ↔ u.toMul ∈ sClosureUnits F S := by
  obtain ⟨M, _, _, _, hurM, hM_le, hm, -⟩ :=
    exists_finite_galois_layer_le u.toMul.1.2 (unramifiedOutsideMaximalField F S).one_mem
  let jM : M →ₐ[F] ↥(unramifiedOutsideMaximalField F S) := IntermediateField.inclusion hM_le
  let x : Mˣ := Units.mk0 ⟨(u.toMul.1 : AlgebraicClosure F), hm⟩
    (fun h0 ↦ u.toMul.ne_zero (Subtype.ext (congrArg (Subtype.val : M → AlgebraicClosure F) h0)))
  have hmap_x : Units.map jM.toMonoidHom x = u.toMul := Units.ext (Subtype.ext rfl)
  have hiff_mem : u.toMul ∈ sClosureUnits F S ↔
      ∀ w : HeightOneSpectrum (𝓞 M), w.under (𝓞 F) ∉ S → w.valuation M (x : M) = 1 := by
    rw [← hmap_x]
    exact mem_sClosureUnits_iff_valuation_eq_one jM x
  rw [hiff_mem]
  constructor
  · intro h0 w hw
    let v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} := ⟨w.under (𝓞 F), hw⟩
    let w₀ := contractedPlace v.1 hM_le
    have h_inst23 : w.asIdeal.LiesOver v.1.asIdeal := ⟨rfl⟩
    have h_inst24 : w₀.asIdeal.LiesOver v.1.asIdeal :=
      ⟨(congrArg HeightOneSpectrum.asIdeal (contractedPlace_under v.1 hM_le)).symm⟩
    obtain ⟨γ, hγ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.1.asIdeal w.asIdeal w₀.asIdeal
      (M ≃ₐ[F] M)
    obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F) γ
    let g : unramifiedOutsideGaloisGroup F S :=
      AlgEquiv.restrictNormalHom (unramifiedOutsideMaximalField F S) σ
    have hval0 : outsideOrdAt v.1 v.2 ((g • u).toMul) = 0 := by
      have h := congrArg (fun d : outsideDivisorModule F S ↦ (d.toDFinsupp v g).val) h0
      rwa [sClosureUnitsToDivisorRaw_apply, outsideDivisorModule.toDFinsupp_zero,
        DFinsupp.zero_apply, DiscreteCoind.coe_zero, Pi.zero_apply, TrivialInt.val_zero] at h
    have hx_smul : (((γ • x : Mˣ) : M) : AlgebraicClosure F) =
        (((g • u.toMul : (↥(unramifiedOutsideMaximalField F S))ˣ) :
            ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F) := by
      have h1 : (((γ • x : Mˣ) : M) : AlgebraicClosure F) =
          σ ((x : M) : AlgebraicClosure F) := by
        rw [← hσ]
        exact σ.restrictNormal_commutes M (x : M)
      have h2 : (((g • u.toMul : (↥(unramifiedOutsideMaximalField F S))ˣ) :
          ↥(unramifiedOutsideMaximalField F S)) :
          AlgebraicClosure F) = σ ((u.toMul : ↥(unramifiedOutsideMaximalField F S)) : _) :=
        σ.restrictNormal_commutes (unramifiedOutsideMaximalField F S) _
      exact h1.trans h2.symm
    rw [SClosureFieldUnitsAdd.toMul_smul,
      outsideOrdAt_eq_of_mem v.1 v.2 hurM hM_le (γ • x) (g • u.toMul) hx_smul,
      neg_eq_zero, toAdd_eq_zero, w₀.valuationOfNeZero_eq_one_iff] at hval0
    exact (valuation_apply_eq_of_asIdeal_eq_smul (w := w) (w' := w₀) γ hγ.symm (x : M)).symm.trans
      hval0
  · intro hw_all
    ext1
    refine DFinsupp.ext fun v ↦ DiscreteCoind.ext fun g ↦ TrivialInt.ext ?_
    simp only [sClosureUnitsToDivisorRaw_apply, outsideDivisorModule.toDFinsupp_zero,
      DFinsupp.zero_apply, DiscreteCoind.coe_zero, Pi.zero_apply, TrivialInt.val_zero]
    set σ := Classical.choose (surjective_unramifiedOutsideMk F S g)
    have hσ : unramifiedOutsideMk F S σ = g :=
      Classical.choose_spec (surjective_unramifiedOutsideMk F S g)
    let gM : M ≃ₐ[F] M := AlgEquiv.restrictNormalHom M (galAut σ)
    have hx_smul : (((gM • x : Mˣ) : M) : AlgebraicClosure F) =
        (((g • u.toMul : (↥(unramifiedOutsideMaximalField F S))ˣ) :
            ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F) := by
      have h1 : (((gM • x : Mˣ) : M) : AlgebraicClosure F) =
          (galAut σ) ((x : M) : AlgebraicClosure F) :=
        (galAut σ).restrictNormal_commutes M (x : M)
      have h2 : (((g • u.toMul : (↥(unramifiedOutsideMaximalField F S))ˣ) :
          ↥(unramifiedOutsideMaximalField F S)) :
          AlgebraicClosure F) = (galAut σ) ((u.toMul : ↥(unramifiedOutsideMaximalField F S)) : _) :=
              by
        rw [← hσ, unramifiedOutsideMk_apply]
        exact (galAut σ).restrictNormal_commutes (unramifiedOutsideMaximalField F S) _
      exact h1.trans h2.symm
    rw [SClosureFieldUnitsAdd.toMul_smul,
      outsideOrdAt_eq_of_mem v.1 v.2 hurM hM_le (gM • x) (g • u.toMul) hx_smul]
    let w₀ := contractedPlace v.1 hM_le
    have hw₀_lies : w₀.asIdeal.LiesOver v.1.asIdeal :=
      ⟨(congrArg HeightOneSpectrum.asIdeal (contractedPlace_under v.1 hM_le)).symm⟩
    have h_inst25 : w₀.asIdeal.LiesOver v.1.asIdeal := hw₀_lies
    have hwp : (gM⁻¹ • w₀.asIdeal).IsPrime := w₀.isPrime.smul gM⁻¹
    have hwl : (gM⁻¹ • w₀.asIdeal).LiesOver v.1.asIdeal := hw₀_lies.smul gM⁻¹
    let w' : HeightOneSpectrum (𝓞 M) :=
      ⟨gM⁻¹ • w₀.asIdeal, hwp, fun hbot ↦ v.1.ne_bot (by
        rw [hwl.over, Ideal.under_def, hbot]
        exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 M)))⟩
    have hw'_under : w'.under (𝓞 F) = v.1 := HeightOneSpectrum.ext hwl.over.symm
    have hsmul_val : w₀.valuation M ((gM • x : Mˣ) : M) = 1 :=
      (valuation_apply_eq_of_asIdeal_eq_smul (w := w') (w' := w₀) gM
        (smul_inv_smul gM w₀.asIdeal).symm (x : M)).trans (hw_all w' (hw'_under ▸ v.2))
    rw [(w₀.valuationOfNeZero_eq_one_iff (gM • x)).mpr hsmul_val, toAdd_one, neg_zero]

/-- Equivariant injective outside-$S$ divisor embedding
$Q_S(F) \hookrightarrow D_{\notin S}(F_S)$. -/
@[expose]
def sClosureToDivisorHom (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    sClosureQuotient F S →+[unramifiedOutsideGaloisGroup F S] outsideDivisorModule F S where
  toFun q :=
    Quotient.liftOn' q.toQuot (fun u ↦ sClosureUnitsToDivisorRaw F S ⟨u⟩) fun u₁ u₂ hrel ↦ by
      have hmem : u₁⁻¹ * u₂ ∈ sClosureUnits F S := QuotientGroup.leftRel_apply.mp hrel
      have hdiff : (⟨u₂⟩ : SClosureFieldUnitsAdd F S) - ⟨u₁⟩ = ⟨u₁⁻¹ * u₂⟩ :=
        SClosureFieldUnitsAdd.ext (by rw [SClosureFieldUnitsAdd.toMul_sub, div_eq_inv_mul])
      have hker : sClosureUnitsToDivisorRaw F S (⟨u₂⟩ - ⟨u₁⟩) = 0 := by
        rw [hdiff]
        exact (ker_sClosureUnitsToDivisorRaw F S ⟨u₁⁻¹ * u₂⟩).mpr hmem
      rw [map_sub, sub_eq_zero] at hker
      exact hker.symm
  map_zero' := (sClosureUnitsToDivisorRaw F S).map_zero
  map_add' q₁ q₂ := by
    obtain ⟨u₁, hu₁⟩ := QuotientGroup.mk_surjective q₁.toQuot
    obtain ⟨u₂, hu₂⟩ := QuotientGroup.mk_surjective q₂.toQuot
    have h₁ : q₁ = ⟨QuotientGroup.mk u₁⟩ := sClosureQuotient.ext hu₁.symm
    have h₂ : q₂ = ⟨QuotientGroup.mk u₂⟩ := sClosureQuotient.ext hu₂.symm
    rw [h₁, h₂]
    exact (sClosureUnitsToDivisorRaw F S).map_add ⟨u₁⟩ ⟨u₂⟩
  map_smul' g q := by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective q.toQuot
    have hq : q = ⟨QuotientGroup.mk u⟩ := sClosureQuotient.ext hu.symm
    have hgq : g • q = ⟨QuotientGroup.mk (g • u)⟩ := by
      rw [hq]
      exact sClosureQuotient.ext (sClosureQuotient.toQuot_smul_mk g u)
    rw [hgq, hq]
    exact (sClosureUnitsToDivisorRaw F S).map_smul g ⟨u⟩

@[scoped simp]
theorem sClosureToDivisorHom_mk {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (u : (↥(unramifiedOutsideMaximalField F S))ˣ) :
    sClosureToDivisorHom F S ⟨QuotientGroup.mk u⟩ = sClosureUnitsToDivisorRaw F S ⟨u⟩ := rfl

/-- `sClosureToDivisorHom F S` is injective. -/
theorem sClosureToDivisorHom_injective (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    Function.Injective (sClosureToDivisorHom F S) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective q.toQuot
  have hmk : q = ⟨QuotientGroup.mk u⟩ := sClosureQuotient.ext hu.symm
  rw [hmk, sClosureToDivisorHom_mk] at hq
  rw [hmk]
  ext1
  exact (QuotientGroup.eq_one_iff u).mpr ((ker_sClosureUnitsToDivisorRaw F S ⟨u⟩).mp hq)

end PaperLib.NumberTheory.Iwasawa
