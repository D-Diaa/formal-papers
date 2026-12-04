module
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.Defs
public import PaperLib.NumberTheory.ModularForms.SymmetricPower
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.Module.FiniteDimension
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.AdicCyclotomicParity
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ChebotarevFrobeniusRigidity
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.PadicSixExponentials
import PaperLib.NumberTheory.GaloisRepresentation.UnramifiedFrobenius
import PaperLib.NumberTheory.ModularSymbols.RankinEdgeNonvanishing.CuspAbscissaBridge
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.KroneckerWeber
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification
import TauCeti.NumberTheory.LSeries.DirichletEulerLog
import TauCeti.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.Padics.ExpLog
import TauCeti.NumberTheory.Padics.PadicIntegers
/-! # Ribet's Rankin–Selberg Non-Abelian Splitting Obstruction for Cuspidal Newforms
Proves Ribet's non-splitting theorem (`not_exists_continuous_characters_matching_newform`) for
`f : HeckeRing.GL2.Newform N (k : ℤ)` (`k ≥ 2`). -/
public section
open Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField TauCeti
open PaperLib.GaloisRepresentation.ModularNewform
open scoped AdicCompletionExtension ComplexConjugate IntermediateField
open scoped ModularForm NNReal NumberField Real Topology UpperHalfPlane
namespace PaperLib.GaloisRepresentation.ModularNewform.RibetNonSplitting
/-- Embeds any finite `ModuleTopology` extension `L` of `𝔭.adicCompletion K` continuously into a
finite-dimensional intermediate field `F : IntermediateField ℚ_[residuePrime 𝔭] (PadicAlgCl _)`. -/
theorem exists_padicAlgCl_intermediateField_equiv {K : Type*} [Field K] [NumberField K] (𝔭 :
    HeightOneSpectrum (𝓞 K)) (L : Type*) [Field L] [Algebra (𝔭.adicCompletion K) L]
    [FiniteDimensional (𝔭.adicCompletion K) L] [TopologicalSpace L] [IsModuleTopology
    (𝔭.adicCompletion K) L] :
    let _ : Fact (residuePrime 𝔭).Prime := instFactPrimeResiduePrime 𝔭
    ∃ (F : IntermediateField ℚ_[residuePrime 𝔭] (PadicAlgCl (residuePrime 𝔭))) (_ :
      FiniteDimensional ℚ_[residuePrime 𝔭] F) (eL : L ≃+* F), Continuous eL ∧ ∀ q : ℚ_[residuePrime
      𝔭], eL (algebraMap (𝔭.adicCompletion K) L (padicToAdicCompletion 𝔭 q)) = algebraMap
      ℚ_[residuePrime 𝔭] F q := by
  set p : ℕ := residuePrime 𝔭
  let _ : Fact p.Prime := instFactPrimeResiduePrime 𝔭
  let K_𝔭 := 𝔭.adicCompletion K
  let _ : Algebra ℚ_[p] K_𝔭 := (padicToAdicCompletion 𝔭).toAlgebra
  let _ : ContinuousSMul ℚ_[p] K_𝔭 := ⟨Continuous.congr (((continuous_padicToAdicCompletion 𝔭).comp
    continuous_fst).mul continuous_snd) fun p_1 ↦ (Algebra.smul_def p_1.1 p_1.2).symm⟩
  have _ : IsScalarTower ℚ ℚ_[p] K_𝔭 := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun _ ↦ by
    simp)
  have _ : FiniteDimensional ℚ_[p] K_𝔭 := by
    let b := Module.finBasis ℚ K
    let S : Submodule ℚ_[p] K_𝔭 := Submodule.span ℚ_[p] (Set.range fun i ↦ algebraMap K K_𝔭 (b i))
    have _ : FiniteDimensional ℚ_[p] S := Module.Finite.span_of_finite ℚ_[p] (Set.finite_range _)
    have hrange_sub : Set.range (algebraMap K K_𝔭) ⊆ (S : Set K_𝔭) := by
      rintro _ ⟨x, rfl⟩
      rw [← b.sum_repr x, map_sum]
      refine S.sum_mem fun i _ ↦ ?_
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply ℚ K K_𝔭,
        IsScalarTower.algebraMap_apply ℚ ℚ_[p] K_𝔭, ← Algebra.smul_def]
      exact S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    exact Module.Finite.equiv (LinearEquiv.ofTop S (top_unique fun y _ ↦
      (Submodule.isClosed_of_finiteDimensional S).closure_subset_iff.mpr hrange_sub
      (𝔭.denseRange_algebraMap K y)))
  let _ : Algebra ℚ_[p] L := ((algebraMap K_𝔭 L).comp (padicToAdicCompletion 𝔭)).toAlgebra
  have _ : IsScalarTower ℚ_[p] K_𝔭 L := IsScalarTower.of_algebraMap_eq' rfl
  have _ : FiniteDimensional ℚ_[p] L := Module.Finite.trans K_𝔭 L
  have _ : Algebra.IsAlgebraic ℚ_[p] L := Algebra.IsAlgebraic.of_finite ℚ_[p] L
  let ιL : L →ₐ[ℚ_[p]] PadicAlgCl p := IsAlgClosed.lift
  let F : IntermediateField ℚ_[p] (PadicAlgCl p) := ιL.fieldRange
  let eL_alg : L ≃ₐ[ℚ_[p]] F := AlgEquiv.ofInjectiveField ιL
  have _ : IsModuleTopology ℚ_[p] K_𝔭 := isModuleTopologyOfFiniteDimensional
  let φK : K_𝔭 →ₗ[ℚ_[p]] F :=
    { toFun := eL_alg.toRingHom.comp (algebraMap K_𝔭 L)
      map_add' := fun x y ↦ map_add _ x y
      map_smul' := fun c x ↦ by
        change eL_alg (algebraMap K_𝔭 L (algebraMap ℚ_[p] K_𝔭 c * x)) = c • eL_alg (algebraMap K_𝔭 L
          x)
        rw [map_mul, ← IsScalarTower.algebraMap_apply ℚ_[p] K_𝔭 L, ← Algebra.smul_def,
          map_smul eL_alg c (algebraMap K_𝔭 L x)] }
  have _ : ContinuousSMul ℚ_[p] F :=
    ⟨Continuous.congr (((AddMonoidHomClass.continuous_of_bound (algebraMap ℚ_[p] F) 1 fun q ↦ by
      rw [one_mul]
      exact (PadicAlgCl.norm_extends p q).le).comp continuous_fst).mul continuous_snd)
      fun p_1 ↦ (Algebra.smul_def p_1.1 p_1.2).symm⟩
  exact ⟨F, LinearMap.finiteDimensional_range ιL.toLinearMap, eL_alg.toRingEquiv,
    IsModuleTopology.continuous_of_ringHom eL_alg.toRingHom
    (IsModuleTopology.continuous_of_linearMap φK), fun q ↦ eL_alg.commutes q⟩
private noncomputable def modCycloHom (n : ℕ) [NeZero n] : Gal(AlgebraicClosure ℚ/ℚ) →* (ZMod n)ˣ :=
    (modularCyclotomicCharacter (AlgebraicClosure ℚ) (HasEnoughRootsOfUnity.natCard_rootsOfUnity
    (AlgebraicClosure ℚ) n)).comp (MulSemiringAction.toRingAut Gal(AlgebraicClosure ℚ/ℚ)
    (AlgebraicClosure ℚ))
private theorem primRoot_apply_modCycloHom {n : ℕ} [NeZero n] {ζ : AlgebraicClosure ℚ} (hζ :
    IsPrimitiveRoot ζ n) (σ : Gal(AlgebraicClosure ℚ/ℚ)) : σ ζ = ζ ^ (modCycloHom n σ : ZMod n).val
    := by
  let ζu : (AlgebraicClosure ℚ)ˣ := (hζ.isUnit (NeZero.ne n)).unit
  have hmem : ζu ∈ rootsOfUnity n (AlgebraicClosure ℚ) := (mem_rootsOfUnity n ζu).mpr (Units.ext
    hζ.pow_eq_one)
  simpa [ζu, modCycloHom] using modularCyclotomicCharacter.spec (AlgebraicClosure ℚ)
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure ℚ) n) σ.toRingEquiv hmem
private theorem modCycloHom_apply_primRoot {n : ℕ} [NeZero n] {ζ : AlgebraicClosure ℚ} (hζ :
    IsPrimitiveRoot ζ n) (σ : Gal(AlgebraicClosure ℚ/ℚ)) {m : ℕ} (hσ : σ ζ = ζ ^ m) : (modCycloHom n
    σ : ZMod n) = (m : ZMod n) := by
  have hm_mod : ζ ^ m = ζ ^ (m % n) := by
    conv_lhs => rw [← Nat.div_add_mod m n]
    rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have hval_eq : (modCycloHom n σ : ZMod n).val = m % n := hζ.pow_inj (ZMod.val_lt _) (Nat.mod_lt m
    (NeZero.pos n)) ((primRoot_apply_modCycloHom hζ σ).symm.trans (hσ.trans hm_mod))
  have hcast := congrArg (Nat.cast (R := ZMod n)) hval_eq
  rwa [ZMod.natCast_zmod_val, ZMod.natCast_mod] at hcast
private theorem ker_modCycloHom_eq_fixingSubgroup {n : ℕ} [NeZero n] {ζ : AlgebraicClosure ℚ} (hζ :
    IsPrimitiveRoot ζ n) : (modCycloHom n).ker = ℚ⟮ζ⟯.fixingSubgroup := by
  ext σ
  rw [MonoidHom.mem_ker, IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun hσ x hx ↦ ?_, fun hfix ↦ Units.ext ?_⟩
  · have hζ_fix : σ ζ = ζ := by
      rcases eq_or_ne n 1 with rfl | hn1
      · rw [show ζ = 1 by simpa using hζ.pow_eq_one, map_one]
      · have _ : Fact (1 < n) := ⟨Nat.lt_of_le_of_ne (NeZero.pos n) hn1.symm⟩
        rw [primRoot_apply_modCycloHom hζ σ, hσ, Units.val_one, ZMod.val_one, pow_one]
    have hle : ℚ⟮ζ⟯ ≤ IntermediateField.fixedField (Subgroup.zpowers σ) := by
      rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_fixedField_iff]
      rintro _ ⟨k, rfl⟩
      exact MulAction.mem_fixedBy_zpow (g := σ) hζ_fix k
    exact (IntermediateField.mem_fixedField_iff _ _).mp (hle hx) σ (Subgroup.mem_zpowers σ)
  · simpa [Units.val_one] using modCycloHom_apply_primRoot hζ σ (m := 1) (by
      rw [pow_one]
      exact hfix ζ (IntermediateField.mem_adjoin_simple_self ℚ ζ))
private theorem ker_modCycloHom_le_of_dvd {d m : ℕ} [NeZero d] [NeZero m] (hdm : d ∣ m) :
    (modCycloHom m).ker ≤ (modCycloHom d).ker := by
  obtain ⟨k, rfl⟩ := hdm
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) (d * k)
  rw [ker_modCycloHom_eq_fixingSubgroup hζ, ker_modCycloHom_eq_fixingSubgroup (hζ.pow (NeZero.pos (d
    * k)) (mul_comm d k))]
  exact IntermediateField.fixingSubgroup_antitone (IntermediateField.adjoin_simple_le_iff.mpr
    (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζ) k))
private theorem modCycloHom_isArithFrobAt {M ℓ : ℕ} [NeZero M] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) (Q :
    Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] {σ : Gal(AlgebraicClosure
    ℚ/ℚ)} (hσ : IsArithFrobAt ℤ σ Q) : modCycloHom M σ = ZMod.unitOfCoprime ℓ
    (hℓ.coprime_iff_not_dvd.mpr hℓM) := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) M
  let ζO : 𝓞 (AlgebraicClosure ℚ) := ⟨ζ, ⟨Polynomial.X ^ M - 1, Polynomial.monic_X_pow_sub_C 1
    (NeZero.ne M), by simp [hζ.pow_eq_one]⟩⟩
  have hMQ : (M : 𝓞 (AlgebraicClosure ℚ)) ∉ Q := fun hmem ↦ by
    have hmemZ : (M : ℤ) ∈ Q.under ℤ := by simpa [Ideal.mem_under] using hmem
    rw [← Ideal.LiesOver.over (P := Q) (p := Ideal.span {(ℓ : ℤ)}), Ideal.mem_span_singleton]
      at hmemZ
    exact hℓM (Int.natCast_dvd_natCast.mp hmemZ)
  have hcard : Nat.card (ℤ ⧸ Q.under ℤ) = ℓ := by
    rw [← Ideal.LiesOver.over (P := Q) (p := Ideal.span {(ℓ : ℤ)})]
    exact (Nat.card_congr (Int.quotientSpanNatEquivZMod ℓ).toEquiv).trans (Nat.card_zmod ℓ)
  have key := congrArg (algebraMap (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ))
    (hσ.apply_of_pow_eq_one (Subtype.ext hζ.pow_eq_one : ζO ^ M = 1) hMQ)
  rw [hcard, map_pow] at key
  exact Units.ext (by simpa [ZMod.coe_unitOfCoprime] using modCycloHom_apply_primRoot hζ σ key)
private theorem modCycloHom_surjective (M : ℕ) [NeZero M] : Function.Surjective (modCycloHom M) :=
    fun u ↦ by
  obtain ⟨ℓ, hℓ_gt, hℓ, hℓ_mod⟩ := Nat.forall_exists_prime_gt_and_modEq M (NeZero.ne M)
    (ZMod.val_coe_unit_coprime u)
  have hℓM : ¬ ℓ ∣ M := fun hd ↦ not_le_of_gt hℓ_gt (Nat.le_of_dvd (NeZero.pos M) hd)
  obtain ⟨Q, _, _, σ, hσ⟩ := AlgebraicClosure.exists_prime_and_isArithFrobAt_ratPrime hℓ
  refine ⟨σ, (modCycloHom_isArithFrobAt hℓ hℓM Q hσ).trans (Units.ext ?_)⟩
  simpa [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val] using (ZMod.natCast_eq_natCast_iff ℓ (u :
    ZMod M).val M).mpr hℓ_mod
private theorem pow_modEq_one_of_primeFactors_dvd : ∀ (d : ℕ), 1 ≤ d → ∀ {K x : ℕ}, 1 ≤ K → (∀ q :
    ℕ, q.Prime → q ∣ d → q ∣ K) → x ≡ 1 [MOD K] → x ^ d ≡ 1 [MOD d * K] := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd1 K x hK1 hprimes hx
    rcases eq_or_lt_of_le hd1 with rfl | hd_gt1
    · simpa using hx
    · obtain ⟨q, hq, d', rfl⟩ : ∃ q, q.Prime ∧ ∃ d', d = q * d' :=
        ⟨d.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd d⟩
      have hd'_pos : 1 ≤ d' := Nat.pos_of_ne_zero fun h0 ↦ (by omega : q * d' ≠ 0) (by simp [h0])
      have hih : x ^ d' ≡ 1 [MOD d' * K] := ih d' (lt_mul_of_one_lt_left hd'_pos hq.one_lt) hd'_pos
        hK1 (fun r hr hrd' ↦ hprimes r hr (dvd_mul_of_dvd_right hrd' q)) hx
      have hx1_q : (((x ^ d' : ℕ) : ℤ) : ZMod q) = 1 := by
        simpa [Int.cast_natCast] using (ZMod.natCast_eq_natCast_iff _ 1 q).mpr (hih.of_dvd
          (dvd_mul_of_dvd_right (hprimes q hq (dvd_mul_right q d')) d'))
      have hq_sum : (q : ℤ) ∣ ∑ i ∈ Finset.range q, ((x ^ d' : ℕ) : ℤ) ^ i := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
        simp only [Int.cast_pow, hx1_q, one_pow, Finset.sum_const, Finset.card_range, nsmul_one,
          ZMod.natCast_self]
      have h1 := mul_dvd_mul hq_sum (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hih.symm))
      rw [Nat.cast_one, geom_sum_mul, ← Nat.cast_pow, ← pow_mul, mul_comm d' q] at h1
      exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (by simpa [mul_assoc] using h1)).symm
private theorem padicValNat_decomp {p : ℕ} [hp : Fact p.Prime] (n : ℕ) [NeZero n] : n / p ^
    padicValNat p n ≠ 0 ∧ ¬ p ∣ n / p ^ padicValNat p n ∧ n = n / p ^ padicValNat p n * p ^
    padicValNat p n := by
  set v : ℕ := padicValNat p n
  set m : ℕ := n / p ^ v
  have hdvd : p ^ v ∣ n := by
    dsimp only [v]
    rw [Nat.padicValNat_def]
    exact pow_multiplicity_dvd p n
  have heq : n = m * p ^ v := (Nat.div_mul_cancel hdvd).symm
  refine ⟨fun h0 ↦ NeZero.ne n (heq.trans (by simp [h0])), fun ⟨u, hu⟩ ↦ ?_, heq⟩
  have hle := (Padic.norm_int_le_pow_iff_dvd (p := p) (n : ℤ) (v + 1)).mpr
    (Int.natCast_dvd_natCast.mpr ⟨u, by
      rw [heq, hu]
      ring⟩)
  rw [Int.cast_natCast, Padic.norm_natCast_eq_zpow (p := p) (NeZero.ne n)] at hle
  have hexp := (zpow_le_zpow_iff_right₀ (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < p)).mp hle
  dsimp only [v] at hexp
  omega
private noncomputable def principalUnitSubgroup {p : ℕ} [hp : Fact p.Prime]
    (F : IntermediateField ℚ_[p] (PadicAlgCl p)) (m : ℕ) (hm : 1 ≤ m) : Subgroup Fˣ where
  carrier := {u : Fˣ | ‖(u : F) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ))}
  one_mem' := by simp
  mul_mem' {u v} hu hv := by
    let _ : IsUltrametricDist F := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun
      x y ↦ PadicAlgCl.isNonarchimedean p (x : PadicAlgCl p) (y : PadicAlgCl p)
    have hprod : ‖((u : F) - 1) * ((v : F) - 1)‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (hv.trans (zpow_le_one_of_nonpos₀ (by exact_mod_cast hp.out.one_lt.le) (by omega)))).trans
          hu
    change ‖(u * v : Fˣ).val - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ))
    rw [Units.val_mul, show (u : F) * (v : F) - 1 = ((u : F) - 1) * ((v : F) - 1) + (((u : F) - 1) +
      ((v : F) - 1)) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hprod
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu hv)))
  inv_mem' {u} hu := by
    let _ : IsUltrametricDist F := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun
      x y ↦ PadicAlgCl.isNonarchimedean p (x : PadicAlgCl p) (y : PadicAlgCl p)
    have hlt1 : ‖(u : F) - 1‖ < ‖(1 : F)‖ := norm_one (α := F).symm ▸
      hu.trans_lt (zpow_lt_one_of_neg₀ (by exact_mod_cast hp.out.one_lt) (by omega))
    have hnorm_u : ‖(u : F)‖ = 1 := by
      rw [show (u : F) = ((u : F) - 1) + 1 by ring,
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt1.ne, max_eq_right hlt1.le, norm_one]
    have hmul1 : (u⁻¹ : Fˣ).val * (u : F) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hnorm_inv : ‖(u⁻¹ : Fˣ).val‖ = 1 := by simp [Units.val_inv_eq_inv_val, hnorm_u]
    change ‖(u⁻¹ : Fˣ).val - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ))
    rwa [show (u⁻¹ : Fˣ).val - 1 = -((u⁻¹ : Fˣ).val * ((u : F) - 1)) by linear_combination hmul1,
      norm_neg, norm_mul, hnorm_inv, one_mul]
private theorem pow_p_pow_mem_principalUnitSubgroup {p : ℕ} [hp : Fact p.Prime] (F :
    IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] F] (t : ℕ) {u : Fˣ}
    (hu : u ∈ principalUnitSubgroup F 2 (by omega)) :
    u ^ (p ^ t) ∈ principalUnitSubgroup F (2 + t)
      ((by norm_num : 1 ≤ 2).trans (Nat.le_add_right 2 t)) := by
  let _ : IsUltrametricDist F := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x
    y ↦ PadicAlgCl.isNonarchimedean p (x : PadicAlgCl p) (y : PadicAlgCl p)
  have _ : CompleteSpace F := FiniteDimensional.completeSpace ℚ_[p] F
  have hnormF : ∀ q : ℚ_[p], ‖algebraMap ℚ_[p] F q‖ = ‖q‖ := PadicAlgCl.norm_extends p
  have hu2 : ‖(u : F) - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) := hu
  have hlog : ‖NormedSpace.log (u : F)‖ ≤ (p : ℝ) ^ (-2 : ℤ) :=
    (PadicSixExponentials.norm_log_of_norm_sub_one_le_sq_inv hnormF hu2).trans_le hu2
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hmul : ‖((p ^ t : ℕ) : F) * NormedSpace.log (u : F)‖ ≤ (p : ℝ) ^ (-((2 + t : ℕ) : ℤ)) := by
    rw [norm_mul, ← map_natCast (algebraMap ℚ_[p] F) (p ^ t), hnormF, Nat.cast_pow, norm_pow,
      Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
    refine (mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq ?_
    rw [← zpow_add₀ hp_pos.ne', show -(t : ℤ) + (-2 : ℤ) = -((2 + t : ℕ) : ℤ) by omega]
  have hmul_sq : ‖((p ^ t : ℕ) : F) * NormedSpace.log (u : F)‖ ≤ (p : ℝ) ^ (-2 : ℤ) :=
    hmul.trans (zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le) (by omega))
  change ‖(u ^ (p ^ t) : Fˣ).val - 1‖ ≤ (p : ℝ) ^ (-((2 + t : ℕ) : ℤ))
  rwa [Units.val_pow_eq_pow_val, ← PadicSixExponentials.exp_log_of_norm_sub_one_le_sq_inv hnormF
    hu2, ← PadicSixExponentials.exp_natCast_mul_of_norm_le_sq_inv hnormF hlog (p ^ t),
    PadicSixExponentials.norm_exp_sub_one_of_norm_le_sq_inv hnormF hmul_sq]
private theorem isOpen_setOf_norm_sub_one_le {F : Type*} [SeminormedRing F] [IsUltrametricDist F] {r
    : ℝ} (hr : 0 < r) : IsOpen {x : F | ‖x - 1‖ ≤ r} := isOpen_iff_mem_nhds.mpr fun x hx ↦
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)) fun y hy ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hy
      change ‖y - 1‖ ≤ r
      rw [show y - 1 = (y - x) + (x - 1) by abel]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy.le hx)
private theorem prime_dvd_abelianConductor_imp_ramified {E : Type} [Field E] [NumberField E]
    [IsAbelianGalois ℚ E] {q : ℕ} (hq : q.Prime) (hqc : q ∣ Ideal.absNorm
    (ClassFieldTheory.abelianConductor ℚ E).finitePart) : q ∈ NumberField.ramifiedPrimes E := by
  by_contra hnot_ram
  have hunr_Z : Algebra.IsUnramifiedIn (𝓞 E) (Ideal.span {(q : ℤ)}) := by
    simpa [NumberField.mem_ramifiedPrimes_iff, hq] using hnot_ram
  let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm ⟨q, hq⟩
  have hv_span : Ideal.span {(q : 𝓞 ℚ)} = v.asIdeal := by
    rw [← show Rat.HeightOneSpectrum.natGenerator v = q from congrArg Subtype.val
      (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨q, hq⟩), ←
      Rat.HeightOneSpectrum.absNorm_asIdeal]
    exact Rat.RingOfIntegers.ideal_span_absNorm_eq_self v.asIdeal
  have hv_supp : v ∈ (ClassFieldTheory.abelianConductor ℚ E).support := by
    obtain ⟨k, hkc⟩ := hqc
    rw [GlobalNumberFields.Modulus.mem_support_iff, ← hv_span, ←
      Rat.RingOfIntegers.ideal_span_absNorm_eq_self (ClassFieldTheory.abelianConductor ℚ
      E).finitePart, Ideal.span_singleton_dvd_span_singleton_iff_dvd]
    exact ⟨k, by exact_mod_cast hkc⟩
  obtain ⟨w, hw_under⟩ := HeightOneSpectrum.under_surjective (𝓞 ℚ) (𝓞 E) v
  have _ : w.asIdeal.LiesOver v.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal hw_under).symm⟩
  have _ : v.asIdeal.LiesOver (Ideal.span {(q : ℤ)}) := ⟨by
    rw [← hv_span]
    ext n
    simp only [Ideal.mem_under, Ideal.mem_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 ℚ)) q]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨algebraMap ℤ (𝓞 ℚ) k, by rw [← map_mul, hk]⟩, fun ⟨u, hu⟩ ↦
      ⟨Rat.IsIntegralClosure.intEquiv (𝓞 ℚ) u, ?_⟩⟩
    simpa [map_mul, map_intCast] using congrArg (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) hu⟩
  have _ : w.asIdeal.LiesOver (Ideal.span {(q : ℤ)}) := Ideal.LiesOver.trans w.asIdeal v.asIdeal
    (Ideal.span {(q : ℤ)})
  have he_Z : w.asIdeal.ramificationIdx ℤ = 1 :=
    Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mp hunr_Z w.asIdeal inferInstance
  have he_Q : w.asIdeal.ramificationIdx (𝓞 ℚ) = 1 := Nat.eq_one_of_mul_eq_one_left ((he_Z ▸
    Ideal.ramificationIdx_tower (R := ℤ) v.asIdeal w.asIdeal).symm)
  have hcond_zero : ClassFieldTheory.conductorExponent (v.adicCompletion ℚ) (w.adicCompletion E) = 0
    := by
    rwa [ClassFieldTheory.conductorExponent_eq_zero_iff, isUnramified_iff_ramificationIndex_eq_one,
      HeightOneSpectrum.ramificationIndex_adicCompletion]
  exact ((GlobalNumberFields.Modulus.mem_support_iff_exponent_ne_zero _ v).mp hv_supp)
    ((ClassFieldTheory.exponent_abelianConductor v w).trans hcond_zero)
private theorem exists_cyclotomic_ker_le_fixingSubgroup {N p : ℕ} (E : IntermediateField ℚ
    (AlgebraicClosure ℚ)) [FiniteDimensional ℚ E] [IsGalois ℚ E] [IsMulCommutative (E ≃ₐ[ℚ] E)]
    (hunrE : ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ N → ℓ ≠ p → ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ)))
    [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})], Q.inertia Gal(AlgebraicClosure ℚ/ℚ) ≤
    E.fixingSubgroup) : ∃ (c : ℕ) (_ : NeZero c), (∀ q : ℕ, q.Prime → q ∣ c → q ∣ N * p) ∧
    (modCycloHom c).ker ≤ E.fixingSubgroup := by
  let _ : NumberField E := ⟨⟩
  have _ : IsAbelianGalois ℚ E := ⟨⟩
  set c : ℕ := Ideal.absNorm (ClassFieldTheory.abelianConductor ℚ E).finitePart
  let _ : NeZero c := ⟨Ideal.absNorm_eq_zero_iff.not.mpr (ClassFieldTheory.abelianConductor ℚ
    E).finitePart_ne_bot⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) c
  have _ : FiniteDimensional ℚ ℚ⟮ζ⟯ := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral ζ)
  let _ : NumberField ℚ⟮ζ⟯ := ⟨⟩
  have _ : IsCyclotomicExtension {c} ℚ ℚ⟮ζ⟯ := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  obtain ⟨ϕ⟩ := (ClassFieldTheory.nonempty_algHom_iff_absNorm_abelianConductor_finitePart_dvd E c
    ℚ⟮ζ⟯).mpr dvd_rfl
  have hE_le : E ≤ ℚ⟮ζ⟯ := fun x hx ↦ by
    let ψ : E →ₐ[ℚ] AlgebraicClosure ℚ := ℚ⟮ζ⟯.val.comp ϕ
    let τ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ := ψ.liftNormal (AlgebraicClosure ℚ)
    obtain ⟨z, hz⟩ := LinearMap.surjective_of_injective (f := (τ.restrictNormal E).toLinearMap)
      (τ.restrictNormal E).injective ⟨x, hx⟩
    have h1 : (τ.restrictNormal E z : AlgebraicClosure ℚ) = (ϕ z : AlgebraicClosure ℚ) :=
      (AlgHom.restrictNormal_commutes τ E z).trans (ψ.liftNormal_commutes (AlgebraicClosure ℚ) z)
    rw [show (τ.restrictNormal E z : AlgebraicClosure ℚ) = x from congrArg Subtype.val hz] at h1
    exact h1.symm ▸ (ϕ z).2
  refine ⟨c, inferInstance, fun q hq hqc ↦ ?_, (ker_modCycloHom_eq_fixingSubgroup hζ).le.trans
    (IntermediateField.fixingSubgroup_antitone hE_le)⟩
  by_contra hqNp
  obtain ⟨Q₀, _, _⟩ := AlgebraicClosure.exists_prime_liesOver_ratPrime hq
  exact ((AlgebraicClosure.inertia_le_fixingSubgroup_iff_notMem_ramifiedPrimes E hq Q₀).mp (hunrE q
    hq (fun hd ↦ hqNp (dvd_mul_of_dvd_left hd p)) (fun heq ↦ hqNp (heq ▸ dvd_mul_left p N)) Q₀))
    (prime_dvd_abelianConductor_imp_ramified hq hqc)
private theorem exists_cyclotomic_ker_le_open_normal {N p : ℕ} (H : Subgroup Gal(AlgebraicClosure
    ℚ/ℚ)) (hH_open : IsOpen (H : Set Gal(AlgebraicClosure ℚ/ℚ))) (hH_norm : H.Normal) (hH_comm : ∀
    σ₁ σ₂ : Gal(AlgebraicClosure ℚ/ℚ), σ₁ * σ₂ * σ₁⁻¹ * σ₂⁻¹ ∈ H) (hunrH : ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ
    ∣ N → ℓ ≠ p → ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ :
    ℤ)})], Q.inertia Gal(AlgebraicClosure ℚ/ℚ) ≤ H) : ∃ (c : ℕ) (_ : NeZero c), (∀ q : ℕ, q.Prime →
    q ∣ c → q ∣ N * p) ∧ (modCycloHom c).ker ≤ H := by
  let E : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.fixedField H
  have hfix_E : E.fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H,
    Subgroup.isClosed_of_isOpen H hH_open⟩
  obtain ⟨_, _⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois E).mp ⟨hfix_E.symm ▸
    hH_open, hfix_E.symm ▸ hH_norm⟩
  have hinv : ∀ (σ : Gal(AlgebraicClosure ℚ/ℚ)) (z : AlgebraicClosure ℚ), σ (σ⁻¹ z) = z := fun σ z ↦
    by
      change (σ * σ⁻¹) z = z
      simp
  have _ : IsMulCommutative (E ≃ₐ[ℚ] E) := ⟨⟨fun τ₁ τ₂ ↦ by
    obtain ⟨σ₁, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure ℚ) τ₁
    obtain ⟨σ₂, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure ℚ) τ₂
    ext x
    change algebraMap E (AlgebraicClosure ℚ) (σ₁.restrictNormal E (σ₂.restrictNormal E x)) =
      algebraMap E (AlgebraicClosure ℚ) (σ₂.restrictNormal E (σ₁.restrictNormal E x))
    rw [AlgEquiv.restrictNormal_commutes, AlgEquiv.restrictNormal_commutes,
      AlgEquiv.restrictNormal_commutes, AlgEquiv.restrictNormal_commutes]
    have hfx : (σ₂⁻¹ * σ₁⁻¹ * (σ₂⁻¹)⁻¹ * (σ₁⁻¹)⁻¹) x.1 = x.1 :=
      (IntermediateField.mem_fixingSubgroup_iff E _).mp (hfix_E.symm ▸ hH_comm σ₂⁻¹ σ₁⁻¹) x.1 x.2
    simp only [inv_inv, AlgEquiv.mul_apply] at hfx
    have h1 := congrArg (fun z ↦ σ₁ (σ₂ z)) hfx
    rw [hinv, hinv] at h1
    exact h1.symm⟩⟩
  obtain ⟨c, hc_ne, hprimes, hker_E⟩ := exists_cyclotomic_ker_le_fixingSubgroup E fun ℓ hℓ hℓN hℓp Q
    _ _ ↦ hfix_E.symm ▸ hunrH ℓ hℓ hℓN hℓp Q
  exact ⟨c, hc_ne, hprimes, hker_E.trans hfix_E.le⟩
private theorem exists_cyclotomic_conductor_ker_le {N p : ℕ} [hp : Fact p.Prime] (F :
    IntermediateField ℚ_[p] (PadicAlgCl p)) (ψ₁ ψ₂ : Gal(AlgebraicClosure ℚ/ℚ) →* Fˣ) (hcont₁ :
    Continuous (fun σ ↦ (ψ₁ σ : F))) (hcont₂ : Continuous (fun σ ↦ (ψ₂ σ : F))) (hunr : ∀ (ℓ : ℕ),
    ℓ.Prime → ¬ ℓ ∣ N → ℓ ≠ p → ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver
    (Ideal.span {(ℓ : ℤ)})], Q.inertia Gal(AlgebraicClosure ℚ/ℚ) ≤ ψ₁.ker ∧ Q.inertia
    Gal(AlgebraicClosure ℚ/ℚ) ≤ ψ₂.ker) (m : ℕ) (hm : 1 ≤ m) : ∃ (c : ℕ) (_ : NeZero c), (∀ q : ℕ,
    q.Prime → q ∣ c → q ∣ N * p) ∧ (modCycloHom c).ker ≤ ((principalUnitSubgroup F m hm).prod
    (principalUnitSubgroup F m hm)).comap (ψ₁.prod ψ₂) := by
  let _ : IsUltrametricDist F := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x
    y ↦ PadicAlgCl.isNonarchimedean p (x : PadicAlgCl p) (y : PadicAlgCl p)
  let φ := ψ₁.prod ψ₂
  let H := ((principalUnitSubgroup F m hm).prod (principalUnitSubgroup F m hm)).comap φ
  have hball := isOpen_setOf_norm_sub_one_le (F := F)
    (zpow_pos (by exact_mod_cast hp.out.pos : (0 : ℝ) < p) (-(m : ℤ)))
  have hH_norm : H.Normal := ⟨fun x hx g ↦ by
    simp only [H, Subgroup.mem_comap, map_mul, map_inv] at hx ⊢
    rwa [mul_right_comm, mul_inv_cancel, one_mul]⟩
  refine exists_cyclotomic_ker_le_open_normal H ((hball.preimage hcont₁).inter (hball.preimage
    hcont₂)) hH_norm (fun σ₁ σ₂ ↦ ?_) (fun ℓ hℓ hℓN hℓp Q _ _ g hg ↦ ?_)
  · rw [Subgroup.mem_comap, show φ (σ₁ * σ₂ * σ₁⁻¹ * σ₂⁻¹) = 1 from
      Prod.ext (by simp [φ, map_mul, map_inv]) (by simp [φ, map_mul, map_inv])]
    exact Subgroup.one_mem _
  · obtain ⟨h1, h2⟩ := hunr ℓ hℓ hℓN hℓp Q
    change ψ₁ g ∈ principalUnitSubgroup F m hm ∧ ψ₂ g ∈ principalUnitSubgroup F m hm
    exact ⟨(h1 hg).symm ▸ one_mem _, (h2 hg).symm ▸ one_mem _⟩
private theorem exists_cyclotomic_frobenius_congruence {N p : ℕ} [NeZero N] [hp : Fact p.Prime] (F :
    IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] F] (ψ₁ ψ₂ :
    Gal(AlgebraicClosure ℚ/ℚ) →* Fˣ) (hcont₁ : Continuous (fun σ ↦ (ψ₁ σ : F))) (hcont₂ : Continuous
    (fun σ ↦ (ψ₂ σ : F))) (hunr : ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ N → ℓ ≠ p → ∀ (Q : Ideal (𝓞
    (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})], Q.inertia
    Gal(AlgebraicClosure ℚ/ℚ) ≤ ψ₁.ker ∧ Q.inertia Gal(AlgebraicClosure ℚ/ℚ) ≤ ψ₂.ker) : ∃ (M₀ : ℕ)
    (_ : NeZero M₀) (a : ℕ → ℕ), N ∣ M₀ ∧ p ^ 2 ∣ M₀ ∧ ∀ (m : ℕ), 2 ≤ m → ∀ σ ∈ (modCycloHom (M₀ * p
    ^ a m)).ker, ‖(ψ₁ σ : F) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ)) ∧ ‖(ψ₂ σ : F) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ))
    := by
  let H : ∀ m (_ : 1 ≤ m), Subgroup Gal(AlgebraicClosure ℚ/ℚ) := fun m hm ↦ ((principalUnitSubgroup
    F m hm).prod (principalUnitSubgroup F m hm)).comap (ψ₁.prod ψ₂)
  obtain ⟨c₂, hc₂_ne, _, hker_c₂⟩ :=
    exists_cyclotomic_conductor_ker_le F ψ₁ ψ₂ hcont₁ hcont₂ hunr 2 (by omega)
  let M₀ : ℕ := c₂ * N * p ^ 2
  have hM₀_ne : M₀ ≠ 0 := mul_ne_zero (mul_ne_zero (NeZero.ne c₂) (NeZero.ne N)) (pow_ne_zero 2
    hp.out.ne_zero)
  let _ : NeZero M₀ := ⟨hM₀_ne⟩
  choose c_fn hc_ne hprime_c hker_c using fun m : ℕ ↦
    exists_cyclotomic_conductor_ker_le F ψ₁ ψ₂ hcont₁ hcont₂ hunr (max 2 m) (by omega)
  let a : ℕ → ℕ := fun m ↦ padicValNat p (c_fn m)
  refine ⟨M₀, inferInstance, a, ⟨c₂ * p ^ 2, by ring⟩, ⟨c₂ * N, by ring⟩, fun m hm σ hσ ↦ ?_⟩
  let _ : NeZero (c_fn m) := hc_ne m
  obtain ⟨hdm_ne, hp_ndvd_dm, hcm_eq⟩ := padicValNat_decomp (p := p) (c_fn m)
  set dm : ℕ := c_fn m / p ^ a m
  set Km : ℕ := M₀ * p ^ a m
  have hKm_ne : Km ≠ 0 := mul_ne_zero hM₀_ne (pow_ne_zero _ hp.out.ne_zero)
  let _ : NeZero Km := ⟨hKm_ne⟩
  have hdKm_ne : dm * Km ≠ 0 := mul_ne_zero hdm_ne hKm_ne
  let _ : NeZero (dm * Km) := ⟨hdKm_ne⟩
  have hdm_primes : ∀ q : ℕ, q.Prime → q ∣ dm → q ∣ Km := fun q hq hqdm ↦ by
    rcases hq.dvd_mul.mp (hprime_c m q hq (hcm_eq.symm ▸ dvd_mul_of_dvd_left hqdm _)) with
      hqN | hqp
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqN c₂) (p ^ 2)) _
    · exact False.elim (hp_ndvd_dm ((((Nat.dvd_prime hp.out).mp hqp).resolve_left hq.ne_one) ▸
        hqdm))
  have hσ_H2 : σ ∈ H 2 (by omega) := hker_c₂ (ker_modCycloHom_le_of_dvd ⟨N * p ^ 2 * p ^ a m, by
    dsimp only [Km, M₀]
    ring⟩ hσ)
  have hσ_p_pow : σ ^ (p ^ (m - 2)) ∈ H m (by omega) := by
    have h2 : ∀ (ψ_i : Gal(AlgebraicClosure ℚ/ℚ) →* Fˣ),
        ψ_i σ ∈ principalUnitSubgroup F 2 (by omega) →
        ψ_i (σ ^ p ^ (m - 2)) ∈ principalUnitSubgroup F m (by omega) := fun ψ_i hmem ↦ by
      have hp_mem : ‖((ψ_i σ ^ p ^ (m - 2) : Fˣ) : F) - 1‖ ≤ (p : ℝ) ^ (-((2 + (m - 2) : ℕ) : ℤ)) :=
        pow_p_pow_mem_principalUnitSubgroup F (m - 2) hmem
      rwa [show (2 + (m - 2) : ℕ) = m by omega, ← map_pow] at hp_mem
    exact ⟨h2 ψ₁ hσ_H2.1, h2 ψ₂ hσ_H2.2⟩
  have hσ_dm : σ ^ dm ∈ H m (by omega) := by
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) (dm * Km)
    have hζ_Km : IsPrimitiveRoot (ζ ^ dm) Km := hζ.pow (Nat.pos_of_ne_zero hdKm_ne) rfl
    have hσ_ζdm : σ (ζ ^ dm) = (ζ ^ dm) ^ (modCycloHom (dm * Km) σ : ZMod (dm * Km)).val := by
      rw [map_pow, primRoot_apply_modCycloHom hζ σ, ← pow_mul, mul_comm _ dm, pow_mul]
    have hu_Km_eq1 : ((modCycloHom (dm * Km) σ : ZMod (dm * Km)).val : ZMod Km) = (1 : ℕ) := by
      rw [← modCycloHom_apply_primRoot hζ_Km σ hσ_ζdm, MonoidHom.mem_ker.mp hσ, Units.val_one,
        Nat.cast_one]
    have hmod_dKm : (modCycloHom (dm * Km) σ : ZMod (dm * Km)).val ^ dm ≡ 1 [MOD dm * Km] :=
      pow_modEq_one_of_primeFactors_dvd dm (Nat.pos_of_ne_zero hdm_ne) (Nat.pos_of_ne_zero hKm_ne)
      hdm_primes ((ZMod.natCast_eq_natCast_iff _ 1 Km).mp hu_Km_eq1)
    have hudm_one : modCycloHom (dm * Km) (σ ^ dm) = 1 := by
      rw [map_pow]
      refine Units.ext ?_
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      simpa [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_natCast_iff _ _ (dm * Km)).mpr hmod_dKm
    have hcm_dvd : c_fn m ∣ dm * Km := ⟨M₀, by
      rw [hcm_eq]
      dsimp only [Km, a, dm]
      ring⟩
    simpa only [H, max_eq_right hm] using hker_c m (ker_modCycloHom_le_of_dvd hcm_dvd hudm_one)
  have hbez := Nat.gcd_eq_gcd_ab (p ^ (m - 2)) dm
  rw [((hp.out.coprime_iff_not_dvd.mpr hp_ndvd_dm).pow_left (m - 2)).gcd_eq_one, Nat.cast_one]
    at hbez
  have hmul := (H m (by omega)).mul_mem
    ((H m (by omega)).zpow_mem hσ_p_pow (Nat.gcdA (p ^ (m - 2)) dm))
    ((H m (by omega)).zpow_mem hσ_dm (Nat.gcdB (p ^ (m - 2)) dm))
  rw [← zpow_natCast σ (p ^ (m - 2)), ← zpow_mul, ← zpow_natCast σ dm, ← zpow_mul, ← zpow_add, ←
    hbez, zpow_one] at hmul
  exact ⟨hmul.1, hmul.2⟩
private theorem chebotarev_ker_modCycloHom_le_ker {M : ℕ} [NeZero M] {R : Type*} [Monoid R]
    [TopologicalSpace R] [T2Space R] {ψ : Gal(AlgebraicClosure ℚ/ℚ) →* Rˣ} (hcont : Continuous (fun
    σ ↦ (ψ σ : R))) (hfrob_one : ∀ (ℓ : ℕ), ℓ.Prime → ℓ ≡ 1 [MOD M] → ∀ (Q : Ideal (𝓞
    (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] (σ : Gal(AlgebraicClosure
    ℚ/ℚ)), IsArithFrobAt ℤ σ Q → (ψ σ : R) = 1) : (modCycloHom M).ker ≤ ψ.ker := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) M
  have _ : FiniteDimensional ℚ ℚ⟮ζ⟯ := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral ζ)
  have hker_open : IsOpen ((modCycloHom M).ker : Set Gal(AlgebraicClosure ℚ/ℚ)) :=
    (ker_modCycloHom_eq_fixingSubgroup hζ) ▸ ℚ⟮ζ⟯.fixingSubgroup_isOpen
  refine fun τ₀ hτ₀ ↦ MonoidHom.mem_ker.mpr (Units.ext ?_)
  change (ψ τ₀ : R) = (1 : R)
  by_contra hne
  obtain ⟨σ, ⟨hσ_ne1, hσ_ker⟩, ⟨ℓ, hℓ, hℓM, Q, _, _, hσ_frob⟩⟩ :=
    (ChebotarevFrobeniusRigidity.dense_goodArithFrobSet M).inter_open_nonempty ((fun σ ↦ (ψ σ : R))
    ⁻¹' {(1 : R)}ᶜ ∩ ((modCycloHom M).ker : Set _)) ((isClosed_singleton.isOpen_compl.preimage
    hcont).inter hker_open) ⟨τ₀, hne, hτ₀⟩
  have hu := (modCycloHom_isArithFrobAt hℓ hℓM Q hσ_frob).symm.trans hσ_ker
  exact hσ_ne1 (hfrob_one ℓ hℓ
    ((ZMod.natCast_eq_natCast_iff ℓ 1 M).mp (by simpa using congrArg Units.val hu)) Q σ hσ_frob)
private theorem norm_pow_sub_exp_mul_log_le {p : ℕ} [hp : Fact p.Prime] {E : Type*} [NormedField E]
    [IsUltrametricDist E] [CompleteSpace E] [Algebra ℚ_[p] E] (hnorm : ∀ q : ℚ_[p], ‖algebraMap
    ℚ_[p] E q‖ = ‖q‖) {u : E} (hu : ‖u - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ)) {t : ℚ_[p]} (ht : ‖t‖ ≤ 1) {e K :
    ℕ} (hdiff : ‖t - (e : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(K : ℤ))) : ‖u ^ e - NormedSpace.exp (algebraMap
    ℚ_[p] E t * NormedSpace.log u)‖ ≤ (p : ℝ) ^ (-(K : ℤ)) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have hlog : ‖NormedSpace.log u‖ ≤ (p : ℝ) ^ (-2 : ℤ) :=
    (PadicSixExponentials.norm_log_of_norm_sub_one_le_sq_inv hnorm hu).trans_le hu
  have ht_sq : ‖algebraMap ℚ_[p] E t * NormedSpace.log u‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
    rw [norm_mul, hnorm]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans hlog
  have he_sq : ‖(e : E) * NormedSpace.log u‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one E e)).trans
      hlog
  have hexp_e : NormedSpace.exp ((e : E) * NormedSpace.log u) = u ^ e := by
    rw [PadicSixExponentials.exp_natCast_mul_of_norm_le_sq_inv hnorm hlog,
      PadicSixExponentials.exp_log_of_norm_sub_one_le_sq_inv hnorm hu]
  rw [← hexp_e, PadicSixExponentials.norm_exp_sub_exp_of_norm_le_sq_inv hnorm he_sq ht_sq, ←
    sub_mul, norm_mul, ← map_natCast (algebraMap ℚ_[p] E) e, ← map_sub, hnorm, norm_sub_rev]
  simpa only [mul_one] using mul_le_mul hdiff (hlog.trans (zpow_le_one_of_nonpos₀ hp1 (by omega)))
    (norm_nonneg _) (by positivity)
private theorem exists_rat_log_and_modulus {N p k : ℕ} [NeZero N] [hp : Fact p.Prime] (f :
    HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) [NumberField (CoefficientField f)] (F :
    IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] F] (ιK_F : CoefficientField f
    →+* F) (φ₁ φ₂ : Gal(AlgebraicClosure ℚ/ℚ) →* Fˣ) (hfrob_F : ∀ {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓN : ¬ ℓ
    ∣ N), ℓ ≠ p → ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ :
    ℤ)})] {σ : Gal(AlgebraicClosure ℚ/ℚ)}, IsArithFrobAt ℤ σ Q → (φ₁ σ : F) + (φ₂ σ : F) = ιK_F
    (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : CoefficientField f) ∧ (φ₁ σ : F) * (φ₂ σ :
    F) = ιK_F (Matrix.GeneralLinearGroup.newformCharInt f (ZMod.unitOfCoprime ℓ
    (hℓ.coprime_iff_not_dvd.mpr hℓN)) : CoefficientField f) * (ℓ : F) ^ (k - 1)) {M₀ : ℕ} [NeZero
    M₀] {a_exp : ℕ → ℕ} (hN_M₀ : N ∣ M₀) (hp2_M₀ : p ^ 2 ∣ M₀) (hcong_ker : ∀ (m : ℕ), 2 ≤ m → ∀ σ ∈
    (modCycloHom (M₀ * p ^ a_exp m)).ker, ‖(φ₁ σ : F) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ)) ∧ ‖(φ₂ σ : F) - 1‖
    ≤ (p : ℝ) ^ (-(m : ℤ))) : ∃ (M : ℕ) (_ : NeZero M) (r₀ : ℕ), 2 ≤ M ∧ N ∣ M ∧ p ∣ M ∧ r₀ ≤ k - 1
    ∧ ∀ {ℓ : ℕ}, ℓ.Prime → ℓ ≡ 1 [MOD M] → ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] {σ : Gal(AlgebraicClosure ℚ/ℚ)}, IsArithFrobAt ℤ σ Q → (φ₁ σ
    : F) = (ℓ : F) ^ r₀ ∧ (φ₂ σ : F) = (ℓ : F) ^ (k - 1 - r₀) := by
  let _ : IsUltrametricDist F := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x
    y ↦ PadicAlgCl.isNonarchimedean p (x : PadicAlgCl p) (y : PadicAlgCl p)
  have _ : CompleteSpace F := FiniteDimensional.completeSpace ℚ_[p] F
  have hnormF : ∀ q : ℚ_[p], ‖algebraMap ℚ_[p] F q‖ = ‖q‖ := PadicAlgCl.norm_extends p
  have hp_prime : p.Prime := Fact.out
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp_prime.one_lt
  have hp_pos : (0 : ℝ) < p := by linarith
  let ιK : CoefficientField f →+* PadicAlgCl p := F.val.toRingHom.comp ιK_F
  have hp_M₀ : p ∣ M₀ := dvd_trans (dvd_pow_self p (by omega : 2 ≠ 0)) hp2_M₀
  set v₀ : ℕ := padicValNat p M₀
  obtain ⟨hM₀'_ne, hp_ndvd_M₀', hM₀_eq⟩ := padicValNat_decomp (p := p) M₀
  set M₀' : ℕ := M₀ / p ^ v₀
  set B₁ : ℕ := max 3 (v₀ + a_exp 3 + 1)
  have hB₁_ge3 : 3 ≤ B₁ := le_max_left _ _
  have hcop_crt : Nat.Coprime M₀' (p ^ (B₁ + 1)) := (hp_prime.coprime_iff_not_dvd.mpr
    hp_ndvd_M₀').symm.pow_right (B₁ + 1)
  let rcrt := Nat.chineseRemainder hcop_crt 1 (1 + p ^ B₁)
  have hrcrt_cop : Nat.Coprime rcrt.val (M₀' * p ^ (B₁ + 1)) := by
    refine Nat.Coprime.mul_right (Nat.coprime_of_dvd' fun q _ hq1 hq2 ↦ (rcrt.2.1.dvd_iff hq2).mp
      hq1) ((hp_prime.coprime_iff_not_dvd.mpr fun hdiv ↦ ?_).symm.pow_right _)
    have h1 : rcrt.val ≡ 1 [MOD p] := (rcrt.2.2.of_dvd (dvd_pow_self p (by omega))).trans
      (by simpa using Nat.ModEq.add_left 1 (Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self p (by omega))))
    exact hp_prime.not_dvd_one ((h1.dvd_iff dvd_rfl).mp hdiv)
  have hmod_ne0 : M₀' * p ^ (B₁ + 1) ≠ 0 := mul_ne_zero hM₀'_ne (pow_ne_zero _ hp_prime.ne_zero)
  obtain ⟨ℓ₀, hℓ₀_gt, hℓ₀_p, hℓ₀_crt⟩ := Nat.forall_exists_prime_gt_and_modEq M₀ hmod_ne0 hrcrt_cop
  obtain ⟨ℓ₁, hℓ₁_gt, hℓ₁_p, hℓ₁_mod⟩ := Nat.forall_exists_prime_gt_and_modEq ℓ₀ hmod_ne0
    (Nat.coprime_one_left _)
  obtain ⟨ℓ₂, hℓ₂_gt, hℓ₂_p, hℓ₂_mod⟩ := Nat.forall_exists_prime_gt_and_modEq ℓ₁ hmod_ne0
    (Nat.coprime_one_left _)
  have hℓ₀_M₀' : ℓ₀ ≡ 1 [MOD M₀'] := (hℓ₀_crt.of_dvd (dvd_mul_right M₀' _)).trans rcrt.2.1
  have hℓ₀_pB : ℓ₀ ≡ 1 + p ^ B₁ [MOD p ^ (B₁ + 1)] := (hℓ₀_crt.of_dvd (dvd_mul_left _ M₀')).trans
    rcrt.2.2
  have hnorm_of_mod_p_pow : ∀ {ℓ b : ℕ}, ℓ ≡ 1 [MOD p ^ b] → ‖(ℓ : ℚ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(b :
    ℤ)) := fun {ℓ b} hmod ↦ by
    simpa using (Padic.norm_int_le_pow_iff_dvd ((ℓ : ℤ) - 1) b).mpr (Int.modEq_iff_dvd.mp
      (Int.natCast_modEq_iff.mpr hmod.symm))
  have hℓ₀_norm : ‖(ℓ₀ : ℚ_[p]) - 1‖ = (p : ℝ) ^ (-(B₁ : ℤ)) := by
    have hdvd : ((p ^ (B₁ + 1) : ℕ) : ℤ) ∣ (ℓ₀ : ℤ) - (1 + (p ^ B₁ : ℤ)) :=
      Int.modEq_iff_dvd.mp (by simpa using Int.natCast_modEq_iff.mpr hℓ₀_pB.symm)
    have hrem : ‖(((ℓ₀ : ℤ) - (1 + (p ^ B₁ : ℤ)) : ℤ) : ℚ_[p])‖ < ‖((p : ℚ_[p]) ^ B₁)‖ := by
      rw [norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
      exact ((Padic.norm_int_le_pow_iff_dvd _ (B₁ + 1)).mpr hdvd).trans_lt
        (zpow_lt_zpow_right₀ hp_gt1 (by omega))
    rw [show (ℓ₀ : ℚ_[p]) - 1 = (((ℓ₀ : ℤ) - (1 + (p ^ B₁ : ℤ)) : ℤ) : ℚ_[p]) + (p : ℚ_[p]) ^ B₁ by
        push_cast
        ring,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hrem.ne, max_eq_right hrem.le,
      norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
  have hℓ₀_sq : ‖(ℓ₀ : ℚ_[p]) - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) :=
    hℓ₀_norm.trans_le (zpow_le_zpow_right₀ hp_gt1.le (by omega))
  have hlog_ℓ₀_norm : ‖NormedSpace.log (ℓ₀ : ℚ_[p])‖ = (p : ℝ) ^ (-(B₁ : ℤ)) :=
    (PadicSixExponentials.norm_log_of_norm_sub_one_le_sq_inv (fun _ : ℚ_[p] ↦ rfl) hℓ₀_sq).trans
    hℓ₀_norm
  have hlog_ℓ₀_ne : NormedSpace.log (ℓ₀ : ℚ_[p]) ≠ 0 := norm_ne_zero_iff.mp (hlog_ℓ₀_norm ▸
    (zpow_pos hp_pos _).ne')
  obtain ⟨Q₀, _, _, σ₀, hσ₀⟩ := AlgebraicClosure.exists_prime_and_isArithFrobAt_ratPrime hℓ₀_p
  set α₀ : F := (φ₁ σ₀ : F)
  have hℓ₀_not_M₀ : ¬ ℓ₀ ∣ M₀ := fun hd ↦ not_le_of_gt hℓ₀_gt (Nat.le_of_dvd (NeZero.pos M₀) hd)
  have hnot_Km : ∀ (m : ℕ) {q : ℕ}, q.Prime → ¬ q ∣ M₀ → ¬ q ∣ M₀ * p ^ a_exp m := fun _ {q} hq hqM
    hd ↦ (hq.dvd_mul.mp hd).elim hqM fun h2 ↦ hqM ((((Nat.dvd_prime hp_prime).mp (hq.dvd_of_dvd_pow
    h2)).resolve_left hq.ne_one) ▸ hp_M₀)
  have hα₀_sub : ‖α₀ - 1‖ ≤ (p : ℝ) ^ (-3 : ℤ) := by
    have hdvd_3 : M₀ * p ^ a_exp 3 ∣ M₀' * p ^ B₁ := by
      rw [hM₀_eq, mul_assoc, ← pow_add]
      exact mul_dvd_mul_left M₀' (pow_dvd_pow p (le_trans (Nat.le_succ _) (le_max_right _ _)))
    have hpB₁ : ℓ₀ ≡ 1 [MOD p ^ B₁] := (hℓ₀_pB.of_dvd (pow_dvd_pow p (Nat.le_succ B₁))).trans
      (by simp [Nat.ModEq.add_left 1 (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)])
    have hℓ₀_mod3 : ℓ₀ ≡ 1 [MOD M₀ * p ^ a_exp 3] := ((Nat.modEq_and_modEq_iff_modEq_mul
      ((hp_prime.coprime_iff_not_dvd.mpr hp_ndvd_M₀').symm.pow_right B₁)).mp ⟨hℓ₀_M₀', hpB₁⟩).of_dvd
      hdvd_3
    let _ : NeZero (M₀ * p ^ a_exp 3) := ⟨mul_ne_zero (NeZero.ne M₀) (pow_ne_zero _
      hp_prime.ne_zero)⟩
    have hker_σ₀ : σ₀ ∈ (modCycloHom (M₀ * p ^ a_exp 3)).ker := by
      rw [MonoidHom.mem_ker, modCycloHom_isArithFrobAt hℓ₀_p (hnot_Km 3 hℓ₀_p hℓ₀_not_M₀) Q₀ hσ₀]
      exact Units.ext (by simpa using (ZMod.natCast_eq_natCast_iff ℓ₀ 1 _).mpr hℓ₀_mod3)
    exact (hcong_ker 3 (by omega) σ₀ hker_σ₀).1
  have hα₀_sq : ‖α₀ - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) :=
    hα₀_sub.trans (zpow_le_zpow_right₀ hp_gt1.le (by omega))
  have hα_exp_law : ∀ {ℓ : ℕ}, ℓ.Prime → ¬ ℓ ∣ M₀ → ℓ ≡ 1 [MOD M₀'] → ‖(ℓ : ℚ_[p]) - 1‖ ≤ (p : ℝ) ^
    (-(B₁ : ℤ)) → ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ :
    ℤ)})] (σ : Gal(AlgebraicClosure ℚ/ℚ)), IsArithFrobAt ℤ σ Q → (φ₁ σ : F) = NormedSpace.exp
    (algebraMap ℚ_[p] F (NormedSpace.log (ℓ : ℚ_[p]) / NormedSpace.log (ℓ₀ : ℚ_[p])) *
    NormedSpace.log α₀) := by
    intro ℓ hℓ hℓ_nM₀ hℓ_M₀' hℓ_B₁ Q _ _ σ hσ
    let t : ℚ_[p] := NormedSpace.log (ℓ : ℚ_[p]) / NormedSpace.log (ℓ₀ : ℚ_[p])
    have hℓ_sq : ‖(ℓ : ℚ_[p]) - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) :=
      hℓ_B₁.trans (zpow_le_zpow_right₀ hp_gt1.le (by omega))
    have ht_le1 : ‖t‖ ≤ 1 := by
      rw [norm_div, hlog_ℓ₀_norm, div_le_one (zpow_pos hp_pos _)]
      exact (PadicSixExponentials.norm_log_of_norm_sub_one_le_sq_inv (fun _ : ℚ_[p] ↦ rfl)
        hℓ_sq).trans_le hℓ_B₁
    have ht_exp : NormedSpace.exp (t * NormedSpace.log (ℓ₀ : ℚ_[p])) = (ℓ : ℚ_[p]) := by
      rw [div_mul_cancel₀ _ hlog_ℓ₀_ne]
      exact PadicSixExponentials.exp_log_of_norm_sub_one_le_sq_inv (fun _ : ℚ_[p] ↦ rfl) hℓ_sq
    refine sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp_gt1)) ?_)
      (norm_nonneg _)))
    filter_upwards [eventually_ge_atTop 3] with m hm3
    let tZ : ℤ_[p] := ⟨t, ht_le1⟩
    let e : ℕ := tZ.appr (m + v₀ + a_exp m)
    have he_diff : ‖t - (e : ℚ_[p])‖ ≤ (p : ℝ) ^ (-((m + v₀ + a_exp m : ℕ) : ℤ)) :=
      (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr (PadicInt.appr_spec _ tZ)
    have hdiff_exp : ‖α₀ ^ e - NormedSpace.exp (algebraMap ℚ_[p] F t * NormedSpace.log α₀)‖ ≤ ((p :
      ℝ)⁻¹) ^ m := by
      rw [inv_pow, ← zpow_natCast (p : ℝ) m, ← zpow_neg]
      exact (norm_pow_sub_exp_mul_log_le hnormF hα₀_sq ht_le1 he_diff).trans
        (zpow_le_zpow_right₀ hp_gt1.le (by omega))
    have hℓ_cong : ℓ ≡ ℓ₀ ^ e [MOD M₀ * p ^ a_exp m] := by
      have h1 : ℓ ≡ ℓ₀ ^ e [MOD M₀'] := hℓ_M₀'.trans (by simpa using (hℓ₀_M₀'.pow e).symm)
      have hnorm_diff_p : ‖(((ℓ : ℤ) - (ℓ₀ ^ e : ℤ) : ℤ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-((v₀ + a_exp m : ℕ)
        : ℤ)) := by
        rw [show (((ℓ : ℤ) - (ℓ₀ ^ e : ℤ) : ℤ) : ℚ_[p]) = (ℓ : ℚ_[p]) - (ℓ₀ : ℚ_[p]) ^ e by simp,
          norm_sub_rev, ← ht_exp]
        exact (norm_pow_sub_exp_mul_log_le (fun _ : ℚ_[p] ↦ rfl) hℓ₀_sq ht_le1 he_diff).trans
          (zpow_le_zpow_right₀ hp_gt1.le (by omega))
      obtain ⟨c_z, hc_z⟩ := (Padic.norm_int_le_pow_iff_dvd ((ℓ : ℤ) - (ℓ₀ ^ e : ℤ)) (v₀ + a_exp
        m)).mp hnorm_diff_p
      have h2 : ℓ ≡ ℓ₀ ^ e [MOD p ^ (v₀ + a_exp m)] := Int.natCast_modEq_iff.mp
        (Int.modEq_iff_dvd.mpr ⟨-c_z, by
          push_cast at hc_z ⊢
          linarith⟩)
      rw [hM₀_eq, mul_assoc, ← pow_add]
      exact (Nat.modEq_and_modEq_iff_modEq_mul ((hp_prime.coprime_iff_not_dvd.mpr
        hp_ndvd_M₀').symm.pow_right _)).mp ⟨h1, h2⟩
    let _ : NeZero (M₀ * p ^ a_exp m) := ⟨mul_ne_zero (NeZero.ne M₀) (pow_ne_zero _
      hp_prime.ne_zero)⟩
    have hker_quot : σ * (σ₀ ^ e)⁻¹ ∈ (modCycloHom (M₀ * p ^ a_exp m)).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, modCycloHom_isArithFrobAt hℓ (hnot_Km m hℓ
        hℓ_nM₀) Q hσ, modCycloHom_isArithFrobAt hℓ₀_p (hnot_Km m hℓ₀_p hℓ₀_not_M₀) Q₀ hσ₀,
        mul_inv_eq_one]
      exact Units.ext (by simpa using (ZMod.natCast_eq_natCast_iff ℓ (ℓ₀ ^ e) _).mpr hℓ_cong)
    have hα₀_norm1 : ‖α₀ ^ e‖ = 1 := by
      have hlt : ‖α₀ - 1‖ < ‖(1 : F)‖ :=
        norm_one (α := F).symm ▸ hα₀_sq.trans_lt (zpow_lt_one_of_neg₀ hp_gt1 (by omega))
      rw [norm_pow, show α₀ = (α₀ - 1) + 1 by ring,
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le, norm_one,
        one_pow]
    have hdiff_gal : ‖(φ₁ σ : F) - α₀ ^ e‖ ≤ ((p : ℝ)⁻¹) ^ m := by
      rw [show (φ₁ σ : F) - α₀ ^ e = ((φ₁ (σ * (σ₀ ^ e)⁻¹) : F) - 1) * α₀ ^ e by
          rw [map_mul, map_inv, map_pow, Units.val_mul, Units.val_inv_eq_inv_val,
            Units.val_pow_eq_pow_val, sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero e
            (Units.ne_zero (φ₁ σ₀))), mul_one],
        norm_mul, hα₀_norm1, mul_one, inv_pow, ← zpow_natCast (p : ℝ) m, ← zpow_neg]
      exact (hcong_ker m (by omega) _ hker_quot).1
    rw [show (φ₁ σ : F) - NormedSpace.exp (algebraMap ℚ_[p] F t * NormedSpace.log α₀) = ((φ₁ σ : F)
      - α₀ ^ e) + (α₀ ^ e - NormedSpace.exp (algebraMap ℚ_[p] F t * NormedSpace.log α₀)) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hdiff_gal hdiff_exp)
  let ℓ_vec : Fin 3 → ℕ := ![ℓ₀, ℓ₁, ℓ₂]
  have hℓ_vec_prime : ∀ i, (ℓ_vec i).Prime := Fin.forall_fin_succ.mpr ⟨hℓ₀_p,
    Fin.forall_fin_succ.mpr ⟨hℓ₁_p, Fin.forall_fin_one.mpr hℓ₂_p⟩⟩
  have hℓ_vec_gt : ∀ i, M₀ < ℓ_vec i := Fin.forall_fin_succ.mpr ⟨hℓ₀_gt, Fin.forall_fin_succ.mpr
    ⟨hℓ₀_gt.trans hℓ₁_gt, Fin.forall_fin_one.mpr ((hℓ₀_gt.trans hℓ₁_gt).trans hℓ₂_gt)⟩⟩
  have hℓ_vec_inj : Function.Injective ℓ_vec := (Fin.strictMono_iff_lt_succ.mpr
    (Fin.forall_fin_succ.mpr ⟨hℓ₁_gt, Fin.forall_fin_one.mpr hℓ₂_gt⟩)).injective
  have hℓ_vec_M₀' : ∀ i, ℓ_vec i ≡ 1 [MOD M₀'] := Fin.forall_fin_succ.mpr ⟨hℓ₀_M₀',
    Fin.forall_fin_succ.mpr ⟨hℓ₁_mod.of_dvd (dvd_mul_right M₀' _), Fin.forall_fin_one.mpr
    (hℓ₂_mod.of_dvd (dvd_mul_right M₀' _))⟩⟩
  have hℓ_vec_norm : ∀ i, ‖((ℓ_vec i : ℕ) : ℚ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(B₁ : ℤ)) :=
    Fin.forall_fin_succ.mpr ⟨hℓ₀_norm.le, Fin.forall_fin_succ.mpr
      ⟨(hnorm_of_mod_p_pow (hℓ₁_mod.of_dvd (dvd_mul_left _ M₀'))).trans
        (zpow_le_zpow_right₀ hp_gt1.le (by omega)),
       Fin.forall_fin_one.mpr ((hnorm_of_mod_p_pow (hℓ₂_mod.of_dvd (dvd_mul_left _ M₀'))).trans
        (zpow_le_zpow_right₀ hp_gt1.le (by omega)))⟩⟩
  choose Q_v _ _ σ_v hσ_v using fun i : Fin 3 ↦
    AlgebraicClosure.exists_prime_and_isArithFrobAt_ratPrime (hℓ_vec_prime i)
  obtain ⟨q_rat, hlog_α₀_rat⟩ := PadicSixExponentials.exists_rat_log_eq_mul_log_prime F hB₁_ge3
    hℓ_vec_prime hℓ_vec_inj hℓ₀_norm hℓ_vec_norm hα₀_sub (α_v := fun i ↦ (φ₁ (σ_v i) : F))
    (fun i ↦ by
      have hnM₀ : ¬ ℓ_vec i ∣ M₀ := fun hd ↦ not_le_of_gt (hℓ_vec_gt i) (Nat.le_of_dvd (NeZero.pos
        M₀) hd)
      obtain ⟨hsum_i, hprod_i⟩ := hfrob_F (hℓ_vec_prime i) (fun hd ↦ hnM₀ (dvd_trans hd hN_M₀)) (fun
        heq ↦ hnM₀ (heq ▸ hp_M₀)) (Q_v i) (hσ_v i)
      exact (PadicSixExponentials.isIntegral_int_of_quad_rel ιK (congrArg Subtype.val hsum_i)
        (by simpa [ιK] using congrArg Subtype.val hprod_i)).1)
    (fun i ↦ hα_exp_law (hℓ_vec_prime i) (fun hd ↦ not_le_of_gt (hℓ_vec_gt i) (Nat.le_of_dvd
      (NeZero.pos M₀) hd)) (hℓ_vec_M₀' i) (hℓ_vec_norm i) (Q_v i) (σ_v i) (hσ_v i))
  set v_den : ℕ := padicValNat p q_rat.den
  set M : ℕ := M₀' * p ^ (B₁ + v_den + 2)
  have hM_ne : M ≠ 0 := mul_ne_zero hM₀'_ne (pow_ne_zero _ hp_prime.ne_zero)
  let _ : NeZero M := ⟨hM_ne⟩
  have hM_ge2 : 2 ≤ M := hp_prime.two_le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hM_ne)
    (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) M₀'))
  have hM₀_dvd_M : M₀ ∣ M := by
    rw [hM₀_eq]
    exact mul_dvd_mul_left M₀' (pow_dvd_pow p (by
      dsimp only [B₁, v₀]
      omega))
  have hN_dvd_M : N ∣ M := dvd_trans hN_M₀ hM₀_dvd_M
  have hp_dvd_M : p ∣ M := dvd_trans hp_M₀ hM₀_dvd_M
  have hfrob_mod_M_aux : ∀ {ℓ : ℕ}, ℓ.Prime → ℓ ≡ 1 [MOD M] → ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ)))
    [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] {σ : Gal(AlgebraicClosure ℚ/ℚ)}, IsArithFrobAt ℤ
    σ Q → (φ₁ σ : F) ^ q_rat.den = (ℓ : F) ^ q_rat.num ∧ (φ₁ σ : F) + (φ₂ σ : F) = ιK_F
    (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : CoefficientField f) ∧ (φ₁ σ : F) * (φ₂ σ :
    F) = (ℓ : F) ^ (k - 1) := fun {ℓ} hℓ hℓ_M Q _ _ {σ} hσ ↦ by
    have hℓ_nM : ¬ ℓ ∣ M := fun hd ↦ hℓ.not_dvd_one ((hℓ_M.dvd_iff hd).mp dvd_rfl)
    have hℓ_nN : ¬ ℓ ∣ N := fun hd ↦ hℓ_nM (dvd_trans hd hN_dvd_M)
    obtain ⟨hsum_ℓ, hprod_ℓ⟩ := hfrob_F hℓ hℓ_nN (fun heq ↦ hℓ_nM (heq ▸ hp_dvd_M)) Q hσ
    have hu1 : ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓ_nN) = 1 :=
      Units.ext (by simpa using (ZMod.natCast_eq_natCast_iff ℓ 1 N).mpr (hℓ_M.of_dvd hN_dvd_M))
    simp only [hu1, Matrix.GeneralLinearGroup.newformCharInt_one, map_one, one_mul] at hprod_ℓ
    refine ⟨?_, hsum_ℓ, hprod_ℓ⟩
    have hℓ_pnorm : ‖(ℓ : ℚ_[p]) - 1‖ ≤ (p : ℝ) ^ (-((B₁ + v_den + 2 : ℕ) : ℤ)) :=
      hnorm_of_mod_p_pow (hℓ_M.of_dvd (dvd_mul_left _ M₀'))
    have hℓ_psq : ‖(ℓ : ℚ_[p]) - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) :=
      hℓ_pnorm.trans (zpow_le_zpow_right₀ hp_gt1.le (by omega))
    have hlog_ℓ_norm : ‖NormedSpace.log (ℓ : ℚ_[p])‖ ≤ (p : ℝ) ^ (-((B₁ + v_den + 2 : ℕ) : ℤ)) :=
      (PadicSixExponentials.norm_log_of_norm_sub_one_le_sq_inv (fun _ : ℚ_[p] ↦ rfl)
      hℓ_psq).trans_le hℓ_pnorm
    have hφ₁_eq := hα_exp_law hℓ (fun hd ↦ hℓ_nM (dvd_trans hd hM₀_dvd_M)) (hℓ_M.of_dvd
      (dvd_mul_right M₀' _))
      (hℓ_pnorm.trans (zpow_le_zpow_right₀ hp_gt1.le (by omega))) Q σ hσ
    have harg_eq : algebraMap ℚ_[p] F (NormedSpace.log (ℓ : ℚ_[p]) / NormedSpace.log (ℓ₀ : ℚ_[p])) *
      NormedSpace.log α₀ = (q_rat : F) * algebraMap ℚ_[p] F (NormedSpace.log (ℓ : ℚ_[p])) := by
      have h0 : ℓ_vec 0 = ℓ₀ := rfl
      rw [hlog_α₀_rat, h0, mul_left_comm, ← map_mul, div_mul_cancel₀ _ hlog_ℓ₀_ne]
    have hq_norm : ‖(q_rat : F)‖ ≤ (p : ℝ) ^ (v_den : ℤ) := by
      rw [← Rat.num_div_den q_rat, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, norm_div, ←
        map_natCast (algebraMap ℚ_[p] F) q_rat.den, hnormF, Padic.norm_natCast_eq_zpow q_rat.den_nz,
        div_eq_mul_inv, zpow_neg, inv_inv]
      exact mul_le_of_le_one_left (by positivity)
        ((IsUltrametricDist.norm_intCast_le_norm_one q_rat.num).trans_eq norm_one)
    have harg_sq : ‖(q_rat : F) * algebraMap ℚ_[p] F (NormedSpace.log (ℓ : ℚ_[p]))‖ ≤ (p : ℝ) ^ (-2
      : ℤ) := by
      rw [norm_mul, hnormF]
      refine (mul_le_mul hq_norm hlog_ℓ_norm (norm_nonneg _) (by positivity)).trans ?_
      rw [← zpow_add₀ hp_pos.ne']
      exact zpow_le_zpow_right₀ hp_gt1.le (by omega)
    have hℓF_sq : ‖(ℓ : F) - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
      rwa [← map_natCast (algebraMap ℚ_[p] F) ℓ, ← map_one (algebraMap ℚ_[p] F), ← map_sub, hnormF]
    have hden_mul_q : (q_rat.den : F) * (q_rat : F) = (q_rat.num : F) := by
      exact_mod_cast (mul_comm (q_rat.den : ℚ) q_rat).trans q_rat.mul_den_eq_num
    rw [hφ₁_eq, harg_eq,
      ← PadicSixExponentials.exp_natCast_mul_of_norm_le_sq_inv hnormF harg_sq, ← mul_assoc,
      hden_mul_q, show algebraMap ℚ_[p] F (NormedSpace.log (ℓ : ℚ_[p])) = NormedSpace.log (ℓ : F) by
        simpa only [map_natCast] using PadicSixExponentials.algebraMap_padic_log F hℓ_psq,
      PadicSixExponentials.exp_intCast_mul_log_eq_zpow F hℓF_sq]
  obtain ⟨ℓ_star, hℓs_gt, hℓs_p, hℓs_M⟩ := Nat.forall_exists_prime_gt_and_modEq (M + ∑ x ∈
    (NumberField.finite_ramifiedPrimes (K := CoefficientField f)).toFinset, x) hM_ne
    (Nat.coprime_one_left M)
  have hℓs_unr : ℓ_star ∉ NumberField.ramifiedPrimes (CoefficientField f) := fun hmem ↦ by
    have hle := Finset.single_le_sum (f := fun x : ℕ ↦ x) (fun _ _ ↦ Nat.zero_le _)
      ((NumberField.finite_ramifiedPrimes (K := CoefficientField f)).mem_toFinset.mpr hmem)
    omega
  obtain ⟨Q_s, _, _, σ_s, hσ_s⟩ := AlgebraicClosure.exists_prime_and_isArithFrobAt_ratPrime hℓs_p
  obtain ⟨hpow_s, hsum_s, hprod_s⟩ := hfrob_mod_M_aux hℓs_p hℓs_M Q_s hσ_s
  have h_int_s := PadicSixExponentials.isIntegral_int_of_quad_rel ιK (congrArg Subtype.val hsum_s)
    (c := 1) (by simpa [ιK] using congrArg Subtype.val hprod_s)
  have hpow_s_cl : ((φ₁ σ_s : F) : PadicAlgCl p) ^ q_rat.den = (ℓ_star : PadicAlgCl p) ^ q_rat.num
    := by
    simpa only [map_pow, map_zpow₀, map_natCast, IntermediateField.algebraMap_apply] using
      congrArg (algebraMap F (PadicAlgCl p)) hpow_s
  have hq_num_nn : 0 ≤ q_rat.num := not_lt.mp fun hlt ↦
    PadicSixExponentials.not_neg_pow_prime_of_isIntegral h_int_s.1 hℓs_p hlt hpow_s_cl
  set r₀ : ℕ := q_rat.num.toNat
  have hq_num_eq : q_rat.num = (r₀ : ℤ) := by omega
  have hcop_r₀ : Nat.Coprime r₀ q_rat.den := by simpa [hq_num_eq] using q_rat.reduced
  have hq_den_eq1 : q_rat.den = 1 := PadicSixExponentials.den_eq_one_of_unramified_prime ιK hℓs_p
    hℓs_unr (Nat.pos_of_ne_zero q_rat.den_nz) hcop_r₀ (congrArg Subtype.val hsum_s)
      (congrArg Subtype.val hprod_s) (by simpa [hq_num_eq] using hpow_s_cl)
  have hr₀_le : r₀ ≤ k - 1 := by
    by_contra hgt
    have hφ₁_s : ((φ₁ σ_s : F) : PadicAlgCl p) = (ℓ_star : PadicAlgCl p) ^ r₀ := by
      simpa [hq_den_eq1, hq_num_eq] using hpow_s_cl
    have hℓs_ne : (ℓ_star : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr hℓs_p.ne_zero
    have hφ₂_s : ((φ₂ σ_s : F) : PadicAlgCl p) ^ 1 = (ℓ_star : PadicAlgCl p) ^ ((k - 1 : ℕ) - (r₀ :
      ℤ)) := by
      rw [pow_one]
      have hp_cl : ((φ₁ σ_s : F) : PadicAlgCl p) * ((φ₂ σ_s : F) : PadicAlgCl p) = (ℓ_star :
        PadicAlgCl p) ^ (k - 1) := congrArg Subtype.val hprod_s
      rw [hφ₁_s] at hp_cl
      apply mul_left_cancel₀ (pow_ne_zero r₀ hℓs_ne)
      rw [hp_cl, ← zpow_natCast (ℓ_star : PadicAlgCl p) r₀, ← zpow_add₀ hℓs_ne, show (r₀ : ℤ) + ((k
        - 1 : ℕ) - (r₀ : ℤ)) = ((k - 1 : ℕ) : ℤ) by ring, zpow_natCast]
    exact PadicSixExponentials.not_neg_pow_prime_of_isIntegral h_int_s.2 hℓs_p (by omega) hφ₂_s
  refine ⟨M, inferInstance, r₀, hM_ge2, hN_dvd_M, hp_dvd_M, hr₀_le, fun {ℓ} hℓ hℓ_M Q _ _ {σ} hσ ↦
    ?_⟩
  obtain ⟨hpow_ℓ, _, hprod_ℓ⟩ := hfrob_mod_M_aux hℓ hℓ_M Q hσ
  have h1 : (φ₁ σ : F) = (ℓ : F) ^ r₀ := by simpa [hq_den_eq1, hq_num_eq] using hpow_ℓ
  refine ⟨h1, mul_left_cancel₀ (pow_ne_zero r₀ (Nat.cast_ne_zero.mpr hℓ.ne_zero)) ?_⟩
  rw [h1] at hprod_ℓ
  rw [hprod_ℓ, ← pow_add, Nat.add_sub_of_le hr₀_le]
private theorem exists_dirichletCharacter_complex_lift {M : ℕ} [NeZero M] {K Ω : Type*} [Field K]
    [Field Ω] [Algebra K ℂ] (ι : K →+* Ω) (w₁ w₂ : (ZMod M)ˣ →* Ωˣ) : ∃ (ω₁ ω₂ : DirichletCharacter
    ℂ M), ∀ (a : K) (u : (ZMod M)ˣ) (x₁ x₂ : ℕ), ι a = (w₁ u : Ω) * (x₁ : Ω) + (w₂ u : Ω) * (x₂ : Ω)
    → algebraMap K ℂ a = ω₁ u * (x₁ : ℂ) + ω₂ u * (x₂ : ℂ) := by
  let _ : Algebra K Ω := ι.toAlgebra
  let S_ω : Set Ω := (Set.range fun u : (ZMod M)ˣ ↦ (w₁ u : Ω)) ∪ (Set.range fun u : (ZMod M)ˣ ↦ (w₂
    u : Ω))
  have _ : Finite S_ω := (Set.finite_range _).union (Set.finite_range _)
  have hS_ω_int : ∀ z ∈ S_ω, IsIntegral K z := by
    have hpow1 : ∀ (w_i : (ZMod M)ˣ →* Ωˣ) (u : (ZMod M)ˣ), IsIntegral K (w_i u : Ω) := fun w_i u ↦
      by
        have hp1 : (w_i u : Ω) ^ Fintype.card (ZMod M)ˣ = 1 := by
          rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
        exact ⟨Polynomial.X ^ Fintype.card (ZMod M)ˣ - 1,
          Polynomial.monic_X_pow_sub_C 1 Fintype.card_ne_zero, by
            rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, hp1, sub_self]⟩
    rintro z (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · exact hpow1 w₁ u
    · exact hpow1 w₂ u
  let K_ω : IntermediateField K Ω := IntermediateField.adjoin K S_ω
  have _ : FiniteDimensional K K_ω := IntermediateField.finiteDimensional_adjoin hS_ω_int
  let _ : Module.Free K K_ω := Module.Free.of_divisionRing K K_ω
  have _ : Algebra.IsAlgebraic K K_ω := Algebra.IsAlgebraic.of_finite K K_ω
  let θ_C : K_ω →ₐ[K] ℂ := IsAlgClosed.lift
  let liftU (w_i : (ZMod M)ˣ →* Ωˣ) (hmem : ∀ u : (ZMod M)ˣ, (w_i u : Ω) ∈ K_ω) : (ZMod M)ˣ →* ℂˣ :=
    MonoidHom.toHomUnits
      { toFun := fun u ↦ θ_C ⟨(w_i u : Ω), hmem u⟩
        map_one' := by
          rw [show (⟨(w_i 1 : Ω), hmem 1⟩ : K_ω) = 1 from Subtype.ext (by simp), map_one]
        map_mul' := fun u v ↦ by
          rw [← map_mul]
          exact congrArg θ_C (Subtype.ext (by simp)) }
  have hm₁ : ∀ u : (ZMod M)ˣ, (w₁ u : Ω) ∈ K_ω := fun u ↦ IntermediateField.subset_adjoin K S_ω
    (Or.inl ⟨u, rfl⟩)
  have hm₂ : ∀ u : (ZMod M)ˣ, (w₂ u : Ω) ∈ K_ω := fun u ↦ IntermediateField.subset_adjoin K S_ω
    (Or.inr ⟨u, rfl⟩)
  refine ⟨MulChar.ofUnitHom (liftU w₁ hm₁), MulChar.ofUnitHom (liftU w₂ hm₂), fun a u x₁ x₂ heq ↦
    ?_⟩
  have hC := congrArg θ_C (show algebraMap K K_ω a = (⟨(w₁ u : Ω), hm₁ u⟩ : K_ω) * (x₁ : K_ω) +
    (⟨(w₂ u : Ω), hm₂ u⟩ : K_ω) * (x₂ : K_ω) from Subtype.ext heq)
  rw [θ_C.commutes, map_add, map_mul, map_mul, map_natCast, map_natCast] at hC
  rwa [MulChar.ofUnitHom_coe (liftU w₁ hm₁) u, MulChar.ofUnitHom_coe (liftU w₂ hm₂) u]
private theorem exists_twisted_char_of_frob_mod_one {p M : ℕ} [NeZero M] {R : Type*} [NormedField R]
    [CharZero R] (hp_dvd_M : p ∣ M) (χ_cyc : Gal(AlgebraicClosure ℚ/ℚ) →* Rˣ) (hcont_cyc :
    Continuous (fun σ ↦ (χ_cyc σ : R))) (hcyc_frob : ∀ {ℓ : ℕ}, ℓ.Prime → ℓ ≠ p → ∀ (Q : Ideal (𝓞
    (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] {σ : Gal(AlgebraicClosure
    ℚ/ℚ)}, IsArithFrobAt ℤ σ Q → (χ_cyc σ : R) = (ℓ : R)) (r : ℕ) (φ_i : Gal(AlgebraicClosure ℚ/ℚ)
    →* Rˣ) (hcφ : Continuous (fun σ ↦ (φ_i σ : R))) (hfrob_one : ∀ {ℓ : ℕ}, ℓ.Prime → ℓ ≡ 1 [MOD M]
    → ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] {σ :
    Gal(AlgebraicClosure ℚ/ℚ)}, IsArithFrobAt ℤ σ Q → (φ_i σ : R) = (ℓ : R) ^ r) : ∃ ω_R : (ZMod M)ˣ
    →* Rˣ, ∀ {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] {σ : Gal(AlgebraicClosure ℚ/ℚ)}, IsArithFrobAt ℤ σ Q → (φ_i
    σ : R) = (ω_R (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓM)) : R) * (ℓ : R) ^ r := by
  let ψ := φ_i * (χ_cyc ^ r)⁻¹
  have hψ_val : ∀ σ, (ψ σ : R) = (φ_i σ : R) * ((χ_cyc σ : R) ^ r)⁻¹ := fun σ ↦ by
    rw [MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.pow_apply, Units.val_mul,
      Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  have hcont_ψ : Continuous (fun σ ↦ (ψ σ : R)) := by
    rw [funext hψ_val]
    exact hcφ.mul ((hcont_cyc.pow r).inv₀ fun _ ↦ pow_ne_zero r (Units.ne_zero _))
  have hker_ψ : (modCycloHom M).ker ≤ ψ.ker := chebotarev_ker_modCycloHom_le_ker hcont_ψ fun ℓ hℓ
    hℓ_M Q _ _ σ hσ ↦ by
      rw [hψ_val, hfrob_one hℓ hℓ_M Q hσ, hcyc_frob hℓ (fun heq ↦ hℓ.not_dvd_one ((hℓ_M.dvd_iff (heq
        ▸ hp_dvd_M)).mp dvd_rfl)) Q hσ]
      exact mul_inv_cancel₀ (pow_ne_zero r (Nat.cast_ne_zero.mpr hℓ.ne_zero))
  refine ⟨(modCycloHom M).liftOfSurjective (modCycloHom_surjective M) ⟨ψ, hker_ψ⟩, fun {ℓ} hℓ hℓM Q
    _ _ {σ} hσ ↦ ?_⟩
  rw [← modCycloHom_isArithFrobAt hℓ hℓM Q hσ, congrArg Units.val ((modCycloHom
    M).liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv (modCycloHom_surjective M))
    ⟨ψ, hker_ψ⟩ σ), hψ_val, hcyc_frob hℓ (fun heq ↦ hℓM (heq ▸ hp_dvd_M)) Q hσ, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero r (Nat.cast_ne_zero.mpr hℓ.ne_zero)), mul_one]
/-- **Ultrametric Six Exponentials & Ramification Reduction to Dirichlet Twists**: if a weight `k ≥
2` cuspidal newform `f` splits into continuous characters `ψ₁, ψ₂` over a finite `ModuleTopology`
extension `L / K_{f, 𝔭}`, then there exist `M ≥ 2`, `r₀ ≤ k - 1`, and `ω₁, ω₂ : DirichletCharacter ℂ
M` matching `(qExpansion 1 f.toCuspForm).coeff ℓ` on `ℓ ∤ M`. -/
theorem exists_dirichlet_twist_qExpansion_prime {N : ℕ} [NeZero N] {k : ℕ} (f :
    HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) [NumberField (CoefficientField f)] (𝔭 :
    HeightOneSpectrum (𝓞 (CoefficientField f))) (L : Type) [Field L] [Algebra (𝔭.adicCompletion
    (CoefficientField f)) L] [FiniteDimensional (𝔭.adicCompletion (CoefficientField f)) L]
    [TopologicalSpace L] [IsModuleTopology (𝔭.adicCompletion (CoefficientField f)) L] (ψ₁ ψ₂ :
    Gal(AlgebraicClosure ℚ/ℚ) →* Lˣ) (hcont₁ : Continuous (fun σ ↦ (ψ₁ σ : L))) (hcont₂ : Continuous
    (fun σ ↦ (ψ₂ σ : L))) (hfrob : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N), ℓ ≠ residuePrime 𝔭 → ∀
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})], Q.inertia
    Gal(AlgebraicClosure ℚ/ℚ) ≤ ψ₁.ker ∧ Q.inertia Gal(AlgebraicClosure ℚ/ℚ) ≤ ψ₂.ker ∧ ∀ σ :
    Gal(AlgebraicClosure ℚ/ℚ), IsArithFrobAt ℤ σ Q → (ψ₁ σ : L) + (ψ₂ σ : L) = algebraMap
    (𝔭.adicCompletion (CoefficientField f)) L (algebraMap (CoefficientField f) (𝔭.adicCompletion
    (CoefficientField f)) (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : CoefficientField f)) ∧
    (ψ₁ σ : L) * (ψ₂ σ : L) = algebraMap (𝔭.adicCompletion (CoefficientField f)) L (algebraMap
    (CoefficientField f) (𝔭.adicCompletion (CoefficientField f))
    (Matrix.GeneralLinearGroup.newformCharInt f (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr
    hℓN)) : CoefficientField f) * (ℓ : 𝔭.adicCompletion (CoefficientField f)) ^ (k - 1))) : ∃ (M :
    ℕ) (_ : NeZero M) (r₀ : ℕ) (ω₁ ω₂ : DirichletCharacter ℂ M), 2 ≤ M ∧ r₀ ≤ k - 1 ∧ ∀ (ℓ : ℕ),
    ℓ.Prime → ¬ ℓ ∣ M → (UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff ℓ = ω₁ ℓ * (ℓ : ℂ) ^ r₀ +
    ω₂ ℓ * (ℓ : ℂ) ^ (k - 1 - r₀) := by
  let _ : Fact (residuePrime 𝔭).Prime := instFactPrimeResiduePrime 𝔭
  obtain ⟨F, hfin_F, eL, hcont_eL, _⟩ := exists_padicAlgCl_intermediateField_equiv (K :=
    CoefficientField f) 𝔭 L
  let φ₁ : Gal(AlgebraicClosure ℚ/ℚ) →* Fˣ := (Units.map eL.toRingHom.toMonoidHom).comp ψ₁
  let φ₂ : Gal(AlgebraicClosure ℚ/ℚ) →* Fˣ := (Units.map eL.toRingHom.toMonoidHom).comp ψ₂
  let ιK𝔭_F : 𝔭.adicCompletion (CoefficientField f) →+* F := eL.toRingHom.comp (algebraMap
    (𝔭.adicCompletion (CoefficientField f)) L)
  let ιK_F : CoefficientField f →+* F := ιK𝔭_F.comp (algebraMap (CoefficientField f)
    (𝔭.adicCompletion (CoefficientField f)))
  have hfrob_F : ∀ {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N), ℓ ≠ residuePrime 𝔭 → ∀ (Q : Ideal (𝓞
    (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] {σ : Gal(AlgebraicClosure
    ℚ/ℚ)}, IsArithFrobAt ℤ σ Q → (φ₁ σ : F) + (φ₂ σ : F) = ιK_F
    (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : CoefficientField f) ∧ (φ₁ σ : F) * (φ₂ σ :
    F) = ιK_F (Matrix.GeneralLinearGroup.newformCharInt f (ZMod.unitOfCoprime ℓ
    (hℓ.coprime_iff_not_dvd.mpr hℓN)) : CoefficientField f) * (ℓ : F) ^ (k - 1) := fun {ℓ} hℓ hℓN
    hℓp Q _ _ {σ} hσ ↦ by
    obtain ⟨hsum_L, hprod_L⟩ := (hfrob ℓ hℓ hℓN hℓp Q).2.2 σ hσ
    refine ⟨?_, ?_⟩
    · change eL (ψ₁ σ : L) + eL (ψ₂ σ : L) = _
      rw [← map_add, hsum_L]
      rfl
    · change eL (ψ₁ σ : L) * eL (ψ₂ σ : L) = _
      rw [← map_mul, hprod_L, map_mul, map_mul, map_pow, map_natCast, map_pow, map_natCast]
      rfl
  obtain ⟨M₀, _, a_exp, hN_M₀, hp2_M₀, hcong_ker⟩ :=
    exists_cyclotomic_frobenius_congruence (N := N) (p := residuePrime 𝔭) F φ₁ φ₂
      (hcont_eL.comp hcont₁) (hcont_eL.comp hcont₂)
      (fun ℓ hℓ hℓN hℓp Q _ _ ↦
        ⟨fun g hg ↦ by
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp ((hfrob ℓ hℓ hℓN hℓp
            Q).1 hg), map_one],
         fun g hg ↦ by
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply,
            MonoidHom.mem_ker.mp ((hfrob ℓ hℓ hℓN hℓp Q).2.1 hg), map_one]⟩)
  obtain ⟨M, _, r₀, hM_ge2, hN_dvd_M, hp_dvd_M, hr₀_le, hfrob_mod_M⟩ := exists_rat_log_and_modulus f
    hk F ιK_F φ₁ φ₂ hfrob_F hN_M₀ hp2_M₀ hcong_ker
  let _ : IsTopologicalRing L := IsModuleTopology.isTopologicalRing (𝔭.adicCompletion
    (CoefficientField f)) L
  let χ_cyc : Gal(AlgebraicClosure ℚ/ℚ) →* Fˣ := (Units.map ιK𝔭_F.toMonoidHom).comp
    (adicCyclotomicChar 𝔭)
  have hcont_cyc : Continuous (fun σ ↦ (χ_cyc σ : F)) := (hcont_eL.comp
    (IsModuleTopology.continuous_of_linearMap (Algebra.linearMap (𝔭.adicCompletion (CoefficientField
    f)) L))).comp (AdicCyclotomicParity.continuous_adicCyclotomicChar_val 𝔭)
  have hcyc_frob : ∀ {ℓ : ℕ}, ℓ.Prime → ℓ ≠ residuePrime 𝔭 → ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ)))
    [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] {σ : Gal(AlgebraicClosure ℚ/ℚ)}, IsArithFrobAt ℤ
    σ Q → (χ_cyc σ : F) = (ℓ : F) := fun {ℓ} hℓ hℓp Q _ _ {σ} hσ ↦ by
    change ιK𝔭_F (adicCyclotomicChar 𝔭 σ : 𝔭.adicCompletion (CoefficientField f)) = (ℓ : F)
    rw [AdicCyclotomicParity.adicCyclotomicChar_isArithFrobAt 𝔭 hℓ
      ((prime_natCast_notMem_asIdeal_iff_ne 𝔭 hℓ).mpr hℓp) Q hσ, map_natCast]
  obtain ⟨ω₁_F, hω₁_F⟩ := exists_twisted_char_of_frob_mod_one hp_dvd_M χ_cyc hcont_cyc hcyc_frob r₀
    φ₁ (hcont_eL.comp hcont₁) fun {ℓ} hℓ hℓ_M Q _ _ {σ} hσ ↦ (hfrob_mod_M hℓ hℓ_M Q hσ).1
  obtain ⟨ω₂_F, hω₂_F⟩ := exists_twisted_char_of_frob_mod_one hp_dvd_M χ_cyc hcont_cyc hcyc_frob (k
    - 1 - r₀) φ₂ (hcont_eL.comp hcont₂) fun {ℓ} hℓ hℓ_M Q _ _ {σ} hσ ↦ (hfrob_mod_M hℓ hℓ_M Q hσ).2
  obtain ⟨ω₁, ω₂, hlift_eq⟩ := exists_dirichletCharacter_complex_lift ιK_F ω₁_F ω₂_F
  refine ⟨M, inferInstance, r₀, ω₁, ω₂, hM_ge2, hr₀_le, fun ℓ hℓ hℓM ↦ ?_⟩
  obtain ⟨Q, _, _, σ, hσ⟩ := AlgebraicClosure.exists_prime_and_isArithFrobAt_ratPrime hℓ
  obtain ⟨hsum_ℓ, _⟩ := hfrob_F hℓ (fun hd ↦ hℓM (dvd_trans hd hN_dvd_M)) (fun heq ↦ hℓM (heq ▸
    hp_dvd_M)) Q hσ
  let u_ℓ : (ZMod M)ˣ := ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓM)
  have heq_F : ιK_F (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : CoefficientField f) = (ω₁_F
    u_ℓ : F) * ((ℓ ^ r₀ : ℕ) : F) + (ω₂_F u_ℓ : F) * ((ℓ ^ (k - 1 - r₀) : ℕ) : F) := by
    rw [← hsum_ℓ, hω₁_F hℓ hℓM Q hσ, hω₂_F hℓ hℓM Q hσ, Nat.cast_pow (α := F) ℓ r₀, Nat.cast_pow (α
      := F) ℓ (k - 1 - r₀)]
  have hC : ((Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : CoefficientField f) : ℂ) = ω₁ u_ℓ *
    ((ℓ ^ r₀ : ℕ) : ℂ) + ω₂ u_ℓ * ((ℓ ^ (k - 1 - r₀) : ℕ) : ℂ) := hlift_eq
    (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : CoefficientField f) u_ℓ (ℓ ^ r₀) (ℓ ^ (k - 1
    - r₀)) heq_F
  rw [Matrix.GeneralLinearGroup.coe_newformCoeffInt, Nat.cast_pow (α := ℂ) ℓ r₀, Nat.cast_pow (α :=
    ℂ) ℓ (k - 1 - r₀)] at hC
  simpa [u_ℓ, ZMod.coe_unitOfCoprime] using hC
private theorem norm_sq_qExpansion_coeff_eq {N : ℕ} [NeZero N] {k : ℕ} (f : HeckeRing.GL2.Newform N
    (k : ℤ)) {n : ℕ} (hn : 0 < (n : ℝ)) : ‖(UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff n‖ ^ 2 =
    ‖f.symmPowerCoeff 1 n‖ ^ 2 * (n : ℝ) ^ ((k : ℝ) - 1) := by
  rw [ModularSymbols.RankinEdge.CuspBridge.qExpansion_coeff_eq_symmPowerCoeff_one_mul f n,
    Int.cast_natCast, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hn.le _),
    mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (((k : ℝ) - 1) / 2)) 2, ← Real.rpow_mul hn.le]
  congr 2
  push_cast
  ring
/-- **Cuspidal Parseval–Hecke Rankin–Selberg Second-Moment `O((σ - 1)⁻¹)` Bound**: for every
cuspidal newform `f : HeckeRing.GL2.Newform N (k : ℤ)`, there exists `C > 0` such that on `1 < σ ≤
2` the second-moment series `∑_n ‖f.symmPowerCoeff 1 n‖ ^ 2 * n ^ (-σ)` is summable and bounded by
`C / (σ - 1)`. -/
theorem exists_second_moment_rankin_selberg_upper_bound {N : ℕ} [NeZero N] {k : ℕ} (f :
    HeckeRing.GL2.Newform N (k : ℤ)) : ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 → Summable (fun n : ℕ
    ↦ ‖f.symmPowerCoeff 1 n‖ ^ 2 * (n : ℝ) ^ (-σ)) ∧ (∑' n : ℕ, ‖f.symmPowerCoeff 1 n‖ ^ 2 * (n : ℝ)
    ^ (-σ)) ≤ C / (σ - 1) := by
  obtain ⟨C₀, hC₀⟩ :=
    CuspFormClass.exists_sum_range_norm_sq_qExpansion_coeff_le_of_mem_strictPeriods f.toCuspForm
    zero_lt_one (one_mem_strictPeriods_Gamma1_map N)
  let C_blk : ℝ := max C₀ 1 * (2 : ℝ) ^ k
  refine ⟨4 * C_blk, by positivity, fun σ hσ1 hσ2 ↦ ?_⟩
  let g : ℕ → ℝ := fun n ↦ ‖f.symmPowerCoeff 1 n‖ ^ 2 * (n : ℝ) ^ (-σ)
  have hg_nn : ∀ n, 0 ≤ g n := fun _ ↦ by positivity
  set r : ℝ := (2 : ℝ) ^ (1 - σ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos zero_lt_two _
  have hblock : ∀ m : ℕ, ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), g n ≤ C_blk * r ^ m := fun m ↦ by
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hterm : ∀ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), g n ≤ ‖(UpperHalfPlane.qExpansion 1
      f.toCuspForm).coeff n‖ ^ 2 * ((((2 : ℝ) ^ m) ^ k)⁻¹ * r ^ m) := fun n hn ↦ by
      have hn_real : (2 : ℝ) ^ m ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := h2m_pos.trans_le hn_real
      have hsplit : g n = ‖(UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff n‖ ^ 2 * (((n : ℝ) ^
        k)⁻¹ * (n : ℝ) ^ (1 - σ)) := by
        dsimp only [g]
        rw [norm_sq_qExpansion_coeff_eq f hn_pos, mul_assoc, ← Real.rpow_natCast (n : ℝ) k, ←
          Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        congr 2
        ring
      have hσ_rpow : (n : ℝ) ^ (1 - σ) ≤ r ^ m := by
        refine (Real.rpow_le_rpow_of_nonpos h2m_pos hn_real (by linarith)).trans_eq ?_
        dsimp only [r]
        rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul zero_le_two, mul_comm (m : ℝ),
          Real.rpow_mul zero_le_two, Real.rpow_natCast]
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (inv_anti₀ (pow_pos h2m_pos k) (pow_le_pow_left₀ h2m_pos.le hn_real k))
          hσ_rpow (by positivity) (by positivity)) (sq_nonneg _)
    have hsum_q : ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), ‖(UpperHalfPlane.qExpansion 1
      f.toCuspForm).coeff n‖ ^ 2 ≤ max C₀ 1 * (((2 : ℝ) ^ m * 2) ^ k) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp
      hn).2) (fun _ _ _ ↦ sq_nonneg _)).trans
        ((hC₀ (2 ^ (m + 1))).trans (by
          rw [pow_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          exact mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (by positivity)))
    calc ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), g n ≤
          (∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), ‖(UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff
            n‖ ^ 2) * ((((2 : ℝ) ^ m) ^ k)⁻¹ * r ^ m) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum hterm
      _ ≤ (max C₀ 1 * (((2 : ℝ) ^ m * 2) ^ k)) * ((((2 : ℝ) ^ m) ^ k)⁻¹ * r ^ m) :=
          mul_le_mul_of_nonneg_right hsum_q (by positivity)
      _ = C_blk * r ^ m := by
          dsimp only [C_blk]
          rw [mul_pow, show max C₀ 1 * (((2 : ℝ) ^ m) ^ k * 2 ^ k) *
              ((((2 : ℝ) ^ m) ^ k)⁻¹ * r ^ m) =
            max C₀ 1 * 2 ^ k * ((((2 : ℝ) ^ m) ^ k * (((2 : ℝ) ^ m) ^ k)⁻¹) * r ^ m) by ring,
            mul_inv_cancel₀ (pow_ne_zero k h2m_pos.ne'), one_mul]
  have hdyad : ∀ B : ℕ, ∑ n ∈ Finset.Ico 1 (2 ^ B), g n ≤ ∑ m ∈ Finset.range B, C_blk * r ^ m := fun
    B ↦ by
    induction B with
    | zero => simp
    | succ B ih =>
      rw [← Finset.sum_Ico_consecutive g (Nat.one_le_pow B 2 (by omega))
          (Nat.pow_le_pow_right (by omega) (Nat.le_succ B)), Finset.sum_range_succ]
      exact add_le_add ih (hblock B)
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.add_one_le_exp (-Real.log 2)
    rw [Real.exp_neg, Real.exp_log zero_lt_two] at h
    linarith
  have hr_ge : (1 / 2 : ℝ) ≤ r := (by norm_num : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ)).trans_le
    (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
  have h1_sub_r : (σ - 1) / 4 ≤ 1 - r := by
    have hmul1 : r * Real.exp ((σ - 1) * Real.log 2) = 1 := by
      dsimp only [r]
      rw [Real.rpow_def_of_pos zero_lt_two, ← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    have h1 : r * (1 + (σ - 1) / 2) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by nlinarith [Real.add_one_le_exp ((σ - 1) * Real.log 2)])
        hr_pos.le).trans_eq hmul1
    nlinarith
  have h1r_pos : 0 < 1 - r := lt_of_lt_of_le (div_pos (by linarith) (by norm_num)) h1_sub_r
  have hfin_bound : ∀ S : Finset ℕ, ∑ n ∈ S, g n ≤ (4 * C_blk) / (σ - 1) := fun S ↦ by
    let B : ℕ := S.sup id + 1
    have hg0 : g 0 = 0 := by simp [g, f.symmPowerCoeff_zero 1]
    have hsub : S.erase 0 ⊆ Finset.Ico 1 (2 ^ B) := fun n hn ↦ by
      obtain ⟨hn0, hnS⟩ := Finset.mem_erase.mp hn
      exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hn0, (Nat.lt_succ_of_le (Finset.le_sup (f := id)
        hnS)).trans Nat.lt_two_pow_self⟩
    have hgeom_B : ∑ m ∈ Finset.range B, r ^ m ≤ 4 / (σ - 1) := by
      have hmul1 : (∑ m ∈ Finset.range B, r ^ m) * (1 - r) ≤ 1 := by
        linarith [geom_sum_mul r B, pow_nonneg hr_pos.le B]
      calc ∑ m ∈ Finset.range B, r ^ m ≤ 1 / (1 - r) := (le_div_iff₀ h1r_pos).mpr hmul1
        _ ≤ 1 / ((σ - 1) / 4) :=
            one_div_le_one_div_of_le (div_pos (by linarith) (by norm_num)) h1_sub_r
        _ = 4 / (σ - 1) := by field_simp [(sub_pos.mpr hσ1).ne']
    have hS_er : ∑ n ∈ S, g n ≤ ∑ n ∈ S.erase 0, g n := by
      by_cases h0 : 0 ∈ S
      · rw [← Finset.add_sum_erase S g h0, hg0, zero_add]
      · exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ Finset.mem_erase.mpr ⟨fun hx0 ↦ h0
          (hx0 ▸ hx), hx⟩) fun n _ _ ↦ hg_nn n
    calc ∑ n ∈ S, g n ≤ ∑ n ∈ S.erase 0, g n := hS_er
      _ ≤ ∑ n ∈ Finset.Ico 1 (2 ^ B), g n := Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦
        hg_nn n
      _ ≤ ∑ m ∈ Finset.range B, C_blk * r ^ m := hdyad B
      _ = C_blk * ∑ m ∈ Finset.range B, r ^ m := (Finset.mul_sum _ _ _).symm
      _ ≤ C_blk * (4 / (σ - 1)) := mul_le_mul_of_nonneg_left hgeom_B (by positivity)
      _ = (4 * C_blk) / (σ - 1) := by ring
  have hsum_f : Summable g := summable_of_sum_le hg_nn hfin_bound
  exact ⟨hsum_f, hsum_f.tsum_le_of_sum_le hfin_bound⟩
private theorem exp_sub_sq_le_one_add {u : ℝ} (hu : 0 ≤ u) : Real.exp (u - u ^ 2) ≤ 1 + u := by
  have hpos : 0 < 1 + u := by linarith
  have h1 : 1 ≤ (1 + u) * Real.exp (-(u / (1 + u))) := by
    have hexp := Real.add_one_le_exp (-(u / (1 + u)))
    have halg : (1 + u) * (-(u / (1 + u)) + 1) = 1 := by
      field_simp [hpos.ne']
      ring
    nlinarith
  have h2 : Real.exp (u / (1 + u)) ≤ 1 + u := by
    rwa [← mul_le_mul_iff_left₀ (Real.exp_pos (-(u / (1 + u)))), ← Real.exp_add, add_neg_cancel,
      Real.exp_zero]
  exact (Real.exp_le_exp.mpr ((le_div_iff₀ hpos).mpr (by nlinarith [pow_nonneg hu 3]))).trans h2
private theorem prod_one_add_prime_le_tsum {g : ℕ → ℝ} (hg_nn : ∀ n, 0 ≤ g n) (hg1 : g 1 = 1)
    (hg_mul : ∀ {x y : ℕ}, x.Coprime y → g (x * y) = g x * g y) (hsum : Summable g) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) : ∏ p ∈ S, (1 + g p) ≤ ∑' n : ℕ, g n := by
  have hprod_le : ∏ p ∈ S, (1 + g p) ≤ ∏ p ∈ S with p.Prime, ∑' e : ℕ, g (p ^ e) := by
    rw [Finset.filter_true_of_mem hS]
    refine Finset.prod_le_prod₀ (fun p _ ↦ by linarith [hg_nn p]) fun p hpS ↦ ?_
    have hsum_p : Summable (fun e : ℕ ↦ g (p ^ e)) := hsum.comp_injective (Nat.pow_right_injective
      (hS p hpS).one_lt)
    rw [show 1 + g p = ∑ e ∈ ({0, 1} : Finset ℕ), g (p ^ e) by simp [hg1]]
    exact hsum_p.sum_le_tsum {0, 1} fun e _ ↦ hg_nn (p ^ e)
  rw [EulerProduct.prod_filter_prime_tsum_eq_tsum_factoredNumbers hg1 hg_mul hsum.norm S]
    at hprod_le
  exact hprod_le.trans ((hsum.comp_injective Subtype.val_injective).tsum_le_of_sum_le fun T ↦
    (Finset.sum_map T ⟨Subtype.val, Subtype.val_injective⟩ g).symm.trans_le (hsum.sum_le_tsum _ fun
    n _ ↦ hg_nn n))
private theorem not_exists_dirichlet_twist_qExpansion_prime {N : ℕ} [NeZero N] {k : ℕ} (f :
    HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) {M r₀ : ℕ} [NeZero M] (ω₁ ω₂ : DirichletCharacter
    ℂ M) (hcoeff : ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ M → (UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff ℓ
    = ω₁ ℓ * (ℓ : ℂ) ^ r₀ + ω₂ ℓ * (ℓ : ℂ) ^ (k - 1 - r₀)) : False := by
  obtain ⟨C_RS, hC_RS_pos, hRS⟩ := exists_second_moment_rankin_selberg_upper_bound f
  set R : ℕ := max r₀ (k - 1 - r₀)
  by_cases hunbal : k ≤ 2 * R
  · obtain ⟨hsum32, _⟩ := hRS (3 / 2) (by norm_num) (by norm_num)
    refine ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div (isUnit_one : IsUnit
      (1 : ZMod M)) ((hsum32.mul_left 2).of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_))
    · by_cases hp : n.Prime
      · simp only [hp, ↓reduceIte]
        exact div_nonneg (ArithmeticFunction.vonMangoldt.residueClass_nonneg _ n) n.cast_nonneg
      · simp [hp]
    · by_cases hp : n.Prime
      · by_cases hn1 : (n : ZMod M) = 1
        · have hnM : ¬ n ∣ M := fun hd ↦ hp.not_dvd_one
            ((((ZMod.natCast_eq_natCast_iff n 1 M).mp (by simpa using hn1)).dvd_iff hd).mp dvd_rfl)
          have ha_n : (n : ℝ) ^ R ≤ ‖(UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff n‖ := by
            have hval : ‖(UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff n‖ = (n : ℝ) ^ r₀ + (n :
              ℝ) ^ (k - 1 - r₀) := by
              rw [hcoeff n hp hnM, hn1, map_one, map_one, one_mul, one_mul, ← Nat.cast_pow, ←
                Nat.cast_pow, ← Nat.cast_add, Complex.norm_natCast, Nat.cast_add, Nat.cast_pow,
                Nat.cast_pow]
            rw [hval]
            rcases max_choice r₀ (k - 1 - r₀) with hmax | hmax
            · rw [show R = max r₀ (k - 1 - r₀) from rfl, hmax]
              linarith [show (0 : ℝ) ≤ (n : ℝ) ^ (k - 1 - r₀) by positivity]
            · rw [show R = max r₀ (k - 1 - r₀) from rfl, hmax]
              linarith [show (0 : ℝ) ≤ (n : ℝ) ^ r₀ by positivity]
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hp.pos
          have hsym_sq : (n : ℝ) ≤ ‖f.symmPowerCoeff 1 n‖ ^ 2 := by
            have ha_sq := pow_le_pow_left₀ (by positivity) ha_n 2
            rw [norm_sq_qExpansion_coeff_eq f hn_pos, ← pow_mul, ← Real.rpow_natCast (n : ℝ) (R *
              2)] at ha_sq
            have hmul_le := mul_le_mul_of_nonneg_right ha_sq (Real.rpow_nonneg hn_pos.le (1 - (k :
              ℝ)))
            rw [← Real.rpow_add hn_pos, mul_assoc, ← Real.rpow_add hn_pos, show (k : ℝ) - 1 + (1 -
              (k : ℝ)) = 0 by ring, Real.rpow_zero, mul_one] at hmul_le
            have hexp_le : (n : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) ^ (((R * 2 : ℕ) : ℝ) + (1 - (k : ℝ))) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.pos) (by
                have hkR : (k : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast hunbal
                push_cast
                linarith)
            rw [Real.rpow_one] at hexp_le
            exact hexp_le.trans hmul_le
          have hlog_le : Real.log n ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
            linarith [Real.log_le_rpow_div n.cast_nonneg (by norm_num : (0 : ℝ) < 1 / 2)]
          simp only [hp, ↓reduceIte, show ArithmeticFunction.vonMangoldt.residueClass
            (1 : ZMod M) n = Real.log n by simp [ArithmeticFunction.vonMangoldt.residueClass,
              Set.indicator, hn1, ArithmeticFunction.vonMangoldt_apply_prime hp]]
          calc Real.log n / (n : ℝ) ≤ (2 * (n : ℝ) ^ (1 / 2 : ℝ)) * (n : ℝ) ^ (-1 : ℝ) := by
                rw [Real.rpow_neg_one, ← div_eq_mul_inv]
                exact div_le_div_of_nonneg_right hlog_le hn_pos.le
            _ = 2 * ((n : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
                have h1 : (n : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) =
                    (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
                rw [mul_assoc, h1, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
                norm_num
            _ ≤ 2 * (‖f.symmPowerCoeff 1 n‖ ^ 2 * (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsym_sq (Real.rpow_nonneg
              hn_pos.le _)) zero_le_two
        · simp only [hp, ↓reduceIte, show ArithmeticFunction.vonMangoldt.residueClass
            (1 : ZMod M) n = 0 by simp [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator,
              hn1], zero_div]
          positivity
      · simp only [hp, ↓reduceIte, zero_div]
        positivity
  · push Not at hunbal
    have hk_eq : k - 1 = 2 * r₀ := by
      have h1 : r₀ ≤ R := le_max_left _ _
      have h2 : k - 1 - r₀ ≤ R := le_max_right _ _
      omega
    let χ : DirichletCharacter ℂ M := ω₁ * star ω₂
    have hsym_prime : ∀ {ℓ : ℕ}, ℓ.Prime → ¬ ℓ ∣ M → ‖f.symmPowerCoeff 1 ℓ‖ ^ 2 = 2 + 2 * (χ ℓ).re
      := fun {ℓ} hℓ hℓM ↦ by
      have hshift : ((k : ℝ) - 1) / 2 = (r₀ : ℝ) := by
        rw [show (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub (by omega)]
          simp, hk_eq]
        push_cast
        ring
      have hq := ModularSymbols.RankinEdge.CuspBridge.qExpansion_coeff_eq_symmPowerCoeff_one_mul f ℓ
      rw [Int.cast_natCast, hshift, Real.rpow_natCast, Complex.ofReal_pow, Complex.ofReal_natCast,
        hcoeff ℓ hℓ hℓM, show k - 1 - r₀ = r₀ by omega, ← add_mul] at hq
      have hsym_eq : f.symmPowerCoeff 1 ℓ = ω₁ ℓ + ω₂ ℓ := mul_right_cancel₀ (pow_ne_zero r₀
        (Nat.cast_ne_zero.mpr hℓ.ne_zero)) hq.symm
      have hnorm1 : ∀ ψ : DirichletCharacter ℂ M, ‖ψ ℓ‖ = 1 := fun ψ ↦ by
        have hpow : (ψ ℓ) ^ Fintype.card (ZMod M)ˣ = 1 := by
          rw [← ZMod.coe_unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓM), ← map_pow, ←
            Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp
          (by rw [← norm_pow, hpow, norm_one])
      rw [hsym_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq, hnorm1 ω₁, hnorm1 ω₂]
      linarith [show (χ ℓ).re = (ω₁ ℓ * starRingEnd ℂ (ω₂ ℓ)).re from rfl]
    let w_tail : ℕ → ℝ := fun n ↦ ((if n.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt n) /
      (n : ℝ)) / Real.log 2
    have hw_tail_sum : Summable w_tail :=
      ((ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)).congr
        fun n ↦ by
          simp only [ArithmeticFunction.vonMangoldt.residueClass,
            Set.indicator_of_mem (show n ∈ {k : ℕ | (k : ZMod 1) = 0} from
              Subsingleton.elim (n : ZMod 1) 0)]).div_const (Real.log 2)
    set C_tail : ℝ := ∑' n : ℕ, w_tail n
    have hp_sum_of : ∀ (ψ : DirichletCharacter ℂ M) {σ : ℝ}, 1 < σ → Summable (fun n : ℕ ↦ if
      n.Prime then (ψ n).re * (n : ℝ) ^ (-σ) else 0) := fun ψ {σ} hσ1 ↦ by
        refine Summable.of_norm_bounded
          (ψ.LSeriesSummable_eulerLogCoeff (s := (σ : ℂ)) (by simpa using hσ1)).norm fun n ↦ ?_
        split_ifs with hp
        · have hrpow_pos : 0 < (n : ℝ) ^ σ := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) σ
          rw [LSeries.norm_term_eq]
          simp only [hp.ne_zero, ↓reduceIte, ψ.eulerLogCoeff_prime hp, Complex.ofReal_re,
            Real.norm_eq_abs, div_eq_mul_inv, Real.rpow_neg n.cast_nonneg, abs_mul, abs_inv,
            abs_of_pos hrpow_pos]
          exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (inv_nonneg.mpr hrpow_pos.le)
        · simp
    have heuler_diff : ∀ (ψ : DirichletCharacter ℂ M) {σ : ℝ}, 1 < σ → (LSeries ψ.eulerLogCoeff (σ :
      ℂ)).re - (∑' n : ℕ, if n.Prime then (ψ n).re * (n : ℝ) ^ (-σ) else 0) ≤ C_tail := fun ψ {σ}
      hσ1 ↦ by
        have hls_sum := ψ.LSeriesSummable_eulerLogCoeff (s := (σ : ℂ)) (by simpa using hσ1)
        have hre_sum : Summable (fun n : ℕ ↦ (LSeries.term ψ.eulerLogCoeff (σ : ℂ) n).re) :=
          Complex.reCLM.summable hls_sum
        have hp_sum := hp_sum_of ψ hσ1
        rw [LSeries, Complex.re_tsum hls_sum, ← hre_sum.tsum_sub hp_sum]
        refine (hre_sum.sub hp_sum).tsum_le_tsum (fun n ↦ ?_) hw_tail_sum
        by_cases hp : n.Prime
        · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hp.pos
          simp only [hp, ↓reduceIte, LSeries.term_of_ne_zero hp.ne_zero, ψ.eulerLogCoeff_prime hp,
            w_tail, zero_div]
          rw [div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_neg, ←
            Complex.ofReal_cpow hn_pos.le, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, sub_zero, sub_self]
        · simp only [hp, ↓reduceIte, sub_zero, w_tail]
          by_cases hpp : IsPrimePow n
          · have hn2 : 1 < n := hpp.one_lt
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
            have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
            have hlog_n : Real.log 2 ≤ Real.log n :=
              Real.log_le_log zero_lt_two (by exact_mod_cast hn2)
            refine (Complex.re_le_norm _).trans ?_
            rw [LSeries.norm_term_eq]
            simp only [hpp.ne_zero, ↓reduceIte, Complex.ofReal_re,
              DirichletCharacter.eulerLogCoeff_apply, norm_div, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Real.norm_of_nonneg
              (hlog2.trans_le hlog_n).le]
            calc ‖ψ n‖ * ArithmeticFunction.vonMangoldt n / Real.log n / (n : ℝ) ^ σ ≤
                  1 * ArithmeticFunction.vonMangoldt n / Real.log 2 / (n : ℝ) ^ (1 : ℝ) :=
                  div_le_div₀ (by positivity)
                    (div_le_div₀ (by positivity)
                      (mul_le_mul_of_nonneg_right (ψ.norm_le_one n)
                        ArithmeticFunction.vonMangoldt_nonneg) hlog2 hlog_n)
                    (Real.rpow_pos_of_pos hn_pos 1)
                    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn2.le) hσ1.le)
              _ = ArithmeticFunction.vonMangoldt n / (n : ℝ) / Real.log 2 := by
                  rw [one_mul, Real.rpow_one, div_right_comm]
          · by_cases hn0 : n = 0
            · simp [hn0]
            · simp [LSeries.term_of_ne_zero hn0, ψ.eulerLogCoeff_eq_zero_of_not_isPrimePow hpp,
                ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
    have h_ineq_σ : ∀ {σ : ℝ}, 1 < σ → σ ≤ 2 → ‖(1 : DirichletCharacter ℂ M).LFunction (σ : ℂ)‖ ^ 2
      * ‖χ.LFunction (σ : ℂ)‖ ^ 2 ≤ Real.exp (4 * C_tail + 32) * (C_RS / (σ - 1)) := fun {σ} hσ1 hσ2
      ↦ by
      obtain ⟨hsum_g, htsum_g⟩ := hRS σ hσ1 hσ2
      let g : ℕ → ℝ := fun n ↦ ‖f.symmPowerCoeff 1 n‖ ^ 2 * (n : ℝ) ^ (-σ)
      have hg_nn : ∀ n, 0 ≤ g n := fun _ ↦ by positivity
      have hg_mul : ∀ {x y : ℕ}, x.Coprime y → g (x * y) = g x * g y := fun {x y} hcop ↦ by
        dsimp only [g]
        rw [f.symmPowerCoeff_mul 1 hcop, norm_mul, mul_pow, Nat.cast_mul, Real.mul_rpow
          x.cast_nonneg y.cast_nonneg]
        ring
      have hprod_B : ∀ B : ℕ, Real.exp ((∑ ℓ ∈ (Finset.range B).filter (fun ℓ ↦ ℓ.Prime ∧ ¬ ℓ ∣ M),
        g ℓ) - 32) ≤ C_RS / (σ - 1) := fun B ↦ by
        let S_B := (Finset.range B).filter (fun ℓ ↦ ℓ.Prime ∧ ¬ ℓ ∣ M)
        have hsq_le : ∑ ℓ ∈ S_B, g ℓ ^ 2 ≤ 32 := by
          have hg_le4 : ∀ ℓ ∈ S_B, g ℓ ^ 2 ≤ 16 * (ℓ : ℝ) ^ (-2 : ℝ) := fun ℓ hℓS ↦ by
            obtain ⟨_, hℓp, hℓM⟩ := Finset.mem_filter.mp hℓS
            have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓp.pos
            have hsym_4 : ‖f.symmPowerCoeff 1 ℓ‖ ^ 2 ≤ 4 := by
              rw [hsym_prime hℓp hℓM]
              linarith [(Complex.re_le_norm _).trans (χ.norm_le_one ℓ)]
            calc g ℓ ^ 2 ≤ (4 * (ℓ : ℝ) ^ (-1 : ℝ)) ^ 2 :=
                  pow_le_pow_left₀ (hg_nn ℓ) (mul_le_mul hsym_4 (Real.rpow_le_rpow_of_exponent_le
                    (by exact_mod_cast hℓp.pos) (by linarith)) (by positivity) zero_le_four) 2
              _ = 16 * (ℓ : ℝ) ^ (-2 : ℝ) := by
                  rw [mul_pow, ← Real.rpow_natCast ((ℓ : ℝ) ^ (-1 : ℝ)) 2, ← Real.rpow_mul
                    hℓ_pos.le]
                  norm_num
          have hzeta2 := hasSum_nat_rpow_neg_riemannZeta_re (s := 2) one_lt_two
          calc ∑ ℓ ∈ S_B, g ℓ ^ 2 ≤ ∑ ℓ ∈ S_B, 16 * (ℓ : ℝ) ^ (-2 : ℝ) := Finset.sum_le_sum hg_le4
            _ ≤ ∑' n : ℕ, 16 * (n : ℝ) ^ (-2 : ℝ) :=
              (hzeta2.summable.mul_left 16).sum_le_tsum S_B fun _ _ ↦ by positivity
            _ = 16 * (riemannZeta 2).re := by
              rw [tsum_mul_left, hzeta2.tsum_eq]
              norm_num
            _ ≤ 32 := by linarith [riemannZeta_re_le_two (s := 2) (by norm_num)]
        calc Real.exp ((∑ ℓ ∈ S_B, g ℓ) - 32) ≤ Real.exp (∑ ℓ ∈ S_B, (g ℓ - g ℓ ^ 2)) := by
              rw [Finset.sum_sub_distrib]
              exact Real.exp_le_exp.mpr (by linarith)
          _ = ∏ ℓ ∈ S_B, Real.exp (g ℓ - g ℓ ^ 2) := Real.exp_sum S_B _
          _ ≤ ∏ ℓ ∈ S_B, (1 + g ℓ) := Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun ℓ _ ↦
            exp_sub_sq_le_one_add (hg_nn ℓ)
          _ ≤ C_RS / (σ - 1) :=
              (prod_one_add_prime_le_tsum hg_nn (by simp [g, f.symmPowerCoeff_one 1]) hg_mul hsum_g
                S_B fun _ h ↦ (Finset.mem_filter.mp h).2.1).trans htsum_g
      have htsum_good : Real.exp ((∑' n : ℕ, if n.Prime ∧ ¬ n ∣ M then g n else 0) - 32) ≤ C_RS / (σ
        - 1) := by
        have hsum_ind : Summable (fun n : ℕ ↦ if n.Prime ∧ ¬ n ∣ M then g n else 0) :=
          hsum_g.of_nonneg_of_le (fun n ↦ ite_nonneg (hg_nn n) le_rfl) fun n ↦ by
            split_ifs
            · exact le_rfl
            · exact hg_nn n
        exact le_of_tendsto ((Real.continuous_exp.tendsto _).comp (Tendsto.sub_const
          (by simpa [Finset.sum_filter] using hsum_ind.hasSum.tendsto_sum_nat) 32))
          (Eventually.of_forall hprod_B)
      have hgood_eq : ∀ n : ℕ, (if n.Prime ∧ ¬ n ∣ M then g n else 0) = 2 * (if n.Prime then ((1 :
        DirichletCharacter ℂ M) n).re * (n : ℝ) ^ (-σ) else 0) + 2 * (if n.Prime then (χ n).re * (n
        : ℝ) ^ (-σ) else 0) := fun n ↦ by
        by_cases hp : n.Prime
        · by_cases hnM : ¬ n ∣ M
          · have hu : IsUnit (n : ZMod M) := (ZMod.isUnit_iff_coprime n M).mpr
              (hp.coprime_iff_not_dvd.mpr hnM)
            rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hp, hnM⟩), ite_eq_left_iff.mpr fun h ↦
              False.elim (h hp), ite_eq_left_iff.mpr fun h ↦ False.elim (h hp), MulChar.one_apply
              hu, Complex.one_re]
            dsimp only [g]
            rw [hsym_prime hp hnM]
            ring
          · push Not at hnM
            have hnu : ¬ IsUnit (n : ZMod M) := mt (ZMod.isUnit_iff_coprime n M).mp (mt
              hp.coprime_iff_not_dvd.mp (not_not.mpr hnM))
            simp [hp, hnM, MulChar.map_nonunit _ hnu]
        · simp [hp]
      have htsum_split : (∑' n : ℕ, if n.Prime ∧ ¬ n ∣ M then g n else 0) = 2 * (∑' n : ℕ, if
        n.Prime then ((1 : DirichletCharacter ℂ M) n).re * (n : ℝ) ^ (-σ) else 0) + 2 * (∑' n : ℕ,
        if n.Prime then (χ n).re * (n : ℝ) ^ (-σ) else 0) := by
        simp_rw [hgood_eq]
        rw [((hp_sum_of (1 : DirichletCharacter ℂ M) hσ1).mul_left 2).tsum_add ((hp_sum_of χ
          hσ1).mul_left 2), tsum_mul_left, tsum_mul_left]
      have hexp_L : ∀ ψ : DirichletCharacter ℂ M, ‖ψ.LFunction (σ : ℂ)‖ ^ 2 = Real.exp (2 * (LSeries
        ψ.eulerLogCoeff (σ : ℂ)).re) := fun ψ ↦ by
          rw [← ψ.exp_LSeries_eulerLogCoeff (s := (σ : ℂ)) (by simpa using hσ1),
            Complex.norm_exp, ← Real.exp_nat_mul]
          norm_cast
      rw [hexp_L (1 : DirichletCharacter ℂ M), hexp_L χ, ← Real.exp_add]
      calc Real.exp (2 * (LSeries (1 : DirichletCharacter ℂ M).eulerLogCoeff (σ : ℂ)).re +
              2 * (LSeries χ.eulerLogCoeff (σ : ℂ)).re) ≤
            Real.exp ((4 * C_tail + 32) + ((∑' n : ℕ, if n.Prime ∧ ¬ n ∣ M then g n else 0) - 32))
              :=
            Real.exp_le_exp.mpr (by
              linarith [heuler_diff (1 : DirichletCharacter ℂ M) hσ1, heuler_diff χ hσ1,
                htsum_split])
        _ = Real.exp (4 * C_tail + 32) * Real.exp ((∑' n : ℕ, if n.Prime ∧ ¬ n ∣ M then g n else 0)
          - 32) := Real.exp_add _ _
        _ ≤ Real.exp (4 * C_tail + 32) * (C_RS / (σ - 1)) := mul_le_mul_of_nonneg_left htsum_good
          (Real.exp_pos _).le
    let R_triv : ℂ := ∏ q ∈ M.primeFactors, (1 - (q : ℂ)⁻¹)
    have hR_triv_ne : R_triv ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq h0 ↦
      (Nat.prime_of_mem_primeFactors hq).ne_one (Nat.cast_injective (R := ℂ) ((inv_eq_one.mp
      (sub_eq_zero.mp h0).symm).trans Nat.cast_one.symm))
    have htriv_tend : Tendsto (fun σ : ℝ ↦ (σ - 1) * ‖(1 : DirichletCharacter ℂ M).LFunction (σ :
      ℂ)‖) (𝓝[>] 1) (𝓝 ‖R_triv‖) := by
      have hofR : Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨tendsto_nhdsWithin_of_tendsto_nhds
              (by simpa using Complex.continuous_ofReal.tendsto (1 : ℝ)),
            Filter.eventually_of_mem self_mem_nhdsWithin fun σ (hσ : 1 < σ) ↦
              Complex.ofReal_ne_one.mpr hσ.ne'⟩
      refine ((DirichletCharacter.LFunctionTrivChar_residue_one (N := M)).comp hofR).norm.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
      dsimp only [Function.comp_apply, DirichletCharacter.LFunctionTrivChar]
      rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    have htriv_ev : ∀ᶠ σ : ℝ in 𝓝[>] 1, (‖R_triv‖ / 2) ^ 2 ≤ (σ - 1) ^ 2 * ‖(1 : DirichletCharacter
      ℂ M).LFunction (σ : ℂ)‖ ^ 2 := by
      filter_upwards [htriv_tend.eventually
        (Ioi_mem_nhds (half_lt_self (norm_pos_iff.mpr hR_triv_ne)))] with σ hσ
      simpa only [mul_pow] using pow_le_pow_left₀ (half_pos (norm_pos_iff.mpr hR_triv_ne)).le
        (le_of_lt hσ) 2
    obtain ⟨c_χ, hc_χ_pos, hχ_ev_bd⟩ : ∃ c_χ : ℝ, 0 < c_χ ∧ ∀ᶠ σ : ℝ in 𝓝[>] 1, c_χ ≤ ‖χ.LFunction
      (σ : ℂ)‖ ^ 2 := by
      by_cases hχ1 : χ = 1
      · refine ⟨(‖R_triv‖ / 2) ^ 2, by positivity, ?_⟩
        filter_upwards [htriv_ev, Ioo_mem_nhdsGT one_lt_two] with σ hσ ⟨hσ1, hσ2⟩
        rw [hχ1]
        nlinarith [sq_nonneg ‖(1 : DirichletCharacter ℂ M).LFunction (σ : ℂ)‖, show (σ - 1) ^ 2 ≤ 1
          by nlinarith]
      · have hne0 : χ.LFunction 1 ≠ 0 :=
          DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ1) (by simp)
        have hcont : Continuous fun σ : ℝ ↦ ‖χ.LFunction (σ : ℂ)‖ :=
          ((DirichletCharacter.differentiable_LFunction hχ1).continuous.comp
          Complex.continuous_ofReal).norm
        exact ⟨(‖χ.LFunction 1‖ / 2) ^ 2, by positivity,
          ((tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (1 : ℝ)) (hcont.tendsto 1)).eventually
            (Ioi_mem_nhds (half_lt_self (norm_pos_iff.mpr hne0)))).mono fun _ hσ ↦
            pow_le_pow_left₀ (half_pos (norm_pos_iff.mpr hne0)).le (le_of_lt hσ) 2⟩
    set c_tot : ℝ := (‖R_triv‖ / 2) ^ 2 * c_χ
    have hc_tot_pos : 0 < c_tot := mul_pos (sq_pos_of_pos (half_pos (norm_pos_iff.mpr hR_triv_ne)))
      hc_χ_pos
    have hlin_ev : ∀ᶠ σ : ℝ in 𝓝[>] 1, c_tot ≤ Real.exp (4 * C_tail + 32) * C_RS * (σ - 1) := by
      filter_upwards [htriv_ev, hχ_ev_bd, Ioo_mem_nhdsGT one_lt_two] with σ h1 h2 ⟨hσ1, hσ2⟩
      have hmul_low : c_tot ≤ (σ - 1) ^ 2 * (‖(1 : DirichletCharacter ℂ M).LFunction (σ : ℂ)‖ ^ 2 *
        ‖χ.LFunction (σ : ℂ)‖ ^ 2) :=
        (mul_le_mul h1 h2 hc_χ_pos.le (by positivity)).trans_eq (by ring)
      have hmul_hi := mul_le_mul_of_nonneg_left (h_ineq_σ hσ1 hσ2.le) (sq_nonneg (σ - 1))
      have hcancel : (σ - 1) ^ 2 * (Real.exp (4 * C_tail + 32) * (C_RS / (σ - 1))) =
          Real.exp (4 * C_tail + 32) * C_RS * (σ - 1) := by field_simp [(sub_pos.mpr hσ1).ne']
      linarith
    have hc : Continuous (fun σ : ℝ ↦ Real.exp (4 * C_tail + 32) * C_RS * (σ - 1)) :=
      continuous_const.mul (continuous_id.sub continuous_const)
    exact not_le_of_gt hc_tot_pos (ge_of_tendsto
      (tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto' 1 0 (by ring))) hlin_ev)
/-- **Ribet's Non-Abelian Splitting Theorem**: for any normalized cuspidal
newform `f : HeckeRing.GL2.Newform N (k : ℤ)` of level `N ≥ 1` and weight `k ≥ 2`, any height-one
prime `𝔭` of `𝓞 K_f`, and any finite `ModuleTopology` field extension `L` of `K_{f, 𝔭}`, there do
not exist continuous characters `ψ₁, ψ₂ : Gal(ℚ̄/ℚ) →* Lˣ` unramified outside `N · residuePrime 𝔭`
whose good-prime Frobenius sum and product match `a_ℓ(f)` and `χ_f(ℓ) ℓ^{k - 1}`. -/
theorem not_exists_continuous_characters_matching_newform {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k)
    [NumberField (TauCeti.CoefficientField f)]
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    (L : Type) [Field L]
    [Algebra (𝔭.adicCompletion (TauCeti.CoefficientField f)) L]
    [FiniteDimensional (𝔭.adicCompletion (TauCeti.CoefficientField f)) L]
    [TopologicalSpace L]
    [IsModuleTopology (𝔭.adicCompletion (TauCeti.CoefficientField f)) L]
    (ψ₁ ψ₂ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* Lˣ)
    (hcont₁ : Continuous (fun σ ↦ (ψ₁ σ : L)))
    (hcont₂ : Continuous (fun σ ↦ (ψ₂ σ : L)))
    (hfrob : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N),
      ℓ ≠ residuePrime 𝔭 →
      ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
        [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
        Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ψ₁.ker ∧
        Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ψ₂.ker ∧
        ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
          (ψ₁ σ : L) + (ψ₂ σ : L) =
            algebraMap (𝔭.adicCompletion (TauCeti.CoefficientField f)) L
              (algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ :
                  TauCeti.CoefficientField f)) ∧
          (ψ₁ σ : L) * (ψ₂ σ : L) =
            algebraMap (𝔭.adicCompletion (TauCeti.CoefficientField f)) L
              (algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                (Matrix.GeneralLinearGroup.newformCharInt f
                  (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) :
                  TauCeti.CoefficientField f) *
                (ℓ : 𝔭.adicCompletion (TauCeti.CoefficientField f)) ^ (k - 1))) :
    False := by
  obtain ⟨M, _, r₀, ω₁, ω₂, _, _, hcoeff⟩ := exists_dirichlet_twist_qExpansion_prime f hk 𝔭 L ψ₁ ψ₂
    hcont₁ hcont₂ hfrob
  exact not_exists_dirichlet_twist_qExpansion_prime f hk ω₁ ω₂ hcoeff
end PaperLib.GaloisRepresentation.ModularNewform.RibetNonSplitting
end
