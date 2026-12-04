module

public import PaperLib.NumberTheory.Iwasawa.RelativeNorm
public import PaperLib.NumberTheory.IwasawaTateTwistFitting.AlgebraStructure
public import PaperLib.NumberTheory.IwasawaTateTwistFitting.PseudoNullFree
public import Mathlib.RingTheory.PowerSeries.Evaluation
public import TauCeti.NumberTheory.Padics.PrincipalUnits

import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.PowerSeries.AdicComplete
import TauCeti.RingTheory.PowerSeries.Evaluation
import TauCeti.RingTheory.PowerSeries.Weierstrass.DiscreteValuationRing
import TauCeti.RingTheory.PowerSeries.Weierstrass.HeightOne
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Principal-Unit Tate-Twist Automorphisms and Module Invariants over `O⟦X⟧`

Let $\mathcal{O}$ be a local ring complete for its maximal ideal $\mathfrak{m}_{\mathcal{O}}$ and
$u \in \mathcal{O}^\times$ a principal unit ($u - 1 \in \mathfrak{m}_{\mathcal{O}}$).
Working over $\Lambda = \mathcal{O}\llbracket X \rrbracket$ using standard Lean axioms only:
1. **Tate-twist automorphisms**: `NumberTheory.IwasawaTateTwistFitting.tateTwistAlgHom` and
   `NumberTheory.IwasawaTateTwistFitting.tateTwistAlgEquiv O u hu j : O⟦X⟧ ≃ₐ[O] O⟦X⟧` ($1 + X
   \mapsto u^j(1 + X)$), rigidity
   `NumberTheory.IwasawaTateTwistFitting.tateTwist_algHom_ext`, trivial residue action,
   `constantCoeff` evaluation
   compatibility, and invariance of `muInvariant` and `lambdaInvariant`.
2. **Tate-twist modules**: `NumberTheory.IwasawaTateTwistFitting.TateTwist O u hu j M`,
  functoriality `NumberTheory.IwasawaTateTwistFitting.TateTwist.map`,
   semilinear and linear equivalences, invariance of finite generation, torsion, pseudo-nullity,
   and `NumberTheory.IwasawaTateTwistFitting.PseudoNullFree`, plus `charIdeal_tateTwist`,
   `muInvariant_tateTwist`,
   `tateTwistCharPoly`, `charPoly_tateTwist`, and `lambdaInvariant_tateTwist`.
3. **Witness**: `NumberTheory.IwasawaTateTwistFitting.padicInt_tateTwistAction_witness` for $u = 1 +
  p \in \mathbb{Z}_p^\times$
   and $M = \mathbb{Z}_p\llbracket X \rrbracket / (X^2 + p)$.
-/

public section

open Filter IsLocalRing PowerSeries Submodule
open scoped Pointwise Polynomial PowerSeries Topology

open Iwasawa (omegaSeries omegaPoly coe_omegaPoly monic_omegaPoly
  omegaSeries_eq_one_add_X_pow_sub_one)

namespace NumberTheory.IwasawaTateTwistFitting

/-! ### 1. Principal-Unit Tate-Twist Automorphisms of `O⟦X⟧` -/

section TateTwistAlg

section LocalRingBase

variable (O : Type*) [CommRing O]

/-- The principal-unit substitution parameter `v * (1 + X) - 1 = (v - 1) + v * X` in `O⟦X⟧`. -/
noncomputable def tateTwistSubstParam (v : Oˣ) : O⟦X⟧ :=
  PowerSeries.C ((v : O) - 1) + PowerSeries.C (v : O) * PowerSeries.X

/-- Definitional expansion of `NumberTheory.IwasawaTateTwistFitting.tateTwistSubstParam`. -/
theorem tateTwistSubstParam_def (v : Oˣ) : tateTwistSubstParam O v =
    PowerSeries.C ((v : O) - 1) + PowerSeries.C (v : O) * PowerSeries.X := (rfl)

/-- The constant coefficient of `tateTwistSubstParam O v` is `v - 1`. -/
@[simp, grind =] theorem constantCoeff_tateTwistSubstParam (v : Oˣ) :
    PowerSeries.constantCoeff (tateTwistSubstParam O v) = (v : O) - 1 := by
  simp [tateTwistSubstParam_def]

/-- At `v = 1`, `tateTwistSubstParam O 1` equals `X`. -/
@[simp, grind =] theorem tateTwistSubstParam_one :
    tateTwistSubstParam O 1 = (PowerSeries.X : O⟦X⟧) := by simp [tateTwistSubstParam_def]

/-- Adding `1` to `tateTwistSubstParam O v` yields `C (v : O) * (1 + X)`. -/
@[simp, grind =] theorem one_add_tateTwistSubstParam (v : Oˣ) :
    1 + tateTwistSubstParam O v = PowerSeries.C (v : O) * (1 + PowerSeries.X) := by
  rw [tateTwistSubstParam_def, map_sub, map_one]; ring

variable {O} [IsLocalRing O]

/-- When `v - 1 ∈ maximalIdeal O`, `tateTwistSubstParam O v` lies in `maximalIdeal O⟦X⟧`. -/
theorem tateTwistSubstParam_mem_maximalIdeal {v : Oˣ} (hv : (v : O) - 1 ∈ maximalIdeal O) :
    tateTwistSubstParam O v ∈ maximalIdeal O⟦X⟧ := by
  rw [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff, Ideal.mem_comap,
    constantCoeff_tateTwistSubstParam]; exact hv

/-- Every integer power `u ^ j` of a principal unit `u` (`u - 1 ∈ maximalIdeal O`) is again a
principal unit. -/
theorem principalUnit_zpow_sub_one_mem_maximalIdeal {u : Oˣ} (hu : (u : O) - 1 ∈ maximalIdeal O)
    (j : ℤ) : ((u ^ j : Oˣ) : O) - 1 ∈ maximalIdeal O := by
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_one, sub_eq_zero] at hu ⊢
  have hu1 : Units.map (IsLocalRing.residue O).toMonoidHom u = 1 := Units.ext (by simpa using hu)
  have hval := congrArg Units.val (show Units.map (IsLocalRing.residue O).toMonoidHom (u ^ j) = 1
    by rw [map_zpow, hu1, one_zpow])
  rwa [Units.coe_map, Units.val_one] at hval

private lemma residue_zpow_eq_one {u : Oˣ} (hu : (u : O) - 1 ∈ maximalIdeal O) (k : ℤ) :
    IsLocalRing.residue O ((u ^ k : Oˣ) : O) = 1 := by
  rw [← sub_eq_zero, ← map_one (IsLocalRing.residue O), ← map_sub, IsLocalRing.residue_eq_zero_iff]
  exact principalUnit_zpow_sub_one_mem_maximalIdeal hu k

private lemma algHom_maps_maximalIdeal_of_X_mem {φ : O⟦X⟧ →ₐ[O] O⟦X⟧}
    (hX : φ PowerSeries.X ∈ maximalIdeal O⟦X⟧) {h : O⟦X⟧} (hh : h ∈ maximalIdeal O⟦X⟧) :
    φ h ∈ maximalIdeal O⟦X⟧ := by
  rw [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff, Ideal.mem_comap] at hh
  rw [PowerSeries.eq_X_mul_shift_add_const h, map_add, map_mul, ← PowerSeries.algebraMap_eq,
    AlgHom.commutes, PowerSeries.algebraMap_eq]
  exact add_mem (Ideal.mul_mem_right _ _ hX)
    (by simpa [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff] using hh)

/-- Any two `O`-algebra endomorphisms of `O⟦X⟧` agreeing at `X`, with image of `X` in
`maximalIdeal O⟦X⟧`, are equal whenever `O` is `maximalIdeal O`-adically Hausdorff. -/
theorem tateTwist_algHom_ext [IsHausdorff (maximalIdeal O) O] {φ ψ : O⟦X⟧ →ₐ[O] O⟦X⟧}
    (hX_mem : φ PowerSeries.X ∈ maximalIdeal O⟦X⟧) (hX : φ PowerSeries.X = ψ PowerSeries.X) :
    φ = ψ := by
  have hHaus := TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff (R := O) ▸
    PowerSeries.isHausdorff_comap_constantCoeff (maximalIdeal O)
  refine AlgHom.ext fun f ↦ eq_of_sub_eq_zero (hHaus.haus _ fun n ↦ ?_)
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  have hpow (θ : O⟦X⟧ →ₐ[O] O⟦X⟧) (hθ : θ PowerSeries.X ∈ maximalIdeal O⟦X⟧) (g) :
      θ (PowerSeries.X ^ n * g) ∈ maximalIdeal O⟦X⟧ ^ n :=
    map_mul θ _ _ ▸ map_pow θ _ _ ▸ Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hθ n)
  rw [show φ f - ψ f = φ (PowerSeries.X ^ n * PowerSeries.mk fun i ↦ PowerSeries.coeff (n + i) f) -
      ψ (PowerSeries.X ^ n * PowerSeries.mk fun i ↦ PowerSeries.coeff (n + i) f) by
    conv_lhs => rw [PowerSeries.eq_X_pow_mul_shift_add_trunc n f, map_add, map_add,
      PowerSeries.algHom_coe_eq_aeval, PowerSeries.algHom_coe_eq_aeval, hX]; ring]
  exact sub_mem (hpow φ hX_mem _) (hpow ψ (hX ▸ hX_mem) _)

end LocalRingBase

section AdicCompleteBase

variable (O : Type*) [CommRing O]

private noncomputable def tateTwistPartialSum (v : Oˣ) (n : ℕ) (f : O⟦X⟧) : O⟦X⟧ :=
  ∑ k ∈ Finset.range n, PowerSeries.C (PowerSeries.coeff k f) * tateTwistSubstParam O v ^ k

private lemma tateTwistPartialSum_smodEq [IsLocalRing O] {v : Oˣ}
    (hv : (v : O) - 1 ∈ maximalIdeal O) (f : O⟦X⟧) {m n : ℕ} (hmn : m ≤ n) :
    tateTwistPartialSum O v m f ≡ tateTwistPartialSum O v n f
      [SMOD (maximalIdeal O⟦X⟧ ^ m • ⊤ : Submodule O⟦X⟧ O⟦X⟧)] := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.neg_mem_iff, neg_sub,
    show tateTwistPartialSum O v n f - tateTwistPartialSum O v m f = ∑ k ∈ Finset.Ico m n,
      PowerSeries.C (PowerSeries.coeff k f) * tateTwistSubstParam O v ^ k by
      rw [tateTwistPartialSum, tateTwistPartialSum, ← Finset.sum_range_add_sum_Ico _ hmn,
        add_sub_cancel_left]]
  exact Ideal.sum_mem _ fun k hk ↦ Ideal.mul_mem_left _ _ <| Ideal.pow_le_pow_right
    (Finset.mem_Ico.mp hk).1 (Ideal.pow_mem_pow (tateTwistSubstParam_mem_maximalIdeal hv) k)

private lemma tateTwistPartialSum_eq_aeval_trunc (v : Oˣ) (n : ℕ) (f : O⟦X⟧) :
    tateTwistPartialSum O v n f = Polynomial.aeval (tateTwistSubstParam O v) (f.trunc n) := by
  simp [Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range, tateTwistPartialSum]

private lemma tateTwistPartialSum_mul_smodEq [IsLocalRing O] {v : Oˣ}
    (hv : (v : O) - 1 ∈ maximalIdeal O) (n : ℕ) (f g : O⟦X⟧) :
    tateTwistPartialSum O v n f * tateTwistPartialSum O v n g ≡ tateTwistPartialSum O v n (f * g)
      [SMOD (maximalIdeal O⟦X⟧ ^ n • ⊤ : Submodule O⟦X⟧ O⟦X⟧)] := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, tateTwistPartialSum_eq_aeval_trunc,
    tateTwistPartialSum_eq_aeval_trunc, tateTwistPartialSum_eq_aeval_trunc, ← map_mul, ← map_sub]
  obtain ⟨r, hr⟩ : (Polynomial.X : O[X]) ^ n ∣ f.trunc n * g.trunc n - (f * g).trunc n := by
    rw [Polynomial.X_pow_dvd_iff]; intro k hk
    rw [Polynomial.coeff_sub, Polynomial.coeff_mul, PowerSeries.coeff_trunc, ite_eq_left hk,
      PowerSeries.coeff_mul, sub_eq_zero]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [PowerSeries.coeff_trunc, ite_eq_left (by omega), PowerSeries.coeff_trunc,
      ite_eq_left (by omega)]
  rw [hr, map_mul, map_pow, Polynomial.aeval_X]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (tateTwistSubstParam_mem_maximalIdeal hv) n)

variable [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]

private noncomputable def tateTwistFun {v : Oˣ} (hv : (v : O) - 1 ∈ maximalIdeal O)
    (f : O⟦X⟧) : O⟦X⟧ :=
  (IsPrecomplete.prec PowerSeries.isAdicComplete_maximalIdeal.toIsPrecomplete
    (fun {_ _} hmn ↦ tateTwistPartialSum_smodEq O hv f hmn)).choose

private lemma tateTwistPartialSum_smodEq_fun {v : Oˣ} (hv : (v : O) - 1 ∈ maximalIdeal O)
    (f : O⟦X⟧) (n : ℕ) : tateTwistPartialSum O v n f ≡ tateTwistFun O hv f
      [SMOD (maximalIdeal O⟦X⟧ ^ n • ⊤ : Submodule O⟦X⟧ O⟦X⟧)] :=
  (IsPrecomplete.prec PowerSeries.isAdicComplete_maximalIdeal.toIsPrecomplete
    (fun {_ _} hmn ↦ tateTwistPartialSum_smodEq O hv f hmn)).choose_spec n

private lemma tateTwistFun_add {v : Oˣ} (hv : (v : O) - 1 ∈ maximalIdeal O) (f g : O⟦X⟧) :
    tateTwistFun O hv (f + g) = tateTwistFun O hv f + tateTwistFun O hv g :=
  (IsHausdorff.eq_iff_smodEq (I := maximalIdeal O⟦X⟧)).mpr fun n ↦
    ((tateTwistPartialSum_smodEq_fun O hv (f + g) n).symm.trans (by
      simp only [tateTwistPartialSum, map_add, add_mul, Finset.sum_add_distrib]; rfl)).trans
      ((tateTwistPartialSum_smodEq_fun O hv f n).add (tateTwistPartialSum_smodEq_fun O hv g n))

private lemma tateTwistFun_smul {v : Oˣ} (hv : (v : O) - 1 ∈ maximalIdeal O) (r : O)
    (f : O⟦X⟧) : tateTwistFun O hv (r • f) = r • tateTwistFun O hv f :=
  (IsHausdorff.eq_iff_smodEq (I := maximalIdeal O⟦X⟧)).mpr fun n ↦ by
    have hsmul := (tateTwistPartialSum_smodEq_fun O hv f n).smul (PowerSeries.C r)
    simp only [smul_eq_mul, ← PowerSeries.algebraMap_eq, ← Algebra.smul_def] at hsmul
    have hps : tateTwistPartialSum O v n (r • f) = r • tateTwistPartialSum O v n f := by
      simp only [Algebra.smul_def, PowerSeries.algebraMap_eq, tateTwistPartialSum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [PowerSeries.coeff_C_mul, map_mul, mul_assoc]
    exact ((tateTwistPartialSum_smodEq_fun O hv (r • f) n).symm.trans (by rw [hps])).trans hsmul

private lemma tateTwistFun_one {v : Oˣ} (hv : (v : O) - 1 ∈ maximalIdeal O) :
    tateTwistFun O hv 1 = 1 :=
  (IsHausdorff.eq_iff_smodEq (I := maximalIdeal O⟦X⟧)).mpr fun n ↦ by
    have h1 := tateTwistPartialSum_smodEq_fun O hv 1 (n + 1)
    rw [show tateTwistPartialSum O v (n + 1) 1 = 1 by
      rw [tateTwistPartialSum, Finset.sum_range_succ']; simp [PowerSeries.coeff_one]] at h1
    exact h1.symm.mono (Submodule.pow_smul_top_le _ _ (Nat.le_succ n))

private lemma tateTwistFun_mul {v : Oˣ} (hv : (v : O) - 1 ∈ maximalIdeal O) (f g : O⟦X⟧) :
    tateTwistFun O hv (f * g) = tateTwistFun O hv f * tateTwistFun O hv g :=
  (IsHausdorff.eq_iff_smodEq (I := maximalIdeal O⟦X⟧)).mpr fun n ↦
    ((tateTwistPartialSum_smodEq_fun O hv (f * g) n).symm.trans
      (tateTwistPartialSum_mul_smodEq O hv n f g).symm).trans
      ((tateTwistPartialSum_smodEq_fun O hv f n).mul (tateTwistPartialSum_smodEq_fun O hv g n))

private lemma tateTwistFun_X {v : Oˣ} (hv : (v : O) - 1 ∈ maximalIdeal O) :
    tateTwistFun O hv PowerSeries.X = tateTwistSubstParam O v :=
  (IsHausdorff.eq_iff_smodEq (I := maximalIdeal O⟦X⟧)).mpr fun n ↦ by
    have h1 := tateTwistPartialSum_smodEq_fun O hv PowerSeries.X (n + 2)
    rw [show tateTwistPartialSum O v (n + 2) PowerSeries.X = tateTwistSubstParam O v by
      rw [tateTwistPartialSum, Finset.sum_range_succ', Finset.sum_range_succ']
      simp [PowerSeries.coeff_X]] at h1
    exact h1.symm.mono (Submodule.pow_smul_top_le _ _ (by omega))

/-- The Tate-twist `O`-algebra endomorphism `O⟦X⟧ →ₐ[O] O⟦X⟧` associated to a principal unit
`v : Oˣ` (`v - 1 ∈ maximalIdeal O`), sending `X` to `(v - 1) + v * X`. -/
noncomputable def tateTwistAlgHom {v : Oˣ} (hv : (v : O) - 1 ∈ maximalIdeal O) :
    O⟦X⟧ →ₐ[O] O⟦X⟧ :=
  { toFun := tateTwistFun O hv, map_one' := tateTwistFun_one O hv,
    map_mul' := tateTwistFun_mul O hv, map_zero' := by simpa using tateTwistFun_smul O hv 0 0,
    map_add' := tateTwistFun_add O hv, commutes' r := by
      simpa [tateTwistFun_one O hv, Algebra.smul_def] using tateTwistFun_smul O hv r 1 }

/-- Definitional expansion of `NumberTheory.IwasawaTateTwistFitting.tateTwistAlgHom` on `X`. -/
@[simp, grind =] theorem tateTwistAlgHom_X {v : Oˣ} (hv : (v : O) - 1 ∈ maximalIdeal O) :
    tateTwistAlgHom O hv PowerSeries.X = tateTwistSubstParam O v := tateTwistFun_X O hv

/-- `tateTwistAlgHom O hv` sends `1 + X` to `C (v : O) * (1 + X)`. -/
@[grind =] theorem tateTwistAlgHom_one_add_X {v : Oˣ} (hv : (v : O) - 1 ∈ maximalIdeal O) :
    tateTwistAlgHom O hv (1 + PowerSeries.X) = PowerSeries.C (v : O) * (1 + PowerSeries.X) := by
  rw [map_add, map_one, tateTwistAlgHom_X, one_add_tateTwistSubstParam]

/-- `tateTwistAlgHom O hv` sends `C r` to `C r`. -/
@[simp, grind =] theorem tateTwistAlgHom_C {v : Oˣ} (hv : (v : O) - 1 ∈ maximalIdeal O) (r : O) :
    tateTwistAlgHom O hv (PowerSeries.C r) = PowerSeries.C r := by
  rw [← PowerSeries.algebraMap_eq, AlgHom.commutes]

/-- On `O[X] ⊆ O⟦X⟧`, `tateTwistAlgHom O hv` evaluates at `tateTwistSubstParam O v`. -/
theorem tateTwistAlgHom_coe_poly {v : Oˣ} (hv : (v : O) - 1 ∈ maximalIdeal O) (P : O[X]) :
    tateTwistAlgHom O hv (P : O⟦X⟧) = Polynomial.aeval (tateTwistSubstParam O v) P := by
  rw [PowerSeries.algHom_coe_eq_aeval, tateTwistAlgHom_X]

/-- At `v = 1`, `tateTwistAlgHom` is the identity `O`-algebra endomorphism. -/
theorem tateTwistAlgHom_one (h1 : ((1 : Oˣ) : O) - 1 ∈ maximalIdeal O := by simp) :
    tateTwistAlgHom O h1 = AlgHom.id O O⟦X⟧ :=
  tateTwist_algHom_ext (tateTwistAlgHom_X O h1 ▸ tateTwistSubstParam_mem_maximalIdeal h1) (by simp)

/-- Composition law for `tateTwistAlgHom`: composing `v₁` then `v₂` equals `v₁ * v₂`. -/
theorem tateTwistAlgHom_comp {v₁ v₂ : Oˣ} (hv₁ : (v₁ : O) - 1 ∈ maximalIdeal O)
    (hv₂ : (v₂ : O) - 1 ∈ maximalIdeal O)
    (hv₁₂ : ((v₁ * v₂ : Oˣ) : O) - 1 ∈ maximalIdeal O) :
    (tateTwistAlgHom O hv₂).comp (tateTwistAlgHom O hv₁) = tateTwistAlgHom O hv₁₂ := by
  refine tateTwist_algHom_ext (by
    rw [AlgHom.comp_apply, tateTwistAlgHom_X]
    exact algHom_maps_maximalIdeal_of_X_mem (tateTwistAlgHom_X O hv₂ ▸
      tateTwistSubstParam_mem_maximalIdeal hv₂) (tateTwistSubstParam_mem_maximalIdeal hv₁)) ?_
  simp only [AlgHom.comp_apply, tateTwistAlgHom_X, tateTwistSubstParam_def, map_add, map_mul,
    tateTwistAlgHom_C, Units.val_mul, map_sub, map_one]; ring

private lemma tateTwistAlgHom_comp_eq_id {v₁ v₂ : Oˣ} (hv₁ : (v₁ : O) - 1 ∈ maximalIdeal O)
    (hv₂ : (v₂ : O) - 1 ∈ maximalIdeal O) (h12 : v₁ * v₂ = 1) :
    (tateTwistAlgHom O hv₂).comp (tateTwistAlgHom O hv₁) = AlgHom.id O O⟦X⟧ := by
  have h0 : ((v₁ * v₂ : Oˣ) : O) - 1 ∈ maximalIdeal O := by simp [h12]
  exact (tateTwistAlgHom_comp O hv₁ hv₂ h0).trans <| tateTwist_algHom_ext
    (tateTwistAlgHom_X O h0 ▸ tateTwistSubstParam_mem_maximalIdeal h0) (by simp [h12])

/-- The Tate-twist `O`-algebra automorphism `σ_j : O⟦X⟧ ≃ₐ[O] O⟦X⟧` attached to a principal unit
`u : Oˣ` (`u - 1 ∈ maximalIdeal O`) and integer `j : ℤ`, sending `1 + X ↦ C (u ^ j) * (1 + X)`. -/
noncomputable def tateTwistAlgEquiv (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O) (j : ℤ) :
    O⟦X⟧ ≃ₐ[O] O⟦X⟧ :=
  AlgEquiv.ofAlgHom (tateTwistAlgHom O (principalUnit_zpow_sub_one_mem_maximalIdeal hu j))
    (tateTwistAlgHom O (principalUnit_zpow_sub_one_mem_maximalIdeal hu (-j)))
    (tateTwistAlgHom_comp_eq_id O _ _ (by rw [← zpow_add, neg_add_cancel, zpow_zero]))
    (tateTwistAlgHom_comp_eq_id O _ _ (by rw [← zpow_add, add_neg_cancel, zpow_zero]))

variable {O}

/-- Underlying `O`-algebra endomorphism of `NumberTheory.IwasawaTateTwistFitting.tateTwistAlgEquiv`.
-/
theorem toAlgHom_tateTwistAlgEquiv (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O) (j : ℤ) :
    (tateTwistAlgEquiv O u hu j : O⟦X⟧ →ₐ[O] O⟦X⟧) =
      tateTwistAlgHom O (principalUnit_zpow_sub_one_mem_maximalIdeal hu j) := (rfl)

/-- `tateTwistAlgEquiv O u hu j` maps `X` to `(u ^ j - 1) + u ^ j * X`. -/
@[simp, grind =] theorem tateTwistAlgEquiv_X (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O) (j : ℤ) :
    tateTwistAlgEquiv O u hu j PowerSeries.X = tateTwistSubstParam O (u ^ j) :=
  tateTwistAlgHom_X O (principalUnit_zpow_sub_one_mem_maximalIdeal hu j)

/-- `tateTwistAlgEquiv O u hu j` maps `1 + X` to `C (u ^ j : O) * (1 + X)`. -/
@[grind =] theorem tateTwistAlgEquiv_one_add_X (u : Oˣ)
    (hu : (u : O) - 1 ∈ maximalIdeal O) (j : ℤ) : tateTwistAlgEquiv O u hu j (1 + PowerSeries.X) =
      PowerSeries.C ((u ^ j : Oˣ) : O) * (1 + PowerSeries.X) :=
  tateTwistAlgHom_one_add_X O (principalUnit_zpow_sub_one_mem_maximalIdeal hu j)

/-- `tateTwistAlgEquiv O u hu j` maps `(1 + X) ^ k` to `C ((u ^ j : O) ^ k) * (1 + X) ^ k`. -/
@[grind =] theorem tateTwistAlgEquiv_one_add_X_pow (u : Oˣ)
    (hu : (u : O) - 1 ∈ maximalIdeal O) (j : ℤ) (k : ℕ) :
    tateTwistAlgEquiv O u hu j ((1 + PowerSeries.X) ^ k) =
      PowerSeries.C (((u ^ j : Oˣ) : O) ^ k) * (1 + PowerSeries.X) ^ k := by
  rw [map_pow, tateTwistAlgEquiv_one_add_X, mul_pow, map_pow]

/-- `tateTwistAlgEquiv O u hu j` fixes constants `PowerSeries.C r`. -/
@[simp, grind =] theorem tateTwistAlgEquiv_C (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O) (j : ℤ)
    (r : O) : tateTwistAlgEquiv O u hu j (PowerSeries.C r) = PowerSeries.C r :=
  tateTwistAlgHom_C O (principalUnit_zpow_sub_one_mem_maximalIdeal hu j) r

/-- On `P : O[X]`, `tateTwistAlgEquiv O u hu j` evaluates `P` at `tateTwistSubstParam O (u ^ j)`. -/
theorem tateTwistAlgEquiv_coe_poly (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O) (j : ℤ)
    (P : O[X]) :
    tateTwistAlgEquiv O u hu j (P : O⟦X⟧) = Polynomial.aeval (tateTwistSubstParam O (u ^ j)) P :=
  tateTwistAlgHom_coe_poly O (principalUnit_zpow_sub_one_mem_maximalIdeal hu j) P

/-- At `j = 0`, `tateTwistAlgEquiv O u hu 0` is the identity `AlgEquiv.refl`. -/
@[simp, grind =] theorem tateTwistAlgEquiv_zero (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O) :
    tateTwistAlgEquiv O u hu 0 = AlgEquiv.refl :=
  AlgEquiv.coe_toAlgHom_injective <| tateTwist_algHom_ext (by
    rw [AlgEquiv.coe_toAlgHom, tateTwistAlgEquiv_X, zpow_zero, tateTwistSubstParam_one]
    exact TauCeti.PowerSeries.X_mem_maximalIdeal) (by simp)

/-- Applying `tateTwistAlgEquiv O u hu 0` is the identity on `O⟦X⟧`. -/
theorem tateTwistAlgEquiv_zero_apply (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O) (f : O⟦X⟧) :
    tateTwistAlgEquiv O u hu 0 f = f := by rw [tateTwistAlgEquiv_zero]; rfl

/-- Additivity of exponents: `σ_{j₁ + j₂} = σ_{j₁} ∘ σ_{j₂}`. -/
theorem tateTwistAlgEquiv_add (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O) (j₁ j₂ : ℤ)
    (f : O⟦X⟧) : tateTwistAlgEquiv O u hu (j₁ + j₂) f =
      tateTwistAlgEquiv O u hu j₁ (tateTwistAlgEquiv O u hu j₂ f) := by
  have h12 : ((u ^ j₂ * u ^ j₁ : Oˣ) : O) - 1 ∈ maximalIdeal O := by
    rw [← zpow_add, add_comm]; exact principalUnit_zpow_sub_one_mem_maximalIdeal hu (j₁ + j₂)
  have heq : tateTwistAlgHom O h12 =
      tateTwistAlgHom O (principalUnit_zpow_sub_one_mem_maximalIdeal hu (j₁ + j₂)) :=
    tateTwist_algHom_ext (tateTwistAlgHom_X O h12 ▸ tateTwistSubstParam_mem_maximalIdeal h12)
      (by rw [tateTwistAlgHom_X, tateTwistAlgHom_X, ← zpow_add, add_comm])
  exact (DFunLike.congr_fun ((tateTwistAlgHom_comp O (principalUnit_zpow_sub_one_mem_maximalIdeal
    hu j₂) (principalUnit_zpow_sub_one_mem_maximalIdeal hu j₁) h12).trans heq) f).symm

/-- The inverse of `tateTwistAlgEquiv O u hu j` is `tateTwistAlgEquiv O u hu (-j)`. -/
@[simp, grind =] theorem tateTwistAlgEquiv_symm (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O)
    (j : ℤ) : (tateTwistAlgEquiv O u hu j).symm = tateTwistAlgEquiv O u hu (-j) := by
  ext1 f; exact (tateTwistAlgEquiv O u hu j).symm_apply_eq.mpr <| by
    rw [← tateTwistAlgEquiv_add, add_neg_cancel, tateTwistAlgEquiv_zero_apply]

/-- Applying `(tateTwistAlgEquiv O u hu j).symm` evaluates `tateTwistAlgEquiv O u hu (-j)`. -/
theorem tateTwistAlgEquiv_symm_apply (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O) (j : ℤ)
    (f : O⟦X⟧) : (tateTwistAlgEquiv O u hu j).symm f = tateTwistAlgEquiv O u hu (-j) f := by
  rw [tateTwistAlgEquiv_symm]

/-- `RingHomInvPair` for `tateTwistAlgEquiv O u hu j` and its `.symm`. -/
instance instRingHomInvPairTateTwistAlgEquiv (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O)
    (j : ℤ) : RingHomInvPair (tateTwistAlgEquiv O u hu j : O⟦X⟧ →+* O⟦X⟧)
      ((tateTwistAlgEquiv O u hu j).symm : O⟦X⟧ →+* O⟦X⟧) :=
  ⟨RingHom.ext fun _ ↦ (tateTwistAlgEquiv O u hu j).symm_apply_apply _,
   RingHom.ext fun _ ↦ (tateTwistAlgEquiv O u hu j).apply_symm_apply _⟩

/-- `RingHomInvPair` for `(tateTwistAlgEquiv O u hu j).symm` and `tateTwistAlgEquiv O u hu j`. -/
instance instRingHomInvPairTateTwistAlgEquivSymm (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O)
    (j : ℤ) : RingHomInvPair ((tateTwistAlgEquiv O u hu j).symm : O⟦X⟧ →+* O⟦X⟧)
      (tateTwistAlgEquiv O u hu j : O⟦X⟧ →+* O⟦X⟧) :=
  ⟨RingHom.ext fun _ ↦ (tateTwistAlgEquiv O u hu j).apply_symm_apply _,
   RingHom.ext fun _ ↦ (tateTwistAlgEquiv O u hu j).symm_apply_apply _⟩

/-- `tateTwistAlgEquiv O u hu j` preserves the submonoid of non-zero-divisors in `O⟦X⟧`. -/
theorem tateTwistAlgEquiv_mem_nonZeroDivisors (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O)
    (j : ℤ) {a : O⟦X⟧} (ha : a ∈ nonZeroDivisors O⟦X⟧) :
    tateTwistAlgEquiv O u hu j a ∈ nonZeroDivisors O⟦X⟧ := by
  rw [mem_nonZeroDivisors_iff] at ha ⊢; refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩ <;>
  · have h2 := congrArg (tateTwistAlgEquiv O u hu (-j)) hz
    rw [map_mul, ← tateTwistAlgEquiv_add] at h2
    simp only [neg_add_cancel, tateTwistAlgEquiv_zero_apply, map_zero] at h2
    first | exact (tateTwistAlgEquiv O u hu (-j)).injective ((ha.1 _ h2).trans (map_zero _).symm)
          | exact (tateTwistAlgEquiv O u hu (-j)).injective ((ha.2 _ h2).trans (map_zero _).symm)

/-- `tateTwistAlgEquiv O u hu j` preserves `maximalIdeal O⟦X⟧`. -/
theorem tateTwistAlgEquiv_mem_maximalIdeal_iff (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O)
    (j : ℤ) {f : O⟦X⟧} :
    tateTwistAlgEquiv O u hu j f ∈ maximalIdeal O⟦X⟧ ↔ f ∈ maximalIdeal O⟦X⟧ := by
  have hX (k : ℤ) : (tateTwistAlgEquiv O u hu k : O⟦X⟧ →ₐ[O] O⟦X⟧) PowerSeries.X ∈
      maximalIdeal O⟦X⟧ := by
    rw [AlgEquiv.coe_toAlgHom, tateTwistAlgEquiv_X]
    exact tateTwistSubstParam_mem_maximalIdeal (principalUnit_zpow_sub_one_mem_maximalIdeal hu k)
  refine ⟨fun hf ↦ ?_, fun hf ↦ algHom_maps_maximalIdeal_of_X_mem (hX j) hf⟩
  simpa [AlgEquiv.coe_toAlgHom, ← tateTwistAlgEquiv_add] using
    algHom_maps_maximalIdeal_of_X_mem (hX (-j)) hf

/-- Reduction modulo `maximalIdeal O` commutes with `tateTwistAlgEquiv O u hu j` as the identity
on `(ResidueField O)⟦X⟧`. -/
@[simp, grind =] theorem map_residue_tateTwistAlgEquiv (u : Oˣ)
    (hu : (u : O) - 1 ∈ maximalIdeal O) (j : ℤ) (f : O⟦X⟧) :
    PowerSeries.map (IsLocalRing.residue O) (tateTwistAlgEquiv O u hu j f) =
      PowerSeries.map (IsLocalRing.residue O) f := by
  have hru := residue_zpow_eq_one hu j; ext k
  have hspec := tateTwistPartialSum_smodEq_fun O
    (principalUnit_zpow_sub_one_mem_maximalIdeal hu j) f (k + 1)
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top,
    TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff,
    PowerSeries.mem_comap_constantCoeff_pow_iff] at hspec
  have hm := Ideal.pow_le_self (by omega) (hspec k)
  rw [map_sub, ← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero] at hm
  rw [← show PowerSeries.coeff k (PowerSeries.map (IsLocalRing.residue O)
      (tateTwistPartialSum O (u ^ j) (k + 1) f)) = PowerSeries.coeff k
      (PowerSeries.map (IsLocalRing.residue O) (tateTwistAlgEquiv O u hu j f)) by
      simp only [PowerSeries.coeff_map]; exact hm,
    tateTwistPartialSum, map_sum, map_sum, Finset.sum_eq_single k
      (fun i _ hik ↦ by simp [tateTwistSubstParam_def, hru, hik.symm]) (by simp)]
  simp [tateTwistSubstParam_def, hru]

/-- Evaluating `constantCoeff (σ_j P)` on a polynomial `P : O[X]` yields `P.eval (u^j - 1)`. -/
@[simp, grind =] theorem constantCoeff_tateTwistAlgEquiv_coe_poly (u : Oˣ)
    (hu : (u : O) - 1 ∈ maximalIdeal O) (j : ℤ) (P : O[X]) :
    PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu j (P : O⟦X⟧)) =
      P.eval (((u ^ j : Oˣ) : O) - 1) := by
  rw [tateTwistAlgEquiv_coe_poly, PowerSeries.constantCoeff_polynomial_aeval,
    constantCoeff_tateTwistSubstParam]

/-- For `ω_{p, n}`, `σ_j(ω_{p, n}) = (u^j)^{p^n} (1 + X)^{p^n} - 1`. -/
theorem tateTwistAlgEquiv_omegaSeries (p : ℕ) (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O)
    (j : ℤ) (n : ℕ) : tateTwistAlgEquiv O u hu j (omegaSeries p O n) =
      PowerSeries.C (((u ^ j : Oˣ) : O) ^ p ^ n) * (1 + PowerSeries.X) ^ p ^ n - 1 := by
  rw [omegaSeries_eq_one_add_X_pow_sub_one, map_sub, map_one, tateTwistAlgEquiv_one_add_X_pow]

/-- `σ_j(X) = C ((u ^ j : Oˣ) : O) * (1 + X - C ((u ^ (-j) : Oˣ) : O))`. -/
theorem tateTwistAlgEquiv_X_eq_mul_sub (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O) (j : ℤ) :
    tateTwistAlgEquiv O u hu j PowerSeries.X = PowerSeries.C ((u ^ j : Oˣ) : O) *
      (1 + PowerSeries.X - PowerSeries.C ((u ^ (-j) : Oˣ) : O)) := by
  rw [tateTwistAlgEquiv_X, tateTwistSubstParam_def, mul_sub, mul_add, mul_one, ← map_mul,
    ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, map_sub, map_one]; ring

/-- `σ_j(1 + X - C ((u ^ j : Oˣ) : O)) = C ((u ^ j : Oˣ) : O) * X`. -/
theorem tateTwistAlgEquiv_one_add_X_sub_C_zpow (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O)
    (j : ℤ) : tateTwistAlgEquiv O u hu j (1 + PowerSeries.X - PowerSeries.C ((u ^ j : Oˣ) : O)) =
      PowerSeries.C ((u ^ j : Oˣ) : O) * PowerSeries.X := by
  rw [map_sub, tateTwistAlgEquiv_one_add_X, tateTwistAlgEquiv_C, mul_add, mul_one,
    add_sub_cancel_left]

/-- Specialization compatibility for topological complete linear rings: `constantCoeff (σ_j f)`
agrees with `PowerSeries.aeval` at `(u ^ j : O) - 1` whenever `HasEval` holds. -/
theorem constantCoeff_tateTwistAlgEquiv_eq_aeval [UniformSpace O] [IsUniformAddGroup O]
    [IsTopologicalRing O] [T2Space O] [CompleteSpace O] [IsLinearTopology O O]
    {u : Oˣ} (hu : (u : O) - 1 ∈ maximalIdeal O) (j : ℤ)
    (hEval : PowerSeries.HasEval (((u ^ j : Oˣ) : O) - 1)) (f : O⟦X⟧) :
    PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu j f) = PowerSeries.aeval hEval f := by
  refine eq_of_sub_eq_zero (IsHausdorff.haus (I := maximalIdeal O) inferInstance _ fun n ↦ ?_)
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  have hc_trunc : PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu j f) -
      (f.trunc n).eval (((u ^ j : Oˣ) : O) - 1) ∈ maximalIdeal O ^ n := by
    have hspec := tateTwistPartialSum_smodEq_fun O
      (principalUnit_zpow_sub_one_mem_maximalIdeal hu j) f n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top,
      TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff,
      PowerSeries.mem_comap_constantCoeff_pow_iff] at hspec
    have h0 := hspec 0
    rw [Nat.sub_zero, map_sub, PowerSeries.coeff_zero_eq_constantCoeff,
      tateTwistPartialSum_eq_aeval_trunc, PowerSeries.constantCoeff_polynomial_aeval,
      constantCoeff_tateTwistSubstParam, ← Ideal.neg_mem_iff, neg_sub] at h0; exact h0
  have haeval_trunc : PowerSeries.aeval hEval f - (f.trunc n).eval (((u ^ j : Oˣ) : O) - 1) ∈
      maximalIdeal O ^ n := by
    have hdec := congrArg (PowerSeries.aeval hEval)
      (PowerSeries.eq_X_pow_mul_shift_add_trunc n f)
    rw [map_add, map_mul, map_pow, PowerSeries.aeval_X, PowerSeries.aeval_coe,
      Polynomial.coe_aeval_eq_eval] at hdec
    rw [show PowerSeries.aeval hEval f - (f.trunc n).eval (((u ^ j : Oˣ) : O) - 1) =
        (((u ^ j : Oˣ) : O) - 1) ^ n * PowerSeries.aeval hEval (PowerSeries.mk fun i ↦
          PowerSeries.coeff (i + n) f) by rw [hdec]; ring]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow
      (principalUnit_zpow_sub_one_mem_maximalIdeal hu j) n)
  simpa [sub_sub_sub_cancel_right] using sub_mem hc_trunc haeval_trunc

end AdicCompleteBase

section DVRInvariants

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O]

private lemma exists_tateTwist_weierstrass_factor (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O)
    (j : ℤ) {f : O⟦X⟧} (hf : f ≠ 0) :
    ∃ (ϖ : O) (m : ℕ) (g : O⟦X⟧), Irreducible ϖ ∧ g.muInvariant = 0 ∧
      (tateTwistAlgEquiv O u hu j g).muInvariant = 0 ∧ f = PowerSeries.C (ϖ ^ m) * g ∧
      tateTwistAlgEquiv O u hu j f = PowerSeries.C (ϖ ^ m) * tateTwistAlgEquiv O u hu j g := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨m, g, _, hg0, hfg⟩ := PowerSeries.exists_eq_C_pow_mul hϖ hf
  exact ⟨ϖ, m, g, hϖ, hg0, by rw [PowerSeries.muInvariant_eq_zero_iff,
    map_residue_tateTwistAlgEquiv]; exact PowerSeries.muInvariant_eq_zero_iff.mp hg0, hfg,
    by rw [hfg, map_mul, tateTwistAlgEquiv_C]⟩

/-- `tateTwistAlgEquiv O u hu j` preserves the DVR power-series `muInvariant`. -/
@[simp, grind =] theorem muInvariant_tateTwistAlgEquiv (u : Oˣ)
    (hu : (u : O) - 1 ∈ maximalIdeal O) (j : ℤ) (f : O⟦X⟧) :
    (tateTwistAlgEquiv O u hu j f).muInvariant = f.muInvariant := by
  by_cases hf : f = 0; · subst hf; simp
  obtain ⟨ϖ, m, g, _, hg0, htg0, hfg, htf⟩ := exists_tateTwist_weierstrass_factor u hu j hf
  rw [htf, PowerSeries.muInvariant_C_mul, htg0, add_zero, hfg, PowerSeries.muInvariant_C_mul, hg0,
    add_zero]

/-- `tateTwistAlgEquiv O u hu j` preserves the DVR power-series `lambdaInvariant`. -/
@[simp, grind =] theorem lambdaInvariant_tateTwistAlgEquiv (u : Oˣ)
    (hu : (u : O) - 1 ∈ maximalIdeal O) (j : ℤ) (f : O⟦X⟧) :
    (tateTwistAlgEquiv O u hu j f).lambdaInvariant = f.lambdaInvariant := by
  by_cases hf : f = 0; · subst hf; simp
  obtain ⟨ϖ, m, g, hϖ, hg0, htg0, hfg, htf⟩ := exists_tateTwist_weierstrass_factor u hu j hf
  have hϖm : ϖ ^ m ≠ 0 := pow_ne_zero m hϖ.ne_zero
  have hord := PowerSeries.order_map_residue_eq_lambdaInvariant htg0
  rw [map_residue_tateTwistAlgEquiv, PowerSeries.order_map_residue_eq_lambdaInvariant hg0] at hord
  rw [htf, PowerSeries.lambdaInvariant_C_mul hϖm, hfg, PowerSeries.lambdaInvariant_C_mul hϖm]
  exact Nat.cast_injective hord.symm

end DVRInvariants

end TateTwistAlg

/-! ### 2. Tate-Twist Modules and Transformation of Iwasawa Invariants -/

section TateTwistModule

/-- The Tate twist `M(j)` of an `O⟦X⟧`-module `M` by a principal unit `u : Oˣ`
(`u - 1 ∈ maximalIdeal O`) and integer `j : ℤ`, with `O⟦X⟧` acting via `σ_j`. -/
@[ext] structure TateTwist (O : Type*) [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O) (j : ℤ)
    (M : Type*) where
  /-- The underlying element of `M`. -/
  ofTateTwist : M

section TateTwistBase

variable (O : Type*) [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
  (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O) (j : ℤ) (M : Type*)

instance instInhabitedTateTwist [Inhabited M] : Inhabited (TateTwist O u hu j M) := ⟨⟨default⟩⟩

instance instSubsingletonTateTwist [Subsingleton M] : Subsingleton (TateTwist O u hu j M) :=
  ⟨fun _ _ ↦ TateTwist.ext (Subsingleton.elim _ _)⟩

instance instNontrivialTateTwist [Nontrivial M] : Nontrivial (TateTwist O u hu j M) :=
  let ⟨a, b, hab⟩ := exists_pair_ne M; ⟨⟨⟨a⟩, ⟨b⟩, fun h ↦ hab (congrArg TateTwist.ofTateTwist h)⟩⟩

instance instAddCommMonoidTateTwist [AddCommMonoid M] : AddCommMonoid (TateTwist O u hu j M) :=
  { add x y := ⟨x.ofTateTwist + y.ofTateTwist⟩, add_assoc _ _ _ := TateTwist.ext (add_assoc _ _ _),
    zero := ⟨0⟩, zero_add _ := TateTwist.ext (zero_add _), add_zero _ := TateTwist.ext (add_zero _),
    nsmul n x := ⟨n • x.ofTateTwist⟩, nsmul_zero _ := TateTwist.ext (zero_nsmul _),
    nsmul_succ n _ := TateTwist.ext (succ_nsmul _ n), add_comm _ _ := TateTwist.ext (add_comm _ _) }

instance instAddCommGroupTateTwist [AddCommGroup M] : AddCommGroup (TateTwist O u hu j M) :=
  { instAddCommMonoidTateTwist O u hu j M with
    neg x := ⟨-x.ofTateTwist⟩, zsmul n x := ⟨n • x.ofTateTwist⟩,
    zsmul_zero' _ := TateTwist.ext (zero_zsmul _), neg_add_cancel _ := TateTwist.ext
      (neg_add_cancel _), zsmul_succ' n _ := TateTwist.ext (SubNegMonoid.zsmul_succ' n _),
    zsmul_neg' n _ := TateTwist.ext (SubNegMonoid.zsmul_neg' n _) }

/-- Definitional `ofTateTwist` of zero. -/
@[simp, grind =] theorem ofTateTwist_zero [AddCommMonoid M] :
    (0 : TateTwist O u hu j M).ofTateTwist = 0 := (rfl)

/-- Definitional `ofTateTwist` of addition. -/
@[simp, grind =] theorem ofTateTwist_add [AddCommMonoid M] (x y : TateTwist O u hu j M) :
    (x + y).ofTateTwist = x.ofTateTwist + y.ofTateTwist := (rfl)

/-- Definitional `ofTateTwist` of negation. -/
@[simp, grind =] theorem ofTateTwist_neg [AddCommGroup M] (x : TateTwist O u hu j M) :
    (-x).ofTateTwist = -x.ofTateTwist := (rfl)

variable {M}

/-- The canonical additive equivalence `M ≃+ TateTwist O u hu j M`. -/
def toTateTwist [AddCommMonoid M] : M ≃+ TateTwist O u hu j M :=
  { toFun m := ⟨m⟩, invFun x := x.ofTateTwist, left_inv _ := rfl, right_inv _ := rfl,
    map_add' _ _ := rfl }

/-- Definitional expansion of `NumberTheory.IwasawaTateTwistFitting.toTateTwist`. -/
theorem toTateTwist_def [AddCommMonoid M] (m : M) : toTateTwist O u hu j m = ⟨m⟩ := (rfl)

/-- Applying `ofTateTwist` after `toTateTwist` is the identity on `M`. -/
@[simp, grind =] theorem ofTateTwist_toTateTwist [AddCommMonoid M] (m : M) :
    (toTateTwist O u hu j m).ofTateTwist = m := (rfl)

/-- Applying `toTateTwist` after `ofTateTwist` is the identity on `TateTwist O u hu j M`. -/
@[simp, grind =] theorem toTateTwist_ofTateTwist [AddCommMonoid M] (x : TateTwist O u hu j M) :
    toTateTwist O u hu j x.ofTateTwist = x := (rfl)

/-- Applying `(toTateTwist O u hu j).symm` returns `x.ofTateTwist`. -/
@[simp, grind =] theorem toTateTwist_symm_apply [AddCommMonoid M] (x : TateTwist O u hu j M) :
    (toTateTwist O u hu j).symm x = x.ofTateTwist := (rfl)

instance instModuleBaseTateTwist (M : Type*) [AddCommMonoid M] [Module O M] :
    Module O (TateTwist O u hu j M) :=
  { smul r x := ⟨r • x.ofTateTwist⟩, one_smul _ := TateTwist.ext (one_smul O _),
    mul_smul _ _ _ := TateTwist.ext (mul_smul _ _ _), smul_zero _ := TateTwist.ext (smul_zero _),
    smul_add _ _ _ := TateTwist.ext (smul_add _ _ _),
    add_smul _ _ _ := TateTwist.ext (add_smul _ _ _), zero_smul _ := TateTwist.ext (zero_smul O _) }

/-- The base `O`-scalar action on `TateTwist O u hu j M` agrees with the `O`-action on `M`. -/
@[simp, grind =] theorem base_smul_toTateTwist [AddCommMonoid M] [Module O M] (r : O) (m : M) :
    r • toTateTwist O u hu j m = toTateTwist O u hu j (r • m) := (rfl)

/-- The base `O`-scalar action commutes with `ofTateTwist`. -/
@[simp, grind =] theorem ofTateTwist_base_smul [AddCommMonoid M] [Module O M] (r : O)
    (x : TateTwist O u hu j M) : (r • x).ofTateTwist = r • x.ofTateTwist := (rfl)

variable (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M]

noncomputable instance instSMulTateTwist : SMul O⟦X⟧ (TateTwist O u hu j M) :=
  ⟨fun f x ↦ ⟨tateTwistAlgEquiv O u hu j f • x.ofTateTwist⟩⟩

noncomputable instance instModuleTateTwist : Module O⟦X⟧ (TateTwist O u hu j M) :=
  { one_smul x := TateTwist.ext (by change tateTwistAlgEquiv O u hu j 1 • _ = _; simp),
    smul_zero f := TateTwist.ext (by change tateTwistAlgEquiv O u hu j f • (0 : M) = 0; simp),
    zero_smul x := TateTwist.ext (by change tateTwistAlgEquiv O u hu j 0 • _ = 0; simp),
    smul_add f x y := TateTwist.ext (smul_add _ x.ofTateTwist y.ofTateTwist),
    mul_smul f g x := TateTwist.ext (by change _ • _ = _; rw [map_mul, mul_smul]; rfl),
    add_smul f g x := TateTwist.ext (by change _ • _ = _; rw [map_add, add_smul]; rfl) }

variable {M}

/-- `f • toTateTwist O u hu j m = toTateTwist O u hu j (tateTwistAlgEquiv O u hu j f • m)`. -/
@[simp, grind =] theorem smul_toTateTwist (f : O⟦X⟧) (m : M) :
    f • toTateTwist O u hu j m = toTateTwist O u hu j (tateTwistAlgEquiv O u hu j f • m) := (rfl)

/-- `(f • x).ofTateTwist = tateTwistAlgEquiv O u hu j f • x.ofTateTwist`. -/
@[simp, grind =] theorem ofTateTwist_smul (f : O⟦X⟧) (x : TateTwist O u hu j M) :
    (f • x).ofTateTwist = tateTwistAlgEquiv O u hu j f • x.ofTateTwist := (rfl)

/-- `(toTateTwist O u hu j).symm (f • x)` is `tateTwistAlgEquiv O u hu j f • x.ofTateTwist`. -/
theorem toTateTwist_symm_smul (f : O⟦X⟧) (x : TateTwist O u hu j M) :
    (toTateTwist O u hu j).symm (f • x) =
      tateTwistAlgEquiv O u hu j f • (toTateTwist O u hu j).symm x := (rfl)

instance instIsScalarTowerTateTwist [Module O M] [IsScalarTower O O⟦X⟧ M] :
    IsScalarTower O O⟦X⟧ (TateTwist O u hu j M) :=
  ⟨fun r f x ↦ TateTwist.ext <| by
    rw [ofTateTwist_base_smul, ofTateTwist_smul, ofTateTwist_smul, Algebra.smul_def, map_mul,
      PowerSeries.algebraMap_eq, tateTwistAlgEquiv_C, ← PowerSeries.algebraMap_eq,
      ← Algebra.smul_def, smul_assoc]⟩

variable (M)

/-- Canonical `tateTwistAlgEquiv O u hu j`-semilinear equivalence `M(j) ≃ₛₗ[σ_j] M`. -/
def ofTateTwistSemilinearEquiv :
    TateTwist O u hu j M ≃ₛₗ[(tateTwistAlgEquiv O u hu j : O⟦X⟧ →+* O⟦X⟧)] M :=
  { toFun x := x.ofTateTwist, invFun m := toTateTwist O u hu j m, left_inv _ := rfl,
    right_inv _ := rfl, map_add' _ _ := rfl, map_smul' _ _ := rfl }

/-- Applying `ofTateTwistSemilinearEquiv` yields `x.ofTateTwist`. -/
@[simp, grind =] theorem ofTateTwistSemilinearEquiv_apply (x : TateTwist O u hu j M) :
    ofTateTwistSemilinearEquiv O u hu j M x = x.ofTateTwist := (rfl)

/-- Applying `(ofTateTwistSemilinearEquiv ...).symm` yields `toTateTwist O u hu j m`. -/
@[simp, grind =] theorem ofTateTwistSemilinearEquiv_symm_apply (m : M) :
    (ofTateTwistSemilinearEquiv O u hu j M).symm m = toTateTwist O u hu j m := (rfl)

/-- Canonical `O⟦X⟧`-linear equivalence `TateTwist O u hu 0 M ≃ₗ[O⟦X⟧] M`. -/
def tateTwistZeroEquiv : TateTwist O u hu 0 M ≃ₗ[O⟦X⟧] M :=
  { toFun x := x.ofTateTwist, invFun m := toTateTwist O u hu 0 m, left_inv _ := rfl,
    right_inv _ := rfl, map_add' _ _ := rfl,
    map_smul' f x := by rw [RingHom.id_apply, ofTateTwist_smul, tateTwistAlgEquiv_zero_apply] }

/-- Applying `tateTwistZeroEquiv` yields `x.ofTateTwist`. -/
@[simp, grind =] theorem tateTwistZeroEquiv_apply (x : TateTwist O u hu 0 M) :
    tateTwistZeroEquiv O u hu M x = x.ofTateTwist := (rfl)

/-- Applying `(tateTwistZeroEquiv ...).symm` yields `toTateTwist O u hu 0 m`. -/
@[simp, grind =] theorem tateTwistZeroEquiv_symm_apply (m : M) :
    (tateTwistZeroEquiv O u hu M).symm m = toTateTwist O u hu 0 m := (rfl)

/-- Canonical `O⟦X⟧`-linear equivalence
`TateTwist O u hu j₁ (TateTwist O u hu j₂ M) ≃ₗ[O⟦X⟧] TateTwist O u hu (j₁ + j₂) M`. -/
def tateTwistAddEquiv (j₁ j₂ : ℤ) :
    TateTwist O u hu j₁ (TateTwist O u hu j₂ M) ≃ₗ[O⟦X⟧] TateTwist O u hu (j₁ + j₂) M :=
  { toFun x := toTateTwist O u hu (j₁ + j₂) x.ofTateTwist.ofTateTwist,
    invFun y := toTateTwist O u hu j₁ (toTateTwist O u hu j₂ y.ofTateTwist),
    left_inv _ := rfl, right_inv _ := rfl, map_add' _ _ := rfl,
    map_smul' f x := TateTwist.ext (by
      rw [RingHom.id_apply, ofTateTwist_toTateTwist, ofTateTwist_smul, ofTateTwist_smul,
        ofTateTwist_smul, ofTateTwist_toTateTwist, ← tateTwistAlgEquiv_add, add_comm j₂ j₁]) }

/-- Applying `tateTwistAddEquiv` unwraps two twists. -/
@[simp, grind =] theorem tateTwistAddEquiv_apply (j₁ j₂ : ℤ)
    (x : TateTwist O u hu j₁ (TateTwist O u hu j₂ M)) :
    tateTwistAddEquiv O u hu M j₁ j₂ x = toTateTwist O u hu (j₁ + j₂) x.ofTateTwist.ofTateTwist :=
  (rfl)

/-- Cancellation `TateTwist O u hu (-j) (TateTwist O u hu j M) ≃ₗ[O⟦X⟧] M`. -/
def tateTwistNegTateTwistEquiv : TateTwist O u hu (-j) (TateTwist O u hu j M) ≃ₗ[O⟦X⟧] M :=
  { toFun x := x.ofTateTwist.ofTateTwist,
    invFun m := toTateTwist O u hu (-j) (toTateTwist O u hu j m),
    left_inv _ := rfl, right_inv _ := rfl, map_add' _ _ := rfl,
    map_smul' f x := by
      rw [RingHom.id_apply, ofTateTwist_smul, ofTateTwist_smul, ← tateTwistAlgEquiv_add,
        add_neg_cancel, tateTwistAlgEquiv_zero_apply] }

variable {M} {N : Type*} [AddCommGroup N] [Module O⟦X⟧ N]

/-- Functorial `O⟦X⟧`-linear map induced on Tate twists by `φ : M →ₗ[O⟦X⟧] N`. -/
def TateTwist.map (φ : M →ₗ[O⟦X⟧] N) :
    TateTwist O u hu j M →ₗ[O⟦X⟧] TateTwist O u hu j N :=
  { toFun x := toTateTwist O u hu j (φ x.ofTateTwist),
    map_add' _ _ := TateTwist.ext (φ.map_add _ _), map_smul' _ _ := TateTwist.ext (φ.map_smul _ _) }

/-- Applying `TateTwist.map` to `x`. -/
@[simp, grind =] theorem TateTwist.map_apply (φ : M →ₗ[O⟦X⟧] N) (x : TateTwist O u hu j M) :
    TateTwist.map O u hu j φ x = toTateTwist O u hu j (φ x.ofTateTwist) := (rfl)

/-- `TateTwist.map` preserves injectivity. -/
theorem TateTwist.map_injective {φ : M →ₗ[O⟦X⟧] N} (hφ : Function.Injective φ) :
    Function.Injective (TateTwist.map O u hu j φ) := fun _ _ h ↦
  TateTwist.ext (hφ (congrArg TateTwist.ofTateTwist h))

/-- `TateTwist.map` preserves surjectivity. -/
theorem TateTwist.map_surjective {φ : M →ₗ[O⟦X⟧] N} (hφ : Function.Surjective φ) :
    Function.Surjective (TateTwist.map O u hu j φ) := fun y ↦
  let ⟨m, hm⟩ := hφ y.ofTateTwist; ⟨toTateTwist O u hu j m, TateTwist.ext hm⟩

/-- `TateTwist.map` preserves exactness. -/
theorem TateTwist.map_exact {P : Type*} [AddCommGroup P] [Module O⟦X⟧ P]
    {φ : M →ₗ[O⟦X⟧] N} {ψ : N →ₗ[O⟦X⟧] P} (h : Function.Exact φ ψ) :
    Function.Exact (TateTwist.map O u hu j φ) (TateTwist.map O u hu j ψ) := by
  rw [LinearMap.exact_iff] at h ⊢; ext x; simp only [LinearMap.mem_ker, LinearMap.mem_range,
    TateTwist.map_apply, TateTwist.ext_iff, ofTateTwist_toTateTwist, ofTateTwist_zero]
  exact ⟨fun hx ↦ let ⟨m, hm⟩ := LinearMap.mem_range.mp (h ▸ LinearMap.mem_ker.mpr hx)
      ⟨toTateTwist O u hu j m, hm⟩, fun ⟨y, hy⟩ ↦ LinearMap.mem_ker.mp (h ▸ ⟨y.ofTateTwist, hy⟩)⟩

variable (M)

/-- The annihilator of `TateTwist O u hu j M` is `(Module.annihilator O⟦X⟧ M).comap σ_j`. -/
theorem annihilator_tateTwist :
    Module.annihilator O⟦X⟧ (TateTwist O u hu j M) =
      (Module.annihilator O⟦X⟧ M).comap (tateTwistAlgEquiv O u hu j : O⟦X⟧ →+* O⟦X⟧) := by
  ext f; simp only [Module.mem_annihilator, Ideal.mem_comap]
  exact ⟨fun h m ↦ by simpa using congrArg TateTwist.ofTateTwist (h (toTateTwist O u hu j m)),
    fun h x ↦ TateTwist.ext (by simpa using h x.ofTateTwist)⟩

private theorem finite_tateTwist_of_finite [hM : Module.Finite O⟦X⟧ M] :
    Module.Finite O⟦X⟧ (TateTwist O u hu j M) := by
  classical
  obtain ⟨s, hs⟩ := hM.fg_top
  refine ⟨⟨s.image (toTateTwist O u hu j), eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
  rw [Finset.coe_image, ← toTateTwist_ofTateTwist O u hu j x]
  refine Submodule.span_induction (p := fun m _ ↦ toTateTwist O u hu j m ∈ Submodule.span O⟦X⟧
      ((toTateTwist O u hu j : M → TateTwist O u hu j M) '' (s : Set M)))
    (fun m hm ↦ Submodule.subset_span ⟨m, hm, rfl⟩) (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb) (fun f m _ hm ↦ by
      rw [show toTateTwist O u hu j (f • m) = tateTwistAlgEquiv O u hu (-j) f •
        toTateTwist O u hu j m by simp [smul_toTateTwist, ← tateTwistAlgEquiv_add]]
      exact Submodule.smul_mem _ _ hm) (hs ▸ Submodule.mem_top)

/-- If `M` is finitely generated over `O⟦X⟧`, then so is `TateTwist O u hu j M`. -/
instance instModuleFiniteTateTwist [Module.Finite O⟦X⟧ M] :
    Module.Finite O⟦X⟧ (TateTwist O u hu j M) := finite_tateTwist_of_finite O u hu j M

/-- `TateTwist O u hu j M` is finitely generated over `O⟦X⟧` if and only if `M` is. -/
@[simp, grind =] theorem moduleFinite_tateTwist_iff :
    Module.Finite O⟦X⟧ (TateTwist O u hu j M) ↔ Module.Finite O⟦X⟧ M := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ finite_tateTwist_of_finite O u hu j M⟩
  have _ := finite_tateTwist_of_finite O u hu (-j) (TateTwist O u hu j M)
  exact Module.Finite.equiv (tateTwistNegTateTwistEquiv O u hu j M)

private theorem isTorsion_tateTwist_of_isTorsion (hM : Module.IsTorsion O⟦X⟧ M) :
    Module.IsTorsion O⟦X⟧ (TateTwist O u hu j M) := fun x ↦ by
  obtain ⟨⟨a, ha⟩, hax⟩ := @hM x.ofTateTwist
  exact ⟨⟨tateTwistAlgEquiv O u hu (-j) a, tateTwistAlgEquiv_mem_nonZeroDivisors u hu (-j) ha⟩,
    TateTwist.ext (by simpa [Submonoid.smul_def, ← tateTwistAlgEquiv_add] using hax)⟩

/-- `TateTwist O u hu j M` is a torsion `O⟦X⟧`-module if and only if `M` is. -/
theorem isTorsion_tateTwist_iff :
    Module.IsTorsion O⟦X⟧ (TateTwist O u hu j M) ↔ Module.IsTorsion O⟦X⟧ M :=
  ⟨fun h ↦ (isTorsion_tateTwist_of_isTorsion O u hu (-j) _ h).of_surjective
      (tateTwistNegTateTwistEquiv O u hu j M).surjective,
   isTorsion_tateTwist_of_isTorsion O u hu j M⟩

private theorem isPseudoNull_tateTwist_of_isPseudoNull
    (hM : TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ M) :
    TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ (TateTwist O u hu j M) := by
  have _ : Module.Finite O⟦X⟧ M := hM.finite
  rw [TauCeti.Iwasawa.isPseudoNull_iff_annihilator] at hM ⊢; intro 𝔭 h𝔭
  rw [annihilator_tateTwist] at h𝔭
  let σe : O⟦X⟧ ≃+* O⟦X⟧ := (tateTwistAlgEquiv O u hu (-j)).toRingEquiv
  simpa [σe.height_comap] using hM ⟨𝔭.asIdeal.comap σe, Ideal.IsPrime.comap _⟩ fun f hf ↦ h𝔭 (by
    simpa [σe, ← tateTwistAlgEquiv_add] using hf)

/-- `TateTwist O u hu j M` is pseudo-null over `O⟦X⟧` if and only if `M` is. -/
@[simp, grind =] theorem isPseudoNull_tateTwist_iff :
    TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ (TateTwist O u hu j M) ↔
      TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ M :=
  ⟨fun h ↦ (isPseudoNull_tateTwist_of_isPseudoNull O u hu (-j) _ h).of_surjective
    (tateTwistNegTateTwistEquiv O u hu j M).toLinearMap (tateTwistNegTateTwistEquiv O u hu j
      M).surjective, isPseudoNull_tateTwist_of_isPseudoNull O u hu j M⟩

private theorem pseudoNullFree_tateTwist_of_pseudoNullFree [hM : PseudoNullFree O⟦X⟧ M] :
    PseudoNullFree O⟦X⟧ (TateTwist O u hu j M) := by
  rw [pseudoNullFree_iff]; intro P hP
  let e := ofTateTwistSemilinearEquiv O u hu j M; let eP := e.submoduleMap P
  let h_eq : (TateTwist O u hu (-j) ↥P) ≃ₗ[O⟦X⟧] ↥(P.map e.toLinearMap) :=
    { toFun x := eP x.ofTateTwist, invFun y := toTateTwist O u hu (-j) (eP.symm y),
      left_inv x := TateTwist.ext (eP.symm_apply_apply _), right_inv y := eP.apply_symm_apply y,
      map_add' _ _ := by simp, map_smul' f x := Subtype.ext <| by
        simp only [RingHom.id_apply, LinearEquiv.map_smulₛₗ, ofTateTwist_smul]
        change (tateTwistAlgEquiv O u hu j) ((tateTwistAlgEquiv O u hu (-j)) f) •
          (eP x.ofTateTwist : M) = f • (eP x.ofTateTwist : M)
        rw [← tateTwistAlgEquiv_add, add_neg_cancel, tateTwistAlgEquiv_zero_apply] }
  have hP' := ((isPseudoNull_tateTwist_iff O u hu (-j) ↥P).mpr hP).of_surjective
    h_eq.toLinearMap h_eq.surjective
  rw [Submodule.eq_bot_iff]; intro x hx
  exact e.injective (by simpa using ((pseudoNullFree_iff.mp hM) _ hP' ▸
    Submodule.mem_map_of_mem hx : e x ∈ (⊥ : Submodule _ _)))

/-- `TateTwist O u hu j M` is pseudo-null-free over `O⟦X⟧` if and only if `M` is. -/
@[simp, grind =] theorem pseudoNullFree_tateTwist_iff :
    PseudoNullFree O⟦X⟧ (TateTwist O u hu j M) ↔ PseudoNullFree O⟦X⟧ M := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ pseudoNullFree_tateTwist_of_pseudoNullFree O u hu j M⟩
  have hneg := pseudoNullFree_tateTwist_of_pseudoNullFree O u hu (-j) (TateTwist O u hu j M)
  exact (pseudoNullFree_iff_of_linearEquiv (tateTwistNegTateTwistEquiv O u hu j M)).mp hneg

/-- **Characteristic ideal of a Tate twist**:
`charIdeal O⟦X⟧ (TateTwist O u hu j M) = (charIdeal O⟦X⟧ M).comap σ_j`. -/
theorem charIdeal_tateTwist : TauCeti.Iwasawa.charIdeal O⟦X⟧ (TateTwist O u hu j M) =
    (TauCeti.Iwasawa.charIdeal O⟦X⟧ M).comap (tateTwistAlgEquiv O u hu j : O⟦X⟧ →+* O⟦X⟧) :=
  (ofTateTwistSemilinearEquiv O u hu j M).charIdeal_eq_comap

/-- **Characteristic ideal of a Tate twist as a pushforward**:
`charIdeal O⟦X⟧ (TateTwist O u hu j M) = (charIdeal O⟦X⟧ M).map σ_{-j}`. -/
theorem charIdeal_tateTwist_eq_map : TauCeti.Iwasawa.charIdeal O⟦X⟧ (TateTwist O u hu j M) =
    (TauCeti.Iwasawa.charIdeal O⟦X⟧ M).map (tateTwistAlgEquiv O u hu (-j) : O⟦X⟧ →+* O⟦X⟧) := by
  rw [charIdeal_tateTwist]
  let σe : O⟦X⟧ ≃+* O⟦X⟧ := (tateTwistAlgEquiv O u hu (-j)).toRingEquiv
  rw [show (tateTwistAlgEquiv O u hu j : O⟦X⟧ →+* O⟦X⟧) = (σe.symm : O⟦X⟧ →+* O⟦X⟧) by
    ext1 f; simp [σe]]
  exact Ideal.comap_symm σe

end TateTwistBase

section DVRTransformations

variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O) (j : ℤ)
  (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M]

private lemma primeSpectrum_comap_tateTwist_verticalPrime :
    PrimeSpectrum.comap (tateTwistAlgEquiv O u hu j : O⟦X⟧ →+* O⟦X⟧)
      (TauCeti.Iwasawa.verticalPrime O) = TauCeti.Iwasawa.verticalPrime O := by
  apply PrimeSpectrum.ext; ext f
  simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, TauCeti.Iwasawa.mem_verticalPrime_iff,
    ← IsLocalRing.residue_eq_zero_iff, ← PowerSeries.coeff_map]
  exact ⟨fun hf n ↦ map_residue_tateTwistAlgEquiv u hu j f ▸ hf n,
    fun hf n ↦ (map_residue_tateTwistAlgEquiv u hu j f).symm ▸ hf n⟩

private noncomputable def torsionTateTwistSemilinearEquiv :
    Submodule.torsion O⟦X⟧ (TateTwist O u hu j M) ≃ₛₗ[(tateTwistAlgEquiv O u hu j :
      O⟦X⟧ →+* O⟦X⟧)] Submodule.torsion O⟦X⟧ M :=
  { toFun x := ⟨x.1.ofTateTwist, by
      obtain ⟨⟨_, ha⟩, hax⟩ := (Submodule.mem_torsion_iff x.1).mp x.2
      exact (Submodule.mem_torsion_iff _).mpr ⟨⟨_, tateTwistAlgEquiv_mem_nonZeroDivisors u hu j ha⟩,
        by simpa [Submonoid.smul_def] using congrArg TateTwist.ofTateTwist hax⟩⟩,
    invFun y := ⟨toTateTwist O u hu j y.1, by
      obtain ⟨⟨_, ha⟩, hay⟩ := (Submodule.mem_torsion_iff y.1).mp y.2
      exact (Submodule.mem_torsion_iff _).mpr ⟨⟨_,
        tateTwistAlgEquiv_mem_nonZeroDivisors u hu (-j) ha⟩, TateTwist.ext (by
          simpa [Submonoid.smul_def, ← tateTwistAlgEquiv_add] using hay)⟩⟩,
    left_inv _ := Subtype.ext (TateTwist.ext rfl), right_inv _ := Subtype.ext rfl,
    map_add' _ _ := rfl, map_smul' _ _ := rfl }

/-- **Invariance of $\mu$-invariant under Tate twist**:
`muInvariant O (TateTwist O u hu j M) = muInvariant O M`. -/
@[simp, grind =] theorem muInvariant_tateTwist :
    TauCeti.Iwasawa.muInvariant O (TateTwist O u hu j M) = TauCeti.Iwasawa.muInvariant O M := by
  have hchar := (torsionTateTwistSemilinearEquiv O u hu j M).charDivisor_apply_comap
    (TauCeti.Iwasawa.verticalPrime O)
  rw [primeSpectrum_comap_tateTwist_verticalPrime] at hchar
  rw [TauCeti.Iwasawa.muInvariant_def, TauCeti.Iwasawa.muInvariant_def, hchar]

end DVRTransformations

section TateTwistCharPolyDefs

variable (O : Type*) [CommRing O] (u : Oˣ) (j : ℤ)

/-- The monic distinguished polynomial obtained by Tate-twisting `P : O[X]` by `j : ℤ`:
`((u ^ j : Oˣ) : O) ^ P.natDegree * P.comp ((u ^ (-j) - 1) + u ^ (-j) * X)`. -/
noncomputable def tateTwistCharPoly (P : O[X]) : O[X] :=
  Polynomial.C (((u ^ j : Oˣ) : O) ^ P.natDegree) *
    P.comp (Polynomial.C (((u ^ (-j) : Oˣ) : O) - 1) +
      Polynomial.C ((u ^ (-j) : Oˣ) : O) * Polynomial.X)

/-- Definitional expansion of `NumberTheory.IwasawaTateTwistFitting.tateTwistCharPoly`. -/
theorem tateTwistCharPoly_def (P : O[X]) : tateTwistCharPoly O u j P =
    Polynomial.C (((u ^ j : Oˣ) : O) ^ P.natDegree) * P.comp
      (Polynomial.C (((u ^ (-j) : Oˣ) : O) - 1) +
        Polynomial.C ((u ^ (-j) : Oˣ) : O) * Polynomial.X) := (rfl)

/-- `tateTwistCharPoly` preserves the degree of any polynomial `P : O[X]`. -/
theorem natDegree_tateTwistCharPoly [Nontrivial O] [NoZeroDivisors O] (P : O[X]) :
    (tateTwistCharPoly O u j P).natDegree = P.natDegree := by
  have hq : (Polynomial.C (((u ^ (-j) : Oˣ) : O) - 1) +
      Polynomial.C ((u ^ (-j) : Oˣ) : O) * Polynomial.X).natDegree = 1 := by
    rw [add_comm,
      Polynomial.natDegree_add_C]; exact Polynomial.natDegree_C_mul_X _ (Units.ne_zero _)
  rw [tateTwistCharPoly_def, Polynomial.natDegree_C_mul (pow_ne_zero _ (Units.ne_zero _)),
    Polynomial.natDegree_comp, hq, mul_one]

/-- `tateTwistCharPoly` preserves monicity. -/
theorem monic_tateTwistCharPoly [Nontrivial O] [NoZeroDivisors O] {P : O[X]} (hP : P.Monic) :
    (tateTwistCharPoly O u j P).Monic := by
  have hq_lead : (Polynomial.C (((u ^ (-j) : Oˣ) : O) - 1) +
      Polynomial.C ((u ^ (-j) : Oˣ) : O) * Polynomial.X).leadingCoeff = ((u ^ (-j) : Oˣ) : O) := by
    rw [Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_C_le.trans_lt
      (by rw [Polynomial.degree_C_mul_X (Units.ne_zero _)]; simp)), Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X, mul_one]
  rw [Polynomial.Monic.def, tateTwistCharPoly_def, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_comp (by
      rw [add_comm, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ (Units.ne_zero _)]
      exact one_ne_zero), hP.leadingCoeff, one_mul, hq_lead, ← mul_pow, ← Units.val_mul,
    ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_pow]

/-- `tateTwistCharPoly` preserves the property of being distinguished at `maximalIdeal O`. -/
theorem isDistinguishedAt_tateTwistCharPoly [IsLocalRing O] [NoZeroDivisors O]
    (hu : (u : O) - 1 ∈ maximalIdeal O) {P : O[X]} (hP : P.IsDistinguishedAt (maximalIdeal O)) :
    (tateTwistCharPoly O u j P).IsDistinguishedAt (maximalIdeal O) := by
  refine ⟨⟨fun {n} hn ↦ ?_⟩, monic_tateTwistCharPoly O u j hP.monic⟩
  rw [natDegree_tateTwistCharPoly] at hn
  rw [← IsLocalRing.residue_eq_zero_iff, ← Polynomial.coeff_map]
  have hres_P : Polynomial.map (IsLocalRing.residue O) P = Polynomial.X ^ P.natDegree := by
    ext k; rw [Polynomial.coeff_map, Polynomial.coeff_X_pow]; split_ifs with hkn
    · subst hkn; rw [Polynomial.coeff_natDegree, hP.monic.leadingCoeff, map_one]
    · by_cases hklt : k < P.natDegree
      · rw [IsLocalRing.residue_eq_zero_iff]; exact hP.toIsWeaklyEisensteinAt.mem hklt
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne (not_lt.mp hklt)
          (Ne.symm hkn)), map_zero]
  rw [tateTwistCharPoly_def, Polynomial.map_mul, Polynomial.map_C, map_pow,
    residue_zpow_eq_one hu j, one_pow, map_one, one_mul, Polynomial.map_comp, Polynomial.map_add,
    Polynomial.map_C, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, map_sub, map_one,
    residue_zpow_eq_one hu (-j), sub_self, map_zero, zero_add, map_one, one_mul, hres_P,
    Polynomial.X_pow_comp, Polynomial.coeff_X_pow, ite_eq_right_iff]
  exact fun hEq ↦ absurd hEq (Nat.ne_of_lt hn)

/-- Viewing `tateTwistCharPoly O u j P` in `O⟦X⟧` equals `C ((u ^ j)^deg P) * σ_{-j}(P)`. -/
theorem coe_tateTwistCharPoly [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
    (hu : (u : O) - 1 ∈ maximalIdeal O) (P : O[X]) : (tateTwistCharPoly O u j P : O⟦X⟧) =
      PowerSeries.C (((u ^ j : Oˣ) : O) ^ P.natDegree) *
        tateTwistAlgEquiv O u hu (-j) (P : O⟦X⟧) := by
  rw [tateTwistCharPoly_def, Polynomial.coe_mul, Polynomial.coe_C, tateTwistAlgEquiv_coe_poly]
  have h1 := PowerSeries.algHom_coe_eq_aeval (AlgHom.id O O⟦X⟧) (P.comp (Polynomial.C
    (((u ^ (-j) : Oˣ) : O) - 1) + Polynomial.C ((u ^ (-j) : Oˣ) : O) * Polynomial.X))
  simp only [AlgHom.id_apply, Polynomial.aeval_comp] at h1
  congr 1; rw [h1]; congr 1; simp [tateTwistSubstParam_def]

end TateTwistCharPolyDefs

section DVRCharPolyAndLambda

variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O) (j : ℤ)
  (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M]

/-- **Characteristic polynomial of a Tate twist**:
`charPoly O (TateTwist O u hu j M) = tateTwistCharPoly O u j (charPoly O M)`. -/
theorem charPoly_tateTwist (hM : Module.IsTorsion O⟦X⟧ M) :
    TauCeti.Iwasawa.charPoly O (TateTwist O u hu j M) =
      tateTwistCharPoly O u j (TauCeti.Iwasawa.charPoly O M) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hch1 := TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly hϖ
    ((isTorsion_tateTwist_iff O u hu j M).mpr hM)
  rw [charIdeal_tateTwist_eq_map, TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly hϖ hM,
    Ideal.map_span, Set.image_singleton] at hch1
  let d := (TauCeti.Iwasawa.charPoly O M).natDegree
  have hgen : (tateTwistAlgEquiv O u hu (-j)) (PowerSeries.C (ϖ ^ TauCeti.Iwasawa.muInvariant O M) *
      (TauCeti.Iwasawa.charPoly O M : O⟦X⟧)) = PowerSeries.C (ϖ ^ TauCeti.Iwasawa.muInvariant O M) *
      (PowerSeries.C (((u ^ (-j) : Oˣ) : O) ^ d) *
        (tateTwistCharPoly O u j (TauCeti.Iwasawa.charPoly O M) : O⟦X⟧)) := by
    symm; rw [coe_tateTwistCharPoly O u j hu,
      ← mul_assoc (PowerSeries.C (((u ^ (-j) : Oˣ) : O) ^ d)), ← map_mul, ← mul_pow,
      ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_pow, map_one,
      one_mul, map_mul, tateTwistAlgEquiv_C]
  obtain ⟨v, hv⟩ := Ideal.span_singleton_eq_span_singleton.mp
    (hch1.symm.trans (congrArg (fun x ↦ Ideal.span {x}) hgen))
  let v₁ : O⟦X⟧ˣ := Units.map (PowerSeries.C : O →+* O⟦X⟧).toMonoidHom ((u ^ (-j) : Oˣ) ^ d)
  have hv' := congrArg (· * ((v⁻¹ : O⟦X⟧ˣ) : O⟦X⟧)) hv.symm
  simp only [mul_assoc, Units.mul_inv, mul_one] at hv'
  exact (PowerSeries.C_pow_mul_unit_mul_inj (u := 1) (u' := v₁ * v⁻¹) hϖ
    TauCeti.Iwasawa.isDistinguishedAt_charPoly
    (isDistinguishedAt_tateTwistCharPoly O u j hu TauCeti.Iwasawa.isDistinguishedAt_charPoly) |>.mp
    (by
      rw [Units.val_one, mul_one, ← hv', Units.val_mul,
        show (v₁ : O⟦X⟧) = PowerSeries.C (((u ^ (-j) : Oˣ) : O) ^ d) by
          change PowerSeries.C (((u ^ (-j) : Oˣ) ^ d : Oˣ) : O) = _; rw [Units.val_pow_eq_pow_val]]
      ring)).2.2

/-- **Invariance of $\lambda$-invariant under Tate twist**:
`lambdaInvariant O (TateTwist O u hu j M) = lambdaInvariant O M`. -/
@[simp, grind =] theorem lambdaInvariant_tateTwist :
    TauCeti.Iwasawa.lambdaInvariant O (TateTwist O u hu j M) =
      TauCeti.Iwasawa.lambdaInvariant O M := by
  let eT := torsionTateTwistSemilinearEquiv O u hu j M
  have hT_tor : Module.IsTorsion O⟦X⟧ (Submodule.torsion O⟦X⟧ M) := fun y ↦
    ⟨_, Subtype.ext ((Submodule.mem_torsion_iff y.1).mp y.2).choose_spec⟩
  have h_eq : TateTwist O u hu j (Submodule.torsion O⟦X⟧ M) ≃ₗ[O⟦X⟧]
      Submodule.torsion O⟦X⟧ (TateTwist O u hu j M) :=
    { toFun x := eT.symm x.ofTateTwist, invFun y := toTateTwist O u hu j (eT y),
      left_inv x := TateTwist.ext (eT.apply_symm_apply x.ofTateTwist),
      right_inv y := eT.symm_apply_apply y, map_add' _ _ := by simp,
      map_smul' f x := by
        rw [RingHom.id_apply]; change eT.symm (tateTwistAlgEquiv O u hu j f • x.ofTateTwist) = _
        rw [LinearEquiv.map_smulₛₗ]
        exact congrArg (· • _) ((tateTwistAlgEquiv O u hu j).symm_apply_apply f) }
  rw [← TauCeti.Iwasawa.lambdaInvariant_torsion, ← h_eq.lambdaInvariant_eq,
    TauCeti.Iwasawa.lambdaInvariant_def, charPoly_tateTwist O u hu j _ hT_tor,
    natDegree_tateTwistCharPoly, ← TauCeti.Iwasawa.lambdaInvariant_def,
    TauCeti.Iwasawa.lambdaInvariant_torsion]

end DVRCharPolyAndLambda

end TateTwistModule

/-! ### 3. Concrete `[Nontrivial]` Witness over `ℤ_[p]⟦X⟧` -/

section PadicWitness

/-- **Concrete `[Nontrivial]` Tate-twist action witness over $\mathbb{Z}_p\llbracket X
\rrbracket$.** For every prime $p$, principal unit $u = 1 + p \in \mathbb{Z}_p^\times$, and
$M = \mathbb{Z}_p\llbracket X \rrbracket / (X^2 + p)$, every twist $M(j)$ ($j \in \mathbb{Z}$) is
nontrivial, torsion, and pseudo-null-free with $\mu(M(j)) = 0$, $\lambda(M(j)) = 2$,
characteristic polynomial $F_{M(j)} = (X^2 + p)^{(j)}$, and characteristic ideal
$\mathrm{char}_\Lambda(M(j)) = (\sigma_{-j}(X^2 + p))$. -/
theorem padicInt_tateTwistAction_witness (p : ℕ) [Fact p.Prime] :
    let u : ℤ_[p]ˣ := (TauCeti.unitsPrincipalMk (f := 1) (v := 1 + (p : ℤ_[p]))
      (by decide) ⟨1, by simp⟩ : ℤ_[p]ˣ)
    let hu : (u : ℤ_[p]) - 1 ∈ maximalIdeal ℤ_[p] := by
      rw [TauCeti.coe_unitsPrincipalMk, add_sub_cancel_left, PadicInt.maximalIdeal_eq_span_p]
      exact Ideal.subset_span rfl
    let P : ℤ_[p][X] := Polynomial.X ^ 2 + Polynomial.C (p : ℤ_[p])
    let M : Type := ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[p]⟦X⟧)}
    ∀ j : ℤ,
      Nontrivial (TateTwist ℤ_[p] u hu j M) ∧
        Module.IsTorsion ℤ_[p]⟦X⟧ (TateTwist ℤ_[p] u hu j M) ∧
        PseudoNullFree ℤ_[p]⟦X⟧ (TateTwist ℤ_[p] u hu j M) ∧
        TauCeti.Iwasawa.muInvariant ℤ_[p] (TateTwist ℤ_[p] u hu j M) = 0 ∧
        TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (TateTwist ℤ_[p] u hu j M) = 2 ∧
        TauCeti.Iwasawa.charPoly ℤ_[p] (TateTwist ℤ_[p] u hu j M) = tateTwistCharPoly ℤ_[p] u j P ∧
        TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (TateTwist ℤ_[p] u hu j M) =
          Ideal.span {tateTwistAlgEquiv ℤ_[p] u hu (-j) (P : ℤ_[p]⟦X⟧)} := by
  intro u hu P M j
  have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hP_monic : P.Monic := by
    nontriviality ℤ_[p]
    exact (Polynomial.monic_X_pow 2).add_of_left
      (Polynomial.degree_C_le.trans_lt (by rw [Polynomial.degree_X_pow]; decide))
  have hP_deg2 : P.natDegree = 2 := by
    nontriviality ℤ_[p]
    simpa [P] using Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by simp : (Polynomial.C (p : ℤ_[p])).natDegree < (Polynomial.X ^ 2 : ℤ_[p][X]).natDegree)
  have hP_eis : P.IsEisensteinAt (maximalIdeal ℤ_[p]) := by
    refine hP_monic.isEisensteinAt_of_mem_of_notMem (maximalIdeal.isMaximal _).ne_top
      (fun {k} hk ↦ ?_) (fun h2 ↦ ?_)
    · rw [hP_deg2] at hk
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · simp [P, PadicInt.irreducible_p.maximalIdeal_eq]
      · simp [P, zero_mem]
    · rw [PadicInt.irreducible_p.maximalIdeal_eq, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton] at h2
      obtain ⟨c, hc⟩ := h2
      have hpc : (p : ℤ_[p]) * 1 = (p : ℤ_[p]) * ((p : ℤ_[p]) * c) := by
        simpa [P, sq, mul_assoc] using hc
      exact PadicInt.irreducible_p.not_isUnit
        (isUnit_iff_exists_inv.mpr ⟨c, (mul_left_cancel₀ hp_ne hpc).symm⟩)
  have hP_dist : P.IsDistinguishedAt (maximalIdeal ℤ_[p]) :=
    ⟨hP_eis.isWeaklyEisensteinAt, hP_monic⟩
  have hP_irr : Irreducible P := hP_eis.irreducible (maximalIdeal.isMaximal _).isPrime
    hP_monic.isPrimitive (by rw [hP_deg2]; decide)
  have hP_ne : (P : ℤ_[p]⟦X⟧) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (PowerSeries.coeff (R := ℤ_[p]) 2) h0; simp [P] at h1
  have hP_prime : (Ideal.span {(P : ℤ_[p]⟦X⟧)}).IsPrime :=
    (Ideal.span_singleton_prime hP_ne).mpr (hP_dist.prime_coe_iff.mpr hP_irr.prime)
  have hhtP : (Ideal.span {(P : ℤ_[p]⟦X⟧)}).height = 1 :=
    (PowerSeries.height_eq_one_iff_of_isDiscreteValuationRing PadicInt.irreducible_p _).mpr
      (Or.inr ⟨P, hP_dist, hP_irr, rfl⟩)
  have : Nontrivial M := Ideal.Quotient.nontrivial_iff.mpr hP_prime.ne_top
  have hM_tor : Module.IsTorsion ℤ_[p]⟦X⟧ M := Ideal.isTorsion_quotient_of_mem
    (Ideal.mem_span_singleton_self _) (mem_nonZeroDivisors_of_ne_zero hP_ne)
  have hM_pnf : PseudoNullFree ℤ_[p]⟦X⟧ M := pseudoNullFree_quotient_of_height_le_one hhtP.le
  have hM_mu : TauCeti.Iwasawa.muInvariant ℤ_[p] M = 0 :=
    TauCeti.Iwasawa.muInvariant_quotient_eq_zero fun hle ↦
      TauCeti.Iwasawa.coe_notMem_verticalPrime_of_monic hP_monic
        (hle (Ideal.mem_span_singleton_self _))
  have hM_lam : TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M = 2 := by
    have h := TauCeti.Iwasawa.lambdaInvariant_quotient_span_pow hP_dist hP_irr 1
    rwa [pow_one, one_mul, hP_deg2] at h
  have hM_cp : TauCeti.Iwasawa.charPoly ℤ_[p] M = P := by
    have h := TauCeti.Iwasawa.charPoly_quotient_span_pow hP_dist hP_irr 1; rwa [pow_one] at h
  have : UniqueFactorizationMonoid ℤ_[p]⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  have hM_ci : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M = Ideal.span {(P : ℤ_[p]⟦X⟧)} :=
    TauCeti.Iwasawa.charIdeal_quotient_span_singleton hP_ne
  refine ⟨inferInstance, (isTorsion_tateTwist_iff ℤ_[p] u hu j M).mpr hM_tor,
    (pseudoNullFree_tateTwist_iff ℤ_[p] u hu j M).mpr hM_pnf,
    by rw [muInvariant_tateTwist, hM_mu], by rw [lambdaInvariant_tateTwist, hM_lam],
    by rw [charPoly_tateTwist ℤ_[p] u hu j M hM_tor, hM_cp],
    by rw [charIdeal_tateTwist_eq_map, hM_ci, Ideal.map_span, Set.image_singleton]; rfl⟩

end PadicWitness

end NumberTheory.IwasawaTateTwistFitting
