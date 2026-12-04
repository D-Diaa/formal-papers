/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
public import PaperLib.NumberTheory.GaloisDeformation.ThornePatching.UnitaryHeckeAlgebra
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.ChenevierDeterminantLift
public import PaperLib.RingTheory.Frobenius.Arithmetic

import PaperLib.NumberTheory.Chebotarev.Representation
import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.BiquadraticSimilitudeDescent
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree.NaturalDensity
import TauCeti.NumberTheory.NumberField.Frobenius.Restriction

/-!
# Compact $p$-Adic Hecke Rings, Closed Spectral Embeddings, and Split-Prime Chebotarev Density

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), develops the foundational
commutative algebra, $p$-adic module topology, and Krull-topology Chebotarev density needed to
construct continuous $p$-adic Hecke-valued Galois pseudorepresentations and their residual
Eisenstein reductions (Chenevier 2014; Bellaiche--Chenevier 2009; Thorne 2012):

1. **Compact $p$-Adic Hecke Rings and Closed Spectral Embeddings (§1)**:
   `PadicHeckeRing`, `padicHeckeRingCommEquiv`, `padicHeckeOfInt`, `padicHeckeOfInt_apply`,
   `padicHeckeModuleTopology`, `padicHeckeSpectralEmbed`, `padicHeckeSpectralEmbed_apply`,
   `continuous_linearMap_from_padicHecke`,
   `padicHeckeRing_finite_free_flat_reduced_and_closedEmbedding`, and
   `padicHeckeRing_quotMaximal_finite_and_continuous_mk`.
2. **Unconditional Krull-Topology Density of Split-Prime Frobenius Loci (§2)**:
   `splitPrimeFrobLocus` and `dense_splitPrimeFrobLocus_and_geom`. -/

public section
noncomputable section

open Filter Ideal IsDedekindDomain Matrix Module NumberField TauCeti
open PaperLib PaperLib.GaloisRepresentation
open PaperLib.NumberTheory.GaloisDeformation.ThornePatching.UnitaryHeckeAlgebra
open PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
open scoped BigOperators NumberField Pointwise TensorProduct Topology

namespace PaperLib.NumberTheory.GaloisDeformation.ThornePatching

private lemma ratTensor_clear_denom {𝕋 : Type*} [CommRing 𝕋] [Module.Finite ℤ 𝕋] [Module.Free ℤ 𝕋]
    (x : ℚ ⊗[ℤ] 𝕋) :
    ∃ (d : ℕ) (t : 𝕋), 0 < d ∧ (d : ℚ) • x = 1 ⊗ₜ[ℤ] t := by
  let b := Module.Free.chooseBasis ℤ 𝕋
  let bQ := b.baseChange ℚ
  let d : ℕ := ∏ i : Module.Free.ChooseBasisIndex ℤ 𝕋, (bQ.repr x i).den
  have hd_pos : 0 < d := Finset.prod_pos fun i _ ↦ (bQ.repr x i).pos
  have hd_mul_int : ∀ i, ∃ n : ℤ, (d : ℚ) * (bQ.repr x i) = (n : ℚ) := fun i ↦ by
    have hdvd : (bQ.repr x i).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨(bQ.repr x i).num * (k : ℤ), ?_⟩
    have hq := (bQ.repr x i).mul_den_eq_num
    calc (d : ℚ) * bQ.repr x i
        = (k : ℚ) * (bQ.repr x i * ((bQ.repr x i).den : ℚ)) := by
          rw [hk, Nat.cast_mul]; ring
      _ = (k : ℚ) * ((bQ.repr x i).num : ℚ) := by rw [hq]
      _ = (((bQ.repr x i).num * (k : ℤ) : ℤ) : ℚ) := by push_cast; ring
  choose coeff hcoeff using hd_mul_int
  refine ⟨d, ∑ i, coeff i • b i, hd_pos, ?_⟩
  apply bQ.repr.injective
  ext i
  have h1 : (1 : ℚ) ⊗ₜ[ℤ] (∑ j, coeff j • b j) = ∑ j, (coeff j : ℚ) • bQ j := by
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      ← TensorProduct.smul_tmul, zsmul_eq_mul, mul_one]
  change bQ.coord i ((d : ℚ) • x) = bQ.coord i ((1 : ℚ) ⊗ₜ[ℤ] (∑ j, coeff j • b j))
  rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, hcoeff i, h1, map_sum]
  simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

private lemma ratTensor_includeRight_injective {𝕋 : Type*} [CommRing 𝕋]
    [Module.Finite ℤ 𝕋] [Module.Free ℤ 𝕋] :
    Function.Injective (Algebra.TensorProduct.includeRight : 𝕋 →ₐ[ℤ] ℚ ⊗[ℤ] 𝕋) := by
  let b := Module.Free.chooseBasis ℤ 𝕋
  let bQ := b.baseChange ℚ
  intro t₁ t₂ h
  apply b.repr.injective
  ext i
  have hrepr : ∀ t : 𝕋, bQ.repr ((1 : ℚ) ⊗ₜ[ℤ] t) i = (b.repr t i : ℚ) := fun t ↦ by
    have hsum : (1 : ℚ) ⊗ₜ[ℤ] t = ∑ j, (b.repr t j : ℚ) • bQ j := by
      conv_lhs => rw [← b.sum_repr t]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
        ← TensorProduct.smul_tmul, zsmul_eq_mul, mul_one]
    change bQ.coord i ((1 : ℚ) ⊗ₜ[ℤ] t) = (b.repr t i : ℚ)
    rw [hsum, map_sum]
    simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hQ : (b.repr t₁ i : ℚ) = (b.repr t₂ i : ℚ) := by
    rw [← hrepr t₁, ← hrepr t₂]
    exact congrArg (fun z ↦ bQ.repr z i) h
  exact Int.cast_injective hQ

private theorem isReduced_ratTensor_of_free_reduced (𝕋 : Type*) [CommRing 𝕋] [IsReduced 𝕋]
    [Module.Finite ℤ 𝕋] [Module.Free ℤ 𝕋] :
    IsReduced (ℚ ⊗[ℤ] 𝕋) ∧
      FiniteDimensional ℚ (ℚ ⊗[ℤ] 𝕋) ∧
      Module.finrank ℚ (ℚ ⊗[ℤ] 𝕋) = Module.finrank ℤ 𝕋 := by
  let b := Module.Free.chooseBasis ℤ 𝕋
  let bQ := b.baseChange ℚ
  have hfd : FiniteDimensional ℚ (ℚ ⊗[ℤ] 𝕋) := Module.Finite.of_basis bQ
  have hrank : Module.finrank ℚ (ℚ ⊗[ℤ] 𝕋) = Module.finrank ℤ 𝕋 := by
    rw [Module.finrank_eq_card_basis bQ, Module.finrank_eq_card_basis b]
  have hred : IsReduced (ℚ ⊗[ℤ] 𝕋) := ⟨fun x ⟨n, hn⟩ ↦ by
    obtain ⟨d, t, hd_pos, hdt⟩ := ratTensor_clear_denom x
    have hpow : (1 : ℚ) ⊗ₜ[ℤ] (t ^ n) = 0 := by
      have h1 : ((1 : ℚ) ⊗ₜ[ℤ] t) ^ n = (1 : ℚ) ⊗ₜ[ℤ] (t ^ n) := by simp
      rw [← h1, ← hdt, smul_pow, hn, smul_zero]
    have htn : t ^ n = 0 := ratTensor_includeRight_injective (by simpa using hpow)
    have ht0 : t = 0 := IsReduced.eq_zero t ⟨n, htn⟩
    rw [ht0, TensorProduct.tmul_zero] at hdt
    exact (smul_eq_zero.mp hdt).resolve_left (Nat.cast_ne_zero.mpr hd_pos.ne')⟩
  exact ⟨hred, hfd, hrank⟩


/-! ### Section 1: Compact `p`-Adic Hecke Rings and Closed Spectral Embeddings -/

section PadicHeckeRingTopology

/-- The $p$-adic Hecke ring $\mathbb{T}_\ell := \mathbb{Z}_\ell \otimes_{\mathbb{Z}} \mathbb{T}$,
endowed with its canonical `CommRing` and `Algebra ℤ_[ℓ]` structures. -/
abbrev PadicHeckeRing (𝕋 : Type*) [CommRing 𝕋] (ℓ : ℕ) [Fact ℓ.Prime] : Type _ :=
  ℤ_[ℓ] ⊗[ℤ] 𝕋

/-- Canonical ring isomorphism $\mathbb{Z}_\ell \otimes_{\mathbb{Z}} \mathbb{T} \simeq
\mathbb{T} \otimes_{\mathbb{Z}} \mathbb{Z}_\ell$. -/
@[expose] def padicHeckeRingCommEquiv (𝕋 : Type*) [CommRing 𝕋] (ℓ : ℕ) [Fact ℓ.Prime] :
    PadicHeckeRing 𝕋 ℓ ≃+* (𝕋 ⊗[ℤ] ℤ_[ℓ]) :=
  (Algebra.TensorProduct.comm ℤ ℤ_[ℓ] 𝕋).toRingEquiv

/-- Canonical integral inclusion $\mathbb{T} \to \mathbb{Z}_\ell \otimes_{\mathbb{Z}} \mathbb{T}$,
$t \mapsto 1 \otimes t$. -/
@[expose] def padicHeckeOfInt (𝕋 : Type*) [CommRing 𝕋] (ℓ : ℕ) [Fact ℓ.Prime] :
    𝕋 →ₐ[ℤ] PadicHeckeRing 𝕋 ℓ :=
  Algebra.TensorProduct.includeRight

/-- Evaluation formula `padicHeckeOfInt 𝕋 ℓ t = 1 ⊗ₜ[ℤ] t`. -/
@[simp] theorem padicHeckeOfInt_apply (𝕋 : Type*) [CommRing 𝕋] (ℓ : ℕ) [Fact ℓ.Prime] (t : 𝕋) :
    padicHeckeOfInt 𝕋 ℓ t = (1 : ℤ_[ℓ]) ⊗ₜ[ℤ] t := rfl

/-- Canonical compact Hausdorff $\mathbb{Z}_\ell$-module topology on `PadicHeckeRing 𝕋 ℓ` induced
by the finite free $\mathbb{Z}_\ell$-basis `(Module.Free.chooseBasis ℤ 𝕋).baseChange ℤ_[ℓ]`. -/
@[expose, instance_reducible] def padicHeckeModuleTopology (𝕋 : Type*) [CommRing 𝕋]
    [Module.Finite ℤ 𝕋] [Module.Free ℤ 𝕋] (ℓ : ℕ) [Fact ℓ.Prime] :
    TopologicalSpace (PadicHeckeRing 𝕋 ℓ) :=
  TopologicalSpace.induced ((Module.Free.chooseBasis ℤ 𝕋).baseChange ℤ_[ℓ]).equivFun inferInstance

/-- Canonical $\mathbb{Z}_\ell$-algebra spectral embedding into the product over all
$\sigma : K_f(j) \hookrightarrow \overline{\mathbb{Q}}_\ell$. -/
@[expose] def padicHeckeSpectralEmbed (𝕋 : Type*) [CommRing 𝕋] (ℓ : ℕ) [Fact ℓ.Prime]
    {s : ℕ} (K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ))
    (π : ∀ j : Fin s, 𝕋 →+* 𝓞 (K_f j)) :
    PadicHeckeRing 𝕋 ℓ →ₐ[ℤ_[ℓ]] ((Σ j : Fin s, K_f j →ₐ[ℚ] PadicAlgCl ℓ) → PadicAlgCl ℓ) :=
  Algebra.TensorProduct.lift (Algebra.ofId ℤ_[ℓ] _)
    { toFun := fun t p ↦ p.2 (algebraMap (𝓞 (K_f p.1)) (K_f p.1) (π p.1 t))
      map_one' := funext fun _ ↦ by simp
      map_mul' := fun _ _ ↦ funext fun _ ↦ by simp
      map_zero' := funext fun _ ↦ by simp
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp
      commutes' := fun _ ↦ funext fun _ ↦ by simp } (fun _ _ ↦ Commute.all _ _)

/-- Evaluation formula for `padicHeckeSpectralEmbed` on `a ⊗ₜ[ℤ] t`. -/
@[simp] theorem padicHeckeSpectralEmbed_apply (𝕋 : Type*) [CommRing 𝕋] (ℓ : ℕ) [Fact ℓ.Prime]
    {s : ℕ} (K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ))
    (π : ∀ j : Fin s, 𝕋 →+* 𝓞 (K_f j))
    (a : ℤ_[ℓ]) (t : 𝕋) (p : Σ j : Fin s, K_f j →ₐ[ℚ] PadicAlgCl ℓ) :
    padicHeckeSpectralEmbed 𝕋 ℓ K_f π (a ⊗ₜ[ℤ] t) p =
      algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) a *
        p.2 (algebraMap (𝓞 (K_f p.1)) (K_f p.1) (π p.1 t)) := by
  rw [padicHeckeSpectralEmbed, Algebra.TensorProduct.lift_tmul]; rfl

/-- Every $\mathbb{Z}_\ell$-linear map from `PadicHeckeRing 𝕋 ℓ` into a topological
$\mathbb{Z}_\ell$-module is continuous for `padicHeckeModuleTopology 𝕋 ℓ`. -/
theorem continuous_linearMap_from_padicHecke {𝕋 M : Type*} [CommRing 𝕋]
    [Module.Finite ℤ 𝕋] [Module.Free ℤ 𝕋] (ℓ : ℕ) [Fact ℓ.Prime]
    [AddCommGroup M] [Module ℤ_[ℓ] M] [TopologicalSpace M] [ContinuousAdd M]
    [ContinuousSMul ℤ_[ℓ] M] (f : PadicHeckeRing 𝕋 ℓ →ₗ[ℤ_[ℓ]] M) :
    let _ := padicHeckeModuleTopology 𝕋 ℓ; Continuous f := by
  let _ := padicHeckeModuleTopology 𝕋 ℓ; let b := (Module.Free.chooseBasis ℤ 𝕋).baseChange ℤ_[ℓ]
  rw [show (f : PadicHeckeRing 𝕋 ℓ → M) =
      fun x ↦ ∑ i : Module.Free.ChooseBasisIndex ℤ 𝕋, b.equivFun x i • f (b i) from
    funext fun x ↦ by
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]; rfl]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    ((continuous_apply i).comp (continuous_induced_dom (f := b.equivFun))).smul continuous_const

private theorem algHom_eval_linearIndependent {K : Type*} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] (ℓ : ℕ) [Fact ℓ.Prime]
    (b : Module.Basis (Fin (Module.finrank ℚ K)) ℚ K) :
    LinearIndependent (PadicAlgCl ℓ)
      (fun m : Fin (Module.finrank ℚ K) ↦ fun σ : K →ₐ[ℚ] PadicAlgCl ℓ ↦ σ (b m)) := by
  classical
  let d := Module.finrank ℚ K; let A := PadicAlgCl ℓ
  let _ : Algebra.IsSeparable ℚ K := inferInstance
  let _ : Fintype (K →ₐ[ℚ] A) := minpoly.AlgHom.fintype ℚ K A
  have hcard : Fintype.card (K →ₐ[ℚ] A) = d := AlgHom.card ℚ K A
  let e : Fin d ≃ (K →ₐ[ℚ] A) := (Fintype.equivFinOfCardEq hcard).symm
  let M : Matrix (Fin d) (Fin d) A := fun i j ↦ e i (b j)
  have hrows : LinearIndependent A (fun i : Fin d ↦ M i) :=
    Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
      have hlin : ∑ σ : K →ₐ[ℚ] A, c (e.symm σ) • σ.toLinearMap = 0 := b.ext fun j ↦ by
        rw [LinearMap.sum_apply, LinearMap.zero_apply]
        have hcj := congrFun hc j; rw [Finset.sum_apply] at hcj
        simpa [M, e.symm_apply_apply] using (Fintype.sum_equiv e (fun k ↦ c k • e k (b j))
          (fun σ ↦ c (e.symm σ) • σ (b j)) (fun _ ↦ by simp)).symm.trans hcj
      simpa [e.symm_apply_apply] using Fintype.linearIndependent_iff.mp
        (linearIndependent_algHom_toLinearMap ℚ K A) (fun σ ↦ c (e.symm σ)) hlin (e i)
  let _ : NeZero d := ⟨Module.finrank_pos.ne'⟩
  let bM := basisOfLinearIndependentOfCardEqFinrank hrows (by simp)
  have hdet : M.det ≠ 0 := by
    have hlinM : Matrix.toLin' Mᵀ = bM.equivFun.symm.toLinearMap :=
      (Pi.basisFun A (Fin d)).ext fun k ↦ funext fun j ↦ by
        simp only [Matrix.toLin'_apply, LinearEquiv.coe_coe,
          Module.Basis.equivFun_symm_apply, Pi.basisFun_apply]
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k
            (fun _ _ ha ↦ by simp [Pi.single_eq_of_ne ha]) (fun h ↦ absurd (Finset.mem_univ k) h),
          Pi.single_eq_same, mul_one, Finset.sum_apply, Finset.sum_eq_single k
            (fun _ _ ha ↦ by simp [Pi.single_eq_of_ne ha]) (fun h ↦ absurd (Finset.mem_univ k) h),
          Pi.single_eq_same, one_smul]
        rw [coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
    have hinv : Matrix.toLin'.symm bM.equivFun.toLinearMap * Mᵀ = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'.apply_symm_apply, hlinM, Matrix.toLin'_one]
      exact LinearMap.ext fun v ↦ bM.equivFun.apply_symm_apply v
    have hu := Matrix.isUnit_det_of_left_inverse hinv; rw [Matrix.det_transpose] at hu
    exact hu.ne_zero
  refine Fintype.linearIndependent_iff.mpr fun c hc m ↦ ?_
  have hmv : M.mulVec c = 0 := funext fun i ↦ by
    have hi := congrFun hc (e i); rw [Finset.sum_apply] at hi
    simpa [M, Matrix.mulVec, dotProduct, mul_comm] using hi
  obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hc0 := congrArg (U⁻¹.val.mulVec ·) hmv
  rw [Matrix.mulVec_mulVec, ← hU, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at hc0
  exact congrFun hc0 m

private theorem padicHeckeSpectralEmbed_injective
    (𝕋 : Type*) [CommRing 𝕋] [IsReduced 𝕋] [Module.Finite ℤ 𝕋] [Module.Free ℤ 𝕋]
    (ℓ : ℕ) [Fact ℓ.Prime]
    {s : ℕ} (K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ))
    (hKf : ∀ j : Fin s, FiniteDimensional ℚ (K_f j))
    (π : ∀ j : Fin s, 𝕋 →+* 𝓞 (K_f j))
    (hFact : ∀ φ : 𝕋 →+* ℂ, ∃ (j : Fin s) (σ : K_f j →+* ℂ),
      ∀ t : 𝕋, φ t = σ (algebraMap (𝓞 (K_f j)) (K_f j) (π j t))) :
    Function.Injective (padicHeckeSpectralEmbed 𝕋 ℓ K_f π) := by
  classical
  let Φ := padicHeckeSpectralEmbed 𝕋 ℓ K_f π
  let Cℓ := PadicAlgCl ℓ
  let bInt := Module.Free.chooseBasis ℤ 𝕋; let b := bInt.baseChange ℤ_[ℓ]
  let ι := Module.Free.ChooseBasisIndex ℤ 𝕋
  obtain ⟨hRedQ, hfdQ, _⟩ := isReduced_ratTensor_of_free_reduced 𝕋
  let A := ℚ ⊗[ℤ] 𝕋; let _ : IsReduced A := hRedQ; let _ : FiniteDimensional ℚ A := hfdQ
  let _ : IsArtinianRing A := IsArtinianRing.of_finite ℚ A
  let _ : ∀ j : Fin s, FiniteDimensional ℚ (K_f j) := hKf
  let ψQ : A →ₐ[ℚ] (∀ j : Fin s, K_f j) := Algebra.TensorProduct.lift (Algebra.ofId ℚ _)
    { toFun := fun t j ↦ algebraMap (𝓞 (K_f j)) (K_f j) (π j t)
      map_one' := funext fun _ ↦ by simp
      map_mul' := fun _ _ ↦ funext fun _ ↦ by simp
      map_zero' := funext fun _ ↦ by simp
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp
      commutes' := fun _ ↦ funext fun _ ↦ by simp } (fun _ _ ↦ Commute.all _ _)
  have hψQ_inj : Function.Injective ψQ := (injective_iff_map_eq_zero ψQ).mpr fun a ha ↦
    IsReduced.eq_zero a <| mem_nilradical.mp <| (nilradical_eq_sInf A).symm ▸
      Ideal.mem_sInf.mpr fun P hP_prime ↦ by
        let _ : P.IsMaximal := (IsArtinianRing.isPrime_iff_isMaximal (p := P)).mp hP_prime
        let _ : Field (A ⧸ P) := Ideal.Quotient.field P
        let _ : Module.Finite ℚ (A ⧸ P) :=
          Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℚ P).toLinearMap
            Ideal.Quotient.mk_surjective
        let _ : Module.IsTorsionFree ℚ (A ⧸ P) :=
          Module.IsTorsionFree.of_smul_eq_zero fun {q x} hqx ↦ by
            rw [Algebra.smul_def] at hqx
            rcases mul_eq_zero.mp hqx with hq | hx
            · exact Or.inl ((algebraMap ℚ (A ⧸ P)).injective (hq.trans (map_zero _).symm))
            · exact Or.inr hx
        let _ : Algebra.IsAlgebraic ℚ (A ⧸ P) := Algebra.IsAlgebraic.of_finite ℚ (A ⧸ P)
        let η : (A ⧸ P) →ₐ[ℚ] ℂ := IsAlgClosed.lift (R := ℚ) (S := A ⧸ P) (M := ℂ)
        let φA : A →ₐ[ℚ] ℂ := η.comp (Ideal.Quotient.mkₐ ℚ P)
        obtain ⟨j, σ, hσ⟩ := hFact (φA.toRingHom.comp
          (Algebra.TensorProduct.includeRight : 𝕋 →ₐ[ℤ] A))
        let σA : K_f j →ₐ[ℚ] ℂ := { toRingHom := σ, commutes' := fun _ ↦ by simp }
        let φA' : A →ₐ[ℚ] ℂ := (σA.comp (Pi.evalAlgHom ℚ (fun k ↦ K_f k) j)).comp ψQ
        have hEqA : φA = φA' := Algebra.TensorProduct.ext (AlgHom.ext fun _ ↦ by simp)
          (AlgHom.ext fun t ↦ by simpa [φA', σA, ψQ] using hσ t)
        have h0 : η (Ideal.Quotient.mk P a) = 0 := by change φA a = 0; rw [hEqA]; simp [φA', ha]
        exact Ideal.Quotient.eq_zero_iff_mem.mp (η.injective (h0.trans (map_zero η).symm))
  obtain ⟨L_inv, hL_inv⟩ := LinearMap.exists_leftInverse_of_injective ψQ.toLinearMap
    (LinearMap.ker_eq_bot.mpr hψQ_inj)
  let bQ := bInt.baseChange ℚ; let bK := fun j : Fin s ↦ Module.finBasis ℚ (K_f j)
  let fZ := algebraMap ℤ_[ℓ] Cℓ
  let evj : ∀ j : Fin s, (Cℓ ⊗[ℚ] K_f j) →ₗ[Cℓ] ((K_f j →ₐ[ℚ] Cℓ) → Cℓ) := fun j ↦
    (Algebra.TensorProduct.lift (Algebra.ofId Cℓ _)
      { toFun := fun v σ ↦ σ v
        map_one' := funext fun _ ↦ by simp
        map_mul' := fun _ _ ↦ funext fun _ ↦ by simp
        map_zero' := funext fun _ ↦ by simp
        map_add' := fun _ _ ↦ funext fun _ ↦ by simp
        commutes' := fun _ ↦ funext fun _ ↦ by simp } (fun _ _ ↦ Commute.all _ _)).toLinearMap
  have hevj_inj : ∀ j : Fin s, Function.Injective (evj j) := fun j ↦
    (injective_iff_map_eq_zero (evj j)).mpr fun z hz ↦ by
      let bKC := (bK j).baseChange Cℓ; apply bKC.repr.injective; ext m
      refine Fintype.linearIndependent_iff.mp (algHom_eval_linearIndependent ℓ (bK j))
        (fun m' ↦ bKC.repr z m') (funext fun σ ↦ ?_) m
      have h0 : evj j z σ = 0 := congrFun hz σ
      rw [← bKC.sum_repr z, map_sum, Finset.sum_apply] at h0
      simpa [bKC, evj, smul_eq_mul] using h0
  have hψQ_tmul : ∀ (t : 𝕋) (j : Fin s),
      ψQ ((1 : ℚ) ⊗ₜ[ℤ] t) j = algebraMap (𝓞 (K_f j)) (K_f j) (π j t) := fun t j ↦ by
    rw [Algebra.TensorProduct.lift_tmul]; simp
  have hevj_tmul : ∀ (j : Fin s) (c : Cℓ) (v : K_f j) (σ : K_f j →ₐ[ℚ] Cℓ),
      evj j (c ⊗ₜ[ℚ] v) σ = c * σ v := fun j c v σ ↦ by
    simp only [evj, AlgHom.toLinearMap_apply, Algebra.TensorProduct.lift_tmul]; rfl
  have hψC_inj : Function.Injective (LinearMap.baseChange Cℓ ψQ.toLinearMap) :=
    Function.LeftInverse.injective (g := LinearMap.baseChange Cℓ L_inv) fun z ↦
      TensorProduct.inductionOn
        (motive := fun w ↦
          LinearMap.baseChange Cℓ L_inv (LinearMap.baseChange Cℓ ψQ.toLinearMap w) = w) z
        (fun c a ↦ by
          rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
          exact congrArg (c ⊗ₜ[ℚ] ·) (LinearMap.congr_fun hL_inv a))
        (fun _ _ h1 h2 ↦ by rw [map_add, map_add, h1, h2])
  have hinj_Z : Function.Injective fZ := by
    rw [show (fZ : ℤ_[ℓ] → Cℓ) = (algebraMap ℚ_[ℓ] Cℓ) ∘ (algebraMap ℤ_[ℓ] ℚ_[ℓ]) from
      funext fun z ↦ IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] Cℓ z]
    exact (algebraMap ℚ_[ℓ] Cℓ).injective.comp Subtype.val_injective
  refine (injective_iff_map_eq_zero Φ).mpr fun x hx ↦ ?_
  let v : Cℓ ⊗[ℚ] A := ∑ i : ι, fZ (b.repr x i) ⊗ₜ[ℚ] bQ i
  let z := LinearMap.baseChange Cℓ ψQ.toLinearMap v
  have hz_proj : ∀ j : Fin s, LinearMap.baseChange Cℓ (LinearMap.proj j) z = 0 := fun j ↦
    hevj_inj j <| by
      rw [map_zero]; funext σ
      have hcalc : evj j (LinearMap.baseChange Cℓ (LinearMap.proj j) z) σ = Φ x ⟨j, σ⟩ := by
        dsimp only [z, v]
        conv_rhs => rw [← b.sum_repr x]
        rw [map_sum, map_sum, map_sum, map_sum, Finset.sum_apply, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.proj_apply,
          hevj_tmul, AlgHom.toLinearMap_apply, map_smul, Pi.smul_apply, Algebra.smul_def,
          show b i = (1 : ℤ_[ℓ]) ⊗ₜ[ℤ] bInt i from Module.Basis.baseChange_apply ℤ_[ℓ] bInt i,
          padicHeckeSpectralEmbed_apply, map_one, one_mul,
          show bQ i = (1 : ℚ) ⊗ₜ[ℤ] bInt i from Module.Basis.baseChange_apply ℚ bInt i, hψQ_tmul]
      exact hcalc.trans (congrFun hx ⟨j, σ⟩)
  have hsum : ∀ w : Cℓ ⊗[ℚ] (∀ k : Fin s, K_f k), w = ∑ j : Fin s,
      LinearMap.baseChange Cℓ (LinearMap.single ℚ (fun k ↦ K_f k) j)
        (LinearMap.baseChange Cℓ (LinearMap.proj j) w) := fun w ↦
    TensorProduct.inductionOn
      (motive := fun w ↦ w = ∑ j : Fin s,
        LinearMap.baseChange Cℓ (LinearMap.single ℚ (fun k ↦ K_f k) j)
          (LinearMap.baseChange Cℓ (LinearMap.proj j) w)) w
      (fun c u ↦ by
        simp only [LinearMap.baseChange_tmul, LinearMap.proj_apply, LinearMap.single_apply,
          ← TensorProduct.tmul_sum]
        congr 1; ext k; simp [Finset.sum_apply])
      (fun _ _ h1 h2 ↦ by simp [map_add, Finset.sum_add_distrib, ← h1, ← h2])
  have hz0 : z = 0 := by
    rw [hsum z]; exact Finset.sum_eq_zero fun j _ ↦ by rw [hz_proj j, map_zero]
  have hv : v = 0 := hψC_inj (hz0.trans (LinearMap.map_zero _).symm)
  apply b.repr.injective; apply Finsupp.ext; intro i'; rw [map_zero, Finsupp.zero_apply]
  let evalCoord : (Cℓ ⊗[ℚ] A) →ₗ[ℚ] Cℓ := TensorProduct.lift
    { toFun := fun c ↦
        { toFun := fun a ↦ (bQ.coord i' a) • c
          map_add' := fun a₁ a₂ ↦ by rw [map_add, add_smul]
          map_smul' := fun q a ↦ by rw [map_smul, smul_eq_mul, mul_smul]; rfl }
      map_add' := fun c₁ c₂ ↦ LinearMap.ext fun a ↦ smul_add _ _ _
      map_smul' := fun q c ↦ LinearMap.ext fun a ↦ smul_comm _ _ _ }
  have h0 := congrArg evalCoord hv
  dsimp only [v] at h0; rw [map_zero, map_sum] at h0
  have hterm : ∀ i : ι, evalCoord (fZ (b.repr x i) ⊗ₜ[ℚ] bQ i) =
      if i = i' then fZ (b.repr x i) else 0 := fun i ↦ by
    change (bQ.coord i' (bQ i)) • fZ (b.repr x i) = _
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
  exact hinj_Z (h0.trans (map_zero _).symm)

/-- **Complete Algebraic and Topological Structure of `PadicHeckeRing 𝕋 ℓ`**:
finite, free, flat, torsion-free, reduced of exact $\mathbb{Z}_\ell$-rank equal to the
$\mathbb{Z}$-rank of $\mathbb{T}$, compact Hausdorff topological ring, and topological closed
embedding under `padicHeckeSpectralEmbed`. -/
theorem padicHeckeRing_finite_free_flat_reduced_and_closedEmbedding
    (𝕋 : Type*) [CommRing 𝕋] [IsReduced 𝕋] [Module.Finite ℤ 𝕋] [Module.Free ℤ 𝕋]
    (ℓ : ℕ) [Fact ℓ.Prime]
    {s : ℕ} (K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ))
    (hKf : ∀ j : Fin s, FiniteDimensional ℚ (K_f j))
    (π : ∀ j : Fin s, 𝕋 →+* 𝓞 (K_f j))
    (hFact : ∀ φ : 𝕋 →+* ℂ, ∃ (j : Fin s) (σ : K_f j →+* ℂ),
      ∀ t : 𝕋, φ t = σ (algebraMap (𝓞 (K_f j)) (K_f j) (π j t))) :
    let _ := padicHeckeModuleTopology 𝕋 ℓ
    let Φ := padicHeckeSpectralEmbed 𝕋 ℓ K_f π
    Module.Finite ℤ_[ℓ] (PadicHeckeRing 𝕋 ℓ) ∧ Module.Free ℤ_[ℓ] (PadicHeckeRing 𝕋 ℓ) ∧
      Module.Flat ℤ_[ℓ] (PadicHeckeRing 𝕋 ℓ) ∧ Module.IsTorsionFree ℤ_[ℓ] (PadicHeckeRing 𝕋 ℓ) ∧
      Module.finrank ℤ_[ℓ] (PadicHeckeRing 𝕋 ℓ) = Module.finrank ℤ 𝕋 ∧
      IsReduced (PadicHeckeRing 𝕋 ℓ) ∧
      CompactSpace (PadicHeckeRing 𝕋 ℓ) ∧ T2Space (PadicHeckeRing 𝕋 ℓ) ∧
      IsTopologicalRing (PadicHeckeRing 𝕋 ℓ) ∧
      Continuous Φ ∧ Function.Injective Φ ∧
      Topology.IsClosedEmbedding Φ ∧ IsClosed (Set.range Φ) := by
  classical
  let _ := padicHeckeModuleTopology 𝕋 ℓ; let Φ := padicHeckeSpectralEmbed 𝕋 ℓ K_f π
  let R := PadicHeckeRing 𝕋 ℓ; let Cℓ := PadicAlgCl ℓ
  let bInt := Module.Free.chooseBasis ℤ 𝕋; let b := bInt.baseChange ℤ_[ℓ]
  let ι := Module.Free.ChooseBasisIndex ℤ 𝕋
  let _ : Module.Finite ℤ_[ℓ] R := Module.Finite.of_basis b
  let _ : Module.Free ℤ_[ℓ] R := Module.Free.of_basis b
  let _ : Module.Flat ℤ_[ℓ] R := Module.Flat.of_free
  have hfinrk : Module.finrank ℤ_[ℓ] R = Module.finrank ℤ 𝕋 := by
    rw [Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis bInt]
  let eH : R ≃ₜ (ι → ℤ_[ℓ]) :=
    { toEquiv := b.equivFun.toEquiv, continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.mpr (by
        change Continuous fun x : ι → ℤ_[ℓ] ↦ b.equivFun (b.equivFun.symm x)
        simp_rw [LinearEquiv.apply_symm_apply]; exact continuous_id) }
  let _ : CompactSpace R := eH.symm.compactSpace
  let _ : T2Space R := eH.isEmbedding.t2Space
  let _ : IsTopologicalRing R :=
    { continuous_add := continuous_induced_rng.mpr (by
        change Continuous fun p : R × R ↦ b.equivFun (p.1 + p.2); simp_rw [map_add]
        exact (eH.continuous.comp continuous_fst).add (eH.continuous.comp continuous_snd))
      continuous_neg := continuous_induced_rng.mpr (by
        change Continuous fun x : R ↦ b.equivFun (-x); simp_rw [map_neg]; exact eH.continuous.neg)
      continuous_mul := continuous_induced_rng.mpr <| continuous_pi fun k ↦ by
        change Continuous fun p : R × R ↦ b.equivFun (p.1 * p.2) k
        rw [show (fun p : R × R ↦ b.equivFun (p.1 * p.2) k) = fun p ↦
            ∑ i : ι, ∑ j : ι, b.equivFun p.1 i * b.equivFun p.2 j * b.equivFun (b i * b j) k from
          funext fun p ↦ by
            conv_lhs => rw [← b.sum_repr p.1, ← b.sum_repr p.2]
            rw [Finset.sum_mul, map_sum, Finset.sum_apply]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, map_sum, Finset.sum_apply]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply,
              smul_eq_mul, smul_eq_mul, ← mul_assoc]; rfl]
        exact continuous_finsetSum Finset.univ fun i _ ↦
          continuous_finsetSum Finset.univ fun j _ ↦
            (((continuous_apply i).comp (eH.continuous.comp continuous_fst)).mul
              ((continuous_apply j).comp (eH.continuous.comp continuous_snd))).mul
              continuous_const }
  let _ : ContinuousSMul ℤ_[ℓ] Cℓ :=
    ⟨by
      convert ((continuous_padicInt_to_padicAlgCl ℓ).comp continuous_fst).mul continuous_snd using 1
      ext ⟨a, x⟩; exact Algebra.smul_def a x⟩
  have hΦ_cont : Continuous Φ := continuous_linearMap_from_padicHecke ℓ Φ.toLinearMap
  have hΦ_inj : Function.Injective Φ := padicHeckeSpectralEmbed_injective 𝕋 ℓ K_f hKf π hFact
  have hRed_p : IsReduced R := ⟨fun x ⟨k, hk⟩ ↦ hΦ_inj <| funext fun p ↦ by
    rw [map_zero, Pi.zero_apply]
    exact eq_zero_of_pow_eq_zero (n := k) <| by
      change (Φ x ^ k) p = 0; rw [← map_pow, hk, map_zero, Pi.zero_apply]⟩
  have hClosedEmb : Topology.IsClosedEmbedding Φ := hΦ_cont.isClosedEmbedding hΦ_inj
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, hfinrk, hRed_p,
    inferInstance, inferInstance, inferInstance, hΦ_cont, hΦ_inj, hClosedEmb,
    hClosedEmb.isClosed_range⟩

/-- **Maximal-Ideal Residue Fields of `PadicHeckeRing 𝕋 ℓ`**:
$\ell \in \mathfrak{m}$, $(\mathbb{Z}_\ell \otimes_{\mathbb{Z}} \mathbb{T})/\mathfrak{m}$ is
finite, and `Ideal.Quotient.mk 𝔪` is continuous into the discrete topology `⊥`. -/
theorem padicHeckeRing_quotMaximal_finite_and_continuous_mk
    (𝕋 : Type*) [CommRing 𝕋] [Module.Finite ℤ 𝕋] [Module.Free ℤ 𝕋]
    (ℓ : ℕ) [Fact ℓ.Prime] (𝔪 : Ideal (PadicHeckeRing 𝕋 ℓ)) [𝔪.IsMaximal] :
    let _ := padicHeckeModuleTopology 𝕋 ℓ
    let _ : TopologicalSpace (PadicHeckeRing 𝕋 ℓ ⧸ 𝔪) := ⊥
    algebraMap ℤ_[ℓ] (PadicHeckeRing 𝕋 ℓ) (ℓ : ℤ_[ℓ]) ∈ 𝔪 ∧
      Finite (PadicHeckeRing 𝕋 ℓ ⧸ 𝔪) ∧ Continuous (Ideal.Quotient.mk 𝔪) := by
  let R := PadicHeckeRing 𝕋 ℓ; let _ := padicHeckeModuleTopology 𝕋 ℓ
  let _ : TopologicalSpace (R ⧸ 𝔪) := ⊥; let _ : DiscreteTopology (R ⧸ 𝔪) := ⟨rfl⟩
  let b := (Module.Free.chooseBasis ℤ 𝕋).baseChange ℤ_[ℓ]
  let _ : Module.Finite ℤ_[ℓ] R := Module.Finite.of_basis b
  have hℓ_mem : algebraMap ℤ_[ℓ] R (ℓ : ℤ_[ℓ]) ∈ 𝔪 := by
    have hle := span_uniformizer_pow_le_maximalIdeal (𝒪 := ℤ_[ℓ]) (𝕋 := R)
      (PadicInt.irreducible_p (p := ℓ)) (n := 1) le_rfl 𝔪
    rw [pow_one] at hle; exact hle (Ideal.subset_span rfl)
  let _ : Finite (ℤ_[ℓ] ⧸ IsLocalRing.maximalIdeal ℤ_[ℓ]) :=
    Finite.of_equiv (ZMod ℓ) ((Ideal.quotEquivOfEq (PadicInt.ker_toZMod (p := ℓ)).symm).trans
      (RingHom.quotientKerEquivOfSurjective fun z ↦
        let ⟨n, hn⟩ := ZMod.intCast_surjective z; ⟨(n : ℤ_[ℓ]), by simpa using hn⟩)).symm.toEquiv
  have hfin : Finite (R ⧸ 𝔪) := by
    let φ : (Module.Free.ChooseBasisIndex ℤ 𝕋 → (ℤ_[ℓ] ⧸ IsLocalRing.maximalIdeal ℤ_[ℓ])) →
        (R ⧸ 𝔪) := fun c ↦ ∑ i, Quotient.liftOn' (c i) (fun r ↦ Ideal.Quotient.mk 𝔪 (r • b i))
      fun r₁ r₂ h ↦ Ideal.Quotient.eq.mpr <| by
        rw [← sub_smul]
        have hmem : r₁ - r₂ ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] := by
          simpa using (Submodule.quotientRel_def (IsLocalRing.maximalIdeal ℤ_[ℓ])).mp h
        rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
        obtain ⟨c₀, hc₀⟩ := hmem
        rw [hc₀, mul_smul, Algebra.smul_def (ℓ : ℤ_[ℓ]) (c₀ • b i)]; exact 𝔪.mul_mem_right _ hℓ_mem
    refine Finite.of_surjective φ fun q ↦ ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨fun i ↦ Ideal.Quotient.mk _ (b.repr x i), ?_⟩
    change ∑ i, Ideal.Quotient.mk 𝔪 (b.repr x i • b i) = Ideal.Quotient.mk 𝔪 x
    rw [← map_sum, b.sum_repr]
  refine ⟨hℓ_mem, hfin, continuous_discrete_rng.mpr fun q ↦ ?_⟩
  let U : Set R := b.equivFun ⁻¹' Set.pi Set.univ fun _ ↦ {z : ℤ_[ℓ] | ‖z‖ < 1}
  have hU_open : IsOpen U := (isOpen_set_pi Set.finite_univ fun _ _ ↦
    isOpen_lt continuous_norm continuous_const).preimage continuous_induced_dom
  have hU_sub : U ⊆ (𝔪 : Set R) := fun x hx ↦ by
    rw [← b.sum_repr x]; refine 𝔪.sum_mem fun i _ ↦ ?_
    obtain ⟨c, hc⟩ := (PadicInt.norm_lt_one_iff_dvd (b.repr x i)).mp (hx i (Set.mem_univ i))
    rw [hc, mul_smul, Algebra.smul_def (ℓ : ℤ_[ℓ]) (c • b i)]; exact 𝔪.mul_mem_right _ hℓ_mem
  refine isOpen_iff_forall_mem_open.mpr fun x hx ↦ ⟨(fun y ↦ y - x) ⁻¹' U, fun y hy ↦ by
      change Ideal.Quotient.mk 𝔪 y = q; rw [← hx]; exact Ideal.Quotient.eq.mpr (hU_sub hy),
    hU_open.preimage (continuous_induced_rng.mpr (by
      change Continuous fun y : R ↦ b.equivFun (y - x)
      simp_rw [map_sub]; exact continuous_induced_dom.sub continuous_const)), fun i _ ↦ by
      change ‖b.equivFun (x - x) i‖ < 1
      rw [sub_self, map_zero, Pi.zero_apply, norm_zero]; exact zero_lt_one⟩

end PadicHeckeRingTopology

/-! ### Section 2: Unconditional Krull-Topology Density of Split-Prime Frobenius Loci -/

section SplitPrimeChebotarevDensity

/-- Degree-$1$ (split-prime) arithmetic Frobenius locus in `Field.absoluteGaloisGroup E` avoiding
rational prime divisors of `M_bad`. -/
@[expose] def splitPrimeFrobLocus (E : Type*) [Field E] [NumberField E] (M_bad : ℕ) :
    Set (Field.absoluteGaloisGroup E) :=
  {σ : Field.absoluteGaloisGroup E |
    ∃ (q : ℕ) (w : HeightOneSpectrum (𝓞 E)) (Q : Ideal (𝓞 (AlgebraicClosure E))),
      q.Prime ∧ ¬ (q ∣ M_bad) ∧ Ideal.absNorm w.asIdeal = q ∧
        Q.IsPrime ∧ Q.LiesOver w.asIdeal ∧
        IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q}

/-- **Unconditional Krull-Topology Density of Arithmetic and Geometric Split-Prime Frobenius Loci**:
both `splitPrimeFrobLocus E M_bad` and `{σ | σ⁻¹ ∈ splitPrimeFrobLocus E M_bad}` are dense in
`Field.absoluteGaloisGroup E` for any number field $E$ and $M_{\mathrm{bad}} \ne 0$. -/
theorem dense_splitPrimeFrobLocus_and_geom (E : Type*) [Field E] [NumberField E]
    {M_bad : ℕ} (hM : M_bad ≠ 0) :
    Dense (splitPrimeFrobLocus E M_bad) ∧
      Dense {σ : Field.absoluteGaloisGroup E | σ⁻¹ ∈ splitPrimeFrobLocus E M_bad} := by
  have hArith : Dense (splitPrimeFrobLocus E M_bad) := by
    intro g₀
    let S : Set (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) := splitPrimeFrobLocus E M_bad
    let g₀_alg : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := g₀
    change g₀_alg ∈ closure S
    rw [mem_closure_iff_nhds_basis ((galGroupBasis E (AlgebraicClosure E)).nhds_hasBasis g₀_alg)]
    rintro _ ⟨_, ⟨L₀, hL₀, rfl⟩, rfl⟩
    let _ : FiniteDimensional E L₀ := hL₀
    let L := IntermediateField.normalClosure E L₀ (AlgebraicClosure E)
    let _ : FiniteDimensional ℚ L := Module.Finite.trans E L; let _ : NumberField L := ⟨⟩
    let τ₀ : L ≃ₐ[E] L := g₀_alg.restrictNormal L
    let S_div := TauCeti.primesDividing E (M_bad : ℤ) (Int.natCast_ne_zero.mpr hM)
    have hExc_dens : NumberField.Set.HasNaturalDensity
        (TauCeti.higherDegreePrimes E ∪ (S_div : Set _)) 0 :=
      (TauCeti.hasNaturalDensity_higherDegreePrimes (K := E)).of_finite_symmDiff <|
        S_div.finite_toSet.subset fun w hw ↦ by
          rcases Set.mem_symmDiff.mp hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h1.resolve_left h2
          · exact False.elim (h2 (Or.inl h1))
    obtain ⟨w, hw_frob, hw_not_exc⟩ :=
      NumberField.Chebotarev.nonempty_frobeniusPrimeSet_sdiff_of_hasNaturalDensity_zero
        (K := E) (L := L) hExc_dens (ConjClasses.mk τ₀)
    have hq_prime : (Ideal.absNorm w.asIdeal).Prime :=
      not_not.mp ((TauCeti.mem_higherDegreePrimes_iff_not_prime_absNorm (𝔭 := w)).not.mp
        fun hhd ↦ hw_not_exc (Or.inl hhd))
    have hq_eq_rat : TauCeti.rationalPrimeBelow w = Ideal.absNorm w.asIdeal := by
      have hf1 : Ideal.inertiaDeg w.asIdeal ℤ = 1 := by
        have := Ideal.inertiaDeg_pos w.asIdeal ℤ
        have : ¬ (1 < Ideal.inertiaDeg w.asIdeal ℤ) := fun h ↦
          hw_not_exc (Or.inl (TauCeti.mem_higherDegreePrimes.mpr h)); omega
      simpa [hf1] using (TauCeti.absNorm_eq_rationalPrimeBelow_pow w).symm
    have hq_ndvd : ¬ (Ideal.absNorm w.asIdeal ∣ M_bad) := fun hdvd ↦
      hw_not_exc (Or.inr (Finset.mem_coe.mpr ((TauCeti.mem_primesDividing _ w).mpr
        (by rw [hq_eq_rat]; exact Int.ofNat_dvd.mpr hdvd))))
    obtain ⟨hur, hArt⟩ := NumberField.Chebotarev.mem_frobeniusPrimeSet_iff.mp hw_frob
    obtain ⟨Q₀, σ₀, hQ₀p, hQ₀l, hσ₀⟩ :=
      PaperLib.exists_prime_and_isArithFrobAt_heightOneSpectrum w
    let _ : Q₀.IsPrime := hQ₀p; let _ : Q₀.LiesOver w.asIdeal := hQ₀l
    let σ₀_alg : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := σ₀
    let _ : (Q₀.under (𝓞 L)).IsPrime := Ideal.IsPrime.under (𝓞 L) Q₀
    let _ : (Q₀.under (𝓞 L)).LiesOver w.asIdeal := ⟨by rw [Ideal.under_under]; exact hQ₀l.over⟩
    obtain ⟨γ_L, hγ_L⟩ := isConj_iff.mp <| ConjClasses.mk_eq_mk_iff_isConj.mp <|
      (NumberField.artinSymbol_eq_mk_of_isArithFrobAt w.asIdeal hur (Q₀.under (𝓞 L))
        (σ₀_alg.restrictNormal L)
        (IsArithFrobAt.restrictNormal (K := E) (M := L) (L := AlgebraicClosure E) hσ₀)).symm.trans
        hArt
    obtain ⟨γ, hγ_rest⟩ := AlgEquiv.restrictNormalHom_surjective (F := E) (K₁ := L)
      (E := AlgebraicClosure E) γ_L
    let σ_alg : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := γ * σ₀_alg * γ⁻¹
    let Q : Ideal (𝓞 (AlgebraicClosure E)) := γ • Q₀
    have hQp : Q.IsPrime := by
      change (Q₀.map (MulSemiringAction.toRingEquiv _ _ γ)).IsPrime; exact inferInstance
    have hQl : Q.LiesOver w.asIdeal := ⟨by
      rw [hQ₀l.over]; ext x
      change algebraMap (𝓞 E) (𝓞 (AlgebraicClosure E)) x ∈ Q₀ ↔
        algebraMap (𝓞 E) (𝓞 (AlgebraicClosure E)) x ∈ γ • Q₀
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem,
        show γ⁻¹ • algebraMap (𝓞 E) (𝓞 (AlgebraicClosure E)) x =
          algebraMap (𝓞 E) (𝓞 (AlgebraicClosure E)) x from
          Subtype.ext (AlgEquiv.commutes γ⁻¹ (x : E))]⟩
    have hσ_rest : σ_alg.restrictNormal L = τ₀ := by
      change (AlgEquiv.restrictNormalHom L) (γ * σ₀_alg * γ⁻¹) = τ₀
      rw [map_mul, map_mul, map_inv, hγ_rest]; exact hγ_L
    have hfix : g₀_alg⁻¹ * σ_alg ∈ L₀.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]; intro y hy
      have hLN : L₀ ≤ L := IntermediateField.le_normalClosure L₀
      have hgy : σ_alg y = g₀_alg y :=
        (AlgEquiv.restrictNormal_commutes σ_alg L ⟨y, hLN hy⟩).symm.trans
          ((congrArg Subtype.val (congrArg (fun φ : L ≃ₐ[E] L ↦ φ ⟨y, hLN hy⟩) hσ_rest)).trans
            (AlgEquiv.restrictNormal_commutes g₀_alg L ⟨y, hLN hy⟩))
      change g₀_alg⁻¹ (σ_alg y) = y; rw [hgy]; exact g₀_alg.symm_apply_apply y
    exact ⟨σ_alg, ⟨Ideal.absNorm w.asIdeal, w, Q, hq_prime, hq_ndvd, rfl, hQp, hQl,
        (isArithFrobAt_conj_iff γ σ₀_alg Q₀).mpr hσ₀⟩,
      ⟨g₀_alg⁻¹ * σ_alg, hfix, mul_inv_cancel_left g₀_alg σ_alg⟩⟩
  refine ⟨hArith, ?_⟩
  rw [show {σ : Field.absoluteGaloisGroup E | σ⁻¹ ∈ splitPrimeFrobLocus E M_bad} =
      Inv.inv '' splitPrimeFrobLocus E M_bad by
    ext σ; exact ⟨fun h ↦ ⟨σ⁻¹, h, inv_inv σ⟩, fun ⟨τ, hτ, hEq⟩ ↦ by subst hEq; simpa using hτ⟩]
  intro g
  exact image_closure_subset_closure_image continuous_inv ⟨g⁻¹, hArith g⁻¹, inv_inv g⟩

end SplitPrimeChebotarevDensity

end PaperLib.NumberTheory.GaloisDeformation.ThornePatching
