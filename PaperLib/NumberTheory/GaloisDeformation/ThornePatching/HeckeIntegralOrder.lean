/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.TensorProduct.Basic
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.EisensteinCongruence
public import PaperLib.NumberTheory.GaloisDeformation.ThornePatching.UnitaryHeckeAlgebra

import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integral Normalization and Operator Adjoining for Reduced Finite-Free Hecke Orders

Given any reduced finite-free commutative $\mathbb{Z}$-algebra $\mathbb{T}_0$ with canonical
number-field decomposition $(s, K_f, \pi_0)$
(`exists_numberField_decomposition_of_reduced_integralHecke`)
and any subset $S \subseteq \prod_{j : \mathrm{Fin}\,s} \mathcal{O}_{K_f(j)}$ (in particular, any
indexed family $t : \iota \to \prod_{j : \mathrm{Fin}\,s} K_f(j)$ with $\mathbb{Z}$-integral
coordinates $t_i(j) \in \mathrm{range}(\mathcal{O}_{K_f(j)} \to K_f(j))$), this module constructs
the adjoined integral order
$$
  \mathbb{T} := \mathbb{Z}[\mathrm{embed}(\mathbb{T}_0), S]
  \subseteq \prod_{j : \mathrm{Fin}\,s} \mathcal{O}_{K_f(j)}
$$
and proves that $\mathbb{T}$ is reduced, finite, and free over $\mathbb{Z}$ with
**zero rank blowup**:
$\mathrm{rank}_{\mathbb{Z}}\mathbb{T} = \mathrm{rank}_{\mathbb{Z}}\mathbb{T}_0$, canonical
$\mathbb{Q}$-algebra isomorphism
$\mathbb{Q} \otimes_{\mathbb{Z}} \mathbb{T} \simeq_{\mathbb{Q}} \prod_j K_f(j)$, canonical
injective embedding $\iota : \mathbb{T}_0 \hookrightarrow \mathbb{T}$, and unique eigenfield
factorization for every $\varphi : \mathbb{T} \to+* \mathbb{C}$.

We also apply this normalization to rescaled operator families $S_q = c_q t_q$
($c_q \in \mathbb{N}_{>0}$) to cancel positive integer scaling factors inside $\mathbb{T}$ and
transfer Ramanujan-tempered $U(3)$ Satake eigenvalues to the unscaled operators.

## Main definitions
* `decompEmbed`: product embedding $\mathbb{T}_0 \to+* \prod_j \mathcal{O}_{K_f(j)}$.
* `integralLiftOfRangeFamily`, `integralLiftOfRange`: integral coordinate lifts into
  $\mathcal{O}_{K_f(j)}$.
* `adjoinedOrder`, `adjoinedOrderIncl`, `adjoinedOrderOp`, `adjoinedOrderProj`: general adjoined
  integral order for an arbitrary subset $S$ (or indexed family) inside
  $\prod_j \mathcal{O}_{K_f(j)}$.
* `adjoinedHeckeOrder`, `adjoinedHeckeOrderIncl`, `adjoinedHeckeOrderOp`,
  `adjoinedHeckeOrderProj`: $\mathbb{N}$-indexed specializations of the adjoined integral order,
  inclusion, unscaled operators, and eigenfield projections.

## Main results
* `decompEmbed_injective_and_sum_finrank_eq`, `decompEmbed_ratTensor_equiv`,
  `exists_exact_numberField_decomposition_of_reduced_integralHecke`: exactness of the canonical
  number-field decomposition, $\mathbb{Q}$-algebra isomorphism
  $\mathbb{Q} \otimes_{\mathbb{Z}} \mathbb{T}_0 \simeq_{\mathbb{Q}} \prod_j K_f(j)$, and
  $\mathbb{Q}$-rank equality
  $\sum_j [K_f(j) : \mathbb{Q}] = \mathrm{rank}_{\mathbb{Z}}\mathbb{T}_0$.
* `adjoinedOrder_isReduced`, `adjoinedOrder_finite`, `adjoinedOrder_free`,
  `adjoinedOrderIncl_injective`, `adjoinedOrder_finrank_eq`, `adjoinedOrder_ratTensor_equiv`,
  `adjoinedOrder_complexHom_unique_factorization`, `adjoinedOrderOp_map_eq`: modular structural
  theorems for arbitrary adjoined integral orders.
* `adjoinedHeckeOrder_reduced_finite_free_finrank_and_factorization`,
  `exists_adjoinedHeckeOrder_of_integral_coords`: bundled $\mathbb{N}$-indexed integral order
  adjoining and unique complex eigenfield factorization.
* `adjoinedOrder_scaling_cancel`, `adjoinedHeckeOrder_scaling_cancel_and_tempered`:
  cancellation of positive integer scaling factors $S_q = c_q t_q$ and temperedness transfer.
* `heckeIntegralOrder_ground_gaussian_and_rescaled_product`, `heckeIntegralOrder_sharpness`:
  concrete strict enlargements ($\mathbb{Z}[2i] \subset \mathbb{Z}[i]$ and rescaled
  $\mathbb{Z} \times \mathbb{Z}$ at $2 \cdot 5^3$) and sharpness counterexamples showing the
  necessity of integrality ($1/2 \notin \mathbb{Z}$) and reducedness (`DualNumber ℤ`).

## References
* J. Bellaïche & G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324** (2009), Ch. 1–2.
* B. H. Gross, *Algebraic modular forms*, Israel J. Math. **113** (1999), 61–93.
* L. Clozel, M. Harris & R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic
  mod $\ell$ Galois representations*, Publ. Math. IHÉS **108** (2008), 1–181.
* J. A. Thorne, *On the automorphy of $\ell$-adic Galois representations with small residual
  image*, J. Inst. Math. Jussieu **11** (2012), 855–920. -/

public section
noncomputable section

open scoped BigOperators NumberField TensorProduct
open NumberField Polynomial
open PaperLib.NumberTheory.Automorphic.CongruenceIdeal
open PaperLib.NumberTheory.GaloisDeformation.ThornePatching.UnitaryHeckeAlgebra

namespace PaperLib.NumberTheory.GaloisDeformation.ThornePatching.HeckeIntegralOrder

/-! ### Section 1: Exactness of Reduced Number-Field Decompositions -/

section ExactDecomposition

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

private theorem sum_finrank_numberFields_le_of_distinct_ker_surj {A : Type*} [CommRing A]
    [Algebra ℚ A] [FiniteDimensional ℚ A] {s : ℕ} (K : Fin s → Type*) [∀ i, Field (K i)]
    [∀ i, Algebra ℚ (K i)] [∀ i, FiniteDimensional ℚ (K i)]
    (φ : ∀ i : Fin s, A →ₐ[ℚ] K i) (hSurj : ∀ i : Fin s, Function.Surjective (φ i))
    (hDist : Pairwise fun i j ↦ RingHom.ker (φ i).toRingHom ≠ RingHom.ker (φ j).toRingHom) :
    ∑ i : Fin s, Module.finrank ℚ (K i) ≤ Module.finrank ℚ A := by
  let I : Fin s → Ideal A := fun i ↦ RingHom.ker (φ i).toRingHom
  have hMax : ∀ i : Fin s, (I i).IsMaximal := fun i ↦
    RingHom.ker_isMaximal_of_surjective (φ i).toRingHom (hSurj i)
  have hCop : Pairwise fun i j ↦ IsCoprime (I i) (I j) := fun i j hij ↦
    Ideal.isCoprime_iff_sup_eq.mpr (by
      by_contra hne
      exact hDist hij (((hMax i).eq_of_le hne le_sup_left).trans
        ((hMax j).eq_of_le hne le_sup_right).symm))
  let eCRT : (A ⧸ ⨅ i, I i) ≃+* ∀ i, A ⧸ I i := Ideal.quotientInfRingEquivPiQuotient I hCop
  let eQ : ∀ i : Fin s, (A ⧸ I i) ≃ₐ[ℚ] K i := fun i ↦
    Ideal.quotientKerAlgEquivOfSurjective (hSurj i)
  let Φ : A →ₗ[ℚ] (∀ i : Fin s, K i) :=
    { toFun := fun a i ↦ φ i a
      map_add' := fun _ _ ↦ funext fun i ↦ map_add (φ i) _ _
      map_smul' := fun c _ ↦ funext fun i ↦ map_smul (φ i) c _ }
  have hΦ_surj : Function.Surjective Φ := fun y ↦ by
    let z : ∀ i : Fin s, A ⧸ I i := fun i ↦ (eQ i).symm (y i)
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (eCRT.symm z)
    refine ⟨a, funext fun i ↦ ?_⟩
    have hi : Ideal.Quotient.mk (I i) a = z i := by
      have h1 := congrArg eCRT ha
      rw [eCRT.apply_symm_apply] at h1
      exact congrFun h1 i
    change (eQ i) (Ideal.Quotient.mk (I i) a) = y i
    rw [hi, (eQ i).apply_symm_apply]
  have h1 := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hΦ_surj, finrank_top, Module.finrank_pi_fintype] at h1
  omega

/-- **Unconditional Number-Field Extraction from Any Reduced Finite-Free Integral Hecke Ring**. -/
theorem exists_numberField_decomposition_of_reduced_integralHecke
    (𝕋 : Type*) [CommRing 𝕋] [IsReduced 𝕋] [Module.Finite ℤ 𝕋] [Module.Free ℤ 𝕋] :
    ∃ (s : ℕ) (K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ))
      (π : ∀ j : Fin s, 𝕋 →+* 𝓞 (K_f j)),
      (∀ j : Fin s, FiniteDimensional ℚ (K_f j)) ∧
      (∑ j : Fin s, Module.finrank ℚ (K_f j)) ≤ Module.finrank ℤ 𝕋 ∧
      (∀ φ : 𝕋 →+* ℂ, ∃ (j : Fin s) (σ : K_f j →+* ℂ),
        ∀ t : 𝕋, φ t = σ (algebraMap (𝓞 (K_f j)) (K_f j) (π j t))) ∧
      (∀ (N e : ℕ) (T : ℕ → 𝕋),
        (∀ (φ : 𝕋 →+* ℂ) {q : ℕ}, q.Prime → ¬ (q ∣ 2 * N) →
          ∃ α : Fin 3 → ℂ, (∏ i : Fin 3, α i = 1) ∧ (∀ i : Fin 3, ‖α i‖ = 1) ∧
            φ (T q) = (q : ℂ) ^ e * ∑ i : Fin 3, α i) →
        ∀ j : Fin s, IsTemperedU3HeckeEigenvalues N e (fun q ↦ π j (T q))) := by
  classical
  obtain ⟨hredA, hfdA, hrankA⟩ := isReduced_ratTensor_of_free_reduced 𝕋
  let A := ℚ ⊗[ℤ] 𝕋
  have _ : FiniteDimensional ℚ A := hfdA
  have _ : IsArtinianRing A := IsArtinianRing.of_finite ℚ A
  have _ : IsNoetherianRing A := inferInstance
  have hfinMP : (minimalPrimes A).Finite := minimalPrimes.finite_of_isNoetherianRing A
  let _ : Fintype (minimalPrimes A) := hfinMP.fintype
  let s : ℕ := Fintype.card (minimalPrimes A)
  let eMP : Fin s ≃ minimalPrimes A := (Fintype.equivFin (minimalPrimes A)).symm
  have hMax : ∀ j : Fin s, (eMP j).1.IsMaximal := fun j ↦
    (IsArtinianRing.isPrime_iff_isMaximal (p := (eMP j).1)).mp (eMP j).2.1.1
  have _ : ∀ j : Fin s, (eMP j).1.IsMaximal := hMax
  let emb : ∀ j : Fin s, (A ⧸ (eMP j).1) →ₐ[ℚ] AlgebraicClosure ℚ := fun j ↦
    let _ : Field (A ⧸ (eMP j).1) := Ideal.Quotient.field (eMP j).1
    IsAlgClosed.lift (R := ℚ) (S := A ⧸ (eMP j).1) (M := AlgebraicClosure ℚ)
  let K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ) := fun j ↦
    let _ : Field (A ⧸ (eMP j).1) := Ideal.Quotient.field (eMP j).1
    (emb j).fieldRange
  let eField : ∀ j : Fin s, (A ⧸ (eMP j).1) ≃ₐ[ℚ] K_f j := fun j ↦
    let _ : Field (A ⧸ (eMP j).1) := Ideal.Quotient.field (eMP j).1
    AlgEquiv.ofInjectiveField (emb j)
  let ψ : ∀ j : Fin s, A →ₐ[ℚ] K_f j := fun j ↦
    (eField j).toAlgHom.comp (Ideal.Quotient.mkₐ ℚ (eMP j).1)
  have hψ_surj : ∀ j : Fin s, Function.Surjective (ψ j) := fun j ↦
    (eField j).surjective.comp Ideal.Quotient.mk_surjective
  have hψ_ker : ∀ j : Fin s, RingHom.ker (ψ j).toRingHom = (eMP j).1 := fun j ↦ by
    ext x
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ψ,
      AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, map_eq_zero_iff _ (eField j).injective,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  have hKf : ∀ j : Fin s, FiniteDimensional ℚ (K_f j) := fun j ↦
    Module.Finite.of_surjective (ψ j).toLinearMap (hψ_surj j)
  have _ : ∀ j : Fin s, FiniteDimensional ℚ (K_f j) := hKf
  have hDist : Pairwise fun i j ↦ RingHom.ker (ψ i).toRingHom ≠ RingHom.ker (ψ j).toRingHom :=
    fun i j hij heq ↦ hij (eMP.injective (Subtype.ext (by rwa [← hψ_ker i, ← hψ_ker j])))
  have hSumDeg : ∑ j : Fin s, Module.finrank ℚ (K_f j) ≤ Module.finrank ℤ 𝕋 :=
    hrankA ▸ sum_finrank_numberFields_le_of_distinct_ker_surj (fun j ↦ K_f j) ψ hψ_surj hDist
  let πK : ∀ j : Fin s, 𝕋 →+* K_f j := fun j ↦
    (ψ j).toRingHom.comp (Algebra.TensorProduct.includeRight : 𝕋 →ₐ[ℤ] A).toRingHom
  let πKAlg : ∀ j : Fin s, 𝕋 →ₐ[ℤ] K_f j := fun j ↦
    { toRingHom := πK j, commutes' := fun n ↦ by simp }
  have hInt : ∀ (j : Fin s) (t : 𝕋), IsIntegral ℤ (πK j t) := fun j t ↦
    (Algebra.IsIntegral.isIntegral (R := ℤ) t).map (πKAlg j)
  let π : ∀ j : Fin s, 𝕋 →+* 𝓞 (K_f j) := fun j ↦
    { toFun := fun t ↦ ⟨πK j t, hInt j t⟩
      map_one' := Subtype.ext (map_one (πK j))
      map_mul' := fun a b ↦ Subtype.ext (map_mul (πK j) a b)
      map_zero' := Subtype.ext (map_zero (πK j))
      map_add' := fun a b ↦ Subtype.ext (map_add (πK j) a b) }
  refine ⟨s, K_f, π, hKf, hSumDeg, fun φ ↦ ?_, fun N e T hTemp j σ q hq hqN ↦ ?_⟩
  · let φQ : A →ₐ[ℚ] ℂ := Algebra.TensorProduct.lift (Algebra.ofId ℚ ℂ)
      { toRingHom := φ, commutes' := fun n ↦ by simp } (fun _ _ ↦ mul_comm _ _)
    let P : Ideal A := RingHom.ker φQ.toRingHom
    have hP_prime : P.IsPrime := RingHom.ker_isPrime φQ.toRingHom
    have hP_min : P ∈ minimalPrimes A := by
      refine ⟨⟨hP_prime, bot_le⟩, fun Q hQ hQP ↦ ?_⟩
      have hQ_max : Q.IsMaximal := (IsArtinianRing.isPrime_iff_isMaximal (p := Q)).mp hQ.1
      exact (hQ_max.eq_of_le hP_prime.ne_top hQP).ge
    let j : Fin s := eMP.symm ⟨P, hP_min⟩
    have hjP : (eMP j).1 = P := congrArg Subtype.val (eMP.apply_symm_apply ⟨P, hP_min⟩)
    let liftQuot : (A ⧸ (eMP j).1) →+* ℂ :=
      Ideal.Quotient.lift (eMP j).1 φQ.toRingHom fun a ha ↦ by
        rw [hjP] at ha; exact ha
    refine ⟨j, liftQuot.comp (eField j).symm.toRingHom, fun t ↦ ?_⟩
    change φ t = liftQuot ((eField j).symm ((eField j) (Ideal.Quotient.mk (eMP j).1 (1 ⊗ₜ[ℤ] t))))
    rw [AlgEquiv.symm_apply_apply]
    change φ t = (Algebra.ofId ℚ ℂ) 1 * φ t
    simp
  · obtain ⟨α, hdet, hnorm, htr⟩ := hTemp (σ.comp (πK j)) hq hqN
    exact ⟨α, hdet, hnorm, htr⟩

private theorem pi_integralHecke_reduced_finite_free_finrank {ι : Type*} [Fintype ι]
    (R : ι → Type*) [∀ i, CommRing (R i)] [∀ i, IsReduced (R i)]
    [∀ i, Module.Finite ℤ (R i)] [∀ i, Module.Free ℤ (R i)] :
    IsReduced (∀ i, R i) ∧ Module.Finite ℤ (∀ i, R i) ∧ Module.Free ℤ (∀ i, R i) ∧
      Module.finrank ℤ (∀ i, R i) = ∑ i : ι, Module.finrank ℤ (R i) :=
  ⟨⟨fun x ⟨k, hk⟩ ↦
      funext fun i ↦ IsReduced.eq_zero (x i) ⟨k, by simpa using congrFun hk i⟩⟩,
    inferInstance, inferInstance, Module.finrank_pi_fintype ℤ⟩

private theorem ringHom_pi_factors_through_unique_coord {ι K : Type*} [Finite ι]
    (R : ι → Type*) [∀ i, CommRing (R i)] [Field K] (φ : (∀ i : ι, R i) →+* K) :
    ∃! i₀ : ι, ∃ ψ : R i₀ →+* K, ∀ f : ∀ i : ι, R i, φ f = ψ (f i₀) := by
  classical
  let _ := Fintype.ofFinite ι; let e : ι → (∀ i, R i) := fun i ↦ Pi.single i 1
  have hsum : ∑ i : ι, φ (e i) = 1 := by
    rw [← map_sum, show ∑ i : ι, e i = 1 from funext fun j ↦ by simp [e, Finset.sum_apply],
      map_one]
  obtain ⟨i₀, hi₀_ne⟩ : ∃ i₀, φ (e i₀) ≠ 0 := by by_contra h; push Not at h; simp [h] at hsum
  have hi₀_one : φ (e i₀) = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp (by
      have hsq : φ (e i₀) * φ (e i₀) = φ (e i₀) := by
        rw [← map_mul]; congr 1; funext k
        by_cases hk : k = i₀ <;> first | (subst hk; simp [e]) | simp [e, hk]
      linear_combination hsq)).resolve_left hi₀_ne)
  have hother0 : ∀ j ≠ i₀, φ (e j) = 0 := fun j hj ↦ by
    have hm : φ (e i₀) * φ (e j) = 0 := by
      rw [← map_mul, show e i₀ * e j = 0 from funext fun k ↦ by
        by_cases hk : k = i₀ <;> first | (subst hk; simp [e, hj.symm]) | simp [e, hk], map_zero]
    rwa [hi₀_one, one_mul] at hm
  let ψ : R i₀ →+* K :=
    { toFun := fun r ↦ φ (Pi.single i₀ r), map_one' := hi₀_one
      map_mul' := fun r s ↦ by
        rw [← map_mul]; congr 1; funext k
        by_cases hk : k = i₀ <;> first | (subst hk; simp) | simp [hk]
      map_zero' := by rw [Pi.single_zero, map_zero]
      map_add' := fun r s ↦ by rw [← map_add, Pi.single_add] }
  refine ⟨i₀, ⟨ψ, fun f ↦ ?_⟩, fun j ⟨ψ', hψ'⟩ ↦ by_contra fun hne ↦
    one_ne_zero ((by rw [hψ' (e j)]; simp [e] : φ (e j) = 1).symm.trans (hother0 j hne))⟩
  have hfe : f * e i₀ = Pi.single i₀ (f i₀) := funext fun k ↦ by
    by_cases hk : k = i₀ <;> first | (subst hk; simp [e]) | simp [e, hk]
  calc φ f = φ f * φ (e i₀) := by rw [hi₀_one, mul_one]
    _ = ψ (f i₀) := by rw [← map_mul, hfe]; rfl


/-- Canonical product ring homomorphism $\mathbb{T}_0 \to+* \prod_{j : \mathrm{Fin}\,s}
\mathcal{O}_{K_f(j)}$ induced by a family of integral eigenfield projections $\pi_0$. -/
@[expose] def decompEmbed {𝕋₀ : Type*} [CommRing 𝕋₀] {s : ℕ}
    {K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ)}
    (π₀ : ∀ j : Fin s, 𝕋₀ →+* 𝓞 (K_f j)) :
    𝕋₀ →+* (∀ j : Fin s, 𝓞 (K_f j)) :=
  RingHom.pi π₀

/-- Coordinate evaluation of `decompEmbed`. -/
@[simp] theorem decompEmbed_apply {𝕋₀ : Type*} [CommRing 𝕋₀] {s : ℕ}
    {K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ)}
    (π₀ : ∀ j : Fin s, 𝕋₀ →+* 𝓞 (K_f j)) (x : 𝕋₀) (j : Fin s) :
    decompEmbed π₀ x j = π₀ j x := rfl

private lemma exists_complex_hom_ne_zero_of_reduced_free {𝕋 : Type*} [CommRing 𝕋] [IsReduced 𝕋]
    [Module.Finite ℤ 𝕋] [Module.Free ℤ 𝕋] {x : 𝕋} (hx : x ≠ 0) :
    ∃ φ : 𝕋 →+* ℂ, φ x ≠ 0 := by
  obtain ⟨hredA, hfdA, _⟩ := isReduced_ratTensor_of_free_reduced 𝕋
  let A := ℚ ⊗[ℤ] 𝕋
  have _ : FiniteDimensional ℚ A := hfdA
  have _ : IsArtinianRing A := IsArtinianRing.of_finite ℚ A
  have hxA : (1 : ℚ) ⊗ₜ[ℤ] x ≠ (0 : A) := fun h0 ↦
    hx (ratTensor_includeRight_injective (by simpa using h0))
  have hnotnil : ¬ IsNilpotent ((1 : ℚ) ⊗ₜ[ℤ] x) := fun hnil ↦ hxA (hredA.eq_zero _ hnil)
  rw [← mem_nilradical, nilradical_eq_sInf] at hnotnil
  simp only [Submodule.mem_sInf, Set.mem_ofPred_eq, not_forall] at hnotnil
  obtain ⟨P, hP_prime, hxP⟩ := hnotnil
  let P' : Ideal A := P
  have _ : P'.IsPrime := hP_prime
  have _ : P'.IsMaximal := (IsArtinianRing.isPrime_iff_isMaximal (p := P')).mp hP_prime
  let _ : Field (A ⧸ P') := Ideal.Quotient.field P'
  have _ : FiniteDimensional ℚ (A ⧸ P') :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℚ P').toLinearMap Ideal.Quotient.mk_surjective
  have _ : Algebra.IsAlgebraic ℚ (A ⧸ P') := Algebra.IsAlgebraic.of_finite ℚ (A ⧸ P')
  have _ : Module.IsTorsionFree ℚ (A ⧸ P') :=
    Module.IsTorsionFree.of_smul_eq_zero fun {q y} hqy ↦ by
      rw [Algebra.smul_def, mul_eq_zero] at hqy
      exact hqy.imp_left fun h0 ↦
        (algebraMap ℚ (A ⧸ P')).injective (h0.trans (map_zero _).symm)
  let emb : (A ⧸ P') →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let φ : 𝕋 →+* ℂ :=
    emb.toRingHom.comp ((Ideal.Quotient.mk P').comp
      (Algebra.TensorProduct.includeRight : 𝕋 →ₐ[ℤ] A).toRingHom)
  refine ⟨φ, fun h0 ↦ hxP ?_⟩
  have hmk : Ideal.Quotient.mk P' ((1 : ℚ) ⊗ₜ[ℤ] x) = 0 := emb.injective (by simpa [φ] using h0)
  exact Ideal.Quotient.eq_zero_iff_mem.mp hmk

private lemma finrank_pi_ringOfIntegers {s : ℕ}
    (K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ))
    (hKf : ∀ j : Fin s, FiniteDimensional ℚ (K_f j)) :
    Module.finrank ℤ (∀ j : Fin s, 𝓞 (K_f j)) = ∑ j : Fin s, Module.finrank ℚ (K_f j) := by
  have _ : ∀ j : Fin s, NumberField (K_f j) := fun j ↦
    let _ := hKf j; NumberField.of_module_finite ℚ (K_f j)
  rw [Module.finrank_pi_fintype ℤ]
  exact Finset.sum_congr rfl fun j _ ↦ RingOfIntegers.rank (K_f j)

private lemma linearMap_finrank_le_of_injective_int {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module.Finite ℤ N] (f : M →ₗ[ℤ] N) (hf : Function.Injective f) :
    Module.finrank ℤ M ≤ Module.finrank ℤ N := by
  have h1 : Module.finrank ℤ (LinearMap.range f) = Module.finrank ℤ M :=
    (LinearEquiv.ofInjective f hf).symm.finrank_eq
  rw [← h1]
  exact Submodule.finrank_le (LinearMap.range f)

/-- **Exactness of Reduced Integral Hecke Number-Field Decompositions**:
whenever `(s, K_f, π₀)` is a number-field decomposition of a reduced finite-free commutative
`ℤ`-algebra `𝕋₀` with `∑ j, [K_f j : ℚ] ≤ Module.finrank ℤ 𝕋₀` through which every complex
specialization `φ : 𝕋₀ →+* ℂ` factors, the product map `decompEmbed π₀` is automatically injective
and the degree sum is exact: `∑ j, [K_f j : ℚ] = Module.finrank ℤ 𝕋₀`. -/
theorem decompEmbed_injective_and_sum_finrank_eq
    {𝕋₀ : Type*} [CommRing 𝕋₀] [IsReduced 𝕋₀] [Module.Finite ℤ 𝕋₀] [Module.Free ℤ 𝕋₀]
    {s : ℕ} (K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ))
    (hKf : ∀ j : Fin s, FiniteDimensional ℚ (K_f j))
    (π₀ : ∀ j : Fin s, 𝕋₀ →+* 𝓞 (K_f j))
    (hSum : (∑ j : Fin s, Module.finrank ℚ (K_f j)) ≤ Module.finrank ℤ 𝕋₀)
    (hFact : ∀ φ : 𝕋₀ →+* ℂ, ∃ (j : Fin s) (σ : K_f j →+* ℂ),
      ∀ t : 𝕋₀, φ t = σ (algebraMap (𝓞 (K_f j)) (K_f j) (π₀ j t))) :
    Function.Injective (decompEmbed π₀) ∧
      (∑ j : Fin s, Module.finrank ℚ (K_f j)) = Module.finrank ℤ 𝕋₀ ∧
      Module.finrank ℤ (∀ j : Fin s, 𝓞 (K_f j)) = Module.finrank ℤ 𝕋₀ := by
  have _ : ∀ j : Fin s, NumberField (K_f j) := fun j ↦
    let _ := hKf j; NumberField.of_module_finite ℚ (K_f j)
  have hinj : Function.Injective (decompEmbed π₀) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    obtain ⟨φ, hφ⟩ := exists_complex_hom_ne_zero_of_reduced_free hx0
    obtain ⟨j, σ, hσ⟩ := hFact φ
    have hxj : π₀ j x = 0 := congrFun hx j
    apply hφ
    rw [hσ x, hxj, map_zero, map_zero]
  have hle : Module.finrank ℤ 𝕋₀ ≤ Module.finrank ℤ (∀ j : Fin s, 𝓞 (K_f j)) :=
    linearMap_finrank_le_of_injective_int (decompEmbed π₀).toIntLinearMap hinj
  have hpi : Module.finrank ℤ (∀ j : Fin s, 𝓞 (K_f j)) =
      ∑ j : Fin s, Module.finrank ℚ (K_f j) := finrank_pi_ringOfIntegers K_f hKf
  have heq : ∑ j : Fin s, Module.finrank ℚ (K_f j) = Module.finrank ℤ 𝕋₀ :=
    le_antisymm hSum (hpi ▸ hle)
  exact ⟨hinj, heq, hpi.trans heq⟩

/-- Canonical `ℚ`-algebra isomorphism `ℚ ⊗[ℤ] 𝕋₀ ≃ₐ[ℚ] ∀ j, K_f j` induced by a number-field
decomposition `(s, K_f, π₀)` satisfying `hSum` and `hFact`. -/
theorem decompEmbed_ratTensor_equiv
    {𝕋₀ : Type*} [CommRing 𝕋₀] [IsReduced 𝕋₀] [Module.Finite ℤ 𝕋₀] [Module.Free ℤ 𝕋₀]
    {s : ℕ} (K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ))
    (hKf : ∀ j : Fin s, FiniteDimensional ℚ (K_f j))
    (π₀ : ∀ j : Fin s, 𝕋₀ →+* 𝓞 (K_f j))
    (hSum : (∑ j : Fin s, Module.finrank ℚ (K_f j)) ≤ Module.finrank ℤ 𝕋₀)
    (hFact : ∀ φ : 𝕋₀ →+* ℂ, ∃ (j : Fin s) (σ : K_f j →+* ℂ),
      ∀ t : 𝕋₀, φ t = σ (algebraMap (𝓞 (K_f j)) (K_f j) (π₀ j t))) :
    ∃ e : (ℚ ⊗[ℤ] 𝕋₀) ≃ₐ[ℚ] (∀ j : Fin s, K_f j),
      ∀ (x : 𝕋₀) (j : Fin s),
        e ((1 : ℚ) ⊗ₜ[ℤ] x) j = algebraMap (𝓞 (K_f j)) (K_f j) (π₀ j x) := by
  obtain ⟨hinj, hSumEq, _⟩ :=
    decompEmbed_injective_and_sum_finrank_eq K_f hKf π₀ hSum hFact
  let toPiK : 𝕋₀ →ₐ[ℤ] (∀ j : Fin s, K_f j) :=
    { toFun := fun x j ↦ algebraMap (𝓞 (K_f j)) (K_f j) (π₀ j x)
      map_one' := funext fun j ↦ by simp
      map_mul' := fun a b ↦ funext fun j ↦ by simp
      map_zero' := funext fun j ↦ by simp
      map_add' := fun a b ↦ funext fun j ↦ by simp
      commutes' := fun z ↦ funext fun j ↦ by simp }
  let fQ : (ℚ ⊗[ℤ] 𝕋₀) →ₐ[ℚ] (∀ j : Fin s, K_f j) :=
    Algebra.TensorProduct.lift (Algebra.ofId ℚ (∀ j : Fin s, K_f j)) toPiK
      (fun _ _ ↦ mul_comm _ _)
  have hfQ_tmul : ∀ (x : 𝕋₀) (j : Fin s),
      fQ ((1 : ℚ) ⊗ₜ[ℤ] x) j = algebraMap (𝓞 (K_f j)) (K_f j) (π₀ j x) := fun x j ↦ by
    change ((Algebra.ofId ℚ (∀ k, K_f k) 1) * toPiK x) j = _
    simp [toPiK]
  have hfQ_inj : Function.Injective fQ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨d, t, hd_pos, hdt⟩ := ratTensor_clear_denom x
    have hdt0 : fQ ((1 : ℚ) ⊗ₜ[ℤ] t) = 0 := by
      rw [← hdt, map_smul, hx, smul_zero]
    have ht0 : t = 0 := by
      apply hinj
      rw [map_zero]
      exact funext fun j ↦ Subtype.ext <| by
        change algebraMap (𝓞 (K_f j)) (K_f j) (π₀ j t) = 0
        rw [← hfQ_tmul t j, hdt0]; rfl
    rw [ht0, TensorProduct.tmul_zero] at hdt
    have hinv := congrArg ((d : ℚ)⁻¹ • ·) hdt
    rwa [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd_pos.ne'),
      one_smul, smul_zero] at hinv
  have _ : FiniteDimensional ℚ (ℚ ⊗[ℤ] 𝕋₀) :=
    Module.Finite.of_basis ((Module.Free.chooseBasis ℤ 𝕋₀).baseChange ℚ)
  have hdom_rk : Module.finrank ℚ (ℚ ⊗[ℤ] 𝕋₀) = Module.finrank ℤ 𝕋₀ := by
    rw [Module.finrank_eq_card_basis ((Module.Free.chooseBasis ℤ 𝕋₀).baseChange ℚ),
      ← Module.finrank_eq_card_basis (Module.Free.chooseBasis ℤ 𝕋₀)]
  have _ : ∀ j : Fin s, FiniteDimensional ℚ (K_f j) := hKf
  have hcod_rk : Module.finrank ℚ (∀ j : Fin s, K_f j) = Module.finrank ℤ 𝕋₀ := by
    rw [Module.finrank_pi_fintype ℚ, hSumEq]
  have hfQ_surj : Function.Surjective fQ :=
    LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hdom_rk.trans hcod_rk.symm) |>.mp
      hfQ_inj
  exact ⟨AlgEquiv.ofBijective fQ ⟨hfQ_inj, hfQ_surj⟩, hfQ_tmul⟩

/-- **Exact Canonical Number-Field Decomposition of Any Reduced Finite-Free Integral Hecke Ring**:
strengthens `exists_numberField_decomposition_of_reduced_integralHecke` with injectivity of
`decompEmbed π₀` and exact rank equality `∑ j, [K_f j : ℚ] = Module.finrank ℤ 𝕋₀`. -/
theorem exists_exact_numberField_decomposition_of_reduced_integralHecke
    (𝕋₀ : Type*) [CommRing 𝕋₀] [IsReduced 𝕋₀] [Module.Finite ℤ 𝕋₀] [Module.Free ℤ 𝕋₀] :
    ∃ (s : ℕ) (K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ))
      (π₀ : ∀ j : Fin s, 𝕋₀ →+* 𝓞 (K_f j)),
      (∀ j : Fin s, FiniteDimensional ℚ (K_f j)) ∧
      Function.Injective (decompEmbed π₀) ∧
      (∑ j : Fin s, Module.finrank ℚ (K_f j)) = Module.finrank ℤ 𝕋₀ ∧
      (∀ φ : 𝕋₀ →+* ℂ, ∃ (j : Fin s) (σ : K_f j →+* ℂ),
        ∀ t : 𝕋₀, φ t = σ (algebraMap (𝓞 (K_f j)) (K_f j) (π₀ j t))) := by
  obtain ⟨s, K_f, π₀, hKf, hSum, hFact, _⟩ :=
    exists_numberField_decomposition_of_reduced_integralHecke 𝕋₀
  obtain ⟨hinj, heq, _⟩ := decompEmbed_injective_and_sum_finrank_eq K_f hKf π₀ hSum hFact
  exact ⟨s, K_f, π₀, hKf, hinj, heq, hFact⟩

end ExactDecomposition

/-! ### Section 2: Zero-Rank-Blowup Integral Order Adjoining & Unique Factorization -/

section OrderAdjoining

/-- Integral lift of an arbitrarily indexed family `t : ι → ∀ j, K_f j` whose coordinates lie in
`Set.range (algebraMap (𝓞 (K_f j)) (K_f j))`. -/
@[expose] def integralLiftOfRangeFamily {ι : Type*} {s : ℕ}
    {K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ)}
    (t : ι → ∀ j : Fin s, K_f j)
    (ht : ∀ (i : ι) (j : Fin s), t i j ∈ Set.range (algebraMap (𝓞 (K_f j)) (K_f j)))
    (i : ι) (j : Fin s) : 𝓞 (K_f j) :=
  (ht i j).choose

/-- `integralLiftOfRangeFamily` maps back to `t i j` under `algebraMap`. -/
@[simp] theorem algebraMap_integralLiftOfRangeFamily {ι : Type*} {s : ℕ}
    {K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ)}
    (t : ι → ∀ j : Fin s, K_f j)
    (ht : ∀ (i : ι) (j : Fin s), t i j ∈ Set.range (algebraMap (𝓞 (K_f j)) (K_f j)))
    (i : ι) (j : Fin s) :
    algebraMap (𝓞 (K_f j)) (K_f j) (integralLiftOfRangeFamily t ht i j) = t i j :=
  (ht i j).choose_spec

/-- Integral lift of a family $t : \mathbb{N} \to \prod_j K_f(j)$ whose coordinates lie in
$\mathrm{range}(\mathcal{O}_{K_f(j)} \to K_f(j))$. -/
@[expose] def integralLiftOfRange {s : ℕ}
    {K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ)}
    (t : ℕ → ∀ j : Fin s, K_f j)
    (ht : ∀ (q : ℕ) (j : Fin s), t q j ∈ Set.range (algebraMap (𝓞 (K_f j)) (K_f j)))
    (q : ℕ) (j : Fin s) : 𝓞 (K_f j) :=
  (ht q j).choose

/-- `integralLiftOfRange` maps back to `t q j` under `algebraMap`. -/
@[simp] theorem algebraMap_integralLiftOfRange {s : ℕ}
    {K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ)}
    (t : ℕ → ∀ j : Fin s, K_f j)
    (ht : ∀ (q : ℕ) (j : Fin s), t q j ∈ Set.range (algebraMap (𝓞 (K_f j)) (K_f j)))
    (q : ℕ) (j : Fin s) :
    algebraMap (𝓞 (K_f j)) (K_f j) (integralLiftOfRange t ht q j) = t q j :=
  (ht q j).choose_spec

/-- Integral order generated over `ℤ` inside `∀ j : Fin s, 𝓞 (K_f j)` by the image of
`decompEmbed π₀` together with an arbitrary subset `S` of integral tuples. -/
@[expose] def adjoinedOrder {𝕋₀ : Type*} [CommRing 𝕋₀] {s : ℕ}
    {K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ)}
    (π₀ : ∀ j : Fin s, 𝕋₀ →+* 𝓞 (K_f j))
    (S : Set (∀ j : Fin s, 𝓞 (K_f j))) :
    Subalgebra ℤ (∀ j : Fin s, 𝓞 (K_f j)) :=
  Algebra.adjoin ℤ (Set.range (decompEmbed π₀) ∪ S)

/-- Canonical ring inclusion `𝕋₀ →+* adjoinedOrder π₀ S`. -/
@[expose] def adjoinedOrderIncl {𝕋₀ : Type*} [CommRing 𝕋₀] {s : ℕ}
    {K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ)}
    (π₀ : ∀ j : Fin s, 𝕋₀ →+* 𝓞 (K_f j))
    (S : Set (∀ j : Fin s, 𝓞 (K_f j))) :
    𝕋₀ →+* adjoinedOrder π₀ S where
  toFun x := ⟨decompEmbed π₀ x, Algebra.subset_adjoin (Or.inl ⟨x, rfl⟩)⟩
  map_one' := Subtype.ext (map_one (decompEmbed π₀))
  map_mul' a b := Subtype.ext (map_mul (decompEmbed π₀) a b)
  map_zero' := Subtype.ext (map_zero (decompEmbed π₀))
  map_add' a b := Subtype.ext (map_add (decompEmbed π₀) a b)

/-- Adjoined operator corresponding to index `i : ι` inside
`adjoinedOrder π₀ (Set.range t_int)`. -/
@[expose] def adjoinedOrderOp {𝕋₀ ι : Type*} [CommRing 𝕋₀] {s : ℕ}
    {K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ)}
    (π₀ : ∀ j : Fin s, 𝕋₀ →+* 𝓞 (K_f j))
    (t_int : ι → ∀ j : Fin s, 𝓞 (K_f j)) (i : ι) :
    adjoinedOrder π₀ (Set.range t_int) :=
  ⟨t_int i, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩

/-- Coordinate projection `adjoinedOrder π₀ S →+* 𝓞 (K_f j)`. -/
@[expose] def adjoinedOrderProj {𝕋₀ : Type*} [CommRing 𝕋₀] {s : ℕ}
    {K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ)}
    (π₀ : ∀ j : Fin s, 𝕋₀ →+* 𝓞 (K_f j))
    (S : Set (∀ j : Fin s, 𝓞 (K_f j))) (j : Fin s) :
    adjoinedOrder π₀ S →+* 𝓞 (K_f j) :=
  (Pi.evalRingHom (fun k : Fin s ↦ 𝓞 (K_f k)) j).comp (adjoinedOrder π₀ S).val.toRingHom

/-- Coordinate value of `adjoinedOrderIncl`. -/
@[simp] theorem adjoinedOrderIncl_val {𝕋₀ : Type*} [CommRing 𝕋₀] {s : ℕ}
    {K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ)}
    (π₀ : ∀ j : Fin s, 𝕋₀ →+* 𝓞 (K_f j))
    (S : Set (∀ j : Fin s, 𝓞 (K_f j))) (x : 𝕋₀) (j : Fin s) :
    (adjoinedOrderIncl π₀ S x).1 j = π₀ j x := rfl

/-- Coordinate value of `adjoinedOrderOp`. -/
@[simp] theorem adjoinedOrderOp_val {𝕋₀ ι : Type*} [CommRing 𝕋₀] {s : ℕ}
    {K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ)}
    (π₀ : ∀ j : Fin s, 𝕋₀ →+* 𝓞 (K_f j))
    (t_int : ι → ∀ j : Fin s, 𝓞 (K_f j)) (i : ι) (j : Fin s) :
    (adjoinedOrderOp π₀ t_int i).1 j = t_int i j := rfl

/-- Evaluation of `adjoinedOrderProj`. -/
@[simp] theorem adjoinedOrderProj_apply {𝕋₀ : Type*} [CommRing 𝕋₀] {s : ℕ}
    {K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ)}
    (π₀ : ∀ j : Fin s, 𝕋₀ →+* 𝓞 (K_f j))
    (S : Set (∀ j : Fin s, 𝓞 (K_f j))) (j : Fin s)
    (u : adjoinedOrder π₀ S) :
    adjoinedOrderProj π₀ S j u = u.1 j := rfl

/-- Integral Hecke order generated over `ℤ` inside `∀ j : Fin s, 𝓞 (K_f j)` by the image of
`decompEmbed π₀` and an integral operator family `t_int : ℕ → ∀ j : Fin s, 𝓞 (K_f j)`. -/
@[expose] def adjoinedHeckeOrder {𝕋₀ : Type*} [CommRing 𝕋₀] {s : ℕ}
    {K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ)}
    (π₀ : ∀ j : Fin s, 𝕋₀ →+* 𝓞 (K_f j))
    (t_int : ℕ → ∀ j : Fin s, 𝓞 (K_f j)) :
    Subalgebra ℤ (∀ j : Fin s, 𝓞 (K_f j)) :=
  Algebra.adjoin ℤ (Set.range (decompEmbed π₀) ∪ Set.range t_int)

/-- Canonical ring inclusion
$\iota : \mathbb{T}_0 \to+* \mathrm{adjoinedHeckeOrder}\ \pi_0\ t_{\mathrm{int}}$. -/
@[expose] def adjoinedHeckeOrderIncl {𝕋₀ : Type*} [CommRing 𝕋₀] {s : ℕ}
    {K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ)}
    (π₀ : ∀ j : Fin s, 𝕋₀ →+* 𝓞 (K_f j))
    (t_int : ℕ → ∀ j : Fin s, 𝓞 (K_f j)) :
    𝕋₀ →+* adjoinedHeckeOrder π₀ t_int where
  toFun x := ⟨decompEmbed π₀ x, Algebra.subset_adjoin (Or.inl ⟨x, rfl⟩)⟩
  map_one' := Subtype.ext (map_one (decompEmbed π₀))
  map_mul' a b := Subtype.ext (map_mul (decompEmbed π₀) a b)
  map_zero' := Subtype.ext (map_zero (decompEmbed π₀))
  map_add' a b := Subtype.ext (map_add (decompEmbed π₀) a b)

/-- Unscaled adjoined operator
$T_{\mathrm{op}}(q) \in \mathrm{adjoinedHeckeOrder}\ \pi_0\ t_{\mathrm{int}}$. -/
@[expose] def adjoinedHeckeOrderOp {𝕋₀ : Type*} [CommRing 𝕋₀] {s : ℕ}
    {K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ)}
    (π₀ : ∀ j : Fin s, 𝕋₀ →+* 𝓞 (K_f j))
    (t_int : ℕ → ∀ j : Fin s, 𝓞 (K_f j)) (q : ℕ) :
    adjoinedHeckeOrder π₀ t_int :=
  ⟨t_int q, Algebra.subset_adjoin (Or.inr ⟨q, rfl⟩)⟩

/-- Coordinate projection
$\mathrm{adjoinedHeckeOrder}\ \pi_0\ t_{\mathrm{int}} \to+* \mathcal{O}_{K_f(j)}$. -/
@[expose] def adjoinedHeckeOrderProj {𝕋₀ : Type*} [CommRing 𝕋₀] {s : ℕ}
    {K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ)}
    (π₀ : ∀ j : Fin s, 𝕋₀ →+* 𝓞 (K_f j))
    (t_int : ℕ → ∀ j : Fin s, 𝓞 (K_f j)) (j : Fin s) :
    adjoinedHeckeOrder π₀ t_int →+* 𝓞 (K_f j) :=
  (Pi.evalRingHom (fun k : Fin s ↦ 𝓞 (K_f k)) j).comp (adjoinedHeckeOrder π₀ t_int).val.toRingHom

/-- Coordinate value of `adjoinedHeckeOrderIncl`. -/
@[simp] theorem adjoinedHeckeOrderIncl_val {𝕋₀ : Type*} [CommRing 𝕋₀] {s : ℕ}
    {K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ)}
    (π₀ : ∀ j : Fin s, 𝕋₀ →+* 𝓞 (K_f j))
    (t_int : ℕ → ∀ j : Fin s, 𝓞 (K_f j)) (x : 𝕋₀) (j : Fin s) :
    (adjoinedHeckeOrderIncl π₀ t_int x).1 j = π₀ j x := rfl

/-- Coordinate value of `adjoinedHeckeOrderOp`. -/
@[simp] theorem adjoinedHeckeOrderOp_val {𝕋₀ : Type*} [CommRing 𝕋₀] {s : ℕ}
    {K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ)}
    (π₀ : ∀ j : Fin s, 𝕋₀ →+* 𝓞 (K_f j))
    (t_int : ℕ → ∀ j : Fin s, 𝓞 (K_f j)) (q : ℕ) (j : Fin s) :
    (adjoinedHeckeOrderOp π₀ t_int q).1 j = t_int q j := rfl

/-- Evaluation of `adjoinedHeckeOrderProj`. -/
@[simp] theorem adjoinedHeckeOrderProj_apply {𝕋₀ : Type*} [CommRing 𝕋₀] {s : ℕ}
    {K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ)}
    (π₀ : ∀ j : Fin s, 𝕋₀ →+* 𝓞 (K_f j))
    (t_int : ℕ → ∀ j : Fin s, 𝓞 (K_f j)) (j : Fin s)
    (u : adjoinedHeckeOrder π₀ t_int) :
    adjoinedHeckeOrderProj π₀ t_int j u = u.1 j := rfl

/-- Any adjoined integral order `adjoinedOrder π₀ S` inside `∀ j, 𝓞 (K_f j)` is reduced. -/
theorem adjoinedOrder_isReduced {𝕋₀ : Type*} [CommRing 𝕋₀] {s : ℕ}
    {K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ)}
    (π₀ : ∀ j : Fin s, 𝕋₀ →+* 𝓞 (K_f j))
    (S : Set (∀ j : Fin s, 𝓞 (K_f j))) :
    IsReduced (adjoinedOrder π₀ S) :=
  ⟨fun u ⟨n, hn⟩ ↦ Subtype.ext <| funext fun j ↦
    IsReduced.eq_zero (u.1 j) ⟨n, by simpa using congrFun (congrArg Subtype.val hn) j⟩⟩

/-- Any adjoined integral order `adjoinedOrder π₀ S` inside `∀ j, 𝓞 (K_f j)` is finite over `ℤ`. -/
theorem adjoinedOrder_finite {𝕋₀ : Type*} [CommRing 𝕋₀] {s : ℕ}
    (K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ))
    (hKf : ∀ j : Fin s, FiniteDimensional ℚ (K_f j))
    (π₀ : ∀ j : Fin s, 𝕋₀ →+* 𝓞 (K_f j))
    (S : Set (∀ j : Fin s, 𝓞 (K_f j))) :
    Module.Finite ℤ (adjoinedOrder π₀ S) := by
  have _ : ∀ j : Fin s, NumberField (K_f j) := fun j ↦
    let _ := hKf j; NumberField.of_module_finite ℚ (K_f j)
  exact Module.Finite.of_injective (adjoinedOrder π₀ S).toSubmodule.subtype Subtype.val_injective

/-- Any adjoined integral order `adjoinedOrder π₀ S` inside `∀ j, 𝓞 (K_f j)` is free over `ℤ`. -/
theorem adjoinedOrder_free {𝕋₀ : Type*} [CommRing 𝕋₀] {s : ℕ}
    (K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ))
    (hKf : ∀ j : Fin s, FiniteDimensional ℚ (K_f j))
    (π₀ : ∀ j : Fin s, 𝕋₀ →+* 𝓞 (K_f j))
    (S : Set (∀ j : Fin s, 𝓞 (K_f j))) :
    Module.Free ℤ (adjoinedOrder π₀ S) := by
  have _ : ∀ j : Fin s, NumberField (K_f j) := fun j ↦
    let _ := hKf j; NumberField.of_module_finite ℚ (K_f j)
  let bPi := Module.Free.chooseBasis ℤ (∀ j : Fin s, 𝓞 (K_f j))
  exact Module.Free.of_basis (Submodule.basisOfPid bPi (adjoinedOrder π₀ S).toSubmodule).2

/-- If `decompEmbed π₀` is injective, then the canonical inclusion `adjoinedOrderIncl π₀ S` is
injective. -/
theorem adjoinedOrderIncl_injective {𝕋₀ : Type*} [CommRing 𝕋₀] {s : ℕ}
    {K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ)}
    (π₀ : ∀ j : Fin s, 𝕋₀ →+* 𝓞 (K_f j))
    (S : Set (∀ j : Fin s, 𝓞 (K_f j)))
    (hEmbInj : Function.Injective (decompEmbed π₀)) :
    Function.Injective (adjoinedOrderIncl π₀ S) :=
  fun _ _ hab ↦ hEmbInj (congrArg Subtype.val hab)

/-- **Zero-Rank-Blowup**: adjoining any subset `S` of integral tuples inside `∀ j, 𝓞 (K_f j)` to a
reduced finite-free `ℤ`-algebra `𝕋₀` with number-field decomposition `(s, K_f, π₀)` preserves the
exact `ℤ`-rank. -/
theorem adjoinedOrder_finrank_eq
    {𝕋₀ : Type*} [CommRing 𝕋₀] [IsReduced 𝕋₀] [Module.Finite ℤ 𝕋₀] [Module.Free ℤ 𝕋₀]
    {s : ℕ} (K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ))
    (hKf : ∀ j : Fin s, FiniteDimensional ℚ (K_f j))
    (π₀ : ∀ j : Fin s, 𝕋₀ →+* 𝓞 (K_f j))
    (hSum : (∑ j : Fin s, Module.finrank ℚ (K_f j)) ≤ Module.finrank ℤ 𝕋₀)
    (hFact : ∀ φ : 𝕋₀ →+* ℂ, ∃ (j : Fin s) (σ : K_f j →+* ℂ),
      ∀ t : 𝕋₀, φ t = σ (algebraMap (𝓞 (K_f j)) (K_f j) (π₀ j t)))
    (S : Set (∀ j : Fin s, 𝓞 (K_f j))) :
    Module.finrank ℤ (adjoinedOrder π₀ S) = Module.finrank ℤ 𝕋₀ := by
  have _ : ∀ j : Fin s, NumberField (K_f j) := fun j ↦
    let _ := hKf j; NumberField.of_module_finite ℚ (K_f j)
  obtain ⟨hEmbInj, _, hPiRank⟩ :=
    decompEmbed_injective_and_sum_finrank_eq K_f hKf π₀ hSum hFact
  have _ : Module.Finite ℤ (adjoinedOrder π₀ S) := adjoinedOrder_finite K_f hKf π₀ S
  have hRankGe : Module.finrank ℤ 𝕋₀ ≤ Module.finrank ℤ (adjoinedOrder π₀ S) :=
    linearMap_finrank_le_of_injective_int (adjoinedOrderIncl π₀ S).toIntLinearMap
      (adjoinedOrderIncl_injective π₀ S hEmbInj)
  have hRankLe : Module.finrank ℤ (adjoinedOrder π₀ S) ≤ Module.finrank ℤ 𝕋₀ :=
    (linearMap_finrank_le_of_injective_int (adjoinedOrder π₀ S).toSubmodule.subtype
      Subtype.val_injective).trans_eq hPiRank
  exact le_antisymm hRankLe hRankGe

/-- Canonical `ℚ`-algebra isomorphism `ℚ ⊗[ℤ] adjoinedOrder π₀ S ≃ₐ[ℚ] ∀ j, K_f j`. -/
theorem adjoinedOrder_ratTensor_equiv
    {𝕋₀ : Type*} [CommRing 𝕋₀] [IsReduced 𝕋₀] [Module.Finite ℤ 𝕋₀] [Module.Free ℤ 𝕋₀]
    {s : ℕ} (K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ))
    (hKf : ∀ j : Fin s, FiniteDimensional ℚ (K_f j))
    (π₀ : ∀ j : Fin s, 𝕋₀ →+* 𝓞 (K_f j))
    (hSum : (∑ j : Fin s, Module.finrank ℚ (K_f j)) ≤ Module.finrank ℤ 𝕋₀)
    (hFact : ∀ φ : 𝕋₀ →+* ℂ, ∃ (j : Fin s) (σ : K_f j →+* ℂ),
      ∀ t : 𝕋₀, φ t = σ (algebraMap (𝓞 (K_f j)) (K_f j) (π₀ j t)))
    (S : Set (∀ j : Fin s, 𝓞 (K_f j))) :
    let 𝕋 := adjoinedOrder π₀ S
    ∃ e : (ℚ ⊗[ℤ] 𝕋) ≃ₐ[ℚ] (∀ j : Fin s, K_f j),
      ∀ (u : 𝕋) (j : Fin s),
        e ((1 : ℚ) ⊗ₜ[ℤ] u) j = algebraMap (𝓞 (K_f j)) (K_f j) (u.1 j) := by
  intro 𝕋
  have _ : Module.Finite ℤ 𝕋 := adjoinedOrder_finite K_f hKf π₀ S
  have _ : Module.Free ℤ 𝕋 := adjoinedOrder_free K_f hKf π₀ S
  obtain ⟨_, hSumEq, _⟩ := decompEmbed_injective_and_sum_finrank_eq K_f hKf π₀ hSum hFact
  have hRankEq : Module.finrank ℤ 𝕋 = Module.finrank ℤ 𝕋₀ :=
    adjoinedOrder_finrank_eq K_f hKf π₀ hSum hFact S
  let toPiK : 𝕋 →ₐ[ℤ] (∀ j : Fin s, K_f j) :=
    { toFun := fun u j ↦ algebraMap (𝓞 (K_f j)) (K_f j) (u.1 j)
      map_one' := funext fun j ↦ by simp
      map_mul' := fun a b ↦ funext fun j ↦ by simp
      map_zero' := funext fun j ↦ by simp
      map_add' := fun a b ↦ funext fun j ↦ by simp
      commutes' := fun z ↦ funext fun j ↦ by simp }
  let fQ : (ℚ ⊗[ℤ] 𝕋) →ₐ[ℚ] (∀ j : Fin s, K_f j) :=
    Algebra.TensorProduct.lift (Algebra.ofId ℚ (∀ j : Fin s, K_f j)) toPiK
      (fun _ _ ↦ mul_comm _ _)
  have hfQ_tmul : ∀ (u : 𝕋) (j : Fin s),
      fQ ((1 : ℚ) ⊗ₜ[ℤ] u) j = algebraMap (𝓞 (K_f j)) (K_f j) (u.1 j) := fun u j ↦ by
    change ((Algebra.ofId ℚ (∀ k, K_f k) 1) * toPiK u) j = _
    simp [toPiK]
  have hfQ_inj : Function.Injective fQ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨d, u, hd_pos, hdu⟩ := ratTensor_clear_denom x
    have hdu0 : fQ ((1 : ℚ) ⊗ₜ[ℤ] u) = 0 := by
      rw [← hdu, map_smul, hx, smul_zero]
    have hu0 : u = 0 := Subtype.ext <| funext fun j ↦ Subtype.ext <| by
      change algebraMap (𝓞 (K_f j)) (K_f j) (u.1 j) = 0
      rw [← hfQ_tmul u j, hdu0]; rfl
    rw [hu0, TensorProduct.tmul_zero] at hdu
    have hinv := congrArg ((d : ℚ)⁻¹ • ·) hdu
    rwa [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd_pos.ne'),
      one_smul, smul_zero] at hinv
  have _ : FiniteDimensional ℚ (ℚ ⊗[ℤ] 𝕋) :=
    Module.Finite.of_basis ((Module.Free.chooseBasis ℤ 𝕋).baseChange ℚ)
  have hdom_rk : Module.finrank ℚ (ℚ ⊗[ℤ] 𝕋) = Module.finrank ℤ 𝕋₀ := by
    rw [Module.finrank_eq_card_basis ((Module.Free.chooseBasis ℤ 𝕋).baseChange ℚ),
      ← Module.finrank_eq_card_basis (Module.Free.chooseBasis ℤ 𝕋), hRankEq]
  have _ : ∀ j : Fin s, FiniteDimensional ℚ (K_f j) := hKf
  have hcod_rk : Module.finrank ℚ (∀ j : Fin s, K_f j) = Module.finrank ℤ 𝕋₀ := by
    rw [Module.finrank_pi_fintype ℚ, hSumEq]
  have hfQ_surj : Function.Surjective fQ :=
    LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hdom_rk.trans hcod_rk.symm) |>.mp
      hfQ_inj
  exact ⟨AlgEquiv.ofBijective fQ ⟨hfQ_inj, hfQ_surj⟩, hfQ_tmul⟩

/-- **Unique Complex Eigenfield Factorization**: every ring homomorphism
`φ : adjoinedOrder π₀ S →+* ℂ` factors through a unique eigenfield index `j : Fin s` and a unique
embedding `σ : K_f j →+* ℂ`. -/
theorem adjoinedOrder_complexHom_unique_factorization
    {𝕋₀ : Type*} [CommRing 𝕋₀] [IsReduced 𝕋₀] [Module.Finite ℤ 𝕋₀] [Module.Free ℤ 𝕋₀]
    {s : ℕ} (K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ))
    (hKf : ∀ j : Fin s, FiniteDimensional ℚ (K_f j))
    (π₀ : ∀ j : Fin s, 𝕋₀ →+* 𝓞 (K_f j))
    (hSum : (∑ j : Fin s, Module.finrank ℚ (K_f j)) ≤ Module.finrank ℤ 𝕋₀)
    (hFact : ∀ φ : 𝕋₀ →+* ℂ, ∃ (j : Fin s) (σ : K_f j →+* ℂ),
      ∀ t : 𝕋₀, φ t = σ (algebraMap (𝓞 (K_f j)) (K_f j) (π₀ j t)))
    (S : Set (∀ j : Fin s, 𝓞 (K_f j)))
    (φ : adjoinedOrder π₀ S →+* ℂ) :
    (∃! j : Fin s, ∃ σ : K_f j →+* ℂ,
      ∀ u : adjoinedOrder π₀ S, φ u = σ (algebraMap (𝓞 (K_f j)) (K_f j) (u.1 j))) ∧
    ∀ (j : Fin s) (σ σ' : K_f j →+* ℂ),
      (∀ u : adjoinedOrder π₀ S, φ u = σ (algebraMap (𝓞 (K_f j)) (K_f j) (u.1 j))) →
      (∀ u : adjoinedOrder π₀ S, φ u = σ' (algebraMap (𝓞 (K_f j)) (K_f j) (u.1 j))) →
      σ' = σ := by
  let 𝕋 := adjoinedOrder π₀ S
  obtain ⟨eQ, heQ⟩ := adjoinedOrder_ratTensor_equiv K_f hKf π₀ hSum hFact S
  let φAlg : 𝕋 →ₐ[ℤ] ℂ := { toRingHom := φ, commutes' := fun n ↦ by simp }
  let φQ : (ℚ ⊗[ℤ] 𝕋) →ₐ[ℚ] ℂ :=
    Algebra.TensorProduct.lift (Algebra.ofId ℚ ℂ) φAlg (fun _ _ ↦ mul_comm _ _)
  let φPi : (∀ j : Fin s, K_f j) →+* ℂ := φQ.toRingHom.comp eQ.symm.toRingHom
  obtain ⟨j₀, ⟨σ₀, hσ₀⟩, hj₀Uniq⟩ :=
    ringHom_pi_factors_through_unique_coord (fun j : Fin s ↦ K_f j) φPi
  have hφ_eq_φPi : ∀ u : 𝕋, φ u = φPi (eQ ((1 : ℚ) ⊗ₜ[ℤ] u)) := fun u ↦ by
    change φ u = φQ (eQ.symm (eQ ((1 : ℚ) ⊗ₜ[ℤ] u)))
    rw [AlgEquiv.symm_apply_apply]
    change φ u = (Algebra.ofId ℚ ℂ) 1 * φ u
    simp
  have hσ_eq_φPi : ∀ {j : Fin s} (σ : K_f j →+* ℂ),
      (∀ u : 𝕋, φ u = σ (algebraMap (𝓞 (K_f j)) (K_f j) (u.1 j))) →
      ∀ y : ∀ k : Fin s, K_f k, φPi y = σ (y j) := by
    intro j σ hσ y
    let σQ : (∀ k : Fin s, K_f k) →ₐ[ℚ] ℂ :=
      { toRingHom := σ.comp (Pi.evalRingHom (fun k : Fin s ↦ K_f k) j)
        commutes' := fun q ↦ by
          change (σ.comp (algebraMap ℚ (K_f j))) q = algebraMap ℚ ℂ q
          exact congrArg (fun f : ℚ →+* ℂ ↦ f q) (Subsingleton.elim _ _) }
    have hcomp : φQ = σQ.comp eQ.toAlgHom := by
      apply Algebra.TensorProduct.ext'
      intro q u
      have h1 : φQ (q ⊗ₜ[ℤ] u) = (algebraMap ℚ ℂ q) * φ u := rfl
      have h2 : (σQ.comp eQ.toAlgHom) (q ⊗ₜ[ℤ] u) = (algebraMap ℚ ℂ q) * φ u := by
        have hsmul : q ⊗ₜ[ℤ] u = q • ((1 : ℚ) ⊗ₜ[ℤ] u) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hsmul, map_smul, AlgHom.comp_apply, Algebra.smul_def]
        change (algebraMap ℚ ℂ q) * σ (eQ ((1 : ℚ) ⊗ₜ[ℤ] u) j) = (algebraMap ℚ ℂ q) * φ u
        rw [heQ u j, ← hσ u]
      exact h1.trans h2.symm
    have hval := AlgHom.congr_fun hcomp (eQ.symm y)
    simpa [φPi, σQ] using hval
  refine ⟨⟨j₀, ⟨σ₀, fun u ↦ by rw [hφ_eq_φPi u, hσ₀, heQ u j₀]⟩,
      fun j ⟨σ, hσ⟩ ↦ hj₀Uniq j ⟨σ, hσ_eq_φPi σ hσ⟩⟩,
    fun j σ σ' hσ hσ' ↦ RingHom.ext fun z ↦ by
      have h1 := hσ_eq_φPi σ' hσ' (Pi.single j z)
      have h2 := hσ_eq_φPi σ hσ (Pi.single j z)
      simpa using h1.symm.trans h2⟩

/-- Evaluation of an adjoined operator `adjoinedOrderOp` under a complex homomorphism factoring
through `(j, σ)`. -/
theorem adjoinedOrderOp_map_eq
    {𝕋₀ ι : Type*} [CommRing 𝕋₀] {s : ℕ}
    {K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ)}
    (π₀ : ∀ j : Fin s, 𝕋₀ →+* 𝓞 (K_f j))
    (t : ι → ∀ j : Fin s, K_f j)
    (ht : ∀ (i : ι) (j : Fin s), t i j ∈ Set.range (algebraMap (𝓞 (K_f j)) (K_f j)))
    {φ : adjoinedOrder π₀ (Set.range (integralLiftOfRangeFamily t ht)) →+* ℂ}
    {j : Fin s} {σ : K_f j →+* ℂ}
    (hσ : ∀ u : adjoinedOrder π₀ (Set.range (integralLiftOfRangeFamily t ht)),
      φ u = σ (algebraMap (𝓞 (K_f j)) (K_f j) (u.1 j)))
    (i : ι) :
    φ (adjoinedOrderOp π₀ (integralLiftOfRangeFamily t ht) i) = σ (t i j) := by
  rw [hσ (adjoinedOrderOp π₀ (integralLiftOfRangeFamily t ht) i)]
  exact congrArg σ (algebraMap_integralLiftOfRangeFamily t ht i j)

/-- **Zero-Rank-Blowup Integral Order Adjoining and Unique Eigenfield Factorization**:
for any reduced finite-free commutative $\mathbb{Z}$-algebra $\mathbb{T}_0$
($\mathrm{rank}_{\mathbb{Z}}\mathbb{T}_0 \le R$) with number-field decomposition $(s, K_f, \pi_0)$
and any family $t : \mathbb{N} \to \prod_{j : \mathrm{Fin}\,s} K_f(j)$ with $\mathbb{Z}$-integral
coordinates, the adjoined order $\mathbb{T} = \mathrm{adjoinedHeckeOrder}\ \pi_0\ t_{\mathrm{int}}$
is reduced, finite, and free over $\mathbb{Z}$ with exact rank
$\mathrm{rank}_{\mathbb{Z}}\mathbb{T} = \mathrm{rank}_{\mathbb{Z}}\mathbb{T}_0 \le R$, injective
inclusion $\iota : \mathbb{T}_0 \hookrightarrow \mathbb{T}$, unscaled operators $T_{\mathrm{op}}$,
and unique complex eigenfield factorization $\varphi(T_{\mathrm{op}}(q)) = \sigma(t_q(j))$ for
every $\varphi : \mathbb{T} \to+* \mathbb{C}$. -/
theorem adjoinedHeckeOrder_reduced_finite_free_finrank_and_factorization
    {𝕋₀ : Type*} [CommRing 𝕋₀] [IsReduced 𝕋₀] [Module.Finite ℤ 𝕋₀] [Module.Free ℤ 𝕋₀]
    {R s : ℕ} (hR : Module.finrank ℤ 𝕋₀ ≤ R)
    (K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ))
    (hKf : ∀ j : Fin s, FiniteDimensional ℚ (K_f j))
    (π₀ : ∀ j : Fin s, 𝕋₀ →+* 𝓞 (K_f j))
    (hSum : (∑ j : Fin s, Module.finrank ℚ (K_f j)) ≤ Module.finrank ℤ 𝕋₀)
    (hFact : ∀ φ : 𝕋₀ →+* ℂ, ∃ (j : Fin s) (σ : K_f j →+* ℂ),
      ∀ t : 𝕋₀, φ t = σ (algebraMap (𝓞 (K_f j)) (K_f j) (π₀ j t)))
    (t : ℕ → ∀ j : Fin s, K_f j)
    (ht : ∀ (q : ℕ) (j : Fin s), t q j ∈ Set.range (algebraMap (𝓞 (K_f j)) (K_f j))) :
    let t_int := integralLiftOfRange t ht
    let 𝕋 := adjoinedHeckeOrder π₀ t_int
    let ι := adjoinedHeckeOrderIncl π₀ t_int
    let T_op := adjoinedHeckeOrderOp π₀ t_int
    IsReduced 𝕋 ∧ Module.Finite ℤ 𝕋 ∧ Module.Free ℤ 𝕋 ∧
      Module.finrank ℤ 𝕋 = Module.finrank ℤ 𝕋₀ ∧ Module.finrank ℤ 𝕋 ≤ R ∧
      Function.Injective ι ∧
      ∀ φ : 𝕋 →+* ℂ,
        (∃! j : Fin s, ∃ σ : K_f j →+* ℂ,
          ∀ u : 𝕋, φ u = σ (algebraMap (𝓞 (K_f j)) (K_f j) (u.1 j))) ∧
        (∀ (j : Fin s) (σ : K_f j →+* ℂ),
          (∀ u : 𝕋, φ u = σ (algebraMap (𝓞 (K_f j)) (K_f j) (u.1 j))) →
          (∀ x : 𝕋₀, φ (ι x) = σ (algebraMap (𝓞 (K_f j)) (K_f j) (π₀ j x))) ∧
          (∀ q : ℕ, φ (T_op q) = σ (t q j)) ∧
          ∀ σ' : K_f j →+* ℂ,
            (∀ u : 𝕋, φ u = σ' (algebraMap (𝓞 (K_f j)) (K_f j) (u.1 j))) → σ' = σ) := by
  intro t_int 𝕋 ι T_op
  obtain ⟨hEmbInj, _, _⟩ :=
    decompEmbed_injective_and_sum_finrank_eq K_f hKf π₀ hSum hFact
  have hRed : IsReduced 𝕋 := adjoinedOrder_isReduced π₀ (Set.range t_int)
  have hFin : Module.Finite ℤ 𝕋 := adjoinedOrder_finite K_f hKf π₀ (Set.range t_int)
  have hFree : Module.Free ℤ 𝕋 := adjoinedOrder_free K_f hKf π₀ (Set.range t_int)
  have hRankEq : Module.finrank ℤ 𝕋 = Module.finrank ℤ 𝕋₀ :=
    adjoinedOrder_finrank_eq K_f hKf π₀ hSum hFact (Set.range t_int)
  have hιInj : Function.Injective ι := adjoinedOrderIncl_injective π₀ (Set.range t_int) hEmbInj
  refine ⟨hRed, hFin, hFree, hRankEq, hRankEq ▸ hR, hιInj, fun φ ↦ ?_⟩
  obtain ⟨hUniqJ, hUniqσ⟩ :=
    adjoinedOrder_complexHom_unique_factorization K_f hKf π₀ hSum hFact (Set.range t_int) φ
  exact ⟨hUniqJ, fun j σ hσ ↦ ⟨fun x ↦ hσ (ι x),
    fun q ↦ by rw [hσ (T_op q)]; exact congrArg σ (algebraMap_integralLiftOfRange t ht q j),
    fun σ' hσ' ↦ hUniqσ j σ σ' hσ hσ'⟩⟩

/-- **Existential Integral Order Adjoining From a Supplied Exact Number-Field Decomposition**:
given a reduced finite-free commutative `ℤ`-algebra `𝕋₀` together with an exact number-field
decomposition `(s, K_f, π₀)` satisfying `hSum` and `hFact`, packages the normalized adjoined
order `𝕋` for any family of `ℤ`-integral coordinates `t` with unique eigenfield and complex
embedding factorization. -/
theorem exists_adjoinedHeckeOrder_of_integral_coords
    {𝕋₀ : Type*} [CommRing 𝕋₀] [IsReduced 𝕋₀] [Module.Finite ℤ 𝕋₀] [Module.Free ℤ 𝕋₀]
    {R : ℕ} (hR : Module.finrank ℤ 𝕋₀ ≤ R)
    (s : ℕ) (K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ))
    (hKf : ∀ j : Fin s, FiniteDimensional ℚ (K_f j))
    (π₀ : ∀ j : Fin s, 𝕋₀ →+* 𝓞 (K_f j))
    (hSum : (∑ j : Fin s, Module.finrank ℚ (K_f j)) ≤ Module.finrank ℤ 𝕋₀)
    (hFact : ∀ φ : 𝕋₀ →+* ℂ, ∃ (j : Fin s) (σ : K_f j →+* ℂ),
      ∀ t : 𝕋₀, φ t = σ (algebraMap (𝓞 (K_f j)) (K_f j) (π₀ j t)))
    (t : ℕ → ∀ j : Fin s, K_f j)
    (ht : ∀ (q : ℕ) (j : Fin s), t q j ∈ Set.range (algebraMap (𝓞 (K_f j)) (K_f j))) :
    ∃ (𝕋 : Type) (_ : CommRing 𝕋) (_ : IsReduced 𝕋) (_ : Module.Finite ℤ 𝕋)
      (_ : Module.Free ℤ 𝕋) (ι : 𝕋₀ →+* 𝕋) (T_op : ℕ → 𝕋)
      (π : ∀ j : Fin s, 𝕋 →+* 𝓞 (K_f j)),
      Module.finrank ℤ 𝕋 = Module.finrank ℤ 𝕋₀ ∧ Module.finrank ℤ 𝕋 ≤ R ∧
      Function.Injective ι ∧
      (∀ j x, π j (ι x) = π₀ j x) ∧
      (∀ j q, algebraMap (𝓞 (K_f j)) (K_f j) (π j (T_op q)) = t q j) ∧
      ∀ φ : 𝕋 →+* ℂ, ∃! j : Fin s, ∃! σ : K_f j →+* ℂ,
        (∀ u : 𝕋, φ u = σ (algebraMap (𝓞 (K_f j)) (K_f j) (π j u))) ∧
        (∀ q : ℕ, φ (T_op q) = σ (t q j)) := by
  let t_int := integralLiftOfRange t ht
  obtain ⟨hRed, hFin, hFree, hRkEq, hRkLe, hιInj, hFac⟩ :=
    adjoinedHeckeOrder_reduced_finite_free_finrank_and_factorization hR K_f hKf π₀ hSum hFact t ht
  refine ⟨↥(adjoinedHeckeOrder π₀ t_int), inferInstance, hRed, hFin, hFree,
    adjoinedHeckeOrderIncl π₀ t_int, adjoinedHeckeOrderOp π₀ t_int,
    adjoinedHeckeOrderProj π₀ t_int, hRkEq, hRkLe, hιInj, fun _ _ ↦ rfl,
    fun j q ↦ algebraMap_integralLiftOfRange t ht q j, fun φ ↦ ?_⟩
  obtain ⟨⟨j, ⟨σ, hσu⟩, hUniq⟩, hProps⟩ := hFac φ
  exact ⟨j, ⟨σ, ⟨hσu, (hProps j σ hσu).2.1⟩, fun σ' ⟨hσ'u, _⟩ ↦ (hProps j σ hσu).2.2 σ' hσ'u⟩,
    fun j' ⟨σ', ⟨hσ'u, _⟩, _⟩ ↦ hUniq j' ⟨σ', hσ'u⟩⟩

end OrderAdjoining

/-! ### Section 3: Scaling Cancellation and Temperedness Transfer -/

section ScalingAndSpecialization

/-- **Positive-Integer Scaling Cancellation**: if an arbitrarily indexed operator family
`S_op : ι → 𝕋₀` satisfies `c i * t i j = π₀ j (S_op i)` in `K_f j` for integral `t i j`, then
`ι (S_op i) = c i * T_op i` holds identically in the adjoined integral order. -/
theorem adjoinedOrder_scaling_cancel
    {𝕋₀ ι : Type*} [CommRing 𝕋₀] {s : ℕ}
    {K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ)}
    (π₀ : ∀ j : Fin s, 𝕋₀ →+* 𝓞 (K_f j))
    (S_op : ι → 𝕋₀) (c : ι → ℕ)
    (t : ι → ∀ j : Fin s, K_f j)
    (ht : ∀ (i : ι) (j : Fin s), t i j ∈ Set.range (algebraMap (𝓞 (K_f j)) (K_f j)))
    (hScale : ∀ (i : ι) (j : Fin s),
      ((c i : ℕ) : K_f j) * t i j = algebraMap (𝓞 (K_f j)) (K_f j) (π₀ j (S_op i)))
    (i : ι) :
    let t_int := integralLiftOfRangeFamily t ht
    adjoinedOrderIncl π₀ (Set.range t_int) (S_op i) =
      (c i : adjoinedOrder π₀ (Set.range t_int)) * adjoinedOrderOp π₀ t_int i := by
  intro t_int
  refine Subtype.ext <| funext fun j ↦ Subtype.ext ?_
  change algebraMap (𝓞 (K_f j)) (K_f j) (π₀ j (S_op i)) =
    algebraMap (𝓞 (K_f j)) (K_f j) (((c i : ℕ) : 𝓞 (K_f j)) * t_int i j)
  dsimp only [t_int]
  rw [map_mul, map_natCast, algebraMap_integralLiftOfRangeFamily, hScale i j]

/-- **Scaling Cancellation and Temperedness Transfer for `S_q = c_q * t_q`**:
if an operator family `S_op : ℕ → 𝕋₀` satisfies `c q * t q j = π₀ j (S_op q)` for positive
scalars `c q ≠ 0` and integral `t q j`, then `ι (S_op q) = (c q : 𝕋) * T_op q` holds identically
in the normalized order `𝕋`, and Ramanujan-tempered rescaled eigenvalues on `𝕋₀` cancel `c q` to
yield unscaled tempered complex eigenvalues on `𝕋` and `IsTemperedU3HeckeEigenvalues N e` on
every eigenfield factor `K_f j`. -/
theorem adjoinedHeckeOrder_scaling_cancel_and_tempered
    {𝕋₀ : Type*} [CommRing 𝕋₀] [IsReduced 𝕋₀] [Module.Finite ℤ 𝕋₀] [Module.Free ℤ 𝕋₀]
    {N e R s : ℕ} (hR : Module.finrank ℤ 𝕋₀ ≤ R)
    (K_f : Fin s → IntermediateField ℚ (AlgebraicClosure ℚ))
    (hKf : ∀ j : Fin s, FiniteDimensional ℚ (K_f j))
    (π₀ : ∀ j : Fin s, 𝕋₀ →+* 𝓞 (K_f j))
    (hSum : (∑ j : Fin s, Module.finrank ℚ (K_f j)) ≤ Module.finrank ℤ 𝕋₀)
    (hFact : ∀ φ : 𝕋₀ →+* ℂ, ∃ (j : Fin s) (σ : K_f j →+* ℂ),
      ∀ t : 𝕋₀, φ t = σ (algebraMap (𝓞 (K_f j)) (K_f j) (π₀ j t)))
    (S_op : ℕ → 𝕋₀) (c : ℕ → ℕ) (hc : ∀ q : ℕ, c q ≠ 0)
    (t : ℕ → ∀ j : Fin s, K_f j)
    (ht : ∀ (q : ℕ) (j : Fin s), t q j ∈ Set.range (algebraMap (𝓞 (K_f j)) (K_f j)))
    (hScale : ∀ (q : ℕ) (j : Fin s),
      ((c q : ℕ) : K_f j) * t q j = algebraMap (𝓞 (K_f j)) (K_f j) (π₀ j (S_op q)))
    (hScaledTemp : ∀ (φ₀ : 𝕋₀ →+* ℂ) {q : ℕ}, q.Prime → ¬ (q ∣ 2 * N) →
      ∃ α : Fin 3 → ℂ, (∏ i : Fin 3, α i = 1) ∧ (∀ i : Fin 3, ‖α i‖ = 1) ∧
        φ₀ (S_op q) = (c q : ℂ) * ((q : ℂ) ^ e * ∑ i : Fin 3, α i)) :
    let t_int := integralLiftOfRange t ht
    let 𝕋 := adjoinedHeckeOrder π₀ t_int
    let ι := adjoinedHeckeOrderIncl π₀ t_int
    let T_op := adjoinedHeckeOrderOp π₀ t_int
    IsReduced 𝕋 ∧ Module.Finite ℤ 𝕋 ∧ Module.Free ℤ 𝕋 ∧
      Module.finrank ℤ 𝕋 = Module.finrank ℤ 𝕋₀ ∧ Module.finrank ℤ 𝕋 ≤ R ∧
      (∀ q : ℕ, ι (S_op q) = (c q : 𝕋) * T_op q) ∧
      (∀ (φ : 𝕋 →+* ℂ) {q : ℕ}, q.Prime → ¬ (q ∣ 2 * N) →
        ∃ α : Fin 3 → ℂ, (∏ i : Fin 3, α i = 1) ∧ (∀ i : Fin 3, ‖α i‖ = 1) ∧
          φ (T_op q) = (q : ℂ) ^ e * ∑ i : Fin 3, α i) ∧
      (∀ j : Fin s, IsTemperedU3HeckeEigenvalues N e (fun q ↦ t_int q j)) := by
  intro t_int 𝕋 ι T_op
  obtain ⟨hRed, hFin, hFree, hRkEq, hRkLe, _, _⟩ :=
    adjoinedHeckeOrder_reduced_finite_free_finrank_and_factorization hR K_f hKf π₀ hSum hFact t ht
  have hOpEq : ∀ q : ℕ, ι (S_op q) = (c q : 𝕋) * T_op q :=
    adjoinedOrder_scaling_cancel π₀ S_op c t ht hScale
  have hTemp𝕋 : ∀ (φ : 𝕋 →+* ℂ) {q : ℕ}, q.Prime → ¬ (q ∣ 2 * N) →
      ∃ α : Fin 3 → ℂ, (∏ i : Fin 3, α i = 1) ∧ (∀ i : Fin 3, ‖α i‖ = 1) ∧
        φ (T_op q) = (q : ℂ) ^ e * ∑ i : Fin 3, α i := fun φ {q} hq hqN ↦ by
    obtain ⟨α, hdet, hnorm, htr⟩ := hScaledTemp (φ.comp ι) hq hqN
    have hcC : (c q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hc q)
    have hmul : (c q : ℂ) * φ (T_op q) = (c q : ℂ) * ((q : ℂ) ^ e * ∑ i : Fin 3, α i) := by
      calc (c q : ℂ) * φ (T_op q) = φ ((c q : 𝕋) * T_op q) := by rw [map_mul, map_natCast]
        _ = φ (ι (S_op q)) := by rw [← hOpEq q]
        _ = (φ.comp ι) (S_op q) := rfl
        _ = (c q : ℂ) * ((q : ℂ) ^ e * ∑ i : Fin 3, α i) := htr
    exact ⟨α, hdet, hnorm, mul_left_cancel₀ hcC hmul⟩
  have hTempK : ∀ j : Fin s, IsTemperedU3HeckeEigenvalues N e (fun q ↦ t_int q j) :=
    fun j σ {q} hq hqN ↦ by
      let φj : 𝕋 →+* ℂ :=
        (σ.comp (algebraMap (𝓞 (K_f j)) (K_f j))).comp (adjoinedHeckeOrderProj π₀ t_int j)
      exact hTemp𝕋 φj hq hqN
  exact ⟨hRed, hFin, hFree, hRkEq, hRkLe, hOpEq, hTemp𝕋, hTempK⟩


end ScalingAndSpecialization

/-! ### Section 4: Concrete Examples and Sharpness of Hypotheses -/

section GroundRealizationsAndSharpness

private lemma adjoin_int_twoZeta4_strict_and_rank :
    have _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
      CyclotomicField.isCyclotomicExtension 4 ℚ
    let K4 : IntermediateField ℚ (AlgebraicClosure ℚ) :=
      (IsAlgClosed.lift (R := ℚ) (S := CyclotomicField 4 ℚ)
        (M := AlgebraicClosure ℚ)).fieldRange
    let e4 : CyclotomicField 4 ℚ ≃ₐ[ℚ] K4 :=
      AlgEquiv.ofInjectiveField (IsAlgClosed.lift (R := ℚ) (S := CyclotomicField 4 ℚ)
        (M := AlgebraicClosure ℚ))
    let ζK : K4 := e4 (IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ))
    have hζ_int : IsIntegral ℤ ζK :=
      (IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)).isIntegral (by norm_num)
        |>.map e4.toAlgHom
    let ζO : 𝓞 K4 := ⟨ζK, hζ_int⟩
    let 𝕋₀ := Algebra.adjoin ℤ ({(2 : 𝓞 K4) * ζO} : Set (𝓞 K4))
    let 𝕋 := Algebra.adjoin ℤ (Set.range (𝕋₀.val.toRingHom) ∪ ({ζO} : Set (𝓞 K4)))
    IsReduced 𝕋₀ ∧ Module.Finite ℤ 𝕋₀ ∧ Module.Free ℤ 𝕋₀ ∧
      Module.finrank ℤ 𝕋₀ = 2 ∧
      IsReduced 𝕋 ∧ Module.Finite ℤ 𝕋 ∧ Module.Free ℤ 𝕋 ∧
      Module.finrank ℤ 𝕋 = 2 ∧
      ζO ∉ 𝕋₀ ∧ ζO ∈ 𝕋 := by
  intro _ K4 e4 ζK hζ_int ζO 𝕋₀ 𝕋
  have _ : FiniteDimensional ℚ K4 := e4.toLinearEquiv.finiteDimensional
  have _ : NumberField K4 := NumberField.of_module_finite ℚ K4
  have hK4_rk : Module.finrank ℚ K4 = 2 := by
    rw [← e4.toLinearEquiv.finrank_eq, IsCyclotomicExtension.Rat.finrank 4 (CyclotomicField 4 ℚ)]
    decide
  have hOK4_rk : Module.finrank ℤ (𝓞 K4) = 2 := (RingOfIntegers.rank K4).trans hK4_rk
  have hζ_sq : ζO ^ 2 = -1 := by
    apply Subtype.ext
    change ζK ^ 2 = -1
    have hprim := IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)
    have hsq : (IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)) ^ 2 = -1 := by
      have h4 : (IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)) ^ 4 = 1 := hprim.pow_eq_one
      have hne : (IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)) ^ 2 ≠ 1 :=
        hprim.pow_ne_one_of_pos_of_lt (by norm_num : (2 : ℕ) ≠ 0) (by norm_num : (2 : ℕ) < 4)
      have hfac : ((IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)) ^ 2 - 1) *
          ((IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)) ^ 2 + 1) = 0 := by
        linear_combination h4
      have hadd := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
      linear_combination hadd
    calc ζK ^ 2 = e4 ((IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)) ^ 2) :=
          (map_pow e4 _ 2).symm
      _ = e4 (-1) := by rw [hsq]
      _ = -1 := by rw [map_neg, map_one]
  have hlin_ind : LinearIndependent ℤ ![((1 : 𝓞 K4)), (2 : 𝓞 K4) * ζO] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zsmul_eq_mul, mul_one] at hc
    have hc1 : c 1 = 0 := by
      by_contra h1
      have hq : ((c 0 : ℤ) : K4) + ((2 * c 1 : ℤ) : K4) * ζK = 0 := by
        have h0 := congrArg (algebraMap (𝓞 K4) K4) hc
        simp only [map_add, map_mul, map_intCast, map_ofNat, map_zero] at h0
        push_cast
        change ((c 0 : ℤ) : K4) + ((2 : ℤ) : K4) * ((c 1 : ℤ) : K4) * ζK = 0
        have h0' : ((c 0 : ℤ) : K4) + ((c 1 : ℤ) : K4) * (2 * ζK) = 0 := h0
        linear_combination h0'
      have h2c1 : ((2 * c 1 : ℤ) : K4) ≠ 0 := by
        exact_mod_cast mul_ne_zero (by norm_num : (2 : ℤ) ≠ 0) h1
      have hζ_rat : ζK = -((c 0 : ℤ) : K4) / ((2 * c 1 : ℤ) : K4) := by
        rw [eq_div_iff h2c1]; linear_combination hq
      have hsq_eq : (-((c 0 : ℤ) : K4) / ((2 * c 1 : ℤ) : K4)) ^ 2 = -1 := by
        rw [← hζ_rat]
        exact congrArg (algebraMap (𝓞 K4) K4) hζ_sq |>.trans (by simp)
      have hZ : ((c 0 : ℤ) ^ 2 + (2 * c 1) ^ 2 : ℤ) = 0 := by
        have hK : (((c 0 : ℤ) ^ 2 + (2 * c 1) ^ 2 : ℤ) : K4) = ((0 : ℤ) : K4) := by
          field_simp [h2c1] at hsq_eq
          push_cast at hsq_eq ⊢
          linear_combination hsq_eq
        exact Int.cast_injective hK
      have hpos : (0 : ℤ) < (2 * c 1) ^ 2 := sq_pos_of_ne_zero (by omega)
      nlinarith [sq_nonneg (c 0)]
    have hc0 : c 0 = 0 := by
      rw [hc1, Int.cast_zero, zero_mul, add_zero] at hc
      exact Int.cast_injective (by simpa using hc : ((c 0 : ℤ) : 𝓞 K4) = ((0 : ℤ) : 𝓞 K4))
    intro i; fin_cases i <;> assumption
  have hFin0 : Module.Finite ℤ 𝕋₀ :=
    Module.Finite.of_injective 𝕋₀.toSubmodule.subtype Subtype.val_injective
  have hFree0 : Module.Free ℤ 𝕋₀ :=
    Module.Free.of_basis (Submodule.basisOfPid (Module.Free.chooseBasis ℤ (𝓞 K4)) 𝕋₀.toSubmodule).2
  have hFin : Module.Finite ℤ 𝕋 :=
    Module.Finite.of_injective 𝕋.toSubmodule.subtype Subtype.val_injective
  have hFree : Module.Free ℤ 𝕋 :=
    Module.Free.of_basis (Submodule.basisOfPid (Module.Free.chooseBasis ℤ (𝓞 K4)) 𝕋.toSubmodule).2
  have hRed0 : IsReduced 𝕋₀ := ⟨fun u ⟨n, hn⟩ ↦
    Subtype.ext (IsReduced.eq_zero u.1 ⟨n, congrArg Subtype.val hn⟩)⟩
  have hRed : IsReduced 𝕋 := ⟨fun u ⟨n, hn⟩ ↦
    Subtype.ext (IsReduced.eq_zero u.1 ⟨n, congrArg Subtype.val hn⟩)⟩
  have hRk0_ge : 2 ≤ Module.finrank ℤ 𝕋₀ := by
    let v : Fin 2 → 𝕋₀ :=
      ![⟨1, 𝕋₀.one_mem⟩, ⟨2 * ζO, Algebra.subset_adjoin (Set.mem_singleton _)⟩]
    have hv : LinearIndependent ℤ v := LinearIndependent.of_comp 𝕋₀.toSubmodule.subtype <| by
      convert hlin_ind using 1; ext i; fin_cases i <;> rfl
    have hcard := hv.fintype_card_le_finrank
    simpa using hcard
  have hRk0_le : Module.finrank ℤ 𝕋₀ ≤ 2 :=
    (linearMap_finrank_le_of_injective_int 𝕋₀.toSubmodule.subtype Subtype.val_injective).trans_eq
      hOK4_rk
  have hRk0 : Module.finrank ℤ 𝕋₀ = 2 := le_antisymm hRk0_le hRk0_ge
  have h𝕋0_le_𝕋 : 𝕋₀ ≤ 𝕋 := fun x hx ↦ Algebra.subset_adjoin (Or.inl ⟨⟨x, hx⟩, rfl⟩)
  have h𝕋0_le_𝕋_sub : 𝕋₀.toSubmodule ≤ 𝕋.toSubmodule := h𝕋0_le_𝕋
  have hRk_ge : 2 ≤ Module.finrank ℤ 𝕋 :=
    hRk0 ▸ linearMap_finrank_le_of_injective_int (Submodule.inclusion h𝕋0_le_𝕋_sub)
      (Submodule.inclusion_injective h𝕋0_le_𝕋_sub)
  have hRk_le : Module.finrank ℤ 𝕋 ≤ 2 :=
    (linearMap_finrank_le_of_injective_int 𝕋.toSubmodule.subtype Subtype.val_injective).trans_eq
      hOK4_rk
  have hRk : Module.finrank ℤ 𝕋 = 2 := le_antisymm hRk_le hRk_ge
  have hnotmem : ζO ∉ 𝕋₀ := by
    let S : Subalgebra ℤ (𝓞 K4) :=
      { carrier := {x : 𝓞 K4 | ∃ a b : ℤ, x = (a : 𝓞 K4) + (2 * b : 𝓞 K4) * ζO}
        mul_mem' := fun ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩ ↦
          ⟨a₁ * a₂ - 4 * b₁ * b₂, a₁ * b₂ + b₁ * a₂, by
            rw [h₁, h₂]
            have hsq : ζO * ζO = -1 := by rw [← sq, hζ_sq]
            push_cast
            linear_combination (4 * (b₁ : 𝓞 K4) * (b₂ : 𝓞 K4)) * hsq⟩
        one_mem' := ⟨1, 0, by simp⟩
        add_mem' := fun ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩ ↦
          ⟨a₁ + a₂, b₁ + b₂, by rw [h₁, h₂]; push_cast; ring⟩
        zero_mem' := ⟨0, 0, by simp⟩
        algebraMap_mem' := fun z ↦ ⟨z, 0, by simp⟩ }
    have hleS : 𝕋₀ ≤ S := Algebra.adjoin_le fun x hx ↦ by
      rw [Set.mem_singleton_iff] at hx; subst hx
      exact ⟨0, 1, by simp⟩
    intro hmem
    obtain ⟨a, b, hab⟩ := hleS hmem
    have hlin0 : (a : 𝓞 K4) * 1 + (2 * b - 1 : ℤ) • ζO = 0 := by
      have hsub : (a : 𝓞 K4) + (2 : 𝓞 K4) * (b : 𝓞 K4) * ζO - ζO = 0 := by
        rw [← hab, sub_self]
      rw [zsmul_eq_mul]; push_cast; linear_combination hsub
    have h2b1 : (2 * b - 1 : ℤ) ≠ 0 := by omega
    have hq : ((a : ℤ) : K4) + ((2 * b - 1 : ℤ) : K4) * ζK = 0 := by
      have h0 := congrArg (algebraMap (𝓞 K4) K4) hlin0
      simp only [map_add, map_intCast, map_zsmul, map_zero, mul_one] at h0
      rw [zsmul_eq_mul] at h0
      exact h0
    have hne : ((2 * b - 1 : ℤ) : K4) ≠ 0 := by exact_mod_cast h2b1
    have hζ_rat : ζK = -((a : ℤ) : K4) / ((2 * b - 1 : ℤ) : K4) := by
      rw [eq_div_iff hne]; linear_combination hq
    have hsq_eq : (-((a : ℤ) : K4) / ((2 * b - 1 : ℤ) : K4)) ^ 2 = -1 := by
      rw [← hζ_rat]
      exact congrArg (algebraMap (𝓞 K4) K4) hζ_sq |>.trans (by simp)
    have hZ : (a ^ 2 + (2 * b - 1) ^ 2 : ℤ) = 0 := by
      have hK : ((a ^ 2 + (2 * b - 1) ^ 2 : ℤ) : K4) = ((0 : ℤ) : K4) := by
        field_simp [hne] at hsq_eq
        push_cast at hsq_eq ⊢
        linear_combination hsq_eq
      exact Int.cast_injective hK
    have hpos : (0 : ℤ) < (2 * b - 1) ^ 2 := sq_pos_of_ne_zero h2b1
    nlinarith [sq_nonneg a]
  exact ⟨hRed0, hFin0, hFree0, hRk0, hRed, hFin, hFree, hRk, hnotmem,
    Algebra.subset_adjoin (Or.inr (Set.mem_singleton _))⟩

/-- **Concrete Strict Enlargements (`ℤ[2i] ⊊ ℤ[i]` and `ℤ × ℤ` Rescaled by `2 * 5^3`)**:
1. Adjoining $\zeta_4$ to the index-$2$ suborder
   $\mathbb{Z}[2\zeta_4] \subset \mathcal{O}_{\mathbb{Q}(\zeta_4)}$
   strictly enlarges the ring while preserving reducedness, finiteness, freeness, and exact
   $\mathbb{Z}$-rank $2$.
2. For the index-$12500$ suborder
   $\mathbb{T}_0 = \mathbb{Z}[(2 \cdot 5^3 \cdot 75, 2 \cdot 5^3 \cdot 25)]
   \subset \mathbb{Z} \times \mathbb{Z}$ (weight $e = 2$, $q = 5$, scale $c = 2 \cdot 5^3 = 250$),
   adjoining the unscaled Ramanujan-tempered trace $t_5 = (75, 25)$ strictly enlarges $\mathbb{T}_0$
   with exact $\mathbb{Z}$-rank $2$, cancels $2 \cdot 5^3 = 250$, and verifies unit-circle
   determinant-$1$ triples $(1, 1, 1)$ and $(1, i, -i)$ on both factors. -/
theorem heckeIntegralOrder_ground_gaussian_and_rescaled_product :
    (∃ (K4 : IntermediateField ℚ (AlgebraicClosure ℚ))
      (_ : FiniteDimensional ℚ K4) (𝕋₀ 𝕋 : Subalgebra ℤ (𝓞 K4)) (ζO : 𝓞 K4),
      Nonempty (CyclotomicField 4 ℚ ≃ₐ[ℚ] K4) ∧
      ζO ^ 2 = -1 ∧
      𝕋₀ = Algebra.adjoin ℤ ({(2 : 𝓞 K4) * ζO} : Set (𝓞 K4)) ∧
      𝕋 = Algebra.adjoin ℤ (Set.range (𝕋₀.val.toRingHom) ∪ ({ζO} : Set (𝓞 K4))) ∧
      IsReduced 𝕋₀ ∧ Module.Finite ℤ 𝕋₀ ∧ Module.Free ℤ 𝕋₀ ∧ Module.finrank ℤ 𝕋₀ = 2 ∧
      IsReduced 𝕋 ∧ Module.Finite ℤ 𝕋 ∧ Module.Free ℤ 𝕋 ∧ Module.finrank ℤ 𝕋 = 2 ∧
      𝕋₀ ≤ 𝕋 ∧ ζO ∉ 𝕋₀ ∧ ζO ∈ 𝕋) ∧
    (let S₅ : ℤ × ℤ := (2 * 5 ^ 3 * 75, 2 * 5 ^ 3 * 25)
     let t₅ : ℤ × ℤ := (75, 25)
     let 𝕋₀ : Subalgebra ℤ (ℤ × ℤ) := Algebra.adjoin ℤ ({S₅} : Set (ℤ × ℤ))
     let 𝕋 : Subalgebra ℤ (ℤ × ℤ) := Algebra.adjoin ℤ (Set.range 𝕋₀.val.toRingHom ∪ {t₅})
     IsReduced 𝕋₀ ∧ Module.Finite ℤ 𝕋₀ ∧ Module.Free ℤ 𝕋₀ ∧ Module.finrank ℤ 𝕋₀ = 2 ∧
       IsReduced 𝕋 ∧ Module.Finite ℤ 𝕋 ∧ Module.Free ℤ 𝕋 ∧ Module.finrank ℤ 𝕋 = 2 ∧
       t₅ ∉ 𝕋₀ ∧ t₅ ∈ 𝕋 ∧ S₅ = ((2 * 5 ^ 3 : ℕ) : ℤ × ℤ) * t₅ ∧
       (∃ α₁ : Fin 3 → ℂ, (∏ i, α₁ i = 1) ∧ (∀ i, ‖α₁ i‖ = 1) ∧
         (t₅.1 : ℂ) = (5 : ℂ) ^ 2 * ∑ i, α₁ i) ∧
       (∃ α₂ : Fin 3 → ℂ, (∏ i, α₂ i = 1) ∧ (∀ i, ‖α₂ i‖ = 1) ∧
         (t₅.2 : ℂ) = (5 : ℂ) ^ 2 * ∑ i, α₂ i)) := by
  refine ⟨?_, ?_⟩
  · have _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
      CyclotomicField.isCyclotomicExtension 4 ℚ
    let K4 : IntermediateField ℚ (AlgebraicClosure ℚ) :=
      (IsAlgClosed.lift (R := ℚ) (S := CyclotomicField 4 ℚ)
        (M := AlgebraicClosure ℚ)).fieldRange
    let e4 : CyclotomicField 4 ℚ ≃ₐ[ℚ] K4 :=
      AlgEquiv.ofInjectiveField (IsAlgClosed.lift (R := ℚ) (S := CyclotomicField 4 ℚ)
        (M := AlgebraicClosure ℚ))
    have hfd : FiniteDimensional ℚ K4 := e4.toLinearEquiv.finiteDimensional
    let ζK : K4 := e4 (IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ))
    have hζ_prim : IsPrimitiveRoot ζK 4 :=
      (IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)).map_of_injective e4.injective
    have hζ_int : IsIntegral ℤ ζK := hζ_prim.isIntegral (by norm_num)
    let ζO : 𝓞 K4 := ⟨ζK, hζ_int⟩
    have hζO_sq : ζO ^ 2 = -1 := by
      apply Subtype.ext
      change ζK ^ 2 = -1
      have h4 : ζK ^ 4 = 1 := hζ_prim.pow_eq_one
      have hne1 : ζK ^ 2 ≠ 1 := fun h ↦ by
        have := hζ_prim.dvd_of_pow_eq_one 2 h; omega
      have hfac : (ζK ^ 2 - 1) * (ζK ^ 2 + 1) = 0 := by linear_combination h4
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1))
    let 𝕋₀ := Algebra.adjoin ℤ ({(2 : 𝓞 K4) * ζO} : Set (𝓞 K4))
    let 𝕋 := Algebra.adjoin ℤ (Set.range (𝕋₀.val.toRingHom) ∪ ({ζO} : Set (𝓞 K4)))
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := adjoin_int_twoZeta4_strict_and_rank
    exact ⟨K4, hfd, 𝕋₀, 𝕋, ζO, ⟨e4⟩, hζO_sq, rfl, rfl, h1, h2, h3, h4, h5, h6, h7, h8,
      fun x hx ↦ Algebra.subset_adjoin (Or.inl ⟨⟨x, hx⟩, rfl⟩), h9, h10⟩
  · intro S₅ t₅ 𝕋₀ 𝕋
    have hPiRk : Module.finrank ℤ (ℤ × ℤ) = 2 := by simp
    have hFin0 : Module.Finite ℤ 𝕋₀ :=
      Module.Finite.of_injective 𝕋₀.toSubmodule.subtype Subtype.val_injective
    have hFree0 : Module.Free ℤ 𝕋₀ :=
      Module.Free.of_basis
        (Submodule.basisOfPid (Module.Free.chooseBasis ℤ (ℤ × ℤ)) 𝕋₀.toSubmodule).2
    have hFin : Module.Finite ℤ 𝕋 :=
      Module.Finite.of_injective 𝕋.toSubmodule.subtype Subtype.val_injective
    have hFree : Module.Free ℤ 𝕋 :=
      Module.Free.of_basis
        (Submodule.basisOfPid (Module.Free.chooseBasis ℤ (ℤ × ℤ)) 𝕋.toSubmodule).2
    have hRedPi : IsReduced (ℤ × ℤ) := ⟨fun x ⟨n, hn⟩ ↦
      Prod.ext (IsReduced.eq_zero x.1 ⟨n, congrArg Prod.fst hn⟩)
        (IsReduced.eq_zero x.2 ⟨n, congrArg Prod.snd hn⟩)⟩
    have hRed0 : IsReduced 𝕋₀ := ⟨fun u ⟨n, hn⟩ ↦
      Subtype.ext (hRedPi.eq_zero u.1 ⟨n, congrArg Subtype.val hn⟩)⟩
    have hRed : IsReduced 𝕋 := ⟨fun u ⟨n, hn⟩ ↦
      Subtype.ext (hRedPi.eq_zero u.1 ⟨n, congrArg Subtype.val hn⟩)⟩
    have hlin : LinearIndependent ℤ ![((1 : ℤ × ℤ)), S₅] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_two] at hc
      have h1 := congrArg Prod.fst hc
      have h2 := congrArg Prod.snd hc
      change c 0 * 1 + c 1 * (2 * 5 ^ 3 * 75) = 0 at h1
      change c 0 * 1 + c 1 * (2 * 5 ^ 3 * 25) = 0 at h2
      have hc1 : c 1 = 0 := by omega
      have hc0 : c 0 = 0 := by omega
      intro i; fin_cases i <;> assumption
    have hRk0_ge : 2 ≤ Module.finrank ℤ 𝕋₀ := by
      let v : Fin 2 → 𝕋₀ := ![⟨1, 𝕋₀.one_mem⟩, ⟨S₅, Algebra.subset_adjoin (Set.mem_singleton _)⟩]
      have hv : LinearIndependent ℤ v := LinearIndependent.of_comp 𝕋₀.toSubmodule.subtype <| by
        convert hlin using 1; ext i <;> fin_cases i <;> rfl
      simpa using hv.fintype_card_le_finrank
    have hRk0_le : Module.finrank ℤ 𝕋₀ ≤ 2 :=
      (linearMap_finrank_le_of_injective_int 𝕋₀.toSubmodule.subtype Subtype.val_injective).trans_eq
        hPiRk
    have hRk0 : Module.finrank ℤ 𝕋₀ = 2 := le_antisymm hRk0_le hRk0_ge
    have hle : 𝕋₀ ≤ 𝕋 := fun x hx ↦ Algebra.subset_adjoin (Or.inl ⟨⟨x, hx⟩, rfl⟩)
    have hleSub : 𝕋₀.toSubmodule ≤ 𝕋.toSubmodule := hle
    have hRk : Module.finrank ℤ 𝕋 = 2 := le_antisymm
      ((linearMap_finrank_le_of_injective_int 𝕋.toSubmodule.subtype Subtype.val_injective).trans_eq
        hPiRk)
      (hRk0 ▸ linearMap_finrank_le_of_injective_int (Submodule.inclusion hleSub)
        (Submodule.inclusion_injective hleSub))
    have hnotmem : t₅ ∉ 𝕋₀ := by
      let Scong : Subalgebra ℤ (ℤ × ℤ) :=
        { carrier := {x : ℤ × ℤ | (12500 : ℤ) ∣ (x.1 - x.2)}
          mul_mem' := fun {a b} ha hb ↦ by
            obtain ⟨k₁, hk₁⟩ := ha; obtain ⟨k₂, hk₂⟩ := hb
            refine ⟨k₁ * b.1 + a.2 * k₂, ?_⟩
            change a.1 * b.1 - a.2 * b.2 = 12500 * (k₁ * b.1 + a.2 * k₂)
            linear_combination b.1 * hk₁ + a.2 * hk₂
          one_mem' := ⟨0, by norm_num⟩
          add_mem' := fun {a b} ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ ⟨k₁ + k₂, by
            change (a.1 + b.1) - (a.2 + b.2) = 12500 * (k₁ + k₂); linear_combination hk₁ + hk₂⟩
          zero_mem' := ⟨0, by norm_num⟩
          algebraMap_mem' := fun z ↦ ⟨0, by simp⟩ }
      have hleS : 𝕋₀ ≤ Scong := Algebra.adjoin_le fun x hx ↦ by
        rw [Set.mem_singleton_iff] at hx; subst hx
        exact ⟨1, by norm_num [S₅]⟩
      intro hm
      obtain ⟨k, hk⟩ := hleS hm
      change (75 : ℤ) - 25 = 12500 * k at hk
      omega
    have hScaleEq : S₅ = ((2 * 5 ^ 3 : ℕ) : ℤ × ℤ) * t₅ := by
      ext <;> norm_num [S₅, t₅]
    have hα1 : ∃ α₁ : Fin 3 → ℂ, (∏ i, α₁ i = 1) ∧ (∀ i, ‖α₁ i‖ = 1) ∧
        (t₅.1 : ℂ) = (5 : ℂ) ^ 2 * ∑ i, α₁ i := by
      refine ⟨![1, 1, 1], by simp [Fin.prod_univ_three], fun i ↦ by fin_cases i <;> simp, ?_⟩
      simp [Fin.sum_univ_three, t₅]; norm_num
    have hα2 : ∃ α₂ : Fin 3 → ℂ, (∏ i, α₂ i = 1) ∧ (∀ i, ‖α₂ i‖ = 1) ∧
        (t₅.2 : ℂ) = (5 : ℂ) ^ 2 * ∑ i, α₂ i := by
      refine ⟨![1, Complex.I, -Complex.I], ?_, fun i ↦ ?_, ?_⟩
      · simp [Fin.prod_univ_three, Complex.I_mul_I]
      · fin_cases i <;> simp
      · simp [Fin.sum_univ_three, t₅]; norm_num
    exact ⟨hRed0, hFin0, hFree0, hRk0, hRed, hFin, hFree, hRk, hnotmem,
      Algebra.subset_adjoin (Or.inr (Set.mem_singleton _)), hScaleEq, hα1, hα2⟩

/-- **Drop-One Sharpness Counterexamples**:
1. Dropping $\mathbb{Z}$-integrality (`1 / 2 : ℚ`): adjoining `1 / 2` to `ℤ` inside `ℚ` destroys
   `Module.Finite ℤ`.
2. Dropping reducedness (`DualNumber ℤ`): `DualNumber ℤ` is finite and free over `ℤ` of rank `2`,
   yet is not reduced, admits no injective ring homomorphism into any reduced ring `R`, and every
   complex specialization `φ : DualNumber ℤ →+* ℂ` kills the nilpotent generator `ε` and factors
   through `ℚ` (`Module.finrank ℚ ℚ = 1 < 2`). -/
theorem heckeIntegralOrder_sharpness.{u} :
    ¬ Module.Finite ℤ (Algebra.adjoin ℤ ({(1 / 2 : ℚ)} : Set ℚ)) ∧
    (Module.Finite ℤ (DualNumber ℤ) ∧ Module.Free ℤ (DualNumber ℤ) ∧
      Module.finrank ℤ (DualNumber ℤ) = 2 ∧ ¬ IsReduced (DualNumber ℤ) ∧
      (∀ (R : Type u) [CommRing R] [IsReduced R] (f : DualNumber ℤ →+* R),
        ¬ Function.Injective f) ∧
      (∀ φ : DualNumber ℤ →+* ℂ, φ (DualNumber.eps (R := ℤ)) = 0 ∧
        ∀ x : DualNumber ℤ, φ x = (algebraMap ℚ ℂ) (x.fst : ℚ))) := by
  refine ⟨?_, ?_⟩
  · intro hFin
    let A := Algebra.adjoin ℤ ({(1 / 2 : ℚ)} : Set ℚ)
    obtain ⟨S, hS⟩ := hFin.fg_top
    let D : ℕ := ∏ x ∈ S, (x.1 : ℚ).den
    have hD_pos : 0 < D := Finset.prod_pos fun x _ ↦ (x.1 : ℚ).pos
    have hclear : ∀ y : A, ∃ m : ℤ, (D : ℚ) * y.1 = (m : ℚ) := fun y ↦ by
      have hy : y ∈ Submodule.span ℤ (S : Set A) := hS ▸ Submodule.mem_top
      obtain ⟨c, _, hcy⟩ := Submodule.mem_span_finset.mp hy
      have hterm : ∀ x ∈ S, ∃ m : ℤ, (D : ℚ) * x.1 = (m : ℚ) := fun x hx ↦ by
        obtain ⟨k, hk⟩ : x.1.den ∣ D := Finset.dvd_prod_of_mem _ hx
        refine ⟨x.1.num * (k : ℤ), ?_⟩
        calc (D : ℚ) * x.1 = (k : ℚ) * (x.1 * (x.1.den : ℚ)) := by rw [hk, Nat.cast_mul]; ring
          _ = (k : ℚ) * (x.1.num : ℚ) := by rw [x.1.mul_den_eq_num]
          _ = ((x.1.num * (k : ℤ) : ℤ) : ℚ) := by push_cast; ring
      have hsum_val : y.1 = ∑ x ∈ S, (c x : ℚ) * x.1 := by
        have hval := congrArg Subtype.val hcy.symm
        simpa [zsmul_eq_mul] using hval
      choose coeff hcoeff using fun x : S ↦ hterm x.1 x.2
      refine ⟨∑ x : S, c x.1 * coeff x, ?_⟩
      rw [hsum_val, Finset.mul_sum, ← Finset.sum_attach S]
      push_cast
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [mul_left_comm, hcoeff x]
    have hpow_mem : ∀ n : ℕ, ((1 / 2 : ℚ) ^ n) ∈ A := fun n ↦
      pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) n
    obtain ⟨m, hm⟩ := hclear ⟨(1 / 2 : ℚ) ^ (D + 1), hpow_mem (D + 1)⟩
    have hm' : (D : ℚ) = (m : ℚ) * (2 : ℚ) ^ (D + 1) := by
      have h2 : (2 : ℚ) ^ (D + 1) ≠ 0 := by positivity
      have hm2 : (D : ℚ) / (2 : ℚ) ^ (D + 1) = (m : ℚ) := by
        simpa [one_div, inv_pow, div_eq_mul_inv] using hm
      exact (div_eq_iff h2).mp hm2
    have hZ : (D : ℤ) = m * (2 : ℤ) ^ (D + 1) := by exact_mod_cast hm'
    have hm_pos : 1 ≤ m := by
      have h2p : (0 : ℤ) < (2 : ℤ) ^ (D + 1) := by positivity
      nlinarith
    have hlt : (D : ℤ) < (2 : ℤ) ^ (D + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := D)).trans
        (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self D))
    nlinarith
  · have eDual : DualNumber ℤ ≃ₗ[ℤ] ℤ × ℤ :=
      { toFun := fun x ↦ (x.fst, x.snd)
        invFun := fun p ↦ ⟨p.1, p.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hFin : Module.Finite ℤ (DualNumber ℤ) := Module.Finite.equiv eDual.symm
    have hFree : Module.Free ℤ (DualNumber ℤ) := Module.Free.of_equiv eDual.symm
    have hRk : Module.finrank ℤ (DualNumber ℤ) = 2 := by
      rw [eDual.finrank_eq]; simp
    have heps_ne : (DualNumber.eps (R := ℤ)) ≠ 0 := fun h ↦
      one_ne_zero (congrArg TrivSqZeroExt.snd h)
    have heps_sq : (DualNumber.eps (R := ℤ)) ^ 2 = 0 := by
      rw [sq, DualNumber.eps_mul_eps]
    have hNotRed : ¬ IsReduced (DualNumber ℤ) := fun hred ↦
      heps_ne (hred.eq_zero _ ⟨2, heps_sq⟩)
    have hNoInj : ∀ (R : Type u) [CommRing R] [IsReduced R] (f : DualNumber ℤ →+* R),
        ¬ Function.Injective f := fun R _ _ f hf ↦ by
      have hfeps : f DualNumber.eps = 0 :=
        IsReduced.eq_zero _ ⟨2, by rw [← map_pow, heps_sq, map_zero]⟩
      exact heps_ne (hf (hfeps.trans (map_zero f).symm))
    have hComp : ∀ φ : DualNumber ℤ →+* ℂ, φ (DualNumber.eps (R := ℤ)) = 0 ∧
        ∀ x : DualNumber ℤ, φ x = (algebraMap ℚ ℂ) (x.fst : ℚ) := fun φ ↦ by
      have h0 : φ DualNumber.eps = 0 :=
        IsReduced.eq_zero _ ⟨2, by rw [← map_pow, heps_sq, map_zero]⟩
      refine ⟨h0, fun x ↦ ?_⟩
      have hx : x = (x.fst : DualNumber ℤ) + (x.snd : DualNumber ℤ) * DualNumber.eps :=
        TrivSqZeroExt.ext (by change x.fst = x.fst + x.snd * 0; ring)
          (by change x.snd = 0 + (x.snd * 1 + 0 * 0); ring)
      conv_lhs => rw [hx]
      rw [map_add, map_mul, h0, mul_zero, add_zero, map_intCast, map_intCast]
    exact ⟨hFin, hFree, hRk, hNotRed, hNoInj, hComp⟩

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.GaloisDeformation.ThornePatching.HeckeIntegralOrder
