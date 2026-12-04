module

public import PaperLib.InformationTheory.Coding.RankMetricCode.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Norm.Defs

import PaperLib.FieldTheory.Galois.MooreMatrix
import TauCeti.FieldTheory.Finite.Frobenius
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Cyclic Galois $\sigma$-Endomorphisms, Gow--Quinlan Bounds, and Gabidulin Codes

For a finite cyclic Galois extension $L / F$ of degree $n = [L : F]$ with chosen generator
$\sigma \in \mathrm{Gal}(L / F)$, every $F$-linear endomorphism of $L$ admits a unique
$\sigma$-polynomial expansion $\sum_{i = 0}^{n - 1} c_i \sigma^i$ with $c_i \in L$. This module
develops:

1. **Cyclic Galois generators and $\sigma$-coordinates on $\mathrm{End}_F(L)$**:
   - `PaperLib.RankMetric.IsCyclicGalGen F σ`: $\sigma$ generates $\mathrm{Gal}(L / F)$, implying
     `orderOf σ = Module.finrank F L` and fixed-subfield characterization
     `σ x = x ↔ x ∈ Set.range (algebraMap F L)`.
   - `PaperLib.RankMetric.galoisEnd F σ`, `PaperLib.RankMetric.galoisEndLinearEquiv F σ hσ`, and
     `PaperLib.RankMetric.galoisCoeff F σ hσ`: the $L$-linear isomorphism
     $L^n \xrightarrow{\sim} \mathrm{End}_F(L)$, coefficient extraction, and operator trace identity
     $\mathrm{tr}_F(E_\sigma(c)) = \mathrm{Tr}_{L/F}(c_0)$.
2. **Gow--Quinlan rank bound and Gow--Quinlan / Ore norm identity**:
   - `PaperLib.RankMetric.sigmaPoly_finrank_ker_le_and_norm`: simultaneous telescoping induction
     proving $\dim_F \ker(f) \le d$ and, upon equality $\dim_F \ker(f) = d$,
     $N_{L/F}(c_0) = (-1)^{d n} N_{L/F}(c_d)$.
   - `PaperLib.RankMetric.finrank_ker_le_of_galoisCoeff_eq_zero`,
     `PaperLib.RankMetric.sub_le_finrank_range_of_galoisCoeff_eq_zero`, and
     `PaperLib.RankMetric.norm_zero_eq_of_finrank_range_eq`: endomorphism-level rank lower bound
     and minimum-rank norm identity.
3. **Delsarte--Gabidulin codes and finite-field Frobenius generators**:
   - `PaperLib.RankMetric.gabidulinSubmodule F σ k` and
     `PaperLib.RankMetric.gabidulinMatrixSubmodule b σ k`: dimension formulas $\dim_L = k$ and
     $\dim_F = n k$, rank lower bound $n - k + 1$, and the MRD property
     `PaperLib.RankMetric.isMRDCode_gabidulinMatrixSubmodule` over finite fields.
   - `PaperLib.RankMetric.frobeniusAlgEquiv F L` and
     `PaperLib.RankMetric.isCyclicGalGen_frobeniusAlgEquiv_pow`: canonical $q^s$-Frobenius
     generators of $\mathrm{Gal}(L / F)$ when $\gcd(s, [L : F]) = 1$.

## Main definitions

* `PaperLib.RankMetric.IsCyclicGalGen`, `PaperLib.RankMetric.galoisEnd`,
  `PaperLib.RankMetric.galoisEndLinearEquiv`, `PaperLib.RankMetric.galoisCoeff`: cyclic Galois
  generators and $\sigma$-polynomial coordinates on $\mathrm{End}_F(L)$.
* `PaperLib.RankMetric.sigmaPoly`: formal $\sigma$-polynomial operator
  $\sum_{i = 0}^d c_i \sigma^i$.
* `PaperLib.RankMetric.gabidulinSubmodule`, `PaperLib.RankMetric.gabidulinMatrixSubmodule`:
  Delsarte--Gabidulin codes in $\mathrm{End}_F(L)$ and $M_n(F)$.
* `PaperLib.RankMetric.frobeniusAlgEquiv`: the $q$-power Frobenius automorphism of a finite field
  extension.

## Main results

* `PaperLib.RankMetric.trace_galoisEnd`: operator trace identity
  $\mathrm{tr}_F(E_\sigma(c)) = \mathrm{Tr}_{L/F}(c_0)$.
* `PaperLib.RankMetric.sigmaPoly_finrank_ker_le_and_norm`,
  `PaperLib.RankMetric.finrank_ker_le_of_galoisCoeff_eq_zero`,
  `PaperLib.RankMetric.sub_le_finrank_range_of_galoisCoeff_eq_zero`,
  `PaperLib.RankMetric.norm_zero_eq_of_finrank_range_eq`: Gow--Quinlan rank bound and norm
  identity.
* `PaperLib.RankMetric.finrank_gabidulinSubmodule`,
  `PaperLib.RankMetric.isMRDCode_gabidulinMatrixSubmodule`,
  `PaperLib.RankMetric.isCyclicGalGen_frobeniusAlgEquiv_pow`: dimension and MRD property of
  Delsarte--Gabidulin codes and Frobenius generators.

## References

* O. Ore, "On a special class of polynomials", *Trans. Amer. Math. Soc.* 35 (1933), 559--584,
  DOI: `10.2307/1989849`.
* P. Delsarte, "Bilinear forms over a finite field, with applications to coding theory",
  *J. Combin. Theory Ser. A* 25 (1978), 226--241, DOI: `10.1016/0097-3165(78)90015-8`.
* E. M. Gabidulin, "Theory of codes with maximum rank distance", *Probl. Inf. Transm.* 21 (1985),
  1--12.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications 20, Cambridge University Press, 1997, ISBN: `978-0-521-39231-0`.
* R. Gow and R. Quinlan, "Galois extensions and subspaces of alternating bilinear forms with
  special rank properties", *Linear Algebra Appl.* 430 (2009), 2212--2224,
  DOI: `10.1016/j.laa.2008.11.023`.
-/

public section

open scoped Matrix

namespace PaperLib.RankMetric

/-! ### 1. Cyclic Galois Generators and $\sigma$-Coordinates on $\mathrm{End}_F(L)$ -/

section GaloisCoordinates

variable (F : Type*) [Field F] {L : Type*} [Field L] [Algebra F L]

/-- Predicate asserting that $\sigma \in \mathrm{Gal}(L / F)$ generates the full Galois group
$\mathrm{Gal}(L / F)$. -/
def IsCyclicGalGen (σ : L ≃ₐ[F] L) : Prop :=
  ∀ τ : L ≃ₐ[F] L, τ ∈ Subgroup.zpowers σ

/-- Unfolding characterization of `PaperLib.RankMetric.IsCyclicGalGen`. -/
@[grind =] lemma isCyclicGalGen_iff {σ : L ≃ₐ[F] L} :
    IsCyclicGalGen F σ ↔ ∀ τ : L ≃ₐ[F] L, τ ∈ Subgroup.zpowers σ := Iff.rfl

variable {F}

/-- For a cyclic Galois extension $L / F$ generated by $\sigma$, the order of $\sigma$ equals
$[L : F]$. -/
theorem IsCyclicGalGen.orderOf_eq_finrank [FiniteDimensional F L] [IsGalois F L]
    {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ) :
    orderOf σ = Module.finrank F L := by
  have htop : Subgroup.zpowers σ = ⊤ := top_unique fun τ _ ↦ hσ τ
  rw [← Nat.card_zpowers, htop, Subgroup.card_top, IsGalois.card_aut_eq_finrank F L]

/-- Distinct powers $\sigma^i$ ($0 \le i < [L : F]$) are pairwise distinct in
$\mathrm{Gal}(L / F)$. -/
theorem IsCyclicGalGen.pow_injective_fin [FiniteDimensional F L] [IsGalois F L]
    {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ) :
    Function.Injective (fun i : Fin (Module.finrank F L) ↦ (σ ^ (i : ℕ) : L ≃ₐ[F] L)) := by
  intro i j hij
  ext
  have hord := hσ.orderOf_eq_finrank
  exact pow_injOn_Iio_orderOf (hord.symm ▸ i.2) (hord.symm ▸ j.2) hij

/-- An element $x \in L$ is fixed by a cyclic Galois generator $\sigma$ iff $x$ lies in the base
field $F$. -/
theorem IsCyclicGalGen.fixed_iff_mem_range_algebraMap [FiniteDimensional F L] [IsGalois F L]
    {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ) {x : L} :
    σ x = x ↔ x ∈ Set.range (algebraMap F L) := by
  constructor
  · intro hx
    have hzpow : ∀ m : ℤ, (σ ^ m) x = x := by
      intro m
      induction m using Int.induction_on with
      | zero => rfl
      | succ k ih =>
        rw [zpow_add_one, AlgEquiv.mul_apply, hx, ih]
      | pred k ih =>
        apply σ.injective
        have hmul : σ ((σ ^ (-↑k - 1 : ℤ)) x) = (σ ^ (-↑k : ℤ)) x := by
          rw [← AlgEquiv.mul_apply, ← zpow_one_add]
          congr 2
          omega
        rw [hmul, ih, hx]
    have hmem : x ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[F] L)) := by
      rw [IntermediateField.mem_fixedField_iff]
      intro τ _
      rcases hσ τ with ⟨m, rfl⟩
      exact hzpow m
    rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hmem
    exact hmem
  · rintro ⟨a, rfl⟩
    exact σ.commutes a

/-- For any $\tau \in \mathrm{Gal}(L / F)$ in a finite Galois extension $L / F$, the field norm is
$\tau$-invariant: $N_{L/F}(\tau(x)) = N_{L/F}(x)$. -/
theorem norm_algEquiv_eq [FiniteDimensional F L] [IsGalois F L] (τ : L ≃ₐ[F] L) (x : L) :
    Algebra.norm F (τ x) = Algebra.norm F x := by
  apply (algebraMap F L).injective
  rw [← Algebra.groupNorm_galRingEndHom_eq_norm F L (τ x),
    ← Algebra.groupNorm_galRingEndHom_eq_norm F L x]
  calc (AlgEquiv.galRingEndHom F L).groupNorm (τ x)
      = ∏ g : (L ≃ₐ[F] L), (g * τ) x := by
          simp [MonoidHom.groupNorm_apply, AlgEquiv.galRingEndHom_apply, AlgEquiv.mul_apply]
    _ = ∏ g : (L ≃ₐ[F] L), g x := Equiv.prod_comp (Equiv.mulRight τ) fun g ↦ g x
    _ = (AlgEquiv.galRingEndHom F L).groupNorm x := by
          simp [MonoidHom.groupNorm_apply, AlgEquiv.galRingEndHom_apply]

variable (F) in
/-- The $L$-linear map $E_\sigma : L^{[L:F]} \to \mathrm{End}_F(L)$ sending a coefficient tuple $c$
to $x \mapsto \sum_{i = 0}^{n - 1} c_i \sigma^i(x)$. -/
noncomputable def galoisEnd (σ : L ≃ₐ[F] L) :
    (Fin (Module.finrank F L) → L) →ₗ[L] (L →ₗ[F] L) where
  toFun c := ∑ i : Fin (Module.finrank F L), c i • (σ ^ (i : ℕ)).toLinearMap
  map_add' c₁ c₂ := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

/-- Explicit pointwise evaluation of `PaperLib.RankMetric.galoisEnd`. -/
@[simp, grind =] lemma galoisEnd_apply (σ : L ≃ₐ[F] L)
    (c : Fin (Module.finrank F L) → L) (x : L) :
    galoisEnd F σ c x = ∑ i : Fin (Module.finrank F L), c i * (σ ^ (i : ℕ)) x := by
  simp [galoisEnd, LinearMap.sum_apply]

/-- Dedekind injectivity of `PaperLib.RankMetric.galoisEnd` when $\sigma$ generates
$\mathrm{Gal}(L / F)$. -/
theorem IsCyclicGalGen.galoisEnd_injective [FiniteDimensional F L] [IsGalois F L]
    {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ) :
    Function.Injective (galoisEnd F σ) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  rw [LinearMap.mem_ker] at hc
  have hinj_gal : Function.Injective (AlgEquiv.galRingEndHom F L) :=
    fun g₁ g₂ h ↦ AlgEquiv.ext fun x ↦ RingHom.congr_fun h x
  have hli_gal := MonoidHom.linearIndependent_ringHom_of_injective hinj_gal
  have hli := hli_gal.comp (fun i : Fin (Module.finrank F L) ↦ σ ^ (i : ℕ)) hσ.pow_injective_fin
  rw [Fintype.linearIndependent_iff] at hli
  ext i
  refine hli c ?_ i
  ext x
  simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, AlgEquiv.galRingEndHom_apply,
    smul_eq_mul, Pi.zero_apply]
  have h1 := LinearMap.congr_fun hc x
  rw [galoisEnd_apply, LinearMap.zero_apply] at h1
  exact h1

variable (F) in
/-- **Galois endomorphism isomorphism**: for a cyclic Galois extension $L / F$ generated by
$\sigma$, `galoisEnd F σ` is an $L$-linear isomorphism $L^{[L:F]} \simeq_L \mathrm{End}_F(L)$. -/
noncomputable def galoisEndLinearEquiv [FiniteDimensional F L] [IsGalois F L]
    (σ : L ≃ₐ[F] L) (hσ : IsCyclicGalGen F σ) :
    (Fin (Module.finrank F L) → L) ≃ₗ[L] (L →ₗ[F] L) := by
  refine LinearEquiv.ofBijective (galoisEnd F σ) ⟨hσ.galoisEnd_injective, ?_⟩
  let fF : (Fin (Module.finrank F L) → L) →ₗ[F] (L →ₗ[F] L) :=
    (galoisEnd F σ).restrictScalars F
  have hdim : Module.finrank F (Fin (Module.finrank F L) → L) =
      Module.finrank F (L →ₗ[F] L) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Module.finrank_linearMap]
  have hfF_inj : Function.Injective fF := hσ.galoisEnd_injective
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hfF_inj

variable (F) in
/-- Canonical $\sigma$-coefficient extraction `galoisCoeff F σ hσ f : Fin [L:F] → L` inverse to
`galoisEnd F σ`. -/
noncomputable def galoisCoeff [FiniteDimensional F L] [IsGalois F L]
    (σ : L ≃ₐ[F] L) (hσ : IsCyclicGalGen F σ) :
    (L →ₗ[F] L) →ₗ[L] (Fin (Module.finrank F L) → L) :=
  (galoisEndLinearEquiv F σ hσ).symm.toLinearMap

variable (F) in
@[simp] theorem galoisEnd_galoisCoeff [FiniteDimensional F L] [IsGalois F L]
    (σ : L ≃ₐ[F] L) (hσ : IsCyclicGalGen F σ) (f : L →ₗ[F] L) :
    galoisEnd F σ (galoisCoeff F σ hσ f) = f :=
  (galoisEndLinearEquiv F σ hσ).apply_symm_apply f

variable (F) in
@[simp] theorem galoisCoeff_galoisEnd [FiniteDimensional F L] [IsGalois F L]
    (σ : L ≃ₐ[F] L) (hσ : IsCyclicGalGen F σ) (c : Fin (Module.finrank F L) → L) :
    galoisCoeff F σ hσ (galoisEnd F σ c) = c :=
  (galoisEndLinearEquiv F σ hσ).symm_apply_apply c

/-- Operator trace of $a \cdot \tau \in \mathrm{End}_F(L)$ vanishes whenever $\tau \ne 1$ in
$\mathrm{Gal}(L / F)$. -/
theorem trace_smul_algEquiv_of_ne_one [FiniteDimensional F L] [IsGalois F L]
    (a : L) {τ : L ≃ₐ[F] L} (hτ : τ ≠ 1) :
    LinearMap.trace F L (a • τ.toLinearMap) = 0 := by
  classical
  have hcard : Fintype.card (L ≃ₐ[F] L) = Fintype.card (Fin (Module.finrank F L)) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank F L]
  let b : Module.Basis (Fin (Module.finrank F L)) F L := Module.finBasis F L
  rw [LinearMap.trace_eq_matrix_trace F b.traceDual]
  have hdiag : (∑ i : Fin (Module.finrank F L),
        LinearMap.toMatrix b.traceDual b.traceDual (a • τ.toLinearMap) i i) =
      ∑ i : Fin (Module.finrank F L), Algebra.trace F L (a * (τ (b.traceDual i) * b i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.toMatrix_apply, b.traceDual_repr_apply, Algebra.traceForm_apply]
    simp [mul_assoc]
  change (∑ i : Fin (Module.finrank F L),
    LinearMap.toMatrix b.traceDual b.traceDual (a • τ.toLinearMap) i i) = 0
  rw [hdiag, ← map_sum, ← Finset.mul_sum]
  have hmoore : (∑ i : Fin (Module.finrank F L), τ (b.traceDual i) * b i) = 0 := by
    have hmul := Matrix.mooreMatrix_mul_transpose_eq_one_of_isTraceDualPair
      (AlgEquiv.galRingEndHom F L) (Fintype.equivOfCardEq hcard)
      (Matrix.isTraceDualPair_galRingEndHom_traceDual F L b).symm
    have hentry := congr_fun (congr_fun hmul τ) 1
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mooreMatrix_apply,
      AlgEquiv.galRingEndHom_apply, Matrix.one_apply, hτ] using hentry
  rw [hmoore, mul_zero, map_zero]

/-- **Operator trace formula**: $\mathrm{tr}_F(E_\sigma(c)) = \mathrm{Tr}_{L/F}(c_0)$. -/
theorem trace_galoisEnd [FiniteDimensional F L] [IsGalois F L]
    {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ) (c : Fin (Module.finrank F L) → L) :
    LinearMap.trace F L (galoisEnd F σ c) =
      Algebra.trace F L (c ⟨0, Module.finrank_pos⟩) := by
  change LinearMap.trace F L (∑ i : Fin (Module.finrank F L), c i • (σ ^ (i : ℕ)).toLinearMap) = _
  rw [map_sum, Finset.sum_eq_single ⟨0, Module.finrank_pos⟩]
  · have hlmul : c ⟨0, Module.finrank_pos⟩ • ((σ ^ 0 : L ≃ₐ[F] L)).toLinearMap =
        Algebra.lmul F L (c ⟨0, Module.finrank_pos⟩) := by
      ext x
      simp
    change LinearMap.trace F L (c ⟨0, Module.finrank_pos⟩ • ((σ ^ 0 : L ≃ₐ[F] L)).toLinearMap) = _
    rw [hlmul, Algebra.trace_apply]
  · intro i _ hi
    refine trace_smul_algEquiv_of_ne_one (c i) fun hpow ↦ hi ?_
    refine hσ.pow_injective_fin ?_
    simpa using hpow
  · intro h0
    exact (h0 (Finset.mem_univ _)).elim

end GaloisCoordinates

/-! ### 2. Gow--Quinlan Rank Bound and Gow--Quinlan / Ore Norm Identity -/

section GowQuinlan

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- Auxiliary formal $\sigma$-combination $\sum_{i = 0}^d c_i \sigma^i \in \mathrm{End}_F(L)$ for
arbitrary degree $d \in \mathbb{N}$ and sequence $c : \mathbb{N} \to L$. -/
noncomputable def sigmaPoly (σ : L ≃ₐ[F] L) (d : ℕ) (c : ℕ → L) : L →ₗ[F] L :=
  ∑ i ∈ Finset.range (d + 1), c i • (σ ^ i).toLinearMap

@[simp] lemma sigmaPoly_apply (σ : L ≃ₐ[F] L) (d : ℕ) (c : ℕ → L) (x : L) :
    sigmaPoly σ d c x = ∑ i ∈ Finset.range (d + 1), c i * (σ ^ i) x := by
  simp [sigmaPoly, LinearMap.sum_apply]

/-- Telescoping identity for $\sigma$-powers:
$\sigma^i(y) - y = \sum_{j = 0}^{i - 1} \sigma^j(\sigma(y) - y)$. -/
private lemma pow_sub_self_eq_sum (σ : L ≃ₐ[F] L) (i : ℕ) (y : L) :
    (σ ^ i) y - y = ∑ j ∈ Finset.range i, (σ ^ j) (σ y - y) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, map_sub, ← AlgEquiv.mul_apply, ← pow_succ, ← ih]
    ring

private noncomputable def mulLeftLinearEquiv (u : L) (hu : u ≠ 0) : L ≃ₗ[F] L where
  toFun x := u * x
  invFun x := u⁻¹ * x
  left_inv x := inv_mul_cancel_left₀ hu x
  right_inv x := mul_inv_cancel_left₀ hu x
  map_add' x y := mul_add u x y
  map_smul' r x := by
    simp [Algebra.smul_def, mul_left_comm]

private lemma sigmaPoly_telesc (σ : L ≃ₐ[F] L) (d : ℕ) (c : ℕ → L) (u y : L) :
    sigmaPoly σ d (fun j ↦ ∑ i ∈ Finset.Ico (j + 1) (d + 2), c i * (σ ^ i) u) (σ y - y) =
      sigmaPoly σ (d + 1) c (u * y) - y * sigmaPoly σ (d + 1) c u := by
  rw [sigmaPoly_apply, sigmaPoly_apply, sigmaPoly_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hrew : (∑ i ∈ Finset.range (d + 2),
      (c i * (σ ^ i) (u * y) - y * (c i * (σ ^ i) u))) =
      ∑ i ∈ Finset.range (d + 2),
        ∑ j ∈ Finset.range i, c i * (σ ^ i) u * (σ ^ j) (σ y - y) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub : c i * (σ ^ i) (u * y) - y * (c i * (σ ^ i) u) =
        c i * (σ ^ i) u * ((σ ^ i) y - y) := by
      rw [map_mul]; ring
    rw [hsub, pow_sub_self_eq_sum, Finset.mul_sum]
  rw [hrew]
  calc ∑ j ∈ Finset.range (d + 1),
        (∑ i ∈ Finset.Ico (j + 1) (d + 2), c i * (σ ^ i) u) * (σ ^ j) (σ y - y)
      = ∑ j ∈ Finset.range (d + 1),
          ∑ i ∈ Finset.Ico (j + 1) (d + 2), c i * (σ ^ i) u * (σ ^ j) (σ y - y) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul _ _ _
    _ = ∑ p ∈ (Finset.range (d + 1)).sigma (fun j ↦ Finset.Ico (j + 1) (d + 2)),
          c p.2 * (σ ^ p.2) u * (σ ^ p.1) (σ y - y) := Finset.sum_sigma' _ _ _
    _ = ∑ q ∈ (Finset.range (d + 2)).sigma (fun i ↦ Finset.range i),
          c q.1 * (σ ^ q.1) u * (σ ^ q.2) (σ y - y) := by
        refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢
          omega
        · intro p₁ _ p₂ _ h
          cases p₁; cases p₂
          rcases Sigma.mk.inj_iff.mp h with ⟨rfl, heq⟩
          rcases eq_of_heq heq with rfl
          rfl
        · intro q hq
          simp only [Finset.mem_sigma, Finset.mem_range] at hq
          refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico]
          omega
        · intro _ _; rfl
    _ = ∑ i ∈ Finset.range (d + 2),
          ∑ j ∈ Finset.range i, c i * (σ ^ i) u * (σ ^ j) (σ y - y) :=
          (Finset.sum_sigma' (Finset.range (d + 2)) Finset.range
            (fun i j ↦ c i * (σ ^ i) u * (σ ^ j) (σ y - y))).symm

private lemma galoisEnd_eq_sigmaPoly_of_eq_zero {σ : L ≃ₐ[F] L} {d : ℕ}
    (hd : d < Module.finrank F L) {c : Fin (Module.finrank F L) → L}
    (hc : ∀ i : Fin (Module.finrank F L), d < i.1 → c i = 0) :
    galoisEnd F σ c =
      sigmaPoly σ d (fun i ↦ if hi : i < Module.finrank F L then c ⟨i, hi⟩ else 0) := by
  ext x
  rw [galoisEnd_apply, sigmaPoly_apply]
  let emb : Fin (d + 1) ↪ Fin (Module.finrank F L) :=
    ⟨fun j ↦ ⟨j.1, by omega⟩, fun j₁ j₂ h ↦ Fin.ext (Fin.mk.inj h)⟩
  rw [← Fin.sum_univ_eq_sum_range]
  symm
  calc ∑ j : Fin (d + 1),
        (if hj : (j : ℕ) < Module.finrank F L then c ⟨j, hj⟩ else 0) * (σ ^ (j : ℕ)) x
      = ∑ j : Fin (d + 1), c (emb j) * (σ ^ ((emb j : Fin _) : ℕ)) x := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : (j : ℕ) < Module.finrank F L := by omega
        simp only [hj, ↓reduceDIte]
        rfl
    _ = ∑ i ∈ Finset.univ.map emb, c i * (σ ^ (i : ℕ)) x :=
        (Finset.sum_map Finset.univ emb fun i ↦ c i * (σ ^ (i : ℕ)) x).symm
    _ = ∑ i : Fin (Module.finrank F L), c i * (σ ^ (i : ℕ)) x := by
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        have hgt : d < i.1 := by
          by_contra! hle
          apply hi
          rw [Finset.mem_map]
          exact ⟨⟨i.1, by omega⟩, Finset.mem_univ _, rfl⟩
        rw [hc i hgt, zero_mul]

variable [FiniteDimensional F L] [IsGalois F L]

/-- **Simultaneous Gow--Quinlan rank bound and norm identity**: for a cyclic Galois generator
$\sigma \in \mathrm{Gal}(L / F)$, every $d \in \mathbb{N}$, and every $c : \mathbb{N} \to L$ with
$c_d \ne 0$:
1. $\dim_F \ker(\sum_{i=0}^d c_i \sigma^i) \le d$, and
2. if $\dim_F \ker(\sum_{i=0}^d c_i \sigma^i) = d$, then
   $N_{L/F}(c_0) = (-1)^{d [L:F]} N_{L/F}(c_d)$. -/
theorem sigmaPoly_finrank_ker_le_and_norm {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ) :
    ∀ (d : ℕ) (c : ℕ → L), c d ≠ 0 →
      Module.finrank F (LinearMap.ker (sigmaPoly σ d c)) ≤ d ∧
        (Module.finrank F (LinearMap.ker (sigmaPoly σ d c)) = d →
          Algebra.norm F (c 0) = (-1) ^ (d * Module.finrank F L) * Algebra.norm F (c d)) := by
  intro d
  induction d with
  | zero =>
    intro c hc0
    have hker : LinearMap.ker (sigmaPoly σ 0 c) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker, sigmaPoly_apply, Finset.sum_range_one, pow_zero,
        AlgEquiv.one_apply, mul_eq_zero] at hx
      exact hx.resolve_left hc0
    rw [hker, finrank_bot]
    exact ⟨le_rfl, fun _ ↦ by simp⟩
  | succ d ih =>
    intro c hcd
    let K_f : Submodule F L := LinearMap.ker (sigmaPoly σ (d + 1) c)
    by_cases hbot : K_f = ⊥
    · refine ⟨by dsimp [K_f] at hbot; rw [hbot, finrank_bot]; exact Nat.zero_le _, fun heq ↦ ?_⟩
      dsimp [K_f] at hbot
      rw [hbot, finrank_bot] at heq
      omega
    · obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hfu : sigmaPoly σ (d + 1) c u = 0 := hu_mem
      let b : ℕ → L := fun j ↦ ∑ i ∈ Finset.Ico (j + 1) (d + 2), c i * (σ ^ i) u
      have hbd : b d = c (d + 1) * (σ ^ (d + 1)) u := by
        dsimp [b]
        have hIco : Finset.Ico (d + 1) (d + 2) = {d + 1} := Nat.Ico_succ_singleton (d + 1)
        rw [hIco, Finset.sum_singleton]
      have hbd_ne : b d ≠ 0 := by
        rw [hbd]
        exact mul_ne_zero hcd ((map_ne_zero (σ ^ (d + 1))).mpr hu_ne)
      have hb0 : b 0 = -c 0 * u := by
        have hsplit : sigmaPoly σ (d + 1) c u = c 0 * u + b 0 := by
          rw [sigmaPoly_apply]
          have hrange : Finset.range (d + 2) = insert 0 (Finset.Ico 1 (d + 2)) := by
            ext i
            simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
            omega
          rw [hrange, Finset.sum_insert (by simp), pow_zero, AlgEquiv.one_apply]
        rw [hfu] at hsplit
        linear_combination -hsplit
      have htelesc : ∀ y : L, sigmaPoly σ d b (σ y - y) =
          sigmaPoly σ (d + 1) c (u * y) - y * sigmaPoly σ (d + 1) c u :=
        sigmaPoly_telesc σ d c u
      let mulU : L ≃ₗ[F] L := mulLeftLinearEquiv u hu_ne
      let W : Submodule F L := K_f.comap mulU.toLinearMap
      have hW_dim : Module.finrank F W = Module.finrank F K_f := by
        have hmap : K_f = W.map mulU.toLinearMap := by
          ext z
          simp only [W, Submodule.mem_map, Submodule.mem_comap]
          exact ⟨fun hz ↦ ⟨mulU.symm z, by simpa using hz, mulU.apply_symm_apply z⟩,
            fun ⟨_, hy, hyz⟩ ↦ hyz ▸ hy⟩
        rw [hmap, LinearEquiv.finrank_map_eq]
      have h1_mem_W : (1 : L) ∈ W := by
        change u * 1 ∈ K_f
        simpa [mul_one] using hu_mem
      let D_op : W →ₗ[F] LinearMap.ker (sigmaPoly σ d b) :=
        { toFun := fun ⟨y, hy⟩ ↦ ⟨σ y - y, by
            rw [LinearMap.mem_ker, htelesc]
            have huy : sigmaPoly σ (d + 1) c (u * y) = 0 := Submodule.mem_comap.mp hy
            rw [huy, hfu, mul_zero, sub_zero]⟩
          map_add' := fun y₁ y₂ ↦ Subtype.ext (by simp [map_add]; ring)
          map_smul' := fun r y ↦ Subtype.ext (by
            change σ (r • y.1) - r • y.1 = r • (σ y.1 - y.1)
            rw [map_smul, smul_sub]) }
      have hker_D : LinearMap.ker D_op = Submodule.span F {(⟨1, h1_mem_W⟩ : W)} := by
        ext ⟨y, hy⟩
        simp only [LinearMap.mem_ker, D_op, LinearMap.coe_mk, AddHom.coe_mk, Subtype.ext_iff,
          ZeroMemClass.coe_zero, sub_eq_zero, Submodule.mem_span_singleton]
        constructor
        · intro hfix
          obtain ⟨r, rfl⟩ := hσ.fixed_iff_mem_range_algebraMap.mp hfix
          exact ⟨r, by simp [Algebra.algebraMap_eq_smul_one]⟩
        · rintro ⟨r, heq⟩
          have hy_eq : y = algebraMap F L r := by
            simpa [Algebra.algebraMap_eq_smul_one] using heq.symm
          rw [hy_eq]
          exact σ.commutes r
      have h1_ne : (⟨1, h1_mem_W⟩ : W) ≠ 0 := fun h ↦ one_ne_zero (congrArg Subtype.val h)
      have hdim_ker_D : Module.finrank F (LinearMap.ker D_op) = 1 := by
        rw [hker_D, finrank_span_singleton h1_ne]
      have hrn := LinearMap.finrank_range_add_finrank_ker D_op
      have hrange_le : Module.finrank F (LinearMap.range D_op) ≤
          Module.finrank F (LinearMap.ker (sigmaPoly σ d b)) :=
        Submodule.finrank_le _
      obtain ⟨ih_le, ih_norm⟩ := ih b hbd_ne
      have hKf_le : Module.finrank F K_f ≤ d + 1 := by
        rw [← hW_dim]
        omega
      refine ⟨hKf_le, fun hKf_eq ↦ ?_⟩
      have hker_g_eq : Module.finrank F (LinearMap.ker (sigmaPoly σ d b)) = d := by
        rw [← hW_dim] at hKf_eq
        omega
      have hnorm_b := ih_norm hker_g_eq
      rw [hb0, hbd, map_mul, map_mul, norm_algEquiv_eq (σ ^ (d + 1)) u] at hnorm_b
      have hnorm_neg :
          Algebra.norm F (-c 0) = (-1) ^ Module.finrank F L * Algebra.norm F (c 0) := by
        have hneg : (-c 0 : L) = algebraMap F L (-1) * c 0 := by simp
        rw [hneg, map_mul, Algebra.norm_algebraMap]
      have hu_norm_ne : Algebra.norm F u ≠ 0 := Algebra.norm_ne_zero_iff.mpr hu_ne
      rw [hnorm_neg] at hnorm_b
      have hcancel : (-1 : F) ^ Module.finrank F L * Algebra.norm F (c 0) =
          (-1) ^ (d * Module.finrank F L) * Algebra.norm F (c (d + 1)) :=
        mul_right_cancel₀ hu_norm_ne (by linear_combination hnorm_b)
      have hsign : (-1 : F) ^ Module.finrank F L * (-1) ^ Module.finrank F L = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      calc Algebra.norm F (c 0)
          = (-1 : F) ^ Module.finrank F L *
              ((-1 : F) ^ Module.finrank F L * Algebra.norm F (c 0)) := by
              rw [← mul_assoc, hsign, one_mul]
        _ = (-1 : F) ^ Module.finrank F L *
              ((-1 : F) ^ (d * Module.finrank F L) * Algebra.norm F (c (d + 1))) := by
              rw [hcancel]
        _ = (-1 : F) ^ ((d + 1) * Module.finrank F L) * Algebra.norm F (c (d + 1)) := by
              rw [← mul_assoc, ← pow_add, add_mul, one_mul, add_comm]

/-- **Gow--Quinlan kernel bound**: if $f \in \mathrm{End}_F(L)$ is nonzero and its
$\sigma$-coefficients vanish in degrees $> d$ ($d < [L : F]$), then $\dim_F \ker(f) \le d$. -/
theorem finrank_ker_le_of_galoisCoeff_eq_zero {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ)
    {d : ℕ} (hd : d < Module.finrank F L) {f : L →ₗ[F] L} (hf_ne : f ≠ 0)
    (hsupp : ∀ i : Fin (Module.finrank F L), d < i.1 → galoisCoeff F σ hσ f i = 0) :
    Module.finrank F (LinearMap.ker f) ≤ d := by
  classical
  let c := galoisCoeff F σ hσ f
  have hc_ne : ∃ i : Fin (Module.finrank F L), c i ≠ 0 := by
    by_contra! hall
    apply hf_ne
    rw [← galoisEnd_galoisCoeff F σ hσ f]
    change galoisEnd F σ c = 0
    rw [show c = 0 from funext hall, map_zero]
  let S : Finset ℕ := (Finset.range (d + 1)).filter
    fun j ↦ (if hj : j < Module.finrank F L then c ⟨j, hj⟩ else 0) ≠ 0
  have hS_nonempty : S.Nonempty := by
    rcases hc_ne with ⟨i, hi_ne⟩
    have hi_le : i.1 ≤ d := by
      by_contra! hgt
      exact hi_ne (hsupp i hgt)
    refine ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    simpa [i.2] using hi_ne
  let m : ℕ := S.max' hS_nonempty
  have hm_mem : m ∈ S := S.max'_mem hS_nonempty
  have hm_le_d : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
  have hm_lt_n : m < Module.finrank F L := by omega
  have hsupp_m : ∀ i : Fin (Module.finrank F L), m < i.1 → c i = 0 := by
    intro i hi_gt
    by_cases hi_le : i.1 ≤ d
    · by_contra hi_ne
      have hmem : i.1 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by simpa [i.2] using hi_ne⟩
      have hle_m : i.1 ≤ m := S.le_max' i.1 hmem
      omega
    · exact hsupp i (by omega)
  have hf_eq : f = sigmaPoly σ m
      (fun j ↦ if hj : j < Module.finrank F L then c ⟨j, hj⟩ else 0) := by
    rw [← galoisEnd_galoisCoeff F σ hσ f]
    exact galoisEnd_eq_sigmaPoly_of_eq_zero hm_lt_n hsupp_m
  have hcm_ne : (if hj : m < Module.finrank F L then c ⟨m, hj⟩ else 0) ≠ 0 :=
    (Finset.mem_filter.mp hm_mem).2
  rw [hf_eq]
  exact ((sigmaPoly_finrank_ker_le_and_norm hσ m _ hcm_ne).1).trans hm_le_d

/-- **Gow--Quinlan rank lower bound**: if $f \in \mathrm{End}_F(L)$ is nonzero and its
$\sigma$-coefficients vanish in degrees $> d$ ($d < [L : F]$), then
$[L : F] - d \le \mathrm{rank}_F(f)$. -/
theorem sub_le_finrank_range_of_galoisCoeff_eq_zero {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ)
    {d : ℕ} (hd : d < Module.finrank F L) {f : L →ₗ[F] L} (hf_ne : f ≠ 0)
    (hsupp : ∀ i : Fin (Module.finrank F L), d < i.1 → galoisCoeff F σ hσ f i = 0) :
    Module.finrank F L - d ≤ Module.finrank F (LinearMap.range f) := by
  have hker := finrank_ker_le_of_galoisCoeff_eq_zero hσ hd hf_ne hsupp
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  omega

/-- **Gow--Quinlan / Ore norm identity**: if $f \in \mathrm{End}_F(L)$ has $\sigma$-degree $k <
[L : F]$ (meaning $c_i = 0$ for $i > k$ and $c_k \ne 0$) and $\mathrm{rank}_F(f) = [L : F] - k$,
then $N_{L/F}(c_0) = (-1)^{k [L : F]} N_{L/F}(c_k)$. -/
theorem norm_zero_eq_of_finrank_range_eq {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ)
    {k : ℕ} (hk : k < Module.finrank F L) {f : L →ₗ[F] L}
    (hsupp : ∀ i : Fin (Module.finrank F L), k < i.1 → galoisCoeff F σ hσ f i = 0)
    (hck : galoisCoeff F σ hσ f ⟨k, hk⟩ ≠ 0)
    (hrank : Module.finrank F (LinearMap.range f) = Module.finrank F L - k) :
    Algebra.norm F (galoisCoeff F σ hσ f ⟨0, Module.finrank_pos⟩) =
      (-1) ^ (k * Module.finrank F L) * Algebra.norm F (galoisCoeff F σ hσ f ⟨k, hk⟩) := by
  let c := galoisCoeff F σ hσ f
  have hf_eq : f = sigmaPoly σ k
      (fun j ↦ if hj : j < Module.finrank F L then c ⟨j, hj⟩ else 0) := by
    rw [← galoisEnd_galoisCoeff F σ hσ f]
    exact galoisEnd_eq_sigmaPoly_of_eq_zero hk hsupp
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hker : Module.finrank F (LinearMap.ker f) = k := by omega
  rw [hf_eq] at hker
  have hck' : (if hj : k < Module.finrank F L then c ⟨k, hj⟩ else 0) ≠ 0 := by
    simpa [hk] using hck
  have hnorm := (sigmaPoly_finrank_ker_le_and_norm hσ k _ hck').2 hker
  simpa [Module.finrank_pos, hk, c] using hnorm

end GowQuinlan

/-! ### 3. Delsarte--Gabidulin Codes and Finite-Field Frobenius Generators -/

section GabidulinCodes

variable (F : Type*) [Field F] {L : Type*} [Field L] [Algebra F L]

/-- The *Delsarte--Gabidulin code* $\mathcal{G}_k(\sigma) \le \mathrm{End}_F(L)$ as an $L$-submodule
spanned by $\{1, \sigma, \dots, \sigma^{k - 1}\}$. -/
@[expose] noncomputable def gabidulinSubmodule (σ : L ≃ₐ[F] L) (k : ℕ) :
    Submodule L (L →ₗ[F] L) :=
  Submodule.span L ((fun i : Fin k ↦ (σ ^ (i : ℕ)).toLinearMap) '' Set.univ)

/-- Explicit definition of `gabidulinSubmodule F σ k` as the $L$-span of
$\{1, \sigma, \dots, \sigma^{k - 1}\}$. -/
theorem gabidulinSubmodule_def (σ : L ≃ₐ[F] L) (k : ℕ) :
    gabidulinSubmodule F σ k =
      Submodule.span L ((fun i : Fin k ↦ (σ ^ (i : ℕ)).toLinearMap) '' Set.univ) :=
  rfl

variable {F}

/-- Matrix representation of $\mathcal{G}_k(\sigma)$ in $M_n(F)$ with respect to an $F$-basis $b$ of
$L$. -/
noncomputable def gabidulinMatrixSubmodule {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι F L) (σ : L ≃ₐ[F] L) (k : ℕ) : Submodule F (Matrix ι ι F) :=
  ((gabidulinSubmodule F σ k).restrictScalars F).map (LinearMap.toMatrix b b).toLinearMap

/-- Matrix rank of `LinearMap.toMatrix b b f` equals `Module.finrank F (LinearMap.range f)`. -/
theorem rank_toMatrix_eq_finrank_range {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι F L) (f : L →ₗ[F] L) :
    (LinearMap.toMatrix b b f).rank = Module.finrank F (LinearMap.range f) := by
  have hcomm : (LinearMap.toMatrix b b f).mulVecLin =
      b.equivFun.toLinearMap ∘ₗ f ∘ₗ b.equivFun.symm.toLinearMap := by
    apply LinearMap.ext
    intro v
    ext i
    have hmul := LinearMap.toMatrix_mulVec_repr b b f (b.equivFun.symm v)
    have hrepr : b.repr (b.equivFun.symm v) = v := b.equivFun.apply_symm_apply v
    rw [hrepr] at hmul
    exact congr_fun hmul i
  change Module.finrank F (LinearMap.range (LinearMap.toMatrix b b f).mulVecLin) = _
  rw [hcomm, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _
    (LinearEquiv.range b.equivFun.symm)]
  exact b.equivFun.finrank_map_eq (LinearMap.range f)

variable [FiniteDimensional F L]

/-- Characterization of `gabidulinSubmodule F σ k` via vanishing $\sigma$-coefficients in degrees
$\ge k$ (for $k \le [L : F]$). -/
theorem mem_gabidulinSubmodule_iff [IsGalois F L] {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ)
    {k : ℕ} (hk : k ≤ Module.finrank F L) {f : L →ₗ[F] L} :
    f ∈ gabidulinSubmodule F σ k ↔
      ∀ i : Fin (Module.finrank F L), k ≤ i.1 → galoisCoeff F σ hσ f i = 0 := by
  let emb : Fin k ↪ Fin (Module.finrank F L) :=
    ⟨fun j ↦ ⟨j.1, j.2.trans_le hk⟩, fun j₁ j₂ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hbasis : ∀ j : Fin k, (σ ^ (j : ℕ)).toLinearMap =
      galoisEnd F σ (Pi.single (emb j) 1) := by
    classical
    intro j
    ext x
    rw [galoisEnd_apply, Finset.sum_eq_single (emb j)]
    · rw [Pi.single_eq_same, one_mul]
      rfl
    · intro i _ hi
      simp [hi]
    · intro hj
      exact (hj (Finset.mem_univ _)).elim
  constructor
  · intro hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨j, -, rfl⟩ i hi
      classical
      dsimp only
      rw [hbasis j, galoisCoeff_galoisEnd]
      have hne : i ≠ emb j := fun h ↦ by
        have hv : i.1 = j.1 := congrArg Fin.val h
        have := j.2
        omega
      simp [hne]
    · intro _ _
      simp
    · intro f₁ f₂ _ _ hf₁ hf₂ i hi
      simp [map_add, hf₁ i hi, hf₂ i hi]
    · intro a f₁ _ hf₁ i hi
      simp [map_smul, hf₁ i hi]
  · intro hzero
    classical
    rw [← galoisEnd_galoisCoeff F σ hσ f]
    have hsum : galoisCoeff F σ hσ f =
        ∑ j : Fin k, galoisCoeff F σ hσ f (emb j) • Pi.single (emb j) (1 : L) := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
      by_cases hi : i.1 < k
      · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
        · have heq : emb ⟨i.1, hi⟩ = i := Fin.ext rfl
          simp [heq]
        · intro j _ hj
          have hne : i ≠ emb j := fun h ↦ hj (Fin.ext (congrArg Fin.val h).symm)
          simp [hne]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      · rw [hzero i (by omega), eq_comm]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : i ≠ emb j := fun h ↦ hi ((congrArg Fin.val h).symm ▸ j.2)
        simp [hne]
    rw [hsum, map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [map_smul, ← hbasis j]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Set.mem_univ j, rfl⟩)

/-- For $k \le [L : F]$, $\dim_L \mathcal{G}_k(\sigma) = k$. -/
theorem finrank_gabidulinSubmodule_over_top [IsGalois F L] {σ : L ≃ₐ[F] L}
    (hσ : IsCyclicGalGen F σ) {k : ℕ} (hk : k ≤ Module.finrank F L) :
    Module.finrank L (gabidulinSubmodule F σ k) = k := by
  classical
  let emb : Fin k ↪ Fin (Module.finrank F L) :=
    ⟨fun j ↦ ⟨j.1, j.2.trans_le hk⟩, fun j₁ j₂ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hli_coord : LinearIndependent L
      (fun j : Fin k ↦ (Pi.single (emb j) (1 : L) : Fin (Module.finrank F L) → L)) :=
    (Pi.linearIndependent_single_one (Fin (Module.finrank F L)) L).comp emb emb.injective
  have hli : LinearIndependent L (fun j : Fin k ↦ (σ ^ (j : ℕ)).toLinearMap) := by
    have hmap := hli_coord.map' (galoisEnd F σ)
      (LinearMap.ker_eq_bot.mpr hσ.galoisEnd_injective)
    have hfun : (fun j : Fin k ↦ (σ ^ (j : ℕ)).toLinearMap) =
        ⇑(galoisEnd F σ) ∘ fun j : Fin k ↦ Pi.single (emb j) (1 : L) := by
      ext j x
      rw [Function.comp_apply, galoisEnd_apply, Finset.sum_eq_single (emb j)]
      · rw [Pi.single_eq_same, one_mul]; rfl
      · intro i _ hi; simp [hi]
      · intro hj; exact (hj (Finset.mem_univ _)).elim
    rwa [← hfun] at hmap
  have hspan : gabidulinSubmodule F σ k =
      Submodule.span L (Set.range fun j : Fin k ↦ (σ ^ (j : ℕ)).toLinearMap) := by
    dsimp [gabidulinSubmodule]
    rw [Set.image_univ]
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-- For $k \le [L : F]$, $\dim_F \mathcal{G}_k(\sigma) = [L : F] \cdot k$. -/
theorem finrank_gabidulinSubmodule [IsGalois F L] {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ)
    {k : ℕ} (hk : k ≤ Module.finrank F L) :
    Module.finrank F ((gabidulinSubmodule F σ k).restrictScalars F) =
      Module.finrank F L * k := by
  change Module.finrank F (gabidulinSubmodule F σ k) = _
  have : Module.Free L ↥(gabidulinSubmodule F σ k) :=
    Module.Free.of_divisionRing L ↥(gabidulinSubmodule F σ k)
  rw [← Module.finrank_mul_finrank F L (gabidulinSubmodule F σ k),
    finrank_gabidulinSubmodule_over_top hσ hk]

/-- Every nonzero endomorphism in $\mathcal{G}_k(\sigma)$ ($1 \le k \le [L : F]$) has $F$-rank at
least $[L : F] - k + 1$. -/
theorem rank_ge_of_mem_gabidulinSubmodule [IsGalois F L] {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk : k ≤ Module.finrank F L) {f : L →ₗ[F] L}
    (hf : f ∈ gabidulinSubmodule F σ k) (hf_ne : f ≠ 0) :
    Module.finrank F L - k + 1 ≤ Module.finrank F (LinearMap.range f) := by
  have hsupp := (mem_gabidulinSubmodule_iff hσ hk).mp hf
  have hbound := sub_le_finrank_range_of_galoisCoeff_eq_zero hσ (d := k - 1) (by omega) hf_ne
    fun i hi ↦ hsupp i (by omega)
  omega

/-- **MRD property of Delsarte--Gabidulin codes**: over a finite field $F$, for any cyclic Galois
generator $\sigma \in \mathrm{Gal}(L / F)$, any $F$-basis $b$ of $L$, and any $1 \le k \le [L : F]$,
`gabidulinMatrixSubmodule b σ k` is an $F$-linear MRD code of minimum rank distance
$[L : F] - k + 1$. -/
theorem isMRDCode_gabidulinMatrixSubmodule [Finite F] [IsGalois F L] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι F L) {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk : k ≤ Module.finrank F L) :
    IsMRDCode (Module.finrank F L - k + 1)
      (gabidulinMatrixSubmodule b σ k : Set (Matrix ι ι F)) := by
  have hcard_ι : Nat.card ι = Module.finrank F L := by
    rw [Nat.card_eq_fintype_card, Module.finrank_eq_card_basis b]
  rw [isMRDCode_submodule_iff (F₀ := F)]
  refine ⟨by omega, by rw [hcard_ι]; omega, le_rfl, ?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩ hne
    have hf_ne : f ≠ 0 := fun h0 ↦ hne (by simp [h0])
    change Module.finrank F L - k + 1 ≤ (LinearMap.toMatrix b b f).rank
    rw [rank_toMatrix_eq_finrank_range]
    exact rank_ge_of_mem_gabidulinSubmodule hσ hk₁ hk hf hf_ne
  · have hdim_eq : Module.finrank F (gabidulinMatrixSubmodule b σ k) =
        Module.finrank F ((gabidulinSubmodule F σ k).restrictScalars F) :=
      LinearEquiv.finrank_map_eq (LinearMap.toMatrix b b) _
    rw [hdim_eq, finrank_gabidulinSubmodule hσ hk, Module.finrank_self, one_mul, hcard_ι]
    congr 1
    omega

variable (F L) in
/-- The $q$-power Frobenius automorphism $x \mapsto x^{|F|}$ of a finite field extension $L / F$ as
an $F$-algebra equivalence `L ≃ₐ[F] L`. -/
noncomputable def frobeniusAlgEquiv [Finite F] : L ≃ₐ[F] L :=
  let := Fintype.ofFinite F
  have : Finite L := Module.finite_of_finite F
  AlgEquiv.ofBijective (FiniteField.frobeniusAlgHom F L)
    (Finite.injective_iff_bijective.mp
      (RingHom.injective (FiniteField.frobeniusAlgHom F L : L →+* L)))

@[simp] lemma frobeniusAlgEquiv_apply [Finite F] (x : L) :
    frobeniusAlgEquiv F L x = x ^ Nat.card F := by
  let := Fintype.ofFinite F
  change FiniteField.frobeniusAlgHom F L x = _
  rw [FiniteField.frobeniusAlgHom_apply, Nat.card_eq_fintype_card]

@[simp] lemma frobeniusAlgEquiv_pow_apply [Finite F] (m : ℕ) (x : L) :
    (frobeniusAlgEquiv F L ^ m) x = x ^ (Nat.card F ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, frobeniusAlgEquiv_apply, ← pow_mul, mul_comm, pow_succ']

/-- Over finite fields $F \le L$, the $s$-th Frobenius power `frobeniusAlgEquiv F L ^ s` generates
$\mathrm{Gal}(L / F)$ whenever $\gcd(s, [L : F]) = 1$. -/
theorem isCyclicGalGen_frobeniusAlgEquiv_pow [Finite F] [IsGalois F L] {s : ℕ}
    (hs : Nat.Coprime s (Module.finrank F L)) :
    IsCyclicGalGen F (frobeniusAlgEquiv F L ^ s) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have : Finite L := Module.finite_of_finite F
  have : Fintype L := Fintype.ofFinite L
  let φ := frobeniusAlgEquiv F L
  have hdvd : orderOf φ ∣ Module.finrank F L := by
    rw [orderOf_dvd_iff_pow_eq_one]
    ext x
    rw [frobeniusAlgEquiv_pow_apply, AlgEquiv.one_apply,
      ← Module.natCard_eq_pow_finrank (K := F) (V := L), Nat.card_eq_fintype_card,
      FiniteField.pow_card]
  have hle : orderOf φ ≤ Module.finrank F L := Nat.le_of_dvd Module.finrank_pos hdvd
  have hge : Module.finrank F L ≤ orderOf φ := by
    by_contra! hlt
    have hpos : 0 < orderOf φ := orderOf_pos φ
    let P : Polynomial L := Polynomial.X ^ (Nat.card F ^ orderOf φ) - Polynomial.X
    have hdeg : P.natDegree = Nat.card F ^ orderOf φ := by
      have hgt : 1 < Nat.card F ^ orderOf φ :=
        one_lt_pow₀ Finite.one_lt_card hpos.ne'
      dsimp [P]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow _
      · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
        exact hgt
    have hP_ne : P ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.natDegree_zero] at hdeg
      exact (pos_iff_ne_zero.mp (pow_pos (Nat.card_pos (α := F)) _)) hdeg.symm
    have hcard_le : Fintype.card L ≤ P.roots.card := by
      have hsub : (Finset.univ : Finset L) ⊆ P.roots.toFinset := fun x _ ↦ by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
        have hx : (φ ^ orderOf φ) x = x := by rw [pow_orderOf_eq_one, AlgEquiv.one_apply]
        rw [frobeniusAlgEquiv_pow_apply] at hx
        rw [Polynomial.IsRoot.def]
        dsimp [P]
        rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hx, sub_self]
      calc Fintype.card L = (Finset.univ : Finset L).card := Finset.card_univ.symm
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    have hroots_le : P.roots.card ≤ Nat.card F ^ orderOf φ :=
      (Polynomial.card_roots' P).trans_eq hdeg
    have hcardL : Fintype.card L = Nat.card F ^ Module.finrank F L := by
      rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := L)]
    have hlt_pow : Nat.card F ^ orderOf φ < Nat.card F ^ Module.finrank F L :=
      Nat.pow_lt_pow_right Finite.one_lt_card hlt
    omega
  have hord_φ : orderOf φ = Module.finrank F L := le_antisymm hle hge
  have hord_pow : orderOf (φ ^ s) = Module.finrank F L := by
    by_cases hs0 : s = 0
    · subst hs0
      have hn1 : Module.finrank F L = 1 := (Nat.coprime_zero_left _).mp hs
      rw [pow_zero, orderOf_one, hn1]
    · rw [orderOf_pow' φ hs0, hord_φ, hs.symm.gcd_eq_one, Nat.div_one]
  have hcard_eq : Nat.card (Subgroup.zpowers (φ ^ s)) = Nat.card (L ≃ₐ[F] L) := by
    rw [Nat.card_zpowers, hord_pow, IsGalois.card_aut_eq_finrank F L]
  have htop : Subgroup.zpowers (φ ^ s) = ⊤ :=
    Subgroup.eq_top_of_card_eq _ hcard_eq
  intro τ
  rw [htop]
  exact Subgroup.mem_top τ

end GabidulinCodes

/-! ### 5. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Concrete positive witness: over $\mathbb{F}_{2^3} / \mathbb{F}_2$, the Frobenius automorphism is
a cyclic Galois generator and the $k = 2$ Delsarte--Gabidulin matrix code is an MRD code of minimum
rank distance $2$ and $\mathbb{F}_2$-dimension $6$. -/
theorem exists_gabidulinMatrixSubmodule_mrd_f2_deg3 :
    let L := GaloisField 2 3
    ∃ σ : L ≃ₐ[ZMod 2] L, IsCyclicGalGen (ZMod 2) σ ∧
      ∃ b : Module.Basis (Fin 3) (ZMod 2) L,
        IsMRDCode 2 (gabidulinMatrixSubmodule b σ 2 : Set (Matrix (Fin 3) (Fin 3) (ZMod 2))) ∧
          Module.finrank (ZMod 2) (gabidulinMatrixSubmodule b σ 2) = 6 := by
  dsimp only
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 :=
    GaloisField.finrank 2 (by decide)
  have hcop : Nat.Coprime 1 (Module.finrank (ZMod 2) (GaloisField 2 3)) := by
    rw [hfin]; decide
  let σ : GaloisField 2 3 ≃ₐ[ZMod 2] GaloisField 2 3 :=
    frobeniusAlgEquiv (ZMod 2) (GaloisField 2 3) ^ 1
  have hσ : IsCyclicGalGen (ZMod 2) σ := isCyclicGalGen_frobeniusAlgEquiv_pow hcop
  let b0 := Module.finBasis (ZMod 2) (GaloisField 2 3)
  let b : Module.Basis (Fin 3) (ZMod 2) (GaloisField 2 3) :=
    b0.reindex (finCongr hfin)
  refine ⟨σ, hσ, b, ?_, ?_⟩
  · have hmrd := isMRDCode_gabidulinMatrixSubmodule b hσ (k := 2) (by decide) (by omega)
    rwa [hfin] at hmrd
  · have hdim : Module.finrank (ZMod 2) (gabidulinMatrixSubmodule b σ 2) =
        Module.finrank (ZMod 2) ((gabidulinSubmodule (ZMod 2) σ 2).restrictScalars (ZMod 2)) :=
      LinearEquiv.finrank_map_eq (LinearMap.toMatrix b b) _
    rw [hdim, finrank_gabidulinSubmodule hσ (by omega), hfin]

/-- Concrete negative witness: over $\mathbb{F}_{2^4} / \mathbb{F}_2$, the squared Frobenius
automorphism $x \mapsto x^4$ has order $2 < 4$ and is *not* a cyclic Galois generator. -/
theorem not_isCyclicGalGen_frobenius_sq_f2_deg4 :
    ¬ IsCyclicGalGen (ZMod 2)
      (frobeniusAlgEquiv (ZMod 2) (GaloisField 2 4) ^ 2) := by
  intro hgen
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 4) = 4 :=
    GaloisField.finrank 2 (by decide)
  have hord := hgen.orderOf_eq_finrank
  rw [hfin] at hord
  let φ := frobeniusAlgEquiv (ZMod 2) (GaloisField 2 4)
  have hφ : IsCyclicGalGen (ZMod 2) (φ ^ 1) :=
    isCyclicGalGen_frobeniusAlgEquiv_pow (by rw [hfin]; decide)
  have hord_φ : orderOf φ = 4 := by
    have h := hφ.orderOf_eq_finrank
    rwa [pow_one, hfin] at h
  let ψ := φ ^ 2
  have hsq : ψ ^ 2 = 1 := by
    change (φ ^ 2) ^ 2 = 1
    rw [← pow_mul, show 2 * 2 = orderOf φ from hord_φ.symm, pow_orderOf_eq_one]
  have hdvd : orderOf ψ ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hsq
  rw [hord] at hdvd
  omega

end Witnesses

end PaperLib.RankMetric
