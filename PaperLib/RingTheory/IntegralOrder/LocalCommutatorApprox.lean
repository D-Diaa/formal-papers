module

public import Mathlib.GroupTheory.Commutator.Basic
public import PaperLib.RingTheory.IntegralOrder.LocalMaximalOrder

import Mathlib.FieldTheory.Finite.Basic
import PaperLib.Algebra.CentralSimple.ReducedTrace
import PaperLib.RingTheory.IntegralOrder.LocalMatrixCommutator
import TauCeti.FieldTheory.Galois.Hilbert90
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Tower
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import TauCeti.NumberTheory.LocalField.Norm.Basic
import TauCeti.NumberTheory.LocalField.Norm.Unramified.Basic
import TauCeti.NumberTheory.LocalField.Unramified.Existence
import TauCeti.NumberTheory.LocalField.Unramified.Frobenius

/-!
# Local Nakayama–Matsushima Commutator Approximation

Over a nonarchimedean local field `E` of characteristic zero, this module proves the local
Nakayama–Matsushima commutator approximation theorem under standard Lean axioms: for every
finite-dimensional central simple `E`-algebra `A`, every `𝒪[E]`-order `Λ ⊆ A`, every norm-one unit
`g : Aˣ` (`reducedNorm E A g = 1`), and every `k : ℕ`, there exists a commutator
`c ∈ commutator Aˣ` such that `c - g ∈ 𝓂[E] ^ k • Λ`.

## Main results

- `PaperLib.IntegralOrder.exists_commutator_mul_mem_pow_local`: local Nakayama–Matsushima
  commutator approximation `SL₁(E, A) ⊆ closure [Aˣ, Aˣ]`.

## References

- T. Nakayama and Y. Matsushima, *Über die multiplikative Gruppe einer $p$-adischen
  Divisionsalgebra*, Proc. Imp. Acad. Tokyo 19 (1943), 622–628.
- I. Reiner, *Maximal Orders*, London Mathematical Society Monographs, New Series 28,
  Oxford University Press, 2003, §§12–18.
-/

public section

open Module Submodule Polynomial
open TauCeti TauCeti.Algebra TauCeti.IntegralOrder
open scoped ValuativeRel IsLocalRing Matrix commutatorElement IntermediateField TensorProduct

namespace PaperLib.IntegralOrder

universe u v

/-! ### Part 1: Reduced Norm, Reduced Trace, and Additive Hilbert 90 Helpers -/
section ReducedNormTraceHelpers

private lemma exists_sub_apply_eq_of_trace_eq_zero
    {k K : Type*} [Field k] [Finite k] [Field K] [Finite K] [Algebra k K]
    (τ : K ≃ₐ[k] K) (hτ : ∀ σ : K ≃ₐ[k] K, σ ∈ Subgroup.zpowers τ)
    {a : K} (ha : Algebra.trace k K a = 0) :
    ∃ b : K, b - τ b = a := by
  let f : K →ₗ[k] K := LinearMap.id - τ.toLinearMap
  have hle : LinearMap.range f ≤ LinearMap.ker (Algebra.trace k K) := by
    rintro _ ⟨b, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_sub]
    change Algebra.trace k K b - Algebra.trace k K (τ b) = 0
    rw [Algebra.trace_eq_of_algEquiv (e := τ) b, sub_self]
  have hker_le : LinearMap.ker f ≤ LinearMap.range (Algebra.linearMap k K) := by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hx
    have hτx : τ x = x := hx.symm
    have hfix : ∀ σ : K ≃ₐ[k] K, σ x = x := fun σ ↦ by
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hτ σ)
      induction m using Int.induction_on with
      | zero => simp
      | succ j ih => rw [zpow_add_one]; change (τ ^ (j : ℤ)) (τ x) = x; rw [hτx, ih]
      | pred j ih =>
        rw [zpow_sub_one]; change (τ ^ (-(j : ℤ))) (τ⁻¹ x) = x
        rw [τ.injective (by simp [hτx] : τ (τ⁻¹ x) = τ x), ih]
    have hx_mem : x ∈ IntermediateField.fixedField (⊤ : Subgroup (K ≃ₐ[k] K)) :=
      fun ⟨σ, _⟩ ↦ hfix σ
    rw [IsGalois.fixedField_top] at hx_mem
    exact IntermediateField.mem_bot.mp hx_mem
  have hfin_ker : finrank k (LinearMap.ker f) ≤ 1 :=
    (Submodule.finrank_mono hker_le).trans <| (LinearMap.finrank_range_le _).trans (by simp)
  have hfin_f := LinearMap.finrank_range_add_finrank_ker f
  have hfin_tr := LinearMap.finrank_range_add_finrank_ker (Algebra.trace k K)
  have htr_range : finrank k (LinearMap.range (Algebra.trace k K)) = 1 := by
    rw [LinearMap.range_eq_top.mpr (Algebra.trace_surjective k K), finrank_top, Module.finrank_self]
  have heq : LinearMap.range f = LinearMap.ker (Algebra.trace k K) :=
    Submodule.eq_of_le_of_finrank_eq hle (le_antisymm (Submodule.finrank_mono hle) (by omega))
  have ha_mem : a ∈ LinearMap.range f := heq.symm ▸ (LinearMap.mem_ker.mpr ha)
  exact ha_mem

private lemma reducedNorm_one_add_smul
    {E D : Type*} [Field E] [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D]
    [FiniteDimensional E D] {t : E} (ht : t ≠ 0) (a : D) :
    reducedNorm E D (1 + t • a) = (-t) ^ deg E D * (reducedCharpoly E a).eval (-t⁻¹) := by
  let Ω := SeparableClosure E
  obtain ⟨Ψ⟩ := IsSimpleRing.nonempty_algEquiv_matrix_baseChange_of_isSepClosed E Ω D
  let tΩ : Ω := algebraMap E Ω t
  have htΩ : tΩ ≠ 0 := (map_ne_zero_iff (algebraMap E Ω) (algebraMap E Ω).injective).mpr ht
  apply RingHom.injective (algebraMap E Ω)
  rw [algebraMap_reducedNorm_eq_det E Ψ (1 + t • a), map_mul, map_pow, map_neg,
    ← Polynomial.eval_map_apply, map_reducedCharpoly_eq_charpoly E Ψ a, map_neg, map_inv₀,
    Matrix.eval_charpoly]
  have hdet : (-tΩ) ^ deg E D * (Matrix.scalar (Fin (deg E D)) (-tΩ⁻¹) - Ψ (1 ⊗ₜ[E] a)).det =
      ((-tΩ) • (Matrix.scalar (Fin (deg E D)) (-tΩ⁻¹) - Ψ (1 ⊗ₜ[E] a))).det := by
    rw [Matrix.det_smul, Fintype.card_fin]
  rw [hdet]; congr 1
  have h1 : Ψ (1 ⊗ₜ[E] (1 + t • a)) = 1 + tΩ • Ψ (1 ⊗ₜ[E] a) := by
    have htm : (1 : Ω) ⊗ₜ[E] (1 + t • a) = (1 : Ω ⊗[E] D) + tΩ • ((1 : Ω) ⊗ₜ[E] a) := by
      rw [TensorProduct.tmul_add, TensorProduct.tmul_smul]; congr 1
      change t • ((1 : Ω) ⊗ₜ[E] a) = tΩ • ((1 : Ω) ⊗ₜ[E] a)
      rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
      change tΩ ⊗ₜ[E] a = tΩ • ((1 : Ω) ⊗ₜ[E] a)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [htm, map_add, map_one, map_smul]
  rw [h1, smul_sub, neg_smul, neg_smul, sub_neg_eq_add]
  congr 1; ext i j; by_cases hij : i = j
  · subst hij; simp [Matrix.scalar_apply, mul_inv_cancel₀ htΩ]
  · simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

private lemma exists_localField_algHom_of_mem_local
    {E : Type u} {D : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [DivisionRing D] [Algebra E D] [FiniteDimensional E D] (x : D) :
    ∃ (L : Type v) (_ : Field L) (_ : ValuativeRel L) (_ : TopologicalSpace L)
      (_ : IsNonarchimedeanLocalField L) (_ : Algebra E L) (_ : ValuativeExtension E L)
      (_ : FiniteDimensional E L) (ι : L →ₐ[E] D) (xL : L), ι xL = x := by
  classical
  let S := Algebra.adjoin E ({x} : Set D)
  have hcomm : ∀ a b : S, a * b = b * a := fun a b ↦ Subtype.ext (by
    change (a : D) * (b : D) = (b : D) * (a : D)
    have hcx : ∀ z ∈ S, z * x = x * z := fun z hz ↦
      Algebra.adjoin_induction (fun w hw ↦ by rw [Set.mem_singleton_iff.mp hw])
        (fun r ↦ Algebra.commutes r x) (fun _ _ _ _ hu hv ↦ by rw [add_mul, mul_add, hu, hv])
        (fun _ _ _ _ hu hv ↦ by rw [mul_assoc, hv, ← mul_assoc, hu, mul_assoc]) hz
    exact Algebra.adjoin_induction
      (fun w hw ↦ by rw [Set.mem_singleton_iff.mp hw]; exact (hcx b.1 b.2).symm)
      (fun r ↦ Algebra.commutes r b.1) (fun _ _ _ _ hu hv ↦ by rw [add_mul, mul_add, hu, hv])
      (fun _ _ _ _ hu hv ↦ by rw [mul_assoc, hv, ← mul_assoc, hu, mul_assoc]) a.2)
  have hinv_ex : ∀ a : S, a ≠ 0 → ∃ b : S, a * b = 1 := fun a ha ↦
    (LinearMap.injective_iff_surjective (f := LinearMap.mulLeft E a)).mp (fun u v huv ↦ by
      change a * u = a * v at huv
      have h0D : (a : D) * ((u - v : S) : D) = 0 := by
        have hS : a * (u - v) = 0 := by rw [mul_sub, sub_eq_zero]; exact huv
        exact congrArg Subtype.val hS
      exact sub_eq_zero.mp (Subtype.ext ((mul_eq_zero.mp h0D).resolve_left
        (fun h ↦ ha (Subtype.ext h))))) 1
  let invFun : S → S := fun a ↦ if h : a = 0 then 0 else Classical.choose (hinv_ex a h)
  let _ : Inv S := ⟨invFun⟩
  let _ : Div S := ⟨fun a b ↦ a * b⁻¹⟩
  let _ : Field S :=
    { S.toRing with
      mul_comm := hcomm
      exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩
      inv := invFun
      div_eq_mul_inv := fun _ _ ↦ rfl
      mul_inv_cancel := fun a ha ↦ by
        simp only [invFun, dite_eq_right, ha, not_false_eq_true]
        exact Classical.choose_spec (hinv_ex a ha)
      inv_zero := by simp [invFun]
      nnratCast := NNRat.castRec
      nnratCast_def := fun _ ↦ rfl
      nnqsmul := fun q a ↦ NNRat.castRec q * a
      nnqsmul_def := fun _ _ ↦ rfl
      ratCast := Rat.castRec
      ratCast_def := fun _ ↦ rfl
      qsmul := fun q a ↦ Rat.castRec q * a
      qsmul_def := fun _ _ ↦ rfl }
  let L : IntermediateField E S := ⊤
  let _ := TauCeti.finiteIntermediateFieldValuativeRel E S L
  let _ := TauCeti.finiteIntermediateFieldTopology E S L
  have _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E S L
  have _ := TauCeti.finiteIntermediateField_valuativeExtension E S L
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, S.val.comp IntermediateField.topEquiv.toAlgHom,
    ⟨⟨x, Algebra.self_mem_adjoin_singleton E x⟩, trivial⟩, rfl⟩

private lemma map_residue_eq_X_pow_of_splits_roots_mem
    {E K : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra E K] [ValuativeExtension E K]
    {Q : 𝒪[E][X]} (hQ_mon : Q.Monic) (hQ_splits : (Q.map (algebraMap 𝒪[E] K)).Splits)
    (hroot : ∀ r ∈ (Q.map (algebraMap 𝒪[E] K)).roots,
      ∃ hr : r ∈ 𝒪[K], (⟨r, hr⟩ : 𝒪[K]) ∈ 𝓂[K]) :
    Q.map (IsLocalRing.residue 𝒪[E]) = X ^ Q.natDegree := by
  let rootsO : Multiset 𝒪[K] := (Q.map (algebraMap 𝒪[E] K)).roots.attach.map
    fun r ↦ ⟨r.1, (hroot r.1 r.2).1⟩
  have hQ_prod : Q.map (algebraMap 𝒪[E] 𝒪[K]) = (rootsO.map fun r ↦ X - C r).prod := by
    apply Polynomial.map_injective (algebraMap 𝒪[K] K) Subtype.val_injective
    rw [Polynomial.map_map, Polynomial.map_multiset_prod, Multiset.map_map]
    have hcomp : (algebraMap 𝒪[K] K).comp (algebraMap 𝒪[E] 𝒪[K]) = algebraMap 𝒪[E] K := rfl
    rw [hcomp]
    have hsp := hQ_splits.eq_prod_roots
    rw [(hQ_mon.map _).leadingCoeff, map_one, one_mul] at hsp
    rw [hsp]; congr 1
    simp only [rootsO, Multiset.map_map, Function.comp_def, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C]
    have hmap : Multiset.map (fun x : {r // r ∈ (Q.map (algebraMap 𝒪[E] K)).roots} ↦ X - C x.1)
        (Q.map (algebraMap 𝒪[E] K)).roots.attach =
        Multiset.map (fun x : K ↦ X - C x) (Q.map (algebraMap 𝒪[E] K)).roots := by
      change Multiset.map ((fun x : K ↦ X - C x) ∘ Subtype.val)
        (Q.map (algebraMap 𝒪[E] K)).roots.attach = _
      rw [← Multiset.map_map, Multiset.attach_map_val]
    exact hmap.symm
  apply Polynomial.map_injective (algebraMap 𝓀[E] 𝓀[K]) (algebraMap 𝓀[E] 𝓀[K]).injective
  rw [Polynomial.map_map, Polynomial.map_pow, Polynomial.map_X]
  have hcomm_res : (algebraMap 𝓀[E] 𝓀[K]).comp (IsLocalRing.residue 𝒪[E]) =
      (IsLocalRing.residue 𝒪[K]).comp (algebraMap 𝒪[E] 𝒪[K]) := by ext r; simp
  rw [hcomm_res, ← Polynomial.map_map, hQ_prod, Polynomial.map_multiset_prod, Multiset.map_map]
  have hzero : Multiset.map ((Polynomial.map (IsLocalRing.residue 𝒪[K])) ∘ fun r ↦ X - C r)
      rootsO = Multiset.replicate (Multiset.card rootsO) X := by
    rw [Multiset.eq_replicate]
    refine ⟨by simp, fun p hp ↦ ?_⟩
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hp
    obtain ⟨r', hr', rfl⟩ := Multiset.mem_map.mp hr
    simp only [Function.comp_def, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rw [(IsLocalRing.residue_eq_zero_iff _).mpr (hroot r'.1 r'.2).2, map_zero, sub_zero]
  rw [hzero, Multiset.prod_replicate]
  have hinj : Function.Injective (algebraMap 𝒪[E] K) :=
    (algebraMap E K).injective.comp (Subtype.val_injective (p := (· ∈ 𝒪[E])))
  have hcard : Multiset.card rootsO = Q.natDegree := by
    simp only [rootsO, Multiset.card_map, Multiset.card_attach]
    rw [← Polynomial.Splits.natDegree_eq_card_roots hQ_splits,
      Polynomial.natDegree_map_eq_of_injective hinj]
  rw [hcard]

private lemma aeval_reversed_poly {R F' : Type*} [CommRing R] [Field F'] [Algebra R F']
    (g : R[X]) {t : F'} (ht : t ≠ 0) :
    Polynomial.aeval t (∑ k ∈ Finset.range (g.natDegree + 1), C (g.coeff (g.natDegree - k)) * X ^ k)
      = t ^ g.natDegree * Polynomial.aeval t⁻¹ g := by
  set n := g.natDegree
  simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum,
    ← Finset.sum_range_reflect (fun k ↦ algebraMap R F' (g.coeff (n - k)) * t ^ k) (n + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub1 : n + 1 - 1 - k = n - k := by omega
  rw [hsub1, Nat.sub_sub_self hkn]
  have hpow : t ^ n * (t⁻¹) ^ k = t ^ (n - k) := by
    rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero k ht), ← pow_add, Nat.sub_add_cancel hkn]
  calc algebraMap R F' (g.coeff k) * t ^ (n - k)
      = algebraMap R F' (g.coeff k) * (t ^ n * (t⁻¹) ^ k) := by rw [hpow]
    _ = t ^ n * ((g.coeff k) • (t⁻¹) ^ k) := by rw [Algebra.smul_def]; ring

private lemma exists_reducedCharpoly_lift_of_mem_order
    {E : Type u} {D : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D]
    [FiniteDimensional E D] {x : localDivisionOrder E D} :
    ∃ P : 𝒪[E][X], P.Monic ∧ P.map (algebraMap 𝒪[E] E) = reducedCharpoly E x.1 := by
  obtain ⟨L, _, _, _, _, _, _, _, ι, xL, hxL_eq⟩ :=
    exists_localField_algHom_of_mem_local (E := E) x.1
  have _ : Algebra.IsAlgebraic E L := Algebra.IsAlgebraic.of_finite E L
  have hxL_int : IsIntegral 𝒪[E] xL :=
    (isIntegral_algHom_iff (ι.restrictScalars 𝒪[E]) ι.injective).mp
      (hxL_eq.symm ▸ (mem_localDivisionOrder_iff_isIntegral x.1).mp x.2)
  have hxL_mem : xL ∈ 𝒪[L] := by rw [TauCeti.integerRing_eq_integralClosure E L]; exact hxL_int
  let xO : 𝒪[L] := ⟨xL, hxL_mem⟩
  have hxO_int : IsIntegral 𝒪[E] xO := Algebra.IsIntegral.isIntegral xO
  let _ : IsScalarTower 𝒪[E] E L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : IsScalarTower 𝒪[E] 𝒪[L] L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  refine ⟨minpoly 𝒪[E] xO ^ (deg E D / (minpoly E xL).natDegree), (minpoly.monic hxO_int).pow _, ?_⟩
  rw [Polynomial.map_pow, ← hxL_eq, reducedCharpoly_algHom_subfield_minpoly E ι xL,
    ← minpoly.isIntegrallyClosed_eq_field_fractions E L hxO_int]
  rfl

private lemma root_mem_maximalIdeal_of_mem_localDivisionMaximalIdeal
    {E : Type u} {D L K : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D]
    [FiniteDimensional E D] [Field L] [Algebra E L] [FiniteDimensional E L]
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra E K] [ValuativeExtension E K] [FiniteDimensional E K]
    {y : localDivisionOrder E D} (hy : y ∈ localDivisionMaximalIdeal E D)
    (ι : L →ₐ[E] D) {yL : L} (hyL_eq : ι yL = y.1) {Q : 𝒪[E][X]} (hQ_mon : Q.Monic)
    (hQ_map : Q.map (algebraMap 𝒪[E] E) = minpoly E yL)
    {r : K} (hr_root : r ∈ (Q.map (algebraMap 𝒪[E] K)).roots) :
    ∃ hr : r ∈ 𝒪[K], (⟨r, hr⟩ : 𝒪[K]) ∈ 𝓂[K] := by
  have _ : Algebra.IsAlgebraic E L := Algebra.IsAlgebraic.of_finite E L
  have _ : Algebra.IsAlgebraic E K := Algebra.IsAlgebraic.of_finite E K
  let _ : IsScalarTower 𝒪[E] E L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : IsScalarTower 𝒪[E] E K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hr_eval : Polynomial.aeval r Q = 0 := by
    rw [Polynomial.mem_roots (hQ_mon.map _).ne_zero] at hr_root
    simpa [Polynomial.aeval_def, Polynomial.eval_map] using hr_root
  have hr_O : r ∈ 𝒪[K] := by
    rw [TauCeti.integerRing_eq_integralClosure E K]; exact ⟨Q, hQ_mon, hr_eval⟩
  refine ⟨hr_O, ?_⟩; by_contra hr_nmem
  obtain ⟨uK, huK⟩ : IsUnit (⟨r, hr_O⟩ : 𝒪[K]) := by
    rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hr_nmem
  have hr_ne0 : r ≠ 0 := fun h0 ↦ uK.ne_zero (Subtype.ext (by rw [huK]; exact h0))
  have hrinv_int : IsIntegral 𝒪[E] r⁻¹ := by
    have hrinv_mem : r⁻¹ ∈ 𝒪[K] := by
      have h1 : (((uK⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) : K) = r⁻¹ := by
        apply mul_left_cancel₀ hr_ne0
        have hval := congrArg Subtype.val (Units.mul_inv uK)
        change ((uK : 𝒪[K]) : K) * (((uK⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) : K) = 1 at hval
        rw [huK] at hval; rw [hval, mul_inv_cancel₀ hr_ne0]
      rw [← h1]; exact ((uK⁻¹ : 𝒪[K]ˣ) : 𝒪[K]).2
    exact (SetLike.ext_iff.mp (TauCeti.integerRing_eq_integralClosure E K) r⁻¹).mp hrinv_mem
  obtain ⟨g, hg_mon, hg_eval⟩ := hrinv_int
  let h : 𝒪[E][X] := ∑ k ∈ Finset.range (g.natDegree + 1), C (g.coeff (g.natDegree - k)) * X ^ k
  have hr_ev_min : Polynomial.aeval r (minpoly E yL) = 0 := by
    rw [← hQ_map, Polynomial.aeval_map_algebraMap]; exact hr_eval
  have hr_min : minpoly E r = minpoly E yL :=
    (minpoly.eq_of_irreducible_of_monic
      (minpoly.irreducible (Algebra.IsAlgebraic.isAlgebraic yL).isIntegral)
      hr_ev_min (minpoly.monic (Algebra.IsAlgebraic.isAlgebraic yL).isIntegral)).symm
  have hdvd : minpoly E yL ∣ h.map (algebraMap 𝒪[E] E) := by
    rw [← hr_min]; refine minpoly.dvd E r ?_
    rw [Polynomial.aeval_map_algebraMap, aeval_reversed_poly g hr_ne0, Polynomial.aeval_def,
      hg_eval, mul_zero]
  have hyL_ne0 : yL ≠ 0 := fun h0 ↦ by
    rw [h0, minpoly.zero, Polynomial.aeval_X] at hr_ev_min; exact hr_ne0 hr_ev_min
  have hyL_eval : Polynomial.aeval yL⁻¹ g = 0 := by
    have h0 : Polynomial.aeval yL (h.map (algebraMap 𝒪[E] E)) = 0 := by
      obtain ⟨q, hq⟩ := hdvd; rw [hq, map_mul, minpoly.aeval, zero_mul]
    rw [Polynomial.aeval_map_algebraMap, aeval_reversed_poly g hyL_ne0] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero g.natDegree hyL_ne0)
  have hyinv_mem : y.1⁻¹ ∈ localDivisionOrder E D := by
    rw [mem_localDivisionOrder_iff_isIntegral, ← hyL_eq, ← map_inv₀ ι]
    exact IsIntegral.map (ι.restrictScalars 𝒪[E]) ⟨g, hg_mon, hyL_eval⟩
  have hy_ne0 : y.1 ≠ 0 := fun h0 ↦
    hyL_ne0 (ι.injective (by change ι yL = ι 0; rw [hyL_eq, map_zero]; exact h0))
  exact ((isUnit_localDivisionOrder_iff_notMem_maximalIdeal y).mp
    ⟨⟨y, ⟨y.1⁻¹, hyinv_mem⟩, Subtype.ext (mul_inv_cancel₀ hy_ne0),
      Subtype.ext (inv_mul_cancel₀ hy_ne0)⟩, rfl⟩) hy

private lemma reducedTrace_and_reducedNorm_one_add_of_mem_maximalIdeal
    {E : Type u} {D : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D]
    [FiniteDimensional E D] {y : localDivisionOrder E D} (hy : y ∈ localDivisionMaximalIdeal E D) :
    (∃ htr : reducedTrace E D y.1 ∈ 𝒪[E], (⟨reducedTrace E D y.1, htr⟩ : 𝒪[E]) ∈ 𝓂[E]) ∧
      ((⟨reducedNorm E D (1 + y.1),
        (mem_localDivisionOrder_iff_reducedNorm_mem _).mp
          ((localDivisionOrder E D).add_mem (localDivisionOrder E D).one_mem y.2)⟩ : 𝒪[E]) - 1 ∈
        𝓂[E]) := by
  obtain ⟨L, _, _, _, _, _, _, _, ι, yL, hyL_eq⟩ :=
    exists_localField_algHom_of_mem_local (E := E) y.1
  have _ : Algebra.IsAlgebraic E L := Algebra.IsAlgebraic.of_finite E L
  have hyL_int : IsIntegral 𝒪[E] yL :=
    (isIntegral_algHom_iff (ι.restrictScalars 𝒪[E]) ι.injective).mp
      (hyL_eq.symm ▸ (mem_localDivisionOrder_iff_isIntegral y.1).mp y.2)
  have hyL_mem : yL ∈ 𝒪[L] := by rw [TauCeti.integerRing_eq_integralClosure E L]; exact hyL_int
  let yO : 𝒪[L] := ⟨yL, hyL_mem⟩
  have hyO_int : IsIntegral 𝒪[E] yO := Algebra.IsIntegral.isIntegral yO
  let _ : IsScalarTower 𝒪[E] E L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : IsScalarTower 𝒪[E] 𝒪[L] L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let Q : 𝒪[E][X] := minpoly 𝒪[E] yO
  have hQ_mon : Q.Monic := minpoly.monic hyO_int
  have hQ_map : Q.map (algebraMap 𝒪[E] E) = minpoly E yL :=
    (minpoly.isIntegrallyClosed_eq_field_fractions E L hyO_int).symm
  have hQ_deg : Q.natDegree = (minpoly E yL).natDegree := by
    rw [← hQ_map, Polynomial.natDegree_map_eq_of_injective Subtype.val_injective]
  have hdiv_mul : (minpoly E yL).natDegree * (deg E D / (minpoly E yL).natDegree) = deg E D := by
    have h1 : (minpoly E yL).natDegree ∣ finrank E L := by
      rw [← IntermediateField.adjoin.finrank (K := E)
        (Algebra.IsAlgebraic.isAlgebraic yL).isIntegral]
      exact ⟨finrank E⟮yL⟯ L, (Module.finrank_mul_finrank E E⟮yL⟯ L).symm⟩
    exact Nat.mul_div_cancel' (dvd_trans h1 (finrank_dvd_deg_of_algHom E ι))
  let K0 := (minpoly E yL).SplittingField
  let K : IntermediateField E K0 := ⊤
  let _ := TauCeti.finiteIntermediateFieldValuativeRel E K0 K
  let _ := TauCeti.finiteIntermediateFieldTopology E K0 K
  have _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E K0 K
  have _ := TauCeti.finiteIntermediateField_valuativeExtension E K0 K
  have hQ_splits : (Q.map (algebraMap 𝒪[E] K)).Splits := by
    have h1 : Q.map (algebraMap 𝒪[E] K) = (Q.map (algebraMap 𝒪[E] E)).map (algebraMap E K) := by
      rw [Polynomial.map_map]; rfl
    rw [h1, hQ_map]
    have heq : (minpoly E yL).map (algebraMap E K) =
        ((minpoly E yL).map (algebraMap E K0)).map IntermediateField.topEquiv.symm.toRingHom := by
      rw [Polynomial.map_map]; rfl
    rw [heq]; exact (Polynomial.SplittingField.splits (minpoly E yL)).map _
  have hQ_res : Q.map (IsLocalRing.residue 𝒪[E]) = X ^ Q.natDegree :=
    map_residue_eq_X_pow_of_splits_roots_mem hQ_mon hQ_splits fun r hr ↦
      root_mem_maximalIdeal_of_mem_localDivisionMaximalIdeal hy ι hyL_eq hQ_mon hQ_map hr
  let P : 𝒪[E][X] := Q ^ (deg E D / (minpoly E yL).natDegree)
  have hP_map : P.map (algebraMap 𝒪[E] E) = reducedCharpoly E y.1 := by
    rw [Polynomial.map_pow, hQ_map, ← hyL_eq, reducedCharpoly_algHom_subfield_minpoly E ι yL]
  have hP_res : P.map (IsLocalRing.residue 𝒪[E]) = X ^ deg E D := by
    rw [Polynomial.map_pow, hQ_res, ← pow_mul, hQ_deg, hdiv_mul]
  have hd_pos : 0 < deg E D := deg_pos E D
  have htr_eq : algebraMap 𝒪[E] E (-P.coeff (deg E D - 1)) = reducedTrace E D y.1 := by
    rw [map_neg, ← Polynomial.coeff_map, hP_map, coeff_reducedCharpoly_deg_sub_one, neg_neg]
  have htr_mem : reducedTrace E D y.1 ∈ 𝒪[E] := htr_eq ▸ (-P.coeff (deg E D - 1)).2
  have htr_m : (⟨reducedTrace E D y.1, htr_mem⟩ : 𝒪[E]) ∈ 𝓂[E] := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    have hsub : (⟨reducedTrace E D y.1, htr_mem⟩ : 𝒪[E]) = -P.coeff (deg E D - 1) :=
      Subtype.ext htr_eq.symm
    rw [hsub, map_neg, ← Polynomial.coeff_map, hP_res, Polynomial.coeff_X_pow]
    have hne : deg E D - 1 ≠ deg E D := by omega
    simp [hne]
  refine ⟨⟨htr_mem, htr_m⟩, ?_⟩
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_one, sub_eq_zero]
  have hnr_O : (⟨reducedNorm E D (1 + y.1),
      (mem_localDivisionOrder_iff_reducedNorm_mem _).mp
        ((localDivisionOrder E D).add_mem (localDivisionOrder E D).one_mem y.2)⟩ : 𝒪[E]) =
      (-1 : 𝒪[E]) ^ deg E D * P.eval (-1) := by
    apply Subtype.ext
    have h1 := reducedNorm_one_add_smul (E := E) (t := (1 : E)) one_ne_zero y.1
    rw [one_smul, inv_one] at h1
    change reducedNorm E D (1 + y.1) =
      algebraMap 𝒪[E] E ((-1 : 𝒪[E]) ^ deg E D * P.eval (-1))
    rw [h1, map_mul, map_pow, map_neg, map_one, ← Polynomial.eval_map_apply, hP_map]; simp
  rw [hnr_O, map_mul, map_pow, map_neg, map_one, ← Polynomial.eval_map_apply, hP_res,
    Polynomial.eval_pow, Polynomial.eval_X, ← mul_pow]; simp

private lemma reducedTrace_mem_maximalIdeal_of_reducedNorm_one_add_pow
    {E : Type u} {D : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D]
    [FiniteDimensional E D] {ϖ : 𝒪[E]} (hϖ : Irreducible ϖ) {s : ℕ} (hs : 1 ≤ s)
    {a : localDivisionOrder E D} (hnr : reducedNorm E D (1 + ((ϖ : E) ^ s) • a.1) = 1) :
    ∃ htr : reducedTrace E D a.1 ∈ 𝒪[E], (⟨reducedTrace E D a.1, htr⟩ : 𝒪[E]) ∈ 𝓂[E] := by
  obtain ⟨P, hP_mon, hP_map⟩ := exists_reducedCharpoly_lift_of_mem_order (E := E) (x := a)
  let d := deg E D
  have hd_pos : 0 < d := deg_pos E D
  have hP_deg : P.natDegree = d := by
    have h1 := congrArg Polynomial.natDegree hP_map
    rwa [Polynomial.natDegree_map_eq_of_injective Subtype.val_injective,
      natDegree_reducedCharpoly] at h1
  have htr_eq : algebraMap 𝒪[E] E (-P.coeff (d - 1)) = reducedTrace E D a.1 := by
    rw [map_neg, ← Polynomial.coeff_map, hP_map, coeff_reducedCharpoly_deg_sub_one, neg_neg]
  have htr_mem : reducedTrace E D a.1 ∈ 𝒪[E] := htr_eq ▸ (-P.coeff (d - 1)).2
  refine ⟨htr_mem, ?_⟩
  have hpowE : (ϖ : E) ^ s ≠ 0 := pow_ne_zero s fun h ↦ hϖ.ne_zero (Subtype.ext h)
  have hsumO : (1 : 𝒪[E]) = ∑ j ∈ Finset.range (d + 1),
      P.coeff j * (-1 : 𝒪[E]) ^ (d - j) * (ϖ ^ s) ^ (d - j) := by
    apply Subtype.ext
    change (1 : E) = ((∑ j ∈ Finset.range (d + 1),
      P.coeff j * (-1 : 𝒪[E]) ^ (d - j) * (ϖ ^ s) ^ (d - j) : 𝒪[E]) : E)
    rw [← hnr, reducedNorm_one_add_smul hpowE a.1, ← hP_map, Polynomial.eval_map,
      Polynomial.eval₂_eq_sum_range, hP_deg, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : ((ϖ : E) ^ s) ^ d * (((ϖ : E) ^ s)⁻¹) ^ j = ((ϖ : E) ^ s) ^ (d - j) := by
      rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero j hpowE), ← pow_add, Nat.sub_add_cancel hjd]
    have hsign : (-1 : E) ^ d * (-1 : E) ^ j = (-1 : E) ^ (d - j) := by
      have h3 : (-1 : E) ^ d = (-1 : E) ^ (d - j) * (-1 : E) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hjd]
      rw [h3, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    have hneg : (-(ϖ : E) ^ s) ^ d * (-((ϖ : E) ^ s)⁻¹) ^ j =
        (-1 : E) ^ (d - j) * ((ϖ : E) ^ s) ^ (d - j) := by
      rw [neg_eq_neg_one_mul ((ϖ : E) ^ s), neg_eq_neg_one_mul (((ϖ : E) ^ s)⁻¹), mul_pow, mul_pow]
      calc (-1 : E) ^ d * ((ϖ : E) ^ s) ^ d * ((-1 : E) ^ j * (((ϖ : E) ^ s)⁻¹) ^ j)
          = ((-1 : E) ^ d * (-1 : E) ^ j) * (((ϖ : E) ^ s) ^ d * (((ϖ : E) ^ s)⁻¹) ^ j) := by ring
        _ = (-1 : E) ^ (d - j) * ((ϖ : E) ^ s) ^ (d - j) := by rw [hsign, hpow]
    change (-(ϖ : E) ^ s) ^ d * ((P.coeff j : E) * (-((ϖ : E) ^ s)⁻¹) ^ j) = _
    calc (-(ϖ : E) ^ s) ^ d * ((P.coeff j : E) * (-((ϖ : E) ^ s)⁻¹) ^ j)
        = (P.coeff j : E) * ((-(ϖ : E) ^ s) ^ d * (-((ϖ : E) ^ s)⁻¹) ^ j) := by ring
      _ = (P.coeff j : E) * (-1 : E) ^ (d - j) * ((ϖ : E) ^ s) ^ (d - j) := by rw [hneg, mul_assoc]
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_zero, mul_one, mul_one,
    show P.coeff d = 1 from by rw [← hP_deg]; exact hP_mon.leadingCoeff] at hsumO
  have hsum_zero : ∑ j ∈ Finset.range d,
      P.coeff j * (-1 : 𝒪[E]) ^ (d - j) * (ϖ ^ s) ^ (d - j) = 0 := by
    simpa using (congrArg (fun z : 𝒪[E] ↦ z - 1) hsumO).symm
  rw [show d = (d - 1) + 1 from (Nat.sub_add_cancel hd_pos).symm,
    Finset.sum_range_succ] at hsum_zero
  have hterm : P.coeff (d - 1) * (-1 : 𝒪[E]) ^ (d - 1 + 1 - (d - 1)) *
      (ϖ ^ s) ^ (d - 1 + 1 - (d - 1)) = -(P.coeff (d - 1)) * ϖ ^ s := by
    rw [show d - 1 + 1 - (d - 1) = 1 by omega, pow_one, pow_one]; ring
  rw [hterm] at hsum_zero
  have hdvd_rem : ϖ ^ (2 * s) ∣ ∑ j ∈ Finset.range (d - 1),
      P.coeff j * (-1 : 𝒪[E]) ^ (d - 1 + 1 - j) * (ϖ ^ s) ^ (d - 1 + 1 - j) :=
    Finset.dvd_sum fun j hj ↦ dvd_mul_of_dvd_right (by
      have hjlt : j < d - 1 := Finset.mem_range.mp hj
      have hge : 2 ≤ d - 1 + 1 - j := by omega
      rw [← pow_mul]; exact pow_dvd_pow ϖ (by nlinarith)) _
  have hdvd_s : ϖ ^ s ∣ -P.coeff (d - 1) := by
    obtain ⟨q, hq⟩ : ϖ ^ (2 * s) ∣ (-P.coeff (d - 1)) * ϖ ^ s := by
      rw [eq_neg_of_add_eq_zero_right hsum_zero]; exact dvd_neg.mpr hdvd_rem
    refine ⟨q, mul_right_cancel₀ (pow_ne_zero s hϖ.ne_zero) ?_⟩
    calc (-P.coeff (d - 1)) * ϖ ^ s = ϖ ^ (2 * s) * q := hq
      _ = (ϖ ^ s * q) * ϖ ^ s := by rw [two_mul, pow_add]; ring
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.mem_span_singleton,
    show (⟨reducedTrace E D a.1, htr_mem⟩ : 𝒪[E]) = -P.coeff (d - 1) from Subtype.ext htr_eq.symm]
  exact dvd_trans (by simpa using pow_dvd_pow ϖ hs) hdvd_s

private lemma residue_reducedTrace_eq_trace
    {E D F : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D] [FiniteDimensional E D]
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Algebra E F] [ValuativeExtension E F] [FiniteDimensional E F] [IsUnramified E F]
    (hfinF : finrank E F = deg E D) (ι : F →ₐ[E] D)
    (e : (localDivisionMaximalIdeal E D).ringCon.Quotient ≃+* 𝓀[F])
    (he_F : ∀ a : 𝒪[F], ∃ ha : ι (a : F) ∈ localDivisionOrder E D,
      e ((localDivisionMaximalIdeal E D).ringCon.mk' ⟨ι (a : F), ha⟩) =
        IsLocalRing.residue 𝒪[F] a)
    (a : localDivisionOrder E D) (htr : reducedTrace E D a.1 ∈ 𝒪[E]) :
    IsLocalRing.residue 𝒪[E] ⟨reducedTrace E D a.1, htr⟩ =
      Algebra.trace 𝓀[E] 𝓀[F] (e ((localDivisionMaximalIdeal E D).ringCon.mk' a)) := by
  let mkQ : localDivisionOrder E D →+* (localDivisionMaximalIdeal E D).ringCon.Quotient :=
    (localDivisionMaximalIdeal E D).ringCon.mk'
  let resD : localDivisionOrder E D →+* 𝓀[F] := e.toRingHom.comp mkQ
  obtain ⟨a₀, ha₀⟩ := IsLocalRing.residue_surjective (resD a)
  let y : localDivisionOrder E D := a - ⟨ι (a₀ : F), (he_F a₀).1⟩
  have hy_mem : y ∈ localDivisionMaximalIdeal E D := by
    have h0 : mkQ y = 0 := e.injective (by
      change resD (a - ⟨ι (a₀ : F), (he_F a₀).1⟩) = e 0
      rw [resD.map_sub, e.map_zero]
      change resD a - e (mkQ ⟨ι (a₀ : F), (he_F a₀).1⟩) = 0
      rw [(he_F a₀).2, ha₀, sub_self])
    have hrel := (RingCon.eq (localDivisionMaximalIdeal E D).ringCon (a := y) (b := 0)).mp h0
    rwa [TwoSidedIdeal.rel_iff, sub_zero] at hrel
  obtain ⟨⟨htr_y, htr_ym⟩, _⟩ := reducedTrace_and_reducedNorm_one_add_of_mem_maximalIdeal hy_mem
  have htr_F_eq : reducedTrace E D (ι (a₀ : F)) =
      ((Algebra.trace 𝒪[E] 𝒪[F] a₀ : 𝒪[E]) : E) := by
    rw [reducedTrace_algHom_subfield E ι (a₀ : F), hfinF, Nat.div_self (deg_pos E D), one_smul,
      TauCeti.coe_trace_integerRing]
  have hdiff : (⟨reducedTrace E D a.1, htr⟩ : 𝒪[E]) =
      Algebra.trace 𝒪[E] 𝒪[F] a₀ + ⟨reducedTrace E D y.1, htr_y⟩ := by
    apply Subtype.ext
    change reducedTrace E D a.1 = ((Algebra.trace 𝒪[E] 𝒪[F] a₀ : 𝒪[E]) : E) + reducedTrace E D y.1
    rw [show y.1 = a.1 - ι (a₀ : F) from rfl, map_sub, htr_F_eq]; ring
  rw [hdiff, map_add, (IsLocalRing.residue_eq_zero_iff _).mpr htr_ym, add_zero]
  change IsLocalRing.residue 𝒪[E] (Algebra.trace 𝒪[E] 𝒪[F] a₀) = Algebra.trace 𝓀[E] 𝓀[F] (resD a)
  rw [← ha₀]
  have _ : Module.Finite 𝒪[E] 𝒪[F] := inferInstance
  have _ : Module.Free 𝒪[E] 𝒪[F] := Module.free_of_finite_type_torsion_free'
  let B := Module.Free.chooseBasis 𝒪[E] 𝒪[F]
  let Bbar := TauCeti.IsUnramified.residueBasis (K := E) (L := F) B
  rw [Algebra.trace_eq_matrix_trace B, Algebra.trace_eq_matrix_trace Bbar, Matrix.trace,
    Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  dsimp only [Bbar]
  change IsLocalRing.residue 𝒪[E] ((B.repr (a₀ * B i)) i) =
    ((TauCeti.IsUnramified.residueBasis B).repr
      (IsLocalRing.residue 𝒪[F] a₀ * (TauCeti.IsUnramified.residueBasis B) i)) i
  rw [congrFun (TauCeti.IsUnramified.coe_residueBasis (K := E) (L := F) B) i,
    Function.comp_apply, ← map_mul, TauCeti.IsUnramified.residueBasis_repr]

end ReducedNormTraceHelpers

/-! ### Part 3: Nakayama–Matsushima Approximation on Division and Central Simple Algebras -/

section NakayamaMatsushimaMain

private lemma exists_pow_irreducible_smul_le_of_fg
    {E : Type u} {A : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [AddCommGroup A] [Module E A] [Module 𝒪[E] A] [IsScalarTower 𝒪[E] E A]
    {ϖ : 𝒪[E]} (hϖ : Irreducible ϖ)
    {M N : Submodule 𝒪[E] A} (hM : M.FG) (hN : Submodule.span E (N : Set A) = ⊤) :
    ∃ s : ℕ, ∀ x ∈ M, ((ϖ : E) ^ s) • x ∈ N := by
  classical
  obtain ⟨sM, hsM⟩ := hM
  have hclear : ∀ z ∈ sM, ∃ c : 𝒪[E], c ≠ 0 ∧ (c : E) • z ∈ N := fun z _ ↦ by
    have hz : z ∈ Submodule.span E (N : Set A) := by rw [hN]; trivial
    refine Submodule.span_induction
      (fun a ha ↦ ⟨1, one_ne_zero, by simpa using ha⟩) ⟨1, one_ne_zero, by simp⟩
      (fun a b _ _ ⟨ca, hca0, hca⟩ ⟨cb, hcb0, hcb⟩ ↦
        ⟨ca * cb, mul_ne_zero hca0 hcb0, by
          have h1 : ((ca * cb : 𝒪[E]) : E) • (a + b) =
              cb • ((ca : E) • a) + ca • ((cb : E) • b) := by
            rw [Subring.coe_mul, smul_add, mul_smul, mul_smul, smul_comm (ca : E) (cb : E) a,
              ← algebraMap_smul E cb, ← algebraMap_smul E ca]; rfl
          rw [h1]; exact N.add_mem (N.smul_mem cb hca) (N.smul_mem ca hcb)⟩)
      (fun e a _ ⟨ca, hca0, hca⟩ ↦ by
        obtain ⟨num, den, hden, hfrac⟩ := IsFractionRing.div_surjective (A := 𝒪[E]) e
        have hden0 : den ≠ 0 := nonZeroDivisors.ne_zero hden
        have hdenE : (den : E) ≠ 0 := fun h ↦ hden0 (Subtype.ext h)
        refine ⟨den * ca, mul_ne_zero hden0 hca0, ?_⟩
        have h1 : ((den * ca : 𝒪[E]) : E) • (e • a) = num • ((ca : E) • a) := by
          rw [smul_smul, ← algebraMap_smul E num, smul_smul, ← hfrac, Subring.coe_mul]
          congr 1; change (den : E) * (ca : E) * ((num : E) / (den : E)) = (num : E) * (ca : E)
          field_simp [hdenE]
        rw [h1]; exact N.smul_mem num hca) hz
  choose cf hcf0 hcf_mem using hclear
  let c : 𝒪[E] := ∏ z ∈ sM.attach, cf z.1 z.2
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun z _ ↦ hcf0 z.1 z.2
  have hc : ∀ x ∈ M, (c : E) • x ∈ N := fun x hx ↦ by
    rw [← hsM] at hx
    refine Submodule.span_induction (fun a ha ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by rw [smul_add]; exact N.add_mem ha hb)
      (fun r a _ ha ↦ by rw [smul_comm (c : E) r a]; exact N.smul_mem r ha) hx
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun z : {z // z ∈ sM} ↦ cf z.1 z.2)
      (Finset.mem_attach sM ⟨a, ha⟩)
    rw [show c = cf a ha * q from hq, Subring.coe_mul, mul_comm, mul_smul]
    change (algebraMap 𝒪[E] E q) • ((cf a ha : E) • a) ∈ N
    rw [algebraMap_smul E q]; exact N.smul_mem q (hcf_mem a ha)
  obtain ⟨s, u, hcu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc0 hϖ
  refine ⟨s, fun x hx ↦ ?_⟩
  have h1 : ((ϖ : E) ^ s) • x = ((u⁻¹ : 𝒪[E]ˣ) : 𝒪[E]) • ((c : E) • x) := by
    have hcoe : (c : E) = ((u : 𝒪[E]) : E) * (ϖ : E) ^ s := by
      rw [hcu, Subring.coe_mul, Subring.coe_pow]
    have hinv : (((u⁻¹ : 𝒪[E]ˣ) : 𝒪[E]) : E) * ((u : 𝒪[E]) : E) = 1 := by
      exact_mod_cast congrArg Subtype.val (Units.inv_mul u)
    rw [← algebraMap_smul E ((u⁻¹ : 𝒪[E]ˣ) : 𝒪[E]), smul_smul, hcoe]
    change ((ϖ : E) ^ s) • x =
      ((((u⁻¹ : 𝒪[E]ˣ) : 𝒪[E]) : E) * (((u : 𝒪[E]) : E) * (ϖ : E) ^ s)) • x
    rw [← mul_assoc, hinv, one_mul]
  rw [h1]; exact N.smul_mem _ (hc x hx)

private def inDivPow (E D : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D]
    [FiniteDimensional E D] (π : Dˣ) (t : ℕ) (z : D) : Prop :=
  ∃ a : localDivisionOrder E D, z = a.1 * (π : D) ^ t

private lemma inDivPow_iff_val {E D : Type} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D]
    [FiniteDimensional E D] {π : Dˣ} (hπ_mem : (π : D) ∈ localDivisionOrder E D)
    (hπ_irr : Irreducible (⟨reducedNorm E D (π : D),
      (mem_localDivisionOrder_iff_reducedNorm_mem (π : D)).mp hπ_mem⟩ : 𝒪[E]))
    (t : ℕ) (z : D) :
    inDivPow E D π t z ↔ (z = 0 ∨ ∃ hz : z ≠ 0,
      (t : ℤ) ≤ Multiplicative.toAdd (TauCeti.normalizedValuation E
        (reducedNormUnits E D (Units.mk0 z hz)))) := by
  let w : Dˣ → ℤ := fun u ↦
    Multiplicative.toAdd (TauCeti.normalizedValuation E (reducedNormUnits E D u))
  have hw_π : w π = 1 := by
    have hval := TauCeti.normalizedValuation_irreducible (K := E) hπ_irr
    have heq : reducedNormUnits E D π = Units.mk0 (reducedNorm E D (π : D))
        (by rw [← isUnit_iff_reducedNorm_ne_zero]; exact π.isUnit) := Units.ext (by simp)
    have h2 : TauCeti.normalizedValuation E (reducedNormUnits E D π) = Multiplicative.ofAdd (1 : ℤ)
      := by rw [heq]; convert hval using 2
    simp [w, h2]
  have hw_mem : ∀ u : Dˣ, (u : D) ∈ localDivisionOrder E D ↔ 0 ≤ w u := fun u ↦ by
    rw [mem_localDivisionOrder_iff_reducedNorm_mem, ← val_reducedNormUnits E u,
      Valuation.mem_integer_iff]
    simpa [w] using (TauCeti.toAdd_normalizedValuation_le_iff_valuation_le 1
      (reducedNormUnits E D u)).symm
  constructor
  · rintro ⟨a, rfl⟩
    by_cases ha0 : a.1 = 0
    · exact Or.inl (by simp [ha0])
    · right; have hne := mul_ne_zero ha0 (pow_ne_zero t π.ne_zero)
      refine ⟨hne, ?_⟩
      have heqU : Units.mk0 (a.1 * (π : D) ^ t) hne = Units.mk0 a.1 ha0 * π ^ t :=
        Units.ext (by simp)
      have ha_w : 0 ≤ w (Units.mk0 a.1 ha0) := (hw_mem _).mp a.2
      change (t : ℤ) ≤ w (Units.mk0 (a.1 * (π : D) ^ t) hne)
      rw [heqU]; simp only [w, map_mul, map_pow, toAdd_mul, toAdd_pow]
      have hπ1 : Multiplicative.toAdd (TauCeti.normalizedValuation E (reducedNormUnits E D π)) = 1
        := hw_π
      rw [hπ1, nsmul_eq_mul, mul_one]; linarith
  · rintro (rfl | ⟨hz, hle⟩)
    · exact ⟨0, by simp⟩
    · let aU : Dˣ := Units.mk0 z hz * (π ^ t)⁻¹
      have ha_mem : (aU : D) ∈ localDivisionOrder E D := by
        rw [hw_mem]; simp only [w, aU, map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv, toAdd_pow]
        have hπ1 : Multiplicative.toAdd (TauCeti.normalizedValuation E (reducedNormUnits E D π)) = 1
          := hw_π
        rw [hπ1, nsmul_eq_mul, mul_one]; linarith
      refine ⟨⟨(aU : D), ha_mem⟩, ?_⟩
      change z = (aU : D) * (π : D) ^ t
      dsimp only [aU]
      rw [Units.val_mul, mul_assoc, ← Units.val_pow_eq_pow_val, Units.inv_mul, mul_one]; rfl

private lemma inDivPow_mul {E D : Type} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D]
    [FiniteDimensional E D] {π : Dˣ} (hπ_mem : (π : D) ∈ localDivisionOrder E D)
    (hπ_irr : Irreducible (⟨reducedNorm E D (π : D),
      (mem_localDivisionOrder_iff_reducedNorm_mem (π : D)).mp hπ_mem⟩ : 𝒪[E]))
    {s r : ℕ} {x y : D} (hx : inDivPow E D π s x) (hy : inDivPow E D π r y) :
    inDivPow E D π (s + r) (x * y) := by
  rw [inDivPow_iff_val hπ_mem hπ_irr] at hx hy ⊢
  rcases hx with rfl | ⟨hx0, hlex⟩; · exact Or.inl (by simp)
  rcases hy with rfl | ⟨hy0, hley⟩; · exact Or.inl (by simp)
  right; refine ⟨mul_ne_zero hx0 hy0, ?_⟩
  have heqU : Units.mk0 (x * y) (mul_ne_zero hx0 hy0) = Units.mk0 x hx0 * Units.mk0 y hy0 :=
    Units.ext rfl
  rw [heqU]; simp only [map_mul, toAdd_mul]; push_cast; linarith

private lemma inDivPow_conj {E D : Type} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D]
    [FiniteDimensional E D] {π : Dˣ} (hπ_mem : (π : D) ∈ localDivisionOrder E D)
    (hπ_irr : Irreducible (⟨reducedNorm E D (π : D),
      (mem_localDivisionOrder_iff_reducedNorm_mem (π : D)).mp hπ_mem⟩ : 𝒪[E]))
    (u : Dˣ) {r : ℕ} {x : D} (hx : inDivPow E D π r x) :
    inDivPow E D π r ((u : D) * x * (↑u⁻¹ : D)) := by
  rw [inDivPow_iff_val hπ_mem hπ_irr] at hx ⊢
  rcases hx with rfl | ⟨hx0, hlex⟩; · exact Or.inl (by simp)
  right; have hne := mul_ne_zero (mul_ne_zero u.ne_zero hx0) u⁻¹.ne_zero
  refine ⟨hne, ?_⟩
  have heqU : Units.mk0 ((u : D) * x * (↑u⁻¹ : D)) hne = u * Units.mk0 x hx0 * u⁻¹ := Units.ext rfl
  rw [heqU]; simp only [map_mul, map_inv, toAdd_mul, toAdd_inv]; linarith

private lemma inDivPow_mono {E D : Type} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D]
    [FiniteDimensional E D] {π : Dˣ} (hπ_mem : (π : D) ∈ localDivisionOrder E D)
    (hπ_irr : Irreducible (⟨reducedNorm E D (π : D),
      (mem_localDivisionOrder_iff_reducedNorm_mem (π : D)).mp hπ_mem⟩ : 𝒪[E]))
    {s r : ℕ} (hsr : s ≤ r) {x : D} (hx : inDivPow E D π r x) : inDivPow E D π s x := by
  rw [inDivPow_iff_val hπ_mem hπ_irr] at hx ⊢
  rcases hx with rfl | ⟨hx0, hlex⟩; · exact Or.inl rfl
  exact Or.inr ⟨hx0, le_trans (Int.ofNat_le.mpr hsr) hlex⟩

private lemma commutator_one_add_sub_mem_inDivPow
    {E D : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D] [FiniteDimensional E D]
    {π : Dˣ} (hπ_mem : (π : D) ∈ localDivisionOrder E D)
    (hπ_irr : Irreducible (⟨reducedNorm E D (π : D),
      (mem_localDivisionOrder_iff_reducedNorm_mem (π : D)).mp hπ_mem⟩ : 𝒪[E]))
    {t : ℕ} (ht : 1 ≤ t) {z : D} (hz : inDivPow E D π t z) (zU u : Dˣ)
    (hzU : (zU : D) = 1 + z) (hzUinv : (↑zU⁻¹ : D) ∈ localDivisionOrder E D) :
    inDivPow E D π (t + 1) (((⁅zU, u⁆ : Dˣ) : D) - (1 + z - (u : D) * z * (↑u⁻¹ : D))) := by
  let wZ : D := (u : D) * z * (↑u⁻¹ : D)
  have hwZ : inDivPow E D π t wZ := inDivPow_conj hπ_mem hπ_irr u hz
  let wInv : D := (u : D) * (↑zU⁻¹ : D) * (↑u⁻¹ : D)
  have hwInv0 : inDivPow E D π 0 wInv :=
    inDivPow_conj hπ_mem hπ_irr u ⟨⟨(↑zU⁻¹ : D), hzUinv⟩, by simp⟩
  have hmul1 : (1 + wZ) * wInv = 1 := by
    have h1 : 1 + wZ = (u : D) * (zU : D) * (↑u⁻¹ : D) := by
      rw [hzU, mul_add, mul_one, add_mul, Units.mul_inv]
    rw [h1]
    calc ((u : D) * (zU : D) * (↑u⁻¹ : D)) * ((u : D) * (↑zU⁻¹ : D) * (↑u⁻¹ : D))
        = (u : D) * (zU : D) * (((↑u⁻¹ : D) * (u : D)) * (↑zU⁻¹ : D)) * (↑u⁻¹ : D) := by
            simp only [mul_assoc]
      _ = (u : D) * ((zU : D) * (↑zU⁻¹ : D)) * (↑u⁻¹ : D) := by
            rw [Units.inv_mul, one_mul]; simp only [mul_assoc]
      _ = 1 := by rw [Units.mul_inv, mul_one, Units.mul_inv]
  have hinv_exp : wInv = 1 - wZ + wZ * wZ * wInv := by
    have h1 : (1 - wZ) * (1 + wZ) = 1 - wZ * wZ := by noncomm_ring
    calc wInv = 1 * wInv := (one_mul _).symm
      _ = ((1 - wZ) * (1 + wZ) + wZ * wZ) * wInv := by rw [h1, sub_add_cancel]
      _ = (1 - wZ) * ((1 + wZ) * wInv) + wZ * wZ * wInv := by rw [add_mul, mul_assoc]
      _ = 1 - wZ + wZ * wZ * wInv := by rw [hmul1, mul_one]
  have hcomm_eq : ((⁅zU, u⁆ : Dˣ) : D) = (1 + z) * wInv := by
    change (zU : D) * (u : D) * (↑zU⁻¹ : D) * (↑u⁻¹ : D) = (1 + z) * wInv
    rw [hzU]; simp only [wInv, mul_assoc]
  have hdiff_eq : ((⁅zU, u⁆ : Dˣ) : D) - (1 + z - wZ) =
      -(z * wZ) + ((1 + z) * (wZ * wZ) * wInv) := by
    rw [hcomm_eq]
    conv_lhs => rw [hinv_exp]
    noncomm_ring
  rw [hdiff_eq]
  have h2t : t + 1 ≤ t + t := by omega
  have hterm1 : inDivPow E D π (t + 1) (-(z * wZ)) := by
    obtain ⟨a, ha⟩ := inDivPow_mono hπ_mem hπ_irr h2t (inDivPow_mul hπ_mem hπ_irr hz hwZ)
    exact ⟨-a, by rw [ha]; change -(a.1 * _) = (-a.1) * _; rw [neg_mul]⟩
  have h1zO : 1 + z ∈ localDivisionOrder E D := by
    obtain ⟨a, rfl⟩ := hz
    exact (localDivisionOrder E D).add_mem (localDivisionOrder E D).one_mem
      ((localDivisionOrder E D).mul_mem a.2 (pow_mem hπ_mem t))
  have hterm2 : inDivPow E D π (t + 1) ((1 + z) * (wZ * wZ) * wInv) := by
    have hmid : inDivPow E D π (t + 1) ((1 + z) * (wZ * wZ)) := by
      simpa [zero_add] using inDivPow_mul hπ_mem hπ_irr
        (⟨⟨1 + z, h1zO⟩, by simp⟩ : inDivPow E D π 0 (1 + z))
        (inDivPow_mono hπ_mem hπ_irr h2t (inDivPow_mul hπ_mem hπ_irr hwZ hwZ))
    simpa [add_zero] using inDivPow_mul hπ_mem hπ_irr hmid hwInv0
  obtain ⟨a1, ha1⟩ := hterm1; obtain ⟨a2, ha2⟩ := hterm2
  exact ⟨a1 + a2, by rw [ha1, ha2]; exact (add_mul a1.1 a2.1 _).symm⟩

private lemma unitsMap_mem_commutator_of_norm_eq_one
    {E D F : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D] [FiniteDimensional E D]
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Algebra E F] [ValuativeExtension E F] [FiniteDimensional E F] [IsGalois E F] [IsUnramified E F]
    (ι : F →ₐ[E] D) {u : Fˣ} (hu : Algebra.norm E (u : F) = 1) :
    Units.map ι.toMonoidHom u ∈ commutator Dˣ := by
  let σ : Gal(F/E) := TauCeti.frobeniusAlgEquiv (K := E) (L := F)
  have hσ_gen : ∀ ρ : Gal(F/E), ρ ∈ Subgroup.zpowers σ := fun ρ ↦ by
    rw [TauCeti.zpowers_frobeniusAlgEquiv]; trivial
  obtain ⟨y, hy⟩ := (TauCeti.exists_smul_div_eq_iff_norm_eq_one hσ_gen).mpr hu
  obtain ⟨v, hv⟩ := PaperLib.Algebra.skolemNoether_of_isCentral_target E ι (ι.comp σ.toAlgHom)
  have heq : Units.map ι.toMonoidHom u = ⁅v, Units.map ι.toMonoidHom y⁆ := by
    apply Units.ext
    have hy' : σ (y : F) * (↑y⁻¹ : F) = (u : F) := by
      simpa [div_eq_mul_inv] using congrArg (fun z : Fˣ ↦ (z : F)) hy
    change ι (u : F) = (v : D) * ι (y : F) * (↑v⁻¹ : D) * ι (↑y⁻¹ : F)
    have hvy : (v : D) * ι (y : F) * (↑v⁻¹ : D) = ι (σ (y : F)) := (hv (y : F)).symm
    rw [hvy, ← map_mul, hy']
  rw [heq]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

private lemma exists_commutator_base_division
    {E D F : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D] [FiniteDimensional E D]
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Algebra E F] [ValuativeExtension E F] [FiniteDimensional E F] [IsGalois E F] [IsUnramified E F]
    (hfinF : finrank E F = deg E D) (ι : F →ₐ[E] D)
    (e : (localDivisionMaximalIdeal E D).ringCon.Quotient ≃+* 𝓀[F])
    (he_F : ∀ a : 𝒪[F], ∃ ha : ι (a : F) ∈ localDivisionOrder E D,
      e ((localDivisionMaximalIdeal E D).ringCon.mk' ⟨ι (a : F), ha⟩) =
        IsLocalRing.residue 𝒪[F] a)
    (g : Dˣ) (hg : reducedNorm E D (g : D) = 1) :
    ∃ c₁ ∈ commutator Dˣ, ∃ hmem : ((c₁⁻¹ * g : Dˣ) : D) ∈ localDivisionOrder E D,
      (⟨((c₁⁻¹ * g : Dˣ) : D), hmem⟩ : localDivisionOrder E D) - 1 ∈
        localDivisionMaximalIdeal E D := by
  let mkQ : localDivisionOrder E D →+* (localDivisionMaximalIdeal E D).ringCon.Quotient :=
    (localDivisionMaximalIdeal E D).ringCon.mk'
  let resD : localDivisionOrder E D →+* 𝓀[F] := e.toRingHom.comp mkQ
  have hresD_zero : ∀ x : localDivisionOrder E D, resD x = 0 ↔ x ∈ localDivisionMaximalIdeal E D :=
    fun x ↦ by
      change e (mkQ x) = 0 ↔ _; rw [map_eq_zero_iff e e.injective]
      exact (RingCon.eq (localDivisionMaximalIdeal E D).ringCon (a := x) (b := 0)).trans
        (by rw [TwoSidedIdeal.rel_iff, sub_zero])
  have hg_mem : (g : D) ∈ localDivisionOrder E D := by
    rw [mem_localDivisionOrder_iff_reducedNorm_mem, hg]; exact (𝒪[E]).one_mem
  have hg_inv_mem : (↑g⁻¹ : D) ∈ localDivisionOrder E D := by
    rw [mem_localDivisionOrder_iff_reducedNorm_mem]
    have hm := map_mul (reducedNorm E D) (g : D) (↑g⁻¹ : D)
    rw [Units.mul_inv, map_one, hg, one_mul] at hm; rw [← hm]; exact (𝒪[E]).one_mem
  have hres_ne : resD ⟨(g : D), hg_mem⟩ ≠ 0 := fun h0 ↦
    ((isUnit_localDivisionOrder_iff_notMem_maximalIdeal _).mp
      ⟨⟨⟨(g : D), hg_mem⟩, ⟨(↑g⁻¹ : D), hg_inv_mem⟩,
        Subtype.ext (Units.mul_inv g), Subtype.ext (Units.inv_mul g)⟩, rfl⟩) ((hresD_zero _).mp h0)
  obtain ⟨a₀, ha₀_res⟩ := IsLocalRing.residue_surjective (resD ⟨(g : D), hg_mem⟩)
  obtain ⟨a₀U, ha₀U⟩ : IsUnit a₀ := by
    rw [← not_not (a := IsUnit a₀), ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal,
      ← IsLocalRing.residue_eq_zero_iff, ha₀_res]; exact hres_ne
  let a₀F : Fˣ := Units.map (𝒪[F]).subtype.toMonoidHom a₀U
  let c₀ : Dˣ := Units.map ι.toMonoidHom a₀F
  have hc₀_val : (c₀ : D) = ι (a₀ : F) := by simp [c₀, a₀F, ha₀U]
  have hc₀_inv_mem : (↑c₀⁻¹ : D) ∈ localDivisionOrder E D := by
    have h1 : c₀⁻¹ = Units.map ι.toMonoidHom (Units.map (𝒪[F]).subtype.toMonoidHom a₀U⁻¹) := by
      simp [c₀, a₀F]
    have h2 : (↑c₀⁻¹ : D) = ι (((a₀U⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) := congrArg Units.val h1
    rw [h2]; exact (he_F (a₀U⁻¹ : 𝒪[F]ˣ)).1
  let hU : Dˣ := c₀⁻¹ * g
  have hh_memO : (hU : D) ∈ localDivisionOrder E D :=
    (localDivisionOrder E D).mul_mem hc₀_inv_mem hg_mem
  have hh_sub_mem : (⟨(hU : D), hh_memO⟩ : localDivisionOrder E D) - 1 ∈
      localDivisionMaximalIdeal E D := by
    rw [← hresD_zero, resD.map_sub, resD.map_one, sub_eq_zero]
    have hc₀_mem : (c₀ : D) ∈ localDivisionOrder E D := hc₀_val ▸ (he_F a₀).1
    have hc₀_res : resD ⟨(c₀ : D), hc₀_mem⟩ = resD ⟨(g : D), hg_mem⟩ := by
      rw [show (⟨(c₀ : D), hc₀_mem⟩ : localDivisionOrder E D) = ⟨ι (a₀ : F), (he_F a₀).1⟩ from
        Subtype.ext hc₀_val]
      exact (he_F a₀).2.trans ha₀_res
    have hmul : resD ⟨(c₀ : D), hc₀_mem⟩ * resD ⟨(hU : D), hh_memO⟩ = resD ⟨(g : D), hg_mem⟩ := by
      rw [← resD.map_mul]; congr 1; apply Subtype.ext
      change (c₀ : D) * ((↑c₀⁻¹ : D) * (g : D)) = (g : D); rw [← mul_assoc, Units.mul_inv, one_mul]
    rw [hc₀_res] at hmul; exact mul_left_cancel₀ hres_ne (hmul.trans (mul_one _).symm)
  obtain ⟨_, hh_nr_m⟩ := reducedTrace_and_reducedNorm_one_add_of_mem_maximalIdeal hh_sub_mem
  have hnorm_a₀_unit : Algebra.normUnits E a₀F ∈ TauCeti.unitFiltration E 1 := by
    have hinv_eq : (Algebra.normUnits E a₀F)⁻¹ = reducedNormUnits E D hU := by
      apply Units.ext
      rw [Units.val_inv_eq_inv_val, Algebra.coe_normUnits, val_reducedNormUnits]
      change (Algebra.norm E (a₀F : F))⁻¹ = reducedNorm E D ((↑c₀⁻¹ : D) * (g : D))
      rw [map_mul, hg, mul_one]
      have hc₀_nr : reducedNorm E D (c₀ : D) = Algebra.norm E (a₀F : F) := by
        rw [hc₀_val, show (a₀F : F) = (a₀ : F) from by simp [a₀F, ha₀U],
          reducedNorm_algHom_subfield E ι (a₀ : F), hfinF, Nat.div_self (deg_pos E D), pow_one]
      have hne : Algebra.norm E (a₀F : F) ≠ 0 := by
        rw [← hc₀_nr, ← isUnit_iff_reducedNorm_ne_zero]; exact c₀.isUnit
      apply mul_left_cancel₀ hne
      rw [← hc₀_nr, ← map_mul, Units.mul_inv, map_one, hc₀_nr, mul_inv_cancel₀ hne]
    rw [← Subgroup.inv_mem_iff, hinv_eq]
    have hh_eq : (hU : D) = 1 + ((⟨(hU : D), hh_memO⟩ : localDivisionOrder E D) - 1).1 := by
      change (hU : D) = 1 + ((hU : D) - 1); exact (add_sub_cancel 1 (hU : D)).symm
    have hsub_m : (⟨reducedNorm E D (hU : D),
        (mem_localDivisionOrder_iff_reducedNorm_mem _).mp hh_memO⟩ : 𝒪[E]) - 1 ∈ 𝓂[E] := by
      convert hh_nr_m using 2; exact Subtype.ext (congrArg (reducedNorm E D) hh_eq)
    have hres1 : IsLocalRing.residue 𝒪[E] ⟨reducedNorm E D (hU : D),
        (mem_localDivisionOrder_iff_reducedNorm_mem _).mp hh_memO⟩ = 1 := by
      rwa [← IsLocalRing.residue_eq_zero_iff, map_sub, map_one, sub_eq_zero] at hsub_m
    obtain ⟨uE, huE⟩ : IsUnit (⟨reducedNorm E D (hU : D),
        (mem_localDivisionOrder_iff_reducedNorm_mem _).mp hh_memO⟩ : 𝒪[E]) := by
      rw [← not_not (a := IsUnit _), ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal,
        ← IsLocalRing.residue_eq_zero_iff, hres1]; exact one_ne_zero
    have heqU : reducedNormUnits E D hU = Units.map (𝒪[E]).subtype uE :=
      Units.ext (by
        rw [val_reducedNormUnits]
        change reducedNorm E D (hU : D) = ((uE : 𝒪[E]) : E); rw [huE])
    rw [heqU, TauCeti.mem_unitFiltration_one_iff_residue_eq_one, huE]; exact hres1
  have hnorm_in_map : Algebra.normUnits E a₀F ∈
      Subgroup.map (Algebra.normUnits E) (TauCeti.unitFiltration F 1) := by
    rw [TauCeti.map_normUnits_unitFiltration E F 1]; exact hnorm_a₀_unit
  obtain ⟨η, hη_mem, hη_norm⟩ := hnorm_in_map
  have hη_mem0 : η ∈ TauCeti.unitFiltration F 0 :=
    TauCeti.unitFiltration_antitone (Nat.zero_le 1) hη_mem
  let ηO : 𝒪[F]ˣ := TauCeti.unitFiltrationZeroEquivIntegerUnits (K := F) ⟨η, hη_mem0⟩
  have hηO_coe : Units.map (𝒪[F]).subtype.toMonoidHom ηO = η :=
    Units.ext (TauCeti.coe_unitFiltrationZeroEquivIntegerUnits ⟨η, hη_mem0⟩)
  have hη_res : IsLocalRing.residue 𝒪[F] (ηO : 𝒪[F]) = 1 :=
    (TauCeti.mem_unitFiltration_one_iff_residue_eq_one ηO).mp (hηO_coe.symm ▸ hη_mem)
  let aF : Fˣ := a₀F * η⁻¹
  have haF_norm : Algebra.norm E (aF : F) = 1 := by
    simpa using congrArg (fun z : Eˣ ↦ (z : E))
      (show Algebra.normUnits E aF = 1 by rw [map_mul, map_inv, hη_norm, mul_inv_cancel])
  let c₁ : Dˣ := Units.map ι.toMonoidHom aF
  have haF_O : aF = Units.map (𝒪[F]).subtype.toMonoidHom (a₀U * ηO⁻¹) := by
    simp [aF, a₀F, ← hηO_coe]
  have hc₁_inv_mem : (↑c₁⁻¹ : D) ∈ localDivisionOrder E D := by
    have h1 : c₁⁻¹ =
        Units.map ι.toMonoidHom (Units.map (𝒪[F]).subtype.toMonoidHom (a₀U * ηO⁻¹)⁻¹) := by
      dsimp [c₁]; rw [haF_O, ← map_inv, ← map_inv]; rfl
    have h2 : (↑c₁⁻¹ : D) = ι ((((a₀U * ηO⁻¹)⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) := congrArg Units.val h1
    rw [h2]; exact (he_F _).1
  have hprod_mem : ((c₁⁻¹ * g : Dˣ) : D) ∈ localDivisionOrder E D :=
    (localDivisionOrder E D).mul_mem hc₁_inv_mem hg_mem
  refine ⟨c₁, unitsMap_mem_commutator_of_norm_eq_one ι haF_norm, hprod_mem, ?_⟩
  rw [← hresD_zero, resD.map_sub, resD.map_one, sub_eq_zero]
  have hc₁_eq : (c₁ : D) = ι (((a₀U * ηO⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) := by
    dsimp [c₁]; rw [haF_O]; rfl
  have hc₁_mem : (c₁ : D) ∈ localDivisionOrder E D := hc₁_eq ▸ (he_F _).1
  have hc₁_res : resD ⟨(c₁ : D), hc₁_mem⟩ = resD ⟨(g : D), hg_mem⟩ := by
    rw [show (⟨(c₁ : D), hc₁_mem⟩ : localDivisionOrder E D) = ⟨_, (he_F _).1⟩ from
      Subtype.ext hc₁_eq]
    change e (mkQ _) = _; rw [(he_F _).2]
    have hηinv_res : IsLocalRing.residue 𝒪[F] ((ηO⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) = 1 := by
      have hm := congrArg (IsLocalRing.residue 𝒪[F]) (Units.mul_inv ηO)
      rw [map_mul, map_one, hη_res, one_mul] at hm; exact hm
    have hprod : ((a₀U * ηO⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) = a₀ * ((ηO⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) := by simp [ha₀U]
    rw [hprod, map_mul, hηinv_res, mul_one, ha₀_res]
  have hmul : resD ⟨(c₁ : D), hc₁_mem⟩ * resD ⟨((c₁⁻¹ * g : Dˣ) : D), hprod_mem⟩ =
      resD ⟨(g : D), hg_mem⟩ := by
    rw [← resD.map_mul]; congr 1; apply Subtype.ext
    change (c₁ : D) * ((↑c₁⁻¹ : D) * (g : D)) = (g : D); rw [← mul_assoc, Units.mul_inv, one_mul]
  rw [hc₁_res] at hmul; exact mul_left_cancel₀ hres_ne (hmul.trans (mul_one _).symm)

private lemma exists_commutator_step_division
    {E D F : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D] [FiniteDimensional E D]
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Algebra E F] [ValuativeExtension E F] [FiniteDimensional E F] [IsUnramified E F]
    (hfinF : finrank E F = deg E D) {ϖ : 𝒪[E]} (hϖ : Irreducible ϖ)
    {π : Dˣ} (hπ_mem : (π : D) ∈ localDivisionOrder E D)
    (ι : F →ₐ[E] D) (e : (localDivisionMaximalIdeal E D).ringCon.Quotient ≃+* 𝓀[F])
    (τ : 𝓀[F] ≃ₐ[𝓀[E]] 𝓀[F])
    (hπ_irr : Irreducible (⟨reducedNorm E D (π : D),
      (mem_localDivisionOrder_iff_reducedNorm_mem (π : D)).mp hπ_mem⟩ : 𝒪[E]))
    (hPD_gen : ∀ x : localDivisionOrder E D, x ∈ localDivisionMaximalIdeal E D ↔
      (∃ a : localDivisionOrder E D, x.1 = a.1 * (π : D)) ∧
      (∃ b : localDivisionOrder E D, x.1 = (π : D) * b.1))
    (hπ_pow : ∀ ϖ' : 𝒪[E], Irreducible ϖ' →
      ∃ u : (localDivisionOrder E D)ˣ, (π : D) ^ deg E D = (ϖ' : E) • (u : D))
    (he_F : ∀ a : 𝒪[F], ∃ ha : ι (a : F) ∈ localDivisionOrder E D,
      e ((localDivisionMaximalIdeal E D).ringCon.mk' ⟨ι (a : F), ha⟩) =
        IsLocalRing.residue 𝒪[F] a)
    (hτ_gen : ∀ σ : 𝓀[F] ≃ₐ[𝓀[E]] 𝓀[F], σ ∈ Subgroup.zpowers τ)
    (hτ_conj : ∀ x : localDivisionOrder E D,
      ∃ hx : (π : D) * x.1 * ((π⁻¹ : Dˣ) : D) ∈ localDivisionOrder E D,
        e ((localDivisionMaximalIdeal E D).ringCon.mk' ⟨_, hx⟩) =
          τ (e ((localDivisionMaximalIdeal E D).ringCon.mk' x)))
    {t : ℕ} (ht : 1 ≤ t) {x : Dˣ} (hx_nr : reducedNorm E D (x : D) = 1)
    (hx_inP : inDivPow E D π t ((x : D) - 1)) :
    ∃ c' ∈ commutator Dˣ, inDivPow E D π (t + 1) ((c' : D) - (x : D)) := by
  let d := deg E D
  let mkQ : localDivisionOrder E D →+* (localDivisionMaximalIdeal E D).ringCon.Quotient :=
    (localDivisionMaximalIdeal E D).ringCon.mk'
  let resD : localDivisionOrder E D →+* 𝓀[F] := e.toRingHom.comp mkQ
  have hresD_surj : Function.Surjective resD := e.surjective.comp Quotient.mk''_surjective
  have hresD_zero : ∀ y : localDivisionOrder E D, resD y = 0 ↔ y ∈ localDivisionMaximalIdeal E D :=
    fun y ↦ by
      change e (mkQ y) = 0 ↔ _; rw [map_eq_zero_iff e e.injective]
      exact (RingCon.eq (localDivisionMaximalIdeal E D).ringCon (a := y) (b := 0)).trans
        (by rw [TwoSidedIdeal.rel_iff, sub_zero])
  have hinP_add : ∀ {r : ℕ} {a b : D}, inDivPow E D π r a → inDivPow E D π r b →
      inDivPow E D π r (a + b) := by
    rintro r _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, (add_mul a.1 b.1 _).symm⟩
  have hinP_one_of_mem : ∀ y : localDivisionOrder E D,
      y ∈ localDivisionMaximalIdeal E D → inDivPow E D π 1 y.1 := fun y hy ↦ by
    obtain ⟨⟨a, ha⟩, _⟩ := (hPD_gen y).mp hy; exact ⟨a, by simpa using ha⟩
  have hinP_ds : ∀ (s : ℕ) (z : D),
      inDivPow E D π (d * s) z ↔ ∃ a : localDivisionOrder E D, z = ((ϖ : E) ^ s) • a.1 := by
    obtain ⟨uπ, huπ⟩ := hπ_pow ϖ hϖ
    intro s z
    have hpow_eq : (π : D) ^ (d * s) = ((ϖ : E) ^ s) • ((uπ ^ s : (localDivisionOrder E D)ˣ) : D)
      := by rw [pow_mul, huπ, smul_pow]; rfl
    constructor
    · rintro ⟨a, rfl⟩; refine ⟨a * (uπ ^ s : (localDivisionOrder E D)ˣ).1, ?_⟩
      rw [hpow_eq, mul_smul_comm]; rfl
    · rintro ⟨a, rfl⟩; refine ⟨a * ((uπ ^ s)⁻¹ : (localDivisionOrder E D)ˣ).1, ?_⟩
      rw [hpow_eq, mul_smul_comm]
      have h2 : (((uπ ^ s)⁻¹ : (localDivisionOrder E D)ˣ) : D) *
          ((uπ ^ s : (localDivisionOrder E D)ˣ) : D) = 1 :=
        congrArg Subtype.val (Units.inv_mul (uπ ^ s))
      have hmul : (a.1 * (((uπ ^ s)⁻¹ : (localDivisionOrder E D)ˣ) : D)) *
          ((uπ ^ s : (localDivisionOrder E D)ˣ) : D) = a.1 := by rw [mul_assoc, h2, mul_one]
      exact (congrArg (((ϖ : E) ^ s) • ·) hmul).symm
  have h1_add_unit : ∀ {z : D}, inDivPow E D π t z →
      ∃ u : Dˣ, (u : D) = 1 + z ∧ (↑u⁻¹ : D) ∈ localDivisionOrder E D := fun {z} hz ↦ by
    obtain ⟨a, ha⟩ := hz
    have hzO : z ∈ localDivisionOrder E D :=
      ha ▸ (localDivisionOrder E D).mul_mem a.2 (pow_mem hπ_mem t)
    obtain ⟨a1, ha1⟩ := inDivPow_mono hπ_mem hπ_irr ht ⟨a, ha⟩
    have hzM : (⟨z, hzO⟩ : localDivisionOrder E D) ∈ localDivisionMaximalIdeal E D := by
      have hconj : inDivPow E D π 1 ((↑π⁻¹ : D) * z * (π : D)) := by
        simpa [inv_inv] using inDivPow_conj hπ_mem hπ_irr π⁻¹ ⟨a1, ha1⟩
      rcases hconj with ⟨b, hb⟩
      rw [hPD_gen ⟨z, hzO⟩]; refine ⟨⟨a1, by simpa using ha1⟩, ⟨b, ?_⟩⟩
      have h2 := congrArg (fun w : D ↦ (π : D) * w * (↑π⁻¹ : D)) hb
      simp only [pow_one] at h2
      have hl : (π : D) * ((↑π⁻¹ : D) * z * (π : D)) * (↑π⁻¹ : D) = z := by
        calc (π : D) * ((↑π⁻¹ : D) * z * (π : D)) * (↑π⁻¹ : D)
            = ((π : D) * (↑π⁻¹ : D)) * z * ((π : D) * (↑π⁻¹ : D)) := by simp only [mul_assoc]
          _ = z := by rw [Units.mul_inv, one_mul, mul_one]
      have hr : (π : D) * (b.1 * (π : D)) * (↑π⁻¹ : D) = (π : D) * b.1 := by
        rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
      rw [hl, hr] at h2; exact h2
    let xO : localDivisionOrder E D := 1 + ⟨z, hzO⟩
    have hxO_nmem : xO ∉ localDivisionMaximalIdeal E D := fun hmem ↦
      ((isUnit_localDivisionOrder_iff_notMem_maximalIdeal 1).mp isUnit_one)
        (by rw [show (1 : localDivisionOrder E D) = xO - ⟨z, hzO⟩ by simp [xO]]
            exact (localDivisionMaximalIdeal E D).sub_mem hmem hzM)
    obtain ⟨uO, huO⟩ := (isUnit_localDivisionOrder_iff_notMem_maximalIdeal xO).mpr hxO_nmem
    exact ⟨Units.map (localDivisionOrder E D).val.toMonoidHom uO,
      by change (uO.1 : D) = 1 + z; rw [huO]; rfl, (uO⁻¹ : (localDivisionOrder E D)ˣ).1.2⟩
  by_cases hdiv : d ∣ t
  · obtain ⟨s, rfl⟩ := hdiv
    have hs : 1 ≤ s := by
      by_contra h0; push Not at h0; have : s = 0 := by omega
      subst this; simp at ht
    obtain ⟨a, ha_eq⟩ := (hinP_ds s _).mp hx_inP
    have hx_eq : (x : D) = 1 + ((ϖ : E) ^ s) • a.1 := eq_add_of_sub_eq' ha_eq
    obtain ⟨htr_mem, htr_m⟩ := reducedTrace_mem_maximalIdeal_of_reducedNorm_one_add_pow hϖ hs
      (hx_eq ▸ hx_nr)
    have htr_res0 : Algebra.trace 𝓀[E] 𝓀[F] (resD a) = 0 := by
      change Algebra.trace 𝓀[E] 𝓀[F] (e (mkQ a)) = 0
      rw [← residue_reducedTrace_eq_trace hfinF ι e he_F a htr_mem]
      exact (IsLocalRing.residue_eq_zero_iff _).mpr htr_m
    obtain ⟨bbar, hbbar⟩ := exists_sub_apply_eq_of_trace_eq_zero τ hτ_gen htr_res0
    obtain ⟨b, hb_res⟩ := hresD_surj bbar
    let z : D := ((ϖ : E) ^ s) • b.1
    have hz_inP : inDivPow E D π (d * s) z := (hinP_ds s z).mpr ⟨b, rfl⟩
    obtain ⟨zU, hzU_val, hzU_invO⟩ := h1_add_unit hz_inP
    refine ⟨⁅zU, π⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _),
      ?_⟩
    have hc'_lin :=
      commutator_one_add_sub_mem_inDivPow hπ_mem hπ_irr ht hz_inP zU π hzU_val hzU_invO
    obtain ⟨hπb_mem, hπb_res⟩ := hτ_conj b
    have hdiff_res : b - ⟨_, hπb_mem⟩ - a ∈ localDivisionMaximalIdeal E D := by
      rw [← hresD_zero, resD.map_sub, resD.map_sub, hb_res]
      change bbar - e (mkQ ⟨_, hπb_mem⟩) - resD a = 0
      rw [hπb_res]; change bbar - τ (resD b) - resD a = 0; rw [hb_res, hbbar, sub_self]
    have hmid : inDivPow E D π (d * s + 1) ((1 + z - (π : D) * z * (↑π⁻¹ : D)) - (x : D)) := by
      have heq : (1 + z - (π : D) * z * (↑π⁻¹ : D)) - (x : D) =
          algebraMap E D ((ϖ : E) ^ s) * (b.1 - (π : D) * b.1 * (↑π⁻¹ : D) - a.1) := by
        rw [hx_eq, ← Algebra.smul_def]; simp only [z, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
      rw [heq]
      exact inDivPow_mul hπ_mem hπ_irr ((hinP_ds s _).mpr ⟨1, by simp [Algebra.smul_def]⟩)
        (hinP_one_of_mem (b - ⟨_, hπb_mem⟩ - a) hdiff_res)
    rw [show ((⁅zU, π⁆ : Dˣ) : D) - (x : D) =
      (((⁅zU, π⁆ : Dˣ) : D) - (1 + z - (π : D) * z * (↑π⁻¹ : D))) +
        ((1 + z - (π : D) * z * (↑π⁻¹ : D)) - (x : D)) by abel]
    exact hinP_add hc'_lin hmid
  · obtain ⟨a, ha_eq⟩ := hx_inP
    have hx_eq : (x : D) = 1 + a.1 * (π : D) ^ t := eq_add_of_sub_eq' ha_eq
    have hcard_gal : Nat.card (𝓀[F] ≃ₐ[𝓀[E]] 𝓀[F]) = d := by
      rw [IsGalois.card_aut_eq_finrank, ← TauCeti.inertiaDegree_def,
        TauCeti.IsUnramified.inertiaDegree_eq_finrank, hfinF]
    have hord_τ : orderOf τ = d := by
      rw [← Nat.card_zpowers, show Subgroup.zpowers τ = ⊤ from eq_top_iff.mpr fun σ _ ↦ hτ_gen σ,
        Nat.card_congr Subgroup.topEquiv.toEquiv, hcard_gal]
    have hτt_ne : τ ^ t ≠ 1 := fun h1 ↦ hdiv (hord_τ ▸ orderOf_dvd_of_pow_eq_one h1)
    have hex_w : ∃ w₀ : 𝓀[F], (τ ^ t) w₀ ≠ w₀ := by
      by_contra hall; push Not at hall; exact hτt_ne (AlgEquiv.ext hall)
    obtain ⟨w₀, hw₀⟩ := hex_w
    have hw₀_ne0 : w₀ ≠ 0 := fun h0 ↦ hw₀ (by rw [h0, map_zero])
    obtain ⟨uO, huO_res⟩ := hresD_surj w₀
    obtain ⟨uU, huU⟩ : IsUnit uO := by
      rw [isUnit_localDivisionOrder_iff_notMem_maximalIdeal, ← hresD_zero, huO_res]; exact hw₀_ne0
    let u : Dˣ := Units.map (localDivisionOrder E D).val.toMonoidHom uU
    have hu_val : (u : D) = uO.1 := congrArg Subtype.val huU
    have hu_invO : (↑u⁻¹ : D) ∈ localDivisionOrder E D := (uU⁻¹ : (localDivisionOrder E D)ˣ).1.2
    have hτw₀_ne0 : (τ ^ t) w₀ ≠ 0 := fun h0 ↦
      hw₀_ne0 ((τ ^ t).injective (h0.trans (map_zero _).symm))
    have hdenom_ne : (1 : 𝓀[F]) - w₀ * ((τ ^ t) w₀)⁻¹ ≠ 0 := fun h0 ↦
      hw₀ (by
        calc (τ ^ t) w₀ = (w₀ * ((τ ^ t) w₀)⁻¹) * (τ ^ t) w₀ := by
              rw [(sub_eq_zero.mp h0).symm, one_mul]
          _ = w₀ := by rw [mul_assoc, inv_mul_cancel₀ hτw₀_ne0, mul_one])
    obtain ⟨b, hb_res⟩ := hresD_surj (resD a * (1 - w₀ * ((τ ^ t) w₀)⁻¹)⁻¹)
    let z : D := b.1 * (π : D) ^ t
    obtain ⟨zU, hzU_val, hzU_invO⟩ := h1_add_unit (⟨b, rfl⟩ : inDivPow E D π t z)
    refine ⟨⁅zU, u⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _),
      ?_⟩
    have hc'_lin :=
      commutator_one_add_sub_mem_inDivPow hπ_mem hπ_irr ht ⟨b, rfl⟩ zU u hzU_val hzU_invO
    have hτ_pow : ∀ (m : ℕ) (y : localDivisionOrder E D),
        ∃ hy : ((π : D) ^ m) * y.1 * (((π⁻¹ : Dˣ) : D) ^ m) ∈ localDivisionOrder E D,
          resD ⟨_, hy⟩ = (τ ^ m) (resD y) := fun m y ↦ by
      induction m with
      | zero => exact ⟨by simp [y.2], by simp⟩
      | succ r ih =>
        obtain ⟨hy_r, hres_r⟩ := ih; obtain ⟨hy_s, hres_s⟩ := hτ_conj ⟨_, hy_r⟩
        have heq : (π : D) * ((π : D) ^ r * y.1 * ((π⁻¹ : Dˣ) : D) ^ r) * ((π⁻¹ : Dˣ) : D) =
            (π : D) ^ (r + 1) * y.1 * ((π⁻¹ : Dˣ) : D) ^ (r + 1) := by
          rw [pow_succ', pow_succ]; simp only [mul_assoc]
        refine ⟨heq ▸ hy_s, ?_⟩
        rw [show (⟨_, heq ▸ hy_s⟩ : localDivisionOrder E D) = ⟨_, hy_s⟩ from Subtype.ext heq.symm]
        change e (mkQ ⟨_, hy_s⟩) = (τ ^ (r + 1)) (resD y)
        rw [hres_s, pow_succ']; change τ (resD ⟨_, hy_r⟩) = τ ((τ ^ r) (resD y)); rw [hres_r]
    obtain ⟨hconj_uinv_mem, hconj_uinv_res⟩ := hτ_pow t ⟨(↑u⁻¹ : D), hu_invO⟩
    have huinv_res : resD ⟨(↑u⁻¹ : D), hu_invO⟩ = w₀⁻¹ := by
      apply mul_left_cancel₀ hw₀_ne0
      rw [mul_inv_cancel₀ hw₀_ne0, ← huO_res, ← resD.map_mul,
        show uO * ⟨(↑u⁻¹ : D), hu_invO⟩ = 1 from Subtype.ext (by
          change uO.1 * (↑u⁻¹ : D) = 1; rw [← hu_val, Units.mul_inv]),
        resD.map_one]
    let coeffO : localDivisionOrder E D := b - uO * b * ⟨_, hconj_uinv_mem⟩ - a
    have hcoeff_mem : coeffO ∈ localDivisionMaximalIdeal E D := by
      rw [← hresD_zero]; dsimp only [coeffO]
      rw [resD.map_sub, resD.map_sub, resD.map_mul, resD.map_mul, huO_res, hconj_uinv_res,
        huinv_res, map_inv₀, hb_res]
      have h1 : resD a * (1 - w₀ * ((τ ^ t) w₀)⁻¹)⁻¹ -
          w₀ * (resD a * (1 - w₀ * ((τ ^ t) w₀)⁻¹)⁻¹) * ((τ ^ t) w₀)⁻¹ =
          resD a * (1 - w₀ * ((τ ^ t) w₀)⁻¹)⁻¹ * (1 - w₀ * ((τ ^ t) w₀)⁻¹) := by ring
      rw [h1, mul_assoc, inv_mul_cancel₀ hdenom_ne, mul_one, sub_self]
    have hmid : inDivPow E D π (t + 1) ((1 + z - (u : D) * z * (↑u⁻¹ : D)) - (x : D)) := by
      have heq : (1 + z - (u : D) * z * (↑u⁻¹ : D)) - (x : D) = coeffO.1 * (π : D) ^ t := by
        rw [hx_eq]
        change (1 + b.1 * (π : D) ^ t - (u : D) * (b.1 * (π : D) ^ t) * (↑u⁻¹ : D)) -
            (1 + a.1 * (π : D) ^ t) =
          (b.1 - uO.1 * b.1 * ((π : D) ^ t * (↑u⁻¹ : D) * ((π⁻¹ : Dˣ) : D) ^ t) - a.1) * (π : D) ^ t
        rw [← hu_val, sub_mul, sub_mul]
        have hcancel : (((π⁻¹ : Dˣ) : D) ^ t) * ((π : D) ^ t) = 1 := by
          rw [← Units.val_pow_eq_pow_val π⁻¹ t, ← Units.val_pow_eq_pow_val π t,
            ← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one]
        have hterm : u.1 * b.1 * ((π : D) ^ t * (↑u⁻¹ : D) * ((π⁻¹ : Dˣ) : D) ^ t) * (π : D) ^ t =
            (u : D) * (b.1 * (π : D) ^ t) * (↑u⁻¹ : D) := by
          calc u.1 * b.1 * ((π : D) ^ t * (↑u⁻¹ : D) * ((π⁻¹ : Dˣ) : D) ^ t) * (π : D) ^ t
              = u.1 * b.1 * ((π : D) ^ t * (↑u⁻¹ : D)) * (((π⁻¹ : Dˣ) : D) ^ t * (π : D) ^ t) := by
                  simp only [mul_assoc]
            _ = (u : D) * (b.1 * (π : D) ^ t) * (↑u⁻¹ : D) := by
                  rw [hcancel, mul_one]; simp only [mul_assoc]
        rw [hterm]; abel
      rw [heq]
      obtain ⟨⟨c₁, _⟩, _⟩ := (hPD_gen coeffO).mp hcoeff_mem
      exact ⟨c₁, by simp only [‹coeffO.1 = c₁.1 * (π : D)›, mul_assoc, pow_succ']⟩
    rw [show ((⁅zU, u⁆ : Dˣ) : D) - (x : D) =
      (((⁅zU, u⁆ : Dˣ) : D) - (1 + z - (u : D) * z * (↑u⁻¹ : D))) +
        ((1 + z - (u : D) * z * (↑u⁻¹ : D)) - (x : D)) by abel]
    exact hinP_add hc'_lin hmid

private lemma exists_commutator_mul_mem_pow_division
    {E D : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D] [FiniteDimensional E D]
    (g : Dˣ) (hg : reducedNorm E D (g : D) = 1) (k : ℕ) :
    ∃ c ∈ commutator Dˣ,
      ((c : D) - (g : D)) ∈ (IsLocalRing.maximalIdeal 𝒪[E] ^ k) •
        (Subalgebra.toSubmodule (localDivisionOrder E D)) := by
  classical
  let d := deg E D
  have hd_pos : 0 < d := deg_pos E D
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  have hϖ_span : 𝓂[E] = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hg_mem : (g : D) ∈ localDivisionOrder E D := by
    rw [mem_localDivisionOrder_iff_reducedNorm_mem, hg]; exact (𝒪[E]).one_mem
  by_cases hk0 : k = 0
  · subst hk0; refine ⟨1, Subgroup.one_mem _, ?_⟩
    rw [pow_zero, Ideal.one_eq_top, top_smul]
    exact (localDivisionOrder E D).sub_mem (localDivisionOrder E D).one_mem hg_mem
  let F : IntermediateField E (SeparableClosure E) :=
    TauCeti.unramifiedExtension E (SeparableClosure E) d
  have _ : FiniteDimensional E F := TauCeti.finiteDimensional_unramifiedExtension E _ d
  let _ := TauCeti.finiteIntermediateFieldValuativeRel E (SeparableClosure E) F
  let _ := TauCeti.finiteIntermediateFieldTopology E (SeparableClosure E) F
  have _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E (SeparableClosure E) F
  have _ := TauCeti.finiteIntermediateField_valuativeExtension E (SeparableClosure E) F
  have _ : IsGalois E F := TauCeti.isGalois_unramifiedExtension E _ d
  have _ : IsUnramified E F := TauCeti.isUnramified_unramifiedExtension
  have hfinF : finrank E F = d := TauCeti.finrank_unramifiedExtension hd_pos.ne'
  obtain ⟨π, hπ_mem, ι, e, τ, hπ_irr, hPD_gen, hπ_pow, he_F, _, hτ_gen, hτ_conj⟩ :=
    exists_uniformizer_localDivisionOrder E D F hfinF
  have hind : ∀ t : ℕ, 1 ≤ t →
      ∃ c ∈ commutator Dˣ, inDivPow E D π t (((c⁻¹ * g : Dˣ) : D) - 1) := by
    intro t ht; induction t with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm
        obtain ⟨c₁, hc₁, _, hsub⟩ := exists_commutator_base_division hfinF ι e he_F g hg
        obtain ⟨⟨a, ha⟩, _⟩ := (hPD_gen _).mp hsub
        exact ⟨c₁, hc₁, a, by simpa using ha⟩
      · obtain ⟨ct, hct_mem, hct_inP⟩ := ih (by omega)
        let x : Dˣ := ct⁻¹ * g
        have hx_nr : reducedNorm E D (x : D) = 1 := by
          have hct_nr : reducedNorm E D (ct : D) = 1 :=
            (PaperLib.Algebra.mem_reducedNormOneSubgroup_iff).mp
              (PaperLib.Algebra.commutator_units_le_reducedNormOneSubgroup E D hct_mem)
          have hct_inv : reducedNorm E D (↑ct⁻¹ : D) = 1 := by
            have hm := map_mul (reducedNorm E D) (ct : D) (↑ct⁻¹ : D)
            rw [Units.mul_inv, map_one, hct_nr, one_mul] at hm; exact hm.symm
          change reducedNorm E D ((↑ct⁻¹ : D) * (g : D)) = 1; rw [map_mul, hct_inv, hg, mul_one]
        obtain ⟨c', hc'_comm, hc'_sub⟩ := exists_commutator_step_division hfinF hϖ hπ_mem ι e τ
          hπ_irr hPD_gen hπ_pow he_F hτ_gen hτ_conj (by omega) hx_nr hct_inP
        have hc'_invO : (↑c'⁻¹ : D) ∈ localDivisionOrder E D := by
          rw [mem_localDivisionOrder_iff_reducedNorm_mem]
          have h1 : reducedNorm E D (↑c'⁻¹ : D) = 1 :=
            (PaperLib.Algebra.mem_reducedNormOneSubgroup_iff).mp
              (PaperLib.Algebra.commutator_units_le_reducedNormOneSubgroup E D
                (Subgroup.inv_mem _ hc'_comm))
          rw [h1]; exact (𝒪[E]).one_mem
        refine ⟨ct * c', Subgroup.mul_mem _ hct_mem hc'_comm, ?_⟩
        have heq : ((((ct * c')⁻¹ * g : Dˣ) : D) - 1) = (↑c'⁻¹ : D) * (-((c' : D) - (x : D))) := by
          rw [mul_inv_rev, mul_assoc]
          change (↑c'⁻¹ : D) * (x : D) - 1 = _; rw [neg_sub, mul_sub, Units.inv_mul]
        rw [heq]; obtain ⟨a, ha⟩ := hc'_sub
        exact ⟨⟨(↑c'⁻¹ : D), hc'_invO⟩ * (-a), by
          rw [ha]; change ((↑c'⁻¹ : D) * -(a.1 * (π : D) ^ (m + 1))) = ((↑c'⁻¹ : D) * (-a.1)) * _
          simp only [mul_neg, neg_mul, mul_assoc]⟩
  obtain ⟨c, hc_comm, hc_inP⟩ := hind (d * k) (Nat.mul_pos hd_pos (Nat.pos_of_ne_zero hk0))
  have hc_memO : (c : D) ∈ localDivisionOrder E D := by
    rw [mem_localDivisionOrder_iff_reducedNorm_mem]
    have h1 : reducedNorm E D (c : D) = 1 :=
      (PaperLib.Algebra.mem_reducedNormOneSubgroup_iff).mp
        (PaperLib.Algebra.commutator_units_le_reducedNormOneSubgroup E D hc_comm)
    rw [h1]; exact (𝒪[E]).one_mem
  obtain ⟨a0, ha0⟩ := hc_inP
  obtain ⟨uπ, huπ⟩ := hπ_pow ϖ hϖ
  have hdiff_eq : (c : D) - (g : D) =
      (ϖ ^ k : 𝒪[E]) • ((-⟨(c : D), hc_memO⟩ * a0 * (uπ ^ k : (localDivisionOrder E D)ˣ).1).1) := by
    have heq : (c : D) - (g : D) = -(c : D) * (((c⁻¹ * g : Dˣ) : D) - 1) := by
      change (c : D) - (g : D) = -(c : D) * ((↑c⁻¹ : D) * (g : D) - 1)
      rw [mul_sub, neg_mul, neg_mul, mul_one, ← mul_assoc, Units.mul_inv, one_mul]; abel
    rw [heq, ha0, pow_mul, huπ, smul_pow, ← algebraMap_smul E (ϖ ^ k : 𝒪[E])]
    change -(c : D) * (a0.1 * ((ϖ : E) ^ k • ((uπ ^ k : (localDivisionOrder E D)ˣ) : D))) =
      ((ϖ : E) ^ k) • (-(c : D) * a0.1 * ((uπ ^ k : (localDivisionOrder E D)ˣ) : D))
    rw [mul_smul_comm, mul_smul_comm, mul_assoc]
  refine ⟨c, hc_comm, ?_⟩
  rw [hdiff_eq, hϖ_span, Ideal.span_singleton_pow]
  exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _))
    (-⟨(c : D), hc_memO⟩ * a0 * (uπ ^ k : (localDivisionOrder E D)ˣ).1).2

/-- **Local Nakayama–Matsushima Commutator Approximation** (Nakayama–Matsushima 1943): over a
nonarchimedean local field `E` of characteristic zero, for any finite-dimensional central simple
`E`-algebra `A`, any `𝒪[E]`-order `Λ ⊆ A`, any unit `g : Aˣ` with `reducedNorm E A g = 1`, and any
`k : ℕ`, there exists `c ∈ commutator Aˣ` with `c - g ∈ 𝓂[E] ^ k • Λ`. -/
theorem exists_commutator_mul_mem_pow_local
    {E : Type} {A : Type} [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Ring A] [Algebra E A] [Algebra.IsCentral E A] [IsSimpleRing A] [FiniteDimensional E A]
    {Λ : Subalgebra 𝒪[E] A} (hΛ : TauCeti.IntegralOrder.IsOrder E Λ)
    (g : Aˣ) (hg : TauCeti.Algebra.reducedNorm E A (g : A) = 1) (k : ℕ) :
    ∃ c ∈ commutator Aˣ,
      ((c : A) - (g : A)) ∈ (IsLocalRing.maximalIdeal 𝒪[E] ^ k) • (Subalgebra.toSubmodule Λ) := by
  classical
  obtain ⟨m, hm, D, _, _, _, _, Φ, _⟩ := exists_wedderburn_matrix_localDivisionOrder E A
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.out
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  have hϖ_span : 𝓂[E] = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  let Γ := matrixLocalDivisionOrder E D (n + 1)
  let Λ' : Subalgebra 𝒪[E] (Matrix (Fin (n + 1)) (Fin (n + 1)) D) :=
    Subalgebra.map (Φ.restrictScalars 𝒪[E]).toAlgHom Λ
  have hΛ'_ord : IsOrder E Λ' := PaperLib.IntegralOrder.IsOrder.map_algEquiv hΛ Φ
  have hΓ_ord : IsOrder E Γ := isOrder_matrixLocalDivisionOrder E D (n + 1)
  have hΓ_fg : (Subalgebra.toSubmodule Γ).FG :=
    (Module.Finite.iff_fg (N := Subalgebra.toSubmodule Γ)).mp hΓ_ord.finite
  obtain ⟨s, hs⟩ := exists_pow_irreducible_smul_le_of_fg
    (M := Subalgebra.toSubmodule Γ) (N := Subalgebra.toSubmodule Λ') hϖ hΓ_fg
    (by simpa only [Subalgebra.coe_toSubmodule] using hΛ'_ord.span_eq_top)
  let gM : (Matrix (Fin (n + 1)) (Fin (n + 1)) D)ˣ := Units.map Φ.toMonoidHom g
  have hgM : reducedNorm E (Matrix (Fin (n + 1)) (Fin (n + 1)) D) gM.1 = 1 := by
    change reducedNorm E _ (Φ (g : A)) = 1; rw [reducedNorm_algEquiv, hg]
  obtain ⟨eM, d0, heM_comm, hgM_eq⟩ := exists_commutator_mul_diag0_matrix_divisionRing (E := E) n gM
  have hd0_nr : reducedNorm E D (d0 : D) = 1 := by
    have heM_nr : reducedNorm E (Matrix (Fin (n + 1)) (Fin (n + 1)) D) eM.1 = 1 :=
      (PaperLib.Algebra.mem_reducedNormOneSubgroup_iff).mp
        (PaperLib.Algebra.commutator_units_le_reducedNormOneSubgroup E _ heM_comm)
    rw [← reducedNorm_matrix_diag_zero (m := n + 1) (d0 : D)]
    have h1 := congrArg (reducedNorm E (Matrix (Fin (n + 1)) (Fin (n + 1)) D)) hgM_eq
    rw [hgM, map_mul, heM_nr, one_mul] at h1; exact h1.symm
  obtain ⟨t, ht_all⟩ := exists_pow_irreducible_smul_le_of_fg
    (N := Subalgebra.toSubmodule Γ) hϖ (Submodule.fg_span_singleton (R := 𝒪[E]) eM.1)
    (by simpa only [Subalgebra.coe_toSubmodule] using hΓ_ord.span_eq_top)
  have ht : ((ϖ : E) ^ t) • eM.1 ∈ Γ := ht_all eM.1 (Submodule.subset_span rfl)
  obtain ⟨cD, hcD_comm, hcD_diff⟩ := exists_commutator_mul_mem_pow_division d0 hd0_nr (k + s + t)
  let dHom : Dˣ →* (Matrix (Fin (n + 1)) (Fin (n + 1)) D)ˣ :=
    { toFun := fun u ↦
        { val := Matrix.diagonal fun i : Fin (n + 1) ↦ if i = 0 then (u : D) else 1
          inv := Matrix.diagonal fun i : Fin (n + 1) ↦ if i = 0 then (↑u⁻¹ : D) else 1
          val_inv := by
            ext i j; by_cases hij : i = j
            · subst hij; by_cases hi : i = 0 <;> simp [hi]
            · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
          inv_val := by
            ext i j; by_cases hij : i = j
            · subst hij; by_cases hi : i = 0 <;> simp [hi]
            · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij] }
      map_one' := Units.ext (by
        ext i j; by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij])
      map_mul' := fun u v ↦ Units.ext (by
        ext i j; by_cases hij : i = j
        · subst hij; by_cases hi : i = 0 <;> simp [hi]
        · simp [Matrix.diagonal_apply_ne _ hij]) }
  have hcD_M_comm : dHom cD ∈ commutator (Matrix (Fin (n + 1)) (Fin (n + 1)) D)ˣ := by
    have hle : Subgroup.map dHom (commutator Dˣ) ≤
        commutator (Matrix (Fin (n + 1)) (Fin (n + 1)) D)ˣ := by
      rw [commutator_def, Subgroup.map_commutator]; exact Subgroup.commutator_mono le_top le_top
    exact hle ⟨cD, hcD_comm, rfl⟩
  let cM : (Matrix (Fin (n + 1)) (Fin (n + 1)) D)ˣ := eM * dHom cD
  have hcM_comm : cM ∈ commutator (Matrix (Fin (n + 1)) (Fin (n + 1)) D)ˣ :=
    Subgroup.mul_mem _ heM_comm hcD_M_comm
  have hcD_eq :
      ∃ a : localDivisionOrder E D, (cD : D) - (d0 : D) = ((ϖ : E) ^ (k + s + t)) • a.1 := by
    rw [hϖ_span, Ideal.span_singleton_pow] at hcD_diff
    have hle : Ideal.span {ϖ ^ (k + s + t)} • Subalgebra.toSubmodule (localDivisionOrder E D) ≤
        LinearMap.range (((ϖ ^ (k + s + t) : 𝒪[E]) • LinearMap.id (R := 𝒪[E]) (M := D)).comp
          (Subalgebra.toSubmodule (localDivisionOrder E D)).subtype) := by
      rw [Submodule.smul_le]; intro r hr x hx
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hr
      exact ⟨⟨q • x, (localDivisionOrder E D).smul_mem hx q⟩, by
        change (ϖ ^ (k + s + t) : 𝒪[E]) • (q • x) = (ϖ ^ (k + s + t) * q) • x; rw [mul_smul]⟩
    obtain ⟨a, ha⟩ := hle hcD_diff
    refine ⟨a, ?_⟩
    have ha' : (ϖ ^ (k + s + t) : 𝒪[E]) • a.1 = (cD : D) - (d0 : D) := ha
    rw [← ha', ← algebraMap_smul E (ϖ ^ (k + s + t) : 𝒪[E]) a.1]
    change (((ϖ ^ (k + s + t) : 𝒪[E]) : E)) • a.1 = ((ϖ : E) ^ (k + s + t)) • a.1
    rw [Subring.coe_pow]
  obtain ⟨a, ha_eq⟩ := hcD_eq
  have hdiff_M : cM.1 - gM.1 ∈ (𝓂[E] ^ k) • (Subalgebra.toSubmodule Λ') := by
    have h1 : cM.1 - gM.1 = eM.1 * Matrix.single (0 : Fin (n + 1)) 0 ((cD : D) - (d0 : D)) := by
      rw [hgM_eq]; change eM.1 * (dHom cD).1 - _ = _; rw [← mul_sub]; congr 1
      ext i j; by_cases hij : i = j
      · subst hij; by_cases hi : i = 0 <;> simp [dHom, Matrix.single, hi, Ne.symm]
      · simp [dHom, Matrix.diagonal_apply_ne _ hij, Matrix.single,
          show ¬ ((0 : Fin (n + 1)) = i ∧ (0 : Fin (n + 1)) = j) from
            fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)]
    have hsingle_mem : Matrix.single (0 : Fin (n + 1)) 0 a.1 ∈ Γ := by
      rw [mem_matrixLocalDivisionOrder_iff]; intro i j
      by_cases h : (0 : Fin (n + 1)) = i ∧ (0 : Fin (n + 1)) = j
      · rcases h with ⟨rfl, rfl⟩; simp [a.2]
      · simp [h, (localDivisionOrder E D).zero_mem]
    have hprod_Λ' : ((ϖ : E) ^ s) •
        ((((ϖ : E) ^ t) • eM.1) * Matrix.single (0 : Fin (n + 1)) 0 a.1) ∈ Λ' :=
      hs _ (Γ.mul_mem ht hsingle_mem)
    have h2 : cM.1 - gM.1 = (ϖ ^ k : 𝒪[E]) • (((ϖ : E) ^ s) •
        ((((ϖ : E) ^ t) • eM.1) * Matrix.single (0 : Fin (n + 1)) 0 a.1)) := by
      have hsm_single : Matrix.single (0 : Fin (n + 1)) (0 : Fin (n + 1)) ((cD : D) - (d0 : D)) =
          ((ϖ : E) ^ (k + s + t)) • Matrix.single (0 : Fin (n + 1)) (0 : Fin (n + 1)) a.1 := by
        rw [ha_eq]; ext i j
        by_cases h : (0 : Fin (n + 1)) = i ∧ (0 : Fin (n + 1)) = j <;> simp [Matrix.single, h]
      rw [h1]
      trans eM.1 * (((ϖ : E) ^ (k + s + t)) • Matrix.single (0 : Fin (n + 1)) (0 : Fin (n + 1)) a.1)
      · exact congrArg (eM.1 * ·) hsm_single
      · rw [mul_smul_comm, ← algebraMap_smul E (ϖ ^ k : 𝒪[E])]
        simp only [smul_mul_assoc, smul_smul, ← pow_add]
        congr 1; rw [map_pow]
        change (ϖ : E) ^ (k + s + t) = (ϖ : E) ^ k * (ϖ : E) ^ (s + t)
        rw [← pow_add, add_assoc]
    rw [h2, hϖ_span, Ideal.span_singleton_pow]
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) hprod_Λ'
  let c : Aˣ := Units.map Φ.symm.toMonoidHom cM
  have hc_comm : c ∈ commutator Aˣ := by
    have hle : Subgroup.map (Units.map Φ.symm.toMonoidHom)
        (commutator (Matrix (Fin (n + 1)) (Fin (n + 1)) D)ˣ) ≤ commutator Aˣ := by
      rw [commutator_def, Subgroup.map_commutator]; exact Subgroup.commutator_mono le_top le_top
    exact hle ⟨cM, hcM_comm, rfl⟩
  refine ⟨c, hc_comm, ?_⟩
  have hΦ_diff : Φ ((c : A) - (g : A)) = cM.1 - gM.1 := by
    rw [map_sub]; change Φ (Φ.symm cM.1) - Φ (g : A) = _; rw [AlgEquiv.apply_symm_apply]; rfl
  have hΦ_map : (Subalgebra.toSubmodule Λ').map (Φ.symm.toLinearMap.restrictScalars 𝒪[E]) =
      Subalgebra.toSubmodule Λ := by
    ext x; constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
    · intro hx; exact ⟨Φ x, ⟨x, hx, rfl⟩, Φ.symm_apply_apply x⟩
  rw [← hΦ_map, ← Submodule.map_smul'']
  exact ⟨cM.1 - gM.1, hdiff_M, by
    change Φ.symm (cM.1 - gM.1) = (c : A) - (g : A); rw [← hΦ_diff, AlgEquiv.symm_apply_apply]⟩

end NakayamaMatsushimaMain

end PaperLib.IntegralOrder
