/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.FiniteStability
public import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Connected.Comultiplication
public import TauCeti.AlgebraicGeometry.AugmentationPoint.ConnectedComponent

import TauCeti.Algebra.Bialgebra.Quotient

/-!
# Geometric Connectedness and Identity Component Hopf Ideal over Arbitrary Fields

This module proves that if a commutative `k`-algebra `B` over an arbitrary field `k` has connected
prime spectrum and admits a `k`-rational point `ε : B →ₐ[k] k`, then `AlgebraicClosure k ⊗[k] B`
remains connected (Stacks 04KV). As consequences, for any finite-type commutative Hopf algebra `H`
over an arbitrary field `k`, the augmentation-component idempotent commutes with base change to
`AlgebraicClosure k`, the connected-component ideal of the augmentation point is a `HopfIdeal k H`,
and its quotient is nontrivial and geometrically connected.

## Main declarations

* `connectedSpace_algebraicClosure_tensorProduct_of_aug`: geometric connectedness of a connected
  `k`-algebra admitting a `k`-rational point (Stacks 04KV).
* `one_tmul_connectedComponentIdempotent_eq`: base-change compatibility of the augmentation
  connected-component idempotent to `AlgebraicClosure k`.
* `identityComponentHopfIdealAnyField`: the identity-component `HopfIdeal k H` over an arbitrary
  field `k`.
* `identityComponentHopfIdealAnyField_toIdeal`: identification of its underlying ideal with
  `PrimeSpectrum.connectedComponentIdeal (Bialgebra.augmentationPoint k H)`.
* `nontrivial_quotient_identityComponentHopfIdealAnyField`: non-vacuity witness showing that the
  identity-component quotient `H ⧸ (identityComponentHopfIdealAnyField k H).toIdeal` is nontrivial.
* `geometricallyConnected_quotient_identityComponentHopfIdealAnyField`: geometric connectedness of
  the identity-component quotient Hopf algebra.
* `kernelPoint_mem_connectedComponent_of_connected_path`: two `k`-points linked by a map from a
  connected `k`-algebra lie in the same connected component.
-/

public section

open scoped TensorProduct
open AlgebraicGeometry TauCeti

namespace AlgebraicGeometry.Parahoric

universe u v

private theorem isIdempotentElem_pow_of_pos {R : Type*} [Monoid R] {e : R}
    (he : IsIdempotentElem e) {n : ℕ} (hn : 0 < n) : e ^ n = e := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih (Nat.succ_pos m), he]

/-- Helper equivalence `((S ⊗[k] B) ⊗[S] K) ≃ₐ[k] (K ⊗[k] B)` for a field tower `k → S → K`. -/
private noncomputable def tensorTowerAlgEquiv (k S K B : Type*) [CommRing k] [CommRing S]
    [CommRing K] [CommRing B] [Algebra k S] [Algebra k K] [Algebra S K] [IsScalarTower k S K]
    [Algebra k B] :
    ((S ⊗[k] B) ⊗[S] K) ≃ₐ[k] (K ⊗[k] B) := by
  let mapSB : (S ⊗[k] B) →ₐ[S] (K ⊗[k] B) :=
    { toRingHom :=
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k S K) (AlgHom.id k B)).toRingHom
      commutes' := fun s => by
        change (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k S K) (AlgHom.id k B))
          (s ⊗ₜ[k] 1) = algebraMap S K s ⊗ₜ[k] 1
        simp }
  let toF : ((S ⊗[k] B) ⊗[S] K) →ₐ[S] (K ⊗[k] B) :=
    Algebra.TensorProduct.lift mapSB
      ((Algebra.ofId K (K ⊗[k] B)).restrictScalars S)
      (fun _ _ => Commute.all _ _)
  let invF : (K ⊗[k] B) →ₐ[k] ((S ⊗[k] B) ⊗[S] K) :=
    Algebra.TensorProduct.lift
      ((Algebra.TensorProduct.includeRight (R := S) (A := S ⊗[k] B) (B := K)).restrictScalars k)
      ((Algebra.TensorProduct.includeLeft (R := S) (S := S) (A := S ⊗[k] B) (B := K)
        |>.restrictScalars k).comp
        (Algebra.TensorProduct.includeRight (R := k) (A := S) (B := B)))
      (fun _ _ => Commute.all _ _)
  refine AlgEquiv.ofAlgHom (toF.restrictScalars k) invF ?_ ?_
  · ext x
    · simp [toF, invF, mapSB, Algebra.TensorProduct.algebraMap_apply]
    · simp [toF, invF, mapSB]
  · apply AlgHom.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul sb x =>
      induction sb using TensorProduct.inductionOn with
      | add u v hu hv => simp [TensorProduct.add_tmul, map_add, hu, hv]
      | tmul s b =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, AlgHom.coe_restrictScalars',
          Algebra.TensorProduct.lift_tmul, toF, mapSB]
        change invF ((algebraMap S K s ⊗ₜ[k] b) * (x ⊗ₜ[k] 1)) = (s ⊗ₜ[k] b) ⊗ₜ[S] x
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        simp only [invF, Algebra.TensorProduct.lift_tmul, AlgHom.coe_restrictScalars',
          AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply,
          Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, mul_one]
        rw [show algebraMap S K s * x = s • x from (Algebra.smul_def s x).symm,
          TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          show s • ((1 : S) ⊗ₜ[k] b) = s ⊗ₜ[k] b by
            rw [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply,
              Algebra.algebraMap_self, RingHom.id_apply,
              Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]]

/-- Any `z : S ⊗[k] B` lies in the image of `L ⊗[k] B → S ⊗[k] B` for a finite-dimensional
intermediate field `L` of `S / k` when `S / k` is algebraic. -/
private theorem exists_finiteDimensional_intermediateField_tensor {k S : Type u} [Field k]
    [Field S] [Algebra k S] [Algebra.IsAlgebraic k S] {B : Type v} [CommRing B] [Algebra k B]
    (z : S ⊗[k] B) :
    ∃ (L : IntermediateField k S), FiniteDimensional k L ∧
      ∃ zL : L ⊗[k] B, Algebra.TensorProduct.map L.val (AlgHom.id k B) zL = z := by
  have hfin : ∃ s : Finset S,
      ∃ zL : IntermediateField.adjoin k (s : Set S) ⊗[k] B,
        Algebra.TensorProduct.map (IntermediateField.adjoin k (s : Set S)).val
          (AlgHom.id k B) zL = z := by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      refine ⟨{a},
        ⟨a, IntermediateField.subset_adjoin k (({a} : Finset S) : Set S) (by simp)⟩ ⊗ₜ[k] b, ?_⟩
      change (a : S) ⊗ₜ[k] b = a ⊗ₜ[k] b
      rfl
    | add x y hx hy =>
      obtain ⟨sx, zx, hzx⟩ := hx
      obtain ⟨sy, zy, hzy⟩ := hy
      classical
      refine ⟨sx ∪ sy, ?_⟩
      let Lx := IntermediateField.adjoin k (sx : Set S)
      let Ly := IntermediateField.adjoin k (sy : Set S)
      let Lxy := IntermediateField.adjoin k ((sx ∪ sy : Finset S) : Set S)
      have hle_x : Lx ≤ Lxy := IntermediateField.adjoin.mono k _ _ (by simp)
      have hle_y : Ly ≤ Lxy := IntermediateField.adjoin.mono k _ _ (by simp)
      refine ⟨Algebra.TensorProduct.map (IntermediateField.inclusion hle_x) (AlgHom.id k B) zx +
          Algebra.TensorProduct.map (IntermediateField.inclusion hle_y) (AlgHom.id k B) zy, ?_⟩
      rw [map_add, ← AlgHom.comp_apply, ← AlgHom.comp_apply,
        ← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp]
      have h1 : Lxy.val.comp (IntermediateField.inclusion hle_x) = Lx.val := rfl
      have h2 : Lxy.val.comp (IntermediateField.inclusion hle_y) = Ly.val := rfl
      rw [h1, h2, AlgHom.comp_id, hzx, hzy]
  obtain ⟨s, zL, hzL⟩ := hfin
  refine ⟨IntermediateField.adjoin k (s : Set S), ?_, zL, hzL⟩
  exact IntermediateField.finiteDimensional_adjoin fun a _ =>
    (Algebra.IsAlgebraic.isAlgebraic (R := k) a).isIntegral

/-- Galois descent for a fixed element in `E ⊗[k] B` when `E / k` is finite Galois. -/
private theorem exists_one_tmul_of_galois_invariant {k E : Type u} [Field k] [Field E]
    [Algebra k E] [IsGalois k E] [FiniteDimensional k E] {B : Type v} [CommRing B] [Algebra k B]
    (f : E ⊗[k] B)
    (hinv : ∀ τ : E ≃ₐ[k] E, Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id k B) f = f) :
    ∃ f₀ : B, (1 : E) ⊗ₜ[k] f₀ = f := by
  classical
  let v := Module.Basis.ofVectorSpace k B
  let coord (i : Module.Basis.ofVectorSpaceIndex k B) : E ⊗[k] B →ₗ[k] E :=
    TensorProduct.lift
      { toFun := fun x =>
          { toFun := fun b => v.repr b i • x
            map_add' := fun b₁ b₂ => by simp [add_smul]
            map_smul' := fun r b => by
              rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply] }
        map_add' := fun x₁ x₂ => by ext b; simp [smul_add]
        map_smul' := fun r x => by ext b; exact smul_comm (v.repr b i) r x }
  have hcoord_tmul : ∀ i (x : E) (b : B), coord i (x ⊗ₜ[k] b) = v.repr b i • x :=
    fun _ _ _ => rfl
  have hcoord_gal : ∀ i (τ : E ≃ₐ[k] E) (z : E ⊗[k] B),
      coord i (Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id k B) z) = τ (coord i z) := by
    intro i τ z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul x b =>
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom,
        hcoord_tmul, hcoord_tmul, map_smul]
  have hdecomp : ∀ z : E ⊗[k] B, ∃ (s : Finset (Module.Basis.ofVectorSpaceIndex k B))
      (g : Module.Basis.ofVectorSpaceIndex k B → E),
      z = ∑ i ∈ s, g i ⊗ₜ[k] v i := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x b =>
      refine ⟨(v.repr b).support, fun i => v.repr b i • x, ?_⟩
      have hb : b = ∑ i ∈ (v.repr b).support, v.repr b i • v i := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (v.linearCombination_repr b).symm
      conv_lhs => rw [hb]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    | add x y hx hy =>
      obtain ⟨sx, gx, rfl⟩ := hx
      obtain ⟨sy, gy, rfl⟩ := hy
      refine ⟨sx ∪ sy,
        fun i => (if i ∈ sx then gx i else 0) + (if i ∈ sy then gy i else 0), ?_⟩
      simp_rw [TensorProduct.add_tmul, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_subset Finset.subset_union_left]
        · exact Finset.sum_congr rfl fun i hi => by simp [hi]
        · intro i _ hi; simp [hi]
      · rw [← Finset.sum_subset Finset.subset_union_right]
        · exact Finset.sum_congr rfl fun i hi => by simp [hi]
        · intro i _ hi; simp [hi]
  obtain ⟨s, g, hf_eq⟩ := hdecomp f
  have hg_eq : ∀ i ∈ s, g i = coord i f := by
    intro i hi
    rw [hf_eq, map_sum]
    have hterm : ∀ j, coord i (g j ⊗ₜ[k] v j) = if j = i then g j else 0 := by
      intro j
      rw [hcoord_tmul, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' s i g]
    simp [hi]
  have hcoord_in_k : ∀ i, ∃ c : k, algebraMap k E c = coord i f := by
    intro i
    have hfix : ∀ τ : E ≃ₐ[k] E, τ (coord i f) = coord i f := fun τ => by
      rw [← hcoord_gal, hinv τ]
    exact (IsGalois.mem_range_algebraMap_iff_fixed (coord i f)).mpr hfix
  let cF : Module.Basis.ofVectorSpaceIndex k B → k := fun i => (hcoord_in_k i).choose
  have hcF : ∀ i, algebraMap k E (cF i) = coord i f := fun i => (hcoord_in_k i).choose_spec
  refine ⟨∑ i ∈ s, cF i • v i, ?_⟩
  rw [hf_eq, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← Algebra.algebraMap_eq_smul_one,
    hcF i, ← hg_eq i hi]

/-- **Stacks 04KV**: If `B` is a commutative `k`-algebra with connected prime spectrum and a
`k`-rational point `ε : B →ₐ[k] k`, then `AlgebraicClosure k ⊗[k] B` has connected prime
spectrum. -/
theorem connectedSpace_algebraicClosure_tensorProduct_of_aug (k : Type u) [Field k]
    {B : Type v} [CommRing B] [Algebra k B] [ConnectedSpace (PrimeSpectrum B)]
    (ε : B →ₐ[k] k) :
    ConnectedSpace (PrimeSpectrum (AlgebraicClosure k ⊗[k] B)) := by
  let K := AlgebraicClosure k
  let S := separableClosure k K
  have hK_nontriv : Nontrivial (K ⊗[k] B) := by
    let εK : K ⊗[k] B →ₐ[K] K :=
      Algebra.TensorProduct.lift (AlgHom.id K K)
        ((Algebra.ofId k K).comp ε) (fun _ _ => Commute.all _ _)
    exact RingHom.domain_nontrivial εK.toRingHom
  rw [TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one]
  intro e he
  let eqv := tensorTowerAlgEquiv k S K B
  have he' : IsIdempotentElem (eqv.symm e) := he.map eqv.symm.toRingHom
  obtain ⟨n, hn_pos, eS, heS_eq⟩ :=
    IsPurelyInseparable.exists_pow_mem_range_tensorProduct (k := S) (K := K) (eqv.symm e)
  rw [isIdempotentElem_pow_of_pos he' hn_pos] at heS_eq
  have heqv_one : ∀ z : S ⊗[k] B,
      eqv (z ⊗ₜ[S] (1 : K)) = Algebra.TensorProduct.map S.val (AlgHom.id k B) z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
    | tmul s b =>
      simp only [eqv, tensorTowerAlgEquiv, AlgEquiv.ofAlgHom_apply, AlgHom.coe_restrictScalars',
        Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one,
        mul_one]
      rfl
  have he_from_S : Algebra.TensorProduct.map S.val (AlgHom.id k B) eS = e := by
    have h1 := congrArg eqv heS_eq
    rw [eqv.apply_symm_apply] at h1
    rw [← h1]
    exact (heqv_one eS).symm
  obtain ⟨L, hL_fin, eL, heL_eq⟩ := exists_finiteDimensional_intermediateField_tensor eS
  let L_in_K : IntermediateField k K := L.map S.val
  have hL_sep : Algebra.IsSeparable k L_in_K :=
    (le_separableClosure_iff k K L_in_K).mp (fun x ⟨y, _, hy⟩ => hy ▸ y.2)
  have hL_finK : FiniteDimensional k L_in_K :=
    Module.Finite.equiv (L.equivMap S.val).toLinearEquiv
  let E : IntermediateField k K := IntermediateField.normalClosure k L_in_K K
  have hE_gal : IsGalois k E := IsGalois.normalClosure_of_isSeparable k L_in_K K
  have hE_fin : FiniteDimensional k E := normalClosure.is_finiteDimensional k L_in_K K
  let L_to_E : L →ₐ[k] E :=
    (IntermediateField.inclusion (IntermediateField.le_normalClosure (K := L_in_K))).comp
      (L.equivMap S.val).toAlgHom
  have hLE_comp : E.val.comp L_to_E = S.val.comp L.val := by
    ext x; rfl
  let eE : E ⊗[k] B := Algebra.TensorProduct.map L_to_E (AlgHom.id k B) eL
  have he_from_E : Algebra.TensorProduct.map E.val (AlgHom.id k B) eE = e := by
    dsimp only [eE]
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, hLE_comp,
      Algebra.TensorProduct.map_comp, AlgHom.comp_apply, heL_eq, he_from_S]
  have hE_inj : Function.Injective (Algebra.TensorProduct.map E.val (AlgHom.id k B)) := by
    have h1 : Function.Injective (LinearMap.rTensor B E.val.toLinearMap) :=
      Module.Flat.rTensor_preserves_injective_linearMap E.val.toLinearMap E.val.injective
    exact h1
  have heE_idem : IsIdempotentElem eE := by
    apply hE_inj
    rw [map_mul, he_from_E]
    exact he
  let εE : E ⊗[k] B →ₐ[E] E :=
    Algebra.TensorProduct.lift (AlgHom.id E E)
      ((Algebra.ofId k E).comp ε) (fun _ _ => Commute.all _ _)
  have hεE_gal : ∀ (τ : E ≃ₐ[k] E) (z : E ⊗[k] B),
      εE (Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id k B) z) = τ (εE z) := by
    intro τ z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul x b =>
      simp only [εE, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom,
        Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, Algebra.ofId_apply, map_mul,
        AlgEquiv.commutes]
  have hmain : ∀ u : E ⊗[k] B, IsIdempotentElem u → εE u = 1 → u = 1 := by
    intro u hu hεu
    classical
    let _ : Fintype (E ≃ₐ[k] E) := Fintype.ofFinite (E ≃ₐ[k] E)
    let f : E ⊗[k] B := ∏ σ : E ≃ₐ[k] E, Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k B) u
    have hf_idem : IsIdempotentElem f := by
      dsimp only [f]
      rw [IsIdempotentElem, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun σ _ => ?_
      rw [← map_mul, hu]
    have hf_ε : εE f = 1 := by
      dsimp only [f]
      rw [map_prod]
      exact Finset.prod_eq_one fun σ _ => by rw [hεE_gal, hεu, map_one]
    have hf_inv : ∀ τ : E ≃ₐ[k] E, Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id k B) f = f := by
      intro τ
      dsimp only [f]
      rw [map_prod]
      refine Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
      rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]
      rfl
    have huf : u * f = f := by
      dsimp only [f]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : E ≃ₐ[k] E))]
      have h1 : Algebra.TensorProduct.map (1 : E ≃ₐ[k] E).toAlgHom (AlgHom.id k B) u = u := by
        have : (1 : E ≃ₐ[k] E).toAlgHom = AlgHom.id k E := rfl
        rw [this, Algebra.TensorProduct.map_id, AlgHom.id_apply]
      rw [h1, ← mul_assoc, hu]
    obtain ⟨f₀, hf₀⟩ := exists_one_tmul_of_galois_invariant f hf_inv
    have hinc_inj : Function.Injective
        (Algebra.TensorProduct.includeRight (R := k) (A := E) (B := B)) :=
      Algebra.TensorProduct.includeRight_injective (algebraMap k E).injective
    have hf₀_idem : IsIdempotentElem f₀ := by
      apply hinc_inj
      rw [map_mul]
      change ((1 : E) ⊗ₜ[k] f₀) * ((1 : E) ⊗ₜ[k] f₀) = (1 : E) ⊗ₜ[k] f₀
      rw [hf₀]
      exact hf_idem
    have hf₀_ne0 : f₀ ≠ 0 := by
      intro h0
      rw [h0, TensorProduct.tmul_zero] at hf₀
      rw [← hf₀, map_zero] at hf_ε
      exact zero_ne_one hf_ε
    have hf₀_one : f₀ = 1 :=
      (hf₀_idem.eq_zero_or_eq_one_of_preconnectedSpace).resolve_left hf₀_ne0
    have hf_one : f = 1 := by
      rw [← hf₀, hf₀_one]
      rfl
    rw [hf_one, mul_one] at huf
    exact huf
  have hεE_idem : IsIdempotentElem (εE eE) := heE_idem.map εE.toRingHom
  rcases (IsIdempotentElem.iff_eq_zero_or_one.mp hεE_idem) with h0 | h1
  · left
    have h1sub : 1 - eE = 1 :=
      hmain (1 - eE) heE_idem.one_sub (by rw [map_sub, map_one, h0, sub_zero])
    have heE0 : eE = 0 := sub_eq_self.mp h1sub
    rw [← he_from_E, heE0, map_zero]
  · right
    have heE1 : eE = 1 := hmain eE heE_idem h1
    rw [← he_from_E, heE1, map_one]

/-- Helper equivalence `K ⊗[k] (H ⧸ I) ≃ₐ[K] (K ⊗[k] H) ⧸ IK` when `I = (1 - e₀)` and
`IK = (1 - 1 ⊗ₜ e₀)`. -/
private noncomputable def tensorQuotientIdemEquiv (k K : Type u) [Field k] [Field K] [Algebra k K]
    {H : Type v} [CommRing H] [Algebra k H] (e₀ : H) {I : Ideal H}
    (hI : I = Ideal.span {1 - e₀}) {IK : Ideal (K ⊗[k] H)}
    (hIK : IK = Ideal.span {(1 : K ⊗[k] H) - (1 : K) ⊗ₜ[k] e₀}) :
    (K ⊗[k] (H ⧸ I)) ≃ₐ[K] ((K ⊗[k] H) ⧸ IK) := by
  let eK : K ⊗[k] H := (1 : K) ⊗ₜ[k] e₀
  let toF : K ⊗[k] (H ⧸ I) →ₐ[K] (K ⊗[k] H) ⧸ IK :=
    Algebra.TensorProduct.lift (Algebra.ofId K _)
      (Ideal.Quotient.liftₐ I
        (((Ideal.Quotient.mkₐ K IK).restrictScalars k).comp
          (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := H)))
        (fun x hx => by
          rw [hI, Ideal.mem_span_singleton] at hx
          obtain ⟨r, rfl⟩ := hx
          change Ideal.Quotient.mk IK ((1 : K) ⊗ₜ[k] ((1 - e₀) * r)) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem, hIK]
          have hmul : (1 : K) ⊗ₜ[k] ((1 - e₀) * r) = (1 - eK) * ((1 : K) ⊗ₜ[k] r) := by
            rw [sub_mul, one_mul, TensorProduct.tmul_sub, sub_mul, one_mul,
              Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          rw [hmul]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))))
      (fun _ _ => Commute.all _ _)
  let invF : ((K ⊗[k] H) ⧸ IK) →ₐ[K] K ⊗[k] (H ⧸ I) :=
    Ideal.Quotient.liftₐ IK
      (Algebra.TensorProduct.map (AlgHom.id K K) (Ideal.Quotient.mkₐ k I))
      (fun x hx => by
        rw [hIK, Ideal.mem_span_singleton] at hx
        obtain ⟨r, rfl⟩ := hx
        rw [map_mul, map_sub, map_one]
        have h1 : Algebra.TensorProduct.map (AlgHom.id K K) (Ideal.Quotient.mkₐ k I) eK = 1 := by
          rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
          have hq : Ideal.Quotient.mkₐ k I e₀ = 1 := by
            rw [← sub_eq_zero, ← neg_eq_zero, neg_sub]
            change Ideal.Quotient.mk I (1 - e₀) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem, hI]
            exact Ideal.subset_span (Set.mem_singleton _)
          rw [hq]; rfl
        rw [h1, sub_self, zero_mul])
  refine AlgEquiv.ofAlgHom toF invF ?_ ?_
  · apply Ideal.Quotient.algHom_ext K
    ext x
    change toF (invF (Ideal.Quotient.mk IK ((1 : K) ⊗ₜ[k] x))) =
      Ideal.Quotient.mk IK ((1 : K) ⊗ₜ[k] x)
    have h1 : invF (Ideal.Quotient.mk IK ((1 : K) ⊗ₜ[k] x)) =
        (1 : K) ⊗ₜ[k] Ideal.Quotient.mk I x := rfl
    rw [h1]
    simp only [toF, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  · ext y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective k I y
    change invF (toF ((1 : K) ⊗ₜ[k] Ideal.Quotient.mk I x)) =
      (1 : K) ⊗ₜ[k] Ideal.Quotient.mk I x
    have h1 : toF ((1 : K) ⊗ₜ[k] Ideal.Quotient.mk I x) =
        Ideal.Quotient.mk IK ((1 : K) ⊗ₜ[k] x) := by
      simp only [toF, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      rfl
    rw [h1]
    rfl

/-- Base-change compatibility of the augmentation component idempotent for a finite-type
commutative Hopf algebra over an arbitrary field `k`. -/
theorem one_tmul_connectedComponentIdempotent_eq (k : Type u) [Field k]
    {H : Type v} [CommRing H] [_root_.HopfAlgebra k H] [Algebra.FiniteType k H] :
    let _ : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
    let _ : LocallyConnectedSpace (PrimeSpectrum H) := inferInstance
    let K := AlgebraicClosure k
    let _ : IsNoetherianRing (K ⊗[k] H) := Algebra.FiniteType.isNoetherianRing K (K ⊗[k] H)
    let _ : LocallyConnectedSpace (PrimeSpectrum (K ⊗[k] H)) := inferInstance
    (1 : K) ⊗ₜ[k] PrimeSpectrum.connectedComponentIdempotent
        (Bialgebra.augmentationPoint k H : PrimeSpectrum H) =
      PrimeSpectrum.connectedComponentIdempotent
        (Bialgebra.augmentationPoint K (K ⊗[k] H) : PrimeSpectrum (K ⊗[k] H)) := by
  let _ : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  let _ : LocallyConnectedSpace (PrimeSpectrum H) := inferInstance
  let K := AlgebraicClosure k
  let _ : IsNoetherianRing (K ⊗[k] H) := Algebra.FiniteType.isNoetherianRing K (K ⊗[k] H)
  let _ : LocallyConnectedSpace (PrimeSpectrum (K ⊗[k] H)) := inferInstance
  let z₀ : PrimeSpectrum H := Bialgebra.augmentationPoint k H
  let zK : PrimeSpectrum (K ⊗[k] H) := Bialgebra.augmentationPoint K (K ⊗[k] H)
  let e₀ : H := PrimeSpectrum.connectedComponentIdempotent z₀
  let I : Ideal H := PrimeSpectrum.connectedComponentIdeal z₀
  have hI_eq : I = Ideal.span {1 - e₀} := Ideal.ext fun r => by
    rw [PrimeSpectrum.mem_connectedComponentIdeal_iff, Ideal.mem_span_singleton']
  let _ : ConnectedSpace (PrimeSpectrum (H ⧸ I)) :=
    PrimeSpectrum.connectedSpace_quotient_connectedComponentIdeal z₀
  let εB : (H ⧸ I) →ₐ[k] k :=
    AlgHom.kernelPointConnectedComponentAlgHom (Bialgebra.counitAlgHom k H)
  have hconnKB : ConnectedSpace (PrimeSpectrum (K ⊗[k] (H ⧸ I))) :=
    connectedSpace_algebraicClosure_tensorProduct_of_aug k εB
  let eK : K ⊗[k] H := (1 : K) ⊗ₜ[k] e₀
  have heK_idem : IsIdempotentElem eK :=
    (PrimeSpectrum.isIdempotentElem_connectedComponentIdempotent z₀).map
      (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := H)).toRingHom
  let IK : Ideal (K ⊗[k] H) := Ideal.span {1 - eK}
  let qEquiv : (K ⊗[k] (H ⧸ I)) ≃ₐ[K] ((K ⊗[k] H) ⧸ IK) :=
    tensorQuotientIdemEquiv k K e₀ hI_eq rfl
  have hconnQ : ConnectedSpace (PrimeSpectrum ((K ⊗[k] H) ⧸ IK)) :=
    (PrimeSpectrum.homeomorphOfRingEquiv qEquiv.toRingEquiv).connectedSpace_iff.mp hconnKB
  have hbasic_eq_zero :
      (PrimeSpectrum.basicOpen eK : Set (PrimeSpectrum (K ⊗[k] H))) =
        PrimeSpectrum.zeroLocus (IK : Set (K ⊗[k] H)) := by
    ext p
    simp only [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, PrimeSpectrum.mem_zeroLocus, IK,
      SetLike.coe_subset_coe, Ideal.span_singleton_le_iff_mem]
    constructor
    · intro he_not
      have hmul : eK * (1 - eK) ∈ p.asIdeal := by
        rw [mul_sub, mul_one, heK_idem, sub_self]
        exact p.asIdeal.zero_mem
      exact (p.isPrime.mem_or_mem hmul).resolve_left he_not
    · intro h1sub he_mem
      have h1 : (1 : K ⊗[k] H) ∈ p.asIdeal := by
        simpa using p.asIdeal.add_mem he_mem h1sub
      exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  have haug_mem : zK ∈ (PrimeSpectrum.basicOpen eK : Set (PrimeSpectrum (K ⊗[k] H))) := by
    change eK ∉ (Bialgebra.counitAlgHom K (K ⊗[k] H)).kernelPoint.asIdeal
    rw [AlgHom.kernelPoint_asIdeal, RingHom.mem_ker, RingHom.coe_coe,
      Bialgebra.counitAlgHom_apply]
    have hε : Coalgebra.counit (R := K) eK = 1 := by
      dsimp only [eK]
      rw [TensorProduct.counit_tmul]
      have h0 : (Bialgebra.counitAlgHom k H) e₀ = 1 :=
        AlgHom.map_connectedComponentIdempotent_kernelPoint_eq_one (Bialgebra.counitAlgHom k H)
      rw [Bialgebra.counitAlgHom_apply] at h0
      rw [h0]
      simp
    rw [hε]
    exact one_ne_zero
  have hpre : IsPreconnected (PrimeSpectrum.basicOpen eK : Set (PrimeSpectrum (K ⊗[k] H))) := by
    rw [hbasic_eq_zero]
    have hrange : Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk IK)) =
        PrimeSpectrum.zeroLocus (IK : Set (K ⊗[k] H)) := by
      simpa using _root_.range_comap_of_surjective _ (Ideal.Quotient.mk IK)
        Ideal.Quotient.mk_surjective
    rw [← hrange, ← Set.image_univ]
    exact isPreconnected_univ.image _ (PrimeSpectrum.continuous_comap _).continuousOn
  have hclopen : IsClopen (PrimeSpectrum.basicOpen eK : Set (PrimeSpectrum (K ⊗[k] H))) := by
    refine ⟨?_, (PrimeSpectrum.basicOpen eK).isOpen⟩
    rw [hbasic_eq_zero]
    exact PrimeSpectrum.isClosed_zeroLocus _
  have hcomp_eq : (PrimeSpectrum.basicOpen eK : Set (PrimeSpectrum (K ⊗[k] H))) =
      connectedComponent zK :=
    Set.Subset.antisymm (hpre.subset_connectedComponent haug_mem)
      (hclopen.connectedComponent_subset haug_mem)
  exact (PrimeSpectrum.eq_connectedComponentIdempotent_iff heK_idem zK).mpr hcomp_eq

/-- Helper equivalence `K ⊗[k] (B ⊗[k] B) ≃ₐ[K] (K ⊗[k] B) ⊗[K] (K ⊗[k] B)`. -/
private noncomputable def tensorSquareBaseChangeEquiv (k K : Type u) [CommRing k] [CommRing K]
    [Algebra k K] (B : Type v) [CommRing B] [Algebra k B] :
    (K ⊗[k] (B ⊗[k] B)) ≃ₐ[K] ((K ⊗[k] B) ⊗[K] (K ⊗[k] B)) := by
  let fwd : (K ⊗[k] (B ⊗[k] B)) →ₐ[K] ((K ⊗[k] B) ⊗[K] (K ⊗[k] B)) :=
    Algebra.TensorProduct.lift (Algebra.ofId K _)
      (Algebra.TensorProduct.lift
        ((Algebra.TensorProduct.includeLeft (R := K) (S := K)).restrictScalars k |>.comp
          (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := B)))
        ((Algebra.TensorProduct.includeRight (R := K)).restrictScalars k |>.comp
          (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := B)))
        (fun _ _ => Commute.all _ _))
      (fun _ _ => Commute.all _ _)
  let bwd : ((K ⊗[k] B) ⊗[K] (K ⊗[k] B)) →ₐ[K] (K ⊗[k] (B ⊗[k] B)) :=
    Algebra.TensorProduct.lift
      (Algebra.TensorProduct.map (AlgHom.id K K)
        (Algebra.TensorProduct.includeLeft (R := k) (S := k)))
      (Algebra.TensorProduct.map (AlgHom.id K K)
        (Algebra.TensorProduct.includeRight (R := k)))
      (fun _ _ => Commute.all _ _)
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AlgHom.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul a b =>
      induction a using TensorProduct.inductionOn with
      | add u v hu hv => simp [TensorProduct.add_tmul, map_add, hu, hv]
      | tmul c₁ x₁ =>
        induction b using TensorProduct.inductionOn with
        | add u v hu hv => simp [TensorProduct.tmul_add, map_add, hu, hv]
        | tmul c₂ x₂ =>
          simp only [AlgHom.comp_apply, AlgHom.id_apply, bwd, fwd, Algebra.TensorProduct.lift_tmul,
            Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.includeLeft_apply,
            Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
            one_mul, mul_one, Algebra.ofId_apply, AlgHom.coe_restrictScalars']
          rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
            Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            one_mul, mul_one, Algebra.algebraMap_self, RingHom.id_apply,
            show (c₁ * c₂) ⊗ₜ[k] x₁ = c₂ • (c₁ ⊗ₜ[k] x₁) by
              rw [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply,
                Algebra.algebraMap_self, RingHom.id_apply,
                Algebra.TensorProduct.tmul_mul_tmul, mul_comm c₂ c₁, one_mul],
            TensorProduct.smul_tmul, one_mul, Algebra.smul_def,
            Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  · apply AlgHom.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul c ab =>
      induction ab using TensorProduct.inductionOn with
      | add u v hu hv => simp [TensorProduct.tmul_add, map_add, hu, hv]
      | tmul x₁ x₂ =>
        simp [fwd, bwd, Algebra.TensorProduct.algebraMap_apply,
          Algebra.TensorProduct.tmul_mul_tmul]

/-- The identity-component Hopf ideal of a finite-type commutative Hopf algebra over an arbitrary
field `k`. -/
noncomputable def identityComponentHopfIdealAnyField (k : Type u) [Field k]
    (H : Type v) [CommRing H] [_root_.HopfAlgebra k H] [Algebra.FiniteType k H] :
    HopfIdeal k H := by
  let _ : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  let _ : LocallyConnectedSpace (PrimeSpectrum H) := inferInstance
  let z₀ : PrimeSpectrum H := Bialgebra.augmentationPoint k H
  let I : Ideal H := PrimeSpectrum.connectedComponentIdeal z₀
  let e₀ : H := PrimeSpectrum.connectedComponentIdempotent z₀
  have hI_eq : I = Ideal.span {1 - e₀} := Ideal.ext fun r => by
    rw [PrimeSpectrum.mem_connectedComponentIdeal_iff, Ideal.mem_span_singleton']
  have hcomul : ∀ ⦃x : H⦄, x ∈ I →
      Coalgebra.comul (R := k) x ∈
        Ideal.leftTensorIdeal (R := k) (B := H) I ⊔
          Ideal.rightTensorIdeal (R := k) (A := H) I := by
    intro x hx
    obtain ⟨a, rfl⟩ := PrimeSpectrum.mem_connectedComponentIdeal_iff.mp hx
    rw [Bialgebra.comul_mul]
    refine Ideal.mul_mem_left _ _ ?_
    let q : H →ₐ[k] H ⧸ I := Ideal.Quotient.mkₐ k I
    let F : (H ⊗[k] H) →ₐ[k] ((H ⧸ I) ⊗[k] (H ⧸ I)) := Algebra.TensorProduct.map q q
    have hker_eq : RingHom.ker F.toRingHom =
        Ideal.leftTensorIdeal (R := k) (B := H) I ⊔
          Ideal.rightTensorIdeal (R := k) (A := H) I := by
      have hqker : RingHom.ker q = I := Ideal.Quotient.mkₐ_ker k I
      change RingHom.ker (Algebra.TensorProduct.map q q) = _
      simpa only [AlgHom.ker_coe, AlgHom.toRingHom_eq_coe, hqker] using
        AlgHom.ker_tensorProduct_map_eq_leftTensorIdeal_sup_rightTensorIdeal q q
          (Ideal.Quotient.mkₐ_surjective k I) (Ideal.Quotient.mkₐ_surjective k I)
    rw [← hker_eq, RingHom.mem_ker]
    let K := AlgebraicClosure k
    let _ : IsNoetherianRing (K ⊗[k] H) := Algebra.FiniteType.isNoetherianRing K (K ⊗[k] H)
    let _ : LocallyConnectedSpace (PrimeSpectrum (K ⊗[k] H)) := inferInstance
    let zK : PrimeSpectrum (K ⊗[k] H) := Bialgebra.augmentationPoint K (K ⊗[k] H)
    let IK : Ideal (K ⊗[k] H) := PrimeSpectrum.connectedComponentIdeal zK
    have hIK_eq : IK = Ideal.span {(1 : K ⊗[k] H) - (1 : K) ⊗ₜ[k] e₀} := Ideal.ext fun r => by
      rw [PrimeSpectrum.mem_connectedComponentIdeal_iff, Ideal.mem_span_singleton',
        ← one_tmul_connectedComponentIdempotent_eq k (H := H)]
    let qK : (K ⊗[k] H) →ₐ[K] (K ⊗[k] H) ⧸ IK := Ideal.Quotient.mkₐ K IK
    let qEquiv : (K ⊗[k] (H ⧸ I)) ≃ₐ[K] ((K ⊗[k] H) ⧸ IK) :=
      tensorQuotientIdemEquiv k K e₀ hI_eq hIK_eq
    let jB : (H ⧸ I) →ₐ[k] ((K ⊗[k] H) ⧸ IK) :=
      (qEquiv.toAlgHom.restrictScalars k).comp
        (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := H ⧸ I))
    have hjB_mk : ∀ z : H, jB (q z) = qK ((1 : K) ⊗ₜ[k] z) := fun z => by
      change qEquiv ((1 : K) ⊗ₜ[k] Ideal.Quotient.mk I z) = Ideal.Quotient.mk IK ((1 : K) ⊗ₜ[k] z)
      simp only [qEquiv, tensorQuotientIdemEquiv, AlgEquiv.ofAlgHom_apply,
        Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      rfl
    let j2 : ((H ⧸ I) ⊗[k] (H ⧸ I)) →ₐ[k]
        (((K ⊗[k] H) ⧸ IK) ⊗[K] ((K ⊗[k] H) ⧸ IK)) :=
      Algebra.TensorProduct.lift
        ((Algebra.TensorProduct.includeLeft (R := K) (S := K)).restrictScalars k |>.comp jB)
        ((Algebra.TensorProduct.includeRight (R := K)).restrictScalars k |>.comp jB)
        (fun _ _ => Commute.all _ _)
    let eqv2 := tensorSquareBaseChangeEquiv k K (H ⧸ I)
    let q2 := Algebra.TensorProduct.congr qEquiv qEquiv
    have hj2_factor : ∀ u : (H ⧸ I) ⊗[k] (H ⧸ I),
        j2 u = q2 (eqv2 ((1 : K) ⊗ₜ[k] u)) := by
      intro u
      induction u using TensorProduct.inductionOn with
      | add x y hx hy => simp [TensorProduct.tmul_add, map_add, hx, hy]
      | tmul a b =>
        simp [j2, jB, q2, eqv2, tensorSquareBaseChangeEquiv]
    have hj2_inj : Function.Injective j2 := by
      intro u₁ u₂ hu
      have h1 : q2 (eqv2 ((1 : K) ⊗ₜ[k] u₁)) = q2 (eqv2 ((1 : K) ⊗ₜ[k] u₂)) := by
        rw [← hj2_factor, ← hj2_factor, hu]
      exact Algebra.TensorProduct.includeRight_injective (algebraMap k K).injective
        (eqv2.injective (q2.injective h1))
    apply hj2_inj
    rw [map_zero]
    have hcomp_comul : j2 (F (Coalgebra.comul (R := k) (1 - e₀))) =
        Algebra.TensorProduct.map qK qK
          (Coalgebra.comul (R := K) (1 - (1 : K) ⊗ₜ[k] e₀)) := by
      have hgen : ∀ y : H, j2 (F (Coalgebra.comul (R := k) y)) =
          Algebra.TensorProduct.map qK qK (Coalgebra.comul (R := K) ((1 : K) ⊗ₜ[k] y)) := by
        intro y
        rw [TensorProduct.comul_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
        induction Coalgebra.comul (R := k) y using TensorProduct.inductionOn with
        | add u v hu hv => simp [TensorProduct.tmul_add, map_add, hu, hv]
        | tmul a b =>
          simp [j2, F, hjB_mk, qK,
            TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul]
      have h1 := hgen (1 - e₀)
      rwa [TensorProduct.tmul_sub, show (1 : K) ⊗ₜ[k] (1 : H) = 1 from rfl] at h1
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hcomp_comul,
      one_tmul_connectedComponentIdempotent_eq k (H := H)]
    have hmemK := TauCeti.HopfAlgebra.comul_mem_connectedComponentIdeal_augmentationPoint
      (k := K) (H := K ⊗[k] H)
      (PrimeSpectrum.mem_connectedComponentIdeal_iff.mpr ⟨1, one_mul _⟩)
    have hkerK : RingHom.ker (Algebra.TensorProduct.map qK qK).toRingHom =
        Ideal.leftTensorIdeal (R := K) (B := K ⊗[k] H) IK ⊔
          Ideal.rightTensorIdeal (R := K) (A := K ⊗[k] H) IK := by
      have hqkerK : RingHom.ker qK = IK := Ideal.Quotient.mkₐ_ker K IK
      simpa only [AlgHom.ker_coe, AlgHom.toRingHom_eq_coe, hqkerK] using
        AlgHom.ker_tensorProduct_map_eq_leftTensorIdeal_sup_rightTensorIdeal qK qK
          (Ideal.Quotient.mkₐ_surjective K IK) (Ideal.Quotient.mkₐ_surjective K IK)
    rw [← hkerK, RingHom.mem_ker] at hmemK
    exact hmemK
  exact HopfIdeal.ofIdeal I hcomul
    (fun x hx => by
      have hx' : x ∈ RingHom.ker (_root_.Bialgebra.counitAlgHom k H).toRingHom :=
        AlgHom.connectedComponentIdeal_kernelPoint_le_ker (_root_.Bialgebra.counitAlgHom k H) hx
      rw [← Bialgebra.counitAlgHom_apply]
      exact RingHom.mem_ker.mp hx')
    (fun _ hx => (TauCeti.HopfAlgebra.antipode_mem_connectedComponentIdeal_augmentationPoint_iff
      (k := k)).mpr hx)

/-- The underlying ideal of `identityComponentHopfIdealAnyField k H` is the connected-component
ideal of the augmentation point of `H`. -/
@[simp]
theorem identityComponentHopfIdealAnyField_toIdeal (k : Type u) [Field k]
    (H : Type v) [CommRing H] [_root_.HopfAlgebra k H] [Algebra.FiniteType k H] :
    let _ : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
    let _ : LocallyConnectedSpace (PrimeSpectrum H) := inferInstance
    (identityComponentHopfIdealAnyField k H).toIdeal =
      PrimeSpectrum.connectedComponentIdeal
        (Bialgebra.augmentationPoint k H : PrimeSpectrum H) := by
  rfl

/-- The quotient of a finite-type commutative Hopf algebra over a field `k` by its
identity-component Hopf ideal is nontrivial. -/
theorem nontrivial_quotient_identityComponentHopfIdealAnyField (k : Type u) [Field k]
    (H : Type v) [CommRing H] [_root_.HopfAlgebra k H] [Algebra.FiniteType k H] :
    Nontrivial (H ⧸ (identityComponentHopfIdealAnyField k H).toIdeal) :=
  RingHom.domain_nontrivial
    (Bialgebra.counitAlgHom k (H ⧸ (identityComponentHopfIdealAnyField k H).toIdeal)).toRingHom

/-- The quotient of a finite-type commutative Hopf algebra over an arbitrary field `k` by its
identity-component Hopf ideal is geometrically connected. -/
theorem geometricallyConnected_quotient_identityComponentHopfIdealAnyField (k : Type u) [Field k]
    (H : Type v) [CommRing H] [_root_.HopfAlgebra k H] [Algebra.FiniteType k H] :
    TauCeti.geometricallyConnectedCommHopfAlgProperty k
      (_root_.CommHopfAlgCat.of k (H ⧸ (identityComponentHopfIdealAnyField k H).toIdeal)) := by
  let _ : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  let _ : LocallyConnectedSpace (PrimeSpectrum H) := inferInstance
  let I := identityComponentHopfIdealAnyField k H
  rw [TauCeti.geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace_baseChange
    k (AlgebraicClosure k)]
  have hconn : ConnectedSpace (PrimeSpectrum (H ⧸ I.toIdeal)) :=
    PrimeSpectrum.connectedSpace_quotient_connectedComponentIdeal
      (Bialgebra.augmentationPoint k H : PrimeSpectrum H)
  exact connectedSpace_algebraicClosure_tensorProduct_of_aug k
    (Bialgebra.counitAlgHom k (H ⧸ I.toIdeal))

/-- Any two `k`-points lying in the image of a connected `k`-algebra map belong to the same
connected component. -/
theorem kernelPoint_mem_connectedComponent_of_connected_path (k : Type u) [Field k]
    {H C : Type v} [CommRing H] [Algebra k H] [CommRing C] [Algebra k C]
    [ConnectedSpace (PrimeSpectrum C)] (h : H →ₐ[k] C) (p₁ p₂ : C →ₐ[k] k) :
    AlgHom.kernelPoint (p₁.comp h) ∈ connectedComponent (AlgHom.kernelPoint (p₂.comp h)) := by
  have hpre : IsPreconnected (Set.range (PrimeSpectrum.comap h.toRingHom)) := by
    rw [← Set.image_univ]
    exact isPreconnected_univ.image _ (PrimeSpectrum.continuous_comap _).continuousOn
  have hp₁ : AlgHom.kernelPoint (p₁.comp h) ∈ Set.range (PrimeSpectrum.comap h.toRingHom) :=
    ⟨AlgHom.kernelPoint p₁, AlgHom.comap_kernelPoint p₁ h⟩
  have hp₂ : AlgHom.kernelPoint (p₂.comp h) ∈ Set.range (PrimeSpectrum.comap h.toRingHom) :=
    ⟨AlgHom.kernelPoint p₂, AlgHom.comap_kernelPoint p₂ h⟩
  exact hpre.subset_connectedComponent hp₂ hp₁

end AlgebraicGeometry.Parahoric
