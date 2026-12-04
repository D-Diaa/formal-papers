module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.YetterDrinfeld
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Character
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Internal

/-!
# Group-Monoid-Algebra Comodule Descent to Braided Nichols Algebras

Descent of group-monoid-algebra comodules compatible with a braiding from `V` to
`BraidedNicholsAlgebra K V`.

## Main declarations

- `NicholsAlgebra.tensorCoact`, `NicholsAlgebra.tensorComodule`.
- `NicholsAlgebra.IsWeightPreservingBraiding`,
  `NicholsAlgebra.weightProj_mem_braidedNicholsRadical`.
- `NicholsAlgebra.nicholsCoact`, `NicholsAlgebra.nicholsComodule`.

## Source correspondence

- Heckenberger–Schneider, *Proc. London Math. Soc.* (3) 101 (2010), 623–654, §2.
-/

@[expose] public section

open scoped Quandles TensorProduct
open TauCeti.Comodule (weightSpace weightProj weightDecomposition weightDecomposition_sum
  weightDecomposition_apply weightProj_mem_weightSpace weightProj_of_mem weightProj_of_mem_of_ne
  mem_weightSpace coact_weightProj tmul_mem_weightSpace_tensor)

namespace NicholsAlgebra

/-! ### 1. Group-Monoid-Algebra Comodule Descent to `BraidedNicholsAlgebra` -/

section TensorCoactDef

variable {K M V : Type*} [Field K] [Group M] [AddCommGroup V] [Module K V]
variable [TauCeti.Comodule K (MonoidAlgebra K M) V]

variable (K M V) in
/-- `K`-algebra coaction `T(V) →ₐ[K] T(V) ⊗[K] K[M]` lifted from `TauCeti.Comodule.coact` on `V`. -/
noncomputable def tensorCoact :
    TensorAlgebra K V →ₐ[K] TensorAlgebra K V ⊗[K] MonoidAlgebra K M :=
  TensorAlgebra.lift K
    ((TensorAlgebra.ι K).rTensor (MonoidAlgebra K M) ∘ₗ
      TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K M) (M := V))

@[simp] theorem tensorCoact_ι (v : V) :
    tensorCoact K M V (TensorAlgebra.ι K v) =
      (TensorAlgebra.ι K).rTensor (MonoidAlgebra K M)
        (TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K M) v) := by
  simp [tensorCoact]

theorem tensorCoact_ι_of_mem {m : M} {v : V} (hv : v ∈ weightSpace K M V m) :
    tensorCoact K M V (TensorAlgebra.ι K v) =
      TensorAlgebra.ι K v ⊗ₜ[K] MonoidAlgebra.single m (1 : K) := by
  rw [tensorCoact_ι, mem_weightSpace.mp hv, LinearMap.rTensor_tmul]

variable (K M V) in
/-- Canonical `TauCeti.Comodule K (MonoidAlgebra K M)` structure on `TensorAlgebra K V`. -/
@[instance_reducible] noncomputable def tensorComodule :
    TauCeti.Comodule K (MonoidAlgebra K M) (TensorAlgebra K V) where
  coact := (tensorCoact K M V).toLinearMap
  coassoc := by
    refine LinearMap.ext fun u ↦ ?_
    induction u using TensorAlgebra.induction with
    | algebraMap r =>
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Algebra.algebraMap_eq_smul_one, map_smul, map_one]
      rw [Algebra.TensorProduct.one_def]
      simp [MonoidAlgebra.one_def, Algebra.TensorProduct.one_def]
    | ι v =>
      rw [← weightDecomposition_sum (R := K) (G := M) v, Finsupp.sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [weightDecomposition_apply]
      have hv := weightProj_mem_weightSpace (R := K) (G := M) m v
      simp [tensorCoact_ι_of_mem hv]
    | mul x y ihx ihy =>
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul] at ihx ihy ⊢
      have hA : ∀ (ζ₁ ζ₂ : TensorAlgebra K V ⊗[K] MonoidAlgebra K M)
          (d₁ d₂ : MonoidAlgebra K M),
          (TensorProduct.assoc K (TensorAlgebra K V) (MonoidAlgebra K M) (MonoidAlgebra K M))
            ((ζ₁ * ζ₂) ⊗ₜ[K] (d₁ * d₂)) =
          (TensorProduct.assoc K (TensorAlgebra K V) (MonoidAlgebra K M) (MonoidAlgebra K M)
            (ζ₁ ⊗ₜ[K] d₁)) *
          (TensorProduct.assoc K (TensorAlgebra K V) (MonoidAlgebra K M) (MonoidAlgebra K M)
            (ζ₂ ⊗ₜ[K] d₂)) := fun ζ₁ ζ₂ d₁ d₂ ↦ by
        induction ζ₁ using TensorProduct.inductionOn with
        | tmul _ _ =>
          induction ζ₂ using TensorProduct.inductionOn with
          | tmul _ _ => simp [Algebra.TensorProduct.tmul_mul_tmul]
          | add _ _ h₁ h₂ => simp [mul_add, TensorProduct.add_tmul, map_add, h₁, h₂]
        | add _ _ h₁ h₂ => simp [add_mul, TensorProduct.add_tmul, map_add, h₁, h₂]
      have hL : ∀ ξ η : TensorAlgebra K V ⊗[K] MonoidAlgebra K M,
          (TensorProduct.assoc K (TensorAlgebra K V) (MonoidAlgebra K M) (MonoidAlgebra K M))
            (((tensorCoact K M V).toLinearMap.rTensor _) (ξ * η)) =
          (TensorProduct.assoc K (TensorAlgebra K V) (MonoidAlgebra K M) (MonoidAlgebra K M)
            (((tensorCoact K M V).toLinearMap.rTensor _) ξ)) *
          (TensorProduct.assoc K (TensorAlgebra K V) (MonoidAlgebra K M) (MonoidAlgebra K M)
            (((tensorCoact K M V).toLinearMap.rTensor _) η)) := fun ξ η ↦ by
        induction ξ using TensorProduct.inductionOn with
        | tmul a c₁ =>
          induction η using TensorProduct.inductionOn with
          | tmul b c₂ =>
            simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul,
              AlgHom.toLinearMap_apply, map_mul]
            exact hA _ _ _ _
          | add _ _ h₁ h₂ => simp [mul_add, map_add, h₁, h₂]
        | add _ _ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]
      have hR : ∀ ξ η : TensorAlgebra K V ⊗[K] MonoidAlgebra K M,
          (Coalgebra.comul (R := K)).lTensor _ (ξ * η) =
          ((Coalgebra.comul (R := K)).lTensor _ ξ) *
            ((Coalgebra.comul (R := K)).lTensor _ η) := fun ξ η ↦ by
        induction ξ using TensorProduct.inductionOn with
        | tmul a c₁ =>
          induction η using TensorProduct.inductionOn with
          | tmul b c₂ =>
            simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul,
              Bialgebra.comul_mul]
          | add _ _ h₁ h₂ => simp [mul_add, map_add, h₁, h₂]
        | add _ _ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]
      change (TensorProduct.assoc K _ _ _) _ = _ at ihx ihy ⊢
      rw [hL, hR, ihx, ihy]
    | add _ _ ihx ihy => simp only [map_add, ihx, ihy]
  lTensor_counit_comp_coact := by
    refine LinearMap.ext fun u ↦ ?_
    induction u using TensorAlgebra.induction with
    | algebraMap r =>
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Algebra.algebraMap_eq_smul_one, map_smul, map_one, LinearMap.flip_apply,
        TensorProduct.mk_apply]
      rw [Algebra.TensorProduct.one_def]
      simp [MonoidAlgebra.one_def, TensorProduct.smul_tmul']
    | ι v =>
      rw [← weightDecomposition_sum (R := K) (G := M) v, Finsupp.sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [weightDecomposition_apply]
      have hv := weightProj_mem_weightSpace (R := K) (G := M) m v
      simp [tensorCoact_ι_of_mem hv]
    | mul x y ihx ihy =>
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, LinearMap.flip_apply,
        TensorProduct.mk_apply] at ihx ihy ⊢
      have hC : ∀ ξ η : TensorAlgebra K V ⊗[K] MonoidAlgebra K M,
          (Coalgebra.counit (R := K)).lTensor _ (ξ * η) =
          ((Coalgebra.counit (R := K)).lTensor _ ξ) *
            ((Coalgebra.counit (R := K)).lTensor _ η) := fun ξ η ↦ by
        induction ξ using TensorProduct.inductionOn with
        | tmul a c₁ =>
          induction η using TensorProduct.inductionOn with
          | tmul b c₂ =>
            simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul,
              Bialgebra.counit_mul]
          | add _ _ h₁ h₂ => simp [mul_add, map_add, h₁, h₂]
        | add _ _ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]
      rw [hC, ihx, ihy, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    | add _ _ ihx ihy => simp only [map_add, ihx, ihy]

theorem one_mem_weightSpace_tensor :
    let _ := tensorComodule K M V
    (1 : TensorAlgebra K V) ∈ weightSpace K M (TensorAlgebra K V) 1 := by
  intro _
  rw [mem_weightSpace]
  change tensorCoact K M V 1 = 1 ⊗ₜ[K] MonoidAlgebra.single (1 : M) (1 : K)
  rw [map_one]; rfl

theorem ι_mem_weightSpace_tensor {m : M} {v : V} (hv : v ∈ weightSpace K M V m) :
    let _ := tensorComodule K M V
    TensorAlgebra.ι K v ∈ weightSpace K M (TensorAlgebra K V) m := by
  intro _
  rw [mem_weightSpace]
  exact tensorCoact_ι_of_mem hv

theorem mul_mem_weightSpace_tensor {a b : M} {x y : TensorAlgebra K V} :
    let _ := tensorComodule K M V
    x ∈ weightSpace K M (TensorAlgebra K V) a →
      y ∈ weightSpace K M (TensorAlgebra K V) b →
      x * y ∈ weightSpace K M (TensorAlgebra K V) (a * b) := by
  intro _ hx hy
  rw [mem_weightSpace] at hx hy ⊢
  change tensorCoact K M V x = _ at hx
  change tensorCoact K M V y = _ at hy
  change tensorCoact K M V (x * y) = _
  rw [map_mul, hx, hy, Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single,
    one_mul]

theorem algebraMapInv_weightProj_tensor (m : M) (u : TensorAlgebra K V) :
    let _ := tensorComodule K M V
    (m = 1 → TensorAlgebra.algebraMapInv (weightProj K M (TensorAlgebra K V) m u) =
      TensorAlgebra.algebraMapInv u) ∧
    (m ≠ 1 → TensorAlgebra.algebraMapInv (weightProj K M (TensorAlgebra K V) m u) = 0) := by
  classical
  intro _
  let f : TensorAlgebra K V →ₐ[K] MonoidAlgebra K M :=
    (Algebra.TensorProduct.lid K (MonoidAlgebra K M)).toAlgHom.comp
      ((Algebra.TensorProduct.map TensorAlgebra.algebraMapInv
        (AlgHom.id K (MonoidAlgebra K M))).comp (tensorCoact K M V))
  let g : TensorAlgebra K V →ₐ[K] MonoidAlgebra K M :=
    (Algebra.ofId K (MonoidAlgebra K M)).comp TensorAlgebra.algebraMapInv
  have hfg : f = g := by
    apply TensorAlgebra.hom_ext
    refine LinearMap.ext fun v ↦ ?_
    rw [← weightDecomposition_sum (R := K) (G := M) v, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hv := weightProj_mem_weightSpace (R := K) (G := M) n v
    rw [weightDecomposition_apply]
    simp [f, g, tensorCoact_ι_of_mem hv, TensorAlgebra.algebraMapInv]
  have hcoeff : ∀ x : TensorAlgebra K V,
      TauCeti.Comodule.monoidCoeff K M m (f x) =
        TensorAlgebra.algebraMapInv (weightProj K M (TensorAlgebra K V) m x) := by
    intro x
    conv_lhs => rw [← weightDecomposition_sum (R := K) (G := M) x, Finsupp.sum, map_sum, map_sum]
    rw [Finset.sum_eq_single m]
    · rw [weightDecomposition_apply]
      have hx := weightProj_mem_weightSpace (R := K) (G := M) m x
      change TauCeti.Comodule.monoidCoeff K M m
        (Algebra.TensorProduct.lid K (MonoidAlgebra K M)
          (Algebra.TensorProduct.map TensorAlgebra.algebraMapInv (AlgHom.id K _)
            (TauCeti.Comodule.coact (weightProj K M (TensorAlgebra K V) m x)))) = _
      rw [mem_weightSpace.mp hx, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Algebra.TensorProduct.lid_tmul, MonoidAlgebra.smul_single, smul_eq_mul, mul_one,
        TauCeti.Comodule.monoidCoeff_apply, MonoidAlgebra.coeff_single]
      simp
    · intro n _ hnm
      rw [weightDecomposition_apply]
      have hn := weightProj_mem_weightSpace (R := K) (G := M) n x
      change TauCeti.Comodule.monoidCoeff K M m
        (Algebra.TensorProduct.lid K (MonoidAlgebra K M)
          (Algebra.TensorProduct.map TensorAlgebra.algebraMapInv (AlgHom.id K _)
            (TauCeti.Comodule.coact (weightProj K M (TensorAlgebra K V) n x)))) = 0
      rw [mem_weightSpace.mp hn, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Algebra.TensorProduct.lid_tmul, MonoidAlgebra.smul_single, smul_eq_mul, mul_one,
        TauCeti.Comodule.monoidCoeff_apply, MonoidAlgebra.coeff_single,
        Finsupp.single_eq_of_ne hnm.symm]
    · intro hm
      have h0 : weightProj K M (TensorAlgebra K V) m x = 0 := by
        simpa [weightDecomposition_apply] using Finsupp.notMem_support_iff.mp hm
      simp [h0]
  have hval : TensorAlgebra.algebraMapInv (weightProj K M (TensorAlgebra K V) m u) =
      TauCeti.Comodule.monoidCoeff K M m (g u) := by rw [← hcoeff u, hfg]
  rw [hval]
  simp only [g, AlgHom.comp_apply, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one,
    MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one,
    TauCeti.Comodule.monoidCoeff_apply, MonoidAlgebra.coeff_single]
  exact ⟨fun hm ↦ by simp [hm], fun hm ↦ by simp [Ne.symm hm]⟩

end TensorCoactDef

section ComoduleDescent

variable {K M V : Type*} [Field K] [Group M] [AddCommGroup V] [Module K V]
variable [BraidedVectorSpace K V] [TauCeti.Comodule K (MonoidAlgebra K M) V]

variable (K M V) in
/-- A braiding on a `K[M]`-comodule `V` is weight-preserving when `c(V_a ⊗ V_b) ⊆ (V ⊗ V)_{a*b}`. -/
def IsWeightPreservingBraiding : Prop :=
  let _ := TauCeti.Comodule.tensor (R := K) (C := MonoidAlgebra K M) (M := V) (N := V)
  ∀ (a b : M) {v w : V}, v ∈ weightSpace K M V a → w ∈ weightSpace K M V b →
    BraidedVectorSpace.braid (v ⊗ₜ[K] w) ∈ weightSpace K M (V ⊗[K] V) (a * b)

omit [Group M] [BraidedVectorSpace K V] [TauCeti.Comodule K (MonoidAlgebra K M) V] in
variable (K V) in
private noncomputable def mulRightTensorMap :
    (V ⊗[K] TensorAlgebra K V) ⊗[K] TensorAlgebra K V →ₗ[K] V ⊗[K] TensorAlgebra K V :=
  TensorProduct.lift (LinearMap.mk₂ K (fun ζ b ↦ ((LinearMap.mulRight K b).lTensor V) ζ)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun ζ b₁ b₂ ↦ by
      induction ζ using TensorProduct.inductionOn with
      | tmul v a =>
        simp only [LinearMap.lTensor_tmul, LinearMap.mulRight_apply, mul_add,
          TensorProduct.tmul_add]
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_add_add_comm])
    (fun r ζ b ↦ by
      induction ζ using TensorProduct.inductionOn with
      | tmul v a =>
        simp only [LinearMap.lTensor_tmul, LinearMap.mulRight_apply, Algebra.mul_smul_comm,
          TensorProduct.tmul_smul]
      | add _ _ h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]))

omit [BraidedVectorSpace K V] in
private theorem mulRight_lTensor_coact (ξ : V ⊗[K] TensorAlgebra K V) (y : TensorAlgebra K V) :
    let _ := tensorComodule K M V
    let _ := TauCeti.Comodule.tensor (R := K) (C := MonoidAlgebra K M) (M := V)
      (N := TensorAlgebra K V)
    TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K M)
      (((LinearMap.mulRight K y).lTensor V) ξ) =
      TensorProduct.map (mulRightTensorMap K V) LinearMap.id
        (TauCeti.Comodule.tensorCombine
          (TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K M) ξ ⊗ₜ[K]
            TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K M) y)) := by
  intro _ _
  induction ξ using TensorProduct.inductionOn with
  | tmul v x =>
    rw [← weightDecomposition_sum (R := K) (G := M) v, Finsupp.sum, TensorProduct.sum_tmul,
      map_sum, map_sum, map_sum, TensorProduct.sum_tmul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [weightDecomposition_apply]
    have hv := weightProj_mem_weightSpace (R := K) (G := M) a v
    rw [← weightDecomposition_sum (R := K) (G := M) x, Finsupp.sum, TensorProduct.tmul_sum,
      map_sum, map_sum, map_sum, TensorProduct.sum_tmul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [weightDecomposition_apply]
    have hx := weightProj_mem_weightSpace (R := K) (G := M) b x
    rw [← weightDecomposition_sum (R := K) (G := M) y, Finsupp.sum, LinearMap.lTensor_tmul,
      LinearMap.mulRight_apply, Finset.mul_sum, TensorProduct.tmul_sum, map_sum, map_sum,
      TensorProduct.tmul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [weightDecomposition_apply]
    have hy := weightProj_mem_weightSpace (R := K) (G := M) c y
    have hxy := mul_mem_weightSpace_tensor (K := K) (M := M) (V := V) hx hy
    rw [mem_weightSpace.mp (tmul_mem_weightSpace_tensor hv hxy),
      mem_weightSpace.mp (tmul_mem_weightSpace_tensor hv hx),
      mem_weightSpace.mp hy, TauCeti.Comodule.tensorCombine_tmul_tmul, TensorProduct.map_tmul]
    simp [mulRightTensorMap, MonoidAlgebra.single_mul_single, mul_assoc]
  | add _ _ h₁ h₂ => simp only [map_add, TensorProduct.add_tmul, h₁, h₂]

private theorem braidStep_mem_weightSpace (hwp : IsWeightPreservingBraiding K M V)
    {a b : M} {v : V} {ξ : V ⊗[K] TensorAlgebra K V} :
    let _ := tensorComodule K M V
    let _ := TauCeti.Comodule.tensor (R := K) (C := MonoidAlgebra K M) (M := V)
      (N := TensorAlgebra K V)
    v ∈ weightSpace K M V a → ξ ∈ weightSpace K M (V ⊗[K] TensorAlgebra K V) b →
      braidStep K V v ξ ∈ weightSpace K M (V ⊗[K] TensorAlgebra K V) (a * b) := by
  intro _ _ hv hξ
  let mulL : MonoidAlgebra K M →ₗ[K] MonoidAlgebra K M :=
    LinearMap.mulLeft K (MonoidAlgebra.single a (1 : K))
  have hcomm : ∀ ζ : V ⊗[K] TensorAlgebra K V,
      TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K M) (braidStep K V v ζ) =
        TensorProduct.map (braidStep K V v) mulL
          (TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K M) ζ) := by
    intro ζ
    induction ζ using TensorProduct.inductionOn with
    | tmul w x =>
      rw [← weightDecomposition_sum (R := K) (G := M) w, Finsupp.sum, TensorProduct.sum_tmul,
        map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [weightDecomposition_apply]
      have hw := weightProj_mem_weightSpace (R := K) (G := M) c w
      rw [← weightDecomposition_sum (R := K) (G := M) x, Finsupp.sum, TensorProduct.tmul_sum,
        map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [weightDecomposition_apply]
      have hx := weightProj_mem_weightSpace (R := K) (G := M) d x
      let _ := TauCeti.Comodule.tensor (R := K) (C := MonoidAlgebra K M) (M := V) (N := V)
      have hbr : BraidedVectorSpace.braid (v ⊗ₜ[K] weightProj K M V c w) ∈
          weightSpace K M (V ⊗[K] V) (a * c) := hwp a c hv hw
      let f : (V ⊗[K] V) ⊗[K] TensorAlgebra K V →ₗ[K] V ⊗[K] TensorAlgebra K V :=
        ((mulLeftV K V).lTensor V) ∘ₗ (TensorProduct.assoc K V V (TensorAlgebra K V)).toLinearMap
      let _ := TauCeti.Comodule.tensor (R := K) (C := MonoidAlgebra K M)
        (M := V ⊗[K] V) (N := TensorAlgebra K V)
      have hf : ∀ z : (V ⊗[K] V) ⊗[K] TensorAlgebra K V,
          TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K M) (f z) =
            TensorProduct.map f LinearMap.id
              (TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K M) z) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul pq r =>
          induction pq using TensorProduct.inductionOn with
          | tmul p q =>
            rw [← weightDecomposition_sum (R := K) (G := M) p, Finsupp.sum,
              TensorProduct.sum_tmul, TensorProduct.sum_tmul, map_sum, map_sum, map_sum, map_sum]
            refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
            rw [weightDecomposition_apply]
            have hp := weightProj_mem_weightSpace (R := K) (G := M) e₁ p
            rw [← weightDecomposition_sum (R := K) (G := M) q, Finsupp.sum,
              TensorProduct.tmul_sum, TensorProduct.sum_tmul, map_sum, map_sum, map_sum, map_sum]
            refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
            rw [weightDecomposition_apply]
            have hq := weightProj_mem_weightSpace (R := K) (G := M) e₂ q
            rw [← weightDecomposition_sum (R := K) (G := M) r, Finsupp.sum,
              TensorProduct.tmul_sum, map_sum, map_sum, map_sum, map_sum]
            refine Finset.sum_congr rfl fun e₃ _ ↦ ?_
            rw [weightDecomposition_apply]
            have hr := weightProj_mem_weightSpace (R := K) (G := M) e₃ r
            have hpq := tmul_mem_weightSpace_tensor hp hq
            have hqr := mul_mem_weightSpace_tensor (ι_mem_weightSpace_tensor hq) hr
            have hl := tmul_mem_weightSpace_tensor hp hqr
            have htot := tmul_mem_weightSpace_tensor hpq hr
            change TauCeti.Comodule.coact (weightProj K M V e₁ p ⊗ₜ[K]
              (TensorAlgebra.ι K (weightProj K M V e₂ q) *
                weightProj K M (TensorAlgebra K V) e₃ r)) = _
            rw [mem_weightSpace.mp hl, mem_weightSpace.mp htot, TensorProduct.map_tmul]
            simp [f, mul_assoc]
          | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
        | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      have hres : braidStep K V v (weightProj K M V c w ⊗ₜ[K]
          weightProj K M (TensorAlgebra K V) d x) ∈
          weightSpace K M (V ⊗[K] TensorAlgebra K V) (a * (c * d)) := by
        change f (BraidedVectorSpace.braid (v ⊗ₜ[K] weightProj K M V c w) ⊗ₜ[K]
          weightProj K M (TensorAlgebra K V) d x) ∈ _
        rw [mem_weightSpace, hf, mem_weightSpace.mp (tmul_mem_weightSpace_tensor hbr hx),
          TensorProduct.map_tmul, LinearMap.id_apply, mul_assoc]
      rw [mem_weightSpace.mp hres, mem_weightSpace.mp (tmul_mem_weightSpace_tensor hw hx),
        TensorProduct.map_tmul]
      simp [mulL, MonoidAlgebra.single_mul_single]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  rw [mem_weightSpace, hcomm, mem_weightSpace.mp hξ, TensorProduct.map_tmul]
  simp [mulL, MonoidAlgebra.single_mul_single]

omit [Group M] [TauCeti.Comodule K (MonoidAlgebra K M) V] in
variable (K V) in
private noncomputable def braidShiftTensorMap :
    TensorAlgebra K V ⊗[K] (V ⊗[K] TensorAlgebra K V) →ₗ[K] V ⊗[K] TensorAlgebra K V :=
  TensorProduct.lift (LinearMap.mk₂ K (fun x ζ ↦ braidShift K V x ζ)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))

private theorem braidShift_coact (hwp : IsWeightPreservingBraiding K M V)
    (u : TensorAlgebra K V) (ξ : V ⊗[K] TensorAlgebra K V) :
    let _ := tensorComodule K M V
    let _ := TauCeti.Comodule.tensor (R := K) (C := MonoidAlgebra K M) (M := V)
      (N := TensorAlgebra K V)
    TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K M) (braidShift K V u ξ) =
      TensorProduct.map (braidShiftTensorMap K V) LinearMap.id
        (TauCeti.Comodule.tensorCombine
          (TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K M) u ⊗ₜ[K]
            TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K M) ξ)) := by
  intro _ _
  induction u using TensorAlgebra.induction generalizing ξ with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, LinearMap.smul_apply, map_smul,
      braidShift_one,
      mem_weightSpace.mp (one_mem_weightSpace_tensor (K := K) (M := M) (V := V)),
      ← TensorProduct.smul_tmul', map_smul, map_smul]
    congr 1
    have hid : ∀ η : (V ⊗[K] TensorAlgebra K V) ⊗[K] MonoidAlgebra K M,
        TensorProduct.map (braidShiftTensorMap K V) LinearMap.id
          (TauCeti.Comodule.tensorCombine
            ((1 ⊗ₜ[K] MonoidAlgebra.single (1 : M) (1 : K)) ⊗ₜ[K] η)) = η := fun η ↦ by
      induction η using TensorProduct.inductionOn with
      | tmul ζ c =>
        simp [braidShiftTensorMap, ← MonoidAlgebra.one_def]
      | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
    exact (hid (TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K M) ξ)).symm
  | ι v =>
    rw [← weightDecomposition_sum (R := K) (G := M) v, Finsupp.sum, map_sum, map_sum,
      LinearMap.sum_apply, map_sum, map_sum, TensorProduct.sum_tmul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [weightDecomposition_apply, braidShift_ι]
    have hv := weightProj_mem_weightSpace (R := K) (G := M) a v
    rw [← weightDecomposition_sum (R := K) (G := M) ξ, Finsupp.sum, map_sum, map_sum, map_sum,
      TensorProduct.tmul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [weightDecomposition_apply]
    have hξ := weightProj_mem_weightSpace (R := K) (G := M) b ξ
    rw [mem_weightSpace.mp (braidStep_mem_weightSpace hwp hv hξ),
      mem_weightSpace.mp (ι_mem_weightSpace_tensor hv), mem_weightSpace.mp hξ,
      TauCeti.Comodule.tensorCombine_tmul_tmul, TensorProduct.map_tmul]
    simp [braidShiftTensorMap, MonoidAlgebra.single_mul_single]
  | mul x y ihx ihy =>
    rw [braidShift_mul, ihx, ihy]
    have hco : TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K M) (x * y) =
        tensorCoact K M V x * tensorCoact K M V y := map_mul (tensorCoact K M V) x y
    rw [hco]
    change _ = TensorProduct.map (braidShiftTensorMap K V) LinearMap.id
      (TauCeti.Comodule.tensorCombine
        ((TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K M) x *
          TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K M) y) ⊗ₜ[K]
          TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K M) ξ))
    induction TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K M) x using
        TensorProduct.inductionOn with
    | tmul a c₁ =>
      induction TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K M) y using
          TensorProduct.inductionOn with
      | tmul b c₂ =>
        induction TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K M) ξ using
            TensorProduct.inductionOn with
        | tmul ζ c₃ =>
          simp [braidShiftTensorMap, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
        | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
      | add _ _ h₁ h₂ =>
        simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, mul_add, map_add, h₁, h₂]
    | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, add_mul, map_add, h₁, h₂]
  | add x y ihx ihy =>
    simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, ihx, ihy]

private theorem leftDiff_coact (hwp : IsWeightPreservingBraiding K M V) (u : TensorAlgebra K V) :
    let _ := tensorComodule K M V
    let _ := TauCeti.Comodule.tensor (R := K) (C := MonoidAlgebra K M) (M := V)
      (N := TensorAlgebra K V)
    TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K M) (leftDiff K V u) =
      ((leftDiff K V).rTensor (MonoidAlgebra K M))
        (TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K M) u) := by
  intro _ _
  induction u using TensorAlgebra.induction with
  | algebraMap r =>
    rw [leftDiff_algebraMap, map_zero, Algebra.algebraMap_eq_smul_one, map_smul,
      mem_weightSpace.mp (one_mem_weightSpace_tensor (K := K) (M := M) (V := V))]
    simp
  | ι v =>
    rw [leftDiff_ι, ← weightDecomposition_sum (R := K) (G := M) v, Finsupp.sum,
      TensorProduct.sum_tmul, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [weightDecomposition_apply]
    have hv := weightProj_mem_weightSpace (R := K) (G := M) a v
    have h1 := one_mem_weightSpace_tensor (K := K) (M := M) (V := V)
    rw [mem_weightSpace.mp (tmul_mem_weightSpace_tensor hv h1), mul_one,
      mem_weightSpace.mp (ι_mem_weightSpace_tensor hv), LinearMap.rTensor_tmul, leftDiff_ι]
  | mul x y ihx ihy =>
    rw [leftDiff_mul, map_add, mulRight_lTensor_coact, braidShift_coact hwp, ihx, ihy]
    have hco : TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K M) (x * y) =
        tensorCoact K M V x * tensorCoact K M V y := map_mul (tensorCoact K M V) x y
    rw [hco]
    change _ = ((leftDiff K V).rTensor (MonoidAlgebra K M))
      (TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K M) x *
        TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K M) y)
    induction TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K M) x using
        TensorProduct.inductionOn with
    | tmul a c₁ =>
      induction TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K M) y using
          TensorProduct.inductionOn with
      | tmul b c₂ =>
        simp [mulRightTensorMap, braidShiftTensorMap, Algebra.TensorProduct.tmul_mul_tmul,
          leftDiff_mul, TensorProduct.add_tmul]
      | add _ _ h₁ h₂ =>
        simp only [map_add, TensorProduct.tmul_add, mul_add]
        rw [add_add_add_comm, h₁, h₂]
    | add _ _ h₁ h₂ =>
      simp only [map_add, TensorProduct.add_tmul, add_mul]
      rw [add_add_add_comm, h₁, h₂]
  | add _ _ ihx ihy => simp only [map_add, ihx, ihy]

omit [BraidedVectorSpace K V] in
private theorem evalDual_weightProj_mem_weightSpace (φ : Module.Dual K V) (a m : M)
    {ξ : V ⊗[K] TensorAlgebra K V} :
    let _ := tensorComodule K M V
    let _ := TauCeti.Comodule.tensor (R := K) (C := MonoidAlgebra K M) (M := V)
      (N := TensorAlgebra K V)
    ξ ∈ weightSpace K M (V ⊗[K] TensorAlgebra K V) m →
      evalDual (φ.comp (weightProj K M V a)) ξ ∈
        weightSpace K M (TensorAlgebra K V) (a⁻¹ * m) := by
  intro _ _ hξ
  let f : V ⊗[K] TensorAlgebra K V →ₗ[K] TensorAlgebra K V :=
    evalDual (φ.comp (weightProj K M V a))
  let shift : MonoidAlgebra K M →ₗ[K] MonoidAlgebra K M :=
    LinearMap.mulLeft K (MonoidAlgebra.single a⁻¹ (1 : K))
  have hcomm : ∀ ζ : V ⊗[K] TensorAlgebra K V,
      TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K M) (f ζ) =
        TensorProduct.map f shift
          (TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K M) ζ) := by
    intro ζ
    induction ζ using TensorProduct.inductionOn with
    | tmul v x =>
      rw [← weightDecomposition_sum (R := K) (G := M) v, Finsupp.sum, TensorProduct.sum_tmul,
        map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [weightDecomposition_apply]
      have hv := weightProj_mem_weightSpace (R := K) (G := M) b v
      rw [← weightDecomposition_sum (R := K) (G := M) x, Finsupp.sum, TensorProduct.tmul_sum,
        map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [weightDecomposition_apply]
      have hx := weightProj_mem_weightSpace (R := K) (G := M) c x
      rw [mem_weightSpace.mp (tmul_mem_weightSpace_tensor hv hx), TensorProduct.map_tmul]
      by_cases hab : a = b
      · subst hab
        simp only [f, shift, evalDual_tmul, LinearMap.comp_apply, weightProj_of_mem hv,
          LinearMap.mulLeft_apply, MonoidAlgebra.single_mul_single, one_mul,
          inv_mul_cancel_left, map_smul, mem_weightSpace.mp hx, TensorProduct.smul_tmul']
      · simp [f, evalDual_tmul, weightProj_of_mem_of_ne hab hv]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  change f ξ ∈ _
  rw [mem_weightSpace, hcomm, mem_weightSpace.mp hξ, TensorProduct.map_tmul]
  simp [shift, MonoidAlgebra.single_mul_single]

private theorem braidedSkewDeriv_weightProj (hwp : IsWeightPreservingBraiding K M V)
    (φ : Module.Dual K V) (a m : M) (u : TensorAlgebra K V) :
    let _ := tensorComodule K M V
    braidedSkewDeriv (φ.comp (weightProj K M V a))
        (weightProj K M (TensorAlgebra K V) m u) =
      weightProj K M (TensorAlgebra K V) (a⁻¹ * m)
        (braidedSkewDeriv (φ.comp (weightProj K M V a)) u) := by
  intro _
  let _ := TauCeti.Comodule.tensor (R := K) (C := MonoidAlgebra K M) (M := V)
    (N := TensorAlgebra K V)
  have hhom : ∀ (n : M) {x : TensorAlgebra K V},
      x ∈ weightSpace K M (TensorAlgebra K V) n →
      braidedSkewDeriv (φ.comp (weightProj K M V a)) x ∈
        weightSpace K M (TensorAlgebra K V) (a⁻¹ * n) := fun n _ hx ↦ by
    apply evalDual_weightProj_mem_weightSpace
    rw [mem_weightSpace, leftDiff_coact hwp, mem_weightSpace.mp hx, LinearMap.rTensor_tmul]
  rw [← weightDecomposition_sum (R := K) (G := M) u, Finsupp.sum, map_sum, map_sum, map_sum,
    map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [weightDecomposition_apply]
  have hn := weightProj_mem_weightSpace (R := K) (G := M) n u
  by_cases hmn : m = n
  · subst hmn
    rw [weightProj_of_mem hn, weightProj_of_mem (hhom m hn)]
  · rw [weightProj_of_mem_of_ne hmn hn, map_zero,
      weightProj_of_mem_of_ne (fun heq ↦ hmn (mul_left_cancel heq)) (hhom n hn)]

omit [Group M] [BraidedVectorSpace K V] in
private theorem exists_finset_evalDual_weightProj {W : Type*} [AddCommMonoid W] [Module K W]
    (φ : Module.Dual K V) (ξ : V ⊗[K] W) :
    ∃ s : Finset M, (∀ a ∉ s, evalDual (φ.comp (weightProj K M V a)) ξ = 0) ∧
      evalDual φ ξ = ∑ a ∈ s, evalDual (φ.comp (weightProj K M V a)) ξ := by
  classical
  induction ξ using TensorProduct.inductionOn with
  | tmul v w =>
    refine ⟨(weightDecomposition K M V v).support, fun a ha ↦ ?_, ?_⟩
    · have h0 : weightProj K M V a v = 0 := by
        simpa [weightDecomposition_apply] using Finsupp.notMem_support_iff.mp ha
      simp [evalDual_tmul, h0]
    · simp only [evalDual_tmul, LinearMap.comp_apply, ← Finset.sum_smul, ← map_sum]
      congr 1; conv_lhs => rw [← weightDecomposition_sum (R := K) (G := M) v, Finsupp.sum]
      exact congrArg φ (Finset.sum_congr rfl fun _ _ ↦ by rw [weightDecomposition_apply])
  | add _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨s₁, hs₁, h₁⟩; rcases ih₂ with ⟨s₂, hs₂, h₂⟩
    refine ⟨s₁ ∪ s₂, fun a ha ↦ ?_, ?_⟩
    · rw [Finset.mem_union, not_or] at ha; rw [map_add, hs₁ a ha.1, hs₂ a ha.2, add_zero]
    · simp only [map_add, Finset.sum_add_distrib]
      rw [← Finset.sum_subset Finset.subset_union_left (fun a _ ha ↦ hs₁ a ha),
        ← Finset.sum_subset Finset.subset_union_right (fun a _ ha ↦ hs₂ a ha), ← h₁, ← h₂]

/-- Every weight projection preserves `braidedNicholsRadical K V` when the braiding preserves
`M`-weights. -/
theorem weightProj_mem_braidedNicholsRadical (hwp : IsWeightPreservingBraiding K M V)
    (m : M) {u : TensorAlgebra K V} (hu : u ∈ braidedNicholsRadical K V) :
    let _ := tensorComodule K M V
    weightProj K M (TensorAlgebra K V) m u ∈ braidedNicholsRadical K V := by
  intro _
  suffices h : ∀ (w : List (Module.Dual K V)) (x : TensorAlgebra K V),
      x ∈ braidedNicholsRadical K V → ∀ n : M,
        TensorAlgebra.algebraMapInv
          (iteratedBraidedSkewDeriv w (weightProj K M (TensorAlgebra K V) n x)) = 0 from
    fun w ↦ h w u hu m
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro x hx n
    rw [iteratedBraidedSkewDeriv_nil, LinearMap.id_apply]
    by_cases hn : n = 1
    · rw [(algebraMapInv_weightProj_tensor n x).1 hn]
      exact algebraMapInv_eq_zero_of_mem_braidedNicholsRadical hx
    · exact (algebraMapInv_weightProj_tensor n x).2 hn
  | append_singleton w φ ih =>
    intro x hx n
    rw [iteratedBraidedSkewDeriv_append, LinearMap.comp_apply, iteratedBraidedSkewDeriv_cons,
      iteratedBraidedSkewDeriv_nil, LinearMap.comp_id]
    obtain ⟨s, _, hsum⟩ := exists_finset_evalDual_weightProj (K := K) (M := M) (V := V) φ
      (leftDiff K V (weightProj K M (TensorAlgebra K V) n x))
    change TensorAlgebra.algebraMapInv (iteratedBraidedSkewDeriv w (evalDual φ _)) = 0
    rw [hsum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    change TensorAlgebra.algebraMapInv (iteratedBraidedSkewDeriv w
      (braidedSkewDeriv (φ.comp (weightProj K M V a))
        (weightProj K M (TensorAlgebra K V) n x))) = 0
    rw [braidedSkewDeriv_weightProj hwp]
    exact ih _ (braidedSkewDeriv_mem_radical _ hx) (a⁻¹ * n)

variable (K M V) in
/-- Descended `K`-algebra coaction
`BraidedNicholsAlgebra K V →ₐ[K] BraidedNicholsAlgebra K V ⊗[K] K[M]`
for any weight-preserving braiding. -/
noncomputable def nicholsCoact (hwp : IsWeightPreservingBraiding K M V) :
    BraidedNicholsAlgebra K V →ₐ[K] BraidedNicholsAlgebra K V ⊗[K] MonoidAlgebra K M :=
  BraidedNicholsAlgebra.lift
    ((Algebra.TensorProduct.map (BraidedNicholsAlgebra.mk K V)
      (AlgHom.id K (MonoidAlgebra K M))).comp (tensorCoact K M V)) fun u hu ↦ by
    let _ := tensorComodule K M V
    rw [AlgHom.comp_apply, ← weightDecomposition_sum (R := K) (G := M) u, Finsupp.sum,
      map_sum, map_sum]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [weightDecomposition_apply]
    have hm := weightProj_mem_weightSpace (R := K) (G := M) m u
    change Algebra.TensorProduct.map (BraidedNicholsAlgebra.mk K V) (AlgHom.id K _)
      (TauCeti.Comodule.coact (weightProj K M (TensorAlgebra K V) m u)) = 0
    rw [mem_weightSpace.mp hm, Algebra.TensorProduct.map_tmul,
      BraidedNicholsAlgebra.mk_eq_zero_iff.mpr (weightProj_mem_braidedNicholsRadical hwp m hu),
      TensorProduct.zero_tmul]

@[simp] theorem nicholsCoact_mk (hwp : IsWeightPreservingBraiding K M V) (u : TensorAlgebra K V) :
    nicholsCoact K M V hwp (BraidedNicholsAlgebra.mk K V u) =
      Algebra.TensorProduct.map (BraidedNicholsAlgebra.mk K V)
        (AlgHom.id K (MonoidAlgebra K M)) (tensorCoact K M V u) := rfl

theorem nicholsCoact_ι_of_mem (hwp : IsWeightPreservingBraiding K M V) {m : M} {v : V}
    (hv : v ∈ weightSpace K M V m) :
    nicholsCoact K M V hwp (BraidedNicholsAlgebra.ι K V v) =
      BraidedNicholsAlgebra.ι K V v ⊗ₜ[K] MonoidAlgebra.single m (1 : K) := by
  rw [← BraidedNicholsAlgebra.mk_ι, nicholsCoact_mk, tensorCoact_ι_of_mem hv,
    Algebra.TensorProduct.map_tmul, BraidedNicholsAlgebra.mk_ι, AlgHom.id_apply]

variable (K M V) in
/-- Canonical `TauCeti.Comodule K (MonoidAlgebra K M)` structure on `BraidedNicholsAlgebra K V`
induced by a weight-preserving braiding. -/
@[instance_reducible] noncomputable def nicholsComodule (hwp : IsWeightPreservingBraiding K M V) :
    TauCeti.Comodule K (MonoidAlgebra K M) (BraidedNicholsAlgebra K V) where
  coact := (nicholsCoact K M V hwp).toLinearMap
  coassoc := by
    let _ := tensorComodule K M V
    refine LinearMap.ext fun b ↦ ?_
    obtain ⟨u, rfl⟩ := BraidedNicholsAlgebra.mk_surjective b
    have h := LinearMap.congr_fun
      (TauCeti.Comodule.coassoc (R := K) (C := MonoidAlgebra K M) (M := TensorAlgebra K V)) u
    have h2 := congrArg (TensorProduct.map (BraidedNicholsAlgebra.mk K V).toLinearMap
      (LinearMap.id : MonoidAlgebra K M ⊗[K] MonoidAlgebra K M →ₗ[K] _)) h
    have hco : ∀ x : TensorAlgebra K V,
        nicholsCoact K M V hwp (BraidedNicholsAlgebra.mk K V x) =
          TensorProduct.map (BraidedNicholsAlgebra.mk K V).toLinearMap LinearMap.id
            (tensorCoact K M V x) := fun _ ↦ rfl
    change TensorProduct.assoc K _ _ _
      (((nicholsCoact K M V hwp).toLinearMap.rTensor _)
        (nicholsCoact K M V hwp (BraidedNicholsAlgebra.mk K V u))) =
      (Coalgebra.comul.lTensor _) (nicholsCoact K M V hwp (BraidedNicholsAlgebra.mk K V u))
    rw [hco u]
    have hL : ∀ ξ : TensorAlgebra K V ⊗[K] MonoidAlgebra K M,
        TensorProduct.assoc K _ _ _ (((nicholsCoact K M V hwp).toLinearMap.rTensor _)
          (TensorProduct.map (BraidedNicholsAlgebra.mk K V).toLinearMap LinearMap.id ξ)) =
        TensorProduct.map (BraidedNicholsAlgebra.mk K V).toLinearMap LinearMap.id
          (TensorProduct.assoc K _ _ _ (((tensorCoact K M V).toLinearMap.rTensor _) ξ)) := by
      intro ξ; induction ξ using TensorProduct.inductionOn with
      | tmul x c =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.rTensor_tmul,
          AlgHom.toLinearMap_apply, hco x]
        induction tensorCoact K M V x using TensorProduct.inductionOn with
        | tmul _ _ => simp
        | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    have hR : ∀ ξ : TensorAlgebra K V ⊗[K] MonoidAlgebra K M,
        (Coalgebra.comul (R := K)).lTensor _
          (TensorProduct.map (BraidedNicholsAlgebra.mk K V).toLinearMap LinearMap.id ξ) =
        TensorProduct.map (BraidedNicholsAlgebra.mk K V).toLinearMap LinearMap.id
          ((Coalgebra.comul (R := K)).lTensor _ ξ) := by
      intro ξ; induction ξ using TensorProduct.inductionOn with
      | tmul _ _ => simp
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    rw [hL, hR]; exact h2
  lTensor_counit_comp_coact := by
    let _ := tensorComodule K M V
    refine LinearMap.ext fun b ↦ ?_
    obtain ⟨u, rfl⟩ := BraidedNicholsAlgebra.mk_surjective b
    have hco : nicholsCoact K M V hwp (BraidedNicholsAlgebra.mk K V u) =
        TensorProduct.map (BraidedNicholsAlgebra.mk K V).toLinearMap LinearMap.id
          (TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K M) u) := rfl
    change (Coalgebra.counit (R := K) (A := MonoidAlgebra K M)).lTensor _
      (nicholsCoact K M V hwp (BraidedNicholsAlgebra.mk K V u)) =
      BraidedNicholsAlgebra.mk K V u ⊗ₜ[K] (1 : K)
    rw [hco]
    have hnat : ∀ ξ : TensorAlgebra K V ⊗[K] MonoidAlgebra K M,
        (Coalgebra.counit (R := K)).lTensor _
          (TensorProduct.map (BraidedNicholsAlgebra.mk K V).toLinearMap LinearMap.id ξ) =
        TensorProduct.map (BraidedNicholsAlgebra.mk K V).toLinearMap LinearMap.id
          ((Coalgebra.counit (R := K)).lTensor _ ξ) := fun ξ ↦ by
      induction ξ using TensorProduct.inductionOn with
      | tmul _ _ => simp
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    rw [hnat]
    have h := LinearMap.congr_fun
      (TauCeti.Comodule.lTensor_counit_comp_coact (R := K) (C := MonoidAlgebra K M)
        (M := TensorAlgebra K V)) u
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply] at h
    rw [h, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_apply]

theorem mk_weightProj_nichols (hwp : IsWeightPreservingBraiding K M V) (m : M)
    (u : TensorAlgebra K V) :
    let _ := tensorComodule K M V
    let _ := nicholsComodule K M V hwp
    BraidedNicholsAlgebra.mk K V (weightProj K M (TensorAlgebra K V) m u) =
      weightProj K M (BraidedNicholsAlgebra K V) m (BraidedNicholsAlgebra.mk K V u) := by
  intro _ _
  have hwt : ∀ (n : M) {x : TensorAlgebra K V},
      x ∈ weightSpace K M (TensorAlgebra K V) n →
      BraidedNicholsAlgebra.mk K V x ∈ weightSpace K M (BraidedNicholsAlgebra K V) n := by
    intro n x hx
    rw [mem_weightSpace] at hx ⊢
    change nicholsCoact K M V hwp (BraidedNicholsAlgebra.mk K V x) = _
    rw [nicholsCoact_mk]
    change Algebra.TensorProduct.map (BraidedNicholsAlgebra.mk K V) (AlgHom.id K _)
      (TauCeti.Comodule.coact x) = _
    rw [hx, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  have h := (TauCeti.Comodule.Hom.ofMapWeightSpace
    (BraidedNicholsAlgebra.mk K V).toLinearMap hwt).map_weightProj m u
  have happ : ∀ z : TensorAlgebra K V,
      TauCeti.Comodule.Hom.ofMapWeightSpace (BraidedNicholsAlgebra.mk K V).toLinearMap hwt z =
        BraidedNicholsAlgebra.mk K V z := fun z ↦
    LinearMap.congr_fun (TauCeti.Comodule.Hom.ofMapWeightSpace_toLinearMap
      (BraidedNicholsAlgebra.mk K V).toLinearMap hwt) z
  simpa only [happ] using h

theorem one_mem_weightSpace_nichols (hwp : IsWeightPreservingBraiding K M V) :
    let _ := nicholsComodule K M V hwp
    (1 : BraidedNicholsAlgebra K V) ∈ weightSpace K M (BraidedNicholsAlgebra K V) 1 := by
  intro _
  rw [mem_weightSpace]
  change nicholsCoact K M V hwp 1 = _
  rw [map_one]; rfl

theorem ι_mem_weightSpace_nichols (hwp : IsWeightPreservingBraiding K M V) {m : M} {v : V}
    (hv : v ∈ weightSpace K M V m) :
    let _ := nicholsComodule K M V hwp
    BraidedNicholsAlgebra.ι K V v ∈ weightSpace K M (BraidedNicholsAlgebra K V) m := by
  intro _
  rw [mem_weightSpace]
  exact nicholsCoact_ι_of_mem hwp hv

theorem mul_mem_weightSpace_nichols (hwp : IsWeightPreservingBraiding K M V)
    {a b : M} {x y : BraidedNicholsAlgebra K V} :
    let _ := nicholsComodule K M V hwp
    x ∈ weightSpace K M (BraidedNicholsAlgebra K V) a →
      y ∈ weightSpace K M (BraidedNicholsAlgebra K V) b →
      x * y ∈ weightSpace K M (BraidedNicholsAlgebra K V) (a * b) := by
  intro _ hx hy
  rw [mem_weightSpace] at hx hy ⊢
  change nicholsCoact K M V hwp x = _ at hx
  change nicholsCoact K M V hwp y = _ at hy
  change nicholsCoact K M V hwp (x * y) = _
  rw [map_mul, hx, hy]
  obtain ⟨u, rfl⟩ := BraidedNicholsAlgebra.mk_surjective x
  obtain ⟨v, rfl⟩ := BraidedNicholsAlgebra.mk_surjective y
  have hmul := map_mul (Algebra.TensorProduct.map (BraidedNicholsAlgebra.mk K V)
    (AlgHom.id K (MonoidAlgebra K M)))
    (u ⊗ₜ[K] MonoidAlgebra.single a (1 : K)) (v ⊗ₜ[K] MonoidAlgebra.single b (1 : K))
  simpa [Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single] using hmul.symm

theorem counit_weightProj_nichols_eq_zero (hwp : IsWeightPreservingBraiding K M V) {m : M}
    (hm : m ≠ 1) (b : BraidedNicholsAlgebra K V) :
    let _ := nicholsComodule K M V hwp
    BraidedNicholsAlgebra.counit K V (weightProj K M (BraidedNicholsAlgebra K V) m b) = 0 := by
  intro _
  let _ := tensorComodule K M V
  obtain ⟨u, rfl⟩ := BraidedNicholsAlgebra.mk_surjective b
  rw [← mk_weightProj_nichols hwp, BraidedNicholsAlgebra.counit_mk]
  exact (algebraMapInv_weightProj_tensor m u).2 hm

end ComoduleDescent

end NicholsAlgebra
