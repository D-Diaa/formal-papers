module

public import PaperLib.InformationTheory.UnitaryDesign.DesignMonotonicity
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.Combinatorics.Young.BetaNumbers
import TauCeti.Combinatorics.Young.HookLength.Formula
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.RepresentationTheory.ClassicalGroups.TensorPower.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Decomposition
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Irreducible
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Weight.HighestWeight
import TauCeti.RepresentationTheory.Symmetric.Specht.Ideal.Character
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis
import TauCeti.RepresentationTheory.Symmetric.TensorAction.GeneralLinear

/-!
# Qubit Haar Frame Potentials and Catalan Numbers via Schur--Weyl Duality

Exact evaluation of the `k`-th Haar frame potential `Matrix.haarFramePotential k d` on two-level
(qubit) systems (`Fintype.card d = 2`) as the `k`-th Catalan number
`catalan k = (2 * k) ! / ((k !) * ((k + 1) !))` via Schur--Weyl decomposition of the commutant
`(TauCeti.permTensorActionAlgHom ℂ 2 k).range`, the hook-length / beta-number formula on
two-row Young diagrams, and ballot-number squared summation, together with explicit values
`1, 2, 5` for `k = 1, 2, 3`.

All results are proved under the standard Lean axioms.

## Main declarations

* `Matrix.catalan_eq_factorial_div`: closed factorial quotient formula for `catalan k`.
* `Matrix.haarFramePotential_eq_catalan`: `haarFramePotential k d = (catalan k : ℝ)` whenever
  `Fintype.card d = 2`.
* `Matrix.haarFramePotential_one_of_card_eq_two`,
  `Matrix.haarFramePotential_two_of_card_eq_two`,
  `Matrix.haarFramePotential_three_of_card_eq_two`: explicit qubit frame potentials `1`, `2`,
  and `5` for `k = 1, 2, 3`.
-/

public section
noncomputable section

open scoped Nat DirectSum TensorProduct

namespace Matrix

/-! ### 1. Schur--Weyl commutant dimension -/

section SchurWeylDim

private lemma finite_intertwiningMap {G V W : Type*} [Monoid G] [AddCommGroup V]
    [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] :
    Module.Finite ℂ (Representation.IntertwiningMap ρ σ) :=
  Module.Finite.of_injective
    ({ toFun := Representation.IntertwiningMap.toLinearMap
       map_add' _ _ := rfl
       map_smul' _ _ := rfl } :
      Representation.IntertwiningMap ρ σ →ₗ[ℂ] (V →ₗ[ℂ] W))
    fun _ _ h ↦ Representation.IntertwiningMap.ext (LinearMap.ext (LinearMap.congr_fun h))

private def intertwiningDirectSumEquiv {G ι : Type*} [Monoid G] [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) :
    Representation.IntertwiningMap (Representation.directSum ρ)
        (Representation.directSum ρ) ≃ₗ[ℂ]
      ∀ i j, Representation.IntertwiningMap (ρ i) (ρ j) where
  toFun Φ i j :=
    { toFun v := DirectSum.component ℂ ι V j (Φ (DirectSum.lof ℂ ι V i v))
      map_add' x y := by simp [map_add]
      map_smul' c x := by simp [map_smul]
      isIntertwining' g := LinearMap.ext fun v ↦ by
        have h1 := LinearMap.congr_fun (Φ.isIntertwining' g) (DirectSum.lof ℂ ι V i v)
        dsimp only [LinearMap.comp_apply] at h1
        simp only [Representation.directSum_apply, DirectSum.lmap_lof] at h1
        have hcomp :
            DirectSum.component ℂ ι V j
              ((DirectSum.lmap fun k ↦ ρ k g) (Φ.toLinearMap (DirectSum.lof ℂ ι V i v))) =
              ρ j g (DirectSum.component ℂ ι V j
                (Φ.toLinearMap (DirectSum.lof ℂ ι V i v))) := by
          generalize Φ.toLinearMap (DirectSum.lof ℂ ι V i v) = z
          induction z using DirectSum.induction_on with
          | zero => simp
          | of k u =>
            change DirectSum.component ℂ ι V j
              ((DirectSum.lmap fun k ↦ ρ k g) (DirectSum.lof ℂ ι V k u)) =
              ρ j g (DirectSum.component ℂ ι V j (DirectSum.lof ℂ ι V k u))
            rw [DirectSum.lmap_lof]; by_cases hkj : k = j
            · subst hkj; simp
            · simp [DirectSum.component.of, hkj]
          | add a b ha hb => simp only [map_add, ha, hb]
        dsimp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
        change DirectSum.component ℂ ι V j (Φ.toLinearMap (DirectSum.lof ℂ ι V i (ρ i g v))) =
          ρ j g (DirectSum.component ℂ ι V j (Φ.toLinearMap (DirectSum.lof ℂ ι V i v)))
        rw [h1, hcomp] }
  invFun Ψ :=
    { toFun x :=
        ∑ i : ι, ∑ j : ι, DirectSum.lof ℂ ι V j (Ψ i j (DirectSum.component ℂ ι V i x))
      map_add' x y := by simp only [map_add, ← Finset.sum_add_distrib]
      map_smul' c x := by simp only [map_smul, Finset.smul_sum, RingHom.id_apply]
      isIntertwining' g := LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
          Representation.directSum_apply, map_sum, DirectSum.lmap_lof]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hcomp : DirectSum.component ℂ ι V i ((DirectSum.lmap fun k ↦ ρ k g) x) =
            ρ i g (DirectSum.component ℂ ι V i x) := by
          induction x using DirectSum.induction_on with
          | zero => simp
          | of k u =>
            change DirectSum.component ℂ ι V i
              ((DirectSum.lmap fun k ↦ ρ k g) (DirectSum.lof ℂ ι V k u)) =
              ρ i g (DirectSum.component ℂ ι V i (DirectSum.lof ℂ ι V k u))
            rw [DirectSum.lmap_lof]; by_cases hki : k = i
            · subst hki; simp
            · simp [DirectSum.component.of, hki]
          | add a b ha hb => simp only [map_add, ha, hb]
        have hΨ := LinearMap.congr_fun ((Ψ i j).isIntertwining' g)
          (DirectSum.component ℂ ι V i x)
        dsimp only [LinearMap.comp_apply] at hΨ
        rw [hcomp]; exact congrArg (DirectSum.lof ℂ ι V j) hΨ }
  left_inv Φ := by
    classical
    ext1; refine LinearMap.ext fun x ↦ ?_
    have hrec (z : ⨁ i, V i) :
        z = ∑ i : ι, DirectSum.lof ℂ ι V i (DirectSum.component ℂ ι V i z) :=
      (DirectSum.sum_support_of z).symm.trans
        (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
          rw [DFinsupp.notMem_support_iff.mp hi, map_zero])
    have hstep (j : ι) :
        (∑ i : ι, DirectSum.component ℂ ι V j
          (Φ (DirectSum.lof ℂ ι V i (DirectSum.component ℂ ι V i x)))) =
          DirectSum.component ℂ ι V j (Φ.toLinearMap x) := by
      rw [← map_sum, ← map_sum, ← hrec x]; rfl
    conv_rhs => rw [hrec (Φ.toLinearMap x)]
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← map_sum]; exact congrArg (DirectSum.lof ℂ ι V j) (hstep j)
  right_inv Ψ := by
    ext i j v
    change DirectSum.component ℂ ι V j (∑ i' : ι, ∑ j' : ι, DirectSum.lof ℂ ι V j'
      (Ψ i' j' (DirectSum.component ℂ ι V i' (DirectSum.lof ℂ ι V i v)))) = Ψ i j v
    simp only [map_sum]
    rw [Finset.sum_eq_single i _ (fun h ↦ (h (Finset.mem_univ i)).elim)]
    · rw [Finset.sum_eq_single j _ (fun h ↦ (h (Finset.mem_univ j)).elim)]
      · simp
      · intro j' _ hj'; simp [DirectSum.component.of, hj']
    · intro i' _ hi'; refine Finset.sum_eq_zero fun j' _ ↦ ?_
      simp [DirectSum.component.of, Ne.symm hi']
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private def tensorFunEquiv (V W : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] :
    V ⊗[ℂ] W ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → W) :=
  let b := Module.finBasis ℂ V
  LinearEquiv.ofLinearMap
    (TensorProduct.lift (LinearMap.mk₂ ℂ (fun v w j ↦ b.repr v j • w)
      (fun u v w ↦ funext fun j ↦ by simp [add_smul])
      (fun c u w ↦ funext fun j ↦ by simp [smul_smul])
      (fun u x y ↦ funext fun j ↦ by simp [smul_add])
      (fun c u w ↦ funext fun j ↦ by simp [smul_comm _ c])))
    { toFun f := ∑ j, b j ⊗ₜ f j
      map_add' f g := by simp [TensorProduct.tmul_add, Finset.sum_add_distrib]
      map_smul' c f := by simp [TensorProduct.tmul_smul, Finset.smul_sum] }
    (by ext f j; simp [Module.Basis.repr_self, Finsupp.single_apply])
    (TensorProduct.ext' fun v w ↦ by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply, LinearMap.id_apply]
      simp_rw [← TensorProduct.smul_tmul]; rw [← TensorProduct.sum_tmul, b.sum_repr])

private lemma tensorFunEquiv_tmul (V W : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
    (v : V) (w : W) (j : Fin (Module.finrank ℂ V)) :
    tensorFunEquiv V W (v ⊗ₜ w) j = (Module.finBasis ℂ V).repr v j • w := rfl

private lemma finrank_intertwining_tprod_trivial {G V₁ V₂ W₁ W₂ : Type*} [Monoid G]
    [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
    [AddCommGroup W₁] [Module ℂ W₁] [FiniteDimensional ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₂]
    (ρ₁ : Representation ℂ G W₁) (ρ₂ : Representation ℂ G W₂) :
    Module.finrank ℂ (Representation.IntertwiningMap
        ((Representation.trivial ℂ G V₁).tprod ρ₁)
        ((Representation.trivial ℂ G V₂).tprod ρ₂)) =
      Module.finrank ℂ V₁ * Module.finrank ℂ V₂ *
        Module.finrank ℂ (Representation.IntertwiningMap ρ₁ ρ₂) := by
  let b₁ := Module.finBasis ℂ V₁
  let eR := tensorFunEquiv V₂ W₂
  have heR_comm (g : G) (x : V₂ ⊗[ℂ] W₂) (j : Fin (Module.finrank ℂ V₂)) :
      eR (TensorProduct.map LinearMap.id (ρ₂ g) x) j = ρ₂ g (eR x j) := by
    induction x using TensorProduct.inductionOn with
    | tmul v u => simp [eR, tensorFunEquiv_tmul, map_smul]
    | add x y hx hy => simp [map_add, hx, hy]
  have heR_symm_comm (g : G) (f : Fin (Module.finrank ℂ V₂) → W₂) :
      eR.symm (fun j ↦ ρ₂ g (f j)) = TensorProduct.map LinearMap.id (ρ₂ g) (eR.symm f) :=
    eR.injective (by rw [eR.apply_symm_apply]; ext j; rw [heR_comm, eR.apply_symm_apply])
  have hpi : Representation.IntertwiningMap ((Representation.trivial ℂ G V₁).tprod ρ₁)
        ((Representation.trivial ℂ G V₂).tprod ρ₂) ≃ₗ[ℂ]
      (Fin (Module.finrank ℂ V₁) → Fin (Module.finrank ℂ V₂) →
        Representation.IntertwiningMap ρ₁ ρ₂) :=
    { toFun Φ i j :=
        { toFun w := eR (Φ (b₁ i ⊗ₜ w)) j
          map_add' x y := by simp [TensorProduct.tmul_add]
          map_smul' c x := by simp [TensorProduct.tmul_smul]
          isIntertwining' g := LinearMap.ext fun w ↦ by
            have hΦ := LinearMap.congr_fun (Φ.isIntertwining' g) (b₁ i ⊗ₜ w)
            dsimp only [LinearMap.comp_apply] at hΦ
            have htriv₂ : Representation.trivial ℂ G V₂ g = LinearMap.id :=
              LinearMap.ext fun _ ↦ rfl
            rw [Representation.tprod_apply, TensorProduct.map_tmul,
              Representation.trivial_apply, Representation.tprod_apply, htriv₂] at hΦ
            dsimp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
            change eR (Φ.toLinearMap (b₁ i ⊗ₜ ρ₁ g w)) j =
              ρ₂ g (eR (Φ.toLinearMap (b₁ i ⊗ₜ w)) j)
            rw [hΦ, heR_comm] }
      invFun Ψ :=
        { toFun := TensorProduct.lift
            (LinearMap.mk₂ ℂ (fun v₁ w₁ ↦ eR.symm fun j ↦ ∑ i, b₁.repr v₁ i • Ψ i j w₁)
              (fun u v w ↦ by
                simp only [map_add, Finsupp.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
                rw [← map_add]; rfl)
              (fun c u w ↦ by
                simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
                rw [← map_smul]; congr 1; ext j
                simp only [Pi.smul_apply, Finset.smul_sum, mul_smul])
              (fun u x y ↦ by
                simp only [map_add, smul_add, Finset.sum_add_distrib]; rw [← map_add]; rfl)
              (fun c u w ↦ by
                rw [← map_smul]; congr 1; ext j
                simp only [Pi.smul_apply, map_smul, smul_comm _ c, Finset.smul_sum]))
          map_add' x y := by simp [map_add]
          map_smul' c x := by simp [map_smul]
          isIntertwining' g := TensorProduct.ext' fun v₁ w₁ ↦ by
            change eR.symm (fun j ↦ ∑ i, b₁.repr v₁ i • Ψ i j (ρ₁ g w₁)) =
              TensorProduct.map LinearMap.id (ρ₂ g)
                (eR.symm fun j ↦ ∑ i, b₁.repr v₁ i • Ψ i j w₁)
            have hsum : (fun j ↦ ∑ i, b₁.repr v₁ i • Ψ i j (ρ₁ g w₁)) =
                fun j ↦ ρ₂ g (∑ i, b₁.repr v₁ i • Ψ i j w₁) := funext fun j ↦ by
              simp only [map_sum, map_smul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hΨ := LinearMap.congr_fun ((Ψ i j).isIntertwining' g) w₁
              dsimp only [LinearMap.comp_apply] at hΨ
              exact congrArg ((b₁.repr v₁ i) • ·) hΨ
            rw [hsum, heR_symm_comm] }
      left_inv Φ := by
        ext1; refine TensorProduct.ext' fun v₁ w₁ ↦ ?_
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
        change eR.symm (fun j ↦ ∑ i, b₁.repr v₁ i • eR (Φ (b₁ i ⊗ₜ w₁)) j) =
          Φ.toLinearMap (v₁ ⊗ₜ w₁)
        conv_rhs => rw [← b₁.sum_repr v₁, TensorProduct.sum_tmul]
        simp only [← TensorProduct.smul_tmul']
        apply eR.injective; rw [eR.apply_symm_apply]; ext j
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
        rfl
      right_inv Ψ := by
        ext i j w₁
        simp [TensorProduct.lift.tmul, LinearMap.mk₂_apply, Module.Basis.repr_self,
          Finsupp.single_apply]
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  have : Module.Finite ℂ (Representation.IntertwiningMap ρ₁ ρ₂) :=
    finite_intertwiningMap ρ₁ ρ₂
  rw [hpi.finrank_eq, Module.finrank_pi_fintype ℂ]
  simp only [Module.finrank_pi_fintype ℂ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id]
  ring

private lemma finrank_range_permTensorActionAlgHom (n k : ℕ) :
    Module.finrank ℂ (TauCeti.permTensorActionAlgHom ℂ n k).range =
      ∑ μ : k.Partition with (YoungDiagram.ofPartition μ).colLen 0 ≤ n,
        TauCeti.standardCount (YoungDiagram.ofPartition μ) ^ 2 := by
  have : NeZero (k ! : ℂ) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)⟩
  rw [← TauCeti.centralizer_range_tensorPowerRep_eq_range_permTensorActionAlgHom]
  let eCent : Subalgebra.centralizer ℂ (Set.range (TauCeti.tensorPowerRep ℂ n k)) ≃ₗ[ℂ]
      Representation.IntertwiningMap (TauCeti.tensorPowerRep ℂ n k)
        (TauCeti.tensorPowerRep ℂ n k) :=
    { toFun f := ⟨f.1, fun g ↦ (f.2 _ ⟨g, rfl⟩).symm⟩
      invFun Φ := ⟨Φ.toLinearMap, fun _ ⟨g, hg⟩ ↦ hg ▸ (Φ.isIntertwining' g).symm⟩
      left_inv _ := Subtype.ext rfl
      right_inv _ := Representation.IntertwiningMap.ext rfl
      map_add' _ _ := Representation.IntertwiningMap.ext rfl
      map_smul' _ _ := Representation.IntertwiningMap.ext rfl }
  rw [eCent.finrank_eq]
  let F := fun μ : k.Partition ↦
    (Representation.trivial ℂ (GL (Fin n) ℂ)
      (Ideal.span {μ.youngSymmetrizer ℂ} :
        Ideal (MonoidAlgebra ℂ (Equiv.Perm (Fin k))))).tprod
      (TauCeti.weylRepOfShape ℂ n (YoungDiagram.ofPartition μ))
  let eSW := (TauCeti.schurWeylEquiv ℂ n k).toLinearEquiv
  have heSW_lm (g : GL (Fin n) ℂ) :
      eSW.toLinearMap ∘ₗ Representation.directSum F g =
        TauCeti.tensorPowerRep ℂ n k g ∘ₗ eSW.toLinearMap := by
    refine DirectSum.linearMap_ext ℂ fun μ ↦ TensorProduct.ext' fun a w ↦ ?_
    have h := LinearMap.congr_fun ((TauCeti.schurWeylEquiv ℂ n k).isIntertwining' (1, g))
      (DirectSum.lof ℂ k.Partition _ μ (a ⊗ₜ w))
    dsimp only [LinearMap.comp_apply, Representation.Equiv.toLinearEquiv_apply] at h
    rw [TauCeti.permTensorPowerRep_apply, map_one, one_mul] at h
    simpa [F, eSW, Representation.directSum_apply, Representation.tprod_apply,
      MonoidHom.comp_apply, MonoidHom.coe_fst, MonoidHom.coe_snd, map_one,
      Representation.trivial_apply, Module.End.one_eq_id] using h
  have heSW (g : GL (Fin n) ℂ) (x) :
      eSW (Representation.directSum F g x) = TauCeti.tensorPowerRep ℂ n k g (eSW x) :=
    LinearMap.congr_fun (heSW_lm g) x
  let eInt : Representation.IntertwiningMap (TauCeti.tensorPowerRep ℂ n k)
        (TauCeti.tensorPowerRep ℂ n k) ≃ₗ[ℂ]
      Representation.IntertwiningMap (Representation.directSum F)
        (Representation.directSum F) :=
    { toFun Φ :=
        { toLinearMap := eSW.symm.toLinearMap ∘ₗ Φ.toLinearMap ∘ₗ eSW.toLinearMap
          isIntertwining' g := LinearMap.ext fun x ↦ by
            dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
            apply eSW.injective; rw [heSW, heSW, eSW.apply_symm_apply, eSW.apply_symm_apply]
            have hΦ := LinearMap.congr_fun (Φ.isIntertwining' g) (eSW x)
            dsimp only [LinearMap.comp_apply] at hΦ; exact hΦ }
      invFun Ψ :=
        { toLinearMap := eSW.toLinearMap ∘ₗ Ψ.toLinearMap ∘ₗ eSW.symm.toLinearMap
          isIntertwining' g := LinearMap.ext fun y ↦ by
            dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
            have hy := heSW g (eSW.symm y); rw [eSW.apply_symm_apply] at hy
            rw [← hy, eSW.symm_apply_apply, ← heSW]
            have hΨ := LinearMap.congr_fun (Ψ.isIntertwining' g) (eSW.symm y)
            dsimp only [LinearMap.comp_apply] at hΨ; exact congrArg eSW hΨ }
      left_inv _ := by ext x; simp
      right_inv _ := by ext x; simp
      map_add' _ _ := by ext x; simp
      map_smul' _ _ := by ext x; simp }
  have : Module.Finite ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin k))) :=
    Module.Finite.of_basis (MonoidAlgebra.basis (Equiv.Perm (Fin k)) ℂ)
  have hfin_I (μ : k.Partition) :
      Module.Finite ℂ (Ideal.span {μ.youngSymmetrizer ℂ} :
        Ideal (MonoidAlgebra ℂ (Equiv.Perm (Fin k)))) :=
    Module.Finite.of_injective
      ({ toFun := Subtype.val
         map_add' _ _ := rfl
         map_smul' _ _ := rfl } :
        (Ideal.span {μ.youngSymmetrizer ℂ} :
          Ideal (MonoidAlgebra ℂ (Equiv.Perm (Fin k)))) →ₗ[ℂ]
          MonoidAlgebra ℂ (Equiv.Perm (Fin k)))
      Subtype.val_injective
  have hfin_W (μ : k.Partition) :
      Module.Finite ℂ (TauCeti.weylModuleOfShape ℂ n
        (YoungDiagram.ofPartition μ)).toSubmodule :=
    have : Module.Finite ℂ (⨂[ℂ]^(YoungDiagram.ofPartition μ).card (Fin n → ℂ)) :=
      Module.Finite.of_basis (TauCeti.tensorPowerBasis ℂ n _)
    Module.Finite.of_injective
      (TauCeti.weylModuleOfShape ℂ n (YoungDiagram.ofPartition μ)).toSubmodule.subtype
      Subtype.val_injective
  have (i j : k.Partition) :
      Module.Finite ℂ (Representation.IntertwiningMap (F i) (F j)) := by
    have := hfin_I i; have := hfin_I j; have := hfin_W i; have := hfin_W j
    exact finite_intertwiningMap (F i) (F j)
  rw [eInt.finrank_eq, (intertwiningDirectSumEquiv F).finrank_eq, Module.finrank_pi_fintype ℂ]
  have hstep (i : k.Partition) :
      Module.finrank ℂ (∀ j : k.Partition, Representation.IntertwiningMap (F i) (F j)) =
        ∑ j : k.Partition, Module.finrank ℂ (Representation.IntertwiningMap (F i) (F j)) :=
    Module.finrank_pi_fintype ℂ
  simp_rw [hstep, F, finrank_intertwining_tprod_trivial]
  have hS_dim (μ : k.Partition) :
      Module.finrank ℂ (Ideal.span {μ.youngSymmetrizer ℂ} :
        Ideal (MonoidAlgebra ℂ (Equiv.Perm (Fin k)))) =
        TauCeti.standardCount (YoungDiagram.ofPartition μ) := by
    rw [Nat.Partition.finrank_span_youngSymmetrizer, TauCeti.finrank_spechtModule]
  have hbot_sub (μ : k.Partition) (h : ¬ (YoungDiagram.ofPartition μ).colLen 0 ≤ n) :
      Subsingleton (TauCeti.weylModuleOfShape ℂ n (YoungDiagram.ofPartition μ)).toSubmodule := by
    rw [(TauCeti.weylModuleOfShape_eq_bot_iff ℂ n _).mpr (not_le.mp h),
      Subrepresentation.toSubmodule_bot]; infer_instance
  have hW_dim (μ ν : k.Partition) :
      Module.finrank ℂ (Representation.IntertwiningMap
        (TauCeti.weylRepOfShape ℂ n (YoungDiagram.ofPartition μ))
        (TauCeti.weylRepOfShape ℂ n (YoungDiagram.ofPartition ν))) =
        if (YoungDiagram.ofPartition μ).colLen 0 ≤ n ∧ μ = ν then 1 else 0 := by
    by_cases hμ : (YoungDiagram.ofPartition μ).colLen 0 ≤ n
    · by_cases hν : (YoungDiagram.ofPartition ν).colLen 0 ≤ n
      · have : (TauCeti.weylRepOfShape ℂ n (YoungDiagram.ofPartition μ)).IsIrreducible :=
          (TauCeti.isIrreducible_weylRepOfShape_iff _).mpr hμ
        have : (TauCeti.weylRepOfShape ℂ n (YoungDiagram.ofPartition ν)).IsIrreducible :=
          (TauCeti.isIrreducible_weylRepOfShape_iff _).mpr hν
        by_cases hμν : μ = ν
        · subst hμν; rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hμ, rfl⟩).elim]
          exact Representation.IsIrreducible.finrank_intertwiningMap_self _
        · rw [ite_eq_right_iff.mpr fun (h : (YoungDiagram.ofPartition μ).colLen 0 ≤ n ∧ μ = ν) ↦
              (hμν h.2).elim]
          have hne : YoungDiagram.ofPartition μ ≠ YoungDiagram.ofPartition ν :=
            fun h ↦ hμν (YoungDiagram.ofPartition_injective h)
          have : IsEmpty ((TauCeti.weylRepOfShape ℂ n (YoungDiagram.ofPartition μ)).Equiv
              (TauCeti.weylRepOfShape ℂ n (YoungDiagram.ofPartition ν))) :=
            not_nonempty_iff.mp (by rw [TauCeti.nonempty_equiv_weylRepOfShape_iff ℂ hμ]; exact hne)
          exact Module.finrank_zero_of_subsingleton
      · rw [ite_eq_right_iff.mpr fun (h : (YoungDiagram.ofPartition μ).colLen 0 ≤ n ∧ μ = ν) ↦
            (hν (h.2 ▸ h.1)).elim]
        have := hbot_sub ν hν
        have : Subsingleton (Representation.IntertwiningMap
            (TauCeti.weylRepOfShape ℂ n (YoungDiagram.ofPartition μ))
            (TauCeti.weylRepOfShape ℂ n (YoungDiagram.ofPartition ν))) :=
          ⟨fun _ _ ↦ Representation.IntertwiningMap.ext
            (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)⟩
        exact Module.finrank_zero_of_subsingleton
    · rw [ite_eq_right_iff.mpr fun (h : (YoungDiagram.ofPartition μ).colLen 0 ≤ n ∧ μ = ν) ↦
          (hμ h.1).elim]
      have := hbot_sub μ hμ
      have : Subsingleton (Representation.IntertwiningMap
          (TauCeti.weylRepOfShape ℂ n (YoungDiagram.ofPartition μ))
          (TauCeti.weylRepOfShape ℂ n (YoungDiagram.ofPartition ν))) :=
        ⟨fun _ _ ↦ Representation.IntertwiningMap.ext (LinearMap.ext fun x ↦ by
          have hx : x = 0 := Subsingleton.elim x 0; rw [hx, map_zero, map_zero])⟩
      exact Module.finrank_zero_of_subsingleton
  simp_rw [hS_dim, hW_dim]
  have hmul_ite (μ ν : k.Partition) :
      TauCeti.standardCount (YoungDiagram.ofPartition μ) *
          TauCeti.standardCount (YoungDiagram.ofPartition ν) *
          (if (YoungDiagram.ofPartition μ).colLen 0 ≤ n ∧ μ = ν then 1 else 0) =
        if μ = ν then (if μ.parts.card ≤ n then
          TauCeti.standardCount (YoungDiagram.ofPartition μ) ^ 2 else 0) else 0 := by
    rw [YoungDiagram.colLen_zero_ofPartition]
    by_cases hμ : μ.parts.card ≤ n <;> by_cases hμν : μ = ν <;> simp [hμν, sq, hμ]
  simp_rw [hmul_ite, YoungDiagram.colLen_zero_ofPartition]
  simp [Finset.sum_filter]

end SchurWeylDim

/-! ### 2. Catalan evaluation for qubit systems (`|d| = 2`) -/

section CatalanEval

/-- **Factorial formula for Catalan numbers:**
`catalan k = (2 * k) ! / ((k !) * ((k + 1) !))`. -/
theorem catalan_eq_factorial_div (k : ℕ) :
    catalan k = (2 * k) ! / ((k !) * ((k + 1) !)) := by
  rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.add_choose k k, Nat.div_div_eq_div_mul, mul_assoc, mul_comm (k !) (k + 1),
    ← Nat.factorial_succ]

private lemma twoRowFun_antitone (k j : ℕ) (hj : 2 * j ≤ k) : Antitone ![k - j, j] := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all; omega

private lemma twoRowDiagram_card (k j : ℕ) (hj : 2 * j ≤ k) :
    (YoungDiagram.ofRowLensFin ![k - j, j] (twoRowFun_antitone k j hj)).card = k := by
  rw [YoungDiagram.card_ofRowLensFin, Fin.sum_univ_two]; simp; omega

private noncomputable def twoRowPartition (k j : ℕ) (hj : 2 * j ≤ k) : k.Partition :=
  (YoungDiagram.ofRowLensFin ![k - j, j] (twoRowFun_antitone k j hj)).toPartition
    (twoRowDiagram_card k j hj)

private lemma ofPartition_twoRowPartition (k j : ℕ) (hj : 2 * j ≤ k) :
    YoungDiagram.ofPartition (twoRowPartition k j hj) =
      YoungDiagram.ofRowLensFin ![k - j, j] (twoRowFun_antitone k j hj) :=
  YoungDiagram.ofPartition_toPartition _

private lemma standardCount_twoRowDiagram (k j : ℕ) (hj : 2 * j ≤ k) :
    (TauCeti.standardCount (YoungDiagram.ofPartition (twoRowPartition k j hj)) : ℤ) =
      (k.choose j : ℤ) - if j = 0 then 0 else (k.choose (j - 1) : ℤ) := by
  have hcol : (YoungDiagram.ofPartition (twoRowPartition k j hj)).colLen 0 ≤ 2 := by
    rw [ofPartition_twoRowPartition]; exact YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  have hcard : (YoungDiagram.ofPartition (twoRowPartition k j hj)).card = k :=
    YoungDiagram.card_ofPartition _
  have hb0 : (YoungDiagram.ofPartition (twoRowPartition k j hj)).betaNumber 2 0 = k - j + 1 := by
    rw [YoungDiagram.betaNumber_def, ofPartition_twoRowPartition]
    change (YoungDiagram.ofRowLensFin ![k - j, j] _).rowLen ((0 : Fin 2) : ℕ) + (2 - 1 - 0) = _
    rw [YoungDiagram.rowLen_ofRowLensFin]; rfl
  have hb1 : (YoungDiagram.ofPartition (twoRowPartition k j hj)).betaNumber 2 1 = j := by
    rw [YoungDiagram.betaNumber_def, ofPartition_twoRowPartition]
    change (YoungDiagram.ofRowLensFin ![k - j, j] _).rowLen ((1 : Fin 2) : ℕ) + (2 - 1 - 1) = j
    rw [YoungDiagram.rowLen_ofRowLensFin]; simp
  have hfr := TauCeti.standardCount_mul_prod_factorial_betaNumber
    (YoungDiagram.ofPartition (twoRowPartition k j hj)) hcol
  rw [Finset.prod_range_succ, Finset.prod_range_one, hb0, hb1, hcard,
    Finset.prod_range_succ, Finset.prod_range_one,
    show Finset.Ico (0 + 1) 2 = {1} by decide, Finset.prod_singleton,
    show Finset.Ico (1 + 1) 2 = ∅ by decide, Finset.prod_empty, mul_one, hb0, hb1] at hfr
  have hfrZ : (TauCeti.standardCount (YoungDiagram.ofPartition (twoRowPartition k j hj)) : ℤ) *
      (((k - j + 1) ! * (j !) : ℕ) : ℤ) = (k ! : ℤ) * ((k - j + 1 : ℤ) - j) := by
    have hz := congrArg (Nat.cast : ℕ → ℤ) hfr; push_cast at hz
    rw [Nat.cast_sub (by omega : j ≤ k - j + 1), Nat.cast_add,
      Nat.cast_sub (by omega : j ≤ k)] at hz
    simpa [mul_assoc] using hz
  have hpos : (((k - j + 1) ! * (j !) : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'
  rcases eq_or_ne j 0 with rfl | hj0
  · simp only [↓reduceIte, sub_zero, Nat.choose_zero_right, Nat.cast_one]
    have h1 : (1 : ℤ) * (((k - 0 + 1) ! * (0 !) : ℕ) : ℤ) =
        (k ! : ℤ) * ((k - 0 + 1 : ℤ) - 0) := by simp [Nat.factorial_succ]; ring
    exact mul_right_cancel₀ hpos (hfrZ.trans h1.symm)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj0)]
    have hch1 : (k.choose j : ℤ) * (((k - j + 1) ! * (j !) : ℕ) : ℤ) =
        (k ! : ℤ) * (k - j + 1 : ℤ) := by
      have hm := congrArg (Nat.cast : ℕ → ℤ)
        (Nat.choose_mul_factorial_mul_factorial (show j ≤ k by omega))
      push_cast at hm
      calc (k.choose j : ℤ) * (((k - j + 1) ! * (j !) : ℕ) : ℤ)
          = ((k.choose j : ℤ) * (j ! : ℤ) * ((k - j) ! : ℤ)) * (k - j + 1 : ℤ) := by
              rw [Nat.cast_mul, Nat.factorial_succ]; push_cast
              rw [Nat.cast_sub (by omega : j ≤ k)]; ring
        _ = (k ! : ℤ) * (k - j + 1 : ℤ) := by rw [hm]
    have hch2 : (k.choose (j - 1) : ℤ) * (((k - j + 1) ! * (j !) : ℕ) : ℤ) =
        (k ! : ℤ) * (j : ℤ) := by
      have hm := Nat.choose_mul_factorial_mul_factorial (show j - 1 ≤ k by omega)
      rw [show k - (j - 1) = k - j + 1 by omega] at hm
      have hmz := congrArg (Nat.cast : ℕ → ℤ) hm; push_cast at hmz
      have hfj : (j ! : ℤ) = (j : ℤ) * ((j - 1) ! : ℤ) := by
        cases j with | zero => exact absurd rfl hj0 | succ m => simp [Nat.factorial_succ]
      calc (k.choose (j - 1) : ℤ) * (((k - j + 1) ! * (j !) : ℕ) : ℤ)
          = ((k.choose (j - 1) : ℤ) * ((j - 1) ! : ℤ) * ((k - j + 1) ! : ℤ)) * (j : ℤ) := by
              rw [Nat.cast_mul, hfj]; ring
        _ = (k ! : ℤ) * (j : ℤ) := by rw [hmz]
    have hsub : ((k.choose j : ℤ) - (k.choose (j - 1) : ℤ)) * (((k - j + 1) ! * (j !) : ℕ) : ℤ) =
        (k ! : ℤ) * ((k - j + 1 : ℤ) - j) := by rw [sub_mul, hch1, hch2, mul_sub]
    exact mul_right_cancel₀ hpos (hfrZ.trans hsub.symm)

private lemma sum_chooseDiff_sq (k : ℕ) :
    ∑ j ∈ Finset.range (k / 2 + 1),
        ((k.choose j : ℤ) - if j = 0 then 0 else (k.choose (j - 1) : ℤ)) ^ 2 =
      (catalan k : ℤ) := by
  let b : ℕ → ℤ := fun j ↦ (k.choose j : ℤ) - if j = 0 then 0 else (k.choose (j - 1) : ℤ)
  have hsymm (j : ℕ) (hj : j ≤ k + 1) : b (k + 1 - j) = - b j := by
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [b]
    · rcases eq_or_ne j (k + 1) with rfl | hjk
      · simp [b]
      · have hk1 : k + 1 - j ≠ 0 := by omega
        simp only [b, ite_eq_right_iff.mpr (fun h ↦ absurd h hj0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hk1), show k + 1 - j - 1 = k - j by omega]
        rw [show k + 1 - j = k - (j - 1) by omega, Nat.choose_symm (show j - 1 ≤ k by omega),
          Nat.choose_symm (show j ≤ k by omega)]; ring
  have hfull_eq_two : ∑ j ∈ Finset.range (k + 2), b j ^ 2 =
      2 * ∑ j ∈ Finset.range (k / 2 + 1), b j ^ 2 := by
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [show 2 * m / 2 + 1 = m + 1 by omega,
        show 2 * m + 2 = (m + 1) + (m + 1) by omega, Finset.sum_range_add]
      have hrefl : ∑ i ∈ Finset.range (m + 1), b (m + 1 + i) ^ 2 =
          ∑ j ∈ Finset.range (m + 1), b j ^ 2 := by
        rw [← Finset.sum_range_reflect (fun j ↦ b j ^ 2) (m + 1)]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        rw [show m + 1 - 1 - i = m - i by omega,
          show m + 1 + i = 2 * m + 1 - (m - i) by omega, hsymm (m - i) (by omega), neg_sq]
      rw [hrefl, two_mul]
    · rw [show (2 * m + 1) / 2 + 1 = m + 1 by omega,
        show 2 * m + 1 + 2 = (m + 1) + (1 + (m + 1)) by omega, Finset.sum_range_add]
      conv_lhs => arg 2; rw [Finset.sum_range_add, Finset.sum_range_one, add_zero]
      have hmid : b (m + 1) = 0 := by
        have h := hsymm (m + 1) (by omega)
        rw [show 2 * m + 1 + 1 - (m + 1) = m + 1 by omega] at h; linarith
      have hrefl : ∑ i ∈ Finset.range (m + 1), b (m + 1 + (1 + i)) ^ 2 =
          ∑ j ∈ Finset.range (m + 1), b j ^ 2 := by
        rw [← Finset.sum_range_reflect (fun j ↦ b j ^ 2) (m + 1)]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        rw [show m + 1 - 1 - i = m - i by omega,
          show m + 1 + (1 + i) = 2 * m + 2 - (m - i) by omega, hsymm (m - i) (by omega), neg_sq]
      rw [hmid, sq, zero_mul, zero_add, hrefl, two_mul]
  let c₁ : ℕ → ℤ := fun j ↦ (k.choose j : ℤ)
  let c₂ : ℕ → ℤ := fun j ↦ if j = 0 then 0 else (k.choose (j - 1) : ℤ)
  have hfull_calc : ∑ j ∈ Finset.range (k + 2), b j ^ 2 = 2 * (catalan k : ℤ) := by
    have hsq (j : ℕ) : b j ^ 2 = c₁ j ^ 2 + c₂ j ^ 2 - 2 * (c₁ j * c₂ j) := by
      change (c₁ j - c₂ j) ^ 2 = _; ring
    simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hc1 : ∑ j ∈ Finset.range (k + 2), c₁ j ^ 2 = ((2 * k).choose k : ℤ) := by
      rw [Finset.sum_range_succ]
      simp only [c₁, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), Nat.cast_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      exact_mod_cast Nat.sum_range_choose_sq k
    have hc2 : ∑ j ∈ Finset.range (k + 2), c₂ j ^ 2 = ((2 * k).choose k : ℤ) := by
      rw [Finset.sum_range_succ']
      simp only [c₂, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_one_sub_one]
      exact_mod_cast Nat.sum_range_choose_sq k
    rw [hc1, hc2]; rcases k with _ | m
    · simp [c₁, c₂, Finset.sum_range_succ]
    · have hcross : ∑ j ∈ Finset.range (m + 1 + 2), c₁ j * c₂ j =
          ((2 * (m + 1)).choose m : ℤ) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ]
        simp only [c₁, c₂, ↓reduceIte, mul_zero, add_zero, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, Nat.add_one_sub_one, Nat.choose_eq_zero_of_lt (by omega : m + 1 < m + 2),
          Nat.cast_zero, zero_mul]
        have hvan : ∑ ij ∈ Finset.antidiagonal m,
            ((m + 1).choose ij.1 : ℤ) * ((m + 1).choose ij.2 : ℤ) =
            ((2 * (m + 1)).choose m : ℤ) := by
          have hv := Nat.add_choose_eq (m + 1) (m + 1) m; rw [← two_mul] at hv
          exact_mod_cast hv.symm
        rw [← hvan, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun x y ↦ ((m + 1).choose x : ℤ) * ((m + 1).choose y : ℤ))]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [← Nat.choose_symm (show j + 1 ≤ m + 1 by omega),
          show m + 1 - (j + 1) = m - j by omega, mul_comm]
      have hcat : ((2 * (m + 1)).choose (m + 1) : ℤ) - ((2 * (m + 1)).choose m : ℤ) =
          (catalan (m + 1) : ℤ) := by
        have hm := Nat.choose_succ_right_eq (2 * (m + 1)) m
        rw [show 2 * (m + 1) - m = m + 2 by omega] at hm
        have hcat_nat := succ_mul_catalan_eq_centralBinom (m + 1)
        rw [Nat.centralBinom_eq_two_mul_choose] at hcat_nat
        refine mul_left_cancel₀ (by positivity : (m + 2 : ℤ) ≠ 0) ?_
        have hmZ := congrArg (Nat.cast : ℕ → ℤ) hm
        have h2 : ((m + 2 : ℕ) : ℤ) * (catalan (m + 1) : ℤ) =
            ((2 * (m + 1)).choose (m + 1) : ℤ) := by exact_mod_cast hcat_nat
        push_cast at hmZ h2 ⊢; linarith
      rw [hcross]; linarith
  linarith

/-- **Haar frame potential on two-level (qubit) systems (`|d| = 2`):** when `Fintype.card d = 2`,
the `k`-th Haar frame potential equals the `k`-th Catalan number `catalan k`. -/
theorem haarFramePotential_eq_catalan {k : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (hd : Fintype.card d = 2) :
    haarFramePotential k d = (catalan k : ℝ) := by
  rw [haarFramePotential_eq_finrank_commutant, finrank_unitaryTensorCommutant_eq,
    finrank_range_permTensorActionAlgHom, hd]
  have hsum : ∑ μ : k.Partition with (YoungDiagram.ofPartition μ).colLen 0 ≤ 2,
      TauCeti.standardCount (YoungDiagram.ofPartition μ) ^ 2 =
      ∑ j ∈ (Finset.range (k / 2 + 1)).attach,
        TauCeti.standardCount (YoungDiagram.ofPartition
          (twoRowPartition k j.1 (by have := Finset.mem_range.mp j.2; omega))) ^ 2 := by
    refine (Finset.sum_bij (fun j _ ↦ twoRowPartition k j.1 (by
        have := Finset.mem_range.mp j.2; omega)) ?_ ?_ ?_ ?_).symm
    · intro j _; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rw [ofPartition_twoRowPartition]; exact YoungDiagram.colLen_zero_ofRowLensFin_le _ _
    · intro j₁ _ j₂ _ h
      have h1 : (YoungDiagram.ofPartition (twoRowPartition k j₁.1 _)).rowLen ((1 : Fin 2) : ℕ) =
          (YoungDiagram.ofPartition (twoRowPartition k j₂.1 _)).rowLen ((1 : Fin 2) : ℕ) :=
        congrArg (fun μ ↦ (YoungDiagram.ofPartition μ).rowLen 1) h
      simp only [ofPartition_twoRowPartition, YoungDiagram.rowLen_ofRowLensFin] at h1
      exact Subtype.ext h1
    · intro μ hμ; rw [Finset.mem_filter] at hμ
      have hcol : (YoungDiagram.ofPartition μ).colLen 0 ≤ 2 := hμ.2
      have hcard : (YoungDiagram.ofPartition μ).card = k := YoungDiagram.card_ofPartition μ
      have hsum_rows : (YoungDiagram.ofPartition μ).rowLen 0 +
          (YoungDiagram.ofPartition μ).rowLen 1 = k := by
        have h := YoungDiagram.card_eq_sum_range_rowLen _ hcol
        rw [Finset.sum_range_succ, Finset.sum_range_one] at h; omega
      have hanti := (YoungDiagram.ofPartition μ).rowLen_anti 0 1 (Nat.zero_le 1)
      let j := (YoungDiagram.ofPartition μ).rowLen 1
      refine ⟨⟨j, Finset.mem_range.mpr (by omega)⟩, Finset.mem_attach _ _, ?_⟩
      apply YoungDiagram.ofPartition_injective
      rw [ofPartition_twoRowPartition, ← YoungDiagram.ofRowLensFin_rowLen _ hcol]
      congr 1; ext i; fin_cases i
      · simp [show k - j = (YoungDiagram.ofPartition μ).rowLen 0 by omega]
      · simp [j]
    · intro _ _; rfl
  rw [hsum]
  have hz : (∑ j ∈ (Finset.range (k / 2 + 1)).attach,
      (TauCeti.standardCount (YoungDiagram.ofPartition
        (twoRowPartition k j.1 (by have := Finset.mem_range.mp j.2; omega))) : ℤ) ^ 2) =
      (catalan k : ℤ) := by
    simp_rw [standardCount_twoRowDiagram]
    rw [Finset.sum_attach (Finset.range (k / 2 + 1))
      (fun j ↦ ((k.choose j : ℤ) - if j = 0 then 0 else (k.choose (j - 1) : ℤ)) ^ 2)]
    exact sum_chooseDiff_sq k
  exact_mod_cast hz

/-- On two-level (qubit) systems (`|d| = 2`), the first Haar frame potential equals `1`. -/
theorem haarFramePotential_one_of_card_eq_two {d : Type*} [Fintype d] [DecidableEq d]
    (hd : Fintype.card d = 2) :
    haarFramePotential 1 d = 1 := by
  rw [haarFramePotential_eq_catalan hd, catalan_one, Nat.cast_one]

/-- On two-level (qubit) systems (`|d| = 2`), the second Haar frame potential equals `2`. -/
theorem haarFramePotential_two_of_card_eq_two {d : Type*} [Fintype d] [DecidableEq d]
    (hd : Fintype.card d = 2) :
    haarFramePotential 2 d = 2 := by
  rw [haarFramePotential_eq_catalan hd, catalan_two, Nat.cast_ofNat]

/-- On two-level (qubit) systems (`|d| = 2`), the third Haar frame potential equals `5`. -/
theorem haarFramePotential_three_of_card_eq_two {d : Type*} [Fintype d] [DecidableEq d]
    (hd : Fintype.card d = 2) :
    haarFramePotential 3 d = 5 := by
  rw [haarFramePotential_eq_catalan hd, catalan_three, Nat.cast_ofNat]

end CatalanEval

end Matrix
