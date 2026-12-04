module

public import PaperLib.Analysis.CStarAlgebra.QuasiLocalSpinAlgebra.TensorStack
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Maximally Entangled and Choi Functionals on Doubled Spin Chains

This module constructs the canonical maximally entangled positive linear functional
`CStarAlgebra.maxEntangledMap` on the doubled quasi-local spin algebra
`QuasiLocalSiteAlgebra (Sum.elim d d)` and the Choi functional `CStarAlgebra.choiMap` associated to
any unital $*$-automorphism `α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d`.

It proves normalization (`CStarAlgebra.maxEntangledMap_one`, `CStarAlgebra.choiMap_one`), the
product characterization `CStarAlgebra.maxEntangledMap_sumInlEmbed_mul_sumInrEmbed`, the Choi
formula `CStarAlgebra.choiMap_sumInlEmbed_mul_sumInrEmbed`, and a non-vacuity witness on the 1D
qubit shift.

All declarations in this module are proved under standard Lean axioms.
-/

public section
noncomputable section

open scoped BigOperators ComplexOrder Kronecker

namespace CStarAlgebra

section MaximallyEntangledAndChoi

private abbrev doublePairFinset {Γ : Type*} (J : Finset Γ) :
    Finset (Γ ⊕ Γ) :=
  J.disjSum J

private noncomputable def doubleSpinConfigEquiv {Γ : Type*}
    (d : Γ → ℕ+) (J : Finset Γ) :
    SpinConfig d J × SpinConfig d J ≃ SpinConfig (Sum.elim d d) (doublePairFinset J) where
  toFun p k :=
    match k with
    | ⟨Sum.inl i, hk⟩ => p.1 ⟨i, by simpa [doublePairFinset] using hk⟩
    | ⟨Sum.inr j, hk⟩ => p.2 ⟨j, by simpa [doublePairFinset] using hk⟩
  invFun σ :=
    (fun i ↦ σ ⟨Sum.inl i.1, by simp [doublePairFinset, i.2]⟩,
     fun j ↦ σ ⟨Sum.inr j.1, by simp [doublePairFinset, j.2]⟩)
  left_inv _ := Prod.ext rfl rfl
  right_inv _ := funext fun ⟨k, _⟩ ↦ by cases k <;> rfl

private lemma ofMatrix_symm_add {m n A : Type*} [Add A] (M N : CStarMatrix m n A) :
    CStarMatrix.ofMatrix.symm (M + N) =
      CStarMatrix.ofMatrix.symm M + CStarMatrix.ofMatrix.symm N := rfl

private lemma ofMatrix_symm_smul {m n R A : Type*} [SMul R A] (r : R) (M : CStarMatrix m n A) :
    CStarMatrix.ofMatrix.symm (r • M) = r • CStarMatrix.ofMatrix.symm M := rfl

private lemma finsetEmbed_finsetMatrixEquiv_tprod {Γ : Type*} [DecidableEq Γ]
    (d : Γ → ℕ+) (J : Finset Γ) (u : ∀ i : J, LocalSpinMat d i) :
    finsetEmbed d J (finsetMatrixEquiv d J (PiTensorProduct.tprod ℂ u)) =
      Finset.univ.noncommProd (fun i : J ↦ siteEmbed d i.1 (u i))
        (fun i _ j _ hij ↦ commute_siteEmbed d (fun h ↦ hij (Subtype.ext h)) (u i) (u j)) := by
  have hgen : ∀ s : Finset J,
      finsetEmbed d J (finsetMatrixEquiv d J
          (PiTensorProduct.tprod ℂ (fun i ↦ if i ∈ s then u i else 1))) =
        s.noncommProd (fun i : J ↦ siteEmbed d i.1 (u i))
          (fun i _ j _ hij ↦ commute_siteEmbed d (fun h ↦ hij (Subtype.ext h)) (u i) (u j)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, ↓reduceIte]
      have hone : PiTensorProduct.tprod ℂ (fun i : J ↦ (1 : LocalSpinMat d i)) = 1 := rfl
      rw [hone, map_one, map_one]
      exact (Finset.noncommProd_empty _ _).symm
    | @insert a s has ih =>
      have ht :
          PiTensorProduct.tprod ℂ (fun i : J ↦ if i ∈ insert a s then u i else 1) =
            PiTensorProduct.singleAlgHom a (u a) *
              PiTensorProduct.tprod ℂ (fun i : J ↦ if i ∈ s then u i else 1) := by
        rw [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod]
        congr 1; ext i
        by_cases hi : i = a
        · subst hi; simp [Pi.mulSingle_eq_same, has]
        · simp [hi]
      have hsingle :
          finsetEmbed d J (finsetMatrixEquiv d J (PiTensorProduct.singleAlgHom a (u a))) =
            siteEmbed d a.1 (u a) := by
        rw [finsetEmbed_apply, strictOfFinset_finsetMatrixEquiv,
          PaperLib.InfiniteTensorAlgebra.ofFinset_singleAlgHom ℂ (LocalSpinMat d) a.2 (u a),
          ← strictSingle_apply, ← siteEmbed_apply]
      rw [ht, map_mul, map_mul, hsingle, ih]
      exact (Finset.noncommProd_insert_of_notMem s a
        (fun i : J ↦ siteEmbed d i.1 (u i))
        (fun i _ j _ hij ↦ commute_siteEmbed d (fun h ↦ hij (Subtype.ext h)) (u i) (u j)) has).symm
  simpa using hgen Finset.univ

private lemma ofMatrix_add {m n A : Type*} [Add A] (M N : Matrix m n A) :
    CStarMatrix.ofMatrix (M + N) = CStarMatrix.ofMatrix M + CStarMatrix.ofMatrix N := rfl

private lemma ofMatrix_smul {m n R A : Type*} [SMul R A] (r : R) (M : Matrix m n A) :
    CStarMatrix.ofMatrix (r • M) = r • CStarMatrix.ofMatrix M := rfl

private lemma noncommProd_map_local {α β M : Type*} [Monoid M]
    (s : Finset α) (e : α ↪ β) (f : β → M) (comm) :
    (s.map e).noncommProd f comm = s.noncommProd (fun i ↦ f (e i))
      (fun _ hi _ hj hij ↦ comm (Finset.mem_map_of_mem e hi)
        (Finset.mem_map_of_mem e hj) (e.injective.ne hij)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.map_empty]
    exact (Finset.noncommProd_empty _ _).trans (Finset.noncommProd_empty _ _).symm
  | @insert a s ha ih =>
    have ha' : e a ∉ s.map e := fun h ↦ ha ((Finset.mem_map' e).mp h)
    simp only [Finset.map_insert]
    refine (Finset.noncommProd_insert_of_notMem (s.map e) (e a) f _ ha').trans ?_
    refine Eq.trans ?_ (Finset.noncommProd_insert_of_notMem s a (fun i ↦ f (e i)) _ ha).symm
    exact congrArg (f (e a) * ·) (ih _)

private lemma finsetEmbed_double_mul_kronecker {Γ : Type*} [DecidableEq Γ]
    (d : Γ → ℕ+) (J : Finset Γ)
    (A B : CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ) :
    sumInlEmbed d d (finsetEmbed d J A) * sumInrEmbed d d (finsetEmbed d J B) =
      finsetEmbed (Sum.elim d d) (doublePairFinset J)
        (CStarMatrix.reindexₐ ℂ ℂ (doubleSpinConfigEquiv d J)
          (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm A ⊗ₖ CStarMatrix.ofMatrix.symm B))) := by
  let V := PiTensorProduct ℂ (fun i : J ↦ LocalSpinMat d i)
  let fL : V →ₗ[ℂ] (V →ₗ[ℂ] QuasiLocalSiteAlgebra (Sum.elim d d)) :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            sumInlEmbed d d (finsetEmbed d J (finsetMatrixEquiv d J x)) *
              sumInrEmbed d d (finsetEmbed d J (finsetMatrixEquiv d J y))
          map_add' := fun y₁ y₂ ↦ by rw [map_add, map_add, map_add, mul_add]
          map_smul' := fun c y ↦ by
            simp only [map_smul, mul_smul_comm, RingHom.id_apply] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_mul]
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_mul_assoc,
          RingHom.id_apply] }
  let fR : V →ₗ[ℂ] (V →ₗ[ℂ] QuasiLocalSiteAlgebra (Sum.elim d d)) :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            finsetEmbed (Sum.elim d d) (doublePairFinset J)
              (CStarMatrix.reindexₐ ℂ ℂ (doubleSpinConfigEquiv d J)
                (CStarMatrix.ofMatrix
                  (CStarMatrix.ofMatrix.symm (finsetMatrixEquiv d J x) ⊗ₖ
                    CStarMatrix.ofMatrix.symm (finsetMatrixEquiv d J y))))
          map_add' := fun y₁ y₂ ↦ by
            rw [map_add, ofMatrix_symm_add, Matrix.kronecker_add, ofMatrix_add, map_add, map_add]
          map_smul' := fun c y ↦ by
            rw [map_smul, ofMatrix_symm_smul, Matrix.kronecker_smul, ofMatrix_smul, map_smul,
              map_smul]; rfl }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [map_add, ofMatrix_symm_add, Matrix.add_kronecker, ofMatrix_add, map_add, map_add]
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
        rw [map_smul, ofMatrix_symm_smul, Matrix.smul_kronecker, ofMatrix_smul, map_smul,
          map_smul]; rfl }
  have hExt : fL = fR := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun u ↦ LinearMap.ext fun y ↦ ?_)
    refine LinearMap.congr_fun (PiTensorProduct.ext (MultilinearMap.ext fun v ↦ ?_)) y
    change sumInlEmbed d d (finsetEmbed d J (finsetMatrixEquiv d J (PiTensorProduct.tprod ℂ u))) *
        sumInrEmbed d d (finsetEmbed d J (finsetMatrixEquiv d J (PiTensorProduct.tprod ℂ v))) =
      finsetEmbed (Sum.elim d d) (doublePairFinset J)
        (CStarMatrix.reindexₐ ℂ ℂ (doubleSpinConfigEquiv d J)
          (CStarMatrix.ofMatrix
            (CStarMatrix.ofMatrix.symm (finsetMatrixEquiv d J (PiTensorProduct.tprod ℂ u)) ⊗ₖ
              CStarMatrix.ofMatrix.symm (finsetMatrixEquiv d J (PiTensorProduct.tprod ℂ v)))))
    let w : ∀ k : ↥(doublePairFinset J), LocalSpinMat (Sum.elim d d) k := fun k ↦
      match k with
      | ⟨Sum.inl i, hk⟩ => u ⟨i, by simpa [doublePairFinset] using hk⟩
      | ⟨Sum.inr j, hk⟩ => v ⟨j, by simpa [doublePairFinset] using hk⟩
    have hMatrixEq :
        CStarMatrix.reindexₐ ℂ ℂ (doubleSpinConfigEquiv d J)
          (CStarMatrix.ofMatrix
            (CStarMatrix.ofMatrix.symm (finsetMatrixEquiv d J (PiTensorProduct.tprod ℂ u)) ⊗ₖ
              CStarMatrix.ofMatrix.symm (finsetMatrixEquiv d J (PiTensorProduct.tprod ℂ v)))) =
        finsetMatrixEquiv (Sum.elim d d) (doublePairFinset J) (PiTensorProduct.tprod ℂ w) := by
      refine CStarMatrix.ext fun σ τ ↦ ?_
      rw [finsetMatrixEquiv_def]
      have hL_val :
          CStarMatrix.reindexₐ ℂ ℂ (doubleSpinConfigEquiv d J)
            (CStarMatrix.ofMatrix
              (CStarMatrix.ofMatrix.symm (finsetMatrixEquiv d J (PiTensorProduct.tprod ℂ u)) ⊗ₖ
                CStarMatrix.ofMatrix.symm (finsetMatrixEquiv d J (PiTensorProduct.tprod ℂ v))))
              σ τ =
          (∏ i : J, u i (((doubleSpinConfigEquiv d J).symm σ).1 i)
              (((doubleSpinConfigEquiv d J).symm τ).1 i)) *
            (∏ j : J, v j (((doubleSpinConfigEquiv d J).symm σ).2 j)
              (((doubleSpinConfigEquiv d J).symm τ).2 j)) := by
        simp only [CStarMatrix.reindexₐ_apply]
        change (finsetMatrixEquiv d J (PiTensorProduct.tprod ℂ u))
            ((doubleSpinConfigEquiv d J).symm σ).1 ((doubleSpinConfigEquiv d J).symm τ).1 *
          (finsetMatrixEquiv d J (PiTensorProduct.tprod ℂ v))
            ((doubleSpinConfigEquiv d J).symm σ).2 ((doubleSpinConfigEquiv d J).symm τ).2 = _
        rw [finsetMatrixEquiv_def, finsetMatrixEquiv_def]
      rw [hL_val]
      let eSum : J ⊕ J ≃ (doublePairFinset J : Finset (Γ ⊕ Γ)) :=
        { toFun := fun p ↦ match p with
            | Sum.inl i => ⟨Sum.inl i.1, by simp [doublePairFinset, i.2]⟩
            | Sum.inr j => ⟨Sum.inr j.1, by simp [doublePairFinset, j.2]⟩
          invFun := fun k ↦ match k with
            | ⟨Sum.inl i, hk⟩ => Sum.inl ⟨i, by simpa [doublePairFinset] using hk⟩
            | ⟨Sum.inr j, hk⟩ => Sum.inr ⟨j, by simpa [doublePairFinset] using hk⟩
          left_inv := fun p ↦ by cases p <;> rfl
          right_inv := fun k ↦ by rcases k with ⟨p, _⟩; cases p <;> rfl }
      let g : J ⊕ J → ℂ := fun p ↦ match p with
        | Sum.inl i => u i (((doubleSpinConfigEquiv d J).symm σ).1 i)
            (((doubleSpinConfigEquiv d J).symm τ).1 i)
        | Sum.inr j => v j (((doubleSpinConfigEquiv d J).symm σ).2 j)
            (((doubleSpinConfigEquiv d J).symm τ).2 j)
      have hprod :
          (∏ k : doublePairFinset J, w k (σ k) (τ k)) =
          (∏ i : J, u i (((doubleSpinConfigEquiv d J).symm σ).1 i)
              (((doubleSpinConfigEquiv d J).symm τ).1 i)) *
            (∏ j : J, v j (((doubleSpinConfigEquiv d J).symm σ).2 j)
              (((doubleSpinConfigEquiv d J).symm τ).2 j)) := by
        rw [← Fintype.prod_equiv eSum g (fun k ↦ w k (σ k) (τ k)) (fun p ↦ by cases p <;> rfl),
          Fintype.prod_sum_type]
      exact hprod.symm
    rw [hMatrixEq, finsetEmbed_finsetMatrixEquiv_tprod (Sum.elim d d) (doublePairFinset J) w]
    let gW : ↥(doublePairFinset J) → QuasiLocalSiteAlgebra (Sum.elim d d) :=
      fun k ↦ siteEmbed (Sum.elim d d) k.1 (w k)
    have hL_prod :
        sumInlEmbed d d (finsetEmbed d J (finsetMatrixEquiv d J (PiTensorProduct.tprod ℂ u))) =
        Finset.univ.noncommProd
          (fun i : J ↦ siteEmbed (Sum.elim d d) (Sum.inl i.1) (u i))
          (fun i _ j _ hij ↦ commute_siteEmbed (Sum.elim d d)
            (fun h ↦ hij (Subtype.ext (Sum.inl.inj h))) (u i) (u j)) := by
      rw [finsetEmbed_finsetMatrixEquiv_tprod d J u]
      exact (Finset.map_noncommProd Finset.univ (fun i : J ↦ siteEmbed d i.1 (u i))
        (fun i _ j _ hij ↦ commute_siteEmbed d (fun h ↦ hij (Subtype.ext h)) (u i) (u j))
        (sumInlEmbed d d)).trans
        (Finset.noncommProd_congr rfl (fun i _ ↦ sumInlEmbed_siteEmbed d d i.1 (u i)) _)
    have hR_prod :
        sumInrEmbed d d (finsetEmbed d J (finsetMatrixEquiv d J (PiTensorProduct.tprod ℂ v))) =
        Finset.univ.noncommProd
          (fun j : J ↦ siteEmbed (Sum.elim d d) (Sum.inr j.1) (v j))
          (fun i _ j _ hij ↦ commute_siteEmbed (Sum.elim d d)
            (fun h ↦ hij (Subtype.ext (Sum.inr.inj h))) (v i) (v j)) := by
      rw [finsetEmbed_finsetMatrixEquiv_tprod d J v]
      exact (Finset.map_noncommProd Finset.univ (fun j : J ↦ siteEmbed d j.1 (v j))
        (fun i _ j _ hij ↦ commute_siteEmbed d (fun h ↦ hij (Subtype.ext h)) (v i) (v j))
        (sumInrEmbed d d)).trans
        (Finset.noncommProd_congr rfl (fun j _ ↦ sumInrEmbed_siteEmbed d d j.1 (v j)) _)
    rw [hL_prod, hR_prod]
    let embInl : J ↪ (doublePairFinset J : Finset (Γ ⊕ Γ)) :=
      { toFun := fun i ↦ ⟨Sum.inl i.1, by simp [doublePairFinset, i.2]⟩
        inj' := fun _ _ h ↦ Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)) }
    let embInr : J ↪ (doublePairFinset J : Finset (Γ ⊕ Γ)) :=
      { toFun := fun j ↦ ⟨Sum.inr j.1, by simp [doublePairFinset, j.2]⟩
        inj' := fun _ _ h ↦ Subtype.ext (Sum.inr.inj (congrArg Subtype.val h)) }
    have hdisj : Disjoint (Finset.univ.map embInl) (Finset.univ.map embInr) := by
      rw [Finset.disjoint_left]
      intro _ hk₁ hk₂
      simp only [Finset.mem_map, Finset.mem_univ, true_and, embInl, embInr] at hk₁ hk₂
      rcases hk₁ with ⟨_, rfl⟩
      rcases hk₂ with ⟨_, h⟩
      exact Sum.inr_ne_inl (congrArg Subtype.val h)
    have hunion : (Finset.univ : Finset (doublePairFinset J)) =
        Finset.univ.map embInl ∪ Finset.univ.map embInr := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, embInl, embInr,
        true_iff]
      rcases k with ⟨p, hk⟩
      cases p with
      | inl i => exact Or.inl ⟨⟨i, by simpa [doublePairFinset] using hk⟩, rfl⟩
      | inr j => exact Or.inr ⟨⟨j, by simpa [doublePairFinset] using hk⟩, rfl⟩
    have hW_split :
        Finset.univ.noncommProd gW
            (fun i _ j _ hij ↦ commute_siteEmbed (Sum.elim d d)
              (fun h ↦ hij (Subtype.ext h)) (w i) (w j)) =
          Finset.univ.noncommProd
              (fun i : J ↦ siteEmbed (Sum.elim d d) (Sum.inl i.1) (u i))
              (fun i _ j _ hij ↦ commute_siteEmbed (Sum.elim d d)
                (fun h ↦ hij (Subtype.ext (Sum.inl.inj h))) (u i) (u j)) *
            Finset.univ.noncommProd
              (fun j : J ↦ siteEmbed (Sum.elim d d) (Sum.inr j.1) (v j))
              (fun i _ j _ hij ↦ commute_siteEmbed (Sum.elim d d)
                (fun h ↦ hij (Subtype.ext (Sum.inr.inj h))) (v i) (v j)) := by
      refine (Finset.noncommProd_congr hunion (fun _ _ ↦ rfl) _).trans ?_
      refine (Finset.noncommProd_union_of_disjoint hdisj _ _).trans ?_
      rw [noncommProd_map_local, noncommProd_map_local]
      refine congrArg₂ (· * ·)
        (Finset.noncommProd_congr rfl (fun i _ ↦ rfl) _)
        (Finset.noncommProd_congr rfl (fun j _ ↦ rfl) _)
    exact hW_split.symm
  have hApplied := DFunLike.congr_fun (DFunLike.congr_fun hExt
    ((finsetMatrixEquiv d J).symm A)) ((finsetMatrixEquiv d J).symm B)
  change sumInlEmbed d d
        (finsetEmbed d J (finsetMatrixEquiv d J ((finsetMatrixEquiv d J).symm A))) *
      sumInrEmbed d d
        (finsetEmbed d J (finsetMatrixEquiv d J ((finsetMatrixEquiv d J).symm B))) =
    finsetEmbed (Sum.elim d d) (doublePairFinset J)
      (CStarMatrix.reindexₐ ℂ ℂ (doubleSpinConfigEquiv d J)
        (CStarMatrix.ofMatrix
          (CStarMatrix.ofMatrix.symm
              (finsetMatrixEquiv d J ((finsetMatrixEquiv d J).symm A)) ⊗ₖ
            CStarMatrix.ofMatrix.symm
              (finsetMatrixEquiv d J ((finsetMatrixEquiv d J).symm B)))))
    at hApplied
  rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply] at hApplied
  exact hApplied

private noncomputable def maxEntangledFinsetMap {Γ : Type*} [DecidableEq Γ]
    (d : Γ → ℕ+) (J : Finset Γ) :
    CStarMatrix (SpinConfig (Sum.elim d d) (doublePairFinset J))
      (SpinConfig (Sum.elim d d) (doublePairFinset J)) ℂ →ₚ[ℂ] ℂ :=
  let L : CStarMatrix (SpinConfig (Sum.elim d d) (doublePairFinset J))
      (SpinConfig (Sum.elim d d) (doublePairFinset J)) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M ↦ (Fintype.card (SpinConfig d J) : ℂ)⁻¹ *
        ∑ σ : SpinConfig d J, ∑ τ : SpinConfig d J,
          M (doubleSpinConfigEquiv d J (σ, σ)) (doubleSpinConfigEquiv d J (τ, τ))
      map_add' := fun M₁ M₂ ↦ by
        simp only [CStarMatrix.add_apply, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c M ↦ by
        simp only [CStarMatrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
        ring }
  PositiveLinearMap.mk₀ L fun M hM ↦ by
    obtain ⟨N, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
    let c : ℝ := (Real.sqrt (Fintype.card (SpinConfig d J) : ℝ))⁻¹
    have hc : ((c : ℂ) * (c : ℂ)) = (Fintype.card (SpinConfig d J) : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _),
        Complex.ofReal_inv, Complex.ofReal_natCast]
    have hsum :
        (Fintype.card (SpinConfig d J) : ℂ)⁻¹ *
          ∑ σ : SpinConfig d J, ∑ τ : SpinConfig d J,
            (star N * N) (doubleSpinConfigEquiv d J (σ, σ)) (doubleSpinConfigEquiv d J (τ, τ)) =
        ∑ k : SpinConfig (Sum.elim d d) (doublePairFinset J),
          star ((c : ℂ) * ∑ τ : SpinConfig d J, N k (doubleSpinConfigEquiv d J (τ, τ))) *
            ((c : ℂ) * ∑ τ : SpinConfig d J, N k (doubleSpinConfigEquiv d J (τ, τ))) := by
      have hterm (σ τ : SpinConfig d J) :
          (star N * N) (doubleSpinConfigEquiv d J (σ, σ)) (doubleSpinConfigEquiv d J (τ, τ)) =
            ∑ k : SpinConfig (Sum.elim d d) (doublePairFinset J),
              star (N k (doubleSpinConfigEquiv d J (σ, σ))) *
                N k (doubleSpinConfigEquiv d J (τ, τ)) := by
        rw [CStarMatrix.mul_apply]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [CStarMatrix.star_apply]
      simp_rw [hterm]
      have hinner :
          (∑ σ : SpinConfig d J, ∑ τ : SpinConfig d J,
            ∑ k : SpinConfig (Sum.elim d d) (doublePairFinset J),
              star (N k (doubleSpinConfigEquiv d J (σ, σ))) *
                N k (doubleSpinConfigEquiv d J (τ, τ))) =
          ∑ σ : SpinConfig d J, ∑ k : SpinConfig (Sum.elim d d) (doublePairFinset J),
            ∑ τ : SpinConfig d J,
              star (N k (doubleSpinConfigEquiv d J (σ, σ))) *
                N k (doubleSpinConfigEquiv d J (τ, τ)) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      have hswap :
          (∑ σ : SpinConfig d J, ∑ k : SpinConfig (Sum.elim d d) (doublePairFinset J),
            ∑ τ : SpinConfig d J,
              star (N k (doubleSpinConfigEquiv d J (σ, σ))) *
                N k (doubleSpinConfigEquiv d J (τ, τ))) =
          ∑ k : SpinConfig (Sum.elim d d) (doublePairFinset J),
            ∑ σ : SpinConfig d J, ∑ τ : SpinConfig d J,
              star (N k (doubleSpinConfigEquiv d J (σ, σ))) *
                N k (doubleSpinConfigEquiv d J (τ, τ)) :=
        Finset.sum_comm
      rw [hinner, hswap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← star_sum]
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← hc]
      ring
    change 0 ≤ L (star N * N)
    dsimp [L]
    rw [hsum]
    exact Finset.sum_nonneg fun k _ ↦ star_mul_self_nonneg _

private lemma maxEntangledFinsetMap_apply {Γ : Type*} [DecidableEq Γ]
    (d : Γ → ℕ+) (J : Finset Γ)
    (M : CStarMatrix (SpinConfig (Sum.elim d d) (doublePairFinset J))
      (SpinConfig (Sum.elim d d) (doublePairFinset J)) ℂ) :
    maxEntangledFinsetMap d J M =
      (Fintype.card (SpinConfig d J) : ℂ)⁻¹ *
        ∑ σ : SpinConfig d J, ∑ τ : SpinConfig d J,
          M (doubleSpinConfigEquiv d J (σ, σ)) (doubleSpinConfigEquiv d J (τ, τ)) := by
  dsimp [maxEntangledFinsetMap]
  rfl

private lemma maxEntangledFinsetMap_one {Γ : Type*} [DecidableEq Γ]
    (d : Γ → ℕ+) (J : Finset Γ) :
    maxEntangledFinsetMap d J 1 = 1 := by
  rw [maxEntangledFinsetMap_apply]
  have hdiag :
      (∑ σ : SpinConfig d J, ∑ τ : SpinConfig d J,
        (1 : CStarMatrix (SpinConfig (Sum.elim d d) (doublePairFinset J))
          (SpinConfig (Sum.elim d d) (doublePairFinset J)) ℂ)
          (doubleSpinConfigEquiv d J (σ, σ)) (doubleSpinConfigEquiv d J (τ, τ))) =
      (Fintype.card (SpinConfig d J) : ℂ) := by
    have hrow (σ : SpinConfig d J) :
        (∑ τ : SpinConfig d J,
          (1 : CStarMatrix (SpinConfig (Sum.elim d d) (doublePairFinset J))
            (SpinConfig (Sum.elim d d) (doublePairFinset J)) ℂ)
            (doubleSpinConfigEquiv d J (σ, σ)) (doubleSpinConfigEquiv d J (τ, τ))) = 1 := by
      rw [Finset.sum_eq_single σ]
      · simp
      · intro τ _ hτσ
        rw [CStarMatrix.one_apply, ite_eq_right_iff]
        intro heq
        exact absurd (congrArg Prod.fst ((doubleSpinConfigEquiv d J).injective heq)).symm hτσ
      · intro hmem; exact absurd (Finset.mem_univ σ) hmem
    simp [hrow]
  rw [hdiag, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

private lemma maxEntangledFinsetMap_mul_kronecker {Γ : Type*} [DecidableEq Γ]
    (d : Γ → ℕ+) (J : Finset Γ)
    (A B : CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ) :
    maxEntangledFinsetMap d J
        (CStarMatrix.reindexₐ ℂ ℂ (doubleSpinConfigEquiv d J)
          (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm A ⊗ₖ CStarMatrix.ofMatrix.symm B))) =
      tracialState d (finsetEmbed d J (A * B.transpose)) := by
  rw [maxEntangledFinsetMap_apply, tracialState_finsetEmbed]
  congr 1

private lemma finsetEmbed_double_surjective {Γ : Type*} [DecidableEq Γ]
    (d : Γ → ℕ+) (J : Finset Γ) (z : QuasiLocalSiteAlgebra (Sum.elim d d))
    (hz : z ∈ localSubalgebra (Sum.elim d d) (doublePairFinset J : Set (Γ ⊕ Γ))) :
    ∃ M : CStarMatrix (SpinConfig (Sum.elim d d) (doublePairFinset J))
      (SpinConfig (Sum.elim d d) (doublePairFinset J)) ℂ,
      finsetEmbed (Sum.elim d d) (doublePairFinset J) M = z := by
  rw [localSubalgebra_finset] at hz
  exact hz

private noncomputable def doubleChoice {Γ : Type*} [DecidableEq Γ]
    (d : Γ → ℕ+) (J : Finset Γ) (z : QuasiLocalSiteAlgebra (Sum.elim d d))
    (hz : z ∈ localSubalgebra (Sum.elim d d) (doublePairFinset J : Set (Γ ⊕ Γ))) :
    CStarMatrix (SpinConfig (Sum.elim d d) (doublePairFinset J))
      (SpinConfig (Sum.elim d d) (doublePairFinset J)) ℂ :=
  (finsetEmbed_double_surjective d J z hz).choose

private lemma doubleChoice_eq {Γ : Type*} [DecidableEq Γ]
    (d : Γ → ℕ+) (J : Finset Γ) {z : QuasiLocalSiteAlgebra (Sum.elim d d)}
    (hz : z ∈ localSubalgebra (Sum.elim d d) (doublePairFinset J : Set (Γ ⊕ Γ)))
    {M : CStarMatrix (SpinConfig (Sum.elim d d) (doublePairFinset J))
      (SpinConfig (Sum.elim d d) (doublePairFinset J)) ℂ}
    (hM : finsetEmbed (Sum.elim d d) (doublePairFinset J) M = z) :
    doubleChoice d J z hz = M :=
  finsetEmbed_injective _ _
    ((finsetEmbed_double_surjective d J z hz).choose_spec.trans hM.symm)

private lemma cstarMatrix_sum_apply' {ι m n A : Type*} [AddCommMonoid A] (s : Finset ι)
    (f : ι → CStarMatrix m n A) (i : m) (j : n) :
    (∑ x ∈ s, f x) i j = ∑ x ∈ s, f x i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg (f a i j + ·) ih

private lemma finsetEmbed_double_span_eq {Γ : Type*} [DecidableEq Γ]
    (d : Γ → ℕ+) (J : Finset Γ) :
    Submodule.span ℂ
      {z : QuasiLocalSiteAlgebra (Sum.elim d d) |
        ∃ A B : CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ,
          z = sumInlEmbed d d (finsetEmbed d J A) * sumInrEmbed d d (finsetEmbed d J B)} =
      (localSubalgebra (Sum.elim d d) (doublePairFinset J : Set (Γ ⊕ Γ))).toSubmodule := by
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro z ⟨A, B, rfl⟩
    change sumInlEmbed d d (finsetEmbed d J A) * sumInrEmbed d d (finsetEmbed d J B) ∈
      localSubalgebra (Sum.elim d d) (doublePairFinset J : Set (Γ ⊕ Γ))
    rw [finsetEmbed_double_mul_kronecker, localSubalgebra_finset]
    exact ⟨_, rfl⟩
  · intro z hz
    rw [localSubalgebra_finset] at hz
    obtain ⟨M, rfl⟩ := hz
    let M₀ : CStarMatrix (SpinConfig d J × SpinConfig d J)
        (SpinConfig d J × SpinConfig d J) ℂ :=
      (CStarMatrix.reindexₐ ℂ ℂ (doubleSpinConfigEquiv d J)).symm M
    have hM₀ : M₀ = ∑ σ₁ : SpinConfig d J, ∑ σ₂ : SpinConfig d J,
        ∑ τ₁ : SpinConfig d J, ∑ τ₂ : SpinConfig d J,
          (M₀ (σ₁, τ₁) (σ₂, τ₂)) •
            CStarMatrix.ofMatrix
              ((Matrix.single σ₁ σ₂ (1 : ℂ)) ⊗ₖ (Matrix.single τ₁ τ₂ (1 : ℂ))) := by
      refine CStarMatrix.ext fun ⟨σ₁, τ₁⟩ ⟨σ₂, τ₂⟩ ↦ ?_
      simp only [cstarMatrix_sum_apply', CStarMatrix.smul_apply, CStarMatrix.ofMatrix_apply,
        Matrix.kroneckerMap_apply, Matrix.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single σ₁]
      · rw [Finset.sum_eq_single σ₂]
        · rw [Finset.sum_eq_single τ₁]
          · rw [Finset.sum_eq_single τ₂]
            · simp
            · intro b _ hb; simp [hb]
            · intro h; exact absurd (Finset.mem_univ τ₂) h
          · intro b _ hb
            exact Finset.sum_eq_zero fun τ₂ _ ↦ by simp [hb]
          · intro h; exact absurd (Finset.mem_univ τ₁) h
        · intro b _ hb
          exact Finset.sum_eq_zero fun τ₁ _ ↦ Finset.sum_eq_zero fun τ₂ _ ↦ by simp [hb]
        · intro h; exact absurd (Finset.mem_univ σ₂) h
      · intro b _ hb
        exact Finset.sum_eq_zero fun σ₂ _ ↦ Finset.sum_eq_zero fun τ₁ _ ↦
          Finset.sum_eq_zero fun τ₂ _ ↦ by simp [hb]
      · intro h; exact absurd (Finset.mem_univ σ₁) h
    have hM_eq : M = (CStarMatrix.reindexₐ ℂ ℂ (doubleSpinConfigEquiv d J)) M₀ :=
      (StarAlgEquiv.apply_symm_apply _ _).symm
    let φ := (finsetEmbed (Sum.elim d d) (doublePairFinset J)).comp
      (CStarMatrix.reindexₐ ℂ ℂ (doubleSpinConfigEquiv d J)).toStarAlgHom
    have hM_φ : finsetEmbed (Sum.elim d d) (doublePairFinset J) M = φ M₀ := by
      rw [hM_eq]; rfl
    change finsetEmbed (Sum.elim d d) (doublePairFinset J) M ∈ _
    rw [hM_φ, hM₀, map_sum]
    refine Submodule.sum_mem _ fun σ₁ _ ↦ ?_
    rw [map_sum]; refine Submodule.sum_mem _ fun σ₂ _ ↦ ?_
    rw [map_sum]; refine Submodule.sum_mem _ fun τ₁ _ ↦ ?_
    rw [map_sum]; refine Submodule.sum_mem _ fun τ₂ _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨CStarMatrix.ofMatrix (Matrix.single σ₁ σ₂ 1),
       CStarMatrix.ofMatrix (Matrix.single τ₁ τ₂ 1), ?_⟩)
    rw [finsetEmbed_double_mul_kronecker]
    rfl

private lemma maxEntangledFinsetMap_compat {Γ : Type*} [DecidableEq Γ]
    (d : Γ → ℕ+) {J₁ J₂ : Finset Γ} (hJ : J₁ ⊆ J₂)
    (M₁ : CStarMatrix (SpinConfig (Sum.elim d d) (doublePairFinset J₁))
      (SpinConfig (Sum.elim d d) (doublePairFinset J₁)) ℂ)
    (M₂ : CStarMatrix (SpinConfig (Sum.elim d d) (doublePairFinset J₂))
      (SpinConfig (Sum.elim d d) (doublePairFinset J₂)) ℂ)
    (hM : finsetEmbed (Sum.elim d d) (doublePairFinset J₁) M₁ =
      finsetEmbed (Sum.elim d d) (doublePairFinset J₂) M₂) :
    maxEntangledFinsetMap d J₁ M₁ = maxEntangledFinsetMap d J₂ M₂ := by
  let S : StarSubalgebra ℂ (QuasiLocalSiteAlgebra (Sum.elim d d)) :=
    localSubalgebra (Sum.elim d d) (doublePairFinset J₁ : Set (Γ ⊕ Γ))
  have hS : S.toSubmodule = Submodule.span ℂ
      {z : QuasiLocalSiteAlgebra (Sum.elim d d) |
        ∃ A B : CStarMatrix (SpinConfig d J₁) (SpinConfig d J₁) ℂ,
          z = sumInlEmbed d d (finsetEmbed d J₁ A) * sumInrEmbed d d (finsetEmbed d J₁ B)} :=
    (finsetEmbed_double_span_eq d J₁).symm
  let L₁ : S →ₗ[ℂ] ℂ :=
    { toFun := fun z ↦ maxEntangledFinsetMap d J₁ (doubleChoice d J₁ z.1 z.2)
      map_add' := fun z₁ z₂ ↦ by
        obtain ⟨N₁, hN₁⟩ := finsetEmbed_double_surjective d J₁ z₁.1 z₁.2
        obtain ⟨N₂, hN₂⟩ := finsetEmbed_double_surjective d J₁ z₂.1 z₂.2
        have hc₁ := doubleChoice_eq d J₁ z₁.2 hN₁
        have hc₂ := doubleChoice_eq d J₁ z₂.2 hN₂
        have hc₁₂ := doubleChoice_eq d J₁ (z₁ + z₂).2 (M := N₁ + N₂)
          (by change finsetEmbed _ _ (N₁ + N₂) = z₁.1 + z₂.1; rw [map_add, hN₁, hN₂])
        change maxEntangledFinsetMap d J₁ (doubleChoice d J₁ (z₁ + z₂).1 (z₁ + z₂).2) =
          maxEntangledFinsetMap d J₁ (doubleChoice d J₁ z₁.1 z₁.2) +
          maxEntangledFinsetMap d J₁ (doubleChoice d J₁ z₂.1 z₂.2)
        rw [hc₁, hc₂, hc₁₂, map_add]
      map_smul' := fun c z ↦ by
        obtain ⟨N, hN⟩ := finsetEmbed_double_surjective d J₁ z.1 z.2
        have hc := doubleChoice_eq d J₁ z.2 hN
        have hcz := doubleChoice_eq d J₁ (c • z).2 (M := c • N)
          (by change finsetEmbed _ _ (c • N) = c • z.1; rw [map_smul, hN])
        change maxEntangledFinsetMap d J₁ (doubleChoice d J₁ (c • z).1 (c • z).2) =
          (RingHom.id ℂ) c • maxEntangledFinsetMap d J₁ (doubleChoice d J₁ z.1 z.2)
        rw [hc, hcz, map_smul, RingHom.id_apply] }
  let hJ_sub : (doublePairFinset J₁ : Set (Γ ⊕ Γ)) ⊆ (doublePairFinset J₂ : Set (Γ ⊕ Γ)) :=
    Finset.coe_subset.mpr (Finset.disjSum_mono hJ hJ)
  let L₂ : S →ₗ[ℂ] ℂ :=
    { toFun := fun z ↦
        maxEntangledFinsetMap d J₂ (doubleChoice d J₂ z.1 (localSubalgebra_mono _ hJ_sub z.2))
      map_add' := fun z₁ z₂ ↦ by
        have hz₁ := localSubalgebra_mono _ hJ_sub z₁.2
        have hz₂ := localSubalgebra_mono _ hJ_sub z₂.2
        have hz₁₂ := localSubalgebra_mono _ hJ_sub (z₁ + z₂).2
        obtain ⟨N₁, hN₁⟩ := finsetEmbed_double_surjective d J₂ z₁.1 hz₁
        obtain ⟨N₂, hN₂⟩ := finsetEmbed_double_surjective d J₂ z₂.1 hz₂
        have hc₁ := doubleChoice_eq d J₂ hz₁ hN₁
        have hc₂ := doubleChoice_eq d J₂ hz₂ hN₂
        have hc₁₂ := doubleChoice_eq d J₂ hz₁₂ (M := N₁ + N₂)
          (by change finsetEmbed _ _ (N₁ + N₂) = z₁.1 + z₂.1; rw [map_add, hN₁, hN₂])
        change maxEntangledFinsetMap d J₂ (doubleChoice d J₂ (z₁ + z₂).1 hz₁₂) =
          maxEntangledFinsetMap d J₂ (doubleChoice d J₂ z₁.1 hz₁) +
          maxEntangledFinsetMap d J₂ (doubleChoice d J₂ z₂.1 hz₂)
        rw [hc₁, hc₂, hc₁₂, map_add]
      map_smul' := fun c z ↦ by
        have hz := localSubalgebra_mono _ hJ_sub z.2
        have hcz' := localSubalgebra_mono _ hJ_sub (c • z).2
        obtain ⟨N, hN⟩ := finsetEmbed_double_surjective d J₂ z.1 hz
        have hc := doubleChoice_eq d J₂ hz hN
        have hcz := doubleChoice_eq d J₂ hcz' (M := c • N)
          (by change finsetEmbed _ _ (c • N) = c • z.1; rw [map_smul, hN])
        change maxEntangledFinsetMap d J₂ (doubleChoice d J₂ (c • z).1 hcz') =
          (RingHom.id ℂ) c • maxEntangledFinsetMap d J₂ (doubleChoice d J₂ z.1 hz)
        rw [hc, hcz, map_smul, RingHom.id_apply] }
  have hEqL : L₁ = L₂ := by
    refine LinearMap.ext fun ⟨z, hz⟩ ↦ ?_
    have hz_span : z ∈ Submodule.span ℂ
        {w : QuasiLocalSiteAlgebra (Sum.elim d d) |
          ∃ A B : CStarMatrix (SpinConfig d J₁) (SpinConfig d J₁) ℂ,
            w = sumInlEmbed d d (finsetEmbed d J₁ A) * sumInrEmbed d d (finsetEmbed d J₁ B)} := by
      rw [← hS]; exact hz
    have mem_S_of_span {w : QuasiLocalSiteAlgebra (Sum.elim d d)}
        (hw : w ∈ Submodule.span ℂ
          {w : QuasiLocalSiteAlgebra (Sum.elim d d) |
            ∃ A B : CStarMatrix (SpinConfig d J₁) (SpinConfig d J₁) ℂ,
              w = sumInlEmbed d d (finsetEmbed d J₁ A) * sumInrEmbed d d (finsetEmbed d J₁ B)}) :
        w ∈ S := by
      change w ∈ S.toSubmodule; rwa [hS]
    refine Submodule.span_induction (p := fun w (hw : w ∈ Submodule.span ℂ _) ↦
      L₁ ⟨w, mem_S_of_span hw⟩ = L₂ ⟨w, mem_S_of_span hw⟩) ?_ ?_ ?_ ?_ hz_span
    · rintro _ ⟨A, B, rfl⟩
      have hw₁ :
          sumInlEmbed d d (finsetEmbed d J₁ A) * sumInrEmbed d d (finsetEmbed d J₁ B) ∈ S := by
        change sumInlEmbed d d (finsetEmbed d J₁ A) * sumInrEmbed d d (finsetEmbed d J₁ B) ∈
          localSubalgebra (Sum.elim d d) (doublePairFinset J₁ : Set (Γ ⊕ Γ))
        rw [finsetEmbed_double_mul_kronecker, localSubalgebra_finset]; exact ⟨_, rfl⟩
      have hw₂ := localSubalgebra_mono _ hJ_sub hw₁
      have hc₁ := doubleChoice_eq d J₁ hw₁ (finsetEmbed_double_mul_kronecker d J₁ A B).symm
      have hA₂ : finsetEmbed d J₁ A = finsetEmbed d J₂ (finsetMatrixTransition d hJ A) :=
        (finsetEmbed_finsetMatrixTransition d hJ A).symm
      have hB₂ : finsetEmbed d J₁ B = finsetEmbed d J₂ (finsetMatrixTransition d hJ B) :=
        (finsetEmbed_finsetMatrixTransition d hJ B).symm
      have hc₂ := doubleChoice_eq d J₂ hw₂
        (by rw [hA₂, hB₂, finsetEmbed_double_mul_kronecker])
      change maxEntangledFinsetMap d J₁ (doubleChoice d J₁ _ hw₁) =
        maxEntangledFinsetMap d J₂ (doubleChoice d J₂ _ hw₂)
      rw [hc₁, hc₂, maxEntangledFinsetMap_mul_kronecker, maxEntangledFinsetMap_mul_kronecker]
      have htrans_mul :
          finsetMatrixTransition d hJ A * (finsetMatrixTransition d hJ B).transpose =
            finsetMatrixTransition d hJ (A * B.transpose) := by
        rw [map_mul]
        congr 1
        refine CStarMatrix.ext fun σ τ ↦ ?_
        simp only [CStarMatrix.transpose_apply, finsetMatrixTransition_apply,
          splitSpinConfigEquiv_apply]
        by_cases heq : (fun j : ↥(J₂ \ J₁) ↦ τ ⟨j.1, Finset.sdiff_subset j.2⟩) =
            (fun j : ↥(J₂ \ J₁) ↦ σ ⟨j.1, Finset.sdiff_subset j.2⟩)
        · simp [heq]
        · simp [heq, Ne.symm heq]
      rw [htrans_mul, finsetEmbed_finsetMatrixTransition]
    · exact (map_zero L₁).trans (map_zero L₂).symm
    · intro x y hx hy ihx ihy
      have hx' : x ∈ S := mem_S_of_span hx
      have hy' : y ∈ S := mem_S_of_span hy
      exact (L₁.map_add ⟨x, hx'⟩ ⟨y, hy'⟩).trans (by rw [ihx, ihy, ← L₂.map_add]; rfl)
    · intro c x hx ihx
      have hx' : x ∈ S := mem_S_of_span hx
      exact (L₁.map_smul c ⟨x, hx'⟩).trans (by rw [ihx, ← L₂.map_smul]; rfl)
  have hz₁ : finsetEmbed (Sum.elim d d) (doublePairFinset J₁) M₁ ∈ S := by
    change finsetEmbed (Sum.elim d d) (doublePairFinset J₁) M₁ ∈
      localSubalgebra (Sum.elim d d) (doublePairFinset J₁ : Set (Γ ⊕ Γ))
    rw [localSubalgebra_finset]; exact ⟨M₁, rfl⟩
  have h1 := doubleChoice_eq d J₁ hz₁ rfl
  have hz₂ := localSubalgebra_mono _ hJ_sub hz₁
  have h2 := doubleChoice_eq d J₂ hz₂ hM.symm
  have happlied :=
    DFunLike.congr_fun hEqL ⟨finsetEmbed (Sum.elim d d) (doublePairFinset J₁) M₁, hz₁⟩
  change maxEntangledFinsetMap d J₁ (doubleChoice d J₁ _ hz₁) =
    maxEntangledFinsetMap d J₂ (doubleChoice d J₂ _ hz₂) at happlied
  rwa [h1, h2] at happlied

private lemma exists_doublePairFinset_of_strict {Γ : Type*} [DecidableEq Γ] (d : Γ → ℕ+)
    (z : StrictSpinAlgebra (Sum.elim d d)) :
    ∃ (J : Finset Γ) (M : CStarMatrix (SpinConfig (Sum.elim d d) (doublePairFinset J))
      (SpinConfig (Sum.elim d d) (doublePairFinset J)) ℂ),
      strictOfFinset (Sum.elim d d) (doublePairFinset J) M = z := by
  have hex : ∃ (K : Finset (Γ ⊕ Γ))
      (M₀ : CStarMatrix (SpinConfig (Sum.elim d d) K) (SpinConfig (Sum.elim d d) K) ℂ),
      strictOfFinset (Sum.elim d d) K M₀ = z :=
    strictSpinAlgebra_induction_on (Sum.elim d d)
      (C := fun w ↦ ∃ (K : Finset (Γ ⊕ Γ))
        (M₀ : CStarMatrix (SpinConfig (Sum.elim d d) K) (SpinConfig (Sum.elim d d) K) ℂ),
        strictOfFinset (Sum.elim d d) K M₀ = w) z fun K M₀ ↦ ⟨K, M₀, rfl⟩
  obtain ⟨K, M₀, hKM⟩ := hex
  subst hKM
  let J : Finset Γ := K.image (Sum.elim id id)
  have hKJ : K ⊆ doublePairFinset J := by
    intro p hp
    cases p with
    | inl i => exact Finset.inl_mem_disjSum.mpr (Finset.mem_image.mpr ⟨Sum.inl i, hp, rfl⟩)
    | inr j => exact Finset.inr_mem_disjSum.mpr (Finset.mem_image.mpr ⟨Sum.inr j, hp, rfl⟩)
  exact ⟨J, finsetMatrixTransition (Sum.elim d d) hKJ M₀,
    strictOfFinset_finsetMatrixTransition (Sum.elim d d) hKJ M₀⟩

private lemma maxEntangledFinsetMap_strictEq {Γ : Type*} [DecidableEq Γ] (d : Γ → ℕ+)
    (J₁ J₂ : Finset Γ)
    (M₁ : CStarMatrix (SpinConfig (Sum.elim d d) (doublePairFinset J₁))
      (SpinConfig (Sum.elim d d) (doublePairFinset J₁)) ℂ)
    (M₂ : CStarMatrix (SpinConfig (Sum.elim d d) (doublePairFinset J₂))
      (SpinConfig (Sum.elim d d) (doublePairFinset J₂)) ℂ)
    (h : strictOfFinset (Sum.elim d d) (doublePairFinset J₁) M₁ =
      strictOfFinset (Sum.elim d d) (doublePairFinset J₂) M₂) :
    maxEntangledFinsetMap d J₁ M₁ = maxEntangledFinsetMap d J₂ M₂ := by
  let h1 : doublePairFinset J₁ ⊆ doublePairFinset (J₁ ∪ J₂) :=
    Finset.disjSum_mono Finset.subset_union_left Finset.subset_union_left
  let h2 : doublePairFinset J₂ ⊆ doublePairFinset (J₁ ∪ J₂) :=
    Finset.disjSum_mono Finset.subset_union_right Finset.subset_union_right
  have hEq : finsetEmbed (Sum.elim d d) (doublePairFinset J₁) M₁ =
      finsetEmbed (Sum.elim d d) (doublePairFinset (J₁ ∪ J₂))
        (finsetMatrixTransition (Sum.elim d d) h1 M₁) :=
    (finsetEmbed_finsetMatrixTransition _ _ _).symm
  have hEq2 : finsetEmbed (Sum.elim d d) (doublePairFinset J₂) M₂ =
      finsetEmbed (Sum.elim d d) (doublePairFinset (J₁ ∪ J₂))
        (finsetMatrixTransition (Sum.elim d d) h1 M₁) := by
    rw [finsetEmbed_finsetMatrixTransition, finsetEmbed_apply, finsetEmbed_apply, h]
  exact (maxEntangledFinsetMap_compat d Finset.subset_union_left _ _ hEq).trans
    (maxEntangledFinsetMap_compat d Finset.subset_union_right _ _ hEq2).symm

private noncomputable def maxEntangledStrictFun {Γ : Type*} [DecidableEq Γ] (d : Γ → ℕ+) :
    StrictSpinAlgebra (Sum.elim d d) →ₗ[ℂ] ℂ where
  toFun z :=
    maxEntangledFinsetMap d (exists_doublePairFinset_of_strict d z).choose
      (exists_doublePairFinset_of_strict d z).choose_spec.choose
  map_add' x y := by
    obtain ⟨J₁, M₁, hM₁⟩ := exists_doublePairFinset_of_strict d x
    obtain ⟨J₂, M₂, hM₂⟩ := exists_doublePairFinset_of_strict d y
    let h1 : doublePairFinset J₁ ⊆ doublePairFinset (J₁ ∪ J₂) :=
      Finset.disjSum_mono Finset.subset_union_left Finset.subset_union_left
    let h2 : doublePairFinset J₂ ⊆ doublePairFinset (J₁ ∪ J₂) :=
      Finset.disjSum_mono Finset.subset_union_right Finset.subset_union_right
    let M₁' := finsetMatrixTransition (Sum.elim d d) h1 M₁
    let M₂' := finsetMatrixTransition (Sum.elim d d) h2 M₂
    have h1' := maxEntangledFinsetMap_strictEq d _ (J₁ ∪ J₂) _ M₁'
      ((exists_doublePairFinset_of_strict d x).choose_spec.choose_spec.trans
        (by rw [← hM₁, strictOfFinset_finsetMatrixTransition]))
    have h2' := maxEntangledFinsetMap_strictEq d _ (J₁ ∪ J₂) _ M₂'
      ((exists_doublePairFinset_of_strict d y).choose_spec.choose_spec.trans
        (by rw [← hM₂, strictOfFinset_finsetMatrixTransition]))
    have h12' := maxEntangledFinsetMap_strictEq d _ (J₁ ∪ J₂) _ (M₁' + M₂')
      ((exists_doublePairFinset_of_strict d (x + y)).choose_spec.choose_spec.trans
        (by rw [← hM₁, ← hM₂, ← strictOfFinset_finsetMatrixTransition (Sum.elim d d) h1 M₁,
          ← strictOfFinset_finsetMatrixTransition (Sum.elim d d) h2 M₂, ← map_add]))
    exact h12'.trans ((map_add (maxEntangledFinsetMap d (J₁ ∪ J₂)) M₁' M₂').trans
      (congrArg₂ (· + ·) h1'.symm h2'.symm))
  map_smul' c x := by
    obtain ⟨J, M, hM⟩ := exists_doublePairFinset_of_strict d x
    have h1 := maxEntangledFinsetMap_strictEq d _ J _ M
      ((exists_doublePairFinset_of_strict d x).choose_spec.choose_spec.trans hM.symm)
    have h2 := maxEntangledFinsetMap_strictEq d _ J _ (c • M)
      ((exists_doublePairFinset_of_strict d (c • x)).choose_spec.choose_spec.trans
        (by rw [← hM, map_smul]))
    exact h2.trans ((map_smul (maxEntangledFinsetMap d J) c M).trans
      (congrArg (c • ·) h1.symm))

private lemma maxEntangledStrictFun_strictOfFinset {Γ : Type*} [DecidableEq Γ]
    (d : Γ → ℕ+) (J : Finset Γ)
    (M : CStarMatrix (SpinConfig (Sum.elim d d) (doublePairFinset J))
      (SpinConfig (Sum.elim d d) (doublePairFinset J)) ℂ) :
    maxEntangledStrictFun d (strictOfFinset (Sum.elim d d) (doublePairFinset J) M) =
      maxEntangledFinsetMap d J M :=
  maxEntangledFinsetMap_strictEq d _ J _ M
    (exists_doublePairFinset_of_strict d _).choose_spec.choose_spec

private lemma maxEntangledStrictFun_norm_le {Γ : Type*} [DecidableEq Γ] (d : Γ → ℕ+)
    (z : StrictSpinAlgebra (Sum.elim d d)) :
    ‖maxEntangledStrictFun d z‖ ≤ 4 * ‖(strictEmbed (Sum.elim d d)).toAlgHom.toLinearMap z‖ := by
  obtain ⟨J, M, rfl⟩ := exists_doublePairFinset_of_strict d z
  rw [maxEntangledStrictFun_strictOfFinset]
  have hnorm : ‖(strictEmbed (Sum.elim d d)).toAlgHom.toLinearMap
      (strictOfFinset (Sum.elim d d) (doublePairFinset J) M)‖ =
      ‖finsetEmbed (Sum.elim d d) (doublePairFinset J) M‖ := by
    rw [finsetEmbed_apply]; rfl
  rw [hnorm, norm_finsetEmbed]
  obtain ⟨y, hy_nonneg, hy_norm, hy⟩ := CStarAlgebra.exists_sum_four_nonneg M
  calc ‖maxEntangledFinsetMap d J M‖
    _ = ‖∑ i : Fin 4, (Complex.I ^ (i : ℕ)) * maxEntangledFinsetMap d J (y i)‖ := by
      conv_lhs => rw [hy]; simp only [map_sum, map_smul, smul_eq_mul]
    _ ≤ ∑ i : Fin 4, ‖(Complex.I ^ (i : ℕ)) * maxEntangledFinsetMap d J (y i)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : Fin 4, ‖M‖ := Finset.sum_le_sum fun i _ ↦ by
      rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
      have hpos := PositiveLinearMap.norm_apply_le_of_nonneg (maxEntangledFinsetMap d J)
        (y i) (hy_nonneg i)
      rw [maxEntangledFinsetMap_one, norm_one, one_mul] at hpos
      exact hpos.trans (hy_norm i)
    _ = 4 * ‖M‖ := by simp

/-- Canonical maximally entangled positive linear functional on
`QuasiLocalSiteAlgebra (Sum.elim d d)`, characterized on product elements by
`maxEntangledMap d (sumInlEmbed d d x * sumInrEmbed d d y) =
tracialState d (x * quasiLocalTranspose d y)`. -/
def maxEntangledMap {Γ : Type*} (d : Γ → ℕ+) :
    QuasiLocalSiteAlgebra (Sum.elim d d) →ₚ[ℂ] ℂ :=
  let _ := Classical.decEq Γ
  let f := (maxEntangledStrictFun d).extendOfNorm
    (strictEmbed (Sum.elim d d)).toAlgHom.toLinearMap
  PositiveLinearMap.mk₀ f.toLinearMap fun x hx ↦ by
    obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
    refine quasiLocalSiteAlgebra_induction_on (Sum.elim d d) (C := fun u ↦ 0 ≤ f (star u * u)) y
      (isClosed_le continuous_const (f.continuous.comp (continuous_star.mul continuous_id)))
      fun z ↦ ?_
    obtain ⟨J, M, rfl⟩ := exists_doublePairFinset_of_strict d z
    have hmul :
        star (strictEmbed (Sum.elim d d)
            (strictOfFinset (Sum.elim d d) (doublePairFinset J) M)) *
          strictEmbed (Sum.elim d d) (strictOfFinset (Sum.elim d d) (doublePairFinset J) M) =
        (strictEmbed (Sum.elim d d)).toAlgHom.toLinearMap
          (strictOfFinset (Sum.elim d d) (doublePairFinset J) (star M * M)) := by
      rw [← finsetEmbed_apply, ← map_star, ← map_mul, finsetEmbed_apply]; rfl
    change 0 ≤ f (star (strictEmbed (Sum.elim d d)
        (strictOfFinset (Sum.elim d d) (doublePairFinset J) M)) *
      strictEmbed (Sum.elim d d) (strictOfFinset (Sum.elim d d) (doublePairFinset J) M))
    rw [hmul, LinearMap.extendOfNorm_eq (denseRange_strictEmbed (Sum.elim d d))
      ⟨4, maxEntangledStrictFun_norm_le d⟩, maxEntangledStrictFun_strictOfFinset]
    exact map_nonneg (maxEntangledFinsetMap d J) (star_mul_self_nonneg M)

private lemma maxEntangledMap_strictEmbed {Γ : Type*} (d : Γ → ℕ+)
    (z : StrictSpinAlgebra (Sum.elim d d)) :
    maxEntangledMap d (strictEmbed (Sum.elim d d) z) =
      let _ := Classical.decEq Γ
      maxEntangledStrictFun d z := by
  let _ := Classical.decEq Γ
  change ((maxEntangledStrictFun d).extendOfNorm
    (strictEmbed (Sum.elim d d)).toAlgHom.toLinearMap)
    ((strictEmbed (Sum.elim d d)).toAlgHom.toLinearMap z) = _
  exact LinearMap.extendOfNorm_eq (denseRange_strictEmbed (Sum.elim d d))
    ⟨4, maxEntangledStrictFun_norm_le d⟩ z

private lemma maxEntangledMap_finsetEmbed {Γ : Type*} [inst : DecidableEq Γ] (d : Γ → ℕ+)
    (J : Finset Γ)
    (M : CStarMatrix (SpinConfig (Sum.elim d d) (doublePairFinset J))
      (SpinConfig (Sum.elim d d) (doublePairFinset J)) ℂ) :
    maxEntangledMap d (finsetEmbed (Sum.elim d d) (doublePairFinset J) M) =
      maxEntangledFinsetMap d J M := by
  rw [finsetEmbed_apply, maxEntangledMap_strictEmbed]
  revert M
  have hdec : inst = Classical.decEq Γ := Subsingleton.elim _ _
  cases hdec
  intro M
  let _ := Classical.decEq Γ
  exact maxEntangledStrictFun_strictOfFinset d J M

/-- `CStarAlgebra.maxEntangledMap` is normalized: `maxEntangledMap d 1 = 1`. -/
@[simp]
theorem maxEntangledMap_one {Γ : Type*} (d : Γ → ℕ+) :
    maxEntangledMap d 1 = 1 := by
  let _ := Classical.decEq Γ
  rw [← map_one (finsetEmbed (Sum.elim d d) (doublePairFinset (∅ : Finset Γ))),
    maxEntangledMap_finsetEmbed, maxEntangledFinsetMap_one]

/-- Key product formula for the maximally entangled functional:
`maxEntangledMap d (sumInlEmbed d d x * sumInrEmbed d d y) =
tracialState d (x * quasiLocalTranspose d y)`. -/
@[simp]
theorem maxEntangledMap_sumInlEmbed_mul_sumInrEmbed {Γ : Type*} (d : Γ → ℕ+)
    (x y : QuasiLocalSiteAlgebra d) :
    maxEntangledMap d (sumInlEmbed d d x * sumInrEmbed d d y) =
      tracialState d (x * quasiLocalTranspose d y) := by
  classical
  have hcont_left : Continuous (fun a : QuasiLocalSiteAlgebra d ↦
      maxEntangledMap d (sumInlEmbed d d a * sumInrEmbed d d y)) :=
    (map_continuous (maxEntangledMap d)).comp
      ((map_continuous (sumInlEmbed d d)).mul continuous_const)
  have hcont_right : Continuous (fun a : QuasiLocalSiteAlgebra d ↦
      tracialState d (a * quasiLocalTranspose d y)) :=
    (map_continuous (tracialState d)).comp (continuous_id.mul continuous_const)
  refine quasiLocalSiteAlgebra_induction_on d
    (C := fun a ↦ maxEntangledMap d (sumInlEmbed d d a * sumInrEmbed d d y) =
      tracialState d (a * quasiLocalTranspose d y)) x
    (isClosed_eq hcont_left hcont_right) fun z₁ ↦ ?_
  have hcont_trans : Continuous (quasiLocalTranspose d) :=
    AddMonoidHomClass.continuous_of_bound (quasiLocalTranspose d).toLinearMap 1 fun b ↦
      (one_mul ‖b‖).symm ▸ (norm_quasiLocalTranspose d b).le
  refine quasiLocalSiteAlgebra_induction_on d
    (C := fun b ↦ maxEntangledMap d (sumInlEmbed d d (strictEmbed d z₁) * sumInrEmbed d d b) =
      tracialState d (strictEmbed d z₁ * quasiLocalTranspose d b)) y
    (isClosed_eq
      ((map_continuous (maxEntangledMap d)).comp
        (continuous_const.mul (map_continuous (sumInrEmbed d d))))
      ((map_continuous (tracialState d)).comp
        (continuous_const.mul hcont_trans))) fun z₂ ↦ ?_
  have hex₁ : ∃ (J₁ : Finset Γ)
      (A₁ : CStarMatrix (SpinConfig d J₁) (SpinConfig d J₁) ℂ),
      strictOfFinset d J₁ A₁ = z₁ :=
    strictSpinAlgebra_induction_on d
      (C := fun w ↦ ∃ (J₁ : Finset Γ)
        (A₁ : CStarMatrix (SpinConfig d J₁) (SpinConfig d J₁) ℂ),
        strictOfFinset d J₁ A₁ = w) z₁ fun K M ↦ ⟨K, M, rfl⟩
  have hex₂ : ∃ (J₂ : Finset Γ)
      (B₂ : CStarMatrix (SpinConfig d J₂) (SpinConfig d J₂) ℂ),
      strictOfFinset d J₂ B₂ = z₂ :=
    strictSpinAlgebra_induction_on d
      (C := fun w ↦ ∃ (J₂ : Finset Γ)
        (B₂ : CStarMatrix (SpinConfig d J₂) (SpinConfig d J₂) ℂ),
        strictOfFinset d J₂ B₂ = w) z₂ fun K M ↦ ⟨K, M, rfl⟩
  obtain ⟨J₁, A₁, hA₁⟩ := hex₁
  obtain ⟨J₂, B₂, hB₂⟩ := hex₂
  subst hA₁; subst hB₂
  let J : Finset Γ := J₁ ∪ J₂
  let A := finsetMatrixTransition d (Finset.subset_union_left : J₁ ⊆ J) A₁
  let B := finsetMatrixTransition d (Finset.subset_union_right : J₂ ⊆ J) B₂
  have hA : strictEmbed d (strictOfFinset d J₁ A₁) = finsetEmbed d J A := by
    rw [← finsetEmbed_apply, finsetEmbed_finsetMatrixTransition]
  have hB : strictEmbed d (strictOfFinset d J₂ B₂) = finsetEmbed d J B := by
    rw [← finsetEmbed_apply, finsetEmbed_finsetMatrixTransition]
  rw [hA, hB, finsetEmbed_double_mul_kronecker, maxEntangledMap_finsetEmbed,
    maxEntangledFinsetMap_mul_kronecker, quasiLocalTranspose_finsetEmbed, ← map_mul]

/-- Unfolding characterization of `CStarAlgebra.maxEntangledMap` on tensor-product elements. -/
theorem maxEntangledMap_def {Γ : Type*} (d : Γ → ℕ+) (x y : QuasiLocalSiteAlgebra d) :
    maxEntangledMap d (sumInlEmbed d d x * sumInrEmbed d d y) =
      tracialState d (x * quasiLocalTranspose d y) :=
  maxEntangledMap_sumInlEmbed_mul_sumInrEmbed d x y

/-- The Choi positive linear functional of an automorphism
`α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d`, defined on
`QuasiLocalSiteAlgebra (Sum.elim d d)` as `maxEntangledMap d ∘ (α ⊗ id)`. -/
def choiMap {Γ : Type*} (d : Γ → ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) :
    QuasiLocalSiteAlgebra (Sum.elim d d) →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    ((maxEntangledMap d).toLinearMap.comp
      (sumAut d d α (StarAlgEquiv.refl ℂ _)).toStarAlgHom.toAlgHom.toLinearMap)
    fun x hx ↦ by
      obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
      change 0 ≤ maxEntangledMap d (sumAut d d α (StarAlgEquiv.refl ℂ _) (star y * y))
      rw [map_mul, map_star]
      exact map_nonneg (maxEntangledMap d) (star_mul_self_nonneg _)

/-- Definitional unfolding of `CStarAlgebra.choiMap`. -/
theorem choiMap_def {Γ : Type*} (d : Γ → ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) :
    choiMap d α =
      PositiveLinearMap.mk₀
        ((maxEntangledMap d).toLinearMap.comp
          (sumAut d d α (StarAlgEquiv.refl ℂ _)).toStarAlgHom.toAlgHom.toLinearMap)
        (fun x hx ↦ by
          obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
          change 0 ≤ maxEntangledMap d (sumAut d d α (StarAlgEquiv.refl ℂ _) (star y * y))
          rw [map_mul, map_star]
          exact map_nonneg (maxEntangledMap d) (star_mul_self_nonneg _)) := (rfl)

/-- Pointwise evaluation of `CStarAlgebra.choiMap`. -/
@[simp]
theorem choiMap_apply {Γ : Type*} (d : Γ → ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d)
    (z : QuasiLocalSiteAlgebra (Sum.elim d d)) :
    choiMap d α z =
      maxEntangledMap d (sumAut d d α (StarAlgEquiv.refl ℂ _) z) := by
  dsimp [choiMap]; rfl

/-- `CStarAlgebra.choiMap` is normalized: `choiMap d α 1 = 1`. -/
theorem choiMap_one {Γ : Type*} (d : Γ → ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) :
    choiMap d α 1 = 1 := by
  rw [choiMap_apply, map_one, maxEntangledMap_one]

/-- Evaluation of `CStarAlgebra.choiMap` on product elements
`sumInlEmbed d d x * sumInrEmbed d d y`. -/
theorem choiMap_sumInlEmbed_mul_sumInrEmbed {Γ : Type*} (d : Γ → ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d)
    (x y : QuasiLocalSiteAlgebra d) :
    choiMap d α (sumInlEmbed d d x * sumInrEmbed d d y) =
      tracialState d (α x * quasiLocalTranspose d y) := by
  rw [choiMap_apply, map_mul, sumAut_sumInlEmbed, sumAut_sumInrEmbed]
  exact maxEntangledMap_sumInlEmbed_mul_sumInrEmbed d (α x) y

end MaximallyEntangledAndChoi

section NonVacuity

/-- Unconditional non-vacuity witness on a 1D qubit chain: the Choi functional of
`spinShiftEquiv 2 1` is normalized and evaluates to `2⁻¹` on
`sumInlEmbed (siteEmbed 1 p₀) * sumInrEmbed (siteEmbed 0 p₀)`
for the rank-1 diagonal projector `p₀ = diag(1, 0)`. -/
theorem nonVacuity_choiMap_spinShiftEquiv :
    let d : ℤ → ℕ+ := fun _ ↦ (2 : ℕ+)
    let α := spinShiftEquiv 2 1
    let p₀ : LocalSpinMat d 0 := CStarMatrix.ofMatrix (Matrix.diagonal ![(1 : ℂ), 0])
    choiMap d α 1 = 1 ∧
      choiMap d α (sumInlEmbed d d (siteEmbed d 1 p₀) * sumInrEmbed d d (siteEmbed d 0 p₀)) =
        (2 : ℂ)⁻¹ := by
  intro d α p₀
  refine ⟨choiMap_one d α, ?_⟩
  rw [choiMap_sumInlEmbed_mul_sumInrEmbed, spinShiftEquiv_siteEmbed,
    show (1 : ℤ) - 1 = 0 by norm_num]
  let hi0 : (0 : ℤ) ∈ ({0} : Finset ℤ) := Finset.mem_singleton_self 0
  let e₀ : Fin (d 0) ≃ SpinConfig d ({0} : Finset ℤ) :=
    { toFun := fun k j ↦
        Fin.cast (congrArg (fun m ↦ (d m : ℕ)) (Finset.mem_singleton.mp j.2).symm) k
      invFun := fun σ ↦ σ ⟨0, hi0⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun σ ↦ funext fun j ↦ by
        have hj : j = ⟨0, hi0⟩ := Subtype.ext (Finset.mem_singleton.mp j.2)
        subst hj; rfl }
  let M₀ := CStarMatrix.reindexₐ ℂ ℂ e₀ p₀
  have hsite : siteEmbed d 0 p₀ = finsetEmbed d ({0} : Finset ℤ) M₀ := by
    have hsingle : finsetMatrixEquiv d ({0} : Finset ℤ) (PiTensorProduct.singleAlgHom ⟨0, hi0⟩ p₀) =
        M₀ := by
      refine CStarMatrix.ext fun σ τ ↦ ?_
      rw [PiTensorProduct.singleAlgHom_apply, finsetMatrixEquiv_def]
      let _ : Unique ↥({0} : Finset ℤ) :=
        ⟨⟨0, hi0⟩, fun j ↦ Subtype.ext (Finset.mem_singleton.mp j.2)⟩
      rw [Fintype.prod_unique]
      have hd' : (default : ↥({0} : Finset ℤ)) = ⟨0, hi0⟩ := Subsingleton.elim _ _
      rw [hd']
      change (MonoidHom.mulSingle (fun i : ↥({0} : Finset ℤ) ↦ LocalSpinMat d i.1) ⟨0, hi0⟩ p₀
        ⟨0, hi0⟩) (σ ⟨0, hi0⟩) (τ ⟨0, hi0⟩) = p₀ (e₀.symm σ) (e₀.symm τ)
      simp only [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]; rfl
    rw [← hsingle, siteEmbed_apply, finsetEmbed_apply, strictOfFinset_finsetMatrixEquiv,
      strictSingle_apply, PaperLib.InfiniteTensorAlgebra.ofFinset_singleAlgHom]
  have htrans : M₀.transpose = M₀ := by
    refine CStarMatrix.ext fun σ τ ↦ ?_
    change p₀ (e₀.symm τ) (e₀.symm σ) = p₀ (e₀.symm σ) (e₀.symm τ)
    rcases eq_or_ne (e₀.symm σ) (e₀.symm τ) with h | h
    · rw [h]
    · let i : Fin 2 := e₀.symm σ
      let j : Fin 2 := e₀.symm τ
      have hij : i ≠ j := h
      change Matrix.diagonal ![(1 : ℂ), 0] j i = Matrix.diagonal ![(1 : ℂ), 0] i j
      rw [Matrix.diagonal_apply_ne _ hij.symm, Matrix.diagonal_apply_ne _ hij]
  have hidem : M₀ * M₀ = M₀ := by
    rw [← map_mul (CStarMatrix.reindexₐ ℂ ℂ e₀)]
    congr 1
    let q₀ : CStarMatrix (Fin 2) (Fin 2) ℂ :=
      CStarMatrix.ofMatrix (Matrix.diagonal ![(1 : ℂ), 0])
    change q₀ * q₀ = q₀
    refine CStarMatrix.ext fun i j ↦ ?_
    have hi2 : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    have hj2 : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl
    · change ∑ k : Fin 2, q₀ 0 k * q₀ k 0 = q₀ 0 0
      rw [Fin.sum_univ_two]; change (1 : ℂ) * 1 + 0 * 0 = 1; norm_num
    · change ∑ k : Fin 2, q₀ 0 k * q₀ k 1 = q₀ 0 1
      rw [Fin.sum_univ_two]; change (1 : ℂ) * 0 + 0 * 0 = 0; norm_num
    · change ∑ k : Fin 2, q₀ 1 k * q₀ k 0 = q₀ 1 0
      rw [Fin.sum_univ_two]; change (0 : ℂ) * 1 + 0 * 0 = 0; norm_num
    · change ∑ k : Fin 2, q₀ 1 k * q₀ k 1 = q₀ 1 1
      rw [Fin.sum_univ_two]; change (0 : ℂ) * 0 + 0 * 0 = 0; norm_num
  rw [hsite, quasiLocalTranspose_finsetEmbed, ← map_mul, htrans, hidem, tracialState_finsetEmbed]
  have hcard : Fintype.card (SpinConfig d ({0} : Finset ℤ)) = 2 := by
    rw [← Fintype.card_congr e₀, Fintype.card_fin]; rfl
  have htr : (CStarMatrix.ofMatrix.symm M₀).trace = 1 := by
    change ∑ σ : SpinConfig d ({0} : Finset ℤ), M₀ σ σ = 1
    have hre : ∀ σ : SpinConfig d ({0} : Finset ℤ), M₀ σ σ = p₀ (e₀.symm σ) (e₀.symm σ) :=
      fun _ ↦ rfl
    simp_rw [hre]
    rw [Fintype.sum_equiv e₀.symm _ (fun k : Fin (d 0) ↦ p₀ k k) (fun _ ↦ rfl)]
    let q₀ : CStarMatrix (Fin 2) (Fin 2) ℂ := p₀
    change ∑ k : Fin 2, q₀ k k = 1
    rw [Fin.sum_univ_two]
    change (1 : ℂ) + 0 = 1; ring
  rw [hcard, htr, mul_one]; norm_num

end NonVacuity

end CStarAlgebra
