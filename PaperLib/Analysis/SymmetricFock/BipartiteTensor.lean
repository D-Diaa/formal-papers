/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import PaperLib.Analysis.SymmetricFock.SiteOperators

/-!
# Bipartite Tensor Factorization of Multi-Mode Symmetric Fock Space

Canonical unitary equivalence `SymmetricFock.bipartiteFockEquiv l r` identifying
`SymFock (EuclideanSpace ℂ (Fin (l + r)))` with the completed Hilbert tensor product
`HilbertTensor ℂ (SymFock (EuclideanSpace ℂ (Fin l))) (SymFock (EuclideanSpace ℂ (Fin r)))`,
sending multi-mode Fock occupation basis vectors to tensor products of left- and right-region
occupation basis vectors, together with unitary conjugation of product-weight diagonal operators,
single-site occupation projections, and multi-site cutoff projections.

## Main declarations

* `SymmetricFock.finAddFunEquiv`, `SymmetricFock.lpAddEquiv`,
  `SymmetricFock.bipartiteTensorBasis`
* `SymmetricFock.bipartiteFockEquiv`, `SymmetricFock.bipartiteFockEquiv_fockOccupationBasis`,
  `SymmetricFock.bipartiteFockEquiv_symm_tmul_fockOccupationBasis`,
  `SymmetricFock.bipartiteFockEquiv_vacuum`
* `SymmetricFock.bipartiteFockEquiv_conj_fockDiagOp`,
  `SymmetricFock.bipartiteFockEquiv_conj_siteOccLeProj_castAdd`,
  `SymmetricFock.bipartiteFockEquiv_conj_siteOccLeProj_natAdd`,
  `SymmetricFock.bipartiteFockEquiv_conj_multiSiteCutoffProj`
-/

@[expose] public section

noncomputable section

open Complex Filter Set Submodule ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate ENNReal InnerProductSpace lp Topology

namespace SymmetricFock

open PaperLib.SymmetricFock

/-! ### 1. Bipartite Occupation Basis and Unitary Equivalence -/

section BipartiteEquiv

/-- Equivalence splitting occupation multi-indices on `Fin (l + r)` into left (`Fin l`) and right
(`Fin r`) components. -/
def finAddFunEquiv (l r : ℕ) : (Fin (l + r) → ℕ) ≃ (Fin l → ℕ) × (Fin r → ℕ) where
  toFun m := (m ∘ Fin.castAdd r, m ∘ Fin.natAdd l)
  invFun p := Fin.addCases p.1 p.2
  left_inv m := funext (Fin.addCases_castAdd_natAdd m)
  right_inv p := Prod.ext (funext fun i ↦ by simp) (funext fun j ↦ by simp)

theorem finAddFunEquiv_def (l r : ℕ) :
    finAddFunEquiv l r =
      { toFun := fun m ↦ (m ∘ Fin.castAdd r, m ∘ Fin.natAdd l)
        invFun := fun p ↦ Fin.addCases p.1 p.2
        left_inv := fun m ↦ funext (Fin.addCases_castAdd_natAdd m)
        right_inv := fun p ↦ Prod.ext (funext fun i ↦ by simp) (funext fun j ↦ by simp) } :=
  rfl

@[simp] theorem finAddFunEquiv_apply (l r : ℕ) (m : Fin (l + r) → ℕ) :
    finAddFunEquiv l r m = (m ∘ Fin.castAdd r, m ∘ Fin.natAdd l) := rfl

@[simp] theorem finAddFunEquiv_symm_apply (l r : ℕ) (p : (Fin l → ℕ) × (Fin r → ℕ)) :
    (finAddFunEquiv l r).symm p = Fin.addCases p.1 p.2 := rfl

/-- Square-summability preservation under reindexing of `lp` by an equivalence. -/
theorem memℓp_comp_equiv {α β : Type*} (e : α ≃ β) (f : lp (fun _ : α ↦ ℂ) 2) :
    Memℓp (fun b : β ↦ f (e.symm b)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  exact e.symm.summable_iff.mpr
    ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp f.2)

/-- Norm preservation under reindexing of `lp` by an equivalence. -/
theorem norm_lp_comp_equiv {α β : Type*} (e : α ≃ β) (f : lp (fun _ : α ↦ ℂ) 2) :
    ‖(⟨fun b : β ↦ f (e.symm b), memℓp_comp_equiv e f⟩ : lp (fun _ : β ↦ ℂ) 2)‖ = ‖f‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Real.rpow_two, ← Real.rpow_two,
    show (2 : ℝ) = (2 : ℝ≥0∞).toReal by norm_num,
    lp.norm_rpow_eq_tsum (by norm_num), lp.norm_rpow_eq_tsum (by norm_num)]
  exact e.symm.tsum_eq (fun a ↦ ‖f a‖ ^ (2 : ℝ≥0∞).toReal)

/-- Canonical $\ell^2$ reindexing equivalence induced by `SymmetricFock.finAddFunEquiv l r`. -/
def lpAddEquiv (l r : ℕ) :
    lp (fun _ : (Fin (l + r) → ℕ) ↦ ℂ) 2 ≃ₗᵢ[ℂ]
      lp (fun _ : (Fin l → ℕ) × (Fin r → ℕ) ↦ ℂ) 2 where
  toFun f := ⟨fun p ↦ f ((finAddFunEquiv l r).symm p),
    memℓp_comp_equiv (finAddFunEquiv l r) f⟩
  invFun g := ⟨fun m ↦ g (finAddFunEquiv l r m),
    memℓp_comp_equiv (finAddFunEquiv l r).symm g⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := lp.ext (funext fun m ↦ by
    change f (Fin.addCases (m ∘ Fin.castAdd r) (m ∘ Fin.natAdd l)) = f m
    rw [show Fin.addCases (m ∘ Fin.castAdd r) (m ∘ Fin.natAdd l) = m from
      funext (Fin.addCases_castAdd_natAdd m)])
  right_inv g := lp.ext (funext fun p ↦ by
    change g (Fin.addCases p.1 p.2 ∘ Fin.castAdd r, Fin.addCases p.1 p.2 ∘ Fin.natAdd l) = g p
    rw [show (Fin.addCases p.1 p.2 ∘ Fin.castAdd r) = p.1 from funext fun i ↦ by simp,
      show (Fin.addCases p.1 p.2 ∘ Fin.natAdd l) = p.2 from funext fun j ↦ by simp])
  norm_map' f := norm_lp_comp_equiv (finAddFunEquiv l r) f

theorem lpAddEquiv_def (l r : ℕ) (f : lp (fun _ : (Fin (l + r) → ℕ) ↦ ℂ) 2) :
    lpAddEquiv l r f =
      ⟨fun p ↦ f ((finAddFunEquiv l r).symm p), memℓp_comp_equiv (finAddFunEquiv l r) f⟩ :=
  rfl

@[simp] theorem lpAddEquiv_apply (l r : ℕ) (f : lp (fun _ : (Fin (l + r) → ℕ) ↦ ℂ) 2)
    (p : (Fin l → ℕ) × (Fin r → ℕ)) :
    lpAddEquiv l r f p = f (Fin.addCases p.1 p.2) := rfl

@[simp] theorem lpAddEquiv_symm_apply (l r : ℕ)
    (g : lp (fun _ : (Fin l → ℕ) × (Fin r → ℕ) ↦ ℂ) 2) (m : Fin (l + r) → ℕ) :
    (lpAddEquiv l r).symm g m = g (m ∘ Fin.castAdd r, m ∘ Fin.natAdd l) := rfl

@[simp] theorem lpAddEquiv_single (l r : ℕ) (m : Fin (l + r) → ℕ) :
    lpAddEquiv l r (lp.single 2 m (1 : ℂ)) = lp.single 2 (finAddFunEquiv l r m) (1 : ℂ) := by
  classical
  refine lp.ext (funext fun p ↦ ?_)
  simp only [lpAddEquiv_apply, lp.coeFn_single, Pi.single_apply, finAddFunEquiv_apply]
  rcases eq_or_ne p (m ∘ Fin.castAdd r, m ∘ Fin.natAdd l) with rfl | hne
  · rw [show Fin.addCases (m ∘ Fin.castAdd r) (m ∘ Fin.natAdd l) = m from
      funext (Fin.addCases_castAdd_natAdd m)]
    simp
  · have hne' : Fin.addCases p.1 p.2 ≠ m := fun heq ↦ hne <| by
      subst heq
      exact Prod.ext (funext fun i ↦ by simp) (funext fun j ↦ by simp)
    simp [hne, hne']

/-- Orthonormality of pure tensor occupation basis vectors in `HilbertTensor`. -/
theorem orthonormal_bipartiteTensor (l r : ℕ) :
    Orthonormal ℂ (fun p : (Fin l → ℕ) × (Fin r → ℕ) ↦
      HilbertTensor.tmul ℂ (fockOccupationBasis l p.1) (fockOccupationBasis r p.2)) := by
  rw [orthonormal_iff_ite]
  intro p₁ p₂
  rw [HilbertTensor.inner_tmul,
    (orthonormal_iff_ite.mp (fockOccupationBasis l).orthonormal) p₁.1 p₂.1,
    (orthonormal_iff_ite.mp (fockOccupationBasis r).orthonormal) p₁.2 p₂.2]
  rcases eq_or_ne p₁ p₂ with rfl | hne
  · simp
  · by_cases h1 : p₁.1 = p₂.1
    · have h2 : p₁.2 ≠ p₂.2 := fun h ↦ hne (Prod.ext h1 h)
      simp [h1, h2, hne]
    · simp [h1, hne]

/-- Density of the span of pure tensor occupation basis vectors in `HilbertTensor`. -/
theorem topologicalClosure_span_bipartiteTensor (l r : ℕ) :
    ⊤ ≤ (Submodule.span ℂ (Set.range (fun p : (Fin l → ℕ) × (Fin r → ℕ) ↦
      HilbertTensor.tmul ℂ (fockOccupationBasis l p.1)
        (fockOccupationBasis r p.2)))).topologicalClosure := by
  let H := HilbertTensor ℂ (SymFock (EuclideanSpace ℂ (Fin l)))
    (SymFock (EuclideanSpace ℂ (Fin r)))
  let v : (Fin l → ℕ) × (Fin r → ℕ) → H :=
    fun p ↦ HilbertTensor.tmul ℂ (fockOccupationBasis l p.1) (fockOccupationBasis r p.2)
  let K : Submodule ℂ H := (Submodule.span ℂ (Set.range v)).topologicalClosure
  have hK_closed : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
  have htmul_mem : ∀ (x : SymFock (EuclideanSpace ℂ (Fin l)))
      (y : SymFock (EuclideanSpace ℂ (Fin r))), HilbertTensor.tmul ℂ x y ∈ K := by
    intro x y
    have hx_mem : ∀ m₂ : Fin r → ℕ,
        HilbertTensor.tmul ℂ x (fockOccupationBasis r m₂) ∈ K := fun m₂ ↦ by
      have hsum := ((fockOccupationBasis l).hasSum_repr x).mapL
        (HilbertTensor.tmulLeft ℂ (fockOccupationBasis r m₂))
      rw [← HilbertTensor.tmulLeft_apply]
      refine hK_closed.mem_of_tendsto hsum (Eventually.of_forall fun s ↦ ?_)
      refine Submodule.sum_mem _ fun m₁ _ ↦ ?_
      simp only [HilbertTensor.tmulLeft_apply, HilbertTensor.smul_tmul']
      exact Submodule.smul_mem _ _
        (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(m₁, m₂), rfl⟩))
    have hsum_y := ((fockOccupationBasis r).hasSum_repr y).mapL (HilbertTensor.tmulRight ℂ x)
    rw [← HilbertTensor.tmulRight_apply]
    refine hK_closed.mem_of_tendsto hsum_y (Eventually.of_forall fun s ↦ ?_)
    refine Submodule.sum_mem _ fun m₂ _ ↦ ?_
    simp only [HilbertTensor.tmulRight_apply, HilbertTensor.tmul_smul]
    exact Submodule.smul_mem _ _ (hx_mem m₂)
  rw [← HilbertTensor.topologicalClosure_span_tmul]
  exact Submodule.topologicalClosure_minimal
    (s := Submodule.span ℂ
      {z : H | ∃ (x : SymFock (EuclideanSpace ℂ (Fin l)))
        (y : SymFock (EuclideanSpace ℂ (Fin r))), HilbertTensor.tmul ℂ x y = z})
    (t := K) (Submodule.span_le.mpr fun z hz ↦ by rcases hz with ⟨x, y, rfl⟩; exact htmul_mem x y)
    hK_closed

/-- Orthonormal product occupation basis of
`HilbertTensor ℂ (SymFock (EuclideanSpace ℂ (Fin l))) (SymFock (EuclideanSpace ℂ (Fin r)))`. -/
def bipartiteTensorBasis (l r : ℕ) :
    HilbertBasis ((Fin l → ℕ) × (Fin r → ℕ)) ℂ
      (HilbertTensor ℂ (SymFock (EuclideanSpace ℂ (Fin l)))
        (SymFock (EuclideanSpace ℂ (Fin r)))) :=
  HilbertBasis.mk (orthonormal_bipartiteTensor l r)
    (topologicalClosure_span_bipartiteTensor l r)

theorem bipartiteTensorBasis_def (l r : ℕ) :
    bipartiteTensorBasis l r =
      HilbertBasis.mk (orthonormal_bipartiteTensor l r)
        (topologicalClosure_span_bipartiteTensor l r) := rfl

@[simp] theorem bipartiteTensorBasis_apply (l r : ℕ) (p : (Fin l → ℕ) × (Fin r → ℕ)) :
    bipartiteTensorBasis l r p =
      HilbertTensor.tmul ℂ (fockOccupationBasis l p.1) (fockOccupationBasis r p.2) := by
  rw [bipartiteTensorBasis_def, HilbertBasis.coe_mk]

/-- **Bipartite Fock unitary equivalence** identifying
`SymFock (EuclideanSpace ℂ (Fin (l + r)))` with
`HilbertTensor ℂ (SymFock (EuclideanSpace ℂ (Fin l))) (SymFock (EuclideanSpace ℂ (Fin r)))`. -/
def bipartiteFockEquiv (l r : ℕ) :
    SymFock (EuclideanSpace ℂ (Fin (l + r))) ≃ₗᵢ[ℂ]
      HilbertTensor ℂ (SymFock (EuclideanSpace ℂ (Fin l)))
        (SymFock (EuclideanSpace ℂ (Fin r))) :=
  ((fockOccupationBasis (l + r)).repr.trans (lpAddEquiv l r)).trans
    (bipartiteTensorBasis l r).repr.symm

theorem bipartiteFockEquiv_def (l r : ℕ) :
    bipartiteFockEquiv l r =
      ((fockOccupationBasis (l + r)).repr.trans (lpAddEquiv l r)).trans
        (bipartiteTensorBasis l r).repr.symm := rfl

/-- Action of `bipartiteFockEquiv l r` on multi-mode Fock occupation basis vectors. -/
@[simp] theorem bipartiteFockEquiv_fockOccupationBasis (l r : ℕ) (m : Fin (l + r) → ℕ) :
    bipartiteFockEquiv l r (fockOccupationBasis (l + r) m) =
      HilbertTensor.tmul ℂ (fockOccupationBasis l (m ∘ Fin.castAdd r))
        (fockOccupationBasis r (m ∘ Fin.natAdd l)) := by
  classical
  rw [bipartiteFockEquiv_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    (fockOccupationBasis (l + r)).repr_self, lpAddEquiv_single,
    (bipartiteTensorBasis l r).repr_symm_single, bipartiteTensorBasis_apply, finAddFunEquiv_apply]

/-- Inverse action of `(bipartiteFockEquiv l r).symm` on pure tensor occupation basis vectors. -/
@[simp] theorem bipartiteFockEquiv_symm_tmul_fockOccupationBasis (l r : ℕ)
    (m₁ : Fin l → ℕ) (m₂ : Fin r → ℕ) :
    (bipartiteFockEquiv l r).symm
        (HilbertTensor.tmul ℂ (fockOccupationBasis l m₁) (fockOccupationBasis r m₂)) =
      fockOccupationBasis (l + r) (Fin.addCases m₁ m₂) := by
  apply (bipartiteFockEquiv l r).injective
  rw [LinearIsometryEquiv.apply_symm_apply, bipartiteFockEquiv_fockOccupationBasis,
    show (Fin.addCases m₁ m₂ ∘ Fin.castAdd r) = m₁ from funext fun i ↦ by simp,
    show (Fin.addCases m₁ m₂ ∘ Fin.natAdd l) = m₂ from funext fun j ↦ by simp]

/-- `bipartiteFockEquiv l r` maps the Fock vacuum to the tensor product of vacuums. -/
@[simp] theorem bipartiteFockEquiv_vacuum (l r : ℕ) :
    bipartiteFockEquiv l r (vacuum : SymFock (EuclideanSpace ℂ (Fin (l + r)))) =
      HilbertTensor.tmul ℂ (vacuum : SymFock (EuclideanSpace ℂ (Fin l)))
        (vacuum : SymFock (EuclideanSpace ℂ (Fin r))) := by
  rw [← fockOccupationBasis_zero (l + r), bipartiteFockEquiv_fockOccupationBasis,
    ← fockOccupationBasis_zero l, ← fockOccupationBasis_zero r]
  rfl

end BipartiteEquiv

/-! ### 2. Conjugation of Diagonal Operators and Occupation Projections -/

section Conjugation

private lemma bipartiteTensor_hom_ext {l r : ℕ} {M : Type*} [NormedAddCommGroup M]
    [NormedSpace ℂ M] [T2Space M]
    {S T : HilbertTensor ℂ (SymFock (EuclideanSpace ℂ (Fin l)))
      (SymFock (EuclideanSpace ℂ (Fin r))) →L[ℂ] M}
    (h : ∀ (m₁ : Fin l → ℕ) (m₂ : Fin r → ℕ),
      S (HilbertTensor.tmul ℂ (fockOccupationBasis l m₁) (fockOccupationBasis r m₂)) =
        T (HilbertTensor.tmul ℂ (fockOccupationBasis l m₁) (fockOccupationBasis r m₂))) :
    S = T := by
  refine HilbertTensor.hom_ext fun x y ↦ ?_
  have hy : ∀ m₂ : Fin r → ℕ,
      S (HilbertTensor.tmul ℂ x (fockOccupationBasis r m₂)) =
        T (HilbertTensor.tmul ℂ x (fockOccupationBasis r m₂)) := fun m₂ ↦ by
    have hS := ((fockOccupationBasis l).hasSum_repr x).mapL
      (S.comp (HilbertTensor.tmulLeft ℂ (fockOccupationBasis r m₂)))
    have hT := ((fockOccupationBasis l).hasSum_repr x).mapL
      (T.comp (HilbertTensor.tmulLeft ℂ (fockOccupationBasis r m₂)))
    have heq : (fun m₁ ↦ (S.comp (HilbertTensor.tmulLeft ℂ (fockOccupationBasis r m₂)))
          ((fockOccupationBasis l).repr x m₁ • fockOccupationBasis l m₁)) =
        fun m₁ ↦ (T.comp (HilbertTensor.tmulLeft ℂ (fockOccupationBasis r m₂)))
          ((fockOccupationBasis l).repr x m₁ • fockOccupationBasis l m₁) := by
      ext m₁
      simp only [ContinuousLinearMap.comp_apply, map_smul, HilbertTensor.tmulLeft_apply, h m₁ m₂]
    rw [heq] at hS
    have hu := hS.unique hT
    simpa only [ContinuousLinearMap.comp_apply, HilbertTensor.tmulLeft_apply] using hu
  have hS := ((fockOccupationBasis r).hasSum_repr y).mapL (S.comp (HilbertTensor.tmulRight ℂ x))
  have hT := ((fockOccupationBasis r).hasSum_repr y).mapL (T.comp (HilbertTensor.tmulRight ℂ x))
  have heq : (fun m₂ ↦ (S.comp (HilbertTensor.tmulRight ℂ x))
        ((fockOccupationBasis r).repr y m₂ • fockOccupationBasis r m₂)) =
      fun m₂ ↦ (T.comp (HilbertTensor.tmulRight ℂ x))
        ((fockOccupationBasis r).repr y m₂ • fockOccupationBasis r m₂) := by
    ext m₂
    simp only [ContinuousLinearMap.comp_apply, map_smul, HilbertTensor.tmulRight_apply, hy m₂]
  rw [heq] at hS
  have hu := hS.unique hT
  simpa only [ContinuousLinearMap.comp_apply, HilbertTensor.tmulRight_apply] using hu

/-- Unitary conjugation of a product-weight diagonal Fock operator under `bipartiteFockEquiv l r`.
-/
theorem bipartiteFockEquiv_conj_fockDiagOp (l r : ℕ)
    (w₁ : (Fin l → ℕ) → ℂ) (w₂ : (Fin r → ℕ) → ℂ) (C₁ C₂ : ℝ)
    (hC₁ : ∀ m₁, ‖w₁ m₁‖ ≤ C₁) (hC₂ : ∀ m₂, ‖w₂ m₂‖ ≤ C₂)
    (hC : ∀ m : Fin (l + r) → ℕ, ‖w₁ (m ∘ Fin.castAdd r) * w₂ (m ∘ Fin.natAdd l)‖ ≤ C₁ * C₂) :
    ((bipartiteFockEquiv l r :
        SymFock (EuclideanSpace ℂ (Fin (l + r))) →L[ℂ]
          HilbertTensor ℂ (SymFock (EuclideanSpace ℂ (Fin l)))
            (SymFock (EuclideanSpace ℂ (Fin r)))) ∘L
      fockDiagOp (l + r) (fun m ↦ w₁ (m ∘ Fin.castAdd r) * w₂ (m ∘ Fin.natAdd l))
        (C₁ * C₂) hC ∘L
      ((bipartiteFockEquiv l r).symm :
        HilbertTensor ℂ (SymFock (EuclideanSpace ℂ (Fin l)))
          (SymFock (EuclideanSpace ℂ (Fin r))) →L[ℂ]
          SymFock (EuclideanSpace ℂ (Fin (l + r))))) =
      HilbertTensor.mapL (fockDiagOp l w₁ C₁ hC₁) (fockDiagOp r w₂ C₂ hC₂) := by
  refine bipartiteTensor_hom_ext fun m₁ m₂ ↦ ?_
  change (bipartiteFockEquiv l r)
      (fockDiagOp (l + r) (fun m ↦ w₁ (m ∘ Fin.castAdd r) * w₂ (m ∘ Fin.natAdd l))
        (C₁ * C₂) hC ((bipartiteFockEquiv l r).symm
          (HilbertTensor.tmul ℂ (fockOccupationBasis l m₁) (fockOccupationBasis r m₂)))) =
    HilbertTensor.mapL (fockDiagOp l w₁ C₁ hC₁) (fockDiagOp r w₂ C₂ hC₂)
      (HilbertTensor.tmul ℂ (fockOccupationBasis l m₁) (fockOccupationBasis r m₂))
  rw [bipartiteFockEquiv_symm_tmul_fockOccupationBasis, fockDiagOp_apply_basis,
    show (Fin.addCases m₁ m₂ ∘ Fin.castAdd r) = m₁ from funext fun i ↦ by simp,
    show (Fin.addCases m₁ m₂ ∘ Fin.natAdd l) = m₂ from funext fun j ↦ by simp,
    map_smul, bipartiteFockEquiv_fockOccupationBasis,
    show (Fin.addCases m₁ m₂ ∘ Fin.castAdd r) = m₁ from funext fun i ↦ by simp,
    show (Fin.addCases m₁ m₂ ∘ Fin.natAdd l) = m₂ from funext fun j ↦ by simp,
    HilbertTensor.mapL_tmul, fockDiagOp_apply_basis, fockDiagOp_apply_basis,
    HilbertTensor.smul_tmul', HilbertTensor.tmul_smul, smul_smul, mul_comm]

/-- Applied form of `bipartiteFockEquiv_conj_fockDiagOp`. -/
theorem bipartiteFockEquiv_fockDiagOp_apply (l r : ℕ)
    (w₁ : (Fin l → ℕ) → ℂ) (w₂ : (Fin r → ℕ) → ℂ) (C₁ C₂ : ℝ)
    (hC₁ : ∀ m₁, ‖w₁ m₁‖ ≤ C₁) (hC₂ : ∀ m₂, ‖w₂ m₂‖ ≤ C₂)
    (hC : ∀ m : Fin (l + r) → ℕ, ‖w₁ (m ∘ Fin.castAdd r) * w₂ (m ∘ Fin.natAdd l)‖ ≤ C₁ * C₂)
    (Ψ : SymFock (EuclideanSpace ℂ (Fin (l + r)))) :
    bipartiteFockEquiv l r
        (fockDiagOp (l + r) (fun m ↦ w₁ (m ∘ Fin.castAdd r) * w₂ (m ∘ Fin.natAdd l))
          (C₁ * C₂) hC Ψ) =
      HilbertTensor.mapL (fockDiagOp l w₁ C₁ hC₁) (fockDiagOp r w₂ C₂ hC₂)
        (bipartiteFockEquiv l r Ψ) := by
  have h := DFunLike.congr_fun
    (bipartiteFockEquiv_conj_fockDiagOp l r w₁ w₂ C₁ C₂ hC₁ hC₂ hC) (bipartiteFockEquiv l r Ψ)
  change bipartiteFockEquiv l r
      (fockDiagOp (l + r) (fun m ↦ w₁ (m ∘ Fin.castAdd r) * w₂ (m ∘ Fin.natAdd l))
        (C₁ * C₂) hC ((bipartiteFockEquiv l r).symm (bipartiteFockEquiv l r Ψ))) =
    HilbertTensor.mapL (fockDiagOp l w₁ C₁ hC₁) (fockDiagOp r w₂ C₂ hC₂)
      (bipartiteFockEquiv l r Ψ) at h
  rwa [LinearIsometryEquiv.symm_apply_apply] at h

private lemma id_eq_fockDiagOp_one (k : ℕ) :
    ContinuousLinearMap.id ℂ (SymFock (EuclideanSpace ℂ (Fin k))) =
      fockDiagOp k (fun _ ↦ (1 : ℂ)) 1 (fun _ ↦ by simp) := by
  refine clm_ext_fockBasis k fun m ↦ ?_
  simp

/-- Conjugation of a left-region single-site upper-cutoff projection
`siteOccLeProj (l + r) (Fin.castAdd r i) N` under `bipartiteFockEquiv l r`. -/
theorem bipartiteFockEquiv_conj_siteOccLeProj_castAdd (l r : ℕ) (i : Fin l) (N : ℕ) :
    ((bipartiteFockEquiv l r :
        SymFock (EuclideanSpace ℂ (Fin (l + r))) →L[ℂ]
          HilbertTensor ℂ (SymFock (EuclideanSpace ℂ (Fin l)))
            (SymFock (EuclideanSpace ℂ (Fin r)))) ∘L
      siteOccLeProj (l + r) (Fin.castAdd r i) N ∘L
      ((bipartiteFockEquiv l r).symm :
        HilbertTensor ℂ (SymFock (EuclideanSpace ℂ (Fin l)))
          (SymFock (EuclideanSpace ℂ (Fin r))) →L[ℂ]
          SymFock (EuclideanSpace ℂ (Fin (l + r))))) =
      HilbertTensor.mapL (siteOccLeProj l i N)
        (ContinuousLinearMap.id ℂ (SymFock (EuclideanSpace ℂ (Fin r)))) := by
  rw [siteOccLeProj_def, siteOccLeProj_def, id_eq_fockDiagOp_one r]
  have hcongr : fockDiagOp (l + r) (fun m ↦ if m (Fin.castAdd r i) ≤ N then (1 : ℂ) else 0) 1
      (fun m ↦ by split_ifs <;> simp) =
      fockDiagOp (l + r)
        (fun m ↦ (if (m ∘ Fin.castAdd r) i ≤ N then (1 : ℂ) else 0) * (1 : ℂ))
        (1 * 1) (fun m ↦ by split_ifs <;> simp) :=
    fockDiagOp_congr (l + r) (fun m ↦ by simp) _ _ _ _
  rw [hcongr]
  exact bipartiteFockEquiv_conj_fockDiagOp l r
    (fun m₁ ↦ if m₁ i ≤ N then (1 : ℂ) else 0) (fun _ ↦ (1 : ℂ)) 1 1 _ _ _

/-- Conjugation of a right-region single-site upper-cutoff projection
`siteOccLeProj (l + r) (Fin.natAdd l j) N` under `bipartiteFockEquiv l r`. -/
theorem bipartiteFockEquiv_conj_siteOccLeProj_natAdd (l r : ℕ) (j : Fin r) (N : ℕ) :
    ((bipartiteFockEquiv l r :
        SymFock (EuclideanSpace ℂ (Fin (l + r))) →L[ℂ]
          HilbertTensor ℂ (SymFock (EuclideanSpace ℂ (Fin l)))
            (SymFock (EuclideanSpace ℂ (Fin r)))) ∘L
      siteOccLeProj (l + r) (Fin.natAdd l j) N ∘L
      ((bipartiteFockEquiv l r).symm :
        HilbertTensor ℂ (SymFock (EuclideanSpace ℂ (Fin l)))
          (SymFock (EuclideanSpace ℂ (Fin r))) →L[ℂ]
          SymFock (EuclideanSpace ℂ (Fin (l + r))))) =
      HilbertTensor.mapL (ContinuousLinearMap.id ℂ (SymFock (EuclideanSpace ℂ (Fin l))))
        (siteOccLeProj r j N) := by
  rw [siteOccLeProj_def, id_eq_fockDiagOp_one l, siteOccLeProj_def]
  have hcongr : fockDiagOp (l + r) (fun m ↦ if m (Fin.natAdd l j) ≤ N then (1 : ℂ) else 0) 1
      (fun m ↦ by split_ifs <;> simp) =
      fockDiagOp (l + r)
        (fun m ↦ (1 : ℂ) * (if (m ∘ Fin.natAdd l) j ≤ N then (1 : ℂ) else 0))
        (1 * 1) (fun m ↦ by split_ifs <;> simp) :=
    fockDiagOp_congr (l + r) (fun m ↦ by simp) _ _ _ _
  rw [hcongr]
  exact bipartiteFockEquiv_conj_fockDiagOp l r
    (fun _ ↦ (1 : ℂ)) (fun m₂ ↦ if m₂ j ≤ N then (1 : ℂ) else 0) 1 1 _ _ _

/-- Conjugation of the multi-site cutoff projection `multiSiteCutoffProj (l + r) N` under
`bipartiteFockEquiv l r`. -/
theorem bipartiteFockEquiv_conj_multiSiteCutoffProj (l r : ℕ) (N : Fin (l + r) → ℕ) :
    ((bipartiteFockEquiv l r :
        SymFock (EuclideanSpace ℂ (Fin (l + r))) →L[ℂ]
          HilbertTensor ℂ (SymFock (EuclideanSpace ℂ (Fin l)))
            (SymFock (EuclideanSpace ℂ (Fin r)))) ∘L
      multiSiteCutoffProj (l + r) N ∘L
      ((bipartiteFockEquiv l r).symm :
        HilbertTensor ℂ (SymFock (EuclideanSpace ℂ (Fin l)))
          (SymFock (EuclideanSpace ℂ (Fin r))) →L[ℂ]
          SymFock (EuclideanSpace ℂ (Fin (l + r))))) =
      HilbertTensor.mapL (multiSiteCutoffProj l (N ∘ Fin.castAdd r))
        (multiSiteCutoffProj r (N ∘ Fin.natAdd l)) := by
  rw [multiSiteCutoffProj_def, multiSiteCutoffProj_def, multiSiteCutoffProj_def]
  have hcongr : fockDiagOp (l + r) (fun m ↦ if ∀ k, m k ≤ N k then (1 : ℂ) else 0) 1
      (fun m ↦ by split_ifs <;> simp) =
      fockDiagOp (l + r)
        (fun m ↦ (if ∀ i, (m ∘ Fin.castAdd r) i ≤ (N ∘ Fin.castAdd r) i then (1 : ℂ) else 0) *
          (if ∀ j, (m ∘ Fin.natAdd l) j ≤ (N ∘ Fin.natAdd l) j then (1 : ℂ) else 0))
        (1 * 1) (fun m ↦ by split_ifs <;> simp) := by
    refine fockDiagOp_congr (l + r) (fun m ↦ ?_) _ _ _ _
    simp only [Function.comp_apply, Fin.forall_fin_add (fun k ↦ m k ≤ N k)]
    by_cases hL : ∀ i : Fin l, m (Fin.castAdd r i) ≤ N (Fin.castAdd r i) <;>
      by_cases hR : ∀ j : Fin r, m (Fin.natAdd l j) ≤ N (Fin.natAdd l j) <;>
      simp [hL, hR]
  rw [hcongr]
  exact bipartiteFockEquiv_conj_fockDiagOp l r
    (fun m₁ ↦ if ∀ i, m₁ i ≤ (N ∘ Fin.castAdd r) i then (1 : ℂ) else 0)
    (fun m₂ ↦ if ∀ j, m₂ j ≤ (N ∘ Fin.natAdd l) j then (1 : ℂ) else 0) 1 1 _ _ _

end Conjugation

/-! ### 3. Bipartite Witnesses on `l = 1, r = 1` -/

section Witnesses

/-- Vacuum factorization and unit-norm witness on `l = 1, r = 1`. -/
theorem bipartiteFockEquiv_one_one_vacuum_witness :
    bipartiteFockEquiv 1 1 (vacuum : SymFock (EuclideanSpace ℂ (Fin (1 + 1)))) =
      HilbertTensor.tmul ℂ (vacuum : SymFock (EuclideanSpace ℂ (Fin 1)))
        (vacuum : SymFock (EuclideanSpace ℂ (Fin 1))) ∧
      ‖bipartiteFockEquiv 1 1 (vacuum : SymFock (EuclideanSpace ℂ (Fin (1 + 1))))‖ = 1 :=
  ⟨bipartiteFockEquiv_vacuum 1 1, by simp⟩

/-- Single-boson excitation factorization witness on `l = 1, r = 1`:
`bipartiteFockEquiv 1 1 |1, 0⟩ = |1⟩ \hat{\otimes} \Omega`. -/
theorem bipartiteFockEquiv_one_one_singleExcitation_witness :
    let m : Fin (1 + 1) → ℕ := Fin.addCases (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 0)
    bipartiteFockEquiv 1 1 (fockOccupationBasis (1 + 1) m) =
      HilbertTensor.tmul ℂ (fockOccupationBasis 1 (fun _ : Fin 1 ↦ 1))
        (vacuum : SymFock (EuclideanSpace ℂ (Fin 1))) := by
  intro m
  rw [bipartiteFockEquiv_fockOccupationBasis,
    show (m ∘ Fin.castAdd 1) = (fun _ : Fin 1 ↦ 1) from funext fun i ↦ by
      obtain rfl := Fin.eq_zero i; rfl,
    show (m ∘ Fin.natAdd 1) = (0 : Fin 1 → ℕ) from funext fun j ↦ by
      obtain rfl := Fin.eq_zero j; rfl,
    fockOccupationBasis_zero]

end Witnesses

end SymmetricFock

end
