/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.SchubertNormalityProof.PositiveWordExp
public import Mathlib.Data.Finsupp.Interval

/-!
# Pro-Unipotent Representation and Borel Conjugation on `hwtBaseChange`

For a field `k : Type u`, a finite index type `B : Type` with `[DecidableEq B]`, and a
generalized Cartan matrix `A : Matrix B B ℤ` satisfying `hdiag`, `hoff`, `hsymm` with associated
Coxeter matrix `M : CoxeterMatrix B`, this module constructs the pro-unipotent representation
`proUnipRep : PosKostantGroupLike A k →* (hwtBaseChange k A hdiag hoff hsymm ≃ₗ[k] ...)`
together with its interactions with `hwtBaseGen`, `hwtX`, `hwtT`, `hwtR`, `weylConjSeries`, and
`wordExpX`.

## Main declarations

* `AlgebraicGeometry.Parahoric.PosKostantGroupLike.proUnipRep`: group homomorphism from
  `PosKostantGroupLike A k` to `Aut_k(hwtBaseChange)`.
* `AlgebraicGeometry.Parahoric.PosKostantGroupLike.proUnipRep_apply_hwtBaseGen`: every element of
  `PosKostantGroupLike A k` fixes `hwtBaseGen`.
* `AlgebraicGeometry.Parahoric.PosKostantGroupLike.proUnipRep_expX`: `proUnipRep` maps
  `expX A k i c` to `hwtX k ... i c`.
* `AlgebraicGeometry.Parahoric.PosKostantGroupLike.torusConjSeries`,
  `AlgebraicGeometry.Parahoric.PosKostantGroupLike.hwtT_conj_proUnipRep`: torus conjugation on
  `PosKostantGroupLike A k` and compatibility with `hwtT`.
* `AlgebraicGeometry.Parahoric.PosKostantGroupLike.hwtR_conj_proUnipRep_of_mem_excl`: Weyl
  conjugation of `proUnipRep` on `posKostantExclSubgroup A k i`.
* `AlgebraicGeometry.Parahoric.PosKostantGroupLike.hwtR_word_conj_hwtX`: conjugating `hwtX` by
  a reduced / non-right-descent Weyl word lands in `Set.range proUnipRep` via `wordExpX`.
-/

public section

open scoped DirectSum TensorProduct

namespace AlgebraicGeometry.Parahoric

open TauCeti TauCeti.UniversalEnvelopingAlgebra PaperLib.LieModule

universe u

namespace PosKostantGroupLike

section ProUnipotentRep

variable (k : Type u) [Field k] {B : Type} [DecidableEq B] (A : Matrix B B ℤ)
  (hdiag : ∀ j, A j j = 2) (hoff : ∀ j l, j ≠ l → A j l ≤ 0)
  (hsymm : ∀ j l, A j l = 0 ↔ A l j = 0)

/-- Base-changed `k`-linear action of degree-`β` positive Kostant elements on `hwtBaseChange`. -/
noncomputable def hwtBaseEndK (β : B →₀ ℕ) :
    (k ⊗[ℤ] posKostantDeg A β) →ₗ[k] Module.End k (hwtBaseChange k A hdiag hoff hsymm) :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun c ↦
        { toFun := fun x ↦ c • hwtBaseEnd k A hdiag hoff hsymm
            ⟨x.1.1, ((mem_posKostantSubring_iff A).mp x.1.2).1⟩
          map_add' := fun x y ↦ by
            have hadd : (⟨(x + y).1.1, ((mem_posKostantSubring_iff A).mp (x + y).1.2).1⟩ :
                TauCeti.serreKostantForm A) =
                ⟨x.1.1, ((mem_posKostantSubring_iff A).mp x.1.2).1⟩ +
                  ⟨y.1.1, ((mem_posKostantSubring_iff A).mp y.1.2).1⟩ := rfl
            rw [hadd, map_add, smul_add]
          map_smul' := fun z x ↦ by
            have hsm : (⟨(z • x).1.1, ((mem_posKostantSubring_iff A).mp (z • x).1.2).1⟩ :
                TauCeti.serreKostantForm A) =
                z • ⟨x.1.1, ((mem_posKostantSubring_iff A).mp x.1.2).1⟩ := by
              apply Subtype.ext
              rw [← posKostantDegVal_apply A β (z • x), map_smul, posKostantDegVal_apply]
              rfl
            rw [hsm, RingHom.id_apply]
            have hE : hwtBaseEnd k A hdiag hoff hsymm
                (z • ⟨x.1.1, ((mem_posKostantSubring_iff A).mp x.1.2).1⟩) =
                z • hwtBaseEnd k A hdiag hoff hsymm
                  ⟨x.1.1, ((mem_posKostantSubring_iff A).mp x.1.2).1⟩ := by
              rw [map_zsmul]
            rw [hE, smul_comm] }
      map_add' := fun c₁ c₂ ↦ by ext x; simp [add_smul]
      map_smul' := fun c₁ c₂ ↦ by ext x; simp [smul_smul] }

/-- Evaluation of `hwtBaseEndK` on pure tensors `c ⊗ₜ x`. -/
theorem hwtBaseEndK_tmul (β : B →₀ ℕ) (c : k) (x : posKostantDeg A β) :
    hwtBaseEndK k A hdiag hoff hsymm β (c ⊗ₜ[ℤ] x) =
      c • hwtBaseEnd k A hdiag hoff hsymm
        ⟨x.1.1, ((mem_posKostantSubring_iff A).mp x.1.2).1⟩ :=
  TensorProduct.AlgebraTensorModule.lift_tmul _ _ _

private theorem hwtBaseEndK_degCast {β γ : B →₀ ℕ} (h : β = γ) (z : k ⊗[ℤ] posKostantDeg A β) :
    hwtBaseEndK k A hdiag hoff hsymm γ ((posKostantDegCast A h).toLinearMap.baseChange k z) =
      hwtBaseEndK k A hdiag hoff hsymm β z := by
  subst h; simp

private theorem hwtBaseEndK_posKostantDegOne :
    hwtBaseEndK k A hdiag hoff hsymm 0 ((1 : k) ⊗ₜ[ℤ] posKostantDegOne A) = 1 := by
  rw [hwtBaseEndK_tmul, one_smul]
  have h1 : (⟨(posKostantDegOne A).1.1,
      ((mem_posKostantSubring_iff A).mp (posKostantDegOne A).1.2).1⟩ :
      TauCeti.serreKostantForm A) = 1 := Subtype.ext (coe_posKostantDegOne A)
  rw [h1, map_one]

private theorem hwtBaseEndK_mul {β₁ β₂ : B →₀ ℕ}
    (u : k ⊗[ℤ] posKostantDeg A β₁) (v : k ⊗[ℤ] posKostantDeg A β₂) :
    hwtBaseEndK k A hdiag hoff hsymm (β₁ + β₂) (posKostantMulK A k β₁ β₂ (u ⊗ₜ[k] v)) =
      hwtBaseEndK k A hdiag hoff hsymm β₁ u * hwtBaseEndK k A hdiag hoff hsymm β₂ v := by
  induction u using TensorProduct.inductionOn with
  | add _ _ ha hb =>
    simp only [TensorProduct.add_tmul, map_add, add_mul, ha, hb]
  | tmul ca xa =>
    induction v using TensorProduct.inductionOn with
    | add _ _ ha hb =>
      simp only [TensorProduct.tmul_add, map_add, mul_add, ha, hb]
    | tmul cb xb =>
      rw [posKostantMulK_tmul, hwtBaseEndK_tmul, hwtBaseEndK_tmul, hwtBaseEndK_tmul,
        smul_mul_smul_comm]
      congr 1
      rw [← map_mul]
      congr 1
      apply Subtype.ext
      exact posKostantMulComponent_tmul A β₁ β₂ xa xb

private theorem hwtBaseEndK_apply_mem_hwtBaseDeg {β γ : B →₀ ℕ}
    (z : k ⊗[ℤ] posKostantDeg A β) {v : hwtBaseChange k A hdiag hoff hsymm}
    (hv : v ∈ hwtBaseDeg k A hdiag hoff hsymm γ) :
    hwtBaseEndK k A hdiag hoff hsymm β z v ∈ hwtBaseDeg k A hdiag hoff hsymm (γ - β) := by
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ h₁ h₂ =>
    rw [map_add, LinearMap.add_apply]
    exact add_mem h₁ h₂
  | tmul c x =>
    rw [hwtBaseEndK_tmul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ c (hwtBaseEnd_apply_mem_hwtBaseDeg k A hdiag hoff hsymm
      ⟨x.1.1, ((mem_posKostantSubring_iff A).mp x.1.2).1⟩
      ((mem_posKostantDeg_iff A β x.1).mp x.2) hv)

private theorem hwtBaseEndK_apply_eq_zero_of_not_le {β γ : B →₀ ℕ}
    (hnot : ¬ β ≤ γ) (z : k ⊗[ℤ] posKostantDeg A β)
    {v : hwtBaseChange k A hdiag hoff hsymm}
    (hv : v ∈ hwtBaseDeg k A hdiag hoff hsymm γ) :
    hwtBaseEndK k A hdiag hoff hsymm β z v = 0 := by
  have hlt : ∃ r : B, γ r < β r := by
    by_contra h
    push Not at h
    exact hnot h
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, add_zero]
  | tmul c x =>
    rw [hwtBaseEndK_tmul, LinearMap.smul_apply,
      hwtBaseEnd_apply_eq_zero_of_mem_hwtBaseDeg k A hdiag hoff hsymm
        ⟨x.1.1, ((mem_posKostantSubring_iff A).mp x.1.2).1⟩
        ((mem_posKostantDeg_iff A β x.1).mp x.2) hlt hv,
      smul_zero]

private noncomputable def proUnipMap (g : PosKostantGroupLike A k) :
    Module.End k (hwtBaseChange k A hdiag hoff hsymm) :=
  hwtBaseDegLift k A hdiag hoff hsymm fun γ ↦
    ∑ β ∈ Finset.Iic γ,
      (hwtBaseEndK k A hdiag hoff hsymm β (g.coeff β)).toAddMonoidHom.toIntLinearMap.comp
        ((TensorProduct.mk ℤ k (hwtLattice A hdiag hoff hsymm) (1 : k)).comp
          (hwtLatticeDeg A hdiag hoff hsymm γ).subtype)

private theorem proUnipMap_apply_of_mem_hwtBaseDeg (g : PosKostantGroupLike A k)
    {γ : B →₀ ℕ} {v : hwtBaseChange k A hdiag hoff hsymm}
    (hv : v ∈ hwtBaseDeg k A hdiag hoff hsymm γ) :
    proUnipMap k A hdiag hoff hsymm g v =
      ∑ β ∈ Finset.Iic γ, hwtBaseEndK k A hdiag hoff hsymm β (g.coeff β) v := by
  refine hwtBaseDeg_induction k A hdiag hoff hsymm
    (P := fun y ↦ proUnipMap k A hdiag hoff hsymm g y =
      ∑ β ∈ Finset.Iic γ, hwtBaseEndK k A hdiag hoff hsymm β (g.coeff β) y)
    (fun c x hx ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂, Finset.sum_add_distrib]) hv
  rw [proUnipMap, hwtBaseDegLift_tmul k A hdiag hoff hsymm _ c hx, LinearMap.sum_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  change c • hwtBaseEndK k A hdiag hoff hsymm β (g.coeff β) ((1 : k) ⊗ₜ[ℤ] x) =
    hwtBaseEndK k A hdiag hoff hsymm β (g.coeff β) (c ⊗ₜ[ℤ] x)
  rw [← LinearMap.map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private theorem proUnipMap_one :
    proUnipMap k A hdiag hoff hsymm (1 : PosKostantGroupLike A k) = 1 := by
  refine hwtBaseChange_linearMap_ext k A hdiag hoff hsymm fun γ x hx ↦ ?_
  have hmem := tmul_mem_hwtBaseDeg k A hdiag hoff hsymm 1 hx
  rw [proUnipMap_apply_of_mem_hwtBaseDeg k A hdiag hoff hsymm 1 hmem,
    Finset.sum_eq_single (0 : B →₀ ℕ)]
  · rw [one_coeff, dite_eq_left (rfl : (0 : B →₀ ℕ) = 0),
      show ((posKostantDegCast A (rfl : (0 : B →₀ ℕ) = 0)).toLinearMap.baseChange k)
        ((1 : k) ⊗ₜ[ℤ] posKostantDegOne A) = (1 : k) ⊗ₜ[ℤ] posKostantDegOne A by simp,
      hwtBaseEndK_posKostantDegOne, one_apply_eq_self]
  · intro β _ hβ0
    rw [one_coeff, dite_eq_right hβ0, map_zero, LinearMap.zero_apply]
  · intro habs; exact absurd (Finset.mem_Iic.mpr (fun _ ↦ Nat.zero_le _)) habs

private theorem proUnipMap_mul (g h : PosKostantGroupLike A k) :
    proUnipMap k A hdiag hoff hsymm (g * h) =
      proUnipMap k A hdiag hoff hsymm g * proUnipMap k A hdiag hoff hsymm h := by
  classical
  refine hwtBaseChange_linearMap_ext k A hdiag hoff hsymm fun γ x hx ↦ ?_
  have hmem := tmul_mem_hwtBaseDeg k A hdiag hoff hsymm 1 hx
  rw [mul_apply_eq_comp, proUnipMap_apply_of_mem_hwtBaseDeg k A hdiag hoff hsymm (g * h) hmem,
    proUnipMap_apply_of_mem_hwtBaseDeg k A hdiag hoff hsymm h hmem, map_sum]
  have hterm : ∀ b ∈ Finset.Iic γ,
      proUnipMap k A hdiag hoff hsymm g (hwtBaseEndK k A hdiag hoff hsymm b (h.coeff b)
        ((1 : k) ⊗ₜ[ℤ] x)) =
      ∑ a ∈ Finset.Iic (γ - b),
        hwtBaseEndK k A hdiag hoff hsymm a (g.coeff a)
          (hwtBaseEndK k A hdiag hoff hsymm b (h.coeff b) ((1 : k) ⊗ₜ[ℤ] x)) := fun b _ ↦
    proUnipMap_apply_of_mem_hwtBaseDeg k A hdiag hoff hsymm g
      (hwtBaseEndK_apply_mem_hwtBaseDeg k A hdiag hoff hsymm (h.coeff b) hmem)
  rw [Finset.sum_congr rfl hterm]
  have hanti_L : ∑ δ ∈ Finset.Iic γ,
        hwtBaseEndK k A hdiag hoff hsymm δ ((g * h).coeff δ) ((1 : k) ⊗ₜ[ℤ] x) =
      ∑ δ ∈ Finset.Iic γ, ∑ p ∈ Finset.antidiagonal δ,
        hwtBaseEndK k A hdiag hoff hsymm (p.1 + p.2)
          (posKostantMulK A k p.1 p.2 (g.coeff p.1 ⊗ₜ[k] h.coeff p.2)) ((1 : k) ⊗ₜ[ℤ] x) := by
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [mul_coeff, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpeq := Finset.mem_antidiagonal.mp hp
    rw [posKostantMulCast_of_eq A k hpeq, hwtBaseEndK_degCast]
  rw [hanti_L]
  let F : (B →₀ ℕ) × (B →₀ ℕ) → hwtBaseChange k A hdiag hoff hsymm := fun p ↦
    hwtBaseEndK k A hdiag hoff hsymm p.1 (g.coeff p.1)
      (hwtBaseEndK k A hdiag hoff hsymm p.2 (h.coeff p.2) ((1 : k) ⊗ₜ[ℤ] x))
  have hF_eq : ∀ p : (B →₀ ℕ) × (B →₀ ℕ),
      hwtBaseEndK k A hdiag hoff hsymm (p.1 + p.2)
        (posKostantMulK A k p.1 p.2 (g.coeff p.1 ⊗ₜ[k] h.coeff p.2)) ((1 : k) ⊗ₜ[ℤ] x) =
      F p := fun p ↦ by
    rw [hwtBaseEndK_mul]; rfl
  simp_rw [hF_eq]
  change ∑ δ ∈ Finset.Iic γ, ∑ p ∈ Finset.antidiagonal δ, F p =
    ∑ b ∈ Finset.Iic γ, ∑ a ∈ Finset.Iic (γ - b), F (a, b)
  rw [Finset.sum_sigma' (Finset.Iic γ) (fun δ ↦ Finset.antidiagonal δ) (fun _ p ↦ F p),
    Finset.sum_sigma' (Finset.Iic γ) (fun b ↦ Finset.Iic (γ - b)) (fun b a ↦ F (a, b))]
  refine Finset.sum_nbij'
    (fun q : Σ δ : B →₀ ℕ, (B →₀ ℕ) × (B →₀ ℕ) ↦ ⟨q.2.2, q.2.1⟩)
    (fun r : Σ b : B →₀ ℕ, B →₀ ℕ ↦ ⟨r.2 + r.1, (r.2, r.1)⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨δ, ⟨a, b⟩⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_Iic, Finset.mem_antidiagonal] at hq ⊢
    obtain ⟨hδ, rfl⟩ := hq
    exact ⟨le_trans le_add_self hδ, fun j ↦ by
      have hj := hδ j; simp only [Finsupp.add_apply, Finsupp.tsub_apply] at hj ⊢; omega⟩
  · rintro ⟨b, a⟩ hr
    simp only [Finset.mem_sigma, Finset.mem_Iic, Finset.mem_antidiagonal] at hr ⊢
    obtain ⟨hb, ha⟩ := hr
    exact ⟨fun j ↦ by
      have hbj := hb j; have haj := ha j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply] at haj ⊢; omega, trivial⟩
  · rintro ⟨δ, ⟨a, b⟩⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hq
    exact Sigma.ext hq.2 (heq_of_eq rfl)
  · rintro ⟨b, a⟩ _
    rfl
  · rintro ⟨δ, ⟨a, b⟩⟩ _
    rfl

/-- Pro-unipotent group representation `PosKostantGroupLike A k →* Aut_k(hwtBaseChange)`. -/
noncomputable def proUnipRep :
    PosKostantGroupLike A k →*
      (hwtBaseChange k A hdiag hoff hsymm ≃ₗ[k] hwtBaseChange k A hdiag hoff hsymm) where
  toFun g := LinearEquiv.ofLinearMap
    (proUnipMap k A hdiag hoff hsymm g)
    (proUnipMap k A hdiag hoff hsymm g⁻¹)
    (by rw [← Module.End.mul_eq_comp, ← proUnipMap_mul, mul_inv_cancel, proUnipMap_one]; rfl)
    (by rw [← Module.End.mul_eq_comp, ← proUnipMap_mul, inv_mul_cancel, proUnipMap_one]; rfl)
  map_one' := by
    ext v
    exact LinearMap.congr_fun (proUnipMap_one k A hdiag hoff hsymm) v
  map_mul' g h := by
    ext v
    exact LinearMap.congr_fun (proUnipMap_mul k A hdiag hoff hsymm g h) v

/-- Action of `proUnipRep` on a homogeneous vector `v ∈ hwtBaseDeg k ... γ`. -/
theorem proUnipRep_apply_of_mem_hwtBaseDeg (g : PosKostantGroupLike A k)
    {γ : B →₀ ℕ} {v : hwtBaseChange k A hdiag hoff hsymm}
    (hv : v ∈ hwtBaseDeg k A hdiag hoff hsymm γ) :
    proUnipRep k A hdiag hoff hsymm g v =
      ∑ β ∈ Finset.Iic γ, hwtBaseEndK k A hdiag hoff hsymm β (g.coeff β) v :=
  proUnipMap_apply_of_mem_hwtBaseDeg k A hdiag hoff hsymm g hv

/-- Every element of `PosKostantGroupLike A k` fixes the highest-weight generator `hwtBaseGen`. -/
@[simp]
theorem proUnipRep_apply_hwtBaseGen (g : PosKostantGroupLike A k) :
    proUnipRep k A hdiag hoff hsymm g (hwtBaseGen k A hdiag hoff hsymm) =
      hwtBaseGen k A hdiag hoff hsymm := by
  rw [proUnipRep_apply_of_mem_hwtBaseDeg k A hdiag hoff hsymm g
    (hwtBaseGen_mem_hwtBaseDeg_zero k A hdiag hoff hsymm)]
  have hIic0 : Finset.Iic (0 : B →₀ ℕ) = {0} := by
    ext β; simp only [Finset.mem_Iic, Finset.mem_singleton, le_zero_iff]
  rw [hIic0, Finset.sum_singleton, g.coeff_zero, hwtBaseEndK_posKostantDegOne]
  rfl

/-- `proUnipRep` maps the simple one-parameter series `expX A k i c` to `hwtX k ... i c`. -/
theorem proUnipRep_expX (i : B) (c : k) :
    proUnipRep k A hdiag hoff hsymm (expX A k i c) = hwtX k A hdiag hoff hsymm i c := by
  classical
  apply LinearEquiv.toLinearMap_injective
  refine hwtBaseChange_linearMap_ext k A hdiag hoff hsymm fun γ x hx ↦ ?_
  have hmem := tmul_mem_hwtBaseDeg k A hdiag hoff hsymm 1 hx
  change proUnipRep k A hdiag hoff hsymm (expX A k i c) ((1 : k) ⊗ₜ[ℤ] x) =
    hwtX k A hdiag hoff hsymm i c ((1 : k) ⊗ₜ[ℤ] x)
  rw [proUnipRep_apply_of_mem_hwtBaseDeg k A hdiag hoff hsymm _ hmem,
    hwtX_apply_of_mem_hwtBaseDeg k A hdiag hoff hsymm i c hmem]
  have himg : (Finset.range (γ i + 1)).image (fun n : ℕ ↦ n • Finsupp.single i 1) ⊆
      Finset.Iic γ := by
    intro β hβ
    rw [Finset.mem_image] at hβ
    obtain ⟨n, hn, rfl⟩ := hβ
    rw [Finset.mem_range] at hn
    rw [Finset.mem_Iic]
    intro j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [hj]
  have hsub : ∑ β ∈ Finset.Iic γ,
        hwtBaseEndK k A hdiag hoff hsymm β ((expX A k i c).coeff β) ((1 : k) ⊗ₜ[ℤ] x) =
      ∑ β ∈ (Finset.range (γ i + 1)).image (fun n : ℕ ↦ n • Finsupp.single i 1),
        hwtBaseEndK k A hdiag hoff hsymm β ((expX A k i c).coeff β) ((1 : k) ⊗ₜ[ℤ] x) := by
    symm
    refine Finset.sum_subset himg fun β hβ hnot ↦ ?_
    by_cases hmult : β = (β i) • Finsupp.single i 1
    · exfalso; apply hnot
      rw [Finset.mem_image]
      refine ⟨β i, Finset.mem_range.mpr ?_, hmult.symm⟩
      have hle := (Finset.mem_Iic.mp hβ) i
      omega
    · rw [expX_coeff_eq_zero A k i c hmult, map_zero, LinearMap.zero_apply]
  rw [hsub, Finset.sum_image (by
    intro a _ b _ heq
    have := DFunLike.congr_fun heq i
    simpa using this)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [expX_coeff_nsmul_single, hwtBaseEndK_tmul, LinearMap.smul_apply]
  exact congrArg (fun u ↦ c ^ n • hwtBaseEnd k A hdiag hoff hsymm u ((1 : k) ⊗ₜ[ℤ] x))
    (Subtype.ext (coe_posKostantEPow A i n))

end ProUnipotentRep

section TorusConj

variable (k : Type u) [Field k] {B : Type} [DecidableEq B] [Fintype B] (A : Matrix B B ℤ)
  (hdiag : ∀ j, A j j = 2) (hoff : ∀ j l, j ≠ l → A j l ≤ 0)
  (hsymm : ∀ j l, A j l = 0 ↔ A l j = 0)

private noncomputable def torusScaleScalar (s : B → kˣ) (β : B →₀ ℕ) : k :=
  ∏ j : B, (s j : k) ^ (β.sum fun r n ↦ (n : ℤ) * A j r)

omit [DecidableEq B] in
private theorem torusScaleScalar_zero (s : B → kˣ) :
    torusScaleScalar k A s 0 = 1 := by
  simp [torusScaleScalar]

omit [DecidableEq B] in
private theorem torusScaleScalar_add (s : B → kˣ) (β₁ β₂ : B →₀ ℕ) :
    torusScaleScalar k A s (β₁ + β₂) =
      torusScaleScalar k A s β₁ * torusScaleScalar k A s β₂ := by
  simp only [torusScaleScalar, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring),
    zpow_add₀ (s j).ne_zero]

omit [DecidableEq B] [Fintype B] in
private theorem hwtWeight_add_nat (j : B) (γ β : B →₀ ℕ) :
    hwtWeight A j (γ + β) = hwtWeight A j γ - β.sum fun r n ↦ (n : ℤ) * A j r := by
  classical
  rw [hwtWeight_def, hwtWeight_def]
  have hadd : ∑ r ∈ (γ + β).support, A j r * ((γ + β) r : ℤ) =
      (∑ r ∈ γ.support, A j r * (γ r : ℤ)) + β.sum fun r n ↦ (n : ℤ) * A j r := by
    change (γ + β).sum (fun r n ↦ A j r * (n : ℤ)) =
      γ.sum (fun r n ↦ A j r * (n : ℤ)) + β.sum fun r n ↦ (n : ℤ) * A j r
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)]
    congr 1
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  rw [hadd]
  ring

omit [DecidableEq B] [Fintype B] in
private theorem hwtWeight_sub_nat (j : B) {γ β : B →₀ ℕ} (hle : β ≤ γ) :
    hwtWeight A j (γ - β) = hwtWeight A j γ + β.sum fun r n ↦ (n : ℤ) * A j r := by
  have hadd : (γ - β) + β = γ := tsub_add_cancel_of_le hle
  have h := hwtWeight_add_nat A j (γ - β) β
  rw [hadd] at h
  omega

/-- Torus conjugation action on `PosKostantGroupLike A k` corresponding to `t * u * t⁻¹`. -/
noncomputable def torusConjSeries (s : B → kˣ) (g : PosKostantGroupLike A k) :
    PosKostantGroupLike A k where
  coeff β := torusScaleScalar k A s β • g.coeff β
  counit_eq_one := by
    rw [torusScaleScalar_zero, one_smul, g.counit_eq_one]
  comul_eq β₁ β₂ := by
    rw [map_smul, g.comul_eq β₁ β₂, torusScaleScalar_add,
      TensorProduct.smul_tmul', ← TensorProduct.smul_tmul, smul_smul,
      mul_comm (torusScaleScalar k A s β₁)]

/-- Conjugating `proUnipRep ... g` by `hwtT k ... s` gives `proUnipRep ... (torusConjSeries)`. -/
theorem hwtT_conj_proUnipRep (s : B → kˣ) (g : PosKostantGroupLike A k) :
    hwtT k A hdiag hoff hsymm s * proUnipRep k A hdiag hoff hsymm g *
        (hwtT k A hdiag hoff hsymm s)⁻¹ =
      proUnipRep k A hdiag hoff hsymm (torusConjSeries k A s g) := by
  apply LinearEquiv.toLinearMap_injective
  refine hwtBaseChange_linearMap_ext k A hdiag hoff hsymm fun γ x hx ↦ ?_
  have hmem := tmul_mem_hwtBaseDeg k A hdiag hoff hsymm 1 hx
  have hinv : (hwtT k A hdiag hoff hsymm s)⁻¹ ((1 : k) ⊗ₜ[ℤ] x) =
      (∏ j : B, (s j : k) ^ (-hwtWeight A j γ)) • ((1 : k) ⊗ₜ[ℤ] x) := by
    have hs : (hwtT k A hdiag hoff hsymm s)⁻¹ = hwtT k A hdiag hoff hsymm s⁻¹ := by
      rw [inv_eq_iff_mul_eq_one, ← hwtT_mul, mul_inv_cancel, hwtT_one]
    rw [hs, hwtT_apply_of_mem_hwtBaseDeg k A hdiag hoff hsymm s⁻¹ hmem]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [zpow_neg]
  let Tlin : Module.End k (hwtBaseChange k A hdiag hoff hsymm) :=
    (hwtT k A hdiag hoff hsymm s).toLinearMap
  let Ulin : Module.End k (hwtBaseChange k A hdiag hoff hsymm) :=
    (proUnipRep k A hdiag hoff hsymm g).toLinearMap
  change Tlin (Ulin ((hwtT k A hdiag hoff hsymm s)⁻¹ ((1 : k) ⊗ₜ[ℤ] x))) =
    proUnipRep k A hdiag hoff hsymm (torusConjSeries k A s g) ((1 : k) ⊗ₜ[ℤ] x)
  rw [hinv, map_smul, show Ulin ((1 : k) ⊗ₜ[ℤ] x) =
      proUnipRep k A hdiag hoff hsymm g ((1 : k) ⊗ₜ[ℤ] x) from rfl,
    proUnipRep_apply_of_mem_hwtBaseDeg k A hdiag hoff hsymm g hmem,
    proUnipRep_apply_of_mem_hwtBaseDeg k A hdiag hoff hsymm (torusConjSeries k A s g) hmem,
    map_smul, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  have hle : β ≤ γ := Finset.mem_Iic.mp hβ
  have hterm_mem : hwtBaseEndK k A hdiag hoff hsymm β (g.coeff β) ((1 : k) ⊗ₜ[ℤ] x) ∈
      hwtBaseDeg k A hdiag hoff hsymm (γ - β) :=
    hwtBaseEndK_apply_mem_hwtBaseDeg k A hdiag hoff hsymm (g.coeff β) hmem
  change (∏ j : B, (s j : k) ^ (-hwtWeight A j γ)) •
      hwtT k A hdiag hoff hsymm s
        (hwtBaseEndK k A hdiag hoff hsymm β (g.coeff β) ((1 : k) ⊗ₜ[ℤ] x)) =
    _
  rw [hwtT_apply_of_mem_hwtBaseDeg k A hdiag hoff hsymm s hterm_mem, smul_smul]
  change _ = hwtBaseEndK k A hdiag hoff hsymm β (torusScaleScalar k A s β • g.coeff β)
    ((1 : k) ⊗ₜ[ℤ] x)
  rw [map_smul, LinearMap.smul_apply]
  congr 1
  simp only [torusScaleScalar, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← zpow_add₀ (s j).ne_zero, hwtWeight_sub_nat A j hle]
  congr 1
  ring

end TorusConj

section WeylAndWordConj

variable (k : Type u) [Field k] {B : Type} [DecidableEq B] (A : Matrix B B ℤ)
  (hdiag : ∀ j, A j j = 2) (hoff : ∀ j l, j ≠ l → A j l ≤ 0)
  (hsymm : ∀ j l, A j l = 0 ↔ A l j = 0)

private theorem hwtBaseEndK_weylConj_comm (i : B) {β δ : B →₀ ℕ}
    (hδ : natToIntRootDeg δ = cartanRootRefl A i (natToIntRootDeg β))
    (z : k ⊗[ℤ] posKostantExclDeg A i β) :
    (hwtR k A hdiag hoff hsymm i).toLinearMap *
        hwtBaseEndK k A hdiag hoff hsymm β ((posKostantExclDegIncl A i β).baseChange k z) =
      hwtBaseEndK k A hdiag hoff hsymm δ
        ((posKostantExclDegWeylConjLinear A hdiag i hδ).baseChange k z) *
        (hwtR k A hdiag hoff hsymm i).toLinearMap := by
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ h₁ h₂ => simp only [map_add, mul_add, add_mul, h₁, h₂]
  | tmul c x =>
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
      hwtBaseEndK_tmul, hwtBaseEndK_tmul, mul_smul_comm, smul_mul_assoc]
    congr 1
    refine hwtR_conj_hwtBaseEnd k A hdiag hoff hsymm i _ _ ?_
    change ((posKostantExclDegWeylConjLinear A hdiag i hδ x : posKostantDeg A δ) : SerreUEA A) =
      TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℚ
        ((TauCeti.isSerreSystem_serre ℚ A).weylAut
          (TauCeti.lieSpan_serreE_union_serreF_eq_top ℚ A) i)
        ((posKostantExclDegIncl A i β x : posKostantDeg A β) : SerreUEA A)
    rw [coe_posKostantExclDegWeylConjLinear, coe_posKostantExclDegIncl, serreWeylUEAEquiv_def,
      serreWeylLieEquiv_def]

private theorem hwtR_conj_hwtBaseEndK_eq_zero_of_not_refl_nonneg (i : B) {β : B →₀ ℕ}
    (hnot : ¬ ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg β) j)
    (z : k ⊗[ℤ] posKostantExclDeg A i β) (v : hwtBaseChange k A hdiag hoff hsymm) :
    (hwtR k A hdiag hoff hsymm i)
        (hwtBaseEndK k A hdiag hoff hsymm β ((posKostantExclDegIncl A i β).baseChange k z)
          ((hwtR k A hdiag hoff hsymm i)⁻¹ v)) = 0 := by
  have hz0 : z = 0 := by
    have hbot : posKostantExclDeg A i β = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      by_contra hx0
      have hx0' : (⟨x, hx⟩ : posKostantExclDeg A i β) ≠ 0 :=
        fun h ↦ hx0 (congrArg Subtype.val h)
      exact hnot (cartanRootRefl_nonneg_of_posKostantExclDeg_ne_bot A hdiag i hx0')
    have hsub : Subsingleton (posKostantExclDeg A i β) := by rw [hbot]; infer_instance
    induction z using TensorProduct.inductionOn with
    | tmul c x => rw [Subsingleton.elim x 0, TensorProduct.tmul_zero]
    | add _ _ h₁ h₂ => rw [h₁, h₂, add_zero]
  rw [hz0, map_zero, map_zero, LinearMap.zero_apply]
  exact (hwtR k A hdiag hoff hsymm i).map_zero

private theorem hwtR_conj_hwtBaseEndK_term
    (i : B) {β δ : B →₀ ℕ}
    (hrefl : ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg β) j)
    (hδ : δ = weylReflNat A i β)
    (z : k ⊗[ℤ] posKostantExclDeg A i β)
    (v : hwtBaseChange k A hdiag hoff hsymm) :
    (hwtR k A hdiag hoff hsymm i)
        (hwtBaseEndK k A hdiag hoff hsymm β ((posKostantExclDegIncl A i β).baseChange k z)
          ((hwtR k A hdiag hoff hsymm i)⁻¹ v)) =
      hwtBaseEndK k A hdiag hoff hsymm δ
        ((posKostantExclDegWeylConjLinear A hdiag i (by
          rw [hδ, natToIntRootDeg_weylReflNat A hrefl])).baseChange k z) v := by
  have hcm := LinearMap.congr_fun (hwtBaseEndK_weylConj_comm k A hdiag hoff hsymm i (δ := δ)
    (by rw [hδ, natToIntRootDeg_weylReflNat A hrefl]) z) ((hwtR k A hdiag hoff hsymm i)⁻¹ v)
  simp only [mul_apply_eq_comp, LinearEquiv.coe_coe] at hcm
  have hcancel : hwtR k A hdiag hoff hsymm i ((hwtR k A hdiag hoff hsymm i)⁻¹ v) = v := by
    change hwtR k A hdiag hoff hsymm i ((hwtR k A hdiag hoff hsymm i).symm v) = v
    exact (hwtR k A hdiag hoff hsymm i).apply_symm_apply v
  rw [hcancel] at hcm
  exact hcm

/-- Conjugating `proUnipRep ... g` by `hwtR k ... i` for `g ∈ posKostantExclSubgroup A k i`
gives `proUnipRep ... (weylConjSeries ... g)`. -/
theorem hwtR_conj_proUnipRep_of_mem_excl (i : B) (g : PosKostantGroupLike A k)
    (hg : g ∈ posKostantExclSubgroup A k i) :
    hwtR k A hdiag hoff hsymm i * proUnipRep k A hdiag hoff hsymm g *
        (hwtR k A hdiag hoff hsymm i)⁻¹ =
      proUnipRep k A hdiag hoff hsymm (weylConjSeries A k hdiag hoff hsymm i g hg) := by
  classical
  apply LinearEquiv.toLinearMap_injective
  refine hwtBaseChange_linearMap_ext k A hdiag hoff hsymm fun γ' x' hx' ↦ ?_
  have hv' := tmul_mem_hwtBaseDeg k A hdiag hoff hsymm 1 hx'
  by_cases hbot' : hwtDeg A (fun _ ↦ 1) γ' = ⊥
  · have hx0 : x' = 0 := by
      apply Subtype.ext
      have h1 := (mem_hwtLatticeDeg_iff A hdiag hoff hsymm).mp hx'
      rwa [hbot', Submodule.mem_bot] at h1
    simp [hx0]
  · have hnonneg : ∀ j : B, 0 ≤ cartanAffineStep A i (natToIntRootDeg γ') j :=
      cartanAffineStep_nonneg_of_hwtDeg_ne_bot A hdiag hoff hsymm i hbot'
    let γ : B →₀ ℕ := (cartanAffineStep A i (natToIntRootDeg γ')).mapRange Int.toNat rfl
    have hγ : natToIntRootDeg γ = cartanAffineStep A i (natToIntRootDeg γ') := by
      ext r; simp only [γ, natToIntRootDeg_apply, Finsupp.mapRange_apply]
      exact Int.toNat_of_nonneg (hnonneg r)
    have hinv_mem : (hwtR k A hdiag hoff hsymm i)⁻¹ ((1 : k) ⊗ₜ[ℤ] x') ∈
        hwtBaseDeg k A hdiag hoff hsymm γ :=
      hwtR_inv_apply_mem_hwtBaseDeg k A hdiag hoff hsymm i hγ hv'
    change (hwtR k A hdiag hoff hsymm i).toLinearMap (proUnipRep k A hdiag hoff hsymm g
        ((hwtR k A hdiag hoff hsymm i)⁻¹ ((1 : k) ⊗ₜ[ℤ] x'))) =
      proUnipRep k A hdiag hoff hsymm (weylConjSeries A k hdiag hoff hsymm i g hg)
        ((1 : k) ⊗ₜ[ℤ] x')
    rw [proUnipRep_apply_of_mem_hwtBaseDeg k A hdiag hoff hsymm g hinv_mem,
      proUnipRep_apply_of_mem_hwtBaseDeg k A hdiag hoff hsymm _ hv',
      map_sum]
    let e : ∀ β : B →₀ ℕ, k ⊗[ℤ] posKostantExclDeg A i β := fun β ↦ Classical.choose (hg β)
    have he_spec : ∀ β, (posKostantExclDegIncl A i β).baseChange k (e β) = g.coeff β :=
      fun β ↦ Classical.choose_spec (hg β)
    have hL_term : ∀ β ∈ Finset.Iic γ,
        (hwtR k A hdiag hoff hsymm i).toLinearMap (hwtBaseEndK k A hdiag hoff hsymm β (g.coeff β)
          ((hwtR k A hdiag hoff hsymm i)⁻¹ ((1 : k) ⊗ₜ[ℤ] x'))) =
        if h : ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg β) j then
          hwtBaseEndK k A hdiag hoff hsymm (weylReflNat A i β)
            ((posKostantExclDegWeylConjLinear A hdiag i (by
              rw [natToIntRootDeg_weylReflNat A h])).baseChange k (e β)) ((1 : k) ⊗ₜ[ℤ] x')
        else 0 := fun β _ ↦ by
      rw [← he_spec β]
      by_cases hrefl : ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg β) j
      · rw [dite_eq_left hrefl]
        exact hwtR_conj_hwtBaseEndK_term k A hdiag hoff hsymm i hrefl rfl (e β)
          ((1 : k) ⊗ₜ[ℤ] x')
      · rw [dite_eq_right hrefl]
        exact hwtR_conj_hwtBaseEndK_eq_zero_of_not_refl_nonneg k A hdiag hoff hsymm i hrefl
          (e β) ((1 : k) ⊗ₜ[ℤ] x')
    have hR_term : ∀ δ ∈ Finset.Iic γ',
        hwtBaseEndK k A hdiag hoff hsymm δ
          ((weylConjSeries A k hdiag hoff hsymm i g hg).coeff δ) ((1 : k) ⊗ₜ[ℤ] x') =
        if h : ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg δ) j then
          hwtBaseEndK k A hdiag hoff hsymm δ
            ((posKostantExclDegWeylConjLinear A hdiag i (by
              rw [natToIntRootDeg_weylReflNat A h,
                cartanRootRefl_apply_self hdiag i])).baseChange k (e (weylReflNat A i δ)))
            ((1 : k) ⊗ₜ[ℤ] x')
        else 0 := fun δ _ ↦ by
      rw [weylConjSeries_coeff_apply]
      split_ifs with hrefl
      · rfl
      · simp
    rw [Finset.sum_congr rfl hL_term, Finset.sum_congr rfl hR_term]
    let S := (Finset.Iic γ).filter fun β ↦ ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg β) j
    let T := (Finset.Iic γ').filter fun δ ↦ ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg δ) j
    have hL_filt : ∑ β ∈ Finset.Iic γ,
          (if h : ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg β) j then
            hwtBaseEndK k A hdiag hoff hsymm (weylReflNat A i β)
              ((posKostantExclDegWeylConjLinear A hdiag i (by
                rw [natToIntRootDeg_weylReflNat A h])).baseChange k (e β)) ((1 : k) ⊗ₜ[ℤ] x')
          else 0) =
        ∑ β ∈ S,
          if h : ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg β) j then
            hwtBaseEndK k A hdiag hoff hsymm (weylReflNat A i β)
              ((posKostantExclDegWeylConjLinear A hdiag i (by
                rw [natToIntRootDeg_weylReflNat A h])).baseChange k (e β)) ((1 : k) ⊗ₜ[ℤ] x')
          else 0 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun β hβ hnot ↦ ?_
      simp only [S, Finset.mem_filter, not_and] at hnot
      rw [dite_eq_right (hnot hβ)]
    have hR_filt : ∑ δ ∈ Finset.Iic γ',
          (if h : ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg δ) j then
            hwtBaseEndK k A hdiag hoff hsymm δ
              ((posKostantExclDegWeylConjLinear A hdiag i (by
                rw [natToIntRootDeg_weylReflNat A h,
                  cartanRootRefl_apply_self hdiag i])).baseChange k (e (weylReflNat A i δ)))
              ((1 : k) ⊗ₜ[ℤ] x')
          else 0) =
        ∑ δ ∈ T,
          if h : ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg δ) j then
            hwtBaseEndK k A hdiag hoff hsymm δ
              ((posKostantExclDegWeylConjLinear A hdiag i (by
                rw [natToIntRootDeg_weylReflNat A h,
                  cartanRootRefl_apply_self hdiag i])).baseChange k (e (weylReflNat A i δ)))
              ((1 : k) ⊗ₜ[ℤ] x')
          else 0 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun δ hδ hnot ↦ ?_
      simp only [T, Finset.mem_filter, not_and] at hnot
      rw [dite_eq_right (hnot hδ)]
    rw [hL_filt, hR_filt]
    have hL_drop : ∀ β ∈ Finset.Iic γ, ∀ hrefl : ∀ j, 0 ≤ cartanRootRefl A i (natToIntRootDeg β) j,
        ¬ weylReflNat A i β ≤ γ' →
        hwtBaseEndK k A hdiag hoff hsymm (weylReflNat A i β)
          ((posKostantExclDegWeylConjLinear A hdiag i (by
            rw [natToIntRootDeg_weylReflNat A hrefl])).baseChange k (e β)) ((1 : k) ⊗ₜ[ℤ] x') = 0 :=
      fun β _ hrefl hnot ↦
        hwtBaseEndK_apply_eq_zero_of_not_le k A hdiag hoff hsymm hnot _ hv'
    have hR_drop : ∀ δ ∈ Finset.Iic γ', ∀ hrefl : ∀ j, 0 ≤ cartanRootRefl A i (natToIntRootDeg δ) j,
        ¬ weylReflNat A i δ ≤ γ →
        hwtBaseEndK k A hdiag hoff hsymm δ
          ((posKostantExclDegWeylConjLinear A hdiag i (by
            rw [natToIntRootDeg_weylReflNat A hrefl,
              cartanRootRefl_apply_self hdiag i])).baseChange k (e (weylReflNat A i δ)))
          ((1 : k) ⊗ₜ[ℤ] x') = 0 := by
      intro δ hδ hrefl hnot
      have hrefl_w : ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg (weylReflNat A i δ)) j := by
        rw [natToIntRootDeg_weylReflNat A hrefl, cartanRootRefl_apply_self hdiag i]
        intro j; rw [natToIntRootDeg_apply]; exact Int.natCast_nonneg _
      have hterm := hwtR_conj_hwtBaseEndK_term k A hdiag hoff hsymm i hrefl_w
        (weylReflNat_invol A hdiag hrefl).symm (e (weylReflNat A i δ)) ((1 : k) ⊗ₜ[ℤ] x')
      rw [← hterm, he_spec]
      rw [hwtBaseEndK_apply_eq_zero_of_not_le k A hdiag hoff hsymm hnot _ hinv_mem,
        (hwtR k A hdiag hoff hsymm i).map_zero]
    let S' := S.filter fun β ↦ weylReflNat A i β ≤ γ'
    let T' := T.filter fun δ ↦ weylReflNat A i δ ≤ γ
    have hS' : ∑ β ∈ S,
          (if h : ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg β) j then
            hwtBaseEndK k A hdiag hoff hsymm (weylReflNat A i β)
              ((posKostantExclDegWeylConjLinear A hdiag i (by
                rw [natToIntRootDeg_weylReflNat A h])).baseChange k (e β)) ((1 : k) ⊗ₜ[ℤ] x')
          else 0) =
        ∑ β ∈ S',
          (if h : ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg β) j then
            hwtBaseEndK k A hdiag hoff hsymm (weylReflNat A i β)
              ((posKostantExclDegWeylConjLinear A hdiag i (by
                rw [natToIntRootDeg_weylReflNat A h])).baseChange k (e β)) ((1 : k) ⊗ₜ[ℤ] x')
          else 0) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun β hβ hnot ↦ ?_
      have hβS := Finset.mem_filter.mp hβ
      rw [dite_eq_left hβS.2]
      simp only [S', Finset.mem_filter, not_and] at hnot
      exact hL_drop β hβS.1 hβS.2 (hnot hβ)
    have hT' : ∑ δ ∈ T,
          (if h : ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg δ) j then
            hwtBaseEndK k A hdiag hoff hsymm δ
              ((posKostantExclDegWeylConjLinear A hdiag i (by
                rw [natToIntRootDeg_weylReflNat A h,
                  cartanRootRefl_apply_self hdiag i])).baseChange k (e (weylReflNat A i δ)))
              ((1 : k) ⊗ₜ[ℤ] x')
          else 0) =
        ∑ δ ∈ T',
          (if h : ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg δ) j then
            hwtBaseEndK k A hdiag hoff hsymm δ
              ((posKostantExclDegWeylConjLinear A hdiag i (by
                rw [natToIntRootDeg_weylReflNat A h,
                  cartanRootRefl_apply_self hdiag i])).baseChange k (e (weylReflNat A i δ)))
              ((1 : k) ⊗ₜ[ℤ] x')
          else 0) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun δ hδ hnot ↦ ?_
      have hδT := Finset.mem_filter.mp hδ
      rw [dite_eq_left hδT.2]
      simp only [T', Finset.mem_filter, not_and] at hnot
      exact hR_drop δ hδT.1 hδT.2 (hnot hδ)
    rw [hS', hT']
    refine Finset.sum_nbij' (fun β ↦ weylReflNat A i β) (fun δ ↦ weylReflNat A i δ)
      ?_ ?_ ?_ ?_ ?_
    · intro β hβ
      simp only [S', S, T', T, Finset.mem_filter, Finset.mem_Iic] at hβ ⊢
      have hrefl := hβ.1.2
      have hnonneg_w : ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg (weylReflNat A i β)) j := by
        rw [natToIntRootDeg_weylReflNat A hrefl, cartanRootRefl_apply_self hdiag i]
        intro j; rw [natToIntRootDeg_apply]; exact Int.natCast_nonneg _
      have hinv : weylReflNat A i (weylReflNat A i β) = β := weylReflNat_invol A hdiag hrefl
      have hle' : weylReflNat A i (weylReflNat A i β) ≤ γ := by rw [hinv]; exact hβ.1.1
      exact ⟨⟨hβ.2, hnonneg_w⟩, hle'⟩
    · intro δ hδ
      simp only [S', S, T', T, Finset.mem_filter, Finset.mem_Iic] at hδ ⊢
      have hrefl := hδ.1.2
      have hnonneg_w : ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg (weylReflNat A i δ)) j := by
        rw [natToIntRootDeg_weylReflNat A hrefl, cartanRootRefl_apply_self hdiag i]
        intro j; rw [natToIntRootDeg_apply]; exact Int.natCast_nonneg _
      have hinv : weylReflNat A i (weylReflNat A i δ) = δ := weylReflNat_invol A hdiag hrefl
      have hle' : weylReflNat A i (weylReflNat A i δ) ≤ γ' := by rw [hinv]; exact hδ.1.1
      exact ⟨⟨hδ.2, hnonneg_w⟩, hle'⟩
    · intro β hβ
      simp only [S', S, Finset.mem_filter] at hβ
      exact weylReflNat_invol A hdiag hβ.1.2
    · intro δ hδ
      simp only [T', T, Finset.mem_filter] at hδ
      exact weylReflNat_invol A hdiag hδ.1.2
    · intro β hβ
      simp only [S', S, Finset.mem_filter] at hβ
      have hβ_refl : ∀ j, 0 ≤ cartanRootRefl A i (natToIntRootDeg β) j := hβ.1.2
      have hw_refl : ∀ j, 0 ≤ cartanRootRefl A i (natToIntRootDeg (weylReflNat A i β)) j := by
        rw [natToIntRootDeg_weylReflNat A hβ_refl, cartanRootRefl_apply_self hdiag i]
        intro j; rw [natToIntRootDeg_apply]; exact Int.natCast_nonneg _
      have hinv : weylReflNat A i (weylReflNat A i β) = β := weylReflNat_invol A hdiag hβ_refl
      rw [dite_eq_left hβ_refl, dite_eq_left hw_refl]
      have haux : ∀ (w : B →₀ ℕ) (hw : w = β)
          (h1 : natToIntRootDeg (weylReflNat A i β) = cartanRootRefl A i (natToIntRootDeg β))
          (h2 : natToIntRootDeg (weylReflNat A i β) = cartanRootRefl A i (natToIntRootDeg w)),
          (posKostantExclDegWeylConjLinear A hdiag i h1).baseChange k (e β) =
            (posKostantExclDegWeylConjLinear A hdiag i h2).baseChange k (e w) := by
        intro w hw h1 h2; subst hw; rfl
      rw [haux (weylReflNat A i (weylReflNat A i β)) hinv _ _]

/-- Conjugating `proUnipRep ... g` by `(hwtR k ... i)⁻¹` for `g ∈ posKostantExclSubgroup A k i`
equals `proUnipRep` of `torusConjSeries` of `weylConjSeries`. -/
theorem hwtR_inv_conj_proUnipRep_of_mem_excl [Fintype B] (i : B) (g : PosKostantGroupLike A k)
    (hg : g ∈ posKostantExclSubgroup A k i) :
    (hwtR k A hdiag hoff hsymm i)⁻¹ * proUnipRep k A hdiag hoff hsymm g *
        hwtR k A hdiag hoff hsymm i =
      proUnipRep k A hdiag hoff hsymm
        (torusConjSeries k A (Pi.mulSingle i (-1 : kˣ))
          (weylConjSeries A k hdiag hoff hsymm i g hg)) := by
  let neg1 : B → kˣ := Pi.mulSingle i (-1 : kˣ)
  have hsq : hwtR k A hdiag hoff hsymm i * hwtR k A hdiag hoff hsymm i =
      hwtT k A hdiag hoff hsymm neg1 :=
    hwtR_sq k A hdiag hoff hsymm i
  have hmul : neg1 * neg1 = 1 := by
    ext j; by_cases hj : j = i
    · subst hj; simp [neg1]
    · simp [neg1, hj]
  have hT_inv : (hwtT k A hdiag hoff hsymm neg1)⁻¹ = hwtT k A hdiag hoff hsymm neg1 := by
    rw [inv_eq_iff_mul_eq_one, ← hwtT_mul, hmul, hwtT_one]
  have hR_inv : (hwtR k A hdiag hoff hsymm i)⁻¹ =
      hwtT k A hdiag hoff hsymm neg1 * hwtR k A hdiag hoff hsymm i := by
    apply inv_eq_of_mul_eq_one_right
    calc hwtR k A hdiag hoff hsymm i *
          (hwtT k A hdiag hoff hsymm neg1 * hwtR k A hdiag hoff hsymm i)
        = hwtR k A hdiag hoff hsymm i *
            ((hwtR k A hdiag hoff hsymm i * hwtR k A hdiag hoff hsymm i) *
              hwtR k A hdiag hoff hsymm i) := by rw [← hsq]
      _ = (hwtR k A hdiag hoff hsymm i * hwtR k A hdiag hoff hsymm i) *
            (hwtR k A hdiag hoff hsymm i * hwtR k A hdiag hoff hsymm i) := by
          simp only [mul_assoc]
      _ = hwtT k A hdiag hoff hsymm neg1 * hwtT k A hdiag hoff hsymm neg1 := by rw [hsq]
      _ = 1 := by rw [← hwtT_mul, hmul, hwtT_one]
  have hR_eq : hwtR k A hdiag hoff hsymm i =
      (hwtR k A hdiag hoff hsymm i)⁻¹ * hwtT k A hdiag hoff hsymm neg1 := by
    rw [← hsq, ← mul_assoc, inv_mul_cancel, one_mul]
  calc (hwtR k A hdiag hoff hsymm i)⁻¹ * proUnipRep k A hdiag hoff hsymm g *
        hwtR k A hdiag hoff hsymm i
      = hwtT k A hdiag hoff hsymm neg1 *
          (hwtR k A hdiag hoff hsymm i * proUnipRep k A hdiag hoff hsymm g *
            (hwtR k A hdiag hoff hsymm i)⁻¹) *
          (hwtT k A hdiag hoff hsymm neg1)⁻¹ := by
        rw [hT_inv]
        conv_lhs =>
          lhs; lhs; rw [hR_inv]
        conv_lhs =>
          rhs; rw [hR_eq]
        simp only [mul_assoc]
    _ = proUnipRep k A hdiag hoff hsymm
          (torusConjSeries k A neg1 (weylConjSeries A k hdiag hoff hsymm i g hg)) := by
        rw [hwtR_conj_proUnipRep_of_mem_excl, hwtT_conj_proUnipRep]

private theorem hwtR_word_conj_hwtBaseEnd (l : List B) (u u' : TauCeti.serreKostantForm A)
    (hu : (u' : UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A)) =
      weylUEAEquivWord A l (u : UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A))) :
    ((l.map (hwtR k A hdiag hoff hsymm)).prod).toLinearMap * hwtBaseEnd k A hdiag hoff hsymm u =
      hwtBaseEnd k A hdiag hoff hsymm u' *
        ((l.map (hwtR k A hdiag hoff hsymm)).prod).toLinearMap := by
  induction l generalizing u' with
  | nil =>
    simp only [weylUEAEquivWord_nil] at hu
    have hu' : u' = u := Subtype.ext hu
    simp [hu']
    rfl
  | cons j l ih =>
    let u₁ : TauCeti.serreKostantForm A :=
      ⟨weylUEAEquivWord A l (u : UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A)),
        weylUEAEquivWord_mem_serreKostantForm A l u.2⟩
    have hstep := ih u₁ rfl
    have hj := hwtR_conj_hwtBaseEnd k A hdiag hoff hsymm j u₁ u' (by
      rw [hu, weylUEAEquivWord_cons, serreWeylUEAEquiv_def, serreWeylLieEquiv_def])
    simp only [List.map_cons, List.prod_cons]
    change (hwtR k A hdiag hoff hsymm j).toLinearMap *
        ((l.map (hwtR k A hdiag hoff hsymm)).prod).toLinearMap *
        hwtBaseEnd k A hdiag hoff hsymm u =
      hwtBaseEnd k A hdiag hoff hsymm u' *
        ((hwtR k A hdiag hoff hsymm j).toLinearMap *
          ((l.map (hwtR k A hdiag hoff hsymm)).prod).toLinearMap)
    rw [mul_assoc, hstep, ← mul_assoc, hj, mul_assoc]

private theorem hwtR_word_conj_hwtBaseGen_eq_hwtBaseDeg_mem
    {M : CoxeterMatrix B}
    (hM : ∀ j l, j ≠ l → M j l = match A j l * A l j with
      | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6 | _ => 0)
    (l : List B) (i : B)
    (hnd : ¬ M.toCoxeterSystem.IsRightDescent (M.toCoxeterSystem.wordProd l) i)
    (c : k) (n : ℕ) :
    ((l.map (hwtR k A hdiag hoff hsymm)).prod).toLinearMap *
        hwtBaseEndK k A hdiag hoff hsymm (n • Finsupp.single i 1)
          ((c ^ n) ⊗ₜ[ℤ] posKostantEPow A i n) =
      hwtBaseEndK k A hdiag hoff hsymm (n • wordRootNat A hdiag hoff hsymm hM l i)
        ((c ^ n) ⊗ₜ[ℤ] wordEPow A hdiag hoff hsymm hM l i hnd n) *
        ((l.map (hwtR k A hdiag hoff hsymm)).prod).toLinearMap := by
  rw [hwtBaseEndK_tmul, hwtBaseEndK_tmul, mul_smul_comm, smul_mul_assoc]
  congr 1
  exact hwtR_word_conj_hwtBaseEnd k A hdiag hoff hsymm l _ _ (by
    change ((wordEPow A hdiag hoff hsymm hM l i hnd n :
        posKostantDeg A (n • wordRootNat A hdiag hoff hsymm hM l i)) : SerreUEA A) =
      weylUEAEquivWord A l ((posKostantEPow A i n : posKostantDeg A (n • Finsupp.single i 1)) :
        SerreUEA A)
    exact (coe_wordEPow A hdiag hoff hsymm hM l i hnd n).trans
      (congrArg (weylUEAEquivWord A l) (coe_posKostantEPow A i n).symm))

/-- Conjugating `hwtX k ... i c` by a Weyl word `l` whose product has no right descent at `i`
equals `proUnipRep` of the positive real root series `wordExpX`. -/
theorem hwtR_word_conj_hwtX
    {M : CoxeterMatrix B}
    (hM : ∀ j l, j ≠ l → M j l = match A j l * A l j with
      | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6 | _ => 0)
    (l : List B) (i : B)
    (hnd : ¬ M.toCoxeterSystem.IsRightDescent (M.toCoxeterSystem.wordProd l) i)
    (c : k) :
    (l.map (hwtR k A hdiag hoff hsymm)).prod * hwtX k A hdiag hoff hsymm i c *
        ((l.map (hwtR k A hdiag hoff hsymm)).prod)⁻¹ =
      proUnipRep k A hdiag hoff hsymm
        (wordExpX A hdiag hoff hsymm hM k l i hnd c) := by
  classical
  apply LinearEquiv.toLinearMap_injective
  refine hwtBaseChange_linearMap_ext k A hdiag hoff hsymm fun γ x hx ↦ ?_
  have hv := tmul_mem_hwtBaseDeg k A hdiag hoff hsymm 1 hx
  let wOp := (l.map (hwtR k A hdiag hoff hsymm)).prod
  let wLin : Module.End k (hwtBaseChange k A hdiag hoff hsymm) := wOp.toLinearMap
  let xLin : Module.End k (hwtBaseChange k A hdiag hoff hsymm) :=
    (hwtX k A hdiag hoff hsymm i c).toLinearMap
  let δ := wordRootNat A hdiag hoff hsymm hM l i
  have hδ0 : δ ≠ 0 := (wordRootNat_pos A hdiag hoff hsymm hM hnd).ne'
  obtain ⟨j₀, hj₀⟩ := exists_wordRootNat_coord_pos A hdiag hoff hsymm hM hnd
  have hw_decomp : ∀ z : hwtBaseChange k A hdiag hoff hsymm,
      ∃ (S : Finset (B →₀ ℕ)) (f : (B →₀ ℕ) → hwtBaseChange k A hdiag hoff hsymm),
        (∀ μ ∈ S, f μ ∈ hwtBaseDeg k A hdiag hoff hsymm μ) ∧ z = ∑ μ ∈ S, f μ := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c' x' =>
      have _ := (isInternal_hwtLatticeDeg A hdiag hoff hsymm).chooseDecomposition
      refine ⟨(DirectSum.decompose (hwtLatticeDeg A hdiag hoff hsymm) x').support,
        fun μ ↦ c' ⊗ₜ[ℤ] (DirectSum.decompose (hwtLatticeDeg A hdiag hoff hsymm) x' μ).1,
        fun μ _ ↦ tmul_mem_hwtBaseDeg k A hdiag hoff hsymm c'
          (DirectSum.decompose (hwtLatticeDeg A hdiag hoff hsymm) x' μ).2, ?_⟩
      rw [← TensorProduct.tmul_sum, DirectSum.sum_support_decompose]
    | add u₁ u₂ hu₁ hu₂ =>
      obtain ⟨S₁, f₁, hf₁, h₁⟩ := hu₁
      obtain ⟨S₂, f₂, hf₂, h₂⟩ := hu₂
      refine ⟨S₁ ∪ S₂, fun μ ↦ (if μ ∈ S₁ then f₁ μ else 0) + (if μ ∈ S₂ then f₂ μ else 0),
        fun μ _ ↦ add_mem ?_ ?_, ?_⟩
      · split_ifs with h1
        · exact hf₁ μ h1
        · exact Submodule.zero_mem _
      · split_ifs with h2
        · exact hf₂ μ h2
        · exact Submodule.zero_mem _
      · rw [h₁, h₂, Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_filter]
          simp only [Finset.filter_mem_eq_inter, Finset.union_inter_cancel_left]
        · rw [← Finset.sum_filter]
          simp only [Finset.filter_mem_eq_inter, Finset.union_inter_cancel_right]
  obtain ⟨S, f, hf_deg, hf_eq⟩ := hw_decomp (wOp⁻¹ ((1 : k) ⊗ₜ[ℤ] x))
  let M₀ : ℕ := (S.sup fun μ ↦ μ i) + 1
  have hL_sum : wOp (hwtX k A hdiag hoff hsymm i c (wOp⁻¹ ((1 : k) ⊗ₜ[ℤ] x))) =
      ∑ n ∈ Finset.range M₀,
        wOp (hwtBaseEndK k A hdiag hoff hsymm (n • Finsupp.single i 1)
          ((c ^ n) ⊗ₜ[ℤ] posKostantEPow A i n) (wOp⁻¹ ((1 : k) ⊗ₜ[ℤ] x))) := by
    rw [hf_eq]
    have hsum1 : wLin (xLin (∑ μ ∈ S, f μ)) = ∑ μ ∈ S, wLin (xLin (f μ)) := by
      rw [map_sum, map_sum]
    have hsum2 : ∑ n ∈ Finset.range M₀,
          wLin (hwtBaseEndK k A hdiag hoff hsymm (n • Finsupp.single i 1)
            ((c ^ n) ⊗ₜ[ℤ] posKostantEPow A i n) (∑ μ ∈ S, f μ)) =
        ∑ n ∈ Finset.range M₀, ∑ μ ∈ S,
          wLin (hwtBaseEndK k A hdiag hoff hsymm (n • Finsupp.single i 1)
            ((c ^ n) ⊗ₜ[ℤ] posKostantEPow A i n) (f μ)) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_sum, map_sum]
    change wLin (xLin _) = ∑ n ∈ Finset.range M₀, wLin _
    rw [hsum1, hsum2]
    have hterm : ∀ μ ∈ S,
        hwtX k A hdiag hoff hsymm i c (f μ) =
          ∑ n ∈ Finset.range M₀,
            hwtBaseEndK k A hdiag hoff hsymm (n • Finsupp.single i 1)
              ((c ^ n) ⊗ₜ[ℤ] posKostantEPow A i n) (f μ) := fun μ hμ ↦ by
      rw [hwtX_apply_of_mem_hwtBaseDeg k A hdiag hoff hsymm i c (hf_deg μ hμ)]
      have hsub : Finset.range (μ i + 1) ⊆ Finset.range M₀ := by
        intro n hn
        rw [Finset.mem_range] at hn ⊢
        have hle : μ i ≤ S.sup fun μ ↦ μ i := Finset.le_sup (f := fun μ ↦ μ i) hμ
        omega
      have heq_f : ∀ n : ℕ,
          c ^ n • (hwtBaseEnd k A hdiag hoff hsymm
            ⟨Associative.dividedPower n (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)),
              TauCeti.dividedPower_serreE_mem A i n⟩) (f μ) =
          hwtBaseEndK k A hdiag hoff hsymm (n • Finsupp.single i 1)
            ((c ^ n) ⊗ₜ[ℤ] posKostantEPow A i n) (f μ) := fun n ↦ by
        rw [hwtBaseEndK_tmul, LinearMap.smul_apply]
        exact congrArg (fun u ↦ c ^ n • hwtBaseEnd k A hdiag hoff hsymm u (f μ))
          (Subtype.ext (coe_posKostantEPow A i n).symm)
      simp_rw [heq_f]
      refine Finset.sum_subset hsub fun n _ hnot ↦ ?_
      rw [Finset.mem_range] at hnot
      have hlt : μ i < n := by omega
      rw [hwtBaseEndK_tmul, LinearMap.smul_apply]
      have h0 : hwtBaseEnd k A hdiag hoff hsymm
          ⟨(posKostantEPow A i n).1.1,
            ((mem_posKostantSubring_iff A).mp (posKostantEPow A i n).1.2).1⟩ (f μ) = 0 := by
        refine hwtBaseEnd_apply_eq_zero_of_mem_hwtBaseDeg k A hdiag hoff hsymm
          (β := n • Finsupp.single i 1) _ ?_ ⟨i, by simp; omega⟩ (hf_deg μ hμ)
        have hdeg := (mem_posKostantDeg_iff A (n • Finsupp.single i 1)
          (posKostantEPow A i n).1).mp (posKostantEPow A i n).2
        simpa [coe_posKostantEPow] using hdeg
      rw [h0, smul_zero]
    have htermW : ∀ μ ∈ S,
        wLin (xLin (f μ)) =
          ∑ n ∈ Finset.range M₀,
            wLin (hwtBaseEndK k A hdiag hoff hsymm (n • Finsupp.single i 1)
              ((c ^ n) ⊗ₜ[ℤ] posKostantEPow A i n) (f μ)) := fun μ hμ ↦ by
      change wLin (hwtX k A hdiag hoff hsymm i c (f μ)) = _
      rw [hterm μ hμ, map_sum]
    rw [Finset.sum_congr rfl htermW, Finset.sum_comm]
  have hcomm_sum : (∑ n ∈ Finset.range M₀,
        wOp (hwtBaseEndK k A hdiag hoff hsymm (n • Finsupp.single i 1)
          ((c ^ n) ⊗ₜ[ℤ] posKostantEPow A i n) (wOp⁻¹ ((1 : k) ⊗ₜ[ℤ] x)))) =
      ∑ n ∈ Finset.range M₀,
        hwtBaseEndK k A hdiag hoff hsymm (n • δ)
          ((c ^ n) ⊗ₜ[ℤ] wordEPow A hdiag hoff hsymm hM l i hnd n) ((1 : k) ⊗ₜ[ℤ] x) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hcm := LinearMap.congr_fun
      (hwtR_word_conj_hwtBaseGen_eq_hwtBaseDeg_mem k A hdiag hoff hsymm hM l i hnd c n)
      (wOp⁻¹ ((1 : k) ⊗ₜ[ℤ] x))
    simp only [mul_apply_eq_comp, LinearEquiv.coe_coe] at hcm
    have hcancel : wOp (wOp⁻¹ ((1 : k) ⊗ₜ[ℤ] x)) = (1 : k) ⊗ₜ[ℤ] x := by
      change wOp (wOp.symm ((1 : k) ⊗ₜ[ℤ] x)) = (1 : k) ⊗ₜ[ℤ] x
      exact wOp.apply_symm_apply _
    rwa [hcancel] at hcm
  let N : ℕ := max M₀ (γ j₀ + 1)
  have hL_sumN : wOp (hwtX k A hdiag hoff hsymm i c (wOp⁻¹ ((1 : k) ⊗ₜ[ℤ] x))) =
      ∑ n ∈ Finset.range N,
        hwtBaseEndK k A hdiag hoff hsymm (n • δ)
          ((c ^ n) ⊗ₜ[ℤ] wordEPow A hdiag hoff hsymm hM l i hnd n) ((1 : k) ⊗ₜ[ℤ] x) := by
    rw [hL_sum, hcomm_sum]
    refine Finset.sum_subset (Finset.range_mono (le_max_left M₀ (γ j₀ + 1))) fun n _ hnot ↦ ?_
    rw [Finset.mem_range] at hnot
    have hm : M₀ ≤ n := by omega
    have hcm := LinearMap.congr_fun
      (hwtR_word_conj_hwtBaseGen_eq_hwtBaseDeg_mem k A hdiag hoff hsymm hM l i hnd c n)
      (wOp⁻¹ ((1 : k) ⊗ₜ[ℤ] x))
    simp only [mul_apply_eq_comp, LinearEquiv.coe_coe] at hcm
    have hcancel : wOp (wOp⁻¹ ((1 : k) ⊗ₜ[ℤ] x)) = (1 : k) ⊗ₜ[ℤ] x := by
      change wOp (wOp.symm ((1 : k) ⊗ₜ[ℤ] x)) = (1 : k) ⊗ₜ[ℤ] x
      exact wOp.apply_symm_apply _
    rw [hcancel] at hcm
    change (hwtBaseEndK k A hdiag hoff hsymm (n • δ)
        ((c ^ n) ⊗ₜ[ℤ] wordEPow A hdiag hoff hsymm hM l i hnd n)) ((1 : k) ⊗ₜ[ℤ] x) = 0
    rw [← hcm, hf_eq]
    change wLin ((hwtBaseEndK k A hdiag hoff hsymm (n • Finsupp.single i 1)
        ((c ^ n) ⊗ₜ[ℤ] posKostantEPow A i n)) (∑ μ ∈ S, f μ)) = 0
    rw [map_sum, map_sum]
    refine Finset.sum_eq_zero fun μ hμ ↦ ?_
    have hle_sup : μ i ≤ S.sup fun μ ↦ μ i := Finset.le_sup (f := fun μ ↦ μ i) hμ
    have hlt : μ i < n := by omega
    rw [hwtBaseEndK_tmul, LinearMap.smul_apply]
    have h0 : hwtBaseEnd k A hdiag hoff hsymm
        ⟨(posKostantEPow A i n).1.1,
          ((mem_posKostantSubring_iff A).mp (posKostantEPow A i n).1.2).1⟩ (f μ) = 0 := by
      refine hwtBaseEnd_apply_eq_zero_of_mem_hwtBaseDeg k A hdiag hoff hsymm
        (β := n • Finsupp.single i 1) _ ?_ ⟨i, by simp; omega⟩ (hf_deg μ hμ)
      have hdeg := (mem_posKostantDeg_iff A (n • Finsupp.single i 1)
        (posKostantEPow A i n).1).mp (posKostantEPow A i n).2
      simpa [coe_posKostantEPow] using hdeg
    rw [h0, smul_zero, map_zero]
  have hR_sumN : proUnipRep k A hdiag hoff hsymm
        (wordExpX A hdiag hoff hsymm hM k l i hnd c) ((1 : k) ⊗ₜ[ℤ] x) =
      ∑ n ∈ Finset.range N,
        hwtBaseEndK k A hdiag hoff hsymm (n • δ)
          ((c ^ n) ⊗ₜ[ℤ] wordEPow A hdiag hoff hsymm hM l i hnd n) ((1 : k) ⊗ₜ[ℤ] x) := by
    rw [proUnipRep_apply_of_mem_hwtBaseDeg k A hdiag hoff hsymm _ hv]
    let T := (Finset.range N).image (fun n : ℕ ↦ n • δ)
    have hfilt : ∑ β ∈ Finset.Iic γ,
          hwtBaseEndK k A hdiag hoff hsymm β
            ((wordExpX A hdiag hoff hsymm hM k l i hnd c).coeff β) ((1 : k) ⊗ₜ[ℤ] x) =
        ∑ β ∈ Finset.Iic γ ∩ T,
          hwtBaseEndK k A hdiag hoff hsymm β
            ((wordExpX A hdiag hoff hsymm hM k l i hnd c).coeff β) ((1 : k) ⊗ₜ[ℤ] x) := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun β hβ hnot ↦ ?_
      have hβ_not_T : β ∉ T := fun hT ↦ hnot (Finset.mem_inter.mpr ⟨hβ, hT⟩)
      by_cases hmult : ∃ n : ℕ, β = n • δ
      · obtain ⟨n, rfl⟩ := hmult
        exfalso; apply hβ_not_T
        rw [Finset.mem_image]
        refine ⟨n, Finset.mem_range.mpr ?_, rfl⟩
        have hle := (Finset.mem_Iic.mp hβ) j₀
        simp only [Finsupp.smul_apply, smul_eq_mul] at hle
        have h1 : 1 ≤ δ j₀ := hj₀
        have hn_le : n ≤ γ j₀ := by nlinarith
        omega
      · rw [wordExpX_coeff_of_not_exists A hdiag hoff hsymm hM k l i hnd c hmult,
          map_zero, LinearMap.zero_apply]
    have hT_ext : ∑ β ∈ Finset.Iic γ ∩ T,
          hwtBaseEndK k A hdiag hoff hsymm β
            ((wordExpX A hdiag hoff hsymm hM k l i hnd c).coeff β) ((1 : k) ⊗ₜ[ℤ] x) =
        ∑ β ∈ T,
          hwtBaseEndK k A hdiag hoff hsymm β
            ((wordExpX A hdiag hoff hsymm hM k l i hnd c).coeff β) ((1 : k) ⊗ₜ[ℤ] x) := by
      refine Finset.sum_subset Finset.inter_subset_right fun β hβ hnot ↦ ?_
      have hβ_not_Iic : ¬ β ≤ γ := fun hle ↦
        hnot (Finset.mem_inter.mpr ⟨Finset.mem_Iic.mpr hle, hβ⟩)
      rw [Finset.mem_image] at hβ
      obtain ⟨n, _, rfl⟩ := hβ
      rw [wordExpX_coeff_nsmul, hwtBaseEndK_tmul, LinearMap.smul_apply]
      have ⟨r, hr⟩ : ∃ r : B, γ r < (n • δ) r := by
        by_contra hnone; push Not at hnone; exact hβ_not_Iic hnone
      have h0 : hwtBaseEnd k A hdiag hoff hsymm
          ⟨(wordEPow A hdiag hoff hsymm hM l i hnd n).1.1,
            ((mem_posKostantSubring_iff A).mp
              (wordEPow A hdiag hoff hsymm hM l i hnd n).1.2).1⟩ ((1 : k) ⊗ₜ[ℤ] x) = 0 := by
        refine hwtBaseEnd_apply_eq_zero_of_mem_hwtBaseDeg k A hdiag hoff hsymm
          (β := n • δ) _ ?_ ⟨r, hr⟩ hv
        have hdeg := (mem_posKostantDeg_iff A (n • δ)
          (wordEPow A hdiag hoff hsymm hM l i hnd n).1).mp
            (wordEPow A hdiag hoff hsymm hM l i hnd n).2
        simpa [coe_wordEPow] using hdeg
      rw [h0, smul_zero]
    rw [hfilt, hT_ext, Finset.sum_image (by
      intro a _ b _ heq
      exact wordRootNat_nsmul_inj hδ0 heq)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [wordExpX_coeff_nsmul]
  exact hL_sumN.trans hR_sumN.symm

end WeylAndWordConj

end PosKostantGroupLike

end AlgebraicGeometry.Parahoric
