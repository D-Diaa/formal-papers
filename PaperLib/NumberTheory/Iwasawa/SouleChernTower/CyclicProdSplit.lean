/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicProdResolution

import Mathlib.Tactic.Ring

/-!
# Direct Cochain and Cohomology Splitting of `P_•(C) ⊗ B_•(H)`

Identifies the cochain complex `Hom_{k[C × H]}((P_•(C) ⊗ B_•(H))_•, k)` with tuples of
inhomogeneous cochains on `H` (`cyclicProdCochainEquiv`), and when `(Nat.card C : k) = 0`
splits its cohomology directly into `∀ n : Fin (d + 1), H^{d - n}(H, k)`
(`cyclicProdHomologyEquiv`) with explicit cocycle evaluation `cyclicProdHomologyEquiv_homologyπ`.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Rep groupCohomology
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicCohomologyRing
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicProdResolution

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicProdSplit

/-! ### Section 1: Generic Trivial-Coefficient Evaluation -/

section GenericAug

variable (k : Type) [CommRing k]

/-- Coefficient-sum augmentation `k[G] →ₗ[k] k` (`\label{def:sct-cps-aug}`). -/
@[expose] def maAugGen (G : Type) : MonoidAlgebra k G →ₗ[k] k :=
  (Finsupp.lsum k fun _ : G ↦ LinearMap.id) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

@[simp] lemma maAugGen_single (G : Type) (g : G) (r : k) :
    maAugGen k G (MonoidAlgebra.single g r) = r := by
  simp [maAugGen]

/-- Any `G`-equivariant map `free k G α ⟶ Rep.trivial k G k` evaluates on `single a m` by
multiplying by `maAugGen k G m` (`\label{lem:sct-cps-aug}`). -/
theorem trivial_hom_single_mul_gen {G α : Type} [Group G]
    (f : free k G α ⟶ Rep.trivial k G k) (a : α) (m : MonoidAlgebra k G) :
    f.hom (Finsupp.single a m) =
      maAugGen k G m * f.hom (Finsupp.single a (MonoidAlgebra.single 1 1)) := by
  induction m using MonoidAlgebra.induction_on with
  | of g₀ =>
    rw [MonoidAlgebra.of_apply]
    have hs : Finsupp.single a (MonoidAlgebra.single g₀ (1 : k)) =
        (free k G α).ρ g₀ (Finsupp.single a (MonoidAlgebra.single 1 1)) := by
      simp [Rep.free, Representation.ofMulAction_single]
    rw [hs, Rep.hom_comm_apply, maAugGen_single, Representation.trivial_apply, one_mul]
  | add _ _ h₁ h₂ => rw [Finsupp.single_add, map_add, h₁, h₂, map_add, add_mul]
  | smul _ _ hm =>
    rw [← Finsupp.smul_single, map_smul, hm, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

end GenericAug

/-! ### Section 2: Cochain and Cohomology Splitting of `cyclicProdResolution` -/

section ProdSplit

variable (k : Type) {C : Type} [CommRing k] [CommGroup C] [Fintype C]
  (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) (H : Type) [Group H]

/-- Cochain equivalence identifying `Hom_{k[C × H]}((P_•(C) ⊗ B_•(H))_d, k)` with tuples of
inhomogeneous cochains on `H` (`\label{def:sct-cps-split}`). -/
@[expose] def cyclicProdCochainEquiv (d : ℕ) :
    (((cyclicProdResolution k g hg H).complex.linearYonedaObj k
        (Rep.trivial k (C × H) k)).X d : Type) ≃ₗ[k]
      (∀ n : Fin (d + 1), (inhomogeneousCochains (Rep.trivial k H k)).X (d - n.val)) where
  toFun f n h := f.hom (Finsupp.single ⟨n, h⟩ (MonoidAlgebra.single 1 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun φ := freeLift k (C × H) (Rep.trivial k (C × H) k) fun ⟨n, h⟩ ↦ φ n h
  left_inv f := by
    let f' : free k (C × H) (ProdIdx H d) ⟶ Rep.trivial k (C × H) k := f
    change freeLift k (C × H) (Rep.trivial k (C × H) k) _ = f'
    exact free_ext _ _ _ _ _ fun ⟨n, h⟩ ↦ by simp [Rep.freeLift, f']; rfl
  right_inv φ := funext fun n ↦ funext fun h ↦ by
    change (freeLift k (C × H) (Rep.trivial k (C × H) k) _).hom _ = _
    simp [Rep.freeLift]

private lemma maAugGen_inlMA_perDiffElem (hcard : (Nat.card C : k) = 0) (r : ℕ) :
    maAugGen k (C × H) (inlMA k C H (perDiffElem k g r)) = 0 := by
  by_cases hr : Odd r
  · simp only [perDiffElem_of_odd k g hr, map_sub, inlMA_single, maAugGen_single, sub_self]
  · simp only [perDiffElem_of_even k g hr, map_sum, inlMA_single, maAugGen_single]
    simp [← Nat.card_eq_fintype_card, hcard]

theorem cyclicProdCochainEquiv_d (hcard : (Nat.card C : k) = 0) (d : ℕ)
    (f : ((cyclicProdResolution k g hg H).complex.linearYonedaObj k
      (Rep.trivial k (C × H) k)).X d) :
    (cyclicProdCochainEquiv k g hg H (d + 1)
        (((cyclicProdResolution k g hg H).complex.linearYonedaObj k
          (Rep.trivial k (C × H) k)).d d (d + 1) f)
        (Fin.last (d + 1)) = 0) ∧
    ∀ (r : Fin (d + 1)) (h : Fin (d + 1 - r.val) → H),
      cyclicProdCochainEquiv k g hg H (d + 1)
          (((cyclicProdResolution k g hg H).complex.linearYonedaObj k
            (Rep.trivial k (C × H) k)).d d (d + 1) f)
          r.castSucc h =
        (-1 : k) ^ r.val • inhomogeneousCochains.d (Rep.trivial k H k) (d - r.val)
          (cyclicProdCochainEquiv k g hg H d f r)
          (h ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ r.2)).symm) := by
  let f' : free k (C × H) (ProdIdx H d) ⟶ Rep.trivial k (C × H) k := f
  have hd_apply : ∀ (n : Fin (d + 2)) (h : Fin (d + 1 - n.val) → H),
      cyclicProdCochainEquiv k g hg H (d + 1)
        (((cyclicProdResolution k g hg H).complex.linearYonedaObj k
          (Rep.trivial k (C × H) k)).d d (d + 1) f) n h =
      f'.hom ((prodDiffH k g H d).hom (Finsupp.single ⟨n, h⟩ (MonoidAlgebra.single 1 1))) +
      f'.hom ((prodDiffV k C H d).hom (Finsupp.single ⟨n, h⟩ (MonoidAlgebra.single 1 1))) :=
    fun n h ↦ by
      have hd_eq := cyclicProdResolution_complex_d k g hg H d
      have h0 : cyclicProdCochainEquiv k g hg H (d + 1)
          (((cyclicProdResolution k g hg H).complex.linearYonedaObj k
            (Rep.trivial k (C × H) k)).d d (d + 1) f) n h =
          f'.hom ((prodDiff k g H d).hom (Finsupp.single ⟨n, h⟩ (MonoidAlgebra.single 1 1))) :=
        congrArg (fun (φ : free k (C × H) (ProdIdx H (d + 1)) ⟶ free k (C × H) (ProdIdx H d)) ↦
          f'.hom (φ.hom (Finsupp.single ⟨n, h⟩ (MonoidAlgebra.single 1 1)))) hd_eq
      rw [h0, prodDiff_eq_add]; exact map_add f'.hom _ _
  have hH_zero : ∀ (n : Fin (d + 2)) (h : Fin (d + 1 - n.val) → H),
      f'.hom ((prodDiffH k g H d).hom (Finsupp.single ⟨n, h⟩ (MonoidAlgebra.single 1 1))) = 0 :=
    fun n ↦ Fin.cases (motive := fun n : Fin (d + 2) ↦ ∀ h : Fin (d + 1 - n.val) → H,
        f'.hom ((prodDiffH k g H d).hom (Finsupp.single ⟨n, h⟩ (MonoidAlgebra.single 1 1))) = 0)
      (fun h ↦ by rw [prodDiffH_single_zero, map_zero])
      (fun r h ↦ by
        rw [prodDiffH_single_succ, trivial_hom_single_mul_gen,
          maAugGen_inlMA_perDiffElem k g H hcard, zero_mul]) n
  refine ⟨by funext h; rw [hd_apply, hH_zero, prodDiffV_single_last, map_zero, add_zero]; rfl,
    fun r h ↦ ?_⟩
  rw [hd_apply, hH_zero, zero_add, prodDiffV_single_castSucc, map_smul, map_add, map_sum]
  congr 1
  rw [trivial_hom_single_mul_gen, maAugGen_single, one_mul, inhomogeneousCochains.d_hom_apply]
  simp only [Representation.trivial_apply]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [trivial_hom_single_mul_gen, maAugGen_single, smul_eq_mul]; rfl

private def cyclicProdFwdZ (hcard : (Nat.card C : k) = 0) (d : ℕ) :
    (((cyclicProdResolution k g hg H).complex.linearYonedaObj k
        (Rep.trivial k (C × H) k)).cycles d : Type) →ₗ[k]
      ∀ n : Fin (d + 1), cocycles (Rep.trivial k H k) (d - n.val) where
  toFun z n := cocyclesMk (cyclicProdCochainEquiv k g hg H d
      (((cyclicProdResolution k g hg H).complex.linearYonedaObj k
        (Rep.trivial k (C × H) k)).iCycles d z) n) (by
    let P := (cyclicProdResolution k g hg H).complex.linearYonedaObj k (Rep.trivial k (C × H) k)
    have hz : P.d d (d + 1) (P.iCycles d z) = 0 := P.moduleCat_d_iCycles_apply d (d + 1) z
    have hstep := (cyclicProdCochainEquiv_d k g hg H hcard d (P.iCycles d z)).2 n
    funext h
    have h0 : (-1 : k) ^ n.val * inhomogeneousCochains.d (Rep.trivial k H k) (d - n.val)
        (cyclicProdCochainEquiv k g hg H d (P.iCycles d z) n) h = 0 := by
      have hc := hstep (h ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ n.2)))
      rw [hz, map_zero, Pi.zero_apply, smul_eq_mul] at hc
      have hcomp : (h ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ n.2))) ∘
          Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ n.2)).symm = h := funext fun _ ↦ rfl
      rw [hcomp] at hc; exact hc.symm
    have h1 := congrArg ((-1 : k) ^ n.val * ·) h0
    rw [← mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _), one_mul,
      mul_zero] at h1
    exact h1)
  map_add' x y := by
    funext n
    apply (inhomogeneousCochains (Rep.trivial k H k)).moduleCat_iCycles_injective (d - n.val)
    change (iCocycles (Rep.trivial k H k) (d - n.val)).hom (cocyclesMk _ _) =
      (iCocycles (Rep.trivial k H k) (d - n.val)).hom (cocyclesMk _ _ + cocyclesMk _ _)
    rw [map_add (iCocycles (Rep.trivial k H k) (d - n.val)).hom]
    change iCocycles _ _ (cocyclesMk _ _) =
      iCocycles _ _ (cocyclesMk _ _) + iCocycles _ _ (cocyclesMk _ _)
    rw [iCocycles_mk, iCocycles_mk, iCocycles_mk, map_add, map_add]; rfl
  map_smul' c x := by
    funext n
    apply (inhomogeneousCochains (Rep.trivial k H k)).moduleCat_iCycles_injective (d - n.val)
    simp only [RingHom.id_apply, Pi.smul_apply]
    change (iCocycles (Rep.trivial k H k) (d - n.val)).hom (cocyclesMk _ _) =
      (iCocycles (Rep.trivial k H k) (d - n.val)).hom (c • cocyclesMk _ _)
    rw [map_smul (iCocycles (Rep.trivial k H k) (d - n.val)).hom]
    change iCocycles _ _ (cocyclesMk _ _) = c • iCocycles _ _ (cocyclesMk _ _)
    rw [iCocycles_mk, iCocycles_mk, map_smul, map_smul]; rfl

private theorem cyclicProdFwdZ_iCocycles (hcard : (Nat.card C : k) = 0) (d : ℕ)
    (z : ((cyclicProdResolution k g hg H).complex.linearYonedaObj k
      (Rep.trivial k (C × H) k)).cycles d) (n : Fin (d + 1)) :
    iCocycles (Rep.trivial k H k) (d - n.val) (cyclicProdFwdZ k g hg H hcard d z n) =
      cyclicProdCochainEquiv k g hg H d
        (((cyclicProdResolution k g hg H).complex.linearYonedaObj k
          (Rep.trivial k (C × H) k)).iCycles d z) n := by
  dsimp only [cyclicProdFwdZ, LinearMap.coe_mk, AddHom.coe_mk]; rw [iCocycles_mk]

/-- Linear splitting of `H^d(Hom(P_•(C) ⊗ B_•(H), k))` into `∀ n, H^{d - n}(H, k)` when
`(Nat.card C : k) = 0` (`\label{thm:sct-cps-split}`). -/
def cyclicProdHomologyEquiv (hcard : (Nat.card C : k) = 0) (d : ℕ) :
    ((cyclicProdResolution k g hg H).complex.linearYonedaObj k
        (Rep.trivial k (C × H) k)).homology d ≃ₗ[k]
      ∀ n : Fin (d + 1), groupCohomology (Rep.trivial k H k) (d - n.val) := by
  let P := (cyclicProdResolution k g hg H).complex.linearYonedaObj k (Rep.trivial k (C × H) k)
  let B := inhomogeneousCochains (Rep.trivial k H k)
  let fwdZ := cyclicProdFwdZ k g hg H hcard d
  let toH : P.cycles d →ₗ[k]
      ∀ n : Fin (d + 1), groupCohomology (Rep.trivial k H k) (d - n.val) :=
    { toFun z n := π (Rep.trivial k H k) (d - n.val) (fwdZ z n)
      map_add' _ _ := by funext n; simp [map_add]
      map_smul' _ _ := by funext n; simp [map_smul] }
  have hker : LinearMap.ker (P.homologyπ d).hom = LinearMap.ker toH := by
    ext z; simp only [LinearMap.mem_ker]
    cases d with
    | zero =>
      have hp : (ComplexShape.up ℕ).prev 0 = (ComplexShape.up ℕ).prev 0 := rfl
      rw [P.moduleCat_homologyπ_eq_zero_iff hp]
      constructor
      · rintro ⟨u, hu⟩
        have h0 : P.d ((ComplexShape.up ℕ).prev 0) 0 = 0 := P.shape _ _ (by simp)
        have hz0 : P.iCycles 0 z = 0 := by
          have hi := congrArg (P.iCycles 0) hu.symm
          rwa [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i, h0] at hi
        funext n; fin_cases n
        have hfz : fwdZ z 0 = 0 := by
          apply B.moduleCat_iCycles_injective 0
          have hfi := cyclicProdFwdZ_iCocycles k g hg H hcard 0 z 0
          change iCocycles (Rep.trivial k H k) 0 (fwdZ z 0) = _ at hfi
          change iCocycles (Rep.trivial k H k) 0 (fwdZ z 0) = iCocycles (Rep.trivial k H k) 0 0
          rw [hfi, hz0, map_zero, map_zero]; rfl
        change π _ 0 (fwdZ z 0) = 0; rw [hfz, map_zero]
      · intro h
        have h0 : π (Rep.trivial k H k) 0 (fwdZ z 0) = 0 := congrFun h 0
        obtain ⟨u, hu⟩ := (B.moduleCat_homologyπ_eq_zero_iff hp (fwdZ z 0)).mp h0
        have hd0 : B.d ((ComplexShape.up ℕ).prev 0) 0 = 0 := B.shape _ _ (by simp)
        have hf0 : cyclicProdCochainEquiv k g hg H 0 (P.iCycles 0 z) 0 = 0 := by
          have hi := congrArg (iCocycles (Rep.trivial k H k) 0) hu.symm
          rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i, hd0] at hi
          exact (cyclicProdFwdZ_iCocycles k g hg H hcard 0 z 0).symm.trans hi
        refine ⟨0, P.moduleCat_iCycles_injective 0 ?_⟩
        rw [map_zero, map_zero]
        apply (cyclicProdCochainEquiv k g hg H 0).injective
        rw [map_zero]; funext n; fin_cases n; exact hf0.symm
    | succ m =>
      have hm : (ComplexShape.up ℕ).prev (m + 1) = m := CochainComplex.prev_nat_succ m
      rw [P.moduleCat_homologyπ_eq_zero_iff hm]
      constructor
      · rintro ⟨u, hu⟩
        have hi := congrArg (P.iCycles (m + 1)) hu
        rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i] at hi
        funext n
        change π (Rep.trivial k H k) (m + 1 - n.val) (fwdZ z n) = 0
        refine Fin.lastCases (motive := fun n : Fin (m + 2) ↦
            π (Rep.trivial k H k) (m + 1 - n.val) (fwdZ z n) = 0)
          (by
            have hf0 : iCocycles (Rep.trivial k H k) (m + 1 - (Fin.last (m + 1)).val)
                (fwdZ z (Fin.last (m + 1))) = 0 := by
              change iCocycles _ _ (cyclicProdFwdZ k g hg H hcard (m + 1) z (Fin.last (m + 1))) = 0
              rw [cyclicProdFwdZ_iCocycles, ← hi]
              exact (cyclicProdCochainEquiv_d k g hg H hcard m u).1
            have hfz : fwdZ z (Fin.last (m + 1)) = 0 :=
              B.moduleCat_iCycles_injective _ (hf0.trans (map_zero _).symm)
            rw [hfz, map_zero])
          (fun r ↦ by
            have hsub : m + 1 - r.castSucc.val = (m - r.val) + 1 :=
              Nat.succ_sub (Nat.le_of_lt_succ r.2)
            have hprev : (ComplexShape.up ℕ).prev (m + 1 - r.castSucc.val) = m - r.val := by
              rw [hsub]; exact CochainComplex.prev_nat_succ (m - r.val)
            rw [B.moduleCat_homologyπ_eq_zero_iff hprev]
            refine ⟨(-1 : k) ^ r.val • cyclicProdCochainEquiv k g hg H m u r,
              B.moduleCat_iCycles_injective _ ?_⟩
            rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i]
            change _ = iCocycles _ _ (cyclicProdFwdZ k g hg H hcard (m + 1) z r.castSucc)
            rw [cyclicProdFwdZ_iCocycles, ← hi]
            have hstep := (cyclicProdCochainEquiv_d k g hg H hcard m u).2 r
            funext x; rw [hstep x]
            have hdcast : ∀ (n' : ℕ) (hn' : (m - r.val) + 1 = n')
                (f₀ : (Fin (m - r.val) → H) → k) (y : Fin n' → H),
                B.d (m - r.val) n' f₀ y =
                  inhomogeneousCochains.d (Rep.trivial k H k) (m - r.val) f₀
                    (y ∘ Fin.cast hn') := by
              rintro _ rfl f₀ y; rw [inhomogeneousCochains.d_def]; rfl
            rw [map_smul, Pi.smul_apply]
            exact congrArg ((-1 : k) ^ r.val • ·)
              (hdcast (m + 1 - r.castSucc.val) hsub.symm
                (cyclicProdCochainEquiv k g hg H m u r) x)) n
      · intro h
        have hlast : cyclicProdCochainEquiv k g hg H (m + 1)
            (P.iCycles (m + 1) z) (Fin.last (m + 1)) = 0 := by
          have hp0 := congrFun h (Fin.last (m + 1))
          have hsub0 : m + 1 - (Fin.last (m + 1)).val = 0 := by simp
          have h0 : ∀ (n' : ℕ) (hn' : n' = 0) (c : cocycles (Rep.trivial k H k) n'),
              π (Rep.trivial k H k) n' c = 0 → iCocycles (Rep.trivial k H k) n' c = 0 := by
            rintro _ rfl c hc
            have hp : (ComplexShape.up ℕ).prev 0 = (ComplexShape.up ℕ).prev 0 := rfl
            obtain ⟨w, hw⟩ := (B.moduleCat_homologyπ_eq_zero_iff hp c).mp hc
            have hd0 : B.d ((ComplexShape.up ℕ).prev 0) 0 = 0 := B.shape _ _ (by simp)
            have hi := congrArg (iCocycles (Rep.trivial k H k) 0) hw.symm
            rwa [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i, hd0] at hi
          have hi := h0 _ hsub0 (cyclicProdFwdZ k g hg H hcard (m + 1) z (Fin.last (m + 1))) hp0
          rwa [cyclicProdFwdZ_iCocycles] at hi
        have hpre : ∀ r : Fin (m + 1), ∃ u : (Fin (m - r.val) → H) → k,
            ∀ x : Fin (m + 1 - r.val) → H,
              (-1 : k) ^ r.val • inhomogeneousCochains.d (Rep.trivial k H k) (m - r.val) u
                (x ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ r.2)).symm) =
              cyclicProdCochainEquiv k g hg H (m + 1) (P.iCycles (m + 1) z) r.castSucc x :=
          fun r ↦ by
            have hsub : m + 1 - r.castSucc.val = (m - r.val) + 1 :=
              Nat.succ_sub (Nat.le_of_lt_succ r.2)
            have hprev : (ComplexShape.up ℕ).prev (m + 1 - r.castSucc.val) = m - r.val := by
              rw [hsub]; exact CochainComplex.prev_nat_succ (m - r.val)
            obtain ⟨w, hw⟩ := (B.moduleCat_homologyπ_eq_zero_iff hprev
              (fwdZ z r.castSucc)).mp (congrFun h r.castSucc)
            refine ⟨(-1 : k) ^ r.val • w, fun x ↦ ?_⟩
            have hi := congrArg (iCocycles (Rep.trivial k H k) (m + 1 - r.castSucc.val)) hw
            rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i] at hi
            change B.d _ _ w =
              iCocycles _ _ (cyclicProdFwdZ k g hg H hcard (m + 1) z r.castSucc) at hi
            rw [cyclicProdFwdZ_iCocycles] at hi
            have hdcast : ∀ (n' : ℕ) (hn' : (m - r.val) + 1 = n')
                (f₀ : (Fin (m - r.val) → H) → k) (y : Fin n' → H),
                B.d (m - r.val) n' f₀ y =
                  inhomogeneousCochains.d (Rep.trivial k H k) (m - r.val) f₀
                    (y ∘ Fin.cast hn') := by
              rintro _ rfl f₀ y; rw [inhomogeneousCochains.d_def]; rfl
            rw [map_smul, Pi.smul_apply, smul_smul, ← pow_add, ← two_mul,
              Even.neg_one_pow (even_two_mul _), one_smul]
            exact (hdcast (m + 1 - r.castSucc.val) hsub.symm w x).symm.trans (congrFun hi x)
        let u : P.X m := (cyclicProdCochainEquiv k g hg H m).symm fun r ↦ (hpre r).choose
        refine ⟨u, P.moduleCat_iCycles_injective (m + 1) ?_⟩
        rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i]
        apply (cyclicProdCochainEquiv k g hg H (m + 1)).injective
        funext n
        refine Fin.lastCases (motive := fun n : Fin (m + 2) ↦
            cyclicProdCochainEquiv k g hg H (m + 1) (P.d m (m + 1) u) n =
              cyclicProdCochainEquiv k g hg H (m + 1) (P.iCycles (m + 1) z) n)
          ((cyclicProdCochainEquiv_d k g hg H hcard m u).1.trans hlast.symm)
          (fun r ↦ by
            funext x; rw [(cyclicProdCochainEquiv_d k g hg H hcard m u).2 r x]
            have hu : cyclicProdCochainEquiv k g hg H m u r = (hpre r).choose := by
              dsimp [u]; rw [LinearEquiv.apply_symm_apply]
            rw [hu]; exact (hpre r).choose_spec x) n
  have hsurj : Function.Surjective toH := by
    intro β
    have hlift : ∀ n : Fin (d + 1),
        ∃ c : cocycles (Rep.trivial k H k) (d - n.val),
          π (Rep.trivial k H k) (d - n.val) c = β n :=
      fun n ↦ B.moduleCat_homologyπ_surjective (d - n.val) (β n)
    let f : P.X d :=
      (cyclicProdCochainEquiv k g hg H d).symm fun n ↦ iCocycles _ (d - n.val) (hlift n).choose
    have hf : P.d d (d + 1) f = 0 := by
      apply (cyclicProdCochainEquiv k g hg H (d + 1)).injective
      rw [map_zero]; funext n
      refine Fin.lastCases (motive := fun n : Fin (d + 2) ↦
          cyclicProdCochainEquiv k g hg H (d + 1) (P.d d (d + 1) f) n = 0)
        (cyclicProdCochainEquiv_d k g hg H hcard d f).1
        (fun r ↦ by
          funext x; rw [(cyclicProdCochainEquiv_d k g hg H hcard d f).2 r x]
          have hfr : cyclicProdCochainEquiv k g hg H d f r =
              iCocycles _ (d - r.val) (hlift r).choose := by
            dsimp [f]; rw [LinearEquiv.apply_symm_apply]
          have hd0 : inhomogeneousCochains.d (Rep.trivial k H k) (d - r.val)
              (iCocycles _ (d - r.val) (hlift r).choose) = 0 := by
            rw [← inhomogeneousCochains.d_def]
            exact B.moduleCat_d_iCycles_apply (d - r.val) (d - r.val + 1) (hlift r).choose
          rw [hfr, hd0]; change (-1 : k) ^ r.val • (0 : k) = 0; simp) n
    let z : P.cycles d := P.cyclesMk f (d + 1) (by simp) hf
    refine ⟨z, funext fun n ↦ ?_⟩
    change π (Rep.trivial k H k) (d - n.val) (fwdZ z n) = β n
    have hfz : fwdZ z n = (hlift n).choose := by
      apply B.moduleCat_iCycles_injective (d - n.val)
      change iCocycles _ _ (cyclicProdFwdZ k g hg H hcard d z n) = _
      rw [cyclicProdFwdZ_iCocycles]
      have hiz : P.iCycles d z = f := P.i_cyclesMk f (d + 1) (by simp) hf
      rw [hiz]; dsimp [f]; rw [LinearEquiv.apply_symm_apply]
    rw [hfz]; exact (hlift n).choose_spec
  let qEquiv1 := (P.homologyπ d).hom.quotKerEquivOfSurjective (P.moduleCat_homologyπ_surjective d)
  let qEquiv2 := toH.quotKerEquivOfSurjective hsurj
  exact (qEquiv1.symm.trans (Submodule.quotEquivOfEq _ _ hker)).trans qEquiv2

theorem cyclicProdHomologyEquiv_homologyπ (hcard : (Nat.card C : k) = 0) (d : ℕ)
    (z : ((cyclicProdResolution k g hg H).complex.linearYonedaObj k
      (Rep.trivial k (C × H) k)).cycles d) (n : Fin (d + 1)) :
    ∃ hcoc : inhomogeneousCochains.d (Rep.trivial k H k) (d - n.val)
        (cyclicProdCochainEquiv k g hg H d
          (((cyclicProdResolution k g hg H).complex.linearYonedaObj k
            (Rep.trivial k (C × H) k)).iCycles d z) n) = 0,
      cyclicProdHomologyEquiv k g hg H hcard d
        (((cyclicProdResolution k g hg H).complex.linearYonedaObj k
          (Rep.trivial k (C × H) k)).homologyπ d z) n =
        π (Rep.trivial k H k) (d - n.val) (cocyclesMk _ hcoc) := by
  let P := (cyclicProdResolution k g hg H).complex.linearYonedaObj k (Rep.trivial k (C × H) k)
  refine ⟨?_, ?_⟩
  · have hz : P.d d (d + 1) (P.iCycles d z) = 0 := P.moduleCat_d_iCycles_apply d (d + 1) z
    have hstep := (cyclicProdCochainEquiv_d k g hg H hcard d (P.iCycles d z)).2 n
    funext h
    have hc := hstep (h ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ n.2)))
    rw [hz, map_zero, Pi.zero_apply, smul_eq_mul] at hc
    have hcomp : (h ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ n.2))) ∘
        Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ n.2)).symm = h := funext fun _ ↦ rfl
    rw [hcomp] at hc
    have h1 := congrArg ((-1 : k) ^ n.val * ·) hc.symm
    rw [← mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _), one_mul,
      Pi.zero_apply, mul_zero] at h1
    exact h1
  · unfold cyclicProdHomologyEquiv
    dsimp only [LinearEquiv.trans_apply]
    have h1 : (((P.homologyπ d).hom.quotKerEquivOfSurjective
        (P.moduleCat_homologyπ_surjective d)).symm ((P.homologyπ d) z)) =
        Submodule.Quotient.mk z := by
      apply ((P.homologyπ d).hom.quotKerEquivOfSurjective
        (P.moduleCat_homologyπ_surjective d)).injective
      rw [LinearEquiv.apply_symm_apply]; rfl
    rw [h1]; rfl

end ProdSplit

/-! ### Section 3: Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witness for `CyclicProdSplit`: `maAugGen` evaluates `single 1 1` to `1` on `ZMod 2`. -/
theorem ground_and_sharpness_cyclicProdSplit :
    maAugGen (ZMod 2) (Multiplicative (ZMod 2)) (MonoidAlgebra.single 1 1) = 1 :=
  maAugGen_single (ZMod 2) (Multiplicative (ZMod 2)) 1 1

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicProdSplit
