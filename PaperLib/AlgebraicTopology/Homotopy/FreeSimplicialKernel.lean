/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import PaperLib.AlgebraicTopology.EilenbergMacLane.DoldKanModel
public import TauCeti.AlgebraicTopology.Singular.Basic

import all PaperLib.AlgebraicTopology.EilenbergMacLane.DoldKanModel
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
import PaperLib.AlgebraicTopology.SimplicialSet.SingularHomologyBridge

/-!
# Augmented-Kernel Functor and Low-Degree Homology of Dold--Kan `K(A, m)` Spaces

Constructs the canonical augmented-kernel functor `kerFreeF : ModuleCat ℤ ⥤ ModuleCat ℤ` sending
`M ↦ ker(ℤ[M] ↠ ℤ ⊞ M)` (the kernel of `[x] ↦ (1, x)`), proves its exact homology profile on
Dold--Kan simplicial abelian groups `S = Γ(B[m])` (`m ≥ 1`), and deduces the degree-`0`,
low-degree (`0 < q < m`), and bottom-degree (`q = m`) integral homology behavior of the
functorial Dold--Kan Eilenberg--Mac Lane space `K(A, m)` under the power map `[k]_*`:

1. **Augmented-Kernel Functor (`kerFreeF`)**: natural short exact sequence
   `0 ⟶ kerFree(M) ⟶ ℤ[M] ⟶ ℤ ⊞ M ⟶ 0` on `ModuleCat.{0} ℤ` (`kerFreeSC_shortExact`).
2. **Column Homology Profile (`kerFree_doldKan_homology_profile`)**: for `S = Γ(B[m])` (`m ≥ 1`),
   `H_q(C_alt(kerFree(S))) = 0` for every `q ≤ m`, while
   `H_q(C_alt(kerFree(S))) ≅ H_q(C_alt(ℤ[S]))` for every `q > m` (which further identifies with
   `H_q(K(B, m); ℤ)` via `doldKanFreeHomologyIso`).
3. **Low- and Bottom-Degree Power-Map Actions**:
   - `doldKanMap_zpow_homology_zero`: `[k]_* = id` on `H_0(K(A, m); ℤ)`.
   - `subsingleton_singularHomology_doldKanSpace_of_lt`: `H_q(K(A, m); ℤ) = 0` for `0 < q < m`.
   - `doldKanMap_zpow_homology_self`: `[k]_* = k • id` on `H_m(K(A, m); ℤ)`.

## References

* A. Dold and D. Puppe, *Ann. Inst. Fourier* **11** (1961), 201–312, Section 2.
* S. Eilenberg and S. Mac Lane, *Ann. of Math.* (2) **58** (1953), 55–106; **60** (1954), 49–139.
* J.-P. Serre, *Ann. of Math.* (2) **58** (1953), 258–294.
-/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicTopology
open scoped Simplicial Topology Topology.Homotopy

namespace PaperLib.AlgebraicTopology.Homotopy.FreeSimplicialKernel

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

private abbrev R₀ : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-! ### 1. Augmented-Kernel Functor `kerFreeF` and Natural Short Exact Sequence -/

private lemma modHom_add_apply {M N : ModuleCat.{0} ℤ} (f g : M ⟶ N) (x : M) :
    (f + g) x = f x + g x := rfl

private lemma modHom_zsmul_apply {M N : ModuleCat.{0} ℤ} (c : ℤ) (f : M ⟶ N) (x : M) :
    (c • f) x = c • f x := by
  induction c using Int.induction_on with
  | zero => simp
  | succ n _ => simp [add_zsmul]
  | pred n _ => simp [sub_zsmul]

private lemma modHom_sum_apply {ι : Type*} {M N : ModuleCat.{0} ℤ}
    (s : Finset ι) (f : ι → (M ⟶ N)) (x : M) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha _ => simp [Finset.sum_cons]

private lemma sum_zsmul_eq {ι : Type*} {G : Type*} [AddCommGroup G]
    (s : Finset ι) (c : ι → ℤ) (x : G) :
    (∑ i ∈ s, c i) • x = ∑ i ∈ s, c i • x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, add_zsmul, ih]

private lemma sum_neg_one_pow_fin (d : ℕ) :
    (∑ i : Fin (d + 2), (-1 : ℤ) ^ (i : ℕ)) = if Even (d + 1) then 1 else 0 := by
  induction d with
  | zero => simp [Fin.sum_univ_two]
  | succ d ih =>
    rw [Fin.sum_univ_castSucc,
      show (∑ i : Fin (d + 2), (-1 : ℤ) ^ (i.castSucc : ℕ)) =
        ∑ i : Fin (d + 2), (-1 : ℤ) ^ (i : ℕ) from Finset.sum_congr rfl fun _ _ ↦ rfl,
      ih, Fin.val_last]
    by_cases hd : Even (d + 1)
    · have hne : ¬ Even (d + 2) := by rw [Nat.even_add_one]; exact not_not.2 hd
      simp [hd, hne, show (-1 : ℤ) ^ (d + 2) = -1 by rw [pow_succ, hd.neg_one_pow]; ring]
    · have he : Even (d + 2) := by rw [Nat.even_add_one]; exact hd
      simp [hd, he, he.neg_one_pow]

/-- The free-`ℤ`-module functor `M ↦ ℤ[M]` on `ModuleCat.{0} ℤ`. -/
abbrev freeIntF : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ :=
  forget (ModuleCat.{0} ℤ) ⋙ sigmaConst.obj (ModuleCat.of ℤ ℤ)

/-- The biproduct functor `M ↦ ℤ ⊞ M` on `ModuleCat.{0} ℤ`. -/
abbrev constBiprodF : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ where
  obj M := ModuleCat.of ℤ ℤ ⊞ M
  map f := biprod.map (𝟙 (ModuleCat.of ℤ ℤ)) f
  map_id _ := by apply biprod.hom_ext <;> simp
  map_comp _ _ := by apply biprod.hom_ext <;> simp

/-- Natural epimorphism `ℤ[M] ⟶ ℤ ⊞ M` sending `[x]` to `(1, x)`. -/
def augPlusEvalNT : freeIntF ⟶ constBiprodF where
  app M := Sigma.desc (f := fun _ : (forget (ModuleCat.{0} ℤ)).obj M ↦ R₀) fun x ↦
    biprod.lift (𝟙 R₀) (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ M x))
  naturality M N f := Sigma.hom_ext _ _ fun x ↦ by
    dsimp only [freeIntF, constBiprodF, Functor.comp_obj, Functor.comp_map,
      sigmaConst_obj_obj, sigmaConst_obj_map]
    rw [Sigma.ι_comp_map'_assoc, Category.id_comp, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc]
    apply biprod.hom_ext
    · simp
    · simp only [biprod.lift_snd]
      exact ModuleCat.hom_ext <| LinearMap.ext fun c ↦ by simp [LinearMap.toSpanSingleton_apply]

private lemma epi_augPlusEval (M : ModuleCat.{0} ℤ) : Epi (augPlusEvalNT.app M) := by
  rw [ModuleCat.epi_iff_surjective]; intro y
  let a : ℤ := (biprod.fst (X := R₀) (Y := M)) y
  let m : M := (biprod.snd (X := R₀) (Y := M)) y
  let u : freeIntF.obj M :=
    Sigma.ι (fun _ : (forget (ModuleCat.{0} ℤ)).obj M ↦ R₀) (0 : M) (a - 1) +
    Sigma.ι (fun _ : (forget (ModuleCat.{0} ℤ)).obj M ↦ R₀) m (1 : ℤ)
  refine ⟨u, ?_⟩
  have hfst : (biprod.fst (X := R₀) (Y := M)) (augPlusEvalNT.app M u) = a := by
    dsimp only [u]; rw [map_add, map_add]
    change (Sigma.ι (fun _ : (forget (ModuleCat.{0} ℤ)).obj M ↦ R₀) (0 : M) ≫
      augPlusEvalNT.app M ≫ biprod.fst) (a - 1) +
      (Sigma.ι (fun _ : (forget (ModuleCat.{0} ℤ)).obj M ↦ R₀) m ≫
      augPlusEvalNT.app M ≫ biprod.fst) (1 : ℤ) = a
    simp only [augPlusEvalNT, Sigma.ι_comp_desc_assoc, biprod.lift_fst, ConcreteCategory.id_apply]
    omega
  have hsnd : (biprod.snd (X := R₀) (Y := M)) (augPlusEvalNT.app M u) = m := by
    dsimp only [u]; rw [map_add, map_add]
    change (Sigma.ι (fun _ : (forget (ModuleCat.{0} ℤ)).obj M ↦ R₀) (0 : M) ≫
      augPlusEvalNT.app M ≫ biprod.snd) (a - 1) +
      (Sigma.ι (fun _ : (forget (ModuleCat.{0} ℤ)).obj M ↦ R₀) m ≫
      augPlusEvalNT.app M ≫ biprod.snd) (1 : ℤ) = m
    simp only [augPlusEvalNT, Sigma.ι_comp_desc_assoc, biprod.lift_snd,
      LinearMap.toSpanSingleton_zero, ModuleCat.ofHom_zero, ModuleCat.hom_zero,
      LinearMap.zero_apply, ConcreteCategory.hom_ofHom, LinearMap.toSpanSingleton_apply, zero_add]
    exact @one_smul ℤ _ _ M.isModule.toMulAction m
  have htot (z : (R₀ ⊞ M : ModuleCat.{0} ℤ)) :
      z = (biprod.inl (X := R₀) (Y := M)) ((biprod.fst (X := R₀) (Y := M)) z) +
        (biprod.inr (X := R₀) (Y := M)) ((biprod.snd (X := R₀) (Y := M)) z) := by
    have h := ConcreteCategory.congr_hom (biprod.total (X := R₀) (Y := M)) z
    rw [modHom_add_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      ConcreteCategory.id_apply] at h
    exact h.symm
  rw [htot (augPlusEvalNT.app M u), htot y, hfst, hsnd]

private lemma isIso_augPlusEval_of_isZero {M : ModuleCat.{0} ℤ} (hM : IsZero M) :
    IsIso (augPlusEvalNT.app M) := by
  have : Epi (augPlusEvalNT.app M) := epi_augPlusEval M
  have hsub : Subsingleton M := ModuleCat.subsingleton_of_isZero hM
  let s : R₀ ⟶ freeIntF.obj M :=
    Sigma.ι (fun _ : (forget (ModuleCat.{0} ℤ)).obj M ↦ R₀) (0 : M)
  let r : freeIntF.obj M ⟶ R₀ :=
    Sigma.desc (f := fun _ : (forget (ModuleCat.{0} ℤ)).obj M ↦ R₀) fun _ ↦ 𝟙 R₀
  have hrs : r ≫ s = 𝟙 (freeIntF.obj M) := Sigma.hom_ext _ _ fun x ↦ by
    dsimp only [r, s, freeIntF, Functor.comp_obj, sigmaConst_obj_obj]
    rw [Sigma.ι_comp_desc_assoc, Category.id_comp, Category.comp_id, @Subsingleton.elim _ hsub x 0]
  have hmono : Mono (augPlusEvalNT.app M) := by
    rw [ModuleCat.mono_iff_injective]; intro u v huv
    have hc : augPlusEvalNT.app M ≫ biprod.fst (X := R₀) (Y := M) = r :=
      Sigma.hom_ext _ _ fun _ ↦ by
        dsimp only [augPlusEvalNT, r]
        rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, biprod.lift_fst]
    have hfst : r u = r v := by
      have h1 := congrArg (biprod.fst (X := R₀) (Y := M)) huv
      change (augPlusEvalNT.app M ≫ biprod.fst (X := R₀) (Y := M)) u =
        (augPlusEvalNT.app M ≫ biprod.fst (X := R₀) (Y := M)) v at h1
      rwa [hc] at h1
    have hu : s (r u) = u := by change (r ≫ s) u = u; rw [hrs]; rfl
    have hv : s (r v) = v := by change (r ≫ s) v = v; rw [hrs]; rfl
    rw [← hu, ← hv, hfst]
  exact isIso_of_mono_of_epi _

/-- The augmented-kernel functor `M ↦ ker(ℤ[M] ↠ ℤ ⊞ M)` on `ModuleCat.{0} ℤ`. -/
def kerFreeF : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ where
  obj M := kernel (augPlusEvalNT.app M)
  map f := kernel.lift (augPlusEvalNT.app _)
    (kernel.ι (augPlusEvalNT.app _) ≫ freeIntF.map f) (by
      rw [Category.assoc, augPlusEvalNT.naturality, kernel.condition_assoc, zero_comp])
  map_id M := (cancel_mono (kernel.ι (augPlusEvalNT.app M))).1 (by
    rw [kernel.lift_ι, Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id])
  map_comp f g := (cancel_mono (kernel.ι (augPlusEvalNT.app _))).1 (by
    simp only [kernel.lift_ι, Category.assoc, kernel.lift_ι_assoc, Functor.map_comp])

/-- Natural inclusion `kerFreeF ⟶ freeIntF`. -/
def kerFreeInclNT : kerFreeF ⟶ freeIntF where
  app M := kernel.ι (augPlusEvalNT.app M)
  naturality _ _ _ := by simp [kerFreeF]

/-- Composition of `kerFreeInclNT` and `augPlusEvalNT` vanishes. -/
@[simp]
theorem kerFreeInclNT_app_comp_augPlusEvalNT_app (M : ModuleCat.{0} ℤ) :
    kerFreeInclNT.app M ≫ augPlusEvalNT.app M = 0 :=
  kernel.condition (augPlusEvalNT.app M)

/-- Naturality of `kerFreeInclNT`. -/
theorem kerFreeF_map_comp_kerFreeInclNT {M N : ModuleCat.{0} ℤ} (f : M ⟶ N) :
    kerFreeF.map f ≫ kerFreeInclNT.app N = kerFreeInclNT.app M ≫ freeIntF.map f :=
  kerFreeInclNT.naturality f

/-- `kerFreeF` sends zero modules to zero modules. -/
theorem isZero_kerFreeF_of_isZero {M : ModuleCat.{0} ℤ} (hM : IsZero M) :
    IsZero (kerFreeF.obj M) := by
  have : IsIso (augPlusEvalNT.app M) := isIso_augPlusEval_of_isZero hM
  rw [IsZero.iff_id_eq_zero]; apply (cancel_mono (kernel.ι (augPlusEvalNT.app M))).1
  change 𝟙 _ ≫ kernel.ι (augPlusEvalNT.app M) =
    (0 : kernel (augPlusEvalNT.app M) ⟶ kernel (augPlusEvalNT.app M)) ≫
      kernel.ι (augPlusEvalNT.app M)
  rw [Category.id_comp, zero_comp]
  exact (cancel_mono (augPlusEvalNT.app M)).1 (by rw [kernel.condition, zero_comp])

/-- The short complex `C_alt(kerFree(S)) ⟶ C_alt(ℤ[S]) ⟶ C_alt(ℤ ⊞ S)` associated to a
simplicial `ℤ`-module `S`. -/
abbrev kerFreeSC (S : SimplicialObject (ModuleCat.{0} ℤ)) :
    ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ) :=
  ShortComplex.mk
    ((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).map (Functor.whiskerLeft S kerFreeInclNT))
    ((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).map (Functor.whiskerLeft S augPlusEvalNT))
    (by
      rw [← Functor.map_comp]
      have hz : Functor.whiskerLeft S kerFreeInclNT ≫ Functor.whiskerLeft S augPlusEvalNT = 0 := by
        ext n : 1; exact kernel.condition (augPlusEvalNT.app (S.obj n))
      rw [hz, Functor.map_zero])

/-- `kerFreeSC S` is short exact for every simplicial `ℤ`-module `S`. -/
theorem kerFreeSC_shortExact (S : SimplicialObject (ModuleCat.{0} ℤ)) :
    (kerFreeSC S).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  have hmono : Mono ((kerFreeSC S).f.f n) := by
    change Mono (kernel.ι (augPlusEvalNT.app (S _⦋n⦌))); infer_instance
  exact ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel (augPlusEvalNT.app (S _⦋n⦌))))
    hmono (epi_augPlusEval (S _⦋n⦌))

/-- Projection chain map `C_alt(ℤ ⊞ S) ⟶ C_alt(S)`. -/
def constBiprodSndMap (S : SimplicialObject (ModuleCat.{0} ℤ)) :
    (alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj (S ⋙ constBiprodF) ⟶
      (alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj S :=
  (alternatingFaceMapComplex (ModuleCat.{0} ℤ)).map
    { app := fun n ↦ biprod.snd (X := R₀) (Y := S.obj n)
      naturality := fun _ _ _ ↦ by simp [constBiprodF] }

/-- In every positive degree `q ≥ 1`, `C_alt(ℤ ⊞ S) ⟶ C_alt(S)` induces an isomorphism on
homology. -/
theorem isIso_homologyMap_constBiprodSndMap (S : SimplicialObject (ModuleCat.{0} ℤ))
    {q : ℕ} (hq : 1 ≤ q) :
    IsIso (HomologicalComplex.homologyMap (constBiprodSndMap S) q) := by
  let Cconst : SimplicialObject (ModuleCat.{0} ℤ) := (Functor.const SimplexCategoryᵒᵖ).obj R₀
  let ι : (alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj Cconst ⟶
      (alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj (S ⋙ constBiprodF) :=
    (alternatingFaceMapComplex (ModuleCat.{0} ℤ)).map
      { app := fun n ↦ biprod.inl (X := R₀) (Y := S.obj n)
        naturality := fun _ _ _ ↦ by simp [constBiprodF, Cconst] }
  let Sx : ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ) :=
    ShortComplex.mk ι (constBiprodSndMap S) (by ext n : 1; exact biprod.inl_snd)
  have hSE : Sx.ShortExact := HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ by
    have hmono : Mono (Sx.map (HomologicalComplex.eval _ _ n)).f := by
      change Mono (biprod.inl (X := R₀) (Y := S _⦋n⦌)); infer_instance
    have hepi : Epi (Sx.map (HomologicalComplex.eval _ _ n)).g := by
      change Epi (biprod.snd (X := R₀) (Y := S _⦋n⦌)); infer_instance
    refine ShortComplex.ShortExact.mk' ((ShortComplex.moduleCat_exact_iff _).2 fun x hx ↦ ?_)
      hmono hepi
    refine ⟨(biprod.fst (X := R₀) (Y := S _⦋n⦌)) x, ?_⟩
    have htot := ConcreteCategory.congr_hom (biprod.total (X := R₀) (Y := S _⦋n⦌)) x
    have hx' : (biprod.snd (X := R₀) (Y := S _⦋n⦌)) x = 0 := hx
    rw [modHom_add_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hx', map_zero,
      add_zero, ConcreteCategory.id_apply] at htot
    exact htot
  have hz1 : IsZero (Sx.X₁.homology q) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    have hd_eq : ∀ t : ℕ,
        (((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj Cconst).d (t + 1) t) =
          (if Even (t + 1) then (1 : ℤ) else 0) • 𝟙 R₀ := fun t ↦ by
      rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD]
      have h1 : ∀ i : Fin (t + 2), Cconst.δ i = 𝟙 R₀ := fun _ ↦ rfl
      simp_rw [h1, ← Finset.sum_smul, sum_neg_one_pow_fin t]
    change IsZero ((Sx.X₁.sc (d + 1)).homology)
    rw [← ShortComplex.exact_iff_isZero_homology, ShortComplex.moduleCat_exact_iff]
    intro x hx
    change Sx.X₁.d (d + 1) ((ComplexShape.down ℕ).next (d + 1)) x = 0 at hx
    rw [ComplexShape.next_eq' _ (ComplexShape.down_mk (d + 1) d rfl), hd_eq d] at hx
    by_cases hde : Even (d + 1)
    · simp only [hde, ↓reduceIte, one_smul] at hx
      have hx0 : x = 0 := hx
      exact ⟨0, by rw [map_zero, hx0]⟩
    · refine ⟨(Sx.X₁.XIsoOfEq (ComplexShape.prev_eq' _
        (ComplexShape.down_mk (d + 2) (d + 1) rfl))).inv x, ?_⟩
      change ((Sx.X₁.XIsoOfEq _).inv ≫ Sx.X₁.d _ (d + 1)) x = x
      rw [HomologicalComplex.XIsoOfEq_inv_comp_d]
      change (((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj Cconst).d (d + 2) (d + 1)) x = x
      rw [hd_eq (d + 1), ite_eq_left (Nat.even_add_one.2 hde), one_smul]; rfl
  let sec : (alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj S ⟶
      (alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj (S ⋙ constBiprodF) :=
    (alternatingFaceMapComplex (ModuleCat.{0} ℤ)).map
      { app := fun n ↦ biprod.inr (X := R₀) (Y := S.obj n)
        naturality := fun _ _ _ ↦ by simp [constBiprodF] }
  have hcomp : HomologicalComplex.homologyMap sec q ≫
      HomologicalComplex.homologyMap (constBiprodSndMap S) q = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp,
      show sec ≫ constBiprodSndMap S = 𝟙 _ by ext n : 1; exact biprod.inr_snd,
      HomologicalComplex.homologyMap_id]
  have hepi : Epi (HomologicalComplex.homologyMap (constBiprodSndMap S) q) := epi_of_epi_fac hcomp
  have hmono : Mono (HomologicalComplex.homologyMap (constBiprodSndMap S) q) := by
    rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]; intro x hx
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 (hSE.homology_exact₂ q) x hx
    rw [← hy, @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero hz1) y 0, map_zero]
  exact isIso_of_mono_of_epi _

/-! ### 2. Homology Profile of `kerFreeF` on `Γ(B[m])` -/

private lemma isZero_doldKan_obj_of_lt (B : Type) [AddCommGroup B] (m : ℕ) {j : ℕ} (hj : j < m) :
    IsZero ((Idempotents.DoldKan.Γ.obj
      (AlgebraicTopology.EilenbergMacLane.doldKanChain (Multiplicative B) m)) _⦋j⦌) := by
  let K := AlgebraicTopology.EilenbergMacLane.doldKanChain (Multiplicative B) m
  rw [IsZero.iff_id_eq_zero]
  apply (AlgebraicTopology.DoldKan.Γ₀.splitting K).hom_ext'; intro I
  have hlen : I.1.unop.len < m := lt_of_le_of_lt (SimplexCategory.len_le_of_epi I.e) hj
  exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) m _ _
    (by omega) : IsZero ((AlgebraicTopology.DoldKan.Γ₀.splitting K).N I.1.unop.len)).eq_of_src _ _

private lemma doldKan_altComplex_d_succ_eq_zero (B : Type) [AddCommGroup B] (m : ℕ) [NeZero m] :
    let S := Idempotents.DoldKan.Γ.obj
      (AlgebraicTopology.EilenbergMacLane.doldKanChain (Multiplicative B) m)
    ((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj S).d (m + 1) m = 0 := by
  intro S
  let K := AlgebraicTopology.EilenbergMacLane.doldKanChain (Multiplicative B) m
  have hlt : ∀ j < m, IsZero (S _⦋j⦌) := fun j hj ↦ isZero_doldKan_obj_of_lt B m hj
  apply (AlgebraicTopology.DoldKan.Γ₀.splitting K).hom_ext'; intro I
  by_cases hI : I.1.unop.len = m
  · have : Epi I.e := I.2.2
    have : Epi (I.e ≫ eqToHom (congrArg SimplexCategory.mk hI)) := epi_comp _ _
    obtain ⟨r, hr⟩ := SimplexCategory.eq_σ_of_epi (I.e ≫ eqToHom (congrArg SimplexCategory.mk hI))
    have hIe : I.e = SimplexCategory.σ r ≫ eqToHom (congrArg SimplexCategory.mk hI.symm) := by
      rw [← hr, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have hσ : S.σ r ≫ ((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj S).d (m + 1) m = 0 := by
      rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, Preadditive.comp_sum]
      have hterm (i : Fin (m + 2)) : S.σ r ≫ ((-1 : ℤ) ^ (i : ℕ) • S.δ i) =
          if i = r.castSucc then (-1 : ℤ) ^ (r : ℕ) • 𝟙 (S _⦋m⦌)
          else if i = r.succ then (-1 : ℤ) ^ ((r : ℕ) + 1) • 𝟙 (S _⦋m⦌) else 0 := by
        rw [Preadditive.comp_zsmul]
        by_cases h1 : i = r.castSucc
        · subst h1; simp only [↓reduceIte, Fin.val_castSucc]
          rw [show S.σ r ≫ S.δ r.castSucc = 𝟙 _ from S.δ_comp_σ_self]
        · by_cases h2 : i = r.succ
          · subst h2; simp only [h1, ↓reduceIte, Fin.val_succ]
            rw [show S.σ r ≫ S.δ r.succ = 𝟙 _ from S.δ_comp_σ_succ]
          · simp only [h1, h2, ↓reduceIte]
            obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
            have hfac0 : S.σ r ≫ S.δ i = 0 := by
              subst hm'
              rcases lt_or_gt_of_ne h1 with hlt1 | hgt1
              · have hi_lt : i.val < r.val := hlt1
                have hr0 : r ≠ 0 := by
                  intro hr0; subst hr0; exact absurd hlt1 (by simp)
                have hi_last : i ≠ Fin.last (m' + 2) := fun h ↦ by
                  have := congrArg Fin.val h; simp at this; omega
                have hle : i.castPred hi_last ≤ (r.pred hr0).castSucc := by
                  rw [Fin.le_iff_val_le_val, Fin.coe_castPred, Fin.val_castSucc, Fin.val_pred]
                  have : 0 < r.val := Nat.pos_of_ne_zero (fun h ↦ hr0 (Fin.ext h))
                  omega
                have heq : S.σ r ≫ S.δ i =
                    S.σ (r.pred hr0).succ ≫ S.δ (i.castPred hi_last).castSucc := by
                  rw [Fin.succ_pred, Fin.castSucc_castPred]
                rw [heq, S.δ_comp_σ_of_le hle, (hlt m' (by omega)).eq_of_src (S.σ _) 0, comp_zero]
              · have hgt2 : r.succ < i := by
                  rw [Fin.lt_def, Fin.val_succ]
                  have h1' : r.val < i.val := hgt1
                  have h2' : i.val ≠ r.val + 1 := fun h ↦ h2 (Fin.ext h)
                  omega
                rw [S.δ_comp_σ_of_gt' hgt2, (hlt m' (by omega)).eq_of_src (S.σ _) 0, comp_zero]
            rw [hfac0, smul_zero]
      simp_rw [hterm]
      have hne : r.castSucc ≠ r.succ := fun h ↦ absurd (congrArg Fin.val h) (by simp)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r.castSucc), ite_eq_left rfl,
        (Finset.sum_congr rfl fun x hx ↦ ite_eq_right (Finset.mem_erase.1 hx).1).trans (by
          rw [Finset.sum_ite_eq' (Finset.univ.erase r.castSucc) r.succ,
            ite_eq_left (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩)]),
        ← add_smul, pow_succ, mul_neg_one, add_neg_cancel, zero_smul]
    refine Eq.trans ?_ comp_zero.symm
    rw [(AlgebraicTopology.DoldKan.Γ₀.splitting K).cofan_inj_eq I, hIe, op_comp,
      (AlgebraicTopology.DoldKan.Γ₀.obj K).map_comp]
    exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) hσ |>.trans comp_zero))).trans comp_zero
  · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) m _ _ hI :
      IsZero ((AlgebraicTopology.DoldKan.Γ₀.splitting K).N I.1.unop.len)).eq_of_src _ _

private lemma isIso_homologyMap_augPlusEval_doldKan (B : Type) [AddCommGroup B]
    (m : ℕ) [NeZero m] :
    let S := Idempotents.DoldKan.Γ.obj
      (AlgebraicTopology.EilenbergMacLane.doldKanChain (Multiplicative B) m)
    IsIso (HomologicalComplex.homologyMap (kerFreeSC S).g m) := by
  classical
  intro S
  obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  have hrel_next : (ComplexShape.down ℕ).Rel m m' := ComplexShape.down_mk m m' hm'.symm
  have hlt : ∀ j < m, IsZero (S _⦋j⦌) := fun j hj ↦ isZero_doldKan_obj_of_lt B m hj
  have hsub_prev : Subsingleton (S _⦋m'⦌) := ModuleCat.subsingleton_of_isZero (hlt m' (by omega))
  have : IsIso (HomologicalComplex.homologyMap (constBiprodSndMap S) m) :=
    isIso_homologyMap_constBiprodSndMap S (Nat.one_le_iff_ne_zero.2 (NeZero.ne m))
  let CF := (alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj (S ⋙ freeIntF)
  let CS := (alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj S
  let φ : CF ⟶ CS := (kerFreeSC S).g ≫ constBiprodSndMap S
  suffices hcomp : IsIso (HomologicalComplex.homologyMap φ m) by
    have : IsIso (HomologicalComplex.homologyMap (kerFreeSC S).g m ≫
        HomologicalComplex.homologyMap (constBiprodSndMap S) m) := by
      rwa [← HomologicalComplex.homologyMap_comp]
    exact IsIso.of_isIso_comp_right (HomologicalComplex.homologyMap (kerFreeSC S).g m)
      (HomologicalComplex.homologyMap (constBiprodSndMap S) m)
  have hscS_f : (CS.sc m).f = 0 := by
    change CS.d ((ComplexShape.down ℕ).prev m) m = 0
    rw [ComplexShape.prev_eq' _ (ComplexShape.down_mk (m + 1) m rfl)]
    exact doldKan_altComplex_d_succ_eq_zero B m
  have hscS_g : (CS.sc m).g = 0 := by
    change CS.d m ((ComplexShape.down ℕ).next m) = 0
    rw [ComplexShape.next_eq' _ hrel_next]; exact (hlt m' (by omega)).eq_of_tgt _ _
  have : IsIso (CS.iCycles m) := (CS.sc m).isIso_iCycles hscS_g
  have : IsIso (CS.homologyπ m) := (CS.sc m).isIso_homologyπ hscS_f
  let eS : S _⦋m⦌ ≅ CS.homology m := (asIso (CS.iCycles m)).symm ≪≫ asIso (CS.homologyπ m)
  let gen : S _⦋m⦌ → CF.X m := fun x ↦
    Sigma.ι (fun _ : (forget (ModuleCat.{0} ℤ)).obj (S _⦋m⦌) ↦ R₀) x (1 : ℤ)
  have hφ_gen (x : S _⦋m⦌) : (φ.f m) (gen x) = x := by
    change (Sigma.ι (fun _ : (forget (ModuleCat.{0} ℤ)).obj (S _⦋m⦌) ↦ R₀) x ≫
      augPlusEvalNT.app (S _⦋m⦌) ≫ biprod.snd (X := R₀) (Y := S _⦋m⦌)) (1 : ℤ) = x
    rw [augPlusEvalNT, Sigma.ι_comp_desc_assoc, biprod.lift_snd]
    simp only [ConcreteCategory.hom_ofHom, LinearMap.toSpanSingleton_apply]
    exact @one_smul ℤ _ _ (S _⦋m⦌).isModule.toMulAction x
  let gen₀ : CF.X m' :=
    Sigma.ι (fun _ : (forget (ModuleCat.{0} ℤ)).obj (S _⦋m'⦌) ↦ R₀) (0 : S _⦋m'⦌) (1 : ℤ)
  have hdF_gen (x : S _⦋m⦌) : CF.d m m' (gen x) =
      (∑ i : Fin (m' + 2), (-1 : ℤ) ^ (i : ℕ)) • gen₀ := by
    have hd (k : ℕ) (hk : k = m' + 1) (y : S _⦋k⦌) :
        CF.d k m' (Sigma.ι (fun _ : (forget (ModuleCat.{0} ℤ)).obj (S _⦋k⦌) ↦ R₀) y (1 : ℤ)) =
          (∑ i : Fin (m' + 2), (-1 : ℤ) ^ (i : ℕ)) • gen₀ := by
      subst hk
      rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, modHom_sum_apply,
        sum_zsmul_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [modHom_zsmul_apply]; congr 1
      change (Sigma.ι (fun _ : (forget (ModuleCat.{0} ℤ)).obj (S _⦋m' + 1⦌) ↦ R₀) y ≫
        freeIntF.map (S.δ (n := m') i)) (1 : ℤ) = gen₀
      dsimp only [freeIntF, Functor.comp_map, sigmaConst_obj_map]
      rw [Sigma.ι_comp_map', Category.id_comp]
      change Sigma.ι (fun _ : (forget (ModuleCat.{0} ℤ)).obj (S _⦋m'⦌) ↦ R₀)
        ((S.δ (n := m') i) y) (1 : ℤ) = gen₀
      rw [@Subsingleton.elim _ hsub_prev ((S.δ (n := m') i) y) 0]
    exact hd m hm' x
  have hcyc (x : S _⦋m⦌) : CF.d m m' (gen x - gen 0) = 0 := by
    rw [map_sub, hdF_gen x, hdF_gen 0, sub_self]
  let toKer (z : CF.X m) (hz : CF.d m m' z = 0) : LinearMap.ker (CF.sc m).g.hom :=
    ⟨z, by
      rw [LinearMap.mem_ker]; change CF.d m ((ComplexShape.down ℕ).next m) z = 0
      rw [ComplexShape.next_eq' _ hrel_next]; exact hz⟩
  have hiCyc (u : LinearMap.ker (CF.sc m).g.hom) :
      CF.iCycles m ((CF.sc m).moduleCatCyclesIso.inv u) = u.1 :=
    ConcreteCategory.congr_hom (CF.sc m).moduleCatCyclesIso_inv_iCycles u
  let mkCls (z : CF.X m) (hz : CF.d m m' z = 0) : CF.homology m :=
    CF.homologyπ m ((CF.sc m).moduleCatCyclesIso.inv (toKer z hz))
  have hmkCls_zero_of_bdry (z : CF.X m) (hz : CF.d m m' z = 0) (w : CF.X (m + 1))
      (hw : CF.d (m + 1) m w = z) : mkCls z hz = 0 := by
    let pPrev : (ComplexShape.down ℕ).prev m = m + 1 :=
      ComplexShape.prev_eq' _ (ComplexShape.down_mk (m + 1) m rfl)
    let w' : (CF.sc m).X₁ := (CF.XIsoOfEq pPrev).inv w
    have hto : (CF.sc m).toCycles w' = (CF.sc m).moduleCatCyclesIso.inv (toKer z hz) := by
      apply (ModuleCat.mono_iff_injective (CF.iCycles m)).1 inferInstance
      rw [hiCyc]; change ((CF.sc m).toCycles ≫ (CF.sc m).iCycles) w' = z
      rw [ShortComplex.toCycles_i]
      change ((CF.XIsoOfEq pPrev).inv ≫ CF.d ((ComplexShape.down ℕ).prev m) m) w = z
      rw [HomologicalComplex.XIsoOfEq_inv_comp_d]; exact hw
    change CF.homologyπ m ((CF.sc m).moduleCatCyclesIso.inv _) = 0
    rw [← hto]; change ((CF.sc m).toCycles ≫ (CF.sc m).homologyπ) w' = 0
    rw [ShortComplex.toCycles_comp_homologyπ]; rfl
  let s : S _⦋m⦌ → CF.homology m := fun x ↦ mkCls (gen x - gen 0) (hcyc x)
  have hs_add (x y : S _⦋m⦌) : s (x + y) = s x + s y := by
    have hdiff_zero : mkCls ((gen x - gen 0) + (gen y - gen 0) - (gen (x + y) - gen 0))
        (by rw [map_sub, map_add, hcyc, hcyc, hcyc, add_zero, sub_self]) = 0 := by
      let u : S _⦋m + 1⦌ := S.σ 0 x + S.σ ⟨1, by omega⟩ y
      let w : CF.X (m + 1) :=
        Sigma.ι (fun _ : (forget (ModuleCat.{0} ℤ)).obj (S _⦋m + 1⦌) ↦ R₀) u (1 : ℤ) -
        Sigma.ι (fun _ : (forget (ModuleCat.{0} ℤ)).obj (S _⦋m + 1⦌) ↦ R₀) (0 : S _⦋m + 1⦌) (1 : ℤ)
      refine hmkCls_zero_of_bdry _
        (by rw [map_sub, map_add, hcyc, hcyc, hcyc, add_zero, sub_self]) w ?_
      rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, modHom_sum_apply]
      have hterm (i : Fin (m + 2)) :
          (((-1 : ℤ) ^ (i : ℕ) • SimplicialObject.δ (S ⋙ freeIntF) i) w) =
          (-1 : ℤ) ^ (i : ℕ) • (gen (S.δ i u) - gen 0) := by
        rw [modHom_zsmul_apply, map_sub]; congr 1
        have h1 (a : S _⦋m + 1⦌) : (SimplicialObject.δ (S ⋙ freeIntF) i)
            (Sigma.ι (fun _ : (forget (ModuleCat.{0} ℤ)).obj (S _⦋m + 1⦌) ↦ R₀) a (1 : ℤ)) =
            gen (S.δ i a) := by
          change (Sigma.ι _ a ≫ freeIntF.map (S.δ i)) (1 : ℤ) = gen (S.δ i a)
          dsimp only [freeIntF, Functor.comp_map, sigmaConst_obj_map]
          rw [Sigma.ι_comp_map', Category.id_comp]; rfl
        rw [h1 u, h1 0, map_zero]
      simp_rw [hterm]
      have hδ0 : S.δ 0 u = x := by
        dsimp only [u]; rw [map_add]
        have h00 : S.δ 0 (S.σ 0 x) = x := by
          change (S.σ 0 ≫ S.δ (0 : Fin (m + 1)).castSucc) x = x; rw [S.δ_comp_σ_self]; rfl
        have h01 : S.δ 0 (S.σ ⟨1, by omega⟩ y) = 0 := by
          subst hm'
          change (S.σ (0 : Fin (m' + 1)).succ ≫ S.δ (0 : Fin (m' + 2)).castSucc) y = 0
          rw [S.δ_comp_σ_of_le (i := (0 : Fin (m' + 2))) (j := (0 : Fin (m' + 1))) le_rfl]
          change S.σ 0 (S.δ 0 y) = 0
          rw [@Subsingleton.elim _ hsub_prev (S.δ 0 y) 0, map_zero]
        rw [h00, h01, add_zero]
      have hδ1 : S.δ ⟨1, by omega⟩ u = x + y := by
        dsimp only [u]; rw [map_add]
        have h10 : S.δ ⟨1, by omega⟩ (S.σ 0 x) = x := by
          change (S.σ 0 ≫ S.δ (0 : Fin (m + 1)).succ) x = x; rw [S.δ_comp_σ_succ]; rfl
        have h11 : S.δ ⟨1, by omega⟩ (S.σ ⟨1, by omega⟩ y) = y := by
          change (S.σ ⟨1, by omega⟩ ≫ S.δ (⟨1, by omega⟩ : Fin (m + 1)).castSucc) y = y
          rw [S.δ_comp_σ_self]; rfl
        rw [h10, h11]
      have hδ2 : S.δ ⟨2, by omega⟩ u = y := by
        dsimp only [u]; rw [map_add]
        have h20 : S.δ ⟨2, by omega⟩ (S.σ 0 x) = 0 := by
          subst hm'
          change (S.σ (0 : Fin (m' + 1)).castSucc ≫ S.δ (⟨1, by omega⟩ : Fin (m' + 2)).succ) x = 0
          rw [S.δ_comp_σ_of_gt (i := (⟨1, by omega⟩ : Fin (m' + 2))) (j := (0 : Fin (m' + 1)))
            (Fin.lt_def.2 (by simp))]
          change S.σ 0 (S.δ ⟨1, by omega⟩ x) = 0
          rw [@Subsingleton.elim _ hsub_prev (S.δ ⟨1, by omega⟩ x) 0, map_zero]
        have h21 : S.δ ⟨2, by omega⟩ (S.σ ⟨1, by omega⟩ y) = y := by
          change (S.σ ⟨1, by omega⟩ ≫ S.δ (⟨1, by omega⟩ : Fin (m + 1)).succ) y = y
          rw [S.δ_comp_σ_succ]; rfl
        rw [h20, h21, zero_add]
      have hδ_ge3 (i : Fin (m + 2)) (hi : 3 ≤ i.val) : S.δ i u = 0 := by
        dsimp only [u]; rw [map_add]; subst hm'
        have hkill (j : Fin (m' + 2)) (hj : j.succ < i) (z : S _⦋m' + 1⦌) :
            S.δ i (S.σ j z) = 0 := by
          change (S.σ j ≫ S.δ i) z = 0; rw [S.δ_comp_σ_of_gt' hj]
          change S.σ _ (S.δ (i.pred hj.ne_zero) z) = 0
          rw [@Subsingleton.elim _ hsub_prev (S.δ (i.pred hj.ne_zero) z) 0, map_zero]
        rw [hkill 0 (Fin.lt_def.2 (by rw [Fin.val_succ, Fin.val_zero]; omega)) x,
          hkill ⟨1, by omega⟩ (Fin.lt_def.2 (by rw [Fin.val_succ, Fin.val_mk]; omega)) y, add_zero]
      let i0 : Fin (m + 2) := 0; let i1 : Fin (m + 2) := ⟨1, by omega⟩
      let i2 : Fin (m + 2) := ⟨2, by omega⟩
      have h01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
      have h02 : i0 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i2] at this
      have h12 : i1 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; simp [i1, i2] at this
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨h01.symm, Finset.mem_univ i1⟩),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨h12.symm,
          Finset.mem_erase.2 ⟨h02.symm, Finset.mem_univ i2⟩⟩),
        Finset.sum_eq_zero fun i hi ↦ by
          have hi2 : i ≠ i2 := (Finset.mem_erase.1 hi).1
          have hi1 : i ≠ i1 := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
          have hi0 : i ≠ i0 :=
            (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).2).1
          rw [hδ_ge3 i (by
            have : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
            have : i.val ≠ 1 := fun h ↦ hi1 (Fin.ext h)
            have : i.val ≠ 2 := fun h ↦ hi2 (Fin.ext h); omega), sub_self, zsmul_zero],
        add_zero, hδ0, hδ1, hδ2]
      simp only [i0, i1, i2, Fin.val_zero, pow_zero, one_zsmul, pow_one, neg_one_zsmul,
        show (-1 : ℤ) ^ 2 = 1 by decide]
      abel
    have hlin : mkCls ((gen x - gen 0) + (gen y - gen 0) - (gen (x + y) - gen 0))
        (by rw [map_sub, map_add, hcyc, hcyc, hcyc, add_zero, sub_self]) =
        s x + s y - s (x + y) := by simp only [s, mkCls, ← map_add, ← map_sub]; rfl
    rw [hlin] at hdiff_zero; exact (sub_eq_zero.1 hdiff_zero).symm
  have hs_surj : Function.Surjective s := by
    intro cls
    obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (CF.homologyπ m)).1 inferInstance cls
    let z : CF.X m := CF.iCycles m c
    have hz : CF.d m m' z = 0 := by
      have h1 : ((CF.sc m).iCycles ≫ (CF.sc m).g) c = 0 := by rw [ShortComplex.iCycles_g]; rfl
      change CF.d m ((ComplexShape.down ℕ).next m) z = 0 at h1
      rwa [ComplexShape.next_eq' _ hrel_next] at h1
    let eCop : (∐ fun _ : (forget (ModuleCat.{0} ℤ)).obj (S _⦋m⦌) ↦ R₀) ≅
        ModuleCat.of ℤ (DirectSum ((forget (ModuleCat.{0} ℤ)).obj (S _⦋m⦌)) fun _ ↦ ℤ) :=
      ModuleCat.coprodIsoDirectSum (fun _ : (forget (ModuleCat.{0} ℤ)).obj (S _⦋m⦌) ↦ R₀)
    let f : DirectSum (S _⦋m⦌) fun _ ↦ ℤ := eCop.hom z
    have hgen_eq (x : S _⦋m⦌) (a : ℤ) :
        eCop.inv (DirectSum.of (fun _ : S _⦋m⦌ ↦ ℤ) x a) = a • gen x := by
      have h1 : (Sigma.ι (fun _ : (forget (ModuleCat.{0} ℤ)).obj (S _⦋m⦌) ↦ R₀) x ≫ eCop.hom) a =
          DirectSum.of (fun _ : S _⦋m⦌ ↦ ℤ) x a := by simp [eCop]; rfl
      rw [← h1]
      change (Sigma.ι (fun _ : (forget (ModuleCat.{0} ℤ)).obj (S _⦋m⦌) ↦ R₀) x ≫
        eCop.hom ≫ eCop.inv) a = a • gen x
      rw [Iso.hom_inv_id, Category.comp_id]
      conv_lhs => rw [← mul_one a, ← smul_eq_mul]
      rw [map_zsmul]
    have hz_sum : z = ∑ x ∈ f.support, (f x) • gen x := by
      have hf : f = ∑ x ∈ f.support, DirectSum.of (fun _ : S _⦋m⦌ ↦ ℤ) x (f x) :=
        (DFinsupp.sum_single (f := f)).symm
      calc z = eCop.inv f := by change z = (eCop.hom ≫ eCop.inv) z; rw [Iso.hom_inv_id]; rfl
        _ = ∑ x ∈ f.support, eCop.inv (DirectSum.of (fun _ : S _⦋m⦌ ↦ ℤ) x (f x)) := by
            conv_lhs => rw [hf]
            rw [map_sum]
        _ = ∑ x ∈ f.support, (f x) • gen x := Finset.sum_congr rfl fun x _ ↦ hgen_eq x (f x)
    let C : ℤ := ∑ x ∈ f.support, f x
    let z' : CF.X m := ∑ x ∈ f.support, (f x) • (gen x - gen 0)
    have hz_decomp : z = z' + C • gen 0 := by
      rw [hz_sum]; dsimp only [z', C]
      simp_rw [zsmul_sub, Finset.sum_sub_distrib, sum_zsmul_eq]; abel
    have hz'_cyc : CF.d m m' z' = 0 := by
      dsimp only [z']; rw [map_sum]
      exact Finset.sum_eq_zero fun x _ ↦ by rw [map_zsmul, hcyc x, zsmul_zero]
    have hCgen0_cyc : CF.d m m' (C • gen 0) = 0 := by
      have := hz; rw [hz_decomp, map_add, hz'_cyc, zero_add] at this; exact this
    have hC0 : mkCls (C • gen 0) hCgen0_cyc = 0 := by
      by_cases hm_even : Even m
      · have hCgen : C • gen₀ = 0 := by
          rw [map_zsmul, hdF_gen 0, sum_neg_one_pow_fin m', show m' + 1 = m by omega,
            ite_eq_left hm_even, one_zsmul] at hCgen0_cyc
          exact hCgen0_cyc
        have hC_eq_zero : C = 0 := by
          let proj : freeIntF.obj (S _⦋m'⦌) ⟶ R₀ :=
            Sigma.desc (f := fun _ : (forget (ModuleCat.{0} ℤ)).obj (S _⦋m'⦌) ↦ R₀) fun _ ↦ 𝟙 R₀
          have h1 := congrArg proj hCgen; rw [map_zsmul, map_zero] at h1
          have hp0 : proj gen₀ = (1 : ℤ) := by
            change (Sigma.ι (fun _ : (forget (ModuleCat.{0} ℤ)).obj (S _⦋m'⦌) ↦ R₀) (0 : S _⦋m'⦌)
              ≫ proj) (1 : ℤ) = 1
            rw [Sigma.ι_comp_desc]; rfl
          rw [hp0, zsmul_eq_mul, mul_one] at h1; exact h1
        exact hmkCls_zero_of_bdry _ hCgen0_cyc 0 (by rw [map_zero, hC_eq_zero, zero_zsmul])
      · refine hmkCls_zero_of_bdry _ hCgen0_cyc
          (C • Sigma.ι (fun _ : (forget (ModuleCat.{0} ℤ)).obj (S _⦋m + 1⦌) ↦ R₀) 0 (1 : ℤ)) ?_
        rw [map_zsmul, alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD,
          modHom_sum_apply]
        have h0 (i : Fin (m + 2)) : ((-1 : ℤ) ^ (i : ℕ) • SimplicialObject.δ (S ⋙ freeIntF) i)
            (Sigma.ι (fun _ : (forget (ModuleCat.{0} ℤ)).obj (S _⦋m + 1⦌) ↦ R₀) 0 (1 : ℤ)) =
            (-1 : ℤ) ^ (i : ℕ) • gen 0 := by
          rw [modHom_zsmul_apply]; congr 1
          change (Sigma.ι _ (0 : S _⦋m + 1⦌) ≫ freeIntF.map (S.δ i)) (1 : ℤ) = gen 0
          dsimp only [freeIntF, Functor.comp_map, sigmaConst_obj_map]
          rw [Sigma.ι_comp_map', Category.id_comp]
          change gen (S.δ i 0) = gen 0; rw [map_zero]
        simp_rw [h0, ← sum_zsmul_eq]
        rw [sum_neg_one_pow_fin m, ite_eq_left (Nat.even_add_one.2 hm_even), one_zsmul]
    let sHom : S _⦋m⦌ →+ CF.homology m := AddMonoidHom.mk' s hs_add
    refine ⟨∑ x ∈ f.support, (f x) • x, ?_⟩
    have hcls : CF.homologyπ m c = mkCls z hz := by
      congr 1; apply (ModuleCat.mono_iff_injective (CF.iCycles m)).1 inferInstance; rw [hiCyc]
    have hsplit_cls : mkCls z hz = mkCls z' hz'_cyc + mkCls (C • gen 0) hCgen0_cyc := by
      simp only [mkCls, ← map_add]; congr 1
      apply (ModuleCat.mono_iff_injective (CF.iCycles m)).1 inferInstance
      rw [map_add, map_add, hiCyc, hiCyc, hiCyc]; exact hz_decomp
    rw [hcls, hsplit_cls, hC0, add_zero]
    have hs_eq : s (∑ x ∈ f.support, (f x) • x) = ∑ x ∈ f.support, (f x) • s x := by
      change sHom (∑ x ∈ f.support, (f x) • x) = _
      rw [map_sum]; exact Finset.sum_congr rfl fun x _ ↦ map_zsmul sHom (f x) x
    rw [hs_eq]; dsimp only [s, mkCls, z']
    simp only [← map_sum, ← map_zsmul]; congr 1
    apply (ModuleCat.mono_iff_injective (CF.iCycles m)).1 inferInstance
    rw [hiCyc, hiCyc, Submodule.coe_sum]; rfl
  have hleft (x : S _⦋m⦌) : eS.inv (HomologicalComplex.homologyMap φ m (s x)) = x := by
    apply (ModuleCat.mono_iff_injective eS.hom).1 inferInstance
    change (eS.inv ≫ eS.hom) _ = eS.hom x; rw [Iso.inv_hom_id, ModuleCat.id_apply]
    have h1 : HomologicalComplex.homologyMap φ m (s x) =
        CS.homologyπ m (HomologicalComplex.cyclesMap φ m
          ((CF.sc m).moduleCatCyclesIso.inv (toKer (gen x - gen 0) (hcyc x)))) :=
      ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality φ m) _
    rw [h1]; change CS.homologyπ m _ = CS.homologyπ m (inv (CS.iCycles m) x)
    congr 1; apply (ModuleCat.mono_iff_injective (CS.iCycles m)).1 inferInstance
    have hci := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φ m)
      ((CF.sc m).moduleCatCyclesIso.inv (toKer (gen x - gen 0) (hcyc x)))
    change CS.iCycles m (HomologicalComplex.cyclesMap φ m _) =
      (inv (CS.iCycles m) ≫ CS.iCycles m) x
    rw [IsIso.inv_hom_id, ModuleCat.id_apply]
    exact hci.trans (by
      rw [ConcreteCategory.comp_apply, hiCyc, map_sub, hφ_gen x, hφ_gen 0, sub_zero])
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨x₁, rfl⟩ := hs_surj a; obtain ⟨x₂, rfl⟩ := hs_surj b
    rw [show x₁ = x₂ by rw [← hleft x₁, ← hleft x₂, hab]]
  · refine ⟨s (eS.inv y), ?_⟩
    apply (ModuleCat.mono_iff_injective eS.inv).1 inferInstance; exact hleft (eS.inv y)

/-- **Homology Profile of `kerFreeF` on `Γ(B[m])` (`m ≥ 1`)**:
`H_q(C_alt(kerFree(Γ(B[m]))))` vanishes for all `q ≤ m`, and the inclusion into `C_alt(ℤ[Γ(B[m])])`
induces an isomorphism on `H_q` for all `q > m`. -/
theorem kerFree_doldKan_homology_profile (B : Type) [AddCommGroup B] (m : ℕ) [NeZero m] :
    let S := Idempotents.DoldKan.Γ.obj
      (AlgebraicTopology.EilenbergMacLane.doldKanChain (Multiplicative B) m)
    (∀ q ≤ m, IsZero (((kerFreeSC S).X₁).homology q)) ∧
    (∀ q, m < q → IsIso (HomologicalComplex.homologyMap (kerFreeSC S).f q)) := by
  intro S
  have hSE := kerFreeSC_shortExact S
  let K := AlgebraicTopology.EilenbergMacLane.doldKanChain (Multiplicative B) m
  let eS : HomotopyEquiv ((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj S) K :=
    (AlgebraicTopology.DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
      (Y := S)).symm.trans (HomotopyEquiv.ofIso (Abelian.DoldKan.equivalence.counitIso.app K))
  have hX3_zero (r : ℕ) (hr : 1 ≤ r) (hrm : r ≠ m) : IsZero (((kerFreeSC S).X₃).homology r) :=
    ((HomologicalComplex.isZero_single_obj_homology (ComplexShape.down ℕ) m _ r hrm).of_iso
      (eS.toHomologyIso r)).of_iso (@asIso _ _ _ _ _ (isIso_homologyMap_constBiprodSndMap S hr))
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rcases lt_or_eq_of_le hq with hlt | hqm
    · exact ShortComplex.isZero_homology_of_isZero_X₂ _
        (isZero_kerFreeF_of_isZero (isZero_doldKan_obj_of_lt B m hlt))
    · subst hqm
      have hzNext := hX3_zero (q + 1) (by omega) (by omega)
      have hmono_f : Mono (HomologicalComplex.homologyMap (kerFreeSC S).f q) := by
        rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]; intro x hx
        obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1
          (hSE.homology_exact₁ (q + 1) q rfl) x hx
        rw [← hy, @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero hzNext) y 0, map_zero]
      have : IsIso (HomologicalComplex.homologyMap (kerFreeSC S).g q) :=
        isIso_homologyMap_augPlusEval_doldKan B q
      have hf0 : HomologicalComplex.homologyMap (kerFreeSC S).f q = 0 :=
        (cancel_mono (HomologicalComplex.homologyMap (kerFreeSC S).g q)).1 (by
          rw [← HomologicalComplex.homologyMap_comp, (kerFreeSC S).zero,
            HomologicalComplex.homologyMap_zero, zero_comp])
      rw [IsZero.iff_id_eq_zero]
      exact (cancel_mono (HomologicalComplex.homologyMap (kerFreeSC S).f q)).1
        (by rw [Category.id_comp, zero_comp, hf0])
  · have hz1 := hX3_zero (q + 1) (by omega) (by omega)
    have hz2 := hX3_zero q (by omega) (by omega)
    have hmono : Mono (HomologicalComplex.homologyMap (kerFreeSC S).f q) := by
      rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]; intro x hx
      obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1
        (hSE.homology_exact₁ (q + 1) q rfl) x hx
      rw [← hy, @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero hz1) y 0, map_zero]
    have hepi : Epi (HomologicalComplex.homologyMap (kerFreeSC S).f q) := by
      rw [ModuleCat.epi_iff_surjective]; intro y
      exact (ShortComplex.moduleCat_exact_iff _).1 (hSE.homology_exact₂ q) y
        (@Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero hz2) _ 0)
    exact isIso_of_mono_of_epi _

/-! ### 3. Low-Degree and Bottom-Degree Homology of `doldKanSpace` -/

/-- On `Γ((Multiplicative C)[d])`, the chain map induced by `zpowGroupHom k` coincides with
`k • 𝟙`. -/
theorem doldKanMap_zpow_eq_zsmul (C : Type) [AddCommGroup C] (d : ℕ) (k : ℤ) :
    Idempotents.DoldKan.Γ.map
      (AlgebraicTopology.EilenbergMacLane.doldKanChainMap
        (zpowGroupHom (α := Multiplicative C) k) d) =
      k • 𝟙 (Idempotents.DoldKan.Γ.obj
        (AlgebraicTopology.EilenbergMacLane.doldKanChain (Multiplicative C) d)) := by
  have hch : AlgebraicTopology.EilenbergMacLane.doldKanChainMap
      (zpowGroupHom (α := Multiplicative C) k) d =
      k • 𝟙 (AlgebraicTopology.EilenbergMacLane.doldKanChain (Multiplicative C) d) := by
    have hlin : ModuleCat.ofHom (MonoidHom.toAdditive
        (zpowGroupHom (α := Multiplicative C) k)).toIntLinearMap =
        k • 𝟙 (ModuleCat.of ℤ (Additive (Multiplicative C))) :=
      ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl
    change (HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) d).map _ = _
    rw [hlin, Functor.map_zsmul, CategoryTheory.Functor.map_id]; rfl
  have : (Idempotents.DoldKan.Γ (C := ModuleCat.{0} ℤ)).IsEquivalence :=
    (Abelian.DoldKan.equivalence (A := ModuleCat.{0} ℤ)).isEquivalence_inverse
  have : (Idempotents.DoldKan.Γ (C := ModuleCat.{0} ℤ)).Additive :=
    Functor.additive_of_preserves_binary_products _
  rw [hch, Functor.map_zsmul, CategoryTheory.Functor.map_id]

private lemma homologyMap_zsmul_id (L : ChainComplex (ModuleCat.{0} ℤ) ℕ) (k : ℤ) (n : ℕ) :
    HomologicalComplex.homologyMap (k • 𝟙 L) n = k • 𝟙 (L.homology n) := by
  have hc : HomologicalComplex.cyclesMap (k • 𝟙 L) n = k • 𝟙 (L.cycles n) :=
    (cancel_mono (L.iCycles n)).1 (by
      rw [HomologicalComplex.cyclesMap_i, Preadditive.zsmul_comp, Category.id_comp]
      change L.iCycles n ≫ (k • 𝟙 (L.X n)) = _; rw [Preadditive.comp_zsmul, Category.comp_id])
  exact (cancel_epi (L.homologyπ n)).1 (by
    rw [HomologicalComplex.homologyπ_naturality, hc, Preadditive.zsmul_comp, Category.id_comp,
      Preadditive.comp_zsmul, Category.comp_id])

/-- Canonical isomorphism identifying `H_q(C_alt(ℤ[Γ(A[m])]))` with
`H_q(doldKanSpace (Multiplicative A) m; ℤ)`. -/
def doldKanFreeHomologyIso (A : Type) [AddCommGroup A] (m q : ℕ) :
    ((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj
      (Idempotents.DoldKan.Γ.obj
        (AlgebraicTopology.EilenbergMacLane.doldKanChain (Multiplicative A) m) ⋙
          freeIntF)).homology q ≅
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (AlgebraicTopology.EilenbergMacLane.doldKanSpace (Multiplicative A) m)) :=
  SSet.homologyToTopSingularHomologyIso
    (Idempotents.DoldKan.Γ.obj
      (AlgebraicTopology.EilenbergMacLane.doldKanChain (Multiplicative A) m) ⋙
        forget (ModuleCat.{0} ℤ)) (ModuleCat.of ℤ ℤ) q ≪≫
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).mapIso
      (TopCat.isoOfHomeo
        (AlgebraicTopology.EilenbergMacLane.doldKanSpaceHomeomorph (Multiplicative A) m)).symm

/-- Naturality of `doldKanFreeHomologyIso` under multiplication by `k`. -/
theorem doldKanFreeHomologyIso_naturality (A : Type) [AddCommGroup A] (m q : ℕ) (k : ℤ) :
    HomologicalComplex.homologyMap ((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).map
        (Functor.whiskerRight
          (k • 𝟙 (Idempotents.DoldKan.Γ.obj
            (AlgebraicTopology.EilenbergMacLane.doldKanChain (Multiplicative A) m)))
          freeIntF)) q ≫ (doldKanFreeHomologyIso A m q).hom =
      (doldKanFreeHomologyIso A m q).hom ≫
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom (AlgebraicTopology.EilenbergMacLane.doldKanMap
            (zpowGroupHom (α := Multiplicative A) k) m)) := by
  let S := Idempotents.DoldKan.Γ.obj
    (AlgebraicTopology.EilenbergMacLane.doldKanChain (Multiplicative A) m)
  let isoTop : TopCat.of |(S ⋙ forget (ModuleCat.{0} ℤ))| ≅
      TopCat.of (AlgebraicTopology.EilenbergMacLane.doldKanSpace (Multiplicative A) m) :=
    (TopCat.isoOfHomeo
      (AlgebraicTopology.EilenbergMacLane.doldKanSpaceHomeomorph (Multiplicative A) m)).symm
  have h3 := SSet.homologyMap_comp_homologyToTopSingularHomologyIso_hom
    (Functor.whiskerRight (k • 𝟙 S) (forget (ModuleCat.{0} ℤ))) R₀ q
  have h4 : SSet.toTop.map (Functor.whiskerRight (k • 𝟙 S) (forget (ModuleCat.{0} ℤ))) ≫
      isoTop.hom = isoTop.hom ≫ TopCat.ofHom (AlgebraicTopology.EilenbergMacLane.doldKanMap
        (zpowGroupHom (α := Multiplicative A) k) m) := by
    rw [← doldKanMap_zpow_eq_zsmul A m k]; rfl
  change SSet.homologyMap (Functor.whiskerRight (k • 𝟙 S) (forget (ModuleCat.{0} ℤ))) R₀ q ≫
    (SSet.homologyToTopSingularHomologyIso (S ⋙ forget (ModuleCat.{0} ℤ)) R₀ q).hom ≫
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj R₀).map isoTop.hom = _
  rw [reassoc_of% h3, ← Functor.map_comp, h4, Functor.map_comp]
  dsimp only [doldKanFreeHomologyIso]; rw [Iso.trans_hom, Category.assoc]; rfl

/-- **Degree-Zero Power-Map Action on `doldKanSpace`**: for every abelian group `A`, `m ≥ 1`, and
`k : ℤ`, `doldKanMap (zpowGroupHom k) m` acts as the identity on
`H_0(doldKanSpace (Multiplicative A) m; ℤ)`. -/
theorem doldKanMap_zpow_homology_zero
    (A : Type) [AddCommGroup A] (m : ℕ) [NeZero m] (k : ℤ) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (AlgebraicTopology.EilenbergMacLane.doldKanMap
        (zpowGroupHom (α := Multiplicative A) k) m)) = 𝟙 _ := by
  let S := Idempotents.DoldKan.Γ.obj
    (AlgebraicTopology.EilenbergMacLane.doldKanChain (Multiplicative A) m)
  let CF := (alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj (S ⋙ freeIntF)
  have hf0 : (((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).map
      (Functor.whiskerRight (k • 𝟙 S) freeIntF)).f 0) = 𝟙 _ := by
    have h0 : (k • 𝟙 S).app (op ⦋0⦌) = 𝟙 (S _⦋0⦌) :=
      (isZero_doldKan_obj_of_lt A m (Nat.pos_of_ne_zero (NeZero.ne m))).eq_of_src _ _
    change freeIntF.map ((k • 𝟙 S).app (op ⦋0⦌)) = 𝟙 _
    rw [h0, CategoryTheory.Functor.map_id]
  have hH0 : HomologicalComplex.homologyMap ((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).map
      (Functor.whiskerRight (k • 𝟙 S) freeIntF)) 0 = 𝟙 (CF.homology 0) :=
    (cancel_epi (CF.homologyπ 0)).1 (by
      have hc : HomologicalComplex.cyclesMap ((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).map
          (Functor.whiskerRight (k • 𝟙 S) freeIntF)) 0 = 𝟙 (CF.cycles 0) :=
        (cancel_mono (CF.iCycles 0)).1 (by
          rw [HomologicalComplex.cyclesMap_i, Category.id_comp, hf0, Category.comp_id])
      rw [HomologicalComplex.homologyπ_naturality, hc, Category.id_comp, Category.comp_id])
  have hcomm := doldKanFreeHomologyIso_naturality A m 0 k
  rw [hH0, Category.id_comp] at hcomm
  exact (cancel_epi (doldKanFreeHomologyIso A m 0).hom).1
    (by rw [Category.comp_id]; exact hcomm.symm)

/-- **Low-Degree Homology Vanishing for `doldKanSpace`**: for every abelian group `A`, `m ≥ 1`, and
`0 < q < m`, `H_q(doldKanSpace (Multiplicative A) m; ℤ)` vanishes (`Subsingleton`). -/
theorem subsingleton_singularHomology_doldKanSpace_of_lt
    (A : Type) [AddCommGroup A] (m : ℕ) [NeZero m] {q : ℕ} (hq0 : 0 < q) (hqm : q < m) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (AlgebraicTopology.EilenbergMacLane.doldKanSpace (Multiplicative A) m))) := by
  let S := Idempotents.DoldKan.Γ.obj
    (AlgebraicTopology.EilenbergMacLane.doldKanChain (Multiplicative A) m)
  have hSE := kerFreeSC_shortExact S
  have hz1 : IsZero (((kerFreeSC S).X₁).homology q) :=
    (kerFree_doldKan_homology_profile A m).1 q (le_of_lt hqm)
  have hz3 : IsZero (((kerFreeSC S).X₃).homology q) := by
    let K := AlgebraicTopology.EilenbergMacLane.doldKanChain (Multiplicative A) m
    let eS : HomotopyEquiv ((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj S) K :=
      (AlgebraicTopology.DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
        (Y := S)).symm.trans (HomotopyEquiv.ofIso (Abelian.DoldKan.equivalence.counitIso.app K))
    exact ((HomologicalComplex.isZero_single_obj_homology (ComplexShape.down ℕ) m _ q
      (by omega)).of_iso (eS.toHomologyIso q)).of_iso
      (@asIso _ _ _ _ _ (isIso_homologyMap_constBiprodSndMap S hq0))
  have hz2 : IsZero (((kerFreeSC S).X₂).homology q) := by
    rw [IsZero.iff_id_eq_zero]
    refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 (hSE.homology_exact₂ q) x
      (@Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero hz3) _ 0)
    rw [← hy, @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero hz1) y 0, map_zero]; rfl
  exact ModuleCat.subsingleton_of_isZero (hz2.of_iso (doldKanFreeHomologyIso A m q).symm)

/-- **Bottom-Degree Pure Weight-1 Action on `doldKanSpace`**: for every abelian group `A`, `m ≥ 1`,
and `k : ℤ`, `doldKanMap (zpowGroupHom k) m` acts as multiplication by `k` on
`H_m(doldKanSpace (Multiplicative A) m; ℤ)`. -/
@[simp]
theorem doldKanMap_zpow_homology_self
    (A : Type) [AddCommGroup A] (m : ℕ) [NeZero m] (k : ℤ) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (AlgebraicTopology.EilenbergMacLane.doldKanMap
        (zpowGroupHom (α := Multiplicative A) k) m)) = k • 𝟙 _ := by
  let S := Idempotents.DoldKan.Γ.obj
    (AlgebraicTopology.EilenbergMacLane.doldKanChain (Multiplicative A) m)
  let CF := (alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj (S ⋙ freeIntF)
  let CS := (alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj S
  let φ : CF ⟶ CS := (kerFreeSC S).g ≫ constBiprodSndMap S
  have : IsIso (HomologicalComplex.homologyMap (kerFreeSC S).g m) :=
    isIso_homologyMap_augPlusEval_doldKan A m
  have : IsIso (HomologicalComplex.homologyMap (constBiprodSndMap S) m) :=
    isIso_homologyMap_constBiprodSndMap S (Nat.one_le_iff_ne_zero.2 (NeZero.ne m))
  have hIsoφ : IsIso (HomologicalComplex.homologyMap φ m) := by
    dsimp only [φ]; rw [HomologicalComplex.homologyMap_comp]; infer_instance
  have hφ_comm : (alternatingFaceMapComplex (ModuleCat.{0} ℤ)).map
      (Functor.whiskerRight (k • 𝟙 S) freeIntF) ≫ φ = φ ≫ (k • 𝟙 CS) := by
    have hadd : (alternatingFaceMapComplex (ModuleCat.{0} ℤ)).map (k • 𝟙 S) = k • 𝟙 CS := by
      rw [Functor.map_zsmul, CategoryTheory.Functor.map_id]
    rw [← hadd]; dsimp only [φ, constBiprodSndMap]
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
    congr 1; ext r : 1
    change freeIntF.map ((k • 𝟙 S).app r) ≫ augPlusEvalNT.app (S.obj r) ≫ biprod.snd =
      (augPlusEvalNT.app (S.obj r) ≫ biprod.snd) ≫ (k • 𝟙 S).app r
    rw [augPlusEvalNT.naturality_assoc]; simp [constBiprodF]
  have hCF : HomologicalComplex.homologyMap ((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).map
      (Functor.whiskerRight (k • 𝟙 S) freeIntF)) m = k • 𝟙 (CF.homology m) :=
    (cancel_mono (HomologicalComplex.homologyMap φ m)).1 (by
      rw [← HomologicalComplex.homologyMap_comp, hφ_comm, HomologicalComplex.homologyMap_comp,
        homologyMap_zsmul_id CS k m, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
        Category.comp_id, Category.id_comp])
  have hcomm := doldKanFreeHomologyIso_naturality A m m k
  rw [hCF, Preadditive.zsmul_comp, Category.id_comp] at hcomm
  exact (cancel_epi (doldKanFreeHomologyIso A m m).hom).1 (by
    rw [Preadditive.comp_zsmul, Category.comp_id]; exact hcomm.symm)

end PaperLib.AlgebraicTopology.Homotopy.FreeSimplicialKernel

end
