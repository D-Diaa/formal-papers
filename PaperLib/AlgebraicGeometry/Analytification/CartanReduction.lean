module

public import PaperLib.AlgebraicGeometry.AnalyticMinimalModel.HigherDirectImage
public import PaperLib.AlgebraicGeometry.AnalyticSpace.AnalyticSpaces
public import PaperLib.AlgebraicGeometry.Cohomology.SerreGAGA
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Stalk

import PaperLib.AlgebraicGeometry.AnalyticSpace.CoherenceTransfer
import PaperLib.AlgebraicGeometry.AnalyticSpace.CoherentSheaves
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
import Mathlib.RingTheory.Nakayama
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteType
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Submodule

/-!
# Reduction of Cartan's Theorem A to First Cohomology Vanishing

This module proves, under standard Lean axioms, that on any `T1Space` complex analytic space `X`,
vanishing of `H¹(X, 𝒢)` for all coherent `𝒪_X`-modules `𝒢` implies global stalk generation for
every coherent `𝒪_X`-module `ℱ` (Cartan's Theorem A).

## Main declarations
* `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.instModuleStalk`: the canonical
  `𝒪_{X,x}`-module structure on the stalk `ℱ_x` of an `𝒪_X`-module `ℱ`.
* `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.maximalIdealSubmodule`,
  `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.maximalIdealSheaf`: the maximal-ideal
  submodule `𝔪_x ℱ ⊆ ℱ` of sections whose germ at `x` lies in `𝔪_x • ℱ_x`.
* `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.isCoherent_maximalIdealSheaf`: coherence of
  `𝔪_x ℱ` for any coherent `𝒪_X`-module `ℱ` on a `T1Space` complex analytic space `X`.
* `exists_free_surjective_moduleStalkMap_of_subsingleton_h1` (in namespace
  `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace`): deduction of Cartan's Theorem A from
  vanishing of `H¹` for coherent `𝒪_X`-modules.

## References
* H. Cartan (1951–1952), *Séminaire Henri Cartan*, t. 4, Exposé XVIII.
* H. Grauert & R. Remmert (1979), *Theory of Stein Spaces*, Grundlehren math. Wiss. 236,
  Springer-Verlag, Chapter IV, §2.
-/

public noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry
open scoped ContDiff Manifold

namespace PaperLib.AlgebraicGeometry.ComplexAnalyticSpace

/-! ### 1. Maximal-Ideal Submodule of an Analytic Module -/

section MaximalIdealSubmodule

/-- The stalk `ℱ_x` of an `𝒪_X`-module `ℱ` on a complex analytic space `X` carries the canonical
module structure over the local ring stalk `𝒪_{X,x}`. -/
instance instModuleStalk (X : ComplexAnalyticSpace) (ℱ : X.toLocallyRingedSpace.Modules) (x : X) :
    Module ↑(X.presheaf.stalk x)
      ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) ℱ.val.presheaf x) :=
  SheafOfModules.stalkModule (R := X.toLocallyRingedSpace.sheaf) ℱ x

/-- The maximal-ideal submodule `𝔪_x ℱ ⊆ ℱ` of an `𝒪_X`-module `ℱ` at a point `x : X`,
consisting of sections `s ∈ ℱ(U)` whose germ at `x` lies in `𝔪_x • ℱ_x` whenever `x ∈ U`. -/
def maximalIdealSubmodule (X : ComplexAnalyticSpace)
    (ℱ : X.toLocallyRingedSpace.Modules) (x : X) : ℱ.Submodule where
  obj U :=
    { carrier := { s : ℱ.val.obj U | ∀ hx : x ∈ U.unop,
        TopCat.Presheaf.germ ℱ.val.presheaf U.unop x hx s ∈
          IsLocalRing.maximalIdeal (X.presheaf.stalk x) •
            (⊤ : Submodule (X.presheaf.stalk x)
              (TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) ℱ.val.presheaf x)) }
      zero_mem' hx := by
        have h0 : TopCat.Presheaf.germ ℱ.val.presheaf U.unop x hx (0 : ℱ.val.obj U) = 0 :=
          map_zero _
        exact h0.symm ▸ Submodule.zero_mem _
      add_mem' {s t} hs ht hx := by
        have hadd : TopCat.Presheaf.germ ℱ.val.presheaf U.unop x hx (s + t) =
            TopCat.Presheaf.germ ℱ.val.presheaf U.unop x hx s +
              TopCat.Presheaf.germ ℱ.val.presheaf U.unop x hx t :=
          map_add (TopCat.Presheaf.germ ℱ.val.presheaf U.unop x hx).hom s t
        exact hadd.symm ▸ Submodule.add_mem _ (hs hx) (ht hx)
      smul_mem' c {s} hs hx := by
        have hsm : TopCat.Presheaf.germ ℱ.val.presheaf U.unop x hx (c • s) =
            X.presheaf.germ U.unop x hx c •
              TopCat.Presheaf.germ ℱ.val.presheaf U.unop x hx s :=
          ℱ.val.germ_smul (R := X.presheaf) x U.unop hx c s
        exact hsm.symm ▸ Submodule.smul_mem _ _ (hs hx) }
  map {U V} g {s} hs hx := by
    have hres : TopCat.Presheaf.germ ℱ.val.presheaf V.unop x hx (ℱ.val.map g s) =
        TopCat.Presheaf.germ ℱ.val.presheaf U.unop x (g.unop.le hx) s :=
      TopCat.Presheaf.germ_res_apply ℱ.val.presheaf g.unop x hx s
    exact hres.symm ▸ hs (g.unop.le hx)
  isSheaf U s hs hx := by
    obtain ⟨V, iVU, hsV, hxV⟩ := (Opens.mem_grothendieckTopology _).mp hs x hx
    have hres := TopCat.Presheaf.germ_res_apply ℱ.val.presheaf iVU x hxV s
    rw [← hres]; exact hsV hxV

/-- Definitional unfolding of the section carrier of `maximalIdealSubmodule`. -/
theorem maximalIdealSubmodule_def (X : ComplexAnalyticSpace)
    (ℱ : X.toLocallyRingedSpace.Modules) (x : X) (U : Opens X.carrier) :
    ((maximalIdealSubmodule X ℱ x).obj (op U)).carrier =
      { s : ℱ.val.obj (op U) | ∀ hx : x ∈ U,
        TopCat.Presheaf.germ ℱ.val.presheaf U x hx s ∈
          IsLocalRing.maximalIdeal (X.presheaf.stalk x) •
            (⊤ : Submodule (X.presheaf.stalk x)
              (TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) ℱ.val.presheaf x)) } := by
  rfl

/-- Membership characterization for sections of `maximalIdealSubmodule`. -/
@[grind =]
theorem mem_maximalIdealSubmodule_obj_iff (X : ComplexAnalyticSpace)
    (ℱ : X.toLocallyRingedSpace.Modules) (x : X) (U : Opens X.carrier) (s : ℱ.val.obj (op U)) :
    s ∈ (maximalIdealSubmodule X ℱ x).obj (op U) ↔ ∀ hx : x ∈ U,
      TopCat.Presheaf.germ ℱ.val.presheaf U x hx s ∈
        IsLocalRing.maximalIdeal (X.presheaf.stalk x) •
          (⊤ : Submodule (X.presheaf.stalk x)
            (TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) ℱ.val.presheaf x)) := by
  rfl

/-- The maximal-ideal subsheaf `𝔪_x ℱ` of `ℱ` as an `𝒪_X`-module. -/
abbrev maximalIdealSheaf (X : ComplexAnalyticSpace)
    (ℱ : X.toLocallyRingedSpace.Modules) (x : X) : X.toLocallyRingedSpace.Modules :=
  (maximalIdealSubmodule X ℱ x).toSheafOfModules

end MaximalIdealSubmodule

/-! ### 2. Local Generators of `𝔪_x` and Coherence of `𝔪_x ℱ` -/

section CoherenceOfMaximalIdealSheaf

private lemma mem_span_range_smul_top {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {ι : Type*} [Fintype ι] (a : ι → R) {m : M}
    (hm : m ∈ Ideal.span (Set.range a) • (⊤ : Submodule R M)) :
    ∃ c : ι → M, m = ∑ i, a i • c i := by
  refine Submodule.smul_induction_on hm ?_ ?_
  · intro r hr n _
    obtain ⟨f, hf⟩ := Ideal.mem_span_range_iff_exists_fun.mp hr
    refine ⟨fun i ↦ f i • n, ?_⟩
    rw [← hf, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, mul_smul]
  · intro x y ihx ihy
    obtain ⟨cx, rfl⟩ := ihx
    obtain ⟨cy, rfl⟩ := ihy
    refine ⟨fun i ↦ cx i + cy i, ?_⟩
    simp only [smul_add, Finset.sum_add_distrib]

private lemma mem_finset_inf_opens {T : Type*} [TopologicalSpace T] {ι : Type*}
    (s : Finset ι) (W : ι → Opens T) (x : T) (hx : ∀ i ∈ s, x ∈ W i) :
    x ∈ s.inf W := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Opens.mem_top x
  | insert a t ha ih =>
    rw [Finset.inf_insert]
    exact ⟨hx a (Finset.mem_insert_self a t),
      ih fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)⟩

private lemma exists_local_separating_vanishing (X : ComplexAnalyticSpace) (x : X) :
    ∃ (U : Opens X.carrier) (hxU : x ∈ U) (n : ℕ) (c : Fin n → X.presheaf.obj (op U)),
      (∀ r, X.evalAt U x hxU (c r) = 0) ∧
      (∀ y, ∀ hy : y ∈ U, y ≠ x → ∃ r, X.evalAt U y hy (c r) ≠ 0) := by
  obtain ⟨U, hxU, n, M, e, he⟩ :=
    (LocallyRingedSpace.isComplexAnalytic_iff _ _).mp X.isComplexAnalytic x
  let jLRS := X.toLocallyRingedSpace.ofRestrict U.isOpenEmbedding
  let XR : ComplexAnalyticSpace := ⟨_, jLRS ≫ X.toSpecComplex, M.isComplexAnalytic.of_iso e he⟩
  let j : XR ⟶ X := ⟨jLRS, rfl⟩
  let eAn : XR ≅ M.toComplexAnalyticSpace := ComplexAnalyticSpace.isoOfLRSIso e he
  let ιM : M.toComplexAnalyticSpace ⟶
      ComplexAnalyticSpace.ofManifold (Fin n → ℂ) M.domain := ⟨M.ambientι, rfl⟩
  let φ : XR ⟶ ComplexAnalyticSpace.ofManifold (Fin n → ℂ) M.domain := eAn.hom ≫ ιM
  let z₀ : Fin n → ℂ := (φ.toLRSHom.base ⟨x, hxU⟩).1
  let cM (r : Fin n) :
      (ComplexAnalyticSpace.ofManifold (Fin n → ℂ) M.domain).presheaf.obj (op ⊤) :=
    (holomorphicSectionEquiv (E := Fin n → ℂ) (M := M.domain) ⊤).symm
      ⟨fun z ↦ z.1.1 r - z₀ r, fun z ↦ by
        have hval : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
            (fun w : (⊤ : Opens M.domain) ↦ w.1.1) :=
          ((contMDiff_subtype_val (n := (1 : ℕ∞ω))).comp
            (contMDiff_subtype_val (n := (1 : ℕ∞ω)))).mdifferentiable one_ne_zero
        have hproj : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ)
            (fun v : Fin n → ℂ ↦ v r) :=
          (ContinuousLinearMap.proj (R := ℂ) (ι := Fin n) (φ := fun _ ↦ ℂ) r
            ).differentiable.mdifferentiable
        exact ((hproj.comp hval) z).sub (mdifferentiableAt_const (c := z₀ r))⟩
  have htopEq : U.isOpenEmbedding.isOpenMap.functor.obj (⊤ : Opens XR.carrier) = U :=
    Opens.ext <| by change Subtype.val '' (Set.univ : Set U) = (U : Set X); simp
  let cX (r : Fin n) : X.presheaf.obj (op U) :=
    X.presheaf.map (eqToHom htopEq.symm).op (φ.toLRSHom.c.app (op ⊤) (cM r))
  have hev (r : Fin n) (y : X) (hy : y ∈ U) :
      X.evalAt U y hy (cX r) = (φ.toLRSHom.base ⟨y, hy⟩).1 r - z₀ r := by
    let yU : XR := ⟨y, hy⟩
    have hmapU : (Opens.map j.toLRSHom.base).obj U = ⊤ :=
      Opens.ext <| Set.ext fun ⟨w, hw⟩ ↦ ⟨fun _ ↦ trivial, fun _ ↦ hw⟩
    have h1 : X.evalAt U y hy (cX r) =
        XR.evalAt ⊤ yU (Opens.mem_top yU) (φ.toLRSHom.c.app (op ⊤) (cM r)) := by
      have hres := ComplexAnalyticSpace.evalAt_c_app j U yU hy (cX r)
      have hmap : j.toLRSHom.c.app (op U) (cX r) =
          XR.presheaf.map (eqToHom hmapU).op (φ.toLRSHom.c.app (op ⊤) (cM r)) := by
        let f₁ : U ⟶ U.isOpenEmbedding.isOpenMap.functor.obj (⊤ : Opens XR.carrier) :=
          eqToHom htopEq.symm
        let f₂ : U.isOpenEmbedding.isOpenMap.functor.obj ((Opens.map j.toLRSHom.base).obj U) ⟶ U :=
          U.isOpenEmbedding.isOpenMap.adjunction.counit.app U
        let f₃ : U.isOpenEmbedding.isOpenMap.functor.obj ((Opens.map j.toLRSHom.base).obj U) ⟶
            U.isOpenEmbedding.isOpenMap.functor.obj (⊤ : Opens XR.carrier) :=
          U.isOpenEmbedding.isOpenMap.functor.map (eqToHom hmapU)
        have hcomp : f₂ ≫ f₁ = f₃ := Subsingleton.elim _ _
        change (X.presheaf.map f₁.op ≫ X.presheaf.map f₂.op) (φ.toLRSHom.c.app (op ⊤) (cM r)) =
          X.presheaf.map f₃.op (φ.toLRSHom.c.app (op ⊤) (cM r))
        rw [← X.presheaf.map_comp, ← op_comp, hcomp]
      have h2 := congrArg (XR.evalAt ((Opens.map j.toLRSHom.base).obj U) yU hy) hmap
      exact hres.symm.trans (h2.trans (ComplexAnalyticSpace.evalAt_res XR (eqToHom hmapU) yU hy _))
    have h2 : XR.evalAt ⊤ yU (Opens.mem_top yU) (φ.toLRSHom.c.app (op ⊤) (cM r)) =
        (ComplexAnalyticSpace.ofManifold (Fin n → ℂ) M.domain).evalAt ⊤
          (φ.toLRSHom.base yU) (Opens.mem_top _) (cM r) :=
      ComplexAnalyticSpace.evalAt_c_app φ ⊤ yU (Opens.mem_top _) (cM r)
    exact h1.trans <| h2.trans <|
      (ComplexAnalyticSpace.evalAt_ofManifold (Fin n → ℂ) M.domain ⊤ _ _ (cM r)).trans
        (holomorphicSectionEquiv_symm_apply_coe (E := Fin n → ℂ) (M := M.domain) ⊤ _ _)
  refine ⟨U, hxU, n, cX, fun r ↦ by rw [hev r x hxU, sub_self], fun y hy hne ↦ ?_⟩
  have heInj : Function.Injective eAn.hom.toLRSHom.base := fun a b hab ↦ by
    have hinv := congrArg eAn.inv.toLRSHom.base hab
    have ha : eAn.inv.toLRSHom.base (eAn.hom.toLRSHom.base a) = a :=
      congrArg (fun f : XR ⟶ XR ↦ f.toLRSHom.base a) eAn.hom_inv_id
    have hb : eAn.inv.toLRSHom.base (eAn.hom.toLRSHom.base b) = b :=
      congrArg (fun f : XR ⟶ XR ↦ f.toLRSHom.base b) eAn.hom_inv_id
    exact ha.symm.trans (hinv.trans hb)
  have hφInj : Function.Injective (fun w : XR ↦ (φ.toLRSHom.base w).1) :=
    Subtype.val_injective.comp (M.idealSheaf.isClosedEmbedding_subspaceι_base.injective.comp heInj)
  have hneVec : (φ.toLRSHom.base ⟨y, hy⟩).1 ≠ z₀ :=
    hφInj.ne (fun h ↦ hne (congrArg Subtype.val h))
  have hex : ∃ r : Fin n, (φ.toLRSHom.base ⟨y, hy⟩).1 r ≠ z₀ r := by
    by_contra h
    push Not at h
    exact hneVec (funext h)
  obtain ⟨r, hr⟩ := hex
  exact ⟨r, by rw [hev r y hy]; exact sub_ne_zero.mpr hr⟩

private lemma exists_local_maximalIdeal_generators (X : ComplexAnalyticSpace) (x : X) :
    ∃ (V : Opens X.carrier) (hxV : x ∈ V) (k : ℕ) (g : Fin k → X.presheaf.obj (op V)),
      (∀ i, X.evalAt V x hxV (g i) = 0) ∧
      (Ideal.span (Set.range fun i ↦ X.presheaf.germ V x hxV (g i)) =
        IsLocalRing.maximalIdeal (X.presheaf.stalk x)) ∧
      (∀ y, ∀ hy : y ∈ V, y ≠ x → ∃ i, IsUnit (X.presheaf.germ V y hy (g i))) := by
  classical
  obtain ⟨U, hxU, n, cX, hc0, hcSep⟩ := exists_local_separating_vanishing X x
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
  let m : ℕ := S.card
  let eS : Fin m ≃ S := S.equivFin.symm
  have hgerm : ∀ i : Fin m, ∃ (W : Opens X.carrier) (_ : x ∈ W) (s : X.presheaf.obj (op W)),
      X.presheaf.germ W x ‹_› s = (eS i).1 := fun i ↦
    TopCat.Presheaf.exists_germ_eq X.presheaf (eS i).1
  choose W hxW s₀ hs₀ using hgerm
  let V : Opens X.carrier := U ⊓ Finset.univ.inf W
  have hxV : x ∈ V := ⟨hxU, mem_finset_inf_opens Finset.univ W x fun i _ ↦ hxW i⟩
  have hVU : V ≤ U := inf_le_left
  have hVW (i : Fin m) : V ≤ W i := inf_le_right.trans (Finset.inf_le (Finset.mem_univ i))
  let hV (i : Fin m) : X.presheaf.obj (op V) := X.presheaf.map (homOfLE (hVW i)).op (s₀ i)
  let cV (r : Fin n) : X.presheaf.obj (op V) := X.presheaf.map (homOfLE hVU).op (cX r)
  let g : Fin (m + n) → X.presheaf.obj (op V) := Fin.addCases hV cV
  have hgGermH (i : Fin m) : X.presheaf.germ V x hxV (hV i) = (eS i).1 :=
    (X.presheaf.germ_res_apply (homOfLE (hVW i)) x hxV (s₀ i)).trans (hs₀ i)
  have hg0 : ∀ i, X.evalAt V x hxV (g i) = 0 := by
    intro i
    refine Fin.addCases (fun j ↦ ?_) (fun r ↦ ?_) i
    · simp only [g, Fin.addCases_left, ComplexAnalyticSpace.evalAt_apply, hgGermH]
      have hmem : (eS j).1 ∈ RingHom.ker (X.stalkEval x) := by
        rw [X.ker_stalkEval, ← hS]; exact Ideal.subset_span (eS j).2
      exact hmem
    · simp only [g, Fin.addCases_right, cV, ComplexAnalyticSpace.evalAt_res]
      exact hc0 r
  refine ⟨V, hxV, m + n, g, hg0, le_antisymm ?_ ?_, ?_⟩
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, ← X.ker_stalkEval, RingHom.mem_ker, ← ComplexAnalyticSpace.evalAt_apply]
    exact hg0 i
  · rw [← hS, Ideal.span_le]
    intro a ha
    have hi : X.presheaf.germ V x hxV (g (Fin.castAdd n (eS.symm ⟨a, ha⟩))) = a := by
      simp only [g, Fin.addCases_left, hgGermH, Equiv.apply_symm_apply]
    exact Ideal.subset_span ⟨Fin.castAdd n (eS.symm ⟨a, ha⟩), hi⟩
  · intro y hy hne
    obtain ⟨r, hr⟩ := hcSep y (hVU hy) hne
    refine ⟨Fin.natAdd m r, ?_⟩
    rw [← IsLocalRing.notMem_maximalIdeal, ← X.ker_stalkEval, RingHom.mem_ker]
    simpa only [g, Fin.addCases_right, cV, ← ComplexAnalyticSpace.evalAt_apply,
      ComplexAnalyticSpace.evalAt_res] using hr

private noncomputable def smulOverSubmodule (X : ComplexAnalyticSpace)
    (ℱ : X.toLocallyRingedSpace.Modules) (x : X) (V : Opens X.carrier) (hxV : x ∈ V)
    (s : X.presheaf.obj (op V)) (hs0 : X.evalAt V x hxV s = 0) :
    ℱ.over V ⟶ (maximalIdealSheaf X ℱ x).over V :=
  let R := X.toLocallyRingedSpace.ringCatSheaf.over V
  let M₁ := ℱ.over V
  let M₂ := (maximalIdealSheaf X ℱ x).over V
  let fW (W : (Over V)ᵒᵖ) :
      let _ := (M₁.val.obj W).isModule; let _ := (M₂.val.obj W).isModule
      M₁.val.obj W →ₗ[R.obj.obj W] M₂.val.obj W :=
    let _ := (M₁.val.obj W).isModule; let _ := (M₂.val.obj W).isModule
    let sW : R.obj.obj W := X.presheaf.map W.unop.hom.op s
    { toFun := fun t ↦
        ⟨sW • t, fun hxW ↦ by
          have hsm : TopCat.Presheaf.germ ℱ.val.presheaf W.unop.left x hxW (sW • t) =
              X.presheaf.germ W.unop.left x hxW sW •
                TopCat.Presheaf.germ ℱ.val.presheaf W.unop.left x hxW t :=
            ℱ.val.germ_smul (R := X.presheaf) x W.unop.left hxW sW t
          have hres : X.presheaf.germ W.unop.left x hxW sW = X.presheaf.germ V x hxV s :=
            X.presheaf.germ_res_apply W.unop.hom x hxW s
          have hmem : X.presheaf.germ V x hxV s ∈
              IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
            rw [← X.ker_stalkEval, RingHom.mem_ker, ← ComplexAnalyticSpace.evalAt_apply]
            exact hs0
          exact (hsm.trans (congrArg (· • _) hres)).symm ▸
            Submodule.smul_mem_smul hmem Submodule.mem_top⟩
      map_add' := fun a b ↦ Subtype.ext (smul_add sW a b)
      map_smul' := fun r a ↦ Subtype.ext <| by
        change sW • (r • a) = r • (sW • a)
        rw [smul_smul, smul_smul]
        congr 1
        exact mul_comm (G := X.presheaf.obj (op W.unop.left)) sW r }
  let app (W : (Over V)ᵒᵖ) : M₁.val.obj W ⟶ M₂.val.obj W :=
    @ModuleCat.ofHom (R.obj.obj W) _ (M₁.val.obj W) (M₂.val.obj W)
      _ (M₁.val.obj W).isModule _ (M₂.val.obj W).isModule (fW W)
  { val :=
      { app := app
        naturality := fun {W₁ W₂} f ↦ ModuleCat.hom_ext <| LinearMap.ext fun t ↦ Subtype.ext <| by
          let R₀ := X.toLocallyRingedSpace.ringCatSheaf.obj
          let sR : R₀.obj (op V) := s
          let t' : ℱ.val.obj (op W₁.unop.left) := t
          let s₁ : R₀.obj (op W₁.unop.left) := R₀.map W₁.unop.hom.op sR
          let s₂ : R₀.obj (op W₂.unop.left) := R₀.map W₂.unop.hom.op sR
          change s₂ • (ℱ.val.map f.unop.left.op t' : ℱ.val.obj (op W₂.unop.left)) =
            ℱ.val.map f.unop.left.op (s₁ • t')
          have hsm : (ℱ.val.map f.unop.left.op (s₁ • t') : ℱ.val.obj (op W₂.unop.left)) =
              (R₀.map f.unop.left.op s₁) •
                (ℱ.val.map f.unop.left.op t' : ℱ.val.obj (op W₂.unop.left)) :=
            (ℱ.val.map f.unop.left.op).hom.map_smul s₁ t'
          have hcomp : R₀.map f.unop.left.op s₁ = s₂ := by
            dsimp only [s₁, s₂]; rw [← Functor.map_comp_apply, ← op_comp, Over.w f.unop]
          exact (hsm.trans (congrArg (· • _) hcomp)).symm } }

private lemma epi_smulOverBiproduct (X : ComplexAnalyticSpace)
    (ℱ : X.toLocallyRingedSpace.Modules) (x : X) (V : Opens X.carrier) (hxV : x ∈ V)
    (k : ℕ) (g : Fin k → X.presheaf.obj (op V))
    (hg0 : ∀ i, X.evalAt V x hxV (g i) = 0)
    (hgSpan : Ideal.span (Set.range fun i ↦ X.presheaf.germ V x hxV (g i)) =
      IsLocalRing.maximalIdeal (X.presheaf.stalk x))
    (hgUnit : ∀ y, ∀ hy : y ∈ V, y ≠ x → ∃ i, IsUnit (X.presheaf.germ V y hy (g i))) :
    Epi (Limits.biproduct.desc (f := fun _ : Fin k ↦ ℱ.over V)
      (fun i ↦ smulOverSubmodule X ℱ x V hxV (g i) (hg0 i))) := by
  classical
  let R₀ := X.toLocallyRingedSpace.ringCatSheaf.obj
  let gR (i : Fin k) : R₀.obj (op V) := g i
  let R := X.toLocallyRingedSpace.ringCatSheaf.over V
  let F := fun _ : Fin k ↦ ℱ.over V
  let μ : ⨁ F ⟶ (maximalIdealSheaf X ℱ x).over V :=
    Limits.biproduct.desc (fun i ↦ smulOverSubmodule X ℱ x V hxV (g i) (hg0 i))
  refine (SheafOfModules.toSheaf R).epi_of_epi_map ?_
  rw [← CategoryTheory.Sheaf.isLocallySurjective_iff_epi']
  refine ⟨fun {W} s ↦ ?_⟩
  let s' : ((maximalIdealSheaf X ℱ x).over V).val.obj (op W) := s
  rw [CategoryTheory.GrothendieckTopology.mem_over_iff]
  intro y hyW
  have hval (W' : Over V) (f : W' ⟶ W) (t : Fin k → ℱ.val.obj (op W'.left))
      (heq : ∑ i : Fin k, (R₀.map W'.hom.op (gR i)) • t i =
        (ℱ.val.map f.left.op s'.1 : ℱ.val.obj (op W'.left))) :
      ∃ u : (⨁ F).val.obj (op W'), μ.val.app (op W') u =
        ((maximalIdealSheaf X ℱ x).over V).val.map f.op s := by
    let u : (⨁ F).val.obj (op W') :=
      ∑ i : Fin k, (Limits.biproduct.ι F i).val.app (op W') (t i)
    refine ⟨u, Subtype.ext ?_⟩
    change ((μ.val.app (op W')) u).1 = (ℱ.val.map f.left.op s'.1 : ℱ.val.obj (op W'.left))
    have hsum : μ.val.app (op W') u =
        ∑ i : Fin k, (smulOverSubmodule X ℱ x V hxV (g i) (hg0 i)).val.app (op W') (t i) := by
      dsimp only [u]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ((Limits.biproduct.ι F i ≫ μ).val.app (op W')) (t i) = _
      rw [Limits.biproduct.ι_desc]
    rw [hsum]
    have hcoe : (∑ i : Fin k,
        (smulOverSubmodule X ℱ x V hxV (g i) (hg0 i)).val.app (op W') (t i) :
          ((maximalIdealSheaf X ℱ x).over V).val.obj (op W')).1 =
        ∑ i : Fin k, (R₀.map W'.hom.op (gR i)) • t i :=
      Submodule.coe_sum ((maximalIdealSubmodule X ℱ x).obj (op W'.left))
        (fun i ↦ (smulOverSubmodule X ℱ x V hxV (g i) (hg0 i)).val.app (op W') (t i)) Finset.univ
    exact hcoe.trans heq
  by_cases hyx : y = x
  · subst hyx
    have hsMem : TopCat.Presheaf.germ ℱ.val.presheaf W.left y hyW s'.1 ∈
        Ideal.span (Set.range fun i ↦ X.presheaf.germ V y hxV (g i)) •
          (⊤ : Submodule (X.presheaf.stalk y)
            (TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) ℱ.val.presheaf y)) := by
      rw [hgSpan]; exact s'.2 hyW
    obtain ⟨m, hm⟩ := mem_span_range_smul_top _ hsMem
    have hlift : ∀ i : Fin k, ∃ (Wi : Opens X.carrier) (_ : y ∈ Wi) (ti : ℱ.val.obj (op Wi)),
        TopCat.Presheaf.germ ℱ.val.presheaf Wi y ‹_› ti = m i := fun i ↦
      TopCat.Presheaf.exists_germ_eq ℱ.val.presheaf (m i)
    choose Wi hyWi ti hti using hlift
    let W₁ : Opens X.carrier := W.left ⊓ Finset.univ.inf Wi
    have hyW₁ : y ∈ W₁ := ⟨hyW, mem_finset_inf_opens Finset.univ Wi y fun i _ ↦ hyWi i⟩
    have hW₁W : W₁ ≤ W.left := inf_le_left
    have hW₁Wi (i : Fin k) : W₁ ≤ Wi i :=
      inf_le_right.trans (Finset.inf_le (Finset.mem_univ i))
    let t₁ (i : Fin k) : ℱ.val.obj (op W₁) := ℱ.val.map (homOfLE (hW₁Wi i)).op (ti i)
    let lhs₁ : ℱ.val.obj (op W₁) :=
      ∑ i : Fin k, (R₀.map (homOfLE (hW₁W.trans W.hom.le)).op (gR i)) • t₁ i
    let rhs₁ : ℱ.val.obj (op W₁) := ℱ.val.map (homOfLE hW₁W).op s'.1
    have hgermEq : TopCat.Presheaf.germ ℱ.val.presheaf W₁ y hyW₁ lhs₁ =
        TopCat.Presheaf.germ ℱ.val.presheaf W₁ y hyW₁ rhs₁ := by
      have hr : TopCat.Presheaf.germ ℱ.val.presheaf W₁ y hyW₁ rhs₁ =
          TopCat.Presheaf.germ ℱ.val.presheaf W.left y hyW s'.1 :=
        TopCat.Presheaf.germ_res_apply ℱ.val.presheaf (homOfLE hW₁W) y hyW₁ s'.1
      rw [hr, hm]
      have hsumG : TopCat.Presheaf.germ ℱ.val.presheaf W₁ y hyW₁ lhs₁ =
          ∑ i : Fin k, TopCat.Presheaf.germ ℱ.val.presheaf W₁ y hyW₁
            ((R₀.map (homOfLE (hW₁W.trans W.hom.le)).op (gR i)) • t₁ i) :=
        map_sum (TopCat.Presheaf.germ ℱ.val.presheaf W₁ y hyW₁).hom _ _
      rw [hsumG]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsm : TopCat.Presheaf.germ ℱ.val.presheaf W₁ y hyW₁
          ((R₀.map (homOfLE (hW₁W.trans W.hom.le)).op (gR i)) • t₁ i) =
          X.presheaf.germ W₁ y hyW₁ (X.presheaf.map (homOfLE (hW₁W.trans W.hom.le)).op (g i)) •
            TopCat.Presheaf.germ ℱ.val.presheaf W₁ y hyW₁ (t₁ i) :=
        ℱ.val.germ_smul (R := X.presheaf) y W₁ hyW₁ _ (t₁ i)
      rw [hsm, X.presheaf.germ_res_apply (homOfLE (hW₁W.trans W.hom.le)) y hyW₁ (g i)]
      have ht : TopCat.Presheaf.germ ℱ.val.presheaf W₁ y hyW₁ (t₁ i) = m i :=
        (TopCat.Presheaf.germ_res_apply ℱ.val.presheaf (homOfLE (hW₁Wi i)) y hyW₁ (ti i)).trans
          (hti i)
      rw [ht]
    obtain ⟨W', hyW', i₁, i₂, hres⟩ :=
      TopCat.Presheaf.germ_eq ℱ.val.presheaf y hyW₁ hyW₁ lhs₁ rhs₁ hgermEq
    have hW'W : W' ≤ W.left := i₁.le.trans hW₁W
    let W'o : Over V := Over.mk (homOfLE (hW'W.trans W.hom.le))
    let f : W'o ⟶ W := Over.homMk (homOfLE hW'W)
    refine ⟨W', homOfLE hW'W, ?_, hyW'⟩
    rw [Sieve.overEquiv_iff]
    let t' (i : Fin k) : ℱ.val.obj (op W'o.left) := ℱ.val.map i₁.op (t₁ i)
    obtain ⟨u, hu⟩ := hval W'o f t' <| by
      have h1 : (ℱ.val.map i₁.op lhs₁ : ℱ.val.obj (op W'o.left)) =
          ∑ i : Fin k, (R₀.map W'o.hom.op (gR i)) • t' i := by
        dsimp only [lhs₁]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsm : (ℱ.val.map i₁.op
              ((R₀.map (homOfLE (hW₁W.trans W.hom.le)).op (gR i)) • t₁ i) :
                ℱ.val.obj (op W'o.left)) =
            (R₀.map i₁.op (R₀.map (homOfLE (hW₁W.trans W.hom.le)).op (gR i))) • t' i :=
          (ℱ.val.map i₁.op).hom.map_smul _ (t₁ i)
        have hcomp : R₀.map i₁.op
              (R₀.map (homOfLE (hW₁W.trans W.hom.le)).op (gR i)) =
            R₀.map W'o.hom.op (gR i) := by
          rw [← Functor.map_comp_apply, ← op_comp]; congr 2
        exact hsm.trans (congrArg (· • t' i) hcomp)
      have h2 : (ℱ.val.map i₂.op rhs₁ : ℱ.val.obj (op W'o.left)) =
          (ℱ.val.map f.left.op s'.1 : ℱ.val.obj (op W'o.left)) := by
        dsimp only [rhs₁]
        rw [← PresheafOfModules.map_comp_apply]; rfl
      exact h1.symm.trans (hres.trans h2)
    exact ⟨u, hu⟩
  · obtain ⟨i₀, u, hu⟩ := hgUnit y (W.hom.le hyW) hyx
    obtain ⟨W₁, hyW₁, r₁, hr₁⟩ :=
      TopCat.Presheaf.exists_germ_eq X.presheaf ((u⁻¹ : (X.presheaf.stalk y)ˣ) : X.presheaf.stalk y)
    let W₂ : Opens X.carrier := W.left ⊓ W₁
    have hyW₂ : y ∈ W₂ := ⟨hyW, hyW₁⟩
    have hW₂W : W₂ ≤ W.left := inf_le_left
    have hW₂W₁ : W₂ ≤ W₁ := inf_le_right
    let r₂ : X.presheaf.obj (op W₂) := X.presheaf.map (homOfLE hW₂W₁).op r₁
    let g₂ : X.presheaf.obj (op W₂) := X.presheaf.map (homOfLE (hW₂W.trans W.hom.le)).op (g i₀)
    have hmulGerm : X.presheaf.germ W₂ y hyW₂ (g₂ * r₂) = X.presheaf.germ W₂ y hyW₂ 1 := by
      rw [map_mul, map_one, X.presheaf.germ_res_apply (homOfLE (hW₂W.trans W.hom.le)) y hyW₂ (g i₀),
        X.presheaf.germ_res_apply (homOfLE hW₂W₁) y hyW₂ r₁, ← hu, hr₁, Units.mul_inv]
    obtain ⟨W', hyW', i₁, i₂, hres⟩ :=
      TopCat.Presheaf.germ_eq X.presheaf y hyW₂ hyW₂ (g₂ * r₂) 1 hmulGerm
    have hW'W : W' ≤ W.left := i₁.le.trans hW₂W
    let W'o : Over V := Over.mk (homOfLE (hW'W.trans W.hom.le))
    let f : W'o ⟶ W := Over.homMk (homOfLE hW'W)
    let r₂R : R₀.obj (op W₂) := r₂
    let g₂R : R₀.obj (op W₂) := g₂
    let r' : R₀.obj (op W'o.left) := R₀.map i₁.op r₂R
    have hgr' : R₀.map W'o.hom.op (gR i₀) * r' = 1 := by
      have h1 : R₀.map i₁.op (g₂R * r₂R) = R₀.map W'o.hom.op (gR i₀) * r' := by
        rw [map_mul]
        have hgEq : R₀.map i₁.op g₂R = R₀.map W'o.hom.op (gR i₀) := by
          change R₀.map i₁.op (R₀.map (homOfLE (hW₂W.trans W.hom.le)).op (gR i₀)) = _
          rw [← Functor.map_comp_apply, ← op_comp]; congr 2
        rw [hgEq]
      have h2 : R₀.map i₂.op (1 : R₀.obj (op W₂)) = 1 := map_one _
      exact h1.symm.trans (hres.trans h2)
    refine ⟨W', homOfLE hW'W, ?_, hyW'⟩
    rw [Sieve.overEquiv_iff]
    let sW' : ℱ.val.obj (op W'o.left) := ℱ.val.map f.left.op s'.1
    obtain ⟨v, hv⟩ := hval W'o f (fun i ↦ if i = i₀ then r' • sW' else 0) <| by
      rw [Finset.sum_eq_single i₀]
      · simp only [↓reduceIte, smul_smul, hgr', one_smul]; rfl
      · intro i _ hne; simp only [hne, ↓reduceIte, smul_zero]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    exact ⟨v, hv⟩

/-- For any coherent `𝒪_X`-module `ℱ` on a `T1Space` complex analytic space `X` and any point
`x : X`, the maximal-ideal subsheaf `𝔪_x ℱ` is coherent. -/
theorem isCoherent_maximalIdealSheaf (X : ComplexAnalyticSpace) [T1Space X.carrier]
    (ℱ : X.toLocallyRingedSpace.Modules)
    [hℱ : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent ℱ] (x : X) :
    PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent
      (maximalIdealSheaf X ℱ x) := by
  let Z := X.toLocallyRingedSpace
  obtain ⟨V, hxV, k, g, hg0, hgSpan, hgUnit⟩ := exists_local_maximalIdeal_generators X x
  let Ucov : Bool → Opens X.carrier := fun b ↦
    if b then V else ⟨{x}ᶜ, isClosed_singleton.isOpen_compl⟩
  have hcov : ⨆ b, Ucov b = ⊤ := Opens.ext <| Set.eq_univ_iff_forall.mpr fun y ↦ by
    rw [Opens.coe_iSup, Set.mem_iUnion]
    by_cases hyx : y = x
    · subst hyx; exact ⟨true, hxV⟩
    · exact ⟨false, hyx⟩
  refine LocallyRingedSpace.Modules.IsCoherent.of_iSup_eq_top _ Ucov hcov fun b ↦ ?_
  cases b with
  | false =>
    let U₁ : Opens X.carrier := ⟨{x}ᶜ, isClosed_singleton.isOpen_compl⟩
    let R₁ := Z.ringCatSheaf.over U₁
    let M₁ := (maximalIdealSheaf X ℱ x).over U₁
    let M₂ := ℱ.over U₁
    let eW (W : (Over U₁)ᵒᵖ) :
        let _ := (M₁.val.obj W).isModule; let _ := (M₂.val.obj W).isModule
        M₁.val.obj W ≃ₗ[R₁.obj.obj W] M₂.val.obj W :=
      let _ := (M₁.val.obj W).isModule; let _ := (M₂.val.obj W).isModule
      { toFun := fun s ↦ s.1
        invFun := fun s ↦ ⟨s, fun hxW ↦ absurd rfl (W.unop.hom.le hxW)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let app (W : (Over U₁)ᵒᵖ) : M₁.val.obj W ≅ M₂.val.obj W :=
      let _ := (M₁.val.obj W).isModule; let _ := (M₂.val.obj W).isModule
      LinearEquiv.toModuleIso (eW W)
    let eOver : M₁ ≅ M₂ := (SheafOfModules.fullyFaithfulForget _).preimageIso <|
      PresheafOfModules.isoMk app fun {_ _} _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl
    let j₁ := Z.ofRestrict U₁.isOpenEmbedding
    let eRes : (maximalIdealSheaf X ℱ x).restrict j₁ ≅ ℱ.restrict j₁ :=
      ((LocallyRingedSpace.Modules.overFunctorEquiv Z U₁).app (maximalIdealSheaf X ℱ x)).symm ≪≫
        (LocallyRingedSpace.Modules.overEquiv Z U₁).functor.mapIso eOver ≪≫
        (LocallyRingedSpace.Modules.overFunctorEquiv Z U₁).app ℱ
    exact @PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent.of_iso _ _ _
      eRes.symm inferInstance
  | true =>
    let jV := Z.ofRestrict V.isOpenEmbedding
    let ZV := Z.restrict V.isOpenEmbedding
    let EV := LocallyRingedSpace.Modules.overEquiv Z V
    let F := fun _ : Fin k ↦ ℱ.over V
    let μ : ⨁ F ⟶ (maximalIdealSheaf X ℱ x).over V :=
      Limits.biproduct.desc (fun i ↦ smulOverSubmodule X ℱ x V hxV (g i) (hg0 i))
    have hEpiμ : Epi μ := epi_smulOverBiproduct X ℱ x V hxV k g hg0 hgSpan hgUnit
    have hEpiEV : Epi (EV.functor.map μ) :=
      @Functor.PreservesEpimorphisms.preserves _ _ _ _ _
        (Functor.preservesEpimorphisms_of_adjunction EV.toAdjunction) _ _ μ hEpiμ
    have hCohBiprod : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent
        (EV.functor.obj (⨁ F)) := by
      have hLim : IsLimit (EV.functor.mapCone (Limits.biproduct.bicone F).toCone) :=
        isLimitOfPreserves EV.functor (Limits.biproduct.isLimit F)
      refine (PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent_apply _).mp <|
        (PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent ZV).prop_of_isLimit
          hLim fun ⟨i⟩ ↦
        (PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent_apply _).mpr <|
          @PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent.of_iso _ _ _
            ((LocallyRingedSpace.Modules.overFunctorEquiv Z V).app ℱ).symm inferInstance
    have hFtOver : (EV.functor.obj ((maximalIdealSheaf X ℱ x).over V)).IsFiniteType :=
      @LocallyRingedSpace.Modules.isFiniteType_of_epi ZV _ _ (EV.functor.map μ) hEpiEV
        hCohBiprod.toIsFiniteType
    have _ : ((SheafOfModules.overFunctor Z.ringCatSheaf V ⋙ EV.functor).obj
        (maximalIdealSheaf X ℱ x)).IsFiniteType := hFtOver
    have hFtRes : ((maximalIdealSheaf X ℱ x).restrict jV).IsFiniteType :=
      SheafOfModules.IsFiniteType.of_iso
        ((LocallyRingedSpace.Modules.overFunctorEquiv Z V).app (maximalIdealSheaf X ℱ x))
    have hMonoRes : Mono ((LocallyRingedSpace.Modules.restrictFunctor jV).map
        (maximalIdealSubmodule X ℱ x).ι) :=
      (LocallyRingedSpace.Modules.restrictFunctor jV).map_mono (maximalIdealSubmodule X ℱ x).ι
    exact @LocallyRingedSpace.Modules.IsCoherent.of_mono_of_isFiniteType ZV _ _
      ((LocallyRingedSpace.Modules.restrictFunctor jV).map (maximalIdealSubmodule X ℱ x).ι)
      hMonoRes hFtRes inferInstance

end CoherenceOfMaximalIdealSheaf

/-! ### 3. Skyscraper Lifting, Nakayama's Lemma, and Cartan's Theorem A from `H¹ = 0` -/

section CartanAFromH1

private lemma exact_moduleStalkMap_of_cokernel {Z : LocallyRingedSpace.{0}}
    {M N : Z.Modules} (f : M ⟶ N) (x : Z) (n : Z.moduleStalk N x)
    (hn : Z.moduleStalkMap (Limits.cokernel.π f) x n = 0) :
    ∃ m : Z.moduleStalk M x, Z.moduleStalkMap f x m = n := by
  let F : Z.Modules ⥤ Ab.{0} :=
    SheafOfModules.toSheaf.{0} Z.ringCatSheaf ⋙
      (TopCat.Sheaf.forget Ab.{0} Z.carrier ⋙ TopCat.Presheaf.stalkFunctor Ab.{0} x)
  have _ : PreservesFiniteColimits F :=
    @comp_preservesFiniteColimits _ _ _ _ _ _ _ _
      TauCeti.SheafOfModules.preservesFiniteColimits_toSheaf inferInstance
  let e : F ≅ (SheafOfModules.forget Z.ringCatSheaf ⋙
      PresheafOfModules.toPresheaf Z.ringCatSheaf.obj) ⋙
      TopCat.Presheaf.stalkFunctor Ab.{0} x :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (SheafOfModules.toSheafCompSheafToPresheafIso Z.ringCatSheaf)
        (TopCat.Presheaf.stalkFunctor Ab.{0} x)
  let S : ShortComplex Z.Modules :=
    ShortComplex.mk f (Limits.cokernel.π f) (Limits.cokernel.condition f)
  have hEx : (S.map F).Exact :=
    ShortComplex.exact_of_g_is_cokernel (S.map F)
      (CokernelCofork.mapIsColimit _ (Limits.cokernelIsCokernel f) F)
  let eM := e.app M
  let eN := e.app N
  let eQ := e.app (Limits.cokernel f)
  let y : F.obj N := eN.inv n
  have hy0 : F.map (Limits.cokernel.π f) y = 0 := by
    have h1 := ConcreteCategory.congr_hom (e.hom.naturality (Limits.cokernel.π f)) y
    have h2 : eQ.hom (F.map (Limits.cokernel.π f) y) = 0 := by
      have h3 : eN.hom (eN.inv n) = n := ConcreteCategory.congr_hom eN.inv_hom_id n
      exact h1.trans (by
        change Z.moduleStalkMap (Limits.cokernel.π f) x (eN.hom (eN.inv n)) = 0
        rw [h3, hn])
    have h4 : eQ.inv (eQ.hom (F.map (Limits.cokernel.π f) y)) = F.map (Limits.cokernel.π f) y :=
      ConcreteCategory.congr_hom eQ.hom_inv_id _
    exact h4.symm.trans ((congrArg eQ.inv h2).trans (map_zero eQ.inv.hom))
  obtain ⟨z, hz⟩ := ((S.map F).ab_exact_iff).mp hEx y hy0
  refine ⟨eM.hom z, ?_⟩
  have h1 := ConcreteCategory.congr_hom (e.hom.naturality f) z
  have h3 : eN.hom (eN.inv n) = n := ConcreteCategory.congr_hom eN.inv_hom_id n
  exact h1.symm.trans ((congrArg eN.hom hz).trans h3)

private lemma surjective_germ_cokernel_maximalIdeal (X : ComplexAnalyticSpace) [T1Space X.carrier]
    (ℱ : X.toLocallyRingedSpace.Modules) (x : X) :
    Function.Surjective (TopCat.Presheaf.germ
      (Limits.cokernel (maximalIdealSubmodule X ℱ x).ι).val.presheaf ⊤ x (Opens.mem_top x)) := by
  let Z := X.toLocallyRingedSpace
  let ι := (maximalIdealSubmodule X ℱ x).ι
  let 𝒬 := Limits.cokernel ι
  let π := Limits.cokernel.π ι
  have hstalkZero : ∀ y : X, y ≠ x → ∀ q : Z.moduleStalk 𝒬 y, q = 0 := by
    intro y hyx q
    obtain ⟨f, hf⟩ := Z.surjective_moduleStalkMap_of_epi π y q
    obtain ⟨W, hyW, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq ℱ.val.presheaf f
    let W' : Opens X.carrier := W ⊓ ⟨{x}ᶜ, isClosed_singleton.isOpen_compl⟩
    have hyW' : y ∈ W' := ⟨hyW, hyx⟩
    let s' : (maximalIdealSheaf X ℱ x).val.obj (op W') :=
      ⟨ℱ.val.map (homOfLE inf_le_left).op s, fun hxW' ↦ absurd rfl hxW'.2⟩
    let g : Z.moduleStalk (maximalIdealSheaf X ℱ x) y :=
      TopCat.Presheaf.germ (maximalIdealSheaf X ℱ x).val.presheaf W' y hyW' s'
    have hιg : Z.moduleStalkMap ι y g = TopCat.Presheaf.germ ℱ.val.presheaf W y hyW s := by
      have h1 : Z.moduleStalkMap ι y g =
          TopCat.Presheaf.germ ℱ.val.presheaf W' y hyW' (ι.val.app (op W') s') :=
        TopCat.Presheaf.stalkFunctor_map_germ_apply W' y hyW'
          (LocallyRingedSpace.moduleHomPresheaf ι) s'
      exact h1.trans (TopCat.Presheaf.germ_res_apply ℱ.val.presheaf (homOfLE inf_le_left) y hyW' s)
    rw [← hf, ← hιg]
    change (Z.moduleStalkMap ι y ≫ Z.moduleStalkMap π y) g = 0
    rw [← Z.moduleStalkMap_comp, Limits.cokernel.condition, Z.moduleStalkMap_zero]; rfl
  let 𝒬sh : TopCat.Sheaf AddCommGrpCat.{0} X.carrier :=
    (SheafOfModules.toSheaf Z.ringCatSheaf).obj 𝒬
  have hsecZero : ∀ (W : Opens X.carrier), x ∉ W → ∀ t : 𝒬sh.1.obj (op W), t = 0 := by
    intro W hxW t
    refine TopCat.Presheaf.section_ext 𝒬sh W t 0 fun y hyW ↦ ?_
    have hne : y ≠ x := fun h ↦ hxW (h ▸ hyW)
    exact (hstalkZero y hne _).trans (hstalkZero y hne _).symm
  intro q
  obtain ⟨U, hxU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq 𝒬.val.presheaf q
  let Ucov : Bool → Opens X.carrier := fun b ↦
    if b then U else ⟨{x}ᶜ, isClosed_singleton.isOpen_compl⟩
  have hcov : (⊤ : Opens X.carrier) ≤ ⨆ b, Ucov b := fun y _ ↦ by
    rw [Opens.mem_iSup]
    by_cases hyx : y = x
    · subst hyx; exact ⟨true, hxU⟩
    · exact ⟨false, hyx⟩
  let sf : ∀ b : Bool, 𝒬sh.1.obj (op (Ucov b)) := fun b ↦
    match b with
    | true => s
    | false => 0
  have hcompat : TopCat.Presheaf.IsCompatible 𝒬sh.1 Ucov sf := fun b₁ b₂ ↦ by
    cases b₁ <;> cases b₂
    · rfl
    · have hxNot : x ∉ Ucov false ⊓ Ucov true := fun h ↦ h.1 rfl
      exact (hsecZero _ hxNot _).trans (hsecZero _ hxNot _).symm
    · have hxNot : x ∉ Ucov true ⊓ Ucov false := fun h ↦ h.2 rfl
      exact (hsecZero _ hxNot _).trans (hsecZero _ hxNot _).symm
    · rfl
  obtain ⟨sTop, hsTop, -⟩ :=
    𝒬sh.existsUnique_gluing' Ucov (⊤ : Opens X.carrier) (fun b ↦ homOfLE le_top) hcov sf hcompat
  refine ⟨sTop, ?_⟩
  have hres : 𝒬.val.presheaf.map (homOfLE le_top : U ⟶ ⊤).op sTop = s := hsTop true
  exact (TopCat.Presheaf.germ_res_apply 𝒬.val.presheaf (homOfLE le_top) x hxU sTop).symm.trans
    (congrArg (TopCat.Presheaf.germ 𝒬.val.presheaf U x hxU) hres)

private lemma exists_globalSection_sub_mem_maximalIdeal
    (X : ComplexAnalyticSpace) [T1Space X.carrier]
    (hB : ∀ (𝒢 : X.toLocallyRingedSpace.Modules)
      [PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent 𝒢],
      Subsingleton (CategoryTheory.Sheaf.H.{0}
        ((SheafOfModules.toSheaf X.toLocallyRingedSpace.ringCatSheaf).obj 𝒢) 1))
    (ℱ : X.toLocallyRingedSpace.Modules)
    [PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent ℱ]
    (x : X) (e : TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) ℱ.val.presheaf x) :
    ∃ s : ℱ.val.obj (op ⊤),
      TopCat.Presheaf.germ ℱ.val.presheaf ⊤ x (Opens.mem_top x) s - e ∈
        IsLocalRing.maximalIdeal (X.presheaf.stalk x) •
          (⊤ : Submodule (X.presheaf.stalk x)
            (TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) ℱ.val.presheaf x)) := by
  let Z := X.toLocallyRingedSpace
  let 𝒢 := maximalIdealSheaf X ℱ x
  let ι : 𝒢 ⟶ ℱ := (maximalIdealSubmodule X ℱ x).ι
  let 𝒬 := Limits.cokernel ι
  let π : ℱ ⟶ 𝒬 := Limits.cokernel.π ι
  have _ : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent 𝒢 :=
    isCoherent_maximalIdealSheaf X ℱ x
  have hSurjTop : Function.Surjective (π.val.app (op ⊤)) := by
    let S : ShortComplex Z.Modules := ShortComplex.mk ι π (Limits.cokernel.condition ι)
    have hS : S.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel ι) inferInstance inferInstance
    intro y
    let _ : Subsingleton ((S.map (SheafOfModules.toSheaf Z.ringCatSheaf)).X₁.H 1) := hB 𝒢
    exact CategoryTheory.Sheaf.H.longSequence_equiv₀_exact₃
      (TauCeti.SheafOfModules.shortExact_map_toSheaf hS) Limits.isTerminalTop y
      (Subsingleton.elim _ 0)
  obtain ⟨sQ, hsQ⟩ := surjective_germ_cokernel_maximalIdeal X ℱ x (Z.moduleStalkMap π x e)
  obtain ⟨s, hs⟩ := hSurjTop sQ
  have hker : Z.moduleStalkMap π x
      (TopCat.Presheaf.germ ℱ.val.presheaf ⊤ x (Opens.mem_top x) s - e) = 0 := by
    have hsub : Z.moduleStalkMap π x
        (TopCat.Presheaf.germ ℱ.val.presheaf ⊤ x (Opens.mem_top x) s - e) =
        Z.moduleStalkMap π x (TopCat.Presheaf.germ ℱ.val.presheaf ⊤ x (Opens.mem_top x) s) -
          Z.moduleStalkMap π x e :=
      map_sub (Z.moduleStalkMap π x).hom _ _
    have hgerm : Z.moduleStalkMap π x
        (TopCat.Presheaf.germ ℱ.val.presheaf ⊤ x (Opens.mem_top x) s) =
        TopCat.Presheaf.germ 𝒬.val.presheaf ⊤ x (Opens.mem_top x) (π.val.app (op ⊤) s) :=
      TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ x (Opens.mem_top x)
        (LocallyRingedSpace.moduleHomPresheaf π) s
    rw [hsub, hgerm, hs, hsQ, sub_self]
  obtain ⟨g, hg⟩ := exact_moduleStalkMap_of_cokernel ι x _ hker
  obtain ⟨W, hxW, sg, rfl⟩ := TopCat.Presheaf.exists_germ_eq 𝒢.val.presheaf g
  have hιg : Z.moduleStalkMap ι x (TopCat.Presheaf.germ 𝒢.val.presheaf W x hxW sg) =
      TopCat.Presheaf.germ ℱ.val.presheaf W x hxW sg.1 :=
    TopCat.Presheaf.stalkFunctor_map_germ_apply W x hxW
      (LocallyRingedSpace.moduleHomPresheaf ι) sg
  exact ⟨s, by rw [← hg, hιg]; exact sg.2 hxW⟩

private lemma exists_fin_generating_stalk (X : ComplexAnalyticSpace)
    (ℱ : X.toLocallyRingedSpace.Modules) [hℱ : ℱ.IsFiniteType] (x : X) :
    ∃ (k : ℕ)
      (eGen : Fin k → TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) ℱ.val.presheaf x),
      Submodule.span (X.presheaf.stalk x) (Set.range eGen) = ⊤ := by
  classical
  let Z := X.toLocallyRingedSpace
  obtain ⟨σ, hσ⟩ := hℱ.exists_localGeneratorsData
  obtain ⟨i₀, hx₀⟩ := ((Opens.coversTop_iff X.carrier σ.X).mp σ.coversTop).exists_mem x
  let G := σ.generators i₀
  have _ : Finite G.I := (hσ.isFiniteType i₀).finite
  let _ : Fintype G.I := Fintype.ofFinite G.I
  let k : ℕ := Fintype.card G.I
  let eFin : Fin k ≃ G.I := (Fintype.equivFin G.I).symm
  let rawGen (l : G.I) : TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) ℱ.val.presheaf x :=
    TopCat.Presheaf.germ ℱ.val.presheaf (σ.X i₀) x hx₀
      ((G.s l).val (op (Over.mk (𝟙 (σ.X i₀)))))
  refine ⟨k, rawGen ∘ eFin, ?_⟩
  rw [eFin.surjective.range_comp]
  exact SheafOfModules.GeneratingSections.span_germ_eq_top (R := Z.sheaf) G hx₀

/-- **Reduction of Cartan's Theorem A to `H¹` vanishing** (H. Cartan, *Séminaire Henri Cartan*,
t. 4, 1951–1952, Exposé XVIII; H. Grauert and R. Remmert, *Theory of Stein Spaces*, Grundlehren
math. Wiss. 236, Springer-Verlag, 1979, Chapter IV, §2): on any `T1Space` complex analytic space
`X`, if `H¹(X, 𝒢) = 0` for every coherent `𝒪_X`-module `𝒢`, then every coherent `𝒪_X`-module
`ℱ` is generated at every stalk `ℱ_x` by finitely many global sections `Γ(X, ℱ)`. -/
theorem exists_free_surjective_moduleStalkMap_of_subsingleton_h1
    (X : ComplexAnalyticSpace) [T1Space X.carrier]
    (hB : ∀ (𝒢 : X.toLocallyRingedSpace.Modules)
      [PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent 𝒢],
      Subsingleton (CategoryTheory.Sheaf.H.{0}
        ((SheafOfModules.toSheaf X.toLocallyRingedSpace.ringCatSheaf).obj 𝒢) 1))
    (ℱ : X.toLocallyRingedSpace.Modules)
    [hℱ : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent ℱ]
    (x : X) :
    ∃ (k : ℕ)
      (φ : SheafOfModules.free (R := X.toLocallyRingedSpace.ringCatSheaf) (Fin k) ⟶ ℱ),
      Function.Surjective (LocallyRingedSpace.moduleStalkMap φ x) := by
  classical
  let Z := X.toLocallyRingedSpace
  have _ : ℱ.IsFiniteType := hℱ.toIsFiniteType
  obtain ⟨k, eGen, hSpanE⟩ := exists_fin_generating_stalk X ℱ x
  have hFG : (⊤ : Submodule (X.presheaf.stalk x)
      (TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) ℱ.val.presheaf x)).FG := by
    refine ⟨Finset.univ.image eGen, ?_⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hSpanE]
  choose s hs using fun j : Fin k ↦
    exists_globalSection_sub_mem_maximalIdeal X hB ℱ x (eGen j)
  let N : Submodule (X.presheaf.stalk x)
      (TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) ℱ.val.presheaf x) :=
    Submodule.span (X.presheaf.stalk x)
      (Set.range fun j : Fin k ↦ TopCat.Presheaf.germ ℱ.val.presheaf ⊤ x (Opens.mem_top x) (s j))
  have hle : (⊤ : Submodule (X.presheaf.stalk x)
      (TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) ℱ.val.presheaf x)) ≤
      N ⊔ IsLocalRing.maximalIdeal (X.presheaf.stalk x) • ⊤ := by
    conv_lhs => rw [← hSpanE]
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have heq : eGen j = TopCat.Presheaf.germ ℱ.val.presheaf ⊤ x (Opens.mem_top x) (s j) +
        -(TopCat.Presheaf.germ ℱ.val.presheaf ⊤ x (Opens.mem_top x) (s j) - eGen j) := by
      abel
    rw [SetLike.mem_coe, heq]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨j, rfl⟩) (Submodule.neg_mem _ (hs j))
  have hJac : IsLocalRing.maximalIdeal (X.presheaf.stalk x) ≤
      Ring.jacobson (X.presheaf.stalk x) := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  have hNtop : N = ⊤ :=
    top_unique (Submodule.le_of_le_smul_of_le_jacobson hFG hJac hle)
  let sec (j : Fin k) : ℱ.sections :=
    PresheafOfModules.sectionsMk (R := Z.ringCatSheaf.obj) (M := ℱ.val)
      (fun U : (Opens X.carrier)ᵒᵖ ↦ ℱ.val.map (homOfLE le_top : U.unop ⟶ ⊤).op (s j))
      fun {U V} f ↦ by
        rw [← PresheafOfModules.map_comp_apply]; rfl
  let φ : SheafOfModules.free (R := Z.ringCatSheaf) (Fin k) ⟶ ℱ :=
    (SheafOfModules.freeHomEquiv ℱ).symm sec
  refine ⟨k, φ, fun m ↦ ?_⟩
  let m' : TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) ℱ.val.presheaf x := m
  have hmN : m' ∈ N := hNtop.symm ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hmN
  choose U hxU a ha using fun j : Fin k ↦ TopCat.Presheaf.exists_germ_eq X.presheaf (c j)
  have hcomp (j : Fin k) :
      Z.moduleStalkMap (SheafOfModules.ιFree j ≫ φ) x
        (TopCat.Presheaf.germ (SheafOfModules.unit Z.ringCatSheaf).val.presheaf (U j) x (hxU j)
          (a j)) =
        c j • TopCat.Presheaf.germ ℱ.val.presheaf ⊤ x (Opens.mem_top x) (s j) := by
    let ψj : SheafOfModules.unit Z.ringCatSheaf ⟶ ℱ := SheafOfModules.ιFree j ≫ φ
    have h1 : Z.moduleStalkMap ψj x
        (TopCat.Presheaf.germ (SheafOfModules.unit Z.ringCatSheaf).val.presheaf (U j) x (hxU j)
          (a j)) =
        TopCat.Presheaf.germ ℱ.val.presheaf (U j) x (hxU j) (ψj.val.app (op (U j)) (a j)) :=
      TopCat.Presheaf.stalkFunctor_map_germ_apply (U j) x (hxU j)
        (LocallyRingedSpace.moduleHomPresheaf ψj) (a j)
    have hψj : ψj = ℱ.unitHomEquiv.symm (sec j) := by
      dsimp only [ψj, φ]
      rw [← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply, Equiv.apply_symm_apply]
    let aR : Z.ringCatSheaf.obj.obj (op (U j)) := a j
    let sU : ℱ.val.obj (op (U j)) := ℱ.val.map (homOfLE le_top : U j ⟶ ⊤).op (s j)
    have h2 : ψj.val.app (op (U j)) (a j) = aR • sU := by
      rw [hψj]
      exact TauCeti.SheafOfModules.unitHomEquiv_symm_val_app (R := Z.ringCatSheaf)
        (sec j) (op (U j)) aR
    have h3 : TopCat.Presheaf.germ ℱ.val.presheaf (U j) x (hxU j) (aR • sU) =
        X.presheaf.germ (U j) x (hxU j) (a j) •
          TopCat.Presheaf.germ ℱ.val.presheaf (U j) x (hxU j) sU :=
      ℱ.val.germ_smul (R := X.presheaf) x (U j) (hxU j) (a j) sU
    have h4 : TopCat.Presheaf.germ ℱ.val.presheaf (U j) x (hxU j) sU =
        TopCat.Presheaf.germ ℱ.val.presheaf ⊤ x (Opens.mem_top x) (s j) :=
      TopCat.Presheaf.germ_res_apply ℱ.val.presheaf (homOfLE le_top) x (hxU j) (s j)
    rw [h1, h2, h3, ha j, h4]
  refine ⟨∑ j : Fin k, Z.moduleStalkMap (SheafOfModules.ιFree j) x
      (TopCat.Presheaf.germ (SheafOfModules.unit Z.ringCatSheaf).val.presheaf (U j) x (hxU j)
        (a j)), ?_⟩
  rw [map_sum (Z.moduleStalkMap φ x).hom]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hc
  change (Z.moduleStalkMap (SheafOfModules.ιFree j) x ≫ Z.moduleStalkMap φ x) _ = _
  rw [← Z.moduleStalkMap_comp]
  exact hcomp j

end CartanAFromH1

end PaperLib.AlgebraicGeometry.ComplexAnalyticSpace
