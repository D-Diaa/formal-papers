/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.HigherToposAlgebra.BoorsTwoSegal.KanWhitehead
public import PaperLib.CategoryTheory.HigherToposAlgebra.BoorsTwoSegal.RealizationCell
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakEquivalence

import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy
import TauCeti.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Finite Simplicial Realizations, Product Quotients, and Connected-Strict-Fibers Criterion

This module provides two reusable Layer 3 simplicial-set theorems:

1. **Product Quotient for Finite Simplicial Realizations**:
   For any finite simplicial set `K` (`[K.Finite]`), the geometric realization `|K|` is compact
   Hausdorff, so the canonical nondegenerate-simplex cover
   `∐_{σ ∈ K.N} |Δ[σ.dim]| → |K|` is proper (`IsProperMap`). Consequently, for an *arbitrary*
   topological space `U` (no local compactness required), `∐_{σ} (|Δ[σ.dim]| × U) → |K| × U`
   is a closed surjective quotient map (`SSet.continuous_toTop_prod_of_finite_iff`).
2. **Connected-Strict-Fibers Weak Homotopy Equivalence Criterion for Kan Complexes**:
   Let `φ : A ⟶ B` be a morphism between Kan complexes such that for every finite simplicial set
   `K` and every `b : K ⟶ B`, the strict fiber `SSet.ihomOver φ b` of `(ihom K).map φ` over `b`
   is connected (`(SSet.ihomOver φ b).IsConnected`). Then `φ` induces bijections on `π₀` and on
   all positive homotopy groups `KanComplex.π (n + 1)` at every base vertex, hence is a weak
   homotopy equivalence (`SSet.isWeakHomotopyEquivalence_of_isConnected_ihomOver`) and a
   Kan–Quillen weak equivalence (`SSet.weakEquivalence_of_isConnected_ihomOver`).

## Main declarations

- `SSet.finite_sigma_nonDegenerate`: bridge `[K.Finite] → Finite (Σ n, K.nonDegenerate n)`.
- `SSet.instCompactSpaceToTopOfFinite`, `SSet.instT2SpaceToTopOfFinite`: compactness and
  Hausdorffness of `|K|` for `[K.Finite]`.
- `SSet.continuous_toTop_prod_of_finite_iff`: for finite `K` and arbitrary `U, V`, a function
  `|K| × U → V` is continuous iff its precomposition with `toTopObjMk x × id` is continuous for
  every simplex `x : K _⦋n⦌`.
- `SSet.isWeakHomotopyEquivalence_of_isConnected_ihomOver`: connected strict fibers of
  `(ihom K).map φ` for all finite `K` imply `SSet.IsWeakHomotopyEquivalence φ` for Kan complexes
  `A, B`.
- `SSet.weakEquivalence_of_isConnected_ihomOver`: Kan–Quillen `modelCategoryQuillen.WeakEquivalence`
  corollary.
- `SSet.exists_not_isConnected_ihomOver_of_bool_to_punit`: nontrivial separation witness showing
  the connected-strict-fibers hypothesis is sharp.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Simplicial Convexity HomotopicalAlgebra

namespace SSet

/-! ### 1. Compact Hausdorffness and Product Quotients for Finite Realizations -/

section FiniteRealizationProduct

/-- Bridge from Mathlib's `SSet.Finite` (`Finite K.N`) to `Finite (Σ n, K.nonDegenerate n)`. -/
instance finite_sigma_nonDegenerate (K : SSet.{u}) [K.Finite] :
    _root_.Finite (Σ n : ℕ, K.nonDegenerate n) := by
  refine _root_.Finite.of_injective (fun p : Σ n : ℕ, K.nonDegenerate n ↦ N.mk p.2.1 p.2.2) ?_
  rintro ⟨n₁, ⟨x₁, hx₁⟩⟩ ⟨n₂, ⟨x₂, hx₂⟩⟩ h
  have hdim : n₁ = n₂ := congrArg (fun a : K.N ↦ a.dim) h
  subst hdim
  have hval : x₁ = x₂ := by
    have hs := congrArg (fun a : K.N ↦ (⟨a.dim, a.simplex⟩ : Σ n, K _⦋n⦌)) h
    exact eq_of_heq (Sigma.mk.inj_iff.1 hs).2
  subst hval
  rfl

/-- Geometric realization of a finite simplicial set is compact. -/
instance instCompactSpaceToTopOfFinite (K : SSet.{u}) [K.Finite] : CompactSpace |K| :=
  compactSpace_toTop_of_finite K

/-- Geometric realization of a finite simplicial set is Hausdorff. -/
instance instT2SpaceToTopOfFinite (K : SSet.{u}) [K.Finite] : T2Space |K| :=
  t2Space_toTop_of_finite K

/-- For a finite simplicial set `K`, the nondegenerate-simplex cover
`∐_{(n, σ)} Δ^n → |K|` is a proper map (continuous from a compact space to a Hausdorff space). -/
theorem isProperMap_nonDegenerateCover (K : SSet.{u}) [K.Finite] :
    IsProperMap
      (fun p : Σ c : Σ n : ℕ, K.nonDegenerate n, StdSimplex ℝ (Fin (c.1 + 1)) ↦
        toTopObjMk p.1.2.1 p.2) := by
  have hcont : Continuous
      (fun p : Σ c : Σ n : ℕ, K.nonDegenerate n, StdSimplex ℝ (Fin (c.1 + 1)) ↦
        toTopObjMk p.1.2.1 p.2) :=
    continuous_sigma fun c ↦ continuous_toTopObjMk c.2.1
  exact hcont.isProperMap

/-- For a finite simplicial set `K` and an *arbitrary* topological space `U` (no local compactness
required), the induced product cover `(∐_{(n, σ)} Δ^n) × U → |K| × U` is a topological quotient
map (properness implies universal closedness). -/
theorem isQuotientMap_nonDegenerateCover_prod (K : SSet.{u}) [K.Finite]
    (U : Type*) [TopologicalSpace U] :
    Topology.IsQuotientMap
      (Prod.map
        (fun p : Σ c : Σ n : ℕ, K.nonDegenerate n, StdSimplex ℝ (Fin (c.1 + 1)) ↦
          toTopObjMk p.1.2.1 p.2)
        (id : U → U)) := by
  have hprop := isProperMap_nonDegenerateCover K
  have hsurj : Function.Surjective
      (fun p : Σ c : Σ n : ℕ, K.nonDegenerate n, StdSimplex ℝ (Fin (c.1 + 1)) ↦
        toTopObjMk p.1.2.1 p.2) := by
    intro z
    rcases h : toTopNormalForm K z with ⟨n, y, ⟨w, hw⟩⟩
    refine ⟨⟨⟨n, y⟩, w⟩, ?_⟩
    rw [← (toTopNormalForm K).symm_apply_apply z, h, toTopNormalForm_symm_apply]
  exact (hprop.universally_closed U).isQuotientMap
    (hprop.continuous.prodMap continuous_id) (hsurj.prodMap Function.surjective_id)

/-- For a finite simplicial set `K` and *arbitrary* topological spaces `U` and `V`, a function
`f : |K| × U → V` is continuous if and only if for every simplex `x : K _⦋n⦌`, the map
`(w, u) ↦ f (toTopObjMk x w, u)` is continuous on `StdSimplex ℝ (Fin (n + 1)) × U`. -/
theorem continuous_toTop_prod_of_finite_iff {K : SSet.{u}} [K.Finite]
    {U V : Type*} [TopologicalSpace U] [TopologicalSpace V] (f : |K| × U → V) :
    Continuous f ↔
      ∀ (n : ℕ) (x : K _⦋n⦌),
        Continuous (fun p : StdSimplex ℝ (Fin (n + 1)) × U ↦ f (toTopObjMk x p.1, p.2)) := by
  constructor
  · intro hf n x
    exact hf.comp ((continuous_toTopObjMk x).prodMap continuous_id)
  · intro h
    have hq := isQuotientMap_nonDegenerateCover_prod K U
    rw [hq.continuous_iff]
    let ι : Type u := Σ n : ℕ, K.nonDegenerate n
    let e : (Σ c : ι, StdSimplex ℝ (Fin (c.1 + 1)) × U) ≃ₜ
        (Σ c : ι, StdSimplex ℝ (Fin (c.1 + 1))) × U :=
      { toFun := fun p ↦ (⟨p.1, p.2.1⟩, p.2.2)
        invFun := fun q ↦ ⟨q.1.1, (q.1.2, q.2)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_sigma fun c ↦
          ((continuous_sigmaMk (σ := fun c : ι ↦ StdSimplex ℝ (Fin (c.1 + 1))) (i := c)).comp
            continuous_fst).prodMk continuous_snd
        continuous_invFun := by
          rw [continuous_iff_continuousAt]
          intro ⟨⟨c, w⟩, u⟩
          let S₀ : Set (Σ c' : ι, StdSimplex ℝ (Fin (c'.1 + 1))) :=
            Set.range (fun z : StdSimplex ℝ (Fin (c.1 + 1)) ↦
              (⟨c, z⟩ : Σ c' : ι, StdSimplex ℝ (Fin (c'.1 + 1))))
          let W : Set ((Σ c' : ι, StdSimplex ℝ (Fin (c'.1 + 1))) × U) :=
            S₀ ×ˢ (Set.univ : Set U)
          have hS₀_open : IsOpen S₀ := by
            rw [isOpen_sigma_iff]
            intro c'
            by_cases hc : c' = c
            · subst hc
              have heq : (Sigma.mk c' ⁻¹' S₀) = Set.univ := by
                ext z; simp [S₀]
              rw [heq]
              exact isOpen_univ
            · have heq : (Sigma.mk c' ⁻¹' S₀) = ∅ := by
                ext z
                simp only [Set.mem_preimage, Set.mem_range, Set.mem_empty_iff_false, iff_false,
                  not_exists, S₀]
                intro x hx
                exact hc (congrArg Sigma.fst hx).symm
              rw [heq]
              exact isOpen_empty
          have hW_open : IsOpen W := hS₀_open.prod isOpen_univ
          have hW_mem : ((⟨c, w⟩ : Σ c' : ι, StdSimplex ℝ (Fin (c'.1 + 1))), u) ∈ W :=
            ⟨⟨w, rfl⟩, Set.mem_univ u⟩
          have hcontOn : ContinuousOn
              (fun q : (Σ c : ι, StdSimplex ℝ (Fin (c.1 + 1))) × U ↦
                (⟨q.1.1, (q.1.2, q.2)⟩ : Σ c : ι, StdSimplex ℝ (Fin (c.1 + 1)) × U)) W := by
            classical
            let proj_c : (Σ c' : ι, StdSimplex ℝ (Fin (c'.1 + 1))) →
                StdSimplex ℝ (Fin (c.1 + 1)) :=
              fun p ↦ if h : p.1 = c then h ▸ p.2 else w
            have hproj_cont : Continuous proj_c := by
              rw [continuous_sigma_iff]
              intro c'
              by_cases hc : c' = c
              · subst hc
                have heq : (fun z : StdSimplex ℝ (Fin (c'.1 + 1)) ↦ proj_c ⟨c', z⟩) = id := by
                  funext z; simp [proj_c]
                rw [heq]
                exact continuous_id
              · have : (fun z : StdSimplex ℝ (Fin (c'.1 + 1)) ↦ proj_c ⟨c', z⟩) = fun _ ↦ w := by
                  funext z; simp [proj_c, hc]
                rw [this]
                exact continuous_const
            refine ContinuousOn.congr
              (f := fun q ↦
                (⟨c, (proj_c q.1, q.2)⟩ : Σ c : ι, StdSimplex ℝ (Fin (c.1 + 1)) × U))
              (continuous_sigmaMk.comp ((hproj_cont.comp continuous_fst).prodMk continuous_snd)
                |>.continuousOn) ?_
            rintro ⟨⟨c', z⟩, v⟩ ⟨⟨z', hz'⟩, _⟩
            cases hz'
            simp [proj_c]
          exact hcontOn.continuousAt (hW_open.mem_nhds hW_mem) }
    have hcomp : Continuous
        ((f ∘ Prod.map
          (fun p : Σ c : ι, StdSimplex ℝ (Fin (c.1 + 1)) ↦ toTopObjMk p.1.2.1 p.2) id) ∘ e) :=
      continuous_sigma fun c ↦ h c.1 c.2.1
    simpa [Function.comp_def] using hcomp.comp e.symm.continuous

end FiniteRealizationProduct

/-! ### 2. Connected-Strict-Fibers Criterion for Kan Complexes -/

section ConnectedStrictFibers

open modelCategoryQuillen

variable {A B : SSet.{u}}

private lemma mem_horn_one_vertex (k : Fin 2) :
    stdSimplex.obj₀Equiv.{u}.symm k ∈
      (Λ[1, k] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
  have h := SSet.horn_one_ι_eq_const.{u} k
  let j : Fin 2 := if k = 0 then 1 else 0
  have hj : j ≠ k := by fin_cases k <;> simp [j]
  have heq : Λ[1, k].ι.app (op ⦋0⦌)
      ((horn.ι k j hj).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
      stdSimplex.obj₀Equiv.{u}.symm k := by
    have := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌))
      ((horn.ι k j hj).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
    simpa [const_app] using this
  exact heq ▸ ((horn.ι k j hj).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).2

private lemma whiskerLeft_horn_one_zero (X : SSet.{u}) :
    X ◁ Λ[1, 0].ι = fst X (Λ[1, 0] : SSet.{u}) ≫ ι₀ := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  simp [horn_one_ι_eq_const, comp_const]

private lemma whiskerLeft_horn_one_one (X : SSet.{u}) :
    X ◁ Λ[1, 1].ι = fst X (Λ[1, 1] : SSet.{u}) ≫ ι₁ := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  simp [horn_one_ι_eq_const, comp_const]

/-- Homotopy extension along a subcomplex inclusion `S ↪ X` into a Kan complex `A`, starting at
endpoint `0` (`ι₀`) of `Δ[1]`. -/
private lemma kan_extension_zero [KanComplex A] {X : SSet.{u}} (S : X.Subcomplex)
    (f : X ⟶ A) (g : (S : SSet.{u}) ⊗ Δ[1] ⟶ A) (hfg : S.ι ≫ f = ι₀ ≫ g) :
    ∃ H : X ⊗ Δ[1] ⟶ A, ι₀ ≫ H = f ∧ S.ι ▷ Δ[1] ≫ H = g := by
  have hpush := Subcomplex.unionProd.isPushout S (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex)
  have hcompat : (S.ι ▷ (Λ[1, 0] : SSet.{u})) ≫ (fst X _ ≫ f) =
      ((S : SSet.{u}) ◁ Λ[1, 0].ι) ≫ g := by
    rw [whiskerRight_fst_assoc, whiskerLeft_horn_one_zero, Category.assoc, hfg]
  let φ : (S.unionProd Λ[1, 0] : SSet.{u}) ⟶ A := hpush.desc (fst X _ ≫ f) g hcompat
  have han : anodyneExtensions (S.unionProd Λ[1, 0]).ι :=
    anodyneExtensions_unionProd_ι S Λ[1, 0] (.horn_ι 0)
  have hsq : CommSq φ (S.unionProd Λ[1, 0]).ι (terminal.from A) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  have : HasLiftingProperty (S.unionProd Λ[1, 0]).ι (terminal.from A) :=
    han _ (HomotopicalAlgebra.fibration_iff _ |>.1 (inferInstance : Fibration (terminal.from A)))
  refine ⟨hsq.lift, ?_, ?_⟩
  · let j₀ : X ⟶ X ⊗ (Λ[1, 0] : SSet.{u}) :=
      lift (𝟙 X) (const ⟨stdSimplex.obj₀Equiv.symm 0, mem_horn_one_vertex 0⟩)
    have hj₀ : j₀ ≫ X ◁ Λ[1, 0].ι = ι₀ := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp [j₀]) ?_
      simp [j₀, horn_one_ι_eq_const, comp_const]
    calc ι₀ ≫ hsq.lift
        = j₀ ≫ (X ◁ Λ[1, 0].ι) ≫ hsq.lift := by rw [← Category.assoc, hj₀]
      _ = j₀ ≫ Subcomplex.unionProd.ι₁ S Λ[1, 0] ≫ (S.unionProd Λ[1, 0]).ι ≫ hsq.lift := by
          rw [Subcomplex.unionProd.ι₁_ι_assoc]
      _ = j₀ ≫ Subcomplex.unionProd.ι₁ S Λ[1, 0] ≫ φ := by rw [hsq.fac_left]
      _ = j₀ ≫ fst X _ ≫ f := by rw [hpush.inl_desc]
      _ = f := by simp [j₀]
  · calc S.ι ▷ Δ[1] ≫ hsq.lift
        = Subcomplex.unionProd.ι₂ S Λ[1, 0] ≫ (S.unionProd Λ[1, 0]).ι ≫ hsq.lift := by
          rw [Subcomplex.unionProd.ι₂_ι_assoc]
      _ = Subcomplex.unionProd.ι₂ S Λ[1, 0] ≫ φ := by rw [hsq.fac_left]
      _ = g := hpush.inr_desc _ _ _

/-- Homotopy extension along a subcomplex inclusion `S ↪ X` into a Kan complex `A`, starting at
endpoint `1` (`ι₁`) of `Δ[1]`. -/
private lemma kan_extension_one [KanComplex A] {X : SSet.{u}} (S : X.Subcomplex)
    (f : X ⟶ A) (g : (S : SSet.{u}) ⊗ Δ[1] ⟶ A) (hfg : S.ι ≫ f = ι₁ ≫ g) :
    ∃ H : X ⊗ Δ[1] ⟶ A, ι₁ ≫ H = f ∧ S.ι ▷ Δ[1] ≫ H = g := by
  have hpush := Subcomplex.unionProd.isPushout S (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hcompat : (S.ι ▷ (Λ[1, 1] : SSet.{u})) ≫ (fst X _ ≫ f) =
      ((S : SSet.{u}) ◁ Λ[1, 1].ι) ≫ g := by
    rw [whiskerRight_fst_assoc, whiskerLeft_horn_one_one, Category.assoc, hfg]
  let φ : (S.unionProd Λ[1, 1] : SSet.{u}) ⟶ A := hpush.desc (fst X _ ≫ f) g hcompat
  have han : anodyneExtensions (S.unionProd Λ[1, 1]).ι :=
    anodyneExtensions_unionProd_ι S Λ[1, 1] (.horn_ι 1)
  have hsq : CommSq φ (S.unionProd Λ[1, 1]).ι (terminal.from A) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  have : HasLiftingProperty (S.unionProd Λ[1, 1]).ι (terminal.from A) :=
    han _ (HomotopicalAlgebra.fibration_iff _ |>.1 (inferInstance : Fibration (terminal.from A)))
  refine ⟨hsq.lift, ?_, ?_⟩
  · let j₁ : X ⟶ X ⊗ (Λ[1, 1] : SSet.{u}) :=
      lift (𝟙 X) (const ⟨stdSimplex.obj₀Equiv.symm 1, mem_horn_one_vertex 1⟩)
    have hj₁ : j₁ ≫ X ◁ Λ[1, 1].ι = ι₁ := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp [j₁]) ?_
      simp [j₁, horn_one_ι_eq_const, comp_const]
    calc ι₁ ≫ hsq.lift
        = j₁ ≫ (X ◁ Λ[1, 1].ι) ≫ hsq.lift := by rw [← Category.assoc, hj₁]
      _ = j₁ ≫ Subcomplex.unionProd.ι₁ S Λ[1, 1] ≫ (S.unionProd Λ[1, 1]).ι ≫ hsq.lift := by
          rw [Subcomplex.unionProd.ι₁_ι_assoc]
      _ = j₁ ≫ Subcomplex.unionProd.ι₁ S Λ[1, 1] ≫ φ := by rw [hsq.fac_left]
      _ = j₁ ≫ fst X _ ≫ f := by rw [hpush.inl_desc]
      _ = f := by simp [j₁]
  · calc S.ι ▷ Δ[1] ≫ hsq.lift
        = Subcomplex.unionProd.ι₂ S Λ[1, 1] ≫ (S.unionProd Λ[1, 1]).ι ≫ hsq.lift := by
          rw [Subcomplex.unionProd.ι₂_ι_assoc]
      _ = Subcomplex.unionProd.ι₂ S Λ[1, 1] ≫ φ := by rw [hsq.fac_left]
      _ = g := hpush.inr_desc _ _ _

/-- Key lifting-up-to-relative-homotopy lemma: given a morphism `φ : A ⟶ B` from a Kan complex `A`
whose strict fibers `ihomOver φ b` are connected for all finite `K`, any commuting square
`(a : S ⟶ A, b : X ⟶ B)` for a subcomplex `S` of a finite `X` admits a map `a' : X ⟶ A` whose
restriction to `S` equals `a` strictly (`S.ι ≫ a' = a`) and whose image `a' ≫ φ` is related to `b`
by a finite zigzag of homotopies relative to `S`. -/
private lemma exists_strict_extension_rel_zigzag [KanComplex A]
    (φ : A ⟶ B)
    (hconn : ∀ (K : SSet.{u}) [K.Finite] (b : K ⟶ B), (ihomOver φ b : SSet.{u}).IsConnected)
    {X : SSet.{u}} [X.Finite] (S : X.Subcomplex) (a : (S : SSet.{u}) ⟶ A) (b : X ⟶ B)
    (hcomm : a ≫ φ = S.ι ≫ b) :
    ∃ a' : X ⟶ A, S.ι ≫ a' = a ∧
      Relation.EqvGen
        (fun f g : X ⟶ B ↦ ∃ H : X ⊗ Δ[1] ⟶ B,
          ι₀ ≫ H = f ∧ ι₁ ≫ H = g ∧ S.ι ▷ Δ[1] ≫ H = fst (S : SSet.{u}) Δ[1] ≫ (S.ι ≫ b))
        (a' ≫ φ) b := by
  have hne : Nonempty ((ihomOver φ b : SSet.{u}) _⦋0⦌) := (hconn X b).nonempty
  obtain ⟨v₀⟩ := hne
  let a₀ : X ⟶ A := (ihomOver.obj₀Equiv v₀).1
  have ha₀φ : a₀ ≫ φ = b := (ihomOver.obj₀Equiv v₀).2
  let F : SSet.{u} := ihomOver φ (S.ι ≫ b)
  have hFconn : F.IsConnected := hconn (S : SSet.{u}) (S.ι ≫ b)
  let u₀ : F _⦋0⦌ := ihomOver.obj₀Equiv.symm ⟨S.ι ≫ a₀, by rw [Category.assoc, ha₀φ]⟩
  let u₁ : F _⦋0⦌ := ihomOver.obj₀Equiv.symm ⟨a, hcomm⟩
  have hπ₀_eq : π₀.mk u₀ = π₀.mk u₁ := Subsingleton.elim _ _
  have hrel : Relation.EqvGen (π₀Rel (X := F)) u₀ u₁ := (π₀.mk_eq_mk_iff u₀ u₁).1 hπ₀_eq
  let Rel : (X ⟶ B) → (X ⟶ B) → Prop :=
    fun f g ↦ ∃ H : X ⊗ Δ[1] ⟶ B,
      ι₀ ≫ H = f ∧ ι₁ ≫ H = g ∧ S.ι ▷ Δ[1] ≫ H = fst (S : SSet.{u}) Δ[1] ≫ (S.ι ≫ b)
  -- Helper: extract the cylinder endpoints of an edge in `F = ihomOver φ (S.ι ≫ b)`.
  have hedge_ends : ∀ {x y : F _⦋0⦌} (e : Edge x y),
      let gS : (S : SSet.{u}) ⊗ Δ[1] ⟶ A := (ihomOver.objEquiv e.edge).1
      gS ≫ φ = fst (S : SSet.{u}) Δ[1] ≫ (S.ι ≫ b) ∧
      ι₀ ≫ gS = (ihomOver.obj₀Equiv x).1 ∧
      ι₁ ≫ gS = (ihomOver.obj₀Equiv y).1 := by
    intro x y e
    refine ⟨(ihomOver.objEquiv e.edge).2, ?_, ?_⟩
    · have h1 := whiskerLeft_δ_uncurry_yonedaEquiv_symm (X := (S : SSet.{u})) (Z := A)
        e.edge.1 (1 : Fin 2)
      rw [whiskerLeft_stdSimplex_δ_one] at h1
      have hδ : ((ihom (S : SSet.{u})).obj A).δ 1 e.edge.1 = x.1 := congrArg Subtype.val e.src_eq
      rw [hδ, ← ihomObjEquiv_apply, ← ihomOver.objEquiv_apply_coe, ← ihomOver.obj₀Equiv_apply_coe,
        Category.assoc] at h1
      exact (cancel_epi (fst (S : SSet.{u}) Δ[0])).1 h1
    · have h1 := whiskerLeft_δ_uncurry_yonedaEquiv_symm (X := (S : SSet.{u})) (Z := A)
        e.edge.1 (0 : Fin 2)
      rw [whiskerLeft_stdSimplex_δ_zero] at h1
      have hδ : ((ihom (S : SSet.{u})).obj A).δ 0 e.edge.1 = y.1 := congrArg Subtype.val e.tgt_eq
      rw [hδ, ← ihomObjEquiv_apply, ← ihomOver.objEquiv_apply_coe, ← ihomOver.obj₀Equiv_apply_coe,
        Category.assoc] at h1
      exact (cancel_epi (fst (S : SSet.{u}) Δ[0])).1 h1
  -- Symmetric step transport: move along a forward or backward edge in `F`.
  have hstep_fwd : ∀ {x y : F _⦋0⦌}, π₀Rel x y →
      ∀ f : X ⟶ A, S.ι ≫ f = (ihomOver.obj₀Equiv x).1 → Relation.EqvGen Rel (f ≫ φ) b →
      ∃ f' : X ⟶ A, S.ι ≫ f' = (ihomOver.obj₀Equiv y).1 ∧ Relation.EqvGen Rel (f' ≫ φ) b := by
    rintro x y ⟨e⟩ f hfS hfRel
    obtain ⟨hgSφ, hι₀gS, hι₁gS⟩ := hedge_ends e
    let gS : (S : SSet.{u}) ⊗ Δ[1] ⟶ A := (ihomOver.objEquiv e.edge).1
    obtain ⟨H, hH₀, hHS⟩ := kan_extension_zero S f gS (hfS.trans hι₀gS.symm)
    refine ⟨ι₁ ≫ H, by rw [← ι₁_comp_assoc, hHS, hι₁gS], ?_⟩
    have hstep : Rel (f ≫ φ) ((ι₁ ≫ H) ≫ φ) :=
      ⟨H ≫ φ, by rw [← Category.assoc, hH₀], by rw [Category.assoc],
        by rw [← Category.assoc, hHS, hgSφ]⟩
    exact .trans _ (f ≫ φ) _ (.symm _ _ (.rel _ _ hstep)) hfRel
  have hstep_bwd : ∀ {x y : F _⦋0⦌}, π₀Rel x y →
      ∀ f : X ⟶ A, S.ι ≫ f = (ihomOver.obj₀Equiv y).1 → Relation.EqvGen Rel (f ≫ φ) b →
      ∃ f' : X ⟶ A, S.ι ≫ f' = (ihomOver.obj₀Equiv x).1 ∧ Relation.EqvGen Rel (f' ≫ φ) b := by
    rintro x y ⟨e⟩ f hfS hfRel
    obtain ⟨hgSφ, hι₀gS, hι₁gS⟩ := hedge_ends e
    let gS : (S : SSet.{u}) ⊗ Δ[1] ⟶ A := (ihomOver.objEquiv e.edge).1
    obtain ⟨H, hH₁, hHS⟩ := kan_extension_one S f gS (hfS.trans hι₁gS.symm)
    refine ⟨ι₀ ≫ H, by rw [← ι₀_comp_assoc, hHS, hι₀gS], ?_⟩
    have hstep : Rel ((ι₀ ≫ H) ≫ φ) (f ≫ φ) :=
      ⟨H ≫ φ, by rw [Category.assoc], by rw [← Category.assoc, hH₁],
        by rw [← Category.assoc, hHS, hgSφ]⟩
    exact .trans _ (f ≫ φ) _ (.rel _ _ hstep) hfRel
  -- Simultaneous bidirectional induction on `EqvGen`.
  let P (u v : F _⦋0⦌) : Prop :=
    (∀ f : X ⟶ A, S.ι ≫ f = (ihomOver.obj₀Equiv u).1 → Relation.EqvGen Rel (f ≫ φ) b →
      ∃ f' : X ⟶ A, S.ι ≫ f' = (ihomOver.obj₀Equiv v).1 ∧ Relation.EqvGen Rel (f' ≫ φ) b) ∧
    (∀ f : X ⟶ A, S.ι ≫ f = (ihomOver.obj₀Equiv v).1 → Relation.EqvGen Rel (f ≫ φ) b →
      ∃ f' : X ⟶ A, S.ι ≫ f' = (ihomOver.obj₀Equiv u).1 ∧ Relation.EqvGen Rel (f' ≫ φ) b)
  have hP : ∀ {u v : F _⦋0⦌}, Relation.EqvGen (π₀Rel (X := F)) u v → P u v := by
    intro u v huv
    induction huv with
    | rel x y hxy => exact ⟨hstep_fwd hxy, hstep_bwd hxy⟩
    | refl x => exact ⟨fun f hfS hfRel ↦ ⟨f, hfS, hfRel⟩, fun f hfS hfRel ↦ ⟨f, hfS, hfRel⟩⟩
    | symm x y _ ih => exact ⟨ih.2, ih.1⟩
    | trans x y z _ _ ih₁ ih₂ =>
      refine ⟨fun f hfS hfRel ↦ ?_, fun f hfS hfRel ↦ ?_⟩
      · obtain ⟨f₁, hf₁S, hf₁Rel⟩ := ih₁.1 f hfS hfRel
        exact ih₂.1 f₁ hf₁S hf₁Rel
      · obtain ⟨f₁, hf₁S, hf₁Rel⟩ := ih₂.2 f hfS hfRel
        exact ih₁.2 f₁ hf₁S hf₁Rel
  have hu₀ : (ihomOver.obj₀Equiv u₀).1 = S.ι ≫ a₀ := by simp [u₀]
  have hu₁ : (ihomOver.obj₀Equiv u₁).1 = a := by simp [u₁]
  obtain ⟨a', ha'S, ha'Rel⟩ := (hP hrel).1 a₀ hu₀.symm (by rw [ha₀φ]; exact .refl _)
  exact ⟨a', ha'S.trans hu₁, ha'Rel⟩

private lemma boundary_one_simplex_const {m : SimplexCategoryᵒᵖ}
    (s : (∂Δ[1] : SSet.{u}).obj m) (t : Fin (m.unop.len + 1)) :
    stdSimplex.asOrderHom s.1 t = stdSimplex.asOrderHom s.1 0 := by
  have hns : ¬ Function.Surjective (stdSimplex.asOrderHom s.1) := s.2
  have hex : ∃ j : Fin 2, ∀ k : Fin (m.unop.len + 1), stdSimplex.asOrderHom s.1 k ≠ j := by
    by_contra! h
    exact hns h
  rcases hex with ⟨j, hj⟩
  have hst := hj t
  have hs0 := hj 0
  fin_cases j <;>
    (have := stdSimplex.asOrderHom s.1 t; have := stdSimplex.asOrderHom s.1 0; omega)

/-- Glue two morphisms `f₀, f₁ : X ⟶ Y` along the two endpoints of `∂Δ[1]`. -/
private def tensorBoundaryOneDesc {X Y : SSet.{u}} (f₀ f₁ : X ⟶ Y) :
    X ⊗ (∂Δ[1] : SSet.{u}) ⟶ Y where
  app m := TypeCat.ofHom fun p ↦
    if stdSimplex.asOrderHom p.2.1 0 = 0 then f₀.app m p.1 else f₁.app m p.1
  naturality m n ψ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x, s⟩
    change (if stdSimplex.asOrderHom s.1 (ψ.unop.toOrderHom 0) = 0 then f₀.app n (X.map ψ x)
      else f₁.app n (X.map ψ x)) =
      Y.map ψ (if stdSimplex.asOrderHom s.1 0 = 0 then f₀.app m x else f₁.app m x)
    have hconst : stdSimplex.asOrderHom s.1 (ψ.unop.toOrderHom 0) = stdSimplex.asOrderHom s.1 0 :=
      boundary_one_simplex_const s _
    rw [hconst]
    split_ifs
    · exact NatTrans.naturality_apply f₀ ψ x
    · exact NatTrans.naturality_apply f₁ ψ x

private lemma mem_boundary_const_one {X : SSet.{u}} {m : SimplexCategoryᵒᵖ} (e : Fin 2)
    (x : X.obj m) :
    (const (stdSimplex.obj₀Equiv.{u}.symm e)).app m x ∈
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m := by
  change ¬ Function.Surjective
    (stdSimplex.asOrderHom ((const (stdSimplex.obj₀Equiv.{u}.symm e)).app m x))
  intro hsurj
  fin_cases e
  · obtain ⟨t, ht⟩ := hsurj 1
    exact Fin.zero_ne_one ht
  · obtain ⟨t, ht⟩ := hsurj 0
    exact Fin.zero_ne_one ht.symm

private lemma comp_tensorBoundaryOneDesc {W X Y : SSet.{u}} (u : W ⟶ X) (f₀ f₁ : X ⟶ Y) :
    (u ▷ (∂Δ[1] : SSet.{u})) ≫ tensorBoundaryOneDesc f₀ f₁ =
      tensorBoundaryOneDesc (u ≫ f₀) (u ≫ f₁) := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  rintro ⟨w, s⟩
  rfl

private lemma tensorBoundaryOneDesc_comp {X Y Z : SSet.{u}} (f₀ f₁ : X ⟶ Y) (g : Y ⟶ Z) :
    tensorBoundaryOneDesc f₀ f₁ ≫ g = tensorBoundaryOneDesc (f₀ ≫ g) (f₁ ≫ g) := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  rintro ⟨x, s⟩
  change g.app m (if stdSimplex.asOrderHom s.1 0 = 0 then f₀.app m x else f₁.app m x) =
    if stdSimplex.asOrderHom s.1 0 = 0 then g.app m (f₀.app m x) else g.app m (f₁.app m x)
  split_ifs <;> rfl

private lemma tensorBoundaryOneDesc_const {X Y : SSet.{u}} (f : X ⟶ Y) :
    tensorBoundaryOneDesc f f = fst X _ ≫ f := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  rintro ⟨x, s⟩
  change (if stdSimplex.asOrderHom s.1 0 = 0 then f.app m x else f.app m x) = f.app m x
  split_ifs <;> rfl

private lemma ι₀_of_boundaryOneDesc {X Y : SSet.{u}} (f₀ f₁ : X ⟶ Y) (H : X ⊗ Δ[1] ⟶ Y)
    (hH : (X ◁ ∂Δ[1].ι) ≫ H = tensorBoundaryOneDesc f₀ f₁) : ι₀ ≫ H = f₀ := by
  let v₀ : (∂Δ[1] : SSet.{u}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.{u}.symm 0,
      mem_boundary_const_one (X := (Δ[0] : SSet.{u})) 0 (stdSimplex.obj₀Equiv.{u}.symm 0)⟩
  let j₀ : X ⟶ X ⊗ (∂Δ[1] : SSet.{u}) := lift (𝟙 X) (const v₀)
  have hj₀ : j₀ ≫ X ◁ ∂Δ[1].ι = ι₀ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp [j₀]) ?_
    simp [j₀, v₀]
  rw [← hj₀, Category.assoc, hH]
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  change (if (0 : Fin 2) = 0 then f₀.app m x else f₁.app m x) = f₀.app m x
  simp

private lemma ι₁_of_boundaryOneDesc {X Y : SSet.{u}} (f₀ f₁ : X ⟶ Y) (H : X ⊗ Δ[1] ⟶ Y)
    (hH : (X ◁ ∂Δ[1].ι) ≫ H = tensorBoundaryOneDesc f₀ f₁) : ι₁ ≫ H = f₁ := by
  let v₁ : (∂Δ[1] : SSet.{u}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.{u}.symm 1,
      mem_boundary_const_one (X := (Δ[0] : SSet.{u})) 1 (stdSimplex.obj₀Equiv.{u}.symm 0)⟩
  let j₁ : X ⟶ X ⊗ (∂Δ[1] : SSet.{u}) := lift (𝟙 X) (const v₁)
  have hj₁ : j₁ ≫ X ◁ ∂Δ[1].ι = ι₁ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp [j₁]) ?_
    simp [j₁, v₁]
  rw [← hj₁, Category.assoc, hH]
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  change (if (1 : Fin 2) = 0 then f₀.app m x else f₁.app m x) = f₁.app m x
  simp

private lemma whiskerLeft_boundaryOne_eq_desc {X Y : SSet.{u}} (H : X ⊗ Δ[1] ⟶ Y) :
    (X ◁ ∂Δ[1].ι) ≫ H = tensorBoundaryOneDesc (ι₀ ≫ H) (ι₁ ≫ H) := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  rintro ⟨x, s⟩
  change H.app m (x, s.1) =
    if stdSimplex.asOrderHom s.1 0 = 0 then
      H.app m (x, (const (stdSimplex.obj₀Equiv.symm 0)).app m x)
    else H.app m (x, (const (stdSimplex.obj₀Equiv.symm 1)).app m x)
  split_ifs with h0
  · congr 1
    refine Prod.ext rfl ?_
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t
    exact (boundary_one_simplex_const s t).trans h0
  · congr 1
    refine Prod.ext rfl ?_
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t
    have hval := boundary_one_simplex_const s t
    have h1 : stdSimplex.asOrderHom s.1 0 = 1 := by
      have hlt : (stdSimplex.asOrderHom s.1 0).val < 2 := (stdSimplex.asOrderHom s.1 0).isLt
      have hne : (stdSimplex.asOrderHom s.1 0).val ≠ 0 := fun h ↦ h0 (Fin.ext h)
      exact Fin.ext (show (stdSimplex.asOrderHom s.1 0).val = 1 by omega)
    exact hval.trans h1

private lemma const_ofSimplex_comp_ι {X Y : SSet.{u}} (y : Y _⦋0⦌) :
    (const (X := X) (Y := (Subcomplex.ofSimplex y : SSet.{u}))
      ⟨y, Subcomplex.mem_ofSimplex_obj y⟩) ≫ (Subcomplex.ofSimplex y).ι = const y := by
  rw [const_comp]
  rfl

private lemma eq_of_eqvGen_boundary {X Y : SSet.{u}} (S : X.Subcomplex) (g : (S : SSet.{u}) ⟶ Y)
    {f₁ f₂ : X ⟶ Y}
    (hrel : Relation.EqvGen
      (fun u v : X ⟶ Y ↦ ∃ H : X ⊗ Δ[1] ⟶ Y,
        ι₀ ≫ H = u ∧ ι₁ ≫ H = v ∧ S.ι ▷ Δ[1] ≫ H = fst (S : SSet.{u}) Δ[1] ≫ g)
      f₁ f₂) :
    S.ι ≫ f₁ = g ↔ S.ι ≫ f₂ = g := by
  induction hrel with
  | rel u v huv =>
    obtain ⟨H, hH₀, hH₁, hHrel⟩ := huv
    have hu : S.ι ≫ u = g := by
      rw [← hH₀, ← ι₀_comp_assoc, hHrel, ← Category.assoc, ι₀_fst, Category.id_comp]
    have hv : S.ι ≫ v = g := by
      rw [← hH₁, ← ι₁_comp_assoc, hHrel, ← Category.assoc, ι₁_fst, Category.id_comp]
    exact ⟨fun _ ↦ hv, fun _ ↦ hu⟩
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Connected-Strict-Fibers Criterion for Kan Complexes**: if `φ : A ⟶ B` is a morphism between
Kan complexes such that for every finite simplicial set `K` and every `b : K ⟶ B`, the strict
fiber `SSet.ihomOver φ b` of `(ihom K).map φ` over `b` is connected, then `φ` is a weak homotopy
equivalence (`SSet.IsWeakHomotopyEquivalence φ`). -/
theorem isWeakHomotopyEquivalence_of_isConnected_ihomOver [KanComplex A] [KanComplex B]
    (φ : A ⟶ B)
    (hconn : ∀ (K : SSet.{u}) [K.Finite] (b : K ⟶ B), (ihomOver φ b : SSet.{u}).IsConnected) :
    IsWeakHomotopyEquivalence φ := by
  -- We verify bijectivity on `π₀` and on all positive homotopy groups `KanComplex.π (n + 1)`
  -- and conclude via `isWeakHomotopyEquivalence_of_bijective_π`.
  refine isWeakHomotopyEquivalence_of_bijective_π φ ⟨?_, ?_⟩ fun n x ↦ ⟨?_, ?_⟩
  · -- Injectivity on `π₀`: take `X = Δ[1]`, `S = ∂Δ[1]`.
    intro c₀ c₁ hEq
    obtain ⟨x₀, rfl⟩ := π₀.mk_surjective c₀
    obtain ⟨x₁, rfl⟩ := π₀.mk_surjective c₁
    rw [mapπ₀_mk, mapπ₀_mk, π₀.mk_eq_mk_iff_nonempty_edge] at hEq
    obtain ⟨e⟩ := hEq
    let b : Δ[1] ⟶ B := yonedaEquiv.symm e.edge
    let a' : (∂Δ[1] : SSet.{u}) ⟶ A :=
      { app := fun m ↦ TypeCat.ofHom fun s ↦
          if stdSimplex.asOrderHom s.1 0 = 0 then (const x₀).app m s else (const x₁).app m s
        naturality := fun m n ψ ↦ by
          apply ConcreteCategory.hom_ext
          intro s
          have hconst :
              stdSimplex.asOrderHom s.1 (ψ.unop.toOrderHom 0) = stdSimplex.asOrderHom s.1 0 :=
            boundary_one_simplex_const s _
          change (if stdSimplex.asOrderHom s.1 (ψ.unop.toOrderHom 0) = 0 then
              (const x₀).app n ((∂Δ[1] : SSet.{u}).map ψ s)
            else (const x₁).app n ((∂Δ[1] : SSet.{u}).map ψ s)) =
            A.map ψ (if stdSimplex.asOrderHom s.1 0 = 0 then (const x₀).app m s
              else (const x₁).app m s)
          rw [hconst]
          split_ifs
          · exact NatTrans.naturality_apply (const x₀) ψ s
          · exact NatTrans.naturality_apply (const x₁) ψ s }
    have ha'_comm : a' ≫ φ = ∂Δ[1].ι ≫ b := by
      apply NatTrans.ext
      funext m
      apply ConcreteCategory.hom_ext
      intro s
      change φ.app m (if stdSimplex.asOrderHom s.1 0 = 0 then (const x₀).app m s
          else (const x₁).app m s) =
        b.app m s.1
      split_ifs with h0
      · have hs : s.1 = (const (stdSimplex.obj₀Equiv.symm 0)).app m s := by
          apply stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t
          exact (boundary_one_simplex_const s t).trans h0
        rw [hs]
        have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ b = const (φ.app _ x₀) := by
          apply yonedaEquiv.injective
          rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, yonedaEquiv_const]
          exact e.src_eq
        have hconst0 : (const (stdSimplex.obj₀Equiv.symm 0) : (∂Δ[1] : SSet.{u}) ⟶ Δ[1]) =
            const (stdSimplex.obj₀Equiv.symm 0) ≫ stdSimplex.δ (1 : Fin 2) := by
          rw [const_comp]
          rfl
        have h2 : (const (stdSimplex.obj₀Equiv.symm 0) ≫ stdSimplex.δ (1 : Fin 2) ≫ b).app m s =
            b.app m ((const (stdSimplex.obj₀Equiv.symm 0)).app m s) := by
          rw [← Category.assoc, ← hconst0]; rfl
        rw [← h2, hδ1, comp_const]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (const_comp x₀ φ) m) s
      · have h1val : stdSimplex.asOrderHom s.1 0 = 1 := by
          have hlt : (stdSimplex.asOrderHom s.1 0).val < 2 := (stdSimplex.asOrderHom s.1 0).isLt
          have hne : (stdSimplex.asOrderHom s.1 0).val ≠ 0 := fun h ↦ h0 (Fin.ext h)
          exact Fin.ext (show (stdSimplex.asOrderHom s.1 0).val = 1 by omega)
        have hs : s.1 = (const (stdSimplex.obj₀Equiv.symm 1)).app m s := by
          apply stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t
          exact (boundary_one_simplex_const s t).trans h1val
        rw [hs]
        have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ b = const (φ.app _ x₁) := by
          apply yonedaEquiv.injective
          rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, yonedaEquiv_const]
          exact e.tgt_eq
        have hconst1 : (const (stdSimplex.obj₀Equiv.symm 1) : (∂Δ[1] : SSet.{u}) ⟶ Δ[1]) =
            const (stdSimplex.obj₀Equiv.symm 0) ≫ stdSimplex.δ (0 : Fin 2) := by
          rw [const_comp]
          rfl
        have h2 : (const (stdSimplex.obj₀Equiv.symm 0) ≫ stdSimplex.δ (0 : Fin 2) ≫ b).app m s =
            b.app m ((const (stdSimplex.obj₀Equiv.symm 1)).app m s) := by
          rw [← Category.assoc, ← hconst1]; rfl
        rw [← h2, hδ0, comp_const]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (const_comp x₁ φ) m) s
    obtain ⟨eA, heA, _⟩ :=
      exists_strict_extension_rel_zigzag φ hconn (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
        a' b ha'_comm
    rw [π₀.mk_eq_mk_iff_nonempty_edge]
    refine ⟨Edge.mk (yonedaEquiv eA) ?_ ?_⟩
    · rw [← stdSimplex.yonedaEquiv_δ_comp]
      have hsrc : stdSimplex.δ (1 : Fin 2) ≫ eA = const x₀ := by
        have h0eq : stdSimplex.δ (1 : Fin 2) =
            (const (stdSimplex.obj₀Equiv.{u}.symm 0) : Δ[0] ⟶ Δ[1]) := by
          apply yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
        let i₀ : (Δ[0] : SSet.{u}) ⟶ ∂Δ[1] :=
          Subcomplex.lift (stdSimplex.δ (1 : Fin 2)) (by
            rintro m _ ⟨s, rfl⟩
            rw [h0eq]
            exact mem_boundary_const_one 0 s)
        have hi₀ : i₀ ≫ ∂Δ[1].ι = stdSimplex.δ (1 : Fin 2) := Subcomplex.lift_ι _ _
        rw [← hi₀, Category.assoc, heA]
        apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro s
        change (if stdSimplex.asOrderHom ((stdSimplex.δ (1 : Fin 2)).app m s) 0 = 0 then
            (const x₀).app m (i₀.app m s) else (const x₁).app m (i₀.app m s)) =
          (const x₀).app m s
        have h0 : stdSimplex.asOrderHom ((stdSimplex.δ (1 : Fin 2)).app m s) 0 = 0 := by
          rw [h0eq]; rfl
        rw [h0]; simp [const_app]
      rw [hsrc, yonedaEquiv_const]
    · rw [← stdSimplex.yonedaEquiv_δ_comp]
      have htgt : stdSimplex.δ (0 : Fin 2) ≫ eA = const x₁ := by
        have h1eq : stdSimplex.δ (0 : Fin 2) =
            (const (stdSimplex.obj₀Equiv.{u}.symm 1) : Δ[0] ⟶ Δ[1]) := by
          apply yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
        let i₁ : (Δ[0] : SSet.{u}) ⟶ ∂Δ[1] :=
          Subcomplex.lift (stdSimplex.δ (0 : Fin 2)) (by
            rintro m _ ⟨s, rfl⟩
            rw [h1eq]
            exact mem_boundary_const_one 1 s)
        have hi₁ : i₁ ≫ ∂Δ[1].ι = stdSimplex.δ (0 : Fin 2) := Subcomplex.lift_ι _ _
        rw [← hi₁, Category.assoc, heA]
        apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro s
        change (if stdSimplex.asOrderHom ((stdSimplex.δ (0 : Fin 2)).app m s) 0 = 0 then
            (const x₀).app m (i₁.app m s) else (const x₁).app m (i₁.app m s)) =
          (const x₁).app m s
        have h1 : stdSimplex.asOrderHom ((stdSimplex.δ (0 : Fin 2)).app m s) 0 = 1 := by
          rw [h1eq]; rfl
        rw [h1]; simp [const_app]
      rw [htgt, yonedaEquiv_const]
  · -- Surjectivity on `π₀`: take `K = Δ[0]`.
    intro c
    obtain ⟨y, rfl⟩ := π₀.mk_surjective c
    obtain ⟨v⟩ := (hconn Δ[0] (const y)).nonempty
    let a : Δ[0] ⟶ A := (ihomOver.obj₀Equiv v).1
    have haφ : a ≫ φ = const y := (ihomOver.obj₀Equiv v).2
    refine ⟨π₀.mk (yonedaEquiv a), ?_⟩
    rw [mapπ₀_mk]
    congr 1
    have := congrArg yonedaEquiv haφ
    simpa [yonedaEquiv_comp, yonedaEquiv_const] using this
  · -- Injectivity on `π (n + 1) A x`: take `X = Δ[n + 1] ⊗ Δ[1]`, `S = ∂Δ[n + 1].unionProd ∂Δ[1]`.
    intro α₀ α₁ hEq
    induction α₀ with | mk p =>
    induction α₁ with | mk q =>
    rw [KanComplex.π.map_mk, KanComplex.π.map_mk,
      KanComplex.π.mk_eq_mk_iff_nonempty_homotopy] at hEq
    obtain ⟨H⟩ := hEq
    let X : SSet.{u} := Δ[n + 1] ⊗ Δ[1]
    let S : X.Subcomplex := (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).unionProd ∂Δ[1]
    have hpush := Subcomplex.unionProd.isPushout
      (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex) (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
    have hcompat : (∂Δ[n + 1].ι ▷ (∂Δ[1] : SSet.{u})) ≫ tensorBoundaryOneDesc p.map q.map =
        ((∂Δ[n + 1] : SSet.{u}) ◁ ∂Δ[1].ι) ≫ (fst (∂Δ[n + 1] : SSet.{u}) Δ[1] ≫ const x) := by
      rw [comp_tensorBoundaryOneDesc, p.comm, q.comm, const_ofSimplex_comp_ι,
        tensorBoundaryOneDesc_const, whiskerLeft_fst_assoc]
    let a : (S : SSet.{u}) ⟶ A :=
      hpush.desc (tensorBoundaryOneDesc p.map q.map)
        (fst (∂Δ[n + 1] : SSet.{u}) Δ[1] ≫ const x) hcompat
    have ha_comm : a ≫ φ = S.ι ≫ H.h := by
      apply hpush.hom_ext
      · rw [hpush.inl_desc_assoc, Subcomplex.unionProd.ι₁_ι_assoc,
          tensorBoundaryOneDesc_comp, whiskerLeft_boundaryOne_eq_desc]
        have h0 : ι₀ ≫ H.h = p.map ≫ φ := H.h₀
        have h1 : ι₁ ≫ H.h = q.map ≫ φ := H.h₁
        rw [h0, h1]
      · rw [hpush.inr_desc_assoc, Subcomplex.unionProd.ι₂_ι_assoc, Category.assoc, const_comp]
        have hrel := H.rel
        rw [const_ofSimplex_comp_ι] at hrel
        exact hrel.symm
    obtain ⟨HA, hHA_S, _⟩ := exists_strict_extension_rel_zigzag φ hconn S a H.h ha_comm
    refine KanComplex.π.mk_eq_mk_of_homotopy ⟨HA, ?_, ?_, ?_⟩
    · have hbdry : (Δ[n + 1] ◁ ∂Δ[1].ι) ≫ HA = tensorBoundaryOneDesc p.map q.map := by
        calc (Δ[n + 1] ◁ ∂Δ[1].ι) ≫ HA
            = Subcomplex.unionProd.ι₁ ∂Δ[n + 1] ∂Δ[1] ≫ S.ι ≫ HA := by
              rw [Subcomplex.unionProd.ι₁_ι_assoc]
          _ = Subcomplex.unionProd.ι₁ ∂Δ[n + 1] ∂Δ[1] ≫ a := by rw [hHA_S]
          _ = tensorBoundaryOneDesc p.map q.map := hpush.inl_desc _ _ _
      exact ι₀_of_boundaryOneDesc p.map q.map HA hbdry
    · have hbdry : (Δ[n + 1] ◁ ∂Δ[1].ι) ≫ HA = tensorBoundaryOneDesc p.map q.map := by
        calc (Δ[n + 1] ◁ ∂Δ[1].ι) ≫ HA
            = Subcomplex.unionProd.ι₁ ∂Δ[n + 1] ∂Δ[1] ≫ S.ι ≫ HA := by
              rw [Subcomplex.unionProd.ι₁_ι_assoc]
          _ = Subcomplex.unionProd.ι₁ ∂Δ[n + 1] ∂Δ[1] ≫ a := by rw [hHA_S]
          _ = tensorBoundaryOneDesc p.map q.map := hpush.inl_desc _ _ _
      exact ι₁_of_boundaryOneDesc p.map q.map HA hbdry
    · calc ∂Δ[n + 1].ι ▷ Δ[1] ≫ HA
          = Subcomplex.unionProd.ι₂ ∂Δ[n + 1] ∂Δ[1] ≫ S.ι ≫ HA := by
            rw [Subcomplex.unionProd.ι₂_ι_assoc]
        _ = Subcomplex.unionProd.ι₂ ∂Δ[n + 1] ∂Δ[1] ≫ a := by rw [hHA_S]
        _ = fst (∂Δ[n + 1] : SSet.{u}) Δ[1] ≫ const x := hpush.inr_desc _ _ _
        _ = fst (∂Δ[n + 1] : SSet.{u}) Δ[1] ≫
              (const (Y := (Subcomplex.ofSimplex x : SSet.{u}))
                ⟨x, Subcomplex.mem_ofSimplex_obj x⟩) ≫ (Subcomplex.ofSimplex x).ι := by
            rw [const_ofSimplex_comp_ι]
  · -- Surjectivity on `π (n + 1) A x`: take `X = Δ[n + 1]`, `S = ∂Δ[n + 1]`.
    intro β
    induction β with | mk q =>
    have hq_comm : ∂Δ[n + 1].ι ≫ q.map = const (φ.app _ x) := by
      rw [q.comm, const_ofSimplex_comp_ι]
    have hcomm : (const x : (∂Δ[n + 1] : SSet.{u}) ⟶ A) ≫ φ = ∂Δ[n + 1].ι ≫ q.map := by
      rw [const_comp, hq_comm]
    obtain ⟨a', ha'S, ha'Rel⟩ :=
      exists_strict_extension_rel_zigzag φ hconn (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex)
        (const x) q.map hcomm
    let p : A.PtSimplex (n + 1) x :=
      { map := a'
        comm := by rw [ha'S, const_ofSimplex_comp_ι] }
    refine ⟨KanComplex.π.mk p, ?_⟩
    rw [KanComplex.π.map_mk]
    let Rel := fun f g : Δ[n + 1] ⟶ B ↦ ∃ H : Δ[n + 1] ⊗ Δ[1] ⟶ B,
      ι₀ ≫ H = f ∧ ι₁ ≫ H = g ∧
      ∂Δ[n + 1].ι ▷ Δ[1] ≫ H = fst (∂Δ[n + 1] : SSet.{u}) Δ[1] ≫ (∂Δ[n + 1].ι ≫ q.map)
    have hEq_of_Rel : ∀ {f g : Δ[n + 1] ⟶ B}, Relation.EqvGen Rel f g →
        ∀ (hf : ∂Δ[n + 1].ι ≫ f = const (φ.app _ x)) (hg : ∂Δ[n + 1].ι ≫ g = const (φ.app _ x)),
        KanComplex.π.mk (X := B) (x := φ.app _ x)
          ⟨f, by rw [hf, const_ofSimplex_comp_ι]⟩ =
        KanComplex.π.mk (X := B) (x := φ.app _ x)
          ⟨g, by rw [hg, const_ofSimplex_comp_ι]⟩ := by
      intro f g hrel
      induction hrel with
      | rel f₁ f₂ h =>
        intro hf₁ hf₂
        obtain ⟨H, hH₀, hH₁, hHrel⟩ := h
        refine KanComplex.π.mk_eq_mk_of_homotopy ⟨H, hH₀, hH₁, ?_⟩
        rw [hHrel, q.comm]
      | refl f₁ =>
        intro hf₁ hf₂
        rfl
      | symm f₁ f₂ _ ih =>
        intro hf₁ hf₂
        exact (ih hf₂ hf₁).symm
      | trans f₁ f₂ f₃ h₁ _ ih₁ ih₂ =>
        intro hf₁ hf₃
        have hf₂ : ∂Δ[n + 1].ι ≫ f₂ = const (φ.app _ x) := by
          have hiff := eq_of_eqvGen_boundary
            (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex) (∂Δ[n + 1].ι ≫ q.map) h₁
          rw [hq_comm] at hiff
          exact hiff.1 hf₁
        exact (ih₁ hf₁ hf₂).trans (ih₂ hf₂ hf₃)
    have hp_comm : ∂Δ[n + 1].ι ≫ (p.map ≫ φ) = const (φ.app _ x) := by
      rw [← Category.assoc, ha'S, const_comp]
    exact hEq_of_Rel ha'Rel hp_comm hq_comm

/-- Kan–Quillen weak equivalence corollary of `isWeakHomotopyEquivalence_of_isConnected_ihomOver`:
under the same connected-strict-fibers hypothesis on Kan complexes `A, B`, `φ : A ⟶ B` is a
`modelCategoryQuillen.WeakEquivalence` (i.e., `|φ| : |A| → |B|` is a topological weak homotopy
equivalence). -/
theorem weakEquivalence_of_isConnected_ihomOver [KanComplex A] [KanComplex B]
    (φ : A ⟶ B)
    (hconn : ∀ (K : SSet.{u}) [K.Finite] (b : K ⟶ B), (ihomOver φ b : SSet.{u}).IsConnected) :
    WeakEquivalence φ := by
  have : IsWeakHomotopyEquivalence φ :=
    isWeakHomotopyEquivalence_of_isConnected_ihomOver φ hconn
  rw [modelCategoryQuillen.weakEquivalence_iff]
  exact isWeakHomotopyEquivalence_toTop_map_of_kanComplex φ

/-- Nontrivial sharpness witness: for the unique map `φ : const (ULift Bool) ⟶ Δ[0]` (which is
NOT a weak homotopy equivalence), its strict fiber over `𝟙 Δ[0]` is NOT connected. -/
theorem exists_not_isConnected_ihomOver_of_bool_to_punit :
    ∃ (A B : SSet.{u}) (φ : A ⟶ B) (b : (Δ[0] : SSet.{u}) ⟶ B),
      ¬ (ihomOver φ b : SSet.{u}).IsConnected := by
  let A : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)
  let B : SSet.{u} := Δ[0]
  let φ : A ⟶ B := stdSimplex.isTerminalObj₀.from A
  refine ⟨A, B, φ, 𝟙 B, fun hconn ↦ ?_⟩
  let f₀ : (Δ[0] : SSet.{u}) ⟶ A := const (ULift.up false)
  let f₁ : (Δ[0] : SSet.{u}) ⟶ A := const (ULift.up true)
  let v₀ : (ihomOver φ (𝟙 B) : SSet.{u}) _⦋0⦌ :=
    ihomOver.obj₀Equiv.symm ⟨f₀, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  let v₁ : (ihomOver φ (𝟙 B) : SSet.{u}) _⦋0⦌ :=
    ihomOver.obj₀Equiv.symm ⟨f₁, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hEq : π₀.mk v₀ = π₀.mk v₁ := Subsingleton.elim _ _
  -- Evaluate vertices of `ihomOver φ (𝟙 B)` directly via `ihomOver.obj₀Equiv` at `0 : Δ[0]_0`.
  let val : (ihomOver φ (𝟙 B) : SSet.{u}) _⦋0⦌ → ULift.{u} Bool :=
    fun v ↦ yonedaEquiv (ihomOver.obj₀Equiv v).1
  have hval_edge : ∀ ⦃x y : (ihomOver φ (𝟙 B) : SSet.{u}) _⦋0⦌⦄,
      Edge x y → val x = val y := by
    intro x y e
    let g : Δ[0] ⊗ Δ[1] ⟶ A := (ihomOver.objEquiv e.edge).1
    have hsrc : ι₀ ≫ g = (ihomOver.obj₀Equiv x).1 := by
      have h1 := whiskerLeft_δ_uncurry_yonedaEquiv_symm (X := (Δ[0] : SSet.{u})) (Z := A)
        e.edge.1 (1 : Fin 2)
      rw [whiskerLeft_stdSimplex_δ_one] at h1
      have hδ : ((ihom (Δ[0] : SSet.{u})).obj A).δ 1 e.edge.1 = x.1 := congrArg Subtype.val e.src_eq
      rw [hδ, ← ihomObjEquiv_apply, ← ihomOver.objEquiv_apply_coe, ← ihomOver.obj₀Equiv_apply_coe,
        Category.assoc] at h1
      exact (cancel_epi (fst (Δ[0] : SSet.{u}) Δ[0])).1 h1
    have htgt : ι₁ ≫ g = (ihomOver.obj₀Equiv y).1 := by
      have h1 := whiskerLeft_δ_uncurry_yonedaEquiv_symm (X := (Δ[0] : SSet.{u})) (Z := A)
        e.edge.1 (0 : Fin 2)
      rw [whiskerLeft_stdSimplex_δ_zero] at h1
      have hδ : ((ihom (Δ[0] : SSet.{u})).obj A).δ 0 e.edge.1 = y.1 := congrArg Subtype.val e.tgt_eq
      rw [hδ, ← ihomObjEquiv_apply, ← ihomOver.objEquiv_apply_coe, ← ihomOver.obj₀Equiv_apply_coe,
        Category.assoc] at h1
      exact (cancel_epi (fst (Δ[0] : SSet.{u}) Δ[0])).1 h1
    let e01 : (Δ[0] ⊗ Δ[1]).Edge
        (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)
        (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) :=
      Edge.mk (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0),
        stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
        (Prod.ext (stdSimplex.obj₀Equiv.injective (Fin.ext (by omega)))
          (stdSimplex.obj₀Equiv.injective rfl))
        (Prod.ext (stdSimplex.obj₀Equiv.injective (Fin.ext (by omega)))
          (stdSimplex.obj₀Equiv.injective rfl))
    have hg01 : g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) =
        g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) :=
      (e01.map g).src_eq.symm.trans (e01.map g).tgt_eq
    dsimp only [val]
    have h0 : yonedaEquiv (ihomOver.obj₀Equiv x).1 =
        g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) := by
      rw [← hsrc, yonedaEquiv_comp]
      congr 1
      refine Prod.ext ?_ ?_
      · apply stdSimplex.obj₀Equiv.injective; exact Fin.ext (by omega)
      · rfl
    have h1 : yonedaEquiv (ihomOver.obj₀Equiv y).1 =
        g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) := by
      rw [← htgt, yonedaEquiv_comp]
      congr 1
      refine Prod.ext ?_ ?_
      · apply stdSimplex.obj₀Equiv.injective; exact Fin.ext (by omega)
      · rfl
    rw [h0, h1]
    exact hg01
  have hbool := congrArg (π₀.lift val hval_edge) hEq
  simp only [π₀.lift_mk] at hbool
  have hv₀ : val v₀ = ULift.up false := by
    dsimp only [val, v₀, f₀]
    rw [Equiv.apply_symm_apply, yonedaEquiv_const]
  have hv₁ : val v₁ = ULift.up true := by
    dsimp only [val, v₁, f₁]
    rw [Equiv.apply_symm_apply, yonedaEquiv_const]
  rw [hv₀, hv₁] at hbool
  exact Bool.false_ne_true (congrArg ULift.down hbool)

end ConnectedStrictFibers

end SSet
