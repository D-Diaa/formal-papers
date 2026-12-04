module

public import PaperLib.CategoryTheory.HigherToposAlgebra.PosetGluing
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex
public import TauCeti.AlgebraicTopology.SimplicialSet.Slice

import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# Skeletal Terminal Lifting and Cone-Join Helpers

This module provides the generic skeletal lifting engine and boundary-product gluers shared by
both the plain and parametrized right-adjoint constructions:

* `SSet.skeletal_terminal_lift`, `SSet.skeletal_terminal_section`, and
  `SSet.skeletal_terminal_lift_boundary_prod`: inductive lifting along monomorphisms containing all
  `0`-simplices whose missing nondegenerate positive-dimensional simplices have last vertex in a
  given predicate `IsTerm`.
* `SSet.boundaryOneProdDesc` and `SSet.boundaryTwoProdDesc`: explicit gluers for maps out of
  `∂Δ[1] ⊗ Y` and `∂Δ[2] ⊗ Y`.
* `SSet.coneToJoin`, `SSet.extendLast`, and `SSet.PullbackSlice`: cone-to-join isomorphism and
  naturality lemmas for maps into `nerve` of preorders.
-/

public section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

namespace SSet

/-! ### 1. Generic skeletal terminal-vertex lifting engine -/

section SkeletalLifting

private lemma simplex_eq_const_map_of_mem_skeleton_one {X : SSet.{u}} {d : ℕ}
    (x : X _⦋d⦌) (hx : x ∈ (X.skeleton 1).obj (op ⦋d⦌)) :
    X.map (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op
      (X.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ 0).op x) = x := by
  rw [skeleton_succ, skeleton_zero, bot_sup_eq] at hx
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at hx
  obtain ⟨y, hy⟩ := hx
  rw [Subcomplex.mem_ofSimplex_obj_iff] at hy
  obtain ⟨f, rfl⟩ := hy
  have hf : f = SimplexCategory.const ⦋d⦌ ⦋0⦌ 0 := Subsingleton.elim _ _
  subst hf
  have hcomp : SimplexCategory.const ⦋0⦌ ⦋d⦌ 0 ≫ SimplexCategory.const ⦋d⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ :=
    Subsingleton.elim _ _
  have hv : X.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ 0).op
      (X.map (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op y.1) = y.1 := by
    calc
      _ = (X.map (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op ≫
            X.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ 0).op) y.1 := rfl
      _ = X.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ 0 ≫ SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op y.1 := by
        rw [← X.map_comp]; rfl
      _ = y.1 := by rw [hcomp, op_id, X.map_id]; rfl
  rw [hv]

private lemma const_zero_comp_eq {d d' : ℕ} (φ : ⦋d'⦌ ⟶ ⦋d⦌) :
    φ ≫ SimplexCategory.const ⦋d⦌ ⦋0⦌ 0 = SimplexCategory.const ⦋d'⦌ ⦋0⦌ 0 :=
  Subsingleton.elim _ _

/-- **Generic Skeletal Terminal-Vertex Lifting Engine**: given `p : M ⟶ Base` and a vertex
predicate `IsTerm : M _⦋0⦌ → Prop` satisfying single-simplex boundary filling whenever the last
vertex satisfies `IsTerm`, any lifting problem along a monomorphism `i : K ⟶ X` containing all
`0`-simplices of `X` whose missing nondegenerate `(m + 1)`-simplices have last vertex in `K` mapped
by `g` into `IsTerm` admits a diagonal filler `h : X ⟶ M`. -/
theorem skeletal_terminal_lift {Base M K X : SSet.{u}}
    (p : M ⟶ Base) (IsTerm : M _⦋0⦌ → Prop)
    (hfill : ∀ (m : ℕ) (σ₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ M) (τ : Δ[m + 1] ⟶ Base),
      σ₀ ≫ p = ∂Δ[m + 1].ι ≫ τ →
      IsTerm (M.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op
        (yonedaEquiv (boundary.ι 0 ≫ σ₀))) →
      ∃ σ : Δ[m + 1] ⟶ M, ∂Δ[m + 1].ι ≫ σ = σ₀ ∧ σ ≫ p = τ)
    (i : K ⟶ X) [Mono i] (f : X ⟶ Base) (g : K ⟶ M) (hcomm : g ≫ p = i ≫ f)
    (h0 : ∀ x : X _⦋0⦌, x ∈ Set.range (i.app (op ⦋0⦌)))
    (hlast : ∀ (m : ℕ) (x : X _⦋m + 1⦌),
      x ∈ X.nonDegenerate (m + 1) → x ∉ Set.range (i.app (op ⦋m + 1⦌)) →
      ∃ k : K _⦋0⦌,
        i.app (op ⦋0⦌) k = X.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op x ∧
        IsTerm (g.app (op ⦋0⦌) k)) :
    ∃ h : X ⟶ M, i ≫ h = g ∧ h ≫ p = f := by
  classical
  let e0 : (K ⟶ (skeletonOfMono i 0 : SSet.{u})) :=
    Subcomplex.toRange i ≫ (Subcomplex.eqToIso (skeletonOfMono_zero i)).inv
  have he0_iso : IsIso e0 := by
    have : IsIso (Subcomplex.toRange i) := inferInstance
    infer_instance
  let e0Iso : K ≅ (skeletonOfMono i 0 : SSet.{u}) := asIso e0
  have he0_ι : e0Iso.hom ≫ (skeletonOfMono i 0).ι = i := by
    change Subcomplex.toRange i ≫ (Subcomplex.eqToIso (skeletonOfMono_zero i)).inv ≫
      (skeletonOfMono i 0).ι = i
    have h1 : (Subcomplex.eqToIso (skeletonOfMono_zero i)).inv ≫ (skeletonOfMono i 0).ι =
        (Subcomplex.range i).ι := by
      simp [Subcomplex.eqToIso]
    rw [h1, Subcomplex.toRange_ι]
  have h0_p : e0Iso.inv ≫ g ≫ p = (skeletonOfMono i 0).ι ≫ f := by
    calc
      e0Iso.inv ≫ g ≫ p = e0Iso.inv ≫ i ≫ f := by rw [hcomm]
      _ = e0Iso.inv ≫ (e0Iso.hom ≫ (skeletonOfMono i 0).ι) ≫ f :=
        congrArg (fun x ↦ e0Iso.inv ≫ x ≫ f) he0_ι.symm
      _ = (skeletonOfMono i 0).ι ≫ f := by rw [← Category.assoc, e0Iso.inv_hom_id_assoc]
  -- Package inductive step data for each filtration level `n`.
  let StepData (n : ℕ) :=
    { h : (skeletonOfMono i n : SSet.{u}) ⟶ M //
        h ≫ p = (skeletonOfMono i n).ι ≫ f ∧
        Subcomplex.homOfLE ((skeletonOfMono i).monotone (Nat.zero_le n)) ≫ h = e0Iso.inv ≫ g }
  let hStep0 : StepData 0 :=
    ⟨e0Iso.inv ≫ g, by rw [Category.assoc, h0_p], by
      have : Subcomplex.homOfLE ((skeletonOfMono i).monotone (Nat.zero_le 0)) =
          𝟙 (skeletonOfMono i 0 : SSet.{u}) := by
        ext ⟨m⟩ x; rfl
      rw [this, Category.id_comp]⟩
  let step : ∀ (d : ℕ), StepData d → StepData (d + 1) := fun d ⟨hd, hdp, hd0⟩ ↦ by
    let extendCell (c : relativeCellComplexOfMono.Cell i d) :
        { σ : Δ[d] ⟶ M //
            ∂Δ[d].ι ≫ σ = c.ιSigmaBoundary ≫ relativeCellComplexOfMono.t i d ≫ hd ∧
            σ ≫ p = c.map ≫ f } := by
      cases d with
      | zero => exact False.elim (c.notMem (h0 c.simplex))
      | succ m =>
        let σ₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ M :=
          c.ιSigmaBoundary ≫ relativeCellComplexOfMono.t i (m + 1) ≫ hd
        have hex : ∃ σ : Δ[m + 1] ⟶ M, ∂Δ[m + 1].ι ≫ σ = σ₀ ∧ σ ≫ p = c.map ≫ f := by
          have hsq : σ₀ ≫ p = ∂Δ[m + 1].ι ≫ (c.map ≫ f) := by
            dsimp only [σ₀]
            calc
              (c.ιSigmaBoundary ≫ relativeCellComplexOfMono.t i (m + 1) ≫ hd) ≫ p
                = c.ιSigmaBoundary ≫ relativeCellComplexOfMono.t i (m + 1) ≫ hd ≫ p := by
                    simp only [Category.assoc]
              _ = (c.ιSigmaBoundary ≫ relativeCellComplexOfMono.t i (m + 1) ≫
                    (skeletonOfMono i (m + 1)).ι) ≫ f := by
                    rw [hdp]; simp only [Category.assoc]
              _ = (∂Δ[m + 1].ι ≫ c.ιSigmaStdSimplex ≫ relativeCellComplexOfMono.b i (m + 1) ≫
                    (skeletonOfMono i (m + 2)).ι) ≫ f := by
                    rw [c.ι_t_ι_eq_ι_l_b_ι]
              _ = ∂Δ[m + 1].ι ≫ (c.ιSigmaStdSimplex ≫ relativeCellComplexOfMono.b i (m + 1) ≫
                    (skeletonOfMono i (m + 2)).ι) ≫ f := by
                    simp only [Category.assoc]
              _ = ∂Δ[m + 1].ι ≫ c.map ≫ f := by rw [c.ι_b_ι]
          obtain ⟨k, hk_eq, hk_term⟩ := hlast m c.simplex c.nonDegenerate c.notMem
          have hlast_eq : M.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op
              (yonedaEquiv (boundary.ι 0 ≫ σ₀)) = g.app (op ⦋0⦌) k := by
            have hv1 : (boundary.ι (0 : Fin (m + 2)) ≫ σ₀).app (op ⦋0⦌)
                (stdSimplex.obj₀Equiv.symm (Fin.last m)) =
                M.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op
                  (yonedaEquiv (boundary.ι 0 ≫ σ₀)) := by
              exact ConcreteCategory.congr_hom
                ((boundary.ι (0 : Fin (m + 2)) ≫ σ₀).naturality
                  (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
                (yonedaEquiv (𝟙 (Δ[m] : SSet.{u})))
            rw [← hv1]
            let w : (∂Δ[m + 1] : SSet.{u}) _⦋0⦌ :=
              (boundary.ι (0 : Fin (m + 2))).app (op ⦋0⦌)
                (stdSimplex.obj₀Equiv.symm (Fin.last m))
            have hw_val : w.val = stdSimplex.obj₀Equiv.symm (Fin.last (m + 1)) := by
              refine stdSimplex.ext _ _ fun j ↦ ?_
              fin_cases j
              change (0 : Fin (m + 2)).succAbove (Fin.last m) = Fin.last (m + 1)
              rw [Fin.succAbove_zero]
              exact Fin.succ_last m
            let z : (skeletonOfMono i (m + 1)).obj (op ⦋0⦌) :=
              (c.ιSigmaBoundary ≫ relativeCellComplexOfMono.t i (m + 1)).app (op ⦋0⦌) w
            have hz_val : z.1 = i.app (op ⦋0⦌) k := by
              change ((c.ιSigmaBoundary ≫ relativeCellComplexOfMono.t i (m + 1) ≫
                (skeletonOfMono i (m + 1)).ι).app (op ⦋0⦌) w) = i.app (op ⦋0⦌) k
              rw [c.ι_t_ι_eq_ι_l_b_ι, c.ι_b_ι]
              change c.map.app (op ⦋0⦌) w.val = i.app (op ⦋0⦌) k
              rw [hw_val, hk_eq]
              rfl
            let z0 : (skeletonOfMono i 0).obj (op ⦋0⦌) := e0Iso.hom.app (op ⦋0⦌) k
            have hz0_val : z0.1 = i.app (op ⦋0⦌) k := by
              change (e0Iso.hom ≫ (skeletonOfMono i 0).ι).app (op ⦋0⦌) k = i.app (op ⦋0⦌) k
              rw [he0_ι]
            have hzz : z = (Subcomplex.homOfLE
                ((skeletonOfMono i).monotone (Nat.zero_le (m + 1)))).app (op ⦋0⦌) z0 :=
              Subtype.ext (hz_val.trans hz0_val.symm)
            have hstep : (boundary.ι (0 : Fin (m + 2)) ≫ σ₀).app (op ⦋0⦌)
                (stdSimplex.obj₀Equiv.symm (Fin.last m)) = hd.app (op ⦋0⦌) z := rfl
            rw [hstep, hzz]
            have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hd0 (op ⦋0⦌)) z0
            refine h1.trans ?_
            change (e0Iso.hom ≫ e0Iso.inv ≫ g).app (op ⦋0⦌) k = g.app (op ⦋0⦌) k
            rw [e0Iso.hom_inv_id_assoc]
          exact hfill m σ₀ (c.map ≫ f) hsq (hlast_eq.symm ▸ hk_term)
        exact ⟨hex.choose, hex.choose_spec⟩
    let σSum : relativeCellComplexOfMono.sigmaStdSimplex i d ⟶ M :=
      Sigma.desc (fun c ↦ (extendCell c).1)
    have hsq : relativeCellComplexOfMono.t i d ≫ hd =
        relativeCellComplexOfMono.l i d ≫ σSum := by
      ext c : 1
      have hdesc : c.ιSigmaStdSimplex ≫ σSum = (extendCell c).1 :=
        colimit.ι_desc _ _
      calc
        c.ιSigmaBoundary ≫ relativeCellComplexOfMono.t i d ≫ hd
          = ∂Δ[d].ι ≫ (extendCell c).1 := (extendCell c).2.1.symm
        _ = ∂Δ[d].ι ≫ c.ιSigmaStdSimplex ≫ σSum := by rw [hdesc]
        _ = (∂Δ[d].ι ≫ c.ιSigmaStdSimplex) ≫ σSum := by simp only [Category.assoc]
        _ = (c.ιSigmaBoundary ≫ relativeCellComplexOfMono.l i d) ≫ σSum := by rw [c.ι_l]
        _ = c.ιSigmaBoundary ≫ relativeCellComplexOfMono.l i d ≫ σSum := by
            simp only [Category.assoc]
    let hnext : (skeletonOfMono i (d + 1) : SSet.{u}) ⟶ M :=
      (relativeCellComplexOfMono.isPushout i d).desc hd σSum hsq
    have hr : relativeCellComplexOfMono.r i d ≫ hnext = hd :=
      (relativeCellComplexOfMono.isPushout i d).inl_desc hd σSum hsq
    have hb : relativeCellComplexOfMono.b i d ≫ hnext = σSum :=
      (relativeCellComplexOfMono.isPushout i d).inr_desc hd σSum hsq
    have hnext_p : hnext ≫ p = (skeletonOfMono i (d + 1)).ι ≫ f := by
      refine (relativeCellComplexOfMono.isPushout i d).hom_ext ?_ ?_
      · rw [← Category.assoc, hr, hdp, ← Category.assoc]
        rfl
      · rw [← Category.assoc, hb]
        ext c : 1
        have hdesc : c.ιSigmaStdSimplex ≫ σSum = (extendCell c).1 := colimit.ι_desc _ _
        calc
          c.ιSigmaStdSimplex ≫ σSum ≫ p
            = (c.ιSigmaStdSimplex ≫ σSum) ≫ p := by simp only [Category.assoc]
          _ = (extendCell c).1 ≫ p := by rw [hdesc]
          _ = c.map ≫ f := (extendCell c).2.2
          _ = (c.ιSigmaStdSimplex ≫ relativeCellComplexOfMono.b i d ≫
                (skeletonOfMono i (d + 1)).ι) ≫ f := by rw [c.ι_b_ι]
          _ = c.ιSigmaStdSimplex ≫ relativeCellComplexOfMono.b i d ≫
                (skeletonOfMono i (d + 1)).ι ≫ f := by simp only [Category.assoc]
    have hnext_0 : Subcomplex.homOfLE ((skeletonOfMono i).monotone (Nat.zero_le (d + 1))) ≫
        hnext = e0Iso.inv ≫ g := by
      have hcomp : Subcomplex.homOfLE ((skeletonOfMono i).monotone (Nat.zero_le (d + 1))) =
          Subcomplex.homOfLE ((skeletonOfMono i).monotone (Nat.zero_le d)) ≫
            relativeCellComplexOfMono.r i d := by
        ext ⟨m⟩ x; rfl
      rw [hcomp, Category.assoc, hr, hd0]
    exact ⟨hnext, hnext_p, hnext_0⟩
  let seq : ∀ n : ℕ, StepData n := Nat.rec hStep0 step
  have hseq_r : ∀ d : ℕ, relativeCellComplexOfMono.r i d ≫ (seq (d + 1)).1 = (seq d).1 := by
    intro d
    exact (relativeCellComplexOfMono.isPushout i d).inl_desc _ _ _
  have hseq_le : ∀ {a b : ℕ} (hab : a ≤ b),
      Subcomplex.homOfLE ((skeletonOfMono i).monotone hab) ≫ (seq b).1 = (seq a).1 := by
    intro a b hab
    induction hab with
    | refl =>
      have : Subcomplex.homOfLE ((skeletonOfMono i).monotone le_rfl) =
          𝟙 (skeletonOfMono i a : SSet.{u}) := by ext ⟨m⟩ x; rfl
      rw [this, Category.id_comp]
    | @step b hab ih =>
      have hc : Subcomplex.homOfLE ((skeletonOfMono i).monotone (Nat.le_succ_of_le hab)) =
          Subcomplex.homOfLE ((skeletonOfMono i).monotone hab) ≫
            relativeCellComplexOfMono.r i b := by ext ⟨m⟩ x; rfl
      rw [hc, Category.assoc, hseq_r b, ih]
  have hmem_top : ∀ (m : SimplexCategory) (N : ℕ) (_ : m.len < N) (x : X.obj (op m)),
      x ∈ (skeletonOfMono i N).obj (op m) := by
    intro m N hlt x
    rw [skeletonOfMono_obj_eq_top i hlt]
    trivial
  let h : X ⟶ M := {
    app := fun ⟨m⟩ ↦ TypeCat.ofHom fun x ↦
      (seq (m.len + 1)).1.app (op m) ⟨x, hmem_top m (m.len + 1) (Nat.lt_succ_self _) x⟩
    naturality := fun {m n} φ ↦ by
      rcases m with ⟨m⟩; rcases n with ⟨n⟩
      ext x
      let N := max (m.len + 1) (n.len + 1)
      have hmN : m.len + 1 ≤ N := le_max_left _ _
      have hnN : n.len + 1 ≤ N := le_max_right _ _
      have hmlt : m.len < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hmN
      have hnlt : n.len < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hnN
      have h1 : (seq (m.len + 1)).1.app (op m)
          ⟨x, hmem_top m (m.len + 1) (Nat.lt_succ_self _) x⟩ =
          (seq N).1.app (op m) ⟨x, hmem_top m N hmlt x⟩ := by
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app (hseq_le hmN) (op m))
          ⟨x, hmem_top m (m.len + 1) (Nat.lt_succ_self _) x⟩).symm
      have h2 : (seq (n.len + 1)).1.app (op n)
          ⟨X.map φ x, hmem_top n (n.len + 1) (Nat.lt_succ_self _) (X.map φ x)⟩ =
          (seq N).1.app (op n) ⟨X.map φ x, hmem_top n N hnlt (X.map φ x)⟩ := by
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app (hseq_le hnN) (op n))
          ⟨X.map φ x, hmem_top n (n.len + 1) (Nat.lt_succ_self _) (X.map φ x)⟩).symm
      change (seq (n.len + 1)).1.app (op n)
          ⟨X.map φ x, hmem_top n (n.len + 1) (Nat.lt_succ_self _) (X.map φ x)⟩ =
        M.map φ ((seq (m.len + 1)).1.app (op m)
          ⟨x, hmem_top m (m.len + 1) (Nat.lt_succ_self _) x⟩)
      rw [h1, h2]
      exact ConcreteCategory.congr_hom ((seq N).1.naturality φ)
        ⟨x, hmem_top m N hmlt x⟩ }
  refine ⟨h, ?_, ?_⟩
  · ext ⟨m⟩ k
    change (seq (m.len + 1)).1.app (op m)
      ⟨i.app (op m) k, hmem_top m (m.len + 1) (Nat.lt_succ_self _) (i.app (op m) k)⟩ =
      g.app (op m) k
    let k0 : (skeletonOfMono i 0).obj (op m) := e0Iso.hom.app (op m) k
    have hk0 : k0.1 = i.app (op m) k := by
      change (e0Iso.hom ≫ (skeletonOfMono i 0).ι).app (op m) k = i.app (op m) k
      rw [he0_ι]
    have hsub : (⟨i.app (op m) k,
        hmem_top m (m.len + 1) (Nat.lt_succ_self _) (i.app (op m) k)⟩ :
          (skeletonOfMono i (m.len + 1)).obj (op m)) =
        (Subcomplex.homOfLE ((skeletonOfMono i).monotone (Nat.zero_le _))).app (op m) k0 :=
      Subtype.ext hk0.symm
    rw [hsub]
    have h1 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (seq (m.len + 1)).2.2 (op m)) k0
    refine h1.trans ?_
    change (e0Iso.hom ≫ e0Iso.inv ≫ g).app (op m) k = g.app (op m) k
    rw [e0Iso.hom_inv_id_assoc]
  · ext ⟨m⟩ x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (seq (m.len + 1)).2.1 (op m)) _

/-- Construct a section `s : Base ⟶ M` of `p : M ⟶ Base` extending prescribed terminal vertices
`v : Base _⦋0⦌ → M _⦋0⦌`. -/
theorem skeletal_terminal_section {Base M : SSet.{u}}
    (p : M ⟶ Base) (IsTerm : M _⦋0⦌ → Prop)
    (hfill : ∀ (m : ℕ) (σ₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ M) (τ : Δ[m + 1] ⟶ Base),
      σ₀ ≫ p = ∂Δ[m + 1].ι ≫ τ →
      IsTerm (M.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op
        (yonedaEquiv (boundary.ι 0 ≫ σ₀))) →
      ∃ σ : Δ[m + 1] ⟶ M, ∂Δ[m + 1].ι ≫ σ = σ₀ ∧ σ ≫ p = τ)
    (v : Base _⦋0⦌ → M _⦋0⦌)
    (hv_p : ∀ x : Base _⦋0⦌, p.app (op ⦋0⦌) (v x) = x)
    (hv_term : ∀ x : Base _⦋0⦌, IsTerm (v x)) :
    ∃ s : Base ⟶ M, s ≫ p = 𝟙 Base ∧ ∀ x : Base _⦋0⦌, s.app (op ⦋0⦌) x = v x := by
  let g : (Base.skeleton 1 : SSet.{u}) ⟶ M := {
    app := fun ⟨m⟩ ↦ TypeCat.ofHom fun x ↦
      M.map (SimplexCategory.const m ⦋0⦌ 0).op
        (v (Base.map (SimplexCategory.const ⦋0⦌ m 0).op x.1))
    naturality := fun {m n} φ ↦ by
      rcases m with ⟨m⟩; rcases n with ⟨n⟩
      ext ⟨x, hx⟩
      change M.map (SimplexCategory.const n ⦋0⦌ 0).op
          (v (Base.map (SimplexCategory.const ⦋0⦌ n 0).op (Base.map φ x))) =
        M.map φ (M.map (SimplexCategory.const m ⦋0⦌ 0).op
          (v (Base.map (SimplexCategory.const ⦋0⦌ m 0).op x)))
      have hx0 := simplex_eq_const_map_of_mem_skeleton_one x hx
      let y0 : Base _⦋0⦌ := Base.map (SimplexCategory.const ⦋0⦌ m 0).op x
      have hy0_eq : Base.map (SimplexCategory.const ⦋0⦌ n 0).op (Base.map φ x) = y0 := by
        rw [← hx0]
        change (Base.map (SimplexCategory.const m ⦋0⦌ 0).op ≫
            Base.map φ ≫ Base.map (SimplexCategory.const ⦋0⦌ n 0).op) y0 = y0
        rw [← Base.map_comp, ← Base.map_comp]
        have hop : (SimplexCategory.const m ⦋0⦌ 0).op ≫ φ ≫
            (SimplexCategory.const ⦋0⦌ n 0).op = 𝟙 (op ⦋0⦌) :=
          Quiver.Hom.unop_inj (Subsingleton.elim _ _)
        change Base.map ((SimplexCategory.const m ⦋0⦌ 0).op ≫
            (φ ≫ (SimplexCategory.const ⦋0⦌ n 0).op)) y0 = y0
        rw [hop, Base.map_id]; rfl
      rw [hy0_eq]
      change M.map (SimplexCategory.const n ⦋0⦌ 0).op (v y0) =
        (M.map (SimplexCategory.const m ⦋0⦌ 0).op ≫ M.map φ) (v y0)
      rw [← M.map_comp]
      have h1 : φ.unop ≫ SimplexCategory.const m ⦋0⦌ 0 =
          SimplexCategory.const n ⦋0⦌ 0 := const_zero_comp_eq φ.unop
      have hop : (SimplexCategory.const m ⦋0⦌ 0).op ≫ φ =
          (SimplexCategory.const n ⦋0⦌ 0).op :=
        Quiver.Hom.unop_inj h1
      rw [hop] }
  have hg_comm : g ≫ p = (Base.skeleton 1).ι ≫ 𝟙 Base := by
    ext ⟨m⟩ ⟨x, hx⟩
    rw [Category.comp_id]
    change (M.map (SimplexCategory.const m ⦋0⦌ 0).op ≫ p.app (op m))
        (v (Base.map (SimplexCategory.const ⦋0⦌ m 0).op x)) = x
    have hnat := ConcreteCategory.congr_hom
      (p.naturality (SimplexCategory.const m ⦋0⦌ 0).op)
      (v (Base.map (SimplexCategory.const ⦋0⦌ m 0).op x))
    rw [hnat]
    change Base.map (SimplexCategory.const m ⦋0⦌ 0).op
        (p.app (op ⦋0⦌) (v (Base.map (SimplexCategory.const ⦋0⦌ m 0).op x))) = x
    rw [hv_p]
    exact simplex_eq_const_map_of_mem_skeleton_one x hx
  have hg_zero : ∀ x : Base _⦋0⦌,
      g.app (op ⦋0⦌) ⟨x, Base.mem_skeleton x (Nat.zero_lt_one)⟩ = v x := by
    intro x
    change M.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
        (v (Base.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x)) = v x
    have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
    rw [h0, op_id, Base.map_id, M.map_id]; rfl
  obtain ⟨s, hs1, hs2⟩ := skeletal_terminal_lift p IsTerm hfill (Base.skeleton 1).ι (𝟙 Base) g
    hg_comm
    (fun x ↦ ⟨⟨x, Base.mem_skeleton x Nat.zero_lt_one⟩, rfl⟩)
    (fun m x _ _ ↦ by
      let xl : Base _⦋0⦌ := Base.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op x
      refine ⟨⟨xl, Base.mem_skeleton xl Nat.zero_lt_one⟩, rfl, ?_⟩
      rw [hg_zero xl]
      exact hv_term xl)
  refine ⟨s, hs2, fun x ↦ ?_⟩
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app hs1 (op ⦋0⦌))
    ⟨x, Base.mem_skeleton x Nat.zero_lt_one⟩
  exact h.trans (hg_zero x)

private lemma mono_boundary_whiskerRight (k : ℕ) (Y : SSet.{u}) :
    Mono (∂Δ[k + 1].ι ▷ Y) := by
  have : ∀ n : SimplexCategoryᵒᵖ, Mono ((∂Δ[k + 1].ι ▷ Y).app n) := by
    intro n
    rw [CategoryTheory.mono_iff_injective]
    rintro ⟨⟨a1, ha1⟩, a2⟩ ⟨⟨b1, hb1⟩, b2⟩ hab
    change (a1, a2) = (b1, b2) at hab
    obtain ⟨h1, h2⟩ := Prod.mk.inj hab
    exact Prod.ext (Subtype.ext h1) h2
  exact NatTrans.mono_of_mono_app _

/-- Lift a morphism from `∂Δ[k + 1] ⊗ Y` to `Δ[k + 1] ⊗ Y` along `p : M ⟶ Base` whenever the last
vertex `(Fin.last (k + 1), y)` maps into `IsTerm` for every `y : Y _⦋0⦌`. -/
theorem skeletal_terminal_lift_boundary_prod {Base M Y : SSet.{u}}
    (p : M ⟶ Base) (IsTerm : M _⦋0⦌ → Prop)
    (hfill : ∀ (m : ℕ) (σ₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ M) (τ : Δ[m + 1] ⟶ Base),
      σ₀ ≫ p = ∂Δ[m + 1].ι ≫ τ →
      IsTerm (M.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op
        (yonedaEquiv (boundary.ι 0 ≫ σ₀))) →
      ∃ σ : Δ[m + 1] ⟶ M, ∂Δ[m + 1].ι ≫ σ = σ₀ ∧ σ ≫ p = τ)
    (k : ℕ) (f : (Δ[k + 1] : SSet.{u}) ⊗ Y ⟶ Base)
    (g : (∂Δ[k + 1] : SSet.{u}) ⊗ Y ⟶ M)
    (hcomm : g ≫ p = (∂Δ[k + 1].ι ▷ Y) ≫ f)
    (hterm : ∀ y : Y _⦋0⦌, IsTerm (g.app (op ⦋0⦌) (boundary.vertex k (Fin.last (k + 1)), y))) :
    ∃ h : (Δ[k + 1] : SSet.{u}) ⊗ Y ⟶ M, (∂Δ[k + 1].ι ▷ Y) ≫ h = g ∧ h ≫ p = f := by
  have hmono : Mono (∂Δ[k + 1].ι ▷ Y) := mono_boundary_whiskerRight k Y
  refine @skeletal_terminal_lift Base M ((∂Δ[k + 1] : SSet.{u}) ⊗ Y) (Δ[k + 1] ⊗ Y)
    p IsTerm hfill (∂Δ[k + 1].ι ▷ Y) hmono f g hcomm ?_ ?_
  · rintro ⟨a, y⟩
    exact ⟨(⟨a, by rw [boundary_obj_eq_univ 0 (k + 1)]; trivial⟩, y), rfl⟩
  · rintro m ⟨α, y⟩ _ hnot
    have hα_not : α ∉ (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).obj (op ⦋m + 1⦌) :=
      fun hmem ↦ hnot ⟨(⟨α, hmem⟩, y), rfl⟩
    have hsurj : Function.Surjective α := by
      by_contra hns
      exact hα_not (by simpa [boundary] using hns)
    obtain ⟨j, hj⟩ := hsurj (Fin.last (k + 1))
    have hlast_α : α (Fin.last (m + 1)) = Fin.last (k + 1) :=
      le_antisymm (Fin.le_last _) (hj ▸ (stdSimplex.objEquiv α).toOrderHom.monotone (Fin.le_last j))
    let yl : Y _⦋0⦌ := Y.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op y
    refine ⟨(boundary.vertex k (Fin.last (k + 1)), yl), ?_, hterm yl⟩
    refine Prod.ext ?_ rfl
    change (boundary.vertex k (Fin.last (k + 1))).val =
      (Δ[k + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op α
    rw [boundary.vertex_val]
    refine stdSimplex.ext _ _ fun t ↦ ?_
    fin_cases t
    exact hlast_α.symm

/-- Construct a morphism `(∂Δ[1] : SSet.{u}) ⊗ Y ⟶ Z` from its `0`- and `1`-slices. -/
noncomputable def boundaryOneProdDesc {Y Z : SSet.{u}} (f0 f1 : Y ⟶ Z) :
    (∂Δ[1] : SSet.{u}) ⊗ Y ⟶ Z where
  app := fun ⟨⟨d⟩⟩ ↦ TypeCat.ofHom fun ⟨⟨a, _⟩, y⟩ ↦
    if (a : (Δ[1] : SSet.{u}) _⦋d⦌) 0 = 0 then f0.app (op ⦋d⦌) y else f1.app (op ⦋d⦌) y
  naturality := fun {m n} φ ↦ by
    rcases m with ⟨⟨d⟩⟩; rcases n with ⟨⟨e⟩⟩
    ext ⟨⟨a, ha⟩, y⟩
    have hns : ¬ Function.Surjective (a : (Δ[1] : SSet.{u}) _⦋d⦌) := by
      simpa [boundary] using ha
    have hconst : ∀ i : Fin (d + 1), (a : (Δ[1] : SSet.{u}) _⦋d⦌) i = a 0 := by
      intro i
      by_contra hne
      apply hns
      intro b
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
      · have : a 0 = 0 ∨ a i = 0 := by
          generalize a 0 = u at hne ⊢; generalize a i = v at hne ⊢
          revert hne; fin_cases u <;> fin_cases v <;> decide
        rcases this with h0 | hi
        · exact ⟨0, h0⟩
        · exact ⟨i, hi⟩
      · have hj : j = 0 := Subsingleton.elim _ _
        subst hj
        have : a 0 = 1 ∨ a i = 1 := by
          generalize a 0 = u at hne ⊢; generalize a i = v at hne ⊢
          revert hne; fin_cases u <;> fin_cases v <;> decide
        rcases this with h0 | hi
        · exact ⟨0, h0⟩
        · exact ⟨i, hi⟩
    change (if a (φ.unop.toOrderHom 0) = 0 then f0.app (op ⦋e⦌) (Y.map φ y)
        else f1.app (op ⦋e⦌) (Y.map φ y)) =
      Z.map φ (if a 0 = 0 then f0.app (op ⦋d⦌) y else f1.app (op ⦋d⦌) y)
    rw [hconst (φ.unop.toOrderHom 0)]
    split_ifs
    · exact ConcreteCategory.congr_hom (f0.naturality φ) y
    · exact ConcreteCategory.congr_hom (f1.naturality φ) y

@[simp]
lemma lift_const_boundaryOneProdDesc_zero {Y Z : SSet.{u}} (f0 f1 : Y ⟶ Z) :
    lift (const (boundary.vertex 0 0)) (𝟙 Y) ≫ boundaryOneProdDesc f0 f1 = f0 := by
  ext ⟨⟨d⟩⟩ y
  change (if ((∂Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op
      (boundary.vertex 0 0)).val 0 = 0 then f0.app (op ⦋d⦌) y else f1.app (op ⦋d⦌) y) =
    f0.app (op ⦋d⦌) y
  have hv : ((∂Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op
      (boundary.vertex 0 0)).val 0 = (0 : Fin 2) := by
    change ((boundary.vertex 0 0).val : (Δ[1] : SSet.{u}) _⦋0⦌) 0 = 0
    rw [boundary.vertex_val]; rfl
  rw [hv]; simp

@[simp]
lemma lift_const_boundaryOneProdDesc_one {Y Z : SSet.{u}} (f0 f1 : Y ⟶ Z) :
    lift (const (boundary.vertex 0 1)) (𝟙 Y) ≫ boundaryOneProdDesc f0 f1 = f1 := by
  ext ⟨⟨d⟩⟩ y
  change (if ((∂Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op
      (boundary.vertex 0 1)).val 0 = 0 then f0.app (op ⦋d⦌) y else f1.app (op ⦋d⦌) y) =
    f1.app (op ⦋d⦌) y
  have hv : ((∂Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op
      (boundary.vertex 0 1)).val 0 = (1 : Fin 2) := by
    change ((boundary.vertex 0 1).val : (Δ[1] : SSet.{u}) _⦋0⦌) 0 = 1
    rw [boundary.vertex_val]; rfl
  rw [hv]; simp

private lemma boundaryTwo_exists_missing {d : ℕ}
    {a : (Δ[2] : SSet.{u}) _⦋d⦌}
    (ha : a ∈ (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋d⦌)) :
    ∃ k : Fin 3, ∀ i, a i ≠ k := by
  have hns : ¬ Function.Surjective a := by simpa [boundary] using ha
  simpa [Function.Surjective] using hns

private noncomputable def liftFinTwo {d : ℕ}
    (a : (Δ[2] : SSet.{u}) _⦋d⦌) (k : Fin 3) (hk : ∀ i, a i ≠ k) :
    (Δ[1] : SSet.{u}) _⦋d⦌ :=
  stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨
    fun i ↦ (Fin.exists_succAbove_eq (hk i)).choose,
    fun i j hij ↦ (Fin.succAbove_le_succAbove_iff (p := k)).1 (by
      rw [(Fin.exists_succAbove_eq (hk i)).choose_spec,
        (Fin.exists_succAbove_eq (hk j)).choose_spec]
      exact (stdSimplex.objEquiv a).toOrderHom.monotone hij)⟩)

private lemma map_δ_liftFinTwo {d : ℕ}
    (a : (Δ[2] : SSet.{u}) _⦋d⦌) (k : Fin 3) (hk : ∀ i, a i ≠ k) :
    (stdSimplex.δ k).app (op ⦋d⦌) (liftFinTwo a k hk) = a := by
  refine stdSimplex.ext _ _ fun i ↦ ?_
  exact (Fin.exists_succAbove_eq (hk i)).choose_spec

private lemma boundaryTwoProd_agree {Y Z : SSet.{u}}
    (f0 f1 f2 : (Δ[1] : SSet.{u}) ⊗ Y ⟶ Z)
    (hv0 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Y) ≫ f1 =
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Y) ≫ f2)
    (hv1 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Y) ≫ f0 =
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Y) ≫ f2)
    (hv2 : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Y) ≫ f0 =
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Y) ≫ f1)
    (k₁ k₂ : Fin 3) {d : ℕ}
    (a₁ a₂ : (Δ[1] : SSet.{u}) _⦋d⦌) (y : Y _⦋d⦌)
    (heq : (stdSimplex.δ k₁).app (op ⦋d⦌) a₁ = (stdSimplex.δ k₂).app (op ⦋d⦌) a₂) :
    ((![f0, f1, f2] k₁).app (op ⦋d⦌)) (a₁, y) = ((![f0, f1, f2] k₂).app (op ⦋d⦌)) (a₂, y) := by
  by_cases hk : k₁ = k₂
  · subst hk
    have ha : a₁ = a₂ := by
      refine stdSimplex.ext _ _ fun i ↦ ?_
      exact Fin.succAbove_right_injective (congrArg (fun u : (Δ[2] : SSet.{u}) _⦋d⦌ ↦ u i) heq)
    subst ha; rfl
  · have hconst_eq : ∀ (p q : Fin 2) (h1 : ∀ i, a₁ i = p) (h2 : ∀ i, a₂ i = q)
        (he : lift (const (stdSimplex.obj₀Equiv.symm p)) (𝟙 Y) ≫ ![f0, f1, f2] k₁ =
          lift (const (stdSimplex.obj₀Equiv.symm q)) (𝟙 Y) ≫ ![f0, f1, f2] k₂),
        (![f0, f1, f2] k₁).app (op ⦋d⦌) (a₁, y) = (![f0, f1, f2] k₂).app (op ⦋d⦌) (a₂, y) := by
      intro p q h1 h2 he
      have ha1 : a₁ = (const (X := Y) (stdSimplex.obj₀Equiv.symm p)).app (op ⦋d⦌) y :=
        stdSimplex.ext _ _ h1
      have ha2 : a₂ = (const (X := Y) (stdSimplex.obj₀Equiv.symm q)).app (op ⦋d⦌) y :=
        stdSimplex.ext _ _ h2
      rw [ha1, ha2]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app he (op ⦋d⦌)) y
    fin_cases k₁ <;> fin_cases k₂
    · exact absurd rfl hk
    · refine hconst_eq 1 1 ?_ ?_ hv2
      · intro i; have h := congrArg (fun u : (Δ[2] : SSet.{u}) _⦋d⦌ ↦ u i) heq
        change (0 : Fin 3).succAbove (a₁ i) = (1 : Fin 3).succAbove (a₂ i) at h
        revert h; generalize a₁ i = x; generalize a₂ i = z; fin_cases x <;> fin_cases z <;> decide
      · intro i; have h := congrArg (fun u : (Δ[2] : SSet.{u}) _⦋d⦌ ↦ u i) heq
        change (0 : Fin 3).succAbove (a₁ i) = (1 : Fin 3).succAbove (a₂ i) at h
        revert h; generalize a₁ i = x; generalize a₂ i = z; fin_cases x <;> fin_cases z <;> decide
    · refine hconst_eq 0 1 ?_ ?_ hv1
      · intro i; have h := congrArg (fun u : (Δ[2] : SSet.{u}) _⦋d⦌ ↦ u i) heq
        change (0 : Fin 3).succAbove (a₁ i) = (2 : Fin 3).succAbove (a₂ i) at h
        revert h; generalize a₁ i = x; generalize a₂ i = z; fin_cases x <;> fin_cases z <;> decide
      · intro i; have h := congrArg (fun u : (Δ[2] : SSet.{u}) _⦋d⦌ ↦ u i) heq
        change (0 : Fin 3).succAbove (a₁ i) = (2 : Fin 3).succAbove (a₂ i) at h
        revert h; generalize a₁ i = x; generalize a₂ i = z; fin_cases x <;> fin_cases z <;> decide
    · refine hconst_eq 1 1 ?_ ?_ hv2.symm
      · intro i; have h := congrArg (fun u : (Δ[2] : SSet.{u}) _⦋d⦌ ↦ u i) heq
        change (1 : Fin 3).succAbove (a₁ i) = (0 : Fin 3).succAbove (a₂ i) at h
        revert h; generalize a₁ i = x; generalize a₂ i = z; fin_cases x <;> fin_cases z <;> decide
      · intro i; have h := congrArg (fun u : (Δ[2] : SSet.{u}) _⦋d⦌ ↦ u i) heq
        change (1 : Fin 3).succAbove (a₁ i) = (0 : Fin 3).succAbove (a₂ i) at h
        revert h; generalize a₁ i = x; generalize a₂ i = z; fin_cases x <;> fin_cases z <;> decide
    · exact absurd rfl hk
    · refine hconst_eq 0 0 ?_ ?_ hv0
      · intro i; have h := congrArg (fun u : (Δ[2] : SSet.{u}) _⦋d⦌ ↦ u i) heq
        change (1 : Fin 3).succAbove (a₁ i) = (2 : Fin 3).succAbove (a₂ i) at h
        revert h; generalize a₁ i = x; generalize a₂ i = z; fin_cases x <;> fin_cases z <;> decide
      · intro i; have h := congrArg (fun u : (Δ[2] : SSet.{u}) _⦋d⦌ ↦ u i) heq
        change (1 : Fin 3).succAbove (a₁ i) = (2 : Fin 3).succAbove (a₂ i) at h
        revert h; generalize a₁ i = x; generalize a₂ i = z; fin_cases x <;> fin_cases z <;> decide
    · refine hconst_eq 1 0 ?_ ?_ hv1.symm
      · intro i; have h := congrArg (fun u : (Δ[2] : SSet.{u}) _⦋d⦌ ↦ u i) heq
        change (2 : Fin 3).succAbove (a₁ i) = (0 : Fin 3).succAbove (a₂ i) at h
        revert h; generalize a₁ i = x; generalize a₂ i = z; fin_cases x <;> fin_cases z <;> decide
      · intro i; have h := congrArg (fun u : (Δ[2] : SSet.{u}) _⦋d⦌ ↦ u i) heq
        change (2 : Fin 3).succAbove (a₁ i) = (0 : Fin 3).succAbove (a₂ i) at h
        revert h; generalize a₁ i = x; generalize a₂ i = z; fin_cases x <;> fin_cases z <;> decide
    · refine hconst_eq 0 0 ?_ ?_ hv0.symm
      · intro i; have h := congrArg (fun u : (Δ[2] : SSet.{u}) _⦋d⦌ ↦ u i) heq
        change (2 : Fin 3).succAbove (a₁ i) = (1 : Fin 3).succAbove (a₂ i) at h
        revert h; generalize a₁ i = x; generalize a₂ i = z; fin_cases x <;> fin_cases z <;> decide
      · intro i; have h := congrArg (fun u : (Δ[2] : SSet.{u}) _⦋d⦌ ↦ u i) heq
        change (2 : Fin 3).succAbove (a₁ i) = (1 : Fin 3).succAbove (a₂ i) at h
        revert h; generalize a₁ i = x; generalize a₂ i = z; fin_cases x <;> fin_cases z <;> decide
    · exact absurd rfl hk

/-- Construct a morphism `(∂Δ[2] : SSet.{u}) ⊗ Y ⟶ Z` from three faces `f0, f1, f2 : Δ[1] ⊗ Y ⟶ Z`
(`f0` opposite vertex `0`, `f1` opposite vertex `1`, `f2` opposite vertex `2`) that agree on the
three vertices `0, 1, 2`. -/
noncomputable def boundaryTwoProdDesc {Y Z : SSet.{u}}
    (f0 f1 f2 : (Δ[1] : SSet.{u}) ⊗ Y ⟶ Z)
    (hv0 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Y) ≫ f1 =
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Y) ≫ f2)
    (hv1 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Y) ≫ f0 =
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Y) ≫ f2)
    (hv2 : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Y) ≫ f0 =
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Y) ≫ f1) :
    (∂Δ[2] : SSet.{u}) ⊗ Y ⟶ Z where
  app := fun ⟨⟨d⟩⟩ ↦ TypeCat.ofHom fun ⟨⟨a, ha⟩, y⟩ ↦
    let hex := boundaryTwo_exists_missing ha
    (![f0, f1, f2] hex.choose).app (op ⦋d⦌) (liftFinTwo a hex.choose hex.choose_spec, y)
  naturality := fun {m n} φ ↦ by
    rcases m with ⟨⟨d⟩⟩; rcases n with ⟨⟨e⟩⟩
    ext ⟨⟨a, ha⟩, y⟩
    let hex1 := boundaryTwo_exists_missing ((∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).map φ ha)
    let hex2 := boundaryTwo_exists_missing ha
    let a' : (Δ[1] : SSet.{u}) _⦋d⦌ := liftFinTwo a hex2.choose hex2.choose_spec
    have hmap : (stdSimplex.δ hex2.choose).app (op ⦋e⦌) ((Δ[1] : SSet.{u}).map φ a') =
        (Δ[2] : SSet.{u}).map φ a := by
      have h1 := ConcreteCategory.congr_hom ((stdSimplex.δ hex2.choose).naturality φ) a'
      exact h1.trans (congrArg ((Δ[2] : SSet.{u}).map φ)
        (map_δ_liftFinTwo a hex2.choose hex2.choose_spec))
    change (![f0, f1, f2] hex1.choose).app (op ⦋e⦌)
        (liftFinTwo ((Δ[2] : SSet.{u}).map φ a) hex1.choose hex1.choose_spec, Y.map φ y) =
      Z.map φ ((![f0, f1, f2] hex2.choose).app (op ⦋d⦌) (a', y))
    have h1 := boundaryTwoProd_agree f0 f1 f2 hv0 hv1 hv2 hex1.choose hex2.choose
      (liftFinTwo ((Δ[2] : SSet.{u}).map φ a) hex1.choose hex1.choose_spec)
      ((Δ[1] : SSet.{u}).map φ a') (Y.map φ y)
      ((map_δ_liftFinTwo _ _ _).trans hmap.symm)
    rw [h1]
    let f : (Δ[1] : SSet.{u}) ⊗ Y ⟶ Z := ![f0, f1, f2] hex2.choose
    let p : ((Δ[1] : SSet.{u}) ⊗ Y).obj (op ⦋d⦌) := (a', y)
    exact ConcreteCategory.congr_hom (f.naturality φ) p

lemma boundary_ι_whiskerRight_boundaryTwoProdDesc {Y Z : SSet.{u}}
    (f0 f1 f2 : (Δ[1] : SSet.{u}) ⊗ Y ⟶ Z)
    (hv0 hv1 hv2) (k : Fin 3) :
    (boundary.ι k ▷ Y) ≫ boundaryTwoProdDesc f0 f1 f2 hv0 hv1 hv2 = ![f0, f1, f2] k := by
  ext ⟨⟨d⟩⟩ ⟨a, y⟩
  let hex := boundaryTwo_exists_missing ((boundary.ι k).app (op ⦋d⦌) a).2
  have heq : (stdSimplex.δ hex.choose).app (op ⦋d⦌)
      (liftFinTwo ((boundary.ι k).app (op ⦋d⦌) a).1 hex.choose hex.choose_spec) =
      (stdSimplex.δ k).app (op ⦋d⦌) a :=
    (map_δ_liftFinTwo _ _ _).trans rfl
  exact boundaryTwoProd_agree f0 f1 f2 hv0 hv1 hv2 hex.choose k _ a y heq

lemma boundaryTwo_prod_hom_ext {Y Z : SSet.{u}} {f g : (∂Δ[2] : SSet.{u}) ⊗ Y ⟶ Z}
    (h : ∀ k : Fin 3, (boundary.ι k ▷ Y) ≫ f = (boundary.ι k ▷ Y) ≫ g) : f = g := by
  ext ⟨⟨d⟩⟩ ⟨⟨a, ha⟩, y⟩
  obtain ⟨k, hk⟩ := boundaryTwo_exists_missing ha
  let a' : (Δ[1] : SSet.{u}) _⦋d⦌ := liftFinTwo a k hk
  have ha' : (boundary.ι k).app (op ⦋d⦌) a' = ⟨a, ha⟩ := Subtype.ext (map_δ_liftFinTwo a k hk)
  let p : ((Δ[1] : SSet.{u}) ⊗ Y).obj (op ⦋d⦌) := (a', y)
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app (h k) (op ⦋d⦌)) p
  change f.app (op ⦋d⦌) ((boundary.ι k).app (op ⦋d⦌) a', y) =
      g.app (op ⦋d⦌) ((boundary.ι k).app (op ⦋d⦌) a', y) at he
  rwa [ha'] at he

end SkeletalLifting

/-! ### 2. Cone-join isomorphism and pullback-slice helpers -/

section ConeHelpers

variable {B C : SSet.{u}}

lemma nerveMap_uliftOrderHom_comp_isoNerve_inv {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    nerveMap (uliftOrderHom.{u} φ).monotone.functor ≫ (stdSimplex.isoNerve n).inv =
      (stdSimplex.isoNerve m).inv ≫ stdSimplex.map φ := by
  ext ⟨⟨k⟩⟩ s
  rfl

private lemma stdSimplex_map_comp_isoNerve_hom {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    stdSimplex.map φ ≫ (stdSimplex.isoNerve.{u} n).hom =
      (stdSimplex.isoNerve.{u} m).hom ≫ nerveMap (uliftOrderHom.{u} φ).monotone.functor := by
  rw [← cancel_mono (stdSimplex.isoNerve n).inv, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Category.assoc, nerveMap_uliftOrderHom_comp_isoNerve_inv, Iso.hom_inv_id_assoc]

/-- The cone isomorphism `join Δ[n] Δ[0] ≅ nerve (ULift (Fin (n + 2)))`. -/
noncomputable def coneToJoin (n : ℕ) :
    join (Δ[n] : SSet.{u}) Δ[0] ≅ nerve (ULift.{u} (Fin (n + 2))) :=
  join.stdSimplexIso n 0 ≪≫ stdSimplex.isoNerve (n + 1)

/-- Monotone extension `⦋d⦌ ⟶ ⦋n⦌` to `⦋d + 1⦌ ⟶ ⦋n + 1⦌` fixing the cone vertex `last`. -/
@[expose] def extendLast {d n : ℕ} (φ : ⦋d⦌ ⟶ ⦋n⦌) : ⦋d + 1⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.Hom.mk ⟨
    fun x ↦ Fin.lastCases (Fin.last (n + 1)) (fun j ↦ (φ.toOrderHom j).castSucc) x,
    fun a b hab ↦ by
      revert hab
      refine Fin.lastCases ?_ (fun ia ↦ ?_) a
      · intro hab
        have hb : b = Fin.last (d + 1) := le_antisymm (Fin.le_last _) hab
        subst hb; simp
      · refine Fin.lastCases ?_ (fun ib ↦ ?_) b
        · intro _; simp only [Fin.lastCases_last, Fin.lastCases_castSucc]; exact Fin.le_last _
        · intro hab; simp only [Fin.lastCases_castSucc]
          exact Fin.castSucc_le_castSucc_iff.mpr
            (φ.toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.mp hab))⟩

@[simp] lemma extendLast_last {d n : ℕ} (φ : ⦋d⦌ ⟶ ⦋n⦌) :
    (extendLast φ).toOrderHom (Fin.last (d + 1)) = Fin.last (n + 1) :=
  @Fin.lastCases_last (d + 1) (fun _ ↦ Fin (n + 2)) _ _

@[simp] lemma extendLast_castSucc {d n : ℕ} (φ : ⦋d⦌ ⟶ ⦋n⦌) (j : Fin (d + 1)) :
    (extendLast φ).toOrderHom j.castSucc = (φ.toOrderHom j).castSucc :=
  @Fin.lastCases_castSucc (d + 1) (fun _ ↦ Fin (n + 2)) _ _ j

lemma eq_of_app_zero_to_nerve_preorder {P : Type u} [Preorder P] {X : SSet.{u}}
    {f g : X ⟶ nerve P}
    (h : ∀ x : X _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : f = g := by
  refine NatTrans.ext (funext fun ⟨m⟩ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  induction m using SimplexCategory.rec with | _ d =>
  refine ComposableArrows.ext (C := P) (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  let ci : ⦋0⦌ ⟶ ⦋d⦌ := SimplexCategory.const ⦋0⦌ ⦋d⦌ i
  have hf := ConcreteCategory.congr_hom (f.naturality ci.op) x
  have hg := ConcreteCategory.congr_hom (g.naturality ci.op) x
  have h1 : (f.app (op ⦋d⦌) x).obj i = (f.app (op ⦋0⦌) (X.map ci.op x)).obj 0 :=
    (Functor.congr_obj hf 0).symm
  have h2 : (g.app (op ⦋d⦌) x).obj i = (g.app (op ⦋0⦌) (X.map ci.op x)).obj 0 :=
    (Functor.congr_obj hg 0).symm
  rw [h1, h2, h (X.map ci.op x)]

private lemma join_inl_comp_stdSimplexIso_hom (n : ℕ) :
    join.inl (Δ[n] : SSet.{u}) Δ[0] ≫ (join.stdSimplexIso n 0).hom =
      stdSimplex.map (SimplexCategory.δ (Fin.last (n + 1))) := by
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun i ↦ ?_
  refine (join.yonedaEquiv_inl_comp_stdSimplexIso_hom (n := n) (m := 0) i).trans ?_
  rw [yonedaEquiv_map, stdSimplex.objEquiv_symm_apply]
  exact Fin.ext (by simp [SimplexCategory.δ, Fin.succAbove_last])

private lemma join_inr_comp_stdSimplexIso_hom (n : ℕ) :
    join.inr (Δ[n] : SSet.{u}) Δ[0] ≫ (join.stdSimplexIso n 0).hom =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))) := by
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun i ↦ ?_
  refine (join.yonedaEquiv_inr_comp_stdSimplexIso_hom (n := n) (m := 0) i).trans ?_
  rw [yonedaEquiv_map, stdSimplex.objEquiv_symm_apply]
  fin_cases i
  exact Fin.ext (by simp [Fin.last])

lemma join_inl_comp_coneToJoin_hom (n : ℕ) :
    join.inl (Δ[n] : SSet.{u}) Δ[0] ≫ (coneToJoin n).hom =
      (stdSimplex.isoNerve n).hom ≫
        nerveMap (uliftOrderHom.{u} (SimplexCategory.δ (Fin.last (n + 1)))).monotone.functor := by
  dsimp only [coneToJoin, Iso.trans_hom]
  rw [← Category.assoc, join_inl_comp_stdSimplexIso_hom, stdSimplex_map_comp_isoNerve_hom]

lemma join_inr_comp_coneToJoin_hom (n : ℕ) :
    join.inr (Δ[n] : SSet.{u}) Δ[0] ≫ (coneToJoin n).hom =
      (stdSimplex.isoNerve 0).hom ≫
        nerveMap (uliftOrderHom.{u}
          (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1)))).monotone.functor := by
  dsimp only [coneToJoin, Iso.trans_hom]
  rw [← Category.assoc, join_inr_comp_stdSimplexIso_hom, stdSimplex_map_comp_isoNerve_hom]

lemma join_map_comp_coneToJoin_hom {d n : ℕ} (φ : ⦋d⦌ ⟶ ⦋n⦌) :
    join.map (stdSimplex.map φ) (𝟙 Δ[0]) ≫ (coneToJoin n).hom =
      (coneToJoin d).hom ≫ nerveMap (uliftOrderHom.{u} (extendLast φ)).monotone.functor := by
  dsimp only [coneToJoin, Iso.trans_hom]
  rw [Category.assoc, ← stdSimplex_map_comp_isoNerve_hom, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [← cancel_epi (join.stdSimplexIso d 0).inv, ← Category.assoc, Iso.inv_hom_id_assoc]
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun j ↦ ?_
  have heval : ∀ (f : (Δ[d + 1] : SSet.{u}) ⟶ Δ[n + 1]),
      yonedaEquiv f j = yonedaEquiv
        (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ j) ≫ f) 0 := by
    intro f
    have hnat := ConcreteCategory.congr_hom
      (f.naturality (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ j).op)
      (yonedaEquiv (𝟙 (Δ[d + 1] : SSet.{u})))
    have hv := congrArg (fun s : (Δ[n + 1] : SSet.{u}) _⦋0⦌ ↦ s 0) hnat.symm
    exact hv
  rw [heval, heval]
  refine Fin.lastCases ?_ (fun j0 ↦ ?_) j
  · have hstep : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ (Fin.last (d + 1))) ≫
        (join.stdSimplexIso.{u} d 0).inv = join.inr (Δ[d] : SSet.{u}) Δ[0] := by
      rw [← join_inr_comp_stdSimplexIso_hom d, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hcomp : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ (Fin.last (d + 1))) ≫
        ((join.stdSimplexIso.{u} d 0).inv ≫ join.map (stdSimplex.map φ) (𝟙 Δ[0])) ≫
        (join.stdSimplexIso n 0).hom =
        stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))) := by
      simp only [Category.assoc]
      rw [← Category.assoc _ (join.stdSimplexIso.{u} d 0).inv, hstep, join.inr_map_assoc,
        Category.id_comp, join_inr_comp_stdSimplexIso_hom n]
    rw [hcomp]
    have hrhs : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ (Fin.last (d + 1))) ≫
        stdSimplex.map (extendLast φ) =
        stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))) := by
      rw [← stdSimplex.map_comp]
      congr 1; ext i; fin_cases i; exact congrArg Fin.val (extendLast_last φ)
    rw [hrhs]
  · have hfac : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ j0.castSucc) =
        stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ j0) ≫
          stdSimplex.map (SimplexCategory.δ (Fin.last (d + 1))) := by
      rw [← stdSimplex.map_comp]
      congr 1; ext i; fin_cases i
      exact (congrArg Fin.val (congrFun Fin.succAbove_last j0)).symm
    have hstep : stdSimplex.map (SimplexCategory.δ (Fin.last (d + 1))) ≫
        (join.stdSimplexIso.{u} d 0).inv = join.inl (Δ[d] : SSet.{u}) Δ[0] := by
      rw [← join_inl_comp_stdSimplexIso_hom d, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hcomp : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ j0.castSucc) ≫
        ((join.stdSimplexIso.{u} d 0).inv ≫ join.map (stdSimplex.map φ) (𝟙 Δ[0])) ≫
        (join.stdSimplexIso n 0).hom =
        stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (φ.toOrderHom j0).castSucc) := by
      calc
        _ = stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ j0) ≫
              (stdSimplex.map (SimplexCategory.δ (Fin.last (d + 1))) ≫
                (join.stdSimplexIso.{u} d 0).inv) ≫
              join.map (stdSimplex.map φ) (𝟙 Δ[0]) ≫ (join.stdSimplexIso n 0).hom := by
            rw [hfac]; simp only [Category.assoc]
        _ = stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ j0) ≫
              join.inl (Δ[d] : SSet.{u}) Δ[0] ≫ join.map (stdSimplex.map φ) (𝟙 Δ[0]) ≫
              (join.stdSimplexIso n 0).hom := by
            rw [hstep]
        _ = stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ j0) ≫ stdSimplex.map φ ≫
              stdSimplex.map (SimplexCategory.δ (Fin.last (n + 1))) := by
            rw [join.inl_map_assoc, join_inl_comp_stdSimplexIso_hom n]
        _ = _ := by
            rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
            congr 1; ext i; fin_cases i
            exact congrArg Fin.val (congrFun Fin.succAbove_last (φ.toOrderHom j0))
    rw [hcomp]
    have hrhs : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ j0.castSucc) ≫
        stdSimplex.map (extendLast φ) =
        stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (φ.toOrderHom j0).castSucc) := by
      rw [← stdSimplex.map_comp]
      congr 1; ext i; fin_cases i; exact congrArg Fin.val (extendLast_castSucc φ j0)
    rw [hrhs]

/-- The pullback slice `B ×_C C_{/c}` associated to `F : B ⟶ C` and `c : C _⦋0⦌`. -/
noncomputable abbrev PullbackSlice (F : B ⟶ C) (c : C _⦋0⦌) : SSet.{u} :=
  Limits.pullback F (slice.π (const c : Δ[0] ⟶ C))

end ConeHelpers

end SSet
