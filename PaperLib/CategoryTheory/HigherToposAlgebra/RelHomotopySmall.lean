module

public import PaperLib.CategoryTheory.HigherToposAlgebra.FiberHomotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.RelativeMorphism

import PaperLib.AlgebraicTopology.Quasicategory.Limit
import PaperLib.AlgebraicTopology.Quasicategory.PointDiagram
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.PushoutProduct
import TauCeti.AlgebraicTopology.SimplicialSet.PiZero
import TauCeti.AlgebraicTopology.SimplicialSet.StdSimplex
import TauCeti.AlgebraicTopology.SimplicialSet.ULift

/-!
# Small Relative Homotopy Classes and Loop Fibers

Defines `SSet.HasSmallRelHomotopy.{u, v} X`, proves that it implies `Small.{u} (π₀ X)`, is
preserved under homotopy retracts of Kan complexes, holds for every Kan complex with a `u`-small
Kan space model, and passes to loop fibers `LSpace b b Δ[0]`.
-/

public section

universe u v

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra
  MonoidalCategory CartesianMonoidalCategory MonoidalClosed MorphismProperty

open scoped SSet.modelCategoryQuillen

namespace SSet

section SmallRelHomotopy

private lemma fiber_ι_comp {P B : SSet.{v}} (q : P ⟶ B) (x : B _⦋0⦌) :
    (fiber q x).ι ≫ q = const x := by
  rw [← range_le_fiber_iff]
  rintro _ _ ⟨z, rfl⟩
  exact z.2

private lemma stdSimplex_δ_comp_δ_eq {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 3))
    (i' : Fin (n + 2)) (j' : Fin (n + 3))
    (h : SimplexCategory.δ i ≫ SimplexCategory.δ j =
      SimplexCategory.δ i' ≫ SimplexCategory.δ j') :
    (stdSimplex.δ i ≫ stdSimplex.δ j : (Δ[n] : SSet.{v}) ⟶ Δ[n + 2]) =
      stdSimplex.δ i' ≫ stdSimplex.δ j' := by
  change SSet.stdSimplex.map (SimplexCategory.δ i) ≫ SSet.stdSimplex.map (SimplexCategory.δ j) =
    SSet.stdSimplex.map (SimplexCategory.δ i') ≫ SSet.stdSimplex.map (SimplexCategory.δ j')
  rw [← Functor.map_comp, ← Functor.map_comp, h]

/-- A simplicial set `X : SSet.{v}` has `u`-small relative homotopy classes if for every `k : ℕ`
and every boundary map `g₀ : ∂Δ[k] ⟶ X`, the quotient of maps `Δ[k] ⟶ X` extending `g₀`
modulo homotopy rel `∂Δ[k]` is `u`-small. -/
def HasSmallRelHomotopy (X : SSet.{v}) : Prop :=
  ∀ (k : ℕ) (g₀ : (∂Δ[k] : SSet.{v}) ⟶ X),
    Small.{u} (RelativeMorphism.HomotopyClass ∂Δ[k] ⊤ (g₀ ≫ (Subcomplex.topIso X).inv))

@[simp]
lemma hasSmallRelHomotopy_iff (X : SSet.{v}) :
    HasSmallRelHomotopy.{u, v} X ↔
      ∀ (k : ℕ) (g₀ : (∂Δ[k] : SSet.{v}) ⟶ X),
        Small.{u}
          (RelativeMorphism.HomotopyClass ∂Δ[k] ⊤ (g₀ ≫ (Subcomplex.topIso X).inv)) :=
  Iff.rfl

private lemma boundary_zero_isEmpty {n : SimplexCategoryᵒᵖ} (x : (∂Δ[0] : SSet.{v}).obj n) :
    False := by
  induction n using Opposite.rec with | op n
  induction n using SimplexCategory.rec with | _ m
  obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range x.1).1 x.2
  exact hj ⟨0, Fin.ext (by omega)⟩

private lemma δ_one_eq_const_zero :
    (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) =
      const (stdSimplex.obj₀Equiv.symm 0) :=
  yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)

private lemma δ_zero_eq_const_one :
    (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) =
      const (stdSimplex.obj₀Equiv.symm 1) :=
  yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)

/-- If `X` has `u`-small relative homotopy classes, then `π₀ X` is `u`-small. -/
theorem HasSmallRelHomotopy.small_π₀ {X : SSet.{v}} (h : HasSmallRelHomotopy.{u, v} X) :
    Small.{u} (π₀ X) := by
  let g₀ : (∂Δ[0] : SSet.{v}) ⟶ X :=
    { app := fun _ ↦ ↾fun x ↦ (boundary_zero_isEmpty x).elim
      naturality := fun _ _ _ ↦ by ext x; exact (boundary_zero_isEmpty x).elim }
  have := h 0 g₀
  let φ : RelativeMorphism.HomotopyClass ∂Δ[0] ⊤ (g₀ ≫ (Subcomplex.topIso X).inv) →
      π₀ X :=
    Quot.lift (fun r ↦ π₀.mk (yonedaEquiv r.map)) fun r₁ r₂ ⟨H⟩ ↦ by
      let e : (Δ[1] : SSet.{v}) ⟶ X :=
        lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ H.h
      have hδ₁ := δ_one_eq_const_zero.{v}
      have hδ₀ := δ_zero_eq_const_one.{v}
      have hsrc : X.δ 1 (yonedaEquiv e) = yonedaEquiv r₁.map := by
        apply yonedaEquiv.symm.injective
        rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        have hl : stdSimplex.δ (1 : Fin 2) ≫
            lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) = ι₀ := by
          ext : 1
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          · simp only [Category.assoc, lift_snd, Category.comp_id, ι₀]; exact hδ₁
        dsimp [e]; rw [reassoc_of% hl, H.h₀]
      have htgt : X.δ 0 (yonedaEquiv e) = yonedaEquiv r₂.map := by
        apply yonedaEquiv.symm.injective
        rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        have hl : stdSimplex.δ (0 : Fin 2) ≫
            lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) = ι₁ := by
          ext : 1
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          · simp only [Category.assoc, lift_snd, Category.comp_id, ι₁]; exact hδ₀
        dsimp [e]; rw [reassoc_of% hl, H.h₁]
      exact π₀.sound (Edge.mk (yonedaEquiv e) hsrc htgt)
  refine small_of_surjective (f := φ) fun c ↦ ?_
  obtain ⟨x, rfl⟩ := π₀.mk_surjective c
  let r : RelativeMorphism ∂Δ[0] ⊤ (g₀ ≫ (Subcomplex.topIso X).inv) :=
    ⟨yonedaEquiv.symm x, NatTrans.ext (funext fun _ ↦
      ConcreteCategory.hom_ext _ _ fun z ↦ (boundary_zero_isEmpty z).elim)⟩
  refine ⟨r.homotopyClass, ?_⟩
  change π₀.mk (yonedaEquiv (yonedaEquiv.symm x)) = π₀.mk x
  rw [Equiv.apply_symm_apply]

private lemma relHomotopy_trans_symm {X Y : SSet.{v}} [KanComplex Y]
    {A : X.Subcomplex} {φ : (A : SSet.{v}) ⟶ (⊤ : Y.Subcomplex)}
    {u v w : RelativeMorphism A ⊤ φ}
    (H₁ : RelativeMorphism.Homotopy u v) (H₂ : RelativeMorphism.Homotopy u w) :
    Nonempty (RelativeMorphism.Homotopy v w) := by
  have hpoH : IsPushout (X ◁ stdSimplex.δ (1 : Fin 2)) (X ◁ stdSimplex.δ (1 : Fin 2))
      (X ◁ horn₂₀.ι₀₁) (X ◁ horn₂₀.ι₀₂) :=
    horn₂₀.isPushout.map (MonoidalCategory.tensorLeft X)
  have hδ₁ := δ_one_eq_const_zero.{v}
  have hXδ₁ : (X ◁ stdSimplex.δ (1 : Fin 2)) = fst X Δ[0] ≫ ι₀ := by
    ext : 1 <;> simp [ι₀, hδ₁, comp_const]
  let fHorn : X ⊗ (Λ[2, 0] : SSet.{v}) ⟶ Y :=
    hpoH.desc H₁.h H₂.h (by rw [reassoc_of% hXδ₁, reassoc_of% hXδ₁, H₁.h₀, H₂.h₀])
  let U := A.unionProd (Λ[2, 0] : (Δ[2] : SSet.{v}).Subcomplex)
  have hpoU := Subcomplex.unionProd.isPushout A (Λ[2, 0] : (Δ[2] : SSet.{v}).Subcomplex)
  have hglue : (A.ι ▷ (Λ[2, 0] : SSet.{v})) ≫ fHorn =
      ((A : SSet.{v}) ◁ Λ[2, 0].ι) ≫
        (fst (A : SSet.{v}) Δ[2] ≫ φ ≫ (⊤ : Y.Subcomplex).ι) := by
    have hpoA : IsPushout ((A : SSet.{v}) ◁ stdSimplex.δ (1 : Fin 2))
        ((A : SSet.{v}) ◁ stdSimplex.δ (1 : Fin 2))
        ((A : SSet.{v}) ◁ horn₂₀.ι₀₁) ((A : SSet.{v}) ◁ horn₂₀.ι₀₂) :=
      horn₂₀.isPushout.map (MonoidalCategory.tensorLeft (A : SSet.{v}))
    apply hpoA.hom_ext
    · rw [← Category.assoc, whisker_exchange, Category.assoc, hpoH.inl_desc, H₁.rel,
        ← whiskerLeft_comp_assoc, whiskerLeft_fst_assoc]
    · rw [← Category.assoc, whisker_exchange, Category.assoc, hpoH.inr_desc, H₂.rel,
        ← whiskerLeft_comp_assoc, whiskerLeft_fst_assoc]
  let topMap : (U : SSet.{v}) ⟶ Y :=
    hpoU.desc fHorn (fst (A : SSet.{v}) Δ[2] ≫ φ ≫ (⊤ : Y.Subcomplex).ι) hglue
  have han : anodyneExtensions U.ι :=
    anodyneExtensions_unionProd_ι A Λ[2, 0] (anodyneExtensions.horn_ι (n := 2) 0)
  have hf : Fibration (stdSimplex.isTerminalObj₀.from Y) :=
    (isFibrant_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance
  have : HasLiftingProperty U.ι (stdSimplex.isTerminalObj₀.from Y) :=
    han _ ((modelCategoryQuillen.fibration_iff _).1 hf)
  let sq : CommSq topMap U.ι (stdSimplex.isTerminalObj₀.from Y)
      (stdSimplex.isTerminalObj₀.from (X ⊗ Δ[2])) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  let K : X ⊗ Δ[2] ⟶ Y := sq.lift
  let L : X ⊗ Δ[1] ⟶ Y := (X ◁ stdSimplex.δ (0 : Fin 3)) ≫ K
  refine ⟨⟨L, ?_, ?_, ?_⟩⟩
  · have hl : ι₀ ≫ (X ◁ stdSimplex.δ (0 : Fin 3)) =
        ι₁ ≫ (X ◁ horn₂₀.ι₀₁) ≫
          Subcomplex.unionProd.ι₁ A Λ[2, 0] ≫ U.ι := by
      rw [Subcomplex.unionProd.ι₁_ι, ← whiskerLeft_comp, horn.ι_ι]
      ext : 1
      · simp [ι₀, ι₁]
      · simp only [ι₀, ι₁, Category.assoc, lift_snd_assoc, whiskerLeft_snd, const_comp]
        congr 1
    dsimp [L]
    rw [reassoc_of% hl, sq.fac_left, hpoU.inl_desc, hpoH.inl_desc, H₁.h₁]
  · have hl : ι₁ ≫ (X ◁ stdSimplex.δ (0 : Fin 3)) =
        ι₁ ≫ (X ◁ horn₂₀.ι₀₂) ≫
          Subcomplex.unionProd.ι₁ A Λ[2, 0] ≫ U.ι := by
      rw [Subcomplex.unionProd.ι₁_ι, ← whiskerLeft_comp, horn.ι_ι]
      ext : 1
      · simp [ι₁]
      · simp only [ι₁, Category.assoc, lift_snd_assoc, whiskerLeft_snd, const_comp]; congr 1
    dsimp [L]
    rw [reassoc_of% hl, sq.fac_left, hpoU.inl_desc, hpoH.inr_desc, H₂.h₁]
  · have hl : (A.ι ▷ Δ[1]) ≫ (X ◁ stdSimplex.δ (0 : Fin 3)) =
        ((A : SSet.{v}) ◁ stdSimplex.δ (0 : Fin 3)) ≫
          Subcomplex.unionProd.ι₂ A Λ[2, 0] ≫ U.ι := by
      rw [Subcomplex.unionProd.ι₂_ι, whisker_exchange]
    dsimp [L]
    rw [reassoc_of% hl, sq.fac_left, hpoU.inr_desc, whiskerLeft_fst_assoc]

/-- In a Kan complex, equal relative homotopy classes are witnessed by a single relative
homotopy. -/
theorem exists_relHomotopy_of_homotopyClass_eq {X Y : SSet.{v}} [KanComplex Y]
    {A : X.Subcomplex} {φ : (A : SSet.{v}) ⟶ (⊤ : Y.Subcomplex)}
    {u v : RelativeMorphism A ⊤ φ} (h : u.homotopyClass = v.homotopyClass) :
    Nonempty (RelativeMorphism.Homotopy u v) := by
  have heqv : Equivalence (fun a b : RelativeMorphism A ⊤ φ ↦
      Nonempty (RelativeMorphism.Homotopy a b)) :=
    { refl := fun a ↦ ⟨RelativeMorphism.Homotopy.refl a⟩
      symm := fun ⟨H⟩ ↦ relHomotopy_trans_symm H (RelativeMorphism.Homotopy.refl _)
      trans := fun ⟨H₁⟩ ⟨H₂⟩ ↦ by
        obtain ⟨H₁'⟩ := relHomotopy_trans_symm H₁ (RelativeMorphism.Homotopy.refl _)
        exact relHomotopy_trans_symm H₁' H₂ }
  have h' := Quot.eq.1 h
  clear h
  induction h' with
  | rel _ _ hr => exact hr
  | refl _ => exact heqv.refl _
  | symm _ _ _ ih => exact heqv.symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact heqv.trans ih₁ ih₂

/-- The face `δ 1 : Δ[0] ⟶ Δ[1]` lands in `∂Δ[1]`. -/
lemma range_δ_one_le_boundaryOne :
    Subcomplex.range (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) ≤ ∂Δ[1] := by
  rintro ⟨n⟩ _ ⟨x, rfl⟩
  induction n using SimplexCategory.rec with | _ m
  rw [mem_boundary_iff_notMem_range]
  refine ⟨1, ?_⟩
  rintro ⟨t, ht⟩
  have hxt : x t = 0 := Fin.ext (by omega)
  have hval : ((stdSimplex.δ (1 : Fin 2)).app (op ⦋m⦌) x) t = 0 := by
    change (SimplexCategory.δ (1 : Fin 2)).toOrderHom (x t) = 0
    rw [hxt]; rfl
  rw [hval] at ht; exact absurd ht (by decide)

/-- The face `δ 0 : Δ[0] ⟶ Δ[1]` lands in `∂Δ[1]`. -/
lemma range_δ_zero_le_boundaryOne :
    Subcomplex.range (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) ≤ ∂Δ[1] := by
  rintro ⟨n⟩ _ ⟨x, rfl⟩
  induction n using SimplexCategory.rec with | _ m
  rw [mem_boundary_iff_notMem_range]
  refine ⟨0, ?_⟩
  rintro ⟨t, ht⟩
  have hxt : x t = 0 := Fin.ext (by omega)
  have hval : ((stdSimplex.δ (0 : Fin 2)).app (op ⦋m⦌) x) t = 1 := by
    change (SimplexCategory.δ (0 : Fin 2)).toOrderHom (x t) = 1
    rw [hxt]; rfl
  rw [hval] at ht; exact absurd ht (by decide)

private def boundaryOneI₀ : (Δ[0] : SSet.{v}) ⟶ (∂Δ[1] : SSet.{v}) :=
  Subcomplex.lift (stdSimplex.δ (1 : Fin 2)) range_δ_one_le_boundaryOne

private def boundaryOneI₁ : (Δ[0] : SSet.{v}) ⟶ (∂Δ[1] : SSet.{v}) :=
  Subcomplex.lift (stdSimplex.δ (0 : Fin 2)) range_δ_zero_le_boundaryOne

private lemma isPushout_whiskerLeft {W X Y Z : SSet.{v}} (T : SSet.{v})
    {f : W ⟶ X} {g : W ⟶ Y} {inl : X ⟶ Z} {inr : Y ⟶ Z} (h : IsPushout f g inl inr) :
    IsPushout (T ◁ f) (T ◁ g) (T ◁ inl) (T ◁ inr) :=
  h.map (MonoidalCategory.tensorLeft T)

private lemma isPushout_whiskerRight {W X Y Z : SSet.{v}} (T : SSet.{v})
    {f : W ⟶ X} {g : W ⟶ Y} {inl : X ⟶ Z} {inr : Y ⟶ Z} (h : IsPushout f g inl inr) :
    IsPushout (f ▷ T) (g ▷ T) (inl ▷ T) (inr ▷ T) :=
  h.map (MonoidalCategory.tensorRight T)

private lemma boundaryOne_isPushout :
    IsPushout (initial.to (Δ[0] : SSet.{v})) (initial.to (Δ[0] : SSet.{v}))
      boundaryOneI₀.{v} boundaryOneI₁.{v} := by
  have hconst_bd : ∀ {m : ℕ} (x : (∂Δ[1] : SSet.{v}) _⦋m⦌) (t : Fin (m + 1)),
      x.1 t = x.1 0 := by
    intro m x t
    obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range x.1).1 x.2
    fin_cases j
    · rw [Fin.eq_one_of_ne_zero _ (fun h ↦ hj ⟨t, h⟩),
        Fin.eq_one_of_ne_zero _ (fun h ↦ hj ⟨0, h⟩)]
    · have hzero : ∀ v : Fin 2, v ≠ 1 → v = 0 := by decide
      rw [hzero (x.1 t) (fun h ↦ hj ⟨t, h⟩), hzero (x.1 0) (fun h ↦ hj ⟨0, h⟩)]
  let descFn (s : PushoutCocone (initial.to (Δ[0] : SSet.{v})) (initial.to (Δ[0] : SSet.{v})))
      (m : ℕ) (x : (∂Δ[1] : SSet.{v}) _⦋m⦌) : s.pt _⦋m⦌ :=
    if x.1 0 = 0 then s.inl.app (op ⦋m⦌) ((Δ[0] : SSet.{v}).map
      (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm 0))
    else s.inr.app (op ⦋m⦌) ((Δ[0] : SSet.{v}).map
      (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm 0))
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk (initialIsInitial.hom_ext _ _)
    (fun s ↦ ({
      app := fun n ↦ by
        induction n using Opposite.rec with | op n
        induction n using SimplexCategory.rec with | _ m
        exact ↾(descFn s m)
      naturality := fun n m φ ↦ by
        induction n using Opposite.rec with | op n
        induction m using Opposite.rec with | op m
        induction n using SimplexCategory.rec with | _ a
        induction m using SimplexCategory.rec with | _ b
        ext x
        have hval : ((∂Δ[1] : SSet.{v}).map φ x).1 0 = x.1 0 :=
          hconst_bd x (φ.unop.toOrderHom 0)
        change descFn s b ((∂Δ[1] : SSet.{v}).map φ x) = s.pt.map φ (descFn s a x)
        dsimp only [descFn]
        rw [hval]
        have hΔ0 : (Δ[0] : SSet.{v}).map (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0).op
            (stdSimplex.obj₀Equiv.symm 0) = (Δ[0] : SSet.{v}).map φ
            ((Δ[0] : SSet.{v}).map (SimplexCategory.const ⦋a⦌ ⦋0⦌ 0).op
              (stdSimplex.obj₀Equiv.symm 0)) :=
          stdSimplex.ext _ _ fun t ↦ Fin.ext (by omega)
        split_ifs
        · rw [hΔ0]; exact ConcreteCategory.congr_hom (s.inl.naturality φ) _
        · rw [hΔ0]; exact ConcreteCategory.congr_hom (s.inr.naturality φ) _ } :
      (∂Δ[1] : SSet.{v}) ⟶ s.pt))
    (fun s ↦ by
      ext ⟨n⟩ x
      induction n using SimplexCategory.rec with | _ m
      change descFn s m (boundaryOneI₀.app (op ⦋m⦌) x) = s.inl.app (op ⦋m⦌) x
      dsimp only [descFn]
      have h0 : (boundaryOneI₀.{v}.app (op ⦋m⦌) x).1 0 = 0 := by
        change (SimplexCategory.δ (1 : Fin 2)).toOrderHom (x 0) = 0
        have hx0 : x 0 = 0 := Fin.ext (by omega)
        rw [hx0]; rfl
      split_ifs with h'
      · congr 1; exact stdSimplex.ext _ _ fun t ↦ Fin.ext (by omega)
      · exact absurd h0 h')
    (fun s ↦ by
      ext ⟨n⟩ x
      induction n using SimplexCategory.rec with | _ m
      change descFn s m (boundaryOneI₁.app (op ⦋m⦌) x) = s.inr.app (op ⦋m⦌) x
      dsimp only [descFn]
      have h0 : (boundaryOneI₁.{v}.app (op ⦋m⦌) x).1 0 = 1 := by
        change (SimplexCategory.δ (0 : Fin 2)).toOrderHom (x 0) = 1
        have hx0 : x 0 = 0 := Fin.ext (by omega)
        rw [hx0]; rfl
      split_ifs with h'
      · exact absurd (h0.symm.trans h') (by decide)
      · congr 1; exact stdSimplex.ext _ _ fun t ↦ Fin.ext (by omega))
    (fun s f hf₀ hf₁ ↦ by
      apply NatTrans.ext; funext n
      induction n using Opposite.rec with | op n
      induction n using SimplexCategory.rec with | _ m
      ext x
      let z₀ : (Δ[0] : SSet.{v}) _⦋m⦌ :=
        (Δ[0] : SSet.{v}).map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op
          (stdSimplex.obj₀Equiv.symm 0)
      change f.app (op ⦋m⦌) x = descFn s m x
      dsimp only [descFn]
      split_ifs with h0
      · have hx : x = boundaryOneI₀.app (op ⦋m⦌) z₀ :=
          Subtype.ext (stdSimplex.ext _ _ fun t ↦ by
            rw [hconst_bd x t, h0]
            change (0 : Fin 2) = (SimplexCategory.δ (1 : Fin 2)).toOrderHom (z₀ t)
            have hzt : z₀ t = 0 := Fin.ext (by omega)
            rw [hzt]; rfl)
        rw [hx]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hf₀ (op ⦋m⦌)) z₀
      · have hx : x = boundaryOneI₁.app (op ⦋m⦌) z₀ :=
          Subtype.ext (stdSimplex.ext _ _ fun t ↦ by
            rw [hconst_bd x t, Fin.eq_one_of_ne_zero _ h0]
            change (1 : Fin 2) = (SimplexCategory.δ (0 : Fin 2)).toOrderHom (z₀ t)
            have hzt : z₀ t = 0 := Fin.ext (by omega)
            rw [hzt]; rfl)
        rw [hx]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hf₁ (op ⦋m⦌)) z₀))

/-- Box-lifting criterion for relative homotopies along a Kan fibration equipped with a fiberwise
homotopy from an endomorphism `ψ` to `𝟙 X`. -/
theorem boxLift_relHomotopy {X B : SSet.{v}} (p : X ⟶ B) [Fibration p] (k : ℕ)
    (g : (Δ[k] : SSet.{v}) ⟶ B) (H_B : B ⊗ Δ[1] ⟶ B) (hHB₁ : ι₁ ≫ H_B = 𝟙 B)
    (ψ : X ⟶ X) (H : X ⊗ Δ[1] ⟶ X) (hH₀ : ι₀ ≫ H = ψ) (hH₁ : ι₁ ≫ H = 𝟙 X)
    (hHp : H ≫ p = (p ▷ Δ[1]) ≫ H_B)
    {u v : (Δ[k] : SSet.{v}) ⟶ X} (huv : ∂Δ[k].ι ≫ u = ∂Δ[k].ι ≫ v)
    (hup : u ≫ p = g) (hvp : v ≫ p = g)
    (K : (Δ[k] : SSet.{v}) ⊗ Δ[1] ⟶ X)
    (hK₀ : ι₀ ≫ K = u ≫ ψ) (hK₁ : ι₁ ≫ K = v ≫ ψ)
    (hKrel : (∂Δ[k].ι ▷ Δ[1]) ≫ K =
      fst (∂Δ[k] : SSet.{v}) Δ[1] ≫ ∂Δ[k].ι ≫ u ≫ ψ)
    (hKp : K ≫ p = fst Δ[k] Δ[1] ≫ g ≫ ι₀ ≫ H_B) :
    ∃ L : (Δ[k] : SSet.{v}) ⊗ Δ[1] ⟶ X,
      ι₀ ≫ L = u ∧ ι₁ ≫ L = v ∧
      (∂Δ[k].ι ▷ Δ[1]) ≫ L = fst (∂Δ[k] : SSet.{v}) Δ[1] ≫ ∂Δ[k].ι ≫ u ∧
      L ≫ p = fst Δ[k] Δ[1] ≫ g := by
  let A_bd : ((Δ[k] : SSet.{v}) ⊗ Δ[1]).Subcomplex := ∂Δ[k].unionProd ∂Δ[1]
  let U : (((Δ[k] : SSet.{v}) ⊗ Δ[1]) ⊗ Δ[1]).Subcomplex := A_bd.unionProd Λ[1, 0]
  have hpoU := Subcomplex.unionProd.isPushout A_bd (Λ[1, 0] : (Δ[1] : SSet.{v}).Subcomplex)
  have hpoA := isPushout_whiskerRight (Δ[1] : SSet.{v})
    (Subcomplex.unionProd.isPushout ∂Δ[k] ∂Δ[1])
  have hpoB1 := isPushout_whiskerRight (Δ[1] : SSet.{v})
    (isPushout_whiskerLeft (Δ[k] : SSet.{v}) boundaryOne_isPushout.{v})
  have hpoB1_bd := isPushout_whiskerRight (Δ[1] : SSet.{v})
    (isPushout_whiskerLeft (∂Δ[k] : SSet.{v}) boundaryOne_isPushout.{v})
  have hhom_empty : ∀ (Z W : SSet.{v})
      (f₁ f₂ : (Z ⊗ ⊥_ SSet.{v}) ⊗ Δ[1] ⟶ W), f₁ = f₂ := by
    intro Z W f₁ f₂
    have hempty : ∀ n, IsEmpty ((⊥_ SSet.{v}).obj n) := fun n ↦
      ⟨fun z ↦ boundary_zero_isEmpty ((initial.to (∂Δ[0] : SSet.{v})).app n z)⟩
    ext n x; exact (hempty n).elim x.1.2
  let m₀ : ((Δ[k] : SSet.{v}) ⊗ Δ[0]) ⊗ Δ[1] ⟶ X :=
    ((fst Δ[k] Δ[0] ≫ u) ▷ Δ[1]) ≫ H
  let m₁ : ((Δ[k] : SSet.{v}) ⊗ Δ[0]) ⊗ Δ[1] ⟶ X :=
    ((fst Δ[k] Δ[0] ≫ v) ▷ Δ[1]) ≫ H
  let fB1 : ((Δ[k] : SSet.{v}) ⊗ (∂Δ[1] : SSet.{v})) ⊗ Δ[1] ⟶ X :=
    hpoB1.desc m₀ m₁ (hhom_empty _ _ _ _)
  let fBd : ((∂Δ[k] : SSet.{v}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ X :=
    ((fst (∂Δ[k] : SSet.{v}) Δ[1] ≫ ∂Δ[k].ι ≫ u) ▷ Δ[1]) ≫ H
  have hglueA : ((∂Δ[k].ι ▷ (∂Δ[1] : SSet.{v})) ▷ Δ[1]) ≫ fB1 =
      (((∂Δ[k] : SSet.{v}) ◁ ∂Δ[1].ι) ▷ Δ[1]) ≫ fBd := by
    apply hpoB1_bd.hom_ext
    · rw [← comp_whiskerRight_assoc, whisker_exchange, comp_whiskerRight_assoc, hpoB1.inl_desc]
      dsimp [m₀, fBd]
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
        whiskerRight_fst_assoc, Category.assoc, whiskerLeft_fst_assoc, whiskerLeft_fst_assoc]
    · rw [← comp_whiskerRight_assoc, whisker_exchange, comp_whiskerRight_assoc, hpoB1.inr_desc]
      dsimp [m₁, fBd]
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
        whiskerRight_fst_assoc, Category.assoc, whiskerLeft_fst_assoc, whiskerLeft_fst_assoc, huv]
  let fA : (A_bd : SSet.{v}) ⊗ Δ[1] ⟶ X := hpoA.desc fB1 fBd hglueA
  let f0 : ((Δ[k] : SSet.{v}) ⊗ Δ[1]) ⊗ (Λ[1, 0] : SSet.{v}) ⟶ X :=
    fst (Δ[k] ⊗ Δ[1]) (Λ[1, 0] : SSet.{v}) ≫ K
  have hδ₁ := δ_one_eq_const_zero.{v}
  have hδ₀ := δ_zero_eq_const_one.{v}
  have hhorn0 : Λ[1, 0].ι = const (stdSimplex.obj₀Equiv.symm 0) := by
    ext ⟨n⟩ x
    induction n using SimplexCategory.rec with | _ m
    refine stdSimplex.ext _ _ fun t ↦ ?_
    obtain ⟨j, hjne, hj⟩ := (mem_horn_iff_notMem_range x.1 0).1 x.2
    obtain rfl : j = 1 := by fin_cases j <;> simp_all
    have ht : x.1 t ≠ 1 := fun h ↦ hj ⟨t, h⟩
    change x.1 t = 0
    exact (by decide : ∀ v : Fin 2, v ≠ 1 → v = 0) (x.1 t) ht
  have hhorn_w : ∀ {Z W : SSet.{v}} (f : Z ⟶ W),
      (Z ◁ Λ[1, 0].ι) ≫ (f ▷ Δ[1]) = fst Z (Λ[1, 0] : SSet.{v}) ≫ f ≫ ι₀ := by
    intro Z W f; ext : 1
    · simp [ι₀]
    · rw [hhorn0]; simp only [ι₀, Category.assoc, lift_snd, whiskerRight_snd,
        whiskerLeft_snd, comp_const]
  have hi₀_ι : boundaryOneI₀.{v} ≫ ∂Δ[1].ι = stdSimplex.δ (1 : Fin 2) :=
    Subcomplex.lift_ι _ _
  have hi₁_ι : boundaryOneI₁.{v} ≫ ∂Δ[1].ι = stdSimplex.δ (0 : Fin 2) :=
    Subcomplex.lift_ι _ _
  have hglueU : (A_bd.ι ▷ (Λ[1, 0] : SSet.{v})) ≫ f0 =
      ((A_bd : SSet.{v}) ◁ Λ[1, 0].ι) ≫ fA := by
    have hpoA0 := isPushout_whiskerRight (Λ[1, 0] : SSet.{v})
      (Subcomplex.unionProd.isPushout ∂Δ[k] ∂Δ[1])
    apply hpoA0.hom_ext
    · have hpoB10 := isPushout_whiskerRight (Λ[1, 0] : SSet.{v})
        (isPushout_whiskerLeft (Δ[k] : SSet.{v}) boundaryOne_isPushout.{v})
      apply hpoB10.hom_ext
      · have hL : (((Δ[k] : SSet.{v}) ◁ boundaryOneI₀) ▷ (Λ[1, 0] : SSet.{v})) ≫
            (Subcomplex.unionProd.ι₁ ∂Δ[k] ∂Δ[1] ▷ _) ≫ (A_bd.ι ▷ _) ≫ f0 =
            fst (Δ[k] ⊗ Δ[0]) _ ≫ fst Δ[k] Δ[0] ≫ u ≫ ψ := by
          dsimp [f0]
          rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc,
            Subcomplex.unionProd.ι₁_ι, whiskerRight_fst_assoc, ← whiskerLeft_comp, hi₀_ι]
          have hl : (Δ[k] ◁ stdSimplex.δ (1 : Fin 2)) = fst Δ[k] Δ[0] ≫ ι₀ := by
            ext : 1; · simp [ι₀]
            · simp only [ι₀, Category.assoc, whiskerLeft_snd, lift_snd]
              rw [hδ₁, comp_const, comp_const]
          rw [reassoc_of% hl, hK₀]
        have hR : (((Δ[k] : SSet.{v}) ◁ boundaryOneI₀) ▷ (Λ[1, 0] : SSet.{v})) ≫
            (Subcomplex.unionProd.ι₁ ∂Δ[k] ∂Δ[1] ▷ _) ≫
              ((A_bd : SSet.{v}) ◁ Λ[1, 0].ι) ≫ fA =
            fst (Δ[k] ⊗ Δ[0]) _ ≫ fst Δ[k] Δ[0] ≫ u ≫ ψ := by
          rw [← whisker_exchange_assoc, hpoA.inl_desc, ← whisker_exchange_assoc, hpoB1.inl_desc]
          dsimp [m₀]; rw [reassoc_of% hhorn_w, hH₀, Category.assoc]
        exact hL.trans hR.symm
      · have hL : (((Δ[k] : SSet.{v}) ◁ boundaryOneI₁) ▷ (Λ[1, 0] : SSet.{v})) ≫
            (Subcomplex.unionProd.ι₁ ∂Δ[k] ∂Δ[1] ▷ _) ≫ (A_bd.ι ▷ _) ≫ f0 =
            fst (Δ[k] ⊗ Δ[0]) _ ≫ fst Δ[k] Δ[0] ≫ v ≫ ψ := by
          dsimp [f0]
          rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc,
            Subcomplex.unionProd.ι₁_ι, whiskerRight_fst_assoc, ← whiskerLeft_comp, hi₁_ι]
          have hl : (Δ[k] ◁ stdSimplex.δ (0 : Fin 2)) = fst Δ[k] Δ[0] ≫ ι₁ := by
            ext : 1; · simp [ι₁]
            · simp only [ι₁, Category.assoc, whiskerLeft_snd, lift_snd]
              rw [hδ₀, comp_const, comp_const]
          rw [reassoc_of% hl, hK₁]
        have hR : (((Δ[k] : SSet.{v}) ◁ boundaryOneI₁) ▷ (Λ[1, 0] : SSet.{v})) ≫
            (Subcomplex.unionProd.ι₁ ∂Δ[k] ∂Δ[1] ▷ _) ≫
              ((A_bd : SSet.{v}) ◁ Λ[1, 0].ι) ≫ fA =
            fst (Δ[k] ⊗ Δ[0]) _ ≫ fst Δ[k] Δ[0] ≫ v ≫ ψ := by
          rw [← whisker_exchange_assoc, hpoA.inl_desc, ← whisker_exchange_assoc, hpoB1.inr_desc]
          dsimp [m₁]; rw [reassoc_of% hhorn_w, hH₀, Category.assoc]
        exact hL.trans hR.symm
    · rw [← comp_whiskerRight_assoc, Subcomplex.unionProd.ι₂_ι, ← whisker_exchange_assoc,
        hpoA.inr_desc]
      dsimp [f0, fBd]
      rw [whiskerRight_fst_assoc, hKrel, reassoc_of% hhorn_w, hH₀, Category.assoc, Category.assoc]
  let topMap : (U : SSet.{v}) ⟶ X := hpoU.desc f0 fA hglueU
  let botMap : ((Δ[k] : SSet.{v}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ B :=
    ((fst Δ[k] Δ[1] ≫ g) ▷ Δ[1]) ≫ H_B
  have hsq : CommSq topMap U.ι p botMap := ⟨hpoU.hom_ext
    (by
      rw [hpoU.inl_desc_assoc, Subcomplex.unionProd.ι₁_ι_assoc]
      dsimp [f0, botMap]; rw [Category.assoc, hKp, reassoc_of% hhorn_w, Category.assoc])
    (by
      rw [hpoU.inr_desc_assoc, Subcomplex.unionProd.ι₂_ι_assoc]
      apply hpoA.hom_ext
      · apply hpoB1.hom_ext
        · rw [hpoA.inl_desc_assoc, hpoB1.inl_desc_assoc]
          dsimp [m₀, botMap]
          rw [Category.assoc, hHp, ← comp_whiskerRight_assoc, Category.assoc, hup,
            ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc,
            Subcomplex.unionProd.ι₁_ι, ← comp_whiskerRight_assoc, Category.assoc,
            whiskerLeft_fst_assoc, whiskerLeft_fst_assoc]
        · rw [hpoA.inl_desc_assoc, hpoB1.inr_desc_assoc]
          dsimp [m₁, botMap]
          rw [Category.assoc, hHp, ← comp_whiskerRight_assoc, Category.assoc, hvp,
            ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc,
            Subcomplex.unionProd.ι₁_ι, ← comp_whiskerRight_assoc, Category.assoc,
            whiskerLeft_fst_assoc, whiskerLeft_fst_assoc]
      · rw [hpoA.inr_desc_assoc]
        dsimp [fBd, botMap]
        rw [Category.assoc, hHp, ← comp_whiskerRight_assoc, Category.assoc, Category.assoc, hup,
          ← comp_whiskerRight_assoc, Subcomplex.unionProd.ι₂_ι, ← comp_whiskerRight_assoc,
          whiskerRight_fst_assoc])⟩
  have han : anodyneExtensions U.ι :=
    anodyneExtensions_unionProd_ι A_bd Λ[1, 0] (anodyneExtensions.horn_ι (n := 1) 0)
  have : HasLiftingProperty U.ι p := han _ ((modelCategoryQuillen.fibration_iff p).1 inferInstance)
  let M : ((Δ[k] : SSet.{v}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ X := hsq.lift
  let L : (Δ[k] : SSet.{v}) ⊗ Δ[1] ⟶ X := ι₁ ≫ M
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · have hl : ι₀ ≫ ι₁ =
        (lift (𝟙 (Δ[k] : SSet.{v})) (stdSimplex.isTerminalObj₀.from Δ[k]) ≫ ι₁) ≫
          (((Δ[k] : SSet.{v}) ◁ boundaryOneI₀) ▷ Δ[1]) ≫
          (Subcomplex.unionProd.ι₁ ∂Δ[k] ∂Δ[1] ▷ Δ[1]) ≫
          Subcomplex.unionProd.ι₂ A_bd Λ[1, 0] ≫ U.ι := by
      rw [Subcomplex.unionProd.ι₂_ι, ← comp_whiskerRight, Subcomplex.unionProd.ι₁_ι,
        ← comp_whiskerRight, ← whiskerLeft_comp, hi₀_ι]
      ext : 1
      · ext : 1 <;> simp [ι₀, ι₁, hδ₁, comp_const]
      · simp [ι₀, ι₁, comp_const]
    dsimp [L]
    rw [reassoc_of% hl, hsq.fac_left, hpoU.inr_desc, hpoA.inl_desc, hpoB1.inl_desc]
    dsimp [m₀]
    rw [ι₁_comp_assoc, hH₁, Category.comp_id, lift_fst_assoc, Category.id_comp]
  · have hl : ι₁ ≫ ι₁ =
        (lift (𝟙 (Δ[k] : SSet.{v})) (stdSimplex.isTerminalObj₀.from Δ[k]) ≫ ι₁) ≫
          (((Δ[k] : SSet.{v}) ◁ boundaryOneI₁) ▷ Δ[1]) ≫
          (Subcomplex.unionProd.ι₁ ∂Δ[k] ∂Δ[1] ▷ Δ[1]) ≫
          Subcomplex.unionProd.ι₂ A_bd Λ[1, 0] ≫ U.ι := by
      rw [Subcomplex.unionProd.ι₂_ι, ← comp_whiskerRight, Subcomplex.unionProd.ι₁_ι,
        ← comp_whiskerRight, ← whiskerLeft_comp, hi₁_ι]
      ext : 1
      · ext : 1 <;> simp [ι₁, hδ₀, comp_const]
      · simp [ι₁, comp_const]
    dsimp [L]
    rw [reassoc_of% hl, hsq.fac_left, hpoU.inr_desc, hpoA.inl_desc, hpoB1.inr_desc]
    dsimp [m₁]
    rw [ι₁_comp_assoc, hH₁, Category.comp_id, lift_fst_assoc, Category.id_comp]
  · have hl : (∂Δ[k].ι ▷ Δ[1]) ≫ ι₁ =
        ι₁ ≫ (Subcomplex.unionProd.ι₂ ∂Δ[k] ∂Δ[1] ▷ Δ[1]) ≫
          Subcomplex.unionProd.ι₂ A_bd Λ[1, 0] ≫ U.ι := by
      rw [Subcomplex.unionProd.ι₂_ι, ← comp_whiskerRight, Subcomplex.unionProd.ι₂_ι,
        ι₁_comp]
    dsimp [L]
    rw [reassoc_of% hl, hsq.fac_left, hpoU.inr_desc, hpoA.inr_desc]
    dsimp [fBd]
    rw [ι₁_comp_assoc, hH₁, Category.comp_id]
  · dsimp [L]
    rw [Category.assoc, hsq.fac_right]
    dsimp [botMap]
    rw [ι₁_comp_assoc, hHB₁, Category.comp_id]

/-- `HasSmallRelHomotopy.{u}` passes to homotopy retracts of Kan complexes. -/
theorem hasSmallRelHomotopy_of_homotopyRetract {X Y : SSet.{v}} [KanComplex X] [KanComplex Y]
    (f : X ⟶ Y) (g : Y ⟶ X) (H : Homotopy (f ≫ g) (𝟙 X))
    (hY : HasSmallRelHomotopy.{u, v} Y) : HasSmallRelHomotopy.{u, v} X := by
  intro k g₀
  have := hY k (g₀ ≫ f)
  let φX := g₀ ≫ (Subcomplex.topIso X).inv
  let φY := (g₀ ≫ f) ≫ (Subcomplex.topIso Y).inv
  let fRel : RelativeMorphism (⊤ : X.Subcomplex) (⊤ : Y.Subcomplex)
      ((Subcomplex.topIso X).hom ≫ f ≫ (Subcomplex.topIso Y).inv) :=
    ⟨f, by simp⟩
  have hfac : φX ≫ (Subcomplex.topIso X).hom ≫ f ≫ (Subcomplex.topIso Y).inv = φY := by
    simp [φX, φY]
  let post : RelativeMorphism.HomotopyClass ∂Δ[k] ⊤ φX →
      RelativeMorphism.HomotopyClass ∂Δ[k] ⊤ φY :=
    fun c ↦ c.postcomp fRel hfac
  refine small_of_injective (f := post) fun c₁ c₂ hEq ↦ ?_
  obtain ⟨u, rfl⟩ := RelativeMorphism.HomotopyClass.eq_homotopyClass c₁
  obtain ⟨v, rfl⟩ := RelativeMorphism.HomotopyClass.eq_homotopyClass c₂
  obtain ⟨K_Y⟩ := exists_relHomotopy_of_homotopyClass_eq hEq
  have hp : Fibration (stdSimplex.isTerminalObj₀.from X) :=
    (isFibrant_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance
  have huv : ∂Δ[k].ι ≫ u.map = ∂Δ[k].ι ≫ v.map := by rw [u.comm, v.comm]
  have hK₀ : ι₀ ≫ (K_Y.h ≫ g) = u.map ≫ (f ≫ g) := by
    rw [reassoc_of% K_Y.h₀]; rfl
  have hK₁ : ι₁ ≫ (K_Y.h ≫ g) = v.map ≫ (f ≫ g) := by
    rw [reassoc_of% K_Y.h₁]; rfl
  have hKrel : (∂Δ[k].ι ▷ Δ[1]) ≫ (K_Y.h ≫ g) =
      fst (∂Δ[k] : SSet.{v}) Δ[1] ≫ ∂Δ[k].ι ≫ u.map ≫ (f ≫ g) := by
    rw [reassoc_of% K_Y.rel, u.comm_assoc]
    simp [φY, Category.assoc]
  obtain ⟨L, hL₀, hL₁, hLrel, -⟩ := boxLift_relHomotopy
    (stdSimplex.isTerminalObj₀.from X) k (stdSimplex.isTerminalObj₀.from Δ[k])
    (fst Δ[0] Δ[1]) (by simp) (f ≫ g) H.h H.h₀ H.h₁
    (stdSimplex.isTerminalObj₀.hom_ext _ _) huv
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (K_Y.h ≫ g) hK₀ hK₁ hKrel (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact RelativeMorphism.Homotopy.eq ⟨L, hL₀, hL₁, by rw [hLrel, u.comm]⟩

/-- Any Kan complex with a `u`-small Kan space model has `u`-small relative homotopy classes. -/
theorem hasSmallRelHomotopy_of_hasSmallSpaceModel {X : SSet.{v}} [KanComplex X]
    (hX : TauCeti.HasSmallSpaceModel.{u, v} X) : HasSmallRelHomotopy.{u, v} X := by
  obtain ⟨M⟩ := (TauCeti.hasSmallSpaceModel_iff_nonempty _).1 hX
  have hM : HasSmallRelHomotopy.{u, max u v} (uliftFunctor.{v, u}.obj M.model) := by
    intro k g₀
    have hsmall : Small.{u} (RelativeMorphism ∂Δ[k] ⊤
        (g₀ ≫ (Subcomplex.topIso (uliftFunctor.{v, u}.obj M.model)).inv)) := by
      let toSimp : RelativeMorphism ∂Δ[k] ⊤
          (g₀ ≫ (Subcomplex.topIso (uliftFunctor.{v, u}.obj M.model)).inv) →
          M.model _⦋k⦌ := fun r ↦ (yonedaEquiv r.map).down
      exact small_of_injective (f := toSimp) fun r₁ r₂ h ↦
        RelativeMorphism.ext (yonedaEquiv.injective (ULift.ext h))
    exact small_of_surjective Quot.mk_surjective
  have hUX : HasSmallRelHomotopy.{u, max u v} (uliftFunctor.{u, v}.obj X) :=
    hasSmallRelHomotopy_of_homotopyRetract M.inv M.hom M.homotopyInvHomId hM
  intro k g₀
  let liftBd : (∂Δ[k] : SSet.{max u v}) ⟶ uliftFunctor.{u, v}.obj (∂Δ[k] : SSet.{v}) :=
    { app := fun n ↦ ↾fun x ↦
        ULift.up ⟨stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.1), by
          induction n using Opposite.rec with | op n
          induction n using SimplexCategory.rec with | _ m
          obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range x.1).1 x.2
          rw [mem_boundary_iff_notMem_range]
          exact ⟨j, fun ⟨t, ht⟩ ↦ hj ⟨t, ht⟩⟩⟩
      naturality := fun _ _ _ ↦ rfl }
  let liftΔ : (Δ[k] : SSet.{max u v}) ⟶ uliftFunctor.{u, v}.obj (Δ[k] : SSet.{v}) :=
    { app := fun _ ↦ ↾fun x ↦ ULift.up (stdSimplex.objEquiv.symm (stdSimplex.objEquiv x))
      naturality := fun _ _ _ ↦ rfl }
  let liftCyl : (Δ[k] : SSet.{max u v}) ⊗ Δ[1] ⟶
      uliftFunctor.{u, v}.obj ((Δ[k] : SSet.{v}) ⊗ Δ[1]) :=
    { app := fun _ ↦ ↾fun z ↦ ULift.up (stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.1),
        stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.2))
      naturality := fun _ _ _ ↦ rfl }
  let liftBdCyl : (∂Δ[k] : SSet.{max u v}) ⊗ Δ[1] ⟶
      uliftFunctor.{u, v}.obj ((∂Δ[k] : SSet.{v}) ⊗ Δ[1]) :=
    { app := fun n ↦ ↾fun z ↦ ULift.up ((liftBd.app n z.1).down,
        stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.2))
      naturality := fun _ _ _ ↦ rfl }
  have hbd_ι : ∂Δ[k].ι ≫ liftΔ = liftBd ≫ uliftFunctor.{u, v}.map ∂Δ[k].ι := rfl
  let g₀' : (∂Δ[k] : SSet.{max u v}) ⟶ uliftFunctor.{u, v}.obj X :=
    liftBd ≫ uliftFunctor.{u, v}.map g₀
  have := hUX k g₀'
  let emb : RelativeMorphism ∂Δ[k] ⊤ (g₀ ≫ (Subcomplex.topIso X).inv) →
      RelativeMorphism ∂Δ[k] ⊤
        (g₀' ≫ (Subcomplex.topIso (uliftFunctor.{u, v}.obj X)).inv) :=
    fun r ↦
      ⟨liftΔ ≫ uliftFunctor.{u, v}.map r.map, by
        simp only [g₀', Category.assoc, Subcomplex.topIso_inv_ι, Category.comp_id]
        rw [← Category.assoc, hbd_ι, Category.assoc, ← Functor.map_comp, r.comm,
          Category.assoc, Subcomplex.topIso_inv_ι, Category.comp_id]⟩
  have hcyl₀ : ι₀ ≫ liftCyl = liftΔ ≫ uliftFunctor.{u, v}.map ι₀ := by ext n x; rfl
  have hcyl₁ : ι₁ ≫ liftCyl = liftΔ ≫ uliftFunctor.{u, v}.map ι₁ := by ext n x; rfl
  have hcyl_bd : (∂Δ[k].ι ▷ Δ[1]) ≫ liftCyl =
      liftBdCyl ≫ uliftFunctor.{u, v}.map (∂Δ[k].ι ▷ Δ[1]) := rfl
  let toClass : RelativeMorphism.HomotopyClass ∂Δ[k] ⊤ (g₀ ≫ (Subcomplex.topIso X).inv) →
      RelativeMorphism.HomotopyClass ∂Δ[k] ⊤
        (g₀' ≫ (Subcomplex.topIso (uliftFunctor.{u, v}.obj X)).inv) :=
    Quot.lift (fun r ↦ (emb r).homotopyClass) fun r₁ r₂ ⟨H⟩ ↦
      RelativeMorphism.Homotopy.eq
        ⟨liftCyl ≫ uliftFunctor.{u, v}.map H.h,
         by rw [reassoc_of% hcyl₀, ← Functor.map_comp, H.h₀],
         by rw [reassoc_of% hcyl₁, ← Functor.map_comp, H.h₁],
         by
           rw [Category.assoc, Subcomplex.topIso_inv_ι, reassoc_of% hcyl_bd, ← Functor.map_comp,
             H.rel, Category.assoc, Subcomplex.topIso_inv_ι]
           ext n ⟨x, t⟩; rfl⟩
  refine small_of_injective (f := toClass) fun c₁ c₂ hEq ↦ ?_
  obtain ⟨r₁, rfl⟩ := RelativeMorphism.HomotopyClass.eq_homotopyClass c₁
  obtain ⟨r₂, rfl⟩ := RelativeMorphism.HomotopyClass.eq_homotopyClass c₂
  obtain ⟨H'⟩ := exists_relHomotopy_of_homotopyClass_eq hEq
  let hBack : (Δ[k] : SSet.{v}) ⊗ Δ[1] ⟶ X :=
    { app := fun _ ↦ ↾fun z ↦ (H'.h.app _ (stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.1),
        stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.2))).down
      naturality := fun _ _ φ ↦ by
        ext z
        exact congrArg (fun k ↦ (k (stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.1),
          stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.2))).down) (H'.h.naturality φ) }
  exact RelativeMorphism.Homotopy.eq
    ⟨hBack,
     by
       ext n x
       have h0 := congrArg (fun k ↦ (k (stdSimplex.objEquiv.symm (stdSimplex.objEquiv x))).down)
         (NatTrans.congr_app H'.h₀ n)
       exact h0,
     by
       ext n x
       have h1 := congrArg (fun k ↦ (k (stdSimplex.objEquiv.symm (stdSimplex.objEquiv x))).down)
         (NatTrans.congr_app H'.h₁ n)
       exact h1,
     by
       ext ⟨n⟩ ⟨x, t⟩
       induction n using SimplexCategory.rec with | _ m
       let x' : (∂Δ[k] : SSet.{max u v}) _⦋m⦌ :=
         ⟨stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.1), by
           obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range x.1).1 x.2
           rw [mem_boundary_iff_notMem_range]; exact ⟨j, fun ⟨a, ha⟩ ↦ hj ⟨a, ha⟩⟩⟩
       have hr := congrArg
         (fun k ↦ (k (x', stdSimplex.objEquiv.symm (stdSimplex.objEquiv t))).down)
         (NatTrans.congr_app H'.rel (op ⦋m⦌))
       exact hr⟩

private lemma rightAnodyneExtensions_stdSimplex_δ_zero :
    rightAnodyneExtensions.{v} (stdSimplex.δ (0 : Fin 2)) := by
  have hcomp : horn.ι.{v} (n := 0) 1 0 (by decide) ≫ Λ[1, 1].ι = stdSimplex.δ (0 : Fin 2) :=
    horn.ι_ι 1 0 (by decide)
  have hiso : IsIso (horn.ι.{v} (n := 0) 1 0 (by decide)) := by
    refine ⟨⟨stdSimplex.isTerminalObj₀.from _,
      stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩⟩
    ext ⟨n⟩ y
    induction n using SimplexCategory.rec with | _ m
    apply Subtype.ext
    refine stdSimplex.ext _ _ fun t ↦ ?_
    obtain ⟨j, hjne, hj⟩ := (mem_horn_iff_notMem_range y.1 1).1 y.2
    obtain rfl : j = 0 := by fin_cases j <;> simp_all
    have hy1 : y.1 t = 1 := Fin.eq_one_of_ne_zero _ fun h ↦ hj ⟨t, h⟩
    have h0 : ((stdSimplex.isTerminalObj₀.from (Λ[1, 1] : SSet.{v})).app (op ⦋m⦌) y) t = 0 :=
      Fin.ext (by omega)
    change (SimplexCategory.δ (0 : Fin 2)).toOrderHom
      (((stdSimplex.isTerminalObj₀.from (Λ[1, 1] : SSet.{v})).app (op ⦋m⦌) y) t) = y.1 t
    rw [h0, hy1]; rfl
  rw [← hcomp]
  exact rightAnodyneExtensions.comp_mem _ _
    (rightAnodyneExtensions.of_isIso _) (rightAnodyneExtensions.horn_ι (by decide))

private lemma unionJoin_monotone {K L : SSet.{v}} {A A' : K.Subcomplex} {B B' : L.Subcomplex}
    (hA : A ≤ A') (hB : B ≤ B') : A.unionJoin B ≤ A'.unionJoin B' := by
  rintro ⟨n⟩ s hs
  rw [Subcomplex.mem_unionJoin_iff] at hs ⊢
  exact hs.imp (fun h k x hx ↦ hA k (h k x hx)) (fun h k x hx ↦ hB k (h k x hx))

private lemma preimage_unionJoin_boundary_boundary (k : ℕ) :
    (Subcomplex.unionJoin (∂Δ[0] : (Δ[0] : SSet.{v}).Subcomplex)
      (∂Δ[k] : (Δ[k] : SSet.{v}).Subcomplex)).preimage (join.stdSimplexIso 0 k).inv =
      ∂Δ[0 + k + 1] := by
  apply le_antisymm
  · rintro ⟨n⟩ x hx
    induction n using SimplexCategory.rec with | _ d
    by_contra hnot
    have hsurj : ∀ j : Fin (0 + k + 2), ∃ t : Fin (d + 1), x t = j := by
      intro j; by_contra hno
      exact hnot ((mem_boundary_iff_notMem_range x).2 ⟨j, fun ⟨t, ht⟩ ↦ hno ⟨t, ht⟩⟩)
    have hne (j : Fin (0 + k + 2)) : (Finset.univ.filter fun t ↦ x t = j).Nonempty := by
      obtain ⟨t, ht⟩ := hsurj j; exact ⟨t, by simp [ht]⟩
    let s : Fin (0 + k + 2) →o Fin (d + 1) :=
      ⟨fun j ↦ (Finset.univ.filter fun t ↦ x t = j).min' (hne j),
       fun a b hab ↦ by
         have ha : x ((Finset.univ.filter fun t ↦ x t = a).min' (hne a)) = a := by
           simpa using Finset.min'_mem _ (hne a)
         have hb : x ((Finset.univ.filter fun t ↦ x t = b).min' (hne b)) = b := by
           simpa using Finset.min'_mem _ (hne b)
         by_contra hlt
         push Not at hlt
         have hba : b ≤ a := by
           rw [← ha, ← hb]; exact stdSimplex.monotone_apply x (le_of_lt hlt)
         have hab_eq : a = b := le_antisymm hab hba
         subst hab_eq
         exact lt_irrefl _ hlt⟩
    have hxs : (Δ[0 + k + 1] : SSet.{v}).map (SimplexCategory.mkHom s).op x =
        yonedaEquiv (𝟙 (Δ[0 + k + 1] : SSet.{v})) := by
      refine stdSimplex.ext _ _ fun j ↦ ?_
      rw [stdSimplex.yonedaEquiv_id_apply]
      exact (Finset.mem_filter.1
        (Finset.min'_mem (Finset.univ.filter fun t ↦ x t = j) (hne j))).2
    have hid_mem : yonedaEquiv (𝟙 (Δ[0 + k + 1] : SSet.{v})) ∈
        ((Subcomplex.unionJoin (∂Δ[0] : (Δ[0] : SSet.{v}).Subcomplex)
          (∂Δ[k] : (Δ[k] : SSet.{v}).Subcomplex)).preimage (join.stdSimplexIso 0 k).inv).obj
          (op ⦋0 + k + 1⦌) :=
      hxs ▸ ((Subcomplex.unionJoin (∂Δ[0] : (Δ[0] : SSet.{v}).Subcomplex)
        (∂Δ[k] : (Δ[k] : SSet.{v}).Subcomplex)).preimage (join.stdSimplexIso 0 k).inv).map
        (SimplexCategory.mkHom s).op hx
    rw [Subcomplex.preimage_obj, Set.mem_preimage, Subcomplex.mem_unionJoin_iff] at hid_mem
    have hinv_eq : (join.stdSimplexIso 0 k).inv.app (op ⦋0 + k + 1⦌)
        (yonedaEquiv (𝟙 (Δ[0 + k + 1] : SSet.{v}))) =
        yonedaEquiv (join.stdSimplexIso 0 k).inv :=
      (stdSimplex.yonedaEquiv_eq_app_id _).symm
    rw [hinv_eq] at hid_mem
    have hp_eq : (join.objEquiv (yonedaEquiv (join.stdSimplexIso.{v} 0 k).inv)).p =
        (join.stdSimplexIso 0 k).inv ≫ join.π Δ[0] Δ[k] := by
      apply yonedaEquiv.injective; rw [yonedaEquiv_comp, join.π_app]
    rcases hid_mem with h0 | h1
    · have hmem0 : stdSimplex.obj₀Equiv.symm (0 : Fin (0 + k + 2)) ∈
          (joinFiber (join.objEquiv (yonedaEquiv (join.stdSimplexIso 0 k).inv)).p 0).obj
            (op ⦋0⦌) := by
        rw [obj₀Equiv_symm_mem_joinFiber_iff, hp_eq, join.yonedaEquiv_stdSimplexIso_inv_comp_π]
        rfl
      exact boundary_zero_isEmpty ⟨_, h0 (op ⦋0⦌) _ hmem0⟩
    · let yk : (Δ[0 + k + 1] : SSet.{v}) _⦋k⦌ :=
        yonedaEquiv (join.inr Δ[0] Δ[k] ≫ (join.stdSimplexIso 0 k).hom)
      have hmemk : yk ∈ (joinFiber
          (join.objEquiv (yonedaEquiv (join.stdSimplexIso 0 k).inv)).p 1).obj (op ⦋k⦌) := by
        rw [mem_joinFiber_iff]
        intro t
        rw [stdSimplex.hom_app_apply, hp_eq, join.yonedaEquiv_stdSimplexIso_inv_comp_π]
        dsimp [yk]; rw [join.yonedaEquiv_inr_comp_stdSimplexIso_hom]; simp
      have hright_id : (join.objEquiv (yonedaEquiv (join.stdSimplexIso 0 k).inv)).right.app
          (op ⦋k⦌) ⟨yk, hmemk⟩ = yonedaEquiv (𝟙 (Δ[k] : SSet.{v})) := by
        have hcomp : yonedaEquiv.symm yk ≫ (join.stdSimplexIso 0 k).inv =
            join.inr Δ[0] Δ[k] := by
          dsimp [yk]; rw [Equiv.symm_apply_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        have heq : join.objEquiv (yonedaEquiv (join.stdSimplexIso.{v} 0 k).inv) =
            join.homEquiv (join.stdSimplexIso 0 k).inv := by
          rw [← join.univ_precomp_yonedaEquiv_symm, Equiv.symm_apply_apply, join.homEquiv_apply]
        have h1' : (join.objEquiv (yonedaEquiv (join.stdSimplexIso 0 k).inv)).precomp
            (yonedaEquiv.symm yk) = join.homEquiv (join.inr Δ[0] Δ[k]) := by
          rw [heq, ← join.homEquiv_comp, hcomp]
        have hmem_rhs : yonedaEquiv (𝟙 (Δ[k] : SSet.{v})) ∈
            (joinFiber (join.homEquiv (join.inr Δ[0] Δ[k])).p 1).obj (op ⦋k⦌) := by
          rw [mem_joinFiber_iff]; intro t
          rw [join.homEquiv_p, join.inr_π]; rfl
        have hval := JoinData.congr_right_app h1' (yonedaEquiv (𝟙 Δ[k]))
          (by rw [mem_joinFiber_iff]; intro t
              have := (mem_joinFiber_iff _ _ _).1 hmemk t
              simpa [stdSimplex.hom_app_apply, stdSimplex.yonedaEquiv_id_apply] using this)
          hmem_rhs
        rw [JoinData.precomp_right_app, join.homEquiv_inr_right_app] at hval
        have hyk_app : (yonedaEquiv.symm yk).app (op ⦋k⦌)
            (yonedaEquiv (𝟙 (Δ[k] : SSet.{v}))) = yk := by
          rw [← stdSimplex.yonedaEquiv_eq_app_id, Equiv.apply_symm_apply]
        exact (congrArg
          ((join.objEquiv (yonedaEquiv (join.stdSimplexIso 0 k).inv)).right.app (op ⦋k⦌))
          (Subtype.ext hyk_app.symm)).trans hval
      obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range _).1 (h1 (op ⦋k⦌) yk hmemk)
      rw [hright_id] at hj
      exact hj ⟨j, stdSimplex.yonedaEquiv_id_apply.{v} k j⟩
  · cases k with
    | zero =>
      rintro ⟨n⟩ x hx
      induction n using SimplexCategory.rec with | _ d
      rw [Subcomplex.preimage_obj, Set.mem_preimage, Subcomplex.mem_unionJoin_iff]
      obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range x).1 hx
      fin_cases j
      · left; intro m y hy
        induction m using Opposite.rec with | op m
        induction m using SimplexCategory.rec with | _ a
        have hy0 := (mem_joinFiber_iff _ _ _).1 hy 0
        have hp : yonedaEquiv (join.objEquiv ((join.stdSimplexIso 0 0).inv.app (op ⦋d⦌) x)).p =
            ((join.stdSimplexIso 0 0).inv ≫ join.π Δ[0] Δ[0]).app (op ⦋d⦌) x := by
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply, join.π_app]
        rw [stdSimplex.hom_app_apply, hp, stdSimplex.hom_app_apply] at hy0
        have hπ := join.yonedaEquiv_stdSimplexIso_inv_comp_π.{v} (n := 0) (m := 0) (x (y 0))
        rw [hπ] at hy0
        split_ifs at hy0 with hle
        · exact False.elim (hj ⟨y 0, Fin.ext (by simp; omega)⟩)
        · exact absurd hy0 (by decide)
      · right; intro m y hy
        induction m using Opposite.rec with | op m
        induction m using SimplexCategory.rec with | _ a
        have hy0 := (mem_joinFiber_iff _ _ _).1 hy 0
        have hp : yonedaEquiv (join.objEquiv ((join.stdSimplexIso 0 0).inv.app (op ⦋d⦌) x)).p =
            ((join.stdSimplexIso 0 0).inv ≫ join.π Δ[0] Δ[0]).app (op ⦋d⦌) x := by
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply, join.π_app]
        rw [stdSimplex.hom_app_apply, hp, stdSimplex.hom_app_apply] at hy0
        have hπ := join.yonedaEquiv_stdSimplexIso_inv_comp_π.{v} (n := 0) (m := 0) (x (y 0))
        rw [hπ] at hy0
        split_ifs at hy0 with hle
        · exact absurd hy0 (by decide)
        · exact False.elim (hj ⟨y 0, Fin.ext (by
            have hlt : (x (y 0) : ℕ) < 2 := (x (y 0)).isLt
            simp; omega)⟩)
    | succ m =>
      have hle_bd (i : Fin (m + 2)) :
          Λ[m + 1, i] ≤ (∂Δ[m + 1] : (Δ[m + 1] : SSet.{v}).Subcomplex) := by
        rintro ⟨n⟩ x hx
        induction n using SimplexCategory.rec with | _ d
        obtain ⟨j, -, hj⟩ := (mem_horn_iff_notMem_range x i).1 hx
        exact (mem_boundary_iff_notMem_range x).2 ⟨j, hj⟩
      have h0 := join.preimage_unionJoin_boundary_horn.{v} 0 (m := m + 1) (by omega) 0
      have h1 := join.preimage_unionJoin_boundary_horn.{v} 0 (m := m + 1) (by omega) 1
      have hle0 : Λ[0 + (m + 1) + 1, Fin.cast (by omega) (Fin.natAdd 1 (0 : Fin (m + 2)))] ≤
          (Subcomplex.unionJoin (∂Δ[0] : (Δ[0] : SSet.{v}).Subcomplex)
            (∂Δ[m + 1] : (Δ[m + 1] : SSet.{v}).Subcomplex)).preimage
            (join.stdSimplexIso 0 (m + 1)).inv := by
        rw [← h0]
        exact Subcomplex.preimage_monotone _ (unionJoin_monotone le_rfl (hle_bd 0))
      have hle1 : Λ[0 + (m + 1) + 1, Fin.cast (by omega) (Fin.natAdd 1 (1 : Fin (m + 2)))] ≤
          (Subcomplex.unionJoin (∂Δ[0] : (Δ[0] : SSet.{v}).Subcomplex)
            (∂Δ[m + 1] : (Δ[m + 1] : SSet.{v}).Subcomplex)).preimage
            (join.stdSimplexIso 0 (m + 1)).inv := by
        rw [← h1]
        exact Subcomplex.preimage_monotone _ (unionJoin_monotone le_rfl (hle_bd 1))
      rintro ⟨n⟩ x hx
      induction n using SimplexCategory.rec with | _ d
      obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range x).1 hx
      by_cases hjeq : j = Fin.cast (by omega) (Fin.natAdd 1 (0 : Fin (m + 2)))
      · refine hle1 _ ((mem_horn_iff_notMem_range _ _).2 ⟨j, ?_, hj⟩)
        intro h2
        have hval := congrArg Fin.val (hjeq.symm.trans h2)
        simp at hval
      · exact hle0 _ ((mem_horn_iff_notMem_range _ _).2 ⟨j, hjeq, hj⟩)

private lemma yonedaEquiv_const_apply {m n : ℕ} (k : Fin (n + 1)) (a : Fin (m + 1)) :
    (yonedaEquiv
      (const (stdSimplex.const n k (op ⦋0⦌)) : (Δ[m] : SSet.{v}) ⟶ Δ[n])) a = k :=
  rfl

private lemma inl_stdSimplexIso_01_σ0 :
    join.inl (Δ[0] : SSet.{v}) Δ[1] ≫ (join.stdSimplexIso 0 1).hom ≫
      SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) =
      const (stdSimplex.obj₀Equiv.symm 0) := by
  apply yonedaEquiv.injective; refine stdSimplex.ext _ _ fun t ↦ ?_
  rw [← Category.assoc, yonedaEquiv_comp, stdSimplex.hom_app_apply]
  refine (congrArg (yonedaEquiv (SSet.stdSimplex.{v}.map (SimplexCategory.σ (0 : Fin 2))))
    (join.yonedaEquiv_inl_comp_stdSimplexIso_hom.{v} (n := 0) (m := 1) t)).trans ?_
  fin_cases t; rfl

private lemma inr_stdSimplexIso_01_σ0 :
    join.inr (Δ[0] : SSet.{v}) Δ[1] ≫ (join.stdSimplexIso 0 1).hom ≫
      SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = 𝟙 Δ[1] := by
  apply yonedaEquiv.injective; refine stdSimplex.ext _ _ fun t ↦ ?_
  rw [← Category.assoc, yonedaEquiv_comp, stdSimplex.hom_app_apply]
  refine (congrArg (yonedaEquiv (SSet.stdSimplex.{v}.map (SimplexCategory.σ (0 : Fin 2))))
    (join.yonedaEquiv_inr_comp_stdSimplexIso_hom.{v} (n := 0) (m := 1) t)).trans ?_
  fin_cases t <;> rfl

private lemma inl_stdSimplexIso_10_σ1 :
    join.inl (Δ[1] : SSet.{v}) Δ[0] ≫ (join.stdSimplexIso 1 0).hom ≫
      SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = 𝟙 Δ[1] := by
  apply yonedaEquiv.injective; refine stdSimplex.ext _ _ fun t ↦ ?_
  rw [← Category.assoc, yonedaEquiv_comp, stdSimplex.hom_app_apply]
  refine (congrArg (yonedaEquiv (SSet.stdSimplex.{v}.map (SimplexCategory.σ (1 : Fin 2))))
    (join.yonedaEquiv_inl_comp_stdSimplexIso_hom.{v} (n := 1) (m := 0) t)).trans ?_
  fin_cases t <;> rfl

private lemma inr_stdSimplexIso_10_σ1 :
    join.inr (Δ[1] : SSet.{v}) Δ[0] ≫ (join.stdSimplexIso 1 0).hom ≫
      SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
      const (stdSimplex.obj₀Equiv.symm 1) := by
  apply yonedaEquiv.injective; refine stdSimplex.ext _ _ fun t ↦ ?_
  rw [← Category.assoc, yonedaEquiv_comp, stdSimplex.hom_app_apply]
  refine (congrArg (yonedaEquiv (SSet.stdSimplex.{v}.map (SimplexCategory.σ (1 : Fin 2))))
    (join.yonedaEquiv_inr_comp_stdSimplexIso_hom.{v} (n := 1) (m := 0) t)).trans ?_
  fin_cases t; rfl

private lemma join_δ0_σ0_eq_id :
    (join.stdSimplexIso.{v} 0 0).inv ≫ join.map (𝟙 Δ[0]) (stdSimplex.δ (0 : Fin 2)) ≫
      (join.stdSimplexIso 0 1).hom ≫ SSet.stdSimplex.map (SimplexCategory.σ 0) = 𝟙 Δ[1] := by
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun t ↦ ?_
  have h0 : stdSimplex.δ (1 : Fin 2) ≫ (join.stdSimplexIso.{v} 0 0).inv ≫
      join.map (𝟙 Δ[0]) (stdSimplex.δ (0 : Fin 2)) ≫ (join.stdSimplexIso 0 1).hom ≫
      SSet.stdSimplex.map (SimplexCategory.σ 0) = const (stdSimplex.obj₀Equiv.symm 0) := by
    rw [reassoc_of% join.δ_one_comp_stdSimplexIso_inv, join.inl_map_assoc, Category.id_comp,
      inl_stdSimplexIso_01_σ0]
  have h1 : stdSimplex.δ (0 : Fin 2) ≫ (join.stdSimplexIso.{v} 0 0).inv ≫
      join.map (𝟙 Δ[0]) (stdSimplex.δ (0 : Fin 2)) ≫ (join.stdSimplexIso 0 1).hom ≫
      SSet.stdSimplex.map (SimplexCategory.σ 0) = const (stdSimplex.obj₀Equiv.symm 1) := by
    rw [reassoc_of% join.δ_zero_comp_stdSimplexIso_inv, join.inr_map_assoc,
      inr_stdSimplexIso_01_σ0, Category.comp_id]
    exact yonedaEquiv.injective (stdSimplex.ext _ _ fun z ↦ by fin_cases z; rfl)
  fin_cases t
  · have := congrArg (fun f : (Δ[0] : SSet.{v}) ⟶ Δ[1] ↦ yonedaEquiv f 0) h0
    simpa [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_apply,
      stdSimplex.yonedaEquiv_id_apply, yonedaEquiv_const_apply] using this
  · have := congrArg (fun f : (Δ[0] : SSet.{v}) ⟶ Δ[1] ↦ yonedaEquiv f 0) h1
    simpa [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_apply,
      stdSimplex.yonedaEquiv_id_apply, yonedaEquiv_const_apply] using this

private lemma join_δ1_σ1_eq_id :
    (join.stdSimplexIso.{v} 0 0).inv ≫ join.map (stdSimplex.δ (1 : Fin 2)) (𝟙 Δ[0]) ≫
      (join.stdSimplexIso 1 0).hom ≫ SSet.stdSimplex.map (SimplexCategory.σ 1) = 𝟙 Δ[1] := by
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun t ↦ ?_
  have h0 : stdSimplex.δ (1 : Fin 2) ≫ (join.stdSimplexIso.{v} 0 0).inv ≫
      join.map (stdSimplex.δ (1 : Fin 2)) (𝟙 Δ[0]) ≫ (join.stdSimplexIso 1 0).hom ≫
      SSet.stdSimplex.map (SimplexCategory.σ 1) = const (stdSimplex.obj₀Equiv.symm 0) := by
    rw [reassoc_of% join.δ_one_comp_stdSimplexIso_inv, join.inl_map_assoc,
      inl_stdSimplexIso_10_σ1, Category.comp_id]
    exact yonedaEquiv.injective (stdSimplex.ext _ _ fun z ↦ by fin_cases z; rfl)
  have h1 : stdSimplex.δ (0 : Fin 2) ≫ (join.stdSimplexIso.{v} 0 0).inv ≫
      join.map (stdSimplex.δ (1 : Fin 2)) (𝟙 Δ[0]) ≫ (join.stdSimplexIso 1 0).hom ≫
      SSet.stdSimplex.map (SimplexCategory.σ 1) = const (stdSimplex.obj₀Equiv.symm 1) := by
    rw [reassoc_of% join.δ_zero_comp_stdSimplexIso_inv, join.inr_map_assoc, Category.id_comp,
      inr_stdSimplexIso_10_σ1]
  fin_cases t
  · have := congrArg (fun f : (Δ[0] : SSet.{v}) ⟶ Δ[1] ↦ yonedaEquiv f 0) h0
    simpa [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_apply,
      stdSimplex.yonedaEquiv_id_apply, yonedaEquiv_const_apply] using this
  · have := congrArg (fun f : (Δ[0] : SSet.{v}) ⟶ Δ[1] ↦ yonedaEquiv f 0) h1
    simpa [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_apply,
      stdSimplex.yonedaEquiv_id_apply, yonedaEquiv_const_apply] using this

private lemma join_δ0_σ1_eq_const_one :
    (join.stdSimplexIso.{v} 0 0).inv ≫ join.map (stdSimplex.δ (0 : Fin 2)) (𝟙 Δ[0]) ≫
      (join.stdSimplexIso 1 0).hom ≫ SSet.stdSimplex.map (SimplexCategory.σ 1) =
      const (stdSimplex.obj₀Equiv.symm 1) := by
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun t ↦ ?_
  have h0 : stdSimplex.δ (1 : Fin 2) ≫ (join.stdSimplexIso.{v} 0 0).inv ≫
      join.map (stdSimplex.δ (0 : Fin 2)) (𝟙 Δ[0]) ≫ (join.stdSimplexIso 1 0).hom ≫
      SSet.stdSimplex.map (SimplexCategory.σ 1) = const (stdSimplex.obj₀Equiv.symm 1) := by
    rw [reassoc_of% join.δ_one_comp_stdSimplexIso_inv, join.inl_map_assoc,
      inl_stdSimplexIso_10_σ1, Category.comp_id]
    exact yonedaEquiv.injective (stdSimplex.ext _ _ fun z ↦ by fin_cases z; rfl)
  have h1 : stdSimplex.δ (0 : Fin 2) ≫ (join.stdSimplexIso.{v} 0 0).inv ≫
      join.map (stdSimplex.δ (0 : Fin 2)) (𝟙 Δ[0]) ≫ (join.stdSimplexIso 1 0).hom ≫
      SSet.stdSimplex.map (SimplexCategory.σ 1) = const (stdSimplex.obj₀Equiv.symm 1) := by
    rw [reassoc_of% join.δ_zero_comp_stdSimplexIso_inv, join.inr_map_assoc, Category.id_comp,
      inr_stdSimplexIso_10_σ1]
  fin_cases t
  · have := congrArg (fun f : (Δ[0] : SSet.{v}) ⟶ Δ[1] ↦ yonedaEquiv f 0) h0
    simpa [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_apply, yonedaEquiv_const_apply] using this
  · have := congrArg (fun f : (Δ[0] : SSet.{v}) ⟶ Δ[1] ↦ yonedaEquiv f 0) h1
    simpa [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_apply, yonedaEquiv_const_apply] using this

/-- If a Kan complex `X` has `u`-small relative homotopy classes, then its loop fiber
`LSpace b b Δ[0]` at any vertex `b : X _⦋0⦌` also has `u`-small relative homotopy classes. -/
theorem hasSmallRelHomotopy_loopFiber {X : SSet.{v}} [KanComplex X]
    (hX : HasSmallRelHomotopy.{u, v} X) (b : X _⦋0⦌) :
    HasSmallRelHomotopy.{u, v} (LSpace b b (Δ[0] : SSet.{v})) := by
  let Ω : SSet.{v} := LSpace b b (Δ[0] : SSet.{v})
  let FΩ : (coslice (const b : Δ[0] ⟶ X)).Subcomplex :=
    fiber (coslice.π (const b : Δ[0] ⟶ X)) b
  let FΩ1 : (coslice (const b : Δ[1] ⟶ X)).Subcomplex :=
    fiber (coslice.π (const b : Δ[1] ⟶ X)) b
  intro k g₀
  let iso := join.stdSimplexIso.{v} 0 k
  let U := Subcomplex.unionJoin (∂Δ[0] : (Δ[0] : SSet.{v}).Subcomplex)
    (∂Δ[k] : (Δ[k] : SSet.{v}).Subcomplex)
  have hpoU := Subcomplex.unionJoin.isPushout (∂Δ[0] : (Δ[0] : SSet.{v}).Subcomplex)
    (∂Δ[k] : (Δ[k] : SSet.{v}).Subcomplex)
  have hbd0_empty : ¬ ((∂Δ[0] : SSet.{v})).Nonempty := fun ⟨z⟩ ↦ boundary_zero_isEmpty z
  have : IsIso (join.inr (∂Δ[0] : SSet.{v}) (Δ[k] : SSet.{v})) := join.isIso_inr hbd0_empty
  have : IsIso (join.inr (∂Δ[0] : SSet.{v}) (∂Δ[k] : SSet.{v})) := join.isIso_inr hbd0_empty
  let g₀_join : join Δ[0] (∂Δ[k] : SSet.{v}) ⟶ X := (coslice.homEquiv (g₀ ≫ FΩ.ι)).1
  have hg₀_inl : join.inl Δ[0] (∂Δ[k] : SSet.{v}) ≫ g₀_join = const b :=
    (coslice.homEquiv (g₀ ≫ FΩ.ι)).2
  have hg₀_inr : join.inr Δ[0] (∂Δ[k] : SSet.{v}) ≫ g₀_join = const b := by
    dsimp [g₀_join]
    rw [← coslice.comp_π, Category.assoc, fiber_ι_comp, comp_const]
  let fU_left : join (∂Δ[0] : SSet.{v}) Δ[k] ⟶ X := const b
  have hglueU : join.map ∂Δ[0].ι (𝟙 (∂Δ[k] : SSet.{v})) ≫ g₀_join =
      join.map (𝟙 (∂Δ[0] : SSet.{v})) ∂Δ[k].ι ≫ fU_left := by
    rw [← cancel_epi (join.inr (∂Δ[0] : SSet.{v}) (∂Δ[k] : SSet.{v})),
      join.inr_map_assoc, Category.id_comp, hg₀_inr, join.inr_map_assoc, comp_const, comp_const]
  let gU : (U : SSet.{v}) ⟶ X := hpoU.desc fU_left g₀_join hglueU.symm
  have hpre := preimage_unionJoin_boundary_boundary.{v} k
  let eBd : (∂Δ[0 + k + 1] : SSet.{v}) ⟶ (U : SSet.{v}) :=
    Subcomplex.lift (∂Δ[0 + k + 1].ι ≫ iso.inv) (by
      rintro ⟨n⟩ _ ⟨x, rfl⟩
      have hx : x.1 ∈ (U.preimage iso.inv).obj (op n) := by rw [hpre]; exact x.2
      exact hx)
  have heBd_ι : eBd ≫ U.ι = ∂Δ[0 + k + 1].ι ≫ iso.inv := Subcomplex.lift_ι _ _
  let g₀'' : (∂Δ[0 + k + 1] : SSet.{v}) ⟶ X := eBd ≫ gU
  let φΩ := g₀ ≫ (Subcomplex.topIso Ω).inv
  let φX := g₀'' ≫ (Subcomplex.topIso X).inv
  have hinr_U : join.inr (Δ[0] : SSet.{v}) Δ[k] =
      join.inr (∂Δ[0] : SSet.{v}) Δ[k] ≫
        Subcomplex.unionJoin.ι₁ ∂Δ[0] ∂Δ[k] ≫ U.ι := by
    rw [Subcomplex.unionJoin.ι₁_ι, join.inr_map, Category.id_comp]
  let rInr : (Δ[k] : SSet.{v}) ⟶ (∂Δ[0 + k + 1] : SSet.{v}) :=
    Subcomplex.lift (join.inr Δ[0] Δ[k] ≫ iso.hom) (by
      rintro ⟨n⟩ _ ⟨x, rfl⟩
      have hx : (iso.hom.app (op n) ((join.inr Δ[0] Δ[k]).app (op n) x)) ∈
          (U.preimage iso.inv).obj (op n) := by
        rw [Subcomplex.preimage_obj, Set.mem_preimage]
        have hhi := ConcreteCategory.congr_hom (NatTrans.congr_app iso.hom_inv_id (op n))
          ((join.inr Δ[0] Δ[k]).app (op n) x)
        have hmem : (join.inr Δ[0] Δ[k]).app (op n) x ∈ U.obj (op n) := by
          rw [hinr_U]
          exact ((join.inr (∂Δ[0] : SSet.{v}) Δ[k] ≫
            Subcomplex.unionJoin.ι₁ ∂Δ[0] ∂Δ[k]).app (op n) x).2
        simpa using hhi.symm ▸ hmem
      exact hpre ▸ hx)
  have hrInr_g : rInr ≫ g₀'' = const b := by
    dsimp [g₀'']
    have hcomp : rInr ≫ eBd = join.inr (∂Δ[0] : SSet.{v}) Δ[k] ≫
        Subcomplex.unionJoin.ι₁ ∂Δ[0] ∂Δ[k] := by
      rw [← cancel_mono U.ι, Category.assoc, heBd_ι, Subcomplex.lift_ι_assoc, Category.assoc,
        Iso.hom_inv_id, Category.comp_id, Category.assoc, Subcomplex.unionJoin.ι₁_ι,
        join.inr_map, Category.id_comp]
    rw [reassoc_of% hcomp, hpoU.inl_desc, comp_const]
  let rBd : join Δ[0] (∂Δ[k] : SSet.{v}) ⟶ (∂Δ[0 + k + 1] : SSet.{v}) :=
    Subcomplex.lift (join.map (𝟙 Δ[0]) ∂Δ[k].ι ≫ iso.hom) (by
      rintro ⟨n⟩ _ ⟨x, rfl⟩
      have hx : (iso.hom.app (op n) ((join.map (𝟙 Δ[0]) ∂Δ[k].ι).app (op n) x)) ∈
          (U.preimage iso.inv).obj (op n) := by
        rw [Subcomplex.preimage_obj, Set.mem_preimage]
        have hhi := ConcreteCategory.congr_hom (NatTrans.congr_app iso.hom_inv_id (op n))
          ((join.map (𝟙 Δ[0]) ∂Δ[k].ι).app (op n) x)
        have hmem : (join.map (𝟙 Δ[0]) ∂Δ[k].ι).app (op n) x ∈ U.obj (op n) := by
          rw [← Subcomplex.unionJoin.ι₂_ι ∂Δ[0] ∂Δ[k]]
          exact ((Subcomplex.unionJoin.ι₂ ∂Δ[0] ∂Δ[k]).app (op n) x).2
        simpa using hhi.symm ▸ hmem
      exact hpre ▸ hx)
  have hrBd_g : rBd ≫ g₀'' = g₀_join := by
    dsimp [g₀'']
    have hcomp : rBd ≫ eBd = Subcomplex.unionJoin.ι₂ ∂Δ[0] ∂Δ[k] := by
      rw [← cancel_mono U.ι, Category.assoc, heBd_ι, Subcomplex.lift_ι_assoc, Category.assoc,
        Iso.hom_inv_id, Category.comp_id, Subcomplex.unionJoin.ι₂_ι]
    rw [reassoc_of% hcomp, hpoU.inr_desc]
  have hrInl_eq : join.inl (Δ[0] : SSet.{v}) Δ[k] ≫ iso.hom =
      join.inl Δ[0] (∂Δ[k] : SSet.{v}) ≫ rBd ≫ ∂Δ[0 + k + 1].ι := by
    rw [Subcomplex.lift_ι, join.inl_map_assoc, Category.id_comp]
  have htoΩ (w : RelativeMorphism ∂Δ[0 + k + 1] ⊤ φX) :
      ∃ u : RelativeMorphism ∂Δ[k] ⊤ φΩ,
        iso.inv ≫ (coslice.homEquiv (u.map ≫ FΩ.ι)).1 = w.map := by
    let w' : join Δ[0] Δ[k] ⟶ X := iso.hom ≫ w.map
    have hw'_U : U.ι ≫ w' = gU := by
      let eBd_inv : (U : SSet.{v}) ⟶ (∂Δ[0 + k + 1] : SSet.{v}) :=
        Subcomplex.lift (U.ι ≫ iso.hom) (by
          rintro ⟨n⟩ _ ⟨x, rfl⟩
          have hx : (iso.hom.app (op n) x.1) ∈ (U.preimage iso.inv).obj (op n) := by
            rw [Subcomplex.preimage_obj, Set.mem_preimage]
            have hhi := ConcreteCategory.congr_hom (NatTrans.congr_app iso.hom_inv_id (op n)) x.1
            simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.id_app,
              types_id_apply] at hhi
            rw [hhi]; exact x.2
          exact hpre ▸ hx)
      have he_id : eBd_inv ≫ eBd = 𝟙 (U : SSet.{v}) := by
        rw [← cancel_mono U.ι, Category.id_comp, Category.assoc, heBd_ι,
          Subcomplex.lift_ι_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      have hcomm : eBd_inv ≫ ∂Δ[0 + k + 1].ι ≫ w.map = eBd_inv ≫ g₀'' := by
        rw [w.comm]; dsimp [φX]
        rw [Category.assoc, Category.assoc, Subcomplex.topIso_inv_ι, Category.comp_id]
      rw [← Category.assoc, Subcomplex.lift_ι] at hcomm
      simpa [w', g₀'', reassoc_of% he_id] using hcomm
    have hw'_inr : join.inr Δ[0] Δ[k] ≫ w' = const b := by
      rw [hinr_U, Category.assoc, Category.assoc, hw'_U, hpoU.inl_desc, comp_const]
    have hw'_inl : join.inl Δ[0] Δ[k] ≫ w' = const b := by
      dsimp [w']; rw [reassoc_of% hrInl_eq, w.comm]; dsimp [φX]
      rw [Category.assoc, Subcomplex.topIso_inv_ι, Category.comp_id, hrBd_g, hg₀_inl]
    let c_map : Δ[k] ⟶ coslice (const b : Δ[0] ⟶ X) := coslice.homEquiv.symm ⟨w', hw'_inl⟩
    have hc_le : Subcomplex.range c_map ≤ FΩ := by
      rw [range_le_fiber_iff, coslice.comp_π, Equiv.apply_symm_apply]; exact hw'_inr
    let u_map : Δ[k] ⟶ Ω := Subcomplex.lift c_map hc_le
    have hu_comm : ∂Δ[k].ι ≫ u_map = φΩ ≫ (⊤ : Ω.Subcomplex).ι := by
      dsimp [φΩ]
      rw [Category.assoc, Subcomplex.topIso_inv_ι, Category.comp_id, ← cancel_mono FΩ.ι,
        Category.assoc, Subcomplex.lift_ι]
      apply coslice.hom_ext
      rw [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply,
        ← Subcomplex.unionJoin.ι₂_ι ∂Δ[0] ∂Δ[k], Category.assoc, hw'_U, hpoU.inr_desc]
    refine ⟨⟨u_map, hu_comm⟩, ?_⟩
    rw [Subcomplex.lift_ι, Equiv.apply_symm_apply]
    dsimp [w']; rw [Iso.inv_hom_id_assoc]
  let toU (w : RelativeMorphism ∂Δ[0 + k + 1] ⊤ φX) : RelativeMorphism ∂Δ[k] ⊤ φΩ :=
    (htoΩ w).choose
  have htoU_spec (w : RelativeMorphism ∂Δ[0 + k + 1] ⊤ φX) :
      iso.inv ≫ (coslice.homEquiv ((toU w).map ≫ FΩ.ι)).1 = w.map :=
    (htoΩ w).choose_spec
  have hwell : ∀ (w₁ w₂ : RelativeMorphism ∂Δ[0 + k + 1] ⊤ φX),
      Nonempty (RelativeMorphism.Homotopy w₁ w₂) →
      (toU w₁).homotopyClass = (toU w₂).homotopyClass := by
    rintro w₁ w₂ ⟨H⟩
    let u := toU w₁
    let v := toU w₂
    let θ₁ : join (Δ[0] : SSet.{v}) (Δ[k] ⊗ Δ[1]) ⟶ Δ[0 + k + 1] :=
      join.map (𝟙 Δ[0]) (fst Δ[k] Δ[1]) ≫ iso.hom
    let θ₂ : join (Δ[0] : SSet.{v}) (Δ[k] ⊗ Δ[1]) ⟶ Δ[1] :=
      join.map (𝟙 Δ[0]) (snd Δ[k] Δ[1]) ≫ (join.stdSimplexIso 0 1).hom ≫
        SSet.stdSimplex.map (SimplexCategory.σ 0)
    let θ : join (Δ[0] : SSet.{v}) (Δ[k] ⊗ Δ[1]) ⟶ Δ[0 + k + 1] ⊗ Δ[1] :=
      lift θ₁ θ₂
    have hθ_inl : join.inl Δ[0] (Δ[k] ⊗ Δ[1]) ≫ θ ≫ H.h = const b := by
      have h1 : join.inl Δ[0] (Δ[k] ⊗ Δ[1]) ≫ θ =
          join.inl Δ[0] Δ[k] ≫ iso.hom ≫ ι₀ := by
        ext : 1
        · simp [θ, θ₁, join.inl_map_assoc, ι₀]
        · simp only [θ, θ₂, Category.assoc, join.inl_map_assoc, Category.id_comp, ι₀,
            lift_snd, comp_const]
          exact inl_stdSimplexIso_01_σ0
      rw [reassoc_of% h1, H.h₀, ← htoU_spec w₁, Iso.hom_inv_id_assoc]
      exact (coslice.homEquiv (u.map ≫ FΩ.ι)).2
    have hθ_inr : join.inr Δ[0] (Δ[k] ⊗ Δ[1]) ≫ θ ≫ H.h = const b := by
      have h1 : join.inr Δ[0] (Δ[k] ⊗ Δ[1]) ≫ θ =
          (rInr ▷ Δ[1]) ≫ (∂Δ[0 + k + 1].ι ▷ Δ[1]) := by
        rw [← comp_whiskerRight, Subcomplex.lift_ι]
        ext : 1
        · simp [θ, θ₁, join.inr_map_assoc, whiskerRight_fst_assoc]
        · simp only [θ, θ₂, Category.assoc, whiskerRight_snd]
          rw [lift_snd, join.inr_map_assoc, inr_stdSimplexIso_01_σ0, Category.comp_id]
      rw [reassoc_of% h1, H.rel]; dsimp [φX]
      rw [Category.assoc, Category.assoc, Subcomplex.topIso_inv_ι, Category.comp_id,
        whiskerRight_fst_assoc, hrInr_g, comp_const]
    let H_Ω : Δ[k] ⊗ Δ[1] ⟶ Ω :=
      Subcomplex.lift (coslice.homEquiv.symm ⟨θ ≫ H.h, hθ_inl⟩) (by
        rw [range_le_fiber_iff, coslice.comp_π, Equiv.apply_symm_apply]; exact hθ_inr)
    have hHΩ₀ : ι₀ ≫ H_Ω = u.map := by
      rw [← cancel_mono FΩ.ι, Category.assoc, Subcomplex.lift_ι]
      apply coslice.hom_ext
      rw [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply]
      have h1 : join.map (𝟙 Δ[0]) ι₀ ≫ θ = iso.hom ≫ ι₀ := by
        ext : 1
        · simp [θ, θ₁, ← join.map_comp_assoc, ι₀]
        · simp only [θ, θ₂, Category.assoc, ← join.map_comp_assoc, Category.id_comp, ι₀,
            lift_snd, comp_const]
          have hconst : (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[k] : SSet.{v}) ⟶ Δ[1]) =
              stdSimplex.isTerminalObj₀.from Δ[k] ≫ stdSimplex.δ (1 : Fin 2) := by
            apply yonedaEquiv.injective; refine stdSimplex.ext _ _ fun a ↦ rfl
          have hsplit : join.map (𝟙 (Δ[0] : SSet.{v}))
              (stdSimplex.isTerminalObj₀.from Δ[k] ≫ stdSimplex.δ (1 : Fin 2)) =
              join.map (𝟙 Δ[0]) (stdSimplex.isTerminalObj₀.from Δ[k]) ≫
                join.map (𝟙 Δ[0]) (stdSimplex.δ (1 : Fin 2)) := by
            rw [← join.map_comp, Category.id_comp]
          rw [hconst, hsplit, Category.assoc]
          have hδ : (join.stdSimplexIso.{v} 0 0).inv ≫
              join.map (𝟙 Δ[0]) (stdSimplex.δ (1 : Fin 2)) ≫ (join.stdSimplexIso 0 1).hom ≫
              SSet.stdSimplex.map (SimplexCategory.σ 0) =
              const (stdSimplex.obj₀Equiv.symm 0) := by
            apply yonedaEquiv.injective; refine stdSimplex.ext _ _ fun a ↦ ?_
            have hsrc : stdSimplex.δ (1 : Fin 2) ≫ (join.stdSimplexIso.{v} 0 0).inv ≫
                join.map (𝟙 Δ[0]) (stdSimplex.δ (1 : Fin 2)) ≫
                (join.stdSimplexIso 0 1).hom ≫ SSet.stdSimplex.map (SimplexCategory.σ 0) =
                const (stdSimplex.obj₀Equiv.symm 0) := by
              rw [reassoc_of% join.δ_one_comp_stdSimplexIso_inv, join.inl_map_assoc,
                Category.id_comp, inl_stdSimplexIso_01_σ0]
            have htgt : stdSimplex.δ (0 : Fin 2) ≫ (join.stdSimplexIso.{v} 0 0).inv ≫
                join.map (𝟙 Δ[0]) (stdSimplex.δ (1 : Fin 2)) ≫
                (join.stdSimplexIso 0 1).hom ≫ SSet.stdSimplex.map (SimplexCategory.σ 0) =
                const (stdSimplex.obj₀Equiv.symm 0) := by
              rw [reassoc_of% join.δ_zero_comp_stdSimplexIso_inv, join.inr_map_assoc,
                inr_stdSimplexIso_01_σ0, Category.comp_id]
              exact yonedaEquiv.injective (stdSimplex.ext _ _ fun z ↦ by fin_cases z; rfl)
            fin_cases a
            · simpa [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_apply,
                yonedaEquiv_const_apply] using
                congrArg (fun f : (Δ[0] : SSet.{v}) ⟶ Δ[1] ↦ yonedaEquiv f 0) hsrc
            · simpa [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_apply,
                yonedaEquiv_const_apply] using
                congrArg (fun f : (Δ[0] : SSet.{v}) ⟶ Δ[1] ↦ yonedaEquiv f 0) htgt
          have h2 : join.map (𝟙 Δ[0]) (stdSimplex.isTerminalObj₀.from Δ[k]) ≫
              (join.stdSimplexIso 0 0).hom ≫ (join.stdSimplexIso 0 0).inv ≫
              join.map (𝟙 Δ[0]) (stdSimplex.δ (1 : Fin 2)) ≫ (join.stdSimplexIso 0 1).hom ≫
              SSet.stdSimplex.map (SimplexCategory.σ 0) =
              const (stdSimplex.obj₀Equiv.symm 0) := by
            rw [hδ, comp_const, comp_const]
          simpa [Iso.hom_inv_id_assoc] using h2
      rw [reassoc_of% h1, H.h₀, ← htoU_spec w₁, Iso.hom_inv_id_assoc]
    have hHΩ_rel : (∂Δ[k].ι ▷ Δ[1]) ≫ H_Ω =
        fst (∂Δ[k] : SSet.{v}) Δ[1] ≫ φΩ ≫ (⊤ : Ω.Subcomplex).ι := by
      dsimp [φΩ]
      rw [Category.assoc, Subcomplex.topIso_inv_ι, Category.comp_id, ← cancel_mono FΩ.ι,
        Category.assoc, Subcomplex.lift_ι]
      apply coslice.hom_ext
      rw [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply, Category.assoc,
        coslice.homEquiv_comp_coe]
      have h1 : join.map (𝟙 Δ[0]) (∂Δ[k].ι ▷ Δ[1]) ≫ θ =
          lift (join.map (𝟙 Δ[0]) (fst (∂Δ[k] : SSet.{v}) Δ[1]) ≫ rBd)
            (join.map (𝟙 Δ[0]) (snd (∂Δ[k] : SSet.{v}) Δ[1]) ≫
              (join.stdSimplexIso 0 1).hom ≫ SSet.stdSimplex.map (SimplexCategory.σ 0)) ≫
            (∂Δ[0 + k + 1].ι ▷ Δ[1]) := by
        ext : 1
        · simp [θ, θ₁, rBd, ← join.map_comp_assoc, whiskerRight_fst]
        · simp [θ, θ₂, ← join.map_comp_assoc, whiskerRight_snd]
      rw [reassoc_of% h1, H.rel]; dsimp [φX]
      rw [Category.assoc, Category.assoc, Subcomplex.topIso_inv_ι, Category.comp_id,
        lift_fst_assoc, Category.assoc, hrBd_g]
    let w_rel : RelativeMorphism ∂Δ[k] ⊤ φΩ :=
      ⟨ι₁ ≫ H_Ω, by rw [← ι₁_comp_assoc, hHΩ_rel, ι₁_fst_assoc]⟩
    have huw : u.homotopyClass = w_rel.homotopyClass :=
      RelativeMorphism.Homotopy.eq ⟨H_Ω, hHΩ₀, rfl, hHΩ_rel⟩
    let μ₁ : join (Δ[1] : SSet.{v}) Δ[k] ⟶ Δ[0 + k + 1] :=
      join.map (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[k]) ≫ iso.hom
    let μ₂ : join (Δ[1] : SSet.{v}) Δ[k] ⟶ Δ[1] :=
      join.map (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[k]) ≫
        (join.stdSimplexIso 1 0).hom ≫ SSet.stdSimplex.map (SimplexCategory.σ 1)
    let μ : join (Δ[1] : SSet.{v}) Δ[k] ⟶ Δ[0 + k + 1] ⊗ Δ[1] := lift μ₁ μ₂
    have hμ_inl : join.inl Δ[1] Δ[k] ≫ μ ≫ H.h = const b := by
      have h1 : join.inl Δ[1] Δ[k] ≫ μ =
          lift (stdSimplex.isTerminalObj₀.from Δ[1] ≫
              join.inl Δ[0] (∂Δ[k] : SSet.{v}) ≫ rBd)
            (𝟙 Δ[1]) ≫ (∂Δ[0 + k + 1].ι ▷ Δ[1]) := by
        ext : 1
        · simp only [μ, μ₁, Category.assoc, whiskerRight_fst]
          rw [lift_fst, lift_fst_assoc, join.inl_map_assoc, Category.assoc, Category.assoc,
            ← hrInl_eq]
        · simp only [μ, μ₂, Category.assoc, join.inl_map_assoc, Category.id_comp,
            whiskerRight_snd, lift_snd]
          exact inl_stdSimplexIso_10_σ1
      rw [reassoc_of% h1, H.rel]; dsimp [φX]
      rw [Category.assoc, Category.assoc, Subcomplex.topIso_inv_ι, Category.comp_id,
        lift_fst_assoc, Category.assoc, Category.assoc, hrBd_g, hg₀_inl, comp_const]
    have hμ_inr : join.inr Δ[1] Δ[k] ≫ μ ≫ H.h = const b := by
      have h1 : join.inr Δ[1] Δ[k] ≫ μ =
          lift rInr (const (stdSimplex.obj₀Equiv.symm 1)) ≫
            (∂Δ[0 + k + 1].ι ▷ Δ[1]) := by
        ext : 1
        · simp [μ, μ₁, rInr, join.inr_map_assoc]
        · simp only [μ, μ₂, Category.assoc, join.inr_map_assoc, whiskerRight_snd, lift_snd]
          rw [inr_stdSimplexIso_10_σ1, comp_const]
      rw [reassoc_of% h1, H.rel]; dsimp [φX]
      rw [Category.assoc, Category.assoc, Subcomplex.topIso_inv_ι, Category.comp_id,
        lift_fst_assoc, hrInr_g]
    let Ψ : Δ[k] ⟶ LSpace b b (Δ[1] : SSet.{v}) :=
      Subcomplex.lift (coslice.homEquiv.symm ⟨μ ≫ H.h, hμ_inl⟩) (by
        rw [range_le_fiber_iff, coslice.comp_π, Equiv.apply_symm_apply]; exact hμ_inr)
    let p₀ : LSpace b b (Δ[1] : SSet.{v}) ⟶ Ω := LMap b b (stdSimplex.δ (1 : Fin 2))
    let p₁ : LSpace b b (Δ[1] : SSet.{v}) ⟶ Ω := LMap b b (stdSimplex.δ (0 : Fin 2))
    let cMap : Ω ⟶ LSpace b b (Δ[1] : SSet.{v}) :=
      LMap b b (stdSimplex.isTerminalObj₀.from Δ[1])
    have hc_p₀ : cMap ≫ p₀ = 𝟙 Ω := by
      rw [← cancel_mono FΩ.ι, Category.assoc, Category.id_comp, LMap_ι, LMap_ι_assoc]
      apply coslice.hom_ext
      rw [← Category.assoc, coslice.homEquiv_comp_map_coe, coslice.homEquiv_comp_map_coe,
        Category.comp_id, Category.comp_id, ← join.map_comp_assoc, Category.comp_id,
        stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ (1 : Fin 2) ≫
          stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[0]), join.map_id, Category.id_comp]
    have hc_p₁ : cMap ≫ p₁ = 𝟙 Ω := by
      rw [← cancel_mono FΩ.ι, Category.assoc, Category.id_comp, LMap_ι, LMap_ι_assoc]
      apply coslice.hom_ext
      rw [← Category.assoc, coslice.homEquiv_comp_map_coe, coslice.homEquiv_comp_map_coe,
        Category.comp_id, Category.comp_id, ← join.map_comp_assoc, Category.comp_id,
        stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ (0 : Fin 2) ≫
          stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[0]), join.map_id, Category.id_comp]
    have hΨ_p₀ : Ψ ≫ p₀ = w_rel.map := by
      rw [← cancel_mono FΩ.ι, Category.assoc, LMap_ι, Subcomplex.lift_ι_assoc]
      dsimp [w_rel]; rw [Category.assoc, Subcomplex.lift_ι]
      apply coslice.hom_ext
      rw [coslice.homEquiv_comp_map_coe, Equiv.apply_symm_apply, Category.comp_id,
        coslice.homEquiv_comp_coe, Equiv.apply_symm_apply, ← Category.assoc, ← Category.assoc]
      congr 1; ext : 1
      · simp [μ, μ₁, θ, θ₁, ← join.map_comp_assoc, ι₁,
          stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ (1 : Fin 2) ≫
            stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[0])]
      · simp only [μ, μ₂, θ, θ₂, Category.assoc, ← join.map_comp_assoc,
          Category.comp_id, Category.id_comp, ι₁, lift_snd]
        have hconst : (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[k] : SSet.{v}) ⟶ Δ[1]) =
            stdSimplex.isTerminalObj₀.from Δ[k] ≫ stdSimplex.δ (0 : Fin 2) := by
          apply yonedaEquiv.injective; refine stdSimplex.ext _ _ fun a ↦ rfl
        rw [hconst]
        have hL : join.map (stdSimplex.δ (1 : Fin 2)) (stdSimplex.isTerminalObj₀.from Δ[k]) ≫
            (join.stdSimplexIso 1 0).hom ≫ SSet.stdSimplex.map (SimplexCategory.σ 1) =
            join.map (𝟙 Δ[0]) (stdSimplex.isTerminalObj₀.from Δ[k]) ≫
              (join.stdSimplexIso 0 0).hom ≫ 𝟙 Δ[1] := by
          rw [← join_δ1_σ1_eq_id, Iso.hom_inv_id_assoc, ← join.map_comp_assoc,
            Category.id_comp, Category.comp_id]
        have hR : join.map (𝟙 Δ[0])
            (stdSimplex.isTerminalObj₀.from Δ[k] ≫ stdSimplex.δ (0 : Fin 2)) ≫
            (join.stdSimplexIso 0 1).hom ≫ SSet.stdSimplex.map (SimplexCategory.σ 0) =
            join.map (𝟙 Δ[0]) (stdSimplex.isTerminalObj₀.from Δ[k]) ≫
              (join.stdSimplexIso 0 0).hom ≫ 𝟙 Δ[1] := by
          rw [← join_δ0_σ0_eq_id, Iso.hom_inv_id_assoc, ← join.map_comp_assoc,
            Category.id_comp]
        exact hL.trans hR.symm
    have hΨ_p₁ : Ψ ≫ p₁ = v.map := by
      rw [← cancel_mono FΩ.ι, Category.assoc, LMap_ι, Subcomplex.lift_ι_assoc]
      apply coslice.hom_ext
      rw [coslice.homEquiv_comp_map_coe, Equiv.apply_symm_apply, Category.comp_id]
      have h1 : join.map (stdSimplex.δ (0 : Fin 2)) (𝟙 Δ[k]) ≫ μ = iso.hom ≫ ι₁ := by
        ext : 1
        · simp [μ, μ₁, ← join.map_comp_assoc, ι₁,
            stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ (0 : Fin 2) ≫
              stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[0])]
        · simp only [μ, μ₂, Category.assoc, ← join.map_comp_assoc, Category.comp_id,
            Category.id_comp, ι₁, lift_snd, comp_const]
          have hL :
              join.map (stdSimplex.δ (0 : Fin 2)) (stdSimplex.isTerminalObj₀.from Δ[k]) ≫
                (join.stdSimplexIso 1 0).hom ≫ SSet.stdSimplex.map (SimplexCategory.σ 1) =
              join.map (𝟙 Δ[0]) (stdSimplex.isTerminalObj₀.from Δ[k]) ≫
                (join.stdSimplexIso 0 0).hom ≫ const (stdSimplex.obj₀Equiv.symm 1) := by
            rw [← join_δ0_σ1_eq_const_one, Iso.hom_inv_id_assoc, ← join.map_comp_assoc,
              Category.id_comp, Category.comp_id]
          rw [hL, comp_const, comp_const]
      dsimp only
      rw [reassoc_of% h1, H.h₁, ← htoU_spec w₂, Iso.hom_inv_id_assoc]
    have hΨ_bd : ∂Δ[k].ι ≫ Ψ = g₀ ≫ cMap := by
      rw [← cancel_mono FΩ1.ι, Category.assoc, Subcomplex.lift_ι, Category.assoc, LMap_ι]
      apply coslice.hom_ext
      rw [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply, ← Category.assoc g₀,
        coslice.homEquiv_comp_map_coe, Category.comp_id]
      have h1 : join.map (𝟙 Δ[1]) ∂Δ[k].ι ≫ μ =
          lift (join.map (stdSimplex.isTerminalObj₀.from Δ[1])
              (𝟙 (∂Δ[k] : SSet.{v})) ≫ rBd)
            (join.map (𝟙 Δ[1]) (∂Δ[k].ι ≫ stdSimplex.isTerminalObj₀.from Δ[k]) ≫
              (join.stdSimplexIso 1 0).hom ≫ SSet.stdSimplex.map (SimplexCategory.σ 1)) ≫
            (∂Δ[0 + k + 1].ι ▷ Δ[1]) := by
        ext : 1
        · simp [μ, μ₁, rBd, ← join.map_comp_assoc]
        · simp [μ, μ₂, ← join.map_comp_assoc]
      dsimp only
      rw [reassoc_of% h1, H.rel]; dsimp [φX]
      rw [Category.assoc, Category.assoc, Subcomplex.topIso_inv_ι, Category.comp_id,
        lift_fst_assoc, Category.assoc, hrBd_g]
    let A_bd : ((Δ[k] : SSet.{v}) ⊗ Δ[1]).Subcomplex := ∂Δ[k].unionProd ∂Δ[1]
    have hpoA := Subcomplex.unionProd.isPushout ∂Δ[k] ∂Δ[1]
    have hpoB1 := isPushout_whiskerLeft (Δ[k] : SSet.{v}) boundaryOne_isPushout.{v}
    have hpoB1_bd := isPushout_whiskerLeft (∂Δ[k] : SSet.{v}) boundaryOne_isPushout.{v}
    have hhom_empty : ∀ (Z W : SSet.{v})
        (f₁ f₂ : Z ⊗ ⊥_ SSet.{v} ⟶ W), f₁ = f₂ := by
      intro Z W f₁ f₂
      have hempty : ∀ n, IsEmpty ((⊥_ SSet.{v}).obj n) := fun n ↦
        ⟨fun z ↦ boundary_zero_isEmpty ((initial.to (∂Δ[0] : SSet.{v})).app n z)⟩
      ext n x; exact (hempty n).elim x.2
    let fB1 : Δ[k] ⊗ (∂Δ[1] : SSet.{v}) ⟶ LSpace b b (Δ[1] : SSet.{v}) :=
      hpoB1.desc (fst Δ[k] Δ[0] ≫ Ψ) (fst Δ[k] Δ[0] ≫ v.map ≫ cMap) (hhom_empty _ _ _ _)
    let fBd : (∂Δ[k] : SSet.{v}) ⊗ Δ[1] ⟶ LSpace b b (Δ[1] : SSet.{v}) :=
      fst (∂Δ[k] : SSet.{v}) Δ[1] ≫ g₀ ≫ cMap
    have hglue : (∂Δ[k].ι ▷ (∂Δ[1] : SSet.{v})) ≫ fB1 =
        ((∂Δ[k] : SSet.{v}) ◁ ∂Δ[1].ι) ≫ fBd := by
      apply hpoB1_bd.hom_ext
      · rw [← Category.assoc, whisker_exchange, Category.assoc, hpoB1.inl_desc,
          whiskerRight_fst_assoc, hΨ_bd, whiskerLeft_fst_assoc, whiskerLeft_fst_assoc]
      · rw [← Category.assoc, whisker_exchange, Category.assoc, hpoB1.inr_desc,
          whiskerRight_fst_assoc, v.comm_assoc]
        dsimp [φΩ]
        rw [Category.assoc, Subcomplex.topIso_inv_ι_assoc, whiskerLeft_fst_assoc,
          whiskerLeft_fst_assoc]
    let topMap : (A_bd : SSet.{v}) ⟶ LSpace b b (Δ[1] : SSet.{v}) := hpoA.desc fB1 fBd hglue
    have hsq : CommSq topMap A_bd.ι p₁ (fst Δ[k] Δ[1] ≫ v.map) := ⟨hpoA.hom_ext
      (by
        rw [hpoA.inl_desc_assoc, Subcomplex.unionProd.ι₁_ι_assoc]
        apply hpoB1.hom_ext
        · rw [hpoB1.inl_desc_assoc, Category.assoc, hΨ_p₁, whiskerLeft_fst_assoc,
            whiskerLeft_fst_assoc]
        · rw [hpoB1.inr_desc_assoc, Category.assoc, Category.assoc, hc_p₁, Category.comp_id,
            whiskerLeft_fst_assoc, whiskerLeft_fst_assoc])
      (by
        rw [hpoA.inr_desc_assoc, Subcomplex.unionProd.ι₂_ι_assoc]
        dsimp [fBd]
        rw [Category.assoc, Category.assoc, hc_p₁, Category.comp_id, whiskerRight_fst_assoc,
          v.comm]; dsimp [φΩ]
        rw [Category.assoc, Subcomplex.topIso_inv_ι, Category.comp_id])⟩
    have : HasLiftingProperty A_bd.ι p₁ :=
      rlp_monomorphisms_LMap_of_rightAnodyne b b (stdSimplex.δ (0 : Fin 2))
        rightAnodyneExtensions_stdSimplex_δ_zero A_bd.ι inferInstance
    let L : Δ[k] ⊗ Δ[1] ⟶ LSpace b b (Δ[1] : SSet.{v}) := hsq.lift
    have hδ₁ := δ_one_eq_const_zero.{v}
    have hδ₀ := δ_zero_eq_const_one.{v}
    have hi₀_ι : boundaryOneI₀.{v} ≫ ∂Δ[1].ι = stdSimplex.δ (1 : Fin 2) :=
      Subcomplex.lift_ι _ _
    have hi₁_ι : boundaryOneI₁.{v} ≫ ∂Δ[1].ι = stdSimplex.δ (0 : Fin 2) :=
      Subcomplex.lift_ι _ _
    have hwv : w_rel.homotopyClass = v.homotopyClass := RelativeMorphism.Homotopy.eq
      ⟨L ≫ p₀,
       by
         have hl : ι₀ = lift (𝟙 Δ[k]) (stdSimplex.isTerminalObj₀.from Δ[k]) ≫
             ((Δ[k] : SSet.{v}) ◁ boundaryOneI₀) ≫
               Subcomplex.unionProd.ι₁ ∂Δ[k] ∂Δ[1] ≫ A_bd.ι := by
           rw [Subcomplex.unionProd.ι₁_ι, ← whiskerLeft_comp, hi₀_ι]
           ext : 1; · simp [ι₀]
           · simp only [ι₀, Category.assoc, lift_snd, whiskerLeft_snd, lift_snd_assoc]
             rw [hδ₁, comp_const]
         rw [reassoc_of% hl, hsq.fac_left_assoc, hpoA.inl_desc_assoc, hpoB1.inl_desc_assoc,
           Category.assoc, lift_fst_assoc, Category.id_comp, hΨ_p₀],
       by
         have hl : ι₁ = lift (𝟙 Δ[k]) (stdSimplex.isTerminalObj₀.from Δ[k]) ≫
             ((Δ[k] : SSet.{v}) ◁ boundaryOneI₁) ≫
               Subcomplex.unionProd.ι₁ ∂Δ[k] ∂Δ[1] ≫ A_bd.ι := by
           rw [Subcomplex.unionProd.ι₁_ι, ← whiskerLeft_comp, hi₁_ι]
           ext : 1; · simp [ι₁]
           · simp only [ι₁, Category.assoc, lift_snd, whiskerLeft_snd, lift_snd_assoc]
             rw [hδ₀, comp_const]
         rw [reassoc_of% hl, hsq.fac_left_assoc, hpoA.inl_desc_assoc, hpoB1.inr_desc_assoc,
           Category.assoc, lift_fst_assoc, Category.id_comp, Category.assoc, hc_p₀,
           Category.comp_id],
       by
         have hl : (∂Δ[k].ι ▷ Δ[1]) =
             Subcomplex.unionProd.ι₂ ∂Δ[k] ∂Δ[1] ≫ A_bd.ι :=
           (Subcomplex.unionProd.ι₂_ι ∂Δ[k] ∂Δ[1]).symm
         rw [reassoc_of% hl, hsq.fac_left_assoc, hpoA.inr_desc_assoc]
         dsimp [fBd, φΩ]
         rw [Category.assoc, Category.assoc, hc_p₀, Category.comp_id,
           Category.assoc, Subcomplex.topIso_inv_ι, Category.comp_id]⟩
    exact huw.trans hwv
  have : Small.{u} (Quot fun a b : RelativeMorphism ∂Δ[0 + k + 1] ⊤ φX ↦
      Nonempty (a.Homotopy b)) := hX (0 + k + 1) g₀''
  refine small_of_surjective (f := Quot.lift (fun w ↦ (toU w).homotopyClass) hwell) fun c ↦ ?_
  obtain ⟨u, rfl⟩ := RelativeMorphism.HomotopyClass.eq_homotopyClass c
  let w_map : Δ[0 + k + 1] ⟶ X := iso.inv ≫ (coslice.homEquiv (u.map ≫ FΩ.ι)).1
  have hw_comm : ∂Δ[0 + k + 1].ι ≫ w_map = φX ≫ (⊤ : X.Subcomplex).ι := by
    dsimp [w_map, φX, g₀'']
    rw [Category.assoc, Subcomplex.topIso_inv_ι, Category.comp_id, ← reassoc_of% heBd_ι]
    congr 1
    apply hpoU.hom_ext
    · rw [hpoU.inl_desc, Subcomplex.unionJoin.ι₁_ι_assoc]
      rw [← cancel_epi (join.inr (∂Δ[0] : SSet.{v}) Δ[k]), join.inr_map_assoc,
        Category.id_comp, comp_const, ← coslice.comp_π, Category.assoc, fiber_ι_comp,
        comp_const]
    · rw [hpoU.inr_desc, Subcomplex.unionJoin.ι₂_ι_assoc, ← coslice.homEquiv_comp_coe,
        ← Category.assoc, u.comm]
      simp only [Category.assoc, Subcomplex.topIso_inv_ι_assoc]; rfl
  let w : RelativeMorphism ∂Δ[0 + k + 1] ⊤ φX := ⟨w_map, hw_comm⟩
  refine ⟨w.homotopyClass, ?_⟩
  change (toU w).homotopyClass = u.homotopyClass
  congr 1; apply RelativeMorphism.ext
  rw [← cancel_mono FΩ.ι]; apply coslice.hom_ext
  exact (cancel_epi iso.inv).1 (htoU_spec w)

end SmallRelHomotopy

end SSet
