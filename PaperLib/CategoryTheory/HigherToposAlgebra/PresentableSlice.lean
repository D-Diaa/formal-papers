module

public import PaperLib.CategoryTheory.HigherToposAlgebra.FiberHomotopy
public import PaperLib.CategoryTheory.HigherToposAlgebra.HigherFoundations
public import PaperLib.CategoryTheory.HigherToposAlgebra.PullbackSlice
public import PaperLib.CategoryTheory.HigherToposAlgebra.RelHomotopySmall
public import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom
public import TauCeti.AlgebraicTopology.SimplicialSet.PiZero

import PaperLib.AlgebraicTopology.Quasicategory.PointDiagram
import PaperLib.CategoryTheory.HigherToposAlgebra.CellPushout
import PaperLib.CategoryTheory.HigherToposAlgebra.JoinAssoc
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration
import TauCeti.AlgebraicTopology.SimplicialSet.Fiber
import TauCeti.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Smallness of Mapping Spaces and Generators in Pullback Slices

Smallness results for connected components of Kan fibrations, relative internal Homs over finite
simplicial sets, boundary mapping spaces into left mapping spaces of pullback slices
`C ×_D D_{/y}`, and small generating sets for pullback slices over presentable quasicategories.

## Main results

* `SSet.small_π₀_of_fibration`: a Kan fibration over a Kan complex with `u`-small `π₀` and
  `u`-small `π₀` on all fibers has `u`-small `π₀`.
* `SSet.small_π₀_ihomOver_of_finite`: for a finite `K` and a Kan fibration `p : E ⟶ B` whose
  fibers satisfy `HasSmallRelHomotopy.{u, v}`, `π₀ (ihomOver p g)` is `u`-small.
* `SSet.small_π₀_ihom_of_finite`: for a finite `K` and a Kan complex `X` with
  `HasSmallRelHomotopy.{u, v}`, `π₀ ((ihom K).obj X)` is `u`-small.
* `SSet.small_π₀_ihom_boundary_leftMappingSpace_pullback_slice`: in the pullback slice
  `E := C ×_D D_{/y}` of a map between locally `u`-small quasicategories, every boundary mapping
  space `(ihom ∂Δ[n]).obj (E.leftMappingSpace e₀ e₁)` has `u`-small `π₀`.
* `SSet.exists_small_generating_set_pullback_slice`: every `u`-small set `S ⊆ C _⦋0⦌` lifts to
  a `u`-small set `E_S ⊆ (C ×_D D_{/y}) _⦋0⦌` meeting every equivalence class over `S`.
-/

public section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

universe u v

namespace SSet

@[reassoc]
private lemma fiber_ι_comp {P B : SSet.{v}} (q : P ⟶ B) (x : B _⦋0⦌) :
    (fiber q x).ι ≫ q = const x := by
  rw [← range_le_fiber_iff]
  rintro _ _ ⟨z, rfl⟩
  exact z.2

private lemma mem_fiber_zero_iff {P B : SSet.{v}} (q : P ⟶ B) (x : B _⦋0⦌) (v : P _⦋0⦌) :
    v ∈ (fiber q x).obj (op ⦋0⦌) ↔ q.app (op ⦋0⦌) v = x := by
  rw [mem_fiber_iff]
  have h1 : (⦋0⦌ : SimplexCategory).const ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
  simp [h1]

private lemma fibration_of_isPullback {P Q E B : SSet.{v}}
    {fTop : P ⟶ E} {fLeft : P ⟶ Q} {fRight : E ⟶ B} {fBot : Q ⟶ B}
    (hpb : IsPullback fTop fLeft fRight fBot) [Fibration fRight] :
    Fibration fLeft :=
  (modelCategoryQuillen.fibration_iff fLeft).2
    ((MorphismProperty.rlp modelCategoryQuillen.J).of_isPullback hpb
      ((modelCategoryQuillen.fibration_iff fRight).1 inferInstance))

private lemma kanComplex_of_iso {X Y : SSet.{v}} (e : X ≅ Y) [KanComplex Y] : KanComplex X := by
  have hY : Fibration (stdSimplex.isTerminalObj₀.from Y) :=
    (isFibrant_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance
  have hpb : IsPullback e.hom (stdSimplex.isTerminalObj₀.from X)
      (stdSimplex.isTerminalObj₀.from Y) (𝟙 Δ[0]) :=
    IsPullback.of_horiz_isIso ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hX : Fibration (stdSimplex.isTerminalObj₀.from X) := fibration_of_isPullback hpb
  exact (isFibrant_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).2 hX

section FibrationPiZero

private lemma horn₁₀_ι_eq_const :
    (Λ[1, 0].ι : (Λ[1, 0] : SSet.{v}) ⟶ Δ[1]) = const (stdSimplex.obj₀Equiv.symm 0) := by
  ext ⟨n⟩ x
  induction n using SimplexCategory.rec with | _ m
  refine stdSimplex.ext _ _ fun t ↦ ?_
  obtain ⟨j, hj0, hnot⟩ := (mem_horn_iff_notMem_range x.1 0).1 x.2
  have hj1 : j = 1 := by fin_cases j <;> simp_all
  subst hj1
  have hxt : x.1 t ≠ 1 := fun h ↦ hnot ⟨t, h⟩
  change x.1 t = 0
  generalize x.1 t = a at hxt ⊢
  fin_cases a <;> simp_all

private lemma horn₁₁_ι_eq_const :
    (Λ[1, 1].ι : (Λ[1, 1] : SSet.{v}) ⟶ Δ[1]) = const (stdSimplex.obj₀Equiv.symm 1) := by
  ext ⟨n⟩ x
  induction n using SimplexCategory.rec with | _ m
  refine stdSimplex.ext _ _ fun t ↦ ?_
  obtain ⟨j, hj1, hnot⟩ := (mem_horn_iff_notMem_range x.1 1).1 x.2
  have hj0 : j = 0 := by fin_cases j <;> simp_all
  subst hj0
  have hxt : x.1 t ≠ 0 := fun h ↦ hnot ⟨t, h⟩
  change x.1 t = 1
  generalize x.1 t = a at hxt ⊢
  fin_cases a <;> simp_all

private lemma δ_one_eq_const_zero :
    (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) =
      const (stdSimplex.obj₀Equiv.symm 0) :=
  yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)

private lemma δ_zero_eq_const_one :
    (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) =
      const (stdSimplex.obj₀Equiv.symm 1) :=
  yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)

private lemma lift_edge_fibration {P Q : SSet.{v}} (r : P ⟶ Q) [Fibration r]
    {p₀ : P _⦋0⦌} {q₁ : Q _⦋0⦌} (e : Q.Edge (r.app (op ⦋0⦌) p₀) q₁) :
    ∃ (p₁ : P _⦋0⦌), r.app (op ⦋0⦌) p₁ = q₁ ∧ Nonempty (P.Edge p₀ p₁) := by
  have hrlp : HasLiftingProperty (Λ[1, 0].ι : (Λ[1, 0] : SSet.{v}) ⟶ Δ[1]) r :=
    (modelCategoryQuillen.fibration_iff r).1 inferInstance Λ[1, 0].ι
      ((MorphismProperty.iSup_iff _ _).2 ⟨0, MorphismProperty.ofHoms.mk 0⟩)
  have hcomm : (const p₀ : (Λ[1, 0] : SSet.{v}) ⟶ P) ≫ r =
      Λ[1, 0].ι ≫ yonedaEquiv.symm e.edge := by
    rw [const_comp, horn₁₀_ι_eq_const,
      ← comp_const (stdSimplex.isTerminalObj₀.from Λ[1, 0]) (stdSimplex.obj₀Equiv.symm 0),
      ← δ_one_eq_const_zero, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
      e.src_eq, yonedaEquiv_symm_zero, comp_const]
  have hsq : CommSq (const p₀ : (Λ[1, 0] : SSet.{v}) ⟶ P) Λ[1, 0].ι r
      (yonedaEquiv.symm e.edge) := ⟨hcomm⟩
  let L : (Δ[1] : SSet.{v}) ⟶ P := hsq.lift
  let e' : P _⦋1⦌ := yonedaEquiv L
  have hsrc : P.δ 1 e' = p₀ := by
    have h0 : (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{v}) _⦋0⦌) ∈
        (Λ[1, 0] : (Δ[1] : SSet.{v}).Subcomplex).obj (op ⦋0⦌) := by
      rw [mem_horn_iff_notMem_range]
      refine ⟨1, by decide, fun ⟨t, ht⟩ ↦ ?_⟩
      fin_cases t; exact absurd ht (by decide)
    let v0 : (Λ[1, 0] : SSet.{v}) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm 0, h0⟩
    have hιv0 : yonedaEquiv.symm v0 ≫ Λ[1, 0].ι = stdSimplex.δ (1 : Fin 2) := by
      rw [horn₁₀_ι_eq_const, comp_const, δ_one_eq_const_zero]
    apply yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← hιv0,
      Category.assoc, hsq.fac_left, comp_const, yonedaEquiv_symm_zero]
  have hr_tgt : r.app (op ⦋0⦌) (P.δ 0 e') = q₁ := by
    rw [δ_naturality_apply r 0 e']
    dsimp [e']
    rw [← yonedaEquiv_comp, hsq.fac_right, Equiv.apply_symm_apply, e.tgt_eq]
  exact ⟨P.δ 0 e', hr_tgt, ⟨Edge.mk e' hsrc rfl⟩⟩

/-- If `r : P ⟶ Q` is a Kan fibration over a Kan complex with `u`-small `π₀` and every fiber of
`r` has `u`-small `π₀`, then `P` has `u`-small `π₀`. -/
theorem small_π₀_of_fibration {P Q : SSet.{v}} (r : P ⟶ Q) [Fibration r] [KanComplex Q]
    [Small.{u} (π₀ Q)] (hfib : ∀ q : Q _⦋0⦌, Small.{u} (π₀ (fiber r q : SSet.{v}))) :
    Small.{u} (π₀ P) := by
  let I : Type u := Shrink.{u} (π₀ Q)
  let eI : I ≃ π₀ Q := (equivShrink (π₀ Q)).symm
  let rep : I → Q _⦋0⦌ := fun i ↦ (π₀.mk_surjective (eI i)).choose
  have hrep (i : I) : π₀.mk (rep i) = eI i := (π₀.mk_surjective (eI i)).choose_spec
  have hsmall_sig : Small.{u} (Σ i : I, π₀ (fiber r (rep i) : SSet.{v})) := by
    have := fun i : I ↦ hfib (rep i)
    infer_instance
  let Φ : (Σ i : I, π₀ (fiber r (rep i) : SSet.{v})) → π₀ P :=
    fun ⟨i, c⟩ ↦ mapπ₀ (fiber r (rep i)).ι c
  refine small_of_surjective (f := Φ) fun x ↦ ?_
  obtain ⟨p₀, rfl⟩ := π₀.mk_surjective x
  let i : I := eI.symm (π₀.mk (r.app (op ⦋0⦌) p₀))
  have hq : π₀.mk (r.app (op ⦋0⦌) p₀) = π₀.mk (rep i) := by
    rw [hrep i, Equiv.apply_symm_apply]
  obtain ⟨e⟩ := (π₀.mk_eq_mk_iff_nonempty_edge _ _).1 hq
  obtain ⟨p₁, hp₁, ⟨e'⟩⟩ := lift_edge_fibration r e
  refine ⟨⟨i, π₀.mk ⟨p₁, (mem_fiber_zero_iff _ _ _).2 hp₁⟩⟩, ?_⟩
  change π₀.mk p₁ = π₀.mk p₀
  exact (π₀.sound e').symm

end FibrationPiZero

section IhomOverSmall

private noncomputable def fiberOfIsPullbackIso {P Q E B : SSet.{v}}
    {fTop : P ⟶ E} {fLeft : P ⟶ Q} {fRight : E ⟶ B} {fBot : Q ⟶ B}
    (hpb : IsPullback fTop fLeft fRight fBot) (q : Q _⦋0⦌) :
    (fiber fLeft q : SSet.{v}) ≅ (fiber fRight (fBot.app (op ⦋0⦌) q) : SSet.{v}) where
  hom := Subcomplex.lift ((fiber fLeft q).ι ≫ fTop) (by
    rw [range_le_fiber_iff, Category.assoc, hpb.w, fiber_ι_comp_assoc, const_comp])
  inv := Subcomplex.lift
    (hpb.lift (fiber fRight (fBot.app (op ⦋0⦌) q)).ι (const q)
      (by rw [fiber_ι_comp, const_comp]))
    (by rw [range_le_fiber_iff, hpb.lift_snd])
  hom_inv_id := by
    rw [← cancel_mono (fiber fLeft q).ι, Category.id_comp, Category.assoc, Subcomplex.lift_ι]
    apply hpb.hom_ext
    · rw [Category.assoc, hpb.lift_fst, Subcomplex.lift_ι]
    · rw [Category.assoc, hpb.lift_snd, comp_const, fiber_ι_comp]
  inv_hom_id := by
    rw [← cancel_mono (fiber fRight (fBot.app (op ⦋0⦌) q)).ι, Category.id_comp,
      Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, hpb.lift_fst]

private lemma hasSmallRelHomotopy_of_iso {X Y : SSet.{v}} [KanComplex X] [KanComplex Y]
    (e : X ≅ Y) (hY : HasSmallRelHomotopy.{u, v} Y) : HasSmallRelHomotopy.{u, v} X :=
  hasSmallRelHomotopy_of_homotopyRetract e.hom e.inv
    (Homotopy.mk' (fst X Δ[1] ≫ 𝟙 X) (by simp) (by simp)) hY

private lemma hasSmallRelHomotopy_of_isEmpty {X : SSet.{v}} (hX : IsEmpty (X _⦋0⦌)) :
    HasSmallRelHomotopy.{u, v} X := by
  rw [hasSmallRelHomotopy_iff]
  intro k g₀
  have hemp : IsEmpty (RelativeMorphism ∂Δ[k] ⊤ (g₀ ≫ (Subcomplex.topIso X).inv)) :=
    ⟨fun r ↦ hX.false (r.map.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))⟩
  have : Subsingleton
      (RelativeMorphism.HomotopyClass ∂Δ[k] ⊤ (g₀ ≫ (Subcomplex.topIso X).inv)) :=
    ⟨fun a _ ↦ by
      obtain ⟨r, rfl⟩ := RelativeMorphism.HomotopyClass.eq_homotopyClass a
      exact (hemp.false r).elim⟩
  infer_instance

private noncomputable def ihomOverRes {K E B : SSet.{v}} (p : E ⟶ B) (g : K ⟶ B)
    (A : K.Subcomplex) :
    (ihomOver p g : SSet.{v}) ⟶ (ihomOver p (A.ι ≫ g) : SSet.{v}) :=
  ihomOver.homEquiv.symm
    ⟨(A.ι ▷ (ihomOver p g : SSet.{v})) ≫ (ihomOver.homEquiv (𝟙 _)).1, by
      rw [Category.assoc, (ihomOver.homEquiv (𝟙 _)).2, whiskerRight_fst_assoc]⟩

private lemma ihomOverRes_homEquiv_coe {K E B Z : SSet.{v}} (p : E ⟶ B) (g : K ⟶ B)
    (A : K.Subcomplex) (φ : Z ⟶ (ihomOver p g : SSet.{v})) :
    (ihomOver.homEquiv (φ ≫ ihomOverRes p g A)).1 =
      (A.ι ▷ Z) ≫ (ihomOver.homEquiv φ).1 := by
  rw [ihomOver.homEquiv_comp_coe, ihomOverRes, Equiv.apply_symm_apply]
  dsimp only
  rw [whisker_exchange_assoc, ← ihomOver.homEquiv_comp_coe, Category.comp_id]

private lemma ihomOverRes_app_zero_coe {K E B : SSet.{v}} (p : E ⟶ B) (g : K ⟶ B)
    (A : K.Subcomplex) (w : (ihomOver p g : SSet.{v}) _⦋0⦌) :
    (ihomOver.obj₀Equiv ((ihomOverRes p g A).app (op ⦋0⦌) w)).1 =
      A.ι ≫ (ihomOver.obj₀Equiv w).1 := by
  have h1 := ihomOverRes_homEquiv_coe p g A (yonedaEquiv.symm w)
  have h2 : (ihomOver.homEquiv (yonedaEquiv.symm w ≫ ihomOverRes p g A)).1 =
      fst (A : SSet.{v}) Δ[0] ≫
        (ihomOver.obj₀Equiv ((ihomOverRes p g A).app (op ⦋0⦌) w)).1 := by
    rw [yonedaEquiv_symm_comp, ihomOver.homEquiv_apply_coe, yonedaEquiv_symm_comp,
      ← ihomObjEquiv_apply, ihomOver.obj₀Equiv_apply_coe, fst_comp_ihomObj₀Equiv]; rfl
  have h3 : (ihomOver.homEquiv (yonedaEquiv.symm w)).1 =
      fst K Δ[0] ≫ (ihomOver.obj₀Equiv w).1 := by
    rw [ihomOver.homEquiv_apply_coe, yonedaEquiv_symm_comp, ← ihomObjEquiv_apply,
      ihomOver.obj₀Equiv_apply_coe, fst_comp_ihomObj₀Equiv]; rfl
  rw [h2, h3, whiskerRight_fst_assoc] at h1
  exact (cancel_epi (fst (A : SSet.{v}) Δ[0])).1 h1

private lemma fibration_ihomOverRes {K E B : SSet.{v}} (p : E ⟶ B) [Fibration p] (g : K ⟶ B)
    (A : K.Subcomplex) : Fibration (ihomOverRes p g A) := by
  rw [modelCategoryQuillen.fibration_iff]
  rintro _ _ _ hi
  obtain ⟨m, h⟩ := (MorphismProperty.iSup_iff _ _).1 hi
  cases h with | mk k =>
  refine ⟨fun {fTop fBot} hsq ↦ ?_⟩
  let t' : K ⊗ (Λ[m + 1, k] : SSet.{v}) ⟶ E := (ihomOver.homEquiv fTop).1
  let b' : (A : SSet.{v}) ⊗ Δ[m + 1] ⟶ E := (ihomOver.homEquiv fBot).1
  have ht' : t' ≫ p = fst K _ ≫ g := (ihomOver.homEquiv fTop).2
  have hb' : b' ≫ p = fst (A : SSet.{v}) _ ≫ A.ι ≫ g := (ihomOver.homEquiv fBot).2
  have hglue : (A.ι ▷ (Λ[m + 1, k] : SSet.{v})) ≫ t' =
      ((A : SSet.{v}) ◁ Λ[m + 1, k].ι) ≫ b' := by
    have h1 := congrArg (fun φ ↦ (ihomOver.homEquiv φ).1) hsq.w
    rw [ihomOverRes_homEquiv_coe, ihomOver.homEquiv_comp_coe] at h1
    exact h1
  let U := A.unionProd (Λ[m + 1, k] : (Δ[m + 1] : SSet.{v}).Subcomplex)
  have hpoU := Subcomplex.unionProd.isPushout A (Λ[m + 1, k] : (Δ[m + 1] : SSet.{v}).Subcomplex)
  let fU : (U : SSet.{v}) ⟶ E := hpoU.desc t' b' hglue
  have hfU_p : fU ≫ p = U.ι ≫ fst K Δ[m + 1] ≫ g := by
    apply hpoU.hom_ext
    · rw [hpoU.inl_desc_assoc, Subcomplex.unionProd.ι₁_ι_assoc, ht', whiskerLeft_fst_assoc]
    · rw [hpoU.inr_desc_assoc, Subcomplex.unionProd.ι₂_ι_assoc, hb', whiskerRight_fst_assoc]
  have han : anodyneExtensions U.ι :=
    anodyneExtensions_unionProd_ι A Λ[m + 1, k] (anodyneExtensions.horn_ι (n := m + 1) k)
  have : HasLiftingProperty U.ι p :=
    han _ ((modelCategoryQuillen.fibration_iff p).1 inferInstance)
  have hsqU : CommSq fU U.ι p (fst K Δ[m + 1] ≫ g) := ⟨hfU_p⟩
  let L : K ⊗ Δ[m + 1] ⟶ E := hsqU.lift
  refine ⟨⟨⟨ihomOver.homEquiv.symm ⟨L, hsqU.fac_right⟩, ?_, ?_⟩⟩⟩
  · apply ihomOver.homEquiv.injective; apply Subtype.ext
    rw [ihomOver.homEquiv_comp_coe, Equiv.apply_symm_apply]
    have h := Subcomplex.unionProd.ι₁ A Λ[m + 1, k] ≫= hsqU.fac_left
    rwa [Subcomplex.unionProd.ι₁_ι_assoc, hpoU.inl_desc] at h
  · apply ihomOver.homEquiv.injective; apply Subtype.ext
    rw [ihomOverRes_homEquiv_coe, Equiv.apply_symm_apply]
    have h := Subcomplex.unionProd.ι₂ A Λ[m + 1, k] ≫= hsqU.fac_left
    rwa [Subcomplex.unionProd.ι₂_ι_assoc, hpoU.inr_desc] at h

private def simplexContraction (n : ℕ) : (Δ[n] : SSet.{v}) ⊗ Δ[1] ⟶ Δ[n] where
  app := fun ⟨⟨m⟩⟩ ↦ ↾fun p ↦
    stdSimplex.objMk ⟨fun j ↦ if p.2 j = 0 then 0 else p.1 j, fun a b hab ↦ by
      dsimp only
      split_ifs with ha hb hb
      · exact le_rfl
      · exact Fin.zero_le _
      · have h1 : p.2 a = 1 := by generalize p.2 a = u at ha; fin_cases u <;> simp_all
        have hle := stdSimplex.monotone_apply p.2 hab
        dsimp only at hle
        rw [h1, hb] at hle
        exact absurd hle (by decide)
      · exact stdSimplex.monotone_apply p.1 hab⟩
  naturality := fun ⟨⟨m⟩⟩ ⟨⟨k⟩⟩ φ ↦ by
    ext p j
    rfl

private lemma ι₀_comp_simplexContraction (n : ℕ) :
    ι₀ ≫ simplexContraction.{v} n = const (stdSimplex.obj₀Equiv.symm 0) := by
  ext ⟨⟨m⟩⟩ x j
  rfl

private lemma ι₁_comp_simplexContraction (n : ℕ) :
    ι₁ ≫ simplexContraction.{v} n = 𝟙 (Δ[n] : SSet.{v}) := by
  ext ⟨⟨m⟩⟩ x j
  rfl

private lemma small_π₀_ihomOver_fiber_single_cell {K E B : SSet.{v}}
    (p : E ⟶ B) [Fibration p] (g : K ⟶ B)
    (hfib : ∀ b : B _⦋0⦌, HasSmallRelHomotopy.{u, v} (fiber p b : SSet.{v}))
    {n : ℕ} {A : K.Subcomplex} {φ_bd : (∂Δ[n] : SSet.{v}) ⟶ A}
    {φ_map : (Δ[n] : SSet.{v}) ⟶ K}
    (hpoK : IsPushout ∂Δ[n].ι φ_bd φ_map A.ι)
    (v₀ : (ihomOver p (A.ι ≫ g) : SSet.{v}) _⦋0⦌) :
    Small.{u} (π₀ (fiber (ihomOverRes p g A) v₀ : SSet.{v})) := by
  let res := ihomOverRes p g A
  let v₀_map : (A : SSet.{v}) ⟶ E := (ihomOver.obj₀Equiv v₀).1
  have hv₀_p : v₀_map ≫ p = A.ι ≫ g := (ihomOver.obj₀Equiv v₀).2
  let g_Δ : (Δ[n] : SSet.{v}) ⟶ B := φ_map ≫ g
  let E_Δ : SSet.{v} := Limits.pullback p g_Δ
  let p_Δ : E_Δ ⟶ Δ[n] := Limits.pullback.snd p g_Δ
  let π₁ : E_Δ ⟶ E := Limits.pullback.fst p g_Δ
  have hpb_Δ : IsPullback π₁ p_Δ p g_Δ := IsPullback.of_hasPullback p g_Δ
  have : Fibration p_Δ := fibration_of_isPullback hpb_Δ
  let F₀ : E_Δ.Subcomplex := fiber p_Δ (stdSimplex.obj₀Equiv.symm 0)
  have hF₀_small : HasSmallRelHomotopy.{u, v} (F₀ : SSet.{v}) :=
    hasSmallRelHomotopy_of_iso (fiberOfIsPullbackIso hpb_Δ (stdSimplex.obj₀Equiv.symm 0))
      (hfib (g_Δ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
  let H_B : (Δ[n] : SSet.{v}) ⊗ Δ[1] ⟶ Δ[n] := simplexContraction n
  have hHB₀ : ι₀ ≫ H_B = const (stdSimplex.obj₀Equiv.symm 0) :=
    ι₀_comp_simplexContraction n
  have hHB₁ : ι₁ ≫ H_B = 𝟙 Δ[n] := ι₁_comp_simplexContraction n
  have hhorn1 : (E_Δ ◁ Λ[1, 1].ι) = fst E_Δ (Λ[1, 1] : SSet.{v}) ≫ ι₁ := by
    ext : 1
    · simp [ι₁]
    · simp only [ι₁, Category.assoc, whiskerLeft_snd, lift_snd, horn₁₁_ι_eq_const,
        comp_const]
  have han1 : anodyneExtensions (E_Δ ◁ (Λ[1, 1].ι : (Λ[1, 1] : SSet.{v}) ⟶ Δ[1])) :=
    anodyneExtensions.whiskerLeft (anodyneExtensions.horn_ι (n := 1) 1) E_Δ
  have : HasLiftingProperty (E_Δ ◁ (Λ[1, 1].ι : (Λ[1, 1] : SSet.{v}) ⟶ Δ[1])) p_Δ :=
    han1 _ ((modelCategoryQuillen.fibration_iff p_Δ).1 inferInstance)
  have hsqH : CommSq (fst E_Δ (Λ[1, 1] : SSet.{v})) (E_Δ ◁ Λ[1, 1].ι) p_Δ
      ((p_Δ ▷ Δ[1]) ≫ H_B) := ⟨by
    rw [hhorn1, Category.assoc, ι₁_comp_assoc, hHB₁, Category.comp_id]⟩
  let H : E_Δ ⊗ Δ[1] ⟶ E_Δ := hsqH.lift
  have hH₁ : ι₁ ≫ H = 𝟙 E_Δ := by
    have hv1_mem : (stdSimplex.obj₀Equiv.symm (1 : Fin 2) : (Δ[1] : SSet.{v}) _⦋0⦌) ∈
        (Λ[1, 1] : (Δ[1] : SSet.{v}).Subcomplex).obj (op ⦋0⦌) := by
      rw [mem_horn_iff_notMem_range]
      refine ⟨0, by decide, fun ⟨t, ht⟩ ↦ ?_⟩
      fin_cases t; exact absurd ht (by decide)
    let v1 : (Λ[1, 1] : SSet.{v}) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm 1, hv1_mem⟩
    have hfac := lift (𝟙 E_Δ) (const v1) ≫= hsqH.fac_left
    have hl : lift (𝟙 E_Δ) (const v1) ≫ (E_Δ ◁ Λ[1, 1].ι) = ι₁ := by
      ext : 1; · simp [ι₁]
      · simp only [ι₁, Category.assoc, whiskerLeft_snd, lift_snd, horn₁₁_ι_eq_const,
          comp_const]
    rw [← Category.assoc, hl, lift_fst] at hfac
    exact hfac
  have hHp : H ≫ p_Δ = (p_Δ ▷ Δ[1]) ≫ H_B := hsqH.fac_right
  let ψ : E_Δ ⟶ E_Δ := ι₀ ≫ H
  have hψp : ψ ≫ p_Δ = const (stdSimplex.obj₀Equiv.symm 0) := by
    dsimp [ψ]; rw [Category.assoc, hHp, ι₀_comp_assoc, hHB₀, comp_const]
  let ψ_F : E_Δ ⟶ (F₀ : SSet.{v}) :=
    Subcomplex.lift ψ (by rw [range_le_fiber_iff]; exact hψp)
  have hψ_F_ι : ψ_F ≫ F₀.ι = ψ := Subcomplex.lift_ι _ _
  let u_bd : (∂Δ[n] : SSet.{v}) ⟶ E_Δ :=
    Limits.pullback.lift (φ_bd ≫ v₀_map) ∂Δ[n].ι (by
      rw [Category.assoc, hv₀_p, ← Category.assoc, ← hpoK.w, Category.assoc])
  have hu_bd_p : u_bd ≫ p_Δ = ∂Δ[n].ι := Limits.pullback.lift_snd _ _ _
  have hu_bd_π₁ : u_bd ≫ π₁ = φ_bd ≫ v₀_map := Limits.pullback.lift_fst _ _ _
  let φF : (∂Δ[n] : SSet.{v}) ⟶ (⊤ : (F₀ : SSet.{v}).Subcomplex) :=
    (u_bd ≫ ψ_F) ≫ (Subcomplex.topIso (F₀ : SSet.{v})).inv
  have := (hasSmallRelHomotopy_iff _).1 hF₀_small n (u_bd ≫ ψ_F)
  let liftW (w : (fiber res v₀ : SSet.{v}) _⦋0⦌) : (Δ[n] : SSet.{v}) ⟶ E_Δ :=
    Limits.pullback.lift (φ_map ≫ (ihomOver.obj₀Equiv w.1).1) (𝟙 Δ[n]) (by
      rw [Category.assoc, (ihomOver.obj₀Equiv w.1).2, Category.id_comp])
  have hliftW_p (w : (fiber res v₀ : SSet.{v}) _⦋0⦌) : liftW w ≫ p_Δ = 𝟙 Δ[n] :=
    Limits.pullback.lift_snd _ _ _
  have hliftW_π₁ (w : (fiber res v₀ : SSet.{v}) _⦋0⦌) :
      liftW w ≫ π₁ = φ_map ≫ (ihomOver.obj₀Equiv w.1).1 :=
    Limits.pullback.lift_fst _ _ _
  have hliftW_bd (w : (fiber res v₀ : SSet.{v}) _⦋0⦌) : ∂Δ[n].ι ≫ liftW w = u_bd := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, hliftW_π₁, hu_bd_π₁, ← Category.assoc, hpoK.w, Category.assoc]
      have hwv : A.ι ≫ (ihomOver.obj₀Equiv w.1).1 = v₀_map := by
        rw [← ihomOverRes_app_zero_coe p g A w.1]
        have hres : res.app (op ⦋0⦌) w.1 = v₀ := (mem_fiber_zero_iff _ _ _).1 w.2
        exact congrArg (fun z ↦ (ihomOver.obj₀Equiv z).1) hres
      rw [hwv]
    · rw [Category.assoc, hliftW_p, hu_bd_p, Category.comp_id]
  let toRel (w : (fiber res v₀ : SSet.{v}) _⦋0⦌) : RelativeMorphism ∂Δ[n] ⊤ φF :=
    ⟨liftW w ≫ ψ_F, by
      rw [← Category.assoc, hliftW_bd]; dsimp [φF]
      simp only [Category.assoc, Subcomplex.topIso_inv_ι, Category.comp_id]⟩
  have hwell : ∀ (w₁ w₂ : (fiber res v₀ : SSet.{v}) _⦋0⦌),
      (fiber res v₀ : SSet.{v}).Edge w₁ w₂ →
        (toRel w₁).homotopyClass = (toRel w₂).homotopyClass := by
    intro w₁ w₂ e
    let e_map : (Δ[1] : SSet.{v}) ⟶ (ihomOver p g : SSet.{v}) :=
      yonedaEquiv.symm e.edge ≫ (fiber res v₀).ι
    let h_K : K ⊗ Δ[1] ⟶ E := (ihomOver.homEquiv e_map).1
    have hh_K_p : h_K ≫ p = fst K Δ[1] ≫ g := (ihomOver.homEquiv e_map).2
    have hh_K_A : (A.ι ▷ Δ[1]) ≫ h_K = fst (A : SSet.{v}) Δ[1] ≫ v₀_map := by
      have hres_e : e_map ≫ res = const v₀ := by
        dsimp [e_map]; rw [Category.assoc, fiber_ι_comp, comp_const]
      have h1 := ihomOverRes_homEquiv_coe p g A e_map
      rw [hres_e] at h1
      have hconst : (ihomOver.homEquiv (const v₀ : Δ[1] ⟶ ihomOver p (A.ι ≫ g))).1 =
          fst (A : SSet.{v}) Δ[1] ≫ v₀_map := by
        rw [← comp_const (stdSimplex.isTerminalObj₀.from Δ[1]), ihomOver.homEquiv_comp_coe,
          ← yonedaEquiv_symm_zero, ihomOver.homEquiv_apply_coe, yonedaEquiv_symm_comp,
          ← ihomObjEquiv_apply]
        change ((A : SSet.{v}) ◁ stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          ihomObjEquiv (A : SSet.{v}) E v₀.1 = _
        rw [← fst_comp_ihomObj₀Equiv, whiskerLeft_fst_assoc, ← ihomOver.obj₀Equiv_apply_coe]
      exact h1.symm.trans hconst
    have hh_K_end (i : Fin 2) (w : (fiber res v₀ : SSet.{v}) _⦋0⦌)
        (hi : (fiber res v₀ : SSet.{v}).δ i e.edge = w) :
        (K ◁ stdSimplex.δ i) ≫ h_K = fst K Δ[0] ≫ (ihomOver.obj₀Equiv w.1).1 := by
      rw [← ihomOver.homEquiv_comp_coe]
      have hδ : stdSimplex.δ i ≫ e_map = yonedaEquiv.symm w.1 := by
        dsimp [e_map]
        rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, hi, yonedaEquiv_symm_comp]
        rfl
      rw [hδ, ihomOver.homEquiv_apply_coe, yonedaEquiv_symm_comp, ← ihomObjEquiv_apply,
        ihomOver.obj₀Equiv_apply_coe, fst_comp_ihomObj₀Equiv]; rfl
    have hh_K_0 :
        ι₀ ≫ ((φ_map ▷ Δ[1]) ≫ h_K) = φ_map ≫ (ihomOver.obj₀Equiv w₁.1).1 := by
      have hι0 : ι₀ = lift (𝟙 Δ[n]) (stdSimplex.isTerminalObj₀.from Δ[n]) ≫
          (Δ[n] ◁ stdSimplex.δ (1 : Fin 2)) := by
        ext : 1; · simp [ι₀]
        · simp only [ι₀, Category.assoc, whiskerLeft_snd, lift_snd, δ_one_eq_const_zero,
            comp_const]
      rw [hι0, Category.assoc, whisker_exchange_assoc, hh_K_end 1 w₁ e.src_eq,
        whiskerRight_fst_assoc, lift_fst_assoc, Category.id_comp]
    have hh_K_1 :
        ι₁ ≫ ((φ_map ▷ Δ[1]) ≫ h_K) = φ_map ≫ (ihomOver.obj₀Equiv w₂.1).1 := by
      have hι1 : ι₁ = lift (𝟙 Δ[n]) (stdSimplex.isTerminalObj₀.from Δ[n]) ≫
          (Δ[n] ◁ stdSimplex.δ (0 : Fin 2)) := by
        ext : 1; · simp [ι₁]
        · simp only [ι₁, Category.assoc, whiskerLeft_snd, lift_snd, δ_zero_eq_const_one,
            comp_const]
      rw [hι1, Category.assoc, whisker_exchange_assoc, hh_K_end 0 w₂ e.tgt_eq,
        whiskerRight_fst_assoc, lift_fst_assoc, Category.id_comp]
    let h_Δ : (Δ[n] : SSet.{v}) ⊗ Δ[1] ⟶ E_Δ :=
      Limits.pullback.lift ((φ_map ▷ Δ[1]) ≫ h_K) (fst Δ[n] Δ[1]) (by
        rw [Category.assoc, hh_K_p, whiskerRight_fst_assoc])
    have hh_Δ_0 : ι₀ ≫ h_Δ = liftW w₁ := by
      apply Limits.pullback.hom_ext
      · rw [Category.assoc, Limits.pullback.lift_fst, hliftW_π₁, hh_K_0]
      · rw [Category.assoc, Limits.pullback.lift_snd, hliftW_p, ι₀_fst]
    have hh_Δ_1 : ι₁ ≫ h_Δ = liftW w₂ := by
      apply Limits.pullback.hom_ext
      · rw [Category.assoc, Limits.pullback.lift_fst, hliftW_π₁, hh_K_1]
      · rw [Category.assoc, Limits.pullback.lift_snd, hliftW_p, ι₁_fst]
    have hh_Δ_rel :
        (∂Δ[n].ι ▷ Δ[1]) ≫ h_Δ = fst (∂Δ[n] : SSet.{v}) Δ[1] ≫ u_bd := by
      apply Limits.pullback.hom_ext
      · rw [Category.assoc, Limits.pullback.lift_fst, ← comp_whiskerRight_assoc, hpoK.w,
          comp_whiskerRight_assoc, hh_K_A, whiskerRight_fst_assoc, Category.assoc, hu_bd_π₁]
      · rw [Category.assoc, Limits.pullback.lift_snd, Category.assoc, hu_bd_p, whiskerRight_fst]
    exact RelativeMorphism.Homotopy.eq
      ⟨h_Δ ≫ ψ_F, by rw [reassoc_of% hh_Δ_0], by rw [reassoc_of% hh_Δ_1], by
        rw [reassoc_of% hh_Δ_rel]; dsimp [φF]
        simp only [Category.assoc, Subcomplex.topIso_inv_ι, Category.comp_id]⟩
  let Φ : π₀ (fiber res v₀ : SSet.{v}) → RelativeMorphism.HomotopyClass ∂Δ[n] ⊤ φF :=
    π₀.lift (fun w ↦ (toRel w).homotopyClass) hwell
  refine small_of_injective (f := Φ) fun c₁ c₂ hEq ↦ ?_
  obtain ⟨w₁, rfl⟩ := π₀.mk_surjective c₁
  obtain ⟨w₂, rfl⟩ := π₀.mk_surjective c₂
  obtain ⟨K_F⟩ := exists_relHomotopy_of_homotopyClass_eq hEq
  have hK₀ : ι₀ ≫ (K_F.h ≫ F₀.ι) = liftW w₁ ≫ ψ := by
    rw [reassoc_of% K_F.h₀]; dsimp [toRel]; rw [Category.assoc, hψ_F_ι]
  have hK₁ : ι₁ ≫ (K_F.h ≫ F₀.ι) = liftW w₂ ≫ ψ := by
    rw [reassoc_of% K_F.h₁]; dsimp [toRel]; rw [Category.assoc, hψ_F_ι]
  have hKrel : (∂Δ[n].ι ▷ Δ[1]) ≫ (K_F.h ≫ F₀.ι) =
      fst (∂Δ[n] : SSet.{v}) Δ[1] ≫ ∂Δ[n].ι ≫ liftW w₁ ≫ ψ := by
    rw [reassoc_of% K_F.rel, ← Category.assoc ∂Δ[n].ι, hliftW_bd]
    dsimp [φF]
    simp only [Category.assoc, Subcomplex.topIso_inv_ι_assoc, hψ_F_ι]
  have hKp : (K_F.h ≫ F₀.ι) ≫ p_Δ = fst Δ[n] Δ[1] ≫ 𝟙 Δ[n] ≫ ι₀ ≫ H_B := by
    rw [Category.assoc, fiber_ι_comp, Category.id_comp, hHB₀, comp_const, comp_const]
  obtain ⟨L, hL₀, hL₁, hLrel, hLp⟩ :=
    boxLift_relHomotopy p_Δ n (𝟙 Δ[n]) H_B hHB₁ ψ H
      rfl hH₁ hHp (by rw [hliftW_bd, hliftW_bd]) (hliftW_p w₁) (hliftW_p w₂)
      (K_F.h ≫ F₀.ι) hK₀ hK₁ hKrel hKp
  have hpoK1 : IsPushout (∂Δ[n].ι ▷ (Δ[1] : SSet.{v})) (φ_bd ▷ Δ[1]) (φ_map ▷ Δ[1])
      (A.ι ▷ Δ[1]) :=
    hpoK.map (MonoidalCategory.tensorRight Δ[1])
  have hglueK : (∂Δ[n].ι ▷ Δ[1]) ≫ (L ≫ π₁) =
      (φ_bd ▷ Δ[1]) ≫ (fst (A : SSet.{v}) Δ[1] ≫ v₀_map) := by
    rw [reassoc_of% hLrel, ← Category.assoc ∂Δ[n].ι, hliftW_bd, hu_bd_π₁,
      whiskerRight_fst_assoc]
  let h_K : K ⊗ Δ[1] ⟶ E :=
    hpoK1.desc (L ≫ π₁) (fst (A : SSet.{v}) Δ[1] ≫ v₀_map) hglueK
  have hh_K_p : h_K ≫ p = fst K Δ[1] ≫ g := by
    apply hpoK1.hom_ext
    · rw [hpoK1.inl_desc_assoc, Category.assoc, hpb_Δ.w, reassoc_of% hLp,
        whiskerRight_fst_assoc]
    · rw [hpoK1.inr_desc_assoc, Category.assoc, hv₀_p, whiskerRight_fst_assoc]
  let e_ov : Δ[1] ⟶ (ihomOver p g : SSet.{v}) := ihomOver.homEquiv.symm ⟨h_K, hh_K_p⟩
  have he_res : e_ov ≫ res = const v₀ := by
    apply ihomOver.homEquiv.injective; apply Subtype.ext
    rw [ihomOverRes_homEquiv_coe]
    dsimp [e_ov]; rw [Equiv.apply_symm_apply, hpoK1.inr_desc]
    rw [← comp_const (stdSimplex.isTerminalObj₀.from Δ[1]), ihomOver.homEquiv_comp_coe,
      ← yonedaEquiv_symm_zero, ihomOver.homEquiv_apply_coe, yonedaEquiv_symm_comp,
      ← ihomObjEquiv_apply]
    change _ = ((A : SSet.{v}) ◁ stdSimplex.isTerminalObj₀.from Δ[1]) ≫
      ihomObjEquiv (A : SSet.{v}) E v₀.1
    rw [← fst_comp_ihomObj₀Equiv, whiskerLeft_fst_assoc, ← ihomOver.obj₀Equiv_apply_coe]
  let e_fib : Δ[1] ⟶ (fiber res v₀ : SSet.{v}) :=
    Subcomplex.lift e_ov (by rw [range_le_fiber_iff]; exact he_res)
  have hsrc_K : ι₀ ≫ h_K = (ihomOver.obj₀Equiv w₁.1).1 := by
    apply hpoK.hom_ext
    · rw [← ι₀_comp_assoc, hpoK1.inl_desc, reassoc_of% hL₀, hliftW_π₁]
    · rw [← ι₀_comp_assoc, hpoK1.inr_desc, ι₀_fst_assoc]
      have hres : res.app (op ⦋0⦌) w₁.1 = v₀ := (mem_fiber_zero_iff _ _ _).1 w₁.2
      rw [← ihomOverRes_app_zero_coe p g A w₁.1]
      exact (congrArg (fun z ↦ (ihomOver.obj₀Equiv z).1) hres).symm
  have htgt_K : ι₁ ≫ h_K = (ihomOver.obj₀Equiv w₂.1).1 := by
    apply hpoK.hom_ext
    · rw [← ι₁_comp_assoc, hpoK1.inl_desc, reassoc_of% hL₁, hliftW_π₁]
    · rw [← ι₁_comp_assoc, hpoK1.inr_desc, ι₁_fst_assoc]
      have hres : res.app (op ⦋0⦌) w₂.1 = v₀ := (mem_fiber_zero_iff _ _ _).1 w₂.2
      rw [← ihomOverRes_app_zero_coe p g A w₂.1]
      exact (congrArg (fun z ↦ (ihomOver.obj₀Equiv z).1) hres).symm
  have hend (i : Fin 2) (w : (fiber res v₀ : SSet.{v}) _⦋0⦌)
      (hK_i : (K ◁ stdSimplex.δ i) ≫ h_K = fst K Δ[0] ≫ (ihomOver.obj₀Equiv w.1).1) :
      (fiber res v₀ : SSet.{v}).δ i (yonedaEquiv e_fib) = w := by
    apply Subtype.ext
    apply ihomOver.obj₀Equiv.injective; apply Subtype.ext
    have hδ : stdSimplex.δ i ≫ e_ov =
        yonedaEquiv.symm (((fiber res v₀ : SSet.{v}).δ i (yonedaEquiv e_fib)).1) := by
      have h1 : stdSimplex.δ i ≫ e_fib =
          yonedaEquiv.symm ((fiber res v₀ : SSet.{v}).δ i (yonedaEquiv e_fib)) := by
        rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
      have hfi : e_fib ≫ (fiber res v₀).ι = e_ov := Subcomplex.lift_ι _ _
      rw [← hfi, ← Category.assoc, h1, yonedaEquiv_symm_comp]; rfl
    have h2 := congrArg (fun φ ↦ (ihomOver.homEquiv φ).1) hδ
    rw [ihomOver.homEquiv_comp_coe] at h2
    dsimp [e_ov] at h2
    rw [Equiv.apply_symm_apply, hK_i, ihomOver.homEquiv_apply_coe, yonedaEquiv_symm_comp,
      ← ihomObjEquiv_apply, ← fst_comp_ihomObj₀Equiv] at h2
    change _ = fst K Δ[0] ≫
      K.ihomObj₀Equiv E (((fiber res v₀ : SSet.{v}).δ i (yonedaEquiv e_fib)).1).1 at h2
    rw [← ihomOver.obj₀Equiv_apply_coe] at h2
    exact ((cancel_epi (fst K Δ[0])).1 h2).symm
  have hδ1 : (K ◁ stdSimplex.δ (1 : Fin 2)) ≫ h_K =
      fst K Δ[0] ≫ (ihomOver.obj₀Equiv w₁.1).1 := by
    have hl : (K ◁ stdSimplex.δ (1 : Fin 2)) = fst K Δ[0] ≫ ι₀ := by
      ext : 1; · simp [ι₀]
      · simp only [ι₀, Category.assoc, whiskerLeft_snd, lift_snd, δ_one_eq_const_zero,
          comp_const]
    rw [hl, Category.assoc, hsrc_K]
  have hδ0 : (K ◁ stdSimplex.δ (0 : Fin 2)) ≫ h_K =
      fst K Δ[0] ≫ (ihomOver.obj₀Equiv w₂.1).1 := by
    have hl : (K ◁ stdSimplex.δ (0 : Fin 2)) = fst K Δ[0] ≫ ι₁ := by
      ext : 1; · simp [ι₁]
      · simp only [ι₁, Category.assoc, whiskerLeft_snd, lift_snd, δ_zero_eq_const_one,
          comp_const]
    rw [hl, Category.assoc, htgt_K]
  exact π₀.sound (Edge.mk (yonedaEquiv e_fib) (hend 1 w₁ hδ1) (hend 0 w₂ hδ0))

private theorem small_π₀_ihomOver_of_finite_aux :
    ∀ (numCells : ℕ) {K E B : SSet.{v}} [K.Finite] (p : E ⟶ B) [Fibration p] (g : K ⟶ B),
      Nat.card K.N = numCells →
      (∀ b : B _⦋0⦌, HasSmallRelHomotopy.{u, v} (fiber p b : SSet.{v})) →
      Small.{u} (π₀ (ihomOver p g : SSet.{v})) := by
  intro numCells
  induction numCells with
  | zero =>
    intro K E B _ p _ g hcard _
    have hK_empty : ∀ Δ, IsEmpty (K.obj Δ) := fun ⟨m⟩ ↦ ⟨fun x ↦ by
      induction m using SimplexCategory.rec with | _ d
      have hpos : 0 < Nat.card K.N := Nat.card_pos_iff.2 ⟨⟨(S.mk x).toN⟩, inferInstance⟩
      omega⟩
    have hsub₀ : Subsingleton ((ihomOver p g : SSet.{v}) _⦋0⦌) := ⟨fun a b ↦ by
      apply ihomOver.obj₀Equiv.injective; apply Subtype.ext
      ext Δ x; exact ((hK_empty Δ).false x).elim⟩
    have : Subsingleton (π₀ (ihomOver p g : SSet.{v})) := ⟨fun a b ↦ by
      obtain ⟨x, rfl⟩ := π₀.mk_surjective a
      obtain ⟨y, rfl⟩ := π₀.mk_surjective b
      rw [Subsingleton.elim x y]⟩
    infer_instance
  | succ numCells ih =>
    intro K E B _ p _ g hcard hfib
    have hKN_ne : Nonempty K.N := by
      by_contra h
      have h0 : Nat.card K.N = 0 := Nat.card_eq_zero.2 (Or.inl (not_nonempty_iff.1 h))
      omega
    have : Fintype K.N := Fintype.ofFinite K.N
    obtain ⟨σ₀, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset K.N)
      (fun τ : K.N ↦ τ.dim) Finset.univ_nonempty
    cases σ₀ with | mk n sσ_sub =>
    cases sσ_sub with | mk sσ hndσ =>
    let σ : K.N := N.mk sσ hndσ
    let φ_map : (Δ[n] : SSet.{v}) ⟶ K := yonedaEquiv.symm sσ
    obtain ⟨A, φ_bd, hmemA, -, hpoK⟩ :=
      exists_single_cell_pushout σ (fun τ ↦ hmax τ (by simp))
    have : A.toSSet.Finite := finite_of_mono A.ι
    have hcardA : Nat.card A.toSSet.N = numCells := by
      classical
      let emb : A.toSSet.N ↪ {τ : K.N // τ ≠ σ} :=
        { toFun x := ⟨N.mk (A.ι.app _ x.simplex)
            ((A.mem_nonDegenerate_iff x.simplex).1 x.nonDegenerate), by
            have := (hmemA (A.ι.app _ x.simplex)).1 x.simplex.2
            intro hEq; apply this; rw [S.toN_eq_iff, ← hEq]; rfl⟩
          inj' x y hxy := by
            cases x with | mk dx ax =>
            cases y with | mk dy ay =>
            rcases ax with ⟨ax, hax⟩; rcases ay with ⟨ay, hay⟩
            have hd : dx = dy := congrArg (fun τ : {τ : K.N // τ ≠ σ} ↦ τ.1.dim) hxy
            subst hd
            have h1 := (S.ext_iff' _ _).1 ((N.ext_iff _ _).1 (congrArg Subtype.val hxy))
            have haxay : ax = ay := Subtype.ext h1.2
            subst haxay; rfl }
      have hsurj : Function.Surjective emb := by
        rintro ⟨τ, hτσ⟩
        cases τ with | mk d s =>
        rcases s with ⟨s, hs⟩
        have hτA : s ∈ A.obj (op ⦋d⦌) := by
          rw [hmemA]; intro hEq
          have hsub : σ.subcomplex = (N.mk s hs).subcomplex := by
            rw [← hEq, S.subcomplex_toN]; rfl
          exact hτσ (N.subcomplex_injective hsub.symm)
        refine ⟨N.mk ⟨s, hτA⟩ ((A.mem_nonDegenerate_iff ⟨s, hτA⟩).2 hs), ?_⟩
        apply Subtype.ext; rw [N.ext_iff, S.ext_iff']; exact ⟨rfl, rfl⟩
      rw [Nat.card_congr (Equiv.ofBijective emb ⟨emb.injective, hsurj⟩)]
      have h1 : Nat.card K.N = Nat.card {τ : K.N // τ ≠ σ} + 1 := by
        have hcompl := Fintype.card_subtype_compl (p := fun τ : K.N ↦ τ = σ)
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        simp only [ne_eq, Fintype.card_subtype_eq] at hcompl ⊢
        have hpos : 0 < Fintype.card K.N := Fintype.card_pos_iff.2 hKN_ne
        omega
      omega
    have := ih (K := (A : SSet.{v})) p (A.ι ≫ g) hcardA hfib
    have : Fibration (ihomOverRes p g A) := fibration_ihomOverRes p g A
    exact small_π₀_of_fibration (ihomOverRes p g A)
      (fun v₀ ↦ small_π₀_ihomOver_fiber_single_cell p g hfib hpoK v₀)

/-- If `K` is finite and `p : E ⟶ B` is a Kan fibration whose fibers satisfy
`HasSmallRelHomotopy.{u, v}`, then `π₀ (ihomOver p g)` is `u`-small for every `g : K ⟶ B`. -/
theorem small_π₀_ihomOver_of_finite {K E B : SSet.{v}} [K.Finite]
    (p : E ⟶ B) [Fibration p] (g : K ⟶ B)
    (hfib : ∀ b : B _⦋0⦌, HasSmallRelHomotopy.{u, v} (fiber p b : SSet.{v})) :
    Small.{u} (π₀ (ihomOver p g : SSet.{v})) :=
  small_π₀_ihomOver_of_finite_aux (Nat.card K.N) p g rfl hfib

/-- If `K` is finite and `X` is a Kan complex with `HasSmallRelHomotopy.{u, v}`, then
`π₀ ((ihom K).obj X)` is `u`-small. -/
theorem small_π₀_ihom_of_finite {K X : SSet.{v}} [K.Finite] [KanComplex X]
    (hX : HasSmallRelHomotopy.{u, v} X) :
    Small.{u} (π₀ ((ihom K).obj X)) := by
  let p : X ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from X
  let g : K ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from K
  have : Fibration p :=
    (isFibrant_iff_of_isTerminal p stdSimplex.isTerminalObj₀).1 inferInstance
  have hfib (b : (Δ[0] : SSet.{v}) _⦋0⦌) :
      HasSmallRelHomotopy.{u, v} (fiber p b : SSet.{v}) := by
    let e : (fiber p b : SSet.{v}) ≅ X :=
      { hom := (fiber p b).ι
        inv := Subcomplex.lift (𝟙 X) (by
          rw [range_le_fiber_iff]; exact stdSimplex.isTerminalObj₀.hom_ext _ _)
        hom_inv_id := by rw [← cancel_mono (fiber p b).ι, Category.assoc, Subcomplex.lift_ι,
          Category.comp_id, Category.id_comp]
        inv_hom_id := Subcomplex.lift_ι _ _ }
    exact hasSmallRelHomotopy_of_iso e hX
  have : Small.{u} (π₀Functor.obj (ihomOver p g : SSet.{v})) :=
    small_π₀_ihomOver_of_finite p g hfib
  let eOv : (ihomOver p g : SSet.{v}) ≅ (ihom K).obj X :=
    { hom := (ihomOver p g).ι
      inv := ihomOver.homEquiv.symm
        ⟨(ihom.ev K).app X, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
      hom_inv_id := ihomOver.homEquiv.injective (Subtype.ext (by
        rw [ihomOver.homEquiv_comp_coe, Equiv.apply_symm_apply, ihomOver.homEquiv_apply_coe]
        dsimp only
        rw [Category.id_comp, ← uncurry_id_eq_ev, ← uncurry_natural_left, Category.comp_id]))
      inv_hom_id := by rw [ihomOver.homEquiv_symm_apply_ι, ← uncurry_id_eq_ev, curry_uncurry] }
  exact (small_congr (π₀Functor.mapIso eOv).toEquiv).1 inferInstance

end IhomOverSmall

section PullbackSliceMappingSpace

private lemma coslice_homEquiv_const_idCocone {D Z : SSet.{v}} (d₀ : D _⦋0⦌) :
    (coslice.homEquiv (const (coslice.idCocone d₀) : Z ⟶ coslice (const d₀))).1 =
      const d₀ := by
  have hedge : (yonedaEquiv.symm (Edge.id d₀).edge : (Δ[1] : SSet.{v}) ⟶ D) = const d₀ := by
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change D.σ 0 d₀ =
      (const d₀ : (Δ[1] : SSet.{v}) ⟶ D).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 _))
    rw [const_app]
    have hconst : (⦋1⦌ : SimplexCategory).const ⦋0⦌ 0 = SimplexCategory.σ 0 :=
      Subsingleton.elim _ _
    rw [hconst]; rfl
  have h0 : (const (coslice.idCocone d₀) : Δ[0] ⟶ coslice (const d₀)) =
      yonedaEquiv.symm (coslice.idCocone d₀) :=
    (yonedaEquiv_symm_zero (x := coslice.idCocone d₀)).symm
  have hobj : (coslice.homEquiv (yonedaEquiv.symm (coslice.idCocone d₀))).1 =
      (coslice.objEquiv (coslice.idCocone d₀)).1 :=
    (congrArg Subtype.val (coslice.objEquiv_apply (coslice.idCocone d₀))).symm
  rw [← comp_const (stdSimplex.isTerminalObj₀.from Z), coslice.homEquiv_comp_coe, h0, hobj,
    coslice.idCocone_def, coslice.constObj₀Equiv_symm_apply_coe, hedge, comp_const, comp_const]

private noncomputable def fiberCosliceSlicePullbackIdIso {D : SSet.{v}} (y : D _⦋0⦌)
    (b₀ : (slice (const y : Δ[0] ⟶ D)) _⦋0⦌) :
    let d₀ := (slice.π (const y : Δ[0] ⟶ D)).app (op ⦋0⦌) b₀
    let ψ := Limits.pullback.lift
      (coslice.π (const b₀ : Δ[0] ⟶ slice (const y)))
      (coslice.map (𝟙 Δ[0]) (slice.π (const y)) (by rw [Category.id_comp, const_comp]))
      (by rw [coslice.map_π])
    let w₀ := ψ.app (op ⦋0⦌) (coslice.idCocone b₀)
    let F_d₀ : (slice (const y : Δ[0] ⟶ D)).Subcomplex := fiber (slice.π (const y)) d₀
    let b₀' : (F_d₀ : SSet.{v}) _⦋0⦌ := ⟨b₀, (mem_fiber_zero_iff _ _ _).2 rfl⟩
    (fiber ψ w₀ : SSet.{v}) ≅ LSpace b₀' b₀' (Δ[0] : SSet.{v}) := by
  intro d₀ ψ w₀ F_d₀ b₀'
  let T : SSet.{v} := (fiber ψ w₀ : SSet.{v})
  let ιT : T ⟶ coslice (const b₀ : Δ[0] ⟶ slice (const y)) := (fiber ψ w₀).ι
  let Ω : SSet.{v} := LSpace b₀' b₀' (Δ[0] : SSet.{v})
  let ιΩ : Ω ⟶ coslice (const b₀' : Δ[0] ⟶ (F_d₀ : SSet.{v})) :=
    (fiber (coslice.π (const b₀' : Δ[0] ⟶ (F_d₀ : SSet.{v}))) b₀').ι
  have hw₀_fst : (Limits.pullback.fst (slice.π (const y)) (coslice.π (const d₀))).app
      (op ⦋0⦌) w₀ = b₀ := by
    dsimp [w₀]
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Limits.pullback.lift_fst]
    exact coslice.π_app_idCocone b₀
  have hw₀_snd : (Limits.pullback.snd (slice.π (const y)) (coslice.π (const d₀))).app
      (op ⦋0⦌) w₀ = coslice.idCocone d₀ := by
    dsimp [w₀]
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Limits.pullback.lift_snd]
    apply yonedaEquiv.symm.injective
    rw [← yonedaEquiv_symm_comp, yonedaEquiv_symm_zero, yonedaEquiv_symm_zero]
    apply coslice.hom_ext
    rw [coslice.homEquiv_comp_map_coe, join.map_id, Category.id_comp,
      coslice_homEquiv_const_idCocone, coslice_homEquiv_const_idCocone, const_comp]
  have hT_π : ιT ≫ coslice.π (const b₀) = const b₀ := by
    calc ιT ≫ coslice.π (const b₀)
        = (ιT ≫ ψ) ≫ Limits.pullback.fst _ _ := by
          rw [Category.assoc, Limits.pullback.lift_fst]
      _ = const b₀ := by rw [fiber_ι_comp, const_comp, hw₀_fst]
  have hT_map : ιT ≫ coslice.map (𝟙 Δ[0]) (slice.π (const y))
      (by rw [Category.id_comp, const_comp]) = const (coslice.idCocone d₀) := by
    calc ιT ≫ coslice.map (𝟙 Δ[0]) (slice.π (const y)) _
        = (ιT ≫ ψ) ≫ Limits.pullback.snd _ _ := by
          rw [Category.assoc, Limits.pullback.lift_snd]
      _ = const (coslice.idCocone d₀) := by rw [fiber_ι_comp, const_comp, hw₀_snd]
  let τ : join Δ[0] T ⟶ slice (const y : Δ[0] ⟶ D) := (coslice.homEquiv ιT).1
  have hτ_p : τ ≫ slice.π (const y) = const d₀ := by
    have h1 := congrArg (fun φ ↦ (coslice.homEquiv φ).1) hT_map
    rw [coslice.homEquiv_comp_map_coe, join.map_id, Category.id_comp,
      coslice_homEquiv_const_idCocone] at h1
    exact h1
  let τ' : join Δ[0] T ⟶ (F_d₀ : SSet.{v}) :=
    Subcomplex.lift τ (by rw [range_le_fiber_iff]; exact hτ_p)
  have hτ'_inl : join.inl Δ[0] T ≫ τ' = const b₀' := by
    rw [← cancel_mono F_d₀.ι, Category.assoc, Subcomplex.lift_ι, const_comp]
    exact (coslice.homEquiv ιT).2
  have hτ'_inr : join.inr Δ[0] T ≫ τ' = const b₀' := by
    rw [← cancel_mono F_d₀.ι, Category.assoc, Subcomplex.lift_ι, const_comp,
      ← coslice.comp_π]
    exact hT_π
  let c' : T ⟶ coslice (const b₀' : Δ[0] ⟶ (F_d₀ : SSet.{v})) :=
    coslice.homEquiv.symm ⟨τ', hτ'_inl⟩
  let toΩ : T ⟶ Ω := Subcomplex.lift c' (by
    rw [range_le_fiber_iff, coslice.comp_π, Equiv.apply_symm_apply]; exact hτ'_inr)
  let j : coslice (const b₀' : Δ[0] ⟶ (F_d₀ : SSet.{v})) ⟶
      coslice (const b₀ : Δ[0] ⟶ slice (const y)) :=
    coslice.map (𝟙 Δ[0]) F_d₀.ι (by rw [Category.id_comp, const_comp]; rfl)
  have hΩ_ψ : (ιΩ ≫ j) ≫ ψ = const w₀ := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, Category.assoc, coslice.map_π,
        fiber_ι_comp_assoc, const_comp, const_comp, hw₀_fst]; rfl
    · rw [Category.assoc, Limits.pullback.lift_snd,
        const_comp (g := Limits.pullback.snd _ _), hw₀_snd]
      apply coslice.hom_ext
      rw [coslice.homEquiv_comp_map_coe]
      dsimp only [j]
      rw [coslice.homEquiv_comp_map_coe]
      simp only [join.map_id, Category.id_comp]
      rw [Category.assoc, fiber_ι_comp, comp_const, coslice_homEquiv_const_idCocone]
  let fromΩ : Ω ⟶ T := Subcomplex.lift (ιΩ ≫ j) (by rw [range_le_fiber_iff]; exact hΩ_ψ)
  refine ⟨toΩ, fromΩ, ?_, ?_⟩
  · rw [← cancel_mono ιT, Category.id_comp, Category.assoc, Subcomplex.lift_ι,
      Subcomplex.lift_ι_assoc]
    apply coslice.hom_ext
    rw [coslice.homEquiv_comp_map_coe, join.map_id, Category.id_comp, Equiv.apply_symm_apply,
      Subcomplex.lift_ι]
  · rw [← cancel_mono ιΩ, Category.id_comp, Category.assoc, Subcomplex.lift_ι]
    apply coslice.hom_ext
    rw [coslice.homEquiv_comp_coe]
    dsimp [c']; rw [Equiv.apply_symm_apply, ← cancel_mono F_d₀.ι, Category.assoc,
      Subcomplex.lift_ι, ← coslice.homEquiv_comp_coe, Subcomplex.lift_ι,
      coslice.homEquiv_comp_map_coe, join.map_id, Category.id_comp]

private noncomputable def leftMappingSpaceIsoPullback {E : SSet.{v}} (e₀ e₁ : E _⦋0⦌) :
    (E.leftMappingSpace e₀ e₁ : SSet.{v}) ≅
      Limits.pullback (const e₁ : Δ[0] ⟶ E) (coslice.π (const e₀ : Δ[0] ⟶ E)) :=
  leftMappingSpace.fiberCosliceIso e₀ e₁ ≪≫
    { hom := Limits.pullback.lift (stdSimplex.isTerminalObj₀.from _)
        (fiber (coslice.π (const e₀)) e₁).ι
        (by rw [comp_const, fiber_ι_comp])
      inv := Subcomplex.lift (Limits.pullback.snd _ _) (by
        rw [range_le_fiber_iff, ← Limits.pullback.condition, comp_const])
      hom_inv_id := by
        rw [← cancel_mono (fiber (coslice.π (const e₀)) e₁).ι, Category.id_comp,
          Category.assoc, Subcomplex.lift_ι, Limits.pullback.lift_snd]
      inv_hom_id := by
        apply Limits.pullback.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · rw [Category.assoc, Limits.pullback.lift_snd, Subcomplex.lift_ι, Category.id_comp] }

/-- In the pullback slice `E := C ×_D D_{/y}` of a map `F : C ⟶ D` between locally `u`-small
quasicategories, for every finite simplicial set `K`, the mapping space
`(ihom K).obj (E.leftMappingSpace e₀ e₁)` has `u`-small `π₀`. -/
theorem small_π₀_ihom_leftMappingSpace_pullback_slice {C D : SSet.{v}}
    [Quasicategory C] [Quasicategory D] [IsLocallySmall.{u} C] [IsLocallySmall.{u} D]
    (F : C ⟶ D) (y : D _⦋0⦌)
    (e₀ e₁ : (Limits.pullback F (slice.π (const y : Δ[0] ⟶ D))) _⦋0⦌)
    (K : SSet.{v}) [K.Finite] :
    Small.{u} (π₀ ((ihom K).obj
      ((Limits.pullback F (slice.π (const y : Δ[0] ⟶ D))).leftMappingSpace e₀ e₁ :
        SSet.{v}))) := by
  let E := Limits.pullback F (slice.π (const y : Δ[0] ⟶ D))
  let p₁ : E ⟶ C := Limits.pullback.fst F (slice.π (const y))
  let p₂ : E ⟶ slice (const y) := Limits.pullback.snd F (slice.π (const y))
  have : Quasicategory E := quasicategory_pullback_slice F y
  let c₀ := p₁.app (op ⦋0⦌) e₀; let c₁ := p₁.app (op ⦋0⦌) e₁
  let b₀ := p₂.app (op ⦋0⦌) e₀
  let d₀ := (slice.π (const y : Δ[0] ⟶ D)).app (op ⦋0⦌) b₀
  have hFd₀ : F.app (op ⦋0⦌) c₀ = d₀ := by
    dsimp [c₀, b₀, d₀]
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← ConcreteCategory.comp_apply,
      ← NatTrans.comp_app, Limits.pullback.condition]
  let PB_E := Limits.pullback (const e₁ : Δ[0] ⟶ E) (coslice.π (const e₀ : Δ[0] ⟶ E))
  let PB_C := Limits.pullback (const c₁ : Δ[0] ⟶ C) (coslice.π (const c₀ : Δ[0] ⟶ C))
  have hpb_sq := isPullback_pullback_coslice_right
    (IsPullback.of_hasPullback F (slice.π (const y)))
    e₀ c₀ b₀ d₀ rfl rfl hFd₀ rfl
    (const e₁ : Δ[0] ⟶ E) (const c₁ : Δ[0] ⟶ C) (by rw [const_comp])
  let q : PB_E ⟶ PB_C := Limits.pullback.map (const e₁) (coslice.π (const e₀))
    (const c₁) (coslice.π (const c₀)) (𝟙 Δ[0])
    (coslice.map (𝟙 Δ[0]) p₁ (by rw [Category.id_comp, const_comp])) p₁
    (by rw [Category.id_comp, const_comp]) (by rw [coslice.map_π])
  let ψ := Limits.pullback.lift
    (coslice.π (const b₀ : Δ[0] ⟶ slice (const y)))
    (coslice.map (𝟙 Δ[0]) (slice.π (const y)) (by rw [Category.id_comp, const_comp]))
    (by rw [coslice.map_π])
  have : Fibration ψ := fibration_coslice_slice_pullback y b₀ (by rw [coslice.map_π])
  have : Fibration q := fibration_of_isPullback hpb_sq
  let eE : (E.leftMappingSpace e₀ e₁ : SSet.{v}) ≅ PB_E :=
    leftMappingSpaceIsoPullback e₀ e₁
  let eC : (C.leftMappingSpace c₀ c₁ : SSet.{v}) ≅ PB_C :=
    leftMappingSpaceIsoPullback c₀ c₁
  have hKanC : KanComplex PB_C := kanComplex_of_iso eC.symm
  have hRelC : HasSmallRelHomotopy.{u, v} PB_C :=
    hasSmallRelHomotopy_of_iso eC.symm
      (hasSmallRelHomotopy_of_hasSmallSpaceModel (hasSmallSpaceModel_leftMappingSpace c₀ c₁))
  have : Small.{u} (π₀ ((ihom K).obj PB_C)) :=
    small_π₀_ihom_of_finite hRelC
  let F_d₀ : (slice (const y : Δ[0] ⟶ D)).Subcomplex := fiber (slice.π (const y)) d₀
  let b₀' : (F_d₀ : SSet.{v}) _⦋0⦌ := ⟨b₀, (mem_fiber_zero_iff _ _ _).2 rfl⟩
  let w₀ := ψ.app (op ⦋0⦌) (coslice.idCocone b₀)
  have hF_d₀_small : HasSmallRelHomotopy.{u, v} (F_d₀ : SSet.{v}) :=
    hasSmallRelHomotopy_of_iso (rightMappingSpace.fiberSliceIso d₀ y).symm
      (hasSmallRelHomotopy_of_hasSmallSpaceModel (IsLocallySmall.hasSmallSpaceModel d₀ y))
  have hKanF_d₀ : KanComplex (F_d₀ : SSet.{v}) :=
    kanComplex_of_iso (rightMappingSpace.fiberSliceIso d₀ y).symm
  have hw₀_small : HasSmallRelHomotopy.{u, v} (fiber ψ w₀ : SSet.{v}) :=
    hasSmallRelHomotopy_of_iso (fiberCosliceSlicePullbackIdIso y b₀)
      (hasSmallRelHomotopy_loopFiber hF_d₀_small b₀')
  have hfib_ψ : ∀ w, HasSmallRelHomotopy.{u, v} (fiber ψ w : SSet.{v}) := fun w ↦ by
    by_cases hne : Nonempty ((fiber ψ w : SSet.{v}) _⦋0⦌)
    · obtain ⟨v_w⟩ := hne
      have hinit : (coslice (const b₀ : Δ[0] ⟶ slice (const y))).IsInitialVertex
          (coslice.idCocone b₀) :=
        (coslice.isColimit_iff _).1 (coslice.isColimit_idCocone b₀)
      obtain ⟨e_top⟩ := hinit.nonempty_edge v_w.1
      let e_bot := (e_top.map ψ).ofEq rfl ((mem_fiber_zero_iff _ _ _).1 v_w.2)
      obtain ⟨_, g, -, ⟨H₂⟩⟩ := exists_homotopyEquiv_fiber_of_edge_fibration ψ e_bot
      exact hasSmallRelHomotopy_of_homotopyRetract g _ H₂ hw₀_small
    · exact hasSmallRelHomotopy_of_isEmpty (not_nonempty_iff.1 hne)
  have hfib_q : ∀ z : PB_C _⦋0⦌,
      HasSmallRelHomotopy.{u, v} (fiber q z : SSet.{v}) := fun z ↦
    hasSmallRelHomotopy_of_iso (fiberOfIsPullbackIso hpb_sq z) (hfib_ψ _)
  have hPB_E : Small.{u} (π₀ ((ihom K).obj PB_E)) :=
    small_π₀_of_fibration ((ihom K).map q) fun g_v ↦ by
      have hEq : fiber ((ihom K).map q) g_v =
          ihomOver q (ihomObj₀Equiv K PB_C g_v) := by
        ext ⟨m⟩ σ
        induction m using SimplexCategory.rec with | _ d
        rw [← Subcomplex.ofSimplex_le_iff, ← Subcomplex.ofSimplex_le_iff]
        have hrg : Subcomplex.ofSimplex σ = Subcomplex.range (yonedaEquiv.symm σ) := by
          rw [Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply]
        rw [hrg, range_le_fiber_iff, range_le_ihomOver_iff]
        conv_lhs => rw [← (ihomObj₀Equiv K PB_C).symm_apply_apply g_v]
        rw [const_ihomObj₀Equiv_symm, eq_curry_iff, uncurry_natural_right]
      exact (small_congr (π₀Functor.mapIso (Subcomplex.eqToIso hEq)).toEquiv).2
        (small_π₀_ihomOver_of_finite q (ihomObj₀Equiv K PB_C g_v) hfib_q)
  exact (small_congr (π₀Functor.mapIso ((ihom K).mapIso eE)).toEquiv).2 hPB_E

/-- Every `u`-small set `S ⊆ C _⦋0⦌` lifts to a `u`-small set `E_S` of vertices in the
pullback slice `C ×_D D_{/y}` whose projection lies in `S` and which meets every equivalence
class over `S`. -/
theorem exists_small_generating_set_pullback_slice {C D : SSet.{u + 1}}
    [Quasicategory C] [Quasicategory D] [IsLocallySmall.{u} D]
    (F : C ⟶ D) (y : D _⦋0⦌) (S : Set (C _⦋0⦌)) [Small.{u} S] :
    ∃ E_S : Set ((Limits.pullback F (slice.π (const y : Δ[0] ⟶ D))) _⦋0⦌),
      Small.{u} E_S ∧
      (∀ e ∈ E_S, (Limits.pullback.fst F (slice.π (const y))).app (op ⦋0⦌) e ∈ S) ∧
      ∀ e : (Limits.pullback F (slice.π (const y))) _⦋0⦌,
        (Limits.pullback.fst F (slice.π (const y))).app (op ⦋0⦌) e ∈ S →
        ∃ e' ∈ E_S, AreEquivalentVertices (Limits.pullback F (slice.π (const y))) e e' := by
  let E := Limits.pullback F (slice.π (const y : Δ[0] ⟶ D))
  let p₁ : E ⟶ C := Limits.pullback.fst F (slice.π (const y))
  have : Quasicategory E := quasicategory_pullback_slice F y
  have : RightFibration p₁ := rightFibration_fst_pullback_slice F y
  have hfib_iso (c : C _⦋0⦌) :
      (fiber p₁ c : SSet.{u + 1}) ≅
        (D.rightMappingSpace (F.app (op ⦋0⦌) c) y : SSet.{u + 1}) :=
    fiberOfIsPullbackIso (IsPullback.of_hasPullback F (slice.π (const y))).flip c ≪≫
      (rightMappingSpace.fiberSliceIso (F.app (op ⦋0⦌) c) y).symm
  have hfib_kan (c : C _⦋0⦌) : KanComplex (fiber p₁ c : SSet.{u + 1}) :=
    kanComplex_of_iso (hfib_iso c)
  have hfib_small (c : C _⦋0⦌) : Small.{u} (π₀ (fiber p₁ c : SSet.{u + 1})) := by
    have := hasSmallRelHomotopy_of_hasSmallSpaceModel
      (IsLocallySmall.hasSmallSpaceModel (X := D) (F.app (op ⦋0⦌) c) y)
    exact (small_congr (π₀Functor.mapIso (hfib_iso c)).toEquiv).2 this.small_π₀
  let I := Σ c : S, π₀ (fiber p₁ c.1 : SSet.{u + 1})
  have : Small.{u} I := by
    have := fun c : S ↦ hfib_small c.1
    infer_instance
  let rep (i : I) : (fiber p₁ i.1.1 : SSet.{u + 1}) _⦋0⦌ := (π₀.mk_surjective i.2).choose
  have hrep (i : I) : π₀.mk (rep i) = i.2 := (π₀.mk_surjective i.2).choose_spec
  let E_S : Set (E _⦋0⦌) := Set.range fun i : I ↦ (rep i).1
  refine ⟨E_S, small_of_surjective Set.rangeFactorization_surjective, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    rw [(mem_fiber_zero_iff _ _ _).1 (rep i).2]; exact i.1.2
  · intro e he
    let c : S := ⟨p₁.app (op ⦋0⦌) e, he⟩
    let v : (fiber p₁ c.1 : SSet.{u + 1}) _⦋0⦌ := ⟨e, (mem_fiber_zero_iff _ _ _).2 rfl⟩
    let i : I := ⟨c, π₀.mk v⟩
    have := hfib_kan c.1
    obtain ⟨ed⟩ := (π₀.mk_eq_mk_iff_nonempty_edge v (rep i)).1 (hrep i).symm
    let ed_E : E.Edge e (rep i).1 := ed.map (fiber p₁ c.1).ι
    have heq_map : (ed_E.map p₁).IsEquivalence := by
      have hcomp : (ed_E.map p₁).edge = (Edge.id c.1).edge := by
        dsimp [ed_E]
        change p₁.app (op ⦋1⦌) ((fiber p₁ c.1).ι.app (op ⦋1⦌) ed.edge) = C.σ 0 c.1
        rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, fiber_ι_comp, const_app]
        have hconst : (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) = SimplexCategory.σ 0 :=
          Subsingleton.elim _ _
        rw [hconst]; rfl
      exact (Edge.isEquivalence_iff_of_edge_eq hcomp).2 (Edge.isEquivalence_id c.1)
    exact ⟨(rep i).1, ⟨i, rfl⟩,
      (areEquivalentVertices_iff _ _ _).2
        ⟨ed_E, (Edge.isEquivalence_map_iff_of_rightFibration p₁ ed_E).1 heq_map⟩⟩

end PullbackSliceMappingSpace

end SSet
