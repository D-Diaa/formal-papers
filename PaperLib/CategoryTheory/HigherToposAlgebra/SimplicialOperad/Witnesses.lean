module

public import PaperLib.CategoryTheory.HigherToposAlgebra.SimplicialOperad.Basic

/-!
# Base-Case and Sharpness Witnesses for Simplicial $\infty$-Operads

This module establishes (under standard Lean axioms) base-case and sharpness witnesses for
simplicial
$\infty$-operads, including the identity symmetric monoidal structure on
`CategoryTheory.nerve CategoryTheory.PointedFinSet`, inner-fibration, cocartesian-lift, inert,
and single-colored properties of `SSet.trivialOperadProj`, and separation counterexamples.

## Main declarations

- `SSet.isSymmetricMonoidalInfinityCat_id_nerve_pointedFinSet`: the identity on
  `nerve PointedFinSet` is a symmetric monoidal $\infty$-category.
- `SSet.innerFibration_trivialOperadProj`, `SSet.isCocartesian_trivialOperadProj`,
  `SSet.isInertInfinityOperad_trivialOperadProj`,
  `SSet.isSingleColoredInfinityOperad_trivialOperadProj`: structural properties of the trivial
  $\infty$-operad.
- `SSet.not_isSymmetricMonoidalInfinityCat_trivialOperadProj`,
  `SSet.not_isSingleColoredInfinityOperad_initial`: hypothesis-sharpness counterexamples.
-/

public section

universe u v w

namespace SSet

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Simplicial

private noncomputable def isTerminalPi {J : Type w} (F : J → SSet.{u}) [HasProduct F]
    (hF : ∀ j, IsTerminal (F j)) : IsTerminal (∏ᶜ F) :=
  IsTerminal.ofUniqueHom (fun Z ↦ Pi.lift fun j ↦ (hF j).from Z)
    fun _ _ ↦ Pi.hom_ext _ _ fun j ↦ (hF j).hom_ext _ _

private noncomputable def isTerminalFiberId {X : SSet.{u}} (y : X _⦋0⦌) :
    IsTerminal (SSet.fiber (𝟙 X) y : SSet.{u}) := by
  have h : SSet.fiber (𝟙 X) y = Subcomplex.ofSimplex y := by
    ext d s; rw [mem_fiber_iff, Subcomplex.mem_ofSimplex₀_obj_iff]; rfl
  exact (Subcomplex.isTerminalOfSimplex y).ofIso (Subcomplex.eqToIso h).symm

private noncomputable def isTerminalFiberedRightMappingSpaceId
    (c x : (nerve PointedFinSet.{u}) _⦋0⦌)
    (α : (nerve PointedFinSet.{u}).Edge
      ((𝟙 (nerve PointedFinSet.{u}) : _ ⟶ _).app (op ⦋0⦌) c)
      ((𝟙 (nerve PointedFinSet.{u}) : _ ⟶ _).app (op ⦋0⦌) x)) :
    IsTerminal (fiberedRightMappingSpace (𝟙 (nerve PointedFinSet.{u})) c x α : SSet.{u}) := by
  have h : fiberedRightMappingSpace (𝟙 (nerve PointedFinSet.{u})) c x α =
      SSet.fiber (𝟙 ((nerve PointedFinSet.{u}).rightMappingSpace c x : SSet.{u}))
        (rightMappingSpace.obj₀Equiv.symm α) := by
    rw [fiberedRightMappingSpace_def, rightMappingSpace.map_id]
  exact (isTerminalFiberId _).ofIso (Subcomplex.eqToIso h).symm

private lemma mk₀_mem_trivialOperad (m : PointedFinSet.{u}) :
    (ComposableArrows.mk₀ m : (nerve PointedFinSet.{u}) _⦋0⦌) ∈
      (trivialOperad.{u}).obj (op ⦋0⦌) := by
  refine (mem_trivialOperad_iff (n := op ⦋0⦌) _).2 fun i j _ ↦ ?_
  obtain rfl : i = 0 := Fin.eq_zero i; obtain rfl : j = 0 := Fin.eq_zero j
  exact (CategoryTheory.Functor.map_id (ComposableArrows.mk₀ m) 0).symm ▸ PointedFinSet.isInert_id m

private lemma join_stdSimplex_zero_one_δ (j : Fin 2) :
    join.map (𝟙 (Δ[0] : SSet.{u})) (stdSimplex.δ j) ≫ (join.stdSimplexIso 0 1).hom =
      (join.stdSimplexIso 0 0).hom ≫ stdSimplex.δ j.succ := by
  rw [← Iso.inv_comp_eq]; apply yonedaEquiv.injective; refine stdSimplex.ext _ _ fun k ↦ ?_
  have hL := join.yonedaEquiv_stdSimplexIso_inv_map_hom
    (f := 𝟙 ⦋0⦌) (g := SimplexCategory.δ j) k
  rw [CategoryTheory.Functor.map_id SSet.stdSimplex] at hL
  refine hL.trans ?_
  change _ = (yonedaEquiv (SSet.stdSimplex.{u}.map (SimplexCategory.δ j.succ))) k
  rw [yonedaEquiv_map, stdSimplex.objEquiv_symm_apply]
  fin_cases j <;> fin_cases k <;> rfl

private lemma join_inr_stdSimplexIso_zero_one :
    join.inr (Δ[0] : SSet.{u}) Δ[1] ≫ (join.stdSimplexIso 0 1).hom =
      stdSimplex.δ (0 : Fin 3) :=
  yonedaEquiv.injective <| stdSimplex.ext _ _ fun k ↦
    (join.yonedaEquiv_inr_comp_stdSimplexIso_hom k).trans (by fin_cases k <;> rfl)

private lemma δ_comp_yonedaEquiv_symm_mk₂ {a b c : PointedFinSet.{u}} (f : a ⟶ b) (g : b ⟶ c) :
    stdSimplex.δ (2 : Fin 3) ≫
        (yonedaEquiv (X := nerve PointedFinSet.{u})).symm (ComposableArrows.mk₂ f g) =
      (yonedaEquiv (X := nerve PointedFinSet.{u})).symm (ComposableArrows.mk₁ f) ∧
    stdSimplex.δ (1 : Fin 3) ≫
        (yonedaEquiv (X := nerve PointedFinSet.{u})).symm (ComposableArrows.mk₂ f g) =
      (yonedaEquiv (X := nerve PointedFinSet.{u})).symm (ComposableArrows.mk₁ (f ≫ g)) ∧
    stdSimplex.δ (0 : Fin 3) ≫
        (yonedaEquiv (X := nerve PointedFinSet.{u})).symm (ComposableArrows.mk₂ f g) =
      (yonedaEquiv (X := nerve PointedFinSet.{u})).symm (ComposableArrows.mk₁ g) := by
  let s : (nerve PointedFinSet.{u}) _⦋1 + 1⦌ := ComposableArrows.mk₂ f g
  have h (i : Fin 3) : stdSimplex.δ i ≫ yonedaEquiv.symm s =
      yonedaEquiv.symm ((nerve PointedFinSet.{u}).δ i s) := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm]
  exact ⟨(h 2).trans (congrArg yonedaEquiv.symm (nerve.δ₂_mk₂_eq f g)),
    (h 1).trans (congrArg yonedaEquiv.symm (nerve.δ₁_mk₂_eq f g)),
    (h 0).trans (congrArg yonedaEquiv.symm (nerve.δ₀_mk₂_eq f g))⟩

private lemma toJoinHom_const_nerve {c x : (nerve PointedFinSet.{u}) _⦋0⦌}
    (α : (nerve PointedFinSet.{u}).Edge c x) :
    rightMappingSpace.toJoinHom
        (SSet.const (rightMappingSpace.obj₀Equiv.symm α) :
          Δ[0] ⟶ ((nerve PointedFinSet.{u}).rightMappingSpace c x : SSet.{u})) =
      (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm α.edge := by
  rw [rightMappingSpace.toJoinHom_def]
  let F : (Δ[0] : SSet.{u}) ⟶ slice (SSet.const x : Δ[0] ⟶ nerve PointedFinSet.{u}) :=
    SSet.const (rightMappingSpace.obj₀Equiv.symm α) ≫
      (rightMappingSpace.fiberSliceIso c x).hom ≫
        (SSet.fiber (slice.π (SSet.const x : Δ[0] ⟶ nerve PointedFinSet.{u})) c).ι
  have h1 : (slice.homEquiv F).1 =
      (slice.objEquiv (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).1 := by
    have h := slice.objEquiv_app_coe F (stdSimplex.obj₀Equiv.symm 0)
    have h0 : yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) = 𝟙 (Δ[0] : SSet.{u}) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [h0, join.map_id, Category.id_comp] at h; exact h.symm
  have hF : F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      (rightMappingSpace.toFiberSliceSimplex
        ((SSet.const (rightMappingSpace.obj₀Equiv.symm α) :
          Δ[0] ⟶ ((nerve PointedFinSet.{u}).rightMappingSpace c x : SSet.{u})).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0))).1 := by
    dsimp only [F]
    simp only [NatTrans.comp_app, types_comp_apply]
    rw [rightMappingSpace.fiberSliceIso_hom_app]; rfl
  have hconst0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
  have hc0 : (SSet.const (rightMappingSpace.obj₀Equiv.symm α) :
        Δ[0] ⟶ ((nerve PointedFinSet.{u}).rightMappingSpace c x : SSet.{u})).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) =
      rightMappingSpace.obj₀Equiv.symm α := by
    rw [const_app]; change ((nerve PointedFinSet.{u}).rightMappingSpace c x : SSet.{u}).map
      (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (rightMappingSpace.obj₀Equiv.symm α) = _
    simp [hconst0]
  rw [h1, hF, hc0, rightMappingSpace.objEquiv_toFiberSliceSimplex_coe,
    rightMappingSpace.obj₀Equiv_symm_apply_coe]

private lemma toJoinHom_fibered_comp_p {O : SSet.{u}} (p : O ⟶ nerve PointedFinSet.{u})
    {c x : O _⦋0⦌}
    (α : (nerve PointedFinSet.{u}).Edge (p.app (op ⦋0⦌) c) (p.app (op ⦋0⦌) x))
    {K : SSet.{u}} (u : K ⟶ (fiberedRightMappingSpace p c x α : SSet.{u})) :
    rightMappingSpace.toJoinHom (u ≫ (fiberedRightMappingSpace p c x α).ι) ≫ p =
      join.map (stdSimplex.isTerminalObj₀.from K) (𝟙 Δ[0]) ≫ (join.stdSimplexIso 0 0).hom ≫
        yonedaEquiv.symm α.edge := by
  have hu : (u ≫ (fiberedRightMappingSpace p c x α).ι) ≫ rightMappingSpace.map c x p =
      stdSimplex.isTerminalObj₀.from K ≫
        (SSet.const (rightMappingSpace.obj₀Equiv.symm α) :
          Δ[0] ⟶ ((nerve PointedFinSet.{u}).rightMappingSpace
            (p.app (op ⦋0⦌) c) (p.app (op ⦋0⦌) x) : SSet.{u})) := by
    rw [comp_const, ← range_le_fiber_iff]
    rintro d _ ⟨z, rfl⟩
    exact (mem_fiber_iff ..).2 ((mem_fiberedRightMappingSpace_iff ..).1 (u.app d z).2)
  rw [rightMappingSpace.toJoinHom_comp, hu, rightMappingSpace.toJoinHom_precomp,
    toJoinHom_const_nerve]

private lemma target_eq_mkObj_one {O : SSet.{u}} {p : O ⟶ nerve PointedFinSet.{u}}
    {n : ℕ} {x y : O _⦋0⦌} {i : Fin n} (e : O.Edge x y)
    (he : (e.map p).edge = ComposableArrows.mk₁ (PointedFinSet.inertProj n i)) :
    p.app (op ⦋0⦌) y = ComposableArrows.mk₀ (PointedFinSet.mkObj 1) := by
  have h0 := congrArg ((nerve PointedFinSet.{u}).δ 0) he
  rw [Edge.map_edge, ← δ_naturality_apply, e.tgt_eq] at h0
  exact h0.trans (ComposableArrows.ext₀ rfl)

private lemma join_δ_comp_mk₂ {K : SSet.{u}} {a b c : PointedFinSet.{u}}
    (f : a ⟶ b) (g : b ⟶ c) :
    join.map (𝟙 K) (stdSimplex.δ (1 : Fin 2)) ≫
        join.map (stdSimplex.isTerminalObj₀.from K) (𝟙 Δ[1]) ≫
        (join.stdSimplexIso 0 1).hom ≫
        (yonedaEquiv (X := nerve PointedFinSet.{u})).symm (ComposableArrows.mk₂ f g) =
      join.map (stdSimplex.isTerminalObj₀.from K) (𝟙 Δ[0]) ≫
        (join.stdSimplexIso 0 0).hom ≫
        (yonedaEquiv (X := nerve PointedFinSet.{u})).symm (ComposableArrows.mk₁ f) ∧
    join.map (𝟙 K) (stdSimplex.δ (0 : Fin 2)) ≫
        join.map (stdSimplex.isTerminalObj₀.from K) (𝟙 Δ[1]) ≫
        (join.stdSimplexIso 0 1).hom ≫
        (yonedaEquiv (X := nerve PointedFinSet.{u})).symm (ComposableArrows.mk₂ f g) =
      join.map (stdSimplex.isTerminalObj₀.from K) (𝟙 Δ[0]) ≫
        (join.stdSimplexIso 0 0).hom ≫
        (yonedaEquiv (X := nerve PointedFinSet.{u})).symm (ComposableArrows.mk₁ (f ≫ g)) := by
  have hsplit (j : Fin 2) :
      join.map (𝟙 K) (stdSimplex.δ j) ≫ join.map (stdSimplex.isTerminalObj₀.from K) (𝟙 Δ[1]) =
        join.map (stdSimplex.isTerminalObj₀.from K) (𝟙 Δ[0]) ≫
          join.map (𝟙 Δ[0]) (stdSimplex.δ j) := by
    rw [← join.map_comp, ← join.map_comp, Category.id_comp, Category.comp_id,
      Category.comp_id, Category.id_comp]
  obtain ⟨h2, h1, -⟩ := δ_comp_yonedaEquiv_symm_mk₂ f g
  refine ⟨?_, ?_⟩
  · rw [reassoc_of% (hsplit 1), reassoc_of% (join_stdSimplex_zero_one_δ 1)]
    exact congrArg _ (congrArg _ h2)
  · rw [reassoc_of% (hsplit 0), reassoc_of% (join_stdSimplex_zero_one_δ 0)]
    exact congrArg _ (congrArg _ h1)

private lemma hasOperadFiberSegal_of_mono {O : SSet.{u}} (p : O ⟶ nerve PointedFinSet.{u})
    [InnerFibration p] [Mono p]
    (hT : ∀ n : ℕ, Nonempty (IsTerminal (operadFiber p n : SSet.{u})))
    (hLift : ∀ (n : ℕ) (i : Fin n),
      ∃ σ : Δ[1] ⟶ O,
        σ ≫ p = (yonedaEquiv (X := nerve PointedFinSet.{u})).symm
          (ComposableArrows.mk₁ (PointedFinSet.inertProj n i)))
    (hCoc : ∀ {x y : O _⦋0⦌} (e : O.Edge x y), e.IsCocartesian p) :
    HasOperadFiberSegal p := by
  intro n
  let hTn := (hT n).some
  let hTpi := isTerminalPi (fun _ : Fin n ↦ (operadFiber p 1 : SSet.{u})) fun _ ↦ (hT 1).some
  let eIso := hTn.uniqueUpToIso hTpi
  have : IsIso (ObjectProperty.homMk
      (X := (⟨(operadFiber p n : SSet.{u}), inferInstance⟩ : QCat.{u}))
      (Y := (⟨∏ᶜ fun _ : Fin n ↦ (operadFiber p 1 : SSet.{u}), inferInstance⟩ : QCat.{u}))
      eIso.hom).hom := by change IsIso eIso.hom; infer_instance
  refine ⟨eIso.hom, QCat.IsCategoricalEquivalence.of_isIso _, fun i ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := hLift n i
  let α : (nerve PointedFinSet.{u}) _⦋1⦌ := ComposableArrows.mk₁ (PointedFinSet.inertProj n i)
  let v (k : ℕ) : (nerve PointedFinSet.{u}) _⦋0⦌ := ComposableArrows.mk₀ (PointedFinSet.mkObj k)
  let H : (operadFiber p n : SSet.{u}) ⊗ Δ[1] ⟶ O := snd _ Δ[1] ≫ σ
  have hHp : H ≫ p = snd _ Δ[1] ≫ yonedaEquiv.symm α := by dsimp [H, α]; rw [Category.assoc, hσ]
  have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ yonedaEquiv.symm α = SSet.const (v n) := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, yonedaEquiv_symm_zero]; congr 1
    exact ComposableArrows.ext₀ rfl
  have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ yonedaEquiv.symm α = SSet.const (v 1) := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, yonedaEquiv_symm_zero]; congr 1
    exact ComposableArrows.ext₀ rfl
  have hι (k : ℕ) : (operadFiber p k).ι ≫ p = SSet.const (v k) :=
    (range_le_fiber_iff _ _ _).1 (by rintro _ _ ⟨z, rfl⟩; exact z.2)
  refine ⟨H, ?_, ?_, hHp, fun _ ↦ hCoc _⟩
  · rw [← cancel_mono p, Category.assoc, hHp, Category.assoc, whiskerLeft_snd_assoc,
      hδ1, hι n, comp_const, comp_const]
  · rw [← cancel_mono p, Category.assoc, hHp, Category.assoc, Category.assoc, Category.assoc,
      whiskerLeft_snd_assoc, hδ0, hι 1, comp_const, comp_const, comp_const, comp_const]

private lemma mappingSegal_of_mono_terminal {O : SSet.{u}} (p : O ⟶ nerve PointedFinSet.{u})
    [Mono p] {c x : O _⦋0⦌} {n : ℕ}
    {hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (PointedFinSet.mkObj n)}
    {y : Fin n → O _⦋0⦌} {e : ∀ i : Fin n, O.Edge x (y i)}
    (he : ∀ i : Fin n, ((e i).map p).edge = ComposableArrows.mk₁ (PointedFinSet.inertProj n i))
    {α : (p.app (op ⦋0⦌) c).obj 0 ⟶ PointedFinSet.mkObj n}
    (hy : ∀ i : Fin n, p.app (op ⦋0⦌) (y i) = ComposableArrows.mk₀ (PointedFinSet.mkObj 1))
    (hT0 : IsTerminal (fiberedRightMappingSpace p c x (pointedFinSetEdge α hx) : SSet.{u}))
    (hTi : ∀ i : Fin n, IsTerminal (fiberedRightMappingSpace p c (y i)
      (pointedFinSetEdge (α ≫ PointedFinSet.inertProj n i) (hy i)) : SSet.{u}))
    (hmk2 : ∀ i : Fin n, ∃ τ : Δ[2] ⟶ O,
      τ ≫ p = (yonedaEquiv (X := nerve PointedFinSet.{u})).symm
        (ComposableArrows.mk₂ α (PointedFinSet.inertProj n i))) :
    let αEdge := pointedFinSetEdge α hx
    let αCompEdge (i : Fin n) := pointedFinSetEdge (α ≫ PointedFinSet.inertProj n i) (hy i)
    ∃ g : (fiberedRightMappingSpace p c x αEdge : SSet.{u}) ⟶
        ∏ᶜ fun i : Fin n ↦ (fiberedRightMappingSpace p c (y i) (αCompEdge i) : SSet.{u}),
      IsWeakHomotopyEquivalence g ∧
      ∀ i : Fin n,
        ∃ H : join (fiberedRightMappingSpace p c x αEdge : SSet.{u}) Δ[1] ⟶ O,
          join.map (𝟙 _) (stdSimplex.δ (1 : Fin 2)) ≫ H =
            rightMappingSpace.toJoinHom (fiberedRightMappingSpace p c x αEdge).ι ∧
          join.map (𝟙 _) (stdSimplex.δ (0 : Fin 2)) ≫ H =
            rightMappingSpace.toJoinHom
              (g ≫ Pi.π _ i ≫ (fiberedRightMappingSpace p c (y i) (αCompEdge i)).ι) ∧
          join.inr _ Δ[1] ≫ H = yonedaEquiv.symm (e i).edge ∧
          H ≫ p = join.map (stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[1]) ≫
            (join.stdSimplexIso 0 1).hom ≫
            (yonedaEquiv (X := nerve PointedFinSet.{u})).symm
              (ComposableArrows.mk₂ α (PointedFinSet.inertProj n i)) := by
  let αEdge := pointedFinSetEdge α hx
  let αCompEdge (i : Fin n) := pointedFinSetEdge (α ≫ PointedFinSet.inertProj n i) (hy i)
  let gIso := hT0.uniqueUpToIso (isTerminalPi _ hTi)
  refine ⟨gIso.hom, inferInstance, fun i ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := hmk2 i
  let H : join (fiberedRightMappingSpace p c x αEdge : SSet.{u}) Δ[1] ⟶ O :=
    join.map (stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[1]) ≫ (join.stdSimplexIso 0 1).hom ≫ τ
  have hHp : H ≫ p = join.map (stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[1]) ≫
      (join.stdSimplexIso 0 1).hom ≫
      (yonedaEquiv (X := nerve PointedFinSet.{u})).symm
        (ComposableArrows.mk₂ α (PointedFinSet.inertProj n i)) := by
    dsimp [H]; rw [Category.assoc, Category.assoc, hτ]
  obtain ⟨hJ1, hJ0⟩ := join_δ_comp_mk₂
    (K := (fiberedRightMappingSpace p c x αEdge : SSet.{u})) α (PointedFinSet.inertProj n i)
  obtain ⟨-, -, hδ0⟩ := δ_comp_yonedaEquiv_symm_mk₂ α (PointedFinSet.inertProj n i)
  refine ⟨H, ?_, ?_, ?_, hHp⟩
  · rw [← cancel_mono p, Category.assoc, hHp]
    have h := toJoinHom_fibered_comp_p p αEdge (𝟙 _)
    rw [Category.id_comp, pointedFinSetEdge_edge] at h
    exact hJ1.trans h.symm
  · rw [← cancel_mono p, Category.assoc, hHp]
    have h := toJoinHom_fibered_comp_p p (αCompEdge i) (gIso.hom ≫ Pi.π _ i)
    rw [Category.assoc, pointedFinSetEdge_edge] at h
    exact hJ0.trans h.symm
  · rw [← cancel_mono p, Category.assoc, hHp, join.inr_map_assoc, Category.id_comp,
      reassoc_of% join_inr_stdSimplexIso_zero_one, hδ0, yonedaEquiv_symm_comp, ← he i]
    rfl

/-- The identity `𝟙 (nerve PointedFinSet.{u})` is a symmetric monoidal $\infty$-category
(equivalently, the terminal $\infty$-operad $\mathrm{Comm}^\otimes$). -/
theorem isSymmetricMonoidalInfinityCat_id_nerve_pointedFinSet :
    IsSymmetricMonoidalInfinityCat (𝟙 (nerve PointedFinSet.{u})) := by
  rw [isSymmetricMonoidalInfinityCat_iff, isInfinityOperad_iff]
  refine ⟨⟨inferInstance, ?_, ?_, ?_⟩, inferInstance⟩
  · intro x m α _
    exact ⟨ComposableArrows.mk₀ m,
      Edge.mk (ComposableArrows.mk₁ α) (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl),
      Edge.isCocartesian_of_isIso _ _, rfl⟩
  · exact hasOperadFiberSegal_of_mono (𝟙 (nerve PointedFinSet.{u}))
      (fun n ↦ ⟨isTerminalFiberId (X := nerve PointedFinSet.{u})
        (ComposableArrows.mk₀ (PointedFinSet.mkObj n))⟩)
      (fun n i ↦ ⟨(yonedaEquiv (X := nerve PointedFinSet.{u})).symm
        (ComposableArrows.mk₁ (PointedFinSet.inertProj n i)), Category.comp_id _⟩)
      (fun e ↦ Edge.isCocartesian_of_isIso e (𝟙 _))
  · intro c n x hx y e he α
    have hy : ∀ i : Fin n, (𝟙 (nerve PointedFinSet.{u}) : _ ⟶ _).app (op ⦋0⦌) (y i) =
        ComposableArrows.mk₀ (PointedFinSet.mkObj 1) :=
      fun i ↦ target_eq_mkObj_one (e i) (he i).2
    refine ⟨hy, mappingSegal_of_mono_terminal (𝟙 (nerve PointedFinSet.{u})) (fun i ↦ (he i).2) hy
      (isTerminalFiberedRightMappingSpaceId c x _)
      (fun i ↦ isTerminalFiberedRightMappingSpaceId c (y i) _)
      (fun i ↦ ⟨(yonedaEquiv (X := nerve PointedFinSet.{u})).symm
        (ComposableArrows.mk₂ α (PointedFinSet.inertProj n i)), Category.comp_id _⟩)⟩

/-! #### Properties of the trivial $\infty$-operad -/

private lemma isInert_map_of_mem_trivialOperad_spine {n : ℕ}
    (σ : ComposableArrows PointedFinSet.{u} n)
    (hstep : ∀ k : Fin n,
      PointedFinSet.IsInert (σ.map (homOfLE (Fin.le_of_lt k.castSucc_lt_succ)))) :
    σ ∈ (trivialOperad.{u}).obj (op ⦋n⦌) := by
  refine (mem_trivialOperad_iff (n := op ⦋n⦌) σ).2 fun i j hij ↦ ?_
  have : ∀ d : ℕ, ∀ (a b : Fin (n + 1)) (hab : a ≤ b), b.1 - a.1 = d →
      PointedFinSet.IsInert (σ.map (homOfLE hab)) := by
    intro d
    induction d with
    | zero =>
      intro a b hab hd; obtain rfl : a = b := Fin.ext (by omega)
      exact (CategoryTheory.Functor.map_id σ a).symm ▸ PointedFinSet.isInert_id _
    | succ d ih =>
      intro a b hab hd
      have ha : a.1 < n := by omega
      let a' : Fin (n + 1) := ⟨a.1 + 1, by omega⟩
      have h1 : a ≤ a' := by change a.1 ≤ a.1 + 1; omega
      have h2 : a' ≤ b := by change a.1 + 1 ≤ b.1; omega
      have hcomp : σ.map (homOfLE hab) = σ.map (homOfLE h1) ≫ σ.map (homOfLE h2) := by
        rw [← σ.map_comp]; rfl
      rw [hcomp]
      exact PointedFinSet.IsInert.comp (hstep ⟨a.1, ha⟩) (ih a' b h2 (by dsimp [a']; omega))
  exact this (j.1 - i.1) i j hij rfl

private lemma isInert_map_of_δ {n : ℕ} {σ : ComposableArrows PointedFinSet.{u} (n + 1)}
    {j : Fin (n + 2)} {a b : Fin (n + 1)} {hab : a ≤ b} {a' b' : Fin (n + 2)} {hab' : a' ≤ b'}
    (ha : j.succAbove a = a') (hb : j.succAbove b = b')
    (h : PointedFinSet.IsInert (((nerve PointedFinSet.{u}).δ j σ).map (homOfLE hab))) :
    PointedFinSet.IsInert (σ.map (homOfLE hab')) := by
  subst ha hb; exact h

/-- The inclusion `trivialOperadProj : trivialOperad ⟶ nerve PointedFinSet` is an inner
fibration. -/
instance innerFibration_trivialOperadProj : InnerFibration trivialOperadProj.{u} := by
  rw [innerFibration_iff]
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {t b} sq ↦ ?_⟩
  rename_i n
  let σ : ComposableArrows PointedFinSet.{u} (n + 2) := yonedaEquiv b
  have hface (j : Fin (n + 3)) (hj : j ≠ i) :
      ∀ (a b : Fin (n + 2)) (hab : a ≤ b),
        PointedFinSet.IsInert (((nerve PointedFinSet.{u}).δ j σ).map (homOfLE hab)) := by
    have h := congrArg yonedaEquiv (horn.ι i j hj ≫= sq.w)
    rw [horn.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp] at h
    have hm : (nerve PointedFinSet.{u}).δ j σ ∈ (trivialOperad.{u}).obj (op ⦋n + 1⦌) := by
      rw [← h, ← Category.assoc, yonedaEquiv_comp]
      exact (yonedaEquiv (horn.ι i j hj ≫ t)).2
    exact (mem_trivialOperad_iff _).1 hm
  have hσ : σ ∈ (trivialOperad.{u}).obj (op ⦋n + 2⦌) := by
    refine isInert_map_of_mem_trivialOperad_spine σ fun k ↦ ?_
    by_cases hk0 : k.1 = 0
    · exact isInert_map_of_δ
        (by ext; rw [Fin.succAbove_last_apply]; simp [hk0])
        (by ext; rw [Fin.succAbove_last_apply]; simp [hk0])
        (hface (Fin.last (n + 2)) (ne_of_gt hn) 0 1 (Fin.zero_le _))
    · have hklt : k.1 < n + 2 := k.2
      exact isInert_map_of_δ
        (by ext; simp [Fin.succAbove]; omega)
        (by ext; simp [Fin.succAbove])
        (hface 0 (ne_of_lt h0) ⟨k.1 - 1, by omega⟩ ⟨k.1, hklt⟩ (by change k.1 - 1 ≤ k.1; omega))
  let l : Δ[n + 2] ⟶ (trivialOperad.{u} : SSet.{u}) := yonedaEquiv.symm ⟨σ, hσ⟩
  have hrb : l ≫ trivialOperadProj.{u} = b :=
    yonedaEquiv.injective (by rw [yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl)
  refine ⟨⟨⟨l, ?_, hrb⟩⟩⟩
  rw [← cancel_mono trivialOperadProj.{u}, Category.assoc, hrb, sq.w]

private def skipOneHom (k : ℕ) : ⦋0 + k + 1⦌ ⟶ ⦋1 + k + 1⦌ :=
  SimplexCategory.mkHom
    ⟨fun j ↦ if j.1 = 0 then 0 else ⟨j.1 + 1, by omega⟩, fun a b h ↦ by
      have hab : a.1 ≤ b.1 := h
      dsimp only
      split_ifs <;> simp only [Fin.le_def, Fin.val_zero] <;> omega⟩

private lemma skipOneHom_apply (k : ℕ) (j : Fin (0 + k + 1 + 1)) :
    (skipOneHom k).toOrderHom j =
      (if j.1 = 0 then 0 else ⟨j.1 + 1, by omega⟩ : Fin (1 + k + 1 + 1)) := rfl

private lemma join_inl_stdSimplexIso_one (k : ℕ) :
    SSet.stdSimplex.map (SimplexCategory.mkHom
        ⟨fun i : Fin 2 ↦ Fin.castLE (by omega : 2 ≤ 1 + k + 1 + 1) i, fun _ _ h ↦ h⟩) ≫
        (join.stdSimplexIso.{u} 1 k).inv =
      join.inl Δ[1] Δ[k] := by
  rw [Iso.comp_inv_eq]; apply yonedaEquiv.injective; refine stdSimplex.ext _ _ fun j ↦ ?_
  rw [yonedaEquiv_map, join.yonedaEquiv_inl_comp_stdSimplexIso_hom j]
  exact Fin.ext (by rw [stdSimplex.objEquiv_symm_apply]; rfl)

private lemma stdSimplex_skipOne_join_stdSimplexIso (k : ℕ) :
    SSet.stdSimplex.map (skipOneHom k) ≫ (join.stdSimplexIso.{u} 1 k).inv =
      (join.stdSimplexIso.{u} 0 k).inv ≫ join.map (stdSimplex.δ (1 : Fin 2)) (𝟙 Δ[k]) := by
  rw [Iso.comp_inv_eq, Category.assoc]; apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun j ↦ ?_
  have hL := join.yonedaEquiv_stdSimplexIso_inv_map_hom
    (f := SimplexCategory.δ (1 : Fin 2)) (g := 𝟙 ⦋k⦌) j
  rw [CategoryTheory.Functor.map_id SSet.stdSimplex] at hL
  rw [yonedaEquiv_map, stdSimplex.objEquiv_symm_apply]
  change _ = (yonedaEquiv ((join.stdSimplexIso 0 k).inv ≫
    join.map (SSet.stdSimplex.{u}.map (SimplexCategory.δ (1 : Fin 2))) (𝟙 Δ[k]) ≫
    (join.stdSimplexIso (0 + 1) k).hom)) j
  rw [hL, skipOneHom_apply]
  apply Fin.ext
  by_cases hj0 : j.1 = 0
  · simp [hj0, SimplexCategory.δ, Fin.succAbove]
  · have hjgt : ¬ j.1 ≤ 0 := by omega
    simp only [hj0, hjgt, ↓reduceIte, Fin.val_mk]
    change j.1 + 1 = 0 + 1 + 1 + (j.1 - (0 + 1))
    omega

private lemma isInert_map_of_map {m n : ℕ} {f : ⦋m⦌ ⟶ ⦋n⦌}
    {σ : ComposableArrows PointedFinSet.{u} n}
    {a b : Fin (m + 1)} {hab : a ≤ b} {a' b' : Fin (n + 1)} {hab' : a' ≤ b'}
    (ha : f.toOrderHom a = a') (hb : f.toOrderHom b = b')
    (h : PointedFinSet.IsInert (((nerve PointedFinSet.{u}).map f.op σ).map (homOfLE hab))) :
    PointedFinSet.IsInert (σ.map (homOfLE hab')) := by
  subst ha hb; exact h

/-- Every edge of `trivialOperad` is `trivialOperadProj`-cocartesian. -/
theorem isCocartesian_trivialOperadProj {x y : (trivialOperad.{u} : SSet.{u}) _⦋0⦌}
    (e : (trivialOperad.{u} : SSet.{u}).Edge x y) :
    e.IsCocartesian trivialOperadProj.{u} := by
  rw [Edge.isCocartesian_iff]
  let p := trivialOperadProj.{u}
  let σ : Δ[1] ⟶ (trivialOperad.{u} : SSet.{u}) := yonedaEquiv.symm e.edge
  let i₁ : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
  let f₁ : coslice (i₁ ≫ σ) ⟶ coslice (i₁ ≫ σ ≫ p) := coslice.map (𝟙 Δ[0]) p (by simp)
  let f₂ : coslice (σ ≫ p) ⟶ coslice (i₁ ≫ σ ≫ p) :=
    coslice.map i₁ (𝟙 (nerve PointedFinSet.{u})) (by simp)
  let r := coslice.restrictionMap i₁ p σ
  suffices IsIso r from MorphismProperty.rlp_of_isIso _ _
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  cases d using Opposite.rec with | op d =>
  cases d using SimplexCategory.rec with | _ k =>
  rw [isIso_iff_bijective]
  refine ⟨fun a b hab ↦ ?_, fun z ↦ ?_⟩
  · have hEq : yonedaEquiv.symm a ≫ r = yonedaEquiv.symm b ≫ r :=
      yonedaEquiv.injective (by rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, hab])
    have hsnd := congrArg (fun g ↦ (coslice.homEquiv (g ≫ Limits.pullback.snd f₁ f₂)).1) hEq
    have hcalc (c : (coslice σ) _⦋k⦌) :
        (coslice.homEquiv ((yonedaEquiv.symm c ≫ r) ≫ Limits.pullback.snd f₁ f₂)).1 =
          (coslice.homEquiv (yonedaEquiv.symm c)).1 ≫ p := by
      have h1 : (yonedaEquiv.symm c ≫ r) ≫ Limits.pullback.snd f₁ f₂ =
          yonedaEquiv.symm c ≫ coslice.map (𝟙 Δ[1]) p (by simp) := by
        rw [Category.assoc (yonedaEquiv.symm c) r (Limits.pullback.snd f₁ f₂),
          coslice.restrictionMap_snd]
      rw [h1, coslice.homEquiv_comp_map_coe, join.map_id, Category.id_comp]
    rw [hcalc a, hcalc b] at hsnd
    exact yonedaEquiv.symm.injective (coslice.hom_ext ((cancel_mono p).1 hsnd))
  · let g : Δ[k] ⟶ Limits.pullback f₁ f₂ := yonedaEquiv.symm z
    let u₁ : join Δ[0] Δ[k] ⟶ (trivialOperad.{u} : SSet.{u}) :=
      (coslice.homEquiv (g ≫ Limits.pullback.fst f₁ f₂)).1
    let u₂ : join Δ[1] Δ[k] ⟶ nerve PointedFinSet.{u} :=
      (coslice.homEquiv (g ≫ Limits.pullback.snd f₁ f₂)).1
    have h1 : join.inl Δ[1] Δ[k] ≫ u₂ = σ ≫ p := (coslice.homEquiv _).2
    have h12 : join.map i₁ (𝟙 Δ[k]) ≫ u₂ = u₁ ≫ p := by
      have h := congrArg (fun F ↦ (coslice.homEquiv F).1)
        (g ≫= Limits.pullback.condition (f := f₁) (g := f₂))
      have hL : (coslice.homEquiv (g ≫ Limits.pullback.fst f₁ f₂ ≫ f₁)).1 = u₁ ≫ p := by
        rw [← Category.assoc g (Limits.pullback.fst f₁ f₂) f₁,
          coslice.homEquiv_comp_map_coe, join.map_id, Category.id_comp]
      have hR : (coslice.homEquiv (g ≫ Limits.pullback.snd f₁ f₂ ≫ f₂)).1 =
          join.map i₁ (𝟙 Δ[k]) ≫ u₂ := by
        rw [← Category.assoc g (Limits.pullback.snd f₁ f₂) f₂,
          coslice.homEquiv_comp_map_coe, Category.comp_id]
      exact hR.symm.trans (h.symm.trans hL)
    let α₂ : (nerve PointedFinSet.{u}) _⦋1 + k + 1⦌ :=
      yonedaEquiv ((join.stdSimplexIso 1 k).inv ≫ u₂)
    have h01 : PointedFinSet.IsInert
        ((α₂ : ComposableArrows PointedFinSet.{u} (1 + k + 1)).map
          (homOfLE (Fin.zero_le (1 : Fin (1 + k + 1 + 1))))) := by
      let ι₀₁ : ⦋1⦌ ⟶ ⦋1 + k + 1⦌ :=
        SimplexCategory.mkHom ⟨fun j ↦ Fin.castLE (by omega) j, fun _ _ h ↦ h⟩
      have hι : (nerve PointedFinSet.{u}).map ι₀₁.op α₂ = (yonedaEquiv σ).1 := by
        dsimp [α₂]
        rw [yonedaEquiv_naturality, reassoc_of% (join_inl_stdSimplexIso_one k), h1,
          yonedaEquiv_comp]; rfl
      have h0 : PointedFinSet.IsInert (((nerve PointedFinSet.{u}).map ι₀₁.op α₂).map' 0 1) :=
        hι.symm ▸ (mem_trivialOperad_iff _).1 (yonedaEquiv σ).2 0 1 (by decide)
      exact h0
    have hδ1 : (nerve PointedFinSet.{u}).map (skipOneHom k).op α₂ ∈
        (trivialOperad.{u}).obj (op ⦋0 + k + 1⦌) := by
      have h : (nerve PointedFinSet.{u}).map (skipOneHom k).op α₂ =
          (yonedaEquiv ((join.stdSimplexIso 0 k).inv ≫ u₁)).1 := by
        dsimp [α₂]
        rw [yonedaEquiv_naturality, reassoc_of% (stdSimplex_skipOne_join_stdSimplexIso k),
          h12, ← Category.assoc, yonedaEquiv_comp]; rfl
      exact h.symm ▸ (yonedaEquiv ((join.stdSimplexIso 0 k).inv ≫ u₁)).2
    have h1val : (1 : Fin (1 + k + 1 + 1)).1 = 1 := by
      rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    have hskip (c : Fin (1 + k + 1 + 1)) (hc : c ≠ 1) :
        (skipOneHom k).toOrderHom
          (if c.1 = 0 then (0 : Fin (0 + k + 1 + 1)) else ⟨c.1 - 1, by omega⟩ :
            Fin (0 + k + 1 + 1)) = c := by
      rw [skipOneHom_apply]
      apply Fin.ext
      by_cases h0 : c.1 = 0
      · simp [h0]
      · have hc1 : c.1 ≠ 1 := fun h ↦ hc (Fin.ext (h.trans h1val.symm))
        have hsub : c.1 - 1 ≠ 0 := by omega
        simp only [h0, ↓reduceIte, Fin.val_mk, hsub]
        omega
    have h_ne1 {a b : Fin (1 + k + 1 + 1)} (hab : a ≤ b) (ha : a ≠ 1) (hb : b ≠ 1) :
        PointedFinSet.IsInert
          ((α₂ : ComposableArrows PointedFinSet.{u} (1 + k + 1)).map (homOfLE hab)) := by
      let a' : Fin (0 + k + 1 + 1) := if a.1 = 0 then 0 else ⟨a.1 - 1, by omega⟩
      let b' : Fin (0 + k + 1 + 1) := if b.1 = 0 then 0 else ⟨b.1 - 1, by omega⟩
      have hab' : a' ≤ b' := by
        have habN : a.1 ≤ b.1 := hab
        change a'.1 ≤ b'.1; dsimp [a', b']
        split_ifs <;> simp only [Fin.val_zero] <;> omega
      exact isInert_map_of_map (hskip a ha) (hskip b hb)
        ((mem_trivialOperad_iff _).1 hδ1 a' b' hab')
    have hα₂ : α₂ ∈ (trivialOperad.{u}).obj (op ⦋1 + k + 1⦌) := by
      rw [mem_trivialOperad_iff]
      intro a b hab
      dsimp only [unop_op, SimplexCategory.len_mk] at a b hab
      by_cases heq : a = b
      · subst heq; exact (CategoryTheory.Functor.map_id α₂ a).symm ▸ PointedFinSet.isInert_id _
      · by_cases hb1 : b = 1
        · subst hb1
          have ha0 : a = 0 := Fin.ext (by
            have hle : a.1 ≤ (1 : Fin (1 + k + 1 + 1)).1 := hab
            have hne : a.1 ≠ (1 : Fin (1 + k + 1 + 1)).1 := fun h ↦ heq (Fin.ext h)
            rw [h1val] at hle hne
            simp only [Fin.val_zero]
            omega)
          subst ha0; exact h01
        · by_cases ha1 : a = 1
          · subst ha1
            have h0ne1 : (0 : Fin (1 + k + 1 + 1)) ≠ 1 := fun h ↦ by
              have := congrArg Fin.val h; simp at this
            have h0b := h_ne1 (Fin.zero_le b) h0ne1 hb1
            have hcomp : α₂.map (homOfLE (Fin.zero_le (1 : Fin (1 + k + 1 + 1)))) ≫
                α₂.map (homOfLE hab) = α₂.map (homOfLE (Fin.zero_le b)) := by
              rw [← α₂.map_comp]; rfl
            exact PointedFinSet.IsInert.of_comp_left h01 (hcomp.symm ▸ h0b)
          · exact h_ne1 hab ha1 hb1
    let u : join Δ[1] Δ[k] ⟶ (trivialOperad.{u} : SSet.{u}) :=
      (join.stdSimplexIso 1 k).hom ≫ yonedaEquiv.symm ⟨α₂, hα₂⟩
    have hup : u ≫ p = u₂ := by
      dsimp [u]
      rw [Category.assoc, yonedaEquiv_symm_comp,
        show p.app (op ⦋1 + k + 1⦌) ⟨α₂, hα₂⟩ = α₂ from rfl, Equiv.symm_apply_apply,
        Iso.hom_inv_id_assoc]
    let w : Δ[k] ⟶ coslice σ := coslice.homEquiv.symm ⟨u, by
      rw [← cancel_mono p, Category.assoc, hup, h1]⟩
    have hwr : w ≫ r = g := by
      apply Limits.pullback.hom_ext
      · apply coslice.hom_ext
        rw [Category.assoc, coslice.restrictionMap_fst, coslice.homEquiv_comp_map_coe,
          Equiv.apply_symm_apply, Category.comp_id, ← cancel_mono p, Category.assoc, hup, h12]
      · apply coslice.hom_ext
        rw [Category.assoc, coslice.restrictionMap_snd, coslice.homEquiv_comp_map_coe,
          Equiv.apply_symm_apply, join.map_id, Category.id_comp, hup]
    exact ⟨yonedaEquiv w, by rw [← yonedaEquiv_comp, hwr]; exact Equiv.apply_symm_apply _ z⟩

private noncomputable def isTerminalOperadFiberTrivial (n : ℕ) :
    IsTerminal (operadFiber trivialOperadProj.{u} n : SSet.{u}) := by
  let v₀ : (trivialOperad.{u} : SSet.{u}) _⦋0⦌ :=
    ⟨ComposableArrows.mk₀ (PointedFinSet.mkObj n), mk₀_mem_trivialOperad _⟩
  refine IsTerminal.ofUniqueHom (fun Z ↦ Subcomplex.lift (SSet.const v₀) (by
    rintro d _ ⟨z, rfl⟩; exact (mem_fiber_iff _ _ _).2 (by rw [const_app]; rfl))) fun Z g ↦ ?_
  ext d z; exact Subtype.ext (Subtype.ext ((mem_fiber_iff _ _ _).1 (g.app d z).2))

private lemma isTerminalFiberedRightMappingSpaceTrivial
    {c x : (trivialOperad.{u} : SSet.{u}) _⦋0⦌}
    {m : PointedFinSet.{u}} {α : (trivialOperadProj.app (op ⦋0⦌) c).obj 0 ⟶ m}
    (hx : trivialOperadProj.app (op ⦋0⦌) x = ComposableArrows.mk₀ m)
    (hα : PointedFinSet.IsInert α) :
    Nonempty (IsTerminal (fiberedRightMappingSpace trivialOperadProj.{u} c x
      (pointedFinSetEdge α hx) : SSet.{u})) := by
  let e₀ : (trivialOperad.{u} : SSet.{u}).Edge c x :=
    Edge.mk ⟨(pointedFinSetEdge α hx).edge,
        (mem_trivialOperad_one_iff _).2 (by rw [pointedFinSetEdge_edge]; exact hα)⟩
      (Subtype.ext (pointedFinSetEdge α hx).src_eq) (Subtype.ext (pointedFinSetEdge α hx).tgt_eq)
  let v₀ : ((trivialOperad.{u} : SSet.{u}).rightMappingSpace c x : SSet.{u}) _⦋0⦌ :=
    rightMappingSpace.obj₀Equiv.symm e₀
  have hv₀ : (rightMappingSpace.map c x trivialOperadProj.{u}).app (op ⦋0⦌) v₀ =
      rightMappingSpace.obj₀Equiv.symm (pointedFinSetEdge α hx) :=
    Subtype.ext (by
      rw [rightMappingSpace.map_app_coe, rightMappingSpace.obj₀Equiv_symm_apply_coe,
        rightMappingSpace.obj₀Equiv_symm_apply_coe]; rfl)
  have hlift (Z : SSet.{u}) : Subcomplex.range (SSet.const v₀ : Z ⟶ _) ≤
      fiberedRightMappingSpace trivialOperadProj.{u} c x (pointedFinSetEdge α hx) := by
    rintro d _ ⟨z, rfl⟩
    rw [mem_fiberedRightMappingSpace_iff]
    change (rightMappingSpace.map c x trivialOperadProj.{u}).app d
      (((trivialOperad.{u} : SSet.{u}).rightMappingSpace c x : SSet.{u}).map
        (d.unop.const ⦋0⦌ 0).op v₀) = _
    rw [NatTrans.naturality_apply, hv₀]
  refine ⟨IsTerminal.ofUniqueHom (fun Z ↦ Subcomplex.lift (SSet.const v₀) (hlift Z)) fun Z g ↦ ?_⟩
  ext d z
  have hg := congrArg Subtype.val ((mem_fiberedRightMappingSpace_iff _ _ _ _ _).1 (g.app d z).2)
  rw [rightMappingSpace.map_app_coe] at hg
  have hrhs := congrArg Subtype.val ((mem_fiberedRightMappingSpace_iff _ _ _ _ _).1
    ((Subcomplex.lift (SSet.const v₀) (hlift Z)).app d z).2)
  rw [rightMappingSpace.map_app_coe] at hrhs
  exact Subtype.ext (Subtype.ext (Subtype.ext (hg.trans hrhs.symm)))

private lemma not_nonempty_fiberedRightMappingSpaceTrivial
    {c x : (trivialOperad.{u} : SSet.{u}) _⦋0⦌}
    {m : PointedFinSet.{u}} {α : (trivialOperadProj.app (op ⦋0⦌) c).obj 0 ⟶ m}
    (hx : trivialOperadProj.app (op ⦋0⦌) x = ComposableArrows.mk₀ m)
    (hα : ¬ PointedFinSet.IsInert α) :
    ¬ (fiberedRightMappingSpace trivialOperadProj.{u} c x
      (pointedFinSetEdge α hx) : SSet.{u}).Nonempty := by
  rintro ⟨s⟩
  have h := congrArg Subtype.val ((mem_fiberedRightMappingSpace_iff _ _ _ _ _).1 s.2)
  rw [rightMappingSpace.map_app_coe] at h
  have hconst0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
  simp only [unop_op, hconst0, op_id, CategoryTheory.Functor.map_id, id_apply] at h
  rw [rightMappingSpace.obj₀Equiv_symm_apply_coe] at h
  change (s.1.1 : (trivialOperad.{u} : SSet.{u}) _⦋1⦌).1 = (pointedFinSetEdge α hx).edge at h
  have hmem : (pointedFinSetEdge α hx).edge ∈ (trivialOperad.{u}).obj (op ⦋1⦌) :=
    h ▸ (s.1.1.2 : (s.1.1 : (trivialOperad.{u} : SSet.{u}) _⦋1⦌).1 ∈
      (trivialOperad.{u}).obj (op ⦋1⦌))
  have hin := (mem_trivialOperad_one_iff _).1 hmem
  rw [pointedFinSetEdge_edge] at hin
  exact hα hin

/-- The trivial $\infty$-operad `trivialOperadProj` is an inert $\infty$-operad. -/
theorem isInertInfinityOperad_trivialOperadProj :
    IsInertInfinityOperad trivialOperadProj.{u} := by
  rw [isInertInfinityOperad_iff, isInfinityOperad_iff]
  refine ⟨⟨inferInstance, ?_, ?_, ?_⟩,
    fun e ↦ (isInertEdge_iff ..).2 ((mem_trivialOperad_one_iff e.1).1 e.2)⟩
  · intro x m α hα
    let y : (trivialOperad.{u} : SSet.{u}) _⦋0⦌ :=
      ⟨ComposableArrows.mk₀ m, mk₀_mem_trivialOperad m⟩
    let e : (trivialOperad.{u} : SSet.{u}).Edge x y :=
      Edge.mk ⟨ComposableArrows.mk₁ α, (mem_trivialOperad_one_iff _).2 hα⟩
        (Subtype.ext (ComposableArrows.ext₀ rfl)) (Subtype.ext (ComposableArrows.ext₀ rfl))
    exact ⟨y, e, isCocartesian_trivialOperadProj e, rfl⟩
  · exact hasOperadFiberSegal_of_mono trivialOperadProj.{u}
      (fun n ↦ ⟨isTerminalOperadFiberTrivial.{u} n⟩)
      (fun n i ↦ ⟨yonedaEquiv.symm ⟨ComposableArrows.mk₁ (PointedFinSet.inertProj n i),
          (mem_trivialOperad_one_iff _).2 (PointedFinSet.isInert_inertProj n i)⟩,
        by rw [yonedaEquiv_symm_comp]; rfl⟩)
      (fun e ↦ isCocartesian_trivialOperadProj e)
  · intro c n x hx y e he α
    have hy : ∀ i : Fin n, trivialOperadProj.{u}.app (op ⦋0⦌) (y i) =
        ComposableArrows.mk₀ (PointedFinSet.mkObj 1) :=
      fun i ↦ target_eq_mkObj_one (e i) (he i).2
    refine ⟨hy, ?_⟩
    let αEdge := pointedFinSetEdge α hx
    let αCompEdge (i : Fin n) := pointedFinSetEdge (α ≫ PointedFinSet.inertProj n i) (hy i)
    by_cases hα : PointedFinSet.IsInert α
    · obtain ⟨hT0⟩ := isTerminalFiberedRightMappingSpaceTrivial hx hα
      have hTi : ∀ i : Fin n,
          Nonempty (IsTerminal (fiberedRightMappingSpace trivialOperadProj.{u} c (y i)
            (αCompEdge i) : SSet.{u})) :=
        fun i ↦ isTerminalFiberedRightMappingSpaceTrivial (hy i)
          (hα.comp (PointedFinSet.isInert_inertProj n i))
      refine mappingSegal_of_mono_terminal trivialOperadProj.{u} (fun i ↦ (he i).2) hy hT0
        (fun i ↦ (hTi i).some) fun i ↦ ?_
      have hmk2 : ComposableArrows.mk₂ α (PointedFinSet.inertProj n i) ∈
          (trivialOperad.{u}).obj (op ⦋2⦌) :=
        isInert_map_of_mem_trivialOperad_spine _ fun k ↦ by
          fin_cases k
          · exact hα
          · exact PointedFinSet.isInert_inertProj n i
      exact ⟨yonedaEquiv.symm ⟨ComposableArrows.mk₂ α (PointedFinSet.inertProj n i), hmk2⟩,
        by rw [yonedaEquiv_symm_comp]; rfl⟩
    · have hEmpty0 := not_nonempty_fiberedRightMappingSpaceTrivial hx hα
      have hExists : ∃ i₀ : Fin n, ¬ PointedFinSet.IsInert (α ≫ PointedFinSet.inertProj n i₀) := by
        by_contra hall; push Not at hall
        exact hα ((PointedFinSet.isInert_iff_forall_comp_inertProj α).2 hall)
      obtain ⟨i₀, hi₀⟩ := hExists
      let F := fun i : Fin n ↦
        (fiberedRightMappingSpace trivialOperadProj.{u} c (y i) (αCompEdge i) : SSet.{u})
      have hEmptyPi : ¬ (∏ᶜ F).Nonempty := fun ⟨v⟩ ↦
        not_nonempty_fiberedRightMappingSpaceTrivial (hy i₀) hi₀ ⟨(Pi.π F i₀).app (op ⦋0⦌) v⟩
      let gIso := (isInitialOfNotNonempty hEmpty0).uniqueUpToIso (isInitialOfNotNonempty hEmptyPi)
      refine ⟨gIso.hom, inferInstance, fun i ↦ ?_⟩
      have : IsIso (join.inr (fiberedRightMappingSpace trivialOperadProj.{u} c x αEdge : SSet.{u})
          Δ[1]) := join.isIso_inr hEmpty0
      have : IsIso (join.inr (fiberedRightMappingSpace trivialOperadProj.{u} c x αEdge : SSet.{u})
          Δ[0]) := join.isIso_inr hEmpty0
      let H : join (fiberedRightMappingSpace trivialOperadProj.{u} c x αEdge : SSet.{u}) Δ[1] ⟶
          (trivialOperad.{u} : SSet.{u}) :=
        inv (join.inr _ Δ[1]) ≫ yonedaEquiv.symm (e i).edge
      obtain ⟨-, -, hδ0⟩ := δ_comp_yonedaEquiv_symm_mk₂ α (PointedFinSet.inertProj n i)
      refine ⟨H, ?_, ?_, by simp [H], ?_⟩
      · rw [← cancel_epi (join.inr _ Δ[0]), join.inr_map_assoc,
          rightMappingSpace.inr_comp_toJoinHom]
        dsimp [H]
        rw [IsIso.hom_inv_id_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, (e i).src_eq,
          yonedaEquiv_symm_zero]
      · rw [← cancel_epi (join.inr _ Δ[0]), join.inr_map_assoc,
          rightMappingSpace.inr_comp_toJoinHom]
        dsimp [H]
        rw [IsIso.hom_inv_id_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, (e i).tgt_eq,
          yonedaEquiv_symm_zero]
      · rw [← cancel_epi (join.inr _ Δ[1])]
        have hLHS : join.inr (fiberedRightMappingSpace trivialOperadProj.{u} c x αEdge : SSet.{u})
            Δ[1] ≫ H ≫ trivialOperadProj.{u} =
            yonedaEquiv.symm (e i).edge ≫ trivialOperadProj.{u} := by
          dsimp only [H]; rw [Category.assoc, IsIso.hom_inv_id_assoc]
        rw [hLHS, join.inr_map_assoc, Category.id_comp,
          reassoc_of% join_inr_stdSimplexIso_zero_one, hδ0, yonedaEquiv_symm_comp, ← (he i).2]
        rfl

/-- The trivial $\infty$-operad `trivialOperadProj` is a single-colored $\infty$-operad. -/
theorem isSingleColoredInfinityOperad_trivialOperadProj :
    IsSingleColoredInfinityOperad trivialOperadProj.{u} := by
  rw [isSingleColoredInfinityOperad_iff]
  refine ⟨((isInertInfinityOperad_iff _).1 isInertInfinityOperad_trivialOperadProj).1, ?_⟩
  have hT1 := isTerminalOperadFiberTrivial.{u} 1
  have : IsIso (ObjectProperty.homMk
      (X := (⟨(operadFiber trivialOperadProj.{u} 1 : SSet.{u}), inferInstance⟩ : QCat.{u}))
      (Y := (⟨(Δ[0] : SSet.{u}), quasicategory_of_isTerminal stdSimplex.isTerminalObj₀⟩ : QCat.{u}))
      (stdSimplex.isTerminalObj₀.from _)).hom := by
    change IsIso (stdSimplex.isTerminalObj₀.from _)
    rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _)
      (hT1.uniqueUpToIso stdSimplex.isTerminalObj₀).hom]
    infer_instance
  exact QCat.IsCategoricalEquivalence.of_isIso _

/-- The trivial $\infty$-operad `trivialOperadProj` is not a symmetric monoidal $\infty$-category,
since active morphisms such as `activeUnique 2` admit no lift in `trivialOperad`. -/
theorem not_isSymmetricMonoidalInfinityCat_trivialOperadProj :
    ¬ IsSymmetricMonoidalInfinityCat trivialOperadProj.{u} := by
  intro h
  obtain ⟨-, hcoc⟩ := (isSymmetricMonoidalInfinityCat_iff _).1 h
  let x : (trivialOperad.{u} : SSet.{u}) _⦋0⦌ :=
    ⟨ComposableArrows.mk₀ (PointedFinSet.mkObj 2), mk₀_mem_trivialOperad _⟩
  let e : (nerve PointedFinSet.{u}).Edge (trivialOperadProj.app (op ⦋0⦌) x)
      (ComposableArrows.mk₀ (PointedFinSet.mkObj 1)) :=
    Edge.mk (ComposableArrows.mk₁ (PointedFinSet.activeUnique 2))
      (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
  obtain ⟨_, f, -, hfe⟩ := CocartesianFibration.exists_isCocartesian_lift (p := trivialOperadProj) e
  have hin : PointedFinSet.IsInert (PointedFinSet.activeUnique.{u} 2) := by
    change f.edge.1 = ComposableArrows.mk₁ (PointedFinSet.activeUnique.{u} 2) at hfe
    exact (mem_trivialOperad_one_iff _).1 (hfe ▸ f.edge.2)
  exact PointedFinSet.not_isInert_activeUnique_of_ne_one (by decide) hin

/-- The initial map `initial.to (nerve PointedFinSet.{u})` is not a single-colored
$\infty$-operad, because its fiber over $\langle 1 \rangle$ is empty while `Δ[0]` is nonempty. -/
theorem not_isSingleColoredInfinityOperad_initial :
    ¬ IsSingleColoredInfinityOperad (initial.to (nerve PointedFinSet.{u})) := by
  intro h
  obtain ⟨_, heq⟩ := (isSingleColoredInfinityOperad_iff _).1 h
  obtain ⟨e, -⟩ := (QCat.isCategoricalEquivalence_iff_exists_equivalence _).1 heq
  let v : (⊥_ SSet.{u}) _⦋0⦌ := (e.inv.hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).1
  let φ : (⊥_ SSet.{u}) ⟶ (CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 1} :=
    initial.to _
  exact (φ.app (op ⦋0⦌) v).elim

end SSet
