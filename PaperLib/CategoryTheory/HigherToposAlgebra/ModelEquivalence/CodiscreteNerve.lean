module

public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.JoyalFibration
public import PaperLib.CategoryTheory.InfinityCategory.KanCore
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.PushoutProduct

import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration

/-!
# Codiscrete Nerve Contraction and Evaluation Trivial Fibrations

This module establishes the third pillar of the Joyal model structure lifting machinery:

1. `SSet.leftAnodyneExtensions_vertex_nerve_codiscrete`: every vertex inclusion
   `Δ[0] ⟶ nerve (Codiscrete α)` is a left anodyne extension.
2. `SSet.evalAt_nerve_codiscrete_rlp_monomorphisms`: for any type `α`, vertex `x` of
   `nerve (Codiscrete α)`, and quasicategory `Z`, the evaluation map
   `evalAt x Z : Fun(nerve (Codiscrete α), Z) ⟶ Z` lies in `(monomorphisms SSet).rlp`.
3. `SSet.eval0_codiscreteBool_rlp_monomorphisms`: specialization to `J = nerve (Codiscrete Bool)`.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite Simplicial HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

universe u

namespace SSet

private lemma stdSimplex_zero_eq {n : ℕ} (x y : (Δ[0] : SSet.{u}) _⦋n⦌) : x = y :=
  stdSimplex.ext _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm

private lemma const_eq_terminal_comp {A X : SSet.{u}} (x : X _⦋0⦌) :
    (const x : A ⟶ X) = stdSimplex.isTerminalObj₀.from A ≫ yonedaEquiv.symm x := by
  rw [yonedaEquiv_symm_zero, comp_const]

private lemma const_one_eq_σ_zero :
    SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 := by
  ext i; fin_cases i <;> rfl

private lemma horn_one_zero_ι_eq_const :
    (Λ[1, (0 : Fin 1).castSucc] : (Δ[1] : SSet.{u}).Subcomplex).ι =
      const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
  ext ⟨k⟩ x
  apply stdSimplex.ext
  intro j
  obtain ⟨u, hu0, hu_not⟩ := (mem_horn_iff_notMem_range x.1 (0 : Fin 1).castSucc).1 x.2
  have hu1 : u = 1 := by
    fin_cases u
    · exact absurd rfl hu0
    · rfl
  subst hu1
  have hne : stdSimplex.objEquiv x.1 j ≠ 1 := fun h ↦ hu_not ⟨j, h⟩
  have hv : stdSimplex.objEquiv x.1 j = 0 := by
    generalize h : stdSimplex.objEquiv x.1 j = val at hne ⊢
    fin_cases val
    · rfl
    · exact absurd rfl hne
  exact hv

private lemma vertex_mem_boundary_of_pos' {n : ℕ} (hn : 0 < n) (v : Δ[n] _⦋0⦌) :
    v ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
  rw [mem_boundary_iff_notMem_range]
  let v0 : Fin (n + 1) := stdSimplex.obj₀Equiv v
  have hex : ∃ u : Fin (n + 1), u ≠ v0 := by
    by_cases hv : v0 = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, fun h ↦ by
        have := congrArg Fin.val (h.trans hv); simp at this⟩
    · exact ⟨⟨0, by omega⟩, fun h ↦ hv h.symm⟩
  obtain ⟨u, hu⟩ := hex
  exact ⟨u, fun ⟨j, hj⟩ ↦ by fin_cases j; exact hu hj.symm⟩

private lemma card_init_edge_le' (m : ℕ) (hm : 0 < m)
    (a : Fin (m + 2)) (ha : a = (0 : Fin (m + 1)).castSucc) :
    ({a, (0 : Fin (m + 2)), (1 : Fin (m + 2))} : Finset (Fin (m + 2))).card ≤ m + 1 := by
  subst ha
  have hsub : ({(0 : Fin (m + 1)).castSucc, 0, 1} : Finset (Fin (m + 2))) = {0, 1} := by
    ext x; simp
  rw [hsub]
  exact (Finset.card_le_two).trans (by omega)

private lemma not_nonempty_of_isInitial' {E : SSet.{u}} (hE : IsInitial E) : ¬ E.Nonempty :=
  fun ⟨x⟩ ↦ ((hE.to ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})).app (op ⦋0⦌) x).2

private def isInitial_tensor_of_isInitial' {E : SSet.{u}} (hE : IsInitial E) (W : SSet.{u}) :
    IsInitial (E ⊗ W) :=
  isInitialOfNotNonempty fun ⟨x⟩ ↦ not_nonempty_of_isInitial' hE ⟨x.1⟩

/-- For any type `α` and vertex `x` of `nerve (Codiscrete α)`, the vertex inclusion
`yonedaEquiv.symm x : Δ[0] ⟶ nerve (Codiscrete α)` is a left anodyne extension. -/
theorem leftAnodyneExtensions_vertex_nerve_codiscrete {α : Type u}
    (x : (nerve (Codiscrete α)) _⦋0⦌) :
    leftAnodyneExtensions (yonedaEquiv.symm x : Δ[0] ⟶ nerve (Codiscrete α)) := by
  let J : SSet.{u} := nerve (Codiscrete α)
  let j₀ : Δ[0] ⟶ J := yonedaEquiv.symm x
  have : Mono j₀ := mono_of_mono_fac
    (show j₀ ≫ stdSimplex.isTerminalObj₀.from J = 𝟙 Δ[0] from
      stdSimplex.isTerminalObj₀.hom_ext _ _)
  let a₀ : α := (nerveEquiv x).as
  -- Explicit strong deformation retraction `H : J ⊗ Δ[1] ⟶ J` with `ι₀ ≫ H = const x`,
  -- `ι₁ ≫ H = 𝟙 J`, and `(j₀ ▷ Δ[1]) ≫ H = const x`.
  let H : J ⊗ Δ[1] ⟶ J :=
    { app n := ↾fun p ↦ Codiscrete.equivFun.symm fun k ↦
        if (stdSimplex.objEquiv p.2).toOrderHom k = 0 then a₀ else Codiscrete.equivFun p.1 k
      naturality n m θ := by ext p; rfl }
  have hH₀ : ι₀ ≫ H = const x := by
    ext d y; obtain ⟨⟨n⟩⟩ := d; rfl
  have hH₁ : ι₁ ≫ H = 𝟙 J := by
    ext d y; obtain ⟨⟨n⟩⟩ := d; rfl
  have hH_rel : (j₀ ▷ Δ[1]) ≫ H = const x := by
    ext d p; obtain ⟨⟨n⟩⟩ := d
    change (if (stdSimplex.objEquiv p.2).toOrderHom _ = 0 then
      a₀ else Codiscrete.equivFun (j₀.app (op ⦋n⦌) p.1) _) = a₀
    have hja : ∀ k, Codiscrete.equivFun (j₀.app (op ⦋n⦌) p.1) k = a₀ := fun k ↦ by
      have hp : p.1 = (Δ[0] : SSet.{u}).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
          (stdSimplex.obj₀Equiv.symm 0) := stdSimplex_zero_eq _ _
      rw [hp, NatTrans.naturality_apply j₀]; rfl
    rw [hja, ite_self]
  rw [leftAnodyneExtensions_eq_llp]
  intro E B q hq
  have : LeftFibration q := ⟨hq⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) j₀
    (Λ[1, (0 : Fin 1).castSucc] : (Δ[1] : SSet.{u}).Subcomplex).ι
  have hP_la : leftAnodyneExtensions P.ι :=
    leftAnodyneExtensions_pushoutObjObjι P (by
      rw [leftAnodyneExtensions_eq_llp_rlp]
      exact le_llp_rlp _ _ (horn_ι_mem_leftHornInclusions
        (by decide : (0 : Fin 1).castSucc < Fin.last 1)))
  have : HasLiftingProperty P.ι q := hP_la.hasLiftingProperty q
  let a₀E : E _⦋0⦌ := yonedaEquiv a
  have hqa : ∀ (W : SSet.{u}),
      (const a₀E : W ⟶ E) ≫ q = (const x : W ⟶ J) ≫ b := fun W ↦ by
    have hxa : yonedaEquiv.symm a₀E ≫ q = j₀ ≫ b := by simpa [a₀E, j₀] using sq.w
    rw [const_eq_terminal_comp a₀E, const_eq_terminal_comp x, Category.assoc, Category.assoc, hxa]
  have h_agree : (j₀ ▷ (Λ[1, (0 : Fin 1).castSucc] : SSet.{u})) ≫ const a₀E =
      (Δ[0] ◁ (Λ[1, (0 : Fin 1).castSucc] : (Δ[1] : SSet.{u}).Subcomplex).ι) ≫
        const a₀E := by
    rw [comp_const, comp_const]
  let φ : P.pt ⟶ E := P.isPushout.desc (const a₀E) (const a₀E) h_agree
  have hsqP : CommSq φ P.ι q (H ≫ b) := ⟨P.hom_ext
    (by
      have h1 : (J ◁ Λ[1, (0 : Fin 1).castSucc].ι) =
          fst J (Λ[1, (0 : Fin 1).castSucc] : SSet.{u}) ≫ ι₀ := by
        ext : 1
        · simp
        · rw [Category.assoc, ι₀, lift_snd, whiskerLeft_snd, horn_one_zero_ι_eq_const,
            comp_const, comp_const]
      simp only [φ, P.isPushout.inl_desc_assoc, P.inl_ι_assoc]
      change const a₀E ≫ q = (J ◁ Λ[1, (0 : Fin 1).castSucc].ι) ≫ H ≫ b
      rw [h1, Category.assoc, ← Category.assoc ι₀ H b, hH₀, ← Category.assoc,
        comp_const, hqa])
    (by
      simp only [φ, P.isPushout.inr_desc_assoc, P.inr_ι_assoc]
      change const a₀E ≫ q = (j₀ ▷ Δ[1]) ≫ H ≫ b
      rw [← Category.assoc (j₀ ▷ Δ[1]) H b, hH_rel, hqa])⟩
  let L : J ⊗ Δ[1] ⟶ E := hsqP.lift
  refine ⟨⟨{ l := ι₁ ≫ L, fac_left := ?_, fac_right := ?_ }⟩⟩
  · have e : j₀ ▷ Δ[1] = P.inr ≫ P.ι := P.inr_ι.symm
    rw [← ι₁_comp_assoc, e, Category.assoc, hsqP.fac_left]
    simp only [φ, P.isPushout.inr_desc, comp_const]
    rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  · rw [Category.assoc, hsqP.fac_right, ← Category.assoc, hH₁, Category.id_comp]

private lemma isEquivalence_of_horn_zero_core {X : SSet.{u}} [Quasicategory X]
    {m : ℕ} (hm : 0 < m) (l' : Δ[m + 1] ⟶ X)
    (ht : ∀ (φ : ⦋1⦌ ⟶ ⦋m + 1⦌),
      stdSimplex.objEquiv.symm φ ∈
        (Λ[m + 1, (0 : Fin (m + 1)).castSucc] :
          (Δ[m + 1] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) →
      (Edge.mk' (l'.app (op ⦋1⦌) (stdSimplex.objEquiv.symm φ))).IsEquivalence) :
    Subcomplex.range l' ≤ X.core := by
  rw [range_le_core_iff]
  intro y
  obtain ⟨φ, rfl⟩ := stdSimplex.objEquiv.symm.surjective y
  by_cases hmem : stdSimplex.objEquiv.symm φ ∈
      (Λ[m + 1, (0 : Fin (m + 1)).castSucc] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj (op ⦋1⦌)
  · exact ht φ hmem
  · have hm1 : m = 1 := by
      by_contra hne
      apply hmem
      rw [mem_horn_iff_notMem_range]
      let S : Finset (Fin (m + 2)) := Finset.image φ.toOrderHom Finset.univ ∪ {0}
      have hcard : (Finset.image φ.toOrderHom Finset.univ).card ≤ 2 :=
        Finset.card_image_le.trans (by simp)
      have hlt : S.card < (Finset.univ : Finset (Fin (m + 2))).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        dsimp only [S]
        have := Finset.card_union_le (Finset.image φ.toOrderHom Finset.univ) {0}
        simp only [Finset.card_singleton] at this; omega
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      refine ⟨j, fun hj0 ↦ hj (Finset.mem_union_right _ (Finset.mem_singleton.2 hj0)), ?_⟩
      rintro ⟨r, hr⟩
      exact hj (Finset.mem_union_left _ (Finset.mem_image.2 ⟨r, Finset.mem_univ _, hr⟩))
    subst hm1
    have hmiss : ∀ j : Fin 3, j ≠ 0 → j ∈ Set.range φ.toOrderHom := by
      intro j hj; by_contra hnj; exact hmem ((mem_horn_iff_notMem_range _ _).2 ⟨j, hj, hnj⟩)
    obtain ⟨r₁, hr₁⟩ := hmiss 1 (by decide)
    obtain ⟨r₂, hr₂⟩ := hmiss 2 (by decide)
    have h0 : φ.toOrderHom 0 = 1 := by
      fin_cases r₁ <;> fin_cases r₂
      · exact absurd (hr₁.symm.trans hr₂) (by decide)
      · exact hr₁
      · have hle : φ.toOrderHom 0 ≤ φ.toOrderHom 1 := φ.toOrderHom.monotone (by decide)
        change φ.toOrderHom 1 = 1 at hr₁; change φ.toOrderHom 0 = 2 at hr₂
        rw [hr₁, hr₂] at hle
        exact absurd hle (by decide)
      · exact absurd (hr₁.symm.trans hr₂) (by decide)
    have h1 : φ.toOrderHom 1 = 2 := by
      fin_cases r₂
      · exact absurd (h0.symm.trans hr₂) (by decide)
      · exact hr₂
    have hφ_δ0 : φ = SimplexCategory.δ (0 : Fin 3) := by ext x : 3; fin_cases x; exacts [h0, h1]
    subst hφ_δ0
    obtain ⟨_, _, _, e₀₁, e₁₂, e₀₂, c, hsim⟩ :=
      Edge.CompStruct.exists_of_simplex (yonedaEquiv l')
    have hface : ∀ (j : Fin 3), X.δ j (yonedaEquiv l') =
        l'.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (SimplexCategory.δ j)) := by
      intro j
      have h1 := congrArg yonedaEquiv (stdSimplex.δ_comp_yonedaEquiv_symm (yonedaEquiv l') j)
      have h2 : yonedaEquiv (stdSimplex.δ j) = stdSimplex.objEquiv.symm (SimplexCategory.δ j) :=
        stdSimplex.ext _ _ fun _ ↦ rfl
      rw [Equiv.symm_apply_apply, yonedaEquiv_comp, h2, Equiv.apply_symm_apply] at h1
      exact h1.symm
    have hmem2 : stdSimplex.objEquiv.symm (SimplexCategory.δ (2 : Fin 3)) ∈
        (Λ[2, (0 : Fin 2).castSucc] : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) := by
      rw [mem_horn_iff_notMem_range]
      exact ⟨2, by decide, fun ⟨r, hr⟩ ↦ by fin_cases r <;> exact absurd hr (by decide)⟩
    have hmem1 : stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin 3)) ∈
        (Λ[2, (0 : Fin 2).castSucc] : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) := by
      rw [mem_horn_iff_notMem_range]
      exact ⟨1, by decide, fun ⟨r, hr⟩ ↦ by fin_cases r <;> exact absurd hr (by decide)⟩
    have he₀₁ : e₀₁.IsEquivalence :=
      (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _) (e' := e₀₁)
        (by rw [Edge.mk'_edge, ← hface 2, ← hsim, c.d₂])).1 (ht _ hmem2)
    have he₀₂ : e₀₂.IsEquivalence :=
      (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _) (e' := e₀₂)
        (by rw [Edge.mk'_edge, ← hface 1, ← hsim, c.d₁])).1 (ht _ hmem1)
    exact (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _) (e' := e₁₂)
      (by rw [Edge.mk'_edge, ← hface 0, ← hsim, c.d₀])).2
      (c.isEquivalence₁₂ he₀₁ he₀₂)

private lemma core_map_pre_boundary_leftFibration (Z : SSet.{u}) [Quasicategory Z] (n : ℕ) :
    LeftFibration (core.map ((MonoidalClosed.pre ∂Δ[n].ι).app Z)) := by
  rw [leftFibration_iff_hasLiftingProperty]
  intro m k hk
  obtain _ | m := m
  · exact absurd hk (by simp [Fin.eq_zero k])
  refine ⟨fun {t b} sq ↦ ?_⟩
  let p := (MonoidalClosed.pre ∂Δ[n].ι).app Z
  have hsq_p : CommSq (t ≫ ((ihom Δ[n]).obj Z).core.ι) Λ[m + 1, k].ι p
      (b ≫ ((ihom (∂Δ[n] : SSet.{u})).obj Z).core.ι) := ⟨by
    rw [Category.assoc, ← core.map_ι, ← Category.assoc, sq.w, Category.assoc]⟩
  by_cases hk0 : k = (0 : Fin (m + 1)).castSucc
  · subst hk0
    by_cases hmn : 0 < m ∨ 0 < n
    · let U₀ : ((Δ[m + 1] : SSet.{u}) ⊗ Δ[n]).Subcomplex :=
        Subcomplex.unionProd.{u} Λ[m + 1, (0 : Fin (m + 1)).castSucc] ∂Δ[n]
      let P₀ := Subcomplex.unionProd.pushoutObjObj.{u}
        Λ[m + 1, (0 : Fin (m + 1)).castSucc] ∂Δ[n]
      let t_un : (Δ[m + 1] : SSet.{u}) ⊗ (∂Δ[n] : SSet.{u}) ⟶ Z :=
        (β_ Δ[m + 1] (∂Δ[n] : SSet.{u})).hom ≫
          MonoidalClosed.uncurry (b ≫ ((ihom (∂Δ[n] : SSet.{u})).obj Z).core.ι)
      let b_un : (Λ[m + 1, (0 : Fin (m + 1)).castSucc] : SSet.{u}) ⊗ Δ[n] ⟶ Z :=
        (β_ (Λ[m + 1, (0 : Fin (m + 1)).castSucc] : SSet.{u}) Δ[n]).hom ≫
          MonoidalClosed.uncurry (t ≫ ((ihom Δ[n]).obj Z).core.ι)
      have h_agree :
          (Λ[m + 1, (0 : Fin (m + 1)).castSucc].ι ▷ (∂Δ[n] : SSet.{u})) ≫ t_un =
          ((Λ[m + 1, (0 : Fin (m + 1)).castSucc] : SSet.{u}) ◁ ∂Δ[n].ι) ≫ b_un := by
        dsimp only [t_un, b_un]
        have hbr1 : (Λ[m + 1, (0 : Fin (m + 1)).castSucc].ι ▷ (∂Δ[n] : SSet.{u})) ≫
            (β_ Δ[m + 1] (∂Δ[n] : SSet.{u})).hom =
            (β_ _ _).hom ≫
              ((∂Δ[n] : SSet.{u}) ◁ Λ[m + 1, (0 : Fin (m + 1)).castSucc].ι) := by
          ext : 1 <;> simp
        have hbr2 : ((Λ[m + 1, (0 : Fin (m + 1)).castSucc] : SSet.{u}) ◁ ∂Δ[n].ι) ≫
            (β_ _ Δ[n]).hom =
            (β_ _ _).hom ≫
              (∂Δ[n].ι ▷ (Λ[m + 1, (0 : Fin (m + 1)).castSucc] : SSet.{u})) := by
          ext : 1 <;> simp
        rw [← Category.assoc, hbr1, ← Category.assoc, hbr2, Category.assoc, Category.assoc]
        congr 1
        rw [← uncurry_natural_left, ← hsq_p.w]
        change MonoidalClosed.uncurry
          ((t ≫ ((ihom Δ[n]).obj Z).core.ι) ≫ (pre ∂Δ[n].ι).app Z) = _
        rw [uncurry_pre_app]
      let w : (U₀ : SSet.{u}) ⟶ Z := P₀.isPushout.desc t_un b_un h_agree
      have hw : ∀ v : Δ[n] _⦋0⦌,
          (Edge.mk' (w.app (op ⦋1⦌) (unionProdInitEdge.{u} hmn v))).IsEquivalence := by
        intro v
        rcases hmn with hm | hn
        · let e₀₁ : (Λ[m + 1, (0 : Fin (m + 1)).castSucc] : SSet.{u}) _⦋1⦌ :=
            horn.edge (m + 1) (0 : Fin (m + 1)).castSucc 0 1 (Fin.zero_le _)
              (card_init_edge_le' m hm _ rfl)
          let p₁ : ((Λ[m + 1, (0 : Fin (m + 1)).castSucc] : SSet.{u}) ⊗ Δ[n]) _⦋1⦌ :=
            (e₀₁, Δ[n].σ 0 v)
          have hinr : P₀.inr.app (op ⦋1⦌) p₁ =
              unionProdInitEdge.{u} (Or.inl hm) v := Subtype.ext rfl
          have hval : w.app (op ⦋1⦌) (unionProdInitEdge.{u} (Or.inl hm) v) =
              b_un.app (op ⦋1⦌) p₁ := by
            rw [← hinr]
            exact congrArg (fun φ : _ ⟶ Z ↦ φ.app (op ⦋1⦌) p₁)
              (P₀.isPushout.inr_desc t_un b_un h_agree)
          rw [hval]
          have hte : (Edge.mk'
              ((t ≫ ((ihom Δ[n]).obj Z).core.ι).app (op ⦋1⦌) e₀₁)).IsEquivalence :=
            (Edge.edge_mem_core_iff _).1 (t.app (op ⦋1⦌) e₀₁).2
          refine (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _)
            (e' := (Edge.mk' _).map (evalAt v Z)) ?_).2 ((Edge.isEquivalence_ihom_iff _).1 hte v)
          change (((ihom.ev Δ[n]).app Z).app (op ⦋1⦌)
              ((Δ[n].σ 0 v, (t ≫ ((ihom Δ[n]).obj Z).core.ι).app (op ⦋1⦌) e₀₁) :
                (Δ[n] ⊗ (ihom Δ[n]).obj Z) _⦋1⦌)) =
            (evalAt v Z).app (op ⦋1⦌)
              ((t ≫ ((ihom Δ[n]).obj Z).core.ι).app (op ⦋1⦌) e₀₁)
          rw [evalAt_eq]
          change _ = ((ihom.ev Δ[n]).app Z).app (op ⦋1⦌)
            ((lift (const v) (𝟙 ((ihom Δ[n]).obj Z))).app (op ⦋1⦌)
              ((t ≫ ((ihom Δ[n]).obj Z).core.ι).app (op ⦋1⦌) e₀₁))
          congr 1; refine Prod.ext ?_ rfl
          rw [lift_app_apply, const_app, const_one_eq_σ_zero]; rfl
        · let v' : (∂Δ[n] : SSet.{u}) _⦋0⦌ := ⟨v, vertex_mem_boundary_of_pos' hn v⟩
          let e₀₁ : Δ[m + 1] _⦋1⦌ := stdSimplex.edge (m + 1) 0 1 (Fin.zero_le _)
          let p₁ : ((Δ[m + 1] : SSet.{u}) ⊗ (∂Δ[n] : SSet.{u})) _⦋1⦌ :=
            (e₀₁, (∂Δ[n] : SSet.{u}).σ 0 v')
          have hinl : P₀.inl.app (op ⦋1⦌) p₁ =
              unionProdInitEdge.{u} (Or.inr hn) v := Subtype.ext rfl
          have hval : w.app (op ⦋1⦌) (unionProdInitEdge.{u} (Or.inr hn) v) =
              t_un.app (op ⦋1⦌) p₁ := by
            rw [← hinl]
            exact congrArg (fun φ : _ ⟶ Z ↦ φ.app (op ⦋1⦌) p₁)
              (P₀.isPushout.inl_desc t_un b_un h_agree)
          rw [hval]
          have hbe : (Edge.mk'
              ((b ≫ ((ihom (∂Δ[n] : SSet.{u})).obj Z).core.ι).app (op ⦋1⦌)
                e₀₁)).IsEquivalence :=
            (Edge.edge_mem_core_iff _).1 (b.app (op ⦋1⦌) e₀₁).2
          refine (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _)
            (e' := (Edge.mk' _).map (evalAt v' Z)) ?_).2 ((Edge.isEquivalence_ihom_iff _).1 hbe v')
          change (((ihom.ev (∂Δ[n] : SSet.{u})).app Z).app (op ⦋1⦌)
              (((∂Δ[n] : SSet.{u}).σ 0 v',
                (b ≫ ((ihom (∂Δ[n] : SSet.{u})).obj Z).core.ι).app (op ⦋1⦌) e₀₁) :
                ((∂Δ[n] : SSet.{u}) ⊗ (ihom (∂Δ[n] : SSet.{u})).obj Z) _⦋1⦌)) =
            (evalAt v' Z).app (op ⦋1⦌)
              ((b ≫ ((ihom (∂Δ[n] : SSet.{u})).obj Z).core.ι).app (op ⦋1⦌) e₀₁)
          rw [evalAt_eq]
          change _ = ((ihom.ev (∂Δ[n] : SSet.{u})).app Z).app (op ⦋1⦌)
            ((lift (const v') (𝟙 ((ihom (∂Δ[n] : SSet.{u})).obj Z))).app (op ⦋1⦌)
              ((b ≫ ((ihom (∂Δ[n] : SSet.{u})).obj Z).core.ι).app (op ⦋1⦌) e₀₁))
          congr 1; refine Prod.ext ?_ rfl
          rw [lift_app_apply, const_app, const_one_eq_σ_zero]; rfl
      have : InnerFibration (stdSimplex.isTerminalObj₀.from Z) :=
        (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance
      obtain ⟨W, hW_left, _⟩ := exists_lift_unionProd_zero
        (stdSimplex.isTerminalObj₀.from Z) hmn
        w (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _) hw
      have hW_left' : P₀.ι ≫ W = w := hW_left
      let l' : Δ[m + 1] ⟶ (ihom Δ[n]).obj Z :=
        MonoidalClosed.curry ((β_ Δ[n] Δ[m + 1]).hom ≫ W)
      have hl'_left : Λ[m + 1, (0 : Fin (m + 1)).castSucc].ι ≫ l' =
          t ≫ ((ihom Δ[n]).obj Z).core.ι := by
        apply MonoidalClosed.uncurry_injective
        rw [uncurry_natural_left, uncurry_curry]
        have h1' : (Λ[m + 1, (0 : Fin (m + 1)).castSucc].ι ▷ Δ[n]) ≫ W = b_un := by
          have h1 := congrArg (P₀.inr ≫ ·) hW_left'
          rw [← Category.assoc, P₀.inr_ι] at h1
          exact h1.trans (P₀.isPushout.inr_desc t_un b_un h_agree)
        have hbr : (Δ[n] ◁ Λ[m + 1, (0 : Fin (m + 1)).castSucc].ι) ≫
            (β_ Δ[n] Δ[m + 1]).hom =
            (β_ _ _).hom ≫ (Λ[m + 1, (0 : Fin (m + 1)).castSucc].ι ▷ Δ[n]) := by
          ext : 1 <;> simp
        have hbr2 : (β_ Δ[n] (Λ[m + 1, (0 : Fin (m + 1)).castSucc] : SSet.{u})).hom ≫
            (β_ (Λ[m + 1, (0 : Fin (m + 1)).castSucc] : SSet.{u}) Δ[n]).hom = 𝟙 _ := by
          ext : 1 <;> simp
        rw [← Category.assoc, hbr, Category.assoc, h1']
        dsimp only [b_un]; rw [← Category.assoc, hbr2, Category.id_comp]
      have hl'_right : l' ≫ p = b ≫ ((ihom (∂Δ[n] : SSet.{u})).obj Z).core.ι := by
        apply MonoidalClosed.uncurry_injective
        rw [show MonoidalClosed.uncurry (l' ≫ p) = (∂Δ[n].ι ▷ Δ[m + 1]) ≫
          MonoidalClosed.uncurry l' from by simp [p, uncurry_pre_app]]
        dsimp only [l']; rw [uncurry_curry]
        have h1' : (Δ[m + 1] ◁ ∂Δ[n].ι) ≫ W = t_un := by
          have h1 := congrArg (P₀.inl ≫ ·) hW_left'
          rw [← Category.assoc, P₀.inl_ι] at h1
          exact h1.trans (P₀.isPushout.inl_desc t_un b_un h_agree)
        have hbr : (∂Δ[n].ι ▷ Δ[m + 1]) ≫ (β_ Δ[n] Δ[m + 1]).hom =
            (β_ _ _).hom ≫ (Δ[m + 1] ◁ ∂Δ[n].ι) := by ext : 1 <;> simp
        have hbr2 : (β_ (∂Δ[n] : SSet.{u}) Δ[m + 1]).hom ≫
            (β_ Δ[m + 1] (∂Δ[n] : SSet.{u})).hom = 𝟙 _ := by ext : 1 <;> simp
        rw [← Category.assoc, hbr, Category.assoc, h1']
        dsimp only [t_un]; rw [← Category.assoc, hbr2, Category.id_comp]
      have hl'_core : Subcomplex.range l' ≤ ((ihom Δ[n]).obj Z).core := by
        rcases hmn with hm | hn
        · exact isEquivalence_of_horn_zero_core hm l' fun φ hmem ↦ by
            have h1 : l'.app (op ⦋1⦌) (stdSimplex.objEquiv.symm φ) =
                (t ≫ ((ihom Δ[n]).obj Z).core.ι).app (op ⦋1⦌) ⟨_, hmem⟩ := by
              rw [← hl'_left]; rfl
            rw [h1]; exact (Edge.edge_mem_core_iff _).1 (t.app (op ⦋1⦌) ⟨_, hmem⟩).2
        · rw [range_le_core_iff]
          intro y
          rw [Edge.isEquivalence_ihom_iff]
          intro v
          let v' : (∂Δ[n] : SSet.{u}) _⦋0⦌ := ⟨v, vertex_mem_boundary_of_pos' hn v⟩
          have hb_eq : (Edge.mk' ((l' ≫ p).app (op ⦋1⦌) y)).IsEquivalence := by
            rw [hl'_right]; exact (Edge.edge_mem_core_iff _).1 (b.app (op ⦋1⦌) y).2
          refine (Edge.isEquivalence_iff_of_edge_eq (e := (Edge.mk' _).map (evalAt v Z))
            (e' := (Edge.mk' _).map (evalAt v' Z)) ?_).2
            ((Edge.isEquivalence_ihom_iff _).1 hb_eq v')
          have hpeval : p ≫ evalAt v' Z = evalAt v Z := by
            dsimp only [p]
            rw [evalAt_eq, evalAt_eq, ← Category.assoc]
            have h1 : (pre ∂Δ[n].ι).app Z ≫ lift (const v') (𝟙 _) =
                lift (const v') (𝟙 _) ≫
                  ((∂Δ[n] : SSet.{u}) ◁ (pre ∂Δ[n].ι).app Z) := by
              ext : 1 <;> simp
            rw [h1, Category.assoc]
            have hpre : ((∂Δ[n] : SSet.{u}) ◁ (pre ∂Δ[n].ι).app Z) ≫
                (ihom.ev (∂Δ[n] : SSet.{u})).app Z =
                (∂Δ[n].ι ▷ (ihom Δ[n]).obj Z) ≫ (ihom.ev Δ[n]).app Z := by simp
            rw [hpre, ← Category.assoc]
            exact congrArg (· ≫ (ihom.ev Δ[n]).app Z) (CartesianMonoidalCategory.hom_ext _ _
              (by simp [const_comp, v']) (by simp))
          exact (congrArg
            (fun φ' : (ihom Δ[n]).obj Z ⟶ Z ↦ φ'.app (op ⦋1⦌) (l'.app (op ⦋1⦌) y))
            hpeval).symm
      let l : Δ[m + 1] ⟶ (((ihom Δ[n]).obj Z).core : SSet.{u}) := Subcomplex.lift l' hl'_core
      refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
      · rw [← cancel_mono ((ihom Δ[n]).obj Z).core.ι, Category.assoc, Subcomplex.lift_ι]
        exact hl'_left
      · rw [← cancel_mono ((ihom (∂Δ[n] : SSet.{u})).obj Z).core.ι, Category.assoc,
          core.map_ι, ← Category.assoc, Subcomplex.lift_ι]
        exact hl'_right
    · obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := ⟨by omega, by omega⟩
      have hterm_bd : IsTerminal (((ihom (∂Δ[0] : SSet.{u})).obj Z).core : SSet.{u}) := by
        have hinit : IsInitial (∂Δ[0] : SSet.{u}) :=
          Subcomplex.isInitialBot.ofIso (Subcomplex.eqToIso boundary_zero).symm
        have hT : IsTerminal ((ihom (∂Δ[0] : SSet.{u})).obj Z) :=
          IsTerminal.ofUniqueHom (fun W ↦ curry ((isInitial_tensor_of_isInitial' hinit W).to Z))
            (fun W u ↦ MonoidalClosed.uncurry_injective
              ((isInitial_tensor_of_isInitial' hinit W).hom_ext _ _))
        refine IsTerminal.ofUniqueHom (fun W ↦ Subcomplex.lift (hT.from W) (by
          rw [range_le_core_iff]; intro y
          have hsub : Subsingleton (((ihom (∂Δ[0] : SSet.{u})).obj Z) _⦋1⦌) :=
            ⟨fun u v ↦ by
              have hu := congrArg yonedaEquiv
                (hT.hom_ext (yonedaEquiv.symm u) (yonedaEquiv.symm v))
              simpa using hu⟩
          let f : ((ihom (∂Δ[0] : SSet.{u})).obj Z) _⦋1⦌ := (hT.from W).app (op ⦋1⦌) y
          exact (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' f)
            (e' := Edge.id (((ihom (∂Δ[0] : SSet.{u})).obj Z).δ 1 f))
            (hsub.elim _ _)).2 (Edge.isEquivalence_id _))) ?_
        intro W u
        rw [← cancel_mono ((ihom (∂Δ[0] : SSet.{u})).obj Z).core.ι]
        exact hT.hom_ext _ _
      obtain ⟨l, hl⟩ := KanComplex.hornFilling t
      exact ⟨⟨{ l := l, fac_left := hl.symm, fac_right := hterm_bd.hom_ext _ _ }⟩⟩
  · -- Inner horn `0 < k < m + 1`: lift in `Fun(Δ[n], Z)` then lift into `.core` via `Core.lean`
    have hk_pos : 0 < k := Fin.pos_iff_ne_zero.2 hk0
    obtain _ | r := m
    · have h1 := Fin.lt_def.1 hk_pos; have h2 := Fin.lt_def.1 hk; simp at h1 h2; omega
    have : HasLiftingProperty Λ[r + 2, k].ι p :=
      (mem_innerFibrations p) _ (horn_ι_mem_innerHornInclusions hk_pos hk)
    let l' : Δ[r + 2] ⟶ (ihom Δ[n]).obj Z := hsq_p.lift
    have : HasLiftingProperty Λ[r + 2, k].ι ((ihom Δ[n]).obj Z).core.ι :=
      hasLiftingProperty_horn_ι_core_ι k hk_pos hk
    have hsq_core : CommSq t Λ[r + 2, k].ι ((ihom Δ[n]).obj Z).core.ι l' :=
      ⟨hsq_p.fac_left.symm⟩
    refine ⟨⟨{ l := hsq_core.lift, fac_left := hsq_core.fac_left, fac_right := ?_ }⟩⟩
    rw [← cancel_mono ((ihom (∂Δ[n] : SSet.{u})).obj Z).core.ι, Category.assoc, core.map_ι,
      ← Category.assoc, hsq_core.fac_right]
    exact hsq_p.fac_right

private lemma range_le_core_of_nerve_codiscrete {α : Type u} {X : SSet.{u}}
    (f : nerve (Codiscrete α) ⟶ X) : Subcomplex.range f ≤ X.core := by
  rw [range_le_core_iff]
  intro y
  let e : (nerve (Codiscrete α)).Edge ((nerve (Codiscrete α)).δ 1 y)
      ((nerve (Codiscrete α)).δ 0 y) := Edge.mk' y
  have he : e.IsEquivalence := by
    let a₀ : α := Codiscrete.equivFun y 0
    let a₁ : α := Codiscrete.equivFun y 1
    let invEdge : (nerve (Codiscrete α)) _⦋1⦌ :=
      Codiscrete.equivFun.symm (fun k ↦ if k = 0 then a₁ else a₀)
    let s₁ : (nerve (Codiscrete α)) _⦋2⦌ :=
      Codiscrete.equivFun.symm (fun k ↦ if k = 1 then a₁ else a₀)
    let s₂ : (nerve (Codiscrete α)) _⦋2⦌ :=
      Codiscrete.equivFun.symm (fun k ↦ if k = 1 then a₀ else a₁)
    have hsrc_inv : (nerve (Codiscrete α)).δ 1 invEdge = (nerve (Codiscrete α)).δ 0 y := by
      apply (Codiscrete.equivFun (X := α) (n := 0)).injective; funext k; fin_cases k; rfl
    have htgt_inv : (nerve (Codiscrete α)).δ 0 invEdge = (nerve (Codiscrete α)).δ 1 y := by
      apply (Codiscrete.equivFun (X := α) (n := 0)).injective; funext k; fin_cases k; rfl
    let eInv : (nerve (Codiscrete α)).Edge ((nerve (Codiscrete α)).δ 0 y)
        ((nerve (Codiscrete α)).δ 1 y) := Edge.mk invEdge hsrc_inv htgt_inv
    refine Edge.InvStruct.isEquivalence
      { inv := eInv
        homInvId := ⟨s₁,
          by apply (Codiscrete.equivFun (X := α) (n := 1)).injective
             funext k; fin_cases k <;> rfl,
          by apply (Codiscrete.equivFun (X := α) (n := 1)).injective
             funext k; fin_cases k <;> rfl,
          by apply (Codiscrete.equivFun (X := α) (n := 1)).injective
             funext k; fin_cases k <;> rfl⟩
        invHomId := ⟨s₂,
          by apply (Codiscrete.equivFun (X := α) (n := 1)).injective
             funext k; fin_cases k <;> rfl,
          by apply (Codiscrete.equivFun (X := α) (n := 1)).injective
             funext k; fin_cases k <;> rfl,
          by apply (Codiscrete.equivFun (X := α) (n := 1)).injective
             funext k; fin_cases k <;> rfl⟩ }
  exact (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _) (e' := e.map f) rfl).2 (he.map f)

private lemma range_le_core_of_zero {X : SSet.{u}} (f : Δ[0] ⟶ X) :
    Subcomplex.range f ≤ X.core := by
  rw [range_le_core_iff]
  intro y
  have hy : y = (Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0) := stdSimplex_zero_eq _ _
  have hf : f.app (op ⦋1⦌) y = X.σ 0 (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
    rw [hy]; exact NatTrans.naturality_apply f (SimplexCategory.σ (0 : Fin 1)).op _
  exact (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _)
    (e' := Edge.id (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) hf).2
    (Edge.isEquivalence_id _)

/-- For any type `α`, vertex `x` of `nerve (Codiscrete α)`, and quasicategory `Z`, evaluation
`evalAt x Z : Fun(nerve (Codiscrete α), Z) ⟶ Z` has the right lifting property against all
monomorphisms. -/
theorem evalAt_nerve_codiscrete_rlp_monomorphisms {α : Type u}
    (x : (nerve (Codiscrete α)) _⦋0⦌) (Z : SSet.{u}) [Quasicategory Z] :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (evalAt x Z) := by
  let J : SSet.{u} := nerve (Codiscrete α)
  let j₀ : Δ[0] ⟶ J := yonedaEquiv.symm x
  have hj₀_la : leftAnodyneExtensions j₀ := leftAnodyneExtensions_vertex_nerve_codiscrete x
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {t b} sq ↦ ?_⟩
  let a' : Δ[0] ⟶ (ihom Δ[n]).obj Z := MonoidalClosed.curry (fst Δ[n] Δ[0] ≫ b)
  let b' : J ⟶ (ihom (∂Δ[n] : SSet.{u})).obj Z :=
    MonoidalClosed.curry ((β_ (∂Δ[n] : SSet.{u}) J).hom ≫ MonoidalClosed.uncurry t)
  let aCore : Δ[0] ⟶ (((ihom Δ[n]).obj Z).core : SSet.{u}) :=
    Subcomplex.lift a' (range_le_core_of_zero a')
  let bCore : J ⟶ (((ihom (∂Δ[n] : SSet.{u})).obj Z).core : SSet.{u}) :=
    Subcomplex.lift b' (range_le_core_of_nerve_codiscrete b')
  have hsq' : CommSq aCore j₀ (core.map ((MonoidalClosed.pre ∂Δ[n].ι).app Z)) bCore := ⟨by
    rw [← cancel_mono ((ihom (∂Δ[n] : SSet.{u})).obj Z).core.ι, Category.assoc, core.map_ι,
      ← Category.assoc, Subcomplex.lift_ι, Category.assoc, Subcomplex.lift_ι]
    apply MonoidalClosed.uncurry_injective
    rw [uncurry_pre_app, uncurry_natural_left]
    dsimp only [a', b']
    rw [uncurry_curry, uncurry_curry]
    have h2 : ((∂Δ[n] : SSet.{u}) ◁ j₀) ≫ (β_ (∂Δ[n] : SSet.{u}) J).hom =
        fst (∂Δ[n] : SSet.{u}) Δ[0] ≫ lift (const x) (𝟙 (∂Δ[n] : SSet.{u})) := by
      ext : 1
      · simp only [Category.assoc, whiskerLeft_snd, braiding_hom_fst, lift_fst,
          const_eq_terminal_comp]
        have : fst (∂Δ[n] : SSet.{u}) Δ[0] ≫
            stdSimplex.isTerminalObj₀.from (∂Δ[n] : SSet.{u}) =
            snd (∂Δ[n] : SSet.{u}) Δ[0] := stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [← Category.assoc, this]
      · simp only [Category.assoc, braiding_hom_snd, whiskerLeft_fst]
        rw [lift_snd, Category.comp_id]
    rw [← Category.assoc ((∂Δ[n] : SSet.{u}) ◁ j₀), h2, Category.assoc]
    have hev : lift (const x) (𝟙 (∂Δ[n] : SSet.{u})) ≫ MonoidalClosed.uncurry t =
        t ≫ evalAt x Z := by
      simpa using (curry_evalAt x (MonoidalClosed.uncurry t)).symm
    rw [hev, sq.w]; simp⟩
  have : LeftFibration (core.map ((MonoidalClosed.pre ∂Δ[n].ι).app Z)) :=
    core_map_pre_boundary_leftFibration Z n
  have : HasLiftingProperty j₀ (core.map ((MonoidalClosed.pre ∂Δ[n].ι).app Z)) :=
    hj₀_la.hasLiftingProperty _
  let L : J ⟶ (((ihom Δ[n]).obj Z).core : SSet.{u}) := hsq'.lift
  let l : Δ[n] ⟶ (ihom J).obj Z :=
    MonoidalClosed.curry
      ((β_ J Δ[n]).hom ≫ MonoidalClosed.uncurry (L ≫ ((ihom Δ[n]).obj Z).core.ι))
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply MonoidalClosed.uncurry_injective
    rw [uncurry_natural_left]; dsimp only [l]; rw [uncurry_curry]
    have hbr : (J ◁ ∂Δ[n].ι) ≫ (β_ J Δ[n]).hom =
        (β_ J (∂Δ[n] : SSet.{u})).hom ≫ (∂Δ[n].ι ▷ J) := by ext : 1 <;> simp
    rw [← Category.assoc, hbr, Category.assoc]
    have hR : (∂Δ[n].ι ▷ J) ≫ MonoidalClosed.uncurry (L ≫ ((ihom Δ[n]).obj Z).core.ι) =
        MonoidalClosed.uncurry
          (L ≫ ((ihom Δ[n]).obj Z).core.ι ≫ (pre ∂Δ[n].ι).app Z) := by
      rw [← Category.assoc]; symm; rw [uncurry_pre_app]
    rw [hR, ← core.map_ι, ← Category.assoc, hsq'.fac_right, Subcomplex.lift_ι]
    dsimp only [b']; rw [uncurry_curry]
    have hbr2 : (β_ J (∂Δ[n] : SSet.{u})).hom ≫
        (β_ (∂Δ[n] : SSet.{u}) J).hom = 𝟙 _ := by
      ext : 1 <;> simp
    rw [← Category.assoc, hbr2, Category.id_comp]
  · dsimp only [l]; rw [curry_evalAt]
    have hsec : lift (const x) (𝟙 Δ[n]) ≫ (β_ J Δ[n]).hom =
        lift (𝟙 Δ[n]) (stdSimplex.isTerminalObj₀.from Δ[n]) ≫ (Δ[n] ◁ j₀) := by
      ext : 1
      · simp only [Category.assoc, braiding_hom_fst, whiskerLeft_fst, lift_fst]
        rw [lift_snd]
      · simp only [Category.assoc, braiding_hom_snd, lift_fst, whiskerLeft_snd, lift_snd_assoc,
          const_eq_terminal_comp]; rfl
    rw [← Category.assoc, hsec, Category.assoc, ← uncurry_natural_left, ← Category.assoc,
      hsq'.fac_left, Subcomplex.lift_ι]
    dsimp only [a']; rw [uncurry_curry]; simp

/-- For every quasicategory `Z`, evaluation at `false`
`evalAt _ Z : Fun(nerve (Codiscrete (ULift.{u} Bool)), Z) ⟶ Z` lies in
`(monomorphisms SSet.{u}).rlp`. -/
theorem eval0_codiscreteBool_rlp_monomorphisms (Z : SSet.{u}) [Quasicategory Z] :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (evalAt (Codiscrete.equivFun.symm (fun _ ↦ ULift.up false) :
        (nerve (Codiscrete (ULift.{u} Bool))) _⦋0⦌) Z) :=
  evalAt_nerve_codiscrete_rlp_monomorphisms _ Z

end SSet
