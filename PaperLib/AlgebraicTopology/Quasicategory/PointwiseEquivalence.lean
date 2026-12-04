module

public import PaperLib.CategoryTheory.InfinityCategory.KanCore
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible

import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.UnionProd
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory

/-!
# Pointwise Equivalences in Functor Quasicategories

For any simplicial set `K` and quasicategory `C`, the internal hom `(ihom K).obj C` is the functor
quasicategory `Fun(K, C)` whose vertices are simplicial maps `K ⟶ C` and whose edges are natural
transformations `K ⊗ Δ[1] ⟶ C`. This module develops the evaluation API at vertices of `K` and
proves Joyal's pointwise equivalence theorem for `Fun(K, C)`.

1. **Vertex evaluation on functor simplicial sets**: reusing `SSet.evalAt` from
   `TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible`, we compute `evalAt k C` on vertices
   (`SSet.evalAt_app_zero`, `SSet.evalAt_app_zero_ihomObj₀Equiv_symm`), `1`-simplices
   (`SSet.evalAt_app_one`, `SSet.evalAt_app_one_ihomObjEquiv_symm`), edges
   (`SSet.Edge.map_evalAt_edge`), and homotopy-category natural transformations
   (`SSet.ihomHoFunctor_map_homMk_app_eq_evalAt`).
2. **Joyal's pointwise equivalence theorem**: via Moss's regular cellular pairing on
   `Subcomplex.unionProd Λ[m + 2, 0] ∂Δ[n]` and Joyal's special outer horn theorem, an edge of
   `(ihom K).obj C` is an equivalence iff its evaluation at every vertex `k : K _⦋0⦌` is an
   equivalence in `C` (`SSet.Edge.isEquivalence_ihom_iff`). Assembling all vertex evaluations gives
   a conservative product map `SSet.evalPi K C` (`SSet.instIsConservativeEvalPi`), and `2`-morphisms
   in `SSet.QCat` are invertible iff their induced homotopy-category components are isomorphisms
   (`SSet.QCat.isIso_iff_forall_isIso_homotopyCategoryFunctor_map_app`,
   `SSet.QCat.isIso_iff_isIso_homotopyCategoryFunctor_map`).

## Main declarations

- `SSet.lift_app_apply`, `SSet.evalAt_app_zero`, `SSet.evalAt_app_zero_ihomObj₀Equiv_symm`,
  `SSet.evalAt_app_one`, `SSet.evalAt_app_one_ihomObjEquiv_symm`, `SSet.Edge.map_evalAt_edge`,
  `SSet.ihomHoFunctor_obj_mk_obj_mk_eq_evalAt`, `SSet.ihomHoFunctor_map_homMk_app_eq_evalAt`:
  cartesian product lift evaluation and vertex, `1`-simplex, edge, and homotopy-category evaluation
  API for `SSet.evalAt`.
- `SSet.Edge.isEquivalence_ihom_iff`, `SSet.Edge.isEquivalence_pi_iff`, `SSet.evalPi`,
  `SSet.evalPi_def`, `SSet.evalPi_π`, `SSet.instIsConservativeEvalPi`,
  `SSet.isIso_ihomHoFunctor_map_iff`,
  `SSet.QCat.isIso_iff_forall_isIso_homotopyCategoryFunctor_map_app`,
  `SSet.QCat.isIso_iff_isIso_homotopyCategoryFunctor_map`: Joyal's pointwise equivalence theorem,
  conservativity of `evalPi`, and pointwise invertibility of `2`-morphisms in `QCat`.
- `SSet.ihom_nontrivial_obj_zero`, `SSet.exists_nonDegenerate_isEquivalence_ihom_stdSimplex_one`,
  `SSet.exists_not_isEquivalence_ihom_stdSimplex_one`: `[Nontrivial]` positive and negative
  witnesses for `SSet.Edge.isEquivalence_ihom_iff`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
  Simplicial HomotopicalAlgebra MorphismProperty

universe u

namespace SSet

/-! ### Vertex evaluation on functor simplicial sets -/

section Evaluation

/-- Evaluating `CartesianMonoidalCategory.lift f g` in `SSet` at a simplex `x` yields
`(f.app Δ x, g.app Δ x)`. -/
lemma lift_app_apply {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : X ⟶ Z)
    {Δ : SimplexCategoryᵒᵖ} (x : X.obj Δ) :
    (lift f g).app Δ x = ((f.app Δ x, g.app Δ x) : (Y ⊗ Z).obj Δ) :=
  Prod.ext (NatTrans.congr_app (lift_fst f g) Δ |>.symm ▸ rfl)
    (NatTrans.congr_app (lift_snd f g) Δ |>.symm ▸ rfl)

private lemma const_zero_eq : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
  ext i; fin_cases i; rfl

private lemma const_one_eq_σ_zero :
    SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 := by
  ext i; fin_cases i <;> rfl

private lemma ihom_ev_app_app_zero {K C : SSet.{u}}
    (k : K _⦋0⦌) (f : ((ihom K).obj C) _⦋0⦌) :
    ((ihom.ev K).app C).app (op ⦋0⦌) ((k, f) : (K ⊗ (ihom K).obj C) _⦋0⦌) =
      (evalAt k C).app (op ⦋0⦌) f := by
  rw [evalAt_eq, SSet.comp_app, CategoryTheory.comp_apply]
  refine congrArg (((ihom.ev K).app C).app (op ⦋0⦌)) ?_
  rw [lift_app_apply, const_app, const_zero_eq]
  exact Prod.ext (K.map_id (op ⦋0⦌) ▸ rfl : K.map (𝟙 ⦋0⦌).op k = k).symm rfl

/-- On a vertex `f : ((ihom K).obj C) _⦋0⦌` of `Fun(K, C)`, `evalAt k C` returns
`(ihomObj₀Equiv K C f).app _ k`. -/
@[simp, grind =]
lemma evalAt_app_zero {K C : SSet.{u}} (k : K _⦋0⦌) (f : ((ihom K).obj C) _⦋0⦌) :
    (evalAt k C).app _ f = (ihomObj₀Equiv K C f).app _ k := by
  rw [← ihom_ev_app_app_zero, ihomObj₀Equiv_apply, SSet.comp_app, CategoryTheory.comp_apply]
  refine congrArg (((ihom.ev K).app C).app (op ⦋0⦌)) ?_
  rw [lift_app_apply, const_app, const_zero_eq]
  exact Prod.ext rfl (((ihom K).obj C).map_id (op ⦋0⦌) ▸ rfl :
    ((ihom K).obj C).map (𝟙 ⦋0⦌).op f = f).symm

/-- Evaluating `(ihomObj₀Equiv K C).symm g` (`g : K ⟶ C`) at `k` yields `g.app _ k`. -/
@[grind =]
lemma evalAt_app_zero_ihomObj₀Equiv_symm {K C : SSet.{u}} (k : K _⦋0⦌) (g : K ⟶ C) :
    (evalAt k C).app _ ((ihomObj₀Equiv K C).symm g) = g.app _ k := by
  rw [evalAt_app_zero, Equiv.apply_symm_apply]

/-- On a `1`-simplex `h : ((ihom K).obj C) _⦋1⦌` of `Fun(K, C)`, `evalAt k C` evaluates
`ihomObjEquiv K C h : K ⊗ Δ[1] ⟶ C` on `(K.σ 0 k, yonedaEquiv (𝟙 Δ[1]))`. -/
@[simp, grind =]
lemma evalAt_app_one {K C : SSet.{u}} (k : K _⦋0⦌) (h : ((ihom K).obj C) _⦋1⦌) :
    (evalAt k C).app _ h =
      (ihomObjEquiv K C h).app _
        ((K.σ 0 k, yonedaEquiv (𝟙 Δ[1])) : (K ⊗ Δ[1]) _⦋1⦌) := by
  rw [ihomObjEquiv_apply]
  have h1 : yonedaEquiv.symm ((evalAt k C).app _ h) =
      lift (const k) (𝟙 Δ[1]) ≫ uncurry (yonedaEquiv.symm h) := by
    rw [← yonedaEquiv_symm_comp, ← curry_uncurry (yonedaEquiv.symm h),
      curry_evalAt, curry_uncurry]
  have h2 := congrArg yonedaEquiv h1
  rw [Equiv.apply_symm_apply, yonedaEquiv_comp, stdSimplex.yonedaEquiv_eq_app_id] at h2
  refine h2.trans (congrArg ((uncurry (yonedaEquiv.symm h)).app (op ⦋1⦌)) ?_)
  rw [lift_app_apply, const_app, const_one_eq_σ_zero]
  rfl

/-- Evaluating `(ihomObjEquiv K C).symm g` (`g : K ⊗ Δ[1] ⟶ C`) at `k : K _⦋0⦌` yields
`g.app _ (K.σ 0 k, yonedaEquiv (𝟙 Δ[1]))`. -/
@[grind =]
lemma evalAt_app_one_ihomObjEquiv_symm {K C : SSet.{u}} (k : K _⦋0⦌) (g : K ⊗ Δ[1] ⟶ C) :
    (evalAt k C).app _ ((ihomObjEquiv K C).symm g) =
      g.app _ ((K.σ 0 k, yonedaEquiv (𝟙 Δ[1])) : (K ⊗ Δ[1]) _⦋1⦌) := by
  rw [evalAt_app_one, Equiv.apply_symm_apply]

/-- Mapping an edge `h` of `Fun(K, C)` along `evalAt k C` yields the component `1`-simplex
`(ihomObjEquiv K C h.edge).app _ (K.σ 0 k, yonedaEquiv (𝟙 Δ[1]))`. -/
lemma Edge.map_evalAt_edge {K C : SSet.{u}} {f g : ((ihom K).obj C) _⦋0⦌}
    (h : ((ihom K).obj C).Edge f g) (k : K _⦋0⦌) :
    (h.map (evalAt k C)).edge =
      (ihomObjEquiv K C h.edge).app _
        ((K.σ 0 k, yonedaEquiv (𝟙 Δ[1])) : (K ⊗ Δ[1]) _⦋1⦌) :=
  evalAt_app_one k h.edge

/-- Compatibility of `ihomHoFunctor` on objects with `evalAt`. -/
lemma ihomHoFunctor_obj_mk_obj_mk_eq_evalAt {K C : SSet.{u}}
    (f : ((ihom K).obj C) _⦋0⦌) (k : K _⦋0⦌) :
    ((ihomHoFunctor K C).obj (.mk f)).obj (.mk k) = .mk ((evalAt k C).app _ f) :=
  (ihomHoFunctor_obj_mk_obj_mk f k).trans (congrArg HomotopyCategory.mk (ihom_ev_app_app_zero k f))

private lemma homMk_ofEq {X : SSet.{u}} {x₀ x₁ y₀ y₁ : X _⦋0⦌} (e : Edge x₀ x₁)
    (h₀ : x₀ = y₀) (h₁ : x₁ = y₁) :
    HomotopyCategory.homMk (e.ofEq h₀ h₁) =
      eqToHom (congrArg HomotopyCategory.mk h₀.symm) ≫
        HomotopyCategory.homMk e ≫ eqToHom (congrArg HomotopyCategory.mk h₁) := by
  subst h₀ h₁
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact congrArg HomotopyCategory.homMk (Edge.ext rfl)

/-- Compatibility of `ihomHoFunctor` on morphisms with `evalAt`: the component at `.mk k` of the
natural transformation induced by an edge `h` of `Fun(K, C)` is induced by `h.map (evalAt k C)`. -/
lemma ihomHoFunctor_map_homMk_app_eq_evalAt {K C : SSet.{u}}
    {f g : ((ihom K).obj C) _⦋0⦌} (h : Edge f g) (k : K _⦋0⦌) :
    ((ihomHoFunctor K C).map (HomotopyCategory.homMk h)).app (.mk k) =
      eqToHom (ihomHoFunctor_obj_mk_obj_mk_eq_evalAt f k) ≫
        HomotopyCategory.homMk (h.map (evalAt k C)) ≫
        eqToHom (ihomHoFunctor_obj_mk_obj_mk_eq_evalAt g k).symm := by
  rw [ihomHoFunctor_map_homMk_app]
  have heq : ((Edge.mk (X := K ⊗ (ihom K).obj C)
      (x₀ := ((k, f) : (K ⊗ (ihom K).obj C) _⦋0⦌))
      (x₁ := ((k, g) : (K ⊗ (ihom K).obj C) _⦋0⦌))
      ((K.σ 0 k, h.edge) : (K ⊗ (ihom K).obj C) _⦋1⦌)
      (Prod.ext (Edge.id k).src_eq h.src_eq)
      (Prod.ext (Edge.id k).tgt_eq h.tgt_eq)).map ((ihom.ev K).app C)) =
      (h.map (evalAt k C)).ofEq (ihom_ev_app_app_zero k f).symm
        (ihom_ev_app_app_zero k g).symm := by
    refine Edge.ext ?_
    change ((ihom.ev K).app C).app (op ⦋1⦌)
        ((K.σ 0 k, h.edge) : (K ⊗ (ihom K).obj C) _⦋1⦌) =
      (evalAt k C).app (op ⦋1⦌) h.edge
    rw [evalAt_eq, SSet.comp_app, CategoryTheory.comp_apply]
    refine congrArg (((ihom.ev K).app C).app (op ⦋1⦌)) ?_
    rw [lift_app_apply, const_app, const_one_eq_σ_zero]
    rfl
  refine (congrArg (fun m ↦ eqToHom (ihomHoFunctor_obj_mk_obj_mk f k) ≫
      HomotopyCategory.homMk m ≫ eqToHom (ihomHoFunctor_obj_mk_obj_mk g k).symm) heq).trans ?_
  rw [homMk_ofEq]
  simp

end Evaluation

/-! ### Joyal's pointwise equivalence theorem -/

section PointwiseEquivalence

private noncomputable def unionProdInitEdge (m n : ℕ) (v : Δ[n] _⦋0⦌) :
    (Subcomplex.unionProd.{u} Λ[m + 1 + 1, (0 : Fin (m + 2)).castSucc] ∂Δ[n] :
      SSet.{u}) _⦋1⦌ :=
  let e₀₁ := horn.edge (m + 1 + 1) (0 : Fin (m + 2)).castSucc 0 1 (Fin.zero_le _) (by simp)
  (Subcomplex.unionProd.ι₂ Λ[m + 1 + 1, (0 : Fin (m + 2)).castSucc] ∂Δ[n]).app (op ⦋1⦌)
    ((e₀₁, Δ[n].σ 0 v) :
      ((Λ[m + 1 + 1, (0 : Fin (m + 2)).castSucc] : SSet.{u}) ⊗ Δ[n]) _⦋1⦌)

private lemma type₁_d_pos {m n : ℕ}
    (s : prodStdSimplex.pairingCore.Type₁.{u} (0 : Fin (m + 2)) n) : 0 < s.d := by
  by_contra hd0
  obtain ⟨x, d, hd, idx, hs⟩ := s
  obtain rfl : d = 0 := Nat.eq_zero_of_not_pos hd0
  obtain rfl : idx = 0 := Fin.eq_zero idx
  have h2ne0 : (2 : Fin (m + 3)) ≠ (0 : Fin (m + 2)).castSucc := fun h ↦ by
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 2 < m + 3)] at hv
  obtain ⟨i, hi⟩ := prodStdSimplex.pairingCore.mem_range_left x hd 2 h2ne0
  have h0 : (x.cast hd).simplex.1 0 = 0 := hs.simplex_fst_castSucc
  have h1 : (x.cast hd).simplex.1 1 = 1 := hs.simplex_fst_succ
  fin_cases i
  · have hv := congrArg Fin.val (h0.symm.trans hi)
    simp [Nat.mod_eq_of_lt (by omega : 2 < m + 1 + 1 + 1)] at hv
  · have hv := congrArg Fin.val (h1.symm.trans hi)
    simp [Nat.mod_eq_of_lt (by omega : 2 < m + 1 + 1 + 1)] at hv

private lemma extend_along_finite_rankFunction {X C : SSet.{u}} {A : X.Subcomplex}
    {P : A.Pairing} [P.IsProper] [Finite P.II] (rf : P.RankFunction ℕ) (w : (A : SSet.{u}) ⟶ C)
    (hcell : ∀ (j : ℕ) (c : rf.Cell j) (g : (rf.filtration j : SSet.{u}) ⟶ C),
      Subcomplex.homOfLE (rf.le_filtration j) ≫ g = w →
        ∃ h : Δ[c.dim + 1] ⟶ C, c.horn.ι ≫ h = c.mapHorn ≫ g) :
    ∃ W : X ⟶ C, A.ι ≫ W = w := by
  have hstep : ∀ k : ℕ, ∃ g : (rf.filtration k : SSet.{u}) ⟶ C,
      Subcomplex.homOfLE (rf.le_filtration k) ≫ g = w := fun k ↦ by
    induction k with
    | zero =>
      refine ⟨(Subcomplex.eqToIso (rf.filtration_bot)).hom ≫ w, ?_⟩
      have hhom : Subcomplex.homOfLE (rf.le_filtration 0) ≫
          (Subcomplex.eqToIso (rf.filtration_bot)).hom = 𝟙 (A : SSet.{u}) := by
        rw [← cancel_mono A.ι]; simp
      rw [← Category.assoc, hhom, Category.id_comp]
    | succ k ih =>
      obtain ⟨gk, hgk⟩ := ih
      choose hc_map hhc using fun c : rf.Cell k ↦ hcell k c gk hgk
      let H : rf.sigmaStdSimplex k ⟶ C := Sigma.desc hc_map
      have hcomm : rf.t k ≫ gk = rf.m k ≫ H := by
        ext c : 1
        rw [Subcomplex.Pairing.RankFunction.Cell.ι_t_assoc,
          Subcomplex.Pairing.RankFunction.Cell.ι_m_assoc, colimit.ι_desc]
        exact (hhc c).symm
      let gk' : (rf.filtration (k + 1) : SSet.{u}) ⟶ C := (rf.isPushout k).desc gk H hcomm
      refine ⟨gk', ?_⟩
      have hle : Subcomplex.homOfLE (rf.le_filtration k) ≫
          Subcomplex.homOfLE (rf.filtration_monotone (Nat.le_succ k)) =
          Subcomplex.homOfLE (rf.le_filtration (k + 1)) := by
        rw [← cancel_mono (rf.filtration (k + 1)).ι]; simp
      have hinl : Subcomplex.homOfLE (rf.filtration_monotone (Nat.le_succ k)) ≫ gk' = gk :=
        (rf.isPushout k).inl_desc gk H hcomm
      rw [← hle, Category.assoc, hinl, hgk]
  let _ : Fintype P.II := Fintype.ofFinite P.II
  let K : ℕ := Finset.univ.sup rf.rank + 1
  have htop : rf.filtration K = ⊤ := by
    rw [← rf.iSup_filtration]
    refine le_antisymm (le_iSup rf.filtration K) (iSup_le fun i ↦ ?_)
    rw [rf.filtration_def]
    refine sup_le (rf.le_filtration K) (iSup₂_le fun j _ ↦ iSup_le fun c ↦ ?_)
    have hj : rf.rank c.s ≤ Finset.univ.sup rf.rank := Finset.le_sup (Finset.mem_univ c.s)
    have hcj : rf.rank c.s = j := c.rank_s
    exact rf.subcomplex_le_filtration c (by omega)
  obtain ⟨gK, hgK⟩ := hstep K
  let jTop : X ⟶ (rf.filtration K : SSet.{u}) :=
    (Subcomplex.topIso X).inv ≫ (Subcomplex.eqToIso htop).inv
  have hι : A.ι ≫ jTop = Subcomplex.homOfLE (rf.le_filtration K) := by
    rw [← cancel_mono (rf.filtration K).ι]; simp [jTop]
  exact ⟨jTop ≫ gK, by rw [← Category.assoc, hι, hgK]⟩

private lemma card_init_edge_le (d : ℕ) (hd : 0 < d) (i : Fin (d + 2)) (hi0 : i = 0) :
    ({i, (0 : Fin (d + 2)), (1 : Fin (d + 2))} : Finset (Fin (d + 2))).card ≤ d + 1 := by
  subst hi0
  have hsub : ({(0 : Fin (d + 2)), 0, 1} : Finset (Fin (d + 2))) ⊆ {0, 1} := fun x hx ↦ by
    simpa using hx
  exact (Finset.card_le_card hsub).trans (Finset.card_le_two.trans (by omega))

private lemma cell_hornFilling {C : SSet.{u}} [Quasicategory C]
    {d : ℕ} (hd : 0 < d) {i : Fin (d + 2)} (hi : i < Fin.last (d + 1))
    (σ₀ : (Λ[d + 1, i] : SSet.{u}) ⟶ C)
    (h0_equiv : ∀ (hi0 : i = 0),
      (Edge.mk' (σ₀.app (op ⦋1⦌) (horn.edge (d + 1) i 0 1 (Fin.zero_le _)
        (card_init_edge_le d hd i hi0)))).IsEquivalence) :
    ∃ h : Δ[d + 1] ⟶ C, Λ[d + 1, i].ι ≫ h = σ₀ := by
  obtain _ | r := d
  · omega
  · by_cases hi0 : i = 0
    · subst hi0
      obtain ⟨h, hh⟩ := Quasicategory.hornFilling_zero σ₀ (h0_equiv rfl)
      exact ⟨h, hh.symm⟩
    · obtain ⟨h, hh⟩ := Quasicategory.hornFilling (Fin.pos_iff_ne_zero.2 hi0) hi σ₀
      exact ⟨h, hh.symm⟩

private lemma exists_ext_unionProd_zero {C : SSet.{u}} [Quasicategory C] (m n : ℕ)
    (w : (Subcomplex.unionProd.{u}
      Λ[m + 1 + 1, (0 : Fin (m + 2)).castSucc] ∂Δ[n] : SSet.{u}) ⟶ C)
    (hw : ∀ v : Δ[n] _⦋0⦌,
      (Edge.mk' (w.app (op ⦋1⦌) (unionProdInitEdge m n v))).IsEquivalence) :
    ∃ W : (Δ[m + 1 + 1] : SSet.{u}) ⊗ Δ[n] ⟶ C,
      (Subcomplex.unionProd Λ[m + 1 + 1, (0 : Fin (m + 2)).castSucc] ∂Δ[n]).ι ≫ W = w := by
  let PC := prodStdSimplex.pairingCore.{u} (0 : Fin (m + 2)) n
  let P := PC.pairing
  have hfinN :
      Finite (Subcomplex.unionProd.{u} Λ[m + 1 + 1, (0 : Fin (m + 2)).castSucc] ∂Δ[n]).N :=
    Finite.of_injective Subcomplex.N.toN fun _ _ h ↦ (Subcomplex.N.ext_iff _ _).2 h
  have : Finite P.II := Subtype.finite
  let rf := P.rankFunction
  refine extend_along_finite_rankFunction rf w fun j c g hg ↦ ?_
  obtain ⟨s, hs_eq⟩ := PC.equivII.surjective c.s
  let s' : prodStdSimplex.pairingCore.Type₁.{u} (0 : Fin (m + 2)) n := s
  have hd_eq : c.dim = s'.d := by change c.s.val.dim = s'.d; rw [← hs_eq]; rfl
  have hd_pos : 0 < c.dim := hd_eq ▸ type₁_d_pos s'
  have hval : (c.index : ℕ) = (s'.index : ℕ) := by
    have hidx_eq : ∀ {d₁ d₂ : ℕ}
        {x₁ y₁ x₂ y₂ : ((Δ[m + 1 + 1] : SSet.{u}) ⊗ Δ[n]).S}
        (h₁ : x₁.IsUniquelyCodimOneFace y₁) (h₂ : x₂.IsUniquelyCodimOneFace y₂)
        (hd₁ : x₁.dim = d₁) (hd₂ : x₂.dim = d₂),
        x₁ = x₂ → y₁ = y₂ → (h₁.index hd₁ : ℕ) = (h₂.index hd₂ : ℕ) := by
      rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl; rfl
    have hp_s : (P.p c.s).val = PC.type₁ s := by rw [← hs_eq]; exact (PC.type₁_pairing s).symm
    exact (hidx_eq (P.isUniquelyCodimOneFace c.s) (PC.isUniquelyCodimOneFace s) rfl rfl
      (congrArg (fun z : _ ↦ z.toN.toS) (congrArg Subtype.val hs_eq.symm))
      (congrArg (fun z : _ ↦ z.toN.toS) hp_s)).trans (PC.isUniquelyCodimOneFace_index_coe s rfl)
  have hidx_lt : c.index < Fin.last (c.dim + 1) := by
    rw [Fin.lt_def, Fin.val_last, hval]
    exact Nat.lt_of_lt_of_le s'.index.isLt (Nat.succ_le_succ (le_of_eq hd_eq.symm))
  refine cell_hornFilling hd_pos hidx_lt (c.mapHorn ≫ g) fun hi0 ↦ ?_
  have hs0 : s'.index = 0 := Fin.ext (by rw [← hval, hi0]; rfl)
  have hisIdx : prodStdSimplex.pairingCore.IsIndex s'.x s'.hd (Fin.succ 0) := by
    simpa [hs0] using s'.isIndex
  let v : Δ[n] _⦋0⦌ := stdSimplex.obj₀Equiv.symm ((s'.x.cast s'.hd).simplex.2 0)
  refine (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _)
    (e' := Edge.mk' (w.app (op ⦋1⦌) (unionProdInitEdge m n v))) ?_).2 (hw v)
  change (c.mapHorn ≫ g).app (op ⦋1⦌) _ = w.app (op ⦋1⦌) (unionProdInitEdge m n v)
  suffices h_in_fil : c.mapHorn.app (op ⦋1⦌)
      (horn.edge (c.dim + 1) c.index 0 1 (Fin.zero_le _)
        (card_init_edge_le c.dim hd_pos c.index hi0)) =
      (Subcomplex.homOfLE (rf.le_filtration j)).app (op ⦋1⦌) (unionProdInitEdge m n v) by
    rw [SSet.comp_app, CategoryTheory.comp_apply, h_in_fil,
      ← CategoryTheory.comp_apply, ← SSet.comp_app, hg]
  refine injective_of_mono ((rf.filtration j).ι.app (op ⦋1⦌)) ?_
  have lhs_eq : ((rf.filtration j).ι.app (op ⦋1⦌))
      (c.mapHorn.app (op ⦋1⦌) (horn.edge (c.dim + 1) c.index 0 1 (Fin.zero_le _)
        (card_init_edge_le c.dim hd_pos c.index hi0))) =
      c.map.app (op ⦋1⦌) (stdSimplex.edge (c.dim + 1) 0 1 (Fin.zero_le _)) := by
    rw [← CategoryTheory.comp_apply, ← SSet.comp_app, c.mapHorn_ι]; rfl
  have rhs_eq : ((rf.filtration j).ι.app (op ⦋1⦌))
      ((Subcomplex.homOfLE (rf.le_filtration j)).app (op ⦋1⦌) (unionProdInitEdge m n v)) =
      ((stdSimplex.edge (m + 1 + 1) 0 1 (Fin.zero_le _), Δ[n].σ 0 v) :
        ((Δ[m + 1 + 1] : SSet.{u}) ⊗ Δ[n]) _⦋1⦌) := by
    rw [← CategoryTheory.comp_apply, ← SSet.comp_app, Subcomplex.homOfLE_ι]; rfl
  rw [lhs_eq, rhs_eq]
  have hp_eq : (P.p c.s).val = PC.type₁ s := by rw [← hs_eq]; exact (PC.type₁_pairing s).symm
  have hS : SSet.S.mk (((P.p c.s).val.cast (P.isUniquelyCodimOneFace c.s).dim_eq).simplex) =
      SSet.S.mk ((s'.x.cast s'.hd).simplex) :=
    (((P.p c.s).val).toN.toS.cast_eq_self (P.isUniquelyCodimOneFace c.s).dim_eq).trans
      (by rw [hp_eq]; rfl)
  have h01 : ∀ {d₁ d₂ : ℕ} (a : ((Δ[m + 1 + 1] : SSet.{u}) ⊗ Δ[n]) _⦋d₁ + 1⦌)
      (b : ((Δ[m + 1 + 1] : SSet.{u}) ⊗ Δ[n]) _⦋d₂ + 1⦌),
      SSet.S.mk a = SSet.S.mk b → b.1 0 = 0 → b.1 1 = 1 →
      b.2 0 = (s'.x.cast s'.hd).simplex.2 0 → b.2 1 = (s'.x.cast s'.hd).simplex.2 0 →
      ((Δ[m + 1 + 1] : SSet.{u}) ⊗ Δ[n]).map
        (stdSimplex.objEquiv.{u} (stdSimplex.edge.{u} (d₁ + 1) 0 1 (Fin.zero_le _))).op a =
      ((stdSimplex.edge (m + 1 + 1) 0 1 (Fin.zero_le _), Δ[n].σ 0 v) :
        ((Δ[m + 1 + 1] : SSet.{u}) ⊗ Δ[n]) _⦋1⦌) := by
    intro d₁ d₂ a b hab hb01 hb11 hb02 hb12
    obtain rfl : d₁ = d₂ := Nat.succ.inj (congrArg SSet.S.dim hab)
    obtain rfl : a = b := (SSet.S.ext_iff a b).1 hab
    refine Prod.ext (stdSimplex.ext _ _ fun t ↦ ?_) (stdSimplex.ext _ _ fun t ↦ ?_)
    · fin_cases t; exacts [hb01, hb11]
    · fin_cases t; exacts [hb02, hb12]
  exact h01 _ ((s'.x.cast s'.hd).simplex) hS
    hisIdx.simplex_fst_castSucc hisIdx.simplex_fst_succ rfl hisIdx.simplex_snd_succ

/-- **Joyal's Pointwise Equivalence Theorem**: for any simplicial set `K` and quasicategory `C`,
an edge `h : f ⟶ g` of `Fun(K, C)` is an equivalence in `Fun(K, C)` if and only if, for every
vertex `k : K _⦋0⦌`, the evaluated edge `h.map (evalAt k C)` is an equivalence in `C`. -/
theorem Edge.isEquivalence_ihom_iff {K C : SSet.{u}} [Quasicategory C]
    {f g : ((ihom K).obj C) _⦋0⦌} (h : ((ihom K).obj C).Edge f g) :
    h.IsEquivalence ↔ ∀ k : K _⦋0⦌, (h.map (evalAt k C)).IsEquivalence := by
  refine ⟨fun hh k ↦ hh.map (evalAt k C), fun hk ↦ ?_⟩
  rw [Edge.isEquivalence_iff_hornFilling_zero]
  intro m σ₀ hσ₀
  let S : (Δ[m + 1 + 1] : SSet.{u}).Subcomplex := Λ[m + 1 + 1, (0 : Fin (m + 2)).castSucc]
  let σ₀' : (S : SSet.{u}) ⟶ (ihom K).obj C := σ₀
  let e_horn : (S : SSet.{u}) _⦋1⦌ :=
    horn.edge (m + 1 + 1) (0 : Fin (m + 2)).castSucc 0 1 (Fin.zero_le _) (by simp)
  let P₀ : ((ihom (S : SSet.{u})).obj C) _⦋0⦌ → Prop := fun q ↦
    (Edge.mk' ((ihomObj₀Equiv (S : SSet.{u}) C q).app (op ⦋1⦌) e_horn)).IsEquivalence
  let Q₀ : (((ihom Δ[m + 1 + 1]).obj C)) _⦋0⦌ → Prop := fun q ↦
    P₀ (((pre S.ι).app C).app (op ⦋0⦌) q)
  let A_dom := ((ihom Δ[m + 1 + 1]).obj C).fullEnhancedSubcategory Q₀
  let B_cod := ((ihom (S : SSet.{u})).obj C).fullEnhancedSubcategory P₀
  let π : (A_dom : SSet.{u}) ⟶ (B_cod : SSet.{u}) :=
    Subcomplex.lift (A_dom.ι ≫ (pre S.ι).app C) (by
      rw [range_le_fullEnhancedSubcategory_iff]
      exact fun q ↦ (mem_fullEnhancedSubcategory_obj_zero_iff Q₀ q.1).1 q.2)
  have hπ_ι : π ≫ B_cod.ι = A_dom.ι ≫ (pre S.ι).app C := Subcomplex.lift_ι _ _
  have hrlp : (MorphismProperty.monomorphisms SSet.{u}).rlp π := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {t b} sq ↦ ?_⟩
    let t' : (∂Δ[n] : SSet.{u}) ⟶ (ihom Δ[m + 1 + 1]).obj C := t ≫ A_dom.ι
    let b' : Δ[n] ⟶ (ihom (S : SSet.{u})).obj C := b ≫ B_cod.ι
    have hcomm' : t' ≫ (pre S.ι).app C = ∂Δ[n].ι ≫ b' := by
      dsimp [t', b']; rw [Category.assoc, ← hπ_ι, ← Category.assoc, sq.w, Category.assoc]
    let u₁ : (Δ[m + 1 + 1] : SSet.{u}) ⊗ ∂Δ[n] ⟶ C := uncurry t'
    let u₂ : (S : SSet.{u}) ⊗ Δ[n] ⟶ C := uncurry b'
    have hu_comm :
        (S.ι ▷ (∂Δ[n] : SSet.{u})) ≫ u₁ = ((S : SSet.{u}) ◁ ∂Δ[n].ι) ≫ u₂ := by
      rw [← uncurry_pre_app, ← uncurry_natural_left, hcomm']
    let w : (S.unionProd ∂Δ[n] : SSet.{u}) ⟶ C :=
      (Subcomplex.unionProd.isPushout S ∂Δ[n]).desc u₁ u₂ hu_comm
    have hw : ∀ v : Δ[n] _⦋0⦌,
        (Edge.mk' (w.app (op ⦋1⦌) (unionProdInitEdge m n v))).IsEquivalence := fun v ↦ by
      have hvP : P₀ (b'.app (op ⦋0⦌) v) :=
        (mem_fullEnhancedSubcategory_obj_zero_iff P₀ _).1 (b.app (op ⦋0⦌) v).2
      let ev_bv :=
        (ihomObj₀Equiv (S : SSet.{u}) C (b'.app (op ⦋0⦌) v)).app (op ⦋1⦌) e_horn
      refine (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _)
        (e' := Edge.mk' ev_bv) ?_).2 hvP
      change w.app (op ⦋1⦌) (unionProdInitEdge m n v) = ev_bv
      have hw₂ := (Subcomplex.unionProd.isPushout S ∂Δ[n]).inr_desc u₁ u₂ hu_comm
      have hw_app := congrArg (fun φ : (S : SSet.{u}) ⊗ Δ[n] ⟶ C ↦
        φ.app (op ⦋1⦌) ((e_horn, Δ[n].σ 0 v) : ((S : SSet.{u}) ⊗ Δ[n]) _⦋1⦌)) hw₂
      refine hw_app.trans ?_
      have hb'_eq : (S : SSet.{u}) ◁ yonedaEquiv.symm v ≫ u₂ =
          fst (S : SSet.{u}) Δ[0] ≫
            ihomObj₀Equiv (S : SSet.{u}) C (b'.app (op ⦋0⦌) v) := by
        rw [fst_comp_ihomObj₀Equiv, ihomObjEquiv_apply, ← yonedaEquiv_symm_comp,
          uncurry_natural_left]
      let pair₀ : ((S : SSet.{u}) ⊗ Δ[0]) _⦋1⦌ :=
        (e_horn, Δ[0].σ 0 (stdSimplex.obj₀Equiv.symm 0))
      have happ := congrArg (fun φ : _ ⟶ C ↦ φ.app (op ⦋1⦌) pair₀) hb'_eq
      refine Eq.trans ?_ happ
      change u₂.app (op ⦋1⦌) ((e_horn, Δ[n].σ 0 v) : ((S : SSet.{u}) ⊗ Δ[n]) _⦋1⦌) =
        u₂.app (op ⦋1⦌) (((S : SSet.{u}) ◁ yonedaEquiv.symm v).app (op ⦋1⦌) pair₀)
      refine congrArg (u₂.app (op ⦋1⦌)) (Prod.ext rfl (stdSimplex.ext _ _ fun t ↦ ?_))
      fin_cases t <;> rfl
    obtain ⟨W, hW⟩ := exists_ext_unionProd_zero m n w hw
    let l' : Δ[n] ⟶ (ihom Δ[m + 1 + 1]).obj C := curry W
    have hl'_fac_right : l' ≫ (pre S.ι).app C = b' := by
      apply uncurry_injective
      rw [uncurry_pre_app, uncurry_curry, ← Subcomplex.unionProd.ι₂_ι_assoc S ∂Δ[n], hW,
        (Subcomplex.unionProd.isPushout S ∂Δ[n]).inr_desc]
    have hl'_fac_left : ∂Δ[n].ι ≫ l' = t' := by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry,
        ← Subcomplex.unionProd.ι₁_ι_assoc S ∂Δ[n], hW,
        (Subcomplex.unionProd.isPushout S ∂Δ[n]).inl_desc]
    have hl'_range : Subcomplex.range l' ≤ A_dom := by
      rw [range_le_fullEnhancedSubcategory_iff]
      intro v; dsimp [Q₀]
      rw [← CategoryTheory.comp_apply, ← SSet.comp_app, hl'_fac_right]
      exact (mem_fullEnhancedSubcategory_obj_zero_iff P₀ _).1 (b.app (op ⦋0⦌) v).2
    refine ⟨⟨{ l := Subcomplex.lift l' hl'_range, fac_left := ?_, fac_right := ?_ }⟩⟩
    · rw [← cancel_mono A_dom.ι, Category.assoc, Subcomplex.lift_ι, hl'_fac_left]
    · rw [← cancel_mono B_cod.ι, Category.assoc, hπ_ι, ← Category.assoc,
        Subcomplex.lift_ι, hl'_fac_right]
  let u : (S : SSet.{u}) ⊗ K ⟶ C := (β_ (S : SSet.{u}) K).hom ≫ uncurry σ₀'
  let τ₀' : K ⟶ (ihom (S : SSet.{u})).obj C := curry u
  have hτ₀'_range : Subcomplex.range τ₀' ≤ B_cod := by
    rw [range_le_fullEnhancedSubcategory_iff]
    intro k; dsimp [P₀]
    have hτ_k :
        fst (S : SSet.{u}) Δ[0] ≫
          ihomObj₀Equiv (S : SSet.{u}) C (τ₀'.app (op ⦋0⦌) k) =
        (S : SSet.{u}) ◁ yonedaEquiv.symm k ≫ u := by
      rw [fst_comp_ihomObj₀Equiv, ihomObjEquiv_apply, ← yonedaEquiv_symm_comp,
        uncurry_natural_left, uncurry_curry]
    let pair₀ : ((S : SSet.{u}) ⊗ Δ[0]) _⦋1⦌ :=
      (e_horn, Δ[0].σ 0 (stdSimplex.obj₀Equiv.symm 0))
    have happ_lhs :
        (ihomObj₀Equiv (S : SSet.{u}) C (τ₀'.app (op ⦋0⦌) k)).app (op ⦋1⦌) e_horn =
        ((S : SSet.{u}) ◁ yonedaEquiv.symm k ≫ u).app (op ⦋1⦌) pair₀ :=
      congrArg (fun φ : _ ⟶ C ↦ φ.app (op ⦋1⦌) pair₀) hτ_k
    refine (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _) (e' := h.map (evalAt k C)) ?_).2
      (hk k)
    change (ihomObj₀Equiv (S : SSet.{u}) C (τ₀'.app (op ⦋0⦌) k)).app (op ⦋1⦌) e_horn =
      (evalAt k C).app (op ⦋1⦌) h.edge
    rw [happ_lhs, ← hσ₀, evalAt_app_one]
    let j₀₁ : Δ[1] ⟶ (S : SSet.{u}) := yonedaEquiv.symm e_horn
    have hj₀₁ : σ₀.app (op ⦋1⦌) (horn.edge (m + 2) 0 0 1 (Fin.zero_le _) (by simp)) =
        yonedaEquiv (j₀₁ ≫ σ₀') := by
      change σ₀'.app (op ⦋1⦌) e_horn = _; rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hj₀₁, ihomObjEquiv_apply, Equiv.symm_apply_apply, uncurry_natural_left]
    refine congrArg ((uncurry σ₀').app (op ⦋1⦌)) (Prod.ext ?_ ?_)
    · change (yonedaEquiv.symm k).app (op ⦋1⦌)
          (Δ[0].σ 0 (stdSimplex.obj₀Equiv.symm 0)) = K.σ 0 k
      have hk_id : (yonedaEquiv.symm k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = k := by
        have h0 : stdSimplex.obj₀Equiv.{u}.symm 0 = yonedaEquiv (𝟙 Δ[0]) :=
          stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl
        rw [h0, ← stdSimplex.yonedaEquiv_eq_app_id, Equiv.apply_symm_apply]
      exact (SSet.σ_naturality_apply (yonedaEquiv.symm k) 0
        (stdSimplex.obj₀Equiv.symm 0)).trans (congrArg (K.σ 0) hk_id)
    · change e_horn = j₀₁.app (op ⦋1⦌) (yonedaEquiv (𝟙 Δ[1]))
      rw [← stdSimplex.yonedaEquiv_eq_app_id, Equiv.apply_symm_apply]
  let τ₀ : K ⟶ (B_cod : SSet.{u}) := Subcomplex.lift τ₀' hτ₀'_range
  have : HasLiftingProperty (initial.to K) π := hrlp _ (inferInstance : Mono (initial.to K))
  have sq : CommSq (initial.to (A_dom : SSet.{u})) (initial.to K) π τ₀ :=
    ⟨initialIsInitial.hom_ext _ _⟩
  let τ : K ⟶ (ihom Δ[m + 1 + 1]).obj C := sq.lift ≫ A_dom.ι
  have hτ_fac : τ ≫ (pre S.ι).app C = τ₀' := by
    dsimp [τ]
    rw [Category.assoc, ← hπ_ι, ← Category.assoc, sq.fac_right, Subcomplex.lift_ι]
  refine ⟨curry ((β_ K Δ[m + 1 + 1]).hom ≫ uncurry τ), ?_⟩
  symm; apply uncurry_injective
  change uncurry (S.ι ≫ curry ((β_ K Δ[m + 1 + 1]).hom ≫ uncurry τ)) = uncurry σ₀'
  rw [uncurry_natural_left, uncurry_curry, ← Category.assoc,
    BraidedCategory.braiding_naturality_right K S.ι, Category.assoc, ← uncurry_pre_app, hτ_fac,
    uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry K (S : SSet.{u}),
    Category.id_comp]

/-- An edge of an indexed product `∏ᶜ F` of simplicial sets is an equivalence if and only if
each of its projections `e.map (Pi.π F i)` is an equivalence in `F i`. -/
theorem Edge.isEquivalence_pi_iff {ι : Type u} {F : ι → SSet.{u}}
    {x y : (∏ᶜ F : SSet.{u}) _⦋0⦌} (e : (∏ᶜ F : SSet.{u}).Edge x y) :
    e.IsEquivalence ↔ ∀ i : ι, (e.map (Pi.π F i)).IsEquivalence := by
  refine ⟨fun he i ↦ he.map (Pi.π F i), fun h ↦ ?_⟩
  let invF : ∀ i : ι, (F i).Edge ((Pi.π F i).app _ y) ((Pi.π F i).app _ x) :=
    fun i ↦ (h i).invStruct.inv
  have hpi_ext : ∀ {d : SimplexCategoryᵒᵖ} {u v : (∏ᶜ F : SSet.{u}).obj d},
      (∀ i : ι, (Pi.π F i).app d u = (Pi.π F i).app d v) → u = v := fun {d _ _} huv ↦ by
    have hcone := isLimitOfPreserves ((CategoryTheory.evaluation _ _).obj d) (productIsProduct F)
    apply (Types.isLimitEquivSections hcone).injective
    ext ⟨i⟩
    exact huv i
  have hlift_π : ∀ {n : ℕ} (z : ∀ i : ι, (F i) _⦋n⦌) (i : ι),
      (Pi.π F i).app (op ⦋n⦌) (yonedaEquiv (Pi.lift fun j ↦ yonedaEquiv.symm (z j))) = z i :=
    fun z i ↦ by
      have hc : Pi.lift (fun j ↦ yonedaEquiv.symm (z j)) ≫ Pi.π F i =
          yonedaEquiv.symm (z i) := by simp
      rw [← yonedaEquiv_comp, hc, Equiv.apply_symm_apply]
  let g_edge : (∏ᶜ F : SSet.{u}) _⦋1⦌ :=
    yonedaEquiv (Pi.lift fun i ↦ yonedaEquiv.symm (invF i).edge)
  let g : (∏ᶜ F : SSet.{u}).Edge y x := Edge.mk g_edge
    (hpi_ext fun i ↦ by rw [SSet.δ_naturality_apply, hlift_π, (invF i).src_eq])
    (hpi_ext fun i ↦ by rw [SSet.δ_naturality_apply, hlift_π, (invF i).tgt_eq])
  let c₁ : Edge.CompStruct e g (.id x) :=
    Edge.CompStruct.mk (yonedaEquiv (Pi.lift fun i ↦ yonedaEquiv.symm
        (h i).invStruct.homInvId.simplex))
      (hpi_ext fun i ↦ by
        rw [SSet.δ_naturality_apply, hlift_π, (h i).invStruct.homInvId.d₂]; rfl)
      (hpi_ext fun i ↦ by
        rw [SSet.δ_naturality_apply, hlift_π, (h i).invStruct.homInvId.d₀]
        exact (hlift_π (fun j ↦ (invF j).edge) i).symm)
      (hpi_ext fun i ↦ by
        rw [SSet.δ_naturality_apply, hlift_π, (h i).invStruct.homInvId.d₁]
        exact (SSet.σ_naturality_apply (Pi.π F i) 0 x).symm)
  let c₂ : Edge.CompStruct g e (.id y) :=
    Edge.CompStruct.mk (yonedaEquiv (Pi.lift fun i ↦ yonedaEquiv.symm
        (h i).invStruct.invHomId.simplex))
      (hpi_ext fun i ↦ by
        rw [SSet.δ_naturality_apply, hlift_π, (h i).invStruct.invHomId.d₂]
        exact (hlift_π (fun j ↦ (invF j).edge) i).symm)
      (hpi_ext fun i ↦ by
        rw [SSet.δ_naturality_apply, hlift_π, (h i).invStruct.invHomId.d₀]; rfl)
      (hpi_ext fun i ↦ by
        rw [SSet.δ_naturality_apply, hlift_π, (h i).invStruct.invHomId.d₁]
        exact (SSet.σ_naturality_apply (Pi.π F i) 0 y).symm)
  exact Edge.InvStruct.isEquivalence { inv := g, homInvId := c₁, invHomId := c₂ }

/-- The product evaluation map `Fun(K, C) ⟶ ∏_{k ∈ K₀} C` assembling
`(evalAt k C)_{k ∈ K₀}`. -/
@[expose]
noncomputable def evalPi (K C : SSet.{u}) : (ihom K).obj C ⟶ ∏ᶜ fun _ : K _⦋0⦌ ↦ C :=
  Pi.lift fun k ↦ evalAt k C

/-- Unfolding equation for `SSet.evalPi`. -/
lemma evalPi_def (K C : SSet.{u}) : evalPi K C = Pi.lift fun k ↦ evalAt k C := rfl

/-- Projecting `evalPi K C` onto the `k`-th factor recovers `evalAt k C`. -/
@[reassoc (attr := simp), grind =]
lemma evalPi_π (K C : SSet.{u}) (k : K _⦋0⦌) :
    evalPi K C ≫ Pi.π (fun _ : K _⦋0⦌ ↦ C) k = evalAt k C := by
  simp [evalPi]

/-- For any simplicial set `K` and quasicategory `C`, `evalPi K C` is conservative. -/
instance instIsConservativeEvalPi (K C : SSet.{u}) [Quasicategory C] :
    IsConservative (evalPi K C) where
  isEquivalence_of_map _ _ e he :=
    (Edge.isEquivalence_ihom_iff e).2 fun k ↦
      (Edge.isEquivalence_iff_of_edge_eq
        (e := (e.map (evalPi K C)).map (Pi.π (fun _ : K _⦋0⦌ ↦ C) k))
        (e' := e.map (evalAt k C)) (by
          change (evalPi K C ≫ Pi.π (fun _ : K _⦋0⦌ ↦ C) k).app (op ⦋1⦌) e.edge = _
          rw [evalPi_π]; rfl)).1 (he.map (Pi.π (fun _ : K _⦋0⦌ ↦ C) k))

private lemma homMk_surjective_of_qcat {X : SSet.{u}} [Quasicategory X]
    {x₀ x₁ : X _⦋0⦌} (γ : HomotopyCategory.mk x₀ ⟶ HomotopyCategory.mk x₁) :
    ∃ e : X.Edge x₀ x₁, HomotopyCategory.homMk e = γ := by
  let X₂ := (truncation 2).obj X
  let G := Truncated.HomotopyCategory.toHomotopyCategory₂ X₂
  have hfaith : G.Faithful := by
    have hinv := (Truncated.HomotopyCategory₂.equivalence X₂).fullyFaithfulInverse.faithful
    rwa [Truncated.HomotopyCategory₂.equivalence_inverse] at hinv
  obtain ⟨e, he⟩ := Truncated.HomotopyCategory₂.homMk_surjective
    (eqToHom (Truncated.HomotopyCategory.toHomotopyCategory₂_obj_mk X₂ x₀).symm ≫
      G.map γ ≫ eqToHom (Truncated.HomotopyCategory.toHomotopyCategory₂_obj_mk X₂ x₁))
  refine ⟨Edge.ofTruncated e, hfaith.map_injective ?_⟩
  change G.map (Truncated.HomotopyCategory.homMk e) = G.map γ
  rw [Truncated.HomotopyCategory.toHomotopyCategory₂_map_homMk, he]
  simp [G, X₂]

/-- For any simplicial set `K` and quasicategory `C`, a morphism `γ` in `ho Fun(K, C)` is an
isomorphism iff for every `k : K _⦋0⦌`, `((ihomHoFunctor K C).map γ).app (.mk k)` is an
isomorphism. -/
theorem isIso_ihomHoFunctor_map_iff {K C : SSet.{u}} [Quasicategory C]
    {a b : hoFunctor.obj ((ihom K).obj C)} (γ : a ⟶ b) :
    IsIso γ ↔ ∀ k : K _⦋0⦌, IsIso (((ihomHoFunctor K C).map γ).app (.mk k)) := by
  refine ⟨fun hγ k ↦ ?_, fun hk ↦ ?_⟩
  · have : IsIso ((ihomHoFunctor K C).map γ) := inferInstance
    infer_instance
  · induction a using HomotopyCategory.rec with | mk f => ?_
    induction b using HomotopyCategory.rec with | mk g => ?_
    obtain ⟨e, rfl⟩ := homMk_surjective_of_qcat γ
    rw [← Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk, Edge.isEquivalence_ihom_iff]
    intro k
    rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
    have h_app := hk k
    rw [ihomHoFunctor_map_homMk_app_eq_evalAt] at h_app
    have h1 : IsIso (HomotopyCategory.homMk (e.map (evalAt k C)) ≫
        eqToHom (ihomHoFunctor_obj_mk_obj_mk_eq_evalAt g k).symm) :=
      IsIso.of_isIso_comp_left (eqToHom (ihomHoFunctor_obj_mk_obj_mk_eq_evalAt f k)) _
    exact IsIso.of_isIso_comp_right _ (eqToHom (ihomHoFunctor_obj_mk_obj_mk_eq_evalAt g k).symm)

/-- In `SSet.QCat`, a `2`-morphism `α : f ⟶ g` between `1`-morphisms `f g : X ⟶ Y` is
invertible if and only if for every vertex `x : X.obj _⦋0⦌`, the component
`((QCat.homotopyCategoryFunctor X Y).map α).app (.mk x)` is an isomorphism in `ho Y`. -/
theorem QCat.isIso_iff_forall_isIso_homotopyCategoryFunctor_map_app
    {X Y : QCat.{u}} {f g : X ⟶ Y} (α : f ⟶ g) :
    IsIso α ↔
      ∀ x : X.obj _⦋0⦌, IsIso (((QCat.homotopyCategoryFunctor X Y).map α).app (.mk x)) := by
  let a : hoFunctor.obj ((ihom X.obj).obj Y.obj) := CatEnrichedOrdinary.homEquiv f
  let b : hoFunctor.obj ((ihom X.obj).obj Y.obj) := CatEnrichedOrdinary.homEquiv g
  let γ : a ⟶ b := α.base
  have hα : IsIso α ↔ IsIso γ :=
    ⟨fun hIso ↦ ⟨(inv α).base, congrArg CatEnrichedOrdinary.Hom.base (IsIso.hom_inv_id α),
        congrArg CatEnrichedOrdinary.Hom.base (IsIso.inv_hom_id α)⟩,
      fun ⟨γ_inv, h1, h2⟩ ↦ ⟨CatEnrichedOrdinary.Hom.mk γ_inv,
        CatEnrichedOrdinary.Hom.ext _ _ h1, CatEnrichedOrdinary.Hom.ext _ _ h2⟩⟩
  have := Y.property
  rw [hα, isIso_ihomHoFunctor_map_iff γ]
  refine forall_congr' fun x ↦ ?_
  rw [QCat.homotopyCategoryFunctor_map, NatTrans.comp_app, NatTrans.comp_app,
    eqToHom_app, eqToHom_app]
  constructor
  · intro h
    have : IsIso (((ihomHoFunctor X.obj Y.obj).map γ).app (.mk x)) := h
    infer_instance
  · intro hcomp
    have h1 : IsIso (((ihomHoFunctor X.obj Y.obj).map γ).app (.mk x) ≫
        eqToHom (congrArg (fun F ↦ F.obj (.mk x))
          (QCat.homotopyCategoryFunctor_obj_eq_ihomHoFunctor_obj g).symm)) :=
      @IsIso.of_isIso_comp_left _ _ _ _ _
        (eqToHom (congrArg (fun F ↦ F.obj (.mk x))
          (QCat.homotopyCategoryFunctor_obj_eq_ihomHoFunctor_obj f))) _ inferInstance hcomp
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _
      (eqToHom (congrArg (fun F ↦ F.obj (.mk x))
        (QCat.homotopyCategoryFunctor_obj_eq_ihomHoFunctor_obj g).symm)) inferInstance h1

/-- In `SSet.QCat`, a `2`-morphism `α : f ⟶ g` is invertible if and only if
`(QCat.homotopyCategoryFunctor X Y).map α` is a natural isomorphism. -/
theorem QCat.isIso_iff_isIso_homotopyCategoryFunctor_map
    {X Y : QCat.{u}} {f g : X ⟶ Y} (α : f ⟶ g) :
    IsIso α ↔ IsIso ((QCat.homotopyCategoryFunctor X Y).map α) := by
  rw [QCat.isIso_iff_forall_isIso_homotopyCategoryFunctor_map_app, NatTrans.isIso_iff_isIso_app]
  exact ⟨fun h z ↦ by induction z using HomotopyCategory.rec with | mk x => exact h x,
    fun h x ↦ h (.mk x)⟩

end PointwiseEquivalence

/-! ### Nontriviality and separating witnesses -/

section Witnesses

/-- If `K` has at least one vertex and `C` has at least two distinct vertices, then `Fun(K, C)`
has at least two distinct vertices (witnessed by constant functors). -/
instance ihom_nontrivial_obj_zero (K C : SSet.{u})
    [Nonempty (K _⦋0⦌)] [Nontrivial (C _⦋0⦌)] :
    Nontrivial (((ihom K).obj C) _⦋0⦌) := by
  obtain ⟨k⟩ := ‹Nonempty (K _⦋0⦌)›
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (C _⦋0⦌)
  let cx := (constMaps K C).app (op ⦋0⦌) x
  let cy := (constMaps K C).app (op ⦋0⦌) y
  refine ⟨cx, cy, fun h ↦ hxy ?_⟩
  have h1 := congrArg ((evalAt k C).app (op ⦋0⦌)) h
  have hx : (evalAt k C).app (op ⦋0⦌) cx = x :=
    congrArg (fun φ : C ⟶ C ↦ φ.app (op ⦋0⦌) x) (constMaps_evalAt K k C)
  have hy : (evalAt k C).app (op ⦋0⦌) cy = y :=
    congrArg (fun φ : C ⟶ C ↦ φ.app (op ⦋0⦌) y) (constMaps_evalAt K k C)
  exact hx.symm.trans (h1.trans hy)

/-- Positive non-vacuity witness for `SSet.Edge.isEquivalence_ihom_iff`: in the nontrivial functor
quasicategory `Fun(Δ[1], coherentIso)`, there exist distinct vertices `f ≠ g` joined by an
equivalence edge `h : f ⟶ g`. -/
theorem exists_nonDegenerate_isEquivalence_ihom_stdSimplex_one :
    ∃ (f g : ((ihom (Δ[1] : SSet.{u})).obj coherentIso.{u}) _⦋0⦌)
      (h : ((ihom (Δ[1] : SSet.{u})).obj coherentIso.{u}).Edge f g),
      f ≠ g ∧ h.IsEquivalence := by
  let f : ((ihom (Δ[1] : SSet.{u})).obj coherentIso.{u}) _⦋0⦌ :=
    (constMaps Δ[1] coherentIso).app (op ⦋0⦌) coherentIso.x₀
  let g : ((ihom (Δ[1] : SSet.{u})).obj coherentIso.{u}) _⦋0⦌ :=
    (constMaps Δ[1] coherentIso).app (op ⦋0⦌) coherentIso.x₁
  let h : ((ihom (Δ[1] : SSet.{u})).obj coherentIso.{u}).Edge f g :=
    coherentIso.hom.map (constMaps Δ[1] coherentIso)
  refine ⟨f, g, h, fun hfg ↦ ?_, (Edge.isEquivalence_ihom_iff h).2 fun k ↦ ?_⟩
  · let v₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    have hk0 : (evalAt v₀ coherentIso).app (op ⦋0⦌) f = coherentIso.x₀ :=
      congrArg (fun φ : coherentIso ⟶ coherentIso ↦ φ.app (op ⦋0⦌) coherentIso.x₀)
        (constMaps_evalAt Δ[1] v₀ coherentIso)
    have hk1 : (evalAt v₀ coherentIso).app (op ⦋0⦌) g = coherentIso.x₁ :=
      congrArg (fun φ : coherentIso ⟶ coherentIso ↦ φ.app (op ⦋0⦌) coherentIso.x₁)
        (constMaps_evalAt Δ[1] v₀ coherentIso)
    have hx01 : coherentIso.x₀.{u} = coherentIso.x₁ :=
      hk0.symm.trans ((congrArg ((evalAt v₀ coherentIso).app (op ⦋0⦌)) hfg).trans hk1)
    have h' : WalkingIso.zero.{u} = WalkingIso.one.{u} :=
      congrArg (fun z : ComposableArrows WalkingIso.{u} 0 ↦ z.obj 0) hx01
    have h'' := congrArg WalkingIso.equivBool h'
    simp [WalkingIso.equivBool, WalkingIso.zero, WalkingIso.one] at h''
  · refine (Edge.isEquivalence_iff_of_edge_eq
      (e := h.map (evalAt k coherentIso)) (e' := coherentIso.hom) ?_).2
      coherentIso.invStructHom.isEquivalence
    change (constMaps Δ[1] coherentIso ≫ evalAt k coherentIso).app (op ⦋1⦌)
      coherentIso.hom.edge = coherentIso.hom.edge
    rw [constMaps_evalAt]; rfl

/-- Sharpness witness for `SSet.Edge.isEquivalence_ihom_iff`: in the nontrivial functor
quasicategory `Fun(Δ[1], Δ[1])`, the contraction homotopy from `const 0` to `𝟙 Δ[1]` evaluates
to an equivalence at vertex `0`, but evaluates to the non-equivalence `0 → 1` at vertex `1`,
and is therefore not an equivalence in `Fun(Δ[1], Δ[1])`. -/
theorem exists_not_isEquivalence_ihom_stdSimplex_one :
    ∃ (f g : ((ihom (Δ[1] : SSet.{u})).obj Δ[1]) _⦋0⦌)
      (h : ((ihom (Δ[1] : SSet.{u})).obj Δ[1]).Edge f g),
      (h.map (evalAt (stdSimplex.obj₀Equiv.symm 0) Δ[1])).IsEquivalence ∧
        ¬ (h.map (evalAt (stdSimplex.obj₀Equiv.symm 1) Δ[1])).IsEquivalence ∧
        ¬ h.IsEquivalence := by
  let v₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let v₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let H := stdSimplex.contraction.{u} 1
  let h_edge : ((ihom (Δ[1] : SSet.{u})).obj Δ[1]) _⦋1⦌ := (ihomObjEquiv Δ[1] Δ[1]).symm H.h
  have hsrc : ((ihom (Δ[1] : SSet.{u})).obj Δ[1]).δ 1 h_edge =
      (ihomObj₀Equiv Δ[1] Δ[1]).symm (const v₀) := by
    apply yonedaEquiv.symm.injective
    dsimp [h_edge]
    rw [ihomObjEquiv_symm_apply, yonedaEquiv_symm_δ_yonedaEquiv_curry,
      yonedaEquiv_symm_ihomObj₀Equiv_symm]
    apply congrArg curry
    have hι₀ : (Δ[1] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2) = fst Δ[1] Δ[0] ≫ ι₀ := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      rw [whiskerLeft_snd, Category.assoc, ι₀_snd, comp_const]
      have hδ1 : stdSimplex.δ.{u} (1 : Fin 2) = const v₀ :=
        yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)
      rw [hδ1, comp_const]
    rw [hι₀, Category.assoc, H.h₀, comp_const]
  have htgt : ((ihom (Δ[1] : SSet.{u})).obj Δ[1]).δ 0 h_edge =
      (ihomObj₀Equiv Δ[1] Δ[1]).symm (𝟙 Δ[1]) := by
    apply yonedaEquiv.symm.injective
    dsimp [h_edge]
    rw [ihomObjEquiv_symm_apply, yonedaEquiv_symm_δ_yonedaEquiv_curry,
      yonedaEquiv_symm_ihomObj₀Equiv_symm]
    apply congrArg curry
    have hι₁ : (Δ[1] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 2) = fst Δ[1] Δ[0] ≫ ι₁ := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      rw [whiskerLeft_snd, Category.assoc, ι₁_snd, comp_const]
      have hδ0 : stdSimplex.δ.{u} (0 : Fin 2) = const v₁ :=
        yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)
      rw [hδ0, comp_const]
    rw [hι₁, Category.assoc, H.h₁, Category.comp_id]
  let h : ((ihom (Δ[1] : SSet.{u})).obj Δ[1]).Edge
      ((ihomObj₀Equiv Δ[1] Δ[1]).symm (const v₀))
      ((ihomObj₀Equiv Δ[1] Δ[1]).symm (𝟙 Δ[1])) := Edge.mk h_edge hsrc htgt
  have hv₀_const : (const v₀ : (Δ[1] : SSet.{u}) ⟶ Δ[1]).app (op ⦋0⦌) v₀ = v₀ :=
    stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl
  have hv₁_const : (const v₀ : (Δ[1] : SSet.{u}) ⟶ Δ[1]).app (op ⦋0⦌) v₁ = v₀ :=
    stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl
  have hev1_not : ¬ (h.map (evalAt v₁ Δ[1])).IsEquivalence := fun hev1 ↦ by
    let e₁ : (Δ[1] : SSet.{u}).Edge v₀ v₁ :=
      (h.map (evalAt v₁ Δ[1])).ofEq
        ((evalAt_app_zero_ihomObj₀Equiv_symm v₁ (const v₀)).trans hv₁_const)
        (evalAt_app_zero_ihomObj₀Equiv_symm v₁ (𝟙 Δ[1]))
    have he₁ : e₁.IsEquivalence := (Edge.isEquivalence_ofEq_iff _ _).2 hev1
    have hne : Nonempty ((Δ[1] : SSet.{u}).Edge v₁ v₀) := ⟨he₁.invStruct.inv⟩
    rw [stdSimplex.nonempty_edge_iff] at hne
    exact absurd hne (by decide)
  refine ⟨_, _, h, ?_, hev1_not,
    fun hh ↦ hev1_not ((Edge.isEquivalence_ihom_iff h).1 hh v₁)⟩
  let e₀ : (Δ[1] : SSet.{u}).Edge v₀ v₀ :=
    (h.map (evalAt v₀ Δ[1])).ofEq
      ((evalAt_app_zero_ihomObj₀Equiv_symm v₀ (const v₀)).trans hv₀_const)
      (evalAt_app_zero_ihomObj₀Equiv_symm v₀ (𝟙 Δ[1]))
  have he₀_id : e₀ = Edge.id v₀ := Subsingleton.elim _ _
  exact (Edge.isEquivalence_ofEq_iff _ _).1 (he₀_id ▸ Edge.isEquivalence_id v₀)


end Witnesses

end SSet

end
