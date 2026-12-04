module

public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.JoyalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence

import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory

/-!
# Categorical Fibrations that are Weak Equivalences and Characterizations

This module proves Joyal's theorem on trivial fibrations and its main consequences for weak
categorical (Joyal) equivalences:

1. **Kill-Shot Trivial Fibration Theorem**
   (`SSet.rlp_monomorphisms_of_categoricalFibration_of_joyalWeakEquivalence`):
   every categorical fibration `p : E ⟶ B` over a quasicategory `B` that lies in
   `SSet.joyalWeakEquivalences` lies in `(MorphismProperty.monomorphisms SSet.{u}).rlp`.
   The proof strictifies the homotopy inverse to a strict section `s : B ⟶ E`, applies the
   naturality-square interchange `Φ(x, t₁, t₂) = H(H(x, t₁), t₂)` to kill the homotopy projection
   down to `B`, lifts the resulting `HomotopyL` 2-simplex along the inner fibration `(ihom E).map p`
   to obtain a strictly fiberwise equivalence `p ≫ s ≃ 𝟙 E`, and lifts arbitrary boundary squares
   via `SSet.rlp_monomorphisms_isoPullbackEv₀`.
2. **Equivalence with Lurie's Definition**
   (`SSet.joyalWeakEquivalences_iff_isEquivalence_mapHomotopyCategory_pre`):
   a morphism `f : A ⟶ B` is a weak categorical equivalence iff
   `mapHomotopyCategory ((pre f).app Z) : ho(Fun(B, Z)) ⥤ ho(Fun(A, Z))` is an equivalence of
   categories for every quasicategory `Z`.
3. **Characterizations of Joyal Trivial Cofibrations**:
   - `SSet.mono_joyalWeakEquivalences_iff_pre_rlp_monomorphisms`: a monomorphism `i` is in
     `joyalWeakEquivalences` iff `(pre i).app Z ∈ monomorphisms.rlp` for every quasicategory `Z`.
   - `SSet.mono_joyalWeakEquivalences_iff_llp_pre_boundary`: equivalently, `HasLiftingProperty i
     ((pre ∂Δ[n].ι).app Z)` for every `n : ℕ` and every quasicategory `Z`.
4. **Lifting and Monoidal Stability**:
   - `SSet.hasLiftingProperty_of_mono_joyalWeakEquivalence_categoricalFibration`: every Joyal
     trivial cofibration lifts against every categorical fibration over a quasicategory.
   - `SSet.whiskerLeft_mem_joyalWeakEquivalences`: left whiskering `X ◁ -` preserves Joyal
     trivial cofibrations.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite Simplicial HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

universe u

namespace SSet

/-! ### Part 1: Categorical Fibrations that are Weak Equivalences are Trivial Fibrations -/

section CategoricalFibrationWeakEquiv

private noncomputable def isoId (B : SSet.{u}) : B ⟶ (isoSubcomplex B : SSet.{u}) :=
  Subcomplex.lift (MonoidalClosed.curry (snd Δ[1] B)) (by
    dsimp only [isoSubcomplex]; rw [range_le_fullEnhancedSubcategory_iff]
    intro b
    have hconst_edge : yonedaEquiv (const b : (Δ[1] : SSet.{u}) ⟶ B) = B.σ 0 b := by
      have h1 : (const b : (Δ[1] : SSet.{u}) ⟶ B) =
          stdSimplex.σ (0 : Fin 1) ≫ yonedaEquiv.symm b := by
        rw [const_eq_terminal_comp]; congr 1; exact stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [h1, stdSimplex.σ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
    refine (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _) (e' := Edge.id b) ?_).2
      (Edge.isEquivalence_id b)
    change yonedaEquiv (ihomObj₀Equiv Δ[1] B
      ((MonoidalClosed.curry (snd Δ[1] B)).app (op ⦋0⦌) b)) = B.σ 0 b
    rw [← hconst_edge]; congr 1; rw [ihomObj₀Equiv_apply]
    have hc : (const ((MonoidalClosed.curry (snd Δ[1] B)).app (op ⦋0⦌) b) :
          Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj B) =
        const b ≫ MonoidalClosed.curry (snd Δ[1] B) := (const_comp b _).symm
    rw [hc]
    have h1 : lift (𝟙 Δ[1]) (const b ≫ MonoidalClosed.curry (snd Δ[1] B)) =
        lift (𝟙 Δ[1]) (const b) ≫ (Δ[1] ◁ MonoidalClosed.curry (snd Δ[1] B)) := by
      ext : 1 <;> simp
    rw [h1, Category.assoc]
    change lift (𝟙 Δ[1]) (const b) ≫ MonoidalClosed.uncurry (MonoidalClosed.curry (snd Δ[1] B)) =
      const b
    rw [uncurry_curry]; simp)

private lemma isoId_ι (B : SSet.{u}) :
    isoId B ≫ (isoSubcomplex B).ι = MonoidalClosed.curry (snd Δ[1] B) :=
  Subcomplex.lift_ι _ _

private lemma isoId_evalAt (B : SSet.{u}) (v : Δ[1] _⦋0⦌) :
    isoId B ≫ (isoSubcomplex B).ι ≫ evalAt v B = 𝟙 B := by
  rw [← Category.assoc, isoId_ι, curry_evalAt]; simp

private lemma isoId_isoEv₀ (B : SSet.{u}) : isoId B ≫ isoEv₀ B = 𝟙 B :=
  isoId_evalAt B (stdSimplex.obj₀Equiv.symm (0 : Fin 2))

private noncomputable def isoEv₁ (B : SSet.{u}) : (isoSubcomplex B : SSet.{u}) ⟶ B :=
  (isoSubcomplex B).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) B

private lemma isoId_isoEv₁ (B : SSet.{u}) : isoId B ≫ isoEv₁ B = 𝟙 B :=
  isoId_evalAt B (stdSimplex.obj₀Equiv.symm (1 : Fin 2))

private lemma ihom_map_app_ihomObj₀Equiv_symm {K X Y : SSet.{u}} (p : X ⟶ Y) (f : K ⟶ X) :
    ((ihom K).map p).app (op ⦋0⦌) ((ihomObj₀Equiv K X).symm f) =
      (ihomObj₀Equiv K Y).symm (f ≫ p) := by
  apply (ihomObj₀Equiv K Y).injective
  rw [ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private lemma homMk_ofEq_congr {W : SSet.{u}}
    {x y x' y' : W _⦋0⦌} (hx : x = x') (hy : y = y') {a b : W.Edge x y}
    (h : HomotopyCategory.homMk a = HomotopyCategory.homMk b) :
    HomotopyCategory.homMk (a.ofEq hx hy) = HomotopyCategory.homMk (b.ofEq hx hy) := by
  subst hx; subst hy; exact h

private lemma isoSubcomplexMap_isoEv₁ {X Y : SSet.{u}} (p : X ⟶ Y) :
    isoSubcomplexMap p ≫ isoEv₁ Y = isoEv₁ X ≫ p := by
  dsimp only [isoEv₁]
  rw [isoSubcomplexMap_ι_assoc, Category.assoc]
  simp only [evalAt_eq]
  have h1 : (ihom (Δ[1] : SSet.{u})).map p ≫
        lift (const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 _) =
      lift (const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 _) ≫
        (Δ[1] ◁ (ihom (Δ[1] : SSet.{u})).map p) := by
    ext : 1 <;> simp
  rw [Category.assoc, ← Category.assoc ((ihom Δ[1]).map p), h1, Category.assoc]
  exact congrArg (X.isoSubcomplex.ι ≫ lift (const _) (𝟙 _) ≫ ·)
    ((ihom.ev (Δ[1] : SSet.{u})).naturality p)

private noncomputable def edgeToIso {K C : SSet.{u}} [Quasicategory C]
    {f₀ f₁ : ((ihom K).obj C) _⦋0⦌} (e : ((ihom K).obj C).Edge f₀ f₁)
    (he : e.IsEquivalence) : K ⟶ (isoSubcomplex C : SSet.{u}) :=
  Subcomplex.lift
    (MonoidalClosed.curry
      ((β_ Δ[1] K).hom ≫ (K ◁ yonedaEquiv.symm e.edge) ≫ (ihom.ev K).app C))
    ((range_le_fullEnhancedSubcategory_iff _ _).2 fun k ↦ by
      refine (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _) (e' := e.map (evalAt k C)) ?_).2
        ((Edge.isEquivalence_ihom_iff e).1 he k)
      let raw : K ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
        MonoidalClosed.curry
          ((β_ Δ[1] K).hom ≫ (K ◁ yonedaEquiv.symm e.edge) ≫ (ihom.ev K).app C)
      change yonedaEquiv (ihomObj₀Equiv Δ[1] C (raw.app (op ⦋0⦌) k)) =
        (evalAt k C).app (op ⦋1⦌) e.edge
      rw [← Equiv.apply_symm_apply yonedaEquiv e.edge, ← yonedaEquiv_comp, evalAt_eq,
        ← Category.assoc]
      congr 1; rw [ihomObj₀Equiv_apply]
      have htk : (const (raw.app (op ⦋0⦌) k) : Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj C) =
          const k ≫ raw := (const_comp k raw).symm
      rw [htk]
      have hl : lift (𝟙 Δ[1]) (const k ≫ raw) ≫ (ihom.ev Δ[1]).app C =
          lift (𝟙 Δ[1]) (const k) ≫ MonoidalClosed.uncurry raw := by
        rw [show MonoidalClosed.uncurry raw = (Δ[1] ◁ raw) ≫ (ihom.ev Δ[1]).app C from rfl,
          ← Category.assoc]
        exact congrArg (· ≫ (ihom.ev Δ[1]).app C)
          (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
      rw [hl]; dsimp only [raw]; rw [uncurry_curry]
      have hmid : lift (𝟙 Δ[1]) (const k) ≫
          (β_ Δ[1] K).hom ≫ (K ◁ yonedaEquiv.symm e.edge) =
          yonedaEquiv.symm e.edge ≫ lift (const k) (𝟙 ((ihom K).obj C)) := by
        ext : 1 <;> simp
      rw [← Category.assoc, ← Category.assoc,
        Category.assoc (lift (𝟙 Δ[1]) (const k)), hmid])

private lemma edgeToIso_ι {K C : SSet.{u}} [Quasicategory C]
    {f₀ f₁ : ((ihom K).obj C) _⦋0⦌} (e : ((ihom K).obj C).Edge f₀ f₁)
    (he : e.IsEquivalence) :
    edgeToIso e he ≫ (isoSubcomplex C).ι =
      MonoidalClosed.curry
        ((β_ Δ[1] K).hom ≫ (K ◁ yonedaEquiv.symm e.edge) ≫ (ihom.ev K).app C) :=
  Subcomplex.lift_ι _ _

private lemma edgeToIso_ev {K C : SSet.{u}} [Quasicategory C]
    {f₀ f₁ : ((ihom K).obj C) _⦋0⦌} (e : ((ihom K).obj C).Edge f₀ f₁)
    (he : e.IsEquivalence) (j : Fin 2) (v : ((ihom K).obj C) _⦋0⦌)
    (hv : yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm j) ≫ yonedaEquiv.symm e.edge =
      yonedaEquiv.symm v) :
    edgeToIso e he ≫ (isoSubcomplex C).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm j) C =
      ihomObj₀Equiv K C v := by
  rw [← Category.assoc, edgeToIso_ι, curry_evalAt, ihomObj₀Equiv_apply]
  have hmid : lift (const (stdSimplex.obj₀Equiv.symm j)) (𝟙 K) ≫
      (β_ Δ[1] K).hom ≫ (K ◁ yonedaEquiv.symm e.edge) = lift (𝟙 K) (const v) := by
    ext : 1
    · simp
    · simp only [Category.assoc, braiding_hom_snd_assoc, whiskerLeft_snd, lift_fst_assoc,
        lift_snd, const_eq_terminal_comp]
      exact congrArg (stdSimplex.isTerminalObj₀.from K ≫ ·) hv
  calc lift (const (stdSimplex.obj₀Equiv.symm j)) (𝟙 K) ≫
        (β_ Δ[1] K).hom ≫ (K ◁ yonedaEquiv.symm e.edge) ≫ (ihom.ev K).app C
      = (lift (const (stdSimplex.obj₀Equiv.symm j)) (𝟙 K) ≫
          (β_ Δ[1] K).hom ≫ (K ◁ yonedaEquiv.symm e.edge)) ≫ (ihom.ev K).app C := by
        simp only [Category.assoc]
    _ = lift (𝟙 K) (const v) ≫ (ihom.ev K).app C := by rw [hmid]

private lemma edgeToIso_isoEv₀ {K C : SSet.{u}} [Quasicategory C]
    {f₀ f₁ : ((ihom K).obj C) _⦋0⦌} (e : ((ihom K).obj C).Edge f₀ f₁)
    (he : e.IsEquivalence) :
    edgeToIso e he ≫ isoEv₀ C = ihomObj₀Equiv K C f₀ :=
  edgeToIso_ev e he 0 f₀ (by
    have hδ1 : stdSimplex.δ (1 : Fin 2) =
        yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
      apply yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    rw [← hδ1, stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq])

private lemma edgeToIso_isoEv₁ {K C : SSet.{u}} [Quasicategory C]
    {f₀ f₁ : ((ihom K).obj C) _⦋0⦌} (e : ((ihom K).obj C).Edge f₀ f₁)
    (he : e.IsEquivalence) :
    edgeToIso e he ≫ isoEv₁ C = ihomObj₀Equiv K C f₁ :=
  edgeToIso_ev e he 1 f₁ (by
    have hδ0 : stdSimplex.δ (0 : Fin 2) =
        yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
      apply yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    rw [← hδ0, stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq])

/-- **Naturality-square strictification lemma**: if `s ≫ p = 𝟙 B` and `e : p ≫ s ≃ 𝟙 E` is an
equivalence edge in `Fun(E, E)`, then there exists an equivalence edge `e' : p ≫ s ≃ 𝟙 E` whose
projection `e'.map ((ihom E).map p)` equals `Edge.id p` in `ho(Fun(E, B))`. -/
private lemma exists_adjusted_homotopy_over_id {E B : SSet.{u}}
    [Quasicategory E]
    (p : E ⟶ B) (s : B ⟶ E) (hs : s ≫ p = 𝟙 B)
    (e : ((ihom E).obj E).Edge ((ihomObj₀Equiv E E).symm (p ≫ s))
      ((ihomObj₀Equiv E E).symm (𝟙 E))) (he : e.IsEquivalence) :
    ∃ (e' : ((ihom E).obj E).Edge ((ihomObj₀Equiv E E).symm (p ≫ s))
        ((ihomObj₀Equiv E E).symm (𝟙 E))),
      e'.IsEquivalence ∧
      HomotopyCategory.homMk ((e'.map ((ihom E).map p)).ofEq
        (by rw [ihom_map_app_ihomObj₀Equiv_symm, Category.assoc, hs, Category.comp_id])
        (by rw [ihom_map_app_ihomObj₀Equiv_symm, Category.id_comp])) =
        HomotopyCategory.homMk (Edge.id ((ihomObj₀Equiv E B).symm p)) := by
  let H : E ⊗ Δ[1] ⟶ E := MonoidalClosed.uncurry (yonedaEquiv.symm e.edge)
  have hH₀ : lift (𝟙 E) (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ H = p ≫ s := by
    have hδ1 : stdSimplex.δ (1 : Fin 2) =
        yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
      apply yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    have h0 : yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
        yonedaEquiv.symm e.edge = yonedaEquiv.symm ((ihomObj₀Equiv E E).symm (p ≫ s)) := by
      rw [← hδ1, stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq]
    have h1 : lift (𝟙 E) (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
        (E ◁ yonedaEquiv.symm e.edge) =
        lift (𝟙 E) (const ((ihomObj₀Equiv E E).symm (p ≫ s))) := by
      ext : 1
      · simp
      · simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd,
          const_eq_terminal_comp]
        exact congrArg (stdSimplex.isTerminalObj₀.from E ≫ ·) h0
    change lift (𝟙 E) (const _) ≫ (E ◁ yonedaEquiv.symm e.edge) ≫ (ihom.ev E).app E = p ≫ s
    rw [← Category.assoc, h1, ← ihomObj₀Equiv_apply, Equiv.apply_symm_apply]
  have hH₁ : lift (𝟙 E) (const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ H = 𝟙 E := by
    have hδ0 : stdSimplex.δ (0 : Fin 2) =
        yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
      apply yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    have h0 : yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫
        yonedaEquiv.symm e.edge = yonedaEquiv.symm ((ihomObj₀Equiv E E).symm (𝟙 E)) := by
      rw [← hδ0, stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq]
    have h1 : lift (𝟙 E) (const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
        (E ◁ yonedaEquiv.symm e.edge) =
        lift (𝟙 E) (const ((ihomObj₀Equiv E E).symm (𝟙 E))) := by
      ext : 1
      · simp
      · simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd,
          const_eq_terminal_comp]
        exact congrArg (stdSimplex.isTerminalObj₀.from E ≫ ·) h0
    change lift (𝟙 E) (const _) ≫ (E ◁ yonedaEquiv.symm e.edge) ≫ (ihom.ev E).app E = 𝟙 E
    rw [← Category.assoc, h1, ← ihomObj₀Equiv_apply, Equiv.apply_symm_apply]
  let Φ : E ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ E := (α_ E Δ[1] Δ[1]).inv ≫ (H ▷ Δ[1]) ≫ H
  let φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom E).obj E := MonoidalClosed.curry Φ
  let α₁ : (Δ[2] : SSet.{u}) ⟶ Δ[1] :=
    SSet.stdSimplex.map (SimplexCategory.Hom.mk ⟨fun i ↦ if i = 2 then 1 else 0, by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩)
  let α₂ : (Δ[2] : SSet.{u}) ⟶ Δ[1] :=
    SSet.stdSimplex.map (SimplexCategory.Hom.mk ⟨fun i ↦ if i = 0 then 0 else 1, by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩)
  let σU : ((ihom E).obj E) _⦋2⦌ := yonedaEquiv (lift α₁ α₂ ≫ φ)
  let σL : ((ihom E).obj E) _⦋2⦌ := yonedaEquiv (lift α₂ α₁ ≫ φ)
  have hface (ψ : (Δ[2] : SSet.{u}) ⟶ (ihom E).obj E) (j : Fin 3) :
      ((ihom E).obj E).δ j (yonedaEquiv ψ) = yonedaEquiv (stdSimplex.δ j ≫ ψ) := by
    have h := congrArg yonedaEquiv (stdSimplex.δ_comp_yonedaEquiv_symm (yonedaEquiv ψ) j)
    simpa using h.symm
  have hφ_0_id : lift (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1]) ≫ φ =
      yonedaEquiv.symm e.edge ≫ (MonoidalClosed.pre (p ≫ s)).app E := by
    apply MonoidalClosed.uncurry_injective
    rw [uncurry_natural_left, uncurry_pre_app]
    dsimp only [φ, Φ]; rw [uncurry_curry]
    have h1 : (E ◁ lift (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1])) ≫
        (α_ E Δ[1] Δ[1]).inv ≫ (H ▷ Δ[1]) = ((p ≫ s) ▷ Δ[1]) := by
      have h2 : (E ◁ lift (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1])) ≫
          (α_ E Δ[1] Δ[1]).inv =
          (lift (𝟙 E) (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ▷ Δ[1]) := by
        ext : 1
        · ext : 1 <;> simp
        · simp
      rw [← Category.assoc, h2, ← comp_whiskerRight, hH₀]
    rw [← Category.assoc, ← Category.assoc, Category.assoc (E ◁ _), h1]
  have hφ_id_1 : lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ φ =
      yonedaEquiv.symm e.edge := by
    apply MonoidalClosed.uncurry_injective
    rw [uncurry_natural_left]; dsimp only [φ, Φ]; rw [uncurry_curry]
    have h1 : (E ◁ lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))) ≫
        (α_ E Δ[1] Δ[1]).inv ≫ (H ▷ Δ[1]) =
        H ≫ lift (𝟙 E) (const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) := by
      have h2 : (E ◁ lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))) ≫
          (α_ E Δ[1] Δ[1]).inv =
          lift (𝟙 (E ⊗ Δ[1])) (const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) := by
        ext : 1
        · ext : 1 <;> simp
        · simp
      rw [← Category.assoc, h2]; ext : 1 <;> simp [comp_const]
    rw [← Category.assoc, ← Category.assoc, Category.assoc (E ◁ _), h1, Category.assoc, hH₁,
      Category.comp_id]
  have hφ_id_0 : lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ φ =
      yonedaEquiv.symm e.edge ≫ (ihom E).map (p ≫ s) := by
    apply MonoidalClosed.uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_right]; dsimp only [φ, Φ]; rw [uncurry_curry]
    have h1 : (E ◁ lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))) ≫
        (α_ E Δ[1] Δ[1]).inv ≫ (H ▷ Δ[1]) =
        H ≫ lift (𝟙 E) (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := by
      have h2 : (E ◁ lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))) ≫
          (α_ E Δ[1] Δ[1]).inv =
          lift (𝟙 (E ⊗ Δ[1])) (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := by
        ext : 1
        · ext : 1 <;> simp
        · simp
      rw [← Category.assoc, h2]; ext : 1 <;> simp [comp_const]
    rw [← Category.assoc, ← Category.assoc, Category.assoc (E ◁ _), h1, Category.assoc, hH₀]
  have hφ_1_id : lift (const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) ≫ φ =
      yonedaEquiv.symm e.edge := by
    apply MonoidalClosed.uncurry_injective
    rw [uncurry_natural_left]; dsimp only [φ, Φ]; rw [uncurry_curry]
    have h1 : (E ◁ lift (const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1])) ≫
        (α_ E Δ[1] Δ[1]).inv ≫ (H ▷ Δ[1]) = 𝟙 (E ⊗ Δ[1]) := by
      have h2 : (E ◁ lift (const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1])) ≫
          (α_ E Δ[1] Δ[1]).inv =
          (lift (𝟙 E) (const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ▷ Δ[1]) := by
        ext : 1
        · ext : 1 <;> simp
        · simp
      rw [← Category.assoc, h2, ← comp_whiskerRight, hH₁, id_whiskerRight]
    rw [← Category.assoc, ← Category.assoc, Category.assoc (E ◁ _), h1, Category.id_comp]
  -- Extract interchange identity in `ho(Fun(E, E))`
  let vps : ((ihom E).obj E) _⦋0⦌ := (ihomObj₀Equiv E E).symm (p ≫ s)
  let vid : ((ihom E).obj E) _⦋0⦌ := (ihomObj₀Equiv E E).symm (𝟙 E)
  have hvps_pre : ((MonoidalClosed.pre (p ≫ s)).app E).app (op ⦋0⦌) vps = vps := by
    dsimp only [vps]; rw [pre_app_app_ihomObj₀Equiv_symm, Category.assoc, ← Category.assoc s p s,
      hs, Category.id_comp]
  have hvid_pre : ((MonoidalClosed.pre (p ≫ s)).app E).app (op ⦋0⦌) vid = vps := by
    dsimp only [vid, vps]; rw [pre_app_app_ihomObj₀Equiv_symm, Category.comp_id]
  have hvps_map : ((ihom E).map (p ≫ s)).app (op ⦋0⦌) vps = vps := by
    dsimp only [vps]; rw [ihom_map_app_ihomObj₀Equiv_symm, Category.assoc, ← Category.assoc s p s,
      hs, Category.id_comp]
  have hvid_map : ((ihom E).map (p ≫ s)).app (op ⦋0⦌) vid = vps := by
    dsimp only [vid, vps]; rw [ihom_map_app_ihomObj₀Equiv_symm, Category.id_comp]
  let eL : ((ihom E).obj E).Edge vps vps :=
    (e.map ((MonoidalClosed.pre (p ≫ s)).app E)).ofEq hvps_pre hvid_pre
  let eR : ((ihom E).obj E).Edge vps vps :=
    (e.map ((ihom E).map (p ≫ s))).ofEq hvps_map hvid_map
  have h_interchange : HomotopyCategory.homMk eL = HomotopyCategory.homMk eR := by
    obtain ⟨_, _, _, u₀₁, u₁₂, u₀₂, cU, hU⟩ := Edge.CompStruct.exists_of_simplex σU
    obtain ⟨_, _, _, l₀₁, l₁₂, l₀₂, cL, hL⟩ := Edge.CompStruct.exists_of_simplex σL
    have hu₀₁ : u₀₁.edge = eL.edge := by
      have hlift : stdSimplex.δ (2 : Fin 3) ≫ lift α₁ α₂ =
          lift (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1]) := by
        ext : 1 <;> (apply yonedaEquiv.injective; apply stdSimplex.ext; intro j
                     fin_cases j <;> rfl)
      rw [← cU.d₂, hU, hface, ← Category.assoc, hlift, hφ_0_id, yonedaEquiv_comp,
        Equiv.apply_symm_apply]; rfl
    have hu₁₂ : u₁₂.edge = e.edge := by
      have hlift : stdSimplex.δ (0 : Fin 3) ≫ lift α₁ α₂ =
          lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) := by
        ext : 1 <;> (apply yonedaEquiv.injective; apply stdSimplex.ext; intro j
                     fin_cases j <;> rfl)
      rw [← cU.d₀, hU, hface, ← Category.assoc, hlift, hφ_id_1, Equiv.apply_symm_apply]
    have hl₀₁ : l₀₁.edge = eR.edge := by
      have hlift : stdSimplex.δ (2 : Fin 3) ≫ lift α₂ α₁ =
          lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := by
        ext : 1 <;> (apply yonedaEquiv.injective; apply stdSimplex.ext; intro j
                     fin_cases j <;> rfl)
      rw [← cL.d₂, hL, hface, ← Category.assoc, hlift, hφ_id_0, yonedaEquiv_comp,
        Equiv.apply_symm_apply]; rfl
    have hl₁₂ : l₁₂.edge = e.edge := by
      have hlift : stdSimplex.δ (0 : Fin 3) ≫ lift α₂ α₁ =
          lift (const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) := by
        ext : 1 <;> (apply yonedaEquiv.injective; apply stdSimplex.ext; intro j
                     fin_cases j <;> rfl)
      rw [← cL.d₀, hL, hface, ← Category.assoc, hlift, hφ_1_id, Equiv.apply_symm_apply]
    have hdiag : l₀₂.edge = u₀₂.edge := by
      rw [← cL.d₁, ← cU.d₁, hL, hU, hface, hface, ← Category.assoc, ← Category.assoc]
      congr 2
      ext : 1 <;> (apply yonedaEquiv.injective; apply stdSimplex.ext; intro j
                   fin_cases j <;> rfl)
    have hsrc_u₀₂ : ((ihom E).obj E).δ 1 u₀₂.edge = vps := by
      rw [u₀₂.src_eq, ← u₀₁.src_eq, hu₀₁, eL.src_eq]
    have htgt_u₀₂ : ((ihom E).obj E).δ 0 u₀₂.edge = vid := by
      rw [u₀₂.tgt_eq, ← u₁₂.tgt_eq, hu₁₂, e.tgt_eq]
    let d₀₂ : ((ihom E).obj E).Edge vps vid := Edge.mk u₀₂.edge hsrc_u₀₂ htgt_u₀₂
    have cU' : Edge.CompStruct eL e d₀₂ :=
      Edge.CompStruct.mk σU (hU.symm ▸ cU.d₂.trans hu₀₁) (hU.symm ▸ cU.d₀.trans hu₁₂)
        (hU.symm ▸ cU.d₁)
    have cL' : Edge.CompStruct eR e d₀₂ :=
      Edge.CompStruct.mk σL (hL.symm ▸ cL.d₂.trans hl₀₁) (hL.symm ▸ cL.d₀.trans hl₁₂)
        (hL.symm ▸ cL.d₁.trans hdiag)
    have h1 : HomotopyCategory.homMk eL ≫ HomotopyCategory.homMk e = HomotopyCategory.homMk d₀₂ :=
      HomotopyCategory.homMk_comp_homMk cU'
    have h2 : HomotopyCategory.homMk eR ≫ HomotopyCategory.homMk e = HomotopyCategory.homMk d₀₂ :=
      HomotopyCategory.homMk_comp_homMk cL'
    have : IsIso (HomotopyCategory.homMk e) :=
      (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk e).1 he
    exact (cancel_mono (HomotopyCategory.homMk e)).1 (h1.trans h2.symm)
  -- Apply `mapHomotopyCategory ((ihom E).map p)` to `h_interchange`
  let vp : ((ihom E).obj B) _⦋0⦌ := (ihomObj₀Equiv E B).symm p
  let vidB : ((ihom B).obj B) _⦋0⦌ := (ihomObj₀Equiv B B).symm (𝟙 B)
  have hvp_map : ((ihom E).map p).app (op ⦋0⦌) vps = vp := by
    dsimp only [vps, vp]; rw [ihom_map_app_ihomObj₀Equiv_symm, Category.assoc, hs, Category.comp_id]
  have hvid_mapB : ((ihom E).map p).app (op ⦋0⦌) vid = vp := by
    dsimp only [vid, vp]; rw [ihom_map_app_ihomObj₀Equiv_symm, Category.id_comp]
  let θ : ((ihom B).obj B).Edge vidB vidB :=
    (e.map ((MonoidalClosed.pre s).app E ≫ (ihom B).map p)).ofEq
      (by
        change ((ihom B).map p).app (op ⦋0⦌) (((MonoidalClosed.pre s).app E).app (op ⦋0⦌) vps) =
          vidB
        dsimp only [vps, vidB]
        rw [pre_app_app_ihomObj₀Equiv_symm, ihom_map_app_ihomObj₀Equiv_symm,
          ← Category.assoc s p s, hs, Category.id_comp, hs])
      (by
        change ((ihom B).map p).app (op ⦋0⦌) (((MonoidalClosed.pre s).app E).app (op ⦋0⦌) vid) =
          vidB
        dsimp only [vid, vidB]
        rw [pre_app_app_ihomObj₀Equiv_symm, Category.comp_id, ihom_map_app_ihomObj₀Equiv_symm, hs])
  have hθ : θ.IsEquivalence := (Edge.isEquivalence_ofEq_iff _ _).2 (he.map _)
  let θ_inv : ((ihom B).obj B).Edge vidB vidB := hθ.invStruct.inv
  have hθ_inv_eq : θ_inv.IsEquivalence :=
    Edge.InvStruct.isEquivalence ⟨θ, hθ.invStruct.invHomId, hθ.invStruct.homInvId⟩
  have hθ_inv_comp : HomotopyCategory.homMk θ_inv ≫ HomotopyCategory.homMk θ =
      HomotopyCategory.homMk (Edge.id vidB) := by
    rw [HomotopyCategory.homMk_comp_homMk hθ.invStruct.invHomId]
  have h_pre_p_vidB : ((MonoidalClosed.pre p).app B).app (op ⦋0⦌) vidB = vp := by
    dsimp only [vidB, vp]; rw [pre_app_app_ihomObj₀Equiv_symm, Category.comp_id]
  have h_eq_p :
      HomotopyCategory.homMk ((θ.map ((MonoidalClosed.pre p).app B)).ofEq
        h_pre_p_vidB h_pre_p_vidB) =
      HomotopyCategory.homMk ((e.map ((ihom E).map p)).ofEq hvp_map hvid_mapB) := by
    have hmap := congrArg (mapHomotopyCategory ((ihom E).map p)).map h_interchange
    rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at hmap
    have h1 : (eL.map ((ihom E).map p)).edge = (θ.map ((MonoidalClosed.pre p).app B)).edge := by
      change (((MonoidalClosed.pre (p ≫ s)).app E) ≫ ((ihom E).map p)).app (op ⦋1⦌) e.edge =
        (((MonoidalClosed.pre s).app E ≫ (ihom B).map p) ≫
          (MonoidalClosed.pre p).app B).app (op ⦋1⦌) e.edge
      refine congrArg (fun φ : (ihom E).obj E ⟶ (ihom E).obj B ↦ φ.app (op ⦋1⦌) e.edge) ?_
      have hnat : (MonoidalClosed.pre p).app E ≫ (ihom E).map p =
          (ihom B).map p ≫ (MonoidalClosed.pre p).app B :=
        ((MonoidalClosed.pre p).naturality p).symm
      have hpre_comp : (MonoidalClosed.pre (p ≫ s)).app E =
          (MonoidalClosed.pre s).app E ≫ (MonoidalClosed.pre p).app E := by
        apply MonoidalClosed.uncurry_injective
        rw [uncurry_pre_app, ← Category.id_comp ((MonoidalClosed.pre (p ≫ s)).app E),
          ← Category.id_comp ((MonoidalClosed.pre s).app E), uncurry_pre_app, uncurry_pre_app,
          uncurry_id_eq_ev, ← Category.assoc, ← comp_whiskerRight]
      rw [hpre_comp, Category.assoc, hnat, ← Category.assoc]
    have h2 : (eR.map ((ihom E).map p)).edge = (e.map ((ihom E).map p)).edge := by
      change ((ihom E).map (p ≫ s) ≫ (ihom E).map p).app (op ⦋1⦌) e.edge =
        ((ihom E).map p).app (op ⦋1⦌) e.edge
      rw [← Functor.map_comp, Category.assoc, hs, Category.comp_id]
    have hL_eq : (eL.map ((ihom E).map p)).ofEq hvp_map hvp_map =
        (θ.map ((MonoidalClosed.pre p).app B)).ofEq h_pre_p_vidB h_pre_p_vidB := Edge.ext h1
    have hR_eq : (eR.map ((ihom E).map p)).ofEq hvp_map hvp_map =
        (e.map ((ihom E).map p)).ofEq hvp_map hvid_mapB := Edge.ext h2
    rw [← hL_eq, ← hR_eq]
    exact homMk_ofEq_congr hvp_map hvp_map hmap
  let e_corr : ((ihom E).obj E).Edge vps vps :=
    (θ_inv.map ((MonoidalClosed.pre p).app B ≫ (ihom E).map s)).ofEq
      (by
        change ((ihom E).map s).app (op ⦋0⦌) (((MonoidalClosed.pre p).app B).app (op ⦋0⦌) vidB) =
          vps
        rw [h_pre_p_vidB]; dsimp only [vp, vps]; rw [ihom_map_app_ihomObj₀Equiv_symm])
      (by
        change ((ihom E).map s).app (op ⦋0⦌) (((MonoidalClosed.pre p).app B).app (op ⦋0⦌) vidB) =
          vps
        rw [h_pre_p_vidB]; dsimp only [vp, vps]; rw [ihom_map_app_ihomObj₀Equiv_symm])
  have he_corr : e_corr.IsEquivalence := (Edge.isEquivalence_ofEq_iff _ _).2 (hθ_inv_eq.map _)
  let e' : ((ihom E).obj E).Edge vps vid := e_corr.comp e
  refine ⟨e', (Edge.compStruct e_corr e).isEquivalence₀₂ he_corr he, ?_⟩
  have hcomp_p : Edge.CompStruct
      ((θ_inv.map ((MonoidalClosed.pre p).app B)).ofEq h_pre_p_vidB h_pre_p_vidB)
      ((e.map ((ihom E).map p)).ofEq hvp_map hvid_mapB)
      ((e'.map ((ihom E).map p)).ofEq hvp_map hvid_mapB) := by
    have hmap_cs := (Edge.compStruct e_corr e).map ((ihom E).map p)
    have h1 : (e_corr.map ((ihom E).map p)).edge =
        (θ_inv.map ((MonoidalClosed.pre p).app B)).edge := by
      change (((MonoidalClosed.pre p).app B ≫ (ihom E).map s) ≫ (ihom E).map p).app (op ⦋1⦌)
          θ_inv.edge = ((MonoidalClosed.pre p).app B).app (op ⦋1⦌) θ_inv.edge
      rw [Category.assoc, ← Functor.map_comp, hs, CategoryTheory.Functor.map_id, Category.comp_id]
    exact Edge.CompStruct.mk hmap_cs.simplex (hmap_cs.d₂.trans h1) hmap_cs.d₀ hmap_cs.d₁
  rw [← HomotopyCategory.homMk_comp_homMk hcomp_p, ← h_eq_p]
  have h2 := congrArg (mapHomotopyCategory ((MonoidalClosed.pre p).app B)).map hθ_inv_comp
  rw [Functor.map_comp, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk,
    mapHomotopyCategory_map_homMk] at h2
  have hcong2 :
      HomotopyCategory.homMk ((θ_inv.map ((MonoidalClosed.pre p).app B)).ofEq
          h_pre_p_vidB h_pre_p_vidB) ≫
        HomotopyCategory.homMk ((θ.map ((MonoidalClosed.pre p).app B)).ofEq
          h_pre_p_vidB h_pre_p_vidB) =
      HomotopyCategory.homMk (((Edge.id vidB).map ((MonoidalClosed.pre p).app B)).ofEq
          h_pre_p_vidB h_pre_p_vidB) := by
    have hgen {x y : ((ihom E).obj B) _⦋0⦌} (hxy : x = y)
        (a b c : ((ihom E).obj B).Edge x x)
        (hab : HomotopyCategory.homMk a ≫ HomotopyCategory.homMk b = HomotopyCategory.homMk c) :
        HomotopyCategory.homMk (a.ofEq hxy hxy) ≫ HomotopyCategory.homMk (b.ofEq hxy hxy) =
        HomotopyCategory.homMk (c.ofEq hxy hxy) := by subst hxy; exact hab
    exact hgen h_pre_p_vidB _ _ _ h2
  rw [hcong2]
  congr 1; apply Edge.ext
  change ((MonoidalClosed.pre p).app B).app (op ⦋1⦌)
    (((ihom B).obj B).map (SimplexCategory.σ (0 : Fin 1)).op vidB) =
    ((ihom E).obj B).map (SimplexCategory.σ (0 : Fin 1)).op vp
  rw [NatTrans.naturality_apply ((MonoidalClosed.pre p).app B), h_pre_p_vidB]

/-- **Joyal's Theorem on Trivial Fibrations**: every categorical fibration `p : E ⟶ B` between
quasicategories that is a weak categorical equivalence lies in `(monomorphisms SSet).rlp`. -/
theorem rlp_monomorphisms_of_categoricalFibration_of_joyalWeakEquivalence
    {E B : SSet.{u}} [Quasicategory B] (p : E ⟶ B) [CategoricalFibration p]
    (hp : joyalWeakEquivalences p) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp p := by
  have : Quasicategory E := quasicategory_of_innerFibration p
  -- Step 1: Yoneda gives a homotopy inverse `s₀ : B ⟶ E`
  obtain ⟨qs₀, hqs₀⟩ := (hp E).2 (Quotient.mk (joyalHomotopySetoid E E) (𝟙 E))
  obtain ⟨s₀, rfl⟩ := Quotient.exists_rep qs₀
  have hps₀ : AreNaturallyEquivalent (p ≫ s₀) (𝟙 E) := (joyalHomotopy_mk_eq_iff _ _).1 hqs₀
  have hs₀p : AreNaturallyEquivalent (s₀ ≫ p) (𝟙 B) := by
    have h1 : joyalHomotopyPre p B (Quotient.mk (joyalHomotopySetoid B B) (s₀ ≫ p)) =
        joyalHomotopyPre p B (Quotient.mk (joyalHomotopySetoid B B) (𝟙 B)) := by
      simp only [joyalHomotopyPre_mk, joyalHomotopy_mk_eq_iff, ← Category.assoc, Category.comp_id]
      simpa using hps₀.whiskerRight p
    exact (joyalHomotopy_mk_eq_iff _ _).1 ((hp B).1 h1)
  -- Step 2: Upgrade `s₀` to a strict section `s : B ⟶ E` (`s ≫ p = 𝟙 B`)
  obtain ⟨eB, heB⟩ := (areNaturallyEquivalent_iff _ _).1 hs₀p
  let K_B : B ⟶ (isoSubcomplex B : SSet.{u}) := edgeToIso eB heB
  have hK₀ : K_B ≫ isoEv₀ B = s₀ ≫ p := by
    dsimp only [K_B]; rw [edgeToIso_isoEv₀, Equiv.apply_symm_apply]
  have hK₁ : K_B ≫ isoEv₁ B = 𝟙 B := by
    dsimp only [K_B]; rw [edgeToIso_isoEv₁, Equiv.apply_symm_apply]
  let q_pb := pullback.lift (isoEv₀ E) (isoSubcomplexMap p) (isoSubcomplexMap_isoEv₀ p).symm
  have hq_pb : (MorphismProperty.monomorphisms SSet.{u}).rlp q_pb :=
    rlp_monomorphisms_isoPullbackEv₀ p
  have hinit : Mono (initial.to B) := by
    rw [NatTrans.mono_iff_mono_app]; intro d; rw [mono_iff_injective]; intro a
    exact False.elim (((initialIsInitial.to
      ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})).app (op ⦋0⦌)
      ((⊥_ SSet.{u}).map (SimplexCategory.const ⦋0⦌ d.unop 0).op a)).2)
  have : HasLiftingProperty (initial.to B) q_pb := hq_pb _ hinit
  let sq_s : CommSq (initial.to _) (initial.to B) q_pb (pullback.lift s₀ K_B hK₀.symm) :=
    ⟨initialIsInitial.hom_ext _ _⟩
  let L_s : B ⟶ (isoSubcomplex E : SSet.{u}) := sq_s.lift
  let s : B ⟶ E := L_s ≫ isoEv₁ E
  have hs : s ≫ p = 𝟙 B := by
    dsimp only [s]; rw [Category.assoc, ← isoSubcomplexMap_isoEv₁, ← Category.assoc]
    have h2 := congrArg (· ≫ pullback.snd p (isoEv₀ B)) sq_s.fac_right
    simp only [Category.assoc, q_pb, pullback.lift_snd] at h2
    rw [h2, hK₁]
  have hs_eq : AreNaturallyEquivalent s₀ s := by
    have h1 : L_s ≫ isoEv₀ E = s₀ := by
      have h := congrArg (· ≫ pullback.fst p (isoEv₀ B)) sq_s.fac_right
      dsimp only [q_pb] at h; rw [Category.assoc, pullback.lift_fst, pullback.lift_fst] at h
      exact h
    rw [areNaturallyEquivalent_iff]
    let e_hom : Δ[1] ⟶ (ihom B).obj E :=
      MonoidalClosed.curry ((β_ B Δ[1]).hom ≫ MonoidalClosed.uncurry (L_s ≫ (isoSubcomplex E).ι))
    have hsrc_e : ((ihom B).obj E).δ 1 (yonedaEquiv e_hom) = (ihomObj₀Equiv B E).symm s₀ := by
      apply (ihomObj₀Equiv B E).injective; rw [Equiv.apply_symm_apply, ihomObj₀Equiv_apply]
      have hδ1 : stdSimplex.δ (1 : Fin 2) =
          yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
        apply yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
      have h_ev : lift (𝟙 B) (const (((ihom B).obj E).δ 1 (yonedaEquiv e_hom))) ≫
            (ihom.ev B).app E =
          lift (𝟙 B) (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
            MonoidalClosed.uncurry e_hom := by
        have h0 : yonedaEquiv.symm (((ihom B).obj E).δ 1 (yonedaEquiv e_hom)) =
            yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ e_hom := by
          rw [← hδ1, ← stdSimplex.δ_comp_yonedaEquiv_symm (yonedaEquiv e_hom) 1,
            Equiv.symm_apply_apply]
        rw [show MonoidalClosed.uncurry e_hom = (B ◁ e_hom) ≫ (ihom.ev B).app E from rfl,
          ← Category.assoc]
        refine congrArg (· ≫ (ihom.ev B).app E) (CartesianMonoidalCategory.hom_ext _ _
          (by simp)
          (by simp only [Category.assoc, lift_snd, lift_snd_assoc, whiskerLeft_snd,
              const_eq_terminal_comp]; exact congrArg (stdSimplex.isTerminalObj₀.from B ≫ ·) h0))
      rw [h_ev]; dsimp only [e_hom]; rw [uncurry_curry]
      have hbr : lift (𝟙 B) (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ (β_ B Δ[1]).hom =
          lift (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 B) := by ext : 1 <;> simp
      rw [← Category.assoc, hbr]
      have hc : lift (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 B) ≫
          MonoidalClosed.uncurry (L_s ≫ (isoSubcomplex E).ι) = L_s ≫ isoEv₀ E := by
        simpa [isoEv₀_eq] using
          (curry_evalAt (stdSimplex.obj₀Equiv.symm (0 : Fin 2))
            (MonoidalClosed.uncurry (L_s ≫ (isoSubcomplex E).ι))).symm
      rw [hc, h1]
    have htgt_e : ((ihom B).obj E).δ 0 (yonedaEquiv e_hom) = (ihomObj₀Equiv B E).symm s := by
      apply (ihomObj₀Equiv B E).injective; rw [Equiv.apply_symm_apply, ihomObj₀Equiv_apply]
      have hδ0 : stdSimplex.δ (0 : Fin 2) =
          yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
        apply yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
      have h_ev : lift (𝟙 B) (const (((ihom B).obj E).δ 0 (yonedaEquiv e_hom))) ≫
            (ihom.ev B).app E =
          lift (𝟙 B) (const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
            MonoidalClosed.uncurry e_hom := by
        have h0 : yonedaEquiv.symm (((ihom B).obj E).δ 0 (yonedaEquiv e_hom)) =
            yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ e_hom := by
          rw [← hδ0, ← stdSimplex.δ_comp_yonedaEquiv_symm (yonedaEquiv e_hom) 0,
            Equiv.symm_apply_apply]
        rw [show MonoidalClosed.uncurry e_hom = (B ◁ e_hom) ≫ (ihom.ev B).app E from rfl,
          ← Category.assoc]
        refine congrArg (· ≫ (ihom.ev B).app E) (CartesianMonoidalCategory.hom_ext _ _
          (by simp)
          (by simp only [Category.assoc, lift_snd, lift_snd_assoc, whiskerLeft_snd,
              const_eq_terminal_comp]; exact congrArg (stdSimplex.isTerminalObj₀.from B ≫ ·) h0))
      rw [h_ev]; dsimp only [e_hom]; rw [uncurry_curry]
      have hbr : lift (𝟙 B) (const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ (β_ B Δ[1]).hom =
          lift (const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 B) := by ext : 1 <;> simp
      rw [← Category.assoc, hbr]
      have hc : lift (const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 B) ≫
          MonoidalClosed.uncurry (L_s ≫ (isoSubcomplex E).ι) = L_s ≫ isoEv₁ E := by
        simpa [isoEv₁] using
          (curry_evalAt (stdSimplex.obj₀Equiv.symm (1 : Fin 2))
            (MonoidalClosed.uncurry (L_s ≫ (isoSubcomplex E).ι))).symm
      rw [hc]
    let eB_s : ((ihom B).obj E).Edge ((ihomObj₀Equiv B E).symm s₀) ((ihomObj₀Equiv B E).symm s) :=
      Edge.mk (yonedaEquiv e_hom) hsrc_e htgt_e
    refine ⟨eB_s, (Edge.isEquivalence_ihom_iff eB_s).2 fun b ↦ ?_⟩
    refine (Edge.isEquivalence_iff_of_edge_eq (e := eB_s.map (evalAt b E))
      (e' := Edge.mk' (yonedaEquiv (ihomObj₀Equiv Δ[1] E
        ((L_s ≫ (isoSubcomplex E).ι).app (op ⦋0⦌) b)))) ?_).2
      ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (L_s.app (op ⦋0⦌) b).2)
    change (evalAt b E).app (op ⦋1⦌) (yonedaEquiv e_hom) =
      yonedaEquiv (ihomObj₀Equiv Δ[1] E ((L_s ≫ (isoSubcomplex E).ι).app (op ⦋0⦌) b))
    rw [← yonedaEquiv_comp]; congr 1
    rw [evalAt_eq, ← Category.assoc, ihomObj₀Equiv_apply]
    have hlb : (const ((L_s ≫ (isoSubcomplex E).ι).app (op ⦋0⦌) b) :
          Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj E) =
        const b ≫ L_s ≫ (isoSubcomplex E).ι := (const_comp b _).symm
    rw [hlb]
    have h1' : lift (𝟙 Δ[1]) (const b ≫ L_s ≫ (isoSubcomplex E).ι) ≫ (ihom.ev Δ[1]).app E =
        lift (𝟙 Δ[1]) (const b) ≫ MonoidalClosed.uncurry (L_s ≫ (isoSubcomplex E).ι) := by
      rw [show MonoidalClosed.uncurry (L_s ≫ (isoSubcomplex E).ι) =
        (Δ[1] ◁ (L_s ≫ (isoSubcomplex E).ι)) ≫ (ihom.ev Δ[1]).app E from rfl]
      have h1'' : lift (𝟙 Δ[1]) (const b ≫ L_s ≫ (isoSubcomplex E).ι) =
          lift (𝟙 Δ[1]) (const b) ≫ (Δ[1] ◁ (L_s ≫ (isoSubcomplex E).ι)) := by ext : 1 <;> simp
      rw [h1'', Category.assoc]
    have h2' : e_hom ≫ lift (const b) (𝟙 ((ihom B).obj E)) ≫ (ihom.ev B).app E =
        lift (const b) (𝟙 Δ[1]) ≫ MonoidalClosed.uncurry e_hom := by
      rw [show MonoidalClosed.uncurry e_hom = (B ◁ e_hom) ≫ (ihom.ev B).app E from rfl,
        ← Category.assoc]
      have h2'' : e_hom ≫ lift (const b) (𝟙 ((ihom B).obj E)) =
          lift (const b) (𝟙 Δ[1]) ≫ (B ◁ e_hom) := by ext : 1 <;> simp [comp_const]
      rw [← Category.assoc, h2'']
    rw [Category.assoc, h1', h2']; dsimp only [e_hom]; rw [uncurry_curry, ← Category.assoc]
    have h3' : lift (const b) (𝟙 Δ[1]) ≫ (β_ B Δ[1]).hom = lift (𝟙 Δ[1]) (const b) := by
      ext : 1 <;> simp
    rw [h3']
  have hps : AreNaturallyEquivalent (p ≫ s) (𝟙 E) := (hs_eq.symm.whiskerLeft p).trans hps₀
  obtain ⟨e₀, he₀⟩ := (areNaturallyEquivalent_iff _ _).1 hps
  -- Step 3: Strictify `e₀` to `e'` with `homMk (e'.map ((ihom E).map p)) = homMk (Edge.id p)`
  obtain ⟨e', he', he'_hom⟩ := exists_adjusted_homotopy_over_id p s hs e₀ he₀
  -- Step 4: Lift the `HomotopyL` 2-simplex along the inner fibration `(ihom E).map p`
  have hL : Truncated.HomotopicL
      ((e'.map ((ihom E).map p)).ofEq
        (by rw [ihom_map_app_ihomObj₀Equiv_symm, Category.assoc, hs, Category.comp_id])
        (by rw [ihom_map_app_ihomObj₀Equiv_symm, Category.id_comp])).toTruncated
      (Edge.id ((ihomObj₀Equiv E B).symm p)).toTruncated := by
    rw [← Truncated.HomotopyCategory₂.homMk_eq_iff_homotopicL]
    have h := congrArg (Truncated.HomotopyCategory.toHomotopyCategory₂ _).map he'_hom
    rw [show HomotopyCategory.homMk ((e'.map ((ihom E).map p)).ofEq
          (by rw [ihom_map_app_ihomObj₀Equiv_symm, Category.assoc, hs, Category.comp_id])
          (by rw [ihom_map_app_ihomObj₀Equiv_symm, Category.id_comp])) =
        Truncated.HomotopyCategory.homMk ((e'.map ((ihom E).map p)).ofEq
          (by rw [ihom_map_app_ihomObj₀Equiv_symm, Category.assoc, hs, Category.comp_id])
          (by rw [ihom_map_app_ihomObj₀Equiv_symm, Category.id_comp])).toTruncated from rfl,
      show HomotopyCategory.homMk (Edge.id ((ihomObj₀Equiv E B).symm p)) =
        Truncated.HomotopyCategory.homMk (Edge.id ((ihomObj₀Equiv E B).symm p)).toTruncated
        from rfl,
      Truncated.HomotopyCategory.toHomotopyCategory₂_map_homMk,
      Truncated.HomotopyCategory.toHomotopyCategory₂_map_homMk] at h
    exact (cancel_mono (eqToHom _)).1 ((cancel_epi (eqToHom _)).1 h)
  obtain ⟨cB⟩ := hL
  let σB : ((ihom E).obj B) _⦋2⦌ := cB.simplex
  have hσB_d₂ : ((ihom E).obj B).δ 2 σB = ((ihom E).map p).app (op ⦋1⦌) e'.edge := cB.d₂
  have hσB_d₀ : ((ihom E).obj B).δ 0 σB = ((ihom E).obj B).σ 0 ((ihomObj₀Equiv E B).symm p) := cB.d₀
  have hσB_d₁ : ((ihom E).obj B).δ 1 σB = ((ihom E).obj B).σ 0 ((ihomObj₀Equiv E B).symm p) := cB.d₁
  let vidE : ((ihom E).obj E) _⦋0⦌ := (ihomObj₀Equiv E E).symm (𝟙 E)
  let h₂₁_agree : stdSimplex.δ (0 : Fin 2) ≫ yonedaEquiv.symm e'.edge =
      stdSimplex.δ (1 : Fin 2) ≫ yonedaEquiv.symm (Edge.id vidE).edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, e'.tgt_eq,
      (Edge.id vidE).src_eq]
  let t_horn : (Λ[2, 1] : SSet.{u}) ⟶ (ihom E).obj E :=
    horn₂₁.isPushout.desc (yonedaEquiv.symm e'.edge)
      (yonedaEquiv.symm (Edge.id vidE).edge) h₂₁_agree
  have hsq_horn : CommSq t_horn Λ[2, 1].ι ((ihom E).map p) (yonedaEquiv.symm σB) := ⟨by
    refine horn₂₁.isPushout.hom_ext ?_ ?_
    · rw [← Category.assoc, horn₂₁.isPushout.inl_desc, ← Category.assoc horn₂₁.ι₀₁]
      change yonedaEquiv.symm e'.edge ≫ (ihom E).map p = stdSimplex.δ 2 ≫ yonedaEquiv.symm σB
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, hσB_d₂]
      apply yonedaEquiv.injective; rw [yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
    · rw [← Category.assoc, horn₂₁.isPushout.inr_desc, ← Category.assoc horn₂₁.ι₁₂]
      change yonedaEquiv.symm (((ihom E).obj E).σ 0 vidE) ≫
        (ihom E).map p = stdSimplex.δ 0 ≫ yonedaEquiv.symm σB
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, hσB_d₀]
      apply yonedaEquiv.injective; rw [yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      change ((ihom E).map p).app (op ⦋1⦌)
        (((ihom E).obj E).map (SimplexCategory.σ (0 : Fin 1)).op vidE) =
        ((ihom E).obj B).map (SimplexCategory.σ (0 : Fin 1)).op ((ihomObj₀Equiv E B).symm p)
      rw [NatTrans.naturality_apply ((ihom E).map p)]
      dsimp only [vidE]; rw [ihom_map_app_ihomObj₀Equiv_symm, Category.id_comp]⟩
  have : CategoricalFibration ((ihom E).map p) := categoricalFibration_ihom_map E p
  have : HasLiftingProperty Λ[2, 1].ι ((ihom E).map p) :=
    (mem_innerFibrations ((ihom E).map p)) _
      (horn_ι_mem_innerHornInclusions (by decide) (by decide))
  let σE : ((ihom E).obj E) _⦋2⦌ := yonedaEquiv hsq_horn.lift
  have hσE_d₂ : ((ihom E).obj E).δ 2 σE = e'.edge := by
    have h1 := congrArg (horn₂₁.ι₀₁ ≫ ·) hsq_horn.fac_left
    rw [← Category.assoc, horn₂₁.isPushout.inl_desc] at h1
    have h2 := congrArg yonedaEquiv h1
    rw [show horn₂₁.ι₀₁ ≫ Λ[2, 1].ι = stdSimplex.δ 2 from rfl] at h2
    have h3 := congrArg yonedaEquiv (stdSimplex.δ_comp_yonedaEquiv_symm σE 2)
    rw [Equiv.apply_symm_apply] at h3
    dsimp only [σE] at h3 ⊢; rw [Equiv.symm_apply_apply] at h3
    rw [← h3, h2, Equiv.apply_symm_apply]
  have hσE_d₀ : ((ihom E).obj E).δ 0 σE = ((ihom E).obj E).σ 0 vidE := by
    have h1 := congrArg (horn₂₁.ι₁₂ ≫ ·) hsq_horn.fac_left
    rw [← Category.assoc, horn₂₁.isPushout.inr_desc] at h1
    have h2 := congrArg yonedaEquiv h1
    rw [show horn₂₁.ι₁₂ ≫ Λ[2, 1].ι = stdSimplex.δ 0 from rfl] at h2
    have h3 := congrArg yonedaEquiv (stdSimplex.δ_comp_yonedaEquiv_symm σE 0)
    rw [Equiv.apply_symm_apply] at h3
    dsimp only [σE] at h3 ⊢; rw [Equiv.symm_apply_apply] at h3
    rw [← h3, h2, Equiv.apply_symm_apply]; rfl
  have hσE_p : ((ihom E).map p).app (op ⦋2⦌) σE = σB := by
    have h := congrArg yonedaEquiv hsq_horn.fac_right
    rwa [yonedaEquiv_comp, Equiv.apply_symm_apply] at h
  obtain ⟨_, _, _, c₀₁, c₁₂, c₀₂, csE, hcsE⟩ := Edge.CompStruct.exists_of_simplex σE
  have he''_src : ((ihom E).obj E).δ 1 (((ihom E).obj E).δ 1 σE) =
      (ihomObj₀Equiv E E).symm (p ≫ s) := by
    rw [← hcsE, csE.d₁, c₀₂.src_eq, ← c₀₁.src_eq, ← csE.d₂, hcsE, hσE_d₂, e'.src_eq]
  have he''_tgt : ((ihom E).obj E).δ 0 (((ihom E).obj E).δ 1 σE) = vidE := by
    rw [← hcsE, csE.d₁, c₀₂.tgt_eq, ← c₁₂.tgt_eq, ← csE.d₀, hcsE, hσE_d₀]
    exact (Edge.id vidE).tgt_eq
  let e'' : ((ihom E).obj E).Edge ((ihomObj₀Equiv E E).symm (p ≫ s)) vidE :=
    Edge.mk (((ihom E).obj E).δ 1 σE) he''_src he''_tgt
  have he''_eq : e''.IsEquivalence := by
    have hc₀₁ : c₀₁.IsEquivalence :=
      (Edge.isEquivalence_iff_of_edge_eq (e := c₀₁) (e' := e')
        (by rw [← csE.d₂, hcsE, hσE_d₂])).2 he'
    have hc₁₂ : c₁₂.IsEquivalence :=
      (Edge.isEquivalence_iff_of_edge_eq (e := c₁₂) (e' := Edge.id vidE)
        (by rw [← csE.d₀, hcsE, hσE_d₀]; rfl)).2 (Edge.isEquivalence_id vidE)
    exact (Edge.isEquivalence_iff_of_edge_eq (e := e'') (e' := c₀₂)
      (by rw [← csE.d₁, hcsE]; rfl)).2 (csE.isEquivalence₀₂ hc₀₁ hc₁₂)
  have he''_proj : ((ihom E).map p).app (op ⦋1⦌) e''.edge =
      ((ihom E).obj B).σ 0 ((ihomObj₀Equiv E B).symm p) := by
    change ((ihom E).map p).app (op ⦋1⦌)
      (((ihom E).obj E).map (SimplexCategory.δ (1 : Fin 3)).op σE) = _
    rw [NatTrans.naturality_apply ((ihom E).map p), hσE_p]; exact hσB_d₁
  -- Step 5: Fiberwise equivalence `H_fib : E ⟶ isoSubcomplex E` kills every boundary square!
  let H_fib : E ⟶ (isoSubcomplex E : SSet.{u}) := edgeToIso e'' he''_eq
  have hH_fib₀ : H_fib ≫ isoEv₀ E = p ≫ s := by
    dsimp only [H_fib]; rw [edgeToIso_isoEv₀, Equiv.apply_symm_apply]
  have hH_fib₁ : H_fib ≫ isoEv₁ E = 𝟙 E := by
    dsimp only [H_fib]; rw [edgeToIso_isoEv₁, Equiv.apply_symm_apply]
  have hH_fib_p : H_fib ≫ isoSubcomplexMap p = p ≫ isoId B := by
    rw [← cancel_mono (isoSubcomplex B).ι, Category.assoc, isoSubcomplexMap_ι, ← Category.assoc]
    dsimp only [H_fib]
    rw [edgeToIso_ι, Category.assoc, isoId_ι]
    apply MonoidalClosed.uncurry_injective
    rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry, uncurry_curry]
    have he_p : yonedaEquiv.symm e''.edge ≫ (ihom E).map p =
        const ((ihomObj₀Equiv E B).symm p) := by
      have hconst_edge : yonedaEquiv (const ((ihomObj₀Equiv E B).symm p) :
            (Δ[1] : SSet.{u}) ⟶ (ihom E).obj B) =
          ((ihom E).obj B).σ 0 ((ihomObj₀Equiv E B).symm p) := by
        have h1 : (const ((ihomObj₀Equiv E B).symm p) : (Δ[1] : SSet.{u}) ⟶ (ihom E).obj B) =
            stdSimplex.σ (0 : Fin 1) ≫ yonedaEquiv.symm ((ihomObj₀Equiv E B).symm p) := by
          rw [const_eq_terminal_comp]; congr 1; exact stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [h1, stdSimplex.σ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, he''_proj, hconst_edge]
    have hnat : (E ◁ (ihom E).map p) ≫ (ihom.ev E).app B = (ihom.ev E).app E ≫ p :=
      (ihom.ev E).naturality p
    calc ((β_ Δ[1] E).hom ≫ (E ◁ yonedaEquiv.symm e''.edge) ≫ (ihom.ev E).app E) ≫ p
        = (β_ Δ[1] E).hom ≫ (E ◁ (yonedaEquiv.symm e''.edge ≫ (ihom E).map p)) ≫
            (ihom.ev E).app B := by
          simp only [Category.assoc, whiskerLeft_comp, hnat]
      _ = (β_ Δ[1] E).hom ≫ (E ◁ const ((ihomObj₀Equiv E B).symm p)) ≫ (ihom.ev E).app B := by
          rw [he_p]
      _ = snd Δ[1] E ≫ p := by
          have h1 : (β_ Δ[1] E).hom ≫ (E ◁ const ((ihomObj₀Equiv E B).symm p)) =
              snd Δ[1] E ≫ lift (𝟙 E) (const ((ihomObj₀Equiv E B).symm p)) := by
            ext : 1 <;> simp [comp_const]
          rw [← Category.assoc, h1, Category.assoc, ← ihomObj₀Equiv_apply, Equiv.apply_symm_apply]
      _ = (Δ[1] ◁ p) ≫ snd Δ[1] B := by simp
  intro A' B' i hi
  have : HasLiftingProperty i q_pb := hq_pb i hi
  refine ⟨fun {t b} sq ↦ ?_⟩
  let bPB : B' ⟶ pullback p (isoEv₀ B) :=
    pullback.lift (b ≫ s) (b ≫ isoId B) (by rw [Category.assoc, hs, Category.comp_id,
      Category.assoc, isoId_isoEv₀, Category.comp_id])
  have hsq' : CommSq (t ≫ H_fib) i q_pb bPB := ⟨by
    apply pullback.hom_ext
    · dsimp only [q_pb, bPB]
      rw [Category.assoc, Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst,
        hH_fib₀, ← Category.assoc, sq.w, Category.assoc]
    · dsimp only [q_pb, bPB]
      rw [Category.assoc, Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd,
        hH_fib_p, ← Category.assoc, sq.w, Category.assoc]⟩
  refine ⟨⟨{ l := hsq'.lift ≫ isoEv₁ E, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [← Category.assoc, hsq'.fac_left, Category.assoc, hH_fib₁, Category.comp_id]
  · rw [Category.assoc, ← isoSubcomplexMap_isoEv₁, ← Category.assoc]
    have h2 := congrArg (· ≫ pullback.snd p (isoEv₀ B)) hsq'.fac_right
    simp only [Category.assoc, q_pb, bPB, pullback.lift_snd] at h2
    rw [h2, Category.assoc, isoId_isoEv₁, Category.comp_id]

end CategoricalFibrationWeakEquiv

/-! ### Part 2: Characterizations and Lifting Stability of Weak Categorical Equivalences -/

section Characterizations

private noncomputable def transposeHom {A B Z : SSet.{u}} (f : A ⟶ (ihom B).obj Z) :
    B ⟶ (ihom A).obj Z :=
  MonoidalClosed.curry ((β_ A B).hom ≫ MonoidalClosed.uncurry f)

private lemma transposeHom_involutive {A B Z : SSet.{u}} (f : A ⟶ (ihom B).obj Z) :
    transposeHom (transposeHom f) = f := by
  apply MonoidalClosed.uncurry_injective
  dsimp only [transposeHom]; rw [uncurry_curry, uncurry_curry, ← Category.assoc]
  have hbr : (β_ B A).hom ≫ (β_ A B).hom = 𝟙 _ := by ext : 1 <;> simp
  rw [hbr, Category.id_comp]

private lemma transposeHom_codiscreteBool_endpoint {A B Z : SSet.{u}}
    (H : A ⊗ codiscreteBool.{u} ⟶ (ihom B).obj Z) (pt : codiscreteBool.{u} _⦋0⦌)
    (f : A ⟶ (ihom B).obj Z) (hH : lift (𝟙 A) (const pt) ≫ H = f) :
    lift (𝟙 B) (const pt) ≫
      MonoidalClosed.curry ((β_ A (B ⊗ codiscreteBool.{u})).hom ≫
        (α_ B codiscreteBool A).hom ≫ (B ◁ (β_ codiscreteBool A).hom) ≫
        MonoidalClosed.uncurry H) = transposeHom f := by
  apply MonoidalClosed.uncurry_injective
  rw [uncurry_natural_left]; dsimp only [transposeHom]; rw [uncurry_curry, uncurry_curry]
  have h1 : (A ◁ lift (𝟙 B) (const pt)) ≫
      (β_ A (B ⊗ codiscreteBool)).hom ≫ (α_ B codiscreteBool A).hom ≫
      (B ◁ (β_ codiscreteBool A).hom) =
      (β_ A B).hom ≫ (B ◁ lift (𝟙 A) (const pt)) := by
    ext : 1
    · simp
    · ext : 1 <;> simp
  calc (A ◁ lift (𝟙 B) (const pt)) ≫
        (β_ A (B ⊗ codiscreteBool)).hom ≫ (α_ B codiscreteBool A).hom ≫
        (B ◁ (β_ codiscreteBool A).hom) ≫ MonoidalClosed.uncurry H
      = ((A ◁ lift (𝟙 B) (const pt)) ≫
          (β_ A (B ⊗ codiscreteBool)).hom ≫ (α_ B codiscreteBool A).hom ≫
          (B ◁ (β_ codiscreteBool A).hom)) ≫ MonoidalClosed.uncurry H := by
        simp only [Category.assoc]
    _ = ((β_ A B).hom ≫ (B ◁ lift (𝟙 A) (const pt))) ≫ MonoidalClosed.uncurry H := by rw [h1]
    _ = (β_ A B).hom ≫ MonoidalClosed.uncurry f := by
        rw [Category.assoc, ← uncurry_natural_left, hH]

private lemma transposeHom_areNaturallyEquivalent {A B Z : SSet.{u}} [Quasicategory Z]
    {f g : A ⟶ (ihom B).obj Z} (h : AreNaturallyEquivalent f g) :
    AreNaturallyEquivalent (transposeHom f) (transposeHom g) := by
  rw [areNaturallyEquivalent_iff_exists_codiscreteBool_homotopy] at h ⊢
  obtain ⟨H, hH₀, hH₁⟩ := h
  exact ⟨_, transposeHom_codiscreteBool_endpoint H codiscreteBoolPt₀ f hH₀,
    transposeHom_codiscreteBool_endpoint H codiscreteBoolPt₁ g hH₁⟩

private lemma transposeHom_pre {A A' B Z : SSet.{u}} (f : A ⟶ A') (g : A' ⟶ (ihom B).obj Z) :
    transposeHom (f ≫ g) = transposeHom g ≫ (MonoidalClosed.pre f).app Z := by
  apply MonoidalClosed.uncurry_injective
  rw [uncurry_pre_app]; dsimp only [transposeHom]; rw [uncurry_curry, uncurry_curry,
    uncurry_natural_left]
  have hbr : (β_ A B).hom ≫ (B ◁ f) = (f ▷ B) ≫ (β_ A' B).hom := by ext : 1 <;> simp
  rw [← Category.assoc, hbr, Category.assoc]

private lemma transposeHom_comp_pre {A B B' Z : SSet.{u}} (f : B ⟶ B')
    (g : A ⟶ (ihom B').obj Z) :
    transposeHom (g ≫ (MonoidalClosed.pre f).app Z) = f ≫ transposeHom g := by
  have h := transposeHom_pre f (transposeHom g)
  rw [transposeHom_involutive] at h
  have h2 := congrArg transposeHom h
  rw [transposeHom_involutive] at h2
  exact h2.symm

/-- For every weak categorical equivalence `f : A ⟶ B` and every quasicategory `Z`, precomposition
`(pre f).app Z : Fun(B, Z) ⟶ Fun(A, Z)` admits a natural-equivalence inverse. -/
theorem exists_areNaturallyEquivalent_inverse_pre {A B Z : SSet.{u}} [Quasicategory Z]
    {f : A ⟶ B} (hf : joyalWeakEquivalences f) :
    ∃ s : (ihom A).obj Z ⟶ (ihom B).obj Z,
      AreNaturallyEquivalent (s ≫ (MonoidalClosed.pre f).app Z) (𝟙 ((ihom A).obj Z)) ∧
      AreNaturallyEquivalent ((MonoidalClosed.pre f).app Z ≫ s) (𝟙 ((ihom B).obj Z)) := by
  let p := (MonoidalClosed.pre f).app Z
  let evA : A ⟶ (ihom ((ihom A).obj Z)).obj Z := transposeHom (𝟙 ((ihom A).obj Z))
  obtain ⟨qs', hqs'⟩ := (hf ((ihom ((ihom A).obj Z)).obj Z)).2
    (Quotient.mk (joyalHomotopySetoid _ _) evA)
  obtain ⟨s', rfl⟩ := Quotient.exists_rep qs'
  have hs'_eq : AreNaturallyEquivalent (f ≫ s') evA := (joyalHomotopy_mk_eq_iff _ _).1 hqs'
  let s : (ihom A).obj Z ⟶ (ihom B).obj Z := transposeHom s'
  have hsp : AreNaturallyEquivalent (s ≫ p) (𝟙 ((ihom A).obj Z)) := by
    have h1 := transposeHom_areNaturallyEquivalent hs'_eq
    rwa [transposeHom_pre, transposeHom_involutive] at h1
  have hps : AreNaturallyEquivalent (p ≫ s) (𝟙 ((ihom B).obj Z)) := by
    have h1 : AreNaturallyEquivalent ((p ≫ s) ≫ p) (𝟙 ((ihom B).obj Z) ≫ p) := by
      rw [Category.assoc, Category.id_comp]
      simpa using hsp.whiskerLeft p
    have h2 := transposeHom_areNaturallyEquivalent h1
    rw [transposeHom_comp_pre, transposeHom_comp_pre] at h2
    have h3 : AreNaturallyEquivalent (transposeHom (p ≫ s)) (transposeHom (𝟙 ((ihom B).obj Z))) :=
      (joyalHomotopy_mk_eq_iff _ _).1
        ((hf ((ihom ((ihom B).obj Z)).obj Z)).1 ((joyalHomotopy_mk_eq_iff _ _).2 h2))
    have h4 := transposeHom_areNaturallyEquivalent h3
    rwa [transposeHom_involutive, transposeHom_involutive] at h4
  exact ⟨s, hsp, hps⟩

/-- For every weak categorical equivalence `f : A ⟶ B` and every quasicategory `Z`, precomposition
`(pre f).app Z : Fun(B, Z) ⟶ Fun(A, Z)` is a weak categorical equivalence. -/
theorem pre_mem_joyalWeakEquivalences {A B Z : SSet.{u}} [Quasicategory Z]
    {f : A ⟶ B} (hf : joyalWeakEquivalences f) :
    joyalWeakEquivalences ((MonoidalClosed.pre f).app Z) := by
  obtain ⟨s, hsp, hps⟩ := exists_areNaturallyEquivalent_inverse_pre (Z := Z) hf
  obtain ⟨H₁, hH₁₀, hH₁₁⟩ :=
    (areNaturallyEquivalent_iff_exists_codiscreteBool_homotopy _ _).1 hps
  obtain ⟨H₂, hH₂₀, hH₂₁⟩ :=
    (areNaturallyEquivalent_iff_exists_codiscreteBool_homotopy _ _).1 hsp
  exact joyalWeakEquivalences_of_codiscreteBool_homotopyEquiv _ s H₁ hH₁₀ hH₁₁ H₂ hH₂₀ hH₂₁

/-- **Characterization of Joyal Trivial Cofibrations**: a monomorphism `i : A ⟶ B` is a weak
categorical equivalence iff for every quasicategory `Z`, `(pre i).app Z : Fun(B, Z) ⟶ Fun(A, Z)`
is a trivial Kan fibration (`∈ (monomorphisms SSet).rlp`). -/
theorem mono_joyalWeakEquivalences_iff_pre_rlp_monomorphisms {A B : SSet.{u}}
    (i : A ⟶ B) [Mono i] :
    joyalWeakEquivalences i ↔
      ∀ (Z : SSet.{u}) [Quasicategory Z],
        (MorphismProperty.monomorphisms SSet.{u}).rlp ((MonoidalClosed.pre i).app Z) := by
  refine ⟨fun hi Z _ ↦ ?_, joyalWeakEquivalences_of_pre_rlp_monomorphisms i⟩
  have : CategoricalFibration ((MonoidalClosed.pre i).app Z) := categoricalFibration_pre_of_mono i
  exact rlp_monomorphisms_of_categoricalFibration_of_joyalWeakEquivalence
    ((MonoidalClosed.pre i).app Z) (pre_mem_joyalWeakEquivalences hi)

/-- **LLP Characterization of Joyal Trivial Cofibrations**: a monomorphism `i : A ⟶ B` is a weak
categorical equivalence iff `i` has the left lifting property against `(pre ∂Δ[n].ι).app Z` for
every `n : ℕ` and every quasicategory `Z`. -/
theorem mono_joyalWeakEquivalences_iff_llp_pre_boundary {A B : SSet.{u}}
    (i : A ⟶ B) [Mono i] :
    joyalWeakEquivalences i ↔
      ∀ (Z : SSet.{u}) [Quasicategory Z] (n : ℕ),
        HasLiftingProperty i ((MonoidalClosed.pre ∂Δ[n].ι).app Z) := by
  rw [mono_joyalWeakEquivalences_iff_pre_rlp_monomorphisms]
  constructor
  · intro h Z _ n
    have : HasLiftingProperty ∂Δ[n].ι ((MonoidalClosed.pre i).app Z) := h Z ∂Δ[n].ι inferInstance
    refine ⟨fun {t b} sq ↦ ?_⟩
    have hsq' : CommSq (transposeHom b) ∂Δ[n].ι ((MonoidalClosed.pre i).app Z) (transposeHom t) :=
      ⟨by rw [← transposeHom_pre, ← sq.w, transposeHom_comp_pre]⟩
    refine ⟨⟨{ l := transposeHom hsq'.lift, fac_left := ?_, fac_right := ?_ }⟩⟩
    · rw [← transposeHom_comp_pre, hsq'.fac_right, transposeHom_involutive]
    · rw [← transposeHom_pre, hsq'.fac_left, transposeHom_involutive]
  · intro h Z _
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    have : HasLiftingProperty i ((MonoidalClosed.pre ∂Δ[n].ι).app Z) := h Z n
    refine ⟨fun {t b} sq ↦ ?_⟩
    have hsq' : CommSq (transposeHom b) i ((MonoidalClosed.pre ∂Δ[n].ι).app Z) (transposeHom t) :=
      ⟨by rw [← transposeHom_pre, ← sq.w, transposeHom_comp_pre]⟩
    refine ⟨⟨{ l := transposeHom hsq'.lift, fac_left := ?_, fac_right := ?_ }⟩⟩
    · rw [← transposeHom_comp_pre, hsq'.fac_right, transposeHom_involutive]
    · rw [← transposeHom_pre, hsq'.fac_left, transposeHom_involutive]

private lemma ihomObj₀Equiv_unitHomEquiv_curry' {X Y : SSet.{u}} (f : X ⟶ Y) :
    ihomObj₀Equiv X Y (unitHomEquiv _ (MonoidalClosed.curry' f)) = f := by
  rw [ihomObj₀Equiv_apply]
  let φ : 𝟙_ SSet.{u} ⟶ (ihom X).obj Y := MonoidalClosed.curry' f
  have hc : (const (unitHomEquiv _ φ) : X ⟶ (ihom X).obj Y) = toUnit X ≫ φ := by
    apply NatTrans.ext; funext d; ext x
    change ((ihom X).obj Y).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
      (φ.app (op ⦋0⦌) PUnit.unit) = φ.app d PUnit.unit
    rw [← NatTrans.naturality_apply φ]; rfl
  rw [hc]
  have hl : lift (𝟙 X) (toUnit X ≫ φ) = (ρ_ X).inv ≫ (X ◁ φ) := by
    ext : 1
    · simp
    · simp only [Category.assoc, lift_snd, whiskerLeft_snd]
      rw [← Category.assoc, show (ρ_ X).inv ≫ snd X (𝟙_ SSet.{u}) = toUnit X from toUnit_unique _ _]
  rw [hl, Category.assoc]
  change (ρ_ X).inv ≫ MonoidalClosed.uncurry φ = f
  change MonoidalClosed.uncurry' (MonoidalClosed.curry' f) = f
  exact MonoidalClosed.uncurry'_curry' f

private noncomputable def natIsoOfAreNaturallyEquivalent {X Y : SSet.{u}} [Quasicategory Y]
    {f g : X ⟶ Y} (h : AreNaturallyEquivalent f g) :
    mapHomotopyCategory f ≅ mapHomotopyCategory g := by
  have hex : ∃ e : ((ihom X).obj Y).Edge ((ihomObj₀Equiv X Y).symm f) ((ihomObj₀Equiv X Y).symm g),
      e.IsEquivalence := (areNaturallyEquivalent_iff f g).1 h
  let e := Classical.choose hex
  have he : e.IsEquivalence := Classical.choose_spec hex
  let φ₀ : 𝟙_ SSet.{u} ⟶ (ihom X).obj Y := MonoidalClosed.curry' f
  let φ₁ : 𝟙_ SSet.{u} ⟶ (ihom X).obj Y := MonoidalClosed.curry' g
  have hu₀ : (ihomObj₀Equiv X Y).symm f = unitHomEquiv _ φ₀ := by
    apply (ihomObj₀Equiv X Y).injective; rw [Equiv.apply_symm_apply]
    exact (ihomObj₀Equiv_unitHomEquiv_curry' f).symm
  have hu₁ : (ihomObj₀Equiv X Y).symm g = unitHomEquiv _ φ₁ := by
    apply (ihomObj₀Equiv X Y).injective; rw [Equiv.apply_symm_apply]
    exact (ihomObj₀Equiv_unitHomEquiv_curry' g).symm
  have hobj₀ : (ihomHoFunctor X Y).obj (.mk (unitHomEquiv _ φ₀)) = mapHomotopyCategory f := by
    rw [ihomHoFunctor_obj_mk]; dsimp only [φ₀]; rw [MonoidalClosed.uncurry'_curry']
  have hobj₁ : (ihomHoFunctor X Y).obj (.mk (unitHomEquiv _ φ₁)) = mapHomotopyCategory g := by
    rw [ihomHoFunctor_obj_mk]; dsimp only [φ₁]; rw [MonoidalClosed.uncurry'_curry']
  have : IsIso (HomotopyCategory.homMk (e.ofEq hu₀ hu₁)) :=
    (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1
      ((Edge.isEquivalence_ofEq_iff _ _).2 he)
  exact eqToIso hobj₀.symm ≪≫
    (ihomHoFunctor X Y).mapIso (asIso (HomotopyCategory.homMk (e.ofEq hu₀ hu₁))) ≪≫
    eqToIso hobj₁

/-- **Equivalence with Lurie's Definition (HTT Def. 2.2.5.1 / Kerodon Def. 4.5.3.1)**:
a morphism `f : A ⟶ B` is in `joyalWeakEquivalences` iff for every quasicategory `Z`,
`mapHomotopyCategory ((pre f).app Z) : ho(Fun(B, Z)) ⥤ ho(Fun(A, Z))` is an equivalence of
categories. -/
theorem joyalWeakEquivalences_iff_isEquivalence_mapHomotopyCategory_pre {A B : SSet.{u}}
    (f : A ⟶ B) :
    joyalWeakEquivalences f ↔
      ∀ (Z : SSet.{u}) [Quasicategory Z],
        (mapHomotopyCategory ((MonoidalClosed.pre f).app Z)).IsEquivalence := by
  constructor
  · intro hf Z _
    obtain ⟨s, hsp, hps⟩ := exists_areNaturallyEquivalent_inverse_pre (Z := Z) hf
    let p := (MonoidalClosed.pre f).app Z
    have hid (W : SSet.{u}) : mapHomotopyCategory (𝟙 W) = 𝟭 _ :=
      congrArg Cat.Hom.toFunctor (hoFunctor.map_id W)
    have hcomp {W₁ W₂ W₃ : SSet.{u}} (u : W₁ ⟶ W₂) (v : W₂ ⟶ W₃) :
        mapHomotopyCategory (u ≫ v) = mapHomotopyCategory u ⋙ mapHomotopyCategory v :=
      congrArg Cat.Hom.toFunctor (hoFunctor.map_comp u v)
    exact (CategoryTheory.Equivalence.mk (mapHomotopyCategory p) (mapHomotopyCategory s)
      (eqToIso (hid _).symm ≪≫ (natIsoOfAreNaturallyEquivalent hps).symm ≪≫ eqToIso (hcomp p s))
      (eqToIso (hcomp s p).symm ≪≫ natIsoOfAreNaturallyEquivalent hsp ≪≫
        eqToIso (hid _))).isEquivalence_functor
  · intro h Z _
    have : (mapHomotopyCategory ((MonoidalClosed.pre f).app Z)).IsEquivalence := h Z
    let F := mapHomotopyCategory ((MonoidalClosed.pre f).app Z)
    have hiso_iff {W : SSet.{u}} [Quasicategory W] (x y : W _⦋0⦌) :
        Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) ↔
          AreEquivalentVertices W x y := by
      rw [areEquivalentVertices_iff]
      constructor
      · rintro ⟨i⟩
        let i₂ : Truncated.HomotopyCategory₂.mk (X := (truncation 2).obj W) x ≅
            Truncated.HomotopyCategory₂.mk (X := (truncation 2).obj W) y :=
          eqToIso (Truncated.HomotopyCategory.toHomotopyCategory₂_obj_mk
            ((truncation 2).obj W) x).symm ≪≫
          (Truncated.HomotopyCategory.toHomotopyCategory₂ ((truncation 2).obj W)).mapIso i ≪≫
          eqToIso (Truncated.HomotopyCategory.toHomotopyCategory₂_obj_mk
            ((truncation 2).obj W) y)
        obtain ⟨e, he⟩ := Truncated.HomotopyCategory₂.homMk_surjective i₂.hom
        let e' : W.Edge x y := Edge.ofTruncated e
        have he' : e'.IsEquivalence := by
          rw [Edge.isEquivalence_iff_isIso]
          change IsIso (Truncated.HomotopyCategory₂.homMk e)
          rw [he]; infer_instance
        exact ⟨e', he'⟩
      · rintro ⟨e, he⟩
        have : IsIso (HomotopyCategory.homMk e) :=
          (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk e).1 he
        exact ⟨asIso (HomotopyCategory.homMk e)⟩
    constructor
    · intro q₁ q₂ hq
      refine Quotient.inductionOn₂ q₁ q₂ (fun g₁ g₂ hq ↦ ?_) hq
      rw [joyalHomotopy_mk_eq_iff]
      rw [joyalHomotopyPre_mk, joyalHomotopyPre_mk, joyalHomotopy_mk_eq_iff] at hq
      have hF : Nonempty (F.obj (HomotopyCategory.mk ((ihomObj₀Equiv B Z).symm g₁)) ≅
          F.obj (HomotopyCategory.mk ((ihomObj₀Equiv B Z).symm g₂))) := by
        have h1 : F.obj (HomotopyCategory.mk ((ihomObj₀Equiv B Z).symm g₁)) =
            HomotopyCategory.mk ((ihomObj₀Equiv A Z).symm (f ≫ g₁)) :=
          congrArg HomotopyCategory.mk (pre_app_app_ihomObj₀Equiv_symm f g₁)
        have h2 : F.obj (HomotopyCategory.mk ((ihomObj₀Equiv B Z).symm g₂)) =
            HomotopyCategory.mk ((ihomObj₀Equiv A Z).symm (f ≫ g₂)) :=
          congrArg HomotopyCategory.mk (pre_app_app_ihomObj₀Equiv_symm f g₂)
        rw [h1, h2]
        exact (hiso_iff _ _).2 ((areEquivalentVertices_iff _ _ _).2
          ((areNaturallyEquivalent_iff _ _).1 hq))
      obtain ⟨isoF⟩ := hF
      have heqv := (hiso_iff _ _).1 ⟨F.asEquivalence.fullyFaithfulFunctor.preimageIso isoF⟩
      exact (areNaturallyEquivalent_iff _ _).2 ((areEquivalentVertices_iff _ _ _).1 heqv)
    · intro q
      refine Quotient.inductionOn q fun g ↦ ?_
      let x := F.objPreimage (HomotopyCategory.mk ((ihomObj₀Equiv A Z).symm g))
      obtain ⟨v, hv⟩ : ∃ v : ((ihom B).obj Z) _⦋0⦌, HomotopyCategory.mk v = x := ⟨x.as.as, rfl⟩
      refine ⟨Quotient.mk (joyalHomotopySetoid B Z) (ihomObj₀Equiv B Z v), ?_⟩
      rw [joyalHomotopyPre_mk, joyalHomotopy_mk_eq_iff]
      have hiso : HomotopyCategory.mk ((ihomObj₀Equiv A Z).symm (f ≫ ihomObj₀Equiv B Z v)) ≅
          HomotopyCategory.mk ((ihomObj₀Equiv A Z).symm g) := by
        have h1 : F.obj (HomotopyCategory.mk v) =
            HomotopyCategory.mk ((ihomObj₀Equiv A Z).symm (f ≫ ihomObj₀Equiv B Z v)) := by
          change HomotopyCategory.mk (((MonoidalClosed.pre f).app Z).app (op ⦋0⦌) v) = _
          rw [← ihomObj₀Equiv_pre_app, Equiv.symm_apply_apply]
        exact eqToIso h1.symm ≪≫ F.mapIso (eqToIso hv) ≪≫ F.objObjPreimageIso _
      have heqv := (hiso_iff _ _).1 ⟨hiso⟩
      exact (areNaturallyEquivalent_iff _ _).2 ((areEquivalentVertices_iff _ _ _).1 heqv)

/-- Every monomorphism that is a weak categorical equivalence lifts against every categorical
fibration over a quasicategory. -/
theorem hasLiftingProperty_of_mono_joyalWeakEquivalence_categoricalFibration
    {A B X Y : SSet.{u}} [Quasicategory Y]
    (i : A ⟶ B) [Mono i] (hi : joyalWeakEquivalences i)
    (p : X ⟶ Y) [CategoricalFibration p] : HasLiftingProperty i p := by
  have : Quasicategory X := quasicategory_of_innerFibration p
  let sq₁₃ := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p
  have : CategoricalFibration ((MonoidalClosed.pre i).app Y) := categoricalFibration_pre_of_mono i
  have : InnerFibration ((MonoidalClosed.internalHom.map i.op).app Y) :=
    show InnerFibration ((MonoidalClosed.pre i).app Y) from inferInstance
  have : InnerFibration sq₁₃.fst :=
    ⟨innerFibrations.of_isPullback sq₁₃.isPullback.flip (mem_innerFibrations _)⟩
  have : Quasicategory ((MonoidalClosed.internalHom.obj (op A)).obj X) :=
    show Quasicategory ((ihom A).obj X) from inferInstance
  have : Quasicategory sq₁₃.pt := quasicategory_of_innerFibration sq₁₃.fst
  have : CategoricalFibration sq₁₃.π := categoricalFibration_pullbackObjObjπ sq₁₃
  have hpY : (MorphismProperty.monomorphisms SSet.{u}).rlp ((MonoidalClosed.pre i).app Y) :=
    (mono_joyalWeakEquivalences_iff_pre_rlp_monomorphisms i).1 hi Y
  have hpX : (MorphismProperty.monomorphisms SSet.{u}).rlp ((MonoidalClosed.pre i).app X) :=
    (mono_joyalWeakEquivalences_iff_pre_rlp_monomorphisms i).1 hi X
  have hfst_rlp : (MorphismProperty.monomorphisms SSet.{u}).rlp sq₁₃.fst :=
    MorphismProperty.of_isPullback sq₁₃.isPullback.flip hpY
  have hπ_weq : joyalWeakEquivalences sq₁₃.π :=
    joyalWeakEquivalences.of_postcomp sq₁₃.π sq₁₃.fst
      (rlp_monomorphisms_le_joyalWeakEquivalences _ hfst_rlp)
      (by rw [sq₁₃.π_fst]; exact rlp_monomorphisms_le_joyalWeakEquivalences _ hpX)
  have hπ_rlp : (MorphismProperty.monomorphisms SSet.{u}).rlp sq₁₃.π :=
    rlp_monomorphisms_of_categoricalFibration_of_joyalWeakEquivalence sq₁₃.π hπ_weq
  have : HasLiftingProperty ∂Δ[0].ι sq₁₃.π := hπ_rlp ∂Δ[0].ι inferInstance
  have hinit0 : IsInitial (∂Δ[0] : SSet.{u}) :=
    Subcomplex.isInitialBot.ofIso (Subcomplex.eqToIso boundary_zero).symm
  refine ⟨fun {t b} sq ↦ ?_⟩
  let vt : ((ihom A).obj X) _⦋0⦌ := (ihomObj₀Equiv A X).symm t
  let vb : ((ihom B).obj Y) _⦋0⦌ := (ihomObj₀Equiv B Y).symm b
  let ptPB : (Δ[0] : SSet.{u}) ⟶ sq₁₃.pt :=
    sq₁₃.isPullback.lift (yonedaEquiv.symm vt) (yonedaEquiv.symm vb) (by
      apply yonedaEquiv.injective
      change (((ihom A).map p).app (op ⦋0⦌) (yonedaEquiv (yonedaEquiv.symm vt))) =
        (((MonoidalClosed.pre i).app Y).app (op ⦋0⦌) (yonedaEquiv (yonedaEquiv.symm vb)))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      dsimp only [vt, vb]
      rw [ihom_map_app_ihomObj₀Equiv_symm, pre_app_app_ihomObj₀Equiv_symm, sq.w])
  let sq₀ : CommSq (hinit0.to _) ∂Δ[0].ι sq₁₃.π ptPB := ⟨hinit0.hom_ext _ _⟩
  let l0 : ((ihom B).obj X) _⦋0⦌ := yonedaEquiv sq₀.lift
  let l : B ⟶ X := ihomObj₀Equiv B X l0
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · dsimp only [l]; rw [← ihomObj₀Equiv_pre_app]
    have h1 := congrArg (· ≫ sq₁₃.fst) sq₀.fac_right
    rw [Category.assoc, sq₁₃.π_fst, sq₁₃.isPullback.lift_fst] at h1
    have h2 : ((MonoidalClosed.pre i).app X).app (op ⦋0⦌) l0 = vt := by
      have h3 := congrArg yonedaEquiv h1
      change ((MonoidalClosed.pre i).app X).app (op ⦋0⦌) l0 =
        yonedaEquiv (yonedaEquiv.symm vt) at h3
      rwa [Equiv.apply_symm_apply] at h3
    rw [h2]; dsimp only [vt]; rw [Equiv.apply_symm_apply]
  · dsimp only [l]; rw [← ihomObj₀Equiv_ihom_map_app]
    have h1 := congrArg (· ≫ sq₁₃.snd) sq₀.fac_right
    rw [Category.assoc, sq₁₃.π_snd, sq₁₃.isPullback.lift_snd] at h1
    have h2 : ((ihom B).map p).app (op ⦋0⦌) l0 = vb := by
      have h3 := congrArg yonedaEquiv h1
      change ((ihom B).map p).app (op ⦋0⦌) l0 = yonedaEquiv (yonedaEquiv.symm vb) at h3
      rwa [Equiv.apply_symm_apply] at h3
    rw [h2]; dsimp only [vb]; rw [Equiv.apply_symm_apply]

private noncomputable def ihomTensorIso (X Y Z : SSet.{u}) :
    (ihom (X ⊗ Y)).obj Z ≅ (ihom Y).obj ((ihom X).obj Z) where
  hom := MonoidalClosed.curry (MonoidalClosed.curry
    ((α_ X Y _).inv ≫ (ihom.ev (X ⊗ Y)).app Z))
  inv := MonoidalClosed.curry ((α_ X Y _).hom ≫ (X ◁ (ihom.ev Y).app ((ihom X).obj Z)) ≫
    (ihom.ev X).app Z)
  hom_inv_id := by
    apply MonoidalClosed.uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev]
    let f : (ihom (X ⊗ Y)).obj Z ⟶ (ihom Y).obj ((ihom X).obj Z) :=
      MonoidalClosed.curry (MonoidalClosed.curry ((α_ X Y _).inv ≫ (ihom.ev (X ⊗ Y)).app Z))
    have h : ((X ⊗ Y) ◁ f) ≫ (α_ X Y ((ihom Y).obj ((ihom X).obj Z))).hom =
        (α_ X Y ((ihom (X ⊗ Y)).obj Z)).hom ≫ (X ◁ (Y ◁ f)) := by
      ext : 1
      · simp
      · ext : 1 <;> simp
    change ((X ⊗ Y) ◁ f) ≫ (α_ X Y _).hom ≫ (X ◁ (ihom.ev Y).app _) ≫ (ihom.ev X).app Z = _
    rw [← Category.assoc, h, Category.assoc, ← Category.assoc (X ◁ _), ← whiskerLeft_comp]
    change (α_ X Y _).hom ≫ (X ◁ MonoidalClosed.uncurry f) ≫ (ihom.ev X).app Z = _
    dsimp only [f]; rw [uncurry_curry]
    change (α_ X Y _).hom ≫ MonoidalClosed.uncurry (curry _) = _
    rw [uncurry_curry, Iso.hom_inv_id_assoc]
  inv_hom_id := by
    apply MonoidalClosed.uncurry_injective; apply MonoidalClosed.uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry]
    let g : (ihom Y).obj ((ihom X).obj Z) ⟶ (ihom (X ⊗ Y)).obj Z :=
      MonoidalClosed.curry ((α_ X Y _).hom ≫ (X ◁ (ihom.ev Y).app ((ihom X).obj Z)) ≫
        (ihom.ev X).app Z)
    have h : (X ◁ (Y ◁ g)) ≫ (α_ X Y ((ihom (X ⊗ Y)).obj Z)).inv =
        (α_ X Y ((ihom Y).obj ((ihom X).obj Z))).inv ≫ ((X ⊗ Y) ◁ g) := by
      ext : 1
      · ext : 1 <;> simp
      · simp
    change (X ◁ (Y ◁ g)) ≫ (α_ X Y _).inv ≫ (ihom.ev (X ⊗ Y)).app Z =
      (X ◁ (ihom.ev Y).app ((ihom X).obj Z)) ≫ (ihom.ev X).app Z
    rw [← Category.assoc, h, Category.assoc]
    change (α_ X Y _).inv ≫ MonoidalClosed.uncurry g = _
    dsimp only [g]; rw [uncurry_curry, Iso.inv_hom_id_assoc]

/-- Left whiskering `X ◁ -` preserves Joyal trivial cofibrations. -/
theorem whiskerLeft_mem_joyalWeakEquivalences (X : SSet.{u}) {A B : SSet.{u}}
    (i : A ⟶ B) [Mono i] (hi : joyalWeakEquivalences i) :
    joyalWeakEquivalences (X ◁ i) := by
  have : Mono (X ◁ i) := mono_whiskerLeft_sset X i
  rw [mono_joyalWeakEquivalences_iff_pre_rlp_monomorphisms]
  intro Z _
  have h1 : (MorphismProperty.monomorphisms SSet.{u}).rlp
      ((MonoidalClosed.pre i).app ((ihom X).obj Z)) :=
    (mono_joyalWeakEquivalences_iff_pre_rlp_monomorphisms i).1 hi ((ihom X).obj Z)
  have hsq : (ihomTensorIso X B Z).hom ≫ (MonoidalClosed.pre i).app ((ihom X).obj Z) =
      (MonoidalClosed.pre (X ◁ i)).app Z ≫ (ihomTensorIso X A Z).hom := by
    apply MonoidalClosed.uncurry_injective; apply MonoidalClosed.uncurry_injective
    rw [uncurry_pre_app, uncurry_natural_left, uncurry_natural_left, uncurry_natural_left]
    dsimp only [ihomTensorIso]; rw [uncurry_curry, uncurry_curry, uncurry_curry, uncurry_curry]
    have h1' : (X ◁ (i ▷ (ihom (X ⊗ B)).obj Z)) ≫ (α_ X B _).inv =
        (α_ X A _).inv ≫ ((X ◁ i) ▷ (ihom (X ⊗ B)).obj Z) := by
      ext : 1
      · ext : 1 <;> simp
      · simp
    have h2' : (X ◁ (A ◁ (MonoidalClosed.pre (X ◁ i)).app Z)) ≫ (α_ X A _).inv =
        (α_ X A _).inv ≫ ((X ⊗ A) ◁ (MonoidalClosed.pre (X ◁ i)).app Z) := by
      ext : 1
      · ext : 1 <;> simp
      · simp
    have hpre : ((X ◁ i) ▷ (ihom (X ⊗ B)).obj Z) ≫ (ihom.ev (X ⊗ B)).app Z =
        ((X ⊗ A) ◁ (MonoidalClosed.pre (X ◁ i)).app Z) ≫ (ihom.ev (X ⊗ A)).app Z := by
      have h := uncurry_pre_app (X ◁ i) (𝟙 ((ihom (X ⊗ B)).obj Z))
      rw [Category.id_comp, uncurry_id_eq_ev] at h
      exact h.symm
    rw [← Category.assoc, h1', Category.assoc, hpre, ← Category.assoc, ← h2', Category.assoc]
  have hArrow : CategoryTheory.Arrow.mk ((MonoidalClosed.pre (X ◁ i)).app Z) ≅
      CategoryTheory.Arrow.mk ((MonoidalClosed.pre i).app ((ihom X).obj Z)) :=
    CategoryTheory.Arrow.isoMk (ihomTensorIso X B Z) (ihomTensorIso X A Z) hsq
  exact ((MorphismProperty.monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff hArrow).2 h1

end Characterizations

end SSet
