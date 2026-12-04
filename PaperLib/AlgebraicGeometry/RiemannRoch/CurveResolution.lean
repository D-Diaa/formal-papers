module

public import PaperLib.AlgebraicGeometry.Stability.CurveVectorBundle
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Classification
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.LineBundle

import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.AlgebraicGeometry.Modules.Localization
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FinitePresentation
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Divisor-sheaf resolutions and rank-`r` embeddings on regular proper curves

On a regular proper integral curve `C` over a field `K`, choosing a transcendental rational
function `x ∈ K(C)` realizes `C` as a two-chart model over affine opens `U, V`. Using the pole
and zero divisors of `x`, sections over `U` or `V` extend to morphisms from `𝒪_C(-n • D_∞)`,
yielding epimorphisms, two-term presentations, and rank-`r` embeddings from iterated biproducts
`iterBiprod m 𝒪_C(D)`.

## Main declarations

- `TauCeti.AlgebraicGeometry.iterBiprod`, `TauCeti.AlgebraicGeometry.iterBiprodSuccIso`,
  `TauCeti.AlgebraicGeometry.isZero_fixedRank_free_zero`,
  `TauCeti.AlgebraicGeometry.subsingleton_sections_iterBiprod_zero`: recursive `r`-fold biproduct
  of an invertible sheaf and its rank-zero properties.
- `TauCeti.AlgebraicGeometry.exists_epi_iterBiprod`,
  `TauCeti.AlgebraicGeometry.exists_two_term_presentation_iterBiprod`,
  `TauCeti.AlgebraicGeometry.exists_mono_iterBiprod_of_fixedRank`: divisor-sheaf surjections,
  two-term presentations, and rank-`r` embeddings on regular proper integral curves.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace Order
open TauCeti.AlgebraicGeometry.SchemeWeilDivisor

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

/-! ### Section 1: Iterated binary biproduct of an invertible sheaf -/

/-- Recursive `r`-fold binary biproduct `L ⊞ ⋯ ⊞ L` of an invertible sheaf `L` as a
constant-rank `r` finite locally free sheaf. -/
def iterBiprod {X : Scheme.{u}} :
    (r : ℕ) → InvertibleSheaf X → FiniteLocallyFreeSheaf.FixedRank X r
  | 0, _ => FiniteLocallyFreeSheaf.FixedRank.free X 0
  | n + 1, L =>
      FiniteLocallyFreeSheaf.FixedRank.biprod (iterBiprod n L)
        ((InvertibleSheaf.toFixedRankOne X).obj L)

/-- The `0`-fold iterated biproduct of an invertible sheaf is the rank-zero free bundle. -/
@[simp, grind =]
lemma iterBiprod_zero {X : Scheme.{u}} (L : InvertibleSheaf X) :
    iterBiprod 0 L = FiniteLocallyFreeSheaf.FixedRank.free X 0 := rfl

/-- The `(n + 1)`-fold iterated biproduct splits off one copy of `L` on the right. -/
@[simp, grind =]
lemma iterBiprod_succ {X : Scheme.{u}} (n : ℕ) (L : InvertibleSheaf X) :
    iterBiprod (n + 1) L =
      FiniteLocallyFreeSheaf.FixedRank.biprod (iterBiprod n L)
        ((InvertibleSheaf.toFixedRankOne X).obj L) := rfl

/-- Canonical iso `(iterBiprod (n + 1) L).obj.obj ≅ (iterBiprod n L).obj.obj ⊞ L.obj`. -/
def iterBiprodSuccIso {X : Scheme.{u}} (n : ℕ) (L : InvertibleSheaf X) :
    (iterBiprod (n + 1) L).obj.obj ≅ (iterBiprod n L).obj.obj ⊞ L.obj :=
  FiniteLocallyFreeSheaf.FixedRank.biprodObjIso (iterBiprod n L)
      ((InvertibleSheaf.toFixedRankOne X).obj L) ≪≫
    biprod.mapIso (Iso.refl _) (eqToIso (by simp))

/-- The rank-zero free bundle `FixedRank.free X 0` has a zero underlying `𝒪_X`-module. -/
lemma isZero_fixedRank_free_zero (X : Scheme.{u}) :
    IsZero (FiniteLocallyFreeSheaf.FixedRank.free X 0).obj.obj := by
  rw [FiniteLocallyFreeSheaf.FixedRank.free_obj, FiniteLocallyFreeSheaf.free_obj]
  exact (IsInitial.ofUniqueHom (fun M ↦ M.freeHomEquiv.symm fun i ↦ Fin.elim0 i.down)
    (fun M f ↦ by apply M.freeHomEquiv.injective; ext i; exact Fin.elim0 i.down)).isZero

/-- For any open `W`, sections of `iterBiprod 0 L` over `W` form a subsingleton. -/
lemma subsingleton_sections_iterBiprod_zero {X : Scheme.{u}} (L : InvertibleSheaf X)
    (W : X.Opens) : Subsingleton Γ((iterBiprod 0 L).obj.obj, W) := by
  refine Subsingleton.intro fun a b ↦ ?_
  let M : X.Modules := (iterBiprod 0 L).obj.obj
  have h1 : (𝟙 M : M ⟶ M) = 𝟙 M + 𝟙 M := (isZero_fixedRank_free_zero X).eq_of_src _ _
  have h0 (s : Γ(M, W)) : s = 0 := by
    have hs := congrArg (fun φ : M ⟶ M ↦ φ.app W s) h1
    simp only [Scheme.Modules.Hom.add_app, Scheme.Modules.Hom.id_app,
      AddCommGrpCat.hom_add, AddCommGrpCat.hom_id, AddMonoidHom.add_apply,
      AddMonoidHom.id_apply] at hs
    exact add_left_cancel (a := s) (by rw [← hs, add_zero])
  exact (h0 a).trans (h0 b).symm

private def biprodSectionsEquiv {X : Scheme.{u}} (A B : X.Modules) (W : X.Opens) :
    Γ(A ⊞ B, W) ≃ₗ[Γ(X, W)] Γ(A, W) × Γ(B, W) where
  toFun s := ((biprod.fst : A ⊞ B ⟶ A).app W s, (biprod.snd : A ⊞ B ⟶ B).app W s)
  invFun p := (biprod.inl : A ⟶ A ⊞ B).app W p.1 + (biprod.inr : B ⟶ A ⊞ B).app W p.2
  map_add' s t := by ext <;> simp
  map_smul' c s := by
    ext
    · exact Scheme.Modules.Hom.app_smul (biprod.fst : A ⊞ B ⟶ A) c s
    · exact Scheme.Modules.Hom.app_smul (biprod.snd : A ⊞ B ⟶ B) c s
  left_inv s := by
    have htot := congrArg (fun φ : A ⊞ B ⟶ A ⊞ B ↦ φ.app W s)
      (biprod.total (X := A) (Y := B))
    rw [show (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr : A ⊞ B ⟶ A ⊞ B).app W s =
        (biprod.fst ≫ biprod.inl : A ⊞ B ⟶ A ⊞ B).app W s +
          (biprod.snd ≫ biprod.inr : A ⊞ B ⟶ A ⊞ B).app W s from rfl,
      Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at htot
    exact htot
  right_inv p := by
    rcases p with ⟨a, b⟩
    ext
    · have h1 := congrArg (fun φ : A ⟶ A ↦ φ.app W a) (biprod.inl_fst (X := A) (Y := B))
      have h2 := congrArg (fun φ : B ⟶ A ↦ φ.app W b) (biprod.inr_fst (X := A) (Y := B))
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at h1
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h2
      change (biprod.fst : A ⊞ B ⟶ A).app W (_ + _) = a
      rw [map_add, h1, h2]; exact add_zero a
    · have h1 := congrArg (fun φ : A ⟶ B ↦ φ.app W a) (biprod.inl_snd (X := A) (Y := B))
      have h2 := congrArg (fun φ : B ⟶ B ↦ φ.app W b) (biprod.inr_snd (X := A) (Y := B))
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h1
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at h2
      change (biprod.snd : A ⊞ B ⟶ B).app W (_ + _) = b
      rw [map_add, h1, h2]; exact zero_add b

/-- Sections of `iterBiprod r L` over any open `W` identify with `Fin r → Γ(L.obj, W)`. -/
private def iterBiprodSectionsEquiv {X : Scheme.{u}} :
    (r : ℕ) → (L : InvertibleSheaf X) → (W : X.Opens) →
      Γ((iterBiprod r L).obj.obj, W) ≃ₗ[Γ(X, W)] (Fin r → Γ(L.obj, W))
  | 0, L, W =>
    have _ : Subsingleton Γ((iterBiprod 0 L).obj.obj, W) :=
      subsingleton_sections_iterBiprod_zero L W
    { toFun := fun _ ↦ Fin.elim0
      invFun := fun _ ↦ 0
      map_add' := fun _ _ ↦ by ext i; exact Fin.elim0 i
      map_smul' := fun _ _ ↦ by ext i; exact Fin.elim0 i
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ by ext i; exact Fin.elim0 i }
  | n + 1, L, W =>
    let e := iterBiprodSuccIso n L
    let ih := iterBiprodSectionsEquiv n L W
    let bp := biprodSectionsEquiv (iterBiprod n L).obj.obj L.obj W
    have hhi (x : Γ((iterBiprod (n + 1) L).obj.obj, W)) : e.inv.app W (e.hom.app W x) = x := by
      have h := congrArg (fun φ ↦ φ.app W x) e.hom_inv_id
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Scheme.Modules.Hom.id_app,
        ConcreteCategory.id_apply] at h
      exact h
    have hih (x : Γ((iterBiprod n L).obj.obj ⊞ L.obj, W)) : e.hom.app W (e.inv.app W x) = x := by
      have h := congrArg (fun φ ↦ φ.app W x) e.inv_hom_id
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Scheme.Modules.Hom.id_app,
        ConcreteCategory.id_apply] at h
      exact h
    { toFun := fun s ↦ Fin.snoc (ih (bp (e.hom.app W s)).1) (bp (e.hom.app W s)).2
      invFun := fun f ↦ e.inv.app W (bp.symm (ih.symm (fun i ↦ f i.castSucc), f (Fin.last n)))
      map_add' := fun s t ↦ by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [Fin.snoc_last, Pi.add_apply]; rw [map_add, map_add]; rfl
        · simp only [Fin.snoc_castSucc, Pi.add_apply]
          rw [map_add, map_add, Prod.fst_add, map_add]; rfl
      map_smul' := fun c s ↦ by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [Fin.snoc_last, Pi.smul_apply, RingHom.id_apply]
          rw [Scheme.Modules.Hom.app_smul, map_smul]; rfl
        · simp only [Fin.snoc_castSucc, Pi.smul_apply, RingHom.id_apply]
          rw [Scheme.Modules.Hom.app_smul, map_smul]
          change ih (c • (bp (e.hom.app W s)).1) j = _; rw [map_smul]; rfl
      left_inv := fun s ↦ by
        simp only [Fin.snoc_castSucc, Fin.snoc_last, LinearEquiv.symm_apply_apply, Prod.mk.eta]
        exact hhi s
      right_inv := fun f ↦ by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [Fin.snoc_last]; rw [hih, LinearEquiv.apply_symm_apply]
        · simp only [Fin.snoc_castSucc]
          rw [hih, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] }

private lemma iterBiprodSectionsEquiv_succ_last {X : Scheme.{u}} (n : ℕ)
    (L : InvertibleSheaf X) (W : X.Opens) (s : Γ((iterBiprod (n + 1) L).obj.obj, W)) :
    iterBiprodSectionsEquiv (n + 1) L W s (Fin.last n) =
      (biprod.snd : (iterBiprod n L).obj.obj ⊞ L.obj ⟶ L.obj).app W
        ((iterBiprodSuccIso n L).hom.app W s) := by
  simp only [iterBiprodSectionsEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    biprodSectionsEquiv, Fin.snoc_last]

private lemma iterBiprodSectionsEquiv_succ_castSucc {X : Scheme.{u}} (n : ℕ)
    (L : InvertibleSheaf X) (W : X.Opens) (s : Γ((iterBiprod (n + 1) L).obj.obj, W))
    (j : Fin n) :
    iterBiprodSectionsEquiv (n + 1) L W s j.castSucc =
      iterBiprodSectionsEquiv n L W
        ((biprod.fst : (iterBiprod n L).obj.obj ⊞ L.obj ⟶ (iterBiprod n L).obj.obj).app W
          ((iterBiprodSuccIso n L).hom.app W s)) j := by
  simp only [iterBiprodSectionsEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    biprodSectionsEquiv, Fin.snoc_castSucc]

private lemma iterBiprodSectionsEquiv_res {X : Scheme.{u}} (r : ℕ) (L : InvertibleSheaf X)
    {W₁ W₂ : X.Opens} (h : W₁ ≤ W₂) (s : Γ((iterBiprod r L).obj.obj, W₂)) (i : Fin r) :
    iterBiprodSectionsEquiv r L W₁ ((iterBiprod r L).obj.obj.presheaf.map (homOfLE h).op s) i =
      L.obj.presheaf.map (homOfLE h).op (iterBiprodSectionsEquiv r L W₂ s i) := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [iterBiprodSectionsEquiv_succ_last, iterBiprodSectionsEquiv_succ_last]
      exact ((iterBiprodSuccIso n L).hom ≫ biprod.snd).mapPresheaf.naturality_apply
        (homOfLE h).op s
    · rw [iterBiprodSectionsEquiv_succ_castSucc, iterBiprodSectionsEquiv_succ_castSucc, ← ih]
      exact congrArg (fun z ↦ iterBiprodSectionsEquiv n L W₁ z j)
        (((iterBiprodSuccIso n L).hom ≫ biprod.fst).mapPresheaf.naturality_apply
          (homOfLE h).op s)

private def iterBiprodHom {X : Scheme.{u}} {L : InvertibleSheaf X} {M : X.Modules} :
    {r : ℕ} → (Fin r → (L.obj ⟶ M)) → ((iterBiprod r L).obj.obj ⟶ M)
  | 0, _ => 0
  | n + 1, ψ => (iterBiprodSuccIso n L).hom ≫
      biprod.desc (iterBiprodHom (fun i : Fin n ↦ ψ i.castSucc)) (ψ (Fin.last n))

/-- Evaluation of `iterBiprodHom ψ` on sections over an open `W`. -/
private lemma iterBiprodHom_app {X : Scheme.{u}} {L : InvertibleSheaf X} {M : X.Modules}
    {r : ℕ} (ψ : Fin r → (L.obj ⟶ M)) (W : X.Opens) (s : Γ((iterBiprod r L).obj.obj, W)) :
    (iterBiprodHom ψ).app W s =
      ∑ i : Fin r, (ψ i).app W (iterBiprodSectionsEquiv r L W s i) := by
  induction r with
  | zero => simp only [iterBiprodHom, Finset.univ_eq_empty, Finset.sum_empty]; rfl
  | succ n ih =>
    let e := iterBiprodSuccIso n L
    let t : Γ((iterBiprod n L).obj.obj ⊞ L.obj, W) := e.hom.app W s
    have hsplit : t = (biprod.inl : (iterBiprod n L).obj.obj ⟶ _).app W
          ((biprod.fst : _ ⟶ (iterBiprod n L).obj.obj).app W t) +
        (biprod.inr : L.obj ⟶ _).app W ((biprod.snd : _ ⟶ L.obj).app W t) :=
      ((biprodSectionsEquiv (iterBiprod n L).obj.obj L.obj W).left_inv t).symm
    change (biprod.desc (iterBiprodHom (fun i : Fin n ↦ ψ i.castSucc))
      (ψ (Fin.last n))).app W t = _
    rw [hsplit, map_add]
    have h1 := congrArg (fun φ : (iterBiprod n L).obj.obj ⟶ M ↦
        φ.app W ((biprod.fst : _ ⟶ (iterBiprod n L).obj.obj).app W t))
      (biprod.inl_desc (iterBiprodHom (fun i : Fin n ↦ ψ i.castSucc)) (ψ (Fin.last n)))
    have h2 := congrArg (fun φ : L.obj ⟶ M ↦ φ.app W ((biprod.snd : _ ⟶ L.obj).app W t))
      (biprod.inr_desc (iterBiprodHom (fun i : Fin n ↦ ψ i.castSucc)) (ψ (Fin.last n)))
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h1 h2
    rw [h1, h2, ih, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [iterBiprodSectionsEquiv_succ_castSucc]
    · rw [iterBiprodSectionsEquiv_succ_last]

/-- If `L` has injective restriction maps along `W₁ ≤ W₂`, so does `iterBiprod r L`. -/
private lemma iterBiprod_map_injective {X : Scheme.{u}} (r : ℕ) (L : InvertibleSheaf X)
    {W₁ W₂ : X.Opens} (h : W₁ ≤ W₂)
    (hinj : Function.Injective (L.obj.presheaf.map (homOfLE h).op)) :
    Function.Injective ((iterBiprod r L).obj.obj.presheaf.map (homOfLE h).op) := by
  intro s₁ s₂ hEq
  apply (iterBiprodSectionsEquiv r L W₂).injective
  ext i
  apply hinj
  rw [← iterBiprodSectionsEquiv_res r L h s₁ i, ← iterBiprodSectionsEquiv_res r L h s₂ i,
    hEq]

/-! ### Section 2: Gluing sections over a two-open cover -/

private lemma existsUnique_gluing_two {X : Scheme.{u}} (M : X.Modules) {U V W : X.Opens}
    (hW : W ≤ U ⊔ V) (sU : Γ(M, W ⊓ U)) (sV : Γ(M, W ⊓ V))
    (h : M.presheaf.map
          (homOfLE (inf_le_inf_left W inf_le_left : W ⊓ (U ⊓ V) ≤ W ⊓ U)).op sU =
        M.presheaf.map
          (homOfLE (inf_le_inf_left W inf_le_right : W ⊓ (U ⊓ V) ≤ W ⊓ V)).op sV) :
    ∃! s : Γ(M, W),
      M.presheaf.map (homOfLE inf_le_left).op s = sU ∧
      M.presheaf.map (homOfLE inf_le_left).op s = sV := by
  let F : TopCat.Sheaf AddCommGrpCat X := ⟨M.presheaf, M.isSheaf⟩
  let O : Bool → X.Opens := fun b ↦ if b then W ⊓ U else W ⊓ V
  have hO : ∀ b, O b ≤ W := fun b ↦ by cases b <;> exact inf_le_left
  have hcov : W ≤ ⨆ b, O b := by
    rw [iSup_bool_eq]; simpa [O, inf_sup_left] using le_inf le_rfl hW
  let a : ∀ b, F.obj.obj (op (O b)) := fun b ↦ match b with | false => sV | true => sU
  have hc : TopCat.Presheaf.IsCompatible F.obj O a := by
    intro i j
    cases i <;> cases j
    · rfl
    · have hle : (W ⊓ V) ⊓ (W ⊓ U) ≤ W ⊓ (U ⊓ V) :=
        le_inf (inf_le_left.trans inf_le_left)
          (le_inf (inf_le_right.trans inf_le_right) (inf_le_left.trans inf_le_right))
      have h' := congrArg (M.presheaf.map (homOfLE hle).op) h.symm
      change M.presheaf.map (Opens.infLELeft (W ⊓ V) (W ⊓ U)).op sV =
        M.presheaf.map (Opens.infLERight (W ⊓ V) (W ⊓ U)).op sU
      have hL : M.presheaf.map (homOfLE hle).op
          (M.presheaf.map (homOfLE (inf_le_inf_left W inf_le_right)).op sV) =
          M.presheaf.map (Opens.infLELeft (W ⊓ V) (W ⊓ U)).op sV := by
        rw [← M.presheaf.map_comp_apply]; rfl
      have hR : M.presheaf.map (homOfLE hle).op
          (M.presheaf.map (homOfLE (inf_le_inf_left W inf_le_left)).op sU) =
          M.presheaf.map (Opens.infLERight (W ⊓ V) (W ⊓ U)).op sU := by
        rw [← M.presheaf.map_comp_apply]; rfl
      exact hL.symm.trans (h'.trans hR)
    · have hle : (W ⊓ U) ⊓ (W ⊓ V) ≤ W ⊓ (U ⊓ V) :=
        le_inf (inf_le_left.trans inf_le_left)
          (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
      have h' := congrArg (M.presheaf.map (homOfLE hle).op) h
      change M.presheaf.map (Opens.infLELeft (W ⊓ U) (W ⊓ V)).op sU =
        M.presheaf.map (Opens.infLERight (W ⊓ U) (W ⊓ V)).op sV
      have hL : M.presheaf.map (homOfLE hle).op
          (M.presheaf.map (homOfLE (inf_le_inf_left W inf_le_left)).op sU) =
          M.presheaf.map (Opens.infLELeft (W ⊓ U) (W ⊓ V)).op sU := by
        rw [← M.presheaf.map_comp_apply]; rfl
      have hR : M.presheaf.map (homOfLE hle).op
          (M.presheaf.map (homOfLE (inf_le_inf_left W inf_le_right)).op sV) =
          M.presheaf.map (Opens.infLERight (W ⊓ U) (W ⊓ V)).op sV := by
        rw [← M.presheaf.map_comp_apply]; rfl
      exact hL.symm.trans (h'.trans hR)
    · rfl
  obtain ⟨z, hz, huniq⟩ := F.existsUnique_gluing' O W (fun b ↦ homOfLE (hO b)) hcov a hc
  refine ⟨z, ⟨hz true, hz false⟩,
    fun y ⟨hyU, hyV⟩ ↦ huniq y fun b ↦ by cases b <;> assumption⟩

private lemma eq_of_locally_eq_two {X : Scheme.{u}} (M : X.Modules) {U V W : X.Opens}
    (hW : W ≤ U ⊔ V) (s t : Γ(M, W))
    (hU : M.presheaf.map (homOfLE (show W ⊓ U ≤ W from inf_le_left)).op s =
          M.presheaf.map (homOfLE (show W ⊓ U ≤ W from inf_le_left)).op t)
    (hV : M.presheaf.map (homOfLE (show W ⊓ V ≤ W from inf_le_left)).op s =
          M.presheaf.map (homOfLE (show W ⊓ V ≤ W from inf_le_left)).op t) : s = t :=
  TopCat.Sheaf.eq_of_locally_eq₂ (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    (homOfLE inf_le_left) (homOfLE inf_le_left)
    (by rw [← inf_sup_left]; exact le_inf le_rfl hW) s t hU hV

/-! ### Section 3: Two-chart affine cover with inverse coordinates -/

private structure TwoChartCover (C : Scheme.{u}) [IsIntegral C] where
  U : C.Opens
  V : C.Opens
  nonemptyU : Nonempty U
  nonemptyV : Nonempty V
  isAffineU : IsAffineOpen U
  isAffineV : IsAffineOpen V
  cover : U ⊔ V = ⊤
  x : C.functionField
  hx : x ≠ 0
  fU : Γ(C, U)
  fV : Γ(C, V)
  basicOpen_fU : C.basicOpen fU = U ⊓ V
  basicOpen_fV : C.basicOpen fV = U ⊓ V
  germ_fU : let _ := nonemptyU; C.germToFunctionField U fU = x
  germ_fV : let _ := nonemptyV; C.germToFunctionField V fV = x⁻¹
  mul_eq_one :
    C.presheaf.map (homOfLE (show U ⊓ V ≤ U from inf_le_left)).op fU *
      C.presheaf.map (homOfLE (show U ⊓ V ≤ V from inf_le_right)).op fV = 1

private def TwoChartCover.swap {C : Scheme.{u}} [IsIntegral C] (cov : TwoChartCover C) :
    TwoChartCover C where
  U := cov.V
  V := cov.U
  nonemptyU := cov.nonemptyV
  nonemptyV := cov.nonemptyU
  isAffineU := cov.isAffineV
  isAffineV := cov.isAffineU
  cover := by rw [sup_comm]; exact cov.cover
  x := cov.x⁻¹
  hx := inv_ne_zero cov.hx
  fU := cov.fV
  fV := cov.fU
  basicOpen_fU := cov.basicOpen_fV.trans (inf_comm _ _)
  basicOpen_fV := cov.basicOpen_fU.trans (inf_comm _ _)
  germ_fU := cov.germ_fV
  germ_fV := by rw [inv_inv]; exact cov.germ_fU
  mul_eq_one := by
    have hcomm : cov.V ⊓ cov.U = cov.U ⊓ cov.V := inf_comm _ _
    have h1 := congrArg (C.presheaf.map (eqToHom hcomm).op) cov.mul_eq_one
    rw [map_mul, map_one, mul_comm] at h1
    simp only [← C.presheaf.map_comp_apply] at h1; exact h1

private lemma spec_basicOpen_eq_range_of_isLocalization {R S : CommRingCat.{u}}
    (f : R ⟶ S) (r : R)
    (hloc : let _ := f.hom.toAlgebra; IsLocalization.Away r S) :
    ((Spec R).basicOpen ((Scheme.ΓSpecIso R).inv r) : Set (Spec R)) =
      Set.range (Spec.map f) := by
  let _ := f.hom.toAlgebra
  have _ : IsLocalization.Away r S := hloc
  have h1 := AlgebraicGeometry.basicOpen_eq_of_affine (R := R) r
  have h2 := PrimeSpectrum.localization_away_comap_range S r
  exact (congrArg SetLike.coe h1).trans h2.symm

private lemma twoChartModel_range_pullback {K : Type u} [Field K] {F : Type u} [Field F]
    [Algebra K F] (hF : IsFunctionField K F) {x : F} (hx : x ≠ 0) :
    Set.range (Spec.map (CommRingCat.ofHom
        (twoChartModel.finiteChartRestriction (k := K) x).toRingHom) ≫
        twoChartModel.ιFinite hF hx) =
      Set.range (twoChartModel.ιFinite hF hx) ∩ Set.range (twoChartModel.ιInfinity hF hx) := by
  let ιF := twoChartModel.ιFinite hF hx
  let ιI := twoChartModel.ιInfinity hF hx
  let resF := CommRingCat.ofHom (twoChartModel.finiteChartRestriction (k := K) x).toRingHom
  have hpb := twoChartModel.isPullback hF hx
  have h1 : Spec.map resF = hpb.isoPullback.hom ≫ pullback.fst ιF ιI :=
    (hpb.isoPullback_hom_fst).symm
  rw [h1, Category.assoc]
  have hsurj : Function.Surjective hpb.isoPullback.hom := fun y ↦ by
    refine ⟨hpb.isoPullback.inv y, ?_⟩
    change (hpb.isoPullback.inv ≫ hpb.isoPullback.hom) y = y
    rw [hpb.isoPullback.inv_hom_id]; rfl
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Set.range_eq_univ.mpr hsurj,
    Set.image_univ]
  exact Scheme.Pullback.range_fst_comp ιF ιI

private lemma basicOpen_eq_inter_of_isOpenImmersion {M : Scheme.{u}} {R S : CommRingCat.{u}}
    (ι : Spec R ⟶ M) [IsOpenImmersion ι] (res : R ⟶ S) (r : R)
    (hloc : let _ := res.hom.toAlgebra; IsLocalization.Away r S)
    {U₀ V₀ : M.Opens} (hU₀ : U₀ = ι.opensRange) (f : Γ(M, U₀))
    (hpre : ι ⁻¹ᵁ U₀ = ⊤)
    (happ : ι.appLE U₀ ⊤ hpre.ge f = (Scheme.ΓSpecIso R).inv r)
    (hrange : Set.range (Spec.map res ≫ ι) = (U₀ : Set M) ∩ (V₀ : Set M)) :
    M.basicOpen f = U₀ ⊓ V₀ := by
  have hpre_b : ι ⁻¹ᵁ M.basicOpen f = (Spec R).basicOpen ((Scheme.ΓSpecIso R).inv r) := by
    rw [Scheme.preimage_basicOpen, ← happ]
    change (Spec R).basicOpen (ι.app U₀ f) =
      (Spec R).basicOpen ((Spec R).presheaf.map (homOfLE hpre.ge).op (ι.app U₀ f))
    rw [Scheme.basicOpen_res, top_inf_eq]
  have hset : ((ι ⁻¹ᵁ M.basicOpen f : (Spec R).Opens) : Set _) = Set.range (Spec.map res) := by
    rw [hpre_b]; exact spec_basicOpen_eq_range_of_isLocalization res r hloc
  ext p
  constructor
  · intro hp
    have hpU₀ : p ∈ U₀ := M.basicOpen_le f hp
    rw [hU₀] at hpU₀
    obtain ⟨q, rfl⟩ := hpU₀
    have hq : q ∈ ((ι ⁻¹ᵁ M.basicOpen f : (Spec R).Opens) : Set _) := hp
    rw [hset] at hq
    obtain ⟨w, rfl⟩ := hq
    change ι ((Spec.map res) w) ∈ (U₀ : Set M) ∩ (V₀ : Set M)
    rw [← hrange]; exact ⟨w, rfl⟩
  · intro hp
    have hp' : p ∈ (U₀ : Set M) ∩ (V₀ : Set M) := hp
    rw [← hrange] at hp'
    obtain ⟨w, rfl⟩ := hp'
    change Spec.map res w ∈ ((ι ⁻¹ᵁ M.basicOpen f : (Spec R).Opens) : Set _)
    rw [hset]; exact ⟨w, rfl⟩

private def twoChartModel_fU₀ {K : Type u} [Field K] {F : Type u} [Field F] [Algebra K F]
    (hF : IsFunctionField K F) {x : F} (hx : x ≠ 0) :
    Γ(twoChartModel hF hx, (twoChartModel.ιFinite hF hx).opensRange) :=
  (twoChartModel hF hx).presheaf.map
    (eqToHom (Scheme.Hom.image_top_eq_opensRange (twoChartModel.ιFinite hF hx)).symm).op
    ((twoChartModel.finiteChartSectionsEquiv hF hx).symm
      ⟨x, mem_holomorphyRing_iff.mpr fun _ hP ↦ hP⟩)

private def twoChartModel_fV₀ {K : Type u} [Field K] {F : Type u} [Field F] [Algebra K F]
    (hF : IsFunctionField K F) {x : F} (hx : x ≠ 0) :
    Γ(twoChartModel hF hx, (twoChartModel.ιInfinity hF hx).opensRange) :=
  (twoChartModel hF hx).presheaf.map
    (eqToHom (Scheme.Hom.image_top_eq_opensRange (twoChartModel.ιInfinity hF hx)).symm).op
    ((((twoChartModel.ιInfinity hF hx).appIso ⊤ ≪≫
        Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv).symm
      ⟨x⁻¹, mem_holomorphyRing_iff.mpr fun _ hP ↦ hP⟩)

private lemma twoChartModel_fU₀_appLE {K : Type u} [Field K] {F : Type u} [Field F] [Algebra K F]
    (hF : IsFunctionField K F) {x : F} (hx : x ≠ 0)
    (hpre : twoChartModel.ιFinite hF hx ⁻¹ᵁ (twoChartModel.ιFinite hF hx).opensRange = ⊤) :
    (twoChartModel.ιFinite hF hx).appLE (twoChartModel.ιFinite hF hx).opensRange ⊤ hpre.ge
        (twoChartModel_fU₀ hF hx) =
      (Scheme.ΓSpecIso (.of (holomorphyRing {P : Place K F | x ∈ P.integers}))).inv
        ⟨x, mem_holomorphyRing_iff.mpr fun _ hP ↦ hP⟩ := by
  let ιF := twoChartModel.ιFinite hF hx
  let rF : holomorphyRing {P : Place K F | x ∈ P.integers} :=
    ⟨x, mem_holomorphyRing_iff.mpr fun _ hP ↦ hP⟩
  let fU₀_img := (twoChartModel.finiteChartSectionsEquiv hF hx).symm rF
  have hcomp : ιF.appLE ιF.opensRange ⊤ hpre.ge (twoChartModel_fU₀ hF hx) =
      (ιF.appIso ⊤).hom fU₀_img := by
    rw [Scheme.Hom.appIso_hom']
    simp only [twoChartModel_fU₀, fU₀_img, Scheme.Hom.appLE, ← CommRingCat.comp_apply]
    have hnat := ιF.naturality (eqToHom (Scheme.Hom.image_top_eq_opensRange ιF).symm).op
    rw [reassoc_of% hnat, ← Functor.map_comp]; rfl
  rw [hcomp]
  have h := (twoChartModel.finiteChartSectionsEquiv hF hx).apply_symm_apply rF
  rw [twoChartModel.finiteChartSectionsEquiv_apply] at h
  simpa [← CommRingCat.comp_apply] using congrArg (Scheme.ΓSpecIso _).inv h

private lemma twoChartModel_fV₀_appLE {K : Type u} [Field K] {F : Type u} [Field F] [Algebra K F]
    (hF : IsFunctionField K F) {x : F} (hx : x ≠ 0)
    (hpre :
      twoChartModel.ιInfinity hF hx ⁻¹ᵁ (twoChartModel.ιInfinity hF hx).opensRange = ⊤) :
    (twoChartModel.ιInfinity hF hx).appLE (twoChartModel.ιInfinity hF hx).opensRange ⊤ hpre.ge
        (twoChartModel_fV₀ hF hx) =
      (Scheme.ΓSpecIso (.of (holomorphyRing {P : Place K F | x⁻¹ ∈ P.integers}))).inv
        ⟨x⁻¹, mem_holomorphyRing_iff.mpr fun _ hP ↦ hP⟩ := by
  let ιI := twoChartModel.ιInfinity hF hx
  let rI : holomorphyRing {P : Place K F | x⁻¹ ∈ P.integers} :=
    ⟨x⁻¹, mem_holomorphyRing_iff.mpr fun _ hP ↦ hP⟩
  let fV₀_img := ((ιI.appIso ⊤ ≪≫ Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv).symm rI
  have hcomp : ιI.appLE ιI.opensRange ⊤ hpre.ge (twoChartModel_fV₀ hF hx) =
      (ιI.appIso ⊤).hom fV₀_img := by
    rw [Scheme.Hom.appIso_hom']
    simp only [twoChartModel_fV₀, fV₀_img, Scheme.Hom.appLE, ← CommRingCat.comp_apply]
    have hnat := ιI.naturality (eqToHom (Scheme.Hom.image_top_eq_opensRange ιI).symm).op
    rw [reassoc_of% hnat, ← Functor.map_comp]; rfl
  rw [hcomp]
  have h :=
    ((ιI.appIso ⊤ ≪≫ Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv).apply_symm_apply rI
  change (Scheme.ΓSpecIso _).hom ((ιI.appIso ⊤).hom fV₀_img) = rI at h
  simpa [← CommRingCat.comp_apply] using congrArg (Scheme.ΓSpecIso _).inv h

private lemma twoChartModel_mul_fU₀_fV₀ {K : Type u} [Field K] {F : Type u} [Field F]
    [Algebra K F] (hF : IsFunctionField K F) {x : F} (hx : x ≠ 0) :
    let M := twoChartModel hF hx
    let U₀ := (twoChartModel.ιFinite hF hx).opensRange
    let V₀ := (twoChartModel.ιInfinity hF hx).opensRange
    M.presheaf.map (homOfLE (show U₀ ⊓ V₀ ≤ U₀ from inf_le_left)).op
        (twoChartModel_fU₀ hF hx) *
      M.presheaf.map (homOfLE (show U₀ ⊓ V₀ ≤ V₀ from inf_le_right)).op
        (twoChartModel_fV₀ hF hx) = 1 := by
  let M := twoChartModel hF hx
  let ιF := twoChartModel.ιFinite hF hx
  let ιI := twoChartModel.ιInfinity hF hx
  let RF := holomorphyRing {P : Place K F | x ∈ P.integers}
  let RI := holomorphyRing {P : Place K F | x⁻¹ ∈ P.integers}
  let RO := holomorphyRing
    ({P : Place K F | x ∈ P.integers} ∩ {P : Place K F | x⁻¹ ∈ P.integers})
  let resF : CommRingCat.of RF ⟶ CommRingCat.of RO :=
    CommRingCat.ofHom (twoChartModel.finiteChartRestriction (k := K) x).toRingHom
  let resI : CommRingCat.of RI ⟶ CommRingCat.of RO :=
    CommRingCat.ofHom (twoChartModel.infinityChartRestriction (k := K) x).toRingHom
  let U₀ : M.Opens := ιF.opensRange
  let V₀ : M.Opens := ιI.opensRange
  let rF : RF := ⟨x, mem_holomorphyRing_iff.mpr fun _ hP ↦ hP⟩
  let rI : RI := ⟨x⁻¹, mem_holomorphyRing_iff.mpr fun _ hP ↦ hP⟩
  have hpreU₀ : ιF ⁻¹ᵁ U₀ = ⊤ :=
    TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun q ↦ ⟨q, rfl⟩)
  have hpreV₀ : ιI ⁻¹ᵁ V₀ = ⊤ :=
    TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun q ↦ ⟨q, rfl⟩)
  have hrange_pb : Set.range (Spec.map resF ≫ ιF) = (U₀ : Set M) ∩ (V₀ : Set M) :=
    twoChartModel_range_pullback hF hx
  let g : Spec (.of RO) ⟶ M := Spec.map resF ≫ ιF
  have _ : IsOpenImmersion (Spec.map resF) :=
    twoChartModel.isOpenImmersion_specMap_finiteChartRestriction hF hx
  have _ : IsOpenImmersion g := inferInstance
  have hg_range : g ''ᵁ ⊤ = U₀ ⊓ V₀ := by
    rw [Scheme.Hom.image_top_eq_opensRange]; exact TopologicalSpace.Opens.ext hrange_pb
  let isoO : Γ(M, U₀ ⊓ V₀) ≅ CommRingCat.of RO :=
    M.presheaf.mapIso (eqToIso hg_range).op ≪≫ g.appIso ⊤ ≪≫ Scheme.ΓSpecIso (.of RO)
  apply (ConcreteCategory.bijective_of_isIso isoO.hom).1
  rw [map_mul, map_one]
  have hpre_gU : g ⁻¹ᵁ U₀ = ⊤ :=
    TopologicalSpace.Opens.ext <| Set.eq_univ_of_forall fun w ↦
      (by rw [← hg_range]; exact ⟨w, trivial, rfl⟩ : g w ∈ U₀ ⊓ V₀).1
  have hpre_gV : g ⁻¹ᵁ V₀ = ⊤ :=
    TopologicalSpace.Opens.ext <| Set.eq_univ_of_forall fun w ↦
      (by rw [← hg_range]; exact ⟨w, trivial, rfl⟩ : g w ∈ U₀ ⊓ V₀).2
  have hfU_img : isoO.hom
      (M.presheaf.map (homOfLE (show U₀ ⊓ V₀ ≤ U₀ from inf_le_left)).op
        (twoChartModel_fU₀ hF hx)) = resF rF := by
    have hcomp :
        M.presheaf.map (homOfLE (show U₀ ⊓ V₀ ≤ U₀ from inf_le_left)).op ≫
          M.presheaf.map (eqToIso hg_range).op.hom ≫ g.appLE (g ''ᵁ ⊤) ⊤ (by simp) =
        ιF.appLE U₀ ⊤ hpreU₀.ge ≫ (Spec.map resF).app ⊤ := by
      rw [← Functor.map_comp_assoc, Scheme.Hom.map_appLE]
      change (Spec.map resF ≫ ιF).app U₀ ≫ (Spec (.of RO)).presheaf.map (homOfLE _).op =
        (ιF.app U₀ ≫ (Spec (.of RF)).presheaf.map (homOfLE hpreU₀.ge).op) ≫
          (Spec.map resF).app ⊤
      rw [Scheme.Hom.comp_app, Category.assoc, (Spec.map resF).naturality (homOfLE hpreU₀.ge).op]
      rfl
    have hstep : isoO.hom
        (M.presheaf.map (homOfLE (show U₀ ⊓ V₀ ≤ U₀ from inf_le_left)).op
          (twoChartModel_fU₀ hF hx)) =
        (Scheme.ΓSpecIso (.of RO)).hom ((Spec.map resF).app ⊤
          (ιF.appLE U₀ ⊤ hpreU₀.ge (twoChartModel_fU₀ hF hx))) := by
      have h := congrArg (Scheme.ΓSpecIso (.of RO)).hom
        (ConcreteCategory.congr_hom hcomp (twoChartModel_fU₀ hF hx))
      change (Scheme.ΓSpecIso (.of RO)).hom ((g.appIso ⊤).hom
        (M.presheaf.map (eqToIso hg_range).op.hom
          (M.presheaf.map (homOfLE (show U₀ ⊓ V₀ ≤ U₀ from inf_le_left)).op
            (twoChartModel_fU₀ hF hx)))) = _
      rw [Scheme.Hom.appIso_hom']; exact h
    have hnat : (Spec.map resF).app ⊤ ((Scheme.ΓSpecIso (.of RF)).inv rF) =
        (Scheme.ΓSpecIso (.of RO)).inv (resF rF) :=
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality resF) rF).symm
    rw [hstep, twoChartModel_fU₀_appLE hF hx hpreU₀, hnat]
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of RO)).inv_hom_id (resF rF)
  have hfV_img : isoO.hom
      (M.presheaf.map (homOfLE (show U₀ ⊓ V₀ ≤ V₀ from inf_le_right)).op
        (twoChartModel_fV₀ hF hx)) = resI rI := by
    have hg_eq : g = Spec.map resI ≫ ιI := twoChartModel.condition hF hx
    have hcomp :
        M.presheaf.map (homOfLE (show U₀ ⊓ V₀ ≤ V₀ from inf_le_right)).op ≫
          M.presheaf.map (eqToIso hg_range).op.hom ≫ g.appLE (g ''ᵁ ⊤) ⊤ (by simp) =
        ιI.appLE V₀ ⊤ hpreV₀.ge ≫ (Spec.map resI).app ⊤ := by
      rw [← Functor.map_comp_assoc, Scheme.Hom.map_appLE]
      have h1 : g.appLE V₀ ⊤ hpre_gV.ge =
          (Spec.map resI ≫ ιI).appLE V₀ ⊤ (by rw [← hg_eq]; exact hpre_gV.ge) := by congr 1
      rw [h1]
      change (Spec.map resI ≫ ιI).app V₀ ≫ (Spec (.of RO)).presheaf.map (homOfLE _).op =
        (ιI.app V₀ ≫ (Spec (.of RI)).presheaf.map (homOfLE hpreV₀.ge).op) ≫
          (Spec.map resI).app ⊤
      rw [Scheme.Hom.comp_app, Category.assoc, (Spec.map resI).naturality (homOfLE hpreV₀.ge).op]
      rfl
    have hstep : isoO.hom
        (M.presheaf.map (homOfLE (show U₀ ⊓ V₀ ≤ V₀ from inf_le_right)).op
          (twoChartModel_fV₀ hF hx)) =
        (Scheme.ΓSpecIso (.of RO)).hom ((Spec.map resI).app ⊤
          (ιI.appLE V₀ ⊤ hpreV₀.ge (twoChartModel_fV₀ hF hx))) := by
      have h := congrArg (Scheme.ΓSpecIso (.of RO)).hom
        (ConcreteCategory.congr_hom hcomp (twoChartModel_fV₀ hF hx))
      change (Scheme.ΓSpecIso (.of RO)).hom ((g.appIso ⊤).hom
        (M.presheaf.map (eqToIso hg_range).op.hom
          (M.presheaf.map (homOfLE (show U₀ ⊓ V₀ ≤ V₀ from inf_le_right)).op
            (twoChartModel_fV₀ hF hx)))) = _
      rw [Scheme.Hom.appIso_hom']; exact h
    have hnat : (Spec.map resI).app ⊤ ((Scheme.ΓSpecIso (.of RI)).inv rI) =
        (Scheme.ΓSpecIso (.of RO)).inv (resI rI) :=
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality resI) rI).symm
    rw [hstep, twoChartModel_fV₀_appLE hF hx hpreV₀, hnat]
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of RO)).inv_hom_id (resI rI)
  rw [hfU_img, hfV_img]; exact Subtype.ext (mul_inv_cancel₀ hx)

private lemma twoChartModel_basicOpen_fU₀ {K : Type u} [Field K] {F : Type u} [Field F]
    [Algebra K F] (hF : IsFunctionField K F) {x : F} (hx : x ≠ 0) :
    (twoChartModel hF hx).basicOpen (twoChartModel_fU₀ hF hx) =
      (twoChartModel.ιFinite hF hx).opensRange ⊓
        (twoChartModel.ιInfinity hF hx).opensRange := by
  let RF := holomorphyRing {P : Place K F | x ∈ P.integers}
  let RO := holomorphyRing
    ({P : Place K F | x ∈ P.integers} ∩ {P : Place K F | x⁻¹ ∈ P.integers})
  let resF : CommRingCat.of RF ⟶ CommRingCat.of RO :=
    CommRingCat.ofHom (twoChartModel.finiteChartRestriction (k := K) x).toRingHom
  let rF : RF := ⟨x, mem_holomorphyRing_iff.mpr fun _ hP ↦ hP⟩
  have hpre :
      twoChartModel.ιFinite hF hx ⁻¹ᵁ (twoChartModel.ιFinite hF hx).opensRange = ⊤ :=
    TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun q ↦ ⟨q, rfl⟩)
  have hlocF : let _ := resF.hom.toAlgebra; IsLocalization.Away rF RO := by
    let _ := resF.hom.toAlgebra
    have _ : IsScalarTower RF RO F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact isLocalization_away_holomorphyRing_inter hF rF hx rfl
  exact basicOpen_eq_inter_of_isOpenImmersion (twoChartModel.ιFinite hF hx) resF rF hlocF rfl
    (twoChartModel_fU₀ hF hx) hpre (twoChartModel_fU₀_appLE hF hx hpre)
    (twoChartModel_range_pullback hF hx)

private lemma twoChartModel_basicOpen_fV₀ {K : Type u} [Field K] {F : Type u} [Field F]
    [Algebra K F] (hF : IsFunctionField K F) {x : F} (hx : x ≠ 0) :
    (twoChartModel hF hx).basicOpen (twoChartModel_fV₀ hF hx) =
      (twoChartModel.ιFinite hF hx).opensRange ⊓
        (twoChartModel.ιInfinity hF hx).opensRange := by
  let RI := holomorphyRing {P : Place K F | x⁻¹ ∈ P.integers}
  let RO := holomorphyRing
    ({P : Place K F | x ∈ P.integers} ∩ {P : Place K F | x⁻¹ ∈ P.integers})
  let resI : CommRingCat.of RI ⟶ CommRingCat.of RO :=
    CommRingCat.ofHom (twoChartModel.infinityChartRestriction (k := K) x).toRingHom
  let rI : RI := ⟨x⁻¹, mem_holomorphyRing_iff.mpr fun _ hP ↦ hP⟩
  have hpre :
      twoChartModel.ιInfinity hF hx ⁻¹ᵁ (twoChartModel.ιInfinity hF hx).opensRange = ⊤ :=
    TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun q ↦ ⟨q, rfl⟩)
  have hlocI : let _ := resI.hom.toAlgebra; IsLocalization.Away rI RO := by
    let _ := resI.hom.toAlgebra
    have _ : IsScalarTower RI RO F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact isLocalization_away_holomorphyRing_inter hF
      (T := {P | x ∈ P.integers} ∩ {P | x⁻¹ ∈ P.integers}) rI (inv_ne_zero hx)
      (by rw [inv_inv, Set.inter_comm])
  have hrangeI : Set.range (Spec.map resI ≫ twoChartModel.ιInfinity hF hx) =
      ((twoChartModel.ιInfinity hF hx).opensRange : Set (twoChartModel hF hx)) ∩
        ((twoChartModel.ιFinite hF hx).opensRange : Set (twoChartModel hF hx)) := by
    rw [← twoChartModel.condition hF hx, twoChartModel_range_pullback hF hx, Set.inter_comm]; rfl
  exact (basicOpen_eq_inter_of_isOpenImmersion (twoChartModel.ιInfinity hF hx) resI rI hlocI rfl
    (twoChartModel_fV₀ hF hx) hpre (twoChartModel_fV₀_appLE hF hx hpre) hrangeI).trans
    (inf_comm _ _)

private lemma exists_twoChartCover (K : Type u) [Field K] (C : Scheme.{u})
    [C.Over (Spec (.of K))] [C.IsCurveOver K]
    [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))] :
    Nonempty (TwoChartCover C) := by
  let hF := Scheme.IsCurveOver.isFunctionField (k := K) (X := C)
  obtain ⟨x, hxt⟩ := hF.exists_transcendental
  have hx : x ≠ 0 := hxt.ne_zero
  let M := twoChartModel hF hx
  let e : C ≅ M := C.isoTwoChartModel hx hxt
  let ιF := twoChartModel.ιFinite hF hx
  let ιI := twoChartModel.ιInfinity hF hx
  let U₀ : M.Opens := ιF.opensRange
  let V₀ : M.Opens := ιI.opensRange
  have hUV₀ : U₀ ⊔ V₀ = ⊤ :=
    TopologicalSpace.Opens.ext (twoChartModel.range_ιFinite_union_range_ιInfinity hF hx)
  let U : C.Opens := e.hom ⁻¹ᵁ U₀
  let V : C.Opens := e.hom ⁻¹ᵁ V₀
  have hUaff : IsAffineOpen U := (isAffineOpen_opensRange ιF).preimage_of_isIso e.hom
  have hVaff : IsAffineOpen V := (isAffineOpen_opensRange ιI).preimage_of_isIso e.hom
  have hUV : U ⊔ V = ⊤ := by
    rw [← Scheme.Hom.preimage_sup, hUV₀, Scheme.Hom.preimage_top]
  obtain ⟨q₀, hq₀I, hq₀F⟩ :=
    twoChartModel.range_ιInfinity_inter_range_ιFinite_nonempty hF hx
  have hneU₀ : Nonempty U₀ := ⟨⟨q₀, hq₀F⟩⟩
  have hq₀_img : e.hom (e.inv q₀) = q₀ := by
    change (e.inv ≫ e.hom) q₀ = q₀; rw [e.inv_hom_id]; rfl
  have hq₀U : e.inv q₀ ∈ U := by
    change e.hom (e.inv q₀) ∈ U₀; rw [hq₀_img]; exact hq₀F
  have hq₀V : e.inv q₀ ∈ V := by
    change e.hom (e.inv q₀) ∈ V₀; rw [hq₀_img]; exact hq₀I
  have hneUV : Nonempty (U ⊓ V : C.Opens) := ⟨⟨e.inv q₀, ⟨hq₀U, hq₀V⟩⟩⟩
  have hneU : Nonempty U := ⟨⟨e.inv q₀, hq₀U⟩⟩
  have hneV : Nonempty V := ⟨⟨e.inv q₀, hq₀V⟩⟩
  let fU₀ : Γ(M, U₀) := twoChartModel_fU₀ hF hx
  let fV₀ : Γ(M, V₀) := twoChartModel_fV₀ hF hx
  let fU : Γ(C, U) := e.hom.app U₀ fU₀
  let fV : Γ(C, V) := e.hom.app V₀ fV₀
  have hbasicU : C.basicOpen fU = U ⊓ V := by
    rw [← Scheme.preimage_basicOpen, twoChartModel_basicOpen_fU₀ hF hx, Scheme.Hom.preimage_inf]
  have hbasicV : C.basicOpen fV = U ⊓ V := by
    rw [← Scheme.preimage_basicOpen, twoChartModel_basicOpen_fV₀ hF hx, Scheme.Hom.preimage_inf]
  have hgermU : C.germToFunctionField U fU = x := by
    have hgermU₀ : M.germToFunctionField U₀ fU₀ =
        (twoChartModel.functionFieldEquiv hxt).symm x := by
      apply (twoChartModel.functionFieldEquiv hxt).injective
      rw [AlgEquiv.apply_symm_apply]
      have hres := M.presheaf.germ_res_apply
        (eqToHom (Scheme.Hom.image_top_eq_opensRange ιF).symm) (genericPoint M)
        (((genericPoint_spec M).mem_open_set_iff U₀.isOpen).mpr ⟨q₀, trivial, hq₀F⟩)
        ((twoChartModel.finiteChartSectionsEquiv hF hx).symm
          ⟨x, mem_holomorphyRing_iff.mpr fun _ hP ↦ hP⟩)
      change M.germToFunctionField U₀ fU₀ = _ at hres
      rw [hres, twoChartModel.functionFieldEquiv_germToFunctionField, RingEquiv.apply_symm_apply]
    have hnat := ConcreteCategory.congr_hom
      (Scheme.Hom.germToFunctionField_functionFieldMap e.hom U₀) fU₀
    change e.hom.functionFieldMap (M.germToFunctionField U₀ fU₀) = C.germToFunctionField U fU
      at hnat
    rw [← hnat, hgermU₀]
    exact Scheme.functionFieldMap_isoTwoChartModel_hom C hx hxt x
  have hmul :
      C.presheaf.map (homOfLE (show U ⊓ V ≤ U from inf_le_left)).op fU *
        C.presheaf.map (homOfLE (show U ⊓ V ≤ V from inf_le_right)).op fV = 1 := by
    have hnatU : C.presheaf.map (homOfLE (show U ⊓ V ≤ U from inf_le_left)).op fU =
        e.hom.app (U₀ ⊓ V₀)
          (M.presheaf.map (homOfLE (show U₀ ⊓ V₀ ≤ U₀ from inf_le_left)).op fU₀) :=
      (ConcreteCategory.congr_hom
        (e.hom.naturality (homOfLE (show U₀ ⊓ V₀ ≤ U₀ from inf_le_left)).op) fU₀).symm
    have hnatV : C.presheaf.map (homOfLE (show U ⊓ V ≤ V from inf_le_right)).op fV =
        e.hom.app (U₀ ⊓ V₀)
          (M.presheaf.map (homOfLE (show U₀ ⊓ V₀ ≤ V₀ from inf_le_right)).op fV₀) :=
      (ConcreteCategory.congr_hom
        (e.hom.naturality (homOfLE (show U₀ ⊓ V₀ ≤ V₀ from inf_le_right)).op) fV₀).symm
    have hmul' : e.hom.app (U₀ ⊓ V₀)
          (M.presheaf.map (homOfLE (show U₀ ⊓ V₀ ≤ U₀ from inf_le_left)).op fU₀) *
        e.hom.app (U₀ ⊓ V₀)
          (M.presheaf.map (homOfLE (show U₀ ⊓ V₀ ≤ V₀ from inf_le_right)).op fV₀) =
        1 := by
      rw [← map_mul, twoChartModel_mul_fU₀_fV₀ hF hx, map_one]
    rw [hnatU, hnatV]; exact hmul'
  have hgermV : C.germToFunctionField V fV = x⁻¹ := by
    have _ : Nonempty (U ⊓ V : C.Opens) := hneUV
    have hprod := congrArg (C.germToFunctionField (U ⊓ V)) hmul
    rw [map_mul, map_one,
      C.presheaf.germ_res_apply (homOfLE (show U ⊓ V ≤ U from inf_le_left)) _ _ fU,
      C.presheaf.germ_res_apply (homOfLE (show U ⊓ V ≤ V from inf_le_right)) _ _ fV,
      hgermU] at hprod
    exact eq_inv_of_mul_eq_one_right hprod
  exact ⟨TwoChartCover.mk U V hneU hneV hUaff hVaff hUV x hx fU fV hbasicU hbasicV
    hgermU hgermV hmul⟩

/-! ### Section 4: Extending sections to morphisms from divisor sheaves -/

section DivisorExtension

variable {C : Scheme.{u}} [IsIntegral C] [IsNoetherian C]

private lemma ord_pow_eq (x : C.functionField) (hx : x ≠ 0) (n : ℕ)
    (y : CodimensionOnePoint C) : C.ord (x ^ n) y = (n : ℤ) * C.ord x y := by
  induction n with
  | zero => simp [Scheme.ord_one]
  | succ k ih =>
    rw [pow_succ, Scheme.ord_mul (pow_ne_zero k hx) hx, ih]
    push_cast
    ring

private def poleDivisor (cov : TwoChartCover C) : SchemeWeilDivisor C :=
  (-(WeilDivisor.OrderSystem.ofScheme C).principalDivisor
      (Additive.ofMul (Units.mk0 cov.x cov.hx))) ⊔ 0

private def zeroDivisor (cov : TwoChartCover C) : SchemeWeilDivisor C :=
  ((WeilDivisor.OrderSystem.ofScheme C).principalDivisor
      (Additive.ofMul (Units.mk0 cov.x cov.hx))) ⊔ 0

private lemma poleDivisor_nonneg (cov : TwoChartCover C) : 0 ≤ poleDivisor cov :=
  le_sup_right

private lemma coeff_poleDivisor (cov : TwoChartCover C) (y : CodimensionOnePoint C) :
    WeilDivisor.coeff (poleDivisor cov) y = max (-(C.ord cov.x y)) 0 := by
  simp only [poleDivisor, WeilDivisor.coeff_sup, WeilDivisor.coeff_neg, WeilDivisor.coeff_zero,
    WeilDivisor.OrderSystem.coeff_principalDivisor, WeilDivisor.OrderSystem.ofScheme_ord,
    orderAt_apply, toMul_ofMul, Units.val_mk0]

private lemma coeff_zeroDivisor (cov : TwoChartCover C) (y : CodimensionOnePoint C) :
    WeilDivisor.coeff (zeroDivisor cov) y = max (C.ord cov.x y) 0 := by
  simp only [zeroDivisor, WeilDivisor.coeff_sup, WeilDivisor.coeff_zero,
    WeilDivisor.OrderSystem.coeff_principalDivisor, WeilDivisor.OrderSystem.ofScheme_ord,
    orderAt_apply, toMul_ofMul, Units.val_mk0]

private lemma poleDivisor_swap (cov : TwoChartCover C) :
    poleDivisor cov.swap = zeroDivisor cov := by
  ext y; rw [coeff_poleDivisor, coeff_zeroDivisor]
  change max (-(C.ord cov.x⁻¹ y)) 0 = max (C.ord cov.x y) 0
  rw [Scheme.ord_inv (y : C) cov.x, neg_neg]

private lemma coeff_poleDivisor_of_mem_U (cov : TwoChartCover C) (y : CodimensionOnePoint C)
    (hy : (y : C) ∈ cov.U) : WeilDivisor.coeff (poleDivisor cov) y = 0 := by
  have _ : Nonempty cov.U := cov.nonemptyU
  have hord : 0 ≤ C.ord cov.x y := by
    rw [← cov.germ_fU]; exact Scheme.ord_germToFunctionField_nonneg cov.fU hy
  rw [coeff_poleDivisor]; omega

private lemma coeff_poleDivisor_of_mem_V (cov : TwoChartCover C) (y : CodimensionOnePoint C)
    (hy : (y : C) ∈ cov.V) : WeilDivisor.coeff (poleDivisor cov) y = -C.ord cov.x y := by
  have _ : Nonempty cov.V := cov.nonemptyV
  have hord : 0 ≤ C.ord cov.x⁻¹ y := by
    rw [← cov.germ_fV]; exact Scheme.ord_germToFunctionField_nonneg cov.fV hy
  have hinv : C.ord cov.x⁻¹ y = -C.ord cov.x y := Scheme.ord_inv (y : C) cov.x
  rw [coeff_poleDivisor]; omega

private lemma neg_nsmul_poleDivisor_sub_principal (cov : TwoChartCover C) (n : ℕ) :
    -(n • poleDivisor cov) -
        (WeilDivisor.OrderSystem.ofScheme C).principalDivisor
          (n • Additive.ofMul (Units.mk0 cov.x cov.hx)) =
      -(n • zeroDivisor cov) := by
  ext y
  simp only [WeilDivisor.coeff_sub, WeilDivisor.coeff_neg, WeilDivisor.coeff_nsmul,
    WeilDivisor.OrderSystem.coeff_principalDivisor, WeilDivisor.OrderSystem.ofScheme_ord,
    orderAt_apply, toMul_nsmul, toMul_ofMul, Units.val_pow_eq_pow_val, Units.val_mk0,
    coeff_poleDivisor, coeff_zeroDivisor, ord_pow_eq cov.x cov.hx n y]
  have h : max (C.ord cov.x y) 0 - max (-(C.ord cov.x y)) 0 = C.ord cov.x y := by omega
  nlinarith

omit [AlgebraicGeometry.IsNoetherian C] in
private lemma toRationalFunctions_app_mul (W : C.Opens) (a b : Γ(C, W)) :
    Scheme.Modules.Hom.app (Scheme.toRationalFunctions C) W (a * b) =
      a • Scheme.Modules.Hom.app (Scheme.toRationalFunctions C) W b := by
  apply (Scheme.rationalFunctionsSectionsEquiv C W).injective
  rw [Scheme.toRationalFunctionsRing_app, Scheme.rationalFunctionsSectionsEquiv_smul,
    Scheme.toRationalFunctionsRing_app]
  exact map_mul ((Scheme.toRationalFunctionsRing C).hom.app (op W)).hom a b

omit [AlgebraicGeometry.IsNoetherian C] in
private lemma toRationalFunctions_app_add (W : C.Opens) (a b : Γ(C, W)) :
    Scheme.Modules.Hom.app (Scheme.toRationalFunctions C) W (a + b) =
      Scheme.Modules.Hom.app (Scheme.toRationalFunctions C) W a +
        Scheme.Modules.Hom.app (Scheme.toRationalFunctions C) W b := by
  apply (Scheme.rationalFunctionsSectionsEquiv C W).injective
  rw [map_add, Scheme.toRationalFunctionsRing_app, Scheme.toRationalFunctionsRing_app,
    Scheme.toRationalFunctionsRing_app]
  exact map_add ((Scheme.toRationalFunctionsRing C).hom.app (op W)).hom a b

variable [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]

private def sheafNegPoleIsoNegZero (cov : TwoChartCover C) (n : ℕ) :
    sheaf (-(n • poleDivisor cov)) ≅ sheaf (-(n • zeroDivisor cov)) :=
  sheafMulIso (n • Additive.ofMul (Units.mk0 cov.x cov.hx)) (-(n • poleDivisor cov)) ≪≫
    eqToIso (congrArg sheaf (neg_nsmul_poleDivisor_sub_principal cov n))

/-- The unit section `1` of `sheaf (-(n • poleDivisor cov))` over `cov.U`. -/
private def unitSectionOnU (cov : TwoChartCover C) (n : ℕ) :
    Γ(sheaf (-(n • poleDivisor cov)), cov.U) :=
  sectionMk (Scheme.Modules.Hom.app (Scheme.toRationalFunctions C) cov.U (1 : Γ(C, cov.U)))
    (by
      rw [sections_congr (D := -(n • poleDivisor cov)) (E := 0) fun y hy ↦ by
        simp [coeff_poleDivisor_of_mem_U cov y hy]]
      exact toRationalFunctions_app_mem_sections le_rfl cov.U (1 : Γ(C, cov.U)))

private lemma sheafHomOfLE_unitSectionOnU (cov : TwoChartCover C) {n N : ℕ} (h : n ≤ N) :
    (sheafHomOfLE (neg_le_neg (nsmul_le_nsmul_left (poleDivisor_nonneg cov) h))).app cov.U
      (unitSectionOnU cov N) = unitSectionOnU cov n := by
  apply sheafι_app_injective _ cov.U
  have hcomp := congrArg (fun φ ↦ Scheme.Modules.Hom.app φ cov.U (unitSectionOnU cov N))
    (sheafHomOfLE_ι (neg_le_neg (nsmul_le_nsmul_left (poleDivisor_nonneg cov) h)))
  rw [Scheme.Modules.Hom.comp_app] at hcomp
  exact hcomp.trans (by
    dsimp only [unitSectionOnU]; rw [sheafι_app_sectionMk, sheafι_app_sectionMk])

/-- Every section of `sheaf (-(n • poleDivisor cov))` over `cov.U` is a `Γ(C, cov.U)`-multiple
of `unitSectionOnU cov n`. -/
private lemma exists_smul_unitSectionOnU (hdim : ∀ y : C, coheight y ≤ 1)
    (cov : TwoChartCover C) (n : ℕ) (a : Γ(sheaf (-(n • poleDivisor cov)), cov.U)) :
    ∃ r : Γ(C, cov.U), r • unitSectionOnU cov n = a := by
  let D : SchemeWeilDivisor C := -(n • poleDivisor cov)
  have ha : Scheme.Modules.Hom.app (sheafι D) cov.U a ∈
      sections (0 : SchemeWeilDivisor C) cov.U := by
    rw [sections_congr (D := 0) (E := D) fun y hy ↦ by
      simp [D, coeff_poleDivisor_of_mem_U cov y hy]]
    exact sheafι_app_mem D cov.U a
  obtain ⟨r, hr⟩ := (mem_sections_zero_iff (fun y _ ↦ hdim y) _).mp ha
  refine ⟨r, sheafι_app_injective D cov.U ?_⟩
  rw [Scheme.Modules.Hom.app_smul]
  dsimp only [unitSectionOnU]
  rw [sheafι_app_sectionMk, ← toRationalFunctions_app_mul, mul_one, hr]

/-- Given `s ∈ Γ(M, U)` and `t ∈ Γ(M, V)` with `t|_{U ⊓ V} = f_V^n • s|_{U ⊓ V}`,
there exists `φ : sheaf (-(n • poleDivisor cov)) ⟶ M` sending `unitSectionOnU cov n ↦ s`. -/
private lemma exists_homOfMatchingSections (hdim : ∀ y : C, coheight y ≤ 1)
    (cov : TwoChartCover C) {M : C.Modules} (n : ℕ) (s : Γ(M, cov.U)) (t : Γ(M, cov.V))
    (hmatch :
      M.presheaf.map (homOfLE (show cov.U ⊓ cov.V ≤ cov.V from inf_le_right)).op t =
        (C.presheaf.map
          (homOfLE (show cov.U ⊓ cov.V ≤ cov.V from inf_le_right)).op cov.fV) ^ n •
          M.presheaf.map (homOfLE (show cov.U ⊓ cov.V ≤ cov.U from inf_le_left)).op s) :
    ∃ φ : sheaf (-(n • poleDivisor cov)) ⟶ M, φ.app cov.U (unitSectionOnU cov n) = s := by
  have _ : Nonempty cov.U := cov.nonemptyU
  let D : SchemeWeilDivisor C := -(n • poleDivisor cov)
  have hregU : ∀ (W : C.Opens) (_ : W ≤ cov.U) (a : Γ(sheaf D, W)),
      ∃! r : Γ(C, W),
        Scheme.Modules.Hom.app (Scheme.toRationalFunctions C) W r =
          Scheme.Modules.Hom.app (sheafι D) W a := by
    intro W hWU a
    have ha : Scheme.Modules.Hom.app (sheafι D) W a ∈ sections (0 : SchemeWeilDivisor C) W := by
      rw [sections_congr (D := 0) (E := D) fun y hy ↦ by
        simp [D, coeff_poleDivisor_of_mem_U cov y (hWU hy)]]
      exact sheafι_app_mem D W a
    obtain ⟨r, hr⟩ := (mem_sections_zero_iff (fun y _ ↦ hdim y) _).mp ha
    exact ⟨r, hr, fun r' hr' ↦ Scheme.toRationalFunctions_app_injective W (hr'.trans hr.symm)⟩
  have hregV : ∀ (W : C.Opens) (_ : W ≤ cov.V) (a : Γ(sheaf D, W)),
      ∃! r : Γ(C, W),
        Scheme.Modules.Hom.app (Scheme.toRationalFunctions C) W r =
          Scheme.Modules.Hom.app (Scheme.rationalFunctionsMul C (cov.x ^ n)) W
            (Scheme.Modules.Hom.app (sheafι D) W a) := by
    intro W hWV a
    have ha : Scheme.Modules.Hom.app (Scheme.rationalFunctionsMul C (cov.x ^ n)) W
        (Scheme.Modules.Hom.app (sheafι D) W a) ∈ sections (0 : SchemeWeilDivisor C) W := by
      refine mem_sections.mpr fun y hy ↦ ?_
      have _ : Nonempty W := ⟨⟨y, hy⟩⟩
      rw [Scheme.rationalFunctionsEquiv_rationalFunctionsMul_app]
      by_cases h0 : Scheme.rationalFunctionsEquiv W (Scheme.Modules.Hom.app (sheafι D) W a) = 0
      · exact Or.inl (by rw [h0, mul_zero])
      · refine Or.inr ?_
        have hmem := (mem_sections.mp (sheafι_app_mem D W a) y hy).resolve_left h0
        have hord_pow : C.ord (cov.x ^ n) y = (n : ℤ) * C.ord cov.x y :=
          ord_pow_eq cov.x cov.hx n y
        have hD : WeilDivisor.coeff D y = (n : ℤ) * C.ord cov.x y := by
          simp [D, coeff_poleDivisor_of_mem_V cov y (hWV hy)]
        rw [Scheme.ord_mul (pow_ne_zero n cov.hx) h0, hord_pow, WeilDivisor.coeff_zero, neg_zero]
        rw [hD] at hmem; omega
    obtain ⟨r, hr⟩ := (mem_sections_zero_iff (fun y _ ↦ hdim y) _).mp ha
    exact ⟨r, hr, fun r' hr' ↦ Scheme.toRationalFunctions_app_injective W (hr'.trans hr.symm)⟩
  let rU (W : C.Opens) (hWU : W ≤ cov.U) (a : Γ(sheaf D, W)) : Γ(C, W) := (hregU W hWU a).choose
  have hrU (W : C.Opens) (hWU : W ≤ cov.U) (a : Γ(sheaf D, W)) :
      Scheme.Modules.Hom.app (Scheme.toRationalFunctions C) W (rU W hWU a) =
        Scheme.Modules.Hom.app (sheafι D) W a := (hregU W hWU a).choose_spec.1
  let rV (W : C.Opens) (hWV : W ≤ cov.V) (a : Γ(sheaf D, W)) : Γ(C, W) := (hregV W hWV a).choose
  have hrV (W : C.Opens) (hWV : W ≤ cov.V) (a : Γ(sheaf D, W)) :
      Scheme.Modules.Hom.app (Scheme.toRationalFunctions C) W (rV W hWV a) =
        Scheme.Modules.Hom.app (Scheme.rationalFunctionsMul C (cov.x ^ n)) W
          (Scheme.Modules.Hom.app (sheafι D) W a) := (hregV W hWV a).choose_spec.1
  have hrUV : ∀ (W : C.Opens) (hWUV : W ≤ cov.U ⊓ cov.V) (a : Γ(sheaf D, W)),
      rV W (hWUV.trans inf_le_right) a =
        (C.presheaf.map (homOfLE (hWUV.trans inf_le_left)).op cov.fU) ^ n *
          rU W (hWUV.trans inf_le_left) a := by
    intro W hWUV a
    rcases isEmpty_or_nonempty W with hEmpty | hNonempty
    · have hbot : W = ⊥ := by ext z; simpa using fun hz ↦ hEmpty.elim ⟨z, hz⟩
      subst hbot; exact Subsingleton.elim _ _
    · apply Scheme.toRationalFunctions_app_injective W
      apply (Scheme.rationalFunctionsEquiv W).injective
      rw [hrV W (hWUV.trans inf_le_right), Scheme.rationalFunctionsEquiv_rationalFunctionsMul_app,
        ← hrU W (hWUV.trans inf_le_left),
        Scheme.rationalFunctionsEquiv_toRationalFunctions_app,
        Scheme.rationalFunctionsEquiv_toRationalFunctions_app, map_mul, map_pow,
        C.presheaf.germ_res_apply (homOfLE (hWUV.trans inf_le_left)) _ _ cov.fU, cov.germ_fU]
  have hrU_res {W₁ W₂ : C.Opens} (h₁ : W₁ ≤ cov.U) (h₂ : W₂ ≤ cov.U)
      (i : W₁ ⟶ W₂) (a : Γ(sheaf D, W₂)) :
      rU W₁ h₁ ((sheaf D).presheaf.map i.op a) = C.presheaf.map i.op (rU W₂ h₂ a) := by
    apply Scheme.toRationalFunctions_app_injective W₁
    rw [hrU W₁ h₁]
    have hnat1 := (Scheme.toRationalFunctions C).mapPresheaf.naturality_apply i.op (rU W₂ h₂ a)
    have hnat2 := (sheafι D).mapPresheaf.naturality_apply i.op a
    exact (hnat2.trans (congrArg _ (hrU W₂ h₂ a).symm)).trans hnat1.symm
  have hrV_res {W₁ W₂ : C.Opens} (h₁ : W₁ ≤ cov.V) (h₂ : W₂ ≤ cov.V)
      (i : W₁ ⟶ W₂) (a : Γ(sheaf D, W₂)) :
      rV W₁ h₁ ((sheaf D).presheaf.map i.op a) = C.presheaf.map i.op (rV W₂ h₂ a) := by
    apply Scheme.toRationalFunctions_app_injective W₁
    rw [hrV W₁ h₁]
    have hnat1 := (Scheme.toRationalFunctions C).mapPresheaf.naturality_apply i.op (rV W₂ h₂ a)
    have hnat2 := (sheafι D).mapPresheaf.naturality_apply i.op a
    have hnat3 := (Scheme.rationalFunctionsMul C (cov.x ^ n)).mapPresheaf.naturality_apply i.op
      (Scheme.Modules.Hom.app (sheafι D) W₂ a)
    exact (congrArg _ hnat2 |>.trans
      (hnat3.trans (congrArg _ (hrV W₂ h₂ a).symm))).trans hnat1.symm
  have hglue : ∀ (W : C.Opens) (a : Γ(sheaf D, W)),
      ∃! m : Γ(M, W),
        M.presheaf.map (homOfLE (show W ⊓ cov.U ≤ W from inf_le_left)).op m =
          rU (W ⊓ cov.U) inf_le_right ((sheaf D).presheaf.map (homOfLE inf_le_left).op a) •
            M.presheaf.map (homOfLE inf_le_right).op s ∧
        M.presheaf.map (homOfLE (show W ⊓ cov.V ≤ W from inf_le_left)).op m =
          rV (W ⊓ cov.V) inf_le_right ((sheaf D).presheaf.map (homOfLE inf_le_left).op a) •
            M.presheaf.map (homOfLE inf_le_right).op t := by
    intro W a
    refine existsUnique_gluing_two M (cov.cover ▸ le_top) _ _ ?_
    let W₀ : C.Opens := W ⊓ (cov.U ⊓ cov.V)
    have hW₀UV : W₀ ≤ cov.U ⊓ cov.V := inf_le_right
    have hW₀U : W₀ ≤ W ⊓ cov.U := inf_le_inf_left W inf_le_left
    have hW₀V : W₀ ≤ W ⊓ cov.V := inf_le_inf_left W inf_le_right
    rw [M.map_smul, M.map_smul,
      ← hrU_res (hW₀UV.trans inf_le_left) inf_le_right (homOfLE hW₀U),
      ← hrV_res (hW₀UV.trans inf_le_right) inf_le_right (homOfLE hW₀V)]
    simp only [← (sheaf D).presheaf.map_comp_apply, ← M.presheaf.map_comp_apply]
    let a₀ : Γ(sheaf D, W₀) := (sheaf D).presheaf.map (homOfLE (inf_le_left : W₀ ≤ W)).op a
    have hmatchW₀ := congrArg (M.presheaf.map (homOfLE hW₀UV).op) hmatch
    rw [M.map_smul] at hmatchW₀
    simp only [← M.presheaf.map_comp_apply, map_pow, ← C.presheaf.map_comp_apply] at hmatchW₀
    change M.presheaf.map (homOfLE (hW₀UV.trans inf_le_right)).op t =
      (C.presheaf.map (homOfLE (hW₀UV.trans inf_le_right)).op cov.fV) ^ n •
        M.presheaf.map (homOfLE (hW₀UV.trans inf_le_left)).op s at hmatchW₀
    have hmulW₀ := congrArg (C.presheaf.map (homOfLE hW₀UV).op) cov.mul_eq_one
    rw [map_mul, map_one] at hmulW₀; simp only [← C.presheaf.map_comp_apply] at hmulW₀
    change C.presheaf.map (homOfLE (hW₀UV.trans inf_le_left)).op cov.fU *
      C.presheaf.map (homOfLE (hW₀UV.trans inf_le_right)).op cov.fV = 1 at hmulW₀
    change rU W₀ (hW₀UV.trans inf_le_left) a₀ •
        M.presheaf.map (homOfLE (hW₀UV.trans inf_le_left)).op s =
      rV W₀ (hW₀UV.trans inf_le_right) a₀ •
        M.presheaf.map (homOfLE (hW₀UV.trans inf_le_right)).op t
    rw [hrUV W₀ hW₀UV a₀, hmatchW₀, smul_smul]
    congr 1
    rw [mul_comm _ (rU W₀ (hW₀UV.trans inf_le_left) a₀), mul_assoc, ← mul_pow, hmulW₀,
      one_pow, mul_one]
  let f (W : C.Opens) (a : Γ(sheaf D, W)) : Γ(M, W) := (hglue W a).choose
  have hfU (W : C.Opens) (a : Γ(sheaf D, W)) :
      M.presheaf.map (homOfLE (show W ⊓ cov.U ≤ W from inf_le_left)).op (f W a) =
        rU (W ⊓ cov.U) inf_le_right ((sheaf D).presheaf.map (homOfLE inf_le_left).op a) •
          M.presheaf.map (homOfLE inf_le_right).op s := (hglue W a).choose_spec.1.1
  have hfV (W : C.Opens) (a : Γ(sheaf D, W)) :
      M.presheaf.map (homOfLE (show W ⊓ cov.V ≤ W from inf_le_left)).op (f W a) =
        rV (W ⊓ cov.V) inf_le_right ((sheaf D).presheaf.map (homOfLE inf_le_left).op a) •
          M.presheaf.map (homOfLE inf_le_right).op t := (hglue W a).choose_spec.1.2
  have hf_add (W : C.Opens) (a b : Γ(sheaf D, W)) : f W (a + b) = f W a + f W b := by
    refine eq_of_locally_eq_two M (cov.cover ▸ le_top) _ _ ?_ ?_
    · rw [map_add, hfU, hfU, hfU, ← add_smul, map_add]; congr 1
      apply Scheme.toRationalFunctions_app_injective (W ⊓ cov.U)
      rw [hrU _ inf_le_right, toRationalFunctions_app_add, hrU _ inf_le_right, hrU _ inf_le_right,
        map_add]
    · rw [map_add, hfV, hfV, hfV, ← add_smul, map_add]; congr 1
      apply Scheme.toRationalFunctions_app_injective (W ⊓ cov.V)
      rw [hrV _ inf_le_right, toRationalFunctions_app_add, hrV _ inf_le_right, hrV _ inf_le_right,
        map_add, map_add]
  have hf_smul (W : C.Opens) (c : Γ(C, W)) (a : Γ(sheaf D, W)) : f W (c • a) = c • f W a := by
    refine eq_of_locally_eq_two M (cov.cover ▸ le_top) _ _ ?_ ?_
    · rw [M.map_smul, hfU, hfU, smul_smul, (sheaf D).map_smul]; congr 1
      apply Scheme.toRationalFunctions_app_injective (W ⊓ cov.U)
      rw [hrU _ inf_le_right, toRationalFunctions_app_mul, hrU _ inf_le_right,
        Scheme.Modules.Hom.app_smul]
    · rw [M.map_smul, hfV, hfV, smul_smul, (sheaf D).map_smul]; congr 1
      apply Scheme.toRationalFunctions_app_injective (W ⊓ cov.V)
      rw [hrV _ inf_le_right, toRationalFunctions_app_mul, hrV _ inf_le_right,
        Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul]
  have hf_nat {W₁ W₂ : C.Opens} (i : W₁ ⟶ W₂) (a : Γ(sheaf D, W₂)) :
      f W₁ ((sheaf D).presheaf.map i.op a) = M.presheaf.map i.op (f W₂ a) := by
    refine eq_of_locally_eq_two M (cov.cover ▸ le_top) _ _ ?_ ?_
    · rw [hfU]
      have hle : W₁ ⊓ cov.U ≤ W₂ ⊓ cov.U := inf_le_inf_right cov.U i.le
      have h1 := congrArg (M.presheaf.map (homOfLE hle).op) (hfU W₂ a)
      rw [M.map_smul] at h1; simp only [← M.presheaf.map_comp_apply] at h1 ⊢
      have ha : (sheaf D).presheaf.map (homOfLE (show W₁ ⊓ cov.U ≤ W₁ from inf_le_left)).op
            ((sheaf D).presheaf.map i.op a) =
          (sheaf D).presheaf.map (homOfLE hle).op ((sheaf D).presheaf.map
            (homOfLE (show W₂ ⊓ cov.U ≤ W₂ from inf_le_left)).op a) := by
        simp only [← (sheaf D).presheaf.map_comp_apply]; rfl
      rw [ha, hrU_res inf_le_right inf_le_right (homOfLE hle)]; exact h1.symm
    · rw [hfV]
      have hle : W₁ ⊓ cov.V ≤ W₂ ⊓ cov.V := inf_le_inf_right cov.V i.le
      have h1 := congrArg (M.presheaf.map (homOfLE hle).op) (hfV W₂ a)
      rw [M.map_smul] at h1; simp only [← M.presheaf.map_comp_apply] at h1 ⊢
      have ha : (sheaf D).presheaf.map (homOfLE (show W₁ ⊓ cov.V ≤ W₁ from inf_le_left)).op
            ((sheaf D).presheaf.map i.op a) =
          (sheaf D).presheaf.map (homOfLE hle).op ((sheaf D).presheaf.map
            (homOfLE (show W₂ ⊓ cov.V ≤ W₂ from inf_le_left)).op a) := by
        simp only [← (sheaf D).presheaf.map_comp_apply]; rfl
      rw [ha, hrV_res inf_le_right inf_le_right (homOfLE hle)]; exact h1.symm
  let φ : sheaf D ⟶ M := ⟨PresheafOfModules.homMk
    { app := fun W ↦ AddCommGrpCat.ofHom
        { toFun := f W.unop
          map_zero' := by
            have h0 := hf_smul W.unop 0 0
            rw [zero_smul, zero_smul] at h0; exact h0
          map_add' := hf_add W.unop }
      naturality := fun {W₂ W₁} i ↦ by ext a; exact hf_nat i.unop a }
    (fun W c a ↦ hf_smul W.unop c a)⟩
  refine ⟨φ, ?_⟩
  have hUeq : cov.U ⊓ cov.U = cov.U := inf_idem _
  have hr1 : rU (cov.U ⊓ cov.U) inf_le_right
      ((sheaf D).presheaf.map (homOfLE inf_le_left).op (unitSectionOnU cov n)) = 1 := by
    apply Scheme.toRationalFunctions_app_injective (cov.U ⊓ cov.U)
    rw [hrU (cov.U ⊓ cov.U) inf_le_right]
    let iUU : cov.U ⊓ cov.U ⟶ cov.U := homOfLE inf_le_left
    have hnat1 : Scheme.Modules.Hom.app (sheafι D) (cov.U ⊓ cov.U)
          ((sheaf D).presheaf.map iUU.op (unitSectionOnU cov n)) =
        (Scheme.rationalFunctions C).presheaf.map iUU.op
          (Scheme.Modules.Hom.app (sheafι D) cov.U (unitSectionOnU cov n)) :=
      (sheafι D).mapPresheaf.naturality_apply iUU.op (unitSectionOnU cov n)
    have hnat2 : Scheme.Modules.Hom.app (Scheme.toRationalFunctions C) (cov.U ⊓ cov.U)
          (C.presheaf.map iUU.op (1 : Γ(C, cov.U))) =
        (Scheme.rationalFunctions C).presheaf.map iUU.op
          (Scheme.Modules.Hom.app (Scheme.toRationalFunctions C) cov.U (1 : Γ(C, cov.U))) :=
      (Scheme.toRationalFunctions C).mapPresheaf.naturality_apply iUU.op (1 : Γ(C, cov.U))
    rw [hnat1]; dsimp only [unitSectionOnU]; rw [sheafι_app_sectionMk, ← hnat2, map_one]
  have hres : M.presheaf.map (homOfLE (show cov.U ⊓ cov.U ≤ cov.U from inf_le_left)).op
      (φ.app cov.U (unitSectionOnU cov n)) =
    M.presheaf.map (homOfLE (show cov.U ⊓ cov.U ≤ cov.U from inf_le_left)).op s := by
    change M.presheaf.map (homOfLE inf_le_left).op (f cov.U (unitSectionOnU cov n)) = _
    rw [hfU, hr1, one_smul]
  have hinj : Function.Injective
      (M.presheaf.map (homOfLE (show cov.U ⊓ cov.U ≤ cov.U from inf_le_left)).op) :=
    (ConcreteCategory.bijective_of_isIso (M.presheaf.mapIso (eqToIso hUeq).op).hom).1
  exact hinj hres

/-- Any section `s ∈ Γ(M, cov.U)` of a quasi-coherent `𝒪_C`-module extends to a morphism
`sheaf (-(n • poleDivisor cov)) ⟶ M` sending `unitSectionOnU cov n ↦ s`. -/
private lemma exists_hom_of_section_U (hdim : ∀ y : C, coheight y ≤ 1)
    (cov : TwoChartCover C) {M : C.Modules} [M.IsQuasicoherent] (s : Γ(M, cov.U)) :
    ∃ (n : ℕ) (φ : sheaf (-(n • poleDivisor cov)) ⟶ M),
      φ.app cov.U (unitSectionOnU cov n) = s := by
  let sUV := M.presheaf.map (homOfLE (show cov.U ⊓ cov.V ≤ cov.U from inf_le_left)).op s
  obtain ⟨n, t, ht⟩ :=
    M.exists_pow_smul_eq_map cov.isAffineV cov.fV cov.basicOpen_fV inf_le_right sUV
  obtain ⟨φ, hφ⟩ := exists_homOfMatchingSections hdim cov n s t ht.symm; exact ⟨n, φ, hφ⟩

end DivisorExtension

/-! ### Section 5: Epimorphisms, two-term presentations, and rank-`r` monomorphisms -/

section Resolutions

/-- If `N` is a quasi-coherent `𝒪_X`-module and `φ : M ⟶ N` is surjective on sections over
two affine opens covering `X`, then `φ` is an epimorphism. -/
private lemma epi_of_surjective_on_two_affine_cover {X : Scheme.{u}} {M N : X.Modules}
    [N.IsQuasicoherent] {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    (φ : M ⟶ N) (hφU : Function.Surjective (φ.app U)) (hφV : Function.Surjective (φ.app V)) :
    Epi φ := by
  have hbasic : ∀ {A : X.Opens} (hA : IsAffineOpen A),
      Function.Surjective (φ.app A) → ∀ (g : Γ(X, A)),
      Function.Surjective (φ.app (X.basicOpen g)) := by
    intro A hA hφA g t
    obtain ⟨n, y, hy⟩ := N.exists_pow_smul_eq_map hA g rfl (X.basicOpen_le g) t
    obtain ⟨z, hz⟩ := hφA y
    have hu_isUnit : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le g)).op g ^ n) :=
      (X.toRingedSpace.isUnit_res_basicOpen g).pow n
    obtain ⟨u, hu⟩ := hu_isUnit
    refine ⟨((u⁻¹ : Γ(X, X.basicOpen g)ˣ) : Γ(X, X.basicOpen g)) •
      M.presheaf.map (homOfLE (X.basicOpen_le g)).op z, ?_⟩
    have hnat : φ.app (X.basicOpen g) (M.presheaf.map (homOfLE (X.basicOpen_le g)).op z) =
        N.presheaf.map (homOfLE (X.basicOpen_le g)).op (φ.app A z) :=
      φ.mapPresheaf.naturality_apply (homOfLE (X.basicOpen_le g)).op z
    rw [Scheme.Modules.Hom.app_smul, hnat, hz, ← hy, smul_smul, ← hu, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_smul]
  have _ : Sheaf.IsLocallySurjective ((Scheme.Modules.toSheaf X).map φ) := by
    constructor
    intro W s x hxW
    have hxUV : x ∈ U ∨ x ∈ V := by
      have : x ∈ (U ⊔ V : X.Opens) := by rw [hUV]; trivial
      exact this
    rcases hxUV with hxU | hxV
    · obtain ⟨g, hgW, hxg⟩ := hU.exists_basicOpen_le ⟨x, hxW⟩ hxU
      obtain ⟨t, ht⟩ := hbasic hU hφU g (N.presheaf.map (homOfLE hgW).op s)
      exact ⟨X.basicOpen g, homOfLE hgW, ⟨t, ht⟩, hxg⟩
    · obtain ⟨g, hgW, hxg⟩ := hV.exists_basicOpen_le ⟨x, hxW⟩ hxV
      obtain ⟨t, ht⟩ := hbasic hV hφV g (N.presheaf.map (homOfLE hgW).op s)
      exact ⟨X.basicOpen g, homOfLE hgW, ⟨t, ht⟩, hxg⟩
  exact (Scheme.Modules.toSheaf X).epi_of_epi_map (Sheaf.epi_of_isLocallySurjective _)

/-- Every quasi-coherent `𝒪_C`-module of finite type on a regular proper integral curve admits
an epimorphism from `iterBiprod m 𝒪_C(D)` for a single divisor line bundle `𝒪_C(D)`. -/
theorem exists_epi_iterBiprod (K : Type u) [Field K] (C : Scheme.{u})
    [C.Over (Spec (.of K))] [C.IsCurveOver K]
    [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]
    (M : C.Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    let _ : IsNoetherian C := Scheme.IsCurveOver.isNoetherian K C
    ∃ (D : SchemeWeilDivisor C) (m : ℕ)
      (π : (iterBiprod m (toInvertibleSheaf (Scheme.IsCurveOver.coheight_le_one (k := K))
        D)).obj.obj ⟶ M),
      Epi π := by
  let _ : IsNoetherian C := Scheme.IsCurveOver.isNoetherian K C
  have hdim : ∀ y : C, coheight y ≤ 1 := Scheme.IsCurveOver.coheight_le_one (k := K)
  obtain ⟨cov⟩ := exists_twoChartCover K C
  have hfinU : Module.Finite Γ(C, cov.U) Γ(M, cov.U) :=
    M.finite_sections_of_isAffineOpen cov.U cov.isAffineU
  have hfinV : Module.Finite Γ(C, cov.V) Γ(M, cov.V) :=
    M.finite_sections_of_isAffineOpen cov.V cov.isAffineV
  obtain ⟨sU, hsU⟩ := Module.Finite.fg_top (R := Γ(C, cov.U)) (M := Γ(M, cov.U))
  obtain ⟨sV, hsV⟩ := Module.Finite.fg_top (R := Γ(C, cov.V)) (M := Γ(M, cov.V))
  let mU : ℕ := sU.card
  let mV : ℕ := sV.card
  let genU : Fin mU → Γ(M, cov.U) := fun i ↦ (sU.equivFin.symm i).1
  let genV : Fin mV → Γ(M, cov.V) := fun j ↦ (sV.equivFin.symm j).1
  have hspanU : Submodule.span Γ(C, cov.U) (Set.range genU) = ⊤ := by
    rw [← hsU]; congr 1; ext x; simp only [Set.mem_range, Finset.mem_coe, genU]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (sU.equivFin.symm i).2,
      fun hx ↦ ⟨sU.equivFin ⟨x, hx⟩, by simp⟩⟩
  have hspanV : Submodule.span Γ(C, cov.V) (Set.range genV) = ⊤ := by
    rw [← hsV]; congr 1; ext x; simp only [Set.mem_range, Finset.mem_coe, genV]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (sV.equivFin.symm j).2,
      fun hx ↦ ⟨sV.equivFin ⟨x, hx⟩, by simp⟩⟩
  have hexU (i : Fin mU) := exists_hom_of_section_U hdim cov (genU i)
  have hexV (j : Fin mV) := exists_hom_of_section_U hdim cov.swap (genV j)
  let nU : Fin mU → ℕ := fun i ↦ (hexU i).choose
  let φU : ∀ i : Fin mU, sheaf (-(nU i • poleDivisor cov)) ⟶ M :=
    fun i ↦ (hexU i).choose_spec.choose
  have hφU : ∀ i : Fin mU, (φU i).app cov.U (unitSectionOnU cov (nU i)) = genU i :=
    fun i ↦ (hexU i).choose_spec.choose_spec
  let nV : Fin mV → ℕ := fun j ↦ (hexV j).choose
  let φV : ∀ j : Fin mV, sheaf (-(nV j • poleDivisor cov.swap)) ⟶ M :=
    fun j ↦ (hexV j).choose_spec.choose
  have hφV : ∀ j : Fin mV, (φV j).app cov.V (unitSectionOnU cov.swap (nV j)) = genV j :=
    fun j ↦ (hexV j).choose_spec.choose_spec
  let N : ℕ := max (Finset.univ.sup nU) (Finset.univ.sup nV)
  have hnU (i : Fin mU) : nU i ≤ N := (Finset.le_sup (Finset.mem_univ i)).trans (le_max_left _ _)
  have hnV (j : Fin mV) : nV j ≤ N := (Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _)
  let D : SchemeWeilDivisor C := -(N • poleDivisor cov)
  let L : InvertibleSheaf C := toInvertibleSheaf hdim D
  have hL : L.obj = sheaf D := toInvertibleSheaf_obj hdim D
  let eL : L.obj ≅ sheaf D := eqToIso hL
  let eSwap : sheaf (-(N • zeroDivisor cov)) ≅ sheaf (-(N • poleDivisor cov.swap)) :=
    eqToIso (congrArg (fun E ↦ sheaf (-(N • E))) (poleDivisor_swap cov).symm)
  let ψU (i : Fin mU) : L.obj ⟶ M :=
    eL.hom ≫
      sheafHomOfLE (neg_le_neg (nsmul_le_nsmul_left (poleDivisor_nonneg cov) (hnU i))) ≫ φU i
  let ψV (j : Fin mV) : L.obj ⟶ M :=
    eL.hom ≫ (sheafNegPoleIsoNegZero cov N).hom ≫ eSwap.hom ≫
      sheafHomOfLE (neg_le_neg (nsmul_le_nsmul_left (poleDivisor_nonneg cov.swap) (hnV j))) ≫
      φV j
  let ψ : Fin (mU + mV) → (L.obj ⟶ M) := Fin.addCases ψU ψV
  let π : (iterBiprod (mU + mV) L).obj.obj ⟶ M := iterBiprodHom ψ
  refine ⟨D, mU + mV, π, epi_of_surjective_on_two_affine_cover cov.isAffineU cov.isAffineV
    cov.cover π ?_ ?_⟩
  · let fU : Γ((iterBiprod (mU + mV) L).obj.obj, cov.U) →ₗ[Γ(C, cov.U)] Γ(M, cov.U) :=
      ((Scheme.Modules.sectionsFunctor cov.U).map π).hom
    change Function.Surjective fU
    rw [← LinearMap.range_eq_top]
    refine le_antisymm le_top (hspanU ▸ Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    let a : Γ(L.obj, cov.U) := eL.inv.app cov.U (unitSectionOnU cov N)
    let s : Γ((iterBiprod (mU + mV) L).obj.obj, cov.U) :=
      (iterBiprodSectionsEquiv (mU + mV) L cov.U).symm
        (Pi.single (Fin.castAdd mV i) a)
    refine ⟨s, ?_⟩
    change π.app cov.U s = genU i
    rw [iterBiprodHom_app, LinearEquiv.apply_symm_apply, Finset.sum_eq_single (Fin.castAdd mV i)]
    · rw [Pi.single_eq_same, show ψ (Fin.castAdd mV i) = ψU i from Fin.addCases_left i]
      change (φU i).app cov.U
          ((sheafHomOfLE _).app cov.U ((eL.inv ≫ eL.hom).app cov.U (unitSectionOnU cov N))) =
        genU i
      rw [Iso.inv_hom_id, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply,
        sheafHomOfLE_unitSectionOnU cov (hnU i), hφU i]
    · intro k _ hk; rw [Pi.single_eq_of_ne hk, map_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · let fV : Γ((iterBiprod (mU + mV) L).obj.obj, cov.V) →ₗ[Γ(C, cov.V)] Γ(M, cov.V) :=
      ((Scheme.Modules.sectionsFunctor cov.V).map π).hom
    change Function.Surjective fV
    rw [← LinearMap.range_eq_top]
    refine le_antisymm le_top (hspanV ▸ Submodule.span_le.mpr ?_)
    rintro _ ⟨j, rfl⟩
    let isoV : L.obj ≅ sheaf (-(N • poleDivisor cov.swap)) :=
      eL ≪≫ sheafNegPoleIsoNegZero cov N ≪≫ eSwap
    let a : Γ(L.obj, cov.V) := isoV.inv.app cov.V (unitSectionOnU cov.swap N)
    let s : Γ((iterBiprod (mU + mV) L).obj.obj, cov.V) :=
      (iterBiprodSectionsEquiv (mU + mV) L cov.V).symm
        (Pi.single (Fin.natAdd mU j) a)
    refine ⟨s, ?_⟩
    change π.app cov.V s = genV j
    rw [iterBiprodHom_app, LinearEquiv.apply_symm_apply, Finset.sum_eq_single (Fin.natAdd mU j)]
    · rw [Pi.single_eq_same, show ψ (Fin.natAdd mU j) = ψV j from Fin.addCases_right j]
      have hcomp : isoV.inv ≫ ψV j =
          sheafHomOfLE
              (neg_le_neg (nsmul_le_nsmul_left (poleDivisor_nonneg cov.swap) (hnV j))) ≫
            φV j := by
        simp only [ψV, isoV, Iso.trans_inv, Category.assoc, Iso.inv_hom_id_assoc]
      change (isoV.inv ≫ ψV j).app cov.V (unitSectionOnU cov.swap N) = genV j
      rw [hcomp]
      change (φV j).app cov.swap.U
        ((sheafHomOfLE _).app cov.swap.U (unitSectionOnU cov.swap N)) = genV j
      rw [sheafHomOfLE_unitSectionOnU cov.swap (hnV j)]
      exact hφV j
    · intro k _ hk; rw [Pi.single_eq_of_ne hk, map_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Every finitely presented `𝒪_C`-module on a regular proper integral curve admits a two-term
presentation by iterated biproducts of divisor line bundles. -/
theorem exists_two_term_presentation_iterBiprod (K : Type u) [Field K] (C : Scheme.{u})
    [C.Over (Spec (.of K))] [C.IsCurveOver K]
    [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]
    (M : C.Modules) [M.IsFinitePresentation] :
    let _ : IsNoetherian C := Scheme.IsCurveOver.isNoetherian K C
    ∃ (D₁ D₀ : SchemeWeilDivisor C) (m₁ m₀ : ℕ)
      (β : (iterBiprod m₀ (toInvertibleSheaf (Scheme.IsCurveOver.coheight_le_one (k := K))
        D₀)).obj.obj ⟶ M)
      (γ : (iterBiprod m₁ (toInvertibleSheaf (Scheme.IsCurveOver.coheight_le_one (k := K))
        D₁)).obj.obj ⟶ kernel β),
      Epi β ∧ Epi γ := by
  let _ : IsNoetherian C := Scheme.IsCurveOver.isNoetherian K C
  have _ : M.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation M
  have _ : M.IsFiniteType := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation M
  obtain ⟨D₀, m₀, β, hβ⟩ := exists_epi_iterBiprod K C M
  let P₀ := iterBiprod m₀ (toInvertibleSheaf (Scheme.IsCurveOver.coheight_le_one (k := K)) D₀)
  have _ : P₀.obj.obj.IsQuasicoherent :=
    SheafOfModules.instIsQuasicoherentOfIsFinitePresentation P₀.obj.obj
  have _ : (kernel β).IsQuasicoherent := Scheme.Modules.isQuasicoherent_kernel β
  have _ : (kernel β).IsFiniteType := Scheme.Modules.isFiniteType_kernel_of_epi β
  obtain ⟨D₁, m₁, γ, hγ⟩ := exists_epi_iterBiprod K C (kernel β)
  exact ⟨D₁, D₀, m₁, m₀, β, γ, hβ, hγ⟩

/-- Every constant-rank `r` finite locally free sheaf `E` on a regular proper integral curve
admits a monomorphism `iterBiprod r 𝒪_C(D) ↪ E`. -/
theorem exists_mono_iterBiprod_of_fixedRank (K : Type u) [Field K] (C : Scheme.{u})
    [C.Over (Spec (.of K))] [C.IsCurveOver K]
    [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]
    {r : ℕ} (E : FiniteLocallyFreeSheaf.FixedRank C r) :
    let _ : IsNoetherian C := Scheme.IsCurveOver.isNoetherian K C
    ∃ (D : SchemeWeilDivisor C)
      (φ : (iterBiprod r (toInvertibleSheaf (Scheme.IsCurveOver.coheight_le_one (k := K))
        D)).obj.obj ⟶ E.obj.obj),
      Mono φ := by
  let _ : IsNoetherian C := Scheme.IsCurveOver.isNoetherian K C
  have hdim : ∀ y : C, coheight y ≤ 1 := Scheme.IsCurveOver.coheight_le_one (k := K)
  cases r with
  | zero =>
    refine ⟨0, 0, ⟨fun g₁ g₂ _ ↦ (isZero_fixedRank_free_zero C).eq_of_tgt g₁ g₂⟩⟩
  | succ r =>
    obtain ⟨cov⟩ := exists_twoChartCover K C
    have _ : Nonempty cov.U := cov.nonemptyU
    have _ : IsDomain Γ(C, cov.U) := IsIntegral.component_integral cov.U
    have _ : IsOpenImmersion cov.isAffineU.fromSpec := cov.isAffineU.isOpenImmersion_fromSpec
    let R := Γ(C, cov.U)
    let p : Spec Γ(C, cov.U) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R)
    let q : PrimeSpectrum R := p
    let S : Submonoid R := q.asIdeal.primeCompl
    let K₀ := Localization.AtPrime q.asIdeal
    have hS : S ≤ nonZeroDivisors R := fun a ha ↦ (mem_nonZeroDivisors_iff_ne_zero).mpr ha
    obtain ⟨_, _, hrk⟩ :=
      FiniteLocallyFreeSheaf.FixedRank.free_finite_finrank_localized_restrict cov.isAffineU E p
    let M_E := Γ(E.obj.obj, cov.U)
    let N_E := LocalizedModule S M_E
    let eSec : M_E ≃ₗ[R] (moduleSpecΓFunctor (R := Γ(C, cov.U))).obj
        ((Scheme.Modules.restrictFunctor cov.isAffineU.fromSpec).obj E.obj.obj) :=
      E.obj.obj.fromSpecSectionsEquiv cov.isAffineU
    let eLoc : N_E ≃ₗ[K₀] LocalizedModule S ((moduleSpecΓFunctor (R := Γ(C, cov.U))).obj
        ((Scheme.Modules.restrictFunctor cov.isAffineU.fromSpec).obj E.obj.obj)) :=
      IsLocalizedModule.mapEquiv S (LocalizedModule.mkLinearMap S M_E)
        (LocalizedModule.mkLinearMap S _) K₀ eSec
    have _ : Module.Free K₀ N_E := Module.Free.of_equiv eLoc.symm
    have _ : Module.Finite K₀ N_E := Module.Finite.equiv eLoc.symm
    have hrk_E : Module.finrank K₀ N_E = r + 1 := by rw [eLoc.finrank_eq, hrk]
    have hcard : Fintype.card (Module.Free.ChooseBasisIndex K₀ N_E) = r + 1 := by
      rw [← Module.finrank_eq_card_chooseBasisIndex, hrk_E]
    let b : Module.Basis (Fin (r + 1)) K₀ N_E :=
      (Module.Free.chooseBasis K₀ N_E).reindex (Fintype.equivFinOfCardEq hcard)
    have hsurj (i : Fin (r + 1)) :=
      IsLocalizedModule.surj S (LocalizedModule.mkLinearMap S M_E) (b i)
    let m : Fin (r + 1) → M_E := fun i ↦ (hsurj i).choose.1
    let d : Fin (r + 1) → S := fun i ↦ (hsurj i).choose.2
    have hmd (i : Fin (r + 1)) : (d i : R) • b i = LocalizedModule.mkLinearMap S M_E (m i) :=
      (hsurj i).choose_spec
    have hli : LinearIndependent K₀ (fun i ↦ LocalizedModule.mkLinearMap S M_E (m i)) := by
      let b' := b.unitsSMul (fun i ↦ (IsLocalization.map_units K₀ (d i)).unit)
      have hb' :
          (fun i ↦ LocalizedModule.mkLinearMap S M_E (m i)) = (b' : Fin (r + 1) → N_E) := by
        funext i
        rw [Module.Basis.unitsSMul_apply]
        change LocalizedModule.mkLinearMap S M_E (m i) = (algebraMap R K₀ (d i)) • b i
        rw [algebraMap_smul, hmd i]
      rw [hb']; exact b'.linearIndependent
    have _ : E.obj.obj.IsQuasicoherent :=
      SheafOfModules.instIsQuasicoherentOfIsFinitePresentation E.obj.obj
    have hex (i : Fin (r + 1)) := exists_hom_of_section_U hdim cov (m i)
    let n : Fin (r + 1) → ℕ := fun i ↦ (hex i).choose
    let ψ₀ : ∀ i : Fin (r + 1), sheaf (-(n i • poleDivisor cov)) ⟶ E.obj.obj :=
      fun i ↦ (hex i).choose_spec.choose
    have hψ₀ : ∀ i : Fin (r + 1), (ψ₀ i).app cov.U (unitSectionOnU cov (n i)) = m i :=
      fun i ↦ (hex i).choose_spec.choose_spec
    let N₀ : ℕ := Finset.univ.sup n
    have hn (i : Fin (r + 1)) : n i ≤ N₀ := Finset.le_sup (Finset.mem_univ i)
    let D : SchemeWeilDivisor C := -(N₀ • poleDivisor cov)
    let L : InvertibleSheaf C := toInvertibleSheaf hdim D
    let eL : L.obj ≅ sheaf D := eqToIso (toInvertibleSheaf_obj hdim D)
    let ψ (i : Fin (r + 1)) : L.obj ⟶ E.obj.obj :=
      eL.hom ≫
        sheafHomOfLE (neg_le_neg (nsmul_le_nsmul_left (poleDivisor_nonneg cov) (hn i))) ≫ ψ₀ i
    let F := iterBiprod (r + 1) L
    have _ : F.obj.obj.IsQuasicoherent :=
      SheafOfModules.instIsQuasicoherentOfIsFinitePresentation F.obj.obj
    let φ : F.obj.obj ⟶ E.obj.obj := iterBiprodHom ψ
    have hinjU : Function.Injective (φ.app cov.U) := by
      rw [injective_iff_map_eq_zero]
      intro s hs
      have hsec (i : Fin (r + 1)) :=
        exists_smul_unitSectionOnU hdim cov N₀
          (eL.hom.app cov.U (iterBiprodSectionsEquiv (r + 1) L cov.U s i))
      let c : Fin (r + 1) → R := fun i ↦ (hsec i).choose
      have hc (i : Fin (r + 1)) :
          c i • unitSectionOnU cov N₀ =
            eL.hom.app cov.U (iterBiprodSectionsEquiv (r + 1) L cov.U s i) :=
        (hsec i).choose_spec
      have hsum : ∑ i : Fin (r + 1), c i • m i = 0 := by
        rw [← hs, iterBiprodHom_app]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change c i • m i =
          (ψ₀ i).app cov.U ((sheafHomOfLE _).app cov.U
            (eL.hom.app cov.U (iterBiprodSectionsEquiv (r + 1) L cov.U s i)))
        rw [← hc i, Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul,
          sheafHomOfLE_unitSectionOnU cov (hn i), hψ₀ i]
      have hsum_loc : ∑ i : Fin (r + 1),
          (algebraMap R K₀ (c i)) • LocalizedModule.mkLinearMap S M_E (m i) = 0 := by
        have h := congrArg (LocalizedModule.mkLinearMap S M_E) hsum
        rw [map_sum, map_zero] at h
        simpa only [map_smul, algebraMap_smul] using h
      have hc0 : ∀ i, c i = 0 := fun i ↦
        IsLocalization.injective K₀ hS <| by
          rw [map_zero]
          exact Fintype.linearIndependent_iff.mp hli (fun j ↦ algebraMap R K₀ (c j)) hsum_loc i
      apply (iterBiprodSectionsEquiv (r + 1) L cov.U).injective
      ext i
      rw [map_zero, Pi.zero_apply]
      apply (ConcreteCategory.bijective_of_isIso (eL.hom.app cov.U)).1
      rw [map_zero, ← hc i, hc0 i, zero_smul]
    have hinjW : ∀ W : C.Opens, Function.Injective (φ.app W) := by
      intro W
      rw [injective_iff_map_eq_zero]
      intro s hs
      rcases isEmpty_or_nonempty W with hEmpty | hNonempty
      · have hbot : W = ⊥ := by ext z; simpa using fun hz ↦ hEmpty.elim ⟨z, hz⟩
        subst hbot
        exact TopCat.Sheaf.eq_of_locally_eq'
          (⟨F.obj.obj.presheaf, F.obj.obj.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat C)
          (Empty.elim : Empty → C.Opens) ⊥ (fun i ↦ i.elim) (by simp) s 0 (fun i ↦ i.elim)
      · obtain ⟨w, _, hwW, hwU⟩ := PreirreducibleSpace.isPreirreducible_univ W cov.U W.isOpen
          cov.U.isOpen ⟨hNonempty.some.1, trivial, hNonempty.some.2⟩
          ⟨cov.nonemptyU.some.1, trivial, cov.nonemptyU.some.2⟩
        obtain ⟨g, hgW, hwg⟩ := cov.isAffineU.exists_basicOpen_le ⟨w, hwW⟩ hwU
        let W' : C.Opens := C.basicOpen g
        have hW'U : W' ≤ cov.U := C.basicOpen_le g
        have hneW' : Nonempty W' := ⟨⟨w, hwg⟩⟩
        have hφW' : φ.app W' (F.obj.obj.presheaf.map (homOfLE hgW).op s) = 0 := by
          have hnat := φ.mapPresheaf.naturality_apply (homOfLE hgW).op s
          change φ.app W' _ = E.obj.obj.presheaf.map (homOfLE hgW).op (φ.app W s) at hnat
          rw [hnat, hs, map_zero]
        obtain ⟨k, y, hy⟩ := F.obj.obj.exists_pow_smul_eq_map cov.isAffineU g rfl hW'U
          (F.obj.obj.presheaf.map (homOfLE hgW).op s)
        have hφy_res : E.obj.obj.basicOpenRestrict g (φ.app cov.U y) = 0 := by
          rw [Scheme.Modules.basicOpenRestrict_apply]
          have hnat := φ.mapPresheaf.naturality_apply (homOfLE hW'U).op y
          change φ.app W' _ = E.obj.obj.presheaf.map (homOfLE hW'U).op (φ.app cov.U y) at hnat
          rw [← hnat, ← hy, Scheme.Modules.Hom.app_smul, hφW', smul_zero]
        obtain ⟨l, hl⟩ := E.obj.obj.exists_pow_smul_eq_zero_of_isCompact
          cov.isAffineU.isCompact g (φ.app cov.U y) hφy_res
        have hgy0 : g ^ l • y = 0 := hinjU (by rw [Scheme.Modules.Hom.app_smul, hl, map_zero])
        have hres0 : F.obj.obj.presheaf.map (homOfLE hgW).op s = 0 := by
          have h1 := congrArg (F.obj.obj.presheaf.map (homOfLE hW'U).op) hgy0
          rw [F.obj.obj.map_smul, map_zero, map_pow, ← hy, smul_smul] at h1
          have hu_isUnit : IsUnit (C.presheaf.map (homOfLE hW'U).op g ^ l *
              C.presheaf.map (homOfLE hW'U).op g ^ k) :=
            ((C.toRingedSpace.isUnit_res_basicOpen g).pow l).mul
              ((C.toRingedSpace.isUnit_res_basicOpen g).pow k)
          obtain ⟨u, hu⟩ := hu_isUnit
          have h2 := congrArg (fun z ↦ (u⁻¹ : Γ(C, W')ˣ) • z) h1
          rw [Units.smul_def, smul_smul, ← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            one_smul, smul_zero] at h2
          exact h2
        have hL_inj : Function.Injective (L.obj.presheaf.map (homOfLE hgW).op) := by
          intro a₁ a₂ ha
          apply (ConcreteCategory.bijective_of_isIso (eL.hom.app W)).1
          apply sheafι_app_injective D W
          apply (Scheme.rationalFunctionsEquiv W).injective
          have hnat (a : Γ(L.obj, W)) :
              (eL.hom ≫ sheafι D).app W' (L.obj.presheaf.map (homOfLE hgW).op a) =
                (Scheme.rationalFunctions C).presheaf.map (homOfLE hgW).op
                  ((eL.hom ≫ sheafι D).app W a) :=
            (eL.hom ≫ sheafι D).mapPresheaf.naturality_apply (homOfLE hgW).op a
          have h1 : Scheme.rationalFunctionsEquiv W'
              ((eL.hom ≫ sheafι D).app W' (L.obj.presheaf.map (homOfLE hgW).op a₁)) =
              Scheme.rationalFunctionsEquiv W' ((eL.hom ≫ sheafι D).app W'
                (L.obj.presheaf.map (homOfLE hgW).op a₂)) := by rw [ha]
          rw [hnat a₁, hnat a₂] at h1
          simpa only [Scheme.rationalFunctionsEquiv_map, Scheme.Modules.Hom.comp_app,
            ConcreteCategory.comp_apply] using h1
        exact iterBiprod_map_injective (r + 1) L hgW hL_inj (by rw [hres0, map_zero])
    refine ⟨D, φ, ⟨fun {Z} g₁ g₂ hEq ↦ ?_⟩⟩
    ext W z
    exact hinjW W (by change (g₁ ≫ φ).app W z = (g₂ ≫ φ).app W z; rw [hEq])

end Resolutions

end

end TauCeti.AlgebraicGeometry
