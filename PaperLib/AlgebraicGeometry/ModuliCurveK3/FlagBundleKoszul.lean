/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.ProjectiveBundleCohom
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.BundleFiltration

/-!
# Iterated Projective Flag Bundles and Koszul Pushforward Vanishing

Given a finite locally free sheaf `E` on a proper scheme `X` over a field `k` equipped with a
line-bundle filtration `HasLineBundleFiltration n E L` and an integer `r ≤ n`, this module builds
the `r`-step tautological flag tower

`X_r ⟶ X_{r-1} ⟶ ⋯ ⟶ X_1 ⟶ X_0 = X`

by iterating `X_{j+1} = ℙ(K_j)`, where `K_0 = E` and `K_{j+1} = ker(p_j^* K_j ↠ 𝒪_{ℙ(K_j)}(1))`.
On `X_r` we obtain:
1. The tautological line bundles `H_0, …, H_{r-1}` (pullbacks of `𝒪_{ℙ(K_j)}(1)`).
2. The tautological quotient bundle `Q_r = coker(K_r ↪ π_r^* E)` of rank `r`, whose dual `Q_r^∨`
   carries a line-bundle filtration with pieces `H_0^∨, …, H_{r-1}^∨`.
3. The recursive Euler-characteristic pushforward matching
   `BrillNoetherFormula.EvenCohom.flagPush`.
4. The Koszul vanishing theorem (`integral_koszulPush_eq_zero_of_epi`): if `(Q_r^∨)^{⊕ v}` admits
   an epimorphism onto `𝒪_{X_r}`, then `integral (koszulPush r v u * m) = 0`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite
open scoped MonoidalCategory

namespace AlgebraicGeometry

open TauCeti.AlgebraicGeometry
open Scheme.Modules (sectionsFunctor)
open BrillNoetherFormula (EvenCohom)
open BrillNoetherFormula.EvenCohom

universe u

/-! ### Section 2: Iterated Projective Flag Bundle Tower -/

section FlagTower

variable {X : Scheme.{u}}

/-- Third isomorphism theorem in `X.Modules`: given two compatible short exact sequences
`0 → A →^u B →^{qH} H → 0` and `0 → B →^v E →^{qQ} Q → 0`, the quotient `Q' = coker(u ≫ v)` fits
into a short exact sequence `0 → H → Q' → Q → 0`. -/
theorem thirdIsoShortExact {A B E H Q : FiniteLocallyFreeSheaf X}
    {u : A.obj ⟶ B.obj} {qH : B.obj ⟶ H.obj} {huq : u ≫ qH = 0}
    (hS₁ : (ShortComplex.mk u qH huq).ShortExact)
    {v : B.obj ⟶ E.obj} {qQ : E.obj ⟶ Q.obj} {hvq : v ≫ qQ = 0}
    (hS₂ : (ShortComplex.mk v qQ hvq).ShortExact) :
    let Q' : X.Modules := cokernel (u ≫ v)
    ∃ (α : H.obj ⟶ Q') (β : Q' ⟶ Q.obj) (hαβ : α ≫ β = 0),
      qH ≫ α = v ≫ cokernel.π (u ≫ v) ∧
      cokernel.π (u ≫ v) ≫ β = qQ ∧
      (ShortComplex.mk α β hαβ).ShortExact := by
  intro Q'
  have : Q'.IsQuasicoherent := inferInstance
  have huv_qQ : (u ≫ v) ≫ qQ = 0 := by rw [Category.assoc, hvq, comp_zero]
  let β : Q' ⟶ Q.obj := cokernel.desc (u ≫ v) qQ huv_qQ
  have hπβ : cokernel.π (u ≫ v) ≫ β = qQ := cokernel.π_desc (u ≫ v) qQ huv_qQ
  have hu_vπ : u ≫ (v ≫ cokernel.π (u ≫ v)) = 0 := by
    rw [← Category.assoc, cokernel.condition]
  let α : H.obj ⟶ Q' :=
    hS₁.gIsCokernel.desc (CokernelCofork.ofπ (v ≫ cokernel.π (u ≫ v)) hu_vπ)
  have hqHα : qH ≫ α = v ≫ cokernel.π (u ≫ v) :=
    hS₁.gIsCokernel.fac (CokernelCofork.ofπ (v ≫ cokernel.π (u ≫ v)) hu_vπ)
      WalkingParallelPair.one
  have hαβ : α ≫ β = 0 := by
    have : Epi qH := hS₁.epi_g
    rw [← cancel_epi qH, comp_zero, reassoc_of% hqHα, hπβ, hvq]
  have hmono_uv : Mono (u ≫ v) := by
    have : Mono u := hS₁.mono_f
    have : Mono v := hS₂.mono_f
    exact mono_comp u v
  have hS₃ : (ShortComplex.mk (u ≫ v) (cokernel.π (u ≫ v))
      (cokernel.condition (u ≫ v))).ShortExact :=
    ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (u ≫ v)))
      hmono_uv inferInstance
  refine ⟨α, β, hαβ, hqHα, hπβ, ?_⟩
  refine shortExact_of_forall_sectionsFunctor fun x ↦ ?_
  obtain ⟨U, hxU, hU, _⟩ := exists_affineOpen_basis E x
  refine ⟨U, hxU, hU, ?_⟩
  have hSU₁ := shortExact_sectionsFunctor_of_shortExact hU hS₁
  have hSU₂ := shortExact_sectionsFunctor_of_shortExact hU hS₂
  have hSU₃ := shortExact_sectionsFunctor_of_shortExact hU hS₃
  have hmono_vU : Function.Injective ((sectionsFunctor U).map v).hom :=
    (ModuleCat.mono_iff_injective _).mp hSU₂.mono_f
  have hepi_qHU : Function.Surjective ((sectionsFunctor U).map qH).hom :=
    (ModuleCat.epi_iff_surjective _).mp hSU₁.epi_g
  have hepi_qQU : Function.Surjective ((sectionsFunctor U).map qQ).hom :=
    (ModuleCat.epi_iff_surjective _).mp hSU₂.epi_g
  have hepi_πU : Function.Surjective ((sectionsFunctor U).map (cokernel.π (u ≫ v))).hom :=
    (ModuleCat.epi_iff_surjective _).mp hSU₃.epi_g
  have hqHαU : (sectionsFunctor U).map qH ≫ (sectionsFunctor U).map α =
      (sectionsFunctor U).map v ≫ (sectionsFunctor U).map (cokernel.π (u ≫ v)) := by
    rw [← Functor.map_comp, hqHα, Functor.map_comp]
  have hπβU : (sectionsFunctor U).map (cokernel.π (u ≫ v)) ≫ (sectionsFunctor U).map β =
      (sectionsFunctor U).map qQ := by
    rw [← Functor.map_comp, hπβ]
  have hmono_α : Mono ((sectionsFunctor U).map α) := by
    rw [ModuleCat.mono_iff_injective]
    intro h₁ h₂ hh
    have hdiff : ((sectionsFunctor U).map α) (h₁ - h₂) = 0 := by rw [map_sub, hh, sub_self]
    obtain ⟨b, hb⟩ := hepi_qHU (h₁ - h₂)
    have hvπb : ((sectionsFunctor U).map (cokernel.π (u ≫ v))) (((sectionsFunctor U).map v) b) =
        0 := by
      have h1 := ConcreteCategory.congr_hom hqHαU b
      change ((sectionsFunctor U).map α) (((sectionsFunctor U).map qH) b) =
        ((sectionsFunctor U).map (cokernel.π (u ≫ v))) (((sectionsFunctor U).map v) b) at h1
      rw [← h1, hb, hdiff]
    obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff _).mp hSU₃.exact _ hvπb
    have hba : ((sectionsFunctor U).map u) a = b := by
      apply hmono_vU
      have h1 := ConcreteCategory.congr_hom ((sectionsFunctor U).map_comp u v) a
      change ((sectionsFunctor U).map (u ≫ v)) a =
        ((sectionsFunctor U).map v) (((sectionsFunctor U).map u) a) at h1
      exact h1.symm.trans ha
    have hzero : h₁ - h₂ = 0 := by
      rw [← hb, ← hba]
      have h1 := ConcreteCategory.congr_hom
        ((sectionsFunctor U).map_comp u qH ▸ congrArg (sectionsFunctor U).map huq) a
      exact h1
    exact sub_eq_zero.mp hzero
  have hepi_β : Epi ((sectionsFunctor U).map β) := by
    rw [ModuleCat.epi_iff_surjective]
    intro q
    obtain ⟨e, he⟩ := hepi_qQU q
    refine ⟨((sectionsFunctor U).map (cokernel.π (u ≫ v))) e, ?_⟩
    have h1 := ConcreteCategory.congr_hom hπβU e
    change ((sectionsFunctor U).map β) (((sectionsFunctor U).map (cokernel.π (u ≫ v))) e) =
      ((sectionsFunctor U).map qQ) e at h1
    rw [h1, he]
  have hex : ((ShortComplex.mk α β hαβ).map (sectionsFunctor U)).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro y hy
    dsimp only [ShortComplex.map_g] at hy
    obtain ⟨e, he⟩ := hepi_πU y
    have hqQe : ((sectionsFunctor U).map qQ) e = 0 := by
      have h1 := ConcreteCategory.congr_hom hπβU e
      change ((sectionsFunctor U).map β) (((sectionsFunctor U).map (cokernel.π (u ≫ v))) e) =
        ((sectionsFunctor U).map qQ) e at h1
      rw [← h1, he, hy]
    obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).mp hSU₂.exact e hqQe
    dsimp only [ShortComplex.map_f] at hb
    refine ⟨((sectionsFunctor U).map qH) b, ?_⟩
    dsimp only [ShortComplex.map_f]
    have h1 := ConcreteCategory.congr_hom hqHαU b
    change ((sectionsFunctor U).map α) (((sectionsFunctor U).map qH) b) =
      ((sectionsFunctor U).map (cokernel.π (u ≫ v))) (((sectionsFunctor U).map v) b) at h1
    rw [h1, hb, he]
  exact ShortComplex.ShortExact.mk' hex hmono_α hepi_β

/-- The `r`-step iterated projective flag bundle data starting from `(X, E)`. -/
structure FlagBundle (E : FiniteLocallyFreeSheaf X) (r : ℕ) where
  /-- The total space `X_r` of the `r`-step flag bundle. -/
  space : Scheme.{u}
  /-- The projection `π_r : X_r ⟶ X`. -/
  proj : space ⟶ X
  /-- The tautological kernel bundle `K_r` on `X_r`. -/
  ker : FiniteLocallyFreeSheaf space
  /-- The canonical inclusion `K_r ↪ π_r^* E`. -/
  kerIncl : ker.obj ⟶ ((FiniteLocallyFreeSheaf.pullback proj).obj E).obj
  /-- `kerIncl` is a monomorphism. -/
  mono_kerIncl : Mono kerIncl
  /-- The `r` tautological line bundles `H_0, …, H_{r-1}` pulled back to `X_r`. -/
  line : Fin r → FiniteLocallyFreeSheaf space
  /-- Each `H_i` has rank `1` everywhere. -/
  rank_line : ∀ (i : Fin r) (y : space), (line i).rank y = 1
  /-- The intermediate kernel chain `F_0 ≅ π_r^* E, F_1, …, F_r ≅ K_r`. -/
  chain : Fin (r + 1) → FiniteLocallyFreeSheaf space
  /-- `chain 0 ≅ π_r^* E`. -/
  chainZeroIso : (chain 0).obj ≅ ((FiniteLocallyFreeSheaf.pullback proj).obj E).obj
  /-- `chain (Fin.last r) ≅ K_r`. -/
  chainLastIso : (chain (Fin.last r)).obj ≅ ker.obj
  /-- The inclusion `F_{i+1} ↪ F_i`. -/
  chainIncl : ∀ i : Fin r, (chain i.succ).obj ⟶ (chain i.castSucc).obj
  /-- The rank-`1` quotient `F_i ↠ H_i`. -/
  chainQuot : ∀ i : Fin r, (chain i.castSucc).obj ⟶ (line i).obj
  /-- `chainIncl i ≫ chainQuot i = 0`. -/
  chainCompZero : ∀ i : Fin r, chainIncl i ≫ chainQuot i = 0
  /-- `0 → F_{i+1} → F_i → H_i → 0` is short exact. -/
  chainShortExact : ∀ i : Fin r,
    (ShortComplex.mk (chainIncl i) (chainQuot i) (chainCompZero i)).ShortExact
  /-- The tautological rank-`r` quotient bundle `Q_r = coker(K_r ↪ π_r^* E)`. -/
  quot : FiniteLocallyFreeSheaf space
  /-- The tautological quotient epimorphism `π_r^* E ↠ Q_r`. -/
  quotMap : ((FiniteLocallyFreeSheaf.pullback proj).obj E).obj ⟶ quot.obj
  /-- `kerIncl ≫ quotMap = 0`. -/
  kerQuotCompZero : kerIncl ≫ quotMap = 0
  /-- `0 → K_r → π_r^* E → Q_r → 0` is short exact. -/
  kerQuotShortExact :
    (ShortComplex.mk kerIncl quotMap kerQuotCompZero).ShortExact
  /-- The dual quotient `Q_r^∨` admits a line-bundle filtration by `H_0^∨, …, H_{r-1}^∨`. -/
  quotDualFil : HasLineBundleFiltration r (FiniteLocallyFreeSheaf.dual quot)
    (fun i ↦ FiniteLocallyFreeSheaf.dual (line i))

/-- Helper lifting an isomorphism in `FiniteLocallyFreeSheaf` to an isomorphism of `.obj`. -/
@[expose] def flfIsoObj {Y : Scheme.{u}} {A B : FiniteLocallyFreeSheaf Y} (e : A ≅ B) :
    A.obj ≅ B.obj :=
  (ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree Y)).mapIso e

/-- Base step `r = 0` of the flag tower (`X_0 = X`, `K_0 = E`, `Q_0 = 0`). -/
@[expose] def flagDataZero (E : FiniteLocallyFreeSheaf X) : FlagBundle E 0 where
  space := X
  proj := 𝟙 X
  ker := E
  kerIncl := (flfIsoObj ((FiniteLocallyFreeSheaf.pullbackId X).app E)).inv
  mono_kerIncl := inferInstance
  line := Fin.elim0
  rank_line := fun i ↦ Fin.elim0 i
  chain := fun _ ↦ E
  chainZeroIso := (flfIsoObj ((FiniteLocallyFreeSheaf.pullbackId X).app E)).symm
  chainLastIso := Iso.refl E.obj
  chainIncl := fun i ↦ Fin.elim0 i
  chainQuot := fun i ↦ Fin.elim0 i
  chainCompZero := fun i ↦ Fin.elim0 i
  chainShortExact := fun i ↦ Fin.elim0 i
  quot := FiniteLocallyFreeSheaf.free X PEmpty
  quotMap := 0
  kerQuotCompZero := by simp
  kerQuotShortExact := by
    let eId : E.obj ≅ ((FiniteLocallyFreeSheaf.pullback (𝟙 X)).obj E).obj :=
      (flfIsoObj ((FiniteLocallyFreeSheaf.pullbackId X).app E)).symm
    let Q₀ : FiniteLocallyFreeSheaf X := FiniteLocallyFreeSheaf.free X PEmpty
    have hQ₀_rank : ∀ x : X, Q₀.rank x = 0 := fun x ↦ by simp [Q₀]
    have hQ₀_zero : IsZero Q₀.obj := isZero_of_forall_rank_eq_zero Q₀ hQ₀_rank
    refine ShortComplex.ShortExact.mk' ?_ inferInstance ?_
    · refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι _ _
        (fun s _ ↦ s ≫ eId.inv) (fun _ _ ↦ by simp [eId]) fun s _ m hm ↦ by
          change m ≫ eId.hom = s at hm
          rw [← cancel_mono eId.hom, hm, Category.assoc, Iso.inv_hom_id, Category.comp_id])
    · exact ⟨fun {Z} α β _ ↦ hQ₀_zero.eq_of_src α β⟩
  quotDualFil := by
    refine .zero _ _ fun x ↦ ?_
    let Q₀ : FiniteLocallyFreeSheaf X := FiniteLocallyFreeSheaf.free X PEmpty
    have eD : (FiniteLocallyFreeSheaf.dual Q₀).obj ≅ Q₀.obj :=
      (flfIsoObj (FiniteLocallyFreeSheaf.freeIsoDual X PEmpty)).symm
    rw [congrArg (fun f ↦ f x) (FiniteLocallyFreeSheaf.rank_eq_of_iso eD)]
    simp [Q₀]

/-- Pullback of a short exact sequence of finite locally free sheaves, stated directly on
`(FiniteLocallyFreeSheaf.pullback f).obj`. -/
theorem shortExact_flfPullback {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    {A B C : FiniteLocallyFreeSheaf Z}
    {i : A.obj ⟶ B.obj} {p : B.obj ⟶ C.obj} {hip : i ≫ p = 0}
    (hS : (ShortComplex.mk i p hip).ShortExact) :
    let eA := eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f A)
    let eB := eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f B)
    let eC := eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f C)
    let i' := eA.hom ≫ (Scheme.Modules.pullback f).map i ≫ eB.inv
    let p' := eB.hom ≫ (Scheme.Modules.pullback f).map p ≫ eC.inv
    ∃ (hip' : i' ≫ p' = 0), (ShortComplex.mk i' p' hip').ShortExact := by
  intro eA eB eC i' p'
  have hip' : i' ≫ p' = 0 := by
    dsimp only [i', p']
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc,
      hip, Functor.map_zero, zero_comp, comp_zero]
  refine ⟨hip', ?_⟩
  have hSp := shortExact_pullback_of_finiteLocallyFree f C hS
  refine ShortComplex.shortExact_of_iso ?_ hSp
  exact ShortComplex.isoMk eA.symm eB.symm eC.symm (by simp [i']) (by simp [p'])

/-- The tautological line-bundle family at stage `r + 1` of the flag tower. -/
@[expose] def flagStepLine {E : FiniteLocallyFreeSheaf X} {r : ℕ} (D : FlagBundle E r) :
    Fin (r + 1) → FiniteLocallyFreeSheaf (projectiveBundle D.ker) :=
  Fin.snoc (α := fun _ ↦ FiniteLocallyFreeSheaf (projectiveBundle D.ker))
    (fun j : Fin r ↦ (FiniteLocallyFreeSheaf.pullback (projectiveBundleProj D.ker)).obj (D.line j))
    (projectiveBundleTwist D.ker 1)

/-- Auxiliary structure packaging the non-structural fields of `flagDataStep` so that `flagDataStep`
exposes `.space`, `.proj`, `.ker`, and `.line` without unfolding colimit constructions. -/
structure FlagStepAux {E : FiniteLocallyFreeSheaf X} {r : ℕ} (D : FlagBundle E r) where
  /-- The canonical inclusion `K_{r+1} ↪ π_{r+1}^* E`. -/
  kerIncl : (tautologicalKernel D.ker).obj ⟶
    ((FiniteLocallyFreeSheaf.pullback (projectiveBundleProj D.ker ≫ D.proj)).obj E).obj
  /-- `kerIncl` is a monomorphism. -/
  mono_kerIncl : Mono kerIncl
  /-- Each tautological line bundle at stage `r + 1` has rank `1`. -/
  rank_line : ∀ (i : Fin (r + 1)) (y : projectiveBundle D.ker), (flagStepLine D i).rank y = 1
  /-- The intermediate kernel chain at stage `r + 1`. -/
  chain : Fin (r + 2) → FiniteLocallyFreeSheaf (projectiveBundle D.ker)
  /-- `chain 0 ≅ π_{r+1}^* E`. -/
  chainZeroIso : (chain 0).obj ≅
    ((FiniteLocallyFreeSheaf.pullback (projectiveBundleProj D.ker ≫ D.proj)).obj E).obj
  /-- `chain (Fin.last (r + 1)) ≅ K_{r+1}`. -/
  chainLastIso : (chain (Fin.last (r + 1))).obj ≅ (tautologicalKernel D.ker).obj
  /-- The inclusion `F_{i+1} ↪ F_i`. -/
  chainIncl : ∀ i : Fin (r + 1), (chain i.succ).obj ⟶ (chain i.castSucc).obj
  /-- The rank-`1` quotient `F_i ↠ H_i`. -/
  chainQuot : ∀ i : Fin (r + 1), (chain i.castSucc).obj ⟶ (flagStepLine D i).obj
  /-- `chainIncl i ≫ chainQuot i = 0`. -/
  chainCompZero : ∀ i : Fin (r + 1), chainIncl i ≫ chainQuot i = 0
  /-- `0 → F_{i+1} → F_i → H_i → 0` is short exact. -/
  chainShortExact : ∀ i : Fin (r + 1),
    (ShortComplex.mk (chainIncl i) (chainQuot i) (chainCompZero i)).ShortExact
  /-- The tautological quotient bundle `Q_{r+1}`. -/
  quot : FiniteLocallyFreeSheaf (projectiveBundle D.ker)
  /-- The tautological quotient epimorphism `π_{r+1}^* E ↠ Q_{r+1}`. -/
  quotMap : ((FiniteLocallyFreeSheaf.pullback (projectiveBundleProj D.ker ≫ D.proj)).obj E).obj ⟶
    quot.obj
  /-- `kerIncl ≫ quotMap = 0`. -/
  kerQuotCompZero : kerIncl ≫ quotMap = 0
  /-- `0 → K_{r+1} → π_{r+1}^* E → Q_{r+1} → 0` is short exact. -/
  kerQuotShortExact :
    (ShortComplex.mk kerIncl quotMap kerQuotCompZero).ShortExact
  /-- Line-bundle filtration on `Q_{r+1}^∨`. -/
  quotDualFil : HasLineBundleFiltration (r + 1) (FiniteLocallyFreeSheaf.dual quot)
    (fun i ↦ FiniteLocallyFreeSheaf.dual (flagStepLine D i))

/-- Helper: rank of `flagStepLine D i` is `1`. -/
private lemma rank_flagStepLine {E : FiniteLocallyFreeSheaf X} {r : ℕ} (D : FlagBundle E r)
    (i : Fin (r + 1)) (y : projectiveBundle D.ker) : (flagStepLine D i).rank y = 1 := by
  refine Fin.lastCases ?_ ?_ i
  · simp only [flagStepLine, Fin.snoc_last]
    exact rank_projectiveBundleTwist D.ker 1 y
  · intro j
    simp [flagStepLine, D.rank_line j]

/-- Helper: `(MonoidalClosed.pre 0).app Z = 0` in `Y.Modules`. -/
private lemma pre_zero_app_local {Y : Scheme.{u}} {A B Z : Y.Modules} :
    (MonoidalClosed.pre (0 : B ⟶ A)).app Z = 0 := by
  have : MonoidalPreadditive Y.Modules := TauCeti.monoidalPreadditive_of_isLeftAdjoint Y.Modules
  apply MonoidalClosed.uncurry_injective
  simp

/-- Auxiliary quotient-bundle package for `flagDataStepAux`. -/
private structure FlagStepQuot {E : FiniteLocallyFreeSheaf X} {r : ℕ} (D : FlagBundle E r) where
  kerIncl : (tautologicalKernel D.ker).obj ⟶
    ((FiniteLocallyFreeSheaf.pullback (projectiveBundleProj D.ker ≫ D.proj)).obj E).obj
  mono_kerIncl : Mono kerIncl
  quot : FiniteLocallyFreeSheaf (projectiveBundle D.ker)
  quotMap : ((FiniteLocallyFreeSheaf.pullback (projectiveBundleProj D.ker ≫ D.proj)).obj E).obj ⟶
    quot.obj
  kerQuotCompZero : kerIncl ≫ quotMap = 0
  kerQuotShortExact : (ShortComplex.mk kerIncl quotMap kerQuotCompZero).ShortExact
  quotDualFil : HasLineBundleFiltration (r + 1) (FiniteLocallyFreeSheaf.dual quot)
    (fun i ↦ FiniteLocallyFreeSheaf.dual (flagStepLine D i))

private lemma hasLineBundleFiltration_dual_of_shortExact {Y : Scheme.{u}} {r : ℕ}
    {A B C : FiniteLocallyFreeSheaf Y} {L : Fin (r + 1) → FiniteLocallyFreeSheaf Y}
    {α : A.obj ⟶ B.obj} {β : B.obj ⟶ C.obj} {hαβ : α ≫ β = 0}
    (hS : (ShortComplex.mk α β hαβ).ShortExact)
    (hLastEq : L (Fin.last r) = A)
    (hRankLast : ∀ y : Y, (L (Fin.last r)).rank y = 1)
    (hC : HasLineBundleFiltration r (FiniteLocallyFreeSheaf.dual C)
      (fun i ↦ FiniteLocallyFreeSheaf.dual (L i.castSucc))) :
    HasLineBundleFiltration (r + 1) (FiniteLocallyFreeSheaf.dual B)
      (fun i ↦ FiniteLocallyFreeSheaf.dual (L i)) := by
  have hS_dual := shortExact_dual_of_shortExact (A := A) (B := B) (C := C) hS
  let eLast : (FiniteLocallyFreeSheaf.dual A).obj ≅
      (FiniteLocallyFreeSheaf.dual (L (Fin.last r))).obj :=
    eqToIso (by rw [hLastEq])
  have hrank_last : ∀ y : Y,
      (FiniteLocallyFreeSheaf.dual (L (Fin.last r))).rank y = 1 :=
    fun y ↦ rank_dual_eq_one (L (Fin.last r)) hRankLast y
  have hβα : (MonoidalClosed.pre β).app (𝟙_ Y.Modules) ≫
      (MonoidalClosed.pre α).app (𝟙_ Y.Modules) = 0 := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, hαβ, pre_zero_app_local]
  have hcomp_zero : (MonoidalClosed.pre β).app (𝟙_ Y.Modules) ≫
      ((MonoidalClosed.pre α).app (𝟙_ Y.Modules) ≫ eLast.hom) = 0 := by
    rw [← Category.assoc, hβα, zero_comp]
  have hS_dual' : (ShortComplex.mk ((MonoidalClosed.pre β).app (𝟙_ Y.Modules))
      ((MonoidalClosed.pre α).app (𝟙_ Y.Modules) ≫ eLast.hom) hcomp_zero).ShortExact := by
    refine ShortComplex.shortExact_of_iso ?_ hS_dual
    exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) eLast (by simp) (by simp)
  exact .succ hrank_last _ _ hcomp_zero hS_dual' hC

private def buildFlagStepQuot {E : FiniteLocallyFreeSheaf X} {r : ℕ} (D : FlagBundle E r) :
    FlagStepQuot D := by
  let Y : Scheme.{u} := projectiveBundle D.ker
  let p : Y ⟶ D.space := projectiveBundleProj D.ker
  let π' : Y ⟶ X := p ≫ D.proj
  let K' : FiniteLocallyFreeSheaf Y := tautologicalKernel D.ker
  let Hlast : FiniteLocallyFreeSheaf Y := projectiveBundleTwist D.ker 1
  let eCompE : ((FiniteLocallyFreeSheaf.pullback p).obj
        ((FiniteLocallyFreeSheaf.pullback D.proj).obj E)).obj ≅
      ((FiniteLocallyFreeSheaf.pullback π').obj E).obj :=
    flfIsoObj ((FiniteLocallyFreeSheaf.pullbackComp p D.proj).app E)
  let eK := eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj p D.ker)
  let eE := eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj p
    ((FiniteLocallyFreeSheaf.pullback D.proj).obj E))
  let eQ := eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj p D.quot)
  let v₀ : ((FiniteLocallyFreeSheaf.pullback p).obj D.ker).obj ⟶
      ((FiniteLocallyFreeSheaf.pullback p).obj
        ((FiniteLocallyFreeSheaf.pullback D.proj).obj E)).obj :=
    eK.hom ≫ (Scheme.Modules.pullback p).map D.kerIncl ≫ eE.inv
  let qQ₀ : ((FiniteLocallyFreeSheaf.pullback p).obj
        ((FiniteLocallyFreeSheaf.pullback D.proj).obj E)).obj ⟶
      ((FiniteLocallyFreeSheaf.pullback p).obj D.quot).obj :=
    eE.hom ≫ (Scheme.Modules.pullback p).map D.quotMap ≫ eQ.inv
  have hS_pull₀ := shortExact_flfPullback p D.kerQuotShortExact
  let v : ((FiniteLocallyFreeSheaf.pullback p).obj D.ker).obj ⟶
      ((FiniteLocallyFreeSheaf.pullback π').obj E).obj := v₀ ≫ eCompE.hom
  let qQ : ((FiniteLocallyFreeSheaf.pullback π').obj E).obj ⟶
      ((FiniteLocallyFreeSheaf.pullback p).obj D.quot).obj := eCompE.inv ≫ qQ₀
  have hvq : v ≫ qQ = 0 := by
    dsimp only [v, qQ]
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact hS_pull₀.1
  have hS₂ : (ShortComplex.mk v qQ hvq).ShortExact := by
    refine ShortComplex.shortExact_of_iso ?_ hS_pull₀.2
    exact ShortComplex.isoMk (Iso.refl _) eCompE (Iso.refl _)
      (by change 𝟙 _ ≫ v = v₀ ≫ eCompE.hom; exact Category.id_comp _)
      (by
        change eCompE.hom ≫ qQ = qQ₀ ≫ 𝟙 _
        rw [Category.comp_id]
        exact Iso.hom_inv_id_assoc eCompE qQ₀)
  let u : K'.obj ⟶ ((FiniteLocallyFreeSheaf.pullback p).obj D.ker).obj :=
    kernel.ι (tautologicalQuot D.ker)
  have hS₁ : (ShortComplex.mk u (tautologicalQuot D.ker) (kernel.condition _)).ShortExact :=
    tautologicalShortExact D.ker
  have hmono_uv : Mono (u ≫ v) := by
    have : Mono u := hS₁.mono_f
    have : Mono v := hS₂.mono_f
    exact mono_comp u v
  have hThird := thirdIsoShortExact hS₁ hS₂
  let α : Hlast.obj ⟶ cokernel (u ≫ v) := hThird.choose
  let β : cokernel (u ≫ v) ⟶ ((FiniteLocallyFreeSheaf.pullback p).obj D.quot).obj :=
    hThird.choose_spec.choose
  have hαβ : α ≫ β = 0 := hThird.choose_spec.choose_spec.choose
  have hS_Q : (ShortComplex.mk α β hαβ).ShortExact :=
    hThird.choose_spec.choose_spec.choose_spec.2.2
  let Q' : FiniteLocallyFreeSheaf Y :=
    ⟨cokernel (u ≫ v), isFiniteLocallyFree_of_shortExact_mid hS_Q⟩
  have hS_kerQuot : (ShortComplex.mk (u ≫ v) (cokernel.π (u ≫ v))
      (cokernel.condition (u ≫ v))).ShortExact :=
    ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (u ≫ v)))
      hmono_uv inferInstance
  let ePullDualQ : ((FiniteLocallyFreeSheaf.pullback p).obj
        (FiniteLocallyFreeSheaf.dual D.quot)).obj ≅
      (FiniteLocallyFreeSheaf.dual ((FiniteLocallyFreeSheaf.pullback p).obj D.quot)).obj :=
    flfIsoObj (FiniteLocallyFreeSheaf.pullbackDualIso p D.quot)
  have hFilPullQ : HasLineBundleFiltration r
      (FiniteLocallyFreeSheaf.dual ((FiniteLocallyFreeSheaf.pullback p).obj D.quot))
      (fun i : Fin r ↦ FiniteLocallyFreeSheaf.dual (flagStepLine D i.castSucc)) := by
    refine (D.quotDualFil.pullback p).of_iso ePullDualQ fun i ↦ ?_
    have heq : flagStepLine D i.castSucc = (FiniteLocallyFreeSheaf.pullback p).obj (D.line i) :=
      Fin.snoc_castSucc _ _ i
    exact flfIsoObj (FiniteLocallyFreeSheaf.pullbackDualIso p (D.line i)) ≪≫
      eqToIso (by rw [heq])
  have hFilQ' : HasLineBundleFiltration (r + 1) (FiniteLocallyFreeSheaf.dual Q')
      (fun i ↦ FiniteLocallyFreeSheaf.dual (flagStepLine D i)) :=
    hasLineBundleFiltration_dual_of_shortExact (A := Hlast) (B := Q')
      (C := (FiniteLocallyFreeSheaf.pullback p).obj D.quot) (L := flagStepLine D)
      hS_Q (Fin.snoc_last _ _) (rank_flagStepLine D (Fin.last r)) hFilPullQ
  exact
    { kerIncl := u ≫ v
      mono_kerIncl := hmono_uv
      quot := Q'
      quotMap := cokernel.π (u ≫ v)
      kerQuotCompZero := cokernel.condition (u ≫ v)
      kerQuotShortExact := hS_kerQuot
      quotDualFil := hFilQ' }

private def flagStepChain {E : FiniteLocallyFreeSheaf X} {r : ℕ} (D : FlagBundle E r) :
    Fin (r + 2) → FiniteLocallyFreeSheaf (projectiveBundle D.ker) :=
  Fin.snoc (α := fun _ ↦ FiniteLocallyFreeSheaf (projectiveBundle D.ker))
    (fun j : Fin (r + 1) ↦
      (FiniteLocallyFreeSheaf.pullback (projectiveBundleProj D.ker)).obj (D.chain j))
    (tautologicalKernel D.ker)

private lemma exists_flagStepChainStep {E : FiniteLocallyFreeSheaf X} {r : ℕ}
    (D : FlagBundle E r) (i : Fin (r + 1)) :
    ∃ (inc : (flagStepChain D i.succ).obj ⟶ (flagStepChain D i.castSucc).obj)
      (quo : (flagStepChain D i.castSucc).obj ⟶ (flagStepLine D i).obj) (h0 : inc ≫ quo = 0),
      (ShortComplex.mk inc quo h0).ShortExact := by
  let Y : Scheme.{u} := projectiveBundle D.ker
  let p : Y ⟶ D.space := projectiveBundleProj D.ker
  let K' : FiniteLocallyFreeSheaf Y := tautologicalKernel D.ker
  let Hlast : FiniteLocallyFreeSheaf Y := projectiveBundleTwist D.ker 1
  refine Fin.lastCases ?_ ?_ i
  · have hsucc : (Fin.last r).succ = Fin.last (r + 1) := rfl
    have hcast_eq : flagStepChain D (Fin.last r).castSucc =
        (FiniteLocallyFreeSheaf.pullback p).obj (D.chain (Fin.last r)) :=
      Fin.snoc_castSucc _ _ (Fin.last r)
    have hsucc_eq : flagStepChain D (Fin.last r).succ = K' := by
      rw [hsucc]; exact Fin.snoc_last _ _
    have hlast_eq : flagStepLine D (Fin.last r) = Hlast := Fin.snoc_last _ _
    let u : K'.obj ⟶ ((FiniteLocallyFreeSheaf.pullback p).obj D.ker).obj :=
      kernel.ι (tautologicalQuot D.ker)
    have hS₁ : (ShortComplex.mk u (tautologicalQuot D.ker) (kernel.condition _)).ShortExact :=
      tautologicalShortExact D.ker
    let eMid : ((FiniteLocallyFreeSheaf.pullback p).obj D.ker).obj ≅
        (flagStepChain D (Fin.last r).castSucc).obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj p D.ker) ≪≫
        (Scheme.Modules.pullback p).mapIso D.chainLastIso.symm ≪≫
        eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj p _).symm ≪≫
        eqToIso (by rw [hcast_eq])
    let eLeft : K'.obj ≅ (flagStepChain D (Fin.last r).succ).obj := eqToIso (by rw [hsucc_eq])
    let eRight : Hlast.obj ≅ (flagStepLine D (Fin.last r)).obj := eqToIso (by rw [hlast_eq])
    let inc := eLeft.inv ≫ u ≫ eMid.hom
    let quo := eMid.inv ≫ tautologicalQuot D.ker ≫ eRight.hom
    have h0 : inc ≫ quo = 0 := by
      dsimp only [inc, quo]
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
      have hu : u ≫ tautologicalQuot D.ker = 0 := kernel.condition (tautologicalQuot D.ker)
      rw [reassoc_of% hu, zero_comp, comp_zero]
    refine ⟨inc, quo, h0, ?_⟩
    refine ShortComplex.shortExact_of_iso ?_ hS₁
    exact ShortComplex.isoMk eLeft eMid eRight (by simp [inc]) (by simp [quo])
  · intro j
    have h1 : flagStepChain D j.castSucc.succ =
        (FiniteLocallyFreeSheaf.pullback p).obj (D.chain j.succ) := by
      have hidx : j.castSucc.succ = j.succ.castSucc := rfl
      rw [hidx]; exact Fin.snoc_castSucc _ _ j.succ
    have h2 : flagStepChain D j.castSucc.castSucc =
        (FiniteLocallyFreeSheaf.pullback p).obj (D.chain j.castSucc) :=
      Fin.snoc_castSucc _ _ j.castSucc
    have h3 : flagStepLine D j.castSucc = (FiniteLocallyFreeSheaf.pullback p).obj (D.line j) :=
      Fin.snoc_castSucc _ _ j
    have hSp := shortExact_flfPullback p (D.chainShortExact j)
    let e1 : ((FiniteLocallyFreeSheaf.pullback p).obj (D.chain j.succ)).obj ≅
        (flagStepChain D j.castSucc.succ).obj := eqToIso (by rw [h1])
    let e2 : ((FiniteLocallyFreeSheaf.pullback p).obj (D.chain j.castSucc)).obj ≅
        (flagStepChain D j.castSucc.castSucc).obj := eqToIso (by rw [h2])
    let e3 : ((FiniteLocallyFreeSheaf.pullback p).obj (D.line j)).obj ≅
        (flagStepLine D j.castSucc).obj := eqToIso (by rw [h3])
    let f1 := (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj p _)).hom ≫
      (Scheme.Modules.pullback p).map (D.chainIncl j) ≫
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj p _)).inv
    let f2 := (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj p _)).hom ≫
      (Scheme.Modules.pullback p).map (D.chainQuot j) ≫
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj p _)).inv
    let inc := e1.inv ≫ f1 ≫ e2.hom
    let quo := e2.inv ≫ f2 ≫ e3.hom
    have hf12 : f1 ≫ f2 = 0 := hSp.1
    have h0 : inc ≫ quo = 0 := by
      dsimp only [inc, quo]
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hf12,
        zero_comp, comp_zero]
    refine ⟨inc, quo, h0, ?_⟩
    refine ShortComplex.shortExact_of_iso ?_ hSp.2
    exact ShortComplex.isoMk e1 e2 e3 (by simp [inc, f1]) (by simp [quo, f2])

/-- Non-exposed builder for `FlagStepAux D`. -/
def flagDataStepAux {E : FiniteLocallyFreeSheaf X} {r : ℕ} (D : FlagBundle E r) :
    FlagStepAux D :=
  let Q := buildFlagStepQuot D
  let p := projectiveBundleProj D.ker
  let hchain0_eq : flagStepChain D 0 = (FiniteLocallyFreeSheaf.pullback p).obj (D.chain 0) :=
    Fin.snoc_castSucc _ _ (0 : Fin (r + 1))
  let hchainLast_eq : flagStepChain D (Fin.last (r + 1)) = tautologicalKernel D.ker :=
    Fin.snoc_last _ _
  { kerIncl := Q.kerIncl
    mono_kerIncl := Q.mono_kerIncl
    rank_line := rank_flagStepLine D
    chain := flagStepChain D
    chainZeroIso := eqToIso (by rw [hchain0_eq]) ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj p (D.chain 0)) ≪≫
      (Scheme.Modules.pullback p).mapIso D.chainZeroIso ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj p _).symm ≪≫
      flfIsoObj ((FiniteLocallyFreeSheaf.pullbackComp p D.proj).app E)
    chainLastIso := eqToIso (by rw [hchainLast_eq])
    chainIncl := fun i ↦ (exists_flagStepChainStep D i).choose
    chainQuot := fun i ↦ (exists_flagStepChainStep D i).choose_spec.choose
    chainCompZero := fun i ↦ (exists_flagStepChainStep D i).choose_spec.choose_spec.choose
    chainShortExact := fun i ↦ (exists_flagStepChainStep D i).choose_spec.choose_spec.choose_spec
    quot := Q.quot
    quotMap := Q.quotMap
    kerQuotCompZero := Q.kerQuotCompZero
    kerQuotShortExact := Q.kerQuotShortExact
    quotDualFil := Q.quotDualFil }

/-- Inductive step `r → r + 1` of the flag tower: `X_{r+1} = ℙ(K_r)`. -/
@[expose] def flagDataStep {E : FiniteLocallyFreeSheaf X} {r : ℕ} (D : FlagBundle E r) :
    FlagBundle E (r + 1) where
  space := projectiveBundle D.ker
  proj := projectiveBundleProj D.ker ≫ D.proj
  ker := tautologicalKernel D.ker
  kerIncl := (flagDataStepAux D).kerIncl
  mono_kerIncl := (flagDataStepAux D).mono_kerIncl
  line := flagStepLine D
  rank_line := (flagDataStepAux D).rank_line
  chain := (flagDataStepAux D).chain
  chainZeroIso := (flagDataStepAux D).chainZeroIso
  chainLastIso := (flagDataStepAux D).chainLastIso
  chainIncl := (flagDataStepAux D).chainIncl
  chainQuot := (flagDataStepAux D).chainQuot
  chainCompZero := (flagDataStepAux D).chainCompZero
  chainShortExact := (flagDataStepAux D).chainShortExact
  quot := (flagDataStepAux D).quot
  quotMap := (flagDataStepAux D).quotMap
  kerQuotCompZero := (flagDataStepAux D).kerQuotCompZero
  kerQuotShortExact := (flagDataStepAux D).kerQuotShortExact
  quotDualFil := (flagDataStepAux D).quotDualFil

/-- The canonical `r`-step flag bundle data `flagData E r` constructed by iterating
`flagDataStep` `r` times from `flagDataZero E`. -/
@[expose] def flagData (E : FiniteLocallyFreeSheaf X) : (r : ℕ) → FlagBundle E r
  | 0 => flagDataZero E
  | r + 1 => flagDataStep (flagData E r)

/-- `flagData E 0` is `flagDataZero E`. -/
@[simp]
lemma flagData_zero (E : FiniteLocallyFreeSheaf X) : flagData E 0 = flagDataZero E := rfl

/-- `flagData E (r + 1)` is `flagDataStep (flagData E r)`. -/
@[simp]
lemma flagData_succ (E : FiniteLocallyFreeSheaf X) (r : ℕ) :
    flagData E (r + 1) = flagDataStep (flagData E r) := rfl

/-- Each stage `(flagData E r).space` is a scheme over `S` whenever `X` is over `S`, defined
recursively so that stage `0` matches `X.Over S` and stage `r + 1` matches `projectiveBundleOver`
definitionally. -/
instance flagDataOver {S : Scheme.{u}} [inst : Scheme.Over X S]
    (E : FiniteLocallyFreeSheaf X) : (r : ℕ) → Scheme.Over (flagData E r).space S
  | 0 => inst
  | r + 1 => @projectiveBundleOver _ S (flagDataOver E r) (flagData E r).ker

/-- Compatibility of `flagDataOver` with `(flagData E r).proj`. -/
theorem flagData_over_hom {S : Scheme.{u}} [Scheme.Over X S]
    (E : FiniteLocallyFreeSheaf X) (r : ℕ) :
    ((flagData E r).space ↘ S) = (flagData E r).proj ≫ (X ↘ S) := by
  induction r with
  | zero =>
    change (X ↘ S) = 𝟙 X ≫ (X ↘ S)
    exact (Category.id_comp _).symm
  | succ r ih =>
    change projectiveBundleProj (flagData E r).ker ≫ ((flagData E r).space ↘ S) =
      (projectiveBundleProj (flagData E r).ker ≫ (flagData E r).proj) ≫ (X ↘ S)
    rw [ih, Category.assoc]

/-- If `X` is proper over `S`, then every flag bundle stage `(flagData E r).space` is proper over
`S`. -/
instance isProper_flagData {S : Scheme.{u}} [Scheme.Over X S] [IsProper (X ↘ S)]
    (E : FiniteLocallyFreeSheaf X) : (r : ℕ) → IsProper ((flagData E r).space ↘ S)
  | 0 => show IsProper (X ↘ S) from inferInstance
  | r + 1 => by
    have _ : IsProper ((flagData E r).space ↘ S) := isProper_flagData E r
    change IsProper (projectiveBundleProj (flagData E r).ker ≫ ((flagData E r).space ↘ S))
    infer_instance

/-- The tautological kernel bundle `K_r` has rank `E.rank (π_r y) - r` everywhere. -/
theorem rank_flagData_ker (E : FiniteLocallyFreeSheaf X) (r : ℕ) (y : (flagData E r).space) :
    (flagData E r).ker.rank y = E.rank ((flagData E r).proj.base y) - r := by
  induction r with
  | zero =>
    change E.rank y = E.rank ((𝟙 X : X ⟶ X).base y) - 0
    simp only [Nat.sub_zero]
    rfl
  | succ r ih =>
    have h1 : (tautologicalKernel (flagData E r).ker).rank y =
        (flagData E r).ker.rank ((projectiveBundleProj (flagData E r).ker).base y) - 1 :=
      rank_tautologicalKernel (flagData E r).ker y
    have h2 := ih ((projectiveBundleProj (flagData E r).ker).base y)
    have hbase : E.rank ((flagData E r).proj.base
          ((projectiveBundleProj (flagData E r).ker).base y)) =
        E.rank ((flagData E (r + 1)).proj.base y) := rfl
    refine h1.trans ?_
    rw [h2, hbase]
    omega

/-- `bnTensPow (projectiveBundleTwist K 1) b ≅ projectiveBundleTwist K b` for `b : ℕ`. -/
private def projectiveBundleTwistPowIso {Y : Scheme.{u}} (K : FiniteLocallyFreeSheaf Y) :
    ∀ b : ℕ, (bnTensPow (projectiveBundleTwist K 1) b).obj ≅ (projectiveBundleTwist K b).obj
  | 0 => (projectiveBundleTwistZeroIso K).symm
  | b + 1 =>
      (projectiveBundleTwistPowIso K b ⊗ᵢ Iso.refl _) ≪≫
        projectiveBundleTwistTensorIso K (b : ℤ) 1 ≪≫
        eqToIso (by push_cast; rfl)

end FlagTower

/-! ### Section 3: Flag-Bundle Pushforward Matching `flagPush` -/

section FlagPushforward

variable (k : Type u) [Field k] {X : Scheme.{u}} [Scheme.Over X (Spec (.of k))]
variable [IsProper (X ↘ Spec (.of k))]

/-- **Recursive Euler-characteristic pushforward on the flag tower.**
For a bundle `E` on a proper scheme `X / k` with a line-bundle filtration `HasLineBundleFiltration
n E L` whose monomial Euler characteristics are computed by `u : Fin n → EvenCohom g n` and `m`,
every tautological line-bundle monomial `∏_{i < r} H_i^{p_i}` on `X_r` (`r ≤ n`) twisted by
`π_r^* (∏_a L_a^{e₀ a} ⊗ T)` has finite cohomology and Euler characteristic
`integral (flagPush r p u * (∏ a, u a ^ e₀ a) * m)`. -/
theorem hasFiniteCohom_and_eulerChar_flagBundle
    {g n : ℕ} (E : FiniteLocallyFreeSheaf X) (L : Fin n → FiniteLocallyFreeSheaf X)
    (hfil : HasLineBundleFiltration n E L) (T : FiniteLocallyFreeSheaf X)
    (u : Fin n → EvenCohom g n) (m : EvenCohom g n)
    (hEval : ∀ e : Fin n → ℕ,
      HasFiniteCohom k X ((tensorProdPow L e).obj ⊗ T.obj) ∧
        (eulerChar k ((tensorProdPow L e).obj ⊗ T.obj) : ℚ) =
          integral ((∏ a : Fin n, u a ^ e a) * m)) :
    ∀ (r : ℕ), r ≤ n → ∀ (p : Fin r → ℕ) (e₀ : Fin n → ℕ),
      HasFiniteCohom k (flagData E r).space
        ((tensorProdPow (flagData E r).line p).obj ⊗
          ((FiniteLocallyFreeSheaf.pullback (flagData E r).proj).obj
            (tensorProdPow L e₀ ⊗ T)).obj) ∧
      (eulerChar k
        ((tensorProdPow (flagData E r).line p).obj ⊗
          ((FiniteLocallyFreeSheaf.pullback (flagData E r).proj).obj
            (tensorProdPow L e₀ ⊗ T)).obj) : ℚ) =
        integral (flagPush r p u * ((∏ a : Fin n, u a ^ e₀ a) * m)) := by
  intro r
  induction r with
  | zero =>
    intro _ p e₀
    dsimp only [flagData, flagDataZero]
    have hbase := hEval e₀
    let eId : ((FiniteLocallyFreeSheaf.pullback (𝟙 X)).obj
          (tensorProdPow L e₀ ⊗ T)).obj ≅ (tensorProdPow L e₀ ⊗ T).obj :=
      flfIsoObj ((FiniteLocallyFreeSheaf.pullbackId X).app (tensorProdPow L e₀ ⊗ T))
    let eIso : (tensorProdPow Fin.elim0 p).obj ⊗
          ((FiniteLocallyFreeSheaf.pullback (𝟙 X)).obj (tensorProdPow L e₀ ⊗ T)).obj ≅
        (tensorProdPow L e₀).obj ⊗ T.obj :=
      λ_ _ ≪≫ eId
    refine ⟨HasFiniteCohom.of_iso k eIso.symm hbase.1, ?_⟩
    refine (congrArg (Int.cast : ℤ → ℚ) (eulerChar_congr k eIso)).trans ?_
    rw [hbase.2, flagPush_zero, one_mul]
  | succ r ihr =>
    intro hrn p e₀
    dsimp only [flagData, flagDataStep]
    let D := flagData E r
    let pStep : projectiveBundle D.ker ⟶ D.space := projectiveBundleProj D.ker
    have hrn' : r ≤ n := Nat.le_of_succ_le hrn
    -- Step A: Push down from `X_{r+1} = ℙ(K_r)` to `X_r` via `ProjectiveBundleCohom`.
    let q₀ : Fin r → ℕ := fun i ↦ p i.castSucc
    let b₀ : ℕ := p (Fin.last r)
    let baseTwist : FiniteLocallyFreeSheaf D.space :=
      tensorProdPow D.line q₀ ⊗
        (FiniteLocallyFreeSheaf.pullback D.proj).obj (tensorProdPow L e₀ ⊗ T)
    have hker_pos : ∀ y : D.space, 1 ≤ D.ker.rank y := fun y ↦ by
      rw [rank_flagData_ker E r y, hfil.rank_eq]
      omega
    have hline_cast : ∀ i : Fin r,
        flagStepLine D i.castSucc = (FiniteLocallyFreeSheaf.pullback pStep).obj (D.line i) :=
      fun i ↦ Fin.snoc_castSucc _ _ i
    have hline_last : flagStepLine D (Fin.last r) = projectiveBundleTwist D.ker 1 :=
      Fin.snoc_last _ _
    let ePullBase : ((FiniteLocallyFreeSheaf.pullback pStep).obj baseTwist).obj ≅
        (tensorProdPow (fun i : Fin r ↦ flagStepLine D i.castSucc) q₀).obj ⊗
          ((FiniteLocallyFreeSheaf.pullback (pStep ≫ D.proj)).obj
            (tensorProdPow L e₀ ⊗ T)).obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj pStep baseTwist) ≪≫
        (Scheme.Modules.pullbackTensorLeftIso pStep _).app _ ≪≫
        ((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj pStep _).symm ≪≫
            tensorProdPowPullbackIso pStep D.line q₀ ≪≫
            tensorProdPowCongr (fun i ↦ eqToIso (by rw [hline_cast i])) (fun _ ↦ rfl)) ⊗ᵢ
          (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj pStep _).symm ≪≫
            flfIsoObj ((FiniteLocallyFreeSheaf.pullbackComp pStep D.proj).app _)))
    let eLastPow : (bnTensPow (flagStepLine D (Fin.last r)) b₀).obj ≅
        (projectiveBundleTwist D.ker b₀).obj :=
      eqToIso (by rw [hline_last]) ≪≫ projectiveBundleTwistPowIso D.ker b₀
    let eUp : ((FiniteLocallyFreeSheaf.pullback pStep).obj baseTwist).obj ⊗
          (projectiveBundleTwist D.ker b₀).obj ≅
        (tensorProdPow (flagStepLine D) p).obj ⊗
          ((FiniteLocallyFreeSheaf.pullback (pStep ≫ D.proj)).obj
            (tensorProdPow L e₀ ⊗ T)).obj :=
      (ePullBase ⊗ᵢ eLastPow.symm) ≪≫ α_ _ _ _ ≪≫
        (Iso.refl _ ⊗ᵢ β_ _ _) ≪≫ (α_ _ _ _).symm
    -- Step B: Peel `K_r = F_r ⊆ ⋯ ⊆ F_0 = π_r^* E` on `X_r`.
    have hpeel : ∀ (k' : ℕ) (hk' : k' ≤ r) (b : ℕ) (q : Fin r → ℕ),
        HasFiniteCohom k D.space
          (((_root_.SheafOfModules.symmetricPower D.space.sheaf b).obj
              (D.chain ⟨k', by omega⟩).obj) ⊗
            (tensorProdPow D.line q ⊗
              (FiniteLocallyFreeSheaf.pullback D.proj).obj (tensorProdPow L e₀ ⊗ T)).obj) ∧
        (eulerChar k
          (((_root_.SheafOfModules.symmetricPower D.space.sheaf b).obj
              (D.chain ⟨k', by omega⟩).obj) ⊗
            (tensorProdPow D.line q ⊗
              (FiniteLocallyFreeSheaf.pullback D.proj).obj (tensorProdPow L e₀ ⊗ T)).obj) : ℚ) =
          ∑ S ∈ (Finset.univ : Finset (Fin k')).powerset.filter (fun S ↦ S.card ≤ b),
            ((-1 : ℚ) ^ S.card) *
              integral (flagPush r
                  (fun i ↦ q i + if h : i.1 < k' then if (⟨i.1, h⟩ : Fin k') ∈ S then 1 else 0
                    else 0) u *
                completeSym u (b - S.card) * ((∏ a : Fin n, u a ^ e₀ a) * m)) := by
      intro k'
      induction k' with
      | zero =>
        intro _ b q
        let Tq : FiniteLocallyFreeSheaf D.space :=
          tensorProdPow D.line q ⊗
            (FiniteLocallyFreeSheaf.pullback D.proj).obj (tensorProdPow L e₀ ⊗ T)
        have hFilPull : HasLineBundleFiltration n
            ((FiniteLocallyFreeSheaf.pullback D.proj).obj E)
            (fun a ↦ (FiniteLocallyFreeSheaf.pullback D.proj).obj (L a)) :=
          hfil.pullback D.proj
        let intLin : EvenCohom g n →ₗ[ℚ] ℚ :=
          { toFun := integral
            map_add' := integral_add
            map_smul' := fun c x ↦ by simp [integral_smul] }
        have hintLin : ∀ x : EvenCohom g n, intLin x = integral x := fun _ ↦ rfl
        have hEvalPull : ∀ e : Fin n → ℕ, (∑ a : Fin n, e a) = b →
            HasFiniteCohom k D.space
              ((tensorProdPow (fun a ↦ (FiniteLocallyFreeSheaf.pullback D.proj).obj (L a)) e).obj ⊗
                Tq.obj) ∧
            (eulerChar k
              ((tensorProdPow (fun a ↦ (FiniteLocallyFreeSheaf.pullback D.proj).obj (L a)) e).obj ⊗
                Tq.obj) : ℚ) =
              intLin ((∏ a : Fin n, u a ^ e a) *
                (flagPush r q u * ((∏ a : Fin n, u a ^ e₀ a) * m))) := by
          intro e _
          have hr_res := ihr hrn' q (fun a ↦ e a + e₀ a)
          let eTensor :
              ((FiniteLocallyFreeSheaf.pullback D.proj).obj (tensorProdPow L e)).obj ⊗
                ((FiniteLocallyFreeSheaf.pullback D.proj).obj (tensorProdPow L e₀ ⊗ T)).obj ≅
              ((FiniteLocallyFreeSheaf.pullback D.proj).obj
                (tensorProdPow L (fun a ↦ e a + e₀ a) ⊗ T)).obj :=
            ((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj D.proj (tensorProdPow L e)) ⊗ᵢ
                eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj D.proj
                  (tensorProdPow L e₀ ⊗ T))) ≪≫
              ((Scheme.Modules.pullbackTensorLeftIso D.proj _).app _).symm ≪≫
              (Scheme.Modules.pullback D.proj).mapIso
                ((α_ _ _ _).symm ≪≫ (tensorProdPowAddIso L e e₀ ⊗ᵢ Iso.refl T.obj)) ≪≫
              eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj D.proj
                (tensorProdPow L (fun a ↦ e a + e₀ a) ⊗ T)).symm)
          let eIso :
              (tensorProdPow (fun a ↦ (FiniteLocallyFreeSheaf.pullback D.proj).obj (L a)) e).obj ⊗
                Tq.obj ≅
              (tensorProdPow D.line q).obj ⊗
                ((FiniteLocallyFreeSheaf.pullback D.proj).obj
                  (tensorProdPow L (fun a ↦ e a + e₀ a) ⊗ T)).obj :=
            ((tensorProdPowPullbackIso D.proj L e).symm ⊗ᵢ Iso.refl Tq.obj) ≪≫
              (α_ _ _ _).symm ≪≫ (β_ _ _ ⊗ᵢ Iso.refl _) ≪≫ α_ _ _ _ ≪≫
              (Iso.refl _ ⊗ᵢ eTensor)
          refine ⟨HasFiniteCohom.of_iso k eIso.symm hr_res.1, ?_⟩
          rw [eulerChar_congr k eIso, hr_res.2, hintLin]
          congr 1
          have hprod : (∏ a : Fin n, u a ^ (e a + e₀ a)) =
              (∏ a : Fin n, u a ^ e a) * (∏ a : Fin n, u a ^ e₀ a) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun a _ ↦ pow_add (u a) (e a) (e₀ a)
          rw [hprod]
          ring
        obtain ⟨hfinE, hchiE⟩ := hasFiniteCohom_and_eulerChar_symmetricPower_of_filtration
          k intLin hFilPull u Tq (flagPush r q u * ((∏ a : Fin n, u a ^ e₀ a) * m)) b hEvalPull
        let eSym0 : ((_root_.SheafOfModules.symmetricPower D.space.sheaf b).obj
              (D.chain ⟨0, by omega⟩).obj) ⊗ Tq.obj ≅
            ((_root_.SheafOfModules.symmetricPower D.space.sheaf b).obj
              ((FiniteLocallyFreeSheaf.pullback D.proj).obj E).obj) ⊗ Tq.obj :=
          ((_root_.SheafOfModules.symmetricPower D.space.sheaf b).mapIso D.chainZeroIso) ⊗ᵢ
            Iso.refl Tq.obj
        refine ⟨HasFiniteCohom.of_iso k eSym0.symm hfinE, ?_⟩
        refine (congrArg (Int.cast : ℤ → ℚ) (eulerChar_congr k eSym0)).trans (hchiE.trans ?_)
        have hfilt : (Finset.univ : Finset (Fin 0)).powerset.filter (fun S ↦ S.card ≤ b) = {∅} := by
          ext S
          simp [Finset.eq_empty_of_isEmpty S]
        rw [hfilt, Finset.sum_singleton, hintLin]
        simp only [Finset.card_empty, pow_zero, one_mul, Nat.sub_zero, Nat.not_lt_zero,
          dite_false, add_zero]
        congr 1
        ring
      | succ k' ihk =>
        intro hk' b q
        have hk'_lt : k' < r := Nat.lt_of_succ_le hk'
        let i₀ : Fin r := ⟨k', hk'_lt⟩
        have hS_step := D.chainShortExact i₀
        have hL_rank : ∀ y : D.space, (D.line i₀).rank y = 1 := D.rank_line i₀
        let Tq : FiniteLocallyFreeSheaf D.space :=
          tensorProdPow D.line q ⊗
            (FiniteLocallyFreeSheaf.pullback D.proj).obj (tensorProdPow L e₀ ⊗ T)
        cases b with
        | zero =>
          obtain ⟨hfin0, hchi0⟩ := ihk (Nat.le_of_succ_le hk') 0 q
          let e0 : ((_root_.SheafOfModules.symmetricPower D.space.sheaf 0).obj
                (D.chain i₀.succ).obj) ⊗ Tq.obj ≅
              ((_root_.SheafOfModules.symmetricPower D.space.sheaf 0).obj
                (D.chain i₀.castSucc).obj) ⊗ Tq.obj :=
            (((_root_.SheafOfModules.symmetricPowerZeroIso D.space.sheaf).app (D.chain i₀.succ).obj
              ≪≫ Iso.refl (𝟙_ D.space.Modules) ≪≫
              ((_root_.SheafOfModules.symmetricPowerZeroIso D.space.sheaf).app
                (D.chain i₀.castSucc).obj).symm) ⊗ᵢ Iso.refl Tq.obj)
          refine ⟨HasFiniteCohom.of_iso k e0.symm hfin0, ?_⟩
          refine (congrArg (Int.cast : ℤ → ℚ) (eulerChar_congr k e0)).trans (hchi0.trans ?_)
          have hfilt1 : (Finset.univ : Finset (Fin k')).powerset.filter (fun S ↦ S.card ≤ 0) =
              {∅} := by
            ext S; simp [Finset.card_eq_zero]
          have hfilt2 : (Finset.univ : Finset (Fin (k' + 1))).powerset.filter
              (fun S ↦ S.card ≤ 0) = {∅} := by
            ext S; simp [Finset.card_eq_zero]
          rw [hfilt1, hfilt2, Finset.sum_singleton, Finset.sum_singleton]
          simp
        | succ b' =>
          have hfin_all : ∀ a m' : ℕ, a + m' = b' + 1 →
              HasFiniteCohom k D.space
                (((_root_.SheafOfModules.symmetricPower D.space.sheaf m').obj
                    (D.chain i₀.castSucc).obj ⊗
                  (_root_.SheafOfModules.symmetricPower D.space.sheaf a).obj (D.line i₀).obj) ⊗
                  Tq.obj) := by
            intro a m' _
            let q' : Fin r → ℕ := fun i ↦ q i + if i = i₀ then a else 0
            obtain ⟨hfin_m', _⟩ := ihk (Nat.le_of_succ_le hk') m' q'
            let eShift :
                (((_root_.SheafOfModules.symmetricPower D.space.sheaf m').obj
                    (D.chain i₀.castSucc).obj ⊗
                  (_root_.SheafOfModules.symmetricPower D.space.sheaf a).obj (D.line i₀).obj) ⊗
                  Tq.obj) ≅
                ((_root_.SheafOfModules.symmetricPower D.space.sheaf m').obj
                    (D.chain i₀.castSucc).obj) ⊗
                  (tensorProdPow D.line q' ⊗
                    (FiniteLocallyFreeSheaf.pullback D.proj).obj (tensorProdPow L e₀ ⊗ T)).obj :=
              ((Iso.refl _ ⊗ᵢ symmetricPowerIsoTensorPow (D.line i₀) hL_rank a) ⊗ᵢ Iso.refl _) ≪≫
                α_ _ _ _ ≪≫
                (Iso.refl _ ⊗ᵢ ((α_ _ _ _).symm ≪≫
                  ((β_ _ _ ≪≫ tensorProdPowMulSingleIso D.line q i₀ a) ⊗ᵢ Iso.refl _)))
            exact HasFiniteCohom.of_iso k eShift.symm hfin_m'
          have hsub := hasFiniteCohom_and_eulerChar_symmetricPower_sub_of_invertible_quot
            k D.space hL_rank hS_step Tq.obj b' hfin_all
          refine ⟨hsub.2.1, ?_⟩
          let q1 : Fin r → ℕ := fun i ↦ q i + if i = i₀ then 1 else 0
          let eOne :
              (((_root_.SheafOfModules.symmetricPower D.space.sheaf b').obj
                  (D.chain i₀.castSucc).obj ⊗ (D.line i₀).obj) ⊗ Tq.obj) ≅
              ((_root_.SheafOfModules.symmetricPower D.space.sheaf b').obj
                  (D.chain i₀.castSucc).obj) ⊗
                (tensorProdPow D.line q1 ⊗
                  (FiniteLocallyFreeSheaf.pullback D.proj).obj (tensorProdPow L e₀ ⊗ T)).obj :=
            ((Iso.refl _ ⊗ᵢ (tensorPowOneIso (D.line i₀)).symm) ⊗ᵢ Iso.refl _) ≪≫
              α_ _ _ _ ≪≫
              (Iso.refl _ ⊗ᵢ ((α_ _ _ _).symm ≪≫
                ((β_ _ _ ≪≫ tensorProdPowMulSingleIso D.line q i₀ 1) ⊗ᵢ Iso.refl _)))
          obtain ⟨_, hchi_no⟩ := ihk (Nat.le_of_succ_le hk') (b' + 1) q
          obtain ⟨_, hchi_yes⟩ := ihk (Nat.le_of_succ_le hk') b' q1
          have hchi_int :
              eulerChar k
                (((_root_.SheafOfModules.symmetricPower D.space.sheaf (b' + 1)).obj
                    (D.chain ⟨k' + 1, by omega⟩).obj) ⊗ Tq.obj) =
              eulerChar k
                (((_root_.SheafOfModules.symmetricPower D.space.sheaf (b' + 1)).obj
                    (D.chain ⟨k', by omega⟩).obj) ⊗ Tq.obj) -
              eulerChar k
                (((_root_.SheafOfModules.symmetricPower D.space.sheaf b').obj
                    (D.chain ⟨k', by omega⟩).obj) ⊗
                  (tensorProdPow D.line q1 ⊗
                    (FiniteLocallyFreeSheaf.pullback D.proj).obj (tensorProdPow L e₀ ⊗ T)).obj) :=
            hsub.2.2.2.2.trans (congrArg _ (eulerChar_congr k eOne))
          have hchi_sub :
              (eulerChar k
                (((_root_.SheafOfModules.symmetricPower D.space.sheaf (b' + 1)).obj
                    (D.chain ⟨k' + 1, by omega⟩).obj) ⊗ Tq.obj) : ℚ) =
              (eulerChar k
                (((_root_.SheafOfModules.symmetricPower D.space.sheaf (b' + 1)).obj
                    (D.chain ⟨k', by omega⟩).obj) ⊗ Tq.obj) : ℚ) -
              (eulerChar k
                (((_root_.SheafOfModules.symmetricPower D.space.sheaf b').obj
                    (D.chain ⟨k', by omega⟩).obj) ⊗
                  (tensorProdPow D.line q1 ⊗
                    (FiniteLocallyFreeSheaf.pullback D.proj).obj (tensorProdPow L e₀ ⊗ T)).obj) :
                ℚ) := by
            exact_mod_cast hchi_int
          rw [hchi_sub, hchi_no, hchi_yes]
          let term : Finset (Fin (k' + 1)) → ℚ := fun S ↦
            ((-1 : ℚ) ^ S.card) *
              integral (flagPush r
                  (fun i ↦ q i + if h : i.1 < k' + 1 then
                    if (⟨i.1, h⟩ : Fin (k' + 1)) ∈ S then 1 else 0 else 0) u *
                completeSym u (b' + 1 - S.card) * ((∏ a : Fin n, u a ^ e₀ a) * m))
          have hrhs_split :
              (∑ S ∈ (Finset.univ : Finset (Fin (k' + 1))).powerset.filter
                  (fun S ↦ S.card ≤ b' + 1), term S) =
              (∑ S ∈ ((Finset.univ : Finset (Fin (k' + 1))).powerset.filter
                  (fun S ↦ S.card ≤ b' + 1)).filter (fun S ↦ Fin.last k' ∉ S), term S) +
              (∑ S ∈ ((Finset.univ : Finset (Fin (k' + 1))).powerset.filter
                  (fun S ↦ S.card ≤ b' + 1)).filter (fun S ↦ Fin.last k' ∈ S), term S) :=
            (Finset.sum_filter_add_sum_filter_not _ (fun S ↦ Fin.last k' ∈ S) term).symm.trans
              (add_comm _ _)
          rw [hrhs_split, sub_eq_add_neg]
          congr 1
          · refine Finset.sum_bij (fun S _ ↦ S.map Fin.castSuccEmb) ?_ ?_ ?_ ?_
            · intro S hS
              have hcard := (Finset.mem_filter.mp hS).2
              simp [hcard, Fin.castSucc_ne_last]
            · intro S₁ _ S₂ _ h; exact Finset.map_injective Fin.castSuccEmb h
            · intro S hS
              have hS1 := Finset.mem_filter.mp hS
              have hcard := (Finset.mem_filter.mp hS1.1).2
              have hnot := hS1.2
              let S₀ : Finset (Fin k') :=
                S.preimage Fin.castSucc (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)
              have hmap : S₀.map Fin.castSuccEmb = S := by
                ext a; refine Fin.lastCases ?_ ?_ a
                · simp [S₀, hnot, Fin.castSucc_ne_last]
                · intro j
                  rw [Finset.mem_map]
                  simp only [Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right]
                  exact Finset.mem_preimage
              refine ⟨S₀, ?_, hmap⟩
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
              rw [← Finset.card_map Fin.castSuccEmb, hmap]
              exact hcard
            · intro S _
              dsimp only [term]
              rw [Finset.card_map]
              have hq_eq : (fun i : Fin r ↦ q i + if h : i.1 < k' then
                    if (⟨i.1, h⟩ : Fin k') ∈ S then 1 else 0 else 0) =
                  fun i : Fin r ↦ q i + if h : i.1 < k' + 1 then
                    if (⟨i.1, h⟩ : Fin (k' + 1)) ∈ S.map Fin.castSuccEmb then 1 else 0 else 0 := by
                funext i
                by_cases hlt : i.1 < k'
                · have hlt' : i.1 < k' + 1 := Nat.lt_succ_of_lt hlt
                  have heq : (⟨i.1, hlt'⟩ : Fin (k' + 1)) = (⟨i.1, hlt⟩ : Fin k').castSucc := rfl
                  simp only [hlt, hlt', dite_true, heq, Finset.mem_map, Fin.castSuccEmb_apply,
                    Fin.castSucc_inj, exists_eq_right]
                · by_cases hlt' : i.1 < k' + 1
                  · have hi : i.1 = k' := by omega
                    have hlast : (⟨i.1, hlt'⟩ : Fin (k' + 1)) = Fin.last k' :=
                      Fin.ext (by simp only [Fin.val_last]; exact hi)
                    have hnot : Fin.last k' ∉ S.map Fin.castSuccEmb := by
                      simp [Fin.castSucc_ne_last]
                    simp only [hlt, hlt', dite_false, dite_true, hlast, hnot, ite_false]
                  · simp only [hlt, hlt', dite_false]
              rw [hq_eq]
          · rw [← Finset.sum_neg_distrib]
            refine Finset.sum_bij (fun S _ ↦ insert (Fin.last k') (S.map Fin.castSuccEmb))
              ?_ ?_ ?_ ?_
            · intro S hS
              have hcard := (Finset.mem_filter.mp hS).2
              have hnot : Fin.last k' ∉ S.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
              simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
                Finset.card_insert_of_notMem hnot, Finset.card_map, Finset.mem_insert, true_or,
                and_true]
              omega
            · intro S₁ _ S₂ _ h
              have h1 : Fin.last k' ∉ S₁.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
              have h2 : Fin.last k' ∉ S₂.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
              have heq := congrArg (fun U ↦ U.erase (Fin.last k')) h
              simp only [Finset.erase_insert h1, Finset.erase_insert h2] at heq
              exact Finset.map_injective Fin.castSuccEmb heq
            · intro S hS
              have hS1 := Finset.mem_filter.mp hS
              have hcard := (Finset.mem_filter.mp hS1.1).2
              have hmem := hS1.2
              let S₀ : Finset (Fin k') :=
                (S.erase (Fin.last k')).preimage Fin.castSucc
                  (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)
              have hmap : insert (Fin.last k') (S₀.map Fin.castSuccEmb) = S := by
                ext a; refine Fin.lastCases ?_ ?_ a
                · simp [S₀, hmem]
                · intro j
                  rw [Finset.mem_insert, Finset.mem_map]
                  simp only [Fin.castSucc_ne_last, false_or, Fin.castSuccEmb_apply,
                    Fin.castSucc_inj, exists_eq_right]
                  dsimp only [S₀]
                  exact Finset.mem_preimage.trans (by
                    rw [Finset.mem_erase]
                    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Fin.castSucc_ne_last j, h⟩⟩)
              refine ⟨S₀, ?_, hmap⟩
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
              have hnot : Fin.last k' ∉ S₀.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
              have hc : S.card = S₀.card + 1 := by
                rw [← hmap, Finset.card_insert_of_notMem hnot, Finset.card_map]
              omega
            · intro S _
              dsimp only [term]
              have hnot : Fin.last k' ∉ S.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
              rw [Finset.card_insert_of_notMem hnot, Finset.card_map, pow_succ, Nat.succ_sub_succ]
              have hq_eq : (fun i : Fin r ↦ q1 i + if h : i.1 < k' then
                    if (⟨i.1, h⟩ : Fin k') ∈ S then 1 else 0 else 0) =
                  fun i : Fin r ↦ q i + if h : i.1 < k' + 1 then
                    if (⟨i.1, h⟩ : Fin (k' + 1)) ∈ insert (Fin.last k') (S.map Fin.castSuccEmb)
                    then 1 else 0 else 0 := by
                have hi₀ : i₀.1 = k' := rfl
                funext i
                dsimp only [q1]
                by_cases hlt : i.1 < k'
                · have hlt' : i.1 < k' + 1 := Nat.lt_succ_of_lt hlt
                  have hne : i ≠ i₀ := fun h ↦ by subst h; exact lt_irrefl k' hlt
                  have heq : (⟨i.1, hlt'⟩ : Fin (k' + 1)) = (⟨i.1, hlt⟩ : Fin k').castSucc := rfl
                  have hne_last : (⟨i.1, hlt⟩ : Fin k').castSucc ≠ Fin.last k' :=
                    Fin.castSucc_ne_last _
                  simp only [hlt, hlt', dite_true, hne, ite_false, add_zero, heq, Finset.mem_insert,
                    hne_last, false_or, Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj,
                    exists_eq_right]
                · by_cases hlt' : i.1 < k' + 1
                  · have hi : i = i₀ := Fin.ext (by omega)
                    have hlast : (⟨i.1, hlt'⟩ : Fin (k' + 1)) = Fin.last k' :=
                      Fin.ext (by simp only [Fin.val_last]; omega)
                    simp only [hlt, hlt', dite_false, dite_true, hlast, Finset.mem_insert,
                      true_or, ite_true, add_zero]
                    simp only [hi, ite_true]
                  · have hne : i ≠ i₀ := fun h ↦ by subst h; exact hlt' (Nat.lt_succ_self k')
                    simp only [hlt, hlt', dite_false, hne, ite_false, add_zero]
              rw [hq_eq]
              ring
    -- Evaluate `hpeel` at `k' = r`, `b = b₀`, `q = q₀`, and connect to `X_{r+1}` via `eUp`.
    obtain ⟨hfinK, hchiK⟩ := hpeel r le_rfl b₀ q₀
    let eSymK : baseTwist.obj ⊗
          (_root_.SheafOfModules.symmetricPower D.space.sheaf b₀).obj D.ker.obj ≅
        ((_root_.SheafOfModules.symmetricPower D.space.sheaf b₀).obj
          (D.chain ⟨r, Nat.lt_succ_self r⟩).obj) ⊗ baseTwist.obj :=
      β_ _ _ ≪≫
        (((_root_.SheafOfModules.symmetricPower D.space.sheaf b₀).mapIso D.chainLastIso.symm) ⊗ᵢ
          Iso.refl baseTwist.obj)
    have hfinBase : HasFiniteCohom k D.space
        (baseTwist.obj ⊗ (_root_.SheafOfModules.symmetricPower D.space.sheaf b₀).obj D.ker.obj) :=
      HasFiniteCohom.of_iso k eSymK.symm hfinK
    have hpb := hasFiniteCohom_and_eulerChar_projectiveBundle_twist_nat k D.ker baseTwist
      hker_pos b₀
    have hfinUp : HasFiniteCohom k (projectiveBundle D.ker)
        (((FiniteLocallyFreeSheaf.pullback pStep).obj baseTwist).obj ⊗
          (projectiveBundleTwist D.ker b₀).obj) :=
      hpb.1.mpr hfinBase
    refine ⟨HasFiniteCohom.of_iso k eUp hfinUp, ?_⟩
    refine (congrArg (Int.cast : ℤ → ℚ) (eulerChar_congr k eUp).symm).trans ?_
    rw [hpb.2 hfinBase, eulerChar_congr k eSymK, hchiK]
    change _ = integral
      ((∑ S ∈ (Finset.univ : Finset (Fin r)).powerset.filter (fun S ↦ S.card ≤ b₀),
        ((-1 : ℚ) ^ S.card) •
          (flagPush r (fun i ↦ q₀ i + if i ∈ S then 1 else 0) u *
            completeSym u (b₀ - S.card))) * ((∏ a : Fin n, u a ^ e₀ a) * m))
    rw [Finset.sum_mul, integral_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [smul_mul_assoc, integral_smul]
    have hfun : (fun i : Fin r ↦ q₀ i + if h : i.1 < r then
          if (⟨i.1, h⟩ : Fin r) ∈ S then 1 else 0 else 0) =
        fun i : Fin r ↦ q₀ i + if i ∈ S then 1 else 0 := by
      funext i
      simp [i.2]
    rw [hfun]

end FlagPushforward

/-! ### Section 4: Koszul Pushforward Vanishing -/

section KoszulVanishing

variable (k : Type u) [Field k] {X : Scheme.{u}} [Scheme.Over X (Spec (.of k))]
variable [IsProper (X ↘ Spec (.of k))]

/-- **Koszul pushforward vanishing theorem.**
Let `E` be a finite locally free sheaf on a proper scheme `X / k` with a line-bundle filtration
`HasLineBundleFiltration n E L` whose monomial Euler characteristics are given by
`u : Fin n → EvenCohom g n` and `m : EvenCohom g n`. Let `r ≤ n` and `v : ℕ`.
If the `v`-fold direct sum `(Q_r^∨)^{⊕ v}` of the dual tautological quotient bundle on the `r`-step
flag bundle `X_r` admits an epimorphism onto `𝒪_{X_r}`, then
`integral (koszulPush r v u * m) = 0`. -/
theorem integral_koszulPush_eq_zero_of_epi
    {g n r v : ℕ} (hrn : r ≤ n)
    (E : FiniteLocallyFreeSheaf X) (L : Fin n → FiniteLocallyFreeSheaf X)
    (hfil : HasLineBundleFiltration n E L) (T : FiniteLocallyFreeSheaf X)
    (u : Fin n → EvenCohom g n) (m : EvenCohom g n)
    (hEval : ∀ e : Fin n → ℕ,
      HasFiniteCohom k X ((tensorProdPow L e).obj ⊗ T.obj) ∧
        (eulerChar k ((tensorProdPow L e).obj ⊗ T.obj) : ℚ) =
          integral ((∏ a : Fin n, u a ^ e a) * m))
    (φ : have : HasFiniteBiproducts (flagData E r).space.Modules := Abelian.hasFiniteBiproducts
      (⨁ fun _ : Fin v ↦ (FiniteLocallyFreeSheaf.dual (flagData E r).quot).obj) ⟶
        𝟙_ (flagData E r).space.Modules)
    [Epi φ] :
    integral (koszulPush r v u * m) = 0 := by
  let D := flagData E r
  let B : FiniteLocallyFreeSheaf D.space := FiniteLocallyFreeSheaf.dual D.quot
  let Bv : FiniteLocallyFreeSheaf D.space := bundlePow B v
  let Tv : FiniteLocallyFreeSheaf D.space :=
    tensorProdPow D.line (fun _ ↦ v) ⊗ (FiniteLocallyFreeSheaf.pullback D.proj).obj T
  have hBasePull : ∀ p : Fin r → ℕ,
      HasFiniteCohom k D.space
        ((tensorProdPow D.line p).obj ⊗ ((FiniteLocallyFreeSheaf.pullback D.proj).obj T).obj) ∧
      (eulerChar k
        ((tensorProdPow D.line p).obj ⊗ ((FiniteLocallyFreeSheaf.pullback D.proj).obj T).obj) : ℚ) =
        integral (flagPush r p u * m) := by
    intro p
    obtain ⟨hfin0, hchi0⟩ :=
      hasFiniteCohom_and_eulerChar_flagBundle k E L hfil T u m hEval r hrn p (fun _ ↦ 0)
    let e0 : ((FiniteLocallyFreeSheaf.pullback D.proj).obj
          (tensorProdPow L (fun _ ↦ 0) ⊗ T)).obj ≅
        ((FiniteLocallyFreeSheaf.pullback D.proj).obj T).obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj D.proj _) ≪≫
        (Scheme.Modules.pullback D.proj).mapIso ((tensorProdPowZeroIso L ⊗ᵢ Iso.refl T.obj) ≪≫
          λ_ T.obj) ≪≫
        eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj D.proj T).symm
    refine ⟨HasFiniteCohom.of_iso k (Iso.refl _ ⊗ᵢ e0) hfin0, ?_⟩
    rw [← eulerChar_congr k (Iso.refl _ ⊗ᵢ e0), hchi0]
    simp
  have hCancel : ∀ b : Fin r → Fin (v + 1),
      HasFiniteCohom k D.space
        ((tensorProdPow (fun i ↦ FiniteLocallyFreeSheaf.dual (D.line i)) (fun i ↦ (b i).1)).obj ⊗
          Tv.obj) ∧
      (eulerChar k
        ((tensorProdPow (fun i ↦ FiniteLocallyFreeSheaf.dual (D.line i)) (fun i ↦ (b i).1)).obj ⊗
          Tv.obj) : ℚ) =
        integral (flagPush r (fun i ↦ v - (b i).1) u * m) := by
    intro b
    have hle : ∀ i : Fin r, (b i).1 ≤ v := fun i ↦ Nat.lt_succ_iff.mp (b i).2
    let eIso :
        (tensorProdPow (fun i ↦ FiniteLocallyFreeSheaf.dual (D.line i)) (fun i ↦ (b i).1)).obj ⊗
          Tv.obj ≅
        (tensorProdPow D.line (fun i ↦ v - (b i).1)).obj ⊗
          ((FiniteLocallyFreeSheaf.pullback D.proj).obj T).obj :=
      (α_ _ _ _).symm ≪≫
        (tensorProdPowDualCancelIso D.line D.rank_line hle ⊗ᵢ Iso.refl _)
    obtain ⟨hfinp, hchip⟩ := hBasePull (fun i ↦ v - (b i).1)
    refine ⟨HasFiniteCohom.of_iso k eIso.symm hfinp, ?_⟩
    rw [eulerChar_congr k eIso, hchip]
  obtain ⟨hfinExt, haltSum⟩ := hasFiniteCohom_and_eulerChar_exteriorPower_altSum_bundlePow
    k D.quotDualFil v Tv (fun b ↦ (hCancel b).1)
  have hrankBv : ∀ y : D.space, Bv.rank y ≤ v * r := fun y ↦ by
    rw [rank_bundlePow, D.quotDualFil.rank_eq y]
  let φ' : Bv.obj ⟶ 𝟙_ D.space.Modules := (bundlePowIsoBiproduct B v).inv ≫ φ
  have : Epi φ' := epi_comp _ _
  have hvanish :
      ∑ j ∈ Finset.range (v * r + 1),
        (-1 : ℤ) ^ j *
          eulerChar k (((_root_.SheafOfModules.exteriorPower D.space.sheaf j).obj Bv.obj) ⊗
            Tv.obj) = 0 :=
    eulerChar_exteriorPower_altSum_eq_zero_of_epi_unit k Bv Tv (v * r) hrankBv φ'
      (fun j _ ↦ hfinExt j)
  have hzero_rat :
      (∑ b : Fin r → Fin (v + 1),
        (∏ i : Fin r, (-1 : ℚ) ^ (b i).1 * (v.choose (b i).1 : ℚ)) *
          integral (flagPush r (fun i ↦ v - (b i).1) u * m)) = 0 := by
    have h0 := congrArg (Int.cast : ℤ → ℚ) (haltSum.symm.trans hvanish)
    rw [Int.cast_zero, Int.cast_sum] at h0
    refine Eq.trans ?_ h0
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Int.cast_mul, (hCancel b).2]
    congr 1
    rw [Int.cast_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    push_cast
    rfl
  -- Reindex `b ↦ fun i ↦ (b i).rev` (`(b i).1 = v - (p i).1`).
  have hkosz :
      integral (koszulPush r v u * m) =
      ∑ b : Fin r → Fin (v + 1),
        (∏ i : Fin r, (-1 : ℚ) ^ (b i).1 * (v.choose (b i).1 : ℚ)) *
          integral (flagPush r (fun i ↦ v - (b i).1) u * m) := by
    change integral ((∑ p : Fin r → Fin (v + 1),
      (∏ i : Fin r, (-1 : ℚ) ^ (v - (p i).1) * (v.choose (p i).1 : ℚ)) •
        flagPush r (fun i ↦ (p i).1) u) * m) = _
    rw [Finset.sum_mul, integral_sum]
    let revEquiv : (Fin r → Fin (v + 1)) ≃ (Fin r → Fin (v + 1)) :=
      Equiv.piCongrRight fun _ ↦ Fin.revPerm
    rw [← Equiv.sum_comp revEquiv]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [smul_mul_assoc, integral_smul]
    have hrev_val : ∀ i : Fin r, (revEquiv b i).1 = v - (b i).1 := fun i ↦ by
      simp [revEquiv, Fin.val_rev]
    have hsub_rev : ∀ i : Fin r, v - (revEquiv b i).1 = (b i).1 := fun i ↦ by
      rw [hrev_val i]
      exact Nat.sub_sub_self (Nat.lt_succ_iff.mp (b i).2)
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hsub_rev i, hrev_val i, Nat.choose_symm (Nat.lt_succ_iff.mp (b i).2)]
    · congr 2
      exact congrArg (fun q ↦ flagPush r q u) (funext hrev_val)
  exact hkosz.trans hzero_rat

end KoszulVanishing

end AlgebraicGeometry

