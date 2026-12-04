/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CurveProductEuler
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.FlagBundleKoszul
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Finite
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Sum
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
public import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

import TauCeti.AlgebraicGeometry.AffineScheme
import TauCeti.AlgebraicGeometry.Cohomology.Affine
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Evaluation Bundle Filtration on Curve Powers

For a smooth proper curve `C / k`, an invertible sheaf `M` on `C`, and `n : ℕ`, let
`D_univ = ∏_{a : Fin n} Δ_{a, n} ⊆ C^{n+1}` be the universal degree-`n` relative effective
Cartier divisor over `C^n`, with projections `π_univ : D_univ ⟶ C^n` and `q_univ : D_univ ⟶ C`.

This module establishes:
1. **Affine pushforward base change** (`isIso_pushforwardBaseChange_app_of_isAffineHom`) without
   flatness of the base change morphism, plus permutation invariance of `koszulPush`.
2. **Global sheaf exactness tools**: pushforward exactness when the left term is supported on a
   closed subscheme affine over the base (`shortExact_pushforward_of_iso_closedImmersion`), the
   quasi-coherent third isomorphism theorem (`thirdIsoShortExact_of_isQuasicoherent`), and the
   divisor-product short exact sequence (`shortExact_idealSheaf_mul`).
3. **Evaluation bundle and line-bundle filtration** (`evalBundle`,
   `hasLineBundleFiltration_evalBundle`): `E_n := (π_univ)_* (q_univ^* M)` is finite locally free
   of rank `n` and admits a line-bundle filtration whose graded pieces have classes
   `[pr_m^* M] * ∏_{b < m} [𝒪(-Δ_{b,m})]` in reverse order.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open BrillNoetherFormula
open BrillNoetherFormula (EvenCohom)
open BrillNoetherFormula.EvenCohom
open scoped TensorProduct BigOperators

namespace AlgebraicGeometry

universe u

/-! ### Section 1: Affine Pushforward Base Change and `koszulPush` Permutation Invariance -/

section BaseChangeAndPerm

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S} {g' : X' ⟶ X}

/-- **Affine pushforward base change on sections over affine opens.** For a cartesian square
`g' ≫ f = f' ≫ g` with `f` affine, a quasi-coherent sheaf `M` on `X`, and affine opens `W` of
`S` and `W' ⊆ g⁻¹ W` of `S'`, the base change morphism is bijective on sections over `W'`. No
flatness of `g` is required. -/
theorem bijective_pushforwardBaseChange_app_app_of_isAffineHom (H : IsPullback g' f' f g)
    [IsAffineHom f] (M : X.Modules) [M.IsQuasicoherent] {W : S.Opens} (hW : IsAffineOpen W)
    {W' : S'.Opens} (hW' : IsAffineOpen W') (h : W' ≤ g ⁻¹ᵁ W) :
    Function.Bijective (((pushforwardBaseChange H.toCommSq).app M).app W') := by
  let N := (pushforward f).obj M
  let _ : Algebra Γ(S, W) Γ(S', W') := (g.appLE W W' h).hom.toAlgebra
  let _ : Module Γ(S, W) Γ((Scheme.Modules.pullback g).obj N, W') :=
    Module.compHom _ (algebraMap Γ(S, W) Γ(S', W'))
  have _ : IsScalarTower Γ(S, W) Γ(S', W') Γ((Scheme.Modules.pullback g).obj N, W') :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  let alg₁ : Algebra Γ(S, W) Γ(S, W) := (Scheme.Hom.appLE (𝟙 S) W W le_rfl).hom.toAlgebra
  have t₁ : @IsScalarTower Γ(S, W) Γ(S, W) Γ(N, W) alg₁.toSMul _ _ :=
    @IsScalarTower.of_algebraMap_smul _ _ _ _ _ alg₁ _ _ fun r n ↦ by
      rw [RingHom.algebraMap_toAlgebra,
        Scheme.Hom.appLE_eq_id_of_eq_id (f := 𝟙 S) rfl W le_rfl]
      rfl
  let alg₂ : Algebra Γ(S', W') Γ(S', W') :=
    (Scheme.Hom.appLE (𝟙 S') W' W' le_rfl).hom.toAlgebra
  have t₂ : @IsScalarTower Γ(S', W') Γ(S', W')
      Γ((Scheme.Modules.pullback g).obj N, W') alg₂.toSMul _ _ :=
    @IsScalarTower.of_algebraMap_smul _ _ _ _ _ alg₂ _ _ fun r n ↦ by
      rw [RingHom.algebraMap_toAlgebra,
        Scheme.Hom.appLE_eq_id_of_eq_id (f := 𝟙 S') rfl W' le_rfl]
      rfl
  have hα := Scheme.Hom.isBaseChange_pullbackSectionsLEBaseLinear g N
    (IsPullback.id_vert g) hW hW' h (UX := W) le_rfl hW (UY := W') (by simpa using h)
  have hUY := Scheme.Hom.preimage_eq_preimage_inf_of_comp_eq H.w h
  let _ : Module Γ(S, W) Γ(M, f ⁻¹ᵁ W) := (inferInstance : Module Γ(S, W) Γ(N, W))
  let _ : Algebra Γ(S, W) Γ(X, f ⁻¹ᵁ W) := (f.appLE W (f ⁻¹ᵁ W) le_rfl).hom.toAlgebra
  have _ : IsScalarTower Γ(S, W) Γ(X, f ⁻¹ᵁ W) Γ(M, f ⁻¹ᵁ W) :=
    .of_algebraMap_smul fun r m ↦ by
      rw [RingHom.algebraMap_toAlgebra, Scheme.Hom.appLE_eq_app]
      rfl
  let _ : Module Γ(S', W') Γ((Scheme.Modules.pullback g').obj M, f' ⁻¹ᵁ W') :=
    (inferInstance :
      Module Γ(S', W') Γ((pushforward f').obj ((Scheme.Modules.pullback g').obj M), W'))
  let _ : Algebra Γ(S', W') Γ(X', f' ⁻¹ᵁ W') :=
    (f'.appLE W' (f' ⁻¹ᵁ W') le_rfl).hom.toAlgebra
  have _ : IsScalarTower Γ(S', W') Γ(X', f' ⁻¹ᵁ W')
      Γ((Scheme.Modules.pullback g').obj M, f' ⁻¹ᵁ W') :=
    .of_algebraMap_smul fun r m ↦ by
      rw [RingHom.algebraMap_toAlgebra, Scheme.Hom.appLE_eq_app]
      rfl
  let _ : Module Γ(S, W) Γ((Scheme.Modules.pullback g').obj M, f' ⁻¹ᵁ W') :=
    Module.compHom _ (algebraMap Γ(S, W) Γ(S', W'))
  have _ : IsScalarTower Γ(S, W) Γ(S', W')
      Γ((Scheme.Modules.pullback g').obj M, f' ⁻¹ᵁ W') :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have hβ := Scheme.Hom.isBaseChange_pullbackSectionsLEBaseLinear g' M H
    hW hW' h (UX := f ⁻¹ᵁ W) le_rfl (hW.preimage f) hUY
  let φ : Γ((Scheme.Modules.pullback g).obj N, W') →ₗ[Γ(S', W')]
      Γ((pushforward f').obj ((Scheme.Modules.pullback g').obj M), W') :=
    { toFun := ((pushforwardBaseChange H.toCommSq).app M).app W'
      map_add' := map_add _
      map_smul' := Hom.app_smul _ }
  exact IsBaseChange.bijective_of_comp_eq hα hβ φ fun s ↦
    (congrArg φ (Scheme.Hom.pullbackSectionsLEBaseLinear_apply g N _ h _ _ _ s)).trans
      ((pushforwardBaseChange_app_app_pullbackSectionsLE H.toCommSq M W W' h s).trans
        (Scheme.Hom.pullbackSectionsLEBaseLinear_apply g' M _ h _ _ _ s).symm)

/-- **Affine pushforward base change.** For a cartesian square `g' ≫ f = f' ≫ g` with `f` affine
and a quasi-coherent sheaf `M` on `X`, the base change morphism `g^* f_* M ⟶ f'_* g'^* M` is an
isomorphism. -/
theorem isIso_pushforwardBaseChange_app_of_isAffineHom (H : IsPullback g' f' f g)
    [IsAffineHom f] (M : X.Modules) [M.IsQuasicoherent] :
    IsIso ((pushforwardBaseChange H.toCommSq).app M) :=
  Hom.isIso_of_isBasis _ g.isBasis_range_affineOpens_le_preimage fun i ↦
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (bijective_pushforwardBaseChange_app_app_of_isAffineHom H M i.1.2.2 i.1.1.2 i.2)

/-- `completeSym` is invariant under permuting its variables. -/
theorem completeSym_comp_perm {R : Type*} [CommRing R] {m : ℕ} (u : Fin m → R)
    (σ : Equiv.Perm (Fin m)) (b : ℕ) :
    completeSym (u ∘ σ) b = completeSym u b := by
  change ∑ e ∈ (Finset.univ : Finset (Fin m → Fin (b + 1))).filter
        (fun e ↦ ∑ a, (e a).1 = b), ∏ a : Fin m, u (σ a) ^ (e a).1 =
    ∑ e ∈ (Finset.univ : Finset (Fin m → Fin (b + 1))).filter
        (fun e ↦ ∑ a, (e a).1 = b), ∏ a : Fin m, u a ^ (e a).1
  refine Finset.sum_bij (fun e _ ↦ e ∘ σ.symm) ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    simpa [Function.comp_apply] using (Equiv.sum_comp σ.symm (fun a ↦ (e a).1)).trans he
  · intro e₁ _ e₂ _ h
    funext a
    simpa using congrFun h (σ a)
  · intro e he
    refine ⟨e ∘ σ, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      simpa [Function.comp_apply] using (Equiv.sum_comp σ (fun a ↦ (e a).1)).trans he
    · funext a; simp
  · intro e _
    have hprod := Equiv.prod_comp σ.symm (fun a ↦ u (σ a) ^ (e a).1)
    simpa [Function.comp_apply] using hprod.symm

/-- `flagPush` is invariant under permuting its `n` Chern-root variables. -/
theorem flagPush_comp_perm {g n : ℕ} :
    ∀ (r : ℕ) (p : Fin r → ℕ) (u : Fin n → EvenCohom g n) (σ : Equiv.Perm (Fin n)),
      flagPush r p (u ∘ σ) = flagPush r p u
  | 0, _, _, _ => rfl
  | r + 1, p, u, σ => by
    change ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset.filter
          (fun S ↦ S.card ≤ p (Fin.last r)),
        ((-1 : ℚ) ^ S.card) •
          (flagPush r (fun i ↦ p i.castSucc + if i ∈ S then 1 else 0) (u ∘ σ) *
            completeSym (u ∘ σ) (p (Fin.last r) - S.card)) =
      ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset.filter
          (fun S ↦ S.card ≤ p (Fin.last r)),
        ((-1 : ℚ) ^ S.card) •
          (flagPush r (fun i ↦ p i.castSucc + if i ∈ S then 1 else 0) u *
            completeSym u (p (Fin.last r) - S.card))
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [flagPush_comp_perm r _ u σ, completeSym_comp_perm u σ]

/-- `koszulPush` is invariant under permuting its `n` Chern-root variables. -/
theorem koszulPush_comp_perm {g n : ℕ} (r v : ℕ) (u : Fin n → EvenCohom g n)
    (σ : Equiv.Perm (Fin n)) :
    koszulPush r v (u ∘ σ) = koszulPush r v u := by
  change ∑ p : Fin r → Fin (v + 1),
      (∏ i : Fin r, (-1 : ℚ) ^ (v - (p i).1) * (v.choose (p i).1 : ℚ)) •
        flagPush r (fun i ↦ (p i).1) (u ∘ σ) =
    ∑ p : Fin r → Fin (v + 1),
      (∏ i : Fin r, (-1 : ℚ) ^ (v - (p i).1) * (v.choose (p i).1 : ℚ)) •
        flagPush r (fun i ↦ (p i).1) u
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [flagPush_comp_perm r _ u σ]

end BaseChangeAndPerm

/-! ### Section 2: Global Exactness, Ideal Multiplication, and Pushforward Acyclicity -/

section GlobalExactness

/-- Pushforward along `f : X ⟶ S` preserves a short exact sequence whose left term is isomorphic
to the direct image of a quasi-coherent sheaf on a closed subscheme `ι : Z ⟶ X` affine over
`S`. -/
theorem shortExact_pushforward_of_iso_closedImmersion
    {X Z S : Scheme.{u}} (f : X ⟶ S) (ι : Z ⟶ X) [IsClosedImmersion ι]
    [IsAffineHom (ι ≫ f)] {S₀ : ShortComplex X.Modules} (hS₀ : S₀.ShortExact)
    (N₁ : Z.Modules) [N₁.IsQuasicoherent]
    (e₁ : S₀.X₁ ≅ (pushforward ι).obj N₁) :
    (S₀.map (pushforward f)).ShortExact := by
  have _ : (pushforward f).Additive := (pushforward f).additive_of_preserves_binary_products
  have hleft := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono
    (pushforward f)).mp inferInstance S₀ hS₀
  refine { exact := hleft.1, mono_f := hleft.2, epi_g := ?_ }
  refine Scheme.Modules.Hom.epi_of_surjective_on_affineOpens _ fun W hW ↦ ?_
  dsimp only [ShortComplex.map_g]
  rw [Scheme.Modules.pushforward_map_app]
  let U : X.Opens := f ⁻¹ᵁ W
  have _ : PreservesFiniteLimits (restrictFunctor U.ι) := inferInstance
  have _ : PreservesColimitsOfSize.{0, 0} (restrictFunctor U.ι) :=
    (restrictAdjunction U.ι).leftAdjoint_preservesColimits
  have _ : PreservesFiniteColimits (restrictFunctor U.ι) :=
    PreservesColimitsOfSize.preservesFiniteColimits (restrictFunctor U.ι)
  have _ : (restrictFunctor U.ι).Additive :=
    (restrictFunctor U.ι).additive_of_preserves_binary_products
  have hSU : (S₀.map (restrictFunctor U.ι)).ShortExact :=
    ShortComplex.ShortExact.map_of_exact hS₀ (restrictFunctor U.ι)
  have hsq : IsPullback (ι ⁻¹ᵁ U).ι (ι ∣_ U) ι U.ι :=
    (isPullback_morphismRestrict ι U).flip
  have _ : IsClosedImmersion (ι ∣_ U) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict ι U).flip inferInstance
  have _ : IsIso ((pushforwardBaseChange hsq.toCommSq).app N₁) :=
    isIso_pushforwardBaseChange_app_of_isAffineHom hsq N₁
  let eX₁ : (restrictFunctor U.ι).obj S₀.X₁ ≅
      (pushforward (ι ∣_ U)).obj ((Scheme.Modules.pullback (ι ⁻¹ᵁ U).ι).obj N₁) :=
    (restrictFunctor U.ι).mapIso e₁ ≪≫
      (restrictFunctorIsoPullback U.ι).app ((pushforward ι).obj N₁) ≪≫
      asIso ((pushforwardBaseChange hsq.toCommSq).app N₁)
  have hV_aff : IsAffineOpen (ι ⁻¹ᵁ U) := by
    change IsAffineOpen (ι ⁻¹ᵁ (f ⁻¹ᵁ W))
    rw [← Scheme.Hom.comp_preimage]
    exact hW.preimage (ι ≫ f)
  have _ : IsAffine (ι ⁻¹ᵁ U).toScheme := hV_aff
  have hsubV : Subsingleton (Cohomology ((Scheme.Modules.pullback (ι ⁻¹ᵁ U).ι).obj N₁) 1) :=
    subsingleton_cohomology_succ_of_isAffine
      ((Scheme.Modules.pullback (ι ⁻¹ᵁ U).ι).obj N₁) 0
  have hsubPush : Subsingleton
      (Cohomology ((pushforward (ι ∣_ U)).obj
        ((Scheme.Modules.pullback (ι ⁻¹ᵁ U).ι).obj N₁)) 1) :=
    ⟨fun a b ↦ (cohomologyPushforwardIso (ι ∣_ U) _ 1).addCommGroupIsoToAddEquiv.injective
      (hsubV.elim _ _)⟩
  have hsubX₁ : Subsingleton (Cohomology ((restrictFunctor U.ι).obj S₀.X₁) 1) :=
    ⟨fun a b ↦
      ((cohomologyFunctor U.toScheme 1).mapIso eX₁).addCommGroupIsoToAddEquiv.injective
        (hsubPush.elim _ _)⟩
  have hsurjTop := TauCeti.AlgebraicGeometry.Scheme.Modules.sections_surjective hSU hsubX₁
  dsimp only [ShortComplex.map_g] at hsurjTop
  have hU_eq : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := by
    simp [Scheme.Opens.opensRange_ι]
  intro y
  let yU : Γ(S₀.X₃, U) := y
  let y' : Γ(S₀.X₃, U.ι ''ᵁ (⊤ : U.toScheme.Opens)) :=
    S₀.X₃.presheaf.map (eqToHom hU_eq).op yU
  obtain ⟨x', hx'⟩ := hsurjTop y'
  refine ⟨S₀.X₂.presheaf.map (eqToHom hU_eq.symm).op x', ?_⟩
  have hnat := PresheafOfModules.naturality_apply S₀.g.val (eqToHom hU_eq.symm).op x'
  have hx'' : S₀.g.app (U.ι ''ᵁ (⊤ : U.toScheme.Opens)) x' = y' := hx'
  have hcomp : S₀.X₃.presheaf.map (eqToHom hU_eq.symm).op
      (S₀.X₃.presheaf.map (eqToHom hU_eq).op yU) = yU := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    simp
  exact hnat.trans ((congrArg _ hx'').trans hcomp)

/-- Quasi-coherent third isomorphism theorem in `X.Modules`: given compatible short exact
sequences `0 → A →^u B →^{qH} H → 0` and `0 → B →^v E →^{qQ} Q → 0` of quasi-coherent
sheaves, the quotient `Q' = cokernel (u ≫ v)` fits into a short exact sequence
`0 → H → Q' → Q → 0`. -/
theorem thirdIsoShortExact_of_isQuasicoherent {X : Scheme.{u}}
    {A B E H Q : X.Modules} [A.IsQuasicoherent] [B.IsQuasicoherent] [E.IsQuasicoherent]
    [H.IsQuasicoherent] [Q.IsQuasicoherent]
    {u : A ⟶ B} {qH : B ⟶ H} {huq : u ≫ qH = 0}
    (hS₁ : (ShortComplex.mk u qH huq).ShortExact)
    {v : B ⟶ E} {qQ : E ⟶ Q} {hvq : v ≫ qQ = 0}
    (hS₂ : (ShortComplex.mk v qQ hvq).ShortExact) :
    let Q' : X.Modules := cokernel (u ≫ v)
    ∃ (α : H ⟶ Q') (β : Q' ⟶ Q) (hαβ : α ≫ β = 0),
      qH ≫ α = v ≫ cokernel.π (u ≫ v) ∧
      cokernel.π (u ≫ v) ≫ β = qQ ∧
      (ShortComplex.mk α β hαβ).ShortExact := by
  intro Q'
  have _ : Q'.IsQuasicoherent := inferInstance
  have huv_qQ : (u ≫ v) ≫ qQ = 0 := by rw [Category.assoc, hvq, comp_zero]
  let β : Q' ⟶ Q := cokernel.desc (u ≫ v) qQ huv_qQ
  have hπβ : cokernel.π (u ≫ v) ≫ β = qQ := cokernel.π_desc (u ≫ v) qQ huv_qQ
  have hu_vπ : u ≫ (v ≫ cokernel.π (u ≫ v)) = 0 := by
    rw [← Category.assoc, cokernel.condition]
  let α : H ⟶ Q' :=
    hS₁.gIsCokernel.desc (CokernelCofork.ofπ (v ≫ cokernel.π (u ≫ v)) hu_vπ)
  have hqHα : qH ≫ α = v ≫ cokernel.π (u ≫ v) :=
    hS₁.gIsCokernel.fac (CokernelCofork.ofπ (v ≫ cokernel.π (u ≫ v)) hu_vπ)
      WalkingParallelPair.one
  have hαβ : α ≫ β = 0 := by
    have _ : Epi qH := hS₁.epi_g
    rw [← cancel_epi qH, comp_zero, reassoc_of% hqHα, hπβ, hvq]
  have hmono_uv : Mono (u ≫ v) := by
    have _ : Mono u := hS₁.mono_f
    have _ : Mono v := hS₂.mono_f
    exact mono_comp u v
  have hS₃ : (ShortComplex.mk (u ≫ v) (cokernel.π (u ≫ v))
      (cokernel.condition (u ≫ v))).ShortExact :=
    ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (u ≫ v)))
      hmono_uv inferInstance
  refine ⟨α, β, hαβ, hqHα, hπβ, ?_⟩
  refine shortExact_of_forall_sectionsFunctor fun x ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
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
    have hker₃ := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hSU₃.exact
      (((sectionsFunctor U).map v) b)
    obtain ⟨a, ha⟩ := hker₃.mp hvπb
    have hauv : ((sectionsFunctor U).map v) (((sectionsFunctor U).map u) a) =
        ((sectionsFunctor U).map v) b := by
      have hcomp := ConcreteCategory.congr_hom ((sectionsFunctor U).map_comp u v) a
      exact hcomp.symm.trans ha
    have hub : ((sectionsFunctor U).map u) a = b := hmono_vU hauv
    have hker₁ := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hSU₁.exact b
    have hqHb : ((sectionsFunctor U).map qH) b = 0 := hker₁.mpr ⟨a, hub⟩
    have hsub0 : h₁ - h₂ = 0 := hb.symm.trans hqHb
    exact sub_eq_zero.mp hsub0
  have hepi_β : Epi ((sectionsFunctor U).map β) := by
    rw [ModuleCat.epi_iff_surjective]
    intro q
    obtain ⟨e, he⟩ := hepi_qQU q
    refine ⟨((sectionsFunctor U).map (cokernel.π (u ≫ v))) e, ?_⟩
    have h1 := ConcreteCategory.congr_hom hπβU e
    change ((sectionsFunctor U).map β) (((sectionsFunctor U).map (cokernel.π (u ≫ v))) e) =
      ((sectionsFunctor U).map qQ) e at h1
    exact h1.trans he
  have hex : ((ShortComplex.mk α β hαβ).map (sectionsFunctor U)).Exact := by
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    dsimp only [ShortComplex.map_X₁, ShortComplex.map_X₂, ShortComplex.map_X₃,
      ShortComplex.map_f, ShortComplex.map_g]
    intro q'
    constructor
    · intro hβq
      obtain ⟨e, he⟩ := hepi_πU q'
      have hqQe : ((sectionsFunctor U).map qQ) e = 0 := by
        have h1 := ConcreteCategory.congr_hom hπβU e
        change ((sectionsFunctor U).map β) (((sectionsFunctor U).map (cokernel.π (u ≫ v))) e) =
          ((sectionsFunctor U).map qQ) e at h1
        rw [← h1, he, hβq]
      have hker₂ :=
        (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hSU₂.exact e
      obtain ⟨b, hb⟩ := hker₂.mp hqQe
      dsimp only [ShortComplex.map_f] at hb
      refine ⟨((sectionsFunctor U).map qH) b, ?_⟩
      have h1 := ConcreteCategory.congr_hom hqHαU b
      change ((sectionsFunctor U).map α) (((sectionsFunctor U).map qH) b) =
        ((sectionsFunctor U).map (cokernel.π (u ≫ v))) (((sectionsFunctor U).map v) b) at h1
      rw [h1, hb, he]
    · rintro ⟨h, rfl⟩
      have h1 := ConcreteCategory.congr_hom ((sectionsFunctor U).map_comp α β) h
      change ((sectionsFunctor U).map (α ≫ β)) h =
        ((sectionsFunctor U).map β) (((sectionsFunctor U).map α) h) at h1
      rw [← h1, hαβ, Functor.map_zero]
      rfl
  exact ShortComplex.ShortExact.mk' hex hmono_α hepi_β

private lemma eckmannHilton_unit {C : Type*} [Category C] [MonoidalCategory C]
    (f g : 𝟙_ C ⟶ 𝟙_ C) :
    (f ⊗ₘ g) ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ f ≫ g := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, MonoidalCategory.leftUnitor_naturality,
    ← Category.assoc, MonoidalCategory.unitors_equal,
    MonoidalCategory.rightUnitor_naturality, Category.assoc, ← MonoidalCategory.unitors_equal]

private lemma isIso_map_of_unit_triv {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    {A B P : C} (ιA : A ⟶ 𝟙_ C) (ιB : B ⟶ 𝟙_ C) (ιP : P ⟶ 𝟙_ C) (m : A ⊗ B ⟶ P)
    (hm : m ≫ ιP = (ιA ⊗ₘ ιB) ≫ (λ_ (𝟙_ C)).hom)
    (tA : 𝟙_ D ≅ F.obj A) (tB : 𝟙_ D ≅ F.obj B) (tP : 𝟙_ D ≅ F.obj P)
    (hcomp :
      (tA.hom ≫ F.map ιA ≫ (Functor.Monoidal.εIso F).inv) ≫
        (tB.hom ≫ F.map ιB ≫ (Functor.Monoidal.εIso F).inv) =
      tP.hom ≫ F.map ιP ≫ (Functor.Monoidal.εIso F).inv)
    (hmono : Mono (F.map ιP)) :
    IsIso (F.map m) := by
  let ψA : 𝟙_ D ⟶ 𝟙_ D := tA.hom ≫ F.map ιA ≫ (Functor.Monoidal.εIso F).inv
  let ψB : 𝟙_ D ⟶ 𝟙_ D := tB.hom ≫ F.map ιB ≫ (Functor.Monoidal.εIso F).inv
  let ψP : 𝟙_ D ⟶ 𝟙_ D := tP.hom ≫ F.map ιP ≫ (Functor.Monoidal.εIso F).inv
  have hψ : ψA ≫ ψB = ψP := hcomp
  have hfacA : tA.hom ≫ F.map ιA = ψA ≫ (Functor.Monoidal.εIso F).hom := by
    dsimp only [ψA]; rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hfacB : tB.hom ≫ F.map ιB = ψB ≫ (Functor.Monoidal.εIso F).hom := by
    dsimp only [ψB]; rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hfacP : tP.hom ≫ F.map ιP = ψP ≫ (Functor.Monoidal.εIso F).hom := by
    dsimp only [ψP]; rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hlu : ((Functor.Monoidal.εIso F).hom ⊗ₘ (Functor.Monoidal.εIso F).hom) ≫
      Functor.LaxMonoidal.μ F (𝟙_ C) (𝟙_ C) ≫ F.map (λ_ (𝟙_ C)).hom =
      (λ_ (𝟙_ D)).hom ≫ (Functor.Monoidal.εIso F).hom := by
    rw [MonoidalCategory.tensorHom_def', Category.assoc]
    have hl := (Functor.LaxMonoidal.left_unitality F (𝟙_ C)).symm
    change (𝟙_ D ◁ (Functor.Monoidal.εIso F).hom) ≫
      (Functor.LaxMonoidal.ε F ▷ F.obj (𝟙_ C)) ≫
      Functor.LaxMonoidal.μ F (𝟙_ C) (𝟙_ C) ≫ F.map (λ_ (𝟙_ C)).hom = _
    rw [hl, MonoidalCategory.leftUnitor_naturality]
  have hdiag :
      ((tA.hom ⊗ₘ tB.hom) ≫ Functor.LaxMonoidal.μ F A B) ≫ F.map m ≫ F.map ιP =
        ((λ_ (𝟙_ D)).hom ≫ tP.hom) ≫ F.map ιP := by
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, hm, Functor.map_comp,
      ← Functor.LaxMonoidal.μ_natural_assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      hfacA, hfacB, ← MonoidalCategory.tensorHom_comp_tensorHom_assoc, hlu, ← Category.assoc,
      eckmannHilton_unit ψA ψB, Category.assoc, hψ, ← hfacP]
  have hcancel :
      ((tA.hom ⊗ₘ tB.hom) ≫ Functor.LaxMonoidal.μ F A B) ≫ F.map m =
        (λ_ (𝟙_ D)).hom ≫ tP.hom := by
    apply (cancel_mono (F.map ιP)).mp
    simpa only [Category.assoc] using hdiag
  have hL : IsIso ((tA.hom ⊗ₘ tB.hom) ≫ Functor.LaxMonoidal.μ F A B) := inferInstance
  have hR : IsIso ((λ_ (𝟙_ D)).hom ≫ tP.hom) := inferInstance
  have _ : IsIso (((tA.hom ⊗ₘ tB.hom) ≫ Functor.LaxMonoidal.μ F A B) ≫ F.map m) := by
    rw [hcancel]; exact hR
  exact IsIso.of_isIso_comp_left ((tA.hom ⊗ₘ tB.hom) ≫ Functor.LaxMonoidal.μ F A B) (F.map m)

private lemma isIso_pullback_sheafMul_of_ideal_eq_span {X : Scheme.{u}}
    {I J : X.IdealSheafData} {V : X.affineOpens} {a b : Γ(X, V)}
    (ha : IsSMulRegular Γ(X, V) a) (hb : IsSMulRegular Γ(X, V) b)
    (hIa : I.ideal V = Ideal.span {a}) (hJb : J.ideal V = Ideal.span {b}) :
    IsIso ((Scheme.Modules.pullback V.1.ι).map (Scheme.IdealSheafData.sheafMul I J)) := by
  have hab : IsSMulRegular Γ(X, V) (a * b) := ha.mul hb
  have hIJab : (I * J).ideal V = Ideal.span {a * b} := by
    rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, hIa, hJb,
      Ideal.span_singleton_mul_span_singleton]
  let f : V.1.toScheme ⟶ X := V.1.ι
  let E := (Scheme.Modules.overEquiv V.1).functor
  let eF : SheafOfModules.overFunctor X.ringCatSheaf V.1 ⋙ E ≅ Scheme.Modules.pullback f :=
    (Scheme.Modules.overFunctorEquiv V.1) ≪≫ Scheme.Modules.restrictFunctorIsoPullback f
  let uOverI := I.unitOverIsoOfIdealEqSpan ha hIa
  let uOverJ := J.unitOverIsoOfIdealEqSpan hb hJb
  let uOverIJ := (I * J).unitOverIsoOfIdealEqSpan hab hIJab
  have hOverComp :
      (uOverI.hom ≫ (SheafOfModules.overFunctor X.ringCatSheaf V.1).map I.sheafι) ≫
        (uOverJ.hom ≫ (SheafOfModules.overFunctor X.ringCatSheaf V.1).map J.sheafι) =
      uOverIJ.hom ≫ (SheafOfModules.overFunctor X.ringCatSheaf V.1).map (I * J).sheafι := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro W
    induction W using Opposite.rec with | op W => ?_
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    let r' : X.presheaf.obj (op W.left) := r
    have hW : W.left ≤ V.1 := W.hom.le
    have h1 := I.sheafι_app_unitOverIsoOfIdealEqSpan_hom ha hIa hW r'
    have h2 := J.sheafι_app_unitOverIsoOfIdealEqSpan_hom hb hJb hW
      (X.presheaf.map (homOfLE hW).op a * r')
    have h3 := (I * J).sheafι_app_unitOverIsoOfIdealEqSpan_hom hab hIJab hW r'
    change Scheme.Modules.Hom.app J.sheafι W.left
        (uOverJ.hom.val.app (op (Over.mk (homOfLE hW)))
          (Scheme.Modules.Hom.app I.sheafι W.left
            (uOverI.hom.val.app (op (Over.mk (homOfLE hW))) r'))) =
      Scheme.Modules.Hom.app (I * J).sheafι W.left
        (uOverIJ.hom.val.app (op (Over.mk (homOfLE hW))) r')
    rw [h1, h2, h3, map_mul, ← mul_assoc, mul_comm (X.presheaf.map (homOfLE hW).op b)]
  let uI : (Scheme.Modules.pullback f).obj (𝟙_ X.Modules) ≅
      (Scheme.Modules.pullback f).obj I.sheaf :=
    (eF.app (𝟙_ X.Modules)).symm ≪≫ E.mapIso uOverI ≪≫ eF.app I.sheaf
  let uJ : (Scheme.Modules.pullback f).obj (𝟙_ X.Modules) ≅
      (Scheme.Modules.pullback f).obj J.sheaf :=
    (eF.app (𝟙_ X.Modules)).symm ≪≫ E.mapIso uOverJ ≪≫ eF.app J.sheaf
  let uIJ : (Scheme.Modules.pullback f).obj (𝟙_ X.Modules) ≅
      (Scheme.Modules.pullback f).obj (I * J).sheaf :=
    (eF.app (𝟙_ X.Modules)).symm ≪≫ E.mapIso uOverIJ ≪≫ eF.app (I * J).sheaf
  have hPullComp :
      (uI.hom ≫ (Scheme.Modules.pullback f).map I.sheafι) ≫
        (uJ.hom ≫ (Scheme.Modules.pullback f).map J.sheafι) =
      uIJ.hom ≫ (Scheme.Modules.pullback f).map (I * J).sheafι := by
    have hnat (K : X.IdealSheafData) (uOver : _ ≅ K.sheaf.over V.1) :
        ((eF.app (𝟙_ X.Modules)).symm ≪≫ E.mapIso uOver ≪≫ eF.app K.sheaf).hom ≫
          (Scheme.Modules.pullback f).map K.sheafι =
        eF.inv.app (𝟙_ X.Modules) ≫
          E.map (uOver.hom ≫ (SheafOfModules.overFunctor X.ringCatSheaf V.1).map K.sheafι) ≫
          eF.hom.app (𝟙_ X.Modules) := by
      have hn : E.map ((SheafOfModules.overFunctor X.ringCatSheaf V.1).map K.sheafι) ≫
          eF.hom.app (𝟙_ X.Modules) =
          eF.hom.app K.sheaf ≫ (Scheme.Modules.pullback f).map K.sheafι :=
        eF.hom.naturality K.sheafι
      calc
        ((eF.app (𝟙_ X.Modules)).symm ≪≫ E.mapIso uOver ≪≫ eF.app K.sheaf).hom ≫
            (Scheme.Modules.pullback f).map K.sheafι
          = eF.inv.app (𝟙_ X.Modules) ≫ E.map uOver.hom ≫
              (eF.hom.app K.sheaf ≫ (Scheme.Modules.pullback f).map K.sheafι) := by
            simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]; rfl
        _ = eF.inv.app (𝟙_ X.Modules) ≫ E.map uOver.hom ≫
              E.map ((SheafOfModules.overFunctor X.ringCatSheaf V.1).map K.sheafι) ≫
              eF.hom.app (𝟙_ X.Modules) := by
            rw [← hn]
        _ = eF.inv.app (𝟙_ X.Modules) ≫
              E.map (uOver.hom ≫ (SheafOfModules.overFunctor X.ringCatSheaf V.1).map K.sheafι) ≫
              eF.hom.app (𝟙_ X.Modules) := by
            rw [Functor.map_comp, Category.assoc]
    have hhi : eF.hom.app (𝟙_ X.Modules) ≫ eF.inv.app (𝟙_ X.Modules) = 𝟙 _ :=
      eF.hom_inv_id_app (𝟙_ X.Modules)
    dsimp only [uI, uJ, uIJ]
    rw [hnat I uOverI, hnat J uOverJ, hnat (I * J) uOverIJ]
    simp only [Category.assoc]
    rw [← Category.assoc (eF.hom.app (𝟙_ X.Modules)), hhi, Category.id_comp,
      ← Functor.map_comp_assoc]
    exact congrArg (fun k ↦ eF.inv.app (𝟙_ X.Modules) ≫ E.map k ≫ eF.hom.app (𝟙_ X.Modules))
      hOverComp
  let QI : QuasicoherentSheaf X := ⟨I.sheaf, inferInstance⟩
  let QJ : QuasicoherentSheaf X := ⟨J.sheaf, inferInstance⟩
  let QIJ : QuasicoherentSheaf X := ⟨(I * J).sheaf, inferInstance⟩
  let F := QuasicoherentSheaf.pullback f
  let ιI : QI ⟶ 𝟙_ (QuasicoherentSheaf X) := ObjectProperty.homMk I.sheafι
  let ιJ : QJ ⟶ 𝟙_ (QuasicoherentSheaf X) := ObjectProperty.homMk J.sheafι
  let ιIJ : QIJ ⟶ 𝟙_ (QuasicoherentSheaf X) := ObjectProperty.homMk (I * J).sheafι
  let μQ : QI ⊗ QJ ⟶ QIJ := ObjectProperty.homMk (Scheme.IdealSheafData.sheafMul I J)
  have hμQ : μQ ≫ ιIJ = (ιI ⊗ₘ ιJ) ≫ (λ_ (𝟙_ (QuasicoherentSheaf X))).hom := by
    apply ObjectProperty.hom_ext
    exact Scheme.IdealSheafData.sheafMul_sheafι I J
  let pbObj (M : SheafOfModules X.ringCatSheaf) : SheafOfModules V.1.toScheme.ringCatSheaf :=
    (Scheme.Modules.pullback f).obj M
  let pbMap {M N : SheafOfModules X.ringCatSheaf} (g : M ⟶ N) : pbObj M ⟶ pbObj N :=
    (Scheme.Modules.pullback f).map g
  let pbUnit : pbObj (𝟙_ (QuasicoherentSheaf X)).obj ≅
      (𝟙_ (QuasicoherentSheaf V.1.toScheme)).obj :=
    { hom := (Scheme.Modules.pullbackObjUnitIso f).hom
      inv := (Scheme.Modules.pullbackObjUnitIso f).inv
      hom_inv_id := (Scheme.Modules.pullbackObjUnitIso f).hom_inv_id
      inv_hom_id := (Scheme.Modules.pullbackObjUnitIso f).inv_hom_id }
  let uI' : pbObj (𝟙_ (QuasicoherentSheaf X)).obj ≅ pbObj QI.obj :=
    { hom := uI.hom, inv := uI.inv, hom_inv_id := uI.hom_inv_id, inv_hom_id := uI.inv_hom_id }
  let uJ' : pbObj (𝟙_ (QuasicoherentSheaf X)).obj ≅ pbObj QJ.obj :=
    { hom := uJ.hom, inv := uJ.inv, hom_inv_id := uJ.hom_inv_id, inv_hom_id := uJ.inv_hom_id }
  let uIJ' : pbObj (𝟙_ (QuasicoherentSheaf X)).obj ≅ pbObj QIJ.obj :=
    { hom := uIJ.hom, inv := uIJ.inv, hom_inv_id := uIJ.hom_inv_id, inv_hom_id := uIJ.inv_hom_id }
  have hPullComp' :
      (uI'.hom ≫ pbMap ιI.hom) ≫ (uJ'.hom ≫ pbMap ιJ.hom) = uIJ'.hom ≫ pbMap ιIJ.hom :=
    hPullComp
  have hpobj (Q : QuasicoherentSheaf X) : (F.obj Q).obj = pbObj Q.obj :=
    QuasicoherentSheaf.pullback_obj_obj f Q
  have hpmap {Q₁ Q₂ : QuasicoherentSheaf X} (g : Q₁ ⟶ Q₂) :
      (F.map g).hom = eqToHom (hpobj Q₁) ≫ pbMap g.hom ≫ eqToHom (hpobj Q₂).symm :=
    QuasicoherentSheaf.pullback_map_hom f g
  let liftIso (Q : QuasicoherentSheaf X)
      (u : pbObj (𝟙_ (QuasicoherentSheaf X)).obj ≅ pbObj Q.obj) :
      𝟙_ (QuasicoherentSheaf V.1.toScheme) ≅ F.obj Q :=
    (Functor.Monoidal.εIso F).trans
      { hom := ObjectProperty.homMk
          (eqToHom (hpobj (𝟙_ (QuasicoherentSheaf X))) ≫ u.hom ≫ eqToHom (hpobj Q).symm)
        inv := ObjectProperty.homMk
          (eqToHom (hpobj Q) ≫ u.inv ≫ eqToHom (hpobj (𝟙_ (QuasicoherentSheaf X))).symm)
        hom_inv_id := by
          apply ObjectProperty.hom_ext
          change (eqToHom (hpobj (𝟙_ (QuasicoherentSheaf X))) ≫ u.hom ≫ eqToHom (hpobj Q).symm) ≫
            (eqToHom (hpobj Q) ≫ u.inv ≫ eqToHom (hpobj (𝟙_ (QuasicoherentSheaf X))).symm) =
            𝟙 (F.obj (𝟙_ (QuasicoherentSheaf X))).obj
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
            Iso.hom_inv_id_assoc, eqToHom_trans]
        inv_hom_id := by
          apply ObjectProperty.hom_ext
          change (eqToHom (hpobj Q) ≫ u.inv ≫ eqToHom (hpobj (𝟙_ (QuasicoherentSheaf X))).symm) ≫
            (eqToHom (hpobj (𝟙_ (QuasicoherentSheaf X))) ≫ u.hom ≫ eqToHom (hpobj Q).symm) =
            𝟙 (F.obj Q).obj
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
            Iso.inv_hom_id_assoc, eqToHom_trans] }
  let tI : 𝟙_ (QuasicoherentSheaf V.1.toScheme) ≅ F.obj QI := liftIso QI uI'
  let tJ : 𝟙_ (QuasicoherentSheaf V.1.toScheme) ≅ F.obj QJ := liftIso QJ uJ'
  let tIJ : 𝟙_ (QuasicoherentSheaf V.1.toScheme) ≅ F.obj QIJ := liftIso QIJ uIJ'
  have hψComp :
      (tI.hom ≫ F.map ιI ≫ (Functor.Monoidal.εIso F).inv) ≫
        (tJ.hom ≫ F.map ιJ ≫ (Functor.Monoidal.εIso F).inv) =
      tIJ.hom ≫ F.map ιIJ ≫ (Functor.Monoidal.εIso F).inv := by
    apply ObjectProperty.hom_ext
    have hε : (Functor.Monoidal.εIso F).inv.hom =
        eqToHom (hpobj (𝟙_ (QuasicoherentSheaf X))) ≫ pbUnit.hom :=
      QuasicoherentSheaf.pullback_η_hom f
    have hε' : (Functor.Monoidal.εIso F).hom.hom =
        pbUnit.inv ≫ eqToHom (hpobj (𝟙_ (QuasicoherentSheaf X))).symm :=
      QuasicoherentSheaf.pullback_ε_hom f
    have hψ_eval (Q : QuasicoherentSheaf X) (ιQ : Q ⟶ 𝟙_ (QuasicoherentSheaf X))
        (u : pbObj (𝟙_ (QuasicoherentSheaf X)).obj ≅ pbObj Q.obj) :
        ((liftIso Q u).hom ≫ F.map ιQ ≫ (Functor.Monoidal.εIso F).inv).hom =
          pbUnit.inv ≫ (u.hom ≫ pbMap ιQ.hom) ≫ pbUnit.hom := by
      have hL : (liftIso Q u).hom.hom =
          pbUnit.inv ≫ u.hom ≫ eqToHom (hpobj Q).symm := by
        have hstep : (liftIso Q u).hom.hom =
            (pbUnit.inv ≫ eqToHom (hpobj (𝟙_ (QuasicoherentSheaf X))).symm) ≫
              (eqToHom (hpobj (𝟙_ (QuasicoherentSheaf X))) ≫ u.hom ≫ eqToHom (hpobj Q).symm) :=
          congrArg (· ≫ _) hε'
        rw [hstep, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      have hR : (F.map ιQ ≫ (Functor.Monoidal.εIso F).inv).hom =
          eqToHom (hpobj Q) ≫ pbMap ιQ.hom ≫ pbUnit.hom := by
        change (F.map ιQ).hom ≫ (Functor.Monoidal.εIso F).inv.hom = _
        rw [hpmap ιQ, hε, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp]
      change (liftIso Q u).hom.hom ≫ (F.map ιQ ≫ (Functor.Monoidal.εIso F).inv).hom = _
      rw [hL, hR, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.assoc]
    change (tI.hom ≫ F.map ιI ≫ (Functor.Monoidal.εIso F).inv).hom ≫
        (tJ.hom ≫ F.map ιJ ≫ (Functor.Monoidal.εIso F).inv).hom =
      (tIJ.hom ≫ F.map ιIJ ≫ (Functor.Monoidal.εIso F).inv).hom
    rw [hψ_eval QI ιI uI', hψ_eval QJ ιJ uJ', hψ_eval QIJ ιIJ uIJ']
    have h1 := congrArg (fun k ↦ pbUnit.inv ≫ k ≫ pbUnit.hom) hPullComp'
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using h1
  have hmono_mod : Mono (pbMap ιIJ.hom) := by
    have _ : Mono (I * J).sheafι := (I * J).shortExact_toPushforwardSubscheme.mono_f
    exact Scheme.Hom.mono_pullback_map_of_flat f (I * J).sheafι
  have hmono_F : Mono (F.map ιIJ) := by
    constructor
    intro Z g₁ g₂ hg
    apply ObjectProperty.hom_ext
    have hg' : g₁.hom ≫ (F.map ιIJ).hom = g₂.hom ≫ (F.map ιIJ).hom := congrArg (fun k ↦ k.hom) hg
    rw [hpmap ιIJ] at hg'
    have h1 : (g₁.hom ≫ eqToHom (hpobj QIJ)) ≫ pbMap ιIJ.hom =
        (g₂.hom ≫ eqToHom (hpobj QIJ)) ≫ pbMap ιIJ.hom := by
      have h2 := congrArg (· ≫ eqToHom (hpobj (𝟙_ (QuasicoherentSheaf X)))) hg'
      simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using h2
    have h3 : g₁.hom ≫ eqToHom (hpobj QIJ) = g₂.hom ≫ eqToHom (hpobj QIJ) :=
      (cancel_mono (pbMap ιIJ.hom)).mp h1
    have h4 := congrArg (· ≫ eqToHom (hpobj QIJ).symm) h3
    simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using h4
  have hIsoQ : IsIso (F.map μQ) :=
    isIso_map_of_unit_triv F ιI ιJ ιIJ μQ hμQ tI tJ tIJ hψComp hmono_F
  let isoQ : F.obj (QI ⊗ QJ) ≅ F.obj QIJ := asIso (F.map μQ)
  let isoMod : pbObj (QI ⊗ QJ).obj ≅ pbObj QIJ.obj :=
    { hom := eqToHom (hpobj (QI ⊗ QJ)).symm ≫ isoQ.hom.hom ≫ eqToHom (hpobj QIJ)
      inv := eqToHom (hpobj QIJ).symm ≫ isoQ.inv.hom ≫ eqToHom (hpobj (QI ⊗ QJ))
      hom_inv_id := by
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        have h1 : isoQ.hom.hom ≫ isoQ.inv.hom = 𝟙 (F.obj (QI ⊗ QJ)).obj :=
          congrArg (fun k ↦ k.hom) isoQ.hom_inv_id
        rw [← Category.assoc isoQ.hom.hom, h1, Category.id_comp, eqToHom_trans, eqToHom_refl]
      inv_hom_id := by
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        have h1 : isoQ.inv.hom ≫ isoQ.hom.hom = 𝟙 (F.obj QIJ).obj :=
          congrArg (fun k ↦ k.hom) isoQ.inv_hom_id
        rw [← Category.assoc isoQ.inv.hom, h1, Category.id_comp, eqToHom_trans, eqToHom_refl] }
  have heq : isoMod.hom = pbMap μQ.hom := by
    change eqToHom (hpobj (QI ⊗ QJ)).symm ≫ (F.map μQ).hom ≫ eqToHom (hpobj QIJ) = _
    rw [hpmap μQ]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      eqToHom_trans, Category.comp_id]
  exact ⟨⟨isoMod.inv, by change pbMap μQ.hom ≫ isoMod.inv = _; rw [← heq]; exact isoMod.hom_inv_id,
    by change isoMod.inv ≫ pbMap μQ.hom = _; rw [← heq]; exact isoMod.inv_hom_id⟩⟩

/-- When `I` and `J` are effective Cartier divisors, multiplication
`sheafMul I J : I ⊗ J ⟶ I * J` is an isomorphism of `𝒪_X`-modules. -/
theorem isIso_sheafMul {X : Scheme.{u}} {I J : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier) :
    IsIso (Scheme.IdealSheafData.sheafMul I J) := by
  have hex : ∀ x : X, ∃ (V : X.affineOpens) (_ : x ∈ V.1) (a b : Γ(X, V)),
      IsSMulRegular Γ(X, V) a ∧ IsSMulRegular Γ(X, V) b ∧
      I.ideal V = Ideal.span {a} ∧ J.ideal V = Ideal.span {b} := by
    intro x
    obtain ⟨U, _, hxU, a, ha, hIa⟩ := hI.exists_eq_span_singleton_le ⊤ (trivial : x ∈ (⊤ : X.Opens))
    obtain ⟨V, hVU, hxV, b, hb, hJb⟩ := hJ.exists_eq_span_singleton_le U.1 hxU
    have ha' : IsSMulRegular Γ(X, V) (X.presheaf.map (homOfLE hVU).op a) :=
      U.2.isSMulRegular_map hVU ha
    have hIa' : I.ideal V = Ideal.span {X.presheaf.map (homOfLE hVU).op a} := by
      rw [← I.map_ideal (U := V) (V := U) hVU, hIa, Ideal.map_span, Set.image_singleton]
      rfl
    exact ⟨V, hxV, X.presheaf.map (homOfLE hVU).op a, b, ha', hb, hIa', hJb⟩
  choose V hxV a b ha hb hIa hJb using hex
  have hcov : TopologicalSpace.IsOpenCover (fun x : X ↦ (V x).1) :=
    eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxV x⟩
  exact (Scheme.Modules.isIso_iff_of_isOpenCover hcov _).mpr fun x ↦
    isIso_pullback_sheafMul_of_ideal_eq_span (ha x) (hb x) (hIa x) (hJb x)

/-- Multiplication isomorphism `I ⊗ J ≅ I * J` when `I` and `J` are effective Cartier divisors,
with forward map `Scheme.IdealSheafData.sheafMul I J`. -/
def sheafMulIso {X : Scheme.{u}} {I J : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier) :
    I.sheaf ⊗ J.sheaf ≅ (I * J).sheaf :=
  @asIso _ _ _ _ _ (isIso_sheafMul hI hJ)

/-- The forward morphism of `sheafMulIso` is `Scheme.IdealSheafData.sheafMul`. -/
@[simp]
lemma sheafMulIso_hom {X : Scheme.{u}} {I J : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier) :
    (sheafMulIso hI hJ).hom = Scheme.IdealSheafData.sheafMul I J := by
  unfold sheafMulIso
  rfl

/-- **Product of effective Cartier divisors short exact sequence.**
For effective Cartier ideal sheaves `I, J` on `X`, there is a short exact sequence of
`𝒪_X`-modules
`0 ⟶ (J.subschemeι)_* (J.subschemeι^* I) ⟶ ((I * J).subschemeι)_* 𝒪_{V(I * J)} ⟶`
`(I.subschemeι)_* 𝒪_{V(I)} ⟶ 0`. -/
theorem shortExact_idealSheaf_mul {X : Scheme.{u}} {I J : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier) :
    ∃ (α : (pushforward J.subschemeι).obj
        ((Scheme.Modules.pullback J.subschemeι).obj I.sheaf) ⟶
        (pushforward (I * J).subschemeι).obj (𝟙_ (I * J).subscheme.Modules))
      (β : (pushforward (I * J).subschemeι).obj (𝟙_ (I * J).subscheme.Modules) ⟶
        (pushforward I.subschemeι).obj (𝟙_ I.subscheme.Modules))
      (hαβ : α ≫ β = 0),
      (ShortComplex.mk α β hαβ).ShortExact := by
  let LI : FiniteLocallyFreeSheaf X :=
    (InvertibleSheaf.toFiniteLocallyFree X).obj hI.toInvertibleSheaf
  have hLI_obj : LI.obj = I.sheaf := hI.toInvertibleSheaf_obj
  have _ : I.sheaf.IsLocallyFree := hLI_obj ▸ LI.property.1
  have _ : I.sheaf.IsFiniteType := hLI_obj ▸ inferInstance
  let fJ : J.sheaf ⟶ 𝟙_ X.Modules := J.sheafι
  let gJ : 𝟙_ X.Modules ⟶ (pushforward J.subschemeι).obj (𝟙_ J.subscheme.Modules) :=
    SheafOfModules.unitToPushforwardObjUnit J.subschemeι.toRingCatSheafHom
  have hfgJ : fJ ≫ gJ = 0 := J.sheafι_toPushforwardSubscheme
  let fI : I.sheaf ⟶ 𝟙_ X.Modules := I.sheafι
  let gI : 𝟙_ X.Modules ⟶ (pushforward I.subschemeι).obj (𝟙_ I.subscheme.Modules) :=
    SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom
  have hfgI : fI ≫ gI = 0 := I.sheafι_toPushforwardSubscheme
  let fIJ : (I * J).sheaf ⟶ 𝟙_ X.Modules := (I * J).sheafι
  let gIJ : 𝟙_ X.Modules ⟶
      (pushforward (I * J).subschemeι).obj (𝟙_ (I * J).subscheme.Modules) :=
    SheafOfModules.unitToPushforwardObjUnit (I * J).subschemeι.toRingCatSheafHom
  have hfgIJ : fIJ ≫ gIJ = 0 := (I * J).sheafι_toPushforwardSubscheme
  have hSI : (ShortComplex.mk fI gI hfgI).ShortExact := I.shortExact_toPushforwardSubscheme
  have hSIJ : (ShortComplex.mk fIJ gIJ hfgIJ).ShortExact :=
    (I * J).shortExact_toPushforwardSubscheme
  have hSJ : ((ShortComplex.mk fJ gJ hfgJ).map (tensorLeft I.sheaf)).ShortExact :=
    J.shortExact_tensor_toPushforwardSubscheme I.sheaf
  let e1 : I.sheaf ⊗ J.sheaf ≅ (I * J).sheaf := sheafMulIso hI hJ
  let e2 : I.sheaf ⊗ 𝟙_ X.Modules ≅ I.sheaf := ρ_ I.sheaf
  let e3 : I.sheaf ⊗ (pushforward J.subschemeι).obj (𝟙_ J.subscheme.Modules) ≅
      (pushforward J.subschemeι).obj ((Scheme.Modules.pullback J.subschemeι).obj I.sheaf) :=
    ((eqToIso hLI_obj).symm ⊗ᵢ Iso.refl _) ≪≫
      FiniteLocallyFreeSheaf.tensorPushforwardUnitIso J.subschemeι LI ≪≫
      (pushforward J.subschemeι).mapIso
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj J.subschemeι LI) ≪≫
          (Scheme.Modules.pullback J.subschemeι).mapIso (eqToIso hLI_obj))
  let u : (I * J).sheaf ⟶ I.sheaf := e1.inv ≫ (I.sheaf ◁ fJ) ≫ e2.hom
  let qH : I.sheaf ⟶
      (pushforward J.subschemeι).obj ((Scheme.Modules.pullback J.subschemeι).obj I.sheaf) :=
    e2.inv ≫ (I.sheaf ◁ gJ) ≫ e3.hom
  have huq : u ≫ qH = 0 := by
    have hz : (I.sheaf ◁ fJ) ≫ (I.sheaf ◁ gJ) = 0 :=
      ((ShortComplex.mk fJ gJ hfgJ).map (tensorLeft I.sheaf)).zero
    dsimp only [u, qH]
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hz, zero_comp, comp_zero]
  have hS₁ : (ShortComplex.mk u qH huq).ShortExact := by
    refine ShortComplex.shortExact_of_iso ?_ hSJ
    exact ShortComplex.isoMk e1 e2 e3
      (by
        change e1.hom ≫ e1.inv ≫ (I.sheaf ◁ fJ) ≫ e2.hom = (I.sheaf ◁ fJ) ≫ e2.hom
        rw [Iso.hom_inv_id_assoc])
      (by
        change e2.hom ≫ e2.inv ≫ (I.sheaf ◁ gJ) ≫ e3.hom = (I.sheaf ◁ gJ) ≫ e3.hom
        rw [Iso.hom_inv_id_assoc])
  have huI : u ≫ fI = fIJ := by
    dsimp only [u, e2]
    rw [Category.assoc, Category.assoc, ← MonoidalCategory.rightUnitor_naturality,
      ← MonoidalCategory.unitors_equal,
      ← MonoidalCategory.tensorHom_def'_assoc]
    have hmul : (sheafMulIso hI hJ).hom ≫ fIJ =
        (fI ⊗ₘ fJ) ≫ (λ_ (𝟙_ X.Modules)).hom :=
      Scheme.IdealSheafData.sheafMul_sheafι I J
    change e1.inv ≫ (fI ⊗ₘ fJ) ≫ (λ_ (𝟙_ X.Modules)).hom = fIJ
    rw [← hmul]
    exact Iso.inv_hom_id_assoc e1 fIJ
  have _ : ((pushforward J.subschemeι).obj
      ((Scheme.Modules.pullback J.subschemeι).obj I.sheaf)).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pushforward _ J.subschemeι
  have _ : ((pushforward I.subschemeι).obj (𝟙_ I.subscheme.Modules)).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pushforward _ I.subschemeι
  obtain ⟨α₀, β₀, hαβ₀, _, _, hThird⟩ :=
    thirdIsoShortExact_of_isQuasicoherent hS₁ hSI
  let eCok : cokernel (u ≫ fI) ≅
      (pushforward (I * J).subschemeι).obj (𝟙_ (I * J).subscheme.Modules) :=
    (cokernel.mapIso (u ≫ fI) fIJ (Iso.refl _) (Iso.refl _)
        (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp, huI])) ≪≫
      IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel fIJ) hSIJ.gIsCokernel
  let α := α₀ ≫ eCok.hom
  let β := eCok.inv ≫ β₀
  have hαβ : α ≫ β = 0 := by
    dsimp only [α, β]
    rw [Category.assoc, Iso.hom_inv_id_assoc, hαβ₀]
  refine ⟨α, β, hαβ, ShortComplex.shortExact_of_iso ?_ hThird⟩
  exact ShortComplex.isoMk (Iso.refl _) eCok (Iso.refl _)
    (by dsimp [α]; rw [Category.id_comp])
    (by dsimp [β]; rw [Iso.hom_inv_id_assoc, Category.comp_id])

/-- Pushforward along an isomorphism `e : Z ≅ S` is naturally isomorphic to pullback along
`e.inv`. -/
def pushforwardIsoPullbackOfIso {Z S : Scheme.{u}} (e : Z ≅ S) :
    pushforward e.hom ≅ Scheme.Modules.pullback e.inv :=
  pushforwardIsoRestrictFunctor e ≪≫ restrictFunctorIsoPullback e.inv

end GlobalExactness

/-! ### Section 3: Evaluation Bundle and Line-Bundle Filtration on `C^n` -/

section EvalFiltration

variable (k : Type u) [Field k] (C : Scheme.{u}) [Scheme.Over C (Spec (.of k))]

/-- The `a`-th tautological section `σ_a : C^n ⟶ C^{n+1}` of `curvePowFst k C n`, duplicating
coordinate `a` into the last coordinate `Fin.last n`. -/
def diagSec {n : ℕ} (a : Fin n) : curvePow k C n ⟶ curvePow k C (n + 1) :=
  diagImm k C a.castSucc (Fin.last n) (Fin.castSucc_lt_last a)

instance instIsOverDiagSec {n : ℕ} (a : Fin n) :
    Scheme.Hom.IsOver (diagSec k C a) (Spec (.of k)) := by
  unfold diagSec
  infer_instance

/-- The section `diagSec k C a` is a section of `curvePowFst k C n`. -/
@[simp, reassoc]
theorem diagSec_comp_fst {n : ℕ} (a : Fin n) :
    diagSec k C a ≫ curvePowFst k C n = 𝟙 (curvePow k C n) := by
  refine curvePow_hom_ext k C fun i ↦ ?_
  rw [Category.id_comp, Category.assoc, ← curvePowProj_castSucc, diagSec, diagImm_comp_proj]
  have hm : mergeIdx a.castSucc (Fin.last n) (Fin.castSucc_lt_last a) i.castSucc = i := by
    rw [← congrFun Fin.succAbove_last i]
    exact mergeIdx_succAbove a.castSucc (Fin.last n) (Fin.castSucc_lt_last a) i
  rw [hm]

/-- Composing `diagSec k C a` with `curvePowSnd k C n` recovers the `a`-th projection. -/
@[simp, reassoc]
theorem diagSec_comp_snd {n : ℕ} (a : Fin n) :
    diagSec k C a ≫ curvePowSnd k C n = curvePowProj k C a := by
  rw [← curvePowProj_last, diagSec, diagImm_comp_proj, mergeIdx_right]
  rfl

/-- The kernel ideal sheaf of `diagSec k C a` equals `diagIdeal k C a.castSucc (Fin.last n)`. -/
theorem ker_diagSec [IsSeparated (C ↘ Spec (.of k))] {n : ℕ} (a : Fin n) :
    (diagSec k C a).ker = diagIdeal k C a.castSucc (Fin.last n) :=
  ker_diagImm k C a.castSucc (Fin.last n) (Fin.castSucc_lt_last a)

/-- The ideal sheaf of the `a`-th tautological diagonal section on `C^{n+1}`. -/
def diagSecIdeal {n : ℕ} (a : Fin n) : (curvePow k C (n + 1)).IdealSheafData :=
  diagIdeal k C a.castSucc (Fin.last n)

/-- Definitional equation for `diagSecIdeal`. -/
lemma diagSecIdeal_def {n : ℕ} (a : Fin n) :
    diagSecIdeal k C a = diagIdeal k C a.castSucc (Fin.last n) := by rfl

/-- Partial prefix product `I_m = ∏_{b < m} Δ_{b, n}` on `C^{n+1}` for `m ≤ n`. -/
def prefixDiagIdeal (n m : ℕ) : (curvePow k C (n + 1)).IdealSheafData :=
  ∏ b ∈ (Finset.univ : Finset (Fin n)).filter (fun b ↦ b.1 < m), diagSecIdeal k C b

/-- Partial suffix product `R_m = ∏_{m ≤ b < n} Δ_{b, n}` on `C^{n+1}` for `m ≤ n`. -/
def suffixDiagIdeal (n m : ℕ) : (curvePow k C (n + 1)).IdealSheafData :=
  ∏ b ∈ (Finset.univ : Finset (Fin n)).filter (fun b ↦ m ≤ b.1), diagSecIdeal k C b

/-- The universal degree-`n` divisor ideal sheaf `D_univ = ∏_{a : Fin n} Δ_{a, n}` on
`C^{n+1}`. -/
def univDivIdeal (n : ℕ) : (curvePow k C (n + 1)).IdealSheafData :=
  ∏ a : Fin n, diagSecIdeal k C a

/-- Definitional equation for `univDivIdeal`. -/
lemma univDivIdeal_def (n : ℕ) :
    univDivIdeal k C n = ∏ a : Fin n, diagSecIdeal k C a := by rfl

/-- `prefixDiagIdeal k C n 0 = ⊤`. -/
@[simp]
lemma prefixDiagIdeal_zero (n : ℕ) : prefixDiagIdeal k C n 0 = ⊤ := by
  simp [prefixDiagIdeal, Scheme.IdealSheafData.one_eq_top]

/-- `suffixDiagIdeal k C n 0 = univDivIdeal k C n`. -/
@[simp]
lemma suffixDiagIdeal_zero (n : ℕ) : suffixDiagIdeal k C n 0 = univDivIdeal k C n := by
  simp [suffixDiagIdeal, univDivIdeal]

/-- `suffixDiagIdeal k C n n = ⊤`. -/
@[simp]
lemma suffixDiagIdeal_self (n : ℕ) : suffixDiagIdeal k C n n = ⊤ := by
  have hempty : ((Finset.univ : Finset (Fin n)).filter fun b ↦ n ≤ b.1) = ∅ := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_le]
    exact b.2
  simp [suffixDiagIdeal, hempty, Scheme.IdealSheafData.one_eq_top]

/-- Recursion for `prefixDiagIdeal k C n (m + 1)`. -/
lemma prefixDiagIdeal_succ {n m : ℕ} (hm : m < n) :
    prefixDiagIdeal k C n (m + 1) =
      prefixDiagIdeal k C n m * diagSecIdeal k C ⟨m, hm⟩ := by
  unfold prefixDiagIdeal
  have hins : (Finset.univ : Finset (Fin n)).filter (fun b ↦ b.1 < m + 1) =
      insert ⟨m, hm⟩ ((Finset.univ : Finset (Fin n)).filter (fun b ↦ b.1 < m)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : (⟨m, hm⟩ : Fin n) ∉
      (Finset.univ : Finset (Fin n)).filter (fun b ↦ b.1 < m) := by
    simp
  rw [hins, Finset.prod_insert hnot, mul_comm]

/-- Recursion for `suffixDiagIdeal k C n m`. -/
lemma suffixDiagIdeal_eq_mul_succ {n m : ℕ} (hm : m < n) :
    suffixDiagIdeal k C n m =
      diagSecIdeal k C ⟨m, hm⟩ * suffixDiagIdeal k C n (m + 1) := by
  unfold suffixDiagIdeal
  have hins : (Finset.univ : Finset (Fin n)).filter (fun b ↦ m ≤ b.1) =
      insert ⟨m, hm⟩ ((Finset.univ : Finset (Fin n)).filter (fun b ↦ m + 1 ≤ b.1)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : (⟨m, hm⟩ : Fin n) ∉
      (Finset.univ : Finset (Fin n)).filter (fun b ↦ m + 1 ≤ b.1) := by
    simp
  rw [hins, Finset.prod_insert hnot]

section SmoothProperCurve

variable [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]

omit [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] in
/-- `curvePowFst k C n` is proper. -/
lemma isProper_curvePowFst (n : ℕ) : IsProper (curvePowFst k C n) :=
  MorphismProperty.of_isPullback (isPullback_curvePow k C n).flip inferInstance

omit [IsProper (C ↘ Spec (.of k))] in
/-- `curvePowFst k C n` is smooth of relative dimension 1. -/
lemma smoothOfRelativeDimension_curvePowFst (n : ℕ) :
    SmoothOfRelativeDimension 1 (curvePowFst k C n) :=
  MorphismProperty.of_isPullback (isPullback_curvePow k C n).flip inferInstance

omit [IsProper (C ↘ Spec (.of k))] in
/-- `curvePowFst k C n` has relative dimension at most 1. -/
lemma relativeDimensionLE_curvePowFst (n : ℕ) :
    RelativeDimensionLE 1 (curvePowFst k C n) := by
  have _ : SmoothOfRelativeDimension 1 (curvePowFst k C n) :=
    smoothOfRelativeDimension_curvePowFst k C n
  infer_instance

/-- Each `diagSecIdeal k C a` is a relative effective Cartier divisor over `C^n`. -/
theorem isRelativeEffectiveCartier_diagSecIdeal {n : ℕ} (a : Fin n) :
    (diagSecIdeal k C a).IsRelativeEffectiveCartier (curvePowFst k C n) := by
  have _ : IsProper (curvePowFst k C n) := isProper_curvePowFst k C n
  have _ : SmoothOfRelativeDimension 1 (curvePowFst k C n) :=
    smoothOfRelativeDimension_curvePowFst k C n
  rw [diagSecIdeal, ← ker_diagSec k C a]
  exact Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
    (diagSec k C a) (diagSec_comp_fst k C a)

/-- `prefixDiagIdeal k C n m` is a relative effective Cartier divisor over `C^n`. -/
theorem isRelativeEffectiveCartier_prefixDiagIdeal (n m : ℕ) :
    (prefixDiagIdeal k C n m).IsRelativeEffectiveCartier (curvePowFst k C n) :=
  TauCeti.isRelativeEffectiveCartier_prod fun b _ ↦
    isRelativeEffectiveCartier_diagSecIdeal k C b

/-- `suffixDiagIdeal k C n m` is a relative effective Cartier divisor over `C^n`. -/
theorem isRelativeEffectiveCartier_suffixDiagIdeal (n m : ℕ) :
    (suffixDiagIdeal k C n m).IsRelativeEffectiveCartier (curvePowFst k C n) :=
  TauCeti.isRelativeEffectiveCartier_prod fun b _ ↦
    isRelativeEffectiveCartier_diagSecIdeal k C b

/-- The projection of `suffixDiagIdeal k C n m` to `C^n` is finite. -/
theorem isFinite_suffixDiagIdeal_comp_fst (n m : ℕ) :
    IsFinite ((suffixDiagIdeal k C n m).subschemeι ≫ curvePowFst k C n) := by
  have _ : IsProper (curvePowFst k C n) := isProper_curvePowFst k C n
  have _ : RelativeDimensionLE 1 (curvePowFst k C n) := relativeDimensionLE_curvePowFst k C n
  exact (isRelativeEffectiveCartier_suffixDiagIdeal k C n m).isFinite

/-- The projection of `univDivIdeal k C n` to `C^n` is finite. -/
theorem isFinite_univDivIdeal_comp_fst (n : ℕ) :
    IsFinite ((univDivIdeal k C n).subschemeι ≫ curvePowFst k C n) := by
  rw [← suffixDiagIdeal_zero]
  exact isFinite_suffixDiagIdeal_comp_fst k C n 0

/-- The universal evaluation projection `π_univ : V(D_univ) ⟶ C^n`. -/
def univDivProj (n : ℕ) : (univDivIdeal k C n).subscheme ⟶ curvePow k C n :=
  (univDivIdeal k C n).subschemeι ≫ curvePowFst k C n

omit [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] in
/-- Definitional equation for `univDivProj`. -/
lemma univDivProj_def (n : ℕ) :
    univDivProj k C n = (univDivIdeal k C n).subschemeι ≫ curvePowFst k C n := by rfl

/-- The universal evaluation map to the curve `q_univ : V(D_univ) ⟶ C`. -/
def univDivEval (n : ℕ) : (univDivIdeal k C n).subscheme ⟶ C :=
  (univDivIdeal k C n).subschemeι ≫ curvePowSnd k C n

omit [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] in
/-- Definitional equation for `univDivEval`. -/
lemma univDivEval_def (n : ℕ) :
    univDivEval k C n = (univDivIdeal k C n).subschemeι ≫ curvePowSnd k C n := by rfl

/-- The line bundle `F_m = p₂^* M ⊗ I_m` on `C^{n+1}` appearing in the `m`-th filtration
step. -/
def evalStepLine (n m : ℕ) (M : InvertibleSheaf C) :
    InvertibleSheaf (curvePow k C (n + 1)) :=
  InvertibleSheaf.tensorProduct
    ((InvertibleSheaf.pullback (curvePowSnd k C n)).obj M)
    (isRelativeEffectiveCartier_prefixDiagIdeal k C n m).isEffectiveCartier.toInvertibleSheaf

/-- The `m`-th filtration subsheaf `K_m = (f_m)_* (ι_m^* F_m)` on `C^n`. -/
def evalFilObj (n m : ℕ) (M : InvertibleSheaf C) : (curvePow k C n).Modules :=
  (pushforward ((suffixDiagIdeal k C n m).subschemeι ≫ curvePowFst k C n)).obj
    ((Scheme.Modules.pullback (suffixDiagIdeal k C n m).subschemeι).obj
      (evalStepLine k C n m M).obj)

/-- The `m`-th graded piece `L_m = σ_m^* F_m` on `C^n` for `m : Fin n`. -/
def evalFilPiece {n : ℕ} (M : InvertibleSheaf C) (m : Fin n) :
    InvertibleSheaf (curvePow k C n) :=
  (InvertibleSheaf.pullback (diagSec k C m)).obj (evalStepLine k C n m.1 M)

/-- The line-bundle class of the `m`-th graded piece `evalFilPiece M m` is
`[pr_m^* M] * ∏_{b < m} [𝒪(-Δ_{b, m})]`, written with an explicit `if h : b < m` product
matching `CurveProductEuler.diagTwist`. -/
theorem lineBundleClass_evalFilPiece_eq_ite {n : ℕ} (M : InvertibleSheaf C) (m : Fin n) :
    LineBundleClass.mk (evalFilPiece k C M m) =
      LineBundleClass.pullback (curvePowProj k C m) (LineBundleClass.mk M) *
        ∏ b : Fin n, if h : b < m then diagClassPic k C b m h.ne else 1 := by
  have hpreCart : (prefixDiagIdeal k C n m.1).IsEffectiveCartier :=
    (isRelativeEffectiveCartier_prefixDiagIdeal k C n m.1).isEffectiveCartier
  have hprod :
      LineBundleClass.pullback (diagSec k C m)
        (LineBundleClass.mk hpreCart.toInvertibleSheaf) =
      ∏ b : Fin n, if h : b < m then diagClassPic k C b m h.ne else 1 := by
    let s : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter (fun b ↦ b.1 < m.1)
    have hcart : ∀ b ∈ s, (diagSecIdeal k C b).IsEffectiveCartier := fun b _ ↦
      (isRelativeEffectiveCartier_diagSecIdeal k C b).isEffectiveCartier
    have hpre :
        LineBundleClass.mk hpreCart.toInvertibleSheaf =
        ∏ b ∈ s.attach,
          diagClassPic k C b.1.castSucc (Fin.last n) (Fin.castSucc_lt_last b.1).ne := by
      refine (LineBundleClass.mk_toInvertibleSheaf_congr _
        (TauCeti.isEffectiveCartier_prod hcart) rfl).trans ?_
      rw [LineBundleClass.mk_toInvertibleSheaf_prod s hcart]
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      rw [diagClassPic_eq]
      exact LineBundleClass.mk_toInvertibleSheaf_congr _ _ rfl
    rw [hpre, ← LineBundleClass.pullbackHom_apply, map_prod, Finset.prod_dite,
      Finset.prod_const_one, mul_one]
    simp_rw [LineBundleClass.pullbackHom_apply]
    refine Finset.prod_bij
      (fun b _ ↦ ⟨b.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp b.2).2⟩⟩)
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_attach _ _
    · intro a _ b _ h; exact Subtype.ext (congrArg Subtype.val h)
    · intro b _
      refine ⟨⟨b.1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp b.2).2⟩⟩,
        Finset.mem_attach _ _, rfl⟩
    · intro b _
      have hbm : b.1 < m := (Finset.mem_filter.mp b.2).2
      have hlt : b.1.castSucc < Fin.last n := Fin.castSucc_lt_last b.1
      have hne : (b.1.castSucc, Fin.last n) ≠ (m.castSucc, Fin.last n) := fun h ↦
        hbm.ne (Fin.castSucc_injective n (congrArg Prod.fst h))
      have hpb := pullback_diagImm_diagClassPic_other k C m.castSucc (Fin.last n)
        (Fin.castSucc_lt_last m) hlt hne
      have hmb : mergeIdx m.castSucc (Fin.last n) (Fin.castSucc_lt_last m) b.1.castSucc =
          b.1 := by
        rw [← congrFun Fin.succAbove_last b.1]
        exact mergeIdx_succAbove m.castSucc (Fin.last n) (Fin.castSucc_lt_last m) b.1
      have hml : mergeIdx m.castSucc (Fin.last n) (Fin.castSucc_lt_last m) (Fin.last n) = m := by
        rw [mergeIdx_right]; rfl
      rw [diagSec]
      simpa only [hmb, hml] using hpb
  unfold evalFilPiece evalStepLine
  rw [← LineBundleClass.pullback_mk, LineBundleClass.mk_tensorProduct,
    LineBundleClass.pullback_mul, ← LineBundleClass.pullback_mk,
    LineBundleClass.pullback_comp, diagSec_comp_snd, hprod]

/-- The top filtration term `evalFilObj n n M` is zero (the empty divisor has zero pushforward). -/
lemma isZero_evalFilObj_self (n : ℕ) (M : InvertibleSheaf C) :
    IsZero (evalFilObj k C n n M) := by
  have hempty : IsEmpty (suffixDiagIdeal k C n n).subscheme := by
    rw [suffixDiagIdeal_self]
    rw [← Scheme.Hom.ker_eq_top_iff_isEmpty, Scheme.IdealSheafData.ker_subschemeι]
  rw [IsZero.iff_id_eq_zero]
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
  ext s
  have hbot : ((suffixDiagIdeal k C n n).subschemeι ≫ curvePowFst k C n) ⁻¹ᵁ U = ⊥ := by
    ext x
    exact hempty.elim x
  have _ : Subsingleton Γ((evalFilObj k C n n M), U) := by
    change Subsingleton Γ((Scheme.Modules.pullback (suffixDiagIdeal k C n n).subschemeι).obj
      (evalStepLine k C n n M).obj,
      ((suffixDiagIdeal k C n n).subschemeι ≫ curvePowFst k C n) ⁻¹ᵁ U)
    rw [hbot]
    have _ : Subsingleton Γ((suffixDiagIdeal k C n n).subscheme, ⊥) := inferInstance
    exact Module.subsingleton Γ((suffixDiagIdeal k C n n).subscheme, ⊥) _
  exact Subsingleton.elim _ _

/-- Short exact filtration step `0 ⟶ K_{m+1} ⟶ K_m ⟶ L_m ⟶ 0` on `C^n` for `m < n`. -/
theorem exists_shortExact_evalFilStep {n m : ℕ} (hm : m < n) (M : InvertibleSheaf C) :
    ∃ (i : evalFilObj k C n (m + 1) M ⟶ evalFilObj k C n m M)
      (p : evalFilObj k C n m M ⟶ (evalFilPiece k C M ⟨m, hm⟩).obj)
      (hip : i ≫ p = 0),
      (ShortComplex.mk i p hip).ShortExact := by
  let X := curvePow k C (n + 1)
  let p₁ : X ⟶ curvePow k C n := curvePowFst k C n
  let a : Fin n := ⟨m, hm⟩
  let I : X.IdealSheafData := diagSecIdeal k C a
  let J : X.IdealSheafData := suffixDiagIdeal k C n (m + 1)
  have hI : I.IsEffectiveCartier :=
    (isRelativeEffectiveCartier_diagSecIdeal k C a).isEffectiveCartier
  have hJ : J.IsEffectiveCartier :=
    (isRelativeEffectiveCartier_suffixDiagIdeal k C n (m + 1)).isEffectiveCartier
  have hpre_m : (prefixDiagIdeal k C n m).IsEffectiveCartier :=
    (isRelativeEffectiveCartier_prefixDiagIdeal k C n m).isEffectiveCartier
  have hpre_m1 : (prefixDiagIdeal k C n (m + 1)).IsEffectiveCartier :=
    (isRelativeEffectiveCartier_prefixDiagIdeal k C n (m + 1)).isEffectiveCartier
  have hRm : suffixDiagIdeal k C n m = I * J := suffixDiagIdeal_eq_mul_succ k C hm
  obtain ⟨α₀, β₀, hαβ₀, hS₀⟩ := shortExact_idealSheaf_mul hI hJ
  let Fm : FiniteLocallyFreeSheaf X :=
    (InvertibleSheaf.toFiniteLocallyFree X).obj (evalStepLine k C n m M)
  have hST : ((ShortComplex.mk α₀ β₀ hαβ₀).map (tensorLeft Fm.obj)).ShortExact :=
    Scheme.Modules.shortExact_map_tensorLeft Fm.obj hS₀
  have hIm1 : prefixDiagIdeal k C n (m + 1) = prefixDiagIdeal k C n m * I :=
    prefixDiagIdeal_succ k C hm
  let eF_next : Fm.obj ⊗ I.sheaf ≅ (evalStepLine k C n (m + 1) M).obj :=
    (InvertibleSheaf.tensorProductObjIso
        ((InvertibleSheaf.pullback (curvePowSnd k C n)).obj M)
        hpre_m.toInvertibleSheaf ⊗ᵢ Iso.refl I.sheaf) ≪≫
      (α_ _ _ _) ≪≫
      (Iso.refl _ ⊗ᵢ
        ((eqToIso hpre_m.toInvertibleSheaf_obj ⊗ᵢ Iso.refl I.sheaf) ≪≫
          sheafMulIso hpre_m hI ≪≫
          eqToIso (congrArg Scheme.IdealSheafData.sheaf hIm1.symm) ≪≫
          (eqToIso hpre_m1.toInvertibleSheaf_obj).symm)) ≪≫
      (InvertibleSheaf.tensorProductObjIso
        ((InvertibleSheaf.pullback (curvePowSnd k C n)).obj M)
        hpre_m1.toInvertibleSheaf).symm
  let eL : Fm.obj ⊗
        (pushforward J.subschemeι).obj ((Scheme.Modules.pullback J.subschemeι).obj I.sheaf) ≅
      (pushforward J.subschemeι).obj
        ((Scheme.Modules.pullback J.subschemeι).obj (evalStepLine k C n (m + 1) M).obj) :=
    (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso J.subschemeι Fm).app _ ≪≫
      (pushforward J.subschemeι).mapIso
        ((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj J.subschemeι Fm) ⊗ᵢ
            Iso.refl _) ≪≫
          ((Scheme.Modules.pullbackTensorLeftIso J.subschemeι Fm.obj).app I.sheaf).symm ≪≫
          (Scheme.Modules.pullback J.subschemeι).mapIso eF_next)
  have _ : IsFinite (J.subschemeι ≫ p₁) := isFinite_suffixDiagIdeal_comp_fst k C n (m + 1)
  have _ : ((Scheme.Modules.pullback J.subschemeι).obj
      (evalStepLine k C n (m + 1) M).obj).IsQuasicoherent :=
    inferInstance
  have hS_push : (((ShortComplex.mk α₀ β₀ hαβ₀).map (tensorLeft Fm.obj)).map
      (pushforward p₁)).ShortExact :=
    shortExact_pushforward_of_iso_closedImmersion p₁ J.subschemeι hST _ eL
  let e1 : (pushforward p₁).obj
        (Fm.obj ⊗
          (pushforward J.subschemeι).obj ((Scheme.Modules.pullback J.subschemeι).obj I.sheaf)) ≅
      evalFilObj k C n (m + 1) M :=
    (pushforward p₁).mapIso eL ≪≫
      (pushforwardComp J.subschemeι p₁).app _
  let e2_pre : Fm.obj ⊗
        (pushforward (I * J).subschemeι).obj (𝟙_ (I * J).subscheme.Modules) ≅
      (pushforward (I * J).subschemeι).obj
        ((Scheme.Modules.pullback (I * J).subschemeι).obj Fm.obj) :=
    FiniteLocallyFreeSheaf.tensorPushforwardUnitIso (I * J).subschemeι Fm ≪≫
      (pushforward (I * J).subschemeι).mapIso
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (I * J).subschemeι Fm))
  let e2 : (pushforward p₁).obj
        (Fm.obj ⊗ (pushforward (I * J).subschemeι).obj (𝟙_ (I * J).subscheme.Modules)) ≅
      evalFilObj k C n m M :=
    (pushforward p₁).mapIso e2_pre ≪≫
      (pushforwardComp (I * J).subschemeι p₁).app _ ≪≫
      eqToIso (by dsimp only [evalFilObj, Fm, p₁]; rw [hRm]; rfl)
  have hkerI : (diagSec k C a).ker = I := ker_diagSec k C a
  have _ : IsProper p₁ := isProper_curvePowFst k C n
  have _ : IsClosedImmersion (diagSec k C a) :=
    (diagSec k C a).isClosedImmersion_of_comp_eq_id (diagSec_comp_fst k C a)
  have _ : IsIso (I.subschemeι ≫ p₁) := by
    rw [← hkerI]
    exact (diagSec k C a).isIso_ker_subschemeι_comp (diagSec_comp_fst k C a)
  have hsec_eq : inv (I.subschemeι ≫ p₁) ≫ I.subschemeι = diagSec k C a := by
    rw [← cancel_epi (I.subschemeι ≫ p₁), IsIso.hom_inv_id_assoc]
    have h1 : diagSec k C a = I.sectionOfIsIso p₁ :=
      (I.eq_sectionOfIsIso_iff p₁ (diagSec_comp_fst k C a)).mpr hkerI
    rw [h1, Category.assoc]
    exact (I.subschemeι_comp_comp_sectionOfIsIso p₁).symm
  let e3_pre : Fm.obj ⊗ (pushforward I.subschemeι).obj (𝟙_ I.subscheme.Modules) ≅
      (pushforward I.subschemeι).obj ((Scheme.Modules.pullback I.subschemeι).obj Fm.obj) :=
    FiniteLocallyFreeSheaf.tensorPushforwardUnitIso I.subschemeι Fm ≪≫
      (pushforward I.subschemeι).mapIso
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj I.subschemeι Fm))
  let e3 : (pushforward p₁).obj
        (Fm.obj ⊗ (pushforward I.subschemeι).obj (𝟙_ I.subscheme.Modules)) ≅
      (evalFilPiece k C M a).obj :=
    (pushforward p₁).mapIso e3_pre ≪≫
      (pushforwardComp I.subschemeι p₁).app _ ≪≫
      (pushforwardIsoPullbackOfIso (asIso (I.subschemeι ≫ p₁))).app _ ≪≫
      (pullbackComp (inv (I.subschemeι ≫ p₁)) I.subschemeι).app Fm.obj ≪≫
      (pullbackCongr hsec_eq).app Fm.obj ≪≫
      eqToIso (InvertibleSheaf.pullback_obj_obj (diagSec k C a) (evalStepLine k C n m M)).symm
  let i := e1.inv ≫ (pushforward p₁).map (Fm.obj ◁ α₀) ≫ e2.hom
  let p := e2.inv ≫ (pushforward p₁).map (Fm.obj ◁ β₀) ≫ e3.hom
  have hip : i ≫ p = 0 := by
    have hz : (Fm.obj ◁ α₀) ≫ (Fm.obj ◁ β₀) = 0 :=
      ((ShortComplex.mk α₀ β₀ hαβ₀).map (tensorLeft Fm.obj)).zero
    dsimp only [i, p]
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc, hz,
      Functor.map_zero, zero_comp, comp_zero]
  refine ⟨i, p, hip, ShortComplex.shortExact_of_iso ?_ hS_push⟩
  exact ShortComplex.isoMk e1 e2 e3
    (by
      change e1.hom ≫ e1.inv ≫ (pushforward p₁).map (Fm.obj ◁ α₀) ≫ e2.hom =
        (pushforward p₁).map (Fm.obj ◁ α₀) ≫ e2.hom
      rw [Iso.hom_inv_id_assoc])
    (by
      change e2.hom ≫ e2.inv ≫ (pushforward p₁).map (Fm.obj ◁ β₀) ≫ e3.hom =
        (pushforward p₁).map (Fm.obj ◁ β₀) ≫ e3.hom
      rw [Iso.hom_inv_id_assoc])

/-- Base case `d = 0` for the downward filtration induction on `evalFilObj`. -/
private lemma evalFilObj_isFLF_and_filtration_zero (n : ℕ) (M : InvertibleSheaf C) :
    ∃ (hflf : Scheme.Modules.isFiniteLocallyFree (curvePow k C n) (evalFilObj k C n (n - 0) M)),
      HasLineBundleFiltration 0 ⟨evalFilObj k C n (n - 0) M, hflf⟩
        (fun j : Fin 0 ↦
          (InvertibleSheaf.toFiniteLocallyFree (curvePow k C n)).obj
            (evalFilPiece k C (n := n) M ⟨n - 1 - j.1, by omega⟩)) := by
  have hzero : IsZero (evalFilObj k C n (n - 0) M) := by
    simpa using isZero_evalFilObj_self k C n M
  let Z0 : FiniteLocallyFreeSheaf (curvePow k C n) :=
    FiniteLocallyFreeSheaf.free (curvePow k C n) PEmpty
  have hZ0_zero : IsZero Z0.obj :=
    isZero_of_forall_rank_eq_zero Z0 fun x ↦ by
      simp [Z0, FiniteLocallyFreeSheaf.rank_free_apply]
  have e0 : evalFilObj k C n (n - 0) M ≅ Z0.obj := hzero.iso hZ0_zero
  have hflf :
      Scheme.Modules.isFiniteLocallyFree (curvePow k C n) (evalFilObj k C n (n - 0) M) :=
    (Scheme.Modules.isFiniteLocallyFree (curvePow k C n)).prop_of_iso e0.symm Z0.property
  refine ⟨hflf, .zero _ _ fun x ↦ ?_⟩
  have hreq := DFunLike.congr_fun
    (FiniteLocallyFreeSheaf.rank_eq_of_iso (E := ⟨evalFilObj k C n (n - 0) M, hflf⟩)
      (F := Z0) e0) x
  simpa [Z0, FiniteLocallyFreeSheaf.rank_free_apply] using hreq

/-- Each filtration object `evalFilObj n m M` is quasi-coherent. -/
private lemma isQuasicoherent_evalFilObj (n m : ℕ) (M : InvertibleSheaf C) :
    (evalFilObj k C n m M).IsQuasicoherent := by
  have _ : IsFinite ((suffixDiagIdeal k C n m).subschemeι ≫ curvePowFst k C n) :=
    isFinite_suffixDiagIdeal_comp_fst k C n m
  exact Scheme.Modules.isQuasicoherent_pushforward _ _

/-- Abstract inductive step for extending a line-bundle filtration across a short exact sequence. -/
private lemma exists_flf_and_filtration_succ {X : Scheme.{u}} {d : ℕ}
    {A A₀ B C_obj : X.Modules} [B.IsQuasicoherent]
    (hA : Scheme.Modules.isFiniteLocallyFree X A)
    (L : Fin (d + 1) → FiniteLocallyFreeSheaf X)
    (hLast : ∀ x : X, (L (Fin.last d)).rank x = 1)
    (hfilA : HasLineBundleFiltration d ⟨A, hA⟩ (fun j ↦ L j.castSucc))
    (eA : A ≅ A₀) (i₀ : A₀ ⟶ B) (p₀ : B ⟶ C_obj) (hip₀ : i₀ ≫ p₀ = 0)
    (hS₀ : (ShortComplex.mk i₀ p₀ hip₀).ShortExact)
    (eC : C_obj ≅ (L (Fin.last d)).obj) :
    ∃ hB : Scheme.Modules.isFiniteLocallyFree X B,
      HasLineBundleFiltration (d + 1) ⟨B, hB⟩ L := by
  let i : A ⟶ B := eA.hom ≫ i₀
  let p : B ⟶ (L (Fin.last d)).obj := p₀ ≫ eC.hom
  have hip : i ≫ p = 0 := by
    dsimp only [i, p]
    rw [Category.assoc, reassoc_of% hip₀, zero_comp, comp_zero]
  have hS : (ShortComplex.mk i p hip).ShortExact := by
    refine ShortComplex.shortExact_of_iso ?_ hS₀
    exact ShortComplex.isoMk eA.symm (Iso.refl _) eC
      (by dsimp [i]; rw [Iso.inv_hom_id_assoc, Category.comp_id])
      (by simp [p])
  have hB : Scheme.Modules.isFiniteLocallyFree X B :=
    isFiniteLocallyFree_of_shortExact_mid (A := ⟨A, hA⟩) (C := L (Fin.last d)) hS
  exact ⟨hB, .succ hLast i p hip hS hfilA⟩

/-- Inductive step `d ↦ d + 1` for the downward filtration induction on `evalFilObj`. -/
private lemma evalFilObj_isFLF_and_filtration_step (n : ℕ) (M : InvertibleSheaf C) (d : ℕ)
    (hd : d + 1 ≤ n)
    (hflf_prev :
      Scheme.Modules.isFiniteLocallyFree (curvePow k C n) (evalFilObj k C n (n - d) M))
    (hfil_prev :
      HasLineBundleFiltration d ⟨evalFilObj k C n (n - d) M, hflf_prev⟩
        (fun j : Fin d ↦
          (InvertibleSheaf.toFiniteLocallyFree (curvePow k C n)).obj
            (evalFilPiece k C (n := n) M ⟨n - 1 - j.1, by omega⟩))) :
    ∃ (hflf :
        Scheme.Modules.isFiniteLocallyFree (curvePow k C n) (evalFilObj k C n (n - (d + 1)) M)),
      HasLineBundleFiltration (d + 1) ⟨evalFilObj k C n (n - (d + 1)) M, hflf⟩
        (fun j : Fin (d + 1) ↦
          (InvertibleSheaf.toFiniteLocallyFree (curvePow k C n)).obj
            (evalFilPiece k C (n := n) M ⟨n - 1 - j.1, by omega⟩)) := by
  have hm : n - (d + 1) < n := by omega
  have hm1 : n - (d + 1) + 1 = n - d := by omega
  obtain ⟨i₀, p₀, hip₀, hS₀⟩ := exists_shortExact_evalFilStep k C hm M
  have _ : (evalFilObj k C n (n - (d + 1)) M).IsQuasicoherent :=
    isQuasicoherent_evalFilObj k C n (n - (d + 1)) M
  have hlast_eq : (⟨n - 1 - (Fin.last d).1, by omega⟩ : Fin n) = ⟨n - (d + 1), hm⟩ :=
    Fin.ext (by simp; omega)
  exact exists_flf_and_filtration_succ hflf_prev
    (fun j : Fin (d + 1) ↦
      (InvertibleSheaf.toFiniteLocallyFree (curvePow k C n)).obj
        (evalFilPiece k C (n := n) M ⟨n - 1 - j.1, by omega⟩))
    (fun x ↦ InvertibleSheaf.rank_toFiniteLocallyFree_apply _ x)
    hfil_prev
    (eqToIso (congrArg (fun t ↦ evalFilObj k C n t M) hm1.symm))
    i₀ p₀ hip₀ hS₀
    (eqToIso (congrArg (fun idx ↦ (evalFilPiece k C (n := n) M idx).obj) hlast_eq.symm))

/-- Downward induction proving each `evalFilObj n (n - d) M` is finite locally free with a
line-bundle filtration of length `d` in reverse order. -/
private lemma evalFilObj_isFLF_and_filtration (n : ℕ) (M : InvertibleSheaf C) (d : ℕ)
    (hd : d ≤ n) :
    ∃ (hflf : Scheme.Modules.isFiniteLocallyFree (curvePow k C n) (evalFilObj k C n (n - d) M)),
      HasLineBundleFiltration d ⟨evalFilObj k C n (n - d) M, hflf⟩
        (fun j : Fin d ↦
          (InvertibleSheaf.toFiniteLocallyFree (curvePow k C n)).obj
            (evalFilPiece k C (n := n) M ⟨n - 1 - j.1, by omega⟩)) := by
  induction d with
  | zero => exact evalFilObj_isFLF_and_filtration_zero k C n M
  | succ d ih =>
    obtain ⟨hflf_prev, hfil_prev⟩ := ih (by omega)
    exact evalFilObj_isFLF_and_filtration_step k C n M d hd hflf_prev hfil_prev

/-- Canonical isomorphism between `evalFilObj n 0 M` and `(π_univ)_* (q_univ^* M)`. -/
def evalFilObjZeroIso (n : ℕ) (M : InvertibleSheaf C) :
    evalFilObj k C n 0 M ≅
      (pushforward (univDivProj k C n)).obj
        ((Scheme.Modules.pullback (univDivEval k C n)).obj M.obj) := by
  have htop : prefixDiagIdeal k C n 0 = ⊤ := prefixDiagIdeal_zero k C n
  have hR0 : suffixDiagIdeal k C n 0 = univDivIdeal k C n := suffixDiagIdeal_zero k C n
  have hpre0 : (prefixDiagIdeal k C n 0).IsEffectiveCartier :=
    (isRelativeEffectiveCartier_prefixDiagIdeal k C n 0).isEffectiveCartier
  let eTop : (⊤ : (curvePow k C (n + 1)).IdealSheafData).sheaf ≅
      𝟙_ (curvePow k C (n + 1)).Modules :=
    ((⊤ : (curvePow k C (n + 1)).IdealSheafData).unitIsoOfForallIdealEqSpan (a := 1)
      (fun U ↦ by rw [map_one]; exact IsSMulRegular.one _)
      (fun U ↦ by rw [map_one, Ideal.span_singleton_one, Scheme.IdealSheafData.ideal_top,
        Pi.top_apply])).symm
  let eF0 : (evalStepLine k C n 0 M).obj ≅
      (Scheme.Modules.pullback (curvePowSnd k C n)).obj M.obj :=
    InvertibleSheaf.tensorProductObjIso
        ((InvertibleSheaf.pullback (curvePowSnd k C n)).obj M)
        hpre0.toInvertibleSheaf ≪≫
      (eqToIso (InvertibleSheaf.pullback_obj_obj (curvePowSnd k C n) M) ⊗ᵢ
        (eqToIso hpre0.toInvertibleSheaf_obj ≪≫
          eqToIso (congrArg Scheme.IdealSheafData.sheaf htop) ≪≫ eTop)) ≪≫ ρ_ _
  exact eqToIso (by rw [evalFilObj, hR0, univDivProj]) ≪≫
    (pushforward (univDivProj k C n)).mapIso
      ((Scheme.Modules.pullback (univDivIdeal k C n).subschemeι).mapIso eF0 ≪≫
        (pullbackComp (univDivIdeal k C n).subschemeι (curvePowSnd k C n)).app M.obj)

/-- The evaluation vector bundle `E_n = (π_univ)_* (q_univ^* M)` on `C^n`. -/
def evalBundle (n : ℕ) (M : InvertibleSheaf C) : FiniteLocallyFreeSheaf (curvePow k C n) :=
  ⟨(pushforward (univDivProj k C n)).obj
      ((Scheme.Modules.pullback (univDivEval k C n)).obj M.obj),
    (Scheme.Modules.isFiniteLocallyFree (curvePow k C n)).prop_of_iso
      (eqToIso (congrArg (fun t ↦ evalFilObj k C n t M) (Nat.sub_self n)) ≪≫
        evalFilObjZeroIso k C n M)
      (evalFilObj_isFLF_and_filtration k C n M n le_rfl).1⟩

/-- The underlying sheaf of `evalBundle k C n M` is `(π_univ)_* (q_univ^* M)`. -/
@[simp]
lemma evalBundle_obj (n : ℕ) (M : InvertibleSheaf C) :
    (evalBundle k C n M).obj =
      (pushforward (univDivProj k C n)).obj
        ((Scheme.Modules.pullback (univDivEval k C n)).obj M.obj) := by
  unfold evalBundle
  rfl

/-- **Main filtration theorem:** `evalBundle k C n M` admits a line-bundle filtration of length `n`
whose `j`-th piece is `evalFilPiece k C M j.rev`. -/
theorem hasLineBundleFiltration_evalBundle (n : ℕ) (M : InvertibleSheaf C) :
    HasLineBundleFiltration n (evalBundle k C n M)
      (fun j : Fin n ↦
        (InvertibleSheaf.toFiniteLocallyFree (curvePow k C n)).obj
          (evalFilPiece k C M j.rev)) := by
  obtain ⟨hflf, hfil⟩ := evalFilObj_isFLF_and_filtration k C n M n le_rfl
  have hsub : n - n = 0 := Nat.sub_self n
  let eE : evalFilObj k C n (n - n) M ≅ (evalBundle k C n M).obj :=
    eqToIso (congrArg (fun t ↦ evalFilObj k C n t M) hsub) ≪≫ evalFilObjZeroIso k C n M
  refine hfil.of_iso eE fun j ↦ ?_
  have hj : (⟨n - 1 - j.1, by omega⟩ : Fin n) = j.rev := Fin.ext (by simp [Fin.val_rev]; omega)
  exact eqToIso (congrArg (fun idx ↦ (evalFilPiece k C M idx).obj) hj)

end SmoothProperCurve

end EvalFiltration

end AlgebraicGeometry
