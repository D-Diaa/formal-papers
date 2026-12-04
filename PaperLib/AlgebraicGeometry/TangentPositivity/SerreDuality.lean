/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.TangentPositivity.KoszulAdjunction
public import PaperLib.AlgebraicGeometry.TangentPositivity.ClosedAdjunction
public import PaperLib.AlgebraicGeometry.TangentPositivity.YonedaSerre
public import PaperLib.AlgebraicGeometry.TangentPositivity.ProjectiveCanonical
public import PaperLib.AlgebraicGeometry.TangentPositivity.SerreVanishing
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LinearAction
public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Preadditive.Injective.Resolution

import TauCeti.AlgebraicGeometry.Modules.InternalHom.GlobalSections

/-!
# Serre Duality on Smooth Projective Schemes over a Field (under standard Lean axioms)

This module assembles the pure-proof under standard Lean axioms of Grothendieck–Serre duality on
an arbitrary smooth
projective scheme `X` of relative dimension `d` over a field `k`.

## Proof architecture

1. **Ambient projective embedding** (`exists_closedImmersion_projSymSpace`): every projective
   `k`-scheme `X` admits a closed immersion `i : X ⟶ ℙ^{n+1}_k = Proj Sym(k^{n+2})` over `k`
   with `d ≤ n + 1`, so codimension `r = n + 1 - d ≥ 0`.
2. **Serre finiteness for projective schemes** (`serre_finiteness_of_isProjective`):
   `FiniteDimensional k (H^q(X, M))` for every coherent `M` and `q : ℕ`.
3. **Top-degree vanishing** (`subsingleton_cohomology_of_gt`): for coherent `M` on smooth
   projective `X / k` of dimension `d`, `H^q(X, M) = 0` for all `q > d`, combining
   `ClosedAdjunction.subsingleton_ext_pushforward_of_lt` (for `d < q ≤ n + 1`) and projective
   space cohomological dimension (for `q > n + 1`).
4. **Coherent Serre duality** (`nonempty_serre_duality_coherent`): for coherent `M` and `q ≤ d`,
   `H^q(X, M) ≃ₗ[k] Dual k (Ext^{d - q}(M, ω_{X/k}))`, combining
   `YonedaSerre.nonempty_cohomology_linearEquiv_dual_ext_canonical`,
   `ClosedAdjunction.extShiftLinearEquivOfClosedImmersion`, and
   `KoszulAdjunction.koszulAdjunctionIso`.
5. **Locally free and invertible Serre duality** (`extLocallyFreeLinearEquivCohomology`,
   `nonempty_serre_duality_locallyFree`, `nonempty_serre_duality_invertible`,
   `finrank_cohomology_serre_duality`): using dualizability (`tensorLeftAdjunction`) and
   `k`-linearity of `tensorLeft D`, `Ext^p(E, N) ≃ₗ[k] H^p(X, E^∨ ⊗ N)` for finite locally free
   `E`, yielding
   `H^q(X, L) ≃ₗ[k] Dual k (H^{d - q}(X, L^∨ ⊗ ω_{X/k}))` and
   `finrank k (H^q(X, L)) = finrank k (H^{d - q}(X, L^∨ ⊗ ω_{X/k}))`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
  (Cohomology cohomologyFunctor cohomologyMap cohomologyδ)
open scoped SchemeModulesLinear TensorProduct

universe u

namespace AlgebraicGeometry

/-! ### 1. Embedding into `ℙ^{n+1}_k = Proj Sym(k^{n+2})` -/

section ProjectiveEmbedding

variable (k : Type u) [Field k]

/-- Any projective `k`-scheme admits a closed immersion over `k` into
`ℙ^{n+1}_k = Proj Sym(k^{n+2})` with `d ≤ n + 1`. -/
theorem exists_closedImmersion_projSymSpace {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [X.IsProjectiveOver k] (d : ℕ) :
    ∃ (n : ℕ) (i : X ⟶ projSymSpace k n),
      d ≤ n + 1 ∧ IsClosedImmersion i ∧ i.IsOver (Spec (.of k)) := by
  obtain ⟨M, _, _, _, f, hf, hfOver⟩ :=
    Scheme.IsProjectiveOver.exists_isClosedImmersion (R := k) (X := X)
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  let m := Module.finrank k M
  let n := max m d
  have hmn : m ≤ n + 2 := by omega
  have hdn : d ≤ n + 1 := by omega
  let b : Module.Basis (Fin m) k M := Module.finBasis k M
  let π : (Fin (n + 2) → k) →ₗ[k] M :=
    Fintype.linearCombination k (fun j : Fin (n + 2) ↦ if h : j.1 < m then b ⟨j.1, h⟩ else 0)
  have hπ : Function.Surjective π := by
    intro x
    refine ⟨fun j ↦ if h : j.1 < m then b.repr x ⟨j.1, h⟩ else 0, ?_⟩
    have hsum :
        (∑ j : Fin (n + 2),
          (if h : j.1 < m then b.repr x ⟨j.1, h⟩ else 0) •
            (if h : j.1 < m then b ⟨j.1, h⟩ else 0)) =
          ∑ r : Fin m, b.repr x r • b r := by
      refine (Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE hmn))
        (Finset.subset_univ _) ?_).symm.trans ?_
      · intro j _ hj
        have hge : ¬ j.1 < m := by
          intro hlt
          exact hj (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [hge]
      · rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hmn hab)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [r.isLt]
    calc π (fun j ↦ if h : j.1 < m then b.repr x ⟨j.1, h⟩ else 0)
        = ∑ j : Fin (n + 2),
            (if h : j.1 < m then b.repr x ⟨j.1, h⟩ else 0) •
              (if h : j.1 < m then b ⟨j.1, h⟩ else 0) := by
          simp [π, Fintype.linearCombination_apply]
      _ = ∑ r : Fin m, b.repr x r • b r := hsum
      _ = x := b.sum_repr x
  let φ := _root_.SymmetricAlgebra.gradedMap k π
  have hφ : Function.Surjective φ := by
    simpa only [φ, Function.Surjective, _root_.SymmetricAlgebra.gradedMap_apply] using
      _root_.SymmetricAlgebra.map_surjective k π hπ
  let hfφ := HomogeneousIdeal.irrelevant_le_map_of_surjective φ hφ
  let g : Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k M) ⟶ projSymSpace k n :=
    Proj.map φ hfφ
  have _ : IsClosedImmersion g := Proj.isClosedImmersion_map φ hfφ hφ
  have hgOver : g.IsOver (Spec (.of k)) := by
    refine ⟨?_⟩
    rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec, TauCeti.SymmetricAlgebra.over_eq_projToSpec,
      TauCeti.SymmetricAlgebra.projToSpec_def, TauCeti.SymmetricAlgebra.projToSpec_def,
      ← Proj.toSpecCoeff_def, ← Proj.toSpecCoeff_def, Proj.map_toSpecCoeff]
    intro r
    apply Subtype.ext
    simp [φ, GradedRingHom.gradedZeroRingHom]
  exact ⟨n, f ≫ g, hdn, inferInstance, inferInstance⟩

/-- Coherent sheaf cohomology on any projective scheme over a field is finite-dimensional. -/
theorem serre_finiteness_of_isProjective {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [X.IsProjectiveOver k] (M : X.Modules) [M.IsCoherent] (q : ℕ) :
    FiniteDimensional k (Cohomology M q) := by
  obtain ⟨n, i, _, hi, hio⟩ := exists_closedImmersion_projSymSpace k (X := X) 0
  have _ : IsLocallyNoetherian (projSymSpace k n) := inferInstance
  have hfin : Module.Finite k (Cohomology ((Scheme.Modules.pushforward i).obj M) q) :=
    serre_finiteness_projectiveSpace (R := k) n q ((Scheme.Modules.pushforward i).obj M)
  exact Module.Finite.equiv (Scheme.Hom.cohomologyPushforwardBaseLinearEquiv i k M q)

end ProjectiveEmbedding

/-! ### 2. Canonical Sheaf Identifications and Ext Linear Equivalences -/

section CanonicalAndExt

variable (k : Type u) [Field k]

/-- On a smooth `k`-scheme of constant relative dimension `d`, the underlying module of
`canonicalSheaf k X` is canonically isomorphic to `⋀^d Ω_{X/k}`. -/
def canonicalSheafObjIsoExteriorPower (X : Scheme.{u}) [X.Over (Spec (.of k))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))] :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    (canonicalSheaf k X).obj ≅
      KoszulAdjunction.exteriorPowerMod X d (X.relativeDifferentials k) :=
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  ((SheafOfModules.isInvertible X).ι.mapIso (canonicalSheafIsoDeterminant k X d)) ≪≫
    eqToIso (by
      change ((FiniteLocallyFreeSheaf.determinant X d).obj
        (fixedRankRelativeDifferentials k X d)).obj =
        (SheafOfModules.exteriorPower X.sheaf d).obj (X.relativeDifferentials k)
      rw [FiniteLocallyFreeSheaf.determinant_obj_obj, fixedRankRelativeDifferentials_obj,
        FiniteLocallyFreeSheaf.relativeDifferentials_obj])

/-- Identification `𝒪_{ℙ^{n+1}}(-(n+2)) ≅ ⋀^{r+d} Ω_{ℙ^{n+1}/k}` whenever `r + d = n + 1`. -/
private def projSymCanonicalIsoExteriorPower {n r d : ℕ} (hrd : r + d = n + 1) :
    projSymCanonical k n ≅
      KoszulAdjunction.exteriorPowerMod (projSymSpace k n) (r + d)
        ((projSymSpace k n).relativeDifferentials k) :=
  let _ := SmoothOfRelativeDimension.smooth (n + 1) (projSymSpace k n ↘ Spec (.of k))
  let e1 : projSymCanonical k n ≅ (canonicalSheaf k (projSymSpace k n)).obj := by
    have hdeg : (-(n + 2 : ℤ)) = -((n + 1 : ℕ) + 1 : ℤ) := by push_cast; ring
    exact eqToIso (by
      change Proj.twistingSheaf
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (n + 2) → k)) (-(n + 2 : ℤ)) =
        Proj.twistingSheaf
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (n + 2) → k))
          (-((n + 1 : ℕ) + 1 : ℤ))
      rw [hdeg]) ≪≫
      projectiveSpaceSymCanonicalIso k (n + 1)
  let e2 : (canonicalSheaf k (projSymSpace k n)).obj ≅
      KoszulAdjunction.exteriorPowerMod (projSymSpace k n) (n + 1)
        ((projSymSpace k n).relativeDifferentials k) :=
    canonicalSheafObjIsoExteriorPower k (projSymSpace k n) (n + 1)
  e1 ≪≫ e2 ≪≫ eqToIso (by rw [hrd])

/-- Post-composition by an isomorphism `A ≅ B` induces a `k`-linear equivalence on `Ext`. -/
private def extPostcompEquiv {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {A B : X.Modules} (e : A ≅ B) (E : X.Modules) (p : ℕ) :
    Abelian.Ext E A p ≃ₗ[k] Abelian.Ext E B p where
  toFun α := α.comp (Abelian.Ext.mk₀ e.hom) (add_zero p)
  invFun β := β.comp (Abelian.Ext.mk₀ e.inv) (add_zero p)
  left_inv α := by
    dsimp only
    rw [Abelian.Ext.comp_assoc _ _ _ (add_zero p) (add_zero 0) (add_zero p),
      Abelian.Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Abelian.Ext.comp_mk₀_id]
  right_inv β := by
    dsimp only
    rw [Abelian.Ext.comp_assoc _ _ _ (add_zero p) (add_zero 0) (add_zero p),
      Abelian.Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Abelian.Ext.comp_mk₀_id]
  map_add' α₁ α₂ := Abelian.Ext.add_comp _ _ _ _
  map_smul' c α := by
    simp only [RingHom.id_apply, Abelian.Ext.smul_comp]

/-- Pre-composition by an isomorphism `A ≅ B` induces a `k`-linear equivalence on `Ext`. -/
private def extPrecompEquiv {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {A B : X.Modules} (e : A ≅ B) (N : X.Modules) (p : ℕ) :
    Abelian.Ext B N p ≃ₗ[k] Abelian.Ext A N p where
  toFun α := (Abelian.Ext.mk₀ e.hom).comp α (zero_add p)
  invFun β := (Abelian.Ext.mk₀ e.inv).comp β (zero_add p)
  left_inv α := by
    dsimp only
    rw [← Abelian.Ext.comp_assoc _ _ _ (add_zero 0) (zero_add p) (zero_add p),
      Abelian.Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Abelian.Ext.mk₀_id_comp]
  right_inv β := by
    dsimp only
    rw [← Abelian.Ext.comp_assoc _ _ _ (add_zero 0) (zero_add p) (zero_add p),
      Abelian.Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Abelian.Ext.mk₀_id_comp]
  map_add' α₁ α₂ := Abelian.Ext.comp_add _ _ _ _
  map_smul' c α := by
    simp only [RingHom.id_apply, Abelian.Ext.comp_smul]

/-- An injective resolution of `M` provides the exactness and injectivity data required by
`KoszulAdjunction` and `ClosedAdjunction`. -/
private lemma injectiveResolution_shortExact {C : Type*} [Category C] [Abelian C]
    {M : C} (res : InjectiveResolution M) :
    (ShortComplex.mk (res.ι.f 0) (res.cocomplex.d 0 1) res.ι_f_zero_comp_complex_d).Exact :=
  ShortComplex.exact_of_f_is_kernel _ res.isLimitKernelFork

end CanonicalAndExt

/-! ### 3. Vanishing Above Dimension `d` and Coherent Serre Duality -/

section CoherentSerreDuality

variable (k : Type u) [Field k]

/-- **Grothendieck–Serre vanishing above the dimension**: for any coherent sheaf `M` on a smooth
projective `k`-scheme `X` of relative dimension `d`, `H^q(X, M) = 0` for all `q > d`. -/
theorem subsingleton_cohomology_of_gt {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [X.IsProjectiveOver k] (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of k))]
    (M : X.Modules) [M.IsCoherent] (q : ℕ) (hq : d < q) :
    Subsingleton (Cohomology M q) := by
  obtain ⟨n, i, hdn, hi, hio⟩ := exists_closedImmersion_projSymSpace k (X := X) d
  have _ : IsLocallyNoetherian (projSymSpace k n) := inferInstance
  let ePush := Scheme.Hom.cohomologyPushforwardBaseLinearEquiv i k M q
  suffices hsub : Subsingleton (Cohomology ((Scheme.Modules.pushforward i).obj M) q) by
    exact ePush.symm.toEquiv.subsingleton
  by_cases hqn : q ≤ n + 1
  · let r := n + 1 - d
    have hrd : r + d = n + 1 := by omega
    have _ : SmoothOfRelativeDimension (r + d) (projSymSpace k n ↘ Spec (.of k)) := by
      rw [hrd]; exact instSmoothOfRelativeDimensionProjSym k (n + 1)
    let ωP := KoszulAdjunction.exteriorPowerMod (projSymSpace k n) (r + d)
      ((projSymSpace k n).relativeDifferentials k)
    let res : InjectiveResolution ωP := InjectiveResolution.of ωP
    let ι : ωP ⟶ res.cocomplex.X 0 := res.ι.f 0
    have _ : Mono ι := mono_of_isLimit_fork res.isLimitKernelFork
    have hKEx : ∀ j, j ≠ r →
        (((upperSharp i).mapHomologicalComplex _).obj res.cocomplex).ExactAt j :=
      KoszulAdjunction.koszulAdjunction_exactAt k i r d res.cocomplex ι
        res.ι_f_zero_comp_complex_d (injectiveResolution_shortExact res)
        res.cocomplex_exactAt_succ res.injective
    let p := n + 1 - q
    have hpr : p < r := by omega
    have hpn : p ≤ n + 1 := by omega
    have hqeq : n + 1 - p = q := by omega
    obtain ⟨eDual⟩ := nonempty_cohomology_linearEquiv_dual_ext_canonical k n
      ((Scheme.Modules.pushforward i).obj M) p hpn
    have hExtZero : Subsingleton
        (Abelian.Ext ((Scheme.Modules.pushforward i).obj M) ωP p) :=
      subsingleton_ext_pushforward_of_lt i res.cocomplex ι
        res.ι_f_zero_comp_complex_d (injectiveResolution_shortExact res)
        res.cocomplex_exactAt_succ res.injective r hKEx M p hpr
    have hExtCanZero : Subsingleton
        (Abelian.Ext ((Scheme.Modules.pushforward i).obj M) (projSymCanonical k n) p) :=
      (extPostcompEquiv k (projSymCanonicalIsoExteriorPower k hrd)
        ((Scheme.Modules.pushforward i).obj M) p).toEquiv.subsingleton
    have hDualZero : Subsingleton
        (Module.Dual k (Abelian.Ext ((Scheme.Modules.pushforward i).obj M)
          (projSymCanonical k n) p)) := inferInstance
    rw [← hqeq]
    exact eDual.toEquiv.subsingleton
  · exact (Pi.basisFun k (Fin (n + 2))).subsingleton_cohomology_proj_of_card_le
      ((Scheme.Modules.pushforward i).obj M) q (by simp; omega)

/-- The cohomology of a coherent sheaf on a smooth projective `k`-scheme of dimension `d` has
`finrank = 0` in all degrees `q > d`. -/
theorem finrank_cohomology_eq_zero_of_gt {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [X.IsProjectiveOver k] (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of k))]
    (M : X.Modules) [M.IsCoherent] (q : ℕ) (hq : d < q) :
    Module.finrank k (Cohomology M q) = 0 := by
  have _ := subsingleton_cohomology_of_gt k d M q hq
  exact Module.finrank_zero_of_subsingleton

/-- **Coherent Serre Duality (under standard Lean axioms)**: for any smooth projective `k`-scheme
`X` of relative
dimension `d`, any coherent `𝒪_X`-module `M`, and any `q ≤ d`,
`H^q(X, M) ≃ₗ[k] Dual k (Ext^{d - q}(M, ω_{X/k}))`. -/
theorem nonempty_serre_duality_coherent {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [X.IsProjectiveOver k] (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of k))]
    (M : X.Modules) [M.IsCoherent] (q : ℕ) (hq : q ≤ d) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    Nonempty (Cohomology M q ≃ₗ[k]
      Module.Dual k (Abelian.Ext M (canonicalSheaf k X).obj (d - q))) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  obtain ⟨n, i, hdn, hi, hio⟩ := exists_closedImmersion_projSymSpace k (X := X) d
  have _ : IsLocallyNoetherian (projSymSpace k n) := inferInstance
  let r := n + 1 - d
  have hrd : r + d = n + 1 := by omega
  have _ : SmoothOfRelativeDimension (r + d) (projSymSpace k n ↘ Spec (.of k)) := by
    rw [hrd]; exact instSmoothOfRelativeDimensionProjSym k (n + 1)
  let ωP := KoszulAdjunction.exteriorPowerMod (projSymSpace k n) (r + d)
    ((projSymSpace k n).relativeDifferentials k)
  let ωX := KoszulAdjunction.exteriorPowerMod X d (X.relativeDifferentials k)
  let res : InjectiveResolution ωP := InjectiveResolution.of ωP
  let ι : ωP ⟶ res.cocomplex.X 0 := res.ι.f 0
  have _ : Mono ι := mono_of_isLimit_fork res.isLimitKernelFork
  have hKEx : ∀ j, j ≠ r →
      (((upperSharp i).mapHomologicalComplex _).obj res.cocomplex).ExactAt j :=
    KoszulAdjunction.koszulAdjunction_exactAt k i r d res.cocomplex ι
      res.ι_f_zero_comp_complex_d (injectiveResolution_shortExact res)
      res.cocomplex_exactAt_succ res.injective
  let eAdj : ωX ≅ (((upperSharp i).mapHomologicalComplex _).obj res.cocomplex).homology r :=
    KoszulAdjunction.koszulAdjunctionIso k i r d res.cocomplex ι
      res.ι_f_zero_comp_complex_d (injectiveResolution_shortExact res)
      res.cocomplex_exactAt_succ res.injective
  let p := d - q
  have hrpn : r + p ≤ n + 1 := by omega
  have hqeq : n + 1 - (r + p) = q := by omega
  obtain ⟨eProj⟩ := nonempty_cohomology_linearEquiv_dual_ext_canonical k n
    ((Scheme.Modules.pushforward i).obj M) (r + p) hrpn
  let eExt1 : Abelian.Ext ((Scheme.Modules.pushforward i).obj M) (projSymCanonical k n)
        (r + p) ≃ₗ[k]
      Abelian.Ext ((Scheme.Modules.pushforward i).obj M) ωP (r + p) :=
    extPostcompEquiv k (projSymCanonicalIsoExteriorPower k hrd)
      ((Scheme.Modules.pushforward i).obj M) (r + p)
  let eExt2 : Abelian.Ext ((Scheme.Modules.pushforward i).obj M) ωP (r + p) ≃ₗ[k]
      Abelian.Ext M ωX p :=
    extShiftLinearEquivOfClosedImmersion k i res.cocomplex ι
      res.ι_f_zero_comp_complex_d (injectiveResolution_shortExact res)
      res.cocomplex_exactAt_succ res.injective r hKEx eAdj M p
  let eExt3 : Abelian.Ext M ωX p ≃ₗ[k] Abelian.Ext M (canonicalSheaf k X).obj p :=
    extPostcompEquiv k (canonicalSheafObjIsoExteriorPower k X d).symm M p
  let eExt : Abelian.Ext ((Scheme.Modules.pushforward i).obj M) (projSymCanonical k n) (r + p) ≃ₗ[k]
      Abelian.Ext M (canonicalSheaf k X).obj p :=
    (eExt1.trans eExt2).trans eExt3
  let eProj' : Cohomology ((Scheme.Modules.pushforward i).obj M) q ≃ₗ[k]
      Module.Dual k (Abelian.Ext ((Scheme.Modules.pushforward i).obj M)
        (projSymCanonical k n) (r + p)) :=
    hqeq ▸ eProj
  exact ⟨((Scheme.Hom.cohomologyPushforwardBaseLinearEquiv i k M q).symm.trans eProj').trans
    eExt.symm.dualMap⟩

end CoherentSerreDuality

/-! ### 4. Locally Free and Invertible Serre Duality -/

section LocallyFreeSerreDuality

variable (k : Type u) [Field k]

/-- Whiskering multiplication by a global function on the left agrees with multiplication on the
tensor product sheaf. -/
private lemma whiskerLeft_globalSectionsSmul {X : Scheme.{u}} (D N : X.Modules) (r : Γ(X, ⊤)) :
    D ◁ N.globalSectionsSmul r = (D ⊗ N).globalSectionsSmul r := by
  apply ((ihom.adjunction D).homEquiv N (D ⊗ N)).injective
  have hL : (ihom.adjunction D).homEquiv N (D ⊗ N) (D ◁ N.globalSectionsSmul r) =
      N.globalSectionsSmul r ≫ (ihom.adjunction D).homEquiv N (D ⊗ N) (𝟙 (D ⊗ N)) := by
    have h := (ihom.adjunction D).homEquiv_naturality_left (N.globalSectionsSmul r) (𝟙 (D ⊗ N))
    change (ihom.adjunction D).homEquiv N (D ⊗ N)
      (D ◁ N.globalSectionsSmul r ≫ 𝟙 (D ⊗ N)) = _ at h
    rwa [Category.comp_id] at h
  have hR : (ihom.adjunction D).homEquiv N (D ⊗ N) ((D ⊗ N).globalSectionsSmul r) =
      (ihom.adjunction D).homEquiv N (D ⊗ N) (𝟙 (D ⊗ N)) ≫
        (ihom D).map ((D ⊗ N).globalSectionsSmul r) := by
    have h := (ihom.adjunction D).homEquiv_naturality_right
      (𝟙 (D ⊗ N)) ((D ⊗ N).globalSectionsSmul r)
    rw [show (𝟙 (D ⊗ N) : (tensorLeft D).obj N ⟶ D ⊗ N) ≫ (D ⊗ N).globalSectionsSmul r =
        (D ⊗ N).globalSectionsSmul r from Category.id_comp _] at h
    exact h
  rw [hL, hR, Scheme.Modules.ihom_map_globalSectionsSmul,
    Scheme.Modules.globalSectionsSmul_naturality]

/-- Left tensoring `tensorLeft D` is `k`-linear on `X.Modules`. -/
private lemma tensorLeftLinear {X : Scheme.{u}} [X.Over (Spec (.of k))] (D : X.Modules) :
    Functor.Linear k (tensorLeft D) where
  map_smul {M N} f c := by
    rw [modulesLinear_smul_eq, modulesLinear_smul_eq]
    change D ◁ (f ≫ N.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections k X c)) =
      (D ◁ f) ≫ (D ⊗ N).globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections k X c)
    rw [MonoidalCategory.whiskerLeft_comp, whiskerLeft_globalSectionsSmul]

/-- For a finite locally free `𝒪_X`-module `E`, `Ext^p(E, N) ≃ₗ[k] H^p(X, E^∨ ⊗ N)`. -/
def extLocallyFreeLinearEquivCohomology {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (E : X.Modules) [E.IsLocallyFree] [E.IsFiniteType]
    (N : X.Modules) (p : ℕ) :
    Abelian.Ext E N p ≃ₗ[k] Cohomology (E.dual ⊗ N) p := by
  let D : X.Modules := (ihom E).obj (𝟙_ X.Modules)
  let hPair : ExactPairing D E := TauCeti.exactPairingOfIsIsoDualTensorIhom (Y := E)
  let hPairSwap : ExactPairing E D := @BraidedCategory.exactPairing_swap X.Modules _ _ _ D E hPair
  let adj : tensorLeft E ⊣ tensorLeft D := @tensorLeftAdjunction X.Modules _ _ D E hPair
  let adjSwap : tensorLeft D ⊣ tensorLeft E := @tensorLeftAdjunction X.Modules _ _ E D hPairSwap
  have _ : PreservesLimits (tensorLeft E) := adjSwap.rightAdjoint_preservesLimits
  have _ : PreservesColimits (tensorLeft E) := adj.leftAdjoint_preservesColimits
  have _ : PreservesLimits (tensorLeft D) := adj.rightAdjoint_preservesLimits
  have _ : PreservesColimits (tensorLeft D) := adjSwap.leftAdjoint_preservesColimits
  have _ : (tensorLeft E).Additive := Functor.additive_of_preserves_binary_products _
  have _ : (tensorLeft D).Additive := Functor.additive_of_preserves_binary_products _
  have _ : Functor.Linear k (tensorLeft D) := tensorLeftLinear k D
  let e1 : Abelian.Ext E N p ≃ₗ[k] Abelian.Ext (E ⊗ 𝟙_ X.Modules) N p :=
    extPrecompEquiv k (ρ_ E) N p
  let e2 : Abelian.Ext ((tensorLeft E).obj (𝟙_ X.Modules)) N p ≃ₗ[k]
      Abelian.Ext (𝟙_ X.Modules) ((tensorLeft D).obj N) p :=
    adj.extLinearEquiv k (X := 𝟙_ X.Modules) (Y := N) (n := p)
  let e3 : Abelian.Ext (𝟙_ X.Modules) (D ⊗ N) p ≃ₗ[k] Cohomology (D ⊗ N) p :=
    (cohomologyIsoExt k X p (D ⊗ N)).symm
  exact (e1.trans e2).trans e3

/-- **Locally free Serre Duality (under standard Lean axioms)**: for a finite locally free sheaf
`E` on a smooth
projective `k`-scheme `X` of relative dimension `d` and `q ≤ d`,
`H^q(X, E) ≃ₗ[k] Dual k (H^{d - q}(X, E^∨ ⊗ ω_{X/k}))`. -/
theorem nonempty_serre_duality_locallyFree {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [X.IsProjectiveOver k] (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of k))]
    (E : X.Modules) [E.IsLocallyFree] [E.IsFiniteType] [E.IsQuasicoherent]
    (q : ℕ) (hq : q ≤ d) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    Nonempty (Cohomology E q ≃ₗ[k]
      Module.Dual k (Cohomology (E.dual ⊗ (canonicalSheaf k X).obj) (d - q))) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  have _ : IsLocallyNoetherian X :=
    LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have _ : E.IsCoherent :=
    (Scheme.Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType E).mpr
      ⟨inferInstance, inferInstance⟩
  obtain ⟨eCoh⟩ := nonempty_serre_duality_coherent k d E q hq
  let eExt := extLocallyFreeLinearEquivCohomology k E (canonicalSheaf k X).obj (d - q)
  exact ⟨eCoh.trans eExt.symm.dualMap⟩

private lemma isQuasicoherent_invertibleObj {X : Scheme.{u}} (L : InvertibleSheaf X) :
    L.obj.IsQuasicoherent :=
  let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  inferInstance

private lemma isLocallyFree_invertibleObj {X : Scheme.{u}} (L : InvertibleSheaf X) :
    L.obj.IsLocallyFree :=
  let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  let M : _root_.SheafOfModules X.ringCatSheaf := L.obj
  inferInstanceAs M.IsLocallyFree

private lemma isFiniteType_invertibleObj {X : Scheme.{u}} (L : InvertibleSheaf X) :
    L.obj.IsFiniteType :=
  let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  let M : _root_.SheafOfModules X.ringCatSheaf := L.obj
  inferInstanceAs M.IsFiniteType

private lemma isFinitePresentation_invertibleObj {X : Scheme.{u}} (L : InvertibleSheaf X) :
    L.obj.IsFinitePresentation :=
  ((InvertibleSheaf.toFiniteLocallyFree X).obj L).property.2

/-- **Serre Duality for Invertible Sheaves (under standard Lean axioms)**: for an invertible sheaf
`L` on a smooth
projective `k`-scheme `X` of relative dimension `d` and `q ≤ d`,
`H^q(X, L) ≃ₗ[k] Dual k (H^{d - q}(X, L^∨ ⊗ ω_{X/k}))`. -/
theorem nonempty_serre_duality_invertible {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [X.IsProjectiveOver k] (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of k))]
    (L : InvertibleSheaf X) (q : ℕ) (hq : q ≤ d) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    Nonempty (Cohomology L.obj q ≃ₗ[k]
      Module.Dual k (Cohomology (L.dual.obj ⊗ (canonicalSheaf k X).obj) (d - q))) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  have _ : L.obj.IsLocallyFree := isLocallyFree_invertibleObj L
  have _ : L.obj.IsFiniteType := isFiniteType_invertibleObj L
  have _ : L.obj.IsQuasicoherent := isQuasicoherent_invertibleObj L
  rw [InvertibleSheaf.dual_obj]
  exact nonempty_serre_duality_locallyFree k d L.obj q hq

/-- **Numerical Serre Duality (under standard Lean axioms)**: for an invertible sheaf `L` on a
smooth projective
`k`-scheme `X` of relative dimension `d` and `q ≤ d`,
`h^q(X, L) = h^{d - q}(X, L^∨ ⊗ ω_{X/k})`. -/
theorem finrank_cohomology_serre_duality {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [X.IsProjectiveOver k] (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of k))]
    (L : InvertibleSheaf X) (q : ℕ) (hq : q ≤ d) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    Module.finrank k (Cohomology L.obj q) =
      Module.finrank k (Cohomology (L.dual.obj ⊗ (canonicalSheaf k X).obj) (d - q)) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  have _ : IsLocallyNoetherian X :=
    LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have _ : L.dual.obj.IsQuasicoherent := isQuasicoherent_invertibleObj L.dual
  have _ : L.dual.obj.IsFiniteType := isFiniteType_invertibleObj L.dual
  have _ : L.dual.obj.IsCoherent :=
    (Scheme.Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType _).mpr
      ⟨inferInstance, inferInstance⟩
  have _ : (canonicalSheaf k X).obj.IsFinitePresentation :=
    isFinitePresentation_invertibleObj (canonicalSheaf k X)
  have _ : (L.dual.obj ⊗ (canonicalSheaf k X).obj).IsCoherent :=
    Scheme.Modules.isCoherent_tensorObj_of_left L.dual.obj (canonicalSheaf k X).obj
  have _ : FiniteDimensional k (Cohomology (L.dual.obj ⊗ (canonicalSheaf k X).obj) (d - q)) :=
    serre_finiteness_of_isProjective k _ (d - q)
  obtain ⟨e⟩ := nonempty_serre_duality_invertible k d L q hq
  exact e.finrank_eq.trans Subspace.dual_finrank_eq

/-- **Numerical Serre Duality for `InvertibleSheaf.tensorProduct`**:
`h^q(X, L) = h^{d - q}(X, (L^∨ ⊗ ω_{X/k}).obj)`. -/
theorem finrank_cohomology_serre_duality_tensorProduct {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [X.IsProjectiveOver k] (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of k))]
    (L : InvertibleSheaf X) (q : ℕ) (hq : q ≤ d) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    Module.finrank k (Cohomology L.obj q) =
      Module.finrank k (Cohomology (L.dual.tensorProduct (canonicalSheaf k X)).obj (d - q)) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  rw [finrank_cohomology_serre_duality k d L q hq]
  let eCoh : Cohomology (L.dual.tensorProduct (canonicalSheaf k X)).obj (d - q) ≃ₗ[k]
      Cohomology (L.dual.obj ⊗ (canonicalSheaf k X).obj) (d - q) :=
    ((cohomologyIsoExt k X (d - q) _).trans
      (extPostcompEquiv k (InvertibleSheaf.tensorProductObjIso L.dual (canonicalSheaf k X))
        (𝟙_ X.Modules) (d - q))).trans (cohomologyIsoExt k X (d - q) _).symm
  exact eCoh.symm.finrank_eq

end LocallyFreeSerreDuality

end AlgebraicGeometry

end
