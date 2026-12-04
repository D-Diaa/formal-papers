module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CoverNerveEquiv
public import PaperLib.AlgebraicTopology.Duality.HurewiczWhitehead
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.AlgebraicTopology.Singular.Reduced

import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.ShortComplex.QuasiIso
import Mathlib.Algebra.Homology.TotalComplexSymmetry
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.HomotopyGroup
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex
import TauCeti.AlgebraicTopology.Singular.Cech.OrderedQuasiIso
import TauCeti.AlgebraicTopology.Singular.Circle
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.Topology.Circle.Punctured
import TauCeti.Topology.Homotopy.Contractible

/-!
# `k`-Connected and `k`-Acyclic Homological Nerve Theorems

This module develops the homological nerve theorems for open covers of topological spaces,
building on the open-cover nerve (`CoverNerveEquiv`), canonical `k`-connected spaces
(`TopologicalSpace.IsNConnected` from `HurewiczWhitehead`), and the ordered Čech–singular double
complex (`TauCeti`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `openCoverNerveHomologyIsoOfKAcyclic`: homology isomorphism `H_n(|N(U)|; R) ≅ H_n(X; R)` for
  `n ≤ k` when every nonempty finite intersection is `k`-acyclic in reduced singular homology.
- `openCoverNerveHomologyIsoOfKConnected`: `k`-connected open-cover homological nerve theorem.
- `openCoverNerveHomologyIsoOfGoodCover`: good-cover homological nerve isomorphism in all degrees.
- `realTwoRaysCover`, `circleTwoArcsCover`: positive and negative open-cover witnesses.

## Main results

- `isNConnected_of_contractibleSpace`, `isZero_reducedSingularHomology_of_isNConnected`: Hurewicz
  vanishing in reduced singular homology for `k`-connected spaces in degrees `q ≤ k`.
- `realTwoRaysCoverHomologyIso`, `not_iso_singularHomology_one_circleTwoArcsCover`: positive
  non-vacuity witness on `ℝ` and negative sharpness witness on `Circle`.

## References

- A. Björner (1984), *Posets, regular CW complexes and Bruhat order*, European J. Combin. **5**,
  7–16, `doi:10.1016/s0195-6698(84)80012-8`.
- R. Bott and L. W. Tu (1982), *Differential Forms in Algebraic Topology*, Springer-Verlag, New
  York, `doi:10.1007/978-1-4757-3951-0`.
- A. Hatcher (2002), *Algebraic Topology*, Cambridge University Press, ISBN `0-521-79540-0`.
- D. N. Kozlov (2008), *Combinatorial Algebraic Topology*, Springer-Verlag, Berlin,
  `doi:10.1007/978-3-540-71962-5`.
-/

public section

noncomputable section

open CategoryTheory ContinuousMap TopologicalSpace AlgebraicTopology
open TauCeti.AbstractSimplicialComplex AbstractSimplicialComplex
open PaperLib.AlgebraicTopology.CoverNerve
open scoped Topology

namespace PaperLib.AlgebraicTopology.HomologicalNerve

universe u

/-! ### 1. Hurewicz Vanishing in Reduced Singular Homology -/

section KConnected

/-- Every contractible space is `k`-connected (`TopologicalSpace.IsNConnected`) for every
`k : ℕ`. -/
theorem isNConnected_of_contractibleSpace (k : ℕ) (Y : Type u) [TopologicalSpace Y]
    [ContractibleSpace Y] : TopologicalSpace.IsNConnected k Y :=
  TopologicalSpace.isNConnected_iff.mpr
    ⟨inferInstance, fun _ _ _ ↦ HomotopyGroup.subsingleton_of_contractibleSpace⟩

/-- **Hurewicz vanishing**: if `Y` is `k`-connected (`TopologicalSpace.IsNConnected k Y`), then its
reduced singular homology vanishes in all degrees `q ≤ k` over any coefficient ring `R`. -/
theorem isZero_reducedSingularHomology_of_isNConnected {k : ℕ} {Y : Type u} [TopologicalSpace Y]
    (R : Type u) [Ring R] (hY : TopologicalSpace.IsNConnected k Y) {q : ℕ} (hq : q ≤ k) :
    Limits.IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) q).obj
      (TopCat.of Y)) := by
  cases q with
  | zero =>
    have : PathConnectedSpace Y := hY.pathConnectedSpace
    exact TauCeti.isZero_reducedSingularHomologyFunctor_zero _ (TopCat.of Y)
  | succ m =>
    exact (hY.isZero_singularHomology R (Nat.succ_pos m) hq).of_iso
      ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of R R) m).app _)

end KConnected

/-! ### 2. Truncated Čech–Singular Comparison and Homological Nerve Theorems -/

section DoubleComplexComparison

/-! #### Quotient Truncation Functor on Nonnegative Chain Complexes -/

private def truncX {R : Type u} [Ring R] (k : ℕ) (E : ChainComplex (ModuleCat.{u} R) ℕ)
    (q : ℕ) : ModuleCat.{u} R :=
  if q ≤ k then E.X q
  else if q = k + 1 then ModuleCat.of R (LinearMap.range (E.d (k + 1) k).hom)
  else ModuleCat.of R PUnit

private theorem truncX_le {R : Type u} [Ring R] {k q : ℕ} (E : ChainComplex (ModuleCat.{u} R) ℕ)
    (h : q ≤ k) : truncX k E q = E.X q := by simp [truncX, h]

private theorem truncX_eq_succ {R : Type u} [Ring R] {k q : ℕ}
    (E : ChainComplex (ModuleCat.{u} R) ℕ) (h : q = k + 1) :
    truncX k E q = ModuleCat.of R (LinearMap.range (E.d (k + 1) k).hom) := by
  subst h; simp [truncX]

private theorem truncX_gt {R : Type u} [Ring R] {k q : ℕ} (E : ChainComplex (ModuleCat.{u} R) ℕ)
    (h : k + 1 < q) : truncX k E q = ModuleCat.of R PUnit := by
  simp [truncX, show ¬ q ≤ k by omega, show q ≠ k + 1 by omega]

private def truncD {R : Type u} [Ring R] (k : ℕ) (E : ChainComplex (ModuleCat.{u} R) ℕ)
    (i j : ℕ) : truncX k E i ⟶ truncX k E j :=
  if _ : j + 1 = i then
    if hi : i ≤ k then eqToHom (truncX_le E hi) ≫ E.d i j ≫ eqToHom (truncX_le E (by omega)).symm
    else if hi1 : i = k + 1 then
      eqToHom (truncX_eq_succ E hi1) ≫
        ModuleCat.ofHom (LinearMap.range (E.d (k + 1) k).hom).subtype ≫
        eqToHom (show truncX k E j = E.X k by rw [show j = k by omega, truncX_le E le_rfl]).symm
    else 0
  else 0

private def truncObj {R : Type u} [Ring R] (k : ℕ) (E : ChainComplex (ModuleCat.{u} R) ℕ) :
    ChainComplex (ModuleCat.{u} R) ℕ where
  X := truncX k E
  d := truncD k E
  shape i j h := by simp [truncD, show ¬ j + 1 = i from by simpa [ComplexShape.down_Rel] using h]
  d_comp_d' i j l hij hjl := by
    simp only [ComplexShape.down_Rel] at hij hjl
    dsimp only [truncD]; simp only [hij, hjl, ↓reduceDIte]
    by_cases hi : i ≤ k
    · have hj : j ≤ k := by omega
      simp only [hi, hj, ↓reduceDIte, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, E.d_comp_d_assoc, Limits.zero_comp, Limits.comp_zero]
    · by_cases hi1 : i = k + 1
      · have hjk : j = k := by omega
        subst hjk; subst hi1
        simp only [hi, le_rfl, ↓reduceDIte, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp]
        have hsub :
            ModuleCat.ofHom (LinearMap.range (E.d (j + 1) j).hom).subtype ≫ E.d j l = 0 := by
          apply ModuleCat.hom_ext; ext ⟨_, x, rfl⟩
          exact congrArg (fun f : E.X (j + 1) ⟶ E.X l ↦ f.hom x) (E.d_comp_d (j + 1) j l)
        rw [reassoc_of% hsub, Limits.zero_comp, Limits.comp_zero]
      · simp [hi, hi1]

private def truncMapF {R : Type u} [Ring R] (k : ℕ) {E F : ChainComplex (ModuleCat.{u} R) ℕ}
    (φ : E ⟶ F) (q : ℕ) : truncX k E q ⟶ truncX k F q :=
  if hq : q ≤ k then eqToHom (truncX_le E hq) ≫ φ.f q ≫ eqToHom (truncX_le F hq).symm
  else if hq1 : q = k + 1 then
    eqToHom (truncX_eq_succ E hq1) ≫
      ModuleCat.ofHom ((φ.f k).hom.restrict (p := LinearMap.range (E.d (k + 1) k).hom)
        (q := LinearMap.range (F.d (k + 1) k).hom) fun y ⟨x, hx⟩ ↦
          ⟨(φ.f (k + 1)).hom x, by
            have hc := congrArg (fun g : E.X (k + 1) ⟶ F.X k ↦ g.hom x) (φ.comm (k + 1) k)
            simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, hx] using hc⟩) ≫
      eqToHom (truncX_eq_succ F hq1).symm
  else 0

private def truncMap {R : Type u} [Ring R] (k : ℕ) {E F : ChainComplex (ModuleCat.{u} R) ℕ}
    (φ : E ⟶ F) : truncObj k E ⟶ truncObj k F where
  f := truncMapF k φ
  comm' i j hij := by
    simp only [ComplexShape.down_Rel] at hij
    dsimp only [truncObj, truncD, truncMapF]; simp only [hij, ↓reduceDIte]
    by_cases hi : i ≤ k
    · have hj : j ≤ k := by omega
      simp only [hi, hj, ↓reduceDIte, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, φ.comm_assoc]
    · by_cases hi1 : i = k + 1
      · have hjk : j = k := by omega
        subst hjk; subst hi1
        simp only [hi, le_rfl, ↓reduceDIte, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp]
        refine congrArg (eqToHom _ ≫ ·) ?_
        rw [← Category.assoc, ← Category.assoc]
        refine congrArg (· ≫ eqToHom _) ?_
        apply ModuleCat.hom_ext; ext ⟨_, _, rfl⟩; rfl
      · simp [hi, hi1]

private def truncFunctor (R : Type u) [Ring R] (k : ℕ) :
    ChainComplex (ModuleCat.{u} R) ℕ ⥤ ChainComplex (ModuleCat.{u} R) ℕ where
  obj := truncObj k
  map := truncMap k
  map_id E := HomologicalComplex.hom_ext _ _ fun q ↦ by
    change truncMapF k (𝟙 E) q = 𝟙 (truncX k E q)
    dsimp only [truncMapF, HomologicalComplex.id_f]
    by_cases hq : q ≤ k
    · simp only [hq, ↓reduceDIte, Category.id_comp, eqToHom_trans, eqToHom_refl]
    · by_cases hq1 : q = k + 1
      · subst hq1; simp only [hq, ↓reduceDIte]
        have hId : ModuleCat.ofHom (((𝟙 (E.X k) : E.X k ⟶ E.X k).hom).restrict
            (p := LinearMap.range (E.d (k + 1) k).hom)
            (q := LinearMap.range (E.d (k + 1) k).hom) fun y ⟨x, hx⟩ ↦ ⟨x, hx⟩) = 𝟙 _ := by
          apply ModuleCat.hom_ext; ext ⟨_, _, _⟩; rfl
        rw [hId, Category.id_comp, eqToHom_trans, eqToHom_refl]
      · simp only [hq, hq1, ↓reduceDIte]
        exact (Limits.IsZero.of_iso (ModuleCat.isZero_of_subsingleton (ModuleCat.of R PUnit))
          (eqToIso (truncX_gt (k := k) E (by omega)))).eq_of_src _ _
  map_comp φ ψ := HomologicalComplex.hom_ext _ _ fun q ↦ by
    change truncMapF k (φ ≫ ψ) q = truncMapF k φ q ≫ truncMapF k ψ q
    dsimp only [truncMapF, HomologicalComplex.comp_f]
    by_cases hq : q ≤ k
    · simp only [hq, ↓reduceDIte, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
    · by_cases hq1 : q = k + 1
      · subst hq1
        simp only [hq, ↓reduceDIte, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp]
        refine congrArg (eqToHom _ ≫ ·) ?_
        rw [← Category.assoc]
        refine congrArg (· ≫ eqToHom _) ?_
        apply ModuleCat.hom_ext; ext ⟨_, _, _⟩; rfl
      · simp only [hq, hq1, ↓reduceDIte, Limits.comp_zero]

private local instance instPreservesZeroMorphismsTruncFunctor (R : Type u) [Ring R] (k : ℕ) :
    (truncFunctor R k).PreservesZeroMorphisms where
  map_zero E F := HomologicalComplex.hom_ext _ _ fun q ↦ by
    change truncMapF k (0 : E ⟶ F) q = 0
    dsimp only [truncMapF, HomologicalComplex.zero_f]
    by_cases hq : q ≤ k
    · simp only [hq, ↓reduceDIte, Limits.zero_comp, Limits.comp_zero]
    · by_cases hq1 : q = k + 1
      · subst hq1; simp only [hq, ↓reduceDIte]
        have hZ : ModuleCat.ofHom (((0 : E.X k ⟶ F.X k).hom).restrict
            (p := LinearMap.range (E.d (k + 1) k).hom)
            (q := LinearMap.range (F.d (k + 1) k).hom) fun y _ ↦ ⟨0, by simp⟩) = 0 := by
          apply ModuleCat.hom_ext; ext ⟨_, _, _⟩; rfl
        rw [hZ, Limits.zero_comp, Limits.comp_zero]
      · simp only [hq, hq1, ↓reduceDIte]

private def truncProjF {R : Type u} [Ring R] (k : ℕ) (E : ChainComplex (ModuleCat.{u} R) ℕ)
    (q : ℕ) : E.X q ⟶ truncX k E q :=
  if hq : q ≤ k then eqToHom (truncX_le E hq).symm
  else if hq1 : q = k + 1 then
    eqToHom (congrArg E.X hq1) ≫ ModuleCat.ofHom (E.d (k + 1) k).hom.rangeRestrict ≫
      eqToHom (truncX_eq_succ E hq1).symm
  else 0

private def truncProj (R : Type u) [Ring R] (k : ℕ) : 𝟭 _ ⟶ truncFunctor R k where
  app E :=
    { f := truncProjF k E
      comm' i j hij := by
        simp only [ComplexShape.down_Rel] at hij
        change truncProjF k E i ≫ truncD k E i j = E.d i j ≫ truncProjF k E j
        dsimp only [truncProjF, truncD]; simp only [hij, ↓reduceDIte]
        by_cases hi : i ≤ k
        · have hj : j ≤ k := by omega
          simp only [hi, hj, ↓reduceDIte, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        · by_cases hi1 : i = k + 1
          · have hjk : j = k := by omega
            subst hjk; subst hi1
            simp only [hi, le_rfl, ↓reduceDIte, eqToHom_refl, Category.id_comp, Category.assoc,
              eqToHom_trans_assoc]
            rw [← Category.assoc]
            refine congrArg (· ≫ eqToHom _) ?_
            apply ModuleCat.hom_ext; ext x; rfl
          · have hj : ¬ j ≤ k := by omega
            by_cases hj1 : j = k + 1
            · subst hj1
              simp only [hi, hi1, hj, ↓reduceDIte, Limits.zero_comp, eqToHom_refl,
                Category.id_comp]
              rw [← Category.assoc]
              have hZ :
                  E.d i (k + 1) ≫ ModuleCat.ofHom (E.d (k + 1) k).hom.rangeRestrict = 0 := by
                apply ModuleCat.hom_ext; ext x
                exact congrArg (fun g : E.X i ⟶ E.X k ↦ g.hom x) (E.d_comp_d i (k + 1) k)
              rw [hZ, Limits.zero_comp]
            · simp only [hi, hi1, hj, hj1, ↓reduceDIte, Limits.comp_zero] }
  naturality E F φ := HomologicalComplex.hom_ext _ _ fun q ↦ by
    change φ.f q ≫ truncProjF k F q = truncProjF k E q ≫ truncMapF k φ q
    dsimp only [truncProjF, truncMapF]
    by_cases hq : q ≤ k
    · simp only [hq, ↓reduceDIte, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · by_cases hq1 : q = k + 1
      · subst hq1
        simp only [hq, ↓reduceDIte, eqToHom_refl, Category.id_comp, Category.assoc,
          eqToHom_trans_assoc]
        rw [← Category.assoc, ← Category.assoc]
        refine congrArg (· ≫ eqToHom _) ?_
        apply ModuleCat.hom_ext; ext x
        exact congrArg (fun g : E.X (k + 1) ⟶ F.X k ↦ g.hom x) (φ.comm (k + 1) k)
      · simp only [hq, hq1, ↓reduceDIte, Limits.comp_zero]

private theorem isIso_truncProj_f {R : Type u} [Ring R] (k : ℕ)
    (E : ChainComplex (ModuleCat.{u} R) ℕ) {q : ℕ} (hq : q ≤ k) :
    IsIso (((truncProj R k).app E).f q) := by
  change IsIso (truncProjF k E q); dsimp only [truncProjF]; simp only [hq, ↓reduceDIte]
  exact inferInstance

private theorem epi_truncProj_f {R : Type u} [Ring R] (k : ℕ)
    (E : ChainComplex (ModuleCat.{u} R) ℕ) {q : ℕ} (hq : q ≤ k + 1) :
    Epi (((truncProj R k).app E).f q) := by
  by_cases hle : q ≤ k
  · have := isIso_truncProj_f k E hle; infer_instance
  · have hq1 : q = k + 1 := by omega
    subst hq1; change Epi (truncProjF k E (k + 1)); dsimp only [truncProjF]
    simp only [hle, ↓reduceDIte]
    have : Epi (ModuleCat.ofHom (E.d (k + 1) k).hom.rangeRestrict) :=
      (ModuleCat.epi_iff_surjective _).mpr (LinearMap.surjective_rangeRestrict _)
    exact epi_comp (eqToHom (congrArg E.X (rfl : k + 1 = k + 1)))
      (ModuleCat.ofHom (E.d (k + 1) k).hom.rangeRestrict ≫
        eqToHom (truncX_eq_succ E (rfl : k + 1 = k + 1)).symm)

private theorem isIso_homologyMap_of_isIso_le_epi_succ {R : Type u} [Ring R] {k : ℕ}
    {A B : ChainComplex (ModuleCat.{u} R) ℕ} (φ : A ⟶ B)
    (hiso : ∀ m ≤ k, IsIso (φ.f m)) (hepi : Epi (φ.f (k + 1))) {n : ℕ} (hn : n ≤ k) :
    IsIso (HomologicalComplex.homologyMap φ n) := by
  let S := (HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} R) (ComplexShape.down ℕ)
    (n + 1) n (n - 1)).map φ
  have h1 : Epi S.τ₁ := by
    change Epi (φ.f (n + 1))
    by_cases hlt : n + 1 ≤ k
    · have := hiso (n + 1) hlt; exact inferInstance
    · rw [show n + 1 = k + 1 by omega]; exact hepi
  have h2 : IsIso S.τ₂ := hiso n hn
  have h3 : Mono S.τ₃ := by
    change Mono (φ.f (n - 1)); have := hiso (n - 1) (by omega); exact inferInstance
  have hqi : ShortComplex.QuasiIso S := @ShortComplex.quasiIso_of_epi_of_isIso_of_mono _ _ _ _ _ _ _
    S h1 h2 h3
  have hprev : (ComplexShape.down ℕ).prev n = n + 1 := by simp
  have hnext : (ComplexShape.down ℕ).next n = n - 1 := by cases n <;> simp
  have hsq :=
    HomologicalComplex.homologyMap_comp_homologyIsoSc'_hom φ (n + 1) n (n - 1) hprev hnext
  have : IsIso (HomologicalComplex.homologyMap φ n ≫
      (B.homologyIsoSc' (n + 1) n (n - 1) hprev hnext).hom) := by rw [hsq]; exact inferInstance
  exact IsIso.of_isIso_comp_right _ (B.homologyIsoSc' (n + 1) n (n - 1) hprev hnext).hom

private theorem isZero_homology_truncObj_gt {R : Type u} [Ring R] (k : ℕ)
    (E : ChainComplex (ModuleCat.{u} R) ℕ) {q : ℕ} (hq : k < q) :
    Limits.IsZero (((truncFunctor R k).obj E).homology q) := by
  by_cases hq1 : q = k + 1
  · subst hq1
    have hprev : (ComplexShape.down ℕ).prev (k + 1) = k + 2 := by simp
    have hnext : (ComplexShape.down ℕ).next (k + 1) = k := by simp
    let sc := ((truncFunctor R k).obj E).sc' (k + 2) (k + 1) k
    have hmono : Mono sc.g := by
      change Mono (truncD k E (k + 1) k); dsimp only [truncD]
      simp only [show ¬ k + 1 ≤ k by omega, ↓reduceDIte]
      have : Mono (ModuleCat.ofHom (LinearMap.range (E.d (k + 1) k).hom).subtype) :=
        (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
      exact mono_comp (eqToHom (truncX_eq_succ E (rfl : k + 1 = k + 1)))
        (ModuleCat.ofHom (LinearMap.range (E.d (k + 1) k).hom).subtype ≫
          eqToHom (truncX_le E le_rfl).symm)
    have hzero : Limits.IsZero sc.cycles := by
      rw [Limits.IsZero.iff_id_eq_zero]
      have h2 : sc.iCycles = 0 := (cancel_mono sc.g).mp (by simp)
      exact (cancel_mono sc.iCycles).mp (by simp [h2])
    have hsc0 : Limits.IsZero sc.homology := by
      rw [Limits.IsZero.iff_id_eq_zero]; exact (cancel_epi sc.homologyπ).mp (hzero.eq_of_src _ _)
    exact hsc0.of_iso (((truncFunctor R k).obj E).homologyIsoSc' (k + 2) (k + 1) k hprev hnext)
  · have hX : Limits.IsZero (((truncFunctor R k).obj E).X q) :=
      Limits.IsZero.of_iso (ModuleCat.isZero_of_subsingleton (ModuleCat.of R PUnit))
        (eqToIso (truncX_gt E (by omega)))
    exact (((truncFunctor R k).obj E).sc q).isZero_homology_of_isZero_X₂ hX

private theorem isIso_homologyMap_total_truncProj {R : Type u} [Ring R] (k : ℕ)
    (K : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    {n : ℕ} (hn : n ≤ k) :
    IsIso (HomologicalComplex.homologyMap
      (HomologicalComplex₂.total.map
        ((NatTrans.mapHomologicalComplex (truncProj R k) (ComplexShape.down ℕ)).app K)
        (ComplexShape.down ℕ)) n) := by
  let M : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
    ((truncFunctor R k).mapHomologicalComplex (ComplexShape.down ℕ)).obj K
  let π : K ⟶ M := (NatTrans.mapHomologicalComplex (truncProj R k) (ComplexShape.down ℕ)).app K
  refine isIso_homologyMap_of_isIso_le_epi_succ (HomologicalComplex₂.total.map π _)
    (fun m hm ↦ ?_) ?_ hn
  · let inv : (M.total (ComplexShape.down ℕ)).X m ⟶ (K.total (ComplexShape.down ℕ)).X m :=
      M.totalDesc fun p q hpq ↦
        have : IsIso (((truncProj R k).app (K.X p)).f q) :=
          isIso_truncProj_f k (K.X p) (by change p + q = m at hpq; omega)
        CategoryTheory.inv (((truncProj R k).app (K.X p)).f q) ≫
          K.ιTotal (ComplexShape.down ℕ) p q m hpq
    refine ⟨⟨inv, ?_, ?_⟩⟩
    · refine HomologicalComplex₂.total.hom_ext (ComplexShape.down ℕ) fun p q hpq ↦ ?_
      have : IsIso (((truncProj R k).app (K.X p)).f q) :=
        isIso_truncProj_f k (K.X p) (by change p + q = m at hpq; omega)
      rw [← Category.assoc, HomologicalComplex₂.ιTotal_map, Category.assoc,
        HomologicalComplex₂.ι_totalDesc]
      change (((truncProj R k).app (K.X p)).f q ≫
        CategoryTheory.inv (((truncProj R k).app (K.X p)).f q) ≫ _) = _
      rw [IsIso.hom_inv_id_assoc, Category.comp_id]
    · refine HomologicalComplex₂.total.hom_ext (ComplexShape.down ℕ) fun p q hpq ↦ ?_
      have : IsIso (((truncProj R k).app (K.X p)).f q) :=
        isIso_truncProj_f k (K.X p) (by change p + q = m at hpq; omega)
      rw [← Category.assoc, HomologicalComplex₂.ι_totalDesc, Category.assoc,
        HomologicalComplex₂.ιTotal_map]
      change (CategoryTheory.inv (((truncProj R k).app (K.X p)).f q) ≫
        ((truncProj R k).app (K.X p)).f q ≫ _) = _
      rw [IsIso.inv_hom_id_assoc, Category.comp_id]
  · refine ⟨fun {Z} f g hfg ↦
      HomologicalComplex₂.total.hom_ext (ComplexShape.down ℕ) fun p q hpq ↦ ?_⟩
    have : Epi (((truncProj R k).app (K.X p)).f q) :=
      epi_truncProj_f k (K.X p) (by change p + q = k + 1 at hpq; omega)
    have h1 := congrArg (fun t ↦ K.ιTotal (ComplexShape.down ℕ) p q (k + 1) hpq ≫ t) hfg
    rw [← Category.assoc, ← Category.assoc, HomologicalComplex₂.ιTotal_map K M π,
      Category.assoc, Category.assoc] at h1
    change (((truncProj R k).app (K.X p)).f q ≫ _) =
      (((truncProj R k).app (K.X p)).f q ≫ _) at h1
    exact (cancel_epi (((truncProj R k).app (K.X p)).f q)).mp h1

/-! #### Columnwise Quasi-Isomorphism to the Ordered Nerve Chain Complex -/

private theorem singularHomology₀ε_comp_section_of_isZero {R : Type u} [Ring R]
    {Y : TopCat.{u}} (y₀ : Y)
    (h0 : Limits.IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) 0).obj Y)) :
    Y.singularHomology₀ε (ModuleCat.of R R) ≫
      TauCeti.singularHomology₀Section (ModuleCat.of R R) y₀ = 𝟙 _ := by
  let e := TauCeti.singularHomology₀SplitIso (X := Y) (ModuleCat.of R R) y₀
  have hId : Limits.biprod.snd ≫ Limits.biprod.inr =
      𝟙 ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) 0).obj Y ⊞
        ModuleCat.of R R) := by
    apply Limits.biprod.hom_ext'
    · exact h0.eq_of_src _ _
    · simp
  calc Y.singularHomology₀ε (ModuleCat.of R R) ≫
        TauCeti.singularHomology₀Section (ModuleCat.of R R) y₀
      = (e.hom ≫ Limits.biprod.snd) ≫ (Limits.biprod.inr ≫ e.inv) := by
          rw [TauCeti.singularHomology₀SplitIso_hom_snd, TauCeti.inr_singularHomology₀SplitIso_inv]
    _ = e.hom ≫ (Limits.biprod.snd ≫ Limits.biprod.inr) ≫ e.inv := by simp only [Category.assoc]
    _ = 𝟙 _ := by rw [hId, Category.id_comp, e.hom_inv_id]

private def openTopPt {X : Type u} [TopologicalSpace X] {V : Opens X}
    (h : (V : Set X).Nonempty) : (Opens.toTopCat (TopCat.of X)).obj V :=
  ⟨h.some, h.some_mem⟩

private theorem card_filter_lt_vertexEmbedding {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {p : ℕ} (c : AbstractSimplicialComplex.RealizationCell K p)
    (j : Fin (p + 1)) :
    {u ∈ c.1.1 | u < c.vertexEmbedding j}.card = j.1 := by
  have hEq : {u ∈ c.1.1 | u < c.vertexEmbedding j} = (Finset.Iio j).image c.vertexEmbedding := by
    ext u; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iio]
    constructor
    · rintro ⟨hu, hlt⟩
      rw [← c.image_vertexEmbedding, Finset.mem_image] at hu
      obtain ⟨l, _, rfl⟩ := hu; exact ⟨l, c.strictMono_vertexEmbedding.lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨l, hl, rfl⟩; exact ⟨c.vertexEmbedding_mem l, c.strictMono_vertexEmbedding hl⟩
  rw [hEq, Finset.card_image_of_injective _ c.vertexEmbedding.injective, Fin.card_Iio]

private def cechNerveHomologyIso {ι : Type u} [LinearOrder ι] {X : Type u} [TopologicalSpace X]
    (R : Type u) [Ring R] (U : ι → Opens X) (hU : ∀ i, (U i : Set X).Nonempty)
    (hcov : ⋃ i, (U i : Set X) = Set.univ) (k : ℕ)
    (hacyc : ∀ s ∈ openCoverNerve U hU, ∀ q ≤ k,
      Limits.IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) q).obj
        (TopCat.of ↥(s.inf U))))
    {n : ℕ} (hn : n ≤ k) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
      (TopCat.of (Realization (openCoverNerve U hU))) ≅
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
      (TopCat.of X) := by
  classical
  let K := openCoverNerve U hU
  let RMod := ModuleCat.of R R
  let C := TauCeti.cechDoubleComplex (X := TopCat.of X) U RMod
  let M : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
    ((truncFunctor R k).mapHomologicalComplex (ComplexShape.down ℕ)).obj C
  let E := TauCeti.orderedSimplicialChainComplex K R
  let eps (Y : TopCat.{u}) :
      (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} R)).obj RMod).obj Y).homology
        0 ⟶ RMod :=
    Y.singularHomology₀ε RMod
  let mkCell {p : ℕ} (s : {s : Finset ι // s.card = p + 1})
      (hs : ((s.1.inf U : Opens X) : Set X).Nonempty) :
      AbstractSimplicialComplex.RealizationCell K p :=
    ⟨⟨s.1, (mem_openCoverNerve_iff U hU).mpr ⟨Finset.card_pos.mp (by omega), hs⟩⟩, s.2⟩
  let singleCell {p : ℕ} (c : AbstractSimplicialComplex.RealizationCell K p) : RMod ⟶ E.X p :=
    ModuleCat.ofHom (Finsupp.lsingle c) ≫ eqToHom (TauCeti.orderedSimplicialChainComplex_X R p).symm
  let summandMap {p : ℕ} (s : {s : Finset ι // s.card = p + 1}) :
      ((TauCeti.cechSingularChains (X := TopCat.of X) U RMod).obj (Opposite.op s.1)).X 0 ⟶ E.X p :=
    if hs : ((s.1.inf U : Opens X) : Set X).Nonempty then
      ((TauCeti.cechSingularChains (X := TopCat.of X) U RMod).obj (Opposite.op s.1)).pOpcycles 0 ≫
        (ChainComplex.isoHomologyι₀ _).inv ≫
        eps ((Opens.toTopCat (TopCat.of X)).obj (s.1.inf U)) ≫ singleCell (mkCell s hs)
    else 0
  let aug0 (p : ℕ) : (C.X p).X 0 ⟶ E.X p :=
    (TauCeti.isColimitCechDoubleComplexXCofan (X := TopCat.of X) U RMod p 0).desc
      (Limits.Cofan.mk (E.X p) summandMap)
  have hι_aug0 : ∀ (p : ℕ) (s : {s : Finset ι // s.card = p + 1}),
      (TauCeti.cechDoubleComplexι (X := TopCat.of X) U RMod s).f 0 ≫ aug0 p = summandMap s :=
    fun p s ↦ (TauCeti.isColimitCechDoubleComplexXCofan (X := TopCat.of X) U RMod p 0).fac _ ⟨s⟩
  have haug0_d10 : ∀ p : ℕ, (C.X p).d 1 0 ≫ aug0 p = 0 := fun p ↦ by
    refine TauCeti.cechDoubleComplex_X_X_hom_ext (X := TopCat.of X) U RMod fun s ↦ ?_
    rw [Limits.comp_zero, ← Category.assoc, TauCeti.cechDoubleComplexι_f_comp_d, Category.assoc,
      hι_aug0]
    dsimp only [summandMap]; split_ifs
    · simp only [← Category.assoc, HomologicalComplex.d_pOpcycles, Limits.zero_comp]
    · simp
  have haug0_comm : ∀ p : ℕ, (C.d (p + 1) p).f 0 ≫ aug0 p = aug0 (p + 1) ≫ E.d (p + 1) p :=
    fun p ↦ by
      refine TauCeti.cechDoubleComplex_X_X_hom_ext (X := TopCat.of X) U RMod fun s ↦ ?_
      rw [← Category.assoc, TauCeti.cechDoubleComplexι_f_comp_d_f, Preadditive.sum_comp,
        ← Category.assoc, hι_aug0]
      dsimp only [summandMap]
      by_cases hs : ((s.1.inf U : Opens X) : Set X).Nonempty
      · simp only [hs, ↓reduceDIte]
        let c := mkCell s hs
        have hLHS : ∑ i : s.1, (((-1 : ℤ) ^ {j ∈ s.1 | j < i.1}.card) •
            (((TauCeti.cechSingularChains (X := TopCat.of X) U RMod).map
              (CategoryTheory.homOfLE (Finset.erase_subset i.1 s.1)).op).f 0 ≫
              (TauCeti.cechDoubleComplexι (X := TopCat.of X) U RMod
                ⟨s.1.erase i.1, by rw [Finset.card_erase_of_mem i.2, s.2]; omega⟩).f 0)) ≫
            aug0 p =
            ∑ i : s.1, ((-1 : ℤ) ^ {j ∈ s.1 | j < i.1}.card) •
              (((TauCeti.cechSingularChains (X := TopCat.of X) U RMod).obj
                  (Opposite.op s.1)).pOpcycles 0 ≫
                (ChainComplex.isoHomologyι₀ _).inv ≫
                eps ((Opens.toTopCat (TopCat.of X)).obj (s.1.inf U)) ≫
                singleCell (mkCell
                  ⟨s.1.erase i.1, by rw [Finset.card_erase_of_mem i.2, s.2]; omega⟩
                  (hs.mono (Finset.inf_mono (f := U) (Finset.erase_subset i.1 s.1))))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Preadditive.zsmul_comp, Category.assoc, hι_aug0]; dsimp only [summandMap]
          have hsi : (((s.1.erase i.1).inf U : Opens X) : Set X).Nonempty :=
            hs.mono (Finset.inf_mono (f := U) (Finset.erase_subset i.1 s.1))
          simp only [hsi, ↓reduceDIte]; congr 1
          let sc := singleCell (mkCell (p := p)
            ⟨s.1.erase i.1, by rw [Finset.card_erase_of_mem i.2, s.2]; omega⟩ hsi)
          have hNat : ((TauCeti.cechSingularChains (X := TopCat.of X) U RMod).map
              (CategoryTheory.homOfLE (Finset.erase_subset i.1 s.1)).op).f 0 ≫
              HomologicalComplex.pOpcycles _ 0 ≫ (ChainComplex.isoHomologyι₀ _).inv =
              HomologicalComplex.pOpcycles _ 0 ≫ (ChainComplex.isoHomologyι₀ _).inv ≫
              HomologicalComplex.homologyMap
                ((TauCeti.cechSingularChains (X := TopCat.of X) U RMod).map
                  (CategoryTheory.homOfLE (Finset.erase_subset i.1 s.1)).op) 0 :=
            (ChainComplex.pOpcycles_comp_isoHomologyι₀_inv_comp_homologyMap _).symm
          have hEps : HomologicalComplex.homologyMap
              ((TauCeti.cechSingularChains (X := TopCat.of X) U RMod).map
                (CategoryTheory.homOfLE (Finset.erase_subset i.1 s.1)).op) 0 ≫
              eps ((Opens.toTopCat (TopCat.of X)).obj ((s.1.erase i.1).inf U)) =
              eps ((Opens.toTopCat (TopCat.of X)).obj (s.1.inf U)) :=
            TauCeti.singularHomologyMap_singularHomology₀ε RMod _
          calc (((TauCeti.cechSingularChains (X := TopCat.of X) U RMod).map
                (CategoryTheory.homOfLE (Finset.erase_subset i.1 s.1)).op).f 0 ≫
                HomologicalComplex.pOpcycles _ 0 ≫ (ChainComplex.isoHomologyι₀ _).inv ≫
                eps ((Opens.toTopCat (TopCat.of X)).obj ((s.1.erase i.1).inf U)) ≫ sc)
            _ = (((TauCeti.cechSingularChains (X := TopCat.of X) U RMod).map
                  (CategoryTheory.homOfLE (Finset.erase_subset i.1 s.1)).op).f 0 ≫
                HomologicalComplex.pOpcycles _ 0 ≫ (ChainComplex.isoHomologyι₀ _).inv) ≫
                eps ((Opens.toTopCat (TopCat.of X)).obj ((s.1.erase i.1).inf U)) ≫ sc := by
                simp only [Category.assoc]
            _ = HomologicalComplex.pOpcycles _ 0 ≫ (ChainComplex.isoHomologyι₀ _).inv ≫
                (HomologicalComplex.homologyMap
                  ((TauCeti.cechSingularChains (X := TopCat.of X) U RMod).map
                    (CategoryTheory.homOfLE (Finset.erase_subset i.1 s.1)).op) 0 ≫
                  eps ((Opens.toTopCat (TopCat.of X)).obj ((s.1.erase i.1).inf U))) ≫ sc := by
                rw [hNat]; simp only [Category.assoc]
            _ = _ := by rw [hEps]
        rw [hLHS]
        let eIdx : Fin (p + 2) ≃ s.1 := Equiv.ofBijective
          (fun j ↦ ⟨c.vertexEmbedding j, c.vertexEmbedding_mem j⟩)
          ⟨fun _ _ h ↦ c.vertexEmbedding.injective (congrArg Subtype.val h), fun ⟨u, hu⟩ ↦ by
            rw [show s.1 = c.1.1 from rfl, ← c.image_vertexEmbedding, Finset.mem_image] at hu
            obtain ⟨j, _, rfl⟩ := hu; exact ⟨j, rfl⟩⟩
        rw [← Equiv.sum_comp eIdx]
        have hBdy : singleCell c ≫ E.d (p + 1) p =
            ∑ j : Fin (p + 2), ((-1 : ℤ) ^ (j : ℕ)) • singleCell (c.face j) := by
          dsimp only [singleCell, E]; rw [TauCeti.orderedSimplicialChainComplex_d]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
            ← Preadditive.zsmul_comp, ← Preadditive.sum_comp]
          rw [← Category.assoc]; refine congrArg (· ≫ eqToHom _) ?_; apply ModuleCat.hom_ext; ext1
          simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
            Finsupp.lsingle_apply, TauCeti.OrderedSimplicialChain.boundary_single,
            ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply, LinearMap.smul_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Int.cast_smul_eq_zsmul R]; simp
        change _ = _ ≫ _ ≫ eps ((Opens.toTopCat (TopCat.of X)).obj (s.1.inf U)) ≫
          singleCell c ≫ E.d (p + 1) p
        rw [hBdy, Preadditive.comp_sum, Preadditive.comp_sum, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Preadditive.comp_zsmul, Preadditive.comp_zsmul, Preadditive.comp_zsmul]
        congr 1
        · exact congrArg (fun m ↦ (-1 : ℤ) ^ m) (card_filter_lt_vertexEmbedding c j)
        · congr 3
          exact congrArg singleCell
            (AbstractSimplicialComplex.RealizationCell.ext (c.face_val j).symm)
      · simp only [hs, ↓reduceDIte, Limits.zero_comp]
        have : IsEmpty ↑((Opens.toTopCat (TopCat.of X)).obj (s.1.inf U)) := ⟨fun x ↦ hs ⟨x.1, x.2⟩⟩
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [Preadditive.zsmul_comp, Category.assoc, hι_aug0]; dsimp only [summandMap]
        split_ifs with hsi
        · refine smul_eq_zero_of_right _ ?_
          rw [← Category.assoc, ← Category.assoc]
          have h0 := TauCeti.isZero_singularHomologyFunctor_zero_of_isEmpty RMod
            ((Opens.toTopCat (TopCat.of X)).obj (s.1.inf U))
          have hZ : HomologicalComplex.homologyMap ((TauCeti.cechSingularChains (X := TopCat.of X)
              U RMod).map (CategoryTheory.homOfLE (Finset.erase_subset i.1 s.1)).op) 0 = 0 :=
            h0.eq_of_src _ _
          have hStep : (((TauCeti.cechSingularChains (X := TopCat.of X) U RMod).map
              (CategoryTheory.homOfLE (Finset.erase_subset i.1 s.1)).op).f 0 ≫
              HomologicalComplex.pOpcycles _ 0) ≫ (ChainComplex.isoHomologyι₀ _).inv = 0 := by
            rw [Category.assoc, ← ChainComplex.pOpcycles_comp_isoHomologyι₀_inv_comp_homologyMap,
              hZ, Limits.comp_zero, Limits.comp_zero]
          simp only [hStep, Limits.zero_comp]
        · simp
  let ψ0 : (M.flip).X 0 ⟶ E :=
    { f p := eqToHom (truncX_le (C.X p) (Nat.zero_le k)) ≫ aug0 p
      comm' p₁ p₂ hp := by
        simp only [ComplexShape.down_Rel] at hp; subst hp
        change (eqToHom _ ≫ aug0 (p₂ + 1)) ≫ E.d (p₂ + 1) p₂ =
          truncMapF k (C.d (p₂ + 1) p₂) 0 ≫ eqToHom _ ≫ aug0 p₂
        dsimp only [truncMapF]; simp only [Nat.zero_le, ↓reduceDIte, Category.assoc,
          eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        exact congrArg (eqToHom _ ≫ ·) (haug0_comm p₂).symm }
  have hψ0 : (M.flip).d 1 0 ≫ ψ0 = 0 := HomologicalComplex.hom_ext _ _ fun p ↦ by
    change truncD k (C.X p) 1 0 ≫ eqToHom (truncX_le (C.X p) (Nat.zero_le k)) ≫ aug0 p = 0
    dsimp only [truncD]; simp only [↓reduceDIte]
    by_cases hk : 1 ≤ k
    · simp only [hk, ↓reduceDIte, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
      rw [haug0_d10 p, Limits.comp_zero]
    · have hk0 : k = 0 := by omega
      subst hk0; simp only [show ¬ 1 ≤ 0 by omega, ↓reduceDIte, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      have hsub : ModuleCat.ofHom (LinearMap.range ((C.X p).d 1 0).hom).subtype ≫ aug0 p = 0 := by
        apply ModuleCat.hom_ext; ext ⟨_, x, rfl⟩
        exact congrArg (fun g : (C.X p).X 1 ⟶ E.X p ↦ g.hom x) (haug0_d10 p)
      rw [hsub, Limits.comp_zero]
  let ψ : M.flip ⟶ (HomologicalComplex.single (ChainComplex (ModuleCat.{u} R) ℕ)
      (ComplexShape.down ℕ) 0).obj E := (ChainComplex.toSingle₀Equiv M.flip E).symm ⟨ψ0, hψ0⟩
  have hψ_qi : ∀ p : ℕ, QuasiIso (((HomologicalComplex.eval (ModuleCat.{u} R)
      (ComplexShape.down ℕ) p).mapHomologicalComplex (ComplexShape.down ℕ)).map ψ) := fun p ↦ by
    rw [quasiIso_iff]; intro q; rw [quasiIsoAt_iff_isIso_homologyMap]
    by_cases hq0 : q = 0
    · subst hq0
      have hProj0 : IsIso (HomologicalComplex.homologyMap ((truncProj R k).app (C.X p)) 0) :=
        isIso_homologyMap_of_isIso_le_epi_succ _ (fun m hm ↦ isIso_truncProj_f k (C.X p) hm)
          (epi_truncProj_f k (C.X p) le_rfl) (Nat.zero_le k)
      have hCol0 := Limits.isColimitOfPreserves
        (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) 0)
        (TauCeti.isColimitCechDoubleComplexCofan (X := TopCat.of X) U RMod p)
      let ιH0 (s : {s : Finset ι // s.card = p + 1}) :
          ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) 0).obj RMod).obj
            ((Opens.toTopCat (TopCat.of X)).obj (s.1.inf U)) ⟶ (C.X p).homology 0 :=
        HomologicalComplex.homologyMap (TauCeti.cechDoubleComplexι (X := TopCat.of X) U RMod s) 0
      let f0 : (C.X p).homology 0 ⟶ E.X p :=
        (ChainComplex.isoHomologyι₀ (C.X p)).hom ≫
          (C.X p).descOpcycles (aug0 p) 1 (by simp) (haug0_d10 p)
      let g0Lin : TauCeti.OrderedSimplicialChain K R p →ₗ[R] (C.X p).homology 0 :=
        Finsupp.linearCombination R fun c : AbstractSimplicialComplex.RealizationCell K p ↦
          let hs := ((mem_openCoverNerve_iff U hU).mp c.1.2).2
          (TauCeti.singularHomology₀Section
              (X := (Opens.toTopCat (TopCat.of X)).obj (c.1.1.inf U)) RMod (openTopPt hs) ≫
            ιH0 ⟨c.1.1, c.2⟩).hom (1 : R)
      let g0 : E.X p ⟶ (C.X p).homology 0 :=
        eqToHom (TauCeti.orderedSimplicialChainComplex_X R p) ≫ ModuleCat.ofHom g0Lin
      have hι_f0 : ∀ s : {s : Finset ι // s.card = p + 1},
          ιH0 s ≫ f0 =
            if hs : ((s.1.inf U : Opens X) : Set X).Nonempty then
              eps ((Opens.toTopCat (TopCat.of X)).obj (s.1.inf U)) ≫ singleCell (mkCell s hs)
            else 0 := fun s ↦ by
        apply (cancel_epi (((TauCeti.cechSingularChains (X := TopCat.of X) U RMod).obj
          (Opposite.op s.1)).pOpcycles 0 ≫ (ChainComplex.isoHomologyι₀ _).inv)).mp
        change (((TauCeti.cechSingularChains (X := TopCat.of X) U RMod).obj
          (Opposite.op s.1)).pOpcycles 0 ≫ (ChainComplex.isoHomologyι₀ _).inv ≫
          HomologicalComplex.homologyMap
            (TauCeti.cechDoubleComplexι (X := TopCat.of X) U RMod s) 0 ≫ f0) = _
        rw [ChainComplex.pOpcycles_comp_isoHomologyι₀_inv_comp_homologyMap_assoc]
        dsimp only [f0]
        change (TauCeti.cechDoubleComplexι (X := TopCat.of X) U RMod s).f 0 ≫
          (C.X p).pOpcycles 0 ≫ (ChainComplex.isoHomologyι₀ (C.X p)).inv ≫
          (ChainComplex.isoHomologyι₀ (C.X p)).hom ≫
          (C.X p).descOpcycles (aug0 p) 1 (by simp) (haug0_d10 p) = _
        rw [Iso.inv_hom_id_assoc, HomologicalComplex.p_descOpcycles, hι_aug0]
        dsimp only [summandMap]; split_ifs
        · rfl
        · exact Limits.comp_zero.symm
      have hsg : ∀ (c : AbstractSimplicialComplex.RealizationCell K p)
          (hs : ((c.1.1.inf U : Opens X) : Set X).Nonempty), singleCell c ≫ g0 =
          TauCeti.singularHomology₀Section
            (X := (Opens.toTopCat (TopCat.of X)).obj (c.1.1.inf U)) RMod (openTopPt hs) ≫
            ιH0 ⟨c.1.1, c.2⟩ := fun c hs ↦ by
        have hcomp : singleCell c ≫ g0 =
            ModuleCat.ofHom (Finsupp.lsingle c) ≫ ModuleCat.ofHom g0Lin := by
          change (ModuleCat.ofHom (Finsupp.lsingle c) ≫
              eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) R p).symm) ≫
              (eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) R p) ≫
                ModuleCat.ofHom g0Lin) = _
          rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [hcomp]
        apply ModuleCat.hom_ext; ext
        simp only [g0Lin, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
          Finsupp.lsingle_apply, Finsupp.linearCombination_single, one_smul]
      have hf0_iso : IsIso f0 := by
        refine ⟨⟨g0, ?_, ?_⟩⟩
        · refine hCol0.hom_ext fun ⟨s⟩ ↦ ?_
          change (ιH0 s ≫ f0) ≫ g0 = ιH0 s ≫ 𝟙 _
          rw [hι_f0, Category.comp_id]
          split_ifs with hs
          · let c := mkCell s hs
            change (eps ((Opens.toTopCat (TopCat.of X)).obj (s.1.inf U)) ≫ singleCell c) ≫ g0 =
              ιH0 s
            rw [Category.assoc, hsg c hs, ← Category.assoc]
            have hEpsSec : eps ((Opens.toTopCat (TopCat.of X)).obj (s.1.inf U)) ≫
                TauCeti.singularHomology₀Section RMod (openTopPt hs) = 𝟙 _ :=
              singularHomology₀ε_comp_section_of_isZero (R := R) (Y := TopCat.of ↥(s.1.inf U))
                (openTopPt hs) (hacyc s.1 c.1.2 0 (Nat.zero_le k))
            rw [hEpsSec]
            exact Category.id_comp (ιH0 s)
          · have : IsEmpty ↑((Opens.toTopCat (TopCat.of X)).obj (s.1.inf U)) :=
              ⟨fun x ↦ hs ⟨x.1, x.2⟩⟩
            exact (TauCeti.isZero_singularHomologyFunctor_zero_of_isEmpty RMod
              ((Opens.toTopCat (TopCat.of X)).obj (s.1.inf U))).eq_of_src _ _
        · have hfg : ∀ c : AbstractSimplicialComplex.RealizationCell K p,
              singleCell c ≫ g0 ≫ f0 = singleCell c := fun c ↦ by
            have hs : ((c.1.1.inf U : Opens X) : Set X).Nonempty :=
              ((mem_openCoverNerve_iff U hU).mp c.1.2).2
            rw [← Category.assoc, hsg c hs, Category.assoc, hι_f0 ⟨c.1.1, c.2⟩]
            simp only [hs, ↓reduceDIte]
            change TauCeti.singularHomology₀Section RMod (openTopPt hs) ≫
              (((Opens.toTopCat (TopCat.of X)).obj (c.1.1.inf U)).singularHomology₀ε RMod ≫
                singleCell (mkCell ⟨c.1.1, c.2⟩ hs)) = singleCell c
            rw [← Category.assoc, TauCeti.singularHomology₀Section_singularHomology₀ε,
              Category.id_comp]
          apply (cancel_epi (eqToHom (TauCeti.orderedSimplicialChainComplex_X R p).symm)).mp
          rw [Category.comp_id]
          apply ModuleCat.hom_ext; ext c
          have h := congrArg (fun t ↦ t.hom (1 : R)) (hfg c)
          simpa only [singleCell, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
            Finsupp.lsingle_apply] using h
      let tgt := ((HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.down ℕ)
          p).mapHomologicalComplex (ComplexShape.down ℕ)).obj
          ((HomologicalComplex.single (ChainComplex (ModuleCat.{u} R) ℕ)
            (ComplexShape.down ℕ) 0).obj E)
      have : IsIso (tgt.pOpcycles 0) := HomologicalComplex.isIso_pOpcycles tgt 1 0 (by simp)
        (by dsimp only [tgt]; exact (HomologicalComplex.eval _ _ p).map_zero _ _)
      let eTgt : tgt.homology 0 ≅ E.X p :=
        (ChainComplex.isoHomologyι₀ tgt).trans ((asIso (tgt.pOpcycles 0)).symm.trans
          ((HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.down ℕ) p).mapIso
            (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 E)))
      let ψCol : M.X p ⟶ tgt :=
        ((HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.down ℕ)
          p).mapHomologicalComplex (ComplexShape.down ℕ)).map ψ
      have hcomm : HomologicalComplex.homologyMap ((truncProj R k).app (C.X p)) 0 ≫
          HomologicalComplex.homologyMap ψCol 0 ≫ eTgt.hom = f0 := by
        apply (cancel_epi ((C.X p).pOpcycles 0 ≫ (ChainComplex.isoHomologyι₀ (C.X p)).inv)).mp
        simp only [Category.assoc]
        rw [ChainComplex.pOpcycles_comp_isoHomologyι₀_inv_comp_homologyMap_assoc]
        change ((truncProj R k).app (C.X p)).f 0 ≫ (M.X p).pOpcycles 0 ≫
          (ChainComplex.isoHomologyι₀ (M.X p)).inv ≫ HomologicalComplex.homologyMap ψCol 0 ≫
          eTgt.hom = _
        rw [ChainComplex.pOpcycles_comp_isoHomologyι₀_inv_comp_homologyMap_assoc]
        dsimp only [eTgt, f0]
        rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, asIso_inv,
          Iso.inv_hom_id_assoc, IsIso.hom_inv_id_assoc,
          Iso.inv_hom_id_assoc, HomologicalComplex.p_descOpcycles]
        have hψ0_eq :
            ψ.f 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 E).hom = ψ0 :=
          (Category.comp_id (f := (ψ.f 0 : M.flip.X 0 ⟶ E))).trans
            (ChainComplex.toSingle₀Equiv_symm_apply_f_zero ψ0 hψ0)
        change truncProjF k (C.X p) 0 ≫
          (ψ.f 0 ≫ (HomologicalComplex.singleObjXSelf _ 0 E).hom).f p = aug0 p
        rw [hψ0_eq]
        dsimp only [truncProjF, ψ0]; simp only [Nat.zero_le, ↓reduceDIte]
        exact (eqToHom_trans_assoc _ _ _).trans (by rw [eqToHom_refl, Category.id_comp])
      have : IsIso (HomologicalComplex.homologyMap ((truncProj R k).app (C.X p)) 0 ≫
          HomologicalComplex.homologyMap ψCol 0 ≫ eTgt.hom) := by rw [hcomm]; exact hf0_iso
      have := IsIso.of_isIso_comp_left
        (HomologicalComplex.homologyMap ((truncProj R k).app (C.X p)) 0)
        (HomologicalComplex.homologyMap ψCol 0 ≫ eTgt.hom)
      exact IsIso.of_isIso_comp_right (HomologicalComplex.homologyMap ψCol 0) eTgt.hom
    · have hTgt0 : Limits.IsZero ((((HomologicalComplex.eval (ModuleCat.{u} R)
          (ComplexShape.down ℕ) p).mapHomologicalComplex (ComplexShape.down ℕ)).obj
          ((HomologicalComplex.single (ChainComplex (ModuleCat.{u} R) ℕ)
            (ComplexShape.down ℕ) 0).obj E)).homology q) :=
        ShortComplex.isZero_homology_of_isZero_X₂ _
          ((HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.down ℕ) p).map_isZero
            (HomologicalComplex.isZero_single_obj_X _ 0 E q hq0))
      have hSrc0 : Limits.IsZero ((M.X p).homology q) := by
        by_cases hqk : q ≤ k
        · have : IsIso (HomologicalComplex.homologyMap ((truncProj R k).app (C.X p)) q) :=
            isIso_homologyMap_of_isIso_le_epi_succ _ (fun m hm ↦ isIso_truncProj_f k (C.X p) hm)
              (epi_truncProj_f k (C.X p) le_rfl) hqk
          have hColQ := Limits.isColimitOfPreserves
            (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) q)
            (TauCeti.isColimitCechDoubleComplexCofan (X := TopCat.of X) U RMod p)
          have hCq0 : Limits.IsZero ((C.X p).homology q) := by
            rw [Limits.IsZero.iff_id_eq_zero]
            refine hColQ.hom_ext fun ⟨s⟩ ↦ ?_
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0
            have hs0 : Limits.IsZero (((TauCeti.cechSingularChains (X := TopCat.of X) U RMod).obj
                (Opposite.op s.1)).homology (m + 1)) := by
              by_cases hs : ((s.1.inf U : Opens X) : Set X).Nonempty
              · exact (hacyc s.1 ((mem_openCoverNerve_iff U hU).mpr
                  ⟨Finset.card_pos.mp (by omega), hs⟩) (m + 1) hqk).of_iso
                  ((TauCeti.reducedSingularHomologySuccIso RMod m).app _).symm
              · have : IsEmpty ↑((Opens.toTopCat (TopCat.of X)).obj (s.1.inf U)) :=
                  ⟨fun x ↦ hs ⟨x.1, x.2⟩⟩
                exact (TauCeti.isZero_reducedSingularHomologyFunctor_of_isEmpty RMod
                  ((Opens.toTopCat (TopCat.of X)).obj (s.1.inf U)) (m + 1)).of_iso
                  ((TauCeti.reducedSingularHomologySuccIso RMod m).app _).symm
            exact hs0.eq_of_src _ _
          exact hCq0.of_iso
            (asIso (HomologicalComplex.homologyMap ((truncProj R k).app (C.X p)) q)).symm
        · exact isZero_homology_truncObj_gt k (C.X p) (by omega)
      exact hSrc0.isIso hTgt0 _
  have hqM : QuasiIso (M.flip.totalAugmentation
      (ψ.f 0 ≫ (HomologicalComplex.singleObjXSelf _ 0 E).hom)
      (HomologicalComplex₂.d_comp_f_zero_singleObjXSelf_hom (K := M.flip) ψ)) :=
    HomologicalComplex₂.quasiIso_totalAugmentation_of_rows ψ hψ_qi
  have hqC : QuasiIso (TauCeti.cechTotalAugmentation (X := TopCat.of X) U RMod) :=
    TauCeti.quasiIso_cechTotalAugmentation (X := TopCat.of X) U RMod hcov
  have hIsoM : IsIso (HomologicalComplex.homologyMap (M.flip.totalAugmentation
      (ψ.f 0 ≫ (HomologicalComplex.singleObjXSelf _ 0 E).hom)
      (HomologicalComplex₂.d_comp_f_zero_singleObjXSelf_hom (K := M.flip) ψ)) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ n).mp ((quasiIso_iff _).mp hqM n)
  have hIsoC : IsIso (HomologicalComplex.homologyMap
      (TauCeti.cechTotalAugmentation (X := TopCat.of X) U RMod) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ n).mp ((quasiIso_iff _).mp hqC n)
  have hIsoT : IsIso (HomologicalComplex.homologyMap (HomologicalComplex₂.total.map
      ((NatTrans.mapHomologicalComplex (truncProj R k) (ComplexShape.down ℕ)).app C)
      (ComplexShape.down ℕ)) n) := isIso_homologyMap_total_truncProj k C hn
  exact (TauCeti.orderedSimplicialHomologyIsoSingularHomology K R n).symm ≪≫
    (@asIso _ _ _ _ _ hIsoM).symm ≪≫
    ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) n).mapIso
      (HomologicalComplex₂.totalFlipIso M (ComplexShape.down ℕ))) ≪≫
    (@asIso _ _ _ _ _ hIsoT).symm ≪≫
    @asIso _ _ _ _ _ hIsoC

/-- **`k`-Acyclic Homological Nerve Theorem**: if `U : ι → Opens X` is an open cover of `X` by
nonempty open sets whose nonempty finite intersections have vanishing reduced singular homology in
degrees `≤ k`, then `H_n(|openCoverNerve U hU|; R) ≅ H_n(X; R)` for all
`n ≤ k`. -/
def openCoverNerveHomologyIsoOfKAcyclic {ι : Type u} {X : Type u} [TopologicalSpace X]
    (R : Type u) [Ring R] (U : ι → Opens X) (hU : ∀ i, (U i : Set X).Nonempty)
    (hcov : ⋃ i, (U i : Set X) = Set.univ) (k : ℕ)
    (hacyc : ∀ s ∈ openCoverNerve U hU, ∀ q ≤ k,
      Limits.IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) q).obj
        (TopCat.of ↥(s.inf U))))
    {n : ℕ} (hn : n ≤ k) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
      (TopCat.of (Realization (openCoverNerve U hU))) ≅
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
      (TopCat.of X) := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  exact cechNerveHomologyIso R U hU hcov k hacyc hn

/-- **`k`-Connected Homological Nerve Theorem**: if `U : ι → Opens X` is an open cover of `X` by
nonempty open sets whose nonempty finite intersections are `k`-connected
(`TopologicalSpace.IsNConnected k`), then
`H_n(|openCoverNerve U hU|; R) ≅ H_n(X; R)` for all `n ≤ k`. -/
def openCoverNerveHomologyIsoOfKConnected {ι : Type u} {X : Type u} [TopologicalSpace X]
    (R : Type u) [Ring R] (U : ι → Opens X) (hU : ∀ i, (U i : Set X).Nonempty)
    (hcov : ⋃ i, (U i : Set X) = Set.univ) (k : ℕ)
    (hconn : ∀ s ∈ openCoverNerve U hU,
      TopologicalSpace.IsNConnected k ↥(s.inf U))
    {n : ℕ} (hn : n ≤ k) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
      (TopCat.of (Realization (openCoverNerve U hU))) ≅
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
      (TopCat.of X) :=
  openCoverNerveHomologyIsoOfKAcyclic R U hU hcov k
    (fun s hs _ hq ↦ isZero_reducedSingularHomology_of_isNConnected R (hconn s hs) hq) hn

/-- **Good Open Cover Homological Nerve Theorem**: if `U : ι → Opens X` is an open cover of `X` by
nonempty open sets whose nonempty finite intersections are contractible, then
`H_n(|openCoverNerve U hU|; R) ≅ H_n(X; R)` in every degree `n : ℕ`. -/
def openCoverNerveHomologyIsoOfGoodCover {ι : Type u} {X : Type u} [TopologicalSpace X]
    (R : Type u) [Ring R] (U : ι → Opens X) (hU : ∀ i, (U i : Set X).Nonempty)
    (hcov : ⋃ i, (U i : Set X) = Set.univ)
    (hgood : ∀ s ∈ openCoverNerve U hU, ContractibleSpace ↥(s.inf U)) (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
      (TopCat.of (Realization (openCoverNerve U hU))) ≅
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
      (TopCat.of X) :=
  openCoverNerveHomologyIsoOfKAcyclic R U hU hcov n (fun s hs q _ ↦
    have := hgood s hs
    TauCeti.isZero_reducedSingularHomologyFunctor_of_contractibleSpace _ _ q) le_rfl

end DoubleComplexComparison

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-degenerate two-set open cover `{(-∞, 1), (0, ∞)}` of `ℝ` with nonempty proper overlap
`(0, 1)`. -/
def realTwoRaysCover : Fin 2 → Opens ℝ := fun i ↦
  if i = 0 then ⟨Set.Iio 1, isOpen_Iio⟩ else ⟨Set.Ioi 0, isOpen_Ioi⟩

/-- The `0`-th open ray of `realTwoRaysCover` is `(-∞, 1)`. -/
@[simp] theorem realTwoRaysCover_zero : (realTwoRaysCover 0 : Set ℝ) = Set.Iio 1 := by rfl

/-- The `1`-st open ray of `realTwoRaysCover` is `(0, ∞)`. -/
@[simp] theorem realTwoRaysCover_one : (realTwoRaysCover 1 : Set ℝ) = Set.Ioi 0 := by rfl

/-- Each open ray in `realTwoRaysCover` is nonempty. -/
theorem realTwoRaysCover_nonempty (i : Fin 2) : (realTwoRaysCover i : Set ℝ).Nonempty := by
  fin_cases i
  · exact ⟨0, by simp [realTwoRaysCover]⟩
  · exact ⟨1, by simp [realTwoRaysCover]⟩

/-- The two open rays `(-∞, 1)` and `(0, ∞)` cover `ℝ`. -/
theorem realTwoRaysCover_covers : ⋃ i : Fin 2, (realTwoRaysCover i : Set ℝ) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  by_cases hx : x < 1
  · exact ⟨0, by simp [realTwoRaysCover, hx]⟩
  · exact ⟨1, by simp [realTwoRaysCover]; linarith⟩

/-- Every nonempty finite intersection of `realTwoRaysCover` is convex and hence `k`-connected
for every `k : ℕ`. -/
theorem isNConnected_realTwoRaysCover_inf (k : ℕ) :
    ∀ s ∈ openCoverNerve realTwoRaysCover realTwoRaysCover_nonempty,
      TopologicalSpace.IsNConnected k ↥(s.inf realTwoRaysCover) := fun s hs ↦ by
  have hconv : Convex ℝ ((s.inf realTwoRaysCover : Opens ℝ) : Set ℝ) := by
    rw [Opens.coe_finset_inf, Finset.inf_eq_iInf, Set.iInf_eq_iInter]
    refine convex_iInter fun i ↦ convex_iInter fun _ ↦ ?_
    fin_cases i
    · simpa [realTwoRaysCover] using convex_Iio (1 : ℝ)
    · simpa [realTwoRaysCover] using convex_Ioi (0 : ℝ)
  have : ContractibleSpace ↥(s.inf realTwoRaysCover) :=
    hconv.contractibleSpace
      ((mem_openCoverNerve_iff realTwoRaysCover realTwoRaysCover_nonempty).mp hs).2
  exact isNConnected_of_contractibleSpace k _

/-- Positive non-vacuity witness: applying `openCoverNerveHomologyIsoOfKConnected` to the two-ray
open cover `{(-∞, 1), (0, ∞)}` of `ℝ` yields `H_n(|N(U)|; R) ≅ H_n(ℝ; R)` for every `n ≤ k`. -/
def realTwoRaysCoverHomologyIso (R : Type) [Ring R] (k : ℕ) {n : ℕ} (hn : n ≤ k) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) n).obj (ModuleCat.of R R)).obj
      (TopCat.of (Realization
        (openCoverNerve realTwoRaysCover realTwoRaysCover_nonempty))) ≅
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) n).obj (ModuleCat.of R R)).obj
      (TopCat.of ℝ) :=
  openCoverNerveHomologyIsoOfKConnected R realTwoRaysCover realTwoRaysCover_nonempty
    realTwoRaysCover_covers k (isNConnected_realTwoRaysCover_inf k) hn

/-- Two-arc open cover `{S¹ \ {1}, S¹ \ {-1}}` of `Circle`. -/
def circleTwoArcsCover : Fin 2 → Opens Circle := fun i ↦
  if i = 0 then ⟨{z : Circle | z ≠ 1}, isOpen_ne⟩ else ⟨{z : Circle | z ≠ -1}, isOpen_ne⟩

/-- The `0`-th open arc of `circleTwoArcsCover` is `S¹ \ {1}`. -/
@[simp] theorem circleTwoArcsCover_zero :
    (circleTwoArcsCover 0 : Set Circle) = {z : Circle | z ≠ 1} := by rfl

/-- The `1`-st open arc of `circleTwoArcsCover` is `S¹ \ {-1}`. -/
@[simp] theorem circleTwoArcsCover_one :
    (circleTwoArcsCover 1 : Set Circle) = {z : Circle | z ≠ -1} := by rfl

/-- Each punctured-circle arc in `circleTwoArcsCover` is nonempty. -/
theorem circleTwoArcsCover_nonempty (i : Fin 2) :
    (circleTwoArcsCover i : Set Circle).Nonempty := by
  fin_cases i
  · exact ⟨-1, Circle.neg_ne_self 1⟩
  · exact ⟨1, (Circle.neg_ne_self 1).symm⟩

/-- The two open arcs `S¹ \ {1}` and `S¹ \ {-1}` cover `Circle`. -/
theorem circleTwoArcsCover_covers :
    ⋃ i : Fin 2, (circleTwoArcsCover i : Set Circle) = Set.univ := by
  refine Set.eq_univ_of_forall fun z ↦ Set.mem_iUnion.mpr ?_
  by_cases hz : z = 1
  · exact ⟨1, by simp [circleTwoArcsCover, hz, (Circle.neg_ne_self 1).symm]⟩
  · exact ⟨0, by simp [circleTwoArcsCover, hz]⟩

/-- Each individual open arc of `circleTwoArcsCover` is contractible and hence `k`-connected for
every `k : ℕ`. -/
theorem isNConnected_circleTwoArcsCover_each (k : ℕ) (i : Fin 2) :
    TopologicalSpace.IsNConnected k ↥(circleTwoArcsCover i) := by
  have h1 : ContractibleSpace {z : Circle | z ≠ -1} :=
    (contractible_iff_id_nullhomotopic {z : Circle | z ≠ -1}).mpr
      ⟨⟨1, (Circle.neg_ne_self 1).symm⟩, ⟨TauCeti.circleChordHomotopy.toHomotopy⟩⟩
  have hcontract : ContractibleSpace ↥(circleTwoArcsCover i) := by
    fin_cases i
    · let e : ↥(circleTwoArcsCover 0) ≃ₜ {z : Circle | z ≠ -1} :=
        { toFun := fun z ↦ ⟨-z.1, fun h ↦ z.2 (by simpa using congrArg Neg.neg h)⟩
          invFun := fun z ↦ ⟨-z.1, fun h ↦ z.2 (by simpa using congrArg Neg.neg h)⟩
          left_inv := fun z ↦ Subtype.ext (neg_neg z.1)
          right_inv := fun z ↦ Subtype.ext (neg_neg z.1)
          continuous_toFun := (continuous_neg.comp continuous_subtype_val).subtype_mk _
          continuous_invFun := (continuous_neg.comp continuous_subtype_val).subtype_mk _ }
      exact e.contractibleSpace_iff.mpr h1
    · exact h1
  exact isNConnected_of_contractibleSpace k _

/-- The pairwise intersection `(S¹ \ {1}) ∩ (S¹ \ {-1})` splits into upper and lower open
semicircles and therefore fails `0`-connectedness. -/
theorem not_isNConnected_zero_circleTwoArcsCover_inter :
    ¬ TopologicalSpace.IsNConnected 0
        ↥((({0, 1} : Finset (Fin 2)).inf circleTwoArcsCover : Opens Circle)) := by
  intro hconn
  let S := ↥((({0, 1} : Finset (Fin 2)).inf circleTwoArcsCover : Opens Circle))
  have : PathConnectedSpace S := hconn.pathConnectedSpace
  have hpre : PreconnectedSpace S := inferInstance
  let Vpos : Set S := {z : S | 0 < (z.1 : ℂ).im}
  let Vneg : Set S := {z : S | (z.1 : ℂ).im < 0}
  have hVpos : IsOpen Vpos :=
    isOpen_Ioi.preimage (Complex.continuous_im.comp
      (continuous_subtype_val.comp continuous_subtype_val))
  have hVneg : IsOpen Vneg :=
    isOpen_Iio.preimage (Complex.continuous_im.comp
      (continuous_subtype_val.comp continuous_subtype_val))
  have hsub : (Set.univ : Set S) ⊆ Vpos ∪ Vneg := by
    rintro ⟨z, hz⟩ -
    change z ∈ ((({0, 1} : Finset (Fin 2)).inf circleTwoArcsCover : Opens Circle) : Set Circle)
      at hz
    rw [Opens.coe_finset_inf] at hz
    simp only [Finset.inf_eq_iInf, Set.iInf_eq_iInter, Set.mem_iInter, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hz
    obtain ⟨hz1, hzn1⟩ := hz
    have him0 : (z : ℂ).im ≠ 0 := by
      intro him
      have hre : (z : ℂ).re ^ 2 = 1 := by
        have hn := Circle.normSq_coe z
        rw [Complex.normSq_apply, him, mul_zero, add_zero, ← sq] at hn; exact hn
      rcases sq_eq_one_iff.mp hre with hre1 | hre1
      · exact hz1 (Circle.ext (Complex.ext (by simpa using hre1) (by simpa using him)))
      · exact hzn1 (Circle.ext (Complex.ext (by simpa using hre1) (by simpa using him)))
    rcases lt_or_gt_of_ne him0 with hlt | hgt
    · exact Or.inr hlt
    · exact Or.inl hgt
  have hne1 : (Set.univ ∩ Vpos).Nonempty := by
    let zi : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
    have hzi : zi ∈ ((({0, 1} : Finset (Fin 2)).inf circleTwoArcsCover : Opens Circle) :
        Set Circle) := by
      rw [Opens.coe_finset_inf]
      simp only [Finset.inf_eq_iInf, Set.iInf_eq_iInter, Set.mem_iInter, Finset.mem_insert,
        Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨fun h ↦ by simpa [zi] using congrArg (fun w : Circle ↦ (w : ℂ).im) h,
        fun h ↦ by simpa [zi] using congrArg (fun w : Circle ↦ (w : ℂ).im) h⟩
    exact ⟨⟨zi, hzi⟩, Set.mem_univ _, by simp [Vpos, zi]⟩
  have hne2 : (Set.univ ∩ Vneg).Nonempty := by
    let zni : Circle := ⟨-Complex.I, mem_sphere_zero_iff_norm.mpr (by simp)⟩
    have hzni : zni ∈ ((({0, 1} : Finset (Fin 2)).inf circleTwoArcsCover : Opens Circle) :
        Set Circle) := by
      rw [Opens.coe_finset_inf]
      simp only [Finset.inf_eq_iInf, Set.iInf_eq_iInter, Set.mem_iInter, Finset.mem_insert,
        Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨fun h ↦ by simpa [zni] using congrArg (fun w : Circle ↦ (w : ℂ).im) h,
        fun h ↦ by simpa [zni] using congrArg (fun w : Circle ↦ (w : ℂ).im) h⟩
    exact ⟨⟨zni, hzni⟩, Set.mem_univ _, by simp [Vneg, zni]⟩
  obtain ⟨z, _, hz1, hz2⟩ := hpre.isPreconnected_univ Vpos Vneg hVpos hVneg hsub hne1 hne2
  change 0 < (z.1 : ℂ).im at hz1
  change (z.1 : ℂ).im < 0 at hz2
  exact lt_asymm hz1 hz2

/-- Negative sharpness witness: for `circleTwoArcsCover` of `Circle`, where each individual arc is
`k`-connected for all `k` but the pairwise intersection fails `0`-connectedness, the nerve is a
contractible `1`-simplex while `H_1(Circle; ℤ) ≅ ℤ`, so `H_1(|N(U)|; ℤ) ≇ H_1(Circle; ℤ)`. -/
theorem not_iso_singularHomology_one_circleTwoArcsCover :
    IsEmpty
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (Realization
          (openCoverNerve circleTwoArcsCover
            circleTwoArcsCover_nonempty))) ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of Circle)) := by
  refine ⟨fun e ↦ ?_⟩
  let K := openCoverNerve circleTwoArcsCover circleTwoArcsCover_nonempty
  have hKtop : K = (⊤ : AbstractSimplicialComplex (Fin 2)) := by
    ext s; change s ∈ K ↔ s.Nonempty
    rw [mem_openCoverNerve_iff circleTwoArcsCover circleTwoArcsCover_nonempty]
    refine ⟨fun h ↦ h.1, fun hs ↦ ⟨hs, ?_⟩⟩
    let zi : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
    refine ⟨zi, ?_⟩
    rw [Opens.coe_finset_inf]
    simp only [Finset.inf_eq_iInf, Set.iInf_eq_iInter, Set.mem_iInter]
    intro i _
    fin_cases i
    · exact fun h ↦ by simpa [zi] using congrArg (fun w : Circle ↦ (w : ℂ).im) h
    · exact fun h ↦ by simpa [zi] using congrArg (fun w : Circle ↦ (w : ℂ).im) h
  have hKcontract : ContractibleSpace (Realization K) := by
    rw [hKtop]
    have : ContractibleSpace (Realization
        (orderComplex (TauCeti.SetLike.Face (⊤ : AbstractSimplicialComplex (Fin 2))))) :=
      PaperLib.AlgebraicTopology.PosetFiberHomotopy.contractibleSpace_orderComplex_of_isGreatest
        (p₀ := ⟨Finset.univ, Finset.univ_nonempty⟩) fun τ ↦ Finset.subset_univ τ.1
    exact
      (PaperLib.AlgebraicTopology.PosetFiberHomotopy.barycentricSubdivisionOrderComplexHomeomorph
        (⊤ : AbstractSimplicialComplex (Fin 2))).symm.toHomotopyEquiv.contractibleSpace
  have hzK : Limits.IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Realization K))) :=
    (isNConnected_of_contractibleSpace 1 (Realization K)).isZero_singularHomology ℤ le_rfl le_rfl
  have hzZ : Limits.IsZero (ModuleCat.of ℤ ℤ) :=
    (hzK.of_iso e.symm).of_iso (Circle.singularHomologyOneIso (A := ModuleCat.of ℤ ℤ)).symm
  have h10 : (𝟙 (ModuleCat.of ℤ ℤ) : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) = 0 :=
    hzZ.eq_of_src _ _
  have hval := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ ↦ f (1 : ℤ)) h10
  simp at hval

end Witnesses

end PaperLib.AlgebraicTopology.HomologicalNerve

end
