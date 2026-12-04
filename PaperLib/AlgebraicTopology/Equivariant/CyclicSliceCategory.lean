/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicTopology.Equivariant.MackeyPullback
public import PaperLib.AlgebraicTopology.Equivariant.CyclicMackey.Functors
public import PaperLib.AlgebraicTopology.Equivariant.CyclicRep.PlaneRep
public import PaperLib.AlgebraicTopology.Equivariant.MackeyAbelian
public import PaperLib.AlgebraicTopology.Equivariant.TriangulatedSliceTower
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# Cyclic Mackey Pullbacks and $t$-Structure Slice Categories

Functorial pullbacks of Mackey functors along cyclic prime-power subgroup inclusions
$C_{p^{h_1}} \hookrightarrow C_{p^{h_2}}$, homological slice filtrations induced by
`CategoryTheory.Triangulated.TStructure` on arbitrary pretriangulated and derived categories,
and concrete equivariant slice categories on `DerivedCategory (MackeyFunctor R G)` and
`DerivedCategory (ModuleCat ℤ)` under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicTopology.Equivariant.cyclicMackeyPullback`
- `PaperLib.AlgebraicTopology.Equivariant.cyclicMackeyPullbackFunctor`
- `PaperLib.AlgebraicTopology.Equivariant.cyclicMackeyPullbackIdIso`
- `PaperLib.AlgebraicTopology.Equivariant.cyclicMackeyPullbackCompIso`
- `PaperLib.AlgebraicTopology.Equivariant.pullbackCyclicQuotMackeyObjEquiv`
- `PaperLib.AlgebraicTopology.Equivariant.pullbackCyclicQuotMackeyIso`
- `PaperLib.AlgebraicTopology.Equivariant.pullbackCyclicIntMackeyIso`
- `PaperLib.AlgebraicTopology.Equivariant.tStructureSliceFiltration`
- `PaperLib.AlgebraicTopology.Equivariant.instIsSliceFiltrationTStructure`
- `PaperLib.AlgebraicTopology.Equivariant.tStructureSliceLocalization`
- `PaperLib.AlgebraicTopology.Equivariant.derivedSliceFiltration`
- `PaperLib.AlgebraicTopology.Equivariant.instIsSliceFiltrationDerived`
- `PaperLib.AlgebraicTopology.Equivariant.derivedSliceLocalization`
- `PaperLib.AlgebraicTopology.Equivariant.instHasDerivedCategoryIntModule`
- `PaperLib.AlgebraicTopology.Equivariant.derivedIntSliceFiltration`
- `PaperLib.AlgebraicTopology.Equivariant.instIsSliceFiltrationDerivedInt`
- `PaperLib.AlgebraicTopology.Equivariant.derivedIntSliceLocalization`
- `PaperLib.AlgebraicTopology.Equivariant.derivedMackeySliceFiltration`
- `PaperLib.AlgebraicTopology.Equivariant.instIsSliceFiltrationDerivedMackey`
- `PaperLib.AlgebraicTopology.Equivariant.derivedMackeySliceLocalization`

## Main results

- `PaperLib.AlgebraicTopology.Equivariant.cyclicPGroupSubgroupLevel_map_cyclicSubgroupHom`
- `PaperLib.AlgebraicTopology.Equivariant.cyclicMackeyPullback_def`
- `PaperLib.AlgebraicTopology.Equivariant.isCohomological_cyclicMackeyPullback`
- `PaperLib.AlgebraicTopology.Equivariant.pullbackCyclicQuotMackeyObjEquiv_intCast`
- `PaperLib.AlgebraicTopology.Equivariant.tStructureSliceFiltration_def`
- `PaperLib.AlgebraicTopology.Equivariant.tStructureSliceFiltration_antitone`
- `PaperLib.AlgebraicTopology.Equivariant.tStructureSlice_rightOrthogonal`
- `PaperLib.AlgebraicTopology.Equivariant.isSlice_tStructure_of_isLE_isGE`
- `PaperLib.AlgebraicTopology.Equivariant.derivedSliceFiltration_def`
- `PaperLib.AlgebraicTopology.Equivariant.isSlice_derived_single`
- `PaperLib.AlgebraicTopology.Equivariant.isZero_derived_single_iff`
- `PaperLib.AlgebraicTopology.Equivariant.not_isZero_derived_single`
- `PaperLib.AlgebraicTopology.Equivariant.not_isSlice_derived_single_of_ne`
- `PaperLib.AlgebraicTopology.Equivariant.derivedIntSliceFiltration_def`
- `PaperLib.AlgebraicTopology.Equivariant.isSlice_derivedInt_single`
- `PaperLib.AlgebraicTopology.Equivariant.isZero_derivedInt_single_iff`
- `PaperLib.AlgebraicTopology.Equivariant.derivedMackeySliceFiltration_def`
- `PaperLib.AlgebraicTopology.Equivariant.isSlice_derivedMackey_single`
- `PaperLib.AlgebraicTopology.Equivariant.isZero_derivedMackey_single_iff`
- `PaperLib.AlgebraicTopology.Equivariant.not_isZero_constIntMackey`
- `PaperLib.AlgebraicTopology.Equivariant.not_isZero_derivedMackey_single_constInt`
- `PaperLib.AlgebraicTopology.Equivariant.not_isSlice_derivedMackey_single_constInt_of_ne`
- `PaperLib.AlgebraicTopology.Equivariant.not_isZero_cyclicQuotMackey`
- `PaperLib.AlgebraicTopology.Equivariant.not_isZero_derivedCyclicMackey_single_cyclicQuot`
- `PaperLib.AlgebraicTopology.Equivariant.not_isSlice_derivedCyclicMackey_single_cyclicQuot_of_ne`

## References

- J. P. May et al. (1996), *Equivariant Homotopy and Cohomology Theory*, CBMS Reg. Conf. Ser.
  Math. 91, Amer. Math. Soc., 1996, doi:10.1090/cbms/091.
- A. Neeman (2001), *Triangulated Categories*, Ann. of Math. Stud. 148, Princeton Univ. Press,
  2001, doi:10.1515/9781400837212.
- M. A. Hill, M. J. Hopkins, and D. C. Ravenel (2016), *On the nonexistence of elements of Kervaire
  invariant one*, Ann. of Math. (2) 184, no. 1, 1–262, doi:10.4007/annals.2016.184.1.1.
-/

public section

open CategoryTheory Category Limits Pretriangulated Triangulated ZeroObject
open _root_.AlgebraicTopology
  (MackeyFunctor cyclicSubgroupHom cyclicSubgroupHom_injective cyclicSubgroupHom_refl
    cyclicSubgroupHom_comp cyclicPGroupSubgroupLevel cyclicPGroupSubgroupLevel_le
    cyclicPGroupSubgroup_cyclicPGroupSubgroupLevel natCard_cyclicPGroupSubgroup
    cyclicQuotExp cyclicQuotMackey cyclicQuotMackey_res_intCast cyclicQuotMackey_tr_intCast
    cyclicQuotMackey_conj_intCast cyclicIntMackey cyclicIntMackey_res_apply
    cyclicIntMackey_tr_apply cyclicIntMackey_conj_apply cyclicPGroupSubgroupLevel_top)

namespace PaperLib.AlgebraicTopology.Equivariant

universe u v w v₁

/-! ### 1. Mackey Functor Pullback Along Cyclic Prime-Power Subgroup Inclusions -/

private instance instNeZeroPrime (p : ℕ) [Fact p.Prime] : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

section CyclicPullback

variable {p : ℕ} [Fact p.Prime]

/-- Mapping a subgroup $K \le C_{p^{h_1}}$ along `cyclicSubgroupHom p hle` preserves its level. -/
@[simp, grind =] theorem cyclicPGroupSubgroupLevel_map_cyclicSubgroupHom {h₁ h₂ : ℕ}
    (hle : h₁ ≤ h₂) (K : Subgroup (Multiplicative (ZMod (p ^ h₁)))) :
    cyclicPGroupSubgroupLevel (K.map (cyclicSubgroupHom p hle)) =
      cyclicPGroupSubgroupLevel K := by
  have hp : p.Prime := Fact.out
  have hcard : Nat.card (K.map (cyclicSubgroupHom p hle)) = Nat.card K :=
    Nat.card_congr (Subgroup.equivMapOfInjective K (cyclicSubgroupHom p hle)
      (cyclicSubgroupHom_injective p hle)).symm.toEquiv
  have h1 : Nat.card K = p ^ cyclicPGroupSubgroupLevel K := by
    conv_lhs => rw [← cyclicPGroupSubgroup_cyclicPGroupSubgroupLevel K]
    exact natCard_cyclicPGroupSubgroup (cyclicPGroupSubgroupLevel_le K)
  have h2 : Nat.card (K.map (cyclicSubgroupHom p hle)) =
      p ^ cyclicPGroupSubgroupLevel (K.map (cyclicSubgroupHom p hle)) := by
    conv_lhs => rw [← cyclicPGroupSubgroup_cyclicPGroupSubgroupLevel
      (K.map (cyclicSubgroupHom p hle))]
    exact natCard_cyclicPGroupSubgroup (cyclicPGroupSubgroupLevel_le _)
  exact Nat.pow_right_injective hp.one_lt (h2.symm.trans (hcard.trans h1))

/-- Pullback of a $C_{p^{h_2}}$-Mackey functor to $C_{p^{h_1}}$ along `cyclicSubgroupHom p hle`. -/
@[expose] def cyclicMackeyPullback {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂)
    (M : MackeyFunctor.{0, 0, 0} ℤ (Multiplicative (ZMod (p ^ h₂)))) :
    MackeyFunctor.{0, 0, 0} ℤ (Multiplicative (ZMod (p ^ h₁))) :=
  mackeyPullback M (cyclicSubgroupHom p hle) (cyclicSubgroupHom_injective p hle)

/-- Definitional formula for `cyclicMackeyPullback`. -/
theorem cyclicMackeyPullback_def {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂)
    (M : MackeyFunctor.{0, 0, 0} ℤ (Multiplicative (ZMod (p ^ h₂)))) :
    cyclicMackeyPullback (p := p) hle M =
      mackeyPullback M (cyclicSubgroupHom p hle) (cyclicSubgroupHom_injective p hle) := rfl

end CyclicPullback

section CyclicPullbackFunctor

/-- Functor pulling back $C_{p^{h_2}}$-Mackey functors to $C_{p^{h_1}}$-Mackey functors. -/
@[expose] def cyclicMackeyPullbackFunctor (p : ℕ) [Fact p.Prime] {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) :
    MackeyFunctor.{0, 0, 0} ℤ (Multiplicative (ZMod (p ^ h₂))) ⥤
      MackeyFunctor.{0, 0, 0} ℤ (Multiplicative (ZMod (p ^ h₁))) :=
  mackeyPullbackFunctor ℤ (cyclicSubgroupHom p hle) (cyclicSubgroupHom_injective p hle)

end CyclicPullbackFunctor

section CyclicPullback

variable {p : ℕ} [Fact p.Prime]

/-- Self-pullback along $h \le h$ is canonically isomorphic to the identity. -/
def cyclicMackeyPullbackIdIso (h : ℕ)
    (M : MackeyFunctor.{0, 0, 0} ℤ (Multiplicative (ZMod (p ^ h)))) :
    cyclicMackeyPullback (p := p) (le_refl h) M ≅ M :=
  mackeyPullbackCongr M (cyclicSubgroupHom_injective p (le_refl h)) Function.injective_id
    (cyclicSubgroupHom_refl p h) ≪≫ mackeyPullbackIdIso M

/-- Iterated cyclic Mackey pullback along $h_1 \le h_2 \le h_3$ agrees with direct pullback. -/
def cyclicMackeyPullbackCompIso {h₁ h₂ h₃ : ℕ} (h₁₂ : h₁ ≤ h₂) (h₂₃ : h₂ ≤ h₃)
    (M : MackeyFunctor.{0, 0, 0} ℤ (Multiplicative (ZMod (p ^ h₃)))) :
    cyclicMackeyPullback (p := p) h₁₂ (cyclicMackeyPullback (p := p) h₂₃ M) ≅
      cyclicMackeyPullback (p := p) (h₁₂.trans h₂₃) M :=
  mackeyPullbackCompIso M (cyclicSubgroupHom p h₁₂) (cyclicSubgroupHom_injective p h₁₂)
    (cyclicSubgroupHom p h₂₃) (cyclicSubgroupHom_injective p h₂₃) ≪≫
    mackeyPullbackCongr M _ _ (cyclicSubgroupHom_comp p h₁₂ h₂₃)

/-- Cyclic Mackey pullback preserves cohomologicality. -/
theorem isCohomological_cyclicMackeyPullback {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂)
    {M : MackeyFunctor.{0, 0, 0} ℤ (Multiplicative (ZMod (p ^ h₂)))}
    (hM : M.IsCohomological) : (cyclicMackeyPullback (p := p) hle M).IsCohomological :=
  isCohomological_mackeyPullback hM (cyclicSubgroupHom p hle) (cyclicSubgroupHom_injective p hle)

/-- Explicit `ℤ`-linear equivalence identifying
`(cyclicMackeyPullback hle (cyclicQuotMackey p h₂ i j)).obj K` with
`(cyclicQuotMackey p h₁ i j).obj K`. -/
@[expose] noncomputable def pullbackCyclicQuotMackeyObjEquiv {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂)
    (i j : ℕ) (K : Subgroup (Multiplicative (ZMod (p ^ h₁)))) :
    (cyclicMackeyPullback (p := p) hle (cyclicQuotMackey p h₂ i j)).obj K ≃ₗ[ℤ]
      (cyclicQuotMackey p h₁ i j).obj K :=
  (ZMod.ringEquivCongr
    (by rw [cyclicPGroupSubgroupLevel_map_cyclicSubgroupHom hle K])).toIntLinearEquiv

/-- Compatibility of `pullbackCyclicQuotMackeyObjEquiv` with integer casts. -/
@[simp, grind =] theorem pullbackCyclicQuotMackeyObjEquiv_intCast {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂)
    (i j : ℕ) (K : Subgroup (Multiplicative (ZMod (p ^ h₁)))) (z : ℤ) :
    (pullbackCyclicQuotMackeyObjEquiv (p := p) hle i j K
      (z : ZMod (p ^ cyclicQuotExp i j
        (cyclicPGroupSubgroupLevel (K.map (cyclicSubgroupHom p hle))))) :
        ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel K))) =
      (z : ZMod (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel K))) :=
  map_intCast
    (ZMod.ringEquivCongr (by rw [cyclicPGroupSubgroupLevel_map_cyclicSubgroupHom hle K])) z

/-- Canonical isomorphism pulling back `cyclicQuotMackey p h₂ i j` along `cyclicSubgroupHom p hle`
to `cyclicQuotMackey p h₁ i j`. -/
noncomputable def pullbackCyclicQuotMackeyIso {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) (i j : ℕ) :
    cyclicMackeyPullback (p := p) hle (cyclicQuotMackey p h₂ i j) ≅
      cyclicQuotMackey p h₁ i j :=
  mackeyMkIsoOfCongr (pullbackCyclicQuotMackeyObjEquiv (p := p) hle i j)
    (by
      intro K L h
      have : NeZero (p ^ cyclicQuotExp i j
          (cyclicPGroupSubgroupLevel (L.map (cyclicSubgroupHom p hle)))) :=
        ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
      refine LinearMap.ext fun x ↦ ?_
      have hx : ((x.val : ℤ) : ZMod (p ^ cyclicQuotExp i j
          (cyclicPGroupSubgroupLevel (L.map (cyclicSubgroupHom p hle))))) = x := by
        rw [Int.cast_natCast]; exact ZMod.natCast_zmod_val x
      rw [← hx]
      change (pullbackCyclicQuotMackeyObjEquiv (p := p) hle i j K
        ((cyclicQuotMackey p h₂ i j).res (Subgroup.map_mono h) ((x.val : ℤ) : ZMod _)) :
          ZMod _) =
        (cyclicQuotMackey p h₁ i j).res h
          (pullbackCyclicQuotMackeyObjEquiv (p := p) hle i j L ((x.val : ℤ) : ZMod _))
      rw [cyclicQuotMackey_res_intCast, pullbackCyclicQuotMackeyObjEquiv_intCast,
        pullbackCyclicQuotMackeyObjEquiv_intCast, cyclicQuotMackey_res_intCast])
    (by
      intro K L h
      have : NeZero (p ^ cyclicQuotExp i j
          (cyclicPGroupSubgroupLevel (K.map (cyclicSubgroupHom p hle)))) :=
        ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
      refine LinearMap.ext fun x ↦ ?_
      have hx : ((x.val : ℤ) : ZMod (p ^ cyclicQuotExp i j
          (cyclicPGroupSubgroupLevel (K.map (cyclicSubgroupHom p hle))))) = x := by
        rw [Int.cast_natCast]; exact ZMod.natCast_zmod_val x
      rw [← hx]
      change (pullbackCyclicQuotMackeyObjEquiv (p := p) hle i j L
        ((cyclicQuotMackey p h₂ i j).tr (Subgroup.map_mono h) ((x.val : ℤ) : ZMod _)) :
          ZMod _) =
        (cyclicQuotMackey p h₁ i j).tr h
          (pullbackCyclicQuotMackeyObjEquiv (p := p) hle i j K ((x.val : ℤ) : ZMod _))
      rw [cyclicQuotMackey_tr_intCast, pullbackCyclicQuotMackeyObjEquiv_intCast,
        cyclicQuotMackey_tr_intCast]
      have he : cyclicPGroupSubgroupLevel (L.map (cyclicSubgroupHom p hle)) -
          cyclicPGroupSubgroupLevel (K.map (cyclicSubgroupHom p hle)) =
          cyclicPGroupSubgroupLevel L - cyclicPGroupSubgroupLevel K := by
        rw [cyclicPGroupSubgroupLevel_map_cyclicSubgroupHom,
          cyclicPGroupSubgroupLevel_map_cyclicSubgroupHom]
      rw [he]
      change (ZMod.ringEquivCongr
        (by rw [cyclicPGroupSubgroupLevel_map_cyclicSubgroupHom hle L])) (_ * _) = _
      simp only [map_mul, map_natCast, map_intCast]; rfl)
    (by
      intro K L g h
      have hKL : K = L := by rw [← h]; ext x; simp [Subgroup.mem_map, MulAut.conj_apply]
      subst hKL
      have : NeZero (p ^ cyclicQuotExp i j
          (cyclicPGroupSubgroupLevel (K.map (cyclicSubgroupHom p hle)))) :=
        ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
      refine LinearMap.ext fun x ↦ ?_
      have hx : ((x.val : ℤ) : ZMod (p ^ cyclicQuotExp i j
          (cyclicPGroupSubgroupLevel (K.map (cyclicSubgroupHom p hle))))) = x := by
        rw [Int.cast_natCast]; exact ZMod.natCast_zmod_val x
      rw [← hx]
      change (pullbackCyclicQuotMackeyObjEquiv (p := p) hle i j K
        ((cyclicQuotMackey p h₂ i j).conj (cyclicSubgroupHom p hle g)
          (by ext y; simp [MulAut.conj_apply])
          ((x.val : ℤ) : ZMod _)) : ZMod _) =
        (cyclicQuotMackey p h₁ i j).conj g h
          (pullbackCyclicQuotMackeyObjEquiv (p := p) hle i j K ((x.val : ℤ) : ZMod _))
      rw [cyclicQuotMackey_conj_intCast, pullbackCyclicQuotMackeyObjEquiv_intCast,
        cyclicQuotMackey_conj_intCast])

/-- Canonical isomorphism pulling back `cyclicIntMackey p h₂ i j` along `cyclicSubgroupHom p hle`
to `cyclicIntMackey p h₁ i j`. -/
noncomputable def pullbackCyclicIntMackeyIso {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) (i j : ℕ) :
    cyclicMackeyPullback (p := p) hle (cyclicIntMackey p h₂ i j) ≅
      cyclicIntMackey p h₁ i j :=
  mackeyMkIsoOfCongr (fun _ ↦ LinearEquiv.refl ℤ ℤ)
    (fun {K L} h ↦ LinearMap.ext fun z ↦ by
      let z' : ℤ := z
      change ((cyclicIntMackey p h₂ i j).res (Subgroup.map_mono h) z' : ℤ) =
        ((cyclicIntMackey p h₁ i j).res h z' : ℤ)
      rw [cyclicIntMackey_res_apply, cyclicIntMackey_res_apply,
        cyclicPGroupSubgroupLevel_map_cyclicSubgroupHom,
        cyclicPGroupSubgroupLevel_map_cyclicSubgroupHom])
    (fun {K L} h ↦ LinearMap.ext fun z ↦ by
      let z' : ℤ := z
      change ((cyclicIntMackey p h₂ i j).tr (Subgroup.map_mono h) z' : ℤ) =
        ((cyclicIntMackey p h₁ i j).tr h z' : ℤ)
      rw [cyclicIntMackey_tr_apply, cyclicIntMackey_tr_apply,
        cyclicPGroupSubgroupLevel_map_cyclicSubgroupHom,
        cyclicPGroupSubgroupLevel_map_cyclicSubgroupHom])
    (fun {K L} g h ↦ LinearMap.ext fun z ↦ by
      let z' : ℤ := z
      have hmap : (K.map (cyclicSubgroupHom p hle)).map
          (MulAut.conj (cyclicSubgroupHom p hle g)).toMonoidHom =
          L.map (cyclicSubgroupHom p hle) := by
        rw [← h, Subgroup.map_map, Subgroup.map_map]; congr 1; ext x; simp [MulAut.conj_apply]
      change ((cyclicIntMackey p h₂ i j).conj (cyclicSubgroupHom p hle g) hmap z' : ℤ) =
        ((cyclicIntMackey p h₁ i j).conj g h z' : ℤ)
      rw [cyclicIntMackey_conj_apply, cyclicIntMackey_conj_apply])

end CyclicPullback

/-! ### 2. Homological $t$-Structure Slice Filtrations on Pretriangulated and Derived Categories -/

section TStructureSlice

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Homological slice filtration induced by a `t`-structure `t` on a pretriangulated category `C`:
`tStructureSliceFiltration t n = t.le (-n)`. -/
@[expose] def tStructureSliceFiltration (t : Triangulated.TStructure C) (n : ℤ) :
    ObjectProperty C :=
  t.le (-n)

/-- Definitional formula for `tStructureSliceFiltration`. -/
theorem tStructureSliceFiltration_def (t : Triangulated.TStructure C) (n : ℤ) :
    tStructureSliceFiltration t n = t.le (-n) := rfl

/-- Antitonicity of `tStructureSliceFiltration t` in the slice degree. -/
theorem tStructureSliceFiltration_antitone (t : Triangulated.TStructure C) :
    Antitone (tStructureSliceFiltration t) :=
  fun _ _ hab ↦ t.le_monotone (neg_le_neg hab)

private instance instContainsZeroTStructureSlice (t : Triangulated.TStructure C) (n : ℤ) :
    (tStructureSliceFiltration t n).ContainsZero :=
  ⟨⟨0, isZero_zero _, t.le_of_isLE 0 (-n)⟩⟩

private instance instIsClosedUnderIsomorphismsTStructureSlice
    (t : Triangulated.TStructure C) (n : ℤ) :
    (tStructureSliceFiltration t n).IsClosedUnderIsomorphisms :=
  t.le_isClosedUnderIsomorphisms (-n)

private instance instIsStableUnderShiftByTStructureSlice
    (t : Triangulated.TStructure C) (n : ℤ) :
    (tStructureSliceFiltration t n).IsStableUnderShiftBy (1 : ℤ) :=
  ⟨fun X hX ↦ t.le_monotone (by omega : -n - 1 ≤ -n) _
    (t.le_shift (-n) (1 : ℤ) (-n - 1) (by omega) X hX)⟩

private instance instIsTriangulatedClosed₂TStructureSlice
    (t : Triangulated.TStructure C) (n : ℤ) :
    (tStructureSliceFiltration t n).IsTriangulatedClosed₂ :=
  .mk' fun T hT h₁ h₃ ↦ by
    have : t.IsLE T.obj₂ (-n) := t.isLE₂ T hT (-n) ⟨h₁⟩ ⟨h₃⟩
    exact t.le_of_isLE T.obj₂ (-n)

/-- Every `t`-structure on a pretriangulated category defines a `CategoryTheory.IsSliceFiltration`
via `tStructureSliceFiltration`. -/
scoped instance instIsSliceFiltrationTStructure (t : Triangulated.TStructure C) :
    IsSliceFiltration (tStructureSliceFiltration t) where
  antitone := tStructureSliceFiltration_antitone t

/-- Right-orthogonality of `t.IsGE X (-n)` objects to `tStructureSliceFiltration t (n + 1)`. -/
theorem tStructureSlice_rightOrthogonal (t : Triangulated.TStructure C) {n : ℤ} {X : C}
    [t.IsGE X (-n)] :
    (tStructureSliceFiltration t (n + 1)).rightOrthogonal X := fun _ f hY ↦
  t.zero_of_isLE_of_isGE f (-(n + 1)) (-n) (by omega) ⟨hY⟩ inferInstance

/-- Functorial Bousfield slice localization $P^n$ for `tStructureSliceFiltration t` via the
truncation functors of `t`. -/
noncomputable def tStructureSliceLocalization
    (t : Triangulated.TStructure C) (n : ℤ) :
    BousfieldLocalization (tStructureSliceFiltration t (n + 1)) where
  coloc := t.truncLE (-(n + 1))
  loc := t.truncGT (-(n + 1))
  ε := t.truncLEι (-(n + 1))
  η := t.truncGTπ (-(n + 1))
  δ := t.truncGTδLE (-(n + 1))
  distinguished X := t.triangleLEGT_distinguished (-(n + 1)) X
  coloc_mem X := (t.isLE_truncLE_obj X (-(n + 1)) (-(n + 1)) le_rfl).le
  loc_mem X :=
    have : t.IsGE ((t.truncGT (-(n + 1))).obj X) (-n) :=
      t.isGE_truncGT_obj X (-(n + 1)) (-n) (by omega)
    tStructureSlice_rightOrthogonal t

/-- Any object in the shifted heart (`t.IsLE X (-n)` and `t.IsGE X (-n)`) is an `n`-slice for
`tStructureSliceFiltration t`. -/
theorem isSlice_tStructure_of_isLE_isGE (t : Triangulated.TStructure C) (n : ℤ) (X : C)
    [t.IsLE X (-n)] [t.IsGE X (-n)] :
    IsSlice (tStructureSliceFiltration t) n X :=
  ⟨t.le_of_isLE X (-n), tStructureSlice_rightOrthogonal t⟩

end TStructureSlice

section DerivedSlice

variable (A : Type u) [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- Canonical homological slice filtration on `DerivedCategory A`:
`derivedSliceFiltration A n = DerivedCategory.TStructure.t.le (-n)`. -/
@[expose] def derivedSliceFiltration (n : ℤ) : ObjectProperty (DerivedCategory A) :=
  tStructureSliceFiltration (DerivedCategory.TStructure.t (C := A)) n

/-- Definitional formula for `derivedSliceFiltration`. -/
theorem derivedSliceFiltration_def (n : ℤ) :
    derivedSliceFiltration A n = DerivedCategory.TStructure.t.le (-n) := rfl

/-- `IsSliceFiltration` instance for `derivedSliceFiltration A`. -/
scoped instance instIsSliceFiltrationDerived :
    IsSliceFiltration (derivedSliceFiltration A) :=
  instIsSliceFiltrationTStructure (DerivedCategory.TStructure.t (C := A))

/-- Functorial Bousfield slice localization $P^n$ on `DerivedCategory A`. -/
noncomputable def derivedSliceLocalization (n : ℤ) :
    BousfieldLocalization (derivedSliceFiltration A (n + 1)) :=
  tStructureSliceLocalization (DerivedCategory.TStructure.t (C := A)) n

/-- Every concentrated complex `(DerivedCategory.singleFunctor A (-n)).obj X` is an `n`-slice. -/
theorem isSlice_derived_single (n : ℤ) (X : A) :
    IsSlice (derivedSliceFiltration A) n ((DerivedCategory.singleFunctor A (-n)).obj X) :=
  isSlice_tStructure_of_isLE_isGE (DerivedCategory.TStructure.t (C := A)) n _

/-- Vanishing equivalence: `(DerivedCategory.singleFunctor A n).obj X` is zero iff `X` is zero. -/
theorem isZero_derived_single_iff (n : ℤ) (X : A) :
    IsZero ((DerivedCategory.singleFunctor A n).obj X) ↔ IsZero X :=
  ⟨fun h ↦ ((DerivedCategory.homologyFunctor A n).map_isZero h).of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso A n).app X).symm,
    fun h ↦ (DerivedCategory.singleFunctor A n).map_isZero h⟩

/-- If `X : A` is nonzero, then `(DerivedCategory.singleFunctor A n).obj X` is nonzero. -/
theorem not_isZero_derived_single {n : ℤ} {X : A} (hX : ¬ IsZero X) :
    ¬ IsZero ((DerivedCategory.singleFunctor A n).obj X) := fun hzero ↦
  hX ((isZero_derived_single_iff A n X).mp hzero)

/-- If `X : A` is nonzero and `m ≠ n`, then `(DerivedCategory.singleFunctor A (-n)).obj X` is not
an `m`-slice for `derivedSliceFiltration A`. -/
theorem not_isSlice_derived_single_of_ne {m n : ℤ} {X : A} (hX : ¬ IsZero X) (hmn : m ≠ n) :
    ¬ IsSlice (derivedSliceFiltration A) m ((DerivedCategory.singleFunctor A (-n)).obj X) :=
  fun hm ↦ not_isZero_derived_single A hX
    (isZero_of_isSlice_of_ne (tStructureSliceFiltration_antitone _) hmn hm
      (isSlice_derived_single A n X))

end DerivedSlice

/-! ### 3. Concrete Slice Categories on `D(Mod_ℤ)` and `D(Mack_R(G))` with `[Nontrivial]` -/

section DerivedIntAndMackey

/-- Standard derived category structure on `ModuleCat ℤ`. -/
noncomputable scoped instance instHasDerivedCategoryIntModule :
    HasDerivedCategory.{1} (ModuleCat.{0} ℤ) := HasDerivedCategory.standard (ModuleCat.{0} ℤ)

/-- Homological slice filtration on `DerivedCategory (ModuleCat ℤ)`: `τ n = t.le (-n)`. -/
@[expose] def derivedIntSliceFiltration (n : ℤ) :
    ObjectProperty (DerivedCategory.{1} (ModuleCat.{0} ℤ)) :=
  derivedSliceFiltration (ModuleCat.{0} ℤ) n

/-- Definitional formula for `derivedIntSliceFiltration`. -/
theorem derivedIntSliceFiltration_def (n : ℤ) :
    derivedIntSliceFiltration n = DerivedCategory.TStructure.t.le (-n) := rfl

/-- `IsSliceFiltration` instance for `derivedIntSliceFiltration`. -/
scoped instance instIsSliceFiltrationDerivedInt :
    IsSliceFiltration derivedIntSliceFiltration :=
  instIsSliceFiltrationDerived (ModuleCat.{0} ℤ)

/-- Functorial Bousfield localization $P^n$ for `derivedIntSliceFiltration` via truncation. -/
noncomputable def derivedIntSliceLocalization (n : ℤ) :
    BousfieldLocalization (derivedIntSliceFiltration (n + 1)) :=
  derivedSliceLocalization (ModuleCat.{0} ℤ) n

/-- Every concentrated complex `(singleFunctor (ModuleCat ℤ) (-n)).obj A` is an `n`-slice. -/
theorem isSlice_derivedInt_single (n : ℤ) (A : ModuleCat.{0} ℤ) :
    IsSlice derivedIntSliceFiltration n
      ((DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) (-n)).obj A) :=
  isSlice_derived_single (ModuleCat.{0} ℤ) n A

/-- Vanishing equivalence: `(singleFunctor n).obj A` is zero iff `A` is zero in `ModuleCat ℤ`. -/
theorem isZero_derivedInt_single_iff (n : ℤ) (A : ModuleCat.{0} ℤ) :
    IsZero ((DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) n).obj A) ↔ IsZero A :=
  isZero_derived_single_iff (ModuleCat.{0} ℤ) n A

/-- Homological slice filtration on `DerivedCategory (MackeyFunctor R G)` for any ring `R` and
finite group `G`. -/
@[expose] def derivedMackeySliceFiltration (R : Type v₁) [Ring R] (G : Type u) [Group G] [Finite G]
    (n : ℤ) : ObjectProperty (DerivedCategory (MackeyFunctor.{v₁, u, w} R G)) :=
  derivedSliceFiltration (MackeyFunctor.{v₁, u, w} R G) n

/-- Definitional formula for `derivedMackeySliceFiltration`. -/
theorem derivedMackeySliceFiltration_def (R : Type v₁) [Ring R] (G : Type u) [Group G] [Finite G]
    (n : ℤ) :
    derivedMackeySliceFiltration.{u, w, v₁} R G n = DerivedCategory.TStructure.t.le (-n) := rfl

/-- `IsSliceFiltration` instance for `derivedMackeySliceFiltration`. -/
scoped instance instIsSliceFiltrationDerivedMackey (R : Type v₁) [Ring R]
    (G : Type u) [Group G] [Finite G] :
    IsSliceFiltration (derivedMackeySliceFiltration.{u, w, v₁} R G) :=
  instIsSliceFiltrationDerived (MackeyFunctor.{v₁, u, w} R G)

/-- Functorial Bousfield slice localization $P^n$ on `DerivedCategory (MackeyFunctor R G)`. -/
noncomputable def derivedMackeySliceLocalization (R : Type v₁) [Ring R]
    (G : Type u) [Group G] [Finite G] (n : ℤ) :
    BousfieldLocalization (derivedMackeySliceFiltration.{u, w, v₁} R G (n + 1)) :=
  derivedSliceLocalization (MackeyFunctor.{v₁, u, w} R G) n

/-- Every concentrated Mackey functor `(singleFunctor (-n)).obj M` is an `n`-slice in
`DerivedCategory (MackeyFunctor R G)`. -/
theorem isSlice_derivedMackey_single {R : Type v₁} [Ring R] {G : Type u} [Group G] [Finite G]
    (n : ℤ) (M : MackeyFunctor.{v₁, u, w} R G) :
    IsSlice (derivedMackeySliceFiltration.{u, w, v₁} R G) n
      ((DerivedCategory.singleFunctor (MackeyFunctor.{v₁, u, w} R G) (-n)).obj M) :=
  isSlice_derived_single (MackeyFunctor.{v₁, u, w} R G) n M

/-- Vanishing equivalence in `DerivedCategory (MackeyFunctor R G)`: `(singleFunctor n).obj M` is
zero iff `M` is zero. -/
theorem isZero_derivedMackey_single_iff {R : Type v₁} [Ring R] {G : Type u} [Group G] [Finite G]
    (n : ℤ) (M : MackeyFunctor.{v₁, u, w} R G) :
    IsZero ((DerivedCategory.singleFunctor (MackeyFunctor.{v₁, u, w} R G) n).obj M) ↔
      IsZero M :=
  isZero_derived_single_iff (MackeyFunctor.{v₁, u, w} R G) n M

private lemma not_isZero_of_nontrivial_obj {R : Type v₁} [Ring R]
    {G : Type u} [Group G] [Finite G] (M : MackeyFunctor.{v₁, u, w} R G)
    (H : Subgroup G) (hN : Nontrivial (M.obj H)) : ¬ IsZero M := by
  intro hzero
  have hid : (𝟙 M : M ⟶ M) = 0 := hzero.eq_of_src _ _
  have happ : ((𝟙 M : M ⟶ M).app H) = ((0 : M ⟶ M).app H) := congrArg (fun η ↦ η.app H) hid
  obtain ⟨x, y, hxy⟩ := hN
  have hx : x = 0 := DFunLike.congr_fun happ x
  have hy : y = 0 := DFunLike.congr_fun happ y
  exact hxy (hx.trans hy.symm)

/-- Positive `[Nontrivial]` witness in `MackeyFunctor ℤ G`: the constant Mackey functor
$\underline{\mathbb{Z}}$ is nonzero for every finite group `G`. -/
theorem not_isZero_constIntMackey (G : Type u) [Group G] [Finite G] :
    ¬ IsZero (MackeyFunctor.const.{0, u, 0} ℤ G ℤ) :=
  not_isZero_of_nontrivial_obj _ ⊤ (by change Nontrivial ℤ; infer_instance)

/-- Positive `[Nontrivial]` witness in `DerivedCategory (MackeyFunctor ℤ G)`: for every finite
group `G` and every degree `n : ℤ`, the concentrated constant Mackey functor
`(singleFunctor (-n)).obj (const ℤ G ℤ)` is nonzero. -/
theorem not_isZero_derivedMackey_single_constInt (G : Type u) [Group G] [Finite G] (n : ℤ) :
    ¬ IsZero ((DerivedCategory.singleFunctor (MackeyFunctor.{0, u, 0} ℤ G) (-n)).obj
      (MackeyFunctor.const ℤ G ℤ)) :=
  not_isZero_derived_single (MackeyFunctor.{0, u, 0} ℤ G) (not_isZero_constIntMackey G)

/-- Negative `[Nontrivial]` witness in `DerivedCategory (MackeyFunctor ℤ G)`: for every finite
group `G` and `m ≠ n`, `(singleFunctor (-n)).obj (const ℤ G ℤ)` is not an `m`-slice. -/
theorem not_isSlice_derivedMackey_single_constInt_of_ne (G : Type u) [Group G] [Finite G]
    {m n : ℤ} (hmn : m ≠ n) :
    ¬ IsSlice (derivedMackeySliceFiltration.{u, 0, 0} ℤ G) m
      ((DerivedCategory.singleFunctor (MackeyFunctor.{0, u, 0} ℤ G) (-n)).obj
        (MackeyFunctor.const ℤ G ℤ)) :=
  not_isSlice_derived_single_of_ne (MackeyFunctor.{0, u, 0} ℤ G) (not_isZero_constIntMackey G) hmn

/-- Positive `[Nontrivial]` witness for cyclic quotient Mackey functors: for any prime `p`,
level `h`, and parameters `0 < i`, `j < h`, `cyclicQuotMackey p h i j` is nonzero. -/
theorem not_isZero_cyclicQuotMackey (p : ℕ) [Fact p.Prime] {h i j : ℕ}
    (hi : 0 < i) (hj : j < h) :
    ¬ IsZero (cyclicQuotMackey p h i j) := by
  have hp : p.Prime := Fact.out
  have hexp : 1 ≤ cyclicQuotExp i j (cyclicPGroupSubgroupLevel
      (⊤ : Subgroup (Multiplicative (ZMod (p ^ h))))) := by
    rw [cyclicPGroupSubgroupLevel_top, cyclicQuotExp]
    omega
  have hgt : 1 < p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel
      (⊤ : Subgroup (Multiplicative (ZMod (p ^ h))))) :=
    one_lt_pow₀ hp.one_lt (by omega)
  have hnz : NeZero (p ^ cyclicQuotExp i j (cyclicPGroupSubgroupLevel
      (⊤ : Subgroup (Multiplicative (ZMod (p ^ h)))))) :=
    ⟨pow_ne_zero _ hp.ne_zero⟩
  have hnt : Nontrivial ((cyclicQuotMackey p h i j).obj ⊤) := by
    change Nontrivial (ZMod _)
    exact ZMod.nontrivial_iff.mpr (by omega)
  exact not_isZero_of_nontrivial_obj (cyclicQuotMackey p h i j) ⊤ hnt

/-- Positive `[Nontrivial]` witness in `DerivedCategory (MackeyFunctor ℤ C_{p^h})`: for `0 < i`
and `j < h`, `(singleFunctor (-n)).obj (cyclicQuotMackey p h i j)` is nonzero. -/
theorem not_isZero_derivedCyclicMackey_single_cyclicQuot (p : ℕ) [Fact p.Prime] {h i j : ℕ}
    (hi : 0 < i) (hj : j < h) (n : ℤ) :
    ¬ IsZero ((DerivedCategory.singleFunctor
      (MackeyFunctor.{0, 0, 0} ℤ (Multiplicative (ZMod (p ^ h)))) (-n)).obj
      (cyclicQuotMackey p h i j)) :=
  not_isZero_derived_single _ (not_isZero_cyclicQuotMackey p hi hj)

/-- Negative `[Nontrivial]` witness in `DerivedCategory (MackeyFunctor ℤ C_{p^h})`: for `0 < i`,
`j < h`, and `m ≠ n`, `(singleFunctor (-n)).obj (cyclicQuotMackey p h i j)` is not an `m`-slice. -/
theorem not_isSlice_derivedCyclicMackey_single_cyclicQuot_of_ne (p : ℕ) [Fact p.Prime]
    {h i j : ℕ} (hi : 0 < i) (hj : j < h) {m n : ℤ} (hmn : m ≠ n) :
    ¬ IsSlice (derivedMackeySliceFiltration.{0, 0, 0} ℤ (Multiplicative (ZMod (p ^ h)))) m
      ((DerivedCategory.singleFunctor
        (MackeyFunctor.{0, 0, 0} ℤ (Multiplicative (ZMod (p ^ h)))) (-n)).obj
        (cyclicQuotMackey p h i j)) :=
  not_isSlice_derived_single_of_ne _ (not_isZero_cyclicQuotMackey p hi hj) hmn

end DerivedIntAndMackey

end PaperLib.AlgebraicTopology.Equivariant
