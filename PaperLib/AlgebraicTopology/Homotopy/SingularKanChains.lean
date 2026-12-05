/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicTopology.Homotopy.CubicalKanHomotopy
public import Mathlib.Topology.Homeomorph.Defs
public import TauCeti.Algebra.Homology.Homotopy
public import TauCeti.AlgebraicTopology.Singular.Cubical.Chains

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Data.Fin.Parity
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order.Basic

/-!
# Singular Cubical Chains, Kan Cubical Sets, Prism Homotopies, and Box-Category Kan Filling

Bridges abstract cubical sets (`KanCubicalSet`, `BoxHom`, `ZigZagHom`, `CubicalHomotopyRel`,
`combPi`) with singular cubical chains (`TauCeti.SingularCube`, `TauCeti.CubicalChain`).

## Main definitions and results

* `unitCubeHomeomorph`, `singularCubeEquivKanObj`, `tauCetiSingularCubicalSet`,
  `tauCetiSingularIsoKan`: homeomorphism $[0, 1]^n \simeq_{\mathrm{top}} [-1, 1]^n$ and
  `tauCetiSingularCubicalSet X ≅ singularCubicalSet X`.
* `KanCubicalChain`, `kanBoundary`, `kanChainComplex`, `cubeSign_faceBoundary_sq_zero`: cubical
  chain complex with $\partial_n \circ \partial_{n+1} = 0$.
* `singularKanChainEquiv`, `kanCubicalToCubicalChainMap`: chain-level equivalence and transfer.
* `kanHomotopyPrism`, `cubicalHomotopyRelChainHomotopy`,
  `cubicalMapHomotopicRel_homologyMap_eq`: prism chain homotopy and homology invariance.
* `zigZagPiMap`, `zigZagPostComp`, `zigZagHom_combPi_naturality`: $\pi_{n+1}$-naturality.
* `boxHomAct`, `standardCubeHomEquiv`, `standardHorn`, `standardBoundary`,
  `boxHom_kanFilling_boundary_lift`, `isKanFibration_iff_standardHorn_lift`: box-category action,
  cubical Yoneda bijection, and Kan fibration characterization via standard horn lifting.

## References

* D. M. Kan, *Abstract Homotopy. I*, Proc. Nat. Acad. Sci. U.S.A. 41 (1955), 1092–1096.
* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapter II.
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951).
-/

public section

noncomputable section

open CategoryTheory Finsupp Set unitInterval
open AlgebraicTopology AlgebraicTopology.KanCubicalSet
open TauCeti

universe u v w

namespace PaperLib.AlgebraicTopology.CubicalKanChains

/-! ### 1. Affine Cube Homeomorphism and Singular Cubical Set Equivalence -/

/-- Endpoint in the unit interval $I = [0, 1]$ corresponding to a cubical face polarity
(`.neg ↦ 0`, `.pos ↦ 1`). -/
def cubeSignToUnitInterval : CubeSign → I | .neg => 0 | .pos => 1

/-- Definitional unfolding of `cubeSignToUnitInterval`. -/
theorem cubeSignToUnitInterval_def (ε : CubeSign) :
    cubeSignToUnitInterval ε = match ε with | .neg => 0 | .pos => 1 := by rfl

@[simp, grind =] theorem cubeSignToUnitInterval_neg : cubeSignToUnitInterval .neg = 0 := by rfl

@[simp, grind =] theorem cubeSignToUnitInterval_pos : cubeSignToUnitInterval .pos = 1 := by rfl

@[simp, grind =] theorem cubeSignToUnitInterval_opp (ε : CubeSign) :
    cubeSignToUnitInterval ε.opp = unitInterval.symm (cubeSignToUnitInterval ε) := by
  cases ε <;> ext <;> simp

/-- Orientation-preserving affine homeomorphism $I = [0, 1] \simeq_{\mathrm{top}} [-1, 1]$
given by $t \mapsto 2t - 1$ with inverse $s \mapsto (s + 1) / 2$. -/
def unitIntervalToSigned : I ≃ₜ Icc (-1 : ℝ) 1 where
  toFun t := ⟨2 * (t : ℝ) - 1, by linarith [t.2.1], by linarith [t.2.2]⟩
  invFun s := ⟨((s : ℝ) + 1) / 2, by linarith [s.2.1], by linarith [s.2.2]⟩
  left_inv t := by ext; dsimp; linarith
  right_inv s := by ext; dsimp; linarith
  continuous_toFun :=
    ((continuous_const.mul continuous_subtype_val).sub continuous_const).subtype_mk _
  continuous_invFun :=
    ((continuous_subtype_val.add continuous_const).div_const 2).subtype_mk _

@[simp, grind =] theorem unitIntervalToSigned_coe (t : I) :
    ((unitIntervalToSigned t : Icc (-1 : ℝ) 1) : ℝ) = 2 * (t : ℝ) - 1 := by rfl

@[simp, grind =] theorem unitIntervalToSigned_symm_coe (s : Icc (-1 : ℝ) 1) :
    ((unitIntervalToSigned.symm s : I) : ℝ) = ((s : ℝ) + 1) / 2 := by rfl

@[simp, grind =] theorem unitIntervalToSigned_zero :
    unitIntervalToSigned 0 = ⟨-1, by norm_num, by norm_num⟩ := by ext; simp

@[simp, grind =] theorem unitIntervalToSigned_one :
    unitIntervalToSigned 1 = ⟨1, by norm_num, by norm_num⟩ := by ext; simp; norm_num

@[simp, grind =] theorem unitIntervalToSigned_cubeSignToUnitInterval (ε : CubeSign) :
    unitIntervalToSigned (cubeSignToUnitInterval ε) = ⟨signReal ε, signReal_mem_Icc ε⟩ := by
  cases ε <;> ext <;> simp

@[simp, grind =] theorem unitIntervalToSigned_symm_signReal (ε : CubeSign) :
    unitIntervalToSigned.symm ⟨signReal ε, signReal_mem_Icc ε⟩ = cubeSignToUnitInterval ε := by
  rw [← unitIntervalToSigned_cubeSignToUnitInterval ε, Homeomorph.symm_apply_apply]

/-- Coordinatewise affine homeomorphism $[0, 1]^n \simeq_{\mathrm{top}} [-1, 1]^n$. -/
def unitCubeHomeomorph (n : ℕ) : (Fin n → I) ≃ₜ UnitCube n :=
  Homeomorph.piCongrRight fun _ ↦ unitIntervalToSigned

@[simp, grind =] theorem unitCubeHomeomorph_apply {n : ℕ} (x : Fin n → I) (j : Fin n) :
    unitCubeHomeomorph n x j = unitIntervalToSigned (x j) := by rfl

@[simp, grind =] theorem unitCubeHomeomorph_symm_apply {n : ℕ} (x : UnitCube n) (j : Fin n) :
    (unitCubeHomeomorph n).symm x j = unitIntervalToSigned.symm (x j) := by rfl

/-- `unitCubeHomeomorph` intertwines `[0, 1]`-cube face insertions with `[-1, 1]`-cube
`cubeInsert`. -/
theorem unitCubeHomeomorph_insertNth {n : ℕ} (i : Fin (n + 1)) (ε : CubeSign) (x : Fin n → I) :
    unitCubeHomeomorph (n + 1) (i.insertNth (cubeSignToUnitInterval ε) x) =
      cubeInsert i ε (unitCubeHomeomorph n x) := by
  ext k : 1; rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩ <;> simp

/-- `unitCubeHomeomorph` intertwines `Fin.removeNth` with `cubeProj`. -/
theorem cubeProj_unitCubeHomeomorph {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 1) → I) :
    cubeProj i (unitCubeHomeomorph (n + 1) x) = unitCubeHomeomorph n (Fin.removeNth i x) := by
  ext j : 1; simp [Fin.removeNth]

/-- Degreewise bijection between `TauCeti.SingularCube X n` (maps $[0, 1]^n \to X$) and
`(singularCubicalSet X).obj n` (maps $[-1, 1]^n \to X$). -/
def singularCubeEquivKanObj (X : Type u) [TopologicalSpace X] (n : ℕ) :
    SingularCube X n ≃ (singularCubicalSet X).obj n where
  toFun c := c.comp ⟨(unitCubeHomeomorph n).symm, (unitCubeHomeomorph n).symm.continuous⟩
  invFun s := ContinuousMap.comp s ⟨unitCubeHomeomorph n, (unitCubeHomeomorph n).continuous⟩
  left_inv c := by ext x; simp
  right_inv := fun (s : C(UnitCube n, X)) ↦ ContinuousMap.ext fun x ↦ by simp

@[simp, grind =] theorem singularCubeEquivKanObj_apply {X : Type u} [TopologicalSpace X] {n : ℕ}
    (c : SingularCube X n) (y : UnitCube n) :
    DFunLike.coe (F := C(UnitCube n, X)) (singularCubeEquivKanObj X n c) y =
      c ((unitCubeHomeomorph n).symm y) := by rfl

@[simp, grind =] theorem singularCubeEquivKanObj_symm_apply {X : Type u} [TopologicalSpace X]
    {n : ℕ} (s : C(UnitCube n, X)) (x : Fin n → I) :
    (singularCubeEquivKanObj X n).symm s x = s (unitCubeHomeomorph n x) := by rfl

/-- `singularCubeEquivKanObj` intertwines `SingularCube.face` with `singularCubicalSet.face`. -/
theorem singularCubeEquivKanObj_face {X : Type u} [TopologicalSpace X] {n : ℕ}
    (i : Fin (n + 1)) (ε : CubeSign) (c : SingularCube X (n + 1)) :
    singularCubeEquivKanObj X n (SingularCube.face i (cubeSignToUnitInterval ε) c) =
      (singularCubicalSet X).face i ε (singularCubeEquivKanObj X (n + 1) c) := by
  refine ContinuousMap.ext fun y ↦ ?_
  change (SingularCube.face i (cubeSignToUnitInterval ε) c) ((unitCubeHomeomorph n).symm y) =
    c ((unitCubeHomeomorph (n + 1)).symm (cubeInsert i ε y))
  rw [SingularCube.face_apply]; congr 1; apply (unitCubeHomeomorph (n + 1)).injective
  rw [unitCubeHomeomorph_insertNth, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

/-- `singularCubeEquivKanObj` intertwines `SingularCube.degeneracy` with
`singularCubicalSet.degen`. -/
theorem singularCubeEquivKanObj_degen {X : Type u} [TopologicalSpace X] {n : ℕ}
    (i : Fin (n + 1)) (c : SingularCube X n) :
    singularCubeEquivKanObj X (n + 1) (SingularCube.degeneracy c i) =
      (singularCubicalSet X).degen i (singularCubeEquivKanObj X n c) := by
  refine ContinuousMap.ext fun y ↦ ?_
  change (c.degeneracy i) ((unitCubeHomeomorph (n + 1)).symm y) =
    c ((unitCubeHomeomorph n).symm (cubeProj i y))
  rw [SingularCube.degeneracy_apply]; congr 1; apply (unitCubeHomeomorph n).injective
  rw [← cubeProj_unitCubeHomeomorph, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

/-- `singularCubeEquivKanObj` intertwines postcomposition by continuous maps with `singularMap`. -/
theorem singularCubeEquivKanObj_comp {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {n : ℕ} (c : SingularCube X n) :
    singularCubeEquivKanObj Y n (f.comp c) =
      (singularMap f).app n (singularCubeEquivKanObj X n c) := by rfl

/-- `singularCubeEquivKanObj` intertwines `SingularCube.cast` along dimension equalities. -/
theorem singularCubeEquivKanObj_cast {X : Type u} [TopologicalSpace X] {n m : ℕ} (h : n = m)
    (c : SingularCube X n) :
    singularCubeEquivKanObj X m (SingularCube.cast h c) =
      h ▸ singularCubeEquivKanObj X n c := by subst h; simp

/-- The `KanCubicalSet` built directly from `TauCeti.SingularCube X` (on $[0, 1]^n$), with
faces at $0$ (`.neg`) and $1$ (`.pos`) and degeneracies `SingularCube.degeneracy`. -/
@[expose] def tauCetiSingularCubicalSet (X : Type u) [TopologicalSpace X] : KanCubicalSet.{u} where
  obj n := SingularCube X n
  face i ε c := SingularCube.face i (cubeSignToUnitInterval ε) c
  degen i c := SingularCube.degeneracy c i
  face_face_le hij ε₁ ε₂ _ := (singularCubeEquivKanObj X _).injective <| by
    simp only [singularCubeEquivKanObj_face]; exact (singularCubicalSet X).face_face_le hij ε₁ ε₂ _
  degen_degen_le hij _ := (singularCubeEquivKanObj X _).injective <| by
    simp only [singularCubeEquivKanObj_degen]; exact (singularCubicalSet X).degen_degen_le hij _
  face_degen_lt hij ε _ := (singularCubeEquivKanObj X _).injective <| by
    simp only [singularCubeEquivKanObj_face, singularCubeEquivKanObj_degen]
    exact (singularCubicalSet X).face_degen_lt hij ε _
  face_degen_self i ε c := SingularCube.face_degeneracy_self c i (cubeSignToUnitInterval ε)
  face_degen_gt hji ε _ := (singularCubeEquivKanObj X _).injective <| by
    simp only [singularCubeEquivKanObj_face, singularCubeEquivKanObj_degen]
    exact (singularCubicalSet X).face_degen_gt hji ε _

@[simp, grind =] theorem tauCetiSingularCubicalSet_obj (X : Type u) [TopologicalSpace X]
    (n : ℕ) : (tauCetiSingularCubicalSet X).obj n = SingularCube X n := rfl

@[simp, grind =] theorem tauCetiSingularCubicalSet_face {X : Type u} [TopologicalSpace X] {n : ℕ}
    (i : Fin (n + 1)) (ε : CubeSign) (c : SingularCube X (n + 1)) :
    (tauCetiSingularCubicalSet X).face i ε c =
      SingularCube.face i (cubeSignToUnitInterval ε) c := rfl

@[simp, grind =] theorem tauCetiSingularCubicalSet_degen {X : Type u} [TopologicalSpace X] {n : ℕ}
    (i : Fin (n + 1)) (c : SingularCube X n) :
    (tauCetiSingularCubicalSet X).degen i c = SingularCube.degeneracy c i := rfl

/-- Canonical categorical isomorphism between `tauCetiSingularCubicalSet X` (on $[0, 1]^n$) and
`KanCubicalSet.singularCubicalSet X` (on $[-1, 1]^n$). -/
def tauCetiSingularIsoKan (X : Type u) [TopologicalSpace X] :
    tauCetiSingularCubicalSet X ≅ singularCubicalSet X where
  hom := { app := fun n ↦ singularCubeEquivKanObj X n
           map_face := fun i ε c ↦ singularCubeEquivKanObj_face i ε c
           map_degen := fun i c ↦ singularCubeEquivKanObj_degen i c }
  inv := { app := fun n ↦ (singularCubeEquivKanObj X n).symm
           map_face := fun _ _ _ ↦ (singularCubeEquivKanObj X _).injective <| by
             simp [singularCubeEquivKanObj_face]
           map_degen := fun _ _ ↦ (singularCubeEquivKanObj X _).injective <| by
             simp [singularCubeEquivKanObj_degen] }
  hom_inv_id := KanCubicalSet.Hom.ext (funext fun _ ↦ funext (Equiv.symm_apply_apply _))
  inv_hom_id := KanCubicalSet.Hom.ext (funext fun _ ↦ funext (Equiv.apply_symm_apply _))

@[simp, grind =] theorem tauCetiSingularIsoKan_hom_app {X : Type u} [TopologicalSpace X] (n : ℕ)
    (c : SingularCube X n) :
    (tauCetiSingularIsoKan X).hom.app n c = singularCubeEquivKanObj X n c := by rfl

@[simp, grind =] theorem tauCetiSingularIsoKan_inv_app {X : Type u} [TopologicalSpace X] (n : ℕ)
    (s : (singularCubicalSet X).obj n) :
    (tauCetiSingularIsoKan X).inv.app n s = (singularCubeEquivKanObj X n).symm s := by rfl

/-! ### 2. Unnormalized Cubical Chains on Abstract `KanCubicalSet`s and `∂ ∘ ∂ = 0` -/

/-- Unnormalized cubical $n$-chains $C_n(K_\bullet; R) = R[K_n]$ of an arbitrary cubical set
$K_\bullet$ with coefficients in a semiring $R$. -/
abbrev KanCubicalChain (K : KanCubicalSet.{u}) (R : Type v) [Semiring R] (n : ℕ) :
    Type (max u v) := K.obj n →₀ R

/-- Ring sign associated to a cubical face polarity (`.neg ↦ +1`, `.pos ↦ -1`). -/
def cubeSignRingSign (R : Type v) [Ring R] : CubeSign → R | .neg => 1 | .pos => -1

@[simp, grind =] theorem cubeSignRingSign_neg (R : Type v) [Ring R] :
    cubeSignRingSign R .neg = 1 := by rfl

@[simp, grind =] theorem cubeSignRingSign_pos (R : Type v) [Ring R] :
    cubeSignRingSign R .pos = -1 := by rfl

@[simp, grind =] theorem cubeSignRingSign_opp (R : Type v) [Ring R] (ε : CubeSign) :
    cubeSignRingSign R ε.opp = -cubeSignRingSign R ε := by cases ε <;> simp

@[simp, grind =] theorem cubeSignRingSign_sq (R : Type v) [Ring R] (ε : CubeSign) :
    cubeSignRingSign R ε * cubeSignRingSign R ε = 1 := by cases ε <;> simp

/-- Alternating cubical boundary of a single $(n + 1)$-cube $x \in K_{n+1}$:
$\partial x = \sum_{i = 0}^{n} (-1)^i (\partial_i^- x - \partial_i^+ x)$. -/
def kanBoundaryCube (K : KanCubicalSet.{u}) (R : Type v) [Ring R] {n : ℕ} (x : K.obj (n + 1)) :
    KanCubicalChain K R n :=
  ∑ i : Fin (n + 1), (-1 : R) ^ (i : ℕ) •
    (single (K.face i .neg x) 1 - single (K.face i .pos x) 1)

/-- Definitional unfolding of `kanBoundaryCube`. -/
theorem kanBoundaryCube_def (K : KanCubicalSet.{u}) (R : Type v) [Ring R] {n : ℕ}
    (x : K.obj (n + 1)) :
    kanBoundaryCube K R x = ∑ i : Fin (n + 1), (-1 : R) ^ (i : ℕ) •
      (single (K.face i .neg x) 1 - single (K.face i .pos x) 1) := by rfl

/-- Polarity-indexed sum representation of `kanBoundaryCube`. -/
theorem kanBoundaryCube_eq_sum_cubeSign (K : KanCubicalSet.{u}) (R : Type v) [Ring R] {n : ℕ}
    (x : K.obj (n + 1)) :
    kanBoundaryCube K R x = ∑ i : Fin (n + 1), ∑ ε : CubeSign,
      ((-1 : R) ^ (i : ℕ) * cubeSignRingSign R ε) • single (K.face i ε x) 1 := by
  rw [kanBoundaryCube_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (Finset.univ : Finset CubeSign) = {.neg, .pos} from rfl, Finset.sum_pair (by decide)]
  simp [sub_eq_add_neg]

/-- Boundary $R$-linear map $\partial_n : C_{n+1}(K_\bullet; R) \to C_n(K_\bullet; R)$ on an
arbitrary cubical set $K_\bullet$. -/
def kanBoundary (K : KanCubicalSet.{u}) (R : Type v) [Ring R] (n : ℕ) :
    KanCubicalChain K R (n + 1) →ₗ[R] KanCubicalChain K R n :=
  linearCombination R (kanBoundaryCube K R)

theorem kanBoundary_single_one (K : KanCubicalSet.{u}) (R : Type v) [Ring R] {n : ℕ}
    (x : K.obj (n + 1)) : kanBoundary K R n (single x 1) = kanBoundaryCube K R x := by
  rw [kanBoundary, linearCombination_single, one_smul]

@[simp] theorem kanBoundary_single (K : KanCubicalSet.{u}) (R : Type v) [Ring R] {n : ℕ}
    (x : K.obj (n + 1)) (a : R) :
    kanBoundary K R n (single x a) = ∑ i : Fin (n + 1), (-1 : R) ^ (i : ℕ) •
      (single (K.face i .neg x) a - single (K.face i .pos x) a) := by
  have hc : ∀ i : ℕ, a * (-1 : R) ^ i = (-1) ^ i * a :=
    fun i ↦ ((Commute.neg_one_right a).pow_right i).eq
  simp only [kanBoundary, linearCombination_single, kanBoundaryCube, Finset.smul_sum, smul_sub,
    smul_single, smul_eq_mul, mul_one, hc]

private lemma face_face_succAbove_predAbove (K : KanCubicalSet.{u}) {n : ℕ}
    (i : Fin (n + 2)) (j : Fin (n + 1)) (ε₁ ε₂ : CubeSign) (x : K.obj (n + 2)) :
    K.face j ε₂ (K.face i ε₁ x) =
      K.face (j.predAbove i) ε₁ (K.face (i.succAbove j) ε₂ x) := by
  by_cases hij : j.castSucc < i
  · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr (lt_of_le_of_lt (Fin.zero_le _) hij).ne'
    have hle := Fin.castSucc_lt_succ_iff.mp hij
    rw [Fin.succAbove_succ_of_le i' j hle, Fin.predAbove_of_castSucc_lt j i'.succ hij,
      Fin.pred_succ]; exact K.face_face_le hle ε₂ ε₁ x
  · obtain ⟨i', rfl⟩ : ∃ i' : Fin (n + 1), i = i'.castSucc :=
      ⟨⟨i.val, lt_of_le_of_lt (not_lt.mp hij) j.isLt⟩, Fin.ext rfl⟩
    have hle : i' ≤ j := not_lt.mp hij
    rw [Fin.succAbove_castSucc_of_le i' j hle,
      Fin.predAbove_of_le_castSucc j i'.castSucc (Fin.castSucc_le_castSucc_iff.mpr hle),
      Fin.castPred_castSucc]; exact (K.face_face_le hle ε₁ ε₂ x).symm

/-- **Cubical boundary squares to zero**: for every `KanCubicalSet` $K_\bullet$ and ring $R$,
$\partial_n \circ \partial_{n+1} = 0$ on unnormalized cubical chains. -/
theorem cubeSign_faceBoundary_sq_zero (K : KanCubicalSet.{u}) (R : Type v) [Ring R] (n : ℕ) :
    kanBoundary K R n ∘ₗ kanBoundary K R (n + 1) = 0 := by
  refine lhom_ext' fun x ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, lsingle_apply, LinearMap.zero_apply,
    kanBoundary_single, map_sum, map_smul, map_sub, ← Finset.sum_sub_distrib, Finset.smul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun p _ ↦ CubicalChain.faceSwap p) (fun ⟨i, j⟩ _ ↦ ?_)
    (fun p _ _ ↦ CubicalChain.faceSwap_ne p) (fun _ _ ↦ Finset.mem_univ _)
    (fun p _ ↦ CubicalChain.faceSwap_faceSwap p)
  simp only [CubicalChain.faceSwap_def, ← face_face_succAbove_predAbove, smul_sub, smul_smul,
    ← pow_add, Fin.neg_one_pow_succAbove_add_predAbove, neg_smul]; abel

/-- Functorial pushforward on cubical chains induced by a cubical map `f : Hom K L`. -/
def kanChainMap (R : Type v) [Semiring R] {K : KanCubicalSet.{u}} {L : KanCubicalSet.{w}}
    (f : KanCubicalSet.Hom K L) (n : ℕ) :
    KanCubicalChain K R n →ₗ[R] KanCubicalChain L R n := lmapDomain R R (f.app n)

@[simp, grind =] theorem kanChainMap_single (R : Type v) [Semiring R] {K : KanCubicalSet.{u}}
    {L : KanCubicalSet.{w}} (f : KanCubicalSet.Hom K L) {n : ℕ} (x : K.obj n) (a : R) :
    kanChainMap R f n (single x a) = single (f.app n x) a := by
  rw [kanChainMap, lmapDomain_apply, mapDomain_single]

@[simp, grind =] theorem kanChainMap_id (R : Type v) [Semiring R] (K : KanCubicalSet.{u})
    (n : ℕ) : kanChainMap R (𝟙 K) n = LinearMap.id :=
  lhom_ext' fun _ ↦ LinearMap.ext_ring (by simp)

theorem kanChainMap_comp (R : Type v) [Semiring R] {K L M : KanCubicalSet.{u}}
    (f : K ⟶ L) (g : L ⟶ M) (n : ℕ) :
    kanChainMap R (f ≫ g) n = kanChainMap R g n ∘ₗ kanChainMap R f n :=
  lhom_ext' fun _ ↦ LinearMap.ext_ring (by simp)

/-- Pushforward of cubical chains along a cubical map commutes with `kanBoundary`. -/
theorem kanChainMap_boundary (R : Type v) [Ring R] {K : KanCubicalSet.{u}}
    {L : KanCubicalSet.{w}} (f : KanCubicalSet.Hom K L) (n : ℕ) :
    kanChainMap R f n ∘ₗ kanBoundary K R n = kanBoundary L R n ∘ₗ kanChainMap R f (n + 1) :=
  lhom_ext' fun _ ↦ LinearMap.ext_ring (by simp [f.map_face])

/-- The unnormalized cubical chain complex of a `KanCubicalSet` $K_\bullet$ with coefficients in
a ring $R$, as an object of `ChainComplex (ModuleCat R) ℕ`. -/
@[expose] def kanChainComplex (K : KanCubicalSet.{u}) (R : Type v) [Ring R] :
    ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of R (KanCubicalChain K R n))
    (fun n ↦ ModuleCat.ofHom (kanBoundary K R n)) fun n ↦ by
      rw [← ModuleCat.ofHom_comp, cubeSign_faceBoundary_sq_zero]; rfl

@[simp, grind =] theorem kanChainComplex_X (K : KanCubicalSet.{u}) (R : Type v) [Ring R]
    (n : ℕ) : (kanChainComplex K R).X n = ModuleCat.of R (KanCubicalChain K R n) := rfl

@[simp, grind =] theorem kanChainComplex_d (K : KanCubicalSet.{u}) (R : Type v) [Ring R]
    (n : ℕ) : (kanChainComplex K R).d (n + 1) n = ModuleCat.ofHom (kanBoundary K R n) := by
  simp [kanChainComplex]

/-- Chain map on `kanChainComplex` induced by a morphism `f : K ⟶ L` of `KanCubicalSet`s. -/
def kanChainComplexMap (R : Type v) [Ring R] {K L : KanCubicalSet.{u}} (f : K ⟶ L) :
    kanChainComplex K R ⟶ kanChainComplex L R :=
  ChainComplex.ofHom (fun n ↦ ModuleCat.ofHom (kanChainMap R f n)) fun n ↦ by
    simp only [kanChainComplex, ChainComplex.of_d, ← ModuleCat.ofHom_comp, kanChainMap_boundary]

@[simp, grind =] theorem kanChainComplexMap_f (R : Type v) [Ring R] {K L : KanCubicalSet.{u}}
    (f : K ⟶ L) (n : ℕ) :
    (kanChainComplexMap R f).f n = ModuleCat.ofHom (kanChainMap R f n) := by rfl

@[simp, grind =] theorem kanChainComplexMap_id (R : Type v) [Ring R] (K : KanCubicalSet.{u}) :
    kanChainComplexMap R (𝟙 K) = 𝟙 (kanChainComplex K R) := by
  ext n : 1; simp only [kanChainComplexMap_f, kanChainMap_id, HomologicalComplex.id_f]; rfl

@[simp, grind =] theorem kanChainComplexMap_comp (R : Type v) [Ring R] {K L M : KanCubicalSet.{u}}
    (f : K ⟶ L) (g : L ⟶ M) :
    kanChainComplexMap R (f ≫ g) = kanChainComplexMap R f ≫ kanChainComplexMap R g := by
  ext n : 1; simp only [kanChainComplexMap_f, HomologicalComplex.comp_f, kanChainMap_comp,
    ModuleCat.ofHom_comp]; rfl

/-- Canonical $R$-linear equivalence between `KanCubicalChain (singularCubicalSet X) R n` and
`TauCeti.CubicalChain X R n`. -/
def singularKanChainEquiv (X : Type u) [TopologicalSpace X] (R : Type v) [Semiring R] (n : ℕ) :
    KanCubicalChain (singularCubicalSet X) R n ≃ₗ[R] CubicalChain X R n :=
  Finsupp.domLCongr (singularCubeEquivKanObj X n).symm

@[simp, grind =] theorem singularKanChainEquiv_single {X : Type u} [TopologicalSpace X]
    (R : Type v) [Semiring R] {n : ℕ} (s : (singularCubicalSet X).obj n) (a : R) :
    singularKanChainEquiv X R n (single s a) =
      single ((singularCubeEquivKanObj X n).symm s) a := by simp [singularKanChainEquiv]

@[simp, grind =] theorem singularKanChainEquiv_symm_single {X : Type u} [TopologicalSpace X]
    (R : Type v) [Semiring R] {n : ℕ} (c : SingularCube X n) (a : R) :
    (singularKanChainEquiv X R n).symm (single c a) =
      single (singularCubeEquivKanObj X n c) a := by simp [singularKanChainEquiv]

/-- `singularKanChainEquiv` sends `kanBoundaryCube` on `singularCubicalSet X` directly to
`TauCeti.CubicalChain.boundaryCube`. -/
theorem singularKanChainEquiv_boundaryCube {X : Type u} [TopologicalSpace X] (R : Type v) [Ring R]
    {n : ℕ} (c : SingularCube X (n + 1)) :
    singularKanChainEquiv X R n
        (kanBoundaryCube (singularCubicalSet X) R (singularCubeEquivKanObj X (n + 1) c)) =
      CubicalChain.boundaryCube R c := by
  rw [kanBoundaryCube_def, CubicalChain.boundaryCube_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_sub, singularKanChainEquiv_single, singularKanChainEquiv_single,
    ← singularCubeEquivKanObj_face i .neg c, ← singularCubeEquivKanObj_face i .pos c,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]; rfl

/-- `singularKanChainEquiv` intertwines `kanBoundary` with `TauCeti.CubicalChain.boundary`. -/
theorem singularKanChainEquiv_boundary (X : Type u) [TopologicalSpace X] (R : Type v) [Ring R]
    (n : ℕ) :
    (singularKanChainEquiv X R n).toLinearMap ∘ₗ kanBoundary (singularCubicalSet X) R n =
      CubicalChain.boundary X R n ∘ₗ (singularKanChainEquiv X R (n + 1)).toLinearMap := by
  refine lhom_ext' fun s ↦ LinearMap.ext_ring ?_
  obtain ⟨c, rfl⟩ := (singularCubeEquivKanObj X (n + 1)).surjective s
  simp only [LinearMap.coe_comp, Function.comp_apply, lsingle_apply, LinearEquiv.coe_coe,
    kanBoundary_single_one, singularKanChainEquiv_boundaryCube, singularKanChainEquiv_single,
    Equiv.symm_apply_apply, CubicalChain.boundary_single_one]

/-- Every cubical map $f_\bullet : S_\bullet(X) \to S_\bullet(Y)$ induces an $R$-linear map on
`TauCeti.CubicalChain` via `singularKanChainEquiv`. -/
def kanCubicalToCubicalChainMap (R : Type v) [Semiring R]
    {X : Type u} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (f : KanCubicalSet.Hom (singularCubicalSet X) (singularCubicalSet Y)) (n : ℕ) :
    CubicalChain X R n →ₗ[R] CubicalChain Y R n :=
  (singularKanChainEquiv Y R n).toLinearMap ∘ₗ kanChainMap R f n ∘ₗ
    (singularKanChainEquiv X R n).symm.toLinearMap

@[simp, grind =] theorem kanCubicalToCubicalChainMap_single (R : Type v) [Semiring R]
    {X : Type u} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (f : KanCubicalSet.Hom (singularCubicalSet X) (singularCubicalSet Y))
    {n : ℕ} (c : SingularCube X n) (a : R) :
    kanCubicalToCubicalChainMap R f n (single c a) =
      single ((singularCubeEquivKanObj Y n).symm (f.app n (singularCubeEquivKanObj X n c))) a := by
  simp [kanCubicalToCubicalChainMap]

/-- On `singularMap g` for a continuous map $g : X \to Y$, `kanCubicalToCubicalChainMap`
recovers `TauCeti.CubicalChain.map R g n` identically. -/
@[simp, grind =] theorem kanCubicalToCubicalChainMap_singularMap (R : Type v) [Semiring R]
    {X : Type u} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) (n : ℕ) :
    kanCubicalToCubicalChainMap R (singularMap g) n = CubicalChain.map R g n := by
  refine lhom_ext' fun _ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, lsingle_apply,
    kanCubicalToCubicalChainMap_single, ← singularCubeEquivKanObj_comp, Equiv.symm_apply_apply,
    CubicalChain.map_single]

@[simp, grind =] theorem kanCubicalToCubicalChainMap_id (R : Type v) [Semiring R]
    (X : Type u) [TopologicalSpace X] (n : ℕ) :
    kanCubicalToCubicalChainMap R (𝟙 (singularCubicalSet X)) n = LinearMap.id :=
  lhom_ext' fun _ ↦ LinearMap.ext_ring (by simp)

theorem kanCubicalToCubicalChainMap_comp (R : Type v) [Semiring R]
    {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : singularCubicalSet X ⟶ singularCubicalSet Y)
    (g : singularCubicalSet Y ⟶ singularCubicalSet Z) (n : ℕ) :
    kanCubicalToCubicalChainMap R (f ≫ g) n =
      kanCubicalToCubicalChainMap R g n ∘ₗ kanCubicalToCubicalChainMap R f n :=
  lhom_ext' fun _ ↦ LinearMap.ext_ring (by simp)

/-- `kanCubicalToCubicalChainMap` is a chain map with respect to `TauCeti.CubicalChain.boundary`.
-/
theorem kanCubicalToCubicalChainMap_boundary (R : Type v) [Ring R]
    {X : Type u} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (f : KanCubicalSet.Hom (singularCubicalSet X) (singularCubicalSet Y)) (n : ℕ) :
    kanCubicalToCubicalChainMap R f n ∘ₗ CubicalChain.boundary X R n =
      CubicalChain.boundary Y R n ∘ₗ kanCubicalToCubicalChainMap R f (n + 1) := by
  refine lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, lsingle_apply, kanCubicalToCubicalChainMap,
    LinearEquiv.coe_coe]
  let z := (singularKanChainEquiv X R (n + 1)).symm (single c 1)
  have h1 := LinearMap.congr_fun (singularKanChainEquiv_boundary X R n) z
  have h2 := LinearMap.congr_fun (kanChainMap_boundary R f n) z
  have h3 := LinearMap.congr_fun (singularKanChainEquiv_boundary Y R n) (kanChainMap R f (n + 1) z)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, z,
    LinearEquiv.apply_symm_apply] at h1 h2 h3
  rw [← h1, LinearEquiv.symm_apply_apply, h2, h3]

/-- `kanCubicalToCubicalChainMap` commutes with dimension reindexing `TauCeti.CubicalChain.cast`.
-/
theorem kanCubicalToCubicalChainMap_cast (R : Type v) [Semiring R]
    {X : Type u} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (f : KanCubicalSet.Hom (singularCubicalSet X) (singularCubicalSet Y))
    {n m : ℕ} (h : n = m) (z : CubicalChain X R n) :
    kanCubicalToCubicalChainMap R f m (CubicalChain.cast R h z) =
      CubicalChain.cast R h (kanCubicalToCubicalChainMap R f n z) := by subst h; simp

/-! ### 3. Chain Homotopy Invariance under `KanCubicalSet.CubicalHomotopyRel` -/

/-- The prism chain homotopy operator $s_n : C_n(K_\bullet; R) \to C_{n+1}(L_\bullet; R)$
induced by a relative cubical homotopy $H_\bullet : K_\bullet \to P_\bullet L$. -/
def kanHomotopyPrism (R : Type v) [Ring R] {K L : KanCubicalSet.{u}}
    {A : SubcubicalSet K} {f g : K ⟶ L} (H : CubicalHomotopyRel A f g) (n : ℕ) :
    KanCubicalChain K R n →ₗ[R] KanCubicalChain L R (n + 1) := lmapDomain R R (H.hom.app n)

@[simp, grind =] theorem kanHomotopyPrism_single (R : Type v) [Ring R] {K L : KanCubicalSet.{u}}
    {A : SubcubicalSet K} {f g : K ⟶ L} (H : CubicalHomotopyRel A f g)
    {n : ℕ} (x : K.obj n) (a : R) :
    kanHomotopyPrism R H n (single x a) = single (H.hom.app n x : L.obj (n + 1)) a := by
  let h : K.obj n → L.obj (n + 1) := H.hom.app n
  change lmapDomain R R h (single x a) = single (h x) a; rw [lmapDomain_apply, mapDomain_single]

/-- Stationarity on $A_\bullet$: for every cube $x \in A_n$, the homotopy prism $H_n(x)$ is the
$0$-degenerate cube $\sigma_0(f_n(x))$. -/
theorem kanHomotopyPrism_stationary_of_mem {K L : KanCubicalSet.{u}}
    {A : SubcubicalSet K} {f g : K ⟶ L} (H : CubicalHomotopyRel A f g)
    {n : ℕ} {x : K.obj n} (hx : x ∈ A.carrier n) :
    H.hom.app n x = L.degen 0 (f.app n x) :=
  congrArg (fun k : Hom A.toKanCubicalSet (shiftedPathCubicalSet L) ↦ k.app n ⟨x, hx⟩) H.stationary

/-- Degree-$0$ prism homotopy identity: $\partial_0 \circ s_0 = f_0 - g_0$. -/
theorem kanBoundary_comp_kanHomotopyPrism_zero (R : Type v) [Ring R] {K L : KanCubicalSet.{u}}
    {A : SubcubicalSet K} {f g : K ⟶ L} (H : CubicalHomotopyRel A f g) :
    kanBoundary L R 0 ∘ₗ kanHomotopyPrism R H 0 = kanChainMap R f 0 - kanChainMap R g 0 := by
  refine lhom_ext' fun x ↦ LinearMap.ext_ring ?_
  let y : L.obj 1 := H.hom.app 0 x
  have hn : L.face 0 .neg y = f.app 0 x := congrArg (fun k : Hom K L ↦ k.app 0 x) H.eval_neg
  have hp : L.face 0 .pos y = g.app 0 x := congrArg (fun k : Hom K L ↦ k.app 0 x) H.eval_pos
  change kanBoundary L R 0 (kanHomotopyPrism R H 0 (single x 1)) =
    kanChainMap R f 0 (single x 1) - kanChainMap R g 0 (single x 1)
  rw [kanHomotopyPrism_single]; change kanBoundary L R 0 (single y 1) = _
  rw [kanBoundary_single, kanChainMap_single, kanChainMap_single, Fin.sum_univ_one]; simp [hn, hp]

/-- Positive-degree prism homotopy identity:
$\partial_{n+1} \circ s_{n+1} + s_n \circ \partial_n = f_{n+1} - g_{n+1}$. -/
theorem kanBoundary_comp_kanHomotopyPrism_succ (R : Type v) [Ring R] {K L : KanCubicalSet.{u}}
    {A : SubcubicalSet K} {f g : K ⟶ L} (H : CubicalHomotopyRel A f g) (n : ℕ) :
    kanBoundary L R (n + 1) ∘ₗ kanHomotopyPrism R H (n + 1) +
        kanHomotopyPrism R H n ∘ₗ kanBoundary K R n =
      kanChainMap R f (n + 1) - kanChainMap R g (n + 1) := by
  refine lhom_ext' fun x ↦ LinearMap.ext_ring ?_
  let y : L.obj (n + 2) := H.hom.app (n + 1) x
  have hn : L.face 0 .neg y = f.app (n + 1) x := congrArg (fun k : Hom K L ↦ k.app _ x) H.eval_neg
  have hp : L.face 0 .pos y = g.app (n + 1) x := congrArg (fun k : Hom K L ↦ k.app _ x) H.eval_pos
  have hf : ∀ (i : Fin (n + 1)) (ε : CubeSign),
      L.face i.succ ε y = (H.hom.app n (K.face i ε x) : L.obj (n + 1)) :=
    fun i ε ↦ (H.hom.map_face i ε x).symm
  change kanBoundary L R (n + 1) (kanHomotopyPrism R H (n + 1) (single x 1)) +
      kanHomotopyPrism R H n (kanBoundary K R n (single x 1)) =
    kanChainMap R f (n + 1) (single x 1) - kanChainMap R g (n + 1) (single x 1)
  rw [kanHomotopyPrism_single]; change kanBoundary L R (n + 1) (single y 1) + _ = _
  simp only [kanBoundary_single, kanChainMap_single, map_sum, map_smul, map_sub,
    kanHomotopyPrism_single]; rw [Fin.sum_univ_succ]
  have hs : (∑ i : Fin (n + 1), (-1 : R) ^ (i.succ : ℕ) •
      (single (L.face i.succ .neg y) (1 : R) - single (L.face i.succ .pos y) (1 : R))) =
      -∑ i : Fin (n + 1), (-1 : R) ^ (i : ℕ) •
        (single (H.hom.app n (K.face i .neg x) : L.obj (n + 1)) (1 : R) -
          single (H.hom.app n (K.face i .pos x) : L.obj (n + 1)) (1 : R)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hf, hf, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]; rfl
  simp only [Fin.val_zero, pow_zero, one_smul, hn, hp, hs]; exact neg_add_cancel_right _ _

/-- Every relative cubical homotopy `H : CubicalHomotopyRel A f g` induces a categorical chain
homotopy between `kanChainComplexMap R f` and `kanChainComplexMap R g`. -/
def cubicalHomotopyRelChainHomotopy (R : Type v) [Ring R] {K L : KanCubicalSet.{u}}
    {A : SubcubicalSet K} {f g : K ⟶ L} (H : CubicalHomotopyRel A f g) :
    Homotopy (kanChainComplexMap R f) (kanChainComplexMap R g) :=
  Homotopy.equivSubZero.symm <|
    Homotopy.mkChainComplex (kanChainComplexMap R f - kanChainComplexMap R g)
      (fun n ↦ ModuleCat.ofHom (kanHomotopyPrism R H n))
      (ModuleCat.hom_ext <| by
        simp only [HomologicalComplex.sub_f_apply, kanChainComplexMap_f, kanChainComplex_d]
        change kanChainMap R f 0 - kanChainMap R g 0 = kanBoundary L R 0 ∘ₗ kanHomotopyPrism R H 0
        exact (kanBoundary_comp_kanHomotopyPrism_zero R H).symm)
      (fun n ↦ ModuleCat.hom_ext <| by
        simp only [HomologicalComplex.sub_f_apply, kanChainComplexMap_f, kanChainComplex_d,
          ModuleCat.hom_add]
        change kanChainMap R f (n + 1) - kanChainMap R g (n + 1) =
          kanHomotopyPrism R H n ∘ₗ kanBoundary K R n +
            kanBoundary L R (n + 1) ∘ₗ kanHomotopyPrism R H (n + 1)
        exact (kanBoundary_comp_kanHomotopyPrism_succ R H n).symm.trans (add_comm _ _))

@[simp, grind =] theorem cubicalHomotopyRelChainHomotopy_hom (R : Type v) [Ring R]
    {K L : KanCubicalSet.{u}} {A : SubcubicalSet K} {f g : K ⟶ L}
    (H : CubicalHomotopyRel A f g) (n : ℕ) :
    (cubicalHomotopyRelChainHomotopy R H).hom n (n + 1) =
      ModuleCat.ofHom (kanHomotopyPrism R H n) := by
  dsimp only [cubicalHomotopyRelChainHomotopy, Homotopy.equivSubZero]
  exact Homotopy.mkChainComplex_hom_succ _ _ _ _ n

/-- Cubically homotopic maps (relative to any cubical subset $A_\bullet$) induce identical maps
on homology of `kanChainComplex` in every degree. -/
theorem cubicalMapHomotopicRel_homologyMap_eq (R : Type v) [Ring R] {K L : KanCubicalSet.{u}}
    {A : SubcubicalSet K} {f g : K ⟶ L} (hfg : CubicalMapHomotopicRel A f g) (n : ℕ) :
    HomologicalComplex.homologyMap (kanChainComplexMap R f) n =
      HomologicalComplex.homologyMap (kanChainComplexMap R g) n := by
  rw [cubicalMapHomotopicRel_def] at hfg; rcases hfg with ⟨H⟩
  exact (cubicalHomotopyRelChainHomotopy R H).homologyMap_eq n

/-! ### 4. Zig-Zag Higher-Homotopy Naturality on `combPi` -/

/-- Canonical bijection $\pi_{n+1}(A_\bullet, a_0) \simeq \pi_{n+1}(X_\bullet, a_0)$ induced by
the weakly equivalent domain inclusion $A_\bullet \hookrightarrow X_\bullet$ of a zig-zag
morphism. -/
def zigZagDomainPiEquiv {X Y : KanCubicalSet.{u}} (z : ZigZagHom X Y)
    (a₀ : z.domain.toKanCubicalSet.obj 0) (n : ℕ) :
    combPi z.domain.toKanCubicalSet a₀ n ≃ combPi X a₀.1 n :=
  Equiv.ofBijective (combPiMap z.domain.subtypeHom a₀ n)
    (z.isWeakEquiv_subtype.bijective_combPiMap a₀ n)

@[simp, grind =] theorem zigZagDomainPiEquiv_apply {X Y : KanCubicalSet.{u}} (z : ZigZagHom X Y)
    (a₀ : z.domain.toKanCubicalSet.obj 0) (n : ℕ) (q : combPi z.domain.toKanCubicalSet a₀ n) :
    zigZagDomainPiEquiv z a₀ n q = combPiMap z.domain.subtypeHom a₀ n q := by rfl

/-- Induced map $\pi_{n+1}(z, a_0) : \pi_{n+1}(X_\bullet, a_0) \to
\pi_{n+1}(Y_\bullet, m_0(a_0))$ on higher combinatorial homotopy sets for a zig-zag morphism
$z = (X_\bullet \xleftarrow{\sim} A_\bullet \xrightarrow{m_\bullet} Y_\bullet)$. -/
def zigZagPiMap {X Y : KanCubicalSet.{u}} (z : ZigZagHom X Y)
    (a₀ : z.domain.toKanCubicalSet.obj 0) (n : ℕ) :
    combPi X a₀.1 n → combPi Y (z.map.app 0 a₀) n :=
  combPiMap z.map a₀ n ∘ (zigZagDomainPiEquiv z a₀ n).symm

/-- Postcomposition of a zig-zag morphism $X_\bullet \dashrightarrow Y_\bullet$ with a cubical map
$g_\bullet : Y_\bullet \to Z_\bullet$. -/
@[expose] def zigZagPostComp {X Y Z : KanCubicalSet.{u}} (z : ZigZagHom X Y) (g : Y ⟶ Z) :
    ZigZagHom X Z where
  domain := z.domain; isWeakEquiv_subtype := z.isWeakEquiv_subtype; map := z.map ≫ g

@[simp, grind =] theorem zigZagPostComp_domain {X Y Z : KanCubicalSet.{u}} (z : ZigZagHom X Y)
    (g : Y ⟶ Z) : (zigZagPostComp z g).domain = z.domain := rfl

@[simp, grind =] theorem zigZagPostComp_map {X Y Z : KanCubicalSet.{u}} (z : ZigZagHom X Y)
    (g : Y ⟶ Z) : (zigZagPostComp z g).map = z.map ≫ g := rfl

@[simp, grind =] theorem zigZagPiMap_comp_subtype {X Y : KanCubicalSet.{u}} (z : ZigZagHom X Y)
    (a₀ : z.domain.toKanCubicalSet.obj 0) (n : ℕ) (q : combPi z.domain.toKanCubicalSet a₀ n) :
    zigZagPiMap z a₀ n (combPiMap z.domain.subtypeHom a₀ n q) = combPiMap z.map a₀ n q :=
  congrArg (combPiMap z.map a₀ n) ((zigZagDomainPiEquiv z a₀ n).symm_apply_apply q)

/-- **Naturality of `zigZagPiMap` under postcomposition**: for any zig-zag morphism
$z : X_\bullet \dashrightarrow Y_\bullet$ and cubical map $g_\bullet : Y_\bullet \to Z_\bullet$,
$\pi_{n+1}(g_\bullet \circ z, a_0) = \pi_{n+1}(g_\bullet, m_0(a_0)) \circ \pi_{n+1}(z, a_0)$. -/
theorem zigZagHom_combPi_naturality {X Y Z : KanCubicalSet.{u}} (z : ZigZagHom X Y)
    (g : Y ⟶ Z) (a₀ : z.domain.toKanCubicalSet.obj 0) (n : ℕ) :
    zigZagPiMap (zigZagPostComp z g) a₀ n =
      combPiMap g (z.map.app 0 a₀) n ∘ zigZagPiMap z a₀ n := by
  funext q; simp only [zigZagPiMap, zigZagPostComp, Function.comp_apply, combPiMap_comp]; rfl

/-- Naturality of `ZigZagHom.piZeroMap` under postcomposition. -/
theorem zigZagHom_combPiZero_naturality {X Y Z : KanCubicalSet.{u}} (z : ZigZagHom X Y)
    (g : Y ⟶ Z) : (zigZagPostComp z g).piZeroMap = combPiZeroMap g ∘ z.piZeroMap := by
  funext q; obtain ⟨r, rfl⟩ := z.domainPiZeroEquiv.surjective q
  refine Quot.inductionOn r fun a ↦ ?_
  change (zigZagPostComp z g).piZeroMap (z.domainPiZeroEquiv (toCombPiZero _ a)) =
    combPiZeroMap g (z.piZeroMap (z.domainPiZeroEquiv (toCombPiZero _ a)))
  rw [ZigZagHom.domainPiZeroEquiv_mk, ZigZagHom.piZeroMap_subtype z a, combPiZeroMap_mk]
  exact ZigZagHom.piZeroMap_subtype (zigZagPostComp z g) a

/-- `zigZagPiMap z a₀ n` is bijective if and only if `combPiMap z.map a₀ n` is bijective. -/
theorem bijective_zigZagPiMap_iff {X Y : KanCubicalSet.{u}} (z : ZigZagHom X Y)
    (a₀ : z.domain.toKanCubicalSet.obj 0) (n : ℕ) :
    Function.Bijective (zigZagPiMap z a₀ n) ↔ Function.Bijective (combPiMap z.map a₀ n) :=
  (zigZagDomainPiEquiv z a₀ n).symm.bijective_comp (combPiMap z.map a₀ n)

/-- A zig-zag morphism is a combinatorial weak equivalence if and only if its induced maps on
$\pi_0$ and all $\pi_{n+1}$ are bijective. -/
theorem zigZagHom_isWeakEquiv_iff_piMaps {X Y : KanCubicalSet.{u}} (z : ZigZagHom X Y) :
    z.IsWeakEquiv ↔ Function.Bijective z.piZeroMap ∧
      ∀ (a₀ : z.domain.toKanCubicalSet.obj 0) (n : ℕ), Function.Bijective (zigZagPiMap z a₀ n) := by
  rw [ZigZagHom.isWeakEquiv_iff, isCubicalWeakEquiv_def, ZigZagHom.bijective_piZeroMap_iff]
  simp only [bijective_zigZagPiMap_iff]

/-! ### 5. Box-Category Contravariant Action, Cubical Yoneda Lemma, and Kan Horn Lifting -/

private lemma boxHom_id_coord {n : ℕ} (a : Fin n) : (BoxHom.id n).coord a = Sum.inr a := rfl

private lemma boxHom_comp_coord {m n l : ℕ} (ψ : BoxHom n l) (φ : BoxHom m n) (c : Fin l) :
    (BoxHom.comp ψ φ).coord c =
      match ψ.coord c with | Sum.inl ε => Sum.inl ε | Sum.inr b => φ.coord b := rfl

private lemma boxHom_insert_coord {n : ℕ} (i : Fin (n + 1)) (ε : CubeSign) (k : Fin (n + 1)) :
    (BoxHom.insert i ε).coord k =
      i.insertNth (α := fun _ ↦ CubeSign ⊕ Fin n) (Sum.inl ε) Sum.inr k := rfl

private lemma boxHom_proj_coord {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    (BoxHom.proj i).coord j = Sum.inr (i.succAbove j) := rfl

private lemma standardCube_face_down {k m : ℕ} (i : Fin (m + 1)) (ε : CubeSign)
    (φ : (standardCube.{u} k).obj (m + 1)) :
    ((standardCube.{u} k).face i ε φ).down = BoxHom.comp φ.down (BoxHom.insert i ε) := rfl

private lemma standardCube_degen_down {k m : ℕ} (i : Fin (m + 1))
    (φ : (standardCube.{u} k).obj m) :
    ((standardCube.{u} k).degen i φ).down = BoxHom.comp φ.down (BoxHom.proj i) := rfl

private lemma succAbove_succ_zero {m : ℕ} (i : Fin (m + 1)) :
    i.succ.succAbove (0 : Fin (m + 1)) = 0 := Fin.succAbove_succ_of_le i 0 (Fin.zero_le i)

private lemma succAbove_castSucc_succAbove_eq {k : ℕ} {i j : Fin (k + 1)} (hij : i ≤ j)
    (r : Fin k) : i.castSucc.succAbove (j.succAbove r) = j.succ.succAbove (i.succAbove r) := by
  ext; simp only [Fin.succAbove, Fin.lt_def]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

private def boxHomTail {m k : ℕ} (φ : BoxHom m (k + 1)) : BoxHom m k where
  coord j := φ.coord j.succ
  strictMono_var {_ _ _ _} hlt h1 h2 := φ.strictMono_var (Fin.succ_lt_succ_iff.mpr hlt) h1 h2

private def boxHomShift {m k : ℕ} (φ : BoxHom (m + 1) (k + 1))
    (h0 : φ.coord 0 = Sum.inr 0) : BoxHom m k where
  coord j := match h : φ.coord j.succ with
    | Sum.inl ε => Sum.inl ε
    | Sum.inr a => Sum.inr (a.pred (ne_of_gt (φ.strictMono_var (Fin.succ_pos j) h0 h)))
  strictMono_var {b₁ _ _ _} hlt h1 h2 := by
    split at h1 <;> cases h1; split at h2 <;> cases h2; rename_i c₁ hc₁ c₂ hc₂
    rw [Fin.lt_def, Fin.val_pred, Fin.val_pred]
    exact Nat.sub_lt_sub_right (Nat.succ_le_of_lt (φ.strictMono_var (Fin.succ_pos b₁) h0 hc₁))
      (φ.strictMono_var (Fin.succ_lt_succ_iff.mpr hlt) hc₁ hc₂)

private lemma boxHomShift_coord_inl {m k : ℕ} (φ : BoxHom (m + 1) (k + 1))
    (h0 : φ.coord 0 = Sum.inr 0) {j : Fin k} {ε : CubeSign} (hj : φ.coord j.succ = Sum.inl ε) :
    (boxHomShift φ h0).coord j = Sum.inl ε := by dsimp only [boxHomShift]; split <;> simp_all

private lemma boxHomShift_coord_inr {m k : ℕ} (φ : BoxHom (m + 1) (k + 1))
    (h0 : φ.coord 0 = Sum.inr 0) {j : Fin k} {a : Fin m} (hj : φ.coord j.succ = Sum.inr a.succ) :
    (boxHomShift φ h0).coord j = Sum.inr a := by dsimp only [boxHomShift]; split <;> simp_all

private lemma boxHom_ne_zero_of_succ {m k : ℕ} (φ : BoxHom (m + 1) (k + 1)) {a : Fin m}
    (h0 : φ.coord 0 = Sum.inr a.succ) {b : Fin (k + 1)} {c : Fin (m + 1)}
    (hb : φ.coord b = Sum.inr c) : c ≠ 0 := by
  intro hc0; by_cases hbz : b = 0
  · subst hbz; rw [h0] at hb; cases hb; exact Fin.succ_ne_zero a hc0
  · have hlt := φ.strictMono_var (Fin.pos_of_ne_zero hbz) h0 hb; rw [hc0] at hlt
    exact Nat.not_lt_zero _ hlt

private def boxHomLower {m k : ℕ} (φ : BoxHom (m + 1) (k + 1))
    {a : Fin m} (h0 : φ.coord 0 = Sum.inr a.succ) : BoxHom m (k + 1) where
  coord b := match h : φ.coord b with
    | Sum.inl ε => Sum.inl ε
    | Sum.inr c => Sum.inr (c.pred (boxHom_ne_zero_of_succ φ h0 h))
  strictMono_var {_ _ _ _} hlt h1 h2 := by
    split at h1 <;> cases h1; split at h2 <;> cases h2; rename_i c₁ hc₁ c₂ hc₂
    rw [Fin.lt_def, Fin.val_pred, Fin.val_pred]
    exact Nat.sub_lt_sub_right
      (Nat.pos_of_ne_zero (Fin.val_ne_of_ne (boxHom_ne_zero_of_succ φ h0 hc₁)))
      (φ.strictMono_var hlt hc₁ hc₂)

private lemma boxHomLower_coord_inl {m k : ℕ} (φ : BoxHom (m + 1) (k + 1)) {a : Fin m}
    (h0 : φ.coord 0 = Sum.inr a.succ) {b : Fin (k + 1)} {ε : CubeSign}
    (hb : φ.coord b = Sum.inl ε) :
    (boxHomLower φ h0).coord b = Sum.inl ε := by dsimp only [boxHomLower]; split <;> simp_all

private lemma boxHomLower_coord_inr {m k : ℕ} (φ : BoxHom (m + 1) (k + 1)) {a : Fin m}
    (h0 : φ.coord 0 = Sum.inr a.succ) {b : Fin (k + 1)} {c : Fin m}
    (hb : φ.coord b = Sum.inr c.succ) :
    (boxHomLower φ h0).coord b = Sum.inr c := by dsimp only [boxHomLower]; split <;> simp_all

private lemma boxHomLower_comp_proj_zero {m k : ℕ} (φ : BoxHom (m + 1) (k + 1))
    {a : Fin m} (h0 : φ.coord 0 = Sum.inr a.succ) :
    BoxHom.comp (boxHomLower φ h0) (BoxHom.proj 0) = φ := by
  ext b; rw [boxHom_comp_coord]; cases hc : φ.coord b with
  | inl _ => rw [boxHomLower_coord_inl φ h0 hc]
  | inr _ =>
    obtain ⟨_, rfl⟩ := Fin.exists_succ_eq.mpr (boxHom_ne_zero_of_succ φ h0 hc)
    rw [boxHomLower_coord_inr φ h0 hc]; dsimp only; rw [boxHom_proj_coord, Fin.succAbove_zero]

/-- Contravariant action of a box morphism $\varphi \in \mathrm{Hom}_\Box(I^m, I^k)$ on cubes
$K_k \to K_m$ of any `KanCubicalSet` $K_\bullet$, defined by recursion on $m + k$ via
`shiftedPathCubicalSet`. -/
def boxHomAct : ∀ {m k : ℕ} (K : KanCubicalSet.{u}), BoxHom m k → K.obj k → K.obj m
  | m, 0, K, _, x => K.baseCube x m
  | 0, _ + 1, K, φ, x => match φ.coord 0 with
    | Sum.inl ε => boxHomAct K (boxHomTail φ) (K.face 0 ε x) | Sum.inr a => a.elim0
  | _ + 1, _ + 1, K, φ, x => match h : φ.coord 0 with
    | Sum.inl ε => boxHomAct K (boxHomTail φ) (K.face 0 ε x)
    | Sum.inr ⟨0, _⟩ => boxHomAct (shiftedPathCubicalSet K) (boxHomShift φ h) x
    | Sum.inr ⟨r + 1, hr⟩ =>
      K.degen 0 (boxHomAct K (boxHomLower φ (a := ⟨r, Nat.lt_of_succ_lt_succ hr⟩) h) x)
termination_by m k _ _ _ => m + k

private lemma boxHomAct_zero {m : ℕ} (K : KanCubicalSet.{u}) (φ : BoxHom m 0) (x : K.obj 0) :
    boxHomAct K φ x = K.baseCube x m := by rw [boxHomAct]

private lemma boxHomAct_inl {m k : ℕ} (K : KanCubicalSet.{u}) (φ : BoxHom m (k + 1))
    {ε : CubeSign} (h : φ.coord 0 = Sum.inl ε) (x : K.obj (k + 1)) :
    boxHomAct K φ x = boxHomAct K (boxHomTail φ) (K.face 0 ε x) := by
  cases m with
  | zero => (conv_lhs => rw [boxHomAct]); rw [h]
  | succ _ =>
    (conv_lhs => rw [boxHomAct]); split <;> rename_i heq <;> rw [h] at heq <;> cases heq; rfl

private lemma boxHomAct_inr_zero {m k : ℕ} (K : KanCubicalSet.{u}) (φ : BoxHom (m + 1) (k + 1))
    (h : φ.coord 0 = Sum.inr 0) (x : K.obj (k + 1)) :
    boxHomAct K φ x = boxHomAct (shiftedPathCubicalSet K) (boxHomShift φ h) x := by
  (conv_lhs => rw [boxHomAct]); split <;> rename_i heq <;> rw [h] at heq <;> cases heq

private lemma boxHomAct_inr_succ {m k : ℕ} (K : KanCubicalSet.{u}) (φ : BoxHom (m + 1) (k + 1))
    {a : Fin m} (h : φ.coord 0 = Sum.inr a.succ) (x : K.obj (k + 1)) :
    boxHomAct K φ x = K.degen 0 (boxHomAct K (boxHomLower φ h) x) := by
  rcases a with ⟨r, hr⟩; (conv_lhs => rw [boxHomAct])
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq; rfl

private def shiftedPathMap {K : KanCubicalSet.{u}} {L : KanCubicalSet.{v}} (f : Hom K L) :
    Hom (shiftedPathCubicalSet K) (shiftedPathCubicalSet L) where
  app n x := f.app (n + 1) x; map_face i ε x := f.map_face i.succ ε x
  map_degen i x := f.map_degen i.succ x

/-- Naturality of `boxHomAct` with respect to every cubical map `f : Hom K L`. -/
theorem boxHomAct_natural {K : KanCubicalSet.{u}} {L : KanCubicalSet.{v}} (f : Hom K L) :
    ∀ {m k : ℕ} (φ : BoxHom m k) (x : K.obj k),
      f.app m (boxHomAct K φ x) = boxHomAct L φ (f.app k x)
  | _, 0, _, _ => by rw [boxHomAct_zero, boxHomAct_zero, f.map_baseCube]
  | m, _ + 1, φ, x => by
    cases h : φ.coord 0 with
    | inl ε =>
      rw [boxHomAct_inl K φ h, boxHomAct_inl L φ h, boxHomAct_natural f (boxHomTail φ), f.map_face]
    | inr a =>
      cases m with
      | zero => exact a.elim0
      | succ _ =>
        refine Fin.cases (fun h0 ↦ ?_) (fun _ h0 ↦ ?_) a h
        · rw [boxHomAct_inr_zero K φ h0, boxHomAct_inr_zero L φ h0]
          exact boxHomAct_natural (shiftedPathMap f) (boxHomShift φ h0) x
        · rw [boxHomAct_inr_succ K φ h0, boxHomAct_inr_succ L φ h0, f.map_degen,
            boxHomAct_natural f (boxHomLower φ h0) x]
termination_by m k _ _ => m + k

/-- Identity box morphisms act as the identity on every `KanCubicalSet`. -/
@[simp, grind =] theorem boxHomAct_id (K : KanCubicalSet.{u}) :
    ∀ (n : ℕ) (x : K.obj n), boxHomAct K (BoxHom.id n) x = x
  | 0, _ => by rw [boxHomAct_zero, baseCube_zero]
  | n + 1, x => by
    have hs : boxHomShift (BoxHom.id (n + 1)) rfl = BoxHom.id n := by ext j; rfl
    rw [boxHomAct_inr_zero K (BoxHom.id (n + 1)) rfl, hs]
    exact boxHomAct_id (shiftedPathCubicalSet K) n x

private lemma boxHomAct_comp_proj_zero :
    ∀ {m k : ℕ} (K : KanCubicalSet.{u}) (χ : BoxHom m k) (x : K.obj k),
      boxHomAct K (BoxHom.comp χ (BoxHom.proj 0)) x = K.degen 0 (boxHomAct K χ x)
  | _, 0, _, _, _ => by rw [boxHomAct_zero, boxHomAct_zero, baseCube_succ]
  | _, _ + 1, K, χ, x => by
    cases hc0 : χ.coord 0 with
    | inl ε =>
      have h0p : (BoxHom.comp χ (BoxHom.proj 0)).coord 0 = Sum.inl ε := by
        rw [boxHom_comp_coord, hc0]
      rw [boxHomAct_inl K _ h0p, boxHomAct_inl K χ hc0]
      exact boxHomAct_comp_proj_zero K (boxHomTail χ) (K.face 0 ε x)
    | inr c =>
      have h0p : (BoxHom.comp χ (BoxHom.proj 0)).coord 0 = Sum.inr c.succ := by
        rw [boxHom_comp_coord, hc0]; exact boxHom_proj_coord 0 c
      have hlow : boxHomLower (BoxHom.comp χ (BoxHom.proj 0)) h0p = χ := by
        ext b; cases hc : χ.coord b with
        | inl _ => exact boxHomLower_coord_inl _ h0p (by rw [boxHom_comp_coord, hc])
        | inr _ => exact boxHomLower_coord_inr _ h0p (by rw [boxHom_comp_coord, hc]; rfl)
      rw [boxHomAct_inr_succ K _ h0p, hlow]

/-- `boxHomAct` turns co-face precomposition into `K.face`. -/
@[simp, grind =] theorem boxHomAct_comp_insert :
    ∀ {m k : ℕ} (K : KanCubicalSet.{u}) (ψ : BoxHom (m + 1) k)
      (i : Fin (m + 1)) (ε : CubeSign) (x : K.obj k),
      boxHomAct K (BoxHom.comp ψ (BoxHom.insert i ε)) x = K.face i ε (boxHomAct K ψ x)
  | _, 0, _, _, _, _, _ => by rw [boxHomAct_zero, boxHomAct_zero]; simp
  | m, _ + 1, K, ψ, i, ε, x => by
    cases h0 : ψ.coord 0 with
    | inl ε' =>
      rw [boxHomAct_inl K _ (by rw [boxHom_comp_coord, h0]), boxHomAct_inl K ψ h0]
      exact boxHomAct_comp_insert K (boxHomTail ψ) i ε (K.face 0 ε' x)
    | inr a =>
      refine Fin.cases (fun h0 ↦ ?_) (fun _ h0' ↦ ?_) a h0
      · rw [boxHomAct_inr_zero K ψ h0]; refine Fin.cases ?_ (fun i' ↦ ?_) i
        · have h0c : (BoxHom.comp ψ (BoxHom.insert 0 ε)).coord 0 = Sum.inl ε := by
            rw [boxHom_comp_coord, h0]; dsimp only
            rw [boxHom_insert_coord, Fin.insertNth_apply_same]
          have htail : boxHomTail (BoxHom.comp ψ (BoxHom.insert 0 ε)) = boxHomShift ψ h0 := by
            ext b; dsimp only [boxHomTail]; rw [boxHom_comp_coord]; cases hc : ψ.coord b.succ with
            | inl _ => rw [boxHomShift_coord_inl ψ h0 hc]
            | inr _ =>
              obtain ⟨c', rfl⟩ :=
                Fin.exists_succ_eq.mpr (ψ.strictMono_var (Fin.succ_pos b) h0 hc).ne'
              rw [boxHomShift_coord_inr ψ h0 hc]; dsimp only
              rw [boxHom_insert_coord, ← congrFun Fin.succAbove_zero c',
                Fin.insertNth_apply_succAbove]
          rw [boxHomAct_inl K _ h0c, htail]
          exact (boxHomAct_natural (pathEvalHom K ε) (boxHomShift ψ h0) x).symm
        · cases m with | zero => exact i'.elim0 | succ _ =>
          have h0c : (BoxHom.comp ψ (BoxHom.insert i'.succ ε)).coord 0 = Sum.inr 0 := by
            rw [boxHom_comp_coord, h0]; dsimp only
            rw [boxHom_insert_coord, ← succAbove_succ_zero i', Fin.insertNth_apply_succAbove]
          have hsh : boxHomShift (BoxHom.comp ψ (BoxHom.insert i'.succ ε)) h0c =
              BoxHom.comp (boxHomShift ψ h0) (BoxHom.insert i' ε) := by
            ext b; rw [boxHom_comp_coord]; cases hc : ψ.coord b.succ with
            | inl _ =>
              rw [boxHomShift_coord_inl _ h0c (by rw [boxHom_comp_coord, hc]),
                boxHomShift_coord_inl ψ h0 hc]
            | inr _ =>
              obtain ⟨c', rfl⟩ :=
                Fin.exists_succ_eq.mpr (ψ.strictMono_var (Fin.succ_pos b) h0 hc).ne'
              rw [boxHomShift_coord_inr ψ h0 hc]; dsimp only
              rcases Fin.eq_self_or_eq_succAbove i' c' with rfl | ⟨d, rfl⟩
              · rw [boxHomShift_coord_inl _ h0c (by
                  rw [boxHom_comp_coord, hc]; dsimp only
                  rw [boxHom_insert_coord, Fin.insertNth_apply_same]),
                  boxHom_insert_coord, Fin.insertNth_apply_same]
              · rw [boxHomShift_coord_inr _ h0c (by
                  rw [boxHom_comp_coord, hc]; dsimp only
                  rw [boxHom_insert_coord, ← Fin.succ_succAbove_succ,
                    Fin.insertNth_apply_succAbove]),
                  boxHom_insert_coord, Fin.insertNth_apply_succAbove]
          rw [boxHomAct_inr_zero K _ h0c, hsh]
          exact boxHomAct_comp_insert (shiftedPathCubicalSet K) (boxHomShift ψ h0) i' ε x
      · rw [boxHomAct_inr_succ K ψ h0']
        conv_lhs => rw [← boxHomLower_comp_proj_zero ψ h0', BoxHom.comp_assoc]
        refine Fin.cases (by simp) (fun i' ↦ ?_) i
        cases m with | zero => exact i'.elim0 | succ m' =>
        have h0z : (0 : Fin (m' + 1)).castSucc = 0 := rfl
        rw [← h0z, BoxHom.proj_comp_insert_gt (Fin.zero_le i') ε, ← BoxHom.comp_assoc, h0z,
          boxHomAct_comp_proj_zero, ← h0z, K.face_degen_gt (Fin.zero_le i') ε,
          boxHomAct_comp_insert K (boxHomLower ψ h0') i' ε x]
termination_by m k _ _ _ _ _ => m + k

/-- `boxHomAct` turns co-degeneracy precomposition into `K.degen`. -/
@[simp, grind =] theorem boxHomAct_comp_proj :
    ∀ {m k : ℕ} (K : KanCubicalSet.{u}) (ψ : BoxHom m k) (i : Fin (m + 1)) (x : K.obj k),
      boxHomAct K (BoxHom.comp ψ (BoxHom.proj i)) x = K.degen i (boxHomAct K ψ x)
  | _, 0, _, _, _, _ => by rw [boxHomAct_zero, boxHomAct_zero]; simp
  | m, _ + 1, K, ψ, i, x => by
    cases h0 : ψ.coord 0 with
    | inl ε' =>
      rw [boxHomAct_inl K _ (by rw [boxHom_comp_coord, h0]), boxHomAct_inl K ψ h0]
      exact boxHomAct_comp_proj K (boxHomTail ψ) i (K.face 0 ε' x)
    | inr a =>
      cases m with | zero => exact a.elim0 | succ m' =>
      refine Fin.cases (boxHomAct_comp_proj_zero K ψ x) (fun i' ↦ ?_) i
      refine Fin.cases (fun h0 ↦ ?_) (fun _ h0' ↦ ?_) a h0
      · have h0c : (BoxHom.comp ψ (BoxHom.proj i'.succ)).coord 0 = Sum.inr 0 := by
          rw [boxHom_comp_coord, h0]; dsimp only; rw [boxHom_proj_coord, succAbove_succ_zero]
        have hsh : boxHomShift (BoxHom.comp ψ (BoxHom.proj i'.succ)) h0c =
            BoxHom.comp (boxHomShift ψ h0) (BoxHom.proj i') := by
          ext b; rw [boxHom_comp_coord]; cases hc : ψ.coord b.succ with
          | inl _ =>
            rw [boxHomShift_coord_inl _ h0c (by rw [boxHom_comp_coord, hc]),
              boxHomShift_coord_inl ψ h0 hc]
          | inr _ =>
            obtain ⟨_, rfl⟩ :=
              Fin.exists_succ_eq.mpr (ψ.strictMono_var (Fin.succ_pos b) h0 hc).ne'
            rw [boxHomShift_coord_inr ψ h0 hc, boxHomShift_coord_inr _ h0c (by
              rw [boxHom_comp_coord, hc]; dsimp only
              rw [boxHom_proj_coord, Fin.succ_succAbove_succ])]
            dsimp only; rw [boxHom_proj_coord]
        rw [boxHomAct_inr_zero K _ h0c, boxHomAct_inr_zero K ψ h0, hsh]
        exact boxHomAct_comp_proj (shiftedPathCubicalSet K) (boxHomShift ψ h0) i' x
      · rw [boxHomAct_inr_succ K ψ h0']
        conv_lhs => rw [← boxHomLower_comp_proj_zero ψ h0', BoxHom.comp_assoc]
        rw [← BoxHom.proj_comp_proj_le (i := (0 : Fin (m' + 1))) (j := i') (Fin.zero_le i'),
          ← BoxHom.comp_assoc, Fin.castSucc_zero, boxHomAct_comp_proj_zero,
          ← K.degen_degen_le (i := (0 : Fin (m' + 1))) (j := i') (Fin.zero_le i'),
          Fin.castSucc_zero, boxHomAct_comp_proj K (boxHomLower ψ h0') i' x]
termination_by m k _ _ _ _ => m + k

/-- Co-face box morphisms act by `K.face`. -/
@[simp, grind =] theorem boxHomAct_insert (K : KanCubicalSet.{u}) {n : ℕ} (i : Fin (n + 1))
    (ε : CubeSign) (x : K.obj (n + 1)) :
    boxHomAct K (BoxHom.insert i ε) x = K.face i ε x := by
  simpa using boxHomAct_comp_insert K (BoxHom.id (n + 1)) i ε x

/-- Co-degeneracy box morphisms act by `K.degen`. -/
@[simp, grind =] theorem boxHomAct_proj (K : KanCubicalSet.{u}) {n : ℕ} (i : Fin (n + 1))
    (x : K.obj n) : boxHomAct K (BoxHom.proj i) x = K.degen i x := by
  simpa using boxHomAct_comp_proj K (BoxHom.id n) i x

/-- Canonical cubical map $\Box[k]_\bullet \to K_\bullet$ representing a $k$-cube $x \in K_k$. -/
def standardCubeMap (K : KanCubicalSet.{u}) {k : ℕ} (x : K.obj k) : standardCube.{u} k ⟶ K where
  app _ φ := boxHomAct K φ.down x
  map_face i ε φ := boxHomAct_comp_insert K φ.down i ε x
  map_degen i φ := boxHomAct_comp_proj K φ.down i x

@[simp, grind =] theorem standardCubeMap_app (K : KanCubicalSet.{u}) {k m : ℕ} (x : K.obj k)
    (φ : ULift.{u} (BoxHom m k)) : (standardCubeMap K x).app m φ = boxHomAct K φ.down x := by rfl

private def boxHomUnshift {m k : ℕ} (α : BoxHom m k) : BoxHom (m + 1) (k + 1) where
  coord := Fin.cases (Sum.inr 0) fun b ↦
    match α.coord b with | Sum.inl ε => Sum.inl ε | Sum.inr a => Sum.inr a.succ
  strictMono_var {b₁ b₂ _ _} hlt h1 h2 := by
    refine Fin.cases (fun hlt h1 ↦ ?_) (fun b₁' hlt h1 ↦ ?_) b₁ hlt h1
    · cases h1; refine Fin.cases (fun h _ ↦ (lt_irrefl _ h).elim) (fun b₂' _ h2 ↦ ?_) b₂ hlt h2
      cases hc : α.coord b₂' with | inl _ => simp [hc] at h2 | inr _ =>
        simp only [Fin.cases_succ, hc, Sum.inr.injEq] at h2; rw [← h2]; exact Fin.succ_pos _
    · refine Fin.cases (fun h _ ↦ (Nat.not_lt_zero _ h).elim) (fun b₂' hlt h2 ↦ ?_) b₂ hlt h2
      cases hc₁ : α.coord b₁' with | inl _ => simp [hc₁] at h1 | inr _ =>
      cases hc₂ : α.coord b₂' with | inl _ => simp [hc₂] at h2 | inr _ =>
      simp only [Fin.cases_succ, hc₁, hc₂, Sum.inr.injEq] at h1 h2; rw [← h1, ← h2]
      exact Fin.succ_lt_succ_iff.mpr (α.strictMono_var (Fin.succ_lt_succ_iff.mp hlt) hc₁ hc₂)

private lemma boxHomUnshift_shift {m k : ℕ} (φ : BoxHom (m + 1) (k + 1))
    (h0 : φ.coord 0 = Sum.inr 0) : boxHomUnshift (boxHomShift φ h0) = φ := by
  ext b; refine Fin.cases h0.symm (fun b' ↦ ?_) b; dsimp only [boxHomUnshift, Fin.cases_succ]
  cases hc : φ.coord b'.succ with
  | inl _ => rw [boxHomShift_coord_inl φ h0 hc]
  | inr _ =>
    obtain ⟨_, rfl⟩ := Fin.exists_succ_eq.mpr (φ.strictMono_var (Fin.succ_pos b') h0 hc).ne'
    rw [boxHomShift_coord_inr φ h0 hc]

private def standardCubeFaceHom {k : ℕ} (i : Fin (k + 1)) (ε : CubeSign) :
    standardCube.{u} k ⟶ standardCube.{u} (k + 1) where
  app _ φ := ⟨BoxHom.comp (BoxHom.insert i ε) φ.down⟩
  map_face _ _ _ := ULift.ext (BoxHom.comp_assoc _ _ _).symm
  map_degen _ _ := ULift.ext (BoxHom.comp_assoc _ _ _).symm

private def standardCubeShiftHom {k : ℕ} {K : KanCubicalSet.{u}}
    (f : standardCube.{u} (k + 1) ⟶ K) : standardCube.{u} k ⟶ shiftedPathCubicalSet K where
  app m α := f.app (m + 1) ⟨boxHomUnshift α.down⟩
  map_face {m} i ε α := by
    have hc : boxHomUnshift (BoxHom.comp α.down (BoxHom.insert i ε)) =
        BoxHom.comp (boxHomUnshift α.down) (BoxHom.insert i.succ ε) := by
      ext b; refine Fin.cases ?_ (fun b' ↦ ?_) b
      · rw [boxHom_comp_coord]; dsimp only [boxHomUnshift, Fin.cases_zero]
        rw [boxHom_insert_coord, ← succAbove_succ_zero i, Fin.insertNth_apply_succAbove]
      · simp only [boxHomUnshift, Fin.cases_succ, boxHom_comp_coord]; cases α.down.coord b' with
        | inl _ => rfl
        | inr c =>
          dsimp only; rcases Fin.eq_self_or_eq_succAbove i c with rfl | ⟨d, rfl⟩
          · simp only [boxHom_insert_coord, Fin.insertNth_apply_same]
          · simp only [boxHom_insert_coord, ← Fin.succ_succAbove_succ i d,
              Fin.insertNth_apply_succAbove]
    change f.app (m + 1) ⟨boxHomUnshift (BoxHom.comp α.down (BoxHom.insert i ε))⟩ = _
    rw [hc]; exact f.map_face i.succ ε ⟨boxHomUnshift α.down⟩
  map_degen {m} i α := by
    have hc : boxHomUnshift (BoxHom.comp α.down (BoxHom.proj i)) =
        BoxHom.comp (boxHomUnshift α.down) (BoxHom.proj i.succ) := by
      ext b; refine Fin.cases ?_ (fun b' ↦ ?_) b
      · rw [boxHom_comp_coord]; dsimp only [boxHomUnshift, Fin.cases_zero]
        rw [boxHom_proj_coord, succAbove_succ_zero]
      · simp only [boxHomUnshift, Fin.cases_succ, boxHom_comp_coord]; cases α.down.coord b' with
        | inl _ => rfl
        | inr _ => dsimp only; rw [boxHom_proj_coord, boxHom_proj_coord, Fin.succ_succAbove_succ]
    change f.app (m + 2) ⟨boxHomUnshift (BoxHom.comp α.down (BoxHom.proj i))⟩ = _
    rw [hc]; exact f.map_degen i.succ ⟨boxHomUnshift α.down⟩

private lemma standardCubeHom_app_eq :
    ∀ {m k : ℕ} {K : KanCubicalSet.{u}} (f : standardCube.{u} k ⟶ K) (φ : BoxHom m k),
      f.app m ⟨φ⟩ = boxHomAct K φ (f.app k ⟨BoxHom.id k⟩)
  | m, 0, _, f, φ => by
    have hb : (⟨φ⟩ : (standardCube.{u} 0).obj m) = (standardCube.{u} 0).baseCube ⟨BoxHom.id 0⟩ m :=
      ULift.ext (BoxHom.ext (funext fun b ↦ b.elim0))
    rw [boxHomAct_zero]; exact (congrArg (f.app m) hb).trans (f.map_baseCube ⟨BoxHom.id 0⟩ m)
  | m, k + 1, K, f, φ => by
    cases h0 : φ.coord 0 with
    | inl ε =>
      have hfac : BoxHom.comp (BoxHom.insert 0 ε) (boxHomTail φ) = φ := by
        ext b; refine Fin.cases ?_ (fun _ ↦ rfl) b
        rw [boxHom_comp_coord, boxHom_insert_coord, Fin.insertNth_apply_same, h0]
      have hev : (standardCubeFaceHom.{u} 0 ε ≫ f).app k ⟨BoxHom.id k⟩ =
          K.face 0 ε (f.app (k + 1) ⟨BoxHom.id (k + 1)⟩) := by
        have hfid : (⟨BoxHom.insert 0 ε⟩ : (standardCube.{u} (k + 1)).obj k) =
            (standardCube.{u} (k + 1)).face 0 ε ⟨BoxHom.id (k + 1)⟩ :=
          ULift.ext (BoxHom.id_comp _).symm
        change f.app k ⟨BoxHom.comp (BoxHom.insert 0 ε) (BoxHom.id k)⟩ = _
        rw [BoxHom.comp_id]; exact (congrArg (f.app k) hfid).trans (f.map_face 0 ε ⟨BoxHom.id _⟩)
      have hl : f.app m ⟨φ⟩ = (standardCubeFaceHom.{u} 0 ε ≫ f).app m ⟨boxHomTail φ⟩ := by
        change f.app m ⟨φ⟩ = f.app m ⟨BoxHom.comp (BoxHom.insert 0 ε) (boxHomTail φ)⟩; rw [hfac]
      rw [hl, standardCubeHom_app_eq (standardCubeFaceHom.{u} 0 ε ≫ f) (boxHomTail φ), hev,
        boxHomAct_inl K φ h0]
    | inr a =>
      cases m with
      | zero => exact a.elim0
      | succ m' =>
        refine Fin.cases (fun h0 ↦ ?_) (fun _ h0' ↦ ?_) a h0
        · have hl : f.app (m' + 1) ⟨φ⟩ = (standardCubeShiftHom f).app m' ⟨boxHomShift φ h0⟩ := by
            change f.app (m' + 1) ⟨φ⟩ = f.app (m' + 1) ⟨boxHomUnshift (boxHomShift φ h0)⟩
            rw [boxHomUnshift_shift φ h0]
          have hev : (standardCubeShiftHom f).app k ⟨BoxHom.id k⟩ =
              f.app (k + 1) ⟨BoxHom.id (k + 1)⟩ := by
            change f.app (k + 1) ⟨boxHomUnshift (BoxHom.id k)⟩ = _
            congr 2; ext b; exact Fin.cases rfl (fun _ ↦ rfl) b
          rw [hl, standardCubeHom_app_eq (standardCubeShiftHom f) (boxHomShift φ h0), hev,
            boxHomAct_inr_zero K φ h0]
        · have hl : f.app (m' + 1) ⟨φ⟩ = K.degen 0 (f.app m' ⟨boxHomLower φ h0'⟩) :=
            (congrArg (f.app (m' + 1)) (ULift.ext (boxHomLower_comp_proj_zero φ h0').symm)).trans
              (f.map_degen 0 ⟨boxHomLower φ h0'⟩)
          rw [hl, standardCubeHom_app_eq f (boxHomLower φ h0'), boxHomAct_inr_succ K φ h0']
termination_by m k _ _ _ => m + k

/-- **Cubical Yoneda bijection**: morphisms $\Box[k]_\bullet \to K_\bullet$ correspond bijectively
to $k$-cubes $x \in K_k$ via top-cell evaluation and `standardCubeMap`. -/
def standardCubeHomEquiv (K : KanCubicalSet.{u}) (k : ℕ) : (standardCube.{u} k ⟶ K) ≃ K.obj k where
  toFun f := f.app k ⟨BoxHom.id k⟩
  invFun := standardCubeMap K
  left_inv f :=
    KanCubicalSet.Hom.ext (funext fun _ ↦ funext fun φ ↦ (standardCubeHom_app_eq f φ.down).symm)
  right_inv x := boxHomAct_id K k x

@[simp, grind =] theorem standardCubeHomEquiv_apply (K : KanCubicalSet.{u}) {k : ℕ}
    (f : standardCube.{u} k ⟶ K) : standardCubeHomEquiv K k f = f.app k ⟨BoxHom.id k⟩ := by rfl

@[simp, grind =] theorem standardCubeHomEquiv_symm_apply (K : KanCubicalSet.{u}) {k : ℕ}
    (x : K.obj k) : (standardCubeHomEquiv K k).symm x = standardCubeMap K x := by rfl

/-- Contravariant functoriality of `boxHomAct` on compositions of arbitrary box morphisms. -/
theorem boxHomAct_comp {m n k : ℕ} (K : KanCubicalSet.{u}) (ψ : BoxHom n k) (φ : BoxHom m n)
    (x : K.obj k) : boxHomAct K (BoxHom.comp ψ φ) x = boxHomAct K φ (boxHomAct K ψ x) := by
  let p : standardCube.{u} n ⟶ standardCube.{u} k :=
    { app := fun _ α ↦ ⟨BoxHom.comp ψ α.down⟩
      map_face := fun _ _ _ ↦ ULift.ext (BoxHom.comp_assoc _ _ _).symm
      map_degen := fun _ _ ↦ ULift.ext (BoxHom.comp_assoc _ _ _).symm }
  have hp := standardCubeHom_app_eq (p ≫ standardCubeMap K x) φ
  have hpe : (p ≫ standardCubeMap K x).app n ⟨BoxHom.id n⟩ = boxHomAct K ψ x := by
    change boxHomAct K (BoxHom.comp ψ (BoxHom.id n)) x = _; rw [BoxHom.comp_id]
  change boxHomAct K (BoxHom.comp ψ φ) x = _ at hp; rw [hpe] at hp; exact hp

/-- The **standard $(n + 1)$-horn** $\Lambda^{n+1}_{i_0, \varepsilon_0} \subseteq \Box[n+1]$
missing the $(i_0, \varepsilon_0)$-face: all box morphisms factoring through some face
$(j, \varepsilon) \ne (i_0, \varepsilon_0)$. -/
def standardHorn (n : ℕ) (i₀ : Fin (n + 1)) (ε₀ : CubeSign) :
    SubcubicalSet (standardCube.{u} (n + 1)) where
  carrier _ := {φ | ∃ p : Fin (n + 1) × CubeSign, p ≠ (i₀, ε₀) ∧ φ.down.coord p.1 = Sum.inl p.2}
  face_mem := fun _ _ ⟨p, h, hp⟩ ↦ ⟨p, h, by rw [standardCube_face_down, boxHom_comp_coord, hp]⟩
  degen_mem := fun _ ⟨p, h, hp⟩ ↦ ⟨p, h, by rw [standardCube_degen_down, boxHom_comp_coord, hp]⟩

/-- The **standard boundary** $\partial\Box[n+1] \subseteq \Box[n+1]$: all box morphisms factoring
through at least one codimension-$1$ face. -/
def standardBoundary (n : ℕ) : SubcubicalSet (standardCube.{u} (n + 1)) where
  carrier _ := {φ | ∃ p : Fin (n + 1) × CubeSign, φ.down.coord p.1 = Sum.inl p.2}
  face_mem := fun _ _ ⟨p, hp⟩ ↦ ⟨p, by rw [standardCube_face_down, boxHom_comp_coord, hp]⟩
  degen_mem := fun _ ⟨p, hp⟩ ↦ ⟨p, by rw [standardCube_degen_down, boxHom_comp_coord, hp]⟩

theorem mem_standardHorn_iff {n m : ℕ} {i₀ : Fin (n + 1)} {ε₀ : CubeSign}
    {φ : (standardCube.{u} (n + 1)).obj m} :
    φ ∈ (standardHorn.{u} n i₀ ε₀).carrier m ↔
      ∃ p : Fin (n + 1) × CubeSign, p ≠ (i₀, ε₀) ∧ φ.down.coord p.1 = Sum.inl p.2 := Iff.rfl

theorem mem_standardBoundary_iff {n m : ℕ} {φ : (standardCube.{u} (n + 1)).obj m} :
    φ ∈ (standardBoundary.{u} n).carrier m ↔
      ∃ p : Fin (n + 1) × CubeSign, φ.down.coord p.1 = Sum.inl p.2 := Iff.rfl

theorem standardHorn_le_standardBoundary (n : ℕ) (i₀ : Fin (n + 1)) (ε₀ : CubeSign) :
    standardHorn.{u} n i₀ ε₀ ≤ standardBoundary.{u} n := fun _ _ ⟨p, _, hp⟩ ↦ ⟨p, hp⟩

private def boxHomFactorInsert {m n : ℕ} (φ : BoxHom m (n + 1)) (j : Fin (n + 1)) : BoxHom m n where
  coord k := φ.coord (j.succAbove k)
  strictMono_var {_ _ _ _} hlt h1 h2 :=
    φ.strictMono_var (Fin.succAbove_lt_succAbove_iff.mpr hlt) h1 h2

private lemma insert_comp_boxHomFactorInsert {m n : ℕ} (φ : BoxHom m (n + 1))
    (j : Fin (n + 1)) (ε : CubeSign) (h : φ.coord j = Sum.inl ε) :
    BoxHom.comp (BoxHom.insert j ε) (boxHomFactorInsert φ j) = φ := by
  ext k; rw [boxHom_comp_coord, boxHom_insert_coord]
  rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨_, rfl⟩
  · rw [Fin.insertNth_apply_same, h]
  · rw [Fin.insertNth_apply_succAbove]; rfl

private def standardHornFaceHom {n : ℕ} (i₀ : Fin (n + 1)) (ε₀ : CubeSign)
    (q : {p : Fin (n + 1) × CubeSign // p ≠ (i₀, ε₀)}) :
    standardCube.{u} n ⟶ (standardHorn.{u} n i₀ ε₀).toKanCubicalSet where
  app _ ψ := ⟨⟨BoxHom.comp (BoxHom.insert q.1.1 q.1.2) ψ.down⟩, q.1, q.2, by
    rw [boxHom_comp_coord, boxHom_insert_coord, Fin.insertNth_apply_same]⟩
  map_face _ _ _ := Subtype.ext (ULift.ext (BoxHom.comp_assoc _ _ _).symm)
  map_degen _ _ := Subtype.ext (ULift.ext (BoxHom.comp_assoc _ _ _).symm)

/-- **Box-category Kan-filling lift**: if $p_\bullet : E_\bullet \to B_\bullet$ is a Kan
fibration, then every commutative square from the standard horn inclusion
$\Lambda^{n+1}_{i_0, \varepsilon_0} \hookrightarrow \Box[n+1]$ admits a diagonal lift
$h_\bullet : \Box[n+1] \to E_\bullet$. -/
theorem boxHom_kanFilling_boundary_lift {E B : KanCubicalSet.{u}} {p : E ⟶ B}
    (hp : IsKanFibration p) {n : ℕ} (i₀ : Fin (n + 1)) (ε₀ : CubeSign)
    (g : (standardHorn.{u} n i₀ ε₀).toKanCubicalSet ⟶ E)
    (b : standardCube.{u} (n + 1) ⟶ B)
    (hcomm : (standardHorn.{u} n i₀ ε₀).subtypeHom ≫ b = g ≫ p) :
    ∃ h : standardCube.{u} (n + 1) ⟶ E,
      (standardHorn.{u} n i₀ ε₀).subtypeHom ≫ h = g ∧ h ≫ p = b := by
  let hFace : {q : Fin (n + 1) × CubeSign // q ≠ (i₀, ε₀)} →
      (standardHorn.{u} n i₀ ε₀).toKanCubicalSet.obj n := fun q ↦
    ⟨⟨BoxHom.insert q.1.1 q.1.2⟩, q.1, q.2, by rw [boxHom_insert_coord, Fin.insertNth_apply_same]⟩
  let eF : {q : Fin (n + 1) × CubeSign // q ≠ (i₀, ε₀)} → E.obj n := fun q ↦ g.app n (hFace q)
  have hh : IsHornFamily E i₀ ε₀ eF := by
    cases n with
    | zero => rw [isHornFamily_zero]; trivial
    | succ _ =>
      rw [isHornFamily_succ_iff]; intro j k hjk ε₁ ε₂ h₁ h₂
      rw [← g.map_face j ε₁ (hFace ⟨(k.succ, ε₂), h₂⟩),
        ← g.map_face k ε₂ (hFace ⟨(j.castSucc, ε₁), h₁⟩)]
      exact congrArg (g.app _) (Subtype.ext (ULift.ext (BoxHom.insert_comp_insert_le hjk ε₁ ε₂)))
  have hpj : ∀ q, p.app n (eF q) = B.face q.1.1 q.1.2 (b.app (n + 1) ⟨BoxHom.id (n + 1)⟩) :=
    fun q ↦ (congrArg (fun f : (standardHorn.{u} n i₀ ε₀).toKanCubicalSet ⟶ B ↦
      f.app n (hFace q)) hcomm).symm.trans <| by
        change b.app n ⟨BoxHom.insert q.1.1 q.1.2⟩ = _
        rw [standardCubeHom_app_eq b (BoxHom.insert q.1.1 q.1.2), boxHomAct_insert]
  rw [isKanFibration_def] at hp
  obtain ⟨x, hxF, hxp⟩ := hp i₀ ε₀ eF (b.app (n + 1) ⟨BoxHom.id (n + 1)⟩) hh hpj
  refine ⟨standardCubeMap E x, KanCubicalSet.Hom.ext (funext fun m ↦ funext fun y ↦ ?_), ?_⟩
  · rcases y with ⟨⟨φ⟩, ⟨⟨j, ε⟩, hne, hφ⟩⟩
    let q : {q : Fin (n + 1) × CubeSign // q ≠ (i₀, ε₀)} := ⟨(j, ε), hne⟩
    let ψ : BoxHom m n := boxHomFactorInsert φ j
    have hfac := insert_comp_boxHomFactorInsert φ j ε hφ
    have hL : ((standardHorn.{u} n i₀ ε₀).subtypeHom ≫ standardCubeMap E x).app m
        ⟨⟨φ⟩, ⟨(j, ε), hne, hφ⟩⟩ = boxHomAct E ψ (E.face j ε x) := by
      change boxHomAct E φ x = _; rw [← hfac, boxHomAct_comp, boxHomAct_insert]
    have hR : g.app m ⟨⟨φ⟩, ⟨(j, ε), hne, hφ⟩⟩ = boxHomAct E ψ (eF q) := by
      have hge : (standardHornFaceHom.{u} i₀ ε₀ q ≫ g).app n ⟨BoxHom.id n⟩ = eF q :=
        congrArg (g.app n) (Subtype.ext (ULift.ext (BoxHom.comp_id _)))
      have hgm : (standardHornFaceHom.{u} i₀ ε₀ q ≫ g).app m ⟨ψ⟩ =
          g.app m ⟨⟨φ⟩, ⟨(j, ε), hne, hφ⟩⟩ :=
        congrArg (g.app m) (Subtype.ext (ULift.ext hfac))
      rw [← hgm, standardCubeHom_app_eq (standardHornFaceHom.{u} i₀ ε₀ q ≫ g) ψ, hge]
    rw [hL, hR, hxF q]
  · apply (standardCubeHomEquiv B (n + 1)).injective
    rw [standardCubeHomEquiv_apply, standardCubeHomEquiv_apply]
    change p.app (n + 1) (boxHomAct E (BoxHom.id (n + 1)) x) = b.app (n + 1) ⟨BoxHom.id (n + 1)⟩
    rw [boxHomAct_id, hxp]

/-- Every horn map $\Lambda^{n+1}_{i_0, \varepsilon_0} \to K_\bullet$ into a Kan set $K_\bullet$
extends to a cube map $\Box[n+1] \to K_\bullet$. -/
theorem isKanSet_standardHorn_extension {K : KanCubicalSet.{u}} (hK : K.IsKanSet)
    {n : ℕ} (i₀ : Fin (n + 1)) (ε₀ : CubeSign)
    (g : (standardHorn.{u} n i₀ ε₀).toKanCubicalSet ⟶ K) :
    ∃ h : standardCube.{u} (n + 1) ⟶ K, (standardHorn.{u} n i₀ ε₀).subtypeHom ≫ h = g :=
  let ⟨h, hh, _⟩ := boxHom_kanFilling_boundary_lift
    ((isKanSet_iff_isKanFibration_toTerminal K).mp hK) i₀ ε₀ g (toTerminal _)
    (KanCubicalSet.Hom.ext (funext fun _ ↦ funext fun _ ↦ rfl))
  ⟨h, hh⟩

private lemma hornFamily_boxHom_compat_lt {E : KanCubicalSet.{u}} {n m : ℕ}
    {i₀ : Fin (n + 1)} {ε₀ : CubeSign}
    {eFaces : {q : Fin (n + 1) × CubeSign // q ≠ (i₀, ε₀)} → E.obj n}
    (hhorn : IsHornFamily E i₀ ε₀ eFaces) (φ : BoxHom m (n + 1))
    {q₁ q₂ : {q : Fin (n + 1) × CubeSign // q ≠ (i₀, ε₀)}}
    (hlt : q₁.1.1 < q₂.1.1) (hq₁ : φ.coord q₁.1.1 = Sum.inl q₁.1.2)
    (hq₂ : φ.coord q₂.1.1 = Sum.inl q₂.1.2) :
    boxHomAct E (boxHomFactorInsert φ q₁.1.1) (eFaces q₁) =
      boxHomAct E (boxHomFactorInsert φ q₂.1.1) (eFaces q₂) := by
  rcases n with _ | k
  · exact absurd hlt (by simp [Fin.eq_zero q₁.1.1, Fin.eq_zero q₂.1.1])
  rw [isHornFamily_succ_iff] at hhorn
  obtain ⟨k₂, hk₂⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hlt))
  have hlt' : q₁.1.1.val < k₂.val + 1 := by simpa [Fin.lt_def, ← hk₂] using hlt
  let k₁ : Fin (k + 1) := ⟨q₁.1.1.val, Nat.lt_of_lt_of_le hlt' (Nat.succ_le_of_lt k₂.isLt)⟩
  have hk₁ : q₁.1.1 = k₁.castSucc := Fin.ext rfl
  have hle : k₁ ≤ k₂ := Nat.lt_succ_iff.mp hlt'
  have hne₁ : (k₁.castSucc, q₁.1.2) ≠ (i₀, ε₀) := hk₁ ▸ q₁.2
  have hne₂ : (k₂.succ, q₂.1.2) ≠ (i₀, ε₀) := hk₂.symm ▸ q₂.2
  have hf₁ : (boxHomFactorInsert φ q₁.1.1).coord k₂ = Sum.inl q₂.1.2 := by
    simpa [boxHomFactorInsert, hk₁, Fin.succAbove_castSucc_of_le k₁ k₂ hle, hk₂] using hq₂
  have hf₂ : (boxHomFactorInsert φ q₂.1.1).coord k₁ = Sum.inl q₁.1.2 := by
    simpa [boxHomFactorInsert, ← hk₂, Fin.succAbove_succ_of_le k₂ k₁ hle, ← hk₁] using hq₁
  have hsh : boxHomFactorInsert (boxHomFactorInsert φ q₁.1.1) k₂ =
      boxHomFactorInsert (boxHomFactorInsert φ q₂.1.1) k₁ := by
    ext r; simp only [boxHomFactorInsert, hk₁, ← hk₂, succAbove_castSucc_succAbove_eq hle]
  rw [← insert_comp_boxHomFactorInsert _ k₂ q₂.1.2 hf₁,
    ← insert_comp_boxHomFactorInsert _ k₁ q₁.1.2 hf₂, boxHomAct_comp, boxHomAct_comp,
    boxHomAct_insert, boxHomAct_insert, hsh,
    show q₁ = ⟨(k₁.castSucc, q₁.1.2), hne₁⟩ from Subtype.ext (Prod.ext hk₁ rfl),
    show q₂ = ⟨(k₂.succ, q₂.1.2), hne₂⟩ from Subtype.ext (Prod.ext hk₂.symm rfl),
    hhorn hle q₁.1.2 q₂.1.2 hne₁ hne₂]

/-- **Characterization of Kan fibrations via box-category horn lifting**: $p_\bullet : E_\bullet \to
B_\bullet$ is a Kan fibration if and only if it has the right lifting property with respect to
every standard horn inclusion $\Lambda^{n+1}_{i_0, \varepsilon_0} \hookrightarrow \Box[n+1]$. -/
theorem isKanFibration_iff_standardHorn_lift {E B : KanCubicalSet.{u}} (p : E ⟶ B) :
    IsKanFibration p ↔
      ∀ {n : ℕ} (i₀ : Fin (n + 1)) (ε₀ : CubeSign)
        (g : (standardHorn.{u} n i₀ ε₀).toKanCubicalSet ⟶ E)
        (b : standardCube.{u} (n + 1) ⟶ B),
        (standardHorn.{u} n i₀ ε₀).subtypeHom ≫ b = g ≫ p →
        ∃ h : standardCube.{u} (n + 1) ⟶ E,
          (standardHorn.{u} n i₀ ε₀).subtypeHom ≫ h = g ∧ h ≫ p = b := by
  refine ⟨fun hp _ i₀ ε₀ g b hc ↦ boxHom_kanFilling_boundary_lift hp i₀ ε₀ g b hc, fun hrlp ↦ ?_⟩
  rw [isKanFibration_def]; intro n i₀ ε₀ eFaces bCube hhorn hproj
  have hcmp : ∀ {m : ℕ} (φ : BoxHom m (n + 1))
      (q₁ q₂ : {q : Fin (n + 1) × CubeSign // q ≠ (i₀, ε₀)}),
      φ.coord q₁.1.1 = Sum.inl q₁.1.2 → φ.coord q₂.1.1 = Sum.inl q₂.1.2 →
      boxHomAct E (boxHomFactorInsert φ q₁.1.1) (eFaces q₁) =
        boxHomAct E (boxHomFactorInsert φ q₂.1.1) (eFaces q₂) := fun φ q₁ q₂ h₁ h₂ ↦ by
    rcases lt_trichotomy q₁.1.1 q₂.1.1 with h | h | h
    · exact hornFamily_boxHom_compat_lt hhorn φ h h₁ h₂
    · obtain rfl : q₁ = q₂ :=
        Subtype.ext (Prod.ext h (by rw [h] at h₁; exact Sum.inl.inj (h₁.symm.trans h₂)))
      rfl
    · exact (hornFamily_boxHom_compat_lt hhorn φ h h₂ h₁).symm
  let gApp : ∀ {m : ℕ}, (standardHorn.{u} n i₀ ε₀).toKanCubicalSet.obj m → E.obj m := fun y ↦
    boxHomAct E (boxHomFactorInsert y.1.down (Classical.choose y.2).1)
      (eFaces ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩)
  have hgStep : ∀ {m k : ℕ} (y : (standardHorn.{u} n i₀ ε₀).toKanCubicalSet.obj m)
      (y' : (standardHorn.{u} n i₀ ε₀).toKanCubicalSet.obj k) (α : BoxHom k m),
      y'.1.down = BoxHom.comp y.1.down α → gApp y' = boxHomAct E α (gApp y) := by
    intro _ _ y y' α hy'
    let p₁ := Classical.choose y.2; have hp₁ := Classical.choose_spec y.2
    let p₂ := Classical.choose y'.2; have hp₂ := Classical.choose_spec y'.2
    have hp₁' : y'.1.down.coord p₁.1 = Sum.inl p₁.2 := by rw [hy', boxHom_comp_coord, hp₁.2]
    dsimp only [gApp]
    rw [hcmp y'.1.down ⟨p₂, hp₂.1⟩ ⟨p₁, hp₁.1⟩ hp₂.2 hp₁',
      show boxHomFactorInsert y'.1.down p₁.1 =
        BoxHom.comp (boxHomFactorInsert y.1.down p₁.1) α from by rw [hy']; rfl, boxHomAct_comp]
  let g : (standardHorn.{u} n i₀ ε₀).toKanCubicalSet ⟶ E :=
    { app := fun _ y ↦ gApp y
      map_face := fun i ε y ↦ (hgStep y _ (BoxHom.insert i ε) rfl).trans (boxHomAct_insert ..)
      map_degen := fun i y ↦ (hgStep y _ (BoxHom.proj i) rfl).trans (boxHomAct_proj ..) }
  have hcomm : (standardHorn.{u} n i₀ ε₀).subtypeHom ≫ standardCubeMap B bCube = g ≫ p := by
    refine KanCubicalSet.Hom.ext (funext fun m ↦ funext fun y ↦ ?_)
    let p₀ := Classical.choose y.2; have hp₀ := Classical.choose_spec y.2
    change boxHomAct B y.1.down bCube = p.app m (gApp y)
    rw [boxHomAct_natural, hproj ⟨p₀, hp₀.1⟩, ← boxHomAct_insert, ← boxHomAct_comp,
      insert_comp_boxHomFactorInsert y.1.down p₀.1 p₀.2 hp₀.2]
  obtain ⟨h, hh, hhp⟩ := hrlp i₀ ε₀ g (standardCubeMap B bCube) hcomm
  refine ⟨h.app (n + 1) ⟨BoxHom.id (n + 1)⟩, fun q ↦ ?_, ?_⟩
  · let yq : (standardHorn.{u} n i₀ ε₀).toKanCubicalSet.obj n :=
      ⟨⟨BoxHom.insert q.1.1 q.1.2⟩, q.1, q.2, by rw [boxHom_insert_coord, Fin.insertNth_apply_same]⟩
    have hhy := congrArg (fun f : (standardHorn.{u} n i₀ ε₀).toKanCubicalSet ⟶ E ↦ f.app n yq) hh
    have hlhs : E.face q.1.1 q.1.2 (h.app (n + 1) ⟨BoxHom.id (n + 1)⟩) =
        h.app n ⟨BoxHom.insert q.1.1 q.1.2⟩ := by
      rw [standardCubeHom_app_eq h (BoxHom.insert q.1.1 q.1.2), boxHomAct_insert]
    have hrhs : g.app n yq = eFaces q := by
      let p₀ := Classical.choose yq.2; have hp₀ := Classical.choose_spec yq.2
      have hid : boxHomFactorInsert (BoxHom.insert q.1.1 q.1.2) q.1.1 = BoxHom.id n := by
        ext r; rw [boxHom_id_coord]
        exact (boxHom_insert_coord _ _ _).trans (Fin.insertNth_apply_succAbove _ _ _ _)
      have hqc : (BoxHom.insert q.1.1 q.1.2).coord q.1.1 = Sum.inl q.1.2 :=
        (boxHom_insert_coord _ _ _).trans (Fin.insertNth_apply_same _ _ _)
      dsimp only [g, gApp]
      rw [hcmp (BoxHom.insert q.1.1 q.1.2) ⟨p₀, hp₀.1⟩ q hp₀.2 hqc, hid, boxHomAct_id]
    exact hlhs.trans (hhy.trans hrhs)
  · have he := congrArg (fun f : standardCube.{u} (n + 1) ⟶ B ↦
      f.app (n + 1) ⟨BoxHom.id (n + 1)⟩) hhp
    change p.app (n + 1) (h.app (n + 1) ⟨BoxHom.id (n + 1)⟩) =
      boxHomAct B (BoxHom.id (n + 1)) bCube at he
    rwa [boxHomAct_id] at he

/-! ### 6. Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness: on the two-point discrete space `Bool`, `kanCubicalToCubicalChainMap`
on `singularMap (! ·)` swaps two distinct $0$-chain generators in `TauCeti.CubicalChain Bool ℤ 0`.
-/
theorem exists_nontrivial_singularKanChain_swap :
    ∃ (c₀ c₁ : SingularCube Bool 0), c₀ ≠ c₁ ∧
      kanCubicalToCubicalChainMap ℤ
        (singularMap ⟨Bool.not, continuous_of_discreteTopology⟩) 0 (single c₀ 1) = single c₁ 1 := by
  refine ⟨SingularCube.point false, SingularCube.point true, fun h ↦ ?_, ?_⟩
  · have hv := congrArg (fun f : SingularCube Bool 0 ↦ f (fun i ↦ i.elim0)) h
    simp only [SingularCube.point_apply] at hv; exact Bool.false_ne_true hv
  · rw [kanCubicalToCubicalChainMap_singularMap, CubicalChain.map_single]
    congr 1; ext x; simp [SingularCube.point_apply]

/-- Non-vacuity witness for `boxHom_kanFilling_boundary_lift`: the terminal Kan fibration on
`singularCubicalSet PUnit` satisfies the box-category horn lifting property in every degree. -/
private theorem singularPUnit_standardHorn_lift_witness {n : ℕ} (i₀ : Fin (n + 1)) (ε₀ : CubeSign)
    (g : (standardHorn.{0} n i₀ ε₀).toKanCubicalSet ⟶ singularCubicalSet PUnit) :
    ∃ h : standardCube.{0} (n + 1) ⟶ singularCubicalSet PUnit,
      (standardHorn.{0} n i₀ ε₀).subtypeHom ≫ h = g :=
  isKanSet_standardHorn_extension isCombinatoriallyContractible_singularPUnit.isKanSet i₀ ε₀ g

end PaperLib.AlgebraicTopology.CubicalKanChains
