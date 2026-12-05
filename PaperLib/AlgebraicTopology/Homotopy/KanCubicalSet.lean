/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Constructions.SumProd

/-!
# Cubical Sets without Connections, Standard Cubes, Block Singular Sets, and Realization

This module develops the categorical and geometric foundations of cubical sets without connections
(following D. M. Kan, *Abstract Homotopy. I*, Proc. Nat. Acad. Sci. U.S.A. 41 (1955), 1092–1096;
R. Antolini, *Geometric realisations of cubical sets with connections, and classifying spaces of
categories*, Appl. Categ. Structures 8 (2000), 373–386; J. F. Jardine, *Categorical homotopy
theory*, Homology Homotopy Appl. 8 (2006), 71–144):

1. **Co-cubical face insertions and degeneracy projections**: coordinate polarity `CubeSign`
   (`{±1}`), Euclidean insertions `euclInsert` and projections `euclProj` on
   `EuclideanSpace ℝ (Fin n)`, unit-cube insertions `cubeInsert` and projections `cubeProj` on
   `[-1, 1]^n`, smoothness/continuity, and the five co-cubical identities.
2. **Cubical sets, morphisms, subobjects, basepoints, and standard cubes**: graded cubical sets
   `KanCubicalSet`, cubical maps `KanCubicalSet.Hom` (`CategoryTheory.Category`), terminal and
   binary product cubical sets, iterated basepoint cubes `baseCube`, cubical subsets `SubcubicalSet`
   (`CompleteLattice`, preimages, images, ambient inclusions, fibers), box category morphisms
   `BoxHom`, standard $k$-cubes `standardCube`, and top-cell evaluation `standardCubeEval`.
3. **Singular, block-singular, and geometric-realization functors**: singular cubical sets
   `singularCubicalSet`, Euclidean block maps `IsBlockMap`, asymptotic faces `blockFace`, block
   singular cubical sets `blockSingularCubicalSet`, clamping elongation `elongateSingular`, the
   asymptotically local-and-stable subset criterion `subcubicalSetOfLocalStable`, and geometric
   realization `geometricRealization` with its adjunction unit `realizationUnit`.

## Main declarations

* `AlgebraicTopology.CubeSign`, `AlgebraicTopology.KanCubicalSet`,
  `AlgebraicTopology.KanCubicalSet.signReal`, `AlgebraicTopology.KanCubicalSet.EuclCube`,
  `AlgebraicTopology.KanCubicalSet.UnitCube`, `AlgebraicTopology.KanCubicalSet.euclInsert`,
  `AlgebraicTopology.KanCubicalSet.euclProj`, `AlgebraicTopology.KanCubicalSet.cubeInsert`,
  `AlgebraicTopology.KanCubicalSet.cubeProj`.
* `AlgebraicTopology.KanCubicalSet.Hom`, `AlgebraicTopology.KanCubicalSet.SubcubicalSet`,
  `AlgebraicTopology.KanCubicalSet.baseCube`, `AlgebraicTopology.KanCubicalSet.terminalCubicalSet`,
  `AlgebraicTopology.KanCubicalSet.prodCubicalSet`, `AlgebraicTopology.KanCubicalSet.BoxHom`,
  `AlgebraicTopology.KanCubicalSet.standardCube`,
  `AlgebraicTopology.KanCubicalSet.standardCubeEval`.
* `AlgebraicTopology.KanCubicalSet.singularCubicalSet`,
  `AlgebraicTopology.KanCubicalSet.IsBlockMap`, `AlgebraicTopology.KanCubicalSet.blockFace`,
  `AlgebraicTopology.KanCubicalSet.blockSingularCubicalSet`,
  `AlgebraicTopology.KanCubicalSet.elongateSingular`,
  `AlgebraicTopology.KanCubicalSet.IsLocalAndStablePredicate`,
  `AlgebraicTopology.KanCubicalSet.subcubicalSetOfLocalStable`,
  `AlgebraicTopology.KanCubicalSet.geometricRealization`,
  `AlgebraicTopology.KanCubicalSet.realizationUnit`.
-/

public section

noncomputable section

open CategoryTheory Function Set
open scoped ContDiff Topology

namespace AlgebraicTopology

/-! ### 1. Cubical Sets and Co-Cubical Operations -/

/-- Face polarity $\varepsilon \in \{-, +\}$ indexing the lower ($\partial_i^-$, `.neg`) and upper
($\partial_i^+$, `.pos`) codimension-$1$ faces of an $n$-cube. -/
inductive CubeSign : Type
  /-- Lower face polarity $\varepsilon = -$ (evaluating at coordinate $-1$). -/
  | neg : CubeSign
  /-- Upper face polarity $\varepsilon = +$ (evaluating at coordinate $+1$). -/
  | pos : CubeSign
  deriving DecidableEq, Repr

namespace CubeSign

instance : Inhabited CubeSign := ⟨.neg⟩

instance : Fintype CubeSign where
  elems := {.neg, .pos}
  complete x := by cases x <;> simp

/-- Opposite face polarity (`neg ↦ pos`, `pos ↦ neg`). -/
def opp : CubeSign → CubeSign
  | .neg => .pos
  | .pos => .neg

@[simp, grind =] theorem opp_neg : opp .neg = .pos := by rfl

@[simp, grind =] theorem opp_pos : opp .pos = .neg := by rfl

@[simp, grind =]
theorem opp_opp (ε : CubeSign) : ε.opp.opp = ε := by
  cases ε <;> rfl

end CubeSign

/-- A **cubical set** without connections: a graded sequence of types `obj n` (`n : ℕ`) equipped
with codimension-1 face maps `face i ε : obj (n + 1) → obj n` (`ε : CubeSign`) and degeneracy maps
`degen i : obj n → obj (n + 1)` satisfying the five standard cubical identities. -/
structure KanCubicalSet.{u} where
  /-- The type of $n$-cubes of the cubical set. -/
  obj : ℕ → Type u
  /-- The $(i, \varepsilon)$-face map $\partial_i^\varepsilon : X_{n+1} \to X_n$. -/
  face : ∀ {n : ℕ}, Fin (n + 1) → CubeSign → obj (n + 1) → obj n
  /-- The $i$-th degeneracy map $\sigma_i : X_n \to X_{n+1}$. -/
  degen : ∀ {n : ℕ}, Fin (n + 1) → obj n → obj (n + 1)
  /-- Cubical face-face commutation: $\partial_i^{\varepsilon_1} \partial_{j+1}^{\varepsilon_2} =
  \partial_j^{\varepsilon_2} \partial_i^{\varepsilon_1}$ for $i \le j$. -/
  face_face_le : ∀ {n : ℕ} {i j : Fin (n + 1)} (_hij : i ≤ j) (ε₁ ε₂ : CubeSign)
    (x : obj (n + 2)),
    face i ε₁ (face j.succ ε₂ x) = face j ε₂ (face i.castSucc ε₁ x)
  /-- Cubical degeneracy-degeneracy commutation: $\sigma_i \sigma_j = \sigma_{j+1} \sigma_i$ for
  $i \le j$. -/
  degen_degen_le : ∀ {n : ℕ} {i j : Fin (n + 1)} (_hij : i ≤ j) (x : obj n),
    degen i.castSucc (degen j x) = degen j.succ (degen i x)
  /-- Cubical face-degeneracy commutation below the degeneracy index ($i < j + 1$). -/
  face_degen_lt : ∀ {n : ℕ} {i j : Fin (n + 1)} (_hij : i ≤ j) (ε : CubeSign) (x : obj (n + 1)),
    face i.castSucc ε (degen j.succ x) = degen j (face i ε x)
  /-- Cubical face-degeneracy cancellation at equal index: $\partial_i^\varepsilon \sigma_i =
  \mathrm{id}$. -/
  face_degen_self : ∀ {n : ℕ} (i : Fin (n + 1)) (ε : CubeSign) (x : obj n),
    face i ε (degen i x) = x
  /-- Cubical face-degeneracy commutation above the degeneracy index ($i + 1 > j$). -/
  face_degen_gt : ∀ {n : ℕ} {i j : Fin (n + 1)} (_hji : j ≤ i) (ε : CubeSign) (x : obj (n + 1)),
    face i.succ ε (degen j.castSucc x) = degen j (face i ε x)

namespace KanCubicalSet

universe u v w

attribute [simp] face_degen_self

/-! #### 1.1 Coordinate Polarities and Co-Cubical Maps -/

/-- Real sign $\pm 1 \in \mathbb{R}$ associated to a cubical face polarity (`.neg ↦ -1`,
`.pos ↦ 1`). -/
def signReal : CubeSign → ℝ
  | .neg => -1
  | .pos => 1

/-- Definitional unfolding of `KanCubicalSet.signReal`. -/
theorem signReal_def (ε : CubeSign) :
    signReal ε = match ε with | .neg => -1 | .pos => 1 := by rfl

@[simp, grind =] theorem signReal_neg : signReal .neg = -1 := by rfl

@[simp, grind =] theorem signReal_pos : signReal .pos = 1 := by rfl

@[simp, grind =]
theorem signReal_opp (ε : CubeSign) : signReal ε.opp = -signReal ε := by
  cases ε <;> simp

@[simp, grind =]
theorem signReal_mul_self (ε : CubeSign) : signReal ε * signReal ε = 1 := by
  cases ε <;> norm_num

@[simp, grind =]
theorem sq_signReal (ε : CubeSign) : signReal ε ^ 2 = 1 := by
  cases ε <;> norm_num

@[simp, grind =]
theorem abs_signReal (ε : CubeSign) : |signReal ε| = 1 := by
  cases ε <;> norm_num

/-- `signReal ε` is nonzero for every polarity `ε`. -/
theorem signReal_ne_zero (ε : CubeSign) : signReal ε ≠ 0 := by
  cases ε <;> norm_num

/-- `signReal ε` lies in the unit interval $[-1, 1]$. -/
theorem signReal_mem_Icc (ε : CubeSign) : signReal ε ∈ Icc (-1 : ℝ) 1 := by
  cases ε <;> simp

/-- Real coordinate space $\mathbb{R}^n$ equipped with the Euclidean $L^2$ metric. -/
abbrev EuclCube (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The standard topological $n$-cube $I^n = [-1, 1]^n$. -/
abbrev UnitCube (n : ℕ) : Type := Fin n → Icc (-1 : ℝ) 1

private lemma succAbove_of_val_lt {n : ℕ} {i : Fin (n + 1)} {j : Fin n} (h : j.val < i.val) :
    i.succAbove j = j.castSucc := by
  ext
  simp [Fin.succAbove, Fin.lt_def, h]

private lemma succAbove_of_le_val {n : ℕ} {i : Fin (n + 1)} {j : Fin n} (h : i.val ≤ j.val) :
    i.succAbove j = j.succ := by
  have hnot : ¬ j.val < i.val := not_lt.mpr h
  ext
  simp [Fin.succAbove, Fin.lt_def, hnot]

private lemma eq_or_exists_succAbove {n : ℕ} (i k : Fin (n + 1)) :
    k = i ∨ ∃ j : Fin n, k = i.succAbove j := by
  by_cases hki : k = i
  · exact Or.inl hki
  · right
    by_cases hlt : k.val < i.val
    · have hk : k.val < n := by have := i.isLt; omega
      refine ⟨⟨k.val, hk⟩, ?_⟩
      rw [succAbove_of_val_lt hlt]
      ext; rfl
    · have hgt : i.val < k.val := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm (Fin.val_ne_of_ne hki))
      have hk : k.val - 1 < n := by have := k.isLt; omega
      refine ⟨⟨k.val - 1, hk⟩, ?_⟩
      rw [succAbove_of_le_val (by dsimp only; omega)]
      ext; simp; omega

/-- Co-cubical Euclidean insertion $\delta_i^c : \mathbb{R}^n \to \mathbb{R}^{n+1}$ inserting $c$
into the $i$-th coordinate. -/
def euclInsert {n : ℕ} (i : Fin (n + 1)) (c : ℝ) (x : EuclCube n) : EuclCube (n + 1) :=
  WithLp.toLp 2 (i.insertNth c x.ofLp)

/-- Co-cubical Euclidean projection $p_i : \mathbb{R}^{n+1} \to \mathbb{R}^n$ omitting the $i$-th
coordinate. -/
def euclProj {n : ℕ} (i : Fin (n + 1)) (x : EuclCube (n + 1)) : EuclCube n :=
  WithLp.toLp 2 (i.removeNth x.ofLp)

/-- Definitional unfolding of `KanCubicalSet.euclInsert`. -/
theorem euclInsert_def {n : ℕ} (i : Fin (n + 1)) (c : ℝ) (x : EuclCube n) :
    euclInsert i c x = WithLp.toLp 2 (i.insertNth c x.ofLp) := by rfl

/-- Definitional unfolding of `KanCubicalSet.euclProj`. -/
theorem euclProj_def {n : ℕ} (i : Fin (n + 1)) (x : EuclCube (n + 1)) :
    euclProj i x = WithLp.toLp 2 (i.removeNth x.ofLp) := by rfl

@[simp, grind =]
theorem euclInsert_ofLp_self {n : ℕ} (i : Fin (n + 1)) (c : ℝ) (x : EuclCube n) :
    (euclInsert i c x).ofLp i = c := by
  simp [euclInsert]

@[simp, grind =]
theorem euclInsert_ofLp_succAbove {n : ℕ} (i : Fin (n + 1)) (c : ℝ) (x : EuclCube n) (j : Fin n) :
    (euclInsert i c x).ofLp (i.succAbove j) = x.ofLp j := by
  simp [euclInsert]

@[simp, grind =]
theorem euclProj_ofLp_apply {n : ℕ} (i : Fin (n + 1)) (x : EuclCube (n + 1)) (j : Fin n) :
    (euclProj i x).ofLp j = x.ofLp (i.succAbove j) := by
  simp [euclProj, Fin.removeNth]

/-- Smoothness ($C^\infty$) of `euclInsert i c`. -/
theorem contDiff_euclInsert {n : ℕ} (i : Fin (n + 1)) (c : ℝ) :
    ContDiff ℝ ∞ (euclInsert i c) := by
  rw [contDiff_euclidean]
  intro k
  obtain rfl | ⟨j, rfl⟩ := eq_or_exists_succAbove i k
  · simpa [euclInsert] using (contDiff_const : ContDiff ℝ ∞ fun _ : EuclCube n ↦ c)
  · simpa [euclInsert] using (contDiff_euclidean.mp contDiff_id j)

/-- Continuity of `euclInsert i c`. -/
theorem continuous_euclInsert {n : ℕ} (i : Fin (n + 1)) (c : ℝ) :
    Continuous (euclInsert i c) :=
  (contDiff_euclInsert i c).continuous

/-- Smoothness ($C^\infty$) of `euclProj i`. -/
theorem contDiff_euclProj {n : ℕ} (i : Fin (n + 1)) :
    ContDiff ℝ ∞ (euclProj i) := by
  rw [contDiff_euclidean]
  intro j
  simpa [euclProj, Fin.removeNth] using (contDiff_euclidean.mp contDiff_id (i.succAbove j))

/-- Continuity of `euclProj i`. -/
theorem continuous_euclProj {n : ℕ} (i : Fin (n + 1)) :
    Continuous (euclProj i) :=
  (contDiff_euclProj i).continuous

private lemma succAbove_succ_succAbove_of_le {n : ℕ} {i j : Fin (n + 1)} (hij : i ≤ j)
    (k : Fin n) :
    j.succ.succAbove (i.succAbove k) = i.castSucc.succAbove (j.succAbove k) := by
  ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
  by_cases hki : k.val < i.val
  · have hkj : k.val < j.val := lt_of_lt_of_le hki hij
    have hk1 : k.val < j.val + 1 := by omega
    simp [hki, hkj, hk1]
  · by_cases hkj : k.val < j.val
    · have hk1 : k.val + 1 < j.val + 1 := by omega
      simp [hki, hkj, hk1]
    · have hk1 : ¬ k.val + 1 < j.val + 1 := by omega
      have hk2 : ¬ k.val + 1 < i.val := by omega
      simp [hki, hkj, hk1, hk2]

/-- Co-cubical insertion-insertion identity on $\mathbb{R}^n$:
$\delta_{j+1}^d \circ \delta_i^c = \delta_i^c \circ \delta_j^d$ for $i \le j$. -/
theorem euclInsert_euclInsert_le {n : ℕ} {i j : Fin (n + 1)} (hij : i ≤ j) (c d : ℝ)
    (x : EuclCube n) :
    euclInsert j.succ d (euclInsert i c x) = euclInsert i.castSucc c (euclInsert j d x) := by
  ext k
  rcases eq_or_exists_succAbove j.succ k with hk | ⟨k', rfl⟩
  · rw [hk]
    have hkey : i.castSucc.succAbove j = j.succ := succAbove_of_le_val hij
    rw [euclInsert_ofLp_self, ← hkey, euclInsert_ofLp_succAbove, euclInsert_ofLp_self]
  · rcases eq_or_exists_succAbove i k' with hk' | ⟨k'', rfl⟩
    · rw [hk']
      have hkey : j.succ.succAbove i = i.castSucc :=
        succAbove_of_val_lt (Nat.lt_succ_of_le hij)
      rw [euclInsert_ofLp_succAbove, euclInsert_ofLp_self, hkey, euclInsert_ofLp_self]
    · rw [euclInsert_ofLp_succAbove, euclInsert_ofLp_succAbove,
        succAbove_succ_succAbove_of_le hij k'', euclInsert_ofLp_succAbove,
        euclInsert_ofLp_succAbove]

/-- Co-cubical projection-projection identity on $\mathbb{R}^{n+2}$:
$p_j \circ p_i = p_i \circ p_{j+1}$ for $i \le j$. -/
theorem euclProj_euclProj_le {n : ℕ} {i j : Fin (n + 1)} (hij : i ≤ j) (x : EuclCube (n + 2)) :
    euclProj j (euclProj i.castSucc x) = euclProj i (euclProj j.succ x) := by
  ext k
  simp only [euclProj_ofLp_apply, succAbove_succ_succAbove_of_le hij k]

/-- Co-cubical projection-insertion cancellation at equal index: $p_i \circ \delta_i^c =
\mathrm{id}$. -/
@[simp, grind =]
theorem euclProj_euclInsert_self {n : ℕ} (i : Fin (n + 1)) (c : ℝ) (x : EuclCube n) :
    euclProj i (euclInsert i c x) = x := by
  ext k
  simp

/-- Co-cubical projection-insertion identity when inserting below the projection index
($i \le j$, i.e. $i < j + 1$): $p_{j+1} \circ \delta_i^c = \delta_i^c \circ p_j$. -/
theorem euclProj_euclInsert_lt {n : ℕ} {i j : Fin (n + 1)} (hij : i ≤ j) (c : ℝ)
    (x : EuclCube (n + 1)) :
    euclProj j.succ (euclInsert i.castSucc c x) = euclInsert i c (euclProj j x) := by
  ext k
  rcases eq_or_exists_succAbove i k with hk | ⟨k', rfl⟩
  · rw [hk]
    have hkey : j.succ.succAbove i = i.castSucc :=
      succAbove_of_val_lt (Nat.lt_succ_of_le hij)
    rw [euclProj_ofLp_apply, hkey, euclInsert_ofLp_self, euclInsert_ofLp_self]
  · rw [euclProj_ofLp_apply, succAbove_succ_succAbove_of_le hij k',
      euclInsert_ofLp_succAbove, euclInsert_ofLp_succAbove, euclProj_ofLp_apply]

/-- Co-cubical projection-insertion identity when inserting above the projection index
($j \le i$, i.e. $j < i + 1$): $p_j \circ \delta_{i+1}^c = \delta_i^c \circ p_j$. -/
theorem euclProj_euclInsert_gt {n : ℕ} {i j : Fin (n + 1)} (hji : j ≤ i) (c : ℝ)
    (x : EuclCube (n + 1)) :
    euclProj j.castSucc (euclInsert i.succ c x) = euclInsert i c (euclProj j x) := by
  ext k
  rcases eq_or_exists_succAbove i k with hk | ⟨k', rfl⟩
  · rw [hk]
    have hkey : j.castSucc.succAbove i = i.succ := succAbove_of_le_val hji
    rw [euclProj_ofLp_apply, hkey, euclInsert_ofLp_self, euclInsert_ofLp_self]
  · rw [euclProj_ofLp_apply, ← succAbove_succ_succAbove_of_le hji k',
      euclInsert_ofLp_succAbove, euclInsert_ofLp_succAbove, euclProj_ofLp_apply]

/-- Co-cubical insertion on the standard unit cube $I^n = [-1, 1]^n$. -/
def cubeInsert {n : ℕ} (i : Fin (n + 1)) (ε : CubeSign) (x : UnitCube n) : UnitCube (n + 1) :=
  i.insertNth ⟨signReal ε, signReal_mem_Icc ε⟩ x

/-- Co-cubical projection on the standard unit cube $I^{n+1} \to I^n$. -/
def cubeProj {n : ℕ} (i : Fin (n + 1)) (x : UnitCube (n + 1)) : UnitCube n :=
  i.removeNth x

@[simp, grind =]
theorem cubeInsert_apply_self {n : ℕ} (i : Fin (n + 1)) (ε : CubeSign) (x : UnitCube n) :
    cubeInsert i ε x i = ⟨signReal ε, signReal_mem_Icc ε⟩ := by
  simp [cubeInsert]

@[simp, grind =]
theorem cubeInsert_apply_succAbove {n : ℕ} (i : Fin (n + 1)) (ε : CubeSign) (x : UnitCube n)
    (j : Fin n) :
    cubeInsert i ε x (i.succAbove j) = x j := by
  simp [cubeInsert]

@[simp, grind =]
theorem cubeProj_apply {n : ℕ} (i : Fin (n + 1)) (x : UnitCube (n + 1)) (j : Fin n) :
    cubeProj i x j = x (i.succAbove j) := by
  simp [cubeProj, Fin.removeNth]

/-- Continuity of `cubeInsert i ε`. -/
theorem continuous_cubeInsert {n : ℕ} (i : Fin (n + 1)) (ε : CubeSign) :
    Continuous (cubeInsert i ε) := by
  refine continuous_pi fun k ↦ ?_
  obtain rfl | ⟨j, rfl⟩ := eq_or_exists_succAbove i k
  · simpa [cubeInsert] using continuous_const
  · simpa [cubeInsert] using continuous_apply j

/-- Continuity of `cubeProj i`. -/
theorem continuous_cubeProj {n : ℕ} (i : Fin (n + 1)) :
    Continuous (cubeProj i) :=
  continuous_pi fun j ↦ by simpa [cubeProj, Fin.removeNth] using continuous_apply (i.succAbove j)

/-- Co-cubical insertion-insertion identity on `UnitCube`. -/
theorem cubeInsert_cubeInsert_le {n : ℕ} {i j : Fin (n + 1)} (hij : i ≤ j) (ε₁ ε₂ : CubeSign)
    (x : UnitCube n) :
    cubeInsert j.succ ε₂ (cubeInsert i ε₁ x) = cubeInsert i.castSucc ε₁ (cubeInsert j ε₂ x) := by
  ext k : 2
  rcases eq_or_exists_succAbove j.succ k with hk | ⟨k', rfl⟩
  · rw [hk]
    have hkey : i.castSucc.succAbove j = j.succ := succAbove_of_le_val hij
    rw [cubeInsert_apply_self, ← hkey, cubeInsert_apply_succAbove, cubeInsert_apply_self]
  · rcases eq_or_exists_succAbove i k' with hk' | ⟨k'', rfl⟩
    · rw [hk']
      have hkey : j.succ.succAbove i = i.castSucc :=
        succAbove_of_val_lt (Nat.lt_succ_of_le hij)
      rw [cubeInsert_apply_succAbove, cubeInsert_apply_self, hkey, cubeInsert_apply_self]
    · rw [cubeInsert_apply_succAbove, cubeInsert_apply_succAbove,
        succAbove_succ_succAbove_of_le hij k'', cubeInsert_apply_succAbove,
        cubeInsert_apply_succAbove]

/-- Co-cubical projection-projection identity on `UnitCube`. -/
theorem cubeProj_cubeProj_le {n : ℕ} {i j : Fin (n + 1)} (hij : i ≤ j) (x : UnitCube (n + 2)) :
    cubeProj j (cubeProj i.castSucc x) = cubeProj i (cubeProj j.succ x) := by
  ext k : 1
  simp only [cubeProj_apply, succAbove_succ_succAbove_of_le hij k]

/-- Co-cubical projection-insertion cancellation at equal index on `UnitCube`. -/
@[simp, grind =]
theorem cubeProj_cubeInsert_self {n : ℕ} (i : Fin (n + 1)) (ε : CubeSign) (x : UnitCube n) :
    cubeProj i (cubeInsert i ε x) = x := by
  ext k : 1
  simp

/-- Co-cubical projection-insertion identity below the projection index on `UnitCube`. -/
theorem cubeProj_cubeInsert_lt {n : ℕ} {i j : Fin (n + 1)} (hij : i ≤ j) (ε : CubeSign)
    (x : UnitCube (n + 1)) :
    cubeProj j.succ (cubeInsert i.castSucc ε x) = cubeInsert i ε (cubeProj j x) := by
  ext k : 1
  rcases eq_or_exists_succAbove i k with hk | ⟨k', rfl⟩
  · rw [hk]
    have hkey : j.succ.succAbove i = i.castSucc :=
      succAbove_of_val_lt (Nat.lt_succ_of_le hij)
    rw [cubeProj_apply, hkey, cubeInsert_apply_self, cubeInsert_apply_self]
  · rw [cubeProj_apply, succAbove_succ_succAbove_of_le hij k',
      cubeInsert_apply_succAbove, cubeInsert_apply_succAbove, cubeProj_apply]

/-- Co-cubical projection-insertion identity above the projection index on `UnitCube`. -/
theorem cubeProj_cubeInsert_gt {n : ℕ} {i j : Fin (n + 1)} (hji : j ≤ i) (ε : CubeSign)
    (x : UnitCube (n + 1)) :
    cubeProj j.castSucc (cubeInsert i.succ ε x) = cubeInsert i ε (cubeProj j x) := by
  ext k : 1
  rcases eq_or_exists_succAbove i k with hk | ⟨k', rfl⟩
  · rw [hk]
    have hkey : j.castSucc.succAbove i = i.succ := succAbove_of_le_val hji
    rw [cubeProj_apply, hkey, cubeInsert_apply_self, cubeInsert_apply_self]
  · rw [cubeProj_apply, ← succAbove_succ_succAbove_of_le hji k',
      cubeInsert_apply_succAbove, cubeInsert_apply_succAbove, cubeProj_apply]

/-! #### 1.2 Morphisms, Category Structure, Products, Subobjects, and Basepoints -/

/-- A **cubical map** (morphism of cubical sets) $f_\bullet : X_\bullet \to Y_\bullet$: a graded
family of maps `app n : X.obj n → Y.obj n` commuting strictly with all face and degeneracy maps. -/
@[ext]
structure Hom (X : KanCubicalSet.{u}) (Y : KanCubicalSet.{v}) where
  /-- Degree-$n$ component $f_n : X_n \to Y_n$. -/
  app : ∀ n : ℕ, X.obj n → Y.obj n
  /-- Naturality with respect to face maps $\partial_i^\varepsilon$. -/
  map_face : ∀ {n : ℕ} (i : Fin (n + 1)) (ε : CubeSign) (x : X.obj (n + 1)),
    app n (X.face i ε x) = Y.face i ε (app (n + 1) x)
  /-- Naturality with respect to degeneracy maps $\sigma_i$. -/
  map_degen : ∀ {n : ℕ} (i : Fin (n + 1)) (x : X.obj n),
    app (n + 1) (X.degen i x) = Y.degen i (app n x)

attribute [simp] Hom.map_face Hom.map_degen

/-- Identity cubical map on `X`. -/
@[expose] def Hom.id (X : KanCubicalSet.{u}) : Hom X X where
  app _ x := x
  map_face _ _ _ := rfl
  map_degen _ _ := rfl

/-- Composition of cubical maps `f.comp g`. -/
@[expose] def Hom.comp {X : KanCubicalSet.{u}} {Y : KanCubicalSet.{v}} {Z : KanCubicalSet.{w}}
    (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  app n x := g.app n (f.app n x)
  map_face i ε x := by rw [f.map_face, g.map_face]
  map_degen i x := by rw [f.map_degen, g.map_degen]

/-- Category instance on `KanCubicalSet.{u}` with morphisms `Hom`. -/
instance instCategory : Category KanCubicalSet.{u} where
  Hom := Hom
  id := Hom.id
  comp f g := Hom.comp f g
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

@[simp, grind =]
theorem id_app (X : KanCubicalSet.{u}) (n : ℕ) (x : X.obj n) :
    (𝟙 X : Hom X X).app n x = x := by rfl

@[simp, grind =]
theorem comp_app {X Y Z : KanCubicalSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (x : X.obj n) :
    (f ≫ g).app n x = g.app n (f.app n x) := by rfl

/-- The terminal cubical set $\ast_\bullet$ with a unique cube in every dimension. -/
@[expose] def terminalCubicalSet : KanCubicalSet.{u} where
  obj _ := PUnit.{u + 1}
  face _ _ _ := PUnit.unit
  degen _ _ := PUnit.unit
  face_face_le _ _ _ _ := rfl
  degen_degen_le _ _ := rfl
  face_degen_lt _ _ _ := rfl
  face_degen_self _ _ _ := rfl
  face_degen_gt _ _ _ := rfl

/-- Unique morphism into `terminalCubicalSet`. -/
@[expose] def toTerminal (X : KanCubicalSet.{u}) : X ⟶ terminalCubicalSet.{u} where
  app _ _ := PUnit.unit
  map_face _ _ _ := rfl
  map_degen _ _ := rfl

/-- Degreewise Cartesian product $(X \times Y)_\bullet$ of two cubical sets. -/
@[expose] def prodCubicalSet (X Y : KanCubicalSet.{u}) : KanCubicalSet.{u} where
  obj n := X.obj n × Y.obj n
  face i ε p := (X.face i ε p.1, Y.face i ε p.2)
  degen i p := (X.degen i p.1, Y.degen i p.2)
  face_face_le hij ε₁ ε₂ p :=
    Prod.ext (X.face_face_le hij ε₁ ε₂ p.1) (Y.face_face_le hij ε₁ ε₂ p.2)
  degen_degen_le hij p := Prod.ext (X.degen_degen_le hij p.1) (Y.degen_degen_le hij p.2)
  face_degen_lt hij ε p := Prod.ext (X.face_degen_lt hij ε p.1) (Y.face_degen_lt hij ε p.2)
  face_degen_self i ε p := Prod.ext (X.face_degen_self i ε p.1) (Y.face_degen_self i ε p.2)
  face_degen_gt hji ε p := Prod.ext (X.face_degen_gt hji ε p.1) (Y.face_degen_gt hji ε p.2)

/-- Iterated degeneracy cube $\sigma_0^n x_0 \in X_n$ associated to a basepoint $x_0 \in X_0$. -/
def baseCube (X : KanCubicalSet.{u}) (x₀ : X.obj 0) : ∀ n : ℕ, X.obj n
  | 0 => x₀
  | n + 1 => X.degen 0 (baseCube X x₀ n)

@[simp, grind =]
theorem baseCube_zero (X : KanCubicalSet.{u}) (x₀ : X.obj 0) :
    X.baseCube x₀ 0 = x₀ := by rfl

theorem baseCube_succ (X : KanCubicalSet.{u}) (x₀ : X.obj 0) (n : ℕ) :
    X.baseCube x₀ (n + 1) = X.degen 0 (X.baseCube x₀ n) := by rfl

/-- Every face of the iterated basepoint cube `X.baseCube x₀ (n + 1)` equals `X.baseCube x₀ n`. -/
@[simp, grind =]
theorem face_baseCube (X : KanCubicalSet.{u}) (x₀ : X.obj 0) :
    ∀ (n : ℕ) (i : Fin (n + 1)) (ε : CubeSign),
      X.face i ε (X.baseCube x₀ (n + 1)) = X.baseCube x₀ n
  | 0, i, ε => by
    rw [Fin.eq_zero i, baseCube_succ, X.face_degen_self]
  | n + 1, i, ε => by
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · rw [baseCube_succ, X.face_degen_self]
    · rw [baseCube_succ]
      change X.face k.succ ε (X.degen (0 : Fin (n + 1)).castSucc (X.baseCube x₀ (n + 1))) = _
      rw [X.face_degen_gt (Fin.zero_le k) ε, face_baseCube X x₀ n k ε, baseCube_succ]

/-- Every degeneracy of `X.baseCube x₀ n` equals `X.baseCube x₀ (n + 1)`. -/
@[simp, grind =]
theorem degen_baseCube (X : KanCubicalSet.{u}) (x₀ : X.obj 0) :
    ∀ (n : ℕ) (i : Fin (n + 1)), X.degen i (X.baseCube x₀ n) = X.baseCube x₀ (n + 1)
  | 0, i => by
    rw [Fin.eq_zero i, baseCube_succ]
  | n + 1, i => by
    refine Fin.cases rfl (fun k ↦ ?_) i
    rw [baseCube_succ, ← X.degen_degen_le (Fin.zero_le k), degen_baseCube X x₀ n k]
    rfl

/-- Cubical maps preserve iterated basepoint cubes. -/
@[simp, grind =]
theorem Hom.map_baseCube {X : KanCubicalSet.{u}} {Y : KanCubicalSet.{v}} (f : Hom X Y)
    (x₀ : X.obj 0) : ∀ n : ℕ, f.app n (X.baseCube x₀ n) = Y.baseCube (f.app 0 x₀) n
  | 0 => rfl
  | n + 1 => by
    rw [baseCube_succ, f.map_degen, Hom.map_baseCube f x₀ n, baseCube_succ]

/-- A **cubical subset** $A_\bullet \subseteq X_\bullet$: a graded family of subsets closed under
all face and degeneracy maps. -/
@[ext]
structure SubcubicalSet (X : KanCubicalSet.{u}) where
  /-- Degree-$n$ subset $A_n \subseteq X_n$. -/
  carrier : ∀ n : ℕ, Set (X.obj n)
  /-- Closure under face maps $\partial_i^\varepsilon$. -/
  face_mem : ∀ {n : ℕ} {x : X.obj (n + 1)} (i : Fin (n + 1)) (ε : CubeSign),
    x ∈ carrier (n + 1) → X.face i ε x ∈ carrier n
  /-- Closure under degeneracy maps $\sigma_i$. -/
  degen_mem : ∀ {n : ℕ} {x : X.obj n} (i : Fin (n + 1)),
    x ∈ carrier n → X.degen i x ∈ carrier (n + 1)

namespace SubcubicalSet

variable {X Y : KanCubicalSet.{u}}

/-- The underlying `KanCubicalSet` of a cubical subset $A_\bullet \subseteq X_\bullet$. -/
@[expose] def toKanCubicalSet (A : SubcubicalSet X) : KanCubicalSet.{u} where
  obj n := {x : X.obj n // x ∈ A.carrier n}
  face i ε x := ⟨X.face i ε x.1, A.face_mem i ε x.2⟩
  degen i x := ⟨X.degen i x.1, A.degen_mem i x.2⟩
  face_face_le hij ε₁ ε₂ x := Subtype.ext (X.face_face_le hij ε₁ ε₂ x.1)
  degen_degen_le hij x := Subtype.ext (X.degen_degen_le hij x.1)
  face_degen_lt hij ε x := Subtype.ext (X.face_degen_lt hij ε x.1)
  face_degen_self i ε x := Subtype.ext (X.face_degen_self i ε x.1)
  face_degen_gt hji ε x := Subtype.ext (X.face_degen_gt hji ε x.1)

/-- Canonical ambient inclusion morphism $A_\bullet \hookrightarrow X_\bullet$. -/
@[expose] def subtypeHom (A : SubcubicalSet X) : A.toKanCubicalSet ⟶ X where
  app _ x := x.1
  map_face _ _ _ := rfl
  map_degen _ _ := rfl

@[simp, grind =]
theorem subtypeHom_app (A : SubcubicalSet X) (n : ℕ) (x : A.toKanCubicalSet.obj n) :
    A.subtypeHom.app n x = x.1 := by rfl

/-- Preimage cubical subset $f_\bullet^{-1}(B_\bullet) \subseteq X_\bullet$. -/
@[expose] def comap (f : X ⟶ Y) (B : SubcubicalSet Y) : SubcubicalSet X where
  carrier n := f.app n ⁻¹' B.carrier n
  face_mem := fun {n x} i ε hx ↦ by
    change f.app n (X.face i ε x) ∈ B.carrier n
    rw [f.map_face]
    exact B.face_mem i ε hx
  degen_mem := fun {n x} i hx ↦ by
    change f.app (n + 1) (X.degen i x) ∈ B.carrier (n + 1)
    rw [f.map_degen]
    exact B.degen_mem i hx

/-- Image cubical subset $f_\bullet(A_\bullet) \subseteq Y_\bullet$. -/
@[expose] def map (f : X ⟶ Y) (A : SubcubicalSet X) : SubcubicalSet Y where
  carrier n := f.app n '' A.carrier n
  face_mem := fun i ε ↦ by
    rintro ⟨x, hx, rfl⟩
    exact ⟨X.face i ε x, A.face_mem i ε hx, f.map_face i ε x⟩
  degen_mem := fun i ↦ by
    rintro ⟨x, hx, rfl⟩
    exact ⟨X.degen i x, A.degen_mem i hx, f.map_degen i x⟩

/-- The singleton basepoint cubical subset $\{x_0\}_\bullet$ consisting of iterated degeneracies
of $x_0 \in X_0$. -/
@[expose] def ofBasepoint (X : KanCubicalSet.{u}) (x₀ : X.obj 0) : SubcubicalSet X where
  carrier n := {X.baseCube x₀ n}
  face_mem := fun i ε hx ↦ by
    rw [mem_singleton_iff] at hx ⊢
    rw [hx, X.face_baseCube]
  degen_mem := fun i hx ↦ by
    rw [mem_singleton_iff] at hx ⊢
    rw [hx, X.degen_baseCube]

/-- Preimage fiber $p_\bullet^{-1}(\{b_0\}) \subseteq E_\bullet$ of a cubical map over a basepoint
$b_0 \in B_0$. -/
@[expose] def fiber (p : X ⟶ Y) (b₀ : Y.obj 0) : SubcubicalSet X :=
  comap p (ofBasepoint Y b₀)

@[simp, grind =]
theorem mem_fiber_iff (p : X ⟶ Y) (b₀ : Y.obj 0) {n : ℕ} {x : X.obj n} :
    x ∈ (fiber p b₀).carrier n ↔ p.app n x = Y.baseCube b₀ n := by
  rfl

/-- Complete lattice structure on `SubcubicalSet X` ordered by degreewise inclusion. -/
instance instCompleteLattice : CompleteLattice (SubcubicalSet X) where
  le A B := ∀ n, A.carrier n ≤ B.carrier n
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 n := (h1 n).trans (h2 n)
  le_antisymm _ _ h1 h2 := SubcubicalSet.ext (funext fun n ↦ Set.Subset.antisymm (h1 n) (h2 n))
  sup A B :=
    { carrier := fun n ↦ A.carrier n ∪ B.carrier n
      face_mem := fun i ε h ↦ h.elim (Or.inl ∘ A.face_mem i ε) (Or.inr ∘ B.face_mem i ε)
      degen_mem := fun i h ↦ h.elim (Or.inl ∘ A.degen_mem i) (Or.inr ∘ B.degen_mem i) }
  le_sup_left _ _ _ := subset_union_left
  le_sup_right _ _ _ := subset_union_right
  sup_le _ _ _ h1 h2 n := union_subset (h1 n) (h2 n)
  inf A B :=
    { carrier := fun n ↦ A.carrier n ∩ B.carrier n
      face_mem := fun i ε h ↦ ⟨A.face_mem i ε h.1, B.face_mem i ε h.2⟩
      degen_mem := fun i h ↦ ⟨A.degen_mem i h.1, B.degen_mem i h.2⟩ }
  inf_le_left _ _ _ := inter_subset_left
  inf_le_right _ _ _ := inter_subset_right
  le_inf _ _ _ h1 h2 n := subset_inter (h1 n) (h2 n)
  sSup S :=
    { carrier := fun n ↦ ⋃ A ∈ S, A.carrier n
      face_mem := fun i ε h ↦ by
        rcases mem_iUnion₂.mp h with ⟨A, hA, hx⟩
        exact mem_iUnion₂.mpr ⟨A, hA, SubcubicalSet.face_mem A i ε hx⟩
      degen_mem := fun i h ↦ by
        rcases mem_iUnion₂.mp h with ⟨A, hA, hx⟩
        exact mem_iUnion₂.mpr ⟨A, hA, SubcubicalSet.degen_mem A i hx⟩ }
  isLUB_sSup _ :=
    ⟨fun A hA _ _ hx ↦ mem_iUnion₂.mpr ⟨A, hA, hx⟩,
      fun _ hB _ _ hx ↦ by
        rcases mem_iUnion₂.mp hx with ⟨A, hA, hxA⟩
        exact hB hA _ hxA⟩
  sInf S :=
    { carrier := fun n ↦ ⋂ A ∈ S, A.carrier n
      face_mem := fun i ε h ↦ mem_iInter₂.mpr fun A hA ↦
        SubcubicalSet.face_mem A i ε (mem_iInter₂.mp h A hA)
      degen_mem := fun i h ↦ mem_iInter₂.mpr fun A hA ↦
        SubcubicalSet.degen_mem A i (mem_iInter₂.mp h A hA) }
  isGLB_sInf _ :=
    ⟨fun A hA _ _ hx ↦ mem_iInter₂.mp hx A hA,
      fun _ hB _ _ hx ↦ mem_iInter₂.mpr fun A hA ↦ hB hA _ hx⟩
  top :=
    { carrier := fun _ ↦ univ
      face_mem := fun _ _ _ ↦ trivial
      degen_mem := fun _ _ ↦ trivial }
  le_top _ _ _ _ := trivial
  bot :=
    { carrier := fun _ ↦ ∅
      face_mem := fun _ _ h ↦ False.elim h
      degen_mem := fun _ h ↦ False.elim h }
  bot_le _ _ := empty_subset _

end SubcubicalSet

/-! #### 1.3 Box Category Morphisms and Standard Cubical Cubes -/

/-- A morphism $\varphi \in \mathrm{Hom}_\Box(I^m, I^k)$ in the box category without connections:
each target coordinate $b \in \mathrm{Fin}\,k$ is either fixed at a constant sign
$\mathrm{inl}\,\varepsilon$ ($\varepsilon \in \{\pm 1\}$) or extracted from a source coordinate
$\mathrm{inr}\,a$ ($a \in \mathrm{Fin}\,m$), strictly preserving the order of variable indices. -/
@[ext]
structure BoxHom (m k : ℕ) where
  /-- Coordinate specification of the box morphism. -/
  coord : Fin k → CubeSign ⊕ Fin m
  /-- Strict monotonicity on variable coordinates. -/
  strictMono_var : ∀ ⦃b₁ b₂ : Fin k⦄ ⦃a₁ a₂ : Fin m⦄,
    b₁ < b₂ → coord b₁ = Sum.inr a₁ → coord b₂ = Sum.inr a₂ → a₁ < a₂

namespace BoxHom

/-- Identity box morphism $\mathrm{id}_{I^n} \in \mathrm{Hom}_\Box(I^n, I^n)$. -/
@[expose] def id (n : ℕ) : BoxHom n n where
  coord a := Sum.inr a
  strictMono_var {_ _ _ _} hlt h1 h2 := by
    cases h1; cases h2; exact hlt

/-- Composition $\psi \circ \varphi \in \mathrm{Hom}_\Box(I^m, I^l)$ of box morphisms. -/
@[expose] def comp {m n l : ℕ} (ψ : BoxHom n l) (φ : BoxHom m n) : BoxHom m l where
  coord c :=
    match ψ.coord c with
    | Sum.inl ε => Sum.inl ε
    | Sum.inr b => φ.coord b
  strictMono_var {c₁ c₂ a₁ a₂} hlt h1 h2 := by
    cases hc₁ : ψ.coord c₁ with
    | inl ε =>
      rw [hc₁] at h1
      nomatch h1
    | inr b₁ =>
      cases hc₂ : ψ.coord c₂ with
      | inl ε =>
        rw [hc₂] at h2
        nomatch h2
      | inr b₂ =>
        rw [hc₁] at h1
        rw [hc₂] at h2
        exact φ.strictMono_var (ψ.strictMono_var hlt hc₁ hc₂) h1 h2

/-- Co-face box morphism $\delta_i^\varepsilon \in \mathrm{Hom}_\Box(I^n, I^{n+1})$. -/
@[expose] def insert {n : ℕ} (i : Fin (n + 1)) (ε : CubeSign) : BoxHom n (n + 1) where
  coord := i.insertNth (Sum.inl ε) Sum.inr
  strictMono_var {k₁ k₂ a₁ a₂} hlt h1 h2 := by
    rcases eq_or_exists_succAbove i k₁ with hk₁ | ⟨j₁, rfl⟩
    · rw [hk₁] at h1; simp at h1
    · rcases eq_or_exists_succAbove i k₂ with hk₂ | ⟨j₂, rfl⟩
      · rw [hk₂] at h2; simp at h2
      · simp only [Fin.insertNth_apply_succAbove, Sum.inr.injEq] at h1 h2
        subst h1; subst h2
        exact Fin.succAbove_lt_succAbove_iff.mp hlt

/-- Co-degeneracy box morphism $p_i \in \mathrm{Hom}_\Box(I^{n+1}, I^n)$. -/
@[expose] def proj {n : ℕ} (i : Fin (n + 1)) : BoxHom (n + 1) n where
  coord j := Sum.inr (i.succAbove j)
  strictMono_var {_ _ _ _} hlt h1 h2 := by
    cases h1; cases h2
    exact Fin.succAbove_lt_succAbove_iff.mpr hlt

/-- Geometric realization of `φ : BoxHom m k` on the Euclidean spaces $\mathbb{R}^m \to
\mathbb{R}^k$. -/
def evalEucl {m k : ℕ} (φ : BoxHom m k) (x : EuclCube m) : EuclCube k :=
  WithLp.toLp 2 fun b ↦
    match φ.coord b with
    | Sum.inl ε => signReal ε
    | Sum.inr a => x.ofLp a

/-- Geometric realization of `φ : BoxHom m k` on the unit cubes $I^m \to I^k$. -/
def evalUnit {m k : ℕ} (φ : BoxHom m k) (x : UnitCube m) : UnitCube k :=
  fun b ↦
    match φ.coord b with
    | Sum.inl ε => ⟨signReal ε, signReal_mem_Icc ε⟩
    | Sum.inr a => x a

@[simp, grind =]
theorem comp_assoc {m n l r : ℕ} (χ : BoxHom l r) (ψ : BoxHom n l) (φ : BoxHom m n) :
    comp (comp χ ψ) φ = comp χ (comp ψ φ) := by
  ext c
  dsimp only [comp]
  cases χ.coord c <;> rfl

@[simp, grind =]
theorem id_comp {m k : ℕ} (φ : BoxHom m k) : comp (id k) φ = φ := by
  ext b
  rfl

@[simp, grind =]
theorem comp_id {m k : ℕ} (φ : BoxHom m k) : comp φ (id m) = φ := by
  ext b
  dsimp only [comp, id]
  cases φ.coord b <;> rfl

theorem insert_comp_insert_le {n : ℕ} {i j : Fin (n + 1)} (hij : i ≤ j) (ε₁ ε₂ : CubeSign) :
    comp (insert j.succ ε₂) (insert i ε₁) = comp (insert i.castSucc ε₁) (insert j ε₂) := by
  ext k
  rcases eq_or_exists_succAbove j.succ k with hk | ⟨k', rfl⟩
  · rw [hk]
    have hkey : i.castSucc.succAbove j = j.succ := succAbove_of_le_val hij
    simp [comp, insert, ← hkey]
  · rcases eq_or_exists_succAbove i k' with hk' | ⟨k'', rfl⟩
    · rw [hk']
      have hkey : j.succ.succAbove i = i.castSucc :=
        succAbove_of_val_lt (Nat.lt_succ_of_le hij)
      simp only [comp, insert, hkey.symm, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
    · simp only [comp, insert, Fin.insertNth_apply_succAbove]
      rw [succAbove_succ_succAbove_of_le hij k'']
      simp

theorem proj_comp_proj_le {n : ℕ} {i j : Fin (n + 1)} (hij : i ≤ j) :
    comp (proj j) (proj i.castSucc) = comp (proj i) (proj j.succ) := by
  ext k
  simp [comp, proj, succAbove_succ_succAbove_of_le hij k]

@[simp, grind =]
theorem proj_comp_insert_self {n : ℕ} (i : Fin (n + 1)) (ε : CubeSign) :
    comp (proj i) (insert i ε) = id n := by
  ext k
  simp [comp, proj, insert, id]

theorem proj_comp_insert_lt {n : ℕ} {i j : Fin (n + 1)} (hij : i ≤ j) (ε : CubeSign) :
    comp (proj j.succ) (insert i.castSucc ε) = comp (insert i ε) (proj j) := by
  ext k
  rcases eq_or_exists_succAbove i k with hk | ⟨k', rfl⟩
  · rw [hk]
    have hkey : j.succ.succAbove i = i.castSucc :=
      succAbove_of_val_lt (Nat.lt_succ_of_le hij)
    simp [comp, proj, insert, hkey]
  · simp [comp, proj, insert, succAbove_succ_succAbove_of_le hij k']

theorem proj_comp_insert_gt {n : ℕ} {i j : Fin (n + 1)} (hji : j ≤ i) (ε : CubeSign) :
    comp (proj j.castSucc) (insert i.succ ε) = comp (insert i ε) (proj j) := by
  ext k
  rcases eq_or_exists_succAbove i k with hk | ⟨k', rfl⟩
  · rw [hk]
    have hkey : j.castSucc.succAbove i = i.succ := succAbove_of_le_val hji
    simp [comp, proj, insert, hkey]
  · simp [comp, proj, insert, ← succAbove_succ_succAbove_of_le hji k']

end BoxHom

/-- The **standard cubical $k$-cube** $\Box[k]_\bullet$ (`ULift`-polymorphic in universe `u`),
whose $m$-cubes are box morphisms $\mathrm{Hom}_\Box(I^m, I^k)$. -/
@[expose] def standardCube (k : ℕ) : KanCubicalSet.{u} where
  obj m := ULift.{u} (BoxHom m k)
  face i ε φ := ⟨BoxHom.comp φ.down (BoxHom.insert i ε)⟩
  degen i φ := ⟨BoxHom.comp φ.down (BoxHom.proj i)⟩
  face_face_le hij ε₁ ε₂ φ := by
    ext : 1
    simp [BoxHom.comp_assoc, BoxHom.insert_comp_insert_le hij ε₁ ε₂]
  degen_degen_le hij φ := by
    ext : 1
    simp [BoxHom.comp_assoc, BoxHom.proj_comp_proj_le hij]
  face_degen_lt hij ε φ := by
    ext : 1
    simp [BoxHom.comp_assoc, BoxHom.proj_comp_insert_lt hij ε]
  face_degen_self i ε φ := by
    ext : 1
    simp [BoxHom.comp_assoc]
  face_degen_gt hji ε φ := by
    ext : 1
    simp [BoxHom.comp_assoc, BoxHom.proj_comp_insert_gt hji ε]

/-- Evaluation at the top identity cell $\mathrm{id}_{I^k} \in \Box[k]_k$, sending a cubical map
$f_\bullet : \Box[k]_\bullet \to X_\bullet$ to $f_k(\mathrm{id}_{I^k}) \in X_k$. -/
def standardCubeEval {k : ℕ} {X : KanCubicalSet.{u}} (f : standardCube.{u} k ⟶ X) : X.obj k :=
  f.app k ⟨BoxHom.id k⟩

/-! ### 2. Singular Cubical Sets, Block Singular Sets, and Geometric Realization -/

/-- The **singular cubical set** $S_\bullet(T)$ of a topological space $T$, with $n$-cubes
$C(I^n, T)$ and connecting maps given by precomposition with `cubeInsert` and `cubeProj`. -/
@[expose] def singularCubicalSet (T : Type u) [TopologicalSpace T] : KanCubicalSet.{u} where
  obj n := C(UnitCube n, T)
  face i ε s := s.comp ⟨cubeInsert i ε, continuous_cubeInsert i ε⟩
  degen i s := s.comp ⟨cubeProj i, continuous_cubeProj i⟩
  face_face_le hij ε₁ ε₂ s := by
    ext x
    simp [cubeInsert_cubeInsert_le hij ε₁ ε₂ x]
  degen_degen_le hij s := by
    ext x
    simp [cubeProj_cubeProj_le hij x]
  face_degen_lt hij ε s := by
    ext x
    simp [cubeProj_cubeInsert_lt hij ε x]
  face_degen_self _ _ _ := by
    ext x
    simp
  face_degen_gt hji ε s := by
    ext x
    simp [cubeProj_cubeInsert_gt hji ε x]

/-- Functorial action of `singularCubicalSet` on a continuous map $f : T \to T'$. -/
@[expose] def singularMap {T : Type u} {T' : Type v} [TopologicalSpace T] [TopologicalSpace T']
    (f : C(T, T')) : Hom (singularCubicalSet T) (singularCubicalSet T') where
  app _ s := f.comp s
  map_face _ _ _ := ContinuousMap.ext fun _ ↦ rfl
  map_degen _ _ := ContinuousMap.ext fun _ ↦ rfl

/-- Clamping of real coordinates onto $[-1, 1]$ (`max (-1) (min 1 t)`). -/
def clampUnit (t : ℝ) : Icc (-1 : ℝ) 1 :=
  ⟨max (-1) (min 1 t), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Continuity of `clampUnit`. -/
theorem continuous_clampUnit : Continuous clampUnit :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

@[simp, grind =]
theorem clampUnit_coe (t : Icc (-1 : ℝ) 1) : clampUnit (t : ℝ) = t := by
  ext
  simp [clampUnit, min_eq_right t.2.2, max_eq_right t.2.1]

/-- `clampUnit` equals $-1$ for $t \le -1$. -/
theorem clampUnit_of_le_neg_one {t : ℝ} (ht : t ≤ -1) :
    clampUnit t = ⟨-1, by norm_num, by norm_num⟩ := by
  ext
  have hmin : min 1 t = t := min_eq_right (by linarith)
  simp [clampUnit, hmin, max_eq_left ht]

/-- `clampUnit` equals $1$ for $1 \le t$. -/
theorem clampUnit_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    clampUnit t = ⟨1, by norm_num, by norm_num⟩ := by
  ext
  simp [clampUnit, min_eq_left ht]

/-- A map $f : \mathbb{R}^n \to T$ is a **block map** if there exists a radius $\rho > 0$ outside
which $f$ is independent of each coordinate $x_i$ on the half-spaces
$\{\varepsilon x_i \ge \rho\}$. -/
@[expose] def IsBlockMap {n : ℕ} {T : Type*} (f : EuclCube n → T) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ (x : EuclCube n) (i : Fin n) (ε : CubeSign),
    ρ ≤ signReal ε * x.ofLp i →
      f x = f (WithLp.toLp 2 (Function.update x.ofLp i (signReal ε * ρ)))

/-- Definitional unfolding of `KanCubicalSet.IsBlockMap`. -/
theorem isBlockMap_def {n : ℕ} {T : Type*} (f : EuclCube n → T) :
    IsBlockMap f = (∃ ρ : ℝ, 0 < ρ ∧ ∀ (x : EuclCube n) (i : Fin n) (ε : CubeSign),
      ρ ≤ signReal ε * x.ofLp i →
        f x = f (WithLp.toLp 2 (Function.update x.ofLp i (signReal ε * ρ)))) := by rfl

/-- Constant maps are block maps with radius $\rho = 1$. -/
theorem isBlockMap_const {n : ℕ} {T : Type*} (c : T) :
    IsBlockMap (fun _ : EuclCube n ↦ c) :=
  ⟨1, one_pos, fun _ _ _ _ ↦ rfl⟩

/-- Any radius $R \ge \rho$ also witnesses the block condition of `f`. -/
theorem isBlockMap_of_le {n : ℕ} {T : Type*} {f : EuclCube n → T} {ρ R : ℝ}
    (hf : ∀ (x : EuclCube n) (i : Fin n) (ε : CubeSign),
      ρ ≤ signReal ε * x.ofLp i →
        f x = f (WithLp.toLp 2 (Function.update x.ofLp i (signReal ε * ρ))))
    (hR : ρ ≤ R) (x : EuclCube n) (i : Fin n) (ε : CubeSign)
    (hx : R ≤ signReal ε * x.ofLp i) :
    f x = f (WithLp.toLp 2 (Function.update x.ofLp i (signReal ε * R))) := by
  have hxρ : ρ ≤ signReal ε * x.ofLp i := hR.trans hx
  let xR : EuclCube n := WithLp.toLp 2 (Function.update x.ofLp i (signReal ε * R))
  have hxR : ρ ≤ signReal ε * xR.ofLp i := by
    have hmul : signReal ε * (signReal ε * R) = R := by
      rw [← mul_assoc, signReal_mul_self, one_mul]
    simp [xR, hmul, hR]
  have hupd : Function.update xR.ofLp i (signReal ε * ρ) =
      Function.update x.ofLp i (signReal ε * ρ) := by
    simp [xR]
  rw [hf x i ε hxρ, hf xR i ε hxR, hupd]

/-- Asymptotic slice $\partial_i^\varepsilon f =
\lim_{R \to \infty} f \circ \delta_i^{R\varepsilon}$ of a block map $f : \mathbb{R}^{n+1} \to T$,
evaluated at a witness radius. -/
def blockFace {n : ℕ} {T : Type*} (i : Fin (n + 1)) (ε : CubeSign)
    (f : EuclCube (n + 1) → T) (hf : IsBlockMap f) (y : EuclCube n) : T :=
  f (euclInsert i (signReal ε * Classical.choose hf) y)

/-- `blockFace` agrees with `f (euclInsert i (signReal ε * R) y)` for every radius $R$ at least
`max ρ (Classical.choose hf)`. -/
theorem blockFace_eq_of_radius {n : ℕ} {T : Type*} (i : Fin (n + 1)) (ε : CubeSign)
    {f : EuclCube (n + 1) → T} (hf : IsBlockMap f) {ρ R : ℝ}
    (hR : max ρ (Classical.choose hf) ≤ R) (y : EuclCube n) :
    blockFace i ε f hf y = f (euclInsert i (signReal ε * R) y) := by
  have h0 := Classical.choose_spec hf
  have hR₀ : Classical.choose hf ≤ R := (le_max_right ρ (Classical.choose hf)).trans hR
  let zR : EuclCube (n + 1) := euclInsert i (signReal ε * R) y
  have hz₀ : Classical.choose hf ≤ signReal ε * zR.ofLp i := by
    have hmul : signReal ε * (signReal ε * R) = R := by
      rw [← mul_assoc, signReal_mul_self, one_mul]
    simpa [zR, hmul] using hR₀
  have hupd : WithLp.toLp 2 (Function.update zR.ofLp i (signReal ε * Classical.choose hf)) =
      euclInsert i (signReal ε * Classical.choose hf) y := by
    ext k
    obtain rfl | ⟨j, rfl⟩ := eq_or_exists_succAbove i k
    · simp [zR]
    · simp [zR]
  rw [blockFace, ← hupd]
  exact (h0.2 zR i ε hz₀).symm

/-- Every asymptotic face `blockFace i ε f hf` of a block map is again a block map. -/
theorem isBlockMap_blockFace {n : ℕ} {T : Type*} (i : Fin (n + 1)) (ε : CubeSign)
    {f : EuclCube (n + 1) → T} (hf : IsBlockMap f) :
    IsBlockMap (blockFace i ε f hf) := by
  have h0 := Classical.choose_spec hf
  set ρ₀ := Classical.choose hf
  refine ⟨ρ₀, h0.1, fun y j ε₂ hy ↦ ?_⟩
  rw [blockFace_eq_of_radius i ε hf (ρ := ρ₀) (R := ρ₀) (by simp [ρ₀]) y,
    blockFace_eq_of_radius i ε hf (ρ := ρ₀) (R := ρ₀) (by simp [ρ₀])]
  let z : EuclCube (n + 1) := euclInsert i (signReal ε * ρ₀) y
  have hz : ρ₀ ≤ signReal ε₂ * z.ofLp (i.succAbove j) := by
    simpa [z] using hy
  have hstep := h0.2 z (i.succAbove j) ε₂ hz
  convert hstep using 2
  ext k
  rcases eq_or_exists_succAbove i k with hk | ⟨k', rfl⟩
  · rw [hk]
    simp [z]
  · by_cases hjk : k' = j
    · subst hjk; simp [z]
    · have hne : i.succAbove k' ≠ i.succAbove j :=
        fun h ↦ hjk (Fin.succAbove_right_injective h)
      simp [z, Function.update_of_ne hne, Function.update_of_ne hjk]

/-- Continuity of `blockFace i ε f hf` when `f` is continuous. -/
theorem continuous_blockFace {n : ℕ} {T : Type*} [TopologicalSpace T] (i : Fin (n + 1))
    (ε : CubeSign) {f : EuclCube (n + 1) → T} (hcont : Continuous f) (hf : IsBlockMap f) :
    Continuous (blockFace i ε f hf) :=
  hcont.comp (continuous_euclInsert i _)

/-- Precomposing a block map with `euclProj i` produces a block map. -/
theorem isBlockMap_comp_euclProj {n : ℕ} {T : Type*} (i : Fin (n + 1))
    {f : EuclCube n → T} (hf : IsBlockMap f) :
    IsBlockMap (f ∘ euclProj i) := by
  rcases hf with ⟨ρ, hρ, hspec⟩
  refine ⟨ρ, hρ, fun x k ε₂ hx ↦ ?_⟩
  rcases eq_or_exists_succAbove i k with hk | ⟨j, rfl⟩
  · rw [hk]
    dsimp only [Function.comp_apply]
    congr 1
    ext r
    simp
  · dsimp only [Function.comp_apply]
    have hj : ρ ≤ signReal ε₂ * (euclProj i x).ofLp j := by simpa using hx
    have hstep := hspec (euclProj i x) j ε₂ hj
    convert hstep using 2
    ext r
    by_cases hrj : r = j
    · subst hrj; simp
    · have hne : i.succAbove r ≠ i.succAbove j :=
        fun h ↦ hrj (Fin.succAbove_right_injective h)
      simp [Function.update_of_ne hne, Function.update_of_ne hrj]

/-- The **block singular cubical set** $S_\bullet^{\mathrm{bl}}(T)$ of a topological space $T$,
whose $n$-cubes are continuous block maps $\mathbb{R}^n \to T$. -/
@[expose] def blockSingularCubicalSet (T : Type u) [TopologicalSpace T] :
    KanCubicalSet.{u} where
  obj n := {f : C(EuclCube n, T) // IsBlockMap f}
  face i ε f := ⟨⟨blockFace i ε f.1 f.2, continuous_blockFace i ε f.1.continuous f.2⟩,
    isBlockMap_blockFace i ε f.2⟩
  degen i f := ⟨f.1.comp ⟨euclProj i, continuous_euclProj i⟩, isBlockMap_comp_euclProj i f.2⟩
  face_face_le {n i j} hij ε₁ ε₂ f := by
    rcases f with ⟨f, hf⟩
    let hf₁ := isBlockMap_blockFace j.succ ε₂ hf
    let hf₂ := isBlockMap_blockFace i.castSucc ε₁ hf
    let R := max (Classical.choose hf) (max (Classical.choose hf₁) (Classical.choose hf₂))
    ext y
    change blockFace i ε₁ (blockFace j.succ ε₂ f hf) hf₁ y =
      blockFace j ε₂ (blockFace i.castSucc ε₁ f hf) hf₂ y
    rw [blockFace_eq_of_radius i ε₁ hf₁ (ρ := R) (R := R) (by simp [R]),
      blockFace_eq_of_radius j.succ ε₂ hf (ρ := R) (R := R) (by simp [R]),
      blockFace_eq_of_radius j ε₂ hf₂ (ρ := R) (R := R) (by simp [R]),
      blockFace_eq_of_radius i.castSucc ε₁ hf (ρ := R) (R := R) (by simp [R]),
      euclInsert_euclInsert_le hij]
  degen_degen_le {_ i j} hij f := by
    ext x
    change f.1 (euclProj j (euclProj i.castSucc x)) = f.1 (euclProj i (euclProj j.succ x))
    rw [euclProj_euclProj_le hij]
  face_degen_lt {_ i j} hij ε f := by
    rcases f with ⟨f, hf⟩
    let hfd := isBlockMap_comp_euclProj j.succ hf
    let R := max (Classical.choose hf) (Classical.choose hfd)
    ext x
    change blockFace i.castSucc ε (f ∘ euclProj j.succ) hfd x =
      blockFace i ε f hf (euclProj j x)
    rw [blockFace_eq_of_radius i.castSucc ε hfd (ρ := R) (R := R) (by simp [R]),
      blockFace_eq_of_radius i ε hf (ρ := R) (R := R) (by simp [R])]
    simp [Function.comp_apply, euclProj_euclInsert_lt hij]
  face_degen_self i ε f := by
    ext x
    change blockFace i ε (f.1 ∘ euclProj i) _ x = f.1 x
    dsimp only [blockFace, Function.comp_apply]
    rw [euclProj_euclInsert_self]
  face_degen_gt {_ i j} hji ε f := by
    rcases f with ⟨f, hf⟩
    let hfd := isBlockMap_comp_euclProj j.castSucc hf
    let R := max (Classical.choose hf) (Classical.choose hfd)
    ext x
    change blockFace i.succ ε (f ∘ euclProj j.castSucc) hfd x =
      blockFace i ε f hf (euclProj j x)
    rw [blockFace_eq_of_radius i.succ ε hfd (ρ := R) (R := R) (by simp [R]),
      blockFace_eq_of_radius i ε hf (ρ := R) (R := R) (by simp [R])]
    simp [Function.comp_apply, euclProj_euclInsert_gt hji]

private lemma clampUnit_eq_of_sign_bound {t : ℝ} {ε : CubeSign} (h : 1 ≤ signReal ε * t) :
    clampUnit t = clampUnit (signReal ε * 1) := by
  cases ε with
  | neg =>
    simp only [signReal_neg] at h ⊢
    have hle : t ≤ -1 := by linarith
    rw [clampUnit_of_le_neg_one hle, clampUnit_of_le_neg_one (by norm_num)]
  | pos =>
    simp only [signReal_pos] at h ⊢
    have hge : 1 ≤ t := by linarith
    rw [clampUnit_of_one_le hge, clampUnit_of_one_le (by norm_num)]

private def elongateMap {T : Type u} [TopologicalSpace T] {n : ℕ} (s : C(UnitCube n, T)) :
    C(EuclCube n, T) where
  toFun x := s (fun k ↦ clampUnit (x.ofLp k))
  continuous_toFun :=
    s.continuous.comp (continuous_pi fun k ↦
      continuous_clampUnit.comp (contDiff_euclidean.mp (contDiff_id (n := ∞)) k).continuous)

private lemma isBlockMap_elongateMap {T : Type u} [TopologicalSpace T] {n : ℕ}
    (s : C(UnitCube n, T)) : IsBlockMap (elongateMap s) := by
  refine ⟨1, one_pos, fun x i ε hx ↦ ?_⟩
  change s (fun k ↦ clampUnit (x.ofLp k)) =
    s (fun k ↦ clampUnit ((WithLp.toLp 2 (Function.update x.ofLp i (signReal ε * 1))).ofLp k))
  congr 1
  ext k : 1
  by_cases hik : k = i
  · subst hik
    dsimp only
    rw [Function.update_self]
    exact clampUnit_eq_of_sign_bound hx
  · simp [Function.update_of_ne hik]

/-- Clamping elongation cubical map $\iota_\bullet : S_\bullet(T) \to S_\bullet^{\mathrm{bl}}(T)$
sending a singular cube $s : I^n \to T$ to $x \mapsto s(\mathrm{clamp}(x_1), \dots,
\mathrm{clamp}(x_n))$. -/
def elongateSingular (T : Type u) [TopologicalSpace T] :
    singularCubicalSet T ⟶ blockSingularCubicalSet T where
  app _ s := ⟨elongateMap s, isBlockMap_elongateMap s⟩
  map_face {n} i ε (s : C(UnitCube (n + 1), T)) := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro y
    change elongateMap ((singularCubicalSet T).face i ε s) y =
      blockFace i ε (elongateMap s) (isBlockMap_elongateMap s) y
    symm
    let R := max 1 (Classical.choose (isBlockMap_elongateMap s))
    rw [blockFace_eq_of_radius i ε (isBlockMap_elongateMap s) (ρ := 1) (R := R) le_rfl y]
    have hR1 : 1 ≤ R := le_max_left _ _
    change s (fun k ↦ clampUnit ((euclInsert i (signReal ε * R) y).ofLp k)) =
      s (cubeInsert i ε (fun j ↦ clampUnit (y.ofLp j)))
    congr 1
    ext k : 1
    rcases eq_or_exists_succAbove i k with hk | ⟨j, rfl⟩
    · rw [hk]
      cases ε with
      | neg =>
        simp only [euclInsert_ofLp_self, cubeInsert_apply_self, signReal_neg, neg_one_mul]
        exact clampUnit_of_le_neg_one (by linarith)
      | pos =>
        simp only [euclInsert_ofLp_self, cubeInsert_apply_self, signReal_pos, one_mul]
        exact clampUnit_of_one_le hR1
    · simp
  map_degen _ _ := Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)

/-- A graded predicate $P_n$ on maps $\mathbb{R}^n \to T$ is **asymptotically local and stable**
if it is closed under precomposition with `euclProj i` and under passing to asymptotic faces
`blockFace i ε`. -/
structure IsLocalAndStablePredicate {T : Type u}
    (P : ∀ n : ℕ, (EuclCube n → T) → Prop) : Prop where
  /-- Stability under coordinate projection $p_i : \mathbb{R}^{n+1} \to \mathbb{R}^n$. -/
  stable : ∀ {n : ℕ} (i : Fin (n + 1)) {f : EuclCube n → T},
    P n f → P (n + 1) (f ∘ euclProj i)
  /-- Closure under asymptotic face evaluation $\partial_i^\varepsilon f$. -/
  face_closed : ∀ {n : ℕ} (i : Fin (n + 1)) (ε : CubeSign) {f : EuclCube (n + 1) → T}
    (hf : IsBlockMap f), P (n + 1) f → P n (blockFace i ε f hf)

/-- Every asymptotically local and stable predicate cuts out a `SubcubicalSet` of
`blockSingularCubicalSet T`. -/
@[expose] def subcubicalSetOfLocalStable {T : Type u} [TopologicalSpace T]
    {P : ∀ n : ℕ, (EuclCube n → T) → Prop} (hP : IsLocalAndStablePredicate P) :
    SubcubicalSet (blockSingularCubicalSet T) where
  carrier n := {f | P n f.1}
  face_mem := fun i ε hf ↦ hP.face_closed i ε _ hf
  degen_mem := fun i hf ↦ hP.stable i hf

/-- Discrete index bundle $\bigsqcup_{n \ge 0} X_n$ for the cells of `geometricRealization X`. -/
structure RealizationCellIndex (X : KanCubicalSet.{u}) where
  /-- Dimension $n$ of the cell. -/
  deg : ℕ
  /-- Combinatorial $n$-cube $x \in X_n$. -/
  cube : X.obj deg

/-- Discrete topology on `RealizationCellIndex X`. -/
instance instTopologicalSpaceRealizationCellIndex (X : KanCubicalSet.{u}) :
    TopologicalSpace (RealizationCellIndex X) := ⊥

/-- Witness that `RealizationCellIndex X` carries the discrete topology. -/
instance instDiscreteTopologyRealizationCellIndex (X : KanCubicalSet.{u}) :
    DiscreteTopology (RealizationCellIndex X) := ⟨rfl⟩

/-- Elementary relation generating the **geometric realization** quotient
$|X_\bullet| = \bigl(\bigsqcup_n I^n \times X_n\bigr) / {\sim}$. -/
inductive RealizationRel (X : KanCubicalSet.{u}) :
    (Σ idx : RealizationCellIndex X, UnitCube idx.deg) →
    (Σ idx : RealizationCellIndex X, UnitCube idx.deg) → Prop
  | face {n : ℕ} (i : Fin (n + 1)) (ε : CubeSign) (v : UnitCube n) (x : X.obj (n + 1)) :
      RealizationRel X ⟨⟨n + 1, x⟩, cubeInsert i ε v⟩ ⟨⟨n, X.face i ε x⟩, v⟩
  | degen {n : ℕ} (i : Fin (n + 1)) (v : UnitCube (n + 1)) (x : X.obj n) :
      RealizationRel X ⟨⟨n + 1, X.degen i x⟩, v⟩ ⟨⟨n, x⟩, cubeProj i v⟩

/-- The **geometric realization** $|X_\bullet|$ of a cubical set $X_\bullet$. -/
@[expose] def geometricRealization (X : KanCubicalSet.{u}) : Type u :=
  Quot (RealizationRel X)

/-- Quotient topology on `geometricRealization X`. -/
instance instTopologicalSpaceGeometricRealization (X : KanCubicalSet.{u}) :
    TopologicalSpace (geometricRealization X) :=
  inferInstanceAs (TopologicalSpace (Quot (RealizationRel X)))

/-- Characteristic continuous map $I^n \to |X_\bullet|$ associated to an $n$-cube $x \in X_n$. -/
@[expose] def realizationCell (X : KanCubicalSet.{u}) {n : ℕ} (x : X.obj n) :
    C(UnitCube n, geometricRealization X) where
  toFun v := Quot.mk (RealizationRel X) ⟨⟨n, x⟩, v⟩
  continuous_toFun :=
    continuous_quot_mk.comp
      (continuous_sigmaMk (σ := fun idx : RealizationCellIndex X ↦ UnitCube idx.deg))

/-- The realization-singular adjunction unit $\psi_\bullet : X_\bullet \to S_\bullet(|X_\bullet|)$,
sending $x \in X_n$ to $v \mapsto [v, x]$. -/
@[expose] def realizationUnit (X : KanCubicalSet.{u}) :
    X ⟶ singularCubicalSet (geometricRealization X) where
  app _ x := realizationCell X x
  map_face i ε x := ContinuousMap.ext fun v ↦ (Quot.sound (RealizationRel.face i ε v x)).symm
  map_degen i x := ContinuousMap.ext fun v ↦ Quot.sound (RealizationRel.degen i v x)

end KanCubicalSet

end AlgebraicTopology
