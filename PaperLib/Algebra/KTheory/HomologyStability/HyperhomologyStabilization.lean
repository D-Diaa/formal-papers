/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import PaperLib.Algebra.KTheory.HomologyStability.BicomplexFirstPage
public import PaperLib.Algebra.KTheory.HomologyStability.EquivariantSimplicialBicomplex
public import PaperLib.Algebra.KTheory.HomologyStability.InjectiveWordsComplex

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.GroupTheory.GroupHomology.InnerConjugation

/-!
# Equivariant Hyperhomology Spectral Sequence and Quillen–van der Kallen Homology Stability

Following D. Quillen (*Ann. of Math.* (2) **96** (1972), 552–586), W. van der Kallen
(*Invent. Math.* **60** (1980), 269–295), M. Nakaoka (*Ann. of Math.* (2) **71** (1960), 16–42),
M. Kerz (*Homology Homotopy Appl.* **7** (2005), 77–85), and K. S. Brown (*Cohomology of Groups*,
GTM **87**, Springer, 1982, Chapter VII), this module constructs the first-quadrant equivariant
hyperhomology spectral sequence of a group tower acting on augmented-acyclic transitive
semi-simplicial complexes via `TauCeti.Algebra.Homology.SpectralSequence.Bicomplex`, proves the
general Quillen–van der Kallen homology stability theorem by strong induction on homological
degree, and establishes the symmetric-group Nakaoka stability ground witness and three
sharpness/non-vacuity boundary theorems.

## Main definitions

* `GroupTower`, `GroupTower.inclIter`, `GroupTower.homologyMap`: directed towers of groups and
  their induced stabilization homomorphisms on trivial-coefficient group homology.
* `EquivariantStabilityTower`, `EquivariantStabilityTower.ofLinearConnectivity`: group towers
  equipped with linear augmented-acyclic, transitive, conjugation-compatible equivariant
  semi-simplicial complexes.
* `EquivariantStabilityTower.ss`, `e1IsoZero`, `e1IsoPos`: the first-quadrant equivariant
  hyperhomology spectral sequence with `E¹_{0, q} ≅ H_q(G_M; k)` and
  `E¹_{m + 1, q} ≅ H_q(G_{M - (m + 1)}; k)`.
* `symmetricGroupTower`, `injectiveWordsComplex`, `symmetricGroupStabilityTower`: the symmetric
  group tower `S_N = Equiv.Perm (Fin N)` and its injective-words stability complex (`a = 2, b = 0`).

## Main results

* `EquivariantStabilityTower.e1_d_one`, `e1_d_succ`, `e1_d_even`: identification of the `d¹`
  differential via inner conjugation, proving `d¹_{2t+2, q} = 0` (in particular `d¹_{2, q} = 0`).
* `EquivariantStabilityTower.homologyStability_surj_and_iso`, `isIso_homologyMap_of_ge`,
  `homologyStability_int`: the general Quillen–van der Kallen stability theorem showing
  `H_q(G_N; k) ⟶ H_q(G_{N+1}; k)` is surjective for `N ≥ a * q + b` and bijective for
  `N ≥ a * q + b + 1`.
* `symmetricGroup_homologyStability`, `symmetricGroup_homologyStability_int`: unconditional
  Nakaoka stability for `Equiv.Perm (Fin N)` (`a = 2, b = 0`).
* `not_surjective_symmetricGroup_homologyMap_one_one`,
  `not_surjective_elemAbelianTwoTower_homologyMap_one`,
  `surjective_and_not_injective_zmodTwoToUnit_homologyMap_one`: sharp boundary and non-vacuity
  counterexamples.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics **87**, Springer, 1982.
* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. **60** (1980), 269–295.
* M. Kerz, *The complex of words and Nakaoka stability*, Homology Homotopy Appl. **7** (2005),
  77–85.
* M. Nakaoka, *Decomposition theorem for homology groups of symmetric groups*, Ann. of Math. (2)
  **71** (1960), 16–42.
-/

public noncomputable section

open CategoryTheory Limits ComplexShape
open PaperLib.Algebra.KTheory.HomologyStability.BicomplexFirstPage
open PaperLib.Algebra.KTheory.HomologyStability.EquivariantSimplicialBicomplex
open PaperLib.Algebra.KTheory.HomologyStability.InjectiveWordsComplex
open scoped PaperLib.Algebra.KTheory.HomologyStability.EquivariantSimplicialBicomplex

namespace PaperLib.Algebra.KTheory.HomologyStability.HyperhomologyStabilization

universe u

/-! ### 1. Group Towers, `d¹` Alternation, and Quillen–van der Kallen Homology Stability -/

/-- A directed tower of groups `G_0 → G_1 → G_2 → ⋯`. -/
structure GroupTower where
  /-- The `N`-th group in the tower. -/
  G : ℕ → Type u
  /-- Group instance on each `G N`. -/
  instGroup : ∀ N, Group (G N)
  /-- Stabilization homomorphism `G_N →* G_{N+1}`. -/
  incl : ∀ N, G N →* G (N + 1)

/-- Scoped `Group` instance on the `N`-th group of a `GroupTower`. -/
scoped instance (T : GroupTower.{u}) (N : ℕ) : Group (T.G N) := T.instGroup N

/-- Iterated stabilization homomorphism `G_m →* G_n` for `m ≤ n`. -/
def GroupTower.inclIter (T : GroupTower.{u}) (m : ℕ) : ∀ n, m ≤ n → (T.G m →* T.G n)
  | 0, h =>
      have hm : m = 0 := Nat.eq_zero_of_le_zero h
      hm ▸ MonoidHom.id (T.G 0)
  | n + 1, h =>
      if hEq : m = n + 1 then hEq ▸ MonoidHom.id (T.G (n + 1))
      else (T.incl n).comp (T.inclIter m n (by omega))

@[simp] lemma GroupTower.inclIter_refl (T : GroupTower.{u}) (n : ℕ) :
    T.inclIter n n le_rfl = MonoidHom.id (T.G n) := by
  cases n <;> simp [GroupTower.inclIter]

lemma GroupTower.inclIter_succ_right (T : GroupTower.{u}) {m n : ℕ} (h : m ≤ n) :
    T.inclIter m (n + 1) (Nat.le_succ_of_le h) = (T.incl n).comp (T.inclIter m n h) := by
  simp [GroupTower.inclIter, show m ≠ n + 1 by omega]

@[simp] lemma GroupTower.inclIter_step (T : GroupTower.{u}) (n : ℕ) :
    T.inclIter n (n + 1) (Nat.le_succ n) = T.incl n := by
  rw [T.inclIter_succ_right le_rfl, T.inclIter_refl]; rfl

/-- Stabilization map `H_q(G_N; k) ⟶ H_q(G_{N+1}; k)` with trivial `k`-coefficients. -/
def GroupTower.homologyMap (T : GroupTower.{u}) (k : Type u) [CommRing k] (N q : ℕ) :
    groupHomology (Rep.trivial k (T.G N) k) q ⟶
      groupHomology (Rep.trivial k (T.G (N + 1)) k) q :=
  groupHomology.map (T.incl N) (trivialResHom k (T.incl N)) q

/-- Iterated stabilization map `H_q(G_m; k) ⟶ H_q(G_n; k)` for `m ≤ n`. -/
def GroupTower.homologyMapIter (T : GroupTower.{u}) (k : Type u) [CommRing k]
    {m n : ℕ} (h : m ≤ n) (q : ℕ) :
    groupHomology (Rep.trivial k (T.G m) k) q ⟶
      groupHomology (Rep.trivial k (T.G n) k) q :=
  groupHomology.map (T.inclIter m n h) (trivialResHom k (T.inclIter m n h)) q

@[simp] lemma GroupTower.homologyMapIter_step (T : GroupTower.{u}) (k : Type u) [CommRing k]
    (N q : ℕ) : T.homologyMapIter k (Nat.le_succ N) q = T.homologyMap k N q :=
  groupHomology.map_congr (T.inclIter_step N) rfl q

/-- A group tower `T` equipped with Quillen–van der Kallen equivariant stability complexes `K_M`
satisfying linear augmented acyclicity (slope `a ≥ 2`, offset `b`), orbit transitivity with
stabilizers `G_{M - m - 1}`, and inner-conjugation compatibility of augmentation and face maps. -/
structure EquivariantStabilityTower (T : GroupTower.{u}) (k : Type u) [CommRing k]
    (a b : ℕ) where
  /-- Slope `a ≥ 2` of the linear stability range. -/
  slope_ge_two : 2 ≤ a
  /-- `G_M`-equivariant semi-simplicial complex `K_M` at rank `M`. -/
  complex : ∀ M, EquivariantSemiSimplicialComplex (T.G M)
  /-- Shifted augmented acyclicity range `D(M)`: `C̃(K_M; k)` is exact in degrees
  `p < acycDeg M`. -/
  acycDeg : ℕ → ℕ
  /-- Range of transitive/stabilizer-identified simplex degrees `m < stabDeg M`. -/
  stabDeg : ℕ → ℕ
  /-- Stabilizer range is bounded by the rank `M`. -/
  stabDeg_le : ∀ M, stabDeg M ≤ M
  /-- Augmented acyclicity covers degree `q` for `M ≥ a * q + b + 1`. -/
  acyc_surj : ∀ M q, a * q + b + 1 ≤ M → q < acycDeg M
  /-- Augmented acyclicity covers degree `q + 1` for `M ≥ a * q + b + 2`. -/
  acyc_iso : ∀ M q, a * q + b + 2 ≤ M → q + 1 < acycDeg M
  /-- Transitivity range covers the surjectivity spectral-sequence columns. -/
  stab_surj : ∀ M q, a * q + b + 1 ≤ M → (if q = 0 then 1 else q + 2) ≤ stabDeg M
  /-- Transitivity range covers the injectivity spectral-sequence columns. -/
  stab_iso : ∀ M q, a * q + b + 2 ≤ M → (if q = 0 then 2 else q + 3) ≤ stabDeg M
  /-- Exactness of `C̃(K_M; k)` in all degrees `p < acycDeg M`. -/
  augmented_exact : ∀ M p, p < acycDeg M →
    ∀ x : ((complex M).augmentedChainComplex k).X p,
      (p = 0 ∨ (((complex M).augmentedChainComplex k).d p (p - 1)).hom x = 0) →
      ∃ y : ((complex M).augmentedChainComplex k).X (p + 1),
        (((complex M).augmentedChainComplex k).d (p + 1) p).hom y = x
  /-- Transitivity of `G_M` on `m`-simplices for `m < stabDeg M`. -/
  transitive : ∀ M m, m < stabDeg M → MulAction.IsPretransitive (T.G M) ((complex M).simplex m)
  /-- Chosen base `m`-simplex for `m < stabDeg M`. -/
  baseSimplex : ∀ M m, m < stabDeg M → (complex M).simplex m
  /-- Identification of `G_{M - (m + 1)}` with the stabilizer of the base `m`-simplex. -/
  stabIso : ∀ M m (hm : m < stabDeg M),
    T.G (M - (m + 1)) ≃* MulAction.stabilizer (T.G M) (baseSimplex M m hm)
  /-- Compatibility of the vertex stabilizer inclusion with `G_{M - 1} →* G_M` up to
  conjugation. -/
  aug_compat : ∀ M (h0 : 0 < stabDeg M),
    ∃ c : T.G M, ∀ x : T.G (M - 1),
      ((stabIso M 0 h0 x : MulAction.stabilizer (T.G M) (baseSimplex M 0 h0)) : T.G M) =
        c * T.inclIter (M - 1) M (Nat.sub_le M 1) x * c⁻¹
  /-- Compatibility of every face map on the base `(m + 1)`-simplex with `G_{M-m-2} →* G_{M-m-1}`
  up to inner conjugation. -/
  face_compat : ∀ M m (hm : m + 1 < stabDeg M) (i : Fin (m + 2)),
    ∃ (g : T.G M) (c : T.G (M - (m + 1))),
      (complex M).face m i (baseSimplex M (m + 1) hm) = g • baseSimplex M m (by omega) ∧
      ∀ x : T.G (M - (m + 2)),
        g⁻¹ * ((stabIso M (m + 1) hm x : T.G M)) * g =
          (stabIso M m (by omega)
            (c * T.inclIter (M - (m + 2)) (M - (m + 1)) (by omega) x * c⁻¹) : T.G M)

private lemma trivial_comm_refl {G H : Type u} [Group G] [Group H] (k : Type u) [CommRing k]
    (e : G ≃* H) (g : G) :
    (LinearEquiv.refl k k).toLinearMap ∘ₗ (Rep.trivial k G k).ρ g =
      (Rep.trivial k H k).ρ (e g) ∘ₗ (LinearEquiv.refl k k).toLinearMap := by rfl

section StabilitySpectralSequence

variable {T : GroupTower.{u}} {k : Type u} [CommRing k] {a b : ℕ}
  (S : EquivariantStabilityTower T k a b)

/-- Equivariant hyperhomology spectral sequence at rank `M`. -/
abbrev EquivariantStabilityTower.ss (M : ℕ) :
    SpectralSequence (ModuleCat.{u} k) (fun r => ComplexShape.up' (-r, r - 1)) 1 :=
  columnHomologicalSS ((S.complex M).hyperhomologyBicomplex k)

/-- Identification `E¹_{0, q} ≅ H_q(G_M; k)` in column `0`. -/
def EquivariantStabilityTower.e1IsoZero (M q : ℕ) :
    ((S.ss M).page 1).X (0, q) ≅ groupHomology (Rep.trivial k (T.G M) k) q :=
  columnHomologicalSSFirstPageXIso ((S.complex M).hyperhomologyBicomplex k) 0 q

private def e1ColumnShapiroIso (M m : ℕ) (hm : m < S.stabDeg M) (q : ℕ) :
    (((S.complex M).hyperhomologyBicomplex k).X (m + 1)).homology q ≅
      groupHomology (Rep.trivial k (T.G (M - (m + 1))) k) q := by
  have := S.transitive M m hm
  exact shapiroTransitiveIso k (T.G M) (S.baseSimplex M m hm) q ≪≫
    (groupHomology.mapIso (S.stabIso M m hm) (LinearEquiv.refl k k) (fun _ => rfl) q).symm

/-- Identification `E¹_{m + 1, q} ≅ H_q(G_{M - (m + 1)}; k)` via Shapiro's lemma. -/
def EquivariantStabilityTower.e1IsoPos (M m : ℕ) (hm : m < S.stabDeg M) (q : ℕ) :
    ((S.ss M).page 1).X ((m + 1 : ℕ), q) ≅
      groupHomology (Rep.trivial k (T.G (M - (m + 1))) k) q :=
  columnHomologicalSSFirstPageXIso ((S.complex M).hyperhomologyBicomplex k) (m + 1) q ≪≫
    e1ColumnShapiroIso S M m hm q

private lemma sum_neg_one_pow_even (t : ℕ) :
    (∑ i : Fin (2 * t), (-1 : ℤ) ^ (i : ℕ)) = 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hsplit : ∀ (n : ℕ),
        (∑ i : Fin (2 * n + 2), (-1 : ℤ) ^ (i : ℕ)) =
          (∑ i : Fin (2 * n), (-1 : ℤ) ^ (i : ℕ)) +
            (-1 : ℤ) ^ (2 * n) + (-1 : ℤ) ^ (2 * n + 1) := fun n => by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; simp [Fin.val_castSucc]
    have heq : (∑ i : Fin (2 * (t + 1)), (-1 : ℤ) ^ (i : ℕ)) =
        (∑ i : Fin (2 * t + 2), (-1 : ℤ) ^ (i : ℕ)) := rfl
    rw [heq, hsplit t, ih, zero_add, pow_succ, mul_neg_one, add_neg_cancel]

private lemma sum_neg_one_pow_odd (t : ℕ) :
    (∑ i : Fin (2 * t + 1), (-1 : ℤ) ^ (i : ℕ)) = 1 := by
  rw [Fin.sum_univ_castSucc, show (∑ i : Fin (2 * t), (-1 : ℤ) ^ (i.castSucc : ℕ)) = 0 from
    sum_neg_one_pow_even t, zero_add, Fin.val_last, pow_mul, neg_one_sq, one_pow]

/-- Identification of `d¹ : E¹_{1, q} ⟶ E¹_{0, q}` with `(-1)^q • s_{M - 1, q}`. -/
lemma EquivariantStabilityTower.e1_d_one (M q : ℕ) (h0 : 0 < S.stabDeg M) :
    (S.e1IsoPos M 0 h0 q).inv ≫
        ((S.ss M).page 1).d ((1 : ℕ), (q : ℕ)) ((0 : ℕ), (q : ℕ)) ≫
        (S.e1IsoZero M q).hom =
      ((-1 : ℤ) ^ q) • T.homologyMapIter k (Nat.sub_le M 1) q := by
  have := S.transitive M 0 h0
  have hd := columnHomologicalSS_page_one_d ((S.complex M).hyperhomologyBicomplex k) 0 q
  have hstep : (S.e1IsoPos M 0 h0 q).inv ≫
      ((S.ss M).page 1).d ((1 : ℕ), (q : ℕ)) ((0 : ℕ), (q : ℕ)) ≫
      (S.e1IsoZero M q).hom =
      ((-1 : ℤ) ^ q) •
        ((e1ColumnShapiroIso S M 0 h0 q).inv ≫
          HomologicalComplex.homologyMap
            (((S.complex M).hyperhomologyBicomplex k).d (0 + 1) 0) q) := by
    have h1 : (e1ColumnShapiroIso S M 0 h0 q).inv ≫
        ((columnHomologicalSSFirstPageXIso
            ((S.complex M).hyperhomologyBicomplex k) (0 + 1) q).inv ≫
          ((columnHomologicalSS ((S.complex M).hyperhomologyBicomplex k)).page 1).d
            ((0 + 1 : ℕ), (q : ℕ)) ((0 : ℕ), (q : ℕ)) ≫
          (columnHomologicalSSFirstPageXIso ((S.complex M).hyperhomologyBicomplex k) 0 q).hom) =
        ((-1 : ℤ) ^ q) •
          ((e1ColumnShapiroIso S M 0 h0 q).inv ≫
            HomologicalComplex.homologyMap
              (((S.complex M).hyperhomologyBicomplex k).d (0 + 1) 0) q) := by
      rw [hd, Linear.comp_smul]
    exact (Category.assoc _ _ _).trans h1
  refine hstep.trans (congrArg (((-1 : ℤ) ^ q) • ·) ?_)
  have haug : (HomologicalComplex.homologyMap
        (((S.complex M).hyperhomologyBicomplex k).d (0 + 1) 0) q :
      groupHomology (Rep.ofMulAction k (T.G M) ((S.complex M).simplex 0)) q ⟶
        groupHomology (Rep.trivial k (T.G M) k) q) =
      groupHomology.map (MonoidHom.id (T.G M))
        (augRepHom k (T.G M) ((S.complex M).simplex 0)) q :=
    congrArg (fun φ =>
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (down ℕ) q).map
        ((groupHomology.chainsFunctor k (T.G M)).map φ))
      (augmentedChainComplex_d_one (S.complex M) k)
  let m0 := groupHomology.mapIso
    (A := Rep.trivial k (T.G (M - 1)) k)
    (B := Rep.trivial k (MulAction.stabilizer (T.G M) (S.baseSimplex M 0 h0)) k)
    (S.stabIso M 0 h0) (LinearEquiv.refl k k) (trivial_comm_refl k (S.stabIso M 0 h0)) q
  have htarget :
      (m0.hom ≫ (shapiroTransitiveIso k (T.G M) (S.baseSimplex M 0 h0) q).inv) ≫
          groupHomology.map (MonoidHom.id (T.G M))
            (augRepHom k (T.G M) ((S.complex M).simplex 0)) q =
        T.homologyMapIter k (Nat.sub_le M 1) q := by
    rw [Category.assoc, shapiroTransitiveIso_inv_comp_aug]
    dsimp only [m0]
    rw [groupHomology.mapIso_hom, ← groupHomology.map_comp]
    obtain ⟨c, hc⟩ := S.aug_compat M h0
    exact groupHomology.map_eq_of_conj c
      (fun x => by simpa [MonoidHom.comp_apply] using hc x) (fun _ => rfl) q
  exact (congrArg (fun ψ => (m0.hom ≫
      (shapiroTransitiveIso k (T.G M) (S.baseSimplex M 0 h0) q).inv) ≫ ψ) haug).trans htarget

/-- Identification of `d¹ : E¹_{m + 2, q} ⟶ E¹_{m + 1, q}` with the signed alternating face sum
`(-1)^q • (∑_{i : Fin (m + 2)} (-1)^i) • s_{M - (m + 2), q}`. -/
lemma EquivariantStabilityTower.e1_d_succ (M m q : ℕ) (hm : m + 1 < S.stabDeg M) :
    (S.e1IsoPos M (m + 1) hm q).inv ≫
        ((S.ss M).page 1).d ((m + 2 : ℕ), (q : ℕ)) ((m + 1 : ℕ), (q : ℕ)) ≫
        (S.e1IsoPos M m (by omega) q).hom =
      ((-1 : ℤ) ^ q) • (∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ)) •
        T.homologyMapIter k (show M - (m + 2) ≤ M - (m + 1) by omega) q := by
  have := S.transitive M (m + 1) hm
  have := S.transitive M m (by omega)
  have hd := columnHomologicalSS_page_one_d ((S.complex M).hyperhomologyBicomplex k) (m + 1) q
  have hstep : (S.e1IsoPos M (m + 1) hm q).inv ≫
      ((S.ss M).page 1).d ((m + 2 : ℕ), (q : ℕ)) ((m + 1 : ℕ), (q : ℕ)) ≫
      (S.e1IsoPos M m (by omega) q).hom =
      ((-1 : ℤ) ^ q) •
        ((e1ColumnShapiroIso S M (m + 1) hm q).inv ≫
          HomologicalComplex.homologyMap
            (((S.complex M).hyperhomologyBicomplex k).d (m + 1 + 1) (m + 1)) q ≫
          (e1ColumnShapiroIso S M m (by omega) q).hom) := by
    have h1 : (e1ColumnShapiroIso S M (m + 1) hm q).inv ≫
        ((columnHomologicalSSFirstPageXIso
            ((S.complex M).hyperhomologyBicomplex k) (m + 1 + 1) q).inv ≫
          ((columnHomologicalSS ((S.complex M).hyperhomologyBicomplex k)).page 1).d
            ((m + 1 + 1 : ℕ), (q : ℕ)) ((m + 1 : ℕ), (q : ℕ)) ≫
          (columnHomologicalSSFirstPageXIso
            ((S.complex M).hyperhomologyBicomplex k) (m + 1) q).hom) ≫
        (e1ColumnShapiroIso S M m (by omega) q).hom =
        ((-1 : ℤ) ^ q) •
          ((e1ColumnShapiroIso S M (m + 1) hm q).inv ≫
            HomologicalComplex.homologyMap
              (((S.complex M).hyperhomologyBicomplex k).d (m + 1 + 1) (m + 1)) q ≫
            (e1ColumnShapiroIso S M m (by omega) q).hom) := by
      rw [hd, Linear.smul_comp, Linear.comp_smul]
    calc (S.e1IsoPos M (m + 1) hm q).inv ≫
          ((S.ss M).page 1).d ((m + 2 : ℕ), (q : ℕ)) ((m + 1 : ℕ), (q : ℕ)) ≫
          (S.e1IsoPos M m (by omega) q).hom
      _ = (e1ColumnShapiroIso S M (m + 1) hm q).inv ≫
          ((columnHomologicalSSFirstPageXIso
              ((S.complex M).hyperhomologyBicomplex k) (m + 1 + 1) q).inv ≫
            ((columnHomologicalSS ((S.complex M).hyperhomologyBicomplex k)).page 1).d
              ((m + 1 + 1 : ℕ), (q : ℕ)) ((m + 1 : ℕ), (q : ℕ)) ≫
            (columnHomologicalSSFirstPageXIso
              ((S.complex M).hyperhomologyBicomplex k) (m + 1) q).hom) ≫
          (e1ColumnShapiroIso S M m (by omega) q).hom := by
        simp only [EquivariantStabilityTower.e1IsoPos, Iso.trans_inv, Iso.trans_hom, Category.assoc]
      _ = _ := h1
  refine hstep.trans (congrArg (((-1 : ℤ) ^ q) • ·) ?_)
  have hface : HomologicalComplex.homologyMap
      (((S.complex M).hyperhomologyBicomplex k).d (m + 1 + 1) (m + 1)) q =
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (down ℕ) q).map
        ((groupHomology.chainsFunctor k (T.G M)).map ((S.complex M).faceDiff k m)) :=
    congrArg (fun φ =>
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (down ℕ) q).map
        ((groupHomology.chainsFunctor k (T.G M)).map φ))
      (augmentedChainComplex_d_succ_succ (S.complex M) k m)
  have hsum : (HomologicalComplex.homologyMap
        (((S.complex M).hyperhomologyBicomplex k).d (m + 1 + 1) (m + 1)) q :
      groupHomology (Rep.ofMulAction k (T.G M) ((S.complex M).simplex (m + 1))) q ⟶
        groupHomology (Rep.ofMulAction k (T.G M) ((S.complex M).simplex m)) q) =
      ∑ i : Fin (m + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        groupHomology.map (MonoidHom.id (T.G M))
          (permMapHom k ((S.complex M).face m i) ((S.complex M).face_smul m i)) q := by
    refine hface.trans ?_
    rw [EquivariantSemiSimplicialComplex.faceDiff_eq_sum, Functor.map_sum, Functor.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Functor.map_zsmul, Functor.map_zsmul]; rfl
  let m1 := groupHomology.mapIso
    (A := Rep.trivial k (T.G (M - (m + 2))) k)
    (B := Rep.trivial k (MulAction.stabilizer (T.G M) (S.baseSimplex M (m + 1) hm)) k)
    (S.stabIso M (m + 1) hm) (LinearEquiv.refl k k)
    (trivial_comm_refl k (S.stabIso M (m + 1) hm)) q
  let m0 := groupHomology.mapIso
    (A := Rep.trivial k (T.G (M - (m + 1))) k)
    (B := Rep.trivial k (MulAction.stabilizer (T.G M) (S.baseSimplex M m (by omega))) k)
    (S.stabIso M m (by omega)) (LinearEquiv.refl k k)
    (trivial_comm_refl k (S.stabIso M m (by omega))) q
  let e1S₁ := shapiroTransitiveIso k (T.G M) (S.baseSimplex M (m + 1) hm) q ≪≫ m1.symm
  let e1S₀ := shapiroTransitiveIso k (T.G M) (S.baseSimplex M m (by omega)) q ≪≫ m0.symm
  have htarget :
      e1S₁.inv ≫
          (∑ i : Fin (m + 2), ((-1 : ℤ) ^ (i : ℕ)) •
            groupHomology.map (MonoidHom.id (T.G M))
              (permMapHom k ((S.complex M).face m i) ((S.complex M).face_smul m i)) q) ≫
          e1S₀.hom =
        (∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ)) •
          T.homologyMapIter k (show M - (m + 2) ≤ M - (m + 1) by omega) q := by
    rw [Preadditive.sum_comp, Preadditive.comp_sum]
    have hterm : ∀ i : Fin (m + 2),
        e1S₁.inv ≫
          (((-1 : ℤ) ^ (i : ℕ)) •
            groupHomology.map (MonoidHom.id (T.G M))
              (permMapHom k ((S.complex M).face m i) ((S.complex M).face_smul m i)) q) ≫
          e1S₀.hom =
        ((-1 : ℤ) ^ (i : ℕ)) •
          T.homologyMapIter k (show M - (m + 2) ≤ M - (m + 1) by omega) q := by
      intro i
      rw [Linear.smul_comp, Linear.comp_smul]
      congr 1
      dsimp only [e1S₁, e1S₀, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom]
      rw [Category.assoc]
      obtain ⟨g, c, hfg, hconj⟩ := S.face_compat M m hm i
      rw [reassoc_of%
        (shapiroTransitiveIso_inv_comp_face k (T.G M) ((S.complex M).face m i)
          ((S.complex M).face_smul m i) hfg q)]
      dsimp only [m1, m0]
      rw [groupHomology.mapIso_hom, groupHomology.mapIso_inv,
        ← groupHomology.map_comp, ← groupHomology.map_comp]
      refine groupHomology.map_eq_of_conj c (fun x => ?_) (fun _ => rfl) q
      apply (S.stabIso M m (by omega)).injective
      apply Subtype.ext
      simpa [MonoidHom.comp_apply, MulEquiv.apply_symm_apply] using hconj x
    have hsum_eq : ∑ i : Fin (m + 2),
        e1S₁.inv ≫
          (((-1 : ℤ) ^ (i : ℕ)) •
            groupHomology.map (MonoidHom.id (T.G M))
              (permMapHom k ((S.complex M).face m i) ((S.complex M).face_smul m i)) q) ≫
          e1S₀.hom =
        ∑ i : Fin (m + 2), ((-1 : ℤ) ^ (i : ℕ)) •
          T.homologyMapIter k (show M - (m + 2) ≤ M - (m + 1) by omega) q :=
      Finset.sum_congr rfl fun i _ => hterm i
    simpa only [Category.assoc, Finset.sum_smul] using hsum_eq
  exact (congrArg (fun ψ => e1S₁.inv ≫ ψ ≫ e1S₀.hom) hsum).trans htarget

/-- In every even column `p = 2t + 2`, the `d¹` differential `E¹_{2t+2, q} ⟶ E¹_{2t+1, q}`
vanishes identically (in particular `d¹_{2, q} = 0`). -/
lemma EquivariantStabilityTower.e1_d_even (M t q : ℕ) (ht : 2 * t + 1 < S.stabDeg M) :
    ((S.ss M).page 1).d ((2 * t + 2 : ℕ), (q : ℕ)) ((2 * t + 1 : ℕ), (q : ℕ)) = 0 := by
  have h := S.e1_d_succ M (2 * t) q ht
  have h0 : (∑ i : Fin (2 * t + 2), (-1 : ℤ) ^ (i : ℕ)) = 0 :=
    sum_neg_one_pow_even (t + 1)
  rw [h0, zero_smul, smul_zero] at h
  rw [← cancel_epi (S.e1IsoPos M (2 * t + 1) ht q).inv,
    ← cancel_mono (S.e1IsoPos M (2 * t) (by omega) q).hom, Category.assoc, h, comp_zero,
    zero_comp]

private lemma exact_page_one_iff_isZero_page_two (M p q : ℕ) :
    IsZero (((S.ss M).page 2).X (p, q)) ↔
      ∀ x : ((S.ss M).page 1).X (p, q),
        (((S.ss M).page 1).d (p, q) ((p : ℤ) - 1, q)).hom x = 0 →
        ∃ y : ((S.ss M).page 1).X ((p + 1 : ℕ), q),
          (((S.ss M).page 1).d ((p + 1 : ℕ), q) (p, q)).hom y = x := by
  have hiso := (S.ss M).iso 1 2 (p, q)
  have hiff : IsZero (((S.ss M).page 2).X (p, q)) ↔ IsZero (((S.ss M).page 1).homology (p, q)) :=
    ⟨fun h => h.of_iso hiso, fun h => h.of_iso hiso.symm⟩
  rw [hiff, ← HomologicalComplex.exactAt_iff_isZero_homology]
  have hprev : (ComplexShape.up' (-1, (1 : ℤ) - 1)).prev ((p : ℤ), (q : ℤ)) =
      (((p + 1 : ℕ) : ℤ), (q : ℤ)) :=
    ComplexShape.prev_eq' _ (by simp [ComplexShape.up'])
  have hnext : (ComplexShape.up' (-1, (1 : ℤ) - 1)).next ((p : ℤ), (q : ℤ)) =
      ((p : ℤ) - 1, (q : ℤ)) :=
    ComplexShape.next_eq' _ (by simp [ComplexShape.up', sub_eq_add_neg])
  rw [((S.ss M).page 1).exactAt_iff' (((p + 1 : ℕ) : ℤ), (q : ℤ)) ((p : ℤ), (q : ℤ))
    ((p : ℤ) - 1, (q : ℤ)) hprev hnext, ShortComplex.moduleCat_exact_iff]
  rfl

private lemma surjective_zsmul_neg_one_pow {R : Type u} [CommRing R] {A B : ModuleCat.{u} R}
    (q : ℕ) (f : A ⟶ B) :
    Function.Surjective ((((-1 : ℤ) ^ q) • f).hom) ↔ Function.Surjective f.hom := by
  constructor
  · intro h y
    obtain ⟨x, hx⟩ := h (((-1 : ℤ) ^ q) • y)
    refine ⟨x, ?_⟩
    have h1 := congrArg (fun v => ((-1 : ℤ) ^ q) • v) hx
    simp only [ModuleCat.hom_zsmul, LinearMap.smul_apply, smul_smul, ← pow_add, ← two_mul,
      pow_mul, neg_one_sq, one_pow, one_zsmul] at h1
    exact h1
  · intro h y
    obtain ⟨x, hx⟩ := h (((-1 : ℤ) ^ q) • y)
    refine ⟨x, ?_⟩
    simp only [ModuleCat.hom_zsmul, LinearMap.smul_apply, hx, smul_smul, ← pow_add, ← two_mul,
      pow_mul, neg_one_sq, one_pow, one_zsmul]

private lemma injective_zsmul_neg_one_pow {R : Type u} [CommRing R] {A B : ModuleCat.{u} R}
    (q : ℕ) (f : A ⟶ B) :
    Function.Injective ((((-1 : ℤ) ^ q) • f).hom) ↔ Function.Injective f.hom := by
  constructor
  · intro h x₁ x₂ hfx
    apply h
    simp only [ModuleCat.hom_zsmul, LinearMap.smul_apply, hfx]
  · intro h x₁ x₂ hfx
    apply h
    have h1 := congrArg (fun v => ((-1 : ℤ) ^ q) • v) hfx
    simp only [ModuleCat.hom_zsmul, LinearMap.smul_apply, smul_smul, ← pow_add, ← two_mul,
      pow_mul, neg_one_sq, one_pow, one_zsmul] at h1
    exact h1

private lemma isZero_E2_of_even_of_surj (M t q : ℕ) (ht : 2 * t + 2 < S.stabDeg M)
    (hsurj : Function.Surjective
      (T.homologyMapIter k (show M - (2 * t + 3) ≤ M - (2 * t + 2) by omega) q).hom) :
    IsZero (((S.ss M).page 2).X ((2 * t + 2 : ℕ), q)) := by
  rw [exact_page_one_iff_isZero_page_two]
  intro x _
  have hd := S.e1_d_succ M (2 * t + 1) q ht
  have hodd : (∑ i : Fin (2 * t + 3), (-1 : ℤ) ^ (i : ℕ)) = 1 := sum_neg_one_pow_odd (t + 1)
  rw [hodd, one_zsmul] at hd
  have hsurj' : Function.Surjective
      ((((S.e1IsoPos M (2 * t + 2) ht q).inv ≫
        ((S.ss M).page 1).d ((2 * t + 3 : ℕ), (q : ℕ)) ((2 * t + 2 : ℕ), (q : ℕ)) ≫
        (S.e1IsoPos M (2 * t + 1) (by omega) q).hom)).hom) := by
    rw [hd]; exact (surjective_zsmul_neg_one_pow q _).2 hsurj
  obtain ⟨u, hu⟩ := hsurj' ((S.e1IsoPos M (2 * t + 1) (by omega) q).hom.hom x)
  refine ⟨(S.e1IsoPos M (2 * t + 2) ht q).inv.hom u, ?_⟩
  apply (ModuleCat.mono_iff_injective (S.e1IsoPos M (2 * t + 1) (by omega) q).hom).1 inferInstance
  exact hu

private lemma isZero_E2_of_odd_of_inj (M t q : ℕ) (ht : 2 * t + 3 < S.stabDeg M)
    (hinj : Function.Injective
      (T.homologyMapIter k (show M - (2 * t + 3) ≤ M - (2 * t + 2) by omega) q).hom) :
    IsZero (((S.ss M).page 2).X ((2 * t + 3 : ℕ), q)) := by
  rw [exact_page_one_iff_isZero_page_two]
  intro x hx
  have hd := S.e1_d_succ M (2 * t + 1) q (by omega)
  have hodd : (∑ i : Fin (2 * t + 3), (-1 : ℤ) ^ (i : ℕ)) = 1 := sum_neg_one_pow_odd (t + 1)
  rw [hodd, one_zsmul] at hd
  have hinj' : Function.Injective
      ((((S.e1IsoPos M (2 * t + 2) (by omega) q).inv ≫
        ((S.ss M).page 1).d ((2 * t + 3 : ℕ), (q : ℕ)) ((2 * t + 2 : ℕ), (q : ℕ)) ≫
        (S.e1IsoPos M (2 * t + 1) (by omega) q).hom)).hom) := by
    rw [hd]; exact (injective_zsmul_neg_one_pow q _).2 hinj
  have hx0 : x = 0 := by
    apply (ModuleCat.mono_iff_injective (S.e1IsoPos M (2 * t + 2) (by omega) q).hom).1 inferInstance
    rw [map_zero]
    apply hinj'
    rw [map_zero]
    change (S.e1IsoPos M (2 * t + 1) (by omega) q).hom.hom
      ((((S.ss M).page 1).d ((2 * t + 3 : ℕ), (q : ℕ)) ((2 * t + 2 : ℕ), (q : ℕ))).hom
        (((S.e1IsoPos M (2 * t + 2) (by omega) q).hom ≫
          (S.e1IsoPos M (2 * t + 2) (by omega) q).inv).hom x)) = 0
    rw [Iso.hom_inv_id, ModuleCat.hom_id, LinearMap.id_apply]
    have hx' : (((S.ss M).page 1).d
        ((2 * t + 3 : ℕ), (q : ℕ)) ((2 * t + 2 : ℕ), (q : ℕ))).hom x = 0 := by
      have hidx : (((2 * t + 3 : ℕ) : ℤ) - 1, (q : ℤ)) =
          (((2 * t + 2 : ℕ) : ℤ), (q : ℤ)) :=
        Prod.ext (by omega) rfl
      rw [← hidx]; exact hx
    rw [hx', map_zero]
  exact ⟨0, by rw [map_zero, hx0]⟩

private lemma surjective_of_isZero_E2_zero (M q : ℕ) (h0 : 0 < S.stabDeg M)
    (hE2 : IsZero (((S.ss M).page 2).X (0, q))) :
    Function.Surjective (T.homologyMapIter k (Nat.sub_le M 1) q).hom := by
  have hE2' : IsZero (((S.ss M).page 2).X ((0 : ℕ), (q : ℕ))) := hE2
  rw [exact_page_one_iff_isZero_page_two S M 0 q] at hE2'
  rw [← surjective_zsmul_neg_one_pow q, ← S.e1_d_one M q h0]
  intro y
  have hneg : IsZero (((S.ss M).page 1).X (((0 : ℕ) : ℤ) - 1, q)) :=
    isZero_columnHomologicalSS_page_one_of_neg_fst ((S.complex M).hyperhomologyBicomplex k)
      (by omega)
  obtain ⟨u, hu⟩ := hE2' ((S.e1IsoZero M q).inv.hom y)
    ((ModuleCat.isZero_iff_subsingleton.1 hneg).elim _ _)
  refine ⟨(S.e1IsoPos M 0 h0 q).hom.hom u, ?_⟩
  change (S.e1IsoZero M q).hom.hom
    ((((S.ss M).page 1).d ((1 : ℕ), (q : ℕ)) ((0 : ℕ), (q : ℕ))).hom
      (((S.e1IsoPos M 0 h0 q).hom ≫ (S.e1IsoPos M 0 h0 q).inv).hom u)) = y
  rw [Iso.hom_inv_id, ModuleCat.hom_id, LinearMap.id_apply, hu]
  change ((S.e1IsoZero M q).inv ≫ (S.e1IsoZero M q).hom).hom y = y
  rw [Iso.inv_hom_id]; rfl

private lemma injective_of_isZero_E2_one (M q : ℕ) (h1 : 1 < S.stabDeg M)
    (hE2 : IsZero (((S.ss M).page 2).X (1, q))) :
    Function.Injective (T.homologyMapIter k (Nat.sub_le M 1) q).hom := by
  have hE2' : IsZero (((S.ss M).page 2).X ((1 : ℕ), (q : ℕ))) := hE2
  rw [exact_page_one_iff_isZero_page_two S M 1 q] at hE2'
  rw [← injective_zsmul_neg_one_pow q, ← S.e1_d_one M q (by omega)]
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hd1 : (((S.ss M).page 1).d ((1 : ℕ), (q : ℕ)) (((1 : ℕ) : ℤ) - 1, q)).hom
      ((S.e1IsoPos M 0 (by omega) q).inv.hom x) = 0 := by
    apply (ModuleCat.mono_iff_injective (S.e1IsoZero M q).hom).1 inferInstance
    rw [map_zero]
    exact hx
  obtain ⟨y, hy⟩ := hE2' ((S.e1IsoPos M 0 (by omega) q).inv.hom x) hd1
  have hd2 : ((S.ss M).page 1).d ((2 : ℕ), (q : ℕ)) ((1 : ℕ), (q : ℕ)) = 0 :=
    S.e1_d_even M 0 q h1
  have hinv0 : (S.e1IsoPos M 0 (by omega) q).inv.hom x = 0 := by
    rw [← hy, hd2]; rfl
  exact (ModuleCat.mono_iff_injective (S.e1IsoPos M 0 (by omega) q).inv).1 inferInstance
    (hinv0.trans (map_zero _).symm)

private lemma homologyMapIter_eq_step_of_eq (m n : ℕ) (h : m ≤ n) (hsucc : n = m + 1)
    (q : ℕ) :
    Function.Surjective (T.homologyMapIter k h q).hom ↔
      Function.Surjective (T.homologyMap k m q).hom := by
  subst hsucc; rw [T.homologyMapIter_step]

private lemma homologyMapIter_inj_eq_step_of_eq (m n : ℕ) (h : m ≤ n) (hsucc : n = m + 1)
    (q : ℕ) :
    Function.Injective (T.homologyMapIter k h q).hom ↔
      Function.Injective (T.homologyMap k m q).hom := by
  subst hsucc; rw [T.homologyMapIter_step]

private lemma isZero_E2_incoming_of_ih (q : ℕ)
    (ih : ∀ q' < q,
      (∀ N, a * q' + b ≤ N → Function.Surjective (T.homologyMap k N q').hom) ∧
      (∀ N, a * q' + b + 1 ≤ N → Function.Bijective (T.homologyMap k N q').hom))
    (M p₀ : ℕ) (hp₀ : p₀ < 2) (hM : a * q + b + 1 + p₀ ≤ M)
    (hstab : ∀ r, 2 ≤ r → r ≤ q + 1 → p₀ + r + 1 ≤ S.stabDeg M)
    (r : ℕ) (hr : 2 ≤ r) (hrq : r ≤ q + 1) :
    IsZero (((S.ss M).page 2).X (p₀ + r, q - r + 1)) := by
  have ha : 2 ≤ a := S.slope_ge_two
  let q' : ℕ := q + 1 - r
  have hq'lt : q' < q := by omega
  have hq'cast : (q : ℤ) - (r : ℤ) + 1 = (q' : ℤ) := by omega
  have hpcast : (p₀ : ℤ) + (r : ℤ) = ((p₀ + r : ℕ) : ℤ) := by omega
  rw [hpcast, hq'cast]
  have hstabM := S.stabDeg_le M
  have hst : p₀ + r < S.stabDeg M := by have := hstab r hr hrq; omega
  have hpr2 : 2 ≤ p₀ + r := by omega
  have hq'_mul : a * q' + a * r = a * q + a := by
    have hqr : q' + r = q + 1 := by omega
    nlinarith
  rcases Nat.even_or_odd (p₀ + r) with ⟨t, ht⟩ | ⟨t, ht⟩
  · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have hpeq : p₀ + r = 2 * t' + 2 := by omega
    have hMsub : M - (2 * t' + 3) + (2 * t' + 3) = M := by omega
    rw [hpeq]
    apply isZero_E2_of_even_of_surj S M t' q' (by omega)
    rw [homologyMapIter_eq_step_of_eq (M - (2 * t' + 3)) (M - (2 * t' + 2)) _ (by omega)]
    exact (ih q' hq'lt).1 (M - (2 * t' + 3)) (by nlinarith)
  · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have hpeq : p₀ + r = 2 * t' + 3 := by omega
    have hMsub : M - (2 * t' + 3) + (2 * t' + 3) = M := by omega
    rw [hpeq]
    apply isZero_E2_of_odd_of_inj S M t' q' (by omega)
    rw [homologyMapIter_inj_eq_step_of_eq (M - (2 * t' + 3)) (M - (2 * t' + 2)) _ (by omega)]
    exact ((ih q' hq'lt).2 (M - (2 * t' + 3)) (by nlinarith)).1

/-- **General Quillen–van der Kallen Equivariant Hyperhomology Stability Theorem.**
For any `EquivariantStabilityTower T k a b` (`a ≥ 2`), the stabilization homomorphism
`H_q(G_N; k) ⟶ H_q(G_{N+1}; k)` is surjective for `N ≥ a * q + b` and bijective for
`N ≥ a * q + b + 1`. -/
theorem EquivariantStabilityTower.homologyStability_surj_and_iso
    (S : EquivariantStabilityTower T k a b) (q : ℕ) :
    (∀ N, a * q + b ≤ N → Function.Surjective (T.homologyMap k N q).hom) ∧
    (∀ N, a * q + b + 1 ≤ N → Function.Bijective (T.homologyMap k N q).hom) := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    have hsurj : ∀ N, a * q + b ≤ N → Function.Surjective (T.homologyMap k N q).hom := by
      intro N hN
      have hM : a * q + b + 1 ≤ N + 1 := by omega
      have hstab0 : 0 < S.stabDeg (N + 1) := by
        have := S.stab_surj (N + 1) q hM; split_ifs at this <;> omega
      have habut : IsZero
          ((((S.complex (N + 1)).hyperhomologyBicomplex k).total (down ℕ)).homology (0 + q)) := by
        rw [zero_add]
        have hq : q < S.acycDeg (N + 1) := S.acyc_surj (N + 1) q hM
        exact isZero_hyperhomologyTotal_of_augmented_exact (S.complex (N + 1)) q
          (fun p hp => S.augmented_exact (N + 1) p (by omega)) q le_rfl
      have hE2 : IsZero (((S.ss (N + 1)).page 2).X (((0 : ℕ) : ℤ), (q : ℤ))) :=
        isZero_columnHomologicalSS_page_two_of_abutment_zero
          ((S.complex (N + 1)).hyperhomologyBicomplex k) (p₀ := 0) (q₀ := q) (by decide) habut
          (isZero_E2_incoming_of_ih S q ih (N + 1) 0 (by decide) (by omega) (fun r hr hrq => by
            by_cases hq : q = 0
            · subst hq; omega
            · have := S.stab_surj (N + 1) q hM; simp [hq] at this; omega))
      rw [← T.homologyMapIter_step k N q]
      exact surjective_of_isZero_E2_zero S (N + 1) q hstab0 hE2
    refine ⟨hsurj, fun N hN => ⟨?_, hsurj N (by omega)⟩⟩
    have hM : a * q + b + 2 ≤ N + 1 := by omega
    have hstab1 : 1 < S.stabDeg (N + 1) := by
      have := S.stab_iso (N + 1) q hM; split_ifs at this <;> omega
    have habut : IsZero
        ((((S.complex (N + 1)).hyperhomologyBicomplex k).total (down ℕ)).homology (1 + q)) := by
      rw [Nat.add_comm 1 q]
      have hq : q + 1 < S.acycDeg (N + 1) := S.acyc_iso (N + 1) q hM
      exact isZero_hyperhomologyTotal_of_augmented_exact (S.complex (N + 1)) (q + 1)
        (fun p hp => S.augmented_exact (N + 1) p (by omega)) (q + 1) le_rfl
    have hE2 : IsZero (((S.ss (N + 1)).page 2).X (((1 : ℕ) : ℤ), (q : ℤ))) :=
      isZero_columnHomologicalSS_page_two_of_abutment_zero
        ((S.complex (N + 1)).hyperhomologyBicomplex k) (p₀ := 1) (q₀ := q) (by decide) habut
        (isZero_E2_incoming_of_ih S q ih (N + 1) 1 (by decide) (by omega) (fun r hr hrq => by
          by_cases hq : q = 0
          · subst hq; omega
          · have := S.stab_iso (N + 1) q hM; simp [hq] at this; omega))
    rw [← T.homologyMapIter_step k N q]
    exact injective_of_isZero_E2_one S (N + 1) q hstab1 hE2

/-- Categorical isomorphism form of Quillen–van der Kallen stability:
`H_q(G_N; k) ⟶ H_q(G_{N+1}; k)` is an isomorphism in `ModuleCat k` for `N ≥ a * q + b + 1`. -/
theorem EquivariantStabilityTower.isIso_homologyMap_of_ge
    (S : EquivariantStabilityTower T k a b) (q N : ℕ) (hN : a * q + b + 1 ≤ N) :
    IsIso (T.homologyMap k N q) :=
  (ConcreteCategory.isIso_iff_bijective _).2 ((S.homologyStability_surj_and_iso q).2 N hN)

end StabilitySpectralSequence

/-- Integral (`ℤ`-coefficient) specialization of Quillen–van der Kallen homology stability. -/
theorem homologyStability_int {T : GroupTower.{0}} {a b : ℕ}
    (S : EquivariantStabilityTower T ℤ a b) (q : ℕ) :
    (∀ N, a * q + b ≤ N → Function.Surjective (T.homologyMap ℤ N q).hom) ∧
    (∀ N, a * q + b + 1 ≤ N → Function.Bijective (T.homologyMap ℤ N q).hom) :=
  S.homologyStability_surj_and_iso q

/-- Constructor for `EquivariantStabilityTower` from an explicit linear augmented-acyclicity
function `d(M) = (M - b + a - 2) / a` (which equals `(M - b) / 2` when `a = 2`) and full
transitivity/stabilizer range `stabDeg M = M`. -/
def EquivariantStabilityTower.ofLinearConnectivity (T : GroupTower.{u}) (k : Type u) [CommRing k]
    (a b : ℕ) (ha : 2 ≤ a)
    (complex : ∀ M, EquivariantSemiSimplicialComplex (T.G M))
    (augmented_exact : ∀ M p, b < M → p ≤ (M - b + a - 2) / a →
      ∀ x : ((complex M).augmentedChainComplex k).X p,
        (p = 0 ∨ (((complex M).augmentedChainComplex k).d p (p - 1)).hom x = 0) →
        ∃ y : ((complex M).augmentedChainComplex k).X (p + 1),
          (((complex M).augmentedChainComplex k).d (p + 1) p).hom y = x)
    (transitive : ∀ M m, m < M → MulAction.IsPretransitive (T.G M) ((complex M).simplex m))
    (baseSimplex : ∀ M m, m < M → (complex M).simplex m)
    (stabIso : ∀ M m (hm : m < M),
      T.G (M - (m + 1)) ≃* MulAction.stabilizer (T.G M) (baseSimplex M m hm))
    (aug_compat : ∀ M (h0 : 0 < M),
      ∃ c : T.G M, ∀ x : T.G (M - 1),
        ((stabIso M 0 h0 x : MulAction.stabilizer (T.G M) (baseSimplex M 0 h0)) : T.G M) =
          c * T.inclIter (M - 1) M (Nat.sub_le M 1) x * c⁻¹)
    (face_compat : ∀ M m (hm : m + 1 < M) (i : Fin (m + 2)),
      ∃ (g : T.G M) (c : T.G (M - (m + 1))),
        (complex M).face m i (baseSimplex M (m + 1) hm) = g • baseSimplex M m (by omega) ∧
        ∀ x : T.G (M - (m + 2)),
          g⁻¹ * ((stabIso M (m + 1) hm x : T.G M)) * g =
            (stabIso M m (by omega)
              (c * T.inclIter (M - (m + 2)) (M - (m + 1)) (by omega) x * c⁻¹) : T.G M)) :
    EquivariantStabilityTower T k a b where
  slope_ge_two := ha
  complex := complex
  acycDeg M := if M ≤ b then 0 else (M - b + a - 2) / a + 1
  stabDeg M := M
  stabDeg_le _ := le_rfl
  acyc_surj M q hM := by
    have hgt : ¬ M ≤ b := by omega
    rw [ite_eq_right hgt]
    have hsub : M - b + a - 2 + b + 2 = M + a := by omega
    have hdiv : q ≤ (M - b + a - 2) / a := (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)
    omega
  acyc_iso M q hM := by
    have hgt : ¬ M ≤ b := by omega
    rw [ite_eq_right hgt]
    have hsub : M - b + a - 2 + b + 2 = M + a := by omega
    have hdiv : q + 1 ≤ (M - b + a - 2) / a := (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)
    omega
  stab_surj M q hM := by
    split_ifs with hq
    · omega
    · have : 2 * q ≤ a * q := Nat.mul_le_mul_right q ha
      omega
  stab_iso M q hM := by
    split_ifs with hq
    · omega
    · have : 2 * q ≤ a * q := Nat.mul_le_mul_right q ha
      omega
  augmented_exact M p hp := by
    by_cases hle : M ≤ b
    · rw [ite_eq_left hle] at hp; omega
    · rw [ite_eq_right hle] at hp
      exact augmented_exact M p (by omega) (by omega)
  transitive := transitive
  baseSimplex := baseSimplex
  stabIso := stabIso
  aug_compat := aug_compat
  face_compat := face_compat

/-! ### 2. Symmetric-Group Nakaoka Stability Ground Witness and `S_4` Coprime Collapse -/

/-- The directed tower of finite symmetric groups `S_0 → S_1 → S_2 → ⋯` acting on `Fin N`,
extending permutations by the identity on the last coordinate. -/
@[expose] def symmetricGroupTower : GroupTower.{0} where
  G N := Equiv.Perm (Fin N)
  instGroup _ := inferInstance
  incl N := Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb (Nat.le_succ N))

private lemma viaEmbeddingHom_castLEEmb_comp {m n l : ℕ} (hmn : m ≤ n) (hnl : n ≤ l)
    (g : Equiv.Perm (Fin m)) :
    Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb hnl)
        (Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb hmn) g) =
      Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb (hmn.trans hnl)) g := by
  refine Equiv.ext fun x => ?_
  by_cases hxm : x.val < m
  · let i : Fin m := ⟨x.val, hxm⟩
    have hx1 : Fin.castLEEmb hnl (Fin.castLEEmb hmn i) = x := Fin.ext rfl
    have hx2 : Fin.castLEEmb (hmn.trans hnl) i = x := Fin.ext rfl
    conv_lhs => rw [← hx1]
    conv_rhs => rw [← hx2]
    simp only [Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply]
    rfl
  · by_cases hxn : x.val < n
    · let j : Fin n := ⟨x.val, hxn⟩
      have hxj : Fin.castLEEmb hnl j = x := Fin.ext rfl
      have hnotm : j ∉ Set.range (Fin.castLEEmb hmn) := by
        rintro ⟨i, hi⟩
        have hv := congrArg Fin.val hi
        simp only [Fin.castLEEmb_apply, Fin.val_castLE] at hv; dsimp [j] at hv; omega
      have hnotx : x ∉ Set.range (Fin.castLEEmb (hmn.trans hnl)) := by
        rintro ⟨i, hi⟩
        have hv := congrArg Fin.val hi
        simp only [Fin.castLEEmb_apply, Fin.val_castLE] at hv; omega
      rw [← hxj, Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply,
        Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply_of_notMem _ _ j hnotm, hxj,
        Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply_of_notMem _ _ x hnotx]
    · have hnotn : x ∉ Set.range (Fin.castLEEmb hnl) := by
        rintro ⟨j, hj⟩
        have hv := congrArg Fin.val hj
        simp only [Fin.castLEEmb_apply, Fin.val_castLE] at hv; omega
      have hnotx : x ∉ Set.range (Fin.castLEEmb (hmn.trans hnl)) := by
        rintro ⟨i, hi⟩
        have hv := congrArg Fin.val hi
        simp only [Fin.castLEEmb_apply, Fin.val_castLE] at hv; omega
      rw [Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply_of_notMem _ _ x hnotn,
        Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply_of_notMem _ _ x hnotx]

/-- Iterated stabilization homomorphisms in `symmetricGroupTower` coincide with
`Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb h)`. -/
lemma symmetricGroupTower_inclIter (m : ℕ) :
    ∀ (n : ℕ) (h : m ≤ n),
      symmetricGroupTower.inclIter m n h = Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb h)
  | 0, h => by
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h
    refine MonoidHom.ext fun g => Equiv.ext fun x => x.elim0
  | n + 1, h => by
    by_cases hEq : m = n + 1
    · subst hEq
      rw [GroupTower.inclIter_refl]
      refine MonoidHom.ext fun g => Equiv.ext fun x => ?_
      let g' : Equiv.Perm (Fin (n + 1)) := g
      change g' x = Equiv.Perm.viaEmbedding g' (Fin.castLEEmb le_rfl) (Fin.castLEEmb le_rfl x)
      rw [Equiv.Perm.viaEmbedding_apply]; rfl
    · have hmn : m ≤ n := by omega
      rw [GroupTower.inclIter_succ_right symmetricGroupTower hmn,
        symmetricGroupTower_inclIter m n hmn]
      refine MonoidHom.ext fun g => Equiv.ext fun x => ?_
      exact congrFun (congrArg DFunLike.coe
        (viaEmbeddingHom_castLEEmb_comp hmn (Nat.le_succ n) g)) x

/-- The `S_M`-equivariant semi-simplicial complex of injective words in `Fin M`. -/
@[expose] def injectiveWordsComplex (M : ℕ) :
    EquivariantSemiSimplicialComplex (Equiv.Perm (Fin M)) where
  simplex m := InjectiveWord (Fin M) (m + 1)
  instAction _ := inferInstance
  face _ i w := w.face i
  face_smul _ i g w := InjectiveWord.face_smul i g w
  face_comp _ a b hab w := (InjectiveWord.face_comp a b hab w).symm

private lemma augRepHom_coeffSymm_eq_wordDiff (k : Type) [CommRing k] (M : ℕ)
    (b : InjectiveWord (Fin M) 1 →₀ k) :
    (augRepHom k (Equiv.Perm (Fin M)) (InjectiveWord (Fin M) 1)).hom
        ((MonoidAlgebra.coeffLinearEquiv k).symm b) =
      wordDiff k (Fin M) 0 b (InjectiveWord.emptyWord (Fin M)) := by
  conv_lhs => rw [← Finsupp.sum_single b, Finsupp.sum]
  conv_rhs => rw [← Finsupp.sum_single b, Finsupp.sum]
  rw [map_sum, map_sum, map_sum]
  have hsum : (∑ x ∈ b.support, (wordDiff k (Fin M) 0) (Finsupp.single x (b x)))
      (InjectiveWord.emptyWord (Fin M)) =
      ∑ x ∈ b.support, (wordDiff k (Fin M) 0) (Finsupp.single x (b x))
        (InjectiveWord.emptyWord (Fin M)) := by simp
  rw [hsum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hsingle : (MonoidAlgebra.coeffLinearEquiv k).symm (Finsupp.single w (b w)) =
      MonoidAlgebra.single w (b w) := rfl
  rw [hsingle, augRepHom_hom_single, wordDiff_single, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_zsmul]
  rw [Subsingleton.elim (w.face 0) (InjectiveWord.emptyWord (Fin M)), Finsupp.single_eq_same]

private lemma faceDiff_coeffSymm_eq_wordDiff (k : Type) [CommRing k] (M m : ℕ)
    (b : InjectiveWord (Fin M) (m + 2) →₀ k) :
    MonoidAlgebra.coeffLinearEquiv k
        (((injectiveWordsComplex M).faceDiff k m).hom
          ((MonoidAlgebra.coeffLinearEquiv k :
            MonoidAlgebra k (InjectiveWord (Fin M) (m + 2)) ≃ₗ[k] _).symm b)) =
      wordDiff k (Fin M) (m + 1) b := by
  let φ : (InjectiveWord (Fin M) (m + 2) →₀ k) →ₗ[k] (InjectiveWord (Fin M) (m + 1) →₀ k) :=
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap.comp
      (((injectiveWordsComplex M).faceDiff k m).hom.toLinearMap.comp
        (MonoidAlgebra.coeffLinearEquiv k).symm.toLinearMap)
  change φ b = wordDiff k (Fin M) (m + 1) b
  refine LinearMap.congr_fun ?_ b
  refine Finsupp.lhom_ext' fun w => LinearMap.ext_ring ?_
  have hfd := EquivariantSemiSimplicialComplex.faceDiff_hom_single
    (injectiveWordsComplex M) k m w (1 : k)
  refine (congrArg (MonoidAlgebra.coeffLinearEquiv k) hfd).trans ?_
  change MonoidAlgebra.coeffLinearEquiv k
      (∑ i : Fin (m + 2), ((-1 : ℤ) ^ (i : ℕ)) • MonoidAlgebra.single (w.face i) (1 : k)) =
    wordDiff k (Fin M) (m + 1) (Finsupp.single w (1 : k))
  rw [wordDiff_single, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]; rfl

/-- Kerz acyclicity transported to `(injectiveWordsComplex M).augmentedChainComplex k`: exact in
every degree `p < M`. -/
lemma injectiveWordsComplex_augmented_exact (k : Type) [CommRing k] (M p : ℕ) (hp : p < M)
    (x : ((injectiveWordsComplex M).augmentedChainComplex k).X p)
    (hx : p = 0 ∨ (((injectiveWordsComplex M).augmentedChainComplex k).d p (p - 1)).hom x = 0) :
    ∃ y : ((injectiveWordsComplex M).augmentedChainComplex k).X (p + 1),
      (((injectiveWordsComplex M).augmentedChainComplex k).d (p + 1) p).hom y = x := by
  rcases p with _ | m
  · let xk : k := x
    obtain ⟨b, hb⟩ := wordDiff_zero_surjective k (by simpa using hp : 0 < Fintype.card (Fin M))
      (Finsupp.single (InjectiveWord.emptyWord (Fin M)) xk)
    refine ⟨(MonoidAlgebra.coeffLinearEquiv k).symm b, ?_⟩
    have hd : (((injectiveWordsComplex M).augmentedChainComplex k).d 1 0).hom
        ((MonoidAlgebra.coeffLinearEquiv k).symm b) =
        (augRepHom k (Equiv.Perm (Fin M)) (InjectiveWord (Fin M) 1)).hom
          ((MonoidAlgebra.coeffLinearEquiv k).symm b) :=
      congrArg (fun φ => φ.hom ((MonoidAlgebra.coeffLinearEquiv k).symm b))
        (augmentedChainComplex_d_one (injectiveWordsComplex M) k)
    refine hd.trans ?_
    change (augRepHom k (Equiv.Perm (Fin M)) (InjectiveWord (Fin M) 1)).hom
      ((MonoidAlgebra.coeffLinearEquiv k).symm b) = xk
    rw [augRepHom_coeffSymm_eq_wordDiff, hb, Finsupp.single_eq_same]
  · have hx' : (((injectiveWordsComplex M).augmentedChainComplex k).d (m + 1) m).hom x = 0 :=
      hx.resolve_left (Nat.succ_ne_zero m)
    let xM : MonoidAlgebra k (InjectiveWord (Fin M) (m + 1)) := x
    let z : InjectiveWord (Fin M) (m + 1) →₀ k := MonoidAlgebra.coeffLinearEquiv k xM
    have hz : wordDiff k (Fin M) m z = 0 := by
      rcases m with _ | m'
      · ext e
        rw [Subsingleton.elim e (InjectiveWord.emptyWord (Fin M)), Finsupp.zero_apply]
        have h1 := augRepHom_coeffSymm_eq_wordDiff k M z
        have hsymm : (MonoidAlgebra.coeffLinearEquiv k).symm z = xM :=
          (MonoidAlgebra.coeffLinearEquiv k).symm_apply_apply xM
        rw [hsymm] at h1
        rw [← h1]
        have hd := congrArg (fun φ => φ.hom x)
          (augmentedChainComplex_d_one (injectiveWordsComplex M) k)
        exact hd.symm.trans hx'
      · have h2 := faceDiff_coeffSymm_eq_wordDiff k M m' z
        have hsymm : (MonoidAlgebra.coeffLinearEquiv k).symm z = xM :=
          (MonoidAlgebra.coeffLinearEquiv k).symm_apply_apply xM
        rw [hsymm] at h2
        rw [← h2]
        have hd := congrArg (fun φ => φ.hom x)
          (augmentedChainComplex_d_succ_succ (injectiveWordsComplex M) k m')
        have hx2 : ((injectiveWordsComplex M).faceDiff k m').hom xM = 0 := hd.symm.trans hx'
        exact (congrArg (MonoidAlgebra.coeffLinearEquiv k) hx2).trans (map_zero _)
    obtain ⟨b, hb⟩ := wordDiff_exact_succ k m (by simpa using hp) z hz
    refine ⟨(MonoidAlgebra.coeffLinearEquiv k).symm b, ?_⟩
    have hd : (((injectiveWordsComplex M).augmentedChainComplex k).d (m + 2) (m + 1)).hom
        ((MonoidAlgebra.coeffLinearEquiv k).symm b) =
        ((injectiveWordsComplex M).faceDiff k m).hom
          ((MonoidAlgebra.coeffLinearEquiv k).symm b) :=
      congrArg (fun φ => φ.hom ((MonoidAlgebra.coeffLinearEquiv k).symm b))
        (augmentedChainComplex_d_succ_succ (injectiveWordsComplex M) k m)
    refine hd.trans ?_
    apply (MonoidAlgebra.coeffLinearEquiv k :
      MonoidAlgebra k (InjectiveWord (Fin M) (m + 1)) ≃ₗ[k] _).injective
    exact (faceDiff_coeffSymm_eq_wordDiff k M m b).trans hb

/-- Concrete `EquivariantStabilityTower symmetricGroupTower k 2 0` built from the complex of
injective words, Kerz acyclicity, and disjoint-support face conjugation. -/
def symmetricGroupStabilityTower (k : Type) [CommRing k] :
    EquivariantStabilityTower symmetricGroupTower k 2 0 where
  slope_ge_two := le_rfl
  complex := injectiveWordsComplex
  acycDeg M := M
  stabDeg M := M
  stabDeg_le _ := le_rfl
  acyc_surj _ _ hM := by omega
  acyc_iso _ _ hM := by omega
  stab_surj _ _ hM := by split_ifs <;> omega
  stab_iso _ _ hM := by split_ifs <;> omega
  augmented_exact M p hp := injectiveWordsComplex_augmented_exact k M p hp
  transitive M m _ := instIsPretransitivePermInjectiveWord M (m + 1)
  baseSimplex := stdInjWord
  stabIso := stabilizerStdInjWordIso
  aug_compat M h0 := ⟨1, fun x => by
    simp only [one_mul, inv_one, mul_one, symmetricGroupTower_inclIter]
    exact coe_stabilizerStdInjWordIso M 0 h0 x⟩
  face_compat M m hm i := by
    obtain ⟨g, hfg, hcomm⟩ := exists_perm_face_stdInjWord_comm M m hm i
    refine ⟨g, 1, hfg, fun x => ?_⟩
    simp only [one_mul, inv_one, mul_one, symmetricGroupTower_inclIter]
    have h1 := coe_stabilizerStdInjWordIso M (m + 1) hm x
    have h2 := coe_stabilizerStdInjWordIso M m (by omega)
      (Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb (by omega : M - (m + 2) ≤ M - (m + 1))) x)
    exact (congrArg (fun y => g⁻¹ * y * g) h1).trans
      ((hcomm x).trans
        ((viaEmbeddingHom_castLEEmb_comp (by omega) (Nat.sub_le M (m + 1)) x).symm.trans h2.symm))

/-- **Nakaoka's Homology Stability Theorem (1960)** over any commutative ring `k`: for symmetric
groups `S_N = Equiv.Perm (Fin N)`, `H_q(S_N; k) ⟶ H_q(S_{N+1}; k)` is surjective for `N ≥ 2 * q`
and bijective for `N ≥ 2 * q + 1`. -/
theorem symmetricGroup_homologyStability (k : Type) [CommRing k] (q : ℕ) :
    (∀ N, 2 * q ≤ N → Function.Surjective (symmetricGroupTower.homologyMap k N q).hom) ∧
    (∀ N, 2 * q + 1 ≤ N →
      Function.Bijective (symmetricGroupTower.homologyMap k N q).hom) := by
  simpa using (symmetricGroupStabilityTower k).homologyStability_surj_and_iso q

/-- Integral (`ℤ`-coefficient) specialization of Nakaoka's stability theorem for `S_N`. -/
theorem symmetricGroup_homologyStability_int (q : ℕ) :
    (∀ N, 2 * q ≤ N → Function.Surjective (symmetricGroupTower.homologyMap ℤ N q).hom) ∧
    (∀ N, 2 * q + 1 ≤ N → Function.Bijective (symmetricGroupTower.homologyMap ℤ N q).hom) :=
  symmetricGroup_homologyStability ℤ q


/-! ### 3. Sharpness and Non-Vacuity Boundaries -/

open TensorProduct in
/-- **Sharpness of Nakaoka's bound `N ≥ 2 * q` at `q = 1, N = 1`**: the stabilization map
`H_1(S_1; ℤ) ⟶ H_1(S_2; ℤ)` is not surjective (`H_1(S_1; ℤ) = 0`, `H_1(S_2; ℤ) ≅ ℤ/2`). -/
theorem not_surjective_symmetricGroup_homologyMap_one_one :
    ¬ Function.Surjective (symmetricGroupTower.homologyMap ℤ 1 1).hom := by
  intro hsurj
  have hsub1 : Subsingleton (groupHomology (Rep.trivial ℤ (symmetricGroupTower.G 1) ℤ) 1) :=
    ModuleCat.isZero_iff_subsingleton.1
      (_root_.isZero_groupHomology_succ_of_subsingleton
        (A := Rep.trivial ℤ (Equiv.Perm (Fin 1)) ℤ) 0)
  have hsub2 : Subsingleton (groupHomology (Rep.trivial ℤ (Equiv.Perm (Fin 2)) ℤ) 1) :=
    @Function.Surjective.subsingleton _ _ _ hsub1 hsurj
  let e := groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ (Equiv.Perm (Fin 2)) ℤ)
  have hsubT : Subsingleton (Additive (Group.Abelianization (Equiv.Perm (Fin 2))) ⊗[ℤ] ℤ) :=
    e.symm.injective.subsingleton
  have hsubA : Subsingleton (Additive (Group.Abelianization (Equiv.Perm (Fin 2)))) :=
    (TensorProduct.rid ℤ _).symm.injective.subsingleton
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hab_eq : Additive.ofMul (Group.Abelianization.of σ) =
      (0 : Additive (Group.Abelianization (Equiv.Perm (Fin 2)))) := Subsingleton.elim _ _
  have hmul_eq : Group.Abelianization.of σ = 1 := Additive.ofMul.injective hab_eq
  have hsign := congrArg (Group.Abelianization.lift Equiv.Perm.sign) hmul_eq
  rw [Group.Abelianization.lift_apply_of, map_one,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)] at hsign
  exact absurd hsign (by decide)

/-- The elementary abelian `2`-group tower `G_N = (ℤ/2ℤ)^N` with coordinate inclusion
`f ↦ (f, 0)`. Since `H_1(G_N; ℤ) ≅ (ℤ/2ℤ)^N` grows strictly with `N`, this tower fails
homology stability in every rank `N`. -/
@[expose] def elemAbelianTwoTower : GroupTower.{0} where
  G N := Multiplicative (Fin N → ZMod 2)
  instGroup _ := inferInstance
  incl N :=
    { toFun := fun f => Multiplicative.ofAdd (Fin.snoc (Multiplicative.toAdd f) 0)
      map_one' := congrArg Multiplicative.ofAdd (by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp)
      map_mul' := fun f g => congrArg Multiplicative.ofAdd (by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp) }

open TensorProduct in
/-- **Non-vacuity of the equivariant acyclicity/conjugation hypotheses**: in
`elemAbelianTwoTower`, the map `H_1((ℤ/2ℤ)^N; ℤ) ⟶ H_1((ℤ/2ℤ)^{N+1}; ℤ)` fails to be
surjective for every `N : ℕ`. -/
theorem not_surjective_elemAbelianTwoTower_homologyMap_one (N : ℕ) :
    ¬ Function.Surjective (elemAbelianTwoTower.homologyMap ℤ N 1).hom := by
  intro hsurj
  let G1 := elemAbelianTwoTower.G (N + 1)
  let evHom : G1 →* Multiplicative (ZMod 2) :=
    { toFun := fun x => Multiplicative.ofAdd
        (Multiplicative.toAdd (x : Multiplicative (Fin (N + 1) → ZMod 2)) (Fin.last N))
      map_one' := rfl, map_mul' := fun _ _ => rfl }
  let evAdd : Additive (Group.Abelianization G1) →+ ZMod 2 :=
    { toFun := fun x => Multiplicative.toAdd (Group.Abelianization.lift evHom x.toMul)
      map_zero' := by simp
      map_add' := fun x y => by simp }
  let evAb : Additive (Group.Abelianization G1) →ₗ[ℤ] ZMod 2 := evAdd.toIntLinearMap
  let evT : Additive (Group.Abelianization G1) ⊗[ℤ] ℤ →ₗ[ℤ] ZMod 2 :=
    evAb.comp (TensorProduct.rid ℤ _).toLinearMap
  let e1 := groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ G1 ℤ)
  let gen : G1 := Multiplicative.ofAdd (Pi.single (Fin.last N) (1 : ZMod 2))
  let target := e1.symm (Additive.ofMul (Group.Abelianization.of gen) ⊗ₜ[ℤ] (1 : ℤ))
  obtain ⟨x, hx⟩ := hsurj target
  have hkill : evT (e1 ((elemAbelianTwoTower.homologyMap ℤ N 1).hom x)) = 0 := by
    have hmap := TauCeti.groupHomology.H1AddEquivOfIsTrivial_map
      (A := Rep.trivial ℤ (elemAbelianTwoTower.G N) ℤ) (B := Rep.trivial ℤ G1 ℤ)
      (elemAbelianTwoTower.incl N) (trivialResHom ℤ (elemAbelianTwoTower.incl N)) x
    refine (congrArg evT hmap).trans ?_
    generalize groupHomology.H1AddEquivOfIsTrivial
      (Rep.trivial ℤ (elemAbelianTwoTower.G N) ℤ) x = t
    induction t using TensorProduct.inductionOn with
    | tmul u a =>
      rw [TensorProduct.map_tmul]
      have hkill_u :
          evAb ((Group.Abelianization.map (elemAbelianTwoTower.incl N)).toAdditive u) = 0 := by
        obtain ⟨g, rfl⟩ : ∃ g : elemAbelianTwoTower.G N,
            Additive.ofMul (Group.Abelianization.of g) = u :=
          QuotientGroup.mk'_surjective _ u.toMul
        change Multiplicative.toAdd (Group.Abelianization.lift evHom
          (Group.Abelianization.map (elemAbelianTwoTower.incl N) (Group.Abelianization.of g))) = 0
        rw [Group.Abelianization.map_of, Group.Abelianization.lift_apply_of]
        exact Fin.snoc_last (α := fun _ => ZMod 2) 0
          (Multiplicative.toAdd (g : Multiplicative (Fin N → ZMod 2)))
      change evAb (TensorProduct.rid ℤ _
        (((Group.Abelianization.map (elemAbelianTwoTower.incl N)).toAdditive.toIntLinearMap u)
          ⊗ₜ[ℤ] a)) = 0
      rw [TensorProduct.rid_tmul, map_zsmul]
      change a • evAb ((Group.Abelianization.map (elemAbelianTwoTower.incl N)).toAdditive u) = 0
      rw [hkill_u, smul_zero]
    | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
  have hval : evT (e1 target) = (1 : ZMod 2) := by
    rw [e1.apply_symm_apply]
    change evAb (TensorProduct.rid ℤ _
      (Additive.ofMul (Group.Abelianization.of gen) ⊗ₜ[ℤ] (1 : ℤ))) = 1
    rw [TensorProduct.rid_tmul, one_zsmul]
    change Multiplicative.toAdd (Group.Abelianization.lift evHom (Group.Abelianization.of gen)) = 1
    rw [Group.Abelianization.lift_apply_of]
    exact Pi.single_eq_same _ _
  rw [hx, hval] at hkill
  exact one_ne_zero hkill

/-- Auxiliary group tower collapsing `ℤ/2ℤ` to the trivial group `PUnit` at step `0 → 1`. -/
@[expose] def zmodTwoToUnitTower : GroupTower.{0} where
  G | 0 => Multiplicative (ZMod 2) | _ + 1 => PUnit
  instGroup | 0 => inferInstance | _ + 1 => inferInstance
  incl | 0 => 1 | _ + 1 => MonoidHom.id PUnit

open TensorProduct in
/-- **Separation of the surjectivity and bijectivity ranges**: in `zmodTwoToUnitTower`, the map
`H_1(ℤ/2ℤ; ℤ) ⟶ H_1(1; ℤ)` is surjective yet NOT injective. -/
theorem surjective_and_not_injective_zmodTwoToUnit_homologyMap_one :
    Function.Surjective (zmodTwoToUnitTower.homologyMap ℤ 0 1).hom ∧
    ¬ Function.Injective (zmodTwoToUnitTower.homologyMap ℤ 0 1).hom := by
  have hsub1 : Subsingleton (groupHomology (Rep.trivial ℤ (zmodTwoToUnitTower.G 1) ℤ) 1) :=
    ModuleCat.isZero_iff_subsingleton.1
      (_root_.isZero_groupHomology_succ_of_subsingleton
        (A := Rep.trivial ℤ PUnit ℤ) 0)
  refine ⟨fun y => ⟨0, hsub1.elim _ y⟩, fun hinj => ?_⟩
  let e0 := groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ (Multiplicative (ZMod 2)) ℤ)
  let g1 : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  let t0 : Additive (Group.Abelianization (Multiplicative (ZMod 2))) ⊗[ℤ] ℤ :=
    Additive.ofMul (Group.Abelianization.of g1) ⊗ₜ[ℤ] (1 : ℤ)
  have hz0 : e0.symm t0 = 0 := hinj (hsub1.elim _ _)
  have hteq : t0 = 0 := by
    rw [← e0.apply_symm_apply t0, ← map_zero e0]
    exact congrArg e0 hz0
  have hab0 : Additive.ofMul (Group.Abelianization.of g1) = 0 := by
    simpa [t0] using congrArg (TensorProduct.rid ℤ _) hteq
  have hmul1 : Group.Abelianization.of g1 = 1 := Additive.ofMul.injective hab0
  have h1 := congrArg (Group.Abelianization.lift (MonoidHom.id (Multiplicative (ZMod 2)))) hmul1
  rw [Group.Abelianization.lift_apply_of, map_one, MonoidHom.id_apply] at h1
  exact one_ne_zero (Multiplicative.ofAdd.injective (h1.trans ofAdd_zero.symm))

end PaperLib.Algebra.KTheory.HomologyStability.HyperhomologyStabilization
