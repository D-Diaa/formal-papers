/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.BlockDesign.Hadamard
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.NumberTheory.SumFourSquares
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Combinatorial Block Designs, Fisher's Inequality, Bruck–Ryser–Chowla, and Hadamard Designs

Bundled `t`-`(v, k, l)`-designs (`TDesign`) and balanced incomplete block designs (`BIBD`),
downward strength reduction, incidence-matrix Gram formulas, Fisher's inequality, Ryser's dual
design theorem, the Bruck–Ryser–Chowla theorem (both even-`v` squareness and the odd-`v`
Diophantine obstruction via Euler's four-square identity and linear-form elimination), Hadamard's
determinant inequality with equality characterization, the equivalence between normalized Hadamard
matrices of order `4m` (`2 ≤ m`) and symmetric `(4m - 1, 2m - 1, m - 1)`-BIBDs, and concrete
constructions and separation witnesses (`fanoDesign`, `sylvesterHadamard`, `steinerS224`,
`(22, 7, 2)`, and `(43, 7, 1)`).

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Combinatorics.BlockDesign.TDesign`,
  `PaperLib.Combinatorics.BlockDesign.BIBD`,
  `PaperLib.Combinatorics.BlockDesign.TDesign.IsSymmetric`,
  `PaperLib.Combinatorics.BlockDesign.TDesign.blockCount`,
  `PaperLib.Combinatorics.BlockDesign.TDesign.replicationNumber`,
  `PaperLib.Combinatorics.BlockDesign.TDesign.incidenceMatrix`,
  `PaperLib.Combinatorics.BlockDesign.TDesign.mapEquiv`,
  `PaperLib.Combinatorics.BlockDesign.TDesign.equivFinsetIsTDesign`: bundled design structure,
  functorial equivalence transport, and basic API.
* `PaperLib.Combinatorics.BlockDesign.TDesign.toSDesign`: downward strength reduction from a
  `t`-design to an `s`-design (`s ≤ t ≤ k ≤ v`).
* `PaperLib.Combinatorics.BlockDesign.TDesign.dualBlock`,
  `PaperLib.Combinatorics.BlockDesign.TDesign.dual`: dual blocks and the dual `(v, k, l)`-BIBD.
* `PaperLib.Combinatorics.BlockDesign.hadamardSymmetricBIBD`,
  `PaperLib.Combinatorics.BlockDesign.sylvesterHadamard`,
  `PaperLib.Combinatorics.BlockDesign.fanoDesign`,
  `PaperLib.Combinatorics.BlockDesign.steinerS224`: Hadamard symmetric `2`-designs, Sylvester
  Hadamard matrices, the Fano plane, and the complete pair design `S(2, 2, 4)`.

## Main results

* `PaperLib.Combinatorics.BlockDesign.tDesign_downward_replication_formula`,
  `PaperLib.Combinatorics.BlockDesign.bibd_lambda_mul_sub_one_eq`,
  `PaperLib.Combinatorics.BlockDesign.bibd_blockCount_mul_eq`: downward strength reduction and
  BIBD parameter identities.
* `PaperLib.Combinatorics.BlockDesign.bibd_incidenceMatrix_gram_eq`,
  `PaperLib.Combinatorics.BlockDesign.bibd_incidenceMatrix_gram_det_eq`,
  `PaperLib.Combinatorics.BlockDesign.fisher_inequality_points_le_blocks`: incidence-matrix Gram
  factorization and Fisher's inequality `v ≤ b`.
* `PaperLib.Combinatorics.BlockDesign.TDesign.IsSymmetric.replicationNumber_eq`,
  `PaperLib.Combinatorics.BlockDesign.symmetricBIBD_dual_and_blockIntersection`,
  `PaperLib.Combinatorics.BlockDesign.TDesign.dual_isSymmetric`,
  `PaperLib.Combinatorics.BlockDesign.bruckRyserChowla_even_and_odd_diophantine`,
  `PaperLib.Combinatorics.BlockDesign.not_exists_symmetricBIBD_22_7_2`,
  `PaperLib.Combinatorics.BlockDesign.not_exists_symmetricBIBD_43_7_1`: Ryser duality, uniform
  block intersection, the Bruck–Ryser–Chowla theorem, and concrete nonexistence proofs.
* `PaperLib.Combinatorics.BlockDesign.hadamard_det_bound_sq`,
  `PaperLib.Combinatorics.BlockDesign.hadamard_det_bound`,
  `PaperLib.Combinatorics.BlockDesign.hadamard_det_eq`,
  `PaperLib.Combinatorics.BlockDesign.hadamardSymmetricBIBD_isSymmetric`,
  `PaperLib.Combinatorics.BlockDesign.hadamardMatrix_equiv_symmetricTwoDesign`,
  `PaperLib.Combinatorics.BlockDesign.isHadamard_equiv_symmetricTwoDesign`,
  `PaperLib.Combinatorics.BlockDesign.isNormalizedHadamard_sylvesterHadamard`,
  `PaperLib.Combinatorics.BlockDesign.fanoDesign_isSymmetric`,
  `PaperLib.Combinatorics.BlockDesign.steinerS224_strict_fisher`,
  `PaperLib.Combinatorics.BlockDesign.not_exists_empty_bibd_fin_four`: Hadamard determinant
  bound, Hadamard–BIBD equivalence, and concrete constructions and witnesses.

## References

* T. Beth, D. Jungnickel, and H. Lenz, *Design Theory*, 2nd ed., Vol. I, Cambridge University
  Press, 1999.
* R. H. Bruck and H. J. Ryser, *The nonexistence of certain finite projective planes*,
  *Canad. J. Math.* **1** (1949), 88–93.
* S. Chowla and H. J. Ryser, *Combinatorial problems*, *Canad. J. Math.* **2** (1950), 93–99.
* [W. de Launey and D. L. Flannery, *Algebraic Design Theory*][deLauneyFlannery2011],
  Mathematical Surveys and Monographs **175**, American Mathematical Society, 2011,
  doi:10.1090/surv/175.
* R. A. Fisher, *An examination of the different possible solutions of a problem in incomplete
  blocks*, *Ann. Eugenics* **10** (1940), 52–75.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  Theorem 7.8.1.

## Tags

block design, t-design, BIBD, Fisher inequality, Bruck-Ryser-Chowla, Hadamard matrix
-/

public section

namespace PaperLib.Combinatorics.BlockDesign

open scoped Finset Matrix

/-! ### 1. Bundled `TDesign`, `BIBD`, Functoriality, and Basic API -/

section BundledDesign

/-- A bundled combinatorial `t`-`(v, k, l)`-design on a finite point type `V`. -/
@[ext]
structure TDesign (V : Type*) [Fintype V] (t v k l : ℕ) where
  /-- The finite family of `k`-element blocks. -/
  blocks : Finset (Finset V)
  /-- Verification that `blocks` forms a `t`-`(v, k, l)`-design on `V`. -/
  isTDesign : blocks.IsTDesign t v k l

/-- A balanced incomplete block design (`BIBD`) with parameters `(v, k, l)` is a
`2`-`(v, k, l)`-design. -/
abbrev BIBD (V : Type*) [Fintype V] (v k l : ℕ) := TDesign V 2 v k l

variable {V : Type*} [Fintype V] {t v k l : ℕ}

/-- The point carrier `V` of a `TDesign V t v k l` has cardinality `v`. -/
lemma TDesign.card_ground (D : TDesign V t v k l) : Fintype.card V = v :=
  D.isTDesign.card_ground

/-- The index `l` of a `TDesign V t v k l` is strictly positive. -/
lemma TDesign.pos (D : TDesign V t v k l) : 0 < l :=
  D.isTDesign.pos

/-- Every block `β ∈ D.blocks` has cardinality `k`. -/
lemma TDesign.card_block (D : TDesign V t v k l) {β : Finset V} (hβ : β ∈ D.blocks) : #β = k :=
  D.isTDesign.card_block hβ

/-- Every `t`-element subset `T ⊆ V` lies in `l` blocks of `D`. -/
lemma TDesign.card_filter_subset_eq [DecidableEq V] (D : TDesign V t v k l)
    {T : Finset V} (hT : #T = t) : #(D.blocks.filter (T ⊆ ·)) = l :=
  D.isTDesign.card_filter_subset_eq hT

/-- Every `t`-`(v, k, l)`-design with `t ≤ v` has at least one block. -/
lemma TDesign.nonempty (D : TDesign V t v k l) (htv : t ≤ v) : D.blocks.Nonempty :=
  D.isTDesign.nonempty htv

/-- Every `t`-`(v, k, l)`-design with `t ≤ v` satisfies `t ≤ k` and `k ≤ v`. -/
lemma TDesign.le_of_isTDesign (D : TDesign V t v k l) (htv : t ≤ v) : t ≤ k ∧ k ≤ v :=
  D.isTDesign.le_of_isTDesign htv

/-- A `TDesign` is symmetric if its number of blocks equals the number of points `v`. -/
@[expose] def TDesign.IsSymmetric (D : TDesign V t v k l) : Prop :=
  #D.blocks = v

/-- Definitional unfolding of `TDesign.IsSymmetric`. -/
lemma TDesign.isSymmetric_def (D : TDesign V t v k l) :
    D.IsSymmetric = (#D.blocks = v) := rfl

/-- Characterization of `TDesign.IsSymmetric`. -/
@[simp, grind =]
lemma TDesign.isSymmetric_iff (D : TDesign V t v k l) :
    D.IsSymmetric ↔ #D.blocks = v := Iff.rfl

/-- A `BIBD V v k l` is symmetric iff `D.blocks.IsSymmetricBIBD v k l`. -/
@[grind =]
lemma TDesign.isSymmetric_iff_isSymmetricBIBD (D : BIBD V v k l) :
    D.IsSymmetric ↔ D.blocks.IsSymmetricBIBD v k l := by
  rw [TDesign.isSymmetric_iff, Finset.isSymmetricBIBD_iff]
  exact ⟨fun h ↦ ⟨D.isTDesign, h⟩, fun h ↦ h.2⟩

/-- The block count `b = #D.blocks` of a `TDesign`. -/
@[expose] def TDesign.blockCount (D : TDesign V t v k l) : ℕ :=
  #D.blocks

/-- Definitional unfolding of `TDesign.blockCount`. -/
lemma TDesign.blockCount_def (D : TDesign V t v k l) :
    D.blockCount = #D.blocks := rfl

/-- `D.blockCount` equals `#D.blocks`. -/
@[simp, grind =]
lemma TDesign.blockCount_eq_card (D : TDesign V t v k l) :
    D.blockCount = #D.blocks := rfl

/-- In a symmetric design, the block count equals `v`. -/
lemma TDesign.IsSymmetric.blockCount_eq {D : TDesign V t v k l} (hSym : D.IsSymmetric) :
    D.blockCount = v := hSym

/-- The replication number `λ₁ = l * (v - 1).choose (t - 1) / (k - 1).choose (t - 1)` of a
`t`-`(v, k, l)`-design. -/
@[expose] def TDesign.replicationNumber (_D : TDesign V t v k l) : ℕ :=
  l * (v - 1).choose (t - 1) / (k - 1).choose (t - 1)

/-- Definitional unfolding of `TDesign.replicationNumber`. -/
lemma TDesign.replicationNumber_def (D : TDesign V t v k l) :
    D.replicationNumber = l * (v - 1).choose (t - 1) / (k - 1).choose (t - 1) := rfl

/-- For a `(v, k, l)`-BIBD, `D.replicationNumber` simplifies to `l * (v - 1) / (k - 1)`. -/
@[simp, grind =]
lemma TDesign.bibd_replicationNumber_eq (D : BIBD V v k l) :
    D.replicationNumber = l * (v - 1) / (k - 1) := by
  simp only [TDesign.replicationNumber_def, Nat.add_one_sub_one, Nat.choose_one_right]

/-- For a `(v, k, l)`-BIBD, `D.replicationNumber` coincides with
`Configuration.replicationNumber V k l`. -/
lemma TDesign.bibd_replicationNumber_eq_configuration (D : BIBD V v k l) :
    D.replicationNumber = Configuration.replicationNumber V k l := by
  rw [TDesign.bibd_replicationNumber_eq, Configuration.replicationNumber_eq_fintypeCard,
    D.card_ground, Nat.mul_comm]

/-- The `V × D.blocks` point-block `0`-`1` incidence matrix of `D` over `R`. -/
@[expose] noncomputable def TDesign.incidenceMatrix (D : TDesign V t v k l)
    (R : Type*) [Zero R] [One R] : Matrix V D.blocks R :=
  Configuration.incidenceMatrix R V D.blocks

/-- Definitional unfolding of `TDesign.incidenceMatrix`. -/
lemma TDesign.incidenceMatrix_def (D : TDesign V t v k l) (R : Type*) [Zero R] [One R] :
    D.incidenceMatrix R = Configuration.incidenceMatrix R V D.blocks := rfl

/-- Entry formula for `TDesign.incidenceMatrix` using `[DecidableEq V]`. -/
@[simp, grind =]
lemma TDesign.incidenceMatrix_apply [DecidableEq V] (D : TDesign V t v k l)
    (R : Type*) [Zero R] [One R] (p : V) (β : D.blocks) :
    D.incidenceMatrix R p β = if p ∈ β.1 then 1 else 0 :=
  Configuration.incidenceMatrix_apply p β

/-- When `p ∈ β.1`, the `(p, β)`-entry of `D.incidenceMatrix R` is `1`. -/
lemma TDesign.incidenceMatrix_apply_of_mem (D : TDesign V t v k l) (R : Type*) [Zero R] [One R]
    {p : V} {β : D.blocks} (h : p ∈ β.1) : D.incidenceMatrix R p β = 1 :=
  Configuration.incidenceMatrix_apply_of_mem h

/-- When `p ∉ β.1`, the `(p, β)`-entry of `D.incidenceMatrix R` is `0`. -/
lemma TDesign.incidenceMatrix_apply_of_notMem (D : TDesign V t v k l) (R : Type*) [Zero R] [One R]
    {p : V} {β : D.blocks} (h : p ∉ β.1) : D.incidenceMatrix R p β = 0 :=
  Configuration.incidenceMatrix_apply_of_notMem h

/-- Every `(v, k, l)`-BIBD `D` gives a `Configuration.IsBlockDesign V D.blocks k l`. -/
lemma TDesign.configurationIsBlockDesign (D : BIBD V v k l) :
    Configuration.IsBlockDesign V D.blocks k l :=
  Finset.IsBIBD.configurationIsBlockDesign D.isTDesign

/-- Every symmetric `(v, k, l)`-BIBD `D` (`2 ≤ v`) gives `Configuration.IsSymmetricConfig`. -/
lemma TDesign.configurationIsSymmetricConfig (D : BIBD V v k l) (hSym : D.IsSymmetric)
    (hv : 2 ≤ v) : Configuration.IsSymmetricConfig V D.blocks k :=
  (D.isSymmetric_iff_isSymmetricBIBD.mp hSym).configurationIsSymmetricConfig hv

/-- Transport a `TDesign` along an equivalence `e : V ≃ W`. -/
@[expose] def TDesign.mapEquiv {W : Type*} [Fintype W] (e : V ≃ W)
    (D : TDesign V t v k l) : TDesign W t v k l where
  blocks := D.blocks.map (Finset.mapEmbedding e.toEmbedding).toEmbedding
  isTDesign := e.isTDesign_map D.isTDesign

/-- Definitional unfolding of `TDesign.mapEquiv`. -/
lemma TDesign.mapEquiv_def {W : Type*} [Fintype W] (e : V ≃ W) (D : TDesign V t v k l) :
    D.mapEquiv e =
      ⟨D.blocks.map (Finset.mapEmbedding e.toEmbedding).toEmbedding, e.isTDesign_map D.isTDesign⟩ :=
  rfl

/-- The blocks of `D.mapEquiv e` are the images of `D.blocks` under `Finset.mapEmbedding`. -/
@[simp, grind =]
lemma TDesign.mapEquiv_blocks {W : Type*} [Fintype W] (e : V ≃ W) (D : TDesign V t v k l) :
    (D.mapEquiv e).blocks = D.blocks.map (Finset.mapEmbedding e.toEmbedding).toEmbedding := rfl

/-- Transport along `Equiv.refl V` is the identity on `TDesign`. -/
@[simp, grind =]
lemma TDesign.mapEquiv_refl (D : TDesign V t v k l) :
    D.mapEquiv (Equiv.refl V) = D := by
  ext β
  simp [TDesign.mapEquiv_blocks]

/-- Transport along equivalences is functorial under composition. -/
lemma TDesign.mapEquiv_trans {W U : Type*} [Fintype W] [Fintype U]
    (e₁ : V ≃ W) (e₂ : W ≃ U) (D : TDesign V t v k l) :
    (D.mapEquiv e₁).mapEquiv e₂ = D.mapEquiv (e₁.trans e₂) := by
  ext γ
  simp only [TDesign.mapEquiv_blocks, Finset.mem_map, RelEmbedding.coe_toEmbedding,
    Finset.mapEmbedding_apply]
  constructor
  · rintro ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
    refine ⟨β, hβ, ?_⟩
    rw [Finset.map_map]
    rfl
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨β.map e₁.toEmbedding, ⟨β, hβ, rfl⟩, ?_⟩
    rw [Finset.map_map]
    rfl

/-- Transporting along `e` and then `e.symm` recovers `D`. -/
@[simp, grind =]
lemma TDesign.mapEquiv_symm_mapEquiv {W : Type*} [Fintype W] (e : V ≃ W)
    (D : TDesign V t v k l) : (D.mapEquiv e).mapEquiv e.symm = D := by
  rw [TDesign.mapEquiv_trans, Equiv.self_trans_symm, TDesign.mapEquiv_refl]

/-- Transporting along `e.symm` and then `e` recovers `D`. -/
@[simp, grind =]
lemma TDesign.mapEquiv_mapEquiv_symm {W : Type*} [Fintype W] (e : V ≃ W)
    (D : TDesign W t v k l) : (D.mapEquiv e.symm).mapEquiv e = D := by
  rw [TDesign.mapEquiv_trans, Equiv.symm_trans_self, TDesign.mapEquiv_refl]

/-- Equivalence transport preserves `blockCount`. -/
@[grind =]
lemma TDesign.mapEquiv_blockCount {W : Type*} [Fintype W] (e : V ≃ W) (D : TDesign V t v k l) :
    (D.mapEquiv e).blockCount = D.blockCount := by
  simp only [TDesign.blockCount_eq_card, TDesign.mapEquiv_blocks, Finset.card_map]

/-- Equivalence transport preserves and reflects `IsSymmetric`. -/
@[grind =]
lemma TDesign.mapEquiv_isSymmetric_iff {W : Type*} [Fintype W] (e : V ≃ W)
    (D : TDesign V t v k l) : (D.mapEquiv e).IsSymmetric ↔ D.IsSymmetric := by
  simp only [TDesign.isSymmetric_iff, TDesign.mapEquiv_blocks, Finset.card_map]

end BundledDesign

section EquivFinsetBridge

/-- Canonical equivalence between `TDesign V t v k l` and
`{B : Finset (Finset V) // B.IsTDesign t v k l}`. -/
@[expose] def TDesign.equivFinsetIsTDesign (V : Type*) [Fintype V] (t v k l : ℕ) :
    TDesign V t v k l ≃ {B : Finset (Finset V) // B.IsTDesign t v k l} where
  toFun D := ⟨D.blocks, D.isTDesign⟩
  invFun B := ⟨B.1, B.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `TDesign.equivFinsetIsTDesign`. -/
lemma TDesign.equivFinsetIsTDesign_def (V : Type*) [Fintype V] (t v k l : ℕ) :
    TDesign.equivFinsetIsTDesign V t v k l =
      ⟨fun D ↦ ⟨D.blocks, D.isTDesign⟩, fun B ↦ ⟨B.1, B.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Forward application of `TDesign.equivFinsetIsTDesign`. -/
@[simp, grind =]
lemma TDesign.equivFinsetIsTDesign_apply {V : Type*} [Fintype V] {t v k l : ℕ}
    (D : TDesign V t v k l) :
    (TDesign.equivFinsetIsTDesign V t v k l D).1 = D.blocks := rfl

/-- Inverse application of `TDesign.equivFinsetIsTDesign`. -/
@[simp, grind =]
lemma TDesign.equivFinsetIsTDesign_symm_apply {V : Type*} [Fintype V] {t v k l : ℕ}
    (B : {B : Finset (Finset V) // B.IsTDesign t v k l}) :
    ((TDesign.equivFinsetIsTDesign V t v k l).symm B).blocks = B.1 := rfl

end EquivFinsetBridge

/-! ### 2. Downward Strength Reduction and BIBD Counting Identities -/

section DownwardAndCounting

variable {V : Type*} [Fintype V]

/-- Downward strength reduction on `TDesign`: every `t`-`(v, k, l)`-design with `s ≤ t ≤ k ≤ v`
yields an `s`-`(v, k, λ_s)`-design `D.toSDesign` on the same block family. -/
@[expose] def TDesign.toSDesign {t v k l : ℕ} (D : TDesign V t v k l) {s : ℕ}
    (hst : s ≤ t) (htk : t ≤ k) (hkv : k ≤ v) :
    TDesign V s v k (l * (v - s).choose (t - s) / (k - s).choose (t - s)) where
  blocks := D.blocks
  isTDesign := D.isTDesign.of_le hst htk hkv

/-- Definitional unfolding of `TDesign.toSDesign`. -/
lemma TDesign.toSDesign_def {t v k l s : ℕ} (D : TDesign V t v k l)
    (hst : s ≤ t) (htk : t ≤ k) (hkv : k ≤ v) :
    D.toSDesign hst htk hkv = ⟨D.blocks, D.isTDesign.of_le hst htk hkv⟩ := rfl

/-- `D.toSDesign` has the same underlying blocks as `D`. -/
@[simp, grind =]
lemma TDesign.toSDesign_blocks {t v k l s : ℕ} (D : TDesign V t v k l)
    (hst : s ≤ t) (htk : t ≤ k) (hkv : k ≤ v) :
    (D.toSDesign hst htk hkv).blocks = D.blocks := rfl

/-- **Downward replication formula**: for any `D : TDesign V t v k l` with `s ≤ t ≤ k ≤ v`,
`(k - s).choose (t - s) ∣ l * (v - s).choose (t - s)` and `D.blocks` is an `s`-`(v, k, λ_s)`
design with `λ_s = l * (v - s).choose (t - s) / (k - s).choose (t - s)`. -/
theorem tDesign_downward_replication_formula {t v k l s : ℕ} (D : TDesign V t v k l)
    (hst : s ≤ t) (htk : t ≤ k) (hkv : k ≤ v) :
    (k - s).choose (t - s) ∣ l * (v - s).choose (t - s) ∧
      (D.toSDesign hst htk hkv).blocks.IsTDesign s v k
        (l * (v - s).choose (t - s) / (k - s).choose (t - s)) :=
  ⟨D.isTDesign.choose_dvd_mul_choose hst (hst.trans (htk.trans hkv)),
    (D.toSDesign hst htk hkv).isTDesign⟩

/-- Total block counting formula `b * k.choose t = l * v.choose t` for `t`-designs. -/
theorem tDesign_card_blocks_mul_choose_eq {t v k l : ℕ} (D : TDesign V t v k l) :
    D.blockCount * k.choose t = l * v.choose t :=
  D.isTDesign.card_mul_choose_eq

/-- Every `s`-element subset `S ⊆ V` lies in `λ_s` blocks of `D` when `s ≤ t ≤ k ≤ v`. -/
theorem tDesign_card_filter_subset_eq [DecidableEq V] {t v k l s : ℕ} (D : TDesign V t v k l)
    (hst : s ≤ t) (htk : t ≤ k) (hkv : k ≤ v) {S : Finset V} (hS : #S = s) :
    #(D.blocks.filter (S ⊆ ·)) = l * (v - s).choose (t - s) / (k - s).choose (t - s) :=
  (D.toSDesign hst htk hkv).card_filter_subset_eq hS

/-- Fundamental BIBD replication identity `l * (v - 1) = r * (k - 1)`. -/
theorem bibd_lambda_mul_sub_one_eq {v k l : ℕ} (D : BIBD V v k l) (hv : 2 ≤ v) :
    l * (v - 1) = D.replicationNumber * (k - 1) := by
  have : k ≤ v := (D.le_of_isTDesign hv).2
  have hdvd : k - 1 ∣ l * (v - 1) := by
    simpa using D.isTDesign.choose_dvd_mul_choose (s := 1) (by decide) (by omega)
  rw [TDesign.bibd_replicationNumber_eq, Nat.div_mul_cancel hdvd]

/-- Fundamental BIBD total-flag identity `b * k = v * r`. -/
theorem bibd_blockCount_mul_eq {v k l : ℕ} (D : BIBD V v k l) (hv : 2 ≤ v) :
    D.blockCount * k = v * D.replicationNumber := by
  have hle := D.le_of_isTDesign hv
  have := D.configurationIsBlockDesign
  have hcfg := Configuration.IsBlockDesign.fintypeCard_points_mul_replicationNumber_eq
    (P := V) (L := D.blocks) (m := l) hle.1
  rw [Fintype.card_coe D.blocks, D.card_ground,
    ← TDesign.bibd_replicationNumber_eq_configuration D] at hcfg
  exact hcfg.symm

/-- Every point `p : V` in a `(v, k, l)`-BIBD (`2 ≤ v`) lies in exactly `D.replicationNumber`
blocks. -/
theorem bibd_card_filter_mem_eq [DecidableEq V] {v k l : ℕ} (D : BIBD V v k l) (hv : 2 ≤ v)
    (p : V) : #(D.blocks.filter (p ∈ ·)) = D.replicationNumber := by
  have hle := D.le_of_isTDesign hv
  have h := tDesign_card_filter_subset_eq D (s := 1) (by decide) hle.1 hle.2
    (Finset.card_singleton p)
  have hflt : D.blocks.filter ({p} ⊆ ·) = D.blocks.filter (p ∈ ·) := by
    ext β; simp
  rw [hflt] at h
  simpa [TDesign.bibd_replicationNumber_eq] using h

end DownwardAndCounting

/-! ### 3. Incidence Matrix Gram Identity, Determinant, and Fisher's Inequality -/

section IncidenceGramAndFisher

variable {V : Type*} [Fintype V]

/-- **BIBD incidence Gram identity**: for any `(v, k, l)`-BIBD with `2 ≤ v` and `2 ≤ k` over any
commutative ring `R`, `N * Nᵀ = (r - l) • 1 + l • J`. -/
theorem bibd_incidenceMatrix_gram_eq [DecidableEq V] {v k l : ℕ} (D : BIBD V v k l)
    (_hv : 2 ≤ v) (hk : 2 ≤ k) {R : Type*} [CommRing R] :
    D.incidenceMatrix R * (D.incidenceMatrix R)ᵀ =
      ((D.replicationNumber : R) - (l : R)) • (1 : Matrix V V R) +
        (l : R) • Matrix.of fun _ _ ↦ (1 : R) := by
  have := D.configurationIsBlockDesign
  have : Configuration.IsPointRegular V D.blocks D.replicationNumber := by
    rw [TDesign.bibd_replicationNumber_eq_configuration]
    exact Configuration.IsBlockDesign.isPointRegular (P := V) (L := D.blocks) (m := l) hk
  exact Configuration.incidenceMatrix_mul_transpose_eq R V D.blocks
    (r := D.replicationNumber) (m := l)

/-- **BIBD incidence Gram determinant**: for any `(v, k, l)`-BIBD with `2 ≤ v` and `2 ≤ k` over
any commutative ring `R`, `det (N * Nᵀ) = r * k * (r - l) ^ (v - 1)`. -/
theorem bibd_incidenceMatrix_gram_det_eq [DecidableEq V] {v k l : ℕ} (D : BIBD V v k l)
    (hv : 2 ≤ v) (hk : 2 ≤ k) {R : Type*} [CommRing R] :
    (D.incidenceMatrix R * (D.incidenceMatrix R)ᵀ).det =
      (D.replicationNumber : R) * (k : R) * ((D.replicationNumber : R) - (l : R)) ^ (v - 1) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by rw [D.card_ground]; omega)
  have := D.configurationIsBlockDesign
  have : Configuration.IsPointRegular V D.blocks D.replicationNumber := by
    rw [TDesign.bibd_replicationNumber_eq_configuration]
    exact Configuration.IsBlockDesign.isPointRegular (P := V) (L := D.blocks) (m := l) hk
  rw [TDesign.incidenceMatrix_def,
    Configuration.det_incidenceMatrix_mul_transpose R V D.blocks
      (r := D.replicationNumber) (k := k) (m := l),
    D.card_ground]

/-- **Fisher's inequality**: in any incomplete `(v, k, l)`-BIBD with `1 < k` and `k < v`, the
number of blocks is at least the number of points, `v ≤ D.blocks.card`. -/
theorem fisher_inequality_points_le_blocks {v k l : ℕ} (D : BIBD V v k l)
    (hk1 : 1 < k) (hkv : k < v) : v ≤ #D.blocks := by
  have := D.configurationIsBlockDesign
  have hP : 2 ≤ Fintype.card V := by rw [D.card_ground]; omega
  have hk : k < Fintype.card V := by rw [D.card_ground]; exact hkv
  have hle := Configuration.IsBlockDesign.fintypeCard_points_le_fintypeCard_lines
    (P := V) (L := D.blocks) (k := k) (m := l) hP hk D.pos
  rwa [D.card_ground, Fintype.card_coe] at hle

/-- In any incomplete `(v, k, l)`-BIBD (`2 ≤ v`, `k < v`), the index `l` is strictly smaller than
the replication number `r`. -/
theorem fisher_inequality_lt_replicationNumber {v k l : ℕ} (D : BIBD V v k l)
    (hv : 2 ≤ v) (hkv : k < v) : l < D.replicationNumber := by
  have := D.configurationIsBlockDesign
  rw [TDesign.bibd_replicationNumber_eq_configuration]
  exact Configuration.IsBlockDesign.lt_replicationNumber_of_fintypeCard
    (P := V) (L := D.blocks) (k := k) (m := l) (by rw [D.card_ground]; exact hv)
    (by rw [D.card_ground]; exact hkv) D.pos

/-- In any incomplete `(v, k, l)`-BIBD (`1 < k`, `k < v`), the block size `k` is at most the
replication number `r`. -/
theorem fisher_inequality_blockSize_le_replicationNumber {v k l : ℕ} (D : BIBD V v k l)
    (hk1 : 1 < k) (hkv : k < v) : k ≤ D.replicationNumber := by
  have hv : 2 ≤ v := by omega
  have hle := fisher_inequality_points_le_blocks D hk1 hkv
  have hmul := bibd_blockCount_mul_eq D hv
  rw [TDesign.blockCount_eq_card] at hmul
  nlinarith

end IncidenceGramAndFisher

/-! ### 4. Symmetric BIBDs, Ryser Duality, and the Bruck–Ryser–Chowla Theorem -/

section SymmetricAndBRC

variable {V : Type*} [Fintype V]

private lemma symmetric_natCard_eq {v k l : ℕ} (D : BIBD V v k l) (hSym : D.IsSymmetric) :
    Nat.card V = Nat.card D.blocks := by
  rw [Nat.card_eq_fintype_card, D.card_ground, Nat.card_eq_fintype_card, Fintype.card_coe, hSym]

/-- In a symmetric `(v, k, l)`-BIBD with `2 ≤ v`, the replication number equals the block size
`k`. -/
theorem TDesign.IsSymmetric.replicationNumber_eq {v k l : ℕ} {D : BIBD V v k l}
    (hSym : D.IsSymmetric) (hv : 2 ≤ v) : D.replicationNumber = k := by
  have := D.configurationIsBlockDesign
  have hcard := symmetric_natCard_eq D hSym
  have hP : 2 ≤ Nat.card V := by rwa [Nat.card_eq_fintype_card, D.card_ground]
  rw [TDesign.bibd_replicationNumber_eq_configuration]
  exact Configuration.IsBlockDesign.replicationNumber_eq_of_card_eq
    (P := V) (L := D.blocks) (k := k) (m := l) hcard hP D.pos

private lemma symmetric_lt_blockSize {v k l : ℕ} (D : BIBD V v k l) (hSym : D.IsSymmetric)
    (hv : 2 ≤ v) (hkv : k < v) : l < k := by
  have hr_lt := fisher_inequality_lt_replicationNumber D hv hkv
  rwa [hSym.replicationNumber_eq hv] at hr_lt

/-- **Ryser's dual design and uniform block intersection theorem**: for any symmetric
`(v, k, l)`-BIBD `D` with `2 ≤ v` and `k < v`, any two distinct blocks intersect in `l` points
and the dual configuration `(Dual D.blocks, Dual V)` is a `(k, l)`-block design. -/
theorem symmetricBIBD_dual_and_blockIntersection [DecidableEq V] {v k l : ℕ} (D : BIBD V v k l)
    (hSym : D.IsSymmetric) (hv : 2 ≤ v) (hkv : k < v) :
    (∀ {β₁ β₂ : Finset V}, β₁ ∈ D.blocks → β₂ ∈ D.blocks → β₁ ≠ β₂ → #(β₁ ∩ β₂) = l) ∧
      @Configuration.IsBlockDesign (Configuration.Dual D.blocks) (Configuration.Dual V)
        (Configuration.instMembershipDual V D.blocks) k l := by
  have hSymB : D.blocks.IsSymmetricBIBD v k l := D.isSymmetric_iff_isSymmetricBIBD.mp hSym
  have := D.configurationIsBlockDesign
  have hcard := symmetric_natCard_eq D hSym
  have hP : 2 ≤ Nat.card V := by rwa [Nat.card_eq_fintype_card, D.card_ground]
  have hkP : k < Nat.card V := by rwa [Nat.card_eq_fintype_card, D.card_ground]
  refine ⟨fun hβ₁ hβ₂ hne ↦ hSymB.card_inter_eq hkv hβ₁ hβ₂ hne, ?_⟩
  exact @Configuration.IsBlockDesign.dual_of_card_eq V D.blocks _ k l _ _
    D.configurationIsBlockDesign hcard hP hkP D.pos

/-- The dual block associated to a point `p : V`, consisting of all blocks `β : D.blocks`
containing `p`. -/
@[expose] def TDesign.dualBlock [DecidableEq V] {v k l : ℕ} (D : BIBD V v k l) (p : V) :
    Finset D.blocks :=
  Finset.univ.filter fun β : D.blocks ↦ p ∈ β.1

/-- Definitional unfolding of `TDesign.dualBlock`. -/
lemma TDesign.dualBlock_def [DecidableEq V] {v k l : ℕ} (D : BIBD V v k l) (p : V) :
    D.dualBlock p = Finset.univ.filter fun β : D.blocks ↦ p ∈ β.1 := rfl

/-- Membership in `D.dualBlock p`. -/
@[simp, grind =]
lemma TDesign.mem_dualBlock_iff [DecidableEq V] {v k l : ℕ} (D : BIBD V v k l) (p : V)
    (β : D.blocks) : β ∈ D.dualBlock p ↔ p ∈ β.1 := by
  simp only [TDesign.dualBlock_def, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma dualBlock_injective [DecidableEq V] {v k l : ℕ} (D : BIBD V v k l)
    (hSym : D.IsSymmetric) (hv : 2 ≤ v) (hkv : k < v) : Function.Injective D.dualBlock := by
  intro p₁ p₂ heq
  by_contra hne
  have hSymB : D.blocks.IsSymmetricBIBD v k l := D.isSymmetric_iff_isSymmetricBIBD.mp hSym
  have hflt : D.blocks.filter (fun β ↦ p₁ ∈ β ∧ p₂ ∈ β) = D.blocks.filter (p₁ ∈ ·) := by
    ext β
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨hβ, hp₁, _⟩ ↦ ⟨hβ, hp₁⟩, fun ⟨hβ, hp₁⟩ ↦ ⟨hβ, hp₁, ?_⟩⟩
    have hmem : (⟨β, hβ⟩ : D.blocks) ∈ D.dualBlock p₁ := (TDesign.mem_dualBlock_iff D p₁ _).mpr hp₁
    rw [heq] at hmem
    exact (TDesign.mem_dualBlock_iff D p₂ _).mp hmem
  have hl_eq_k : l = k := by
    rw [← Finset.IsBIBD.card_filter_pair_eq D.isTDesign hne, hflt, hSymB.card_filter_mem_eq hv p₁]
  have hlt := symmetric_lt_blockSize D hSym hv hkv
  omega

/-- The **dual `(v, k, l)`-BIBD** on `D.blocks` induced by a symmetric `(v, k, l)`-BIBD `D`. -/
@[expose] def TDesign.dual [DecidableEq V] {v k l : ℕ} (D : BIBD V v k l)
    (hSym : D.IsSymmetric) (hv : 2 ≤ v) (hkv : k < v) : BIBD D.blocks v k l where
  blocks := Finset.univ.image D.dualBlock
  isTDesign := by
    have hSymB : D.blocks.IsSymmetricBIBD v k l := D.isSymmetric_iff_isSymmetricBIBD.mp hSym
    have hinj := dualBlock_injective D hSym hv hkv
    rw [Finset.isTDesign_iff]
    refine ⟨(Fintype.card_coe D.blocks).trans hSym, D.pos, fun γ hγ ↦ ?_, fun T hT ↦ ?_⟩
    · rcases Finset.mem_image.mp hγ with ⟨p, -, rfl⟩
      rw [TDesign.dualBlock_def]
      calc #(Finset.univ.filter fun β : D.blocks ↦ p ∈ β.1)
          = Fintype.card {β : D.blocks // p ∈ β.1} := (Fintype.card_subtype _).symm
        _ = Nat.card {β : D.blocks // p ∈ β} := (Nat.card_eq_fintype_card).symm
        _ = Configuration.lineCount D.blocks p := rfl
        _ = #(D.blocks.filter (p ∈ ·)) := Finset.lineCount_blockSubtype_eq_card_filter D.blocks p
        _ = k := hSymB.card_filter_mem_eq hv p
    · obtain ⟨β₁, β₂, hne, rfl⟩ := Finset.card_eq_two.mp hT
      have himg : (Finset.univ.image D.dualBlock).filter ({β₁, β₂} ⊆ ·) =
          (Finset.univ.filter fun p : V ↦ p ∈ β₁.1 ∩ β₂.1).image D.dualBlock := by
        ext γ
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_inter]
        constructor
        · rintro ⟨⟨p, rfl⟩, hp₁, hp₂⟩
          exact ⟨p, ⟨(TDesign.mem_dualBlock_iff D p β₁).mp hp₁,
            (TDesign.mem_dualBlock_iff D p β₂).mp hp₂⟩, rfl⟩
        · rintro ⟨p, ⟨hp₁, hp₂⟩, rfl⟩
          exact ⟨⟨p, rfl⟩, (TDesign.mem_dualBlock_iff D p β₁).mpr hp₁,
            (TDesign.mem_dualBlock_iff D p β₂).mpr hp₂⟩
      rw [himg, Finset.card_image_of_injective _ hinj,
        show (Finset.univ.filter fun p : V ↦ p ∈ β₁.1 ∩ β₂.1) = β₁.1 ∩ β₂.1 by ext p; simp]
      exact hSymB.card_inter_eq hkv β₁.2 β₂.2 (mt Subtype.ext hne)

/-- Block family of the dual BIBD `D.dual`. -/
@[simp, grind =]
lemma TDesign.dual_blocks [DecidableEq V] {v k l : ℕ} (D : BIBD V v k l) (hSym : D.IsSymmetric)
    (hv : 2 ≤ v) (hkv : k < v) :
    (D.dual hSym hv hkv).blocks = Finset.univ.image D.dualBlock := rfl

/-- The dual BIBD `D.dual` of a symmetric BIBD is itself symmetric. -/
theorem TDesign.dual_isSymmetric [DecidableEq V] {v k l : ℕ} (D : BIBD V v k l)
    (hSym : D.IsSymmetric) (hv : 2 ≤ v) (hkv : k < v) : (D.dual hSym hv hkv).IsSymmetric := by
  rw [TDesign.isSymmetric_iff, TDesign.dual_blocks,
    Finset.card_image_of_injective _ (dualBlock_injective D hSym hv hkv), Finset.card_univ,
    D.card_ground]

private lemma brc_linear_elimination :
    ∀ (m : ℕ) (L : Fin m → (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ),
      ∃ y : Fin (m + 1) → ℚ, y (Fin.last m) = 1 ∧ ∀ i : Fin m, (L i y) ^ 2 = (y i.castSucc) ^ 2
  | 0, _ => ⟨fun _ ↦ 1, rfl, fun i ↦ Fin.elim0 i⟩
  | m + 1, L => by
    -- Step 1: Eliminate coordinate `0` via `L 0 y = ε * y 0` with `ε ∈ {-1, 1}`, choosing
    -- `ε` so `ε - c ≠ 0` where `c = L 0 (Pi.single 0 1)`.
    let consZero : (Fin (m + 1) → ℚ) →ₗ[ℚ] (Fin (m + 2) → ℚ) :=
      { toFun := fun u ↦ Fin.cons (0 : ℚ) u
        map_add' := fun u v ↦ by
          ext i
          refine Fin.cases (by simp) (fun j ↦ by simp) i
        map_smul' := fun a u ↦ by
          ext i
          refine Fin.cases (by simp) (fun j ↦ by simp) i }
    let g : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ := (L 0).comp consZero
    let c : ℚ := L 0 (Pi.single 0 1)
    let ε : ℚ := if c = 1 then -1 else 1
    have hε_sq : ε ^ 2 = 1 := by dsimp [ε]; split_ifs <;> norm_num
    have hε_sub : ε - c ≠ 0 := by
      dsimp [ε]
      split_ifs with hc
      · rw [hc]; norm_num
      · exact sub_ne_zero.mpr (Ne.symm hc)
    let y0Lin : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ := (ε - c)⁻¹ • g
    let liftLin : (Fin (m + 1) → ℚ) →ₗ[ℚ] (Fin (m + 2) → ℚ) :=
      { toFun := fun y' ↦ Fin.cons (y0Lin y') y'
        map_add' := fun u v ↦ by
          ext i
          refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
        map_smul' := fun a u ↦ by
          ext i
          refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp }
    have hfirst : ∀ y' : Fin (m + 1) → ℚ, L 0 (liftLin y') = ε * y0Lin y' := by
      intro y'
      have hdecomp : liftLin y' = y0Lin y' • Pi.single (0 : Fin (m + 2)) (1 : ℚ) + consZero y' := by
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [liftLin, consZero]
      rw [hdecomp, map_add, map_smul, smul_eq_mul]
      change y0Lin y' * c + g y' = ε * y0Lin y'
      have hy0 : y0Lin y' = (ε - c)⁻¹ * g y' := rfl
      rw [hy0]
      field_simp
      ring
    -- Step 2: Apply the induction hypothesis to the remaining `m` linear forms on `y'`.
    obtain ⟨y', hy'_last, hy'_sq⟩ := brc_linear_elimination m fun j ↦ (L j.succ).comp liftLin
    refine ⟨liftLin y', ?_, fun i ↦ ?_⟩
    · change (Fin.cons (y0Lin y') y' : Fin (m + 2) → ℚ) (Fin.last (m + 1)) = 1
      rw [← Fin.succ_last, Fin.cons_succ]
      exact hy'_last
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · rw [hfirst y', mul_pow, hε_sq, one_mul]
        rfl
      · simpa [Fin.castSucc_succ, liftLin] using hy'_sq j

private def fourTupleLin (a₀ a₁ a₂ a₃ n : ℚ) : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) where
  toFun u :=
    ![n⁻¹ * (a₀ * u 0 + a₁ * u 1 + a₂ * u 2 + a₃ * u 3),
      n⁻¹ * (-a₁ * u 0 + a₀ * u 1 + a₃ * u 2 - a₂ * u 3),
      n⁻¹ * (-a₂ * u 0 - a₃ * u 1 + a₀ * u 2 + a₁ * u 3),
      n⁻¹ * (-a₃ * u 0 + a₂ * u 1 - a₁ * u 2 + a₀ * u 3)]
  map_add' u v := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c u := by
    ext i
    fin_cases i <;> simp <;> ring

private lemma fourTupleLin_sum_sq {a₀ a₁ a₂ a₃ n : ℚ} (hn : n ≠ 0)
    (hsq : a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 = n) (u : Fin 4 → ℚ) :
    n * ∑ r : Fin 4, (fourTupleLin a₀ a₁ a₂ a₃ n u r) ^ 2 = ∑ r : Fin 4, u r ^ 2 := by
  simp only [Fin.sum_univ_four, fourTupleLin, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [← hsq]
  rw [← hsq] at hn
  field_simp
  ring

private def fourBlockLin (a₀ a₁ a₂ a₃ n : ℚ) (q : ℕ) :
    (Fin (q * 4) → ℚ) →ₗ[ℚ] (Fin (q * 4) → ℚ) where
  toFun y idx :=
    let p := finProdFinEquiv.symm idx
    fourTupleLin a₀ a₁ a₂ a₃ n (fun r ↦ y (finProdFinEquiv (p.1, r))) p.2
  map_add' u v := by
    ext idx
    have hfun : (fun r ↦ (u + v) (finProdFinEquiv ((finProdFinEquiv.symm idx).1, r))) =
        (fun r ↦ u (finProdFinEquiv ((finProdFinEquiv.symm idx).1, r))) +
          (fun r ↦ v (finProdFinEquiv ((finProdFinEquiv.symm idx).1, r))) := rfl
    change fourTupleLin a₀ a₁ a₂ a₃ n _ _ = _ + _
    rw [hfun, map_add, Pi.add_apply]
  map_smul' c u := by
    ext idx
    have hfun : (fun r ↦ (c • u) (finProdFinEquiv ((finProdFinEquiv.symm idx).1, r))) =
        c • (fun r ↦ u (finProdFinEquiv ((finProdFinEquiv.symm idx).1, r))) := rfl
    change fourTupleLin a₀ a₁ a₂ a₃ n _ _ = c * _
    rw [hfun, map_smul, Pi.smul_apply, smul_eq_mul]

private lemma fourBlockLin_sum_sq {a₀ a₁ a₂ a₃ n : ℚ} (hn : n ≠ 0)
    (hsq : a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 = n) (q : ℕ) (y : Fin (q * 4) → ℚ) :
    n * ∑ idx : Fin (q * 4), (fourBlockLin a₀ a₁ a₂ a₃ n q y idx) ^ 2 =
      ∑ idx : Fin (q * 4), y idx ^ 2 := by
  calc n * ∑ idx : Fin (q * 4), (fourBlockLin a₀ a₁ a₂ a₃ n q y idx) ^ 2
      = n * ∑ p : Fin q × Fin 4, (fourBlockLin a₀ a₁ a₂ a₃ n q y (finProdFinEquiv p)) ^ 2 := by
        congr 1
        exact (Equiv.sum_comp finProdFinEquiv _).symm
    _ = ∑ j : Fin q, n * ∑ r : Fin 4,
          (fourTupleLin a₀ a₁ a₂ a₃ n (fun r' ↦ y (finProdFinEquiv (j, r'))) r) ^ 2 := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp [fourBlockLin]
        rw [Equiv.symm_apply_apply]
    _ = ∑ j : Fin q, ∑ r : Fin 4, y (finProdFinEquiv (j, r)) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ fourTupleLin_sum_sq hn hsq _
    _ = ∑ idx : Fin (q * 4), y idx ^ 2 := by
        rw [← Fintype.sum_prod_type (f := fun p : Fin q × Fin 4 ↦ y (finProdFinEquiv p) ^ 2)]
        exact Equiv.sum_comp finProdFinEquiv fun idx ↦ y idx ^ 2

private lemma clear_den_diophantine {n l sgn : ℤ} {xQ yQ zQ : ℚ}
    (hne : xQ ≠ 0 ∨ yQ ≠ 0 ∨ zQ ≠ 0)
    (heq : zQ ^ 2 = (n : ℚ) * xQ ^ 2 + (sgn : ℚ) * (l : ℚ) * yQ ^ 2) :
    ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ z ^ 2 = n * x ^ 2 + sgn * l * y ^ 2 := by
  let xZ : ℤ := xQ.num * (yQ.den : ℤ) * (zQ.den : ℤ)
  let yZ : ℤ := (xQ.den : ℤ) * yQ.num * (zQ.den : ℤ)
  let zZ : ℤ := (xQ.den : ℤ) * (yQ.den : ℤ) * zQ.num
  let d : ℚ := (xQ.den : ℚ) * (yQ.den : ℚ) * (zQ.den : ℚ)
  have hd_ne : d ≠ 0 := by
    have hx : (xQ.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr xQ.den_nz
    have hy : (yQ.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr yQ.den_nz
    have hz : (zQ.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr zQ.den_nz
    exact mul_ne_zero (mul_ne_zero hx hy) hz
  have hxQ : (xZ : ℚ) = d * xQ := by
    dsimp [xZ, d]
    push_cast
    rw [show (xQ.den : ℚ) * (yQ.den : ℚ) * (zQ.den : ℚ) * xQ =
      (xQ * (xQ.den : ℚ)) * (yQ.den : ℚ) * (zQ.den : ℚ) by ring, Rat.mul_den_eq_num]
  have hyQ : (yZ : ℚ) = d * yQ := by
    dsimp [yZ, d]
    push_cast
    rw [show (xQ.den : ℚ) * (yQ.den : ℚ) * (zQ.den : ℚ) * yQ =
      (xQ.den : ℚ) * (yQ * (yQ.den : ℚ)) * (zQ.den : ℚ) by ring, Rat.mul_den_eq_num]
  have hzQ : (zZ : ℚ) = d * zQ := by
    dsimp [zZ, d]
    push_cast
    rw [show (xQ.den : ℚ) * (yQ.den : ℚ) * (zQ.den : ℚ) * zQ =
      (xQ.den : ℚ) * (yQ.den : ℚ) * (zQ * (zQ.den : ℚ)) by ring, Rat.mul_den_eq_num]
  refine ⟨xZ, yZ, zZ, ?_, ?_⟩
  · rcases hne with h | h | h
    · left; intro hx0; apply mul_ne_zero hd_ne h; rw [← hxQ, hx0, Int.cast_zero]
    · right; left; intro hy0; apply mul_ne_zero hd_ne h; rw [← hyQ, hy0, Int.cast_zero]
    · right; right; intro hz0; apply mul_ne_zero hd_ne h; rw [← hzQ, hz0, Int.cast_zero]
  · apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hxQ, hyQ, hzQ]
    calc (d * zQ) ^ 2 = d ^ 2 * zQ ^ 2 := by ring
      _ = d ^ 2 * ((n : ℚ) * xQ ^ 2 + (sgn : ℚ) * (l : ℚ) * yQ ^ 2) := by rw [heq]
      _ = (n : ℚ) * (d * xQ) ^ 2 + (sgn : ℚ) * (l : ℚ) * (d * yQ) ^ 2 := by ring

private lemma brc_incidence_quadForm {v k l : ℕ} (D : BIBD V v k l)
    (hSym : D.IsSymmetric) (hv : 2 ≤ v) (hkv : k < v) :
    ∃ M : Matrix (Fin v) (Fin v) ℚ, ∀ x : Fin v → ℚ,
      ∑ i : Fin v, (M *ᵥ x) i ^ 2 =
        ((k - l : ℕ) : ℚ) * ∑ i : Fin v, x i ^ 2 + (l : ℚ) * (∑ i : Fin v, x i) ^ 2 := by
  classical
  have hl_lt_k := symmetric_lt_blockSize D hSym hv hkv
  let eV : Fin v ≃ V := (Fintype.equivFinOfCardEq D.card_ground).symm
  let eB : Fin v ≃ D.blocks := (D.blocks.equivFinOfCardEq hSym).symm
  let σ : V ≃ D.blocks := eV.symm.trans eB
  let M_V : Matrix V V ℚ := Matrix.of fun p q ↦ Configuration.incidenceMatrix ℚ V D.blocks p (σ q)
  have hMtM_V : M_Vᵀ * M_V = ((k - l : ℕ) : ℚ) • (1 : Matrix V V ℚ) +
      (l : ℚ) • Matrix.of fun _ _ ↦ (1 : ℚ) := by
    have := D.configurationIsBlockDesign
    have h := Configuration.IsBlockDesign.transpose_mul_incidenceMatrix_submatrix_eq
      (P := V) (L := D.blocks) (k := k) (m := l) (by rw [D.card_ground]; exact hv)
      (by rw [D.card_ground]; exact hkv) D.pos σ
    simpa [M_V, Nat.cast_sub hl_lt_k.le] using h
  let M : Matrix (Fin v) (Fin v) ℚ := M_V.submatrix eV eV
  have hMtM : Mᵀ * M = ((k - l : ℕ) : ℚ) • (1 : Matrix (Fin v) (Fin v) ℚ) +
      (l : ℚ) • Matrix.of fun _ _ ↦ (1 : ℚ) := by
    ext i j
    have hmul : (Mᵀ * M) i j = (M_Vᵀ * M_V) (eV i) (eV j) := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact eV.sum_comp fun r ↦ M_Vᵀ (eV i) r * M_V r (eV j)
    rw [hmul, hMtM_V]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul,
      eV.apply_eq_iff_eq]
  refine ⟨M, fun x ↦ ?_⟩
  have hdot : ∑ i : Fin v, (M *ᵥ x) i ^ 2 = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
    simp [dotProduct, sq]
  rw [hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hMtM]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hJx : (Matrix.of (fun _ _ : Fin v ↦ (1 : ℚ)) *ᵥ x) = fun _ ↦ ∑ j : Fin v, x j := by
    ext i; simp [Matrix.mulVec, dotProduct]
  rw [hJx]
  simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, sq]

private lemma brc_odd_mod_four_eq_one {n l v q : ℕ} (hn_pos : 0 < n) (hv_eq : v = q * 4 + 1)
    {a₀ a₁ a₂ a₃ : ℚ} (ha_sq : a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 = (n : ℚ))
    (M : Matrix (Fin v) (Fin v) ℚ)
    (hquad : ∀ x : Fin v → ℚ,
      ∑ i : Fin v, (M *ᵥ x) i ^ 2 =
        (n : ℚ) * ∑ i : Fin v, x i ^ 2 + (l : ℚ) * (∑ i : Fin v, x i) ^ 2) :
    ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ z ^ 2 = (n : ℤ) * x ^ 2 + (l : ℤ) * y ^ 2 := by
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  -- Step 1: Reindex `M` and the quadratic form identity onto `Fin (q * 4 + 1)`.
  let e : Fin (q * 4 + 1) ≃ Fin v := finCongr hv_eq.symm
  let M' : Matrix (Fin (q * 4 + 1)) (Fin (q * 4 + 1)) ℚ := M.submatrix e e
  have hquad' : ∀ x : Fin (q * 4 + 1) → ℚ,
      ∑ i : Fin (q * 4 + 1), (M' *ᵥ x) i ^ 2 =
        (n : ℚ) * ∑ i : Fin (q * 4 + 1), x i ^ 2 +
          (l : ℚ) * (∑ i : Fin (q * 4 + 1), x i) ^ 2 := by
    intro x
    have hMx : ∀ i, (M' *ᵥ x) i = (M *ᵥ (x ∘ e.symm)) (e i) := fun i ↦ by
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
        (e.sum_comp fun j ↦ M (e i) j * (x ∘ e.symm) j)
      simp [M']
    simp_rw [hMx]
    have hsum1 : ∑ i : Fin (q * 4 + 1), (M *ᵥ (x ∘ e.symm)) (e i) ^ 2 =
        ∑ r : Fin v, (M *ᵥ (x ∘ e.symm)) r ^ 2 :=
      e.sum_comp fun r ↦ (M *ᵥ (x ∘ e.symm)) r ^ 2
    have hsum2 : ∑ r : Fin v, (x ∘ e.symm) r ^ 2 = ∑ i : Fin (q * 4 + 1), x i ^ 2 := by
      simpa [Function.comp] using (e.symm.sum_comp fun i ↦ x i ^ 2)
    have hsum3 : ∑ r : Fin v, (x ∘ e.symm) r = ∑ i : Fin (q * 4 + 1), x i := by
      simpa [Function.comp] using (e.symm.sum_comp fun i ↦ x i)
    rw [hsum1, hquad (x ∘ e.symm), hsum2, hsum3]
  -- Step 2: Apply the 4-block Euler transformation on the first `4q` coordinates, fixing the last.
  let castLin : (Fin (q * 4 + 1) → ℚ) →ₗ[ℚ] (Fin (q * 4) → ℚ) :=
    { toFun := fun y i ↦ y i.castSucc
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let φ : (Fin (q * 4 + 1) → ℚ) →ₗ[ℚ] (Fin (q * 4 + 1) → ℚ) :=
    { toFun := fun y ↦ Fin.snoc (fourBlockLin a₀ a₁ a₂ a₃ n q (castLin y)) (y (Fin.last (q * 4)))
      map_add' := fun u v ↦ by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
          simp [Fin.snoc_last, Fin.snoc_castSucc, map_add]
      map_smul' := fun c u ↦ by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
          simp [Fin.snoc_last, Fin.snoc_castSucc, map_smul] }
  let L : Fin (q * 4) → (Fin (q * 4 + 1) → ℚ) →ₗ[ℚ] ℚ := fun i ↦
    (LinearMap.proj i.castSucc).comp ((Matrix.mulVecLin M').comp φ)
  obtain ⟨y, hy_last, hy_sq⟩ := brc_linear_elimination (q * 4) L
  -- Step 3: Cancel all eliminated coordinates and clear denominators.
  have hsum_phi : (n : ℚ) * ∑ i : Fin (q * 4 + 1), (φ y i) ^ 2 =
      (∑ i : Fin (q * 4), y i.castSucc ^ 2) + (n : ℚ) * y (Fin.last (q * 4)) ^ 2 := by
    rw [Fin.sum_univ_castSucc]
    have hcast : ∑ i : Fin (q * 4), (φ y i.castSucc) ^ 2 =
        ∑ i : Fin (q * 4), (fourBlockLin a₀ a₁ a₂ a₃ n q (castLin y) i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by simp [φ, Fin.snoc_castSucc]
    have hlast : φ y (Fin.last (q * 4)) = y (Fin.last (q * 4)) := by simp [φ, Fin.snoc_last]
    rw [hcast, hlast, mul_add, fourBlockLin_sum_sq hn_ne ha_sq q (castLin y)]
    rfl
  have hsum_M : ∑ i : Fin (q * 4 + 1), (M' *ᵥ φ y) i ^ 2 =
      (∑ i : Fin (q * 4), y i.castSucc ^ 2) + (M' *ᵥ φ y) (Fin.last (q * 4)) ^ 2 := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ hy_sq i
  have hrel := hquad' (φ y)
  rw [hsum_M, hsum_phi, hy_last, one_pow, mul_one] at hrel
  have hred : ((M' *ᵥ φ y) (Fin.last (q * 4))) ^ 2 =
      (n : ℚ) * (1 : ℚ) ^ 2 + ((1 : ℤ) : ℚ) * (l : ℚ) * (∑ i : Fin (q * 4 + 1), φ y i) ^ 2 := by
    push_cast
    linarith
  simpa using clear_den_diophantine (Or.inl one_ne_zero) hred

private lemma brc_odd_mod_four_eq_three {n l v q : ℕ} (hn_pos : 0 < n)
    (hv_eq : v + 1 = (q + 1) * 4) {a₀ a₁ a₂ a₃ : ℚ}
    (ha_sq : a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 = (n : ℚ))
    (M : Matrix (Fin v) (Fin v) ℚ)
    (hquad : ∀ x : Fin v → ℚ,
      ∑ i : Fin v, (M *ᵥ x) i ^ 2 =
        (n : ℚ) * ∑ i : Fin v, x i ^ 2 + (l : ℚ) * (∑ i : Fin v, x i) ^ 2) :
    ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      z ^ 2 = (n : ℤ) * x ^ 2 + (-1 : ℤ) * (l : ℤ) * y ^ 2 := by
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  -- Step 1: Pad to `v + 1 = 4(q + 1)` coordinates and apply the 4-block Euler transformation.
  let e : Fin (v + 1) ≃ Fin ((q + 1) * 4) := finCongr hv_eq
  let ψ : (Fin (v + 1) → ℚ) →ₗ[ℚ] (Fin (v + 1) → ℚ) :=
    { toFun := fun y ↦ (fourBlockLin a₀ a₁ a₂ a₃ n (q + 1) (y ∘ e.symm)) ∘ e
      map_add' := fun u v ↦ by
        ext i
        change fourBlockLin a₀ a₁ a₂ a₃ n (q + 1) ((u ∘ e.symm) + (v ∘ e.symm)) (e i) = _
        rw [map_add, Pi.add_apply]; rfl
      map_smul' := fun c u ↦ by
        ext i
        change fourBlockLin a₀ a₁ a₂ a₃ n (q + 1) (c • (u ∘ e.symm)) (e i) = c * _
        rw [map_smul, Pi.smul_apply, smul_eq_mul]; rfl }
  have hsum_psi : ∀ y : Fin (v + 1) → ℚ,
      (n : ℚ) * ∑ i : Fin (v + 1), (ψ y i) ^ 2 = ∑ i : Fin (v + 1), y i ^ 2 := fun y ↦ by
    have hlhs : ∑ i : Fin (v + 1), (ψ y i) ^ 2 =
        ∑ idx : Fin ((q + 1) * 4), (fourBlockLin a₀ a₁ a₂ a₃ n (q + 1) (y ∘ e.symm) idx) ^ 2 :=
      Equiv.sum_comp e fun idx ↦ (fourBlockLin a₀ a₁ a₂ a₃ n (q + 1) (y ∘ e.symm) idx) ^ 2
    have hrhs : ∑ idx : Fin ((q + 1) * 4), ((y ∘ e.symm) idx) ^ 2 =
        ∑ i : Fin (v + 1), y i ^ 2 := by
      simpa [Function.comp] using (Equiv.sum_comp e.symm fun i ↦ y i ^ 2)
    rw [hlhs, fourBlockLin_sum_sq hn_ne ha_sq (q + 1) (y ∘ e.symm), hrhs]
  -- Step 2: Eliminate all `v` forms `(M *ᵥ x) i = ± y i` with `y (Fin.last v) = 1`.
  let truncLin : (Fin (v + 1) → ℚ) →ₗ[ℚ] (Fin v → ℚ) :=
    { toFun := fun x i ↦ x i.castSucc
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let L : Fin v → (Fin (v + 1) → ℚ) →ₗ[ℚ] ℚ := fun i ↦
    (LinearMap.proj i).comp ((Matrix.mulVecLin M).comp (truncLin.comp ψ))
  obtain ⟨y, hy_last, hy_sq⟩ := brc_linear_elimination v L
  let x : Fin v → ℚ := truncLin (ψ y)
  let xExtra : ℚ := ψ y (Fin.last v)
  -- Step 3: Cancel the `v` squared terms, leaving `1^2 = n * xExtra^2 - l * (∑ x)^2`.
  have hsum_L : ∑ i : Fin v, (M *ᵥ x) i ^ 2 = ∑ i : Fin v, y i.castSucc ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ hy_sq i
  have hsum_x : (n : ℚ) * ∑ i : Fin v, x i ^ 2 + (n : ℚ) * xExtra ^ 2 =
      (∑ i : Fin v, y i.castSucc ^ 2) + y (Fin.last v) ^ 2 := by
    have hs := hsum_psi y
    rw [Fin.sum_univ_castSucc, mul_add] at hs
    rw [Fin.sum_univ_castSucc] at hs
    simpa [x, xExtra, truncLin] using hs
  have hrel := hquad x
  rw [hsum_L] at hrel
  have hred : (1 : ℚ) ^ 2 =
      (n : ℚ) * xExtra ^ 2 + ((-1 : ℤ) : ℚ) * (l : ℚ) * (∑ i : Fin v, x i) ^ 2 := by
    have hy1 : y (Fin.last v) ^ 2 = 1 := by rw [hy_last, one_pow]
    push_cast
    linarith
  exact clear_den_diophantine (Or.inr (Or.inr one_ne_zero)) hred

private lemma brc_odd_helper {v k l : ℕ} (D : BIBD V v k l)
    (hSym : D.IsSymmetric) (hv : 2 ≤ v) (hkv : k < v) (hodd : Odd v) :
    ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      z ^ 2 = ((k - l : ℕ) : ℤ) * x ^ 2 + (-1 : ℤ) ^ ((v - 1) / 2) * (l : ℤ) * y ^ 2 := by
  -- Step 1: Write `n = k - l > 0` as a sum of four squares in `ℚ`.
  let n : ℕ := k - l
  have hl_lt_k := symmetric_lt_blockSize D hSym hv hkv
  have hn_pos : 0 < n := Nat.sub_pos_of_lt hl_lt_k
  obtain ⟨a₀N, a₁N, a₂N, a₃N, ha_nat⟩ := Nat.sum_four_squares n
  let a₀ : ℚ := a₀N
  let a₁ : ℚ := a₁N
  let a₂ : ℚ := a₂N
  let a₃ : ℚ := a₃N
  have ha_sq : a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 = (n : ℚ) := by
    have hq := congrArg (Nat.cast (R := ℚ)) ha_nat
    simpa [a₀, a₁, a₂, a₃] using hq
  -- Step 2: Obtain the rational incidence quadratic form `∑ (Mx)^2 = n ∑ x^2 + l (∑ x)^2`.
  obtain ⟨M, hquad⟩ := brc_incidence_quadForm D hSym hv hkv
  -- Step 3: Dispatch according to `v ≡ 1 (mod 4)` versus `v ≡ 3 (mod 4)`.
  rcases Nat.even_or_odd ((v - 1) / 2) with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hv_eq : v = q * 4 + 1 := by obtain ⟨t, ht⟩ := hodd; omega
    have hpow : (-1 : ℤ) ^ ((v - 1) / 2) = 1 := by rw [hq, ← two_mul]; simp
    rw [hpow, one_mul]
    exact brc_odd_mod_four_eq_one hn_pos hv_eq ha_sq M hquad
  · have hv_eq : v + 1 = (q + 1) * 4 := by obtain ⟨t, ht⟩ := hodd; omega
    have hpow : (-1 : ℤ) ^ ((v - 1) / 2) = -1 := by rw [hq]; simp [pow_add]
    rw [hpow]
    exact brc_odd_mod_four_eq_three hn_pos hv_eq ha_sq M hquad

/-- **Bruck–Ryser–Chowla theorem**: for any symmetric `(v, k, l)`-BIBD `D` with `2 ≤ v` and
`k < v`:
1. If `v` is even, then `k - l` is a square (`IsSquare (k - l)`).
2. If `v` is odd, there exist integers `(x, y, z) ≠ (0, 0, 0)` satisfying
   `z ^ 2 = (k - l) * x ^ 2 + (-1) ^ ((v - 1) / 2) * l * y ^ 2`. -/
theorem bruckRyserChowla_even_and_odd_diophantine {v k l : ℕ} (D : BIBD V v k l)
    (hSym : D.IsSymmetric) (hv : 2 ≤ v) (hkv : k < v) :
    (Even v → IsSquare (k - l)) ∧
      (Odd v → ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        z ^ 2 = ((k - l : ℕ) : ℤ) * x ^ 2 + (-1 : ℤ) ^ ((v - 1) / 2) * (l : ℤ) * y ^ 2) := by
  refine ⟨fun heven ↦ ?_, fun hodd ↦ brc_odd_helper D hSym hv hkv hodd⟩
  have := D.configurationIsBlockDesign
  have hcard := symmetric_natCard_eq D hSym
  have hevenV : Even (Nat.card V) := by rwa [Nat.card_eq_fintype_card, D.card_ground]
  have hkV : k < Nat.card V := by rwa [Nat.card_eq_fintype_card, D.card_ground]
  exact Configuration.IsBlockDesign.isSquare_sub_of_even_card
    (P := V) (L := D.blocks) (k := k) (m := l) hcard hevenV hkV D.pos

/-- Concrete even-`v` Bruck–Ryser–Chowla obstruction: no symmetric `(22, 7, 2)`-BIBD exists. -/
theorem not_exists_symmetricBIBD_22_7_2 :
    ¬ ∃ (D : BIBD V 22 7 2), D.IsSymmetric := by
  rintro ⟨D, hSym⟩
  obtain ⟨s, hs⟩ := (bruckRyserChowla_even_and_odd_diophantine D hSym (by decide) (by decide)).1
    ⟨11, rfl⟩
  rcases lt_or_ge s 3 with hs3 | hs3
  · interval_cases s <;> simp at hs
  · nlinarith

private lemma mod_three_sq_add_sq_zero {a b : ℤ} (h : (a ^ 2 + b ^ 2) % 3 = 0) :
    a % 3 = 0 ∧ b % 3 = 0 := by
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  have hmod : ((a % 3) ^ 2 + (b % 3) ^ 2) % 3 = 0 := by
    have hme : a ^ 2 + b ^ 2 ≡ (a % 3) ^ 2 + (b % 3) ^ 2 [ZMOD 3] :=
      (Int.mod_modEq a 3).symm.pow 2 |>.add ((Int.mod_modEq b 3).symm.pow 2)
    rw [Int.ModEq, h] at hme
    exact hme.symm
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    simp only [ha, hb] at hmod <;> omega

private lemma diophantine_six_sub_no_nontrivial :
    ∀ x y z : ℤ, z ^ 2 = 6 * x ^ 2 - y ^ 2 → x = 0 ∧ y = 0 ∧ z = 0 := by
  suffices h : ∀ n : ℕ, ∀ x y z : ℤ,
      x.natAbs + y.natAbs + z.natAbs ≤ n → z ^ 2 = 6 * x ^ 2 - y ^ 2 → x = 0 ∧ y = 0 ∧ z = 0 from
    fun x y z hz ↦ h (x.natAbs + y.natAbs + z.natAbs) x y z le_rfl hz
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y z hlen heq
    -- Step 1: Deduce `3 ∣ z` and `3 ∣ y` from `z^2 + y^2 ≡ 0 (mod 3)`, then `3 ∣ x`.
    have hsum : (z ^ 2 + y ^ 2) % 3 = 0 := by
      have hzy : z ^ 2 + y ^ 2 = 3 * (2 * x ^ 2) := by linarith
      rw [hzy]
      omega
    obtain ⟨hz3, hy3⟩ := mod_three_sq_add_sq_zero hsum
    obtain ⟨z', rfl⟩ := Int.dvd_of_emod_eq_zero hz3
    obtain ⟨y', rfl⟩ := Int.dvd_of_emod_eq_zero hy3
    have hx_div : 3 ∣ x := by
      have hx2_nat : 3 ∣ 2 * x.natAbs ^ 2 := by
        have hnat : (2 * x.natAbs ^ 2 : ℕ) = 3 * (z'.natAbs ^ 2 + y'.natAbs ^ 2) := by
          apply Int.ofNat.inj
          have heqZ : 2 * x ^ 2 = 3 * (z' ^ 2 + y' ^ 2) := by linarith
          simpa [Int.natCast_natAbs, sq_abs] using heqZ
        exact ⟨z'.natAbs ^ 2 + y'.natAbs ^ 2, hnat⟩
      have hcop : Nat.Coprime 3 2 := by decide
      have hx_nat : 3 ∣ x.natAbs :=
        Nat.prime_three.dvd_of_dvd_pow (hcop.dvd_of_dvd_mul_left hx2_nat)
      exact Int.natCast_dvd.mpr hx_nat
    -- Step 2: Apply strong induction on `|x'| + |y'| + |z'| < n`.
    obtain ⟨x', rfl⟩ := hx_div
    have heq' : z' ^ 2 = 6 * x' ^ 2 - y' ^ 2 := by linarith
    by_cases hzero : x' = 0 ∧ y' = 0 ∧ z' = 0
    · rcases hzero with ⟨rfl, rfl, rfl⟩; simp
    · have hpos : 0 < x'.natAbs + y'.natAbs + z'.natAbs := by omega
      have hlt : x'.natAbs + y'.natAbs + z'.natAbs < n := by
        have hmul : (3 * x').natAbs + (3 * y').natAbs + (3 * z').natAbs =
            3 * (x'.natAbs + y'.natAbs + z'.natAbs) := by
          simp only [Int.natAbs_mul]; norm_num; ring
        omega
      obtain ⟨hx', hy', hz'⟩ := ih (x'.natAbs + y'.natAbs + z'.natAbs) hlt x' y' z' le_rfl heq'
      exact False.elim (hzero ⟨hx', hy', hz'⟩)

/-- Concrete odd-`v` Bruck–Ryser–Chowla obstruction: no symmetric `(43, 7, 1)`-BIBD exists. -/
theorem not_exists_symmetricBIBD_43_7_1 :
    ¬ ∃ (D : BIBD V 43 7 1), D.IsSymmetric := by
  rintro ⟨D, hSym⟩
  obtain ⟨x, y, z, hne, heq⟩ :=
    (bruckRyserChowla_even_and_odd_diophantine D hSym (by decide) (by decide)).2 ⟨21, rfl⟩
  have heq' : z ^ 2 = 6 * x ^ 2 - y ^ 2 := by
    have hpow : (-1 : ℤ) ^ ((43 - 1) / 2) = -1 := by decide
    rw [hpow] at heq
    norm_num at heq
    linarith
  obtain ⟨rfl, rfl, rfl⟩ := diophantine_six_sub_no_nontrivial x y z heq'
  simp at hne

end SymmetricAndBRC

/-! ### 5. Hadamard Determinant Inequality and Hadamard–BIBD Equivalence -/

section HadamardDeterminantAndEquiv

/-- **Hadamard's determinant inequality (squared form)**: if every entry of an `n × n` real matrix
`M` satisfies `|M i j| ≤ 1`, then `M.det ^ 2 ≤ (n : ℝ) ^ n`. -/
theorem hadamard_det_bound_sq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j : Fin n, |M i j| ≤ 1) : M.det ^ 2 ≤ (n : ℝ) ^ n := by
  have hnorm : ∀ i : Fin n, ‖WithLp.toLp 2 (M i)‖ ^ 2 ≤ (n : ℝ) := fun i ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j : Fin n, ‖(WithLp.toLp 2 (M i)).ofLp j‖ ^ 2
        = ∑ j : Fin n, |M i j| ^ 2 := by simp [Real.norm_eq_abs]
      _ ≤ ∑ _j : Fin n, (1 : ℝ) := by
          gcongr with j
          have h : |M i j| ≤ |(1 : ℝ)| := by simpa using hM i j
          simpa using sq_le_sq.mpr h
      _ = (n : ℝ) := by simp
  have hgram := Matrix.re_det_gram_le_pow (𝕜 := ℝ) (v := fun i ↦ WithLp.toLp 2 (M i))
    (D := (n : ℝ)) hnorm
  simpa [RCLike.re_to_real, Matrix.det_gram_toLp_eq_det_sq] using hgram

/-- **Hadamard's determinant inequality**: if every entry of an `n × n` real matrix `M` satisfies
`|M i j| ≤ 1`, then `|M.det| ≤ (n : ℝ) ^ ((n : ℝ) / 2)`. -/
theorem hadamard_det_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j : Fin n, |M i j| ≤ 1) : |M.det| ≤ (n : ℝ) ^ ((n : ℝ) / 2) := by
  have hsq : M.det ^ 2 ≤ (n : ℝ) ^ n := hadamard_det_bound_sq M hM
  have hsqrt : |M.det| ≤ Real.sqrt ((n : ℝ) ^ n) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  have hrpow : Real.sqrt ((n : ℝ) ^ n) = (n : ℝ) ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), mul_one_div]
  exact hrpow ▸ hsqrt

/-- **Equality in Hadamard's determinant inequality**: for an integer Hadamard matrix `H` of
order `n`, `H.det ^ 2 = (n : ℤ) ^ n` and `|(H.det : ℝ)| = (n : ℝ) ^ ((n : ℝ) / 2)`. -/
theorem hadamard_det_eq {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (hH : H.IsHadamard) :
    H.det ^ 2 = (n : ℤ) ^ n ∧ |(H.det : ℝ)| = (n : ℝ) ^ ((n : ℝ) / 2) := by
  have hsqZ : H.det ^ 2 = (n : ℤ) ^ n := by
    simpa [sq, star_trivial, Fintype.card_fin] using hH.det_mul_star_det
  refine ⟨hsqZ, ?_⟩
  have hsqR : ((H.det : ℝ)) ^ 2 = (n : ℝ) ^ n := by exact_mod_cast hsqZ
  rw [← Real.sqrt_sq_eq_abs (H.det : ℝ), hsqR, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg n), mul_one_div]

/-- The symmetric `(4m - 1, 2m - 1, m - 1)`-`BIBD` induced by a normalized `4m × 4m` Hadamard
matrix (`2 ≤ m`). -/
@[expose] def hadamardSymmetricBIBD {m : ℕ} (hm : 2 ≤ m)
    (H : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ) (hH : H.IsNormalizedHadamard) :
    BIBD (Fin (4 * m - 1)) (4 * m - 1) (2 * m - 1) (m - 1) where
  blocks := H.hadamardDesignFinset
  isTDesign := (hH.isSymmetricBIBD_hadamardDesignFinset hm).isBIBD

/-- Definitional unfolding of `hadamardSymmetricBIBD`. -/
lemma hadamardSymmetricBIBD_def {m : ℕ} (hm : 2 ≤ m)
    (H : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ) (hH : H.IsNormalizedHadamard) :
    hadamardSymmetricBIBD hm H hH =
      ⟨H.hadamardDesignFinset, (hH.isSymmetricBIBD_hadamardDesignFinset hm).isBIBD⟩ := rfl

/-- The block family of `hadamardSymmetricBIBD hm H hH` is `H.hadamardDesignFinset`. -/
@[simp, grind =]
lemma hadamardSymmetricBIBD_blocks {m : ℕ} (hm : 2 ≤ m)
    (H : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ) (hH : H.IsNormalizedHadamard) :
    (hadamardSymmetricBIBD hm H hH).blocks = H.hadamardDesignFinset := rfl

/-- `hadamardSymmetricBIBD hm H hH` is a symmetric BIBD. -/
theorem hadamardSymmetricBIBD_isSymmetric {m : ℕ} (hm : 2 ≤ m)
    (H : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ) (hH : H.IsNormalizedHadamard) :
    (hadamardSymmetricBIBD hm H hH).IsSymmetric :=
  (hH.isSymmetricBIBD_hadamardDesignFinset hm).card_blocks

/-- **Normalized Hadamard matrices vs. symmetric Hadamard `2`-designs**: for `2 ≤ m`, a
normalized `4m × 4m` integer Hadamard matrix exists iff a symmetric
`(4m - 1, 2m - 1, m - 1)`-BIBD exists on `Fin (4 * m - 1)`. -/
theorem hadamardMatrix_equiv_symmetricTwoDesign {m : ℕ} (hm : 2 ≤ m) :
    (∃ H : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ, H.IsNormalizedHadamard) ↔
      Nonempty (Σ' D : BIBD (Fin (4 * m - 1)) (4 * m - 1) (2 * m - 1) (m - 1), D.IsSymmetric) := by
  constructor
  · rintro ⟨H, hH⟩
    exact ⟨⟨hadamardSymmetricBIBD hm H hH, hadamardSymmetricBIBD_isSymmetric hm H hH⟩⟩
  · rintro ⟨⟨D, hSym⟩⟩
    obtain ⟨H, hH, _⟩ := Matrix.exists_isNormalizedHadamard_of_isSymmetricBIBD
      (D.isSymmetric_iff_isSymmetricBIBD.mp hSym)
    exact ⟨H, hH⟩

/-- Unnormalized Hadamard-matrix version of `hadamardMatrix_equiv_symmetricTwoDesign`. -/
theorem isHadamard_equiv_symmetricTwoDesign {m : ℕ} (hm : 2 ≤ m) :
    (∃ H : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ, H.IsHadamard) ↔
      Nonempty (Σ' D : BIBD (Fin (4 * m - 1)) (4 * m - 1) (2 * m - 1) (m - 1), D.IsSymmetric) := by
  rw [Matrix.exists_isHadamard_iff_exists_isNormalizedHadamard (by omega)]
  exact hadamardMatrix_equiv_symmetricTwoDesign hm

end HadamardDeterminantAndEquiv

/-! ### 6. Explicit Constructions, Non-Vacuity, and Sharpness Witnesses -/

section ConcreteWitnesses

/-- The Sylvester Hadamard matrix of order `2 ^ d` for `d : ℕ`. -/
@[expose] def sylvesterHadamard (d : ℕ) : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℤ :=
  Matrix.hadamardPowTwo d

/-- Definitional unfolding of `sylvesterHadamard`. -/
lemma sylvesterHadamard_def (d : ℕ) : sylvesterHadamard d = Matrix.hadamardPowTwo d := rfl

/-- Every `sylvesterHadamard d` is an integer Hadamard matrix of order `2 ^ d`. -/
theorem isHadamard_sylvesterHadamard (d : ℕ) : (sylvesterHadamard d).IsHadamard :=
  Matrix.isHadamard_hadamardPowTwo d

/-- Every `sylvesterHadamard d` is a normalized Hadamard matrix of order `2 ^ d`. -/
theorem isNormalizedHadamard_sylvesterHadamard (d : ℕ) :
    (sylvesterHadamard d).IsNormalizedHadamard := by
  induction d with
  | zero =>
    refine ⟨Matrix.isHadamard_hadamardOne, fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_⟩ <;>
      simp [sylvesterHadamard, Matrix.hadamardOne_apply]
  | succ d ih =>
    have hpow := Matrix.hadamardPowTwo_succ d
    have hsym := ih.sylvesterDouble
    refine ⟨(isHadamard_sylvesterHadamard (d + 1)), fun i j hi ↦ ?_, fun i j hj ↦ ?_⟩
    · rw [sylvesterHadamard_def, hpow, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact hsym.row_zero _ (by simp [hi])
    · rw [sylvesterHadamard_def, hpow, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact hsym.col_zero _ (by simp [hj])

/-- The symmetric `(7, 3, 1)`-BIBD (Fano plane) on `Fin 7` induced by `Matrix.hadamardEight`. -/
@[expose] def fanoDesign : BIBD (Fin 7) 7 3 1 :=
  hadamardSymmetricBIBD (m := 2) (by decide) Matrix.hadamardEight
    Matrix.isNormalizedHadamard_hadamardEight

/-- Definitional unfolding of `fanoDesign`. -/
lemma fanoDesign_def :
    fanoDesign = hadamardSymmetricBIBD (m := 2) (by decide) Matrix.hadamardEight
      Matrix.isNormalizedHadamard_hadamardEight := rfl

/-- `fanoDesign` is a symmetric `(7, 3, 1)`-BIBD. -/
theorem fanoDesign_isSymmetric : fanoDesign.IsSymmetric :=
  hadamardSymmetricBIBD_isSymmetric (m := 2) (by decide) Matrix.hadamardEight
    Matrix.isNormalizedHadamard_hadamardEight

/-- Strict Fisher inequality witness: the complete `2`-subset design `S(2, 2, 4)` on `Fin 4`
has `4` points and `6` blocks (`4 < 6`). -/
@[expose] def steinerS224 : BIBD (Fin 4) 4 2 1 where
  blocks := (Finset.univ : Finset (Fin 4)).powersetCard 2
  isTDesign := by
    simpa using Finset.isBIBD_powersetCard_univ (V := Fin 4) (k := 2) (by decide) (by decide)

/-- Strict inequality witness in Fisher's inequality on `steinerS224`. -/
theorem steinerS224_strict_fisher :
    steinerS224.blockCount = 6 ∧ 4 < steinerS224.blockCount ∧ ¬ steinerS224.IsSymmetric := by
  have hc : steinerS224.blockCount = 6 := by
    rw [TDesign.blockCount_eq_card]
    change #((Finset.univ : Finset (Fin 4)).powersetCard 2) = 6
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  refine ⟨hc, by omega, ?_⟩
  intro hSym
  rw [TDesign.isSymmetric_iff, ← TDesign.blockCount_eq_card, hc] at hSym
  omega

/-- Negative non-design witness: the empty block family on `Fin 4` cannot be a `(4, 2, 1)`-BIBD. -/
theorem not_exists_empty_bibd_fin_four :
    ∀ D : BIBD (Fin 4) 4 2 1, D.blocks ≠ ∅ := by
  intro D h0
  exact Finset.not_isBIBD_empty (h0 ▸ D.isTDesign)

end ConcreteWitnesses

end PaperLib.Combinatorics.BlockDesign
