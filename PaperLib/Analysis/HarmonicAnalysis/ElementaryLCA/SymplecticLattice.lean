/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.ElementaryLCA.PhaseSpace
public import TauCeti.LinearAlgebra.Matrix.BilinearForm

import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_9.GroupStructure
import Mathlib.Topology.Algebra.Group.Compact
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Symplectic Dual Subgroups, Lattices, and Lifted Coordinates

This module develops symplectic orthogonality $L^\perp$ in `PhaseSpace p q c`, closed discrete
subgroups and isotropic symplectic lattices, split CSS subgroups and their annihilator duals, and
the block symplectic matrix
$J = \mathrm{diag}(J_{\mathrm{osc}}, J_{\mathrm{rot}}, J_{\mathrm{fin}})$
relating lifted Euclidean/integer coordinates to the phase two-cocycle $\beta$ and bicharacter
$\rho$.

## Main declarations

- `ElementaryLCA.symplecticDual`, `ElementaryLCA.IsIsotropic`, `ElementaryLCA.IsSelfDual`:
  symplectic orthogonal subgroup $L^\perp$, isotropy $L \leq L^\perp$, and self-duality.
- `ElementaryLCA.isClosed_symplecticDual`, `ElementaryLCA.symplecticDual_antitone`,
  `ElementaryLCA.symplecticDual_symplecticDual_of_isClosed`: closedness, antitonicity, and
  biduality $(L^\perp)^\perp = L$ for closed subgroups via quotient character separation.
- `ElementaryLCA.dualAnnihilatorConfig`, `ElementaryLCA.annihilatorDualConfig`,
  `ElementaryLCA.symplecticDual_prod`, `ElementaryLCA.isIsotropic_prod_dualAnnihilator_iff`:
  split CSS annihilators and $(A \times B)^\perp = B^\perp \times A^\perp$.
- `ElementaryLCA.IsClosedDiscreteSubgroup`, `ElementaryLCA.IsSymplecticLattice`: closed discrete
  subgroups and cocompact isotropic lattices in `PhaseSpace p q c`.
- `Matrix.elemSymplecticJ`, `Matrix.elemSymplecticJPos`,
  `Matrix.elemSymplecticJPos_sub_transpose`, `Matrix.isAlt_toBilin'_elemSymplecticJ`: block
  symplectic form for oscillator, rotor, and finite-dimensional qudit diagonal blocks.
- `ElementaryLCA.LiftedCoords`, `ElementaryLCA.liftToReal`, `ElementaryLCA.liftProj`,
  `ElementaryLCA.phaseCocycle_liftProj`, `ElementaryLCA.symplecticBicharacter_liftProj`:
  lifted coordinates and exponential matrix formulas for $\beta \circ \pi$ and $\rho \circ \pi$.
-/

public section

noncomputable section

open Complex MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace Matrix Real

namespace ElementaryLCA

/-! ### Symplectic dual subgroups and Pontryagin biduality -/

section SymplecticDual

/-- Symplectic orthogonal (dual) subgroup
$L^\perp = \{z \in G : \forall w \in L,\ \rho(w, z) = 1\}$. -/
def symplecticDual {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (L : AddSubgroup (PhaseSpace p q c)) : AddSubgroup (PhaseSpace p q c) where
  carrier := {z | ∀ w ∈ L, symplecticBicharacter w z = 1}
  zero_mem' w _ := symplecticBicharacter_zero_right w
  add_mem' {z₁ z₂} hz₁ hz₂ w hw := by
    rw [symplecticBicharacter_add_right, hz₁ w hw, hz₂ w hw, mul_one]
  neg_mem' {z} hz w hw := by
    rw [symplecticBicharacter_neg_right, hz w hw, inv_one]

/-- Definitional unfolding of `ElementaryLCA.symplecticDual`. -/
theorem symplecticDual_def {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (L : AddSubgroup (PhaseSpace p q c)) :
    (symplecticDual L : Set (PhaseSpace p q c)) =
      {z | ∀ w ∈ L, symplecticBicharacter w z = 1} := by rfl

@[simp]
theorem mem_symplecticDual_iff {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    {L : AddSubgroup (PhaseSpace p q c)} {z : PhaseSpace p q c} :
    z ∈ symplecticDual L ↔ ∀ w ∈ L, symplecticBicharacter w z = 1 := Iff.rfl

theorem mem_symplecticDual_comm {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    {L : AddSubgroup (PhaseSpace p q c)} {z : PhaseSpace p q c} :
    z ∈ symplecticDual L ↔ ∀ w ∈ L, symplecticBicharacter z w = 1 := by
  simp only [mem_symplecticDual_iff]
  constructor
  · intro h w hw; rw [symplecticBicharacter_swap, h w hw, inv_one]
  · intro h w hw; rw [symplecticBicharacter_swap, h w hw, inv_one]

theorem isClosed_symplecticDual {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (L : AddSubgroup (PhaseSpace p q c)) :
    IsClosed (symplecticDual L : Set (PhaseSpace p q c)) := by
  have heq : (symplecticDual L : Set (PhaseSpace p q c)) =
      ⋂ w : L, (fun z ↦ symplecticBicharacter w.1 z) ⁻¹' {1} := by
    ext z; simp
  rw [heq]
  refine isClosed_iInter fun w ↦ IsClosed.preimage ?_ isClosed_singleton
  have hp : Continuous (fun z : PhaseSpace p q c ↦ (w.1, z)) :=
    continuous_const.prodMk continuous_id
  have hs := continuous_symplecticBicharacter (p := p) (q := q) (c := c)
  simpa only [Function.comp_def] using hs.comp hp

theorem symplecticDual_antitone {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)] :
    Antitone (symplecticDual (p := p) (q := q) (c := c)) :=
  fun _ _ h _ hz w hw ↦ hz w (h hw)

theorem le_symplecticDual_symplecticDual {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (L : AddSubgroup (PhaseSpace p q c)) :
    L ≤ symplecticDual (symplecticDual L) :=
  fun z hz _ hw ↦ (mem_symplecticDual_comm.mp hw) z hz

theorem symplecticDual_symplecticDual_of_isClosed {p q k : ℕ} {c : Fin k → ℕ}
    [∀ i, NeZero (c i)] {L : AddSubgroup (PhaseSpace p q c)}
    (hL : IsClosed (L : Set (PhaseSpace p q c))) :
    symplecticDual (symplecticDual L) = L := by
  apply le_antisymm _ (le_symplecticDual_symplecticDual L)
  intro z hz
  by_contra hzL
  have hL' : IsClosed (L.toSubgroup : Set (Multiplicative (PhaseSpace p q c))) := by
    change IsClosed (Multiplicative.toAdd ⁻¹' (L : Set (PhaseSpace p q c)))
    exact hL.preimage continuous_toAdd
  let Q := Multiplicative (PhaseSpace p q c) ⧸ L.toSubgroup
  have : IsTopologicalGroup Q := QuotientGroup.instIsTopologicalGroup L.toSubgroup
  have : LocallyCompactSpace Q := QuotientGroup.instLocallyCompactSpace L.toSubgroup
  have : T1Space Q := QuotientGroup.t1Space_iff.mpr hL'
  have : T2Space Q := IsTopologicalGroup.t2Space_iff_one_closed.mpr isClosed_singleton
  have hq_ne : ((Multiplicative.ofAdd z : Multiplicative (PhaseSpace p q c)) : Q) ≠ 1 :=
    (QuotientGroup.eq_one_iff (N := L.toSubgroup) (Multiplicative.ofAdd z)).not.mpr hzL
  obtain ⟨χ, hχ⟩ := SchwartzBruhat.exists_pontryaginDual_apply_ne_one_of_ne_one hq_ne
  let qhom : Multiplicative (PhaseSpace p q c) →ₜ* Q :=
    ⟨QuotientGroup.mk' L.toSubgroup, QuotientGroup.continuous_mk⟩
  let ψ : PontryaginDual (Multiplicative (PhaseSpace p q c)) := χ.comp qhom
  let w : PhaseSpace p q c := ((kappaEquiv p q c).symm ψ).toAdd
  have hw_dual : w ∈ symplecticDual L := by
    rw [mem_symplecticDual_comm]
    intro l hl
    have hl' : Multiplicative.ofAdd l ∈ L.toSubgroup := hl
    have hκ : kappaEquiv p q c ((kappaEquiv p q c).symm ψ) = ψ :=
      ContinuousMulEquiv.apply_symm_apply _ _
    have hval : symplecticBicharacter w l = ψ (Multiplicative.ofAdd l) := by
      nth_rewrite 1 [← hκ]
      simp only [w, kappaEquiv_apply, kappaChar_apply]
    rw [hval]
    change χ (QuotientGroup.mk' L.toSubgroup (Multiplicative.ofAdd l)) = 1
    rw [QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff (N := L.toSubgroup) (Multiplicative.ofAdd l)).mpr hl', map_one]
  have hwz := hz w hw_dual
  have hκ : kappaEquiv p q c ((kappaEquiv p q c).symm ψ) = ψ :=
    ContinuousMulEquiv.apply_symm_apply _ _
  have hvalz : symplecticBicharacter w z = ψ (Multiplicative.ofAdd z) := by
    nth_rewrite 1 [← hκ]
    simp only [w, kappaEquiv_apply, kappaChar_apply]
  rw [hvalz] at hwz
  exact hχ hwz

/-- Isotropy of an additive subgroup $L \leq G$: $L \leq L^\perp$. -/
def IsIsotropic {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (L : AddSubgroup (PhaseSpace p q c)) : Prop :=
  L ≤ symplecticDual L

/-- Definitional unfolding of `ElementaryLCA.IsIsotropic`. -/
theorem isIsotropic_def {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (L : AddSubgroup (PhaseSpace p q c)) :
    IsIsotropic L = (L ≤ symplecticDual L) := by rfl

@[simp]
theorem isIsotropic_iff {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    {L : AddSubgroup (PhaseSpace p q c)} :
    IsIsotropic L ↔ ∀ u ∈ L, ∀ v ∈ L, symplecticBicharacter u v = 1 :=
  ⟨fun h _ hu v hv ↦ mem_symplecticDual_comm.mp (h hu) v hv,
   fun h u hu v hv ↦ h v hv u hu⟩

/-- Self-duality of an additive subgroup $L \leq G$: $L^\perp = L$. -/
def IsSelfDual {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (L : AddSubgroup (PhaseSpace p q c)) : Prop :=
  symplecticDual L = L

/-- Definitional unfolding of `ElementaryLCA.IsSelfDual`. -/
theorem isSelfDual_def {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (L : AddSubgroup (PhaseSpace p q c)) :
    IsSelfDual L = (symplecticDual L = L) := by rfl

@[simp]
theorem isSelfDual_iff {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    {L : AddSubgroup (PhaseSpace p q c)} :
    IsSelfDual L ↔ symplecticDual L = L :=
  Iff.rfl

end SymplecticDual

/-! ### Split CSS annihilators and lattices -/

section CSSAndLattices

/-- Annihilator subgroup $A^\perp \leq \widehat{M}_{\mathrm{mod}}$ of $A \leq M$. -/
def dualAnnihilatorConfig {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (A : AddSubgroup (ConfigGroup p q c)) : AddSubgroup (DualConfigGroup p q c) where
  carrier := {s | ∀ m ∈ A, configPairing m s = 1}
  zero_mem' m _ := configPairing_zero_right m
  add_mem' {s₁ s₂} hs₁ hs₂ m hm := by
    rw [configPairing_add_right, hs₁ m hm, hs₂ m hm, mul_one]
  neg_mem' {s} hs m hm := by
    rw [configPairing_neg_right, hs m hm, inv_one]

/-- Definitional unfolding of `ElementaryLCA.dualAnnihilatorConfig`. -/
theorem dualAnnihilatorConfig_def {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (A : AddSubgroup (ConfigGroup p q c)) :
    (dualAnnihilatorConfig A : Set (DualConfigGroup p q c)) =
      {s | ∀ m ∈ A, configPairing m s = 1} := by rfl

@[simp]
theorem mem_dualAnnihilatorConfig_iff {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    {A : AddSubgroup (ConfigGroup p q c)} {s : DualConfigGroup p q c} :
    s ∈ dualAnnihilatorConfig A ↔ ∀ m ∈ A, configPairing m s = 1 := Iff.rfl

/-- Pre-annihilator subgroup $B^\perp \leq M$ of $B \leq \widehat{M}_{\mathrm{mod}}$. -/
def annihilatorDualConfig {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (B : AddSubgroup (DualConfigGroup p q c)) : AddSubgroup (ConfigGroup p q c) where
  carrier := {m | ∀ s ∈ B, configPairing m s = 1}
  zero_mem' s _ := configPairing_zero_left s
  add_mem' {m₁ m₂} hm₁ hm₂ s hs := by
    rw [configPairing_add_left, hm₁ s hs, hm₂ s hs, mul_one]
  neg_mem' {m} hm s hs := by
    rw [configPairing_neg_left, hm s hs, inv_one]

/-- Definitional unfolding of `ElementaryLCA.annihilatorDualConfig`. -/
theorem annihilatorDualConfig_def {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (B : AddSubgroup (DualConfigGroup p q c)) :
    (annihilatorDualConfig B : Set (ConfigGroup p q c)) =
      {m | ∀ s ∈ B, configPairing m s = 1} := by rfl

@[simp]
theorem mem_annihilatorDualConfig_iff {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    {B : AddSubgroup (DualConfigGroup p q c)} {m : ConfigGroup p q c} :
    m ∈ annihilatorDualConfig B ↔ ∀ s ∈ B, configPairing m s = 1 := Iff.rfl

theorem symplecticDual_prod {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (A : AddSubgroup (ConfigGroup p q c)) (B : AddSubgroup (DualConfigGroup p q c)) :
    symplecticDual (A.prod B) =
      (annihilatorDualConfig B).prod (dualAnnihilatorConfig A) := by
  ext ⟨m, s⟩
  simp only [mem_symplecticDual_iff, AddSubgroup.mem_prod, mem_annihilatorDualConfig_iff,
    mem_dualAnnihilatorConfig_iff]
  constructor
  · intro h
    refine ⟨fun t ht ↦ ?_, fun a ha ↦ ?_⟩
    · have h0 := h (0, t) ⟨A.zero_mem, ht⟩
      simpa [symplecticBicharacter_def, phaseCocycle_def] using h0
    · have h0 := h (a, 0) ⟨ha, B.zero_mem⟩
      simpa [symplecticBicharacter_def, phaseCocycle_def] using h0
  · rintro ⟨hm, hs⟩ ⟨a, b⟩ ⟨ha, hb⟩
    rw [symplecticBicharacter_def, phaseCocycle_def, phaseCocycle_def,
      hs a ha, hm b hb, inv_one, mul_one]

theorem isIsotropic_prod_dualAnnihilator_iff {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (A : AddSubgroup (ConfigGroup p q c)) (B : AddSubgroup (DualConfigGroup p q c)) :
    IsIsotropic (A.prod B) ↔ B ≤ dualAnnihilatorConfig A := by
  rw [isIsotropic_def, symplecticDual_prod]
  constructor
  · intro h b hb
    exact (@h (0, b) ⟨A.zero_mem, hb⟩).2
  · intro h ⟨a, b⟩ ⟨ha, hb⟩
    refine ⟨fun t ht ↦ ?_, h hb⟩
    exact h ht a ha

/-- Closed discrete subgroup predicate in `PhaseSpace p q c`. -/
def IsClosedDiscreteSubgroup {p q k : ℕ} {c : Fin k → ℕ}
    (Γ : AddSubgroup (PhaseSpace p q c)) : Prop :=
  IsClosed (Γ : Set (PhaseSpace p q c)) ∧ DiscreteTopology Γ

/-- Definitional unfolding of `ElementaryLCA.IsClosedDiscreteSubgroup`. -/
theorem isClosedDiscreteSubgroup_def {p q k : ℕ} {c : Fin k → ℕ}
    (Γ : AddSubgroup (PhaseSpace p q c)) :
    IsClosedDiscreteSubgroup Γ =
      (IsClosed (Γ : Set (PhaseSpace p q c)) ∧ DiscreteTopology Γ) := by rfl

/-- Isotropic symplectic lattice predicate: closed, discrete, cocompact, and isotropic. -/
def IsSymplecticLattice {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (D : AddSubgroup (PhaseSpace p q c)) : Prop :=
  IsClosedDiscreteSubgroup D ∧ CompactSpace (PhaseSpace p q c ⧸ D) ∧ IsIsotropic D

/-- Definitional unfolding of `ElementaryLCA.IsSymplecticLattice`. -/
theorem isSymplecticLattice_def {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (D : AddSubgroup (PhaseSpace p q c)) :
    IsSymplecticLattice D =
      (IsClosedDiscreteSubgroup D ∧ CompactSpace (PhaseSpace p q c ⧸ D) ∧ IsIsotropic D) := by rfl

end CSSAndLattices

/-! ### Lifted coordinates and block symplectic form matrix -/

end ElementaryLCA

namespace Matrix

/-- Full block symplectic matrix
$J = \mathrm{diag}(J_{\mathrm{osc}}, J_{\mathrm{rot}}, J_{\mathrm{fin}})$ on
$\mathbb{R}^{2p} \times \mathbb{R}^{2q} \times \mathbb{R}^{2k}$ with finite diagonal entries
$c_i^{-1}$. -/
noncomputable def elemSymplecticJ (p q : ℕ) {k : ℕ} (c : Fin k → ℕ) :
    Matrix ((Fin (2 * p) ⊕ Fin q ⊕ Fin q) ⊕ (Fin k ⊕ Fin k))
      ((Fin (2 * p) ⊕ Fin q ⊕ Fin q) ⊕ (Fin k ⊕ Fin k)) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks
      (Matrix.of fun i j : Fin (2 * p) ↦
        if i.1 + p = j.1 then (1 : ℝ) else if j.1 + p = i.1 then -1 else 0)
      0 0 (Matrix.fromBlocks 0 (1 : Matrix (Fin q) (Fin q) ℝ) (-1) 0))
    0 0
    (Matrix.fromBlocks 0 (Matrix.diagonal fun i : Fin k ↦ (c i : ℝ)⁻¹)
      (-(Matrix.diagonal fun i : Fin k ↦ (c i : ℝ)⁻¹)) 0)

/-- Definitional unfolding of `Matrix.elemSymplecticJ`. -/
theorem elemSymplecticJ_def (p q : ℕ) {k : ℕ} (c : Fin k → ℕ) :
    elemSymplecticJ p q c =
      Matrix.fromBlocks
        (Matrix.fromBlocks
          (Matrix.of fun i j : Fin (2 * p) ↦
            if i.1 + p = j.1 then (1 : ℝ) else if j.1 + p = i.1 then -1 else 0)
          0 0 (Matrix.fromBlocks 0 (1 : Matrix (Fin q) (Fin q) ℝ) (-1) 0))
        0 0
        (Matrix.fromBlocks 0 (Matrix.diagonal fun i : Fin k ↦ (c i : ℝ)⁻¹)
          (-(Matrix.diagonal fun i : Fin k ↦ (c i : ℝ)⁻¹)) 0) := by rfl

/-- Positive upper-half matrix $J'$ obtained by keeping only the upper-right entries of
`Matrix.elemSymplecticJ`. -/
noncomputable def elemSymplecticJPos (p q : ℕ) {k : ℕ} (c : Fin k → ℕ) :
    Matrix ((Fin (2 * p) ⊕ Fin q ⊕ Fin q) ⊕ (Fin k ⊕ Fin k))
      ((Fin (2 * p) ⊕ Fin q ⊕ Fin q) ⊕ (Fin k ⊕ Fin k)) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks
      (Matrix.of fun i j : Fin (2 * p) ↦ if i.1 + p = j.1 then (1 : ℝ) else 0)
      0 0 (Matrix.fromBlocks 0 (1 : Matrix (Fin q) (Fin q) ℝ) 0 0))
    0 0
    (Matrix.fromBlocks 0 (Matrix.diagonal fun i : Fin k ↦ (c i : ℝ)⁻¹) 0 0)

/-- Definitional unfolding of `Matrix.elemSymplecticJPos`. -/
theorem elemSymplecticJPos_def (p q : ℕ) {k : ℕ} (c : Fin k → ℕ) :
    elemSymplecticJPos p q c =
      Matrix.fromBlocks
        (Matrix.fromBlocks
          (Matrix.of fun i j : Fin (2 * p) ↦ if i.1 + p = j.1 then (1 : ℝ) else 0)
          0 0 (Matrix.fromBlocks 0 (1 : Matrix (Fin q) (Fin q) ℝ) 0 0))
        0 0
        (Matrix.fromBlocks 0 (Matrix.diagonal fun i : Fin k ↦ (c i : ℝ)⁻¹) 0 0) := by rfl

/-- Skew-symmetrization identity $J' - (J')^{\mathrm{T}} = J$. -/
theorem elemSymplecticJPos_sub_transpose (p q : ℕ) {k : ℕ} (c : Fin k → ℕ) :
    elemSymplecticJPos p q c - (elemSymplecticJPos p q c)ᵀ = elemSymplecticJ p q c := by
  rw [elemSymplecticJPos_def, elemSymplecticJ_def, sub_eq_add_neg, fromBlocks_transpose,
    fromBlocks_neg, fromBlocks_add]
  congr 1
  · rw [fromBlocks_transpose, fromBlocks_neg, fromBlocks_add]
    congr 1
    · ext i j
      have hi := i.isLt
      simp only [Matrix.add_apply, Matrix.neg_apply, of_apply, transpose_apply]
      split_ifs <;> first | omega | simp
    · simp
    · simp
    · rw [fromBlocks_transpose, fromBlocks_neg, fromBlocks_add]; simp
  · simp
  · simp
  · rw [fromBlocks_transpose, fromBlocks_neg, fromBlocks_add]
    simp [diagonal_transpose]

/-- Alternating property of the bilinear form induced by `Matrix.elemSymplecticJ p q c`. -/
theorem isAlt_toBilin'_elemSymplecticJ (p q : ℕ) {k : ℕ} (c : Fin k → ℕ) :
    (elemSymplecticJ p q c).toBilin'.IsAlt := by
  rw [← elemSymplecticJPos_sub_transpose p q c, Matrix.isAlt_toBilin'_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [transpose_sub, transpose_transpose, neg_sub]
  · simp

end Matrix

namespace ElementaryLCA

section LiftedCoordinates

/-- Lifted coordinate space $\mathbb{R}^{2p} \times (\mathbb{Z}^q \times \mathbb{R}^q) \times
(\mathbb{Z}^k \times \mathbb{Z}^k)$ covering `PhaseSpace p q c`. -/
abbrev LiftedCoords (p q k : ℕ) : Type :=
  (Fin (2 * p) → ℝ) × ((Fin q → ℤ) × (Fin q → ℝ)) × ((Fin k → ℤ) × (Fin k → ℤ))

/-- Embedding of `LiftedCoords p q k` into real coordinates indexed by
`(Fin (2 * p) ⊕ Fin q ⊕ Fin q) ⊕ (Fin k ⊕ Fin k)`. -/
def liftToReal {p q k : ℕ} (v : LiftedCoords p q k) :
    (Fin (2 * p) ⊕ Fin q ⊕ Fin q) ⊕ (Fin k ⊕ Fin k) → ℝ
  | Sum.inl (Sum.inl i) => v.1 i
  | Sum.inl (Sum.inr (Sum.inl j)) => (v.2.1.1 j : ℝ)
  | Sum.inl (Sum.inr (Sum.inr j)) => v.2.1.2 j
  | Sum.inr (Sum.inl l) => (v.2.2.1 l : ℝ)
  | Sum.inr (Sum.inr l) => (v.2.2.2 l : ℝ)

/-- Definitional unfolding of `ElementaryLCA.liftToReal`. -/
theorem liftToReal_def {p q k : ℕ} (v : LiftedCoords p q k) :
    liftToReal v = fun idx ↦ match idx with
      | Sum.inl (Sum.inl i) => v.1 i
      | Sum.inl (Sum.inr (Sum.inl j)) => (v.2.1.1 j : ℝ)
      | Sum.inl (Sum.inr (Sum.inr j)) => v.2.1.2 j
      | Sum.inr (Sum.inl l) => (v.2.2.1 l : ℝ)
      | Sum.inr (Sum.inr l) => (v.2.2.2 l : ℝ) := by
  funext idx; rcases idx with (i | (j | j)) | (l | l) <;> rfl

/-- Canonical covering projection $\pi : \mathrm{LiftedCoords} \to^+ G$. -/
def liftProj {p q k : ℕ} {c : Fin k → ℕ} : LiftedCoords p q k →+ PhaseSpace p q c where
  toFun v :=
    (mkConfig ((EuclideanSpace.equiv (Fin p) ℝ).symm fun i ↦ v.1 ⟨i.1, by omega⟩)
      v.2.1.1 ⟨fun l ↦ (v.2.2.1 l : ZMod (c l))⟩,
     mkDualConfig ((EuclideanSpace.equiv (Fin p) ℝ).symm fun i ↦ v.1 ⟨p + i.1, by omega⟩)
      (fun j ↦ (v.2.1.2 j : UnitAddCircle)) ⟨fun l ↦ (v.2.2.2 l : ZMod (c l))⟩)
  map_zero' := by ext <;> simp
  map_add' v₁ v₂ := by
    ext <;> simp [mkConfig_def, mkDualConfig_def, Prod.fst_add, Prod.snd_add, Pi.add_apply]

/-- Definitional unfolding of `ElementaryLCA.liftProj`. -/
theorem liftProj_def {p q k : ℕ} {c : Fin k → ℕ} (v : LiftedCoords p q k) :
    liftProj (c := c) v =
      (mkConfig ((EuclideanSpace.equiv (Fin p) ℝ).symm fun i ↦ v.1 ⟨i.1, by omega⟩)
        v.2.1.1 ⟨fun l ↦ (v.2.2.1 l : ZMod (c l))⟩,
       mkDualConfig ((EuclideanSpace.equiv (Fin p) ℝ).symm fun i ↦ v.1 ⟨p + i.1, by omega⟩)
        (fun j ↦ (v.2.1.2 j : UnitAddCircle)) ⟨fun l ↦ (v.2.2.2 l : ZMod (c l))⟩) := by rfl

private lemma dotProduct_fromBlocks_diag_mulVec {α β R : Type*} [Fintype α] [Fintype β]
    [NonUnitalNonAssocSemiring R] (A : Matrix α α R) (B : Matrix β β R) (x y : α ⊕ β → R) :
    dotProduct x (Matrix.fromBlocks A 0 0 B *ᵥ y) =
      dotProduct (fun a ↦ x (Sum.inl a)) (A *ᵥ fun a ↦ y (Sum.inl a)) +
        dotProduct (fun b ↦ x (Sum.inr b)) (B *ᵥ fun b ↦ y (Sum.inr b)) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]

private lemma dotProduct_fromBlocks_upper_mulVec {α β R : Type*} [Fintype α] [Fintype β]
    [NonUnitalNonAssocSemiring R] (D : Matrix α β R) (x y : α ⊕ β → R) :
    dotProduct x (Matrix.fromBlocks (0 : Matrix α α R) D 0 0 *ᵥ y) =
      dotProduct (fun a ↦ x (Sum.inl a)) (D *ᵥ fun b ↦ y (Sum.inr b)) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add, mul_zero]

private lemma oscPos_mulVec_apply (p : ℕ) (y : Fin (2 * p) → ℝ) (i : Fin (2 * p)) :
    ((Matrix.of fun a b : Fin (2 * p) ↦ if a.1 + p = b.1 then (1 : ℝ) else 0) *ᵥ y) i =
      if h : i.1 + p < 2 * p then y ⟨i.1 + p, h⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i.1 + p, h⟩]
    · simp
    · intro j _ hj
      have hne : i.1 + p ≠ j.1 := fun heq ↦ hj (Fin.ext heq.symm)
      simp [hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : i.1 + p ≠ j.1 := by omega
    simp [hne]

private lemma dotProduct_oscPos_mulVec (p : ℕ) (x y : Fin (2 * p) → ℝ) :
    dotProduct x
      ((Matrix.of fun i j : Fin (2 * p) ↦ if i.1 + p = j.1 then (1 : ℝ) else 0) *ᵥ y) =
      ∑ i : Fin p, x ⟨i.1, by omega⟩ * y ⟨p + i.1, by omega⟩ := by
  simp_rw [dotProduct, oscPos_mulVec_apply]
  rw [Fintype.sum_equiv (finCongr (Nat.two_mul p)) _
    (fun idx : Fin (p + p) ↦
      let i : Fin (2 * p) := Fin.cast (Nat.two_mul p).symm idx
      x i * if h : i.1 + p < 2 * p then y ⟨i.1 + p, h⟩ else 0)
    (fun i ↦ by simp)]
  rw [Fin.sum_univ_add]
  have hright : (∑ i : Fin p,
      let j : Fin (2 * p) := Fin.cast (Nat.two_mul p).symm (Fin.natAdd p i)
      x j * if h : j.1 + p < 2 * p then y ⟨j.1 + p, h⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hn : ¬((Fin.cast (Nat.two_mul p).symm (Fin.natAdd p i)).1 + p < 2 * p) := by
      simp only [Fin.val_cast, Fin.val_natAdd]; omega
    dsimp only
    split_ifs
    exact mul_zero _
  rw [hright, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hl : (Fin.cast (Nat.two_mul p).symm (Fin.castAdd p i)).1 + p < 2 * p := by
    simp only [Fin.val_cast, Fin.val_castAdd]; omega
  dsimp only
  split_ifs
  exact congr_arg₂ (· * ·) (congrArg x (Fin.ext (by simp)))
    (congrArg y (Fin.ext (by simp [Nat.add_comm])))

private lemma dotProduct_elemSymplecticJPos_mulVec {p q k : ℕ} (c : Fin k → ℕ)
    (v w : LiftedCoords p q k) :
    dotProduct (liftToReal v) (Matrix.elemSymplecticJPos p q c *ᵥ liftToReal w) =
      (∑ i : Fin p, v.1 ⟨i.1, by omega⟩ * w.1 ⟨p + i.1, by omega⟩) +
        (∑ j : Fin q, (v.2.1.1 j : ℝ) * w.2.1.2 j) +
        ∑ l : Fin k, (v.2.2.1 l : ℝ) * (w.2.2.2 l : ℝ) / (c l : ℝ) := by
  rw [Matrix.elemSymplecticJPos_def, dotProduct_fromBlocks_diag_mulVec,
    dotProduct_fromBlocks_diag_mulVec,
    dotProduct_fromBlocks_upper_mulVec, dotProduct_fromBlocks_upper_mulVec]
  have h1 : dotProduct (fun i ↦ liftToReal v (Sum.inl (Sum.inl i)))
      ((Matrix.of fun i j : Fin (2 * p) ↦ if i.1 + p = j.1 then (1 : ℝ) else 0) *ᵥ
        fun i ↦ liftToReal w (Sum.inl (Sum.inl i))) =
      ∑ i : Fin p, v.1 ⟨i.1, by omega⟩ * w.1 ⟨p + i.1, by omega⟩ :=
    dotProduct_oscPos_mulVec p _ _
  have h2 : dotProduct (fun j ↦ liftToReal v (Sum.inl (Sum.inr (Sum.inl j))))
      ((1 : Matrix (Fin q) (Fin q) ℝ) *ᵥ
        fun j ↦ liftToReal w (Sum.inl (Sum.inr (Sum.inr j)))) =
      ∑ j : Fin q, (v.2.1.1 j : ℝ) * w.2.1.2 j := by
    simp [dotProduct, Matrix.one_mulVec, liftToReal]
  have h3 : dotProduct (fun l ↦ liftToReal v (Sum.inr (Sum.inl l)))
      ((Matrix.diagonal fun l : Fin k ↦ (c l : ℝ)⁻¹) *ᵥ
        fun l ↦ liftToReal w (Sum.inr (Sum.inr l))) =
      ∑ l : Fin k, (v.2.2.1 l : ℝ) * (w.2.2.2 l : ℝ) / (c l : ℝ) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, liftToReal, div_eq_mul_inv]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [h1, h2, h3]

private lemma circle_exp_mul_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, Circle.exp (2 * Real.pi * f i)) = Circle.exp (2 * Real.pi * ∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Circle.exp_zero]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, mul_add, Circle.exp_add]

theorem phaseCocycle_liftProj {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (v w : LiftedCoords p q k) :
    phaseCocycle (liftProj (c := c) v) (liftProj (c := c) w) =
      Circle.exp (2 * Real.pi *
        dotProduct (liftToReal v) (Matrix.elemSymplecticJPos p q c *ᵥ liftToReal w)) := by
  rw [dotProduct_elemSymplecticJPos_mulVec, phaseCocycle_def, configPairing_def, liftProj_def,
    liftProj_def]
  simp only [mkConfig_fst, mkConfig_snd_snd_fst, mkConfig_snd_snd_snd, mkDualConfig_fst,
    mkDualConfig_snd_fst, mkDualConfig_snd_snd_snd]
  have hosc : ⟪(EuclideanSpace.equiv (Fin p) ℝ).symm fun i ↦ v.1 ⟨i.1, by omega⟩,
      (EuclideanSpace.equiv (Fin p) ℝ).symm fun i ↦ w.1 ⟨p + i.1, by omega⟩⟫_ℝ =
      ∑ i : Fin p, v.1 ⟨i.1, by omega⟩ * w.1 ⟨p + i.1, by omega⟩ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  have hrot :
      (∏ j : Fin q, AddCircle.toCircle (w.2.1.2 j : UnitAddCircle) ^ v.2.1.1 j) =
        Circle.exp (2 * Real.pi * ∑ j : Fin q, (v.2.1.1 j : ℝ) * w.2.1.2 j) := by
    have hterm (j : Fin q) :
        AddCircle.toCircle (w.2.1.2 j : UnitAddCircle) ^ v.2.1.1 j =
          Circle.exp (2 * Real.pi * ((v.2.1.1 j : ℝ) * w.2.1.2 j)) := by
      rw [← AddCircle.toCircle_zsmul]
      have hz : v.2.1.1 j • (w.2.1.2 j : UnitAddCircle) =
          (((v.2.1.1 j : ℝ) * w.2.1.2 j : ℝ) : UnitAddCircle) := by
        rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
      rw [hz, AddCircle.toCircle_apply_mk, div_one]
    simp_rw [hterm]
    exact circle_exp_mul_sum Finset.univ _
  have hfin :
      finiteCyclicChar c ⟨fun l ↦ (w.2.2.2 l : ZMod (c l))⟩
          ⟨fun l ↦ (v.2.2.1 l : ZMod (c l))⟩ =
        Circle.exp (2 * Real.pi *
          ∑ l : Fin k, (v.2.2.1 l : ℝ) * (w.2.2.2 l : ℝ) / (c l : ℝ)) := by
    rw [finiteCyclicChar_def]
    have hterm (l : Fin k) :
        AddChar.zmod (c l) (w.2.2.2 l : ZMod (c l)) (v.2.2.1 l : ZMod (c l)) =
          Circle.exp (2 * Real.pi * ((v.2.2.1 l : ℝ) * (w.2.2.2 l : ℝ) / (c l : ℝ))) := by
      rw [AddChar.zmod_intCast]
      congr 2
      ring
    simp_rw [hterm]
    exact circle_exp_mul_sum Finset.univ _
  rw [hosc, hrot, hfin]
  simp_rw [mul_add, Circle.exp_add]

theorem symplecticBicharacter_liftProj {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (v w : LiftedCoords p q k) :
    symplecticBicharacter (liftProj (c := c) v) (liftProj (c := c) w) =
      Circle.exp (2 * Real.pi *
        dotProduct (liftToReal v) (Matrix.elemSymplecticJ p q c *ᵥ liftToReal w)) := by
  rw [symplecticBicharacter_def, phaseCocycle_liftProj, phaseCocycle_liftProj,
    ← Circle.exp_neg, ← Circle.exp_add]
  congr 1
  rw [← Matrix.elemSymplecticJPos_sub_transpose, Matrix.sub_mulVec, dotProduct_sub,
    mul_sub, sub_eq_add_neg]
  congr 2
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, Matrix.mulVec_transpose]

end LiftedCoordinates

end ElementaryLCA
