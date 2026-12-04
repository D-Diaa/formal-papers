module

public import PaperLib.Analysis.CStarAlgebra.QuasiLocalSpinAlgebra.ChoiState
public import PaperLib.Analysis.CStarAlgebra.QuasiLocalSpinAlgebra.QuantumCellularAutomaton
public import PaperLib.InformationTheory.QuantumEntropy.Bipartite

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Index Theory for One-Dimensional QCAs and ALPUs

This module defines the canonical 1D spin-chain index-theory structures and invariants on
`QuasiLocalSiteAlgebra d` (`d : ℤ → ℕ+`), all under standard Lean axioms:

* **Half-chain subalgebras**: `CStarAlgebra.halfChainLeftAlg`, `CStarAlgebra.halfChainRightAlg`,
  `CStarAlgebra.halfChainStrictRightAlg`, and their von Neumann counterparts
  `CStarAlgebra.halfChainLeftVN`, `CStarAlgebra.halfChainRightVN`,
  `CStarAlgebra.halfChainStrictRightVN`.
* **GNVW staggered regions, support algebras, and index**: `CStarAlgebra.gnvwBRegion`,
  `CStarAlgebra.gnvwCRegion`, `CStarAlgebra.gnvwBSubalgebra`, `CStarAlgebra.gnvwCSubalgebra`,
  `CStarAlgebra.gnvwLeftAlgebra`, `CStarAlgebra.gnvwRightAlgebra`, `CStarAlgebra.gnvwNNIndex`,
  `CStarAlgebra.blockAut`, and `CStarAlgebra.gnvwIndex`.
* **Structural classes of QCAs**: `CStarAlgebra.IsBlockPartitionedUnitary`,
  `CStarAlgebra.IsCircuitQCA`, `CStarAlgebra.tensorShiftAut`, and `CStarAlgebra.IsShiftQCA`.
* **Choi entropic index and ALPU index**: `CStarAlgebra.finsetDensityMatrix`,
  `CStarAlgebra.bipartiteMutualInfo`, `CStarAlgebra.approxEntropicIndex`,
  `CStarAlgebra.IsApproximatingQCASequence`, `CStarAlgebra.HasALPUIndex`, `CStarAlgebra.alpuIndex`,
  `CStarAlgebra.IsStronglyContinuousAutPath`, and `CStarAlgebra.IsALPUBlendable`.
-/

public section
noncomputable section

open Filter Topology
open scoped BigOperators ComplexOrder

namespace CStarAlgebra

/-! ### 1. Half-Chain Subalgebras and Von Neumann Algebras -/

section HalfChains

/-- Left half-infinite lattice region `{m : ℤ | m ≤ n}`. -/
abbrev halfChainLeft (n : ℤ) : Set ℤ :=
  Set.Iic n

/-- Right half-infinite lattice region `{m : ℤ | m ≥ n}`. -/
abbrev halfChainRight (n : ℤ) : Set ℤ :=
  Set.Ici n

/-- Strict right half-infinite lattice region `{m : ℤ | m > n}`. -/
abbrev halfChainStrictRight (n : ℤ) : Set ℤ :=
  Set.Ioi n

/-- Left half-chain $C^*$-subalgebra `localSubalgebra d (Set.Iic n)`. -/
abbrev halfChainLeftAlg (d : ℤ → ℕ+) (n : ℤ) :
    StarSubalgebra ℂ (QuasiLocalSiteAlgebra d) :=
  localSubalgebra d (halfChainLeft n)

/-- Right half-chain $C^*$-subalgebra `localSubalgebra d (Set.Ici n)`. -/
abbrev halfChainRightAlg (d : ℤ → ℕ+) (n : ℤ) :
    StarSubalgebra ℂ (QuasiLocalSiteAlgebra d) :=
  localSubalgebra d (halfChainRight n)

/-- Strict right half-chain $C^*$-subalgebra `localSubalgebra d (Set.Ioi n)`. -/
abbrev halfChainStrictRightAlg (d : ℤ → ℕ+) (n : ℤ) :
    StarSubalgebra ℂ (QuasiLocalSiteAlgebra d) :=
  localSubalgebra d (halfChainStrictRight n)

/-- Left half-chain GNS von Neumann subalgebra `localVN d (Set.Iic n)`. -/
abbrev halfChainLeftVN (d : ℤ → ℕ+) (n : ℤ) :
    VonNeumannAlgebra (QuasiLocalGNS d) :=
  localVN d (halfChainLeft n)

/-- Right half-chain GNS von Neumann subalgebra `localVN d (Set.Ici n)`. -/
abbrev halfChainRightVN (d : ℤ → ℕ+) (n : ℤ) :
    VonNeumannAlgebra (QuasiLocalGNS d) :=
  localVN d (halfChainRight n)

/-- Strict right half-chain GNS von Neumann subalgebra `localVN d (Set.Ioi n)`. -/
abbrev halfChainStrictRightVN (d : ℤ → ℕ+) (n : ℤ) :
    VonNeumannAlgebra (QuasiLocalGNS d) :=
  localVN d (halfChainStrictRight n)

/-- Complement of `halfChainLeft n` is `halfChainStrictRight n`. -/
theorem halfChainLeft_compl (n : ℤ) :
    (halfChainLeft n)ᶜ = halfChainStrictRight n :=
  Set.compl_Iic

/-- Complement of `halfChainStrictRight n` is `halfChainLeft n`. -/
theorem halfChainStrictRight_compl (n : ℤ) :
    (halfChainStrictRight n)ᶜ = halfChainLeft n :=
  Set.compl_Ioi

end HalfChains

/-! ### 2. GNVW Staggered Algebras, Blocking, Circuits, Shifts, and Index -/

section GNVW

/-- Two-site pair `{2 * n, 2 * n + 1}` forming the support of `B_n`. -/
abbrev gnvwBRegion (n : ℤ) : Finset ℤ :=
  {2 * n, 2 * n + 1}

/-- Staggered two-site pair `{2 * n - 1, 2 * n}` forming the support of `C_n`. -/
abbrev gnvwCRegion (n : ℤ) : Finset ℤ :=
  {2 * n - 1, 2 * n}

/-- Local subalgebra `B_n := A_{2n, 2n+1}`. -/
abbrev gnvwBSubalgebra (d : ℤ → ℕ+) (n : ℤ) :
    StarSubalgebra ℂ (QuasiLocalSiteAlgebra d) :=
  localSubalgebra d (gnvwBRegion n : Set ℤ)

/-- Staggered local subalgebra `C_n := A_{2n-1, 2n}`. -/
abbrev gnvwCSubalgebra (d : ℤ → ℕ+) (n : ℤ) :
    StarSubalgebra ℂ (QuasiLocalSiteAlgebra d) :=
  localSubalgebra d (gnvwCRegion n : Set ℤ)

/-- Left-moving GNVW support algebra `L_n := α(B_n) ∩ C_n`. -/
@[expose] def gnvwLeftAlgebra (d : ℤ → ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) (n : ℤ) :
    StarSubalgebra ℂ (QuasiLocalSiteAlgebra d) :=
  (gnvwBSubalgebra d n).map α.toStarAlgHom ⊓ gnvwCSubalgebra d n

/-- Definitional unfolding of `CStarAlgebra.gnvwLeftAlgebra`. -/
theorem gnvwLeftAlgebra_def (d : ℤ → ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) (n : ℤ) :
    gnvwLeftAlgebra d α n =
      (gnvwBSubalgebra d n).map α.toStarAlgHom ⊓ gnvwCSubalgebra d n := rfl

/-- Membership characterization for `CStarAlgebra.gnvwLeftAlgebra`. -/
@[simp]
theorem mem_gnvwLeftAlgebra_iff {d : ℤ → ℕ+}
    {α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d} {n : ℤ}
    {x : QuasiLocalSiteAlgebra d} :
    x ∈ gnvwLeftAlgebra d α n ↔
      x ∈ (gnvwBSubalgebra d n).map α.toStarAlgHom ∧ x ∈ gnvwCSubalgebra d n :=
  Iff.rfl

/-- Right-moving GNVW support algebra `R_n := α(B_n) ∩ C_{n+1}`. -/
@[expose] def gnvwRightAlgebra (d : ℤ → ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) (n : ℤ) :
    StarSubalgebra ℂ (QuasiLocalSiteAlgebra d) :=
  (gnvwBSubalgebra d n).map α.toStarAlgHom ⊓ gnvwCSubalgebra d (n + 1)

/-- Definitional unfolding of `CStarAlgebra.gnvwRightAlgebra`. -/
theorem gnvwRightAlgebra_def (d : ℤ → ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) (n : ℤ) :
    gnvwRightAlgebra d α n =
      (gnvwBSubalgebra d n).map α.toStarAlgHom ⊓ gnvwCSubalgebra d (n + 1) := rfl

/-- Membership characterization for `CStarAlgebra.gnvwRightAlgebra`. -/
@[simp]
theorem mem_gnvwRightAlgebra_iff {d : ℤ → ℕ+}
    {α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d} {n : ℤ}
    {x : QuasiLocalSiteAlgebra d} :
    x ∈ gnvwRightAlgebra d α n ↔
      x ∈ (gnvwBSubalgebra d n).map α.toStarAlgHom ∧ x ∈ gnvwCSubalgebra d (n + 1) :=
  Iff.rfl

/-- Nearest-neighbor GNVW index evaluated at site pair `n`:
`ind_n(α) = (1 / 2) * (log (dim_ℂ L_n) - log (dim_ℂ A_{2n}))`. -/
@[expose] def gnvwNNIndex (d : ℤ → ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) (n : ℤ) : ℝ :=
  (1 / 2 : ℝ) *
    (Real.log (Module.finrank ℂ (gnvwLeftAlgebra d α n)) -
      Real.log (Module.finrank ℂ (localSubalgebra d ({2 * n} : Set ℤ))))

/-- Definitional unfolding of `CStarAlgebra.gnvwNNIndex`. -/
theorem gnvwNNIndex_def (d : ℤ → ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) (n : ℤ) :
    gnvwNNIndex d α n =
      (1 / 2 : ℝ) *
        (Real.log (Module.finrank ℂ (gnvwLeftAlgebra d α n)) -
          Real.log (Module.finrank ℂ (localSubalgebra d ({2 * n} : Set ℤ)))) := rfl

/-- Coarse-grained automorphism obtained by conjugating `α` by `blockSpinEquiv d b`. -/
@[expose] def blockAut (d : ℤ → ℕ+) (b : ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) :
    QuasiLocalSiteAlgebra (spinBlockDim d b) ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra (spinBlockDim d b) :=
  (blockSpinEquiv d b).trans (α.trans (blockSpinEquiv d b).symm)

/-- Definitional unfolding of `CStarAlgebra.blockAut`. -/
theorem blockAut_def (d : ℤ → ℕ+) (b : ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) :
    blockAut d b α = (blockSpinEquiv d b).trans (α.trans (blockSpinEquiv d b).symm) := rfl

/-- Pointwise evaluation of `CStarAlgebra.blockAut`. -/
@[simp]
theorem blockAut_apply (d : ℤ → ℕ+) (b : ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d)
    (x : QuasiLocalSiteAlgebra (spinBlockDim d b)) :
    blockAut d b α x = (blockSpinEquiv d b).symm (α (blockSpinEquiv d b x)) := rfl

/-- General GNVW index of a 1D automorphism `α`: if `α` is a QCA, evaluates `gnvwNNIndex` at
`n = 0` on the minimal positive integer blocking `b ≥ 1` making `α` a QCA of radius `≤ b`;
otherwise `0`. -/
def gnvwIndex (d : ℤ → ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) : ℝ := by
  classical
  exact if h : ∃ b : ℕ, 1 ≤ b ∧ IsQCA d α (b : ℝ) then
    let b : ℕ := @Nat.find _ (Classical.decPred _) h
    have hb : 1 ≤ b := (@Nat.find_spec _ (Classical.decPred _) h).1
    gnvwNNIndex (spinBlockDim d ⟨b, hb⟩) (blockAut d ⟨b, hb⟩ α) 0
  else 0

/-- Definitional unfolding of `CStarAlgebra.gnvwIndex` when `α` is a QCA. -/
theorem gnvwIndex_eq_of_exists (d : ℤ → ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d)
    (h : ∃ b : ℕ, 1 ≤ b ∧ IsQCA d α (b : ℝ)) :
    gnvwIndex d α =
      gnvwNNIndex
        (spinBlockDim d ⟨@Nat.find _ (Classical.decPred _) h,
          (@Nat.find_spec _ (Classical.decPred _) h).1⟩)
        (blockAut d ⟨@Nat.find _ (Classical.decPred _) h,
          (@Nat.find_spec _ (Classical.decPred _) h).1⟩ α) 0 := by
  classical
  dsimp only [gnvwIndex]
  rw [dite_eq_left h]

/-- Unfolding of `CStarAlgebra.gnvwIndex` outside QCAs (returns `0`). -/
theorem gnvwIndex_eq_zero_of_not_qca {d : ℤ → ℕ+}
    {α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d}
    (h : ¬ ∃ b : ℕ, 1 ≤ b ∧ IsQCA d α (b : ℝ)) :
    gnvwIndex d α = 0 := by
  classical
  dsimp only [gnvwIndex]
  convert dite_eq_right h

/-- An automorphism `α` of `QuasiLocalSiteAlgebra d` is a block-partitioned unitary with
block-diameter bound `B` if it acts by conjugation by a family of unitaries `u j` supported on
pairwise disjoint finite sets `J j` of diameter at most `B`. -/
@[expose] def IsBlockPartitionedUnitary (d : ℤ → ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) (B : ℕ) : Prop :=
  ∃ (ι : Type) (J : ι → Finset ℤ) (u : ι → unitary (QuasiLocalSiteAlgebra d)),
    Pairwise (fun j₁ j₂ ↦ Disjoint (J j₁) (J j₂)) ∧
    (∀ j, (∀ a ∈ J j, ∀ b ∈ J j, (a - b).natAbs ≤ B) ∧
      (u j : QuasiLocalSiteAlgebra d) ∈ localSubalgebra d (J j : Set ℤ)) ∧
    ∀ (K : Finset ℤ) (S : Finset ι), (∀ j, ¬ Disjoint (J j) K → j ∈ S) →
      ∀ (hcomm : (S : Set ι).Pairwise
          (Function.onFun Commute fun j ↦ (u j : QuasiLocalSiteAlgebra d))),
      ∀ x ∈ localSubalgebra d (K : Set ℤ),
        α x =
          (S.noncommProd (fun j ↦ star (u j : QuasiLocalSiteAlgebra d))
              (fun _ ha _ hb hab ↦ (hcomm ha hb hab).star_star)) *
            x * (S.noncommProd (fun j ↦ (u j : QuasiLocalSiteAlgebra d)) hcomm)

/-- Definitional unfolding of `CStarAlgebra.IsBlockPartitionedUnitary`. -/
theorem isBlockPartitionedUnitary_def (d : ℤ → ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) (B : ℕ) :
    IsBlockPartitionedUnitary d α B =
      (∃ (ι : Type) (J : ι → Finset ℤ) (u : ι → unitary (QuasiLocalSiteAlgebra d)),
        Pairwise (fun j₁ j₂ ↦ Disjoint (J j₁) (J j₂)) ∧
        (∀ j, (∀ a ∈ J j, ∀ b ∈ J j, (a - b).natAbs ≤ B) ∧
          (u j : QuasiLocalSiteAlgebra d) ∈ localSubalgebra d (J j : Set ℤ)) ∧
        ∀ (K : Finset ℤ) (S : Finset ι), (∀ j, ¬ Disjoint (J j) K → j ∈ S) →
          ∀ (hcomm : (S : Set ι).Pairwise
              (Function.onFun Commute fun j ↦ (u j : QuasiLocalSiteAlgebra d))),
          ∀ x ∈ localSubalgebra d (K : Set ℤ),
            α x =
              (S.noncommProd (fun j ↦ star (u j : QuasiLocalSiteAlgebra d))
                  (fun _ ha _ hb hab ↦ (hcomm ha hb hab).star_star)) *
                x * (S.noncommProd (fun j ↦ (u j : QuasiLocalSiteAlgebra d)) hcomm)) := rfl

/-- Simplification characterization of `CStarAlgebra.IsBlockPartitionedUnitary`. -/
@[simp]
theorem isBlockPartitionedUnitary_iff {d : ℤ → ℕ+}
    {α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d} {B : ℕ} :
    IsBlockPartitionedUnitary d α B ↔
      ∃ (ι : Type) (J : ι → Finset ℤ) (u : ι → unitary (QuasiLocalSiteAlgebra d)),
        Pairwise (fun j₁ j₂ ↦ Disjoint (J j₁) (J j₂)) ∧
        (∀ j, (∀ a ∈ J j, ∀ b ∈ J j, (a - b).natAbs ≤ B) ∧
          (u j : QuasiLocalSiteAlgebra d) ∈ localSubalgebra d (J j : Set ℤ)) ∧
        ∀ (K : Finset ℤ) (S : Finset ι), (∀ j, ¬ Disjoint (J j) K → j ∈ S) →
          ∀ (hcomm : (S : Set ι).Pairwise
              (Function.onFun Commute fun j ↦ (u j : QuasiLocalSiteAlgebra d))),
          ∀ x ∈ localSubalgebra d (K : Set ℤ),
            α x =
              (S.noncommProd (fun j ↦ star (u j : QuasiLocalSiteAlgebra d))
                  (fun _ ha _ hb hab ↦ (hcomm ha hb hab).star_star)) *
                x * (S.noncommProd (fun j ↦ (u j : QuasiLocalSiteAlgebra d)) hcomm) := Iff.rfl

/-- An automorphism `α` is a circuit QCA if it is a finite composition of block-partitioned
unitaries of uniformly bounded gate diameter. -/
@[expose] def IsCircuitQCA (d : ℤ → ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) : Prop :=
  ∃ (B : ℕ) (L : List (QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d)),
    (∀ β ∈ L, IsBlockPartitionedUnitary d β B) ∧
      α = L.foldr StarAlgEquiv.trans (StarAlgEquiv.refl ℂ _)

/-- Definitional unfolding of `CStarAlgebra.IsCircuitQCA`. -/
theorem isCircuitQCA_def (d : ℤ → ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) :
    IsCircuitQCA d α =
      (∃ (B : ℕ) (L : List (QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d)),
        (∀ β ∈ L, IsBlockPartitionedUnitary d β B) ∧
          α = L.foldr StarAlgEquiv.trans (StarAlgEquiv.refl ℂ _)) := rfl

/-- Simplification characterization of `CStarAlgebra.IsCircuitQCA`. -/
@[simp]
theorem isCircuitQCA_iff {d : ℤ → ℕ+}
    {α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d} :
    IsCircuitQCA d α ↔
      ∃ (B : ℕ) (L : List (QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d)),
        (∀ β ∈ L, IsBlockPartitionedUnitary d β B) ∧
          α = L.foldr StarAlgEquiv.trans (StarAlgEquiv.refl ℂ _) := Iff.rfl

/-- Total stacked on-site dimension `∏ j : Fin k, d₀ j` for a tuple of shift dimensions. -/
abbrev shiftProdDim : {k : ℕ} → (Fin k → ℕ+) → ℕ+
  | 0, _ => 1
  | _ + 1, d₀ => d₀ 0 * shiftProdDim (fun j ↦ d₀ j.succ)

/-- Dimension equality identifying stacked shift dimensions with `shiftProdDim d₀`. -/
theorem stackDim_shiftProdDim_eq {k : ℕ} (d₀ : Fin (k + 1) → ℕ+) :
    stackDim (fun _ : ℤ ↦ d₀ 0) (fun _ : ℤ ↦ shiftProdDim (fun j ↦ d₀ j.succ)) =
      fun _ : ℤ ↦ shiftProdDim d₀ := by
  rw [stackDim_def]

/-- Canonical tensor product of 1D lattice translations `∏ j, σ_{d₀ j}^{s j}` on a uniform chain
of local dimension `shiftProdDim d₀`. -/
@[expose] def tensorShiftAut : {k : ℕ} → (d₀ : Fin k → ℕ+) → (Fin k → ℤ) →
    QuasiLocalSiteAlgebra (fun _ : ℤ ↦ shiftProdDim d₀) ≃⋆ₐ[ℂ]
      QuasiLocalSiteAlgebra (fun _ : ℤ ↦ shiftProdDim d₀)
  | 0, _, _ => StarAlgEquiv.refl ℂ _
  | _ + 1, d₀, s =>
    let d₁ : ℤ → ℕ+ := fun _ ↦ d₀ 0
    let d₂ : ℤ → ℕ+ := fun _ ↦ shiftProdDim (fun j ↦ d₀ j.succ)
    let eStack : QuasiLocalSiteAlgebra (stackDim d₁ d₂) ≃⋆ₐ[ℂ]
        QuasiLocalSiteAlgebra (fun _ : ℤ ↦ shiftProdDim d₀) :=
      (stackDim_shiftProdDim_eq d₀) ▸ StarAlgEquiv.refl ℂ _
    let Φ : QuasiLocalSiteAlgebra (Sum.elim d₁ d₂) ≃⋆ₐ[ℂ]
        QuasiLocalSiteAlgebra (fun _ : ℤ ↦ shiftProdDim d₀) :=
      (sumStackEquiv d₁ d₂).trans eStack
    Φ.symm.trans ((sumAut d₁ d₂ (spinShiftEquiv (d₀ 0) (s 0))
      (tensorShiftAut (fun j ↦ d₀ j.succ) (fun j ↦ s j.succ))).trans Φ)

/-- Base unfolding of `CStarAlgebra.tensorShiftAut` for `k = 0`. -/
@[simp]
theorem tensorShiftAut_zero (d₀ : Fin 0 → ℕ+) (s : Fin 0 → ℤ) :
    tensorShiftAut d₀ s = StarAlgEquiv.refl ℂ _ := rfl

/-- Step unfolding of `CStarAlgebra.tensorShiftAut` for `k + 1`. -/
theorem tensorShiftAut_succ {k : ℕ} (d₀ : Fin (k + 1) → ℕ+) (s : Fin (k + 1) → ℤ) :
    tensorShiftAut d₀ s =
      let d₁ : ℤ → ℕ+ := fun _ ↦ d₀ 0
      let d₂ : ℤ → ℕ+ := fun _ ↦ shiftProdDim (fun j ↦ d₀ j.succ)
      let eStack : QuasiLocalSiteAlgebra (stackDim d₁ d₂) ≃⋆ₐ[ℂ]
          QuasiLocalSiteAlgebra (fun _ : ℤ ↦ shiftProdDim d₀) :=
        (stackDim_shiftProdDim_eq d₀) ▸ StarAlgEquiv.refl ℂ _
      let Φ : QuasiLocalSiteAlgebra (Sum.elim d₁ d₂) ≃⋆ₐ[ℂ]
          QuasiLocalSiteAlgebra (fun _ : ℤ ↦ shiftProdDim d₀) :=
        (sumStackEquiv d₁ d₂).trans eStack
      Φ.symm.trans ((sumAut d₁ d₂ (spinShiftEquiv (d₀ 0) (s 0))
        (tensorShiftAut (fun j ↦ d₀ j.succ) (fun j ↦ s j.succ))).trans Φ) := rfl

/-- An automorphism `α` on `QuasiLocalSiteAlgebra d` is a shift QCA if it is conjugate via an
on-site dimension isomorphism to a finite tensor product of translations `tensorShiftAut d₀ s`. -/
@[expose] def IsShiftQCA (d : ℤ → ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) : Prop :=
  ∃ (k : ℕ) (d₀ : Fin k → ℕ+) (s : Fin k → ℤ)
    (e : QuasiLocalSiteAlgebra (fun _ : ℤ ↦ shiftProdDim d₀) ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d),
    (∀ n : ℤ, (localSubalgebra (fun _ : ℤ ↦ shiftProdDim d₀) ({n} : Set ℤ)).map e.toStarAlgHom =
      localSubalgebra d ({n} : Set ℤ)) ∧
    α = e.symm.trans ((tensorShiftAut d₀ s).trans e)

/-- Definitional unfolding of `CStarAlgebra.IsShiftQCA`. -/
theorem isShiftQCA_def (d : ℤ → ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) :
    IsShiftQCA d α =
      (∃ (k : ℕ) (d₀ : Fin k → ℕ+) (s : Fin k → ℤ)
        (e : QuasiLocalSiteAlgebra (fun _ : ℤ ↦ shiftProdDim d₀) ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d),
        (∀ n : ℤ,
          (localSubalgebra (fun _ : ℤ ↦ shiftProdDim d₀) ({n} : Set ℤ)).map e.toStarAlgHom =
            localSubalgebra d ({n} : Set ℤ)) ∧
        α = e.symm.trans ((tensorShiftAut d₀ s).trans e)) := rfl

/-- Simplification characterization of `CStarAlgebra.IsShiftQCA`. -/
@[simp]
theorem isShiftQCA_iff {d : ℤ → ℕ+}
    {α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d} :
    IsShiftQCA d α ↔
      ∃ (k : ℕ) (d₀ : Fin k → ℕ+) (s : Fin k → ℤ)
        (e : QuasiLocalSiteAlgebra (fun _ : ℤ ↦ shiftProdDim d₀) ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d),
        (∀ n : ℤ,
          (localSubalgebra (fun _ : ℤ ↦ shiftProdDim d₀) ({n} : Set ℤ)).map e.toStarAlgHom =
            localSubalgebra d ({n} : Set ℤ)) ∧
        α = e.symm.trans ((tensorShiftAut d₀ s).trans e) := Iff.rfl

end GNVW

/-! ### 3. Choi Entropic Index, Approximating QCAs, ALPU Index, Paths, and Blending -/

section EntropicAndALPUIndex

/-- Density matrix of a positive linear functional `φ : QuasiLocalSiteAlgebra d →ₚ[ℂ] ℂ`
restricted to the finite-subset matrix algebra `finsetEmbed d J`. -/
@[expose] def finsetDensityMatrix {Γ : Type*} [DecidableEq Γ] (d : Γ → ℕ+) (J : Finset Γ)
    (φ : QuasiLocalSiteAlgebra d →ₚ[ℂ] ℂ) :
    Matrix (SpinConfig d J) (SpinConfig d J) ℂ :=
  Matrix.of fun σ τ ↦ φ (finsetEmbed d J (CStarMatrix.ofMatrix (Matrix.single τ σ 1)))

/-- Entrywise unfolding of `CStarAlgebra.finsetDensityMatrix`. -/
@[simp]
theorem finsetDensityMatrix_apply {Γ : Type*} [DecidableEq Γ] (d : Γ → ℕ+) (J : Finset Γ)
    (φ : QuasiLocalSiteAlgebra d →ₚ[ℂ] ℂ) (σ τ : SpinConfig d J) :
    finsetDensityMatrix d J φ σ τ =
      φ (finsetEmbed d J (CStarMatrix.ofMatrix (Matrix.single τ σ 1))) := rfl

/-- Definitional unfolding of `CStarAlgebra.finsetDensityMatrix`. -/
theorem finsetDensityMatrix_def {Γ : Type*} [DecidableEq Γ] (d : Γ → ℕ+) (J : Finset Γ)
    (φ : QuasiLocalSiteAlgebra d →ₚ[ℂ] ℂ) :
    finsetDensityMatrix d J φ =
      Matrix.of fun σ τ ↦ φ (finsetEmbed d J (CStarMatrix.ofMatrix (Matrix.single τ σ 1))) := rfl

/-- Canonical configuration equivalence `SpinConfig d (J₁ ∪ J₂) ≃ SpinConfig d J₁ × SpinConfig d J₂`
for disjoint finite site sets `J₁, J₂`. -/
@[expose] def splitDisjointSpinEquiv {Γ : Type*} [DecidableEq Γ] {d : Γ → ℕ+}
    {J₁ J₂ : Finset Γ} (hdisj : Disjoint J₁ J₂) :
    SpinConfig d (J₁ ∪ J₂) ≃ SpinConfig d J₁ × SpinConfig d J₂ where
  toFun σ :=
    (fun i ↦ σ ⟨i.1, Finset.mem_union_left J₂ i.2⟩,
     fun j ↦ σ ⟨j.1, Finset.mem_union_right J₁ j.2⟩)
  invFun p k :=
    if hk : (k : Γ) ∈ J₁ then p.1 ⟨k, hk⟩
    else p.2 ⟨k, (Finset.mem_union.mp k.2).resolve_left hk⟩
  left_inv σ := funext fun k ↦ by by_cases hk : (k : Γ) ∈ J₁ <;> simp [hk]
  right_inv p := Prod.ext
    (funext fun i ↦ by simp [i.2])
    (funext fun j ↦ by simp [Finset.disjoint_right.mp hdisj j.2])

/-- Bipartite quantum mutual information `I(J₁ : J₂)_φ` of a positive linear functional `φ` on
two disjoint finite site subsets `J₁, J₂ : Finset Γ`. -/
@[expose] def bipartiteMutualInfo {Γ : Type*} [DecidableEq Γ] (d : Γ → ℕ+)
    {J₁ J₂ : Finset Γ} (hdisj : Disjoint J₁ J₂) (φ : QuasiLocalSiteAlgebra d →ₚ[ℂ] ℂ) : ℝ :=
  ((finsetDensityMatrix d (J₁ ∪ J₂) φ).submatrix
    (splitDisjointSpinEquiv hdisj).symm (splitDisjointSpinEquiv hdisj).symm).quantumMutualInfo

/-- Definitional unfolding of `CStarAlgebra.bipartiteMutualInfo`. -/
theorem bipartiteMutualInfo_def {Γ : Type*} [DecidableEq Γ] (d : Γ → ℕ+)
    {J₁ J₂ : Finset Γ} (hdisj : Disjoint J₁ J₂) (φ : QuasiLocalSiteAlgebra d →ₚ[ℂ] ℂ) :
    bipartiteMutualInfo d hdisj φ =
      ((finsetDensityMatrix d (J₁ ∪ J₂) φ).submatrix
        (splitDisjointSpinEquiv hdisj).symm
        (splitDisjointSpinEquiv hdisj).symm).quantumMutualInfo := rfl

/-- Disjointness of `s.image Sum.inr` and `t.image Sum.inl` in `β ⊕ α`. -/
lemma disjoint_image_inr_inl {α β : Type*} (s : Finset α) (t : Finset β)
    [DecidableEq (β ⊕ α)] :
    Disjoint (s.image Sum.inr) (t.image Sum.inl) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  simp only [Finset.mem_image] at hp₁ hp₂
  rcases hp₁ with ⟨_, _, rfl⟩
  rcases hp₂ with ⟨_, _, h⟩
  exact Sum.inl_ne_inr h

/-- Disjointness of `s.image Sum.inl` and `t.image Sum.inr` in `α ⊕ β`. -/
lemma disjoint_image_inl_inr {α β : Type*} (s : Finset α) (t : Finset β)
    [DecidableEq (α ⊕ β)] :
    Disjoint (s.image Sum.inl) (t.image Sum.inr) :=
  (disjoint_image_inr_inl t s).symm

/-- Approximate entropic index `ind~_{L,R}(α) = (1/2) (I(L' : R)_φ - I(L : R')_φ)` for finite
regions `L, R : Finset ℤ`, where `φ = choiMap d α`. -/
@[expose] def approxEntropicIndex (d : ℤ → ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) (L R : Finset ℤ) : ℝ :=
  (1 / 2 : ℝ) *
    (bipartiteMutualInfo (Sum.elim d d) (disjoint_image_inr_inl L R) (choiMap d α) -
      bipartiteMutualInfo (Sum.elim d d) (disjoint_image_inl_inr L R) (choiMap d α))

/-- Definitional unfolding of `CStarAlgebra.approxEntropicIndex`. -/
theorem approxEntropicIndex_def (d : ℤ → ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) (L R : Finset ℤ) :
    approxEntropicIndex d α L R =
      (1 / 2 : ℝ) *
        (bipartiteMutualInfo (Sum.elim d d) (disjoint_image_inr_inl L R) (choiMap d α) -
          bipartiteMutualInfo (Sum.elim d d) (disjoint_image_inl_inr L R) (choiMap d α)) := rfl

/-- Predicate specifying that a sequence `β : ℕ → Aut(A_ℤ(d))` is a sequence of QCA
approximations of `α` with radius at most `2 * j` and local error bound
`‖(α - β j)|_{A_X}‖ ≤ C * f j * ⌈diam(X) / j⌉` on every finite subset `X : Finset ℤ`. -/
@[expose] def IsApproximatingQCASequence (d : ℤ → ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) (f : ℝ → ℝ)
    (β : ℕ → QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 1 ≤ j →
    IsQCA d (β j) (2 * (j : ℝ)) ∧
      ∀ (X : Finset ℤ) (a b : ℤ), (∀ x ∈ X, a ≤ x ∧ x ≤ b) → a ≤ b →
        ∀ x ∈ localSubalgebra d (X : Set ℤ),
          ‖α x - β j x‖ ≤
            C * f (j : ℝ) * ↑(Nat.ceil (((b - a + 1 : ℤ) : ℝ) / (j : ℝ))) * ‖x‖

/-- Definitional unfolding of `CStarAlgebra.IsApproximatingQCASequence`. -/
theorem isApproximatingQCASequence_def (d : ℤ → ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) (f : ℝ → ℝ)
    (β : ℕ → QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) :
    IsApproximatingQCASequence d α f β =
      (∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 1 ≤ j →
        IsQCA d (β j) (2 * (j : ℝ)) ∧
          ∀ (X : Finset ℤ) (a b : ℤ), (∀ x ∈ X, a ≤ x ∧ x ≤ b) → a ≤ b →
            ∀ x ∈ localSubalgebra d (X : Set ℤ),
              ‖α x - β j x‖ ≤
                C * f (j : ℝ) * ↑(Nat.ceil (((b - a + 1 : ℤ) : ℝ) / (j : ℝ))) * ‖x‖) := rfl

/-- Simplification characterization of `CStarAlgebra.IsApproximatingQCASequence`. -/
@[simp]
theorem isApproximatingQCASequence_iff {d : ℤ → ℕ+}
    {α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d} {f : ℝ → ℝ}
    {β : ℕ → QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d} :
    IsApproximatingQCASequence d α f β ↔
      ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 1 ≤ j →
        IsQCA d (β j) (2 * (j : ℝ)) ∧
          ∀ (X : Finset ℤ) (a b : ℤ), (∀ x ∈ X, a ≤ x ∧ x ≤ b) → a ≤ b →
            ∀ x ∈ localSubalgebra d (X : Set ℤ),
              ‖α x - β j x‖ ≤
                C * f (j : ℝ) * ↑(Nat.ceil (((b - a + 1 : ℤ) : ℝ) / (j : ℝ))) * ‖x‖ := Iff.rfl

/-- `HasALPUIndex d α ι` asserts that `α` admits at least one ALPU tail and QCA approximating
sequence, and every approximating QCA sequence `β` for any ALPU tail `f` of `α` satisfies
`gnvwIndex d (β j) → ι` as `j → ∞`. -/
@[expose] def HasALPUIndex (d : ℤ → ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) (ι : ℝ) : Prop :=
  (∃ f : ℝ → ℝ, IsALPU d α f ∧ ∃ β, IsApproximatingQCASequence d α f β) ∧
    ∀ f : ℝ → ℝ, IsALPU d α f → ∀ β, IsApproximatingQCASequence d α f β →
      Tendsto (fun j ↦ gnvwIndex d (β j)) atTop (𝓝 ι)

/-- Definitional unfolding of `CStarAlgebra.HasALPUIndex`. -/
theorem hasALPUIndex_def (d : ℤ → ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) (ι : ℝ) :
    HasALPUIndex d α ι =
      ((∃ f : ℝ → ℝ, IsALPU d α f ∧ ∃ β, IsApproximatingQCASequence d α f β) ∧
        ∀ f : ℝ → ℝ, IsALPU d α f → ∀ β, IsApproximatingQCASequence d α f β →
          Tendsto (fun j ↦ gnvwIndex d (β j)) atTop (𝓝 ι)) := rfl

/-- Simplification characterization of `CStarAlgebra.HasALPUIndex`. -/
@[simp]
theorem hasALPUIndex_iff {d : ℤ → ℕ+}
    {α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d} {ι : ℝ} :
    HasALPUIndex d α ι ↔
      (∃ f : ℝ → ℝ, IsALPU d α f ∧ ∃ β, IsApproximatingQCASequence d α f β) ∧
        ∀ f : ℝ → ℝ, IsALPU d α f → ∀ β, IsApproximatingQCASequence d α f β →
          Tendsto (fun j ↦ gnvwIndex d (β j)) atTop (𝓝 ι) := Iff.rfl

/-- Canonical ALPU index `ind(α)`, defined as `ι` when `HasALPUIndex d α ι` holds (and `0`
otherwise). -/
def alpuIndex (d : ℤ → ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) : ℝ := by
  classical
  exact if h : ∃ ι : ℝ, HasALPUIndex d α ι then h.choose else 0

/-- If `HasALPUIndex d α ι` holds, then `alpuIndex d α = ι`. -/
theorem alpuIndex_eq_of_hasALPUIndex {d : ℤ → ℕ+}
    {α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d} {ι : ℝ}
    (hι : HasALPUIndex d α ι) :
    alpuIndex d α = ι := by
  classical
  have hex : ∃ ι' : ℝ, HasALPUIndex d α ι' := ⟨ι, hι⟩
  have hval : alpuIndex d α = hex.choose := by
    dsimp only [alpuIndex]
    convert dite_eq_left hex
  rw [hval]
  obtain ⟨⟨f, hf, β, hβ⟩, hlim₁⟩ := hex.choose_spec
  exact tendsto_nhds_unique (hlim₁ f hf β hβ) (hι.2 f hf β hβ)

/-- Unfolding of `CStarAlgebra.alpuIndex` when `α` has no well-defined ALPU index (returns `0`). -/
theorem alpuIndex_eq_zero_of_not_hasALPUIndex {d : ℤ → ℕ+}
    {α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d}
    (h : ¬ ∃ ι : ℝ, HasALPUIndex d α ι) :
    alpuIndex d α = 0 := by
  classical
  dsimp only [alpuIndex]
  convert dite_eq_right h

/-- Strong continuity of a path of automorphisms `γ : ℝ → Aut(A_ℤ(d))` on `[0, 1]`. -/
@[expose] def IsStronglyContinuousAutPath {Γ : Type*} (d : Γ → ℕ+)
    (γ : ℝ → QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) : Prop :=
  ∀ (x : QuasiLocalSiteAlgebra d) (t₀ : ℝ), t₀ ∈ Set.Icc (0 : ℝ) 1 →
    Tendsto (fun t ↦ γ t x) (𝓝[Set.Icc 0 1] t₀) (𝓝 (γ t₀ x))

/-- Definitional unfolding of `CStarAlgebra.IsStronglyContinuousAutPath`. -/
theorem isStronglyContinuousAutPath_def {Γ : Type*} (d : Γ → ℕ+)
    (γ : ℝ → QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) :
    IsStronglyContinuousAutPath d γ =
      (∀ (x : QuasiLocalSiteAlgebra d) (t₀ : ℝ), t₀ ∈ Set.Icc (0 : ℝ) 1 →
        Tendsto (fun t ↦ γ t x) (𝓝[Set.Icc 0 1] t₀) (𝓝 (γ t₀ x))) := rfl

/-- Simplification characterization of `CStarAlgebra.IsStronglyContinuousAutPath`. -/
@[simp]
theorem isStronglyContinuousAutPath_iff {Γ : Type*} (d : Γ → ℕ+)
    {γ : ℝ → QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d} :
    IsStronglyContinuousAutPath d γ ↔
      ∀ (x : QuasiLocalSiteAlgebra d) (t₀ : ℝ), t₀ ∈ Set.Icc (0 : ℝ) 1 →
        Tendsto (fun t ↦ γ t x) (𝓝[Set.Icc 0 1] t₀) (𝓝 (γ t₀ x)) := Iff.rfl

/-- Two 1D ALPUs `α₁` and `α₂` on `QuasiLocalSiteAlgebra d` can be blended at the origin if there
exists an ALPU `β` on `QuasiLocalSiteAlgebra d` whose restriction to `A_{≤ -r}` converges to `α₁`
and to `A_{≥ r}` converges to `α₂` as `r → ∞`. -/
@[expose] def IsALPUBlendable (d : ℤ → ℕ+)
    (α₁ α₂ : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) : Prop :=
  ∃ (β : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) (g : ℝ → ℝ),
    IsALPU d β g ∧
    (∀ ε > 0, ∃ R : ℤ, ∀ r ≥ R,
      (∀ x ∈ localSubalgebra d (Set.Iic (-r)), ‖β x - α₁ x‖ ≤ ε * ‖x‖) ∧
      (∀ x ∈ localSubalgebra d (Set.Ici r), ‖β x - α₂ x‖ ≤ ε * ‖x‖))

/-- Definitional unfolding of `CStarAlgebra.IsALPUBlendable`. -/
theorem isALPUBlendable_def (d : ℤ → ℕ+)
    (α₁ α₂ : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) :
    IsALPUBlendable d α₁ α₂ =
      (∃ (β : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) (g : ℝ → ℝ),
        IsALPU d β g ∧
        (∀ ε > 0, ∃ R : ℤ, ∀ r ≥ R,
          (∀ x ∈ localSubalgebra d (Set.Iic (-r)), ‖β x - α₁ x‖ ≤ ε * ‖x‖) ∧
          (∀ x ∈ localSubalgebra d (Set.Ici r), ‖β x - α₂ x‖ ≤ ε * ‖x‖))) := rfl

/-- Simplification characterization of `CStarAlgebra.IsALPUBlendable`. -/
@[simp]
theorem isALPUBlendable_iff {d : ℤ → ℕ+}
    {α₁ α₂ : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d} :
    IsALPUBlendable d α₁ α₂ ↔
      ∃ (β : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) (g : ℝ → ℝ),
        IsALPU d β g ∧
        (∀ ε > 0, ∃ R : ℤ, ∀ r ≥ R,
          (∀ x ∈ localSubalgebra d (Set.Iic (-r)), ‖β x - α₁ x‖ ≤ ε * ‖x‖) ∧
          (∀ x ∈ localSubalgebra d (Set.Ici r), ‖β x - α₂ x‖ ≤ ε * ‖x‖)) := Iff.rfl

end EntropicAndALPUIndex

section BasicAndNonVacuity

/-- The identity automorphism is a circuit QCA (empty list of layers). -/
theorem isCircuitQCA_refl (d : ℤ → ℕ+) :
    IsCircuitQCA d (StarAlgEquiv.refl ℂ (QuasiLocalSiteAlgebra d)) :=
  ⟨0, [], fun _ h ↦ absurd h List.not_mem_nil, rfl⟩

/-- Any block-partitioned unitary is a circuit QCA (single-layer list). -/
theorem IsBlockPartitionedUnitary.isCircuitQCA {d : ℤ → ℕ+}
    {α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d} {B : ℕ}
    (hα : IsBlockPartitionedUnitary d α B) :
    IsCircuitQCA d α := by
  refine ⟨B, [α], ?_, ?_⟩
  · intro β hβ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hβ
    rwa [hβ]
  · ext x; rfl

/-- The constant path `t ↦ α` is strongly continuous. -/
theorem isStronglyContinuousAutPath_const {Γ : Type*} (d : Γ → ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) :
    IsStronglyContinuousAutPath d (fun _ ↦ α) :=
  fun _ _ _ ↦ tendsto_const_nhds

end BasicAndNonVacuity

end CStarAlgebra
