module

public import PaperLib.InformationTheory.Coding.ExpanderCode.TannerGraph
public import PaperLib.InformationTheory.QuantumCode.CSSCode

/-!
# Tillich–Zémor Hypergraph Product (HGP) Quantum Codes

This module formalizes the Tillich–Zémor hypergraph product construction $\mathrm{HGP}(H_1, H_2)$
from two binary parity-check matrices $H_1 \in \mathbb{F}_2^{C_1 \times V_1}$ and
$H_2 \in \mathbb{F}_2^{C_2 \times V_2}$ on qubit set $(V_1 \times V_2) \sqcup (C_1 \times C_2)$,
with $X$-stabilizer generators indexed by $C_1 \times V_2$ and $Z$-stabilizer generators indexed
by $V_1 \times C_2$:
* CSS orthogonality $H_X H_Z^T = 0$,
* Explicit 4-partite Tanner graph neighborhood decompositions for variable and check nodes,
* Logical qubit dimension lower bound $k \ge (\lvert V_1 \rvert - \lvert C_1 \rvert)(\lvert V_2
  \rvert - \lvert C_2 \rvert)$,
* Quantum LDPC row-weight and column-weight bounds for biregular inputs.

## Main declarations

* `QuantumCode.hgpMatrixX`, `QuantumCode.hgpMatrixZ`, `QuantumCode.isCSSPair_hgpMatrix`
* `QuantumCode.checkNeighbors_hgpMatrixX`, `QuantumCode.checkNeighbors_hgpMatrixZ`,
  `QuantumCode.varNeighbors_hgpMatrixX_inl`, `QuantumCode.varNeighbors_hgpMatrixX_inr`,
  `QuantumCode.varNeighbors_hgpMatrixZ_inl`, `QuantumCode.varNeighbors_hgpMatrixZ_inr`
* `QuantumCode.card_checkNeighbors_hgpMatrixX`, `QuantumCode.card_checkNeighbors_hgpMatrixZ`,
  `QuantumCode.card_varNeighbors_hgpMatrixZ_le`
* `QuantumCode.logicalQubits_hgp_ge`, `QuantumCode.logicalQubits_hgp_self_ge`
-/

@[expose] public section

namespace QuantumCode

open Finset _root_.Matrix TauCeti
open PaperLib.QuantumCode PaperLib.Matrix

/-! ### 1. Hypergraph Product Check Matrices and CSS Orthogonality -/

section HGPMatrices

variable {C₁ V₁ C₂ V₂ : Type*}

/-- The `X`-stabilizer parity-check matrix of `HGP(H₁, H₂)` with rows `C₁ × V₂` and columns
`(V₁ × V₂) ⊕ (C₁ × C₂)`. -/
def hgpMatrixX [DecidableEq V₂] [DecidableEq C₁]
    (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2)) :
    Matrix (C₁ × V₂) ((V₁ × V₂) ⊕ (C₁ × C₂)) (ZMod 2) :=
  Matrix.of fun (c₁, v₂) q ↦ match q with
    | Sum.inl (v₁, v₂') => if v₂ = v₂' then H₁ c₁ v₁ else 0
    | Sum.inr (c₁', c₂) => if c₁ = c₁' then H₂ c₂ v₂ else 0

/-- The `Z`-stabilizer parity-check matrix of `HGP(H₁, H₂)` with rows `V₁ × C₂` and columns
`(V₁ × V₂) ⊕ (C₁ × C₂)`. -/
def hgpMatrixZ [DecidableEq V₁] [DecidableEq C₂]
    (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2)) :
    Matrix (V₁ × C₂) ((V₁ × V₂) ⊕ (C₁ × C₂)) (ZMod 2) :=
  Matrix.of fun (v₁, c₂) q ↦ match q with
    | Sum.inl (v₁', v₂) => if v₁ = v₁' then H₂ c₂ v₂ else 0
    | Sum.inr (c₁, c₂') => if c₂ = c₂' then H₁ c₁ v₁ else 0

theorem hgpMatrixX_def [DecidableEq V₂] [DecidableEq C₁]
    (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2)) :
    hgpMatrixX H₁ H₂ = Matrix.of fun (c₁, v₂) q ↦ match q with
      | Sum.inl (v₁, v₂') => if v₂ = v₂' then H₁ c₁ v₁ else 0
      | Sum.inr (c₁', c₂) => if c₁ = c₁' then H₂ c₂ v₂ else 0 := rfl

theorem hgpMatrixZ_def [DecidableEq V₁] [DecidableEq C₂]
    (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2)) :
    hgpMatrixZ H₁ H₂ = Matrix.of fun (v₁, c₂) q ↦ match q with
      | Sum.inl (v₁', v₂) => if v₁ = v₁' then H₂ c₂ v₂ else 0
      | Sum.inr (c₁, c₂') => if c₂ = c₂' then H₁ c₁ v₁ else 0 := rfl

@[simp, grind =] theorem hgpMatrixX_apply_inl [DecidableEq V₂] [DecidableEq C₁]
    (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2))
    (c₁ : C₁) (v₂ : V₂) (v₁ : V₁) (v₂' : V₂) :
    hgpMatrixX H₁ H₂ (c₁, v₂) (Sum.inl (v₁, v₂')) = if v₂ = v₂' then H₁ c₁ v₁ else 0 := rfl

@[simp, grind =] theorem hgpMatrixX_apply_inr [DecidableEq V₂] [DecidableEq C₁]
    (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2))
    (c₁ : C₁) (v₂ : V₂) (c₁' : C₁) (c₂ : C₂) :
    hgpMatrixX H₁ H₂ (c₁, v₂) (Sum.inr (c₁', c₂)) = if c₁ = c₁' then H₂ c₂ v₂ else 0 := rfl

@[simp, grind =] theorem hgpMatrixZ_apply_inl [DecidableEq V₁] [DecidableEq C₂]
    (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2))
    (v₁ : V₁) (c₂ : C₂) (v₁' : V₁) (v₂ : V₂) :
    hgpMatrixZ H₁ H₂ (v₁, c₂) (Sum.inl (v₁', v₂)) = if v₁ = v₁' then H₂ c₂ v₂ else 0 := rfl

@[simp, grind =] theorem hgpMatrixZ_apply_inr [DecidableEq V₁] [DecidableEq C₂]
    (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2))
    (v₁ : V₁) (c₂ : C₂) (c₁ : C₁) (c₂' : C₂) :
    hgpMatrixZ H₁ H₂ (v₁, c₂) (Sum.inr (c₁, c₂')) = if c₂ = c₂' then H₁ c₁ v₁ else 0 := rfl

/-- The Tillich–Zémor hypergraph product matrices `(hgpMatrixX H₁ H₂, hgpMatrixZ H₁ H₂)` always
satisfy the CSS orthogonality condition `H_X * H_Zᵀ = 0`. -/
theorem isCSSPair_hgpMatrix [Fintype C₁] [Fintype V₁] [Fintype C₂] [Fintype V₂]
    [DecidableEq C₁] [DecidableEq V₁] [DecidableEq C₂] [DecidableEq V₂]
    (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2)) :
    IsCSSPair (hgpMatrixX H₁ H₂) (hgpMatrixZ H₁ H₂) := by
  ext ⟨c₁, v₂⟩ ⟨v₁, c₂⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type, hgpMatrixX_apply_inl, hgpMatrixX_apply_inr,
    hgpMatrixZ_apply_inl, hgpMatrixZ_apply_inr]
  have hL : (∑ x : V₁, ∑ y : V₂,
      (if v₂ = y then H₁ c₁ x else 0) * (if v₁ = x then H₂ c₂ y else 0)) =
      H₁ c₁ v₁ * H₂ c₂ v₂ := by
    rw [Finset.sum_eq_single v₁]
    · rw [Finset.sum_eq_single v₂]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      simp [Ne.symm hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hR : (∑ x : C₁, ∑ y : C₂,
      (if c₁ = x then H₂ y v₂ else 0) * (if c₂ = y then H₁ x v₁ else 0)) =
      H₂ c₂ v₂ * H₁ c₁ v₁ := by
    rw [Finset.sum_eq_single c₁]
    · rw [Finset.sum_eq_single c₂]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      simp [Ne.symm hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hL, hR, mul_comm (H₂ c₂ v₂)]
  exact CharTwo.add_self_eq_zero _

end HGPMatrices

/-! ### 2. 4-Partite Tanner Graph Neighborhoods and LDPC Degree Bounds -/

section HGPNeighborhoods

variable {C₁ V₁ C₂ V₂ : Type*}

theorem checkNeighbors_hgpMatrixX [Fintype C₁] [Fintype V₁] [Fintype C₂] [Fintype V₂]
    [DecidableEq C₁] [DecidableEq V₁] [DecidableEq C₂] [DecidableEq V₂]
    (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2)) (c₁ : C₁) (v₂ : V₂) :
    checkNeighbors (hgpMatrixX H₁ H₂) (c₁, v₂) =
      (checkNeighbors H₁ c₁ ×ˢ {v₂}).map Function.Embedding.inl ∪
      ({c₁} ×ˢ varNeighbors H₂ v₂).map Function.Embedding.inr := by
  ext q; rcases q with ⟨v₁, v₂'⟩ | ⟨c₁', c₂⟩ <;>
    simp [mem_checkNeighbors, eq_comm, and_comm]

theorem checkNeighbors_hgpMatrixZ [Fintype C₁] [Fintype V₁] [Fintype C₂] [Fintype V₂]
    [DecidableEq C₁] [DecidableEq V₁] [DecidableEq C₂] [DecidableEq V₂]
    (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2)) (v₁ : V₁) (c₂ : C₂) :
    checkNeighbors (hgpMatrixZ H₁ H₂) (v₁, c₂) =
      ({v₁} ×ˢ checkNeighbors H₂ c₂).map Function.Embedding.inl ∪
      (varNeighbors H₁ v₁ ×ˢ {c₂}).map Function.Embedding.inr := by
  ext q; rcases q with ⟨v₁', v₂⟩ | ⟨c₁, c₂'⟩ <;>
    simp [mem_checkNeighbors, eq_comm, and_comm]

theorem varNeighbors_hgpMatrixX_inl [Fintype C₁] [Fintype V₂]
    [DecidableEq C₁] [DecidableEq V₂]
    (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2)) (v₁ : V₁) (v₂ : V₂) :
    varNeighbors (hgpMatrixX H₁ H₂) (Sum.inl (v₁, v₂)) = varNeighbors H₁ v₁ ×ˢ {v₂} := by
  ext ⟨c₁, v₂'⟩; simp [mem_varNeighbors, eq_comm, and_comm]

theorem varNeighbors_hgpMatrixX_inr [Fintype C₁] [Fintype V₂]
    [DecidableEq C₁] [DecidableEq V₂]
    (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2)) (c₁ : C₁) (c₂ : C₂) :
    varNeighbors (hgpMatrixX H₁ H₂) (Sum.inr (c₁, c₂)) = {c₁} ×ˢ checkNeighbors H₂ c₂ := by
  ext ⟨c₁', v₂⟩; simp [mem_varNeighbors, eq_comm, and_comm]

theorem varNeighbors_hgpMatrixZ_inl [Fintype V₁] [Fintype C₂]
    [DecidableEq V₁] [DecidableEq C₂]
    (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2)) (v₁ : V₁) (v₂ : V₂) :
    varNeighbors (hgpMatrixZ H₁ H₂) (Sum.inl (v₁, v₂)) = {v₁} ×ˢ varNeighbors H₂ v₂ := by
  ext ⟨v₁', c₂⟩; simp [mem_varNeighbors, eq_comm, and_comm]

theorem varNeighbors_hgpMatrixZ_inr [Fintype V₁] [Fintype C₂]
    [DecidableEq V₁] [DecidableEq C₂]
    (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2)) (c₁ : C₁) (c₂ : C₂) :
    varNeighbors (hgpMatrixZ H₁ H₂) (Sum.inr (c₁, c₂)) = checkNeighbors H₁ c₁ ×ˢ {c₂} := by
  ext ⟨v₁, c₂'⟩; simp [mem_varNeighbors, eq_comm, and_comm]

theorem card_checkNeighbors_hgpMatrixX [Fintype C₁] [Fintype V₁] [Fintype C₂] [Fintype V₂]
    [DecidableEq C₁] [DecidableEq V₂]
    (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2)) (c₁ : C₁) (v₂ : V₂) :
    (checkNeighbors (hgpMatrixX H₁ H₂) (c₁, v₂)).card =
      (checkNeighbors H₁ c₁).card + (varNeighbors H₂ v₂).card := by
  classical
  rw [checkNeighbors_hgpMatrixX, Finset.card_union_of_disjoint]
  · simp
  · rw [Finset.disjoint_left]; intro x hx; rcases Finset.mem_map.mp hx with ⟨_, _, rfl⟩; simp

theorem card_checkNeighbors_hgpMatrixZ [Fintype C₁] [Fintype V₁] [Fintype C₂] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq C₂]
    (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2)) (v₁ : V₁) (c₂ : C₂) :
    (checkNeighbors (hgpMatrixZ H₁ H₂) (v₁, c₂)).card =
      (checkNeighbors H₂ c₂).card + (varNeighbors H₁ v₁).card := by
  classical
  rw [checkNeighbors_hgpMatrixZ, Finset.card_union_of_disjoint]
  · simp
  · rw [Finset.disjoint_left]; intro x hx; rcases Finset.mem_map.mp hx with ⟨_, _, rfl⟩; simp

/-- For `(dV, dC)`-biregular `H`, every `X`-check and `Z`-check of `HGP(H, H)` has weight
`dV + dC`. -/
theorem card_checkNeighbors_hgp_self_of_isBiregular {C V : Type*} [Fintype C] [Fintype V]
    [DecidableEq C] [DecidableEq V] {H : Matrix C V (ZMod 2)} {dV dC : ℕ}
    (hb : IsBiregular H dV dC) :
    (∀ g : C × V, (checkNeighbors (hgpMatrixX H H) g).card = dV + dC) ∧
    (∀ c : V × C, (checkNeighbors (hgpMatrixZ H H) c).card = dV + dC) := by
  refine ⟨fun ⟨c₁, v₂⟩ ↦ ?_, fun ⟨v₁, c₂⟩ ↦ ?_⟩
  · rw [card_checkNeighbors_hgpMatrixX, hb.card_checkNeighbors c₁, hb.card_varNeighbors v₂,
      add_comm]
  · rw [card_checkNeighbors_hgpMatrixZ, hb.card_checkNeighbors c₂, hb.card_varNeighbors v₁,
      add_comm]

/-- Every qubit in `HGP(H, H)` is checked by at most `max dV dC` `X`-stabilizers and at most
`max dV dC` `Z`-stabilizers (hence at most `2 * max dV dC` stabilizer generators total). -/
theorem card_varNeighbors_hgp_self_le {C V : Type*} [Fintype C] [Fintype V]
    [DecidableEq C] [DecidableEq V] {H : Matrix C V (ZMod 2)} {dV dC : ℕ}
    (hb : IsBiregular H dV dC) (q : (V × V) ⊕ (C × C)) :
    (varNeighbors (hgpMatrixX H H) q).card + (varNeighbors (hgpMatrixZ H H) q).card ≤
      2 * max dV dC := by
  rcases q with ⟨v₁, v₂⟩ | ⟨c₁, c₂⟩
  · rw [varNeighbors_hgpMatrixX_inl, varNeighbors_hgpMatrixZ_inl]
    simp [hb.card_varNeighbors]; omega
  · rw [varNeighbors_hgpMatrixX_inr, varNeighbors_hgpMatrixZ_inr]
    simp [hb.card_checkNeighbors]; omega

end HGPNeighborhoods

/-! ### 3. Logical Qubit Count Lower Bounds -/

section HGPParameters

/-- Logical qubit exponent lower bound for `HGP(H₁, H₂)` when `|C₁| ≤ |V₁|` and `|C₂| ≤ |V₂|`:
`(|V₁| - |C₁|) * (|V₂| - |C₂|) ≤ dim ker H_X + dim ker H_Z - N`. -/
theorem logicalQubits_hgp_ge {C₁ V₁ C₂ V₂ : Type*} [Fintype C₁] [Fintype V₁] [Fintype C₂]
    [Fintype V₂] [DecidableEq C₁] [DecidableEq V₁] [DecidableEq C₂] [DecidableEq V₂]
    (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2))
    (hVC₁ : Fintype.card C₁ ≤ Fintype.card V₁) (hVC₂ : Fintype.card C₂ ≤ Fintype.card V₂) :
    (Fintype.card V₁ - Fintype.card C₁) * (Fintype.card V₂ - Fintype.card C₂) ≤
      Module.finrank (ZMod 2) (hgpMatrixX H₁ H₂).checkedBy +
        Module.finrank (ZMod 2) (hgpMatrixZ H₁ H₂).checkedBy -
        Fintype.card ((V₁ × V₂) ⊕ (C₁ × C₂)) := by
  rw [Matrix.finrank_checkedBy, Matrix.finrank_checkedBy]
  have hrX : (hgpMatrixX H₁ H₂).rank ≤ Fintype.card C₁ * Fintype.card V₂ := by
    simpa [Fintype.card_prod] using Matrix.rank_le_card_height (hgpMatrixX H₁ H₂)
  have hrZ : (hgpMatrixZ H₁ H₂).rank ≤ Fintype.card V₁ * Fintype.card C₂ := by
    simpa [Fintype.card_prod] using Matrix.rank_le_card_height (hgpMatrixZ H₁ H₂)
  have hN : Fintype.card ((V₁ × V₂) ⊕ (C₁ × C₂)) =
      Fintype.card V₁ * Fintype.card V₂ + Fintype.card C₁ * Fintype.card C₂ := by
    simp [Fintype.card_sum, Fintype.card_prod]
  have hmul : (Fintype.card V₁ - Fintype.card C₁) * (Fintype.card V₂ - Fintype.card C₂) +
      Fintype.card C₁ * Fintype.card V₂ + Fintype.card V₁ * Fintype.card C₂ =
      Fintype.card V₁ * Fintype.card V₂ + Fintype.card C₁ * Fintype.card C₂ := by
    zify [hVC₁, hVC₂]; ring
  omega

/-- Symmetric hypergraph product logical qubit lower bound `(|V| - |C|)^2 ≤ k`. -/
theorem logicalQubits_hgp_self_ge {C V : Type*} [Fintype C] [Fintype V]
    [DecidableEq C] [DecidableEq V] (H : Matrix C V (ZMod 2))
    (hVC : Fintype.card C ≤ Fintype.card V) :
    (Fintype.card V - Fintype.card C) ^ 2 ≤
      Module.finrank (ZMod 2) (hgpMatrixX H H).checkedBy +
        Module.finrank (ZMod 2) (hgpMatrixZ H H).checkedBy -
        Fintype.card ((V × V) ⊕ (C × C)) := by
  rw [sq]; exact logicalQubits_hgp_ge H H hVC hVC

end HGPParameters

end QuantumCode
