module

public import PaperLib.Combinatorics.SimpleGraph.MatrixProductFactorization.Basic
public import PaperLib.Combinatorics.SimpleGraph.MatrixProductFactorization.CayleyGraph

/-!
# Complete-Graph Classification for Matrix Product Factorizations

This module combines the cyclic Cayley factor construction on `ZMod N` with the
Maghsoudi–Miraftab–Suda regularity and neighborhood-parity necessity obstruction to establish the
complete-graph classification for exact matrix product factorizations: on a nonempty finite vertex
type `V`, the complete graph `⊤ : SimpleGraph V` is matrix-product factorizable if and only if
`Fintype.card V % 4 = 1`. Specializing to `Fin n` (`0 < n`) yields
`PaperLib.SimpleGraph.IsMatrixProductFactorizable (⊤ : SimpleGraph (Fin n)) ↔ n % 4 = 1`,
together with concrete factorizability and non-factorizability corollaries on `Fin 1`, `Fin 3`,
`Fin 4`, and `Fin 5`.

## Main results

- `PaperLib.SimpleGraph.isMatrixProductFactorization_top_zmod`,
  `PaperLib.SimpleGraph.isMatrixProductFactorizable_top_zmod`: when `N % 4 = 1`, the cyclic Cayley
  pair `(completeFactorLeft N, completeFactorRight N)` is an exact matrix product factorization of
  `⊤ : SimpleGraph (ZMod N)`, so `⊤ : SimpleGraph (ZMod N)` is matrix-product factorizable.
- `PaperLib.SimpleGraph.isMatrixProductFactorizable_top_of_card_mod_four_eq_one`: for any finite
  type `V` with `Fintype.card V % 4 = 1`, `(⊤ : SimpleGraph V)` is matrix-product factorizable.
- `PaperLib.SimpleGraph.IsMatrixProductFactorizable.card_mod_four_eq_one`: on a nonempty finite
  type `V`, matrix-product factorizability of `⊤ : SimpleGraph V` implies
  `Fintype.card V % 4 = 1`.
- `PaperLib.SimpleGraph.isMatrixProductFactorizable_top_iff`,
  `PaperLib.SimpleGraph.isMatrixProductFactorizable_top_fin_iff`: necessary and sufficient `mod 4`
  criterion `IsMatrixProductFactorizable (⊤ : SimpleGraph V) ↔ Fintype.card V % 4 = 1` for
  nonempty finite `V`, and `(⊤ : SimpleGraph (Fin n))` for `0 < n`.
- `PaperLib.SimpleGraph.isMatrixProductFactorizable_top_fin_one`,
  `PaperLib.SimpleGraph.isMatrixProductFactorizable_top_fin_five`,
  `PaperLib.SimpleGraph.not_isMatrixProductFactorizable_top_fin_three`,
  `PaperLib.SimpleGraph.not_isMatrixProductFactorizable_top_fin_four`: concrete complete-graph
  factorizability corollaries for orders `1`, `3`, `4`, and `5`.

## References

- F. Maghsoudi, B. Miraftab, and S. Suda, *On matrix product factorization of graphs*, Journal of
  Algebraic Combinatorics (2024), `doi:10.1007/s10801-024-01377-0`.
- S. Akbari, Y.-Z. Fan, F.-T. Hu, B. Miraftab, and Y. Wang, *Spectral methods for matrix product
  factorization*, Linear Algebra and its Applications (2025), `doi:10.1016/j.laa.2025.01.005`.
- R. A. Brualdi and H. J. Ryser, *Combinatorial Matrix Theory*, Cambridge University Press, 1991,
  `doi:10.1017/cbo9781107325708`.
- A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2011,
  `doi:10.1007/978-1-4614-1939-6`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-- When `N % 4 = 1`, the cyclic Cayley pair `(completeFactorLeft N, completeFactorRight N)` is an
exact matrix product factorization of the complete graph `⊤ : SimpleGraph (ZMod N)`. -/
theorem isMatrixProductFactorization_top_zmod {N : ℕ} (hN : N % 4 = 1) :
    IsMatrixProductFactorization (⊤ : SimpleGraph (ZMod N))
      (completeFactorLeft N) (completeFactorRight N) := by
  intro u v
  simp only [top_adj, ne_eq, Decidable.not_not]
  exact ⟨fun huv ↦ existsUnique_completeFactor_mid hN huv,
    fun heq w ↦ heq ▸ not_completeFactor_witness_self hN u w⟩

/-- When `N % 4 = 1`, the complete graph `⊤ : SimpleGraph (ZMod N)` is matrix-product
factorizable. -/
theorem isMatrixProductFactorizable_top_zmod {N : ℕ} (hN : N % 4 = 1) :
    IsMatrixProductFactorizable (⊤ : SimpleGraph (ZMod N)) :=
  (isMatrixProductFactorization_top_zmod hN).isMatrixProductFactorizable

/-- If `V` is a finite vertex type satisfying `Fintype.card V % 4 = 1`, then the complete graph
`⊤ : SimpleGraph V` is matrix-product factorizable. -/
theorem isMatrixProductFactorizable_top_of_card_mod_four_eq_one {V : Type*} [Fintype V]
    (h : Fintype.card V % 4 = 1) :
    IsMatrixProductFactorizable (⊤ : SimpleGraph V) := by
  have : NeZero (Fintype.card V) := ⟨by omega⟩
  let e : V ≃ ZMod (Fintype.card V) :=
    Fintype.equivOfCardEq (ZMod.card (Fintype.card V)).symm
  let iso : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (ZMod (Fintype.card V))) :=
    { toEquiv := e
      map_rel_iff' := by simp }
  exact (Iso.isMatrixProductFactorizable_iff iso).mpr (isMatrixProductFactorizable_top_zmod h)

/-- If the complete graph `⊤ : SimpleGraph V` on a nonempty finite vertex type `V` is
matrix-product factorizable, then `Fintype.card V % 4 = 1`. -/
theorem IsMatrixProductFactorizable.card_mod_four_eq_one {V : Type*} [Fintype V] [Nonempty V]
    (h : IsMatrixProductFactorizable (⊤ : SimpleGraph V)) :
    Fintype.card V % 4 = 1 := by
  classical
  obtain ⟨H, K, hHK⟩ := h
  exact card_mod_four_eq_one_of_adjMatrix_mul_eq_top
    (isMatrixProductFactorization_iff_adjMatrix_int_mul_eq.mp hHK)

/-- Maghsoudi–Miraftab–Suda complete-graph classification: on a nonempty finite vertex type `V`,
the complete graph `⊤ : SimpleGraph V` is matrix-product factorizable if and only if
`Fintype.card V % 4 = 1`. -/
theorem isMatrixProductFactorizable_top_iff {V : Type*} [Fintype V] [Nonempty V] :
    IsMatrixProductFactorizable (⊤ : SimpleGraph V) ↔ Fintype.card V % 4 = 1 :=
  ⟨IsMatrixProductFactorizable.card_mod_four_eq_one,
   isMatrixProductFactorizable_top_of_card_mod_four_eq_one⟩

/-- On `Fin n` with `0 < n`, the complete graph `⊤ : SimpleGraph (Fin n)` is matrix-product
factorizable if and only if `n % 4 = 1`. -/
theorem isMatrixProductFactorizable_top_fin_iff {n : ℕ} (hn : 0 < n) :
    IsMatrixProductFactorizable (⊤ : SimpleGraph (Fin n)) ↔ n % 4 = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa [Fintype.card_fin] using isMatrixProductFactorizable_top_iff (V := Fin n)

/-- The complete graph `K_1` (`⊤ : SimpleGraph (Fin 1)`) is matrix-product factorizable. -/
theorem isMatrixProductFactorizable_top_fin_one :
    IsMatrixProductFactorizable (⊤ : SimpleGraph (Fin 1)) :=
  (isMatrixProductFactorizable_top_fin_iff (by omega)).mpr (by omega)

/-- The complete graph `K_5` (`⊤ : SimpleGraph (Fin 5)`) is matrix-product factorizable. -/
theorem isMatrixProductFactorizable_top_fin_five :
    IsMatrixProductFactorizable (⊤ : SimpleGraph (Fin 5)) :=
  (isMatrixProductFactorizable_top_fin_iff (by omega)).mpr (by omega)

/-- The complete graph `K_3` (`⊤ : SimpleGraph (Fin 3)`) is not matrix-product factorizable. -/
theorem not_isMatrixProductFactorizable_top_fin_three :
    ¬ IsMatrixProductFactorizable (⊤ : SimpleGraph (Fin 3)) := by
  rw [isMatrixProductFactorizable_top_fin_iff (by omega)]
  omega

/-- The complete graph `K_4` (`⊤ : SimpleGraph (Fin 4)`) is not matrix-product factorizable. -/
theorem not_isMatrixProductFactorizable_top_fin_four :
    ¬ IsMatrixProductFactorizable (⊤ : SimpleGraph (Fin 4)) := by
  rw [isMatrixProductFactorizable_top_fin_iff (by omega)]
  omega

end PaperLib.SimpleGraph
