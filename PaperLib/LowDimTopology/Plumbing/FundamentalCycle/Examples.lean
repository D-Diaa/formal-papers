module

public import PaperLib.LowDimTopology.Plumbing.FundamentalCycle.Rationality
public import PaperLib.LowDimTopology.Plumbing.HirzebruchJung
public import TauCeti.LowDimTopology.Plumbing.E8

import PaperLib.LowDimTopology.Plumbing.Basic

/-!
# All-Ones Genus Formula and Concrete Plumbing Witnesses

This module evaluates the fundamental cycle, arithmetic genus, and Artin–Laufer rationality
criterion on canonical families of finite plumbing graphs `TauCeti.PlumbingGraph` and provides
sharpness and non-vacuity witnesses:

1. **Euler-characteristic and cycle-rank formulas for the all-ones cycle**:
   `χ_{K_P}(1) = |V| - |E(G)|` and `p_a(1) = 1 - |V| + |E(G)|`.
2. **Linear (`Hirzebruch–Jung`), `Aₙ`, and `E₈` plumbings**: every `linearPlumbing w` with
   `w i ≤ -2` (and hence `anPlumbing n`) has fundamental cycle `1` and is rational; `e8Plumbing`
   is connected, has exact fundamental cycle `![2, 4, 6, 5, 4, 3, 2, 3]` of self-intersection `-2`
   and arithmetic genus `0`, and is rational.
3. **Sharpness and non-vacuity witnesses**: `triangleMinusThreePlumbing` (`-3`-framed `K₃`) is
   connected and negative definite yet elliptic (`p_a(Z_P) = 1`, non-rational),
   `disconnectedMinusTwoPlumbing` witnesses sharpness of `Preconnected` for strict positivity of
   nonzero antinef cycles, and `exists_plumbing_nonvacuity_witnesses` witnesses non-vacuity and
   non-tautology of `IsAntinef`, `IsLauferStep`, and `IsRationalPlumbing`.

## Main declarations

- `TauCeti.PlumbingGraph.characteristicWeight_canonical_ones`,
  `TauCeti.PlumbingGraph.arithmeticGenus_ones`:
  Euler-characteristic and cycle-rank formulas for the all-ones cycle.
- `TauCeti.linearPlumbing_fundamentalCycle`, `TauCeti.linearPlumbing_isRationalPlumbing`,
  `TauCeti.anPlumbing_fundamentalCycle`, `TauCeti.anPlumbing_isRationalPlumbing`:
  fundamental cycle and rationality of negative-definite linear and `Aₙ` plumbings.
- `TauCeti.e8Plumbing_connected`, `TauCeti.e8FundamentalCycle`,
  `TauCeti.e8Plumbing_fundamentalCycle`, `TauCeti.e8Plumbing_isRationalPlumbing`:
  exact fundamental cycle and rationality of `TauCeti.e8Plumbing`.
- `TauCeti.triangleMinusThreePlumbing`, `TauCeti.triangleMinusThreePlumbing_not_isRationalPlumbing`,
  `TauCeti.disconnectedMinusTwoPlumbing`,
  `TauCeti.disconnectedMinusTwoPlumbing_not_forall_one_le_single`,
  `TauCeti.exists_plumbing_nonvacuity_witnesses`:
  elliptic counterexample, disconnected sharpness witness, and non-vacuity witnesses.
-/

open scoped Matrix

public section

namespace TauCeti

namespace PlumbingGraph

/-! ### Part 5: All-Ones Euler Formula, Canonical Examples, and Sharpness Witnesses -/

section OnesGenus

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- **Euler-characteristic formula for `χ_{K_P}(1)`**: on any finite plumbing graph `P`,
`χ_{K_P}(fun _ ↦ 1) = |V| - |E(G)|`. -/
theorem characteristicWeight_canonical_ones (P : PlumbingGraph V) :
    P.characteristicWeight
        ⟨P.canonicalCharacteristic, P.isCharacteristicVector_canonicalCharacteristic⟩
        (fun _ ↦ 1) =
      (Fintype.card V : ℤ) - (P.toSimpleGraph.edgeFinset.card : ℤ) := by
  have h2 := P.two_mul_characteristicWeight
    ⟨P.canonicalCharacteristic, P.isCharacteristicVector_canonicalCharacteristic⟩ (fun _ ↦ 1)
  rw [P.characteristicWeightNumerator_def, P.intersectionForm_self] at h2
  simp only [P.canonicalCharacteristic_apply, mul_one, one_pow, P.sum_ite_adj_const,
    nsmul_eq_mul] at h2
  have hdeg_sum : (∑ i : V, (P.toSimpleGraph.degree i : ℤ)) =
      2 * (P.toSimpleGraph.edgeFinset.card : ℤ) := by
    exact_mod_cast P.toSimpleGraph.sum_degrees_eq_twice_card_edges
  have hlin : (∑ v : V, (-P.weight v - 2)) + ∑ i : V, P.weight i = -2 * (Fintype.card V : ℤ) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [show ∀ v : V, (-P.weight v - 2) + P.weight v = (-2 : ℤ) from fun _ ↦ by ring,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  omega

/-- **Cycle-rank formula for `p_a(1)`**: `P.arithmeticGenus (fun _ ↦ 1) = 1 - |V| + |E(G)|`. -/
theorem arithmeticGenus_ones (P : PlumbingGraph V) :
    P.arithmeticGenus (fun _ ↦ 1) =
      1 - (Fintype.card V : ℤ) + (P.toSimpleGraph.edgeFinset.card : ℤ) := by
  rw [P.arithmeticGenus_def, P.characteristicWeight_canonical_ones]; ring

end OnesGenus

end PlumbingGraph

/-! #### Concrete Plumbings: Linear / `Aₙ`, `E₈`, `-3`-Triangle, and Disconnected Witness -/

/-- Every linear plumbing `linearPlumbing w` with `w i ≤ -2` has fundamental cycle `fun _ ↦ 1`. -/
theorem linearPlumbing_fundamentalCycle {n : ℕ} {w : Fin n → ℤ} (hw : ∀ i : Fin n, w i ≤ -2) :
    (linearPlumbing w).fundamentalCycle (linearPlumbing_isNegativeDefinite hw) = fun _ ↦ 1 := by
  rw [(linearPlumbing w).fundamentalCycle_eq_ones_iff]
  intro i; have := linearPlumbing_degree_le_two w i; have := hw i
  simp only [linearPlumbing_weight]; omega

/-- Every `Aₙ` plumbing (`n : ℕ`) has fundamental cycle `fun _ ↦ 1`. -/
@[simp]
theorem anPlumbing_fundamentalCycle (n : ℕ) :
    (anPlumbing n).fundamentalCycle (anPlumbing_isNegativeDefinite n) = fun _ ↦ 1 :=
  (PlumbingGraph.fundamentalCycle_congr (anPlumbing_def n) _ _).trans
    (linearPlumbing_fundamentalCycle fun _ ↦ le_rfl)

/-- On a nonempty linear plumbing `linearPlumbing w` (`n + 1` spheres) with `w i ≤ -2`, the
fundamental cycle has arithmetic genus `0`. -/
theorem linearPlumbing_arithmeticGenus_fundamentalCycle {n : ℕ} {w : Fin (n + 1) → ℤ}
    (hw : ∀ i : Fin (n + 1), w i ≤ -2) :
    (linearPlumbing w).arithmeticGenus
      ((linearPlumbing w).fundamentalCycle (linearPlumbing_isNegativeDefinite hw)) = 0 := by
  have hedge := (SimpleGraph.IsTree.mk (linearPlumbing_connected w (Nat.succ_pos n))
    (linearPlumbing_isAcyclic w)).card_edgeFinset
  rw [linearPlumbing_fundamentalCycle hw, (linearPlumbing w).arithmeticGenus_ones]
  omega

/-- On a nonempty `Aₙ` plumbing (`n + 1` spheres), the fundamental cycle has arithmetic
genus `0`. -/
theorem anPlumbing_arithmeticGenus_fundamentalCycle (n : ℕ) :
    (anPlumbing (n + 1)).arithmeticGenus
      ((anPlumbing (n + 1)).fundamentalCycle (anPlumbing_isNegativeDefinite (n + 1))) = 0 := by
  rw [anPlumbing_fundamentalCycle, anPlumbing_def,
    ← linearPlumbing_fundamentalCycle (w := fun _ : Fin (n + 1) ↦ -2) (fun _ ↦ le_rfl)]
  exact linearPlumbing_arithmeticGenus_fundamentalCycle fun _ ↦ le_rfl

/-- **Rationality of negative-definite linear plumbings**: every `linearPlumbing w` with
`w i ≤ -2` is a rational plumbing. -/
theorem linearPlumbing_isRationalPlumbing {n : ℕ} {w : Fin n → ℤ}
    (hw : ∀ i : Fin n, w i ≤ -2) : (linearPlumbing w).IsRationalPlumbing := by
  rcases n with _ | m
  · exact (linearPlumbing w).isRationalPlumbing_iff.mpr
      ⟨linearPlumbing_isNegativeDefinite hw, fun z hz ↦
        False.elim (hz.ne' (Subsingleton.elim 0 z).symm)⟩
  · rw [(linearPlumbing w).isRationalPlumbing_iff_arithmeticGenus_fundamentalCycle_eq_zero
      (linearPlumbing_isNegativeDefinite hw) (linearPlumbing_preconnected w)]
    exact linearPlumbing_arithmeticGenus_fundamentalCycle hw

/-- Every `Aₙ` plumbing (`n : ℕ`) is a rational plumbing. -/
theorem anPlumbing_isRationalPlumbing (n : ℕ) : (anPlumbing n).IsRationalPlumbing :=
  (anPlumbing_def n).symm ▸ linearPlumbing_isRationalPlumbing fun _ ↦ le_rfl

/-- The underlying `E₈` Dynkin tree of `e8Plumbing` is preconnected. -/
theorem e8Plumbing_preconnected : e8Plumbing.toSimpleGraph.Preconnected := by
  have hr0 : ∀ j : Fin 8, e8Plumbing.toSimpleGraph.Reachable 0 j := fun j ↦ by
    have r1 := (show e8Plumbing.toSimpleGraph.Adj 0 1 by simp).reachable
    have r2 := r1.trans (show e8Plumbing.toSimpleGraph.Adj 1 2 by simp).reachable
    have r3 := r2.trans (show e8Plumbing.toSimpleGraph.Adj 2 3 by simp).reachable
    have r4 := r3.trans (show e8Plumbing.toSimpleGraph.Adj 3 4 by simp).reachable
    have r5 := r4.trans (show e8Plumbing.toSimpleGraph.Adj 4 5 by simp).reachable
    have r6 := r5.trans (show e8Plumbing.toSimpleGraph.Adj 5 6 by simp).reachable
    have r7 := r2.trans (show e8Plumbing.toSimpleGraph.Adj 2 7 by simp).reachable
    fin_cases j
    · exact SimpleGraph.Reachable.refl 0
    · exact r1
    · exact r2
    · exact r3
    · exact r4
    · exact r5
    · exact r6
    · exact r7
  exact fun i j ↦ (hr0 i).symm.trans (hr0 j)

/-- The underlying `E₈` Dynkin tree of `e8Plumbing` is connected. -/
theorem e8Plumbing_connected : e8Plumbing.toSimpleGraph.Connected :=
  ⟨e8Plumbing_preconnected⟩

/-- The explicit root-multiplicity vector `![2, 4, 6, 5, 4, 3, 2, 3]` giving Artin's fundamental
cycle on `TauCeti.e8Plumbing`. -/
def e8FundamentalCycle : Fin 8 → ℤ := ![2, 4, 6, 5, 4, 3, 2, 3]

/-- Explicit definition of `e8FundamentalCycle`. -/
theorem e8FundamentalCycle_def : e8FundamentalCycle = ![2, 4, 6, 5, 4, 3, 2, 3] := by rfl

/-- Applying `e8Plumbing.intersectionMatrix` to `e8FundamentalCycle` produces
`![0, 0, 0, 0, 0, 0, -1, 0]`. -/
theorem e8Plumbing_mulVec_e8FundamentalCycle :
    e8Plumbing.intersectionMatrix *ᵥ e8FundamentalCycle = ![0, 0, 0, 0, 0, 0, -1, 0] := by
  funext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  fin_cases i <;> simp [e8FundamentalCycle, PlumbingGraph.intersectionMatrix_apply, e8Plumbing_adj]

/-- **Fundamental cycle of the `E₈` plumbing**: Artin's fundamental cycle on `e8Plumbing` equals
`![2, 4, 6, 5, 4, 3, 2, 3]`. -/
@[simp]
theorem e8Plumbing_fundamentalCycle :
    e8Plumbing.fundamentalCycle e8Plumbing_isNegativeDefinite = e8FundamentalCycle := by
  have hant_r : e8Plumbing.IsAntinef e8FundamentalCycle := by
    rw [e8Plumbing.isAntinef_iff_mulVec_nonpos, e8Plumbing_mulVec_e8FundamentalCycle]
    intro i; fin_cases i <;> decide
  have hle_r : e8Plumbing.fundamentalCycle e8Plumbing_isNegativeDefinite ≤ e8FundamentalCycle :=
    e8Plumbing.fundamentalCycle_le e8Plumbing_isNegativeDefinite
      (fun i ↦ by fin_cases i <;> decide) hant_r
  obtain ⟨v, hv_neg⟩ :=
    e8Plumbing_isNegativeDefinite.exists_intersectionForm_single_neg_of_isAntinef
      (e8Plumbing.fundamentalCycle_isAntinef e8Plumbing_isNegativeDefinite)
      (e8Plumbing.fundamentalCycle_ne_zero e8Plumbing_isNegativeDefinite)
  rw [e8Plumbing.intersectionForm_single_right_eq_mulVec_apply] at hv_neg
  have hZ_ant : ∀ j : Fin 8,
      (e8Plumbing.intersectionMatrix *ᵥ
        e8Plumbing.fundamentalCycle e8Plumbing_isNegativeDefinite) j ≤ 0 :=
    (e8Plumbing.isAntinef_iff_mulVec_nonpos _).mp
      (e8Plumbing.fundamentalCycle_isAntinef e8Plumbing_isNegativeDefinite)
  set Z := e8Plumbing.fundamentalCycle e8Plumbing_isNegativeDefinite
  refine le_antisymm hle_r ?_
  have hsum_neg : ∑ j : Fin 8, (e8Plumbing.intersectionMatrix *ᵥ Z) j ≤ -1 := by
    have hex := Finset.add_sum_erase Finset.univ
      (fun j ↦ (e8Plumbing.intersectionMatrix *ᵥ Z) j) (Finset.mem_univ v)
    have herase : ∑ j ∈ Finset.univ.erase v, (e8Plumbing.intersectionMatrix *ᵥ Z) j ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ hZ_ant j
    linarith
  have hexpand : ∀ j : Fin 8, (e8Plumbing.intersectionMatrix *ᵥ Z) j =
      -2 * Z j + ∑ k : Fin 8, if e8Plumbing.toSimpleGraph.Adj j k then Z k else 0 := fun j ↦ by
    rw [Matrix.mulVec, dotProduct]
    simp_rw [e8Plumbing.intersectionMatrix_apply, e8Plumbing_weight, add_mul,
      Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  have h0 := hZ_ant 0; rw [hexpand 0, Fin.sum_univ_eight] at h0; simp [e8Plumbing_adj] at h0
  have h1 := hZ_ant 1; rw [hexpand 1, Fin.sum_univ_eight] at h1; simp [e8Plumbing_adj] at h1
  have h2 := hZ_ant 2; rw [hexpand 2, Fin.sum_univ_eight] at h2; simp [e8Plumbing_adj] at h2
  have h3 := hZ_ant 3; rw [hexpand 3, Fin.sum_univ_eight] at h3; simp [e8Plumbing_adj] at h3
  have h4 := hZ_ant 4; rw [hexpand 4, Fin.sum_univ_eight] at h4; simp [e8Plumbing_adj] at h4
  have h5 := hZ_ant 5; rw [hexpand 5, Fin.sum_univ_eight] at h5; simp [e8Plumbing_adj] at h5
  have h6 := hZ_ant 6; rw [hexpand 6, Fin.sum_univ_eight] at h6; simp [e8Plumbing_adj] at h6
  have h7 := hZ_ant 7; rw [hexpand 7, Fin.sum_univ_eight] at h7; simp [e8Plumbing_adj] at h7
  rw [Fin.sum_univ_eight] at hsum_neg
  simp only [hexpand, Fin.sum_univ_eight, e8Plumbing_adj] at hsum_neg; simp at hsum_neg
  intro i; fin_cases i <;> simp [e8FundamentalCycle] <;> omega

/-- The self-intersection of `e8FundamentalCycle` on `e8Plumbing` equals `-2`. -/
@[simp]
theorem e8Plumbing_intersectionForm_e8FundamentalCycle_self :
    e8Plumbing.intersectionForm e8FundamentalCycle e8FundamentalCycle = -2 := by
  rw [← e8Plumbing.sum_intersectionMatrix_mulVec_mul e8FundamentalCycle e8FundamentalCycle,
    e8Plumbing_mulVec_e8FundamentalCycle, Fin.sum_univ_eight]; decide

/-- The arithmetic genus of `e8FundamentalCycle` on `e8Plumbing` equals `0`. -/
@[simp]
theorem e8Plumbing_arithmeticGenus_e8FundamentalCycle :
    e8Plumbing.arithmeticGenus e8FundamentalCycle = 0 := by
  have h2 := e8Plumbing.two_mul_arithmeticGenus e8FundamentalCycle
  rw [e8Plumbing_intersectionForm_e8FundamentalCycle_self] at h2
  have hcan : ∑ v : Fin 8, e8Plumbing.canonicalCharacteristic v * e8FundamentalCycle v = 0 :=
    Finset.sum_eq_zero fun v _ ↦ by simp [PlumbingGraph.canonicalCharacteristic_apply]
  rw [hcan] at h2; omega

/-- The fundamental cycle of `e8Plumbing` has arithmetic genus `0`. -/
theorem e8Plumbing_arithmeticGenus_fundamentalCycle :
    e8Plumbing.arithmeticGenus (e8Plumbing.fundamentalCycle e8Plumbing_isNegativeDefinite) = 0 := by
  rw [e8Plumbing_fundamentalCycle, e8Plumbing_arithmeticGenus_e8FundamentalCycle]

/-- **Rationality of the `E₈` plumbing**: `e8Plumbing` is a rational plumbing. -/
theorem e8Plumbing_isRationalPlumbing : e8Plumbing.IsRationalPlumbing :=
  (e8Plumbing.isRationalPlumbing_iff_arithmeticGenus_fundamentalCycle_eq_zero
    e8Plumbing_isNegativeDefinite e8Plumbing_preconnected).mpr
    e8Plumbing_arithmeticGenus_fundamentalCycle

/-- The `-3`-framed complete triangle plumbing `K₃` on `Fin 3`: a connected negative-definite
non-rational plumbing whose fundamental cycle `(1, 1, 1)` has arithmetic genus `1`. -/
def triangleMinusThreePlumbing : PlumbingGraph (Fin 3) where
  toSimpleGraph := ⊤
  decidableAdj := inferInstance
  weight := fun _ ↦ -3

/-- Structural definition of `triangleMinusThreePlumbing`. -/
theorem triangleMinusThreePlumbing_def :
    triangleMinusThreePlumbing = ⟨⊤, inferInstance, fun _ ↦ -3⟩ := by rfl

/-- Every vertex of `triangleMinusThreePlumbing` has framing `-3`. -/
@[simp, grind =]
theorem triangleMinusThreePlumbing_weight (i : Fin 3) :
    triangleMinusThreePlumbing.weight i = -3 := by rfl

/-- Distinct vertices of `triangleMinusThreePlumbing` are adjacent (complete graph `K₃`). -/
@[simp, grind =]
theorem triangleMinusThreePlumbing_adj (i j : Fin 3) :
    triangleMinusThreePlumbing.toSimpleGraph.Adj i j ↔ i ≠ j := SimpleGraph.top_adj i j

/-- `triangleMinusThreePlumbing` is preconnected. -/
theorem triangleMinusThreePlumbing_preconnected :
    triangleMinusThreePlumbing.toSimpleGraph.Preconnected :=
  SimpleGraph.connected_top.preconnected

/-- `triangleMinusThreePlumbing` is connected. -/
theorem triangleMinusThreePlumbing_connected :
    triangleMinusThreePlumbing.toSimpleGraph.Connected :=
  ⟨triangleMinusThreePlumbing_preconnected⟩

private lemma triangleMinusThreePlumbing_degree (i : Fin 3) :
    triangleMinusThreePlumbing.toSimpleGraph.degree i = 2 := by
  fin_cases i <;> decide

/-- `triangleMinusThreePlumbing` is negative definite. -/
theorem triangleMinusThreePlumbing_isNegativeDefinite :
    triangleMinusThreePlumbing.IsNegativeDefinite :=
  triangleMinusThreePlumbing.isNegativeDefinite_of_degree_le_neg_weight_of_preconnected
    triangleMinusThreePlumbing_preconnected
    (fun i ↦ by rw [triangleMinusThreePlumbing_degree i, triangleMinusThreePlumbing_weight]; decide)
    ⟨0, by rw [triangleMinusThreePlumbing_degree 0, triangleMinusThreePlumbing_weight]; decide⟩

/-- The fundamental cycle of `triangleMinusThreePlumbing` is the all-ones vector `fun _ ↦ 1`. -/
@[simp]
theorem triangleMinusThreePlumbing_fundamentalCycle :
    triangleMinusThreePlumbing.fundamentalCycle triangleMinusThreePlumbing_isNegativeDefinite =
      fun _ ↦ 1 := by
  rw [triangleMinusThreePlumbing.fundamentalCycle_eq_ones_iff]
  intro i; rw [triangleMinusThreePlumbing_degree i, triangleMinusThreePlumbing_weight]; decide

/-- The fundamental cycle of `triangleMinusThreePlumbing` has arithmetic genus `1` (elliptic). -/
theorem triangleMinusThreePlumbing_arithmeticGenus_fundamentalCycle :
    triangleMinusThreePlumbing.arithmeticGenus
      (triangleMinusThreePlumbing.fundamentalCycle
        triangleMinusThreePlumbing_isNegativeDefinite) = 1 := by
  rw [triangleMinusThreePlumbing_fundamentalCycle, triangleMinusThreePlumbing.arithmeticGenus_ones,
    Fintype.card_fin]
  have hedge : triangleMinusThreePlumbing.toSimpleGraph.edgeFinset.card = 3 := by decide
  rw [hedge]; norm_num

/-- **Non-rationality of the `-3`-framed `K₃` plumbing**: `triangleMinusThreePlumbing` is negative
definite and connected, yet not a rational plumbing. -/
theorem triangleMinusThreePlumbing_not_isRationalPlumbing :
    ¬ triangleMinusThreePlumbing.IsRationalPlumbing := by
  rw [triangleMinusThreePlumbing.isRationalPlumbing_iff_arithmeticGenus_fundamentalCycle_eq_zero
    triangleMinusThreePlumbing_isNegativeDefinite triangleMinusThreePlumbing_preconnected,
    triangleMinusThreePlumbing_arithmeticGenus_fundamentalCycle]; decide

/-- Two non-adjacent `-2`-framed spheres on `Fin 2` (`⊥` graph): a disconnected negative-definite
plumbing witnessing sharpness of `Preconnected` for strict positivity of positive antinef cycles. -/
def disconnectedMinusTwoPlumbing : PlumbingGraph (Fin 2) where
  toSimpleGraph := ⊥
  decidableAdj := inferInstance
  weight := fun _ ↦ -2

/-- Structural definition of `disconnectedMinusTwoPlumbing`. -/
theorem disconnectedMinusTwoPlumbing_def :
    disconnectedMinusTwoPlumbing = ⟨⊥, inferInstance, fun _ ↦ -2⟩ := by rfl

/-- Every vertex of `disconnectedMinusTwoPlumbing` has framing `-2`. -/
@[simp, grind =]
theorem disconnectedMinusTwoPlumbing_weight (i : Fin 2) :
    disconnectedMinusTwoPlumbing.weight i = -2 := by rfl

/-- No two vertices of `disconnectedMinusTwoPlumbing` are adjacent. -/
@[simp]
theorem disconnectedMinusTwoPlumbing_adj (i j : Fin 2) :
    ¬ disconnectedMinusTwoPlumbing.toSimpleGraph.Adj i j := by simp [disconnectedMinusTwoPlumbing]

/-- `disconnectedMinusTwoPlumbing` is negative definite. -/
theorem disconnectedMinusTwoPlumbing_isNegativeDefinite :
    disconnectedMinusTwoPlumbing.IsNegativeDefinite := by
  refine disconnectedMinusTwoPlumbing.isNegativeDefinite_of_isAcyclic_of_degree_le_neg_weight
    SimpleGraph.isAcyclic_bot (fun i ↦ ?_) (fun _ ↦ le_rfl)
  have hdeg : disconnectedMinusTwoPlumbing.toSimpleGraph.degree i = 0 :=
    SimpleGraph.IsRegularOfDegree.bot i
  rw [hdeg, disconnectedMinusTwoPlumbing_weight]; decide

/-- **Sharpness of `Preconnected`**: on `disconnectedMinusTwoPlumbing`, `Pi.single 0 1` satisfies
`0 < z` and `IsAntinef z`, yet vanishes at vertex `1`. -/
theorem disconnectedMinusTwoPlumbing_not_forall_one_le_single :
    0 < (Pi.single (0 : Fin 2) (1 : ℤ) : Fin 2 → ℤ) ∧
      disconnectedMinusTwoPlumbing.IsAntinef (Pi.single (0 : Fin 2) (1 : ℤ)) ∧
      ¬ ∀ v : Fin 2, 1 ≤ (Pi.single (0 : Fin 2) (1 : ℤ) : Fin 2 → ℤ) v := by
  refine ⟨Pi.single_pos.mpr zero_lt_one, ?_, fun hall ↦ by have h1 := hall 1; simp at h1⟩
  rw [disconnectedMinusTwoPlumbing.isAntinef_iff]
  intro v; rw [PlumbingGraph.intersectionForm_single]
  fin_cases v <;> simp [PlumbingGraph.intersectionMatrix_apply, disconnectedMinusTwoPlumbing_adj]

/-- Non-vacuity and non-tautology witnesses on `Fin 2` for `PlumbingGraph.IsAntinef` and
`PlumbingGraph.IsLauferStep`, and on `Fin 3` for `PlumbingGraph.IsRationalPlumbing`. -/
theorem exists_plumbing_nonvacuity_witnesses :
    (∃ z : Fin 2 → ℤ, 0 < z ∧ a2Plumbing.IsAntinef z) ∧
      (∃ w : Fin 2 → ℤ, 0 < w ∧ ¬ a2Plumbing.IsAntinef w) ∧
      (∃ z z' : Fin 2 → ℤ, a2Plumbing.IsLauferStep z z') ∧
      (∃ z z' : Fin 2 → ℤ, ¬ a2Plumbing.IsLauferStep z z') ∧
      (∃ P : PlumbingGraph (Fin 3), P.IsNegativeDefinite ∧ P.IsRationalPlumbing) ∧
      ∃ Q : PlumbingGraph (Fin 3), Q.IsNegativeDefinite ∧ ¬ Q.IsRationalPlumbing := by
  have ha2 : a2Plumbing.IsNegativeDefinite :=
    anPlumbing_two_eq_a2Plumbing ▸ anPlumbing_isNegativeDefinite 2
  refine ⟨⟨a2Plumbing.fundamentalCycle ha2,
      a2Plumbing.fundamentalCycle_pos ha2,
      a2Plumbing.fundamentalCycle_isAntinef ha2⟩,
    ⟨Pi.single 1 1, Pi.single_pos.mpr zero_lt_one, ?_⟩,
    ⟨Pi.single 1 1, Pi.single 1 1 + Pi.single 0 1,
      (a2Plumbing.isLauferStep_iff _ _).mpr ⟨0, ?_, rfl⟩⟩,
    ⟨0, 0, (a2Plumbing.isAntinef_iff_forall_not_isLauferStep 0).mp
      (PlumbingGraph.IsAntinef.zero a2Plumbing) 0⟩,
    ⟨anPlumbing 3, anPlumbing_isNegativeDefinite 3, anPlumbing_isRationalPlumbing 3⟩,
    ⟨triangleMinusThreePlumbing, triangleMinusThreePlumbing_isNegativeDefinite,
      triangleMinusThreePlumbing_not_isRationalPlumbing⟩⟩
  · rw [a2Plumbing.isAntinef_iff]; intro hant; have h0 := hant 0
    rw [PlumbingGraph.intersectionForm_single, a2Plumbing_intersectionMatrix] at h0
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one] at h0
  · rw [PlumbingGraph.intersectionForm_single, a2Plumbing_intersectionMatrix]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]

end TauCeti
