module

public import PaperLib.Combinatorics.SimpleGraph.Centrality.Basic
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Perron Eigenvector Centrality and Spectral Network Stability

This module defines Perron eigenvector centrality (`SimpleGraph.eigenvectorCentrality`) on finite
simple graphs, proves its spectral and uniqueness properties on connected nontrivial graphs
(`SimpleGraph.Connected.eigenvectorCentrality_spec`,
`SimpleGraph.Connected.eq_eigenvectorCentrality_of_pos_mulVec`,
`SimpleGraph.eigenvectorCentrality_top`),
formulates the open eigenvector centrality stability conjectures
(`SimpleGraph.EigenvectorCentralityStabilityConjecture`,
`SimpleGraph.ConnectedEigenvectorCentralityStabilityConjecture`), and proves the unconditional
asymptotic pairwise stability and sharpness results for the complete graph, empty graph, and the
three-vertex graph `K₂ + K₁`.

## Main declarations

* **Eigenvector centrality**: `SimpleGraph.eigenvectorCentrality`,
  `SimpleGraph.eigenvectorCentrality_bot`, `SimpleGraph.eigenvectorCentrality_nonneg`,
  `SimpleGraph.Connected.eigenvectorCentrality_spec`,
  `SimpleGraph.Connected.eq_eigenvectorCentrality_of_pos_mulVec`,
  `SimpleGraph.eigenvectorCentrality_top`.
* **Stability conjectures**: `SimpleGraph.EigenvectorCentralityStabilityConjecture`,
  `SimpleGraph.eigenvectorCentralityStabilityConjecture_def`,
  `SimpleGraph.eigenvectorCentralityStabilityConjecture_iff`,
  `SimpleGraph.ConnectedEigenvectorCentralityStabilityConjecture`,
  `SimpleGraph.connectedEigenvectorCentralityStabilityConjecture_def`,
  `SimpleGraph.connectedEigenvectorCentralityStabilityConjecture_iff`.
* **Unconditional stability and sharpness**:
  `SimpleGraph.isAsymptoticallyPairwiseStable_top_eigenvectorCentrality`,
  `SimpleGraph.not_isAsymptoticallyPairwiseStable_bot_eigenvectorCentrality`,
  `SimpleGraph.exists_disconnected_isAsymptoticallyPairwiseStable_eigenvectorCentrality_fin_three`
  (sharpness on three vertices).

## References

* P. Bonacich, *Factoring and weighting approaches to status scores and clique identification*,
  J. Math. Sociol. 2 (1972), 113–120.
* P. Bonacich, *Power and centrality: A family of measures*, Amer. J. Sociol. 92 (1987),
  1170–1182.
* M. O. Jackson and A. Wolinsky, *A strategic model of social and economic networks*, J. Econom.
  Theory 71 (1996), 44–74.

This formalization relies only on standard Lean axioms.
-/

public section

namespace SimpleGraph

open scoped Matrix

/-! ### 1. Perron Eigenvector Centrality -/

section EigenvectorCentrality

variable {V : Type*} [Fintype V]

private lemma connected_pos_unit_eigenvector_unique {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {v w : V → ℝ} (hv : ∀ i, 0 < v i) (hv1 : v ⬝ᵥ v = 1)
    (hAv : G.adjMatrix ℝ *ᵥ v = G.adjSpectralRadius • v)
    (hw : ∀ i, 0 < w i) (hw1 : w ⬝ᵥ w = 1)
    (hAw : G.adjMatrix ℝ *ᵥ w = G.adjSpectralRadius • w) : w = v := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · ext i
    have h1 : v i * v i = 1 := by
      simpa [dotProduct, Fintype.sum_subsingleton _ i] using hv1
    have h2 : w i * w i = 1 := by
      simpa [dotProduct, Fintype.sum_subsingleton _ i] using hw1
    nlinarith [hv i, hw i]
  · obtain ⟨c, hc_pos, hwc⟩ := hG.isIrreducible_adjMatrix.exists_pos_eq_smul_of_mulVec_eq_smul
      hv hAv (fun i ↦ (hw i).le) (fun h0 ↦ by simp [h0] at hw1) hAw
    have hc_sq : c * c = 1 := by
      simpa [hwc, dotProduct_smul, smul_dotProduct, hv1] using hw1
    have hc1 : c = 1 := by nlinarith
    rw [hwc, hc1, one_smul]

private noncomputable def componentPerronVec (G : SimpleGraph V) (C : G.ConnectedComponent) :
    C → ℝ :=
  let _ := Classical.propDecidable
  (C.connected_toSimpleGraph.exists_pos_unit_eigenvector_adjSpectralRadius).choose

private lemma componentPerronVec_spec (G : SimpleGraph V) (C : G.ConnectedComponent) :
    let _ := Classical.propDecidable
    (∀ x : C, 0 < componentPerronVec G C x) ∧
      componentPerronVec G C ⬝ᵥ componentPerronVec G C = 1 ∧
      C.toSimpleGraph.adjMatrix ℝ *ᵥ componentPerronVec G C =
        C.toSimpleGraph.adjSpectralRadius • componentPerronVec G C :=
  let _ := Classical.propDecidable
  (C.connected_toSimpleGraph.exists_pos_unit_eigenvector_adjSpectralRadius).choose_spec

private noncomputable def rawEigenvectorCentrality (G : SimpleGraph V) (i : V) : ℝ :=
  let _ := Classical.propDecidable
  let C := G.connectedComponentMk i
  if C.toSimpleGraph.adjSpectralRadius = G.adjSpectralRadius then
    (∑ x : C, componentPerronVec G C x) *
      componentPerronVec G C ⟨i, ConnectedComponent.connectedComponentMk_mem⟩
  else 0

/-- **Eigenvector centrality** (Bonacich 1972, 1987): `0` on the empty graph `⊥`, and otherwise
the canonical `ℓ₂`-normalized nonnegative principal eigenvector of `G.adjMatrix ℝ` assigning each
maximum-spectral-radius connected component `C` its unique positive unit Perron eigenvector
weighted by its `ℓ₁` sum `∑_{x ∈ C} w_C(x)`. On every connected nontrivial graph, this equals the
unique strictly positive `ℓ₂`-unit Perron eigenvector of `G.adjMatrix ℝ`. -/
noncomputable def eigenvectorCentrality (G : SimpleGraph V) (i : V) : ℝ :=
  let _ := Classical.propDecidable
  if G = ⊥ then 0
  else
    let raw := rawEigenvectorCentrality G
    raw i / Real.sqrt (raw ⬝ᵥ raw)

/-- Eigenvector centrality on `⊥` is identically `0`. -/
@[simp, grind =]
theorem eigenvectorCentrality_bot (i : V) : (⊥ : SimpleGraph V).eigenvectorCentrality i = 0 := by
  classical simp [eigenvectorCentrality]

/-- Nonnegativity of eigenvector centrality. -/
theorem eigenvectorCentrality_nonneg (G : SimpleGraph V) (i : V) :
    0 ≤ G.eigenvectorCentrality i := by
  classical
  dsimp only [eigenvectorCentrality]; split_ifs
  · exact le_rfl
  · refine div_nonneg ?_ (Real.sqrt_nonneg _)
    dsimp only [rawEigenvectorCentrality]; split_ifs
    · have hpos := (componentPerronVec_spec G (G.connectedComponentMk i)).1
      exact mul_nonneg (Finset.sum_nonneg fun x _ ↦ (hpos x).le) (hpos _).le
    · exact le_rfl

/-- On any connected nontrivial finite simple graph `G`, `G.eigenvectorCentrality` is the unique
strictly positive `ℓ₂`-unit eigenvector of `G.adjMatrix ℝ` for `G.adjSpectralRadius`. -/
theorem Connected.eigenvectorCentrality_spec [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    (∀ i : V, 0 < G.eigenvectorCentrality i) ∧
      G.eigenvectorCentrality ⬝ᵥ G.eigenvectorCentrality = 1 ∧
      G.adjMatrix ℝ *ᵥ G.eigenvectorCentrality =
        G.adjSpectralRadius • G.eigenvectorCentrality := by
  classical
  have hne_bot : G ≠ ⊥ := by
    rintro rfl
    obtain ⟨u, v, huv⟩ := ‹Nontrivial V›
    exact huv (reachable_bot.mp (hG u v))
  have _ : Subsingleton G.ConnectedComponent :=
    hG.preconnected.subsingleton_connectedComponent
  obtain ⟨v₀⟩ := hG.nonempty
  let C₀ := G.connectedComponentMk v₀
  have hC₀_eq : ∀ i : V, G.connectedComponentMk i = C₀ := fun i ↦ Subsingleton.elim _ _
  let e : C₀.toSimpleGraph ≃g G :=
    { toFun := Subtype.val
      invFun := fun i ↦ ⟨i, (ConnectedComponent.mem_supp_iff _ _).mpr (hC₀_eq i)⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by intro a b; rfl }
  have hrad_C₀ : C₀.toSimpleGraph.adjSpectralRadius = G.adjSpectralRadius :=
    e.adjSpectralRadius_eq
  let wC := componentPerronVec G C₀
  obtain ⟨hw_pos, hw_unit, hw_eig⟩ := componentPerronVec_spec G C₀
  let S : ℝ := ∑ x : C₀, wC x
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun x _ ↦ hw_pos x) ⟨⟨v₀, rfl⟩, Finset.mem_univ _⟩
  let u : V → ℝ := fun i ↦ wC (e.symm i)
  have hraw_eq : rawEigenvectorCentrality G = S • u := by
    ext i
    have haux : ∀ (C : G.ConnectedComponent) (hC : C = C₀) (hmem : i ∈ C),
        (let _ := Classical.propDecidable
        if C.toSimpleGraph.adjSpectralRadius = G.adjSpectralRadius then
          (∑ x : C, componentPerronVec G C x) * componentPerronVec G C ⟨i, hmem⟩
        else 0) = S * u i := by
      rintro _ rfl hmem
      have hr : C₀.toSimpleGraph.adjSpectralRadius =
          @adjSpectralRadius V _ G (fun a b ↦ Classical.propDecidable (G.Adj a b)) :=
        hrad_C₀.trans (adjSpectralRadius_congr _ _)
      exact ite_eq_left_iff.mpr fun h ↦ absurd hr h
    exact haux (G.connectedComponentMk i) (hC₀_eq i)
      ConnectedComponent.connectedComponentMk_mem
  have hu_unit : u ⬝ᵥ u = 1 := by
    have hsum := Equiv.sum_comp e.symm.toEquiv (fun x : C₀ ↦ wC x * wC x)
    exact hsum.trans hw_unit
  have hu_eig : G.adjMatrix ℝ *ᵥ u = G.adjSpectralRadius • u := by
    ext i
    have hrow := congrFun hw_eig (e.symm i)
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow ⊢
    rw [← hrad_C₀, ← hrow]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
      (Equiv.sum_comp e.symm.toEquiv
        (fun x : C₀ ↦ C₀.toSimpleGraph.adjMatrix ℝ (e.symm i) x * wC x))
    congr 1; simp only [adjMatrix_apply]
    have hadj : G.Adj i j ↔ C₀.toSimpleGraph.Adj (e.symm i) (e.symm j) :=
      (e.symm.map_rel_iff (a := i) (b := j)).symm
    simp [hadj]
  have hsqrt : Real.sqrt (rawEigenvectorCentrality G ⬝ᵥ rawEigenvectorCentrality G) = S := by
    rw [hraw_eq, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hu_unit, mul_one,
      ← sq, Real.sqrt_sq hS_pos.le]
  have heig_eq : G.eigenvectorCentrality = u := by
    ext i; dsimp only [eigenvectorCentrality]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_bot, hsqrt, hraw_eq,
      Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hS_pos.ne']
  rw [heig_eq]
  exact ⟨fun i ↦ hw_pos (e.symm i), hu_unit, hu_eig⟩

/-- **Uniqueness characterization of eigenvector centrality on connected nontrivial graphs**: any
strictly positive `ℓ₂`-unit eigenvector of `G.adjMatrix ℝ` equals `G.eigenvectorCentrality`. -/
theorem Connected.eq_eigenvectorCentrality_of_pos_mulVec [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {w : V → ℝ} {r : ℝ}
    (hw : ∀ i, 0 < w i) (hw1 : w ⬝ᵥ w = 1) (hAw : G.adjMatrix ℝ *ᵥ w = r • w) :
    w = G.eigenvectorCentrality := by
  have hr := hG.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul (fun i ↦ (hw i).le)
    (fun h0 ↦ by simp [h0] at hw1) hAw
  obtain ⟨hv, hv1, hAv⟩ := hG.eigenvectorCentrality_spec
  exact connected_pos_unit_eigenvector_unique hG hv hv1 hAv hw hw1 (hr ▸ hAw)

/-- On any nontrivial finite vertex type, eigenvector centrality on `⊤` equals
`(Real.sqrt (Fintype.card V))⁻¹` at every vertex. -/
@[simp, grind =]
theorem eigenvectorCentrality_top [Nontrivial V] (i : V) :
    (⊤ : SimpleGraph V).eigenvectorCentrality i = (Real.sqrt (Fintype.card V))⁻¹ := by
  classical
  let c : ℝ := (Real.sqrt (Fintype.card V))⁻¹
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let w : V → ℝ := fun _ ↦ c
  have hw1 : w ⬝ᵥ w = 1 := by
    simp only [w, dotProduct, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c, ← mul_inv,
      Real.mul_self_sqrt hcard_pos.le]
    exact mul_inv_cancel₀ hcard_pos.ne'
  have hAw : (⊤ : SimpleGraph V).adjMatrix ℝ *ᵥ w = (((Fintype.card V : ℝ) - 1) • w) := by
    ext j
    simp only [Matrix.mulVec, dotProduct, w, Pi.smul_apply, smul_eq_mul, adjMatrix_apply, top_adj]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, zero_add]
    have hsum : (∑ x ∈ Finset.univ.erase j, (if j ≠ x then (1 : ℝ) else 0) * c) =
        ∑ _x ∈ Finset.univ.erase j, c :=
      Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.ne_of_mem_erase hx).symm]
    rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  exact (congrFun (connected_top.eq_eigenvectorCentrality_of_pos_mulVec
    (fun _ ↦ inv_pos.mpr (Real.sqrt_pos.mpr hcard_pos)) hw1 hAw) i).symm

end EigenvectorCentrality

/-! ### 2. Open Stability Conjectures and Unconditional Sharpness Theorems -/

section StabilityConjecturesAndSharpness

/-- **Eigenvector centrality stability conjecture**: for every `n ≥ 4`, the unique asymptotically
pairwise stable network under Perron eigenvector centrality is the complete graph `⊤`. -/
def EigenvectorCentralityStabilityConjecture : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (G : SimpleGraph (Fin n)),
    G.IsAsymptoticallyPairwiseStable (fun i H ↦ H.eigenvectorCentrality i) ↔ G = ⊤

/-- Definitional expansion of `SimpleGraph.EigenvectorCentralityStabilityConjecture`. -/
theorem eigenvectorCentralityStabilityConjecture_def :
    EigenvectorCentralityStabilityConjecture =
      (∀ (n : ℕ), 4 ≤ n → ∀ (G : SimpleGraph (Fin n)),
        G.IsAsymptoticallyPairwiseStable (fun i H ↦ H.eigenvectorCentrality i) ↔ G = ⊤) := by
  rfl

/-- Logical characterization of `SimpleGraph.EigenvectorCentralityStabilityConjecture`. -/
@[simp, grind =]
theorem eigenvectorCentralityStabilityConjecture_iff :
    EigenvectorCentralityStabilityConjecture ↔
      ∀ (n : ℕ), 4 ≤ n → ∀ (G : SimpleGraph (Fin n)),
        G.IsAsymptoticallyPairwiseStable (fun i H ↦ H.eigenvectorCentrality i) ↔ G = ⊤ := by
  rw [eigenvectorCentralityStabilityConjecture_def]

/-- **Connected eigenvector centrality stability conjecture**: for every `n ≥ 2`, the unique
connected asymptotically pairwise stable network under Perron eigenvector centrality is `⊤`. -/
def ConnectedEigenvectorCentralityStabilityConjecture : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (G : SimpleGraph (Fin n)), G.Connected →
    (G.IsAsymptoticallyPairwiseStable (fun i H ↦ H.eigenvectorCentrality i) ↔ G = ⊤)

/-- Definitional expansion of `SimpleGraph.ConnectedEigenvectorCentralityStabilityConjecture`. -/
theorem connectedEigenvectorCentralityStabilityConjecture_def :
    ConnectedEigenvectorCentralityStabilityConjecture =
      (∀ (n : ℕ), 2 ≤ n → ∀ (G : SimpleGraph (Fin n)), G.Connected →
        (G.IsAsymptoticallyPairwiseStable (fun i H ↦ H.eigenvectorCentrality i) ↔ G = ⊤)) := by
  rfl

/-- Logical characterization of
`SimpleGraph.ConnectedEigenvectorCentralityStabilityConjecture`. -/
@[simp, grind =]
theorem connectedEigenvectorCentralityStabilityConjecture_iff :
    ConnectedEigenvectorCentralityStabilityConjecture ↔
      ∀ (n : ℕ), 2 ≤ n → ∀ (G : SimpleGraph (Fin n)), G.Connected →
        (G.IsAsymptoticallyPairwiseStable (fun i H ↦ H.eigenvectorCentrality i) ↔ G = ⊤) := by
  rw [connectedEigenvectorCentralityStabilityConjecture_def]

private lemma bot_insertEdge_adj_iff {V : Type*} {i j u v : V} (hij : i ≠ j) :
    ((⊥ : SimpleGraph V).insertEdge i j).Adj u v ↔
      (u = i ∧ v = j) ∨ (u = j ∧ v = i) := by
  simp only [insertEdge_adj, bot_adj, false_or, Sym2.eq_iff]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨?_, h⟩⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hij; exact hij.symm]

private lemma reachable_bot_insertEdge_mem {V : Type*} {i j u v : V} (hij : i ≠ j)
    (hr : ((⊥ : SimpleGraph V).insertEdge i j).Reachable u v) (hu : u = i ∨ u = j) :
    v = i ∨ v = j := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact hu
  | @cons a b _ hab _ ih =>
    rcases (bot_insertEdge_adj_iff hij).mp hab with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ih (Or.inr rfl)
    · exact ih (Or.inl rfl)

private lemma bot_insertEdge_mulVec {V : Type*} [Fintype V] [DecidableEq V] {i j : V}
    (hij : i ≠ j) [DecidableRel ((⊥ : SimpleGraph V).insertEdge i j).Adj] (x : V → ℝ)
    (u : V) :
    (((⊥ : SimpleGraph V).insertEdge i j).adjMatrix ℝ *ᵥ x) u =
      if u = i then x j else if u = j then x i else 0 := by
  simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, bot_insertEdge_adj_iff hij]
  by_cases hui : u = i
  · subst hui; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj, hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  · by_cases huj : u = j
    · subst huj
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hui,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_single i]
      · simp
      · intro b _ hbi; simp [hbi, hij.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hui,
        ite_eq_right_iff.mpr fun h ↦ absurd h huj]
      exact Finset.sum_eq_zero fun b _ ↦ by simp [hui, huj]

private lemma bot_insertEdge_adjSpectralRadius {V : Type*} [Fintype V] {i j : V}
    (hij : i ≠ j) [DecidableRel ((⊥ : SimpleGraph V).insertEdge i j).Adj] :
    ((⊥ : SimpleGraph V).insertEdge i j).adjSpectralRadius = 1 := by
  classical
  have : Nonempty V := ⟨i⟩
  let G := (⊥ : SimpleGraph V).insertEdge i j
  let v : V → ℝ := fun u ↦ if u = i ∨ u = j then 1 else 0
  have hv_ne : v ≠ 0 := fun h0 ↦ by have h := congrFun h0 i; simp [v] at h
  have hAv : G.adjMatrix ℝ *ᵥ v = (1 : ℝ) • v := by
    ext u; rw [bot_insertEdge_mulVec hij]; simp only [v, Pi.smul_apply, smul_eq_mul, one_mul]
    split_ifs <;> simp_all
  have hle : 1 ≤ G.adjSpectralRadius :=
    G.le_adjSpectralRadius_of_dotProduct_mulVec hv_ne (by rw [hAv, one_smul, one_mul])
  obtain ⟨w, -, hw1, hw_eig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hray : w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) = 2 * (w i * w j) := by
    have hmul : ∀ u : V, (G.adjMatrix ℝ *ᵥ w) u =
        if u = i then w j else if u = j then w i else 0 :=
      bot_insertEdge_mulVec hij w
    simp only [dotProduct]; simp_rw [hmul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hj]
    have hrest : ∑ u ∈ (Finset.univ.erase i).erase j,
        w u * (if u = i then w j else if u = j then w i else 0) = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by
        simp [(Finset.mem_erase.mp hu).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      ite_eq_right_iff.mpr fun h ↦ absurd h hij.symm,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hrest, add_zero]; ring
  have hpair : w i * w i + w j * w j ≤ w ⬝ᵥ w := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i, j} : Finset V))
      fun u _ _ ↦ mul_self_nonneg (w u)
    rwa [Finset.sum_pair hij] at h
  have heq_r : w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) = G.adjSpectralRadius := by
    rw [hw_eig, dotProduct_smul, smul_eq_mul, hw1, mul_one]
  exact le_antisymm (by nlinarith [sq_nonneg (w i - w j)]) hle

private lemma bot_insertEdge_comp_adjSpectralRadius {V : Type*} [Fintype V] {i j : V}
    (hij : i ≠ j) :
    let _ := Classical.propDecidable
    (((⊥ : SimpleGraph V).insertEdge i j).connectedComponentMk
      i).toSimpleGraph.adjSpectralRadius = 1 := by
  classical
  let G := (⊥ : SimpleGraph V).insertEdge i j
  have hadj_ij : G.Adj i j := (⊥ : SimpleGraph V).insertEdge_adj_self hij
  let e : (G.connectedComponentMk i).toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 2)) :=
    { toFun := fun u ↦ if u.1 = i then 0 else 1
      invFun := fun k ↦ if k = 0 then ⟨i, ConnectedComponent.connectedComponentMk_mem⟩
        else ⟨j, (ConnectedComponent.mem_supp_iff _ _).mpr
          (ConnectedComponent.sound hadj_ij.symm.reachable)⟩
      left_inv := fun ⟨u, hu⟩ ↦ by
        rcases reachable_bot_insertEdge_mem hij
          (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hu).symm)
          (Or.inl rfl) with rfl | rfl <;> simp [hij.symm]
      right_inv := fun k ↦ by fin_cases k <;> simp [hij.symm]
      map_rel_iff' := by
        intro ⟨a, ha⟩ ⟨b, hb⟩
        rcases reachable_bot_insertEdge_mem hij
          (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp ha).symm)
          (Or.inl rfl) with rfl | rfl <;>
        rcases reachable_bot_insertEdge_mem hij
          (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hb).symm)
          (Or.inl rfl) with rfl | rfl <;>
          simp [ConnectedComponent.toSimpleGraph_adj, G, hij, hij.symm] }
  dsimp only
  rw [e.adjSpectralRadius_eq, adjSpectralRadius_top_fin_two]

private lemma bot_insertEdge_eigenvectorCentrality_pos {V : Type*} [Fintype V] {i j : V}
    (hij : i ≠ j) :
    0 < ((⊥ : SimpleGraph V).insertEdge i j).eigenvectorCentrality i := by
  classical
  let G := (⊥ : SimpleGraph V).insertEdge i j
  have hG_ne_bot : G ≠ ⊥ := fun hbot ↦ by
    have hadj : G.Adj i j := (⊥ : SimpleGraph V).insertEdge_adj_self hij
    rw [hbot] at hadj; exact hadj
  have hrad_eq : (G.connectedComponentMk i).toSimpleGraph.adjSpectralRadius =
      G.adjSpectralRadius :=
    (bot_insertEdge_comp_adjSpectralRadius hij).trans (bot_insertEdge_adjSpectralRadius hij).symm
  have hraw_i : 0 < rawEigenvectorCentrality G i := by
    dsimp only [rawEigenvectorCentrality]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hrad_eq h]
    have hpos := (componentPerronVec_spec G (G.connectedComponentMk i)).1
    exact mul_pos (Finset.sum_pos (fun u _ ↦ hpos u)
      ⟨⟨i, ConnectedComponent.connectedComponentMk_mem⟩, Finset.mem_univ _⟩) (hpos _)
  have hdot_pos : 0 < rawEigenvectorCentrality G ⬝ᵥ rawEigenvectorCentrality G :=
    lt_of_lt_of_le (mul_pos hraw_i hraw_i) (Finset.single_le_sum
      (f := fun u ↦ rawEigenvectorCentrality G u * rawEigenvectorCentrality G u)
      (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ i))
  change 0 < (if G = ⊥ then 0 else rawEigenvectorCentrality G i /
    Real.sqrt (rawEigenvectorCentrality G ⬝ᵥ rawEigenvectorCentrality G))
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hG_ne_bot]
  exact div_pos hraw_i (Real.sqrt_pos.mpr hdot_pos)

/-- **Unconditional stability of the complete graph under eigenvector centrality**: for every
finite vertex type `V` with `2 ≤ Fintype.card V`, the complete graph `⊤` is asymptotically
pairwise stable under Perron eigenvector centrality. -/
theorem isAsymptoticallyPairwiseStable_top_eigenvectorCentrality {V : Type*} [Fintype V]
    (hcard : 2 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).IsAsymptoticallyPairwiseStable
      (fun i H ↦ H.eigenvectorCentrality i) := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [isAsymptoticallyPairwiseStable_top_iff]; intro i j hij
  let H := (⊤ : SimpleGraph V).removeEdge i j
  by_cases h2 : Fintype.card V = 2
  · have hH_bot : H = ⊥ := by
      ext u v; simp only [H, removeEdge_adj, top_adj, bot_adj, iff_false, not_and, not_not]
      intro huv
      have hpair : ∀ x : V, x = i ∨ x = j := fun x ↦ by
        have hsub : ({i, j} : Finset V) = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [Finset.card_pair hij, h2])
        simpa using (hsub ▸ Finset.mem_univ x : x ∈ ({i, j} : Finset V))
      rcases hpair u with rfl | rfl <;> rcases hpair v with rfl | rfl <;>
        first | exact absurd rfl huv | rfl | exact Sym2.eq_swap
    have hpos : 0 < (Real.sqrt (Fintype.card V))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    change H.eigenvectorCentrality i < (⊤ : SimpleGraph V).eigenvectorCentrality i ∧
      H.eigenvectorCentrality j < (⊤ : SimpleGraph V).eigenvectorCentrality j
    rw [hH_bot, eigenvectorCentrality_bot, eigenvectorCentrality_bot,
      eigenvectorCentrality_top, eigenvectorCentrality_top]
    exact ⟨hpos, hpos⟩
  · have hlt_card : ({i, j} : Finset V).card < (Finset.univ : Finset V).card := by
      rw [Finset.card_pair hij, Finset.card_univ]; omega
    obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
    obtain ⟨hk₀i, hk₀j⟩ : k₀ ≠ i ∧ k₀ ≠ j := by simpa [not_or] using hk₀
    have hH_adj : ∀ {a b : V}, a ≠ b → s(a, b) ≠ s(i, j) → H.Adj a b := fun hab hs ↦
      (removeEdge_adj (⊤ : SimpleGraph V) i j _ _).mpr ⟨(top_adj _ _).mpr hab, hs⟩
    have hH_conn : H.Connected := Connected.mk fun u v ↦ by
      have hk : ∀ x : V, H.Reachable x k₀ := fun x ↦ by
        by_cases hxk : x = k₀
        · subst hxk; exact Reachable.refl _
        · refine (hH_adj hxk fun heq ↦ ?_).reachable
          rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact hk₀j rfl; exact hk₀i rfl]
      exact (hk u).trans (hk v).symm
    obtain ⟨hw_pos, hw_unit, hw_eig⟩ := hH_conn.eigenvectorCentrality_spec
    let w := H.eigenvectorCentrality; let r := H.adjSpectralRadius
    have hrow : ∀ u : V, ∑ v : V, (if H.Adj u v then w v else 0) = r * w u := fun u ↦ by
      simpa [w, r, Matrix.mulVec, dotProduct, adjMatrix_apply] using congrFun hw_eig u
    have hsum_all : ∀ u : V, u ≠ i → u ≠ j → (∑ v : V, w v) - w u = r * w u := fun u hui huj ↦ by
      have hru := hrow u
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
        ite_eq_right_iff.mpr fun h ↦ absurd h (H.loopless.irrefl u), zero_add] at hru
      have heq : ∑ v ∈ Finset.univ.erase u, (if H.Adj u v then w v else 0) =
          ∑ v ∈ Finset.univ.erase u, w v :=
        Finset.sum_congr rfl fun v hv ↦ by
          have hadj : H.Adj u v := hH_adj (Finset.ne_of_mem_erase hv).symm fun heq ↦ by
            rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hui rfl; exact huj rfl]
          simp [hadj]
      rw [heq, Finset.sum_erase_eq_sub (Finset.mem_univ u)] at hru; exact hru
    have hsum_end : ∀ a b : V, (a = i ∧ b = j ∨ a = j ∧ b = i) →
        (∑ v : V, w v) - w a - w b = r * w a := fun a b hab ↦ by
      have hra := hrow a
      have hba : b ≠ a := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hij.symm; exact hij]
      have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩
      have hnotab : ¬ H.Adj a b := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [H, removeEdge_adj, Sym2.eq_swap]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ite_eq_right_iff.mpr fun h ↦ absurd h (H.loopless.irrefl a), zero_add,
        ← Finset.add_sum_erase _ _ hb_mem, ite_eq_right_iff.mpr fun h ↦ absurd h hnotab,
        zero_add] at hra
      have heq : ∑ v ∈ (Finset.univ.erase a).erase b, (if H.Adj a v then w v else 0) =
          ∑ v ∈ (Finset.univ.erase a).erase b, w v :=
        Finset.sum_congr rfl fun v hv ↦ by
          have hvb := (Finset.mem_erase.mp hv).1
          have hva := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
          have hadj : H.Adj a v := hH_adj hva.symm fun heq ↦ by
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              first | exact hvb h2 | exact hij h1 | exact hij h1.symm
          simp [hadj]
      rw [heq, Finset.sum_erase_eq_sub hb_mem, Finset.sum_erase_eq_sub (Finset.mem_univ a)] at hra
      exact hra
    have hsum_i := hsum_end i j (Or.inl ⟨rfl, rfl⟩)
    have hsum_j := hsum_end j i (Or.inr ⟨rfl, rfl⟩)
    have hr_pos : 0 < r := by
      have hik₀ : H.Adj i k₀ := hH_adj hk₀i.symm fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨hji, _⟩ <;> [exact hk₀j rfl; exact hij hji]
      have hpos_sum : 0 < ∑ v : V, if H.Adj i v then w v else 0 :=
        lt_of_lt_of_le (hw_pos k₀) (by
          simpa [hik₀] using Finset.single_le_sum
            (f := fun v : V ↦ if H.Adj i v then w v else 0)
            (fun v _ ↦ by split_ifs <;> [exact (hw_pos v).le; exact le_rfl]) (Finset.mem_univ k₀))
      exact pos_of_mul_pos_left (by linarith [hrow i]) (hw_pos i).le
    have hwij : w i = w j := mul_left_cancel₀ hr_pos.ne' (by linarith)
    have hlt_other : ∀ u : V, u ≠ i → u ≠ j → w i < w u := fun u hui huj ↦ by
      have hu := hsum_all u hui huj
      have hpos := pos_of_mul_pos_right (show 0 < (r + 1) * (w u - w i) by linarith [hw_pos j])
        (by linarith)
      linarith
    have hsum_sq : (Fintype.card V : ℝ) * (w i) ^ 2 < 1 := by
      have hstrict : ∑ _v : V, (w i) ^ 2 < ∑ v : V, w v * w v := by
        refine Finset.sum_lt_sum (fun v _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, by
          have hlt := hlt_other k₀ hk₀i hk₀j; nlinarith [hw_pos i, hw_pos k₀]⟩
        by_cases hvi : v = i
        · subst hvi; rw [sq]
        · by_cases hvj : v = j
          · subst hvj; rw [hwij, sq]
          · have hlt := hlt_other v hvi hvj; nlinarith [hw_pos i, hw_pos v]
      have hdot1 : ∑ v : V, w v * w v = 1 := hw_unit
      rwa [hdot1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hstrict
    have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hwi_lt : w i < (Real.sqrt (Fintype.card V))⁻¹ := by
      have hsq_lt : (w i) ^ 2 < ((Real.sqrt (Fintype.card V))⁻¹) ^ 2 := by
        rw [inv_pow, Real.sq_sqrt hcard_pos.le, ← one_div]
        exact (lt_div_iff₀' hcard_pos).mpr hsum_sq
      nlinarith [hw_pos i, inv_pos.mpr (Real.sqrt_pos.mpr hcard_pos)]
    change w i < (⊤ : SimpleGraph V).eigenvectorCentrality i ∧
      w j < (⊤ : SimpleGraph V).eigenvectorCentrality j
    rw [eigenvectorCentrality_top, eigenvectorCentrality_top, ← hwij]; exact ⟨hwi_lt, hwi_lt⟩

/-- On any nontrivial finite vertex type `V`, the empty graph `⊥` is NOT asymptotically pairwise
stable under eigenvector centrality (inserting any edge lifts both endpoints above `0`). -/
theorem not_isAsymptoticallyPairwiseStable_bot_eigenvectorCentrality {V : Type*} [Fintype V]
    [Nontrivial V] :
    ¬ (⊥ : SimpleGraph V).IsAsymptoticallyPairwiseStable
      (fun i H ↦ H.eigenvectorCentrality i) := by
  rw [isAsymptoticallyPairwiseStable_bot_iff]; push Not
  obtain ⟨i, j, hij⟩ := ‹Nontrivial V›
  refine ⟨i, j, hij, ?_, ?_⟩
  · rw [eigenvectorCentrality_bot]; exact bot_insertEdge_eigenvectorCentrality_pos hij
  · rw [eigenvectorCentrality_bot, (⊥ : SimpleGraph V).insertEdge_comm i j]
    exact bot_insertEdge_eigenvectorCentrality_pos hij.symm

/-- **Sharpness of `4 ≤ n` in `EigenvectorCentralityStabilityConjecture`**: on `Fin 3`, the
disconnected graph `K₂ + K₁` (a single edge `{0, 1}` plus isolated vertex `2`) is asymptotically
pairwise stable under eigenvector centrality: deleting `{0, 1}` drops both endpoints from
`1 / √2` to `0`, while adding `{0, 2}` (or `{1, 2}`) forms `P₃` centered at `0` (or `1`), whose
center still has eigenvector centrality `1 / √2`. -/
theorem exists_disconnected_isAsymptoticallyPairwiseStable_eigenvectorCentrality_fin_three :
    ∃ G : SimpleGraph (Fin 3), ¬ G.Connected ∧ G ≠ ⊤ ∧
      G.IsAsymptoticallyPairwiseStable (fun i H ↦ H.eigenvectorCentrality i) := by
  classical
  let G : SimpleGraph (Fin 3) := (⊥ : SimpleGraph (Fin 3)).insertEdge 0 1
  have h01_ne : (0 : Fin 3) ≠ 1 := by decide
  have hnot02 : ¬ G.Reachable 0 2 := fun hr ↦ by
    rcases reachable_bot_insertEdge_mem h01_ne hr (Or.inl rfl) with h | h <;>
      exact absurd h (by decide)
  have hG_not_conn : ¬ G.Connected := fun hc ↦ hnot02 (hc 0 2)
  have hG_ne_top : G ≠ ⊤ := fun htop ↦ hG_not_conn (htop ▸ connected_top)
  have hrad_G : G.adjSpectralRadius = 1 := bot_insertEdge_adjSpectralRadius h01_ne
  have hC0_rad : (G.connectedComponentMk 0).toSimpleGraph.adjSpectralRadius = 1 :=
    bot_insertEdge_comp_adjSpectralRadius h01_ne
  have hC0_eq_C1 : G.connectedComponentMk 1 = G.connectedComponentMk 0 :=
    ConnectedComponent.sound
      ((⊥ : SimpleGraph (Fin 3)).insertEdge_adj_self h01_ne).symm.reachable
  have hraw2 : rawEigenvectorCentrality G 2 = 0 := by
    have hbot2 : (G.connectedComponentMk 2).toSimpleGraph = ⊥ := by
      ext ⟨a, ha⟩ ⟨b, hb⟩; simp only [ConnectedComponent.toSimpleGraph_adj, bot_adj, iff_false]
      intro hadj
      have hr2a := ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp ha).symm
      rcases (bot_insertEdge_adj_iff h01_ne).mp hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hnot02 hr2a.symm
      · exact hnot02
          (((⊥ : SimpleGraph (Fin 3)).insertEdge_adj_self h01_ne).reachable.trans hr2a.symm)
    have hC2_rad : (G.connectedComponentMk 2).toSimpleGraph.adjSpectralRadius = 0 := by
      have hc : (G.connectedComponentMk 2).toSimpleGraph.adjSpectralRadius =
          (⊥ : SimpleGraph (G.connectedComponentMk 2)).adjSpectralRadius := by
        rw [adjSpectralRadius_def, adjSpectralRadius_def]
        congr 1; ext x y; simp [adjMatrix_apply, hbot2]
      rw [hc, adjSpectralRadius_bot]
    dsimp only [rawEigenvectorCentrality]; rw [hC2_rad, hrad_G]; simp
  let C0 := G.connectedComponentMk 0
  have hraw01 : rawEigenvectorCentrality G 0 = rawEigenvectorCentrality G 1 ∧
      0 < rawEigenvectorCentrality G 0 := by
    have hrad0_eq : C0.toSimpleGraph.adjSpectralRadius = G.adjSpectralRadius :=
      hC0_rad.trans hrad_G.symm
    have hw_sym : componentPerronVec G C0 ⟨0, ConnectedComponent.connectedComponentMk_mem⟩ =
        componentPerronVec G C0 ⟨1, (ConnectedComponent.mem_supp_iff _ _).mpr hC0_eq_C1⟩ := by
      obtain ⟨-, -, heig⟩ := componentPerronVec_spec G C0
      have h1 := congrFun heig ⟨0, ConnectedComponent.connectedComponentMk_mem⟩
      rw [hC0_rad, one_smul] at h1
      have h0 : (C0.toSimpleGraph.adjMatrix ℝ *ᵥ componentPerronVec G C0)
          ⟨0, ConnectedComponent.connectedComponentMk_mem⟩ =
          componentPerronVec G C0
            ⟨1, (ConnectedComponent.mem_supp_iff _ _).mpr hC0_eq_C1⟩ := by
        simp only [Matrix.mulVec, dotProduct, adjMatrix_apply]
        rw [Finset.sum_eq_single ⟨1, (ConnectedComponent.mem_supp_iff _ _).mpr hC0_eq_C1⟩]
        · simp [ConnectedComponent.toSimpleGraph_adj, G]
        · intro ⟨b, hb⟩ _ hne
          have hnot : ¬ C0.toSimpleGraph.Adj ⟨0, ConnectedComponent.connectedComponentMk_mem⟩
              ⟨b, hb⟩ := by
            rw [ConnectedComponent.toSimpleGraph_adj, bot_insertEdge_adj_iff h01_ne]
            rintro (⟨_, rfl⟩ | ⟨h, _⟩) <;> [exact hne rfl; exact absurd h (by decide)]
          simp [hnot]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [h0] at h1; exact h1.symm
    have hr0 : rawEigenvectorCentrality G 0 =
        (∑ x : C0, componentPerronVec G C0 x) *
          componentPerronVec G C0 ⟨0, ConnectedComponent.connectedComponentMk_mem⟩ := by
      dsimp only [rawEigenvectorCentrality]; exact ite_eq_left_iff.mpr fun h ↦ absurd hrad0_eq h
    have hr1 : rawEigenvectorCentrality G 1 =
        (∑ x : C0, componentPerronVec G C0 x) *
          componentPerronVec G C0 ⟨1, (ConnectedComponent.mem_supp_iff _ _).mpr hC0_eq_C1⟩ := by
      have haux : ∀ (C : G.ConnectedComponent) (hC : C = C0) (hmem : (1 : Fin 3) ∈ C),
          (let _ := Classical.propDecidable
          if C.toSimpleGraph.adjSpectralRadius = G.adjSpectralRadius then
            (∑ x : C, componentPerronVec G C x) * componentPerronVec G C ⟨1, hmem⟩ else 0) =
          (∑ x : C0, componentPerronVec G C0 x) *
            componentPerronVec G C0 ⟨1, (ConnectedComponent.mem_supp_iff _ _).mpr hC0_eq_C1⟩ := by
        rintro _ rfl hmem; exact ite_eq_left_iff.mpr fun h ↦ absurd hrad0_eq h
      exact haux (G.connectedComponentMk 1) hC0_eq_C1 ConnectedComponent.connectedComponentMk_mem
    have hpos := (componentPerronVec_spec G C0).1
    exact ⟨by rw [hr0, hr1, hw_sym], hr0 ▸ mul_pos (Finset.sum_pos (fun x _ ↦ hpos x)
      ⟨⟨0, ConnectedComponent.connectedComponentMk_mem⟩, Finset.mem_univ _⟩) (hpos _)⟩
  have hG_ne_bot : G ≠ ⊥ := fun hbot ↦ by
    have hadj : G.Adj 0 1 := (⊥ : SimpleGraph (Fin 3)).insertEdge_adj_self h01_ne
    rw [hbot] at hadj; exact hadj
  have hdot_G : rawEigenvectorCentrality G ⬝ᵥ rawEigenvectorCentrality G =
      2 * (rawEigenvectorCentrality G 0) ^ 2 := by
    simp only [dotProduct, Fin.sum_univ_three, ← hraw01.1, hraw2]; ring
  have hGeig : ∀ a : Fin 3, (a = 0 ∨ a = 1) → G.eigenvectorCentrality a = (Real.sqrt 2)⁻¹ := by
    intro a ha
    have hraw_a : rawEigenvectorCentrality G a = rawEigenvectorCentrality G 0 := by
      rcases ha with rfl | rfl <;> [rfl; exact hraw01.1.symm]
    change (if G = ⊥ then 0 else rawEigenvectorCentrality G a /
      Real.sqrt (rawEigenvectorCentrality G ⬝ᵥ rawEigenvectorCentrality G)) = (Real.sqrt 2)⁻¹
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hG_ne_bot, hraw_a, hdot_G,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq hraw01.2.le, mul_comm (Real.sqrt 2),
      div_mul_eq_div_div, div_self hraw01.2.ne', one_div]
  have hP3_center : ∀ a : Fin 3, (a = 0 ∨ a = 1) →
      (G.insertEdge a 2).eigenvectorCentrality a = (Real.sqrt 2)⁻¹ := by
    intro a ha; let P := G.insertEdge a 2
    have hP_conn : P.Connected := Connected.mk fun x y ↦ by
      have hadj01 : P.Adj 0 1 := le_insertEdge G a 2
        ((⊥ : SimpleGraph (Fin 3)).insertEdge_adj_self h01_ne)
      have hadja2 : P.Adj a 2 := G.insertEdge_adj_self (by rcases ha with rfl | rfl <;> decide)
      have ha_reach : ∀ z : Fin 3, P.Reachable a z := fun z ↦ by
        rcases ha with rfl | rfl <;> fin_cases z
        · exact Reachable.refl _
        · exact hadj01.reachable
        · exact hadja2.reachable
        · exact hadj01.symm.reachable
        · exact Reachable.refl _
        · exact hadja2.reachable
      exact (ha_reach x).symm.trans (ha_reach y)
    let w : Fin 3 → ℝ := fun x ↦ if x = a then (Real.sqrt 2)⁻¹ else (2 : ℝ)⁻¹
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hinv2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by rw [← mul_inv, hsq2]
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hmul_inv : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 := mul_inv_cancel₀ hsqrt2_ne
    have hmul_half : Real.sqrt 2 * (1 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
      apply mul_left_cancel₀ hsqrt2_ne
      calc Real.sqrt 2 * (Real.sqrt 2 * (1 / 2 : ℝ)) = (Real.sqrt 2 * Real.sqrt 2) * (1 / 2) := by
            ring
        _ = 1 := by rw [hsq2]; norm_num
        _ = Real.sqrt 2 * (Real.sqrt 2)⁻¹ := hmul_inv.symm
    have hw_pos : ∀ x : Fin 3, 0 < w x := fun x ↦ by
      dsimp only [w]; split_ifs <;>
        [exact inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)); norm_num]
    have hw_unit : w ⬝ᵥ w = 1 := by
      rcases ha with rfl | rfl <;>
        (simp only [dotProduct, Fin.sum_univ_three, w]; norm_num [hinv2])
    have hAw : P.adjMatrix ℝ *ᵥ w = (Real.sqrt 2) • w := by
      rcases ha with rfl | rfl <;>
      · ext u; fin_cases u <;>
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, adjMatrix_apply, P, G, w,
            Pi.smul_apply, smul_eq_mul, insertEdge_adj, bot_adj, false_or, Sym2.eq_iff]
          norm_num [hmul_inv, hmul_half]
    have hcent :=
      (congrFun (hP_conn.eq_eigenvectorCentrality_of_pos_mulVec hw_pos hw_unit hAw) a).symm
    simpa [w] using hcent
  refine ⟨G, hG_not_conn, hG_ne_top, (isAsymptoticallyPairwiseStable_iff _ _).mpr ⟨?_, ?_⟩⟩
  · intro u v huv hnadj; fin_cases u <;> fin_cases v
    · exact absurd rfl huv
    · exact absurd ((⊥ : SimpleGraph (Fin 3)).insertEdge_adj_self h01_ne) hnadj
    · left; change (G.insertEdge 0 2).eigenvectorCentrality 0 ≤ G.eigenvectorCentrality 0
      rw [hP3_center 0 (Or.inl rfl), hGeig 0 (Or.inl rfl)]
    · exact absurd ((⊥ : SimpleGraph (Fin 3)).insertEdge_adj_self h01_ne).symm hnadj
    · exact absurd rfl huv
    · left; change (G.insertEdge 1 2).eigenvectorCentrality 1 ≤ G.eigenvectorCentrality 1
      rw [hP3_center 1 (Or.inr rfl), hGeig 1 (Or.inr rfl)]
    · right; change (G.insertEdge 2 0).eigenvectorCentrality 0 ≤ G.eigenvectorCentrality 0
      rw [G.insertEdge_comm 2 0, hP3_center 0 (Or.inl rfl), hGeig 0 (Or.inl rfl)]
    · right; change (G.insertEdge 2 1).eigenvectorCentrality 1 ≤ G.eigenvectorCentrality 1
      rw [G.insertEdge_comm 2 1, hP3_center 1 (Or.inr rfl), hGeig 1 (Or.inr rfl)]
    · exact absurd rfl huv
  · intro u v hadj
    have hpos2 : (0 : ℝ) < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    rcases (bot_insertEdge_adj_iff h01_ne).mp hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hrem : G.removeEdge 0 1 = ⊥ :=
        (⊥ : SimpleGraph (Fin 3)).removeEdge_insertEdge_of_not_adj (by simp)
      rw [hrem, eigenvectorCentrality_bot, eigenvectorCentrality_bot,
        hGeig 0 (Or.inl rfl), hGeig 1 (Or.inr rfl)]
      exact ⟨hpos2, hpos2⟩
    · have hrem : G.removeEdge 1 0 = ⊥ := by
        rw [G.removeEdge_comm 1 0]
        exact (⊥ : SimpleGraph (Fin 3)).removeEdge_insertEdge_of_not_adj (by simp)
      rw [hrem, eigenvectorCentrality_bot, eigenvectorCentrality_bot,
        hGeig 0 (Or.inl rfl), hGeig 1 (Or.inr rfl)]
      exact ⟨hpos2, hpos2⟩

end StabilityConjecturesAndSharpness

end SimpleGraph

end
