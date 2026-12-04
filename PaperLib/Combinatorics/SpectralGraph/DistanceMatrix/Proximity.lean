/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.DistanceMatrix.SpectralRadius
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Graph Proximity, Minimum Transmission, Distance Eigenvalues, and Distance Charpoly

This module develops minimum vertex transmission (`PaperLib.SimpleGraph.minTransmission`), graph
proximity (`PaperLib.SimpleGraph.proximity`), the antitone real distance spectrum
(`PaperLib.SimpleGraph.distEigenvalues`), and the signed distance characteristic polynomial
(`PaperLib.SimpleGraph.signedDistCharpoly`) for finite simple graphs on top of
`SimpleGraph.distanceMatrix`, `SimpleGraph.transmission`, and
`PaperLib.SimpleGraph.distSpectralRadius`.

## Main declarations

- **Minimum transmission (`PaperLib.SimpleGraph`)**:
  `PaperLib.SimpleGraph.minTransmission`, `PaperLib.SimpleGraph.minTransmission_def`,
  `PaperLib.SimpleGraph.minTransmission_of_isEmpty`,
  `PaperLib.SimpleGraph.minTransmission_eq_inf'`, `PaperLib.SimpleGraph.minTransmission_bot`,
  `PaperLib.SimpleGraph.minTransmission_top`,
  `PaperLib.SimpleGraph.minTransmission_eq_zero_of_subsingleton`,
  `PaperLib.SimpleGraph.minTransmission_le_transmission`,
  `PaperLib.SimpleGraph.exists_transmission_eq_minTransmission`,
  `PaperLib.SimpleGraph.minTransmission_le_maxTransmission`,
  `PaperLib.SimpleGraph.Iso.minTransmission_eq`,
  `PaperLib.SimpleGraph.Connected.card_sub_one_le_minTransmission`,
  `PaperLib.SimpleGraph.Connected.minTransmission_pos`.
- **Graph proximity (`PaperLib.SimpleGraph`)**:
  `PaperLib.SimpleGraph.proximity`, `PaperLib.SimpleGraph.proximity_def`,
  `PaperLib.SimpleGraph.proximity_of_card_le_one`, `PaperLib.SimpleGraph.proximity_nonneg`,
  `PaperLib.SimpleGraph.proximity_bot`, `PaperLib.SimpleGraph.proximity_top`,
  `PaperLib.SimpleGraph.Iso.proximity_eq`, `PaperLib.SimpleGraph.Connected.one_le_proximity`,
  `PaperLib.SimpleGraph.proximity_le_div_card_sub_one`.
- **Real distance spectrum (`PaperLib.SimpleGraph`)**:
  `PaperLib.SimpleGraph.distEigenvalues`, `PaperLib.SimpleGraph.distEigenvalues_def`,
  `PaperLib.SimpleGraph.distEigenvalues_antitone`,
  `PaperLib.SimpleGraph.distEigenvalues_zero_eq_distSpectralRadius`,
  `PaperLib.SimpleGraph.roots_charpoly_distanceMatrix_real`,
  `PaperLib.SimpleGraph.charpoly_distanceMatrix_real_eq_prod`,
  `PaperLib.SimpleGraph.sum_distEigenvalues_eq_zero`,
  `PaperLib.SimpleGraph.Iso.distEigenvalues_eq`.
- **Signed distance characteristic polynomial (`PaperLib.SimpleGraph`)**:
  `PaperLib.SimpleGraph.signedDistCharpoly`, `PaperLib.SimpleGraph.signedDistCharpoly_def`,
  `PaperLib.SimpleGraph.signedDistCharpoly_eq_neg_one_pow_mul_charpoly`,
  `PaperLib.SimpleGraph.charpoly_distanceMatrix_eq_neg_one_pow_mul_signedDistCharpoly`,
  `PaperLib.SimpleGraph.eval_signedDistCharpoly`,
  `PaperLib.SimpleGraph.eval_zero_signedDistCharpoly`,
  `PaperLib.SimpleGraph.Iso.charpoly_distanceMatrix_eq`,
  `PaperLib.SimpleGraph.Iso.signedDistCharpoly_eq`,
  `PaperLib.SimpleGraph.signedDistCharpoly_real_eq_prod`,
  `PaperLib.SimpleGraph.eval_charpoly_distanceMatrix_distEigenvalues`,
  `PaperLib.SimpleGraph.eval_signedDistCharpoly_distEigenvalues`,
  `PaperLib.SimpleGraph.natDegree_signedDistCharpoly`,
  `PaperLib.SimpleGraph.leadingCoeff_signedDistCharpoly`.

## References

* R. B. Bapat, *Graphs and Matrices*, Springer, 2010, doi:10.1007/978-1-4471-6569-9.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  ISBN 978-1-4614-1938-9, doi:10.1007/978-1-4614-1939-6.
* M. Aouchiche and P. Hansen, *Nordhaus–Gaddum relations for proximity and remoteness in graphs*,
  Comput. Math. Appl. **59** (2010), no. 8, 2827–2835, doi:10.1016/j.camwa.2010.02.001.
* M. Aouchiche and P. Hansen, *Proximity and remoteness in graphs: Results and conjectures*,
  Networks **58** (2011), no. 2, 95–102, doi:10.1002/net.20450.
* M. Aouchiche and P. Hansen, *Distance spectra of graphs: a survey*, Linear Algebra Appl.
  **458** (2014), 301–386, doi:10.1016/j.laa.2014.06.010.
-/

public section

open scoped Polynomial

open _root_.SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Minimum Vertex Transmission and Proximity -/

section MinTransmissionAndProximity

variable {V W : Type*} [Fintype V]

/-- The **minimum vertex transmission** `minTransmission G` of a finite simple graph `G`, defined
as the minimum of `G.transmission v` over `v : V` (defaulting to `0` when `V` is empty). -/
noncomputable def minTransmission (G : SimpleGraph V) : ℕ := by
  classical
  exact if _ : Nonempty V then Finset.univ.inf' Finset.univ_nonempty G.transmission else 0

/-- Definitional expansion of `PaperLib.SimpleGraph.minTransmission`. -/
theorem minTransmission_def (G : SimpleGraph V) :
    minTransmission G = by
      classical
      exact if _ : Nonempty V then Finset.univ.inf' Finset.univ_nonempty G.transmission else 0 :=
  by rfl

/-- On an empty vertex type, `minTransmission G` is `0`. -/
@[simp]
theorem minTransmission_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : minTransmission G = 0 := by
  rw [minTransmission_def]
  split_ifs with h
  · exact absurd h (not_nonempty_iff.mpr ‹IsEmpty V›)
  · rfl

/-- On a nonempty finite vertex type, `minTransmission G` equals the infimum of `G.transmission`
over `Finset.univ`. -/
theorem minTransmission_eq_inf' [Nonempty V] (G : SimpleGraph V) :
    minTransmission G = Finset.univ.inf' Finset.univ_nonempty G.transmission := by
  rw [minTransmission_def]
  split_ifs
  rfl

/-- The edgeless graph `⊥` has minimum transmission `0`. -/
@[simp]
theorem minTransmission_bot : minTransmission (⊥ : SimpleGraph V) = 0 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact minTransmission_of_isEmpty _
  · rw [minTransmission_eq_inf']
    obtain ⟨u⟩ := hV
    exact Nat.eq_zero_of_le_zero ((Finset.inf'_le _ (Finset.mem_univ u)).trans
      (by simp [transmission_bot]))

/-- The complete graph `⊤` on `V` has minimum transmission `Fintype.card V - 1`. -/
@[simp]
theorem minTransmission_top : minTransmission (⊤ : SimpleGraph V) = Fintype.card V - 1 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [Fintype.card_eq_zero]
  · rw [minTransmission_eq_inf']
    refine le_antisymm ?_ ?_
    · obtain ⟨u⟩ := hV
      exact (Finset.inf'_le _ (Finset.mem_univ u)).trans (by simp [transmission_top])
    · exact Finset.le_inf' _ _ fun u _ ↦ by simp [transmission_top]

/-- On any subsingleton finite vertex type, `minTransmission G` is `0`. -/
theorem minTransmission_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    minTransmission G = 0 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact minTransmission_of_isEmpty _
  · obtain ⟨u⟩ := hV
    have : Nonempty V := ⟨u⟩
    rw [minTransmission_eq_inf']
    exact Nat.eq_zero_of_le_zero ((Finset.inf'_le _ (Finset.mem_univ u)).trans
      (by rw [G.transmission_eq_zero_of_subsingleton u]))

/-- Every vertex transmission is bounded below by `minTransmission G`. -/
theorem minTransmission_le_transmission (G : SimpleGraph V) (u : V) :
    minTransmission G ≤ G.transmission u := by
  have : Nonempty V := ⟨u⟩
  rw [minTransmission_eq_inf']
  exact Finset.inf'_le G.transmission (Finset.mem_univ u)

/-- On a nonempty finite vertex type, some vertex attains `minTransmission G`. -/
theorem exists_transmission_eq_minTransmission [Nonempty V] (G : SimpleGraph V) :
    ∃ u : V, G.transmission u = minTransmission G := by
  rw [minTransmission_eq_inf']
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty G.transmission
  exact ⟨u, hu.symm⟩

/-- `minTransmission G ≤ G.maxTransmission` for every finite simple graph `G`. -/
theorem minTransmission_le_maxTransmission (G : SimpleGraph V) :
    minTransmission G ≤ G.maxTransmission := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · obtain ⟨u⟩ := hV
    exact (minTransmission_le_transmission G u).trans (G.transmission_le_maxTransmission u)

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.minTransmission`. -/
theorem Iso.minTransmission_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : minTransmission G = minTransmission H := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty W := e.toEquiv.symm.isEmpty
    simp
  · have : Nonempty W := ⟨e (Classical.arbitrary V)⟩
    refine le_antisymm ?_ ?_
    · obtain ⟨w, hw⟩ := exists_transmission_eq_minTransmission H
      rw [← hw, ← e.apply_symm_apply w, e.transmission_eq]
      exact minTransmission_le_transmission G (e.symm w)
    · obtain ⟨v, hv⟩ := exists_transmission_eq_minTransmission G
      rw [← hv, ← e.transmission_eq v]
      exact minTransmission_le_transmission H (e v)

/-- In a connected finite simple graph `G`, `Fintype.card V - 1 ≤ minTransmission G`. -/
theorem Connected.card_sub_one_le_minTransmission {G : SimpleGraph V} (hG : G.Connected) :
    Fintype.card V - 1 ≤ minTransmission G := by
  have : Nonempty V := hG.nonempty
  obtain ⟨u, hu⟩ := exists_transmission_eq_minTransmission G
  rw [← hu]
  exact Connected.card_sub_one_le_transmission hG u

/-- A connected finite simple graph on a nontrivial vertex type has strictly positive minimum
transmission. -/
theorem Connected.minTransmission_pos [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    0 < minTransmission G :=
  lt_of_lt_of_le (Nat.sub_pos_of_lt Fintype.one_lt_card)
    (Connected.card_sub_one_le_minTransmission hG)

/-- The **proximity** $\pi(G)$ of a finite simple graph `G`: the minimum over all vertices of the
average distance to all other vertices (`minTransmission G / (|V| - 1)` for `2 ≤ |V|`, and `0` when
`|V| ≤ 1`). -/
noncomputable def proximity (G : SimpleGraph V) : ℝ :=
  if 2 ≤ Fintype.card V then (minTransmission G : ℝ) / ((Fintype.card V : ℝ) - 1) else 0

/-- Definitional expansion of `PaperLib.SimpleGraph.proximity`. -/
theorem proximity_def (G : SimpleGraph V) :
    proximity G =
      if 2 ≤ Fintype.card V then (minTransmission G : ℝ) / ((Fintype.card V : ℝ) - 1) else 0 :=
  by rfl

/-- When `Fintype.card V ≤ 1`, `proximity G = 0`. -/
theorem proximity_of_card_le_one (G : SimpleGraph V) (hV : Fintype.card V ≤ 1) :
    proximity G = 0 := by
  rw [proximity_def, ite_eq_right_iff]
  intro h
  omega

/-- The proximity of any finite simple graph is nonnegative. -/
theorem proximity_nonneg (G : SimpleGraph V) : 0 ≤ proximity G := by
  rw [proximity_def]
  split_ifs with hV
  · have hden : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr hV
      linarith
    exact div_nonneg (Nat.cast_nonneg _) hden.le
  · exact le_rfl

/-- The edgeless graph `⊥` has proximity `0`. -/
@[simp]
theorem proximity_bot : proximity (⊥ : SimpleGraph V) = 0 := by
  rw [proximity_def]
  split_ifs <;> simp

/-- For `2 ≤ Fintype.card V`, the complete graph `⊤` has proximity `1`. -/
theorem proximity_top (hV : 2 ≤ Fintype.card V) : proximity (⊤ : SimpleGraph V) = 1 := by
  rw [proximity_def, ite_eq_left_iff.mpr (fun h ↦ absurd hV h), minTransmission_top]
  have h1 : (1 : ℕ) ≤ Fintype.card V := by omega
  have hne : (Fintype.card V : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr hV
    linarith
  rw [Nat.cast_sub h1, Nat.cast_one, div_self hne]

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.proximity`. -/
theorem Iso.proximity_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    proximity G = proximity H := by
  rw [proximity_def, proximity_def, Fintype.card_congr e.toEquiv, Iso.minTransmission_eq e]

/-- In a connected finite simple graph on at least two vertices, `1 ≤ proximity G`. -/
theorem Connected.one_le_proximity {G : SimpleGraph V} (hG : G.Connected)
    (hV : 2 ≤ Fintype.card V) : 1 ≤ proximity G := by
  rw [proximity_def, ite_eq_left_iff.mpr (fun h ↦ absurd hV h)]
  have hden : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr hV
    linarith
  rw [le_div_iff₀ hden, one_mul]
  have h1 : 1 ≤ Fintype.card V := by omega
  have hm := Connected.card_sub_one_le_minTransmission hG
  have hcast : ((Fintype.card V - 1 : ℕ) : ℝ) ≤ (minTransmission G : ℝ) := Nat.cast_le.mpr hm
  rwa [Nat.cast_sub h1, Nat.cast_one] at hcast

/-- Upper bound on proximity from any vertex's transmission when `2 ≤ Fintype.card V`. -/
theorem proximity_le_div_card_sub_one (G : SimpleGraph V) (hV : 2 ≤ Fintype.card V) (u : V) :
    proximity G ≤ (G.transmission u : ℝ) / ((Fintype.card V : ℝ) - 1) := by
  rw [proximity_def, ite_eq_left_iff.mpr (fun h ↦ absurd hV h)]
  have hden : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr hV
    linarith
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (minTransmission_le_transmission G u)) hden.le

end MinTransmissionAndProximity

/-! ### 2. Real Distance Eigenvalues and Signed Distance Characteristic Polynomial -/

section DistanceSpectrum

variable {V W : Type*} [Fintype V] [DecidableEq V]

/-- The real distance eigenvalues of a finite simple graph `G`, indexed in nonincreasing order by
`Fin (Fintype.card V)` via `Matrix.IsHermitian.eigenvalues₀`. -/
noncomputable def distEigenvalues (G : SimpleGraph V) : Fin (Fintype.card V) → ℝ :=
  (G.isHermitian_distanceMatrix ℝ).eigenvalues₀

/-- Definitional expansion of `PaperLib.SimpleGraph.distEigenvalues`. -/
theorem distEigenvalues_def (G : SimpleGraph V) :
    distEigenvalues G = (G.isHermitian_distanceMatrix ℝ).eigenvalues₀ := by rfl

/-- The real distance eigenvalue tuple `distEigenvalues G` is antitone (nonincreasing). -/
theorem distEigenvalues_antitone (G : SimpleGraph V) : Antitone (distEigenvalues G) :=
  (G.isHermitian_distanceMatrix ℝ).eigenvalues₀_antitone

/-- On a nonempty finite vertex type (`0 < Fintype.card V`), the largest distance eigenvalue
`distEigenvalues G ⟨0, hV⟩` equals `distSpectralRadius G`. -/
theorem distEigenvalues_zero_eq_distSpectralRadius (G : SimpleGraph V) (hV : 0 < Fintype.card V) :
    distEigenvalues G ⟨0, hV⟩ = distSpectralRadius G :=
  (distSpectralRadius_eq_eigenvalues₀_zero G hV).symm

/-- The multiset of real roots of `(G.distanceMatrix ℝ).charpoly` coincides with the multiset of
entries of `distEigenvalues G`. -/
theorem roots_charpoly_distanceMatrix_real (G : SimpleGraph V) :
    (G.distanceMatrix ℝ).charpoly.roots = Multiset.map (distEigenvalues G) Finset.univ.val := by
  simpa [distEigenvalues_def] using (G.isHermitian_distanceMatrix ℝ).roots_charpoly_eq_eigenvalues₀

/-- Linear factorization of `(G.distanceMatrix ℝ).charpoly` over `ℝ` into its real distance
eigenvalues. -/
theorem charpoly_distanceMatrix_real_eq_prod (G : SimpleGraph V) :
    (G.distanceMatrix ℝ).charpoly =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (distEigenvalues G i)) := by
  rw [(G.isHermitian_distanceMatrix ℝ).charpoly_eq]
  exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
    _ _ fun _ ↦ rfl

/-- The sum of the real distance eigenvalues of any finite simple graph is `0`. -/
theorem sum_distEigenvalues_eq_zero (G : SimpleGraph V) :
    ∑ i : Fin (Fintype.card V), distEigenvalues G i = 0 := by
  have hsum : ∑ i : Fin (Fintype.card V), distEigenvalues G i =
      ∑ v : V, (G.isHermitian_distanceMatrix ℝ).eigenvalues v :=
    (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ ↦ rfl).symm
  have htr : (G.distanceMatrix ℝ).trace = 0 := by
    simp [Matrix.trace]
  rw [hsum]
  simpa [htr] using (G.isHermitian_distanceMatrix ℝ).trace_eq_sum_eigenvalues.symm

/-- The signed distance characteristic polynomial `det (D(G) - X · I)` of a finite simple graph
`G` over a commutative ring `R`. -/
noncomputable def signedDistCharpoly (G : SimpleGraph V) (R : Type*) [CommRing R] : R[X] :=
  ((G.distanceMatrix R).map Polynomial.C - (Polynomial.X : R[X]) • (1 : Matrix V V R[X])).det

/-- Definitional expansion of `PaperLib.SimpleGraph.signedDistCharpoly`. -/
theorem signedDistCharpoly_def (G : SimpleGraph V) (R : Type*) [CommRing R] :
    signedDistCharpoly G R =
      ((G.distanceMatrix R).map Polynomial.C - (Polynomial.X : R[X]) • (1 : Matrix V V R[X])).det :=
  by rfl

/-- The signed distance characteristic polynomial relates to `Matrix.charpoly` by the sign factor
`(-1) ^ Fintype.card V`. -/
theorem signedDistCharpoly_eq_neg_one_pow_mul_charpoly (G : SimpleGraph V) (R : Type*)
    [CommRing R] :
    signedDistCharpoly G R = (-1 : R[X]) ^ Fintype.card V * (G.distanceMatrix R).charpoly := by
  have hmat :
      (G.distanceMatrix R).map Polynomial.C - (Polynomial.X : R[X]) • (1 : Matrix V V R[X]) =
        -(G.distanceMatrix R).charmatrix := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.charmatrix_apply_eq]
    · simp [Matrix.charmatrix_apply_ne, hij]
  rw [signedDistCharpoly_def, hmat, Matrix.det_neg, Matrix.charpoly]

/-- Inverse sign relation expressing `(G.distanceMatrix R).charpoly` in terms of
`signedDistCharpoly G R`. -/
theorem charpoly_distanceMatrix_eq_neg_one_pow_mul_signedDistCharpoly (G : SimpleGraph V)
    (R : Type*) [CommRing R] :
    (G.distanceMatrix R).charpoly = (-1 : R[X]) ^ Fintype.card V * signedDistCharpoly G R := by
  rw [signedDistCharpoly_eq_neg_one_pow_mul_charpoly, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_mul]

/-- Evaluating `signedDistCharpoly G R` at `x : R` computes `det (D(G) - x · I)`. -/
@[grind =]
theorem eval_signedDistCharpoly (G : SimpleGraph V) (R : Type*) [CommRing R] (x : R) :
    (signedDistCharpoly G R).eval x = (G.distanceMatrix R - x • (1 : Matrix V V R)).det := by
  rw [signedDistCharpoly_def]
  change (Polynomial.evalRingHom x) _ = _
  rw [RingHom.map_det]
  congr 1; ext i j
  by_cases hij : i = j
  · subst hij; simp [Polynomial.coe_evalRingHom]
  · simp [Polynomial.coe_evalRingHom, hij]

/-- Evaluating `signedDistCharpoly G R` at `0` recovers `(G.distanceMatrix R).det`. -/
@[simp, grind =]
theorem eval_zero_signedDistCharpoly (G : SimpleGraph V) (R : Type*) [CommRing R] :
    (signedDistCharpoly G R).eval 0 = (G.distanceMatrix R).det := by
  rw [eval_signedDistCharpoly]; simp

/-- Graph isomorphisms preserve the characteristic polynomial of the distance matrix. -/
theorem Iso.charpoly_distanceMatrix_eq [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (R : Type*) [CommRing R] :
    (G.distanceMatrix R).charpoly = (H.distanceMatrix R).charpoly := by
  rw [← e.reindex_distanceMatrix R, Matrix.charpoly_reindex]

/-- Isomorphic finite simple graphs have equal signed distance characteristic polynomials. -/
theorem Iso.signedDistCharpoly_eq [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (R : Type*) [CommRing R] :
    signedDistCharpoly G R = signedDistCharpoly H R := by
  rw [signedDistCharpoly_eq_neg_one_pow_mul_charpoly,
    signedDistCharpoly_eq_neg_one_pow_mul_charpoly,
    Fintype.card_congr e.toEquiv, Iso.charpoly_distanceMatrix_eq e R]

/-- Isomorphic finite simple graphs have equal antitone real distance eigenvalue tuples. -/
theorem Iso.distEigenvalues_eq [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    distEigenvalues G = distEigenvalues H ∘ finCongr (Fintype.card_congr e.toEquiv) := by
  have hlist : List.ofFn (distEigenvalues G) = List.ofFn (distEigenvalues H) := by
    rw [distEigenvalues_def, distEigenvalues_def,
      ← (G.isHermitian_distanceMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀,
      ← (H.isHermitian_distanceMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀,
      Iso.charpoly_distanceMatrix_eq e ℝ]
  funext i
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hiW : i.val < Fintype.card W := Fintype.card_congr e.toEquiv ▸ i.isLt
  simp only [List.getElem?_ofFn, i.isLt, hiW, ↓reduceDIte, Option.some.injEq] at hget
  exact hget.trans (congrArg (distEigenvalues H) (Fin.ext rfl))

/-- Root-factorization of `signedDistCharpoly G ℝ` as `∏ i, (C (λᵢ) - X)`. -/
theorem signedDistCharpoly_real_eq_prod (G : SimpleGraph V) :
    signedDistCharpoly G ℝ =
      ∏ i : Fin (Fintype.card V), (Polynomial.C (distEigenvalues G i) - Polynomial.X) := by
  rw [signedDistCharpoly_eq_neg_one_pow_mul_charpoly, charpoly_distanceMatrix_real_eq_prod]
  have hpow : (-1 : ℝ[X]) ^ Fintype.card V = ∏ _i : Fin (Fintype.card V), (-1 : ℝ[X]) := by simp
  rw [hpow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ by ring

/-- Every real distance eigenvalue `distEigenvalues G i` is a root of
`(G.distanceMatrix ℝ).charpoly`. -/
@[simp, grind =]
theorem eval_charpoly_distanceMatrix_distEigenvalues (G : SimpleGraph V)
    (i : Fin (Fintype.card V)) :
    (G.distanceMatrix ℝ).charpoly.eval (distEigenvalues G i) = 0 := by
  rw [charpoly_distanceMatrix_real_eq_prod, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- Every real distance eigenvalue `distEigenvalues G i` is a root of
`signedDistCharpoly G ℝ`. -/
@[simp, grind =]
theorem eval_signedDistCharpoly_distEigenvalues (G : SimpleGraph V) (i : Fin (Fintype.card V)) :
    (signedDistCharpoly G ℝ).eval (distEigenvalues G i) = 0 := by
  rw [signedDistCharpoly_eq_neg_one_pow_mul_charpoly, Polynomial.eval_mul,
    eval_charpoly_distanceMatrix_distEigenvalues, mul_zero]

/-- The leading coefficient of `signedDistCharpoly G R` over any commutative ring `R` is
`(-1) ^ Fintype.card V`. -/
@[simp]
theorem leadingCoeff_signedDistCharpoly (G : SimpleGraph V) (R : Type*) [CommRing R] :
    (signedDistCharpoly G R).leadingCoeff = (-1 : R) ^ Fintype.card V := by
  nontriviality R
  rw [signedDistCharpoly_eq_neg_one_pow_mul_charpoly]
  have hmonic : (G.distanceMatrix R).charpoly.Monic := Matrix.charpoly_monic _
  have hc : (-1 : R[X]) ^ Fintype.card V = Polynomial.C ((-1 : R) ^ Fintype.card V) := by simp
  rw [hc, Polynomial.leadingCoeff_mul' (by
    rw [Polynomial.leadingCoeff_C, hmonic.leadingCoeff, mul_one]
    exact (isUnit_neg_one.pow _).ne_zero), Polynomial.leadingCoeff_C, hmonic.leadingCoeff, mul_one]

/-- Over any nontrivial commutative ring `R`, the natural degree of `signedDistCharpoly G R` equals
`Fintype.card V`. -/
@[simp, grind =]
theorem natDegree_signedDistCharpoly (G : SimpleGraph V) (R : Type*) [CommRing R] [Nontrivial R] :
    (signedDistCharpoly G R).natDegree = Fintype.card V := by
  rw [signedDistCharpoly_eq_neg_one_pow_mul_charpoly]
  have hmonic : (G.distanceMatrix R).charpoly.Monic := Matrix.charpoly_monic _
  have hc : (-1 : R[X]) ^ Fintype.card V = Polynomial.C ((-1 : R) ^ Fintype.card V) := by simp
  rw [hc, Polynomial.natDegree_mul' (by
    rw [Polynomial.leadingCoeff_C, hmonic.leadingCoeff, mul_one]
    exact (isUnit_neg_one.pow _).ne_zero), Polynomial.natDegree_C, zero_add,
    Matrix.charpoly_natDegree_eq_dim]

end DistanceSpectrum

end PaperLib.SimpleGraph
