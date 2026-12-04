module

public import PaperLib.KnotTheory.RandomDiagram.Splicing
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Connect-Sum Splicing, Pattern Sharpness Witnesses, and Uniform Ensembles

This module builds on `PaperLib.KnotTheory.RandomDiagram.Splicing` to deliver the standard Lean
axioms
connect-sum construction, admissibility sharpness theorems, and uniform `PMF` ensembles:
* explicit connect-sum splicing `PDCode.splice` preserving ensemble membership and strictly
  increasing pattern occurrence counts (`occurrenceCount_splice_ge`), yielding an unconditional
  standard Lean axioms infinite family `exists_chapmanDiagram_occurrenceCount_ge` attaining `≥ m`
  occurrences
  of any Chapman-admissible pattern in `ChapmanDiagram mode (mode.threshold + m * k)`;
* pattern-admissibility sharpness (`\label{prop:rd-pattern-sharpness}`(3)): zero occurrences for
  every non-planar, multi-component, or (in `.red`) non-reduced connected pattern, together with
  concrete witnesses `nonPlanarOneCompCode`, `hopfLinkCode`, and `figureEightLoopCode`;
* uniform `PMF` ensembles `labelledRootedDiagramPMF` and `chapmanDiagramPMF` together with the
  exact pushforward theorem `labelledRootedDiagramPMF_map_toChapmanDiagram`
  (`\label{cor:rd-uniform-pushforward}`).

## Main declarations

* `TauCeti.PDCode.spliceEquiv`, `TauCeti.PDCode.splice`,
  `TauCeti.PDCode.isSplicedEquiv_splice`, `TauCeti.PDCode.splice_isConnected`,
  `TauCeti.PDCode.occurrenceCount_splice_ge`,
  `TauCeti.PDCode.exists_chapmanDiagram_occurrenceCount_ge`.
* `TauCeti.PDCode.ChapmanDiagram.occurrenceCount_eq_zero_of_not_isPlanar`,
  `TauCeti.PDCode.ChapmanDiagram.occurrenceCount_eq_zero_of_crossingComponentCount_ne_one`,
  `TauCeti.PDCode.ChapmanDiagram.occurrenceCount_eq_zero_of_componentCount_ne_one`,
  `TauCeti.PDCode.ChapmanDiagram.occurrenceCount_eq_zero_of_not_isReduced`.
* `TauCeti.PDCode.nonPlanarOneCompCode`, `TauCeti.PDCode.hopfLinkCode`,
  `TauCeti.PDCode.figureEightLoopCode_not_isReduced`.
* `TauCeti.PDCode.labelledRootedDiagramPMF`, `TauCeti.PDCode.chapmanDiagramPMF`,
  `TauCeti.PDCode.labelledRootedDiagramPMF_map_toChapmanDiagram`.
-/

public section

open scoped Finset

namespace TauCeti

open Equiv Equiv.Perm

namespace PDCode

section ConnectSumSplice

variable {k m : ℕ}

/-- Canonical half-edge bijection `Fin (4 * k) ⊕ Fin (4 * m) ≃ Fin (4 * (k + m))` mapping `P`'s
crossings to `Fin.castAdd m` and `R`'s crossings to `Fin.natAdd k`. -/
def spliceEquiv (P : PDCode k) (R : PDCode m) :
    Fin (4 * k) ⊕ Fin (4 * m) ≃ Fin (4 * (k + m)) :=
  (Equiv.sumCongr ((crossingSlotEquiv k).trans P.halfEdge).symm
      ((crossingSlotEquiv m).trans R.halfEdge).symm).trans
    (((Equiv.sumProdDistrib (Fin k) (Fin m) (Fin 4)).symm.trans
      (Equiv.prodCongr finSumFinEquiv (Equiv.refl (Fin 4)))).trans
      (crossingSlotEquiv (k + m)))

theorem spliceEquiv_inl_crossing (P : PDCode k) (R : PDCode m) (i : Fin k) (s : Fin 4) :
    spliceEquiv P R (.inl (P.crossing i s)) = crossingSlotEquiv (k + m) (Fin.castAdd m i, s) := by
  simp [spliceEquiv, crossing_apply]

theorem spliceEquiv_inr_crossing (P : PDCode k) (R : PDCode m) (j : Fin m) (s : Fin 4) :
    spliceEquiv P R (.inr (R.crossing j s)) = crossingSlotEquiv (k + m) (Fin.natAdd k j, s) := by
  simp [spliceEquiv, crossing_apply]

/-- Explicit connect-sum splice of `(P, rP)^\circ` into the arc `{rR, R.edgePair.val rR}` of `R`,
producing a standardly half-edge labelled diagram code (`halfEdge = 1`) on `k + m` crossings. -/
def splice (P : PDCode k) (rP : Fin (4 * k)) (R : PDCode m) (rR : Fin (4 * m)) :
    PDCode (k + m) :=
  let a : Fin (4 * k) ⊕ Fin (4 * m) := .inl rP
  let b : Fin (4 * k) ⊕ Fin (4 * m) := .inl (P.edgePair.val rP)
  let u : Fin (4 * k) ⊕ Fin (4 * m) := .inr rR
  let v : Fin (4 * k) ⊕ Fin (4 * m) := .inr (R.edgePair.val rR)
  let α : Perm (Fin (4 * k) ⊕ Fin (4 * m)) :=
    Equiv.swap b u * Equiv.swap a v * Perm.sumCongr P.edgePair.val R.edgePair.val
  have hrP : rP ≠ P.edgePair.val rP := (P.edgePair.apply_ne rP).symm
  have hrR : rR ≠ R.edgePair.val rR := (R.edgePair.apply_ne rR).symm
  have hα_inv : Function.Involutive α := fun z ↦ by
    have hbu_l : Equiv.swap b u b = u := Equiv.swap_apply_left b u
    have hbu_r : Equiv.swap b u u = b := Equiv.swap_apply_right b u
    have hav_l : Equiv.swap a v a = v := Equiv.swap_apply_left a v
    have hav_r : Equiv.swap a v v = a := Equiv.swap_apply_right a v
    have hba : b ≠ a := fun h ↦ hrP (Sum.inl.inj h).symm
    have hbv : b ≠ v := Sum.inl_ne_inr
    have hau : a ≠ u := Sum.inl_ne_inr
    have huv : u ≠ v := fun h ↦ hrR (Sum.inr.inj h)
    rcases z with h | h
    · by_cases h1 : h = rP
      · subst h1
        change (Equiv.swap b u * Equiv.swap a v * Perm.sumCongr P.edgePair.val R.edgePair.val)
          (Equiv.swap b u (Equiv.swap a v b)) = a
        rw [Equiv.swap_apply_of_ne_of_ne hba hbv, hbu_l]
        change Equiv.swap b u (Equiv.swap a v v) = a
        rw [hav_r, Equiv.swap_apply_of_ne_of_ne hba.symm hau]
      by_cases h2 : h = P.edgePair.val rP
      · subst h2
        change (Equiv.swap b u * Equiv.swap a v * Perm.sumCongr P.edgePair.val R.edgePair.val)
          (Equiv.swap b u (Equiv.swap a v (Sum.inl (P.edgePair.val (P.edgePair.val rP))))) = b
        rw [P.edgePair.apply_apply]
        change Equiv.swap b u (Equiv.swap a v (Perm.sumCongr P.edgePair.val R.edgePair.val
          (Equiv.swap b u (Equiv.swap a v a)))) = b
        rw [hav_l, Equiv.swap_apply_of_ne_of_ne hbv.symm huv.symm]
        change Equiv.swap b u (Equiv.swap a v (Sum.inr (R.edgePair.val (R.edgePair.val rR)))) = b
        rw [R.edgePair.apply_apply]
        change Equiv.swap b u (Equiv.swap a v u) = b
        rw [Equiv.swap_apply_of_ne_of_ne hau.symm huv, hbu_r]
      have h1' : P.edgePair.val h ≠ rP := fun heq ↦ h2 (by rw [← heq, P.edgePair.apply_apply])
      have h2' : P.edgePair.val h ≠ P.edgePair.val rP := fun heq ↦ h1 (P.edgePair.val.injective heq)
      simp [α, a, b, u, v, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h1, h2, h1', h2']
    · by_cases h1 : h = rR
      · subst h1
        change Equiv.swap b u (Equiv.swap a v (Perm.sumCongr P.edgePair.val R.edgePair.val
          (Equiv.swap b u (Equiv.swap a v v)))) = u
        rw [hav_r, Equiv.swap_apply_of_ne_of_ne hba.symm hau]
        change Equiv.swap b u (Equiv.swap a v b) = u
        rw [Equiv.swap_apply_of_ne_of_ne hba hbv, hbu_l]
      by_cases h2 : h = R.edgePair.val rR
      · subst h2
        change Equiv.swap b u (Equiv.swap a v (Perm.sumCongr P.edgePair.val R.edgePair.val
          (Equiv.swap b u (Equiv.swap a v (Sum.inr (R.edgePair.val (R.edgePair.val rR))))))) = v
        rw [R.edgePair.apply_apply]
        change Equiv.swap b u (Equiv.swap a v (Perm.sumCongr P.edgePair.val R.edgePair.val
          (Equiv.swap b u (Equiv.swap a v u)))) = v
        rw [Equiv.swap_apply_of_ne_of_ne hau.symm huv, hbu_r]
        change Equiv.swap b u (Equiv.swap a v (Sum.inl (P.edgePair.val (P.edgePair.val rP)))) = v
        rw [P.edgePair.apply_apply]
        change Equiv.swap b u (Equiv.swap a v a) = v
        rw [hav_l, Equiv.swap_apply_of_ne_of_ne hbv.symm huv.symm]
      have h1' : R.edgePair.val h ≠ rR := fun heq ↦ h2 (by rw [← heq, R.edgePair.apply_apply])
      have h2' : R.edgePair.val h ≠ R.edgePair.val rR := fun heq ↦ h1 (R.edgePair.val.injective heq)
      simp [α, a, b, u, v, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h1, h2, h1', h2']
  have hα_fix : ∀ z, α z ≠ z := fun z ↦ by
    have hba : b ≠ a := fun h ↦ hrP (Sum.inl.inj h).symm
    have hbv : b ≠ v := Sum.inl_ne_inr
    have hau : a ≠ u := Sum.inl_ne_inr
    have huv : u ≠ v := fun h ↦ hrR (Sum.inr.inj h)
    rcases z with h | h
    · by_cases h1 : h = rP
      · subst h1
        change Equiv.swap b u (Equiv.swap a v b) ≠ a
        rw [Equiv.swap_apply_of_ne_of_ne hba hbv, Equiv.swap_apply_left]
        exact Sum.inr_ne_inl
      by_cases h2 : h = P.edgePair.val rP
      · subst h2
        change Equiv.swap b u (Equiv.swap a v (Sum.inl (P.edgePair.val (P.edgePair.val rP)))) ≠ b
        rw [P.edgePair.apply_apply]
        change Equiv.swap b u (Equiv.swap a v a) ≠ b
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbv.symm huv.symm]
        exact Sum.inr_ne_inl
      have h1' : P.edgePair.val h ≠ rP := fun heq ↦ h2 (by rw [← heq, P.edgePair.apply_apply])
      have h2' : P.edgePair.val h ≠ P.edgePair.val rP := fun heq ↦ h1 (P.edgePair.val.injective heq)
      simp [α, a, b, u, v, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h1', h2',
        P.edgePair.apply_ne h]
    · by_cases h1 : h = rR
      · subst h1
        change Equiv.swap b u (Equiv.swap a v v) ≠ u
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hba.symm hau]
        exact Sum.inl_ne_inr
      by_cases h2 : h = R.edgePair.val rR
      · subst h2
        change Equiv.swap b u (Equiv.swap a v (Sum.inr (R.edgePair.val (R.edgePair.val rR)))) ≠ v
        rw [R.edgePair.apply_apply]
        change Equiv.swap b u (Equiv.swap a v u) ≠ v
        rw [Equiv.swap_apply_of_ne_of_ne hau.symm huv, Equiv.swap_apply_right]
        exact Sum.inl_ne_inr
      have h1' : R.edgePair.val h ≠ rR := fun heq ↦ h2 (by rw [← heq, R.edgePair.apply_apply])
      have h2' : R.edgePair.val h ≠ R.edgePair.val rR := fun heq ↦ h1 (R.edgePair.val.injective heq)
      simp [α, a, b, u, v, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h1', h2',
        R.edgePair.apply_ne h]
  let Φ := spliceEquiv P R
  { halfEdge := 1
    edgePair := ⟨Φ.permCongr α, isPerfectMatching_iff.mpr
      ⟨fun x ↦ by simp [Equiv.permCongr_apply, hα_inv _],
        fun x heq ↦ hα_fix (Φ.symm x) (Φ.injective (by simpa [Equiv.permCongr_apply] using heq))⟩⟩
    crossinglessComponentCount := 0
    overPair := Fin.addCases P.overPair R.overPair }

@[simp]
theorem splice_halfEdge (P : PDCode k) (rP : Fin (4 * k)) (R : PDCode m) (rR : Fin (4 * m)) :
    (P.splice rP R rR).halfEdge = 1 := by
  unfold splice; rfl

@[simp]
theorem splice_crossinglessComponentCount (P : PDCode k) (rP : Fin (4 * k)) (R : PDCode m)
    (rR : Fin (4 * m)) : (P.splice rP R rR).crossinglessComponentCount = 0 := by
  unfold splice; rfl

@[simp]
theorem splice_overPair (P : PDCode k) (rP : Fin (4 * k)) (R : PDCode m) (rR : Fin (4 * m))
    (i : Fin (k + m)) :
    (P.splice rP R rR).overPair i = Fin.addCases P.overPair R.overPair i := by
  unfold splice; rfl

/-- `P.splice rP R rR` satisfies `IsSplicedEquiv` along `spliceEquiv P R`. -/
theorem isSplicedEquiv_splice (P : PDCode k) (rP : Fin (4 * k)) (R : PDCode m) (rR : Fin (4 * m)) :
    IsSplicedEquiv P rP R rR (P.splice rP R rR) (spliceEquiv P R) := by
  refine ⟨rfl, ?_, by unfold splice; rfl⟩
  refine Perm.ext fun x ↦ ?_
  obtain ⟨w, rfl⟩ := (spliceEquiv P R).surjective x
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  cases w with
  | inl h =>
    have hh := P.crossing_crossingIndex_slotIndex h
    conv_lhs => rw [← hh]
    conv_rhs => rw [← hh]
    rw [Perm.sumCongr_apply, Sum.map_inl, P.crossingRotation_apply_crossing,
      spliceEquiv_inl_crossing, spliceEquiv_inl_crossing]
    have hcr := (P.splice rP R rR).crossingRotation_apply_crossing
      (Fin.castAdd m (P.crossingIndex h)) (P.slotIndex h)
    simpa [crossing_apply] using hcr.symm
  | inr h =>
    have hh := R.crossing_crossingIndex_slotIndex h
    conv_lhs => rw [← hh]
    conv_rhs => rw [← hh]
    rw [Perm.sumCongr_apply, Sum.map_inr, R.crossingRotation_apply_crossing,
      spliceEquiv_inr_crossing, spliceEquiv_inr_crossing]
    have hcr := (P.splice rP R rR).crossingRotation_apply_crossing
      (Fin.natAdd k (R.crossingIndex h)) (R.slotIndex h)
    simpa [crossing_apply] using hcr.symm

/-- Splicing two connected diagrams produces a connected diagram. -/
theorem splice_isConnected {P : PDCode k} {rP : Fin (4 * k)} {R : PDCode m} {rR : Fin (4 * m)}
    (hP : P.toPermutationTriple.IsConnected) (hR : R.toPermutationTriple.IsConnected) :
    (P.splice rP R rR).toPermutationTriple.IsConnected := by
  set D := P.splice rP R rR
  set Φ := spliceEquiv P R
  have hspl := isSplicedEquiv_splice P rP R rR
  have hk : 0 < k := by have := hP.ne_zero; omega
  have hne : 4 * (k + m) ≠ 0 := by omega
  let H := Subgroup.closure ({D.crossingRotation, D.edgePair.val} : Set (Perm (Fin (4 * (k + m)))))
  have hrot_mem : D.crossingRotation ∈ H := Subgroup.subset_closure (by simp)
  have hedge_mem : D.edgePair.val ∈ H := Subgroup.subset_closure (by simp)
  have hP_orb : ∀ x y : Fin (4 * k), Φ (.inl y) ∈ MulAction.orbit H (Φ (.inl x)) := by
    intro x y
    have hpre := P.isPretransitive_deleteEdge hP rP
    obtain ⟨⟨g, hg⟩, hgx⟩ := hpre.exists_smul_eq x y
    revert x y hgx
    refine Subgroup.closure_induction (p := fun g _ ↦ ∀ x y : Fin (4 * k),
        g x = y → Φ (.inl y) ∈ MulAction.orbit H (Φ (.inl x))) ?_ ?_ ?_ ?_ hg
    · intro σ hσ x y hgx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
      rcases hσ with rfl | rfl
      · refine ⟨⟨D.crossingRotation, hrot_mem⟩, ?_⟩
        change D.crossingRotation (Φ (.inl x)) = Φ (.inl y)
        rw [← hspl.rot_conj, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
          Sum.map_inl]
        exact congrArg (fun z ↦ Φ (.inl z)) hgx
      · change (P.edgePair.val * Equiv.swap rP (P.edgePair.val rP)) x = y at hgx
        by_cases h1 : x = rP
        · subst h1
          have hy : y = x := by simpa [Perm.mul_apply] using hgx.symm
          subst hy; exact MulAction.mem_orbit_self _
        by_cases h2 : x = P.edgePair.val rP
        · subst h2
          have hy : y = P.edgePair.val rP := by simpa [Perm.mul_apply] using hgx.symm
          subst hy; exact MulAction.mem_orbit_self _
        · have hy : P.edgePair.val x = y := by
            simpa [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2] using hgx
          refine ⟨⟨D.edgePair.val, hedge_mem⟩, ?_⟩
          change D.edgePair.val (Φ (.inl x)) = Φ (.inl y)
          rw [← hspl.edge_conj, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.mul_apply,
            Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inl, hy]
          have h1' : y ≠ rP := fun heq ↦ h2 (by rw [← P.edgePair.apply_apply x, hy, heq])
          have h2' : y ≠ P.edgePair.val rP := fun heq ↦ h1 (P.edgePair.val.injective (hy.trans heq))
          have hne1 : (Sum.inl y : Fin (4 * k) ⊕ Fin (4 * m)) ≠ .inl rP :=
            fun heq ↦ h1' (Sum.inl.inj heq)
          have hne2 : (Sum.inl y : Fin (4 * k) ⊕ Fin (4 * m)) ≠ .inl (P.edgePair.val rP) :=
            fun heq ↦ h2' (Sum.inl.inj heq)
          rw [Equiv.swap_apply_of_ne_of_ne hne1 Sum.inl_ne_inr,
            Equiv.swap_apply_of_ne_of_ne hne2 Sum.inl_ne_inr]
    · intro x y hgx
      have : x = y := by simpa using hgx
      subst this; exact MulAction.mem_orbit_self _
    · intro σ₁ σ₂ _ _ ih₁ ih₂ x y hgx
      exact MulAction.mem_orbit_trans (ih₁ (σ₂ x) y (by simpa [Perm.mul_apply] using hgx))
        (ih₂ x (σ₂ x) rfl)
    · intro σ _ ih x y hgx
      exact MulAction.mem_orbit_symm.mp (ih y x (by simpa using congrArg σ hgx.symm))
  have hR_orb : ∀ x y : Fin (4 * m), Φ (.inr y) ∈ MulAction.orbit H (Φ (.inr x)) := by
    intro x y
    have hpre := R.isPretransitive_deleteEdge hR rR
    obtain ⟨⟨g, hg⟩, hgx⟩ := hpre.exists_smul_eq x y
    revert x y hgx
    refine Subgroup.closure_induction (p := fun g _ ↦ ∀ x y : Fin (4 * m),
        g x = y → Φ (.inr y) ∈ MulAction.orbit H (Φ (.inr x))) ?_ ?_ ?_ ?_ hg
    · intro σ hσ x y hgx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
      rcases hσ with rfl | rfl
      · refine ⟨⟨D.crossingRotation, hrot_mem⟩, ?_⟩
        change D.crossingRotation (Φ (.inr x)) = Φ (.inr y)
        rw [← hspl.rot_conj, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
          Sum.map_inr]
        exact congrArg (fun z ↦ Φ (.inr z)) hgx
      · change (R.edgePair.val * Equiv.swap rR (R.edgePair.val rR)) x = y at hgx
        by_cases h1 : x = rR
        · subst h1
          have hy : y = x := by simpa [Perm.mul_apply] using hgx.symm
          subst hy; exact MulAction.mem_orbit_self _
        by_cases h2 : x = R.edgePair.val rR
        · subst h2
          have hy : y = R.edgePair.val rR := by simpa [Perm.mul_apply] using hgx.symm
          subst hy; exact MulAction.mem_orbit_self _
        · have hy : R.edgePair.val x = y := by
            simpa [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2] using hgx
          refine ⟨⟨D.edgePair.val, hedge_mem⟩, ?_⟩
          change D.edgePair.val (Φ (.inr x)) = Φ (.inr y)
          rw [← hspl.edge_conj, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.mul_apply,
            Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inr, hy]
          have h1' : y ≠ rR := fun heq ↦ h2 (by rw [← R.edgePair.apply_apply x, hy, heq])
          have h2' : y ≠ R.edgePair.val rR := fun heq ↦ h1 (R.edgePair.val.injective (hy.trans heq))
          have hne1 : (Sum.inr y : Fin (4 * k) ⊕ Fin (4 * m)) ≠ .inr (R.edgePair.val rR) :=
            fun heq ↦ h2' (Sum.inr.inj heq)
          have hne2 : (Sum.inr y : Fin (4 * k) ⊕ Fin (4 * m)) ≠ .inr rR :=
            fun heq ↦ h1' (Sum.inr.inj heq)
          rw [Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl hne1,
            Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl hne2]
    · intro x y hgx
      have : x = y := by simpa using hgx
      subst this; exact MulAction.mem_orbit_self _
    · intro σ₁ σ₂ _ _ ih₁ ih₂ x y hgx
      exact MulAction.mem_orbit_trans (ih₁ (σ₂ x) y (by simpa [Perm.mul_apply] using hgx))
        (ih₂ x (σ₂ x) rfl)
    · intro σ _ ih x y hgx
      exact MulAction.mem_orbit_symm.mp (ih y x (by simpa using congrArg σ hgx.symm))
  have hbridge : Φ (.inr rR) ∈ MulAction.orbit H (Φ (.inl rP)) := by
    refine ⟨⟨D.edgePair.val, hedge_mem⟩, ?_⟩
    change D.edgePair.val (Φ (.inl rP)) = Φ (.inr rR)
    rw [← hspl.edge_conj, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    have hrP : rP ≠ P.edgePair.val rP := (P.edgePair.apply_ne rP).symm
    simp [Φ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hrP.symm]
  have hpre : MulAction.IsPretransitive H (Fin (4 * (k + m))) := by
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨wa, rfl⟩ := Φ.surjective a
    obtain ⟨wb, rfl⟩ := Φ.surjective b
    rw [← MulAction.mem_orbit_iff]
    cases wa with
    | inl xa =>
      cases wb with
      | inl xb => exact hP_orb xa xb
      | inr xb =>
        exact MulAction.mem_orbit_trans (hR_orb rR xb)
          (MulAction.mem_orbit_trans hbridge (hP_orb xa rP))
    | inr xa =>
      cases wb with
      | inl xb =>
        exact MulAction.mem_orbit_trans (hP_orb rP xb)
          (MulAction.mem_orbit_trans (MulAction.mem_orbit_symm.mp hbridge) (hR_orb xa rR))
      | inr xb => exact hR_orb xa xb
  rw [PermutationTriple.isConnected_iff, ← PermutationTriple.closure_pair_eq_monodromyGroup,
    toPermutationTriple_σ0, toPermutationTriple_σ1]
  exact ⟨hne, hpre⟩

/-- Canonical occurrence of `(P, rP)^\circ` inside
`(P.splice rP R rR, spliceEquiv P R (.inr rR))`. -/
def spliceSelfOccurrence (P : PDCode k) (rP : Fin (4 * k)) (R : PDCode m) (rR : Fin (4 * m)) :
    PatternOccurrence P rP (P.splice rP R rR) (spliceEquiv P R (.inr rR)) where
  crossingMap := ⟨Fin.castAdd m, Fin.castAdd_injective k m⟩
  slotShift := fun _ ↦ 0
  over_pres := fun i s ↦ by
    have h1 : (Equiv.symm (1 : Perm (Fin (4 * (k + m))))) = 1 := rfl
    simp [isOver_def, halfEdgeIsOver_def, crossing_apply, splice_halfEdge, splice_overPair, h1,
      Fin.addCases_left]
  internal_edge := fun h hr hre ↦ by
    have hspl := isSplicedEquiv_splice P rP R rR
    have hcr (z : Fin (4 * k)) :
        (P.splice rP R rR).crossing (Fin.castAdd m (P.crossingIndex z)) (P.slotIndex z + 0) =
          spliceEquiv P R (.inl z) := by
      conv_rhs => rw [← P.crossing_crossingIndex_slotIndex z]
      rw [spliceEquiv_inl_crossing, crossing_apply, splice_halfEdge, Perm.one_apply, add_zero]
    simp only [Function.Embedding.coeFn_mk, hcr]
    rw [← hspl.edge_conj, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    have h1' : P.edgePair.val h ≠ rP := fun heq ↦ hre (by rw [← heq, P.edgePair.apply_apply])
    have h2' : P.edgePair.val h ≠ P.edgePair.val rP := fun heq ↦ hr (P.edgePair.val.injective heq)
    simp [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h1', h2']
  root_not_mem := fun i heq ↦ by
    have h1 : (Equiv.symm (1 : Perm (Fin (4 * (k + m))))) = 1 := rfl
    have hcr : (P.splice rP R rR).crossingIndex (spliceEquiv P R (.inr rR)) =
        Fin.natAdd k (R.crossingIndex rR) := by
      conv_lhs => rw [← R.crossing_crossingIndex_slotIndex rR]
      rw [spliceEquiv_inr_crossing, crossingIndex_def, splice_halfEdge, h1, Perm.one_apply,
        Equiv.symm_apply_apply]
    rw [hcr] at heq
    have hv := congrArg Fin.val heq
    simp only [Fin.val_natAdd, Function.Embedding.coeFn_mk, Fin.val_castAdd] at hv
    omega

/-- Lift any occurrence `ι` of `(P, rP)^\circ` in `(R, rR)` to an occurrence in
`(P.splice rP R rR, spliceEquiv P R (.inr rR))`. -/
def spliceLiftOccurrence (P : PDCode k) (rP : Fin (4 * k)) (R : PDCode m) (rR : Fin (4 * m))
    (ι : PatternOccurrence P rP R rR) :
    PatternOccurrence P rP (P.splice rP R rR) (spliceEquiv P R (.inr rR)) where
  crossingMap := ι.crossingMap.trans ⟨Fin.natAdd k, Fin.natAdd_injective m k⟩
  slotShift := ι.slotShift
  over_pres := fun i s ↦ by
    have h := ι.over_pres i s
    simp only [Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, halfEdgeIsOver_crossing,
      isOver_def, splice_overPair, Fin.addCases_right] at h ⊢
    exact h
  internal_edge := fun h hr hre ↦ by
    have hspl := isSplicedEquiv_splice P rP R rR
    have hcr (z : Fin (4 * k)) :
        (P.splice rP R rR).crossing (Fin.natAdd k (ι.crossingMap (P.crossingIndex z)))
            (P.slotIndex z + ι.slotShift (P.crossingIndex z)) =
          spliceEquiv P R (.inr (ι.halfEdgeMap z)) := by
      rw [PatternOccurrence.halfEdgeMap_def, spliceEquiv_inr_crossing, crossing_apply,
        splice_halfEdge, Perm.one_apply]
    simp only [Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, hcr]
    rw [← hspl.edge_conj, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    have h1 : ι.halfEdgeMap h ≠ rR := ι.halfEdgeMap_ne_root h
    have h2 : ι.halfEdgeMap h ≠ R.edgePair.val rR := fun heq ↦ by
      have hint := ι.halfEdgeMap_internal_edge hr hre
      rw [heq, R.edgePair.apply_apply] at hint
      exact ι.halfEdgeMap_ne_root (P.edgePair.val h) hint.symm
    have h1' : R.edgePair.val (ι.halfEdgeMap h) ≠ rR := fun heq ↦
      h2 (by calc ι.halfEdgeMap h = R.edgePair.val (R.edgePair.val (ι.halfEdgeMap h)) :=
            (R.edgePair.apply_apply _).symm
          _ = R.edgePair.val rR := by rw [heq])
    have h2' : R.edgePair.val (ι.halfEdgeMap h) ≠ R.edgePair.val rR :=
      fun heq ↦ h1 (R.edgePair.val.injective heq)
    have hne1 : (Sum.inr (R.edgePair.val (ι.halfEdgeMap h)) : Fin (4 * k) ⊕ Fin (4 * m)) ≠
        .inr (R.edgePair.val rR) := fun heq ↦ h2' (Sum.inr.inj heq)
    have hne2 : (Sum.inr (R.edgePair.val (ι.halfEdgeMap h)) : Fin (4 * k) ⊕ Fin (4 * m)) ≠
        .inr rR := fun heq ↦ h1' (Sum.inr.inj heq)
    rw [Perm.mul_apply, Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inr,
      Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl hne1,
      Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl hne2,
      ι.halfEdgeMap_internal_edge hr hre]
  root_not_mem := fun i heq ↦ by
    have h1 : (Equiv.symm (1 : Perm (Fin (4 * (k + m))))) = 1 := rfl
    have hcr : (P.splice rP R rR).crossingIndex (spliceEquiv P R (.inr rR)) =
        Fin.natAdd k (R.crossingIndex rR) := by
      conv_lhs => rw [← R.crossing_crossingIndex_slotIndex rR]
      rw [spliceEquiv_inr_crossing, crossingIndex_def, splice_halfEdge, h1, Perm.one_apply,
        Equiv.symm_apply_apply]
    rw [hcr] at heq
    exact ι.root_not_mem i (Fin.natAdd_injective m k heq)

/-- Splicing `(P, rP)^\circ` into the root arc of `(R, rR)` strictly increases `occurrenceCount`
by at least `1`. -/
theorem occurrenceCount_splice_ge {P : PDCode k} {rP : Fin (4 * k)} (hk : 1 ≤ k)
    (R : PDCode m) (rR : Fin (4 * m)) :
    P.occurrenceCount rP R rR + 1 ≤
      P.occurrenceCount rP (P.splice rP R rR) (spliceEquiv P R (.inr rR)) := by
  classical
  let f : Option (PatternOccurrence P rP R rR) →
      PatternOccurrence P rP (P.splice rP R rR) (spliceEquiv P R (.inr rR)) :=
    Option.elim' (spliceSelfOccurrence P rP R rR) (spliceLiftOccurrence P rP R rR)
  have hinj : Function.Injective f := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some ι =>
        have h0 := congrArg (fun o ↦ (o.crossingMap ⟨0, hk⟩).val) hab
        simp [f, spliceSelfOccurrence, spliceLiftOccurrence] at h0
        omega
    | some ι₁ =>
      cases b with
      | none =>
        have h0 := congrArg (fun o ↦ (o.crossingMap ⟨0, hk⟩).val) hab
        simp [f, spliceSelfOccurrence, spliceLiftOccurrence] at h0
        omega
      | some ι₂ =>
        congr 1
        ext i
        · have hi := congrArg (fun o ↦ o.crossingMap i) hab
          simp only [f, Option.elim'_some, spliceLiftOccurrence, Function.Embedding.trans_apply,
            Function.Embedding.coeFn_mk] at hi
          exact congrArg Fin.val (Fin.natAdd_injective m k hi)
        · exact congrArg (fun o ↦ (o.slotShift i).val) hab
  rw [occurrenceCount_def, occurrenceCount_def]
  simpa [Fintype.card_option] using Fintype.card_le_of_injective f hinj

/-- **Infinite-family base case for Chapman's pattern theorem (under standard Lean axioms)**: for
  every mode
`mode ∈ {.gen, .red}`, every Chapman-admissible `(P, rP)` on `k` crossings, and every `m : ℕ`,
there exists a diagram class `C : ChapmanDiagram mode (mode.threshold + m * k)` containing at
least `m` occurrences of `(P, rP)^\circ`. -/
theorem exists_chapmanDiagram_occurrenceCount_ge (mode : DiagramMode) {k : ℕ}
    (P : PDCode k) (rP : Fin (4 * k)) (hP : P.IsChapmanAdmissible mode rP) (m : ℕ) :
    ∃ C : ChapmanDiagram mode (mode.threshold + m * k), m ≤ C.occurrenceCount P rP := by
  have hP_conn : P.toPermutationTriple.IsConnected := hP.isConnected
  obtain ⟨hk, hP_plan, hP_comp, _, _, hP_red⟩ := isChapmanAdmissible_iff.mp hP
  have hP_cc : P.crossingComponentCount = 1 :=
    ((P.componentCount_eq_one_iff_of_pos hk).mp hP_comp).1
  have hstep : ∀ t : ℕ, ∃ x : LabelledRootedDiagram mode (mode.threshold + t * k),
      t ≤ P.occurrenceCount rP x.1.1 x.1.2 := by
    intro t
    induction t with
    | zero =>
      obtain ⟨C₀⟩ := (nonempty_chapmanDiagram_iff mode (mode.threshold + 0 * k)).mpr (by omega)
      obtain ⟨x₀, _⟩ := toChapmanDiagram_surjective mode (mode.threshold + 0 * k) C₀
      exact ⟨x₀, Nat.zero_le _⟩
    | succ t ih =>
      obtain ⟨x, hx⟩ := ih
      have hth_pos : 1 ≤ mode.threshold := by
        cases mode
        · rw [DiagramMode.threshold_gen]
        · rw [DiagramMode.threshold_red]; omega
      have hn' : 1 ≤ mode.threshold + t * k := by omega
      have hR_cc : x.1.1.crossingComponentCount = 1 :=
        ((x.1.1.componentCount_eq_one_iff_of_pos hn').mp x.2.2.2.1).1
      have hR_conn : x.1.1.toPermutationTriple.IsConnected :=
        isConnected_toPermutationTriple_of_crossingComponentCount_eq_one hR_cc
      let D := P.splice rP x.1.1 x.1.2
      let rD := spliceEquiv P x.1.1 (.inr x.1.2)
      have hspl := isSplicedEquiv_splice P rP x.1.1 x.1.2
      have hD_conn : D.toPermutationTriple.IsConnected := splice_isConnected hP_conn hR_conn
      have hD_plan : D.IsPlanar :=
        (hspl.isPlanar_iff hP_conn hR_conn hD_conn).mpr ⟨hP_plan, x.2.2.1⟩
      have hD_cc : D.crossingComponentCount = 1 := by
        rw [hspl.crossingComponentCount_eq, hP_cc, hR_cc]
      have hD_comp : D.componentCount = 1 := by
        rw [D.componentCount_eq, hD_cc, splice_crossinglessComponentCount]
      have hD_red : mode = .red → D.IsReduced := fun hm ↦
        (hspl.isReduced_iff hP_conn hR_conn hP_plan x.2.2.1).mpr
          ⟨hP_red hm, x.2.2.2.2 hm⟩
      have hcnt : t + 1 ≤ P.occurrenceCount rP D rD :=
        le_trans (Nat.add_le_add_right hx 1)
          (occurrenceCount_splice_ge (P := P) (rP := rP) hk x.1.1 x.1.2)
      have heq : k + (mode.threshold + t * k) = mode.threshold + (t + 1) * k := by ring
      let x' : LabelledRootedDiagram mode (k + (mode.threshold + t * k)) :=
        ⟨(D, rD), rfl, hD_plan, hD_comp, hD_red⟩
      have htrans : ∀ {a b : ℕ} (h : a = b) (y : LabelledRootedDiagram mode a),
          P.occurrenceCount rP (h ▸ y).1.1 (h ▸ y).1.2 = P.occurrenceCount rP y.1.1 y.1.2 := by
        intro a b h y; subst h; rfl
      exact ⟨heq ▸ x', by rw [htrans heq x']; exact hcnt⟩
  obtain ⟨x, hx⟩ := hstep m
  refine ⟨toChapmanDiagram mode _ x, ?_⟩
  simpa using hx

end ConnectSumSplice

section SharpnessWitnesses

/-- **Planarity sharpness (`\label{prop:rd-pattern-sharpness}`(3))**: any connected non-planar
pattern has `occurrenceCount = 0` on every diagram in `ChapmanDiagram mode n`. -/
theorem ChapmanDiagram.occurrenceCount_eq_zero_of_not_isPlanar (mode : DiagramMode) {k n : ℕ}
    {P : PDCode k} {rP : Fin (4 * k)} (hP_conn : P.toPermutationTriple.IsConnected)
    (hnot : ¬ P.IsPlanar) (C : ChapmanDiagram mode n) :
    C.occurrenceCount P rP = 0 := by
  obtain ⟨x, rfl⟩ := toChapmanDiagram_surjective mode n C
  rw [ChapmanDiagram.occurrenceCount_toChapmanDiagram, occurrenceCount_def,
    Fintype.card_eq_zero_iff]
  refine ⟨fun ι ↦ ?_⟩
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 x.1.2
  have hD_conn : x.1.1.toPermutationTriple.IsConnected :=
    isConnected_toPermutationTriple_of_crossingComponentCount_eq_one
      ((x.1.1.componentCount_eq_one_iff_of_pos hn).mp x.2.2.2.1).1
  exact hnot ((ι.isPlanar_iff hP_conn hD_conn).mp x.2.2.1).1

/-- **Component-count sharpness (`\label{prop:rd-pattern-sharpness}`(3))**: any pattern on `k ≥ 1`
crossings with `P.crossingComponentCount ≠ 1` has `occurrenceCount = 0` on every diagram in
`ChapmanDiagram mode n`. -/
theorem ChapmanDiagram.occurrenceCount_eq_zero_of_crossingComponentCount_ne_one
    (mode : DiagramMode) {k n : ℕ} {P : PDCode k} {rP : Fin (4 * k)}
    (hnot : P.crossingComponentCount ≠ 1) (C : ChapmanDiagram mode n) :
    C.occurrenceCount P rP = 0 := by
  obtain ⟨x, rfl⟩ := toChapmanDiagram_surjective mode n C
  rw [ChapmanDiagram.occurrenceCount_toChapmanDiagram, occurrenceCount_def,
    Fintype.card_eq_zero_iff]
  refine ⟨fun ι ↦ ?_⟩
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 x.1.2
  have hD_cc : x.1.1.crossingComponentCount = 1 :=
    ((x.1.1.componentCount_eq_one_iff_of_pos hn).mp x.2.2.2.1).1
  have hD_conn : x.1.1.toPermutationTriple.IsConnected :=
    isConnected_toPermutationTriple_of_crossingComponentCount_eq_one hD_cc
  have hadd := ι.crossingComponentCount_eq hD_conn
  have hR_pos : 1 ≤ (ι.exteriorCode hD_conn).crossingComponentCount := by
    have hm : 1 ≤ n - k := by have := ι.lt_crossings; omega
    have : Nonempty (Quotient (SameCycle.setoid (ι.exteriorCode hD_conn).componentPerm)) :=
      ⟨Quotient.mk _ ⟨0, by omega⟩⟩
    have hpos : 0 < orbitCount (ι.exteriorCode hD_conn).componentPerm := by
      rw [orbitCount_def]; exact Nat.card_pos
    have h2 := (ι.exteriorCode hD_conn).two_mul_crossingComponentCount
    omega
  have hP_pos : 1 ≤ P.crossingComponentCount := by
    have : Nonempty (Quotient (SameCycle.setoid P.componentPerm)) := ⟨Quotient.mk _ rP⟩
    have hpos : 0 < orbitCount P.componentPerm := by rw [orbitCount_def]; exact Nat.card_pos
    have h2 := P.two_mul_crossingComponentCount
    omega
  omega

/-- **Component-count sharpness (`\label{prop:rd-pattern-sharpness}`(3))**: any pattern with
`P.crossinglessComponentCount = 0` and `P.componentCount ≠ 1` has `occurrenceCount = 0` on every
diagram in `ChapmanDiagram mode n`. -/
theorem ChapmanDiagram.occurrenceCount_eq_zero_of_componentCount_ne_one
    (mode : DiagramMode) {k n : ℕ} {P : PDCode k} {rP : Fin (4 * k)}
    (h0 : P.crossinglessComponentCount = 0) (hnot : P.componentCount ≠ 1)
    (C : ChapmanDiagram mode n) :
    C.occurrenceCount P rP = 0 :=
  C.occurrenceCount_eq_zero_of_crossingComponentCount_ne_one mode
    (fun hcc ↦ hnot (by rw [P.componentCount_eq, hcc, h0]))

/-- **Reducedness sharpness (`\label{prop:rd-pattern-sharpness}`(3))**: any connected non-reduced
pattern has `occurrenceCount = 0` on every reduced diagram in `ChapmanDiagram .red n`. -/
theorem ChapmanDiagram.occurrenceCount_eq_zero_of_not_isReduced {k n : ℕ}
    {P : PDCode k} {rP : Fin (4 * k)} (hP_conn : P.toPermutationTriple.IsConnected)
    (hnot : ¬ P.IsReduced) (C : ChapmanDiagram .red n) :
    C.occurrenceCount P rP = 0 := by
  obtain ⟨x, rfl⟩ := toChapmanDiagram_surjective .red n C
  rw [ChapmanDiagram.occurrenceCount_toChapmanDiagram, occurrenceCount_def,
    Fintype.card_eq_zero_iff]
  refine ⟨fun ι ↦ ?_⟩
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 x.1.2
  have hD_conn : x.1.1.toPermutationTriple.IsConnected :=
    isConnected_toPermutationTriple_of_crossingComponentCount_eq_one
      ((x.1.1.componentCount_eq_one_iff_of_pos hn).mp x.2.2.2.1).1
  exact hnot ((ι.isReduced_iff hP_conn hD_conn x.2.2.1).mp (x.2.2.2.2 rfl)).1

private def nonPlanarOneCompFun : Fin 8 → Fin 8
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 6
  | ⟨2, _⟩ => 5
  | ⟨3, _⟩ => 7
  | ⟨4, _⟩ => 0
  | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => 1
  | ⟨7, _⟩ => 3

/-- Concrete `2`-crossing connected `1`-component non-planar (toroidal) diagram code witnessing
sharpness of the planarity hypothesis in Chapman's pattern theorem. -/
def nonPlanarOneCompCode : PDCode 2 where
  halfEdge := 1
  edgePair := ⟨⟨nonPlanarOneCompFun, nonPlanarOneCompFun,
      by decide, by decide⟩, isPerfectMatching_iff.mpr ⟨by decide, by decide⟩⟩
  crossinglessComponentCount := 0
  overPair := fun _ ↦ false

private theorem crossingRotation_fin8_val (D : PDCode 2) (h1 : D.halfEdge = 1) (x : Fin 8) :
    D.crossingRotation x = crossingSlotEquiv 2 (D.crossingIndex x, D.slotIndex x + 1) := by
  conv_lhs => rw [← D.crossing_crossingIndex_slotIndex x]
  rw [D.crossingRotation_apply_crossing, crossing_apply, h1, Perm.one_apply]

private def rot8 (x : Fin 8) : Fin 8 :=
  ⟨4 * (x.val / 4) + (x.val % 4 + 1) % 4, by omega⟩

private theorem crossingRotation_of_halfEdge_one (D : PDCode 2) (h1 : D.halfEdge = 1)
    (x : Fin 8) : D.crossingRotation x = rot8 x := by
  have hsymm1 : (Equiv.symm (1 : Perm (Fin 8))) = 1 := rfl
  rw [crossingRotation_fin8_val D h1 x]
  apply Fin.ext
  rw [crossingSlotEquiv_apply_val, crossingIndex_def, slotIndex_def, h1, hsymm1, Perm.one_apply]
  have hx := crossingSlotEquiv_apply_val (n := 2) ((crossingSlotEquiv 2).symm x).1
    ((crossingSlotEquiv 2).symm x).2
  rw [Equiv.apply_symm_apply] at hx
  have hq : ((crossingSlotEquiv 2).symm x).1.val = x.val / 4 := by omega
  have hr : ((crossingSlotEquiv 2).symm x).2.val = x.val % 4 := by omega
  simp only [rot8, Fin.val_add, Fin.val_one, hq, hr]
  omega

private theorem componentPerm_of_halfEdge_one (D : PDCode 2) (h1 : D.halfEdge = 1) (x : Fin 8) :
    D.componentPerm x = rot8 (rot8 (D.edgePair.val x)) := by
  rw [componentPerm_def, Perm.mul_apply, ← D.crossingRotation_sq, sq, Perm.mul_apply,
    crossingRotation_of_halfEdge_one D h1, crossingRotation_of_halfEdge_one D h1]

private theorem facePerm_of_halfEdge_one (D : PDCode 2) (h1 : D.halfEdge = 1) (x : Fin 8) :
    D.facePerm x = D.edgePair.val (rot8 x) := by
  rw [facePerm_def, Perm.mul_apply, crossingRotation_of_halfEdge_one D h1]

private theorem nonPlanarOneCompCode_componentPerm_apply (x : Fin 8) :
    nonPlanarOneCompCode.componentPerm x = rot8 (rot8 (nonPlanarOneCompFun x)) :=
  componentPerm_of_halfEdge_one nonPlanarOneCompCode (by unfold nonPlanarOneCompCode; rfl) x

private theorem nonPlanarOneCompCode_facePerm_apply (x : Fin 8) :
    nonPlanarOneCompCode.facePerm x = nonPlanarOneCompFun (rot8 x) :=
  facePerm_of_halfEdge_one nonPlanarOneCompCode (by unfold nonPlanarOneCompCode; rfl) x

/-- `nonPlanarOneCompCode` has `1` link component. -/
theorem nonPlanarOneCompCode_componentCount : nonPlanarOneCompCode.componentCount = 1 := by
  have hcc : nonPlanarOneCompCode.crossingComponentCount = 1 := by
    rw [crossingComponentCount_eq_one_iff]
    set κ := nonPlanarOneCompCode.componentPerm
    have hκ (x : Fin 8) : κ x = rot8 (rot8 (nonPlanarOneCompFun x)) :=
      nonPlanarOneCompCode_componentPerm_apply x
    have hκ_pow (n : ℕ) (x : Fin 8) :
        (κ ^ n) x = (fun y ↦ rot8 (rot8 (nonPlanarOneCompFun y)))^[n] x := by
      induction n generalizing x with
      | zero => rfl
      | succ n ih => rw [pow_succ', Perm.mul_apply, ih, Function.iterate_succ_apply', hκ]
    have h0 : ∀ x : Fin 8, κ.SameCycle x 0 ∨ κ.SameCycle x 4 := by
      intro x
      have hstep : ∀ y : Fin 8, ∃ t : Fin 4,
          (fun z ↦ rot8 (rot8 (nonPlanarOneCompFun z)))^[t.val] y = 0 ∨
          (fun z ↦ rot8 (rot8 (nonPlanarOneCompFun z)))^[t.val] y = 4 := by decide
      obtain ⟨t, ht | ht⟩ := hstep x
      · exact .inl ⟨t.val, by rw [zpow_natCast, hκ_pow]; exact ht⟩
      · exact .inr ⟨t.val, by rw [zpow_natCast, hκ_pow]; exact ht⟩
    have hord : κ ^ 4 = 1 := by
      refine Perm.ext fun x ↦ ?_
      rw [hκ_pow, Perm.one_apply]
      revert x; decide
    have h04 : ¬ κ.SameCycle 0 4 := by
      rintro ⟨m, hm⟩
      have h4 : κ ^ (4 : ℤ) = 1 := by exact_mod_cast hord
      have hdiv : m = 4 * (m / 4) + m % 4 := (Int.mul_ediv_add_emod m 4).symm
      rw [hdiv, zpow_add, zpow_mul, h4, one_zpow, one_mul] at hm
      have hrm : (m % 4).toNat < 4 := by omega
      have hto : ((m % 4).toNat : ℤ) = m % 4 := Int.toNat_of_nonneg (by omega)
      rw [← hto, zpow_natCast, hκ_pow] at hm
      have hfin : ∀ t : Fin 4,
          (fun z ↦ rot8 (rot8 (nonPlanarOneCompFun z)))^[t.val] 0 ≠ 4 := by decide
      exact hfin ⟨(m % 4).toNat, hrm⟩ hm
    rw [orbitCount_def]
    let e : Quotient (SameCycle.setoid κ) ≃ Bool :=
      { toFun := Quotient.lift (fun x ↦ decide (κ.SameCycle x 0)) fun a b hab ↦
          decide_eq_decide.mpr ⟨fun ha ↦ hab.symm.trans ha, fun hb ↦ hab.trans hb⟩
        invFun := fun b ↦ if b then Quotient.mk _ 0 else Quotient.mk _ 4
        left_inv := fun q ↦ by
          induction q using Quotient.inductionOn with
          | h x =>
            rcases h0 x with hx0 | hx4
            · simp only [Quotient.lift_mk, decide_eq_true hx0, ↓reduceIte]
              exact Quotient.sound hx0.symm
            · have hnx0 : ¬ κ.SameCycle x 0 := fun h ↦ h04 (h.symm.trans hx4)
              simp only [Quotient.lift_mk, decide_eq_false hnx0, Bool.false_eq_true, ↓reduceIte]
              exact Quotient.sound hx4.symm
        right_inv := fun b ↦ by
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, Quotient.lift_mk, decide_eq_false_iff_not]
            exact fun h ↦ h04 h.symm
          · simp [SameCycle.refl] }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
  rw [nonPlanarOneCompCode.componentCount_eq, hcc]
  unfold nonPlanarOneCompCode; rfl

/-- `nonPlanarOneCompCode` has connected underlying permutation triple. -/
theorem nonPlanarOneCompCode_isConnected :
    nonPlanarOneCompCode.toPermutationTriple.IsConnected :=
  isConnected_toPermutationTriple_of_crossingComponentCount_eq_one
    ((nonPlanarOneCompCode.componentCount_eq_one_iff_of_pos (by decide)).mp
      nonPlanarOneCompCode_componentCount).1

/-- `nonPlanarOneCompCode` is non-planar (has only `2` faces instead of `2 + 2 = 4`). -/
theorem nonPlanarOneCompCode_not_isPlanar : ¬ nonPlanarOneCompCode.IsPlanar := by
  rw [isPlanar_iff_faceCount_eq_of_isConnected nonPlanarOneCompCode_isConnected, faceCount_def]
  set φ := nonPlanarOneCompCode.facePerm
  have hφ_pow (n : ℕ) (x : Fin 8) :
      (φ ^ n) x = (fun y ↦ nonPlanarOneCompFun (rot8 y))^[n] x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, ih, Function.iterate_succ_apply',
        nonPlanarOneCompCode_facePerm_apply]
  have h1 : ∀ x : Fin 8, φ.SameCycle x 0 ∨ φ.SameCycle x 1 := by
    intro x
    have hstep : ∀ y : Fin 8, ∃ t : Fin 6,
        (fun z ↦ nonPlanarOneCompFun (rot8 z))^[t.val] y = 0 ∨
        (fun z ↦ nonPlanarOneCompFun (rot8 z))^[t.val] y = 1 := by decide
    obtain ⟨t, ht | ht⟩ := hstep x
    · exact .inl ⟨t.val, by rw [zpow_natCast, hφ_pow]; exact ht⟩
    · exact .inr ⟨t.val, by rw [zpow_natCast, hφ_pow]; exact ht⟩
  have hle : orbitCount φ ≤ 2 := by
    rw [orbitCount_def]
    let f : Bool → Quotient (SameCycle.setoid φ) :=
      fun b ↦ if b then Quotient.mk _ 0 else Quotient.mk _ 1
    have hsurj : Function.Surjective f := fun q ↦ by
      induction q using Quotient.inductionOn with
      | h x =>
        rcases h1 x with hx0 | hx1
        · exact ⟨true, Quotient.sound hx0.symm⟩
        · exact ⟨false, Quotient.sound hx1.symm⟩
    simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_surjective f hsurj
  omega

private def hopfLinkFun : Fin 8 → Fin 8
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 7
  | ⟨2, _⟩ => 6
  | ⟨3, _⟩ => 5
  | ⟨4, _⟩ => 0
  | ⟨5, _⟩ => 3
  | ⟨6, _⟩ => 2
  | ⟨7, _⟩ => 1

/-- Concrete `2`-crossing planar connected `2`-component Hopf link diagram code witnessing
sharpness of the `1`-component hypothesis in Chapman's pattern theorem. -/
def hopfLinkCode : PDCode 2 where
  halfEdge := 1
  edgePair := ⟨⟨hopfLinkFun, hopfLinkFun,
      by decide, by decide⟩, isPerfectMatching_iff.mpr ⟨by decide, by decide⟩⟩
  crossinglessComponentCount := 0
  overPair := fun _ ↦ false

@[simp]
theorem hopfLinkCode_crossinglessComponentCount : hopfLinkCode.crossinglessComponentCount = 0 := by
  unfold hopfLinkCode; rfl

private theorem hopfLinkCode_componentPerm_apply (x : Fin 8) :
    hopfLinkCode.componentPerm x = rot8 (rot8 (hopfLinkFun x)) :=
  componentPerm_of_halfEdge_one hopfLinkCode (by unfold hopfLinkCode; rfl) x

/-- `hopfLinkCode` has `2` link components (`crossingComponentCount = 2 ≠ 1`). -/
theorem hopfLinkCode_componentCount : hopfLinkCode.componentCount = 2 := by
  have hcc : hopfLinkCode.crossingComponentCount = 2 := by
    set κ := hopfLinkCode.componentPerm
    have hκ (x : Fin 8) : κ x = rot8 (rot8 (hopfLinkFun x)) :=
      hopfLinkCode_componentPerm_apply x
    have hsq : κ ^ 2 = 1 := by
      refine Perm.ext fun x ↦ ?_
      rw [sq, Perm.mul_apply, hκ, hκ, Perm.one_apply]
      revert x; decide
    have hsc (x y : Fin 8) : κ.SameCycle x y ↔ y = x ∨ y = rot8 (rot8 (hopfLinkFun x)) := by
      constructor
      · rintro ⟨m, rfl⟩
        have h2 : κ ^ (2 : ℤ) = 1 := by exact_mod_cast hsq
        have hm : m = 2 * (m / 2) + m % 2 := (Int.mul_ediv_add_emod m 2).symm
        rw [hm, zpow_add, zpow_mul, h2, one_zpow, one_mul]
        have hrem : m % 2 = 0 ∨ m % 2 = 1 := by omega
        rcases hrem with h0 | h1
        · left; rw [h0]; simp
        · right; rw [h1, zpow_one, hκ]
      · rintro (rfl | rfl)
        · exact SameCycle.refl _ _
        · exact ⟨1, by rw [zpow_one, hκ]⟩
    have horb : orbitCount κ = 4 := by
      rw [orbitCount_def]
      let rep : Fin 4 → Fin 8 := ![0, 1, 2, 3]
      let f : Fin 4 → Quotient (SameCycle.setoid κ) := fun i ↦ Quotient.mk _ (rep i)
      have hbij : Function.Bijective f := by
        constructor
        · intro i j hij
          have h := (hsc (rep i) (rep j)).mp (Quotient.exact hij)
          have hdec : ∀ a b : Fin 4,
              (rep b = rep a ∨ rep b = rot8 (rot8 (hopfLinkFun (rep a)))) → a = b := by decide
          exact hdec i j h
        · intro q
          induction q using Quotient.inductionOn with
          | h x =>
            have hex : ∃ i : Fin 4, x = rep i ∨ x = rot8 (rot8 (hopfLinkFun (rep i))) := by
              revert x; decide
            obtain ⟨i, hi⟩ := hex
            exact ⟨i, Quotient.sound ((hsc (rep i) x).mpr hi)⟩
      rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card, Fintype.card_fin]
    have h2 := hopfLinkCode.two_mul_crossingComponentCount
    change 2 * hopfLinkCode.crossingComponentCount = orbitCount κ at h2
    omega
  rw [hopfLinkCode.componentCount_eq, hcc]
  unfold hopfLinkCode; rfl

/-- `figureEightLoopCode` is not diagrammatically reduced
(`\label{prop:rd-pattern-sharpness}`(3)). -/
theorem figureEightLoopCode_not_isReduced : ¬ figureEightLoopCode.IsReduced :=
  not_isReduced_of_one figureEightLoopCode
    ((figureEightLoopCode.componentCount_eq_one_iff_of_pos (by decide)).mp
      figureEightLoopCode_componentCount).1

/-- `figureEightLoopCode` has connected underlying permutation triple. -/
theorem figureEightLoopCode_isConnected :
    figureEightLoopCode.toPermutationTriple.IsConnected :=
  isConnected_toPermutationTriple_of_crossingComponentCount_eq_one
    ((figureEightLoopCode.componentCount_eq_one_iff_of_pos (by decide)).mp
      figureEightLoopCode_componentCount).1

end SharpnessWitnesses

section UniformEnsembles

/-- `LabelledRootedDiagram mode n` is nonempty iff `mode.threshold ≤ n`. -/
theorem nonempty_labelledRootedDiagram_iff (mode : DiagramMode) (n : ℕ) :
    Nonempty (LabelledRootedDiagram mode n) ↔ mode.threshold ≤ n := by
  rw [← nonempty_chapmanDiagram_iff mode n]
  exact ⟨fun ⟨x⟩ ↦ ⟨toChapmanDiagram mode n x⟩, fun ⟨C⟩ ↦ by
    obtain ⟨x, _⟩ := toChapmanDiagram_surjective mode n C
    exact ⟨x⟩⟩

/-- Uniform probability mass function on `LabelledRootedDiagram mode n` (`mode.threshold ≤ n`). -/
noncomputable def labelledRootedDiagramPMF (mode : DiagramMode) (n : ℕ)
    (hn : mode.threshold ≤ n) : PMF (LabelledRootedDiagram mode n) :=
  PMF.ofFintype
    (fun _ ↦ (Fintype.card (LabelledRootedDiagram mode n) : ENNReal)⁻¹) <| by
      have : Nonempty (LabelledRootedDiagram mode n) :=
        (nonempty_labelledRootedDiagram_iff mode n).mpr hn
      have hpos : Fintype.card (LabelledRootedDiagram mode n) ≠ 0 := Fintype.card_ne_zero
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hpos) (ENNReal.natCast_ne_top _)]

@[simp]
theorem labelledRootedDiagramPMF_apply (mode : DiagramMode) (n : ℕ) (hn : mode.threshold ≤ n)
    (x : LabelledRootedDiagram mode n) :
    labelledRootedDiagramPMF mode n hn x =
      (Fintype.card (LabelledRootedDiagram mode n) : ENNReal)⁻¹ := by
  unfold labelledRootedDiagramPMF; rfl

/-- Uniform probability mass function on Chapman's rooted isomorphism class ensemble
`ChapmanDiagram mode n` (`mode.threshold ≤ n`). -/
noncomputable def chapmanDiagramPMF (mode : DiagramMode) (n : ℕ)
    (hn : mode.threshold ≤ n) : PMF (ChapmanDiagram mode n) :=
  PMF.ofFintype
    (fun _ ↦ (Fintype.card (ChapmanDiagram mode n) : ENNReal)⁻¹) <| by
      have : Nonempty (ChapmanDiagram mode n) :=
        (nonempty_chapmanDiagram_iff mode n).mpr hn
      have hpos : Fintype.card (ChapmanDiagram mode n) ≠ 0 := Fintype.card_ne_zero
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hpos) (ENNReal.natCast_ne_top _)]

@[simp]
theorem chapmanDiagramPMF_apply (mode : DiagramMode) (n : ℕ) (hn : mode.threshold ≤ n)
    (C : ChapmanDiagram mode n) :
    chapmanDiagramPMF mode n hn C =
      (Fintype.card (ChapmanDiagram mode n) : ENNReal)⁻¹ := by
  unfold chapmanDiagramPMF; rfl

/-- **Uniform pushforward on `PMF` (`\label{cor:rd-uniform-pushforward}`)**: pushing forward the
uniform distribution on `LabelledRootedDiagram mode n` along `toChapmanDiagram mode n` yields
exactly the uniform distribution `chapmanDiagramPMF mode n hn` on `ChapmanDiagram mode n`. -/
theorem labelledRootedDiagramPMF_map_toChapmanDiagram (mode : DiagramMode) (n : ℕ)
    (hn : mode.threshold ≤ n) :
    (labelledRootedDiagramPMF mode n hn).map (toChapmanDiagram mode n) =
      chapmanDiagramPMF mode n hn := by
  classical
  ext C
  rw [PMF.map_apply, chapmanDiagramPMF_apply, tsum_fintype]
  simp only [labelledRootedDiagramPMF_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfib : (Finset.univ.filter fun a ↦ C = toChapmanDiagram mode n a).card =
      n.factorial * 4 ^ n := by
    have heq : (Finset.univ.filter fun a ↦ C = toChapmanDiagram mode n a) =
        Finset.univ.filter (fun a ↦ toChapmanDiagram mode n a = C) := by
      ext a; simp [eq_comm]
    rw [heq, card_fiber_eq]
  have hsym_ne : ((n.factorial * 4 ^ n : ℕ) : ENNReal) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.factorial_pos n) (pow_pos (by norm_num) n)).ne'
  rw [hfib, card_labelledRootedDiagram_eq,
    show (n.factorial * 4 ^ n * Fintype.card (ChapmanDiagram mode n) : ℕ) =
      (n.factorial * 4 ^ n) * Fintype.card (ChapmanDiagram mode n) from rfl,
    Nat.cast_mul (n.factorial * 4 ^ n),
    ENNReal.mul_inv (.inl hsym_ne) (.inl (ENNReal.natCast_ne_top _)), ← mul_assoc,
    ENNReal.mul_inv_cancel hsym_ne (ENNReal.natCast_ne_top _), one_mul]

end UniformEnsembles

end PDCode

end TauCeti
