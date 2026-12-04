module

public import TauCeti.KnotTheory.Khovanov.Homology
public import TauCeti.KnotTheory.Khovanov.Resolution.Skein
public import TauCeti.KnotTheory.PDCode.ResolvedCircle.Seifert

import TauCeti.KnotTheory.Khovanov.Resolution.Reindex
import TauCeti.KnotTheory.Khovanov.Unlink

/-!
# Normalized Oriented Skein Triangles and Long Exact Sequences

At a crossing $c$ of an $(n + 1)$-crossing planar oriented PD-code $D$, partitioning the cube of
resolutions into its $A$- and $B$-faces identifies $\llbracket D \rrbracket^k[1]$ with the mapping
cone of $\llbracket D_{0, A} \rrbracket^k \to \llbracket D_{0, B} \rrbracket^{k - 1}$. Equipping
$D$, $D_A$, and $D_B$ with orientations shifts cochain and quantum degrees when comparing normalized
Khovanov complexes and cohomology, both for arbitrary `PDCode.ResolutionEquiv` and for literal
underlying resolutions (`PDCode.ResolutionEquiv.ofEq`).

## Main declarations

- `TauCeti.OrientedPDCode.resolveOrientedCrossing`: canonical oriented Seifert-smoothing resolution
  of $D$ at crossing $c$, preserving half-edge orientations on the remaining crossings.
- `TauCeti.OrientedPDCode.skeinCochainShiftA`, `TauCeti.OrientedPDCode.skeinQuantumShiftA`,
  `TauCeti.OrientedPDCode.skeinCochainShiftB`, `TauCeti.OrientedPDCode.skeinQuantumShiftB`:
  normalized cochain and quantum shifts comparing $D$ with $D_A$ and $D_B$.
- `TauCeti.OrientedPDCode.khovanovSkeinSaddleMap`, `TauCeti.OrientedPDCode.khovanovSkeinTriangle`,
  `TauCeti.OrientedPDCode.khovanovSkeinMappingConeIso`,
  `TauCeti.OrientedPDCode.khovanovSkeinTriangle_distinguished`: normalized saddle map, mapping-cone
  isomorphism, and distinguished skein triangle in $K(\mathrm{Mod}_R)$.
- `TauCeti.OrientedPDCode.khovanovSkeinInr`, `TauCeti.OrientedPDCode.khovanovSkeinProj`,
  `TauCeti.OrientedPDCode.khovanovSkeinConnecting`, `exact_khovanovSkein_at_D`,
  `exact_khovanovSkein_at_DA`, `exact_khovanovSkein_at_DB`: normalized cohomology LES.
- `TauCeti.OrientedPDCode.finrank_khovanovHomology_le_add_skein`: rank subadditivity over fields.
- `TauCeti.OrientedPDCode.nontrivial_khovanovHomology_positiveKink_rat`: non-vacuity witness showing
  $\dim_{\mathbb{Q}} \mathrm{Kh}^{0, -1}(\mathrm{positiveKink}; \mathbb{Q}) = 1$.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CochainComplex HomologicalComplex LaurentPolynomial

namespace TauCeti.OrientedPDCode

universe u

private theorem four_slots_exhaust (b : Bool) :
    ∀ k₁ k₂ k₃ : Fin 4, k₂ ≠ k₁ → k₂ ≠ PDCode.slotSmoothing b k₁ →
      k₃ = k₁ ∨ k₃ = PDCode.slotSmoothing b k₁ ∨ k₃ = k₂ ∨ k₃ = PDCode.slotSmoothing b k₂ := by
  cases b <;> simp only [PDCode.slotSmoothing_true, PDCode.slotSmoothing_false,
    Equiv.Perm.mul_apply, Equiv.swap_apply_def] <;> decide

/-! ### Canonical oriented Seifert-smoothing resolution -/

section ResolveOrientedCrossing

variable {n : ℕ} (D : OrientedPDCode (n + 1)) (c : Fin (n + 1))

private theorem localSmoothing_orientation (k : Fin 4) :
    D.orientation (D.crossing c
      (PDCode.slotSmoothing (bif D.seifertState c then D.overPair c else !D.overPair c) k)) =
      !D.orientation (D.crossing c k) := by
  have h1 := D.orientation_smoothingTurn_seifertState (D.crossing c k)
  have h2 : D.smoothingChoice D.seifertState c =
      (bif D.seifertState c then D.overPair c else !D.overPair c) := by
    cases hs : D.seifertState c
    · exact D.smoothingChoice_of_false hs
    · exact D.smoothingChoice_of_true hs
  simpa [PDCode.crossing_apply, PDCode.smoothingTurn_crossing, h2] using h1

private theorem crossing_eq_succAbove_or_self (x : Fin (4 * (n + 1))) :
    (∃ j : Fin n, ∃ l : Fin 4, x = D.crossing (c.succAbove j) l) ∨
      ∃ m : Fin 4, x = D.crossing c m := by
  obtain ⟨y, rfl⟩ := D.halfEdge.surjective x
  obtain ⟨⟨a, l⟩, rfl⟩ := (PDCode.crossingSlotEquiv (n + 1)).surjective y
  rcases c.eq_self_or_eq_succAbove a with ha | ⟨j, rfl⟩
  · exact Or.inr ⟨l, by rw [← ha, PDCode.crossing_apply]⟩
  · exact Or.inl ⟨j, l, (D.crossing_apply (c.succAbove j) l).symm⟩

/-- **Canonical oriented resolution at a crossing.** Smoothing crossing $c$ of $D$ along its
orientation-preserving Seifert smoothing (`D.seifertState c`, namely $A$ when $c$ is positive and
$B$ when $c$ is negative) produces an oriented $n$-crossing PD-code whose remaining crossings
inherit the half-edge orientations and crossing signs of $D$. -/
def resolveOrientedCrossing : OrientedPDCode n where
  toPDCode := D.toPDCode.resolveCrossing c (D.seifertState c)
  orientation z := D.orientation (D.crossing (c.succAbove ((PDCode.crossingSlotEquiv n).symm z).1)
    ((PDCode.crossingSlotEquiv n).symm z).2)
  orientation_edgePair z := by
    obtain ⟨⟨i, k⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective z
    simp only [Equiv.symm_apply_apply]
    set sm : Bool := bif D.seifertState c then D.overPair c else !D.overPair c
    rcases D.crossing_eq_succAbove_or_self c (D.edgePair.val (D.crossing (c.succAbove i) k)) with
      ⟨j, l, h1⟩ | ⟨m₁, h1⟩
    · rw [D.toPDCode.resolveCrossing_edgePair_val_of_edgePair_val_eq c (D.seifertState c) h1]
      simp only [Equiv.symm_apply_apply]; rw [← h1, D.orientation_edgePair]
    · rcases D.crossing_eq_succAbove_or_self c
        (D.edgePair.val (D.crossing c (PDCode.slotSmoothing sm m₁))) with ⟨j, l, h2⟩ | ⟨m₂, h2⟩
      · rw [D.toPDCode.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing
          c (D.seifertState c) h1 h2]
        simp only [Equiv.symm_apply_apply]
        rw [← h2, D.orientation_edgePair, D.localSmoothing_orientation c m₁,
          ← h1, D.orientation_edgePair, Bool.not_not]
      · rcases D.crossing_eq_succAbove_or_self c
          (D.edgePair.val (D.crossing c (PDCode.slotSmoothing sm m₂))) with ⟨j, l, h3⟩ | ⟨m₃, h3⟩
        · rw [D.toPDCode.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing_twice
            c (D.seifertState c) h1 h2 h3]
          simp only [Equiv.symm_apply_apply]
          rw [← h3, D.orientation_edgePair, D.localSmoothing_orientation c m₂,
            ← h2, D.orientation_edgePair, D.localSmoothing_orientation c m₁,
            ← h1, D.orientation_edgePair, Bool.not_not, Bool.not_not]
        · exfalso
          have hm12 : m₂ ≠ m₁ := fun h ↦ Fin.succAbove_ne c i
            (D.crossing_eq_crossing_iff.mp ((D.edgePair.apply_eq_of_apply_eq h1).symm.trans
              (D.edgePair.apply_eq_of_apply_eq (h ▸ h2)))).1
          have hm12' : m₂ ≠ PDCode.slotSmoothing sm m₁ := fun h ↦
            D.edgePair.apply_ne _ (by rw [h2, h])
          rcases four_slots_exhaust sm m₁ m₂ m₃ hm12 hm12' with rfl | rfl | rfl | rfl
          · exact Fin.succAbove_ne c i (D.crossing_eq_crossing_iff.mp
              ((D.edgePair.apply_eq_of_apply_eq h1).symm.trans
                (D.edgePair.apply_eq_of_apply_eq h3))).1
          · exact PDCode.slotSmoothing_ne sm m₂ (D.crossing_eq_crossing_iff.mp
              ((D.edgePair.apply_eq_of_apply_eq h3).symm.trans h2)).2
          · exact hm12 ((PDCode.slotSmoothing sm).injective (D.crossing_eq_crossing_iff.mp
              ((D.edgePair.apply_eq_of_apply_eq h2).symm.trans
                (D.edgePair.apply_eq_of_apply_eq h3))).2).symm
          · exact D.edgePair.apply_ne _ h3
  orientation_oppositeCrossingSlot i slot := by
    simp only [PDCode.resolveCrossing_halfEdge, Equiv.Perm.one_apply, Equiv.symm_apply_apply,
      PDCode.crossing_apply]
    exact D.orientation_oppositeCrossingSlot (c.succAbove i) slot
  crossinglessComponents := D.crossinglessComponents +
    Multiset.ofList (List.ofFn fun j : Fin (D.toPDCode.detachedCircleCount c (D.seifertState c)) ↦
      D.orientation (D.crossing c (if (j : ℕ) = 0 ∧ D.edgePair.val (D.crossing c 0) =
        D.crossing c (PDCode.slotSmoothing
          (bif D.seifertState c then D.overPair c else !D.overPair c) 0) then 0 else 2)))
  card_crossinglessComponents := by simp [D.card_crossinglessComponents]

/-- Underlying unoriented PD-code of `D.resolveOrientedCrossing c` is the Seifert smoothing
`D.toPDCode.resolveCrossing c (D.seifertState c)`. -/
@[simp, grind =] theorem toPDCode_resolveOrientedCrossing :
    (D.resolveOrientedCrossing c).toPDCode = D.toPDCode.resolveCrossing c (D.seifertState c) :=
  (rfl)

/-- At a positive crossing, `resolveOrientedCrossing D c` has underlying $A$-resolution PD-code. -/
theorem toPDCode_resolveOrientedCrossing_of_pos (hc : D.crossingSign c = 1) :
    (D.resolveOrientedCrossing c).toPDCode = D.toPDCode.resolveCrossing c true := by
  rw [toPDCode_resolveOrientedCrossing, D.seifertState_eq_true_iff.mpr hc]

/-- At a negative crossing, `resolveOrientedCrossing D c` has underlying $B$-resolution PD-code. -/
theorem toPDCode_resolveOrientedCrossing_of_neg (hc : D.crossingSign c = -1) :
    (D.resolveOrientedCrossing c).toPDCode = D.toPDCode.resolveCrossing c false := by
  rw [toPDCode_resolveOrientedCrossing, D.seifertState_eq_false_iff.mpr hc]

/-- Half-edge orientations on `D.resolveOrientedCrossing c` agree with those on the remaining
crossings `c.succAbove i` of `D`. -/
@[simp, grind =] theorem orientation_resolveOrientedCrossing (i : Fin n) (k : Fin 4) :
    (D.resolveOrientedCrossing c).orientation (PDCode.crossingSlotEquiv n (i, k)) =
      D.orientation (D.crossing (c.succAbove i) k) := by simp [resolveOrientedCrossing]

/-- Crossing signs of `D.resolveOrientedCrossing c` agree with those on the remaining crossings
`c.succAbove i` of `D`. -/
@[simp, grind =] theorem crossingSign_resolveOrientedCrossing (i : Fin n) :
    (D.resolveOrientedCrossing c).crossingSign i = D.crossingSign (c.succAbove i) := by
  simp [crossingSign_def, PDCode.crossing_apply]

/-- Planarity is preserved by `resolveOrientedCrossing D c`. -/
theorem isPlanar_resolveOrientedCrossing (hD : D.toPDCode.IsPlanar) :
    (D.resolveOrientedCrossing c).toPDCode.IsPlanar :=
  hD.resolveCrossing _ c (D.seifertState c)

private theorem crossingCount_resolveOrientedCrossing_add (s : ℤ) :
    (Finset.univ.filter fun i : Fin n ↦ (D.resolveOrientedCrossing c).crossingSign i = s).card +
      (if D.crossingSign c = s then 1 else 0) =
      (Finset.univ.filter fun i : Fin (n + 1) ↦ D.crossingSign i = s).card := by
  have hbij : (Finset.univ.filter fun i : Fin (n + 1) ↦ D.crossingSign i = s).card =
      (if D.crossingSign c = s then 1 else 0) +
        (Finset.univ.filter fun i : Fin n ↦ D.crossingSign (c.succAbove i) = s).card := by
    rw [Finset.card_filter, Fin.sum_univ_succAbove _ c, ← Finset.card_filter]
  simp only [crossingSign_resolveOrientedCrossing, hbij, add_comm]

/-- At a positive crossing, `resolveOrientedCrossing D c` has `n_+(D) - 1` positive crossings. -/
theorem positiveCrossingCount_resolveOrientedCrossing_of_pos (hc : D.crossingSign c = 1) :
    (D.resolveOrientedCrossing c).positiveCrossingCount = D.positiveCrossingCount - 1 := by
  have h := D.crossingCount_resolveOrientedCrossing_add c 1
  simp only [← positiveCrossingCount_def, hc, ↓reduceIte] at h; omega

/-- At a positive crossing, `resolveOrientedCrossing D c` preserves `negativeCrossingCount`. -/
theorem negativeCrossingCount_resolveOrientedCrossing_of_pos (hc : D.crossingSign c = 1) :
    (D.resolveOrientedCrossing c).negativeCrossingCount = D.negativeCrossingCount := by
  have h := D.crossingCount_resolveOrientedCrossing_add c (-1)
  simp only [← negativeCrossingCount_def, hc, show (1 : ℤ) ≠ -1 by decide, ↓reduceIte, add_zero]
    at h; exact h

/-- At a negative crossing, `resolveOrientedCrossing D c` preserves `positiveCrossingCount`. -/
theorem positiveCrossingCount_resolveOrientedCrossing_of_neg (hc : D.crossingSign c = -1) :
    (D.resolveOrientedCrossing c).positiveCrossingCount = D.positiveCrossingCount := by
  have h := D.crossingCount_resolveOrientedCrossing_add c 1
  simp only [← positiveCrossingCount_def, hc, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, add_zero]
    at h; exact h

/-- At a negative crossing, `resolveOrientedCrossing D c` has `n_-(D) - 1` negative crossings. -/
theorem negativeCrossingCount_resolveOrientedCrossing_of_neg (hc : D.crossingSign c = -1) :
    (D.resolveOrientedCrossing c).negativeCrossingCount = D.negativeCrossingCount - 1 := by
  have h := D.crossingCount_resolveOrientedCrossing_add c (-1)
  simp only [← negativeCrossingCount_def, hc, ↓reduceIte] at h; omega

/-- Resolving crossing `c` canonically subtracts `D.crossingSign c` from the writhe. -/
@[simp, grind =] theorem writhe_resolveOrientedCrossing :
    (D.resolveOrientedCrossing c).writhe = D.writhe - D.crossingSign c := by
  rw [writhe_def, D.writhe_def, Fin.sum_univ_succAbove _ c]
  simp only [crossingSign_resolveOrientedCrossing, add_sub_cancel_left]

end ResolveOrientedCrossing

/-! ### Normalized skein degree shifts and crossing-sign formulas -/

section Shifts

variable {n : ℕ} (D : OrientedPDCode (n + 1))

/-- **Normalized $A$-resolution cochain shift** $a_A = n_-(D) - n_-(D_A)$. -/
def skeinCochainShiftA (D_A : OrientedPDCode n) : ℤ :=
  (D.negativeCrossingCount : ℤ) - D_A.negativeCrossingCount

/-- Defining formula for `skeinCochainShiftA`. -/
@[grind =] theorem skeinCochainShiftA_def (D_A : OrientedPDCode n) :
    D.skeinCochainShiftA D_A = (D.negativeCrossingCount : ℤ) - D_A.negativeCrossingCount := (rfl)

/-- **Normalized $A$-resolution quantum shift**
$q_A = (n_+(D_A) - 2 n_-(D_A)) - (n_+(D) - 2 n_-(D))$. -/
def skeinQuantumShiftA (D_A : OrientedPDCode n) : ℤ :=
  ((D_A.positiveCrossingCount : ℤ) - 2 * D_A.negativeCrossingCount) -
    ((D.positiveCrossingCount : ℤ) - 2 * D.negativeCrossingCount)

/-- Defining formula for `skeinQuantumShiftA`. -/
@[grind =] theorem skeinQuantumShiftA_def (D_A : OrientedPDCode n) :
    D.skeinQuantumShiftA D_A = ((D_A.positiveCrossingCount : ℤ) - 2 * D_A.negativeCrossingCount) -
      ((D.positiveCrossingCount : ℤ) - 2 * D.negativeCrossingCount) := (rfl)

/-- **Normalized $B$-resolution cochain shift** $a_B = n_-(D) - n_-(D_B)$. -/
def skeinCochainShiftB (D_B : OrientedPDCode n) : ℤ :=
  (D.negativeCrossingCount : ℤ) - D_B.negativeCrossingCount

/-- Defining formula for `skeinCochainShiftB`. -/
@[grind =] theorem skeinCochainShiftB_def (D_B : OrientedPDCode n) :
    D.skeinCochainShiftB D_B = (D.negativeCrossingCount : ℤ) - D_B.negativeCrossingCount := (rfl)

/-- **Normalized $B$-resolution quantum shift**
$q_B = (n_+(D_B) - 2 n_-(D_B)) - (n_+(D) - 2 n_-(D)) - 1$. -/
def skeinQuantumShiftB (D_B : OrientedPDCode n) : ℤ :=
  ((D_B.positiveCrossingCount : ℤ) - 2 * D_B.negativeCrossingCount) -
    ((D.positiveCrossingCount : ℤ) - 2 * D.negativeCrossingCount) - 1

/-- Defining formula for `skeinQuantumShiftB`. -/
@[grind =] theorem skeinQuantumShiftB_def (D_B : OrientedPDCode n) :
    D.skeinQuantumShiftB D_B = ((D_B.positiveCrossingCount : ℤ) - 2 * D_B.negativeCrossingCount) -
      ((D.positiveCrossingCount : ℤ) - 2 * D.negativeCrossingCount) - 1 := (rfl)

/-- Universal linear relation $q_A = 3 a_A - 1$ between the $A$-resolution shifts. -/
theorem skeinQuantumShiftA_eq_three_mul_sub_one (D_A : OrientedPDCode n) :
    D.skeinQuantumShiftA D_A = 3 * D.skeinCochainShiftA D_A - 1 := by
  have hD := D.positiveCrossingCount_add_negativeCrossingCount
  have hDA := D_A.positiveCrossingCount_add_negativeCrossingCount
  rw [skeinQuantumShiftA_def, skeinCochainShiftA_def]; omega

/-- Universal linear relation $q_B = 3 a_B - 2$ between the $B$-resolution shifts. -/
theorem skeinQuantumShiftB_eq_three_mul_sub_two (D_B : OrientedPDCode n) :
    D.skeinQuantumShiftB D_B = 3 * D.skeinCochainShiftB D_B - 2 := by
  have hD := D.positiveCrossingCount_add_negativeCrossingCount
  have hDB := D_B.positiveCrossingCount_add_negativeCrossingCount
  rw [skeinQuantumShiftB_def, skeinCochainShiftB_def]; omega

/-- Writing $e = n_-(D_A) - n_-(D)$, the $A$-resolution cochain shift is $a_A = -e$. -/
theorem skeinCochainShiftA_eq_neg_sub (D_A : OrientedPDCode n) :
    D.skeinCochainShiftA D_A = -((D_A.negativeCrossingCount : ℤ) - D.negativeCrossingCount) := by
  rw [skeinCochainShiftA_def]; omega

/-- Writing $e = n_-(D_A) - n_-(D)$, the $A$-resolution quantum shift is $q_A = -3e - 1$. -/
theorem skeinQuantumShiftA_eq_neg_three_mul_sub_one (D_A : OrientedPDCode n) :
    D.skeinQuantumShiftA D_A = -3 * (D_A.negativeCrossingCount - D.negativeCrossingCount) - 1 := by
  rw [D.skeinQuantumShiftA_eq_three_mul_sub_one D_A, skeinCochainShiftA_def]; omega

/-- Writing $e = n_-(D_B) - n_-(D)$, the $B$-resolution cochain shift is $a_B = -e$. -/
theorem skeinCochainShiftB_eq_neg_sub (D_B : OrientedPDCode n) :
    D.skeinCochainShiftB D_B = -((D_B.negativeCrossingCount : ℤ) - D.negativeCrossingCount) := by
  rw [skeinCochainShiftB_def]; omega

/-- Writing $e = n_-(D_B) - n_-(D)$, the $B$-resolution quantum shift is $q_B = -3e - 2$. -/
theorem skeinQuantumShiftB_eq_neg_three_mul_sub_two (D_B : OrientedPDCode n) :
    D.skeinQuantumShiftB D_B = -3 * (D_B.negativeCrossingCount - D.negativeCrossingCount) - 2 := by
  rw [D.skeinQuantumShiftB_eq_three_mul_sub_two D_B, skeinCochainShiftB_def]; omega

/-- **Positive-crossing $A$-cochain shift:** when $n_-(D_A) = n_-(D)$, $a_A = 0$. -/
theorem skeinCochainShiftA_eq_zero_of_pos {D_A : OrientedPDCode n}
    (hA : D_A.negativeCrossingCount = D.negativeCrossingCount) :
    D.skeinCochainShiftA D_A = 0 := by simp [skeinCochainShiftA_def, hA]

/-- **Positive-crossing $A$-quantum shift:** when $n_-(D_A) = n_-(D)$, $q_A = -1$. -/
theorem skeinQuantumShiftA_eq_neg_one_of_pos {D_A : OrientedPDCode n}
    (hA : D_A.negativeCrossingCount = D.negativeCrossingCount) :
    D.skeinQuantumShiftA D_A = -1 := by
  rw [D.skeinQuantumShiftA_eq_three_mul_sub_one D_A, D.skeinCochainShiftA_eq_zero_of_pos hA]; omega

/-- **Negative-crossing $B$-cochain shift:** when $n_+(D_B) = n_+(D)$, $a_B = 1$. -/
theorem skeinCochainShiftB_eq_one_of_neg {D_B : OrientedPDCode n}
    (hB : D_B.positiveCrossingCount = D.positiveCrossingCount) :
    D.skeinCochainShiftB D_B = 1 := by
  have hD := D.positiveCrossingCount_add_negativeCrossingCount
  have hDB := D_B.positiveCrossingCount_add_negativeCrossingCount
  rw [skeinCochainShiftB_def]; omega

/-- **Negative-crossing $B$-quantum shift:** when $n_+(D_B) = n_+(D)$, $q_B = 1$. -/
theorem skeinQuantumShiftB_eq_one_of_neg {D_B : OrientedPDCode n}
    (hB : D_B.positiveCrossingCount = D.positiveCrossingCount) :
    D.skeinQuantumShiftB D_B = 1 := by
  rw [D.skeinQuantumShiftB_eq_three_mul_sub_two D_B, D.skeinCochainShiftB_eq_one_of_neg hB]; omega

/-- **Negative-crossing relative $A$-quantum shift:** when $n_+(D_B) = n_+(D)$, writing
$e' = n_-(D_A) - n_-(D_B)$ gives $q_A = 2 - 3 e'$. -/
theorem skeinQuantumShiftA_eq_two_sub_three_mul_of_neg {D_A D_B : OrientedPDCode n}
    (hB : D_B.positiveCrossingCount = D.positiveCrossingCount) :
    D.skeinQuantumShiftA D_A = 2 - 3 * (D_A.negativeCrossingCount - D_B.negativeCrossingCount) := by
  have hD := D.positiveCrossingCount_add_negativeCrossingCount
  have hDB := D_B.positiveCrossingCount_add_negativeCrossingCount
  rw [D.skeinQuantumShiftA_eq_three_mul_sub_one D_A, skeinCochainShiftA_def]; omega

/-- At a positive crossing `c`, `D.resolveOrientedCrossing c` has `skeinCochainShiftA = 0`. -/
theorem skeinCochainShiftA_resolveOrientedCrossing_of_pos {c : Fin (n + 1)}
    (hc : D.crossingSign c = 1) : D.skeinCochainShiftA (D.resolveOrientedCrossing c) = 0 :=
  D.skeinCochainShiftA_eq_zero_of_pos (D.negativeCrossingCount_resolveOrientedCrossing_of_pos c hc)

/-- At a positive crossing `c`, `D.resolveOrientedCrossing c` has `skeinQuantumShiftA = -1`. -/
theorem skeinQuantumShiftA_resolveOrientedCrossing_of_pos {c : Fin (n + 1)}
    (hc : D.crossingSign c = 1) : D.skeinQuantumShiftA (D.resolveOrientedCrossing c) = -1 :=
  D.skeinQuantumShiftA_eq_neg_one_of_pos
    (D.negativeCrossingCount_resolveOrientedCrossing_of_pos c hc)

/-- At a negative crossing `c`, `D.resolveOrientedCrossing c` has `skeinCochainShiftB = 1`. -/
theorem skeinCochainShiftB_resolveOrientedCrossing_of_neg {c : Fin (n + 1)}
    (hc : D.crossingSign c = -1) : D.skeinCochainShiftB (D.resolveOrientedCrossing c) = 1 :=
  D.skeinCochainShiftB_eq_one_of_neg (D.positiveCrossingCount_resolveOrientedCrossing_of_neg c hc)

/-- At a negative crossing `c`, `D.resolveOrientedCrossing c` has `skeinQuantumShiftB = 1`. -/
theorem skeinQuantumShiftB_resolveOrientedCrossing_of_neg {c : Fin (n + 1)}
    (hc : D.crossingSign c = -1) : D.skeinQuantumShiftB (D.resolveOrientedCrossing c) = 1 :=
  D.skeinQuantumShiftB_eq_one_of_neg (D.positiveCrossingCount_resolveOrientedCrossing_of_neg c hc)

end Shifts

/-! ### Normalized saddle map, mapping cone, distinguished triangle, and cohomology LES -/

section SkeinHelpers

private def bracketIsoAt (R : Type u) [CommRing R] {m : ℕ} {X Y : PDCode m}
    (E : X.ResolutionEquiv Y) (hX : X.IsPlanar) (hY : Y.IsPlanar) (k : ℤ) :
    X.khovanovBracket hX R k ≅ Y.khovanovBracket hY R k where
  hom := (E.khovanovBracketIso hX hY R).hom k
  inv := (E.khovanovBracketIso hX hY R).inv k
  hom_inv_id := congrFun (E.khovanovBracketIso hX hY R).hom_inv_id k
  inv_hom_id := congrFun (E.khovanovBracketIso hX hY R).inv_hom_id k

private def skeinHomologyIsoShift (R : Type u) [CommRing R] {m : ℕ} (X : OrientedPDCode m)
    (hX : X.toPDCode.IsPlanar) (q a p r : ℤ) (h : a + p = r) :
    ((HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) 0).shift p).obj
        ((HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).obj
          ((X.khovanovComplex hX R q)⟦a⟧)) ≅ X.khovanovHomology hX R r q :=
  (HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} R) (.up ℤ) p).app
      ((X.khovanovComplex hX R q)⟦a⟧) ≪≫
    (CochainComplex.ShiftSequence.shiftIso (ModuleCat.{u} R) a p r h).app
      (X.khovanovComplex hX R q)

private lemma comp_zero_sandwich {C : Type*} [Category* C] [Preadditive C]
    {X₁ X₂ X₃ X₁' X₂' X₃' : C} (e₁ : X₁ ≅ X₁') (e₂ : X₂ ≅ X₂') (e₃ : X₃ ≅ X₃')
    (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) (hfg : f ≫ g = 0) :
    (e₁.inv ≫ f ≫ e₂.hom) ≫ (e₂.inv ≫ g ≫ e₃.hom) = 0 := by simp [reassoc_of% hfg]

end SkeinHelpers

section SkeinCommRing

variable {n : ℕ} (D : OrientedPDCode (n + 1)) (c : Fin (n + 1)) (hD : D.toPDCode.IsPlanar)
  {D_A D_B : OrientedPDCode n} (hD_A : D_A.toPDCode.IsPlanar) (hD_B : D_B.toPDCode.IsPlanar)
  (E_A : D_A.toPDCode.ResolutionEquiv (D.toPDCode.resolveCrossing c true))
  (E_B : D_B.toPDCode.ResolutionEquiv (D.toPDCode.resolveCrossing c false))
  (R : Type u) [CommRing R]

private def skeinBranchIso (b : Bool) {X : OrientedPDCode n} (hX : X.toPDCode.IsPlanar)
    (E : X.toPDCode.ResolutionEquiv (D.toPDCode.resolveCrossing c b)) (q a k : ℤ)
    (ha : (X.negativeCrossingCount : ℤ) + a = D.negativeCrossingCount)
    (hk : q - X.positiveCrossingCount + 2 * X.negativeCrossingCount = k) :
    (X.khovanovComplex hX R q)⟦a⟧ ≅
      (((D.toPDCode.resolveCrossing c b).resolutionCube (hD.resolveCrossing _ c b) R
        k).cubeComplex)⟦(D.negativeCrossingCount : ℤ)⟧ :=
  (CategoryTheory.shiftFunctor _ a).mapIso (X.khovanovComplexShiftIso hX R q) ≪≫
    (CategoryTheory.shiftFunctorAdd' (CochainComplex (ModuleCat.{u} R) ℤ)
      (X.negativeCrossingCount : ℤ) a (D.negativeCrossingCount : ℤ) ha).symm.app _ ≪≫
    (CategoryTheory.shiftFunctor _ (D.negativeCrossingCount : ℤ)).mapIso
      (eqToIso (congrArg (X.toPDCode.khovanovBracket hX R) hk) ≪≫
        bracketIsoAt R E hX (hD.resolveCrossing _ c b) k ≪≫
        eqToIso ((D.toPDCode.resolveCrossing c b).khovanovBracket_apply
          (hD.resolveCrossing _ c b) R k))

private def skeinIsoA (j : ℤ) :
    (D_A.khovanovComplex hD_A R (j + D.skeinQuantumShiftA D_A))⟦D.skeinCochainShiftA D_A⟧ ≅
      (((D.toPDCode.resolveCrossing c true).resolutionCube (hD.resolveCrossing _ c true) R
        (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).cubeComplex)⟦
          (D.negativeCrossingCount : ℤ)⟧ :=
  D.skeinBranchIso c hD R true hD_A E_A _ _ _
    (by rw [skeinCochainShiftA_def]; omega) (by rw [skeinQuantumShiftA_def]; omega)

private def skeinIsoB (j : ℤ) :
    (D_B.khovanovComplex hD_B R (j + D.skeinQuantumShiftB D_B))⟦D.skeinCochainShiftB D_B⟧ ≅
      (((D.toPDCode.resolveCrossing c false).resolutionCube (hD.resolveCrossing _ c false) R
        (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount - 1)).cubeComplex)⟦
          (D.negativeCrossingCount : ℤ)⟧ :=
  D.skeinBranchIso c hD R false hD_B E_B _ _ _
    (by rw [skeinCochainShiftB_def]; omega) (by rw [skeinQuantumShiftB_def]; omega)

private def skeinIsoD (j : ℤ) :
    ((D.toPDCode.khovanovBracket hD R
      (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount))⟦(1 : ℤ)⟧)⟦
        (D.negativeCrossingCount : ℤ)⟧ ≅ (D.khovanovComplex hD R j)⟦(1 : ℤ)⟧ :=
  (CategoryTheory.shiftFunctorAdd' (CochainComplex (ModuleCat.{u} R) ℤ)
      (1 : ℤ) (D.negativeCrossingCount : ℤ) (1 + (D.negativeCrossingCount : ℤ)) rfl).symm.app _ ≪≫
    (CategoryTheory.shiftFunctorAdd' (CochainComplex (ModuleCat.{u} R) ℤ)
      (D.negativeCrossingCount : ℤ) (1 : ℤ) (1 + (D.negativeCrossingCount : ℤ))
      (add_comm _ _)).app _ ≪≫
    (CategoryTheory.shiftFunctor _ (1 : ℤ)).mapIso (D.khovanovComplexShiftIso hD R j).symm

/-- **Normalized Khovanov saddle cochain map**
$\sigma_c : C^{\bullet, j + q_A}(D_A; R)[a_A] \to C^{\bullet, j + q_B}(D_B; R)[a_B]$ induced by
the saddle map of $D$ at crossing $c$ along resolution equivalences `E_A` and `E_B`. -/
def khovanovSkeinSaddleMap (j : ℤ) :
    (D_A.khovanovComplex hD_A R (j + D.skeinQuantumShiftA D_A))⟦D.skeinCochainShiftA D_A⟧ ⟶
      (D_B.khovanovComplex hD_B R (j + D.skeinQuantumShiftB D_B))⟦D.skeinCochainShiftB D_B⟧ :=
  (D.skeinIsoA c hD hD_A E_A R j).hom ≫
    (CategoryTheory.shiftFunctor _ (D.negativeCrossingCount : ℤ)).map
      (NatTrans.cubeComplexMap (D.toPDCode.resolveCrossingSaddle c hD R
        (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount))) ≫
    (D.skeinIsoB c hD hD_B E_B R j).inv

/-- **Normalized Khovanov skein mapping-cone isomorphism**
$\mathrm{Cone}(\sigma_c) \xrightarrow{\sim} C^{\bullet, j}(D; R)[1]$ over $R$. -/
def khovanovSkeinMappingConeIso (j : ℤ) :
    mappingCone (D.khovanovSkeinSaddleMap c hD hD_A hD_B E_A E_B R j) ≅
      (D.khovanovComplex hD R j)⟦(1 : ℤ)⟧ :=
  mappingCone.mapIso (D.skeinIsoA c hD hD_A E_A R j) (D.skeinIsoB c hD hD_B E_B R j)
      (by simp [khovanovSkeinSaddleMap]) ≪≫
    (mappingCone.shiftIso (NatTrans.cubeComplexMap (D.toPDCode.resolveCrossingSaddle c hD R
      (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)))
      (D.negativeCrossingCount : ℤ)).symm ≪≫
    (CategoryTheory.shiftFunctor _ (D.negativeCrossingCount : ℤ)).mapIso
      (D.toPDCode.khovanovBracketMappingConeIso c hD R
        (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)) ≪≫ D.skeinIsoD hD R j

/-- **Normalized Khovanov skein triangle**
$C^{\bullet, j + q_A}(D_A; R)[a_A] \to C^{\bullet, j + q_B}(D_B; R)[a_B] \to
C^{\bullet, j}(D; R)[1] \to C^{\bullet, j + q_A}(D_A; R)[a_A]⟦1⟧$. -/
@[expose, simps! obj₁ obj₂ obj₃ mor₁ mor₂ mor₃]
def khovanovSkeinTriangle (j : ℤ) : Triangle (CochainComplex (ModuleCat.{u} R) ℤ) :=
  Triangle.mk (D.khovanovSkeinSaddleMap c hD hD_A hD_B E_A E_B R j)
    (mappingCone.inr _ ≫ (D.khovanovSkeinMappingConeIso c hD hD_A hD_B E_A E_B R j).hom)
    ((D.khovanovSkeinMappingConeIso c hD hD_A hD_B E_A E_B R j).inv ≫
      (mappingCone.triangle _).mor₃)

/-- Isomorphism between `khovanovSkeinTriangle` and the standard mapping-cone triangle of
`khovanovSkeinSaddleMap`. -/
def khovanovSkeinTriangleIso (j : ℤ) :
    D.khovanovSkeinTriangle c hD hD_A hD_B E_A E_B R j ≅
      mappingCone.triangle (D.khovanovSkeinSaddleMap c hD hD_A hD_B E_A E_B R j) :=
  Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
    (D.khovanovSkeinMappingConeIso c hD hD_A hD_B E_A E_B R j).symm
    (by simp [khovanovSkeinTriangle]) (by simp [khovanovSkeinTriangle])
    (by simp [khovanovSkeinTriangle])

/-- **The normalized Khovanov skein triangle is distinguished** in $K(\mathrm{Mod}_R)$. -/
theorem khovanovSkeinTriangle_distinguished (j : ℤ) :
    (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).mapTriangle.obj
        (D.khovanovSkeinTriangle c hD hD_A hD_B E_A E_B R j) ∈
      distTriang (HomotopyCategory (ModuleCat.{u} R) (.up ℤ)) :=
  isomorphic_distinguished _
    (HomotopyCategory.mappingCone_triangleh_distinguished
      (D.khovanovSkeinSaddleMap c hD hD_A hD_B E_A E_B R j)) _
    ((HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).mapTriangle.mapIso
      (D.khovanovSkeinTriangleIso c hD hD_A hD_B E_A E_B R j))

private abbrev skeinTriangleh (j : ℤ) :
    Triangle (HomotopyCategory (ModuleCat.{u} R) (.up ℤ)) :=
  (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).mapTriangle.obj
    (D.khovanovSkeinTriangle c hD hD_A hD_B E_A E_B R j)

/-- Inclusion morphism $\mathrm{Kh}^{i - 1 + a_B, j + q_B}(D_B; R) \to \mathrm{Kh}^{i, j}(D; R)$
in the normalized Khovanov skein long exact sequence. -/
def khovanovSkeinInr (i j : ℤ) :
    D_B.khovanovHomology hD_B R (i - 1 + D.skeinCochainShiftB D_B)
        (j + D.skeinQuantumShiftB D_B) ⟶ D.khovanovHomology hD R i j :=
  (skeinHomologyIsoShift R D_B hD_B (j + D.skeinQuantumShiftB D_B)
      (D.skeinCochainShiftB D_B) (i - 1) (i - 1 + D.skeinCochainShiftB D_B) (add_comm _ _)).inv ≫
    ((HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) 0).shift (i - 1)).map
      (D.skeinTriangleh c hD hD_A hD_B E_A E_B R j).mor₂ ≫
    (skeinHomologyIsoShift R D hD j 1 (i - 1) i (by omega)).hom

/-- Projection morphism $\mathrm{Kh}^{i, j}(D; R) \to \mathrm{Kh}^{i + a_A, j + q_A}(D_A; R)$
in the normalized Khovanov skein long exact sequence. -/
def khovanovSkeinProj (i j : ℤ) :
    D.khovanovHomology hD R i j ⟶
      D_A.khovanovHomology hD_A R (i + D.skeinCochainShiftA D_A)
        (j + D.skeinQuantumShiftA D_A) :=
  (skeinHomologyIsoShift R D hD j 1 (i - 1) i (by omega)).inv ≫
    (HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) 0).homologySequenceδ
      (D.skeinTriangleh c hD hD_A hD_B E_A E_B R j) (i - 1) i (by omega) ≫
    (skeinHomologyIsoShift R D_A hD_A (j + D.skeinQuantumShiftA D_A)
      (D.skeinCochainShiftA D_A) i (i + D.skeinCochainShiftA D_A) (add_comm _ _)).hom

/-- Connecting saddle morphism
$\partial : \mathrm{Kh}^{i + a_A, j + q_A}(D_A; R) \to \mathrm{Kh}^{i + a_B, j + q_B}(D_B; R)$
in the normalized Khovanov skein long exact sequence. -/
def khovanovSkeinConnecting (i j : ℤ) :
    D_A.khovanovHomology hD_A R (i + D.skeinCochainShiftA D_A)
        (j + D.skeinQuantumShiftA D_A) ⟶
      D_B.khovanovHomology hD_B R (i + D.skeinCochainShiftB D_B)
        (j + D.skeinQuantumShiftB D_B) :=
  (skeinHomologyIsoShift R D_A hD_A (j + D.skeinQuantumShiftA D_A)
      (D.skeinCochainShiftA D_A) i (i + D.skeinCochainShiftA D_A) (add_comm _ _)).inv ≫
    ((HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) 0).shift i).map
      (D.skeinTriangleh c hD hD_A hD_B E_A E_B R j).mor₁ ≫
    (skeinHomologyIsoShift R D_B hD_B (j + D.skeinQuantumShiftB D_B)
      (D.skeinCochainShiftB D_B) i (i + D.skeinCochainShiftB D_B) (add_comm _ _)).hom

/-- The composite of the skein inclusion and projection morphisms vanishes. -/
@[reassoc (attr := simp)] theorem khovanovSkeinInr_comp_proj (i j : ℤ) :
    D.khovanovSkeinInr c hD hD_A hD_B E_A E_B R i j ≫
      D.khovanovSkeinProj c hD hD_A hD_B E_A E_B R i j = 0 :=
  comp_zero_sandwich _ _ _ _ _
    ((HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) 0).comp_homologySequenceδ _
      (D.khovanovSkeinTriangle_distinguished c hD hD_A hD_B E_A E_B R j) (i - 1) i (by omega))

/-- The composite of the skein projection and connecting saddle morphisms vanishes. -/
@[reassoc (attr := simp)] theorem khovanovSkeinProj_comp_connecting (i j : ℤ) :
    D.khovanovSkeinProj c hD hD_A hD_B E_A E_B R i j ≫
      D.khovanovSkeinConnecting c hD hD_A hD_B E_A E_B R i j = 0 :=
  comp_zero_sandwich _ _ _ _ _
    ((HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) 0).homologySequenceδ_comp _
      (D.khovanovSkeinTriangle_distinguished c hD hD_A hD_B E_A E_B R j) (i - 1) i (by omega))

/-- The composite of the skein connecting saddle and inclusion morphisms vanishes. -/
@[reassoc (attr := simp)] theorem khovanovSkeinConnecting_comp_inr (i j : ℤ) :
    D.khovanovSkeinConnecting c hD hD_A hD_B E_A E_B R (i - 1) j ≫
      D.khovanovSkeinInr c hD hD_A hD_B E_A E_B R i j = 0 :=
  comp_zero_sandwich _ _ _ _ _
    ((HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) 0).homologySequence_comp _
      (D.khovanovSkeinTriangle_distinguished c hD hD_A hD_B E_A E_B R j) (i - 1))

private lemma exact_sandwich {X₁ X₂ X₃ X₁' X₂' X₃' : ModuleCat.{u} R}
    (e₁ : X₁ ≅ X₁') (e₂ : X₂ ≅ X₂') (e₃ : X₃ ≅ X₃') (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃)
    (hfg : f ≫ g = 0) (hex : (ShortComplex.mk f g hfg).Exact) :
    (ShortComplex.mk (e₁.inv ≫ f ≫ e₂.hom) (e₂.inv ≫ g ≫ e₃.hom)
      (comp_zero_sandwich e₁ e₂ e₃ f g hfg)).Exact :=
  ShortComplex.exact_of_iso
    (ShortComplex.isoMk e₁ e₂ e₃ (Iso.hom_inv_id_assoc _ _) (Iso.hom_inv_id_assoc _ _)) hex

/-- **Exactness of the Khovanov skein sequence at $\mathrm{Kh}^{i, j}(D; R)$** for all
$(i, j) \in \mathbb{Z}^2$. -/
theorem exact_khovanovSkein_at_D (i j : ℤ) :
    (ShortComplex.mk (D.khovanovSkeinInr c hD hD_A hD_B E_A E_B R i j)
      (D.khovanovSkeinProj c hD hD_A hD_B E_A E_B R i j)
      (D.khovanovSkeinInr_comp_proj c hD hD_A hD_B E_A E_B R i j)).Exact :=
  exact_sandwich R _ _ _ _ _ _
    ((HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) 0).homologySequence_exact₃ _
      (D.khovanovSkeinTriangle_distinguished c hD hD_A hD_B E_A E_B R j) (i - 1) i (by omega))

/-- **Exactness of the Khovanov skein sequence at $\mathrm{Kh}^{i + a_A, j + q_A}(D_A; R)$** for
all $(i, j) \in \mathbb{Z}^2$. -/
theorem exact_khovanovSkein_at_DA (i j : ℤ) :
    (ShortComplex.mk (D.khovanovSkeinProj c hD hD_A hD_B E_A E_B R i j)
      (D.khovanovSkeinConnecting c hD hD_A hD_B E_A E_B R i j)
      (D.khovanovSkeinProj_comp_connecting c hD hD_A hD_B E_A E_B R i j)).Exact :=
  exact_sandwich R _ _ _ _ _ _
    ((HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) 0).homologySequence_exact₁ _
      (D.khovanovSkeinTriangle_distinguished c hD hD_A hD_B E_A E_B R j) (i - 1) i (by omega))

/-- **Exactness of the Khovanov skein sequence at $\mathrm{Kh}^{i - 1 + a_B, j + q_B}(D_B; R)$**
for all $(i, j) \in \mathbb{Z}^2$. -/
theorem exact_khovanovSkein_at_DB (i j : ℤ) :
    (ShortComplex.mk (D.khovanovSkeinConnecting c hD hD_A hD_B E_A E_B R (i - 1) j)
      (D.khovanovSkeinInr c hD hD_A hD_B E_A E_B R i j)
      (D.khovanovSkeinConnecting_comp_inr c hD hD_A hD_B E_A E_B R i j)).Exact :=
  exact_sandwich R _ _ _ _ _ _
    ((HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) 0).homologySequence_exact₂ _
      (D.khovanovSkeinTriangle_distinguished c hD hD_A hD_B E_A E_B R j) (i - 1))

end SkeinCommRing

/-! ### Rank subadditivity over fields -/

/-- **Rank subadditivity of Khovanov cohomology across a skein resolution:** over any field $K$ and
for all $(i, j) \in \mathbb{Z}^2$,
$\dim_K \mathrm{Kh}^{i, j}(D; K) \le \dim_K \mathrm{Kh}^{i + a_A, j + q_A}(D_A; K) +
\dim_K \mathrm{Kh}^{i - 1 + a_B, j + q_B}(D_B; K)$. -/
theorem finrank_khovanovHomology_le_add_skein {n : ℕ}
    (D : OrientedPDCode (n + 1)) (c : Fin (n + 1)) (hD : D.toPDCode.IsPlanar)
    {D_A D_B : OrientedPDCode n} (hD_A : D_A.toPDCode.IsPlanar) (hD_B : D_B.toPDCode.IsPlanar)
    (E_A : D_A.toPDCode.ResolutionEquiv (D.toPDCode.resolveCrossing c true))
    (E_B : D_B.toPDCode.ResolutionEquiv (D.toPDCode.resolveCrossing c false))
    (K : Type u) [Field K] (i j : ℤ) :
    Module.finrank K (D.khovanovHomology hD K i j) ≤
      Module.finrank K (D_A.khovanovHomology hD_A K
          (i + D.skeinCochainShiftA D_A) (j + D.skeinQuantumShiftA D_A)) +
        Module.finrank K (D_B.khovanovHomology hD_B K
          (i - 1 + D.skeinCochainShiftB D_B) (j + D.skeinQuantumShiftB D_B)) := by
  let S := ShortComplex.mk (D.khovanovSkeinInr c hD hD_A hD_B E_A E_B K i j)
    (D.khovanovSkeinProj c hD hD_A hD_B E_A E_B K i j)
    (D.khovanovSkeinInr_comp_proj c hD hD_A hD_B E_A E_B K i j)
  have hex : Function.Exact S.f.hom S.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp
      (D.exact_khovanovSkein_at_D c hD hD_A hD_B E_A E_B K i j)
  have hmid : Module.finrank K (D.khovanovHomology hD K i j) =
      Module.finrank K (LinearMap.range S.f.hom) + Module.finrank K (LinearMap.range S.g.hom) :=
    LinearMap.finrank_eq_finrank_range_add_finrank_range_of_exact S.f.hom S.g.hom hex
  have hf : Module.finrank K (LinearMap.range S.f.hom) ≤
      Module.finrank K (D_B.khovanovHomology hD_B K
        (i - 1 + D.skeinCochainShiftB D_B) (j + D.skeinQuantumShiftB D_B)) :=
    LinearMap.finrank_range_le S.f.hom
  have hg : Module.finrank K (LinearMap.range S.g.hom) ≤
      Module.finrank K (D_A.khovanovHomology hD_A K
        (i + D.skeinCochainShiftA D_A) (j + D.skeinQuantumShiftA D_A)) :=
    Submodule.finrank_le (LinearMap.range S.g.hom)
  omega

/-! ### Direct specializations for literal underlying resolutions (`ofEq`) -/

/-- Planarity transfers along an equality with `D.toPDCode.resolveCrossing c b`. -/
theorem isPlanar_of_toPDCode_eq_resolve {n : ℕ} (D : OrientedPDCode (n + 1))
    (c : Fin (n + 1)) (b : Bool) (hD : D.toPDCode.IsPlanar) {D' : OrientedPDCode n}
    (h : D'.toPDCode = D.toPDCode.resolveCrossing c b) : D'.toPDCode.IsPlanar :=
  h ▸ hD.resolveCrossing _ c b

section SkeinOfEq

variable {n : ℕ} (D : OrientedPDCode (n + 1)) (c : Fin (n + 1)) (hD : D.toPDCode.IsPlanar)
  {D_A D_B : OrientedPDCode n}
  (hA : D_A.toPDCode = D.toPDCode.resolveCrossing c true)
  (hB : D_B.toPDCode = D.toPDCode.resolveCrossing c false)

section CommRing

variable (R : Type u) [CommRing R]

/-- Normalized Khovanov saddle cochain map specialized to literal underlying resolutions. -/
def khovanovSkeinSaddleMapOfEq (j : ℤ) :
    (D_A.khovanovComplex (D.isPlanar_of_toPDCode_eq_resolve c true hD hA) R
        (j + D.skeinQuantumShiftA D_A))⟦D.skeinCochainShiftA D_A⟧ ⟶
      (D_B.khovanovComplex (D.isPlanar_of_toPDCode_eq_resolve c false hD hB) R
        (j + D.skeinQuantumShiftB D_B))⟦D.skeinCochainShiftB D_B⟧ :=
  D.khovanovSkeinSaddleMap c hD _ _
    (PDCode.ResolutionEquiv.ofEq hA) (PDCode.ResolutionEquiv.ofEq hB) R j

/-- Normalized Khovanov skein mapping-cone isomorphism for literal underlying resolutions. -/
def khovanovSkeinMappingConeIsoOfEq (j : ℤ) :
    mappingCone (D.khovanovSkeinSaddleMapOfEq c hD hA hB R j) ≅
      (D.khovanovComplex hD R j)⟦(1 : ℤ)⟧ :=
  D.khovanovSkeinMappingConeIso c hD _ _
    (PDCode.ResolutionEquiv.ofEq hA) (PDCode.ResolutionEquiv.ofEq hB) R j

/-- Normalized Khovanov skein triangle specialized to literal underlying resolutions. -/
@[expose, simps! obj₁ obj₂ obj₃ mor₁ mor₂ mor₃]
def khovanovSkeinTriangleOfEq (j : ℤ) : Triangle (CochainComplex (ModuleCat.{u} R) ℤ) :=
  D.khovanovSkeinTriangle c hD
    (D.isPlanar_of_toPDCode_eq_resolve c true hD hA)
    (D.isPlanar_of_toPDCode_eq_resolve c false hD hB)
    (PDCode.ResolutionEquiv.ofEq hA) (PDCode.ResolutionEquiv.ofEq hB) R j

/-- The equality-specialized normalized Khovanov skein triangle is distinguished. -/
theorem khovanovSkeinTriangleOfEq_distinguished (j : ℤ) :
    (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).mapTriangle.obj
        (D.khovanovSkeinTriangleOfEq c hD hA hB R j) ∈
      distTriang (HomotopyCategory (ModuleCat.{u} R) (.up ℤ)) :=
  D.khovanovSkeinTriangle_distinguished c hD _ _
    (PDCode.ResolutionEquiv.ofEq hA) (PDCode.ResolutionEquiv.ofEq hB) R j

/-- Inclusion morphism in Khovanov cohomology for literal underlying resolutions `hA` and `hB`. -/
def khovanovSkeinInrOfEq (i j : ℤ) :
    D_B.khovanovHomology (D.isPlanar_of_toPDCode_eq_resolve c false hD hB) R
        (i - 1 + D.skeinCochainShiftB D_B) (j + D.skeinQuantumShiftB D_B) ⟶
      D.khovanovHomology hD R i j :=
  D.khovanovSkeinInr c hD (D.isPlanar_of_toPDCode_eq_resolve c true hD hA) _
    (PDCode.ResolutionEquiv.ofEq hA) (PDCode.ResolutionEquiv.ofEq hB) R i j

/-- Projection morphism in Khovanov cohomology for literal underlying resolutions `hA` and `hB`. -/
def khovanovSkeinProjOfEq (i j : ℤ) :
    D.khovanovHomology hD R i j ⟶
      D_A.khovanovHomology (D.isPlanar_of_toPDCode_eq_resolve c true hD hA) R
        (i + D.skeinCochainShiftA D_A) (j + D.skeinQuantumShiftA D_A) :=
  D.khovanovSkeinProj c hD _ (D.isPlanar_of_toPDCode_eq_resolve c false hD hB)
    (PDCode.ResolutionEquiv.ofEq hA) (PDCode.ResolutionEquiv.ofEq hB) R i j

/-- Connecting saddle morphism in Khovanov cohomology for literal underlying resolutions. -/
def khovanovSkeinConnectingOfEq (i j : ℤ) :
    D_A.khovanovHomology (D.isPlanar_of_toPDCode_eq_resolve c true hD hA) R
        (i + D.skeinCochainShiftA D_A) (j + D.skeinQuantumShiftA D_A) ⟶
      D_B.khovanovHomology (D.isPlanar_of_toPDCode_eq_resolve c false hD hB) R
        (i + D.skeinCochainShiftB D_B) (j + D.skeinQuantumShiftB D_B) :=
  D.khovanovSkeinConnecting c hD _ _
    (PDCode.ResolutionEquiv.ofEq hA) (PDCode.ResolutionEquiv.ofEq hB) R i j

/-- The composite of `khovanovSkeinInrOfEq` and `khovanovSkeinProjOfEq` vanishes. -/
@[reassoc (attr := simp)] theorem khovanovSkeinInrOfEq_comp_proj (i j : ℤ) :
    D.khovanovSkeinInrOfEq c hD hA hB R i j ≫ D.khovanovSkeinProjOfEq c hD hA hB R i j = 0 :=
  D.khovanovSkeinInr_comp_proj c hD _ _ _ _ R i j

/-- The composite of `khovanovSkeinProjOfEq` and `khovanovSkeinConnectingOfEq` vanishes. -/
@[reassoc (attr := simp)] theorem khovanovSkeinProjOfEq_comp_connecting (i j : ℤ) :
    D.khovanovSkeinProjOfEq c hD hA hB R i j ≫
      D.khovanovSkeinConnectingOfEq c hD hA hB R i j = 0 :=
  D.khovanovSkeinProj_comp_connecting c hD _ _ _ _ R i j

/-- The composite of `khovanovSkeinConnectingOfEq` and `khovanovSkeinInrOfEq` vanishes. -/
@[reassoc (attr := simp)] theorem khovanovSkeinConnectingOfEq_comp_inr (i j : ℤ) :
    D.khovanovSkeinConnectingOfEq c hD hA hB R (i - 1) j ≫
      D.khovanovSkeinInrOfEq c hD hA hB R i j = 0 :=
  D.khovanovSkeinConnecting_comp_inr c hD _ _ _ _ R i j

/-- Exactness at $\mathrm{Kh}^{i, j}(D; R)$ for literal underlying resolutions `hA` and `hB`. -/
theorem exact_khovanovSkeinOfEq_at_D (i j : ℤ) :
    (ShortComplex.mk (D.khovanovSkeinInrOfEq c hD hA hB R i j)
      (D.khovanovSkeinProjOfEq c hD hA hB R i j)
      (D.khovanovSkeinInrOfEq_comp_proj c hD hA hB R i j)).Exact :=
  D.exact_khovanovSkein_at_D c hD _ _ _ _ R i j

/-- Exactness at $\mathrm{Kh}^{i + a_A, j + q_A}(D_A; R)$ for literal underlying resolutions. -/
theorem exact_khovanovSkeinOfEq_at_DA (i j : ℤ) :
    (ShortComplex.mk (D.khovanovSkeinProjOfEq c hD hA hB R i j)
      (D.khovanovSkeinConnectingOfEq c hD hA hB R i j)
      (D.khovanovSkeinProjOfEq_comp_connecting c hD hA hB R i j)).Exact :=
  D.exact_khovanovSkein_at_DA c hD _ _ _ _ R i j

/-- Exactness at $\mathrm{Kh}^{i - 1 + a_B, j + q_B}(D_B; R)$ for literal underlying resolutions. -/
theorem exact_khovanovSkeinOfEq_at_DB (i j : ℤ) :
    (ShortComplex.mk (D.khovanovSkeinConnectingOfEq c hD hA hB R (i - 1) j)
      (D.khovanovSkeinInrOfEq c hD hA hB R i j)
      (D.khovanovSkeinConnectingOfEq_comp_inr c hD hA hB R i j)).Exact :=
  D.exact_khovanovSkein_at_DB c hD _ _ _ _ R i j

end CommRing

/-- Rank subadditivity of Khovanov cohomology for literal underlying resolutions. -/
theorem finrank_khovanovHomology_le_add_skein_ofEq
    (hA : D_A.toPDCode = D.toPDCode.resolveCrossing c true)
    (hB : D_B.toPDCode = D.toPDCode.resolveCrossing c false) (K : Type u) [Field K] (i j : ℤ) :
    Module.finrank K (D.khovanovHomology hD K i j) ≤
      Module.finrank K (D_A.khovanovHomology (D.isPlanar_of_toPDCode_eq_resolve c true hD hA) K
          (i + D.skeinCochainShiftA D_A) (j + D.skeinQuantumShiftA D_A)) +
        Module.finrank K (D_B.khovanovHomology (D.isPlanar_of_toPDCode_eq_resolve c false hD hB) K
          (i - 1 + D.skeinCochainShiftB D_B) (j + D.skeinQuantumShiftB D_B)) :=
  D.finrank_khovanovHomology_le_add_skein c hD _ _
    (PDCode.ResolutionEquiv.ofEq hA) (PDCode.ResolutionEquiv.ofEq hB) K i j

end SkeinOfEq

/-! ### Positive and negative crossing specializations using `resolveOrientedCrossing` -/

section CrossingSignSpecializations

variable {n : ℕ} (D : OrientedPDCode (n + 1)) (c : Fin (n + 1)) (hD : D.toPDCode.IsPlanar)

/-- **Positive-crossing skein exactness at $D$:** when `D.crossingSign c = 1`, taking
`D.resolveOrientedCrossing c` as $D_A$ yields exactness at $\mathrm{Kh}^{i, j}(D; R)$. -/
theorem exact_khovanovSkein_pos_at_D (hc : D.crossingSign c = 1)
    {D_B : OrientedPDCode n} (hD_B : D_B.toPDCode.IsPlanar)
    (E_B : D_B.toPDCode.ResolutionEquiv (D.toPDCode.resolveCrossing c false))
    (R : Type u) [CommRing R] (i j : ℤ) :
    (ShortComplex.mk
      (D.khovanovSkeinInr c hD (D.isPlanar_resolveOrientedCrossing c hD) hD_B
        (PDCode.ResolutionEquiv.ofEq (D.toPDCode_resolveOrientedCrossing_of_pos c hc)) E_B R i j)
      (D.khovanovSkeinProj c hD (D.isPlanar_resolveOrientedCrossing c hD) hD_B
        (PDCode.ResolutionEquiv.ofEq (D.toPDCode_resolveOrientedCrossing_of_pos c hc)) E_B R i j)
      (D.khovanovSkeinInr_comp_proj c hD (D.isPlanar_resolveOrientedCrossing c hD) hD_B
        (PDCode.ResolutionEquiv.ofEq (D.toPDCode_resolveOrientedCrossing_of_pos c hc))
        E_B R i j)).Exact :=
  D.exact_khovanovSkein_at_D c hD _ hD_B _ E_B R i j

/-- **Negative-crossing skein exactness at $D$:** when `D.crossingSign c = -1`, taking
`D.resolveOrientedCrossing c` as $D_B$ yields exactness at $\mathrm{Kh}^{i, j}(D; R)$. -/
theorem exact_khovanovSkein_neg_at_D (hc : D.crossingSign c = -1)
    {D_A : OrientedPDCode n} (hD_A : D_A.toPDCode.IsPlanar)
    (E_A : D_A.toPDCode.ResolutionEquiv (D.toPDCode.resolveCrossing c true))
    (R : Type u) [CommRing R] (i j : ℤ) :
    (ShortComplex.mk
      (D.khovanovSkeinInr c hD hD_A (D.isPlanar_resolveOrientedCrossing c hD) E_A
        (PDCode.ResolutionEquiv.ofEq (D.toPDCode_resolveOrientedCrossing_of_neg c hc)) R i j)
      (D.khovanovSkeinProj c hD hD_A (D.isPlanar_resolveOrientedCrossing c hD) E_A
        (PDCode.ResolutionEquiv.ofEq (D.toPDCode_resolveOrientedCrossing_of_neg c hc)) R i j)
      (D.khovanovSkeinInr_comp_proj c hD hD_A (D.isPlanar_resolveOrientedCrossing c hD) E_A
        (PDCode.ResolutionEquiv.ofEq (D.toPDCode_resolveOrientedCrossing_of_neg c hc))
        R i j)).Exact :=
  D.exact_khovanovSkein_at_D c hD hD_A _ E_A _ R i j

/-- **Positive-crossing rank subadditivity:** when `D.crossingSign c = 1`,
$\dim_K \mathrm{Kh}^{i, j}(D; K) \le \dim_K \mathrm{Kh}^{i, j - 1}(D_A; K) +
\dim_K \mathrm{Kh}^{i - 1 + a_B, j + q_B}(D_B; K)$ for canonical $D_A$. -/
theorem finrank_khovanovHomology_le_add_skein_of_pos (hc : D.crossingSign c = 1)
    {D_B : OrientedPDCode n} (hD_B : D_B.toPDCode.IsPlanar)
    (E_B : D_B.toPDCode.ResolutionEquiv (D.toPDCode.resolveCrossing c false))
    (K : Type u) [Field K] (i j : ℤ) :
    Module.finrank K (D.khovanovHomology hD K i j) ≤
      Module.finrank K ((D.resolveOrientedCrossing c).khovanovHomology
          (D.isPlanar_resolveOrientedCrossing c hD) K i (j - 1)) +
        Module.finrank K (D_B.khovanovHomology hD_B K
          (i - 1 + D.skeinCochainShiftB D_B) (j + D.skeinQuantumShiftB D_B)) := by
  have h := D.finrank_khovanovHomology_le_add_skein c hD
    (D.isPlanar_resolveOrientedCrossing c hD) hD_B
    (PDCode.ResolutionEquiv.ofEq (D.toPDCode_resolveOrientedCrossing_of_pos c hc)) E_B K i j
  have ha : i + D.skeinCochainShiftA (D.resolveOrientedCrossing c) = i := by
    rw [D.skeinCochainShiftA_resolveOrientedCrossing_of_pos hc, add_zero]
  have hq : j + D.skeinQuantumShiftA (D.resolveOrientedCrossing c) = j - 1 := by
    rw [D.skeinQuantumShiftA_resolveOrientedCrossing_of_pos hc]; omega
  rwa [ha, hq] at h

/-- **Negative-crossing rank subadditivity:** when `D.crossingSign c = -1`,
$\dim_K \mathrm{Kh}^{i, j}(D; K) \le \dim_K \mathrm{Kh}^{i + a_A, j + q_A}(D_A; K) +
\dim_K \mathrm{Kh}^{i, j + 1}(D_B; K)$ for canonical $D_B$. -/
theorem finrank_khovanovHomology_le_add_skein_of_neg (hc : D.crossingSign c = -1)
    {D_A : OrientedPDCode n} (hD_A : D_A.toPDCode.IsPlanar)
    (E_A : D_A.toPDCode.ResolutionEquiv (D.toPDCode.resolveCrossing c true))
    (K : Type u) [Field K] (i j : ℤ) :
    Module.finrank K (D.khovanovHomology hD K i j) ≤
      Module.finrank K (D_A.khovanovHomology hD_A K
          (i + D.skeinCochainShiftA D_A) (j + D.skeinQuantumShiftA D_A)) +
        Module.finrank K ((D.resolveOrientedCrossing c).khovanovHomology
          (D.isPlanar_resolveOrientedCrossing c hD) K i (j + 1)) := by
  have h := D.finrank_khovanovHomology_le_add_skein c hD hD_A
    (D.isPlanar_resolveOrientedCrossing c hD) E_A
    (PDCode.ResolutionEquiv.ofEq (D.toPDCode_resolveOrientedCrossing_of_neg c hc)) K i j
  have ha : i - 1 + D.skeinCochainShiftB (D.resolveOrientedCrossing c) = i := by
    rw [D.skeinCochainShiftB_resolveOrientedCrossing_of_neg hc]; omega
  have hq : j + D.skeinQuantumShiftB (D.resolveOrientedCrossing c) = j + 1 := by
    rw [D.skeinQuantumShiftB_resolveOrientedCrossing_of_neg hc]
  rwa [ha, hq] at h

end CrossingSignSpecializations

/-! ### Concrete `[Nontrivial]` witness on the positive one-crossing kink -/

section Witnesses

private theorem isPlanar_positiveKink : positiveKink.toPDCode.IsPlanar := by
  rw [toPDCode_positiveKink]; exact PDCode.isPlanar_kink

private theorem toPDCode_unknot_eq_resolve_positiveKink :
    (unknot true).toPDCode = positiveKink.toPDCode.resolveCrossing 0 false := by
  refine PDCode.ext (Equiv.ext (·.elim0)) (Subtype.ext (Equiv.ext (·.elim0))) ?_ (funext (·.elim0))
  rw [← (unknot true).card_crossinglessComponents, crossinglessComponents_unknot,
    Multiset.card_singleton, toPDCode_positiveKink,
    PDCode.crossinglessComponentCount_resolveCrossing_kink_false]

private theorem finrank_two_circles_neg_two (D_A : OrientedPDCode 0) (hD_A : D_A.toPDCode.IsPlanar)
    (hc : D_A.crossinglessComponentCount = 2) :
    Module.finrank ℚ (D_A.khovanovHomology hD_A ℚ 0 (-2)) = 1 := by
  have h := coeff_pow_eq_finrank_homology_khovanovComplex D_A hD_A ℚ (-2)
  rw [hc, sq, add_mul, mul_add, mul_add, ← T_add, ← T_add, ← T_add, ← T_add] at h
  have hsum : ((T (1 + 1) + T (1 + -1) + (T (-1 + 1) + T (-1 + -1)) : ℤ[T;T⁻¹]).coeff (-2)) =
      (T 2 : ℤ[T;T⁻¹]).coeff (-2) + (T 0 : ℤ[T;T⁻¹]).coeff (-2) +
        ((T 0 : ℤ[T;T⁻¹]).coeff (-2) + (T (-2) : ℤ[T;T⁻¹]).coeff (-2)) := by
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]; rfl
  rw [hsum, show (T 2 : ℤ[T;T⁻¹]).coeff (-2) = 0 by simp,
    show (T 0 : ℤ[T;T⁻¹]).coeff (-2) = 0 by simp,
    show (T (-2) : ℤ[T;T⁻¹]).coeff (-2) = 1 by simp] at h
  exact Nat.cast_injective h.symm

/-- **Non-vacuity witness on `positiveKink` over $\mathbb{Q}$:** applying the normalized Khovanov
skein exact sequence of `positiveKink` at crossing `0` in bidegree $(i, j) = (0, -1)$ proves
$\dim_{\mathbb{Q}} \mathrm{Kh}^{0, -1}(\mathrm{positiveKink}; \mathbb{Q}) = 1$ and `Nontrivial`. -/
theorem nontrivial_khovanovHomology_positiveKink_rat :
    ∃ hK : positiveKink.toPDCode.IsPlanar,
      Module.finrank ℚ (positiveKink.khovanovHomology hK ℚ 0 (-1)) = 1 ∧
        Nontrivial (positiveKink.khovanovHomology hK ℚ 0 (-1)) := by
  let hK : positiveKink.toPDCode.IsPlanar := isPlanar_positiveKink
  refine ⟨hK, ?_⟩
  have hsign : positiveKink.crossingSign 0 = 1 := crossingSign_positiveKink 0
  let D_A := positiveKink.resolveOrientedCrossing 0
  have hA : D_A.toPDCode = positiveKink.toPDCode.resolveCrossing 0 true :=
    positiveKink.toPDCode_resolveOrientedCrossing_of_pos 0 hsign
  let D_B := unknot true
  have hB : D_B.toPDCode = positiveKink.toPDCode.resolveCrossing 0 false :=
    toPDCode_unknot_eq_resolve_positiveKink
  have hexD := positiveKink.exact_khovanovSkeinOfEq_at_D 0 hK hA hB ℚ 0 (-1)
  have hexDA := positiveKink.exact_khovanovSkeinOfEq_at_DA 0 hK hA hB ℚ 0 (-1)
  have hz1 : IsZero (D_B.khovanovHomology
      (positiveKink.isPlanar_of_toPDCode_eq_resolve 0 false hK hB) ℚ
      (0 - 1 + positiveKink.skeinCochainShiftB D_B)
      (-1 + positiveKink.skeinQuantumShiftB D_B)) :=
    isZero_homology_khovanovComplex_of_ne_zero D_B _ ℚ _
      (by simp [D_B, skeinCochainShiftB_def, negativeCrossingCount_def])
  have hz2 : IsZero (D_B.khovanovHomology
      (positiveKink.isPlanar_of_toPDCode_eq_resolve 0 false hK hB) ℚ
      (0 + positiveKink.skeinCochainShiftB D_B) (-1 + positiveKink.skeinQuantumShiftB D_B)) :=
    isZero_homology_khovanovComplex_unknot ℚ true _ (Or.inr
      (by simp [D_B, skeinQuantumShiftB_def, positiveCrossingCount_def, negativeCrossingCount_def]))
  have _ : Mono (positiveKink.khovanovSkeinProjOfEq 0 hK hA hB ℚ 0 (-1)) :=
    hexD.mono_g (hz1.eq_of_src _ _)
  have _ : Epi (positiveKink.khovanovSkeinProjOfEq 0 hK hA hB ℚ 0 (-1)) :=
    hexDA.epi_f (hz2.eq_of_tgt _ _)
  have _ : IsIso (positiveKink.khovanovSkeinProjOfEq 0 hK hA hB ℚ 0 (-1)) := isIso_of_mono_of_epi _
  have hfeq :=
    (asIso (positiveKink.khovanovSkeinProjOfEq 0 hK hA hB ℚ 0 (-1))).toLinearEquiv.finrank_eq
  have haA : (0 : ℤ) + positiveKink.skeinCochainShiftA D_A = 0 := by
    rw [positiveKink.skeinCochainShiftA_resolveOrientedCrossing_of_pos hsign, add_zero]
  have hqA : (-1 : ℤ) + positiveKink.skeinQuantumShiftA D_A = -2 := by
    rw [positiveKink.skeinQuantumShiftA_resolveOrientedCrossing_of_pos hsign]; omega
  have hcA : D_A.crossinglessComponentCount = 2 := by
    rw [hA, toPDCode_positiveKink, PDCode.crossinglessComponentCount_resolveCrossing_kink_true]
  have hrk : Module.finrank ℚ (positiveKink.khovanovHomology hK ℚ 0 (-1)) = 1 := by
    rw [hfeq, haA, hqA]; exact finrank_two_circles_neg_two D_A _ hcA
  exact ⟨hrk, Module.nontrivial_of_finrank_eq_succ hrk⟩

end Witnesses

end TauCeti.OrientedPDCode
