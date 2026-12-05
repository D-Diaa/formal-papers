module

public import PaperLib.KnotTheory.PDCode.RegularIsotopy
public import TauCeti.KnotTheory.PDCode.ResolvedCircle.Seifert

/-!
# Monoidal Laws, Congruence, Seifert Additivity, and Jones Formula for Disjoint Unions

Symmetric monoidal unit, braiding, and associator laws of `disjointUnion` up to canonical index
relabelling, congruence of all four diagram equivalence relations, Seifert circle additivity, and
the Jones polynomial disjoint-union formula (`PDCode` and `OrientedPDCode`).

## Main declarations

* `KnotTheory.PDCode.disjointUnionZeroLeftHalfEdgeEquiv`,
  `KnotTheory.PDCode.disjointUnionCommHalfEdgeEquiv`,
  `KnotTheory.PDCode.disjointUnionAssocHalfEdgeEquiv`: unit, braiding, and associator half-edge
  equivalences.
* `KnotTheory.PDCode.relabel_empty_disjointUnion`, `KnotTheory.PDCode.disjointUnion_empty`,
  `KnotTheory.PDCode.relabel_disjointUnion_comm`, `KnotTheory.PDCode.relabel_disjointUnion_assoc`
  (+ `KnotTheory.OrientedPDCode`): monoidal laws and equivalence corollaries.
* `KnotTheory.PDCode.RegularEquiv.disjointUnion`,
  `KnotTheory.PDCode.ReidemeisterEquiv.disjointUnion`,
  `KnotTheory.OrientedPDCode.RegularEquiv.disjointUnion`,
  `KnotTheory.OrientedPDCode.ReidemeisterEquiv.disjointUnion`: congruence under disjoint union.
* `KnotTheory.OrientedPDCode.seifertState_disjointUnion`,
  `KnotTheory.OrientedPDCode.stateLoopCount_seifertState_disjointUnion`,
  `KnotTheory.OrientedPDCode.card_seifertCircle_disjointUnion`,
  `KnotTheory.OrientedPDCode.jonesPolynomial_disjointUnion`: Seifert and Jones laws.
-/

public section

namespace KnotTheory.PDCode
open TauCeti TauCeti.PDCode
section MonoidalEquivs
/-- Left-unit half-edge index equivalence `Fin (4 * (0 + n)) ≃ Fin (4 * n)`. -/
def disjointUnionZeroLeftHalfEdgeEquiv (n : ℕ) : Fin (4 * (0 + n)) ≃ Fin (4 * n) :=
  finCongr (by omega)

/-- Defining formula for `disjointUnionZeroLeftHalfEdgeEquiv`. -/
theorem disjointUnionZeroLeftHalfEdgeEquiv_def (n : ℕ) :
    disjointUnionZeroLeftHalfEdgeEquiv n = finCongr (by omega) := (rfl)

/-- Evaluating `disjointUnionZeroLeftHalfEdgeEquiv` on the right half-edge block is the identity. -/
@[simp] theorem disjointUnionZeroLeftHalfEdgeEquiv_inr (n : ℕ) (x : Fin (4 * n)) :
    disjointUnionZeroLeftHalfEdgeEquiv n (disjointUnionHalfEdgeEquiv 0 n (.inr x)) = x := by
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
  rw [disjointUnionHalfEdgeEquiv_inr_crossingSlot]
  exact Fin.ext (by simp [disjointUnionZeroLeftHalfEdgeEquiv, crossingSlotEquiv_apply_val])

/-- Applying the inverse of `disjointUnionZeroLeftHalfEdgeEquiv` embeds into the right block. -/
@[simp] theorem disjointUnionZeroLeftHalfEdgeEquiv_symm_apply (n : ℕ) (x : Fin (4 * n)) :
    (disjointUnionZeroLeftHalfEdgeEquiv n).symm x = disjointUnionHalfEdgeEquiv 0 n (.inr x) :=
  (disjointUnionZeroLeftHalfEdgeEquiv n).symm_apply_eq.mpr
    (disjointUnionZeroLeftHalfEdgeEquiv_inr n x).symm

/-- Canonical half-edge index equivalence swapping the two blocks of `D.disjointUnion E`. -/
def disjointUnionCommHalfEdgeEquiv (n m : ℕ) : Fin (4 * (n + m)) ≃ Fin (4 * (m + n)) :=
  (disjointUnionHalfEdgeEquiv n m).symm.trans
    ((Equiv.sumComm (Fin (4 * n)) (Fin (4 * m))).trans (disjointUnionHalfEdgeEquiv m n))

/-- Defining formula for `disjointUnionCommHalfEdgeEquiv`. -/
theorem disjointUnionCommHalfEdgeEquiv_def (n m : ℕ) :
    disjointUnionCommHalfEdgeEquiv n m = (disjointUnionHalfEdgeEquiv n m).symm.trans
      ((Equiv.sumComm (Fin (4 * n)) (Fin (4 * m))).trans (disjointUnionHalfEdgeEquiv m n)) := (rfl)

/-- `disjointUnionCommHalfEdgeEquiv` sends the left half-edge block to the swapped right block. -/
@[simp] theorem disjointUnionCommHalfEdgeEquiv_inl (n m : ℕ) (x : Fin (4 * n)) :
    disjointUnionCommHalfEdgeEquiv n m (disjointUnionHalfEdgeEquiv n m (.inl x)) =
      disjointUnionHalfEdgeEquiv m n (.inr x) := by simp [disjointUnionCommHalfEdgeEquiv]

/-- `disjointUnionCommHalfEdgeEquiv` sends the right half-edge block to the swapped left block. -/
@[simp] theorem disjointUnionCommHalfEdgeEquiv_inr (n m : ℕ) (x : Fin (4 * m)) :
    disjointUnionCommHalfEdgeEquiv n m (disjointUnionHalfEdgeEquiv n m (.inr x)) =
      disjointUnionHalfEdgeEquiv m n (.inl x) := by simp [disjointUnionCommHalfEdgeEquiv]

/-- The inverse of `disjointUnionCommHalfEdgeEquiv n m` is `disjointUnionCommHalfEdgeEquiv m n`. -/
@[simp] theorem disjointUnionCommHalfEdgeEquiv_symm (n m : ℕ) :
    (disjointUnionCommHalfEdgeEquiv n m).symm = disjointUnionCommHalfEdgeEquiv m n :=
  Equiv.ext fun x ↦ by
    obtain ⟨y | y, rfl⟩ := (disjointUnionHalfEdgeEquiv m n).surjective x <;>
      apply (disjointUnionCommHalfEdgeEquiv n m).injective <;> simp

/-- Canonical associativity equivalence for half-edge indices across nested disjoint unions. -/
def disjointUnionAssocHalfEdgeEquiv (n m k : ℕ) :
    Fin (4 * (n + m + k)) ≃ Fin (4 * (n + (m + k))) := finCongr (by omega)

/-- Defining formula for `disjointUnionAssocHalfEdgeEquiv`. -/
theorem disjointUnionAssocHalfEdgeEquiv_def (n m k : ℕ) :
    disjointUnionAssocHalfEdgeEquiv n m k = finCongr (by omega) := (rfl)

/-- `disjointUnionAssocHalfEdgeEquiv` maps the first block `(n + m) + k` to `n + (m + k)`. -/
@[simp] theorem disjointUnionAssocHalfEdgeEquiv_inl_inl (n m k : ℕ) (x : Fin (4 * n)) :
    disjointUnionAssocHalfEdgeEquiv n m k
      (disjointUnionHalfEdgeEquiv (n + m) k (.inl (disjointUnionHalfEdgeEquiv n m (.inl x)))) =
      disjointUnionHalfEdgeEquiv n (m + k) (.inl x) := by
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
  exact Fin.ext (by simp [disjointUnionAssocHalfEdgeEquiv, crossingSlotEquiv_apply_val])

/-- `disjointUnionAssocHalfEdgeEquiv` maps the middle block `m` to the left of `m + k`. -/
@[simp] theorem disjointUnionAssocHalfEdgeEquiv_inl_inr (n m k : ℕ) (x : Fin (4 * m)) :
    disjointUnionAssocHalfEdgeEquiv n m k
      (disjointUnionHalfEdgeEquiv (n + m) k (.inl (disjointUnionHalfEdgeEquiv n m (.inr x)))) =
      disjointUnionHalfEdgeEquiv n (m + k) (.inr (disjointUnionHalfEdgeEquiv m k (.inl x))) := by
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv m).surjective x
  exact Fin.ext (by simp [disjointUnionAssocHalfEdgeEquiv, crossingSlotEquiv_apply_val])

/-- `disjointUnionAssocHalfEdgeEquiv` maps the third block `k` to the right of `m + k`. -/
@[simp] theorem disjointUnionAssocHalfEdgeEquiv_inr (n m k : ℕ) (x : Fin (4 * k)) :
    disjointUnionAssocHalfEdgeEquiv n m k (disjointUnionHalfEdgeEquiv (n + m) k (.inr x)) =
      disjointUnionHalfEdgeEquiv n (m + k) (.inr (disjointUnionHalfEdgeEquiv m k (.inr x))) := by
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv k).surjective x
  exact Fin.ext (by simp [disjointUnionAssocHalfEdgeEquiv, crossingSlotEquiv_apply_val]; omega)

/-- Inverse of `disjointUnionAssocHalfEdgeEquiv` on the first block `n`. -/
@[simp] theorem disjointUnionAssocHalfEdgeEquiv_symm_inl (n m k : ℕ) (x : Fin (4 * n)) :
    (disjointUnionAssocHalfEdgeEquiv n m k).symm (disjointUnionHalfEdgeEquiv n (m + k) (.inl x)) =
      disjointUnionHalfEdgeEquiv (n + m) k (.inl (disjointUnionHalfEdgeEquiv n m (.inl x))) :=
  (disjointUnionAssocHalfEdgeEquiv n m k).symm_apply_eq.mpr
    (disjointUnionAssocHalfEdgeEquiv_inl_inl n m k x).symm

/-- Inverse of `disjointUnionAssocHalfEdgeEquiv` on the middle block `m`. -/
@[simp] theorem disjointUnionAssocHalfEdgeEquiv_symm_inr_inl (n m k : ℕ) (x : Fin (4 * m)) :
    (disjointUnionAssocHalfEdgeEquiv n m k).symm
      (disjointUnionHalfEdgeEquiv n (m + k) (.inr (disjointUnionHalfEdgeEquiv m k (.inl x)))) =
      disjointUnionHalfEdgeEquiv (n + m) k (.inl (disjointUnionHalfEdgeEquiv n m (.inr x))) :=
  (disjointUnionAssocHalfEdgeEquiv n m k).symm_apply_eq.mpr
    (disjointUnionAssocHalfEdgeEquiv_inl_inr n m k x).symm

/-- Inverse of `disjointUnionAssocHalfEdgeEquiv` on the third block `k`. -/
@[simp] theorem disjointUnionAssocHalfEdgeEquiv_symm_inr_inr (n m k : ℕ) (x : Fin (4 * k)) :
    (disjointUnionAssocHalfEdgeEquiv n m k).symm
      (disjointUnionHalfEdgeEquiv n (m + k) (.inr (disjointUnionHalfEdgeEquiv m k (.inr x)))) =
      disjointUnionHalfEdgeEquiv (n + m) k (.inr x) :=
  (disjointUnionAssocHalfEdgeEquiv n m k).symm_apply_eq.mpr
    (disjointUnionAssocHalfEdgeEquiv_inr n m k x).symm
end MonoidalEquivs
section MonoidalAndCongruence
variable {n n₁ n₂ m m₁ m₂ k r : ℕ}
private abbrev dHe (n m : ℕ) := disjointUnionHalfEdgeEquiv n m

private abbrev hSucc (n : ℕ) := halfEdgeSuccEquiv n

private theorem pdCode_ext {D₁ D₂ : PDCode n}
    (hc1 : ∀ i s, D₁.crossing i s = D₂.crossing i s)
    (he : ∀ x, D₁.edgePair.val x = D₂.edgePair.val x)
    (hc : D₁.crossinglessComponentCount = D₂.crossinglessComponentCount)
    (ho : ∀ i, D₁.overPair i = D₂.overPair i) : D₁ = D₂ := by
  refine PDCode.ext (Equiv.ext fun x ↦ ?_) (Subtype.ext (Equiv.ext he)) hc (funext ho)
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
  rw [← D₁.crossing_apply, hc1, D₂.crossing_apply]

private theorem disjointUnionHalfEdgeEquiv_zero_right_inl (x : Fin (4 * n)) :
    dHe n 0 (.inl x) = x := by
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
  rw [disjointUnionHalfEdgeEquiv_inl_crossingSlot]
  exact Fin.ext (by simp [crossingSlotEquiv_apply_val])

private theorem du_edge_inl (D : PDCode n) (E : PDCode m) (x : Fin (4 * n)) :
    (D.disjointUnion E).edgePair.val (dHe n m (.inl x)) = dHe n m (.inl (D.edgePair.val x)) := by
  simp [disjointUnion_edgePair_val, Equiv.permCongr_apply]

private theorem du_edge_inr (D : PDCode n) (E : PDCode m) (x : Fin (4 * m)) :
    (D.disjointUnion E).edgePair.val (dHe n m (.inr x)) = dHe n m (.inr (E.edgePair.val x)) := by
  simp [disjointUnion_edgePair_val, Equiv.permCongr_apply]

/-- A `0`-crossing unoriented PD-code with no crossing-free circles is a left unit up to relabel. -/
theorem relabel_disjointUnion_of_crossinglessComponentCount_eq_zero_left {Z : PDCode 0}
    (hZ : Z.crossinglessComponentCount = 0) (D : PDCode n) :
    (Z.disjointUnion D).relabel (disjointUnionZeroLeftHalfEdgeEquiv n)
      (finCongr (Nat.zero_add n)) = D := by
  have hc (i : Fin n) : (finCongr (Nat.zero_add n)).symm i = Fin.natAdd 0 i := Fin.ext (by simp)
  refine pdCode_ext (fun i s ↦ by rw [crossing_relabel, hc, crossing_disjointUnion_natAdd,
      disjointUnionZeroLeftHalfEdgeEquiv_inr]) (fun x ↦ ?_) (by simp [hZ])
    (fun i ↦ by rw [relabel_overPair, hc, disjointUnion_overPair_natAdd])
  rw [relabel_edgePair, PerfectMatching.congr_val_apply,
    disjointUnionZeroLeftHalfEdgeEquiv_symm_apply, disjointUnion_edgePair_val,
    Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.Perm.sumCongr_apply, Sum.map_inr,
    disjointUnionZeroLeftHalfEdgeEquiv_inr]

/-- Left-unit law for unoriented disjoint union with `OrientedPDCode.empty.toPDCode`. -/
@[simp] theorem relabel_empty_disjointUnion (D : PDCode n) :
    (OrientedPDCode.empty.toPDCode.disjointUnion D).relabel
      (disjointUnionZeroLeftHalfEdgeEquiv n) (finCongr (Nat.zero_add n)) = D :=
  relabel_disjointUnion_of_crossinglessComponentCount_eq_zero_left
    (by simp [← OrientedPDCode.empty.card_crossinglessComponents]) D

/-- A `0`-crossing unoriented PD-code with no crossing-free circles is a strict right unit. -/
theorem disjointUnion_eq_self_of_crossinglessComponentCount_eq_zero_right (D : PDCode n)
    {Z : PDCode 0} (hZ : Z.crossinglessComponentCount = 0) : D.disjointUnion Z = D := by
  have hc (i : Fin n) : Fin.castAdd 0 i = i := Fin.ext rfl
  refine pdCode_ext (fun i s ↦ by simpa only [hc, disjointUnionHalfEdgeEquiv_zero_right_inl] using
      crossing_disjointUnion_castAdd D Z i s) (fun x ↦ ?_) (by simp [hZ])
    (fun i ↦ by simpa only [hc] using disjointUnion_overPair_castAdd D Z i)
  exact (congrArg (D.disjointUnion Z).edgePair.val
    (disjointUnionHalfEdgeEquiv_zero_right_inl x)).symm.trans <|
    (du_edge_inl D Z x).trans (disjointUnionHalfEdgeEquiv_zero_right_inl _)

/-- Strict right-unit law for unoriented disjoint union with `OrientedPDCode.empty.toPDCode`. -/
@[simp] theorem disjointUnion_empty (D : PDCode n) :
    D.disjointUnion OrientedPDCode.empty.toPDCode = D :=
  disjointUnion_eq_self_of_crossinglessComponentCount_eq_zero_right D
    (by simp [← OrientedPDCode.empty.card_crossinglessComponents])

/-- **Commutativity (braiding) of unoriented disjoint union up to relabelling.** -/
@[simp] theorem relabel_disjointUnion_comm (D : PDCode n) (E : PDCode m) :
    (D.disjointUnion E).relabel (disjointUnionCommHalfEdgeEquiv n m) finAddFlip =
      E.disjointUnion D := by
  have hsymm : (finAddFlip : Fin (n + m) ≃ Fin (m + n)).symm = finAddFlip :=
    Equiv.ext fun i ↦ by induction i using Fin.addCases <;> apply finAddFlip.injective <;> simp
  refine pdCode_ext
    (fun i s ↦ by rw [crossing_relabel, hsymm]; induction i using Fin.addCases <;> simp)
    (fun x ↦ ?_) (by simp [Nat.add_comm])
    (fun i ↦ by rw [relabel_overPair, hsymm]; induction i using Fin.addCases <;> simp)
  obtain ⟨y | y, rfl⟩ := (dHe m n).surjective x <;>
    simp [disjointUnion_edgePair_val, Equiv.permCongr_apply]

/-- **Associativity of unoriented disjoint union up to relabelling.** -/
@[simp] theorem relabel_disjointUnion_assoc (D : PDCode n) (E : PDCode m) (F : PDCode k) :
    ((D.disjointUnion E).disjointUnion F).relabel
        (disjointUnionAssocHalfEdgeEquiv n m k) (finCongr (Nat.add_assoc n m k)) =
      D.disjointUnion (E.disjointUnion F) := by
  let c := finCongr (Nat.add_assoc n m k)
  have h1 (i : Fin n) : c.symm (Fin.castAdd (m + k) i) = Fin.castAdd k (Fin.castAdd m i) :=
    Fin.ext (by simp [c])
  have h2 (i : Fin m) : c.symm (Fin.natAdd n (Fin.castAdd k i)) = Fin.castAdd k (Fin.natAdd n i) :=
    Fin.ext (by simp [c])
  have h3 (i : Fin k) : c.symm (Fin.natAdd n (Fin.natAdd m i)) = Fin.natAdd (n + m) i :=
    Fin.ext (by simp [c]; omega)
  refine pdCode_ext (fun i s ↦ ?_) (fun x ↦ ?_) (by simp [Nat.add_assoc]) (fun i ↦ ?_)
  · rw [crossing_relabel]; induction i using Fin.addCases with
    | left i => rw [h1]; simp
    | right j => induction j using Fin.addCases with
      | left i => rw [h2]; simp
      | right i => rw [h3]; simp
  · obtain ⟨y | z, rfl⟩ := (dHe n (m + k)).surjective x
    · simp [disjointUnion_edgePair_val, Equiv.permCongr_apply]
    · obtain ⟨y | y, rfl⟩ := (dHe m k).surjective z <;>
        simp [disjointUnion_edgePair_val, Equiv.permCongr_apply]
  · rw [relabel_overPair]; induction i using Fin.addCases with
    | left i => rw [h1]; simp
    | right j => induction j using Fin.addCases with
      | left i => rw [h2]; simp
      | right i => rw [h3]; simp

private theorem castAdd_ne_natAdd {a b : ℕ} (i : Fin a) (j : Fin b) :
    Fin.castAdd b i ≠ Fin.natAdd a j := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega

private theorem hSucc_inr_du (n m : ℕ) (s : Fin 4) :
    hSucc (n + m) (.inr s) = dHe n (m + 1) (.inr (hSucc m (.inr s))) := by
  rw [← crossingSlotEquiv_succ_last, ← crossingSlotEquiv_succ_last,
    disjointUnionHalfEdgeEquiv_inr_crossingSlot]
  exact Fin.ext (by simp [crossingSlotEquiv_apply_val])

private theorem hSucc_inl_inl_du (n m : ℕ) (x : Fin (4 * n)) :
    hSucc (n + m) (.inl (dHe n m (.inl x))) = dHe n (m + 1) (.inl x) := by
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
  rw [disjointUnionHalfEdgeEquiv_inl_crossingSlot, ← crossingSlotEquiv_succ_castSucc,
    disjointUnionHalfEdgeEquiv_inl_crossingSlot]; rfl

private theorem hSucc_inl_inr_du (n m : ℕ) (x : Fin (4 * m)) :
    hSucc (n + m) (.inl (dHe n m (.inr x))) = dHe n (m + 1) (.inr (hSucc m (.inl x))) := by
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv m).surjective x
  rw [disjointUnionHalfEdgeEquiv_inr_crossingSlot, ← crossingSlotEquiv_succ_castSucc,
    ← crossingSlotEquiv_succ_castSucc, disjointUnionHalfEdgeEquiv_inr_crossingSlot]; rfl

private theorem hTwo_inr_du (n m : ℕ) (s : Fin 4) :
    hSucc (n + m + 1) (.inr s) = dHe n (m + 2) (.inr (hSucc (m + 1) (.inr s))) :=
  hSucc_inr_du n (m + 1) s

private theorem hTwo_inl_inr_du (n m : ℕ) (s : Fin 4) :
    hSucc (n + m + 1) (.inl (hSucc (n + m) (.inr s))) =
      dHe n (m + 2) (.inr (hSucc (m + 1) (.inl (hSucc m (.inr s))))) :=
  (congrArg (hSucc _ ∘ Sum.inl) (hSucc_inr_du n m s)).trans (hSucc_inl_inr_du n (m + 1) _)

private theorem hTwo_inl_inl_inl_du (n m : ℕ) (x : Fin (4 * n)) :
    hSucc (n + m + 1) (.inl (hSucc (n + m) (.inl (dHe n m (.inl x))))) = dHe n (m + 2) (.inl x) :=
  (congrArg (hSucc _ ∘ Sum.inl) (hSucc_inl_inl_du n m x)).trans (hSucc_inl_inl_du n (m + 1) x)

private theorem hTwo_inl_inl_inr_du (n m : ℕ) (x : Fin (4 * m)) :
    hSucc (n + m + 1) (.inl (hSucc (n + m) (.inl (dHe n m (.inr x))))) =
      dHe n (m + 2) (.inr (hSucc (m + 1) (.inl (hSucc m (.inl x))))) :=
  (congrArg (hSucc _ ∘ Sum.inl) (hSucc_inl_inr_du n m x)).trans (hSucc_inl_inr_du n (m + 1) _)

private def IsSuccStep {D : PDCode n} (E : PDCode m) (E' : PDCode (m + 1))
    (U : PDCode (n + m + 1)) (b : Bool) : Prop :=
  (∀ i s, E'.crossing i.castSucc s = hSucc m (.inl (E.crossing i s))) ∧
  (∀ s, E'.crossing (Fin.last m) s = hSucc m (.inr s)) ∧
  (∀ i, E'.overPair i.castSucc = E.overPair i) ∧ E'.overPair (Fin.last m) = b ∧
  E'.crossinglessComponentCount = E.crossinglessComponentCount ∧
  (∀ i s, U.crossing i.castSucc s = hSucc _ (.inl ((D.disjointUnion E).crossing i s))) ∧
  (∀ s, U.crossing (Fin.last (n + m)) s = hSucc _ (.inr s)) ∧
  (∀ i, U.overPair i.castSucc = (D.disjointUnion E).overPair i) ∧
  U.overPair (Fin.last _) = b ∧
  U.crossinglessComponentCount = (D.disjointUnion E).crossinglessComponentCount

private theorem eq_du_succ {D : PDCode n} (E : PDCode m) {E' : PDCode (m + 1)}
    {U : PDCode (n + m + 1)} (b : Bool) (hS : IsSuccStep (D := D) E E' U b)
    (h1 : ∀ y, U.edgePair.val (hSucc _ (.inl (dHe n m (.inl y)))) =
      dHe n (m + 1) (.inl (D.edgePair.val y)))
    (h2 : ∀ y, U.edgePair.val (hSucc _ (.inl (dHe n m (.inr y)))) =
      dHe n (m + 1) (.inr (E'.edgePair.val (hSucc m (.inl y)))))
    (h3 : ∀ s, U.edgePair.val (hSucc _ (.inr s)) =
      dHe n (m + 1) (.inr (E'.edgePair.val (hSucc m (.inr s))))) : D.disjointUnion E' = U := by
  obtain ⟨hEc, hEl, hEoc, hEol, hc, hUc, hUl, hUoc, hUol, huc⟩ := hS
  refine pdCode_ext (fun i s ↦ ?_) (fun x ↦ ?_) (by simp [hc, huc]) (fun i ↦ ?_)
  · induction i using Fin.addCases with
    | left i => exact (crossing_disjointUnion_castAdd D E' i s).trans <|
        ((hUc (Fin.castAdd m i) s).trans <| (congrArg (hSucc (n + m) ∘ Sum.inl)
          (crossing_disjointUnion_castAdd D E i s)).trans (hSucc_inl_inl_du n m _)).symm
    | right j => induction j using Fin.lastCases with
      | last => exact (crossing_disjointUnion_natAdd D E' _ s).trans <|
          (congrArg (fun z ↦ dHe n _ (.inr z)) (hEl s)).trans <|
            ((hUl s).trans (hSucc_inr_du n m s)).symm
      | cast i => exact (crossing_disjointUnion_natAdd D E' _ s).trans <|
          (congrArg (fun z ↦ dHe n _ (.inr z)) (hEc i s)).trans <|
            ((hUc (Fin.natAdd n i) s).trans <| (congrArg (hSucc (n + m) ∘ Sum.inl)
              (crossing_disjointUnion_natAdd D E i s)).trans (hSucc_inl_inr_du n m _)).symm
  · obtain ⟨y | z, rfl⟩ := (dHe n (m + 1)).surjective x
    · exact (du_edge_inl D E' y).trans (h1 y ▸ congrArg U.edgePair.val (hSucc_inl_inl_du n m y))
    · obtain ⟨y | s, rfl⟩ := (hSucc m).surjective z
      · exact (du_edge_inr D E' _).trans
          (h2 y ▸ congrArg U.edgePair.val (hSucc_inl_inr_du n m y))
      · exact (du_edge_inr D E' _).trans (h3 s ▸ congrArg U.edgePair.val (hSucc_inr_du n m s))
  · induction i using Fin.addCases with
    | left i => exact (disjointUnion_overPair_castAdd D E' i).trans <|
        ((hUoc (Fin.castAdd m i)).trans (disjointUnion_overPair_castAdd D E i)).symm
    | right j => induction j using Fin.lastCases with
      | last => exact (disjointUnion_overPair_natAdd D E' _).trans (hEol.trans hUol.symm)
      | cast i => exact (disjointUnion_overPair_natAdd D E' _).trans <|
          (hEoc i).trans ((hUoc (Fin.natAdd n i)).trans
            (disjointUnion_overPair_natAdd D E i)).symm

private theorem disjointUnion_adjoinKink_right (D : PDCode n) (E : PDCode m) (b : Bool) :
    D.disjointUnion (E.adjoinKink b) = (D.disjointUnion E).adjoinKink b :=
  eq_du_succ E b (by simp [IsSuccStep])
    (fun y ↦ by rw [adjoinKink_edgePair_inl, du_edge_inl, hSucc_inl_inl_du])
    (fun y ↦ by rw [adjoinKink_edgePair_inl, adjoinKink_edgePair_inl]; simp [
      disjointUnion_edgePair_val, Equiv.permCongr_apply, hSucc_inl_inr_du])
    (fun s ↦ by rw [adjoinKink_edgePair_inr, adjoinKink_edgePair_inr, hSucc_inr_du])

private def IsTwoSuccStep {D : PDCode n} (E : PDCode m) (E' : PDCode (m + 2))
    (U : PDCode (n + m + 2)) (b₁ : Bool) : Prop :=
  (∀ i s,
    E'.crossing i.castSucc.castSucc s = hSucc _ (.inl (hSucc m (.inl (E.crossing i s))))) ∧
  (∀ s, E'.crossing (Fin.last m).castSucc s = hSucc _ (.inl (hSucc m (.inr s)))) ∧
  (∀ s, E'.crossing (Fin.last (m + 1)) s = hSucc _ (.inr s)) ∧
  (∀ i, E'.overPair i.castSucc.castSucc = E.overPair i) ∧
  E'.overPair (Fin.last m).castSucc = b₁ ∧ E'.overPair (Fin.last (m + 1)) = !b₁ ∧
  E'.crossinglessComponentCount = E.crossinglessComponentCount ∧
  (∀ i s, U.crossing i.castSucc.castSucc s =
    hSucc _ (.inl (hSucc _ (.inl ((D.disjointUnion E).crossing i s))))) ∧
  (∀ s, U.crossing (Fin.last (n + m)).castSucc s = hSucc _ (.inl (hSucc _ (.inr s)))) ∧
  (∀ s, U.crossing (Fin.last (n + m + 1)) s = hSucc _ (.inr s)) ∧
  (∀ i, U.overPair i.castSucc.castSucc = (D.disjointUnion E).overPair i) ∧
  U.overPair (Fin.last (n + m)).castSucc = b₁ ∧ U.overPair (Fin.last (n + m + 1)) = !b₁ ∧
  U.crossinglessComponentCount = (D.disjointUnion E).crossinglessComponentCount

private theorem eq_du_twoSucc {D : PDCode n} (E : PDCode m) {E' : PDCode (m + 2)}
    {U : PDCode (n + m + 2)} (b₁ : Bool) (hS : IsTwoSuccStep (D := D) E E' U b₁)
    (h1 : ∀ y, U.edgePair.val (hSucc _ (.inl (hSucc _ (.inl (dHe n m (.inl y)))))) =
      dHe n (m + 2) (.inl (D.edgePair.val y)))
    (h2 : ∀ y, U.edgePair.val (hSucc _ (.inl (hSucc _ (.inl (dHe n m (.inr y)))))) =
      dHe n (m + 2) (.inr (E'.edgePair.val (hSucc _ (.inl (hSucc m (.inl y)))))))
    (h3 : ∀ s, U.edgePair.val (hSucc _ (.inl (hSucc _ (.inr s)))) =
      dHe n (m + 2) (.inr (E'.edgePair.val (hSucc _ (.inl (hSucc m (.inr s)))))))
    (h4 : ∀ s, U.edgePair.val (hSucc _ (.inr s)) =
      dHe n (m + 2) (.inr (E'.edgePair.val (hSucc _ (.inr s))))) : D.disjointUnion E' = U := by
  obtain ⟨hEcc, hEcl, hEl, hEocc, hEocl, hEol, hc,
    hUcc, hUcl, hUl, hUocc, hUocl, hUol, huc⟩ := hS
  have hstep := disjointUnion_adjoinKink_right D E b₁
  refine eq_du_succ (m := m + 1) (E.adjoinKink b₁) (!b₁)
    ⟨fun j s ↦ ?_, hEl, fun j ↦ ?_, hEol, by simp [hc],
      fun j s ↦ ?_, hUl, fun j ↦ ?_, hUol, by rw [hstep]; simp [huc]⟩
    (fun y ↦ by rw [← hSucc_inl_inl_du]; exact h1 y) (fun z ↦ ?_) h4
  · induction j using Fin.lastCases with
    | last => rw [hEcl s, adjoinKink_crossing_last]
    | cast i => rw [hEcc i s, adjoinKink_crossing_castSucc]
  · induction j using Fin.lastCases with
    | last => simpa using hEocl
    | cast i => simpa using hEocc i
  · rw [hstep]; induction j using Fin.lastCases with
    | last => exact (hUcl s).trans <| (congrArg (hSucc (n + m + 1) ∘ Sum.inl)
        (adjoinKink_crossing_last (D.disjointUnion E) b₁ s)).symm
    | cast i => exact (hUcc i s).trans <| (congrArg (hSucc (n + m + 1) ∘ Sum.inl)
        (adjoinKink_crossing_castSucc (D.disjointUnion E) b₁ i s)).symm
  · rw [hstep]; induction j using Fin.lastCases with
    | last => simpa using hUocl
    | cast i => simpa using hUocc i
  · obtain ⟨y | s, rfl⟩ := (hSucc m).surjective z
    · rw [← hSucc_inl_inr_du]; exact h2 y
    · rw [← hSucc_inr_du]; exact h3 s

private theorem disjointUnion_relabel_right (D : PDCode n) (E : PDCode m)
    (half : Fin (4 * m) ≃ Fin (4 * r)) (cross : Fin m ≃ Fin r) :
    D.disjointUnion (E.relabel half cross) = (D.disjointUnion E).relabel
      ((dHe n m).symm.trans ((Equiv.refl _).sumCongr half |>.trans (dHe n r)))
      (finSumFinEquiv.symm.trans ((Equiv.refl _).sumCongr cross |>.trans finSumFinEquiv)) := by
  let C : Fin (n + m) ≃ Fin (n + r) :=
    finSumFinEquiv.symm.trans ((Equiv.refl (Fin n)).sumCongr cross |>.trans finSumFinEquiv)
  have hCc (i : Fin n) : C.symm (Fin.castAdd r i) = Fin.castAdd m i := C.injective (by simp [C])
  have hCn (i : Fin r) : C.symm (Fin.natAdd n i) = Fin.natAdd n (cross.symm i) :=
    C.injective (by simp [C])
  refine pdCode_ext (fun i s ↦ ?_) (fun x ↦ ?_) (by simp) (fun i ↦ ?_)
  · rw [crossing_relabel]; induction i using Fin.addCases with
    | left i => rw [hCc]; simp
    | right i => rw [hCn]; simp
  · obtain ⟨y | y, rfl⟩ := (dHe n r).surjective x <;>
      simp [disjointUnion_edgePair_val, Equiv.permCongr_apply]
  · rw [relabel_overPair]; induction i using Fin.addCases with
    | left i => rw [hCc]; simp
    | right i => rw [hCn]; simp

private theorem disjointUnion_rotateCrossing_right (D : PDCode n) (E : PDCode m) (i : Fin m) :
    D.disjointUnion (E.rotateCrossing i) = (D.disjointUnion E).rotateCrossing (Fin.natAdd n i) := by
  refine pdCode_ext (fun j s ↦ ?_) (fun _ ↦ by simp) (by simp) (fun j ↦ ?_)
  · rw [crossing_apply, crossing_apply]; induction j using Fin.addCases with
    | left j => rw [rotateCrossing_crossing_of_ne _ _ (castAdd_ne_natAdd j i), ← crossing_apply,
        ← crossing_apply, crossing_disjointUnion_castAdd, crossing_disjointUnion_castAdd]
    | right j =>
        by_cases hji : j = i
        · subst hji; rw [rotateCrossing_crossing_self, ← crossing_apply, ← crossing_apply,
            crossing_disjointUnion_natAdd, crossing_disjointUnion_natAdd, crossing_apply,
            rotateCrossing_crossing_self, ← crossing_apply]
        · rw [rotateCrossing_crossing_of_ne _ _ (fun h ↦ hji (Fin.natAdd_injective m n h)),
            ← crossing_apply, ← crossing_apply, crossing_disjointUnion_natAdd,
            crossing_disjointUnion_natAdd, crossing_apply, rotateCrossing_crossing_of_ne _ _ hji,
            ← crossing_apply]
  · induction j using Fin.addCases with
    | left j => simp [castAdd_ne_natAdd j i]
    | right j =>
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, show Fin.natAdd n j ≠ Fin.natAdd n i from
            fun h ↦ hji (Fin.natAdd_injective m n h)]

private theorem disjointUnion_adjoinCircle_right (D : PDCode n) (E : PDCode m) :
    D.disjointUnion E.adjoinCircle = (D.disjointUnion E).adjoinCircle :=
  PDCode.ext (by simp) (Subtype.ext (by simp)) (by simp [Nat.add_assoc])
    (funext fun i ↦ by induction i using Fin.addCases <;> simp)

private theorem disjointUnion_reidemeisterOne_right (D : PDCode n) (E : PDCode m)
    (p : Fin (4 * m)) (b : Bool) : D.disjointUnion (E.reidemeisterOne p b) =
      (D.disjointUnion E).reidemeisterOne (dHe n m (.inr p)) b := by
  let p1 := dHe n m (.inr p); have hp1 := du_edge_inr D E p
  refine eq_du_succ E b (by simp [IsSuccStep]) (fun y ↦ ?_) (fun y ↦ ?_) (fun s ↦ ?_)
  · rw [reidemeisterOne_edgePair_inl_of_ne _ p1 b (by simp [p1]) (by rw [hp1]; simp)]
    simp [disjointUnion_edgePair_val, Equiv.permCongr_apply, hSucc_inl_inl_du]
  · by_cases hyp : y = p
    · subst hyp; simp [hSucc_inr_du]
    · by_cases hye : y = E.edgePair.val p
      · subst hye; rw [← hp1, reidemeisterOne_edgePair_inl_edgePair,
          reidemeisterOne_edgePair_inl_edgePair, hSucc_inr_du]
      · rw [reidemeisterOne_edgePair_inl_of_ne _ p1 b (by simp [p1, hyp])
            (by rw [hp1]; simp [hye]),
          reidemeisterOne_edgePair_inl_of_ne _ p b hyp hye]
        simp [disjointUnion_edgePair_val, Equiv.permCongr_apply, hSucc_inl_inr_du]
  · fin_cases s
    · simp [hSucc_inl_inr_du]
    · simpa only [Fin.mk_one, reidemeisterOne_edgePair_inr_one, hp1] using hSucc_inl_inr_du n m _
    · simpa only [show (⟨2, _⟩ : Fin 4) = 2 from rfl, reidemeisterOne_edgePair_inr_two] using
        hSucc_inr_du n m 3
    · simpa only [show (⟨3, _⟩ : Fin 4) = 3 from rfl, reidemeisterOne_edgePair_inr_three] using
        hSucc_inr_du n m 2

private theorem disjointUnion_insertClasp_right (D : PDCode n) (E : PDCode m) (p q : Fin (4 * m))
    (b : Bool) (hqp : q ≠ p) (hqe : q ≠ E.edgePair.val p) :
    D.disjointUnion (E.insertClasp p q b hqp hqe) =
      (D.disjointUnion E).insertClasp (dHe n m (.inr p)) (dHe n m (.inr q)) b (by simp [hqp])
        (by simp [disjointUnion_edgePair_val, Equiv.permCongr_apply, hqe]) := by
  have hp1 := du_edge_inr D E p; have hq1 := du_edge_inr D E q
  have hqp1 : dHe n m (.inr q) ≠ dHe n m (.inr p) := by simp [hqp]
  have hqe1 : dHe n m (.inr q) ≠ (D.disjointUnion E).edgePair.val (dHe n m (.inr p)) := by
    rw [hp1]; simp [hqe]
  refine eq_du_twoSucc E b (by simp [IsTwoSuccStep]) (fun y ↦ ?_) (fun y ↦ ?_)
    (fun s ↦ by fin_cases s <;> simp [hTwo_inl_inl_inr_du, hTwo_inr_du])
    (fun s ↦ by fin_cases s <;> simp [disjointUnion_edgePair_val, Equiv.permCongr_apply,
      hTwo_inl_inr_du, hTwo_inl_inl_inr_du])
  · rw [insertClasp_edgePair_inl_inl_of_ne (D.disjointUnion E) _ _ b hqp1 hqe1
      (by simp) (by rw [hp1]; simp) (by simp) (by rw [hq1]; simp)]
    simp [disjointUnion_edgePair_val, Equiv.permCongr_apply, hTwo_inl_inl_inl_du]
  · by_cases hyp : y = p
    · subst hyp; simp [hTwo_inl_inr_du]
    · by_cases hye : y = E.edgePair.val p
      · subst hye; simpa only [hp1, insertClasp_edgePair_inl_inl_apply_self, hTwo_inr_du] using
          insertClasp_edgePair_inl_inl_apply_self (D.disjointUnion E) _ _ b hqp1 hqe1
      · by_cases hyq : y = q
        · subst hyq; simp [hTwo_inl_inr_du]
        · by_cases hye' : y = E.edgePair.val q
          · subst hye'; simpa only [hq1, insertClasp_edgePair_inl_inl_apply_right, hTwo_inr_du]
              using insertClasp_edgePair_inl_inl_apply_right (D.disjointUnion E) _ _ b hqp1 hqe1
          · rw [insertClasp_edgePair_inl_inl_of_ne (D.disjointUnion E) _ _ b hqp1 hqe1
              (by simp [hyp]) (by rw [hp1]; simp [hye]) (by simp [hyq]) (by rw [hq1]; simp [hye']),
              insertClasp_edgePair_inl_inl_of_ne E p q b hqp hqe hyp hye hyq hye']
            simp [disjointUnion_edgePair_val, Equiv.permCongr_apply, hTwo_inl_inl_inr_du]

private theorem disjointUnion_insertCircleClasp_right (D : PDCode n) (E : PDCode m)
    (p : Fin (4 * m)) (b : Bool) : D.disjointUnion (E.insertCircleClasp p b) =
      (D.disjointUnion E).insertCircleClasp (dHe n m (.inr p)) b := by
  let p1 := dHe n m (.inr p); have hp1 := du_edge_inr D E p
  refine eq_du_twoSucc E b (by simp [IsTwoSuccStep]) (fun y ↦ ?_) (fun y ↦ ?_)
    (fun s ↦ by fin_cases s <;> simp [hTwo_inl_inl_inr_du, hTwo_inr_du])
    (fun s ↦ by fin_cases s <;> simp [disjointUnion_edgePair_val, Equiv.permCongr_apply,
      hTwo_inl_inr_du, hTwo_inl_inl_inr_du])
  · rw [insertCircleClasp_edgePair_old (D.disjointUnion E) p1 b (by simp [p1]) (by rw [hp1]; simp)]
    simp [disjointUnion_edgePair_val, Equiv.permCongr_apply, hTwo_inl_inl_inl_du]
  · by_cases hyp : y = p
    · subst hyp; simp [hTwo_inl_inr_du]
    · by_cases hye : y = E.edgePair.val p
      · subst hye; rw [← hp1, insertCircleClasp_edgePair_old_partner,
          insertCircleClasp_edgePair_old_partner, hTwo_inr_du]
      · rw [insertCircleClasp_edgePair_old (D.disjointUnion E) p1 b (by simp [p1, hyp])
          (by rw [hp1]; simp [hye]), insertCircleClasp_edgePair_old E p b hyp hye]
        simp [disjointUnion_edgePair_val, Equiv.permCongr_apply, hTwo_inl_inl_inr_du]

private def natAddEmb (n m : ℕ) : Fin m ↪ Fin (n + m) :=
  ⟨Fin.natAdd n, Fin.natAdd_injective m n⟩

private theorem reidemeisterThreePerm_disjointUnion_right (D : PDCode n) (E : PDCode m)
    (c : Fin 3 ↪ Fin m) : (D.disjointUnion E).reidemeisterThreePerm (c.trans (natAddEmb n m)) =
      (dHe n m).permCongr (Equiv.Perm.sumCongr 1 (E.reidemeisterThreePerm c)) := by
  let c1 : Fin 3 ↪ Fin (n + m) := c.trans (natAddEmb n m)
  refine Equiv.ext fun x ↦ ?_; obtain ⟨y | y, rfl⟩ := (dHe n m).surjective x
  · obtain ⟨⟨i, s⟩, hy⟩ := (crossingSlotEquiv n).surjective (D.halfEdge.symm y)
    have hy' : D.crossing i s = y := by rw [crossing_apply, hy, Equiv.apply_symm_apply]
    rw [← hy', ← crossing_disjointUnion_castAdd, reidemeisterThreePerm_crossing_of_notMem _ _
      (by rintro ⟨j, hj⟩; exact castAdd_ne_natAdd i (c j) hj.symm),
      crossing_disjointUnion_castAdd]
    simp [Equiv.permCongr_apply]
  · obtain ⟨⟨i, s⟩, hy⟩ := (crossingSlotEquiv m).surjective (E.halfEdge.symm y)
    have hy' : E.crossing i s = y := by rw [crossing_apply, hy, Equiv.apply_symm_apply]
    rw [← hy', ← crossing_disjointUnion_natAdd D E]; by_cases hi : i ∈ Set.range c
    · obtain ⟨j, rfl⟩ := hi; have hc1 : Fin.natAdd n (c j) = c1 j := rfl
      rw [hc1, reidemeisterThreePerm_apply_crossing, ← hc1, crossing_disjointUnion_natAdd,
        Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.Perm.sumCongr_apply, Sum.map_inr,
        reidemeisterThreePerm_apply_crossing]; exact crossing_disjointUnion_natAdd D E _ _
    · rw [reidemeisterThreePerm_crossing_of_notMem _ _
        (by rintro ⟨j, hj⟩; exact hi ⟨j, Fin.natAdd_injective m n hj⟩),
        crossing_disjointUnion_natAdd, Equiv.permCongr_apply, Equiv.symm_apply_apply,
        Equiv.Perm.sumCongr_apply, Sum.map_inr, reidemeisterThreePerm_crossing_of_notMem _ _ hi]

private theorem hasReidemeisterThreeTriangle_disjointUnion_right (D : PDCode n) (E : PDCode m)
    {c : Fin 3 ↪ Fin m} (hc : E.HasReidemeisterThreeTriangle c) :
    (D.disjointUnion E).HasReidemeisterThreeTriangle (c.trans (natAddEmb n m)) := by
  rw [hasReidemeisterThreeTriangle_iff] at hc ⊢; obtain ⟨h1, h2, h3, ho⟩ := hc
  have hcross (j : Fin 3) (s : Fin 4) :
      (D.disjointUnion E).crossing ((c.trans (natAddEmb n m)) j) s =
        dHe n m (.inr (E.crossing (c j) s)) := crossing_disjointUnion_natAdd D E (c j) s
  refine ⟨?_, ?_, ?_, by simpa only [Function.Embedding.trans_apply, natAddEmb,
    Function.Embedding.coeFn_mk, disjointUnion_overPair_natAdd] using ho⟩ <;>
    rw [hcross, hcross, disjointUnion_edgePair_val, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      Equiv.Perm.sumCongr_apply, Sum.map_inr]
  · rw [h1]
  · rw [h2]
  · rw [h3]

private theorem disjointUnion_reidemeisterThree_right (D : PDCode n) (E : PDCode m)
    (c : Fin 3 ↪ Fin m) : D.disjointUnion (E.reidemeisterThree c) =
      (D.disjointUnion E).reidemeisterThree (c.trans (natAddEmb n m)) := by
  let c1 : Fin 3 ↪ Fin (n + m) := c.trans (natAddEmb n m)
  refine PDCode.ext (by simp) (Subtype.ext (Equiv.ext fun x ↦ ?_)) (by simp) (funext fun i ↦ ?_)
  · obtain ⟨z, rfl⟩ := ((D.disjointUnion E).reidemeisterThreePerm c1).surjective x
    rw [reidemeisterThree_edgePair_transport]; obtain ⟨y | y, rfl⟩ := (dHe n m).surjective z
    · rw [reidemeisterThreePerm_disjointUnion_right]
      simp [disjointUnion_edgePair_val, Equiv.permCongr_apply]
    · obtain ⟨w, rfl⟩ := (E.reidemeisterThreePerm c).surjective y
      rw [reidemeisterThreePerm_disjointUnion_right]
      simp [disjointUnion_edgePair_val, Equiv.permCongr_apply, reidemeisterThree_edgePair_transport]
  · induction i using Fin.addCases with
    | left i =>
        have h0 : Fin.castAdd m i ≠ c1 0 := castAdd_ne_natAdd i (c 0)
        have h2 : Fin.castAdd m i ≠ c1 2 := castAdd_ne_natAdd i (c 2)
        rw [disjointUnion_overPair_castAdd, reidemeisterThree_overPair,
          Equiv.swap_apply_of_ne_of_ne h0 h2, disjointUnion_overPair_castAdd]
    | right i =>
        have hswap : Equiv.swap (c1 0) (c1 2) (Fin.natAdd n i) =
            Fin.natAdd n (Equiv.swap (c 0) (c 2) i) :=
          ((Fin.natAdd_injective m n).map_swap (c 0) (c 2) i).symm
        rw [disjointUnion_overPair_natAdd, reidemeisterThree_overPair, reidemeisterThree_overPair,
          hswap, disjointUnion_overPair_natAdd]

private theorem face_or_not_mem_orbit_disjointUnion_inr (D : PDCode n) (E : PDCode m)
    {p q : Fin (4 * m)} (hpq : E.face (E.edgePair.val p) = E.face q ∨
      q ∉ MulAction.orbit E.toPermutationTriple.monodromyGroup p) :
    (D.disjointUnion E).face ((D.disjointUnion E).edgePair.val (dHe n m (.inr p))) =
      (D.disjointUnion E).face (dHe n m (.inr q)) ∨
      dHe n m (.inr q) ∉ MulAction.orbit (D.disjointUnion E).toPermutationTriple.monodromyGroup
        (dHe n m (.inr p)) := by
  rcases hpq with hface | hcomp
  · left; rw [disjointUnion_edgePair_val, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      Equiv.Perm.sumCongr_apply, Sum.map_inr, face_eq_face_iff, facePerm_disjointUnion,
      Equiv.Perm.sameCycle_permCongr, Equiv.Perm.sameCycle_sumCongr_inr]
    exact E.face_eq_face_iff.mp hface
  · right; intro hmem
    have hinj := congrArg (disjointUnionMonodromyOrbitEquiv D E) (Quotient.sound hmem)
    rw [disjointUnionMonodromyOrbitEquiv_inr, disjointUnionMonodromyOrbitEquiv_inr] at hinj
    exact hcomp (Quotient.exact (Sum.inr.inj hinj))

private theorem IsRegularMove.regularEquiv_disjointUnion_right (D : PDCode n)
    {x y : Σ m, PDCode m} (h : IsRegularMove x y) :
    RegularEquiv (D.disjointUnion x.2) (D.disjointUnion y.2) :=
  h.elim (motive := fun x y ↦ RegularEquiv (D.disjointUnion x.2) (D.disjointUnion y.2))
    (fun E half cross ↦ by rw [disjointUnion_relabel_right]; exact regularEquiv_relabel _ _ _)
    (fun E i ↦ by rw [disjointUnion_rotateCrossing_right]; exact regularEquiv_rotateCrossing _ _)
    (fun E p q b hqp hqe hpq ↦ by
      rw [disjointUnion_insertClasp_right]
      exact regularEquiv_insertClasp _ _ _ b _ _
        (face_or_not_mem_orbit_disjointUnion_inr D E hpq))
    (fun E p b ↦ by
      rw [disjointUnion_adjoinCircle_right, disjointUnion_insertCircleClasp_right]
      exact regularEquiv_insertCircleClasp _ _ b)
    (fun E b ↦ by
      rw [disjointUnion_adjoinCircle_right, disjointUnion_adjoinCircle_right,
        adjoinTwoCircleClasp_def, ← relabel_disjointUnion_assoc]
      exact (adjoinTwoCircleClasp_def (D.disjointUnion E) b ▸
        regularEquiv_adjoinTwoCircleClasp (D.disjointUnion E) b).trans
        (regularEquiv_relabel _ _ _))
    (fun E c hc ↦ by
      rw [disjointUnion_reidemeisterThree_right]
      exact regularEquiv_reidemeisterThree _ _
        (hasReidemeisterThreeTriangle_disjointUnion_right D E hc))

/-- Left-unit corollary for unoriented regular isotopy under `disjointUnion`. -/
theorem regularEquiv_empty_disjointUnion (D : PDCode n) :
    RegularEquiv (OrientedPDCode.empty.toPDCode.disjointUnion D) D := by
  simpa only [relabel_empty_disjointUnion] using regularEquiv_relabel
    (OrientedPDCode.empty.toPDCode.disjointUnion D) (disjointUnionZeroLeftHalfEdgeEquiv n)
    (finCongr (Nat.zero_add n))

/-- Right-unit corollary for unoriented regular isotopy under `disjointUnion`. -/
theorem regularEquiv_disjointUnion_empty (D : PDCode n) :
    RegularEquiv (D.disjointUnion OrientedPDCode.empty.toPDCode) D := by rw [disjointUnion_empty]

/-- Commutativity of unoriented `disjointUnion` up to regular isotopy. -/
theorem regularEquiv_disjointUnion_comm (D : PDCode n) (E : PDCode m) :
    RegularEquiv (D.disjointUnion E) (E.disjointUnion D) := by
  simpa only [relabel_disjointUnion_comm] using
    regularEquiv_relabel (D.disjointUnion E) (disjointUnionCommHalfEdgeEquiv n m) finAddFlip

/-- Associativity of unoriented `disjointUnion` up to regular isotopy. -/
theorem regularEquiv_disjointUnion_assoc (D : PDCode n) (E : PDCode m) (F : PDCode k) :
    RegularEquiv ((D.disjointUnion E).disjointUnion F) (D.disjointUnion (E.disjointUnion F)) := by
  simpa only [relabel_disjointUnion_assoc] using regularEquiv_relabel
    ((D.disjointUnion E).disjointUnion F) (disjointUnionAssocHalfEdgeEquiv n m k)
    (finCongr (Nat.add_assoc n m k))

/-- Left-unit corollary for unoriented Reidemeister equivalence under `disjointUnion`. -/
theorem reidemeisterEquiv_empty_disjointUnion (D : PDCode n) :
    ReidemeisterEquiv (OrientedPDCode.empty.toPDCode.disjointUnion D) D :=
  (regularEquiv_empty_disjointUnion D).reidemeisterEquiv

/-- Right-unit corollary for unoriented Reidemeister equivalence under `disjointUnion`. -/
theorem reidemeisterEquiv_disjointUnion_empty (D : PDCode n) :
    ReidemeisterEquiv (D.disjointUnion OrientedPDCode.empty.toPDCode) D :=
  (regularEquiv_disjointUnion_empty D).reidemeisterEquiv

/-- Commutativity of unoriented `disjointUnion` up to Reidemeister equivalence. -/
theorem reidemeisterEquiv_disjointUnion_comm (D : PDCode n) (E : PDCode m) :
    ReidemeisterEquiv (D.disjointUnion E) (E.disjointUnion D) :=
  (regularEquiv_disjointUnion_comm D E).reidemeisterEquiv

/-- Associativity of unoriented `disjointUnion` up to Reidemeister equivalence. -/
theorem reidemeisterEquiv_disjointUnion_assoc (D : PDCode n) (E : PDCode m) (F : PDCode k) :
    ReidemeisterEquiv ((D.disjointUnion E).disjointUnion F) (D.disjointUnion (E.disjointUnion F)) :=
  (regularEquiv_disjointUnion_assoc D E F).reidemeisterEquiv

/-- Congruence of unoriented regular isotopy on the right summand of `disjointUnion`. -/
theorem RegularEquiv.disjointUnion_right (D : PDCode n) {E₁ : PDCode m₁} {E₂ : PDCode m₂}
    (hE : RegularEquiv E₁ E₂) : RegularEquiv (D.disjointUnion E₁) (D.disjointUnion E₂) :=
  TauCeti.PDCode.RegularEquiv.induction
    (fun hm ↦ IsRegularMove.regularEquiv_disjointUnion_right D hm) (fun _ ↦ .refl _)
    (fun _ ih ↦ ih.symm) (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂) hE

/-- Congruence of unoriented regular isotopy on the left summand of `disjointUnion`. -/
theorem RegularEquiv.disjointUnion_left {D₁ : PDCode n₁} {D₂ : PDCode n₂}
    (hD : RegularEquiv D₁ D₂) (E : PDCode m) :
    RegularEquiv (D₁.disjointUnion E) (D₂.disjointUnion E) :=
  (regularEquiv_disjointUnion_comm D₁ E).trans <|
    (RegularEquiv.disjointUnion_right E hD).trans (regularEquiv_disjointUnion_comm E D₂)

/-- **Congruence of unoriented regular isotopy under `disjointUnion`.** -/
theorem RegularEquiv.disjointUnion {D₁ : PDCode n₁} {D₂ : PDCode n₂} {E₁ : PDCode m₁}
    {E₂ : PDCode m₂} (hD : RegularEquiv D₁ D₂) (hE : RegularEquiv E₁ E₂) :
    RegularEquiv (D₁.disjointUnion E₁) (D₂.disjointUnion E₂) :=
  (RegularEquiv.disjointUnion_left hD E₁).trans (RegularEquiv.disjointUnion_right D₂ hE)

private theorem IsReidemeisterMove.reidemeisterEquiv_disjointUnion_right (D : PDCode n)
    {x y : Σ m, PDCode m} (hm : IsReidemeisterMove x y) :
    ReidemeisterEquiv (D.disjointUnion x.2) (D.disjointUnion y.2) := by
  by_cases hmod : x.1 ≡ y.1 [MOD 2]
  · exact (IsRegularMove.regularEquiv_disjointUnion_right D
      ((isRegularMove_iff _ _).mpr ⟨hm, hmod⟩)).reidemeisterEquiv
  · cases hm with
    | reidemeisterOne E p b =>
        rw [disjointUnion_reidemeisterOne_right]; exact reidemeisterEquiv_reidemeisterOne _ _ b
    | adjoinKink E b =>
        rw [disjointUnion_adjoinCircle_right, disjointUnion_adjoinKink_right]
        exact reidemeisterEquiv_adjoinKink _ b
    | relabel _ _ cross =>
        obtain rfl : _ = _ := by simpa using Fintype.card_congr cross
        exact absurd .rfl hmod
    | rotateCrossing | reidemeisterThree => exact absurd .rfl hmod
    | insertClasp | insertCircleClasp | adjoinTwoCircleClasp =>
        exact absurd (Nat.add_mod_right _ 2).symm hmod

/-- Congruence of unoriented Reidemeister equivalence on the right summand of `disjointUnion`. -/
theorem ReidemeisterEquiv.disjointUnion_right (D : PDCode n) {E₁ : PDCode m₁}
    {E₂ : PDCode m₂} (hE : ReidemeisterEquiv E₁ E₂) :
    ReidemeisterEquiv (D.disjointUnion E₁) (D.disjointUnion E₂) :=
  TauCeti.PDCode.ReidemeisterEquiv.induction
    (fun hm ↦ IsReidemeisterMove.reidemeisterEquiv_disjointUnion_right D hm)
    (fun _ ↦ .refl _) (fun _ ih ↦ ih.symm) (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂) hE

/-- Congruence of unoriented Reidemeister equivalence on the left summand of `disjointUnion`. -/
theorem ReidemeisterEquiv.disjointUnion_left {D₁ : PDCode n₁} {D₂ : PDCode n₂}
    (hD : ReidemeisterEquiv D₁ D₂) (E : PDCode m) :
    ReidemeisterEquiv (D₁.disjointUnion E) (D₂.disjointUnion E) :=
  (reidemeisterEquiv_disjointUnion_comm D₁ E).trans <|
    (ReidemeisterEquiv.disjointUnion_right E hD).trans (reidemeisterEquiv_disjointUnion_comm E D₂)

/-- **Congruence of unoriented Reidemeister equivalence under `disjointUnion`.** -/
theorem ReidemeisterEquiv.disjointUnion {D₁ : PDCode n₁} {D₂ : PDCode n₂}
    {E₁ : PDCode m₁} {E₂ : PDCode m₂} (hD : ReidemeisterEquiv D₁ D₂)
    (hE : ReidemeisterEquiv E₁ E₂) :
    ReidemeisterEquiv (D₁.disjointUnion E₁) (D₂.disjointUnion E₂) :=
  (ReidemeisterEquiv.disjointUnion_left hD E₁).trans (ReidemeisterEquiv.disjointUnion_right D₂ hE)
end MonoidalAndCongruence
end KnotTheory.PDCode

namespace KnotTheory.OrientedPDCode
open TauCeti TauCeti.OrientedPDCode LaurentPolynomial TemperleyLieb
open TauCeti.PDCode (disjointUnionHalfEdgeEquiv halfEdgeSuccEquiv)
open KnotTheory.PDCode (disjointUnionZeroLeftHalfEdgeEquiv
  disjointUnionZeroLeftHalfEdgeEquiv_symm_apply disjointUnionCommHalfEdgeEquiv
  disjointUnionAssocHalfEdgeEquiv)
section OrientedAll
variable {n n₁ n₂ m m₁ m₂ k : ℕ}
private abbrev dHe (n m : ℕ) := disjointUnionHalfEdgeEquiv n m

private abbrev hSucc (n : ℕ) := halfEdgeSuccEquiv n

/-- A `0`-crossing oriented PD-code with no crossing-free circles is a left unit up to relabel. -/
theorem relabel_disjointUnion_of_crossinglessComponentCount_eq_zero_left {Z : OrientedPDCode 0}
    (hZ : Z.toPDCode.crossinglessComponentCount = 0) (D : OrientedPDCode n) :
    (Z.disjointUnion D).relabel (disjointUnionZeroLeftHalfEdgeEquiv n)
      (finCongr (Nat.zero_add n)) = D :=
  OrientedPDCode.ext
    (by simp [PDCode.relabel_disjointUnion_of_crossinglessComponentCount_eq_zero_left hZ])
    (funext fun x ↦ by rw [relabel_orientation, disjointUnionZeroLeftHalfEdgeEquiv_symm_apply,
      orientation_disjointUnion_inr])
    (by simp [Multiset.card_eq_zero.mp (Z.card_crossinglessComponents.trans hZ)])

/-- Left-unit law for oriented disjoint union with `OrientedPDCode.empty`. -/
@[simp] theorem relabel_empty_disjointUnion (D : OrientedPDCode n) :
    (empty.disjointUnion D).relabel (disjointUnionZeroLeftHalfEdgeEquiv n)
      (finCongr (Nat.zero_add n)) = D :=
  relabel_disjointUnion_of_crossinglessComponentCount_eq_zero_left
    (by simp [← empty.card_crossinglessComponents]) D

/-- A `0`-crossing oriented PD-code with no crossing-free circles is a strict right unit. -/
theorem disjointUnion_eq_self_of_crossinglessComponentCount_eq_zero_right (D : OrientedPDCode n)
    {Z : OrientedPDCode 0} (hZ : Z.toPDCode.crossinglessComponentCount = 0) :
    D.disjointUnion Z = D :=
  OrientedPDCode.ext
    (by simp [PDCode.disjointUnion_eq_self_of_crossinglessComponentCount_eq_zero_right _ hZ])
    (funext fun x ↦ by simpa only [PDCode.disjointUnionHalfEdgeEquiv_zero_right_inl] using
      orientation_disjointUnion_inl D Z x)
    (by simp [Multiset.card_eq_zero.mp (Z.card_crossinglessComponents.trans hZ)])

/-- Strict right-unit law for oriented disjoint union with `OrientedPDCode.empty`. -/
@[simp] theorem disjointUnion_empty (D : OrientedPDCode n) : D.disjointUnion empty = D :=
  disjointUnion_eq_self_of_crossinglessComponentCount_eq_zero_right D
    (by simp [← empty.card_crossinglessComponents])

/-- **Commutativity (braiding) of oriented disjoint union up to relabelling.** -/
@[simp] theorem relabel_disjointUnion_comm (D : OrientedPDCode n) (E : OrientedPDCode m) :
    (D.disjointUnion E).relabel (disjointUnionCommHalfEdgeEquiv n m) finAddFlip =
      E.disjointUnion D :=
  OrientedPDCode.ext (by simp)
    (funext fun x ↦ by obtain ⟨y | y, rfl⟩ := (dHe m n).surjective x <;> simp)
    (by simp [add_comm])

/-- **Associativity of oriented disjoint union up to relabelling.** -/
@[simp] theorem relabel_disjointUnion_assoc (D : OrientedPDCode n) (E : OrientedPDCode m)
    (F : OrientedPDCode k) : ((D.disjointUnion E).disjointUnion F).relabel
      (disjointUnionAssocHalfEdgeEquiv n m k) (finCongr (Nat.add_assoc n m k)) =
        D.disjointUnion (E.disjointUnion F) := by
  refine OrientedPDCode.ext (by simp) (funext fun x ↦ ?_) (by simp [add_assoc])
  obtain ⟨y | z, rfl⟩ := (dHe n (m + k)).surjective x
  · simp
  · obtain ⟨y | y, rfl⟩ := (dHe m k).surjective z <;> simp

private theorem orient_eq_succ {D : OrientedPDCode n} {E' : OrientedPDCode (m + 1)}
    {U : OrientedPDCode (n + m + 1)}
    (h1 : ∀ y, U.orientation (hSucc (n + m) (.inl (dHe n m (.inl y)))) = D.orientation y)
    (h2 : ∀ y, U.orientation (hSucc (n + m) (.inl (dHe n m (.inr y)))) =
      E'.orientation (hSucc m (.inl y)))
    (h3 : ∀ s, U.orientation (hSucc (n + m) (.inr s)) = E'.orientation (hSucc m (.inr s))) :
    (D.disjointUnion E').orientation = U.orientation := by
  funext x; obtain ⟨y | z, rfl⟩ := (dHe n (m + 1)).surjective x
  · rw [orientation_disjointUnion_inl, ← PDCode.hSucc_inl_inl_du, h1]
  · obtain ⟨y | s, rfl⟩ := (hSucc m).surjective z
    · rw [orientation_disjointUnion_inr, ← PDCode.hSucc_inl_inr_du, h2]
    · rw [orientation_disjointUnion_inr, ← PDCode.hSucc_inr_du, h3]

private theorem orient_eq_twoSucc {D : OrientedPDCode n} {E' : OrientedPDCode (m + 2)}
    {U : OrientedPDCode (n + m + 2)}
    (h1 : ∀ y,
      U.orientation (hSucc _ (.inl (hSucc _ (.inl (dHe n m (.inl y)))))) = D.orientation y)
    (h2 : ∀ y, U.orientation (hSucc _ (.inl (hSucc _ (.inl (dHe n m (.inr y)))))) =
      E'.orientation (hSucc _ (.inl (hSucc m (.inl y)))))
    (h3 : ∀ s, U.orientation (hSucc _ (.inl (hSucc _ (.inr s)))) =
      E'.orientation (hSucc _ (.inl (hSucc m (.inr s)))))
    (h4 : ∀ s, U.orientation (hSucc _ (.inr s)) = E'.orientation (hSucc _ (.inr s))) :
    (D.disjointUnion E').orientation = U.orientation := by
  funext x; obtain ⟨y | z, rfl⟩ := (dHe n (m + 2)).surjective x
  · rw [orientation_disjointUnion_inl, ← PDCode.hTwo_inl_inl_inl_du, h1]
  · obtain ⟨w | s, rfl⟩ := (hSucc (m + 1)).surjective z
    · obtain ⟨y | s, rfl⟩ := (hSucc m).surjective w
      · rw [orientation_disjointUnion_inr, ← PDCode.hTwo_inl_inl_inr_du, h2]
      · rw [orientation_disjointUnion_inr, ← PDCode.hTwo_inl_inr_du, h3]
    · rw [orientation_disjointUnion_inr, ← PDCode.hTwo_inr_du, h4]

private theorem disjointUnion_adjoinCircle_right (D : OrientedPDCode n) (E : OrientedPDCode m)
    (o : Bool) : D.disjointUnion (E.adjoinCircle o) = (D.disjointUnion E).adjoinCircle o :=
  OrientedPDCode.ext (by simp [PDCode.disjointUnion_adjoinCircle_right])
    (funext fun x ↦ by obtain ⟨y | y, rfl⟩ := (dHe n m).surjective x <;> simp) (by simp)

private theorem IsRegularMove.regularEquiv_disjointUnion_right (D : OrientedPDCode n)
    {x y : Σ m, OrientedPDCode m} (h : IsRegularMove x y) :
    RegularEquiv (D.disjointUnion x.2) (D.disjointUnion y.2) :=
  h.elim (motive := fun x y ↦ RegularEquiv (D.disjointUnion x.2) (D.disjointUnion y.2))
    (fun E half cross ↦ by
      have hEq : D.disjointUnion (E.relabel half cross) = (D.disjointUnion E).relabel
          ((dHe n _).symm.trans ((Equiv.refl _).sumCongr half |>.trans (dHe n _)))
          (finSumFinEquiv.symm.trans ((Equiv.refl _).sumCongr cross |>.trans finSumFinEquiv)) :=
        OrientedPDCode.ext (by simp [PDCode.disjointUnion_relabel_right])
          (funext fun x ↦ by obtain ⟨y | y, rfl⟩ := (dHe n _).surjective x <;> simp) (by simp)
      rw [hEq]; exact regularEquiv_relabel _ _ _)
    (fun E i ↦ by
      have hEq : D.disjointUnion (E.rotateCrossing i) =
          (D.disjointUnion E).rotateCrossing (Fin.natAdd n i) :=
        OrientedPDCode.ext (by simp [PDCode.disjointUnion_rotateCrossing_right])
          (funext fun x ↦ by obtain ⟨y | y, rfl⟩ := (dHe n _).surjective x <;> simp) (by simp)
      rw [hEq]; exact regularEquiv_rotateCrossing _ _)
    (fun E p q b hqp hqe hpq ↦ by
      have hpq' : (D.disjointUnion E).face ((D.disjointUnion E).edgePair.val (dHe n _ (.inr p))) =
        (D.disjointUnion E).face (dHe n _ (.inr q)) ∨
        dHe n _ (.inr q) ∉ MulAction.orbit (D.disjointUnion E).toPermutationTriple.monodromyGroup
          (dHe n _ (.inr p)) := by
        rcases PDCode.face_or_not_mem_orbit_disjointUnion_inr D.toPDCode E.toPDCode hpq with h | h
        · left; simpa only [PDCode.face_eq_face_iff, toPDCode_disjointUnion] using h
        · right; rwa [toPDCode_disjointUnion]
      have hEq : D.disjointUnion (E.insertClasp p q b hqp hqe) =
          (D.disjointUnion E).insertClasp (dHe n _ (.inr p)) (dHe n _ (.inr q)) b (by simp [hqp])
            (by simp [toPDCode_disjointUnion, PDCode.disjointUnion_edgePair_val,
              Equiv.permCongr_apply, hqe]) :=
        OrientedPDCode.ext (by simp [PDCode.disjointUnion_insertClasp_right])
          (orient_eq_twoSucc (fun _ ↦ by simp) (fun _ ↦ by simp)
            (fun _ ↦ by simp) (fun _ ↦ by simp)) (by simp)
      rw [hEq]; exact regularEquiv_insertClasp _ _ _ b _ _ hpq')
    (fun E p o b ↦ by
      have hEq : D.disjointUnion (E.insertCircleClasp p o b) =
          (D.disjointUnion E).insertCircleClasp (dHe n _ (.inr p)) o b :=
        OrientedPDCode.ext (by simp [PDCode.disjointUnion_insertCircleClasp_right])
          (orient_eq_twoSucc (fun _ ↦ by simp) (fun _ ↦ by simp)
            (fun _ ↦ by simp) (fun _ ↦ by simp)) (by simp)
      rw [disjointUnion_adjoinCircle_right, hEq]; exact regularEquiv_insertCircleClasp _ _ o b)
    (fun E o₁ o₂ b ↦ by
      rw [disjointUnion_adjoinCircle_right, disjointUnion_adjoinCircle_right,
        adjoinTwoCircleClasp_def, ← relabel_disjointUnion_assoc]
      exact (adjoinTwoCircleClasp_def (D.disjointUnion E) o₁ o₂ b ▸
        regularEquiv_adjoinTwoCircleClasp (D.disjointUnion E) o₁ o₂ b).trans
        (regularEquiv_relabel _ _ _))
    (fun E c hc ↦ by
      let c1 : Fin 3 ↪ Fin (n + _) := c.trans (PDCode.natAddEmb n _)
      have hc' : (D.disjointUnion E).HasReidemeisterThreeTriangle c1 := by
        rw [PDCode.hasReidemeisterThreeTriangle_iff, toPDCode_disjointUnion,
          ← PDCode.hasReidemeisterThreeTriangle_iff]
        exact PDCode.hasReidemeisterThreeTriangle_disjointUnion_right D.toPDCode E.toPDCode hc
      have hEq : D.disjointUnion (E.reidemeisterThree c) =
          (D.disjointUnion E).reidemeisterThree c1 := by
        refine OrientedPDCode.ext (by simp [c1, PDCode.disjointUnion_reidemeisterThree_right])
          (funext fun x ↦ ?_) (by simp)
        obtain ⟨z, rfl⟩ := ((D.disjointUnion E).toPDCode.reidemeisterThreePerm c1).surjective x
        rw [orientation_reidemeisterThree_reidemeisterThreePerm]
        obtain ⟨y | y, rfl⟩ := (dHe n _).surjective z
        · rw [toPDCode_disjointUnion, PDCode.reidemeisterThreePerm_disjointUnion_right]
          simp [Equiv.permCongr_apply]
        · obtain ⟨w, rfl⟩ := (E.toPDCode.reidemeisterThreePerm c).surjective y
          rw [toPDCode_disjointUnion, PDCode.reidemeisterThreePerm_disjointUnion_right]
          simp [Equiv.permCongr_apply]
      rw [hEq]; exact regularEquiv_reidemeisterThree _ _ hc')

/-- Left-unit corollary for oriented regular isotopy under `disjointUnion`. -/
theorem regularEquiv_empty_disjointUnion (D : OrientedPDCode n) :
    RegularEquiv (empty.disjointUnion D) D := by
  simpa only [relabel_empty_disjointUnion] using regularEquiv_relabel (empty.disjointUnion D)
    (disjointUnionZeroLeftHalfEdgeEquiv n) (finCongr (Nat.zero_add n))

/-- Right-unit corollary for oriented regular isotopy under `disjointUnion`. -/
theorem regularEquiv_disjointUnion_empty (D : OrientedPDCode n) :
    RegularEquiv (D.disjointUnion empty) D := by rw [disjointUnion_empty]

/-- Commutativity of oriented `disjointUnion` up to regular isotopy. -/
theorem regularEquiv_disjointUnion_comm (D : OrientedPDCode n) (E : OrientedPDCode m) :
    RegularEquiv (D.disjointUnion E) (E.disjointUnion D) := by
  simpa only [relabel_disjointUnion_comm] using
    regularEquiv_relabel (D.disjointUnion E) (disjointUnionCommHalfEdgeEquiv n m) finAddFlip

/-- Associativity of oriented `disjointUnion` up to regular isotopy. -/
theorem regularEquiv_disjointUnion_assoc (D : OrientedPDCode n) (E : OrientedPDCode m)
    (F : OrientedPDCode k) :
    RegularEquiv ((D.disjointUnion E).disjointUnion F) (D.disjointUnion (E.disjointUnion F)) := by
  simpa only [relabel_disjointUnion_assoc] using regularEquiv_relabel
    ((D.disjointUnion E).disjointUnion F) (disjointUnionAssocHalfEdgeEquiv n m k)
    (finCongr (Nat.add_assoc n m k))

/-- Left-unit corollary for oriented Reidemeister equivalence under `disjointUnion`. -/
theorem reidemeisterEquiv_empty_disjointUnion (D : OrientedPDCode n) :
    ReidemeisterEquiv (empty.disjointUnion D) D :=
  (regularEquiv_empty_disjointUnion D).reidemeisterEquiv

/-- Right-unit corollary for oriented Reidemeister equivalence under `disjointUnion`. -/
theorem reidemeisterEquiv_disjointUnion_empty (D : OrientedPDCode n) :
    ReidemeisterEquiv (D.disjointUnion empty) D :=
  (regularEquiv_disjointUnion_empty D).reidemeisterEquiv

/-- Commutativity of oriented `disjointUnion` up to Reidemeister equivalence. -/
theorem reidemeisterEquiv_disjointUnion_comm (D : OrientedPDCode n) (E : OrientedPDCode m) :
    ReidemeisterEquiv (D.disjointUnion E) (E.disjointUnion D) :=
  (regularEquiv_disjointUnion_comm D E).reidemeisterEquiv

/-- Associativity of oriented `disjointUnion` up to Reidemeister equivalence. -/
theorem reidemeisterEquiv_disjointUnion_assoc (D : OrientedPDCode n) (E : OrientedPDCode m)
    (F : OrientedPDCode k) : ReidemeisterEquiv ((D.disjointUnion E).disjointUnion F)
      (D.disjointUnion (E.disjointUnion F)) :=
  (regularEquiv_disjointUnion_assoc D E F).reidemeisterEquiv

/-- Congruence of oriented regular isotopy on the right summand of `disjointUnion`. -/
theorem RegularEquiv.disjointUnion_right (D : OrientedPDCode n) {E₁ : OrientedPDCode m₁}
    {E₂ : OrientedPDCode m₂} (hE : RegularEquiv E₁ E₂) :
    RegularEquiv (D.disjointUnion E₁) (D.disjointUnion E₂) :=
  TauCeti.OrientedPDCode.RegularEquiv.induction
    (fun hm ↦ IsRegularMove.regularEquiv_disjointUnion_right D hm) (fun _ ↦ .refl _)
    (fun _ ih ↦ ih.symm) (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂) hE

/-- Congruence of oriented regular isotopy on the left summand of `disjointUnion`. -/
theorem RegularEquiv.disjointUnion_left {D₁ : OrientedPDCode n₁} {D₂ : OrientedPDCode n₂}
    (hD : RegularEquiv D₁ D₂) (E : OrientedPDCode m) :
    RegularEquiv (D₁.disjointUnion E) (D₂.disjointUnion E) :=
  (regularEquiv_disjointUnion_comm D₁ E).trans <|
    (RegularEquiv.disjointUnion_right E hD).trans (regularEquiv_disjointUnion_comm E D₂)

/-- **Congruence of oriented regular isotopy under `disjointUnion`.** -/
theorem RegularEquiv.disjointUnion {D₁ : OrientedPDCode n₁} {D₂ : OrientedPDCode n₂}
    {E₁ : OrientedPDCode m₁} {E₂ : OrientedPDCode m₂}
    (hD : RegularEquiv D₁ D₂) (hE : RegularEquiv E₁ E₂) :
    RegularEquiv (D₁.disjointUnion E₁) (D₂.disjointUnion E₂) :=
  (RegularEquiv.disjointUnion_left hD E₁).trans (RegularEquiv.disjointUnion_right D₂ hE)

private theorem IsReidemeisterMove.reidemeisterEquiv_disjointUnion_right (D : OrientedPDCode n)
    {x y : Σ m, OrientedPDCode m} (hm : IsReidemeisterMove x y) :
    ReidemeisterEquiv (D.disjointUnion x.2) (D.disjointUnion y.2) := by
  by_cases hmod : x.1 ≡ y.1 [MOD 2]
  · exact (IsRegularMove.regularEquiv_disjointUnion_right D
      ((isRegularMove_iff _ _).mpr ⟨hm, hmod⟩)).reidemeisterEquiv
  · cases hm with
    | reidemeisterOne E p b =>
        have hEq : D.disjointUnion (E.reidemeisterOne p b) =
            (D.disjointUnion E).reidemeisterOne (dHe n _ (.inr p)) b :=
          OrientedPDCode.ext (by simp [PDCode.disjointUnion_reidemeisterOne_right])
            (orient_eq_succ (fun _ ↦ by simp) (fun _ ↦ by simp)
              (fun s ↦ by fin_cases s <;> simp)) (by simp)
        rw [hEq]; exact reidemeisterEquiv_reidemeisterOne _ _ b
    | adjoinKink E o b =>
        have hEq : D.disjointUnion (E.adjoinKink o b) = (D.disjointUnion E).adjoinKink o b :=
          OrientedPDCode.ext (by simp [PDCode.disjointUnion_adjoinKink_right])
            (orient_eq_succ (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)) (by simp)
        rw [disjointUnion_adjoinCircle_right, hEq]; exact reidemeisterEquiv_adjoinKink _ o b
    | relabel _ _ cross =>
        obtain rfl : _ = _ := by simpa using Fintype.card_congr cross
        exact absurd .rfl hmod
    | rotateCrossing | reidemeisterThree => exact absurd .rfl hmod
    | insertClasp | insertCircleClasp | adjoinTwoCircleClasp =>
        exact absurd (Nat.add_mod_right _ 2).symm hmod

/-- Congruence of oriented Reidemeister equivalence on the right summand of `disjointUnion`. -/
theorem ReidemeisterEquiv.disjointUnion_right (D : OrientedPDCode n) {E₁ : OrientedPDCode m₁}
    {E₂ : OrientedPDCode m₂} (hE : ReidemeisterEquiv E₁ E₂) :
    ReidemeisterEquiv (D.disjointUnion E₁) (D.disjointUnion E₂) :=
  TauCeti.OrientedPDCode.ReidemeisterEquiv.induction
    (fun hm ↦ IsReidemeisterMove.reidemeisterEquiv_disjointUnion_right D hm)
    (fun _ ↦ .refl _) (fun _ ih ↦ ih.symm) (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂) hE

/-- Congruence of oriented Reidemeister equivalence on the left summand of `disjointUnion`. -/
theorem ReidemeisterEquiv.disjointUnion_left {D₁ : OrientedPDCode n₁}
    {D₂ : OrientedPDCode n₂} (hD : ReidemeisterEquiv D₁ D₂) (E : OrientedPDCode m) :
    ReidemeisterEquiv (D₁.disjointUnion E) (D₂.disjointUnion E) :=
  (reidemeisterEquiv_disjointUnion_comm D₁ E).trans <|
    (ReidemeisterEquiv.disjointUnion_right E hD).trans (reidemeisterEquiv_disjointUnion_comm E D₂)

/-- **Congruence of oriented Reidemeister equivalence under `disjointUnion`.** -/
theorem ReidemeisterEquiv.disjointUnion {D₁ : OrientedPDCode n₁} {D₂ : OrientedPDCode n₂}
    {E₁ : OrientedPDCode m₁} {E₂ : OrientedPDCode m₂}
    (hD : ReidemeisterEquiv D₁ D₂) (hE : ReidemeisterEquiv E₁ E₂) :
    ReidemeisterEquiv (D₁.disjointUnion E₁) (D₂.disjointUnion E₂) :=
  (ReidemeisterEquiv.disjointUnion_left hD E₁).trans (ReidemeisterEquiv.disjointUnion_right D₂ hE)

/-- The Seifert state of `D.disjointUnion E` restricts to `D.seifertState` on left crossings. -/
@[simp] theorem seifertState_disjointUnion_castAdd (D : OrientedPDCode n) (E : OrientedPDCode m)
    (i : Fin n) : (D.disjointUnion E).seifertState (Fin.castAdd m i) = D.seifertState i := by
  rw [Bool.eq_iff_iff, seifertState_eq_true_iff, seifertState_eq_true_iff,
    crossingSign_disjointUnion_castAdd]

/-- The Seifert state of `D.disjointUnion E` restricts to `E.seifertState` on right crossings. -/
@[simp] theorem seifertState_disjointUnion_natAdd (D : OrientedPDCode n) (E : OrientedPDCode m)
    (i : Fin m) : (D.disjointUnion E).seifertState (Fin.natAdd n i) = E.seifertState i := by
  rw [Bool.eq_iff_iff, seifertState_eq_true_iff, seifertState_eq_true_iff,
    crossingSign_disjointUnion_natAdd]

/-- Function-level restriction of `(D.disjointUnion E).seifertState` along `Fin.castAdd m`. -/
@[simp] theorem seifertState_disjointUnion_comp_castAdd (D : OrientedPDCode n)
    (E : OrientedPDCode m) : (D.disjointUnion E).seifertState ∘ Fin.castAdd m = D.seifertState :=
  funext (seifertState_disjointUnion_castAdd D E)

/-- Function-level restriction of `(D.disjointUnion E).seifertState` along `Fin.natAdd n`. -/
@[simp] theorem seifertState_disjointUnion_comp_natAdd (D : OrientedPDCode n)
    (E : OrientedPDCode m) : (D.disjointUnion E).seifertState ∘ Fin.natAdd n = E.seifertState :=
  funext (seifertState_disjointUnion_natAdd D E)

/-- The Seifert state of an oriented disjoint union concatenates those of its summands. -/
theorem seifertState_disjointUnion (D : OrientedPDCode n) (E : OrientedPDCode m) :
    (D.disjointUnion E).seifertState = Fin.addCases D.seifertState E.seifertState :=
  funext fun i ↦ by induction i using Fin.addCases <;> simp

/-- The number of smoothed loops in the Seifert state is additive under `disjointUnion`. -/
theorem stateLoopCount_seifertState_disjointUnion (D : OrientedPDCode n) (E : OrientedPDCode m) :
    (D.disjointUnion E).toPDCode.stateLoopCount (D.disjointUnion E).seifertState =
      D.toPDCode.stateLoopCount D.seifertState + E.toPDCode.stateLoopCount E.seifertState := by simp

/-- **Seifert circle additivity under disjoint union.** -/
theorem card_seifertCircle_disjointUnion (D : OrientedPDCode n) (E : OrientedPDCode m) :
    Fintype.card (D.disjointUnion E).SeifertCircle =
      Fintype.card D.SeifertCircle + Fintype.card E.SeifertCircle := by
  rw [PDCode.card_resolvedCircle, PDCode.card_resolvedCircle, PDCode.card_resolvedCircle,
    stateLoopCount_seifertState_disjointUnion]

/-- **Jones polynomial disjoint-union formula**: for nonempty `D` and `E`,
`V_{D ⊔ E}(T) = -(T + T⁻¹) V_D(T) V_E(T)` in `ℤ[T;T⁻¹]`. -/
@[simp] theorem jonesPolynomial_disjointUnion {D : OrientedPDCode n} {E : OrientedPDCode m}
    (hD : 0 < D.toPDCode.componentCount) (hE : 0 < E.toPDCode.componentCount) :
    (D.disjointUnion E).jonesPolynomial =
      -(T 1 + T (-1)) * D.jonesPolynomial * E.jonesPolynomial := by
  let a := (isUnit_T (R := ℤ) 1).unit
  refine eval₂_C_inv_pow_injective two_ne_zero ?_
  rw [← Subsingleton.elim (Int.castRingHom ℤ[T;T⁻¹]) C, map_mul, map_mul,
    eval₂_jonesPolynomial _ a, eval₂_jonesPolynomial _ a, eval₂_jonesPolynomial _ a,
    normalizedKauffmanBracket_disjointUnion D E a hD hE]
  exact congrArg (· * _ * _) (by simp [a, jonesDelta_def, add_comm])

/-- An empty left summand leaves the Jones polynomial unchanged under `disjointUnion`. -/
@[simp] theorem jonesPolynomial_disjointUnion_of_componentCount_eq_zero_left
    {D : OrientedPDCode n} (E : OrientedPDCode m) (hD : D.toPDCode.componentCount = 0) :
    (D.disjointUnion E).jonesPolynomial = E.jonesPolynomial :=
  (jonesPolynomial_eq_jonesPolynomial_iff _ _).2
    (normalizedKauffmanBracket_disjointUnion_of_componentCount_eq_zero_left D E _ hD)

/-- An empty right summand leaves the Jones polynomial unchanged under `disjointUnion`. -/
@[simp] theorem jonesPolynomial_disjointUnion_of_componentCount_eq_zero_right
    (D : OrientedPDCode n) {E : OrientedPDCode m} (hE : E.toPDCode.componentCount = 0) :
    (D.disjointUnion E).jonesPolynomial = D.jonesPolynomial :=
  (jonesPolynomial_eq_jonesPolynomial_iff _ _).2
    (normalizedKauffmanBracket_disjointUnion_of_componentCount_eq_zero_right D E _ hE)
end OrientedAll
end KnotTheory.OrientedPDCode
