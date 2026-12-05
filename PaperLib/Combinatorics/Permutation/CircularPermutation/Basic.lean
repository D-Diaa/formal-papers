module

public import PaperLib.Combinatorics.PermutationPattern.Baxter

/-!
# Circular Permutations and General Vincular Pattern Avoidance

General Babson–Steingrímsson vincular patterns (`PaperLib.VincularPattern`), computable linear
vincular containment and avoidance (`PaperLib.Equiv.Perm.ContainsVincular`,
`PaperLib.Equiv.Perm.AvoidsVincular`) with classical, contiguous-subword, and middle-adjacent
specializations, bond-monotonicity, dihedral symmetries, and explicit index characterizations for
$\overline{12}3$, $1\overline{23}$, $\overline{23}41$, and $41\overline{23}$; cyclic position shifts
(`PaperLib.Equiv.Perm.cyclicShift`), the cyclic-shift setoid
(`PaperLib.Equiv.Perm.cyclicShiftSetoid`), circular permutations (`PaperLib.CircularPerm`) with
`0`-anchored canonical representatives (`PaperLib.CircularPerm.anchorZeroRep`) and the
standardization bijection
`PaperLib.CircularPerm.anchorZeroEquiv :
  PaperLib.CircularPerm (n + 1) ≃ Equiv.Perm (Fin n)`
yielding `Fintype.card (PaperLib.CircularPerm n) = (n - 1)!` for `1 ≤ n`; circular pattern
containment and avoidance; and the Mansour–Shattuck circular-to-linear reduction equating circular
$\overline{23}41$-avoidance on `Fin (n + 1)` with linear
$\{\overline{12}3, 41\overline{23}\}$-avoidance on `Fin n`.

## Main definitions

- `PaperLib.VincularPattern`, `PaperLib.VincularPattern.classical`,
  `PaperLib.VincularPattern.subword`, `PaperLib.VincularPattern.reverse`,
  `PaperLib.VincularPattern.complement`, `PaperLib.VincularPattern.revComplement`,
  `PaperLib.VincularPattern.patBar123`, `PaperLib.VincularPattern.pat1Bar23`,
  `PaperLib.VincularPattern.patBar2341`, `PaperLib.VincularPattern.pat41Bar23`.
- `PaperLib.Equiv.Perm.ContainsVincular`, `PaperLib.Equiv.Perm.AvoidsVincular`,
  `PaperLib.Equiv.Perm.cyclicShift`, `PaperLib.Equiv.Perm.cyclicShiftSetoid`.
- `PaperLib.CircularPerm`, `PaperLib.CircularPerm.mk`, `PaperLib.CircularPerm.anchorZeroRep`,
  `PaperLib.CircularPerm.anchorZeroLift`, `PaperLib.CircularPerm.anchorZeroDescend`,
  `PaperLib.CircularPerm.anchorZeroEquiv`, `PaperLib.CircularPerm.ContainsPattern`,
  `PaperLib.CircularPerm.AvoidsPattern`, `PaperLib.CircularPerm.ContainsVincular`,
  `PaperLib.CircularPerm.AvoidsVincular`, `PaperLib.CircularPerm.avoidsPatBar2341Equiv`.

## Main results

- `PaperLib.Equiv.Perm.avoidsVincular_of_lt_size`,
  `PaperLib.Equiv.Perm.containsVincular_classical_iff`,
  `PaperLib.Equiv.Perm.ContainsVincular.containsPattern`,
  `PaperLib.Equiv.Perm.containsVincular_of_bonds_subset`,
  `PaperLib.Equiv.Perm.avoidsVincular_of_bonds_subset`,
  `PaperLib.Equiv.Perm.containsVincular_subword_iff`,
  `PaperLib.Equiv.Perm.containsVincular_eq_containsVincularMid`, dihedral transport, index
  characterizations `containsVincular_pat*_iff` / `avoidsVincular_pat*_iff`, and
  `PaperLib.Equiv.Perm.AvoidsVincular.avoidsVincular_pat41Bar23_of_pat1Bar23`.
- `PaperLib.CircularPerm.val_anchorZeroRep_sub_one`,
  `PaperLib.CircularPerm.val_anchorZeroRep_last`, `PaperLib.CircularPerm.card_succ`,
  `PaperLib.CircularPerm.card_of_pos`.
- `PaperLib.CircularPerm.avoidsVincular_patBar2341_iff_anchorZeroEquiv`,
  `PaperLib.CircularPerm.card_avoidsVincular_patBar2341`.

## References

- Miklós Bóna, *Combinatorics of Permutations*, Chapman and Hall/CRC (2022),
  doi:`10.1201/9780429274107`.
- Sergey Kitaev, *Patterns in Permutations and Words*, Springer (2011),
  doi:`10.1007/978-3-642-17333-2`.
- Toufik Mansour and Mark Shattuck, *Circular permutations avoiding the pattern $\overline{23}41$*,
  Pure Mathematics and Applications (2021).
-/

public section

namespace PaperLib

/-- A Babson–Steingrímsson vincular (or dashed) pattern `(pat, bonds)` consisting of a nonempty
permutation pattern `pat : PatternPerm` and a finset of `0`-based adjacency bonds `bonds`. -/
@[ext]
structure VincularPattern where
  /-- Underlying nonempty permutation pattern. -/
  pat : PatternPerm
  /-- 0-based bond indices `i` requiring the `(i + 1)`-th selected position to equal `f i + 1`. -/
  bonds : Finset ℕ
  /-- Every bond index `i` satisfies `i + 1 < pat.size`. -/
  bonds_lt : ∀ i ∈ bonds, i + 1 < pat.size

namespace VincularPattern

/-- Computable decidable equality on `VincularPattern`. -/
instance instDecidableEq : DecidableEq VincularPattern := fun u v ↦
  decidable_of_iff (u.pat = v.pat ∧ u.bonds = v.bonds)
    ⟨fun ⟨hp, hb⟩ ↦ VincularPattern.ext hp hb, fun h ↦ ⟨congrArg pat h, congrArg bonds h⟩⟩

/-- Embed a classical permutation pattern `τ` as `(τ, ∅)` with no adjacency bonds. -/
@[expose] def classical (τ : PatternPerm) : VincularPattern := ⟨τ, ∅, by simp⟩

theorem classical_def (τ : PatternPerm) : classical τ = ⟨τ, ∅, by simp⟩ := rfl

@[simp, grind =] theorem pat_classical (τ : PatternPerm) : (classical τ).pat = τ := rfl

@[simp, grind =] theorem bonds_classical (τ : PatternPerm) : (classical τ).bonds = ∅ := rfl

/-- `VincularPattern.classical` is injective. -/
theorem classical_injective : Function.Injective classical := fun _ _ h ↦ congrArg pat h

/-- Embed `τ` as the contiguous subword pattern `(τ, {0, ..., τ.size - 2})`. -/
@[expose] def subword (τ : PatternPerm) : VincularPattern :=
  ⟨τ, Finset.range (τ.size - 1), fun _ hi ↦ by
    have := τ.size_pos; simp only [Finset.mem_range] at hi; omega⟩

theorem subword_def (τ : PatternPerm) :
    subword τ = ⟨τ, Finset.range (τ.size - 1), (subword τ).bonds_lt⟩ := rfl

@[simp, grind =] theorem pat_subword (τ : PatternPerm) : (subword τ).pat = τ := rfl

@[simp, grind =] theorem bonds_subword (τ : PatternPerm) :
    (subword τ).bonds = Finset.range (τ.size - 1) := rfl

theorem mem_bonds_subword_iff {τ : PatternPerm} {i : ℕ} :
    i ∈ (subword τ).bonds ↔ i + 1 < τ.size := by
  have := τ.size_pos; simp only [bonds_subword, Finset.mem_range]; omega

/-- `VincularPattern.subword` is injective. -/
theorem subword_injective : Function.Injective subword := fun _ _ h ↦ congrArg pat h

/-- Reversal `vp.reverse`, reversing `vp.pat` and reflecting each bond `i` to
`vp.pat.size - 2 - i`. -/
@[expose] def reverse (vp : VincularPattern) : VincularPattern where
  pat := vp.pat.reverse
  bonds := vp.bonds.image (fun i ↦ vp.pat.size - 2 - i)
  bonds_lt _ hj := by
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    have := vp.bonds_lt i hi; rw [PatternPerm.size_reverse]; omega

@[simp, grind =] theorem pat_reverse (vp : VincularPattern) : vp.reverse.pat = vp.pat.reverse := rfl

@[simp, grind =] theorem bonds_reverse (vp : VincularPattern) :
    vp.reverse.bonds = vp.bonds.image (fun i ↦ vp.pat.size - 2 - i) := rfl

/-- Complement `vp.complement`, complementing values while preserving bond indices. -/
@[expose] def complement (vp : VincularPattern) : VincularPattern :=
  ⟨vp.pat.complement, vp.bonds, fun i hi ↦ by
    rw [PatternPerm.size_complement]; exact vp.bonds_lt i hi⟩

@[simp, grind =] theorem pat_complement (vp : VincularPattern) :
    vp.complement.pat = vp.pat.complement := rfl

@[simp, grind =] theorem bonds_complement (vp : VincularPattern) :
    vp.complement.bonds = vp.bonds := rfl

/-- Reverse-complement `vp.revComplement = vp.reverse.complement` of a vincular pattern. -/
@[expose] def revComplement (vp : VincularPattern) : VincularPattern := vp.reverse.complement

theorem revComplement_def (vp : VincularPattern) : vp.revComplement = vp.reverse.complement := rfl

@[simp, grind =] theorem pat_revComplement (vp : VincularPattern) :
    vp.revComplement.pat = vp.pat.revComplement := by
  rw [revComplement_def, pat_complement, pat_reverse, PatternPerm.revComplement_def]

@[simp, grind =] theorem bonds_revComplement (vp : VincularPattern) :
    vp.revComplement.bonds = vp.bonds.image (fun i ↦ vp.pat.size - 2 - i) := rfl

@[simp, grind =] theorem reverse_reverse (vp : VincularPattern) : vp.reverse.reverse = vp := by
  refine VincularPattern.ext (PatternPerm.reverse_reverse vp.pat) ?_
  ext i; simp only [bonds_reverse, Finset.mem_image, pat_reverse, PatternPerm.size_reverse]
  refine ⟨?_, fun hi ↦ ?_⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have := vp.bonds_lt a ha
    rwa [show vp.pat.size - 2 - (vp.pat.size - 2 - a) = a by omega]
  · have := vp.bonds_lt i hi; exact ⟨vp.pat.size - 2 - i, ⟨i, hi, rfl⟩, by omega⟩

@[simp, grind =] theorem complement_complement (vp : VincularPattern) :
    vp.complement.complement = vp :=
  VincularPattern.ext (PatternPerm.complement_complement vp.pat) rfl

/-- Reversal and complement commute on `VincularPattern`. -/
theorem reverse_complement (vp : VincularPattern) :
    vp.reverse.complement = vp.complement.reverse :=
  VincularPattern.ext (PatternPerm.reverse_complement vp.pat) (by simp)

@[simp, grind =] theorem revComplement_revComplement (vp : VincularPattern) :
    vp.revComplement.revComplement = vp := by
  rw [revComplement_def, revComplement_def, ← reverse_complement, reverse_reverse,
    complement_complement]

/-- The vincular pattern $\overline{12}3 = (123, \{0\})$. -/
@[expose] def patBar123 : VincularPattern :=
  ⟨PatternPerm.perm123, {0}, fun _ hi ↦ by simp only [Finset.mem_singleton] at hi; subst hi; decide⟩

/-- The vincular pattern $1\overline{23} = (123, \{1\})$. -/
@[expose] def pat1Bar23 : VincularPattern :=
  ⟨PatternPerm.perm123, {1}, fun _ hi ↦ by simp only [Finset.mem_singleton] at hi; subst hi; decide⟩

/-- The vincular pattern $\overline{23}41 = (2341, \{0\})$. -/
@[expose] def patBar2341 : VincularPattern :=
  ⟨PatternPerm.perm2341, {0},
    fun _ hi ↦ by simp only [Finset.mem_singleton] at hi; subst hi; decide⟩

/-- The vincular pattern $41\overline{23} = (4123, \{2\})$. -/
@[expose] def pat41Bar23 : VincularPattern :=
  ⟨PatternPerm.perm4123, {2},
    fun _ hi ↦ by simp only [Finset.mem_singleton] at hi; subst hi; decide⟩

@[simp, grind =] theorem pat_patBar123 : patBar123.pat = PatternPerm.perm123 := rfl

@[simp, grind =] theorem bonds_patBar123 : patBar123.bonds = {0} := rfl

@[simp, grind =] theorem pat_pat1Bar23 : pat1Bar23.pat = PatternPerm.perm123 := rfl

@[simp, grind =] theorem bonds_pat1Bar23 : pat1Bar23.bonds = {1} := rfl

@[simp, grind =] theorem pat_patBar2341 : patBar2341.pat = PatternPerm.perm2341 := rfl

@[simp, grind =] theorem bonds_patBar2341 : patBar2341.bonds = {0} := rfl

@[simp, grind =] theorem pat_pat41Bar23 : pat41Bar23.pat = PatternPerm.perm4123 := rfl

@[simp, grind =] theorem bonds_pat41Bar23 : pat41Bar23.bonds = {2} := rfl

@[simp, grind =] theorem revComplement_patBar123 : patBar123.revComplement = pat1Bar23 := by decide

@[simp, grind =] theorem revComplement_pat1Bar23 : pat1Bar23.revComplement = patBar123 := by decide

@[simp, grind =] theorem revComplement_patBar2341 :
    patBar2341.revComplement = pat41Bar23 := by decide

@[simp, grind =] theorem revComplement_pat41Bar23 :
    pat41Bar23.revComplement = patBar2341 := by decide

end VincularPattern

namespace Equiv.Perm

open _root_.Equiv (Perm)
open _root_.Equiv.Perm

section LinearVincular

/-- A permutation `σ : Perm (Fin n)` contains `vp : VincularPattern` when there exists an order
embedding `f : Fin vp.pat.size ↪o Fin n` satisfying `(f (i + 1)).val = (f i).val + 1` for every
`i ∈ vp.bonds` such that `σ ∘ f` is order-isomorphic to `vp.pat.perm`. -/
@[expose] def ContainsVincular {n : ℕ} (vp : VincularPattern) (σ : Perm (Fin n)) : Prop :=
  ∃ f : Fin vp.pat.size ↪o Fin n,
    (∀ i : Fin vp.pat.size, ∀ hi : i.val ∈ vp.bonds,
      (f ⟨i.val + 1, vp.bonds_lt i.val hi⟩).val = (f i).val + 1) ∧
    IsOrderIsomorphic (σ ∘ f) vp.pat.perm

/-- A permutation `σ : Perm (Fin n)` avoids `vp` when it does not contain `vp`. -/
@[expose] def AvoidsVincular {n : ℕ} (vp : VincularPattern) (σ : Perm (Fin n)) : Prop :=
  ¬ ContainsVincular vp σ

theorem containsVincular_def {n : ℕ} (vp : VincularPattern) (σ : Perm (Fin n)) :
    ContainsVincular vp σ ↔
      ∃ f : Fin vp.pat.size ↪o Fin n,
        (∀ i : Fin vp.pat.size, ∀ hi : i.val ∈ vp.bonds,
          (f ⟨i.val + 1, vp.bonds_lt i.val hi⟩).val = (f i).val + 1) ∧
        IsOrderIsomorphic (σ ∘ f) vp.pat.perm := Iff.rfl

theorem avoidsVincular_def {n : ℕ} (vp : VincularPattern) (σ : Perm (Fin n)) :
    AvoidsVincular vp σ ↔ ¬ ContainsVincular vp σ := Iff.rfl

@[simp, grind =]
theorem avoidsVincular_iff_not_containsVincular {n : ℕ} (vp : VincularPattern) (σ : Perm (Fin n)) :
    AvoidsVincular vp σ ↔ ¬ ContainsVincular vp σ := Iff.rfl

private lemma orderEmb_eq_cast_enumFinset {k n : ℕ} (f : Fin k ↪o Fin n)
    (hcard : (Finset.univ.map f.toEmbedding).card = k) :
    (Fin.castOrderIso hcard.symm).toOrderEmbedding.trans
        (PatternPerm.enumFinset (Finset.univ.map f.toEmbedding)) = f := by
  let S : Finset (Fin n) := Finset.univ.map f.toEmbedding
  let e : Fin k ↪o Fin n :=
    (Fin.castOrderIso hcard.symm).toOrderEmbedding.trans (PatternPerm.enumFinset S)
  let ge : Fin k → Fin k := fun i ↦
    (S.orderIsoOfFin hcard).symm ⟨e i, PatternPerm.enumFinset_mem S (i.cast hcard.symm)⟩
  let gf : Fin k → Fin k := fun i ↦
    (S.orderIsoOfFin hcard).symm ⟨f i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hge : StrictMono ge := fun _ _ hij ↦
    (S.orderIsoOfFin hcard).symm.strictMono (show (⟨e _, _⟩ : S) < ⟨e _, _⟩ from e.strictMono hij)
  have hgf : StrictMono gf := fun _ _ hij ↦
    (S.orderIsoOfFin hcard).symm.strictMono (show (⟨f _, _⟩ : S) < ⟨f _, _⟩ from f.strictMono hij)
  ext i
  exact congrArg Fin.val (congrArg Subtype.val ((S.orderIsoOfFin hcard).symm.injective
    ((congrFun hge.eq_id i).trans (congrFun hgf.eq_id i).symm)))

/-- Finite subset characterization of `ContainsVincular` via `Finset.powersetCard`. -/
theorem containsVincular_iff_exists_powersetCard {n : ℕ} (vp : VincularPattern)
    (σ : Perm (Fin n)) :
    ContainsVincular vp σ ↔
      ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard vp.pat.size,
        ∃ hcard : S.card = vp.pat.size,
          let f : Fin vp.pat.size ↪o Fin n :=
            (Fin.castOrderIso hcard.symm).toOrderEmbedding.trans (PatternPerm.enumFinset S)
          (∀ i : Fin vp.pat.size, ∀ hi : i.val ∈ vp.bonds,
            (f ⟨i.val + 1, vp.bonds_lt i.val hi⟩).val = (f i).val + 1) ∧
          (∀ a b : Fin vp.pat.size, σ (f a) < σ (f b) ↔ vp.pat.perm a < vp.pat.perm b) := by
  rw [containsVincular_def]; constructor
  · rintro ⟨f, hbonds, hiso⟩
    let S : Finset (Fin n) := Finset.univ.map f.toEmbedding
    have hcard : S.card = vp.pat.size := by simp [S]
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩, hcard, ?_⟩
    dsimp only; rw [orderEmb_eq_cast_enumFinset f hcard]
    exact ⟨hbonds, (isOrderIsomorphic_def _ _).mp hiso⟩
  · rintro ⟨S, _, hcard, hbonds, hiso⟩
    exact ⟨(Fin.castOrderIso hcard.symm).toOrderEmbedding.trans (PatternPerm.enumFinset S),
      hbonds, (isOrderIsomorphic_def _ _).mpr hiso⟩

/-- Computable decidability of `Equiv.Perm.ContainsVincular` via subset enumeration. -/
instance instDecidableContainsVincular {n : ℕ} (vp : VincularPattern) (σ : Perm (Fin n)) :
    Decidable (ContainsVincular vp σ) :=
  decidable_of_iff _ (containsVincular_iff_exists_powersetCard vp σ).symm

/-- Computable decidability of `Equiv.Perm.AvoidsVincular`. -/
instance instDecidableAvoidsVincular {n : ℕ} (vp : VincularPattern) (σ : Perm (Fin n)) :
    Decidable (AvoidsVincular vp σ) :=
  inferInstanceAs (Decidable (¬ ContainsVincular vp σ))

/-- If `σ : Perm (Fin n)` contains `vp`, then `vp.pat.size ≤ n`. -/
theorem size_le_of_containsVincular {n : ℕ} {vp : VincularPattern} {σ : Perm (Fin n)}
    (h : ContainsVincular vp σ) : vp.pat.size ≤ n := by
  rcases h with ⟨f, _, _⟩; simpa using Fintype.card_le_of_injective f f.injective

/-- No permutation of length `n < vp.pat.size` contains `vp`. -/
theorem not_containsVincular_of_lt_size {n : ℕ} {vp : VincularPattern} (σ : Perm (Fin n))
    (h : n < vp.pat.size) : ¬ ContainsVincular vp σ :=
  fun hc ↦ not_le_of_gt h (size_le_of_containsVincular hc)

/-- Every permutation of length `n < vp.pat.size` avoids `vp`. -/
theorem avoidsVincular_of_lt_size {n : ℕ} {vp : VincularPattern} (σ : Perm (Fin n))
    (h : n < vp.pat.size) : AvoidsVincular vp σ :=
  not_containsVincular_of_lt_size σ h

@[simp] theorem not_containsVincular_zero (vp : VincularPattern) (σ : Perm (Fin 0)) :
    ¬ ContainsVincular vp σ :=
  not_containsVincular_of_lt_size σ vp.pat.size_pos

/-- The empty permutation on `Fin 0` avoids every vincular pattern. -/
theorem avoidsVincular_zero (vp : VincularPattern) (σ : Perm (Fin 0)) : AvoidsVincular vp σ :=
  not_containsVincular_zero vp σ

/-- Vincular containment for `VincularPattern.classical τ` coincides with `ContainsPattern`. -/
@[simp, grind =]
theorem containsVincular_classical_iff {n : ℕ} (τ : PatternPerm) (σ : Perm (Fin n)) :
    ContainsVincular (VincularPattern.classical τ) σ ↔ σ.ContainsPattern τ := by
  rw [containsVincular_def, containsPattern_iff_exists_orderEmbedding]
  refine exists_congr fun _ ↦ ?_
  simp only [VincularPattern.bonds_classical, Finset.notMem_empty, IsEmpty.forall_iff,
    implies_true, true_and]; rfl

/-- Vincular avoidance for `VincularPattern.classical τ` coincides with `AvoidsPattern`. -/
theorem avoidsVincular_classical_iff {n : ℕ} (τ : PatternPerm) (σ : Perm (Fin n)) :
    AvoidsVincular (VincularPattern.classical τ) σ ↔ σ.AvoidsPattern τ := by
  rw [avoidsVincular_iff_not_containsVincular, containsVincular_classical_iff, avoidsPattern_iff]

/-- Every vincular occurrence of `vp` in `σ` yields a classical occurrence of `vp.pat` in `σ`. -/
theorem ContainsVincular.containsPattern {n : ℕ} {vp : VincularPattern} {σ : Perm (Fin n)}
    (h : ContainsVincular vp σ) : σ.ContainsPattern vp.pat := by
  rcases h with ⟨f, _, hiso⟩
  exact (containsPattern_iff_exists_orderEmbedding σ vp.pat).mpr ⟨f, hiso⟩

/-- Avoiding `vp.pat` classically implies avoiding `vp` as a vincular pattern. -/
theorem AvoidsPattern.avoidsVincular {n : ℕ} {vp : VincularPattern} {σ : Perm (Fin n)}
    (h : σ.AvoidsPattern vp.pat) : AvoidsVincular vp σ :=
  fun hc ↦ h hc.containsPattern

/-- Bond-monotonicity of vincular containment: enlarging the bond set strengthens containment. -/
theorem containsVincular_of_bonds_subset {n : ℕ} {vp₁ vp₂ : VincularPattern}
    (hpat : vp₁.pat = vp₂.pat) (hbonds : vp₁.bonds ⊆ vp₂.bonds) {σ : Perm (Fin n)}
    (h : ContainsVincular vp₂ σ) : ContainsVincular vp₁ σ := by
  cases vp₁; cases vp₂; dsimp only at hpat hbonds; subst hpat
  rcases h with ⟨f, hfb, hiso⟩; exact ⟨f, fun i hi ↦ hfb i (hbonds hi), hiso⟩

/-- Bond-monotonicity of vincular avoidance: avoiding fewer bonds implies avoiding more bonds. -/
theorem avoidsVincular_of_bonds_subset {n : ℕ} {vp₁ vp₂ : VincularPattern}
    (hpat : vp₁.pat = vp₂.pat) (hbonds : vp₁.bonds ⊆ vp₂.bonds) {σ : Perm (Fin n)}
    (h : AvoidsVincular vp₁ σ) : AvoidsVincular vp₂ σ :=
  fun hc ↦ h (containsVincular_of_bonds_subset hpat hbonds hc)

/-- Every contiguous subword occurrence of `vp.pat` is a vincular occurrence of `vp`. -/
theorem ContainsVincular.of_subword {n : ℕ} {vp : VincularPattern} {σ : Perm (Fin n)}
    (h : ContainsVincular (VincularPattern.subword vp.pat) σ) : ContainsVincular vp σ :=
  containsVincular_of_bonds_subset (vp₁ := vp) (vp₂ := VincularPattern.subword vp.pat) rfl
    (fun _ hi ↦ VincularPattern.mem_bonds_subword_iff.mpr (vp.bonds_lt _ hi)) h

/-- Contiguous-block characterization of `VincularPattern.subword τ`. -/
theorem containsVincular_subword_iff {n : ℕ} (τ : PatternPerm) (σ : Perm (Fin n)) :
    ContainsVincular (VincularPattern.subword τ) σ ↔
      ∃ s : ℕ, ∃ hs : s + τ.size ≤ n,
        IsOrderIsomorphic (fun i : Fin τ.size ↦ σ ⟨s + i.val, by omega⟩) τ.perm := by
  rw [containsVincular_def]; constructor
  · rintro ⟨f, hbonds, hiso⟩
    let f0 := f ⟨0, τ.size_pos⟩
    have hstep : ∀ m : ℕ, ∀ hm : m < τ.size, (f ⟨m, hm⟩).val = f0.val + m := by
      intro m; induction m with
      | zero => intro _; simp [f0]
      | succ m ih =>
        intro hm; have hm' : m < τ.size := Nat.lt_of_succ_lt hm
        rw [hbonds ⟨m, hm'⟩ (VincularPattern.mem_bonds_subword_iff.mpr hm), ih hm']; omega
    have hlast := hstep (τ.size - 1) (Nat.sub_lt τ.size_pos Nat.one_pos)
    have : (f ⟨τ.size - 1, Nat.sub_lt τ.size_pos Nat.one_pos⟩).val < n := (f _).isLt
    have hs : f0.val + τ.size ≤ n := by have := τ.size_pos; omega
    refine ⟨f0.val, hs, ?_⟩
    have hfeq : (fun i : Fin τ.size ↦ σ ⟨f0.val + i.val, by omega⟩) = σ ∘ f := by
      ext i; exact congrArg Fin.val (congrArg σ (Fin.ext (hstep i.val i.isLt)).symm)
    rwa [hfeq]
  · rintro ⟨s, hs, hiso⟩
    refine ⟨OrderEmbedding.ofStrictMono
      (fun i ↦ ⟨s + i.val, by have : i.val < τ.size := i.isLt; omega⟩)
      (fun i j hij ↦ Fin.lt_def.mpr (by dsimp only; have : i.val < j.val := hij; omega)),
      fun i _ ↦ by change s + (i.val + 1) = s + i.val + 1; omega, hiso⟩

/-- Equivalence between `ContainsVincular vp` and `ContainsVincularMid vp.pat` when
`vp.pat.size = 4` and `vp.bonds = {1}`. -/
theorem containsVincular_iff_containsVincularMid {n : ℕ} {vp : VincularPattern}
    (hsz : vp.pat.size = 4) (hbonds : vp.bonds = {1}) (σ : Perm (Fin n)) :
    ContainsVincular vp σ ↔ σ.ContainsVincularMid vp.pat := by
  rw [containsVincular_def, containsVincularMid_iff_exists_orderEmbedding]; constructor
  · rintro ⟨f, hfb, hiso⟩
    refine ⟨hsz, (Fin.castOrderIso hsz.symm).toOrderEmbedding.trans f,
      hfb ⟨1, by omega⟩ (by simp [hbonds]), ?_⟩
    rw [isOrderIsomorphic_def] at hiso ⊢
    exact fun a b ↦ hiso (a.cast hsz.symm) (b.cast hsz.symm)
  · rintro ⟨_, e, he21, hiso⟩
    let f : Fin vp.pat.size ↪o Fin n := (Fin.castOrderIso hsz).toOrderEmbedding.trans e
    refine ⟨f, fun i hi ↦ ?_, ?_⟩
    · rw [hbonds, Finset.mem_singleton] at hi
      have hi1 : i.cast hsz = (1 : Fin 4) := Fin.ext hi
      have hi2 : (⟨i.val + 1, vp.bonds_lt i.val (by simp [hbonds, hi])⟩ : Fin vp.pat.size).cast hsz
          = (2 : Fin 4) := Fin.ext (by simp [hi])
      change (e ((⟨i.val + 1, _⟩ : Fin vp.pat.size).cast hsz)).val = (e (i.cast hsz)).val + 1
      rw [hi2, hi1]; exact he21
    · rw [isOrderIsomorphic_def] at hiso ⊢
      intro a b
      change σ (e (a.cast hsz)) < σ (e (b.cast hsz)) ↔ vp.pat.perm a < vp.pat.perm b
      simpa only [Fin.cast_cast, Fin.cast_refl, id_eq] using hiso (a.cast hsz) (b.cast hsz)

/-- Propositional equality bridge between `ContainsVincular` and `ContainsVincularMid` when
`vp.pat.size = 4` and `vp.bonds = {1}`. -/
theorem containsVincular_eq_containsVincularMid {n : ℕ} {vp : VincularPattern}
    (hsz : vp.pat.size = 4) (hbonds : vp.bonds = {1}) (σ : Perm (Fin n)) :
    ContainsVincular vp σ = σ.ContainsVincularMid vp.pat :=
  propext (containsVincular_iff_containsVincularMid hsz hbonds σ)

/-- Avoidance bridge between `AvoidsVincular` and `AvoidsVincularMid` when `vp.pat.size = 4` and
`vp.bonds = {1}`. -/
theorem avoidsVincular_iff_avoidsVincularMid {n : ℕ} {vp : VincularPattern}
    (hsz : vp.pat.size = 4) (hbonds : vp.bonds = {1}) (σ : Perm (Fin n)) :
    AvoidsVincular vp σ ↔ σ.AvoidsVincularMid vp.pat := by
  rw [avoidsVincular_iff_not_containsVincular,
    containsVincular_iff_containsVincularMid hsz hbonds, avoidsVincularMid_iff]

private theorem containsVincular_mul_revPerm_imp {n : ℕ} (vp : VincularPattern) (σ : Perm (Fin n))
    (h : ContainsVincular vp (σ * Fin.revPerm)) : ContainsVincular vp.reverse σ := by
  have hsz : vp.reverse.pat.size = vp.pat.size := PatternPerm.size_reverse vp.pat
  rcases h with ⟨f, hfb, hiso⟩
  let g : Fin vp.reverse.pat.size ↪o Fin n :=
    OrderEmbedding.ofStrictMono (fun j ↦ (f (j.cast hsz).rev).rev)
      (fun _ _ hab ↦ Fin.rev_lt_rev.mpr (f.strictMono (Fin.rev_lt_rev.mpr hab)))
  refine ⟨g, fun j hj ↦ ?_, ?_⟩
  · simp only [VincularPattern.bonds_reverse, Finset.mem_image] at hj
    rcases hj with ⟨i, hi, hij⟩
    have hlt_i := vp.bonds_lt i hi
    have hfi := hfb ⟨i, Nat.lt_of_succ_lt hlt_i⟩ hi
    have _hfi_lt : (f ⟨i + 1, hlt_i⟩).val < n := (f _).isLt
    have hrev1 : (j.cast hsz).rev = ⟨i + 1, hlt_i⟩ :=
      Fin.ext (by simp only [Fin.val_rev, Fin.val_cast]; omega)
    have hrev2 : ((⟨j.val + 1, vp.reverse.bonds_lt j.val (by
        simp only [VincularPattern.bonds_reverse, Finset.mem_image]
        exact ⟨i, hi, hij⟩)⟩ : Fin vp.reverse.pat.size).cast hsz).rev =
        ⟨i, Nat.lt_of_succ_lt hlt_i⟩ :=
      Fin.ext (by simp only [Fin.val_rev, Fin.val_cast]; omega)
    change ((f ((⟨j.val + 1, _⟩ : Fin vp.reverse.pat.size).cast hsz).rev).rev).val =
      ((f (j.cast hsz).rev).rev).val + 1
    rw [hrev1, hrev2]; simp only [Fin.val_rev]; rw [hfi]; omega
  · rw [isOrderIsomorphic_def] at hiso ⊢; exact fun a b ↦ hiso (a.cast hsz).rev (b.cast hsz).rev

/-- Reversing positions (`σ * Fin.revPerm`) reflects `ContainsVincular` via `vp.reverse`. -/
theorem containsVincular_mul_revPerm_iff {n : ℕ} (vp : VincularPattern) (σ : Perm (Fin n)) :
    ContainsVincular vp (σ * Fin.revPerm) ↔ ContainsVincular vp.reverse σ :=
  ⟨containsVincular_mul_revPerm_imp vp σ, fun h ↦ by
    have hrev : σ * Fin.revPerm * Fin.revPerm = σ := by ext x; simp
    have h' := containsVincular_mul_revPerm_imp vp.reverse (σ * Fin.revPerm) (hrev.symm ▸ h)
    rwa [VincularPattern.reverse_reverse] at h'⟩

/-- Reversing positions (`σ * Fin.revPerm`) reflects `AvoidsVincular` via `vp.reverse`. -/
theorem avoidsVincular_mul_revPerm_iff {n : ℕ} (vp : VincularPattern) (σ : Perm (Fin n)) :
    AvoidsVincular vp (σ * Fin.revPerm) ↔ AvoidsVincular vp.reverse σ := by
  rw [avoidsVincular_iff_not_containsVincular, containsVincular_mul_revPerm_iff,
    avoidsVincular_iff_not_containsVincular]

private theorem containsVincular_revPerm_mul_imp {n : ℕ} (vp : VincularPattern) (σ : Perm (Fin n))
    (h : ContainsVincular vp (Fin.revPerm * σ)) : ContainsVincular vp.complement σ := by
  have hsz : vp.complement.pat.size = vp.pat.size := PatternPerm.size_complement vp.pat
  rcases h with ⟨f, hfb, hiso⟩
  refine ⟨(Fin.castOrderIso hsz).toOrderEmbedding.trans f, fun i hi ↦ hfb (i.cast hsz) hi, ?_⟩
  rw [isOrderIsomorphic_def] at hiso ⊢; intro a b
  have hL : σ (f (a.cast hsz)) < σ (f (b.cast hsz)) ↔
      (Fin.revPerm * σ : Perm (Fin n)) (f (b.cast hsz)) <
        (Fin.revPerm * σ : Perm (Fin n)) (f (a.cast hsz)) := by
    simp only [Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
  change σ (f (a.cast hsz)) < σ (f (b.cast hsz)) ↔
    (vp.pat.perm (a.cast hsz)).rev < (vp.pat.perm (b.cast hsz)).rev
  rw [hL, Fin.rev_lt_rev]; exact hiso (b.cast hsz) (a.cast hsz)

/-- Complementing values (`Fin.revPerm * σ`) reflects `ContainsVincular` via `vp.complement`. -/
theorem containsVincular_revPerm_mul_iff {n : ℕ} (vp : VincularPattern) (σ : Perm (Fin n)) :
    ContainsVincular vp (Fin.revPerm * σ) ↔ ContainsVincular vp.complement σ :=
  ⟨containsVincular_revPerm_mul_imp vp σ, fun h ↦ by
    have hrev : Fin.revPerm * (Fin.revPerm * σ) = σ := by ext x; simp
    have h' := containsVincular_revPerm_mul_imp vp.complement (Fin.revPerm * σ) (hrev.symm ▸ h)
    rwa [VincularPattern.complement_complement] at h'⟩

/-- Complementing values (`Fin.revPerm * σ`) reflects `AvoidsVincular` via `vp.complement`. -/
theorem avoidsVincular_revPerm_mul_iff {n : ℕ} (vp : VincularPattern) (σ : Perm (Fin n)) :
    AvoidsVincular vp (Fin.revPerm * σ) ↔ AvoidsVincular vp.complement σ := by
  rw [avoidsVincular_iff_not_containsVincular, containsVincular_revPerm_mul_iff,
    avoidsVincular_iff_not_containsVincular]

/-- Reverse-complement (`Fin.revPerm * σ * Fin.revPerm`) reflects `ContainsVincular` via
`vp.revComplement`. -/
theorem containsVincular_revComplement_iff {n : ℕ} (vp : VincularPattern) (σ : Perm (Fin n)) :
    ContainsVincular vp (Fin.revPerm * σ * Fin.revPerm) ↔ ContainsVincular vp.revComplement σ := by
  rw [containsVincular_mul_revPerm_iff, containsVincular_revPerm_mul_iff,
    VincularPattern.revComplement_def]

/-- Reverse-complement (`Fin.revPerm * σ * Fin.revPerm`) reflects `AvoidsVincular` via
`vp.revComplement`. -/
theorem avoidsVincular_revComplement_iff {n : ℕ} (vp : VincularPattern) (σ : Perm (Fin n)) :
    AvoidsVincular vp (Fin.revPerm * σ * Fin.revPerm) ↔ AvoidsVincular vp.revComplement σ := by
  rw [avoidsVincular_iff_not_containsVincular, containsVincular_revComplement_iff,
    avoidsVincular_iff_not_containsVincular]

end LinearVincular

section NamedVincularCharacterizations

private def pos3 {α : Type*} (i j k : α) : Fin 3 → α
  | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k

private def pos4 {α : Type*} (i j k l : α) : Fin 4 → α
  | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k | ⟨3, _⟩ => l

private lemma strictMono_fin3_iff {α : Type*} [Preorder α] (f : Fin 3 → α) :
    StrictMono f ↔ f 0 < f 1 ∧ f 1 < f 2 := by
  rw [Fin.strictMono_iff_lt_succ]
  exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma strictMono_fin4_iff {α : Type*} [Preorder α] (f : Fin 4 → α) :
    StrictMono f ↔ f 0 < f 1 ∧ f 1 < f 2 ∧ f 2 < f 3 := by
  rw [Fin.strictMono_iff_lt_succ]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma containsVincular_of_size_eq {m n : ℕ} {vp : VincularPattern} (hsz : vp.pat.size = m)
    (σ : Perm (Fin n)) :
    ContainsVincular vp σ ↔
      ∃ e : Fin m ↪o Fin n,
        (∀ i : Fin m, ∀ hi : i.val ∈ vp.bonds,
          (e ⟨i.val + 1, hsz ▸ vp.bonds_lt i.val hi⟩).val = (e i).val + 1) ∧
        StrictMono (fun x : Fin m ↦ σ (e ((vp.pat.perm.symm (x.cast hsz.symm)).cast hsz))) := by
  cases vp with | mk pat bonds hlt => cases pat with | mk sz hpos p =>
    dsimp only at hsz; subst hsz; rw [containsVincular_def]
    refine exists_congr fun e ↦ and_congr Iff.rfl ?_; rw [isOrderIsomorphic_def]
    refine ⟨fun h x y hxy ↦ (h (p.symm x) (p.symm y)).mpr ?_, fun hsm a b ↦ ?_⟩
    · simpa only [Equiv.apply_symm_apply] using hxy
    · simpa only [Fin.cast_refl, id_eq, Function.comp_apply, Equiv.symm_apply_apply] using
        hsm.lt_iff_lt (a := p a) (b := p b)

/-- Explicit index characterization of linear $\overline{12}3$-containment. -/
theorem containsVincular_patBar123_iff {n : ℕ} (σ : Perm (Fin n)) :
    ContainsVincular VincularPattern.patBar123 σ ↔
      ∃ i k : Fin n, ∃ h : i.val + 1 < n,
        (⟨i.val + 1, h⟩ : Fin n) < k ∧ σ i < σ ⟨i.val + 1, h⟩ ∧ σ ⟨i.val + 1, h⟩ < σ k := by
  rw [containsVincular_of_size_eq (m := 3) rfl σ]; constructor
  · rintro ⟨e, heb, hsm⟩
    have h01 : (e 1).val = (e 0).val + 1 := heb 0 (by simp)
    have hlt1 : (e 0).val + 1 < n := h01 ▸ (e 1).isLt
    have he1 : e 1 = ⟨(e 0).val + 1, hlt1⟩ := Fin.ext h01
    rw [strictMono_fin3_iff] at hsm
    exact ⟨e 0, e 2, hlt1, he1 ▸ e.strictMono (by decide : (1 : Fin 3) < 2),
      he1 ▸ hsm.1, he1 ▸ hsm.2⟩
  · rintro ⟨i, k, h, hjk, hij', hjk'⟩
    let j : Fin n := ⟨i.val + 1, h⟩
    have hsm_pos : StrictMono (pos3 i j k) :=
      (strictMono_fin3_iff _).mpr ⟨Fin.lt_def.mpr (by simp [pos3, j]), hjk⟩
    refine ⟨OrderEmbedding.ofStrictMono (pos3 i j k) hsm_pos,
      fun idx hidx ↦ ?_, (strictMono_fin3_iff _).mpr ⟨hij', hjk'⟩⟩
    simp only [VincularPattern.bonds_patBar123, Finset.mem_singleton] at hidx
    have h0 : idx = 0 := Fin.ext hidx; subst h0; rfl

/-- Explicit index characterization of linear $\overline{12}3$-avoidance. -/
theorem avoidsVincular_patBar123_iff {n : ℕ} (σ : Perm (Fin n)) :
    AvoidsVincular VincularPattern.patBar123 σ ↔
      ∀ (i k : Fin n) (h : i.val + 1 < n),
        (⟨i.val + 1, h⟩ : Fin n) < k → ¬ (σ i < σ ⟨i.val + 1, h⟩ ∧ σ ⟨i.val + 1, h⟩ < σ k) := by
  rw [avoidsVincular_iff_not_containsVincular, containsVincular_patBar123_iff]
  exact ⟨fun h i k hi hjk hp ↦ h ⟨i, k, hi, hjk, hp⟩,
    fun h ⟨i, k, hi, hjk, hp⟩ ↦ h i k hi hjk hp⟩

/-- Explicit index characterization of linear $1\overline{23}$-containment. -/
theorem containsVincular_pat1Bar23_iff {n : ℕ} (σ : Perm (Fin n)) :
    ContainsVincular VincularPattern.pat1Bar23 σ ↔
      ∃ i j : Fin n, ∃ h : j.val + 1 < n,
        i < j ∧ σ i < σ j ∧ σ j < σ ⟨j.val + 1, h⟩ := by
  rw [containsVincular_of_size_eq (m := 3) rfl σ]; constructor
  · rintro ⟨e, heb, hsm⟩
    have h12 : (e 2).val = (e 1).val + 1 := heb 1 (by simp)
    have hlt2 : (e 1).val + 1 < n := h12 ▸ (e 2).isLt
    have he2 : e 2 = ⟨(e 1).val + 1, hlt2⟩ := Fin.ext h12
    rw [strictMono_fin3_iff] at hsm
    exact ⟨e 0, e 1, hlt2, e.strictMono (by decide : (0 : Fin 3) < 1), hsm.1, he2 ▸ hsm.2⟩
  · rintro ⟨i, j, h, hij, hij', hjk'⟩
    let k : Fin n := ⟨j.val + 1, h⟩
    have hsm_pos : StrictMono (pos3 i j k) :=
      (strictMono_fin3_iff _).mpr ⟨hij, Fin.lt_def.mpr (by simp [pos3, k])⟩
    refine ⟨OrderEmbedding.ofStrictMono (pos3 i j k) hsm_pos,
      fun idx hidx ↦ ?_, (strictMono_fin3_iff _).mpr ⟨hij', hjk'⟩⟩
    simp only [VincularPattern.bonds_pat1Bar23, Finset.mem_singleton] at hidx
    have h1 : idx = 1 := Fin.ext hidx; subst h1; rfl

/-- Explicit index characterization of linear $1\overline{23}$-avoidance. -/
theorem avoidsVincular_pat1Bar23_iff {n : ℕ} (σ : Perm (Fin n)) :
    AvoidsVincular VincularPattern.pat1Bar23 σ ↔
      ∀ (i j : Fin n) (h : j.val + 1 < n),
        i < j → ¬ (σ i < σ j ∧ σ j < σ ⟨j.val + 1, h⟩) := by
  rw [avoidsVincular_iff_not_containsVincular, containsVincular_pat1Bar23_iff]
  exact ⟨fun h i j hj hij hp ↦ h ⟨i, j, hj, hij, hp⟩,
    fun h ⟨i, j, hj, hij, hp⟩ ↦ h i j hj hij hp⟩

/-- Explicit index characterization of linear $\overline{23}41$-containment. -/
theorem containsVincular_patBar2341_iff {n : ℕ} (σ : Perm (Fin n)) :
    ContainsVincular VincularPattern.patBar2341 σ ↔
      ∃ i k l : Fin n, ∃ h : i.val + 1 < n,
        (⟨i.val + 1, h⟩ : Fin n) < k ∧ k < l ∧
          σ l < σ i ∧ σ i < σ ⟨i.val + 1, h⟩ ∧ σ ⟨i.val + 1, h⟩ < σ k := by
  rw [containsVincular_of_size_eq (m := 4) rfl σ]; constructor
  · rintro ⟨e, heb, hsm⟩
    have h01 : (e 1).val = (e 0).val + 1 := heb 0 (by simp)
    have hlt1 : (e 0).val + 1 < n := h01 ▸ (e 1).isLt
    have he1 : e 1 = ⟨(e 0).val + 1, hlt1⟩ := Fin.ext h01
    rw [strictMono_fin4_iff] at hsm
    change σ (e 3) < σ (e 0) ∧ σ (e 0) < σ (e 1) ∧ σ (e 1) < σ (e 2) at hsm
    exact ⟨e 0, e 2, e 3, hlt1, he1 ▸ e.strictMono (by decide : (1 : Fin 4) < 2),
      e.strictMono (by decide : (2 : Fin 4) < 3), hsm.1, he1 ▸ hsm.2.1, he1 ▸ hsm.2.2⟩
  · rintro ⟨i, k, l, h, hjk, hkl, hli, hij', hjk'⟩
    let j : Fin n := ⟨i.val + 1, h⟩
    have hsm_pos : StrictMono (pos4 i j k l) :=
      (strictMono_fin4_iff _).mpr ⟨Fin.lt_def.mpr (by simp [pos4, j]), hjk, hkl⟩
    refine ⟨OrderEmbedding.ofStrictMono (pos4 i j k l) hsm_pos, fun idx hidx ↦ ?_, ?_⟩
    · simp only [VincularPattern.bonds_patBar2341, Finset.mem_singleton] at hidx
      have h0 : idx = 0 := Fin.ext hidx; subst h0; rfl
    · rw [strictMono_fin4_iff]; exact ⟨hli, hij', hjk'⟩

/-- Explicit index characterization of linear $\overline{23}41$-avoidance. -/
theorem avoidsVincular_patBar2341_iff {n : ℕ} (σ : Perm (Fin n)) :
    AvoidsVincular VincularPattern.patBar2341 σ ↔
      ∀ (i k l : Fin n) (h : i.val + 1 < n),
        (⟨i.val + 1, h⟩ : Fin n) < k → k < l →
          ¬ (σ l < σ i ∧ σ i < σ ⟨i.val + 1, h⟩ ∧ σ ⟨i.val + 1, h⟩ < σ k) := by
  rw [avoidsVincular_iff_not_containsVincular, containsVincular_patBar2341_iff]
  exact ⟨fun h i k l hi hjk hkl hp ↦ h ⟨i, k, l, hi, hjk, hkl, hp⟩,
    fun h ⟨i, k, l, hi, hjk, hkl, hp⟩ ↦ h i k l hi hjk hkl hp⟩

/-- Explicit index characterization of linear $41\overline{23}$-containment. -/
theorem containsVincular_pat41Bar23_iff {n : ℕ} (σ : Perm (Fin n)) :
    ContainsVincular VincularPattern.pat41Bar23 σ ↔
      ∃ i j k : Fin n, ∃ h : k.val + 1 < n,
        i < j ∧ j < k ∧
          σ j < σ k ∧ σ k < σ ⟨k.val + 1, h⟩ ∧ σ ⟨k.val + 1, h⟩ < σ i := by
  rw [containsVincular_of_size_eq (m := 4) rfl σ]; constructor
  · rintro ⟨e, heb, hsm⟩
    have h23 : (e 3).val = (e 2).val + 1 := heb 2 (by simp)
    have hlt3 : (e 2).val + 1 < n := h23 ▸ (e 3).isLt
    have he3 : e 3 = ⟨(e 2).val + 1, hlt3⟩ := Fin.ext h23
    rw [strictMono_fin4_iff] at hsm
    change σ (e 1) < σ (e 2) ∧ σ (e 2) < σ (e 3) ∧ σ (e 3) < σ (e 0) at hsm
    exact ⟨e 0, e 1, e 2, hlt3, e.strictMono (by decide : (0 : Fin 4) < 1),
      e.strictMono (by decide : (1 : Fin 4) < 2), hsm.1, he3 ▸ hsm.2.1, he3 ▸ hsm.2.2⟩
  · rintro ⟨i, j, k, h, hij, hjk, hjk', hkl', hli'⟩
    let l : Fin n := ⟨k.val + 1, h⟩
    have hsm_pos : StrictMono (pos4 i j k l) :=
      (strictMono_fin4_iff _).mpr ⟨hij, hjk, Fin.lt_def.mpr (by simp [pos4, l])⟩
    refine ⟨OrderEmbedding.ofStrictMono (pos4 i j k l) hsm_pos, fun idx hidx ↦ ?_, ?_⟩
    · simp only [VincularPattern.bonds_pat41Bar23, Finset.mem_singleton] at hidx
      have h2 : idx = 2 := Fin.ext hidx; subst h2; rfl
    · rw [strictMono_fin4_iff]; exact ⟨hjk', hkl', hli'⟩

/-- Explicit index characterization of linear $41\overline{23}$-avoidance. -/
theorem avoidsVincular_pat41Bar23_iff {n : ℕ} (σ : Perm (Fin n)) :
    AvoidsVincular VincularPattern.pat41Bar23 σ ↔
      ∀ (i j k : Fin n) (h : k.val + 1 < n),
        i < j → j < k →
          ¬ (σ j < σ k ∧ σ k < σ ⟨k.val + 1, h⟩ ∧ σ ⟨k.val + 1, h⟩ < σ i) := by
  rw [avoidsVincular_iff_not_containsVincular, containsVincular_pat41Bar23_iff]
  exact ⟨fun h i j k hk hij hjk hp ↦ h ⟨i, j, k, hk, hij, hjk, hp⟩,
    fun h ⟨i, j, k, hk, hij, hjk, hp⟩ ↦ h i j k hk hij hjk hp⟩

/-- Every occurrence of $41\overline{23}$ contains $1\overline{23}$ on its last three indices. -/
theorem ContainsVincular.containsVincular_pat1Bar23_of_pat41Bar23 {n : ℕ} {σ : Perm (Fin n)}
    (h : ContainsVincular VincularPattern.pat41Bar23 σ) :
    ContainsVincular VincularPattern.pat1Bar23 σ := by
  rcases (containsVincular_pat41Bar23_iff σ).mp h with ⟨_, j, k, hk, _, hjk, hjk', hkl', _⟩
  exact (containsVincular_pat1Bar23_iff σ).mpr ⟨j, k, hk, hjk, hjk', hkl'⟩

/-- Every permutation avoiding $1\overline{23}$ also avoids $41\overline{23}$. -/
theorem AvoidsVincular.avoidsVincular_pat41Bar23_of_pat1Bar23 {n : ℕ} {σ : Perm (Fin n)}
    (h : AvoidsVincular VincularPattern.pat1Bar23 σ) :
    AvoidsVincular VincularPattern.pat41Bar23 σ :=
  fun hc ↦ h hc.containsVincular_pat1Bar23_of_pat41Bar23

/-- Every occurrence of $\overline{23}41$ contains $\overline{12}3$ on its first three indices. -/
theorem ContainsVincular.containsVincular_patBar123_of_patBar2341 {n : ℕ} {σ : Perm (Fin n)}
    (h : ContainsVincular VincularPattern.patBar2341 σ) :
    ContainsVincular VincularPattern.patBar123 σ := by
  rcases (containsVincular_patBar2341_iff σ).mp h with ⟨i, k, _, hi, hjk, _, _, hij', hjk'⟩
  exact (containsVincular_patBar123_iff σ).mpr ⟨i, k, hi, hjk, hij', hjk'⟩

/-- Every permutation avoiding $\overline{12}3$ also avoids $\overline{23}41$. -/
theorem AvoidsVincular.avoidsVincular_patBar2341_of_patBar123 {n : ℕ} {σ : Perm (Fin n)}
    (h : AvoidsVincular VincularPattern.patBar123 σ) :
    AvoidsVincular VincularPattern.patBar2341 σ :=
  fun hc ↦ h hc.containsVincular_patBar123_of_patBar2341

end NamedVincularCharacterizations

section CyclicShift

/-- Shift positions of `σ : Perm (Fin n)` cyclically by `k` steps (`i ↦ σ ((i + k) mod n)` for
`0 < n`, identity on `Fin 0`), defined as `σ * finRotate n ^ k`. -/
@[expose] def cyclicShift {n : ℕ} (k : ℕ) (σ : Perm (Fin n)) : Perm (Fin n) := σ * finRotate n ^ k

theorem cyclicShift_def {n : ℕ} (k : ℕ) (σ : Perm (Fin n)) :
    cyclicShift k σ = σ * finRotate n ^ k := rfl

private lemma finRotate_pow_apply {n : ℕ} (k : ℕ) (i : Fin n) :
    (finRotate n ^ k) i = ⟨(i.val + k) % n, Nat.mod_lt _ i.pos⟩ := by
  induction k generalizing i with
  | zero => ext; simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ, Perm.mul_apply, ih (finRotate n i)]
    have hrot : (finRotate n i).val = (i.val + 1) % n := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
      rw [finRotate_apply, Fin.val_add_one]
      split_ifs with hlast
      · subst hlast; simp
      · exact (Nat.mod_eq_of_lt (Nat.succ_lt_succ (Fin.val_lt_last hlast))).symm
    ext; simp only [hrot, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 k]

@[simp, grind =]
theorem cyclicShift_apply {n : ℕ} (k : ℕ) (σ : Perm (Fin n)) (i : Fin n) :
    cyclicShift k σ i = σ ⟨(i.val + k) % n, Nat.mod_lt _ i.pos⟩ := by
  rw [cyclicShift_def, Perm.mul_apply, finRotate_pow_apply]

theorem val_cyclicShift_apply {n : ℕ} (k : ℕ) (σ : Perm (Fin n)) (i : Fin n) :
    (cyclicShift k σ i).val = (σ ⟨(i.val + k) % n, Nat.mod_lt _ i.pos⟩).val :=
  congrArg Fin.val (cyclicShift_apply k σ i)

@[simp, grind =] theorem cyclicShift_zero {n : ℕ} (σ : Perm (Fin n)) : cyclicShift 0 σ = σ := by
  simp [cyclicShift_def]

/-- Sequential cyclic shifts add their shift amounts. -/
theorem cyclicShift_add {n : ℕ} (a b : ℕ) (σ : Perm (Fin n)) :
    cyclicShift b (cyclicShift a σ) = cyclicShift (a + b) σ := by
  rw [cyclicShift_def, cyclicShift_def, cyclicShift_def, mul_assoc, ← pow_add]

/-- Shifting a permutation of `Fin n` by its full length `n` returns the original permutation. -/
@[simp, grind =]
theorem cyclicShift_self_length {n : ℕ} (σ : Perm (Fin n)) : cyclicShift n σ = σ := by
  ext i; simp [Nat.mod_eq_of_lt i.isLt]

/-- Reducing the shift index modulo `n` leaves `cyclicShift` unchanged. -/
theorem cyclicShift_mod {n : ℕ} (k : ℕ) (σ : Perm (Fin n)) :
    cyclicShift (k % n) σ = cyclicShift k σ := by
  ext i; simp [Nat.add_mod_mod]

private lemma exists_lt_max_cyclicShift_iff {n : ℕ} (σ τ : Perm (Fin n)) :
    (∃ k < max n 1, cyclicShift k σ = τ) ↔ ∃ k : ℕ, cyclicShift k σ = τ := by
  refine ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, ?_⟩
  rintro ⟨k, rfl⟩; rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by decide, Subsingleton.elim _ _⟩
  · exact ⟨k % n, (Nat.mod_lt k hn).trans_le (le_max_left n 1), cyclicShift_mod k σ⟩

/-- Setoid on `Perm (Fin n)` identifying permutations differing by a cyclic position shift. -/
@[expose] def cyclicShiftSetoid (n : ℕ) : Setoid (Perm (Fin n)) where
  r σ τ := ∃ k < max n 1, cyclicShift k σ = τ
  iseqv :=
    { refl := fun σ ↦ ⟨0, by omega, cyclicShift_zero σ⟩
      symm := fun {σ τ} ⟨k, hk, hστ⟩ ↦ by
        rw [exists_lt_max_cyclicShift_iff]; refine ⟨max n 1 - k, ?_⟩
        rw [← hστ, cyclicShift_add, show k + (max n 1 - k) = max n 1 by omega]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · exact Subsingleton.elim _ _
        · rw [max_eq_left hn]; exact cyclicShift_self_length σ
      trans := fun {σ _ _} h1 h2 ↦ by
        rw [exists_lt_max_cyclicShift_iff] at h1 h2 ⊢
        rcases h1 with ⟨a, rfl⟩; rcases h2 with ⟨b, rfl⟩
        exact ⟨a + b, (cyclicShift_add a b σ).symm⟩ }

theorem cyclicShiftSetoid_rel_iff {n : ℕ} {σ τ : Perm (Fin n)} :
    (cyclicShiftSetoid n).r σ τ ↔ ∃ k < max n 1, cyclicShift k σ = τ := Iff.rfl

/-- Bounded (`k < max n 1`) and unbounded (`k : ℕ`) shift equivalence coincide. -/
theorem cyclicShiftSetoid_rel_iff_exists {n : ℕ} {σ τ : Perm (Fin n)} :
    (cyclicShiftSetoid n).r σ τ ↔ ∃ k : ℕ, cyclicShift k σ = τ :=
  exists_lt_max_cyclicShift_iff σ τ

/-- Computable decidability of the cyclic-shift equivalence relation on `Perm (Fin n)`. -/
instance instDecidableRelCyclicShiftSetoid (n : ℕ) :
    DecidableRel (cyclicShiftSetoid n).r := fun σ τ ↦
  inferInstanceAs (Decidable (∃ k < max n 1, cyclicShift k σ = τ))

end CyclicShift

end Equiv.Perm

/-- Circular permutations of length `n`, defined as the quotient of `Perm (Fin n)` by cyclic
position shifts (`Equiv.Perm.cyclicShiftSetoid n`). -/
@[expose] def CircularPerm (n : ℕ) : Type := Quotient (Equiv.Perm.cyclicShiftSetoid n)

namespace CircularPerm

open _root_.Equiv (Perm)
open _root_.Equiv.Perm

section Core

/-- Quotient projection sending `σ : Perm (Fin n)` to `[σ] : CircularPerm n`. -/
@[expose] def mk {n : ℕ} (σ : Perm (Fin n)) : CircularPerm n :=
  Quotient.mk (Equiv.Perm.cyclicShiftSetoid n) σ

/-- Induction principle for `CircularPerm n`. -/
theorem ind {n : ℕ} {motive : CircularPerm n → Prop} (h : ∀ σ, motive (mk σ))
    (c : CircularPerm n) : motive c := Quotient.ind h c

/-- Computable `DecidableEq` instance on `CircularPerm n`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (CircularPerm n) :=
  @Quotient.decidableEq _ (Equiv.Perm.cyclicShiftSetoid n)
    (Equiv.Perm.instDecidableRelCyclicShiftSetoid n)

/-- Computable `Fintype` instance on `CircularPerm n`. -/
instance instFintype (n : ℕ) : Fintype (CircularPerm n) :=
  @Quotient.fintype _ _ (Equiv.Perm.cyclicShiftSetoid n)
    (Equiv.Perm.instDecidableRelCyclicShiftSetoid n)

/-- Canonical `Inhabited` instance on `CircularPerm n` given by `[1]`. -/
instance instInhabited (n : ℕ) : Inhabited (CircularPerm n) := ⟨mk 1⟩

/-- `CircularPerm 0` is a subsingleton. -/
instance instSubsingletonZero : Subsingleton (CircularPerm 0) :=
  ⟨Quotient.ind₂ fun _ _ ↦ Quotient.sound ⟨0, by decide, Subsingleton.elim _ _⟩⟩

/-- `CircularPerm 1` has a unique element `[1]`. -/
instance instUniqueOne : Unique (CircularPerm 1) where
  default := mk 1
  uniq := ind fun σ ↦ congrArg mk (Subsingleton.elim σ 1)

theorem mk_eq_mk_iff {n : ℕ} {σ τ : Perm (Fin n)} :
    mk σ = mk τ ↔ ∃ k < max n 1, Equiv.Perm.cyclicShift k σ = τ := Quotient.eq

theorem mk_eq_mk_iff_exists {n : ℕ} {σ τ : Perm (Fin n)} :
    mk σ = mk τ ↔ ∃ k : ℕ, Equiv.Perm.cyclicShift k σ = τ :=
  mk_eq_mk_iff.trans Equiv.Perm.cyclicShiftSetoid_rel_iff_exists

@[simp, grind =] theorem mk_cyclicShift {n : ℕ} (k : ℕ) (σ : Perm (Fin n)) :
    mk (Equiv.Perm.cyclicShift k σ) = mk σ := (mk_eq_mk_iff_exists.mpr ⟨k, rfl⟩).symm

end Core

section AnchorZero

private lemma eq_of_cyclicShift_of_apply_zero_eq {n : ℕ} {α β : Perm (Fin (n + 1))}
    (hα : α 0 = 0) (hβ : β 0 = 0) {k : ℕ} (hk : Equiv.Perm.cyclicShift k α = β) : α = β := by
  have h0 : Equiv.Perm.cyclicShift k α 0 = α 0 := by rw [hk, hβ, hα]
  rw [Equiv.Perm.cyclicShift_apply] at h0
  have hmod : k % (n + 1) = 0 := by simpa using congrArg Fin.val (α.injective h0)
  rw [← hk, ← Equiv.Perm.cyclicShift_mod, hmod, Equiv.Perm.cyclicShift_zero]

private lemma anchorZeroRaw_apply_zero {n : ℕ} (τ : Perm (Fin (n + 1))) :
    Equiv.Perm.cyclicShift (τ.symm 0).val τ 0 = 0 := by
  rw [Equiv.Perm.cyclicShift_apply]
  have hfin : (⟨((0 : Fin (n + 1)).val + (τ.symm 0).val) % (n + 1),
      Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) = τ.symm 0 :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (τ.symm 0).isLt])
  rw [hfin, τ.apply_symm_apply]

/-- The unique representative `σ : Perm (Fin (n + 1))` of `c : CircularPerm (n + 1)`
satisfying `σ 0 = 0`, given on `mk τ` by `Equiv.Perm.cyclicShift (τ.symm 0).val τ`. -/
@[expose] def anchorZeroRep {n : ℕ} (c : CircularPerm (n + 1)) : Perm (Fin (n + 1)) :=
  Quotient.lift (fun τ : Perm (Fin (n + 1)) ↦ Equiv.Perm.cyclicShift (τ.symm 0).val τ)
    (fun σ τ hστ ↦ by
      have hmk :
          mk (Equiv.Perm.cyclicShift (σ.symm 0).val σ) =
            mk (Equiv.Perm.cyclicShift (τ.symm 0).val τ) := by
        rw [mk_cyclicShift, mk_cyclicShift]; exact Quotient.sound hστ
      rcases mk_eq_mk_iff_exists.mp hmk with ⟨k, hk⟩
      exact eq_of_cyclicShift_of_apply_zero_eq
        (anchorZeroRaw_apply_zero σ) (anchorZeroRaw_apply_zero τ) hk) c

@[simp, grind =] theorem anchorZeroRep_mk {n : ℕ} (τ : Perm (Fin (n + 1))) :
    (mk τ).anchorZeroRep = Equiv.Perm.cyclicShift (τ.symm 0).val τ := rfl

/-- Projecting `c.anchorZeroRep` back to `CircularPerm (n + 1)` recovers `c`. -/
@[simp, grind =] theorem mk_anchorZeroRep {n : ℕ} (c : CircularPerm (n + 1)) :
    mk c.anchorZeroRep = c := by induction c using ind with | h τ => exact mk_cyclicShift _ τ

/-- The canonical representative `c.anchorZeroRep` fixes `0`. -/
@[simp, grind =] theorem anchorZeroRep_zero {n : ℕ} (c : CircularPerm (n + 1)) :
    c.anchorZeroRep 0 = 0 := by induction c using ind with | h τ => exact anchorZeroRaw_apply_zero τ

@[simp, grind =] theorem anchorZeroRep_symm_zero {n : ℕ} (c : CircularPerm (n + 1)) :
    c.anchorZeroRep.symm 0 = 0 :=
  (Equiv.symm_apply_eq c.anchorZeroRep).mpr c.anchorZeroRep_zero.symm

/-- If `σ : Perm (Fin (n + 1))` satisfies `σ 0 = 0`, then `(mk σ).anchorZeroRep = σ`. -/
theorem anchorZeroRep_eq_self_of_zero {n : ℕ} {σ : Perm (Fin (n + 1))} (h0 : σ 0 = 0) :
    (mk σ).anchorZeroRep = σ := by
  have hsymm : σ.symm 0 = 0 := (Equiv.symm_apply_eq σ).mpr h0.symm
  rw [anchorZeroRep_mk, hsymm, Fin.val_zero, Equiv.Perm.cyclicShift_zero]

/-- Uniqueness of `anchorZeroRep`: any representative `σ` of `c` with `σ 0 = 0` equals
`c.anchorZeroRep`. -/
theorem eq_anchorZeroRep_of_mk_eq {n : ℕ} {c : CircularPerm (n + 1)}
    {σ : Perm (Fin (n + 1))} (hmk : mk σ = c) (h0 : σ 0 = 0) :
    σ = c.anchorZeroRep := by
  subst hmk; exact (anchorZeroRep_eq_self_of_zero h0).symm

/-- For every `i : Fin n`, `c.anchorZeroRep i.succ` is nonzero. -/
theorem anchorZeroRep_succ_ne_zero {n : ℕ} (c : CircularPerm (n + 1)) (i : Fin n) :
    c.anchorZeroRep i.succ ≠ 0 := fun h ↦
  Fin.succ_ne_zero i (c.anchorZeroRep.injective (h.trans c.anchorZeroRep_zero.symm))

/-- Lift `π : Perm (Fin n)` to `Fin (n + 1)` via `0 ↦ 0` and `i.succ ↦ (π i).succ`. -/
@[expose] def anchorZeroLift {n : ℕ} (π : Perm (Fin n)) : Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun i ↦ (π i).succ)
  invFun := Fin.cases 0 (fun i ↦ (π.symm i).succ)
  left_inv x := Fin.cases rfl (fun _ ↦ by simp) x
  right_inv x := Fin.cases rfl (fun _ ↦ by simp) x

@[simp, grind =] theorem anchorZeroLift_zero {n : ℕ} (π : Perm (Fin n)) :
    anchorZeroLift π 0 = 0 := rfl

@[simp, grind =] theorem anchorZeroLift_succ {n : ℕ} (π : Perm (Fin n)) (i : Fin n) :
    anchorZeroLift π i.succ = (π i).succ := rfl

/-- Descend `c : CircularPerm (n + 1)` to `Perm (Fin n)` by deleting position `0` of
`c.anchorZeroRep` and decrementing remaining values by `1`. -/
@[expose] def anchorZeroDescend {n : ℕ} (c : CircularPerm (n + 1)) : Perm (Fin n) where
  toFun i := (c.anchorZeroRep i.succ).pred (c.anchorZeroRep_succ_ne_zero i)
  invFun j := (c.anchorZeroRep.symm j.succ).pred fun h ↦
    Fin.succ_ne_zero j ((Equiv.injective c.anchorZeroRep.symm)
      (h.trans c.anchorZeroRep_symm_zero.symm))
  left_inv _ := by simp
  right_inv _ := by simp

private lemma anchorZeroLift_anchorZeroDescend {n : ℕ} (c : CircularPerm (n + 1)) :
    anchorZeroLift (anchorZeroDescend c) = c.anchorZeroRep := by
  ext x; refine Fin.cases (congrArg Fin.val c.anchorZeroRep_zero.symm) (fun i ↦ ?_) x
  exact congrArg Fin.val (Fin.succ_pred (c.anchorZeroRep i.succ) (c.anchorZeroRep_succ_ne_zero i))

/-- Canonical bijection `CircularPerm (n + 1) ≃ Perm (Fin n)` obtained by anchoring `0` at
position `0`, deleting `0`, and decrementing remaining values by `1`. -/
@[expose] def anchorZeroEquiv (n : ℕ) : CircularPerm (n + 1) ≃ Perm (Fin n) where
  toFun := anchorZeroDescend
  invFun π := mk (anchorZeroLift π)
  left_inv c := by dsimp only; rw [anchorZeroLift_anchorZeroDescend, mk_anchorZeroRep]
  right_inv π := by
    have hrep := anchorZeroRep_eq_self_of_zero (anchorZeroLift_zero π)
    ext i; simp [anchorZeroDescend, hrep]

theorem anchorZeroEquiv_apply {n : ℕ} (c : CircularPerm (n + 1)) (i : Fin n) :
    anchorZeroEquiv n c i = (c.anchorZeroRep i.succ).pred (c.anchorZeroRep_succ_ne_zero i) := rfl

@[simp, grind =] theorem anchorZeroEquiv_symm_apply (n : ℕ) (π : Perm (Fin n)) :
    (anchorZeroEquiv n).symm π = mk (anchorZeroLift π) := rfl

@[simp, grind =] theorem succ_anchorZeroEquiv_apply {n : ℕ} (c : CircularPerm (n + 1)) (i : Fin n) :
    (anchorZeroEquiv n c i).succ = c.anchorZeroRep i.succ :=
  Fin.succ_pred (c.anchorZeroRep i.succ) (c.anchorZeroRep_succ_ne_zero i)

@[simp, grind =] theorem val_anchorZeroRep_succ {n : ℕ} (c : CircularPerm (n + 1)) (i : Fin n) :
    (c.anchorZeroRep i.succ).val = (anchorZeroEquiv n c i).val + 1 := by
  rw [← succ_anchorZeroEquiv_apply, Fin.val_succ]

@[simp, grind =] theorem anchorZeroEquiv_mk_anchorZeroLift (n : ℕ) (π : Perm (Fin n)) :
    anchorZeroEquiv n (mk (anchorZeroLift π)) = π := (anchorZeroEquiv n).right_inv π

/-- For `2 ≤ n`, the penultimate clockwise predecessor of `0` in `c.anchorZeroRep` equals
`(anchorZeroEquiv n c ⟨n - 2, _⟩).val + 1`. -/
theorem val_anchorZeroRep_sub_one {n : ℕ} (hn : 2 ≤ n) (c : CircularPerm (n + 1)) :
    (c.anchorZeroRep ⟨n - 1, by omega⟩).val =
      (anchorZeroEquiv n c ⟨n - 2, by omega⟩).val + 1 := by
  have hfin : (⟨n - 1, by omega⟩ : Fin (n + 1)) = (⟨n - 2, by omega⟩ : Fin n).succ :=
    Fin.ext (by simp; omega)
  rw [hfin, val_anchorZeroRep_succ]

/-- For `1 ≤ n`, the immediate clockwise predecessor of `0` in `c.anchorZeroRep` equals
`(anchorZeroEquiv n c ⟨n - 1, _⟩).val + 1`. -/
theorem val_anchorZeroRep_last {n : ℕ} (hn : 1 ≤ n) (c : CircularPerm (n + 1)) :
    (c.anchorZeroRep ⟨n, by omega⟩).val =
      (anchorZeroEquiv n c ⟨n - 1, by omega⟩).val + 1 := by
  have hfin : (⟨n, by omega⟩ : Fin (n + 1)) = (⟨n - 1, by omega⟩ : Fin n).succ :=
    Fin.ext (by simp; omega)
  rw [hfin, val_anchorZeroRep_succ]

/-- There are `n!` circular permutations of length `n + 1`. -/
theorem card_succ (n : ℕ) : Fintype.card (CircularPerm (n + 1)) = n.factorial := by
  rw [Fintype.card_congr (anchorZeroEquiv n), Fintype.card_perm, Fintype.card_fin]

/-- For `1 ≤ n`, there are `(n - 1)!` circular permutations of length `n`. -/
theorem card_of_pos {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (CircularPerm n) = (n - 1).factorial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact card_succ m

/-- `CircularPerm 0` has cardinality `1`. -/
theorem card_zero : Fintype.card (CircularPerm 0) = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨mk 1, fun c ↦ Subsingleton.elim c (mk 1)⟩

/-- `CircularPerm 1` has cardinality `1`. -/
theorem card_one : Fintype.card (CircularPerm 1) = 1 := card_succ 0

end AnchorZero

section CircularAvoidance

private lemma exists_cyclicShift_containsPattern_iff {n : ℕ} (τ : PatternPerm)
    (σ : Perm (Fin n)) :
    (∃ k < max n 1, (Equiv.Perm.cyclicShift k σ).ContainsPattern τ) ↔
      ∃ k : ℕ, (Equiv.Perm.cyclicShift k σ).ContainsPattern τ := by
  refine ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd hk (Equiv.Perm.not_containsPattern_zero _ τ)
  · exact ⟨k % n, (Nat.mod_lt k hn).trans_le (le_max_left n 1), by rwa [Equiv.Perm.cyclicShift_mod]⟩

private lemma exists_cyclicShift_containsVincular_iff {n : ℕ} (vp : VincularPattern)
    (σ : Perm (Fin n)) :
    (∃ k < max n 1, Equiv.Perm.ContainsVincular vp (Equiv.Perm.cyclicShift k σ)) ↔
      ∃ k : ℕ, Equiv.Perm.ContainsVincular vp (Equiv.Perm.cyclicShift k σ) := by
  refine ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd hk (Equiv.Perm.not_containsVincular_zero vp _)
  · exact ⟨k % n, (Nat.mod_lt k hn).trans_le (le_max_left n 1), by rwa [Equiv.Perm.cyclicShift_mod]⟩

/-- A circular permutation `c : CircularPerm n` contains `τ` when some cyclic shift contains `τ`. -/
@[expose] def ContainsPattern {n : ℕ} (τ : PatternPerm) (c : CircularPerm n) : Prop :=
  Quotient.lift
    (fun σ : Perm (Fin n) ↦ ∃ k < max n 1, (Equiv.Perm.cyclicShift k σ).ContainsPattern τ)
    (fun σ₁ σ₂ h12 ↦ propext <| by
      rw [exists_cyclicShift_containsPattern_iff, exists_cyclicShift_containsPattern_iff]
      refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
      · rcases (Equiv.Perm.cyclicShiftSetoid n).symm h12 with ⟨m, _, rfl⟩
        exact ⟨m + k, by rwa [← Equiv.Perm.cyclicShift_add]⟩
      · rcases h12 with ⟨m, _, rfl⟩
        exact ⟨m + k, by rwa [← Equiv.Perm.cyclicShift_add]⟩) c

/-- A circular permutation `c : CircularPerm n` avoids `τ` when no cyclic shift contains `τ`. -/
@[expose] def AvoidsPattern {n : ℕ} (τ : PatternPerm) (c : CircularPerm n) : Prop :=
  ¬ c.ContainsPattern τ

/-- A circular permutation `c : CircularPerm n` contains `vp` when some cyclic shift contains
`vp`. -/
@[expose] def ContainsVincular {n : ℕ} (vp : VincularPattern) (c : CircularPerm n) : Prop :=
  Quotient.lift
    (fun σ : Perm (Fin n) ↦
      ∃ k < max n 1, Equiv.Perm.ContainsVincular vp (Equiv.Perm.cyclicShift k σ))
    (fun σ₁ σ₂ h12 ↦ propext <| by
      rw [exists_cyclicShift_containsVincular_iff, exists_cyclicShift_containsVincular_iff]
      refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
      · rcases (Equiv.Perm.cyclicShiftSetoid n).symm h12 with ⟨m, _, rfl⟩
        exact ⟨m + k, by rwa [← Equiv.Perm.cyclicShift_add]⟩
      · rcases h12 with ⟨m, _, rfl⟩
        exact ⟨m + k, by rwa [← Equiv.Perm.cyclicShift_add]⟩) c

/-- A circular permutation `c : CircularPerm n` avoids `vp` when no cyclic shift contains `vp`. -/
@[expose] def AvoidsVincular {n : ℕ} (vp : VincularPattern) (c : CircularPerm n) : Prop :=
  ¬ c.ContainsVincular vp

theorem avoidsPattern_def {n : ℕ} (τ : PatternPerm) (c : CircularPerm n) :
    c.AvoidsPattern τ ↔ ¬ c.ContainsPattern τ := Iff.rfl

theorem avoidsVincular_def {n : ℕ} (vp : VincularPattern) (c : CircularPerm n) :
    c.AvoidsVincular vp ↔ ¬ c.ContainsVincular vp := Iff.rfl

@[simp, grind =]
theorem avoidsPattern_iff_not_containsPattern {n : ℕ} (τ : PatternPerm) (c : CircularPerm n) :
    c.AvoidsPattern τ ↔ ¬ c.ContainsPattern τ := Iff.rfl

@[simp, grind =]
theorem avoidsVincular_iff_not_containsVincular {n : ℕ} (vp : VincularPattern)
    (c : CircularPerm n) : c.AvoidsVincular vp ↔ ¬ c.ContainsVincular vp := Iff.rfl

/-- Computable decidability of `CircularPerm.ContainsPattern`. -/
instance instDecidableContainsPattern {n : ℕ} (τ : PatternPerm) (c : CircularPerm n) :
    Decidable (c.ContainsPattern τ) :=
  Quotient.recOnSubsingleton c fun σ ↦
    inferInstanceAs (Decidable (∃ k < max n 1, (Equiv.Perm.cyclicShift k σ).ContainsPattern τ))

/-- Computable decidability of `CircularPerm.AvoidsPattern`. -/
instance instDecidableAvoidsPattern {n : ℕ} (τ : PatternPerm) (c : CircularPerm n) :
    Decidable (c.AvoidsPattern τ) := inferInstanceAs (Decidable (¬ c.ContainsPattern τ))

/-- Computable decidability of `CircularPerm.ContainsVincular`. -/
instance instDecidableContainsVincular {n : ℕ} (vp : VincularPattern) (c : CircularPerm n) :
    Decidable (c.ContainsVincular vp) :=
  Quotient.recOnSubsingleton c fun σ ↦
    inferInstanceAs
      (Decidable (∃ k < max n 1, Equiv.Perm.ContainsVincular vp (Equiv.Perm.cyclicShift k σ)))

/-- Computable decidability of `CircularPerm.AvoidsVincular`. -/
instance instDecidableAvoidsVincular {n : ℕ} (vp : VincularPattern) (c : CircularPerm n) :
    Decidable (c.AvoidsVincular vp) := inferInstanceAs (Decidable (¬ c.ContainsVincular vp))

@[simp, grind =] theorem containsPattern_mk {n : ℕ} (τ : PatternPerm) (σ : Perm (Fin n)) :
    (mk σ).ContainsPattern τ ↔
      ∃ k < max n 1, (Equiv.Perm.cyclicShift k σ).ContainsPattern τ := Iff.rfl

theorem containsPattern_mk_iff_exists {n : ℕ} (τ : PatternPerm) (σ : Perm (Fin n)) :
    (mk σ).ContainsPattern τ ↔ ∃ k : ℕ, (Equiv.Perm.cyclicShift k σ).ContainsPattern τ :=
  exists_cyclicShift_containsPattern_iff τ σ

theorem avoidsPattern_mk {n : ℕ} (τ : PatternPerm) (σ : Perm (Fin n)) :
    (mk σ).AvoidsPattern τ ↔ ∀ k < max n 1, (Equiv.Perm.cyclicShift k σ).AvoidsPattern τ := by
  rw [avoidsPattern_iff_not_containsPattern, containsPattern_mk]; push Not; rfl

theorem avoidsPattern_mk_iff_forall {n : ℕ} (τ : PatternPerm) (σ : Perm (Fin n)) :
    (mk σ).AvoidsPattern τ ↔ ∀ k : ℕ, (Equiv.Perm.cyclicShift k σ).AvoidsPattern τ := by
  rw [avoidsPattern_iff_not_containsPattern, containsPattern_mk_iff_exists, not_exists]; rfl

@[simp, grind =] theorem containsVincular_mk {n : ℕ} (vp : VincularPattern)
    (σ : Perm (Fin n)) :
    (mk σ).ContainsVincular vp ↔
      ∃ k < max n 1, Equiv.Perm.ContainsVincular vp (Equiv.Perm.cyclicShift k σ) := Iff.rfl

theorem containsVincular_mk_iff_exists {n : ℕ} (vp : VincularPattern) (σ : Perm (Fin n)) :
    (mk σ).ContainsVincular vp ↔
      ∃ k : ℕ, Equiv.Perm.ContainsVincular vp (Equiv.Perm.cyclicShift k σ) :=
  exists_cyclicShift_containsVincular_iff vp σ

theorem avoidsVincular_mk {n : ℕ} (vp : VincularPattern) (σ : Perm (Fin n)) :
    (mk σ).AvoidsVincular vp ↔
      ∀ k < max n 1, Equiv.Perm.AvoidsVincular vp (Equiv.Perm.cyclicShift k σ) := by
  rw [avoidsVincular_iff_not_containsVincular, containsVincular_mk]; push Not; rfl

theorem avoidsVincular_mk_iff_forall {n : ℕ} (vp : VincularPattern) (σ : Perm (Fin n)) :
    (mk σ).AvoidsVincular vp ↔
      ∀ k : ℕ, Equiv.Perm.AvoidsVincular vp (Equiv.Perm.cyclicShift k σ) := by
  rw [avoidsVincular_iff_not_containsVincular, containsVincular_mk_iff_exists, not_exists]; rfl

theorem containsVincular_iff_anchorZeroRep {n : ℕ} (vp : VincularPattern)
    (c : CircularPerm (n + 1)) :
    c.ContainsVincular vp ↔
      ∃ k < n + 1, Equiv.Perm.ContainsVincular vp (Equiv.Perm.cyclicShift k c.anchorZeroRep) :=
  by
  conv_lhs => rw [← mk_anchorZeroRep c]
  rw [containsVincular_mk, max_eq_left (Nat.succ_pos n)]

theorem avoidsVincular_iff_anchorZeroRep {n : ℕ} (vp : VincularPattern)
    (c : CircularPerm (n + 1)) :
    c.AvoidsVincular vp ↔
      ∀ k < n + 1, Equiv.Perm.AvoidsVincular vp (Equiv.Perm.cyclicShift k c.anchorZeroRep) := by
  rw [avoidsVincular_iff_not_containsVincular, containsVincular_iff_anchorZeroRep]; push Not; rfl

@[simp, grind =]
theorem containsVincular_classical_iff {n : ℕ} (τ : PatternPerm) (c : CircularPerm n) :
    c.ContainsVincular (VincularPattern.classical τ) ↔ c.ContainsPattern τ := by
  induction c using ind with | h σ => simp

theorem avoidsVincular_classical_iff {n : ℕ} (τ : PatternPerm) (c : CircularPerm n) :
    c.AvoidsVincular (VincularPattern.classical τ) ↔ c.AvoidsPattern τ := by
  rw [avoidsVincular_iff_not_containsVincular, containsVincular_classical_iff,
    avoidsPattern_iff_not_containsPattern]

/-- Circular vincular containment implies circular classical containment of `vp.pat`. -/
theorem ContainsVincular.containsPattern {n : ℕ} {vp : VincularPattern} {c : CircularPerm n}
    (h : c.ContainsVincular vp) : c.ContainsPattern vp.pat := by
  induction c using ind with | h σ =>
    rcases (containsVincular_mk vp σ).mp h with ⟨k, hk, hlin⟩
    exact (containsPattern_mk vp.pat σ).mpr ⟨k, hk, hlin.containsPattern⟩

/-- Circular classical avoidance implies circular vincular avoidance. -/
theorem AvoidsPattern.avoidsVincular {n : ℕ} {vp : VincularPattern} {c : CircularPerm n}
    (h : c.AvoidsPattern vp.pat) : c.AvoidsVincular vp := fun hc ↦ h hc.containsPattern

/-- Bond-monotonicity of circular vincular containment. -/
theorem containsVincular_of_bonds_subset {n : ℕ} {vp₁ vp₂ : VincularPattern}
    (hpat : vp₁.pat = vp₂.pat) (hbonds : vp₁.bonds ⊆ vp₂.bonds) {c : CircularPerm n}
    (h : c.ContainsVincular vp₂) : c.ContainsVincular vp₁ := by
  induction c using ind with | h σ =>
    rcases (containsVincular_mk vp₂ σ).mp h with ⟨k, hk, hlin⟩
    exact (containsVincular_mk vp₁ σ).mpr
      ⟨k, hk, Equiv.Perm.containsVincular_of_bonds_subset hpat hbonds hlin⟩

/-- Bond-monotonicity of circular vincular avoidance. -/
theorem avoidsVincular_of_bonds_subset {n : ℕ} {vp₁ vp₂ : VincularPattern}
    (hpat : vp₁.pat = vp₂.pat) (hbonds : vp₁.bonds ⊆ vp₂.bonds) {c : CircularPerm n}
    (h : c.AvoidsVincular vp₁) : c.AvoidsVincular vp₂ :=
  fun hc ↦ h (containsVincular_of_bonds_subset hpat hbonds hc)

/-- Every circular permutation of length `n < τ.size` avoids `τ` classically. -/
theorem avoidsPattern_of_lt_size {n : ℕ} {τ : PatternPerm} (c : CircularPerm n)
    (h : n < τ.size) : c.AvoidsPattern τ := by
  induction c using ind with
  | h σ => exact (avoidsPattern_mk τ σ).mpr fun _ _ ↦ Equiv.Perm.avoidsPattern_of_lt _ h

/-- Every circular permutation of length `n < vp.pat.size` avoids `vp`. -/
theorem avoidsVincular_of_lt_size {n : ℕ} {vp : VincularPattern} (c : CircularPerm n)
    (h : n < vp.pat.size) : c.AvoidsVincular vp := by
  induction c using ind with
  | h σ => exact (avoidsVincular_mk vp σ).mpr fun _ _ ↦ Equiv.Perm.avoidsVincular_of_lt_size _ h

/-- Every circular permutation avoiding $1\overline{23}$ also avoids $41\overline{23}$. -/
theorem AvoidsVincular.avoidsVincular_pat41Bar23_of_pat1Bar23 {n : ℕ} {c : CircularPerm n}
    (h : c.AvoidsVincular VincularPattern.pat1Bar23) :
    c.AvoidsVincular VincularPattern.pat41Bar23 := by
  induction c using ind with | h σ =>
    exact (avoidsVincular_mk _ σ).mpr fun k hk ↦
      Equiv.Perm.AvoidsVincular.avoidsVincular_pat41Bar23_of_pat1Bar23
        ((avoidsVincular_mk _ σ).mp h k hk)

/-- Every circular permutation avoiding $\overline{12}3$ also avoids $\overline{23}41$. -/
theorem AvoidsVincular.avoidsVincular_patBar2341_of_patBar123 {n : ℕ} {c : CircularPerm n}
    (h : c.AvoidsVincular VincularPattern.patBar123) :
    c.AvoidsVincular VincularPattern.patBar2341 := by
  induction c using ind with | h σ =>
    exact (avoidsVincular_mk _ σ).mpr fun k hk ↦
      Equiv.Perm.AvoidsVincular.avoidsVincular_patBar2341_of_patBar123
        ((avoidsVincular_mk _ σ).mp h k hk)

end CircularAvoidance

section MansourShattuck

private lemma anchorZeroRep_lt_iff {n : ℕ} (c : CircularPerm (n + 1)) (x y : Fin n) :
    c.anchorZeroRep x.succ < c.anchorZeroRep y.succ ↔
      anchorZeroEquiv n c x < anchorZeroEquiv n c y := by
  simp only [Fin.lt_def, val_anchorZeroRep_succ]; omega

private lemma mod_eq_sub {u N : ℕ} (h1 : N ≤ u) (h2 : u < N + N) : u % N = u - N := by
  conv_lhs => rw [show u = N + (u - N) by omega]
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private lemma val_cyclicShift_anchorZeroRep_of_mod_eq_succ {n : ℕ} (c : CircularPerm (n + 1))
    {s p : ℕ} (hp : p < n + 1) (x : Fin n) (hmod : (p + s) % (n + 1) = x.val + 1) :
    (Equiv.Perm.cyclicShift s c.anchorZeroRep ⟨p, hp⟩).val = (anchorZeroEquiv n c x).val + 1 := by
  rw [Equiv.Perm.cyclicShift_apply]
  have hf : (⟨(p + s) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) = x.succ :=
    Fin.ext hmod
  rw [hf, val_anchorZeroRep_succ]

/-- **Mansour–Shattuck containment equivalence**: a circular permutation `c : CircularPerm (n + 1)`
contains $\overline{23}41$ if and only if `anchorZeroEquiv n c` contains $\overline{12}3$ or
$41\overline{23}$. -/
theorem containsVincular_patBar2341_iff_anchorZeroEquiv {n : ℕ} (c : CircularPerm (n + 1)) :
    c.ContainsVincular VincularPattern.patBar2341 ↔
      Equiv.Perm.ContainsVincular VincularPattern.patBar123 (anchorZeroEquiv n c) ∨
        Equiv.Perm.ContainsVincular VincularPattern.pat41Bar23 (anchorZeroEquiv n c) := by
  constructor
  · intro hc
    rcases (containsVincular_iff_anchorZeroRep _ c).mp hc with ⟨s, hs, hlin⟩
    rcases (Equiv.Perm.containsVincular_patBar2341_iff
        (Equiv.Perm.cyclicShift s c.anchorZeroRep)).mp hlin with
      ⟨p₀, p₂, p₃, hp1, hp12, hp23, hv30, hv01, hv12⟩
    have hp12_v : p₀.val + 1 < p₂.val := hp12
    have _hp23_v : p₂.val < p₃.val := hp23
    have _hp3_lt : p₃.val < n + 1 := p₃.isLt
    have hN : 0 < n + 1 := Nat.succ_pos n
    simp only [Equiv.Perm.cyclicShift_apply] at hv30 hv01 hv12
    let q₀ : Fin (n + 1) := ⟨(p₀.val + s) % (n + 1), Nat.mod_lt _ hN⟩
    let q₁ : Fin (n + 1) := ⟨(p₀.val + 1 + s) % (n + 1), Nat.mod_lt _ hN⟩
    let q₂ : Fin (n + 1) := ⟨(p₂.val + s) % (n + 1), Nat.mod_lt _ hN⟩
    let q₃ : Fin (n + 1) := ⟨(p₃.val + s) % (n + 1), Nat.mod_lt _ hN⟩
    change c.anchorZeroRep q₃ < c.anchorZeroRep q₀ at hv30
    change c.anchorZeroRep q₀ < c.anchorZeroRep q₁ at hv01
    change c.anchorZeroRep q₁ < c.anchorZeroRep q₂ at hv12
    have hq_ne : ∀ q : Fin (n + 1), c.anchorZeroRep q₃ < c.anchorZeroRep q → q.val ≠ 0 := by
      intro q hlt h0; have hq : q = 0 := Fin.ext h0
      rw [hq, c.anchorZeroRep_zero] at hlt; exact Nat.not_lt_zero _ hlt
    have hq0_ne : (p₀.val + s) % (n + 1) ≠ 0 := hq_ne q₀ hv30
    have hq1_ne : (p₀.val + 1 + s) % (n + 1) ≠ 0 := hq_ne q₁ (hv30.trans hv01)
    have hq2_ne : (p₂.val + s) % (n + 1) ≠ 0 := hq_ne q₂ ((hv30.trans hv01).trans hv12)
    have hu1_ne : p₀.val + 1 + s ≠ n + 1 := fun h ↦ hq1_ne (by rw [h, Nat.mod_self])
    have mk_patBar123 : (p₀.val + 1 + s) % (n + 1) = (p₀.val + s) % (n + 1) + 1 →
        (p₀.val + 1 + s) % (n + 1) < (p₂.val + s) % (n + 1) →
        Equiv.Perm.ContainsVincular VincularPattern.patBar123 (anchorZeroEquiv n c) := by
      intro h01_eq h12_lt
      have hq2_lt : (p₂.val + s) % (n + 1) < n + 1 := Nat.mod_lt _ hN
      have hi_lt : (p₀.val + s) % (n + 1) - 1 < n := by omega
      have hi1_lt : ((p₀.val + s) % (n + 1) - 1) + 1 < n := by omega
      have hk_lt : (p₂.val + s) % (n + 1) - 1 < n := by omega
      have hq0_s : q₀ = (⟨(p₀.val + s) % (n + 1) - 1, hi_lt⟩ : Fin n).succ :=
        Fin.ext (by change (p₀.val + s) % (n + 1) = _; simp only [Fin.val_succ]; omega)
      have hq1_s : q₁ = (⟨((p₀.val + s) % (n + 1) - 1) + 1, hi1_lt⟩ : Fin n).succ :=
        Fin.ext (by change (p₀.val + 1 + s) % (n + 1) = _; simp only [Fin.val_succ]; omega)
      have hq2_s : q₂ = (⟨(p₂.val + s) % (n + 1) - 1, hk_lt⟩ : Fin n).succ :=
        Fin.ext (by change (p₂.val + s) % (n + 1) = _; simp only [Fin.val_succ]; omega)
      rw [hq0_s, hq1_s, anchorZeroRep_lt_iff] at hv01
      rw [hq1_s, hq2_s, anchorZeroRep_lt_iff] at hv12
      exact (Equiv.Perm.containsVincular_patBar123_iff _).mpr
        ⟨⟨_, hi_lt⟩, ⟨_, hk_lt⟩, hi1_lt, Fin.lt_def.mpr (by dsimp only; omega), hv01, hv12⟩
    by_cases hu2 : p₂.val + s < n + 1
    · left; refine mk_patBar123 ?_ ?_
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hu2]; omega
    · by_cases hu0 : n + 1 ≤ p₀.val + s
      · left; refine mk_patBar123 ?_ ?_
        · rw [mod_eq_sub (by omega) (by omega), mod_eq_sub hu0 (by omega)]; omega
        · rw [mod_eq_sub (by omega) (by omega), mod_eq_sub (by omega) (by omega)]; omega
      · right
        have hm0 : (p₀.val + s) % (n + 1) = p₀.val + s := Nat.mod_eq_of_lt (by omega)
        have hm1 : (p₀.val + 1 + s) % (n + 1) = p₀.val + 1 + s := Nat.mod_eq_of_lt (by omega)
        have hm2 : (p₂.val + s) % (n + 1) = p₂.val + s - (n + 1) := mod_eq_sub (by omega) (by omega)
        have hm3 : (p₃.val + s) % (n + 1) = p₃.val + s - (n + 1) := mod_eq_sub (by omega) (by omega)
        have hm2_ne : p₂.val + s - (n + 1) ≠ 0 := hm2 ▸ hq2_ne
        have hq0_ne' : p₀.val + s ≠ 0 := hm0 ▸ hq0_ne
        have hi_lt : p₂.val + s - (n + 1) - 1 < n := by omega
        have hj_lt : p₃.val + s - (n + 1) - 1 < n := by omega
        have hk_lt : p₀.val + s - 1 < n := by omega
        have hk1_lt : (p₀.val + s - 1) + 1 < n := by omega
        have hq2_s : q₂ = (⟨p₂.val + s - (n + 1) - 1, hi_lt⟩ : Fin n).succ :=
          Fin.ext (by change (p₂.val + s) % (n + 1) = _; simp only [Fin.val_succ]; omega)
        have hq3_s : q₃ = (⟨p₃.val + s - (n + 1) - 1, hj_lt⟩ : Fin n).succ :=
          Fin.ext (by change (p₃.val + s) % (n + 1) = _; simp only [Fin.val_succ]; omega)
        have hq0_s : q₀ = (⟨p₀.val + s - 1, hk_lt⟩ : Fin n).succ :=
          Fin.ext (by change (p₀.val + s) % (n + 1) = _; simp only [Fin.val_succ]; omega)
        have hq1_s : q₁ = (⟨(p₀.val + s - 1) + 1, hk1_lt⟩ : Fin n).succ :=
          Fin.ext (by change (p₀.val + 1 + s) % (n + 1) = _; simp only [Fin.val_succ]; omega)
        rw [hq3_s, hq0_s, anchorZeroRep_lt_iff] at hv30
        rw [hq0_s, hq1_s, anchorZeroRep_lt_iff] at hv01
        rw [hq1_s, hq2_s, anchorZeroRep_lt_iff] at hv12
        exact (Equiv.Perm.containsVincular_pat41Bar23_iff _).mpr
          ⟨⟨_, hi_lt⟩, ⟨_, hj_lt⟩, ⟨_, hk_lt⟩, hk1_lt,
            Fin.lt_def.mpr (by dsimp only; omega), Fin.lt_def.mpr (by dsimp only; omega),
            hv30, hv01, hv12⟩
  · rintro (h12_3 | h41_23)
    · rcases (Equiv.Perm.containsVincular_patBar123_iff (anchorZeroEquiv n c)).mp h12_3 with
        ⟨i, k, hi1, hik, hπi, hπk⟩
      have _hi_lt : i.val < n := i.isLt
      have hk_lt : k.val < n := k.isLt
      have hik_v : i.val + 1 < k.val := hik
      refine (containsVincular_iff_anchorZeroRep _ c).mpr ⟨1, by omega, ?_⟩
      refine (Equiv.Perm.containsVincular_patBar2341_iff _).mpr
        ⟨⟨i.val, by omega⟩, ⟨k.val, by omega⟩, ⟨n, by omega⟩, by dsimp only; omega,
          Fin.lt_def.mpr hik_v, Fin.lt_def.mpr hk_lt, ?_, ?_, ?_⟩
      · rw [Fin.lt_def, val_cyclicShift_anchorZeroRep_of_mod_eq_succ c (by omega) i
          (Nat.mod_eq_of_lt (by omega)), Equiv.Perm.cyclicShift_apply]
        have hf : (⟨(n + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) = 0 :=
          Fin.ext (Nat.mod_self (n + 1))
        rw [hf, c.anchorZeroRep_zero, Fin.val_zero]; omega
      · rw [Fin.lt_def,
          val_cyclicShift_anchorZeroRep_of_mod_eq_succ c (by omega) i
            (Nat.mod_eq_of_lt (by omega)),
          val_cyclicShift_anchorZeroRep_of_mod_eq_succ c (by omega) ⟨i.val + 1, hi1⟩
            (Nat.mod_eq_of_lt (by omega))]
        exact Nat.add_lt_add_right hπi 1
      · rw [Fin.lt_def,
          val_cyclicShift_anchorZeroRep_of_mod_eq_succ c (by omega) ⟨i.val + 1, hi1⟩
            (Nat.mod_eq_of_lt (by omega)),
          val_cyclicShift_anchorZeroRep_of_mod_eq_succ c (by omega) k
            (Nat.mod_eq_of_lt (by omega))]
        exact Nat.add_lt_add_right hπk 1
    · rcases (Equiv.Perm.containsVincular_pat41Bar23_iff (anchorZeroEquiv n c)).mp h41_23 with
        ⟨i, j, k, hk1, hij, hjk, hπjk, hπkl, hπli⟩
      have _hi_lt : i.val < n := i.isLt
      have _hj_lt : j.val < n := j.isLt
      have _hk_lt : k.val < n := k.isLt
      have _hij_v : i.val < j.val := hij
      have _hjk_v : j.val < k.val := hjk
      refine (containsVincular_iff_anchorZeroRep _ c).mpr ⟨k.val + 1, by omega, ?_⟩
      refine (Equiv.Perm.containsVincular_patBar2341_iff _).mpr
        ⟨⟨0, by omega⟩, ⟨n - k.val + i.val + 1, by omega⟩, ⟨n - k.val + j.val + 1, by omega⟩,
          by dsimp only; omega, Fin.lt_def.mpr (by dsimp only; omega),
          Fin.lt_def.mpr (by dsimp only; omega), ?_, ?_, ?_⟩
      · rw [Fin.lt_def,
          val_cyclicShift_anchorZeroRep_of_mod_eq_succ c (by omega) j
            (by rw [mod_eq_sub (by omega) (by omega)]; omega),
          val_cyclicShift_anchorZeroRep_of_mod_eq_succ c (by omega) k
            (by rw [zero_add]; exact Nat.mod_eq_of_lt (by omega))]
        exact Nat.add_lt_add_right hπjk 1
      · rw [Fin.lt_def,
          val_cyclicShift_anchorZeroRep_of_mod_eq_succ (s := k.val + 1) (p := 0) c (by omega) k
            (by rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)),
          val_cyclicShift_anchorZeroRep_of_mod_eq_succ (s := k.val + 1)
            (p := (⟨0, by omega⟩ : Fin (n + 1)).val + 1) c (by dsimp only; omega) ⟨k.val + 1, hk1⟩
            (by change (0 + 1 + (k.val + 1)) % (n + 1) = (k.val + 1) + 1
                rw [Nat.mod_eq_of_lt (by omega)]; omega)]
        exact Nat.add_lt_add_right hπkl 1
      · rw [Fin.lt_def,
          val_cyclicShift_anchorZeroRep_of_mod_eq_succ (s := k.val + 1)
            (p := (⟨0, by omega⟩ : Fin (n + 1)).val + 1) c (by dsimp only; omega) ⟨k.val + 1, hk1⟩
            (by change (0 + 1 + (k.val + 1)) % (n + 1) = (k.val + 1) + 1
                rw [Nat.mod_eq_of_lt (by omega)]; omega),
          val_cyclicShift_anchorZeroRep_of_mod_eq_succ (s := k.val + 1)
            (p := n - k.val + i.val + 1) c (by omega) i
            (by rw [mod_eq_sub (by omega) (by omega)]; omega)]
        exact Nat.add_lt_add_right hπli 1

/-- **Mansour–Shattuck circular-to-linear avoidance equivalence**: for every `n : ℕ` and
`c : CircularPerm (n + 1)`, `c` avoids $\overline{23}41$ if and only if `anchorZeroEquiv n c`
avoids both $\overline{12}3$ and $41\overline{23}$. -/
theorem avoidsVincular_patBar2341_iff_anchorZeroEquiv {n : ℕ} (c : CircularPerm (n + 1)) :
    c.AvoidsVincular VincularPattern.patBar2341 ↔
      Equiv.Perm.AvoidsVincular VincularPattern.patBar123 (anchorZeroEquiv n c) ∧
        Equiv.Perm.AvoidsVincular VincularPattern.pat41Bar23 (anchorZeroEquiv n c) := by
  rw [avoidsVincular_iff_not_containsVincular,
    Equiv.Perm.avoidsVincular_iff_not_containsVincular,
    Equiv.Perm.avoidsVincular_iff_not_containsVincular,
    ← not_or, containsVincular_patBar2341_iff_anchorZeroEquiv]

/-- Restricted bijection between $\overline{23}41$-avoiding circular permutations of `Fin (n + 1)`
and $\{\overline{12}3, 41\overline{23}\}$-avoiding linear permutations of `Fin n`. -/
@[expose] def avoidsPatBar2341Equiv (n : ℕ) :
    {c : CircularPerm (n + 1) // c.AvoidsVincular VincularPattern.patBar2341} ≃
      {π : Perm (Fin n) //
        Equiv.Perm.AvoidsVincular VincularPattern.patBar123 π ∧
          Equiv.Perm.AvoidsVincular VincularPattern.pat41Bar23 π} where
  toFun c := ⟨anchorZeroEquiv n c.1, (avoidsVincular_patBar2341_iff_anchorZeroEquiv c.1).mp c.2⟩
  invFun π := ⟨(anchorZeroEquiv n).symm π.1, by
    rw [avoidsVincular_patBar2341_iff_anchorZeroEquiv, Equiv.apply_symm_apply]; exact π.2⟩
  left_inv c := Subtype.ext ((anchorZeroEquiv n).left_inv c.1)
  right_inv π := Subtype.ext ((anchorZeroEquiv n).right_inv π.1)

@[simp, grind =] theorem coe_avoidsPatBar2341Equiv (n : ℕ)
    (c : {c : CircularPerm (n + 1) // c.AvoidsVincular VincularPattern.patBar2341}) :
    (avoidsPatBar2341Equiv n c : Perm (Fin n)) = anchorZeroEquiv n c.1 := rfl

@[simp, grind =] theorem coe_avoidsPatBar2341Equiv_symm (n : ℕ)
    (π : {π : Perm (Fin n) //
      Equiv.Perm.AvoidsVincular VincularPattern.patBar123 π ∧
        Equiv.Perm.AvoidsVincular VincularPattern.pat41Bar23 π}) :
    ((avoidsPatBar2341Equiv n).symm π : CircularPerm (n + 1)) = (anchorZeroEquiv n).symm π.1 := rfl

/-- Exact cardinality bridge: `CircularPerm (n + 1)` avoiding $\overline{23}41$ has the same
cardinality as `Perm (Fin n)` avoiding both $\overline{12}3$ and $41\overline{23}$. -/
theorem card_avoidsVincular_patBar2341 (n : ℕ) :
    (Finset.univ.filter fun c : CircularPerm (n + 1) ↦
        c.AvoidsVincular VincularPattern.patBar2341).card =
      (Finset.univ.filter fun π : Perm (Fin n) ↦
        Equiv.Perm.AvoidsVincular VincularPattern.patBar123 π ∧
          Equiv.Perm.AvoidsVincular VincularPattern.pat41Bar23 π).card := by
  simpa only [Fintype.card_subtype] using Fintype.card_congr (avoidsPatBar2341Equiv n)

end MansourShattuck

section BenchmarkWitnesses

/-- In `Perm (Fin 4)`, `1423` contains $1\overline{23}$ while avoiding $\overline{12}3$ and
$41\overline{23}$ (showing `avoidsVincular_pat41Bar23_of_pat1Bar23` is not reversible). -/
private theorem perm1423_vincular_witness_fin4 :
    Equiv.Perm.ContainsVincular VincularPattern.pat1Bar23
        (PatternPerm.perm1423.perm : Perm (Fin 4)) ∧
      Equiv.Perm.AvoidsVincular VincularPattern.patBar123
        (PatternPerm.perm1423.perm : Perm (Fin 4)) ∧
      Equiv.Perm.AvoidsVincular VincularPattern.pat41Bar23
        (PatternPerm.perm1423.perm : Perm (Fin 4)) := by
  decide

/-- In `Perm (Fin 4)`, `2314` contains $\overline{12}3$ while avoiding $1\overline{23}$. -/
private theorem perm2314_vincular_witness_fin4 :
    Equiv.Perm.ContainsVincular VincularPattern.patBar123
        (PatternPerm.perm2314.perm : Perm (Fin 4)) ∧
      Equiv.Perm.AvoidsVincular VincularPattern.pat1Bar23
        (PatternPerm.perm2314.perm : Perm (Fin 4)) := by
  decide

/-- In `Perm (Fin 4)`, `2413` avoids $\overline{12}3$ and $1\overline{23}$, whereas `1234`
contains both. -/
private theorem perm2413_and_one_vincular_witness_fin4 :
    Equiv.Perm.AvoidsVincular VincularPattern.patBar123 (PatternPerm.perm2413.perm : Perm (Fin 4)) ∧
      Equiv.Perm.AvoidsVincular VincularPattern.pat1Bar23
        (PatternPerm.perm2413.perm : Perm (Fin 4)) ∧
      Equiv.Perm.ContainsVincular VincularPattern.patBar123 (1 : Perm (Fin 4)) ∧
      Equiv.Perm.ContainsVincular VincularPattern.pat1Bar23 (1 : Perm (Fin 4)) := by
  decide

/-- Separation of $\overline{23}41$ and $41\overline{23}$ on `Perm (Fin 4)`. -/
private theorem perm2341_and_perm4123_vincular_witness_fin4 :
    Equiv.Perm.ContainsVincular VincularPattern.patBar2341
        (PatternPerm.perm2341.perm : Perm (Fin 4)) ∧
      Equiv.Perm.AvoidsVincular VincularPattern.pat41Bar23
        (PatternPerm.perm2341.perm : Perm (Fin 4)) ∧
      Equiv.Perm.ContainsVincular VincularPattern.pat41Bar23
        (PatternPerm.perm4123.perm : Perm (Fin 4)) ∧
      Equiv.Perm.AvoidsVincular VincularPattern.patBar2341
        (PatternPerm.perm4123.perm : Perm (Fin 4)) := by
  decide

/-- On `CircularPerm 4` (`6` circular permutations), `[1234] = [2341]` contains circular
$\overline{23}41$, `[1432]` avoids circular $\overline{23}41$, and exactly `5` of the `6` circular
permutations avoid $\overline{23}41$. -/
private theorem circularPerm_four_patBar2341_witness :
    mk (1 : Perm (Fin 4)) =
        @mk 4 (PatternPerm.perm2341.perm : Perm (Fin 4)) ∧
      (mk (1 : Perm (Fin 4))).ContainsVincular VincularPattern.patBar2341 ∧
      (@mk 4 (PatternPerm.perm1432.perm : Perm (Fin 4))).AvoidsVincular
        VincularPattern.patBar2341 ∧
      (Finset.univ.filter fun c : CircularPerm 4 ↦
        c.AvoidsVincular VincularPattern.patBar2341).card = 5 := by
  decide

end BenchmarkWitnesses

end CircularPerm

end PaperLib
