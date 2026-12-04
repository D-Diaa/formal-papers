module

public import PaperLib.Combinatorics.Matroid.BasePolytopeEhrhart
public import PaperLib.Combinatorics.Matroid.Paving
public import PaperLib.Combinatorics.Matroid.Positroid.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Cyclic Intervals, Three-Term Plücker Identities, and Paving Positroid Hyperplanes

This module develops cyclic intervals in `Fin n`, the three-term Grassmann–Plücker identity for
rectangular matrices over a field, the cyclic-interval characterization of dependent hyperplanes in
paving positroids, preservation of positroids under coloop deletion, and the canonical open
Ferroni–Jochemko–Schröter positroid Ehrhart positivity conjecture with unconditional base cases.

## Main declarations

- `PaperLib.Fin.IsCyclicInterval`, `PaperLib.Fin.isCyclicInterval_def`,
  `PaperLib.Fin.isCyclicInterval_empty`, `PaperLib.Fin.isCyclicInterval_univ`,
  `PaperLib.Fin.isCyclicInterval_singleton`, `PaperLib.Fin.isCyclicInterval_Icc`,
  `PaperLib.Fin.IsCyclicInterval.compl`, `PaperLib.Fin.isCyclicInterval_compl_iff`,
  `PaperLib.Fin.isCyclicInterval_iff_no_alternating`,
  `PaperLib.Fin.IsCyclicInterval.eq_Icc_of_notMem_last`,
  `PaperLib.Fin.IsCyclicInterval.compl_eq_Icc_of_mem_last`,
  `PaperLib.Fin.exists_isCyclicInterval_and_not_isCyclicInterval`:
  cyclic intervals on `Fin n`, their non-alternating characterization, root-reduction to ordinary
  intervals on `Fin q`, and `[Nontrivial]` witnesses.
- `PaperLib.Matrix.det_plucker_three_term`, `PaperLib.Matrix.det_plucker_three_term_sorted`:
  the three-term Grassmann–Plücker identity for unordered and sorted maximal minors over any field.
- `PaperLib.Matroid.IsPositroid.isCyclicInterval_of_isHyperplane_of_isPaving`,
  `PaperLib.Matroid.exists_isPositroid_isPaving_rank_one_not_isCyclicInterval`:
  every dependent hyperplane of a paving positroid of rank at least `2` is a cyclic interval,
  together with a rank-`1` sharpness counterexample on `Fin 4`.
- `PaperLib.Matroid.deleteColoopSuccAboveIso`, `PaperLib.Matroid.IsPositroid.delete_coloop`,
  `PaperLib.Matroid.IsPositroid.delete_elem`, `PaperLib.Matroid.restrictOrderEmbOfFinIso`,
  `PaperLib.Matroid.IsPositroid.restrict_orderEmbOfFin`:
  canonical isomorphisms and preservation of positroids under arbitrary element deletions and
  order-preserving subset restrictions.
- `PaperLib.Matroid.PositroidEhrhartPositivityConjecture`,
  `PaperLib.Matroid.positroidEhrhartPositivityConjecture_def`,
  `PaperLib.Matroid.positroidEhrhartPositivityConjecture_iff`,
  `PaperLib.Matroid.isEhrhartPositive_of_isPositroid_rank_le_one`,
  `PaperLib.Matroid.isEhrhartPositive_unif_of_rank_le_one_or_ge_sub_one`:
  the Ferroni–Jochemko–Schröter positroid Ehrhart positivity conjecture as a (standard Lean axioms)
  `Prop` predicate, together with unconditional rank-`≤ 1` and boundary-rank uniform base cases.
-/

public section

open Set Function
open scoped Matrix

/-! ### 1. Cyclic Intervals on `Fin n` -/

namespace PaperLib.Fin

section CyclicInterval

variable {n q : ℕ} {S : Set (Fin n)}

/-- A subset `S : Set (Fin n)` is a *cyclic interval* if it is empty or of the form `[a, b]`
(when `a ≤ b`) or `[a, n-1] ∪ [0, b]` (when `b < a`) for some `a, b : Fin n`. -/
@[expose]
def IsCyclicInterval (S : Set (Fin n)) : Prop :=
  S = ∅ ∨ ∃ a b : Fin n, S = if a ≤ b then Set.Icc a b else Set.Ici a ∪ Set.Iic b

/-- Definitional unfolding of `PaperLib.Fin.IsCyclicInterval`. -/
theorem isCyclicInterval_def (S : Set (Fin n)) :
    IsCyclicInterval S =
      (S = ∅ ∨ ∃ a b : Fin n, S = if a ≤ b then Set.Icc a b else Set.Ici a ∪ Set.Iic b) := rfl

/-- The empty subset of `Fin n` is a cyclic interval. -/
@[simp]
theorem isCyclicInterval_empty : IsCyclicInterval (∅ : Set (Fin n)) :=
  Or.inl rfl

/-- The whole set `Set.univ : Set (Fin n)` is a cyclic interval. -/
@[simp]
theorem isCyclicInterval_univ : IsCyclicInterval (Set.univ : Set (Fin n)) := by
  cases n with
  | zero => exact Or.inl (Set.eq_empty_of_isEmpty _)
  | succ m =>
    refine Or.inr ⟨0, Fin.last m, ?_⟩
    rw [ite_eq_left (Fin.zero_le _)]
    ext x
    simp [Fin.le_last]

/-- Every singleton subset of `Fin n` is a cyclic interval. -/
@[simp]
theorem isCyclicInterval_singleton (a : Fin n) : IsCyclicInterval ({a} : Set (Fin n)) := by
  refine Or.inr ⟨a, a, ?_⟩
  simp

/-- Every closed order interval `Set.Icc a b` in `Fin n` is a cyclic interval. -/
theorem isCyclicInterval_Icc (a b : Fin n) : IsCyclicInterval (Set.Icc a b) := by
  by_cases hab : a ≤ b
  · exact Or.inr ⟨a, b, by rw [ite_eq_left hab]⟩
  · exact Or.inl (Set.Icc_eq_empty hab)

/-- The complement of a cyclic interval in `Fin n` is a cyclic interval. -/
theorem IsCyclicInterval.compl (hS : IsCyclicInterval S) : IsCyclicInterval Sᶜ := by
  rcases hS with rfl | ⟨a, b, rfl⟩
  · simp
  · cases n with
    | zero => exact Fin.elim0 a
    | succ m =>
      split_ifs with hab
      · by_cases ha0 : a.val = 0
        · by_cases hbm : b.val = m
          · left; ext x
            simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_not]
            exact ⟨Fin.le_def.mpr (by omega), Fin.le_def.mpr (by omega)⟩
          · refine Or.inr ⟨⟨b.val + 1, by omega⟩, Fin.last m, ?_⟩
            rw [ite_eq_left (Fin.le_last _)]; ext x
            simp only [Set.mem_compl_iff, Set.mem_Icc, Fin.le_def, Fin.val_last]; omega
        · by_cases hbm : b.val = m
          · refine Or.inr ⟨0, ⟨a.val - 1, by omega⟩, ?_⟩
            rw [ite_eq_left (Fin.zero_le _)]; ext x
            simp only [Set.mem_compl_iff, Set.mem_Icc, Fin.le_def, Fin.val_zero]; omega
          · refine Or.inr ⟨⟨b.val + 1, by omega⟩, ⟨a.val - 1, by omega⟩, ?_⟩
            have hnot : ¬ (⟨b.val + 1, by omega⟩ : Fin (m + 1)) ≤ ⟨a.val - 1, by omega⟩ := by
              rw [Fin.le_def]; dsimp only; omega
            rw [ite_eq_right hnot]; ext x
            simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Ici, Set.mem_Iic,
              Fin.le_def]; omega
      · have hba : b.val < a.val := Fin.lt_def.mp (lt_of_not_ge hab)
        by_cases hgap : b.val + 1 = a.val
        · left; ext x
          simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_Ici, Set.mem_Iic,
            Set.mem_empty_iff_false, iff_false, not_not, Fin.le_def]; omega
        · refine Or.inr ⟨⟨b.val + 1, by omega⟩, ⟨a.val - 1, by omega⟩, ?_⟩
          have hle : (⟨b.val + 1, by omega⟩ : Fin (m + 1)) ≤ ⟨a.val - 1, by omega⟩ := by
            rw [Fin.le_def]; dsimp only; omega
          rw [ite_eq_left hle]; ext x
          simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_Ici, Set.mem_Iic, Set.mem_Icc,
            Fin.le_def]; omega

/-- A subset `S : Set (Fin n)` is a cyclic interval if and only if its complement `Sᶜ` is. -/
@[simp, grind =]
theorem isCyclicInterval_compl_iff : IsCyclicInterval Sᶜ ↔ IsCyclicInterval S :=
  ⟨fun h ↦ by simpa using h.compl, IsCyclicInterval.compl⟩

private lemma isCyclicInterval_of_no_alternating_notMem_last {m : ℕ} {T : Set (Fin (m + 1))}
    (hlast : Fin.last m ∉ T)
    (hno : ¬ ∃ a b c d : Fin (m + 1), a < b ∧ b < c ∧ c < d ∧
      ((a ∈ T ∧ b ∉ T ∧ c ∈ T ∧ d ∉ T) ∨ (a ∉ T ∧ b ∈ T ∧ c ∉ T ∧ d ∈ T))) :
    IsCyclicInterval T := by
  classical
  by_cases hT : T.Nonempty
  · let Tf : Finset (Fin (m + 1)) := (Set.toFinite T).toFinset
    have hTf : Tf.Nonempty := by
      obtain ⟨x, hx⟩ := hT; exact ⟨x, (Set.Finite.mem_toFinset _).mpr hx⟩
    let a := Tf.min' hTf; let b := Tf.max' hTf
    have ha : a ∈ T := (Set.Finite.mem_toFinset _).mp (Tf.min'_mem hTf)
    have hb : b ∈ T := (Set.Finite.mem_toFinset _).mp (Tf.max'_mem hTf)
    refine Or.inr ⟨a, b, ?_⟩
    rw [ite_eq_left (Tf.min'_le b (Tf.max'_mem hTf))]
    ext x; simp only [Set.mem_Icc]
    refine ⟨fun hx ↦ ⟨Tf.min'_le x ((Set.Finite.mem_toFinset _).mpr hx),
      Tf.le_max' x ((Set.Finite.mem_toFinset _).mpr hx)⟩, fun ⟨hax, hxb⟩ ↦ ?_⟩
    by_contra hxT
    exact hno ⟨a, x, b, Fin.last m,
      lt_of_le_of_ne hax fun h ↦ hxT (h ▸ ha),
      lt_of_le_of_ne hxb fun h ↦ hxT (h.symm ▸ hb),
      lt_of_le_of_ne (Fin.le_last b) fun h ↦ hlast (h ▸ hb),
      Or.inl ⟨ha, hxT, hb, hlast⟩⟩
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hT)

/-- **No-alternating characterization**: a subset `S : Set (Fin n)` is a cyclic interval if and only
if there do not exist `a < b < c < d` in `Fin n` alternating in and out of `S`. -/
theorem isCyclicInterval_iff_no_alternating :
    IsCyclicInterval S ↔
      ¬ ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧
        ((a ∈ S ∧ b ∉ S ∧ c ∈ S ∧ d ∉ S) ∨ (a ∉ S ∧ b ∈ S ∧ c ∉ S ∧ d ∈ S)) := by
  constructor
  · rintro (rfl | ⟨u, v, rfl⟩) ⟨a, b, c, d, hab, hbc, hcd, halt⟩
    · rcases halt with ⟨ha, -, -, -⟩ | ⟨-, hb, -, -⟩
      · exact ha
      · exact hb
    · split_ifs at halt with huv
      · rcases halt with ⟨⟨hua, _⟩, hb, ⟨_, hcv⟩, _⟩ | ⟨ha, ⟨hub, _⟩, hc, ⟨_, hdv⟩⟩
        · exact hb ⟨hua.trans hab.le, hbc.le.trans hcv⟩
        · exact hc ⟨hub.trans hbc.le, hcd.le.trans hdv⟩
      · simp only [Set.mem_union, Set.mem_Ici, Set.mem_Iic, not_or, not_le] at halt
        rcases halt with ⟨ha, ⟨hba, hvb⟩, hc, ⟨hda, hvd⟩⟩ | ⟨⟨haa, hva⟩, hb, ⟨hca, hvc⟩, hd⟩
        · rcases ha with hua | hav
          · exact not_lt_of_ge (hua.trans hab.le) hba
          · rcases hc with huc | hcv
            · exact not_lt_of_ge (huc.trans hcd.le) hda
            · exact not_lt_of_ge (hbc.le.trans hcv) hvb
        · rcases hb with hub | hbv
          · exact not_lt_of_ge (hub.trans hbc.le) hca
          · rcases hd with hud | hdv
            · exact not_lt_of_ge (hab.le.trans hbv) hva
            · exact not_lt_of_ge (hcd.le.trans hdv) hvc
  · intro hno
    cases n with
    | zero => exact Or.inl (Set.eq_empty_of_isEmpty S)
    | succ m =>
      by_cases hlast : Fin.last m ∈ S
      · rw [← isCyclicInterval_compl_iff]
        refine isCyclicInterval_of_no_alternating_notMem_last (by simp [hlast]) ?_
        rintro ⟨a, b, c, d, hab, hbc, hcd, halt⟩
        simp only [Set.mem_compl_iff, not_not] at halt
        exact hno ⟨a, b, c, d, hab, hbc, hcd, halt.symm⟩
      · exact isCyclicInterval_of_no_alternating_notMem_last hlast hno

/-- Any nonempty cyclic interval in `Fin (q + 1)` avoiding `Fin.last q` is the image under
`Fin.castSucc` of a nonempty closed interval `Set.Icc a b` in `Fin q`. -/
theorem IsCyclicInterval.eq_Icc_of_notMem_last {S : Set (Fin (q + 1))}
    (hS : IsCyclicInterval S) (hne : S.Nonempty) (hlast : Fin.last q ∉ S) :
    ∃ a b : Fin q, a ≤ b ∧ S = Fin.castSucc '' Set.Icc a b := by
  rcases hS with rfl | ⟨u, v, rfl⟩
  · exact absurd hne Set.not_nonempty_empty
  · split_ifs at hne hlast ⊢ with huv
    · have hu_lt : u.val < q := by
        have hule : u.val ≤ q := Nat.le_of_lt_succ u.isLt
        by_contra h
        have huq : u = Fin.last q := Fin.ext (by simp [Fin.last]; omega)
        have hvq : v = Fin.last q := le_antisymm (Fin.le_last v) (huq ▸ huv)
        exact hlast ⟨huq ▸ le_rfl, hvq ▸ le_rfl⟩
      have hv_lt : v.val < q := by
        have hvle : v.val ≤ q := Nat.le_of_lt_succ v.isLt
        by_contra h
        have hvq : v = Fin.last q := Fin.ext (by simp [Fin.last]; omega)
        exact hlast ⟨hvq ▸ huv, hvq ▸ le_rfl⟩
      refine ⟨⟨u.val, hu_lt⟩, ⟨v.val, hv_lt⟩, huv, ?_⟩
      ext x; simp only [Set.mem_Icc, Set.mem_image, Fin.le_def]
      exact ⟨fun ⟨hux, hxv⟩ ↦ ⟨⟨x.val, lt_of_le_of_lt hxv hv_lt⟩, ⟨hux, hxv⟩, Fin.ext rfl⟩,
        fun ⟨_, ⟨huy, hyv⟩, h⟩ ↦ h ▸ ⟨huy, hyv⟩⟩
    · exact absurd (Or.inl (Fin.le_last u)) hlast

/-- Any proper cyclic interval in `Fin (q + 1)` containing `Fin.last q` has complement equal to the
image under `Fin.castSucc` of a nonempty closed interval `Set.Icc a b` in `Fin q`. -/
theorem IsCyclicInterval.compl_eq_Icc_of_mem_last {S : Set (Fin (q + 1))}
    (hS : IsCyclicInterval S) (hlast : Fin.last q ∈ S) (hproper : S ≠ Set.univ) :
    ∃ a b : Fin q, a ≤ b ∧ Sᶜ = Fin.castSucc '' Set.Icc a b :=
  hS.compl.eq_Icc_of_notMem_last (Set.nonempty_compl.mpr hproper) (by simp [hlast])

/-- Non-vacuity and non-tautology witnesses for `PaperLib.Fin.IsCyclicInterval` on `Fin 4`:
`{0, 1}` is a cyclic interval while `{0, 2}` is not. -/
theorem exists_isCyclicInterval_and_not_isCyclicInterval :
    (∃ S : Set (Fin 4), IsCyclicInterval S) ∧ (∃ S : Set (Fin 4), ¬ IsCyclicInterval S) := by
  refine ⟨⟨{0, 1}, ?_⟩, ⟨{0, 2}, ?_⟩⟩
  · rw [show ({0, 1} : Set (Fin 4)) = Set.Icc 0 1 by ext x; fin_cases x <;> simp]
    exact isCyclicInterval_Icc 0 1
  · rw [isCyclicInterval_iff_no_alternating]
    push Not
    exact ⟨0, 1, 2, 3, by decide, by decide, by decide,
      Or.inl ⟨by simp, by decide, by simp, by decide⟩⟩

end CyclicInterval

end PaperLib.Fin

/-! ### 2. Three-Term Grassmann–Plücker Identity -/

namespace PaperLib.Matrix

open _root_.Matrix

section PluckerThreeTerm

private lemma det_submatrix_append_two_eq_zero_of_not_linearIndependent
    {K : Type*} [Field K] {k n : ℕ} (A : Matrix (Fin (k + 2)) (Fin n) K)
    (s : Fin k → Fin n) (hdep : ¬ LinearIndependent K (fun i : Fin k ↦ fun r ↦ A r (s i)))
    (u v : Fin n) :
    (A.submatrix id (Fin.append s ![u, v])).det = 0 := by
  by_contra hdet
  have hcol : LinearIndependent K (A.submatrix id (Fin.append s ![u, v])).col :=
    (Matrix.nonsingular_iff_det_ne_zero.mpr hdet).linearIndependent_col
  have hsub := hcol.comp (Fin.castAdd 2) (Fin.castAdd_injective k 2)
  apply hdep
  convert hsub using 1
  ext i r
  change A r (s i) = A r (Fin.append s ![u, v] (Fin.castAdd 2 i))
  rw [Fin.append_left]

private lemma det_two_block {K : Type*} [CommRing K] {k : ℕ}
    (M : Matrix (Fin (k + 2)) (Fin (k + 2)) K)
    (h1 : ∀ i j : Fin k, M (Fin.castAdd 2 i) (Fin.castAdd 2 j) = if i = j then 1 else 0)
    (h2 : ∀ i : Fin 2, ∀ j : Fin k, M (Fin.natAdd k i) (Fin.castAdd 2 j) = 0) :
    M.det =
      M (Fin.natAdd k 0) (Fin.natAdd k 0) * M (Fin.natAdd k 1) (Fin.natAdd k 1) -
        M (Fin.natAdd k 0) (Fin.natAdd k 1) * M (Fin.natAdd k 1) (Fin.natAdd k 0) := by
  let e : Fin k ⊕ Fin 2 ≃ Fin (k + 2) := finSumFinEquiv
  let B : Matrix (Fin k) (Fin 2) K :=
    Matrix.of fun i j ↦ M (Fin.castAdd 2 i) (Fin.natAdd k j)
  let D : Matrix (Fin 2) (Fin 2) K :=
    Matrix.of fun i j ↦ M (Fin.natAdd k i) (Fin.natAdd k j)
  have hM : M.submatrix e e = Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) K) B 0 D := by
    ext (i | i) (j | j)
    · simpa [e, Matrix.one_apply] using h1 i j
    · simp [e, B]
    · simpa [e] using h2 i j
    · simp [e, D]
  have hdet := (Matrix.det_submatrix_equiv_self e M).symm
  rw [hM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_fin_two] at hdet
  simpa [D] using hdet

/-- **Three-term Grassmann–Plücker identity** for unordered maximal minors over any field `K`:
for any `(k + 2) × n` matrix `A`, fixed `k`-tuple of columns `s : Fin k → Fin n`, and four columns
`a, b, c, d : Fin n`, writing `det₂ u v := (A.submatrix id (Fin.append s ![u, v])).det`,
`det₂ a c * det₂ b d = det₂ a b * det₂ c d + det₂ a d * det₂ b c`. -/
theorem det_plucker_three_term {K : Type*} [Field K] {k n : ℕ}
    (A : Matrix (Fin (k + 2)) (Fin n) K) (s : Fin k → Fin n) (a b c d : Fin n) :
    (A.submatrix id (Fin.append s ![a, c])).det *
        (A.submatrix id (Fin.append s ![b, d])).det =
      (A.submatrix id (Fin.append s ![a, b])).det *
          (A.submatrix id (Fin.append s ![c, d])).det +
        (A.submatrix id (Fin.append s ![a, d])).det *
          (A.submatrix id (Fin.append s ![b, c])).det := by
  classical
  by_cases hind : LinearIndependent K (fun i : Fin k ↦ fun r ↦ A r (s i))
  · let colVec : Fin n → (Fin (k + 2) → K) := fun j r ↦ A r j
    let sVec : Fin k → (Fin (k + 2) → K) := fun i ↦ colVec (s i)
    let extBasis := Module.Basis.extend hind.linearIndepOn_id
    let ι := hind.linearIndepOn_id.extend (Set.subset_univ _)
    have hfin_ext : Fintype.card ι = k + 2 := by
      have hcard := Module.finrank_eq_card_basis extBasis
      rw [Module.finrank_fin_fun] at hcard; exact hcard.symm
    let Ssub : Finset ι :=
      Finset.univ.image fun i : Fin k ↦
        (⟨sVec i, hind.linearIndepOn_id.subset_extend (Set.subset_univ _) ⟨i, rfl⟩⟩ : ι)
    have hSsub_card : Ssub.card = k := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ hind.injective (congr_arg Subtype.val h))]
      simp
    let Csub : Finset ι := Finset.univ \ Ssub
    have hcompl_card : Csub.card = 2 := by
      have h1 : Csub.card = (Finset.univ : Finset ι).card - (Ssub ∩ Finset.univ).card :=
        Finset.card_sdiff
      rw [Finset.inter_univ, Finset.card_univ, hfin_ext, hSsub_card] at h1
      omega
    obtain ⟨e₂⟩ := Fintype.card_eq.mp (show Fintype.card (Fin 2) = Fintype.card Csub by
      rw [Fintype.card_fin, Fintype.card_coe, hcompl_card])
    let toIdx : Fin (k + 2) → ι :=
      Fin.append
        (fun i : Fin k ↦ ⟨sVec i, hind.linearIndepOn_id.subset_extend (Set.subset_univ _) ⟨i, rfl⟩⟩)
        (fun j : Fin 2 ↦ (e₂ j).1)
    have htoIdx_inj : Injective toIdx := by
      intro x y hxy
      obtain ⟨ix | ix, rfl⟩ := finSumFinEquiv.surjective x
      <;> obtain ⟨iy | iy, rfl⟩ := finSumFinEquiv.surjective y
      · simp only [toIdx, finSumFinEquiv_apply_left, Fin.append_left] at hxy
        exact congr_arg (Fin.castAdd 2) (hind.injective (congr_arg Subtype.val hxy))
      · exfalso
        simp only [toIdx, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          Fin.append_left, Fin.append_right] at hxy
        exact (Finset.mem_sdiff.mp (e₂ iy).2).2
          (hxy ▸ Finset.mem_image.mpr ⟨ix, Finset.mem_univ _, rfl⟩)
      · exfalso
        simp only [toIdx, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          Fin.append_left, Fin.append_right] at hxy
        exact (Finset.mem_sdiff.mp (e₂ ix).2).2
          (hxy.symm ▸ Finset.mem_image.mpr ⟨iy, Finset.mem_univ _, rfl⟩)
      · simp only [toIdx, finSumFinEquiv_apply_right, Fin.append_right] at hxy
        exact congr_arg (Fin.natAdd k) (e₂.injective (Subtype.ext hxy))
    let Bbasis : Module.Basis (Fin (k + 2)) K (Fin (k + 2) → K) :=
      extBasis.reindex (Equiv.ofBijective toIdx
        ((Fintype.bijective_iff_injective_and_card toIdx).mpr
          ⟨htoIdx_inj, by rw [Fintype.card_fin, hfin_ext]⟩)).symm
    have hB_left : ∀ i : Fin k, Bbasis (Fin.castAdd 2 i) = sVec i := fun i ↦ by
      rw [Module.Basis.reindex_apply, Equiv.symm_symm, Equiv.ofBijective_apply,
        Module.Basis.extend_apply_self]
      simp [toIdx, Fin.append_left]
    let P : Matrix (Fin (k + 2)) (Fin (k + 2)) K := Matrix.of fun r j ↦ Bbasis j r
    have hP_unit : IsUnit P.det := by
      rw [isUnit_iff_ne_zero, ← Matrix.nonsingular_iff_det_ne_zero,
        ← Matrix.linearIndependent_col_iff]
      have hcol_eq : P.col = ⇑Bbasis := by ext j r; rfl
      rw [hcol_eq]
      exact Bbasis.linearIndependent
    let Q : Matrix (Fin (k + 2)) (Fin (k + 2)) K := P⁻¹
    have hQP : Q * P = 1 := Matrix.nonsing_inv_mul P hP_unit
    have hmul_col : ∀ j : Fin n, ∀ i : Fin (k + 2),
        (Q * A) i j = Bbasis.repr (colVec j) i := by
      intro j i
      have hvec : P *ᵥ (Bbasis.repr (colVec j)) = colVec j := by
        ext r
        have hsum_r := congr_fun (Bbasis.sum_repr (colVec j)) r
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsum_r
        simp only [Matrix.mulVec, dotProduct, P, Matrix.of_apply]
        simpa [mul_comm] using hsum_r
      have hmul := congr_arg (Q *ᵥ ·) hvec
      rw [Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec] at hmul
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, colVec] using (congr_fun hmul i).symm
    have hQA_s : ∀ j : Fin k, ∀ i : Fin (k + 2),
        (Q * A) i (s j) = if i = Fin.castAdd 2 j then 1 else 0 := by
      intro j i
      rw [hmul_col (s j) i, show colVec (s j) = Bbasis (Fin.castAdd 2 j) from (hB_left j).symm,
        Bbasis.repr_self, Finsupp.single_apply]
      by_cases h : i = Fin.castAdd 2 j <;> simp [h, eq_comm]
    let α : Fin n → K := fun j ↦ (Q * A) (Fin.natAdd k 0) j
    let β : Fin n → K := fun j ↦ (Q * A) (Fin.natAdd k 1) j
    have hdet_formula : ∀ u v : Fin n,
        (A.submatrix id (Fin.append s ![u, v])).det = P.det * (α u * β v - α v * β u) := by
      intro u v
      have hsub : Q * (A.submatrix id (Fin.append s ![u, v])) =
          (Q * A).submatrix id (Fin.append s ![u, v]) := by
        ext i j; simp [Matrix.mul_apply]
      have hdetQ : (Q * (A.submatrix id (Fin.append s ![u, v]))).det =
          α u * β v - α v * β u := by
        rw [hsub]
        have hblk := det_two_block ((Q * A).submatrix id (Fin.append s ![u, v]))
          (fun i j ↦ by
            simp only [Matrix.submatrix_apply, id_eq, Fin.append_left]
            rw [hQA_s j (Fin.castAdd 2 i)]
            by_cases h : i = j <;> simp [h])
          (fun i j ↦ by
            simp only [Matrix.submatrix_apply, id_eq, Fin.append_left]
            rw [hQA_s j (Fin.natAdd k i)]
            have hne : Fin.natAdd k i ≠ Fin.castAdd 2 j := fun h ↦ by
              have hv := congr_arg Fin.val h
              simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
            simp [hne])
        simpa [α, β, Fin.append_right] using hblk
      calc
        (A.submatrix id (Fin.append s ![u, v])).det
            = (P * (Q * A.submatrix id (Fin.append s ![u, v]))).det := by
              rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP_unit, Matrix.one_mul]
        _ = P.det * (Q * A.submatrix id (Fin.append s ![u, v])).det := Matrix.det_mul _ _
        _ = P.det * (α u * β v - α v * β u) := by rw [hdetQ]
    rw [hdet_formula a c, hdet_formula b d, hdet_formula a b, hdet_formula c d,
      hdet_formula a d, hdet_formula b c]
    ring
  · simp [det_submatrix_append_two_eq_zero_of_not_linearIndependent A s hind]

private lemma det_submatrix_orderEmbOfFin_insert_two {K : Type*} [CommRing K] {k n : ℕ}
    (A : Matrix (Fin (k + 2)) (Fin n) K) (S : Finset (Fin n)) (hS : S.card = k)
    {x y : Fin n} (hxy : x < y) (hx : x ∉ S) (hy : y ∉ S)
    (hT : (insert x (insert y S)).card = k + 2) :
    (A.submatrix id ((insert x (insert y S)).orderEmbOfFin hT)).det =
      (-1 : K) ^ ((S.filter (x < ·)).card + (S.filter (y < ·)).card) *
        (A.submatrix id (Fin.append (S.orderEmbOfFin hS) ![x, y])).det := by
  classical
  let T : Finset (Fin n) := insert x (insert y S)
  let eS : Fin k ↪o Fin n := S.orderEmbOfFin hS
  let eT : Fin (k + 2) ↪o Fin n := T.orderEmbOfFin hT
  let f : Fin (k + 2) → Fin n := Fin.append eS ![x, y]
  have hf_mem : ∀ i : Fin (k + 2), f i ∈ T := fun i ↦ by
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective i
    · simp only [f, finSumFinEquiv_apply_left, Fin.append_left]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (S.orderEmbOfFin_mem hS j))
    · fin_cases j <;> simp [f, T, Fin.append_right]
  have hf_inj : Injective f := by
    intro i₁ i₂ h12
    obtain ⟨j₁ | j₁, rfl⟩ := finSumFinEquiv.surjective i₁
    <;> obtain ⟨j₂ | j₂, rfl⟩ := finSumFinEquiv.surjective i₂
    · simp only [f, finSumFinEquiv_apply_left, Fin.append_left] at h12
      exact congr_arg (Fin.castAdd 2) (eS.injective h12)
    · exfalso
      simp only [f, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Fin.append_left, Fin.append_right] at h12
      fin_cases j₂
      · exact hx (by rw [← (show eS j₁ = x from h12)]; exact S.orderEmbOfFin_mem hS j₁)
      · exact hy (by rw [← (show eS j₁ = y from h12)]; exact S.orderEmbOfFin_mem hS j₁)
    · exfalso
      simp only [f, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Fin.append_left, Fin.append_right] at h12
      fin_cases j₁
      · exact hx (by rw [show x = eS j₂ from h12]; exact S.orderEmbOfFin_mem hS j₂)
      · exact hy (by rw [show y = eS j₂ from h12]; exact S.orderEmbOfFin_mem hS j₂)
    · simp only [f, finSumFinEquiv_apply_right, Fin.append_right] at h12
      fin_cases j₁ <;> fin_cases j₂
      · rfl
      · exact absurd (by simpa using h12) hxy.ne
      · exact absurd (by simpa using h12.symm) hxy.ne
      · rfl
  have heT_surj : ∀ t ∈ T, ∃ i : Fin (k + 2), eT i = t := fun t ht ↦ by
    rw [← Finset.image_orderEmbOfFin_univ T hT] at ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht; exact ⟨i, rfl⟩
  let g : Fin (k + 2) → Fin (k + 2) := fun i ↦ Classical.choose (heT_surj (f i) (hf_mem i))
  have hg_spec : ∀ i, eT (g i) = f i := fun i ↦ Classical.choose_spec (heT_surj (f i) (hf_mem i))
  let σ : Equiv.Perm (Fin (k + 2)) :=
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
      ⟨fun i₁ i₂ h ↦ hf_inj (by rw [← hg_spec i₁, ← hg_spec i₂, h]), rfl⟩)
  have hσ_eq : ∀ i, eT (σ i) = f i := hg_spec
  have hdet_perm : (A.submatrix id f).det = (Equiv.Perm.sign σ : K) * (A.submatrix id eT).det := by
    have hsub : A.submatrix id f = (A.submatrix id eT).submatrix id σ := by
      ext r i; simp [Matrix.submatrix_apply, hσ_eq]
    rw [hsub, Matrix.det_permute']
  have hinv_iff : ∀ p q : Fin (k + 2), p < q → (σ q < σ p ↔ f q < f p) := fun p q _ ↦ by
    rw [← hσ_eq p, ← hσ_eq q, eT.lt_iff_lt]
  let P₁ : Finset (Fin (k + 2) × Fin (k + 2)) :=
    (Finset.univ.filter fun j : Fin k ↦ x < eS j).image
      (fun j ↦ (Fin.castAdd 2 j, Fin.natAdd k 0))
  let P₂ : Finset (Fin (k + 2) × Fin (k + 2)) :=
    (Finset.univ.filter fun j : Fin k ↦ y < eS j).image
      (fun j ↦ (Fin.castAdd 2 j, Fin.natAdd k 1))
  have hinv_eq : Finset.univ.inversions σ = P₁ ∪ P₂ := by
    ext ⟨p, q⟩
    simp only [Finset.inversions_univ, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, P₁, P₂, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hpq, hσpq⟩
      have hfpq : f q < f p := (hinv_iff p q hpq).mp hσpq
      obtain ⟨jp | jp, rfl⟩ := finSumFinEquiv.surjective p
      <;> obtain ⟨jq | jq, rfl⟩ := finSumFinEquiv.surjective q
      · exfalso
        have hlt : jp < jq := by
          have hv : (Fin.castAdd 2 jp).val < (Fin.castAdd 2 jq).val := hpq
          rw [Fin.val_castAdd, Fin.val_castAdd] at hv
          exact hv
        have hfpq' : eS jq < eS jp := by
          simpa only [f, finSumFinEquiv_apply_left, Fin.append_left] using hfpq
        exact not_lt_of_ge (eS.strictMono hlt).le hfpq'
      · simp only [f, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          Fin.append_left, Fin.append_right] at hfpq
        fin_cases jq
        · exact Or.inl ⟨jp, hfpq, rfl, rfl⟩
        · exact Or.inr ⟨jp, hfpq, rfl, rfl⟩
      · exfalso
        have hval : (Fin.natAdd k jp).val < (Fin.castAdd 2 jq).val := hpq
        rw [Fin.val_natAdd, Fin.val_castAdd] at hval
        omega
      · exfalso
        have hval : (Fin.natAdd k jp).val < (Fin.natAdd k jq).val := hpq
        rw [Fin.val_natAdd, Fin.val_natAdd] at hval
        have hj0 : jp = 0 := Fin.ext (by omega)
        have hj1 : jq = 1 := Fin.ext (by omega)
        subst hj0; subst hj1
        have hfpq' : y < x := by
          simpa only [f, finSumFinEquiv_apply_right, Fin.append_right, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one] using hfpq
        exact not_lt_of_ge hxy.le hfpq'
    · rintro (⟨j, hj, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩)
      · have hlt : Fin.castAdd 2 j < Fin.natAdd k 0 := by rw [Fin.lt_def]; simp
        exact ⟨hlt, (hinv_iff _ _ hlt).mpr
          (by simpa [f, Fin.append_left, Fin.append_right] using hj)⟩
      · have hlt : Fin.castAdd 2 j < Fin.natAdd k 1 := by
          rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
        exact ⟨hlt, (hinv_iff _ _ hlt).mpr
          (by simpa [f, Fin.append_left, Fin.append_right] using hj)⟩
  have hdisj : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    intro pair hp1 hp2
    simp only [P₁, P₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    obtain ⟨_, _, rfl⟩ := hp1
    obtain ⟨_, _, hEq⟩ := hp2
    have h2 := congr_arg Fin.val (Prod.mk.inj hEq).2
    simp only [Fin.val_natAdd, Fin.val_zero, Fin.val_one] at h2; omega
  have hcard_filter : ∀ z : Fin n,
      (Finset.univ.filter fun j : Fin k ↦ z < eS j).card = (S.filter (z < ·)).card := fun z ↦ by
    have himg : (Finset.univ.filter fun j : Fin k ↦ z < eS j).image eS = S.filter (z < ·) := by
      ext t; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨j, hj, h⟩ ↦ h ▸ ⟨S.orderEmbOfFin_mem hS j, hj⟩, fun ⟨htS, hzt⟩ ↦ ?_⟩
      rw [← Finset.image_orderEmbOfFin_univ S hS] at htS
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp htS; exact ⟨j, hzt, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ eS.injective]
  have hcard_inv : (Finset.univ.inversions σ).card =
      (S.filter (x < ·)).card + (S.filter (y < ·)).card := by
    rw [hinv_eq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.castAdd_injective k 2 (Prod.mk.inj h).1),
      Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.castAdd_injective k 2 (Prod.mk.inj h).1),
      hcard_filter x, hcard_filter y]
  have hsign : (Equiv.Perm.sign σ : K) =
      (-1 : K) ^ ((S.filter (x < ·)).card + (S.filter (y < ·)).card) := by
    rw [TauCeti.sign_eq_neg_one_pow_card_inversion, hcard_inv]; push_cast; rfl
  change (A.submatrix id eT).det = _
  rw [hdet_perm, hsign, ← mul_assoc, ← mul_pow]
  norm_num

/-- **Sorted three-term Grassmann–Plücker identity**: for any `(k + 2) × n` matrix `A` over a field
`K`, a `k`-element column set `S : Finset (Fin n)`, and four columns `a < b < c < d` outside `S`,
the sorted maximal minors satisfy
`det(S ∪ {a, c}) * det(S ∪ {b, d}) =`
`det(S ∪ {a, b}) * det(S ∪ {c, d}) + det(S ∪ {a, d}) * det(S ∪ {b, c})`. -/
theorem det_plucker_three_term_sorted {K : Type*} [Field K] {k n : ℕ}
    (A : Matrix (Fin (k + 2)) (Fin n) K) (S : Finset (Fin n)) (hS : S.card = k)
    {a b c d : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (ha : a ∉ S) (hb : b ∉ S) (hc : c ∉ S) (hd : d ∉ S)
    (hac : (insert a (insert c S)).card = k + 2)
    (hbd : (insert b (insert d S)).card = k + 2)
    (h_ab : (insert a (insert b S)).card = k + 2)
    (h_cd : (insert c (insert d S)).card = k + 2)
    (had : (insert a (insert d S)).card = k + 2)
    (h_bc : (insert b (insert c S)).card = k + 2) :
    (A.submatrix id ((insert a (insert c S)).orderEmbOfFin hac)).det *
        (A.submatrix id ((insert b (insert d S)).orderEmbOfFin hbd)).det =
      (A.submatrix id ((insert a (insert b S)).orderEmbOfFin h_ab)).det *
          (A.submatrix id ((insert c (insert d S)).orderEmbOfFin h_cd)).det +
        (A.submatrix id ((insert a (insert d S)).orderEmbOfFin had)).det *
          (A.submatrix id ((insert b (insert c S)).orderEmbOfFin h_bc)).det := by
  rw [det_submatrix_orderEmbOfFin_insert_two A S hS (hab.trans hbc) ha hc hac,
    det_submatrix_orderEmbOfFin_insert_two A S hS (hbc.trans hcd) hb hd hbd,
    det_submatrix_orderEmbOfFin_insert_two A S hS hab ha hb h_ab,
    det_submatrix_orderEmbOfFin_insert_two A S hS hcd hc hd h_cd,
    det_submatrix_orderEmbOfFin_insert_two A S hS ((hab.trans hbc).trans hcd) ha hd had,
    det_submatrix_orderEmbOfFin_insert_two A S hS hbc hb hc h_bc]
  let ia := (S.filter (a < ·)).card; let ib := (S.filter (b < ·)).card
  let ic := (S.filter (c < ·)).card; let id' := (S.filter (d < ·)).card
  let ε : K := (-1 : K) ^ (ia + ib + ic + id')
  have hpl := det_plucker_three_term A (S.orderEmbOfFin hS) a b c d
  have hpow1 : (-1 : K) ^ (ia + ic) * (-1 : K) ^ (ib + id') = ε := by
    rw [← pow_add]; congr 1; omega
  have hpow2 : (-1 : K) ^ (ia + ib) * (-1 : K) ^ (ic + id') = ε := by
    rw [← pow_add]; congr 1; omega
  have hpow3 : (-1 : K) ^ (ia + id') * (-1 : K) ^ (ib + ic) = ε := by
    rw [← pow_add]; congr 1; omega
  calc
    ((-1 : K) ^ (ia + ic) * (A.submatrix id (Fin.append (S.orderEmbOfFin hS) ![a, c])).det) *
        ((-1 : K) ^ (ib + id') * (A.submatrix id (Fin.append (S.orderEmbOfFin hS) ![b, d])).det)
        = ((-1 : K) ^ (ia + ic) * (-1 : K) ^ (ib + id')) *
            ((A.submatrix id (Fin.append (S.orderEmbOfFin hS) ![a, c])).det *
              (A.submatrix id (Fin.append (S.orderEmbOfFin hS) ![b, d])).det) := by ring
    _ = ε * ((A.submatrix id (Fin.append (S.orderEmbOfFin hS) ![a, b])).det *
              (A.submatrix id (Fin.append (S.orderEmbOfFin hS) ![c, d])).det +
            (A.submatrix id (Fin.append (S.orderEmbOfFin hS) ![a, d])).det *
              (A.submatrix id (Fin.append (S.orderEmbOfFin hS) ![b, c])).det) := by
          rw [hpow1, hpl]
    _ = ((-1 : K) ^ (ia + ib) * (-1 : K) ^ (ic + id')) *
          ((A.submatrix id (Fin.append (S.orderEmbOfFin hS) ![a, b])).det *
            (A.submatrix id (Fin.append (S.orderEmbOfFin hS) ![c, d])).det) +
        ((-1 : K) ^ (ia + id') * (-1 : K) ^ (ib + ic)) *
          ((A.submatrix id (Fin.append (S.orderEmbOfFin hS) ![a, d])).det *
            (A.submatrix id (Fin.append (S.orderEmbOfFin hS) ![b, c])).det) := by
          rw [hpow2, hpow3, mul_add]
    _ = _ := by ring

end PluckerThreeTerm

end PaperLib.Matrix

/-! ### 3. Dependent Hyperplanes of Paving Positroids -/

namespace PaperLib.Matroid

open _root_.Matroid
open PaperLib.Matrix PaperLib.Fin

section PavingPositroidHyperplanes

private lemma range_orderEmbOfFin_coe {α : Type*} [LinearOrder α] {s : Finset α} {k : ℕ}
    (hs : s.card = k) : Set.range (s.orderEmbOfFin hs) = (s : Set α) := by
  ext x
  simp only [Set.mem_range, Finset.mem_coe]
  refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ s.orderEmbOfFin_mem hs i, fun hx ↦ ?_⟩
  rw [← Finset.image_orderEmbOfFin_univ s hs] at hx
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨i, rfl⟩

private lemma insert_two_card {α : Type*} [DecidableEq α] {S : Finset α} {k : ℕ}
    (hS : S.card = k) {x y : α} (hxy : x ≠ y) (hx : x ∉ S) (hy : y ∉ S) :
    (insert x (insert y S)).card = k + 2 := by
  rw [Finset.card_insert_of_notMem (by simp [hxy, hx]), Finset.card_insert_of_notMem hy, hS]

private lemma isBase_insert_two_of_isPaving_isHyperplane {n : ℕ} {M : Matroid (Fin n)}
    (hME : M.E = Set.univ) (hpav : M.IsPaving) {H : Set (Fin n)} (hH : M.IsHyperplane H)
    {S : Finset (Fin n)} (hSH : (S : Set (Fin n)) ⊆ H) (hScard : S.card + 2 = M.rank)
    {x y : Fin n} (hxy : x ≠ y) (hx : x ∉ S) (hy : y ∉ S)
    (hmem : (x ∈ H ∧ y ∉ H) ∨ (x ∉ H ∧ y ∈ H)) :
    M.IsBase ((insert x (insert y S) : Finset (Fin n)) : Set (Fin n)) := by
  have : M.Finite := ⟨Set.toFinite M.E⟩
  rw [hpav.isBase_iff_forall_isHyperplane (by rw [hME]; exact Set.subset_univ _)]
  refine ⟨Finset.finite_toSet _, ?_, fun H' hH' _ hsub ↦ ?_⟩
  · rw [Set.ncard_coe_finset, insert_two_card rfl hxy hx hy, hScard]
  · by_cases hEq : H' = H
    · subst hEq
      rcases hmem with ⟨_, hyH⟩ | ⟨hxH, _⟩
      · exact hyH (hsub (by simp))
      · exact hxH (hsub (by simp))
    · have hinter : (H' ∩ H).ncard + 2 ≤ M.rank :=
        hpav.ncard_inter_le_rank_sub_two hH' hH hEq
      have hcard_le : ∀ {z : Fin n}, z ∈ H → z ∉ S → z ∈ H' → False := by
        intro z hzH hzS hzH'
        have hsub_inter : ((insert z S : Finset (Fin n)) : Set (Fin n)) ⊆ H' ∩ H := by
          intro w hw
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hw
          rcases hw with rfl | hwS
          · exact ⟨hzH', hzH⟩
          · exact ⟨hsub (by simp [hwS]), hSH hwS⟩
        have hle := Set.ncard_le_ncard hsub_inter (Set.toFinite _)
        rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem hzS] at hle
        omega
      rcases hmem with ⟨hxH, _⟩ | ⟨_, hyH⟩
      · exact hcard_le hxH hx (hsub (by simp))
      · exact hcard_le hyH hy (hsub (by simp))

/-- Every dependent hyperplane `H` of a paving positroid `M` on `Fin n` with `2 ≤ M.rank` is a
cyclic interval in `Fin n`. -/
theorem IsPositroid.isCyclicInterval_of_isHyperplane_of_isPaving
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} {M : Matroid (Fin n)} (hpos : IsPositroid K M) (hpav : M.IsPaving)
    (hr : 2 ≤ M.rank) {H : Set (Fin n)} (hH : M.IsHyperplane H) (hdep : M.Dep H) :
    IsCyclicInterval H := by
  classical
  have : M.Finite := ⟨Set.toFinite M.E⟩
  obtain ⟨hME, r, A, hTNN, hrk, hMA⟩ := hpos
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  rw [isCyclicInterval_iff_no_alternating]
  rintro ⟨a, b, c, d, hab, hbc, hcd, halt⟩
  have hHcard : k + 2 ≤ H.ncard := by
    obtain ⟨C, hCH, hC⟩ := hdep.exists_isCircuit_subset
    have hCrk : M.rank ≤ C.ncard := (isPaving_iff_forall_ncard_ge_rank.mp hpav) C hC
    have hle := Set.ncard_le_ncard hCH (Set.toFinite H)
    omega
  have hdet_pos : ∀ (T : Finset (Fin n)) (hT : T.card = k + 2),
      M.IsBase (T : Set (Fin n)) → 0 < (A.submatrix id (T.orderEmbOfFin hT)).det := by
    intro T hT hB
    rw [hMA] at hB
    have hne : (A.submatrix id (T.orderEmbOfFin hT)).det ≠ 0 :=
      (Matrix.colMatroid_indep_range_iff_det_ne_zero A
        (T.orderEmbOfFin hT).injective).mp ((range_orderEmbOfFin_coe hT).symm ▸ hB.indep)
    exact lt_of_le_of_ne (hTNN (T.orderEmbOfFin hT)) hne.symm
  have hdet_zero : ∀ (T : Finset (Fin n)) (hT : T.card = k + 2),
      (T : Set (Fin n)) ⊆ H → (A.submatrix id (T.orderEmbOfFin hT)).det = 0 := by
    intro T hT hTH
    by_contra hne
    have hB : M.IsBase (T : Set (Fin n)) := by
      rw [hMA, ← range_orderEmbOfFin_coe hT]
      exact Matrix.colMatroid_isBase_of_det_ne_zero A hne
    exact hH.not_spanning (hB.spanning.superset hTH hH.subset_ground)
  have hcontradict : ∀ {p q : Fin n}, p ∈ H → q ∈ H → p ≠ q →
      ((a ∈ H ∧ b ∉ H) ∨ (a ∉ H ∧ b ∈ H)) →
      ((c ∈ H ∧ d ∉ H) ∨ (c ∉ H ∧ d ∈ H)) →
      ((a ∈ H ∧ d ∉ H) ∨ (a ∉ H ∧ d ∈ H)) →
      ((b ∈ H ∧ c ∉ H) ∨ (b ∉ H ∧ c ∈ H)) →
      ((p = a ∧ q = c) ∨ (p = b ∧ q = d)) → False := by
    intro p q hpH hqH hpq h_ab_m h_cd_m h_ad_m h_bc_m hpq_eq
    let Hf : Finset (Fin n) := (Set.toFinite H).toFinset
    have hHf_card : k + 2 ≤ Hf.card := by
      rwa [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    have hrest_card : k ≤ ((Hf.erase p).erase q).card := by
      have h1 : (Hf.erase p).card = Hf.card - 1 :=
        Finset.card_erase_of_mem ((Set.Finite.mem_toFinset _).mpr hpH)
      have h2 : ((Hf.erase p).erase q).card = (Hf.erase p).card - 1 :=
        Finset.card_erase_of_mem
          (Finset.mem_erase.mpr ⟨hpq.symm, (Set.Finite.mem_toFinset _).mpr hqH⟩)
      omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hrest_card
    have hSH : (S : Set (Fin n)) ⊆ H := fun x hx ↦
      (Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hSsub hx)))
    have hpS : p ∉ S := fun h ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hSsub h))).1 rfl
    have hqS : q ∉ S := fun h ↦ (Finset.mem_erase.mp (hSsub h)).1 rfl
    have hnotS : ∀ z : Fin n, z ∉ H → z ∉ S := fun z hz h ↦ hz (hSH h)
    have hdisj : a ∉ S ∧ b ∉ S ∧ c ∉ S ∧ d ∉ S := by
      rcases hpq_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hpS, hnotS b (h_ab_m.elim And.right (fun h ↦ absurd hpH h.1)), hqS,
          hnotS d (h_cd_m.elim And.right (fun h ↦ absurd hqH h.1))⟩
      · exact ⟨hnotS a (h_ab_m.elim (fun h ↦ absurd hpH h.2) And.left), hpS,
          hnotS c (h_cd_m.elim (fun h ↦ absurd hqH h.2) And.left), hqS⟩
    obtain ⟨haS, hbS, hcS, hdS⟩ := hdisj
    have h_ac := insert_two_card hScard (hab.trans hbc).ne haS hcS
    have h_bd := insert_two_card hScard (hbc.trans hcd).ne hbS hdS
    have h_ab := insert_two_card hScard hab.ne haS hbS
    have h_cd := insert_two_card hScard hcd.ne hcS hdS
    have h_ad := insert_two_card hScard ((hab.trans hbc).trans hcd).ne haS hdS
    have h_bc := insert_two_card hScard hbc.ne hbS hcS
    have hpl := det_plucker_three_term_sorted A S hScard hab hbc hcd haS hbS hcS hdS
      h_ac h_bd h_ab h_cd h_ad h_bc
    have hScard_rk : S.card + 2 = M.rank := by omega
    have hp_ab := hdet_pos _ h_ab (isBase_insert_two_of_isPaving_isHyperplane hME hpav hH hSH
      hScard_rk hab.ne haS hbS h_ab_m)
    have hp_cd := hdet_pos _ h_cd (isBase_insert_two_of_isPaving_isHyperplane hME hpav hH hSH
      hScard_rk hcd.ne hcS hdS h_cd_m)
    have hp_ad := hdet_pos _ h_ad (isBase_insert_two_of_isPaving_isHyperplane hME hpav hH hSH
      hScard_rk ((hab.trans hbc).trans hcd).ne haS hdS h_ad_m)
    have hp_bc := hdet_pos _ h_bc (isBase_insert_two_of_isPaving_isHyperplane hME hpav hH hSH
      hScard_rk hbc.ne hbS hcS h_bc_m)
    have hlhs0 :
        (A.submatrix id ((insert a (insert c S)).orderEmbOfFin h_ac)).det *
          (A.submatrix id ((insert b (insert d S)).orderEmbOfFin h_bd)).det = 0 := by
      rcases hpq_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hdet_zero _ h_ac (by
            intro x hx; simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
            rcases hx with rfl | rfl | hxS
            · exact hpH
            · exact hqH
            · exact hSH hxS), zero_mul]
      · rw [hdet_zero _ h_bd (by
            intro x hx; simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
            rcases hx with rfl | rfl | hxS
            · exact hpH
            · exact hqH
            · exact hSH hxS), mul_zero]
    rw [hlhs0] at hpl
    exact (add_pos (mul_pos hp_ab hp_cd) (mul_pos hp_ad hp_bc)).ne hpl
  rcases halt with ⟨haH, hbH, hcH, hdH⟩ | ⟨haH, hbH, hcH, hdH⟩
  · exact hcontradict haH hcH (hab.trans hbc).ne (Or.inl ⟨haH, hbH⟩) (Or.inl ⟨hcH, hdH⟩)
      (Or.inl ⟨haH, hdH⟩) (Or.inr ⟨hbH, hcH⟩) (Or.inl ⟨rfl, rfl⟩)
  · exact hcontradict hbH hdH (hbc.trans hcd).ne (Or.inr ⟨haH, hbH⟩) (Or.inr ⟨hcH, hdH⟩)
      (Or.inr ⟨haH, hdH⟩) (Or.inl ⟨hbH, hcH⟩) (Or.inr ⟨rfl, rfl⟩)

/-- Sharpness counterexample showing `2 ≤ M.rank` cannot be omitted in
`PaperLib.Matroid.IsPositroid.isCyclicInterval_of_isHyperplane_of_isPaving`: on `Fin 4`, the
rank-`1` paving positroid realized by `![0, 1, 0, 1]` has dependent hyperplane `{0, 2}`, which is
not a cyclic interval. -/
theorem exists_isPositroid_isPaving_rank_one_not_isCyclicInterval
    (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ∃ (M : Matroid (Fin 4)) (H : Set (Fin 4)),
      IsPositroid K M ∧ M.IsPaving ∧ M.rank = 1 ∧ M.IsHyperplane H ∧ M.Dep H ∧
        ¬ IsCyclicInterval H := by
  let A : Matrix (Fin 1) (Fin 4) K := Matrix.of fun _ j ↦ if j = 1 ∨ j = 3 then 1 else 0
  let M : Matroid (Fin 4) := A.colMatroid
  have hTNN : IsTotallyNonnegMaximal A := fun e ↦ by
    rw [Matrix.det_unique]; change 0 ≤ A 0 (e 0); simp only [A, Matrix.of_apply]
    split_ifs <;> [exact zero_le_one; exact le_rfl]
  have hbase_of : ∀ j : Fin 4, (j = 1 ∨ j = 3) → M.IsBase ({j} : Set (Fin 4)) := fun j hj ↦ by
    have hdet : (A.submatrix id (fun _ : Fin 1 ↦ j)).det ≠ 0 := by
      rw [Matrix.det_unique]; change A 0 j ≠ 0; simp [A, hj]
    have hrange : Set.range (fun _ : Fin 1 ↦ j) = ({j} : Set (Fin 4)) := by ext x; simp
    rw [← hrange]
    exact Matrix.colMatroid_isBase_of_det_ne_zero A hdet
  have hrk : M.rank = 1 := by
    have hnc := (hbase_of 1 (Or.inl rfl)).ncard_eq_rank
    simpa using hnc.symm
  have hpos : IsPositroid K M := isPositroid_colMatroid hTNN hrk
  have hpav : M.IsPaving := by
    rw [isPaving_iff_forall_ncard_ge_rank]
    intro C hC; rw [hrk]; exact (Set.ncard_pos (Set.toFinite C)).mpr hC.nonempty
  have hH_eq : M.loops = ({0, 2} : Set (Fin 4)) := by
    ext x
    rw [← isLoop_iff, ← singleton_dep, dep_iff, Matrix.colMatroid_ground,
      and_iff_left (Set.subset_univ _)]
    fin_cases x
    · refine iff_of_true ?_ (by simp)
      rw [Matrix.colMatroid_indep_iff]
      intro hind
      exact hind.ne_zero ⟨0, Set.mem_singleton _⟩ (funext fun i ↦ by fin_cases i; simp [A])
    · refine iff_of_false (not_not.mpr (hbase_of 1 (Or.inl rfl)).indep) (by decide)
    · refine iff_of_true ?_ (by simp)
      rw [Matrix.colMatroid_indep_iff]
      intro hind
      exact hind.ne_zero ⟨2, Set.mem_singleton _⟩ (funext fun i ↦ by fin_cases i; simp [A])
    · refine iff_of_false (not_not.mpr (hbase_of 3 (Or.inr rfl)).indep) (by decide)
  have hHyp : M.IsHyperplane ({0, 2} : Set (Fin 4)) := by
    rw [← hH_eq, isHyperplane_iff_rk_add_one_eq_rank]
    exact ⟨M.isFlat_closure ∅, by rw [show M.loops = M.closure ∅ from rfl, rk_closure_eq, rk_empty,
      zero_add, hrk]⟩
  have hDep : M.Dep ({0, 2} : Set (Fin 4)) := by
    rw [dep_iff, Matrix.colMatroid_ground, and_iff_left (Set.subset_univ _)]
    intro hind
    have h0loop : M.IsLoop (0 : Fin 4) := by rw [isLoop_iff, hH_eq]; simp
    exact h0loop.dep.not_indep (hind.subset (by simp))
  have hnotCyc : ¬ IsCyclicInterval ({0, 2} : Set (Fin 4)) := by
    rw [isCyclicInterval_iff_no_alternating]; push Not
    exact ⟨0, 1, 2, 3, by decide, by decide, by decide,
      Or.inl ⟨by simp, by decide, by simp, by decide⟩⟩
  exact ⟨M, {0, 2}, hpos, hpav, hrk, hHyp, hDep, hnotCyc⟩

end PavingPositroidHyperplanes

/-! ### 4. Coloop Deletion Preserves Positroids -/

section ColoopDeletion

/-- Canonical isomorphism between `M ＼ {c}` and `(M ＼ {c}).comap c.succAbove` when `M.E = Set.univ`
on `Fin (n + 1)`. -/
noncomputable def deleteColoopSuccAboveIso {n : ℕ} {M : Matroid (Fin (n + 1))}
    (hME : M.E = Set.univ) (c : Fin (n + 1)) :
    (M ＼ {c}).Iso ((M ＼ {c}).comap c.succAbove) := by
  let inv : ((M ＼ {c}).comap c.succAbove).E → (M ＼ {c}).E := fun y ↦
    ⟨c.succAbove y.1, by rw [delete_ground, hME]; exact ⟨Set.mem_univ _, Fin.succAbove_ne c y.1⟩⟩
  have hbij : Bijective inv := by
    refine ⟨fun y₁ y₂ h ↦ Subtype.ext (c.succAbove_right_injective (congr_arg Subtype.val h)),
      fun x ↦ ?_⟩
    have hxne : x.1 ≠ c := by
      have hx : x.1 ∈ M.E \ {c} := x.2
      exact hx.2
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hxne
    exact ⟨⟨j, by rw [comap_ground_eq, delete_ground, hME]; exact ⟨trivial, Fin.succAbove_ne c j⟩⟩,
      Subtype.ext hj⟩
  refine
    { toEquiv := (Equiv.ofBijective inv hbij).symm
      mapEquiv_restrictSubtype' := ?_ }
  refine Matroid.ext_indep (by simp) fun I _ ↦ ?_
  rw [mapEquiv_indep_iff, restrictSubtype_indep_iff, restrictSubtype_indep_iff,
    comap_indep_iff, and_iff_left (c.succAbove_right_injective.injOn)]
  have himg : Subtype.val '' ((Equiv.ofBijective inv hbij).symm.symm '' I) =
      c.succAbove '' (Subtype.val '' I) := by
    ext x
    simp only [Set.mem_image, Subtype.exists, Equiv.symm_symm]
    constructor
    · rintro ⟨a, ha, ⟨b, hb, hbI, hba⟩, rfl⟩
      refine ⟨b, ⟨b, hb, hbI, rfl⟩, ?_⟩
      exact congr_arg Subtype.val hba
    · rintro ⟨_, ⟨b, hb, hbI, rfl⟩, rfl⟩
      exact ⟨c.succAbove b, by rw [delete_ground, hME]; exact ⟨trivial, Fin.succAbove_ne c b⟩,
        ⟨b, hb, hbI, Subtype.ext rfl⟩, rfl⟩
  rw [himg]

private lemma det_insert_col_last_row {K : Type*} [CommRing K] {k n : ℕ}
    (A' : Matrix (Fin (k + 1)) (Fin (n + 1)) K) (c : Fin (n + 1))
    (hcol_c : ∀ i : Fin (k + 1), A' i c = if i = Fin.last k then 1 else 0)
    (hrow_last : ∀ j : Fin (n + 1), j ≠ c → A' (Fin.last k) j = 0)
    (e : Fin k ↪o Fin n) :
    let B : Matrix (Fin k) (Fin n) K :=
      Matrix.of fun i j ↦
        (if c < c.succAbove j then (-1 : K) else 1) * A' i.castSucc (c.succAbove j)
    let T : Finset (Fin (n + 1)) := insert c (Finset.univ.image (c.succAbove ∘ e))
    ∀ hT : T.card = k + 1,
      (B.submatrix id e).det = (A'.submatrix id (T.orderEmbOfFin hT)).det := by
  intro B T hT
  let eT : Fin (k + 1) ↪o Fin (n + 1) := T.orderEmbOfFin hT
  have hcT : c ∈ T := Finset.mem_insert_self c _
  have hc_ex : ∃ p : Fin (k + 1), eT p = c := by
    rw [← Finset.image_orderEmbOfFin_univ T hT] at hcT
    obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hcT; exact ⟨p, hp⟩
  obtain ⟨p, hp⟩ := hc_ex
  have heT_succAbove : ∀ i : Fin k, eT (p.succAbove i) = c.succAbove (e i) := by
    let f₁ : Fin k ↪o Fin (n + 1) := (Fin.succAboveOrderEmb p).trans eT
    let f₂ : Fin k ↪o Fin (n + 1) := e.trans (Fin.succAboveOrderEmb c)
    have hrange : Set.range f₁ = Set.range f₂ := by
      ext x
      simp only [Set.mem_range, f₁, f₂, RelEmbedding.trans_apply, Fin.succAboveOrderEmb_apply]
      constructor
      · rintro ⟨i, rfl⟩
        have hmem : eT (p.succAbove i) ∈ T := T.orderEmbOfFin_mem hT _
        have hne : eT (p.succAbove i) ≠ c :=
          fun h ↦ Fin.succAbove_ne p i (eT.injective (h.trans hp.symm))
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hmem).resolve_left hne)
        exact ⟨j, hj⟩
      · rintro ⟨j, rfl⟩
        have hmem : c.succAbove (e j) ∈ T :=
          Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
        rw [← Finset.image_orderEmbOfFin_univ T hT] at hmem
        obtain ⟨q, -, hq⟩ := Finset.mem_image.mp hmem
        have hqp : q ≠ p := fun h ↦ Fin.succAbove_ne c (e j) (by rw [← hq, h, hp])
        obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hqp
        exact ⟨i, hq⟩
    have hcard : (Finset.univ.image f₁).card = k := by
      rw [Finset.card_image_of_injective _ f₁.injective, Finset.card_univ, Fintype.card_fin]
    have h1 : (⇑f₁ : Fin k → Fin (n + 1)) = ⇑((Finset.univ.image f₁).orderEmbOfFin hcard) :=
      Finset.orderEmbOfFin_unique hcard (fun i ↦ Finset.mem_image_of_mem f₁ (Finset.mem_univ i))
        f₁.strictMono
    have h2 : (⇑f₂ : Fin k → Fin (n + 1)) = ⇑((Finset.univ.image f₁).orderEmbOfFin hcard) :=
      Finset.orderEmbOfFin_unique hcard (fun i ↦ by
        obtain ⟨j, hj⟩ := show f₂ i ∈ Set.range f₁ from hrange ▸ ⟨i, rfl⟩
        exact hj ▸ Finset.mem_image_of_mem f₁ (Finset.mem_univ j)) f₂.strictMono
    intro i
    exact congr_fun (h1.trans h2.symm) i
  have hdet_A' : (A'.submatrix id eT).det =
      (-1 : K) ^ (k + p.val) *
        (A'.submatrix Fin.castSucc (fun i : Fin k ↦ c.succAbove (e i))).det := by
    rw [Matrix.det_succ_row _ (Fin.last k), Finset.sum_eq_single p]
    · have hsub : (A'.submatrix id eT).submatrix (Fin.last k).succAbove p.succAbove =
          A'.submatrix Fin.castSucc (fun i : Fin k ↦ c.succAbove (e i)) := by
        ext i j; simp [Matrix.submatrix_apply, Fin.succAbove_last, heT_succAbove]
      rw [hsub]; simp [Matrix.submatrix_apply, hp, hcol_c, Fin.val_last]
    · intro q _ hqp
      simp [Matrix.submatrix_apply, hrow_last (eT q) (fun h ↦ hqp (eT.injective (h.trans hp.symm)))]
    · intro hp_abs; exact absurd (Finset.mem_univ p) hp_abs
  let sgn : Fin k → K := fun j ↦ if c < c.succAbove (e j) then -1 else 1
  have hB_diag : B.submatrix id e =
      (A'.submatrix Fin.castSucc (fun j : Fin k ↦ c.succAbove (e j))) * Matrix.diagonal sgn := by
    ext i j; simp [B, sgn, Matrix.mul_diagonal, mul_comm]
  have hcount : (Finset.univ.filter fun j : Fin k ↦ c < c.succAbove (e j)).card = k - p.val := by
    have hfilt : (Finset.univ.filter fun j : Fin k ↦ c < c.succAbove (e j)) =
        Finset.univ.filter fun j : Fin k ↦ p.val ≤ j.val := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← heT_succAbove j, ← hp, eT.lt_iff_lt, Fin.lt_def]
      by_cases h : j.castSucc < p
      · rw [Fin.succAbove_of_castSucc_lt p j h]
        simp only [Fin.lt_def, Fin.val_castSucc] at h ⊢; omega
      · rw [Fin.succAbove_of_le_castSucc p j (le_of_not_gt h)]
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h ⊢; omega
    rw [hfilt]
    have hbij : (Finset.univ.filter fun j : Fin k ↦ p.val ≤ j.val).card =
        (Finset.Ico p.val k).card :=
      Finset.card_bij (fun j _ ↦ j.val)
        (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
    rw [hbij, Nat.card_Ico]
  have hprod_sgn : (∏ j : Fin k, sgn j) = (-1 : K) ^ (k - p.val) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun j : Fin k ↦ c < c.succAbove (e j))]
    have h1 : ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ c < c.succAbove (e j)), sgn j =
        (-1 : K) ^ (k - p.val) := by
      calc
        ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ c < c.succAbove (e j)), sgn j
            = ∏ _j ∈ Finset.univ.filter (fun j : Fin k ↦ c < c.succAbove (e j)), (-1 : K) :=
          Finset.prod_congr rfl fun j hj ↦ by simp [sgn, (Finset.mem_filter.mp hj).2]
        _ = (-1 : K) ^ (k - p.val) := by rw [Finset.prod_const, hcount]
    have h2 : ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ ¬ c < c.succAbove (e j)), sgn j = 1 :=
      Finset.prod_eq_one fun j hj ↦ by simp [sgn, (Finset.mem_filter.mp hj).2]
    rw [h1, h2, mul_one]
  have hpow_eq : (-1 : K) ^ (k - p.val) = (-1 : K) ^ (k + p.val) := by
    have hp_le : p.val ≤ k := Nat.le_of_lt_succ p.isLt
    rw [show k + p.val = (k - p.val) + 2 * p.val by omega, pow_add, pow_mul]; norm_num
  rw [hB_diag, Matrix.det_mul, Matrix.det_diagonal, hprod_sgn, hpow_eq, hdet_A', mul_comm]

private lemma exists_tnn_isolated_coloop {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {k n : ℕ} (hk : 1 ≤ k) {M : Matroid (Fin (n + 1))}
    (hME : M.E = Set.univ) (hrk : M.rank = k + 1)
    (A : Matrix (Fin (k + 1)) (Fin (n + 1)) K) (hTNN : IsTotallyNonnegMaximal A)
    (hMA : M = A.colMatroid) {c : Fin (n + 1)} (hc : M.IsColoop c) :
    ∃ A' : Matrix (Fin (k + 1)) (Fin (n + 1)) K,
      IsTotallyNonnegMaximal A' ∧ A'.colMatroid = M ∧
      (∀ i : Fin (k + 1), A' i c = if i = Fin.last k then 1 else 0) ∧
      (∀ j : Fin (n + 1), j ≠ c → A' (Fin.last k) j = 0) := by
  classical
  have : M.Finite := ⟨Set.toFinite M.E⟩
  let colVec : Fin (n + 1) → (Fin (k + 1) → K) := fun j i ↦ A i j
  let W : Submodule K (Fin (k + 1) → K) := Submodule.span K (colVec '' (Set.univ \ {c}))
  have hW_rk : Module.finrank K W = k := by
    have h1 : M.rk (Set.univ \ {c}) = k := by
      have hdel := hc.deleteElem_rank_add_one_eq
      have h2 : (M ＼ {c}).rank = M.rk (Set.univ \ {c}) := by
        rw [← rk_ground, delete_ground, hME, delete_rk_eq, Set.sdiff_sdiff, Set.union_self]
      omega
    rwa [hMA, Matrix.colMatroid_rk_eq_finrank] at h1
  let bW : Module.Basis (Fin k) K W := (Module.finBasis K W).reindex (finCongr hW_rk)
  have hc_notMem : colVec c ∉ W := fun hmem ↦ by
    have hrk_ins : M.rk (insert c (Set.univ \ {c})) = M.rk (Set.univ \ {c}) := by
      rw [hMA, Matrix.colMatroid_rk_eq_finrank, Matrix.colMatroid_rk_eq_finrank,
        Set.image_insert_eq, Submodule.span_insert_eq_span hmem]
    have hcl : c ∈ M.closure (Set.univ \ {c}) :=
      (mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) (by rw [hME]; trivial)).mpr hrk_ins
    exact ((isColoop_iff_notMem_closure_compl (by rw [hME]; trivial)).mp hc) (by rwa [hME])
  let v : Fin (k + 1) → (Fin (k + 1) → K) :=
    Fin.snoc (fun i : Fin k ↦ (bW i : Fin (k + 1) → K)) (colVec c)
  have hv_ind : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro g hsum
    have hsum_split : (∑ j : Fin k, g j.castSucc • (bW j : Fin (k + 1) → K)) +
        g (Fin.last k) • colVec c = 0 := by
      rw [Fin.sum_univ_castSucc] at hsum; simpa [v, Fin.snoc_castSucc, Fin.snoc_last] using hsum
    have hlast : g (Fin.last k) = 0 := by
      by_contra hne
      have h1 : g (Fin.last k) • colVec c =
          -(∑ j : Fin k, g j.castSucc • (bW j : Fin (k + 1) → K)) :=
        eq_neg_of_add_eq_zero_right hsum_split
      have hvec : colVec c =
          (-(g (Fin.last k))⁻¹) • ∑ j : Fin k, g j.castSucc • (bW j : Fin (k + 1) → K) := by
        calc
          colVec c = (g (Fin.last k))⁻¹ • (g (Fin.last k) • colVec c) := by
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
          _ = (-(g (Fin.last k))⁻¹) • ∑ j : Fin k, g j.castSucc • (bW j : Fin (k + 1) → K) := by
            rw [h1, smul_neg, neg_smul]
      exact hc_notMem (hvec ▸ W.smul_mem _ (W.sum_mem fun j _ ↦ W.smul_mem _ (bW j).2))
    rw [hlast, zero_smul, add_zero] at hsum_split
    exact Fin.lastCases hlast ((Fintype.linearIndependent_iff.mp bW.linearIndependent)
      (fun j ↦ g j.castSucc) (Subtype.ext (by simpa using hsum_split)))
  let P₀ : Matrix (Fin (k + 1)) (Fin (k + 1)) K := Matrix.of fun r j ↦ v j r
  have hP₀_det_ne : P₀.det ≠ 0 := by
    rw [← Matrix.nonsingular_iff_det_ne_zero, ← Matrix.linearIndependent_col_iff]
    exact (show P₀.col = v by ext j r; rfl) ▸ hv_ind
  let s₀ : K := if 0 < P₀.det then 1 else -1
  let dvec : Fin (k + 1) → K := fun j ↦ if j = 0 then s₀ else 1
  let P : Matrix (Fin (k + 1)) (Fin (k + 1)) K := P₀ * Matrix.diagonal dvec
  have hP_det_pos : 0 < P.det := by
    have hd : (∏ j : Fin (k + 1), dvec j) = s₀ := by
      rw [Fin.prod_univ_succ]
      simp only [dvec, ↓reduceIte, Fin.succ_ne_zero, Finset.prod_const_one, mul_one]
    rw [Matrix.det_mul, Matrix.det_diagonal, hd, mul_comm]
    by_cases hpos0 : 0 < P₀.det
    · simp [s₀, hpos0]
    · simp [s₀, hpos0, lt_of_le_of_ne (le_of_not_gt hpos0) hP₀_det_ne]
  have hP_unit : IsUnit P.det := isUnit_iff_ne_zero.mpr hP_det_pos.ne'
  have hPinv_det_pos : 0 < P⁻¹.det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_pos.mpr hP_det_pos
  let A' : Matrix (Fin (k + 1)) (Fin (n + 1)) K := P⁻¹ * A
  have hP_col_last : ∀ r : Fin (k + 1), P r (Fin.last k) = colVec c r := fun r ↦ by
    have hne : Fin.last k ≠ (0 : Fin (k + 1)) := fun h ↦ by
      have hv := congr_arg Fin.val h; simp only [Fin.val_last, Fin.val_zero] at hv; omega
    simp [P, P₀, dvec, hne, v, Fin.snoc_last, Matrix.mul_diagonal]
  have hP_col_cast : ∀ j : Fin k, (fun r ↦ P r j.castSucc) ∈ W := fun j ↦ by
    rw [show (fun r ↦ P r j.castSucc) = dvec j.castSucc • (bW j : Fin (k + 1) → K) by
      ext r; simp [P, P₀, v, Fin.snoc_castSucc, Matrix.mul_diagonal, mul_comm]]
    exact W.smul_mem _ (bW j).2
  refine ⟨A', hTNN.mul_left hPinv_det_pos.le,
    by rw [Matrix.colMatroid_mul_of_isUnit_det (isUnit_iff_ne_zero.mpr hPinv_det_pos.ne') A, hMA],
    fun i ↦ ?_, fun j hjc ↦ ?_⟩
  · have hmul : P *ᵥ (Pi.single (Fin.last k) (1 : K)) = colVec c := by
      ext r; simp [Matrix.mulVec_single, hP_col_last]
    have hinv := congr_arg (P⁻¹ *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP_unit, Matrix.one_mulVec] at hinv
    simpa [A', Matrix.mul_apply, Matrix.mulVec, dotProduct, colVec, Pi.single_apply] using
      (congr_fun hinv i).symm
  · have hjW : colVec j ∈ W := Submodule.subset_span ⟨j, ⟨Set.mem_univ _, hjc⟩, rfl⟩
    have hPA' : P * A' = A := by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP_unit, Matrix.one_mul]
    have hcol_eq : colVec j = ∑ i : Fin (k + 1), A' i j • (fun r ↦ P r i) := by
      ext r; simpa [colVec, Matrix.mul_apply, mul_comm] using (congr_fun (congr_fun hPA' r) j).symm
    rw [Fin.sum_univ_castSucc] at hcol_eq
    have hlast_mem : A' (Fin.last k) j • colVec c ∈ W := by
      rw [show A' (Fin.last k) j • colVec c =
          colVec j - ∑ i : Fin k, A' i.castSucc j • (fun r ↦ P r i.castSucc) by
        ext r; have hr := congr_fun hcol_eq r
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
          smul_eq_mul, hP_col_last] at hr ⊢; linarith]
      exact W.sub_mem hjW (W.sum_mem fun i _ ↦ W.smul_mem _ (hP_col_cast i))
    by_contra hne
    exact hc_notMem (by
      rw [show colVec c = (A' (Fin.last k) j)⁻¹ • (A' (Fin.last k) j • colVec c) by
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul]]
      exact W.smul_mem _ hlast_mem)

/-- Deleting a coloop `c` from a positroid `M` on `Fin (n + 1)` and reindexing along `c.succAbove`
produces a positroid `(M ＼ {c}).comap c.succAbove` on `Fin n`. -/
theorem IsPositroid.delete_coloop {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} {M : Matroid (Fin (n + 1))} (hpos : IsPositroid K M) {c : Fin (n + 1)}
    (hc : M.IsColoop c) :
    IsPositroid K ((M ＼ {c}).comap c.succAbove) := by
  classical
  have : M.Finite := ⟨Set.toFinite M.E⟩
  obtain ⟨hME, r, A, hTNN, hrk, hMA⟩ := hpos
  have hr_pos : 1 ≤ r := by have := hc.deleteElem_rank_add_one_eq; omega
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hN_ground : ((M ＼ {c}).comap c.succAbove).E = Set.univ := by
    ext i; simp [comap_ground_eq, delete_ground, hME, Fin.succAbove_ne]
  have hN_rk : ((M ＼ {c}).comap c.succAbove).rank = k := by
    have h1 := (deleteColoopSuccAboveIso hME c).rank_eq
    have h2 := hc.deleteElem_rank_add_one_eq; omega
  cases k with
  | zero =>
    have hEq : (M ＼ {c}).comap c.succAbove = Matroid.unif 0 n := by
      refine Matroid.ext_indep (by rw [hN_ground, Matroid.unif_ground]) fun I _ ↦ ?_
      rw [Matroid.unif_indep_iff]
      simp only [Nat.cast_zero, nonpos_iff_eq_zero, Set.encard_eq_zero]
      refine ⟨fun hI ↦ ?_, fun hI ↦ hI ▸ Matroid.empty_indep _⟩
      have hle := hI.rk_eq_ncard ▸ ((M ＼ {c}).comap c.succAbove).rk_le_rank I
      rw [hN_rk, Nat.le_zero] at hle
      exact (Set.ncard_eq_zero (Set.toFinite I)).mp hle
    rw [hEq]; exact isPositroid_unif K (Nat.zero_le n)
  | succ k' =>
    let k : ℕ := k' + 1
    obtain ⟨A', hA'_TNN, hA'_col, hA'_col_c, hA'_row_last⟩ :=
      exists_tnn_isolated_coloop (Nat.succ_pos k') hME hrk A hTNN hMA hc
    let B : Matrix (Fin k) (Fin n) K :=
      Matrix.of fun i j ↦
        (if c < c.succAbove j then (-1 : K) else 1) * A' i.castSucc (c.succAbove j)
    have hT_card : ∀ e : Fin k ↪o Fin n,
        (insert c (Finset.univ.image (c.succAbove ∘ e))).card = k + 1 := fun e ↦ by
      have hc_not : c ∉ Finset.univ.image (c.succAbove ∘ e) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, not_exists]
        exact fun j hj ↦ Fin.succAbove_ne c (e j) hj
      rw [Finset.card_insert_of_notMem hc_not,
        Finset.card_image_of_injective _ (c.succAbove_right_injective.comp e.injective),
        Finset.card_univ, Fintype.card_fin]
    have hB_TNN : IsTotallyNonnegMaximal B := fun e ↦ by
      rw [det_insert_col_last_row A' c hA'_col_c hA'_row_last e (hT_card e)]
      exact hA'_TNN _
    have hT_coe : ∀ (If : Finset (Fin n)) (hI : If.card = k),
        ((insert c (Finset.univ.image (c.succAbove ∘ If.orderEmbOfFin hI)) :
            Finset (Fin (n + 1))) : Set (Fin (n + 1))) =
          insert c (c.succAbove '' (If : Set (Fin n))) := fun If hI ↦ by
      ext x
      simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_insert_iff, Set.mem_range, Function.comp_apply, Set.mem_image, Finset.mem_coe]
      refine or_congr_right ⟨fun ⟨j, hj⟩ ↦ ⟨If.orderEmbOfFin hI j, If.orderEmbOfFin_mem hI j, hj⟩,
        fun ⟨y, hy, h⟩ ↦ ?_⟩
      have hy' : y ∈ Set.range (If.orderEmbOfFin hI) := (range_orderEmbOfFin_coe hI).symm ▸ hy
      obtain ⟨j, rfl⟩ := hy'
      exact ⟨j, h⟩
    have hdet_B_iff_N : ∀ (If : Finset (Fin n)) (hI : If.card = k),
        (B.submatrix id (If.orderEmbOfFin hI)).det ≠ 0 ↔
          ((M ＼ {c}).comap c.succAbove).IsBase (If : Set (Fin n)) := fun If hI ↦ by
      let e := If.orderEmbOfFin hI
      let T := insert c (Finset.univ.image (c.succAbove ∘ e))
      have hT := hT_card e
      rw [det_insert_col_last_row A' c hA'_col_c hA'_row_last e hT]
      have hdet_iff : (A'.submatrix id (T.orderEmbOfFin hT)).det ≠ 0 ↔
          M.Indep (insert c (c.succAbove '' (If : Set (Fin n)))) := by
        rw [← Matrix.colMatroid_indep_range_iff_det_ne_zero A' (T.orderEmbOfFin hT).injective,
          hA'_col, range_orderEmbOfFin_coe hT, hT_coe If hI]
      rw [hdet_iff]
      refine ⟨fun hT_ind ↦ ?_, fun hBI ↦ ?_⟩
      · have hind_N : ((M ＼ {c}).comap c.succAbove).Indep (If : Set (Fin n)) := by
          rw [comap_indep_iff, delete_indep_iff]
          refine ⟨⟨hT_ind.subset (Set.subset_insert _ _), Set.disjoint_singleton_right.mpr ?_⟩,
            c.succAbove_right_injective.injOn⟩
          rintro ⟨y, -, hy⟩; exact Fin.succAbove_ne c y hy
        obtain ⟨B₀, hB₀, hsub⟩ := hind_N.exists_isBase_superset
        exact (Set.eq_of_subset_of_ncard_le hsub
          (by rw [Set.ncard_coe_finset, hI, hB₀.ncard_eq_rank, hN_rk]) (Set.toFinite B₀)) ▸ hB₀
      · have hdel_ind : (M ＼ {c}).Indep (c.succAbove '' (If : Set (Fin n))) :=
          (comap_indep_iff.mp hBI.indep).1
        refine (delete_indep_iff.mp hdel_ind).1.insert_indep_iff.mpr
          (Or.inl ⟨by rw [hME]; trivial, fun hcl ↦
            ((isColoop_iff_notMem_closure_compl (by rw [hME]; trivial)).mp hc)
              (M.closure_mono (by
                have hsub := hdel_ind.subset_ground; rwa [delete_ground] at hsub) hcl)⟩)
    have hB_rk : B.colMatroid.rank = k := by
      refine le_antisymm (by simpa using Matrix.colMatroid_rank_le B) ?_
      obtain ⟨B₀, hB₀⟩ := ((M ＼ {c}).comap c.succAbove).exists_isBase
      have hB₀_fin : B₀.Finite := Set.toFinite B₀
      have hB₀_card : hB₀_fin.toFinset.card = k := by
        have hnc := hB₀.ncard_eq_rank
        rwa [← hB₀_fin.coe_toFinset, Set.ncard_coe_finset, hN_rk] at hnc
      have hdet0 := (hdet_B_iff_N hB₀_fin.toFinset hB₀_card).mpr (by simpa using hB₀)
      have hnc := (Matrix.colMatroid_isBase_of_det_ne_zero B hdet0).ncard_eq_rank
      rw [Set.ncard_range_of_injective (hB₀_fin.toFinset.orderEmbOfFin hB₀_card).injective,
        Nat.card_eq_fintype_card, Fintype.card_fin] at hnc
      exact hnc.le
    have hB_eq : (M ＼ {c}).comap c.succAbove = B.colMatroid := by
      refine Matroid.ext_isBase (by rw [hN_ground, Matrix.colMatroid_ground]) fun I _ ↦ ?_
      have hIfin : I.Finite := Set.toFinite I
      let If : Finset (Fin n) := hIfin.toFinset
      rw [← hIfin.coe_toFinset]
      constructor
      · intro hBI
        have hIcard : If.card = k := by
          have hnc := hBI.ncard_eq_rank; rwa [Set.ncard_coe_finset, hN_rk] at hnc
        rw [← range_orderEmbOfFin_coe hIcard]
        exact Matrix.colMatroid_isBase_of_det_ne_zero B ((hdet_B_iff_N If hIcard).mpr hBI)
      · intro hBI
        have hIcard : If.card = k := by
          have hnc := hBI.ncard_eq_rank; rwa [Set.ncard_coe_finset, hB_rk] at hnc
        exact (hdet_B_iff_N If hIcard).mp
          ((Matrix.colMatroid_indep_range_iff_det_ne_zero B
            (If.orderEmbOfFin hIcard).injective).mp
              ((range_orderEmbOfFin_coe hIcard).symm ▸ hBI.indep))
    exact ⟨hN_ground, k, B, hB_TNN, hN_rk, hB_eq⟩

private lemma IsPositroid.delete_not_isColoop {K : Type*} [Field K] [PartialOrder K]
    {n : ℕ} {M : Matroid (Fin (n + 1))} (hpos : IsPositroid K M)
    {c : Fin (n + 1)} (hc : ¬ M.IsColoop c) :
    IsPositroid K ((M ＼ {c}).comap c.succAbove) := by
  classical
  have : M.Finite := ⟨Set.toFinite M.E⟩
  obtain ⟨hME, k, A, hTNN, hrk, hMA⟩ := hpos
  let B : Matrix (Fin k) (Fin n) K := A.submatrix id (Fin.succAboveOrderEmb c)
  have hB_TNN : IsTotallyNonnegMaximal B := hTNN.submatrix_col (Fin.succAboveOrderEmb c)
  have hN_ground : ((M ＼ {c}).comap c.succAbove).E = Set.univ := by
    ext i; simp [comap_ground_eq, delete_ground, hME, Fin.succAbove_ne]
  have hN_rk : ((M ＼ {c}).comap c.succAbove).rank = k := by
    rw [← (deleteColoopSuccAboveIso hME c).rank_eq]
    have hE := deleteElem_eRank_eq_of_not_isColoop hc
    rw [rank_def, hE, ← rank_def, hrk]
  have hB_eq : (M ＼ {c}).comap c.succAbove = B.colMatroid := by
    refine Matroid.ext_indep (by rw [hN_ground, Matrix.colMatroid_ground]) fun I _ ↦ ?_
    rw [comap_indep_iff, delete_indep_iff, hMA, Matrix.colMatroid_indep_iff,
      Matrix.colMatroid_indep_iff]
    refine ⟨fun ⟨⟨hAind, _⟩, _⟩ ↦ ?_, fun hBind ↦ ?_⟩
    · exact hAind.comp (fun x : I ↦ ⟨c.succAbove x.1, Set.mem_image_of_mem _ x.2⟩)
        (fun _ _ h ↦ Subtype.ext (c.succAbove_right_injective (congr_arg Subtype.val h)))
    · refine ⟨⟨?_, Set.disjoint_singleton_right.mpr ?_⟩, c.succAbove_right_injective.injOn⟩
      · let e : I ≃ (c.succAbove '' I) :=
          Equiv.ofBijective (fun x : I ↦ ⟨c.succAbove x.1, Set.mem_image_of_mem _ x.2⟩)
            ⟨fun _ _ h ↦ Subtype.ext (c.succAbove_right_injective (congr_arg Subtype.val h)),
              fun ⟨_, a, haI, rfl⟩ ↦ ⟨⟨a, haI⟩, rfl⟩⟩
        have hcomp : (fun y : (c.succAbove '' I) ↦ fun i ↦ A i y.1) =
            (fun x : I ↦ fun i ↦ B i x.1) ∘ e.symm := by
          ext y i; change A i y.1 = A i (c.succAbove (e.symm y).1)
          have h1 : (e (e.symm y)).1 = y.1 := congr_arg Subtype.val (e.apply_symm_apply y)
          exact congr_arg (A i) h1.symm
        rw [hcomp]
        exact hBind.comp e.symm e.symm.injective
      · rintro ⟨y, -, hy⟩; exact Fin.succAbove_ne c y hy
  exact ⟨hN_ground, k, B, hB_TNN, hN_rk, hB_eq⟩

/-- Deleting any element `c` from a positroid `M` on `Fin (n + 1)` and reindexing along
`c.succAbove` produces a positroid `(M ＼ {c}).comap c.succAbove` on `Fin n`. -/
theorem IsPositroid.delete_elem {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} {M : Matroid (Fin (n + 1))} (hpos : IsPositroid K M) (c : Fin (n + 1)) :
    IsPositroid K ((M ＼ {c}).comap c.succAbove) := by
  by_cases hc : M.IsColoop c
  · exact hpos.delete_coloop hc
  · exact hpos.delete_not_isColoop hc

/-- Canonical matroid isomorphism between the restriction `M ↾ (S : Set (Fin n))` and its
order-preserving pullback `(M ↾ (S : Set (Fin n))).comap (S.orderEmbOfFin hm)` on `Fin m`. -/
noncomputable def restrictOrderEmbOfFinIso {n m : ℕ} (M : Matroid (Fin n))
    (S : Finset (Fin n)) (hm : S.card = m) :
    (M ↾ (S : Set (Fin n))).Iso ((M ↾ (S : Set (Fin n))).comap (S.orderEmbOfFin hm)) := by
  let inv : ((M ↾ (S : Set (Fin n))).comap (S.orderEmbOfFin hm)).E →
      (M ↾ (S : Set (Fin n))).E := fun y ↦
    ⟨S.orderEmbOfFin hm y.1, by rw [restrict_ground_eq]; exact S.orderEmbOfFin_mem hm y.1⟩
  have hbij : Bijective inv := by
    refine ⟨fun _ _ h ↦ Subtype.ext ((S.orderEmbOfFin hm).injective (congr_arg Subtype.val h)),
      fun x ↦ ?_⟩
    have hx : x.1 ∈ Set.range (S.orderEmbOfFin hm) := by
      have hxS : x.1 ∈ Finset.univ.image (S.orderEmbOfFin hm) := by
        rw [Finset.image_orderEmbOfFin_univ S hm]; exact x.2
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hxS
      exact ⟨j, hj⟩
    obtain ⟨j, hj⟩ := hx
    exact ⟨⟨j, by rw [comap_ground_eq, restrict_ground_eq]; exact S.orderEmbOfFin_mem hm j⟩,
      Subtype.ext hj⟩
  refine
    { toEquiv := (Equiv.ofBijective inv hbij).symm
      mapEquiv_restrictSubtype' := ?_ }
  refine Matroid.ext_indep (by simp) fun I _ ↦ ?_
  rw [mapEquiv_indep_iff, restrictSubtype_indep_iff, restrictSubtype_indep_iff,
    comap_indep_iff, and_iff_left (S.orderEmbOfFin hm).injective.injOn]
  have himg : Subtype.val '' ((Equiv.ofBijective inv hbij).symm.symm '' I) =
      ⇑(S.orderEmbOfFin hm) '' (Subtype.val '' I) := by
    ext x
    simp only [Set.mem_image, Subtype.exists, Equiv.symm_symm]
    refine ⟨fun ⟨_, _, ⟨b, hb, hbI, hba⟩, hx⟩ ↦ ⟨b, ⟨b, hb, hbI, rfl⟩,
        hx ▸ congr_arg Subtype.val hba⟩,
      fun ⟨_, ⟨b, hb, hbI, rfl⟩, hx⟩ ↦ hx ▸ ⟨S.orderEmbOfFin hm b,
        by rw [restrict_ground_eq]; exact S.orderEmbOfFin_mem hm b,
        ⟨b, hb, hbI, Subtype.ext rfl⟩, rfl⟩⟩
  rw [himg]

/-- Restricting a positroid `M` on `Fin n` to any subset `S : Finset (Fin n)` of cardinality `m`
and reindexing along `S.orderEmbOfFin hm` preserves positroids. -/
theorem IsPositroid.restrict_orderEmbOfFin {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    ∀ {n m : ℕ} {M : Matroid (Fin n)}, IsPositroid K M →
      ∀ (S : Finset (Fin n)) (hm : S.card = m),
        IsPositroid K ((M ↾ (S : Set (Fin n))).comap (S.orderEmbOfFin hm))
  | n, m, M, hpos, S, hm => by
    by_cases hfull : S = Finset.univ
    · subst hfull
      have hnm : n = m := by simpa using hm
      subst hnm
      have he : ⇑((Finset.univ : Finset (Fin n)).orderEmbOfFin hm) = id :=
        (Finset.orderEmbOfFin_unique hm (fun _ ↦ Finset.mem_univ _) strictMono_id).symm
      have hEq : (M ↾ ((Finset.univ : Finset (Fin n)) : Set (Fin n))).comap
          ((Finset.univ : Finset (Fin n)).orderEmbOfFin hm) = M := by
        refine Matroid.ext_indep ?_ fun I _ ↦ ?_
        · rw [comap_ground_eq, restrict_ground_eq, Finset.coe_univ, Set.preimage_univ,
            hpos.ground_eq]
        · rw [comap_indep_iff, restrict_indep_iff, he, Set.image_id, Finset.coe_univ]
          simp [Function.injective_id.injOn]
      rwa [hEq]
    · have hne : (Finset.univ \ S).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
        hfull <| Finset.ext fun x ↦ by
          simp only [Finset.mem_univ, iff_true]
          by_contra hx
          exact Finset.notMem_empty x (hemp ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)
      obtain ⟨c, hc⟩ := hne
      have hcS : c ∉ S := (Finset.mem_sdiff.mp hc).2
      cases n with
      | zero => exact c.elim0
      | succ n' =>
        let S' : Finset (Fin n') := Finset.univ.filter fun j ↦ c.succAbove j ∈ S
        have hS'_img : S'.image c.succAbove = S := by
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S']
          refine ⟨fun ⟨j, hj, hjeq⟩ ↦ hjeq ▸ hj, fun hxS ↦ ?_⟩
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (show x ≠ c from fun h ↦ hcS (h ▸ hxS))
          exact ⟨j, hxS, rfl⟩
        have hS'_card : S'.card = m := by
          rw [← Finset.card_image_of_injective S' c.succAbove_right_injective, hS'_img, hm]
        have hrec := IsPositroid.restrict_orderEmbOfFin (hpos.delete_elem c) S' hS'_card
        have hemb : ⇑(S.orderEmbOfFin hm) = c.succAbove ∘ ⇑(S'.orderEmbOfFin hS'_card) := by
          refine (Finset.orderEmbOfFin_unique hm (fun i ↦ ?_)
            ((Fin.succAboveOrderEmb c).strictMono.comp (S'.orderEmbOfFin hS'_card).strictMono)).symm
          rw [Function.comp_apply, ← hS'_img]
          exact Finset.mem_image_of_mem c.succAbove (S'.orderEmbOfFin_mem hS'_card i)
        have hEq : (M ↾ (S : Set (Fin (n' + 1)))).comap (S.orderEmbOfFin hm) =
            (((M ＼ {c}).comap c.succAbove) ↾ (S' : Set (Fin n'))).comap
              (S'.orderEmbOfFin hS'_card) := by
          refine Matroid.ext_indep ?_ fun I _ ↦ ?_
          · ext i; simp [comap_ground_eq, restrict_ground_eq, Finset.orderEmbOfFin_mem]
          · rw [comap_indep_iff, restrict_indep_iff, comap_indep_iff, restrict_indep_iff,
              comap_indep_iff, delete_indep_iff,
              show ⇑(S.orderEmbOfFin hm) '' I =
                c.succAbove '' (⇑(S'.orderEmbOfFin hS'_card) '' I) by rw [hemb, Set.image_comp]]
            have hsubS : c.succAbove '' (⇑(S'.orderEmbOfFin hS'_card) '' I) ⊆
                (S : Set (Fin (n' + 1))) := by
              rintro _ ⟨_, ⟨i, -, rfl⟩, rfl⟩
              exact (Finset.mem_filter.mp (S'.orderEmbOfFin_mem hS'_card i)).2
            have hsubS' : ⇑(S'.orderEmbOfFin hS'_card) '' I ⊆ (S' : Set (Fin n')) := by
              rintro _ ⟨i, -, rfl⟩; exact S'.orderEmbOfFin_mem hS'_card i
            have hdisj : Disjoint (c.succAbove '' (⇑(S'.orderEmbOfFin hS'_card) '' I)) {c} :=
              Set.disjoint_singleton_right.mpr (by rintro ⟨y, -, hy⟩; exact Fin.succAbove_ne c y hy)
            have hinj1 : InjOn (S.orderEmbOfFin hm) I := (S.orderEmbOfFin hm).injective.injOn
            have hinj2 : InjOn (S'.orderEmbOfFin hS'_card) I :=
              (S'.orderEmbOfFin hS'_card).injective.injOn
            have hinj3 : InjOn c.succAbove (⇑(S'.orderEmbOfFin hS'_card) '' I) :=
              c.succAbove_right_injective.injOn
            simp only [hsubS, hsubS', hdisj, hinj1, hinj2, hinj3, and_true]
        rw [hEq]
        exact hrec

end ColoopDeletion

/-! ### 5. Ferroni–Jochemko–Schröter Positroid Ehrhart Positivity Conjecture -/

section PositroidEhrhartConjecture

/-- **Ferroni–Jochemko–Schröter Positroid Ehrhart Positivity Conjecture**: every real positroid
`M` on `Fin n` is Ehrhart positive. -/
@[expose]
def PositroidEhrhartPositivityConjecture : Prop :=
  ∀ (n : ℕ) (M : Matroid (Fin n)), IsPositroid ℝ M → M.IsEhrhartPositive

/-- Definitional unfolding of `PaperLib.Matroid.PositroidEhrhartPositivityConjecture`. -/
theorem positroidEhrhartPositivityConjecture_def :
    PositroidEhrhartPositivityConjecture =
      (∀ (n : ℕ) (M : Matroid (Fin n)), IsPositroid ℝ M → M.IsEhrhartPositive) := rfl

/-- Characterization of `PaperLib.Matroid.PositroidEhrhartPositivityConjecture`. -/
theorem positroidEhrhartPositivityConjecture_iff :
    PositroidEhrhartPositivityConjecture ↔
      ∀ (n : ℕ) (M : Matroid (Fin n)), IsPositroid ℝ M → M.IsEhrhartPositive := Iff.rfl

/-- Unconditional rank-`≤ 1` base case of the positroid Ehrhart positivity conjecture: every real
positroid `M` on `Fin n` with `M.rank ≤ 1` is Ehrhart positive. -/
theorem isEhrhartPositive_of_isPositroid_rank_le_one {n : ℕ} {M : Matroid (Fin n)}
    (hpos : IsPositroid ℝ M) (hr : M.rank ≤ 1) : M.IsEhrhartPositive := by
  have : M.Finite := ⟨Set.toFinite M.E⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with hr0 | hr1
  · exact isEhrhartPositive_of_rank_eq_zero hr0
  · let L : Set (Fin n) := M.loops
    have hME : M.E = Set.univ := hpos.ground_eq
    have hL0 : M.rk L = 0 := by
      rw [show L = M.closure ∅ from rfl, rk_closure_eq, rk_empty]
    have hsep : M.IsSeparator L := by
      rw [isSeparator_iff_rk_add_rk_compl_eq_rank]
      refine ⟨M.loops_subset_ground, ?_⟩
      have hle := M.rk_le_rank (M.E \ L)
      have hge := M.rank_le_rk_add_rk_compl L
      omega
    have hML_rk : (M ↾ L).rank = 0 := by
      rw [← rk_ground, restrict_ground_eq, restrict_rk_eq M Subset.rfl, hL0]
    have hMC_rk : (M ↾ (Set.univ \ L)).rank = 1 := by
      have hsep_add := (isSeparator_iff_rk_add_rk_compl_eq_rank.mp hsep).2
      rw [← rk_ground, restrict_ground_eq, restrict_rk_eq M Subset.rfl, ← hME]
      omega
    have hMC_ll : ∀ e ∈ (M ↾ (Set.univ \ L)).E, ¬ (M ↾ (Set.univ \ L)).IsLoop e := by
      intro e he hloop
      rw [restrict_ground_eq] at he
      have hnotI : ¬ (M ↾ (Set.univ \ L)).Indep {e} := hloop.dep.not_indep
      rw [restrict_indep_iff, Set.singleton_subset_iff, and_iff_left he] at hnotI
      exact hnotI (indep_singleton.mpr ((isNonloop_iff_notMem_loops (hME ▸ he.1)).mpr he.2))
    have hMC_eq : M ↾ (Set.univ \ L) = unifOn (Set.univ \ L) 1 := by
      simpa [restrict_ground_eq] using eq_unifOn_of_loopless_rank_eq_one hMC_ll hMC_rk
    have hC_ne : (Set.univ \ L).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, ← rk_ground, restrict_ground_eq, restrict_rk_eq M Subset.rfl, rk_empty] at hMC_rk
      omega
    refine IsEhrhartPositive.of_isSeparator hsep
      (isEhrhartPositive_of_rank_eq_zero hML_rk) ?_
    rw [hME, hMC_eq]
    exact isEhrhartPositive_unifOn_one hC_ne

/-- Unconditional boundary-rank base case for uniform positroids: `Matroid.unif k n` is Ehrhart
positive whenever `k ≤ 1` or `n - 1 ≤ k` (with `k ≤ n`). -/
theorem isEhrhartPositive_unif_of_rank_le_one_or_ge_sub_one {k n : ℕ} (hk : k ≤ n)
    (hbd : k ≤ 1 ∨ n - 1 ≤ k) : (Matroid.unif k n).IsEhrhartPositive := by
  have hunif_rk : (Matroid.unif k n).rank = k := by
    rw [unif_def, ← rk_ground, unifOn_ground, unifOn_rk_eq Set.finite_univ, Set.inter_self,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, min_eq_right hk]
  rcases hbd with hle1 | hge
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with rfl | rfl
    · exact isEhrhartPositive_of_rank_eq_zero hunif_rk
    · have hne : (Set.univ : Set (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Set.mem_univ _⟩
      rw [unif_def]; exact isEhrhartPositive_unifOn_one hne
  · rcases eq_or_lt_of_le hk with rfl | hlt
    · exact isEhrhartPositive_of_rank_eq_ground (by
        rw [hunif_rk, unif_ground, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin])
    · have hk_eq : k = n - 1 := by omega
      have hne : (Set.univ : Set (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Set.mem_univ _⟩
      rw [unif_def, hk_eq, show n - 1 = (Set.univ : Set (Fin n)).ncard - 1 by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]]
      exact isEhrhartPositive_unifOn_sub_one hne

end PositroidEhrhartConjecture

end PaperLib.Matroid

end
