module

public import PaperLib.Logic.ManyValued.GodelModal

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin

/-!
# Completeness of Bi-Modal Gödel Fuzzy Logic `K(G)`

This module establishes weak completeness of Caicedo–Rodriguez's bi-modal Gödel fuzzy logic
`K(G)` over standard `[0, 1]`-valued Gödel–Kripke models (`GodelModal.completeness`,
`GodelModal.provable_empty_iff_valid`, `GodelModal.Valid.completeness`).

## Main declarations

- `GodelModal.BiModalFormula.restrictAtoms`: restricts a bi-modal formula over `P` to a finite
  atom subset `S : Finset P`.
- `GodelModal.exists_strictMono_interval_map`, `GodelModal.eval_comp_strictMono`: piecewise-linear
  strictly increasing interval rescaling preserving `[0, 1]` bounds and commuting with
  `GodelLogic.eval`.
- `GodelModal.CanonicalWorld`, `GodelModal.canonicalRel`, `GodelModal.canonicalVal`: the
  canonical Gödel–Kripke model restricted to a subformula-closed finite set `S`.
- `GodelModal.canonical_truth`: the Truth Lemma on `S` for countable atom types.
- `GodelModal.completeness`, `GodelModal.provable_empty_iff_valid`,
  `GodelModal.Valid.completeness`: soundness and completeness `Valid.{w} φ ↔ Provable ∅ φ`.
-/

@[expose] public section

namespace GodelModal

open PaperLib

section AtomRestriction

namespace BiModalFormula

variable {P : Type*}

/-- Restrict a bi-modal formula `φ : BiModalFormula P` to a finite atom set `S : Finset P`,
replacing any variable outside `S` by `⊥`. -/
def restrictAtoms [DecidableEq P] (S : Finset P) : BiModalFormula P → BiModalFormula S
  | .atom p => if hp : p ∈ S then .atom ⟨p, hp⟩ else .bot
  | .bot => .bot
  | .conj φ ψ => .conj (φ.restrictAtoms S) (ψ.restrictAtoms S)
  | .impl φ ψ => .impl (φ.restrictAtoms S) (ψ.restrictAtoms S)
  | .box φ => .box (φ.restrictAtoms S)
  | .dia φ => .dia (φ.restrictAtoms S)

@[simp, grind =] lemma restrictAtoms_atom_mem [DecidableEq P] (S : Finset P) {p : P}
    (hp : p ∈ S) : (atom p).restrictAtoms S = atom ⟨p, hp⟩ := by
  simp [restrictAtoms, hp]

@[simp, grind =] lemma restrictAtoms_atom_notMem [DecidableEq P] (S : Finset P) {p : P}
    (hp : p ∉ S) : (atom p).restrictAtoms S = bot := by
  simp [restrictAtoms, hp]

@[simp, grind =] lemma restrictAtoms_bot [DecidableEq P] (S : Finset P) :
    (bot : BiModalFormula P).restrictAtoms S = bot := rfl

@[simp, grind =] lemma restrictAtoms_conj [DecidableEq P] (S : Finset P) (φ ψ : BiModalFormula P) :
    (φ.conj ψ).restrictAtoms S = (φ.restrictAtoms S).conj (ψ.restrictAtoms S) := rfl

@[simp, grind =] lemma restrictAtoms_impl [DecidableEq P] (S : Finset P) (φ ψ : BiModalFormula P) :
    (φ.impl ψ).restrictAtoms S = (φ.restrictAtoms S).impl (ψ.restrictAtoms S) := rfl

@[simp, grind =] lemma restrictAtoms_box [DecidableEq P] (S : Finset P) (φ : BiModalFormula P) :
    φ.box.restrictAtoms S = (φ.restrictAtoms S).box := rfl

@[simp, grind =] lemma restrictAtoms_dia [DecidableEq P] (S : Finset P) (φ : BiModalFormula P) :
    φ.dia.restrictAtoms S = (φ.restrictAtoms S).dia := rfl

/-- Mapping a restricted formula along `Subtype.val` recovers `φ` whenever `φ.atoms ⊆ S`. -/
theorem map_subtypeVal_restrictAtoms [DecidableEq P] {S : Finset P} {φ : BiModalFormula P}
    (h : φ.atoms ⊆ S) : (φ.restrictAtoms S).map Subtype.val = φ := by
  induction φ with
  | atom p =>
    have hp : p ∈ S := h (by simp)
    simp [hp]
  | bot => rfl
  | conj α β ih₁ ih₂ =>
    simp only [atoms_conj, Finset.union_subset_iff] at h
    simp [ih₁ h.1, ih₂ h.2]
  | impl α β ih₁ ih₂ =>
    simp only [atoms_impl, Finset.union_subset_iff] at h
    simp [ih₁ h.1, ih₂ h.2]
  | box α ih => simp [ih h]
  | dia α ih => simp [ih h]

end BiModalFormula

end AtomRestriction

section IntervalRescaling

open unitInterval

/-- Propositional Gödel evaluation commutes with strictly monotone `[0, 1]` rescalings fixing
`0` and `1`. -/
theorem eval_comp_strictMono {P : Type*} (f : unitInterval → unitInterval)
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hf_mono : StrictMono f)
    (u : P → unitInterval) (α : BLFormula P) :
    GodelLogic.eval (f ∘ u) α = f (GodelLogic.eval u α) := by
  induction α with
  | atom p => rfl
  | bot => simp [hf0]
  | conj φ ψ ih₁ ih₂ =>
    simp only [GodelLogic.eval_conj, ih₁, ih₂]
    exact (hf_mono.monotone.map_min).symm
  | impl φ ψ ih₁ ih₂ =>
    classical
    simp only [GodelLogic.eval_impl, ih₁, ih₂, godelImplication_apply]
    by_cases hle : GodelLogic.eval u φ ≤ GodelLogic.eval u ψ
    · simp [hle, hf_mono.monotone hle, hf1]
    · have hnot : ¬ f (GodelLogic.eval u φ) ≤ f (GodelLogic.eval u ψ) :=
        mt hf_mono.le_iff_le.mp hle
      simp [hle, hnot]

private lemma lt_biInf_finset_of_nonempty {α : Type*} {B : Finset α} (hB : B.Nonempty)
    {f : α → unitInterval} {c : unitInterval} :
    c < ⨅ x ∈ B, f x ↔ ∀ x ∈ B, c < f x := by
  constructor
  · intro h x hx
    exact lt_of_lt_of_le h (iInf₂_le x hx)
  · intro h
    obtain ⟨x₀, hx₀, hmin⟩ := B.exists_min_image f hB
    have heq : (⨅ x ∈ B, f x) = f x₀ :=
      le_antisymm (iInf₂_le x₀ hx₀) (le_iInf₂ fun x hx ↦ hmin x hx)
    rw [heq]
    exact h x₀ hx₀

private lemma biInf_finset_le_mem {α : Type*} {B : Finset α} {f : α → unitInterval} {x : α}
    (hx : x ∈ B) : (⨅ y ∈ B, f y) ≤ f x :=
  iInf₂_le x hx

private noncomputable def unitMid (a b : unitInterval) : unitInterval :=
  ⟨((a : ℝ) + (b : ℝ)) / 2,
    by linarith [unitInterval.nonneg a, unitInterval.nonneg b],
    by linarith [unitInterval.le_one a, unitInterval.le_one b]⟩

private lemma left_le_unitMid {a b : unitInterval} (h : a ≤ b) : a ≤ unitMid a b :=
  Subtype.coe_le_coe.mp (by dsimp only [unitMid]; linarith [Subtype.coe_le_coe.mpr h])

private lemma unitMid_le_right {a b : unitInterval} (h : a ≤ b) : unitMid a b ≤ b :=
  Subtype.coe_le_coe.mp (by dsimp only [unitMid]; linarith [Subtype.coe_le_coe.mpr h])

private lemma left_lt_unitMid {a b : unitInterval} (h : a < b) : a < unitMid a b :=
  Subtype.coe_lt_coe.mp (by dsimp only [unitMid]; linarith [Subtype.coe_lt_coe.mpr h])

private lemma unitMid_lt_right {a b : unitInterval} (h : a < b) : unitMid a b < b :=
  Subtype.coe_lt_coe.mp (by dsimp only [unitMid]; linarith [Subtype.coe_lt_coe.mpr h])

private lemma lt_unitMid_of_le_of_lt {x a b : unitInterval} (h1 : x ≤ a) (h2 : x < b) :
    x < unitMid a b :=
  Subtype.coe_lt_coe.mp (by
    dsimp only [unitMid]; linarith [Subtype.coe_le_coe.mpr h1, Subtype.coe_lt_coe.mpr h2])

private lemma unitMid_self (a : unitInterval) : unitMid a a = a :=
  Subtype.ext (by dsimp only [unitMid]; linarith)

private lemma exists_strictMono_fin_targets {k : ℕ}
    (L U : Fin (k + 2) → unitInterval)
    (hL0 : L 0 = 0) (hU1 : U (Fin.last (k + 1)) = 1)
    (hLU_diag : ∀ i : Fin (k + 2), L i ≤ U i)
    (hLU_strict : ∀ ⦃i j : Fin (k + 2)⦄, i < j → L i < U j) :
    ∃ z : Fin (k + 2) → unitInterval,
      z 0 = 0 ∧ z (Fin.last (k + 1)) = 1 ∧ StrictMono z ∧
        ∀ i : Fin (k + 2), L i ≤ z i ∧ z i ≤ U i := by
  classical
  let L' : Fin (k + 2) → unitInterval := fun i ↦ (Finset.univ.filter (· ≤ i)).sup L
  let U' : Fin (k + 2) → unitInterval := fun i ↦ ⨅ j ∈ Finset.univ.filter (i ≤ ·), U j
  have hL_le_L' : ∀ i, L i ≤ L' i := fun i ↦
    Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩)
  have hU'_le_U : ∀ i, U' i ≤ U i := fun i ↦
    biInf_finset_le_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩)
  have hU'_mono : Monotone U' := fun i j hij ↦
    le_iInf₂ fun m hm ↦ biInf_finset_le_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_univ m, hij.trans (Finset.mem_filter.mp hm).2⟩)
  have hL'0 : L' 0 = 0 := le_antisymm (Finset.sup_le fun m hm ↦ by
    rw [le_antisymm (Finset.mem_filter.mp hm).2 (Fin.zero_le m), hL0]) unitInterval.nonneg'
  have hU'1 : U' (Fin.last (k + 1)) = 1 := le_antisymm (unitInterval.le_one _)
    (le_iInf₂ fun m hm ↦ by
      rw [le_antisymm (Fin.le_last m) (Finset.mem_filter.mp hm).2, hU1])
  have hL'_le_U' : ∀ i, L' i ≤ U' i := fun i ↦ Finset.sup_le fun a ha ↦ le_iInf₂ fun b hb ↦ by
    rcases eq_or_lt_of_le ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2) with
      rfl | hlt
    · exact hLU_diag a
    · exact (hLU_strict hlt).le
  have hL'_lt_U' : ∀ ⦃i j : Fin (k + 2)⦄, i < j → L' i < U' j := fun i j hij ↦ by
    rw [lt_biInf_finset_of_nonempty ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩⟩]
    intro b hb
    have hjb : j ≤ b := (Finset.mem_filter.mp hb).2
    have hpos : (0 : unitInterval) < U b := lt_of_le_of_lt unitInterval.nonneg'
      (hL0 ▸ hLU_strict (lt_of_le_of_lt (Fin.zero_le i) (lt_of_lt_of_le hij hjb)))
    rw [Finset.sup_lt_iff hpos]
    intro a ha
    exact hLU_strict (lt_of_le_of_lt (Finset.mem_filter.mp ha).2 (lt_of_lt_of_le hij hjb))
  let step : ℕ → unitInterval → unitInterval := fun m prev ↦
    if hm : m + 1 < k + 1 then
      unitMid (max prev (L' ⟨m + 1, by omega⟩)) (U' ⟨m + 1, by omega⟩)
    else 1
  let zAux : ℕ → unitInterval := Nat.rec 0 step
  have hzAux_spec : ∀ n (hn : n ≤ k), L' ⟨n, by omega⟩ ≤ zAux n ∧ zAux n ≤ U' ⟨n, by omega⟩ ∧
      zAux n < U' ⟨n + 1, by omega⟩ := by
    intro n
    induction n with
    | zero =>
      intro hn
      change L' 0 ≤ (0 : unitInterval) ∧ (0 : unitInterval) ≤ U' 0 ∧
        (0 : unitInterval) < U' ⟨1, by omega⟩
      refine ⟨hL'0.le, unitInterval.nonneg', ?_⟩
      have h01 : (0 : Fin (k + 2)) < ⟨1, by omega⟩ := Fin.lt_def.mpr (by simp)
      simpa only [hL'0] using hL'_lt_U' h01
    | succ m ih =>
      intro hn
      obtain ⟨_, _, hprev⟩ := ih (Nat.le_of_succ_le hn)
      have hstep : step m (zAux m) =
          unitMid (max (zAux m) (L' ⟨m + 1, by omega⟩)) (U' ⟨m + 1, by omega⟩) :=
        dite_eq_left_of_eq_true (eq_true (by omega))
      change L' ⟨m + 1, by omega⟩ ≤ step m (zAux m) ∧ step m (zAux m) ≤ U' ⟨m + 1, by omega⟩ ∧
        step m (zAux m) < U' ⟨m + 2, by omega⟩
      rw [hstep]
      set lo : unitInterval := max (zAux m) (L' ⟨m + 1, by omega⟩)
      set hi : unitInterval := U' ⟨m + 1, by omega⟩
      have hlo_le : lo ≤ hi := max_le hprev.le (hL'_le_U' ⟨m + 1, by omega⟩)
      refine ⟨(le_max_right _ _).trans (left_le_unitMid hlo_le), unitMid_le_right hlo_le, ?_⟩
      rcases eq_or_lt_of_le hlo_le with heq | hlt
      · have hL_eq : L' ⟨m + 1, by omega⟩ = hi := by
          by_contra hne
          exact (max_lt hprev (lt_of_le_of_ne (hL'_le_U' _) hne)).ne heq
        rw [heq, unitMid_self, ← hL_eq]
        exact hL'_lt_U' (Fin.mk_lt_mk.mpr (by omega))
      · exact lt_of_lt_of_le (unitMid_lt_right hlt) (hU'_mono (Fin.mk_le_mk.mpr (by omega)))
  have hzAux_step : ∀ n (hn : n < k + 1), zAux n < zAux (n + 1) := fun n hn ↦ by
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hn) with rfl | hn_lt
    · have hstep1 : step n (zAux n) = 1 :=
        dite_eq_right_of_eq_false (eq_false (lt_irrefl _))
      change zAux n < step n (zAux n)
      rw [hstep1]
      exact hU'1 ▸ (hzAux_spec n le_rfl).2.2
    · have hstepn : step n (zAux n) =
          unitMid (max (zAux n) (L' ⟨n + 1, by omega⟩)) (U' ⟨n + 1, by omega⟩) :=
        dite_eq_left_of_eq_true (eq_true (by omega))
      change zAux n < step n (zAux n)
      rw [hstepn]
      exact lt_unitMid_of_le_of_lt (le_max_left _ _) (hzAux_spec n hn_lt.le).2.2
  let z : Fin (k + 2) → unitInterval := fun i ↦ zAux i.1
  have hz_strict : StrictMono z := fun i j hij ↦ by
    change zAux i.1 < zAux j.1
    have hnat : ∀ d : ℕ, i.1 + d + 1 ≤ k + 1 → zAux i.1 < zAux (i.1 + d + 1) := by
      intro d hd
      induction d with
      | zero => exact hzAux_step i.1 (by omega)
      | succ d ih => exact (ih (by omega)).trans (hzAux_step (i.1 + d + 1) (by omega))
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Fin.mk_lt_mk.mp hij)
    rw [hd]
    simpa only [Nat.add_assoc] using hnat d (by omega)
  have hz_last : z (Fin.last (k + 1)) = 1 := by
    change step k (zAux k) = 1
    exact dite_eq_right_of_eq_false (eq_false (lt_irrefl _))
  refine ⟨z, rfl, hz_last, hz_strict, fun i ↦ ?_⟩
  by_cases hi : i.1 ≤ k
  · obtain ⟨hL, hU, _⟩ := hzAux_spec i.1 hi
    have hEq : (⟨i.1, by omega⟩ : Fin (k + 2)) = i := Fin.ext rfl
    rw [hEq] at hL hU
    exact ⟨(hL_le_L' i).trans hL, hU.trans (hU'_le_U i)⟩
  · have hilast : i = Fin.last (k + 1) := Fin.ext (by rw [Fin.val_last]; omega)
    rw [hilast, hz_last, hU1]
    exact ⟨unitInterval.le_one (L (Fin.last (k + 1))), le_rfl⟩

/-- Given strictly increasing grid points `0 = y 0 < y 1 < … < y (k+1) = 1` and compatible
lower/upper target bounds `L, U : Fin (k + 2) → [0, 1]` satisfying `L 0 = 0`, `U (last) = 1`,
`L i ≤ U i`, and `L i < U j` for `i < j`, there exists a strictly monotone map
`f : [0, 1] → [0, 1]` fixing `0` and `1` with `L i ≤ f (y i) ≤ U i` for all `i`. -/
theorem exists_strictMono_interval_map {k : ℕ}
    (y : Fin (k + 2) → unitInterval) (hy0 : y 0 = 0) (hy1 : y (Fin.last (k + 1)) = 1)
    (hy_mono : StrictMono y)
    (L U : Fin (k + 2) → unitInterval)
    (hL0 : L 0 = 0) (hU1 : U (Fin.last (k + 1)) = 1)
    (hLU_diag : ∀ i : Fin (k + 2), L i ≤ U i)
    (hLU_strict : ∀ ⦃i j : Fin (k + 2)⦄, i < j → L i < U j) :
    ∃ f : unitInterval → unitInterval,
      f 0 = 0 ∧ f 1 = 1 ∧ StrictMono f ∧ ∀ i : Fin (k + 2), L i ≤ f (y i) ∧ f (y i) ≤ U i := by
  classical
  obtain ⟨z, hz0, hz1, hz_mono, hz_bounds⟩ :=
    exists_strictMono_fin_targets L U hL0 hU1 hLU_diag hLU_strict
  let idxSet : unitInterval → Finset (Fin (k + 1)) := fun t ↦
    Finset.univ.filter (fun i : Fin (k + 1) ↦ y i.castSucc ≤ t)
  have idxSet_nonempty : ∀ t : unitInterval, (idxSet t).Nonempty := fun t ↦
    ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_univ 0, by change y 0 ≤ t; rw [hy0]; exact unitInterval.nonneg'⟩⟩
  let idx : unitInterval → Fin (k + 1) := fun t ↦ (idxSet t).max' (idxSet_nonempty t)
  have hidx_le : ∀ t : unitInterval, y (idx t).castSucc ≤ t := fun t ↦
    (Finset.mem_filter.mp (Finset.max'_mem (idxSet t) (idxSet_nonempty t))).2
  have h_lt_succ_of_idx_lt : ∀ {t : unitInterval}, (idx t).1 < k → t < y (idx t).succ :=
    fun {t} hlt ↦ by
      let next : Fin (k + 1) := ⟨(idx t).1 + 1, by omega⟩
      have hnot : next ∉ idxSet t := fun hm ↦
        (lt_of_lt_of_le (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
          (Finset.le_max' (idxSet t) next hm)).false
      simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      have hcast : next.castSucc = (idx t).succ := Fin.ext rfl
      rwa [hcast] at hnot
  have h_le_succ : ∀ t : unitInterval, t ≤ y (idx t).succ := fun t ↦ by
    by_cases hlast : (idx t).1 < k
    · exact (h_lt_succ_of_idx_lt hlast).le
    · have hsucc : (idx t).succ = Fin.last (k + 1) := by
        rw [show idx t = Fin.last k from Fin.ext (by rw [Fin.val_last]; omega)]; rfl
      rw [hsucc, hy1]
      exact unitInterval.le_one t
  let evalPiece : Fin (k + 1) → unitInterval → ℝ := fun i t ↦
    (z i.castSucc : ℝ) +
      (((t : ℝ) - (y i.castSucc : ℝ)) / ((y i.succ : ℝ) - (y i.castSucc : ℝ))) *
        ((z i.succ : ℝ) - (z i.castSucc : ℝ))
  have hden_pos : ∀ i : Fin (k + 1), (0 : ℝ) < (y i.succ : ℝ) - (y i.castSucc : ℝ) := fun i ↦
    sub_pos.mpr (Subtype.coe_lt_coe.mpr (hy_mono (Fin.castSucc_lt_succ (i := i))))
  have hnum_pos : ∀ i : Fin (k + 1), (0 : ℝ) < (z i.succ : ℝ) - (z i.castSucc : ℝ) := fun i ↦
    sub_pos.mpr (Subtype.coe_lt_coe.mpr (hz_mono (Fin.castSucc_lt_succ (i := i))))
  have hf_mem : ∀ t : unitInterval, evalPiece (idx t) t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦ by
    set i := idx t
    have hd : 0 < (y i.succ : ℝ) - (y i.castSucc : ℝ) := hden_pos i
    have hz_diff_nn : 0 ≤ (z i.succ : ℝ) - (z i.castSucc : ℝ) := (hnum_pos i).le
    have hfrac_nn : 0 ≤ ((t : ℝ) - (y i.castSucc : ℝ)) / ((y i.succ : ℝ) - (y i.castSucc : ℝ)) :=
      div_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr (hidx_le t))) hd.le
    have hfrac_le : ((t : ℝ) - (y i.castSucc : ℝ)) / ((y i.succ : ℝ) - (y i.castSucc : ℝ)) ≤ 1 :=
      (div_le_one hd).mpr (by linarith [Subtype.coe_le_coe.mpr (h_le_succ t)])
    have hmul_le : (((t : ℝ) - (y i.castSucc : ℝ)) / ((y i.succ : ℝ) - (y i.castSucc : ℝ))) *
        ((z i.succ : ℝ) - (z i.castSucc : ℝ)) ≤ (z i.succ : ℝ) - (z i.castSucc : ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hfrac_le hz_diff_nn
    refine ⟨?_, ?_⟩
    · dsimp only [evalPiece]
      linarith [unitInterval.nonneg (z i.castSucc), mul_nonneg hfrac_nn hz_diff_nn]
    · dsimp only [evalPiece]; linarith [unitInterval.le_one (z i.succ)]
  let f : unitInterval → unitInterval := fun t ↦ ⟨evalPiece (idx t) t, hf_mem t⟩
  have hf_at : ∀ i : Fin (k + 2), f (y i) = z i := fun i ↦ by
    cases i using Fin.lastCases with
    | last =>
      have hidx1 : idx (y (Fin.last (k + 1))) = Fin.last k :=
        le_antisymm (Fin.le_last _) (Finset.le_max' _ (Fin.last k) (by
          simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and, hy1]
          exact unitInterval.le_one _))
      apply Subtype.ext
      change evalPiece (idx (y (Fin.last (k + 1)))) (y (Fin.last (k + 1))) =
        (z (Fin.last (k + 1)) : ℝ)
      rw [hidx1]
      dsimp only [evalPiece]
      have hsucc : (Fin.last k).succ = Fin.last (k + 1) := rfl
      have hne : ((y (Fin.last (k + 1)) : ℝ) - (y (Fin.last k).castSucc : ℝ)) ≠ 0 := by
        rw [← hsucc]; exact (hden_pos (Fin.last k)).ne'
      rw [hsucc, div_self hne, one_mul]; ring
    | cast i0 =>
      have hidx_eq : idx (y i0.castSucc) = i0 := le_antisymm
        (Finset.max'_le _ _ _ fun j hj ↦ by
          simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Fin.castSucc_le_castSucc_iff.mp (hy_mono.le_iff_le.mp hj))
        (Finset.le_max' _ i0
          (by simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and, le_rfl]))
      apply Subtype.ext
      change evalPiece (idx (y i0.castSucc)) (y i0.castSucc) = (z i0.castSucc : ℝ)
      rw [hidx_eq]; dsimp only [evalPiece]; simp
  have hf_strict : StrictMono f := fun t₁ t₂ ht ↦ by
    rw [← Subtype.coe_lt_coe]
    have hle : idx t₁ ≤ idx t₂ := Finset.max'_le _ _ _ fun j hj ↦ Finset.le_max' _ j (by
      simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.trans ht.le)
    rcases eq_or_lt_of_le hle with heq | hlt
    · change evalPiece (idx t₁) t₁ < evalPiece (idx t₂) t₂
      rw [← heq]; set i := idx t₁; dsimp only [evalPiece]
      have ht' : (t₁ : ℝ) < (t₂ : ℝ) := Subtype.coe_lt_coe.mpr ht
      have hdiv := div_lt_div_of_pos_right (show (t₁ : ℝ) - (y i.castSucc : ℝ) <
        (t₂ : ℝ) - (y i.castSucc : ℝ) by linarith) (hden_pos i)
      linarith [mul_lt_mul_of_pos_right hdiv (hnum_pos i)]
    · have ht1_lt := h_lt_succ_of_idx_lt (lt_of_lt_of_le (Fin.mk_lt_mk.mp hlt) (Fin.is_le (idx t₂)))
      have h_upper : evalPiece (idx t₁) t₁ < (z (idx t₁).succ : ℝ) := by
        set i := idx t₁; dsimp only [evalPiece]
        have hfrac : ((t₁ : ℝ) - (y i.castSucc : ℝ)) / ((y i.succ : ℝ) - (y i.castSucc : ℝ)) < 1 :=
          (div_lt_one (hden_pos i)).mpr (by linarith [Subtype.coe_lt_coe.mpr ht1_lt])
        linarith [(mul_lt_iff_lt_one_left (hnum_pos i)).mpr hfrac]
      have h_lower : (z (idx t₂).castSucc : ℝ) ≤ evalPiece (idx t₂) t₂ := by
        set i := idx t₂; dsimp only [evalPiece]
        have hfrac :=
          div_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr (hidx_le t₂))) (hden_pos i).le
        linarith [mul_nonneg hfrac (hnum_pos i).le]
      have hmid : (z (idx t₁).succ : ℝ) ≤ (z (idx t₂).castSucc : ℝ) := Subtype.coe_le_coe.mpr
        (hz_mono.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (Fin.mk_lt_mk.mp hlt))))
      exact lt_of_lt_of_le (lt_of_lt_of_le h_upper hmid) h_lower
  refine ⟨f, ?_, ?_, hf_strict, fun i ↦ ?_⟩
  · simpa only [hy0, hz0] using hf_at 0
  · simpa only [hy1, hz1] using hf_at (Fin.last (k + 1))
  · rw [hf_at i]; exact hz_bounds i

end IntervalRescaling

section CanonicalModel

open unitInterval BiModalFormula

/-- Points of the canonical Kripke model over `P`: propositional Gödel valuations on
`ModalAtom P` that evaluate every theorem of `K(G)` to `1`. -/
def CanonicalWorld (P : Type*) : Type _ :=
  { u : ModalAtom P → unitInterval //
    ∀ χ : BiModalFormula P, Provable ∅ χ → GodelLogic.eval u χ.toBLFormula = 1 }

namespace CanonicalWorld

variable {P : Type*}

@[ext] lemma ext {u v : CanonicalWorld P} (h : u.1 = v.1) : u = v := Subtype.ext h

/-- Every `K(G)` theorem evaluates to `1` at every canonical world. -/
lemma eval_thK_eq_one (u : CanonicalWorld P) {χ : BiModalFormula P} (h : Provable ∅ χ) :
    GodelLogic.eval u.1 χ.toBLFormula = 1 := u.2 χ h

/-- Composing a canonical world valuation with a strictly increasing `[0, 1]`-rescaling fixing
`0` and `1` yields another canonical world. -/
def compStrictMono (f : unitInterval → unitInterval) (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (hf_mono : StrictMono f) (u : CanonicalWorld P) : CanonicalWorld P :=
  ⟨f ∘ u.1, fun χ hχ ↦ by
    rw [eval_comp_strictMono f hf0 hf1 hf_mono, u.eval_thK_eq_one hχ, hf1]⟩

@[simp, grind =] lemma coe_compStrictMono (f : unitInterval → unitInterval) (hf0 : f 0 = 0)
    (hf1 : f 1 = 1) (hf_mono : StrictMono f) (u : CanonicalWorld P) :
    (compStrictMono f hf0 hf1 hf_mono u).1 = f ∘ u.1 := rfl

end CanonicalWorld

/-- Canonical accessibility relation `R_S(u, w)` restricted to a finite formula set `S`. -/
noncomputable def canonicalRel {P : Type*} (S : Finset (BiModalFormula P))
    (u w : CanonicalWorld P) : unitInterval :=
  ⨅ ψ ∈ S, min (godelImplication (u.1 (.box ψ)) (GodelLogic.eval w.1 ψ.toBLFormula))
    (godelImplication (GodelLogic.eval w.1 ψ.toBLFormula) (u.1 (.dia ψ)))

/-- Definitional unfolding of `canonicalRel`. -/
lemma canonicalRel_def {P : Type*} (S : Finset (BiModalFormula P))
    (u w : CanonicalWorld P) :
    canonicalRel S u w = ⨅ ψ ∈ S,
      min (godelImplication (u.1 (.box ψ)) (GodelLogic.eval w.1 ψ.toBLFormula))
        (godelImplication (GodelLogic.eval w.1 ψ.toBLFormula) (u.1 (.dia ψ))) := rfl

/-- Canonical atomic valuation `e(w, p) = w(p)` on `CanonicalWorld P`. -/
def canonicalVal {P : Type*} (w : CanonicalWorld P) (p : P) : unitInterval :=
  w.1 (.var p)

@[simp, grind =] lemma canonicalVal_apply {P : Type*} (w : CanonicalWorld P) (p : P) :
    canonicalVal w p = w.1 (.var p) := rfl

private lemma canonical_eval_le_of_provable {P : Type*} (u : CanonicalWorld P)
    {α β : BiModalFormula P} (h : Provable ∅ (.impl α β)) :
    GodelLogic.eval u.1 α.toBLFormula ≤ GodelLogic.eval u.1 β.toBLFormula := by
  have heq := u.eval_thK_eq_one h
  rw [toBLFormula_impl, GodelLogic.eval_impl] at heq
  exact (hasOrderingProperty_iff.mp hasOrderingProperty_godelImplication _ _).mp heq

private lemma le_godelImplication_iff {x y z : unitInterval} :
    z ≤ godelImplication x y ↔ min z x ≤ y := by
  rw [← TNorm.resid_godel, TNorm.isResiduated_godel x y z, TNorm.godel_apply]

private lemma provable_exists_finset_subset {P : Type*} {Γ : Set (BiModalFormula P)}
    {φ : BiModalFormula P} (h : Provable Γ φ) :
    ∃ T : Finset (BiModalFormula P), (T : Set (BiModalFormula P)) ⊆ Γ ∧ Provable ↑T φ := by
  classical
  change ExtProvable ∅ Γ φ at h
  induction h with
  | @ax_mem Γ' ψ hm =>
    exact ⟨{ψ}, by simpa using hm, ExtProvable.ax_mem (by simp)⟩
  | extra hm => exact False.elim (Set.notMem_empty _ hm)
  | propositional hp =>
    exact ⟨∅, Finset.coe_empty.symm ▸ Set.empty_subset _, ExtProvable.propositional hp⟩
  | mp _ _ ih₁ ih₂ =>
    obtain ⟨T₁, hT₁, hp₁⟩ := ih₁
    obtain ⟨T₂, hT₂, hp₂⟩ := ih₂
    refine ⟨T₁ ∪ T₂, ?_, ExtProvable.mp (ExtProvable.mono ?_ hp₁) (ExtProvable.mono ?_ hp₂)⟩
    · simp only [Finset.coe_union, Set.union_subset_iff]
      exact ⟨hT₁, hT₂⟩
    · exact Finset.coe_subset.mpr Finset.subset_union_left
    · exact Finset.coe_subset.mpr Finset.subset_union_right
  | k_box a b => exact ⟨∅, by simp, ExtProvable.k_box a b⟩
  | k_dia a b => exact ⟨∅, by simp, ExtProvable.k_dia a b⟩
  | f_box => exact ⟨∅, by simp, ExtProvable.f_box⟩
  | f_dia => exact ⟨∅, by simp, ExtProvable.f_dia⟩
  | p_ax a b => exact ⟨∅, by simp, ExtProvable.p_ax a b⟩
  | fs2 a b => exact ⟨∅, by simp, ExtProvable.fs2 a b⟩
  | nec h0 => exact ⟨∅, by simp, ExtProvable.nec h0⟩

private lemma provable_exists_list_impl {P : Type*} {Γ : Set (BiModalFormula P)}
    {φ : BiModalFormula P} (h : GodelLogic.Provable (toBLFormula '' (Γ ∪ ThK P)) φ.toBLFormula) :
    ∃ l : List (BiModalFormula P), (∀ ξ ∈ l, ξ ∈ Γ) ∧
      Provable ∅ (.impl (conjList l) φ) := by
  have hm : Provable Γ φ := ExtProvable.iff_godelProvable.mpr h
  obtain ⟨T, hT, hp⟩ := provable_exists_finset_subset hm
  refine ⟨T.toList, fun ξ hξ ↦ hT (Finset.mem_toList.mp hξ), ?_⟩
  exact ExtProvable.extProvable_finset_iff_impl.mp hp

private lemma provable_box_conj_box {P : Type*} (α β : BiModalFormula P) :
    Provable (∅ : Set (BiModalFormula P)) (.impl (.conj (.box α) (.box β)) (.box (.conj α β))) := by
  have hprop : Provable (∅ : Set (BiModalFormula P)) (.impl α (.impl β (.conj α β))) :=
    ExtProvable.of_godel (GodelLogic.Provable.conj_to_resid (GodelLogic.Provable.impl_refl _))
  have hbox1 : Provable (∅ : Set (BiModalFormula P))
      (.impl (.box α) (.box (.impl β (.conj α β)))) :=
    ExtProvable.box_mono hprop
  have hbox2 : Provable (∅ : Set (BiModalFormula P))
      (.impl (.box α) (.impl (.box β) (.box (.conj α β)))) :=
    ExtProvable.impl_trans hbox1 (ExtProvable.k_box β (.conj α β))
  rw [provable_def, ExtProvable.iff_godelProvable, toBLFormula_impl, toBLFormula_conj]
  exact GodelLogic.Provable.resid_to_conj (ExtProvable.iff_godelProvable.mp hbox2)

private lemma provable_conj_box_conjList {P : Type*} (l : List (BiModalFormula P)) :
    Provable (∅ : Set (BiModalFormula P))
      (.impl (conjList (l.map BiModalFormula.box)) (.box (conjList l))) := by
  induction l with
  | nil =>
    simp only [List.map_nil, conjList_nil]
    exact ExtProvable.mp (ExtProvable.f_box (Γ := ∅)) (ExtProvable.impl_k _ _)
  | cons a l ih =>
    simp only [List.map_cons, conjList_cons]
    have hconj : Provable (∅ : Set (BiModalFormula P))
        (.impl (.conj (.box a) (conjList (l.map BiModalFormula.box)))
          (.conj (.box a) (.box (conjList l)))) :=
      ExtProvable.le_conj (ExtProvable.conj_le_left _ _)
        (ExtProvable.impl_trans (ExtProvable.conj_le_right _ _) ih)
    exact ExtProvable.impl_trans hconj (provable_box_conj_box a (conjList l))

private lemma lt_conjList_box_eval {P : Type*} (u : CanonicalWorld P) (l : List (BiModalFormula P))
    {t : unitInterval} (ht : t < 1) (hl : ∀ ξ ∈ l, t < u.1 (.box ξ)) :
    t < GodelLogic.eval u.1 (conjList (l.map BiModalFormula.box)).toBLFormula := by
  induction l with
  | nil => simpa only [List.map_nil, conjList_nil, toBLFormula_top, GodelLogic.eval_top] using ht
  | cons a l ih =>
    simp only [List.map_cons, conjList_cons, toBLFormula_conj, GodelLogic.eval_conj, lt_min_iff]
    exact ⟨hl a (by simp), ih fun ξ hξ ↦ hl ξ (by simp [hξ])⟩

private lemma lt_box_conjList {P : Type*} (u : CanonicalWorld P) {l : List (BiModalFormula P)}
    {t : unitInterval} (ht : t < 1) (hl : ∀ ξ ∈ l, t < u.1 (.box ξ)) :
    t < u.1 (.box (conjList l)) := by
  have hle : GodelLogic.eval u.1 (conjList (l.map BiModalFormula.box)).toBLFormula ≤
      u.1 (.box (conjList l)) := by
    simpa only [toBLFormula_box, GodelLogic.eval_atom] using
      canonical_eval_le_of_provable u (provable_conj_box_conjList l)
  exact lt_of_lt_of_le (lt_conjList_box_eval u l ht hl) hle

private lemma provable_dia_disjList_le {P : Type*} (M : List (BiModalFormula P)) :
    Provable (∅ : Set (BiModalFormula P))
      (.impl (.dia (disjList M)) (disjList (M.map BiModalFormula.dia))) := by
  induction M with
  | nil => simp only [List.map_nil, disjList_nil]; exact ExtProvable.f_dia
  | cons a M ih =>
    simp only [List.map_cons, disjList_cons]
    exact ExtProvable.impl_trans (ExtProvable.k_dia a (disjList M))
      (ExtProvable.join_le (ExtProvable.le_join_left _ _)
        (ExtProvable.impl_trans ih (ExtProvable.le_join_right _ _)))

private lemma disjList_dia_eval_le {P : Type*} (u : CanonicalWorld P)
    (M : List (BiModalFormula P)) {t : unitInterval} (hM : ∀ θ ∈ M, u.1 (.dia θ) ≤ t) :
    GodelLogic.eval u.1 (disjList (M.map BiModalFormula.dia)).toBLFormula ≤ t := by
  induction M with
  | nil =>
    simpa only [List.map_nil, disjList_nil, toBLFormula_bot, GodelLogic.eval_bot] using
      unitInterval.nonneg'
  | cons a M ih =>
    simp only [List.map_cons, disjList_cons, toBLFormula_join, GodelLogic.eval_join, max_le_iff]
    exact ⟨hM a (by simp), ih fun θ hθ ↦ hM θ (by simp [hθ])⟩

private lemma dia_disjList_le {P : Type*} (u : CanonicalWorld P) {M : List (BiModalFormula P)}
    {t : unitInterval} (hM : ∀ θ ∈ M, u.1 (.dia θ) ≤ t) :
    u.1 (.dia (disjList M)) ≤ t := by
  have hle : u.1 (.dia (disjList M)) ≤
      GodelLogic.eval u.1 (disjList (M.map BiModalFormula.dia)).toBLFormula := by
    simpa only [toBLFormula_dia, GodelLogic.eval_atom] using
      canonical_eval_le_of_provable u (provable_dia_disjList_le M)
  exact hle.trans (disjList_dia_eval_le u M hM)

private lemma provable_disjList_impl_impl_disjList {P : Type*} (ψ : BiModalFormula P)
    (M : List (BiModalFormula P)) :
    Provable (∅ : Set (BiModalFormula P))
      (.impl (disjList (M.map fun θ ↦ ψ.impl θ)) (.impl ψ (disjList M))) := by
  induction M with
  | nil => simp only [List.map_nil, disjList_nil]; exact ExtProvable.bot_impl _
  | cons a M ih =>
    simp only [List.map_cons, disjList_cons]
    exact ExtProvable.join_le (ExtProvable.impl_mono_right ψ (ExtProvable.le_join_left _ _))
      (ExtProvable.impl_trans ih (ExtProvable.impl_mono_right ψ (ExtProvable.le_join_right _ _)))

private lemma exists_canonicalWorld_of_not_provable_disj {P ι : Type*} [Countable P]
    (Γ : Set (BiModalFormula P)) (φ : ι → BiModalFormula P)
    (hnd : ∀ s : Finset ι,
      ¬ GodelLogic.Provable (toBLFormula '' (Γ ∪ ThK P))
          (GodelLogic.disjList (s.toList.map fun i ↦ (φ i).toBLFormula))) :
    ∃ w : CanonicalWorld P,
      (∀ ξ ∈ Γ, GodelLogic.eval w.1 ξ.toBLFormula = 1) ∧
      ∀ i : ι, GodelLogic.eval w.1 (φ i).toBLFormula < 1 := by
  have : Countable (ModalAtom P) := countable_modalAtom
  obtain ⟨v, hvΓ, hvφ⟩ := GodelLogic.exists_eval_eq_one_and_lt_one_of_countable
    (toBLFormula '' (Γ ∪ ThK P)) (fun i ↦ (φ i).toBLFormula) hnd
  refine ⟨⟨v, fun χ hχ ↦ hvΓ _ ⟨χ, Or.inr hχ, rfl⟩⟩, fun ξ hξ ↦ hvΓ _ ⟨ξ, Or.inl hξ, rfl⟩, hvφ⟩

private lemma exists_canonicalWorld_of_not_provable_list {P : Type*} [Countable P]
    (Γ : Set (BiModalFormula P)) (D : List (BiModalFormula P))
    (hnd : ∀ l : List (BiModalFormula P), (∀ ξ ∈ l, ξ ∈ Γ) →
      ¬ Provable ∅ (.impl (conjList l) (disjList D))) :
    ∃ w : CanonicalWorld P,
      (∀ ξ ∈ Γ, GodelLogic.eval w.1 ξ.toBLFormula = 1) ∧
      ∀ θ ∈ D, GodelLogic.eval w.1 θ.toBLFormula < 1 := by
  have hndFin : ∀ s : Finset (Fin D.length),
      ¬ GodelLogic.Provable (toBLFormula '' (Γ ∪ ThK P))
          (GodelLogic.disjList (s.toList.map fun i ↦ D[i.1].toBLFormula)) := by
    intro s hs
    have himpl : GodelLogic.Provable (toBLFormula '' (Γ ∪ ThK P))
        (.impl (GodelLogic.disjList (s.toList.map fun i ↦ D[i.1].toBLFormula))
          (disjList D).toBLFormula) := by
      rw [toBLFormula_disjList]
      refine GodelLogic.Provable.disjList_le fun χ hχ ↦ ?_
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hχ
      exact GodelLogic.Provable.mem_le_disjList
        (List.mem_map.mpr ⟨D[i.1], List.getElem_mem _, rfl⟩)
    obtain ⟨l, hl, hconj⟩ := provable_exists_list_impl (GodelLogic.Provable.mp hs himpl)
    exact hnd l hl hconj
  obtain ⟨w, hwΓ, hwD⟩ :=
    exists_canonicalWorld_of_not_provable_disj Γ (fun i : Fin D.length ↦ D[i.1]) hndFin
  refine ⟨w, hwΓ, fun θ hθ ↦ ?_⟩
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hθ
  exact hwD ⟨idx, hidx⟩

/-- If `K(G) ⊬ φ` and `P` is countable, then `CanonicalWorld P` contains a world falsifying `φ`. -/
theorem CanonicalWorld.nonempty_of_not_provable {P : Type*} [Countable P]
    {φ : BiModalFormula P} (hnp : ¬ Provable ∅ φ) :
    ∃ w : CanonicalWorld P, GodelLogic.eval w.1 φ.toBLFormula < 1 := by
  have hnd : ∀ l : List (BiModalFormula P), (∀ ξ ∈ l, ξ ∈ (∅ : Set (BiModalFormula P))) →
      ¬ Provable ∅ (.impl (conjList l) (disjList [φ])) := by
    intro l hl h
    rw [List.eq_nil_iff_forall_not_mem.mpr hl, conjList_nil, disjList_cons, disjList_nil] at h
    have hjoin : Provable (∅ : Set (BiModalFormula P)) (.impl (φ.join .bot) φ) :=
      ExtProvable.join_le (ExtProvable.impl_refl _) (ExtProvable.bot_impl _)
    exact hnp (ExtProvable.mp (ExtProvable.mp ExtProvable.top h) hjoin)
  obtain ⟨w, _, hw⟩ := exists_canonicalWorld_of_not_provable_list ∅ [φ] hnd
  exact ⟨w, hw φ (by simp)⟩

private def gammaSet {P : Type*} (S : Finset (BiModalFormula P))
    (u : CanonicalWorld P) (t : unitInterval) : Set (BiModalFormula P) :=
  { ξ | (ξ ∈ S ∧ t < u.1 (.box ξ)) ∨
    (∃ θ ∈ S, ∃ θ' ∈ S, u.1 (.dia θ') < u.1 (.box θ) ∧ ξ = (θ.impl θ').impl θ') ∨
    (∃ θ ∈ S, ∃ θ' ∈ S, u.1 (.dia θ') ≤ u.1 (.box θ) ∧ ξ = θ'.impl θ) ∨
    (∃ θ ∈ S, 0 < u.1 (.box θ) ∧ ξ = θ.neg.neg) ∨
    (∃ θ' ∈ S, u.1 (.dia θ') = 0 ∧ ξ = θ'.neg) }

private lemma eq_one_of_one_le {x : unitInterval} (h : (1 : unitInterval) ≤ x) : x = 1 :=
  le_antisymm (Subtype.coe_le_coe.mp (unitInterval.le_one x)) h

private lemma gammaSet_box_gt {P : Type*} (S : Finset (BiModalFormula P))
    (u : CanonicalWorld P) {t : unitInterval} (ht : t < 1) {ξ : BiModalFormula P}
    (hξ : ξ ∈ gammaSet S u t) : t < u.1 (.box ξ) := by
  rcases hξ with ⟨_, hlt⟩ | ⟨θ, _, θ', _, hlt, rfl⟩ | ⟨θ, _, θ', _, hle, rfl⟩ |
      ⟨θ, _, hpos, rfl⟩ | ⟨θ', _, hzero, rfl⟩
  · exact hlt
  · have hmax : GodelLogic.eval u.1
        (((BiModalFormula.box θ).impl (.dia θ')).join (.box ((θ.impl θ').impl θ'))).toBLFormula =
        1 := u.eval_thK_eq_one (ExtProvable.t4 θ θ')
    simp only [toBLFormula_join, toBLFormula_impl, toBLFormula_box, toBLFormula_dia,
      GodelLogic.eval_join, GodelLogic.eval_impl, GodelLogic.eval_atom] at hmax
    have hnot : ¬ u.1 (.box θ) ≤ u.1 (.dia θ') := not_le_of_gt hlt
    have hl : godelImplication (u.1 (.box θ)) (u.1 (.dia θ')) < 1 := by
      classical
      rw [godelImplication_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
      exact lt_of_lt_of_le hlt (Subtype.coe_le_coe.mp (unitInterval.le_one _))
    rcases le_max_iff.mp hmax.ge with h1 | h2
    · exact absurd (eq_one_of_one_le h1) hl.ne
    · rw [eq_one_of_one_le h2]; exact ht
  · have hle' := canonical_eval_le_of_provable u (ExtProvable.fs2 θ' θ)
    simp only [toBLFormula_impl, toBLFormula_dia, toBLFormula_box, GodelLogic.eval_impl,
      GodelLogic.eval_atom] at hle'
    have h1 : godelImplication (u.1 (.dia θ')) (u.1 (.box θ)) = 1 :=
      (hasOrderingProperty_iff.mp hasOrderingProperty_godelImplication _ _).mpr hle
    rw [h1] at hle'
    rw [eq_one_of_one_le hle']; exact ht
  · have hle' := canonical_eval_le_of_provable u (ExtProvable.t2 θ)
    simp only [toBLFormula_neg, toBLFormula_box, GodelLogic.eval_neg, GodelLogic.eval_atom] at hle'
    have hneg : godelImplication (u.1 (.box θ)) 0 = 0 := by
      classical
      rw [godelImplication_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hpos))]
    have h1 : godelImplication (godelImplication (u.1 (.box θ)) 0) 0 = 1 := by
      classical
      rw [hneg, godelImplication_apply, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
    rw [h1] at hle'
    rw [eq_one_of_one_le hle']; exact ht
  · have hle' := canonical_eval_le_of_provable u (ExtProvable.iff_elim_left (ExtProvable.t1 θ'))
    simp only [toBLFormula_neg, toBLFormula_dia, toBLFormula_box, GodelLogic.eval_neg,
      GodelLogic.eval_atom] at hle'
    have h1 : godelImplication (u.1 (.dia θ')) 0 = 1 := by
      classical
      rw [hzero, godelImplication_apply, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
    rw [h1] at hle'
    rw [eq_one_of_one_le hle']; exact ht

private lemma gammaSet_eval_eq_one_of_lt_box {P : Type*} {S : Finset (BiModalFormula P)}
    {u w₀ : CanonicalWorld P} {t : unitInterval}
    (hw : ∀ ξ ∈ gammaSet S u t, GodelLogic.eval w₀.1 ξ.toBLFormula = 1)
    {θ : BiModalFormula P} (hθ : θ ∈ S) (hlt : t < u.1 (.box θ)) :
    GodelLogic.eval w₀.1 θ.toBLFormula = 1 :=
  hw θ (Or.inl ⟨hθ, hlt⟩)

private lemma gammaSet_box_le_dia_of_eq {P : Type*} {S : Finset (BiModalFormula P)}
    {u w₀ : CanonicalWorld P} {t : unitInterval}
    (hw : ∀ ξ ∈ gammaSet S u t, GodelLogic.eval w₀.1 ξ.toBLFormula = 1)
    {θ θ' : BiModalFormula P} (hθ : θ ∈ S) (hθ' : θ' ∈ S)
    (heq : GodelLogic.eval w₀.1 θ.toBLFormula = GodelLogic.eval w₀.1 θ'.toBLFormula)
    (hlt1 : GodelLogic.eval w₀.1 θ'.toBLFormula < 1) :
    u.1 (.box θ) ≤ u.1 (.dia θ') := by
  by_contra hnot
  have h1 := hw _ (Or.inr (Or.inl ⟨θ, hθ, θ', hθ', lt_of_not_ge hnot, rfl⟩))
  simp only [toBLFormula_impl, GodelLogic.eval_impl] at h1
  have hle1 := (hasOrderingProperty_iff.mp hasOrderingProperty_godelImplication _ _).mp h1
  have himp1 : godelImplication (GodelLogic.eval w₀.1 θ.toBLFormula)
      (GodelLogic.eval w₀.1 θ'.toBLFormula) = 1 :=
    (hasOrderingProperty_iff.mp hasOrderingProperty_godelImplication _ _).mpr heq.le
  rw [himp1] at hle1
  exact hlt1.not_ge hle1

private lemma gammaSet_box_lt_dia_of_lt {P : Type*} {S : Finset (BiModalFormula P)}
    {u w₀ : CanonicalWorld P} {t : unitInterval}
    (hw : ∀ ξ ∈ gammaSet S u t, GodelLogic.eval w₀.1 ξ.toBLFormula = 1)
    {θ θ' : BiModalFormula P} (hθ : θ ∈ S) (hθ' : θ' ∈ S)
    (hlt : GodelLogic.eval w₀.1 θ.toBLFormula < GodelLogic.eval w₀.1 θ'.toBLFormula) :
    u.1 (.box θ) < u.1 (.dia θ') := by
  by_contra hnot
  have h1 := hw _ (Or.inr (Or.inr (Or.inl ⟨θ, hθ, θ', hθ', le_of_not_gt hnot, rfl⟩)))
  rw [toBLFormula_impl, GodelLogic.eval_impl] at h1
  exact hlt.not_ge ((hasOrderingProperty_iff.mp hasOrderingProperty_godelImplication _ _).mp h1)

private lemma gammaSet_dia_pos_of_eval_pos {P : Type*} {S : Finset (BiModalFormula P)}
    {u w₀ : CanonicalWorld P} {t : unitInterval}
    (hw : ∀ ξ ∈ gammaSet S u t, GodelLogic.eval w₀.1 ξ.toBLFormula = 1)
    {θ' : BiModalFormula P} (hθ' : θ' ∈ S)
    (hpos : 0 < GodelLogic.eval w₀.1 θ'.toBLFormula) :
    0 < u.1 (.dia θ') := by
  by_contra hnot
  have hz : u.1 (.dia θ') = 0 := le_antisymm (le_of_not_gt hnot) unitInterval.nonneg'
  have h1 := hw _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨θ', hθ', hz, rfl⟩))))
  rw [toBLFormula_neg, GodelLogic.eval_neg] at h1
  exact hpos.not_ge ((hasOrderingProperty_iff.mp hasOrderingProperty_godelImplication _ _).mp h1)

private lemma gammaSet_box_eq_zero_of_eval_zero {P : Type*} {S : Finset (BiModalFormula P)}
    {u w₀ : CanonicalWorld P} {t : unitInterval}
    (hw : ∀ ξ ∈ gammaSet S u t, GodelLogic.eval w₀.1 ξ.toBLFormula = 1)
    {θ : BiModalFormula P} (hθ : θ ∈ S)
    (hz : GodelLogic.eval w₀.1 θ.toBLFormula = 0) :
    u.1 (.box θ) = 0 := by
  by_contra hne
  have hpos : 0 < u.1 (.box θ) := unitInterval.pos_iff_ne_zero.mpr hne
  have h1 := hw _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨θ, hθ, hpos, rfl⟩))))
  simp only [toBLFormula_neg, GodelLogic.eval_neg, hz] at h1
  classical
  have h00 : godelImplication (0 : unitInterval) 0 = 1 := by
    rw [godelImplication_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h
  rw [h00, godelImplication_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt zero_lt_one))] at h1
  exact zero_ne_one h1

private lemma lt_biInf_finset_of_lt_one {α : Type*} {B : Finset α}
    {f : α → unitInterval} {c : unitInterval} (hc : c < 1) (h : ∀ x ∈ B, c < f x) :
    c < ⨅ x ∈ B, f x := by
  by_cases hB : B.Nonempty
  · exact (lt_biInf_finset_of_nonempty hB).mpr h
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB]
    simp only [Finset.notMem_empty, iInf_false, iInf_top]
    exact lt_of_lt_of_le hc le_top

private lemma exists_eval_grid {P : Type*} (S : Finset (BiModalFormula P))
    (w₀ : CanonicalWorld P) :
    ∃ (k : ℕ) (y : Fin (k + 2) → unitInterval),
      y 0 = 0 ∧ y (Fin.last (k + 1)) = 1 ∧ StrictMono y ∧
      ∀ θ ∈ S, ∃ i : Fin (k + 2), y i = GodelLogic.eval w₀.1 θ.toBLFormula := by
  classical
  let Y : Finset unitInterval :=
    insert 0 (insert 1 (S.image fun θ ↦ GodelLogic.eval w₀.1 θ.toBLFormula))
  let ys : List unitInterval := Y.sort (· ≤ ·)
  have h0_mem : (0 : unitInterval) ∈ ys := (Finset.mem_sort _).mpr (Finset.mem_insert_self _ _)
  have h1_mem : (1 : unitInterval) ∈ ys :=
    (Finset.mem_sort _).mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hnodup : ys.Nodup := Y.sort_nodup (· ≤ ·)
  have hsorted : ys.Pairwise (· ≤ ·) := Y.pairwise_sort (· ≤ ·)
  have hlen : 2 ≤ ys.length := by
    obtain ⟨i0, hi0, hi0_eq⟩ := List.mem_iff_getElem.mp h0_mem
    obtain ⟨i1, hi1, hi1_eq⟩ := List.mem_iff_getElem.mp h1_mem
    have hne : i0 ≠ i1 := by intro heq; subst heq; exact zero_ne_one (hi0_eq.symm.trans hi1_eq)
    omega
  have hget : ∀ a b (ha : a < ys.length) (hb : b < ys.length), a = b → ys[a] = ys[b] := by
    rintro a _ ha hb rfl; rfl
  refine ⟨ys.length - 2, fun i ↦ ys[i.1]'(by omega), ?_, ?_, ?_, ?_⟩
  · have hmono : ∀ i : Fin ys.length, ys[0] ≤ ys[i.1] := fun i ↦ by
      rcases eq_or_lt_of_le (Nat.zero_le i.1) with heq | hlt
      · exact le_of_eq (hget 0 i.1 (by omega) i.2 heq)
      · exact List.pairwise_iff_getElem.mp hsorted 0 i.1 (by omega) i.2 hlt
    obtain ⟨i0, hi0, hi0_eq⟩ := List.mem_iff_getElem.mp h0_mem
    exact le_antisymm (hi0_eq ▸ hmono ⟨i0, hi0⟩) unitInterval.nonneg'
  · have hmono : ∀ i : Fin ys.length, ys[i.1] ≤ ys[ys.length - 1] := fun i ↦ by
      rcases eq_or_lt_of_le (show i.1 ≤ ys.length - 1 by have := i.2; omega) with heq | hlt
      · exact le_of_eq (hget i.1 (ys.length - 1) i.2 (by omega) heq)
      · exact List.pairwise_iff_getElem.mp hsorted i.1 (ys.length - 1) i.2 (by omega) hlt
    obtain ⟨i1, hi1, hi1_eq⟩ := List.mem_iff_getElem.mp h1_mem
    have hlast : (Fin.last (ys.length - 2 + 1)).1 = ys.length - 1 := by rw [Fin.val_last]; omega
    have h1le' : 1 ≤ ys[(Fin.last (ys.length - 2 + 1)).1]'(by omega) :=
      (hget _ _ (by omega) (by omega) hlast).symm ▸ (hi1_eq ▸ hmono ⟨i1, hi1⟩)
    exact le_antisymm (unitInterval.le_one _) h1le'
  · intro i j hij
    have hle : ys[i.1] ≤ ys[j.1] :=
      List.pairwise_iff_getElem.mp hsorted i.1 j.1 (by omega) (by omega) (Fin.mk_lt_mk.mp hij)
    have hne : ys[i.1] ≠ ys[j.1] := fun heq ↦
      (Fin.mk_lt_mk.mp hij).ne (Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) heq))
    exact lt_of_le_of_ne hle hne
  · intro θ hθ
    have hmem : GodelLogic.eval w₀.1 θ.toBLFormula ∈ ys :=
      (Finset.mem_sort _).mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ hθ)))
    obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨⟨idx, by omega⟩, hidx_eq⟩

end CanonicalModel

section TruthLemmaAndCompleteness

open unitInterval BiModalFormula

private lemma box_le_comp_of_gamma {P : Type*} {S : Finset (BiModalFormula P)}
    {u w₀ : CanonicalWorld P} {t : unitInterval}
    (hw₀Γ : ∀ ξ ∈ gammaSet S u t, GodelLogic.eval w₀.1 ξ.toBLFormula = 1)
    {k : ℕ} {y : Fin (k + 2) → unitInterval} (hy0 : y 0 = 0) (hy1 : y (Fin.last (k + 1)) = 1)
    (hy_mem : ∀ θ ∈ S, ∃ i : Fin (k + 2), y i = GodelLogic.eval w₀.1 θ.toBLFormula)
    {f : unitInterval → unitInterval} (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hf_mono : StrictMono f)
    {L : Fin (k + 2) → unitInterval} (hfL : ∀ i, L i ≤ f (y i))
    (hL_box : ∀ θ ∈ S, u.1 (.box θ) ≤ t → ∀ i : Fin (k + 2),
      GodelLogic.eval w₀.1 θ.toBLFormula = y i → i ≠ 0 → i ≠ Fin.last (k + 1) →
      u.1 (.box θ) ≤ L i) :
    ∀ θ ∈ S, u.1 (.box θ) ≤
      GodelLogic.eval (w₀.compStrictMono f hf0 hf1 hf_mono).1 θ.toBLFormula := by
  intro θ hθ
  rw [CanonicalWorld.coe_compStrictMono, eval_comp_strictMono f hf0 hf1 hf_mono]
  by_cases hθ_box : t < u.1 (.box θ)
  · rw [gammaSet_eval_eq_one_of_lt_box hw₀Γ hθ hθ_box, hf1]
    exact Subtype.coe_le_coe.mp (unitInterval.le_one _)
  · obtain ⟨i, hi⟩ := hy_mem θ hθ
    by_cases hi0 : i = 0
    · rw [gammaSet_box_eq_zero_of_eval_zero hw₀Γ hθ (by rw [← hi, hi0, hy0])]
      exact unitInterval.nonneg'
    · by_cases hi1 : i = Fin.last (k + 1)
      · rw [← hi, hi1, hy1, hf1]
        exact Subtype.coe_le_coe.mp (unitInterval.le_one _)
      · rw [← hi]
        exact (hL_box θ hθ (le_of_not_gt hθ_box) i hi.symm hi0 hi1).trans (hfL i)

private lemma exists_box_witness {P : Type*} [Countable P]
    {S : Finset (BiModalFormula P)} (u : CanonicalWorld P) {ψ : BiModalFormula P}
    (hψ : ψ ∈ S) {b : unitInterval} (hb : u.1 (.box ψ) < b) :
    ∃ w : CanonicalWorld P,
      GodelLogic.eval w.1 ψ.toBLFormula < canonicalRel S u w ∧
      GodelLogic.eval w.1 ψ.toBLFormula < b := by
  classical
  set α := u.1 (.box ψ)
  have hα_lt_one : α < 1 := lt_of_lt_of_le hb (unitInterval.le_one _)
  let M : List (BiModalFormula P) := S.toList.filter (fun θ ↦ decide (u.1 (.dia θ) ≤ α))
  let D : List (BiModalFormula P) := ψ :: M
  let Γ : Set (BiModalFormula P) := gammaSet S u α
  have hnd : ∀ l : List (BiModalFormula P), (∀ ξ ∈ l, ξ ∈ Γ) →
      ¬ Provable ∅ (.impl (conjList l) (disjList D)) := by
    intro l hl hconj
    let B := disjList M
    have hprop : Provable (∅ : Set (BiModalFormula P))
        (.impl (.impl B ψ) (.impl (ψ.join B) ψ)) := by
      rw [provable_def, ExtProvable.iff_godelProvable]
      simp only [toBLFormula_impl, toBLFormula_join]
      exact GodelLogic.Provable.mono (Set.empty_subset _)
        (GodelLogic.Provable.deduction_intro (GodelLogic.Provable.join_le
          (GodelLogic.Provable.impl_refl _) (GodelLogic.Provable.ax_mem (Set.mem_insert _ _))))
    have hbox_impl : Provable (∅ : Set (BiModalFormula P))
        (.impl (.impl (.dia B) (.box ψ)) (.impl (.box (ψ.join B)) (.box ψ))) :=
      ExtProvable.impl_trans (ExtProvable.fs2 B ψ)
        (ExtProvable.impl_trans (ExtProvable.box_mono hprop) (ExtProvable.k_box (ψ.join B) ψ))
    have hdiaB : u.1 (.dia B) ≤ α := dia_disjList_le u fun θ hθ ↦ by
      simp only [M, List.mem_filter, decide_eq_true_eq] at hθ
      exact hθ.2
    have hle_box : u.1 (.box (ψ.join B)) ≤ α := by
      have hev := canonical_eval_le_of_provable u hbox_impl
      simp only [toBLFormula_impl, toBLFormula_dia, toBLFormula_box, GodelLogic.eval_impl,
        GodelLogic.eval_atom] at hev
      rw [(hasOrderingProperty_iff.mp hasOrderingProperty_godelImplication _ _).mpr hdiaB] at hev
      exact (hasOrderingProperty_iff.mp hasOrderingProperty_godelImplication _ _).mp
        (eq_one_of_one_le hev)
    have hbox_conj : u.1 (.box (conjList l)) ≤ u.1 (.box (ψ.join B)) := by
      simpa only [toBLFormula_box, GodelLogic.eval_atom] using
        canonical_eval_le_of_provable u
          (ExtProvable.box_mono (show Provable ∅ (.impl (conjList l) (ψ.join B)) from hconj))
    have hlt_conj : α < u.1 (.box (conjList l)) :=
      lt_box_conjList u hα_lt_one fun ξ hξ ↦ gammaSet_box_gt S u hα_lt_one (hl ξ hξ)
    exact (lt_of_lt_of_le (lt_of_lt_of_le hlt_conj hbox_conj) hle_box).false
  obtain ⟨w₀, hw₀Γ, hw₀D⟩ := exists_canonicalWorld_of_not_provable_list Γ D hnd
  have hw₀ψ : GodelLogic.eval w₀.1 ψ.toBLFormula < 1 := hw₀D ψ (by simp [D])
  have hw₀M : ∀ θ ∈ S, u.1 (.dia θ) ≤ α → GodelLogic.eval w₀.1 θ.toBLFormula < 1 :=
    fun θ hθ hle ↦ hw₀D θ (List.mem_cons_of_mem _
      (List.mem_filter.mpr ⟨Finset.mem_toList.mpr hθ, decide_eq_true hle⟩))
  obtain ⟨k, y, hy0, hy1, hy_mono, hy_mem⟩ := exists_eval_grid S w₀
  let m : unitInterval := min b (⨅ θ ∈ S.filter (fun θ ↦ α < u.1 (.dia θ)), u.1 (.dia θ))
  have hm_gt : α < m := lt_min hb (lt_biInf_finset_of_lt_one hα_lt_one fun θ hθ ↦
    (Finset.mem_filter.mp hθ).2)
  let c : unitInterval := unitMid α m
  have hc_gt : α < c := left_lt_unitMid hm_gt
  let SL : Fin (k + 2) → Finset (BiModalFormula P) := fun i ↦
    S.filter (fun θ ↦ u.1 (.box θ) ≤ α ∧ GodelLogic.eval w₀.1 θ.toBLFormula = y i)
  let SU : Fin (k + 2) → Finset (BiModalFormula P) := fun i ↦
    S.filter (fun θ' ↦ u.1 (.dia θ') ≤ α ∧ GodelLogic.eval w₀.1 θ'.toBLFormula = y i)
  let L : Fin (k + 2) → unitInterval := fun i ↦
    if i = 0 then 0 else if i = Fin.last (k + 1) then 1 else (SL i).sup fun θ ↦ u.1 (.box θ)
  let U : Fin (k + 2) → unitInterval := fun i ↦
    if i = Fin.last (k + 1) then 1
    else if y i = GodelLogic.eval w₀.1 ψ.toBLFormula then min (⨅ θ' ∈ SU i, u.1 (.dia θ')) c
    else ⨅ θ' ∈ SU i, u.1 (.dia θ')
  have hL0 : L 0 = 0 := by simp [L]
  have hU1 : U (Fin.last (k + 1)) = 1 := by simp [U]
  have hL_le_alpha : ∀ i : Fin (k + 2), i ≠ Fin.last (k + 1) → L i ≤ α := by
    intro i hi1
    dsimp only [L]
    split_ifs
    · exact unitInterval.nonneg'
    · exact Finset.sup_le (f := fun θ ↦ u.1 (.box θ)) fun θ hθ ↦ (Finset.mem_filter.mp hθ).2.1
  have hLU_diag : ∀ i : Fin (k + 2), L i ≤ U i := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0; rw [hL0]; exact unitInterval.nonneg'
    · by_cases hi1 : i = Fin.last (k + 1)
      · subst hi1; rw [hU1]; exact unitInterval.le_one _
      · have hL_eq : L i = (SL i).sup fun θ ↦ u.1 (.box θ) := by
          simp only [L, hi0, hi1, ↓reduceIte]
        have hyi_lt1 : y i < 1 := hy1 ▸ hy_mono (lt_of_le_of_ne (Fin.le_last i) hi1)
        have hL_le_raw : L i ≤ ⨅ θ' ∈ SU i, u.1 (.dia θ') := by
          rw [hL_eq]
          refine Finset.sup_le (f := fun θ ↦ u.1 (.box θ)) fun θ hθ ↦ le_iInf₂ fun θ' hθ' ↦ ?_
          obtain ⟨hθS, _, hθy⟩ := Finset.mem_filter.mp hθ
          obtain ⟨hθ'S, _, hθ'y⟩ := Finset.mem_filter.mp hθ'
          exact gammaSet_box_le_dia_of_eq hw₀Γ hθS hθ'S (hθy.trans hθ'y.symm) (hθ'y ▸ hyi_lt1)
        simp only [U, hi1, ↓reduceIte]
        split_ifs
        · exact le_min hL_le_raw (lt_of_le_of_lt (hL_le_alpha i hi1) hc_gt).le
        · exact hL_le_raw
  have hLU_strict : ∀ ⦃i j : Fin (k + 2)⦄, i < j → L i < U j := by
    intro i j hij
    have hi1 : i ≠ Fin.last (k + 1) := (lt_of_lt_of_le hij (Fin.le_last j)).ne
    by_cases hj1 : j = Fin.last (k + 1)
    · subst hj1; rw [hU1]
      exact lt_of_le_of_lt (hL_le_alpha i hi1) hα_lt_one
    · have hyi_lt_hyj : y i < y j := hy_mono hij
      have hj0 : 0 < y j := hy0 ▸ hy_mono (lt_of_le_of_lt (Fin.zero_le i) hij)
      have hL_lt_raw : L i < ⨅ θ' ∈ SU j, u.1 (.dia θ') := by
        refine lt_biInf_finset_of_lt_one
          (lt_of_le_of_lt (hL_le_alpha i hi1) hα_lt_one) fun θ' hθ' ↦ ?_
        obtain ⟨hθ'S, _, hθ'y⟩ := Finset.mem_filter.mp hθ'
        have hpos_dia : 0 < u.1 (.dia θ') := gammaSet_dia_pos_of_eval_pos hw₀Γ hθ'S (hθ'y ▸ hj0)
        by_cases hi0 : i = 0
        · subst hi0; rw [hL0]; exact hpos_dia
        · have hL_eq : L i = (SL i).sup fun θ ↦ u.1 (.box θ) := by
            simp only [L, hi0, hi1, ↓reduceIte]
          rw [hL_eq, Finset.sup_lt_iff hpos_dia]
          intro θ hθ
          obtain ⟨hθS, _, hθy⟩ := Finset.mem_filter.mp hθ
          exact gammaSet_box_lt_dia_of_lt hw₀Γ hθS hθ'S (by rw [hθy, hθ'y]; exact hyi_lt_hyj)
      simp only [U, hj1, ↓reduceIte]
      split_ifs
      · exact lt_min hL_lt_raw (lt_of_le_of_lt (hL_le_alpha i hi1) hc_gt)
      · exact hL_lt_raw
  obtain ⟨f, hf0, hf1, hf_mono, hf_bounds⟩ :=
    exists_strictMono_interval_map y hy0 hy1 hy_mono L U hL0 hU1 hLU_diag hLU_strict
  let w := w₀.compStrictMono f hf0 hf1 hf_mono
  have hw_eval : ∀ χ : BiModalFormula P,
      GodelLogic.eval w.1 χ.toBLFormula = f (GodelLogic.eval w₀.1 χ.toBLFormula) := fun χ ↦
    eval_comp_strictMono f hf0 hf1 hf_mono w₀.1 χ.toBLFormula
  have hwψ_le_c : GodelLogic.eval w.1 ψ.toBLFormula ≤ c := by
    rw [hw_eval ψ]
    obtain ⟨iψ, hiψ⟩ := hy_mem ψ hψ
    by_cases hiψ0 : iψ = 0
    · rw [← hiψ, hiψ0, hy0, hf0]
      exact (lt_of_le_of_lt unitInterval.nonneg' hc_gt).le
    · have hiψ1 : iψ ≠ Fin.last (k + 1) := fun heq ↦ hw₀ψ.ne (by rw [← hiψ, heq, hy1])
      have hU_le_c : U iψ ≤ c := by
        simp only [U, hiψ1, hiψ, ↓reduceIte]
        exact min_le_right _ _
      exact (hiψ ▸ (hf_bounds iψ).2).trans hU_le_c
  have hwψ_lt_m : GodelLogic.eval w.1 ψ.toBLFormula < m :=
    lt_of_le_of_lt hwψ_le_c (unitMid_lt_right hm_gt)
  have hwψ_lt_b : GodelLogic.eval w.1 ψ.toBLFormula < b :=
    lt_of_lt_of_le hwψ_lt_m (min_le_left _ _)
  have hwψ_lt1 : GodelLogic.eval w.1 ψ.toBLFormula < 1 :=
    lt_of_lt_of_le hwψ_lt_b (unitInterval.le_one _)
  refine ⟨w, ?_, hwψ_lt_b⟩
  rw [canonicalRel_def]
  refine lt_biInf_finset_of_lt_one hwψ_lt1 fun θ hθ ↦ lt_min ?_ ?_
  · have hbox_le := box_le_comp_of_gamma hw₀Γ hy0 hy1 hy_mem hf0 hf1 hf_mono
      (fun i ↦ (hf_bounds i).1)
      (fun θ' hθ' hle i hi hi0 hi1 ↦ by
        simp only [L, hi0, hi1, ↓reduceIte]
        exact Finset.le_sup (f := fun χ ↦ u.1 (.box χ)) (Finset.mem_filter.mpr ⟨hθ', hle, hi⟩))
      θ hθ
    rw [(hasOrderingProperty_iff.mp hasOrderingProperty_godelImplication _ _).mpr hbox_le]
    exact hwψ_lt1
  · by_cases hθ_dia : u.1 (.dia θ) ≤ α
    · suffices hdia_ge : GodelLogic.eval w.1 θ.toBLFormula ≤ u.1 (.dia θ) by
        rw [(hasOrderingProperty_iff.mp hasOrderingProperty_godelImplication _ _).mpr hdia_ge]
        exact hwψ_lt1
      obtain ⟨i, hi⟩ := hy_mem θ hθ
      have hi1 : i ≠ Fin.last (k + 1) := fun heq ↦
        (hw₀M θ hθ hθ_dia).ne (by rw [← hi, heq, hy1])
      have hU_le : U i ≤ u.1 (.dia θ) := by
        have hinf : (⨅ θ' ∈ SU i, u.1 (.dia θ')) ≤ u.1 (.dia θ) :=
          biInf_finset_le_mem (Finset.mem_filter.mpr ⟨hθ, hθ_dia, hi.symm⟩)
        simp only [U, hi1, ↓reduceIte]
        split_ifs
        · exact (min_le_left _ _).trans hinf
        · exact hinf
      rw [hw_eval θ, ← hi]
      exact (hf_bounds i).2.trans hU_le
    · have hm_le : m ≤ u.1 (.dia θ) := (min_le_right _ _).trans
        (biInf_finset_le_mem (Finset.mem_filter.mpr ⟨hθ, lt_of_not_ge hθ_dia⟩))
      have hwψ_lt_dia : GodelLogic.eval w.1 ψ.toBLFormula < u.1 (.dia θ) :=
        lt_of_lt_of_le hwψ_lt_m hm_le
      rw [godelImplication_apply]
      split_ifs
      · exact hwψ_lt1
      · exact hwψ_lt_dia

private lemma exists_dia_witness_zero {P : Type*} [Countable P]
    {S : Finset (BiModalFormula P)} (u : CanonicalWorld P) {ψ : BiModalFormula P}
    (hψ : ψ ∈ S) {b : unitInterval} (hb : b < u.1 (.dia ψ))
    (hsplit : ∀ θ ∈ S, u.1 (.dia θ) = 0 ∨ u.1 (.dia ψ) ≤ u.1 (.dia θ)) :
    ∃ w : CanonicalWorld P,
      b < canonicalRel S u w ∧ b < GodelLogic.eval w.1 ψ.toBLFormula := by
  classical
  set α := u.1 (.dia ψ)
  have hα_pos : 0 < α := lt_of_le_of_lt unitInterval.nonneg' hb
  let Γ : Set (BiModalFormula P) := gammaSet S u 0
  have hnd : ∀ l : List (BiModalFormula P), (∀ ξ ∈ l, ξ ∈ Γ) →
      ¬ Provable ∅ (.impl (conjList l) (disjList [ψ.neg])) := by
    intro l hl hconj
    have hjoin : Provable (∅ : Set (BiModalFormula P)) (.impl (disjList [ψ.neg]) ψ.neg) := by
      rw [disjList_cons, disjList_nil]
      exact ExtProvable.join_le (ExtProvable.impl_refl _) (ExtProvable.bot_impl _)
    have hbox_neg : Provable (∅ : Set (BiModalFormula P))
        (.impl (.box (conjList l)) (BiModalFormula.dia ψ).neg) :=
      ExtProvable.impl_trans (ExtProvable.box_mono (ExtProvable.impl_trans hconj hjoin))
        (ExtProvable.iff_elim_right (ExtProvable.t1 ψ))
    have hlt_conj : 0 < u.1 (.box (conjList l)) :=
      lt_box_conjList u zero_lt_one fun ξ hξ ↦ gammaSet_box_gt S u zero_lt_one (hl ξ hξ)
    have hev := canonical_eval_le_of_provable u hbox_neg
    simp only [toBLFormula_box, toBLFormula_neg, toBLFormula_dia, GodelLogic.eval_atom,
      GodelLogic.eval_neg] at hev
    rw [godelImplication_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hα_pos))] at hev
    exact (lt_of_lt_of_le hlt_conj hev).not_ge unitInterval.nonneg'
  obtain ⟨w₀, hw₀Γ, hw₀ψ_neg⟩ := exists_canonicalWorld_of_not_provable_list Γ [ψ.neg] hnd
  have hw₀ψ_pos : 0 < GodelLogic.eval w₀.1 ψ.toBLFormula := by
    have hneg := hw₀ψ_neg ψ.neg (by simp)
    rw [toBLFormula_neg, GodelLogic.eval_neg, godelImplication_apply] at hneg
    by_contra hnot
    have hz : GodelLogic.eval w₀.1 ψ.toBLFormula = 0 :=
      le_antisymm (le_of_not_gt hnot) unitInterval.nonneg'
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hz.le h)] at hneg
    exact lt_irrefl (1 : unitInterval) hneg
  obtain ⟨k, y, hy0, hy1, hy_mono, hy_mem⟩ := exists_eval_grid S w₀
  let m : unitInterval := unitMid b α
  have hm_gt : b < m := left_lt_unitMid hb
  have hm_lt_one : m < 1 := lt_of_lt_of_le (unitMid_lt_right hb) (unitInterval.le_one _)
  let L : Fin (k + 2) → unitInterval := fun i ↦
    if i = 0 then 0
    else if i = Fin.last (k + 1) then 1
    else if y i = GodelLogic.eval w₀.1 ψ.toBLFormula then m else 0
  let U : Fin (k + 2) → unitInterval := fun _ ↦ 1
  have hL0 : L 0 = 0 := by simp [L]
  have hU1 : U (Fin.last (k + 1)) = 1 := rfl
  have hL_lt_one : ∀ i : Fin (k + 2), i ≠ Fin.last (k + 1) → L i < 1 := by
    intro i hi1
    dsimp only [L]
    split_ifs
    · exact zero_lt_one
    · exact hm_lt_one
    · exact zero_lt_one
  obtain ⟨f, hf0, hf1, hf_mono, hf_bounds⟩ := exists_strictMono_interval_map y hy0 hy1 hy_mono L U
    hL0 hU1 (fun _ ↦ unitInterval.le_one _)
    (fun i j hij ↦ hL_lt_one i (lt_of_lt_of_le hij (Fin.le_last j)).ne)
  let w := w₀.compStrictMono f hf0 hf1 hf_mono
  have hw_eval : ∀ χ : BiModalFormula P,
      GodelLogic.eval w.1 χ.toBLFormula = f (GodelLogic.eval w₀.1 χ.toBLFormula) := fun χ ↦
    eval_comp_strictMono f hf0 hf1 hf_mono w₀.1 χ.toBLFormula
  have hm_le_wψ : m ≤ GodelLogic.eval w.1 ψ.toBLFormula := by
    rw [hw_eval ψ]
    obtain ⟨iψ, hiψ⟩ := hy_mem ψ hψ
    have hiψ0 : iψ ≠ 0 := fun heq ↦ hw₀ψ_pos.ne' (by rw [← hiψ, heq, hy0])
    by_cases hiψ1 : iψ = Fin.last (k + 1)
    · rw [← hiψ, hiψ1, hy1, hf1]; exact hm_lt_one.le
    · have hL_eq : L iψ = m := by simp only [L, hiψ0, hiψ1, hiψ, ↓reduceIte]
      rw [← hiψ, ← hL_eq]; exact (hf_bounds iψ).1
  refine ⟨w, ?_, lt_of_lt_of_le hm_gt hm_le_wψ⟩
  rw [canonicalRel_def]
  refine lt_biInf_finset_of_lt_one (lt_of_lt_of_le hb (unitInterval.le_one _)) fun θ hθ ↦
    lt_min ?_ ?_
  · suffices hbox_le : u.1 (.box θ) ≤ GodelLogic.eval w.1 θ.toBLFormula by
      rw [(hasOrderingProperty_iff.mp hasOrderingProperty_godelImplication _ _).mpr hbox_le]
      exact lt_of_lt_of_le hb (unitInterval.le_one _)
    by_cases hpos : 0 < u.1 (.box θ)
    · rw [hw_eval θ, gammaSet_eval_eq_one_of_lt_box hw₀Γ hθ hpos, hf1]
      exact unitInterval.le_one _
    · rw [le_antisymm (le_of_not_gt hpos) unitInterval.nonneg']
      exact unitInterval.nonneg'
  · rcases hsplit θ hθ with hz | hge
    · have hw0 : GodelLogic.eval w₀.1 θ.toBLFormula = 0 := by
        by_contra hne
        exact (gammaSet_dia_pos_of_eval_pos hw₀Γ hθ (unitInterval.pos_iff_ne_zero.mpr hne)).ne' hz
      rw [hw_eval θ, hw0, hf0, hz, godelImplication_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
      exact lt_of_lt_of_le hb (unitInterval.le_one _)
    · rw [godelImplication_apply]
      split_ifs
      · exact lt_of_lt_of_le hb (unitInterval.le_one _)
      · exact lt_of_lt_of_le hb hge

private lemma exists_dia_witness_pos {P : Type*} [Countable P]
    {S : Finset (BiModalFormula P)} (u : CanonicalWorld P) {ψ : BiModalFormula P}
    (hψ : ψ ∈ S) {b δ : unitInterval} (hb : b < u.1 (.dia ψ)) (_hδ_pos : 0 < δ)
    (hδ_lt : δ < u.1 (.dia ψ))
    (hδ_mem : ∃ θ₀ ∈ S, u.1 (.dia θ₀) = δ)
    (hsplit : ∀ θ ∈ S, u.1 (.dia θ) ≤ δ ∨ u.1 (.dia ψ) ≤ u.1 (.dia θ)) :
    ∃ w : CanonicalWorld P,
      b < canonicalRel S u w ∧ b < GodelLogic.eval w.1 ψ.toBLFormula := by
  classical
  set α := u.1 (.dia ψ)
  have hδ_lt1 : δ < 1 := lt_of_lt_of_le hδ_lt (unitInterval.le_one _)
  let m : unitInterval := unitMid (max b δ) α
  have hm_gt : max b δ < m := left_lt_unitMid (max_lt hb hδ_lt)
  have hm_lt1 : m < 1 := lt_of_lt_of_le (unitMid_lt_right (max_lt hb hδ_lt)) (unitInterval.le_one _)
  have hb_lt_m : b < m := lt_of_le_of_lt (le_max_left _ _) hm_gt
  have hδ_lt_m : δ < m := lt_of_le_of_lt (le_max_right _ _) hm_gt
  let M : List (BiModalFormula P) := S.toList.filter (fun θ' ↦ decide (u.1 (.dia θ') ≤ δ))
  let E : List (BiModalFormula P) := M.map fun θ' ↦ ψ.impl θ'
  let Γ : Set (BiModalFormula P) := gammaSet S u δ
  have hnd : ∀ l : List (BiModalFormula P), (∀ ξ ∈ l, ξ ∈ Γ) →
      ¬ Provable ∅ (.impl (conjList l) (disjList E)) := by
    intro l hl hconj
    have himp_M : Provable (∅ : Set (BiModalFormula P))
        (.impl (conjList l) (.impl ψ (disjList M))) :=
      ExtProvable.impl_trans hconj (provable_disjList_impl_impl_disjList ψ M)
    have hbox_dia : Provable (∅ : Set (BiModalFormula P))
        (.impl (.box (conjList l)) (.impl (.dia ψ) (.dia (disjList M)))) :=
      ExtProvable.impl_trans (ExtProvable.box_mono himp_M) (ExtProvable.p_ax ψ (disjList M))
    have hdia_M : u.1 (.dia (disjList M)) ≤ δ := dia_disjList_le u fun θ' hθ' ↦ by
      simp only [M, List.mem_filter, decide_eq_true_eq] at hθ'
      exact hθ'.2
    have hlt_conj : δ < u.1 (.box (conjList l)) :=
      lt_box_conjList u hδ_lt1 fun ξ hξ ↦ gammaSet_box_gt S u hδ_lt1 (hl ξ hξ)
    have hev := canonical_eval_le_of_provable u hbox_dia
    simp only [toBLFormula_box, toBLFormula_impl, toBLFormula_dia, GodelLogic.eval_atom,
      GodelLogic.eval_impl] at hev
    have hnot : ¬ α ≤ u.1 (.dia (disjList M)) := not_le_of_gt (lt_of_le_of_lt hdia_M hδ_lt)
    rw [godelImplication_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)] at hev
    exact (lt_of_lt_of_le hlt_conj (hev.trans hdia_M)).false
  obtain ⟨w₀, hw₀Γ, hw₀E⟩ := exists_canonicalWorld_of_not_provable_list Γ E hnd
  have hw₀M_lt : ∀ θ' ∈ S, u.1 (.dia θ') ≤ δ →
      GodelLogic.eval w₀.1 θ'.toBLFormula < GodelLogic.eval w₀.1 ψ.toBLFormula := by
    intro θ' hθ' hle
    have h1 := hw₀E (ψ.impl θ') (List.mem_map.mpr ⟨θ',
      List.mem_filter.mpr ⟨Finset.mem_toList.mpr hθ', decide_eq_true hle⟩, rfl⟩)
    rw [toBLFormula_impl, GodelLogic.eval_impl, godelImplication_apply] at h1
    by_contra hnot
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (le_of_not_gt hnot) h)] at h1
    exact lt_irrefl (1 : unitInterval) h1
  have hw₀ψ_pos : 0 < GodelLogic.eval w₀.1 ψ.toBLFormula := by
    obtain ⟨θ₀, hθ₀S, hθ₀δ⟩ := hδ_mem
    exact lt_of_le_of_lt unitInterval.nonneg' (hw₀M_lt θ₀ hθ₀S hθ₀δ.le)
  obtain ⟨k, y, hy0, hy1, hy_mono, hy_mem⟩ := exists_eval_grid S w₀
  let SL : Fin (k + 2) → Finset (BiModalFormula P) := fun i ↦
    S.filter (fun θ ↦ u.1 (.box θ) ≤ δ ∧ GodelLogic.eval w₀.1 θ.toBLFormula = y i)
  let SU : Fin (k + 2) → Finset (BiModalFormula P) := fun i ↦
    S.filter (fun θ' ↦ u.1 (.dia θ') ≤ δ ∧ GodelLogic.eval w₀.1 θ'.toBLFormula = y i)
  let L : Fin (k + 2) → unitInterval := fun i ↦
    if i = 0 then 0
    else if i = Fin.last (k + 1) then 1
    else if y i = GodelLogic.eval w₀.1 ψ.toBLFormula then
      max ((SL i).sup fun θ ↦ u.1 (.box θ)) m
    else (SL i).sup fun θ ↦ u.1 (.box θ)
  let U : Fin (k + 2) → unitInterval := fun i ↦
    if i = Fin.last (k + 1) then 1 else ⨅ θ' ∈ SU i, u.1 (.dia θ')
  have hL0 : L 0 = 0 := by simp [L]
  have hU1 : U (Fin.last (k + 1)) = 1 := by simp [U]
  have hSU_empty_of_ge : ∀ i : Fin (k + 2),
      GodelLogic.eval w₀.1 ψ.toBLFormula ≤ y i → SU i = ∅ := by
    intro i hi
    ext θ'
    simp only [SU, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hθ'S hle hEq
    exact (hw₀M_lt θ' hθ'S hle).not_ge (hEq ▸ hi)
  have hL_le_m : ∀ i : Fin (k + 2), i ≠ Fin.last (k + 1) → L i ≤ m := by
    intro i hi1
    dsimp only [L]
    split_ifs
    · exact unitInterval.nonneg'
    · exact max_le (Finset.sup_le (f := fun θ ↦ u.1 (.box θ)) fun θ hθ ↦
        (Finset.mem_filter.mp hθ).2.1.trans hδ_lt_m.le) le_rfl
    · exact Finset.sup_le (f := fun θ ↦ u.1 (.box θ)) fun θ hθ ↦
        (Finset.mem_filter.mp hθ).2.1.trans hδ_lt_m.le
  have hLU_diag : ∀ i : Fin (k + 2), L i ≤ U i := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0; rw [hL0]; exact unitInterval.nonneg'
    · by_cases hi1 : i = Fin.last (k + 1)
      · subst hi1; rw [hU1]; exact unitInterval.le_one _
      · simp only [U, hi1, ↓reduceIte]
        by_cases hyi_ge : GodelLogic.eval w₀.1 ψ.toBLFormula ≤ y i
        · rw [hSU_empty_of_ge i hyi_ge]
          simp only [Finset.notMem_empty, iInf_false, iInf_top]
          exact (hL_le_m i hi1).trans hm_lt1.le
        · have hyi_ne : y i ≠ GodelLogic.eval w₀.1 ψ.toBLFormula := ne_of_lt (lt_of_not_ge hyi_ge)
          have hL_eq : L i = (SL i).sup fun θ ↦ u.1 (.box θ) := by
            simp only [L, hi0, hi1, hyi_ne, ↓reduceIte]
          have hyi_lt1 : y i < 1 := hy1 ▸ hy_mono (lt_of_le_of_ne (Fin.le_last i) hi1)
          rw [hL_eq]
          refine Finset.sup_le (f := fun θ ↦ u.1 (.box θ)) fun θ hθ ↦ le_iInf₂ fun θ' hθ' ↦ ?_
          obtain ⟨hθS, _, hθy⟩ := Finset.mem_filter.mp hθ
          obtain ⟨hθ'S, _, hθ'y⟩ := Finset.mem_filter.mp hθ'
          exact gammaSet_box_le_dia_of_eq hw₀Γ hθS hθ'S (hθy.trans hθ'y.symm) (hθ'y ▸ hyi_lt1)
  have hLU_strict : ∀ ⦃i j : Fin (k + 2)⦄, i < j → L i < U j := by
    intro i j hij
    have hi1 : i ≠ Fin.last (k + 1) := (lt_of_lt_of_le hij (Fin.le_last j)).ne
    by_cases hj1 : j = Fin.last (k + 1)
    · subst hj1; rw [hU1]
      exact lt_of_le_of_lt (hL_le_m i hi1) hm_lt1
    · simp only [U, hj1, ↓reduceIte]
      by_cases hyj_ge : GodelLogic.eval w₀.1 ψ.toBLFormula ≤ y j
      · rw [hSU_empty_of_ge j hyj_ge]
        simp only [Finset.notMem_empty, iInf_false, iInf_top]
        exact lt_of_le_of_lt (hL_le_m i hi1) hm_lt1
      · have hyj_lt : y j < GodelLogic.eval w₀.1 ψ.toBLFormula := lt_of_not_ge hyj_ge
        have hyi_lt_hyj : y i < y j := hy_mono hij
        have hyi_ne : y i ≠ GodelLogic.eval w₀.1 ψ.toBLFormula := (hyi_lt_hyj.trans hyj_lt).ne
        have hj0 : 0 < y j := hy0 ▸ hy_mono (lt_of_le_of_lt (Fin.zero_le i) hij)
        refine lt_biInf_finset_of_lt_one
          (lt_of_le_of_lt (hL_le_m i hi1) hm_lt1) fun θ' hθ' ↦ ?_
        obtain ⟨hθ'S, _, hθ'y⟩ := Finset.mem_filter.mp hθ'
        have hpos_dia : 0 < u.1 (.dia θ') := gammaSet_dia_pos_of_eval_pos hw₀Γ hθ'S (hθ'y ▸ hj0)
        by_cases hi0 : i = 0
        · subst hi0; rw [hL0]; exact hpos_dia
        · have hL_eq : L i = (SL i).sup fun θ ↦ u.1 (.box θ) := by
            simp only [L, hi0, hi1, hyi_ne, ↓reduceIte]
          rw [hL_eq, Finset.sup_lt_iff hpos_dia]
          intro θ hθ
          obtain ⟨hθS, _, hθy⟩ := Finset.mem_filter.mp hθ
          exact gammaSet_box_lt_dia_of_lt hw₀Γ hθS hθ'S (by rw [hθy, hθ'y]; exact hyi_lt_hyj)
  obtain ⟨f, hf0, hf1, hf_mono, hf_bounds⟩ :=
    exists_strictMono_interval_map y hy0 hy1 hy_mono L U hL0 hU1 hLU_diag hLU_strict
  let w := w₀.compStrictMono f hf0 hf1 hf_mono
  have hw_eval : ∀ χ : BiModalFormula P,
      GodelLogic.eval w.1 χ.toBLFormula = f (GodelLogic.eval w₀.1 χ.toBLFormula) := fun χ ↦
    eval_comp_strictMono f hf0 hf1 hf_mono w₀.1 χ.toBLFormula
  have hm_le_wψ : m ≤ GodelLogic.eval w.1 ψ.toBLFormula := by
    rw [hw_eval ψ]
    obtain ⟨iψ, hiψ⟩ := hy_mem ψ hψ
    have hiψ0 : iψ ≠ 0 := fun heq ↦ hw₀ψ_pos.ne' (by rw [← hiψ, heq, hy0])
    by_cases hiψ1 : iψ = Fin.last (k + 1)
    · rw [← hiψ, hiψ1, hy1, hf1]; exact hm_lt1.le
    · have hL_ge : m ≤ L iψ := by
        simp only [L, hiψ0, hiψ1, hiψ, ↓reduceIte]
        exact le_max_right _ _
      rw [← hiψ]; exact hL_ge.trans (hf_bounds iψ).1
  refine ⟨w, ?_, lt_of_lt_of_le hb_lt_m hm_le_wψ⟩
  rw [canonicalRel_def]
  refine lt_biInf_finset_of_lt_one (lt_of_lt_of_le hb (unitInterval.le_one _)) fun θ hθ ↦
    lt_min ?_ ?_
  · have hbox_le := box_le_comp_of_gamma hw₀Γ hy0 hy1 hy_mem hf0 hf1 hf_mono
      (fun i ↦ (hf_bounds i).1)
      (fun θ' hθ' hle i hi hi0 hi1 ↦ by
        have hmemSL : θ' ∈ SL i := Finset.mem_filter.mpr ⟨hθ', hle, hi⟩
        dsimp only [L]
        simp only [hi0, hi1, ↓reduceIte]
        split_ifs
        · exact (Finset.le_sup (f := fun χ ↦ u.1 (.box χ)) hmemSL).trans (le_max_left _ _)
        · exact Finset.le_sup (f := fun χ ↦ u.1 (.box χ)) hmemSL)
      θ hθ
    rw [(hasOrderingProperty_iff.mp hasOrderingProperty_godelImplication _ _).mpr hbox_le]
    exact lt_of_lt_of_le hb (unitInterval.le_one _)
  · rcases hsplit θ hθ with hle | hge
    · suffices hdia_ge : GodelLogic.eval w.1 θ.toBLFormula ≤ u.1 (.dia θ) by
        rw [(hasOrderingProperty_iff.mp hasOrderingProperty_godelImplication _ _).mpr hdia_ge]
        exact lt_of_lt_of_le hb (unitInterval.le_one _)
      obtain ⟨i, hi⟩ := hy_mem θ hθ
      have hi1 : i ≠ Fin.last (k + 1) := fun heq ↦
        (lt_of_lt_of_le (hw₀M_lt θ hθ hle) (Subtype.coe_le_coe.mp (unitInterval.le_one _))).ne
          (by rw [← hi, heq, hy1])
      have hU_le : U i ≤ u.1 (.dia θ) := by
        simp only [U, hi1, ↓reduceIte]
        exact biInf_finset_le_mem (Finset.mem_filter.mpr ⟨hθ, hle, hi.symm⟩)
      rw [hw_eval θ, ← hi]
      exact (hf_bounds i).2.trans hU_le
    · rw [godelImplication_apply]
      split_ifs
      · exact lt_of_lt_of_le hb (unitInterval.le_one _)
      · exact lt_of_lt_of_le hb hge

private lemma exists_dia_witness {P : Type*} [Countable P]
    {S : Finset (BiModalFormula P)} (u : CanonicalWorld P) {ψ : BiModalFormula P}
    (hψ : ψ ∈ S) {b : unitInterval} (hb : b < u.1 (.dia ψ)) :
    ∃ w : CanonicalWorld P,
      b < canonicalRel S u w ∧ b < GodelLogic.eval w.1 ψ.toBLFormula := by
  classical
  set α := u.1 (.dia ψ)
  let F := S.filter (fun θ ↦ u.1 (.dia θ) < α)
  let δ : unitInterval := F.sup fun θ ↦ u.1 (.dia θ)
  have hα_pos : 0 < α := lt_of_le_of_lt unitInterval.nonneg' hb
  have hδ_lt : δ < α := by
    rw [Finset.sup_lt_iff hα_pos]
    intro θ hθ; exact (Finset.mem_filter.mp hθ).2
  have hsplit : ∀ θ ∈ S, u.1 (.dia θ) ≤ δ ∨ α ≤ u.1 (.dia θ) := fun θ hθ ↦ by
    by_cases hlt : u.1 (.dia θ) < α
    · exact Or.inl (Finset.le_sup (f := fun θ ↦ u.1 (.dia θ)) (Finset.mem_filter.mpr ⟨hθ, hlt⟩))
    · exact Or.inr (le_of_not_gt hlt)
  by_cases hδ0 : δ = 0
  · refine exists_dia_witness_zero u hψ hb fun θ hθ ↦ ?_
    rcases hsplit θ hθ with hle | hge
    · exact Or.inl (le_antisymm (hδ0 ▸ hle) unitInterval.nonneg')
    · exact Or.inr hge
  · have hδ_pos : 0 < δ := unitInterval.pos_iff_ne_zero.mpr hδ0
    have hF_ne : F.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact hδ0 (by simp [δ, hne, Subtype.ext_iff])
    obtain ⟨θ₀, hθ₀, hθ₀_eq⟩ := F.exists_mem_eq_sup hF_ne fun θ ↦ u.1 (.dia θ)
    exact exists_dia_witness_pos u hψ hb hδ_pos hδ_lt
      ⟨θ₀, (Finset.mem_filter.mp hθ₀).1, hθ₀_eq.symm⟩ hsplit

/-- Truth Lemma: in the canonical Gödel–Kripke model over a countable atom type `P` restricted to
a subformula-closed finite set `S`, modal evaluation coincides with propositional valuation at
every world `u : CanonicalWorld P` and formula `ψ ∈ S`. -/
theorem canonical_truth {P : Type*} [Countable P] {S : Finset (BiModalFormula P)}
    (hS : BiModalFormula.IsSubformulaClosed S) {ψ : BiModalFormula P} (hψ : ψ ∈ S)
    (u : CanonicalWorld P) :
    ψ.eval (canonicalRel S) canonicalVal u = GodelLogic.eval u.1 ψ.toBLFormula := by
  induction ψ generalizing u with
  | atom p => rfl
  | bot => rfl
  | conj α β ih₁ ih₂ =>
    have hmem := hS.1 hψ
    simp only [eval_conj, ih₁ hmem.1 u, ih₂ hmem.2 u, toBLFormula_conj, GodelLogic.eval_conj]
  | impl α β ih₁ ih₂ =>
    have hmem := hS.2.1 hψ
    simp only [eval_impl, ih₁ hmem.1 u, ih₂ hmem.2 u, toBLFormula_impl, GodelLogic.eval_impl]
  | box α ih =>
    have hα : α ∈ S := hS.2.2.1 hψ
    simp only [eval_box, toBLFormula_box, GodelLogic.eval_atom]
    refine le_antisymm ?_ (le_iInf fun w ↦ ?_)
    · by_contra hnot
      have hlt : u.1 (.box α) <
          ⨅ w : CanonicalWorld P, godelImplication (canonicalRel S u w)
            (α.eval (canonicalRel S) canonicalVal w) := lt_of_not_ge hnot
      obtain ⟨w, hw_rel, hw_lt⟩ := exists_box_witness u hα hlt
      rw [← ih hα w] at hw_rel hw_lt
      have himp : godelImplication (canonicalRel S u w)
          (α.eval (canonicalRel S) canonicalVal w) = α.eval (canonicalRel S) canonicalVal w := by
        classical
        rw [godelImplication_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hw_rel))]
      have hle_inf := iInf_le (fun v : CanonicalWorld P ↦
        godelImplication (canonicalRel S u v) (α.eval (canonicalRel S) canonicalVal v)) w
      rw [himp] at hle_inf
      exact (lt_of_le_of_lt hle_inf hw_lt).false
    · rw [ih hα w, le_godelImplication_iff, min_comm, ← le_godelImplication_iff]
      exact (biInf_finset_le_mem hα).trans (min_le_left _ _)
  | dia α ih =>
    have hα : α ∈ S := hS.2.2.2 hψ
    simp only [eval_dia, toBLFormula_dia, GodelLogic.eval_atom]
    refine le_antisymm (iSup_le fun w ↦ ?_) ?_
    · rw [ih hα w, ← le_godelImplication_iff]
      exact (biInf_finset_le_mem hα).trans (min_le_right _ _)
    · by_contra hnot
      have hlt : ⨆ w : CanonicalWorld P, min (canonicalRel S u w)
            (α.eval (canonicalRel S) canonicalVal w) < u.1 (.dia α) := lt_of_not_ge hnot
      obtain ⟨w, hw_rel, hw_val⟩ := exists_dia_witness u hα hlt
      rw [← ih hα w] at hw_val
      have hmin_lt := lt_min hw_rel hw_val
      exact (lt_of_lt_of_le hmin_lt (le_iSup (fun v : CanonicalWorld P ↦
        min (canonicalRel S u v) (α.eval (canonicalRel S) canonicalVal v)) w)).false

private lemma eval_ulift.{v, u_W, u_P} {W : Type u_W} {P : Type u_P}
    (R : W → W → unitInterval) (e : W → P → unitInterval)
    (x : ULift.{v} W) (φ : BiModalFormula P) :
    φ.eval (fun a b : ULift.{v} W ↦ R a.down b.down) (fun a p ↦ e a.down p) x =
      φ.eval R e x.down := by
  induction φ generalizing x with
  | atom _ | bot => rfl
  | conj α β ih₁ ih₂ => simp [ih₁ x, ih₂ x]
  | impl α β ih₁ ih₂ => simp [ih₁ x, ih₂ x]
  | box α ih =>
    simp only [eval_box]
    refine le_antisymm (le_iInf fun y ↦ ?_) (le_iInf fun y ↦ ?_)
    · exact (iInf_le (fun z : ULift.{v} W ↦ godelImplication (R x.down z.down)
        (α.eval (fun a b : ULift.{v} W ↦ R a.down b.down) (fun a p ↦ e a.down p) z)) ⟨y⟩).trans_eq
        (congrArg (godelImplication (R x.down y)) (ih ⟨y⟩))
    · exact (iInf_le (fun z : W ↦ godelImplication (R x.down z) (α.eval R e z)) y.down).trans_eq
        (congrArg (godelImplication (R x.down y.down)) (ih y).symm)
  | dia α ih =>
    simp only [eval_dia]
    refine le_antisymm (iSup_le fun y ↦ ?_) (iSup_le fun y ↦ ?_)
    · exact (congrArg (min (R x.down y.down)) (ih y)).trans_le
        (le_iSup (fun z : W ↦ min (R x.down z) (α.eval R e z)) y.down)
    · exact (congrArg (min (R x.down y)) (ih ⟨y⟩).symm).trans_le
        (le_iSup (fun z : ULift.{v} W ↦ min (R x.down z.down)
          (α.eval (fun a b : ULift.{v} W ↦ R a.down b.down) (fun a p ↦ e a.down p) z)) ⟨y⟩)

/-- Soundness and weak completeness of Caicedo–Rodriguez bi-modal Gödel logic `K(G)` over
all nonempty Gödel–Kripke models in any universe `w`. -/
theorem completeness.{w} {P : Type*} {φ : BiModalFormula P} :
    Valid.{w} φ ↔ Provable ∅ φ := by
  refine ⟨fun hvalid ↦ ?_, Provable.valid.{w}⟩
  classical
  by_contra hnp
  let n : ℕ := Fintype.card φ.atoms
  let e : φ.atoms ≃ Fin n := Fintype.equivFin φ.atoms
  let φFin : BiModalFormula (Fin n) := (φ.restrictAtoms φ.atoms).map e
  have hmap_eq : φFin.map (Subtype.val ∘ e.symm) = φ := by
    dsimp only [φFin]
    have hcomp : ((Subtype.val ∘ e.symm) ∘ e) = Subtype.val := by funext a; simp
    rw [← map_comp, hcomp]
    exact map_subtypeVal_restrictAtoms Finset.Subset.rfl
  have hnpFin : ¬ Provable (∅ : Set (BiModalFormula (Fin n))) φFin := by
    intro hpFin
    have hp := ExtProvable.map (Subtype.val ∘ e.symm) hpFin
    rw [Set.image_empty, hmap_eq] at hp
    exact hnp hp
  obtain ⟨u₀, hu₀⟩ := CanonicalWorld.nonempty_of_not_provable hnpFin
  let S := φFin.subformulas
  have hS : IsSubformulaClosed S := isSubformulaClosed_subformulas φFin
  have htruth := canonical_truth hS (self_mem_subformulas φFin) u₀
  have hltFin : φFin.eval (canonicalRel S) canonicalVal u₀ < 1 := htruth ▸ hu₀
  let W : Type w := ULift.{w} (CanonicalWorld (Fin n))
  let R' : W → W → unitInterval := fun x y ↦ canonicalRel S x.down y.down
  let e' : W → P → unitInterval := fun x p ↦
    if hp : p ∈ φ.atoms then canonicalVal x.down (e ⟨p, hp⟩) else 0
  have hvalidW : φ.eval R' e' ⟨u₀⟩ = 1 := @hvalid W ⟨⟨u₀⟩⟩ R' e' ⟨u₀⟩
  have heval_eq : φ.eval R' e' ⟨u₀⟩ = φFin.eval (canonicalRel S) canonicalVal u₀ := by
    conv_lhs => rw [← hmap_eq]
    rw [eval_map]
    have he_eq : (fun v p ↦ e' v ((Subtype.val ∘ e.symm) p)) =
        (fun v : W ↦ fun a : Fin n ↦ canonicalVal v.down a) := by
      funext v a
      dsimp only [e', Function.comp_apply]
      rw [dite_eq_left_of_eq_true (eq_true (e.symm a).2)]
      simp
    dsimp only [R']
    rw [he_eq, eval_ulift]
  rw [heval_eq] at hvalidW
  exact hltFin.ne hvalidW

/-- Equivalence between `K(G)`-provability from `∅` and Gödel–Kripke validity in universe `w`. -/
theorem provable_empty_iff_valid.{w} {P : Type*} {φ : BiModalFormula P} :
    Provable ∅ φ ↔ Valid.{w} φ :=
  GodelModal.completeness.symm

/-- Completeness direction: every `K(G)`-valid formula in universe `w` is provable in `K(G)`. -/
theorem Valid.completeness.{w} {P : Type*} {φ : BiModalFormula P} (h : Valid.{w} φ) :
    Provable ∅ φ :=
  GodelModal.completeness.mp h

end TruthLemmaAndCompleteness

end GodelModal
