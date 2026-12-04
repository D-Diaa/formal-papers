module

public import PaperLib.Combinatorics.Matroid.Positroid.DecoratedPerm
public import PaperLib.Combinatorics.Matroid.DilworthTruncation

/-!
# CW-Arrows, CCW-Arrows, and Rank Intersecting Submodularity for Decorated Permutations

Clockwise (CW) and counter-clockwise (CCW) arrows and arrow-counting functions associated to a
decorated permutation `π : PaperLib.Matroid.DecoratedPerm n` (Oh–Xiang; Mcalmon–Oh), their
cyclic-interval anti-exceedance duality, deletion-by-one monotonicity for `cwCount`, and
intersecting submodularity of the CCW rank bound `X ↦ π.rank - π.ccwCount (Finset.univ \ X)` on
non-loop positions.

## Main declarations

- `PaperLib.Matroid.DecoratedPerm.cwArrow`, `PaperLib.Matroid.DecoratedPerm.ccwArrow`: CW-arrows
  and CCW-arrows.
- `PaperLib.Matroid.DecoratedPerm.cwCount`, `PaperLib.Matroid.DecoratedPerm.ccwCount`: CW and CCW
  arrow-counting functions on `Finset (Fin n)`, dual identities `cwCount_dual` and `ccwCount_dual`,
  and universal upper bounds `cwCount_le` and `ccwCount_le`.
- `PaperLib.Matroid.DecoratedPerm.card_antiExceedance_inter_cyclicIcc`,
  `PaperLib.Matroid.DecoratedPerm.ccwCount_sdiff_cyclicIcc`: exact cardinality identities on cyclic
  intervals.
- `PaperLib.Matroid.DecoratedPerm.exists_cwCount_erase_ge`: deletion-by-one step inequality for
  `cwCount`.
- `PaperLib.Matroid.DecoratedPerm.nonloopGround`, `PaperLib.Matroid.DecoratedPerm.ccwSubmod`,
  `PaperLib.Matroid.DecoratedPerm.isIntersectingSubmodularOn_ccwSubmod`: intersecting-submodular
  setup for constructing the associated positroid.
-/

public section

namespace PaperLib.Matroid

open _root_.Matroid

namespace DecoratedPerm

section ArrowsAndCounts

variable {n : ℕ}

private lemma exists_notMem_of_ne_univ {A : Finset (Fin n)} (hA : A ≠ Finset.univ) :
    ∃ z : Fin n, z ∉ A := by
  by_contra h; push Not at h; exact hA (Finset.eq_univ_iff_forall.mpr h)

private lemma empty_ne_univ_of_nonempty [NeZero n] : (∅ : Finset (Fin n)) ≠ Finset.univ := by
  intro h; have := h ▸ Finset.mem_univ (0 : Fin n); exact Finset.notMem_empty 0 this

/-- The **CW-arrow** starting at `i : Fin n` of a decorated permutation `π`: all of `Fin n` when
`i` is a coloop, and the closed cyclic interval `[i, π(i)]_cyc` otherwise (Oh–Xiang). -/
def cwArrow (π : DecoratedPerm n) (i : Fin n) : Finset (Fin n) :=
  if π.IsColoop i then Finset.univ else Fin.cyclicIcc i (π.toPerm i)

theorem cwArrow_def (π : DecoratedPerm n) (i : Fin n) :
    π.cwArrow i = if π.IsColoop i then Finset.univ else Fin.cyclicIcc i (π.toPerm i) := by
  exact Eq.refl _

@[simp] theorem cwArrow_of_isColoop {π : DecoratedPerm n} {i : Fin n} (h : π.IsColoop i) :
    π.cwArrow i = Finset.univ := by
  simp [cwArrow, h]

theorem cwArrow_of_not_isColoop {π : DecoratedPerm n} {i : Fin n} (h : ¬ π.IsColoop i) :
    π.cwArrow i = Fin.cyclicIcc i (π.toPerm i) := by
  simp [cwArrow, h]

@[simp, grind =] theorem mem_cwArrow_iff {π : DecoratedPerm n} {i j : Fin n} :
    j ∈ π.cwArrow i ↔ π.IsColoop i ∨ Fin.CyclicLe i j (π.toPerm i) := by
  by_cases h : π.IsColoop i <;> simp [cwArrow, h]

theorem self_mem_cwArrow (π : DecoratedPerm n) (i : Fin n) : i ∈ π.cwArrow i := by
  simp [Fin.cyclicLe_self_left]

theorem apply_mem_cwArrow (π : DecoratedPerm n) (i : Fin n) :
    π.toPerm i ∈ π.cwArrow i := by
  simp

theorem cwArrow_of_isLoop {π : DecoratedPerm n} {i : Fin n} (h : π.IsLoop i) :
    π.cwArrow i = {i} := by
  have hnc : ¬ π.IsColoop i := fun hc ↦ by
    rw [isLoop_def] at h; rw [isColoop_def] at hc; omega
  rw [cwArrow_of_not_isColoop hnc, h.toPerm_eq, Fin.cyclicIcc_self]

/-- The **CCW-arrow** starting at `i : Fin n` of a decorated permutation `π`: all of `Fin n` when
`i` is a loop, and the closed cyclic interval `[π(i), i]_cyc` otherwise (Oh–Xiang). -/
def ccwArrow (π : DecoratedPerm n) (i : Fin n) : Finset (Fin n) :=
  if π.IsLoop i then Finset.univ else Fin.cyclicIcc (π.toPerm i) i

theorem ccwArrow_def (π : DecoratedPerm n) (i : Fin n) :
    π.ccwArrow i = if π.IsLoop i then Finset.univ else Fin.cyclicIcc (π.toPerm i) i := by
  exact Eq.refl _

@[simp] theorem ccwArrow_of_isLoop {π : DecoratedPerm n} {i : Fin n} (h : π.IsLoop i) :
    π.ccwArrow i = Finset.univ := by
  simp [ccwArrow, h]

theorem ccwArrow_of_not_isLoop {π : DecoratedPerm n} {i : Fin n} (h : ¬ π.IsLoop i) :
    π.ccwArrow i = Fin.cyclicIcc (π.toPerm i) i := by
  simp [ccwArrow, h]

@[simp, grind =] theorem mem_ccwArrow_iff {π : DecoratedPerm n} {i j : Fin n} :
    j ∈ π.ccwArrow i ↔ π.IsLoop i ∨ Fin.CyclicLe (π.toPerm i) j i := by
  by_cases h : π.IsLoop i <;> simp [ccwArrow, h]

theorem self_mem_ccwArrow (π : DecoratedPerm n) (i : Fin n) : i ∈ π.ccwArrow i := by
  simp

theorem apply_mem_ccwArrow (π : DecoratedPerm n) (i : Fin n) :
    π.toPerm i ∈ π.ccwArrow i := by
  simp [Fin.cyclicLe_self_left]

theorem ccwArrow_of_isColoop {π : DecoratedPerm n} {i : Fin n} (h : π.IsColoop i) :
    π.ccwArrow i = {i} := by
  have hnl : ¬ π.IsLoop i := fun hl ↦ by
    rw [isLoop_def] at hl; rw [isColoop_def] at h; omega
  rw [ccwArrow_of_not_isLoop hnl, h.toPerm_eq, Fin.cyclicIcc_self]

/-- Exact duality of CW-arrows and CCW-arrows: `π.dual.cwArrow i = π.ccwArrow (π.toPerm.symm i)`.
-/
@[simp] theorem cwArrow_dual (π : DecoratedPerm n) (i : Fin n) :
    π.dual.cwArrow i = π.ccwArrow (π.toPerm.symm i) := by
  by_cases hl : π.IsLoop i
  · have hcol : π.dual.IsColoop i := (isColoop_dual_iff π i).mpr hl
    rw [cwArrow_of_isColoop hcol, hl.symm_eq, ccwArrow_of_isLoop hl]
  · have hncol : ¬ π.dual.IsColoop i := mt (isColoop_dual_iff π i).mp hl
    have hnl : ¬ π.IsLoop (π.toPerm.symm i) := fun h ↦ by
      have hfix := h.toPerm_eq; rw [Equiv.apply_symm_apply] at hfix; exact hl (hfix ▸ h)
    rw [cwArrow_of_not_isColoop hncol, ccwArrow_of_not_isLoop hnl, dual_toPerm,
      Equiv.apply_symm_apply]

/-- Dual of `cwArrow_dual`: `π.dual.ccwArrow i = π.cwArrow (π.toPerm.symm i)`. -/
@[simp] theorem ccwArrow_dual (π : DecoratedPerm n) (i : Fin n) :
    π.dual.ccwArrow i = π.cwArrow (π.toPerm.symm i) := by
  have h := cwArrow_dual π.dual (π.toPerm.symm i)
  rw [dual_dual, dual_toPerm, Equiv.symm_symm, Equiv.apply_symm_apply] at h
  exact h.symm

/-- The **CW-function** `cwCount π A` (Oh–Xiang): counts CW-arrows contained in `A` for proper
`A ⊂neq Fin n`, and equals `n - π.rank` on `Finset.univ`. -/
def cwCount (π : DecoratedPerm n) (A : Finset (Fin n)) : ℕ :=
  if A = Finset.univ then n - π.rank
  else (Finset.univ.filter fun i : Fin n ↦ π.cwArrow i ⊆ A).card

theorem cwCount_def (π : DecoratedPerm n) (A : Finset (Fin n)) :
    π.cwCount A =
      if A = Finset.univ then n - π.rank
      else (Finset.univ.filter fun i : Fin n ↦ π.cwArrow i ⊆ A).card := by
  exact Eq.refl _

@[simp] theorem cwCount_univ (π : DecoratedPerm n) : π.cwCount Finset.univ = n - π.rank := by
  simp [cwCount]

theorem cwCount_of_ne_univ {π : DecoratedPerm n} {A : Finset (Fin n)} (hA : A ≠ Finset.univ) :
    π.cwCount A = (Finset.univ.filter fun i : Fin n ↦ π.cwArrow i ⊆ A).card := by
  simp [cwCount, hA]

@[simp] theorem cwCount_empty [NeZero n] (π : DecoratedPerm n) : π.cwCount ∅ = 0 := by
  rw [cwCount_of_ne_univ empty_ne_univ_of_nonempty, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro i _ hsub
  exact Finset.notMem_empty i (hsub (π.self_mem_cwArrow i))

/-- The **CCW-function** `ccwCount π A` (Oh–Xiang; Mcalmon–Oh): counts CCW-arrows contained in `A`
for proper `A ⊂neq Fin n`, and equals `π.rank` on `Finset.univ`. -/
def ccwCount (π : DecoratedPerm n) (A : Finset (Fin n)) : ℕ :=
  if A = Finset.univ then π.rank
  else (Finset.univ.filter fun i : Fin n ↦ π.ccwArrow i ⊆ A).card

theorem ccwCount_def (π : DecoratedPerm n) (A : Finset (Fin n)) :
    π.ccwCount A =
      if A = Finset.univ then π.rank
      else (Finset.univ.filter fun i : Fin n ↦ π.ccwArrow i ⊆ A).card := by
  exact Eq.refl _

@[simp] theorem ccwCount_univ (π : DecoratedPerm n) : π.ccwCount Finset.univ = π.rank := by
  simp [ccwCount]

theorem ccwCount_of_ne_univ {π : DecoratedPerm n} {A : Finset (Fin n)} (hA : A ≠ Finset.univ) :
    π.ccwCount A = (Finset.univ.filter fun i : Fin n ↦ π.ccwArrow i ⊆ A).card := by
  simp [ccwCount, hA]

@[simp] theorem ccwCount_empty [NeZero n] (π : DecoratedPerm n) : π.ccwCount ∅ = 0 := by
  rw [ccwCount_of_ne_univ empty_ne_univ_of_nonempty, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro i _ hsub
  exact Finset.notMem_empty i (hsub (π.self_mem_ccwArrow i))

/-- Duality of arrow counts: `π.dual.cwCount A = π.ccwCount A`. -/
@[simp] theorem cwCount_dual (π : DecoratedPerm n) (A : Finset (Fin n)) :
    π.dual.cwCount A = π.ccwCount A := by
  by_cases hA : A = Finset.univ
  · subst hA; rw [cwCount_univ, ccwCount_univ]
    have hd := π.rank_dual; omega
  · rw [cwCount_of_ne_univ hA, ccwCount_of_ne_univ hA]
    refine Finset.card_bij (fun i _ ↦ π.toPerm.symm i) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ π.toPerm.symm.injective h) (fun j hj ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, cwArrow_dual] at hi ⊢
      exact hi
    · refine ⟨π.toPerm j, ?_, π.toPerm.symm_apply_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, cwArrow_dual, Equiv.symm_apply_apply]
      exact (Finset.mem_filter.mp hj).2

/-- Duality of arrow counts: `π.dual.ccwCount A = π.cwCount A`. -/
@[simp] theorem ccwCount_dual (π : DecoratedPerm n) (A : Finset (Fin n)) :
    π.dual.ccwCount A = π.cwCount A := by
  have h := cwCount_dual π.dual A
  rw [dual_dual] at h
  exact h.symm

/-- Monotonicity of `cwCount` among proper subsets `A ⊆ B ⊂neq Finset.univ`. -/
theorem cwCount_mono_of_ne_univ (π : DecoratedPerm n) {A B : Finset (Fin n)} (hAB : A ⊆ B)
    (hB : B ≠ Finset.univ) : π.cwCount A ≤ π.cwCount B := by
  have hA : A ≠ Finset.univ := fun h ↦ hB (Finset.eq_univ_iff_forall.mpr fun x ↦
    hAB (h ▸ Finset.mem_univ x))
  rw [cwCount_of_ne_univ hA, cwCount_of_ne_univ hB]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans hAB

/-- Monotonicity of `ccwCount` among proper subsets `A ⊆ B ⊂neq Finset.univ`. -/
theorem ccwCount_mono_of_ne_univ (π : DecoratedPerm n) {A B : Finset (Fin n)} (hAB : A ⊆ B)
    (hB : B ≠ Finset.univ) : π.ccwCount A ≤ π.ccwCount B := by
  rw [← cwCount_dual, ← cwCount_dual]
  exact π.dual.cwCount_mono_of_ne_univ hAB hB

end ArrowsAndCounts

section CyclicIntervalIdentities

variable {n : ℕ}

private lemma val_finCycle_symm_sub (i a x : Fin n) :
    ((finCycle a).symm x).val =
      if ((finCycle i).symm a).val ≤ ((finCycle i).symm x).val
      then ((finCycle i).symm x).val - ((finCycle i).symm a).val
      else ((finCycle i).symm x).val + n - ((finCycle i).symm a).val := by
  match n with
  | 0 => exact i.elim0
  | m + 1 =>
    have hshift : (finCycle a).symm x = (finCycle i).symm x - (finCycle i).symm a :=
      (sub_sub_sub_cancel_right x a i).symm
    rw [hshift, Fin.val_sub]
    have ha := ((finCycle i).symm a).isLt; have hx := ((finCycle i).symm x).isLt
    split_ifs with hax
    · rw [show m + 1 - ((finCycle i).symm a).val + ((finCycle i).symm x).val =
          (((finCycle i).symm x).val - ((finCycle i).symm a).val) + 1 * (m + 1) by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    · rw [show m + 1 - ((finCycle i).symm a).val + ((finCycle i).symm x).val =
          ((finCycle i).symm x).val + (m + 1) - ((finCycle i).symm a).val by omega,
        Nat.mod_eq_of_lt (by omega)]

private lemma cyclicLe_relative_of_cyclicLe {i a b x : Fin n} (hia : Fin.CyclicLe i a b) :
    Fin.CyclicLe a x b ↔ Fin.CyclicLe i a x ∧ Fin.CyclicLe i x b := by
  rw [Fin.cyclicLe_def, Fin.cyclicLe_def, Fin.cyclicLe_def]
  rw [Fin.cyclicLe_def] at hia
  simp only [Fin.le_def, val_finCycle_symm_sub i a x, val_finCycle_symm_sub i a b] at hia ⊢
  split_ifs <;> omega

private lemma mem_cyclicIcc_of_cyclicLt_of_cyclicLe {i a b x : Fin n} (hlt : Fin.CyclicLt i b a)
    (hx : Fin.CyclicLe i x b ∨ Fin.CyclicLe i a x) : x ∈ Fin.cyclicIcc a b := by
  rw [Fin.mem_cyclicIcc, Fin.cyclicLe_def, Fin.le_def, val_finCycle_symm_sub i a x,
    val_finCycle_symm_sub i a b]
  rw [Fin.cyclicLt_def, Fin.lt_def] at hlt
  have ha := ((finCycle i).symm a).isLt; have hx' := ((finCycle i).symm x).isLt
  rcases hx with hxb | hxb <;>
    (rw [Fin.cyclicLe_def, Fin.le_def] at hxb; split_ifs <;> omega)

/-- Characterization of CW-arrows contained in a proper closed cyclic interval `[i, j]_cyc`. -/
theorem cwArrow_subset_cyclicIcc_iff (π : DecoratedPerm n) {i j : Fin n}
    (hJ : Fin.cyclicIcc i j ≠ Finset.univ) (a : Fin n) :
    π.cwArrow a ⊆ Fin.cyclicIcc i j ↔
      ¬ π.IsColoop a ∧ Fin.CyclicLe i a (π.toPerm a) ∧ Fin.CyclicLe i (π.toPerm a) j := by
  constructor
  · intro hsub
    have hnc : ¬ π.IsColoop a := fun hc ↦ hJ (Finset.eq_univ_iff_forall.mpr fun x ↦
      hsub ((cwArrow_of_isColoop hc).symm ▸ Finset.mem_univ x))
    have ha_mem : a ∈ Fin.cyclicIcc i j := hsub (π.self_mem_cwArrow a)
    have hpa_mem : π.toPerm a ∈ Fin.cyclicIcc i j := hsub (π.apply_mem_cwArrow a)
    rw [Fin.mem_cyclicIcc] at ha_mem hpa_mem
    refine ⟨hnc, ?_, hpa_mem⟩
    by_contra hlt
    rw [Fin.not_cyclicLe] at hlt
    obtain ⟨z₀, hz₀⟩ := exists_notMem_of_ne_univ hJ
    have hlt_z₀ : Fin.CyclicLt i j z₀ := by simpa [Fin.mem_cyclicIcc] using hz₀
    have ha_lt_z₀ : Fin.CyclicLe i a z₀ := by
      rw [Fin.cyclicLe_def]; rw [Fin.cyclicLe_def] at ha_mem; rw [Fin.cyclicLt_def] at hlt_z₀
      exact le_of_lt (lt_of_le_of_lt ha_mem hlt_z₀)
    have hz₀_arrow : z₀ ∈ π.cwArrow a := by
      rw [cwArrow_of_not_isColoop hnc]
      exact mem_cyclicIcc_of_cyclicLt_of_cyclicLe hlt (Or.inr ha_lt_z₀)
    exact hz₀ (hsub hz₀_arrow)
  · rintro ⟨hnc, hia, hpj⟩ z hz
    rw [cwArrow_of_not_isColoop hnc, Fin.mem_cyclicIcc] at hz
    have hrel := (cyclicLe_relative_of_cyclicLe hia).mp hz
    rw [Fin.mem_cyclicIcc]
    exact hrel.2.trans hpj

/-- Complement characterization of CW-arrows in a proper closed cyclic interval `[i, j]_cyc`:
`(π.antiExceedance i ∩ [i, j]_cyc).card + π.cwCount [i, j]_cyc = |[i, j]_cyc|`. -/
theorem card_antiExceedance_inter_cyclicIcc_add_cwCount (π : DecoratedPerm n) {i j : Fin n}
    (hJ : Fin.cyclicIcc i j ≠ Finset.univ) :
    (π.antiExceedance i ∩ Fin.cyclicIcc i j).card + π.cwCount (Fin.cyclicIcc i j) =
      (Fin.cyclicIcc i j).card := by
  let J := Fin.cyclicIcc i j
  have hsdiff : (J \ π.antiExceedance i).card = π.cwCount J := by
    rw [cwCount_of_ne_univ hJ]
    refine Finset.card_bij (fun x _ ↦ π.toPerm.symm x) (fun x hx ↦ ?_)
      (fun _ _ _ _ h ↦ π.toPerm.symm.injective h) (fun a ha ↦ ?_)
    · simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_antiExceedance, not_or, Fin.not_cyclicLt] at hx ⊢
      rw [cwArrow_subset_cyclicIcc_iff π hJ, Equiv.apply_symm_apply]
      refine ⟨fun hc ↦ hx.2.2 ?_, hx.2.1, Fin.mem_cyclicIcc.mp hx.1⟩
      have hc' : π.IsColoop (π.toPerm.symm x) := hc
      have hx_eq : π.toPerm.symm x = x := by simpa using hc'.toPerm_eq.symm
      exact hx_eq ▸ isColoop_def.mp hc'
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        cwArrow_subset_cyclicIcc_iff π hJ] at ha
      refine ⟨π.toPerm a, ?_, π.toPerm.symm_apply_apply a⟩
      simp only [Finset.mem_sdiff, mem_antiExceedance, not_or,
        Fin.not_cyclicLt, Equiv.symm_apply_apply]
      refine ⟨Fin.mem_cyclicIcc.mpr ha.2.2, ha.2.1, fun hc ↦ ha.1 ?_⟩
      rw [← isColoop_def] at hc
      have hc' : π.IsColoop (π.toPerm a) := hc
      have ha_eq : π.toPerm a = a := by simpa using hc'.symm_eq.symm
      exact ha_eq ▸ hc'
  rw [← hsdiff, Finset.inter_comm]
  exact Finset.card_inter_add_card_sdiff J (π.antiExceedance i)

/-- **Oh–Xiang anti-exceedance cardinality formula on proper cyclic intervals**:
`(π.antiExceedance i ∩ [i, j]_cyc).card = |[i, j]_cyc| - π.cwCount [i, j]_cyc`. -/
theorem card_antiExceedance_inter_cyclicIcc (π : DecoratedPerm n) {i j : Fin n}
    (hJ : Fin.cyclicIcc i j ≠ Finset.univ) :
    (π.antiExceedance i ∩ Fin.cyclicIcc i j).card =
      (Fin.cyclicIcc i j).card - π.cwCount (Fin.cyclicIcc i j) := by
  have h := π.card_antiExceedance_inter_cyclicIcc_add_cwCount hJ; omega

/-- Characterization of CCW-arrows contained in the complement `Finset.univ \ [i, j]_cyc`. -/
theorem ccwArrow_subset_sdiff_cyclicIcc_iff (π : DecoratedPerm n) (i j b : Fin n) :
    π.ccwArrow b ⊆ Finset.univ \ Fin.cyclicIcc i j ↔
      ¬ π.IsLoop b ∧ Fin.CyclicLt i j (π.toPerm b) ∧ Fin.CyclicLe i (π.toPerm b) b := by
  have hnu : Finset.univ \ Fin.cyclicIcc i j ≠ Finset.univ := fun h ↦ by
    have := h ▸ Finset.mem_univ i; simp at this
  constructor
  · intro hsub
    have hnl : ¬ π.IsLoop b := fun hl ↦ hnu (Finset.eq_univ_iff_forall.mpr fun x ↦
      hsub ((ccwArrow_of_isLoop hl).symm ▸ Finset.mem_univ x))
    have hpb_mem : π.toPerm b ∈ Finset.univ \ Fin.cyclicIcc i j := hsub (π.apply_mem_ccwArrow b)
    have hb_mem : b ∈ Finset.univ \ Fin.cyclicIcc i j := hsub (π.self_mem_ccwArrow b)
    simp only [Finset.mem_sdiff, Finset.mem_univ, Fin.mem_cyclicIcc, Fin.not_cyclicLe,
      true_and] at hpb_mem hb_mem
    refine ⟨hnl, hpb_mem, ?_⟩
    by_contra hlt
    rw [Fin.not_cyclicLe] at hlt
    have hi_arrow : i ∈ π.ccwArrow b := by
      rw [ccwArrow_of_not_isLoop hnl]
      exact mem_cyclicIcc_of_cyclicLt_of_cyclicLe hlt (Or.inl (Fin.cyclicLe_self_left i b))
    have hi_sdiff := hsub hi_arrow
    simp at hi_sdiff
  · rintro ⟨hnl, hjpb, hpbb⟩ z hz
    rw [ccwArrow_of_not_isLoop hnl, Fin.mem_cyclicIcc] at hz
    have hrel := (cyclicLe_relative_of_cyclicLe hpbb).mp hz
    simp only [Finset.mem_sdiff, Finset.mem_univ, Fin.mem_cyclicIcc, Fin.not_cyclicLe, true_and]
    rw [Fin.cyclicLt_def]; rw [Fin.cyclicLt_def] at hjpb; rw [Fin.cyclicLe_def] at hrel
    exact lt_of_lt_of_le hjpb hrel.1

/-- **CCW complement identity on cyclic intervals**: for all `i, j : Fin n`,
`π.ccwCount (Finset.univ \ [i, j]_cyc) = (π.antiExceedance i ∩ (Finset.univ \ [i, j]_cyc)).card`.
-/
theorem ccwCount_sdiff_cyclicIcc (π : DecoratedPerm n) (i j : Fin n) :
    π.ccwCount (Finset.univ \ Fin.cyclicIcc i j) =
      (π.antiExceedance i ∩ (Finset.univ \ Fin.cyclicIcc i j)).card := by
  have hnu : Finset.univ \ Fin.cyclicIcc i j ≠ Finset.univ := fun h ↦ by
    have := h ▸ Finset.mem_univ i; simp at this
  rw [ccwCount_of_ne_univ hnu]
  refine Finset.card_bij (fun b _ ↦ π.toPerm b) (fun b hb ↦ ?_)
    (fun _ _ _ _ h ↦ π.toPerm.injective h) (fun a ha ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      ccwArrow_subset_sdiff_cyclicIcc_iff] at hb
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      mem_antiExceedance, Fin.mem_cyclicIcc, Fin.not_cyclicLe, Equiv.symm_apply_apply]
    refine ⟨?_, hb.2.1⟩
    rcases eq_or_ne (π.toPerm b) b with heq | hne
    · right
      have hnl : π.col b ≠ 1 := fun h ↦ hb.1 (isLoop_def.mpr h)
      have h0 : π.col b ≠ 0 := mt (π.col_eq_zero_iff b).mp (not_not.mpr heq)
      have hcol : π.col b = -1 := by rcases π.col_mem b with h | h | h <;> omega
      rw [heq]; exact hcol
    · left; rw [Fin.cyclicLt_iff_le_and_ne]; exact ⟨hb.2.2, hne⟩
  · simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      mem_antiExceedance, Fin.mem_cyclicIcc, Fin.not_cyclicLe] at ha
    refine ⟨π.toPerm.symm a, ?_, π.toPerm.apply_symm_apply a⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      ccwArrow_subset_sdiff_cyclicIcc_iff, Equiv.apply_symm_apply]
    refine ⟨fun hl ↦ ?_, ha.2, ?_⟩
    · have hl' : π.IsLoop (π.toPerm.symm a) := hl
      have ha_eq : π.toPerm.symm a = a := by simpa using hl'.toPerm_eq.symm
      have hloop : π.IsLoop a := ha_eq ▸ hl'
      rcases ha.1 with hlt | hcol
      · rw [hloop.symm_eq] at hlt; exact Fin.cyclicLt_irrefl i a hlt
      · rw [isLoop_def] at hloop; omega
    · rcases ha.1 with hlt | hcol
      · exact ((Fin.cyclicLt_iff_le_and_ne i a (π.toPerm.symm a)).mp hlt).1
      · rw [← isColoop_def] at hcol; rw [hcol.symm_eq]

/-- Addition form of the CCW complement identity on cyclic intervals:
`π.ccwCount (Finset.univ \ [i, j]_cyc) + (π.antiExceedance i ∩ [i, j]_cyc).card = π.rank`. -/
theorem ccwCount_sdiff_cyclicIcc_add (π : DecoratedPerm n) (i j : Fin n) :
    π.ccwCount (Finset.univ \ Fin.cyclicIcc i j) +
      (π.antiExceedance i ∩ Fin.cyclicIcc i j).card = π.rank := by
  rw [ccwCount_sdiff_cyclicIcc, add_comm]
  have hinter : π.antiExceedance i ∩ Fin.cyclicIcc i j ∪
      π.antiExceedance i ∩ (Finset.univ \ Fin.cyclicIcc i j) = π.antiExceedance i := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
      true_and]; tauto
  have hdisj : Disjoint (π.antiExceedance i ∩ Fin.cyclicIcc i j)
      (π.antiExceedance i ∩ (Finset.univ \ Fin.cyclicIcc i j)) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      simp only [Finset.mem_inter, Finset.mem_sdiff] at h1 h2; exact h2.2.2 h1.2
  rw [← Finset.card_union_of_disjoint hdisj, hinter, card_antiExceedance]

theorem ccwCount_univ_erase_of_isLoop (π : DecoratedPerm n) {a : Fin n} (hl : π.IsLoop a) :
    π.ccwCount (Finset.univ.erase a) = π.rank := by
  have h := π.ccwCount_sdiff_cyclicIcc_add a a
  have hnot : a ∉ π.antiExceedance a := by
    rw [mem_antiExceedance, hl.symm_eq, isLoop_def.mp hl]; simp
  rw [Fin.cyclicIcc_self, show Finset.univ \ ({a} : Finset (Fin n)) = Finset.univ.erase a by
    ext; simp, Finset.inter_singleton_of_notMem hnot, Finset.card_empty, add_zero] at h
  exact h

theorem ccwCount_univ_erase_of_not_isLoop (π : DecoratedPerm n) {a : Fin n} (hnl : ¬ π.IsLoop a) :
    π.ccwCount (Finset.univ.erase a) + 1 = π.rank := by
  have h := π.ccwCount_sdiff_cyclicIcc_add a a
  have ha : a ∈ π.antiExceedance a := by
    rw [mem_antiExceedance]
    rcases π.trichotomy a with hne | hl | hc
    · left; rw [Fin.cyclicLt_iff_le_and_ne]
      exact ⟨Fin.cyclicLe_self_left _ _, fun h ↦ hne (π.toPerm.eq_symm_apply.mp h)⟩
    · exact absurd hl hnl
    · exact Or.inr (isColoop_def.mp hc)
  rw [Fin.cyclicIcc_self, show Finset.univ \ ({a} : Finset (Fin n)) = Finset.univ.erase a by
    ext; simp, Finset.inter_singleton_of_mem ha, Finset.card_singleton] at h
  exact h

/-- Universal upper bound `π.ccwCount A ≤ π.rank` for every `A : Finset (Fin n)`. -/
theorem ccwCount_le (π : DecoratedPerm n) (A : Finset (Fin n)) : π.ccwCount A ≤ π.rank := by
  by_cases hA : A = Finset.univ
  · subst hA; rw [ccwCount_univ]
  · obtain ⟨a, ha⟩ := exists_notMem_of_ne_univ hA
    have hsub : A ⊆ Finset.univ.erase a := Finset.subset_erase.mpr ⟨Finset.subset_univ A, ha⟩
    have hne_er : (Finset.univ : Finset (Fin n)).erase a ≠ Finset.univ := fun h ↦ by
      have := h ▸ Finset.mem_univ a; exact Finset.notMem_erase a Finset.univ this
    have hle := π.ccwCount_mono_of_ne_univ hsub hne_er
    by_cases hl : π.IsLoop a
    · rwa [π.ccwCount_univ_erase_of_isLoop hl] at hle
    · have h1 := π.ccwCount_univ_erase_of_not_isLoop hl; omega

/-- Universal upper bound `π.cwCount A ≤ n - π.rank` for every `A : Finset (Fin n)`. -/
theorem cwCount_le (π : DecoratedPerm n) (A : Finset (Fin n)) : π.cwCount A ≤ n - π.rank := by
  rw [← ccwCount_dual]
  have hd := π.rank_dual
  have hle := π.dual.ccwCount_le A
  omega

end CyclicIntervalIdentities

section EraseStepAndSubmodularity

variable {n : ℕ}

theorem cwCount_erase_univ_of_isColoop (π : DecoratedPerm n) {a : Fin n} (hc : π.IsColoop a) :
    π.cwCount (Finset.univ.erase a) = n - π.rank := by
  rw [← ccwCount_dual, π.dual.ccwCount_univ_erase_of_isLoop ((isLoop_dual_iff π a).mpr hc)]
  have hd := π.rank_dual; omega

theorem cwCount_erase_univ_of_not_isColoop (π : DecoratedPerm n) {a : Fin n}
    (hnc : ¬ π.IsColoop a) : π.cwCount (Finset.univ.erase a) + 1 = n - π.rank := by
  rw [← ccwCount_dual]
  have h := π.dual.ccwCount_univ_erase_of_not_isLoop (mt (isLoop_dual_iff π a).mp hnc)
  have hd := π.rank_dual; omega

private lemma perm_iterate_symm_apply {α : Type*} (f : Equiv.Perm α) (k : ℕ) (y : α) :
    (f.symm)^[k] (f^[k] y) = y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply', f.symm_apply_apply,
      ih]

private lemma exists_mem_pred_notMem {A : Finset (Fin n)} (hAne : A.Nonempty)
    (hAnu : A ≠ Finset.univ) : ∃ x ∈ A, (finRotate n).symm x ∉ A := by
  by_contra h
  push Not at h
  obtain ⟨x₀, hx₀⟩ := hAne
  have _ : NeZero n := ⟨x₀.pos.ne'⟩
  have hiter : ∀ m : ℕ, ((finRotate n).symm)^[m] x₀ ∈ A := fun m ↦ by
    induction m with
    | zero => simpa
    | succ m ih => rw [Function.iterate_succ_apply']; exact h _ ih
  apply hAnu (Finset.eq_univ_iff_forall.mpr fun y ↦ ?_)
  let k := ((finCycle y).symm x₀).val
  have hk : ((finRotate n).symm)^[k] x₀ = y := by
    have hfor : (finRotate n)^[k] y = x₀ := by
      have hcy := congr_fun (finCycle_eq_finRotate_iterate (k := (finCycle y).symm x₀)) y
      simpa [k, finCycle_apply, add_comm] using hcy.symm
    rw [← hfor, perm_iterate_symm_apply]
  exact hk ▸ hiter k

private lemma pred_finRotate_eq_sub_one {m : ℕ} (x : Fin (m + 1)) :
    (finRotate (m + 1)).symm x = x - 1 := by
  apply (finRotate (m + 1)).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  have hx := x.isLt
  simp only [coe_finRotate, Fin.val_sub]
  rcases m with _ | m'
  · simp [Fin.eq_zero x]
  · have h1 : ((1 : Fin (m' + 2)) : ℕ) = 1 := rfl
    rw [h1]
    by_cases hx0 : x.val = 0
    · have hxm : x - 1 = Fin.last (m' + 1) := by
        apply Fin.ext; simp [Fin.val_sub, hx0]
      rw [ite_eq_left hxm, hx0]
    · have hxm : x - 1 ≠ Fin.last (m' + 1) := fun heq ↦ by
        have hv := congr_arg Fin.val heq
        rw [Fin.val_sub, h1, Fin.val_last,
          show m' + 2 - 1 + x.val = (x.val - 1) + 1 * (m' + 2) by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hv
        omega
      rw [ite_eq_right hxm]
      change x.val = (m' + 2 - 1 + x.val) % (m' + 2) + 1
      rw [show m' + 2 - 1 + x.val = (x.val - 1) + 1 * (m' + 2) by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      omega

private lemma pred_mem_cyclicIcc_of_ne {i b x : Fin n} (hx : x ∈ Fin.cyclicIcc i b) (hxi : x ≠ i) :
    (finRotate n).symm x ∈ Fin.cyclicIcc i b := by
  match n with
  | 0 => exact x.elim0
  | m + 1 =>
    rw [Fin.mem_cyclicIcc, Fin.cyclicLe_def] at hx ⊢
    rw [pred_finRotate_eq_sub_one]
    change (x - 1) - i ≤ b - i
    change x - i ≤ b - i at hx
    have hxi0 : (x - i).val ≠ 0 := fun h ↦ hxi (sub_eq_zero.mp (Fin.ext h))
    have hsub1 : (x - 1) - i = (x - i) - 1 := sub_right_comm x 1 i
    rw [hsub1, Fin.le_def, Fin.val_sub]
    rcases m with _ | m'
    · omega
    · have h1 : ((1 : Fin (m' + 2)) : ℕ) = 1 := rfl
      have hlt := (x - i).isLt
      rw [h1, show m' + 2 - 1 + (x - i).val = ((x - i).val - 1) + 1 * (m' + 2) by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have : (x - i).val ≤ (b - i).val := hx
      omega

/-- **Deletion-by-one step inequality for `cwCount`**: for every nonempty `A : Finset (Fin n)`,
there exists `x ∈ A` with `π.cwCount A ≤ π.cwCount (A.erase x) + 1`. -/
theorem exists_cwCount_erase_ge (π : DecoratedPerm n) {A : Finset (Fin n)} (hA : A.Nonempty) :
    ∃ x ∈ A, π.cwCount A ≤ π.cwCount (A.erase x) + 1 := by
  by_cases hAu : A = Finset.univ
  · obtain ⟨x, hx⟩ := hA
    refine ⟨x, hx, ?_⟩
    rw [hAu, cwCount_univ]
    by_cases hc : π.IsColoop x
    · rw [π.cwCount_erase_univ_of_isColoop hc]; omega
    · have h1 := π.cwCount_erase_univ_of_not_isColoop hc; omega
  · obtain ⟨x, hxA, hxpred⟩ := exists_mem_pred_notMem hA hAu
    refine ⟨x, hxA, ?_⟩
    have hAe_nu : A.erase x ≠ Finset.univ := fun h ↦ by
      have := h ▸ Finset.mem_univ x; exact Finset.notMem_erase x A this
    rw [cwCount_of_ne_univ hAu, cwCount_of_ne_univ hAe_nu]
    let S := Finset.univ.filter fun i : Fin n ↦ π.cwArrow i ⊆ A
    let T := Finset.univ.filter fun i : Fin n ↦ π.cwArrow i ⊆ A.erase x
    have hsub : S \ {x} ⊆ T := fun i hi ↦ by
      simp only [S, T, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hi ⊢
      refine Finset.subset_erase.mpr ⟨hi.1, fun hxi ↦ ?_⟩
      have hnc : ¬ π.IsColoop i := fun hc ↦
        hAu (Finset.eq_univ_iff_forall.mpr fun z ↦ hi.1 ((cwArrow_of_isColoop hc).symm ▸
          Finset.mem_univ z))
      rw [cwArrow_of_not_isColoop hnc] at hi hxi
      exact hxpred (hi.1 (pred_mem_cyclicIcc_of_ne hxi (Ne.symm hi.2)))
    have hc1 := Finset.card_le_card hsub
    have hc2 : S.card ≤ (S \ {x}).card + 1 := by
      by_cases hxS : x ∈ S
      · rw [← Finset.card_sdiff_add_card_inter S {x}, Finset.inter_singleton_of_mem hxS,
          Finset.card_singleton]
      · have hsd : S \ {x} = S := by ext y; simp only [Finset.mem_sdiff,
          Finset.mem_singleton, and_iff_left_iff_imp]; rintro hy rfl; exact hxS hy
        rw [hsd]; omega
    exact le_trans hc2 (Nat.add_le_add_right hc1 1)

/-- Non-loop ground set `E₀ = {i : Fin n | ¬ π.IsLoop i}` of a decorated permutation `π`. -/
def nonloopGround (π : DecoratedPerm n) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ ¬ π.IsLoop i

theorem nonloopGround_def (π : DecoratedPerm n) :
    π.nonloopGround = Finset.univ.filter (fun i : Fin n ↦ ¬ π.IsLoop i) := by
  exact Eq.refl _

@[simp, grind =] theorem mem_nonloopGround_iff {π : DecoratedPerm n} {i : Fin n} :
    i ∈ π.nonloopGround ↔ ¬ π.IsLoop i := by
  simp [nonloopGround]

/-- The CCW intersecting-submodular function `X ↦ π.rank - π.ccwCount (Finset.univ \ X)`
(Mcalmon–Oh; Oh). -/
def ccwSubmod (π : DecoratedPerm n) (X : Finset (Fin n)) : ℤ :=
  (π.rank : ℤ) - (π.ccwCount (Finset.univ \ X) : ℤ)

theorem ccwSubmod_def (π : DecoratedPerm n) (X : Finset (Fin n)) :
    π.ccwSubmod X = (π.rank : ℤ) - (π.ccwCount (Finset.univ \ X) : ℤ) := by
  exact Eq.refl _

@[simp] theorem ccwSubmod_empty (π : DecoratedPerm n) : π.ccwSubmod ∅ = 0 := by
  simp [ccwSubmod]

@[simp] theorem ccwSubmod_singleton {π : DecoratedPerm n} {e : Fin n}
    (he : e ∈ π.nonloopGround) : π.ccwSubmod {e} = 1 := by
  rw [mem_nonloopGround_iff] at he
  rw [ccwSubmod_def, show Finset.univ \ ({e} : Finset (Fin n)) = Finset.univ.erase e by
    ext; simp]
  have h := π.ccwCount_univ_erase_of_not_isLoop he
  omega

theorem ccwSubmod_mono (π : DecoratedPerm n) {X Y : Finset (Fin n)} (hXY : X ⊆ Y)
    (hX : X.Nonempty) : π.ccwSubmod X ≤ π.ccwSubmod Y := by
  rw [ccwSubmod_def, ccwSubmod_def]
  have hne : Finset.univ \ X ≠ Finset.univ := fun h ↦ by
    obtain ⟨x, hx⟩ := hX
    have := h ▸ Finset.mem_univ x; simp [hx] at this
  have hle := π.ccwCount_mono_of_ne_univ (Finset.sdiff_subset_sdiff Finset.Subset.rfl hXY) hne
  omega

theorem ccwSubmod_nonneg (π : DecoratedPerm n) {X : Finset (Fin n)}
    (hXE : X ⊆ π.nonloopGround) (hX : X.Nonempty) : 0 ≤ π.ccwSubmod X := by
  obtain ⟨e, he⟩ := hX
  have h1 := π.ccwSubmod_singleton (hXE he)
  have hm := π.ccwSubmod_mono (Finset.singleton_subset_iff.mpr he) (Finset.singleton_nonempty e)
  omega

/-- Intersecting submodularity of `π.ccwSubmod` on `π.nonloopGround`. -/
theorem isIntersectingSubmodularOn_ccwSubmod (π : DecoratedPerm n) :
    IsIntersectingSubmodularOn π.ccwSubmod π.nonloopGround := by
  intro X _ Y _ hXY
  have hne_sdiff : ∀ Z : Finset (Fin n), Z.Nonempty → Finset.univ \ Z ≠ Finset.univ :=
    fun Z ⟨z, hz⟩ h ↦ by have := h ▸ Finset.mem_univ z; simp [hz] at this
  have hX : X.Nonempty := hXY.mono Finset.inter_subset_left
  have hY : Y.Nonempty := hXY.mono Finset.inter_subset_right
  have hXuY : (X ∪ Y).Nonempty := hX.mono Finset.subset_union_left
  rw [ccwSubmod_def, ccwSubmod_def, ccwSubmod_def, ccwSubmod_def]
  rw [ccwCount_of_ne_univ (hne_sdiff _ hXY), ccwCount_of_ne_univ (hne_sdiff _ hXuY),
    ccwCount_of_ne_univ (hne_sdiff _ hX), ccwCount_of_ne_univ (hne_sdiff _ hY)]
  have hsub_disj : ∀ (i : Fin n) (Z : Finset (Fin n)),
      π.ccwArrow i ⊆ Finset.univ \ Z ↔ Disjoint (π.ccwArrow i) Z := fun i Z ↦ by
    rw [Finset.subset_sdiff]; exact and_iff_right (Finset.subset_univ _)
  let f : Fin n → Finset (Fin n) → ℕ := fun i Z ↦ if Disjoint (π.ccwArrow i) Z then 1 else 0
  have hsum : ∀ Z : Finset (Fin n),
      (Finset.univ.filter fun i : Fin n ↦ π.ccwArrow i ⊆ Finset.univ \ Z).card =
        ∑ i : Fin n, f i Z := fun Z ↦ by
    simp only [f, hsub_disj, Finset.sum_boole, Nat.cast_id]
  rw [hsum (X ∩ Y), hsum (X ∪ Y), hsum X, hsum Y]
  have hpt : ∀ i : Fin n, f i X + f i Y ≤ f i (X ∩ Y) + f i (X ∪ Y) := fun i ↦ by
    dsimp only [f]
    by_cases hdiX : Disjoint (π.ccwArrow i) X <;> by_cases hdiY : Disjoint (π.ccwArrow i) Y
    · have hu : Disjoint (π.ccwArrow i) (X ∪ Y) := Finset.disjoint_union_right.mpr ⟨hdiX, hdiY⟩
      have hi : Disjoint (π.ccwArrow i) (X ∩ Y) := hdiX.mono_right Finset.inter_subset_left
      simp [hdiX, hdiY, hu, hi]
    · have hi : Disjoint (π.ccwArrow i) (X ∩ Y) := hdiX.mono_right Finset.inter_subset_left
      simp [hdiX, hdiY, hi]
    · have hi : Disjoint (π.ccwArrow i) (X ∩ Y) := hdiY.mono_right Finset.inter_subset_right
      simp [hdiX, hdiY, hi]
    · simp [hdiX, hdiY]
  have htot : ∑ i : Fin n, (f i X + f i Y) ≤ ∑ i : Fin n, (f i (X ∩ Y) + f i (X ∪ Y)) :=
    Finset.sum_le_sum fun i _ ↦ hpt i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at htot
  omega

/-- Non-submodularity sharpness witness: on `Fin 4`, for the rank-`3` uniform permutation
`DecoratedPerm.unif 3 4`, `π.ccwSubmod` is intersecting submodular on `Finset.univ` yet not
submodular on the disjoint singletons `{0}` and `{2}`. -/
theorem exists_fin4_ccwSubmod_not_submodular :
    ∃ π : DecoratedPerm 4,
      π.nonloopGround = Finset.univ ∧
      IsIntersectingSubmodularOn π.ccwSubmod π.nonloopGround ∧
      ¬ IsSubmodularOn π.ccwSubmod π.nonloopGround := by
  let π : DecoratedPerm 4 :=
    { toPerm := finCycle (3 : Fin 4)
      col := fun _ ↦ 0
      col_mem := fun _ ↦ Or.inr (Or.inl rfl)
      col_eq_zero_iff := fun i ↦ by
        simp only [ne_eq, true_iff, finCycle_apply]
        intro h; have hv := congr_arg Fin.val h; revert hv; omega }
  have hnl : ∀ i : Fin 4, ¬ π.IsLoop i := fun i h ↦ by
    rw [isLoop_def] at h; simp [π] at h
  refine ⟨π, by ext i; simp [mem_nonloopGround_iff, hnl i],
    π.isIntersectingSubmodularOn_ccwSubmod, fun hsub ↦ ?_⟩
  have h := hsub (X := ({0} : Finset (Fin 4))) (by simp [mem_nonloopGround_iff, hnl])
    (Y := ({2} : Finset (Fin 4))) (by simp [mem_nonloopGround_iff, hnl])
  have hdisj : ({0} : Finset (Fin 4)) ∩ {2} = ∅ := by decide
  have hrk : π.rank = 3 := by
    rw [rank_def]
    have hflt : (Finset.univ.filter fun i : Fin 4 ↦ π.toPerm i < i ∨ π.col i = -1) =
        {1, 2, 3} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, π, finCycle_apply,
        Finset.mem_insert, Finset.mem_singleton]
      fin_cases i <;> decide
    rw [hflt]; decide
  have h01 : π.ccwSubmod ({0} : Finset (Fin 4)) = 1 :=
    π.ccwSubmod_singleton (mem_nonloopGround_iff.mpr (hnl 0))
  have h21 : π.ccwSubmod ({2} : Finset (Fin 4)) = 1 :=
    π.ccwSubmod_singleton (mem_nonloopGround_iff.mpr (hnl 2))
  have h02_nu : Finset.univ \ ({0} ∪ {2} : Finset (Fin 4)) ≠ Finset.univ := by decide
  have h02_empty : (Finset.univ.filter fun i : Fin 4 ↦
      π.ccwArrow i ⊆ Finset.univ \ ({0} ∪ {2} : Finset (Fin 4))) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      Finset.subset_iff, not_forall, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton,
      not_not, mem_ccwArrow_iff, Fin.cyclicLe_def]
    have hp : ∀ j : Fin 4, π.toPerm j = j + 3 := fun j ↦ by simp [π, finCycle_apply]
    fin_cases i
    · exact ⟨0, Or.inr le_rfl, Or.inl rfl⟩
    · refine ⟨0, Or.inr ?_, Or.inl rfl⟩; dsimp; rw [hp 1]; decide
    · exact ⟨2, Or.inr le_rfl, Or.inr rfl⟩
    · refine ⟨2, Or.inr ?_, Or.inr rfl⟩; dsimp; rw [hp 3]; decide
  have h02_ccw : π.ccwCount (Finset.univ \ ({0} ∪ {2} : Finset (Fin 4))) = 0 := by
    rw [ccwCount_of_ne_univ h02_nu, h02_empty, Finset.card_empty]
  rw [hdisj, ccwSubmod_empty, h01, h21, ccwSubmod_def, h02_ccw, hrk] at h
  omega

end EraseStepAndSubmodularity

end DecoratedPerm

end PaperLib.Matroid

end

