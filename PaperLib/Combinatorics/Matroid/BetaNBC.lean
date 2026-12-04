module

public import PaperLib.Combinatorics.Matroid.TuttePolynomial

/-!
# NBC Basis Flags and Ziegler's $\beta$-NBC Theorem

Establishes Björner's prefix-flat minimum characterization of no-broken-circuit (NBC) bases
and proves Ziegler's theorem identifying Crapo's beta invariant `Matroid.crapoBeta` of a finite
linearly ordered matroid on at least two elements with the number of $\beta$-NBC bases.

## Main declarations
- `Matroid.IsNBC.isLeast_closure_sep`, `Matroid.isNBC_iff_forall_isLeast_closure_of_indep`,
  `Matroid.isNBC_isBase_iff_forall_isLeast_closure`,
  `Matroid.isNBC_isBasis_iff_forall_isLeast_closure`,
  `Matroid.isNBC_range_iff_forall_isLeast_closure`,
  `Matroid.strictMono_closure_image_Iic_of_strictAnti_isBase`: prefix-flat minimum
  characterizations of NBC independent sets and bases.
- `Matroid.IsBetaNBCBasis`, `Matroid.isBetaNBCBasis_def`, `Matroid.isBetaNBCBasis_iff`,
  `Matroid.IsBetaNBCBasis.mem_ground_left`, `Matroid.IsBetaNBCBasis.mem_ground_right`:
  $\beta$-NBC bases and their boundary element inclusions.
- `Matroid.isBetaNBCBasis_deleteElem_iff_of_isGreatest`,
  `Matroid.isBetaNBCBasis_insert_iff_contractElem_of_isGreatest`: deletion and contraction
  equivalences at the maximum ground element.
- `Matroid.ncard_isBetaNBCBasis_eq_crapoBeta`, `Matroid.connected_of_exists_isBetaNBCBasis`:
  Ziegler's $\beta$-NBC theorem and connectedness corollary.
- `Matroid.unifOn_fin3_two_isBetaNBCBasis_witness`: concrete non-vacuity witness on
  `unifOn (Set.univ : Set (Fin 3)) 2`.
-/

@[expose] public section

open Set

namespace Matroid

/-! ### 1. Prefix-Flat Minimum Characterization of NBC Bases -/

section NBCBasisFlag

variable {α : Type*} [LinearOrder α] {M : Matroid α} {B I X : Set α} {b : α}

/-- If `I` is NBC in `M` and `b ∈ I`, then `b` is the least element of the flat
`M.closure {x ∈ I | b ≤ x}`. -/
theorem IsNBC.isLeast_closure_sep (hI : M.IsNBC I) (hb : b ∈ I) :
    IsLeast (M.closure {x ∈ I | b ≤ x}) b := by
  refine ⟨M.mem_closure_of_mem ⟨hb, le_rfl⟩ (fun _ hx ↦ hI.subset_ground hx.1), fun y hy ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hynot : y ∉ {x ∈ I | b ≤ x} := fun h ↦ hlt.not_ge h.2
  obtain ⟨C, hCss, hC, hyC⟩ := exists_isCircuit_of_mem_closure hy hynot
  have hy_least : IsLeast C y := ⟨hyC, fun z hzC ↦ by
    rcases hCss hzC with rfl | hz
    · exact le_rfl
    · exact (hlt.trans_le hz.2).le⟩
  exact hI.2 ⟨C, y, hC, hy_least, rfl⟩ fun z ⟨hzC, hzy⟩ ↦
    ((hCss hzC).resolve_left hzy).1

/-- In a finitary loopless linearly ordered matroid `M`, an independent set `I` is NBC if and only
if every `b ∈ I` is the minimum of `M.closure {x ∈ I | b ≤ x}`. -/
theorem isNBC_iff_forall_isLeast_closure_of_indep [Finitary M] [M.Loopless] (hI : M.Indep I) :
    M.IsNBC I ↔ ∀ b ∈ I, IsLeast (M.closure {x ∈ I | b ≤ x}) b := by
  refine ⟨fun h b hb ↦ h.isLeast_closure_sep hb, fun h ↦ ⟨hI.subset_ground, ?_⟩⟩
  rintro _ ⟨C, m, hC, hm, rfl⟩ hsub
  have hne : (C \ {m}).Nonempty := by
    rw [sdiff_nonempty]
    intro hCsub
    have hCeq : C = {m} := Subset.antisymm hCsub (singleton_subset_iff.mpr hm.1)
    have hnl : M.IsNonloop m := isNonloop_of_not_isLoop (hC.subset_ground hm.1)
      (loopless_iff_forall_not_isLoop.mp ‹M.Loopless› m (hC.subset_ground hm.1))
    exact (hCeq ▸ hC).not_indep (IsNonloop.indep hnl)
  have hfin : (C \ {m}).Finite := hC.finite.sdiff
  let b : α := hfin.toFinset.min' (hfin.toFinset_nonempty.mpr hne)
  have hb_least : IsLeast (C \ {m}) b := by
    simpa [hfin.coe_toFinset] using
      Finset.isLeast_min' hfin.toFinset (hfin.toFinset_nonempty.mpr hne)
  have hbI : b ∈ I := hsub hb_least.1
  have hmb : m < b := lt_of_le_of_ne (hm.2 hb_least.1.1) (Ne.symm hb_least.1.2)
  have hCm_sub : C \ {m} ⊆ {x ∈ I | b ≤ x} := fun z hz ↦ ⟨hsub hz, hb_least.2 hz⟩
  have hm_cl : m ∈ M.closure {x ∈ I | b ≤ x} :=
    M.closure_subset_closure hCm_sub (hC.mem_closure_sdiff_singleton_of_mem hm.1)
  exact hmb.not_ge ((h b hbI).2 hm_cl)

/-- **NBC Base Flag Theorem**: for a finite loopless linearly ordered matroid `M` and a base `B`,
`B` is NBC if and only if every `b ∈ B` is the minimum of `M.closure {x ∈ B | b ≤ x}`. -/
theorem isNBC_isBase_iff_forall_isLeast_closure [M.Finite] [M.Loopless] (hB : M.IsBase B) :
    M.IsNBC B ↔ ∀ b ∈ B, IsLeast (M.closure {x ∈ B | b ≤ x}) b :=
  isNBC_iff_forall_isLeast_closure_of_indep hB.indep

/-- **NBC Basis Flag Theorem**: for a finite loopless linearly ordered matroid `M` and a basis `B`
of `X`, `B` is NBC if and only if every `b ∈ B` is the minimum of `M.closure {x ∈ B | b ≤ x}`. -/
theorem isNBC_isBasis_iff_forall_isLeast_closure [M.Finite] [M.Loopless] (hB : M.IsBasis B X) :
    M.IsNBC B ↔ ∀ b ∈ B, IsLeast (M.closure {x ∈ B | b ≤ x}) b :=
  isNBC_iff_forall_isLeast_closure_of_indep hB.indep

/-- Indexed flag characterization for a base `Set.range b` enumerated in strictly decreasing
order `b 0 > b 1 > ⋯ > b (k - 1)`: `Set.range b` is NBC iff `b i = min M.closure (b '' Set.Iic i)`
for every `i : Fin k`. -/
theorem isNBC_range_iff_forall_isLeast_closure [M.Finite] [M.Loopless] {k : ℕ} {b : Fin k → α}
    (hb : StrictAnti b) (hB : M.IsBase (Set.range b)) :
    M.IsNBC (Set.range b) ↔ ∀ i : Fin k, IsLeast (M.closure (b '' Set.Iic i)) (b i) := by
  have hsep : ∀ i : Fin k, {x ∈ Set.range b | b i ≤ x} = b '' Set.Iic i := fun i ↦ by
    ext x
    simp only [mem_range, mem_image, mem_Iic]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨j, rfl⟩, hle⟩
      exact ⟨j, hb.le_iff_ge.mp hle, rfl⟩
    · rintro ⟨j, hji, rfl⟩
      exact ⟨⟨j, rfl⟩, hb.le_iff_ge.mpr hji⟩
  rw [isNBC_isBase_iff_forall_isLeast_closure hB]
  refine ⟨fun h i ↦ hsep i ▸ h (b i) (mem_range_self i), ?_⟩
  rintro h _ ⟨i, rfl⟩
  rw [hsep i]
  exact h i

/-- For any strictly decreasing enumeration `b : Fin k → α` of a base `Set.range b`, the prefix
closures `i ↦ M.closure (b '' Set.Iic i)` form a strictly ascending chain of flats of `M`. -/
theorem strictMono_closure_image_Iic_of_strictAnti_isBase {k : ℕ} {b : Fin k → α}
    (hb : StrictAnti b) (hB : M.IsBase (Set.range b)) :
    StrictMono fun i : Fin k ↦ M.closure (b '' Set.Iic i) := by
  intro i j hij
  refine (M.closure_subset_closure (image_mono (Iic_subset_Iic.mpr hij.le))).ssubset_of_ne ?_
  intro heq
  have hbj_in : b j ∈ M.closure (b '' Set.Iic j) :=
    M.mem_closure_of_mem (mem_image_of_mem b (mem_Iic.mpr le_rfl))
      ((image_subset_range b _).trans hB.subset_ground)
  rw [← heq] at hbj_in
  have hsub_diff : b '' Set.Iic i ⊆ Set.range b \ {b j} := by
    rintro _ ⟨l, hli, rfl⟩
    exact ⟨mem_range_self l, fun h ↦ (hli.trans_lt hij).ne (hb.injective h)⟩
  exact (IsBase.indep hB).notMem_closure_sdiff_of_mem (mem_range_self j)
    (M.closure_subset_closure hsub_diff hbj_in)

end NBCBasisFlag

/-! ### 2. $\beta$-NBC Bases and Ziegler's Theorem -/

section BetaNBC

variable {α : Type*} [LinearOrder α] {M : Matroid α} {B J : Set α} {e₀ e₁ m : α}

/-- A subset `B` is a $\beta$-NBC basis of a linearly ordered matroid `M` relative to `(e₀, e₁)`
if `B` is an NBC base of `M`, `M.E \ B` is a base of `M✶`, and
`insert e₀ ((M.E \ B) \ {e₁})` is NBC in `M✶`. -/
def IsBetaNBCBasis (M : Matroid α) (e₀ e₁ : α) (B : Set α) : Prop :=
  M.IsBase B ∧ M.IsNBC B ∧ M✶.IsBase (M.E \ B) ∧ M✶.IsNBC (insert e₀ ((M.E \ B) \ {e₁}))

/-- Unfolded definition of `Matroid.IsBetaNBCBasis`. -/
lemma isBetaNBCBasis_def (M : Matroid α) (e₀ e₁ : α) (B : Set α) :
    M.IsBetaNBCBasis e₀ e₁ B ↔
      M.IsBase B ∧ M.IsNBC B ∧ M✶.IsBase (M.E \ B) ∧ M✶.IsNBC (insert e₀ ((M.E \ B) \ {e₁})) :=
  Iff.rfl

/-- Simplified characterization of `Matroid.IsBetaNBCBasis` (since `M✶.IsBase (M.E \ B)` follows
automatically from `M.IsBase B`). -/
@[simp, grind =] lemma isBetaNBCBasis_iff :
    M.IsBetaNBCBasis e₀ e₁ B ↔
      M.IsBase B ∧ M.IsNBC B ∧ M✶.IsNBC (insert e₀ ((M.E \ B) \ {e₁})) :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.2⟩,
    fun ⟨hB, hNBC, hDual⟩ ↦ ⟨hB, hNBC, hB.compl_isBase_dual, hDual⟩⟩

/-- A $\beta$-NBC basis of `M` is a base of `M`. -/
lemma IsBetaNBCBasis.isBase (hB : M.IsBetaNBCBasis e₀ e₁ B) : M.IsBase B := hB.1

/-- A $\beta$-NBC basis of `M` is NBC in `M`. -/
lemma IsBetaNBCBasis.isNBC (hB : M.IsBetaNBCBasis e₀ e₁ B) : M.IsNBC B := hB.2.1

/-- The ground-set complement of a $\beta$-NBC basis of `M` is a base of `M✶`. -/
lemma IsBetaNBCBasis.dual_isBase_compl (hB : M.IsBetaNBCBasis e₀ e₁ B) :
    M✶.IsBase (M.E \ B) := hB.2.2.1

/-- For any $\beta$-NBC basis `B`, `insert e₀ ((M.E \ B) \ {e₁})` is NBC in `M✶`. -/
lemma IsBetaNBCBasis.dual_isNBC (hB : M.IsBetaNBCBasis e₀ e₁ B) :
    M✶.IsNBC (insert e₀ ((M.E \ B) \ {e₁})) := hB.2.2.2

/-- Every $\beta$-NBC basis of `M` is contained in `M.E`. -/
lemma IsBetaNBCBasis.subset_ground (hB : M.IsBetaNBCBasis e₀ e₁ B) : B ⊆ M.E :=
  hB.1.subset_ground

/-- When `e₀` is the least element of `M.E`, every $\beta$-NBC basis contains `e₀`. -/
theorem IsBetaNBCBasis.mem_ground_left (hB : M.IsBetaNBCBasis e₀ e₁ B) (he₀ : IsLeast M.E e₀) :
    e₀ ∈ B := by
  by_contra he₀B
  have he₀_cl : e₀ ∈ M.closure B := by
    rw [hB.isBase.closure_eq]
    exact he₀.1
  obtain ⟨C, hCss, hC, he₀C⟩ := exists_isCircuit_of_mem_closure he₀_cl he₀B
  have hleast : IsLeast C e₀ := ⟨he₀C, fun x hxC ↦ he₀.2 (hC.subset_ground hxC)⟩
  exact hB.isNBC.2 ⟨C, e₀, hC, hleast, rfl⟩ fun x ⟨hxC, hxe₀⟩ ↦
    (hCss hxC).resolve_left hxe₀

/-- When `e₀ = min M.E` and `e₁ = min (M.E \ {e₀})`, every $\beta$-NBC basis avoids `e₁`, so
`e₁ ∈ M.E \ B`. -/
theorem IsBetaNBCBasis.mem_ground_right (hB : M.IsBetaNBCBasis e₀ e₁ B) (he₀ : IsLeast M.E e₀)
    (he₁ : IsLeast (M.E \ {e₀}) e₁) : e₁ ∈ M.E \ B := by
  refine ⟨he₁.1.1, fun he₁B ↦ ?_⟩
  have he₀B : e₀ ∈ B := hB.mem_ground_left he₀
  have he₁_ncompl : e₁ ∉ M.E \ B := fun h ↦ h.2 he₁B
  have he₁_cl : e₁ ∈ M✶.closure (M.E \ B) := by
    rw [hB.dual_isBase_compl.closure_eq, dual_ground]
    exact he₁.1.1
  obtain ⟨D, hDss, hD, he₁D⟩ := exists_isCircuit_of_mem_closure he₁_cl he₁_ncompl
  have hDsub : D ⊆ M.E \ {e₀} := by
    intro x hxD
    refine ⟨hD.subset_ground hxD, fun hxe₀ ↦ ?_⟩
    rcases hDss hxD with rfl | hx_compl
    · exact he₁.1.2 hxe₀
    · exact hx_compl.2 (hxe₀ ▸ he₀B)
  have hleast : IsLeast D e₁ := ⟨he₁D, fun x hxD ↦ he₁.2 (hDsub hxD)⟩
  exact hB.dual_isNBC.2 ⟨D, e₁, hD, hleast, rfl⟩ fun x ⟨hxD, hxe₁⟩ ↦
    mem_insert_of_mem e₀ ⟨(hDss hxD).resolve_left hxe₁, hxe₁⟩

omit [LinearOrder α] in
private lemma deleteElem_isBase_iff_of_not_isColoop (hc : ¬ M.IsColoop m)
    (hB : B ⊆ M.E \ {m}) : (M ＼ {m}).IsBase B ↔ M.IsBase B := by
  rw [delete_isBase_iff]
  refine ⟨fun h ↦ ?_,
    fun h ↦ Indep.isBasis_of_subset_of_subset_closure h.indep hB
      (sdiff_subset.trans h.closure_eq.symm.subset)⟩
  refine Indep.isBase_of_ground_subset_closure h.indep ?_
  rw [isColoop_iff_sdiff_closure, not_ne_iff] at hc
  rw [← hc]
  exact M.closure_subset_closure_of_subset_closure h.subset_closure

omit [LinearOrder α] in
private lemma contractElem_isBase_iff_of_not_isLoop (hm : m ∈ M.E) (hl : ¬ M.IsLoop m)
    (hJ : J ⊆ M.E \ {m}) : (M ／ {m}).IsBase J ↔ M.IsBase (insert m J) := by
  have hnl : M.IsNonloop m := isNonloop_of_not_isLoop hm hl
  rw [hnl.indep.contract_isBase_iff, union_singleton,
    and_iff_left (disjoint_singleton_right.mpr fun h ↦ (hJ h).2 rfl)]

/-- Greatest-element deletion equivalence for $\beta$-NBC bases. -/
theorem isBetaNBCBasis_deleteElem_iff_of_isGreatest (M : Matroid α) [M.Finite]
    [M.Loopless] [M✶.Loopless]
    (hm : IsGreatest M.E m) (hm₀ : m ≠ e₀) (hm₁ : m ≠ e₁) (hB : B ⊆ M.E \ {m}) :
    M.IsBetaNBCBasis e₀ e₁ B ↔ (M ＼ {m}).IsBetaNBCBasis e₀ e₁ B := by
  have hc : ¬ M.IsColoop m := by
    rw [← dual_isLoop_iff_isColoop]
    exact loopless_iff_forall_not_isLoop.mp ‹M✶.Loopless› m hm.1
  rw [isBetaNBCBasis_iff, isBetaNBCBasis_iff]
  refine and_congr (deleteElem_isBase_iff_of_not_isColoop hc hB).symm
    (and_congr (isNBC_deleteElem_iff_of_isGreatest hm hB) ?_)
  by_cases he₀ : e₀ ∈ M.E
  · have hJsub : insert e₀ (((M ＼ {m}).E \ B) \ {e₁}) ⊆ M✶.E \ {m} := by
      rintro x (rfl | ⟨⟨⟨hxE, hxm⟩, _⟩, _⟩)
      · exact ⟨he₀, hm₀.symm⟩
      · exact ⟨hxE, hxm⟩
    have hins : insert m (insert e₀ (((M ＼ {m}).E \ B) \ {e₁})) =
        insert e₀ ((M.E \ B) \ {e₁}) := by
      ext x
      simp only [mem_insert_iff, mem_sdiff, delete_ground]
      refine ⟨?_, ?_⟩
      · rintro (rfl | rfl | ⟨⟨⟨hxE, _⟩, hxB⟩, hxe₁⟩)
        · exact Or.inr ⟨⟨hm.1, fun hmB ↦ (hB hmB).2 rfl⟩, hm₁⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨hxE, hxB⟩, hxe₁⟩
      · rintro (rfl | ⟨⟨hxE, hxB⟩, hxe₁⟩)
        · exact Or.inr (Or.inl rfl)
        · rcases eq_or_ne x m with rfl | hxm
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨⟨⟨hxE, hxm⟩, hxB⟩, hxe₁⟩)
    rw [dual_delete, ← hins,
      isNBC_insert_iff_contractElem_isNBC_of_isGreatest (M := M✶) hm hJsub]
  · refine iff_of_false (fun h ↦ he₀ (h.subset_ground (mem_insert e₀ _))) (fun h ↦ ?_)
    have hmem := h.subset_ground (mem_insert e₀ _)
    rw [dual_ground, delete_ground] at hmem
    exact he₀ hmem.1

/-- Greatest-element contraction equivalence for $\beta$-NBC bases. -/
theorem isBetaNBCBasis_insert_iff_contractElem_of_isGreatest (M : Matroid α) [M.Finite]
    [M.Loopless] [M✶.Loopless]
    (hm : IsGreatest M.E m) (hm₀ : m ≠ e₀) (hJ : J ⊆ M.E \ {m}) :
    M.IsBetaNBCBasis e₀ e₁ (insert m J) ↔ (M ／ {m}).IsBetaNBCBasis e₀ e₁ J := by
  have hl : ¬ M.IsLoop m := loopless_iff_forall_not_isLoop.mp ‹M.Loopless› m hm.1
  rw [isBetaNBCBasis_iff, isBetaNBCBasis_iff]
  refine and_congr (contractElem_isBase_iff_of_not_isLoop hm.1 hl hJ).symm
    (and_congr (isNBC_insert_iff_contractElem_isNBC_of_isGreatest hm hJ) ?_)
  have hcompl : M.E \ insert m J = (M ／ {m}).E \ J := by
    ext x
    simp [and_left_comm, and_assoc]
  rw [hcompl, dual_contract]
  by_cases he₀ : e₀ ∈ M.E
  · have hSsub : insert e₀ (((M ／ {m}).E \ J) \ {e₁}) ⊆ M✶.E \ {m} := by
      rintro x (rfl | ⟨⟨⟨hxE, hxm⟩, _⟩, _⟩)
      · exact ⟨he₀, hm₀.symm⟩
      · exact ⟨hxE, hxm⟩
    exact isNBC_deleteElem_iff_of_isGreatest (M := M✶) hm hSsub
  · refine iff_of_false (fun h ↦ he₀ (h.subset_ground (mem_insert e₀ _))) (fun h ↦ ?_)
    have hmem := h.subset_ground (mem_insert e₀ _)
    rw [delete_ground, dual_ground] at hmem
    exact he₀ hmem.1

private lemma isNBC_singleton_of_loopless_of_isLeast [M.Loopless] {x : α} (hx : IsLeast M.E x) :
    M.IsNBC {x} := by
  refine ⟨singleton_subset_iff.mpr hx.1, ?_⟩
  rintro _ ⟨C, c, hC, hc, rfl⟩ hsub
  have hne : (C \ {c}).Nonempty := by
    rw [sdiff_nonempty]
    intro hCsub
    have hCeq : C = {c} := Subset.antisymm hCsub (singleton_subset_iff.mpr hc.1)
    have hnl : M.IsNonloop c := isNonloop_of_not_isLoop (hC.subset_ground hc.1)
      (loopless_iff_forall_not_isLoop.mp ‹M.Loopless› c (hC.subset_ground hc.1))
    exact (hCeq ▸ hC).not_indep (IsNonloop.indep hnl)
  obtain ⟨w, hwC, hwc⟩ := hne
  have hwx : w = x := mem_singleton_iff.mp (hsub ⟨hwC, hwc⟩)
  have hcx : c = x := le_antisymm (hwx ▸ hc.2 hwC) (hx.2 (hC.subset_ground hc.1))
  exact hwc (hwx.trans hcx.symm)

omit [LinearOrder α] in
private lemma rank_eq_one_of_two_ground_of_loopless [M.Finite] [M.Loopless] [M✶.Loopless]
    (hcard : M.E.ncard = 2) : M.rank = 1 := by
  obtain ⟨e, he⟩ := nonempty_of_ncard_ne_zero (s := M.E) (by omega)
  have hr1 : 1 ≤ M.rank := by
    have hind : M.Indep {e} := indep_singleton.mpr (M.isNonloop_of_loopless he)
    have hle := M.rk_le_rank {e}
    rw [hind.rk_eq_ncard, ncard_singleton] at hle
    exact hle
  refine le_antisymm ?_ hr1
  by_contra h2
  push Not at h2
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hBE : B = M.E := eq_of_subset_of_ncard_le hB.subset_ground
    (by rw [hB.ncard_eq_rank]; omega) M.ground_finite
  have hdual_base : M✶.IsBase ∅ := by
    simpa [hBE] using hB.compl_isBase_dual
  have hdual_rk : M✶.rank = 0 := by
    rw [← hdual_base.ncard_eq_rank, ncard_empty]
  have hind_dual : M✶.Indep {e} := indep_singleton.mpr (M✶.isNonloop_of_loopless he)
  have hle_dual := M✶.rk_le_rank {e}
  rw [hind_dual.rk_eq_ncard, ncard_singleton, hdual_rk] at hle_dual
  omega

private lemma ncard_isBetaNBCBasis_eq_one_of_ncard_eq_two [M.Finite] [M.Loopless] [M✶.Loopless]
    (hcard : M.E.ncard = 2) (he₀ : IsLeast M.E e₀) (he₁ : IsLeast (M.E \ {e₀}) e₁) :
    ({B : Set α | M.IsBetaNBCBasis e₀ e₁ B}.ncard : ℤ) = 1 ∧ M.crapoBeta = 1 := by
  have he₀₁ : e₀ ≠ e₁ := Ne.symm (mem_singleton_iff.not.mp he₁.1.2)
  have hEeq : M.E = {e₀, e₁} := (eq_of_subset_of_ncard_le
    (pair_subset he₀.1 he₁.1.1) (by rw [ncard_pair he₀₁, hcard]) M.ground_finite).symm
  have hrk : M.rank = 1 := rank_eq_one_of_two_ground_of_loopless hcard
  have hset : {B : Set α | M.IsBetaNBCBasis e₀ e₁ B} = {{e₀}} := by
    ext B
    simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun hB ↦ ?_, fun h ↦ ?_⟩
    · have he₀B : e₀ ∈ B := hB.mem_ground_left he₀
      have he₁B : e₁ ∉ B := (hB.mem_ground_right he₀ he₁).2
      refine Subset.antisymm (fun x hxB ↦ ?_) (singleton_subset_iff.mpr he₀B)
      have hxE : x ∈ ({e₀, e₁} : Set α) := hEeq ▸ hB.subset_ground hxB
      rcases hxE with rfl | rfl
      · exact mem_singleton x
      · exact (he₁B hxB).elim
    · rw [h, isBetaNBCBasis_iff]
      have hind₀ : M.Indep {e₀} := indep_singleton.mpr (M.isNonloop_of_loopless he₀.1)
      have hbase₀ : M.IsBase {e₀} := isBase_iff_maximal_indep.mpr ⟨hind₀, fun I hI hsub ↦
        (eq_of_subset_of_ncard_le hsub (by
          rw [ncard_singleton, ← hI.rk_eq_ncard]
          exact (M.rk_le_rank I).trans_eq hrk) (M.set_finite I hI.subset_ground)).symm.subset⟩
      have hcompl_eq : M.E \ {e₀} = {e₁} := by
        rw [hEeq]
        exact pair_sdiff_left he₀₁
      refine ⟨hbase₀, isNBC_singleton_of_loopless_of_isLeast he₀, ?_⟩
      rw [hcompl_eq, Set.sdiff_self, insert_empty_eq]
      exact isNBC_singleton_of_loopless_of_isLeast (M := M✶) he₀
  have hl₀ : ¬ M.IsLoop e₀ := loopless_iff_forall_not_isLoop.mp ‹M.Loopless› e₀ he₀.1
  have hc₀ : ¬ M.IsColoop e₀ := by
    rw [← dual_isLoop_iff_isColoop]
    exact loopless_iff_forall_not_isLoop.mp ‹M✶.Loopless› e₀ he₀.1
  have hdel_E : (M ＼ {e₀}).E = {e₁} := by
    rw [delete_ground, hEeq]
    exact pair_sdiff_left he₀₁
  have hcon_E : (M ／ {e₀}).E = {e₁} := by
    rw [contract_ground, hEeq]
    exact pair_sdiff_left he₀₁
  have hdel_rk : (M ＼ {e₀}).rank = 1 := by
    have h := deleteElem_rank_eq_of_not_isColoop hc₀
    omega
  have hdel_coloop : (M ＼ {e₀}).IsColoop e₁ := isColoop_iff_forall_mem_isBase.mpr fun B hB ↦ by
    have hBeq : B = {e₁} := eq_of_subset_of_ncard_le (hB.subset_ground.trans hdel_E.subset)
      (by rw [hB.ncard_eq_rank, hdel_rk, ncard_singleton]) (finite_singleton e₁)
    rw [hBeq]
    exact mem_singleton e₁
  have hcon_rk : (M ／ {e₀}).rank = 0 := by
    have h := (M.isNonloop_of_loopless he₀.1).contractElem_rank_add_one_eq
    omega
  have hcon_loop : (M ／ {e₀}).IsLoop e₁ := by
    by_contra hnl
    have hind : (M ／ {e₀}).Indep {e₁} :=
      indep_singleton.mpr (isNonloop_of_not_isLoop (hcon_E ▸ mem_singleton e₁) hnl)
    have hle := (M ／ {e₀}).rk_le_rank {e₁}
    rw [hind.rk_eq_ncard, ncard_singleton, hcon_rk] at hle
    omega
  have hbeta : M.crapoBeta = 1 := by
    rw [crapoBeta_eq_add_of_not_isLoop_of_not_isColoop he₀.1 hl₀ hc₀,
      crapoBeta_eq_one_of_ground_eq_singleton hdel_E hdel_coloop,
      hcon_loop.crapoBeta_eq_zero, add_zero]
  rw [hset, ncard_singleton, Nat.cast_one]
  exact ⟨rfl, hbeta⟩

/-- **Ziegler's $\beta$-NBC Theorem**: for any finite linearly ordered matroid `M` on at least
two elements with minimum element `e₀` and second-smallest element `e₁`, the number of
$\beta$-NBC bases of `M` relative to `(e₀, e₁)` equals Crapo's beta invariant `M.crapoBeta`. -/
theorem ncard_isBetaNBCBasis_eq_crapoBeta (M : Matroid α) [M.Finite]
    {e₀ e₁ : α} (hcard : 2 ≤ M.E.ncard) (he₀ : IsLeast M.E e₀)
    (he₁ : IsLeast (M.E \ {e₀}) e₁) :
    ({B : Set α | M.IsBetaNBCBasis e₀ e₁ B}.ncard : ℤ) = M.crapoBeta := by
  suffices ∀ (n : ℕ) (M : Matroid α) [M.Finite], M.E.ncard ≤ n →
      ∀ {e₀ e₁ : α}, 2 ≤ M.E.ncard → IsLeast M.E e₀ → IsLeast (M.E \ {e₀}) e₁ →
      ({B : Set α | M.IsBetaNBCBasis e₀ e₁ B}.ncard : ℤ) = M.crapoBeta from
    this M.E.ncard M le_rfl hcard he₀ he₁
  intro n
  induction n with
  | zero =>
    intro M _ h0 _ _ h2 _ _
    omega
  | succ n ih =>
    intro M _ hle e₀ e₁ h2 he₀ he₁
    rcases lt_or_eq_of_le hle with hlt | h_eq
    · exact ih M (Nat.lt_succ_iff.mp hlt) h2 he₀ he₁
    · by_cases hloop : ∃ x, M.IsLoop x
      · obtain ⟨x, hx⟩ := hloop
        have hemp : {B : Set α | M.IsBetaNBCBasis e₀ e₁ B} = ∅ := eq_empty_of_forall_notMem
          fun B hB ↦ hB.isNBC.2 ⟨{x}, x, hx.isCircuit, ⟨mem_singleton x, fun _ hy ↦ hy.ge⟩,
            by simp⟩ (empty_subset B)
        rw [hemp, ncard_empty, Nat.cast_zero, hx.crapoBeta_eq_zero]
      · by_cases hcoloop : ∃ x, M.IsColoop x
        · obtain ⟨x, hx⟩ := hcoloop
          have hemp : {B : Set α | M.IsBetaNBCBasis e₀ e₁ B} = ∅ := eq_empty_of_forall_notMem
            fun B hB ↦ hB.dual_isNBC.2 ⟨{x}, x, hx.dual_isLoop.isCircuit,
              ⟨mem_singleton x, fun _ hy ↦ hy.ge⟩, by simp⟩ (empty_subset _)
          rw [hemp, ncard_empty, Nat.cast_zero, hx.crapoBeta_eq_zero_of_two_le_ncard h2]
        · push Not at hloop hcoloop
          have hLoopless : M.Loopless :=
            loopless_iff_forall_not_isLoop.mpr fun x _ ↦ hloop x
          have hDualLoopless : M✶.Loopless :=
            loopless_iff_forall_not_isLoop.mpr fun x _ hx ↦
              hcoloop x (dual_isLoop_iff_isColoop.mp hx)
          by_cases h2eq : M.E.ncard = 2
          · obtain ⟨hlhs, hrhs⟩ := ncard_isBetaNBCBasis_eq_one_of_ncard_eq_two h2eq he₀ he₁
            rw [hlhs, hrhs]
          · have h3 : 3 ≤ M.E.ncard := by omega
            have hne : M.E.Nonempty := nonempty_of_ncard_ne_zero (by omega)
            let m : α := M.ground_finite.toFinset.max' (M.ground_finite.toFinset_nonempty.mpr hne)
            have hm : IsGreatest M.E m := by
              simpa [M.ground_finite.coe_toFinset] using
                Finset.isGreatest_max' M.ground_finite.toFinset
                  (M.ground_finite.toFinset_nonempty.mpr hne)
            have he₀₁ : e₀ ≠ e₁ := Ne.symm (mem_singleton_iff.not.mp he₁.1.2)
            have hsub01 : ({e₀, e₁} : Set α) ⊆ M.E := pair_subset he₀.1 he₁.1.1
            have hcard01 : ({e₀, e₁} : Set α).ncard = 2 := ncard_pair he₀₁
            have hsum01 : ({e₀, e₁} : Set α).ncard + (M.E \ {e₀, e₁}).ncard = M.E.ncard := by
              rw [← ncard_union_eq disjoint_sdiff_right (Set.toFinite _)
                M.ground_finite.sdiff, union_sdiff_cancel hsub01]
            obtain ⟨z, hz⟩ := nonempty_of_ncard_ne_zero (s := M.E \ {e₀, e₁}) (by omega)
            have hze₁ : e₁ < z := lt_of_le_of_ne
              (he₁.2 ⟨hz.1, fun hze₀ ↦ hz.2 (Or.inl hze₀)⟩)
              (fun he₁z ↦ hz.2 (Or.inr he₁z.symm))
            have hzm : z ≤ m := hm.2 hz.1
            have hm₁ : m ≠ e₁ := (hze₁.trans_le hzm).ne'
            have hm₀ : m ≠ e₀ := ((he₀.2 he₁.1.1).trans_lt (hze₁.trans_le hzm)).ne'
            have hmsum := ncard_sdiff_singleton_add_one hm.1 M.ground_finite
            have hdel_le : (M ＼ {m}).E.ncard ≤ n := by
              rw [delete_ground]
              omega
            have hcon_le : (M ／ {m}).E.ncard ≤ n := by
              rw [contract_ground]
              omega
            have hdel_2 : 2 ≤ (M ＼ {m}).E.ncard := by
              rw [delete_ground]
              omega
            have hcon_2 : 2 ≤ (M ／ {m}).E.ncard := by
              rw [contract_ground]
              omega
            have he₀_sdiff : IsLeast (M.E \ {m}) e₀ :=
              ⟨⟨he₀.1, hm₀.symm⟩, fun x hx ↦ he₀.2 hx.1⟩
            have he₁_sdiff : IsLeast ((M.E \ {m}) \ {e₀}) e₁ :=
              ⟨⟨⟨he₁.1.1, hm₁.symm⟩, he₁.1.2⟩, fun x hx ↦ he₁.2 ⟨hx.1.1, hx.2⟩⟩
            have hpart : {B : Set α | M.IsBetaNBCBasis e₀ e₁ B} =
                {J : Set α | (M ＼ {m}).IsBetaNBCBasis e₀ e₁ J} ∪
                  (insert m '' {J : Set α | (M ／ {m}).IsBetaNBCBasis e₀ e₁ J}) := by
              ext B
              simp only [mem_ofPred_eq, mem_union, mem_image]
              by_cases hmB : m ∈ B
              · have hins : insert m (B \ {m}) = B := by
                  rw [insert_sdiff_singleton, insert_eq_of_mem hmB]
                refine ⟨fun hB ↦ Or.inr ⟨B \ {m}, ?_, hins⟩, ?_⟩
                · rw [← isBetaNBCBasis_insert_iff_contractElem_of_isGreatest M hm hm₀
                    (sdiff_subset_sdiff_left hB.subset_ground), hins]
                  exact hB
                · rintro (hdel | ⟨J, hJ, rfl⟩)
                  · exact ((hdel.subset_ground hmB).2 rfl).elim
                  · exact (isBetaNBCBasis_insert_iff_contractElem_of_isGreatest M hm hm₀
                      hJ.subset_ground).mpr hJ
              · refine ⟨fun hB ↦ Or.inl ((isBetaNBCBasis_deleteElem_iff_of_isGreatest M hm hm₀ hm₁
                  (subset_sdiff_singleton hB.subset_ground hmB)).mp hB), ?_⟩
                rintro (hdel | ⟨J, -, rfl⟩)
                · exact (isBetaNBCBasis_deleteElem_iff_of_isGreatest M hm hm₀ hm₁
                    hdel.subset_ground).mpr hdel
                · exact (hmB (mem_insert m J)).elim
            have hdisj : Disjoint {J : Set α | (M ＼ {m}).IsBetaNBCBasis e₀ e₁ J}
                (insert m '' {J : Set α | (M ／ {m}).IsBetaNBCBasis e₀ e₁ J}) :=
              disjoint_iff_forall_ne.mpr fun A hA _ ⟨J, _, hJ⟩ heq_set ↦
                (hA.subset_ground (heq_set ▸ hJ ▸ mem_insert m J)).2 rfl
            have hinj : InjOn (insert m) {J : Set α | (M ／ {m}).IsBetaNBCBasis e₀ e₁ J} :=
              fun J₁ hJ₁ J₂ hJ₂ heq_ins ↦ by
                simpa [insert_sdiff_self_of_notMem (fun h ↦ (hJ₁.subset_ground h).2 rfl),
                  insert_sdiff_self_of_notMem (fun h ↦ (hJ₂.subset_ground h).2 rfl)] using
                  congrArg (· \ {m}) heq_ins
            have hfin_del : {J : Set α | (M ＼ {m}).IsBetaNBCBasis e₀ e₁ J}.Finite :=
              (M ＼ {m}).ground_finite.powerset.subset fun _ hJ ↦ hJ.subset_ground
            have hfin_con : {J : Set α | (M ／ {m}).IsBetaNBCBasis e₀ e₁ J}.Finite :=
              (M ／ {m}).ground_finite.powerset.subset fun _ hJ ↦ hJ.subset_ground
            rw [hpart, ncard_union_eq hdisj hfin_del (hfin_con.image (insert m)),
              ← hinj.bijOn_image.ncard_eq, Nat.cast_add,
              ih (M ＼ {m}) hdel_le hdel_2 he₀_sdiff he₁_sdiff,
              ih (M ／ {m}) hcon_le hcon_2 he₀_sdiff he₁_sdiff,
              crapoBeta_eq_add_of_not_isLoop_of_not_isColoop hm.1 (hloop m) (hcoloop m)]

/-- Existence of a $\beta$-NBC basis in a finite linearly ordered matroid on at least two
elements implies matroid connectedness. -/
theorem connected_of_exists_isBetaNBCBasis (M : Matroid α) [M.Finite]
    {e₀ e₁ : α} (hcard : 2 ≤ M.E.ncard) (he₀ : IsLeast M.E e₀)
    (he₁ : IsLeast (M.E \ {e₀}) e₁) (hex : ∃ B, M.IsBetaNBCBasis e₀ e₁ B) : M.Connected := by
  have hfin : {B : Set α | M.IsBetaNBCBasis e₀ e₁ B}.Finite :=
    M.ground_finite.powerset.subset fun _ hB ↦ hB.subset_ground
  have hpos : 0 < ({B : Set α | M.IsBetaNBCBasis e₀ e₁ B}.ncard : ℤ) := by
    exact_mod_cast (ncard_pos hfin).mpr hex
  rw [ncard_isBetaNBCBasis_eq_crapoBeta M hcard he₀ he₁] at hpos
  exact connected_of_crapoBeta_pos hpos

end BetaNBC

/-! ### 3. Concrete Non-Vacuity Witness on $U_{2, 3}$ -/

section Witness

/-- Concrete non-vacuity and uniqueness witness for `Matroid.IsBetaNBCBasis` and Ziegler's
theorem on `U_{2, 3}` (`unifOn (Set.univ : Set (Fin 3)) 2`): relative to `(e₀, e₁) = (0, 1)`,
`{0, 2}` is the unique $\beta$-NBC basis (whereas `{0, 1}` is NBC in `M` but fails the dual NBC
condition) and `M.crapoBeta = 1`. -/
theorem unifOn_fin3_two_isBetaNBCBasis_witness :
    let M : Matroid (Fin 3) := unifOn (Set.univ : Set (Fin 3)) 2
    {B : Set (Fin 3) | M.IsBetaNBCBasis 0 1 B} = {({0, 2} : Set (Fin 3))} ∧
      ¬ M.IsBetaNBCBasis 0 1 ({0, 1} : Set (Fin 3)) ∧
      M.crapoBeta = 1 := by
  intro M
  have hMfin : M.Finite := ⟨Set.finite_univ⟩
  have hEcard : M.E.ncard = 3 := by
    change (Set.univ : Set (Fin 3)).ncard = 3
    rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have he₀ : IsLeast M.E (0 : Fin 3) := ⟨mem_univ 0, fun x _ ↦ Fin.zero_le x⟩
  have he₁ : IsLeast (M.E \ {(0 : Fin 3)}) (1 : Fin 3) := by
    refine ⟨⟨mem_univ 1, by decide⟩, fun x hx ↦ ?_⟩
    fin_cases x
    · exact (hx.2 rfl).elim
    · exact le_rfl
    · decide
  have hdual_eq : M✶ = unifOn (Set.univ : Set (Fin 3)) 1 := by
    have hd := unifOn_dual_eq (E := (Set.univ : Set (Fin 3))) (k := 2) finite_univ (by simp)
    rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hd
    exact hd
  have hdual_C02 : M✶.IsCircuit ({0, 2} : Set (Fin 3)) := by
    rw [hdual_eq, unifOn_isCircuit_iff]
    refine ⟨subset_univ _, ?_⟩
    rw [encard_pair (by decide : (0 : Fin 3) ≠ 2)]
    rfl
  have hdual_BC2 : M✶.IsBrokenCircuit ({2} : Set (Fin 3)) := by
    refine ⟨{0, 2}, 0, hdual_C02, ⟨mem_insert 0 {2}, fun x hx ↦ ?_⟩, ?_⟩
    · rcases hx with rfl | rfl <;> decide
    · ext x
      fin_cases x <;> simp
  have hnot01 : ¬ M.IsBetaNBCBasis 0 1 ({0, 1} : Set (Fin 3)) := by
    intro h
    have hdual_nbc := h.dual_isNBC
    have h2_in : ({2} : Set (Fin 3)) ⊆ insert 0 ((M.E \ {0, 1}) \ {1}) := by
      refine singleton_subset_iff.mpr (mem_insert_of_mem 0 ⟨⟨mem_univ 2, ?_⟩, by decide⟩)
      simp
    exact hdual_nbc.2 hdual_BC2 h2_in
  have h02_base : M.IsBase ({0, 2} : Set (Fin 3)) := by
    have huniv3 : (Set.univ : Set (Fin 3)).encard = 3 := by simp
    rw [unifOn_isBase_iff_of_le (huniv3 ▸ Nat.cast_le.mpr (by decide))]
    refine ⟨subset_univ _, ?_⟩
    rw [encard_pair (by decide : (0 : Fin 3) ≠ 2)]
    rfl
  have h02_nbc : M.IsNBC ({0, 2} : Set (Fin 3)) := by
    refine ⟨subset_univ _, ?_⟩
    rintro _ ⟨C, c, hCi, hc, rfl⟩ hsub
    have hcard : C.encard = 3 := (unifOn_isCircuit_iff.mp hCi).2
    have hCn : C.ncard = 3 := by
      rw [← (Set.toFinite C).cast_ncard_eq] at hcard
      exact_mod_cast hcard
    have hCeq : C = Set.univ :=
      eq_of_subset_of_ncard_le (subset_univ C)
        (by rw [hCn, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]) Set.finite_univ
    have hc0 : c = 0 := le_antisymm (hc.2 (hCeq ▸ mem_univ 0)) (Fin.zero_le c)
    have h1mem : (1 : Fin 3) ∈ C \ {c} := ⟨hCeq ▸ mem_univ 1, by simp [hc0]⟩
    have h1in := hsub h1mem
    simp at h1in
  have h02_dual_nbc : M✶.IsNBC (insert 0 ((M.E \ {0, 2}) \ {1})) := by
    have hset0 : insert 0 ((M.E \ ({0, 2} : Set (Fin 3))) \ {1}) = {0} := by
      ext x
      fin_cases x <;> simp
    rw [hset0]
    refine ⟨subset_univ _, ?_⟩
    rintro _ ⟨C, c, hCi, hc, rfl⟩ hsub
    rw [hdual_eq, unifOn_isCircuit_iff] at hCi
    have hCn : C.ncard = 2 := by
      have hcard := hCi.2
      rw [← (Set.toFinite C).cast_ncard_eq] at hcard
      exact_mod_cast hcard
    have hBn := ncard_sdiff_singleton_add_one hc.1 (Set.toFinite C)
    have hB1 : (C \ {c}).ncard = 1 := by omega
    have hBeq : C \ {c} = {0} :=
      eq_of_subset_of_ncard_le hsub (by rw [hB1, ncard_singleton]) (finite_singleton (0 : Fin 3))
    have h0mem : (0 : Fin 3) ∈ C \ {c} := hBeq ▸ mem_singleton 0
    have hc0 : c = 0 := le_antisymm (hc.2 h0mem.1) (Fin.zero_le c)
    exact h0mem.2 (mem_singleton_iff.mpr hc0.symm)
  have h02 : M.IsBetaNBCBasis 0 1 ({0, 2} : Set (Fin 3)) :=
    isBetaNBCBasis_iff.mpr ⟨h02_base, h02_nbc, h02_dual_nbc⟩
  have hset : {B : Set (Fin 3) | M.IsBetaNBCBasis 0 1 B} = {({0, 2} : Set (Fin 3))} := by
    ext B
    simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun hB ↦ ?_, fun h ↦ h ▸ h02⟩
    have h0B : (0 : Fin 3) ∈ B := hB.mem_ground_left he₀
    have h1B : (1 : Fin 3) ∉ B := (hB.mem_ground_right he₀ he₁).2
    have hBcard : B.ncard = 2 := by
      rw [hB.isBase.ncard_eq_rank, ← rk_ground, unifOn_ground, unifOn_rk_eq finite_univ,
        inter_self, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      rfl
    have h2B : (2 : Fin 3) ∈ B := by
      by_contra h2n
      have hsub0 : B ⊆ ({0} : Set (Fin 3)) := fun x hx ↦ by
        fin_cases x
        · exact mem_singleton 0
        · exact (h1B hx).elim
        · exact (h2n hx).elim
      have hle := ncard_le_ncard hsub0 (finite_singleton 0)
      rw [hBcard, ncard_singleton] at hle
      omega
    ext x
    fin_cases x <;> simp [h0B, h1B, h2B]
  have hbeta : M.crapoBeta = 1 := by
    have h := ncard_isBetaNBCBasis_eq_crapoBeta M (by omega) he₀ he₁
    rw [hset, ncard_singleton, Nat.cast_one] at h
    exact h.symm
  exact ⟨hset, hnot01, hbeta⟩

end Witness

end Matroid
