module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.MarkovRectangle

/-!
# Bowen's Discrete Markov Partition Subdivision

This module formalizes Bowen's finite 4-piece / signature-cell subdivision for discrete-time
hyperbolic homeomorphisms on compact metric spaces: given a finite closed cover by `ε`-rectangles
satisfying forward and backward proto-Markov slice inclusions at a Smale bracket scale `(ε, δ)`
with `4 * ε ≤ c`, the closures of the nonempty open signature cells form a finite Markov partition
`IsMarkovPartition f ε R` refining the cover.

## Main declarations

- `Dynamics.exists_isMarkovPartition_refining_cover`: Bowen's finite signature-cell refinement
  producing `n : ℕ` and `R : Fin n → Set M` with `IsMarkovPartition f ε R` and
  `∀ a, ∃ i, R a ⊆ T i`.
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric Set Topology

section SubdivisionHelpers

variable {M : Type*} [MetricSpace M]

private lemma mem_localStableSet_trans_of_isMarkovRectangle {c ε δ : ℝ} {f : M ≃ₜ M} {R : Set M}
    (hR : IsMarkovRectangle f ε R) (hf : IsTwoSidedExpansiveWith c f)
    (hscale : IsSmaleBracketScale f ε δ) (h4ε : 4 * ε ≤ c)
    (hdiam : ∀ ⦃x y : M⦄, x ∈ R → y ∈ R → dist x y < δ)
    {x y z : M} (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R)
    (hxy : y ∈ localStableSet f ε x) (hyz : z ∈ localStableSet f ε y) :
    z ∈ localStableSet f ε x := by
  have hbr_xy : localBracket f ε x y = y :=
    hscale.localBracket_eq_left_of_mem_localStableSet (hdiam hy hx) hxy
  have hbr_yz : localBracket f ε y z = z :=
    hscale.localBracket_eq_left_of_mem_localStableSet (hdiam hz hy) hyz
  have heq : localBracket f ε x z = z := by
    rw [← hbr_yz, hR.localBracket_localBracket_right hf h4ε hx hy hz]
    exact (hR.localBracket_localBracket_left hf h4ε hx hy hz).symm.trans (by rw [hbr_xy, hbr_yz])
  exact heq ▸ hscale.mem_localStableSet (hdiam hx hz)

private lemma mem_localUnstableSet_trans_of_isMarkovRectangle {c ε δ : ℝ} {f : M ≃ₜ M} {R : Set M}
    (hR : IsMarkovRectangle f ε R) (hf : IsTwoSidedExpansiveWith c f)
    (hscale : IsSmaleBracketScale f ε δ) (h4ε : 4 * ε ≤ c)
    (hdiam : ∀ ⦃x y : M⦄, x ∈ R → y ∈ R → dist x y < δ)
    {x y z : M} (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R)
    (hxy : y ∈ localUnstableSet f ε x) (hyz : z ∈ localUnstableSet f ε y) :
    z ∈ localUnstableSet f ε x := by
  rw [localUnstableSet_eq_localStableSet_symm] at hxy hyz ⊢
  exact mem_localStableSet_trans_of_isMarkovRectangle hR.symm
    (isTwoSidedExpansiveWith_symm_iff.mpr hf) hscale.symm h4ε hdiam hx hy hz hxy hyz

private lemma apply_mem_localStableSet_apply {f : M ≃ₜ M} {ε : ℝ} {x y : M}
    (hxy : y ∈ localStableSet f ε x) : f y ∈ localStableSet f ε (f x) := fun n ↦ by
  have hstep : ∀ z : M, (f ^ (n : ℤ)) (f z) = (f ^ ((n + 1 : ℕ) : ℤ)) z := fun z ↦ by
    rw [Nat.cast_add, Nat.cast_one, homeomorph_zpow_add_apply, zpow_one]
  rw [hstep x, hstep y]
  exact hxy (n + 1)

private lemma symm_mem_localStableSet_symm {f : M ≃ₜ M} {ε : ℝ} {x y : M}
    (hxy : y ∈ localStableSet f ε x) (h0 : dist (f.symm x) (f.symm y) ≤ ε) :
    f.symm y ∈ localStableSet f ε (f.symm x) := fun n ↦ by
  cases n with
  | zero => simpa only [Nat.cast_zero, zpow_zero, Homeomorph.one_apply] using h0
  | succ k =>
    have hstep : ∀ z : M, (f ^ ((k + 1 : ℕ) : ℤ)) (f.symm z) = (f ^ (k : ℤ)) z := fun z ↦ by
      rw [Nat.cast_add, Nat.cast_one, homeomorph_zpow_add_apply, zpow_one, f.apply_symm_apply]
    rw [hstep x, hstep y]
    exact hxy k

private lemma apply_mem_localUnstableSet_apply {f : M ≃ₜ M} {ε : ℝ} {x y : M}
    (hxy : y ∈ localUnstableSet f ε x) (h0 : dist (f x) (f y) ≤ ε) :
    f y ∈ localUnstableSet f ε (f x) := by
  rw [localUnstableSet_eq_localStableSet_symm] at hxy ⊢
  exact symm_mem_localStableSet_symm hxy h0

private lemma disjoint_interior_closure_of_disjoint_isOpen {U V : Set M}
    (hU : IsOpen U) (hd : Disjoint U V) :
    Disjoint (interior (closure U)) (interior (closure V)) :=
  disjoint_left.mpr fun x hxU hxV ↦ by
    let W := interior (closure U) ∩ interior (closure V)
    have hW_open : IsOpen W := isOpen_interior.inter isOpen_interior
    obtain ⟨y, hyW, hyU⟩ := mem_closure_iff.mp (interior_subset hxU) W hW_open ⟨hxU, hxV⟩
    obtain ⟨z, ⟨_, hzU⟩, hzV⟩ :=
      mem_closure_iff.mp (interior_subset hyW.2) (W ∩ U) (hW_open.inter hU) ⟨hyW, hyU⟩
    exact disjoint_left.mp hd hzU hzV

private lemma closure_interior_closure_of_isOpen {U : Set M} (hU : IsOpen U) :
    closure (interior (closure U)) = closure U :=
  Subset.antisymm (closure_minimal interior_subset isClosed_closure)
    (closure_mono (interior_maximal subset_closure hU))

private lemma dense_biInter_finset_of_isOpen {α : Type*} (S : Finset α) {u : α → Set M}
    (ho : ∀ a ∈ S, IsOpen (u a)) (hd : ∀ a ∈ S, Dense (u a)) :
    Dense (⋂ a ∈ S, u a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [dense_univ]
  | @insert a S ha ih =>
    have hEq : (⋂ b ∈ insert a S, u b) = u a ∩ ⋂ b ∈ S, u b := by
      ext x; simp only [mem_iInter, Finset.mem_insert, mem_inter_iff]
      exact ⟨fun h ↦ ⟨h a (Or.inl rfl), fun b hb ↦ h b (Or.inr hb)⟩,
        fun ⟨h1, h2⟩ b hb ↦ hb.elim (fun hba ↦ hba.symm ▸ h1) (h2 b)⟩
    rw [hEq]
    exact (hd a (Finset.mem_insert_self a S)).inter_of_isOpen_left
      (ih (fun b hb ↦ ho b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ hd b (Finset.mem_insert_of_mem hb)))
      (ho a (Finset.mem_insert_self a S))

private lemma dense_iInter_fintype_of_isOpen {α : Type*} [Finite α] {u : α → Set M}
    (ho : ∀ a, IsOpen (u a)) (hd : ∀ a, Dense (u a)) : Dense (⋂ a, u a) := by
  cases nonempty_fintype α
  have hEq : (⋂ a, u a) = ⋂ a ∈ (Finset.univ : Finset α), u a := by ext x; simp
  rw [hEq]
  exact dense_biInter_finset_of_isOpen Finset.univ (fun a _ ↦ ho a) (fun a _ ↦ hd a)

private def sliceUnstableHit (f : M ≃ₜ M) (ε : ℝ) {m : ℕ} (T : Fin m → Set M) (i k : Fin m) :
    Set M :=
  {x ∈ T i | (rectUnstableSlice f ε x (T i) ∩ T k).Nonempty}

private def sliceStableHit (f : M ≃ₜ M) (ε : ℝ) {m : ℕ} (T : Fin m → Set M) (i k : Fin m) :
    Set M :=
  {x ∈ T i | (rectStableSlice f ε x (T i) ∩ T k).Nonempty}

private abbrev BowenSig (m : ℕ) : Type :=
  (Fin m → Bool) × (Fin m × Fin m → Bool) × (Fin m × Fin m → Bool)

private noncomputable def bowenSig (f : M ≃ₜ M) (ε : ℝ) {m : ℕ} (T : Fin m → Set M) (x : M) :
    BowenSig m := by
  classical exact
    (fun i ↦ decide (x ∈ T i),
      fun p ↦ decide (x ∈ sliceUnstableHit f ε T p.1 p.2),
      fun p ↦ decide (x ∈ sliceStableHit f ε T p.1 p.2))

private def bowenCutFrontier (f : M ≃ₜ M) (ε : ℝ) {m : ℕ} (T : Fin m → Set M) : Set M :=
  (⋃ i : Fin m, frontier (T i)) ∪
    (⋃ p : Fin m × Fin m, frontier (sliceUnstableHit f ε T p.1 p.2)) ∪
    (⋃ p : Fin m × Fin m, frontier (sliceStableHit f ε T p.1 p.2))

private def bowenGoodSet (f : M ≃ₜ M) (ε : ℝ) {m : ℕ} (T : Fin m → Set M) : Set M :=
  (bowenCutFrontier f ε T)ᶜ

private def bowenCell (f : M ≃ₜ M) (ε : ℝ) {m : ℕ} (T : Fin m → Set M) (σ : BowenSig m) : Set M :=
  {x ∈ bowenGoodSet f ε T | bowenSig f ε T x = σ}

private lemma bowenSig_eq_iff {f : M ≃ₜ M} {ε : ℝ} {m : ℕ} {T : Fin m → Set M} {x y : M} :
    bowenSig f ε T x = bowenSig f ε T y ↔
      (∀ i, x ∈ T i ↔ y ∈ T i) ∧
      (∀ i k, x ∈ sliceUnstableHit f ε T i k ↔ y ∈ sliceUnstableHit f ε T i k) ∧
      (∀ i k, x ∈ sliceStableHit f ε T i k ↔ y ∈ sliceStableHit f ε T i k) := by
  classical
  simp only [bowenSig, Prod.mk.injEq, funext_iff, decide_eq_decide, Prod.forall]

private lemma mem_T_of_sliceHits {ε δ : ℝ} {f : M ≃ₜ M} {m : ℕ} {T : Fin m → Set M}
    (hscale : IsSmaleBracketScale f ε δ) (hT_rect : ∀ i, IsMarkovRectangle f ε (T i))
    (hT_diam : ∀ i, ∀ ⦃x y : M⦄, x ∈ T i → y ∈ T i → dist x y < δ)
    {i k : Fin m} {x : M}
    (hU : x ∈ sliceUnstableHit f ε T i k) (hS : x ∈ sliceStableHit f ε T i k) : x ∈ T k := by
  obtain ⟨u, ⟨hux, -⟩, huTk⟩ := hU.2
  obtain ⟨v, ⟨hvx, -⟩, hvTk⟩ := hS.2
  have hx_eq : x = localBracket f ε v u :=
    (hscale.eq_localBracket_iff (hT_diam k hvTk huTk)).mpr
      ⟨mem_localStableSet_comm.mp hvx, mem_localUnstableSet_comm.mp hux⟩
  exact hx_eq ▸ (hT_rect k hvTk huTk).2

private lemma bowenCell_symm_eq (f : M ≃ₜ M) (ε : ℝ) {m : ℕ} (T : Fin m → Set M)
    (σ : BowenSig m) :
    bowenCell f.symm ε T (σ.1, σ.2.2, σ.2.1) = bowenCell f ε T σ := by
  have hU_symm : ∀ i k, sliceUnstableHit f.symm ε T i k = sliceStableHit f ε T i k := fun i k ↦ by
    ext x; simp only [sliceUnstableHit, sliceStableHit, rectStableSlice_eq_rectUnstableSlice_symm]
  have hS_symm : ∀ i k, sliceStableHit f.symm ε T i k = sliceUnstableHit f ε T i k := fun i k ↦ by
    ext x; simp only [sliceStableHit, sliceUnstableHit, rectUnstableSlice_eq_rectStableSlice_symm]
  have hF_eq : bowenCutFrontier f.symm ε T = bowenCutFrontier f ε T := by
    ext x
    simp only [bowenCutFrontier, hU_symm, hS_symm, mem_union, mem_iUnion]
    tauto
  rcases σ with ⟨σ1, σ2, σ3⟩
  ext x
  classical
  simp only [bowenCell, bowenGoodSet, hF_eq, bowenSig, hU_symm, hS_symm, Set.mem_ofPred_eq,
    Prod.mk.injEq]
  tauto

end SubdivisionHelpers

section SignatureCells

variable {M : Type*} [MetricSpace M] [CompactSpace M]

private lemma isClosed_sliceUnstableHit {f : M ≃ₜ M} {ε : ℝ} {m : ℕ} {T : Fin m → Set M}
    (hT_closed : ∀ i, IsClosed (T i)) (i k : Fin m) :
    IsClosed (sliceUnstableHit f ε T i k) := by
  rw [← isSeqClosed_iff_isClosed]
  intro xSeq x hxSeq htend
  have hxTi : x ∈ T i :=
    (hT_closed i).mem_of_tendsto htend (Eventually.of_forall fun n ↦ (hxSeq n).1)
  choose uSeq huSeq using fun n ↦ (hxSeq n).2
  have hu_mem : ∀ n, uSeq n ∈ T i ∩ T k := fun n ↦ ⟨(huSeq n).1.2, (huSeq n).2⟩
  obtain ⟨u, hu_mem_lim, φ, _, hφ_tend⟩ :=
    ((hT_closed i).inter (hT_closed k)).isCompact.tendsto_subseq hu_mem
  refine ⟨hxTi, u, ⟨fun r ↦ ?_, hu_mem_lim.1⟩, hu_mem_lim.2⟩
  have hlim := ((f ^ (-(r : ℤ))).continuous.continuousAt.tendsto.comp
      (htend.comp ‹StrictMono φ›.tendsto_atTop)).dist
    ((f ^ (-(r : ℤ))).continuous.continuousAt.tendsto.comp hφ_tend)
  exact le_of_tendsto hlim (Eventually.of_forall fun n ↦ (huSeq (φ n)).1.1 r)

private lemma isClosed_sliceStableHit {f : M ≃ₜ M} {ε : ℝ} {m : ℕ} {T : Fin m → Set M}
    (hT_closed : ∀ i, IsClosed (T i)) (i k : Fin m) :
    IsClosed (sliceStableHit f ε T i k) := by
  have heq : sliceStableHit f ε T i k = sliceUnstableHit f.symm ε T i k := by
    ext x; simp only [sliceStableHit, sliceUnstableHit, rectStableSlice_eq_rectUnstableSlice_symm]
  rw [heq]
  exact isClosed_sliceUnstableHit hT_closed i k

private lemma dense_bowenGoodSet (f : M ≃ₜ M) (ε : ℝ) {m : ℕ} {T : Fin m → Set M}
    (hT_closed : ∀ i, IsClosed (T i)) : Dense (bowenGoodSet f ε T) := by
  have hEq : bowenGoodSet f ε T =
      (⋂ i : Fin m, (frontier (T i))ᶜ) ∩
      ((⋂ p : Fin m × Fin m, (frontier (sliceUnstableHit f ε T p.1 p.2))ᶜ) ∩
      (⋂ p : Fin m × Fin m, (frontier (sliceStableHit f ε T p.1 p.2))ᶜ)) := by
    ext x
    simp only [bowenGoodSet, bowenCutFrontier, mem_compl_iff, mem_union, mem_iUnion, mem_inter_iff,
      mem_iInter, not_or, not_exists]
    tauto
  rw [hEq]
  have hd1 : Dense (⋂ i : Fin m, (frontier (T i))ᶜ) :=
    dense_iInter_fintype_of_isOpen (fun _ ↦ isClosed_frontier.isOpen_compl)
      (fun i ↦ interior_eq_empty_iff_dense_compl.mp (interior_frontier (hT_closed i)))
  have ho1 : IsOpen (⋂ i : Fin m, (frontier (T i))ᶜ) :=
    isOpen_iInter_of_finite fun _ ↦ isClosed_frontier.isOpen_compl
  have hd2 : Dense (⋂ p : Fin m × Fin m, (frontier (sliceUnstableHit f ε T p.1 p.2))ᶜ) :=
    dense_iInter_fintype_of_isOpen (fun _ ↦ isClosed_frontier.isOpen_compl)
      (fun p ↦ interior_eq_empty_iff_dense_compl.mp
        (interior_frontier (isClosed_sliceUnstableHit hT_closed p.1 p.2)))
  have ho2 : IsOpen (⋂ p : Fin m × Fin m, (frontier (sliceUnstableHit f ε T p.1 p.2))ᶜ) :=
    isOpen_iInter_of_finite fun _ ↦ isClosed_frontier.isOpen_compl
  have hd3 : Dense (⋂ p : Fin m × Fin m, (frontier (sliceStableHit f ε T p.1 p.2))ᶜ) :=
    dense_iInter_fintype_of_isOpen (fun _ ↦ isClosed_frontier.isOpen_compl)
      (fun p ↦ interior_eq_empty_iff_dense_compl.mp
        (interior_frontier (isClosed_sliceStableHit hT_closed p.1 p.2)))
  exact hd1.inter_of_isOpen_left (hd2.inter_of_isOpen_left hd3 ho2) ho1

private lemma mem_bowenGoodSet_of_eventually_bowenSig_eq {f : M ≃ₜ M} {ε : ℝ} {m : ℕ}
    {T : Fin m → Set M} (hT_closed : ∀ i, IsClosed (T i)) {z : M}
    (hev : ∀ᶠ w in nhds z, bowenSig f ε T w = bowenSig f ε T z) :
    z ∈ bowenGoodSet f ε T := by
  have hnot_fr : ∀ {K : Set M}, IsClosed K → (∀ᶠ w in nhds z, w ∈ K ↔ z ∈ K) →
      z ∉ frontier K := fun {K} hK hKev hzfr ↦ by
    rw [hK.frontier_eq] at hzfr
    have hmem : K ∈ nhds z := by
      filter_upwards [hKev] with w hw; exact hw.mpr hzfr.1
    exact hzfr.2 (mem_interior_iff_mem_nhds.mpr hmem)
  rintro ((hz1 | hz2) | hz3)
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hz1
    exact hnot_fr (hT_closed i) (hev.mono fun w hw ↦ (bowenSig_eq_iff.mp hw).1 i) hi
  · obtain ⟨p, hp⟩ := mem_iUnion.mp hz2
    exact hnot_fr (isClosed_sliceUnstableHit hT_closed p.1 p.2)
      (hev.mono fun w hw ↦ (bowenSig_eq_iff.mp hw).2.1 p.1 p.2) hp
  · obtain ⟨p, hp⟩ := mem_iUnion.mp hz3
    exact hnot_fr (isClosed_sliceStableHit hT_closed p.1 p.2)
      (hev.mono fun w hw ↦ (bowenSig_eq_iff.mp hw).2.2 p.1 p.2) hp

private lemma isOpen_bowenCell (f : M ≃ₜ M) (ε : ℝ) {m : ℕ} {T : Fin m → Set M}
    (hT_closed : ∀ i, IsClosed (T i)) (σ : BowenSig m) :
    IsOpen (bowenCell f ε T σ) := by
  have heq : bowenCell f ε T σ =
      (⋂ i : Fin m, if σ.1 i then interior (T i) else (T i)ᶜ) ∩
      (⋂ p : Fin m × Fin m, if σ.2.1 p then interior (sliceUnstableHit f ε T p.1 p.2)
        else (sliceUnstableHit f ε T p.1 p.2)ᶜ) ∩
      (⋂ p : Fin m × Fin m, if σ.2.2 p then interior (sliceStableHit f ε T p.1 p.2)
        else (sliceStableHit f ε T p.1 p.2)ᶜ) := by
    classical
    ext x
    have hclosed_part : ∀ {K : Set M}, IsClosed K → x ∉ frontier K →
        ∀ b : Bool, (decide (x ∈ K) = b) ↔ x ∈ if b then interior K else Kᶜ := fun hK hfr b ↦ by
      cases b with
      | false => simp
      | true =>
        simp only [↓reduceIte, decide_eq_true_eq]
        exact ⟨fun hxK ↦ by_contra fun hnot ↦ hfr (hK.frontier_eq.symm ▸ ⟨hxK, hnot⟩),
          fun hx ↦ interior_subset hx⟩
    refine ⟨fun ⟨hgood, hsig⟩ ↦ ?_, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ?_⟩
    · simp only [mem_inter_iff, mem_iInter]
      refine ⟨⟨fun i ↦ ?_, fun p ↦ ?_⟩, fun p ↦ ?_⟩
      · have hfr : x ∉ frontier (T i) := fun h ↦ hgood (Or.inl (Or.inl (mem_iUnion.mpr ⟨i, h⟩)))
        exact (hclosed_part (hT_closed i) hfr (σ.1 i)).mp
          (by simpa only [bowenSig] using congrFun (congrArg Prod.fst hsig) i)
      · have hfr : x ∉ frontier (sliceUnstableHit f ε T p.1 p.2) :=
          fun h ↦ hgood (Or.inl (Or.inr (mem_iUnion.mpr ⟨p, h⟩)))
        exact (hclosed_part (isClosed_sliceUnstableHit hT_closed p.1 p.2) hfr (σ.2.1 p)).mp
          (by simpa only [bowenSig] using congrFun (congrArg (fun q ↦ q.2.1) hsig) p)
      · have hfr : x ∉ frontier (sliceStableHit f ε T p.1 p.2) :=
          fun h ↦ hgood (Or.inr (mem_iUnion.mpr ⟨p, h⟩))
        exact (hclosed_part (isClosed_sliceStableHit hT_closed p.1 p.2) hfr (σ.2.2 p)).mp
          (by simpa only [bowenSig] using congrFun (congrArg (fun q ↦ q.2.2) hsig) p)
    · simp only [mem_iInter] at h1 h2 h3
      have hpart_not_fr : ∀ {K : Set M}, IsClosed K → ∀ b : Bool,
          x ∈ (if b then interior K else Kᶜ) → x ∉ frontier K ∧ decide (x ∈ K) = b :=
        fun hK b hx ↦ by
          cases b with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, mem_compl_iff] at hx
            exact ⟨fun hfr ↦ hx ((hK.frontier_eq ▸ hfr).1), decide_eq_false hx⟩
          | true =>
            simp only [↓reduceIte] at hx
            exact ⟨fun hfr ↦ (hK.frontier_eq ▸ hfr).2 hx, decide_eq_true (interior_subset hx)⟩
      refine ⟨?_, ?_⟩
      · rintro ((hz1 | hz2) | hz3)
        · obtain ⟨i, hi⟩ := mem_iUnion.mp hz1
          exact (hpart_not_fr (hT_closed i) (σ.1 i) (h1 i)).1 hi
        · obtain ⟨p, hp⟩ := mem_iUnion.mp hz2
          exact (hpart_not_fr (isClosed_sliceUnstableHit hT_closed p.1 p.2) (σ.2.1 p) (h2 p)).1 hp
        · obtain ⟨p, hp⟩ := mem_iUnion.mp hz3
          exact (hpart_not_fr (isClosed_sliceStableHit hT_closed p.1 p.2) (σ.2.2 p) (h3 p)).1 hp
      · ext i
        · exact (hpart_not_fr (hT_closed i) (σ.1 i) (h1 i)).2
        · exact (hpart_not_fr (isClosed_sliceUnstableHit hT_closed i.1 i.2) (σ.2.1 i) (h2 i)).2
        · exact (hpart_not_fr (isClosed_sliceStableHit hT_closed i.1 i.2) (σ.2.2 i) (h3 i)).2
  rw [heq]
  refine ((isOpen_iInter_of_finite fun i ↦ ?_).inter
    (isOpen_iInter_of_finite fun p ↦ ?_)).inter (isOpen_iInter_of_finite fun p ↦ ?_)
  · split_ifs
    · exact isOpen_interior
    · exact (hT_closed i).isOpen_compl
  · split_ifs
    · exact isOpen_interior
    · exact (isClosed_sliceUnstableHit hT_closed p.1 p.2).isOpen_compl
  · split_ifs
    · exact isOpen_interior
    · exact (isClosed_sliceStableHit hT_closed p.1 p.2).isOpen_compl

omit [CompactSpace M] in
private lemma bowenSig_localBracket_eq {c ε δ : ℝ} {f : M ≃ₜ M} {m : ℕ} {T : Fin m → Set M}
    (hf : IsTwoSidedExpansiveWith c f) (hscale : IsSmaleBracketScale f ε δ) (h4ε : 4 * ε ≤ c)
    (hT_cover : (⋃ i, T i) = Set.univ) (hT_rect : ∀ i, IsMarkovRectangle f ε (T i))
    (hT_diam : ∀ i, ∀ ⦃x y : M⦄, x ∈ T i → y ∈ T i → dist x y < δ)
    {x y : M} (hsig : bowenSig f ε T x = bowenSig f ε T y) :
    bowenSig f ε T (localBracket f ε x y) = bowenSig f ε T x := by
  obtain ⟨hT_eq, hU_eq, hS_eq⟩ := bowenSig_eq_iff.mp hsig
  obtain ⟨i₀, hxi₀⟩ := mem_iUnion.mp (hT_cover.symm ▸ mem_univ x)
  have hyi₀ : y ∈ T i₀ := (hT_eq i₀).mp hxi₀
  set z : M := localBracket f ε x y
  have hzi₀ : z ∈ T i₀ := (hT_rect i₀ hxi₀ hyi₀).2
  have hzx_s : z ∈ localStableSet f ε x := hscale.mem_localStableSet (hT_diam i₀ hxi₀ hyi₀)
  have hzy_u : z ∈ localUnstableSet f ε y := hscale.mem_localUnstableSet (hT_diam i₀ hxi₀ hyi₀)
  have hzT : ∀ i, z ∈ T i ↔ x ∈ T i := fun i ↦ by
    refine ⟨fun hzi ↦ ?_, fun hxi ↦ (hT_rect i hxi ((hT_eq i).mp hxi)).2⟩
    have hxS : x ∈ sliceStableHit f ε T i₀ i := ⟨hxi₀, z, ⟨hzx_s, hzi₀⟩, hzi⟩
    have hyU : y ∈ sliceUnstableHit f ε T i₀ i := ⟨hyi₀, z, ⟨hzy_u, hzi₀⟩, hzi⟩
    exact mem_T_of_sliceHits hscale hT_rect hT_diam ((hU_eq i₀ i).mpr hyU) hxS
  rw [bowenSig_eq_iff]
  refine ⟨hzT, fun i k ↦ ?_, fun i k ↦ ?_⟩
  · refine ⟨fun ⟨hzi, u, ⟨huz, hui⟩, huk⟩ ↦ ?_, fun hxiU ↦ ?_⟩
    · have hxi : x ∈ T i := (hzT i).mp hzi
      have hyi : y ∈ T i := (hT_eq i).mp hxi
      have huy : u ∈ localUnstableSet f ε y :=
        mem_localUnstableSet_trans_of_isMarkovRectangle (hT_rect i) hf hscale h4ε (hT_diam i)
          hyi hzi hui hzy_u huz
      exact (hU_eq i k).mpr ⟨hyi, u, ⟨huy, hui⟩, huk⟩
    · have hzi : z ∈ T i := (hzT i).mpr hxiU.1
      have hyiU : y ∈ sliceUnstableHit f ε T i k := (hU_eq i k).mp hxiU
      obtain ⟨u, ⟨huy, hui⟩, huk⟩ := hyiU.2
      have huz : u ∈ localUnstableSet f ε z :=
        mem_localUnstableSet_trans_of_isMarkovRectangle (hT_rect i) hf hscale h4ε (hT_diam i)
          hzi hyiU.1 hui (mem_localUnstableSet_comm.mp hzy_u) huy
      exact ⟨hzi, u, ⟨huz, hui⟩, huk⟩
  · refine ⟨fun ⟨hzi, u, ⟨huz, hui⟩, huk⟩ ↦ ?_, fun hxiS ↦ ?_⟩
    · have hxi : x ∈ T i := (hzT i).mp hzi
      have hux : u ∈ localStableSet f ε x :=
        mem_localStableSet_trans_of_isMarkovRectangle (hT_rect i) hf hscale h4ε (hT_diam i)
          hxi hzi hui hzx_s huz
      exact ⟨hxi, u, ⟨hux, hui⟩, huk⟩
    · have hzi : z ∈ T i := (hzT i).mpr hxiS.1
      obtain ⟨u, ⟨hux, hui⟩, huk⟩ := hxiS.2
      have huz : u ∈ localStableSet f ε z :=
        mem_localStableSet_trans_of_isMarkovRectangle (hT_rect i) hf hscale h4ε (hT_diam i)
          hzi hxiS.1 hui (mem_localStableSet_comm.mp hzx_s) hux
      exact ⟨hzi, u, ⟨huz, hui⟩, huk⟩

private lemma isMarkovRectangle_bowenCell {c ε δ : ℝ} {f : M ≃ₜ M} {m : ℕ} {T : Fin m → Set M}
    (hf : IsTwoSidedExpansiveWith c f) (hscale : IsSmaleBracketScale f ε δ) (h4ε : 4 * ε ≤ c)
    (hT_closed : ∀ i, IsClosed (T i)) (hT_cover : (⋃ i, T i) = Set.univ)
    (hT_rect : ∀ i, IsMarkovRectangle f ε (T i))
    (hT_diam : ∀ i, ∀ ⦃x y : M⦄, x ∈ T i → y ∈ T i → dist x y < δ) (σ : BowenSig m) :
    IsMarkovRectangle f ε (bowenCell f ε T σ) := by
  intro x y hx hy
  obtain ⟨i₀, hxi₀⟩ := mem_iUnion.mp (hT_cover.symm ▸ mem_univ x)
  have hsig_xy : bowenSig f ε T x = bowenSig f ε T y := hx.2.trans hy.2.symm
  have hyi₀ : y ∈ T i₀ := ((bowenSig_eq_iff.mp hsig_xy).1 i₀).mp hxi₀
  set z : M := localBracket f ε x y
  have hzi₀ : z ∈ T i₀ := (hT_rect i₀ hxi₀ hyi₀).2
  have hsig_z : bowenSig f ε T z = σ := (bowenSig_localBracket_eq hf hscale h4ε hT_cover hT_rect
    hT_diam hsig_xy).trans hx.2
  refine ⟨(hT_rect i₀ hxi₀ hyi₀).1, ?_, hsig_z⟩
  have hzx_eq : localBracket f ε z x = x :=
    ((hT_rect i₀).localBracket_localBracket_left hf h4ε hxi₀ hyi₀ hxi₀).trans
      (hscale.localBracket_self x)
  have hyz_eq : localBracket f ε y z = y :=
    ((hT_rect i₀).localBracket_localBracket_right hf h4ε hyi₀ hxi₀ hyi₀).trans
      (hscale.localBracket_self y)
  have hcont₁ : ContinuousAt (fun w : M ↦ localBracket f ε w x) z :=
    ContinuousAt.comp (g := fun p : M × M ↦ localBracket f ε p.1 p.2) (f := fun w : M ↦ (w, x))
      (hscale.continuousAt_localBracket (hT_diam i₀ hzi₀ hxi₀))
      (continuous_id.prodMk continuous_const).continuousAt
  have hcont₂ : ContinuousAt (fun w : M ↦ localBracket f ε y w) z :=
    ContinuousAt.comp (g := fun p : M × M ↦ localBracket f ε p.1 p.2) (f := fun w : M ↦ (y, w))
      (hscale.continuousAt_localBracket (hT_diam i₀ hyi₀ hzi₀))
      (continuous_const.prodMk continuous_id).continuousAt
  have hopen := isOpen_bowenCell f ε hT_closed σ
  refine mem_bowenGoodSet_of_eventually_bowenSig_eq hT_closed ?_
  filter_upwards [hcont₁.preimage_mem_nhds (hzx_eq.symm ▸ hopen.mem_nhds hx),
    hcont₂.preimage_mem_nhds (hyz_eq.symm ▸ hopen.mem_nhds hy),
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (hT_diam i₀ hzi₀ hxi₀)),
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (hT_diam i₀ hzi₀ hyi₀))] with w hw₁ hw₂ hw₃ hw₄
  have hw₁_i₀ : localBracket f ε w x ∈ T i₀ :=
    ((bowenSig_eq_iff.mp (hw₁.2.trans hx.2.symm)).1 i₀).mpr hxi₀
  have hw₂_i₀ : localBracket f ε y w ∈ T i₀ :=
    ((bowenSig_eq_iff.mp (hw₂.2.trans hy.2.symm)).1 i₀).mpr hyi₀
  have hw_eq : w = localBracket f ε (localBracket f ε w x) (localBracket f ε y w) :=
    (hscale.eq_localBracket_iff (hT_diam i₀ hw₁_i₀ hw₂_i₀)).mpr
      ⟨mem_localStableSet_comm.mp (hscale.mem_localStableSet (Metric.mem_ball.mp hw₃)),
        mem_localUnstableSet_comm.mp
          (hscale.mem_localUnstableSet (dist_comm w y ▸ Metric.mem_ball.mp hw₄))⟩
  rw [hw_eq, bowenSig_localBracket_eq hf hscale h4ε hT_cover hT_rect hT_diam
    (hw₁.2.trans hw₂.2.symm), hw₁.2, hsig_z]

omit [CompactSpace M] in
private lemma bowenSig_apply_eq_of_mem_localStableSet {c ε δ : ℝ} {f : M ≃ₜ M} {m : ℕ}
    {T : Fin m → Set M} (hf : IsTwoSidedExpansiveWith c f) (hscale : IsSmaleBracketScale f ε δ)
    (h4ε : 4 * ε ≤ c) (hT_rect : ∀ i, IsMarkovRectangle f ε (T i))
    (hT_diam : ∀ i, ∀ ⦃x y : M⦄, x ∈ T i → y ∈ T i → dist x y < δ)
    (hT_fdist : ∀ i, ∀ ⦃x y : M⦄, x ∈ T i → y ∈ T i → dist (f x) (f y) ≤ ε)
    (hT_bwd : ∀ j, ∀ y ∈ T j, ∃ i, f.symm y ∈ T i ∧
      ⇑f.symm '' rectUnstableSlice f ε y (T j) ⊆ rectUnstableSlice f ε (f.symm y) (T i) ∧
      ⇑f '' rectStableSlice f ε (f.symm y) (T i) ⊆ rectStableSlice f ε y (T j))
    {x y : M} (hsig : bowenSig f ε T x = bowenSig f ε T y) (hyx : y ∈ localStableSet f ε x) :
    bowenSig f ε T (f y) = bowenSig f ε T (f x) := by
  have hT_imp : ∀ {a b : M}, bowenSig f ε T a = bowenSig f ε T b → b ∈ localStableSet f ε a →
      ∀ j, f a ∈ T j → f b ∈ T j := fun {a b} hab hba j hfa ↦ by
    obtain ⟨i, hi_mem, -, hfwd⟩ := hT_bwd j (f a) hfa
    rw [f.symm_apply_apply] at hi_mem hfwd
    have hbi : b ∈ T i := ((bowenSig_eq_iff.mp hab).1 i).mp hi_mem
    exact (hfwd ⟨b, ⟨hba, hbi⟩, rfl⟩).2
  have hT_iff : ∀ j, f y ∈ T j ↔ f x ∈ T j := fun j ↦
    ⟨hT_imp hsig.symm (mem_localStableSet_comm.mp hyx) j, hT_imp hsig hyx j⟩
  have hU_imp : ∀ {a b : M}, bowenSig f ε T a = bowenSig f ε T b → b ∈ localStableSet f ε a →
      ∀ j l, f a ∈ sliceUnstableHit f ε T j l → f b ∈ sliceUnstableHit f ε T j l :=
    fun {a b} hab hba j l ⟨hfa_j, u, ⟨hu_fa, hu_j⟩, hu_l⟩ ↦ by
      have hfb_j : f b ∈ T j := hT_imp hab hba j hfa_j
      obtain ⟨i, hai, hbwd_j, -⟩ := hT_bwd j (f a) hfa_j
      rw [f.symm_apply_apply] at hai hbwd_j
      have hbi : b ∈ T i := ((bowenSig_eq_iff.mp hab).1 i).mp hai
      set a' : M := f.symm u
      have ha'_slice : a' ∈ rectUnstableSlice f ε a (T i) := hbwd_j ⟨u, ⟨hu_fa, hu_j⟩, rfl⟩
      obtain ⟨k, ha'k, -, hfwd_k⟩ := hT_bwd l u hu_l
      have haU : a ∈ sliceUnstableHit f ε T i k := ⟨hai, a', ha'_slice, ha'k⟩
      have hbU : b ∈ sliceUnstableHit f ε T i k := ((bowenSig_eq_iff.mp hab).2.1 i k).mp haU
      obtain ⟨b', ⟨hb'b, hb'i⟩, hb'k⟩ := hbU.2
      set z' : M := localBracket f ε a' b'
      have hz'k : z' ∈ T k := (hT_rect k ha'k hb'k).2
      have hz'_s : z' ∈ localStableSet f ε a' := hscale.mem_localStableSet (hT_diam k ha'k hb'k)
      have hfz'_l : f z' ∈ rectStableSlice f ε u (T l) := by
        simpa only [f.apply_symm_apply] using hfwd_k ⟨z', ⟨hz'_s, hz'k⟩, rfl⟩
      have hz'i : z' ∈ T i := (hT_rect i ha'_slice.2 hb'i).2
      have hz'_ub' : z' ∈ localUnstableSet f ε b' :=
        hscale.mem_localUnstableSet (hT_diam i ha'_slice.2 hb'i)
      have hz'_ub : z' ∈ localUnstableSet f ε b :=
        mem_localUnstableSet_trans_of_isMarkovRectangle (hT_rect i) hf hscale h4ε (hT_diam i)
          hbi hb'i hz'i hb'b hz'_ub'
      have hfz'_ufb : f z' ∈ localUnstableSet f ε (f b) :=
        apply_mem_localUnstableSet_apply hz'_ub (hT_fdist i hbi hz'i)
      have hfz'_eq : f z' = localBracket f ε u (f b) :=
        (hscale.eq_localBracket_iff (hT_diam j hu_j hfb_j)).mpr ⟨hfz'_l.1, hfz'_ufb⟩
      have hfz'_j : f z' ∈ T j := hfz'_eq ▸ (hT_rect j hu_j hfb_j).2
      exact ⟨hfb_j, f z', ⟨hfz'_ufb, hfz'_j⟩, hfz'_l.2⟩
  rw [bowenSig_eq_iff]
  refine ⟨hT_iff, fun j l ↦
    ⟨hU_imp hsig.symm (mem_localStableSet_comm.mp hyx) j l, hU_imp hsig hyx j l⟩, fun j l ↦ ?_⟩
  have hfy_fx : f y ∈ localStableSet f ε (f x) := apply_mem_localStableSet_apply hyx
  refine ⟨fun ⟨hfyj, u, ⟨hufy, huj⟩, hul⟩ ↦ ?_, fun ⟨hfxj, u, ⟨hufx, huj⟩, hul⟩ ↦ ?_⟩
  · have hfxj : f x ∈ T j := (hT_iff j).mp hfyj
    exact ⟨hfxj, u, ⟨mem_localStableSet_trans_of_isMarkovRectangle (hT_rect j) hf hscale h4ε
      (hT_diam j) hfxj hfyj huj hfy_fx hufy, huj⟩, hul⟩
  · have hfyj : f y ∈ T j := (hT_iff j).mpr hfxj
    exact ⟨hfyj, u, ⟨mem_localStableSet_trans_of_isMarkovRectangle (hT_rect j) hf hscale h4ε
      (hT_diam j) hfyj hfxj huj (mem_localStableSet_comm.mp hfy_fx) hufx, huj⟩, hul⟩

private lemma apply_mem_bowenCell_of_mem_localStableSet {c ε δ : ℝ} {f : M ≃ₜ M} {m : ℕ}
    {T : Fin m → Set M} (hf : IsTwoSidedExpansiveWith c f) (hscale : IsSmaleBracketScale f ε δ)
    (h4ε : 4 * ε ≤ c) (hT_closed : ∀ i, IsClosed (T i)) (hT_cover : (⋃ i, T i) = Set.univ)
    (hT_rect : ∀ i, IsMarkovRectangle f ε (T i))
    (hT_diam : ∀ i, ∀ ⦃x y : M⦄, x ∈ T i → y ∈ T i → dist x y < δ)
    (hT_fdist : ∀ i, ∀ ⦃x y : M⦄, x ∈ T i → y ∈ T i → dist (f x) (f y) ≤ ε)
    (hT_bwd : ∀ j, ∀ y ∈ T j, ∃ i, f.symm y ∈ T i ∧
      ⇑f.symm '' rectUnstableSlice f ε y (T j) ⊆ rectUnstableSlice f ε (f.symm y) (T i) ∧
      ⇑f '' rectStableSlice f ε (f.symm y) (T i) ⊆ rectStableSlice f ε y (T j))
    {σ τ : BowenSig m} {x y : M} (hx : x ∈ bowenCell f ε T σ) (hfx : f x ∈ bowenCell f ε T τ)
    (hy : y ∈ bowenCell f ε T σ) (hyx : y ∈ localStableSet f ε x) :
    f y ∈ bowenCell f ε T τ := by
  have hsig_fy : bowenSig f ε T (f y) = τ :=
    (bowenSig_apply_eq_of_mem_localStableSet hf hscale h4ε hT_rect hT_diam hT_fdist hT_bwd
      (hx.2.trans hy.2.symm) hyx).trans hfx.2
  refine ⟨?_, hsig_fy⟩
  obtain ⟨i₀, hxi₀⟩ := mem_iUnion.mp (hT_cover.symm ▸ mem_univ x)
  obtain ⟨j₀, hfxj₀⟩ := mem_iUnion.mp (hT_cover.symm ▸ mem_univ (f x))
  have hfyj₀ : f y ∈ T j₀ := ((bowenSig_eq_iff.mp (hsig_fy.trans hfx.2.symm)).1 j₀).mpr hfxj₀
  have hfy_fx : f y ∈ localStableSet f ε (f x) := apply_mem_localStableSet_apply hyx
  have hbr_eq : localBracket f ε (f y) (f x) = f x :=
    hscale.localBracket_eq_left_of_mem_localStableSet (hT_diam j₀ hfxj₀ hfyj₀)
      (mem_localStableSet_comm.mp hfy_fx)
  have hopenσ := isOpen_bowenCell f ε hT_closed σ
  have hopenτ := isOpen_bowenCell f ε hT_closed τ
  have hcont_symm : ContinuousAt (⇑f.symm) (f y) := f.symm.continuous.continuousAt
  have hcont_br : ContinuousAt (fun w : M ↦ localBracket f ε w (f x)) (f y) :=
    ContinuousAt.comp (g := fun p : M × M ↦ localBracket f ε p.1 p.2) (f := fun w ↦ (w, f x))
      (hscale.continuousAt_localBracket (hT_diam j₀ hfyj₀ hfxj₀))
      (continuous_id.prodMk continuous_const).continuousAt
  have hcont_comp : ContinuousAt (fun w : M ↦ f.symm (localBracket f ε w (f x))) (f y) :=
    (f.symm.continuous.continuousAt).comp hcont_br
  refine mem_bowenGoodSet_of_eventually_bowenSig_eq hT_closed ?_
  filter_upwards [hcont_symm.preimage_mem_nhds
      (by simpa only [f.symm_apply_apply] using hopenσ.mem_nhds hy),
    hcont_br.preimage_mem_nhds (hbr_eq.symm ▸ hopenτ.mem_nhds hfx),
    hcont_comp.preimage_mem_nhds
      (by simpa only [hbr_eq, f.symm_apply_apply] using hopenσ.mem_nhds hx),
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (hT_diam j₀ hfyj₀ hfxj₀))]
    with w hw_symm hu_τ hu_σ hw_ball
  set u : M := localBracket f ε w (f x)
  have hu_sw : u ∈ localStableSet f ε w := hscale.mem_localStableSet (Metric.mem_ball.mp hw_ball)
  have hfw_i₀ : f.symm w ∈ T i₀ := ((bowenSig_eq_iff.mp (hw_symm.2.trans hx.2.symm)).1 i₀).mpr hxi₀
  have hfu_i₀ : f.symm u ∈ T i₀ := ((bowenSig_eq_iff.mp (hu_σ.2.trans hx.2.symm)).1 i₀).mpr hxi₀
  have hsw_su : f.symm w ∈ localStableSet f ε (f.symm u) :=
    symm_mem_localStableSet_symm (mem_localStableSet_comm.mp hu_sw)
      ((hT_diam i₀ hfu_i₀ hfw_i₀).le.trans hscale.delta_le)
  have hsig_w := bowenSig_apply_eq_of_mem_localStableSet hf hscale h4ε hT_rect hT_diam hT_fdist
    hT_bwd (hu_σ.2.trans hw_symm.2.symm) hsw_su
  rw [f.apply_symm_apply, f.apply_symm_apply, hu_τ.2] at hsig_w
  exact hsig_w.trans hsig_fy.symm

private lemma forward_markov_closure_bowenCell {c ε δ : ℝ} {f : M ≃ₜ M} {m : ℕ}
    {T : Fin m → Set M} (hf : IsTwoSidedExpansiveWith c f) (hscale : IsSmaleBracketScale f ε δ)
    (h4ε : 4 * ε ≤ c) (hT_closed : ∀ i, IsClosed (T i)) (hT_cover : (⋃ i, T i) = Set.univ)
    (hT_rect : ∀ i, IsMarkovRectangle f ε (T i))
    (hT_diam : ∀ i, ∀ ⦃x y : M⦄, x ∈ T i → y ∈ T i → dist x y < δ)
    (hT_fdist : ∀ i, ∀ ⦃x y : M⦄, x ∈ T i → y ∈ T i → dist (f x) (f y) ≤ ε)
    (hT_bwd : ∀ j, ∀ y ∈ T j, ∃ i, f.symm y ∈ T i ∧
      ⇑f.symm '' rectUnstableSlice f ε y (T j) ⊆ rectUnstableSlice f ε (f.symm y) (T i) ∧
      ⇑f '' rectStableSlice f ε (f.symm y) (T i) ⊆ rectStableSlice f ε y (T j))
    {σ τ : BowenSig m} {x : M}
    (hx : x ∈ interior (closure (bowenCell f ε T σ)) ∩
      ⇑f ⁻¹' interior (closure (bowenCell f ε T τ))) :
    ⇑f '' rectStableSlice f ε x (closure (bowenCell f ε T σ)) ⊆
      rectStableSlice f ε (f x) (closure (bowenCell f ε T τ)) := by
  rintro _ ⟨y, ⟨hyx, hy_cl⟩, rfl⟩
  refine ⟨apply_mem_localStableSet_apply hyx, ?_⟩
  have hopenσ := isOpen_bowenCell f ε hT_closed σ
  have hx_cl_inter : x ∈ closure (bowenCell f ε T σ ∩ ⇑f ⁻¹' bowenCell f ε T τ) := by
    rw [_root_.mem_closure_iff]
    intro V hV hxV
    let W := V ∩ interior (closure (bowenCell f ε T σ)) ∩
      ⇑f ⁻¹' interior (closure (bowenCell f ε T τ))
    have hW_open : IsOpen W :=
      (hV.inter isOpen_interior).inter (isOpen_interior.preimage f.continuous)
    have hxW : x ∈ W := ⟨⟨hxV, hx.1⟩, hx.2⟩
    obtain ⟨u, huW, huσ⟩ := _root_.mem_closure_iff.mp (interior_subset hx.1) W hW_open hxW
    have hfu_cl : f u ∈ closure (bowenCell f ε T τ) := interior_subset huW.2
    obtain ⟨_, ⟨v, ⟨hvW, hvσ⟩, rfl⟩, hfvτ⟩ := _root_.mem_closure_iff.mp hfu_cl
      (⇑f '' (W ∩ bowenCell f ε T σ)) (f.isOpenMap _ (hW_open.inter hopenσ)) ⟨u, ⟨huW, huσ⟩, rfl⟩
    exact ⟨v, hvW.1.1, hvσ, hfvτ⟩
  obtain ⟨xSeq, hxSeq_mem, hxSeq_tend⟩ := mem_closure_iff_seq_limit.mp hx_cl_inter
  obtain ⟨ySeq, hySeq_mem, hySeq_tend⟩ := mem_closure_iff_seq_limit.mp hy_cl
  obtain ⟨i₀, hx0_i₀⟩ := mem_iUnion.mp (hT_cover.symm ▸ mem_univ (xSeq 0))
  have hcell_sub : bowenCell f ε T σ ⊆ T i₀ := fun u hu ↦
    ((bowenSig_eq_iff.mp (hu.2.trans (hxSeq_mem 0).1.2.symm)).1 i₀).mpr hx0_i₀
  have hcl_sub : closure (bowenCell f ε T σ) ⊆ T i₀ := closure_minimal hcell_sub (hT_closed i₀)
  have hxy_dist : dist x y < δ := hT_diam i₀ (hcl_sub (interior_subset hx.1)) (hcl_sub hy_cl)
  have hbr_xy : localBracket f ε x y = y :=
    hscale.localBracket_eq_left_of_mem_localStableSet (dist_comm x y ▸ hxy_dist) hyx
  have hrect_cell := isMarkovRectangle_bowenCell hf hscale h4ε hT_closed hT_cover hT_rect hT_diam σ
  have hfw_mem : ∀ n : ℕ, f (localBracket f ε (xSeq n) (ySeq n)) ∈ bowenCell f ε T τ := fun n ↦
    apply_mem_bowenCell_of_mem_localStableSet hf hscale h4ε hT_closed hT_cover hT_rect hT_diam
      hT_fdist hT_bwd (hxSeq_mem n).1 (hxSeq_mem n).2
      (hrect_cell (hxSeq_mem n).1 (hySeq_mem n)).2
      (hscale.mem_localStableSet (hT_diam i₀ (hcell_sub (hxSeq_mem n).1) (hcell_sub (hySeq_mem n))))
  have hbr_tend : Tendsto (fun n ↦ localBracket f ε (xSeq n) (ySeq n)) atTop (nhds y) := by
    have ht := (hscale.continuousAt_localBracket hxy_dist).tendsto.comp
      (hxSeq_tend.prodMk_nhds hySeq_tend)
    rwa [hbr_xy] at ht
  exact mem_closure_of_tendsto (f.continuous.continuousAt.tendsto.comp hbr_tend)
    (Eventually.of_forall hfw_mem)

/-- **Bowen's discrete Markov partition subdivision**: given a compact two-sided `c`-expansive
homeomorphism `f : M ≃ₜ M`, a Smale bracket scale pair `(ε, δ)` with `4 * ε ≤ c`, and a finite
closed cover `T : Fin m → Set M` by `ε`-rectangles of strict diameter `< δ` with one-step image
diameters `≤ ε` and forward/backward proto-Markov slice inclusions, there exist `n : ℕ` and
`R : Fin n → Set M` forming a Markov partition `IsMarkovPartition f ε R` refining `T`. -/
theorem exists_isMarkovPartition_refining_cover {c ε δ : ℝ} {f : M ≃ₜ M} {m : ℕ}
    {T : Fin m → Set M} (hf : IsTwoSidedExpansiveWith c f) (hscale : IsSmaleBracketScale f ε δ)
    (h4ε : 4 * ε ≤ c) (hT_closed : ∀ i, IsClosed (T i)) (hT_cover : (⋃ i, T i) = Set.univ)
    (hT_rect : ∀ i, IsMarkovRectangle f ε (T i))
    (hT_diam : ∀ i, ∀ ⦃x y : M⦄, x ∈ T i → y ∈ T i → dist x y < δ)
    (hT_fdist : ∀ i, ∀ ⦃x y : M⦄, x ∈ T i → y ∈ T i →
      dist (f x) (f y) ≤ ε ∧ dist (f.symm x) (f.symm y) ≤ ε)
    (hT_fwd : ∀ i, ∀ x ∈ T i, ∃ j, f x ∈ T j ∧
      ⇑f '' rectStableSlice f ε x (T i) ⊆ rectStableSlice f ε (f x) (T j) ∧
      ⇑f.symm '' rectUnstableSlice f ε (f x) (T j) ⊆ rectUnstableSlice f ε x (T i))
    (hT_bwd : ∀ j, ∀ y ∈ T j, ∃ i, f.symm y ∈ T i ∧
      ⇑f.symm '' rectUnstableSlice f ε y (T j) ⊆ rectUnstableSlice f ε (f.symm y) (T i) ∧
      ⇑f '' rectStableSlice f ε (f.symm y) (T i) ⊆ rectStableSlice f ε y (T j)) :
    ∃ (n : ℕ) (R : Fin n → Set M), IsMarkovPartition f ε R ∧
      ∀ a : Fin n, ∃ i : Fin m, R a ⊆ T i := by
  classical
  let Active := {σ : BowenSig m // (bowenCell f ε T σ).Nonempty}
  let n : ℕ := Fintype.card Active
  let e : Fin n ≃ Active := (Fintype.equivFin Active).symm
  let R : Fin n → Set M := fun a ↦ closure (bowenCell f ε T (e a).1)
  have hsub_T : ∀ a : Fin n, ∃ i : Fin m, R a ⊆ T i := fun a ↦ by
    obtain ⟨x₀, hx₀⟩ := (e a).2
    obtain ⟨i₀, hxi₀⟩ := mem_iUnion.mp (hT_cover.symm ▸ mem_univ x₀)
    refine ⟨i₀, closure_minimal (fun u hu ↦ ?_) (hT_closed i₀)⟩
    exact ((bowenSig_eq_iff.mp (hu.2.trans hx₀.2.symm)).1 i₀).mpr hxi₀
  have hrect_R : ∀ a : Fin n, IsMarkovRectangle f ε (R a) := fun a x y hx hy ↦ by
    obtain ⟨i₀, hi₀⟩ := hsub_T a
    have hxy : dist x y < δ := hT_diam i₀ (hi₀ hx) (hi₀ hy)
    refine ⟨(hscale.2.2.1 hxy).exists, ?_⟩
    obtain ⟨xSeq, hxSeq, hx_tend⟩ := mem_closure_iff_seq_limit.mp hx
    obtain ⟨ySeq, hySeq, hy_tend⟩ := mem_closure_iff_seq_limit.mp hy
    have hrect_c := isMarkovRectangle_bowenCell hf hscale h4ε hT_closed hT_cover hT_rect hT_diam
      (e a).1
    exact mem_closure_of_tendsto
      ((hscale.continuousAt_localBracket hxy).tendsto.comp (hx_tend.prodMk_nhds hy_tend))
      (Eventually.of_forall fun k ↦ (hrect_c (hxSeq k) (hySeq k)).2)
  refine ⟨n, R, ⟨hscale.eps_pos, fun a ↦ ⟨(e a).2.mono subset_closure, isClosed_closure,
    closure_interior_closure_of_isOpen (isOpen_bowenCell f ε hT_closed (e a).1), hrect_R a⟩,
    ?_, ?_, fun a b x hx ↦ ?_⟩, hsub_T⟩
  · refine Subset.antisymm (subset_univ _) ?_
    have hunion_cell : (⋃ σ : BowenSig m, bowenCell f ε T σ) = bowenGoodSet f ε T := by
      ext x; simp only [mem_iUnion, bowenCell, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, hg, _⟩ ↦ hg, fun hg ↦ ⟨bowenSig f ε T x, hg, rfl⟩⟩
    have hunion_cl : (⋃ σ : BowenSig m, closure (bowenCell f ε T σ)) = Set.univ := by
      refine Subset.antisymm (subset_univ _) ?_
      rw [← (dense_bowenGoodSet f ε hT_closed).closure_eq, ← hunion_cell]
      exact closure_minimal (iUnion_mono fun _ ↦ subset_closure)
        (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure)
    rw [← hunion_cl]
    intro x hx
    obtain ⟨σ, hσ⟩ := mem_iUnion.mp hx
    have hne : (bowenCell f ε T σ).Nonempty := closure_nonempty_iff.mp ⟨x, hσ⟩
    refine mem_iUnion.mpr ⟨e.symm ⟨σ, hne⟩, ?_⟩
    simpa only [R, Equiv.apply_symm_apply] using hσ
  · intro a b hab
    refine disjoint_interior_closure_of_disjoint_isOpen (isOpen_bowenCell f ε hT_closed (e a).1)
      (disjoint_left.mpr fun x hxa hxb ↦ hab ?_)
    exact e.injective (Subtype.ext (hxa.2.symm.trans hxb.2))
  · refine ⟨forward_markov_closure_bowenCell hf hscale h4ε hT_closed hT_cover hT_rect hT_diam
      (fun i _ _ hx' hy' ↦ (hT_fdist i hx' hy').1) hT_bwd hx, ?_⟩
    have hT_bwd_symm : ∀ i, ∀ y ∈ T i, ∃ j, f.symm.symm y ∈ T j ∧
        ⇑f.symm.symm '' rectUnstableSlice f.symm ε y (T i) ⊆
          rectUnstableSlice f.symm ε (f.symm.symm y) (T j) ∧
        ⇑f.symm '' rectStableSlice f.symm ε (f.symm.symm y) (T j) ⊆
          rectStableSlice f.symm ε y (T i) := fun i y hy ↦ by
      obtain ⟨j, hfj, h1, h2⟩ := hT_fwd i y hy
      refine ⟨j, hfj, ?_, ?_⟩
      · simpa only [Homeomorph.symm_symm, rectUnstableSlice_eq_rectStableSlice_symm] using h1
      · simpa only [Homeomorph.symm_symm, rectUnstableSlice_eq_rectStableSlice_symm] using h2
    have hfx_symm :
        f x ∈ interior (closure (bowenCell f.symm ε T ((e b).1.1, (e b).1.2.2, (e b).1.2.1))) ∩
          ⇑f.symm ⁻¹'
            interior (closure (bowenCell f.symm ε T ((e a).1.1, (e a).1.2.2, (e a).1.2.1))) := by
      rw [bowenCell_symm_eq, bowenCell_symm_eq]
      exact ⟨hx.2, by simpa only [mem_preimage, f.symm_apply_apply] using hx.1⟩
    have hbwd := forward_markov_closure_bowenCell (isTwoSidedExpansiveWith_symm_iff.mpr hf)
      hscale.symm h4ε hT_closed hT_cover (fun i ↦ (hT_rect i).symm) hT_diam
      (fun i _ _ hx' hy' ↦ (hT_fdist i hx' hy').2) hT_bwd_symm hfx_symm
    rw [bowenCell_symm_eq, bowenCell_symm_eq, f.symm_apply_apply,
      ← rectUnstableSlice_eq_rectStableSlice_symm, ← rectUnstableSlice_eq_rectStableSlice_symm]
      at hbwd
    exact hbwd

end SignatureCells

end Dynamics
