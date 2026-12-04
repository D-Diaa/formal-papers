module

public import PaperLib.Combinatorics.TreeSet.DunwoodyChain

/-!
# Generation of Bounded Cut Subrings and Group-Invariant Tree Sets

This module establishes the bridge characterization at level $n = 1$, Dicks–Dunwoody generation
of the bounded-capacity cut subring $\mathcal{B}_n(Y)$ by `TreeSet.dunwoodyChain Y n` and of the
full cut Boolean ring $\mathcal{B}(Y)$ by `TreeSet.dunwoodyUnion Y`, and equivariance under
group actions by multigraph automorphisms.

## Main declarations

- **Bridge characterization and generation**: `TreeSet.not_crosses_of_cutCapacity_le_one`,
  `TreeSet.dunwoodyChain_one_eq_thinCutsOfCapacity_one`, `TreeSet.thinCutsOfCapacity_one_eq`,
  `TreeSet.dunwoodyChain_one_eq_bridgeCuts`, `TreeSet.generatesBoundedCuts_dunwoodyChain`,
  `TreeSet.generatesBooleanRing_dunwoodyUnion`.
- **Group-equivariant tree sets**: `TreeSet.image_smulCut_dunwoodyChain`,
  `TreeSet.image_smulCut_dunwoodyUnion`, `TreeSet.isUndirectedTreeSet_dunwoodyChain_smulCut`,
  `TreeSet.isUndirectedTreeSet_dunwoodyUnion_smulCut`.
-/

@[expose] public section

open scoped Graph symmDiff

namespace TreeSet

/-! ### 4. Bridge Characterization and Generation of $\mathcal{B}_n(Y)$ and $\mathcal{B}(Y)$ -/

section Generation
variable {α β : Type*}

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (h : x ≠ 0) : x = 1 :=
  (zmod_two_eq_zero_or_one x).resolve_left h

private lemma zmod2_mul_eq_one_iff {x y : ZMod 2} : x * y = 1 ↔ x = 1 ∧ y = 1 := by
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one y with rfl | rfl <;> decide

private lemma zmod2_eq_zero_of_one_eq_one_add {x : ZMod 2} (h : (1 : ZMod 2) = 1 + x) : x = 0 := by
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;> simp_all

private lemma not_crosses_of_cutCapacity_le_one_aux {Y : Graph α β} (hY : Y.Connected)
    {a b : V(Y) → ZMod 2} (ha : a ∈ booleanRing Y) (hb : b ∈ booleanRing Y)
    (hca : cutCapacity Y a ≤ 1) (hcb : cutCapacity Y b ≤ 1) (hab : Crosses a b)
    {e : β} {x y : V(Y)} (hxy : Y.IsLink e x.1 y.1) (hax : a x = 1) (hay : a y = 0)
    (hbx : b x = 0) (hby : b y = 0) : False := by
  obtain ⟨h1, h2, h3, h4⟩ := crosses_iff.mp hab
  obtain ⟨v11, hv11⟩ := cutSupport_nonempty_iff.mpr h1
  obtain ⟨v01, hv01⟩ := cutSupport_nonempty_iff.mpr h2
  obtain ⟨v00, hv00⟩ := cutSupport_nonempty_iff.mpr h4
  simp only [mem_cutSupport_iff, Pi.mul_apply, cutCompl_apply,
    zmod2_mul_eq_one_iff, sub_eq_iff_eq_add] at hv11 hv01 hv00
  have ha11 : a v11 = 1 := hv11.1
  have hb11 : b v11 = 1 := hv11.2
  have ha01 : a v01 = 0 := zmod2_eq_zero_of_one_eq_one_add hv01.1
  have hb01 : b v01 = 1 := hv01.2
  have ha00 : a v00 = 0 := zmod2_eq_zero_of_one_eq_one_add hv00.1
  have hb00 : b v00 = 0 := zmod2_eq_zero_of_one_eq_one_add hv00.2
  have hea : e ∈ cutCoboundary Y a :=
    (isLink_mem_cutCoboundary_iff hxy).mpr (by rw [hax, hay]; decide)
  have hsub_a : (cutCoboundary Y a).Subsingleton := (Set.ncard_le_one ha).mp hca
  have hsub_b : (cutCoboundary Y b).Subsingleton := (Set.ncard_le_one hb).mp hcb
  let c : V(Y) → ZMod 2 := a * b
  have hcB : c ∈ booleanRing Y := (booleanRing Y).mul_mem ha hb
  have hec_not : e ∉ cutCoboundary Y c := by
    rw [isLink_mem_cutCoboundary_iff hxy]
    simp [c, hbx, hby]
  have hc_sub_b : cutCoboundary Y c ⊆ cutCoboundary Y b := by
    intro f hf
    rcases cutCoboundary_mul_subset Y a b hf with hfa | hfb
    · exact False.elim (hec_not ((hsub_a hfa hea) ▸ hf))
    · exact hfb
  obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp (hY.reachable v11.2 v00.2)
  obtain ⟨f, -, hfc⟩ := exists_mem_edges_mem_cutCoboundary c p
    (by simp [c, ha11, hb11, ha00, hb00])
  have hfb : f ∈ cutCoboundary Y b := hc_sub_b hfc
  have hc_eq_b : cutCoboundary Y c = cutCoboundary Y b :=
    Set.Subset.antisymm hc_sub_b fun g hg ↦ (hsub_b hg hfb) ▸ hfc
  rcases eq_or_eq_cutCompl_of_cutCoboundary_eq hY hc_eq_b with hcb_eq | hcb_compl
  · have h01 := congr_fun hcb_eq v01
    simp [c, ha01, hb01] at h01
  · have h00 := congr_fun hcb_compl v00
    simp [c, ha00, hb00] at h00

/-- In a connected multigraph `Y`, no two cuts of capacity `≤ 1` cross. -/
theorem not_crosses_of_cutCapacity_le_one {Y : Graph α β} (hY : Y.Connected)
    {a b : V(Y) → ZMod 2} (ha : a ∈ booleanRing Y) (hb : b ∈ booleanRing Y)
    (hca : cutCapacity Y a ≤ 1) (hcb : cutCapacity Y b ≤ 1) : ¬ Crosses a b := by
  intro hab
  obtain ⟨h1, h2, h3, h4⟩ := crosses_iff.mp hab
  obtain ⟨v11, hv11⟩ := cutSupport_nonempty_iff.mpr h1
  obtain ⟨v01, hv01⟩ := cutSupport_nonempty_iff.mpr h2
  obtain ⟨v10, hv10⟩ := cutSupport_nonempty_iff.mpr h3
  obtain ⟨v00, hv00⟩ := cutSupport_nonempty_iff.mpr h4
  simp only [mem_cutSupport_iff, Pi.mul_apply, cutCompl_apply,
    zmod2_mul_eq_one_iff, sub_eq_iff_eq_add] at hv11 hv01 hv10 hv00
  have ha11 : a v11 = 1 := hv11.1
  have ha01 : a v01 = 0 := zmod2_eq_zero_of_one_eq_one_add hv01.1
  have ha10 : a v10 = 1 := hv10.1
  have ha00 : a v00 = 0 := zmod2_eq_zero_of_one_eq_one_add hv00.1
  obtain ⟨-, ⟨p1⟩⟩ := Graph.reachable_def.mp (hY.reachable v11.2 v00.2)
  obtain ⟨e1, -, he1⟩ := exists_mem_edges_mem_cutCoboundary a p1 (by rw [ha11, ha00]; decide)
  have hsub_a : (cutCoboundary Y a).Subsingleton := (Set.ncard_le_one ha).mp hca
  have hsub_b : (cutCoboundary Y b).Subsingleton := (Set.ncard_le_one hb).mp hcb
  obtain ⟨u, v, huv, hne_a⟩ := mem_cutCoboundary_iff.mp he1
  have ⟨x, y, hxy, hax, hay⟩ : ∃ x y : V(Y), Y.IsLink e1 x.1 y.1 ∧ a x = 1 ∧ a y = 0 := by
    rcases zmod_two_eq_zero_or_one (a u) with hu | hu <;>
      rcases zmod_two_eq_zero_or_one (a v) with hv | hv
    · exact False.elim (hne_a (hu.trans hv.symm))
    · exact ⟨v, u, huv.symm, hv, hu⟩
    · exact ⟨u, v, huv, hu, hv⟩
    · exact False.elim (hne_a (hu.trans hv.symm))
  by_cases hbe : b x = b y
  · rcases zmod_two_eq_zero_or_one (b x) with hbx | hbx
    · exact not_crosses_of_cutCapacity_le_one_aux hY ha hb hca hcb hab hxy hax hay hbx
        (hbe.symm.trans hbx)
    · have hcb_B : cutCompl b ∈ booleanRing Y := cutCompl_mem_booleanRing hb
      have hcb_cap : cutCapacity Y (cutCompl b) ≤ 1 := by simpa using hcb
      exact not_crosses_of_cutCapacity_le_one_aux hY ha hcb_B hca hcb_cap
        (crosses_cutCompl_right.mpr hab) hxy hax hay
        (by simp [hbx]) (by simp [← hbe, hbx])
  · have heb : e1 ∈ cutCoboundary Y b := (isLink_mem_cutCoboundary_iff hxy).mpr hbe
    have ha_eq_b : cutCoboundary Y a = cutCoboundary Y b :=
      Set.Subset.antisymm (fun g hg ↦ (hsub_a hg he1) ▸ heb)
        (fun g hg ↦ (hsub_b hg heb) ▸ he1)
    rcases eq_or_eq_cutCompl_of_cutCoboundary_eq hY ha_eq_b with rfl | rfl
    · exact not_crosses_self a hab
    · exact not_crosses_cutCompl_self b hab

/-- At `n = 1` on any connected multigraph `Y`, `dunwoodyChain Y 1` equals `thinCutsOfCapacity Y 1`,
which in turn equals `{s ∈ booleanRing Y | cutCapacity Y s = 1}`. -/
theorem dunwoodyChain_one_eq_thinCutsOfCapacity_one {Y : Graph α β} (hY : Y.Connected) :
    dunwoodyChain Y 1 = thinCutsOfCapacity Y 1 := by
  ext s
  rw [dunwoodyChain_succ, dunwoodyChain_zero, Set.empty_union, Set.mem_ofPred_eq]
  have hD_eq :
      {t ∈ thinCutsOfCapacity Y 1 | crossingCount t ∅ = 0} = thinCutsOfCapacity Y 1 := by
    ext t; simp [crossingCount_def]
  rw [hD_eq]
  refine ⟨fun hs ↦ hs.1, fun hs ↦ ?_⟩
  obtain ⟨u, v, huv⟩ := hs.2.1
  refine ⟨hs, u, v, huv, fun t ht _ ↦ ?_⟩
  have hemp : {r ∈ thinCutsOfCapacity Y 1 | Crosses s r} = ∅ := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hr
    exact not_crosses_of_cutCapacity_le_one hY hs.1 hr.1 (le_of_eq hs.2.2) (le_of_eq hr.2.2)
  rw [crossingCount_def, hemp, Set.ncard_empty]
  exact Nat.zero_le _

/-- Every cut in `booleanRing Y` of capacity `1` on a connected multigraph `Y` belongs to
`thinCutsOfCapacity Y 1`. -/
theorem thinCutsOfCapacity_one_eq {Y : Graph α β} (hY : Y.Connected) :
    thinCutsOfCapacity Y 1 = {s ∈ booleanRing Y | cutCapacity Y s = 1} := by
  ext s
  simp only [mem_thinCutsOfCapacity_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hsB, _, hcap⟩ ↦ ⟨hsB, hcap⟩, fun ⟨hsB, hcap⟩ ↦ ⟨hsB, ?_, hcap⟩⟩
  have hnc : ¬ IsConstantCut s := by
    rw [← cutCapacity_eq_zero_iff_isConstantCut hY hsB]; omega
  obtain ⟨u, v, huv⟩ := not_isConstantCut_iff_exists_ne.mp hnc
  refine ⟨Sum.inl u, Sum.inl v, separates_inl_inl_iff.mpr ⟨hsB, huv⟩, fun t ht ↦ ?_⟩
  have hpos := ht.isGraphCut.cutCapacity_pos hY
  omega

/-- **Bridge characterization of $E_1$**: on a connected multigraph `Y`, `dunwoodyChain Y 1`
consists precisely of the cuts whose edge coboundary is a singleton bridge `{e}` of `Y`. -/
theorem dunwoodyChain_one_eq_bridgeCuts {Y : Graph α β} (hY : Y.Connected) :
    dunwoodyChain Y 1 =
      {s : V(Y) → ZMod 2 | ∃ e : β, Y.IsBridge e ∧ cutCoboundary Y s = {e}} := by
  rw [dunwoodyChain_one_eq_thinCutsOfCapacity_one hY, thinCutsOfCapacity_one_eq hY]
  ext s
  simp only [Set.mem_ofPred_eq, mem_booleanRing_iff, cutCapacity_def]
  refine ⟨fun ⟨_, hcard⟩ ↦ ?_, ?_⟩
  · obtain ⟨e, he⟩ := Set.ncard_eq_one.mp hcard
    refine ⟨e, Graph.isEdgeCut_iff.mpr ⟨vertexSupport Y s, ?_⟩, he⟩
    rw [← cutCoboundary_def, he]
  · rintro ⟨e, _, he⟩
    rw [he]
    exact ⟨Set.finite_singleton e, Set.ncard_singleton e⟩

private lemma exists_cutLe_minimal {V : Type*} {S : Set (V → ZMod 2)}
    (hfin : S.Finite) (hne : S.Nonempty) :
    ∃ m ∈ S, ∀ x ∈ S, CutLe x m → x = m := by
  induction S, hfin using Set.Finite.induction_on with
  | empty => exact False.elim (Set.not_nonempty_empty hne)
  | @insert a S _ _ ih =>
    by_cases hS_ne : S.Nonempty
    · obtain ⟨m₀, hm₀S, hm₀⟩ := ih hS_ne
      by_cases hle : CutLe a m₀
      · refine ⟨a, Set.mem_insert a S, fun x hx hxa ↦ ?_⟩
        rcases Set.mem_insert_iff.mp hx with rfl | hxS
        · rfl
        · exact CutLe.antisymm hxa ((hm₀ x hxS (hxa.trans hle)) ▸ hle)
      · refine ⟨m₀, Set.mem_insert_of_mem a hm₀S, fun x hx hxm₀ ↦ ?_⟩
        rcases Set.mem_insert_iff.mp hx with rfl | hxS
        · exact False.elim (hle hxm₀)
        · exact hm₀ x hxS hxm₀
    · rw [Set.not_nonempty_iff_eq_empty] at hS_ne; subst hS_ne
      exact ⟨a, Set.mem_insert a ∅, fun x hx _ ↦ by simpa using hx⟩

private lemma exists_mem_generator_ne_of_mem_closure {V : Type*} {E : Set (V → ZMod 2)}
    {t : V → ZMod 2} (ht : t ∈ Subring.closure E) {x y : V} (hxy : t x ≠ t y) :
    ∃ c ∈ E, c x ≠ c y := by
  by_contra hall; push Not at hall
  revert hxy
  induction ht using Subring.closure_induction with
  | mem c hc => exact fun h ↦ absurd (hall c hc) h
  | one => exact fun h ↦ absurd rfl h
  | zero => exact fun h ↦ absurd rfl h
  | add a b _ _ ih1 ih2 =>
    intro h; by_cases ha : a x = a y <;> by_cases hb : b x = b y <;> simp_all
  | neg a _ ih => intro h; by_cases ha : a x = a y <;> simp_all
  | mul a b _ _ ih1 ih2 =>
    intro h; by_cases ha : a x = a y <;> by_cases hb : b x = b y <;> simp_all

private lemma cut_add_opposite_corners {V : Type*} (s c : V → ZMod 2) :
    s * c + cutCompl s * cutCompl c + cutCompl c = s := by
  ext v
  simp only [Pi.add_apply, Pi.mul_apply, cutCompl_apply]
  rcases zmod_two_eq_zero_or_one (s v) with hs | hs <;>
    rcases zmod_two_eq_zero_or_one (c v) with hc | hc <;>
    · rw [hs, hc]; decide

private lemma crossingCount_mul_lt_of_isNested {V : Type*} {D : Set (V → ZMod 2)}
    (hD_nested : ∀ a ∈ D, ∀ b ∈ D, IsNested a b)
    {s c : V → ZMod 2} (hfin : {r ∈ D | Crosses s r}.Finite)
    (hcD : c ∈ D) (hsc : Crosses s c) :
    crossingCount (s * c) D < crossingCount s D := by
  have hsub : {r ∈ D | Crosses (s * c) r} ⊂ {r ∈ D | Crosses s r} := by
    rw [Set.ssubset_iff_subset_ne]
    refine ⟨fun r ⟨hrD, hcr⟩ ↦ ⟨hrD, ?_⟩, fun heq ↦ ?_⟩
    · by_contra hns
      have hnc : ¬ Crosses c r := fun hcr' ↦
        (not_isNested_iff_crosses.mpr hcr') (hD_nested c hcD r hrD)
      exact not_crosses_inter_of_not_cross hsc hns hnc hcr
    · have hc_mem : c ∈ {r ∈ D | Crosses s r} := ⟨hcD, hsc⟩
      rw [← heq] at hc_mem
      exact not_crosses_mul_right_self s c hc_mem.2
  exact Set.ncard_lt_ncard hsub hfin

private lemma crossingCount_mul_lt_of_mem_dunwoodyChain {Y : Graph α β} (hY : Y.Connected)
    (k : ℕ) {s c : V(Y) → ZMod 2} (hsB : s ∈ booleanRing Y) (hcE : c ∈ dunwoodyChain Y k)
    (hsc : Crosses s c) :
    crossingCount (s * c) (dunwoodyChain Y k) < crossingCount s (dunwoodyChain Y k) :=
  crossingCount_mul_lt_of_isNested (isNested_dunwoodyChain hY k)
    (finite_crosses_of_subset_tightCuts_le hY hsB (dunwoodyChain_subset_tightCuts_le hY k))
    hcE hsc

private lemma exists_cutLe_maximal {V : Type*} {S : Set (V → ZMod 2)}
    (hfin : S.Finite) (hne : S.Nonempty) :
    ∃ m ∈ S, ∀ x ∈ S, CutLe m x → x = m := by
  obtain ⟨cm, ⟨m, hmS, rfl⟩, hcm⟩ :=
    exists_cutLe_minimal (hfin.image cutCompl) (hne.image cutCompl)
  refine ⟨m, hmS, fun x hx hmx ↦ ?_⟩
  have h := hcm (cutCompl x) ⟨x, hx, rfl⟩ hmx.cutCompl
  simpa only [cutCompl_cutCompl] using congr_arg cutCompl h

private lemma exists_sum_disjoint_of_finite {Y : Graph α β} {E : Set (V(Y) → ZMod 2)}
    (hEB : E ⊆ booleanRing Y) {s : V(Y) → ZMod 2} {S : Set (V(Y) → ZMod 2)}
    (hfin : S.Finite) (hsub : S ⊆ {m ∈ E | CutLe m s})
    (hdisj : ∀ m₁ ∈ S, ∀ m₂ ∈ S, m₁ ≠ m₂ → ∀ v : V(Y), m₁ v = 1 → m₂ v = 0) :
    ∃ q ∈ Subring.closure E, q ∈ booleanRing Y ∧ CutLe q s ∧
      (∀ m ∈ S, ∀ v : V(Y), m v = 1 → q v = 1) ∧
      (∀ v : V(Y), q v = 1 → ∃ m ∈ S, m v = 1) := by
  induction S, hfin using Set.Finite.induction_on with
  | empty =>
    exact ⟨0, (Subring.closure E).zero_mem, (booleanRing Y).zero_mem,
      cutLe_iff_forall.mpr fun _ h ↦ by simp at h, fun _ h ↦ h.elim, fun _ h ↦ by simp at h⟩
  | @insert m S hm_not _ ih =>
    have hm_mem := hsub (Set.mem_insert m S)
    obtain ⟨q, hqR, hqB, hqs, hq_all, hq_ex⟩ := ih
      (fun x hx ↦ hsub (Set.mem_insert_of_mem m hx))
      (fun x hx y hy hne v hv ↦
        hdisj x (Set.mem_insert_of_mem m hx) y (Set.mem_insert_of_mem m hy) hne v hv)
    have hmq_disj : ∀ v : V(Y), m v = 1 → q v = 0 := by
      intro v hmv
      by_contra hqv
      obtain ⟨x, hxS, hxv⟩ := hq_ex v (zmod2_eq_one_of_ne_zero hqv)
      have := hdisj m (Set.mem_insert m S) x (Set.mem_insert_of_mem m hxS)
        (fun h ↦ hm_not (h ▸ hxS)) v hmv
      simp [hxv] at this
    refine ⟨m + q, (Subring.closure E).add_mem (Subring.subset_closure hm_mem.1) hqR,
      (booleanRing Y).add_mem (hEB hm_mem.1) hqB, ?_, ?_, ?_⟩
    · rw [cutLe_iff_forall]; intro v hv
      simp only [Pi.add_apply] at hv
      rcases zmod_two_eq_zero_or_one (m v) with hmv | hmv
      · rw [hmv, zero_add] at hv; exact cutLe_iff_forall.mp hqs v hv
      · exact cutLe_iff_forall.mp hm_mem.2 v hmv
    · intro x hx v hxv
      simp only [Pi.add_apply]
      rcases Set.mem_insert_iff.mp hx with rfl | hxS
      · rw [hxv, hmq_disj v hxv, add_zero]
      · have hmv0 : m v = 0 := (zmod_two_eq_zero_or_one (m v)).resolve_right fun h ↦ by
          have := hmq_disj v h; rw [hq_all x hxS v hxv] at this; exact absurd this (by decide)
        rw [hmv0, zero_add, hq_all x hxS v hxv]
    · intro v hv
      simp only [Pi.add_apply] at hv
      rcases zmod_two_eq_zero_or_one (m v) with hmv | hmv
      · rw [hmv, zero_add] at hv
        obtain ⟨x, hxS, hxv⟩ := hq_ex v hv
        exact ⟨x, Set.mem_insert_of_mem m hxS, hxv⟩
      · exact ⟨m, Set.mem_insert m S, hmv⟩

private lemma vertexSupport_subset_of_cutLe {Y : Graph α β} {a b : V(Y) → ZMod 2}
    (hab : CutLe a b) : vertexSupport Y a ⊆ vertexSupport Y b := fun _ hx ↦
  let ⟨hxV, hxa⟩ := mem_vertexSupport_iff.mp hx
  mem_vertexSupport_iff.mpr ⟨hxV, cutLe_iff_forall.mp hab _ hxa⟩

private lemma exists_dunwoodyChain_sep_endpoints {Y : Graph α β} (hY : Y.Connected) (k : ℕ)
    (hgen_k : Subring.closure (dunwoodyChain Y k) = boundedBooleanRing Y k)
    {s : V(Y) → ZMod 2} (hsB : s ∈ booleanRing Y) (hcap : cutCapacity Y s = k + 1)
    (hnest : ∀ d ∈ dunwoodyChain Y (k + 1), IsNested s d)
    {u v : V(Y) ⊕ Omega Y} (hsu : extendedEval Y s hsB u = 0)
    (hsv : extendedEval Y s hsB v = 1) :
    ∃ d ∈ dunwoodyChain Y (k + 1), ∃ hdB : d ∈ booleanRing Y,
      extendedEval Y d hdB u = 0 ∧ extendedEval Y d hdB v = 1 := by
  classical
  let E := dunwoodyChain Y (k + 1)
  have hEB : E ⊆ booleanRing Y := fun _ hd ↦ (dunwoodyChain_subset_thinCuts Y (k + 1) hd).1
  have horient : ∀ d ∈ E, ∀ hdB : d ∈ booleanRing Y,
      extendedEval Y d hdB u ≠ extendedEval Y d hdB v →
      ∃ d' ∈ E, ∃ hd'B : d' ∈ booleanRing Y,
        extendedEval Y d' hd'B u = 0 ∧ extendedEval Y d' hd'B v = 1 := by
    intro d hdE hdB hdne
    rcases zmod_two_eq_zero_or_one (extendedEval Y d hdB u) with hdu | hdu
    · exact ⟨d, hdE, hdB, hdu, zmod2_eq_one_of_ne_zero fun h ↦ hdne (hdu.trans h.symm)⟩
    · refine ⟨cutCompl d, cutCompl_mem_dunwoodyChain_iff.mpr hdE,
        cutCompl_mem_booleanRing hdB, by simp [extendedEval_cutCompl, cutCompl_apply, hdu], ?_⟩
      have hdv : extendedEval Y d hdB v = 0 :=
        (zmod_two_eq_zero_or_one _).resolve_right fun h ↦ hdne (hdu.trans h.symm)
      simp [extendedEval_cutCompl, cutCompl_apply, hdv]
  by_cases hprev : ∃ d ∈ dunwoodyChain Y k, ∃ hdB : d ∈ booleanRing Y,
      extendedEval Y d hdB u ≠ extendedEval Y d hdB v
  · obtain ⟨d, hdEk, hdB, hdne⟩ := hprev
    exact horient d (dunwoodyChain_mono (Nat.le_succ k) hdEk) hdB hdne
  · push Not at hprev
    have hbound_k : ∀ t ∈ Subring.closure (dunwoodyChain Y k), ∀ htB : t ∈ booleanRing Y,
        extendedEval Y t htB u = extendedEval Y t htB v := by
      intro t ht
      induction ht using Subring.closure_induction with
      | mem d hd => exact fun hdB ↦ hprev d hd hdB
      | one => intro _; simp
      | zero => intro _; simp
      | add a b ha hb iha ihb =>
        have haB : a ∈ booleanRing Y := boundedBooleanRing_le_booleanRing Y k (hgen_k ▸ ha)
        have hbB : b ∈ booleanRing Y := boundedBooleanRing_le_booleanRing Y k (hgen_k ▸ hb)
        intro habB
        rw [extendedEval_add haB hbB habB, Pi.add_apply, Pi.add_apply, iha haB, ihb hbB]
      | neg a ha iha =>
        have haB : a ∈ booleanRing Y := boundedBooleanRing_le_booleanRing Y k (hgen_k ▸ ha)
        intro hnaB
        have heq : -a = a := by ext w; simp [CharTwo.neg_eq]
        have h1 : extendedEval Y (-a) hnaB = extendedEval Y a haB := by congr 1
        rw [h1]; exact iha haB
      | mul a b ha hb iha ihb =>
        have haB : a ∈ booleanRing Y := boundedBooleanRing_le_booleanRing Y k (hgen_k ▸ ha)
        have hbB : b ∈ booleanRing Y := boundedBooleanRing_le_booleanRing Y k (hgen_k ▸ hb)
        intro habB
        rw [extendedEval_mul haB hbB habB, Pi.mul_apply, Pi.mul_apply, iha haB, ihb hbB]
    have hs_thin : IsThinFor Y s u v := by
      refine ⟨(separates_iff_of_mem_booleanRing hsB).mpr (by rw [hsu, hsv]; decide), fun t ht ↦ ?_⟩
      obtain ⟨htB, htne⟩ := separates_iff.mp ht
      by_contra hlt
      exact htne (hbound_k t (hgen_k ▸ subset_boundedBooleanRing Y k ⟨htB, by omega⟩) htB)
    let D := {t ∈ thinCutsOfCapacity Y (k + 1) | crossingCount t (dunwoodyChain Y k) = 0}
    have hs_ck : crossingCount s (dunwoodyChain Y k) = 0 := by
      refine (Set.ncard_eq_zero (finite_crosses_of_subset_tightCuts_le hY hsB
        (dunwoodyChain_subset_tightCuts_le hY k))).mpr ?_
      ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro heEk hcr
      exact (not_isNested_iff_crosses.mpr hcr) (hnest e (dunwoodyChain_mono (Nat.le_succ k) heEk))
    have hsD : s ∈ D := ⟨⟨hsB, ⟨u, v, hs_thin⟩, hcap⟩, hs_ck⟩
    let Q : ℕ → Prop := fun μ ↦ ∃ t ∈ D, IsThinFor Y t u v ∧ crossingCount t D = μ
    have hexQ : ∃ μ, Q μ := ⟨crossingCount s D, s, hsD, hs_thin, rfl⟩
    obtain ⟨t₀, ht₀D, ht₀_thin, ht₀_μ⟩ := Nat.find_spec hexQ
    have ht₀E : t₀ ∈ E := Or.inr ⟨ht₀D, u, v, ht₀_thin, fun r hrD hr_thin ↦ by
      rw [ht₀_μ]; exact Nat.find_min' hexQ ⟨r, hrD, hr_thin, rfl⟩⟩
    exact horient t₀ ht₀E (hEB ht₀E)
      ((separates_iff_of_mem_booleanRing (hEB ht₀E)).mp ht₀_thin.separates)

private lemma not_W_below_and_W_above {Y : Graph α β} (hY : Y.Connected) (k : ℕ)
    (hgen_k : Subring.closure (dunwoodyChain Y k) = boundedBooleanRing Y k)
    {s : V(Y) → ZMod 2} (hsB : s ∈ booleanRing Y) (hcap : cutCapacity Y s = k + 1)
    (hnest : ∀ d ∈ dunwoodyChain Y (k + 1), IsNested s d) :
    {x : V(Y) | s x = 1 ∧ ∀ d ∈ dunwoodyChain Y (k + 1), CutLe d s → d x = 0} = ∅ ∨
      {y : V(Y) | s y = 0 ∧ ∀ d ∈ dunwoodyChain Y (k + 1), CutLe s d → d y = 1} = ∅ := by
  by_contra hboth; push Not at hboth
  obtain ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ := hboth
  obtain ⟨d, hdE, _, hdy₀, hdx₀⟩ := exists_dunwoodyChain_sep_endpoints hY k hgen_k hsB hcap hnest
    (u := Sum.inl y₀) (v := Sum.inl x₀) hy₀.1 hx₀.1
  simp only [extendedEval_inl] at hdy₀ hdx₀
  rcases hnest d hdE with h1 | h2 | h3 | h4
  · have := cutLe_iff_forall.mp h1 x₀ hx₀.1; simp [cutCompl_apply, hdx₀] at this
  · have := hx₀.2 d hdE h2; simp [hdx₀] at this
  · have := hy₀.2 d hdE h3; simp [hdy₀] at this
  · have := cutLe_iff_forall.mp h4 y₀ (by simp [cutCompl_apply, hy₀.1]); simp [hdy₀] at this

private lemma connected_induce_vertexSupport_of_notMem_closure {Y : Graph α β} (hY : Y.Connected)
    (k : ℕ) (h_lt : ∀ r ∈ booleanRing Y, cutCapacity Y r ≤ k →
      r ∈ Subring.closure (dunwoodyChain Y (k + 1)))
    {s : V(Y) → ZMod 2} (hsB : s ∈ booleanRing Y) (hcap : cutCapacity Y s = k + 1)
    (hsR : s ∉ Subring.closure (dunwoodyChain Y (k + 1))) :
    (Y.induce (vertexSupport Y s)).Connected := by
  have hnc : ¬ IsConstantCut s := by rw [← cutCapacity_eq_zero_iff_isConstantCut hY hsB]; omega
  obtain ⟨hs0, hs1⟩ := not_isConstantCut_iff.mp hnc
  set S := vertexSupport Y s
  have hSV : S ⊆ V(Y) := vertexSupport_subset_vertexSet Y s
  have hSne : S.Nonempty := vertexSupport_nonempty_iff.mpr hs0
  have hScne : (V(Y) \ S).Nonempty := by
    rw [vertexSet_diff_vertexSupport]
    exact vertexSupport_nonempty_iff.mpr (cutCompl_eq_zero_iff.not.mpr hs1)
  obtain ⟨w₀, hw₀V, hw₀S⟩ := hScne
  refine Graph.connected_iff_forall_reachable.mpr ⟨hSne, fun x y hx hy ↦ ?_⟩
  by_contra hxy
  set T : Set α := {z | (Y.induce S).Reachable x z}
  set T' : Set α := S \ T
  have hTS : T ⊆ S := fun _ hz ↦ hz.right_mem
  have hT_emp : (Y.induce S).edgeCut T = ∅ := Graph.edgeCut_setOf_reachable (Y.induce S) x
  have hT'_emp : (Y.induce S).edgeCut T' = ∅ := by
    have h := Graph.edgeCut_vertexSet_diff (G := Y.induce S) (S := T)
    rwa [Graph.vertexSet_induce, hT_emp] at h
  let t₁ : V(Y) → ZMod 2 := cutOfSet {z : V(Y) | z.1 ∈ T}
  let t₂ : V(Y) → ZMod 2 := cutOfSet {z : V(Y) | z.1 ∈ T'}
  have hsupp₁ : vertexSupport Y t₁ = T := by
    ext z; rw [mem_vertexSupport_iff]
    exact ⟨fun ⟨_, hz⟩ ↦ cutOfSet_apply_eq_one_iff.mp hz,
      fun hz ↦ ⟨hSV (hTS hz), cutOfSet_apply_of_mem hz⟩⟩
  have hsupp₂ : vertexSupport Y t₂ = T' := by
    ext z; rw [mem_vertexSupport_iff]
    exact ⟨fun ⟨_, hz⟩ ↦ cutOfSet_apply_eq_one_iff.mp hz,
      fun hz ↦ ⟨hSV hz.1, cutOfSet_apply_of_mem hz⟩⟩
  have hsum : t₁ + t₂ = s := by
    ext z; by_cases hzS : z.1 ∈ S
    · have hsz : s z = 1 := (coe_mem_vertexSupport_iff z).mp hzS
      by_cases hzT : z.1 ∈ T
      · have hzT' : z.1 ∉ T' := fun h ↦ h.2 hzT; simp [t₁, t₂, hzT, hzT', hsz]
      · have hzT' : z.1 ∈ T' := ⟨hzS, hzT⟩; simp [t₁, t₂, hzT, hzT', hsz]
    · have hsz : s z = 0 := (coe_notMem_vertexSupport_iff z).mp hzS
      have hzT : z.1 ∉ T := fun h ↦ hzS (hTS h)
      have hzT' : z.1 ∉ T' := fun h ↦ hzS h.1; simp [t₁, t₂, hzT, hzT', hsz]
  have hsub₁ : cutCoboundary Y t₁ ⊆ cutCoboundary Y s := by
    rw [cutCoboundary_def, cutCoboundary_def, hsupp₁]
    exact Graph.edgeCut_subset_edgeCut_of_edgeCut_induce_eq_empty hTS hT_emp
  have hsub₂ : cutCoboundary Y t₂ ⊆ cutCoboundary Y s := by
    rw [cutCoboundary_def, cutCoboundary_def, hsupp₂]
    exact Graph.edgeCut_subset_edgeCut_of_edgeCut_induce_eq_empty Set.sdiff_subset hT'_emp
  have hs_fin := mem_booleanRing_iff.mp hsB
  have ht₁_fin := hs_fin.subset hsub₁
  have ht₂_fin := hs_fin.subset hsub₂
  have hsymm : cutCoboundary Y t₁ ∆ cutCoboundary Y t₂ = cutCoboundary Y s := by
    rw [← cutCoboundary_add, hsum]
  have hdisj : Disjoint (cutCoboundary Y t₁) (cutCoboundary Y t₂) :=
    Set.disjoint_left.mpr fun e he₁ he₂ ↦ by
      have hes := hsub₁ he₁; rw [← hsymm, Set.mem_symmDiff] at hes
      exact hes.elim (fun h ↦ h.2 he₂) (fun h ↦ h.2 he₁)
  have hunion : cutCoboundary Y t₁ ∪ cutCoboundary Y t₂ = cutCoboundary Y s :=
    Set.Subset.antisymm (Set.union_subset hsub₁ hsub₂) fun e he ↦ by
      rw [← hsymm, Set.mem_symmDiff] at he
      exact he.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hcap_sum : cutCapacity Y t₁ + cutCapacity Y t₂ = k + 1 := by
    rw [cutCapacity_def, cutCapacity_def, ← Set.ncard_union_eq hdisj ht₁_fin ht₂_fin, hunion]
    exact hcap
  have hpos₁ : 0 < cutCapacity Y t₁ := by
    rw [cutCapacity_def, Set.ncard_pos ht₁_fin, cutCoboundary_def, hsupp₁]
    exact (hY.reachable (hSV hx) hw₀V).edgeCut_nonempty (Graph.Reachable.refl hx)
      fun hwT ↦ hw₀S (hTS hwT)
  have hpos₂ : 0 < cutCapacity Y t₂ := by
    rw [cutCapacity_def, Set.ncard_pos ht₂_fin, cutCoboundary_def, hsupp₂]
    exact (hY.reachable (hSV hy) hw₀V).edgeCut_nonempty ⟨hy, hxy⟩ fun hwT' ↦ hw₀S hwT'.1
  exact hsR (hsum ▸ (Subring.closure _).add_mem
    (h_lt t₁ (mem_booleanRing_iff.mpr ht₁_fin) (by omega))
    (h_lt t₂ (mem_booleanRing_iff.mpr ht₂_fin) (by omega)))

private lemma walk_support_adj {α β : Type*} {G : Graph α β} {x y : α} (p : G.Walk x y) :
    ∀ i (hi : i + 1 < p.support.length), G.Adj p.support[i] p.support[i + 1] := by
  induction p with
  | nil => intro i hi; simp at hi
  | @cons x y z e h q ih =>
    intro i hi; cases i with
    | zero =>
      have h0 : q.support[0]'(List.length_pos_of_ne_nil q.support_ne_nil) = y := by
        have := q.head_support; rwa [List.head_eq_getElem] at this
      simp only [Graph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ, h0]
      exact ⟨e, h⟩
    | succ j =>
      simp only [Graph.Walk.support_cons, List.getElem_cons_succ]
      exact ih j (by simpa [Graph.Walk.support_cons] using hi)

private def RelWalkN {M : Type*} (R : M → M → Prop) : ℕ → M → M → Prop
  | 0, a, b => a = b
  | n + 1, a, b => ∃ c, R a c ∧ RelWalkN R n c b

private lemma relWalkN_trans {M : Type*} {R : M → M → Prop} :
    ∀ {m n : ℕ} {a b c : M}, RelWalkN R m a b → RelWalkN R n b c → RelWalkN R (m + n) a c
  | 0, _, _, _, _, rfl, hbc => by simpa using hbc
  | m + 1, n, a, b, c, ⟨x, hax, hxb⟩, hbc => by
    rw [Nat.succ_add]; exact ⟨x, hax, relWalkN_trans hxb hbc⟩

private lemma relWalkN_split {M : Type*} {R : M → M → Prop} :
    ∀ {r s : ℕ} {a c : M}, RelWalkN R (r + s) a c → ∃ b, RelWalkN R r a b ∧ RelWalkN R s b c
  | 0, _, a, _, h => ⟨a, rfl, by simpa using h⟩
  | r + 1, s, a, c, h => by
    rw [Nat.succ_add] at h
    obtain ⟨x, hax, hxc⟩ := h
    obtain ⟨b, hxb, hbc⟩ := relWalkN_split hxc
    exact ⟨b, ⟨x, hax, hxb⟩, hbc⟩

private lemma exists_konig_ray {M : Type*} [Infinite M] {R : M → M → Prop}
    (hconn : ∀ a b : M, Relation.ReflTransGen R a b)
    (hloc : ∀ a : M, {b : M | R a b}.Finite) :
    ∃ f : ℕ → M, Function.Injective f ∧ ∀ k : ℕ, R (f k) (f (k + 1)) := by
  classical
  let m₀ : M := Classical.arbitrary M
  have hex_w : ∀ a b : M, ∃ n, RelWalkN R n a b := by
    intro a b; induction hconn a b with
    | refl => exact ⟨0, rfl⟩
    | @tail y z _ hyz ih =>
      obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, relWalkN_trans hn ⟨z, hyz, rfl⟩⟩
  have hfin_w : ∀ n a, {b : M | RelWalkN R n a b}.Finite := by
    intro n; induction n with
    | zero =>
      intro a; dsimp only [RelWalkN]
      convert Set.finite_singleton a using 1; ext b; exact eq_comm
    | succ n ih =>
      intro a; dsimp only [RelWalkN]
      convert (hloc a).biUnion fun c _ ↦ ih c using 1; ext b; simp
  let dist (a b : M) : ℕ := Nat.find (hex_w a b)
  have hdist_spec : ∀ a b, RelWalkN R (dist a b) a b := fun a b ↦ Nat.find_spec (hex_w a b)
  have hdist_le : ∀ {n a b}, RelWalkN R n a b → dist a b ≤ n := fun h ↦ Nat.find_min' _ h
  have hdist_tri : ∀ a b c, dist a c ≤ dist a b + dist b c := fun a b c ↦
    hdist_le (relWalkN_trans (hdist_spec a b) (hdist_spec b c))
  have hshell_ne : ∀ n : ℕ, {b : M | dist m₀ b = n}.Nonempty := by
    intro n; by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hall_ge : ∀ k : ℕ, {b : M | dist m₀ b = n + k} = ∅ := by
      intro k; induction k with
      | zero => simpa using hemp
      | succ k ih =>
        ext b; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hdb
        have hw : RelWalkN R ((n + k) + 1) m₀ b := hdb ▸ hdist_spec m₀ b
        obtain ⟨c, hmc, d, hcd, rfl⟩ := relWalkN_split hw
        have hc_le := hdist_le hmc
        have hd_le : dist c d ≤ 1 := hdist_le ⟨d, hcd, rfl⟩
        have htri := hdist_tri m₀ c d
        have hmem : c ∈ {x : M | dist m₀ x = n + k} := by change dist m₀ c = n + k; omega
        rw [ih] at hmem; exact hmem
    have hcov : (Set.univ : Set M) ⊆ ⋃ i ∈ Finset.range n, {b : M | dist m₀ b = i} := by
      intro b _
      have hlt : dist m₀ b < n := by
        by_contra hge
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hge)
        have hmem : b ∈ {x : M | dist m₀ x = n + k} := hk
        rw [hall_ge k] at hmem; exact hmem
      exact Set.mem_biUnion (Finset.mem_range.mpr hlt) rfl
    exact Set.infinite_univ.not_finite (((Finset.finite_toSet (Finset.range n)).biUnion
      fun i _ ↦ (hfin_w i m₀).subset fun b hb ↦ by
        change dist m₀ b = i at hb; rw [← hb]; exact hdist_spec m₀ b).subset hcov)
  let Ext (a : M) : Prop := ∀ n ≥ dist m₀ a, ∃ b : M, dist m₀ b = n ∧ RelWalkN R (n - dist m₀ a) a b
  have hex_m₀ : Ext m₀ := by
    have h0 : dist m₀ m₀ = 0 := Nat.eq_zero_of_le_zero (hdist_le rfl)
    intro n _; obtain ⟨b, hb⟩ := hshell_ne n
    exact ⟨b, hb, by rw [h0, Nat.sub_zero, ← hb]; exact hdist_spec m₀ b⟩
  have hstep : ∀ a : M, Ext a → ∃ c : M, R a c ∧ dist m₀ c = dist m₀ a + 1 ∧ Ext c := by
    intro a ha_ext; set k := dist m₀ a
    have hchoice : ∀ t : ℕ, ∃ c : M, (R a c ∧ dist m₀ c = k + 1) ∧
        ∃ b : M, dist m₀ b = k + 1 + t ∧ RelWalkN R t c b := by
      intro t
      obtain ⟨b, hb_dist, hab⟩ := ha_ext (k + 1 + t) (by omega)
      have hsub : k + 1 + t - k = t + 1 := by omega
      rw [hsub] at hab
      obtain ⟨c, hac, hcb⟩ := hab
      have hcd1 : dist a c ≤ 1 := hdist_le ⟨c, hac, rfl⟩
      have htri1 := hdist_tri m₀ a c; have htri2 := hdist_tri m₀ c b; have hcb_le := hdist_le hcb
      exact ⟨c, ⟨hac, by omega⟩, b, hb_dist, hcb⟩
    have hch := fun t ↦ Classical.choose_spec (hchoice t)
    let Nbr := {c : M // R a c ∧ dist m₀ c = k + 1}
    have : Finite Nbr :=
      ((hloc a).subset (fun c hc ↦ hc.1 : {c : M | R a c ∧ dist m₀ c = k + 1} ⊆ _)).to_subtype
    let g : ℕ → Nbr := fun t ↦ ⟨Classical.choose (hchoice t), (hch t).1⟩
    have hex_inf : ∃ c₀ : Nbr, {t : ℕ | g t = c₀}.Infinite := by
      by_contra hall; push Not at hall
      exact Set.infinite_univ
        ((Set.finite_iUnion hall).subset fun t _ ↦ Set.mem_iUnion.mpr ⟨g t, rfl⟩)
    obtain ⟨c₀, hc₀_inf⟩ := hex_inf
    refine ⟨c₀.1, c₀.2.1, c₀.2.2, fun n hn ↦ ?_⟩
    rw [c₀.2.2] at hn ⊢
    obtain ⟨t, ht_ge, hgt⟩ : ∃ t ≥ n - (k + 1), g t = c₀ := by
      by_contra hall; push Not at hall
      exact hc₀_inf.not_finite (((Finset.finite_toSet (Finset.range (n - (k + 1)))).subset
        fun t ht ↦ Finset.mem_range.mpr (Nat.lt_of_not_ge fun hge ↦ hall t hge ht)))
    obtain ⟨b, hb_dist, hcb⟩ := (hch t).2
    change RelWalkN R t (g t).1 b at hcb
    rw [hgt] at hcb
    have hsplit : t = (n - (k + 1)) + (t - (n - (k + 1))) := by omega
    rw [hsplit] at hcb
    obtain ⟨y, hcy, hyb⟩ := relWalkN_split hcb
    have htri1 := hdist_tri m₀ c₀.1 y; have htri2 := hdist_tri m₀ y b
    have hcy_le := hdist_le hcy; have hyb_le := hdist_le hyb
    exact ⟨y, by omega, hcy⟩
  let fp : ℕ → {a : M // Ext a} := Nat.rec ⟨m₀, hex_m₀⟩ fun _ ih ↦
    ⟨Classical.choose (hstep ih.1 ih.2), (Classical.choose_spec (hstep ih.1 ih.2)).2.2⟩
  let f : ℕ → M := fun k ↦ (fp k).1
  have hfd : ∀ k : ℕ, dist m₀ (f k) = k := by
    intro k; induction k with
    | zero => exact Nat.eq_zero_of_le_zero (hdist_le rfl)
    | succ k ih =>
      exact ((Classical.choose_spec (hstep (fp k).1 (fp k).2)).2.1).trans (congr_arg (· + 1) ih)
  refine ⟨f, fun k₁ k₂ h ↦ by rw [← hfd k₁, ← hfd k₂, h],
    fun k ↦ (Classical.choose_spec (hstep (fp k).1 (fp k).2)).1⟩

private lemma exists_ray_of_infinite_maximal_below {Y : Graph α β}
    {s : V(Y) → ZMod 2} (hG : (Y.induce (vertexSupport Y s)).Connected)
    {M : Set (V(Y) → ZMod 2)} (hM_inf : M.Infinite)
    (hM_sub : ∀ m ∈ M, m ∈ booleanRing Y ∧ IsTightCut Y m ∧ CutLe m s ∧ m ≠ 0)
    (hM_cover : ∀ v : V(Y), s v = 1 → ∃ m ∈ M, m v = 1)
    (hM_disj : ∀ m₁ ∈ M, ∀ m₂ ∈ M, m₁ ≠ m₂ → ∀ v : V(Y), m₁ v = 1 → m₂ v = 0) :
    ∃ γ : GraphRay Y, (∀ n : ℕ, s (γ.1 n) = 1) ∧
      {m ∈ M | ∃ n : ℕ, m (γ.1 n) = 1}.Infinite := by
  classical
  have : Infinite M := hM_inf.to_subtype
  have hex_owner : ∀ x ∈ vertexSupport Y s, ∃ m : M, x ∈ vertexSupport Y m.1 := by
    intro x hx; obtain ⟨hxV, hxs⟩ := mem_vertexSupport_iff.mp hx
    obtain ⟨m, hmM, hmv⟩ := hM_cover ⟨x, hxV⟩ hxs
    exact ⟨⟨m, hmM⟩, mem_vertexSupport_iff.mpr ⟨hxV, hmv⟩⟩
  let owner (x : α) (hx : x ∈ vertexSupport Y s) : M := Classical.choose (hex_owner x hx)
  have owner_spec : ∀ x (hx : x ∈ vertexSupport Y s), x ∈ vertexSupport Y (owner x hx).1 :=
    fun x hx ↦ Classical.choose_spec (hex_owner x hx)
  have owner_unique : ∀ (m : M) {x : α} (hx : x ∈ vertexSupport Y s),
      x ∈ vertexSupport Y m.1 → m = owner x hx := by
    intro m x hx hxm; apply Subtype.ext; by_contra hne
    have h0 := hM_disj m.1 m.2 (owner x hx).1 (owner x hx).2 hne
      ⟨x, (mem_vertexSupport_iff.mp hx).1⟩ (mem_vertexSupport_iff.mp hxm).2
    have h1 := (mem_vertexSupport_iff.mp (owner_spec x hx)).2
    simp [h0] at h1
  let MAdj (a b : M) : Prop := a ≠ b ∧ ∃ (e : β) (x y : α),
    Y.IsLink e x y ∧ x ∈ vertexSupport Y a.1 ∧ y ∈ vertexSupport Y b.1
  have hsupp_ne : ∀ m : M, (vertexSupport Y m.1).Nonempty := by
    intro m; have hne0 : ∃ v : V(Y), m.1 v ≠ 0 := by
      by_contra hall; push Not at hall; exact (hM_sub m.1 m.2).2.2.2 (funext hall)
    obtain ⟨v, hv⟩ := hne0
    exact ⟨v.1, mem_vertexSupport_iff.mpr ⟨v.2, zmod2_eq_one_of_ne_zero hv⟩⟩
  have hMAdj_conn : ∀ a b : M, Relation.ReflTransGen MAdj a b := by
    have hwalk : ∀ {x z : α} (hx : x ∈ vertexSupport Y s) (hz : z ∈ vertexSupport Y s)
        (w : (Y.induce (vertexSupport Y s)).Walk x z),
        Relation.ReflTransGen MAdj (owner x hx) (owner z hz) := by
      intro x z hx hz w
      induction w with
      | nil => exact Relation.ReflTransGen.refl
      | @cons x y z e h p ih =>
        by_cases heq : owner x h.left_mem = owner y h.right_mem
        · rw [heq]; exact ih h.right_mem hz
        · exact Relation.ReflTransGen.head
            ⟨heq, e, x, y, h.1, owner_spec x h.left_mem, owner_spec y h.right_mem⟩
            (ih h.right_mem hz)
    intro a b; obtain ⟨xa, hxa⟩ := hsupp_ne a; obtain ⟨xb, hxb⟩ := hsupp_ne b
    have hxa_s := vertexSupport_subset_of_cutLe (hM_sub a.1 a.2).2.2.1 hxa
    have hxb_s := vertexSupport_subset_of_cutLe (hM_sub b.1 b.2).2.2.1 hxb
    rw [owner_unique a hxa_s hxa, owner_unique b hxb_s hxb]
    obtain ⟨-, ⟨w⟩⟩ := Graph.reachable_def.mp (hG.reachable hxa_s hxb_s)
    exact hwalk hxa_s hxb_s w
  have hloc_fin : ∀ a : M, {b : M | MAdj a b}.Finite := by
    intro a; let incPairs : Set (β × α) := {p | p.1 ∈ cutCoboundary Y a.1 ∧ Y.Inc p.1 p.2}
    have hinc_fin : incPairs.Finite := by
      refine ((mem_booleanRing_iff.mp (hM_sub a.1 a.2).1).biUnion fun e he ↦
        (Set.finite_singleton e).prod (?_ : ({y : α | Y.Inc e y} : Set α).Finite)).subset
        fun p (hp : p ∈ incPairs) ↦ Set.mem_biUnion hp.1 ⟨rfl, hp.2⟩
      obtain ⟨u, v, huv⟩ := Y.exists_isLink_of_mem_edgeSet (cutCoboundary_subset_edgeSet Y a.1 he)
      refine ((Set.finite_singleton u).insert v).subset ?_
      rintro y ⟨z, hyz⟩; rcases huv.eq_and_eq_or_eq_and_eq hyz with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> simp
    refine (hinc_fin.image fun p ↦ if h : p.2 ∈ vertexSupport Y s then owner p.2 h else a).subset ?_
    rintro b ⟨hab, e, x, y, hxy, hx, hy⟩
    have hy_s := vertexSupport_subset_of_cutLe (hM_sub b.1 b.2).2.2.1 hy
    have hya_not : y ∉ vertexSupport Y a.1 := fun hya ↦
      hab ((owner_unique a hy_s hya).trans (owner_unique b hy_s hy).symm)
    obtain ⟨hxV, hxa1⟩ := mem_vertexSupport_iff.mp hx
    have hyV : y ∈ V(Y) := (mem_vertexSupport_iff.mp hy).1
    have hea : e ∈ cutCoboundary Y a.1 := by
      rw [isLink_mem_cutCoboundary_iff (u := ⟨x, hxV⟩) (v := ⟨y, hyV⟩) hxy]
      rw [hxa1, (coe_notMem_vertexSupport_iff ⟨y, hyV⟩).mp hya_not]
      decide
    refine ⟨(e, y), ⟨hea, ⟨x, hxy.symm⟩⟩, ?_⟩
    simp [hy_s, ← owner_unique b hy_s hy]
  obtain ⟨f, hf_inj, hf_adj⟩ := exists_konig_ray hMAdj_conn hloc_fin
  let link_ex (k : ℕ) := (hf_adj k).2
  let e_seq (k : ℕ) : β := Classical.choose (link_ex k)
  let b_seq (k : ℕ) : α := Classical.choose (Classical.choose_spec (link_ex k))
  let a_seq : ℕ → α
    | 0 => Classical.choose (hsupp_ne (f 0))
    | k + 1 => Classical.choose (Classical.choose_spec (Classical.choose_spec (link_ex k)))
  have ha_mem : ∀ k : ℕ, a_seq k ∈ vertexSupport Y (f k).1 := fun k ↦ by
    cases k with
    | zero => exact Classical.choose_spec (hsupp_ne (f 0))
    | succ k => exact (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (link_ex k)))).2.2
  have hb_mem : ∀ k : ℕ, b_seq k ∈ vertexSupport Y (f k).1 := fun k ↦
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (link_ex k)))).2.1
  have he_link : ∀ k : ℕ, Y.IsLink (e_seq k) (b_seq k) (a_seq (k + 1)) := fun k ↦
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (link_ex k)))).1
  let seg_ex (k : ℕ) := Graph.Reachable.exists_isPath
    ((hM_sub (f k).1 (f k).2).2.1.connected_support.reachable (ha_mem k) (hb_mem k))
  let L (k : ℕ) : List α := (Classical.choose (seg_ex k)).support
  have hL_ne : ∀ k : ℕ, L k ≠ [] := fun k ↦ (Classical.choose (seg_ex k)).support_ne_nil
  have hL_nodup : ∀ k : ℕ, (L k).Nodup := fun k ↦
    (Classical.choose_spec (seg_ex k)).support_nodup
  have hL_head : ∀ k : ℕ, (L k)[0]'(List.length_pos_of_ne_nil (hL_ne k)) = a_seq k := by
    intro k; have h0 := (Classical.choose (seg_ex k)).head_support
    rwa [List.head_eq_getElem] at h0
  have hL_last : ∀ k : ℕ,
      (L k)[(L k).length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil (hL_ne k)) Nat.zero_lt_one) =
        b_seq k := by
    intro k; have hl := (Classical.choose (seg_ex k)).getLast_support
    rwa [List.getLast_eq_getElem] at hl
  have hL_mem : ∀ k : ℕ, ∀ x ∈ L k, x ∈ vertexSupport Y (f k).1 := fun k x hx ↦
    (Classical.choose (seg_ex k)).support_subset_vertexSet (ha_mem k) x hx
  have hL_adj : ∀ (k i : ℕ) (hi : i + 1 < (L k).length), Y.Adj (L k)[i] (L k)[i + 1] := by
    intro k i hi; obtain ⟨e, he⟩ := walk_support_adj (Classical.choose (seg_ex k)) i hi
    exact ⟨e, he.1⟩
  let pos : ℕ → ℕ × ℕ := Nat.rec (0, 0) fun _ p ↦
    if p.2 + 1 < (L p.1).length then (p.1, p.2 + 1) else (p.1 + 1, 0)
  have hpos_succ : ∀ n : ℕ, pos (n + 1) =
      if (pos n).2 + 1 < (L (pos n).1).length then ((pos n).1, (pos n).2 + 1)
      else ((pos n).1 + 1, 0) := fun _ ↦ rfl
  have hpos_lt : ∀ n : ℕ, (pos n).2 < (L (pos n).1).length := by
    intro n; induction n with
    | zero => exact List.length_pos_of_ne_nil (hL_ne 0)
    | succ n _ =>
      rw [hpos_succ]; split_ifs with h
      · exact h
      · exact List.length_pos_of_ne_nil (hL_ne _)
  have hpos_step : ∀ n : ℕ, (pos n).1 < (pos (n + 1)).1 ∨
      ((pos n).1 = (pos (n + 1)).1 ∧ (pos n).2 < (pos (n + 1)).2) := fun n ↦ by
    rw [hpos_succ]; split_ifs with h
    · exact Or.inr ⟨rfl, Nat.lt_succ_self _⟩
    · exact Or.inl (Nat.lt_succ_self _)
  have hpos_mono : ∀ {n₁ n₂ : ℕ}, n₁ < n₂ → (pos n₁).1 < (pos n₂).1 ∨
      ((pos n₁).1 = (pos n₂).1 ∧ (pos n₁).2 < (pos n₂).2) := by
    intro n₁ n₂ hlt; induction hlt with
    | refl => exact hpos_step n₁
    | @step m _ ih =>
      rcases ih with h1 | ⟨h1, h2⟩ <;> rcases hpos_step m with h3 | ⟨h3, h4⟩
      · exact Or.inl (h1.trans h3)
      · exact Or.inl (h3 ▸ h1)
      · exact Or.inl (h1 ▸ h3)
      · exact Or.inr ⟨h1.trans h3, h2.trans h4⟩
  have hpos_inj : Function.Injective pos := fun n₁ n₂ heq ↦ by
    rcases Nat.lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · rcases hpos_mono hlt with h1 | ⟨_, h2⟩
      · simp [heq] at h1
      · simp [heq] at h2
    · rfl
    · rcases hpos_mono hgt with h1 | ⟨_, h2⟩
      · simp [heq] at h1
      · simp [heq] at h2
  let γ_raw (n : ℕ) : α := (L (pos n).1)[(pos n).2]'(hpos_lt n)
  have hγ_mem_f : ∀ n : ℕ, γ_raw n ∈ vertexSupport Y (f (pos n).1).1 := fun n ↦
    hL_mem (pos n).1 _ (List.getElem_mem _)
  have hγ_mem_s : ∀ n : ℕ, γ_raw n ∈ vertexSupport Y s := fun n ↦
    vertexSupport_subset_of_cutLe (hM_sub (f (pos n).1).1 (f (pos n).1).2).2.2.1 (hγ_mem_f n)
  let γ_fn : ℕ → V(Y) := fun n ↦ ⟨γ_raw n, (mem_vertexSupport_iff.mp (hγ_mem_s n)).1⟩
  have hγ_inj : Function.Injective γ_fn := by
    intro n₁ n₂ heq
    have hraw : γ_raw n₁ = γ_raw n₂ := congr_arg Subtype.val heq
    by_cases hk : (pos n₁).1 = (pos n₂).1
    · have hi : (pos n₁).2 = (pos n₂).2 := by
        have hget : (L (pos n₁).1)[(pos n₁).2]'(hpos_lt n₁) =
            (L (pos n₁).1)[(pos n₂).2]'(hk ▸ hpos_lt n₂) := by simpa only [γ_raw, hk] using hraw
        have hinj := List.nodup_iff_injective_getElem.mp (hL_nodup (pos n₁).1)
        exact congr_arg Fin.val (@hinj ⟨(pos n₁).2, hpos_lt n₁⟩ ⟨(pos n₂).2, hk ▸ hpos_lt n₂⟩ hget)
      exact hpos_inj (Prod.ext hk hi)
    · exfalso; obtain ⟨hm₁V, hm₁1⟩ := mem_vertexSupport_iff.mp (hγ_mem_f n₁)
      have hm₂1 := (mem_vertexSupport_iff.mp (hraw ▸ hγ_mem_f n₂)).2
      have h0 := hM_disj _ (f (pos n₁).1).2 _ (f (pos n₂).1).2
        (fun h ↦ hk (hf_inj (Subtype.ext h))) ⟨γ_raw n₁, hm₁V⟩ hm₁1
      simp [h0] at hm₂1
  have hγ_adj : ∀ n : ℕ, Y.Adj (γ_fn n).1 (γ_fn (n + 1)).1 := by
    intro n; dsimp only [γ_fn, γ_raw]
    by_cases h : (pos n).2 + 1 < (L (pos n).1).length
    · have hp1 : pos (n + 1) = ((pos n).1, (pos n).2 + 1) := by
        rw [hpos_succ]; exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn
      simp only [hp1]
      exact hL_adj (pos n).1 (pos n).2 h
    · have hp1 : pos (n + 1) = ((pos n).1 + 1, 0) := by
        rw [hpos_succ]; exact ite_eq_right_iff.mpr fun hp ↦ absurd hp h
      simp only [hp1]
      have hi_eq : (pos n).2 = (L (pos n).1).length - 1 := by have := hpos_lt n; omega
      have h1 : (L (pos n).1)[(pos n).2]'(hpos_lt n) = b_seq (pos n).1 := by
        simpa only [hi_eq] using hL_last (pos n).1
      rw [h1, hL_head ((pos n).1 + 1)]; exact ⟨e_seq (pos n).1, he_link (pos n).1⟩
  let γ : GraphRay Y := ⟨γ_fn, hγ_inj, hγ_adj⟩
  refine ⟨γ, fun n ↦ (mem_vertexSupport_iff.mp (hγ_mem_s n)).2, ?_⟩
  have hhit_all : ∀ k i (hi : i < (L k).length), ∃ n : ℕ, pos n = (k, i) := by
    intro k; induction k with
    | zero =>
      intro i hi; induction i with
      | zero => exact ⟨0, rfl⟩
      | succ i ih =>
        obtain ⟨n, hn⟩ := ih (Nat.lt_of_succ_lt hi)
        exact ⟨n + 1, by rw [hpos_succ, hn]; simp [hi]⟩
    | succ k ihk =>
      have hlast_ex := ihk ((L k).length - 1)
        (Nat.sub_lt (List.length_pos_of_ne_nil (hL_ne k)) Nat.zero_lt_one)
      intro i hi; induction i with
      | zero =>
        obtain ⟨n, hn⟩ := hlast_ex
        have hnot : ¬ ((L k).length - 1 + 1 < (L k).length) := by
          have := List.length_pos_of_ne_nil (hL_ne k); omega
        exact ⟨n + 1, by rw [hpos_succ, hn]; simp [hnot]⟩
      | succ i ih =>
        obtain ⟨n, hn⟩ := ih (Nat.lt_of_succ_lt hi)
        exact ⟨n + 1, by rw [hpos_succ, hn]; simp [hi]⟩
  have hsub : Set.range (fun k ↦ (f k).1) ⊆ {m ∈ M | ∃ n : ℕ, m (γ.1 n) = 1} := by
    rintro _ ⟨k, rfl⟩
    obtain ⟨n, hn⟩ := hhit_all k 0 (List.length_pos_of_ne_nil (hL_ne k))
    refine ⟨(f k).2, n, ?_⟩
    have hm := hγ_mem_f n; rw [hn] at hm; exact (mem_vertexSupport_iff.mp hm).2
  exact Set.Infinite.mono hsub (Set.infinite_range_of_injective (Subtype.val_injective.comp hf_inj))

private lemma w_below_cutCompl_eq_empty_iff {Y : Graph α β} {E : Set (V(Y) → ZMod 2)}
    (hE_undir : IsUndirected E) (s : V(Y) → ZMod 2) :
    {x : V(Y) | cutCompl s x = 1 ∧ ∀ d ∈ E, CutLe d (cutCompl s) → d x = 0} = ∅ ↔
      {y : V(Y) | s y = 0 ∧ ∀ d ∈ E, CutLe s d → d y = 1} = ∅ := by
  simp only [Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq, not_and, cutCompl_apply]
  refine ⟨fun h y hy hall ↦ h y (by simp [hy]) fun d hd hds ↦ ?_,
    fun h y hy hall ↦ h y ?_ fun d hd hsd ↦ ?_⟩
  · have h0 := hall (cutCompl d) (hE_undir d hd)
      (by simpa only [cutCompl_cutCompl] using hds.cutCompl)
    rcases zmod_two_eq_zero_or_one (d y) with hd0 | hd1
    · exact hd0
    · simp [hd1, cutCompl_apply] at h0
  · rcases zmod_two_eq_zero_or_one (s y) with h0 | h1
    · exact h0
    · simp [h1] at hy
  · have h0 := hall (cutCompl d) (hE_undir d hd) hsd.cutCompl
    rcases zmod_two_eq_zero_or_one (d y) with hd0 | hd1 <;> simp_all [cutCompl_apply]

private lemma mem_closure_of_isNested_of_W_below_empty {Y : Graph α β} (hY : Y.Connected) (k : ℕ)
    (hgen_k : Subring.closure (dunwoodyChain Y k) = boundedBooleanRing Y k)
    (h_lt : ∀ r ∈ booleanRing Y, cutCapacity Y r ≤ k →
      r ∈ Subring.closure (dunwoodyChain Y (k + 1)))
    {s : V(Y) → ZMod 2} (hsB : s ∈ booleanRing Y) (hcap : cutCapacity Y s = k + 1)
    (hnest : ∀ d ∈ dunwoodyChain Y (k + 1), IsNested s d)
    (hWb : {x : V(Y) | s x = 1 ∧ ∀ d ∈ dunwoodyChain Y (k + 1), CutLe d s → d x = 0} = ∅)
    (hWa_cases :
      {y : V(Y) | s y = 0 ∧ ∀ d ∈ dunwoodyChain Y (k + 1), CutLe s d → d y = 1} = ∅ ∨
      ∃ y₀ : V(Y), s y₀ = 0 ∧ ∀ d ∈ dunwoodyChain Y (k + 1), CutLe s d → d y₀ = 1) :
    s ∈ Subring.closure (dunwoodyChain Y (k + 1)) := by
  classical
  let E := dunwoodyChain Y (k + 1)
  let R := Subring.closure E
  have hE_tight := dunwoodyChain_subset_tightCuts_le hY (k + 1)
  have hE_thin := dunwoodyChain_subset_thinCuts Y (k + 1)
  have hEB : E ⊆ booleanRing Y := fun _ hd ↦ (hE_thin hd).1
  by_contra hsR
  have hex_ray_of_Wb : ∀ {t : V(Y) → ZMod 2} (htB : t ∈ booleanRing Y),
      cutCapacity Y t = k + 1 → t ∉ R →
      {x : V(Y) | t x = 1 ∧ ∀ d ∈ E, CutLe d t → d x = 0} = ∅ →
      ∃ (γ : GraphRay Y) (M_U : Set (V(Y) → ZMod 2)),
        (∀ d ∈ M_U, d ∈ E ∧ CutLe d t ∧ d ≠ 0 ∧ ∀ d' ∈ E, CutLe d' t → CutLe d d' → d' = d) ∧
        (∀ m₁ ∈ M_U, ∀ m₂ ∈ M_U, m₁ ≠ m₂ → ∀ v : V(Y), m₁ v = 1 → m₂ v = 0) ∧
        (∀ n : ℕ, t (γ.1 n) = 1) ∧
        {m ∈ M_U | ∃ n : ℕ, m (γ.1 n) = 1}.Infinite := by
    intro t htB htcap htR htWb
    have hGt := connected_induce_vertexSupport_of_notMem_closure hY k h_lt htB htcap htR
    have ht_nc : ¬ IsConstantCut t := by rw [← cutCapacity_eq_zero_iff_isConstantCut hY htB]; omega
    obtain ⟨_, ht_ne1⟩ := not_isConstantCut_iff.mp ht_nc
    obtain ⟨z₀, hz₀⟩ : ∃ z₀ : V(Y), t z₀ = 0 := by
      by_contra hall; push Not at hall
      exact ht_ne1 (funext fun v ↦ zmod2_eq_one_of_ne_zero (hall v))
    let U : Set (V(Y) → ZMod 2) := {d ∈ E | CutLe d t}
    let M_U : Set (V(Y) → ZMod 2) := {m ∈ U | m ≠ 0 ∧ ∀ d ∈ U, CutLe m d → d = m}
    have hMU_cover : ∀ v : V(Y), t v = 1 → ∃ m ∈ M_U, m v = 1 := by
      intro v htv
      have hv_not : v ∉ {x : V(Y) | t x = 1 ∧ ∀ d ∈ E, CutLe d t → d x = 0} := by
        rw [htWb]; exact Set.notMem_empty v
      simp only [Set.mem_ofPred_eq, not_and, not_forall] at hv_not
      obtain ⟨d₀, hd₀E, hd₀t, hd₀v⟩ := hv_not htv
      have hd₀v1 : d₀ v = 1 := zmod2_eq_one_of_ne_zero hd₀v
      obtain ⟨-, ⟨w⟩⟩ := Graph.reachable_def.mp (hY.reachable v.2 z₀.2)
      have hfin_above : {d ∈ U | CutLe d₀ d}.Finite := by
        have hsub : {d ∈ U | CutLe d₀ d} ⊆ ⋃ e ∈ {e : β | e ∈ w.edges},
            {d : V(Y) → ZMod 2 | IsTightCut Y d ∧ cutCapacity Y d ≤ k + 1 ∧
              e ∈ cutCoboundary Y d} := by
          rintro d ⟨⟨hdE, hdt⟩, hd₀d⟩
          have hdv : d v = 1 := cutLe_iff_forall.mp hd₀d v hd₀v1
          have hdz : d z₀ = 0 := (zmod_two_eq_zero_or_one (d z₀)).resolve_right fun h ↦ by
            have := cutLe_iff_forall.mp hdt z₀ h; simp [hz₀] at this
          obtain ⟨e, hew, hec⟩ := exists_mem_edges_mem_cutCoboundary d w (by rw [hdv, hdz]; decide)
          obtain ⟨ht, hcd⟩ := hE_tight hdE; exact Set.mem_biUnion hew ⟨ht, hcd, hec⟩
        refine ((List.finite_toSet w.edges).biUnion fun e _ ↦ ?_).subset hsub
        by_cases heE : e ∈ E(Y)
        · exact finite_tightCuts_cutting_edge_le heE (k + 1)
        · exact Set.finite_empty.subset fun d ⟨_, _, hec⟩ ↦
            heE (cutCoboundary_subset_edgeSet Y d hec)
      obtain ⟨m, ⟨hmU, hd₀m⟩, hm_max⟩ :=
        exists_cutLe_maximal hfin_above ⟨d₀, ⟨⟨hd₀E, hd₀t⟩, CutLe.refl d₀⟩⟩
      have hmv1 : m v = 1 := cutLe_iff_forall.mp hd₀m v hd₀v1
      refine ⟨m, ⟨hmU, fun hm0 ↦ by simp [hm0] at hmv1, fun d hdU hmd ↦
        hm_max d ⟨hdU, hd₀m.trans hmd⟩ hmd⟩, hmv1⟩
    have hMU_disj : ∀ m₁ ∈ M_U, ∀ m₂ ∈ M_U, m₁ ≠ m₂ → ∀ v : V(Y), m₁ v = 1 → m₂ v = 0 := by
      intro m₁ hm₁ m₂ hm₂ hne v hv1
      rcases isNested_dunwoodyChain hY (k + 1) m₁ hm₁.1.1 m₂ hm₂.1.1 with h1 | h2 | h3 | h4
      · by_contra hv0
        have := cutLe_iff_forall.mp h1 v hv1
        simp [cutCompl_apply, zmod2_eq_one_of_ne_zero hv0] at this
      · exact False.elim (hne (hm₂.2.2 m₁ hm₁.1 h2))
      · exact False.elim (hne (hm₁.2.2 m₂ hm₂.1 h3).symm)
      · have hm₁z : m₁ z₀ = 0 := (zmod_two_eq_zero_or_one (m₁ z₀)).resolve_right fun h ↦ by
          have := cutLe_iff_forall.mp hm₁.1.2 z₀ h; simp [hz₀] at this
        have hm₂z : m₂ z₀ = 0 := (zmod_two_eq_zero_or_one (m₂ z₀)).resolve_right fun h ↦ by
          have := cutLe_iff_forall.mp hm₂.1.2 z₀ h; simp [hz₀] at this
        have := cutLe_iff_forall.mp h4 z₀ (by simp [cutCompl_apply, hm₁z]); simp [hm₂z] at this
    have hMU_inf : M_U.Infinite := by
      intro hMU_fin
      obtain ⟨q_all, hq_allR, _, hq_all_le, hq_all_cov, _⟩ :=
        exists_sum_disjoint_of_finite hEB hMU_fin (fun m hm ↦ hm.1) hMU_disj
      have ht_eq : t = q_all := by
        ext v; rcases zmod_two_eq_zero_or_one (t v) with htv | htv
        · rw [htv]; symm
          exact (zmod_two_eq_zero_or_one (q_all v)).resolve_right fun h ↦ by
            have := cutLe_iff_forall.mp hq_all_le v h; simp [htv] at this
        · obtain ⟨m, hmMU, hmv⟩ := hMU_cover v htv; rw [htv, hq_all_cov m hmMU v hmv]
      exact htR (ht_eq ▸ hq_allR)
    obtain ⟨γ, hγs, hγinf⟩ := exists_ray_of_infinite_maximal_below hGt hMU_inf
      (fun m hm ↦ ⟨(hE_thin hm.1.1).1, (hE_tight hm.1.1).1, hm.1.2, hm.2.1⟩)
      hMU_cover hMU_disj
    exact ⟨γ, M_U, fun d hd ↦
      ⟨hd.1.1, hd.1.2, hd.2.1, fun d' hd'E hd't hdd' ↦ hd.2.2 d' ⟨hd'E, hd't⟩ hdd'⟩,
      hMU_disj, hγs, hγinf⟩
  have not_cutLe_of_ray_data : ∀ {t : V(Y) → ZMod 2} (htB : t ∈ booleanRing Y)
      {γ₀ : GraphRay Y} {M₀ : Set (V(Y) → ZMod 2)},
      (∀ m ∈ M₀, m ∈ E ∧ CutLe m t ∧ m ≠ 0 ∧ ∀ d' ∈ E, CutLe d' t → CutLe m d' → d' = m) →
      (∀ m₁ ∈ M₀, ∀ m₂ ∈ M₀, m₁ ≠ m₂ → ∀ v : V(Y), m₁ v = 1 → m₂ v = 0) →
      {m ∈ M₀ | ∃ n : ℕ, m (γ₀.1 n) = 1}.Infinite →
      ∀ {w₀ : V(Y) ⊕ Omega Y}, extendedEval Y t htB w₀ = 0 →
      ∀ {c : V(Y) → ZMod 2} (hcE : c ∈ E) (hcB : c ∈ booleanRing Y),
        extendedEval Y c hcB w₀ = 0 →
        extendedEval Y c hcB (Sum.inr (Quotient.mk (graphRaySetoid Y) γ₀)) = 1 →
        CutLe c t → False := by
    intro t htB γ₀ M₀ hM₀_prop hM₀_disj hγ₀inf w₀ hw₀_t c hcE hcB hw₀_c hγ₀_c hct
    obtain ⟨N, hN⟩ := (rayEval_eq_one_iff hcB γ₀).mp hγ₀_c
    have hinf_N : {m ∈ M₀ | ∃ n ≥ N, m (γ₀.1 n) = 1}.Infinite := by
      let B : Set (V(Y) → ZMod 2) := ⋃ n ∈ Finset.range N, {m ∈ M₀ | m (γ₀.1 n) = 1}
      have hB_fin : B.Finite :=
        (Finset.finite_toSet (Finset.range N)).biUnion fun n _ ↦ by
          have hfin1 : {m ∈ M₀ | m (γ₀.1 n) = 1}.Subsingleton := fun m₁ hm₁ m₂ hm₂ ↦ by
            by_contra hne
            have := hM₀_disj m₁ hm₁.1 m₂ hm₂.1 hne (γ₀.1 n) hm₁.2; simp [hm₂.2] at this
          exact hfin1.finite
      refine (hγ₀inf.sdiff hB_fin).mono ?_
      rintro m ⟨⟨hmM₀, n, hmn⟩, hnot⟩
      refine ⟨hmM₀, n, ?_, hmn⟩
      by_contra hlt
      exact hnot (Set.mem_biUnion (Finset.mem_range.mpr (Nat.not_le.mp hlt)) ⟨hmM₀, hmn⟩)
    have hsub_eq : {m ∈ M₀ | ∃ n ≥ N, m (γ₀.1 n) = 1} ⊆ {c} := by
      rintro m ⟨hmM₀, n, hn_ge, hmn⟩
      obtain ⟨hmE, hmt, _, hm_max⟩ := hM₀_prop m hmM₀
      rcases isNested_iff.mp (isNested_dunwoodyChain hY (k + 1) m hmE c hcE) with
        hm1 | hm2 | hm3 | hm4
      · exfalso
        have h0 := cutLe_iff_forall.mp hm1 (γ₀.1 n) hmn
        rw [cutCompl_apply, hN n hn_ge] at h0
        exact absurd h0 (by decide)
      · exfalso
        obtain ⟨m', ⟨hm'M₀, n', hn'_ge, hm'n'⟩, hm'_ne⟩ :=
          (hinf_N.sdiff (Set.finite_singleton m)).nonempty
        have hm_n' : m (γ₀.1 n') = 1 := cutLe_iff_forall.mp hm2 (γ₀.1 n') (hN n' hn'_ge)
        have := hM₀_disj m hmM₀ m' hm'M₀ (Ne.symm hm'_ne) (γ₀.1 n') hm_n'
        simp [hm'n'] at this
      · exact Set.mem_singleton_iff.mpr (hm_max c hcE hct hm3).symm
      · exfalso
        have h4' := (cutLe_extendedEval_iff (cutCompl_mem_booleanRing (hEB hmE)) hcB).mpr hm4
        have hm_w0 : extendedEval Y m (hEB hmE) w₀ = 0 := by
          by_contra hne0
          have hm1' : extendedEval Y m (hEB hmE) w₀ = 1 := zmod2_eq_one_of_ne_zero hne0
          have := cutLe_iff_forall.mp ((cutLe_extendedEval_iff (hEB hmE) htB).mpr hmt) w₀ hm1'
          simp [hw₀_t] at this
        have h0 := cutLe_iff_forall.mp h4' w₀ (by
          simp [extendedEval_cutCompl, cutCompl_apply, hm_w0])
        rw [hw₀_c] at h0
        exact absurd h0 (by decide)
    exact hinf_N.not_finite ((Set.finite_singleton c).subset hsub_eq)
  obtain ⟨γ, M_U, hMU_prop, hMU_disj, hγs, hγinf⟩ := hex_ray_of_Wb hsB hcap hsR hWb
  let ω : Omega Y := Quotient.mk (graphRaySetoid Y) γ
  have hω_s : extendedEval Y s hsB (Sum.inr ω) = 1 :=
    (rayEval_eq_one_iff hsB γ).mpr ⟨0, fun n _ ↦ hγs n⟩
  obtain ⟨u₀, hu₀_s, h_cutLe_s_false⟩ : ∃ u₀ : V(Y) ⊕ Omega Y,
      extendedEval Y s hsB u₀ = 0 ∧
      ∀ (d : V(Y) → ZMod 2) (hdE : d ∈ E) (hdB : d ∈ booleanRing Y),
        extendedEval Y d hdB u₀ = 0 → extendedEval Y d hdB (Sum.inr ω) = 1 → CutLe s d → False := by
    rcases hWa_cases with hWa | ⟨y₀, hy₀, hy₀_all⟩
    · have hscB : cutCompl s ∈ booleanRing Y := cutCompl_mem_booleanRing hsB
      have hsc_cap : cutCapacity Y (cutCompl s) = k + 1 := by rwa [cutCapacity_cutCompl]
      have hscR : cutCompl s ∉ R := fun h ↦ by
        have heq : s = 1 - cutCompl s := by ext v; simp [cutCompl_apply]
        exact hsR (heq ▸ R.sub_mem R.one_mem h)
      have hWb_sc :=
        (w_below_cutCompl_eq_empty_iff (isUndirected_dunwoodyChain Y (k + 1)) s).mpr hWa
      obtain ⟨γ', M_U', hMU'_prop, hMU'_disj, hγ'sc, hγ'inf⟩ :=
        hex_ray_of_Wb hscB hsc_cap hscR hWb_sc
      let ω' : Omega Y := Quotient.mk (graphRaySetoid Y) γ'
      have hω'_sc : extendedEval Y (cutCompl s) hscB (Sum.inr ω') = 1 :=
        (rayEval_eq_one_iff hscB γ').mpr ⟨0, fun n _ ↦ hγ'sc n⟩
      have hω'_s : extendedEval Y s hsB (Sum.inr ω') = 0 := by
        have h1 := hω'_sc; rw [extendedEval_cutCompl, cutCompl_apply] at h1
        rcases zmod_two_eq_zero_or_one (extendedEval Y s hsB (Sum.inr ω')) with h0 | h1'
        · exact h0
        · simp [h1'] at h1
      have hω_sc : extendedEval Y (cutCompl s) hscB (Sum.inr ω) = 0 := by
        rw [extendedEval_cutCompl, cutCompl_apply, hω_s]; decide
      refine ⟨Sum.inr ω', hω'_s, fun d hdE hdB hdu₀ hdω hsd ↦ ?_⟩
      exact not_cutLe_of_ray_data hscB hMU'_prop hMU'_disj hγ'inf hω_sc
        (cutCompl_mem_dunwoodyChain_iff.mpr hdE) (cutCompl_mem_booleanRing hdB)
        (by rw [extendedEval_cutCompl, cutCompl_apply, hdω]; decide)
        (by rw [extendedEval_cutCompl, cutCompl_apply, hdu₀]; decide) hsd.cutCompl
    · exact ⟨Sum.inl y₀, hy₀, fun d hdE _ hdu₀ _ hsd ↦ by
        have := hy₀_all d hdE hsd; simp only [extendedEval_inl] at hdu₀; simp [hdu₀] at this⟩
  obtain ⟨d, hdE, hdB, hdu₀, hdω⟩ :=
    exists_dunwoodyChain_sep_endpoints hY k hgen_k hsB hcap hnest hu₀_s hω_s
  rcases isNested_iff.mp (hnest d hdE) with h1 | h2 | h3 | h4
  · have h1' := (cutLe_extendedEval_iff hsB (cutCompl_mem_booleanRing hdB)).mpr h1
    have h0 := cutLe_iff_forall.mp h1' (Sum.inr ω) hω_s
    rw [extendedEval_cutCompl, cutCompl_apply, hdω] at h0
    exact absurd h0 (by decide)
  · exact not_cutLe_of_ray_data hsB hMU_prop hMU_disj hγinf hu₀_s hdE hdB hdu₀ hdω h2
  · exact h_cutLe_s_false d hdE hdB hdu₀ hdω h3
  · have h4' := (cutLe_extendedEval_iff (cutCompl_mem_booleanRing hsB) hdB).mpr h4
    have := cutLe_iff_forall.mp h4' u₀ (by simp [hu₀_s])
    simp [hdu₀] at this

private lemma mem_closure_of_isNested_dunwoodyChain {Y : Graph α β} (hY : Y.Connected) (k : ℕ)
    (hgen_k : Subring.closure (dunwoodyChain Y k) = boundedBooleanRing Y k)
    (h_lt : ∀ r ∈ booleanRing Y, cutCapacity Y r ≤ k →
      r ∈ Subring.closure (dunwoodyChain Y (k + 1)))
    {s : V(Y) → ZMod 2} (hsB : s ∈ booleanRing Y) (hcap : cutCapacity Y s = k + 1)
    (hnest : ∀ d ∈ dunwoodyChain Y (k + 1), IsNested s d) :
    s ∈ Subring.closure (dunwoodyChain Y (k + 1)) := by
  let W_b := {x : V(Y) | s x = 1 ∧ ∀ d ∈ dunwoodyChain Y (k + 1), CutLe d s → d x = 0}
  let W_a := {y : V(Y) | s y = 0 ∧ ∀ d ∈ dunwoodyChain Y (k + 1), CutLe s d → d y = 1}
  rcases not_W_below_and_W_above hY k hgen_k hsB hcap hnest with hWb | hWa
  · by_cases hWa_ne : W_a.Nonempty
    · obtain ⟨y₀, hy₀⟩ := hWa_ne
      exact mem_closure_of_isNested_of_W_below_empty hY k hgen_k h_lt hsB hcap hnest hWb
        (Or.inr ⟨y₀, hy₀.1, hy₀.2⟩)
    · exact mem_closure_of_isNested_of_W_below_empty hY k hgen_k h_lt hsB hcap hnest hWb
        (Or.inl (Set.not_nonempty_iff_eq_empty.mp hWa_ne))
  · have hWb_compl :=
      (w_below_cutCompl_eq_empty_iff (isUndirected_dunwoodyChain Y (k + 1)) s).mpr hWa
    have hWa_compl :
        {y : V(Y) | cutCompl s y = 0 ∧
          ∀ d ∈ dunwoodyChain Y (k + 1), CutLe (cutCompl s) d → d y = 1} = ∅ ∨
        ∃ y₀ : V(Y), cutCompl s y₀ = 0 ∧
          ∀ d ∈ dunwoodyChain Y (k + 1), CutLe (cutCompl s) d → d y₀ = 1 := by
      have heq :=
        (w_below_cutCompl_eq_empty_iff (isUndirected_dunwoodyChain Y (k + 1)) (cutCompl s)).symm
      rw [cutCompl_cutCompl] at heq
      by_cases hWb_ne : W_b.Nonempty
      · obtain ⟨x₀, hx₀⟩ := hWb_ne
        refine Or.inr ⟨x₀, by simp [cutCompl_apply, hx₀.1], fun d hd hsd ↦ ?_⟩
        have h0 := hx₀.2 (cutCompl d) (cutCompl_mem_dunwoodyChain_iff.mpr hd)
          (by simpa only [cutCompl_cutCompl] using hsd.cutCompl)
        rcases zmod_two_eq_zero_or_one (d x₀) with hd0 | hd1 <;> simp_all [cutCompl_apply]
      · exact Or.inl (heq.mpr (Set.not_nonempty_iff_eq_empty.mp hWb_ne))
    have hscR : cutCompl s ∈ Subring.closure (dunwoodyChain Y (k + 1)) :=
      mem_closure_of_isNested_of_W_below_empty hY k hgen_k h_lt
        (cutCompl_mem_booleanRing hsB) (by rw [cutCapacity_cutCompl]; exact hcap)
        (fun d hd ↦ isNested_cutCompl_left.mpr (hnest d hd)) hWb_compl hWa_compl
    have hs_eq : s = 1 - cutCompl s := by ext v; simp [cutCompl_apply]
    rw [hs_eq]
    exact (Subring.closure _).sub_mem (Subring.closure _).one_mem hscR

private lemma dunwoodyChain_crossingCount_prev_eq_zero {Y : Graph α β} (hY : Y.Connected)
    (k : ℕ) {c : V(Y) → ZMod 2} (hc : c ∈ dunwoodyChain Y (k + 1)) :
    crossingCount c (dunwoodyChain Y k) = 0 := by
  rcases hc with hcEk | hcD'
  · have hcB := (dunwoodyChain_subset_thinCuts Y k hcEk).1
    refine (Set.ncard_eq_zero (finite_crosses_of_subset_tightCuts_le hY hcB
      (dunwoodyChain_subset_tightCuts_le hY k))).mpr ?_
    ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro heEk hcr
    exact (not_isNested_iff_crosses.mpr hcr) (isNested_dunwoodyChain hY k c hcEk e heEk)
  · exact hcD'.1.2

private lemma crossingCount_mul_prev_eq_zero {Y : Graph α β} (hY : Y.Connected) (k : ℕ)
    {a b : V(Y) → ZMod 2} (haB : a ∈ booleanRing Y) (hbB : b ∈ booleanRing Y)
    (ha0 : crossingCount a (dunwoodyChain Y k) = 0)
    (hb0 : crossingCount b (dunwoodyChain Y k) = 0) (hab : Crosses a b) :
    crossingCount (a * b) (dunwoodyChain Y k) = 0 := by
  have hempa : {e ∈ dunwoodyChain Y k | Crosses a e} = ∅ :=
    (Set.ncard_eq_zero (finite_crosses_of_subset_tightCuts_le hY haB
      (dunwoodyChain_subset_tightCuts_le hY k))).mp ha0
  have hempb : {e ∈ dunwoodyChain Y k | Crosses b e} = ∅ :=
    (Set.ncard_eq_zero (finite_crosses_of_subset_tightCuts_le hY hbB
      (dunwoodyChain_subset_tightCuts_le hY k))).mp hb0
  refine (Set.ncard_eq_zero (finite_crosses_of_subset_tightCuts_le hY
    ((booleanRing Y).mul_mem haB hbB) (dunwoodyChain_subset_tightCuts_le hY k))).mpr ?_
  ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro heEk hcr
  exact not_crosses_inter_of_not_cross hab
    (fun hca ↦ Set.notMem_empty e (hempa ▸ ⟨heEk, hca⟩))
    (fun hcb ↦ Set.notMem_empty e (hempb ▸ ⟨heEk, hcb⟩))
    hcr

private lemma separates_corner_pair_of_separates' {Y : Graph α β}
    {a b : V(Y) → ZMod 2} (ha : a ∈ booleanRing Y) (hb : b ∈ booleanRing Y)
    {u v : V(Y) ⊕ Omega Y} (hua : Separates Y a u v) :
    (Separates Y (a * b) u v ∧ Separates Y (cutCompl a * cutCompl b) u v) ∨
      (Separates Y (a * cutCompl b) u v ∧ Separates Y (cutCompl a * b) u v) ∨
      (Separates Y (a * b) u v ∧ Separates Y (cutCompl a * b) u v) ∨
      (Separates Y (a * cutCompl b) u v ∧ Separates Y (cutCompl a * cutCompl b) u v) := by
  have hac : cutCompl a ∈ booleanRing Y := cutCompl_mem_booleanRing ha
  have hbc : cutCompl b ∈ booleanRing Y := cutCompl_mem_booleanRing hb
  have h1 : a * b ∈ booleanRing Y := (booleanRing Y).mul_mem ha hb
  have h2 : cutCompl a * cutCompl b ∈ booleanRing Y := (booleanRing Y).mul_mem hac hbc
  have h3 : a * cutCompl b ∈ booleanRing Y := (booleanRing Y).mul_mem ha hbc
  have h4 : cutCompl a * b ∈ booleanRing Y := (booleanRing Y).mul_mem hac hb
  have hne_a := (separates_iff_of_mem_booleanRing ha).mp hua
  rw [separates_iff_of_mem_booleanRing h1, separates_iff_of_mem_booleanRing h2,
    separates_iff_of_mem_booleanRing h3, separates_iff_of_mem_booleanRing h4]
  rw [extendedEval_mul ha hb h1, extendedEval_mul hac hbc h2,
    extendedEval_mul ha hbc h3, extendedEval_mul hac hb h4,
    extendedEval_cutCompl Y hac, extendedEval_cutCompl Y hbc]
  simp only [Pi.mul_apply, cutCompl_apply]
  set xa := extendedEval Y a ha u
  set ya := extendedEval Y a ha v
  set xb := extendedEval Y b hb u
  set yb := extendedEval Y b hb v
  rcases zmod_two_eq_zero_or_one xa with hxa | hxa <;>
    rcases zmod_two_eq_zero_or_one ya with hya | hya <;>
    rcases zmod_two_eq_zero_or_one xb with hxb | hxb <;>
    rcases zmod_two_eq_zero_or_one yb with hyb | hyb <;>
    simp_all

private lemma opposite_corners_capacity_le_of_crosses_dunwoodyChain {Y : Graph α β}
    {m k : ℕ} {s d : V(Y) → ZMod 2} (hsB : s ∈ booleanRing Y)
    (hcap_s : cutCapacity Y s ≤ k + 1) (hdE : d ∈ dunwoodyChain Y m)
    (hcap_d : cutCapacity Y d ≤ k + 1) (hsd : Crosses s d) :
    (∃ s' ∈ ({s, cutCompl s} : Set (V(Y) → ZMod 2)), ∃ c ∈ dunwoodyChain Y m, Crosses s' c ∧
      cutCapacity Y (s' * c) ≤ k + 1 ∧ cutCapacity Y (cutCompl s' * cutCompl c) ≤ k + 1) ∨
    (∃ a b : V(Y) → ZMod 2, a ∈ booleanRing Y ∧ b ∈ booleanRing Y ∧
      cutCapacity Y a ≤ k ∧ cutCapacity Y b ≤ k ∧ (s = a + b ∨ cutCompl s = a + b)) := by
  obtain ⟨hdB, ⟨u, v, hd_for⟩, _⟩ := dunwoodyChain_subset_thinCuts Y m hdE
  have hcdB : cutCompl d ∈ booleanRing Y := cutCompl_mem_booleanRing hdB
  have hcsB : cutCompl s ∈ booleanRing Y := cutCompl_mem_booleanRing hsB
  have hcap_d' : cutCapacity Y (cutCompl d) ≤ k + 1 := by rwa [cutCapacity_cutCompl]
  have hsub := cutCapacity_mul_add_cutCapacity_cutCompl_mul_le hsB hdB
  have hsub' : cutCapacity Y (s * cutCompl d) + cutCapacity Y (cutCompl s * d) ≤
      cutCapacity Y s + cutCapacity Y d := by
    simpa only [cutCompl_cutCompl, cutCapacity_cutCompl] using
      cutCapacity_mul_add_cutCapacity_cutCompl_mul_le hsB hcdB
  rcases separates_corner_pair_of_separates' (u := u) (v := v) hdB hsB hd_for.separates with
    ⟨h1, h2⟩ | ⟨h3, h4⟩ | ⟨h1, h4⟩ | ⟨h3, h2⟩
  · have hc1 : cutCapacity Y d ≤ cutCapacity Y (s * d) := hd_for.2 (s * d) (by rwa [mul_comm])
    have hc2 : cutCapacity Y d ≤ cutCapacity Y (cutCompl s * cutCompl d) :=
      hd_for.2 (cutCompl s * cutCompl d) (by rwa [mul_comm])
    exact Or.inl ⟨s, Set.mem_insert s _, d, hdE, hsd, by omega, by omega⟩
  · have hc3 : cutCapacity Y d ≤ cutCapacity Y (cutCompl s * d) :=
      hd_for.2 (cutCompl s * d) (by rwa [mul_comm])
    have hc4 : cutCapacity Y d ≤ cutCapacity Y (s * cutCompl d) :=
      hd_for.2 (s * cutCompl d) (by rwa [mul_comm])
    refine Or.inl ⟨s, Set.mem_insert s _, cutCompl d, cutCompl_mem_dunwoodyChain_iff.mpr hdE,
      crosses_cutCompl_right.mpr hsd, by omega, ?_⟩
    rw [cutCompl_cutCompl]; omega
  · have hc1 : cutCapacity Y d ≤ cutCapacity Y (s * d) := hd_for.2 (s * d) (by rwa [mul_comm])
    have hc4 : cutCapacity Y d ≤ cutCapacity Y (s * cutCompl d) :=
      hd_for.2 (s * cutCompl d) (by rwa [mul_comm])
    by_cases hA : cutCapacity Y (s * d) ≤ k + 1
    · exact Or.inl ⟨s, Set.mem_insert s _, d, hdE, hsd, hA, by omega⟩
    · by_cases hB : cutCapacity Y (s * cutCompl d) ≤ k + 1
      · refine Or.inl ⟨s, Set.mem_insert s _, cutCompl d, cutCompl_mem_dunwoodyChain_iff.mpr hdE,
          crosses_cutCompl_right.mpr hsd, hB, ?_⟩
        rw [cutCompl_cutCompl]; omega
      · refine Or.inr ⟨cutCompl s * d, cutCompl s * cutCompl d,
          (booleanRing Y).mul_mem hcsB hdB, (booleanRing Y).mul_mem hcsB hcdB,
          by omega, by omega, Or.inr ?_⟩
        ext w; simp only [Pi.add_apply, Pi.mul_apply, cutCompl_apply]
        rcases zmod_two_eq_zero_or_one (s w) with hsw | hsw <;>
          rcases zmod_two_eq_zero_or_one (d w) with hdw | hdw <;>
          · rw [hsw, hdw]; decide
  · have hc3 : cutCapacity Y d ≤ cutCapacity Y (cutCompl s * d) :=
      hd_for.2 (cutCompl s * d) (by rwa [mul_comm])
    have hc2 : cutCapacity Y d ≤ cutCapacity Y (cutCompl s * cutCompl d) :=
      hd_for.2 (cutCompl s * cutCompl d) (by rwa [mul_comm])
    by_cases hC : cutCapacity Y (cutCompl s * d) ≤ k + 1
    · refine Or.inl ⟨cutCompl s, Set.mem_insert_of_mem _ rfl, d, hdE,
        crosses_cutCompl_left.mpr hsd, hC, ?_⟩
      rw [cutCompl_cutCompl]; omega
    · by_cases hD : cutCapacity Y (cutCompl s * cutCompl d) ≤ k + 1
      · refine Or.inl ⟨cutCompl s, Set.mem_insert_of_mem _ rfl, cutCompl d,
          cutCompl_mem_dunwoodyChain_iff.mpr hdE,
          crosses_cutCompl_left.mpr (crosses_cutCompl_right.mpr hsd), hD, ?_⟩
        simp only [cutCompl_cutCompl]; omega
      · refine Or.inr ⟨s * d, s * cutCompl d,
          (booleanRing Y).mul_mem hsB hdB, (booleanRing Y).mul_mem hsB hcdB,
          by omega, by omega, Or.inl ?_⟩
        ext w; simp only [Pi.add_apply, Pi.mul_apply, cutCompl_apply]
        rcases zmod_two_eq_zero_or_one (s w) with hsw | hsw <;>
          rcases zmod_two_eq_zero_or_one (d w) with hdw | hdw <;>
          · rw [hsw, hdw]; decide

/-- **Dicks–Dunwoody generation of $\mathcal{B}_n(Y)$**: for every connected multigraph `Y` and
`n : ℕ`, the level `dunwoodyChain Y n` generates the bounded-capacity Boolean subring
`boundedBooleanRing Y n`. -/
theorem generatesBoundedCuts_dunwoodyChain {Y : Graph α β} (hY : Y.Connected) (n : ℕ) :
    GeneratesBoundedCuts Y n (dunwoodyChain Y n) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [generatesBoundedCuts_iff]
    refine le_antisymm (Subring.closure_le.mpr (dunwoodyChain_subset_boundedBooleanRing Y n))
      (Subring.closure_le.mpr fun s ⟨hsB, hcap⟩ ↦ ?_)
    cases n with
    | zero =>
      have hcap0 : cutCapacity Y s = 0 := Nat.eq_zero_of_le_zero hcap
      rcases isConstantCut_iff.mp ((cutCapacity_eq_zero_iff_isConstantCut hY hsB).mp hcap0) with
        rfl | rfl
      · exact (Subring.closure _).zero_mem
      · exact (Subring.closure _).one_mem
    | succ k =>
      have hgen_k : Subring.closure (dunwoodyChain Y k) = boundedBooleanRing Y k :=
        ih k (Nat.lt_succ_self k)
      have h_lt : ∀ r ∈ booleanRing Y, cutCapacity Y r ≤ k →
          r ∈ Subring.closure (dunwoodyChain Y (k + 1)) := fun r hrB hrcap ↦
        Subring.closure_mono (dunwoodyChain_mono (Nat.le_succ k))
          (by rw [hgen_k]; exact subset_boundedBooleanRing Y k ⟨hrB, hrcap⟩)
      let E_k := dunwoodyChain Y k
      let E := dunwoodyChain Y (k + 1)
      let R := Subring.closure E
      have hmem_of_mem_pair : ∀ {a b : V(Y) → ZMod 2},
          b ∈ ({a, cutCompl a} : Set (V(Y) → ZMod 2)) → b ∈ R → a ∈ R := by
        intro a b hb hbR
        rcases hb with rfl | rfl
        · exact hbR
        · have heq : a = 1 - cutCompl a := by ext v; simp [cutCompl_apply]
          exact heq ▸ R.sub_mem R.one_mem hbR
      have hstep2 : ∀ r ∈ booleanRing Y, cutCapacity Y r = k + 1 →
          crossingCount r E_k = 0 → r ∈ R := by
        intro r₀ hr₀B hr₀_cap hr₀_ck
        by_contra hr₀R
        let Bad₀ := {r ∈ booleanRing Y | cutCapacity Y r = k + 1 ∧ crossingCount r E_k = 0 ∧ r ∉ R}
        let Q : ℕ → Prop := fun μ ↦ ∃ r ∈ Bad₀, crossingCount r E = μ
        have hexQ : ∃ μ, Q μ := ⟨crossingCount r₀ E, r₀, ⟨hr₀B, hr₀_cap, hr₀_ck, hr₀R⟩, rfl⟩
        obtain ⟨sm, hsmBad, hsm_μ⟩ := Nat.find_spec hexQ
        obtain ⟨hsmB, hsm_cap, hsm_ck, hsmR⟩ := hsmBad
        have hsm_pos : 0 < crossingCount sm E := by
          by_contra h0
          have h0' : crossingCount sm E = 0 := Nat.eq_zero_of_not_pos h0
          have hemp : {e ∈ E | Crosses sm e} = ∅ :=
            (Set.ncard_eq_zero (finite_crosses_of_subset_tightCuts_le hY hsmB
              (dunwoodyChain_subset_tightCuts_le hY (k + 1)))).mp h0'
          exact hsmR (mem_closure_of_isNested_dunwoodyChain hY k hgen_k h_lt hsmB hsm_cap
            fun d hdE ↦ not_crosses_iff_isNested.mp fun hcr ↦
              Set.notMem_empty d (hemp ▸ ⟨hdE, hcr⟩))
        obtain ⟨d, hdE, hsd⟩ := (Set.ncard_pos (finite_crosses_of_subset_tightCuts_le hY hsmB
          (dunwoodyChain_subset_tightCuts_le hY (k + 1)))).mp hsm_pos
        rcases opposite_corners_capacity_le_of_crosses_dunwoodyChain hsmB (le_of_eq hsm_cap) hdE
            (dunwoodyChain_subset_thinCuts Y (k + 1) hdE).2.2 hsd with
          ⟨sm', hsm'_pair, c, hcE, hsc, hcap1, hcap2⟩ | ⟨a, b, haB, hbB, hca, hcb, hab_eq⟩
        · have hsm'B : sm' ∈ booleanRing Y :=
            hsm'_pair.elim (· ▸ hsmB) (· ▸ cutCompl_mem_booleanRing hsmB)
          have hsm'_ck : crossingCount sm' E_k = 0 :=
            hsm'_pair.elim (· ▸ hsm_ck) (fun h ↦ by rw [h, crossingCount_cutCompl]; exact hsm_ck)
          have hsm'_cE : crossingCount sm' E = crossingCount sm E :=
            hsm'_pair.elim (· ▸ rfl) (fun h ↦ by rw [h, crossingCount_cutCompl])
          have hcB : c ∈ booleanRing Y := (dunwoodyChain_subset_thinCuts Y (k + 1) hcE).1
          have hsm'cB : cutCompl sm' ∈ booleanRing Y := cutCompl_mem_booleanRing hsm'B
          have hccB : cutCompl c ∈ booleanRing Y := cutCompl_mem_booleanRing hcB
          have hck1 := crossingCount_mul_prev_eq_zero hY k hsm'B hcB hsm'_ck
            (dunwoodyChain_crossingCount_prev_eq_zero hY k hcE) hsc
          have hck2 := crossingCount_mul_prev_eq_zero hY k hsm'cB hccB
            (by rw [crossingCount_cutCompl]; exact hsm'_ck)
            (by rw [crossingCount_cutCompl]
                exact dunwoodyChain_crossingCount_prev_eq_zero hY k hcE)
            (crosses_cutCompl_left.mpr (crosses_cutCompl_right.mpr hsc))
          have hclose : ∀ a : V(Y) → ZMod 2, a ∈ booleanRing Y → cutCapacity Y a ≤ k + 1 →
              crossingCount a E_k = 0 → crossingCount a E < crossingCount sm E → a ∈ R := by
            intro a haB hacap hack halt
            by_cases ha_le : cutCapacity Y a ≤ k
            · exact h_lt a haB ha_le
            · by_contra haR
              have hle_min := Nat.find_min' hexQ ⟨a, ⟨haB, by omega, hack, haR⟩, rfl⟩
              change Nat.find hexQ ≤ crossingCount a E at hle_min; omega
          have hfinE := finite_crosses_of_subset_tightCuts_le hY hsm'B
            (dunwoodyChain_subset_tightCuts_le hY (k + 1))
          have h1R := hclose (sm' * c) ((booleanRing Y).mul_mem hsm'B hcB) hcap1 hck1
            (hsm'_cE ▸ crossingCount_mul_lt_of_isNested (isNested_dunwoodyChain hY (k + 1))
              hfinE hcE hsc)
          have h2R := hclose (cutCompl sm' * cutCompl c) ((booleanRing Y).mul_mem hsm'cB hccB)
            hcap2 hck2 (by
              have hlt := crossingCount_mul_lt_of_isNested (isNested_dunwoodyChain hY (k + 1))
                (finite_crosses_of_subset_tightCuts_le hY hsm'cB
                  (dunwoodyChain_subset_tightCuts_le hY (k + 1)))
                (cutCompl_mem_dunwoodyChain_iff.mpr hcE)
                (crosses_cutCompl_left.mpr (crosses_cutCompl_right.mpr hsc))
              rwa [crossingCount_cutCompl, hsm'_cE] at hlt)
          have hsm'R : sm' ∈ R := by
            rw [← cut_add_opposite_corners sm' c]
            exact R.add_mem (R.add_mem h1R h2R)
              (Subring.subset_closure (cutCompl_mem_dunwoodyChain_iff.mpr hcE))
          exact hsmR (hmem_of_mem_pair hsm'_pair hsm'R)
        · have habR : a + b ∈ R := R.add_mem (h_lt a haB hca) (h_lt b hbB hcb)
          rcases hab_eq with h1 | h2
          · exact hsmR (h1 ▸ habR)
          · exact hsmR (hmem_of_mem_pair (Or.inr rfl) (h2 ▸ habR))
      by_cases hcap_le : cutCapacity Y s ≤ k
      · exact h_lt s hsB hcap_le
      by_contra hsR
      let Bad := {r ∈ booleanRing Y | cutCapacity Y r ≤ k + 1 ∧ r ∉ R}
      let P : ℕ → Prop := fun μ ↦ ∃ r ∈ Bad, crossingCount r E_k = μ
      have hexP : ∃ μ, P μ := ⟨crossingCount s E_k, s, ⟨hsB, hcap, hsR⟩, rfl⟩
      obtain ⟨r₀, hr₀Bad, hr₀_μ⟩ := Nat.find_spec hexP
      obtain ⟨hr₀B, hr₀_cap, hr₀R⟩ := hr₀Bad
      have hr₀_eq : cutCapacity Y r₀ = k + 1 := by
        by_contra hne; exact hr₀R (h_lt r₀ hr₀B (by omega))
      have hr₀_pos : 0 < crossingCount r₀ E_k :=
        Nat.pos_of_ne_zero fun h0 ↦ hr₀R (hstep2 r₀ hr₀B hr₀_eq h0)
      obtain ⟨d, hdE, hrd⟩ := (Set.ncard_pos (finite_crosses_of_subset_tightCuts_le hY hr₀B
        (dunwoodyChain_subset_tightCuts_le hY k))).mp hr₀_pos
      rcases opposite_corners_capacity_le_of_crosses_dunwoodyChain hr₀B hr₀_cap hdE
          (Nat.le_succ_of_le (dunwoodyChain_subset_thinCuts Y k hdE).2.2) hrd with
        ⟨r₀', hr₀'_pair, c, hcE, hrc, hcap1, hcap2⟩ | ⟨a, b, haB, hbB, hca, hcb, hab_eq⟩
      · have hr₀'B : r₀' ∈ booleanRing Y :=
          hr₀'_pair.elim (· ▸ hr₀B) (· ▸ cutCompl_mem_booleanRing hr₀B)
        have hr₀'_cEk : crossingCount r₀' E_k = crossingCount r₀ E_k :=
          hr₀'_pair.elim (· ▸ rfl) (fun h ↦ by rw [h, crossingCount_cutCompl])
        have hcB : c ∈ booleanRing Y := (dunwoodyChain_subset_thinCuts Y k hcE).1
        have hclose_k : ∀ a : V(Y) → ZMod 2, a ∈ booleanRing Y → cutCapacity Y a ≤ k + 1 →
            crossingCount a E_k < crossingCount r₀ E_k → a ∈ R := by
          intro a haB hacap halt
          by_contra haR
          have hle_min := Nat.find_min' hexP ⟨a, ⟨haB, hacap, haR⟩, rfl⟩
          change Nat.find hexP ≤ crossingCount a E_k at hle_min; omega
        have h1R := hclose_k (r₀' * c) ((booleanRing Y).mul_mem hr₀'B hcB) hcap1
          (hr₀'_cEk ▸ crossingCount_mul_lt_of_mem_dunwoodyChain hY k hr₀'B hcE hrc)
        have h2R := hclose_k (cutCompl r₀' * cutCompl c)
          ((booleanRing Y).mul_mem (cutCompl_mem_booleanRing hr₀'B) (cutCompl_mem_booleanRing hcB))
          hcap2 (by
            have hlt := crossingCount_mul_lt_of_mem_dunwoodyChain hY k
              (cutCompl_mem_booleanRing hr₀'B)
              (cutCompl_mem_dunwoodyChain_iff.mpr hcE)
              (crosses_cutCompl_left.mpr (crosses_cutCompl_right.mpr hrc))
            rwa [crossingCount_cutCompl, hr₀'_cEk] at hlt)
        have hr₀'R : r₀' ∈ R := by
          rw [← cut_add_opposite_corners r₀' c]
          exact R.add_mem (R.add_mem h1R h2R)
            (Subring.subset_closure (dunwoodyChain_mono (Nat.le_succ k)
              (cutCompl_mem_dunwoodyChain_iff.mpr hcE)))
        exact hr₀R (hmem_of_mem_pair hr₀'_pair hr₀'R)
      · have habR : a + b ∈ R := R.add_mem (h_lt a haB hca) (h_lt b hbB hcb)
        rcases hab_eq with h1 | h2
        · exact hr₀R (h1 ▸ habR)
        · exact hr₀R (hmem_of_mem_pair (Or.inr rfl) (h2 ▸ habR))

/-- **Dicks–Dunwoody generation of $\mathcal{B}(Y)$**: for every connected multigraph `Y`,
`dunwoodyUnion Y` generates the full Boolean ring `booleanRing Y`. -/
theorem generatesBooleanRing_dunwoodyUnion {Y : Graph α β} (hY : Y.Connected) :
    GeneratesBooleanRing Y (dunwoodyUnion Y) := by
  rw [generatesBooleanRing_iff]
  refine le_antisymm (Subring.closure_le.mpr (dunwoodyUnion_subset_booleanRing Y)) ?_
  rw [← iSup_boundedBooleanRing Y]
  refine iSup_le fun n ↦ ?_
  rw [← generatesBoundedCuts_iff.mp (generatesBoundedCuts_dunwoodyChain hY n)]
  exact Subring.closure_mono (dunwoodyChain_subset_dunwoodyUnion Y n)

end Generation

/-! ### 5. Group-Equivariant Tree Sets -/

section GroupEquivariance
variable {α β Γ : Type*} [Group Γ]

/-- If a group `Γ` acts on `V(Y)` via multigraph automorphisms of `Y`, then every level
`dunwoodyChain Y n` is invariant under `TreeSet.smulCut γ`. -/
@[simp, grind =] theorem image_smulCut_dunwoodyChain {Y : Graph α β} [MulAction Γ V(Y)]
    (hAut : ∀ γ : Γ, ∃ φ : Graph.Iso Y Y, φ.vertexEquiv = MulAction.toPerm γ)
    (n : ℕ) (γ : Γ) :
    smulCut γ '' dunwoodyChain Y n = dunwoodyChain Y n := by
  obtain ⟨φ, hφ⟩ := hAut γ
  rw [funext (smulCut_def γ), ← hφ, image_mapCut_dunwoodyChain]

/-- If a group `Γ` acts on `V(Y)` via multigraph automorphisms of `Y`, then `dunwoodyUnion Y`
is invariant under `TreeSet.smulCut γ`. -/
@[simp, grind =] theorem image_smulCut_dunwoodyUnion {Y : Graph α β} [MulAction Γ V(Y)]
    (hAut : ∀ γ : Γ, ∃ φ : Graph.Iso Y Y, φ.vertexEquiv = MulAction.toPerm γ)
    (γ : Γ) :
    smulCut γ '' dunwoodyUnion Y = dunwoodyUnion Y := by
  obtain ⟨φ, hφ⟩ := hAut γ
  rw [funext (smulCut_def γ), ← hφ, image_mapCut_dunwoodyUnion]

/-- **Dicks–Dunwoody `Γ`-invariant tree set in $\mathcal{B}_n(Y)$**: for any connected multigraph
`Y` and group `Γ` acting by multigraph automorphisms on `Y`, `dunwoodyChain Y n` is a
`Γ`-invariant undirected tree set generating `boundedBooleanRing Y n`. -/
theorem isUndirectedTreeSet_dunwoodyChain_smulCut {Y : Graph α β} (hY : Y.Connected)
    [MulAction Γ V(Y)]
    (hAut : ∀ γ : Γ, ∃ φ : Graph.Iso Y Y, φ.vertexEquiv = MulAction.toPerm γ)
    (n : ℕ) :
    IsUndirectedTreeSet (dunwoodyChain Y n) ∧
      GeneratesBoundedCuts Y n (dunwoodyChain Y n) ∧
      ∀ (γ : Γ) ⦃a : V(Y) → ZMod 2⦄, a ∈ dunwoodyChain Y n → smulCut γ a ∈ dunwoodyChain Y n := by
  refine ⟨isUndirectedTreeSet_dunwoodyChain hY n,
    generatesBoundedCuts_dunwoodyChain hY n, fun γ a ha ↦ ?_⟩
  rw [← image_smulCut_dunwoodyChain hAut n γ]
  exact ⟨a, ha, rfl⟩

/-- **Dicks–Dunwoody `Γ`-invariant tree set in $\mathcal{B}(Y)$**: for any connected multigraph
`Y` and group `Γ` acting by multigraph automorphisms on `Y` with finite vertex separation in
`dunwoodyUnion Y`, `dunwoodyUnion Y` is a `Γ`-invariant undirected tree set generating
`booleanRing Y`. -/
theorem isUndirectedTreeSet_dunwoodyUnion_smulCut {Y : Graph α β} (hY : Y.Connected)
    [MulAction Γ V(Y)]
    (hAut : ∀ γ : Γ, ∃ φ : Graph.Iso Y Y, φ.vertexEquiv = MulAction.toPerm γ)
    (hfin : ∀ u v : V(Y), {s : dunwoodyUnion Y | s.1 u ≠ s.1 v}.Finite) :
    IsUndirectedTreeSet (dunwoodyUnion Y) ∧
      GeneratesBooleanRing Y (dunwoodyUnion Y) ∧
      ∀ (γ : Γ) ⦃a : V(Y) → ZMod 2⦄, a ∈ dunwoodyUnion Y → smulCut γ a ∈ dunwoodyUnion Y := by
  refine ⟨isUndirectedTreeSet_dunwoodyUnion hY hfin,
    generatesBooleanRing_dunwoodyUnion hY, fun γ a ha ↦ ?_⟩
  rw [← image_smulCut_dunwoodyUnion hAut γ]
  exact ⟨a, ha, rfl⟩

end GroupEquivariance

end TreeSet
