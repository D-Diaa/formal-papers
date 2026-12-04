module

public import PaperLib.Optimization.Stochastic.ScenarioApproach.ExactFeasibility
import Mathlib.Data.List.Sort
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Helly Beta Tail Dominance in Scenario Optimization

General finite-sample reliability bounds for scenario programs over an arbitrary measurable
decision space `X` and probability uncertainty space `(Ξ, P)`:

1. **Campi–Garatti general Beta tail dominance under Helly support bound
   (`PaperLib.Optimization.campiGaratti_prob_violation_gt_le` and
   `PaperLib.Optimization.campiGaratti_prob_violation_gt_le_of_minSampleSize`)**:
   uniform-tie-breaking lifting to `Ξ × [0, 1]` and `X × [0, 1] × ([0, 1]^{2h})` reducing
   Helly-bounded compression `|(leaveOneOutSupport sol M ω)| ≤ h` to the full-support exact
   theorem, establishing `(P^N).real {ω | ε < scenarioViolationProb P Xset (sol N ω)} ≤
   scenarioBinomialTail N h ε` and the sample-size threshold guarantee `≤ β` for
   `minScenarioSampleSize h ε β ≤ N`.

## Main declarations

- `PaperLib.Optimization.campiGaratti_prob_violation_gt_le`,
  `PaperLib.Optimization.campiGaratti_prob_violation_gt_le_of_minSampleSize`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PaperLib.Optimization

section CompressionHelpers

private def removeCoordIndex {M : ℕ} (i : Fin M) (j : Fin (M - 1)) : Fin M :=
  Fin.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt i.pos))
    ((Fin.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt i.pos)).symm i).succAbove j)

private lemma removeCoordIndex_injective {M : ℕ} (i : Fin M) :
    Function.Injective (removeCoordIndex i) := fun j₁ j₂ h ↦ by
  have h' := congrArg (Fin.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt i.pos)).symm) h
  simp only [removeCoordIndex, Fin.cast_cast, Fin.cast_eq_self] at h'
  exact Fin.succAbove_right_injective h'

private lemma range_removeCoordIndex {M : ℕ} (i : Fin M) :
    Set.range (removeCoordIndex i) = ({i} : Set (Fin M))ᶜ := by
  ext m; simp only [Set.mem_range, removeCoordIndex, Set.mem_compl_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun hm ↦ ?_⟩
  · rintro ⟨j, rfl⟩ h
    have h' := congrArg (Fin.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt i.pos)).symm) h
    simp only [Fin.cast_cast, Fin.cast_eq_self] at h'; exact Fin.succAbove_ne _ j h'
  · let hM := Nat.sub_add_cancel (Nat.succ_le_of_lt i.pos)
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq
      (fun h ↦ hm (by simpa using congrArg (Fin.cast hM) h) :
        Fin.cast hM.symm m ≠ Fin.cast hM.symm i)
    exact ⟨j, by simpa [hM] using congrArg (Fin.cast hM) hj⟩

private lemma removeCoordIndex_eq_orderEmbOfFin {M : ℕ} (i : Fin M) :
    (removeCoordIndex i : Fin (M - 1) → Fin M) =
      (Finset.univ.erase i).orderEmbOfFin (by simp) := by
  apply Finset.orderEmbOfFin_unique (by simp)
  · intro j; have hmem : removeCoordIndex i j ∈ Set.range (removeCoordIndex i) := ⟨j, rfl⟩
    rw [range_removeCoordIndex i, Set.mem_compl_iff, Set.mem_singleton_iff] at hmem
    exact Finset.mem_erase.mpr ⟨hmem, Finset.mem_univ _⟩
  · intro a b hab; simp only [removeCoordIndex, Fin.lt_def, Fin.val_cast] at hab ⊢
    exact Fin.strictMono_succAbove _ hab

private lemma removeCoord_eq_subSample_erase {Ξ : Type*} {M : ℕ} (ω : Fin M → Ξ) (i : Fin M) :
    removeCoord ω i = subSample (Finset.univ.erase i) (by simp) ω :=
  funext fun j ↦ congrArg ω (congrFun (removeCoordIndex_eq_orderEmbOfFin i) j)

private lemma mem_finset_iff_orderEmbOfFin {M k : ℕ} {I : Finset (Fin M)} (hI : I.card = k)
    {x : Fin M} : x ∈ I ↔ ∃ r : Fin k, I.orderEmbOfFin hI r = x := by
  rw [← SetLike.mem_coe, ← Finset.range_orderEmbOfFin I hI, Set.mem_range]

private lemma subSample_comp_orderEmb {Ξ : Type*} {M k r : ℕ} (I : Finset (Fin M))
    (hI : I.card = k) (J : Finset (Fin k)) (hJ : J.card = r) (K : Finset (Fin M))
    (hK : K.card = r) (hmap : J.map (I.orderEmbOfFin hI).toEmbedding = K) (ω : Fin M → Ξ) :
    subSample J hJ (subSample I hI ω) = subSample K hK ω := by
  have hemb := Finset.orderEmbOfFin_unique hK
    (fun t ↦ hmap ▸ Finset.mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem J hJ t, rfl⟩)
    ((I.orderEmbOfFin hI).strictMono.comp (J.orderEmbOfFin hJ).strictMono)
  funext t; exact congrArg ω (congrFun hemb t)

private lemma exists_subSample_subset_eq {Ξ : Type*} {M k r : ℕ} (I : Finset (Fin M))
    (hI : I.card = k) {K : Finset (Fin M)} (hKI : K ⊆ I) (hK : K.card = r) :
    ∃ (J : Finset (Fin k)) (hJ : J.card = r), J.map (I.orderEmbOfFin hI).toEmbedding = K ∧
      ∀ ω : Fin M → Ξ, subSample J hJ (subSample I hI ω) = subSample K hK ω := by
  let J : Finset (Fin k) := Finset.univ.filter fun t : Fin k ↦ I.orderEmbOfFin hI t ∈ K
  have hmap : J.map (I.orderEmbOfFin hI).toEmbedding = K := by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding, J]
    refine ⟨fun ⟨_, ht, htx⟩ ↦ htx ▸ ht, fun hxK ↦ ?_⟩
    obtain ⟨t, rfl⟩ := (mem_finset_iff_orderEmbOfFin hI).mp (hKI hxK); exact ⟨t, hxK, rfl⟩
  exact ⟨J, by rw [← hK, ← hmap, Finset.card_map], hmap,
    fun ω ↦ subSample_comp_orderEmb I hI J _ K hK hmap ω⟩

private lemma subSample_erase_eq_removeCoord {Ξ : Type*} {M k : ℕ} (I : Finset (Fin M))
    (hI : I.card = k) (t : Fin k) (hIm : (I.erase (I.orderEmbOfFin hI t)).card = k - 1)
    (ω : Fin M → Ξ) :
    subSample (I.erase (I.orderEmbOfFin hI t)) hIm ω = removeCoord (subSample I hI ω) t := by
  rw [removeCoord_eq_subSample_erase]
  refine (subSample_comp_orderEmb I hI (Finset.univ.erase t) (by simp) _ hIm ?_ ω).symm
  ext x; simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
    RelEmbedding.coe_toEmbedding]
  refine ⟨fun ⟨r, hr, hrx⟩ ↦ ⟨hrx ▸ fun h ↦ hr ((I.orderEmbOfFin hI).injective h),
    hrx ▸ Finset.orderEmbOfFin_mem I hI r⟩, fun ⟨hxne, hxI⟩ ↦ ?_⟩
  obtain ⟨r, rfl⟩ := (mem_finset_iff_orderEmbOfFin hI).mp hxI
  exact ⟨r, fun h ↦ hxne (congrArg _ h), rfl⟩

private lemma sol_cast_eq {X Ξ : Type*} (sol : (M : ℕ) → (Fin M → Ξ) → X) {a b : ℕ}
    (hab : a = b) (ω : Fin a → Ξ) :
    sol a ω = sol b (fun j : Fin b ↦ ω (Fin.cast hab.symm j)) := by subst hab; rfl

private lemma measurable_of_finite_codomain {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Finite β] {f : α → β} (h : ∀ y : β, MeasurableSet (f ⁻¹' {y})) : Measurable f := fun s _ ↦ by
  rw [show f ⁻¹' s = ⋃ y ∈ s.toFinite.toFinset, f ⁻¹' {y} by ext x; simp]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun y _ ↦ h y

private lemma measureReal_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 := by
  simpa [Measure.real] using measureReal_mono (μ := μ) (Set.subset_univ s)

private lemma measurePreserving_perm {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {M : ℕ} (σ : Equiv.Perm (Fin M)) :
    MeasurePreserving (fun ω : Fin M → Ξ ↦ ω ∘ σ)
      (Measure.pi (fun _ : Fin M ↦ P)) (Measure.pi (fun _ : Fin M ↦ P)) :=
  (measurePreserving_piCongrLeft (fun _ : Fin M ↦ P) σ).symm

private lemma measurePreserving_castLE {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {k M : ℕ} (hk : k ≤ M) :
    MeasurePreserving (fun ω : Fin M → Ξ ↦ fun j : Fin k ↦ ω (Fin.castLE hk j))
      (Measure.pi (fun _ : Fin M ↦ P)) (Measure.pi (fun _ : Fin k ↦ P)) :=
  (measurePreserving_fst.comp (measurePreserving_sumPiEquivProdPi
    (fun _ : Fin k ⊕ Fin (M - k) ↦ P))).comp (measurePreserving_piCongrLeft
      (fun _ : Fin M ↦ P) (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk)))).symm

private lemma measurePreserving_comp_injective {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {k M : ℕ} (f : Fin k → Fin M) (hf : Function.Injective f) :
    MeasurePreserving (fun ω : Fin M → Ξ ↦ ω ∘ f)
      (Measure.pi (fun _ : Fin M ↦ P)) (Measure.pi (fun _ : Fin k ↦ P)) := by
  have hk : k ≤ M := by simpa using Fintype.card_le_of_injective f hf
  let I : Finset (Fin M) := Finset.univ.image f
  have hI : I.card = k := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  let Ic : Finset (Fin M) := Finset.univ \ I
  have hIc : Ic.card = M - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ,
      Fintype.card_fin, hI]
  let σFun : Fin M → Fin M := fun m ↦
    if hm : m.1 < k then f ⟨m.1, hm⟩ else Ic.orderEmbOfFin hIc ⟨m.1 - k, by omega⟩
  have hσInj : Function.Injective σFun := fun a b hab ↦ by
    dsimp only [σFun] at hab; split_ifs at hab with ha hb hb
    · ext; simpa using congrArg Fin.val (hf hab)
    · exfalso; have h1 : f ⟨a.1, ha⟩ ∈ I := Finset.mem_image_of_mem f (Finset.mem_univ _)
      rw [hab] at h1; exact (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem Ic hIc _)).2 h1
    · exfalso; have h2 : f ⟨b.1, hb⟩ ∈ I := Finset.mem_image_of_mem f (Finset.mem_univ _)
      rw [← hab] at h2; exact (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem Ic hIc _)).2 h2
    · have hval : a.1 - k = b.1 - k := congrArg Fin.val ((Ic.orderEmbOfFin hIc).injective hab)
      have _ha' := Nat.le_of_not_lt ha; have _hb' := Nat.le_of_not_lt hb; ext; omega
  let σ := Equiv.ofBijective σFun ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hσInj, rfl⟩)
  rw [show (fun ω : Fin M → Ξ ↦ ω ∘ f) =
      (fun η : Fin M → Ξ ↦ fun j : Fin k ↦ η (Fin.castLE hk j)) ∘ (fun ω ↦ ω ∘ σ) by
    funext ω j; dsimp [σ, σFun]; simp [j.2]]
  exact (measurePreserving_castLE hk).comp (measurePreserving_perm σ)

private lemma measurePreserving_subSample {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {M k : ℕ} (I : Finset (Fin M)) (hI : I.card = k) :
    MeasurePreserving (subSample (Ξ := Ξ) I hI)
      (Measure.pi (fun _ : Fin M ↦ P)) (Measure.pi (fun _ : Fin k ↦ P)) :=
  measurePreserving_comp_injective (I.orderEmbOfFin hI) (I.orderEmbOfFin hI).injective

private lemma measurableSet_feasibleFiber {X Ξ : Type*} [MeasurableSpace X] [MeasurableSpace Ξ]
    {Xset : Ξ → Set X} (hXset : MeasurableSet {p : X × Ξ | p.1 ∈ Xset p.2}) (x : X) :
    MeasurableSet {ξ : Ξ | x ∈ Xset ξ} :=
  hXset.preimage (measurable_const.prodMk measurable_id)

end CompressionHelpers

/-! ### 1. Campi–Garatti general Beta tail dominance under Helly support bound -/

section HellyDominance

private noncomputable def unitUniform : Measure ℝ := Measure.restrict volume (Icc (0 : ℝ) 1)

private instance : IsProbabilityMeasure unitUniform where
  measure_univ := by simp [unitUniform, Real.volume_Icc]

private lemma unitUniform_ae_mem_Ioo : ∀ᵐ u ∂unitUniform, u ∈ Ioo (0 : ℝ) 1 := by
  rw [unitUniform, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(volume : Measure ℝ).ae_ne 0, (volume : Measure ℝ).ae_ne 1] with u hu0 hu1 hu
  exact ⟨lt_of_le_of_ne hu.1 hu0.symm, lt_of_le_of_ne hu.2 hu1⟩

private lemma pi_unitUniform_ae_injective (M : ℕ) :
    ∀ᵐ u ∂Measure.pi (fun _ : Fin M ↦ unitUniform), Function.Injective u := by
  have hpair : ∀ i j : Fin M, i ≠ j →
      ∀ᵐ u ∂Measure.pi (fun _ : Fin M ↦ unitUniform), u i ≠ u j := fun i j hij ↦ by
    let f : Fin 2 → Fin M := ![i, j]
    have hf : Function.Injective f := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp [f, hij, hij.symm] at hab ⊢
    have hdiag : (unitUniform.prod unitUniform) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
      rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd),
        lintegral_congr_ae (ae_of_all _ fun x ↦ ?_), lintegral_zero]
      rw [show Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} by ext y; simp [eq_comm]]
      simp [unitUniform]
    have hnull : (Measure.pi (fun _ : Fin M ↦ unitUniform)) {u | u i = u j} = 0 := by
      rw [show {u : Fin M → ℝ | u i = u j} = ((MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)) ∘
            fun u : Fin M → ℝ ↦ u ∘ f) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} by ext u; simp [f],
        ((measurePreserving_piFinTwo (fun _ : Fin 2 ↦ unitUniform)).comp
          (measurePreserving_comp_injective (P := unitUniform) f hf)).measure_preimage
          (measurableSet_eq_fun measurable_fst measurable_snd).nullMeasurableSet, hdiag]
    exact ae_iff.mpr (by simpa [ne_eq, not_not] using hnull)
  have hall : ∀ᵐ u ∂Measure.pi (fun _ : Fin M ↦ unitUniform),
      ∀ i j : Fin M, i ≠ j → u i ≠ u j := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · subst hij; exact ae_of_all _ fun _ h ↦ absurd rfl h
    · exact (hpair i j hij).mono fun _ hu _ ↦ hu
  exact hall.mono fun _ hu _ _ heq ↦ by_contra fun hij ↦ hu _ _ hij heq

private structure LexFin {M : ℕ} (u : Fin M → ℝ) where val : Fin M

private instance {M : ℕ} (u : Fin M → ℝ) : Preorder (LexFin u) where
  le a b := u a.val < u b.val ∨ (u a.val = u b.val ∧ a.val ≤ b.val)
  le_refl _ := Or.inr ⟨rfl, le_rfl⟩
  le_trans _ _ _ hab hbc := by
    rcases hab with h1 | ⟨e1, l1⟩ <;> rcases hbc with h2 | ⟨e2, l2⟩
    exacts [Or.inl (h1.trans h2), Or.inl (e2 ▸ h1), Or.inl (e1 ▸ h2),
      Or.inr ⟨e1.trans e2, l1.trans l2⟩]

private noncomputable instance {M : ℕ} (u : Fin M → ℝ) : LinearOrder (LexFin u) where
  le_antisymm _ _ hab hba := by
    rcases hab with h1 | ⟨e1, l1⟩ <;> rcases hba with h2 | ⟨e2, l2⟩
    exacts [absurd (h1.trans h2) (lt_irrefl _), absurd (e2 ▸ h1) (lt_irrefl _),
      absurd (e1 ▸ h2) (lt_irrefl _), congrArg LexFin.mk (le_antisymm l1 l2)]
  le_total a b := by
    rcases lt_trichotomy (u a.val) (u b.val) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a.val b.val with lab | lba
      exacts [Or.inl (Or.inr ⟨h, lab⟩), Or.inr (Or.inr ⟨h.symm, lba⟩)]
    · exact Or.inr (Or.inl h)
  toDecidableLE := Classical.decRel _

private noncomputable def lexSort {M : ℕ} (C : Finset (Fin M)) (u : Fin M → ℝ) : List (Fin M) :=
  ((C.image (fun i : Fin M ↦ (⟨i⟩ : LexFin u))).sort (· ≤ ·)).map LexFin.val

private lemma lexSort_length {M : ℕ} (C : Finset (Fin M)) (u : Fin M → ℝ) :
    (lexSort C u).length = C.card := by
  simp [lexSort, Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg LexFin.val h)]

private lemma lexSort_nodup {M : ℕ} (C : Finset (Fin M)) (u : Fin M → ℝ) : (lexSort C u).Nodup :=
  (Finset.sort_nodup (r := (· ≤ ·)) _).map fun a b h ↦ by cases a; cases b; cases h; rfl

private lemma mem_lexSort {M : ℕ} (C : Finset (Fin M)) (u : Fin M → ℝ) (i : Fin M) :
    i ∈ lexSort C u ↔ i ∈ C := by simp [lexSort, Finset.mem_sort]

private lemma lexSort_perm_toList {M : ℕ} (C : Finset (Fin M)) (u : Fin M → ℝ) :
    (lexSort C u).Perm C.toList := by
  have hp1 := Finset.sort_perm_toList (C.image (fun i : Fin M ↦ (⟨i⟩ : LexFin u))) (· ≤ ·)
  have hp2 :
      ((C.image (fun i : Fin M ↦ (⟨i⟩ : LexFin u))).toList.map LexFin.val).Perm C.toList := by
    rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, Finset.coe_toList, Finset.coe_toList,
      Finset.image_val, Multiset.dedup_map_of_injective (fun _ _ h ↦ congrArg LexFin.val h),
      Multiset.map_map]; simp
  exact (hp1.map LexFin.val).trans hp2

private lemma lexSort_pairwise_le {M : ℕ} (C : Finset (Fin M)) (u : Fin M → ℝ) :
    ((lexSort C u).map u).Pairwise (· ≤ ·) := by
  rw [lexSort, List.map_map, List.pairwise_map]
  exact (Finset.pairwise_sort _ (· ≤ ·)).imp fun h ↦ by
    rcases h with hlt | ⟨heq, _⟩; exacts [hlt.le, heq.le]

private lemma lexSort_eq_of_perm {M : ℕ} (u : Fin M → ℝ) {l₁ l₂ : List (Fin M)}
    (hperm : l₁.Perm l₂) (h1 : l₁.Pairwise fun a b ↦ u a < u b ∨ (u a = u b ∧ a ≤ b))
    (h2 : l₂.Pairwise fun a b ↦ u a < u b ∨ (u a = u b ∧ a ≤ b)) : l₁ = l₂ :=
  hperm.eq_of_pairwise (fun _ _ _ _ hab hba ↦ congrArg LexFin.val
    ((inferInstance : Std.Antisymm (fun a b : LexFin u ↦ a ≤ b)).antisymm ⟨_⟩ ⟨_⟩ hab hba)) h1 h2

private lemma lexSort_erase_eq {M : ℕ} (C : Finset (Fin M)) (u : Fin M → ℝ) (m : Fin M) :
    lexSort (C.erase m) u = (lexSort C u).erase m := by
  have h1 : (lexSort (C.erase m) u).Pairwise fun a b ↦ u a < u b ∨ (u a = u b ∧ a ≤ b) := by
    rw [lexSort, List.pairwise_map]; exact Finset.pairwise_sort _ (· ≤ ·)
  have her_map : ∀ l : List (LexFin u),
      (l.map LexFin.val).erase m = (l.erase ⟨m⟩).map LexFin.val := fun l ↦ by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.erase_cons]; by_cases hxm : x.val == m
      · simp [hxm, show x == (⟨m⟩ : LexFin u) from
          beq_iff_eq.mpr (congrArg LexFin.mk (beq_iff_eq.mp hxm))]
      · have hxm' : ¬ x == (⟨m⟩ : LexFin u) := fun h ↦
          hxm (beq_iff_eq.mpr (congrArg LexFin.val (beq_iff_eq.mp h)))
        simp [hxm, hxm', ih]
  have h2 : ((lexSort C u).erase m).Pairwise fun a b ↦ u a < u b ∨ (u a = u b ∧ a ≤ b) := by
    rw [lexSort, her_map, List.pairwise_map]; exact (Finset.pairwise_sort _ (· ≤ ·)).erase _
  have hp3 : (C.erase m).toList.Perm (C.toList.erase m) := by
    rw [← Multiset.coe_eq_coe, Finset.coe_toList, Finset.erase_val, ← Multiset.coe_erase,
      Finset.coe_toList]
  exact lexSort_eq_of_perm u ((lexSort_perm_toList (C.erase m) u).trans
    (hp3.trans ((lexSort_perm_toList C u).erase m).symm)) h1 h2

private noncomputable def augThreshold (h M : ℕ) (S : Finset (Fin M)) (u : Fin M → ℝ) : ℝ :=
  if h ≤ S.card then 0 else
    let L := lexSort (Finset.univ \ S) u
    if hlen : h - S.card - 1 < L.length then u (L[h - S.card - 1]'hlen) else 0

private noncomputable def augIdxList (h M : ℕ) (S : Finset (Fin M)) (u : Fin M → ℝ) :
    List (Fin M) :=
  lexSort S u ++ (lexSort (Finset.univ \ S) u).take (h - S.card - 1)

private noncomputable def augPadding (h M : ℕ) (S : Finset (Fin M)) (u : Fin M → ℝ) :
    Fin (2 * h) → ℝ :=
  if h ≤ S.card then fun _ ↦ 0 else
    let τ := augThreshold h M S u; let vals := (augIdxList h M S u).map u
    fun q : Fin (2 * h) ↦ if hq : q.1 < vals.length then vals[q.1]'hq else τ

private lemma measurable_of_finite_partition {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Finite β] [MeasurableSingletonClass β] (idx : α → β)
    (hidx : Measurable idx) (branch : β → α → ℝ) (hbr : ∀ b, Measurable (branch b)) :
    Measurable (fun a ↦ branch (idx a) a) := by
  classical
  let _ := Fintype.ofFinite β
  rw [show (fun a ↦ branch (idx a) a) =
      fun a ↦ ∑ b ∈ (Finset.univ : Finset β), (idx ⁻¹' {b}).indicator (branch b) a by
    funext a; rw [Finset.sum_eq_single (idx a)]
    · simp
    · intro b _ hne; simp [indicator_of_notMem, Ne.symm hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem]
  exact Finset.measurable_sum _ fun b _ ↦ (hbr b).indicator (hidx (measurableSet_singleton b))

private lemma measurable_rels (M : ℕ) :
    Measurable (fun (u : Fin M → ℝ) (p : Fin M × Fin M) ↦
      decide (u p.1 < u p.2 ∨ (u p.1 = u p.2 ∧ p.1 ≤ p.2))) := by
  refine measurable_of_finite_codomain fun b ↦ ?_
  let pred : Fin M × Fin M → Set (Fin M → ℝ) := fun p ↦
    {u : Fin M → ℝ | u p.1 < u p.2 ∨ (u p.1 = u p.2 ∧ p.1 ≤ p.2)}
  have hpred : ∀ p, MeasurableSet (pred p) := fun p ↦
    (measurableSet_lt (measurable_pi_apply p.1) (measurable_pi_apply p.2)).union
      ((measurableSet_eq_fun (f := fun u : Fin M → ℝ ↦ u p.1) (g := fun u : Fin M → ℝ ↦ u p.2)
        (measurable_pi_apply p.1) (measurable_pi_apply p.2)).inter (MeasurableSet.const _))
  rw [show (fun (u : Fin M → ℝ) (p : Fin M × Fin M) ↦
      decide (u p.1 < u p.2 ∨ (u p.1 = u p.2 ∧ p.1 ≤ p.2))) ⁻¹' ({b} : Set (Fin M × Fin M → Bool)) =
      (⋂ p ∈ (Finset.univ.filter fun p : Fin M × Fin M ↦ b p = true), pred p) ∩
      (⋂ p ∈ (Finset.univ.filter fun p : Fin M × Fin M ↦ b p = false), (pred p)ᶜ) by
    ext u; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter,
      Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq, funext_iff, pred, mem_compl_iff]
    refine ⟨fun hb ↦ ⟨fun p hp ↦ ?_, fun p hp hle ↦ ?_⟩, fun ⟨h1, h2⟩ p ↦ ?_⟩
    · have hbp := hb p; rw [hp] at hbp; exact of_decide_eq_true hbp
    · have hbp := hb p; rw [hp] at hbp; exact absurd (decide_eq_true hle) (by simp [hbp])
    · cases hbp : b p with
      | true => exact decide_eq_true (h1 p hbp)
      | false => exact decide_eq_false (h2 p hbp)]
  exact (MeasurableSet.biInter (Finset.countable_toSet _) fun p _ ↦ hpred p).inter
    (MeasurableSet.biInter (Finset.countable_toSet _) fun p _ ↦ (hpred p).compl)

private lemma measurable_lexSortVec {M : ℕ} (C : Finset (Fin M)) :
    Measurable (fun (u : Fin M → ℝ) (r : Fin C.card) ↦
      (lexSort C u)[r.1]'(by rw [lexSort_length]; exact r.2)) := by
  classical
  let rels : (Fin M → ℝ) → (Fin M × Fin M → Bool) := fun u p ↦
    decide (u p.1 < u p.2 ∨ (u p.1 = u p.2 ∧ p.1 ≤ p.2))
  let vecMap : (Fin M → ℝ) → (Fin C.card → Fin M) := fun u r ↦
    (lexSort C u)[r.1]'(by rw [lexSort_length]; exact r.2)
  have hfactor : ∀ u₁ u₂ : Fin M → ℝ, rels u₁ = rels u₂ → vecMap u₁ = vecMap u₂ :=
    fun u₁ u₂ hr ↦ by
      have hiff : ∀ i j : Fin M, (u₁ i < u₁ j ∨ (u₁ i = u₁ j ∧ i ≤ j)) ↔
          (u₂ i < u₂ j ∨ (u₂ i = u₂ j ∧ i ≤ j)) := fun i j ↦ by
        simpa [rels, decide_eq_true_eq] using
          congrArg (fun b : Bool ↦ b = true) (congrFun hr (i, j))
      have hlist := lexSort_eq_of_perm u₂
        ((lexSort_perm_toList C u₁).trans (lexSort_perm_toList C u₂).symm)
        (by rw [lexSort, List.pairwise_map]
            exact (Finset.pairwise_sort _ (· ≤ ·)).imp fun h ↦ (hiff _ _).mp h)
        (by rw [lexSort, List.pairwise_map]; exact Finset.pairwise_sort _ (· ≤ ·))
      funext r; simp [vecMap, hlist]
  refine measurable_of_finite_codomain fun v₀ ↦ ?_
  let fiber := Finset.univ.filter fun b : Fin M × Fin M → Bool ↦
    ∃ u₀ : Fin M → ℝ, rels u₀ = b ∧ vecMap u₀ = v₀
  rw [show vecMap ⁻¹' ({v₀} : Set (Fin C.card → Fin M)) = ⋃ b ∈ fiber, rels ⁻¹' {b} by
    ext u; simp only [mem_preimage, mem_singleton_iff, mem_iUnion, exists_prop, fiber,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hu ↦ ⟨rels u, ⟨u, rfl, hu⟩, rfl⟩,
      fun ⟨b, ⟨u₀, hb₀, hv₀⟩, hbu⟩ ↦ hv₀ ▸ hfactor u u₀ (hbu.trans hb₀.symm)⟩]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun b _ ↦
    measurable_rels M (measurableSet_singleton b)

private lemma measurable_augThreshold (h M : ℕ) (S : Finset (Fin M)) :
    Measurable (augThreshold h M S) := by
  by_cases hSh : h ≤ S.card
  · unfold augThreshold; simp [hSh]
  · let C := Finset.univ \ S
    let vecMap := fun (u : Fin M → ℝ) (r : Fin C.card) ↦
      (lexSort C u)[r.1]'(by rw [lexSort_length]; exact r.2)
    rw [show augThreshold h M S = fun u ↦
        if hlen : h - S.card - 1 < C.card then u (vecMap u ⟨h - S.card - 1, hlen⟩) else 0 by
      funext u; dsimp only [augThreshold]; rw [ite_eq_right hSh]
      by_cases hlen : h - S.card - 1 < C.card
      · have hlen' : h - S.card - 1 < (lexSort C u).length := by rwa [lexSort_length]
        rw [dite_eq_left hlen', dite_eq_left hlen]
      · have hlen' : ¬ h - S.card - 1 < (lexSort C u).length := by rwa [lexSort_length]
        rw [dite_eq_right hlen', dite_eq_right hlen]]
    refine measurable_of_finite_partition vecMap (measurable_lexSortVec C)
      (fun v u ↦ if hlen : h - S.card - 1 < C.card then u (v ⟨h - S.card - 1, hlen⟩) else 0)
      fun v ↦ ?_
    split_ifs with hlen; exacts [measurable_pi_apply _, measurable_const]

private lemma measurable_augPadding (h M : ℕ) (S : Finset (Fin M)) :
    Measurable (augPadding h M S) := by
  refine Measurable.of_eval fun q ↦ ?_
  by_cases hSh : h ≤ S.card
  · simp [augPadding, hSh]
  · let C := Finset.univ \ S; let kTot := S.card + min (h - S.card - 1) C.card
    let idxVec : (Fin M → ℝ) → (Fin kTot → Fin M) := fun u r ↦
      (augIdxList h M S u)[r.1]'(by simp [augIdxList, lexSort_length, C, kTot])
    have hidx : Measurable idxVec := by
      let combine : (Fin S.card → Fin M) × (Fin C.card → Fin M) → (Fin kTot → Fin M) := fun p r ↦
        if hr : r.1 < S.card then p.1 ⟨r.1, hr⟩
        else p.2 ⟨r.1 - S.card, by have := r.2; dsimp [kTot] at this; omega⟩
      rw [show idxVec = combine ∘ (fun u ↦
          (fun r : Fin S.card ↦ (lexSort S u)[r.1]'(by rw [lexSort_length]; exact r.2),
           fun r : Fin C.card ↦ (lexSort C u)[r.1]'(by rw [lexSort_length]; exact r.2))) by
        funext u r; simp only [Function.comp_apply, combine, idxVec, augIdxList]
        split_ifs with hr
        · rw [List.getElem_append_left (by rw [lexSort_length]; exact hr)]
        · rw [List.getElem_append_right (by rw [lexSort_length]; omega)]
          simp [C, lexSort_length, List.getElem_take]]
      exact (measurable_of_countable combine).comp
        ((measurable_lexSortVec S).prodMk (measurable_lexSortVec C))
    rw [show (fun u ↦ augPadding h M S u q) = fun u ↦
        if hq : q.1 < kTot then u (idxVec u ⟨q.1, hq⟩) else augThreshold h M S u by
      funext u; dsimp only [augPadding]; rw [ite_eq_right hSh]
      have hlen : ((augIdxList h M S u).map u).length = kTot := by
        simp [augIdxList, lexSort_length, C, kTot]
      by_cases hq : q.1 < kTot
      · have hq' : q.1 < ((augIdxList h M S u).map u).length := hlen.symm ▸ hq
        rw [dite_eq_left hq', dite_eq_left hq]; simp [idxVec]
      · have hq' : ¬ q.1 < ((augIdxList h M S u).map u).length := hlen.symm ▸ hq
        rw [dite_eq_right hq', dite_eq_right hq]]
    refine measurable_of_finite_partition idxVec hidx
      (fun v u ↦ if hq : q.1 < kTot then u (v ⟨q.1, hq⟩) else augThreshold h M S u) fun v ↦ ?_
    split_ifs with hq; exacts [measurable_pi_apply _, measurable_augThreshold h M S]

private noncomputable def augXset {X Ξ : Type*} (Xset : Ξ → Set X) (h : ℕ) :
    Ξ × ℝ → Set (X × ℝ × (Fin (2 * h) → ℝ)) :=
  fun p ↦ {y | y.1 ∈ Xset p.1 ∧ (y.2.1 ≤ p.2 ∨ ∃ q : Fin (2 * h), p.2 = y.2.2 q)}

private noncomputable def augSol {X Ξ : Type*} (sol : (M : ℕ) → (Fin M → Ξ) → X) (h M : ℕ)
    (ω' : Fin M → Ξ × ℝ) : X × ℝ × (Fin (2 * h) → ℝ) :=
  let ω : Fin M → Ξ := fun i ↦ (ω' i).1; let u : Fin M → ℝ := fun i ↦ (ω' i).2
  let S := leaveOneOutSupport sol M ω; (sol M ω, augThreshold h M S u, augPadding h M S u)

private lemma measurableEq_augSpace {X : Type*} [MeasurableSpace X] [MeasurableEq X] (h : ℕ) :
    MeasurableEq (X × ℝ × (Fin (2 * h) → ℝ)) := ⟨by
  rw [show Set.diagonal (X × ℝ × (Fin (2 * h) → ℝ)) =
      {p | p.1.1 = p.2.1} ∩ ({p | p.1.2.1 = p.2.2.1} ∩
        ⋂ q : Fin (2 * h), {p | p.1.2.2 q = p.2.2.2 q}) by
    ext ⟨a, b⟩; simp [Set.diagonal, Prod.ext_iff, funext_iff]]
  exact (measurableSet_eq_fun (measurable_fst.comp measurable_fst)
      (measurable_fst.comp measurable_snd)).inter
    ((measurableSet_eq_fun ((measurable_fst.comp measurable_snd).comp measurable_fst)
      ((measurable_fst.comp measurable_snd).comp measurable_snd)).inter
      (MeasurableSet.iInter fun q ↦ measurableSet_eq_fun
        ((measurable_pi_apply q).comp ((measurable_snd.comp measurable_snd).comp measurable_fst))
        ((measurable_pi_apply q).comp ((measurable_snd.comp measurable_snd).comp measurable_snd))))⟩

private lemma measurableSet_augXset {X Ξ : Type*} [MeasurableSpace X] [MeasurableSpace Ξ]
    {Xset : Ξ → Set X} (hXset : MeasurableSet {p : X × Ξ | p.1 ∈ Xset p.2}) (h : ℕ) :
    MeasurableSet {p : (X × ℝ × (Fin (2 * h) → ℝ)) × (Ξ × ℝ) | p.1 ∈ augXset Xset h p.2} := by
  have h3 : MeasurableSet {p : (X × ℝ × (Fin (2 * h) → ℝ)) × (Ξ × ℝ) |
      ∃ q : Fin (2 * h), p.2.2 = p.1.2.2 q} := by
    rw [show {p : (X × ℝ × (Fin (2 * h) → ℝ)) × (Ξ × ℝ) | ∃ q : Fin (2 * h), p.2.2 = p.1.2.2 q} =
        ⋃ q : Fin (2 * h), {p | p.2.2 = p.1.2.2 q} by ext p; simp]
    exact MeasurableSet.iUnion fun q ↦ measurableSet_eq_fun (measurable_snd.comp measurable_snd)
      ((measurable_pi_apply q).comp ((measurable_snd.comp measurable_snd).comp measurable_fst))
  exact (hXset.preimage
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).inter
    ((measurableSet_le ((measurable_fst.comp measurable_snd).comp measurable_fst)
      (measurable_snd.comp measurable_snd)).union h3)

private lemma scenarioViolationProb_le_aug {X Ξ : Type*} [MeasurableSpace X] [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {Xset : Ξ → Set X}
    (hXset : MeasurableSet {p : X × Ξ | p.1 ∈ Xset p.2}) {h : ℕ} (x : X) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (s : Fin (2 * h) → ℝ) :
    scenarioViolationProb P Xset x ≤
      scenarioViolationProb (P.prod unitUniform) (augXset Xset h) (x, τ, s) := by
  rw [scenarioViolationProb_eq_one_sub P (measurableSet_feasibleFiber hXset x),
    scenarioViolationProb_eq_one_sub (P.prod unitUniform)
      (measurableSet_feasibleFiber (measurableSet_augXset hXset h) (x, τ, s))]
  simp only [Measure.real] at *
  rw [show {p : Ξ × ℝ | (x, τ, s) ∈ augXset Xset h p} =
      {ξ : Ξ | x ∈ Xset ξ} ×ˢ {u : ℝ | τ ≤ u ∨ ∃ q : Fin (2 * h), u = s q} by
    ext ⟨ξ, u⟩; simp [augXset], Measure.prod_prod, ENNReal.toReal_mul]
  have hu_le : (unitUniform {u : ℝ | τ ≤ u ∨ ∃ q : Fin (2 * h), u = s q}).toReal ≤ 1 - τ := by
    have hnull' : unitUniform (Set.range s) = 0 := by
      dsimp only [unitUniform]; rw [Measure.restrict_apply' measurableSet_Icc]
      exact measure_mono_null Set.inter_subset_left ((Set.finite_range s).measure_zero volume)
    rw [show {u : ℝ | τ ≤ u ∨ ∃ q : Fin (2 * h), u = s q} = Set.Ici τ ∪ Set.range s by
      ext u; simp [eq_comm]]
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (by
      simpa [hnull'] using
        measure_union_le (μ := unitUniform) (Set.Ici τ) (Set.range s))).trans_eq ?_
    dsimp only [unitUniform]; rw [Measure.restrict_apply measurableSet_Ici,
      show Set.Ici τ ∩ Icc (0 : ℝ) 1 = Icc τ 1 by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
        exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hτ.1.trans h1, h2⟩⟩,
      Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hτ.2)]
  have hP_nonneg : 0 ≤ (P {ξ : Ξ | x ∈ Xset ξ}).toReal := ENNReal.toReal_nonneg
  have hmul := mul_le_mul_of_nonneg_left hu_le hP_nonneg; nlinarith [hτ.1, hP_nonneg]

private lemma measurable_augSol {X Ξ : Type*} [MeasurableSpace X] [MeasurableEq X]
    [MeasurableSpace Ξ] {sol : (M : ℕ) → (Fin M → Ξ) → X}
    (hMeas : ∀ M : ℕ, Measurable (sol M)) (h M : ℕ) : Measurable (augSol sol h M) := by
  let proj₁ : (Fin M → Ξ × ℝ) → (Fin M → Ξ) := fun ω' i ↦ (ω' i).1
  let proj₂ : (Fin M → Ξ × ℝ) → (Fin M → ℝ) := fun ω' i ↦ (ω' i).2
  have hp₁ : Measurable proj₁ :=
    Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have hp₂ : Measurable proj₂ :=
    Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  have hS : Measurable (fun ω' : Fin M → Ξ × ℝ ↦ leaveOneOutSupport sol M (proj₁ ω')) :=
    (measurable_leaveOneOutSupport (hMeas (M - 1)) (hMeas M)).comp hp₁
  exact ((hMeas M).comp hp₁).prodMk ((measurable_of_finite_partition _ hS
    (fun S ω' ↦ augThreshold h M S (proj₂ ω'))
    fun S ↦ (measurable_augThreshold h M S).comp hp₂).prodMk
    (Measurable.of_eval fun q ↦ measurable_of_finite_partition _ hS
      (fun S ω' ↦ augPadding h M S (proj₂ ω') q)
      fun S ↦ ((measurable_pi_apply q).comp (measurable_augPadding h M S)).comp hp₂))

private lemma sorted_list_map_eq {M₁ M₂ : ℕ} (S₁ : Finset (Fin M₁)) (S₂ : Finset (Fin M₂))
    (u₁ : Fin M₁ → ℝ) (u₂ : Fin M₂ → ℝ) (hval : S₁.val.map u₁ = S₂.val.map u₂) :
    (lexSort S₁ u₁).map u₁ = (lexSort S₂ u₂).map u₂ := by
  have hp3 : (S₁.toList.map u₁).Perm (S₂.toList.map u₂) := by
    rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, ← Multiset.map_coe, Finset.coe_toList,
      Finset.coe_toList, hval]
  exact (((lexSort_perm_toList S₁ u₁).map u₁).trans
    (hp3.trans ((lexSort_perm_toList S₂ u₂).map u₂).symm)).eq_of_pairwise'
    (lexSort_pairwise_le S₁ u₁) (lexSort_pairwise_le S₂ u₂)

private lemma augThreshold_eq_of_take_eq {h M₁ M₂ : ℕ} (S₁ : Finset (Fin M₁)) (S₂ : Finset (Fin M₂))
    (u₁ : Fin M₁ → ℝ) (u₂ : Fin M₂ → ℝ) (hcard : S₁.card = S₂.card)
    (hL : ((lexSort (Finset.univ \ S₁) u₁).take (h - S₁.card)).map u₁ =
      ((lexSort (Finset.univ \ S₂) u₂).take (h - S₂.card)).map u₂) :
    augThreshold h M₁ S₁ u₁ = augThreshold h M₂ S₂ u₂ := by
  unfold augThreshold; rw [hcard]; split_ifs with hSh
  · rfl
  · have hlen_eq : (lexSort (Finset.univ \ S₁) u₁).length = (lexSort (Finset.univ \ S₂) u₂).length ∨
        (h - S₂.card ≤ (lexSort (Finset.univ \ S₁) u₁).length ∧
         h - S₂.card ≤ (lexSort (Finset.univ \ S₂) u₂).length) := by
      have hlen1 := congrArg List.length hL
      simp only [List.length_map, List.length_take, hcard] at hlen1; omega
    by_cases hlen : h - S₂.card - 1 < (lexSort (Finset.univ \ S₂) u₂).length
    · have hlen' : h - S₂.card - 1 < (lexSort (Finset.univ \ S₁) u₁).length := by omega
      rw [dite_eq_left hlen', dite_eq_left hlen]
      have hget := congrArg (fun l : List ℝ ↦ l[h - S₂.card - 1]?) hL
      rw [List.getElem?_eq_getElem (by simp [List.length_take, hcard]; omega),
        List.getElem?_eq_getElem (by simp [List.length_take]; omega)] at hget
      simpa [List.getElem_map, List.getElem_take, hcard] using Option.some.inj hget
    · have hlen' : ¬ h - S₂.card - 1 < (lexSort (Finset.univ \ S₁) u₁).length := by omega
      rw [dite_eq_right hlen', dite_eq_right hlen]

private lemma augPadding_eq_of_take_eq {h M₁ M₂ : ℕ} (S₁ : Finset (Fin M₁)) (S₂ : Finset (Fin M₂))
    (u₁ : Fin M₁ → ℝ) (u₂ : Fin M₂ → ℝ) (hcard : S₁.card = S₂.card)
    (hS : (lexSort S₁ u₁).map u₁ = (lexSort S₂ u₂).map u₂)
    (hL : ((lexSort (Finset.univ \ S₁) u₁).take (h - S₁.card)).map u₁ =
      ((lexSort (Finset.univ \ S₂) u₂).take (h - S₂.card)).map u₂) :
    augPadding h M₁ S₁ u₁ = augPadding h M₂ S₂ u₂ := by
  have hτ := augThreshold_eq_of_take_eq (h := h) S₁ S₂ u₁ u₂ hcard hL
  have htake_pred : ((lexSort (Finset.univ \ S₁) u₁).take (h - S₁.card - 1)).map u₁ =
      ((lexSort (Finset.univ \ S₂) u₂).take (h - S₂.card - 1)).map u₂ := by
    have h1 : (lexSort (Finset.univ \ S₁) u₁).take (h - S₁.card - 1) =
        ((lexSort (Finset.univ \ S₁) u₁).take (h - S₁.card)).take (h - S₁.card - 1) := by
      rw [List.take_take, min_eq_left (by omega)]
    have h2 : (lexSort (Finset.univ \ S₂) u₂).take (h - S₂.card - 1) =
        ((lexSort (Finset.univ \ S₂) u₂).take (h - S₂.card)).take (h - S₂.card - 1) := by
      rw [List.take_take, min_eq_left (by omega)]
    conv_lhs => rw [h1, List.map_take, hL, hcard]
    conv_rhs => rw [h2, List.map_take]
  have hvals : (augIdxList h M₁ S₁ u₁).map u₁ = (augIdxList h M₂ S₂ u₂).map u₂ := by
    simp only [augIdxList, List.map_append]; rw [hS, htake_pred]
  funext q; simp only [augPadding, hcard, hτ, hvals]

private lemma augSol_eq_of_card_ge {X Ξ : Type*} {sol : (M : ℕ) → (Fin M → Ξ) → X}
    {h M₁ M₂ : ℕ} (ω₁ : Fin M₁ → Ξ) (u₁ : Fin M₁ → ℝ) (ω₂ : Fin M₂ → Ξ) (u₂ : Fin M₂ → ℝ)
    (hsol : sol M₁ ω₁ = sol M₂ ω₂)
    (h1 : h ≤ (leaveOneOutSupport sol M₁ ω₁).card) (h2 : h ≤ (leaveOneOutSupport sol M₂ ω₂).card) :
    (sol M₁ ω₁, augThreshold h M₁ (leaveOneOutSupport sol M₁ ω₁) u₁,
      augPadding h M₁ (leaveOneOutSupport sol M₁ ω₁) u₁) =
    (sol M₂ ω₂, augThreshold h M₂ (leaveOneOutSupport sol M₂ ω₂) u₂,
      augPadding h M₂ (leaveOneOutSupport sol M₂ ω₂) u₂) := by
  dsimp only [augThreshold, augPadding]
  rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h1, ite_eq_left h2]
  simp only [Prod.mk.injEq, and_true]; exact hsol

private lemma augSol_comp_perm {X Ξ : Type*} {sol : (M : ℕ) → (Fin M → Ξ) → X}
    (hPerm : ∀ M : ℕ, ∀ (σ : Equiv.Perm (Fin M)) (ω : Fin M → Ξ), sol M (ω ∘ σ) = sol M ω)
    (h M : ℕ) (σ : Equiv.Perm (Fin M)) (ω' : Fin M → Ξ × ℝ) :
    augSol sol h M (ω' ∘ σ) = augSol sol h M ω' := by
  let ω : Fin M → Ξ := fun i ↦ (ω' i).1; let u : Fin M → ℝ := fun i ↦ (ω' i).2
  let S := leaveOneOutSupport sol M ω
  have hS_perm : leaveOneOutSupport sol M (ω ∘ σ) = S.preimage σ σ.injective.injOn :=
    leaveOneOutSupport_comp_perm (hPerm (M - 1)) (hPerm M) σ ω
  have hS_map : (leaveOneOutSupport sol M (ω ∘ σ)).map σ.toEmbedding = S := by ext i; simp [hS_perm]
  have hS_card : (leaveOneOutSupport sol M (ω ∘ σ)).card = S.card := by
    rw [← hS_map, Finset.card_map]
  have hC_map : (Finset.univ \ leaveOneOutSupport sol M (ω ∘ σ)).map σ.toEmbedding =
      Finset.univ \ S := by ext i; simp [hS_perm]
  have hL_eq := sorted_list_map_eq (Finset.univ \ leaveOneOutSupport sol M (ω ∘ σ))
    (Finset.univ \ S) (u ∘ σ) u (by rw [← hC_map, Finset.map_val, Multiset.map_map]; rfl)
  have hS_eq := sorted_list_map_eq (leaveOneOutSupport sol M (ω ∘ σ))
    S (u ∘ σ) u (by rw [← hS_map, Finset.map_val, Multiset.map_map]; rfl)
  have hL_take : ((lexSort (Finset.univ \ leaveOneOutSupport sol M (ω ∘ σ)) (u ∘ σ)).take
      (h - (leaveOneOutSupport sol M (ω ∘ σ)).card)).map (u ∘ σ) =
      ((lexSort (Finset.univ \ leaveOneOutSupport sol M ω) u).take
        (h - (leaveOneOutSupport sol M ω).card)).map u := by
    rw [hS_card, List.map_take, List.map_take, hL_eq]
  simp only [augSol, Prod.mk.injEq]
  exact ⟨hPerm M σ ω, augThreshold_eq_of_take_eq _ _ _ _ hS_card hL_take,
    augPadding_eq_of_take_eq _ _ _ _ hS_card hS_eq hL_take⟩

private abbrev GoodSample {X Ξ : Type*} (sol : (M : ℕ) → (Fin M → Ξ) → X)
    (Xset : Ξ → Set X) {M : ℕ} (ω : Fin M → Ξ) : Prop :=
  ∀ {r : ℕ} (J : Finset (Fin M)) (hJ : J.card = r), 1 ≤ r →
    (∀ t : Fin r, sol r (subSample J hJ ω) ∈ Xset (subSample J hJ ω t)) ∧
    (∀ {N' : ℕ} (_hN' : N' < r) (K : Finset (Fin r)) (hK : K.card = N'),
      (∀ j ∉ K, sol N' (subSample K hK (subSample J hJ ω)) ∈ Xset (subSample J hJ ω j)) →
        sol r (subSample J hJ ω) = sol N' (subSample K hK (subSample J hJ ω))) ∧
    (sol (leaveOneOutSupport sol r (subSample J hJ ω)).card
      (subSample (leaveOneOutSupport sol r (subSample J hJ ω)) rfl (subSample J hJ ω)) =
        sol r (subSample J hJ ω))

private lemma subSample_cast_eq {Ξ : Type*} {M k₁ k₂ : ℕ} (I₁ I₂ : Finset (Fin M))
    (h₁ : I₁.card = k₁) (h₂ : I₂.card = k₂) (hI : I₁ = I₂) (hk : k₁ = k₂) (ω : Fin M → Ξ) :
    (fun j : Fin k₂ ↦ subSample I₁ h₁ ω (Fin.cast hk.symm j)) = subSample I₂ h₂ ω := by
  subst hI hk; rfl

private lemma sol_subSample_univ_card {X Ξ : Type*} (sol : (M : ℕ) → (Fin M → Ξ) → X) {M : ℕ}
    {ω : Fin M → Ξ}
    (h : sol (leaveOneOutSupport sol M (subSample Finset.univ (Finset.card_fin M) ω)).card
      (subSample (leaveOneOutSupport sol M (subSample Finset.univ (Finset.card_fin M) ω))
        rfl (subSample Finset.univ (Finset.card_fin M) ω)) =
      sol M (subSample Finset.univ (Finset.card_fin M) ω)) :
    sol (leaveOneOutSupport sol M ω).card (subSample (leaveOneOutSupport sol M ω) rfl ω) =
      sol M ω := by
  have hsub_u := subSample_univ (Finset.card_fin M) ω
  have hS_eq := congrArg (leaveOneOutSupport sol M) hsub_u
  have hc := congrArg Finset.card hS_eq; simp only [hsub_u] at h
  rw [sol_cast_eq sol hc, subSample_cast_eq _ _ rfl rfl hS_eq hc ω] at h; exact h

private lemma list_getElem_erase_of_ge {α : Type*} [BEq α] [LawfulBEq α] {l : List α}
    (hnd : l.Nodup) {m : α} {tm i : ℕ} (htm : tm < l.length) (hlm : l[tm]'htm = m)
    (hi : i < (l.erase m).length) (hti : tm ≤ i) :
    (l.erase m)[i]'hi =
      l[i + 1]'(by rw [List.length_erase_of_mem (hlm ▸ List.getElem_mem htm)] at hi; omega) := by
  have hm_not : m ∉ l.take tm := fun hmem ↦ by
    obtain ⟨t', ht', ht'eq⟩ := List.mem_iff_getElem.mp hmem
    rw [List.length_take, min_eq_left htm.le] at ht'
    have := hnd.getElem_inj_iff.mp
      ((by simpa using ht'eq : l[t']'(ht'.trans htm) = m).trans hlm.symm); omega
  have her : l.erase m = l.take tm ++ l.drop (tm + 1) := by
    conv_lhs => rw [show l = l.take tm ++ m :: l.drop (tm + 1) by
      rw [← hlm, List.getElem_cons_drop htm, List.take_append_drop]]
    rw [List.erase_append_right _ hm_not, List.erase_cons_head]
  have hlen_er := List.length_erase_of_mem (hlm ▸ List.getElem_mem htm)
  have h1 : (l.take tm ++ l.drop (tm + 1))[i]'(her ▸ hi) =
      (l.drop (tm + 1))[i - tm]'(by rw [List.length_drop]; omega) := by
    rw [List.getElem_append_right (by rw [List.length_take, min_eq_left htm.le]; omega)]
    simp only [List.length_take]; congr 1; omega
  simp only [her, h1, List.getElem_drop]; congr 1; omega

private lemma sol_eq_subSample_of_good {X Ξ : Type*} {sol : (M : ℕ) → (Fin M → Ξ) → X}
    {Xset : Ξ → Set X} {M a b : ℕ} {ω : Fin M → Ξ} (hGood : GoodSample sol Xset ω)
    {A B : Finset (Fin M)} (hA : A.card = a) (hB : B.card = b) (hBA : B ⊆ A) (ha : 1 ≤ a)
    (hExt : ∀ x ∈ A \ B, sol b (subSample B hB ω) ∈ Xset (ω x)) :
    sol a (subSample A hA ω) = sol b (subSample B hB ω) := by
  obtain ⟨K, hK, hKmap, hsub_raw⟩ := exists_subSample_subset_eq A hA hBA hB
  rcases eq_or_lt_of_le (show b ≤ a from hB ▸ hA ▸ Finset.card_le_card hBA) with rfl | hlt
  · have hKuniv : K = Finset.univ := Finset.eq_univ_of_card K (by simp [hK])
    have hsub_id : subSample K hK (subSample A hA ω) = subSample A hA ω := by
      subst hKuniv; exact subSample_univ hK _
    rw [← hsub_id, hsub_raw ω]
  · have hcons := (hGood A hA ha).2.1 hlt K hK fun j hj ↦ by
      have hjB : A.orderEmbOfFin hA j ∉ B := fun hmem ↦ by
        obtain ⟨u, hu, heq⟩ := Finset.mem_map.mp (hKmap.symm ▸ hmem)
        exact hj ((A.orderEmbOfFin hA).injective heq ▸ hu)
      rw [hsub_raw ω]; exact hExt _ (Finset.mem_sdiff.mpr ⟨Finset.orderEmbOfFin_mem A hA j, hjB⟩)
    rw [hcons, hsub_raw ω]

private lemma subsample_leaveOneOutSupport_eq {X Ξ : Type*}
    {sol : (M : ℕ) → (Fin M → Ξ) → X} {Xset : Ξ → Set X} {M k : ℕ} {ω : Fin M → Ξ}
    (hGood : GoodSample sol Xset ω) {I : Finset (Fin M)} (hI : I.card = k) (hk : 1 ≤ k)
    (hExt : ∀ j ∉ I, sol k (subSample I hI ω) ∈ Xset (ω j)) :
    leaveOneOutSupport sol M ω =
      (leaveOneOutSupport sol k (subSample I hI ω)).map (I.orderEmbOfFin hI).toEmbedding := by
  have hkM : k ≤ M := hI ▸ (Finset.card_le_univ I).trans_eq (Fintype.card_fin M)
  have hM : 1 ≤ M := hk.trans hkM; have hsub_u := subSample_univ (Finset.card_fin M) ω
  have huniv_good := hGood Finset.univ (Finset.card_fin M) hM; have hI_good := hGood I hI hk
  have hsolM_eq : sol M ω = sol k (subSample I hI ω) := by
    have h1 := sol_eq_subSample_of_good hGood (Finset.card_fin M) hI (Finset.subset_univ I) hM
      fun x hx ↦ hExt x (Finset.mem_sdiff.mp hx).2
    rwa [hsub_u] at h1
  let S := leaveOneOutSupport sol M ω; let SI := leaveOneOutSupport sol k (subSample I hI ω)
  have hsub_forward : S ⊆ SI.map (I.orderEmbOfFin hI).toEmbedding := by
    intro m hmS; by_cases hmI : m ∈ I
    · obtain ⟨t, rfl⟩ := (mem_finset_iff_orderEmbOfFin hI).mp hmI
      refine Finset.mem_map.mpr ⟨t, ?_, rfl⟩; rw [mem_leaveOneOutSupport_iff] at hmS ⊢
      intro heq; apply hmS
      by_cases hM2 : 2 ≤ M
      · let Im := I.erase (I.orderEmbOfFin hI t)
        have hIm_card : Im.card = k - 1 := by rw [Finset.card_erase_of_mem hmI, hI]
        have hrem_eq := sol_eq_subSample_of_good hGood
          (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin])
          hIm_card (Finset.erase_subset_erase _ (Finset.subset_univ I)) (by omega) fun x _ ↦ by
            rw [subSample_erase_eq_removeCoord I hI t hIm_card ω, heq, ← hsolM_eq]
            have huniv1 := huniv_good.1 x; rwa [hsub_u] at huniv1
        rw [removeCoord_eq_subSample_erase, hrem_eq,
          subSample_erase_eq_removeCoord I hI t hIm_card ω, heq, hsolM_eq]
      · have hM1 : M = 1 := by omega
        have hk1 : k = 1 := by omega
        have hIuniv : I = Finset.univ :=
          Finset.eq_univ_of_card I (by rw [hI, hk1, hM1, Fintype.card_fin])
        subst hM1 hk1 hIuniv; have ht0 : t = 0 := Subsingleton.elim t 0; subst ht0
        rw [show (Finset.univ : Finset (Fin 1)).orderEmbOfFin hI 0 = 0 from Subsingleton.elim _ 0]
        rwa [hsub_u] at heq
    · exfalso; rw [mem_leaveOneOutSupport_iff] at hmS; apply hmS
      have hI_sub : I ⊆ Finset.univ.erase m := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun hxm ↦ hmI (hxm ▸ hx), Finset.mem_univ x⟩
      have hle := Finset.card_le_card hI_sub
      rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_fin] at hle
      have hrem_eq := sol_eq_subSample_of_good hGood
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin])
        hI hI_sub (by omega) fun x hx ↦ hExt x fun hxI ↦ (Finset.mem_sdiff.mp hx).2 hxI
      rw [removeCoord_eq_subSample_erase, hrem_eq, hsolM_eq]
  apply Finset.Subset.antisymm hsub_forward
  intro m hm_map; obtain ⟨t, htSI, rfl⟩ := Finset.mem_map.mp hm_map; by_contra htS
  let S' := S.preimage (I.orderEmbOfFin hI) (I.orderEmbOfFin hI).injective.injOn
  have hS'_map : S'.map (I.orderEmbOfFin hI).toEmbedding = S := by
    ext x; simp only [S', Finset.mem_map, Finset.mem_preimage, RelEmbedding.coe_toEmbedding]
    refine ⟨fun ⟨_, hu, hux⟩ ↦ hux ▸ hu, fun hxS ↦ ?_⟩
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp (hsub_forward hxS); exact ⟨u, hxS, rfl⟩
  let Im := I.erase ((I.orderEmbOfFin hI) t)
  have hIm_card : Im.card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem I hI t), hI]
  have hS_sub_Im : S ⊆ Im := by
    rw [← hS'_map]; intro x hx; obtain ⟨u, huS', rfl⟩ := Finset.mem_map.mp hx
    refine Finset.mem_erase.mpr ⟨fun hut ↦ htS ?_, Finset.orderEmbOfFin_mem I hI u⟩
    obtain rfl : u = t := (I.orderEmbOfFin hI).injective hut
    rw [← hS'_map]; exact Finset.mem_map.mpr ⟨u, huS', rfl⟩
  have huniv_comp := sol_subSample_univ_card sol huniv_good.2.2
  rw [mem_leaveOneOutSupport_iff] at htSI; apply htSI
  rw [← subSample_erase_eq_removeCoord I hI t hIm_card ω]
  by_cases hk2 : 2 ≤ k
  · have hrem_eq := sol_eq_subSample_of_good hGood hIm_card rfl hS_sub_Im (by omega) fun x hx ↦ by
      rw [huniv_comp, hsolM_eq]
      obtain ⟨u, rfl⟩ := (mem_finset_iff_orderEmbOfFin hI).mp
        (Finset.erase_subset _ _ (Finset.mem_sdiff.mp hx).1)
      exact hI_good.1 u
    rw [hrem_eq, huniv_comp, hsolM_eq]
  · have _hk1 : k = 1 := by omega
    have hS0 : S.card = 0 := by have := Finset.card_le_card hS_sub_Im; omega
    have hsub0 : (fun j : Fin S.card ↦ subSample Im hIm_card ω (Fin.cast (by omega) j)) =
        subSample S rfl ω := by funext j; exact Fin.elim0 (hS0 ▸ j)
    rw [sol_cast_eq sol (show k - 1 = S.card by omega), hsub0, huniv_comp, hsolM_eq]

private lemma lexSort_getElem_le {M : ℕ} (C : Finset (Fin M)) (u : Fin M → ℝ) {i j : ℕ}
    (hij : i ≤ j) (hj : j < (lexSort C u).length) :
    u ((lexSort C u)[i]'(hij.trans_lt hj)) ≤ u ((lexSort C u)[j]'hj) := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · simpa only [List.get_eq_getElem, List.getElem_map] using
      (lexSort_pairwise_le C u).rel_get_of_lt
        (a := ⟨i, by rw [List.length_map]; exact hlt.trans hj⟩)
        (b := ⟨j, by rw [List.length_map]; exact hj⟩) hlt

private lemma lexSort_take_map_eq_of_split {M₁ M₂ : ℕ} (C₁ : Finset (Fin M₁)) (u₁ : Fin M₁ → ℝ)
    (C₂ : Finset (Fin M₂)) (u₂ : Fin M₂ → ℝ) (k : ℕ) (hk : k ≤ C₂.card) (K : Finset (Fin M₂))
    (hKcard : K.card = k) (hKC : K ⊆ C₂) (hKlt : ∀ a ∈ K, ∀ b ∈ C₂ \ K, u₂ a < u₂ b)
    (hperm : (K.toList.map u₂).Perm (((lexSort C₁ u₁).take k).map u₁)) :
    ((lexSort C₂ u₂).take k).map u₂ = ((lexSort C₁ u₁).take k).map u₁ := by
  let L₂ := lexSort C₂ u₂
  have hL₂_len : L₂.length = C₂.card := lexSort_length C₂ u₂
  have hsub : ∀ x ∈ L₂.take k, x ∈ K := fun x hx ↦ by
    by_contra hxK; obtain ⟨tx, htx, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_take, min_eq_left (by omega)] at htx
    have hpref : ∀ s : Fin (tx + 1), L₂[s.1]'(by omega) ∈ K := fun s ↦ by
      by_contra hsK
      have hsC : L₂[s.1]'(by omega) ∈ C₂ := (mem_lexSort C₂ u₂ _).mp (List.getElem_mem _)
      have hlt_all : ∀ a ∈ K, u₂ a < u₂ (L₂[s.1]'(by omega)) :=
        fun a ha ↦ hKlt a ha _ (Finset.mem_sdiff.mpr ⟨hsC, hsK⟩)
      have hinj : ∀ a ∈ K, ∃ idx : Fin s.1, L₂[idx.1]'(by omega) = a := fun a ha ↦ by
        obtain ⟨ia, hia_len, hia⟩ :=
          List.mem_iff_getElem.mp ((mem_lexSort C₂ u₂ a).mpr (hKC ha))
        have hia_lt : ia < s.1 := by
          by_contra hge; rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hgt
          · rw [hia] at hlt_all; exact (hlt_all a ha).false
          · have hle := lexSort_getElem_le C₂ u₂ hgt.le hia_len
            rw [hia] at hle; exact not_lt_of_ge hle (hlt_all a ha)
        exact ⟨⟨ia, hia_lt⟩, hia⟩
      choose f hf using fun a : K ↦ hinj a.1 a.2
      have hcard_le := Fintype.card_le_of_injective f fun a₁ a₂ hfeq ↦ Subtype.ext
        ((hf a₁).symm.trans
          ((congrArg (fun idx : Fin s.1 ↦ L₂[idx.1]'(by omega)) hfeq).trans (hf a₂)))
      simp only [Fintype.card_coe, hKcard, Fintype.card_fin] at hcard_le; omega
    rw [List.getElem_take] at hxK; exact hxK (hpref ⟨tx, Nat.lt_succ_self tx⟩)
  have htoFinset : (L₂.take k).toFinset = K := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ hsub x (List.mem_toFinset.mp hx)) ?_
    rw [List.toFinset_card_of_nodup (lexSort_nodup C₂ u₂).take, List.length_take,
      lexSort_length, min_eq_left (by omega), hKcard]
  have hp1 : ((L₂.take k).map u₂).Perm (K.toList.map u₂) := by
    have hp := List.toFinset_toList (s := L₂.take k) (lexSort_nodup C₂ u₂).take
    rw [htoFinset] at hp; exact hp.symm.map u₂
  exact ((hp1.trans hperm).eq_of_pairwise'
    (by rw [List.map_take]; exact (lexSort_pairwise_le C₂ u₂).take)
    (by rw [List.map_take]; exact (lexSort_pairwise_le C₁ u₁).take))

private lemma augSol_feas_pointwise {X Ξ : Type*} {sol : (M : ℕ) → (Fin M → Ξ) → X}
    {Xset : Ξ → Set X} {h M : ℕ} (hM : h ≤ M) {ω : Fin M → Ξ} {u : Fin M → ℝ}
    (huIoo : ∀ i : Fin M, u i ∈ Ioo (0 : ℝ) 1) (hFeas : ∀ i : Fin M, sol M ω ∈ Xset (ω i))
    (i : Fin M) : augSol sol h M (fun k ↦ (ω k, u k)) ∈ augXset Xset h (ω i, u i) := by
  dsimp only [augSol]; refine ⟨hFeas i, ?_⟩; let S := leaveOneOutSupport sol M ω
  by_cases hSh : h ≤ S.card
  · left; dsimp only [augThreshold]; rw [ite_eq_left hSh]; exact (huIoo i).1.le
  · have hSlt : S.card < h := Nat.lt_of_not_le hSh
    have hS_bound : S.card + (h - S.card - 1) ≤ 2 * h := by
      have : (leaveOneOutSupport sol M ω).card < h := hSlt; dsimp [S]; omega
    let C := Finset.univ \ S; let L := lexSort C u
    have hL_len : L.length = M - S.card := by
      rw [lexSort_length, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_fin]
    have hidx_lt : h - S.card - 1 < L.length := by omega
    have hlen_vals : ((augIdxList h M S u).map u).length ≤ S.card + (h - S.card - 1) := by
      simp only [List.length_map, augIdxList, List.length_append, lexSort_length]
      exact Nat.add_le_add_left (List.length_take_le _ _) _
    by_cases hiS : i ∈ S
    · right; obtain ⟨q, hq, hqu⟩ := List.mem_iff_getElem.mp (List.mem_map.mpr
        ⟨i, show i ∈ augIdxList h M S u from
          List.mem_append.mpr (Or.inl ((mem_lexSort S u i).mpr hiS)), rfl⟩)
      refine ⟨⟨q, lt_of_lt_of_le hq (hlen_vals.trans hS_bound)⟩, ?_⟩
      dsimp only [augPadding]; rw [ite_eq_right hSh, dite_eq_left hq]; exact hqu.symm
    · obtain ⟨t, ht, hti⟩ := List.mem_iff_getElem.mp
        ((mem_lexSort C u i).mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩))
      rcases lt_or_ge t (h - S.card - 1) with htlt | htge
      · right
        have hmem_take : i ∈ (lexSort (Finset.univ \ S) u).take (h - S.card - 1) := by
          rw [← hti]; exact List.mem_iff_getElem.mpr
            ⟨t, by rw [List.length_take]; exact Nat.lt_min.mpr ⟨htlt, ht⟩, List.getElem_take⟩
        obtain ⟨q, hq, hqu⟩ := List.mem_iff_getElem.mp (List.mem_map.mpr
          ⟨i, show i ∈ augIdxList h M S u from List.mem_append.mpr (Or.inr hmem_take), rfl⟩)
        refine ⟨⟨q, lt_of_lt_of_le hq (hlen_vals.trans hS_bound)⟩, ?_⟩
        dsimp only [augPadding]; rw [ite_eq_right hSh, dite_eq_left hq]; exact hqu.symm
      · left; dsimp only [augThreshold]; rw [ite_eq_right hSh, dite_eq_left hidx_lt]
        simpa [L, hti] using lexSort_getElem_le C u htge ht

private lemma augSol_eq_of_supp_map {X Ξ : Type*} {sol : (M : ℕ) → (Fin M → Ξ) → X}
    {h M₁ M₂ : ℕ} (ω₁ : Fin M₁ → Ξ) (u₁ : Fin M₁ → ℝ) (ω₂ : Fin M₂ → Ξ) (u₂ : Fin M₂ → ℝ)
    (ι : Fin M₁ ↪ Fin M₂) (hu : ∀ r, u₁ r = u₂ (ι r)) (hsol : sol M₁ ω₁ = sol M₂ ω₂)
    (hSupp : (leaveOneOutSupport sol M₁ ω₁).map ι = leaveOneOutSupport sol M₂ ω₂)
    (hTake : (leaveOneOutSupport sol M₂ ω₂).card < h →
      ((lexSort (Finset.univ \ leaveOneOutSupport sol M₁ ω₁) u₁).take
        (h - (leaveOneOutSupport sol M₁ ω₁).card)).map u₁ =
      ((lexSort (Finset.univ \ leaveOneOutSupport sol M₂ ω₂) u₂).take
        (h - (leaveOneOutSupport sol M₂ ω₂).card)).map u₂) :
    augSol sol h M₁ (fun k ↦ (ω₁ k, u₁ k)) = augSol sol h M₂ (fun k ↦ (ω₂ k, u₂ k)) := by
  dsimp only [augSol]
  have hcard : (leaveOneOutSupport sol M₁ ω₁).card = (leaveOneOutSupport sol M₂ ω₂).card := by
    rw [← hSupp, Finset.card_map]
  by_cases hSh : h ≤ (leaveOneOutSupport sol M₂ ω₂).card
  · exact augSol_eq_of_card_ge ω₁ u₁ ω₂ u₂ hsol (hcard ▸ hSh) hSh
  · have hS_u := sorted_list_map_eq (leaveOneOutSupport sol M₁ ω₁) (leaveOneOutSupport sol M₂ ω₂)
      u₁ u₂ (by rw [← hSupp, Finset.map_val, Multiset.map_map]; congr 1; funext r; exact hu r)
    have ht := hTake (Nat.lt_of_not_le hSh); simp only [Prod.mk.injEq]
    exact ⟨hsol, augThreshold_eq_of_take_eq _ _ u₁ u₂ hcard ht,
      augPadding_eq_of_take_eq _ _ u₁ u₂ hcard hS_u ht⟩

private lemma augSol_cons_pointwise {X Ξ : Type*} {sol : (M : ℕ) → (Fin M → Ξ) → X}
    {Xset : Ξ → Set X} {h M N' : ℕ} (hh : 1 ≤ h) (hN' : h ≤ N') (hN'M : N' < M)
    {ω : Fin M → Ξ} {u : Fin M → ℝ} (huInj : Function.Injective u)
    (hGood : GoodSample sol Xset ω) (I : Finset (Fin M)) (hI : I.card = N')
    (hExt : ∀ j ∉ I, augSol sol h N' (subSample I hI (fun k ↦ (ω k, u k))) ∈
      augXset Xset h (ω j, u j)) :
    augSol sol h M (fun k ↦ (ω k, u k)) =
      augSol sol h N' (subSample I hI (fun k ↦ (ω k, u k))) := by
  let uI := subSample I hI u; have hsub_u := subSample_univ (Finset.card_fin M) ω
  have hExt_base : ∀ j ∉ I, sol N' (subSample I hI ω) ∈ Xset (ω j) := fun j hj ↦ (hExt j hj).1
  have hsolM : sol M ω = sol N' (subSample I hI ω) := by
    have h1 := (hGood Finset.univ (Finset.card_fin M) (hh.trans (hN'.trans hN'M.le))).2.1
      hN'M I hI fun j hj ↦ by rw [hsub_u]; exact hExt_base j hj
    rwa [hsub_u] at h1
  have hSupp_sub := subsample_leaveOneOutSupport_eq hGood hI (hh.trans hN') hExt_base
  refine (augSol_eq_of_supp_map (subSample I hI ω) uI ω u (I.orderEmbOfFin hI).toEmbedding
    (fun _ ↦ rfl) hsolM.symm hSupp_sub.symm fun hSM_lt ↦ ?_).symm
  let SI := leaveOneOutSupport sol N' (subSample I hI ω); let SM := leaveOneOutSupport sol M ω
  have hSM_eq_SI : SM.card = SI.card := by
    change (leaveOneOutSupport sol M ω).card = SI.card; rw [hSupp_sub, Finset.card_map]
  have hSh : ¬ h ≤ SI.card := by change SM.card < h at hSM_lt; omega
  let CI := Finset.univ \ SI; let CM := Finset.univ \ SM
  let LI := lexSort CI uI
  have hLI_len : (lexSort CI uI).length = N' - SI.card := by
    rw [lexSort_length, Finset.card_sdiff_of_subset (Finset.subset_univ SI), Finset.card_fin]
  have hCM_card : CM.card = M - SM.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ SM), Finset.card_fin]
  have hidxI : h - SI.card - 1 < LI.length := by change _ < (lexSort CI uI).length; omega
  have hj_gt : ∀ j ∉ I, augThreshold h N' SI uI < u j := fun j hj ↦ by
    rcases (hExt j hj).2 with hle | ⟨q, hq⟩
    · refine lt_of_le_of_ne hle fun heq ↦ ?_; change augThreshold h N' SI uI = u j at heq
      dsimp only [augThreshold] at heq; rw [ite_eq_right hSh, dite_eq_left hidxI] at heq
      exact hj ((huInj heq) ▸ Finset.orderEmbOfFin_mem I hI _)
    · exfalso; change u j = augPadding h N' SI uI q at hq
      dsimp only [augPadding] at hq; rw [ite_eq_right hSh] at hq; split_ifs at hq with hqlen
      · obtain ⟨r, _, hr⟩ := List.mem_map.mp (hq ▸ List.getElem_mem hqlen)
        exact hj ((huInj hr) ▸ Finset.orderEmbOfFin_mem I hI r)
      · dsimp only [augThreshold] at hq; rw [ite_eq_right hSh, dite_eq_left hidxI] at hq
        exact hj ((huInj hq) ▸ Finset.orderEmbOfFin_mem I hI _)
  let K_I := (LI.take (h - SI.card)).toFinset.map (I.orderEmbOfFin hI).toEmbedding
  have hLI_take_nodup : (LI.take (h - SI.card)).Nodup := (lexSort_nodup CI uI).take
  have hKI_card : K_I.card = h - SM.card := by
    rw [Finset.card_map, List.toFinset_card_of_nodup hLI_take_nodup, List.length_take,
      min_eq_left (by omega), hSM_eq_SI]
  have hKI_sub_CM : K_I ⊆ CM := fun x hx ↦ by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hx
    have hrSI := (Finset.mem_sdiff.mp
      ((mem_lexSort CI uI r).mp (List.mem_of_mem_take (List.mem_toFinset.mp hr)))).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxSM ↦ hrSI ?_⟩
    have hxSM' : (I.orderEmbOfFin hI) r ∈ leaveOneOutSupport sol M ω := hxSM
    rw [hSupp_sub, Finset.mem_map] at hxSM'; obtain ⟨r', hr', heq⟩ := hxSM'
    exact (I.orderEmbOfFin hI).injective heq ▸ hr'
  have hKI_lt_rest : ∀ a ∈ K_I, ∀ b ∈ CM \ K_I, u a < u b := fun a ha b hb ↦ by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨t, ht_lt, htr⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hr)
    rw [List.length_take, min_eq_left (by omega)] at ht_lt
    have ha_le : uI r ≤ augThreshold h N' SI uI := by
      dsimp only [augThreshold]; rw [ite_eq_right hSh, dite_eq_left hidxI, ← htr, List.getElem_take]
      exact lexSort_getElem_le CI uI (Nat.le_pred_of_lt ht_lt) hidxI
    have hbCM := (Finset.mem_sdiff.mp hb).1; have hbKI := (Finset.mem_sdiff.mp hb).2
    by_cases hbI : b ∈ I
    · obtain ⟨r', rfl⟩ := (mem_finset_iff_orderEmbOfFin hI).mp hbI
      have hr'SI : r' ∉ SI := fun hr' ↦ (Finset.mem_sdiff.mp hbCM).2
        (show (I.orderEmbOfFin hI) r' ∈ leaveOneOutSupport sol M ω by
          rw [hSupp_sub]; exact Finset.mem_map.mpr ⟨r', hr', rfl⟩)
      obtain ⟨t', ht'L, ht'r⟩ := List.mem_iff_getElem.mp
        ((mem_lexSort CI uI r').mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr'SI⟩))
      have ht'ge : h - SI.card ≤ t' := by
        by_contra hlt'; apply hbKI
        have hmem := List.getElem_mem (l := LI.take (h - SI.card)) (n := t')
          (by rw [List.length_take]; exact Nat.lt_min.mpr ⟨Nat.lt_of_not_le hlt', ht'L⟩)
        rw [List.getElem_take, ht'r] at hmem
        exact Finset.mem_map.mpr ⟨r', List.mem_toFinset.mpr hmem, rfl⟩
      refine lt_of_le_of_lt ha_le ?_
      dsimp only [augThreshold]; rw [ite_eq_right hSh, dite_eq_left hidxI, ← ht'r]
      refine lt_of_le_of_ne (lexSort_getElem_le CI uI (by omega) ht'L) fun heq ↦ ?_
      have := (lexSort_nodup CI uI).getElem_inj_iff.mp
        ((I.orderEmbOfFin hI).injective (huInj heq)); omega
    · exact lt_of_le_of_lt ha_le (hj_gt b hbI)
  have hp2 : (K_I.toList.map u).Perm ((LI.take (h - SI.card)).map uI) := by
    rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, ← Multiset.map_coe, Finset.coe_toList,
      Finset.map_val, Multiset.map_map, List.toFinset_val, List.Nodup.dedup hLI_take_nodup]; rfl
  have htake_eq := lexSort_take_map_eq_of_split CI uI CM u (h - SM.card) (by omega) K_I hKI_card
    hKI_sub_CM hKI_lt_rest (by rwa [hSM_eq_SI])
  have htake_goal :
      ((lexSort CI uI).take (h - SI.card)).map uI =
      ((lexSort CM u).take (h - SM.card)).map u := by
    rw [← hSM_eq_SI]; exact htake_eq.symm
  exact htake_goal

private lemma augSol_full_pointwise {X Ξ : Type*} {sol : (M : ℕ) → (Fin M → Ξ) → X}
    {Xset : Ξ → Set X} {h M : ℕ} (hh : 1 ≤ h) (hM : h < M)
    {ω : Fin M → Ξ} {u : Fin M → ℝ} (huInj : Function.Injective u)
    (hGood : GoodSample sol Xset ω) (hScard : (leaveOneOutSupport sol M ω).card ≤ h) :
    ∃ hCard : (leaveOneOutSupport (augSol sol h) M (fun i ↦ (ω i, u i))).card = h,
      augSol sol h h (subSample (leaveOneOutSupport (augSol sol h) M (fun i ↦ (ω i, u i)))
        hCard (fun i ↦ (ω i, u i))) = augSol sol h M (fun i ↦ (ω i, u i)) := by
  let ω' : Fin M → Ξ × ℝ := fun i ↦ (ω i, u i)
  let SM := leaveOneOutSupport sol M ω
  let CM := Finset.univ \ SM; let LM := lexSort CM u
  have hLM_len : (lexSort CM u).length = M - SM.card := by
    rw [lexSort_length, Finset.card_sdiff_of_subset (Finset.subset_univ SM), Finset.card_fin]
  let J_extra : Finset (Fin M) := (LM.take (h - SM.card)).toFinset
  have hJ_extra_sub : J_extra ⊆ CM := fun x hx ↦
    (mem_lexSort CM u x).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  have hDisj : Disjoint SM J_extra :=
    Finset.disjoint_left.mpr fun x hxS hxJ ↦ (Finset.mem_sdiff.mp (hJ_extra_sub hxJ)).2 hxS
  have hJ_extra_card : J_extra.card = h - SM.card := by
    have hLM_len' : LM.length = M - SM.card := hLM_len
    have hScard' : SM.card ≤ h := hScard
    rw [List.toFinset_card_of_nodup (lexSort_nodup CM u).take, List.length_take,
      min_eq_left (by omega)]
  let S_aug := SM ∪ J_extra
  have hS_aug_card : S_aug.card = h := by
    change SM.card ≤ h at hScard; rw [Finset.card_union_of_disjoint hDisj, hJ_extra_card]; omega
  have hSupp_aug : leaveOneOutSupport (augSol sol h) M ω' = S_aug := by
    ext m; rw [mem_leaveOneOutSupport_iff]
    let ωm : Fin (M - 1) → Ξ := removeCoord ω m; let um : Fin (M - 1) → ℝ := removeCoord u m
    by_cases hmSM : m ∈ SM
    · have hmS_aug : m ∈ S_aug := Finset.mem_union_left _ hmSM
      simp only [hmS_aug, iff_true, augSol, ne_eq, Prod.mk.injEq, not_and]
      intro hsol_eq; exact absurd hsol_eq (mem_leaveOneOutSupport_iff.mp hmSM)
    · have hmCM : m ∈ CM := Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, hmSM⟩
      have hsol_m : sol (M - 1) ωm = sol M ω :=
        not_ne_iff.mp (by rwa [← mem_leaveOneOutSupport_iff])
      let Im := Finset.univ.erase m; have hIm_card : Im.card = M - 1 := by simp [Im]
      have hsub_Im_eq : subSample Im hIm_card ω = ωm := (removeCoord_eq_subSample_erase ω m).symm
      have hIm_ext : ∀ j ∉ Im, sol (M - 1) (subSample Im hIm_card ω) ∈ Xset (ω j) := by
        intro j hj
        have hjm : j = m := by_contra fun hne ↦ hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
        subst j; rw [hsub_Im_eq, hsol_m]
        have h1 := (hGood Finset.univ (Finset.card_fin M) (hh.trans hM.le)).1 m
        rwa [subSample_univ] at h1
      have heq := subsample_leaveOneOutSupport_eq hGood hIm_card (by omega) hIm_ext
      let ιm : Fin (M - 1) ↪ Fin M := ⟨removeCoordIndex m, removeCoordIndex_injective m⟩
      have hSupp_m_map : (leaveOneOutSupport sol (M - 1) ωm).map ιm = SM := by
        ext x; simp only [Finset.mem_map, ιm, Function.Embedding.coeFn_mk]
        change (∃ a ∈ leaveOneOutSupport sol (M - 1) ωm, removeCoordIndex m a = x) ↔
          x ∈ leaveOneOutSupport sol M ω
        rw [heq, Finset.mem_map]; simp only [RelEmbedding.coe_toEmbedding]; refine ⟨?_, ?_⟩
        · rintro ⟨r, hr, rfl⟩
          refine ⟨r, ?_, (congrFun (removeCoordIndex_eq_orderEmbOfFin m) r).symm⟩
          rw [mem_leaveOneOutSupport_iff] at hr ⊢; rwa [hsub_Im_eq]
        · rintro ⟨r, hr, rfl⟩
          refine ⟨r, ?_, congrFun (removeCoordIndex_eq_orderEmbOfFin m) r⟩
          rw [mem_leaveOneOutSupport_iff] at hr ⊢; rwa [hsub_Im_eq] at hr
      have hSupp_m_card : (leaveOneOutSupport sol (M - 1) ωm).card = SM.card := by
        rw [← hSupp_m_map, Finset.card_map]
      by_cases hSh : h ≤ SM.card
      · have hmS_aug : m ∉ S_aug := by
          simp [S_aug, hmSM, show J_extra = ∅ by simp [J_extra, show h - SM.card = 0 by omega]]
        simp only [hmS_aug, iff_false, not_not]
        exact augSol_eq_of_card_ge ωm um ω u hsol_m (hSupp_m_card ▸ hSh) hSh
      · have _hSlt : SM.card < h := Nat.lt_of_not_le hSh
        let Sm := leaveOneOutSupport sol (M - 1) ωm
        let Cm := Finset.univ \ Sm; let Lm := lexSort Cm um
        have hLm_len : Lm.length = (M - 1) - Sm.card := by
          rw [lexSort_length, Finset.card_sdiff_of_subset (Finset.subset_univ Sm), Finset.card_fin]
        have hSm_eq : Sm.card = SM.card := hSupp_m_card
        have hLM_len' : LM.length = M - SM.card := hLM_len
        have hSM_le_M : SM.card ≤ M := leaveOneOutSupport_card_le sol M ω
        have hidxM : h - SM.card - 1 < LM.length := by omega
        have hidxm : h - Sm.card - 1 < Lm.length := by
          rw [hLm_len, hSm_eq]; omega
        have hCm_map : Cm.map ιm = CM.erase m := by
          ext x; simp only [Cm, ιm, Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk, Finset.mem_erase]
          refine ⟨fun ⟨r, hr, hrx⟩ ↦
              ⟨?_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxSM ↦ hr ?_⟩⟩,
            fun ⟨hxm, hxCM⟩ ↦ ?_⟩
          · have hmem : removeCoordIndex m r ∈ Set.range (removeCoordIndex m) := ⟨r, rfl⟩
            rw [range_removeCoordIndex, Set.mem_compl_iff, Set.mem_singleton_iff] at hmem
            exact hrx ▸ hmem
          · rw [← hSupp_m_map, Finset.mem_map] at hxSM; obtain ⟨r', hr', heq'⟩ := hxSM
            exact removeCoordIndex_injective m (heq'.trans hrx.symm) ▸ hr'
          · obtain ⟨r, rfl⟩ :=
              (show x ∈ Set.range (removeCoordIndex m) by rw [range_removeCoordIndex]; exact hxm)
            refine ⟨r, fun hrSm ↦ (Finset.mem_sdiff.mp hxCM).2 ?_, rfl⟩
            rw [← hSupp_m_map]; exact Finset.mem_map.mpr ⟨r, hrSm, rfl⟩
        have hLm_u_list := sorted_list_map_eq Cm (CM.erase m) um u
          (by rw [← hCm_map, Finset.map_val, Multiset.map_map]; rfl)
        have hsort_er : lexSort (CM.erase m) u = LM.erase m := lexSort_erase_eq CM u m
        by_cases hmJ : m ∈ J_extra
        · have hmS_aug : m ∈ S_aug := Finset.mem_union_right _ hmJ
          simp only [hmS_aug, iff_true, augSol, ne_eq, Prod.mk.injEq, not_and]
          intro _ hτ_eq; exfalso
          change augThreshold h (M - 1) Sm um = augThreshold h M SM u at hτ_eq
          dsimp only [augThreshold] at hτ_eq
          rw [ite_eq_right (fun hle ↦ absurd hle (hSupp_m_card ▸ hSh)),
            ite_eq_right (fun hle ↦ absurd hle hSh), dite_eq_left hidxm,
            dite_eq_left hidxM] at hτ_eq
          have hlen_er : h - Sm.card - 1 < (lexSort (CM.erase m) u).length := by
            rw [lexSort_length, Finset.card_erase_of_mem hmCM, hSupp_m_card]
            have hCM_card : CM.card = M - SM.card := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ SM), Finset.card_fin]
            omega
          have hget_m := congrArg (fun l : List ℝ ↦ l[h - Sm.card - 1]?) hLm_u_list
          rw [List.getElem?_eq_getElem (by simpa using hidxm),
            List.getElem?_eq_getElem (by simpa using hlen_er)] at hget_m
          have hget_m' := Option.some.inj hget_m; simp only [List.getElem_map] at hget_m'
          have hsub_idx : h - Sm.card - 1 = h - SM.card - 1 := by rw [hSupp_m_card]
          have hidx_next : h - SM.card < LM.length := by omega
          obtain ⟨tm, htm_take, htm_eq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hmJ)
          rw [List.length_take, min_eq_left (by omega)] at htm_take
          have h_er_get := list_getElem_erase_of_ge (lexSort_nodup CM u)
            (tm := tm) (i := h - SM.card - 1) (by omega) (by simpa using htm_eq)
            (by rw [List.length_erase_of_mem ((mem_lexSort CM u m).mpr hmCM)]; omega) (by omega)
          have hget_next : (lexSort (CM.erase m) u)[h - SM.card - 1]'(by
              rw [← hsub_idx]; exact hlen_er) = LM[h - SM.card]'hidx_next := by
            simpa [hsort_er, show h - SM.card - 1 + 1 = h - SM.card by omega] using h_er_get
          have hu_eq : u (LM[h - SM.card]'hidx_next) = u (LM[h - SM.card - 1]'hidxM) := by
            rw [← hget_next]
            have h1 : u ((lexSort (CM.erase m) u)[h - SM.card - 1]'(by
                rw [← hsub_idx]; exact hlen_er)) =
                um (Lm[h - SM.card - 1]'(by simpa [hsub_idx] using hidxm)) := by
              simpa [hsub_idx] using hget_m'.symm
            rw [h1]; dsimp only [um, Lm, Cm, Sm, ωm, SM, CM, LM]
            convert hτ_eq using 3; exact hsub_idx.symm
          have := (lexSort_nodup CM u).getElem_inj_iff.mp (huInj hu_eq); omega
        · have hmS_aug : m ∉ S_aug := by simp [S_aug, hmSM, hmJ]
          simp only [hmS_aug, iff_false, not_not]
          refine augSol_eq_of_supp_map ωm um ω u ιm (fun _ ↦ rfl) hsol_m hSupp_m_map fun _ ↦ ?_
          have her_eq : LM.erase m = LM.take (h - SM.card) ++ (LM.drop (h - SM.card)).erase m := by
            conv_lhs => rw [(List.take_append_drop (h - SM.card) LM).symm]
            exact List.erase_append_right _ fun hmem ↦ hmJ (List.mem_toFinset.mpr hmem)
          change (Lm.take (h - Sm.card)).map um = (LM.take (h - SM.card)).map u
          rw [hSupp_m_card, List.map_take, hLm_u_list, ← List.map_take, hsort_er, her_eq,
            List.take_append_of_le_length (by
              rw [List.length_take, min_eq_left (by omega)]),
            List.take_take, min_self]
  have hS'_card : (leaveOneOutSupport (augSol sol h) M ω').card = h := by
    rw [hSupp_aug]; exact hS_aug_card
  refine ⟨hS'_card, ?_⟩
  let S' := leaveOneOutSupport (augSol sol h) M ω'
  have hSM_sub_S' : SM ⊆ S' := by
    have hsub : S' = S_aug := hSupp_aug
    rw [hsub]; exact Finset.subset_union_left
  let ωS' : Fin h → Ξ := fun r ↦ (subSample S' hS'_card ω' r).1
  let uS' : Fin h → ℝ := fun r ↦ (subSample S' hS'_card ω' r).2
  have hcomp_SM : sol SM.card (subSample SM rfl ω) = sol M ω :=
    sol_subSample_univ_card sol (hGood Finset.univ (Finset.card_fin M) (hh.trans hM.le)).2.2
  have hsol_S' : sol h ωS' = sol M ω := by
    obtain ⟨SM_h, hSM_h, _, hsub_raw⟩ := exists_subSample_subset_eq S' hS'_card hSM_sub_S' rfl
    rcases eq_or_lt_of_le (show SM.card ≤ h from hScard) with hSM_eq | hSM_lt
    · subst hSM_eq
      have hSM_h_univ : SM_h = Finset.univ :=
        Finset.eq_univ_of_card SM_h (by rw [hSM_h, Fintype.card_fin])
      subst hSM_h_univ; change sol SM.card (subSample S' hS'_card ω) = sol M ω
      rw [← hcomp_SM, ← hsub_raw ω, subSample_univ]
    · have hcons := (hGood S' hS'_card hh).2.1 (by simpa [hSM_h] using hSM_lt) SM_h hSM_h
        fun r _ ↦ by
          rw [hsub_raw ω, hcomp_SM]
          have h1 := (hGood Finset.univ (Finset.card_fin M) (hh.trans hM.le)).1
            (S'.orderEmbOfFin hS'_card r)
          rwa [subSample_univ] at h1
      change sol h (subSample S' hS'_card ω) = sol M ω; rw [hcons, hsub_raw ω, hcomp_SM]
  have hSupp_S'_map :
      (leaveOneOutSupport sol h ωS').map (S'.orderEmbOfFin hS'_card).toEmbedding = SM := by
    have hS'_ext : ∀ j ∉ S', sol h (subSample S' hS'_card ω) ∈ Xset (ω j) := by
      intro j _; change sol h ωS' ∈ Xset (ω j); rw [hsol_S']
      have h1 := (hGood Finset.univ (Finset.card_fin M) (hh.trans hM.le)).1 j
      rwa [subSample_univ] at h1
    exact (subsample_leaveOneOutSupport_eq hGood hS'_card hh hS'_ext).symm
  refine augSol_eq_of_supp_map ωS' uS' ω u (S'.orderEmbOfFin hS'_card).toEmbedding
    (fun _ ↦ rfl) hsol_S' hSupp_S'_map fun _ ↦ ?_
  let Sh := leaveOneOutSupport sol h ωS'; let Ch := Finset.univ \ Sh; let Lh := lexSort Ch uS'
  have hCh_map : Ch.map (S'.orderEmbOfFin hS'_card).toEmbedding = J_extra := by
    ext x; simp only [Ch, Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    refine ⟨fun ⟨r, hr, hrx⟩ ↦ ?_, fun hxJ ↦ ?_⟩
    · have hxS_aug : S'.orderEmbOfFin hS'_card r ∈ S_aug := by
        have hmem := Finset.orderEmbOfFin_mem S' hS'_card r
        have hEq : S' = S_aug := hSupp_aug
        exact hEq ▸ hmem
      rw [Finset.mem_union] at hxS_aug; rw [← hrx]; refine hxS_aug.resolve_left fun hxSM ↦ hr ?_
      rw [← hSupp_S'_map, Finset.mem_map] at hxSM; obtain ⟨r', hr', heq'⟩ := hxSM
      exact (S'.orderEmbOfFin hS'_card).injective heq' ▸ hr'
    · have hxS' : x ∈ S' := by
        change x ∈ leaveOneOutSupport (augSol sol h) M ω'; rw [hSupp_aug]
        exact Finset.mem_union_right _ hxJ
      obtain ⟨r, rfl⟩ := (mem_finset_iff_orderEmbOfFin hS'_card).mp hxS'
      refine ⟨r, fun hrSh ↦ (Finset.disjoint_left.mp hDisj) ?_ hxJ, rfl⟩
      rw [← hSupp_S'_map]; exact Finset.mem_map.mpr ⟨r, hrSh, rfl⟩
  have hLh_u_list : Lh.map uS' = (LM.take (h - SM.card)).map u := by
    have hp2 : (Ch.toList.map uS').Perm (J_extra.toList.map u) := by
      rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, ← Multiset.map_coe,
        Finset.coe_toList, Finset.coe_toList, ← hCh_map, Finset.map_val, Multiset.map_map]; rfl
    have hp3 : (J_extra.toList.map u).Perm ((LM.take (h - SM.card)).map u) := by
      rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, ← Multiset.map_coe,
        Finset.coe_toList, List.toFinset_val, List.Nodup.dedup (lexSort_nodup CM u).take]
    exact (((lexSort_perm_toList Ch uS').map uS').trans (hp2.trans hp3)).eq_of_pairwise'
      (lexSort_pairwise_le Ch uS') (by rw [List.map_take]; exact (lexSort_pairwise_le CM u).take)
  have hlen_eq : Lh.length = h - Sh.card := by
    rw [lexSort_length, Finset.card_sdiff_of_subset (Finset.subset_univ Sh), Finset.card_fin]
  change (Lh.take (h - Sh.card)).map uS' = (LM.take (h - SM.card)).map u
  rw [← hlen_eq, List.take_length, hLh_u_list]

/-- **Campi–Garatti General Beta Tail Dominance under Helly Support Bound**:
For `N ≥ 1`, `h : ℕ`, and a measurable, permutation-invariant, almost-surely feasible, consistent
solver family `(sol M)_{M ≥ 0}` satisfying non-degenerate compression of order at most `h`
(`|(leaveOneOutSupport sol M ω)| ≤ h` and
`sol (leaveOneOutSupport sol M ω).card (subSample (leaveOneOutSupport sol M ω) rfl ω) = sol M ω`)
almost surely for `M ≥ 1`, for every `ε ∈ [0, 1]`,
`(P^N).real {ω | ε < scenarioViolationProb P Xset (sol N ω)} ≤ scenarioBinomialTail N h ε`. -/
theorem campiGaratti_prob_violation_gt_le
    {X Ξ : Type*} [MeasurableSpace X] [MeasurableEq X] [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P]
    {Xset : Ξ → Set X} (hXset : MeasurableSet {p : X × Ξ | p.1 ∈ Xset p.2})
    {h N : ℕ} (hN : 1 ≤ N) (sol : (M : ℕ) → (Fin M → Ξ) → X)
    (hMeas : ∀ M : ℕ, Measurable (sol M))
    (hPerm : ∀ M : ℕ, ∀ (σ : Equiv.Perm (Fin M)) (ω : Fin M → Ξ), sol M (ω ∘ σ) = sol M ω)
    (hFeas : ∀ M : ℕ, 1 ≤ M → ∀ᵐ ω ∂Measure.pi (fun _ : Fin M ↦ P),
      ∀ i : Fin M, sol M ω ∈ Xset (ω i))
    (hCons : ∀ M : ℕ, ∀ᵐ ω ∂Measure.pi (fun _ : Fin M ↦ P),
      ∀ {N' : ℕ} (_hN'M : N' < M) (I : Finset (Fin M)) (hI : I.card = N'),
        (∀ j ∉ I, sol N' (subSample I hI ω) ∈ Xset (ω j)) → sol M ω = sol N' (subSample I hI ω))
    (hComp : ∀ M : ℕ, 1 ≤ M → ∀ᵐ ω ∂Measure.pi (fun _ : Fin M ↦ P),
      (leaveOneOutSupport sol M ω).card ≤ h ∧ sol (leaveOneOutSupport sol M ω).card
          (subSample (leaveOneOutSupport sol M ω) rfl ω) = sol M ω)
    {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) :
    (Measure.pi (fun _ : Fin N ↦ P)).real {ω | ε < scenarioViolationProb P Xset (sol N ω)} ≤
      scenarioBinomialTail N h ε := by
  rcases lt_or_ge N h with hNh | hhN
  · rw [scenarioBinomialTail_eq_one_of_lt hNh]; exact measureReal_le_one _ _
  rcases eq_or_ne h 0 with rfl | hh0
  · rw [scenarioBinomialTail_zero_right]
    have hsol_const : ∀ {M : ℕ} (ω : Fin M → Ξ), (leaveOneOutSupport sol M ω).card ≤ 0 →
        sol (leaveOneOutSupport sol M ω).card (subSample (leaveOneOutSupport sol M ω) rfl ω) =
          sol M ω →
        sol M ω = sol 0 Fin.elim0 := fun {M} ω hc hcomp ↦ by
      rw [← hcomp, sol_cast_eq sol
        (Finset.card_eq_zero.mpr (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)))]
      exact congrArg (sol 0) (funext fun j ↦ Fin.elim0 j)
    have h0_feas : ∀ᵐ ξ ∂P, sol 0 Fin.elim0 ∈ Xset ξ := by
      rw [← (measurePreserving_piUnique (fun _ : Fin 1 ↦ P)).map_eq,
        ae_map_iff (measurePreserving_piUnique (fun _ : Fin 1 ↦ P)).measurable.aemeasurable
          (measurableSet_feasibleFiber hXset (sol 0 Fin.elim0))]
      filter_upwards [hFeas 1 le_rfl, hComp 1 le_rfl] with η hηF ⟨hc, hcomp⟩
      rw [← hsol_const η hc hcomp]; exact hηF 0
    have hae : ∀ᵐ ω ∂Measure.pi (fun _ : Fin N ↦ P),
        ¬ (ε < scenarioViolationProb P Xset (sol N ω)) := by
      filter_upwards [hComp N hN] with ω ⟨hc, hcomp⟩
      rw [not_lt, hsol_const ω hc hcomp, scenarioViolationProb_def, Measure.real,
        ae_iff.mp h0_feas, ENNReal.toReal_zero]
      exact hε.1
    exact le_of_eq (by
      rw [Measure.real, ENNReal.toReal_eq_zero_iff]
      exact Or.inl (by simpa only [not_not] using ae_iff.mp hae))
  · have hh : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr hh0
    have : MeasurableEq (X × ℝ × (Fin (2 * h) → ℝ)) := measurableEq_augSpace h
    let P' : Measure (Ξ × ℝ) := P.prod unitUniform
    let ΦM := fun M : ℕ ↦ MeasurableEquiv.arrowProdEquivProdArrow Ξ ℝ (Fin M)
    have hΦM : ∀ M : ℕ, MeasurePreserving (ΦM M) (Measure.pi (fun _ : Fin M ↦ P'))
        ((Measure.pi (fun _ : Fin M ↦ P)).prod (Measure.pi (fun _ : Fin M ↦ unitUniform))) :=
      fun M ↦ measurePreserving_arrowProdEquivProdArrow Ξ ℝ (Fin M)
        (fun _ ↦ P) (fun _ ↦ unitUniform)
    have hGoodAll : ∀ M : ℕ, 1 ≤ M → ∀ᵐ ω' ∂Measure.pi (fun _ : Fin M ↦ P'),
        Function.Injective (fun i ↦ (ω' i).2) ∧ (∀ i : Fin M, (ω' i).2 ∈ Ioo (0 : ℝ) 1) ∧
        GoodSample sol Xset (fun i ↦ (ω' i).1) ∧
        (leaveOneOutSupport sol M (fun j ↦ (ω' j).1)).card ≤ h := by
      intro M hM
      have hω_mp : MeasurePreserving (fun ω' : Fin M → Ξ × ℝ ↦ fun i ↦ (ω' i).1)
          (Measure.pi (fun _ : Fin M ↦ P')) (Measure.pi (fun _ : Fin M ↦ P)) :=
        measurePreserving_fst.comp (hΦM M)
      have hu_ioo : ∀ᵐ ω' ∂Measure.pi (fun _ : Fin M ↦ P'),
          ∀ i : Fin M, (ω' i).2 ∈ Ioo (0 : ℝ) 1 := by
        rw [ae_all_iff]; intro i; exact (measurePreserving_snd.comp
          (measurePreserving_eval (fun _ : Fin M ↦ P') i)).quasiMeasurePreserving.ae
            unitUniform_ae_mem_Ioo
      have hsub_all : ∀ᵐ ω ∂Measure.pi (fun _ : Fin M ↦ P), GoodSample sol Xset ω := by
        rw [ae_all_iff]; intro r; rw [ae_all_iff]; intro J; rw [ae_all_iff]; intro hJ
        by_cases hr : 1 ≤ r
        · exact ((measurePreserving_subSample (P := P) J hJ).quasiMeasurePreserving.ae
            ((hFeas r hr).and ((hCons r).and ((hComp r hr).mono fun _ h ↦ h.2)))).mono fun _ h _ ↦ h
        · exact ae_of_all _ fun _ hr' ↦ absurd hr' hr
      filter_upwards [(measurePreserving_snd.comp (hΦM M)).quasiMeasurePreserving.ae
          (pi_unitUniform_ae_injective M), hu_ioo,
        hω_mp.quasiMeasurePreserving.ae hsub_all,
        hω_mp.quasiMeasurePreserving.ae (hComp M hM)] with ω' h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4.1⟩
    have hexact := campiGaratti_prob_violation_gt_eq_of_full_support
      (measurableSet_augXset hXset h) hh hhN (augSol sol h)
      (fun M _ ↦ measurable_augSol hMeas h M) (fun M _ σ ω' ↦ augSol_comp_perm hPerm h M σ ω')
      (fun M hM ↦ by
        filter_upwards [hGoodAll M (hh.trans hM)] with ω' ⟨_, huIoo, hGood, _⟩ i
        have huniv := hGood Finset.univ (Finset.card_fin M) (hh.trans hM)
        simp only [subSample_univ] at huniv; exact augSol_feas_pointwise hM huIoo huniv.1 i)
      (fun M hM ↦ by
        filter_upwards [hGoodAll M (hh.trans hM)] with ω' ⟨huInj, _, hGood, _⟩ _ hN' hN'M I hI hExt
        exact augSol_cons_pointwise hh hN' hN'M huInj hGood I hI hExt)
      (fun M hM ↦ by
        filter_upwards [hGoodAll M (hh.trans hM.le)] with ω' ⟨huInj, _, hGood, hScard⟩
        exact augSol_full_pointwise hh hM huInj hGood hScard) hε
    have hmp1 := (measurePreserving_fst.comp (hΦM N)).measureReal_preimage
      ((measurableSet_Ioi (a := ε)).preimage
        ((measurable_scenarioViolationProb P hXset).comp (hMeas N))).nullMeasurableSet
    refine (?_ : (Measure.pi (fun _ : Fin N ↦ P)).real
          {ω | ε < scenarioViolationProb P Xset (sol N ω)} ≤
        (Measure.pi (fun _ : Fin N ↦ P')).real
          {ω' | ε < scenarioViolationProb P' (augXset Xset h)
            (augSol sol h N ω')}).trans hexact.le
    change (Measure.pi (fun _ : Fin N ↦ P)).real
      ((scenarioViolationProb P Xset ∘ sol N) ⁻¹' Ioi ε) ≤ _
    rw [← hmp1]; refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hGoodAll N hN] with ω' ⟨_, huIoo, _, _⟩ hgt
    have hτ_mem : augThreshold h N (leaveOneOutSupport sol N (fun i ↦ (ω' i).1))
        (fun i ↦ (ω' i).2) ∈ Icc (0 : ℝ) 1 := by
      simp only [augThreshold]; split_ifs with hSh hlen
      exacts [⟨le_rfl, zero_le_one⟩, Ioo_subset_Icc_self (huIoo _), ⟨le_rfl, zero_le_one⟩]
    exact lt_of_lt_of_le hgt (scenarioViolationProb_le_aug hXset _ hτ_mem _)

/-- **Sample-Size Calibration Corollary under Helly Support Bound**:
Under the hypotheses of `campiGaratti_prob_violation_gt_le`, whenever `ε ∈ (0, 1]`, `0 < β`, and
`minScenarioSampleSize h ε β ≤ N`, the probability of exceeding violation level `ε` is at most
`β`. -/
theorem campiGaratti_prob_violation_gt_le_of_minSampleSize
    {X Ξ : Type*} [MeasurableSpace X] [MeasurableEq X] [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P]
    {Xset : Ξ → Set X} (hXset : MeasurableSet {p : X × Ξ | p.1 ∈ Xset p.2})
    {h N : ℕ} (hN : 1 ≤ N) (sol : (M : ℕ) → (Fin M → Ξ) → X)
    (hMeas : ∀ M : ℕ, Measurable (sol M))
    (hPerm : ∀ M : ℕ, ∀ (σ : Equiv.Perm (Fin M)) (ω : Fin M → Ξ), sol M (ω ∘ σ) = sol M ω)
    (hFeas : ∀ M : ℕ, 1 ≤ M → ∀ᵐ ω ∂Measure.pi (fun _ : Fin M ↦ P),
      ∀ i : Fin M, sol M ω ∈ Xset (ω i))
    (hCons : ∀ M : ℕ, ∀ᵐ ω ∂Measure.pi (fun _ : Fin M ↦ P),
      ∀ {N' : ℕ} (_hN'M : N' < M) (I : Finset (Fin M)) (hI : I.card = N'),
        (∀ j ∉ I, sol N' (subSample I hI ω) ∈ Xset (ω j)) → sol M ω = sol N' (subSample I hI ω))
    (hComp : ∀ M : ℕ, 1 ≤ M → ∀ᵐ ω ∂Measure.pi (fun _ : Fin M ↦ P),
      (leaveOneOutSupport sol M ω).card ≤ h ∧ sol (leaveOneOutSupport sol M ω).card
          (subSample (leaveOneOutSupport sol M ω) rfl ω) = sol M ω)
    {ε β : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (hβ : 0 < β) (hSample : minScenarioSampleSize h ε β ≤ N) :
    (Measure.pi (fun _ : Fin N ↦ P)).real {ω | ε < scenarioViolationProb P Xset (sol N ω)} ≤ β :=
  (campiGaratti_prob_violation_gt_le hXset hN sol hMeas hPerm hFeas hCons hComp
    ⟨hε.1.le, hε.2⟩).trans (scenarioBinomialTail_le_of_minScenarioSampleSize_le hε hβ hSample)

end HellyDominance

end PaperLib.Optimization
