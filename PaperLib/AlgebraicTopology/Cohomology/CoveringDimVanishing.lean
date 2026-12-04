module

public import PaperLib.AlgebraicTopology.Cohomology.AlexanderSpanierHomotopy
public import PaperLib.Topology.Dimension.CoveringDimension

/-!
# Alexander–Spanier Cohomology Vanishing Above Covering Dimension

This module proves that for any compact Hausdorff space `Z` of Lebesgue covering dimension at most
`n` (`HasCoveringDimLE Z n`), both relative Alexander–Spanier cohomology `RelASCohomology Z A k`
(for any closed subset `A ⊆ Z`) and reduced Alexander–Spanier cohomology `ReducedASCohomology Z k`
vanish for all degrees `k > n`.

The proof proceeds directly from the definition of Alexander–Spanier cohomology via compact
Hausdorff star refinements, normal closed shrinkings, the raw simplicial prism `rawASPrism`, and
an explicit acyclic-models chain homotopy from ordered simplicial chains to strictly increasing
simplicial chains over `ℤ`.

## Main declarations

- `PaperLib.subsingleton_relASCohomology_of_hasCoveringDimLE`
- `PaperLib.subsingleton_reducedASCohomology_of_hasCoveringDimLE`

## References

- Spanier (1966), *Algebraic Topology*, Section 6.4, McGraw-Hill.
- Engelking (1978), *Dimension Theory*, North-Holland.
-/

public section

open Set Topology AlgebraicTopology

namespace PaperLib

universe u

/-! ### 3. Alexander–Spanier Cohomology Vanishing Above Covering Dimension -/

section CohomologicalVanishing

private lemma exists_star_refinement_of_compact_t2 {Z : Type u} [TopologicalSpace Z]
    [CompactSpace Z] [T2Space Z] {M : ℕ} (U : Fin M → Set Z)
    (hUo : ∀ a, IsOpen (U a)) (hUcov : (⋃ a, U a) = univ) :
    ∃ (p : ℕ) (W : Fin p → Set Z),
      (∀ q, IsOpen (W q)) ∧ (⋃ q, W q) = univ ∧
      ∀ z : Z, ∃ a : Fin M, ∀ q : Fin p, z ∈ W q → W q ⊆ U a := by
  classical
  have hpick : ∀ z : Z, ∃ (a : Fin M) (G : Set Z),
      IsOpen G ∧ z ∈ G ∧ closure G ⊆ U a := fun z ↦ by
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hUcov ▸ mem_univ z)
    obtain ⟨G, hGo, hzG, hGcl⟩ := normal_exists_closure_subset isClosed_singleton (hUo a)
      (singleton_subset_iff.mpr ha)
    exact ⟨a, G, hGo, hzG (mem_singleton z), hGcl⟩
  choose az Gz hGzo hzGz hGzcl using hpick
  obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover Gz hGzo
    (fun z _ ↦ mem_iUnion.mpr ⟨z, hzGz z⟩)
  let S : Z → Set Z := fun y ↦
    (⋂ j ∈ F.filter (fun j ↦ y ∈ closure (Gz j)), U (az j)) ∩
    (⋂ j ∈ F.filter (fun j ↦ y ∉ closure (Gz j)), (closure (Gz j))ᶜ)
  have hSo : ∀ y : Z, IsOpen (S y) := fun y ↦
    (isOpen_biInter_finset fun j _ ↦ hUo (az j)).inter
      (isOpen_biInter_finset fun j _ ↦ isClosed_closure.isOpen_compl)
  have hyS : ∀ y : Z, y ∈ S y := fun y ↦ by
    refine ⟨mem_iInter₂.mpr fun j hj ↦ ?_, mem_iInter₂.mpr fun j hj ↦ ?_⟩
    · exact hGzcl j (Finset.mem_filter.mp hj).2
    · exact (Finset.mem_filter.mp hj).2
  obtain ⟨P, hPcov⟩ := isCompact_univ.elim_finite_subcover S hSo
    (fun y _ ↦ mem_iUnion.mpr ⟨y, hyS y⟩)
  let e : Fin P.card ≃ P := (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
  refine ⟨P.card, fun q ↦ S (e q).1, fun q ↦ hSo (e q).1, ?_, ?_⟩
  · refine eq_univ_of_forall fun z ↦ ?_
    have hz := hPcov (mem_univ z)
    simp only [mem_iUnion] at hz
    obtain ⟨y, hyP, hzy⟩ := hz
    exact mem_iUnion.mpr ⟨e.symm ⟨y, hyP⟩, by simpa using hzy⟩
  · intro z
    have hz := hFcov (mem_univ z)
    simp only [mem_iUnion] at hz
    obtain ⟨j, hjF, hzj⟩ := hz
    refine ⟨az j, fun q hzq ↦ ?_⟩
    have hyj : (e q).1 ∈ closure (Gz j) := by
      by_contra hnot
      have hcompl : z ∈ (closure (Gz j))ᶜ :=
        mem_iInter₂.mp hzq.2 j (Finset.mem_filter.mpr ⟨hjF, hnot⟩)
      exact hcompl (subset_closure hzj)
    exact (inter_subset_left.trans
      (biInter_subset_of_mem (Finset.mem_filter.mpr ⟨hjF, hyj⟩)))

private lemma exists_closed_shrinking_of_normal {Z : Type u} [TopologicalSpace Z] [NormalSpace Z] :
    ∀ (m : ℕ) (V : Fin m → Set Z), (∀ i, IsOpen (V i)) → (⋃ i, V i) = univ →
      ∃ V' : Fin m → Set Z,
        (∀ i, IsOpen (V' i)) ∧ (∀ i, closure (V' i) ⊆ V i) ∧ (⋃ i, V' i) = univ := by
  intro m V hVo hcov
  have haux : ∀ k ≤ m,
      ∃ W : Fin m → Set Z,
        (∀ i, IsOpen (W i)) ∧ (∀ i, W i ⊆ V i) ∧
        (∀ i : Fin m, (i : ℕ) < k → closure (W i) ⊆ V i) ∧
        (⋃ i, W i) = univ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨V, hVo, fun _ ↦ Subset.rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _), hcov⟩
    | succ k ihk =>
      intro hk
      obtain ⟨W, hWo, hWsub, hWcl, hWcov⟩ := ihk (Nat.le_of_succ_le hk)
      let idx : Fin m := ⟨k, hk⟩
      let K : Set Z := (⋃ j : {j : Fin m // j ≠ idx}, W j.1)ᶜ
      have hKc : IsClosed K :=
        (isOpen_iUnion fun j : {j : Fin m // j ≠ idx} ↦ hWo j.1).isClosed_compl
      have hKsub : K ⊆ W idx := fun z hz ↦ by
        obtain ⟨j, hj⟩ := mem_iUnion.mp (hWcov ▸ mem_univ z)
        by_cases hjeq : j = idx
        · exact hjeq ▸ hj
        · exact absurd (mem_iUnion.mpr ⟨⟨j, hjeq⟩, hj⟩) hz
      obtain ⟨W', hW'o, hKW', hW'cl⟩ := normal_exists_closure_subset hKc (hWo idx) hKsub
      classical
      let Wnext : Fin m → Set Z := fun i ↦ if i = idx then W' else W i
      refine ⟨Wnext, fun i ↦ ?_, fun i ↦ ?_, fun i hi ↦ ?_, ?_⟩
      · by_cases h : i = idx <;> simp [Wnext, h, hW'o, hWo i]
      · by_cases h : i = idx
        · simp only [Wnext, h, ↓reduceIte]
          exact subset_closure.trans (hW'cl.trans (hWsub idx))
        · simp only [Wnext, h, ↓reduceIte]; exact hWsub i
      · by_cases h : i = idx
        · simp only [Wnext, h, ↓reduceIte]
          exact hW'cl.trans (hWsub idx)
        · simp only [Wnext, h, ↓reduceIte]
          have hlt : (i : ℕ) < k := by
            have hne : (i : ℕ) ≠ k := fun heq ↦ h (Fin.ext heq)
            omega
          exact hWcl i hlt
      · refine eq_univ_of_forall fun z ↦ ?_
        by_cases hz : z ∈ K
        · exact mem_iUnion.mpr ⟨idx, by simp [Wnext, hKW' hz]⟩
        · simp only [K, mem_compl_iff, not_not, mem_iUnion] at hz
          obtain ⟨⟨j, hjne⟩, hj⟩ := hz
          exact mem_iUnion.mpr ⟨j, by simp [Wnext, hjne, hj]⟩
  obtain ⟨W, hWo, _, hWcl, hWcov⟩ := haux m le_rfl
  exact ⟨W, hWo, fun i ↦ hWcl i i.isLt, hWcov⟩

/-- Free abelian group of ordered simplicial `q`-chains on `Fin m`. -/
private abbrev OrdChain (m q : ℕ) : Type := (Fin (q + 1) → Fin m) →₀ ℤ

private noncomputable def ordEval {m q : ℕ} (α : (Fin (q + 1) → Fin m) → ℤ) (c : OrdChain m q) :
    ℤ :=
  c.sum fun x a ↦ a * α x

private lemma ordEval_single {m q : ℕ} (α : (Fin (q + 1) → Fin m) → ℤ)
    (x : Fin (q + 1) → Fin m) (a : ℤ) :
    ordEval α (Finsupp.single x a) = a * α x := by
  simp [ordEval]

private lemma ordEval_add {m q : ℕ} (α : (Fin (q + 1) → Fin m) → ℤ) (c₁ c₂ : OrdChain m q) :
    ordEval α (c₁ + c₂) = ordEval α c₁ + ordEval α c₂ := by
  unfold ordEval
  exact Finsupp.sum_add_index (by simp) (by intros; ring)

private lemma ordEval_sub {m q : ℕ} (α : (Fin (q + 1) → Fin m) → ℤ) (c₁ c₂ : OrdChain m q) :
    ordEval α (c₁ - c₂) = ordEval α c₁ - ordEval α c₂ := by
  have h := ordEval_add α (c₁ - c₂) c₂
  rw [sub_add_cancel] at h; linarith

private lemma ordEval_zero {m q : ℕ} (α : (Fin (q + 1) → Fin m) → ℤ) :
    ordEval α (0 : OrdChain m q) = 0 := by
  simp [ordEval]

private noncomputable def zsmulHom {A : Type*} [AddCommGroup A] (d : A) : ℤ →+ A where
  toFun a := a • d
  map_zero' := zero_smul ℤ d
  map_add' a b := add_smul a b d

@[simp]
private lemma zsmulHom_apply {A : Type*} [AddCommGroup A] (d : A) (a : ℤ) :
    zsmulHom d a = a • d := rfl

private lemma mem_support_finset_sum {ι α : Type*} {s : Finset ι} {f : ι → α →₀ ℤ} {a : α}
    (ha : a ∈ (∑ i ∈ s, f i).support) : ∃ i ∈ s, a ∈ (f i).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at ha
  | insert i s hi ih =>
    rw [Finset.sum_insert hi] at ha
    rcases Finset.mem_union.mp (Finsupp.support_add ha) with h1 | h2
    · exact ⟨i, Finset.mem_insert_self i s, h1⟩
    · obtain ⟨j, hj, haj⟩ := ih h2
      exact ⟨j, Finset.mem_insert_of_mem hj, haj⟩

private lemma ordEval_eq_zero_of_support {m q : ℕ} {α : (Fin (q + 1) → Fin m) → ℤ}
    {c : OrdChain m q} (h : ∀ x ∈ c.support, α x = 0) : ordEval α c = 0 := by
  unfold ordEval Finsupp.sum
  exact Finset.sum_eq_zero fun x hx ↦ by dsimp only; rw [h x hx, mul_zero]

private noncomputable def ordBdry {m q : ℕ} : OrdChain m (q + 1) →+ OrdChain m q :=
  Finsupp.liftAddHom fun x : Fin (q + 2) → Fin m ↦
    zsmulHom (∑ i : Fin (q + 2), Finsupp.single (x ∘ i.succAbove) ((-1 : ℤ) ^ (i : ℕ)))

private lemma ordBdry_single {m q : ℕ} (x : Fin (q + 2) → Fin m) :
    ordBdry (Finsupp.single x (1 : ℤ)) =
      ∑ i : Fin (q + 2), Finsupp.single (x ∘ i.succAbove) ((-1 : ℤ) ^ (i : ℕ)) := by
  simp [ordBdry]

private lemma ordEval_ordBdry {m q : ℕ} (α : (Fin (q + 1) → Fin m) → ℤ)
    (c : OrdChain m (q + 1)) :
    ordEval α (ordBdry c) = ordEval (rawASCoboundary q α) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp [ordEval_zero]
  | add c₁ c₂ h₁ h₂ =>
    rw [map_add, ordEval_add, ordEval_add, h₁, h₂]
  | single x a =>
    have hsmul : Finsupp.single x a = a • Finsupp.single x (1 : ℤ) := by
      simp [Finsupp.smul_single]
    rw [hsmul, map_zsmul, ordBdry_single]
    have hlhs : ∀ (d : OrdChain m q), ordEval α (a • d) = a * ordEval α d := fun d ↦ by
      unfold ordEval
      rw [Finsupp.sum_smul_index (by simp)]
      simp only [mul_assoc, ← Finsupp.mul_sum]
    rw [hlhs]
    have hsum : ∀ (s : Finset (Fin (q + 2))) (g : Fin (q + 2) → OrdChain m q),
        ordEval α (∑ i ∈ s, g i) = ∑ i ∈ s, ordEval α (g i) := by
      intro s g
      classical
      induction s using Finset.induction_on with
      | empty => simp [ordEval_zero]
      | insert i s hi ih => rw [Finset.sum_insert hi, ordEval_add, Finset.sum_insert hi, ih]
    rw [hsum, ← hsmul, ordEval_single, rawASCoboundary_def]
    simp only [ordEval_single]

private lemma ordBdry_ordBdry {m q : ℕ} (c : OrdChain m (q + 2)) :
    ordBdry (ordBdry c) = 0 := by
  ext y
  have h1 : ordEval (fun z ↦ if z = y then (1 : ℤ) else 0) (ordBdry (ordBdry c)) =
      ordBdry (ordBdry c) y := by
    unfold ordEval Finsupp.sum
    by_cases hy : y ∈ (ordBdry (ordBdry c)).support
    · rw [Finset.sum_eq_single y]
      · simp
      · intro b _ hby; simp [hby]
      · intro h; exact absurd hy h
    · rw [Finset.sum_eq_zero]
      · exact (Finsupp.notMem_support_iff.mp hy).symm
      · intro b hb
        have hby : b ≠ y := fun h ↦ hy (h ▸ hb)
        simp [hby]
  rw [← h1, ordEval_ordBdry, ordEval_ordBdry, rawASCoboundary_comp_rawASCoboundary]
  exact ordEval_eq_zero_of_support fun _ _ ↦ rfl

private noncomputable def ordAug {m : ℕ} : OrdChain m 0 →+ ℤ :=
  Finsupp.liftAddHom fun _ ↦ AddMonoidHom.id ℤ

private lemma ordAug_single {m : ℕ} (x : Fin 1 → Fin m) (a : ℤ) :
    ordAug (Finsupp.single x a) = a := by
  simp [ordAug]

private lemma ordAug_ordBdry {m : ℕ} (c : OrdChain m 1) : ordAug (ordBdry c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
  | single x a =>
    have hsmul : Finsupp.single x a = a • Finsupp.single x (1 : ℤ) := by
      simp [Finsupp.smul_single]
    rw [hsmul, map_zsmul, map_zsmul, ordBdry_single, Fin.sum_univ_two, map_add,
      ordAug_single, ordAug_single]
    norm_num

private noncomputable def ordCone {m q : ℕ} (v₀ : Fin m) :
    OrdChain m q →+ OrdChain m (q + 1) :=
  Finsupp.liftAddHom fun x : Fin (q + 1) → Fin m ↦
    zsmulHom (Finsupp.single (Fin.cons (α := fun _ ↦ Fin m) v₀ x) (1 : ℤ))

private lemma ordCone_single {m q : ℕ} (v₀ : Fin m) (x : Fin (q + 1) → Fin m) :
    ordCone v₀ (Finsupp.single x (1 : ℤ)) =
      Finsupp.single (Fin.cons (α := fun _ ↦ Fin m) v₀ x) (1 : ℤ) := by
  simp [ordCone]

private lemma fin_cons_comp_succ_succAbove {m q : ℕ} (v₀ : Fin m) (x : Fin (q + 2) → Fin m)
    (j : Fin (q + 2)) :
    Fin.cons (α := fun _ ↦ Fin m) v₀ x ∘ j.succ.succAbove =
      Fin.cons (α := fun _ ↦ Fin m) v₀ (x ∘ j.succAbove) := by
  funext t
  refine Fin.cases ?_ ?_ t
  · change Fin.cons (α := fun _ ↦ Fin m) v₀ x (j.succ.succAbove 0) = v₀
    rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos j)]
    rfl
  · intro r
    change Fin.cons (α := fun _ ↦ Fin m) v₀ x (j.succ.succAbove r.succ) = x (j.succAbove r)
    rw [Fin.succ_succAbove_succ]
    rfl

private lemma ordBdry_ordCone_add {m q : ℕ} (v₀ : Fin m) (c : OrdChain m (q + 1)) :
    ordBdry (ordCone v₀ c) + ordCone v₀ (ordBdry c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, map_add]
    have : ordBdry (ordCone v₀ c₁) + ordBdry (ordCone v₀ c₂) +
        (ordCone v₀ (ordBdry c₁) + ordCone v₀ (ordBdry c₂)) =
        (ordBdry (ordCone v₀ c₁) + ordCone v₀ (ordBdry c₁)) +
        (ordBdry (ordCone v₀ c₂) + ordCone v₀ (ordBdry c₂)) := by abel
    rw [this, h₁, h₂]
  | single x a =>
    have hsmul : Finsupp.single x a = a • Finsupp.single x (1 : ℤ) := by
      simp [Finsupp.smul_single]
    rw [hsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul, ← smul_add]
    congr 1
    rw [ordCone_single, ordBdry_single, ordBdry_single, Fin.sum_univ_succ, map_sum]
    have h0 : Fin.cons (α := fun _ ↦ Fin m) v₀ x ∘ Fin.succAbove (0 : Fin (q + 3)) = x := by
      funext j; simp
    have htail : ∀ j : Fin (q + 2),
        Finsupp.single (Fin.cons (α := fun _ ↦ Fin m) v₀ x ∘ j.succ.succAbove)
          ((-1 : ℤ) ^ ((j.succ : Fin (q + 3)) : ℕ)) +
        ordCone v₀ (Finsupp.single (x ∘ j.succAbove) ((-1 : ℤ) ^ (j : ℕ))) = 0 := by
      intro j
      have hcomp := fin_cons_comp_succ_succAbove v₀ x j
      have hcone : ordCone v₀ (Finsupp.single (x ∘ j.succAbove) ((-1 : ℤ) ^ (j : ℕ))) =
          Finsupp.single (Fin.cons (α := fun _ ↦ Fin m) v₀ (x ∘ j.succAbove))
            ((-1 : ℤ) ^ (j : ℕ)) := by
        have h1 : Finsupp.single (x ∘ j.succAbove) ((-1 : ℤ) ^ (j : ℕ)) =
            ((-1 : ℤ) ^ (j : ℕ)) • Finsupp.single (x ∘ j.succAbove) (1 : ℤ) := by
          simp [Finsupp.smul_single]
        rw [h1, map_zsmul, ordCone_single, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hcomp, hcone, Fin.val_succ, pow_succ, mul_neg_one, ← Finsupp.single_add,
        neg_add_cancel, Finsupp.single_zero]
    rw [Fin.val_zero, pow_zero, h0, add_assoc, ← Finset.sum_add_distrib,
      Finset.sum_eq_zero (fun j _ ↦ htail j), add_zero]

private noncomputable def incCone {m q : ℕ} (v₀ : Fin m) :
    OrdChain m q →+ OrdChain m (q + 1) :=
  Finsupp.liftAddHom fun x : Fin (q + 1) → Fin m ↦
    if v₀ < x 0 then zsmulHom (Finsupp.single (Fin.cons (α := fun _ ↦ Fin m) v₀ x) (1 : ℤ))
    else 0

private lemma incCone_single_of_lt {m q : ℕ} {v₀ : Fin m} {x : Fin (q + 1) → Fin m}
    (h : v₀ < x 0) :
    incCone v₀ (Finsupp.single x (1 : ℤ)) =
      Finsupp.single (Fin.cons (α := fun _ ↦ Fin m) v₀ x) (1 : ℤ) := by
  simp [incCone, h]

private lemma incCone_single_of_not_lt {m q : ℕ} {v₀ : Fin m} {x : Fin (q + 1) → Fin m}
    (h : ¬ v₀ < x 0) :
    incCone v₀ (Finsupp.single x (1 : ℤ)) = 0 := by
  simp [incCone, h]

private lemma ordBdry_incCone_zero {m : ℕ} (v₀ : Fin m) (c : OrdChain m 0)
    (hge : ∀ x ∈ c.support, v₀ ≤ x 0) :
    ordBdry (incCone v₀ c) = c - ordAug c • Finsupp.single (fun _ : Fin 1 ↦ v₀) (1 : ℤ) := by
  have hterm : ∀ x ∈ c.support,
      ordBdry (incCone v₀ (Finsupp.single x (c x))) =
        Finsupp.single x (c x) -
          ordAug (Finsupp.single x (c x)) • Finsupp.single (fun _ : Fin 1 ↦ v₀) (1 : ℤ) := by
    intro x hx
    have hsmul : Finsupp.single x (c x) = (c x) • Finsupp.single x (1 : ℤ) := by
      simp [Finsupp.smul_single]
    rw [ordAug_single, hsmul, map_zsmul, map_zsmul, ← smul_sub]
    congr 1
    rcases lt_or_eq_of_le (hge x hx) with hlt | heq
    · rw [incCone_single_of_lt hlt, ordBdry_single, Fin.sum_univ_two]
      have h0 : Fin.cons (α := fun _ ↦ Fin m) v₀ x ∘ Fin.succAbove (0 : Fin 2) = x := by
        funext j; fin_cases j; rfl
      have h1 : Fin.cons (α := fun _ ↦ Fin m) v₀ x ∘ Fin.succAbove (1 : Fin 2) =
          fun _ : Fin 1 ↦ v₀ := by
        funext j; fin_cases j; rfl
      simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, h0, h1]
      rw [sub_eq_add_neg, Finsupp.single_neg]
    · have hnot : ¬ v₀ < x 0 := not_lt.mpr heq.ge
      rw [incCone_single_of_not_lt hnot, map_zero]
      have hxeq : x = fun _ : Fin 1 ↦ v₀ := by funext j; fin_cases j; exact heq.symm
      rw [hxeq, sub_self]
  conv_lhs => rw [← Finsupp.sum_single c]
  rw [Finsupp.sum, map_sum, map_sum, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have hsum_zsmul : (∑ x ∈ c.support, ordAug (Finsupp.single x (c x)) •
      Finsupp.single (fun _ : Fin 1 ↦ v₀) (1 : ℤ)) =
      (∑ x ∈ c.support, ordAug (Finsupp.single x (c x))) •
      Finsupp.single (fun _ : Fin 1 ↦ v₀) (1 : ℤ) := by
    exact (map_sum (zsmulHom (Finsupp.single (fun _ : Fin 1 ↦ v₀) (1 : ℤ)))
      (fun x ↦ ordAug (Finsupp.single x (c x))) c.support).symm
  rw [hsum_zsmul, ← map_sum]
  change (Finsupp.sum c fun a b ↦ Finsupp.single a b) -
    ordAug (Finsupp.sum c fun a b ↦ Finsupp.single a b) • _ = _
  rw [Finsupp.sum_single]

private lemma ordBdry_incCone_add {m q : ℕ} (v₀ : Fin m) (c : OrdChain m (q + 1))
    (hinc : ∀ x ∈ c.support, StrictMono x) (hge : ∀ x ∈ c.support, v₀ ≤ x 0) :
    ordBdry (incCone v₀ c) + incCone v₀ (ordBdry c) = c := by
  have hterm : ∀ x ∈ c.support,
      ordBdry (incCone v₀ (Finsupp.single x (c x))) +
        incCone v₀ (ordBdry (Finsupp.single x (c x))) = Finsupp.single x (c x) := by
    intro x hx
    have hsmul : Finsupp.single x (c x) = (c x) • Finsupp.single x (1 : ℤ) := by
      simp [Finsupp.smul_single]
    rw [hsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul, ← smul_add]
    congr 1
    have hxinc := hinc x hx
    rcases lt_or_eq_of_le (hge x hx) with hlt | heq
    · rw [incCone_single_of_lt hlt, ordBdry_single, ordBdry_single, Fin.sum_univ_succ, map_sum]
      have h0 : Fin.cons (α := fun _ ↦ Fin m) v₀ x ∘ Fin.succAbove (0 : Fin (q + 3)) = x := by
        ext j; simp
      have htail : ∀ j : Fin (q + 2),
          Finsupp.single (Fin.cons (α := fun _ ↦ Fin m) v₀ x ∘ j.succ.succAbove)
            ((-1 : ℤ) ^ ((j.succ : Fin (q + 3)) : ℕ)) +
          incCone v₀ (Finsupp.single (x ∘ j.succAbove) ((-1 : ℤ) ^ (j : ℕ))) = 0 := by
        intro j
        have hcomp := fin_cons_comp_succ_succAbove v₀ x j
        have hjlt : v₀ < (x ∘ j.succAbove) 0 :=
          lt_of_lt_of_le hlt (hxinc.monotone (Fin.zero_le _))
        have h1 : Finsupp.single (x ∘ j.succAbove) ((-1 : ℤ) ^ (j : ℕ)) =
            ((-1 : ℤ) ^ (j : ℕ)) • Finsupp.single (x ∘ j.succAbove) (1 : ℤ) := by
          simp [Finsupp.smul_single]
        rw [hcomp, h1, map_zsmul, incCone_single_of_lt hjlt, Finsupp.smul_single, smul_eq_mul,
          mul_one, Fin.val_succ, pow_succ, mul_neg_one, ← Finsupp.single_add, neg_add_cancel,
          Finsupp.single_zero]
      rw [Fin.val_zero, pow_zero, h0, add_assoc, ← Finset.sum_add_distrib,
        Finset.sum_eq_zero (fun j _ ↦ htail j), add_zero]
    · have hnot : ¬ v₀ < x 0 := not_lt.mpr heq.ge
      rw [incCone_single_of_not_lt hnot, map_zero, zero_add, ordBdry_single, Fin.sum_univ_succ,
        map_add, map_sum]
      have h0lt : v₀ < (x ∘ Fin.succAbove (0 : Fin (q + 2))) 0 := by
        change v₀ < x (Fin.succ 0)
        rw [heq]; exact hxinc (Fin.zero_lt_one)
      have h0eq : Fin.cons (α := fun _ ↦ Fin m) v₀ (x ∘ Fin.succAbove (0 : Fin (q + 2))) = x := by
        ext t; refine Fin.cases ?_ ?_ t
        · simp [heq]
        · intro r; simp
      have hfirst : incCone v₀ (Finsupp.single (x ∘ Fin.succAbove (0 : Fin (q + 2)))
          ((-1 : ℤ) ^ ((0 : Fin (q + 2)) : ℕ))) = Finsupp.single x (1 : ℤ) := by
        simp only [Fin.val_zero, pow_zero]
        rw [incCone_single_of_lt h0lt, h0eq]
      have hrest : ∀ j : Fin (q + 1),
          incCone v₀ (Finsupp.single (x ∘ j.succ.succAbove)
            ((-1 : ℤ) ^ ((j.succ : Fin (q + 2)) : ℕ))) = 0 := by
        intro j
        have h1 : Finsupp.single (x ∘ j.succ.succAbove)
              ((-1 : ℤ) ^ ((j.succ : Fin (q + 2)) : ℕ)) =
            ((-1 : ℤ) ^ ((j.succ : Fin (q + 2)) : ℕ)) •
              Finsupp.single (x ∘ j.succ.succAbove) (1 : ℤ) := by
          simp [Finsupp.smul_single]
        have hzero : (x ∘ j.succ.succAbove) 0 = v₀ := by
          change x (j.succ.succAbove 0) = v₀
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos j)]
          exact heq.symm
        rw [h1, map_zsmul, incCone_single_of_not_lt (by rw [hzero]; exact lt_irrefl _), smul_zero]
      rw [hfirst, Finset.sum_eq_zero (fun j _ ↦ hrest j), add_zero]
  conv_lhs => rw [← Finsupp.sum_single c]
  rw [Finsupp.sum, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl hterm]
  exact Finsupp.sum_single c

private lemma support_ordBdry_subset {m q : ℕ} {c : OrdChain m (q + 1)} {S : Finset (Fin m)}
    (hS : ∀ x ∈ c.support, ∀ j, x j ∈ S) :
    ∀ y ∈ (ordBdry c).support, ∀ j, y j ∈ S := by
  intro y hy
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum] at hy
  obtain ⟨x, hx, hyx⟩ := mem_support_finset_sum hy
  have hsmul : Finsupp.single x (c x) = (c x) • Finsupp.single x (1 : ℤ) := by
    simp [Finsupp.smul_single]
  rw [hsmul, map_zsmul, ordBdry_single] at hyx
  have hyx' := Finsupp.support_smul hyx
  obtain ⟨i, _, hyi⟩ := mem_support_finset_sum hyx'
  have hyeq : y = x ∘ i.succAbove := Finset.mem_singleton.mp (Finsupp.support_single_subset hyi)
  intro j; rw [hyeq]; exact hS x hx _

private lemma support_ordBdry_strictMono {m q : ℕ} {c : OrdChain m (q + 1)}
    (hinc : ∀ x ∈ c.support, StrictMono x) :
    ∀ y ∈ (ordBdry c).support, StrictMono y := by
  intro y hy
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum] at hy
  obtain ⟨x, hx, hyx⟩ := mem_support_finset_sum hy
  have hsmul : Finsupp.single x (c x) = (c x) • Finsupp.single x (1 : ℤ) := by
    simp [Finsupp.smul_single]
  rw [hsmul, map_zsmul, ordBdry_single] at hyx
  have hyx' := Finsupp.support_smul hyx
  obtain ⟨i, _, hyi⟩ := mem_support_finset_sum hyx'
  have hyeq : y = x ∘ i.succAbove := Finset.mem_singleton.mp (Finsupp.support_single_subset hyi)
  rw [hyeq]; exact (hinc x hx).comp (Fin.strictMono_succAbove i)

private lemma support_ordCone_subset {m q : ℕ} {v₀ : Fin m} {c : OrdChain m q}
    {S : Finset (Fin m)} (hv₀ : v₀ ∈ S) (hS : ∀ x ∈ c.support, ∀ j, x j ∈ S) :
    ∀ y ∈ (ordCone v₀ c).support, ∀ j, y j ∈ S := by
  intro y hy
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum] at hy
  obtain ⟨x, hx, hyx⟩ := mem_support_finset_sum hy
  have hsmul : Finsupp.single x (c x) = (c x) • Finsupp.single x (1 : ℤ) := by
    simp [Finsupp.smul_single]
  rw [hsmul, map_zsmul, ordCone_single] at hyx
  have hyeq : y = Fin.cons (α := fun _ ↦ Fin m) v₀ x :=
    Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hyx))
  intro j; rw [hyeq]; refine Fin.cases ?_ ?_ j
  · simpa using hv₀
  · intro r; simpa using hS x hx r

private lemma support_incCone_subset {m q : ℕ} {v₀ : Fin m} {c : OrdChain m q}
    {S : Finset (Fin m)} (hv₀ : v₀ ∈ S) (hS : ∀ x ∈ c.support, ∀ j, x j ∈ S)
    (hinc : ∀ x ∈ c.support, StrictMono x) :
    ∀ y ∈ (incCone v₀ c).support, StrictMono y ∧ ∀ j, y j ∈ S := by
  intro y hy
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum] at hy
  obtain ⟨x, hx, hyx⟩ := mem_support_finset_sum hy
  have hsmul : Finsupp.single x (c x) = (c x) • Finsupp.single x (1 : ℤ) := by
    simp [Finsupp.smul_single]
  rw [hsmul, map_zsmul] at hyx
  by_cases hlt : v₀ < x 0
  · rw [incCone_single_of_lt hlt] at hyx
    have hyeq : y = Fin.cons (α := fun _ ↦ Fin m) v₀ x :=
      Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hyx))
    rw [hyeq]
    refine ⟨?_, fun j ↦ Fin.cases (by simpa using hv₀) (fun r ↦ by simpa using hS x hx r) j⟩
    intro a b hab
    revert hab
    refine Fin.cases ?_ (fun a' ↦ ?_) a
    · refine Fin.cases (fun h ↦ absurd h (lt_irrefl _)) (fun b' _ ↦ ?_) b
      exact lt_of_lt_of_le hlt ((hinc x hx).monotone (Fin.zero_le b'))
    · refine Fin.cases (fun h ↦ absurd h (Fin.not_lt_zero _)) (fun b' h ↦ ?_) b
      exact hinc x hx (Fin.succ_lt_succ_iff.mp h)
  · rw [incCone_single_of_not_lt hlt, smul_zero, Finsupp.support_zero] at hyx
    exact (Finset.notMem_empty y hyx).elim

/-- Simultaneous acyclic-models construction of the ordered-to-increasing projection `π_q` and
homotopy `H_q` on `OrdChain m q`, preserving vertex supports. -/
private noncomputable def ordPiH (m : ℕ) :
    ∀ q : ℕ, (OrdChain m q →+ OrdChain m q) × (OrdChain m q →+ OrdChain m (q + 1))
  | 0 => (AddMonoidHom.id _, 0)
  | q + 1 =>
    let prev := ordPiH m q
    let piNext : OrdChain m (q + 1) →+ OrdChain m (q + 1) :=
      Finsupp.liftAddHom fun x : Fin (q + 2) → Fin m ↦
        let v₀ : Fin m := (Finset.univ.image x).min' (Finset.univ_nonempty.image x)
        zsmulHom (incCone v₀ (prev.1 (ordBdry (Finsupp.single x (1 : ℤ)))))
    let hNext : OrdChain m (q + 1) →+ OrdChain m (q + 2) :=
      Finsupp.liftAddHom fun x : Fin (q + 2) → Fin m ↦
        let v₀ : Fin m := (Finset.univ.image x).min' (Finset.univ_nonempty.image x)
        zsmulHom (ordCone v₀ (Finsupp.single x (1 : ℤ) - piNext (Finsupp.single x (1 : ℤ)) -
          prev.2 (ordBdry (Finsupp.single x (1 : ℤ)))))
    (piNext, hNext)

private lemma ordPiH_spec (m : ℕ) :
    ∀ q : ℕ,
      (∀ x : Fin (q + 1) → Fin m,
        ∀ y ∈ ((ordPiH m q).1 (Finsupp.single x 1)).support,
          StrictMono y ∧ ∀ j, y j ∈ Finset.univ.image x) ∧
      (∀ x : Fin (q + 1) → Fin m,
        ∀ y ∈ ((ordPiH m q).2 (Finsupp.single x 1)).support,
          ∀ j, y j ∈ Finset.univ.image x) ∧
      (∀ c : OrdChain m q,
        match q, c with
        | 0, c => ordAug ((ordPiH m 0).1 c) = ordAug c ∧
            ordBdry ((ordPiH m 0).2 c) = c - (ordPiH m 0).1 c
        | q' + 1, c =>
            ordBdry ((ordPiH m (q' + 1)).1 c) = (ordPiH m q').1 (ordBdry c) ∧
            ordBdry ((ordPiH m (q' + 1)).2 c) + (ordPiH m q').2 (ordBdry c) =
              c - (ordPiH m (q' + 1)).1 c) := by
  intro q
  induction q with
  | zero =>
    refine ⟨fun x y hy ↦ ?_, fun x y hy ↦ ?_, fun c ↦ ?_⟩
    · have hy' : y ∈ (Finsupp.single x (1 : ℤ)).support := by simpa [ordPiH] using hy
      have hyeq : y = x := Finset.mem_singleton.mp (Finsupp.support_single_subset hy')
      rw [hyeq]
      refine ⟨fun a b h ↦ by omega, fun j ↦ Finset.mem_image_of_mem x (Finset.mem_univ j)⟩
    · simp [ordPiH] at hy
    · simp [ordPiH]
  | succ q ih =>
    obtain ⟨ih_pi_supp, ih_h_supp, ih_eq⟩ := ih
    have hpi_supp_chain : ∀ (c : OrdChain m q) (S : Finset (Fin m)),
        (∀ x ∈ c.support, ∀ j, x j ∈ S) →
        ∀ y ∈ ((ordPiH m q).1 c).support, StrictMono y ∧ ∀ j, y j ∈ S := by
      intro c S hS y hy
      rw [← Finsupp.sum_single c, Finsupp.sum, map_sum] at hy
      obtain ⟨x, hx, hyx⟩ := mem_support_finset_sum hy
      have hsmul : Finsupp.single x (c x) = (c x) • Finsupp.single x (1 : ℤ) := by
        simp [Finsupp.smul_single]
      rw [hsmul, map_zsmul] at hyx
      obtain ⟨hinc, hsub⟩ := ih_pi_supp x y (Finsupp.support_smul hyx)
      refine ⟨hinc, fun j ↦ ?_⟩
      obtain ⟨r, _, hrx⟩ := Finset.mem_image.mp (hsub j)
      exact hrx ▸ hS x hx r
    have hh_supp_chain : ∀ (c : OrdChain m q) (S : Finset (Fin m)),
        (∀ x ∈ c.support, ∀ j, x j ∈ S) →
        ∀ y ∈ ((ordPiH m q).2 c).support, ∀ j, y j ∈ S := by
      intro c S hS y hy
      rw [← Finsupp.sum_single c, Finsupp.sum, map_sum] at hy
      obtain ⟨x, hx, hyx⟩ := mem_support_finset_sum hy
      have hsmul : Finsupp.single x (c x) = (c x) • Finsupp.single x (1 : ℤ) := by
        simp [Finsupp.smul_single]
      rw [hsmul, map_zsmul] at hyx
      intro j
      obtain ⟨r, _, hrx⟩ := Finset.mem_image.mp (ih_h_supp x y (Finsupp.support_smul hyx) j)
      exact hrx ▸ hS x hx r
    have hpi_single : ∀ x : Fin (q + 2) → Fin m,
        (ordPiH m (q + 1)).1 (Finsupp.single x 1) =
          incCone ((Finset.univ.image x).min' (Finset.univ_nonempty.image x))
            ((ordPiH m q).1 (ordBdry (Finsupp.single x 1))) := fun x ↦ by
      simp [ordPiH]
    have hh_single : ∀ x : Fin (q + 2) → Fin m,
        (ordPiH m (q + 1)).2 (Finsupp.single x 1) =
          ordCone ((Finset.univ.image x).min' (Finset.univ_nonempty.image x))
            (Finsupp.single x 1 - (ordPiH m (q + 1)).1 (Finsupp.single x 1) -
              (ordPiH m q).2 (ordBdry (Finsupp.single x 1))) := fun x ↦ by
      simp [ordPiH]
    have hpi_supp_next : ∀ x : Fin (q + 2) → Fin m,
        ∀ y ∈ ((ordPiH m (q + 1)).1 (Finsupp.single x 1)).support,
          StrictMono y ∧ ∀ j, y j ∈ Finset.univ.image x := by
      intro x y hy
      rw [hpi_single x] at hy
      let S := Finset.univ.image x
      have hv₀ : S.min' (Finset.univ_nonempty.image x) ∈ S := Finset.min'_mem _ _
      have hbdryS : ∀ z ∈ (ordBdry (Finsupp.single x 1)).support, ∀ j, z j ∈ S :=
        support_ordBdry_subset fun z hz j ↦ by
          have hzx : z = x := Finset.mem_singleton.mp (Finsupp.support_single_subset hz)
          rw [hzx]; exact Finset.mem_image_of_mem x (Finset.mem_univ j)
      have hprev := hpi_supp_chain (ordBdry (Finsupp.single x 1)) S hbdryS
      exact support_incCone_subset hv₀ (fun z hz ↦ (hprev z hz).2) (fun z hz ↦ (hprev z hz).1) y hy
    have hh_supp_next : ∀ x : Fin (q + 2) → Fin m,
        ∀ y ∈ ((ordPiH m (q + 1)).2 (Finsupp.single x 1)).support,
          ∀ j, y j ∈ Finset.univ.image x := by
      intro x y hy
      rw [hh_single x] at hy
      let S := Finset.univ.image x
      have hv₀ : S.min' (Finset.univ_nonempty.image x) ∈ S := Finset.min'_mem _ _
      have hbdryS : ∀ z ∈ (ordBdry (Finsupp.single x 1)).support, ∀ j, z j ∈ S :=
        support_ordBdry_subset fun z hz j ↦ by
          have hzx : z = x := Finset.mem_singleton.mp (Finsupp.support_single_subset hz)
          rw [hzx]; exact Finset.mem_image_of_mem x (Finset.mem_univ j)
      refine support_ordCone_subset hv₀ (fun z hz j ↦ ?_) y hy
      have h1 := Finsupp.support_sub hz
      rcases Finset.mem_union.mp h1 with h12 | h3
      · rcases Finset.mem_union.mp (Finsupp.support_sub h12) with hx1 | hpi1
        · have hzx : z = x := Finset.mem_singleton.mp (Finsupp.support_single_subset hx1)
          rw [hzx]; exact Finset.mem_image_of_mem x (Finset.mem_univ j)
        · exact (hpi_supp_next x z hpi1).2 j
      · exact hh_supp_chain (ordBdry (Finsupp.single x 1)) S hbdryS z h3 j
    have hpi_comm : ∀ x : Fin (q + 2) → Fin m,
        ordBdry ((ordPiH m (q + 1)).1 (Finsupp.single x 1)) =
          (ordPiH m q).1 (ordBdry (Finsupp.single x 1)) := by
      intro x
      rw [hpi_single x]
      let S := Finset.univ.image x
      let v₀ := S.min' (Finset.univ_nonempty.image x)
      have hbdryS : ∀ z ∈ (ordBdry (Finsupp.single x 1)).support, ∀ j, z j ∈ S :=
        support_ordBdry_subset fun z hz j ↦ by
          have hzx : z = x := Finset.mem_singleton.mp (Finsupp.support_single_subset hz)
          rw [hzx]; exact Finset.mem_image_of_mem x (Finset.mem_univ j)
      have hprev := hpi_supp_chain (ordBdry (Finsupp.single x 1)) S hbdryS
      have hge : ∀ z ∈ ((ordPiH m q).1 (ordBdry (Finsupp.single x 1))).support, v₀ ≤ z 0 :=
        fun z hz ↦ Finset.min'_le S (z 0) ((hprev z hz).2 0)
      cases q with
      | zero =>
        rw [ordBdry_incCone_zero v₀ _ hge, (ih_eq _).1, ordAug_ordBdry, zero_smul, sub_zero]
      | succ q' =>
        have hbdry0 : ordBdry ((ordPiH m (q' + 1)).1 (ordBdry (Finsupp.single x 1))) = 0 := by
          rw [(ih_eq _).1, ordBdry_ordBdry, map_zero]
        have hadd := ordBdry_incCone_add v₀ ((ordPiH m (q' + 1)).1 (ordBdry (Finsupp.single x 1)))
          (fun z hz ↦ (hprev z hz).1) hge
        rw [hbdry0, map_zero, add_zero] at hadd
        exact hadd
    have hh_hom : ∀ x : Fin (q + 2) → Fin m,
        ordBdry ((ordPiH m (q + 1)).2 (Finsupp.single x 1)) +
          (ordPiH m q).2 (ordBdry (Finsupp.single x 1)) =
          Finsupp.single x 1 - (ordPiH m (q + 1)).1 (Finsupp.single x 1) := by
      intro x
      rw [hh_single x]
      let v₀ := (Finset.univ.image x).min' (Finset.univ_nonempty.image x)
      let d := Finsupp.single x 1 - (ordPiH m (q + 1)).1 (Finsupp.single x 1) -
        (ordPiH m q).2 (ordBdry (Finsupp.single x 1))
      have hd0 : ordBdry d = 0 := by
        simp only [d, map_sub, hpi_comm x]
        cases q with
        | zero =>
          rw [(ih_eq _).2]
          abel
        | succ q' =>
          have h := (ih_eq (ordBdry (Finsupp.single x 1))).2
          rw [ordBdry_ordBdry, map_zero, add_zero] at h
          rw [h]; abel
      have hcone := ordBdry_ordCone_add v₀ d
      rw [hd0, map_zero, add_zero] at hcone
      rw [hcone]; simp only [d]; abel
    refine ⟨hpi_supp_next, hh_supp_next, fun c ↦ ?_⟩
    constructor
    · induction c using Finsupp.induction_linear with
      | zero => simp
      | add c₁ c₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | single x a =>
        have hsmul : Finsupp.single x a = a • Finsupp.single x (1 : ℤ) := by
          simp [Finsupp.smul_single]
        rw [hsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul, hpi_comm x]
    · induction c using Finsupp.induction_linear with
      | zero => simp
      | add c₁ c₂ h₁ h₂ =>
        simp only [map_add]
        have : ordBdry ((ordPiH m (q + 1)).2 c₁) + ordBdry ((ordPiH m (q + 1)).2 c₂) +
            ((ordPiH m q).2 (ordBdry c₁) + (ordPiH m q).2 (ordBdry c₂)) =
            (ordBdry ((ordPiH m (q + 1)).2 c₁) + (ordPiH m q).2 (ordBdry c₁)) +
            (ordBdry ((ordPiH m (q + 1)).2 c₂) + (ordPiH m q).2 (ordBdry c₂)) := by abel
        rw [this, h₁, h₂]; abel
      | single x a =>
        have hsmul : Finsupp.single x a = a • Finsupp.single x (1 : ℤ) := by
          simp [Finsupp.smul_single]
        rw [hsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul, ← smul_add, hh_hom x,
          smul_sub]

private lemma ordPi_eq_zero_of_card_lt {m q : ℕ} (x : Fin (q + 1) → Fin m)
    (hcard : (Finset.univ.image x).card < q + 1) :
    (ordPiH m q).1 (Finsupp.single x 1) = 0 := by
  ext y
  by_contra hne
  have hy : y ∈ ((ordPiH m q).1 (Finsupp.single x 1)).support :=
    Finsupp.mem_support_iff.mpr hne
  obtain ⟨hinc, hsub⟩ := (ordPiH_spec m q).1 x y hy
  have hle : (Finset.univ.image y).card ≤ (Finset.univ.image x).card :=
    Finset.card_le_card fun v hv ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      exact hsub j
  have hcardy : (Finset.univ.image y).card = q + 1 := by
    rw [Finset.card_image_of_injective _ hinc.injective, Finset.card_univ, Fintype.card_fin]
  omega

/-- **Relative Alexander–Spanier Cohomology Vanishing Above Covering Dimension**: for any compact
Hausdorff space $Z$ with `HasCoveringDimLE Z n`, closed subset $A \subseteq Z$, and $k > n$, the
relative Alexander–Spanier cohomology `RelASCohomology Z A k` is trivial. -/
theorem subsingleton_relASCohomology_of_hasCoveringDimLE
    {Z : Type u} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {A : Set Z} (hA : IsClosed A) {n k : ℕ} (hdim : HasCoveringDimLE Z n) (hk : n < k) :
    Subsingleton (RelASCohomology Z A k) := by
  classical
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  refine subsingleton_of_forall_eq 0 fun c ↦ ?_
  obtain ⟨⟨⟨φc, hφA⟩, hφz⟩, rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective φc
  -- `φ` is a raw `(q + 1)`-cochain whose coboundary is locally zero on `Z` and whose restriction
  -- to `A` is locally zero on `A`.
  have hdφ : IsLocallyZeroASCochain (q + 2) (rawASCoboundary (q + 1) φ) := by
    have h0 : asCoboundary Z (q + 1) (asCochainMk φ) = 0 := congrArg Subtype.val hφz
    exact (QuotientAddGroup.eq_zero_iff _).mp h0
  have hφA_loc :
      IsLocallyZeroASCochain (q + 1) (fun x : Fin (q + 2) → A ↦ φ (Subtype.val ∘ x)) := by
    have h0 : asRestrict Z A (q + 1) (asCochainMk φ) = 0 :=
      (asRestrict_eq_zero_iff_mem A (q + 1) _).mpr hφA
    exact (QuotientAddGroup.eq_zero_iff _).mp h0
  -- Build a finite open cover `U : Fin M → Set Z` such that on every `U a`:
  -- (i) `rawASCoboundary (q + 1) φ` vanishes on tuples in `U a`, and
  -- (ii) `φ` vanishes on tuples in `U a ∩ A`.
  have hcov_pt : ∀ z : Z, ∃ U : Set Z, IsOpen U ∧ z ∈ U ∧
      (∀ x : Fin (q + 3) → Z, range x ⊆ U → rawASCoboundary (q + 1) φ x = 0) ∧
      (∀ x : Fin (q + 2) → Z, range x ⊆ U ∩ A → φ x = 0) := by
    intro z
    obtain ⟨V₁, hV₁o, hzV₁, hV₁d⟩ := isLocallyZeroASCochain_iff_forall.mp hdφ z
    by_cases hzA : z ∈ A
    · obtain ⟨W, hWo, hzW, hWz⟩ := isLocallyZeroASCochain_iff_forall.mp hφA_loc ⟨z, hzA⟩
      obtain ⟨U₀, hU₀o, hU₀eq⟩ := isOpen_induced_iff.mp hWo
      have hzU₀ : z ∈ U₀ := by
        have : (⟨z, hzA⟩ : A) ∈ (Subtype.val ⁻¹' U₀ : Set A) := hU₀eq ▸ hzW
        exact this
      refine ⟨V₁ ∩ U₀, hV₁o.inter hU₀o, ⟨hzV₁, hzU₀⟩,
        fun x hx ↦ hV₁d x (hx.trans inter_subset_left), fun x hx ↦ ?_⟩
      let xA : Fin (q + 2) → A := fun j ↦ ⟨x j, (hx ⟨j, rfl⟩).2⟩
      have hxA : range xA ⊆ W := by
        rintro _ ⟨j, rfl⟩
        rw [← hU₀eq]
        exact (hx ⟨j, rfl⟩).1.2
      exact hWz xA hxA
    · refine ⟨V₁ ∩ Aᶜ, hV₁o.inter hA.isOpen_compl, ⟨hzV₁, hzA⟩,
        fun x hx ↦ hV₁d x (hx.trans inter_subset_left), fun x hx ↦ ?_⟩
      exact absurd (hx ⟨0, rfl⟩).2 (hx ⟨0, rfl⟩).1.2
  choose Uz hUzo hzUz hUzd hUzA using hcov_pt
  obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover Uz hUzo
    (fun z _ ↦ mem_iUnion.mpr ⟨z, hzUz z⟩)
  let eF : Fin F.card ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let U : Fin F.card → Set Z := fun a ↦ Uz (eF a).1
  have hUo : ∀ a, IsOpen (U a) := fun a ↦ hUzo (eF a).1
  have hUcov : (⋃ a, U a) = univ := eq_univ_of_forall fun z ↦ by
    have hz := hFcov (mem_univ z)
    simp only [mem_iUnion] at hz
    obtain ⟨y, hyF, hzy⟩ := hz
    exact mem_iUnion.mpr ⟨eF.symm ⟨y, hyF⟩, by simpa [U] using hzy⟩
  -- Star-refine `U`, shrink via `HasCoveringDimLE Z n` to multiplicity ≤ `n + 1`, then take a
  -- closed shrinking `V'` with `closure (V' i) ⊆ V i`.
  obtain ⟨m, W, hWo, hWcov, hWstar⟩ := exists_star_refinement_of_compact_t2 U hUo hUcov
  obtain ⟨V, hVo, hVsub, hVcov, hVcard⟩ := hdim m W hWo hWcov
  obtain ⟨V', hV'o, hV'cl, hV'cov⟩ := exists_closed_shrinking_of_normal m V hVo hVcov
  -- If `Z` is empty, `φ` is already locally zero (and `c = 0`).
  by_cases hZne : Nonempty Z
  · -- Pick `τ : Z → Fin m` with `z ∈ V' (τ z)` and representatives `p : Fin m → Z` preferring `A`.
    have hτ_ex : ∀ z : Z, ∃ i : Fin m, z ∈ V' i := fun z ↦
      mem_iUnion.mp (hV'cov ▸ mem_univ z)
    choose τ hτ using hτ_ex
    let p : Fin m → Z := fun i ↦
      if hA' : (V' i ∩ A).Nonempty then hA'.some
      else if hVne : (V' i).Nonempty then hVne.some
      else hZne.some
    have hp_mem : ∀ z : Z, p (τ z) ∈ V' (τ z) := fun z ↦ by
      unfold p
      by_cases hA' : (V' (τ z) ∩ A).Nonempty
      · simp only [hA', ↓reduceDIte]; exact hA'.some_mem.1
      · have hVne : (V' (τ z)).Nonempty := ⟨z, hτ z⟩
        simp only [hA', hVne, ↓reduceDIte]; exact hVne.some_mem
    have hp_mem_A : ∀ z : Z, z ∈ A → p (τ z) ∈ V' (τ z) ∩ A := fun z hzA ↦ by
      have hA' : (V' (τ z) ∩ A).Nonempty := ⟨z, hτ z, hzA⟩
      unfold p; simp only [hA', ↓reduceDIte]; exact hA'.some_mem
    let g : Z → Z := fun z ↦ p (τ z)
    let α : (Fin (q + 2) → Fin m) → ℤ := fun y ↦ φ (p ∘ y)
    let β : (Fin (q + 1) → Fin m) → ℤ := fun y ↦ ordEval α ((ordPiH m q).2 (Finsupp.single y 1))
    let ψ : (Fin (q + 1) → Z) → ℤ := fun x ↦ β (τ ∘ x) - rawASPrism q id g φ x
    -- Define the open neighborhood `N z₀` around any `z₀ : Z`.
    let N : Z → Set Z := fun z₀ ↦
      (⋂ i ∈ Finset.univ.filter (fun i ↦ z₀ ∈ closure (V' i)), V i) ∩
      (⋂ i ∈ Finset.univ.filter (fun i ↦ z₀ ∉ closure (V' i)), (closure (V' i))ᶜ)
    have hNo : ∀ z₀ : Z, IsOpen (N z₀) := fun z₀ ↦
      (isOpen_biInter_finset fun i _ ↦ hVo i).inter
        (isOpen_biInter_finset fun i _ ↦ isClosed_closure.isOpen_compl)
    have hzN : ∀ z₀ : Z, z₀ ∈ N z₀ := fun z₀ ↦
      ⟨mem_iInter₂.mpr fun i hi ↦ hV'cl i (Finset.mem_filter.mp hi).2,
       mem_iInter₂.mpr fun i hi ↦ (Finset.mem_filter.mp hi).2⟩
    have hN_star : ∀ z₀ : Z, ∃ a : Fin F.card,
        ∀ z ∈ N z₀, z₀ ∈ V (τ z) ∧ z ∈ U a ∧ g z ∈ U a := fun z₀ ↦ by
      obtain ⟨a, ha⟩ := hWstar z₀
      refine ⟨a, fun z hz ↦ ?_⟩
      have hcl : z₀ ∈ closure (V' (τ z)) := by
        by_contra hnot
        have hcompl : z ∈ (closure (V' (τ z)))ᶜ :=
          mem_iInter₂.mp hz.2 (τ z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
        exact hcompl (subset_closure (hτ z))
      have hz₀V : z₀ ∈ V (τ z) := hV'cl (τ z) hcl
      have hWsubU : W (τ z) ⊆ U a := ha (τ z) (hVsub (τ z) hz₀V)
      have hzU : z ∈ U a := hWsubU (hVsub (τ z) (hV'cl (τ z) (subset_closure (hτ z))))
      have hgzU : g z ∈ U a := hWsubU (hVsub (τ z) (hV'cl (τ z) (subset_closure (hp_mem z))))
      exact ⟨hz₀V, hzU, hgzU⟩
    -- 1. `ψ` restricts to a locally zero cochain on `A`.
    have hψA : IsLocallyZeroASCochain q (fun x : Fin (q + 1) → A ↦ ψ (Subtype.val ∘ x)) := by
      rw [isLocallyZeroASCochain_iff_forall]
      rintro ⟨z₀, hz₀A⟩
      obtain ⟨a, ha⟩ := hN_star z₀
      refine ⟨Subtype.val ⁻¹' N z₀, (hNo z₀).preimage continuous_subtype_val, hzN z₀,
        fun x hx ↦ ?_⟩
      have hx_in : ∀ j : Fin (q + 1), (x j).1 ∈ U a ∩ A ∧ g (x j).1 ∈ U a ∩ A := fun j ↦ by
        have hmem : (x j).1 ∈ N z₀ := hx ⟨j, rfl⟩
        obtain ⟨_, hzU, hgzU⟩ := ha (x j).1 hmem
        exact ⟨⟨hzU, (x j).2⟩, ⟨hgzU, (hp_mem_A (x j).1 (x j).2).2⟩⟩
      have hβ0 : β (τ ∘ (Subtype.val ∘ x)) = 0 := by
        refine ordEval_eq_zero_of_support fun y hy ↦ ?_
        have hsub := (ordPiH_spec m q).2.1 (τ ∘ (Subtype.val ∘ x)) y hy
        refine hUzA (eF a).1 (p ∘ y) ?_
        rintro _ ⟨r, rfl⟩
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hsub r)
        change p (y r) ∈ U a ∩ A
        rw [← hj]
        exact (hx_in j).2
      have hP0 : rawASPrism q id g φ (Subtype.val ∘ x) = 0 := by
        change ∑ r : Fin (q + 1), (-1 : ℤ) ^ (r : ℕ) * φ (fun j : Fin (q + 2) ↦
          if h : (j : ℕ) ≤ (r : ℕ) then id ((Subtype.val ∘ x) ⟨j, lt_of_le_of_lt h r.isLt⟩)
          else g ((Subtype.val ∘ x) ⟨(j : ℕ) - 1, by omega⟩)) = 0
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hφ0 : φ (fun j : Fin (q + 2) ↦
            if h : (j : ℕ) ≤ (r : ℕ) then id ((Subtype.val ∘ x) ⟨j, lt_of_le_of_lt h r.isLt⟩)
            else g ((Subtype.val ∘ x) ⟨(j : ℕ) - 1, by omega⟩)) = 0 := by
          refine hUzA (eF a).1 _ ?_
          rintro _ ⟨j, rfl⟩
          dsimp only
          split_ifs
          · exact (hx_in _).1
          · exact (hx_in _).2
        rw [hφ0, mul_zero]
      change β (τ ∘ (Subtype.val ∘ x)) - rawASPrism q id g φ (Subtype.val ∘ x) = 0
      rw [hβ0, hP0, sub_zero]
    -- 2. `rawASCoboundary q ψ - φ` is locally zero on `Z`.
    have hdiff : IsLocallyZeroASCochain (q + 1) (rawASCoboundary q ψ - φ) := by
      rw [isLocallyZeroASCochain_iff_forall]
      intro z₀
      obtain ⟨a, ha⟩ := hN_star z₀
      refine ⟨N z₀, hNo z₀, hzN z₀, fun x hx ↦ ?_⟩
      have hx_star : ∀ j : Fin (q + 2), z₀ ∈ V (τ (x j)) ∧ x j ∈ U a ∧ g (x j) ∈ U a :=
        fun j ↦ ha (x j) (hx ⟨j, rfl⟩)
      have hlin : rawASCoboundary q ψ x =
          rawASCoboundary q (fun y ↦ β (τ ∘ y)) x - rawASCoboundary q (rawASPrism q id g φ) x := by
        change rawASCoboundaryHom Z q ((fun y ↦ β (τ ∘ y)) - rawASPrism q id g φ) x = _
        rw [map_sub]; rfl
      have hβ_cob : rawASCoboundary q (fun y ↦ β (τ ∘ y)) x = φ (g ∘ x) := by
        have h1 : rawASCoboundary q (fun y ↦ β (τ ∘ y)) x = rawASCoboundary q β (τ ∘ x) := by
          simp [rawASCoboundary_def, Function.comp_assoc]
        rw [h1]
        have h2 : rawASCoboundary q β (τ ∘ x) =
            ordEval β (ordBdry (Finsupp.single (τ ∘ x) 1)) := by
          rw [ordEval_ordBdry, ordEval_single, one_mul]
        have h3 : ordEval β (ordBdry (Finsupp.single (τ ∘ x) 1)) =
            ordEval α ((ordPiH m q).2 (ordBdry (Finsupp.single (τ ∘ x) 1))) := by
          have hlinβ : ∀ c : OrdChain m q, ordEval β c = ordEval α ((ordPiH m q).2 c) := by
            intro d
            induction d using Finsupp.induction_linear with
            | zero => simp [ordEval_zero]
            | add d₁ d₂ hd₁ hd₂ => rw [ordEval_add, map_add, ordEval_add, hd₁, hd₂]
            | single y b =>
              have hsm : Finsupp.single y b = b • Finsupp.single y (1 : ℤ) := by
                simp [Finsupp.smul_single]
              rw [hsm, map_zsmul]
              have hsm_eval : ∀ (e : OrdChain m (q + 1)),
                  ordEval α (b • e) = b * ordEval α e := fun e ↦ by
                unfold ordEval; rw [Finsupp.sum_smul_index (by simp)]
                simp only [mul_assoc, ← Finsupp.mul_sum]
              rw [hsm_eval, ← hsm, ordEval_single]
          exact hlinβ _
        have hhom := ((ordPiH_spec m (q + 1)).2.2 (Finsupp.single (τ ∘ x) 1)).2
        have hpi0 : (ordPiH m (q + 1)).1 (Finsupp.single (τ ∘ x) 1) = 0 := by
          refine ordPi_eq_zero_of_card_lt (τ ∘ x) ?_
          have hsub : (Finset.univ.image (τ ∘ x) : Set (Fin m)) ⊆ {i : Fin m | z₀ ∈ V i} := by
            rintro i hi
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hi)
            exact (hx_star j).1
          have hle : (Finset.univ.image (τ ∘ x)).card ≤ n + 1 := by
            rw [← Set.ncard_coe_finset]
            exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hVcard z₀)
          omega
        rw [hpi0, sub_zero] at hhom
        have hbdryH0 : ordEval α (ordBdry ((ordPiH m (q + 1)).2 (Finsupp.single (τ ∘ x) 1))) =
            0 := by
          rw [ordEval_ordBdry]
          refine ordEval_eq_zero_of_support fun y hy ↦ ?_
          have hsub := (ordPiH_spec m (q + 1)).2.1 (τ ∘ x) y hy
          have hcomp : rawASCoboundary (q + 1) α y = rawASCoboundary (q + 1) φ (p ∘ y) := by
            simp [rawASCoboundary_def, α, Function.comp_assoc]
          rw [hcomp]
          refine hUzd (eF a).1 (p ∘ y) ?_
          rintro _ ⟨r, rfl⟩
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hsub r)
          change p (y r) ∈ U a
          rw [← hj]
          exact (hx_star j).2.2
        have hsum_eval : ordEval α (ordBdry ((ordPiH m (q + 1)).2 (Finsupp.single (τ ∘ x) 1))) +
            ordEval α ((ordPiH m q).2 (ordBdry (Finsupp.single (τ ∘ x) 1))) =
            ordEval α (Finsupp.single (τ ∘ x) 1) := by
          rw [← ordEval_add, hhom]
        rw [hbdryH0, zero_add, ordEval_single, one_mul] at hsum_eval
        rw [h2, h3, hsum_eval]
        rfl
      have hP_dφ : rawASPrism (q + 1) id g (rawASCoboundary (q + 1) φ) x = 0 := by
        change ∑ r : Fin (q + 2), (-1 : ℤ) ^ (r : ℕ) * rawASCoboundary (q + 1) φ
          (fun j : Fin (q + 3) ↦
            if h : (j : ℕ) ≤ (r : ℕ) then id (x ⟨j, lt_of_le_of_lt h r.isLt⟩)
            else g (x ⟨(j : ℕ) - 1, by omega⟩)) = 0
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hd0 : rawASCoboundary (q + 1) φ (fun j : Fin (q + 3) ↦
            if h : (j : ℕ) ≤ (r : ℕ) then id (x ⟨j, lt_of_le_of_lt h r.isLt⟩)
            else g (x ⟨(j : ℕ) - 1, by omega⟩)) = 0 := by
          refine hUzd (eF a).1 _ ?_
          rintro _ ⟨j, rfl⟩
          dsimp only
          split_ifs
          · exact (hx_star _).2.1
          · exact (hx_star _).2.2
        rw [hd0, mul_zero]
      have hprism := rawASCoboundary_rawASPrism_add q id g φ x
      rw [hP_dφ, add_zero] at hprism
      change rawASCoboundary q ψ x - φ x = 0
      rw [hlin, hβ_cob, hprism]
      change φ (g ∘ x) - (φ (g ∘ x) - φ (id ∘ x)) - φ x = 0
      simp
    -- Conclude `c = 0` in `RelASCohomology Z A (q + 1)` using `ψ`.
    have hψ_rel : asCochainMk ψ ∈ relASCochainSubgroup Z A q :=
      (asRestrict_eq_zero_iff_mem A q _).mp ((QuotientAddGroup.eq_zero_iff _).mpr hψA)
    have hcob_eq : relASCoboundary Z A q ⟨asCochainMk ψ, hψ_rel⟩ =
        ⟨asCochainMk φ, hφA⟩ := by
      apply Subtype.ext
      change asCoboundary Z q (asCochainMk ψ) = asCochainMk φ
      rw [asCoboundary_asCochainMk, ← sub_eq_zero]
      change asCochainMk (rawASCoboundary q ψ - φ) = 0
      exact (QuotientAddGroup.eq_zero_iff _).mpr hdiff
    change (QuotientAddGroup.mk ⟨⟨asCochainMk φ, hφA⟩, hφz⟩ : RelASCohomology Z A (q + 1)) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    exact (mem_relASCoboundarySubgroup_succ_iff q).mpr ⟨⟨asCochainMk ψ, hψ_rel⟩, hcob_eq⟩
  · -- Empty space `Z`: `φ` is trivially locally zero.
    have hZempty : IsEmpty Z := not_nonempty_iff.mp hZne
    have hφ0 : IsLocallyZeroASCochain (q + 1) φ :=
      isLocallyZeroASCochain_iff_forall.mpr fun z ↦ hZempty.elim z
    have hmk0 : asCochainMk φ = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hφ0
    have hzero : (⟨⟨asCochainMk φ, hφA⟩, hφz⟩ : relASCocycleSubgroup Z A (q + 1)) = 0 := by
      ext; exact hmk0
    change (QuotientAddGroup.mk ⟨⟨asCochainMk φ, hφA⟩, hφz⟩ : RelASCohomology Z A (q + 1)) = 0
    rw [hzero]; rfl

/-- **Reduced Alexander–Spanier Cohomology Vanishing Above Covering Dimension**: for any compact
Hausdorff space $Z$ with `HasCoveringDimLE Z n` and every $k > n$, `ReducedASCohomology Z k` is
trivial. -/
theorem subsingleton_reducedASCohomology_of_hasCoveringDimLE
    {Z : Type u} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {n k : ℕ} (hdim : HasCoveringDimLE Z n) (hk : n < k) :
    Subsingleton (ReducedASCohomology Z k) := by
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hrel : Subsingleton (RelASCohomology Z ∅ (q + 1)) :=
    subsingleton_relASCohomology_of_hasCoveringDimLE isClosed_empty hdim hk
  refine subsingleton_of_forall_eq 0 fun c ↦ ?_
  obtain ⟨⟨φc, hφz⟩, rfl⟩ := QuotientAddGroup.mk_surjective c
  have hφ_empty : φc ∈ relASCochainSubgroup Z ∅ (q + 1) := by
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective φc
    exact (asRestrict_eq_zero_iff_mem (∅ : Set Z) (q + 1) _).mp
      ((QuotientAddGroup.eq_zero_iff _).mpr
        (isLocallyZeroASCochain_iff_forall.mpr fun x ↦ x.2.elim))
  have hφz_rel : (⟨φc, hφ_empty⟩ : relASCochainSubgroup Z ∅ (q + 1)) ∈
      relASCocycleSubgroup Z ∅ (q + 1) := Subtype.ext hφz
  have hc0 :
      (QuotientAddGroup.mk ⟨⟨φc, hφ_empty⟩, hφz_rel⟩ : RelASCohomology Z ∅ (q + 1)) = 0 :=
    Subsingleton.elim _ _
  obtain ⟨⟨ψc, _⟩, hψ⟩ := (mem_relASCoboundarySubgroup_succ_iff q).mp
    ((QuotientAddGroup.eq_zero_iff _).mp hc0)
  have hcob : asCoboundary Z q ψc = φc := congrArg Subtype.val hψ
  exact (QuotientAddGroup.eq_zero_iff (⟨φc, hφz⟩ : asCocycleSubgroup Z (q + 1))).mpr
    ⟨ψc, Subtype.ext hcob⟩

end CohomologicalVanishing

end PaperLib


