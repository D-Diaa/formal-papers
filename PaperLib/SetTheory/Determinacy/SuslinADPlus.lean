module

public import PaperLib.SetTheory.FineStructureDeterminacy.ProjectiveGames

/-!
# $\kappa$-Suslin Sets, Leftmost-Branch Uniformization, $\infty$-Borel Sets, and $\mathrm{AD}^+$

Under standard Lean axioms, descriptive set theory and Woodin's $\mathrm{AD}^+$ foundations over
Baire space $\mathbb{N}^\omega$:
1. **$\kappa$-Suslin sets and Suslin cardinals (`Descriptive`)**:
   `IsPrefixClosedTree`, `suslinTreeProj`, `IsKappaSuslin`, `IsSuslin`, `IsSuslinCardinal`,
   closure under monotonicity, intersections, and unions, Suslin's characterization of analytic
   sets (`isKappaSuslin_aleph0_iff_analyticSet`), and concrete Suslin cardinal witnesses
   `isSuslinCardinal_one` and `isSuslinCardinal_aleph0`.
2. **Leftmost-branch tree uniformization (`Descriptive`)**:
   `exists_leftmost_branch_of_mem_suslinTreeProj` and `suslinTree_uniformization` for trees on
   `ℕ × α` with well-ordered witness alphabet `α`.
3. **$\infty$-Borel sets and Lusin–Sierpiński unfolding (`Descriptive`)**:
   `InfinityBorelCode`, `InfinityBorelCode.eval`, `IsInfinityBorel`, `OrdInfinityBorelCode`,
   Borel containment (`MeasurableSet.isInfinityBorel`), and the Lusin–Sierpiński theorem that
   every $\kappa$-Suslin set is $\infty$-Borel (`IsKappaSuslin.isInfinityBorel`,
   `IsSuslin.isInfinityBorel`).
4. **Ordinal determinacy and Woodin's $\mathrm{AD}^+$ (`Descriptive`, `ZFSet`, `ZFClass`)**:
   `OrdinalDeterminacy`, `IsOpen.ordinalDeterminacy`, `AxiomADPlus`, `AxiomADPlus.isInfinityBorel`,
   `AxiomADPlus.toRealDeterminacy`, `not_axiomADPlus`, `ZFSet`-encodings of $\infty$-Borel codes
   and ordinal strategies, `ZFClass.SatisfiesInfinityBorel`, `ZFClass.SatisfiesOrdinalDeterminacy`,
   `ZFClass.SatisfiesADPlus`, `ZFClass.not_satisfiesADPlus_univ`, full model witness
   `ZFClass.openADPlusModel_satisfiesADPlus`, and `ZFClass.exists_satisfiesDC_realDet_not_adPlus`.
-/

universe u v

public section

open Cardinal Filter Function MeasureTheory PiNat Set TopologicalSpace Topology

namespace Descriptive

private lemma isOpen_preimage_eq {X β : Type*} [TopologicalSpace X] [TopologicalSpace β]
    [DiscreteTopology β] {f : X → β} (hf : Continuous f) (c : β) :
    IsOpen {x : X | f x = c} :=
  (isOpen_discrete ({c} : Set β)).preimage hf

private lemma exists_prefix_of_prefix_map {α β : Type*} {f : α → β} {s : List β} {t : List α}
    (h : s <+: t.map f) : ∃ t₁ : List α, t₁ <+: t ∧ t₁.map f = s := by
  rcases h with ⟨r, hr⟩
  refine ⟨t.take s.length, List.take_prefix _ _, ?_⟩
  rw [List.map_take, ← hr, List.take_left]

/-! ### 1. $\kappa$-Suslin Sets, Suslin Sets, and Suslin Cardinals -/

section SuslinSets

/-- A set `T : Set (List α)` of finite sequences is **prefix-closed** (a tree on `α`). -/
def IsPrefixClosedTree {α : Type*} (T : Set (List α)) : Prop :=
  ∀ ⦃s t : List α⦄, s <+: t → t ∈ T → s ∈ T

lemma isPrefixClosedTree_def {α : Type*} (T : Set (List α)) :
    IsPrefixClosedTree T = ∀ ⦃s t : List α⦄, s <+: t → t ∈ T → s ∈ T := propext Iff.rfl

lemma isPrefixClosedTree_iff {α : Type*} {T : Set (List α)} :
    IsPrefixClosedTree T ↔ ∀ ⦃s t : List α⦄, s <+: t → t ∈ T → s ∈ T := Iff.rfl

/-- Projection `p[T] ⊆ (ℕ → ℕ)` of a tree `T` on `ℕ × α`. -/
def suslinTreeProj {α : Type*} (T : Set (List (ℕ × α))) : Set (ℕ → ℕ) :=
  {x : ℕ → ℕ | ∃ f : ℕ → α, ∀ n : ℕ, List.ofFn (fun i : Fin n ↦ (x i, f i)) ∈ T}

lemma suslinTreeProj_def {α : Type*} (T : Set (List (ℕ × α))) :
    suslinTreeProj T =
      {x : ℕ → ℕ | ∃ f : ℕ → α, ∀ n : ℕ, List.ofFn (fun i : Fin n ↦ (x i, f i)) ∈ T} :=
  Set.ext fun _ ↦ Iff.rfl

@[simp, grind =] lemma mem_suslinTreeProj_iff {α : Type*} {T : Set (List (ℕ × α))} {x : ℕ → ℕ} :
    x ∈ suslinTreeProj T ↔ ∃ f : ℕ → α, ∀ n : ℕ, List.ofFn (fun i : Fin n ↦ (x i, f i)) ∈ T :=
  Iff.rfl

/-- A set `A ⊆ (ℕ → ℕ)` is **`κ`-Suslin** if `A = p[T]` for some tree `T` on `ℕ × κ.out`. -/
def IsKappaSuslin (κ : Cardinal.{0}) (A : Set (ℕ → ℕ)) : Prop :=
  ∃ T : Set (List (ℕ × κ.out)), IsPrefixClosedTree T ∧ suslinTreeProj T = A

lemma isKappaSuslin_def (κ : Cardinal.{0}) (A : Set (ℕ → ℕ)) :
    IsKappaSuslin κ A =
      ∃ T : Set (List (ℕ × κ.out)), IsPrefixClosedTree T ∧ suslinTreeProj T = A := propext Iff.rfl

lemma isKappaSuslin_iff {κ : Cardinal.{0}} {A : Set (ℕ → ℕ)} :
    IsKappaSuslin κ A ↔
      ∃ T : Set (List (ℕ × κ.out)), IsPrefixClosedTree T ∧ suslinTreeProj T = A := Iff.rfl

/-- A set `A ⊆ (ℕ → ℕ)` is **Suslin** if it is `κ`-Suslin for some cardinal `κ : Cardinal.{0}`. -/
def IsSuslin (A : Set (ℕ → ℕ)) : Prop :=
  ∃ κ : Cardinal.{0}, IsKappaSuslin κ A

lemma isSuslin_def (A : Set (ℕ → ℕ)) :
    IsSuslin A = ∃ κ : Cardinal.{0}, IsKappaSuslin κ A := propext Iff.rfl

lemma isSuslin_iff {A : Set (ℕ → ℕ)} :
    IsSuslin A ↔ ∃ κ : Cardinal.{0}, IsKappaSuslin κ A := Iff.rfl

/-- A cardinal `κ : Cardinal.{0}` is a **Suslin cardinal** if there exists a `κ`-Suslin set
`A ⊆ (ℕ → ℕ)` that is not `μ`-Suslin for any cardinal `μ < κ`. -/
def IsSuslinCardinal (κ : Cardinal.{0}) : Prop :=
  ∃ A : Set (ℕ → ℕ), IsKappaSuslin κ A ∧ ∀ μ : Cardinal.{0}, μ < κ → ¬ IsKappaSuslin μ A

lemma isSuslinCardinal_def (κ : Cardinal.{0}) :
    IsSuslinCardinal κ =
      ∃ A : Set (ℕ → ℕ), IsKappaSuslin κ A ∧ ∀ μ : Cardinal.{0}, μ < κ → ¬ IsKappaSuslin μ A :=
  propext Iff.rfl

lemma isSuslinCardinal_iff {κ : Cardinal.{0}} :
    IsSuslinCardinal κ ↔
      ∃ A : Set (ℕ → ℕ), IsKappaSuslin κ A ∧ ∀ μ : Cardinal.{0}, μ < κ → ¬ IsKappaSuslin μ A :=
  Iff.rfl

/-- Every closed subset of Baire space `ℕ → ℕ` is `1`-Suslin. -/
theorem IsClosed.isKappaSuslin_one {F : Set (ℕ → ℕ)} (hF : IsClosed F) :
    IsKappaSuslin 1 F := by
  have hmk : #(1 : Cardinal.{0}).out = 1 := Cardinal.mk_out 1
  have hne : Nonempty (1 : Cardinal.{0}).out :=
    Cardinal.mk_ne_zero_iff.mp (by rw [hmk]; exact one_ne_zero)
  rcases hne with ⟨u₀⟩
  let T : Set (List (ℕ × (1 : Cardinal.{0}).out)) :=
    {s | (wordCylinder (s.map Prod.fst) ∩ F).Nonempty}
  refine ⟨T, fun s t hst ⟨x, hx⟩ ↦ ⟨x, (hst.map Prod.fst).wordCylinder_subset hx.1, hx.2⟩,
    Set.ext fun x ↦ ?_⟩
  simp only [mem_suslinTreeProj_iff]
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun hxF ↦ ⟨fun _ ↦ u₀, fun n ↦ ?_⟩⟩
  · rw [← hF.closure_eq, mem_closure_iff]
    intro U hU hxU
    obtain ⟨n, hn⟩ := exists_wordCylinder_seqPrefix_subset hU hxU
    have hmap : (List.ofFn (fun i : Fin n ↦ (x i, f i))).map Prod.fst = seqPrefix x n :=
      List.ext_getElem (by simp) fun i hi₁ _ ↦ by simp [getElem_seqPrefix]
    obtain ⟨y, hy⟩ := hf n
    rw [hmap] at hy
    exact ⟨y, hn hy.1, hy.2⟩
  · refine ⟨x, ?_, hxF⟩
    have hmap : (List.ofFn (fun i : Fin n ↦ (x i, u₀))).map Prod.fst = seqPrefix x n :=
      List.ext_getElem (by simp) fun i hi₁ _ ↦ by simp [getElem_seqPrefix]
    rw [hmap]
    exact self_mem_wordCylinder_seqPrefix x n

/-- Every projection of a closed subset of `(ℕ → ℕ) × (ℕ → ℕ)` is `ℵ₀`-Suslin. -/
theorem isKappaSuslin_aleph0_of_exists_isClosed_proj {A : Set (ℕ → ℕ)}
    (h : ∃ F : Set ((ℕ → ℕ) × (ℕ → ℕ)), IsClosed F ∧ A = Prod.fst '' F) :
    IsKappaSuslin Cardinal.aleph0 A := by
  rcases h with ⟨F, hF, rfl⟩
  obtain ⟨heq⟩ := Cardinal.eq.mp (show #ℕ = #(Cardinal.aleph0).out by
    rw [Cardinal.mk_nat, Cardinal.mk_out])
  let F' : Set (ℕ → ℕ × ℕ) := {z | (fun i ↦ (z i).1, fun i ↦ (z i).2) ∈ F}
  have hF'_closed : IsClosed F' :=
    hF.preimage ((continuous_pi fun i ↦ continuous_fst.comp (continuous_apply i)).prodMk
      (continuous_pi fun i ↦ continuous_snd.comp (continuous_apply i)))
  let T : Set (List (ℕ × (Cardinal.aleph0).out)) :=
    {s | (wordCylinder (s.map fun p ↦ (p.1, heq.symm p.2)) ∩ F').Nonempty}
  refine ⟨T, fun s t hst ⟨z, hz⟩ ↦ ⟨z, (hst.map _).wordCylinder_subset hz.1, hz.2⟩,
    Set.ext fun x ↦ ?_⟩
  simp only [mem_suslinTreeProj_iff, mem_image, Prod.exists, exists_and_right, exists_eq_right]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨fun n ↦ heq.symm (f n), ?_⟩,
    fun ⟨y, hyF⟩ ↦ ⟨fun n ↦ heq (y n), fun n ↦ ?_⟩⟩
  · have hmem : (fun i ↦ (x i, heq.symm (f i))) ∈ F' := by
      rw [← hF'_closed.closure_eq, mem_closure_iff]
      intro U hU hzU
      obtain ⟨n, hn⟩ := exists_wordCylinder_seqPrefix_subset hU hzU
      have hmap : (List.ofFn (fun i : Fin n ↦ (x i, f i))).map
          (fun p ↦ (p.1, heq.symm p.2)) = seqPrefix (fun i ↦ (x i, heq.symm (f i))) n :=
        List.ext_getElem (by simp) fun i hi₁ _ ↦ by simp [getElem_seqPrefix]
      obtain ⟨z, hz⟩ := hf n
      rw [hmap] at hz
      exact ⟨z, hn hz.1, hz.2⟩
    exact hmem
  · refine ⟨fun i ↦ (x i, y i), ?_, hyF⟩
    have hmap : (List.ofFn (fun i : Fin n ↦ (x i, heq (y i)))).map
        (fun p ↦ (p.1, heq.symm p.2)) = seqPrefix (fun i ↦ (x i, y i)) n :=
      List.ext_getElem (by simp) fun i hi₁ _ ↦ by simp [getElem_seqPrefix]
    rw [hmap]
    exact self_mem_wordCylinder_seqPrefix (fun i ↦ (x i, y i)) n

/-- **Suslin's Characterization of Analytic Sets**: a subset `A ⊆ (ℕ → ℕ)` is `ℵ₀`-Suslin iff it
is analytic (`AnalyticSet A`). -/
theorem isKappaSuslin_aleph0_iff_analyticSet {A : Set (ℕ → ℕ)} :
    IsKappaSuslin Cardinal.aleph0 A ↔ AnalyticSet A := by
  refine ⟨fun ⟨T, _, hproj⟩ ↦ ?_, fun hA ↦
    isKappaSuslin_aleph0_of_exists_isClosed_proj
      (isProjectiveSigma_one_iff.mp hA.isProjectiveSigma_one)⟩
  obtain ⟨heq⟩ := Cardinal.eq.mp (show #ℕ = #(Cardinal.aleph0).out by
    rw [Cardinal.mk_nat, Cardinal.mk_out])
  let F : Set ((ℕ → ℕ) × (ℕ → ℕ)) :=
    ⋂ n : ℕ, {p | List.ofFn (fun i : Fin n ↦ (p.1 i, heq (p.2 i))) ∈ T}
  have hF_closed : IsClosed F := by
    refine isClosed_iInter fun n ↦ isClosed_iff_clusterPt.mpr fun p hp ↦ ?_
    let U : Set ((ℕ → ℕ) × (ℕ → ℕ)) :=
      (⋂ i : Fin n, {q | q.1 i.1 = p.1 i.1}) ∩ (⋂ i : Fin n, {q | q.2 i.1 = p.2 i.1})
    have hU : IsOpen U :=
      (isOpen_iInter_of_finite fun i : Fin n ↦
        isOpen_preimage_eq (f := fun q : (ℕ → ℕ) × (ℕ → ℕ) ↦ q.1 i.1)
          ((continuous_apply i.1).comp continuous_fst) (p.1 i.1)).inter
      (isOpen_iInter_of_finite fun i : Fin n ↦
        isOpen_preimage_eq (f := fun q : (ℕ → ℕ) × (ℕ → ℕ) ↦ q.2 i.1)
          ((continuous_apply i.1).comp continuous_snd) (p.2 i.1))
    obtain ⟨q, hqU, hqT⟩ := (clusterPt_principal_iff.mp hp) U
      (hU.mem_nhds ⟨mem_iInter.mpr fun _ ↦ rfl, mem_iInter.mpr fun _ ↦ rfl⟩)
    have hlist : List.ofFn (fun i : Fin n ↦ (p.1 i, heq (p.2 i))) =
        List.ofFn (fun i : Fin n ↦ (q.1 i, heq (q.2 i))) :=
      List.ext_getElem (by simp) fun i hi₁ _ ↦ by
        have hi : i < n := by simpa using hi₁
        simp only [List.getElem_ofFn, Prod.mk.injEq]
        exact ⟨(mem_iInter.mp hqU.1 ⟨i, hi⟩).symm,
          congrArg heq (mem_iInter.mp hqU.2 ⟨i, hi⟩).symm⟩
    change List.ofFn (fun i : Fin n ↦ (p.1 i, heq (p.2 i))) ∈ T
    rw [hlist]; exact hqT
  have hA_eq : A = Prod.fst '' F := by
    rw [← hproj]
    ext x
    simp only [mem_suslinTreeProj_iff, F, mem_image, mem_iInter, mem_ofPred_eq, Prod.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨f, hf⟩ ↦ ⟨fun n ↦ heq.symm (f n), fun n ↦ by simpa using hf n⟩,
      fun ⟨y, hy⟩ ↦ ⟨fun n ↦ heq (y n), hy⟩⟩
  exact (isProjectiveSigma_one_iff.mpr ⟨F, hF_closed, hA_eq⟩).analyticSet

theorem IsKappaSuslin.isSuslin {κ : Cardinal.{0}} {A : Set (ℕ → ℕ)}
    (h : IsKappaSuslin κ A) : IsSuslin A := ⟨κ, h⟩

theorem isSuslin_of_analyticSet {A : Set (ℕ → ℕ)} (hA : AnalyticSet A) : IsSuslin A :=
  ⟨Cardinal.aleph0, isKappaSuslin_aleph0_iff_analyticSet.mpr hA⟩

theorem isSuslin_of_measurableSet {A : Set (ℕ → ℕ)} (hA : MeasurableSet A) : IsSuslin A :=
  isSuslin_of_analyticSet hA.analyticSet

private lemma extract_branch_of_inj_map {α β : Type*} {ι : α → β} (hι : Function.Injective ι)
    {T : Set (List (ℕ × α))} {x : ℕ → ℕ} {g : ℕ → β}
    (hg : ∀ n : ℕ, ∃ t ∈ T, t.map (Prod.map id ι) = List.ofFn (fun i : Fin n ↦ (x i, g i))) :
    x ∈ suslinTreeProj T := by
  have hex (n : ℕ) : ∃ a : α, ι a = g n := by
    obtain ⟨t, _, ht⟩ := hg (n + 1)
    have hlen : t.length = n + 1 := by have := congrArg List.length ht; simpa using this
    have hget := congrArg (fun l ↦ l[n]?) ht
    simp only [List.getElem?_map, List.getElem?_ofFn, Nat.lt_succ_self, ↓reduceDIte] at hget
    cases ht_elem : t[n]? with
    | none => exact absurd (List.getElem?_eq_none_iff.mp ht_elem) (by omega)
    | some p =>
      rw [ht_elem] at hget
      simp only [Option.map_some, Option.some.injEq] at hget
      exact ⟨p.2, congrArg Prod.snd hget⟩
  choose f hf_eq using hex
  refine ⟨f, fun n ↦ ?_⟩
  obtain ⟨t, htT, ht⟩ := hg n
  have hteq : t = List.ofFn (fun i : Fin n ↦ (x i, f i)) :=
    List.ext_getElem (by have := congrArg List.length ht; simpa using this) fun i hi₁ hi₂ ↦ by
      have hget := congrArg (fun l ↦ l[i]?) ht
      have hi_lt : i < n := by simpa using hi₂
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi₁, List.getElem?_ofFn, hi_lt,
        ↓reduceDIte, Option.map_some, Option.some.injEq] at hget
      have h1 : t[i].1 = x i := by simpa using congrArg Prod.fst hget
      have h2 : ι t[i].2 = g i := by simpa using congrArg Prod.snd hget
      simp only [List.getElem_ofFn]
      exact Prod.ext h1 (hι (h2.trans (hf_eq i).symm))
  rwa [hteq] at htT

/-- Monotonicity of `IsKappaSuslin` in the cardinal parameter `κ`. -/
theorem IsKappaSuslin.mono {κ μ : Cardinal.{0}} (hκμ : κ ≤ μ) {A : Set (ℕ → ℕ)}
    (hA : IsKappaSuslin κ A) : IsKappaSuslin μ A := by
  rcases hA with ⟨T, hT, rfl⟩
  rcases eq_or_ne κ 0 with rfl | hκ0
  · have hemp : IsEmpty (0 : Cardinal.{0}).out := Cardinal.mk_eq_zero_iff.mp (Cardinal.mk_out 0)
    have hproj : suslinTreeProj T = ∅ :=
      Set.ext fun x ↦ ⟨fun ⟨f, _⟩ ↦ hemp.elim (f 0), False.elim⟩
    rw [hproj]
    exact ⟨∅, fun _ _ _ h ↦ False.elim h,
      Set.ext fun x ↦ ⟨fun ⟨_, hf⟩ ↦ False.elim (hf 0), False.elim⟩⟩
  · obtain ⟨ι⟩ := Cardinal.out_embedding.mp hκμ
    let T' : Set (List (ℕ × μ.out)) := {s | ∃ t ∈ T, t.map (Prod.map id ι) = s}
    refine ⟨T', ?_, Set.ext fun x ↦ ?_⟩
    · rintro s₁ s₂ hpref ⟨t₂, ht₂, rfl⟩
      obtain ⟨t₁, ht₁_pref, ht₁_map⟩ := exists_prefix_of_prefix_map hpref
      exact ⟨t₁, hT ht₁_pref ht₂, ht₁_map⟩
    · simp only [mem_suslinTreeProj_iff, T', mem_ofPred_eq]
      exact ⟨fun ⟨g, hg⟩ ↦ extract_branch_of_inj_map ι.injective hg,
        fun ⟨f, hf⟩ ↦ ⟨fun n ↦ ι (f n), fun n ↦
          ⟨_, hf n, List.ext_getElem (by simp) fun i _ _ ↦ by simp⟩⟩⟩

/-- Product-cardinal intersection closure for Suslin sets. -/
theorem IsKappaSuslin.mul_inter {κ μ : Cardinal.{0}} {A B : Set (ℕ → ℕ)}
    (hA : IsKappaSuslin κ A) (hB : IsKappaSuslin μ B) :
    IsKappaSuslin (κ * μ) (A ∩ B) := by
  rcases hA with ⟨T₁, hT₁, rfl⟩
  rcases hB with ⟨T₂, hT₂, rfl⟩
  obtain ⟨heq⟩ := Cardinal.eq.mp (show #(κ.out × μ.out) = #(κ * μ).out by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_out, Cardinal.mk_out,
      Cardinal.mk_out])
  let T : Set (List (ℕ × (κ * μ).out)) :=
    {s | (s.map fun p ↦ (p.1, (heq.symm p.2).1)) ∈ T₁ ∧
         (s.map fun p ↦ (p.1, (heq.symm p.2).2)) ∈ T₂}
  refine ⟨T, fun s t hst ⟨h1, h2⟩ ↦ ⟨hT₁ (hst.map _) h1, hT₂ (hst.map _) h2⟩, Set.ext fun x ↦ ?_⟩
  simp only [mem_suslinTreeProj_iff, mem_inter_iff, T, mem_ofPred_eq]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨⟨fun n ↦ (heq.symm (f n)).1, fun n ↦ ?_⟩,
      ⟨fun n ↦ (heq.symm (f n)).2, fun n ↦ ?_⟩⟩,
    fun ⟨⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩⟩ ↦ ⟨fun n ↦ heq (f₁ n, f₂ n), fun n ↦ ⟨?_, ?_⟩⟩⟩
  · simpa [List.map_ofFn, Function.comp_def] using (hf n).1
  · simpa [List.map_ofFn, Function.comp_def] using (hf n).2
  · simpa [List.map_ofFn, Function.comp_def] using hf₁ n
  · simpa [List.map_ofFn, Function.comp_def] using hf₂ n

/-- Intersection closure of `IsKappaSuslin κ` whenever `κ * κ ≤ κ`. -/
theorem IsKappaSuslin.inter {κ : Cardinal.{0}} (hκ : κ * κ ≤ κ) {A B : Set (ℕ → ℕ)}
    (hA : IsKappaSuslin κ A) (hB : IsKappaSuslin κ B) : IsKappaSuslin κ (A ∩ B) :=
  (hA.mul_inter hB).mono hκ

/-- Sum-cardinal union closure for Suslin sets. -/
theorem IsKappaSuslin.add_union {κ μ : Cardinal.{0}} {A B : Set (ℕ → ℕ)}
    (hA : IsKappaSuslin κ A) (hB : IsKappaSuslin μ B) :
    IsKappaSuslin (κ + μ) (A ∪ B) := by
  rcases hA with ⟨T₁, hT₁, rfl⟩
  rcases hB with ⟨T₂, hT₂, rfl⟩
  obtain ⟨heq⟩ := Cardinal.eq.mp (show #(κ.out ⊕ μ.out) = #(κ + μ).out by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_out, Cardinal.mk_out,
      Cardinal.mk_out])
  let ι₁ : κ.out → (κ + μ).out := fun a ↦ heq (Sum.inl a)
  let ι₂ : μ.out → (κ + μ).out := fun b ↦ heq (Sum.inr b)
  have hι₁ : Function.Injective ι₁ := heq.injective.comp Sum.inl_injective
  have hι₂ : Function.Injective ι₂ := heq.injective.comp Sum.inr_injective
  let T : Set (List (ℕ × (κ + μ).out)) :=
    {s | (∃ t ∈ T₁, t.map (Prod.map id ι₁) = s) ∨ (∃ t ∈ T₂, t.map (Prod.map id ι₂) = s)}
  refine ⟨T, fun s₁ s₂ hpref hmem ↦ ?_, Set.ext fun x ↦ ?_⟩
  · rcases hmem with ⟨t₂, ht₂, rfl⟩ | ⟨t₂, ht₂, rfl⟩
    · obtain ⟨t₁, ht₁_p, ht₁_m⟩ := exists_prefix_of_prefix_map hpref
      exact Or.inl ⟨t₁, hT₁ ht₁_p ht₂, ht₁_m⟩
    · obtain ⟨t₁, ht₁_p, ht₁_m⟩ := exists_prefix_of_prefix_map hpref
      exact Or.inr ⟨t₁, hT₂ ht₁_p ht₂, ht₁_m⟩
  · simp only [mem_suslinTreeProj_iff, mem_union, T, mem_ofPred_eq]
    refine ⟨fun ⟨f, hf⟩ ↦ ?_, ?_⟩
    · have h0_eq : ∀ {γ : Type 0} {j : γ → (κ + μ).out} {t : List (ℕ × γ)} {n : ℕ},
          t.map (Prod.map id j) = List.ofFn (fun i : Fin (n + 1) ↦ (x i, f i)) →
          ∃ c : γ, j c = f 0 := by
        intro γ j t n ht
        have hlen : t.length = n + 1 := by have := congrArg List.length ht; simpa using this
        have hget0 := congrArg (fun l ↦ l[0]?) ht
        simp only [List.getElem?_map, List.getElem?_ofFn, Nat.zero_lt_succ, ↓reduceDIte] at hget0
        cases ht0 : t[0]? with
        | none => exact absurd (List.getElem?_eq_none_iff.mp ht0) (by omega)
        | some p =>
          rw [ht0] at hget0
          simp only [Option.map_some, Option.some.injEq] at hget0
          exact ⟨p.2, congrArg Prod.snd hget0⟩
      cases h0 : heq.symm (f 0) with
      | inl a₀ =>
        left
        refine extract_branch_of_inj_map (g := f) hι₁ fun n ↦ ?_
        cases n with
        | zero =>
          rcases hf 1 with ⟨t, htT, _⟩ | ⟨t, _, ht⟩
          · exact ⟨[], hT₁ List.nil_prefix htT, rfl⟩
          · obtain ⟨b, hb⟩ := h0_eq ht
            have := congrArg heq.symm hb
            simp [ι₂, h0] at this
        | succ n =>
          rcases hf (n + 1) with ⟨t, htT, ht⟩ | ⟨t, _, ht⟩
          · exact ⟨t, htT, ht⟩
          · obtain ⟨b, hb⟩ := h0_eq ht
            have := congrArg heq.symm hb
            simp [ι₂, h0] at this
      | inr b₀ =>
        right
        refine extract_branch_of_inj_map (g := f) hι₂ fun n ↦ ?_
        cases n with
        | zero =>
          rcases hf 1 with ⟨t, _, ht⟩ | ⟨t, htT, _⟩
          · obtain ⟨a, ha⟩ := h0_eq ht
            have := congrArg heq.symm ha
            simp [ι₁, h0] at this
          · exact ⟨[], hT₂ List.nil_prefix htT, rfl⟩
        | succ n =>
          rcases hf (n + 1) with ⟨t, _, ht⟩ | ⟨t, htT, ht⟩
          · obtain ⟨a, ha⟩ := h0_eq ht
            have := congrArg heq.symm ha
            simp [ι₁, h0] at this
          · exact ⟨t, htT, ht⟩
    · rintro (⟨f, hf⟩ | ⟨f, hf⟩)
      · exact ⟨fun n ↦ ι₁ (f n), fun n ↦
          Or.inl ⟨_, hf n, List.ext_getElem (by simp) fun i _ _ ↦ by simp⟩⟩
      · exact ⟨fun n ↦ ι₂ (f n), fun n ↦
          Or.inr ⟨_, hf n, List.ext_getElem (by simp) fun i _ _ ↦ by simp⟩⟩

/-- Union closure of `IsKappaSuslin κ` whenever `κ + κ ≤ κ`. -/
theorem IsKappaSuslin.union {κ : Cardinal.{0}} (hκ : κ + κ ≤ κ) {A B : Set (ℕ → ℕ)}
    (hA : IsKappaSuslin κ A) (hB : IsKappaSuslin κ B) : IsKappaSuslin κ (A ∪ B) :=
  (hA.add_union hB).mono hκ

theorem IsSuslin.inter {A B : Set (ℕ → ℕ)} (hA : IsSuslin A) (hB : IsSuslin B) :
    IsSuslin (A ∩ B) :=
  let ⟨κ, hκ⟩ := hA; let ⟨μ, hμ⟩ := hB; ⟨κ * μ, hκ.mul_inter hμ⟩

theorem IsSuslin.union {A B : Set (ℕ → ℕ)} (hA : IsSuslin A) (hB : IsSuslin B) :
    IsSuslin (A ∪ B) :=
  let ⟨κ, hκ⟩ := hA; let ⟨μ, hμ⟩ := hB; ⟨κ + μ, hκ.add_union hμ⟩

/-- Concrete witness: `1` is a Suslin cardinal (witnessed by `Set.univ`). -/
theorem isSuslinCardinal_one : IsSuslinCardinal 1 := by
  refine ⟨Set.univ, IsClosed.isKappaSuslin_one isClosed_univ, fun μ hμ ⟨T, _, hproj⟩ ↦ ?_⟩
  have hμ0 : μ = 0 := Cardinal.lt_one_iff.mp hμ
  subst hμ0
  have hemp : IsEmpty (0 : Cardinal.{0}).out := Cardinal.mk_eq_zero_iff.mp (Cardinal.mk_out 0)
  have hmem := Set.ext_iff.mp hproj (fun _ ↦ 0)
  simp only [mem_suslinTreeProj_iff, mem_univ] at hmem
  rcases hmem.mpr trivial with ⟨f, _⟩
  exact hemp.elim (f 0)

/-- Concrete witness: `ℵ₀` is a Suslin cardinal (witnessed by the non-closed analytic set
`{x : ℕ → ℕ | ∃ n : ℕ, x n = 0}`). -/
theorem isSuslinCardinal_aleph0 : IsSuslinCardinal Cardinal.aleph0 := by
  let A : Set (ℕ → ℕ) := {x : ℕ → ℕ | ∃ n : ℕ, x n = 0}
  refine ⟨A, ?_, ?_⟩
  · refine isKappaSuslin_aleph0_of_exists_isClosed_proj
      ⟨{p : (ℕ → ℕ) × (ℕ → ℕ) | p.1 (p.2 0) = 0}, ?_, ?_⟩
    · refine isClosed_eq ?_ continuous_const
      refine continuous_iff_continuousAt.mpr fun p ↦ ?_
      let n₀ := p.2 0
      let U : Set ((ℕ → ℕ) × (ℕ → ℕ)) := {q | q.2 0 = n₀} ∩ {q | q.1 n₀ = p.1 n₀}
      have hU : IsOpen U :=
        (isOpen_preimage_eq (f := fun q : (ℕ → ℕ) × (ℕ → ℕ) ↦ q.2 0)
          ((continuous_apply 0).comp continuous_snd) n₀).inter
          (isOpen_preimage_eq (f := fun q : (ℕ → ℕ) × (ℕ → ℕ) ↦ q.1 n₀)
            ((continuous_apply n₀).comp continuous_fst) (p.1 n₀))
      have hev : ∀ᶠ q : (ℕ → ℕ) × (ℕ → ℕ) in 𝓝 p, q.1 (q.2 0) = p.1 (p.2 0) := by
        filter_upwards [hU.mem_nhds ⟨rfl, rfl⟩] with q hq
        simp only [U, mem_inter_iff, mem_ofPred_eq] at hq
        simp [hq.1, hq.2, n₀]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    · ext x
      simp only [A, mem_ofPred_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨n, hn⟩ ↦ ⟨fun _ ↦ n, hn⟩, fun ⟨y, hy⟩ ↦ ⟨y 0, hy⟩⟩
  · intro μ hμ ⟨T, _, hproj⟩
    have hfin : Finite μ.out := Cardinal.lt_aleph0_iff_finite.mp (by rwa [Cardinal.mk_out])
    let _ : TopologicalSpace μ.out := ⊥
    have : DiscreteTopology μ.out := ⟨rfl⟩
    have : CompactSpace μ.out := Finite.compactSpace
    have : CompactSpace (ℕ → μ.out) := Pi.compactSpace
    let K : Set ((ℕ → ℕ) × (ℕ → μ.out)) :=
      ⋂ n : ℕ, {p | List.ofFn (fun i : Fin n ↦ (p.1 i, p.2 i)) ∈ T}
    have hK_closed : IsClosed K := by
      refine isClosed_iInter fun n ↦ isClosed_iff_clusterPt.mpr fun p hp ↦ ?_
      let U : Set ((ℕ → ℕ) × (ℕ → μ.out)) :=
        (⋂ i : Fin n, {q | q.1 i.1 = p.1 i.1}) ∩ (⋂ i : Fin n, {q | q.2 i.1 = p.2 i.1})
      have hU : IsOpen U :=
        (isOpen_iInter_of_finite fun i : Fin n ↦
          isOpen_preimage_eq (f := fun q : (ℕ → ℕ) × (ℕ → μ.out) ↦ q.1 i.1)
            ((continuous_apply i.1).comp continuous_fst) (p.1 i.1)).inter
        (isOpen_iInter_of_finite fun i : Fin n ↦
          isOpen_preimage_eq (f := fun q : (ℕ → ℕ) × (ℕ → μ.out) ↦ q.2 i.1)
            ((continuous_apply i.1).comp continuous_snd) (p.2 i.1))
      obtain ⟨q, hqU, hqT⟩ := (clusterPt_principal_iff.mp hp) U
        (hU.mem_nhds ⟨mem_iInter.mpr fun _ ↦ rfl, mem_iInter.mpr fun _ ↦ rfl⟩)
      have heq : List.ofFn (fun i : Fin n ↦ (p.1 i, p.2 i)) =
          List.ofFn (fun i : Fin n ↦ (q.1 i, q.2 i)) :=
        List.ext_getElem (by simp) fun i hi₁ _ ↦ by
          have hi : i < n := by simpa using hi₁
          simp only [List.getElem_ofFn, Prod.mk.injEq]
          exact ⟨(mem_iInter.mp hqU.1 ⟨i, hi⟩).symm, (mem_iInter.mp hqU.2 ⟨i, hi⟩).symm⟩
      change List.ofFn (fun i : Fin n ↦ (p.1 i, p.2 i)) ∈ T
      rw [heq]; exact hqT
    have hA_closed : IsClosed A := by
      have heq : A = Prod.fst '' K := by rw [← hproj]; ext x; simp [K]
      rw [heq]; exact isClosedMap_fst_of_compactSpace K hK_closed
    have hmem_clos : (fun _ : ℕ ↦ 1) ∈ closure A := by
      rw [mem_closure_iff]
      intro U hU hxU
      obtain ⟨n, hn⟩ := exists_wordCylinder_seqPrefix_subset hU hxU
      refine ⟨fun i ↦ if i < n then 1 else 0, hn ?_, ⟨n, by simp⟩⟩
      rw [mem_wordCylinder_iff_seqPrefix_eq, length_seqPrefix]
      exact List.ext_getElem (by simp) fun i hi₁ _ ↦ by
        have hi : i < n := by simpa using hi₁
        simp [getElem_seqPrefix, hi]
    rw [hA_closed.closure_eq] at hmem_clos
    rcases hmem_clos with ⟨n, hn⟩
    exact Nat.one_ne_zero hn

end SuslinSets

/-! ### 2. Leftmost-Branch Tree Uniformization -/

section SuslinUniformization

/-- **Leftmost-branch existence for Suslin trees**: for any well-ordered witness alphabet `α` and
tree `T` on `ℕ × α`, every `x ∈ suslinTreeProj T` admits a lexicographically least (leftmost)
witness branch `f : ℕ → α`. -/
theorem exists_leftmost_branch_of_mem_suslinTreeProj {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {T : Set (List (ℕ × α))} {x : ℕ → ℕ} (hx : x ∈ suslinTreeProj T) :
    ∃ f : ℕ → α, (∀ n : ℕ, List.ofFn (fun i : Fin n ↦ (x i, f i)) ∈ T) ∧
      ∀ g : ℕ → α, (∀ n : ℕ, List.ofFn (fun i : Fin n ↦ (x i, g i)) ∈ T) →
        ∀ k : ℕ, (∀ i < k, f i = g i) → f k ≤ g k := by
  let HasExt (s : List α) : Prop :=
    ∃ g : ℕ → α, seqPrefix g s.length = s ∧ ∀ n : ℕ, List.ofFn (fun i : Fin n ↦ (x i, g i)) ∈ T
  have h0 : HasExt [] := let ⟨g, hg⟩ := hx; ⟨g, rfl, hg⟩
  have hstep : ∀ s : List α, HasExt s → ∃ a : α, HasExt (s ++ [a]) := by
    rintro s ⟨g, hgs, hgT⟩
    refine ⟨g s.length, g, ?_, hgT⟩
    rw [List.length_append, List.length_singleton]
    apply List.ext_getElem (by simp)
    intro i hi₁ _
    have hi : i < s.length + 1 := by simpa using hi₁
    rw [getElem_seqPrefix]
    by_cases hlt : i < s.length
    · rw [List.getElem_append_left hlt]
      have hget := congrArg (fun l ↦ l[i]?) hgs
      rw [List.getElem?_eq_getElem (by rw [length_seqPrefix]; exact hlt),
        List.getElem?_eq_getElem hlt, getElem_seqPrefix] at hget
      exact Option.some.inj hget
    · have hieq : i = s.length := by omega
      subst hieq; simp
  let build : (n : ℕ) → {s : List α // s.length = n ∧ HasExt s} :=
    Nat.rec ⟨[], rfl, h0⟩ fun n prev ↦
      ⟨prev.1 ++ [wellFounded_lt.min {a : α | HasExt (prev.1 ++ [a])} (hstep prev.1 prev.2.2)],
        by simp [prev.2.1],
        wellFounded_lt.min_mem {a : α | HasExt (prev.1 ++ [a])} (hstep prev.1 prev.2.2)⟩
  let f : ℕ → α := fun n ↦
    wellFounded_lt.min {a : α | HasExt ((build n).1 ++ [a])}
      (hstep (build n).1 (build n).2.2)
  have hbuild_eq : ∀ n : ℕ, (build n).1 = seqPrefix f n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change (build n).1 ++ [f n] = seqPrefix f (n + 1)
      rw [ih]
      apply List.ext_getElem (by simp)
      intro i hi₁ _
      have hi : i < n + 1 := by simpa using hi₁
      rw [getElem_seqPrefix]
      by_cases hlt : i < n
      · rw [List.getElem_append_left (by simpa using hlt), getElem_seqPrefix]
      · have hieq : i = n := by omega
        subst hieq; simp
  refine ⟨f, fun n ↦ ?_, fun g hg k hagree ↦ ?_⟩
  · obtain ⟨g, hgs, hgT⟩ := (build n).2.2
    rw [hbuild_eq n, length_seqPrefix] at hgs
    have hlist : List.ofFn (fun i : Fin n ↦ (x i, f i)) =
        List.ofFn (fun i : Fin n ↦ (x i, g i)) :=
      List.ext_getElem (by simp) fun i hi₁ _ ↦ by
        have hi : i < n := by simpa using hi₁
        simp only [List.getElem_ofFn, Prod.mk.injEq, true_and]
        have hget := congrArg (fun l ↦ l[i]?) hgs
        rw [List.getElem?_eq_getElem (by rw [length_seqPrefix]; exact hi),
          List.getElem?_eq_getElem (by rw [length_seqPrefix]; exact hi),
          getElem_seqPrefix, getElem_seqPrefix] at hget
        exact (Option.some.inj hget).symm
    rw [hlist]; exact hgT n
  · have hmem : g k ∈ {a : α | HasExt ((build k).1 ++ [a])} := by
      refine ⟨g, ?_, hg⟩
      rw [hbuild_eq k, List.length_append, length_seqPrefix, List.length_singleton]
      apply List.ext_getElem (by simp)
      intro i hi₁ _
      have hi : i < k + 1 := by simpa using hi₁
      rw [getElem_seqPrefix]
      by_cases hlt : i < k
      · rw [List.getElem_append_left (by simpa using hlt), getElem_seqPrefix]
        exact (hagree i hlt).symm
      · have hieq : i = k := by omega
        subst hieq; simp
    exact not_lt.mp (wellFounded_lt.not_lt_min {a : α | HasExt ((build k).1 ++ [a])} hmem)

/-- **Leftmost-branch uniformization** for trees on `ℕ × α` with well-ordered `α`. -/
theorem suslinTree_uniformization {α : Type*} [LinearOrder α] [WellFoundedLT α] [Nonempty α]
    (T : Set (List (ℕ × α))) :
    ∃ u : (ℕ → ℕ) → (ℕ → α),
      ∀ x ∈ suslinTreeProj T,
        (∀ n : ℕ, List.ofFn (fun i : Fin n ↦ (x i, u x i)) ∈ T) ∧
        ∀ g : ℕ → α, (∀ n : ℕ, List.ofFn (fun i : Fin n ↦ (x i, g i)) ∈ T) →
          ∀ k : ℕ, (∀ i < k, u x i = g i) → u x k ≤ g k := by
  classical
  let a₀ : α := Classical.arbitrary α
  refine ⟨fun x ↦ if hx : x ∈ suslinTreeProj T then
      (exists_leftmost_branch_of_mem_suslinTreeProj hx).choose else fun _ ↦ a₀, fun x hx ↦ ?_⟩
  dsimp only
  split_ifs
  exact (exists_leftmost_branch_of_mem_suslinTreeProj hx).choose_spec

end SuslinUniformization

/-! ### 3. $\infty$-Borel Sets and Lusin–Sierpiński Unfolding -/

section InfinityBorel

/-- An **$\infty$-Borel code** on Baire space `ℕ → ℕ`, inductively generated from basic cylinders
`wordCylinder u`, complements, and ordinal-indexed unions `⋃ i : Set.Iio α, f i`. -/
inductive InfinityBorelCode : Type 1
  | basic (u : List ℕ) : InfinityBorelCode
  | compl (c : InfinityBorelCode) : InfinityBorelCode
  | iUnion (α : Ordinal.{0}) (f : Set.Iio α → InfinityBorelCode) : InfinityBorelCode

/-- Evaluation of an `InfinityBorelCode` as a subset of Baire space `ℕ → ℕ`. -/
def InfinityBorelCode.eval : InfinityBorelCode → Set (ℕ → ℕ)
  | .basic u => wordCylinder u
  | .compl c => (eval c)ᶜ
  | .iUnion _ f => ⋃ i, eval (f i)

@[simp] lemma InfinityBorelCode.eval_basic (u : List ℕ) :
    (InfinityBorelCode.basic u).eval = wordCylinder u := by rw [InfinityBorelCode.eval]

@[simp] lemma InfinityBorelCode.eval_compl (c : InfinityBorelCode) :
    (InfinityBorelCode.compl c).eval = c.evalᶜ := by rw [InfinityBorelCode.eval]

@[simp] lemma InfinityBorelCode.eval_iUnion (α : Ordinal.{0}) (f : Set.Iio α → InfinityBorelCode) :
    (InfinityBorelCode.iUnion α f).eval = ⋃ i, (f i).eval := by rw [InfinityBorelCode.eval]

/-- A set `A ⊆ (ℕ → ℕ)` is **$\infty$-Borel** if `A = c.eval` for some `InfinityBorelCode` `c`. -/
def IsInfinityBorel (A : Set (ℕ → ℕ)) : Prop :=
  ∃ c : InfinityBorelCode, c.eval = A

lemma isInfinityBorel_def (A : Set (ℕ → ℕ)) :
    IsInfinityBorel A = ∃ c : InfinityBorelCode, c.eval = A :=
  propext Iff.rfl

lemma isInfinityBorel_iff {A : Set (ℕ → ℕ)} :
    IsInfinityBorel A ↔ ∃ c : InfinityBorelCode, c.eval = A := Iff.rfl

lemma isInfinityBorel_basic (u : List ℕ) : IsInfinityBorel (wordCylinder u) :=
  ⟨.basic u, InfinityBorelCode.eval_basic u⟩

lemma isInfinityBorel_univ : IsInfinityBorel (Set.univ : Set (ℕ → ℕ)) :=
  ⟨.basic [], (InfinityBorelCode.eval_basic []).trans wordCylinder_nil⟩

lemma IsInfinityBorel.compl {A : Set (ℕ → ℕ)} (hA : IsInfinityBorel A) : IsInfinityBorel Aᶜ :=
  let ⟨c, hc⟩ := hA; ⟨.compl c, by simp [hc]⟩

lemma isInfinityBorel_empty : IsInfinityBorel (∅ : Set (ℕ → ℕ)) := by
  simpa using isInfinityBorel_univ.compl

lemma IsInfinityBorel.iUnion_ordinal {α : Ordinal.{0}} {A : Set.Iio α → Set (ℕ → ℕ)}
    (hA : ∀ i, IsInfinityBorel (A i)) : IsInfinityBorel (⋃ i, A i) := by
  choose f hf using hA
  exact ⟨.iUnion α f, by simp [hf]⟩

lemma IsInfinityBorel.iInter_ordinal {α : Ordinal.{0}} {A : Set.Iio α → Set (ℕ → ℕ)}
    (hA : ∀ i, IsInfinityBorel (A i)) : IsInfinityBorel (⋂ i, A i) := by
  have h := (IsInfinityBorel.iUnion_ordinal fun i ↦ (hA i).compl).compl
  simpa [compl_iUnion, compl_compl] using h

lemma IsInfinityBorel.iUnion_type {ι : Type u} {A : ι → Set (ℕ → ℕ)}
    (hA : ∀ i : ι, IsInfinityBorel (A i)) : IsInfinityBorel (⋃ i : ι, A i) := by
  let R : Type 0 := Set.range A
  have hR : ∀ s : R, IsInfinityBorel s.1 := fun ⟨_, i, hi⟩ ↦ hi ▸ hA i
  have hmk : #(ULift.{1, 0} R) = #(Set.Iio (#R).ord) := by
    rw [Cardinal.mk_uLift, Ordinal.cardinalMk_Iio, Cardinal.card_ord]
  obtain ⟨e⟩ := Cardinal.eq.mp hmk
  have hord := IsInfinityBorel.iUnion_ordinal (α := (#R).ord)
    (A := fun j ↦ (e.symm j).down.1) (fun j ↦ hR (e.symm j).down)
  have heq : (⋃ j : Set.Iio (#R).ord, (e.symm j).down.1) = ⋃ i : ι, A i := by
    ext x; simp only [mem_iUnion]
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨e ⟨⟨A i, i, rfl⟩⟩, by simpa using hi⟩⟩
    obtain ⟨i, hi⟩ := (e.symm j).down.2
    exact ⟨i, hi.symm ▸ hj⟩
  rwa [heq] at hord

lemma IsInfinityBorel.iUnion_nat {A : ℕ → Set (ℕ → ℕ)}
    (hA : ∀ n : ℕ, IsInfinityBorel (A n)) : IsInfinityBorel (⋃ n : ℕ, A n) :=
  IsInfinityBorel.iUnion_type hA

lemma IsInfinityBorel.union {A B : Set (ℕ → ℕ)}
    (hA : IsInfinityBorel A) (hB : IsInfinityBorel B) : IsInfinityBorel (A ∪ B) := by
  have heq : A ∪ B = ⋃ b : Bool, if b then A else B := by
    ext x; simp only [mem_union, mem_iUnion]
    refine ⟨fun h ↦ h.elim (fun hA ↦ ⟨true, by simpa using hA⟩)
        (fun hB ↦ ⟨false, by simpa using hB⟩),
      fun ⟨b, hb⟩ ↦ ?_⟩
    cases b
    · exact Or.inr (by simpa using hb)
    · exact Or.inl (by simpa using hb)
  rw [heq]; exact IsInfinityBorel.iUnion_type fun b ↦ by cases b <;> simpa

lemma IsInfinityBorel.inter {A B : Set (ℕ → ℕ)}
    (hA : IsInfinityBorel A) (hB : IsInfinityBorel B) : IsInfinityBorel (A ∩ B) := by
  simpa [compl_union, compl_compl] using (hA.compl.union hB.compl).compl

/-- Every Borel measurable subset of Baire space `ℕ → ℕ` is $\infty$-Borel. -/
theorem MeasurableSet.isInfinityBorel {A : Set (ℕ → ℕ)} (hA : MeasurableSet A) :
    IsInfinityBorel A := by
  have hbasis : IsTopologicalBasis (Set.range (wordCylinder : List ℕ → Set (ℕ → ℕ))) := by
    refine isTopologicalBasis_of_isOpen_of_nhds (fun U ⟨u, hu⟩ ↦ hu ▸ isOpen_wordCylinder u) ?_
    intro x U hxU hU
    obtain ⟨n, hn⟩ := exists_wordCylinder_seqPrefix_subset hU hxU
    exact ⟨wordCylinder (seqPrefix x n), ⟨seqPrefix x n, rfl⟩,
      self_mem_wordCylinder_seqPrefix x n, hn⟩
  have hgen : (inferInstance : MeasurableSpace (ℕ → ℕ)) =
      MeasurableSpace.generateFrom (Set.range (wordCylinder : List ℕ → Set (ℕ → ℕ))) := by
    rw [BorelSpace.measurable_eq (α := ℕ → ℕ)]
    exact hbasis.borel_eq_generateFrom
  have hA' : @MeasurableSet (ℕ → ℕ)
      (MeasurableSpace.generateFrom (Set.range (wordCylinder : List ℕ → Set (ℕ → ℕ)))) A :=
    hgen ▸ hA
  clear hA hgen hbasis
  induction hA' with
  | basic B hB =>
    rcases hB with ⟨u, rfl⟩
    exact isInfinityBorel_basic u
  | empty => exact isInfinityBorel_empty
  | compl B _ ih => exact ih.compl
  | iUnion f _ ih => exact IsInfinityBorel.iUnion_nat ih

private noncomputable def lusinSierpinskiStage {α : Type 0} (T : Set (List (ℕ × α))) :
    Ordinal.{0} → List α → Set (ℕ → ℕ) :=
  fun β ↦ Ordinal.limitRecOn β
    (fun s ↦ {x : ℕ → ℕ | List.ofFn (fun i : Fin s.length ↦ (x i, s[i])) ∈ T})
    (fun _ prev s ↦ prev s ∩ ⋃ a : α, prev (s ++ [a]))
    (fun _ _ prev s ↦ ⋂ γ : Set.Iio _, prev γ.1 γ.2 s)

private lemma lusinSierpinskiStage_zero {α : Type 0} (T : Set (List (ℕ × α))) (s : List α) :
    lusinSierpinskiStage T 0 s =
      {x : ℕ → ℕ | List.ofFn (fun i : Fin s.length ↦ (x i, s[i])) ∈ T} := by
  simp [lusinSierpinskiStage]

private lemma lusinSierpinskiStage_add_one {α : Type 0} (T : Set (List (ℕ × α)))
    (β : Ordinal.{0}) (s : List α) :
    lusinSierpinskiStage T (β + 1) s =
      lusinSierpinskiStage T β s ∩ ⋃ a : α, lusinSierpinskiStage T β (s ++ [a]) := by
  simp [lusinSierpinskiStage]

private lemma lusinSierpinskiStage_limit {α : Type 0} (T : Set (List (ℕ × α)))
    {β : Ordinal.{0}} (hβ : Order.IsSuccLimit β) (s : List α) :
    lusinSierpinskiStage T β s = ⋂ γ : Set.Iio β, lusinSierpinskiStage T γ.1 s := by
  simp [lusinSierpinskiStage, Ordinal.limitRecOn_limit _ _ _ _ hβ]

private lemma lusinSierpinskiStage_anti {α : Type 0} (T : Set (List (ℕ × α))) :
    ∀ {β₁ β₂ : Ordinal.{0}}, β₁ ≤ β₂ → ∀ s : List α,
      lusinSierpinskiStage T β₂ s ⊆ lusinSierpinskiStage T β₁ s := by
  intro β₁ β₂
  refine Ordinal.limitRecOn β₂
    (fun hle s ↦ by have h0 : β₁ = 0 := nonpos_iff_eq_zero.mp hle; subst h0; exact Subset.rfl)
    (fun β ih hle s ↦ ?_)
    (fun β hlim ih hle s ↦ ?_)
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · exact Subset.rfl
    · rw [lusinSierpinskiStage_add_one]
      have hle' : β₁ ≤ β := Order.le_of_lt_succ (by rwa [Order.succ_eq_add_one])
      exact inter_subset_left.trans (ih hle' s)
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · exact Subset.rfl
    · rw [lusinSierpinskiStage_limit T hlim]
      exact iInter_subset (fun γ : Set.Iio β ↦ lusinSierpinskiStage T γ.1 s) ⟨β₁, hlt⟩

private lemma isInfinityBorel_lusinSierpinskiStage {α : Type 0} (T : Set (List (ℕ × α)))
    (β : Ordinal.{0}) : ∀ s : List α, IsInfinityBorel (lusinSierpinskiStage T β s) := by
  refine Ordinal.limitRecOn β (fun s ↦ ?_) (fun β ih s ↦ ?_) (fun β hlim ih s ↦ ?_)
  · rw [lusinSierpinskiStage_zero]
    have hopen : IsOpen {x : ℕ → ℕ | List.ofFn (fun i : Fin s.length ↦ (x i, s[i])) ∈ T} := by
      rw [isOpen_iff_mem_nhds]
      intro x hx
      let U : Set (ℕ → ℕ) := ⋂ i : Fin s.length, {y : ℕ → ℕ | y i.1 = x i.1}
      have hU : IsOpen U :=
        isOpen_iInter_of_finite fun i : Fin s.length ↦
          isOpen_preimage_eq (f := fun y : ℕ → ℕ ↦ y i.1) (continuous_apply i.1) (x i.1)
      refine Filter.mem_of_superset (hU.mem_nhds (mem_iInter.mpr fun _ ↦ rfl)) fun y hy ↦ ?_
      have hlist : List.ofFn (fun i : Fin s.length ↦ (y i, s[i])) =
          List.ofFn (fun i : Fin s.length ↦ (x i, s[i])) :=
        List.ext_getElem (by simp) fun i hi₁ _ ↦ by
          have hi : i < s.length := by simpa using hi₁
          simp only [List.getElem_ofFn, Prod.mk.injEq, and_true]
          exact mem_iInter.mp hy ⟨i, hi⟩
      rwa [mem_ofPred_eq, hlist]
    exact MeasurableSet.isInfinityBorel hopen.measurableSet
  · rw [lusinSierpinskiStage_add_one]
    exact (ih s).inter (IsInfinityBorel.iUnion_type fun a ↦ ih (s ++ [a]))
  · rw [lusinSierpinskiStage_limit T hlim]
    exact IsInfinityBorel.iInter_ordinal fun γ ↦ ih γ.1 γ.2 s

private lemma ofFn_append_singleton {α : Type*} (f : ℕ → α) (n : ℕ) :
    (List.ofFn fun i : Fin n ↦ f i) ++ [f n] = List.ofFn fun i : Fin (n + 1) ↦ f i := by
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂
  have hi : i < n + 1 := by simpa using hi₂
  by_cases hlt : i < n
  · rw [List.getElem_append_left (by simpa using hlt), List.getElem_ofFn, List.getElem_ofFn]
  · have hieq : i = n := by omega
    subst hieq
    rw [List.getElem_append_right (by simp), List.getElem_ofFn]
    simp

/-- **Lusin–Sierpiński $\infty$-Borel Representation**: every `κ`-Suslin subset of Baire space
`ℕ → ℕ` is $\infty$-Borel. -/
theorem IsKappaSuslin.isInfinityBorel {κ : Cardinal.{0}} {A : Set (ℕ → ℕ)}
    (hA : IsKappaSuslin κ A) : IsInfinityBorel A := by
  rcases hA with ⟨T, _, rfl⟩
  let α : Type 0 := κ.out
  let γ : Ordinal.{0} := (Order.succ #(List α)).ord
  suffices hEq : suslinTreeProj T = lusinSierpinskiStage T γ [] by
    rw [hEq]; exact isInfinityBorel_lusinSierpinskiStage T γ []
  ext x
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun hxγ ↦ ?_⟩
  · have hmem : ∀ β : Ordinal.{0}, ∀ n : ℕ,
        x ∈ lusinSierpinskiStage T β (List.ofFn fun i : Fin n ↦ f i) := by
      intro β
      refine Ordinal.limitRecOn β (fun n ↦ ?_) (fun β ih n ↦ ?_) (fun β hlim ih n ↦ ?_)
      · rw [lusinSierpinskiStage_zero, mem_ofPred_eq]
        convert hf n using 1
        exact List.ext_getElem (by simp) fun i _ _ ↦ by simp
      · rw [lusinSierpinskiStage_add_one, mem_inter_iff, mem_iUnion]
        refine ⟨ih n, f n, ?_⟩
        rw [ofFn_append_singleton]; exact ih (n + 1)
      · rw [lusinSierpinskiStage_limit T hlim, mem_iInter]
        exact fun δ ↦ ih δ.1 δ.2 n
    simpa using hmem γ 0
  · have hstab : ∃ β < γ, ∀ s : List α,
        x ∈ lusinSierpinskiStage T β s → x ∈ lusinSierpinskiStage T (β + 1) s := by
      by_contra hno
      push Not at hno
      have hchoice (β : Set.Iio γ) : ∃ s : List α,
          x ∈ lusinSierpinskiStage T β.1 s ∧ x ∉ lusinSierpinskiStage T (β.1 + 1) s :=
        hno β.1 β.2
      choose φ hφ using hchoice
      have hinj : Function.Injective φ := by
        intro β₁ β₂ hEqφ
        by_contra hne
        rcases lt_or_gt_of_ne (fun h ↦ hne (Subtype.ext h)) with h12 | h21
        · have hle : β₁.1 + 1 ≤ β₂.1 := by
            rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt h12
          have hsub := lusinSierpinskiStage_anti T hle (φ β₂) (hφ β₂).1
          rw [← hEqφ] at hsub; exact (hφ β₁).2 hsub
        · have hle : β₂.1 + 1 ≤ β₁.1 := by
            rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt h21
          have hsub := lusinSierpinskiStage_anti T hle (φ β₁) (hφ β₁).1
          rw [hEqφ] at hsub; exact (hφ β₂).2 hsub
      have hcard_le : #(Set.Iio γ) ≤ Cardinal.lift.{1, 0} #(List α) := by
        simpa using Cardinal.mk_le_of_injective (f := ULift.up ∘ φ)
          (ULift.up_injective.comp hinj)
      have hcard_γ : #(Set.Iio γ) = Cardinal.lift.{1, 0} (Order.succ #(List α)) := by
        rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord]
      rw [hcard_γ, Cardinal.lift_le] at hcard_le
      exact not_lt.mpr hcard_le (Order.lt_succ #(List α))
    obtain ⟨β, hβγ, hβ_fix⟩ := hstab
    have h0 : x ∈ lusinSierpinskiStage T β [] := lusinSierpinskiStage_anti T hβγ.le [] hxγ
    have hnext : ∀ s : List α, x ∈ lusinSierpinskiStage T β s →
        ∃ a : α, x ∈ lusinSierpinskiStage T β (s ++ [a]) := fun s hs ↦ by
      have hsucc := hβ_fix s hs
      rw [lusinSierpinskiStage_add_one, mem_inter_iff, mem_iUnion] at hsucc
      exact hsucc.2
    let build : (n : ℕ) → {s : List α // s.length = n ∧ x ∈ lusinSierpinskiStage T β s} :=
      Nat.rec ⟨[], rfl, h0⟩ fun n prev ↦
        ⟨prev.1 ++ [(hnext prev.1 prev.2.2).choose], by simp [prev.2.1],
          (hnext prev.1 prev.2.2).choose_spec⟩
    let f : ℕ → α := fun n ↦ (hnext (build n).1 (build n).2.2).choose
    have hbuild_eq : ∀ n : ℕ, (build n).1 = List.ofFn (fun i : Fin n ↦ f i) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        change (build n).1 ++ [f n] = List.ofFn (fun i : Fin (n + 1) ↦ f i)
        rw [ih, ofFn_append_singleton]
    refine ⟨f, fun n ↦ ?_⟩
    have hmem0 := lusinSierpinskiStage_anti T (zero_le : (0 : Ordinal.{0}) ≤ β)
      (build n).1 (build n).2.2
    rw [lusinSierpinskiStage_zero, mem_ofPred_eq] at hmem0
    convert hmem0 using 1
    exact List.ext_getElem (by simp [(build n).2.1]) fun i hi₁ _ ↦ by
      have hi : i < n := by simpa using hi₁
      simp only [List.getElem_ofFn, Prod.mk.injEq, true_and]
      have hget := congrArg (fun l ↦ l[i]?) (hbuild_eq n)
      simp only [List.getElem?_eq_getElem (by rw [(build n).2.1]; exact hi),
        List.getElem?_ofFn, hi, ↓reduceDIte, Option.some.injEq] at hget
      exact hget.symm

/-- Every Suslin subset of Baire space `ℕ → ℕ` is $\infty$-Borel. -/
theorem IsSuslin.isInfinityBorel {A : Set (ℕ → ℕ)} (hA : IsSuslin A) : IsInfinityBorel A :=
  let ⟨_, hκ⟩ := hA; hκ.isInfinityBorel

/-- Universe-polymorphic $\infty$-Borel code whose ordinal unions range over `Ordinal.{u}`,
supporting relativized $\infty$-Borel coding inside arbitrary `ZFClass.{u}` models. -/
inductive OrdInfinityBorelCode : Type (u + 1)
  | basic (w : List ℕ) : OrdInfinityBorelCode
  | compl (c : OrdInfinityBorelCode) : OrdInfinityBorelCode
  | iUnion (α : Ordinal.{u}) (f : Set.Iio α → OrdInfinityBorelCode) : OrdInfinityBorelCode

/-- Evaluation of a universe-polymorphic `OrdInfinityBorelCode.{u}` into `Set (ℕ → ℕ)`. -/
def OrdInfinityBorelCode.eval : OrdInfinityBorelCode.{u} → Set (ℕ → ℕ)
  | .basic w => wordCylinder w
  | .compl c => (eval c)ᶜ
  | .iUnion _ f => ⋃ i, eval (f i)

@[simp, grind =] lemma OrdInfinityBorelCode.eval_basic (w : List ℕ) :
    (OrdInfinityBorelCode.basic.{u} w).eval = wordCylinder w := by rw [OrdInfinityBorelCode.eval]

@[simp, grind =] lemma OrdInfinityBorelCode.eval_compl (c : OrdInfinityBorelCode.{u}) :
    (OrdInfinityBorelCode.compl c).eval = c.evalᶜ := by rw [OrdInfinityBorelCode.eval]

@[simp, grind =] lemma OrdInfinityBorelCode.eval_iUnion (α : Ordinal.{u})
    (f : Set.Iio α → OrdInfinityBorelCode.{u}) :
    (OrdInfinityBorelCode.iUnion α f).eval = ⋃ i, (f i).eval := by rw [OrdInfinityBorelCode.eval]

/-- Canonical open-set `OrdInfinityBorelCode.{u}` shapes: cylinders, `.compl (.basic [])`, or
`ω₀`-unions of those basic open/empty pieces. -/
def OrdInfinityBorelCode.IsOpenCode : OrdInfinityBorelCode.{u} → Prop
  | .basic _ => True
  | .compl (.basic []) => True
  | .compl _ => False
  | .iUnion α f =>
      α = Ordinal.omega0 ∧
      ∀ i : Set.Iio α, match f i with
        | .basic _ => True
        | .compl (.basic []) => True
        | _ => False

@[simp] lemma OrdInfinityBorelCode.isOpenCode_basic (w : List ℕ) :
    (OrdInfinityBorelCode.basic.{u} w).IsOpenCode := by
  rw [OrdInfinityBorelCode.IsOpenCode]; trivial

@[simp, grind =] lemma OrdInfinityBorelCode.isOpenCode_compl_iff (c : OrdInfinityBorelCode.{u}) :
    (OrdInfinityBorelCode.compl c).IsOpenCode ↔ c = .basic [] := by
  cases c with
  | basic w => cases w <;> simp [OrdInfinityBorelCode.IsOpenCode]
  | compl _ | iUnion _ _ => simp [OrdInfinityBorelCode.IsOpenCode]

@[simp, grind =] lemma OrdInfinityBorelCode.isOpenCode_iUnion_iff (α : Ordinal.{u})
    (f : Set.Iio α → OrdInfinityBorelCode.{u}) :
    (OrdInfinityBorelCode.iUnion α f).IsOpenCode ↔
      α = Ordinal.omega0 ∧ ∀ i : Set.Iio α, (∃ w, f i = .basic w) ∨ f i = .compl (.basic []) := by
  rw [OrdInfinityBorelCode.IsOpenCode]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  cases f i with
  | basic _ | iUnion _ _ => simp
  | compl c => cases c with | basic w => cases w <;> simp | compl _ | iUnion _ _ => simp

/-- Every open subset of Baire space `ℕ → ℕ` admits an `OrdInfinityBorelCode.{u}` satisfying
`IsOpenCode`. -/
theorem IsOpen.exists_ordInfinityBorelCode_isOpenCode {A : Set (ℕ → ℕ)} (hA : IsOpen A) :
    ∃ c : OrdInfinityBorelCode.{u}, c.IsOpenCode ∧ c.eval = A := by
  classical
  let enumList : ℕ → List ℕ := (Denumerable.eqv (List ℕ)).symm
  let f : Set.Iio (Ordinal.omega0 : Ordinal.{u}) → OrdInfinityBorelCode.{u} := fun i ↦
    let w := enumList (Ordinal.lt_omega0.mp i.2).choose
    if wordCylinder w ⊆ A then .basic w else .compl (.basic [])
  refine ⟨.iUnion (Ordinal.omega0 : Ordinal.{u}) f,
    (OrdInfinityBorelCode.isOpenCode_iUnion_iff _ _).mpr ⟨rfl, fun i ↦ ?_⟩, ?_⟩
  · dsimp only [f]; split_ifs <;> [exact Or.inl ⟨_, rfl⟩; exact Or.inr rfl]
  · ext x; simp only [OrdInfinityBorelCode.eval_iUnion, mem_iUnion]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨i, hi⟩; dsimp only [f] at hi; split_ifs at hi with hsub
      · rw [OrdInfinityBorelCode.eval_basic] at hi; exact hsub hi
      · simp [wordCylinder_nil] at hi
    · obtain ⟨n, hn⟩ := exists_wordCylinder_seqPrefix_subset hA hx
      let m : ℕ := Denumerable.eqv (List ℕ) (seqPrefix x n)
      let i : Set.Iio (Ordinal.omega0 : Ordinal.{u}) := ⟨m, Ordinal.natCast_lt_omega0 m⟩
      have hm : (Ordinal.lt_omega0.mp i.2).choose = m :=
        Nat.cast_injective (Ordinal.lt_omega0.mp i.2).choose_spec.symm
      have hw : enumList (Ordinal.lt_omega0.mp i.2).choose = seqPrefix x n := by
        simp [hm, enumList, m]
      refine ⟨i, ?_⟩; dsimp only [f]
      simp only [hw, hn, ↓reduceIte, OrdInfinityBorelCode.eval_basic]
      exact self_mem_wordCylinder_seqPrefix x n

end InfinityBorel

/-! ### 4. Ordinal Determinacy and Woodin's $\mathrm{AD}^+$ -/

section OrdinalDeterminacyADPlus

/-- **Ordinal Determinacy**: for every ordinal `α : Ordinal.{0}`, every continuous map
`π : (ℕ → Set.Iio α) → (ℕ → ℕ)` (with the discrete topology on `Set.Iio α`), and every
`A : Set (ℕ → ℕ)`, the pullback `π ⁻¹' A` is determined. -/
def OrdinalDeterminacy : Prop :=
  ∀ (α : Ordinal.{0}) (π : (ℕ → Set.Iio α) → (ℕ → ℕ)),
    @Continuous (ℕ → Set.Iio α) (ℕ → ℕ)
      (@Pi.topologicalSpace ℕ (fun _ ↦ Set.Iio α) (fun _ ↦ ⊥)) inferInstance π →
    ∀ A : Set (ℕ → ℕ), IsDetermined (π ⁻¹' A)

lemma ordinalDeterminacy_def : OrdinalDeterminacy =
    (∀ (α : Ordinal.{0}) (π : (ℕ → Set.Iio α) → (ℕ → ℕ)),
      @Continuous (ℕ → Set.Iio α) (ℕ → ℕ)
        (@Pi.topologicalSpace ℕ (fun _ ↦ Set.Iio α) (fun _ ↦ ⊥)) inferInstance π →
      ∀ A : Set (ℕ → ℕ), IsDetermined (π ⁻¹' A)) := propext Iff.rfl

/-- Open subsets of `ℕ → ℕ` satisfy ordinal determinacy unconditionally under standard Lean
axioms, for ordinals `α : Ordinal.{u}` in any universe. -/
theorem IsOpen.ordinalDeterminacy {A : Set (ℕ → ℕ)} (hA : IsOpen A)
    (α : Ordinal.{u}) (π : (ℕ → Set.Iio α) → (ℕ → ℕ))
    (hπ : @Continuous (ℕ → Set.Iio α) (ℕ → ℕ)
      (@Pi.topologicalSpace ℕ (fun _ ↦ Set.Iio α) (fun _ ↦ ⊥)) inferInstance π) :
    IsDetermined (π ⁻¹' A) := by
  let _ : TopologicalSpace (Set.Iio α) := ⊥; exact (hA.preimage hπ).isDetermined

/-- **Woodin's Axiom $\mathrm{AD}^+$** on Baire space: dependent choices on `ℕ → ℕ`, every subset
of `ℕ → ℕ` is $\infty$-Borel, and ordinal determinacy holds. -/
def AxiomADPlus : Prop :=
  (∀ (X : Set (ℕ → ℕ)), X.Nonempty → ∀ (R : (ℕ → ℕ) → (ℕ → ℕ) → Prop),
    (∀ x ∈ X, ∃ y ∈ X, R x y) →
    ∃ f : ℕ → (ℕ → ℕ), (∀ n : ℕ, f n ∈ X) ∧ ∀ n : ℕ, R (f n) (f (n + 1))) ∧
  (∀ A : Set (ℕ → ℕ), IsInfinityBorel A) ∧ OrdinalDeterminacy

lemma axiomADPlus_def : AxiomADPlus =
    ((∀ (X : Set (ℕ → ℕ)), X.Nonempty → ∀ (R : (ℕ → ℕ) → (ℕ → ℕ) → Prop),
        (∀ x ∈ X, ∃ y ∈ X, R x y) →
        ∃ f : ℕ → (ℕ → ℕ), (∀ n : ℕ, f n ∈ X) ∧ ∀ n : ℕ, R (f n) (f (n + 1))) ∧
     (∀ A : Set (ℕ → ℕ), IsInfinityBorel A) ∧ OrdinalDeterminacy) := propext Iff.rfl

/-- Under `AxiomADPlus`, every subset of Baire space `ℕ → ℕ` is $\infty$-Borel. -/
theorem AxiomADPlus.isInfinityBorel (hadp : AxiomADPlus) (A : Set (ℕ → ℕ)) :
    IsInfinityBorel A := hadp.2.1 A

private lemma isDetermined_of_equiv {α : Type u} {β : Type v} (e : α ≃ β)
    {A : Set (ℕ → β)} (hdet : IsDetermined ((fun x : ℕ → α ↦ fun n ↦ e (x n)) ⁻¹' A)) :
    IsDetermined A := by
  rcases isDetermined_iff.mp hdet with ⟨σ, hσ⟩ | ⟨τ, hτ⟩
  · let σ' : PlayerOneStrategy β := fun h ↦ e (σ ⟨h.1.map e.symm, by simpa using h.2⟩)
    refine isDetermined_iff.mpr (Or.inl ⟨σ', isWinningOne_iff_forall_playAgainstOne.mpr fun b ↦ ?_⟩)
    have hplay : ∀ n : ℕ, playAgainstOne σ' b n =
        e (playAgainstOne σ (fun k ↦ e.symm (b k)) n) := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have hk : k + k = 2 * k := by omega
          rw [hk, playAgainstOne_two_mul, playAgainstOne_two_mul]
          have hmap : (seqPrefix (playAgainstOne σ' b) (2 * k)).map e.symm =
              seqPrefix (playAgainstOne σ (fun k ↦ e.symm (b k))) (2 * k) :=
            List.ext_getElem (by simp) fun i hi₁ _ ↦ by
              have hi : i < 2 * k := by simpa using hi₁
              simp only [List.getElem_map, getElem_seqPrefix, ih i (by omega),
                Equiv.symm_apply_apply]
          change e (σ ⟨(seqPrefix (playAgainstOne σ' b) (2 * k)).map e.symm, _⟩) =
            e (σ ⟨seqPrefix (playAgainstOne σ (fun k ↦ e.symm (b k))) (2 * k), _⟩)
          congr 1; exact congrArg σ (Subtype.ext hmap)
        · rw [playAgainstOne_two_mul_add_one, playAgainstOne_two_mul_add_one]; simp
    have hwin := isWinningOne_iff_forall_playAgainstOne.mp hσ (fun k ↦ e.symm (b k))
    rwa [show playAgainstOne σ' b = fun n ↦ e (playAgainstOne σ (fun k ↦ e.symm (b k)) n) from
      funext hplay]
  · let τ' : PlayerTwoStrategy β := fun h ↦ e (τ ⟨h.1.map e.symm, by simpa using h.2⟩)
    refine isDetermined_iff.mpr (Or.inr ⟨τ', isWinningTwo_iff_forall_playAgainstTwo.mpr fun a ↦ ?_⟩)
    have hplay : ∀ n : ℕ, playAgainstTwo τ' a n =
        e (playAgainstTwo τ (fun k ↦ e.symm (a k)) n) := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have hk : k + k = 2 * k := by omega
          rw [hk, playAgainstTwo_two_mul, playAgainstTwo_two_mul]; simp
        · rw [playAgainstTwo_two_mul_add_one, playAgainstTwo_two_mul_add_one]
          have hmap : (seqPrefix (playAgainstTwo τ' a) (2 * k + 1)).map e.symm =
              seqPrefix (playAgainstTwo τ (fun k ↦ e.symm (a k))) (2 * k + 1) :=
            List.ext_getElem (by simp) fun i hi₁ _ ↦ by
              have hi : i < 2 * k + 1 := by simpa using hi₁
              simp only [List.getElem_map, getElem_seqPrefix, ih i (by omega),
                Equiv.symm_apply_apply]
          change e (τ ⟨(seqPrefix (playAgainstTwo τ' a) (2 * k + 1)).map e.symm, _⟩) =
            e (τ ⟨seqPrefix (playAgainstTwo τ (fun k ↦ e.symm (a k))) (2 * k + 1), _⟩)
          congr 1; exact congrArg τ (Subtype.ext hmap)
    have hwin := isWinningTwo_iff_forall_playAgainstTwo.mp hτ (fun k ↦ e.symm (a k))
    rwa [show playAgainstTwo τ' a = fun n ↦ e (playAgainstTwo τ (fun k ↦ e.symm (a k)) n) from
      funext hplay]

/-- Woodin's $\mathrm{AD}^+$ implies full real determinacy ($\mathrm{AD}$). -/
theorem AxiomADPlus.toRealDeterminacy (hadp : AxiomADPlus) (A : Set (ℕ → ℕ)) :
    IsDetermined A := by
  let e : Set.Iio Ordinal.omega0 ≃ ℕ :=
    { toFun := fun i ↦ (Ordinal.lt_omega0.mp i.2).choose
      invFun := fun n ↦ ⟨(n : Ordinal.{0}), Ordinal.lt_omega0.mpr ⟨n, rfl⟩⟩
      left_inv := fun i ↦ Subtype.ext (Ordinal.lt_omega0.mp i.2).choose_spec.symm
      right_inv := fun n ↦ Nat.cast_injective
        (Ordinal.lt_omega0.mp (Ordinal.lt_omega0.mpr ⟨n, rfl⟩)).choose_spec.symm }
  let π : (ℕ → Set.Iio Ordinal.omega0) → (ℕ → ℕ) := fun x n ↦ e (x n)
  let _ : TopologicalSpace (Set.Iio Ordinal.omega0) := ⊥
  have : DiscreteTopology (Set.Iio Ordinal.omega0) := ⟨rfl⟩
  have hπ_cont : Continuous π :=
    continuous_pi fun n ↦ Continuous.comp continuous_of_discreteTopology (continuous_apply n)
  exact isDetermined_of_equiv e (hadp.2.2 Ordinal.omega0 π hπ_cont A)

/-- Under standard Lean axioms, `AxiomADPlus` fails in `V` (since `AC` yields an undetermined
subset of Baire space). -/
theorem not_axiomADPlus : ¬ AxiomADPlus := fun hadp ↦
  let ⟨A, hA⟩ := exists_not_isDetermined_nat
  hA (hadp.toRealDeterminacy A)

end OrdinalDeterminacyADPlus

end Descriptive

/-! ### 5. ZF-Encodings and Relativized Woodin $\mathrm{AD}^+$ on `ZFClass` -/

namespace ZFSet

open Ordinal Descriptive

/-- Canonical embedding `α.ToType → Set.Iio α` via `Ordinal.typein`. -/
noncomputable def ordToIio (α : Ordinal.{u}) (a : α.ToType) : Set.Iio α :=
  ⟨Ordinal.typein (α := α.ToType) (· < ·) a, Ordinal.typein_lt_self a⟩

lemma ordToIio_def (α : Ordinal.{u}) (a : α.ToType) :
    ordToIio α a = ⟨Ordinal.typein (α := α.ToType) (· < ·) a, Ordinal.typein_lt_self a⟩ := by
  rw [ordToIio]

/-- Canonical `ZFSet.{u}` encoding of a finite list of natural numbers `List ℕ`. -/
noncomputable def listNatToZFSet (w : List ℕ) : ZFSet.{u} :=
  pair (w.length : Ordinal.{u}).toZFSet (baireRealToZFSet.{u} fun n ↦ w.getD n 0)

lemma listNatToZFSet_def (w : List ℕ) : listNatToZFSet.{u} w =
    pair (w.length : Ordinal.{u}).toZFSet (baireRealToZFSet.{u} fun n ↦ w.getD n 0) := by
  rw [listNatToZFSet]

/-- Canonical `ZFSet.{u}` encoding of a universe-polymorphic `OrdInfinityBorelCode.{u}`. -/
noncomputable def ordInfinityBorelCodeToZFSet : Descriptive.OrdInfinityBorelCode.{u} → ZFSet.{u}
  | .basic w => pair (0 : Ordinal.{u}).toZFSet (listNatToZFSet.{u} w)
  | .compl c => pair (1 : Ordinal.{u}).toZFSet (ordInfinityBorelCodeToZFSet c)
  | .iUnion α f =>
      pair (2 : Ordinal.{u}).toZFSet
        (pair α.toZFSet
          (iUnion fun a : α.ToType ↦
            {pair (ordToIio α a).1.toZFSet (ordInfinityBorelCodeToZFSet (f (ordToIio α a)))}))

lemma ordInfinityBorelCodeToZFSet_basic (w : List ℕ) :
    ordInfinityBorelCodeToZFSet.{u} (.basic w) =
      pair (0 : Ordinal.{u}).toZFSet (listNatToZFSet.{u} w) := by rw [ordInfinityBorelCodeToZFSet]

lemma ordInfinityBorelCodeToZFSet_compl (c : Descriptive.OrdInfinityBorelCode.{u}) :
    ordInfinityBorelCodeToZFSet.{u} (.compl c) =
      pair (1 : Ordinal.{u}).toZFSet (ordInfinityBorelCodeToZFSet.{u} c) := by
  rw [ordInfinityBorelCodeToZFSet]

lemma ordInfinityBorelCodeToZFSet_iUnion (α : Ordinal.{u})
    (f : Set.Iio α → Descriptive.OrdInfinityBorelCode.{u}) :
    ordInfinityBorelCodeToZFSet.{u} (.iUnion α f) = pair (2 : Ordinal.{u}).toZFSet (pair α.toZFSet
      (iUnion fun a : α.ToType ↦
        {pair (ordToIio α a).1.toZFSet (ordInfinityBorelCodeToZFSet (f (ordToIio α a)))})) := by
  rw [ordInfinityBorelCodeToZFSet]

/-- Canonical `ZFSet.{u}` encoding of a countable `ZFSet`-valued sequence `ℕ → ZFSet.{u}`. -/
noncomputable def natIndexedSeqToZFSet (g : ℕ → ZFSet.{u}) : ZFSet.{u} :=
  iUnion fun n : ℕ ↦ {pair (n : Ordinal.{u}).toZFSet (g n)}

lemma natIndexedSeqToZFSet_def (g : ℕ → ZFSet.{u}) : natIndexedSeqToZFSet.{u} g =
    iUnion fun n : ℕ ↦ {pair (n : Ordinal.{u}).toZFSet (g n)} := by rw [natIndexedSeqToZFSet]

@[simp, grind =] lemma mem_natIndexedSeqToZFSet_iff {g : ℕ → ZFSet.{u}} {z : ZFSet.{u}} :
    z ∈ natIndexedSeqToZFSet.{u} g ↔ ∃ n : ℕ, z = pair (n : Ordinal.{u}).toZFSet (g n) := by
  simp [natIndexedSeqToZFSet_def]

/-- Canonical `ZFSet.{u}` encoding of a finite list of ordinals `< α`. -/
noncomputable def listOrdToZFSet (α : Ordinal.{u}) (l : List (Set.Iio α)) : ZFSet.{u} :=
  pair (l.length : Ordinal.{u}).toZFSet
    (iUnion fun i : Fin l.length ↦ {pair (i.1 : Ordinal.{u}).toZFSet (l[i].1.toZFSet)})

lemma listOrdToZFSet_def (α : Ordinal.{u}) (l : List (Set.Iio α)) :
    listOrdToZFSet.{u} α l = pair (l.length : Ordinal.{u}).toZFSet
      (iUnion fun i : Fin l.length ↦ {pair (i.1 : Ordinal.{u}).toZFSet (l[i].1.toZFSet)}) := by
  rw [listOrdToZFSet]

/-- Canonical `ZFSet.{u}` encoding of a map `(ℕ → Set.Iio α) → (ℕ → ℕ)` for `α : Ordinal.{u}`. -/
noncomputable def ordinalContinuousMapToZFSet (α : Ordinal.{u})
    (π : (ℕ → Set.Iio α) → (ℕ → ℕ)) : ZFSet.{u} :=
  pair α.toZFSet (iUnion fun x : ℕ → α.ToType ↦
    {pair (natIndexedSeqToZFSet.{u} fun n ↦ (ordToIio α (x n)).1.toZFSet)
      (baireRealToZFSet.{u} (π (fun n ↦ ordToIio α (x n))))})

lemma ordinalContinuousMapToZFSet_def (α : Ordinal.{u}) (π : (ℕ → Set.Iio α) → (ℕ → ℕ)) :
    ordinalContinuousMapToZFSet.{u} α π = pair α.toZFSet (iUnion fun x : ℕ → α.ToType ↦
      {pair (natIndexedSeqToZFSet.{u} fun n ↦ (ordToIio α (x n)).1.toZFSet)
        (baireRealToZFSet.{u} (π (fun n ↦ ordToIio α (x n))))}) := by
  rw [ordinalContinuousMapToZFSet]

/-- Canonical `ZFSet.{u}` encoding of a Player I strategy on `Set.Iio α`. -/
noncomputable def ordinalStrategyOneToZFSet (α : Ordinal.{u})
    (σ : Descriptive.PlayerOneStrategy (Set.Iio α)) : ZFSet.{u} :=
  pair α.toZFSet (iUnion fun s : {l : List α.ToType // Even l.length} ↦
    {pair (listOrdToZFSet α (s.1.map (ordToIio α)))
      (σ ⟨s.1.map (ordToIio α), by simpa using s.2⟩).1.toZFSet})

lemma ordinalStrategyOneToZFSet_def (α : Ordinal.{u})
    (σ : Descriptive.PlayerOneStrategy (Set.Iio α)) :
    ordinalStrategyOneToZFSet.{u} α σ = pair α.toZFSet
      (iUnion fun s : {l : List α.ToType // Even l.length} ↦
        {pair (listOrdToZFSet α (s.1.map (ordToIio α)))
          (σ ⟨s.1.map (ordToIio α), by simpa using s.2⟩).1.toZFSet}) := by
  rw [ordinalStrategyOneToZFSet]

/-- Canonical `ZFSet.{u}` encoding of a Player II strategy on `Set.Iio α`. -/
noncomputable def ordinalStrategyTwoToZFSet (α : Ordinal.{u})
    (τ : Descriptive.PlayerTwoStrategy (Set.Iio α)) : ZFSet.{u} :=
  pair α.toZFSet (iUnion fun s : {l : List α.ToType // Odd l.length} ↦
    {pair (listOrdToZFSet α (s.1.map (ordToIio α)))
      (τ ⟨s.1.map (ordToIio α), by simpa using s.2⟩).1.toZFSet})

lemma ordinalStrategyTwoToZFSet_def (α : Ordinal.{u})
    (τ : Descriptive.PlayerTwoStrategy (Set.Iio α)) :
    ordinalStrategyTwoToZFSet.{u} α τ = pair α.toZFSet
      (iUnion fun s : {l : List α.ToType // Odd l.length} ↦
        {pair (listOrdToZFSet α (s.1.map (ordToIio α)))
          (τ ⟨s.1.map (ordToIio α), by simpa using s.2⟩).1.toZFSet}) := by
  rw [ordinalStrategyTwoToZFSet]

private lemma mem_zfPair_cases {a b z : ZFSet.{u}} (hz : z ∈ pair a b) :
    z = {a} ∨ z = {a, b} := by
  change z ∈ ({{a}, {a, b}} : ZFSet.{u}) at hz
  simpa [ZFSet.mem_insert_iff, ZFSet.mem_singleton] using hz

private lemma zfPair_ne_of_three_mem {a b s e₀ e₁ e₂ : ZFSet.{u}}
    (h₀ : e₀ ∈ s) (h₁ : e₁ ∈ s) (h₂ : e₂ ∈ s)
    (h01 : e₀ ≠ e₁) (h02 : e₀ ≠ e₂) (h12 : e₁ ≠ e₂) :
    pair a b ≠ s := by
  intro heq; rw [← heq] at h₀ h₁ h₂
  rcases mem_zfPair_cases h₀ with h0 | h0 <;>
    rcases mem_zfPair_cases h₁ with h1 | h1 <;>
    rcases mem_zfPair_cases h₂ with h2 | h2 <;>
    first | exact h01 (h0.trans h1.symm) | exact h02 (h0.trans h2.symm)
          | exact h12 (h1.trans h2.symm)

private lemma zfPair_ne_natIndexedSeqToZFSet (a b : ZFSet.{u}) (g : ℕ → ZFSet.{u}) :
    pair a b ≠ natIndexedSeqToZFSet.{u} g := by
  refine zfPair_ne_of_three_mem (mem_natIndexedSeqToZFSet_iff.mpr ⟨0, rfl⟩)
    (mem_natIndexedSeqToZFSet_iff.mpr ⟨1, rfl⟩) (mem_natIndexedSeqToZFSet_iff.mpr ⟨2, rfl⟩)
    ?_ ?_ ?_ <;> exact fun h ↦
      by have := Nat.cast_injective (Ordinal.toZFSet_injective (pair_inj.mp h).1); omega

private lemma zfPair_ne_baireSetToZFSet (a b : ZFSet.{u}) (A : Set (ℕ → ℕ)) :
    pair a b ≠ baireSetToZFSet.{u} A := by
  rcases Set.eq_empty_or_nonempty A with rfl | ⟨x, hx⟩
  · intro heq
    have hmem : ({a} : ZFSet.{u}) ∈ pair a b := by
      change ({a} : ZFSet.{u}) ∈ ({{a}, {a, b}} : ZFSet.{u}); simp
    rw [heq, mem_baireSetToZFSet] at hmem; exact hmem.choose_spec.1
  · intro heq
    have hmem : baireRealToZFSet.{u} x ∈ pair a b := heq ▸ mem_baireSetToZFSet_iff.mpr hx
    have hne : ∀ (j k : ℕ), j ≠ k →
        pair (j : Ordinal.{u}).toZFSet (x j : Ordinal.{u}).toZFSet ≠
          pair (k : Ordinal.{u}).toZFSet (x k : Ordinal.{u}).toZFSet := fun j k hjk h ↦
      hjk (Nat.cast_injective (Ordinal.toZFSet_injective (pair_inj.mp h).1))
    rcases mem_zfPair_cases hmem with h1 | h2
    · have hp0 : pair ((0 : ℕ) : Ordinal.{u}).toZFSet (x 0 : Ordinal.{u}).toZFSet ∈
          ({a} : ZFSet.{u}) := h1 ▸ mem_baireRealToZFSet_iff.mpr ⟨0, rfl⟩
      have hp1 : pair ((1 : ℕ) : Ordinal.{u}).toZFSet (x 1 : Ordinal.{u}).toZFSet ∈
          ({a} : ZFSet.{u}) := h1 ▸ mem_baireRealToZFSet_iff.mpr ⟨1, rfl⟩
      rw [ZFSet.mem_singleton] at hp0 hp1; exact hne 0 1 (by omega) (hp0.trans hp1.symm)
    · have hmemk : ∀ k : ℕ, pair (k : Ordinal.{u}).toZFSet (x k : Ordinal.{u}).toZFSet = a ∨
          pair (k : Ordinal.{u}).toZFSet (x k : Ordinal.{u}).toZFSet = b := fun k ↦ by
        exact mem_pair.mp (h2 ▸ mem_baireRealToZFSet_iff.mpr ⟨k, rfl⟩)
      rcases hmemk 0 with ha0 | hb0 <;> rcases hmemk 1 with ha1 | hb1 <;>
        rcases hmemk 2 with ha2 | hb2 <;>
        first | exact hne 0 1 (by omega) (ha0.trans ha1.symm)
              | exact hne 0 2 (by omega) (ha0.trans ha2.symm)
              | exact hne 1 2 (by omega) (ha1.trans ha2.symm)
              | exact hne 0 1 (by omega) (hb0.trans hb1.symm)
              | exact hne 0 2 (by omega) (hb0.trans hb2.symm)
              | exact hne 1 2 (by omega) (hb1.trans hb2.symm)

private lemma natIndexedSeqToZFSet_ne_baireSetToZFSet (g : ℕ → ZFSet.{u}) (A : Set (ℕ → ℕ)) :
    natIndexedSeqToZFSet.{u} g ≠ baireSetToZFSet.{u} A := by
  rcases Set.eq_empty_or_nonempty A with rfl | ⟨x, hx⟩
  · intro heq
    have h0 : pair (0 : Ordinal.{u}).toZFSet (g 0) ∈ natIndexedSeqToZFSet.{u} g :=
      mem_natIndexedSeqToZFSet_iff.mpr ⟨0, rfl⟩
    rw [heq, mem_baireSetToZFSet] at h0; exact h0.choose_spec.1
  · intro heq
    obtain ⟨n, hn⟩ := mem_natIndexedSeqToZFSet_iff.mp (heq ▸ mem_baireSetToZFSet_iff.mpr hx)
    exact zfPair_ne_natIndexedSeqToZFSet (n : Ordinal.{u}).toZFSet (g n) _ hn.symm

end ZFSet

namespace Descriptive

/-- A `OrdInfinityBorelCode.{u}` is **hereditarily coded in `M : ZFClass.{u}`** when the
code itself, every union ordinal `α.toZFSet`, and all child subcodes reside in `M`. -/
def OrdInfinityBorelCode.CodedIn (M : ZFClass.{u}) : OrdInfinityBorelCode.{u} → Prop
  | .basic w => ZFSet.ordInfinityBorelCodeToZFSet.{u} (.basic w) ∈ M
  | .compl c => ZFSet.ordInfinityBorelCodeToZFSet.{u} (.compl c) ∈ M ∧ c.CodedIn M
  | .iUnion α f =>
      ZFSet.ordInfinityBorelCodeToZFSet.{u} (.iUnion α f) ∈ M ∧
      α.toZFSet ∈ M ∧ ∀ i : Set.Iio α, (f i).CodedIn M

@[simp, grind =] lemma OrdInfinityBorelCode.codedIn_basic (M : ZFClass.{u}) (w : List ℕ) :
    (OrdInfinityBorelCode.basic.{u} w).CodedIn M ↔
      ZFSet.ordInfinityBorelCodeToZFSet.{u} (.basic w) ∈ M := by rw [OrdInfinityBorelCode.CodedIn]

@[simp, grind =] lemma OrdInfinityBorelCode.codedIn_compl (M : ZFClass.{u})
    (c : OrdInfinityBorelCode.{u}) : (OrdInfinityBorelCode.compl c).CodedIn M ↔
      ZFSet.ordInfinityBorelCodeToZFSet.{u} (.compl c) ∈ M ∧ c.CodedIn M := by
  rw [OrdInfinityBorelCode.CodedIn]

@[simp, grind =] lemma OrdInfinityBorelCode.codedIn_iUnion (M : ZFClass.{u}) (α : Ordinal.{u})
    (f : Set.Iio α → OrdInfinityBorelCode.{u}) : (OrdInfinityBorelCode.iUnion α f).CodedIn M ↔
      ZFSet.ordInfinityBorelCodeToZFSet.{u} (.iUnion α f) ∈ M ∧
      α.toZFSet ∈ M ∧ ∀ i : Set.Iio α, (f i).CodedIn M := by rw [OrdInfinityBorelCode.CodedIn]

lemma OrdInfinityBorelCode.CodedIn.toZFSet_mem {M : ZFClass.{u}} {c : OrdInfinityBorelCode.{u}}
    (hc : c.CodedIn M) : ZFSet.ordInfinityBorelCodeToZFSet.{u} c ∈ M := by
  cases c <;> simp only [codedIn_basic, codedIn_compl, codedIn_iUnion] at hc ⊢ <;> tauto

end Descriptive

namespace ZFClass

open scoped Cardinal Topology
open Cardinal Descriptive MeasureTheory Ordinal PiNat Set TopologicalSpace Topology ZFSet

/-- **Relativized $\infty$-Borel coding in `M : ZFClass.{u}`**: every Baire subset `A` coded in
`M` admits a hereditarily `M`-coded `OrdInfinityBorelCode.{u}` evaluating to `A`. -/
def SatisfiesInfinityBorel (M : ZFClass.{u}) : Prop :=
  ∀ A : Set (ℕ → ℕ), baireSetToZFSet.{u} A ∈ M →
    ∃ c : OrdInfinityBorelCode.{u}, c.CodedIn M ∧ c.eval = A

@[simp, grind =] lemma satisfiesInfinityBorel_iff {M : ZFClass.{u}} :
    SatisfiesInfinityBorel M ↔ ∀ A : Set (ℕ → ℕ), baireSetToZFSet.{u} A ∈ M →
      ∃ c : OrdInfinityBorelCode.{u}, c.CodedIn M ∧ c.eval = A := by rw [SatisfiesInfinityBorel]

/-- **Relativized ordinal determinacy in `M : ZFClass.{u}`**: for every Baire set `A` coded in
`M`, every ordinal `α.toZFSet ∈ M`, and every continuous reduction `π : (ℕ → Set.Iio α) → (ℕ → ℕ)`
coded in `M`, `π ⁻¹' A` admits a winning strategy coded in `M`. -/
def SatisfiesOrdinalDeterminacy (M : ZFClass.{u}) : Prop :=
  ∀ A : Set (ℕ → ℕ), baireSetToZFSet.{u} A ∈ M →
    ∀ α : Ordinal.{u}, α.toZFSet ∈ M → ∀ π : (ℕ → Set.Iio α) → (ℕ → ℕ),
      @Continuous (ℕ → Set.Iio α) (ℕ → ℕ)
        (@Pi.topologicalSpace ℕ (fun _ ↦ Set.Iio α) (fun _ ↦ ⊥)) inferInstance π →
      ordinalContinuousMapToZFSet α π ∈ M →
      (∃ σ : PlayerOneStrategy (Set.Iio α),
        ordinalStrategyOneToZFSet α σ ∈ M ∧ IsWinningOne (π ⁻¹' A) σ) ∨
      (∃ τ : PlayerTwoStrategy (Set.Iio α),
        ordinalStrategyTwoToZFSet α τ ∈ M ∧ IsWinningTwo (π ⁻¹' A) τ)

@[simp, grind =] lemma satisfiesOrdinalDeterminacy_iff {M : ZFClass.{u}} :
    SatisfiesOrdinalDeterminacy M ↔
      ∀ A : Set (ℕ → ℕ), baireSetToZFSet.{u} A ∈ M →
        ∀ α : Ordinal.{u}, α.toZFSet ∈ M → ∀ π : (ℕ → Set.Iio α) → (ℕ → ℕ),
          @Continuous (ℕ → Set.Iio α) (ℕ → ℕ)
            (@Pi.topologicalSpace ℕ (fun _ ↦ Set.Iio α) (fun _ ↦ ⊥)) inferInstance π →
          ordinalContinuousMapToZFSet α π ∈ M →
          (∃ σ : PlayerOneStrategy (Set.Iio α),
            ordinalStrategyOneToZFSet α σ ∈ M ∧ IsWinningOne (π ⁻¹' A) σ) ∨
          (∃ τ : PlayerTwoStrategy (Set.Iio α),
            ordinalStrategyTwoToZFSet α τ ∈ M ∧ IsWinningTwo (π ⁻¹' A) τ) := by
  rw [SatisfiesOrdinalDeterminacy]

/-- Relativized **Woodin $\mathrm{AD}^+$** for a `ZFClass.{u}`: `M` satisfies dependent choices,
real determinacy, relativized $\infty$-Borel coding, and relativized ordinal determinacy. -/
def SatisfiesADPlus (M : ZFClass.{u}) : Prop :=
  SatisfiesDependentChoices M ∧ SatisfiesRealDeterminacy M ∧
  SatisfiesInfinityBorel M ∧ SatisfiesOrdinalDeterminacy M

@[simp, grind =] lemma satisfiesADPlus_iff {M : ZFClass.{u}} :
    SatisfiesADPlus M ↔
      SatisfiesDependentChoices M ∧ SatisfiesRealDeterminacy M ∧
        SatisfiesInfinityBorel M ∧ SatisfiesOrdinalDeterminacy M := by rw [SatisfiesADPlus]

theorem SatisfiesADPlus.toSatisfiesDependentChoices {M : ZFClass.{u}}
    (h : SatisfiesADPlus M) : SatisfiesDependentChoices M := h.1

theorem SatisfiesADPlus.toSatisfiesRealDeterminacy {M : ZFClass.{u}}
    (h : SatisfiesADPlus M) : SatisfiesRealDeterminacy M := h.2.1

theorem SatisfiesADPlus.toSatisfiesInfinityBorel {M : ZFClass.{u}}
    (h : SatisfiesADPlus M) : SatisfiesInfinityBorel M := h.2.2.1

theorem SatisfiesADPlus.toSatisfiesOrdinalDeterminacy {M : ZFClass.{u}}
    (h : SatisfiesADPlus M) : SatisfiesOrdinalDeterminacy M := h.2.2.2

/-- Under standard Lean axioms, `Set.univ : ZFClass.{u}` does not satisfy `SatisfiesADPlus`. -/
theorem not_satisfiesADPlus_univ : ¬ SatisfiesADPlus (Set.univ : ZFClass.{u}) := fun h ↦
  not_satisfiesRealDeterminacy_univ h.2.1

/-- Canonical open-set `ZFClass.{u}` witness containing all open Baire sets, all open
$\infty$-Borel codes, all ordinals, all continuous ordinal maps and strategies, and all
countable `ZFSet`-sequences. -/
noncomputable def openADPlusModel : ZFClass.{u} :=
  {z : ZFSet.{u} |
    (∃ A : Set (ℕ → ℕ), IsOpen A ∧ z = baireSetToZFSet.{u} A) ∨
    (∃ c : OrdInfinityBorelCode.{u}, c.IsOpenCode ∧ z = ordInfinityBorelCodeToZFSet.{u} c) ∨
    (∃ α : Ordinal.{u}, z = α.toZFSet) ∨
    (∃ α : Ordinal.{u}, ∃ π : (ℕ → Set.Iio α) → (ℕ → ℕ),
      @Continuous (ℕ → Set.Iio α) (ℕ → ℕ)
        (@Pi.topologicalSpace ℕ (fun _ ↦ Set.Iio α) (fun _ ↦ ⊥)) inferInstance π ∧
      z = ordinalContinuousMapToZFSet.{u} α π) ∨
    (∃ α : Ordinal.{u}, ∃ σ : PlayerOneStrategy (Set.Iio α),
      z = ordinalStrategyOneToZFSet.{u} α σ) ∨
    (∃ α : Ordinal.{u}, ∃ τ : PlayerTwoStrategy (Set.Iio α),
      z = ordinalStrategyTwoToZFSet.{u} α τ) ∨
    (∃ g : ℕ → ZFSet.{u}, z = natIndexedSeqToZFSet.{u} g)}

lemma openADPlusModel_def : openADPlusModel.{u} = {z : ZFSet.{u} |
    (∃ A : Set (ℕ → ℕ), IsOpen A ∧ z = baireSetToZFSet.{u} A) ∨
    (∃ c : OrdInfinityBorelCode.{u}, c.IsOpenCode ∧ z = ordInfinityBorelCodeToZFSet.{u} c) ∨
    (∃ α : Ordinal.{u}, z = α.toZFSet) ∨
    (∃ α : Ordinal.{u}, ∃ π : (ℕ → Set.Iio α) → (ℕ → ℕ),
      @Continuous (ℕ → Set.Iio α) (ℕ → ℕ)
        (@Pi.topologicalSpace ℕ (fun _ ↦ Set.Iio α) (fun _ ↦ ⊥)) inferInstance π ∧
      z = ordinalContinuousMapToZFSet.{u} α π) ∨
    (∃ α : Ordinal.{u}, ∃ σ : PlayerOneStrategy (Set.Iio α),
      z = ordinalStrategyOneToZFSet.{u} α σ) ∨
    (∃ α : Ordinal.{u}, ∃ τ : PlayerTwoStrategy (Set.Iio α),
      z = ordinalStrategyTwoToZFSet.{u} α τ) ∨
    (∃ g : ℕ → ZFSet.{u}, z = natIndexedSeqToZFSet.{u} g)} := by rw [openADPlusModel]

private lemma satisfiesDependentChoices_of_natIndexedSeq (M : ZFClass.{u})
    (hseq : ∀ g : ℕ → ZFSet.{u}, natIndexedSeqToZFSet.{u} g ∈ M) :
    SatisfiesDependentChoices M := by
  classical
  intro X _ hXne R _ htot
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ZFSet.{u}, x₀ ∈ X := by
    by_contra! hemp
    exact hXne (ZFSet.ext fun z ↦ ⟨fun hz ↦ (hemp z hz).elim, fun hz ↦ (notMem_empty z hz).elim⟩)
  let seq : ℕ → {z : ZFSet.{u} // z ∈ X} := Nat.rec ⟨x₀, hx₀⟩ fun _ cur ↦
    ⟨Classical.choose (htot cur.1 cur.2), (Classical.choose_spec (htot cur.1 cur.2)).1⟩
  refine ⟨natIndexedSeqToZFSet.{u} fun n ↦ (seq n).1, hseq _, ⟨fun p hp ↦ ?_, fun v hv ↦ ?_⟩,
    fun n x y hnx hny ↦ ?_⟩
  · obtain ⟨n, rfl⟩ := mem_natIndexedSeqToZFSet_iff.mp hp
    exact pair_mem_prod.mpr ⟨toZFSet_mem_toZFSet_iff.mpr (natCast_lt_omega0 n), (seq n).2⟩
  · obtain ⟨o, ho, rfl⟩ := mem_toZFSet_iff.mp hv; obtain ⟨n, rfl⟩ := lt_omega0.mp ho
    refine ⟨(seq n).1, mem_natIndexedSeqToZFSet_iff.mpr ⟨n, rfl⟩, fun _ hw ↦ ?_⟩
    obtain ⟨m, hm⟩ := mem_natIndexedSeqToZFSet_iff.mp hw; rw [pair_inj] at hm
    rw [Nat.cast_injective (toZFSet_injective hm.1), hm.2]
  · obtain ⟨m₁, hm₁⟩ := mem_natIndexedSeqToZFSet_iff.mp hnx
    obtain ⟨m₂, hm₂⟩ := mem_natIndexedSeqToZFSet_iff.mp hny; rw [pair_inj] at hm₁ hm₂
    obtain rfl := Nat.cast_injective (toZFSet_injective hm₁.1)
    obtain rfl := Nat.cast_injective (toZFSet_injective hm₂.1)
    rw [hm₁.2, hm₂.2]; exact (Classical.choose_spec (htot (seq n).1 (seq n).2)).2

private lemma isOpen_of_mem_openADPlusModel {A : Set (ℕ → ℕ)}
    (hA : baireSetToZFSet.{u} A ∈ openADPlusModel.{u}) : IsOpen A := by
  rw [openADPlusModel_def] at hA
  rcases hA with ⟨B, hB, heq⟩ | ⟨c, _, heq⟩ | ⟨α, heq⟩ | ⟨α, π, _, heq⟩ | ⟨α, σ, heq⟩ |
      ⟨α, τ, heq⟩ | ⟨g, heq⟩
  · exact baireSetToZFSet_injective heq ▸ hB
  · exfalso; cases c <;> exact zfPair_ne_baireSetToZFSet _ _ A heq.symm
  · by_cases hemp : A = ∅
    · exact hemp ▸ isOpen_empty
    · exfalso; obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hemp
      have hne0 : α ≠ 0 := by
        rintro rfl; have hmem : baireRealToZFSet.{u} x ∈ (∅ : ZFSet.{u}) := by
          rw [← toZFSet_zero, ← heq]; exact mem_baireSetToZFSet_iff.mpr hx
        exact ZFSet.notMem_empty _ hmem
      have h0mem : (∅ : ZFSet.{u}) ∈ baireSetToZFSet.{u} A := by
        rw [heq, ← toZFSet_zero]; exact toZFSet_mem_toZFSet_iff.mpr (pos_iff_ne_zero.mpr hne0)
      obtain ⟨y, _, hy0⟩ := mem_baireSetToZFSet.mp h0mem
      exact ZFSet.notMem_empty _ (hy0 ▸ mem_baireRealToZFSet_iff.mpr ⟨0, rfl⟩)
  · exact (zfPair_ne_baireSetToZFSet _ _ A heq.symm).elim
  · exact (zfPair_ne_baireSetToZFSet _ _ A heq.symm).elim
  · exact (zfPair_ne_baireSetToZFSet _ _ A heq.symm).elim
  · exact (natIndexedSeqToZFSet_ne_baireSetToZFSet g A heq.symm).elim

@[simp, grind =] lemma baireSetToZFSet_mem_openADPlusModel_iff {A : Set (ℕ → ℕ)} :
    baireSetToZFSet.{u} A ∈ openADPlusModel.{u} ↔ IsOpen A :=
  ⟨isOpen_of_mem_openADPlusModel, fun hA ↦ by rw [openADPlusModel_def]; exact Or.inl ⟨A, hA, rfl⟩⟩

private lemma isOpenCode_codedIn_openADPlusModel {c : OrdInfinityBorelCode.{u}}
    (hc : c.IsOpenCode) : c.CodedIn openADPlusModel.{u} := by
  have memCode : ∀ {d : OrdInfinityBorelCode.{u}}, d.IsOpenCode →
      ordInfinityBorelCodeToZFSet.{u} d ∈ openADPlusModel.{u} := fun hd ↦ by
    rw [openADPlusModel_def]; exact Or.inr (Or.inl ⟨_, hd, rfl⟩)
  cases c with
  | basic _ => rw [OrdInfinityBorelCode.codedIn_basic]; exact memCode hc
  | compl c =>
    rw [OrdInfinityBorelCode.isOpenCode_compl_iff] at hc; subst hc
    exact ⟨memCode (by simp), memCode (by simp)⟩
  | iUnion α f =>
    obtain ⟨rfl, hf⟩ := (OrdInfinityBorelCode.isOpenCode_iUnion_iff α f).mp hc
    refine ⟨memCode ((OrdInfinityBorelCode.isOpenCode_iUnion_iff _ _).mpr ⟨rfl, hf⟩),
      by rw [openADPlusModel_def]; exact Or.inr (Or.inr (Or.inl ⟨Ordinal.omega0, rfl⟩)),
      fun i ↦ ?_⟩
    rcases hf i with ⟨w, hw⟩ | hemp <;> [rw [hw]; rw [hemp]] <;> simp [memCode]

/-- Concrete positive model witness: `openADPlusModel.{u}` satisfies all four clauses of
`SatisfiesADPlus`. -/
theorem openADPlusModel_satisfiesADPlus : SatisfiesADPlus openADPlusModel.{u} := by
  refine ⟨satisfiesDependentChoices_of_natIndexedSeq _ fun g ↦ ?_,
    fun A hA ↦ ?_, fun A hA ↦ ?_, fun A hA α _ π hπ _ ↦ ?_⟩
  · rw [openADPlusModel_def]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨g, rfl⟩)))))
  · rcases (isOpen_of_mem_openADPlusModel hA).isDetermined with ⟨σ, hσ⟩ | ⟨τ, hτ⟩
    · refine Or.inl ⟨σ, ?_, hσ⟩; rw [openADPlusModel_def]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩)))))
    · refine Or.inr ⟨τ, ?_, hτ⟩; rw [openADPlusModel_def]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩)))))
  · obtain ⟨c, hc, rfl⟩ := (isOpen_of_mem_openADPlusModel hA).exists_ordInfinityBorelCode_isOpenCode
    exact ⟨c, isOpenCode_codedIn_openADPlusModel hc, rfl⟩
  · rcases IsOpen.ordinalDeterminacy (isOpen_of_mem_openADPlusModel hA) α π hπ with
      ⟨σ, hσ⟩ | ⟨τ, hτ⟩
    · refine Or.inl ⟨σ, ?_, hσ⟩; rw [openADPlusModel_def]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨α, σ, rfl⟩))))
    · refine Or.inr ⟨τ, ?_, hτ⟩; rw [openADPlusModel_def]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨α, τ, rfl⟩)))))

/-- `openADPlusModel.{u}` contains non-closed open sets such as `{x | ∃ n, x n = 0}`. -/
theorem openADPlusModel_mem_nonclosed_open :
    baireSetToZFSet.{u} {x : ℕ → ℕ | ∃ n : ℕ, x n = 0} ∈ openADPlusModel.{u} := by
  rw [baireSetToZFSet_mem_openADPlusModel_iff]
  simpa [Set.ofPred_exists] using isOpen_iUnion fun n ↦ isOpen_preimage_eq (continuous_apply n) 0

/-- Relativized $\infty$-Borel separation: there exists a nontrivial `ZFClass.{u}` satisfying both
`SatisfiesDependentChoices` and `SatisfiesRealDeterminacy` while refuting `SatisfiesInfinityBorel`
(and hence `SatisfiesADPlus`). -/
theorem exists_satisfiesDC_realDet_not_adPlus :
    ∃ M : ZFClass.{u}, SatisfiesDependentChoices M ∧ SatisfiesRealDeterminacy M ∧
      ¬ SatisfiesInfinityBorel M ∧ ¬ SatisfiesADPlus M := by
  let M : ZFClass.{u} := {z : ZFSet.{u} |
    z = baireSetToZFSet.{u} Set.univ ∨ ∃ g : ℕ → ZFSet.{u}, z = natIndexedSeqToZFSet.{u} g}
  have hnotIB : ¬ SatisfiesInfinityBorel M := fun hIB ↦ by
    obtain ⟨c, hc, _⟩ := hIB Set.univ (Or.inl rfl)
    cases c <;> rcases hc.toZFSet_mem with heq | ⟨g, heq⟩ <;>
      first | exact zfPair_ne_baireSetToZFSet _ _ Set.univ heq
            | exact zfPair_ne_natIndexedSeqToZFSet _ _ g heq
  refine ⟨M, satisfiesDependentChoices_of_natIndexedSeq M fun g ↦ Or.inr ⟨g, rfl⟩,
    fun A hA ↦ ?_, hnotIB, fun hadp ↦ hnotIB hadp.2.2.1⟩
  rcases hA with heq | ⟨g, heq⟩
  · rw [baireSetToZFSet_injective heq]
    exact Or.inl ⟨fun _ ↦ 0, Or.inr ⟨_, rfl⟩,
      isWinningOne_iff_forall_playAgainstOne.mpr fun _ ↦ Set.mem_univ _⟩
  · exact (natIndexedSeqToZFSet_ne_baireSetToZFSet g A heq.symm).elim

end ZFClass
