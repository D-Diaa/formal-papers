module

public import PaperLib.SetTheory.IteratedProperForcing.IterMaps

/-!
# Closure Club for Countable-Support Proper Iteration

Defines the Skolem closure predicate `IsIterClosed` for countable elementary-like submodels `X`
and proves `IsClassCSIter.exists_iterClosure_club`: combining the pre-chosen Skolem and
deterministic maps from `IterMaps` with `IsZFCModel.isModelClub_closed_under_family` yields a
single large transitive base `H ∈ M` supporting an `M`-club of `IsIterClosed` submodels at every
stage `β ≤ κ`.
-/

@[expose] public section

universe u

namespace ZFClass

section IterClub

/-- Every `B ∈ M` lies in `rankSlice M θ` for an infinite `M`-cardinal `θ > ω`. -/
private theorem exists_big_cardinal_gt {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {B : ZFSet.{u}} (hBM : B ∈ M) :
    ∃ θ : Ordinal.{u}, Ordinal.omega0 < θ ∧ M.IsInnerModelCardinal θ ∧ B ∈ rankSlice M θ := by
  let hzf := hM.isZFModel
  let α : Ordinal.{u} := max B.rank Ordinal.omega0
  have hαM : α.toZFSet ∈ M := by
    by_cases h : B.rank ≤ Ordinal.omega0
    · rw [show α = Ordinal.omega0 from max_eq_right h]; exact hzf.pfa_omega0_mem
    · rw [show α = B.rank from max_eq_left (le_of_not_ge h)]; exact hzf.pfa_rank_mem hBM
  let Pα := M.powersetM α.toZFSet
  have hPαM : Pα ∈ M := hzf.powersetM_mem hαM
  let θ : Ordinal.{u} := M.modelCard Pα
  have hθCard : M.IsInnerModelCardinal θ := hM.isInnerModelCardinal_modelCard hPαM
  have hαlt : α < θ := by
    by_contra hle
    have hθle : θ ≤ α := le_of_not_gt hle
    have hsub : θ.toZFSet ⊆ α.toZFSet := fun x hx ↦ by
      obtain ⟨δ, hδ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hδ.trans_le hθle)
    have h1 : θ ≤ M.modelCard α.toZFSet := by
      rw [← hM.modelCard_toZFSet_of_isInnerModelCardinal hθCard]
      exact hM.modelCard_le_of_subset hθCard.1 hαM hsub
    exact not_lt_of_ge h1 (hM.cantor_modelCard_lt_powersetM hαM)
  exact ⟨θ, lt_of_le_of_lt (le_max_right _ _) hαlt, hθCard,
    mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (lt_of_le_of_lt (le_max_left _ _) hαlt), hBM⟩⟩

private theorem mem_rankSlice_of_subset {M : ZFClass.{u}} {θ : Ordinal.{u}} {x y : ZFSet.{u}}
    (hxM : x ∈ M) (hsub : x ⊆ y) (hyθ : y ∈ rankSlice M θ) :
    x ∈ rankSlice M θ := by
  have hyrk : y.rank < θ := ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hyθ).1
  have hxrk : x.rank ≤ y.rank := ZFSet.subset_vonNeumann.mp fun w hw ↦
    ZFSet.mem_vonNeumann.mpr (ZFSet.rank_lt_of_mem (hsub hw))
  exact mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (hxrk.trans_lt hyrk), hxM⟩

private theorem insert_mem_rankSlice_of_card {M : ZFClass.{u}} (hM : M.IsZFModel)
    {θ : Ordinal.{u}} (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    {a b : ZFSet.{u}} (ha : a ∈ rankSlice M θ) (hb : b ∈ rankSlice M θ) :
    insert a b ∈ rankSlice M θ := by
  have hlim := hM.pfa_isSuccLim_card hωθ.le hθ
  have hark := ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp ha).1
  have hbrk := ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hb).1
  have hlt1 : a.rank + 1 < θ := by
    simpa [Order.succ_eq_add_one] using hlim.succ_lt hark
  have hrk : (insert a b).rank ≤ max (a.rank + 1) b.rank :=
    ZFSet.subset_vonNeumann.mp fun w hw ↦ by
      rcases ZFSet.mem_insert_iff.mp hw with rfl | h
      · exact ZFSet.mem_vonNeumann.mpr ((Order.lt_succ _).trans_le
          (by rw [Order.succ_eq_add_one]; exact le_max_left _ _))
      · exact ZFSet.mem_vonNeumann.mpr ((ZFSet.rank_lt_of_mem h).trans_le (le_max_right _ _))
  exact mem_rankSlice_iff.mpr
    ⟨ZFSet.mem_vonNeumann.mpr (hrk.trans_lt (max_lt hlt1 hbrk)),
      hM.isRudimentaryClosed.insert_mem (mem_rankSlice_iff.mp ha).2
        (mem_rankSlice_iff.mp hb).2⟩

/-- Closure of `X` under `∅` and binary `insert` implies `M.finSubsetsM (X ∩ K) ⊆ X`. -/
private theorem finSubsetsM_inter_subset_of_closed {M : ZFClass.{u}} (hM : M.IsZFModel)
    {X K : ZFSet.{u}} (h0X : (∅ : ZFSet.{u}) ∈ X)
    (hIns : ∀ a ∈ X, ∀ b ∈ X, insert a b ∈ X) :
    M.finSubsetsM (X ∩ K) ⊆ X := by
  have hInd : ∀ n : ℕ, ∀ t ∈ M, t ⊆ X →
      (∃ f ∈ M, ZFSet.IsZFInjection t (n : Ordinal.{u}).toZFSet f) → t ∈ X := by
    intro n
    induction n with
    | zero =>
      intro t _ _ ⟨f, _, hf⟩
      have ht0 : t = ∅ := by
        ext x
        simp only [ZFSet.notMem_empty, iff_false]
        intro hx
        obtain ⟨y, hy, _⟩ := hf.1.2 x hx
        have hy0 := (ZFSet.pair_mem_prod.mp (hf.1.1 hy)).2
        rw [Nat.cast_zero, Ordinal.toZFSet_zero] at hy0
        exact ZFSet.notMem_empty y hy0
      exact ht0 ▸ h0X
    | succ n ih =>
      intro t htM htX ⟨f, hfM, hf⟩
      by_cases hte : t = ∅
      · exact hte ▸ h0X
      · obtain ⟨a, hat⟩ : ∃ a, a ∈ t := by
          by_contra hno
          exact hte (ZFSet.ext fun z ↦
            ⟨fun hz ↦ (hno ⟨z, hz⟩).elim, fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩)
        have haM := hM.isTransitiveClass.mem_of_mem htM hat
        have ht'M := hM.isRudimentaryClosed.sdiff_mem htM
          (hM.isRudimentaryClosed.singleton_mem haM)
        have ht'X : t \ {a} ⊆ X := fun z hz ↦ htX (ZFSet.mem_sdiff.mp hz).1
        obtain ⟨g, hgM, hg⟩ := hM.isZFInjection_sdiff_singleton htM hat hfM hf
        have ht'mem : t \ {a} ∈ X := ih (t \ {a}) ht'M ht'X ⟨g, hgM, hg⟩
        have htEq : t = insert a (t \ {a}) := by
          ext z
          simp only [ZFSet.mem_insert_iff, ZFSet.mem_sdiff, ZFSet.mem_singleton]
          exact ⟨fun hz ↦ by by_cases hza : z = a <;> simp [hz, hza],
            fun h ↦ by rcases h with rfl | ⟨hz, _⟩ <;> assumption⟩
        exact htEq ▸ hIns a (htX hat) (t \ {a}) ht'mem
  intro t ht
  obtain ⟨htM, htSub, n, f, hfM, hf⟩ := mem_finSubsetsM_iff.mp ht
  exact hInd n t htM (fun z hz ↦ (ZFSet.mem_inter.mp (htSub hz)).1) ⟨f, hfM, hf⟩

private theorem isFunc_mono_cod {D B H g : ZFSet.{u}}
    (hg : ZFSet.IsFunc D B g) (hBH : B ⊆ H) : ZFSet.IsFunc D H g :=
  ⟨fun w hw ↦ by
    obtain ⟨a, b, rfl⟩ := hg.isZFPartialFunc.1 w hw
    obtain ⟨ha, hb⟩ := ZFSet.pair_mem_prod.mp (hg.1 hw)
    exact ZFSet.pair_mem_prod.mpr ⟨ha, hBH hb⟩, hg.2⟩

private theorem prod_subset_of_pair_closed {S₁ S₂ H : ZFSet.{u}}
    (h1 : S₁ ⊆ H) (h2 : S₂ ⊆ H) (hPair : ∀ a ∈ H, ∀ b ∈ H, ZFSet.pair a b ∈ H) :
    S₁.prod S₂ ⊆ H := fun w hw ↦ by
  obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hw
  exact hPair a (h1 ha) b (h2 hb)

private theorem insert_empty_subset {S H : ZFSet.{u}}
    (h0 : (∅ : ZFSet.{u}) ∈ H) (hS : S ⊆ H) : insert ∅ S ⊆ H := fun w hw ↦ by
  rcases ZFSet.mem_insert_iff.mp hw with rfl | h
  · exact h0
  · exact hS h

private theorem opOfFunc_spec {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {H D g : ZFSet.{u}} (hHM : H ∈ M) (hDM : D ∈ M) (hDsub : D ⊆ H)
    (hgM : g ∈ M) (hgFunc : ZFSet.IsFunc D H g) :
    ∃ op ∈ M, ZFSet.IsFunc H (M.powersetM H) op ∧
      (∀ a ∈ H, M.IsModelCountable (ZFSet.zfApp op a)) ∧
      (∀ a ∈ D, ZFSet.zfApp g a ∈ ZFSet.zfApp op a) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hPHM := hzf.powersetM_mem hHM
  have hSing : ModelDef M 2 fun xs ↦ (xs 1).1 = {(xs 0).1} :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hins : insert (xs 0).1 (∅ : ZFSet.{u}) = {(xs 0).1} := by
        ext z; simp [ZFSet.mem_singleton]
      exact ⟨fun h ↦ ⟨⟨∅, hrud.empty_mem⟩, rfl, h.trans hins.symm⟩,
        fun ⟨e, he, hEq⟩ ↦ by rw [hEq, he, hins]⟩) <|
      ModelDef.ex <| ((uDef_isEmpty.toModelDef htr).relabel ![0]).and
        ((uDef_isInsert.toModelDef htr).relabel ![1, 0, 2])
  let R : ZFSet.{u} → ZFSet.{u} → Prop := fun a W ↦
    (a ∈ D ∧ ∃ y, ZFSet.pair a y ∈ g ∧ W = {y}) ∨ (a ∉ D ∧ W = ∅)
  have hRdef : ModelDef M 2 fun xs ↦ R (xs 0).1 (xs 1).1 :=
    ((ModelDef.of_mem_const 0 ⟨D, hDM⟩).and <|
      ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨fun ⟨y, hy, hW⟩ ↦ ⟨⟨y, pfa_pairR_mem htr (htr.mem_of_mem hgM hy)⟩, hy, hW⟩,
          fun ⟨y, hy, hW⟩ ↦ ⟨y.1, hy, hW⟩⟩) <|
        ModelDef.ex <| (mDef_pairMem_const htr ⟨g, hgM⟩ 1 0).and (hSing.relabel ![0, 2])).or <|
      (ModelDef.of_mem_const 0 ⟨D, hDM⟩).not.and ((uDef_isEmpty.toModelDef htr).relabel ![1])
  obtain ⟨op, hopM, hopFunc, hopMem⟩ :=
    exists_func_on_dom hzf hHM hPHM (R := R) hRdef fun a _ ↦ by
      by_cases haD : a ∈ D
      · obtain ⟨y, hay, huniq⟩ := hgFunc.2 a haD
        have hyH := (ZFSet.pair_mem_prod.mp (hgFunc.1 hay)).2
        have hWPH : ({y} : ZFSet.{u}) ∈ M.powersetM H :=
          mem_powersetM_iff.mpr ⟨fun z hz ↦ (ZFSet.mem_singleton.mp hz) ▸ hyH,
            hrud.singleton_mem (htr.mem_of_mem hHM hyH)⟩
        refine ⟨{y}, ⟨hWPH, .inl ⟨haD, y, hay, rfl⟩⟩, fun W' ⟨_, hR'⟩ ↦ ?_⟩
        rcases hR' with ⟨_, y', hay', rfl⟩ | ⟨hno, _⟩
        · rw [huniq y' hay']
        · exact (hno haD).elim
      · have hePH : (∅ : ZFSet.{u}) ∈ M.powersetM H :=
          mem_powersetM_iff.mpr ⟨fun _ h ↦ (ZFSet.notMem_empty _ h).elim, hrud.empty_mem⟩
        refine ⟨∅, ⟨hePH, .inr ⟨haD, rfl⟩⟩, fun W' ⟨_, hR'⟩ ↦ ?_⟩
        rcases hR' with ⟨ha', _⟩ | ⟨_, rfl⟩
        · exact (haD ha').elim
        · rfl
  refine ⟨op, hopM, hopFunc, fun a haH ↦ ?_, fun a haD ↦ ?_⟩
  · have hpair := pair_zfApp_mem_of_isFunc hopFunc haH
    have hWPH := (ZFSet.pair_mem_prod.mp (hopFunc.1 hpair)).2
    rcases (hopMem a haH _ hWPH).mp hpair with ⟨_, y, hay, hEq⟩ | ⟨_, hEq⟩
    · rw [hEq]
      exact hM.isModelCountable_singleton (pfa_pairR_mem htr (htr.mem_of_mem hgM hay))
    · rw [hEq]
      exact hM.isModelCountable_subset hrud.empty_mem hM.isModelCountable_omega0
        fun _ h ↦ (ZFSet.notMem_empty _ h).elim
  · have haH := hDsub haD
    have hpair := pair_zfApp_mem_of_isFunc hopFunc haH
    have hWPH := (ZFSet.pair_mem_prod.mp (hopFunc.1 hpair)).2
    rcases (hopMem a haH _ hWPH).mp hpair with ⟨_, y, hay, hEq⟩ | ⟨hno, _⟩
    · rw [hEq, ZFSet.mem_singleton]
      exact ZFSet.zfApp_eq_of_pair_mem hgFunc.isZFPartialFunc hay
    · exact (hno haD).elim

private theorem opUnion_spec {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {H op₁ op₂ : ZFSet.{u}} (hHM : H ∈ M)
    (hop₁M : op₁ ∈ M) (hop₁Func : ZFSet.IsFunc H (M.powersetM H) op₁)
    (hop₁Cnt : ∀ a ∈ H, M.IsModelCountable (ZFSet.zfApp op₁ a))
    (hop₂M : op₂ ∈ M) (hop₂Func : ZFSet.IsFunc H (M.powersetM H) op₂)
    (hop₂Cnt : ∀ a ∈ H, M.IsModelCountable (ZFSet.zfApp op₂ a)) :
    ∃ op ∈ M, ZFSet.IsFunc H (M.powersetM H) op ∧
      (∀ a ∈ H, M.IsModelCountable (ZFSet.zfApp op a)) ∧
      (∀ a ∈ H, ZFSet.zfApp op₁ a ⊆ ZFSet.zfApp op a ∧
        ZFSet.zfApp op₂ a ⊆ ZFSet.zfApp op a) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hPHM := hzf.powersetM_mem hHM
  let R : ZFSet.{u} → ZFSet.{u} → Prop := fun a W ↦
    ∃ W₁ W₂, ZFSet.pair a W₁ ∈ op₁ ∧ ZFSet.pair a W₂ ∈ op₂ ∧ W = W₁ ∪ W₂
  have hRdef : ModelDef M 2 fun xs ↦ R (xs 0).1 (xs 1).1 :=
    ModelDef.congr (fun xs ↦ by
      simp only [R, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨W₁, W₂, h1, h2, hEq⟩ ↦
          ⟨⟨W₁, pfa_pairR_mem htr (htr.mem_of_mem hop₁M h1)⟩,
           ⟨W₂, pfa_pairR_mem htr (htr.mem_of_mem hop₂M h2)⟩, h1, h2, hEq⟩,
        fun ⟨W₁, W₂, h1, h2, hEq⟩ ↦ ⟨W₁.1, W₂.1, h1, h2, hEq⟩⟩) <|
      ModelDef.ex <| ModelDef.ex <|
        (mDef_pairMem_const htr ⟨op₁, hop₁M⟩ 2 1).and <|
        (mDef_pairMem_const htr ⟨op₂, hop₂M⟩ 2 0).and <|
        ((uDef_isUnion.toModelDef htr).relabel ![1, 0, 3])
  obtain ⟨op, hopM, hopFunc, hopMem⟩ :=
    exists_func_on_dom hzf hHM hPHM (R := R) hRdef fun a haH ↦ by
      let W₁ := ZFSet.zfApp op₁ a; let W₂ := ZFSet.zfApp op₂ a
      have h1 := pair_zfApp_mem_of_isFunc hop₁Func haH
      have h2 := pair_zfApp_mem_of_isFunc hop₂Func haH
      have h1PH := mem_powersetM_iff.mp (ZFSet.pair_mem_prod.mp (hop₁Func.1 h1)).2
      have h2PH := mem_powersetM_iff.mp (ZFSet.pair_mem_prod.mp (hop₂Func.1 h2)).2
      have hUPH : W₁ ∪ W₂ ∈ M.powersetM H := mem_powersetM_iff.mpr
        ⟨fun z hz ↦ (ZFSet.mem_union.mp hz).elim (fun h ↦ h1PH.1 h) (fun h ↦ h2PH.1 h),
         hrud.union_mem h1PH.2 h2PH.2⟩
      refine ⟨W₁ ∪ W₂, ⟨hUPH, W₁, W₂, h1, h2, rfl⟩, fun W' ⟨_, W₁', W₂', h1', h2', hEq⟩ ↦ ?_⟩
      rw [hEq, ← ZFSet.zfApp_eq_of_pair_mem hop₁Func.isZFPartialFunc h1',
        ← ZFSet.zfApp_eq_of_pair_mem hop₂Func.isZFPartialFunc h2']
  refine ⟨op, hopM, hopFunc, fun a haH ↦ ?_, fun a haH ↦ ?_⟩
  · have hpair := pair_zfApp_mem_of_isFunc hopFunc haH
    have hWPH := (ZFSet.pair_mem_prod.mp (hopFunc.1 hpair)).2
    obtain ⟨W₁, W₂, h1, h2, hEq⟩ := (hopMem a haH _ hWPH).mp hpair
    rw [hEq, ← ZFSet.zfApp_eq_of_pair_mem hop₁Func.isZFPartialFunc h1,
      ← ZFSet.zfApp_eq_of_pair_mem hop₂Func.isZFPartialFunc h2]
    exact hM.pfa_countable_union (hop₁Cnt a haH) (hop₂Cnt a haH)
  · have hpair := pair_zfApp_mem_of_isFunc hopFunc haH
    have hWPH := (ZFSet.pair_mem_prod.mp (hopFunc.1 hpair)).2
    obtain ⟨W₁, W₂, h1, h2, hEq⟩ := (hopMem a haH _ hWPH).mp hpair
    rw [hEq, ← ZFSet.zfApp_eq_of_pair_mem hop₁Func.isZFPartialFunc h1,
      ← ZFSet.zfApp_eq_of_pair_mem hop₂Func.isZFPartialFunc h2]
    exact ⟨fun _ h ↦ ZFSet.mem_union.mpr (.inl h), fun _ h ↦ ZFSet.mem_union.mpr (.inr h)⟩

private theorem opAddFunc {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {H op₀ D B g : ZFSet.{u}} (hHM : H ∈ M)
    (hop₀M : op₀ ∈ M) (hop₀Func : ZFSet.IsFunc H (M.powersetM H) op₀)
    (hop₀Cnt : ∀ a ∈ H, M.IsModelCountable (ZFSet.zfApp op₀ a))
    (hDM : D ∈ M) (hDsub : D ⊆ H) (hBsub : B ⊆ H)
    (hgM : g ∈ M) (hgFunc : ZFSet.IsFunc D B g) :
    ∃ op ∈ M, ZFSet.IsFunc H (M.powersetM H) op ∧
      (∀ a ∈ H, M.IsModelCountable (ZFSet.zfApp op a)) ∧
      (∀ a ∈ H, ZFSet.zfApp op₀ a ⊆ ZFSet.zfApp op a) ∧
      (∀ a ∈ D, ZFSet.zfApp g a ∈ ZFSet.zfApp op a) := by
  obtain ⟨op₁, hop₁M, hop₁Func, hop₁Cnt, hop₁Mem⟩ :=
    opOfFunc_spec hM hHM hDM hDsub hgM (isFunc_mono_cod hgFunc hBsub)
  obtain ⟨op, hopM, hopFunc, hopCnt, hopSub⟩ :=
    opUnion_spec hM hHM hop₀M hop₀Func hop₀Cnt hop₁M hop₁Func hop₁Cnt
  exact ⟨op, hopM, hopFunc, hopCnt, fun a haH ↦ (hopSub a haH).1,
    fun a haD ↦ (hopSub a (hDsub haD)).2 (hop₁Mem a haD)⟩

private theorem exists_binOp_graph {M : ZFClass.{u}} (hM : M.IsZFModel)
    {H : ZFSet.{u}} {op : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    (hHM : H ∈ M)
    (hDef : ModelDef M 3 fun xs ↦ (xs 2).1 = op (xs 0).1 (xs 1).1)
    (hCl : ∀ a ∈ H, ∀ b ∈ H, op a b ∈ H) :
    ∃ g ∈ M, ZFSet.IsFunc (H.prod H) H g ∧
      ∀ a ∈ H, ∀ b ∈ H, ZFSet.pair (ZFSet.pair a b) (op a b) ∈ g ∧
        ZFSet.zfApp g (ZFSet.pair a b) = op a b := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let R3 : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop := fun a b y ↦ y = op a b
  let R2 : ZFSet.{u} → ZFSet.{u} → Prop := fun w y ↦ ∃ a b, w = ZFSet.pair a b ∧ R3 a b y
  have hRdef : ModelDef M 2 fun xs ↦ R2 (xs 0).1 (xs 1).1 :=
    mDef_on_pair htr (R := R3) hDef
  obtain ⟨g, hgM, hgFunc, hgMem⟩ :=
    exists_func_on_dom hM (hrud.prod_mem hHM hHM) hHM (R := R2) hRdef fun w hw ↦ by
      obtain ⟨a, haH, b, hbH, rfl⟩ := ZFSet.mem_prod.mp hw
      refine ⟨op a b, ⟨hCl a haH b hbH, a, b, rfl, rfl⟩, fun y' ⟨_, a', b', hEq, hy'⟩ ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      exact hy'
  refine ⟨g, hgM, hgFunc, fun a haH b hbH ↦ ?_⟩
  have hp : ZFSet.pair (ZFSet.pair a b) (op a b) ∈ g :=
    (hgMem (ZFSet.pair a b) (ZFSet.pair_mem_prod.mpr ⟨haH, hbH⟩) (op a b) (hCl a haH b hbH)).mpr
      ⟨a, b, rfl, rfl⟩
  exact ⟨hp, ZFSet.zfApp_eq_of_pair_mem hgFunc.isZFPartialFunc hp⟩

private theorem domRanOp_spec {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {om1 E ℓ κSet F H : ZFSet.{u}} (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal)
    (hF : IsClassCSIter M om1 E ℓ κSet F) (hHM : H ∈ M) (hHtr : H.IsTransitive)
    (hPsub : csPoset F κSet ⊆ H) :
    ∃ op ∈ M, ZFSet.IsFunc H (M.powersetM H) op ∧
      (∀ a ∈ H, M.IsModelCountable (ZFSet.zfApp op a)) ∧
      (∀ p ∈ csPoset F κSet, ZFSet.pfaDm p ⊆ ZFSet.zfApp op p ∧
        ZFSet.pfaRn p ⊆ ZFSet.zfApp op p) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hκA : κSet ∈ insert κSet κSet := ZFSet.mem_insert κSet κSet
  have hPκM := (hF.stage_mem hκA).1
  have hPHM := hzf.powersetM_mem hHM
  let R : ZFSet.{u} → ZFSet.{u} → Prop := fun a W ↦
    (a ∈ csPoset F κSet ∧ W = ZFSet.pfaDm a ∪ ZFSet.pfaRn a) ∨
    (a ∉ csPoset F κSet ∧ W = ∅)
  have hRdef : ModelDef M 2 fun xs ↦ R (xs 0).1 (xs 1).1 :=
    ((ModelDef.of_mem_const 0 ⟨csPoset F κSet, hPκM⟩).and <|
      ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨fun hEq ↦ ⟨⟨ZFSet.pfaDm (xs 0).1, hzf.zfDom_mem (xs 0).2⟩,
            ⟨ZFSet.pfaRn (xs 0).1, hzf.zfRan_mem (xs 0).2⟩, rfl, rfl, hEq⟩,
          fun ⟨d, r, hd, hr, hEq⟩ ↦ by rw [hEq, hd, hr]⟩) <|
        ModelDef.ex <| ModelDef.ex <|
          ((uDef_isDom.toModelDef htr).relabel ![2, 1]).and <|
          ((uDef_isRan.toModelDef htr).relabel ![2, 0]).and <|
          ((uDef_isUnion.toModelDef htr).relabel ![1, 0, 3])).or <|
      (ModelDef.of_mem_const 0 ⟨csPoset F κSet, hPκM⟩).not.and
        ((uDef_isEmpty.toModelDef htr).relabel ![1])
  have hSubH : ∀ p ∈ csPoset F κSet, ZFSet.pfaDm p ∪ ZFSet.pfaRn p ⊆ H := fun p hp z hz ↦ by
    have hpH := hPsub hp
    rcases ZFSet.mem_union.mp hz with h | h
    · obtain ⟨y, hpy⟩ := ZFSet.pfa_mem_dom_i.mp h
      exact pfa_pairL_mem hHtr (hHtr p hpH hpy)
    · obtain ⟨x, hxp⟩ := ZFSet.pfa_mem_ran_i.mp h
      exact pfa_pairR_mem hHtr (hHtr p hpH hxp)
  obtain ⟨op, hopM, hopFunc, hopMem⟩ :=
    exists_func_on_dom hzf hHM hPHM (R := R) hRdef fun a _ ↦ by
      by_cases hp : a ∈ csPoset F κSet
      · have haM := htr.mem_of_mem hPκM hp
        have hWPH : ZFSet.pfaDm a ∪ ZFSet.pfaRn a ∈ M.powersetM H := mem_powersetM_iff.mpr
          ⟨hSubH a hp, hrud.union_mem (hzf.zfDom_mem haM) (hzf.zfRan_mem haM)⟩
        refine ⟨ZFSet.pfaDm a ∪ ZFSet.pfaRn a, ⟨hWPH, .inl ⟨hp, rfl⟩⟩, fun W' ⟨_, hR'⟩ ↦ ?_⟩
        rcases hR' with ⟨_, rfl⟩ | ⟨hno, _⟩
        · rfl
        · exact (hno hp).elim
      · have hePH : (∅ : ZFSet.{u}) ∈ M.powersetM H :=
          mem_powersetM_iff.mpr ⟨fun _ h ↦ (ZFSet.notMem_empty _ h).elim, hrud.empty_mem⟩
        refine ⟨∅, ⟨hePH, .inr ⟨hp, rfl⟩⟩, fun W' ⟨_, hR'⟩ ↦ ?_⟩
        rcases hR' with ⟨h', _⟩ | ⟨_, rfl⟩
        · exact (hp h').elim
        · rfl
  refine ⟨op, hopM, hopFunc, fun a haH ↦ ?_, fun p hp ↦ ?_⟩
  · have hpair := pair_zfApp_mem_of_isFunc hopFunc haH
    have hWPH := (ZFSet.pair_mem_prod.mp (hopFunc.1 hpair)).2
    rcases (hopMem a haH _ hWPH).mp hpair with ⟨hp, hEq⟩ | ⟨_, hEq⟩
    · rw [hEq]
      obtain ⟨hpM, hpf, _, hdomCnt, _⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hκA).mp hp
      have hFunc : ZFSet.IsFunc (ZFSet.pfaDm a) (ZFSet.pfaRn a) a :=
        ⟨fun w hw ↦ by
          obtain ⟨x, y, rfl⟩ := hpf.1 w hw
          exact ZFSet.pair_mem_prod.mpr
            ⟨ZFSet.pfa_mem_dom_i.mpr ⟨y, hw⟩, ZFSet.pfa_mem_ran_i.mpr ⟨x, hw⟩⟩,
         fun x hx ↦ by
          obtain ⟨y, hxy⟩ := ZFSet.pfa_mem_dom_i.mp hx
          exact ⟨y, hxy, fun y' hy' ↦ hpf.2 x y' y hy' hxy⟩⟩
      exact hM.pfa_countable_union hdomCnt
        (hM.isModelCountable_zfRan_of_isFunc hdomCnt hpM hFunc)
    · rw [hEq]
      exact hM.isModelCountable_subset hrud.empty_mem hM.isModelCountable_omega0
        fun _ h ↦ (ZFSet.notMem_empty _ h).elim
  · have hpH := hPsub hp
    have hpair := pair_zfApp_mem_of_isFunc hopFunc hpH
    have hWPH := (ZFSet.pair_mem_prod.mp (hopFunc.1 hpair)).2
    rcases (hopMem p hpH _ hWPH).mp hpair with ⟨_, hEq⟩ | ⟨hno, _⟩
    · rw [hEq]
      exact ⟨fun _ h ↦ ZFSet.mem_union.mpr (.inl h), fun _ h ↦ ZFSet.mem_union.mpr (.inr h)⟩
    · exact (hno hp).elim

/-! ### Closure Predicate `IsIterClosed` and Global Club Theorem -/

/-- Closure properties of an `M`-countable submodel `X` sufficient for both successor and limit
master-condition steps across the countable-support iteration `F`. -/
def IsIterClosed (M : ZFClass.{u}) (κSet F hDotMap X : ZFSet.{u}) : Prop :=
  M.IsModelCountable X ∧
  (∅ : ZFSet.{u}) ∈ X ∧
  ZFSet.checkName ∅ ∅ ∈ X ∧
  (∀ n : ℕ, (n : Ordinal.{u}).toZFSet ∈ X) ∧
  (∀ a ∈ X, ∀ b ∈ X, insert a b ∈ X) ∧
  (∀ p ∈ X, p ∈ csPoset F κSet → ZFSet.pfaDm p ⊆ X ∧ ZFSet.pfaRn p ⊆ X) ∧
  (∀ γ ∈ X, γ ∈ insert κSet κSet → ZFSet.sUnion γ ∈ X ∧ csPoset F γ ∈ X) ∧
  (∀ α ∈ X, α ∈ κSet → insert α α ∈ X) ∧
  (∀ a ∈ X, ∀ b ∈ X, ZFSet.zfRestrict a b ∈ X) ∧
  (∀ α ∈ X, α ∈ κSet →
    ∀ t ∈ M.finSubsetsM (X ∩ inBaseNames M (csPoset F α) (csLe F α) (csStageQ F α)),
    ∀ n : ℕ,
      (∃ w ∈ nameSlice M (csPoset F α) ((csStageQ F α).rank + 1),
        PfaForces M (csPoset F α) (csLe F α) ∅ fAppValEq
          ![ZFSet.checkName ∅ (csStageQ F α), t.prod {∅},
            ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet, ZFSet.zfApp hDotMap α, w] default) →
      ∃ w ∈ X ∩ inBaseNames M (csPoset F α) (csLe F α) (csStageQ F α),
        PfaForces M (csPoset F α) (csLe F α) ∅ fAppValEq
          ![ZFSet.checkName ∅ (csStageQ F α), t.prod {∅},
            ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet, ZFSet.zfApp hDotMap α, w] default) ∧
  (∀ α ∈ X, α ∈ κSet →
    ∀ D ∈ X, IsModelDenseSubset (csPoset F (insert α α)) (csLe F (insert α α)) D →
      projDenseName F α D ∈ X) ∧
  (∀ α ∈ X, α ∈ κSet →
    ∀ τ ∈ X ∩ inBaseNames M (csPoset F α) (csLe F α) (csStageQ F α),
      decideOrdDense (csPoset F α) (csLe F α) (csStageQ F α) τ ∈ X) ∧
  (∀ α ∈ X, α ∈ κSet →
    ∀ τ ∈ X ∩ inBaseNames M (csPoset F α) (csLe F α) (csStageQ F α),
    ∀ s ∈ X ∩ csPoset F α,
      (∃ a ∈ csStageQ F α, ForcesEq (csPoset F α) (csLe F α) s τ (ZFSet.checkName ∅ a)) →
      ∃ a ∈ X ∩ csStageQ F α,
        ForcesEq (csPoset F α) (csLe F α) s τ (ZFSet.checkName ∅ a)) ∧
  (∀ α ∈ X, α ∈ κSet →
    ∀ D ∈ X, IsModelDenseSubset (csPoset F (insert α α)) (csLe F (insert α α)) D →
    ∀ a ∈ X ∩ csStageQ F α, projWitDense F α D a ∈ X) ∧
  (∀ α ∈ X, α ∈ κSet →
    ∀ D ∈ X, IsModelDenseSubset (csPoset F (insert α α)) (csLe F (insert α α)) D →
    ∀ a ∈ X ∩ csStageQ F α, ∀ s ∈ X ∩ csPoset F α,
      (∃ d ∈ D, ZFSet.pair s (ZFSet.zfRestrict d α) ∈ csLe F α ∧
        ∀ τ, ZFSet.pair α τ ∈ d →
          ForcesMem (csPoset F α) (csLe F α) s
            (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) τ) (csStageLe F α)) →
      ∃ d ∈ X ∩ D, ZFSet.pair s (ZFSet.zfRestrict d α) ∈ csLe F α ∧
        ∀ τ, ZFSet.pair α τ ∈ d →
          ForcesMem (csPoset F α) (csLe F α) s
            (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) τ) (csStageLe F α)) ∧
  (∀ α ∈ X, α ∈ insert κSet κSet → ∀ β ∈ X, β ∈ insert κSet κSet →
    ∀ p ∈ X ∩ csPoset F β, ∀ D ∈ X, IsModelDenseSubset (csPoset F β) (csLe F β) D →
      limProjDense F α β p D ∈ X) ∧
  (∀ α ∈ X, α ∈ insert κSet κSet → ∀ β ∈ X, β ∈ insert κSet κSet →
    ∀ p ∈ X ∩ csPoset F β, ∀ D ∈ X, IsModelDenseSubset (csPoset F β) (csLe F β) D →
    ∀ s ∈ X ∩ csPoset F α,
      (∃ d ∈ D, ZFSet.pair d p ∈ csLe F β ∧
        ZFSet.pair s (ZFSet.zfRestrict d α) ∈ csLe F α) →
      ∃ d ∈ X ∩ D, ZFSet.pair d p ∈ csLe F β ∧
        ZFSet.pair s (ZFSet.zfRestrict d α) ∈ csLe F α)

@[simp]
theorem isIterClosed_iff {M : ZFClass.{u}} {κSet F hDotMap X : ZFSet.{u}} :
    IsIterClosed M κSet F hDotMap X ↔
      M.IsModelCountable X ∧
      (∅ : ZFSet.{u}) ∈ X ∧
      ZFSet.checkName ∅ ∅ ∈ X ∧
      (∀ n : ℕ, (n : Ordinal.{u}).toZFSet ∈ X) ∧
      (∀ a ∈ X, ∀ b ∈ X, insert a b ∈ X) ∧
      (∀ p ∈ X, p ∈ csPoset F κSet → ZFSet.pfaDm p ⊆ X ∧ ZFSet.pfaRn p ⊆ X) ∧
      (∀ γ ∈ X, γ ∈ insert κSet κSet → ZFSet.sUnion γ ∈ X ∧ csPoset F γ ∈ X) ∧
      (∀ α ∈ X, α ∈ κSet → insert α α ∈ X) ∧
      (∀ a ∈ X, ∀ b ∈ X, ZFSet.zfRestrict a b ∈ X) ∧
      (∀ α ∈ X, α ∈ κSet →
        ∀ t ∈ M.finSubsetsM (X ∩ inBaseNames M (csPoset F α) (csLe F α) (csStageQ F α)),
        ∀ n : ℕ,
          (∃ w ∈ nameSlice M (csPoset F α) ((csStageQ F α).rank + 1),
            PfaForces M (csPoset F α) (csLe F α) ∅ fAppValEq
              ![ZFSet.checkName ∅ (csStageQ F α), t.prod {∅},
                ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet,
                ZFSet.zfApp hDotMap α, w] default) →
          ∃ w ∈ X ∩ inBaseNames M (csPoset F α) (csLe F α) (csStageQ F α),
            PfaForces M (csPoset F α) (csLe F α) ∅ fAppValEq
              ![ZFSet.checkName ∅ (csStageQ F α), t.prod {∅},
                ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet,
                ZFSet.zfApp hDotMap α, w] default) ∧
      (∀ α ∈ X, α ∈ κSet →
        ∀ D ∈ X, IsModelDenseSubset (csPoset F (insert α α)) (csLe F (insert α α)) D →
          projDenseName F α D ∈ X) ∧
      (∀ α ∈ X, α ∈ κSet →
        ∀ τ ∈ X ∩ inBaseNames M (csPoset F α) (csLe F α) (csStageQ F α),
          decideOrdDense (csPoset F α) (csLe F α) (csStageQ F α) τ ∈ X) ∧
      (∀ α ∈ X, α ∈ κSet →
        ∀ τ ∈ X ∩ inBaseNames M (csPoset F α) (csLe F α) (csStageQ F α),
        ∀ s ∈ X ∩ csPoset F α,
          (∃ a ∈ csStageQ F α, ForcesEq (csPoset F α) (csLe F α) s τ (ZFSet.checkName ∅ a)) →
          ∃ a ∈ X ∩ csStageQ F α,
            ForcesEq (csPoset F α) (csLe F α) s τ (ZFSet.checkName ∅ a)) ∧
      (∀ α ∈ X, α ∈ κSet →
        ∀ D ∈ X, IsModelDenseSubset (csPoset F (insert α α)) (csLe F (insert α α)) D →
        ∀ a ∈ X ∩ csStageQ F α, projWitDense F α D a ∈ X) ∧
      (∀ α ∈ X, α ∈ κSet →
        ∀ D ∈ X, IsModelDenseSubset (csPoset F (insert α α)) (csLe F (insert α α)) D →
        ∀ a ∈ X ∩ csStageQ F α, ∀ s ∈ X ∩ csPoset F α,
          (∃ d ∈ D, ZFSet.pair s (ZFSet.zfRestrict d α) ∈ csLe F α ∧
            ∀ τ, ZFSet.pair α τ ∈ d →
              ForcesMem (csPoset F α) (csLe F α) s
                (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) τ) (csStageLe F α)) →
          ∃ d ∈ X ∩ D, ZFSet.pair s (ZFSet.zfRestrict d α) ∈ csLe F α ∧
            ∀ τ, ZFSet.pair α τ ∈ d →
              ForcesMem (csPoset F α) (csLe F α) s
                (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) τ) (csStageLe F α)) ∧
      (∀ α ∈ X, α ∈ insert κSet κSet → ∀ β ∈ X, β ∈ insert κSet κSet →
        ∀ p ∈ X ∩ csPoset F β, ∀ D ∈ X, IsModelDenseSubset (csPoset F β) (csLe F β) D →
          limProjDense F α β p D ∈ X) ∧
      (∀ α ∈ X, α ∈ insert κSet κSet → ∀ β ∈ X, β ∈ insert κSet κSet →
        ∀ p ∈ X ∩ csPoset F β, ∀ D ∈ X, IsModelDenseSubset (csPoset F β) (csLe F β) D →
        ∀ s ∈ X ∩ csPoset F α,
          (∃ d ∈ D, ZFSet.pair d p ∈ csLe F β ∧
            ZFSet.pair s (ZFSet.zfRestrict d α) ∈ csLe F α) →
          ∃ d ∈ X ∩ D, ZFSet.pair d p ∈ csLe F β ∧
            ZFSet.pair s (ZFSet.zfRestrict d α) ∈ csLe F α) :=
  Iff.rfl

/-- **Global Iteration Closure Club**: produces a single `hDotMap ∈ M` (assigning forced Kueker
club surjections at proper stages `α < κ`) and a single large transitive base `H ∈ M` containing
`csPoset F κ` and `powersetM M (csPoset F κ)` such that every stage `β ≤ κ` admits an `M`-club of
`IsIterClosed` countable submodels `X ⊆ H` containing `β`. -/
theorem IsClassCSIter.exists_iterClosure_club {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ) {E ℓ F : ZFSet.{u}}
    (hEM : E ∈ M) (hFM : F ∈ M)
    (hEBij : ZFSet.IsZFBijection κ.toZFSet (rankSlice M κ) E)
    (hℓFunc : ZFSet.IsFunc κ.toZFSet (rankSlice M κ) ℓ)
    (hF : IsClassCSIter M M.modelOmegaOne.toZFSet E ℓ κ.toZFSet F) :
    ∃ hDotMap ∈ M, ∃ H ∈ M,
      H.IsTransitive ∧
      csPoset F κ.toZFSet ⊆ H ∧
      M.powersetM (csPoset F κ.toZFSet) ⊆ H ∧
      (∀ α ∈ κ.toZFSet, ZFSet.zfApp hDotMap α ∈ M) ∧
      (∀ α ∈ κ.toZFSet, M.IsModelProper (csPoset F α) (csLe F α) ∅ →
        PfaForces M (csPoset F α) (csLe F α) ∅ fClubSurj
          ![ZFSet.checkName ∅ (csStageQ F α), csStageLe F α,
            ZFSet.checkName ∅ Ordinal.omega0.toZFSet, ZFSet.zfApp hDotMap α] default) ∧
      (∀ β ∈ insert κ.toZFSet κ.toZFSet,
        ∃ C ∈ M, M.IsModelClub H C ∧
          ∀ X ∈ C, β ∈ X ∧ IsIterClosed M κ.toZFSet F hDotMap X) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  let A := insert κ.toZFSet κ.toZFSet
  let Pκ := csPoset F κ.toZFSet
  let PPκ := M.powersetM Pκ
  have hκOrd : κ.toZFSet.IsOrdinal := ZFSet.isOrdinal_toZFSet κ
  have hκM : κ.toZFSet ∈ M := hκ.2.1.1
  have hAM : A ∈ M := hrud.insert_mem hκM hκM
  have hκA : κ.toZFSet ∈ A := ZFSet.mem_insert κ.toZFSet κ.toZFSet
  have hκSubA : κ.toZFSet ⊆ A := fun _ h ↦ ZFSet.mem_insert_iff.mpr (.inr h)
  have hPκM : Pκ ∈ M := (hF.stage_mem hκA).1
  have hPPκM : PPκ ∈ M := hzf.powersetM_mem hPκM
  have hωM : Ordinal.omega0.toZFSet ∈ M := hzf.pfa_omega0_mem
  have hc0M : ZFSet.checkName ∅ ∅ ∈ M := hzf.pfa_check_mem hrud.empty_mem hrud.empty_mem
  have hEpf := hEBij.1.isZFPartialFunc
  have hEord : ∀ η ∈ ZFSet.pfaDm E, η.IsOrdinal := fun η hη ↦ by
    obtain ⟨y, hy⟩ := ZFSet.pfa_mem_dom_i.mp hη
    exact hκOrd.mem (ZFSet.pair_mem_prod.mp (hEBij.1.1 hy)).1
  have hPos := hF.isZFForcingPoset_and_isNamePoset hM hzf.pfa_omegaOne_spec.2.1.1 hEM hFM
    (ZFSet.isOrdinal_toZFSet _) hκOrd hEpf hEord
  have hPsubκ : ∀ γ ∈ A, csPoset F γ ⊆ Pκ := fun γ hγ ↦ by
    have hγSub : γ ⊆ κ.toZFSet := by
      rcases ZFSet.mem_insert_iff.mp hγ with rfl | h
      · exact fun _ hx ↦ hx
      · exact fun _ hx ↦ hκOrd.isTransitive γ h hx
    exact fun _ hx ↦ hF.csPoset_mono hzf hFM hκOrd hγ hκA hγSub hx
  obtain ⟨QUnion, hQM, NS1Union, hNSM, ClubUnion, hClM, hQSub, hNSSub, _,
    hDotMap, hhDotM, hhDotFunc, hhDotSpec,
    wDotMap, hwM, hwFunc, hwSpec,
    decWitMap, hdecM, hdecFunc, hdecSpec,
    witMemMap, hwitM, hwitFunc, hwitSpec,
    limWitMap, hlimM, hlimFunc, hlimSpec,
    csPosetMap, hcsPM, hcsPFunc, hcsPSpec,
    sUnionMap, hsUM, hsUFunc, hsUSpec,
    succMap, hsuccM, hsuccFunc, hsuccSpec,
    projDenseMap, hprojDM, hprojDFunc, hprojDSpec,
    decideOrdMap, hdecOM, hdecOFunc, hdecOSpec,
    projWitMap, hprojWM, hprojWFunc, hprojWSpec,
    limProjMap, hlimPM, hlimPFunc, hlimPSpec⟩ :=
    hF.exists_iter_maps hM hκ hEM hFM hEBij hℓFunc
  have hFinNSM : M.finSubsetsM NS1Union ∈ M := hzf.finSubsetsM_mem hNSM
  have hRanPDM : ZFSet.pfaRn projDenseMap ∈ M := hzf.zfRan_mem hprojDM
  let Big : ZFSet.{u} :=
    A ∪ Pκ ∪ PPκ ∪ QUnion ∪ NS1Union ∪ M.finSubsetsM NS1Union ∪
      ZFSet.pfaRn projDenseMap ∪ Ordinal.omega0.toZFSet ∪
      insert ∅ {ZFSet.checkName ∅ ∅}
  have hBigM : Big ∈ M :=
    hrud.union_mem (hrud.union_mem (hrud.union_mem (hrud.union_mem (hrud.union_mem
      (hrud.union_mem (hrud.union_mem (hrud.union_mem hAM hPκM) hPPκM) hQM) hNSM) hFinNSM)
      hRanPDM) hωM) (hrud.insert_mem hrud.empty_mem (hrud.singleton_mem hc0M))
  obtain ⟨θ, hωθ, hθCard, hBigθ⟩ := exists_big_cardinal_gt hM hBigM
  let H := rankSlice M θ
  have hHM : H ∈ M := hzf.pfa_rSlice_mem hθCard.1
  have hHtr : H.IsTransitive := rankSlice_isTransitive htr θ
  have hBigSub : Big ⊆ H := hHtr Big hBigθ
  have hAsub : A ⊆ H := fun _ h ↦ hBigSub (by simp [Big, h])
  have hκSubH : κ.toZFSet ⊆ H := fun _ h ↦ hAsub (hκSubA h)
  have hPκSubH : Pκ ⊆ H := fun _ h ↦ hBigSub (by simp [Big, h])
  have hPPκSubH : PPκ ⊆ H := fun _ h ↦ hBigSub (by simp [Big, h])
  have hQSubH : QUnion ⊆ H := fun _ h ↦ hBigSub (by simp [Big, h])
  have hNSSubH : NS1Union ⊆ H := fun _ h ↦ hBigSub (by simp [Big, h])
  have hFinNSSubH : M.finSubsetsM NS1Union ⊆ H := fun _ h ↦ hBigSub (by simp [Big, h])
  have hRanPDSubH : ZFSet.pfaRn projDenseMap ⊆ H := fun _ h ↦ hBigSub (by simp [Big, h])
  have hωSubH : Ordinal.omega0.toZFSet ⊆ H := fun _ h ↦ hBigSub (by simp [Big, h])
  have h0H : (∅ : ZFSet.{u}) ∈ H := hBigSub (by simp [Big])
  have hc0H : ZFSet.checkName ∅ ∅ ∈ H := hBigSub (by simp [Big])
  have hPairCl : ∀ a ∈ H, ∀ b ∈ H, ZFSet.pair a b ∈ H := fun _ ha _ hb ↦
    pair_mem_rankSlice_of_card hzf hωθ hθCard ha hb
  have hInsCl : ∀ a ∈ H, ∀ b ∈ H, insert a b ∈ H := fun _ ha _ hb ↦
    insert_mem_rankSlice_of_card hzf hωθ hθCard ha hb
  have hResCl : ∀ a ∈ H, ∀ b ∈ H, ZFSet.zfRestrict a b ∈ H := fun a ha b hb ↦
    mem_rankSlice_of_subset (hzf.zfRestrict_mem (htr.mem_of_mem hHM ha) (htr.mem_of_mem hHM hb))
      (fun _ hw ↦ (ZFSet.mem_zfRestrict_iff.mp hw).1) ha
  -- Build binary operation graphs on H × H → H
  obtain ⟨pairMap, hpairM, hpairFunc, hpairSpec⟩ :=
    exists_binOp_graph hzf hHM (uDef_isPair.toModelDef htr) hPairCl
  obtain ⟨insMap, hinsM, hinsFunc, hinsSpec⟩ :=
    exists_binOp_graph hzf hHM (uDef_isInsert.toModelDef htr) hInsCl
  obtain ⟨resMap, hresM, hresFunc, hresSpec⟩ :=
    exists_binOp_graph hzf hHM (uDef_isRestrict.toModelDef htr) hResCl
  -- Chain domRanOp + 14 single-valued maps into one countable-valued unary operator `Fop`
  have hHHM := hrud.prod_mem hHM hHM
  have hHHSub := prod_subset_of_pair_closed (fun _ h ↦ h) (fun _ h ↦ h) hPairCl
  obtain ⟨op0, hop0M, hop0F, hop0C, hDomRan⟩ :=
    domRanOp_spec hM hFM hκOrd hF hHM hHtr hPκSubH
  obtain ⟨op1, hop1M, hop1F, hop1C, hs1, hInsOp⟩ :=
    opAddFunc hM hHM hop0M hop0F hop0C hHHM hHHSub (fun _ h ↦ h) hinsM hinsFunc
  obtain ⟨op2, hop2M, hop2F, hop2C, hs2, hResOp⟩ :=
    opAddFunc hM hHM hop1M hop1F hop1C hHHM hHHSub (fun _ h ↦ h) hresM hresFunc
  obtain ⟨op3, hop3M, hop3F, hop3C, hs3, hWOp⟩ :=
    opAddFunc hM hHM hop2M hop2F hop2C
      (hrud.prod_mem (hrud.prod_mem hκM hFinNSM) hωM)
      (prod_subset_of_pair_closed (prod_subset_of_pair_closed hκSubH hFinNSSubH hPairCl)
        hωSubH hPairCl)
      (insert_empty_subset h0H hNSSubH) hwM hwFunc
  obtain ⟨op4, hop4M, hop4F, hop4C, hs4, hDecOp⟩ :=
    opAddFunc hM hHM hop3M hop3F hop3C
      (hrud.prod_mem (hrud.prod_mem hκM hNSM) hPκM)
      (prod_subset_of_pair_closed (prod_subset_of_pair_closed hκSubH hNSSubH hPairCl)
        hPκSubH hPairCl)
      (insert_empty_subset h0H hQSubH) hdecM hdecFunc
  obtain ⟨op5, hop5M, hop5F, hop5C, hs5, hWitOp⟩ :=
    opAddFunc hM hHM hop4M hop4F hop4C
      (hrud.prod_mem (hrud.prod_mem (hrud.prod_mem hκM hPPκM) hQM) hPκM)
      (prod_subset_of_pair_closed
        (prod_subset_of_pair_closed (prod_subset_of_pair_closed hκSubH hPPκSubH hPairCl)
          hQSubH hPairCl) hPκSubH hPairCl)
      (insert_empty_subset h0H hPκSubH) hwitM hwitFunc
  obtain ⟨op6, hop6M, hop6F, hop6C, hs6, hLimOp⟩ :=
    opAddFunc hM hHM hop5M hop5F hop5C
      (hrud.prod_mem (hrud.prod_mem (hrud.prod_mem (hrud.prod_mem hAM hAM) hPκM) hPPκM) hPκM)
      (prod_subset_of_pair_closed
        (prod_subset_of_pair_closed
          (prod_subset_of_pair_closed (prod_subset_of_pair_closed hAsub hAsub hPairCl)
            hPκSubH hPairCl) hPPκSubH hPairCl) hPκSubH hPairCl)
      (insert_empty_subset h0H hPκSubH) hlimM hlimFunc
  obtain ⟨op7, hop7M, hop7F, hop7C, hs7, hCsPOp⟩ :=
    opAddFunc hM hHM hop6M hop6F hop6C hAM hAsub hPPκSubH hcsPM hcsPFunc
  obtain ⟨op8, hop8M, hop8F, hop8C, hs8, hSUOp⟩ :=
    opAddFunc hM hHM hop7M hop7F hop7C hAM hAsub hAsub hsUM hsUFunc
  obtain ⟨op9, hop9M, hop9F, hop9C, hs9, hSuccOp⟩ :=
    opAddFunc hM hHM hop8M hop8F hop8C hκM hκSubH hAsub hsuccM hsuccFunc
  obtain ⟨op10, hop10M, hop10F, hop10C, hs10, hPDOp⟩ :=
    opAddFunc hM hHM hop9M hop9F hop9C
      (hrud.prod_mem hκM hPPκM) (prod_subset_of_pair_closed hκSubH hPPκSubH hPairCl)
      hRanPDSubH hprojDM hprojDFunc
  obtain ⟨op11, hop11M, hop11F, hop11C, hs11, hDecOOp⟩ :=
    opAddFunc hM hHM hop10M hop10F hop10C
      (hrud.prod_mem hκM hNSM) (prod_subset_of_pair_closed hκSubH hNSSubH hPairCl)
      hPPκSubH hdecOM hdecOFunc
  obtain ⟨op12, hop12M, hop12F, hop12C, hs12, hPWOp⟩ :=
    opAddFunc hM hHM hop11M hop11F hop11C
      (hrud.prod_mem (hrud.prod_mem hκM hPPκM) hQM)
      (prod_subset_of_pair_closed (prod_subset_of_pair_closed hκSubH hPPκSubH hPairCl)
        hQSubH hPairCl) hPPκSubH hprojWM hprojWFunc
  obtain ⟨Fop, hFopM, hFopF, hFopC, hs13, hLPOp⟩ :=
    opAddFunc hM hHM hop12M hop12F hop12C
      (hrud.prod_mem (hrud.prod_mem (hrud.prod_mem hAM hAM) hPκM) hPPκM)
      (prod_subset_of_pair_closed
        (prod_subset_of_pair_closed (prod_subset_of_pair_closed hAsub hAsub hPairCl)
          hPκSubH hPairCl) hPPκSubH hPairCl)
      hPPκSubH hlimPM hlimPFunc
  refine ⟨hDotMap, hhDotM, H, hHM, hHtr, hPκSubH, hPPκSubH,
    fun α hα ↦ pfa_pairR_mem htr
      (htr.mem_of_mem hhDotM (pair_zfApp_mem_of_isFunc hhDotFunc hα)),
    hhDotSpec, fun β hβ ↦ ?_⟩
  let Y₀ : ZFSet.{u} := (({β} ∪ {∅}) ∪ {ZFSet.checkName ∅ ∅}) ∪ Ordinal.omega0.toZFSet
  have hβM : β ∈ M := htr.mem_of_mem hAM hβ
  have hY₀M : Y₀ ∈ M :=
    hrud.union_mem (hrud.union_mem (hrud.union_mem (hrud.singleton_mem hβM)
      (hrud.singleton_mem hrud.empty_mem)) (hrud.singleton_mem hc0M)) hωM
  have hY₀Sub : Y₀ ⊆ H := fun z hz ↦ by
    simp only [Y₀, ZFSet.mem_union, ZFSet.mem_singleton] at hz
    rcases hz with ((rfl | rfl) | rfl) | hω
    · exact hAsub hβ
    · exact h0H
    · exact hc0H
    · exact hωSubH hω
  have hY₀Cnt : M.IsModelCountable Y₀ :=
    hM.pfa_countable_union
      (hM.pfa_countable_union
        (hM.pfa_countable_union (hM.isModelCountable_singleton hβM)
          (hM.isModelCountable_singleton hrud.empty_mem))
        (hM.isModelCountable_singleton hc0M))
      hM.isModelCountable_omega0
  obtain ⟨hCM, hCclub⟩ :=
    hM.isModelClub_closed_under_family hHM hY₀M hY₀Sub hY₀Cnt hFopM hFopF hFopC hpairM hpairFunc
  refine ⟨_, hCM, hCclub, fun X hXC ↦ ?_⟩
  obtain ⟨hXPH, hXcnt, hY₀X, hFcl, hGcl⟩ := ZFSet.mem_sep.mp hXC
  obtain ⟨hXSubH, hXM⟩ := mem_powersetM_iff.mp hXPH
  have hFapp : ∀ a ∈ X, ZFSet.zfApp Fop a ⊆ X := fun a haX ↦
    hFcl a haX _ (pair_zfApp_mem_of_isFunc hFopF (hXSubH haX))
  have hPairX : ∀ a ∈ X, ∀ b ∈ X, ZFSet.pair a b ∈ X := fun a haX b hbX ↦
    hGcl a haX b hbX _ (hpairSpec a (hXSubH haX) b (hXSubH hbX)).1
  have h0X : (∅ : ZFSet.{u}) ∈ X := hY₀X (by simp [Y₀])
  have hc0X : ZFSet.checkName ∅ ∅ ∈ X := hY₀X (by simp [Y₀])
  have hnX : ∀ n : ℕ, (n : Ordinal.{u}).toZFSet ∈ X := fun n ↦
    hY₀X (ZFSet.mem_union.mpr (.inr
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n))))
  have hInsX : ∀ a ∈ X, ∀ b ∈ X, insert a b ∈ X := fun a haX b hbX ↦ by
    have hpX := hPairX a haX b hbX
    have hpH := hXSubH hpX
    have heq := (hinsSpec a (hXSubH haX) b (hXSubH hbX)).2
    rw [← heq]
    exact hFapp _ hpX (hs13 _ hpH (hs12 _ hpH (hs11 _ hpH (hs10 _ hpH (hs9 _ hpH
      (hs8 _ hpH (hs7 _ hpH (hs6 _ hpH (hs5 _ hpH (hs4 _ hpH (hs3 _ hpH (hs2 _ hpH
        (hInsOp _ (ZFSet.pair_mem_prod.mpr ⟨hXSubH haX, hXSubH hbX⟩))))))))))))))
  have hResX : ∀ a ∈ X, ∀ b ∈ X, ZFSet.zfRestrict a b ∈ X := fun a haX b hbX ↦ by
    have hpX := hPairX a haX b hbX
    have hpH := hXSubH hpX
    have heq := (hresSpec a (hXSubH haX) b (hXSubH hbX)).2
    rw [← heq]
    exact hFapp _ hpX (hs13 _ hpH (hs12 _ hpH (hs11 _ hpH (hs10 _ hpH (hs9 _ hpH
      (hs8 _ hpH (hs7 _ hpH (hs6 _ hpH (hs5 _ hpH (hs4 _ hpH (hs3 _ hpH
        (hResOp _ (ZFSet.pair_mem_prod.mpr ⟨hXSubH haX, hXSubH hbX⟩)))))))))))))
  have hDensePP : ∀ γ ∈ A, ∀ D ∈ X,
      IsModelDenseSubset (csPoset F γ) (csLe F γ) D → D ∈ PPκ := fun γ hγ D hDX hD ↦
    mem_powersetM_iff.mpr
      ⟨fun _ hx ↦ hPsubκ γ hγ (hD.1 hx), htr.mem_of_mem hXM hDX⟩
  have hα1A : ∀ α ∈ κ.toZFSet, insert α α ∈ A := fun α hακ ↦ by
    obtain ⟨δ, hδκ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hακ
    rw [← Ordinal.toZFSet_add_one]
    by_cases h : δ + 1 < κ
    · exact ZFSet.mem_insert_iff.mpr (.inr (Ordinal.toZFSet_mem_toZFSet_iff.mpr h))
    · have hle : δ + 1 ≤ κ := by
        rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt hδκ
      rw [le_antisymm hle (le_of_not_gt h)]
      exact hκA
  refine ⟨hY₀X (by simp [Y₀]), isIterClosed_iff.mpr ⟨hXcnt, h0X, hc0X, hnX, hInsX,
    ?_, ?_, ?_, hResX, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- pfaDm p ⊆ X ∧ pfaRn p ⊆ X
    intro p hpX hpPκ
    have hpH := hXSubH hpX
    have hsub : ZFSet.zfApp op0 p ⊆ X := fun _ hz ↦ hFapp p hpX
      (hs13 _ hpH (hs12 _ hpH (hs11 _ hpH (hs10 _ hpH (hs9 _ hpH (hs8 _ hpH (hs7 _ hpH
        (hs6 _ hpH (hs5 _ hpH (hs4 _ hpH (hs3 _ hpH (hs2 _ hpH (hs1 _ hpH hz)))))))))))))
    exact ⟨fun _ hz ↦ hsub ((hDomRan p hpPκ).1 hz), fun _ hz ↦ hsub ((hDomRan p hpPκ).2 hz)⟩
  · -- sUnion γ ∈ X ∧ csPoset F γ ∈ X
    intro γ hγX hγA
    have hγH := hXSubH hγX
    refine ⟨?_, ?_⟩
    · rw [← hsUSpec γ hγA]
      exact hFapp γ hγX (hs13 _ hγH (hs12 _ hγH (hs11 _ hγH (hs10 _ hγH (hs9 _ hγH
        (hSUOp γ hγA))))))
    · rw [← hcsPSpec γ hγA]
      exact hFapp γ hγX (hs13 _ hγH (hs12 _ hγH (hs11 _ hγH (hs10 _ hγH (hs9 _ hγH
        (hs8 _ hγH (hCsPOp γ hγA)))))))
  · -- insert α α ∈ X
    intro α hαX hακ
    exact hInsX α hαX α hαX
  · -- wDotMap closure + inBaseNames
    intro α hαX hακ t ht n hex
    have htX : t ∈ X := finSubsetsM_inter_subset_of_closed hzf h0X hInsX ht
    have htNS : t ∈ M.finSubsetsM NS1Union := by
      obtain ⟨htM, htSub, m, f, hfM, hf⟩ := mem_finSubsetsM_iff.mp ht
      exact mem_finSubsetsM_iff.mpr ⟨htM, fun z hz ↦
        hNSSub α hακ (mem_inBaseNames_iff.mp (ZFSet.mem_inter.mp (htSub hz)).2).1, m, f, hfM, hf⟩
    have hnω : (n : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)
    have hkeyX := hPairX _ (hPairX α hαX t htX) _ (hnX n)
    have hkeyH := hXSubH hkeyX
    have hkeyDom := ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hακ, htNS⟩, hnω⟩
    obtain ⟨hwNS, hwFor⟩ := hwSpec α hακ t htNS n hex
    let w := ZFSet.zfApp wDotMap (ZFSet.pair (ZFSet.pair α t) (n : Ordinal.{u}).toZFSet)
    have hwX : w ∈ X := hFapp _ hkeyX (hs13 _ hkeyH (hs12 _ hkeyH (hs11 _ hkeyH (hs10 _ hkeyH
      (hs9 _ hkeyH (hs8 _ hkeyH (hs7 _ hkeyH (hs6 _ hkeyH (hs5 _ hkeyH (hs4 _ hkeyH
        (hWOp _ hkeyDom)))))))))))
    have hαA := hκSubA hακ
    obtain ⟨hPαM, hleαM, hQαM, _⟩ := hF.stage_mem hαA
    have htM : t ∈ M := htr.mem_of_mem hXM htX
    have hsM : t.prod {∅} ∈ M := hrud.prod_mem htM (hrud.singleton_mem hrud.empty_mem)
    have hcNM : ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet ∈ M :=
      hzf.pfa_check_mem hrud.empty_mem (htr.mem_of_mem hωM hnω)
    have hhαM : ZFSet.zfApp hDotMap α ∈ M :=
      pfa_pairR_mem htr (htr.mem_of_mem hhDotM (pair_zfApp_mem_of_isFunc hhDotFunc hακ))
    have hwInB : PfaForces M (csPoset F α) (csLe F α) ∅ fInBase0
        ![ZFSet.checkName ∅ (csStageQ F α), w] default :=
      hM.forces_fInBase_of_fAppValEq (hPos α hαA).1 hPαM hleαM hQαM hsM hcNM hhαM
        (htr.mem_of_mem hXM hwX) hwFor
    exact ⟨w, ZFSet.mem_inter.mpr ⟨hwX, mem_inBaseNames_iff.mpr ⟨hwNS, hwInB⟩⟩, hwFor⟩
  · -- projDenseName
    intro α hαX hακ D hDX hD
    have hDPP := hDensePP (insert α α) (hα1A α hακ) D hDX hD
    have hkeyX := hPairX α hαX D hDX
    have hkeyH := hXSubH hkeyX
    rw [← hprojDSpec α hακ D hDPP]
    exact hFapp _ hkeyX (hs13 _ hkeyH (hs12 _ hkeyH (hs11 _ hkeyH
      (hPDOp _ (ZFSet.pair_mem_prod.mpr ⟨hακ, hDPP⟩)))))
  · -- decideOrdDense
    intro α hαX hακ τ hτ
    obtain ⟨hτX, hτB⟩ := ZFSet.mem_inter.mp hτ
    have hτNS : τ ∈ NS1Union := hNSSub α hακ (mem_inBaseNames_iff.mp hτB).1
    have hkeyX := hPairX α hαX τ hτX
    have hkeyH := hXSubH hkeyX
    rw [← hdecOSpec α hακ τ hτNS]
    exact hFapp _ hkeyX (hs13 _ hkeyH (hs12 _ hkeyH
      (hDecOOp _ (ZFSet.pair_mem_prod.mpr ⟨hακ, hτNS⟩))))
  · -- decWitMap
    intro α hαX hακ τ hτ s hs hex
    obtain ⟨hτX, hτB⟩ := ZFSet.mem_inter.mp hτ
    obtain ⟨hsX, hsP⟩ := ZFSet.mem_inter.mp hs
    have hτNS : τ ∈ NS1Union := hNSSub α hακ (mem_inBaseNames_iff.mp hτB).1
    have hkeyX := hPairX _ (hPairX α hαX τ hτX) s hsX
    have hkeyH := hXSubH hkeyX
    have hkeyDom := ZFSet.pair_mem_prod.mpr
      ⟨ZFSet.pair_mem_prod.mpr ⟨hακ, hτNS⟩, hPsubκ α (hκSubA hακ) hsP⟩
    obtain ⟨haQ, haEq⟩ := hdecSpec α hακ τ hτNS s hsP hex
    exact ⟨_, ZFSet.mem_inter.mpr ⟨hFapp _ hkeyX (hs13 _ hkeyH (hs12 _ hkeyH (hs11 _ hkeyH
      (hs10 _ hkeyH (hs9 _ hkeyH (hs8 _ hkeyH (hs7 _ hkeyH (hs6 _ hkeyH (hs5 _ hkeyH
        (hDecOp _ hkeyDom)))))))))), haQ⟩, haEq⟩
  · -- projWitDense
    intro α hαX hακ D hDX hD a ha
    obtain ⟨haX, haQ⟩ := ZFSet.mem_inter.mp ha
    have hDPP := hDensePP (insert α α) (hα1A α hακ) D hDX hD
    have haQU := hQSub α (hκSubA hακ) haQ
    have hkeyX := hPairX _ (hPairX α hαX D hDX) a haX
    have hkeyH := hXSubH hkeyX
    rw [← hprojWSpec α hακ D hDPP a haQU]
    exact hFapp _ hkeyX (hs13 _ hkeyH
      (hPWOp _ (ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hακ, hDPP⟩, haQU⟩)))
  · -- witMemMap
    intro α hαX hακ D hDX hD a ha s hs hex
    obtain ⟨haX, haQ⟩ := ZFSet.mem_inter.mp ha
    obtain ⟨hsX, hsP⟩ := ZFSet.mem_inter.mp hs
    have hDPP := hDensePP (insert α α) (hα1A α hακ) D hDX hD
    have haQU := hQSub α (hκSubA hακ) haQ
    have hkeyX := hPairX _ (hPairX _ (hPairX α hαX D hDX) a haX) s hsX
    have hkeyH := hXSubH hkeyX
    have hkeyDom := ZFSet.pair_mem_prod.mpr
      ⟨ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hακ, hDPP⟩, haQU⟩,
        hPsubκ α (hκSubA hακ) hsP⟩
    obtain ⟨hdD, hdR, hdF⟩ := hwitSpec α hακ D hDPP a haQU s hsP hex
    exact ⟨_, ZFSet.mem_inter.mpr ⟨hFapp _ hkeyX (hs13 _ hkeyH (hs12 _ hkeyH (hs11 _ hkeyH
      (hs10 _ hkeyH (hs9 _ hkeyH (hs8 _ hkeyH (hs7 _ hkeyH (hs6 _ hkeyH
        (hWitOp _ hkeyDom))))))))), hdD⟩, hdR, hdF⟩
  · -- limProjDense
    intro α hαX hαA β' hβ'X hβ'A p hp D hDX hD
    obtain ⟨hpX, hpP⟩ := ZFSet.mem_inter.mp hp
    have hDPP := hDensePP β' hβ'A D hDX hD
    have hpPκ := hPsubκ β' hβ'A hpP
    have hkeyX := hPairX _ (hPairX _ (hPairX α hαX β' hβ'X) p hpX) D hDX
    rw [← hlimPSpec α hαA β' hβ'A p hpPκ D hDPP]
    exact hFapp _ hkeyX (hLPOp _ (ZFSet.pair_mem_prod.mpr
      ⟨ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hαA, hβ'A⟩, hpPκ⟩, hDPP⟩))
  · -- limWitMap
    intro α hαX hαA β' hβ'X hβ'A p hp D hDX hD s hs hex
    obtain ⟨hpX, hpP⟩ := ZFSet.mem_inter.mp hp
    obtain ⟨hsX, hsP⟩ := ZFSet.mem_inter.mp hs
    have hDPP := hDensePP β' hβ'A D hDX hD
    have hpPκ := hPsubκ β' hβ'A hpP
    have hsPκ := hPsubκ α hαA hsP
    have hkeyX := hPairX _ (hPairX _ (hPairX _ (hPairX α hαX β' hβ'X) p hpX) D hDX) s hsX
    have hkeyH := hXSubH hkeyX
    have hkeyDom := ZFSet.pair_mem_prod.mpr
      ⟨ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨hαA, hβ'A⟩, hpPκ⟩, hDPP⟩, hsPκ⟩
    obtain ⟨hdD, hdP, hdR⟩ := hlimSpec α hαA β' hβ'A p hpPκ D hDPP s hsPκ hex
    exact ⟨_, ZFSet.mem_inter.mpr ⟨hFapp _ hkeyX (hs13 _ hkeyH (hs12 _ hkeyH (hs11 _ hkeyH
      (hs10 _ hkeyH (hs9 _ hkeyH (hs8 _ hkeyH (hs7 _ hkeyH (hLimOp _ hkeyDom)))))))), hdD⟩,
      hdP, hdR⟩

end IterClub

end ZFClass
