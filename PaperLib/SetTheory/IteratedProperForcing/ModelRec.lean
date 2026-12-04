module

public import PaperLib.SetTheory.IteratedProperForcing.ModelZFC

/-!
# Internal $\omega$-Iteration, Well-Founded Recursion, and Mostowski Collapse

Internal recursion and collapse theorems (under standard Lean axioms) for arbitrary transitive
$\mathrm{ZF}$ and $\mathrm{ZFC}$ model classes `M : ZFClass.{u}` (without assuming `M` contains
all ambient ordinals):

- `ZFClass.IsZFModel.exists_nat_rec`: internal $\omega$-iteration along definable steps.
- `ZFClass.IsZFModel.trcl_mem`, `ZFClass.IsZFModel.belowRel_mem`: transitive closure and
  transitive predecessor closure inside `M`.
- `ZFClass.IsModelWellFounded`, `ZFClass.IsZFModel.exists_wfRec`: internal well-founded
  recursion along any internally well-founded relation `(A, E) ∈ M`.
- `ZFClass.IsZFModel.wellFounded_of_isModelWellFounded`,
  `ZFClass.IsZFCModel.isModelWellFounded_of_no_desc_seq`: equivalence with true well-foundedness
  and countable dependent-choice criterion in `M.IsZFCModel`.
- `ZFClass.IsZFModel.exists_mostowski_collapse`, `ZFClass.IsZFModel.pfa_ord_relIso`:
  internal Mostowski collapse and ordinal collapse inside `M`.
- `ZFClass.IsZFModel.pfa_rank_mem`, `ZFClass.IsZFModel.pfa_rSlice_mem`,
  `ZFClass.IsZFModel.pfa_check_mem`: von Neumann rank, rank slice $V_\alpha^M$, and canonical
  check names inside `M`.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Ordinal

namespace ZFClass

/-! ### 4. Internal $\omega$-Iteration and Well-Founded Recursion -/

section InternalRecursion

/-- **Internal $\omega$-Iteration** in any transitive $\mathrm{ZF}$-model `M`: given `x₀ ∈ M`
and a definable functional step relation `S`, there exists a unique function `F ∈ M` with domain
`ω.toZFSet` satisfying `F(0) = x₀` and `S (F(n)) (F(n + 1))` for every `n : ℕ`. -/
theorem IsZFModel.exists_nat_rec {M : ZFClass.{u}} (hM : M.IsZFModel)
    {x₀ : ZFSet.{u}} (hx₀ : x₀ ∈ M) {S : M → M → Prop}
    (hS : ModelDef M 2 (fun xs ↦ S (xs 0) (xs 1)))
    (huniq : ∀ x : M, ∃! y : M, S x y) :
    ∃ F ∈ M, ZFSet.IsZFPartialFunc F ∧ ZFSet.pfaDm F = Ordinal.omega0.toZFSet ∧
      ZFSet.pair (0 : Ordinal.{u}).toZFSet x₀ ∈ F ∧
      ∀ n : ℕ, ∀ u v : M,
        ZFSet.pair (n : Ordinal.{u}).toZFSet u.1 ∈ F →
        ZFSet.pair ((n + 1 : ℕ) : Ordinal.{u}).toZFSet v.1 ∈ F → S u v := by
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  have hω : Ordinal.omega0.toZFSet ∈ M := hM.pfa_omega0_mem
  have h0M : (0 : Ordinal.{u}).toZFSet ∈ M := hrud.natCast_toZFSet_mem 0
  let isFinRec : M → M → Prop := fun m g ↦
    m.1 ∈ Ordinal.omega0.toZFSet ∧
    ZFSet.IsZFPartialFunc g.1 ∧
    ZFSet.pfaDm g.1 = insert m.1 m.1 ∧
    ZFSet.pair (0 : Ordinal.{u}).toZFSet x₀ ∈ g.1 ∧
    ∀ k u v s : M, k.1 ∈ m.1 → s.1 = insert k.1 k.1 →
      ZFSet.pair k.1 u.1 ∈ g.1 → ZFSet.pair s.1 v.1 ∈ g.1 → S u v
  have hdefFin : ModelDef M 2 (fun xs ↦ isFinRec (xs 0) (xs 1)) := by
    have hdomIns : ModelDef M 2 (fun xs ↦ ZFSet.pfaDm (xs 1).1 = insert (xs 0).1 (xs 0).1) :=
      ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨fun h ↦ ⟨⟨_, hrud.insert_mem (xs 0).2 (xs 0).2⟩, rfl, h.symm⟩,
          fun ⟨_, h1, h2⟩ ↦ h2.symm.trans h1⟩) <|
        ModelDef.ex (((uDef_isInsert.toModelDef htr).relabel ![1, 1, 0]).and
          ((uDef_isDom.toModelDef htr).relabel ![2, 0]))
    have hbase : ModelDef M 2 (fun xs ↦ ZFSet.pair (0 : Ordinal.{u}).toZFSet x₀ ∈ (xs 1).1) :=
      ModelDef.congr (fun xs ↦ by
        simp only [Matrix.cons_val_zero, Matrix.cons_val]
        exact ⟨fun h ↦ ⟨⟨_, hrud.pair_mem h0M hx₀⟩, h, rfl⟩,
          fun ⟨w, h1, h2⟩ ↦ by
            have e : w.1 = ZFSet.pair (0 : Ordinal.{u}).toZFSet x₀ := congrArg Subtype.val h2
            exact e ▸ h1⟩) <|
        ModelDef.ex ((ModelDef.of_mem 0 2).and
          (ModelDef.of_const_eq 0 ⟨_, hrud.pair_mem h0M hx₀⟩))
    have hstep : ModelDef M 2 (fun xs ↦ ∀ k u v s : M, k.1 ∈ (xs 0).1 → s.1 = insert k.1 k.1 →
        ZFSet.pair k.1 u.1 ∈ (xs 1).1 → ZFSet.pair s.1 v.1 ∈ (xs 1).1 → S u v) :=
      ModelDef.congr (fun xs ↦ by simp [Function.comp_apply]) <|
        ModelDef.all (ModelDef.all (ModelDef.all (ModelDef.all
          ((ModelDef.of_mem 3 4).imp (((uDef_isInsert.toModelDef htr).relabel ![3, 3, 0]).imp
            (((uDef_pairMem.toModelDef htr).relabel ![3, 2, 5]).imp
              (((uDef_pairMem.toModelDef htr).relabel ![0, 1, 5]).imp
                (hS.relabel ![2, 1]))))))))
    exact (ModelDef.of_mem_const 0 ⟨_, hω⟩).and
      (((uDef_isPartialFunc.toModelDef htr).relabel ![1]).and
        (hdomIns.and (hbase.and hstep)))
  have hagree : ∀ (n : ℕ) (g₁ g₂ : M),
      isFinRec ⟨_, hrud.natCast_toZFSet_mem n⟩ g₁ →
      isFinRec ⟨_, hrud.natCast_toZFSet_mem n⟩ g₂ → g₁ = g₂ := by
    intro n g₁ g₂ h1 h2
    have hval : ∀ k ≤ n, ZFSet.zfApp g₁.1 (k : Ordinal.{u}).toZFSet =
        ZFSet.zfApp g₂.1 (k : Ordinal.{u}).toZFSet := by
      intro k hk
      induction k with
      | zero =>
        simp only [Nat.cast_zero]
        rw [ZFSet.zfApp_eq_of_pair_mem h1.2.1 h1.2.2.2.1,
          ZFSet.zfApp_eq_of_pair_mem h2.2.1 h2.2.2.2.1]
      | succ m ih =>
        have hmn : m < n := hk
        have hm1 : (m : Ordinal.{u}).toZFSet ∈ ZFSet.pfaDm g₁.1 := by
          rw [h1.2.2.1, ← Ordinal.toZFSet_add_one, Ordinal.toZFSet_mem_toZFSet_iff]
          exact_mod_cast Nat.lt_succ_of_lt hmn
        have hm2 : (m : Ordinal.{u}).toZFSet ∈ ZFSet.pfaDm g₂.1 := by
          rw [h2.2.2.1, ← Ordinal.toZFSet_add_one, Ordinal.toZFSet_mem_toZFSet_iff]
          exact_mod_cast Nat.lt_succ_of_lt hmn
        have hs1 : ((m + 1 : ℕ) : Ordinal.{u}).toZFSet ∈ ZFSet.pfaDm g₁.1 := by
          rw [h1.2.2.1, ← Ordinal.toZFSet_add_one, Ordinal.toZFSet_mem_toZFSet_iff]
          exact_mod_cast Nat.lt_succ_of_le hk
        have hs2 : ((m + 1 : ℕ) : Ordinal.{u}).toZFSet ∈ ZFSet.pfaDm g₂.1 := by
          rw [h2.2.2.1, ← Ordinal.toZFSet_add_one, Ordinal.toZFSet_mem_toZFSet_iff]
          exact_mod_cast Nat.lt_succ_of_le hk
        have hpm1 := ZFSet.pair_zfApp_mem hm1
        have hpm2 := ZFSet.pair_zfApp_mem hm2
        have hps1 := ZFSet.pair_zfApp_mem hs1
        have hps2 := ZFSet.pair_zfApp_mem hs2
        have hmIn : (m : Ordinal.{u}).toZFSet ∈ (n : Ordinal.{u}).toZFSet :=
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (by exact_mod_cast hmn)
        have hIns : ((m + 1 : ℕ) : Ordinal.{u}).toZFSet =
            insert (m : Ordinal.{u}).toZFSet (m : Ordinal.{u}).toZFSet := by
          rw [Nat.cast_add_one, Ordinal.toZFSet_add_one]
        have hS1 := h1.2.2.2.2 ⟨_, hrud.natCast_toZFSet_mem m⟩
          ⟨_, hM.zfApp_mem g₁.2⟩ ⟨_, hM.zfApp_mem g₁.2⟩
          ⟨_, hrud.natCast_toZFSet_mem (m + 1)⟩ hmIn hIns hpm1 hps1
        have hS2 := h2.2.2.2.2 ⟨_, hrud.natCast_toZFSet_mem m⟩
          ⟨_, hM.zfApp_mem g₂.2⟩ ⟨_, hM.zfApp_mem g₂.2⟩
          ⟨_, hrud.natCast_toZFSet_mem (m + 1)⟩ hmIn hIns hpm2 hps2
        have huEq : (⟨ZFSet.zfApp g₁.1 (m : Ordinal.{u}).toZFSet, hM.zfApp_mem g₁.2⟩ : M) =
            ⟨ZFSet.zfApp g₂.1 (m : Ordinal.{u}).toZFSet, hM.zfApp_mem g₂.2⟩ :=
          Subtype.ext (ih (Nat.le_of_succ_le hk))
        rw [← huEq] at hS2
        exact congrArg Subtype.val ((huniq _).unique hS1 hS2)
    refine Subtype.ext (ZFSet.ext fun p ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩)
    · obtain ⟨a, b, rfl⟩ := h1.2.1.1 p hp
      have ha1 : a ∈ insert (n : Ordinal.{u}).toZFSet (n : Ordinal.{u}).toZFSet :=
        h1.2.2.1 ▸ ZFSet.pfa_mem_dom_i.mpr ⟨b, hp⟩
      rw [← Ordinal.toZFSet_add_one] at ha1
      obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha1
      obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp (hα.trans (by
        rw [← Nat.cast_add_one]; exact Ordinal.natCast_lt_omega0 (n + 1)))
      have hk : k ≤ n := by
        have hlt : (k : Ordinal.{u}) < ((n + 1 : ℕ) : Ordinal.{u}) := by simpa using hα
        exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt)
      have hb : b = ZFSet.zfApp g₁.1 (k : Ordinal.{u}).toZFSet :=
        (ZFSet.zfApp_eq_of_pair_mem h1.2.1 hp).symm
      rw [hb, hval k hk]
      exact ZFSet.pair_zfApp_mem (h2.2.2.1.symm ▸ (by
        rw [← Ordinal.toZFSet_add_one]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hα))
    · obtain ⟨a, b, rfl⟩ := h2.2.1.1 p hp
      have ha2 : a ∈ insert (n : Ordinal.{u}).toZFSet (n : Ordinal.{u}).toZFSet :=
        h2.2.2.1 ▸ ZFSet.pfa_mem_dom_i.mpr ⟨b, hp⟩
      rw [← Ordinal.toZFSet_add_one] at ha2
      obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha2
      obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp (hα.trans (by
        rw [← Nat.cast_add_one]; exact Ordinal.natCast_lt_omega0 (n + 1)))
      have hk : k ≤ n := by
        have hlt : (k : Ordinal.{u}) < ((n + 1 : ℕ) : Ordinal.{u}) := by simpa using hα
        exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt)
      have hb : b = ZFSet.zfApp g₂.1 (k : Ordinal.{u}).toZFSet :=
        (ZFSet.zfApp_eq_of_pair_mem h2.2.1 hp).symm
      rw [hb, ← hval k hk]
      exact ZFSet.pair_zfApp_mem (h1.2.2.1.symm ▸ (by
        rw [← Ordinal.toZFSet_add_one]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hα))
  have hexFin : ∀ n : ℕ, ∃ g : M, isFinRec ⟨_, hrud.natCast_toZFSet_mem n⟩ g := by
    intro n; induction n with
    | zero =>
      refine ⟨⟨{ZFSet.pair (0 : Ordinal.{u}).toZFSet x₀},
        hrud.singleton_mem (hrud.pair_mem h0M hx₀)⟩,
        Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos,
        ⟨fun p hp ↦ ⟨_, _, ZFSet.mem_singleton.mp hp⟩, fun a b₁ b₂ h1 h2 ↦
          (ZFSet.pair_injective (ZFSet.mem_singleton.mp h1)).2.trans
            (ZFSet.pair_injective (ZFSet.mem_singleton.mp h2)).2.symm⟩,
        ZFSet.ext fun z ↦ by
          simp only [ZFSet.pfa_mem_dom_i, ZFSet.mem_singleton, ZFSet.mem_insert_iff,
            Nat.cast_zero, Ordinal.toZFSet_zero, ZFSet.notMem_empty, or_false]
          exact ⟨fun ⟨b, hEq⟩ ↦ (ZFSet.pair_injective hEq).1, fun h ↦ ⟨x₀, h ▸ rfl⟩⟩,
        ZFSet.mem_singleton.mpr rfl,
        fun k _ _ _ hk ↦ (ZFSet.notMem_empty k.1 (Ordinal.toZFSet_zero ▸ hk)).elim⟩
    | succ m ih =>
      obtain ⟨g, hg⟩ := ih
      have hmDom : (m : Ordinal.{u}).toZFSet ∈ ZFSet.pfaDm g.1 := by
        rw [hg.2.2.1]; exact ZFSet.mem_insert _ _
      let u : M := ⟨ZFSet.zfApp g.1 (m : Ordinal.{u}).toZFSet, hM.zfApp_mem g.2⟩
      obtain ⟨v, hSuv, _⟩ := huniq u
      let g' : ZFSet.{u} := insert (ZFSet.pair ((m + 1 : ℕ) : Ordinal.{u}).toZFSet v.1) g.1
      have hg'M : g' ∈ M :=
        hrud.insert_mem (hrud.pair_mem (hrud.natCast_toZFSet_mem (m + 1)) v.2) g.2
      have hnotDom : ((m + 1 : ℕ) : Ordinal.{u}).toZFSet ∉ ZFSet.pfaDm g.1 := by
        rw [hg.2.2.1, ← Ordinal.toZFSet_add_one, ← Nat.cast_add_one]
        exact ZFSet.mem_irrefl _
      have hpf' : ZFSet.IsZFPartialFunc g' := by
        refine ⟨fun p hp ↦ (ZFSet.mem_insert_iff.mp hp).elim (fun h ↦ ⟨_, _, h⟩) (hg.2.1.1 p),
          fun a b₁ b₂ h1 h2 ↦ ?_⟩
        rcases ZFSet.mem_insert_iff.mp h1 with e1 | m1 <;>
          rcases ZFSet.mem_insert_iff.mp h2 with e2 | m2
        · exact (ZFSet.pair_injective e1).2.trans (ZFSet.pair_injective e2).2.symm
        · exact (hnotDom ((ZFSet.pair_injective e1).1 ▸ ZFSet.pfa_mem_dom_i.mpr ⟨b₂, m2⟩)).elim
        · exact (hnotDom ((ZFSet.pair_injective e2).1 ▸ ZFSet.pfa_mem_dom_i.mpr ⟨b₁, m1⟩)).elim
        · exact hg.2.1.2 a b₁ b₂ m1 m2
      have hdom' : ZFSet.pfaDm g' =
          insert ((m + 1 : ℕ) : Ordinal.{u}).toZFSet ((m + 1 : ℕ) : Ordinal.{u}).toZFSet := by
        ext z; rw [ZFSet.pfa_mem_dom_i, ZFSet.mem_insert_iff]
        constructor
        · rintro ⟨b, hb⟩
          rcases ZFSet.mem_insert_iff.mp hb with hEq | hmg
          · exact .inl (ZFSet.pair_injective hEq).1
          · have hz := hg.2.2.1 ▸ ZFSet.pfa_mem_dom_i.mpr ⟨b, hmg⟩
            rw [← Ordinal.toZFSet_add_one, ← Nat.cast_add_one] at hz
            exact .inr hz
        · rintro (rfl | hz)
          · exact ⟨v.1, ZFSet.mem_insert _ _⟩
          · rw [Nat.cast_add_one, Ordinal.toZFSet_add_one, ← hg.2.2.1, ZFSet.pfa_mem_dom_i] at hz
            obtain ⟨b, hb⟩ := hz
            exact ⟨b, ZFSet.mem_insert_of_mem _ hb⟩
      refine ⟨⟨g', hg'M⟩, Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 (m + 1)),
        hpf', hdom', ZFSet.mem_insert_of_mem _ hg.2.2.2.1, fun k a b s hk hs hka hsb ↦ ?_⟩
      dsimp only at hk
      rw [Nat.cast_add_one, Ordinal.toZFSet_add_one, ZFSet.mem_insert_iff] at hk
      rcases hk with hkm | hkm
      · have hsEq : s.1 = ((m + 1 : ℕ) : Ordinal.{u}).toZFSet := by
          rw [hs, hkm, Nat.cast_add_one, Ordinal.toZFSet_add_one]
        have haEq : a = u := Subtype.ext <| by
          have hm1 : ZFSet.pair (m : Ordinal.{u}).toZFSet a.1 ∈ g.1 := by
            rcases ZFSet.mem_insert_iff.mp (hkm ▸ hka) with hEq | hmem
            · have hmEq := Ordinal.toZFSet_injective (ZFSet.pair_injective hEq).1
              have hlt : (m : Ordinal.{u}) < ((m + 1 : ℕ) : Ordinal.{u}) := by
                exact_mod_cast Nat.lt_succ_self m
              exact (hlt.ne hmEq).elim
            · exact hmem
          exact (ZFSet.zfApp_eq_of_pair_mem hg.2.1 hm1).symm
        have hbEq : b = v := Subtype.ext <| by
          rcases ZFSet.mem_insert_iff.mp (hsEq ▸ hsb) with hEq | hmem
          · exact (ZFSet.pair_injective hEq).2
          · exact (hnotDom (ZFSet.pfa_mem_dom_i.mpr ⟨b.1, hmem⟩)).elim
        rw [haEq, hbEq]; exact hSuv
      · have hka' : ZFSet.pair k.1 a.1 ∈ g.1 := by
          rcases ZFSet.mem_insert_iff.mp hka with hEq | hmem
          · have hlt : (m : Ordinal.{u}) + 1 < (m : Ordinal.{u}) := by
              rw [← Ordinal.toZFSet_mem_toZFSet_iff, ← Nat.cast_add_one,
                ← (ZFSet.pair_injective hEq).1]
              exact hkm
            exact ((lt_add_one (m : Ordinal.{u})).asymm hlt).elim
          · exact hmem
        have hsb' : ZFSet.pair s.1 b.1 ∈ g.1 := by
          rcases ZFSet.mem_insert_iff.mp hsb with hEq | hmem
          · obtain ⟨γ, hγm, hkEq⟩ := Ordinal.mem_toZFSet_iff.mp hkm
            have hsOrd : γ + 1 = (m : Ordinal.{u}) + 1 := Ordinal.toZFSet_injective <| by
              rw [Ordinal.toZFSet_add_one, hkEq, ← hs, ← Nat.cast_add_one]
              exact (ZFSet.pair_injective hEq).1
            have hγEq : γ = m := by
              obtain ⟨j, rfl⟩ := Ordinal.lt_omega0.mp (hγm.trans (Ordinal.natCast_lt_omega0 m))
              have hj : j = m := by simpa using hsOrd
              exact congrArg Nat.cast hj
            exact (hγm.ne hγEq).elim
          · exact hmem
        exact hg.2.2.2.2 k a b s hkm hs hka' hsb'
  have hdefP : ModelDef M 2 (fun xs ↦ ∃ g v : M, isFinRec (xs 0) g ∧
      ZFSet.pair (xs 0).1 v.1 ∈ g.1 ∧ (xs 1).1 = ZFSet.pair (xs 0).1 v.1) :=
    ModelDef.congr (fun xs ↦ by simp [Function.comp_apply]) <|
      ModelDef.ex (ModelDef.ex ((hdefFin.relabel ![2, 1]).and
        (((uDef_pairMem.toModelDef htr).relabel ![2, 0, 1]).and
          ((uDef_isPair.toModelDef htr).relabel ![2, 0, 3]))))
  have huniqP : ∀ x : M, x.1 ∈ Ordinal.omega0.toZFSet →
      ∃! p : M, ∃ g v : M, isFinRec x g ∧ ZFSet.pair x.1 v.1 ∈ g.1 ∧
        p.1 = ZFSet.pair x.1 v.1 := by
    intro x hx
    obtain ⟨α, hα, hxEq⟩ := Ordinal.mem_toZFSet_iff.mp hx
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
    have hxSub : x = ⟨_, hrud.natCast_toZFSet_mem n⟩ := Subtype.ext hxEq.symm
    obtain ⟨g, hg⟩ := hexFin n
    have hxDom : x.1 ∈ ZFSet.pfaDm g.1 := by
      rw [hg.2.2.1]; dsimp only; rw [hxEq]; exact ZFSet.mem_insert _ _
    let v : M := ⟨ZFSet.zfApp g.1 x.1, hM.zfApp_mem g.2⟩
    refine ⟨⟨ZFSet.pair x.1 v.1, hrud.pair_mem x.2 v.2⟩,
      ⟨g, v, hxSub ▸ hg, ZFSet.pair_zfApp_mem hxDom, rfl⟩, ?_⟩
    rintro p ⟨g', v', hg', hxv', hp⟩
    have hgEq : g' = g := hagree n g' g (hxSub ▸ hg') hg
    have hvEq : v'.1 = v.1 := hg.2.1.2 x.1 v'.1 v.1 (hgEq ▸ hxv') (ZFSet.pair_zfApp_mem hxDom)
    exact Subtype.ext (hp.trans (by rw [hvEq]))
  obtain ⟨F, hFM, hF⟩ := hdefP.replacement hM.satisfiesReplacement hω huniqP
  have hFmem : ∀ n : ℕ, ∀ v : ZFSet.{u}, ZFSet.pair (n : Ordinal.{u}).toZFSet v ∈ F ↔
      ∃ g : M, isFinRec ⟨_, hrud.natCast_toZFSet_mem n⟩ g ∧
        ZFSet.pair (n : Ordinal.{u}).toZFSet v ∈ g.1 := by
    intro n v
    rw [hF]
    constructor
    · rintro ⟨_, x, hx, g, v', hg, hxv', hEq⟩
      obtain ⟨hxEq, hvEq⟩ := ZFSet.pair_injective hEq
      have hxSub : x = ⟨_, hrud.natCast_toZFSet_mem n⟩ := Subtype.ext hxEq.symm
      exact ⟨g, hxSub ▸ hg, hxEq ▸ hvEq ▸ hxv'⟩
    · rintro ⟨g, hg, hnv⟩
      have hvM : v ∈ M := pfa_pairR_mem htr (htr.mem_of_mem g.2 hnv)
      exact ⟨hrud.pair_mem (hrud.natCast_toZFSet_mem n) hvM,
        ⟨_, hrud.natCast_toZFSet_mem n⟩,
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n),
        g, ⟨v, hvM⟩, hg, hnv, rfl⟩
  have hFpf : ZFSet.IsZFPartialFunc F := by
    refine ⟨fun p hp ↦ ?_, fun a b₁ b₂ h1 h2 ↦ ?_⟩
    · obtain ⟨_, x, _, _, v, _, _, hEq⟩ := (hF p).mp hp
      exact ⟨x.1, v.1, hEq⟩
    · obtain ⟨_, x, hx, g₁, v₁, hg₁, hxv₁, he1⟩ := (hF _).mp h1
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective he1
      obtain ⟨α, hα, hxEq⟩ := Ordinal.mem_toZFSet_iff.mp hx
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
      obtain ⟨g₂, hg₂, hnv₂⟩ := (hFmem n b₂).mp (hxEq ▸ h2)
      have hxSub : x = ⟨_, hrud.natCast_toZFSet_mem n⟩ := Subtype.ext hxEq.symm
      have hgEq : g₁ = g₂ := hagree n g₁ g₂ (hxSub ▸ hg₁) hg₂
      exact hg₂.2.1.2 (n : Ordinal.{u}).toZFSet v₁.1 b₂ (hgEq ▸ hxEq ▸ hxv₁) hnv₂
  have hFdom : ZFSet.pfaDm F = Ordinal.omega0.toZFSet := by
    ext z; rw [ZFSet.pfa_mem_dom_i]
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨_, x, hx, _, _, _, _, hEq⟩ := (hF _).mp hb
      exact (ZFSet.pair_injective hEq).1 ▸ hx
    · intro hz
      obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
      obtain ⟨g, hg⟩ := hexFin n
      have hdom : (n : Ordinal.{u}).toZFSet ∈ ZFSet.pfaDm g.1 := by
        rw [hg.2.2.1]; exact ZFSet.mem_insert _ _
      exact ⟨ZFSet.zfApp g.1 (n : Ordinal.{u}).toZFSet,
        (hFmem n _).mpr ⟨g, hg, ZFSet.pair_zfApp_mem hdom⟩⟩
  have hF0 : ZFSet.pair (0 : Ordinal.{u}).toZFSet x₀ ∈ F := by
    obtain ⟨g, hg⟩ := hexFin 0
    exact (hFmem 0 x₀).mpr ⟨g, hg, hg.2.2.2.1⟩
  refine ⟨F, hFM, hFpf, hFdom, hF0, fun n u v hu hv ↦ ?_⟩
  obtain ⟨g₁, hg₁, hu1⟩ := (hFmem n u.1).mp hu
  obtain ⟨g₂, hg₂, hv2⟩ := (hFmem (n + 1) v.1).mp hv
  have hg2_rest : isFinRec ⟨_, hrud.natCast_toZFSet_mem n⟩
      ⟨ZFSet.zfRestrict g₂.1 (insert (n : Ordinal.{u}).toZFSet (n : Ordinal.{u}).toZFSet),
        hM.zfRestrict_mem g₂.2 (hrud.succ_mem (hrud.natCast_toZFSet_mem n))⟩ := by
    refine ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n),
      ⟨fun p hp ↦ hg₂.2.1.1 p (ZFSet.mem_zfRestrict_iff.mp hp).1,
       fun a b₁ b₂ h1 h2 ↦ hg₂.2.1.2 a b₁ b₂ (ZFSet.pair_mem_zfRestrict_iff.mp h1).1
         (ZFSet.pair_mem_zfRestrict_iff.mp h2).1⟩,
      ZFSet.ext fun z ↦ by
        simp only [ZFSet.pfa_mem_dom_i, ZFSet.pair_mem_zfRestrict_iff]
        refine ⟨fun ⟨b, _, hz⟩ ↦ hz, fun hz ↦ ?_⟩
        have hz2 : z ∈ ZFSet.pfaDm g₂.1 := by
          rw [hg₂.2.2.1, ← Ordinal.toZFSet_add_one]
          rw [← Ordinal.toZFSet_add_one] at hz
          exact (ZFSet.isOrdinal_toZFSet _).isTransitive.mem_trans hz
            (Ordinal.toZFSet_mem_toZFSet_iff.mpr (by exact_mod_cast Nat.lt_succ_self (n + 1)))
        obtain ⟨b, hb⟩ := ZFSet.pfa_mem_dom_i.mp hz2
        exact ⟨b, hb, hz⟩,
      ZFSet.pair_mem_zfRestrict_iff.mpr ⟨hg₂.2.2.2.1, by
        rw [← Ordinal.toZFSet_add_one, Ordinal.toZFSet_mem_toZFSet_iff]
        exact_mod_cast Nat.zero_lt_succ n⟩,
      fun k a b s hk hs hka hsb ↦ hg₂.2.2.2.2 k a b s
        ((ZFSet.isOrdinal_toZFSet _).isTransitive.mem_trans hk
          (Ordinal.toZFSet_mem_toZFSet_iff.mpr (by exact_mod_cast Nat.lt_succ_self n)))
        hs (ZFSet.pair_mem_zfRestrict_iff.mp hka).1 (ZFSet.pair_mem_zfRestrict_iff.mp hsb).1⟩
  have hgEq := hagree n g₁ _ hg₁ hg2_rest
  have hu2 : ZFSet.pair (n : Ordinal.{u}).toZFSet u.1 ∈ g₂.1 :=
    (ZFSet.pair_mem_zfRestrict_iff.mp (hgEq ▸ hu1)).1
  exact hg₂.2.2.2.2 ⟨_, hrud.natCast_toZFSet_mem n⟩ u v ⟨_, hrud.natCast_toZFSet_mem (n + 1)⟩
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr (by exact_mod_cast Nat.lt_succ_self n))
    (by dsimp only; rw [Nat.cast_add_one, Ordinal.toZFSet_add_one]) hu2 hv2

theorem IsZFModel.trcl_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {x : ZFSet.{u}} (hx : x ∈ M) :
    ZFSet.trcl x ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hdefS : ModelDef M 2 (fun xs ↦ (xs 1).1 = (xs 0).1 ∪ (xs 0).1.sUnion) :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun h ↦ ⟨⟨_, hrud.sUnion_mem (xs 0).2⟩, rfl, h⟩, fun ⟨_, hu, h⟩ ↦ hu ▸ h⟩) <|
      ModelDef.ex (((uDef_isSUnion.toModelDef htr).relabel ![1, 0]).and
        ((uDef_isUnion.toModelDef htr).relabel ![1, 0, 2]))
  obtain ⟨F, hFM, hFpf, hFdom, hF0, hFstep⟩ :=
    hM.exists_nat_rec (S := fun a b ↦ b.1 = a.1 ∪ a.1.sUnion) hx hdefS fun a ↦
      ⟨⟨_, hrud.union_mem a.2 (hrud.sUnion_mem a.2)⟩, rfl, fun _ hy ↦ Subtype.ext hy⟩
  have hval : ∀ n : ℕ, ZFSet.pair (n : Ordinal.{u}).toZFSet
      (Nat.rec x (fun _ s ↦ s ∪ s.sUnion) n) ∈ F := by
    intro n; induction n with
    | zero => exact hF0
    | succ k ih =>
      have hdom : ((k + 1 : ℕ) : Ordinal.{u}).toZFSet ∈ ZFSet.pfaDm F := by
        rw [hFdom, Ordinal.toZFSet_mem_toZFSet_iff]; exact Ordinal.natCast_lt_omega0 (k + 1)
      have hv := ZFSet.pair_zfApp_mem hdom
      have huM : Nat.rec x (fun _ s ↦ s ∪ s.sUnion) k ∈ M :=
        pfa_pairR_mem htr (htr.mem_of_mem hFM ih)
      have hEq : ZFSet.zfApp F ((k + 1 : ℕ) : Ordinal.{u}).toZFSet =
          Nat.rec x (fun _ s ↦ s ∪ s.sUnion) (k + 1) :=
        hFstep k ⟨_, huM⟩ ⟨_, hM.zfApp_mem hFM⟩ ih hv
      exact hEq ▸ hv
  have hEq : ZFSet.trcl x = (ZFSet.pfaRn F).sUnion := by
    ext z; rw [ZFSet.mem_trcl_iff, ZFSet.mem_sUnion]
    constructor
    · rintro ⟨n, hzn⟩
      exact ⟨_, ZFSet.pfa_mem_ran_i.mpr ⟨_, hval n⟩, hzn⟩
    · rintro ⟨s, hs, hzs⟩
      obtain ⟨a, ha⟩ := ZFSet.pfa_mem_ran_i.mp hs
      have haω : a ∈ Ordinal.omega0.toZFSet := hFdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨s, ha⟩
      obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp haω
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
      exact ⟨n, hFpf.2 _ s _ ha (hval n) ▸ hzs⟩
  exact hEq ▸ hrud.sUnion_mem (hM.zfRan_mem hFM)

theorem IsZFModel.belowRel_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {A E a : ZFSet.{u}}
    (hA : A ∈ M) (hE : E ∈ M) (ha : a ∈ M) : ZFSet.belowRel A E a ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let step : ZFSet.{u} → ZFSet.{u} := fun s ↦ s ∪ A.sep (fun x ↦ ∃ y ∈ s, ZFSet.pair x y ∈ E)
  have hstepM : ∀ s ∈ M, step s ∈ M := fun s hs ↦ by
    have hdef : ModelDef M 1 (fun xs ↦ ∃ y ∈ s, ZFSet.pair (xs 0).1 y ∈ E) :=
      ModelDef.congr (fun xs ↦
        ⟨fun ⟨y, hy, hxy⟩ ↦ ⟨⟨y, htr.mem_of_mem hs hy⟩, hy, hxy⟩,
         fun ⟨y, hy, hxy⟩ ↦ ⟨y.1, hy, hxy⟩⟩) <|
        ModelDef.ex ((ModelDef.of_mem_const 0 ⟨s, hs⟩).and (mDef_pairMem_const htr ⟨E, hE⟩ 1 0))
    exact hrud.union_mem hs (hdef.sep_mem htr hM.satisfiesComprehension hA)
  have hdefS : ModelDef M 2 (fun xs ↦ (xs 1).1 = step (xs 0).1) :=
    ModelDef.congr (fun xs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨fun h z ↦ by
          rw [h, ZFSet.mem_union, ZFSet.mem_sep]
          exact or_congr_right (and_congr_right fun _ ↦
            ⟨fun ⟨y, hy, hzy⟩ ↦ ⟨⟨y, htr.mem_of_mem (xs 0).2 hy⟩, hy, hzy⟩,
             fun ⟨y, hy, hzy⟩ ↦ ⟨y.1, hy, hzy⟩⟩),
        fun h ↦ ZFSet.ext fun z ↦ by
          rw [ZFSet.mem_union, ZFSet.mem_sep]
          exact ⟨fun hz ↦ (h ⟨z, htr.mem_of_mem (xs 1).2 hz⟩).mp hz |>.imp id
              fun ⟨hzA, y, hy, hzy⟩ ↦ ⟨hzA, y.1, hy, hzy⟩,
            fun hz ↦ hz.elim (fun h0 ↦ (h ⟨z, htr.mem_of_mem (xs 0).2 h0⟩).mpr (.inl h0))
              fun ⟨hzA, y, hy, hzy⟩ ↦ (h ⟨z, htr.mem_of_mem hA hzA⟩).mpr
                (.inr ⟨hzA, ⟨y, htr.mem_of_mem (xs 0).2 hy⟩, hy, hzy⟩)⟩⟩) <|
      ModelDef.all ((ModelDef.of_mem 0 2).iff
        ((ModelDef.of_mem 0 1).or ((ModelDef.of_mem_const 0 ⟨A, hA⟩).and
          (ModelDef.ex ((ModelDef.of_mem 0 2).and (mDef_pairMem_const htr ⟨E, hE⟩ 1 0))))))
  obtain ⟨F, hFM, hFpf, hFdom, hF0, hFstep⟩ :=
    hM.exists_nat_rec (S := fun a b ↦ b.1 = step a.1) (hM.predRel_mem hA hE ha) hdefS fun s ↦
      ⟨⟨_, hstepM s.1 s.2⟩, rfl, fun _ hy ↦ Subtype.ext hy⟩
  have hval : ∀ n : ℕ, ZFSet.pair (n : Ordinal.{u}).toZFSet
      (Nat.rec (ZFSet.predRel A E a) (fun _ s ↦ step s) n) ∈ F := by
    intro n; induction n with
    | zero => exact hF0
    | succ k ih =>
      have hdom : ((k + 1 : ℕ) : Ordinal.{u}).toZFSet ∈ ZFSet.pfaDm F := by
        rw [hFdom, Ordinal.toZFSet_mem_toZFSet_iff]; exact Ordinal.natCast_lt_omega0 (k + 1)
      have hv := ZFSet.pair_zfApp_mem hdom
      have huM : Nat.rec (ZFSet.predRel A E a) (fun _ s ↦ step s) k ∈ M :=
        pfa_pairR_mem htr (htr.mem_of_mem hFM ih)
      have hEq : ZFSet.zfApp F ((k + 1 : ℕ) : Ordinal.{u}).toZFSet =
          Nat.rec (ZFSet.predRel A E a) (fun _ s ↦ step s) (k + 1) :=
        hFstep k ⟨_, huM⟩ ⟨_, hM.zfApp_mem hFM⟩ ih hv
      exact hEq ▸ hv
  have hEq : ZFSet.belowRel A E a = (ZFSet.pfaRn F).sUnion := by
    ext z; rw [ZFSet.mem_belowRel_iff, ZFSet.mem_sUnion]
    constructor
    · rintro ⟨n, hzn⟩
      exact ⟨_, ZFSet.pfa_mem_ran_i.mpr ⟨_, hval n⟩, hzn⟩
    · rintro ⟨s, hs, hzs⟩
      obtain ⟨x, hx⟩ := ZFSet.pfa_mem_ran_i.mp hs
      have hxω : x ∈ Ordinal.omega0.toZFSet := hFdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨s, hx⟩
      obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hxω
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
      exact ⟨n, hFpf.2 _ s _ hx (hval n) ▸ hzs⟩
  exact hEq ▸ hrud.sUnion_mem (hM.zfRan_mem hFM)

/-- Internal well-foundedness of `(A, E)` inside `M`: every nonempty subset `S ⊆ A` in `M` has an
`E`-minimal element. -/
def IsModelWellFounded (M : ZFClass.{u}) (A E : ZFSet.{u}) : Prop :=
  ∀ S ∈ M, S ⊆ A → (∃ x, x ∈ S) → ∃ m ∈ S, ∀ b ∈ S, ZFSet.pair b m ∉ E

@[simp]
theorem isModelWellFounded_iff {M : ZFClass.{u}} {A E : ZFSet.{u}} :
    IsModelWellFounded M A E ↔
      ∀ S ∈ M, S ⊆ A → (∃ x, x ∈ S) → ∃ m ∈ S, ∀ b ∈ S, ZFSet.pair b m ∉ E :=
  Iff.rfl

/-- Every truly well-founded relation `(A, E)` is internally well-founded in every class `M`. -/
theorem isModelWellFounded_of_wellFounded (M : ZFClass.{u}) {A E : ZFSet.{u}}
    (hwf : WellFounded (fun x y : A ↦ ZFSet.pair x.1 y.1 ∈ E)) :
    IsModelWellFounded M A E := by
  intro S _ hSA ⟨x₀, hx₀⟩
  let T : Set A := {a : A | a.1 ∈ S}
  have hTne : T.Nonempty := ⟨⟨x₀, hSA hx₀⟩, hx₀⟩
  let m : A := hwf.min T hTne
  exact ⟨m.1, hwf.min_mem T hTne, fun b hb hbm ↦ hwf.not_lt_min T (x := ⟨b, hSA hb⟩) hb hbm⟩

/-- **Internal Well-Founded Recursion Theorem** in any transitive $\mathrm{ZF}$-model `M`:
for any internally well-founded `(A, E) ∈ M` and any definable functional recursion rule `G`,
there exists a unique function `F ∈ M` with domain `A` satisfying
`G a (F ↾ predRel A E a) (F(a))` for all `a ∈ A`. -/
theorem IsZFModel.exists_wfRec {M : ZFClass.{u}} (hM : M.IsZFModel) {A E : ZFSet.{u}}
    (hA : A ∈ M) (hE : E ∈ M) (hwf : IsModelWellFounded M A E)
    {G : M → M → M → Prop}
    (hG : ModelDef M 3 (fun xs ↦ G (xs 0) (xs 1) (xs 2)))
    (htot : ∀ a : M, a.1 ∈ A → ∀ h : M, ZFSet.IsZFPartialFunc h.1 →
      ZFSet.pfaDm h.1 = ZFSet.predRel A E a.1 → ∃! y : M, G a h y) :
    ∃ (F : ZFSet.{u}) (hFM : F ∈ M), ZFSet.IsZFPartialFunc F ∧ ZFSet.pfaDm F = A ∧
      ∀ a : M, a.1 ∈ A →
        G a ⟨ZFSet.zfRestrict F (ZFSet.predRel A E a.1),
          hM.zfRestrict_mem hFM (hM.predRel_mem hA hE a.2)⟩
          ⟨ZFSet.zfApp F a.1, hM.zfApp_mem hFM⟩ := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let hcomp := hM.satisfiesComprehension
  have hdefPred : ModelDef M 2 (fun xs ↦ (xs 1).1 = ZFSet.predRel A E (xs 0).1) :=
    ModelDef.congr (fun xs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨fun h z ↦ by simp [h, ZFSet.mem_predRel_iff], fun h ↦ ZFSet.ext fun z ↦ by
        rw [ZFSet.mem_predRel_iff]
        exact ⟨fun hz ↦ (h ⟨z, htr.mem_of_mem (xs 1).2 hz⟩).mp hz,
          fun hz ↦ (h ⟨z, htr.mem_of_mem hA hz.1⟩).mpr hz⟩⟩) <|
      ModelDef.all ((ModelDef.of_mem 0 2).iff
        ((ModelDef.of_mem_const 0 ⟨A, hA⟩).and (mDef_pairMem_const htr ⟨E, hE⟩ 0 1)))
  let isApprox : M → Prop := fun f ↦
    ZFSet.IsZFPartialFunc f.1 ∧
    (∀ a : M, a.1 ∈ ZFSet.pfaDm f.1 → a.1 ∈ A) ∧
    (∀ a b : M, a.1 ∈ ZFSet.pfaDm f.1 → b.1 ∈ A → ZFSet.pair b.1 a.1 ∈ E → b.1 ∈ ZFSet.pfaDm f.1) ∧
    ∀ a y p h : M, ZFSet.pair a.1 y.1 ∈ f.1 → p.1 = ZFSet.predRel A E a.1 →
      h.1 = ZFSet.zfRestrict f.1 p.1 → G a h y
  have hdefDomMem : ModelDef M 2 (fun xs ↦ (xs 0).1 ∈ ZFSet.pfaDm (xs 1).1) :=
    ModelDef.congr (fun xs ↦ by
      simp only [ZFSet.pfa_mem_dom_i, Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      exact ⟨fun ⟨b, hab⟩ ↦ ⟨⟨b, pfa_pairR_mem htr (htr.mem_of_mem (xs 1).2 hab)⟩, hab⟩,
        fun ⟨b, hab⟩ ↦ ⟨b.1, hab⟩⟩) <|
      ModelDef.ex ((uDef_pairMem.toModelDef htr).relabel ![1, 0, 2])
  have hdefApprox : ModelDef M 1 (fun xs ↦ isApprox (xs 0)) :=
    ModelDef.congr (fun xs ↦ by simp [isApprox, Function.comp_apply]) <|
      (uDef_isPartialFunc.toModelDef htr).and <|
      (ModelDef.all ((hdefDomMem.relabel ![0, 1]).imp (ModelDef.of_mem_const 0 ⟨A, hA⟩))).and <|
      (ModelDef.all (ModelDef.all ((hdefDomMem.relabel ![1, 2]).imp
        ((ModelDef.of_mem_const 0 ⟨A, hA⟩).imp
          ((mDef_pairMem_const htr ⟨E, hE⟩ 0 1).imp (hdefDomMem.relabel ![0, 2])))))).and <|
      (ModelDef.all (ModelDef.all (ModelDef.all (ModelDef.all
        (((uDef_pairMem.toModelDef htr).relabel ![3, 2, 4]).imp
          ((hdefPred.relabel ![3, 1]).imp
            (((uDef_isRestrict.toModelDef htr).relabel ![4, 1, 0]).imp
              (hG.relabel ![3, 0, 2]))))))))
  have hagree : ∀ f₁ f₂ : M, isApprox f₁ → isApprox f₂ →
      ∀ a y₁ y₂ : ZFSet.{u}, ZFSet.pair a y₁ ∈ f₁.1 → ZFSet.pair a y₂ ∈ f₂.1 → y₁ = y₂ := by
    intro f₁ f₂ hf₁ hf₂
    let D := A.sep (fun a ↦ ∃ y₁ y₂ : M, ZFSet.pair a y₁.1 ∈ f₁.1 ∧ ZFSet.pair a y₂.1 ∈ f₂.1 ∧
      y₁ ≠ y₂)
    have hDM : D ∈ M := (ModelDef.congr (fun xs ↦ by simp) <|
      ModelDef.ex (ModelDef.ex ((mDef_pairMem_const htr f₁ 2 1).and
        ((mDef_pairMem_const htr f₂ 2 0).and (ModelDef.of_eq 1 0).not)))).sep_mem htr hcomp hA
    by_contra! hne
    obtain ⟨a₀, y₁₀, y₂₀, h1₀, h2₀, hne₀⟩ := hne
    have ha₀A : a₀ ∈ A := hf₁.2.1 ⟨a₀, pfa_pairL_mem htr (htr.mem_of_mem f₁.2 h1₀)⟩
      (ZFSet.pfa_mem_dom_i.mpr ⟨y₁₀, h1₀⟩)
    have hDne : ∃ x, x ∈ D := ⟨a₀, ZFSet.mem_sep.mpr ⟨ha₀A,
      ⟨y₁₀, pfa_pairR_mem htr (htr.mem_of_mem f₁.2 h1₀)⟩,
      ⟨y₂₀, pfa_pairR_mem htr (htr.mem_of_mem f₂.2 h2₀)⟩, h1₀, h2₀,
      fun e ↦ hne₀ (congrArg Subtype.val e)⟩⟩
    obtain ⟨m, hmD, hmMin⟩ := hwf D hDM ZFSet.sep_subset hDne
    obtain ⟨hmA, y₁, y₂, hm1, hm2, hyne⟩ := ZFSet.mem_sep.mp hmD
    have hmM : m ∈ M := htr.mem_of_mem hA hmA
    have hrestEq : ZFSet.zfRestrict f₁.1 (ZFSet.predRel A E m) =
        ZFSet.zfRestrict f₂.1 (ZFSet.predRel A E m) := by
      ext p; simp only [ZFSet.mem_zfRestrict_iff]
      constructor
      · rintro ⟨hp1, b, hb, c, rfl⟩
        obtain ⟨hbA, hbm⟩ := ZFSet.mem_predRel_iff.mp hb
        have hbM : b ∈ M := htr.mem_of_mem hA hbA
        have hbDom2 : b ∈ ZFSet.pfaDm f₂.1 :=
          hf₂.2.2.1 ⟨m, hmM⟩ ⟨b, hbM⟩ (ZFSet.pfa_mem_dom_i.mpr ⟨y₂.1, hm2⟩) hbA hbm
        obtain ⟨c₂, hbc2⟩ := ZFSet.pfa_mem_dom_i.mp hbDom2
        have hcEq : c = c₂ := by
          by_contra hcne
          exact hmMin b (ZFSet.mem_sep.mpr ⟨hbA,
            ⟨c, pfa_pairR_mem htr (htr.mem_of_mem f₁.2 hp1)⟩,
            ⟨c₂, pfa_pairR_mem htr (htr.mem_of_mem f₂.2 hbc2)⟩, hp1, hbc2,
            fun e ↦ hcne (congrArg Subtype.val e)⟩) hbm
        exact ⟨hcEq ▸ hbc2, b, hb, c, rfl⟩
      · rintro ⟨hp2, b, hb, c, rfl⟩
        obtain ⟨hbA, hbm⟩ := ZFSet.mem_predRel_iff.mp hb
        have hbM : b ∈ M := htr.mem_of_mem hA hbA
        have hbDom1 : b ∈ ZFSet.pfaDm f₁.1 :=
          hf₁.2.2.1 ⟨m, hmM⟩ ⟨b, hbM⟩ (ZFSet.pfa_mem_dom_i.mpr ⟨y₁.1, hm1⟩) hbA hbm
        obtain ⟨c₁, hbc1⟩ := ZFSet.pfa_mem_dom_i.mp hbDom1
        have hcEq : c₁ = c := by
          by_contra hcne
          exact hmMin b (ZFSet.mem_sep.mpr ⟨hbA,
            ⟨c₁, pfa_pairR_mem htr (htr.mem_of_mem f₁.2 hbc1)⟩,
            ⟨c, pfa_pairR_mem htr (htr.mem_of_mem f₂.2 hp2)⟩, hbc1, hp2,
            fun e ↦ hcne (congrArg Subtype.val e)⟩) hbm
        exact ⟨hcEq ▸ hbc1, b, hb, c, rfl⟩
    have hpredM : ZFSet.predRel A E m ∈ M := hM.predRel_mem hA hE hmM
    let h₁ : M := ⟨ZFSet.zfRestrict f₁.1 (ZFSet.predRel A E m), hM.zfRestrict_mem f₁.2 hpredM⟩
    have hG1 := hf₁.2.2.2 ⟨m, hmM⟩ y₁ ⟨_, hpredM⟩ h₁ hm1 rfl rfl
    have hG2 := hf₂.2.2.2 ⟨m, hmM⟩ y₂ ⟨_, hpredM⟩ h₁ hm2 rfl hrestEq
    have hh1pf : ZFSet.IsZFPartialFunc h₁.1 :=
      ⟨fun p hp ↦ hf₁.1.1 p (ZFSet.mem_zfRestrict_iff.mp hp).1,
       fun a b₁ b₂ h1 h2 ↦ hf₁.1.2 a b₁ b₂ (ZFSet.pair_mem_zfRestrict_iff.mp h1).1
         (ZFSet.pair_mem_zfRestrict_iff.mp h2).1⟩
    have hh1dom : ZFSet.pfaDm h₁.1 = ZFSet.predRel A E m := by
      ext b; simp only [h₁, ZFSet.pfa_mem_dom_i, ZFSet.pair_mem_zfRestrict_iff]
      refine ⟨fun ⟨_, _, hb⟩ ↦ hb, fun hb ↦ ?_⟩
      obtain ⟨hbA, hbm⟩ := ZFSet.mem_predRel_iff.mp hb
      obtain ⟨c, hbc⟩ := ZFSet.pfa_mem_dom_i.mp
        (hf₁.2.2.1 ⟨m, hmM⟩ ⟨b, htr.mem_of_mem hA hbA⟩
          (ZFSet.pfa_mem_dom_i.mpr ⟨y₁.1, hm1⟩) hbA hbm)
      exact ⟨c, hbc, hb⟩
    exact hyne ((htot ⟨m, hmM⟩ hmA h₁ hh1pf hh1dom).unique hG1 hG2)
  let T := A.sep (fun a ↦ ∃ f : M, isApprox f ∧ a ∈ ZFSet.pfaDm f.1)
  have hTM : T ∈ M := (ModelDef.congr (fun xs ↦ by simp [Function.comp_apply]) <|
    ModelDef.ex ((hdefApprox.relabel ![0]).and (hdefDomMem.relabel ![1, 0]))).sep_mem htr hcomp hA
  have hdefPair : ModelDef M 2 (fun xs ↦ ∃ f y : M, isApprox f ∧
      ZFSet.pair (xs 0).1 y.1 ∈ f.1 ∧ (xs 1).1 = ZFSet.pair (xs 0).1 y.1) :=
    ModelDef.congr (fun xs ↦ by simp [Function.comp_apply]) <|
      ModelDef.ex (ModelDef.ex ((hdefApprox.relabel ![1]).and
        (((uDef_pairMem.toModelDef htr).relabel ![2, 0, 1]).and
          ((uDef_isPair.toModelDef htr).relabel ![2, 0, 3]))))
  have hmkFunc : ∀ B ∈ M, B ⊆ T → ∃ h ∈ M, ZFSet.IsZFPartialFunc h ∧ ZFSet.pfaDm h = B ∧
      ∀ a y, ZFSet.pair a y ∈ h ↔ a ∈ B ∧ ∃ f : M, isApprox f ∧ ZFSet.pair a y ∈ f.1 := by
    intro B hBM hBT
    have huniqB : ∀ a : M, a.1 ∈ B → ∃! p : M, ∃ f y : M, isApprox f ∧
        ZFSet.pair a.1 y.1 ∈ f.1 ∧ p.1 = ZFSet.pair a.1 y.1 := by
      intro a haB
      obtain ⟨_, f, hf, haDom⟩ := ZFSet.mem_sep.mp (hBT haB)
      obtain ⟨y, hay⟩ := ZFSet.pfa_mem_dom_i.mp haDom
      have hyM : y ∈ M := pfa_pairR_mem htr (htr.mem_of_mem f.2 hay)
      refine ⟨⟨_, hrud.pair_mem a.2 hyM⟩, ⟨f, ⟨y, hyM⟩, hf, hay, rfl⟩, ?_⟩
      rintro p ⟨f', y', hf', hay', hp⟩
      exact Subtype.ext (hp.trans (by rw [hagree f' f hf' hf a.1 y'.1 y hay' hay]))
    obtain ⟨h, hhM, hh⟩ := hdefPair.replacement hM.satisfiesReplacement hBM huniqB
    have hiff : ∀ a y, ZFSet.pair a y ∈ h ↔ a ∈ B ∧ ∃ f : M, isApprox f ∧ ZFSet.pair a y ∈ f.1 := by
      intro a y; rw [hh]
      constructor
      · rintro ⟨_, x, hxB, f, y', hf, hxy', hEq⟩
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
        exact ⟨hxB, f, hf, hxy'⟩
      · rintro ⟨haB, f, hf, hay⟩
        have haM : a ∈ M := htr.mem_of_mem hBM haB
        have hyM : y ∈ M := pfa_pairR_mem htr (htr.mem_of_mem f.2 hay)
        exact ⟨hrud.pair_mem haM hyM, ⟨a, haM⟩, haB, f, ⟨y, hyM⟩, hf, hay, rfl⟩
    refine ⟨h, hhM, ⟨fun p hp ↦ ?_, fun a y₁ y₂ h1 h2 ↦ ?_⟩, ?_, hiff⟩
    · obtain ⟨_, x, _, _, y, _, _, hEq⟩ := (hh p).mp hp; exact ⟨x.1, y.1, hEq⟩
    · obtain ⟨_, f₁, hf₁, h1'⟩ := (hiff a y₁).mp h1
      obtain ⟨_, f₂, hf₂, h2'⟩ := (hiff a y₂).mp h2
      exact hagree f₁ f₂ hf₁ hf₂ a y₁ y₂ h1' h2'
    · ext a; rw [ZFSet.pfa_mem_dom_i]
      refine ⟨fun ⟨y, hy⟩ ↦ ((hiff a y).mp hy).1, fun haB ↦ ?_⟩
      obtain ⟨_, f, hf, haDom⟩ := ZFSet.mem_sep.mp (hBT haB)
      obtain ⟨y, hay⟩ := ZFSet.pfa_mem_dom_i.mp haDom
      exact ⟨y, (hiff a y).mpr ⟨haB, f, hf, hay⟩⟩
  have hTeqA : T = A := by
    by_contra hne
    have hsdiff : ∃ x, x ∈ A \ T := by
      by_contra! hemp
      exact hne (ZFSet.ext fun a ↦ ⟨fun h ↦ ZFSet.sep_subset h, fun ha ↦ by
        by_contra haT; exact hemp a (ZFSet.mem_sdiff.mpr ⟨ha, haT⟩)⟩)
    obtain ⟨m, hmS, hmMin⟩ := hwf (A \ T) (hrud.sdiff_mem hA hTM)
      (fun _ hz ↦ (ZFSet.mem_sdiff.mp hz).1) hsdiff
    obtain ⟨hmA, hmNotT⟩ := ZFSet.mem_sdiff.mp hmS
    have hmM : m ∈ M := htr.mem_of_mem hA hmA
    have hpredT : ZFSet.predRel A E m ⊆ T := fun b hb ↦ by
      obtain ⟨hbA, hbm⟩ := ZFSet.mem_predRel_iff.mp hb
      by_contra hbNotT
      exact hmMin b (ZFSet.mem_sdiff.mpr ⟨hbA, hbNotT⟩) hbm
    have hTdown : ∀ x ∈ A, ∀ y ∈ T, ZFSet.pair x y ∈ E → x ∈ T := fun x hxA y hyT hxy ↦ by
      obtain ⟨_, f, hf, hyDom⟩ := ZFSet.mem_sep.mp hyT
      exact ZFSet.mem_sep.mpr ⟨hxA, f, hf,
        hf.2.2.1 ⟨y, htr.mem_of_mem hA (ZFSet.mem_sep.mp hyT).1⟩ ⟨x, htr.mem_of_mem hA hxA⟩
          hyDom hxA hxy⟩
    let B := ZFSet.belowRel A E m
    have hBM : B ∈ M := hM.belowRel_mem hA hE hmM
    have hBT : B ⊆ T := ZFSet.belowRel_subset_of_downward_closed hpredT hTdown
    obtain ⟨h, hhM, hhpf, hhdom, hhiff⟩ := hmkFunc B hBM hBT
    have hmNotB : m ∉ B := fun hmB ↦ hmNotT (hBT hmB)
    have hpredM : ZFSet.predRel A E m ∈ M := hM.predRel_mem hA hE hmM
    let hPred : M := ⟨ZFSet.zfRestrict h (ZFSet.predRel A E m), hM.zfRestrict_mem hhM hpredM⟩
    have hhPredPf : ZFSet.IsZFPartialFunc hPred.1 :=
      ⟨fun p hp ↦ hhpf.1 p (ZFSet.mem_zfRestrict_iff.mp hp).1,
       fun a b₁ b₂ h1 h2 ↦ hhpf.2 a b₁ b₂ (ZFSet.pair_mem_zfRestrict_iff.mp h1).1
         (ZFSet.pair_mem_zfRestrict_iff.mp h2).1⟩
    have hhPredDom : ZFSet.pfaDm hPred.1 = ZFSet.predRel A E m := by
      ext b; simp only [hPred, ZFSet.pfa_mem_dom_i, ZFSet.pair_mem_zfRestrict_iff]
      refine ⟨fun ⟨_, _, hb⟩ ↦ hb, fun hb ↦ ?_⟩
      have hbB : b ∈ B := ZFSet.predRel_subset_belowRel A E m hb
      obtain ⟨y, hy⟩ := ZFSet.pfa_mem_dom_i.mp (hhdom.symm ▸ hbB)
      exact ⟨y, hy, hb⟩
    obtain ⟨ym, hGym, _⟩ := htot ⟨m, hmM⟩ hmA hPred hhPredPf hhPredDom
    let h' : ZFSet.{u} := insert (ZFSet.pair m ym.1) h
    have hh'M : h' ∈ M := hrud.insert_mem (hrud.pair_mem hmM ym.2) hhM
    have hh'pf : ZFSet.IsZFPartialFunc h' := by
      refine ⟨fun p hp ↦ (ZFSet.mem_insert_iff.mp hp).elim (fun e ↦ ⟨m, ym.1, e⟩) (hhpf.1 p),
        fun a b₁ b₂ h1 h2 ↦ ?_⟩
      rcases ZFSet.mem_insert_iff.mp h1 with e1 | m1 <;>
        rcases ZFSet.mem_insert_iff.mp h2 with e2 | m2
      · exact (ZFSet.pair_injective e1).2.trans (ZFSet.pair_injective e2).2.symm
      · exact (hmNotB ((ZFSet.pair_injective e1).1 ▸ hhdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨b₂, m2⟩)).elim
      · exact (hmNotB ((ZFSet.pair_injective e2).1 ▸ hhdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨b₁, m1⟩)).elim
      · exact hhpf.2 a b₁ b₂ m1 m2
    have hh'dom : ZFSet.pfaDm h' = insert m B := by
      ext z; rw [ZFSet.pfa_mem_dom_i, ZFSet.mem_insert_iff, ← hhdom, ZFSet.pfa_mem_dom_i]
      constructor
      · rintro ⟨b, hb⟩
        rcases ZFSet.mem_insert_iff.mp hb with e | hm'
        · exact .inl (ZFSet.pair_injective e).1
        · exact .inr ⟨b, hm'⟩
      · rintro (rfl | ⟨b, hb⟩)
        · exact ⟨ym.1, ZFSet.mem_insert _ _⟩
        · exact ⟨b, ZFSet.mem_insert_of_mem _ hb⟩
    have hh'Approx : isApprox ⟨h', hh'M⟩ := by
      refine ⟨hh'pf, fun a ha ↦ ?_, fun a b ha hbA hba ↦ ?_, fun a y p r hay hp hr ↦ ?_⟩
      · rw [hh'dom, ZFSet.mem_insert_iff] at ha
        exact ha.elim (fun e ↦ e.symm ▸ hmA) (fun h ↦ ZFSet.belowRel_subset A E m h)
      · rw [hh'dom, ZFSet.mem_insert_iff] at ha ⊢
        rcases ha with haEq | haB
        · rw [haEq] at hba
          exact .inr (ZFSet.predRel_subset_belowRel A E m (ZFSet.mem_predRel_iff.mpr ⟨hbA, hba⟩))
        · exact .inr (ZFSet.belowRel_downward_closed haB hbA hba)
      · rcases ZFSet.mem_insert_iff.mp hay with e | hayh
        · obtain ⟨haEq, hyEq⟩ := ZFSet.pair_injective e
          have hrEq : r = hPred := Subtype.ext <| by
            rw [hr, hp, haEq]; ext q; simp only [hPred, ZFSet.mem_zfRestrict_iff]
            refine ⟨fun ⟨hq, b, hb, c, hqEq⟩ ↦ ?_,
              fun ⟨hq, b, hb, c, hqEq⟩ ↦ ⟨ZFSet.mem_insert_of_mem _ hq, b, hb, c, hqEq⟩⟩
            rcases ZFSet.mem_insert_iff.mp hq with eq0 | hqh
            · have hbEq : b = m := (ZFSet.pair_injective (hqEq.symm.trans eq0)).1
              exact (hmNotB (hbEq ▸ ZFSet.predRel_subset_belowRel A E m hb)).elim
            · exact ⟨hqh, b, hb, c, hqEq⟩
          have haSub : a = ⟨m, hmM⟩ := Subtype.ext haEq
          have hySub : y = ym := Subtype.ext hyEq
          rw [haSub, hySub, hrEq]; exact hGym
        · obtain ⟨haB, f, hf, hayf⟩ := (hhiff a.1 y.1).mp hayh
          have hrEq : r.1 = ZFSet.zfRestrict f.1 p.1 := by
            rw [hr]; ext q; simp only [ZFSet.mem_zfRestrict_iff]
            constructor
            · rintro ⟨hq, b, hb, c, rfl⟩
              have hbq : b ∈ ZFSet.predRel A E a.1 := hp ▸ hb
              obtain ⟨hbA, hba⟩ := ZFSet.mem_predRel_iff.mp hbq
              have hq' : ZFSet.pair b c ∈ h := by
                rcases ZFSet.mem_insert_iff.mp hq with eq0 | hqh
                · have hbEq : b = m := (ZFSet.pair_injective eq0).1
                  exact (hmNotB (hbEq ▸ ZFSet.belowRel_downward_closed haB hbA hba)).elim
                · exact hqh
              obtain ⟨_, f', hf', hbcf'⟩ := (hhiff b c).mp hq'
              have hbDomf : b ∈ ZFSet.pfaDm f.1 :=
                hf.2.2.1 a ⟨b, htr.mem_of_mem hA hbA⟩ (ZFSet.pfa_mem_dom_i.mpr ⟨y.1, hayf⟩) hbA hba
              obtain ⟨c', hbc'⟩ := ZFSet.pfa_mem_dom_i.mp hbDomf
              have hcEq : c = c' := hagree f' f hf' hf b c c' hbcf' hbc'
              exact ⟨hcEq ▸ hbc', b, hb, c, rfl⟩
            · rintro ⟨hqf, b, hb, c, rfl⟩
              have hbq : b ∈ ZFSet.predRel A E a.1 := hp ▸ hb
              obtain ⟨hbA, hba⟩ := ZFSet.mem_predRel_iff.mp hbq
              have hbB : b ∈ B := ZFSet.belowRel_downward_closed haB hbA hba
              exact ⟨ZFSet.mem_insert_of_mem _ ((hhiff b c).mpr ⟨hbB, f, hf, hqf⟩), b, hb, c, rfl⟩
          exact hf.2.2.2 a y p r hayf hp hrEq
    exact hmNotT (ZFSet.mem_sep.mpr ⟨hmA, ⟨h', hh'M⟩, hh'Approx,
      hh'dom.symm ▸ ZFSet.mem_insert _ _⟩)
  obtain ⟨F, hFM, hFpf, hFdom, hFiff⟩ := hmkFunc A hA (hTeqA ▸ fun _ h ↦ h)
  refine ⟨F, hFM, hFpf, hFdom, fun a haA ↦ ?_⟩
  have haDom : a.1 ∈ ZFSet.pfaDm F := hFdom.symm ▸ haA
  have hpa : ZFSet.pair a.1 (ZFSet.zfApp F a.1) ∈ F := ZFSet.pair_zfApp_mem haDom
  obtain ⟨_, f, hf, hapf⟩ := (hFiff a.1 (ZFSet.zfApp F a.1)).mp hpa
  have hpredM : ZFSet.predRel A E a.1 ∈ M := hM.predRel_mem hA hE a.2
  have hrEq : ZFSet.zfRestrict F (ZFSet.predRel A E a.1) =
      ZFSet.zfRestrict f.1 (ZFSet.predRel A E a.1) := by
    ext q; simp only [ZFSet.mem_zfRestrict_iff]
    constructor
    · rintro ⟨hqF, b, hb, c, rfl⟩
      obtain ⟨hbA, hba⟩ := ZFSet.mem_predRel_iff.mp hb
      obtain ⟨_, f', hf', hqf'⟩ := (hFiff b c).mp hqF
      have hbDomf : b ∈ ZFSet.pfaDm f.1 :=
        hf.2.2.1 a ⟨b, htr.mem_of_mem hA hbA⟩ (ZFSet.pfa_mem_dom_i.mpr ⟨_, hapf⟩) hbA hba
      obtain ⟨c', hbc'⟩ := ZFSet.pfa_mem_dom_i.mp hbDomf
      exact ⟨(hagree f' f hf' hf b c c' hqf' hbc') ▸ hbc', b, hb, c, rfl⟩
    · rintro ⟨hqf, b, hb, c, rfl⟩
      exact ⟨(hFiff b c).mpr ⟨(ZFSet.mem_predRel_iff.mp hb).1, f, hf, hqf⟩, b, hb, c, rfl⟩
  exact hf.2.2.2 a ⟨_, hM.zfApp_mem hFM⟩ ⟨_, hpredM⟩ ⟨_, hM.zfRestrict_mem hFM hpredM⟩ hapf rfl hrEq

/-- **Internal Ranking Function Theorem**: every internally well-founded relation `(A, E) ∈ M`
in a transitive $\mathrm{ZF}$-model `M` is genuinely `WellFounded` in `V`! -/
theorem IsZFModel.wellFounded_of_isModelWellFounded {M : ZFClass.{u}} (hM : M.IsZFModel)
    {A E : ZFSet.{u}} (hA : A ∈ M) (hE : E ∈ M) (hwf : IsModelWellFounded M A E) :
    WellFounded (fun x y : A ↦ ZFSet.pair x.1 y.1 ∈ E) := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let hcomp := hM.satisfiesComprehension
  let G : M → M → M → Prop := fun _ h y ↦
    ∀ z : M, z.1 ∈ y.1 ↔ ∃ b c : M, ZFSet.pair b.1 c.1 ∈ h.1 ∧ (z.1 = c.1 ∨ z.1 ∈ c.1)
  have hdefG : ModelDef M 3 (fun xs ↦ G (xs 0) (xs 1) (xs 2)) :=
    ModelDef.congr (fun xs ↦ by simp [G, Function.comp_apply, Subtype.ext_iff]) <|
      ModelDef.all ((ModelDef.of_mem 0 3).iff (ModelDef.ex (ModelDef.ex
        (((uDef_pairMem.toModelDef htr).relabel ![1, 0, 4]).and
          ((ModelDef.of_eq 2 0).or (ModelDef.of_mem 2 0))))))
  have htot : ∀ a : M, a.1 ∈ A → ∀ h : M, ZFSet.IsZFPartialFunc h.1 →
      ZFSet.pfaDm h.1 = ZFSet.predRel A E a.1 → ∃! y : M, G a h y := by
    intro _ _ h _ _
    let ran := ZFSet.pfaRn h.1
    have hranM : ran ∈ M := hM.zfRan_mem h.2
    let y : ZFSet.{u} := ran ∪ ran.sUnion
    have hyM : y ∈ M := hrud.union_mem hranM (hrud.sUnion_mem hranM)
    refine ⟨⟨y, hyM⟩, fun z ↦ ?_, fun y' hy' ↦ Subtype.ext (ZFSet.ext fun z ↦ ?_)⟩
    · simp only [y, ZFSet.mem_union, ZFSet.mem_sUnion, ran, ZFSet.pfa_mem_ran_i]
      constructor
      · rintro (⟨b, hbz⟩ | ⟨c, ⟨b, hbc⟩, hzc⟩)
        · exact ⟨⟨b, pfa_pairL_mem htr (htr.mem_of_mem h.2 hbz)⟩, z, hbz, .inl rfl⟩
        · exact ⟨⟨b, pfa_pairL_mem htr (htr.mem_of_mem h.2 hbc)⟩,
            ⟨c, pfa_pairR_mem htr (htr.mem_of_mem h.2 hbc)⟩, hbc, .inr hzc⟩
      · rintro ⟨b, c, hbc, hzc⟩
        exact hzc.elim (fun e ↦ .inl ⟨b.1, e ▸ hbc⟩) fun hm ↦ .inr ⟨c.1, ⟨b.1, hbc⟩, hm⟩
    · constructor
      · intro hz
        obtain ⟨b, c, hbc, hzc⟩ := (hy' ⟨z, htr.mem_of_mem y'.2 hz⟩).mp hz
        exact ZFSet.mem_union.mpr (hzc.elim
          (fun e ↦ by
            change z = c.1 at e
            exact .inl (ZFSet.pfa_mem_ran_i.mpr ⟨b.1, e ▸ hbc⟩))
          (fun hm ↦ .inr (ZFSet.mem_sUnion.mpr ⟨c.1, ZFSet.pfa_mem_ran_i.mpr ⟨b.1, hbc⟩, hm⟩)))
      · intro hz
        have hzM : z ∈ M := htr.mem_of_mem hyM hz
        rcases ZFSet.mem_union.mp hz with h1 | h2
        · obtain ⟨b, hbz⟩ := ZFSet.pfa_mem_ran_i.mp h1
          exact (hy' ⟨z, hzM⟩).mpr ⟨⟨b, pfa_pairL_mem htr (htr.mem_of_mem h.2 hbz)⟩, ⟨z, hzM⟩,
            hbz, .inl rfl⟩
        · obtain ⟨c, hc, hzc⟩ := ZFSet.mem_sUnion.mp h2
          obtain ⟨b, hbc⟩ := ZFSet.pfa_mem_ran_i.mp hc
          exact (hy' ⟨z, hzM⟩).mpr ⟨⟨b, pfa_pairL_mem htr (htr.mem_of_mem h.2 hbc)⟩,
            ⟨c, pfa_pairR_mem htr (htr.mem_of_mem h.2 hbc)⟩, hbc, .inr hzc⟩
  obtain ⟨F, hFM, hFpf, hFdom, hFG⟩ := hM.exists_wfRec hA hE hwf hdefG htot
  refine Subrelation.wf (r := InvImage (· < ·) (fun x : A ↦ (ZFSet.zfApp F x.1).rank))
    (fun {x y} hxy ↦ ?_) (InvImage.wf _ wellFounded_lt)
  have hyM : y.1 ∈ M := htr.mem_of_mem hA y.2
  have hxM : x.1 ∈ M := htr.mem_of_mem hA x.2
  have hxF : ZFSet.pair x.1 (ZFSet.zfApp F x.1) ∈ F :=
    ZFSet.pair_zfApp_mem (hFdom.symm ▸ x.2)
  have hxRest : ZFSet.pair x.1 (ZFSet.zfApp F x.1) ∈ ZFSet.zfRestrict F (ZFSet.predRel A E y.1) :=
    ZFSet.pair_mem_zfRestrict_iff.mpr ⟨hxF, ZFSet.mem_predRel_iff.mpr ⟨x.2, hxy⟩⟩
  have hmem : ZFSet.zfApp F x.1 ∈ ZFSet.zfApp F y.1 :=
    (hFG ⟨y.1, hyM⟩ y.2 ⟨ZFSet.zfApp F x.1, hM.zfApp_mem hFM⟩).mpr
      ⟨⟨x.1, hxM⟩, ⟨ZFSet.zfApp F x.1, hM.zfApp_mem hFM⟩, hxRest, .inl rfl⟩
  exact ZFSet.rank_lt_of_mem hmem

/-- In a transitive $\mathrm{ZFC}$-model `M`, absence of `E`-descending `ω`-sequences in `M`
implies internal well-foundedness `IsModelWellFounded M A E`. -/
theorem IsZFCModel.isModelWellFounded_of_no_desc_seq {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {A E : ZFSet.{u}} (hE : E ∈ M)
    (hno : ¬ ∃ f ∈ M, ZFSet.IsFunc Ordinal.omega0.toZFSet A f ∧
      ∀ n : ℕ, ZFSet.pair (ZFSet.zfApp f ((n + 1 : ℕ) : Ordinal.{u}).toZFSet)
        (ZFSet.zfApp f (n : Ordinal.{u}).toZFSet) ∈ E) :
    IsModelWellFounded M A E := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  intro S hSM hSA ⟨x₀, hx₀⟩
  by_contra! hnoMin
  let P := (powersetM M S).sep (fun T ↦ ∃ z, z ∈ T)
  have hPM : P ∈ M := (ModelDef.congr (fun xs ↦
    ⟨fun ⟨z, hz⟩ ↦ ⟨⟨z, htr.mem_of_mem (xs 0).2 hz⟩, hz⟩,
     fun ⟨z, hz⟩ ↦ ⟨z.1, hz⟩⟩) (ModelDef.ex (ModelDef.of_mem 0 1))).sep_mem
      htr hZF.satisfiesComprehension (hZF.powersetM_mem hSM)
  have h0notP : (∅ : ZFSet.{u}) ∉ P := fun h0 ↦
    let ⟨_, z, hz⟩ := ZFSet.mem_sep.mp h0; ZFSet.notMem_empty z hz
  obtain ⟨ch, hchM, hchF, hchMem⟩ := hM.satisfiesChoice P hPM h0notP
  let predS : ZFSet.{u} → ZFSet.{u} := fun x ↦ S.sep (fun b ↦ ZFSet.pair b x ∈ E)
  have hpredSM : ∀ x ∈ S, predS x ∈ P := fun x hx ↦
    ZFSet.mem_sep.mpr ⟨mem_powersetM_iff.mpr ⟨ZFSet.sep_subset,
        hZF.predRel_mem hSM hE (htr.mem_of_mem hSM hx)⟩,
      let ⟨b, hb, hbx⟩ := hnoMin x hx; ⟨b, ZFSet.mem_sep.mpr ⟨hb, hbx⟩⟩⟩
  have hdefPredS : ModelDef M 2 (fun xs ↦ (xs 1).1 = predS (xs 0).1) :=
    ModelDef.congr (fun xs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨fun h z ↦ by simp [h, predS, ZFSet.mem_sep], fun h ↦ ZFSet.ext fun z ↦ by
        rw [ZFSet.mem_sep]
        exact ⟨fun hz ↦ (h ⟨z, htr.mem_of_mem (xs 1).2 hz⟩).mp hz,
          fun hz ↦ (h ⟨z, htr.mem_of_mem hSM hz.1⟩).mpr hz⟩⟩) <|
      ModelDef.all ((ModelDef.of_mem 0 2).iff
        ((ModelDef.of_mem_const 0 ⟨S, hSM⟩).and (mDef_pairMem_const htr ⟨E, hE⟩ 0 1)))
  let Step : M → M → Prop := fun x y ↦
    (x.1 ∈ S ∧ ∃ t : M, t.1 = predS x.1 ∧ ZFSet.pair t.1 y.1 ∈ ch) ∨ (x.1 ∉ S ∧ y.1 = x.1)
  have hdefStep : ModelDef M 2 (fun xs ↦ Step (xs 0) (xs 1)) :=
    ModelDef.congr (fun xs ↦ by simp [Step, Function.comp_apply, Subtype.ext_iff]) <|
      ((ModelDef.of_mem_const 0 ⟨S, hSM⟩).and (ModelDef.ex ((hdefPredS.relabel ![1, 0]).and
        (mDef_pairMem_const htr ⟨ch, hchM⟩ 0 2)))).or
      ((ModelDef.of_mem_const 0 ⟨S, hSM⟩).not.and (ModelDef.of_eq 1 0))
  have huniqStep : ∀ x : M, ∃! y : M, Step x y := by
    intro x
    by_cases hx : x.1 ∈ S
    · have htP := hpredSM x.1 hx
      obtain ⟨y, hty, hyu⟩ := hchF.2 (predS x.1) htP
      have hyM : y ∈ M := pfa_pairR_mem htr (htr.mem_of_mem hchM hty)
      refine ⟨⟨y, hyM⟩, .inl ⟨hx, ⟨_, htr.mem_of_mem hPM htP⟩, rfl, hty⟩, fun y' hy' ↦ ?_⟩
      rcases hy' with ⟨_, t, htEq, hty'⟩ | ⟨hnx, _⟩
      · exact Subtype.ext (hyu y'.1 (htEq ▸ hty'))
      · exact (hnx hx).elim
    · refine ⟨x, .inr ⟨hx, rfl⟩, fun y' hy' ↦ ?_⟩
      rcases hy' with ⟨hx', _⟩ | ⟨_, hEq⟩
      · exact (hx hx').elim
      · exact Subtype.ext hEq
  obtain ⟨F, hFM, hFpf, hFdom, hF0, hFstep⟩ :=
    hZF.exists_nat_rec (htr.mem_of_mem hSM hx₀) hdefStep huniqStep
  have hFinS : ∀ n : ℕ, ZFSet.zfApp F (n : Ordinal.{u}).toZFSet ∈ S := by
    intro n; induction n with
    | zero =>
      simp only [Nat.cast_zero, ZFSet.zfApp_eq_of_pair_mem hFpf hF0]
      exact hx₀
    | succ k ih =>
      have hdk : (k : Ordinal.{u}).toZFSet ∈ ZFSet.pfaDm F := by
        rw [hFdom, Ordinal.toZFSet_mem_toZFSet_iff]; exact Ordinal.natCast_lt_omega0 k
      have hdk1 : ((k + 1 : ℕ) : Ordinal.{u}).toZFSet ∈ ZFSet.pfaDm F := by
        rw [hFdom, Ordinal.toZFSet_mem_toZFSet_iff]; exact Ordinal.natCast_lt_omega0 (k + 1)
      rcases hFstep k ⟨_, hZF.zfApp_mem hFM⟩ ⟨_, hZF.zfApp_mem hFM⟩
          (ZFSet.pair_zfApp_mem hdk) (ZFSet.pair_zfApp_mem hdk1) with
        ⟨_, t, htEq, hty⟩ | ⟨hnx, _⟩
      · have htEq' : t.1 =
            S.sep (fun b ↦ ZFSet.pair b (ZFSet.zfApp F (k : Ordinal.{u}).toZFSet) ∈ E) := htEq
        have hmem := htEq' ▸ hchMem t.1 (htEq.symm ▸ hpredSM _ ih) _ hty
        exact (ZFSet.mem_sep.mp hmem).1
      · exact (hnx ih).elim
  refine hno ⟨F, hFM, ZFSet.isFunc_iff_partialFunc.mpr ⟨hFpf, hFdom, fun b hb ↦ ?_⟩, fun n ↦ ?_⟩
  · obtain ⟨a, hab⟩ := ZFSet.pfa_mem_ran_i.mp hb
    have haω : a ∈ Ordinal.omega0.toZFSet := hFdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨b, hab⟩
    obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp haω
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
    exact hSA (ZFSet.zfApp_eq_of_pair_mem hFpf hab ▸ hFinS n)
  · have hdk : (n : Ordinal.{u}).toZFSet ∈ ZFSet.pfaDm F := by
      rw [hFdom, Ordinal.toZFSet_mem_toZFSet_iff]; exact Ordinal.natCast_lt_omega0 n
    have hdk1 : ((n + 1 : ℕ) : Ordinal.{u}).toZFSet ∈ ZFSet.pfaDm F := by
      rw [hFdom, Ordinal.toZFSet_mem_toZFSet_iff]; exact Ordinal.natCast_lt_omega0 (n + 1)
    rcases hFstep n ⟨_, hZF.zfApp_mem hFM⟩ ⟨_, hZF.zfApp_mem hFM⟩
        (ZFSet.pair_zfApp_mem hdk) (ZFSet.pair_zfApp_mem hdk1) with
      ⟨_, t, htEq, hty⟩ | ⟨hnx, _⟩
    · have htEq' : t.1 =
          S.sep (fun b ↦ ZFSet.pair b (ZFSet.zfApp F (n : Ordinal.{u}).toZFSet) ∈ E) := htEq
      have hmem := htEq' ▸ hchMem t.1 (htEq.symm ▸ hpredSM _ (hFinS n)) _ hty
      exact (ZFSet.mem_sep.mp hmem).2
    · exact (hnx (hFinS n)).elim

/-! ### 5. Internal Mostowski Collapse, Rank Slices, and Check Names -/

/-- **Internal Mostowski Collapse** in any transitive $\mathrm{ZF}$-model `M`: every internally
well-founded extensional structure `(A, E) ∈ M` collapses in `M` to a transitive set `T ∈ M` via
a bijection `π ∈ M` preserving `E ↔ ∈`. -/
theorem IsZFModel.exists_mostowski_collapse {M : ZFClass.{u}} (hM : M.IsZFModel)
    {A E : ZFSet.{u}} (hA : A ∈ M) (hE : E ∈ M)
    (hwf : IsModelWellFounded M A E)
    (hext : ∀ a ∈ A, ∀ b ∈ A, (∀ c ∈ A, ZFSet.pair c a ∈ E ↔ ZFSet.pair c b ∈ E) → a = b) :
    ∃ T ∈ M, T.IsTransitive ∧ ∃ π ∈ M, ZFSet.IsZFBijection A T π ∧
      ∀ a ∈ A, ∀ b ∈ A, ZFSet.pair a b ∈ E ↔ ZFSet.zfApp π a ∈ ZFSet.zfApp π b := by
  let htr := hM.isTransitiveClass
  have hwfV := hM.wellFounded_of_isModelWellFounded hA hE hwf
  have hdefG : ModelDef M 3 (fun xs ↦ (xs 2).1 = ZFSet.pfaRn (xs 1).1) :=
    (uDef_isRan.toModelDef htr).relabel ![1, 2]
  have htot : ∀ a : M, a.1 ∈ A → ∀ h : M, ZFSet.IsZFPartialFunc h.1 →
      ZFSet.pfaDm h.1 = ZFSet.predRel A E a.1 → ∃! y : M, y.1 = ZFSet.pfaRn h.1 :=
    fun _ _ h _ _ ↦ ⟨⟨_, hM.zfRan_mem h.2⟩, rfl, fun _ hy ↦ Subtype.ext hy⟩
  obtain ⟨π, hπM, hπpf, hπdom, hπrec⟩ :=
    hM.exists_wfRec (G := fun _ h y ↦ y.1 = ZFSet.pfaRn h.1) hA hE hwf hdefG htot
  have hπEq : ∀ a : A, ∀ z : ZFSet.{u}, z ∈ ZFSet.zfApp π a.1 ↔
      ∃ b : A, ZFSet.pair b.1 a.1 ∈ E ∧ z = ZFSet.zfApp π b.1 := by
    intro a z
    have h1 : ZFSet.zfApp π a.1 =
        ZFSet.pfaRn (ZFSet.zfRestrict π (ZFSet.predRel A E a.1)) :=
      hπrec ⟨a.1, htr.mem_of_mem hA a.2⟩ a.2
    rw [h1, ZFSet.pfa_mem_ran_i]
    constructor
    · rintro ⟨b, hbz⟩
      obtain ⟨hbzπ, hb⟩ := ZFSet.pair_mem_zfRestrict_iff.mp hbz
      obtain ⟨hbA, hba⟩ := ZFSet.mem_predRel_iff.mp hb
      exact ⟨⟨b, hbA⟩, hba, (ZFSet.zfApp_eq_of_pair_mem hπpf hbzπ).symm⟩
    · rintro ⟨b, hba, rfl⟩
      exact ⟨b.1, ZFSet.pair_mem_zfRestrict_iff.mpr
        ⟨ZFSet.pair_zfApp_mem (hπdom.symm ▸ b.2), ZFSet.mem_predRel_iff.mpr ⟨b.2, hba⟩⟩⟩
  have hinj : ∀ a b : A, ZFSet.zfApp π a.1 = ZFSet.zfApp π b.1 → a = b := by
    intro a
    induction a using hwfV.induction with
    | h a ih =>
      intro b hab
      refine Subtype.ext (hext a.1 a.2 b.1 b.2 fun c hcA ↦ ⟨fun hca ↦ ?_, fun hcb ↦ ?_⟩)
      · have hmem : ZFSet.zfApp π c ∈ ZFSet.zfApp π b.1 :=
          hab ▸ (hπEq a _).mpr ⟨⟨c, hcA⟩, hca, rfl⟩
        obtain ⟨d, hdb, hcd⟩ := (hπEq b _).mp hmem
        have hcEq : c = d.1 := congrArg Subtype.val (ih ⟨c, hcA⟩ hca d hcd)
        exact hcEq ▸ hdb
      · have hmem : ZFSet.zfApp π c ∈ ZFSet.zfApp π a.1 :=
          hab.symm ▸ (hπEq b _).mpr ⟨⟨c, hcA⟩, hcb, rfl⟩
        obtain ⟨d, hda, hcd⟩ := (hπEq a _).mp hmem
        have hcEq : d.1 = c := congrArg Subtype.val (ih d hda ⟨c, hcA⟩ hcd.symm)
        exact hcEq ▸ hda
  let T := ZFSet.pfaRn π
  have hTM : T ∈ M := hM.zfRan_mem hπM
  have hTtr : T.IsTransitive := by
    intro y hy z hzy
    obtain ⟨a, hay⟩ := ZFSet.pfa_mem_ran_i.mp hy
    have haA : a ∈ A := hπdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨y, hay⟩
    have hyEq : y = ZFSet.zfApp π a := (ZFSet.zfApp_eq_of_pair_mem hπpf hay).symm
    obtain ⟨b, _, rfl⟩ := (hπEq ⟨a, haA⟩ z).mp (hyEq ▸ hzy)
    exact ZFSet.pfa_mem_ran_i.mpr ⟨b.1, ZFSet.pair_zfApp_mem (hπdom.symm ▸ b.2)⟩
  have hπBij : ZFSet.IsZFBijection A T π := by
    refine ⟨ZFSet.isFunc_iff_partialFunc.mpr ⟨hπpf, hπdom, fun _ h ↦ h⟩,
      fun a₁ ha₁ a₂ ha₂ y h1 h2 ↦ ?_, fun y hy ↦ ?_⟩
    · have e1 := ZFSet.zfApp_eq_of_pair_mem hπpf h1
      have e2 := ZFSet.zfApp_eq_of_pair_mem hπpf h2
      exact congrArg Subtype.val (hinj ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ (e1.trans e2.symm))
    · obtain ⟨a, hay⟩ := ZFSet.pfa_mem_ran_i.mp hy
      exact ⟨a, hπdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨y, hay⟩, hay⟩
  refine ⟨T, hTM, hTtr, π, hπM, hπBij, fun a ha b hb ↦ ⟨fun hab ↦ ?_, fun hmem ↦ ?_⟩⟩
  · exact (hπEq ⟨b, hb⟩ _).mpr ⟨⟨a, ha⟩, hab, rfl⟩
  · obtain ⟨c, hcb, hac⟩ := (hπEq ⟨b, hb⟩ _).mp hmem
    have haEq : a = c.1 := congrArg Subtype.val (hinj ⟨a, ha⟩ c hac)
    exact haEq ▸ hcb

/-- **Internal Ordinal Collapse** in any transitive $\mathrm{ZF}$-model `M` (without requiring
`M` to contain all ambient ordinals): every internally well-ordered `(B, R) ∈ M` is
order-isomorphic in `M` to a unique von Neumann ordinal `ξ.toZFSet ∈ M`. -/
theorem IsZFModel.pfa_ord_relIso {M : ZFClass.{u}} (hM : M.IsZFModel) {B R : ZFSet.{u}}
    (hB : B ∈ M) (hR : R ∈ M)
    (hwf : IsModelWellFounded M B R)
    (htrans : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B,
      ZFSet.pair a b ∈ R → ZFSet.pair b c ∈ R → ZFSet.pair a c ∈ R)
    (htri : ∀ a ∈ B, ∀ b ∈ B, ZFSet.pair a b ∈ R ∨ a = b ∨ ZFSet.pair b a ∈ R) :
    ∃ ξ : Ordinal.{u}, ξ.toZFSet ∈ M ∧ ∃ f ∈ M, ZFSet.IsZFOrdRelIso f ξ.toZFSet B R := by
  have hirrefl : ∀ a ∈ B, ZFSet.pair a a ∉ R := fun a ha haa ↦ by
    obtain ⟨m, hm, hmin⟩ := hwf {a} (hM.isRudimentaryClosed.singleton_mem
      (hM.isTransitiveClass.mem_of_mem hB ha)) (fun z hz ↦ ZFSet.mem_singleton.mp hz ▸ ha)
      ⟨a, ZFSet.mem_singleton.mpr rfl⟩
    rw [ZFSet.mem_singleton.mp hm] at hmin
    exact hmin a (ZFSet.mem_singleton.mpr rfl) haa
  have hext : ∀ a ∈ B, ∀ b ∈ B, (∀ c ∈ B, ZFSet.pair c a ∈ R ↔ ZFSet.pair c b ∈ R) → a = b := by
    intro a ha b hb hiff
    rcases htri a ha b hb with hab | rfl | hba
    · exact (hirrefl a ha ((hiff a ha).mpr hab)).elim
    · rfl
    · exact (hirrefl b hb ((hiff b hb).mp hba)).elim
  obtain ⟨T, hTM, hTtr, π, hπM, hπBij, hπIso⟩ :=
    hM.exists_mostowski_collapse hB hR hwf hext
  have hTord : T.IsOrdinal := by
    rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
    refine ⟨hTtr, fun y hy z hzy w hwz ↦ ?_⟩
    obtain ⟨b, hbB, hby⟩ := hπBij.2.2 y hy
    obtain ⟨c, hcB, hcz⟩ := hπBij.2.2 z (hTtr y hy hzy)
    obtain ⟨d, hdB, hdw⟩ := hπBij.2.2 w (hTtr z (hTtr y hy hzy) hwz)
    have hzy' : ZFSet.pair c b ∈ R := (hπIso c hcB b hbB).mpr
      ((ZFSet.zfApp_eq_of_pair_mem hπBij.1.isZFPartialFunc hcz).symm ▸
       (ZFSet.zfApp_eq_of_pair_mem hπBij.1.isZFPartialFunc hby).symm ▸ hzy)
    have hwz' : ZFSet.pair d c ∈ R := (hπIso d hdB c hcB).mpr
      ((ZFSet.zfApp_eq_of_pair_mem hπBij.1.isZFPartialFunc hdw).symm ▸
       (ZFSet.zfApp_eq_of_pair_mem hπBij.1.isZFPartialFunc hcz).symm ▸ hwz)
    have hwb' : ZFSet.pair d b ∈ R := htrans d hdB c hcB b hbB hwz' hzy'
    exact (ZFSet.zfApp_eq_of_pair_mem hπBij.1.isZFPartialFunc hdw) ▸
      (ZFSet.zfApp_eq_of_pair_mem hπBij.1.isZFPartialFunc hby) ▸ (hπIso d hdB b hbB).mp hwb'
  let f := ZFSet.pfaIv T B π
  have hfM : f ∈ M := hM.pfaInv_mem hTM hB hπM
  have hfBij : ZFSet.IsZFBijection T B f := ZFSet.pfaIv_isZFBij hπBij
  refine ⟨T.rank, hTord.toZFSet_rank_eq.symm ▸ hTM, f, hfM, ?_⟩
  rw [hTord.toZFSet_rank_eq]
  refine ⟨hTord, hfBij.1, hfBij.2.2, fun u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ h1 h2 ↦ ?_⟩
  have h1' := (ZFSet.pair_mem_zfInv_iff.mp h1).2.2
  have h2' := (ZFSet.pair_mem_zfInv_iff.mp h2).2.2
  rw [← ZFSet.zfApp_eq_of_pair_mem hπBij.1.isZFPartialFunc h1',
    ← ZFSet.zfApp_eq_of_pair_mem hπBij.1.isZFPartialFunc h2']
  exact (hπIso v₁ hv₁ v₂ hv₂).symm

/-- Every set `x ∈ M` in a transitive $\mathrm{ZF}$-model `M` has its von Neumann rank ordinal
`x.rank.toZFSet ∈ M`. -/
theorem IsZFModel.pfa_rank_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {x : ZFSet.{u}}
    (hx : x ∈ M) : x.rank.toZFSet ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let A := ZFSet.trcl {x}
  have hAM : A ∈ M := hM.trcl_mem (hrud.singleton_mem hx)
  let E := ZFSet.epsRel A
  have hEM : E ∈ M := hM.epsRel_mem hAM
  have hwfV : WellFounded (fun u v : A ↦ ZFSet.pair u.1 v.1 ∈ E) := ZFSet.wellFounded_epsRel A
  let G : M → M → M → Prop := fun _ h y ↦
    ∀ z : M, z.1 ∈ y.1 ↔ ∃ b c : M, ZFSet.pair b.1 c.1 ∈ h.1 ∧ (z.1 = c.1 ∨ z.1 ∈ c.1)
  have hdefG : ModelDef M 3 (fun xs ↦ G (xs 0) (xs 1) (xs 2)) :=
    ModelDef.congr (fun xs ↦ by simp [G, Function.comp_apply, Subtype.ext_iff]) <|
      ModelDef.all ((ModelDef.of_mem 0 3).iff (ModelDef.ex (ModelDef.ex
        (((uDef_pairMem.toModelDef htr).relabel ![1, 0, 4]).and
          ((ModelDef.of_eq 2 0).or (ModelDef.of_mem 2 0))))))
  have htot : ∀ a : M, a.1 ∈ A → ∀ h : M, ZFSet.IsZFPartialFunc h.1 →
      ZFSet.pfaDm h.1 = ZFSet.predRel A E a.1 → ∃! y : M, G a h y := by
    intro _ _ h _ _
    let ran := ZFSet.pfaRn h.1
    have hranM : ran ∈ M := hM.zfRan_mem h.2
    let y : ZFSet.{u} := ran ∪ ran.sUnion
    have hyM : y ∈ M := hrud.union_mem hranM (hrud.sUnion_mem hranM)
    refine ⟨⟨y, hyM⟩, fun z ↦ ?_, fun y' hy' ↦ Subtype.ext (ZFSet.ext fun z ↦ ?_)⟩
    · simp only [y, ZFSet.mem_union, ZFSet.mem_sUnion, ran, ZFSet.pfa_mem_ran_i]
      constructor
      · rintro (⟨b, hbz⟩ | ⟨c, ⟨b, hbc⟩, hzc⟩)
        · exact ⟨⟨b, pfa_pairL_mem htr (htr.mem_of_mem h.2 hbz)⟩, z, hbz, .inl rfl⟩
        · exact ⟨⟨b, pfa_pairL_mem htr (htr.mem_of_mem h.2 hbc)⟩,
            ⟨c, pfa_pairR_mem htr (htr.mem_of_mem h.2 hbc)⟩, hbc, .inr hzc⟩
      · rintro ⟨b, c, hbc, hzc⟩
        exact hzc.elim (fun e ↦ .inl ⟨b.1, e ▸ hbc⟩) fun hm ↦ .inr ⟨c.1, ⟨b.1, hbc⟩, hm⟩
    · constructor
      · intro hz
        obtain ⟨b, c, hbc, hzc⟩ := (hy' ⟨z, htr.mem_of_mem y'.2 hz⟩).mp hz
        exact ZFSet.mem_union.mpr (hzc.elim
          (fun e ↦ by
            change z = c.1 at e
            exact .inl (ZFSet.pfa_mem_ran_i.mpr ⟨b.1, e ▸ hbc⟩))
          (fun hm ↦ .inr (ZFSet.mem_sUnion.mpr ⟨c.1, ZFSet.pfa_mem_ran_i.mpr ⟨b.1, hbc⟩, hm⟩)))
      · intro hz
        have hzM : z ∈ M := htr.mem_of_mem hyM hz
        rcases ZFSet.mem_union.mp hz with h1 | h2
        · obtain ⟨b, hbz⟩ := ZFSet.pfa_mem_ran_i.mp h1
          exact (hy' ⟨z, hzM⟩).mpr ⟨⟨b, pfa_pairL_mem htr (htr.mem_of_mem h.2 hbz)⟩, ⟨z, hzM⟩,
            hbz, .inl rfl⟩
        · obtain ⟨c, hc, hzc⟩ := ZFSet.mem_sUnion.mp h2
          obtain ⟨b, hbc⟩ := ZFSet.pfa_mem_ran_i.mp hc
          exact (hy' ⟨z, hzM⟩).mpr ⟨⟨b, pfa_pairL_mem htr (htr.mem_of_mem h.2 hbc)⟩,
            ⟨c, pfa_pairR_mem htr (htr.mem_of_mem h.2 hbc)⟩, hbc, .inr hzc⟩
  obtain ⟨F, hFM, hFpf, hFdom, hFG⟩ :=
    hM.exists_wfRec hAM hEM (isModelWellFounded_of_wellFounded M hwfV) hdefG htot
  have hval : ∀ a : A, ZFSet.zfApp F a.1 = a.1.rank.toZFSet := by
    intro a
    induction a using hwfV.induction with
    | h a ih =>
      have haM : a.1 ∈ M := htr.mem_of_mem hAM a.2
      ext z; rw [Ordinal.mem_toZFSet_iff]
      constructor
      · intro hz
        have hzM : z ∈ M := htr.mem_of_mem (hM.zfApp_mem hFM) hz
        obtain ⟨b, c, hbc, hzc⟩ := (hFG ⟨a.1, haM⟩ a.2 ⟨z, hzM⟩).mp hz
        obtain ⟨hbcF, hbPred⟩ := ZFSet.pair_mem_zfRestrict_iff.mp hbc
        obtain ⟨hbA, hbaE⟩ := ZFSet.mem_predRel_iff.mp hbPred
        have hba : b.1 ∈ a.1 := (ZFSet.pair_mem_epsRel_iff.mp hbaE).2.2
        have hcEq : c.1 = b.1.rank.toZFSet :=
          (ZFSet.zfApp_eq_of_pair_mem hFpf hbcF).symm.trans (ih ⟨b.1, hbA⟩ hbaE)
        rw [hcEq] at hzc
        rcases hzc with rfl | hzm
        · exact ⟨b.1.rank, ZFSet.rank_lt_of_mem hba, rfl⟩
        · obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hzm
          exact ⟨γ, hγ.trans (ZFSet.rank_lt_of_mem hba), rfl⟩
      · rintro ⟨γ, hγ, rfl⟩
        have hex : ∃ b ∈ a.1, γ ≤ b.rank := by
          by_contra! hlt
          exact hγ.not_ge (ZFSet.rank_le_iff.mpr fun b hb ↦ hlt b hb)
        obtain ⟨b, hba, hγb⟩ := hex
        have hbA : b ∈ A := (ZFSet.isTransitive_trcl {x}) a.1 a.2 hba
        have hbaE : ZFSet.pair b a.1 ∈ E := ZFSet.pair_mem_epsRel_iff.mpr ⟨hbA, a.2, hba⟩
        have hbApp : ZFSet.zfApp F b = b.rank.toZFSet := ih ⟨b, hbA⟩ hbaE
        have hbRest : ZFSet.pair b b.rank.toZFSet ∈ ZFSet.zfRestrict F (ZFSet.predRel A E a.1) :=
          ZFSet.pair_mem_zfRestrict_iff.mpr
            ⟨hbApp ▸ ZFSet.pair_zfApp_mem (hFdom.symm ▸ hbA),
              ZFSet.mem_predRel_iff.mpr ⟨hbA, hbaE⟩⟩
        have hbRankM : b.rank.toZFSet ∈ M := hbApp ▸ hM.zfApp_mem hFM
        have hγM : γ.toZFSet ∈ M := hγb.eq_or_lt.elim (fun e ↦ e ▸ hbRankM)
          (fun hlt ↦ hM.ord_mem_of_lt hlt hbRankM)
        refine (hFG ⟨a.1, haM⟩ a.2 ⟨γ.toZFSet, hγM⟩).mpr
          ⟨⟨b, htr.mem_of_mem hAM hbA⟩, ⟨b.rank.toZFSet, hbRankM⟩, hbRest, ?_⟩
        exact hγb.eq_or_lt.imp (congrArg Ordinal.toZFSet) Ordinal.toZFSet_mem_toZFSet_iff.mpr
  have hxA : x ∈ A := ZFSet.subset_trcl {x} (ZFSet.mem_singleton.mpr rfl)
  exact hval ⟨x, hxA⟩ ▸ hM.zfApp_mem hFM

/-- For every ordinal `α` with `α.toZFSet ∈ M` in a transitive $\mathrm{ZF}$-model `M`, the rank
slice `rankSlice M α` ($V_\alpha^M$) belongs to `M`. -/
theorem IsZFModel.pfa_rSlice_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {α : Ordinal.{u}}
    (hα : α.toZFSet ∈ M) : rankSlice M α ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let A := (α + 1).toZFSet
  have hAM : A ∈ M := hM.succ_ord_mem hα
  let E := ZFSet.epsRel A
  have hEM : E ∈ M := hM.epsRel_mem hAM
  have hwfV : WellFounded (fun u v : A ↦ ZFSet.pair u.1 v.1 ∈ E) := ZFSet.wellFounded_epsRel A
  let G : M → M → M → Prop := fun _ h y ↦
    ∀ z : M, z.1 ∈ y.1 ↔ ∃ b w : M, ZFSet.pair b.1 w.1 ∈ h.1 ∧ z.1 ⊆ w.1
  have hdefG : ModelDef M 3 (fun xs ↦ G (xs 0) (xs 1) (xs 2)) :=
    ModelDef.congr (fun xs ↦ by simp [G, Function.comp_apply]) <|
      ModelDef.all ((ModelDef.of_mem 0 3).iff (ModelDef.ex (ModelDef.ex
        (((uDef_pairMem.toModelDef htr).relabel ![1, 0, 4]).and
          ((uDef_sub.toModelDef htr).relabel ![2, 0])))))
  have htot : ∀ a : M, a.1 ∈ A → ∀ h : M, ZFSet.IsZFPartialFunc h.1 →
      ZFSet.pfaDm h.1 = ZFSet.predRel A E a.1 → ∃! y : M, G a h y := by
    intro _ _ h _ _
    let U := (ZFSet.pfaRn h.1).sUnion
    have hUM : U ∈ M := hrud.sUnion_mem (hM.zfRan_mem h.2)
    let y := (powersetM M U).sep (fun z ↦ ∃ b w : M, ZFSet.pair b.1 w.1 ∈ h.1 ∧ z ⊆ w.1)
    have hyM : y ∈ M := (ModelDef.congr (fun xs ↦ by simp [Function.comp_apply]) <|
      ModelDef.ex (ModelDef.ex ((mDef_pairMem_const htr h 1 0).and
        ((uDef_sub.toModelDef htr).relabel ![2, 0])))).sep_mem htr hM.satisfiesComprehension
        (hM.powersetM_mem hUM)
    refine ⟨⟨y, hyM⟩, fun z ↦ ?_, fun y' hy' ↦ Subtype.ext (ZFSet.ext fun z ↦ ?_)⟩
    · simp only [y, ZFSet.mem_sep, mem_powersetM_iff]
      refine ⟨fun ⟨_, ex⟩ ↦ ex, fun ⟨b, w, hbw, hzw⟩ ↦ ⟨⟨fun t htz ↦
        ZFSet.mem_sUnion.mpr ⟨w.1, ZFSet.pfa_mem_ran_i.mpr ⟨b.1, hbw⟩, hzw htz⟩, z.2⟩,
        b, w, hbw, hzw⟩⟩
    · constructor
      · intro hz
        obtain ⟨b, w, hbw, hzw⟩ := (hy' ⟨z, htr.mem_of_mem y'.2 hz⟩).mp hz
        change z ∈ y
        exact ZFSet.mem_sep.mpr ⟨mem_powersetM_iff.mpr
          ⟨fun t htz ↦ ZFSet.mem_sUnion.mpr ⟨w.1, ZFSet.pfa_mem_ran_i.mpr ⟨b.1, hbw⟩, hzw htz⟩,
            htr.mem_of_mem y'.2 hz⟩, b, w, hbw, hzw⟩
      · intro hz
        change z ∈ y at hz
        obtain ⟨_, b, w, hbw, hzw⟩ := ZFSet.mem_sep.mp hz
        exact (hy' ⟨z, htr.mem_of_mem hyM hz⟩).mpr ⟨b, w, hbw, hzw⟩
  obtain ⟨F, hFM, hFpf, hFdom, hFG⟩ :=
    hM.exists_wfRec hAM hEM (isModelWellFounded_of_wellFounded M hwfV) hdefG htot
  have hval : ∀ a : A, ZFSet.zfApp F a.1 = rankSlice M a.1.rank := by
    intro a
    induction a using hwfV.induction with
    | h a ih =>
      have haOrd : a.1.IsOrdinal := (ZFSet.isOrdinal_toZFSet (α + 1)).mem a.2
      have haM : a.1 ∈ M := htr.mem_of_mem hAM a.2
      ext z; rw [mem_rankSlice_iff, ZFSet.mem_vonNeumann]
      constructor
      · intro hz
        have hzM : z ∈ M := htr.mem_of_mem (hM.zfApp_mem hFM) hz
        obtain ⟨b, w, hbw, hzw⟩ := (hFG ⟨a.1, haM⟩ a.2 ⟨z, hzM⟩).mp hz
        obtain ⟨hbwF, hbPred⟩ := ZFSet.pair_mem_zfRestrict_iff.mp hbw
        obtain ⟨hbA, hbaE⟩ := ZFSet.mem_predRel_iff.mp hbPred
        have hba : b.1 ∈ a.1 := (ZFSet.pair_mem_epsRel_iff.mp hbaE).2.2
        have hwEq : w.1 = rankSlice M b.1.rank :=
          (ZFSet.zfApp_eq_of_pair_mem hFpf hbwF).symm.trans (ih ⟨b.1, hbA⟩ hbaE)
        rw [hwEq] at hzw
        have hlt : z.rank ≤ b.1.rank := ZFSet.subset_vonNeumann.mp fun t ht ↦
          (mem_rankSlice_iff.mp (hzw ht)).1
        exact ⟨hlt.trans_lt (ZFSet.rank_lt_of_mem hba), hzM⟩
      · rintro ⟨hza, hzM⟩
        have hbMem : z.rank.toZFSet ∈ a.1 :=
          haOrd.toZFSet_rank_eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hza
        have hbA : z.rank.toZFSet ∈ A :=
          (ZFSet.isOrdinal_toZFSet (α + 1)).isTransitive a.1 a.2 hbMem
        have hbaE : ZFSet.pair z.rank.toZFSet a.1 ∈ E :=
          ZFSet.pair_mem_epsRel_iff.mpr ⟨hbA, a.2, hbMem⟩
        have hwEq : ZFSet.zfApp F z.rank.toZFSet = rankSlice M z.rank := by
          simpa using ih ⟨z.rank.toZFSet, hbA⟩ hbaE
        have hbw : ZFSet.pair z.rank.toZFSet (rankSlice M z.rank) ∈
            ZFSet.zfRestrict F (ZFSet.predRel A E a.1) :=
          ZFSet.pair_mem_zfRestrict_iff.mpr
            ⟨hwEq ▸ ZFSet.pair_zfApp_mem (hFdom.symm ▸ hbA),
              ZFSet.mem_predRel_iff.mpr ⟨hbA, hbaE⟩⟩
        refine (hFG ⟨a.1, haM⟩ a.2 ⟨z, hzM⟩).mpr
          ⟨⟨z.rank.toZFSet, htr.mem_of_mem hAM hbA⟩,
           ⟨rankSlice M z.rank, hwEq ▸ hM.zfApp_mem hFM⟩, hbw, fun t htz ↦
            mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (ZFSet.rank_lt_of_mem htz),
              htr.mem_of_mem hzM htz⟩⟩
  have hαA : α.toZFSet ∈ A := Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_add_one α)
  have hEq := hval ⟨α.toZFSet, hαA⟩
  rw [Ordinal.rank_toZFSet] at hEq
  exact hEq ▸ hM.zfApp_mem hFM

/-- For every `one, x ∈ M` in a transitive $\mathrm{ZF}$-model `M`, `ZFSet.checkName one x ∈ M`. -/
theorem IsZFModel.pfa_check_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {one x : ZFSet.{u}}
    (hone : one ∈ M) (hx : x ∈ M) : ZFSet.checkName one x ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let A := ZFSet.trcl {x}
  have hAM : A ∈ M := hM.trcl_mem (hrud.singleton_mem hx)
  let E := ZFSet.epsRel A
  have hEM : E ∈ M := hM.epsRel_mem hAM
  have hwfV : WellFounded (fun u v : A ↦ ZFSet.pair u.1 v.1 ∈ E) := ZFSet.wellFounded_epsRel A
  let G : M → M → M → Prop := fun _ h y ↦
    y.1 = (ZFSet.pfaRn h.1).prod {one}
  have hdefG : ModelDef M 3 (fun xs ↦ G (xs 0) (xs 1) (xs 2)) :=
    ModelDef.congr (fun xs ↦ by
      simp only [G, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun h ↦ ⟨⟨_, hM.zfRan_mem (xs 1).2⟩, rfl, h⟩, fun ⟨_, hr, h⟩ ↦ hr ▸ h⟩) <|
      ModelDef.ex (((uDef_isRan.toModelDef htr).relabel ![2, 0]).and
        ((((uDef_isProd.toModelDef htr).relabel ![1, 0, 2]).fix
          ⟨{one}, hrud.singleton_mem hone⟩).relabel ![0, 3]))
  have htot : ∀ a : M, a.1 ∈ A → ∀ h : M, ZFSet.IsZFPartialFunc h.1 →
      ZFSet.pfaDm h.1 = ZFSet.predRel A E a.1 → ∃! y : M, G a h y :=
    fun _ _ h _ _ ↦ ⟨⟨_, hrud.prod_mem (hM.zfRan_mem h.2) (hrud.singleton_mem hone)⟩, rfl,
      fun _ hy ↦ Subtype.ext hy⟩
  obtain ⟨F, hFM, hFpf, hFdom, hFG⟩ :=
    hM.exists_wfRec hAM hEM (isModelWellFounded_of_wellFounded M hwfV) hdefG htot
  have hval : ∀ a : A, ZFSet.zfApp F a.1 = ZFSet.checkName one a.1 := by
    intro a
    induction a using hwfV.induction with
    | h a ih =>
      have hrec : ZFSet.zfApp F a.1 =
          (ZFSet.pfaRn (ZFSet.zfRestrict F (ZFSet.predRel A E a.1))).prod {one} :=
        hFG ⟨a.1, htr.mem_of_mem hAM a.2⟩ a.2
      have hcheck : ZFSet.checkName one a.1 =
          ZFSet.iUnion fun y : a.1 ↦ {ZFSet.pair (ZFSet.checkName one y.1) one} :=
        WellFounded.fix_eq _ _ _
      ext p
      rw [hrec, ZFSet.mem_prod, hcheck, ZFSet.mem_iUnion]
      simp only [ZFSet.pfa_mem_ran_i, ZFSet.mem_singleton, ZFSet.pair_mem_zfRestrict_iff,
        ZFSet.mem_predRel_iff]
      constructor
      · rintro ⟨w, ⟨b, hbw, hbA, hbaE⟩, q, hq, rfl⟩
        have hba : b ∈ a.1 := (ZFSet.pair_mem_epsRel_iff.mp hbaE).2.2
        have hwEq : w = ZFSet.checkName one b :=
          (ZFSet.zfApp_eq_of_pair_mem hFpf hbw).symm.trans (ih ⟨b, hbA⟩ hbaE)
        exact ⟨⟨b, hba⟩, by rw [hq, hwEq]⟩
      · rintro ⟨⟨b, hba⟩, rfl⟩
        have hbA : b ∈ A := (ZFSet.isTransitive_trcl {x}) a.1 a.2 hba
        have hbaE : ZFSet.pair b a.1 ∈ E := ZFSet.pair_mem_epsRel_iff.mpr ⟨hbA, a.2, hba⟩
        have hbEq := ih ⟨b, hbA⟩ hbaE
        exact ⟨ZFSet.checkName one b, ⟨b, hbEq ▸ ZFSet.pair_zfApp_mem (hFdom.symm ▸ hbA),
          hbA, hbaE⟩, one, rfl, rfl⟩
  exact hval ⟨x, ZFSet.subset_trcl {x} (ZFSet.mem_singleton.mpr rfl)⟩ ▸ hM.zfApp_mem hFM

end InternalRecursion

end ZFClass
