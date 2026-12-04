module

public import PaperLib.SetTheory.IteratedProperForcing.SolovayTennenbaum.IteratedNames

/-!
# Ground Cohen Forcing and Universal Candidate-Name Bookkeeping

Ground Cohen forcing and bookkeeping infrastructure (under standard Lean axioms) inside a
transitive `ZFC`-model class `M` for the Solovay–Tennenbaum ccc forcing iteration of length
$\kappa$:

1. **Ground Cohen forcing `(ω, leCohen, ∅)`**: `ZFClass.IsZFCModel.exists_cohenPoset` builds a
   forcing poset `(ω, leCohen, ∅) ∈ M` isomorphic in `M` to `(ω ⇀_fin 2)^M` with top condition `∅`
   corresponding to the empty finite function. `ZFClass.cohenRealSet_notMem_of_isGenericFilter`
   shows that for any transitive `ZF`-model `N ⊇ M` and `N`-generic filter `H`, the Cohen real
   `cohenRealSet eC Hset ⊆ ω` does not belong to `N`.
2. **Candidate-name decoding `decodeRelName`**: decodes a pair `(θ, g)` where `θ < κ` (`∅ ∈ θ`)
   and `g : (θ × θ) → [U]^{≤ω}` (`U = (κ ⇀_fin κ)^M`) into a `U`-name for a subset of `θ × θ`,
   with uniform first-order definability `ZFClass.isDef_isDecodeRelName`.
3. **Universal candidate pool and bookkeeping surjection**: under `ω < κ`,
   `M.IsInnerModelRegularCardinal κ`, and `M.HasModelWeakPowerEq κ`,
   `ZFClass.IsZFCModel.exists_bookkeeping` shows that `M.candidatePool κ ∈ M` and builds a
   function `Φ ∈ M` from `κ.toZFSet` onto `M.candidatePool κ` hitting every candidate at a nonzero
   ordinal `γ ∈ κ.toZFSet`.

## Main declarations

- `ZFClass.cohenRealSet`, `ZFClass.IsZFModel.cohenRealSet_mem`
- `ZFClass.IsZFCModel.exists_cohenPoset`, `ZFClass.cohenRealSet_notMem_of_isGenericFilter`
- `ZFClass.decodeRelName`, `ZFClass.IsZFModel.decodeRelName_mem`, `ZFClass.isDef_isDecodeRelName`
- `ZFClass.candidatePool`, `ZFClass.IsZFCModel.exists_bookkeeping`
-/

@[expose] public section

universe u

open Cardinal Ordinal

namespace ZFClass

variable {M : ZFClass.{u}}

/-! ### 1. Ground Cohen Forcing on `ω` -/

/-- The Cohen real `⊆ ω` determined by a generic filter set `Hset` for `(ω, leCohen, ∅)` under
coding bijection `eC : (ω ⇀_fin {∅, {∅}})^M ≃ ω`. -/
noncomputable def cohenRealSet (eC Hset : ZFSet.{u}) : ZFSet.{u} :=
  Ordinal.omega0.toZFSet.sep fun n ↦
    ∃ p ∈ Hset, ∃ f, ZFSet.pair f p ∈ eC ∧ ZFSet.pair n ({∅} : ZFSet.{u}) ∈ f

theorem cohenRealSet_def (eC Hset : ZFSet.{u}) :
    cohenRealSet eC Hset =
      Ordinal.omega0.toZFSet.sep fun n ↦
        ∃ p ∈ Hset, ∃ f, ZFSet.pair f p ∈ eC ∧ ZFSet.pair n ({∅} : ZFSet.{u}) ∈ f := rfl

@[simp]
theorem mem_cohenRealSet_iff {eC Hset n : ZFSet.{u}} :
    n ∈ cohenRealSet eC Hset ↔
      n ∈ Ordinal.omega0.toZFSet ∧
      ∃ p ∈ Hset, ∃ f, ZFSet.pair f p ∈ eC ∧ ZFSet.pair n ({∅} : ZFSet.{u}) ∈ f :=
  ZFSet.mem_sep

theorem IsZFModel.cohenRealSet_mem (hZF : M.IsZFModel) {eC Hset : ZFSet.{u}}
    (heC : eC ∈ M) (hH : Hset ∈ M) : cohenRealSet eC Hset ∈ M := by
  have htr := hZF.isTransitiveClass
  have hrud := hZF.isRudimentaryClosed
  have h1M : ({∅} : ZFSet.{u}) ∈ M := hrud.singleton_mem hrud.empty_mem
  have hEq : cohenRealSet eC Hset = Ordinal.omega0.toZFSet.sep fun n ↦
      ∃ p f : M, p.1 ∈ Hset ∧ ZFSet.pair f.1 p.1 ∈ eC ∧ ZFSet.pair n ({∅} : ZFSet.{u}) ∈ f.1 :=
    ZFSet.ext fun n ↦ by
      rw [mem_cohenRealSet_iff, ZFSet.mem_sep]
      exact and_congr_right fun _ ↦
        ⟨fun ⟨p, hp, f, hfp, hnf⟩ ↦
          ⟨⟨p, htr.mem_of_mem hH hp⟩, ⟨f, pair_left_mem htr (htr.mem_of_mem heC hfp)⟩,
            hp, hfp, hnf⟩,
         fun ⟨p, f, hp, hfp, hnf⟩ ↦ ⟨p.1, hp, f.1, hfp, hnf⟩⟩
  rw [hEq]
  -- Vars: 0:one, 1:f, 2:p, 3:n
  have hDef : M.StDef 1 (fun xs ↦ ∃ p f : M, p.1 ∈ Hset ∧ ZFSet.pair f.1 p.1 ∈ eC ∧
      ZFSet.pair (xs 0).1 ({∅} : ZFSet.{u}) ∈ f.1) :=
    (StDef.ex <| StDef.ex <| StDef.ex <|
      (StDef.of_mem_const 2 ⟨Hset, hH⟩).and <|
      (stDef_pairMem_const htr ⟨eC, heC⟩ 1 2).and <|
      (StDef.of_const_eq 0 ⟨{∅}, h1M⟩).and <|
      ((isDef_pairMem htr).relabel ![3, 0, 1])).congr fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨fun ⟨p, f, hp, hfp, hnf⟩ ↦ ⟨p, f, ⟨{∅}, h1M⟩, hp, hfp, rfl, hnf⟩,
          fun ⟨p, f, u, hp, hfp, hu, hnf⟩ ↦ ⟨p, f, hp, hfp, by rw [hu] at hnf; exact hnf⟩⟩
  exact hDef.sep_mem htr hZF.satisfiesComprehension hZF.stOmg0_toZFSet_mem

private lemma zero_ne_singleton_empty : (∅ : ZFSet.{u}) ≠ ({∅} : ZFSet.{u}) := fun h ↦ by
  have hm : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
  rw [← h] at hm
  exact ZFSet.notMem_empty ∅ hm

/-- Inside any transitive `ZFC`-model class `M`, there exists a ground Cohen forcing poset
`(ω, leCohen, ∅) ∈ M` isomorphic in `M` to `(ω ⇀_fin {∅, {∅}})^M` ordered by reverse inclusion,
with `∅` coding the empty partial function. -/
theorem IsZFCModel.exists_cohenPoset (hM : M.IsZFCModel) :
    ∃ leCohen eC : ZFSet.{u}, leCohen ∈ M ∧ eC ∈ M ∧
      ZFSet.IsZFForcingPoset Ordinal.omega0.toZFSet leCohen ∅ ∧
      ZFSet.IsZFBijection
        (M.finPartialFuncsIn Ordinal.omega0.toZFSet (insert (∅ : ZFSet.{u}) {({∅} : ZFSet.{u})}))
        Ordinal.omega0.toZFSet eC ∧
      ZFSet.pair ∅ ∅ ∈ eC ∧
      (∀ p q f g, ZFSet.pair f p ∈ eC → ZFSet.pair g q ∈ eC →
        (ZFSet.pair p q ∈ leCohen ↔ g ⊆ f)) := by
  have hZF := hM.isZFModel
  have htr := hZF.isTransitiveClass
  have hrud := hZF.isRudimentaryClosed
  have hcomp := hZF.satisfiesComprehension
  have hωM := hZF.stOmg0_toZFSet_mem
  have h0M : (∅ : ZFSet.{u}) ∈ M := hrud.empty_mem
  have h1M : ({∅} : ZFSet.{u}) ∈ M := hrud.singleton_mem h0M
  let two : ZFSet.{u} := insert (∅ : ZFSet.{u}) {({∅} : ZFSet.{u})}
  have htwoM : two ∈ M := hrud.insert_mem h0M (hrud.singleton_mem h1M)
  have h0ω : (∅ : ZFSet.{u}) ∈ Ordinal.omega0.toZFSet := by
    rw [← Ordinal.toZFSet_zero]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos
  have h1ω : ({∅} : ZFSet.{u}) ∈ Ordinal.omega0.toZFSet := by
    have h1eq : (1 : Ordinal.{u}).toZFSet = {∅} := by
      rw [show (1 : Ordinal.{u}) = 0 + 1 from (zero_add 1).symm, Ordinal.toZFSet_add_one,
        Ordinal.toZFSet_zero]
      ext z; simp
    rw [← h1eq]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (by simp)
  have h2sub : two ⊆ Ordinal.omega0.toZFSet := fun z hz ↦ by
    rcases ZFSet.mem_insert_iff.mp hz with rfl | h1
    · exact h0ω
    · rw [ZFSet.mem_singleton.mp h1]; exact h1ω
  let C0 := M.finPartialFuncsIn Ordinal.omega0.toZFSet two
  have hC0M : C0 ∈ M := hZF.finPartialFuncsIn_mem hωM htwoM
  have h0C0 : (∅ : ZFSet.{u}) ∈ C0 := mem_finPartialFuncsIn_iff.mpr
    ⟨ZFSet.empty_subset _, h0M, ZFSet.isPartialFunc_empty, by
      have hdom : (∅ : ZFSet.{u}).dom = ∅ := ZFSet.ext fun a ↦
        ⟨fun ha ↦ let ⟨_, hb⟩ := ZFSet.mem_dom_iff.mp ha; (ZFSet.notMem_empty _ hb).elim,
         fun ha ↦ (ZFSet.notMem_empty _ ha).elim⟩
      rw [hdom]; exact hZF.isModelFinite_empty⟩
  have hωC : M.IsInnerModelCardinal Ordinal.omega0 :=
    Cardinal.ord_aleph0 ▸ isInnerModelCardinal_ord ℵ₀ (Cardinal.ord_aleph0.symm ▸ hωM)
  obtain ⟨gAll, hgAllM, hgAll⟩ := hZF.finPartialFuncsIn_inj le_rfl hωC
  have hC0sub : C0 ⊆ M.finPartialFuncsIn Ordinal.omega0.toZFSet Ordinal.omega0.toZFSet :=
    fun f hf ↦ by
      obtain ⟨hsub, hfM, hpf, hfin⟩ := mem_finPartialFuncsIn_iff.mp hf
      exact mem_finPartialFuncsIn_iff.mpr ⟨fun z hz ↦ by
        obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hsub hz)
        exact ZFSet.pair_mem_prod.mpr ⟨ha, h2sub hb⟩, hfM, hpf, hfin⟩
  have hg1M : ZFSet.funcRestrict gAll C0 ∈ M := hZF.funcRestrict_mem hgAllM hC0M
  have hg1 : ZFSet.IsZFInjection C0 Ordinal.omega0.toZFSet (ZFSet.funcRestrict gAll C0) :=
    hgAll.restrict hC0sub
  let g2 : ZFSet.{u} := (Ordinal.omega0.toZFSet.prod C0).sep fun z ↦
    ∃ n : M, n.1 ∈ Ordinal.omega0.toZFSet ∧ z = ZFSet.pair n.1 {ZFSet.pair n.1 ∅}
  have hg2M : g2 ∈ M := by
    -- Vars: 0:s, 1:p, 2:e, 3:n, 4:z
    have hDef : M.StDef 1 (fun xs ↦ ∃ n : M, n.1 ∈ Ordinal.omega0.toZFSet ∧
        (xs 0).1 = ZFSet.pair n.1 {ZFSet.pair n.1 ∅}) :=
      (StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
        (StDef.of_mem_const 3 ⟨Ordinal.omega0.toZFSet, hωM⟩).and <|
        (StDef.of_const_eq 2 ⟨∅, h0M⟩).and <|
        ((isDef_isPair htr).relabel ![3, 2, 1]).and <|
        ((isDef_isSingleton htr).relabel ![1, 0]).and <|
        ((isDef_isPair htr).relabel ![3, 0, 4])).congr fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          refine ⟨fun ⟨n, hn, hz⟩ ↦ ⟨n, ⟨∅, h0M⟩, ⟨ZFSet.pair n.1 ∅, hrud.pair_mem n.2 h0M⟩,
              ⟨{ZFSet.pair n.1 ∅}, hrud.singleton_mem (hrud.pair_mem n.2 h0M)⟩,
              hn, rfl, rfl, rfl, hz⟩,
            fun ⟨n, e, p, s, hn, he, hp, hs, hz⟩ ↦ ⟨n, hn, by rw [hz, hs, hp, he]⟩⟩
    exact hDef.sep_mem htr hcomp (hrud.prod_mem hωM hC0M)
  have hsingC0 : ∀ n ∈ Ordinal.omega0.toZFSet, ({ZFSet.pair n ∅} : ZFSet.{u}) ∈ C0 := fun n hn ↦ by
    have hnM := htr.mem_of_mem hωM hn
    refine mem_finPartialFuncsIn_iff.mpr ⟨fun z hz ↦ ?_,
      hrud.singleton_mem (hrud.pair_mem hnM h0M),
      ⟨fun z hz ↦ ⟨n, ∅, ZFSet.mem_singleton.mp hz⟩, fun a b₁ b₂ h1 h2 ↦
        (ZFSet.pair_injective (ZFSet.mem_singleton.mp h1)).2.trans
          (ZFSet.pair_injective (ZFSet.mem_singleton.mp h2)).2.symm⟩, ?_⟩
    · rw [ZFSet.mem_singleton.mp hz]
      exact ZFSet.pair_mem_prod.mpr ⟨hn, ZFSet.mem_insert_iff.mpr (.inl rfl)⟩
    · have hdom : ({ZFSet.pair n ∅} : ZFSet.{u}).dom = insert n ∅ := ZFSet.ext fun a ↦ by
        rw [ZFSet.mem_dom_iff, ZFSet.mem_insert_iff]
        refine ⟨fun ⟨b, hb⟩ ↦ .inl (ZFSet.pair_injective (ZFSet.mem_singleton.mp hb)).1,
          fun h ↦ by
            rcases h with rfl | h
            · exact ⟨∅, ZFSet.mem_singleton.mpr rfl⟩
            · exact (ZFSet.notMem_empty _ h).elim⟩
      rw [hdom]; exact hZF.isModelFinite_insert hnM hZF.isModelFinite_empty
  have hg2 : ZFSet.IsZFInjection Ordinal.omega0.toZFSet C0 g2 := by
    refine ⟨⟨ZFSet.sep_subset, fun n hn ↦ ⟨{ZFSet.pair n ∅}, ZFSet.mem_sep.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨hn, hsingC0 n hn⟩, ⟨n, htr.mem_of_mem hωM hn⟩, hn, rfl⟩,
        fun y hy ↦ ?_⟩⟩, fun n₁ _ n₂ _ y h1 h2 ↦ ?_⟩
    · obtain ⟨_, m, _, hEq⟩ := ZFSet.mem_sep.mp hy
      obtain ⟨hnm, hyEq⟩ := ZFSet.pair_injective hEq
      rw [hyEq, hnm]
    · obtain ⟨_, m₁, _, hEq1⟩ := ZFSet.mem_sep.mp h1
      obtain ⟨_, m₂, _, hEq2⟩ := ZFSet.mem_sep.mp h2
      obtain ⟨rfl, hy1⟩ := ZFSet.pair_injective hEq1
      obtain ⟨rfl, hy2⟩ := ZFSet.pair_injective hEq2
      have hm : ZFSet.pair m₁.1 ∅ ∈ ({ZFSet.pair m₂.1 ∅} : ZFSet.{u}) :=
        (hy1.symm.trans hy2) ▸ ZFSet.mem_singleton.mpr rfl
      exact (ZFSet.pair_injective (ZFSet.mem_singleton.mp hm)).1
  obtain ⟨_, _, e0, he0M, he0⟩ :=
    hM.cantorBernstein hC0M hωM ⟨_, hg1M, hg1⟩ ⟨g2, hg2M, hg2⟩
  obtain ⟨c0, hc0e0, hc0uniq⟩ := he0.1.2 ∅ h0C0
  have hc0ω : c0 ∈ Ordinal.omega0.toZFSet := (ZFSet.pair_mem_prod.mp (he0.1.1 hc0e0)).2
  obtain ⟨f0, hf0C0, hf0e0⟩ := he0.2.2 ∅ h0ω
  have heC_ex : ∃ eC ∈ M, ZFSet.IsZFBijection C0 Ordinal.omega0.toZFSet eC ∧
      ZFSet.pair ∅ ∅ ∈ eC := by
    by_cases hc : c0 = ∅
    · exact ⟨e0, he0M, he0, hc ▸ hc0e0⟩
    · have hf0ne : f0 ≠ ∅ := fun h ↦ hc (hc0uniq ∅ (h ▸ hf0e0)).symm
      have hp1M : ZFSet.pair ∅ c0 ∈ M := hrud.pair_mem h0M (htr.mem_of_mem hωM hc0ω)
      have hp2M : ZFSet.pair f0 ∅ ∈ M := hrud.pair_mem (htr.mem_of_mem hC0M hf0C0) h0M
      let base := e0.sep fun z ↦ z ≠ ZFSet.pair ∅ c0 ∧ z ≠ ZFSet.pair f0 ∅
      have hbaseM : base ∈ M :=
        (((StDef.of_const_eq 0 ⟨ZFSet.pair ∅ c0, hp1M⟩).not).and
          ((StDef.of_const_eq 0 ⟨ZFSet.pair f0 ∅, hp2M⟩).not)).congr
          (fun xs ↦ by simp only [Subtype.ext_iff]) |>.sep_mem htr hcomp he0M
      let eC := insert (ZFSet.pair ∅ ∅) (insert (ZFSet.pair f0 c0) base)
      have heCM : eC ∈ M := hrud.insert_mem (hrud.pair_mem h0M h0M)
        (hrud.insert_mem (hrud.pair_mem (htr.mem_of_mem hC0M hf0C0) (htr.mem_of_mem hωM hc0ω))
          hbaseM)
      have hpair_eC : ∀ f p, ZFSet.pair f p ∈ eC ↔
          (f = ∅ ∧ p = ∅) ∨ (f = f0 ∧ p = c0) ∨
          (ZFSet.pair f p ∈ e0 ∧ f ≠ ∅ ∧ f ≠ f0) := fun f p ↦ by
        simp only [eC, base, ZFSet.mem_insert_iff, ZFSet.mem_sep, ne_eq, ZFSet.pair_inj]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases h with h1 | h2 | ⟨he, hne1, hne2⟩
          · exact .inl h1
          · exact .inr (.inl h2)
          · refine .inr (.inr ⟨he, fun hf0 ↦ hne1 ⟨hf0, hc0uniq p (hf0 ▸ he)⟩, fun hff0 ↦ ?_⟩)
            have hp0 : p = ∅ := (he0.1.2 f0 hf0C0).unique (hff0 ▸ he) hf0e0
            exact hne2 ⟨hff0, hp0⟩
        · rcases h with h1 | h2 | ⟨he, hne0, hnef0⟩
          · exact .inl h1
          · exact .inr (.inl h2)
          · exact .inr (.inr ⟨he, fun h ↦ hne0 h.1, fun h ↦ hnef0 h.1⟩)
      refine ⟨eC, heCM, ⟨⟨fun z hz ↦ ?_, fun f hf ↦ ?_⟩, fun f₁ hf₁ f₂ hf₂ p h1 h2 ↦ ?_,
          fun p hp ↦ ?_⟩, (hpair_eC ∅ ∅).mpr (.inl ⟨rfl, rfl⟩)⟩
      · simp only [eC, base, ZFSet.mem_insert_iff, ZFSet.mem_sep] at hz
        rcases hz with rfl | rfl | ⟨he, _⟩
        · exact ZFSet.pair_mem_prod.mpr ⟨h0C0, h0ω⟩
        · exact ZFSet.pair_mem_prod.mpr ⟨hf0C0, hc0ω⟩
        · exact he0.1.1 he
      · by_cases hf0 : f = ∅
        · refine ⟨∅, (hpair_eC f ∅).mpr (.inl ⟨hf0, rfl⟩), fun p hp ↦ ?_⟩
          rcases (hpair_eC f p).mp hp with ⟨_, rfl⟩ | ⟨hEq, _⟩ | ⟨_, hne, _⟩
          · rfl
          · exact (hf0ne (hEq.symm.trans hf0)).elim
          · exact (hne hf0).elim
        · by_cases hff0 : f = f0
          · refine ⟨c0, (hpair_eC f c0).mpr (.inr (.inl ⟨hff0, rfl⟩)), fun p hp ↦ ?_⟩
            rcases (hpair_eC f p).mp hp with ⟨hEq, _⟩ | ⟨_, rfl⟩ | ⟨_, _, hne⟩
            · exact (hf0 hEq).elim
            · rfl
            · exact (hne hff0).elim
          · obtain ⟨p, hfp, huniq⟩ := he0.1.2 f hf
            refine ⟨p, (hpair_eC f p).mpr (.inr (.inr ⟨hfp, hf0, hff0⟩)), fun p' hp' ↦ ?_⟩
            rcases (hpair_eC f p').mp hp' with ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨hfp', _, _⟩
            · exact (hf0 hEq).elim
            · exact (hff0 hEq).elim
            · exact huniq p' hfp'
      · rcases (hpair_eC f₁ p).mp h1 with ⟨rfl, hp1⟩ | ⟨rfl, hp1⟩ | ⟨h1e, h1ne0, h1nef0⟩ <;>
          rcases (hpair_eC f₂ p).mp h2 with ⟨rfl, hp2⟩ | ⟨rfl, hp2⟩ | ⟨h2e, h2ne0, h2nef0⟩
        · rfl
        · exact (hc (hp2.symm.trans hp1)).elim
        · exact (h2nef0 (he0.2.1 f₂ hf₂ f0 hf0C0 ∅ (hp1 ▸ h2e) hf0e0)).elim
        · exact (hc (hp1.symm.trans hp2)).elim
        · rfl
        · exact (h2ne0 (he0.2.1 f₂ hf₂ ∅ h0C0 c0 (hp1 ▸ h2e) hc0e0)).elim
        · exact (h1nef0 (he0.2.1 f₁ hf₁ f0 hf0C0 ∅ (hp2 ▸ h1e) hf0e0)).elim
        · exact (h1ne0 (he0.2.1 f₁ hf₁ ∅ h0C0 c0 (hp2 ▸ h1e) hc0e0)).elim
        · exact he0.2.1 f₁ hf₁ f₂ hf₂ p h1e h2e
      · by_cases hp0 : p = ∅
        · exact ⟨∅, h0C0, (hpair_eC ∅ p).mpr (.inl ⟨rfl, hp0⟩)⟩
        · by_cases hpc0 : p = c0
          · exact ⟨f0, hf0C0, (hpair_eC f0 p).mpr (.inr (.inl ⟨rfl, hpc0⟩))⟩
          · obtain ⟨f, hfC0, hfpe0⟩ := he0.2.2 p hp
            exact ⟨f, hfC0, (hpair_eC f p).mpr (.inr (.inr ⟨hfpe0,
              fun hf0 ↦ hpc0 (hc0uniq p (hf0 ▸ hfpe0)),
              fun hff0 ↦ hp0 ((he0.1.2 f0 hf0C0).unique (hff0 ▸ hfpe0) hf0e0)⟩))⟩
  obtain ⟨eC, heCM, heC, h00eC⟩ := heC_ex
  let leCohen : ZFSet.{u} := (Ordinal.omega0.toZFSet.prod Ordinal.omega0.toZFSet).sep fun z ↦
    ∃ p q f g : M, z = ZFSet.pair p.1 q.1 ∧
      ZFSet.pair f.1 p.1 ∈ eC ∧ ZFSet.pair g.1 q.1 ∈ eC ∧ g.1 ⊆ f.1
  have hleM : leCohen ∈ M := by
    -- Vars: 0:g, 1:f, 2:q, 3:p, 4:z
    have hDef : M.StDef 1 (fun xs ↦ ∃ p q f g : M, (xs 0).1 = ZFSet.pair p.1 q.1 ∧
        ZFSet.pair f.1 p.1 ∈ eC ∧ ZFSet.pair g.1 q.1 ∈ eC ∧ g.1 ⊆ f.1) :=
      (StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
        ((isDef_isPair htr).relabel ![3, 2, 4]).and <|
        (stDef_pairMem_const htr ⟨eC, heCM⟩ 1 3).and <|
        (stDef_pairMem_const htr ⟨eC, heCM⟩ 0 2).and <|
        ((isDef_sub htr).relabel ![0, 1])).congr fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
    exact hDef.sep_mem htr hcomp (hrud.prod_mem hωM hωM)
  have hle_iff : ∀ p q f g, ZFSet.pair f p ∈ eC → ZFSet.pair g q ∈ eC →
      (ZFSet.pair p q ∈ leCohen ↔ g ⊆ f) := fun p q f g hfp hgq ↦ by
    have hpω := (ZFSet.pair_mem_prod.mp (heC.1.1 hfp)).2
    have hqω := (ZFSet.pair_mem_prod.mp (heC.1.1 hgq)).2
    have hfC := (ZFSet.pair_mem_prod.mp (heC.1.1 hfp)).1
    have hgC := (ZFSet.pair_mem_prod.mp (heC.1.1 hgq)).1
    rw [ZFSet.mem_sep]
    refine ⟨fun ⟨_, p', q', f', g', hEq, hf'p', hg'q', hsub⟩ ↦ ?_, fun hsub ↦
      ⟨ZFSet.pair_mem_prod.mpr ⟨hpω, hqω⟩, ⟨p, htr.mem_of_mem hωM hpω⟩,
        ⟨q, htr.mem_of_mem hωM hqω⟩, ⟨f, htr.mem_of_mem hC0M hfC⟩,
        ⟨g, htr.mem_of_mem hC0M hgC⟩, rfl, hfp, hgq, hsub⟩⟩
    obtain ⟨hpEq, hqEq⟩ := ZFSet.pair_injective hEq
    have hf'C := (ZFSet.pair_mem_prod.mp (heC.1.1 hf'p')).1
    have hg'C := (ZFSet.pair_mem_prod.mp (heC.1.1 hg'q')).1
    have hff' := heC.2.1 f hfC f'.1 hf'C p hfp (hpEq ▸ hf'p')
    have hgg' := heC.2.1 g hgC g'.1 hg'C q hgq (hqEq ▸ hg'q')
    rwa [hff', hgg']
  refine ⟨leCohen, eC, hleM, heCM, ⟨h0ω, ZFSet.sep_subset, fun p hp ↦ ?_,
      fun p hp q hq r hr hpq hqr ↦ ?_, fun p hp ↦ ?_⟩, heC, h00eC, hle_iff⟩
  · obtain ⟨f, _, hfp⟩ := heC.2.2 p hp
    exact (hle_iff p p f f hfp hfp).mpr fun _ h ↦ h
  · obtain ⟨f, _, hfp⟩ := heC.2.2 p hp
    obtain ⟨g, _, hgq⟩ := heC.2.2 q hq
    obtain ⟨h, _, hhr⟩ := heC.2.2 r hr
    exact (hle_iff p r f h hfp hhr).mpr
      (((hle_iff q r g h hgq hhr).mp hqr).trans ((hle_iff p q f g hfp hgq).mp hpq))
  · obtain ⟨f, _, hfp⟩ := heC.2.2 p hp
    exact (hle_iff p ∅ f ∅ hfp h00eC).mpr (ZFSet.empty_subset _)

/-- For any transitive `ZF`-model `N ⊇ M` and any `N`-generic filter `H` for `(ω, leCohen, ∅)`,
the Cohen real `cohenRealSet eC Hset ⊆ ω` does not belong to `N`. -/
theorem cohenRealSet_notMem_of_isGenericFilter (hM : M.IsZFCModel) {N : ZFClass.{u}}
    (hN : N.IsZFModel) (hMN : M ⊆ N) {leCohen eC : ZFSet.{u}}
    (heCM : eC ∈ M) (hBij : ZFSet.IsZFBijection
      (M.finPartialFuncsIn Ordinal.omega0.toZFSet (insert (∅ : ZFSet.{u}) {({∅} : ZFSet.{u})}))
      Ordinal.omega0.toZFSet eC)
    (hleSpec : ∀ p q f g, ZFSet.pair f p ∈ eC → ZFSet.pair g q ∈ eC →
      (ZFSet.pair p q ∈ leCohen ↔ g ⊆ f))
    {H : Set ZFSet.{u}} (hHG : N.IsGenericFilter Ordinal.omega0.toZFSet leCohen ∅ H)
    {Hset : ZFSet.{u}} (hHset : ∀ p, p ∈ Hset ↔ p ∈ H) :
    cohenRealSet eC Hset ⊆ Ordinal.omega0.toZFSet ∧ cohenRealSet eC Hset ∉ N := by
  have hZF := hM.isZFModel
  have htrM := hZF.isTransitiveClass
  have hrudM := hZF.isRudimentaryClosed
  have htrN := hN.isTransitiveClass
  have hrudN := hN.isRudimentaryClosed
  have hωM := hZF.stOmg0_toZFSet_mem
  have h0M : (∅ : ZFSet.{u}) ∈ M := hrudM.empty_mem
  have h1M : ({∅} : ZFSet.{u}) ∈ M := hrudM.singleton_mem h0M
  refine ⟨ZFSet.sep_subset, fun hrN ↦ ?_⟩
  let x := cohenRealSet eC Hset
  let D : ZFSet.{u} := Ordinal.omega0.toZFSet.sep fun p ↦
    ∃ f n : N, ZFSet.pair f.1 p ∈ eC ∧ n.1 ∈ Ordinal.omega0.toZFSet ∧
      ((n.1 ∈ x ∧ ZFSet.pair n.1 ∅ ∈ f.1) ∨ (n.1 ∉ x ∧ ZFSet.pair n.1 ({∅} : ZFSet.{u}) ∈ f.1))
  have hDM : D ∈ N := by
    have heCN : eC ∈ N := hMN heCM
    have hωN : Ordinal.omega0.toZFSet ∈ N := hN.stOmg0_toZFSet_mem
    have h0N : (∅ : ZFSet.{u}) ∈ N := hrudN.empty_mem
    have h1N : ({∅} : ZFSet.{u}) ∈ N := hrudN.singleton_mem h0N
    -- Vars: 0:u1, 1:u0, 2:n, 3:f, 4:p
    have hDef : N.StDef 1 (fun xs ↦ ∃ f n : N, ZFSet.pair f.1 (xs 0).1 ∈ eC ∧
        n.1 ∈ Ordinal.omega0.toZFSet ∧
        ((n.1 ∈ x ∧ ZFSet.pair n.1 ∅ ∈ f.1) ∨
          (n.1 ∉ x ∧ ZFSet.pair n.1 ({∅} : ZFSet.{u}) ∈ f.1))) :=
      (StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
        (stDef_pairMem_const htrN ⟨eC, heCN⟩ 3 4).and <|
        (StDef.of_mem_const 2 ⟨Ordinal.omega0.toZFSet, hωN⟩).and <|
        (StDef.of_const_eq 1 ⟨∅, h0N⟩).and <|
        (StDef.of_const_eq 0 ⟨{∅}, h1N⟩).and <|
        (((StDef.of_mem_const 2 ⟨x, hrN⟩).and ((isDef_pairMem htrN).relabel ![2, 1, 3])).or
          (((StDef.of_mem_const 2 ⟨x, hrN⟩).not).and
            ((isDef_pairMem htrN).relabel ![2, 0, 3])))).congr fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          exact ⟨fun ⟨f, n, hfp, hn, hdisj⟩ ↦
              ⟨f, n, ⟨∅, h0N⟩, ⟨{∅}, h1N⟩, hfp, hn, rfl, rfl, hdisj⟩,
            fun ⟨f, n, u0, u1, hfp, hn, hu0, hu1, hdisj⟩ ↦
              ⟨f, n, hfp, hn, by rw [hu0, hu1] at hdisj; exact hdisj⟩⟩
    exact hDef.sep_mem htrN hN.satisfiesComprehension hωN
  have hDdense : ∀ q ∈ Ordinal.omega0.toZFSet, ∃ p ∈ D, ZFSet.pair p q ∈ leCohen := fun q hq ↦ by
    classical
    obtain ⟨g, hgC0, hgq⟩ := hBij.2.2 q hq
    obtain ⟨hgsub, hgM, hgPF, hgFin⟩ := mem_finPartialFuncsIn_iff.mp hgC0
    have hnotSub : ¬ Ordinal.omega0.toZFSet ⊆ g.dom := fun hsub ↦ by
      have hcard := ZFSet.card_le_of_subset hsub
      rw [Ordinal.card_toZFSet, Ordinal.card_omega0] at hcard
      exact not_lt_of_ge hcard (hZF.isModelFinite_iff_card_lt_aleph0.mp hgFin).2
    have hexN : ∃ n ∈ Ordinal.omega0.toZFSet, n ∉ g.dom := by
      by_contra hall
      exact hnotSub fun n hn ↦ by by_contra hng; exact hall ⟨n, hn, hng⟩
    obtain ⟨n, hnω, hng⟩ := hexN
    have hnM : n ∈ M := htrM.mem_of_mem hωM hnω
    let v : ZFSet.{u} := if n ∈ x then ∅ else {∅}
    have hvM : v ∈ M := by dsimp only [v]; split_ifs <;> assumption
    have hvTwo : v ∈ insert (∅ : ZFSet.{u}) ({({∅} : ZFSet.{u})} : ZFSet.{u}) := by
      dsimp only [v]; split_ifs
      · exact ZFSet.mem_insert_iff.mpr (.inl rfl)
      · exact ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl))
    let f : ZFSet.{u} := insert (ZFSet.pair n v) g
    have hfC0 : f ∈ M.finPartialFuncsIn Ordinal.omega0.toZFSet
        (insert (∅ : ZFSet.{u}) {({∅} : ZFSet.{u})}) := by
      refine mem_finPartialFuncsIn_iff.mpr ⟨fun z hz ↦ ?_,
        hrudM.insert_mem (hrudM.pair_mem hnM hvM) hgM, ⟨fun z hz ↦ ?_, fun a b₁ b₂ h1 h2 ↦ ?_⟩, ?_⟩
      · rcases ZFSet.mem_insert_iff.mp hz with rfl | hzg
        · exact ZFSet.pair_mem_prod.mpr ⟨hnω, hvTwo⟩
        · exact hgsub hzg
      · rcases ZFSet.mem_insert_iff.mp hz with rfl | hzg
        · exact ⟨n, v, rfl⟩
        · exact hgPF.1 z hzg
      · rcases ZFSet.mem_insert_iff.mp h1 with h1' | h1g <;>
          rcases ZFSet.mem_insert_iff.mp h2 with h2' | h2g
        · exact (ZFSet.pair_injective h1').2.trans (ZFSet.pair_injective h2').2.symm
        · exact (hng (ZFSet.mem_dom_iff.mpr
            ⟨b₂, (ZFSet.pair_injective h1').1 ▸ h2g⟩)).elim
        · exact (hng (ZFSet.mem_dom_iff.mpr
            ⟨b₁, (ZFSet.pair_injective h2').1 ▸ h1g⟩)).elim
        · exact hgPF.2 a b₁ b₂ h1g h2g
      · have hdom : f.dom = insert n g.dom := ZFSet.ext fun a ↦ by
          rw [ZFSet.mem_dom_iff, ZFSet.mem_insert_iff, ZFSet.mem_dom_iff]
          refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun h ↦ ?_⟩
          · rcases ZFSet.mem_insert_iff.mp hb with hEq | hbg
            · exact .inl (ZFSet.pair_injective hEq).1
            · exact .inr ⟨b, hbg⟩
          · rcases h with rfl | ⟨b, hbg⟩
            · exact ⟨v, ZFSet.mem_insert_iff.mpr (.inl rfl)⟩
            · exact ⟨b, ZFSet.mem_insert_iff.mpr (.inr hbg)⟩
        rw [hdom]; exact hZF.isModelFinite_insert hnM hgFin
    obtain ⟨p, hfp, _⟩ := hBij.1.2 f hfC0
    have hpω := (ZFSet.pair_mem_prod.mp (hBij.1.1 hfp)).2
    have hgf : g ⊆ f := fun z hz ↦ ZFSet.mem_insert_iff.mpr (.inr hz)
    refine ⟨p, ZFSet.mem_sep.mpr ⟨hpω, ⟨f, hMN (mem_finPartialFuncsIn_iff.mp hfC0).2.1⟩,
      ⟨n, hMN hnM⟩, hfp, hnω, ?_⟩, (hleSpec p q f g hfp hgq).mpr hgf⟩
    by_cases hnx : n ∈ x
    · exact .inl ⟨hnx, by
        change ZFSet.pair n ∅ ∈ f
        have hv : v = ∅ := by simp [v, hnx]
        rw [← hv]; exact ZFSet.mem_insert_iff.mpr (.inl rfl)⟩
    · exact .inr ⟨hnx, by
        change ZFSet.pair n {∅} ∈ f
        have hv : v = {∅} := by simp [v, hnx]
        rw [← hv]; exact ZFSet.mem_insert_iff.mpr (.inl rfl)⟩
  obtain ⟨p, hpH, hpD⟩ := hHG.2.2.2.2 D hDM ZFSet.sep_subset hDdense
  obtain ⟨_, f, n, hfp, hnω, ⟨hnx, hn0⟩ | ⟨hnx, hn1⟩⟩ := ZFSet.mem_sep.mp hpD
  · obtain ⟨_, p', hp'H, f', hf'p', hnf'1⟩ := mem_cohenRealSet_iff.mp hnx
    obtain ⟨r, hrH, hrp, hrp'⟩ := hHG.2.2.2.1 p hpH p' ((hHset p').mp hp'H)
    obtain ⟨h, hhC0, hhr⟩ := hBij.2.2 r (hHG.1 r hrH)
    have hfh : f.1 ⊆ h := (hleSpec r p h f.1 hhr hfp).mp hrp
    have hf'h : f' ⊆ h := (hleSpec r p' h f' hhr hf'p').mp hrp'
    have hhPF := (mem_finPartialFuncsIn_iff.mp hhC0).2.2.1
    exact zero_ne_singleton_empty (hhPF.2 n.1 ∅ {∅} (hfh hn0) (hf'h hnf'1))
  · exact hnx (mem_cohenRealSet_iff.mpr ⟨hnω, p, (hHset p).mpr hpH, f.1, hfp, hn1⟩)

/-! ### 2. Candidate-Name Decoding and Bookkeeping Pool -/

/-- Decode a candidate `(θ, g)` (where `g : (θ × θ) → [U]^{≤ω}`) into a `U`-name for a subset
of `θ × θ`. -/
noncomputable def decodeRelName (U one θ g : ZFSet.{u}) : ZFSet.{u} :=
  (((ZFSet.checkName one (θ.prod θ)).dom).prod U).sep fun z ↦
    ∃ a ∈ θ, ∃ b ∈ θ, ∃ p ∈ U,
      z = ZFSet.pair (ZFSet.checkName one (ZFSet.pair a b)) p ∧
      ∃ S, ZFSet.pair (ZFSet.pair a b) S ∈ g ∧ p ∈ S

theorem decodeRelName_def (U one θ g : ZFSet.{u}) :
    decodeRelName U one θ g =
      (((ZFSet.checkName one (θ.prod θ)).dom).prod U).sep fun z ↦
        ∃ a ∈ θ, ∃ b ∈ θ, ∃ p ∈ U,
          z = ZFSet.pair (ZFSet.checkName one (ZFSet.pair a b)) p ∧
          ∃ S, ZFSet.pair (ZFSet.pair a b) S ∈ g ∧ p ∈ S := rfl

@[simp]
theorem mem_decodeRelName_iff {U one θ g z : ZFSet.{u}} :
    z ∈ decodeRelName U one θ g ↔
      ∃ a ∈ θ, ∃ b ∈ θ, ∃ p ∈ U,
        z = ZFSet.pair (ZFSet.checkName one (ZFSet.pair a b)) p ∧
        ∃ S, ZFSet.pair (ZFSet.pair a b) S ∈ g ∧ p ∈ S := by
  rw [decodeRelName_def, ZFSet.mem_sep]
  refine ⟨fun h ↦ h.2, fun ⟨a, ha, b, hb, p, hp, hz, S, hS, hpS⟩ ↦
    ⟨?_, a, ha, b, hb, p, hp, hz, S, hS, hpS⟩⟩
  rw [hz]
  exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_dom_iff.mpr ⟨one, stM_checkName_iff.mpr
    ⟨ZFSet.pair a b, ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩, rfl⟩⟩, hp⟩

theorem isDef_mem_decodeRelName (hZF : M.IsZFModel) :
    M.StDef 5 (fun xs ↦ (xs 4).1 ∈ decodeRelName (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1) := by
  have htr := hZF.isTransitiveClass
  have hrud := hZF.isRudimentaryClosed
  -- Vars: 0:S, 1:c, 2:ab, 3:p, 4:b, 5:a, 6:U, 7:one, 8:θ, 9:g, 10:z
  exact (StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
    (StDef.of_mem 5 8).and <| (StDef.of_mem 4 8).and <| (StDef.of_mem 3 6).and <|
    ((isDef_isPair htr).relabel ![5, 4, 2]).and <|
    ((isDef_isCheckName hZF).relabel ![7, 2, 1]).and <|
    ((isDef_isPair htr).relabel ![1, 3, 10]).and <|
    ((isDef_pairMem htr).relabel ![2, 0, 9]).and <|
    (StDef.of_mem 3 0)).congr fun xs ↦ by
      simp only [mem_decodeRelName_iff, Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨fun ⟨a, ha, b, hb, p, hp, hz, S, hS, hpS⟩ ↦ ?_,
        fun ⟨a, b, p, ab, c, S, ha, hb, hp, hab, hc, hz, hS, hpS⟩ ↦
          ⟨a.1, ha, b.1, hb, p.1, hp, by rw [hz, hc, hab], S.1, hab ▸ hS, hpS⟩⟩
      have abM := hrud.pair_mem (htr.mem_of_mem (xs 2).2 ha) (htr.mem_of_mem (xs 2).2 hb)
      exact ⟨⟨a, htr.mem_of_mem (xs 2).2 ha⟩, ⟨b, htr.mem_of_mem (xs 2).2 hb⟩,
        ⟨p, htr.mem_of_mem (xs 0).2 hp⟩, ⟨ZFSet.pair a b, abM⟩,
        ⟨ZFSet.checkName (xs 1).1 (ZFSet.pair a b), hZF.stChckNam_mem (xs 1).2 abM⟩,
        ⟨S, pair_right_mem htr (htr.mem_of_mem (xs 3).2 hS)⟩,
        ha, hb, hp, rfl, rfl, hz, hS, hpS⟩

theorem IsZFModel.decodeRelName_mem (hZF : M.IsZFModel) {U one θ g : ZFSet.{u}}
    (hUM : U ∈ M) (honeM : one ∈ M) (hθM : θ ∈ M) (hgM : g ∈ M) :
    decodeRelName U one θ g ∈ M := by
  have hrud := hZF.isRudimentaryClosed
  let B := ((ZFSet.checkName one (θ.prod θ)).dom).prod U
  have hBM : B ∈ M := hrud.prod_mem
    (hZF.stDmMem (hZF.stChckNam_mem honeM (hrud.prod_mem hθM hθM))) hUM
  have hDef : M.StDef 1 (fun xs ↦ (xs 0).1 ∈ decodeRelName U one θ g) :=
    ((((isDef_mem_decodeRelName hZF).fix ⟨U, hUM⟩).fix ⟨one, honeM⟩).fix ⟨θ, hθM⟩).fix ⟨g, hgM⟩
  have hEq : decodeRelName U one θ g = B.sep (fun z ↦ z ∈ decodeRelName U one θ g) :=
    ZFSet.ext fun z ↦ by
      rw [ZFSet.mem_sep]
      exact ⟨fun h ↦ ⟨(ZFSet.mem_sep.mp (decodeRelName_def U one θ g ▸ h)).1, h⟩, fun h ↦ h.2⟩
  exact hEq ▸ hDef.sep_mem hZF.isTransitiveClass hZF.satisfiesComprehension hBM

theorem isDef_isDecodeRelName (hZF : M.IsZFModel) :
    M.StDef 5 (fun xs ↦ (xs 4).1 = decodeRelName (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1) :=
  (StDef.all ((StDef.of_mem 0 5).iff ((isDef_mem_decodeRelName hZF).relabel
    ![1, 2, 3, 4, 0]))).congr fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨fun hEq z ↦ by rw [hEq], fun hall ↦ ZFSet.ext fun z ↦ ?_⟩
      refine ⟨fun hz ↦ (hall ⟨z, hZF.isTransitiveClass.mem_of_mem (xs 4).2 hz⟩).mp hz,
        fun hz ↦ (hall ⟨z, hZF.isTransitiveClass.mem_of_mem
          (hZF.decodeRelName_mem (xs 0).2 (xs 1).2 (xs 2).2 (xs 3).2) hz⟩).mpr hz⟩

/-- Universal pool of candidate forcing-order codes `(θ, g)` in `M` with `0 < θ < κ` and
`g : (θ × θ) → [((κ ⇀_fin κ)^M)]^{≤ω}`. -/
noncomputable def candidatePool (M : ZFClass.{u}) (κ : Ordinal.{u}) : ZFSet.{u} :=
  let U := M.finPartialFuncsIn κ.toZFSet κ.toZFSet
  let CntU := (M.powersetIn U).sep M.IsModelCountable
  (κ.toZFSet.prod (M.powersetIn ((κ.toZFSet.prod κ.toZFSet).prod CntU))).sep fun c ↦
    ∃ θ g, c = ZFSet.pair θ g ∧ θ ∈ κ.toZFSet ∧ (∅ : ZFSet.{u}) ∈ θ ∧
      g ∈ M.funcSpaceIn (θ.prod θ) CntU

theorem candidatePool_def (M : ZFClass.{u}) (κ : Ordinal.{u}) :
    M.candidatePool κ =
      (κ.toZFSet.prod (M.powersetIn ((κ.toZFSet.prod κ.toZFSet).prod
        ((M.powersetIn (M.finPartialFuncsIn κ.toZFSet κ.toZFSet)).sep M.IsModelCountable)))).sep
      fun c ↦ ∃ θ g, c = ZFSet.pair θ g ∧ θ ∈ κ.toZFSet ∧ (∅ : ZFSet.{u}) ∈ θ ∧
        g ∈ M.funcSpaceIn (θ.prod θ)
          ((M.powersetIn (M.finPartialFuncsIn κ.toZFSet κ.toZFSet)).sep M.IsModelCountable) :=
  rfl

@[simp]
theorem mem_candidatePool_iff {κ : Ordinal.{u}} {c : ZFSet.{u}} :
    c ∈ M.candidatePool κ ↔
      ∃ θ g, c = ZFSet.pair θ g ∧ θ ∈ κ.toZFSet ∧ (∅ : ZFSet.{u}) ∈ θ ∧
        g ∈ M.funcSpaceIn (θ.prod θ)
          ((M.powersetIn (M.finPartialFuncsIn κ.toZFSet κ.toZFSet)).sep M.IsModelCountable) := by
  rw [candidatePool_def, ZFSet.mem_sep]
  refine ⟨fun h ↦ h.2, fun ⟨θ, g, hc, hθκ, h0θ, hg⟩ ↦ ⟨?_, θ, g, hc, hθκ, h0θ, hg⟩⟩
  rw [hc]
  have hθsub : θ ⊆ κ.toZFSet := fun x hx ↦
    (ZFSet.isOrdinal_toZFSet κ).isTransitive.mem_trans hx hθκ
  obtain ⟨hgM, hgf⟩ := mem_funcSpaceIn_iff.mp hg
  refine ZFSet.pair_mem_prod.mpr ⟨hθκ, mem_powersetIn_iff.mpr ⟨fun z hz ↦ ?_, hgM⟩⟩
  obtain ⟨ab, hab, S, hS, rfl⟩ := ZFSet.mem_prod.mp (hgf.1 hz)
  obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hab
  exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hθsub ha, hθsub hb⟩, hS⟩

/-- Helper: given injections `j : A ↪ B` and `ι : C ↪ D` in `M` with `∅ ∈ D`,
`M.funcSpaceIn A C` injects inside `M` into `M.funcSpaceIn B D`. -/
private lemma funcSpaceIn_inj_of_inj (hZF : M.IsZFModel) {A B C D j ι : ZFSet.{u}}
    (hAM : A ∈ M) (hBM : B ∈ M) (hCM : C ∈ M) (hDM : D ∈ M) (h0D : (∅ : ZFSet.{u}) ∈ D)
    (hjM : j ∈ M) (hιM : ι ∈ M)
    (hj : ZFSet.IsZFInjection A B j) (hι : ZFSet.IsZFInjection C D ι) :
    ∃ e ∈ M, ZFSet.IsZFInjection (M.funcSpaceIn A C) (M.funcSpaceIn B D) e := by
  have htr := hZF.isTransitiveClass
  have hrud := hZF.isRudimentaryClosed
  have hcomp := hZF.satisfiesComprehension
  have h0M : (∅ : ZFSet.{u}) ∈ M := hrud.empty_mem
  let FAC := M.funcSpaceIn A C
  let FBD := M.funcSpaceIn B D
  have hFACM : FAC ∈ M := hZF.funcSpaceIn_mem hAM hCM
  have hFBDM : FBD ∈ M := hZF.funcSpaceIn_mem hBM hDM
  let e : ZFSet.{u} := (FAC.prod FBD).sep fun z ↦
    ∃ g h : M, z = ZFSet.pair g.1 h.1 ∧
      ∀ b d : M, b.1 ∈ B → d.1 ∈ D →
        (ZFSet.pair b.1 d.1 ∈ h.1 ↔
          (∃ a c : M, ZFSet.pair a.1 b.1 ∈ j ∧ ZFSet.pair a.1 c.1 ∈ g.1 ∧
            ZFSet.pair c.1 d.1 ∈ ι) ∨
          ((¬ ∃ a : M, ZFSet.pair a.1 b.1 ∈ j) ∧ d.1 = ∅))
  have heM : e ∈ M := by
    -- Inner predicate on (g, h): vars 0:d, 1:b, 2:h, 3:g
    have hMemBD : M.StDef 4 (fun ys ↦ (ys 1).1 ∈ B → (ys 0).1 ∈ D →
        (ZFSet.pair (ys 1).1 (ys 0).1 ∈ (ys 2).1 ↔
          (∃ a c : M, ZFSet.pair a.1 (ys 1).1 ∈ j ∧ ZFSet.pair a.1 c.1 ∈ (ys 3).1 ∧
            ZFSet.pair c.1 (ys 0).1 ∈ ι) ∨
          ((¬ ∃ a : M, ZFSet.pair a.1 (ys 1).1 ∈ j) ∧ (ys 0).1 = ∅))) :=
      ((StDef.of_mem_const 1 ⟨B, hBM⟩).imp <| (StDef.of_mem_const 0 ⟨D, hDM⟩).imp <|
        ((isDef_pairMem htr).relabel ![1, 0, 2]).iff <|
          ((StDef.ex <| StDef.ex <|
            (stDef_pairMem_const htr ⟨j, hjM⟩ 1 3).and <|
            ((isDef_pairMem htr).relabel ![1, 0, 5]).and <|
            (stDef_pairMem_const htr ⟨ι, hιM⟩ 0 2)).or
          (((StDef.ex (stDef_pairMem_const htr ⟨j, hjM⟩ 0 2)).not).and
            (StDef.of_const_eq 0 ⟨∅, h0M⟩)))).congr fun ys ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Subtype.ext_iff]
    have hDef : M.StDef 1 (fun xs ↦ ∃ g h : M, (xs 0).1 = ZFSet.pair g.1 h.1 ∧
        ∀ b d : M, b.1 ∈ B → d.1 ∈ D →
          (ZFSet.pair b.1 d.1 ∈ h.1 ↔
            (∃ a c : M, ZFSet.pair a.1 b.1 ∈ j ∧ ZFSet.pair a.1 c.1 ∈ g.1 ∧
              ZFSet.pair c.1 d.1 ∈ ι) ∨
            ((¬ ∃ a : M, ZFSet.pair a.1 b.1 ∈ j) ∧ d.1 = ∅))) :=
      (StDef.ex <| StDef.ex <| ((isDef_isPair htr).relabel ![1, 0, 2]).and
        ((StDef.all <| StDef.all hMemBD).relabel ![0, 1])).congr fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
    exact hDef.sep_mem htr hcomp (hrud.prod_mem hFACM hFBDM)
  refine ⟨e, heM, ⟨ZFSet.sep_subset, fun g hg ↦ ?_⟩, fun g₁ hg₁ g₂ hg₂ h h1 h2 ↦ ?_⟩
  · obtain ⟨hgM, hgf⟩ := mem_funcSpaceIn_iff.mp hg
    let hval : ZFSet.{u} := (B.prod D).sep fun z ↦
      ∃ b d : M, z = ZFSet.pair b.1 d.1 ∧
        ((∃ a c : M, ZFSet.pair a.1 b.1 ∈ j ∧ ZFSet.pair a.1 c.1 ∈ g ∧
          ZFSet.pair c.1 d.1 ∈ ι) ∨
         ((¬ ∃ a : M, ZFSet.pair a.1 b.1 ∈ j) ∧ d.1 = ∅))
    have hhM : hval ∈ M := by
      have hDefH : M.StDef 1 (fun xs ↦ ∃ b d : M, (xs 0).1 = ZFSet.pair b.1 d.1 ∧
          ((∃ a c : M, ZFSet.pair a.1 b.1 ∈ j ∧ ZFSet.pair a.1 c.1 ∈ g ∧
            ZFSet.pair c.1 d.1 ∈ ι) ∨
           ((¬ ∃ a : M, ZFSet.pair a.1 b.1 ∈ j) ∧ d.1 = ∅))) :=
        (StDef.ex <| StDef.ex <| ((isDef_isPair htr).relabel ![1, 0, 2]).and <|
          ((StDef.ex <| StDef.ex <|
            (stDef_pairMem_const htr ⟨j, hjM⟩ 1 3).and <|
            (stDef_pairMem_const htr ⟨g, hgM⟩ 1 0).and <|
            (stDef_pairMem_const htr ⟨ι, hιM⟩ 0 2)).or
          (((StDef.ex (stDef_pairMem_const htr ⟨j, hjM⟩ 0 2)).not).and
            (StDef.of_const_eq 0 ⟨∅, h0M⟩)))).congr fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Subtype.ext_iff]
      exact hDefH.sep_mem htr hcomp (hrud.prod_mem hBM hDM)
    have hspec : ∀ b d : M, b.1 ∈ B → d.1 ∈ D →
        (ZFSet.pair b.1 d.1 ∈ hval ↔
          (∃ a c : M, ZFSet.pair a.1 b.1 ∈ j ∧ ZFSet.pair a.1 c.1 ∈ g ∧
            ZFSet.pair c.1 d.1 ∈ ι) ∨
          ((¬ ∃ a : M, ZFSet.pair a.1 b.1 ∈ j) ∧ d.1 = ∅)) := fun b d hb hd ↦ by
      rw [ZFSet.mem_sep]
      refine ⟨fun ⟨_, b', d', hEq, hcond⟩ ↦ ?_,
        fun hcond ↦ ⟨ZFSet.pair_mem_prod.mpr ⟨hb, hd⟩, b, d, rfl, hcond⟩⟩
      obtain ⟨hbEq, hdEq⟩ := ZFSet.pair_injective hEq
      rwa [Subtype.ext hbEq, Subtype.ext hdEq]
    have hhF : ZFSet.IsFunc B D hval := ⟨ZFSet.sep_subset, fun b hb ↦ by
      let bm : M := ⟨b, htr.mem_of_mem hBM hb⟩
      by_cases hex : ∃ a : M, ZFSet.pair a.1 b ∈ j
      · obtain ⟨a, hab⟩ := hex
        have haA := (ZFSet.pair_mem_prod.mp (hj.1.1 hab)).1
        obtain ⟨c, hac, hcuniq⟩ := hgf.2 a.1 haA
        have hcC := (ZFSet.pair_mem_prod.mp (hgf.1 hac)).2
        obtain ⟨d, hcd, hduniq⟩ := hι.1.2 c hcC
        have hdD := (ZFSet.pair_mem_prod.mp (hι.1.1 hcd)).2
        refine ⟨d, (hspec bm ⟨d, htr.mem_of_mem hDM hdD⟩ hb hdD).mpr
            (.inl ⟨a, ⟨c, htr.mem_of_mem hCM hcC⟩, hab, hac, hcd⟩), fun d' hd' ↦ ?_⟩
        have hd'D := (ZFSet.pair_mem_prod.mp (ZFSet.sep_subset hd')).2
        rcases (hspec bm ⟨d', htr.mem_of_mem hDM hd'D⟩ hb hd'D).mp hd' with
          ⟨a', c', ha'b, ha'c', hc'd'⟩ | ⟨hno, _⟩
        · have haEq : a'.1 = a.1 := hj.2 a'.1 (ZFSet.pair_mem_prod.mp (hj.1.1 ha'b)).1
            a.1 haA b ha'b hab
          have hcEq : c'.1 = c := hcuniq c'.1 (haEq ▸ ha'c')
          exact hduniq d' (hcEq ▸ hc'd')
        · exact (hno ⟨a, hab⟩).elim
      · refine ⟨∅, (hspec bm ⟨∅, h0M⟩ hb h0D).mpr (.inr ⟨hex, rfl⟩), fun d' hd' ↦ ?_⟩
        have hd'D := (ZFSet.pair_mem_prod.mp (ZFSet.sep_subset hd')).2
        rcases (hspec bm ⟨d', htr.mem_of_mem hDM hd'D⟩ hb hd'D).mp hd' with
          ⟨a, _, hab, _, _⟩ | ⟨_, h0⟩
        · exact (hex ⟨a, hab⟩).elim
        · exact h0⟩
    refine ⟨hval, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hg, mem_funcSpaceIn_iff.mpr
        ⟨hhM, hhF⟩⟩, ⟨g, hgM⟩, ⟨hval, hhM⟩, rfl, hspec⟩, fun h' hh' ↦ ?_⟩
    obtain ⟨hh'prod, g', h'', hEq, hspec'⟩ := ZFSet.mem_sep.mp hh'
    obtain ⟨hgEq, hhEq⟩ := ZFSet.pair_injective hEq
    have hh'F := (mem_funcSpaceIn_iff.mp (ZFSet.pair_mem_prod.mp hh'prod).2).2
    refine ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · obtain ⟨b, hb, d, hd, rfl⟩ := ZFSet.mem_prod.mp (hh'F.1 hz)
      have hz'' : ZFSet.pair b d ∈ h''.1 := hhEq ▸ hz
      have hcond := (hspec' ⟨b, htr.mem_of_mem hBM hb⟩ ⟨d, htr.mem_of_mem hDM hd⟩ hb hd).mp hz''
      exact (hspec ⟨b, htr.mem_of_mem hBM hb⟩ ⟨d, htr.mem_of_mem hDM hd⟩ hb hd).mpr (hgEq ▸ hcond)
    · obtain ⟨b, hb, d, hd, rfl⟩ := ZFSet.mem_prod.mp (hhF.1 hz)
      have hcond := (hspec ⟨b, htr.mem_of_mem hBM hb⟩ ⟨d, htr.mem_of_mem hDM hd⟩ hb hd).mp hz
      exact hhEq.symm ▸
        (hspec' ⟨b, htr.mem_of_mem hBM hb⟩ ⟨d, htr.mem_of_mem hDM hd⟩ hb hd).mpr (hgEq.symm ▸ hcond)
  · obtain ⟨_, g₁', h₁', hEq1, hs1⟩ := ZFSet.mem_sep.mp h1
    obtain ⟨_, g₂', h₂', hEq2, hs2⟩ := ZFSet.mem_sep.mp h2
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq1
    obtain ⟨rfl, hhEq⟩ := ZFSet.pair_injective hEq2
    have hg1F := (mem_funcSpaceIn_iff.mp hg₁).2
    have hg2F := (mem_funcSpaceIn_iff.mp hg₂).2
    have hsub : ∀ g₁_f g₂_f : M, ZFSet.IsFunc A C g₁_f.1 → ZFSet.IsFunc A C g₂_f.1 →
        (∀ b d : M, b.1 ∈ B → d.1 ∈ D →
          (ZFSet.pair b.1 d.1 ∈ h₁'.1 ↔
            (∃ a c : M, ZFSet.pair a.1 b.1 ∈ j ∧ ZFSet.pair a.1 c.1 ∈ g₁_f.1 ∧
              ZFSet.pair c.1 d.1 ∈ ι) ∨
            ((¬ ∃ a : M, ZFSet.pair a.1 b.1 ∈ j) ∧ d.1 = ∅))) →
        (∀ b d : M, b.1 ∈ B → d.1 ∈ D →
          (ZFSet.pair b.1 d.1 ∈ h₁'.1 ↔
            (∃ a c : M, ZFSet.pair a.1 b.1 ∈ j ∧ ZFSet.pair a.1 c.1 ∈ g₂_f.1 ∧
              ZFSet.pair c.1 d.1 ∈ ι) ∨
            ((¬ ∃ a : M, ZFSet.pair a.1 b.1 ∈ j) ∧ d.1 = ∅))) →
        g₁_f.1 ⊆ g₂_f.1 := fun g₁_f g₂_f hf1 _ hsp1 hsp2 z hz ↦ by
      obtain ⟨a, ha, c, hc, rfl⟩ := ZFSet.mem_prod.mp (hf1.1 hz)
      obtain ⟨b, hab, _⟩ := hj.1.2 a ha
      have hbB := (ZFSet.pair_mem_prod.mp (hj.1.1 hab)).2
      obtain ⟨d, hcd, _⟩ := hι.1.2 c hc
      have hdD := (ZFSet.pair_mem_prod.mp (hι.1.1 hcd)).2
      have hbd : ZFSet.pair b d ∈ h₁'.1 :=
        (hsp1 ⟨b, htr.mem_of_mem hBM hbB⟩ ⟨d, htr.mem_of_mem hDM hdD⟩ hbB hdD).mpr
          (.inl ⟨⟨a, htr.mem_of_mem hAM ha⟩, ⟨c, htr.mem_of_mem hCM hc⟩, hab, hz, hcd⟩)
      rcases (hsp2 ⟨b, htr.mem_of_mem hBM hbB⟩ ⟨d, htr.mem_of_mem hDM hdD⟩ hbB hdD).mp hbd with
        ⟨a', c', ha'b, ha'c', hc'd⟩ | ⟨hno, _⟩
      · have haEq : a'.1 = a := hj.2 a'.1 (ZFSet.pair_mem_prod.mp (hj.1.1 ha'b)).1 a ha b ha'b hab
        have hcEq : c'.1 = c := hι.2 c'.1 (ZFSet.pair_mem_prod.mp (hι.1.1 hc'd)).1 c hc d hc'd hcd
        rwa [← haEq, ← hcEq]
      · exact (hno ⟨⟨a, htr.mem_of_mem hAM ha⟩, hab⟩).elim
    have hs2' : ∀ b d : M, b.1 ∈ B → d.1 ∈ D →
        (ZFSet.pair b.1 d.1 ∈ h₁'.1 ↔
          (∃ a c : M, ZFSet.pair a.1 b.1 ∈ j ∧ ZFSet.pair a.1 c.1 ∈ g₂'.1 ∧
            ZFSet.pair c.1 d.1 ∈ ι) ∨
          ((¬ ∃ a : M, ZFSet.pair a.1 b.1 ∈ j) ∧ d.1 = ∅)) :=
      fun b d hb hd ↦ hhEq ▸ hs2 b d hb hd
    exact ZFSet.ext fun z ↦ ⟨fun hz ↦ hsub g₁' g₂' hg1F hg2F hs1 hs2' hz,
      fun hz ↦ hsub g₂' g₁' hg2F hg1F hs2' hs1 hz⟩

/-- Under `ω < κ`, `M.IsInnerModelRegularCardinal κ`, and `M.HasModelWeakPowerEq κ`,
`M.candidatePool κ ∈ M` and there exists a bookkeeping function `Φ ∈ M` from `κ.toZFSet` onto
`M.candidatePool κ` hitting every candidate at a nonzero ordinal `γ ∈ κ.toZFSet`. -/
theorem IsZFCModel.exists_bookkeeping (hM : M.IsZFCModel) {κ : Ordinal.{u}}
    (hω : Ordinal.omega0 < κ) (hreg : M.IsInnerModelRegularCardinal κ)
    (hwp : M.HasModelWeakPowerEq κ) :
    M.candidatePool κ ∈ M ∧
    ∃ Φ ∈ M, ZFSet.IsFunc κ.toZFSet (M.candidatePool κ) Φ ∧
      ∀ c ∈ M.candidatePool κ, ∃ γ ∈ κ.toZFSet, γ ≠ ∅ ∧ ZFSet.pair γ c ∈ Φ := by
  have hZF := hM.isZFModel
  have htr := hZF.isTransitiveClass
  have hrud := hZF.isRudimentaryClosed
  have hcomp := hZF.satisfiesComprehension
  have hκC := hreg.2.1
  have hκM := hκC.1
  have hωM := hZF.stOmg0_toZFSet_mem
  have h0M : (∅ : ZFSet.{u}) ∈ M := hrud.empty_mem
  have h0κ : (∅ : ZFSet.{u}) ∈ κ.toZFSet := by
    rw [← Ordinal.toZFSet_zero]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans hω)
  let U := M.finPartialFuncsIn κ.toZFSet κ.toZFSet
  have hUM : U ∈ M := hZF.finPartialFuncsIn_mem hκM hκM
  obtain ⟨ιU, hιUM, hιU⟩ := hZF.finPartialFuncsIn_inj hω.le hκC
  let CntU := (M.powersetIn U).sep M.IsModelCountable
  obtain ⟨hCntUM, ιC, hιCM, hιC⟩ :=
    hM.countableSubsets_inj_of_hasModelWeakPowerEq hω hreg hwp hUM hιUM hιU
  let PBig := M.powersetIn ((κ.toZFSet.prod κ.toZFSet).prod CntU)
  have hPBigM : PBig ∈ M := hZF.powersetIn_mem (hrud.prod_mem (hrud.prod_mem hκM hκM) hCntUM)
  let C := M.candidatePool κ
  have hCM : C ∈ M := by
    have hEq : C = (κ.toZFSet.prod PBig).sep fun c ↦
        ∃ θ g : M, c = ZFSet.pair θ.1 g.1 ∧ θ.1 ∈ κ.toZFSet ∧ (∅ : ZFSet.{u}) ∈ θ.1 ∧
          ZFSet.IsFunc (θ.1.prod θ.1) CntU g.1 := ZFSet.ext fun c ↦ by
      dsimp only [C]
      rw [candidatePool_def, ZFSet.mem_sep, ZFSet.mem_sep]
      refine and_congr_right fun hc ↦ ⟨fun ⟨θ, g, hEq, hθ, h0, hg⟩ ↦
        ⟨⟨θ, htr.mem_of_mem hκM hθ⟩, ⟨g, (mem_funcSpaceIn_iff.mp hg).1⟩,
          hEq, hθ, h0, (mem_funcSpaceIn_iff.mp hg).2⟩,
        fun ⟨θ, g, hEq, hθ, h0, hg⟩ ↦
          ⟨θ.1, g.1, hEq, hθ, h0, mem_funcSpaceIn_iff.mpr ⟨g.2, hg⟩⟩⟩
    rw [hEq]
    -- Vars: 0:p, 1:g, 2:θ, 3:c
    have hDef : M.StDef 1 (fun xs ↦ ∃ θ g : M, (xs 0).1 = ZFSet.pair θ.1 g.1 ∧
        θ.1 ∈ κ.toZFSet ∧ (∅ : ZFSet.{u}) ∈ θ.1 ∧ ZFSet.IsFunc (θ.1.prod θ.1) CntU g.1) :=
      (StDef.ex <| StDef.ex <| StDef.ex <|
        ((isDef_isPair htr).relabel ![2, 1, 3]).and <|
        (StDef.of_mem_const 2 ⟨κ.toZFSet, hκM⟩).and <|
        (StDef.of_const_mem ⟨∅, h0M⟩ 2).and <|
        ((isDef_isProd htr).relabel ![2, 2, 0]).and <|
        (((isDef_isFunc htr).relabel (n := 3) ![1, 0, 2]).fix ⟨CntU, hCntUM⟩).relabel
          ![0, 1]).congr fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨fun ⟨θ, g, hc, hθ, h0, hg⟩ ↦
            ⟨θ, g, ⟨θ.1.prod θ.1, hrud.prod_mem θ.2 θ.2⟩, hc, hθ, h0, rfl, hg⟩,
          fun ⟨θ, g, p, hc, hθ, h0, hp, hg⟩ ↦ ⟨θ, g, hc, hθ, h0, hp ▸ hg⟩⟩
    exact hDef.sep_mem htr hcomp (hrud.prod_mem hκM hPBigM)
  refine ⟨hCM, ?_⟩
  -- Build an injection `ι : C ↪ κ.toZFSet` in `M`.
  have hωC : M.IsInnerModelCardinal Ordinal.omega0 :=
    Cardinal.ord_aleph0 ▸ isInnerModelCardinal_ord ℵ₀ (Cardinal.ord_aleph0.symm ▸ hωM)
  let B := M.powersetIn (PBig.prod κ.toZFSet)
  have hBM : B ∈ M := hZF.powersetIn_mem (hrud.prod_mem hPBigM hκM)
  let Θ0 := κ.toZFSet.sep fun θ ↦ (∅ : ZFSet.{u}) ∈ θ
  have hΘ0M : Θ0 ∈ M := (StDef.of_const_mem ⟨∅, h0M⟩ 0).sep_mem htr hcomp hκM
  let Rsel : ZFSet.{u} := (Θ0.prod B).sep fun z ↦
    ∃ θ e : M, z = ZFSet.pair θ.1 e.1 ∧
      ∃ F : M, (∀ g : M, g.1 ∈ F.1 ↔ ZFSet.IsFunc (θ.1.prod θ.1) CntU g.1) ∧
        ZFSet.IsZFInjection F.1 κ.toZFSet e.1
  have hRselM : Rsel ∈ M := by
    have hDefF : M.StDef 2 (fun ys ↦ ∀ g : M, g.1 ∈ (ys 1).1 ↔
        ZFSet.IsFunc ((ys 0).1.prod (ys 0).1) CntU g.1) :=
      (StDef.ex <| ((isDef_isProd htr).relabel ![1, 1, 0]).and <|
        (StDef.all <| (StDef.of_mem 0 3).iff
          ((((isDef_isFunc htr).relabel (n := 3) ![1, 0, 2]).fix ⟨CntU, hCntUM⟩).relabel
            ![1, 0]))).congr fun ys ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨fun h ↦ ⟨⟨_, hrud.prod_mem (ys 0).2 (ys 0).2⟩, rfl, h⟩,
          fun ⟨p, hp, h⟩ g ↦ hp ▸ h g⟩
    have hDef : M.StDef 1 (fun xs ↦ ∃ θ e : M, (xs 0).1 = ZFSet.pair θ.1 e.1 ∧
        ∃ F : M, (∀ g : M, g.1 ∈ F.1 ↔ ZFSet.IsFunc (θ.1.prod θ.1) CntU g.1) ∧
          ZFSet.IsZFInjection F.1 κ.toZFSet e.1) :=
      (StDef.ex <| StDef.ex <| ((isDef_isPair htr).relabel ![1, 0, 2]).and <|
        StDef.ex <| (hDefF.relabel ![2, 0]).and <|
          ((((isDef_isInj htr).relabel (n := 3) ![1, 0, 2]).fix ⟨κ.toZFSet, hκM⟩).relabel
            ![0, 1])).congr fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact hDef.sep_mem htr hcomp (hrud.prod_mem hΘ0M hBM)
  have hRtot : ∀ θ ∈ Θ0, ∃ e ∈ B, ZFSet.pair θ e ∈ Rsel := fun θ hθΘ ↦ by
    obtain ⟨hθκ, _⟩ := ZFSet.mem_sep.mp hθΘ
    obtain ⟨α, hακ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hθκ
    have hαM := htr.mem_of_mem hκM hθκ
    obtain ⟨γ, hγα, hγC, fγ, hfγM, hfγ⟩ := hZF.exists_isInnerModelCardinal_bij_ord hαM
    let ν : Ordinal.{u} := max γ Ordinal.omega0
    have hων : Ordinal.omega0 ≤ ν := le_max_right _ _
    have hνκ : ν < κ := max_lt (hγα.trans_lt hακ) hω
    have hνC : M.IsInnerModelCardinal ν := by
      rcases le_total γ Ordinal.omega0 with hle | hle
      · rw [show ν = Ordinal.omega0 from max_eq_right hle]; exact hωC
      · rw [show ν = γ from max_eq_left hle]; exact hγC
    have hνM := hνC.1
    obtain ⟨πν, hπνM, hπν⟩ := hZF.stExst_isZFInjection_prod_self hων hνC
    let fα := ZFSet.funcInv α.toZFSet γ.toZFSet fγ
    have hfαM := hZF.funcInv_mem hγC.1 hαM hfγM
    have hfα : ZFSet.IsZFInjection α.toZFSet ν.toZFSet fα :=
      (ZFSet.isZFBijection_funcInv hfγ).isZFInjection.mono_codomain fun z hz ↦ by
        obtain ⟨β, hβγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hβγ.trans_le (le_max_left _ _))
    let prodMap : ZFSet.{u} := ((α.toZFSet.prod α.toZFSet).prod (ν.toZFSet.prod ν.toZFSet)).sep
      fun z ↦ ∃ a b c d : M, z = ZFSet.pair (ZFSet.pair a.1 b.1) (ZFSet.pair c.1 d.1) ∧
        ZFSet.pair a.1 c.1 ∈ fα ∧ ZFSet.pair b.1 d.1 ∈ fα
    have hpmM : prodMap ∈ M := by
      -- Vars: 0:cd, 1:ab, 2:d, 3:c, 4:b, 5:a, 6:z
      have hDef : M.StDef 1 (fun xs ↦ ∃ a b c d : M,
          (xs 0).1 = ZFSet.pair (ZFSet.pair a.1 b.1) (ZFSet.pair c.1 d.1) ∧
          ZFSet.pair a.1 c.1 ∈ fα ∧ ZFSet.pair b.1 d.1 ∈ fα) :=
        (StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
          ((isDef_isPair htr).relabel ![5, 4, 1]).and <|
          ((isDef_isPair htr).relabel ![3, 2, 0]).and <|
          ((isDef_isPair htr).relabel ![1, 0, 6]).and <|
          (stDef_pairMem_const htr ⟨fα, hfαM⟩ 5 3).and <|
          (stDef_pairMem_const htr ⟨fα, hfαM⟩ 4 2)).congr fun xs ↦ by
            simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]
            exact ⟨fun ⟨a, b, c, d, hz, h1, h2⟩ ↦ ⟨a, b, c, d, ⟨_, hrud.pair_mem a.2 b.2⟩,
                ⟨_, hrud.pair_mem c.2 d.2⟩, rfl, rfl, hz, h1, h2⟩,
              fun ⟨a, b, c, d, ab, cd, hab, hcd, hz, h1, h2⟩ ↦
                ⟨a, b, c, d, by rw [hz, hab, hcd], h1, h2⟩⟩
      exact hDef.sep_mem htr hcomp
        (hrud.prod_mem (hrud.prod_mem hαM hαM) (hrud.prod_mem hνM hνM))
    have hpmInj : ZFSet.IsZFInjection (α.toZFSet.prod α.toZFSet) (ν.toZFSet.prod ν.toZFSet)
        prodMap := by
      refine ⟨⟨ZFSet.sep_subset, fun z hz ↦ ?_⟩, fun z₁ _ z₂ _ w h1 h2 ↦ ?_⟩
      · obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hz
        obtain ⟨c, hac, hcu⟩ := hfα.1.2 a ha
        obtain ⟨d, hbd, hdu⟩ := hfα.1.2 b hb
        refine ⟨ZFSet.pair c d, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hz,
            ZFSet.pair_mem_prod.mpr ⟨(ZFSet.pair_mem_prod.mp (hfα.1.1 hac)).2,
              (ZFSet.pair_mem_prod.mp (hfα.1.1 hbd)).2⟩⟩,
            ⟨a, htr.mem_of_mem hαM ha⟩, ⟨b, htr.mem_of_mem hαM hb⟩,
            ⟨c, pair_right_mem htr (htr.mem_of_mem hfαM hac)⟩,
            ⟨d, pair_right_mem htr (htr.mem_of_mem hfαM hbd)⟩, rfl, hac, hbd⟩, fun w hw ↦ ?_⟩
        obtain ⟨_, a', b', c', d', hEq, ha'c', hb'd'⟩ := ZFSet.mem_sep.mp hw
        obtain ⟨h1, h2⟩ := ZFSet.pair_injective hEq
        obtain ⟨haEq, hbEq⟩ := ZFSet.pair_injective h1
        rw [h2, hcu c'.1 (haEq ▸ ha'c'), hdu d'.1 (hbEq ▸ hb'd')]
      · obtain ⟨_, a₁, b₁, c₁, d₁, hEq1, ha1, hb1⟩ := ZFSet.mem_sep.mp h1
        obtain ⟨_, a₂, b₂, c₂, d₂, hEq2, ha2, hb2⟩ := ZFSet.mem_sep.mp h2
        obtain ⟨hz1, hw1⟩ := ZFSet.pair_injective hEq1
        obtain ⟨hz2, hw2⟩ := ZFSet.pair_injective hEq2
        obtain ⟨hcEq, hdEq⟩ := ZFSet.pair_injective (hw1.symm.trans hw2)
        have haEq := hfα.2 a₁.1 (ZFSet.pair_mem_prod.mp (hfα.1.1 ha1)).1
          a₂.1 (ZFSet.pair_mem_prod.mp (hfα.1.1 ha2)).1 c₁.1 ha1 (hcEq ▸ ha2)
        have hbEq := hfα.2 b₁.1 (ZFSet.pair_mem_prod.mp (hfα.1.1 hb1)).1
          b₂.1 (ZFSet.pair_mem_prod.mp (hfα.1.1 hb2)).1 d₁.1 hb1 (hdEq ▸ hb2)
        rw [hz1, hz2, haEq, hbEq]
    let j := ZFSet.funcComp (α.toZFSet.prod α.toZFSet) ν.toZFSet prodMap πν
    have hjM := hZF.funcComp_mem (hrud.prod_mem hαM hαM) (hrud.prod_mem hνM hνM) hνM
      hpmM hπνM hpmInj.1.1
    have hjInj := ZFSet.isZFInjection_funcComp hpmInj hπν
    obtain ⟨e1, he1M, he1⟩ := funcSpaceIn_inj_of_inj hZF (hrud.prod_mem hαM hαM) hνM hCntUM hκM
      h0κ hjM hιCM hjInj hιC
    obtain ⟨e2, he2M, he2⟩ := hM.funcSpaceIn_inj_of_hasModelWeakPowerEq hω hreg hwp hνκ
    let Fθ := M.funcSpaceIn (α.toZFSet.prod α.toZFSet) CntU
    have hFθM : Fθ ∈ M := hZF.funcSpaceIn_mem (hrud.prod_mem hαM hαM) hCntUM
    let e := ZFSet.funcComp Fθ κ.toZFSet e1 e2
    have heM : e ∈ M := hZF.funcComp_mem hFθM (hZF.funcSpaceIn_mem hνM hκM) hκM he1M he2M he1.1.1
    have heInj : ZFSet.IsZFInjection Fθ κ.toZFSet e := ZFSet.isZFInjection_funcComp he1 he2
    have hFθsub : Fθ ⊆ PBig := fun g hg ↦ by
      have hαsub : α.toZFSet ⊆ κ.toZFSet := fun x hx ↦
        (ZFSet.isOrdinal_toZFSet κ).isTransitive.mem_trans hx hθκ
      obtain ⟨hgM, hgf⟩ := mem_funcSpaceIn_iff.mp hg
      refine mem_powersetIn_iff.mpr ⟨fun z hz ↦ ?_, hgM⟩
      obtain ⟨ab, hab, S, hS, rfl⟩ := ZFSet.mem_prod.mp (hgf.1 hz)
      obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hab
      exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hαsub ha, hαsub hb⟩, hS⟩
    have heB : e ∈ B := mem_powersetIn_iff.mpr ⟨fun z hz ↦ by
      obtain ⟨g, hg, ξ, hξ, rfl⟩ := ZFSet.mem_prod.mp (heInj.1.1 hz)
      exact ZFSet.pair_mem_prod.mpr ⟨hFθsub hg, hξ⟩, heM⟩
    refine ⟨e, heB, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hθΘ, heB⟩,
      ⟨α.toZFSet, hαM⟩, ⟨e, heM⟩, rfl, ⟨Fθ, hFθM⟩,
      fun g ↦ ⟨fun hg ↦ (mem_funcSpaceIn_iff.mp hg).2, fun hg ↦ mem_funcSpaceIn_iff.mpr ⟨g.2, hg⟩⟩,
      heInj⟩⟩
  obtain ⟨Emap, hEmapM, hEmapF, hEmapR⟩ := hM.exists_choice_func hΘ0M hBM hRselM hRtot
  obtain ⟨πκ, hπκM, hπκ⟩ := hZF.stExst_isZFInjection_prod_self hω.le hκC
  let ι : ZFSet.{u} := (C.prod κ.toZFSet).sep fun z ↦
    ∃ θ g e ξ η : M, z = ZFSet.pair (ZFSet.pair θ.1 g.1) η.1 ∧
      ZFSet.pair θ.1 e.1 ∈ Emap ∧ ZFSet.pair g.1 ξ.1 ∈ e.1 ∧
      ZFSet.pair (ZFSet.pair θ.1 ξ.1) η.1 ∈ πκ
  have hιM : ι ∈ M := by
    -- Vars: 0:p2, 1:p1, 2:η, 3:ξ, 4:e, 5:g, 6:θ, 7:z
    have hDef : M.StDef 1 (fun xs ↦ ∃ θ g e ξ η : M,
        (xs 0).1 = ZFSet.pair (ZFSet.pair θ.1 g.1) η.1 ∧
        ZFSet.pair θ.1 e.1 ∈ Emap ∧ ZFSet.pair g.1 ξ.1 ∈ e.1 ∧
        ZFSet.pair (ZFSet.pair θ.1 ξ.1) η.1 ∈ πκ) :=
      (StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
        ((isDef_isPair htr).relabel ![6, 5, 1]).and <|
        ((isDef_isPair htr).relabel ![1, 2, 7]).and <|
        (stDef_pairMem_const htr ⟨Emap, hEmapM⟩ 6 4).and <|
        ((isDef_pairMem htr).relabel ![5, 3, 4]).and <|
        ((isDef_isPair htr).relabel ![6, 3, 0]).and <|
        (stDef_pairMem_const htr ⟨πκ, hπκM⟩ 0 2)).congr fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          exact ⟨fun ⟨θ, g, e, ξ, η, hz, h1, h2, h3⟩ ↦ ⟨θ, g, e, ξ, η,
              ⟨_, hrud.pair_mem θ.2 g.2⟩, ⟨_, hrud.pair_mem θ.2 ξ.2⟩, rfl, hz, h1, h2, rfl, h3⟩,
            fun ⟨θ, g, e, ξ, η, p1, p2, hp1, hz, h1, h2, hp2, h3⟩ ↦
              ⟨θ, g, e, ξ, η, by rw [hz, hp1], h1, h2, hp2 ▸ h3⟩⟩
    exact hDef.sep_mem htr hcomp (hrud.prod_mem hCM hκM)
  have hιInj : ZFSet.IsZFInjection C κ.toZFSet ι := by
    refine ⟨⟨ZFSet.sep_subset, fun c hc ↦ ?_⟩, fun c₁ _ c₂ _ η h1 h2 ↦ ?_⟩
    · obtain ⟨θ, g, rfl, hθκ, h0θ, hg⟩ := mem_candidatePool_iff.mp hc
      have hθΘ : θ ∈ Θ0 := ZFSet.mem_sep.mpr ⟨hθκ, h0θ⟩
      obtain ⟨e, hθe, heuniq⟩ := hEmapF.2 θ hθΘ
      obtain ⟨_, θ', e', hEq, F, hFspec, heInj⟩ := ZFSet.mem_sep.mp (hEmapR θ e hθe)
      obtain ⟨hθEq, heEq⟩ := ZFSet.pair_injective hEq
      have hgF : g ∈ F.1 := (hFspec ⟨g, (mem_funcSpaceIn_iff.mp hg).1⟩).mpr
        (hθEq ▸ (mem_funcSpaceIn_iff.mp hg).2)
      obtain ⟨ξ, hgξ, hξuniq⟩ := heInj.1.2 g hgF
      have hξκ := (ZFSet.pair_mem_prod.mp (heInj.1.1 hgξ)).2
      obtain ⟨η, hηπ, hηuniq⟩ := hπκ.1.2 (ZFSet.pair θ ξ) (ZFSet.pair_mem_prod.mpr ⟨hθκ, hξκ⟩)
      have hηκ := (ZFSet.pair_mem_prod.mp (hπκ.1.1 hηπ)).2
      refine ⟨η, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hc, hηκ⟩,
          ⟨θ, htr.mem_of_mem hκM hθκ⟩, ⟨g, (mem_funcSpaceIn_iff.mp hg).1⟩,
          ⟨e, pair_right_mem htr (htr.mem_of_mem hEmapM hθe)⟩,
          ⟨ξ, htr.mem_of_mem hκM hξκ⟩, ⟨η, htr.mem_of_mem hκM hηκ⟩,
          rfl, hθe, heEq ▸ hgξ, hηπ⟩, fun η' hη' ↦ ?_⟩
      obtain ⟨_, θ₂, g₂, e₂, ξ₂, η₂, hEq', hθ₂e₂, hg₂ξ₂, hπ'⟩ := ZFSet.mem_sep.mp hη'
      obtain ⟨hcEq, hηEq⟩ := ZFSet.pair_injective hEq'
      obtain ⟨hθ2, hg2⟩ := ZFSet.pair_injective hcEq
      have he2 : e₂.1 = e := heuniq e₂.1 (hθ2 ▸ hθ₂e₂)
      have hξ2 : ξ₂.1 = ξ := hξuniq ξ₂.1 (heEq.symm ▸ he2 ▸ hg2 ▸ hg₂ξ₂)
      exact hηEq ▸ hηuniq η₂.1 (hθ2 ▸ hξ2 ▸ hπ')
    · obtain ⟨_, θ₁, g₁, e₁, ξ₁, η₁, hEq1, hE1, he1, hπ1⟩ := ZFSet.mem_sep.mp h1
      obtain ⟨_, θ₂, g₂, e₂, ξ₂, η₂, hEq2, hE2, he2, hπ2⟩ := ZFSet.mem_sep.mp h2
      obtain ⟨hc1, hη1⟩ := ZFSet.pair_injective hEq1
      obtain ⟨hc2, hη2⟩ := ZFSet.pair_injective hEq2
      have hπEq := hπκ.2 _ (ZFSet.pair_mem_prod.mp (hπκ.1.1 hπ1)).1
        _ (ZFSet.pair_mem_prod.mp (hπκ.1.1 hπ2)).1 η (hη1 ▸ hπ1) (hη2 ▸ hπ2)
      obtain ⟨hθEq, hξEq⟩ := ZFSet.pair_injective hπEq
      have hθ1Θ := (ZFSet.pair_mem_prod.mp (hEmapF.1 hE1)).1
      have heEq : e₂.1 = e₁.1 := (hEmapF.2 θ₁.1 hθ1Θ).unique (hθEq ▸ hE2) hE1
      obtain ⟨_, _, e₁', hEqE, F, _, he1Inj⟩ := ZFSet.mem_sep.mp (hEmapR θ₁.1 e₁.1 hE1)
      have he1'Eq := (ZFSet.pair_injective hEqE).2
      have hgEq := he1Inj.2 g₁.1 (ZFSet.pair_mem_prod.mp (he1Inj.1.1 (he1'Eq ▸ he1))).1
        g₂.1 (ZFSet.pair_mem_prod.mp (he1Inj.1.1 (he1'Eq ▸ heEq ▸ he2))).1 ξ₁.1
        (he1'Eq ▸ he1) (he1'Eq ▸ heEq ▸ hξEq ▸ he2)
      rw [hc1, hc2, hθEq, hgEq]
  -- Construct default candidate `c0 ∈ C` and shift `ι⁻¹` to hit all `c ∈ C` at `γ ≠ ∅`.
  have h1κ : ({∅} : ZFSet.{u}) ∈ κ.toZFSet := by
    have h1eq : (1 : Ordinal.{u}).toZFSet = {∅} := by
      rw [show (1 : Ordinal.{u}) = 0 + 1 from (zero_add 1).symm, Ordinal.toZFSet_add_one,
        Ordinal.toZFSet_zero]
      ext z; simp
    rw [← h1eq]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
      ((show (1 : Ordinal.{u}) < Ordinal.omega0 by simp).trans hω)
  have h0CntU : (∅ : ZFSet.{u}) ∈ CntU := ZFSet.mem_sep.mpr
    ⟨mem_powersetIn_iff.mpr ⟨ZFSet.empty_subset _, h0M⟩, hZF.isModelFinite_isModelCountable
      hZF.isModelFinite_empty⟩
  let g0 : ZFSet.{u} := {ZFSet.pair (ZFSet.pair ∅ ∅) ∅}
  have hg0M : g0 ∈ M := hrud.singleton_mem (hrud.pair_mem (hrud.pair_mem h0M h0M) h0M)
  let c0 : ZFSet.{u} := ZFSet.pair {∅} g0
  have hc0C : c0 ∈ C := mem_candidatePool_iff.mpr ⟨{∅}, g0, rfl, h1κ, ZFSet.mem_singleton.mpr rfl,
    mem_funcSpaceIn_iff.mpr ⟨hg0M, ⟨fun z hz ↦ by
        rw [ZFSet.mem_singleton.mp hz]
        exact ZFSet.pair_mem_prod.mpr
          ⟨ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, ZFSet.mem_singleton.mpr rfl⟩,
            h0CntU⟩,
      fun x hx ↦ by
        obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hx
        rw [ZFSet.mem_singleton.mp ha, ZFSet.mem_singleton.mp hb]
        exact ⟨∅, ZFSet.mem_singleton.mpr rfl, fun y hy ↦
          (ZFSet.pair_injective (ZFSet.mem_singleton.mp hy)).2⟩⟩⟩⟩
  have hc0M : c0 ∈ M := htr.mem_of_mem hCM hc0C
  let Φ : ZFSet.{u} := (κ.toZFSet.prod C).sep fun z ↦
    ∃ γ c : M, z = ZFSet.pair γ.1 c.1 ∧
      ((γ.1 = ∅ ∧ c.1 = c0) ∨
       (γ.1 ∈ Ordinal.omega0.toZFSet ∧ γ.1 ≠ ∅ ∧
         ∃ n : M, γ.1 = insert n.1 n.1 ∧
           (ZFSet.pair c.1 n.1 ∈ ι ∨ ((¬ ∃ c' : M, ZFSet.pair c'.1 n.1 ∈ ι) ∧ c.1 = c0))) ∨
       (γ.1 ∉ Ordinal.omega0.toZFSet ∧
         (ZFSet.pair c.1 γ.1 ∈ ι ∨ ((¬ ∃ c' : M, ZFSet.pair c'.1 γ.1 ∈ ι) ∧ c.1 = c0))))
  have hΦM : Φ ∈ M := by
    -- Vars: 0:c, 1:γ, 2:z
    have hDef : M.StDef 1 (fun xs ↦ ∃ γ c : M, (xs 0).1 = ZFSet.pair γ.1 c.1 ∧
        ((γ.1 = ∅ ∧ c.1 = c0) ∨
         (γ.1 ∈ Ordinal.omega0.toZFSet ∧ γ.1 ≠ ∅ ∧
           ∃ n : M, γ.1 = insert n.1 n.1 ∧
             (ZFSet.pair c.1 n.1 ∈ ι ∨ ((¬ ∃ c' : M, ZFSet.pair c'.1 n.1 ∈ ι) ∧ c.1 = c0))) ∨
         (γ.1 ∉ Ordinal.omega0.toZFSet ∧
           (ZFSet.pair c.1 γ.1 ∈ ι ∨ ((¬ ∃ c' : M, ZFSet.pair c'.1 γ.1 ∈ ι) ∧ c.1 = c0))))) :=
      (StDef.ex <| StDef.ex <| ((isDef_isPair htr).relabel ![1, 0, 2]).and <|
        (((StDef.of_const_eq 1 ⟨∅, h0M⟩).and (StDef.of_const_eq 0 ⟨c0, hc0M⟩)).or <|
        (((StDef.of_mem_const 1 ⟨Ordinal.omega0.toZFSet, hωM⟩).and
          ((StDef.of_const_eq 1 ⟨∅, h0M⟩).not)).and <|
          StDef.ex <| ((isDef_isInsert htr).relabel ![0, 0, 2]).and <|
            ((stDef_pairMem_const htr ⟨ι, hιM⟩ 1 0).or <|
              ((StDef.ex (stDef_pairMem_const htr ⟨ι, hιM⟩ 0 1)).not).and
                (StDef.of_const_eq 1 ⟨c0, hc0M⟩))).or <|
        (((StDef.of_mem_const 1 ⟨Ordinal.omega0.toZFSet, hωM⟩).not).and <|
          ((stDef_pairMem_const htr ⟨ι, hιM⟩ 0 1).or <|
            ((StDef.ex (stDef_pairMem_const htr ⟨ι, hιM⟩ 0 2)).not).and
              (StDef.of_const_eq 0 ⟨c0, hc0M⟩))))).congr fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Subtype.ext_iff, ne_eq, and_assoc]
    exact hDef.sep_mem htr hcomp (hrud.prod_mem hκM hCM)
  have hpred_uniq : ∀ (ξ : ZFSet.{u}) (c₁ c₂ : M),
      (ZFSet.pair c₁.1 ξ ∈ ι ∨ ((¬ ∃ c' : M, ZFSet.pair c'.1 ξ ∈ ι) ∧ c₁.1 = c0)) →
      (ZFSet.pair c₂.1 ξ ∈ ι ∨ ((¬ ∃ c' : M, ZFSet.pair c'.1 ξ ∈ ι) ∧ c₂.1 = c0)) →
      c₁.1 = c₂.1 := fun ξ c₁ c₂ h1 h2 ↦ by
    rcases h1 with h1ι | ⟨hno1, h10⟩ <;> rcases h2 with h2ι | ⟨hno2, h20⟩
    · exact hιInj.2 c₁.1 (ZFSet.pair_mem_prod.mp (hιInj.1.1 h1ι)).1
        c₂.1 (ZFSet.pair_mem_prod.mp (hιInj.1.1 h2ι)).1 ξ h1ι h2ι
    · exact (hno2 ⟨c₁, h1ι⟩).elim
    · exact (hno1 ⟨c₂, h2ι⟩).elim
    · exact h10.trans h20.symm
  have hsucc_inj : ∀ n₁ n₂ : ZFSet.{u}, n₁.IsOrdinal → n₂.IsOrdinal →
      insert n₁ n₁ = insert n₂ n₂ → n₁ = n₂ := fun n₁ n₂ h1 h2 hEq ↦ by
    have h12 : n₁ ∈ insert n₂ n₂ := hEq ▸ ZFSet.mem_insert_iff.mpr (.inl rfl)
    have h21 : n₂ ∈ insert n₁ n₁ := hEq.symm ▸ ZFSet.mem_insert_iff.mpr (.inl rfl)
    rcases ZFSet.mem_insert_iff.mp h12 with rfl | hn12
    · rfl
    · rcases ZFSet.mem_insert_iff.mp h21 with rfl | hn21
      · rfl
      · exact (ZFSet.mem_irrefl n₁ (h1.isTransitive.mem_trans hn12 hn21)).elim
  have hΦF : ZFSet.IsFunc κ.toZFSet C Φ := ⟨ZFSet.sep_subset, fun γ hγ ↦ by
    by_cases hγ0 : γ = ∅
    · refine ⟨c0, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hγ, hc0C⟩,
        ⟨γ, htr.mem_of_mem hκM hγ⟩, ⟨c0, hc0M⟩, rfl, .inl ⟨hγ0, rfl⟩⟩, fun c hc ↦ ?_⟩
      obtain ⟨_, γ', c', hEq, hbr⟩ := ZFSet.mem_sep.mp hc
      obtain ⟨hγEq, hcEq⟩ := ZFSet.pair_injective hEq
      have hγ'0 : γ'.1 = ∅ := hγEq.symm.trans hγ0
      rcases hbr with ⟨_, hc0⟩ | ⟨_, hne, _⟩ | ⟨hnω, _⟩
      · exact hcEq.trans hc0
      · exact (hne hγ'0).elim
      · exact (hnω (hγ'0 ▸ by
          rw [← Ordinal.toZFSet_zero]
          exact Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos)).elim
    · by_cases hγω : γ ∈ Ordinal.omega0.toZFSet
      · obtain ⟨β, hβω, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hγω
        obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hβω
        cases k with
        | zero => exact (hγ0 (by rw [Nat.cast_zero, Ordinal.toZFSet_zero])).elim
        | succ m =>
          have hγEqS : ((m + 1 : ℕ) : Ordinal.{u}).toZFSet =
              insert (m : Ordinal.{u}).toZFSet (m : Ordinal.{u}).toZFSet := by
            rw [Nat.cast_succ, Ordinal.toZFSet_add_one]
          have hmM : (m : Ordinal.{u}).toZFSet ∈ M :=
            htr.mem_of_mem hωM (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 m))
          have hexC : ∃ c : M, c.1 ∈ C ∧ (ZFSet.pair c.1 (m : Ordinal.{u}).toZFSet ∈ ι ∨
              ((¬ ∃ c' : M, ZFSet.pair c'.1 (m : Ordinal.{u}).toZFSet ∈ ι) ∧ c.1 = c0)) := by
            by_cases hex : ∃ c' : M, ZFSet.pair c'.1 (m : Ordinal.{u}).toZFSet ∈ ι
            · obtain ⟨c', hc'⟩ := hex
              exact ⟨c', (ZFSet.pair_mem_prod.mp (hιInj.1.1 hc')).1, .inl hc'⟩
            · exact ⟨⟨c0, hc0M⟩, hc0C, .inr ⟨hex, rfl⟩⟩
          obtain ⟨c, hcC, hccond⟩ := hexC
          refine ⟨c.1, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hγ, hcC⟩,
              ⟨_, htr.mem_of_mem hκM hγ⟩, c, rfl, .inr (.inl ⟨hγω, hγ0, ⟨_, hmM⟩, hγEqS, hccond⟩)⟩,
            fun c' hc' ↦ ?_⟩
          obtain ⟨_, γ', c'', hEq, hbr⟩ := ZFSet.mem_sep.mp hc'
          obtain ⟨hγEq, hcEq⟩ := ZFSet.pair_injective hEq
          rcases hbr with ⟨h0', _⟩ | ⟨_, _, n, hnEq, hccond'⟩ | ⟨hnω, _⟩
          · exact (hγ0 (hγEq.trans h0')).elim
          · have hnOrd : n.1.IsOrdinal := by
              have hmem : n.1 ∈ γ'.1 := hnEq ▸ ZFSet.mem_insert_iff.mpr (.inl rfl)
              rw [← hγEq] at hmem
              obtain ⟨δ, _, hδ⟩ := Ordinal.mem_toZFSet_iff.mp hmem
              exact hδ ▸ ZFSet.isOrdinal_toZFSet δ
            have hnEqM : n.1 = (m : Ordinal.{u}).toZFSet :=
              hsucc_inj n.1 _ hnOrd (ZFSet.isOrdinal_toZFSet m)
                (hnEq.symm.trans (hγEq.symm.trans hγEqS))
            exact hcEq.trans (hpred_uniq _ c'' c (hnEqM ▸ hccond') hccond)
          · exact (hnω (hγEq ▸ hγω)).elim
      · have hexC : ∃ c : M, c.1 ∈ C ∧ (ZFSet.pair c.1 γ ∈ ι ∨
            ((¬ ∃ c' : M, ZFSet.pair c'.1 γ ∈ ι) ∧ c.1 = c0)) := by
          by_cases hex : ∃ c' : M, ZFSet.pair c'.1 γ ∈ ι
          · obtain ⟨c', hc'⟩ := hex
            exact ⟨c', (ZFSet.pair_mem_prod.mp (hιInj.1.1 hc')).1, .inl hc'⟩
          · exact ⟨⟨c0, hc0M⟩, hc0C, .inr ⟨hex, rfl⟩⟩
        obtain ⟨c, hcC, hccond⟩ := hexC
        refine ⟨c.1, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hγ, hcC⟩,
            ⟨γ, htr.mem_of_mem hκM hγ⟩, c, rfl, .inr (.inr ⟨hγω, hccond⟩)⟩, fun c' hc' ↦ ?_⟩
        obtain ⟨_, γ', c'', hEq, hbr⟩ := ZFSet.mem_sep.mp hc'
        obtain ⟨hγEq, hcEq⟩ := ZFSet.pair_injective hEq
        rcases hbr with ⟨h0', _⟩ | ⟨hω', _, _⟩ | ⟨_, hccond'⟩
        · exact (hγ0 (hγEq.trans h0')).elim
        · exact (hγω (hγEq.symm ▸ hω')).elim
        · exact hcEq.trans (hpred_uniq _ c'' c (hγEq ▸ hccond') hccond)⟩
  refine ⟨Φ, hΦM, hΦF, fun c hc ↦ ?_⟩
  obtain ⟨ξ, hcξ, _⟩ := hιInj.1.2 c hc
  have hξκ := (ZFSet.pair_mem_prod.mp (hιInj.1.1 hcξ)).2
  by_cases hξω : ξ ∈ Ordinal.omega0.toZFSet
  · obtain ⟨β, hβω, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hξω
    obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp hβω
    let γ : ZFSet.{u} := ((m + 1 : ℕ) : Ordinal.{u}).toZFSet
    have hγω : γ ∈ Ordinal.omega0.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 (m + 1))
    have hγκ : γ ∈ κ.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr ((Ordinal.natCast_lt_omega0 (m + 1)).trans hω)
    have hγne : γ ≠ ∅ := fun h ↦ by
      have hm : (m : Ordinal.{u}).toZFSet ∈ γ :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (by exact_mod_cast Nat.lt_succ_self m)
      rw [h] at hm; exact ZFSet.notMem_empty _ hm
    have hγEq : γ = insert (m : Ordinal.{u}).toZFSet (m : Ordinal.{u}).toZFSet := by
      dsimp only [γ]; rw [Nat.cast_succ, Ordinal.toZFSet_add_one]
    exact ⟨γ, hγκ, hγne, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hγκ, hc⟩,
      ⟨γ, htr.mem_of_mem hκM hγκ⟩, ⟨c, htr.mem_of_mem hCM hc⟩, rfl,
      .inr (.inl ⟨hγω, hγne, ⟨_, htr.mem_of_mem hωM hξω⟩, hγEq, .inl hcξ⟩)⟩⟩
  · have hξne : ξ ≠ ∅ := fun h ↦ hξω (h ▸ by
      rw [← Ordinal.toZFSet_zero]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos)
    exact ⟨ξ, hξκ, hξne, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hξκ, hc⟩,
      ⟨ξ, htr.mem_of_mem hκM hξκ⟩, ⟨c, htr.mem_of_mem hCM hc⟩, rfl,
      .inr (.inr ⟨hξω, .inl hcξ⟩)⟩⟩

end ZFClass
