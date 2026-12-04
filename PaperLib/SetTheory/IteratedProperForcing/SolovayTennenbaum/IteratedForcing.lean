module

public import PaperLib.SetTheory.IteratedProperForcing.SolovayTennenbaum.IteratedPoset

/-!
# Length-`κ` Finite-Support CCC Bookkeeping Forcing Iteration

Constructs inside any transitive $\mathrm{ZFC}$-model class `M` (with regular cardinal
$\kappa > (\omega_1)^M$ satisfying $(2^{<\kappa})^M = \kappa$) a length-$\kappa$
finite-support forcing iteration `(P_α, leP_α, ∅)_{α ≤ κ}` in `M` via internal transfinite
recursion (`ZFClass.IsZFModel.transfiniteRecursion`), interspersing ground Cohen forcing with
all trimmed candidate ccc names from `M.candidatePool κ`.

Using a pointwise forcing order on conditions with finite domain and nonzero values, each
successor stage `P_{α+1}` is literally order-isomorphic in `M` to the two-step iteration
`P_α * Q̇_α` (`ZFClass.hasModelCCC_twoStep`), while each limit stage `P_δ` preserves
`M.HasModelCCC` via the internal $\Delta$-system lemma on $(\omega_1)^M$
(`ZFClass.IsZFCModel.deltaSystem_modelOmegaOne`).

## Main declarations

- `ZFClass.IsZFCModel.exists_solovayTennenbaum_iteration`: constructs the complete length-`κ`
  ccc bookkeeping iteration in `M` with subposet, projection, amalgamation, and successor
  characterization lemmas.
-/

@[expose] public section

universe u

open Cardinal FirstOrder FirstOrder.Language Order Ordinal

namespace ZFClass

section IteratedForcing

variable {M : ZFClass.{u}}

/-! ### Main Construction of the Solovay–Tennenbaum CCC Iteration -/

/-- **Solovay–Tennenbaum Length-`κ` Finite-Support CCC Bookkeeping Iteration**:
over any transitive `ZFC`-model `M` and `M`-regular cardinal `κ > (ω₁)^M` with `(2^{<κ})^M = κ`,
there exist a Gödel pairing `e`, a ground Cohen poset `(ω, leCohen, ∅)` coded by `eC`, a
bookkeeping function `Φ : κ → M.candidatePool κ`, and an `M`-definable recursion sequence `F`
defining a length-`κ` finite-support iteration `(P_α, leP_α, ∅)_{α ≤ κ}` such that every stage
`(P_α, leP_α, ∅)` satisfies `M.HasModelCCC` and enjoys full subposet, projection, amalgamation,
and successor two-step structure. -/
theorem IsZFCModel.exists_solovayTennenbaum_iteration (hM : M.IsZFCModel)
    {κ : Ordinal.{u}} (hω1 : M.modelOmegaOne < κ) (hreg : M.IsInnerModelRegularCardinal κ)
    (hwp : M.HasModelWeakPowerEq κ) :
    ∃ (F e leCohen eC Φ : ZFSet.{u}) (P leP θ leName : Ordinal.{u} → ZFSet.{u}),
      F ∈ M ∧ e ∈ M ∧ leCohen ∈ M ∧ eC ∈ M ∧ Φ ∈ M ∧
      -- (1) Gödel pairing specification
      ZFSet.IsZFBijection κ.toZFSet (κ.toZFSet.prod κ.toZFSet) e ∧
      (∀ α β γ : Ordinal.{u}, α < κ →
        ZFSet.pair α.toZFSet (ZFSet.pair β.toZFSet γ.toZFSet) ∈ e → β ≤ α ∧ γ ≤ α) ∧
      -- (2) Ground Cohen poset specification
      ZFSet.IsZFForcingPoset Ordinal.omega0.toZFSet leCohen ∅ ∧
      ZFSet.IsZFBijection
        (M.finPartialFuncsIn Ordinal.omega0.toZFSet
          (insert (∅ : ZFSet.{u}) ({({∅} : ZFSet.{u})} : ZFSet.{u})))
        Ordinal.omega0.toZFSet eC ∧
      ZFSet.pair ∅ ∅ ∈ eC ∧
      (∀ p q f g, ZFSet.pair f p ∈ eC → ZFSet.pair g q ∈ eC →
        (ZFSet.pair p q ∈ leCohen ↔ g ⊆ f)) ∧
      -- (3) Bookkeeping specification
      M.candidatePool κ ∈ M ∧
      ZFSet.IsFunc κ.toZFSet (M.candidatePool κ) Φ ∧
      (∀ c ∈ M.candidatePool κ, ∃ γ ∈ κ.toZFSet, γ ≠ ∅ ∧ ZFSet.pair γ c ∈ Φ) ∧
      -- (4) Stage table in `M` and per-stage invariants
      (∀ α ≤ κ,
        ZFSet.pair α.toZFSet
          (ZFSet.pair (ZFSet.pair (P α) (leP α)) (ZFSet.pair (θ α) (leName α))) ∈ F ∧
        P α ⊆ M.finPartialFuncsIn κ.toZFSet κ.toZFSet ∧
        (∅ : ZFSet.{u}) ∈ θ α ∧ θ α ⊆ κ.toZFSet ∧
        M.HasModelCCC (P α) (leP α) ∅ ∧
        M.ForcesCCCOn (P α) (leP α) ∅ ∅ (θ α) (leName α) ∧
        (∀ p ∈ P α, p.dom ⊆ α.toZFSet)) ∧
      -- (5) Subposet, domain recognition, projection, and amalgamation
      (∀ α β, α ≤ β → β ≤ κ → P α ⊆ P β) ∧
      (∀ α β, α ≤ β → β ≤ κ → ∀ p ∈ P β, p.dom ⊆ α.toZFSet → p ∈ P α) ∧
      (∀ α β, α ≤ β → β ≤ κ → ∀ p' ∈ P α, ∀ p ∈ P α,
        ZFSet.pair p' p ∈ leP α ↔ ZFSet.pair p' p ∈ leP β) ∧
      (∀ α β, α ≤ β → β ≤ κ → ∀ r ∈ P β,
        ZFSet.funcRestrict r α.toZFSet ∈ P α ∧
        ZFSet.pair r (ZFSet.funcRestrict r α.toZFSet) ∈ leP β) ∧
      (∀ α β, α ≤ β → β ≤ κ → ∀ p' p, ZFSet.pair p' p ∈ leP β →
        ZFSet.pair (ZFSet.funcRestrict p' α.toZFSet) (ZFSet.funcRestrict p α.toZFSet) ∈ leP α) ∧
      (∀ α β, α ≤ β → β ≤ κ → ∀ r ∈ P β, ∀ q ∈ P α,
        ZFSet.pair q (ZFSet.funcRestrict r α.toZFSet) ∈ leP α →
        ∃ r' ∈ P β, ZFSet.pair r' r ∈ leP β ∧ ZFSet.pair r' q ∈ leP β ∧
          ZFSet.funcRestrict r' α.toZFSet = q) ∧
      -- (6) Successor two-step characterization
      (∀ α < κ,
        (∀ p ∈ P (α + 1), p.coordVal α.toZFSet ∈ θ α) ∧
        (∀ p' ∈ P (α + 1), ∀ p ∈ P (α + 1),
          ZFSet.pair p' p ∈ leP (α + 1) ↔
            ZFSet.pair (ZFSet.funcRestrict p' α.toZFSet) (ZFSet.funcRestrict p α.toZFSet) ∈ leP α ∧
            ZFSet.StFrcsMem (P α) (leP α) (ZFSet.funcRestrict p' α.toZFSet)
              (ZFSet.checkName ∅ (ZFSet.pair (p'.coordVal α.toZFSet) (p.coordVal α.toZFSet)))
              (leName α)) ∧
        (∀ p₀ ∈ P α, ∀ q ∈ θ α, ∃ p ∈ P (α + 1),
          ZFSet.funcRestrict p α.toZFSet = p₀ ∧ p.coordVal α.toZFSet = q)) ∧
      -- (7) Stage-`α` iterand specification (Cohen vs. trimmed bookkeeping candidate)
      (∀ α < κ, ∀ β : Ordinal.{u},
        ZFSet.pair α.toZFSet (ZFSet.pair β.toZFSet ∅) ∈ e →
        θ α = Ordinal.omega0.toZFSet ∧ leName α = ZFSet.checkName ∅ leCohen) ∧
      (∀ α < κ, ∀ β γ θ₀ g₀ : ZFSet.{u}, γ ≠ ∅ →
        ZFSet.pair α.toZFSet (ZFSet.pair β γ) ∈ e →
        ZFSet.pair γ (ZFSet.pair θ₀ g₀) ∈ Φ →
        θ α = θ₀ ∧
        leName α = M.trimLeName (P α) (leP α) ∅ θ₀
          (decodeRelName (M.finPartialFuncsIn κ.toZFSet κ.toZFSet) ∅ θ₀ g₀)) := by
  have hZF := hM.isZFModel
  have htr := hZF.isTransitiveClass
  have hrud := hZF.isRudimentaryClosed
  have hcomp := hZF.satisfiesComprehension
  have hκC := hreg.2.1
  have hκM := hκC.1
  have hωM := hZF.stOmg0_toZFSet_mem
  have hω01 := hZF.modelOmegaOne_spec.1
  have hωκ : Ordinal.omega0 < κ := hω01.trans hω1
  have h0M : (∅ : ZFSet.{u}) ∈ M := hrud.empty_mem
  have h1M : ({∅} : ZFSet.{u}) ∈ M := hrud.singleton_mem h0M
  have h0ω : (∅ : ZFSet.{u}) ∈ Ordinal.omega0.toZFSet := by
    rw [← Ordinal.toZFSet_zero]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos
  have hωsubκ : Ordinal.omega0.toZFSet ⊆ κ.toZFSet := fun z hz ↦ by
    obtain ⟨β, hβω, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hβω.trans hωκ)
  have h1subκ : ({∅} : ZFSet.{u}) ⊆ κ.toZFSet := fun z hz ↦ by
    rw [ZFSet.mem_singleton.mp hz]
    exact hωsubκ h0ω
  have hκ1M : (κ + 1).toZFSet ∈ M := by
    rw [Ordinal.toZFSet_add_one]; exact hrud.insert_mem hκM hκM
  -- Step 1: Acquire ground data (Gödel pairing, Cohen poset, bookkeeping).
  obtain ⟨e, heM, heBij, heGodel⟩ := hZF.exists_godelPairing hωκ.le hκC
  obtain ⟨leCohen, eC, hleCM, heCM, hCohenP, heCBij, h00eC, hleCSpec⟩ := hM.exists_cohenPoset
  obtain ⟨hPoolM, Φ, hΦM, hΦFunc, hΦSurj⟩ := hM.exists_bookkeeping hωκ hreg hwp
  let U := M.finPartialFuncsIn κ.toZFSet κ.toZFSet
  have hUM : U ∈ M := hZF.finPartialFuncsIn_mem hκM hκM
  have h0U : (∅ : ZFSet.{u}) ∈ U := empty_mem_finPartialFuncsIn hZF κ.toZFSet κ.toZFSet
  let cCohen := ZFSet.checkName ∅ leCohen
  have hcCohenM : cCohen ∈ M := hZF.stChckNam_mem h0M hleCM
  let cTriv := ZFSet.checkName ∅ (({∅} : ZFSet.{u}).prod {∅})
  have hcTrivM : cTriv ∈ M := hZF.stChckNam_mem h0M (hrud.prod_mem h1M h1M)
  -- Step 2: Define the first-order recursion step `Step α g y` on `κ + 1`.
  let NextIter : M → M → M → M → M → Prop := fun α P leP θ leN ↦
    (α.1 = κ.toZFSet ∧ θ.1 = {∅} ∧ leN.1 = cTriv) ∨
    (α.1 ∈ κ.toZFSet ∧ (∃ β : M, ZFSet.pair α.1 (ZFSet.pair β.1 ∅) ∈ e) ∧
      θ.1 = Ordinal.omega0.toZFSet ∧ leN.1 = cCohen) ∨
    (α.1 ∈ κ.toZFSet ∧ ∃ β γ gname R : M, γ.1 ≠ ∅ ∧
      ZFSet.pair α.1 (ZFSet.pair β.1 γ.1) ∈ e ∧
      ZFSet.pair γ.1 (ZFSet.pair θ.1 gname.1) ∈ Φ ∧
      R.1 = decodeRelName U ∅ θ.1 gname.1 ∧
      leN.1 = M.trimLeName P.1 leP.1 ∅ θ.1 R.1)
  let Step : M → M → M → Prop := fun α g y ↦
    ∃ P leP θ leN : M,
      y.1 = ZFSet.pair (ZFSet.pair P.1 leP.1) (ZFSet.pair θ.1 leN.1) ∧
      P.1 = iterPoset U α.1 g.1 ∧
      leP.1 = iterLe P.1 α.1 g.1 ∧
      NextIter α P leP θ leN
  have hNextDef : M.StDef 5 (fun xs ↦ NextIter (xs 0) (xs 1) (xs 2) (xs 3) (xs 4)) := by
    -- Branch 1: 0:α, 1:P, 2:leP, 3:θ, 4:leN
    have hB1 : M.StDef 5 (fun xs ↦ (xs 0).1 = κ.toZFSet ∧ (xs 3).1 = {∅} ∧ (xs 4).1 = cTriv) :=
      ((StDef.of_const_eq 0 ⟨κ.toZFSet, hκM⟩).and <|
        (StDef.of_const_eq 3 ⟨{∅}, h1M⟩).and
        (StDef.of_const_eq 4 ⟨cTriv, hcTrivM⟩)).congr fun xs ↦ by
          simp only [Subtype.ext_iff]
    -- Branch 2: under ∃ β p0 e0: 0:e0, 1:p0, 2:β, 3:α, 4:P, 5:leP, 6:θ, 7:leN
    have hB2 : M.StDef 5 (fun xs ↦ (xs 0).1 ∈ κ.toZFSet ∧
        (∃ β : M, ZFSet.pair (xs 0).1 (ZFSet.pair β.1 ∅) ∈ e) ∧
        (xs 3).1 = Ordinal.omega0.toZFSet ∧ (xs 4).1 = cCohen) :=
      ((StDef.of_mem_const 0 ⟨κ.toZFSet, hκM⟩).and <|
        (StDef.ex <| StDef.ex <| StDef.ex <|
          (StDef.of_const_eq 0 ⟨∅, h0M⟩).and <|
          ((isDef_isPair htr).relabel ![2, 0, 1]).and <|
          (stDef_pairMem_const htr ⟨e, heM⟩ 3 1)).and <|
        (StDef.of_const_eq 3 ⟨Ordinal.omega0.toZFSet, hωM⟩).and
        (StDef.of_const_eq 4 ⟨cCohen, hcCohenM⟩)).congr fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Subtype.ext_iff]
          refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨fun ⟨β, hβ⟩ ↦
            ⟨β, ⟨_, hrud.pair_mem β.2 h0M⟩, ⟨∅, h0M⟩, rfl, rfl, hβ⟩,
            fun ⟨β, p0, e0, he0, hp0, hmem⟩ ↦ ⟨β, by rwa [hp0, he0] at hmem⟩⟩
    -- Branch 3: under ∃ β γ gname R pβγ pθg u0 e0:
    -- 0:e0, 1:u0, 2:pθg, 3:pβγ, 4:R, 5:gname, 6:γ, 7:β, 8:α, 9:P, 10:leP, 11:θ, 12:leN
    have hB3 : M.StDef 5 (fun xs ↦ (xs 0).1 ∈ κ.toZFSet ∧
        ∃ β γ gname R : M, γ.1 ≠ ∅ ∧
          ZFSet.pair (xs 0).1 (ZFSet.pair β.1 γ.1) ∈ e ∧
          ZFSet.pair γ.1 (ZFSet.pair (xs 3).1 gname.1) ∈ Φ ∧
          R.1 = decodeRelName U ∅ (xs 3).1 gname.1 ∧
          (xs 4).1 = M.trimLeName (xs 1).1 (xs 2).1 ∅ (xs 3).1 R.1) :=
      ((StDef.of_mem_const 0 ⟨κ.toZFSet, hκM⟩).and <|
        StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
        StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
          ((StDef.of_const_eq 6 ⟨∅, h0M⟩).not).and <|
          (StDef.of_const_eq 0 ⟨∅, h0M⟩).and <|
          (StDef.of_const_eq 1 ⟨U, hUM⟩).and <|
          ((isDef_isPair htr).relabel ![7, 6, 3]).and <|
          (stDef_pairMem_const htr ⟨e, heM⟩ 8 3).and <|
          ((isDef_isPair htr).relabel ![11, 5, 2]).and <|
          (stDef_pairMem_const htr ⟨Φ, hΦM⟩ 6 2).and <|
          ((isDef_isDecodeRelName hZF).relabel ![1, 0, 11, 5, 4]).and <|
          ((isDef_isTrimLeName hZF).relabel ![9, 10, 0, 11, 4, 12])).congr fun xs ↦ by
            simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val, Subtype.ext_iff]
            refine and_congr_right fun _ ↦ ⟨fun ⟨β, γ, gname, R, hne, h1, h2, h3, h4⟩ ↦
              ⟨β, γ, gname, R, ⟨_, hrud.pair_mem β.2 γ.2⟩, ⟨_, hrud.pair_mem (xs 3).2 gname.2⟩,
                ⟨U, hUM⟩, ⟨∅, h0M⟩, hne, rfl, rfl, rfl, h1, rfl, h2, h3, h4⟩,
              fun ⟨β, γ, gname, R, p1, p2, u0, e0, hne, he0, hu0, hp1, h1, hp2, h2, h3, h4⟩ ↦
                ⟨β, γ, gname, R, hne, by rwa [hp1] at h1, by rwa [hp2] at h2,
                  by rwa [hu0, he0] at h3, by rwa [he0] at h4⟩⟩
    exact (hB1.or (hB2.or hB3)).congr fun xs ↦ Iff.rfl
  have hStepDef : M.StDef 3 (fun xs ↦ Step (xs 0) (xs 1) (xs 2)) := by
    -- Under ∃ P leP θ leN s1 s2 u0:
    -- 0:u0, 1:s2, 2:s1, 3:leN, 4:θ, 5:leP, 6:P, 7:α, 8:g, 9:y
    refine (StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
      StDef.ex <| StDef.ex <| StDef.ex <|
        (StDef.of_const_eq 0 ⟨U, hUM⟩).and <|
        ((isDef_isPair htr).relabel ![6, 5, 2]).and <|
        ((isDef_isPair htr).relabel ![4, 3, 1]).and <|
        ((isDef_isPair htr).relabel ![2, 1, 9]).and <|
        ((isDef_isIterPoset hZF).relabel ![0, 7, 8, 6]).and <|
        ((isDef_isIterLe hZF).relabel ![6, 7, 8, 5]).and <|
        (hNextDef.relabel ![7, 6, 5, 4, 3])).congr fun xs ↦ ?_
    simp only [Step, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Subtype.ext_iff]
    exact ⟨fun ⟨P, leP, θ, leN, hy, hP, hleP, hN⟩ ↦
        ⟨P, leP, θ, leN, ⟨_, hrud.pair_mem P.2 leP.2⟩, ⟨_, hrud.pair_mem θ.2 leN.2⟩,
          ⟨U, hUM⟩, rfl, rfl, rfl, hy, hP, hleP, hN⟩,
      fun ⟨P, leP, θ, leN, s1, s2, u0, hu0, hs1, hs2, hy, hP, hleP, hN⟩ ↦
        ⟨P, leP, θ, leN, by rw [hy, hs1, hs2], by rwa [hu0] at hP, hleP, hN⟩⟩
  have hStepExUniq : ∀ (α : Ordinal.{u}) (hα : α < κ + 1) (g : M),
      M.IsRecSeq Step ⟨α.toZFSet, hZF.stToZFSet_mm_ofle hα.le hκ1M⟩ g →
      ∃! y : M, Step ⟨α.toZFSet, hZF.stToZFSet_mm_ofle hα.le hκ1M⟩ g y := by
    intro α hα g _
    have hαM : α.toZFSet ∈ M := hZF.stToZFSet_mm_ofle hα.le hκ1M
    let Pα : M := ⟨iterPoset U α.toZFSet g.1, hZF.iterPoset_mem hUM hαM g.2⟩
    let lePα : M := ⟨iterLe Pα.1 α.toZFSet g.1, hZF.iterLe_mem Pα.2 hαM g.2⟩
    have hαle : α ≤ κ := Order.le_of_lt_succ hα
    have hexNext : ∃! p : M × M, NextIter ⟨α.toZFSet, hαM⟩ Pα lePα p.1 p.2 := by
      rcases eq_or_lt_of_le hαle with hακEq | hαlt
      · refine ⟨(⟨{∅}, h1M⟩, ⟨cTriv, hcTrivM⟩), .inl ⟨congrArg Ordinal.toZFSet hακEq, rfl, rfl⟩,
          fun ⟨θ, leN⟩ hN ↦ ?_⟩
        rcases hN with ⟨_, hθ, hle⟩ | ⟨hmem, _⟩ | ⟨hmem, _⟩
        · exact Prod.ext (Subtype.ext hθ) (Subtype.ext hle)
        · exact (ZFSet.mem_irrefl κ.toZFSet (hακEq ▸ hmem)).elim
        · exact (ZFSet.mem_irrefl κ.toZFSet (hακEq ▸ hmem)).elim
      · have hακ : α.toZFSet ∈ κ.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hαlt
        have hαne : α.toZFSet ≠ κ.toZFSet := fun h ↦ ZFSet.mem_irrefl _ (h ▸ hακ)
        obtain ⟨pr, hαpr, hprUniq⟩ := heBij.1.2 α.toZFSet hακ
        obtain ⟨β, hβκ, γ, hγκ, rfl⟩ :=
          ZFSet.mem_prod.mp (ZFSet.pair_mem_prod.mp (heBij.1.1 hαpr)).2
        have hβM := htr.mem_of_mem hκM hβκ
        have hγM := htr.mem_of_mem hκM hγκ
        by_cases hγ0 : γ = ∅
        · subst hγ0
          refine ⟨(⟨Ordinal.omega0.toZFSet, hωM⟩, ⟨cCohen, hcCohenM⟩),
            .inr (.inl ⟨hακ, ⟨⟨β, hβM⟩, hαpr⟩, rfl, rfl⟩), fun ⟨θ, leN⟩ hN ↦ ?_⟩
          rcases hN with ⟨hEq, _⟩ | ⟨_, _, hθ, hle⟩ | ⟨_, β', γ', _, _, hne, hα', _⟩
          · exact (hαne hEq).elim
          · exact Prod.ext (Subtype.ext hθ) (Subtype.ext hle)
          · exact (hne (ZFSet.pair_injective (hprUniq _ hα')).2).elim
        · obtain ⟨c, hγc, hcUniq⟩ := hΦFunc.2 γ hγκ
          obtain ⟨θ₀, g₀, rfl, hθ₀κ, _, hg₀⟩ :=
            mem_candidatePool_iff.mp (ZFSet.pair_mem_prod.mp (hΦFunc.1 hγc)).2
          have hθ₀M := htr.mem_of_mem hκM hθ₀κ
          have hg₀M := (mem_funcSpaceIn_iff.mp hg₀).1
          let R : M := ⟨decodeRelName U ∅ θ₀ g₀, hZF.decodeRelName_mem hUM h0M hθ₀M hg₀M⟩
          let T : M := ⟨M.trimLeName Pα.1 lePα.1 ∅ θ₀ R.1,
            hZF.trimLeName_mem Pα.2 lePα.2 h0M hθ₀M R.2⟩
          refine ⟨(⟨θ₀, hθ₀M⟩, T), .inr (.inr ⟨hακ, ⟨β, hβM⟩, ⟨γ, hγM⟩, ⟨g₀, hg₀M⟩, R,
            hγ0, hαpr, hγc, rfl, rfl⟩), fun ⟨θ, leN⟩ hN ↦ ?_⟩
          rcases hN with ⟨hEq, _⟩ | ⟨_, ⟨β', hα'⟩, _⟩ |
            ⟨_, β', γ', g', R', _, hα', hγ', hR', hT'⟩
          · exact (hαne hEq).elim
          · exact (hγ0 (ZFSet.pair_injective (hprUniq _ hα')).2.symm).elim
          · have hγEq : γ'.1 = γ := (ZFSet.pair_injective (hprUniq _ hα')).2
            obtain ⟨hθEq, hgEq⟩ := ZFSet.pair_injective (hcUniq _ (hγEq ▸ hγ'))
            have hREq : R'.1 = R.1 := by rw [hR', hθEq, hgEq]
            exact Prod.ext (Subtype.ext hθEq) (Subtype.ext (by rw [hT', hθEq, hREq]))
    obtain ⟨⟨θ, leN⟩, hN, hNuniq⟩ := hexNext
    refine ⟨⟨ZFSet.pair (ZFSet.pair Pα.1 lePα.1) (ZFSet.pair θ.1 leN.1),
        hrud.pair_mem (hrud.pair_mem Pα.2 lePα.2) (hrud.pair_mem θ.2 leN.2)⟩,
      ⟨Pα, lePα, θ, leN, rfl, rfl, rfl, hN⟩, fun y hy ↦ ?_⟩
    obtain ⟨P', leP', θ', leN', hyEq, hP', hleP', hN'⟩ := hy
    have hPEq : P' = Pα := Subtype.ext hP'
    have hleEq : leP' = lePα := Subtype.ext (by rw [hleP', hP'])
    subst hPEq; subst hleEq
    have hprod := hNuniq (θ', leN') hN'
    exact Subtype.ext (by
      rw [hyEq, congrArg (fun p : M × M ↦ p.1.1) hprod, congrArg (fun p : M × M ↦ p.2.1) hprod])
  -- Step 3: Run internal transfinite recursion on `κ + 1`.
  obtain ⟨⟨F, hFM⟩, hFrec, _⟩ := hZF.transfiniteRecursion hκ1M hStepDef hStepExUniq
  have hFPF : F.IsPartialFunc := hFrec.2.1
  have hFdom : F.dom = (κ + 1).toZFSet := hFrec.2.2.1
  -- Extract per-stage objects `(P α, leP α, θ α, leName α)` for `α ≤ κ`.
  have hstageEx : ∀ (α : Ordinal.{u}) (hακ : α ≤ κ), ∃ Pα lePα θα leNα : M,
      ZFSet.pair α.toZFSet (ZFSet.pair (ZFSet.pair Pα.1 lePα.1) (ZFSet.pair θα.1 leNα.1)) ∈ F ∧
      Pα.1 = iterPoset U α.toZFSet (ZFSet.funcRestrict F α.toZFSet) ∧
      lePα.1 = iterLe Pα.1 α.toZFSet (ZFSet.funcRestrict F α.toZFSet) ∧
      NextIter ⟨α.toZFSet, hZF.stToZFSet_mm_ofle (Order.lt_succ_of_le hακ).le hκ1M⟩
        Pα lePα θα leNα := fun α hακ ↦ by
    have hαmem : α.toZFSet ∈ (κ + 1).toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ_of_le hακ)
    have hαM : α.toZFSet ∈ M := htr.mem_of_mem hκ1M hαmem
    obtain ⟨y, hyF⟩ := ZFSet.mem_dom_iff.mp (hFdom.symm ▸ hαmem)
    have hyM : y ∈ M := pair_right_mem htr (htr.mem_of_mem hFM hyF)
    obtain ⟨Pα, lePα, θα, leNα, hyEq, hPα, hlePα, hNα⟩ :=
      hFrec.2.2.2 ⟨α.toZFSet, hαM⟩ hαmem
        ⟨ZFSet.funcRestrict F α.toZFSet, hZF.funcRestrict_mem hFM hαM⟩ ⟨y, hyM⟩ rfl hyF
    exact ⟨Pα, lePα, θα, leNα, hyEq ▸ hyF, hPα, hlePα, hNα⟩
  classical
  let stage4 : Ordinal.{u} → M × M × M × M := fun α ↦
    if h : α ≤ κ then
      let h1 := hstageEx α h
      let Pα := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let lePα := Classical.choose h2
      let h3 := Classical.choose_spec h2
      let θα := Classical.choose h3
      let h4 := Classical.choose_spec h3
      let leNα := Classical.choose h4
      (Pα, lePα, θα, leNα)
    else (⟨∅, h0M⟩, ⟨∅, h0M⟩, ⟨∅, h0M⟩, ⟨∅, h0M⟩)
  let P : Ordinal.{u} → ZFSet.{u} := fun α ↦ (stage4 α).1.1
  let leP : Ordinal.{u} → ZFSet.{u} := fun α ↦ (stage4 α).2.1.1
  let θ : Ordinal.{u} → ZFSet.{u} := fun α ↦ (stage4 α).2.2.1.1
  let leName : Ordinal.{u} → ZFSet.{u} := fun α ↦ (stage4 α).2.2.2.1
  have hStage : ∀ (α : Ordinal.{u}) (hακ : α ≤ κ),
      P α ∈ M ∧ leP α ∈ M ∧ θ α ∈ M ∧ leName α ∈ M ∧
      ZFSet.pair α.toZFSet
        (ZFSet.pair (ZFSet.pair (P α) (leP α)) (ZFSet.pair (θ α) (leName α))) ∈ F ∧
      P α = iterPoset U α.toZFSet (ZFSet.funcRestrict F α.toZFSet) ∧
      leP α = iterLe (P α) α.toZFSet (ZFSet.funcRestrict F α.toZFSet) ∧
      NextIter ⟨α.toZFSet, hZF.stToZFSet_mm_ofle (Order.lt_succ_of_le hακ).le hκ1M⟩
        (stage4 α).1 (stage4 α).2.1 (stage4 α).2.2.1 (stage4 α).2.2.2 := fun α hακ ↦ by
    simp only [P, leP, θ, leName, stage4, hακ, ↓reduceDIte]
    set h1 := hstageEx α hακ
    set h2 := Classical.choose_spec h1
    set h3 := Classical.choose_spec h2
    set h4 := Classical.choose_spec h3
    obtain ⟨hmem, hPeq, hleEq, hN⟩ := Classical.choose_spec h4
    exact ⟨(Classical.choose h1).2, (Classical.choose h2).2,
      (Classical.choose h3).2, (Classical.choose h4).2, hmem, hPeq, hleEq, hN⟩
  have hFuniq : ∀ {α : Ordinal.{u}}, α ≤ κ → ∀ {P' leP' θ' leN' : ZFSet.{u}},
      ZFSet.pair α.toZFSet (ZFSet.pair (ZFSet.pair P' leP') (ZFSet.pair θ' leN')) ∈ F →
      P' = P α ∧ leP' = leP α ∧ θ' = θ α ∧ leN' = leName α := by
    intro α hακ P' leP' θ' leN' hmem
    have hEq := hFPF.2 α.toZFSet _ _ hmem (hStage α hακ).2.2.2.2.1
    obtain ⟨h1, h2⟩ := ZFSet.pair_injective hEq
    exact ⟨(ZFSet.pair_injective h1).1, (ZFSet.pair_injective h1).2,
      (ZFSet.pair_injective h2).1, (ZFSet.pair_injective h2).2⟩
  -- Basic facts about `P α`, `θ α`, `leP α` for `α ≤ κ`.
  have hθBasic : ∀ α ≤ κ, (∅ : ZFSet.{u}) ∈ θ α ∧ θ α ⊆ κ.toZFSet := fun α hακ ↦ by
    have hN := (hStage α hακ).2.2.2.2.2.2.2
    rcases hN with ⟨_, hθEq, _⟩ | ⟨_, _, hθEq, _⟩ | ⟨_, _, γ, gname, _, _, _, hγ, _, _⟩
    · dsimp only [θ]; rw [hθEq]; exact ⟨ZFSet.mem_singleton.mpr rfl, h1subκ⟩
    · dsimp only [θ]; rw [hθEq]; exact ⟨h0ω, hωsubκ⟩
    · have hc := (ZFSet.pair_mem_prod.mp (hΦFunc.1 hγ)).2
      obtain ⟨θ', g', hEq, hθ'κ, h0θ', _⟩ := mem_candidatePool_iff.mp hc
      have hθEq : θ α = θ' := (ZFSet.pair_injective hEq).1
      exact ⟨hθEq.symm ▸ h0θ', hθEq.symm ▸ fun x hx ↦
        (ZFSet.isOrdinal_toZFSet κ).isTransitive.mem_trans hx hθ'κ⟩
  have hPmemIff : ∀ {α : Ordinal.{u}}, α ≤ κ → ∀ {p : ZFSet.{u}},
      p ∈ P α ↔ p ∈ U ∧ ∀ β q, ZFSet.pair β q ∈ p →
        ∃ βo < α, β = βo.toZFSet ∧ q ≠ ∅ ∧ q ∈ θ βo := by
    intro α hακ p
    rw [(hStage α hακ).2.2.2.2.2.1, mem_iterPoset_iff]
    refine and_congr_right fun _ ↦ ⟨fun h β q hβq ↦ ?_, fun h β q hβq ↦ ?_⟩
    · obtain ⟨hβα, hq0, Pβ, lePβ, θβ, leNβ, hg, hqθ⟩ := h β q hβq
      obtain ⟨βo, hβoα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβα
      have hβκ : βo ≤ κ := hβoα.le.trans hακ
      have ⟨_, _, hθEq, _⟩ := hFuniq hβκ (ZFSet.pair_mem_funcRestrict_iff.mp hg).1
      exact ⟨βo, hβoα, rfl, hq0, hθEq ▸ hqθ⟩
    · obtain ⟨βo, hβoα, rfl, hq0, hqθ⟩ := h β q hβq
      have hβα : βo.toZFSet ∈ α.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hβoα
      exact ⟨hβα, hq0, P βo, leP βo, θ βo, leName βo,
        ZFSet.pair_mem_funcRestrict_iff.mpr ⟨(hStage βo (hβoα.le.trans hακ)).2.2.2.2.1, hβα⟩, hqθ⟩
  have hPsubU : ∀ α ≤ κ, P α ⊆ U := fun α hακ p hp ↦ ((hPmemIff hακ).mp hp).1
  have hPdom : ∀ α ≤ κ, ∀ p ∈ P α, p.dom ⊆ α.toZFSet := fun α hακ p hp a ha ↦ by
    obtain ⟨q, hq⟩ := ZFSet.mem_dom_iff.mp ha
    obtain ⟨βo, hβo, rfl, _, _⟩ := ((hPmemIff hακ).mp hp).2 a q hq
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hβo
  have h0P : ∀ α ≤ κ, (∅ : ZFSet.{u}) ∈ P α := fun α hακ ↦
    (hPmemIff hακ).mpr ⟨h0U, fun _ _ h ↦ (ZFSet.notMem_empty _ h).elim⟩
  have hPcoord : ∀ {α β : Ordinal.{u}}, α ≤ κ → β < α → ∀ {p : ZFSet.{u}},
      p ∈ P α → p.coordVal β.toZFSet ∈ θ β := by
    intro α β hακ hβα p hp
    by_cases hdom : β.toZFSet ∈ p.dom
    · obtain ⟨βo, _, hEq, _, hqθ⟩ := ((hPmemIff hακ).mp hp).2 β.toZFSet (p.coordVal β.toZFSet)
        (ZFSet.pair_coordVal_mem_of_mem_dom hdom)
      exact (Ordinal.toZFSet_injective hEq) ▸ hqθ
    · rw [ZFSet.coordVal_eq_empty_of_notMem_dom hdom]
      exact (hθBasic β (hβα.le.trans hακ)).1
  have hPsub : ∀ α β, α ≤ β → β ≤ κ → P α ⊆ P β := fun α β hαβ hβκ p hp ↦ by
    obtain ⟨hpU, hall⟩ := (hPmemIff (hαβ.trans hβκ)).mp hp
    refine (hPmemIff hβκ).mpr ⟨hpU, fun γ q hγq ↦ ?_⟩
    obtain ⟨γo, hγα, rfl, hq0, hqθ⟩ := hall γ q hγq
    exact ⟨γo, hγα.trans_le hαβ, rfl, hq0, hqθ⟩
  have hPdomRec : ∀ α β, α ≤ β → β ≤ κ → ∀ p ∈ P β, p.dom ⊆ α.toZFSet → p ∈ P α :=
    fun α β hαβ hβκ p hp hdom ↦ by
      obtain ⟨hpU, hall⟩ := (hPmemIff hβκ).mp hp
      refine (hPmemIff (hαβ.trans hβκ)).mpr ⟨hpU, fun γ q hγq ↦ ?_⟩
      obtain ⟨γo, _, rfl, hq0, hqθ⟩ := hall γ q hγq
      have hγα := Ordinal.toZFSet_mem_toZFSet_iff.mp (hdom (ZFSet.mem_dom_iff.mpr ⟨q, hγq⟩))
      exact ⟨γo, hγα, rfl, hq0, hqθ⟩
  have hPrest : ∀ α β, α ≤ β → β ≤ κ → ∀ r ∈ P β, ZFSet.funcRestrict r α.toZFSet ∈ P α :=
    fun α β hαβ hβκ r hr ↦ by
      have hαM : α.toZFSet ∈ M := hZF.stToZFSet_mm_ofle (hαβ.trans hβκ) hκM
      obtain ⟨hrU, hall⟩ := (hPmemIff hβκ).mp hr
      refine (hPmemIff (hαβ.trans hβκ)).mpr
        ⟨funcRestrict_mem_finPartialFuncsIn hZF hαM hrU, fun γ q hγq ↦ ?_⟩
      obtain ⟨hγqr, hγα⟩ := ZFSet.pair_mem_funcRestrict_iff.mp hγq
      obtain ⟨γo, _, rfl, hq0, hqθ⟩ := hall γ q hγqr
      exact ⟨γo, Ordinal.toZFSet_mem_toZFSet_iff.mp hγα, rfl, hq0, hqθ⟩
  have hleIff : ∀ {α : Ordinal.{u}}, α ≤ κ → ∀ {p' p : ZFSet.{u}},
      ZFSet.pair p' p ∈ leP α ↔ p' ∈ P α ∧ p ∈ P α ∧
        ∀ β < α, ZFSet.StFrcsMem (P β) (leP β) (ZFSet.funcRestrict p' β.toZFSet)
          (ZFSet.checkName ∅ (ZFSet.pair (p'.coordVal β.toZFSet) (p.coordVal β.toZFSet)))
          (leName β) := by
    intro α hακ p' p
    rw [(hStage α hακ).2.2.2.2.2.2.1]
    by_cases hmem : p' ∈ P α ∧ p ∈ P α
    · have hp'pf := (mem_finPartialFuncsIn_iff.mp (hPsubU α hακ hmem.1)).2.2.1
      have hppf := (mem_finPartialFuncsIn_iff.mp (hPsubU α hακ hmem.2)).2.2.1
      rw [pair_mem_iterLe_iff hp'pf hppf]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h β hβα ↦ ?_, fun h β hβα ↦ ?_⟩
      · have hβmem : β.toZFSet ∈ α.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hβα
        exact h β.toZFSet hβmem (P β) (leP β) (θ β) (leName β)
          (ZFSet.pair_mem_funcRestrict_iff.mpr ⟨(hStage β (hβα.le.trans hακ)).2.2.2.2.1, hβmem⟩)
      · intro Pβ lePβ θβ leNβ hg
        obtain ⟨βo, hβoα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβα
        have ⟨h1, h2, _, h4⟩ := hFuniq (hβoα.le.trans hακ) (ZFSet.pair_mem_funcRestrict_iff.mp hg).1
        rw [h1, h2, h4]; exact h βo hβoα
    · refine ⟨fun h ↦
          (hmem (ZFSet.pair_mem_prod.mp (ZFSet.sep_subset (iterLe_def _ _ _ ▸ h)))).elim,
        fun ⟨h1, h2, _⟩ ↦ (hmem ⟨h1, h2⟩).elim⟩
  have hleRest : ∀ {α β : Ordinal.{u}}, α ≤ β → β ≤ κ → ∀ {p' p : ZFSet.{u}},
      ZFSet.pair p' p ∈ leP β →
      ZFSet.pair (ZFSet.funcRestrict p' α.toZFSet) (ZFSet.funcRestrict p α.toZFSet) ∈ leP α := by
    intro α β hαβ hβκ p' p hle
    obtain ⟨hp', hp, hall⟩ := (hleIff hβκ).mp hle
    have hp'pf := (mem_finPartialFuncsIn_iff.mp (hPsubU β hβκ hp')).2.2.1
    have hppf := (mem_finPartialFuncsIn_iff.mp (hPsubU β hβκ hp)).2.2.1
    refine (hleIff (hαβ.trans hβκ)).mpr
      ⟨hPrest α β hαβ hβκ p' hp', hPrest α β hαβ hβκ p hp, fun γ hγα ↦ ?_⟩
    have hγmem : γ.toZFSet ∈ α.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hγα
    rw [funcRestrict_funcRestrict_ord hγα.le,
      ZFSet.coordVal_funcRestrict_of_mem hp'pf hγmem,
      ZFSet.coordVal_funcRestrict_of_mem hppf hγmem]
    exact hall γ (hγα.trans_le hαβ)
  -- Step 4: Transfinite induction on `α ≤ κ`: `IsZFForcingPoset`, `ForcesCCCOn`, and `HasModelCCC`.
  have hInd : ∀ α ≤ κ,
      ZFSet.IsZFForcingPoset (P α) (leP α) ∅ ∧
      M.ForcesCCCOn (P α) (leP α) ∅ ∅ (θ α) (leName α) ∧
      M.HasModelCCC (P α) (leP α) ∅ := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      intro hακ
      have hPαM := (hStage α hακ).1
      have hlePαM := (hStage α hακ).2.1
      have hθαM := (hStage α hακ).2.2.1
      have hleNαM := (hStage α hακ).2.2.2.1
      -- First prove `IsZFForcingPoset (P α) (leP α) ∅` from IH on `< α`.
      have hPos : ZFSet.IsZFForcingPoset (P α) (leP α) ∅ := by
        refine ⟨h0P α hακ, (hStage α hακ).2.2.2.2.2.2.1 ▸ ZFSet.sep_subset,
          fun p hp ↦ (hleIff hακ).mpr ⟨hp, hp, fun β hβα ↦ ?_⟩,
          fun p₃ hp₃ p₂ hp₂ p₁ hp₁ h32 h21 ↦ (hleIff hακ).mpr ⟨hp₃, hp₁, fun β hβα ↦ ?_⟩,
          fun p hp ↦ (hleIff hακ).mpr ⟨hp, h0P α hακ, fun β hβα ↦ ?_⟩⟩
        · have hIHβ := ih β hβα (hβα.le.trans hακ)
          exact forcesCCCOn_refl hZF hIHβ.1 (hStage β (hβα.le.trans hακ)).2.2.1
            (hStage β (hβα.le.trans hακ)).2.2.2.1 (hPrest β α hβα.le hακ p hp) hIHβ.2.1
            (hPcoord hακ hβα hp)
        · have hIHβ := ih β hβα (hβα.le.trans hακ)
          have h32β := ((hleIff hακ).mp h32).2.2 β hβα
          have h21β := ((hleIff hακ).mp h21).2.2 β hβα
          have hr32 := hleRest hβα.le hακ h32
          have h21β' := h21β.mono hIHβ.1 (hPrest β α hβα.le hακ p₃ hp₃) hr32
          exact forcesCCCOn_trans hZF hIHβ.1 (hStage β (hβα.le.trans hακ)).2.2.1
            (hStage β (hβα.le.trans hακ)).2.2.2.1 (hPrest β α hβα.le hακ p₃ hp₃) hIHβ.2.1
            (hPcoord hακ hβα hp₃) (hPcoord hακ hβα hp₂) (hPcoord hακ hβα hp₁) h32β h21β'
        · have hIHβ := ih β hβα (hβα.le.trans hακ)
          rw [ZFSet.coordVal_empty]
          exact forcesCCCOn_top hZF hIHβ.1 (hStage β (hβα.le.trans hακ)).2.2.1
            (hStage β (hβα.le.trans hακ)).2.2.2.1 (hPrest β α hβα.le hακ p hp) hIHβ.2.1
            (hPcoord hακ hβα hp)
      -- Second prove `M.ForcesCCCOn (P α) (leP α) ∅ ∅ (θ α) (leName α)`.
      have hFCCC : M.ForcesCCCOn (P α) (leP α) ∅ ∅ (θ α) (leName α) := by
        have hN := (hStage α hακ).2.2.2.2.2.2.2
        rcases hN with ⟨_, hθEq, hleEq⟩ | ⟨_, _, hθEq, hleEq⟩ |
          ⟨_, _, _, _, R, _, _, _, _, hleEq⟩
        · have h0θ : (∅ : ZFSet.{u}) ∈ θ α := (hθBasic α hακ).1
          rw [forcesCCCOn_iff hZF h0M hθαM hleNαM]
          have hF := forces_cccFormula_indiscrete hZF hPos hPαM hlePαM h0M hθαM h0θ
          have hEqR : leName α = ZFSet.checkName ∅ ((θ α).prod (θ α)) := by
            dsimp only [θ, leName]; rw [hleEq, hθEq]
          simpa only [hEqR] using hF
        · rw [forcesCCCOn_iff hZF h0M hθαM hleNαM]
          have hF :=
            forces_cccFormula_checkName_omega0 hZF hPos hPαM hlePαM h0M hCohenP hleCM h0M
          have hθEq' : θ α = Ordinal.omega0.toZFSet := hθEq
          have hleEq' : leName α = ZFSet.checkName ∅ leCohen := hleEq
          simpa only [hθEq', hleEq'] using hF
        · have h0θ : (∅ : ZFSet.{u}) ∈ θ α := (hθBasic α hακ).1
          have hleEq' : leName α = M.trimLeName (P α) (leP α) ∅ (θ α) R.1 := hleEq
          rw [hleEq']
          exact forces_cccFormula_trimLeName hZF hPos hPαM hlePαM h0M hθαM R.2 h0θ
      -- Third prove `M.HasModelCCC (P α) (leP α) ∅` by zero / successor / limit cases.
      have hCCC : M.HasModelCCC (P α) (leP α) ∅ := by
        rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨β, rfl⟩ | hlim
        · -- Case `α = 0`: `P 0 = {∅}` is `M`-finite, hence `M`-ccc.
          rw [hM.hasModelCCC_iff_countable]
          refine ⟨hPos, hPαM, hlePαM, h0M, fun A hAM hAsub _ ↦ ?_⟩
          have hAsub1 : A ⊆ {∅} := fun p hp ↦ by
            have hdom := hPdom 0 hακ p (hAsub hp)
            have hpf := (mem_finPartialFuncsIn_iff.mp (hPsubU 0 hακ (hAsub hp))).2.2.1
            have hp0 : p = ∅ := ZFSet.ext fun z ↦
              ⟨fun hz ↦ by
                obtain ⟨a, b, rfl⟩ := hpf.1 z hz
                exact (ZFSet.notMem_empty a
                  (Ordinal.toZFSet_zero ▸ hdom (ZFSet.mem_dom_iff.mpr ⟨b, hz⟩))).elim,
               fun hz ↦ (ZFSet.notMem_empty _ hz).elim⟩
            exact ZFSet.mem_singleton.mpr hp0
          exact hZF.isModelFinite_isModelCountable (hZF.isModelFinite_mono hAM hAsub1
            (hZF.isModelFinite_insert h0M hZF.isModelFinite_empty))
        · -- Case `α = β + 1`: build order iso `P (β + 1) ≃ twoStepPoset (P β) (θ β)`.
          have hβlt : β < β + 1 := Order.lt_succ β
          have hβκ : β ≤ κ := hβlt.le.trans hακ
          have hIHβ := ih β hβlt hβκ
          have hPβM := (hStage β hβκ).1
          have hθβM := (hStage β hβκ).2.2.1
          have hleNβM := (hStage β hβκ).2.2.2.1
          have hβM : β.toZFSet ∈ M := hZF.stToZFSet_mm_ofle hβκ hκM
          have h2CCC : M.HasModelCCC (ZFSet.twoStepPoset (P β) (θ β))
              (ZFSet.twoStepLe (P β) (leP β) ∅ (θ β) (leName β)) (ZFSet.twoStepOne ∅ ∅) :=
            hasModelCCC_twoStep hM hIHβ.2.2 hθβM hleNβM h0M
              ((forcesCCCOn_iff hZF h0M hθβM hleNβM).mp hIHβ.2.1)
          let iso : ZFSet.{u} := ((ZFSet.twoStepPoset (P β) (θ β)).prod (P (β + 1))).sep fun z ↦
            ∃ p₀ q p : M, z = ZFSet.pair (ZFSet.pair p₀.1 q.1) p.1 ∧
              p₀.1 = ZFSet.funcRestrict p.1 β.toZFSet ∧
              (ZFSet.pair β.toZFSet q.1 ∈ p.1 ∨ (β.toZFSet ∉ p.1.dom ∧ q.1 = ∅))
          have hisoM : iso ∈ M := by
            -- Vars: 0:p, 1:q, 2:p0, 3:pr, 4:b0, 5:z
            have hDef : M.StDef 1 (fun xs ↦ ∃ p₀ q p : M,
                (xs 0).1 = ZFSet.pair (ZFSet.pair p₀.1 q.1) p.1 ∧
                p₀.1 = ZFSet.funcRestrict p.1 β.toZFSet ∧
                (ZFSet.pair β.toZFSet q.1 ∈ p.1 ∨ (β.toZFSet ∉ p.1.dom ∧ q.1 = ∅))) :=
              (StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
                (StDef.of_const_eq 4 ⟨β.toZFSet, hβM⟩).and <|
                ((isDef_isPair htr).relabel ![2, 1, 3]).and <|
                ((isDef_isPair htr).relabel ![3, 0, 5]).and <|
                ((isDef_isFuncRestrict htr).relabel ![0, 4, 2]).and <|
                ((isDef_isCoordVal htr h0M).relabel ![0, 4, 1])).congr fun xs ↦ by
                  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                    Matrix.cons_val, Subtype.ext_iff]
                  exact ⟨fun ⟨p₀, q, p, hz, hr, hc⟩ ↦
                      ⟨⟨β.toZFSet, hβM⟩, ⟨_, hrud.pair_mem p₀.2 q.2⟩,
                        p₀, q, p, rfl, rfl, hz, hr, hc⟩,
                    fun ⟨b0, pr, p₀, q, p, hb0, hpr, hz, hr, hc⟩ ↦
                      ⟨p₀, q, p, by rw [hz, hpr], by rwa [hb0] at hr, by rwa [hb0] at hc⟩⟩
            exact hDef.sep_mem htr hcomp (hrud.prod_mem (hrud.prod_mem hPβM hθβM) hPαM)
          have hisoPair : ∀ p₀ q p, ZFSet.pair (ZFSet.pair p₀ q) p ∈ iso ↔
              p₀ ∈ P β ∧ q ∈ θ β ∧ p ∈ P (β + 1) ∧
              p₀ = ZFSet.funcRestrict p β.toZFSet ∧ q = p.coordVal β.toZFSet := fun p₀ q p ↦ by
            rw [ZFSet.mem_sep, ZFSet.pair_mem_prod, ZFSet.twoStepPoset_def, ZFSet.pair_mem_prod]
            refine ⟨fun ⟨⟨⟨hp₀, hq⟩, hp⟩, p₀', q', p', hEq, hr, hc⟩ ↦ ?_,
              fun ⟨hp₀, hq, hp, hr, hqEq⟩ ↦ ?_⟩
            · obtain ⟨h1, rfl⟩ := ZFSet.pair_injective hEq
              obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h1
              have hppf := (mem_finPartialFuncsIn_iff.mp (hPsubU (β + 1) hακ hp)).2.2.1
              exact ⟨hp₀, hq, hp, hr, ((ZFSet.coordVal_eq_iff hppf).mpr hc).symm⟩
            · have hppf := (mem_finPartialFuncsIn_iff.mp (hPsubU (β + 1) hακ hp)).2.2.1
              exact ⟨⟨⟨hp₀, hq⟩, hp⟩, ⟨p₀, htr.mem_of_mem hPβM hp₀⟩,
                ⟨q, htr.mem_of_mem hθβM hq⟩, ⟨p, htr.mem_of_mem hPαM hp⟩, rfl, hr,
                (ZFSet.coordVal_eq_iff hppf).mp hqEq.symm⟩
          have hisoExt : ∀ p₀ ∈ P β, ∀ q ∈ θ β, ∃ p ∈ P (β + 1),
              ZFSet.funcRestrict p β.toZFSet = p₀ ∧ p.coordVal β.toZFSet = q := by
            intro p₀ hp₀ q hq
            have hp₀U := hPsubU β hβκ hp₀
            have hp₀pf := (mem_finPartialFuncsIn_iff.mp hp₀U).2.2.1
            have hp₀dom := hPdom β hβκ p₀ hp₀
            have hβnot : β.toZFSet ∉ p₀.dom := fun h ↦ ZFSet.mem_irrefl _ (hp₀dom h)
            by_cases hq0 : q = ∅
            · exact ⟨p₀, hPsub β (β + 1) hβlt.le hακ hp₀,
                funcRestrict_eq_self_of_dom_subset hp₀pf hp₀dom,
                (ZFSet.coordVal_eq_empty_of_notMem_dom hβnot).trans hq0.symm⟩
            · let p := insert (ZFSet.pair β.toZFSet q) p₀
              have hqM : q ∈ M := htr.mem_of_mem hθβM hq
              have hqκ : q ∈ κ.toZFSet := (hθBasic β hβκ).2 hq
              have hpU : p ∈ U := by
                obtain ⟨hsub, hp₀M, _, hfin⟩ := mem_finPartialFuncsIn_iff.mp hp₀U
                refine mem_finPartialFuncsIn_iff.mpr ⟨fun z hz ↦ ?_,
                  hrud.insert_mem (hrud.pair_mem hβM hqM) hp₀M,
                  ⟨fun z hz ↦ by
                      rcases ZFSet.mem_insert_iff.mp hz with rfl | hz0
                      · exact ⟨β.toZFSet, q, rfl⟩
                      · exact hp₀pf.1 z hz0,
                    fun a b₁ b₂ h1 h2 ↦ by
                      rcases ZFSet.mem_insert_iff.mp h1 with h1' | h10 <;>
                        rcases ZFSet.mem_insert_iff.mp h2 with h2' | h20
                      · exact (ZFSet.pair_injective h1').2.trans (ZFSet.pair_injective h2').2.symm
                      · exact (hβnot (ZFSet.mem_dom_iff.mpr
                          ⟨b₂, (ZFSet.pair_injective h1').1 ▸ h20⟩)).elim
                      · exact (hβnot (ZFSet.mem_dom_iff.mpr
                          ⟨b₁, (ZFSet.pair_injective h2').1 ▸ h10⟩)).elim
                      · exact hp₀pf.2 a b₁ b₂ h10 h20⟩, ?_⟩
                · rcases ZFSet.mem_insert_iff.mp hz with rfl | hz0
                  · exact ZFSet.pair_mem_prod.mpr
                      ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (hβlt.trans_le hακ), hqκ⟩
                  · exact hsub hz0
                · have hdom : p.dom = insert β.toZFSet p₀.dom := ZFSet.ext fun a ↦ by
                    simp only [p, ZFSet.mem_dom_iff, ZFSet.mem_insert_iff]
                    refine ⟨fun ⟨b, hb⟩ ↦
                        hb.imp (fun h ↦ (ZFSet.pair_injective h).1) (fun h ↦ ⟨b, h⟩),
                      fun h ↦ h.elim (fun h ↦ ⟨q, .inl (h ▸ rfl)⟩)
                        (fun ⟨b, hb⟩ ↦ ⟨b, .inr hb⟩)⟩
                  rw [hdom]; exact hZF.isModelFinite_insert hβM hfin
              have hpP : p ∈ P (β + 1) := by
                refine (hPmemIff hακ).mpr ⟨hpU, fun γ v hγv ↦ ?_⟩
                rcases ZFSet.mem_insert_iff.mp hγv with hEq | h0
                · obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
                  exact ⟨β, hβlt, rfl, hq0, hq⟩
                · obtain ⟨γo, hγβ, rfl, hv0, hvθ⟩ := ((hPmemIff hβκ).mp hp₀).2 γ v h0
                  exact ⟨γo, hγβ.trans hβlt, rfl, hv0, hvθ⟩
              have hpfp := (mem_finPartialFuncsIn_iff.mp hpU).2.2.1
              have hrest : ZFSet.funcRestrict p β.toZFSet = p₀ := ZFSet.ext fun z ↦ by
                rw [ZFSet.mem_funcRestrict_iff]
                refine ⟨fun ⟨hzp, a, ha, b, hEq⟩ ↦ ?_, fun hz0 ↦ ?_⟩
                · rcases ZFSet.mem_insert_iff.mp hzp with h1 | h2
                  · exact (ZFSet.mem_irrefl β.toZFSet
                      ((ZFSet.pair_injective (hEq.symm.trans h1)).1 ▸ ha)).elim
                  · exact h2
                · obtain ⟨a, b, rfl⟩ := hp₀pf.1 z hz0
                  exact ⟨ZFSet.mem_insert_iff.mpr (.inr hz0),
                    a, hp₀dom (ZFSet.mem_dom_iff.mpr ⟨b, hz0⟩), b, rfl⟩
              exact ⟨p, hpP, hrest, ZFSet.coordVal_eq_of_mem hpfp
                (ZFSet.mem_insert_iff.mpr (.inl rfl))⟩
          have hisoUniq : ∀ {p₁ p₂ : ZFSet.{u}}, p₁ ∈ P (β + 1) → p₂ ∈ P (β + 1) →
              ZFSet.funcRestrict p₁ β.toZFSet = ZFSet.funcRestrict p₂ β.toZFSet →
              p₁.coordVal β.toZFSet = p₂.coordVal β.toZFSet → p₁ = p₂ := by
            intro p₁ p₂ hp₁ hp₂ hrest hval
            have hpf1 := (mem_finPartialFuncsIn_iff.mp (hPsubU (β + 1) hακ hp₁)).2.2.1
            have hpf2 := (mem_finPartialFuncsIn_iff.mp (hPsubU (β + 1) hακ hp₂)).2.2.1
            have hsub : ∀ {a b : ZFSet.{u}}, a ∈ P (β + 1) → b ∈ P (β + 1) →
                a.IsPartialFunc → b.IsPartialFunc →
                ZFSet.funcRestrict a β.toZFSet = ZFSet.funcRestrict b β.toZFSet →
                a.coordVal β.toZFSet = b.coordVal β.toZFSet → a ⊆ b := by
              intro a b ha _ hpfa hpfb hr hv z hz
              obtain ⟨γ, w, rfl⟩ := hpfa.1 z hz
              obtain ⟨γo, hγlt, rfl, hw0, _⟩ := ((hPmemIff hακ).mp ha).2 γ w hz
              rcases eq_or_lt_of_le (Order.le_of_lt_succ hγlt) with rfl | hγβ
              · have hwb : b.coordVal γo.toZFSet = w :=
                  hv.symm.trans (ZFSet.coordVal_eq_of_mem hpfa hz)
                rcases (ZFSet.coordVal_eq_iff hpfb).mp hwb with hmem | ⟨_, h0⟩
                · exact hmem
                · exact (hw0 h0).elim
              · have hγm : γo.toZFSet ∈ β.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hγβ
                have hzr : ZFSet.pair γo.toZFSet w ∈ ZFSet.funcRestrict b β.toZFSet :=
                  hr ▸ ZFSet.pair_mem_funcRestrict_iff.mpr ⟨hz, hγm⟩
                exact (ZFSet.pair_mem_funcRestrict_iff.mp hzr).1
            exact ZFSet.ext fun z ↦
              ⟨fun hz ↦ hsub hp₁ hp₂ hpf1 hpf2 hrest hval hz,
               fun hz ↦ hsub hp₂ hp₁ hpf2 hpf1 hrest.symm hval.symm hz⟩
          have hisoBij : ZFSet.IsZFBijection (ZFSet.twoStepPoset (P β) (θ β)) (P (β + 1)) iso := by
            refine ⟨⟨ZFSet.sep_subset, fun x hx ↦ ?_⟩, fun x₁ _ x₂ _ p h1 h2 ↦ ?_, fun p hp ↦ ?_⟩
            · obtain ⟨p₀, hp₀, q, hq, rfl⟩ := ZFSet.mem_prod.mp (ZFSet.twoStepPoset_def _ _ ▸ hx)
              obtain ⟨p, hp, hrest, hval⟩ := hisoExt p₀ hp₀ q hq
              refine ⟨p, (hisoPair p₀ q p).mpr ⟨hp₀, hq, hp, hrest.symm, hval.symm⟩,
                fun p' hp' ↦ ?_⟩
              obtain ⟨_, _, hp', hrest', hval'⟩ := (hisoPair p₀ q p').mp hp'
              exact hisoUniq hp' hp (hrest'.symm.trans hrest.symm) (hval'.symm.trans hval.symm)
            · obtain ⟨p₁, _, q₁, _, rfl⟩ := ZFSet.mem_prod.mp
                (ZFSet.twoStepPoset_def _ _ ▸ (ZFSet.pair_mem_prod.mp (ZFSet.sep_subset h1)).1)
              obtain ⟨p₂, _, q₂, _, rfl⟩ := ZFSet.mem_prod.mp
                (ZFSet.twoStepPoset_def _ _ ▸ (ZFSet.pair_mem_prod.mp (ZFSet.sep_subset h2)).1)
              obtain ⟨_, _, _, hr1, hv1⟩ := (hisoPair p₁ q₁ p).mp h1
              obtain ⟨_, _, _, hr2, hv2⟩ := (hisoPair p₂ q₂ p).mp h2
              rw [hr1, hr2, hv1, hv2]
            · exact ⟨ZFSet.pair (ZFSet.funcRestrict p β.toZFSet) (p.coordVal β.toZFSet),
                ZFSet.twoStepPoset_def _ _ ▸ ZFSet.pair_mem_prod.mpr
                  ⟨hPrest β (β + 1) hβlt.le hακ p hp, hPcoord hακ hβlt hp⟩,
                (hisoPair _ _ p).mpr
                  ⟨hPrest β (β + 1) hβlt.le hακ p hp, hPcoord hακ hβlt hp, hp, rfl, rfl⟩⟩
          refine hasModelCCC_of_orderIso hM h2CCC hPos hPαM hlePαM h0M hisoM hisoBij ?_
          intro a₁ a₂ p₁ p₂ h1 h2
          obtain ⟨p₀₁, _, q₁, _, rfl⟩ := ZFSet.mem_prod.mp
            (ZFSet.twoStepPoset_def _ _ ▸ (ZFSet.pair_mem_prod.mp (ZFSet.sep_subset h1)).1)
          obtain ⟨p₀₂, _, q₂, _, rfl⟩ := ZFSet.mem_prod.mp
            (ZFSet.twoStepPoset_def _ _ ▸ (ZFSet.pair_mem_prod.mp (ZFSet.sep_subset h2)).1)
          obtain ⟨hp₀₁, hq₁, hp₁, rfl, rfl⟩ := (hisoPair p₀₁ q₁ p₁).mp h1
          obtain ⟨hp₀₂, hq₂, hp₂, rfl, rfl⟩ := (hisoPair p₀₂ q₂ p₂).mp h2
          rw [ZFSet.pair_mem_twoStepLe_iff, hleIff hακ, hleIff hβκ]
          have hpf1 := (mem_finPartialFuncsIn_iff.mp (hPsubU (β + 1) hακ hp₁)).2.2.1
          have hpf2 := (mem_finPartialFuncsIn_iff.mp (hPsubU (β + 1) hακ hp₂)).2.2.1
          refine ⟨fun ⟨_, _, _, _, ⟨_, _, hltβ⟩, hβf⟩ ↦ ⟨hp₁, hp₂, fun γ hγ ↦ ?_⟩,
            fun ⟨_, _, hall⟩ ↦ ⟨hp₀₁, hq₁, hp₀₂, hq₂, ⟨hp₀₁, hp₀₂, fun γ hγ ↦ ?_⟩, hall β hβlt⟩⟩
          · rcases eq_or_lt_of_le (Order.le_of_lt_succ hγ) with rfl | hγβ
            · exact hβf
            · have hγm : γ.toZFSet ∈ β.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hγβ
              have hstep := hltβ γ hγβ
              rwa [funcRestrict_funcRestrict_ord hγβ.le,
                ZFSet.coordVal_funcRestrict_of_mem hpf1 hγm,
                ZFSet.coordVal_funcRestrict_of_mem hpf2 hγm] at hstep
          · have hγm : γ.toZFSet ∈ β.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hγ
            rw [funcRestrict_funcRestrict_ord hγ.le,
              ZFSet.coordVal_funcRestrict_of_mem hpf1 hγm,
              ZFSet.coordVal_funcRestrict_of_mem hpf2 hγm]
            exact hall γ (hγ.trans hβlt)
        · -- Case `α` limit: `Δ`-system lemma on `(ω₁)^M` + amalgamation from `P β₀`.
          rw [hM.hasModelCCC_iff_countable]
          refine ⟨hPos, hPαM, hlePαM, h0M, fun A hAM hAsub hAanti ↦ ?_⟩
          by_contra hAunc
          have hω1M := hZF.modelOmegaOne_spec.2.1.1
          obtain ⟨μ, hμC, b, hbM, hbBij⟩ := hM.exists_isInnerModelCardinal_bij hAM
          have hω1le : M.modelOmegaOne ≤ μ := by
            by_contra hlt
            exact hAunc (hM.isModelCountable_iff_lt_modelOmegaOne.mpr
              ⟨hAM, μ, lt_of_not_ge hlt, ZFSet.funcInv A μ.toZFSet b,
                hZF.funcInv_mem hμC.1 hAM hbM,
                (ZFSet.isZFBijection_funcInv hbBij).isZFInjection⟩)
          have hω1subμ : M.modelOmegaOne.toZFSet ⊆ μ.toZFSet := fun z hz ↦ by
            obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
            exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hξ.trans_le hω1le)
          let f := ZFSet.funcRestrict b M.modelOmegaOne.toZFSet
          have hfM : f ∈ M := hZF.funcRestrict_mem hbM hω1M
          have hfInj : ZFSet.IsZFInjection M.modelOmegaOne.toZFSet A f :=
            hbBij.isZFInjection.restrict hω1subμ
          let Dmap : ZFSet.{u} := (M.modelOmegaOne.toZFSet.prod (M.powersetIn α.toZFSet)).sep
            fun z ↦ ∃ ξ p s : M, z = ZFSet.pair ξ.1 s.1 ∧ ZFSet.pair ξ.1 p.1 ∈ f ∧ s.1 = p.1.dom
          have hDmapM : Dmap ∈ M := by
            have hDef : M.StDef 1 (fun xs ↦ ∃ ξ p s : M, (xs 0).1 = ZFSet.pair ξ.1 s.1 ∧
                ZFSet.pair ξ.1 p.1 ∈ f ∧ s.1 = p.1.dom) :=
              (StDef.ex <| StDef.ex <| StDef.ex <|
                ((isDef_isPair htr).relabel ![2, 0, 3]).and <|
                (stDef_pairMem_const htr ⟨f, hfM⟩ 2 1).and <|
                ((isDef_isDom htr).relabel ![1, 0])).congr fun xs ↦ by
                  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                    Matrix.cons_val]
            exact hDef.sep_mem htr hcomp
              (hrud.prod_mem hω1M (hZF.powersetIn_mem (hZF.stToZFSet_mm_ofle hακ hκM)))
          have hDmapPF : Dmap.IsPartialFunc :=
            ⟨fun z hz ↦ by
              obtain ⟨ξ, _, s, _, rfl⟩ := ZFSet.mem_prod.mp (ZFSet.sep_subset hz)
              exact ⟨ξ, s, rfl⟩,
            fun ξ s₁ s₂ h1 h2 ↦ by
              obtain ⟨_, ξ₁, p₁, s₁', hEq1, h1f, hs1⟩ := ZFSet.mem_sep.mp h1
              obtain ⟨_, ξ₂, p₂, s₂', hEq2, h2f, hs2⟩ := ZFSet.mem_sep.mp h2
              obtain ⟨hξ1, hs1Eq⟩ := ZFSet.pair_injective hEq1
              obtain ⟨hξ2, hs2Eq⟩ := ZFSet.pair_injective hEq2
              have hξω1 := (ZFSet.pair_mem_prod.mp (hfInj.1.1 h1f)).1
              have hpEq : p₁.1 = p₂.1 :=
                (hfInj.1.2 ξ₁.1 hξω1).unique h1f ((hξ2.symm.trans hξ1) ▸ h2f)
              rw [hs1Eq, hs2Eq, hs1, hs2, hpEq]⟩
          have hDmapPair : ∀ ξ p, ZFSet.pair ξ p ∈ f → ZFSet.pair ξ p.dom ∈ Dmap :=
            fun ξ p hξp ↦ by
              have hξω1 := (ZFSet.pair_mem_prod.mp (hfInj.1.1 hξp)).1
              have hpA := (ZFSet.pair_mem_prod.mp (hfInj.1.1 hξp)).2
              have hpM := htr.mem_of_mem hAM hpA
              exact ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hξω1, mem_powersetIn_iff.mpr
                ⟨hPdom α hακ p (hAsub hpA), hZF.stDmMem hpM⟩⟩,
                ⟨ξ, htr.mem_of_mem hω1M hξω1⟩, ⟨p, hpM⟩, ⟨p.dom, hZF.stDmMem hpM⟩, rfl, hξp, rfl⟩
          have hDmapDom : Dmap.dom = M.modelOmegaOne.toZFSet := ZFSet.ext fun ξ ↦
            ⟨fun h ↦ by
                obtain ⟨s, hs⟩ := ZFSet.mem_dom_iff.mp h
                exact (ZFSet.pair_mem_prod.mp (ZFSet.sep_subset hs)).1,
             fun hξ ↦ by
                obtain ⟨p, hξp, _⟩ := hfInj.1.2 ξ hξ
                exact ZFSet.mem_dom_iff.mpr ⟨p.dom, hDmapPair ξ p hξp⟩⟩
          have hDmapFin : ∀ ξ s, ZFSet.pair ξ s ∈ Dmap → M.IsModelFinite s := fun ξ s hξs ↦ by
            obtain ⟨_, _, p, s', hEq, hξp, hs'⟩ := ZFSet.mem_sep.mp hξs
            have hsEq : s = p.1.dom := (ZFSet.pair_injective hEq).2.trans hs'
            have hpA := (ZFSet.pair_mem_prod.mp (hfInj.1.1 hξp)).2
            exact hsEq ▸ (mem_finPartialFuncsIn_iff.mp (hPsubU α hακ (hAsub hpA))).2.2.2
          obtain ⟨W, hWM, Δ, hΔM, hWsub, hWunb, hΔsys⟩ :=
            hM.deltaSystem_modelOmegaOne hDmapM hDmapPF hDmapDom hDmapFin
          -- Bound the finite root `Δ ⊆ α` below some `β₀ < α`.
          have h0ω1 : (∅ : ZFSet.{u}) ∈ M.modelOmegaOne.toZFSet := by
            rw [← Ordinal.toZFSet_zero]
            exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans hω01)
          obtain ⟨ξ₁, hξ₁W, _⟩ := hWunb ∅ h0ω1
          obtain ⟨ξ₂, hξ₂W, hξ₁₂⟩ := hWunb ξ₁ (hWsub hξ₁W)
          have hξne : ξ₁ ≠ ξ₂ := fun h ↦ ZFSet.mem_irrefl _ (h ▸ hξ₁₂)
          obtain ⟨p₁w, hξ₁p₁, _⟩ := hfInj.1.2 ξ₁ (hWsub hξ₁W)
          obtain ⟨p₂w, hξ₂p₂, _⟩ := hfInj.1.2 ξ₂ (hWsub hξ₂W)
          have hΔeq : p₁w.dom ∩ p₂w.dom = Δ :=
            hΔsys ξ₁ hξ₁W ξ₂ hξ₂W hξne p₁w.dom p₂w.dom
              (hDmapPair ξ₁ p₁w hξ₁p₁) (hDmapPair ξ₂ p₂w hξ₂p₂)
          have hΔsub1 : Δ ⊆ p₁w.dom := fun x hx ↦ (ZFSet.mem_inter.mp (hΔeq.symm ▸ hx)).1
          have hp₁P : p₁w ∈ P α := hAsub (ZFSet.pair_mem_prod.mp (hfInj.1.1 hξ₁p₁)).2
          have hΔfin : M.IsModelFinite Δ := hZF.isModelFinite_mono hΔM hΔsub1
            (mem_finPartialFuncsIn_iff.mp (hPsubU α hακ hp₁P)).2.2.2
          obtain ⟨β₀, hβ₀α, hΔβ₀⟩ := exists_lt_of_isModelFinite_subset_limit hlim rfl hΔfin
            (fun x hx ↦ hPdom α hακ p₁w hp₁P (hΔsub1 hx))
          have hβ₀κ : β₀ ≤ κ := hβ₀α.le.trans hακ
          have hβ₀M : β₀.toZFSet ∈ M := hZF.stToZFSet_mm_ofle hβ₀κ hκM
          have hIHβ₀ := ih β₀ hβ₀α hβ₀κ
          -- Two distinct `ξ, η ∈ W` must have compatible restrictions in `P β₀`.
          have hexCompat : ∃ ξ ∈ W, ∃ η ∈ W, ξ ≠ η ∧ ∃ p₁ p₂,
              ZFSet.pair ξ p₁ ∈ f ∧ ZFSet.pair η p₂ ∈ f ∧
              ∃ r₀ ∈ P β₀,
                ZFSet.pair r₀ (ZFSet.funcRestrict p₁ β₀.toZFSet) ∈ leP β₀ ∧
                ZFSet.pair r₀ (ZFSet.funcRestrict p₂ β₀.toZFSet) ∈ leP β₀ := by
            by_contra hnone
            let gR : ZFSet.{u} := (W.prod (P β₀)).sep fun z ↦
              ∃ ξ p q : M, z = ZFSet.pair ξ.1 q.1 ∧ ZFSet.pair ξ.1 p.1 ∈ f ∧
                q.1 = ZFSet.funcRestrict p.1 β₀.toZFSet
            have hgRM : gR ∈ M := by
              have hDef : M.StDef 1 (fun xs ↦ ∃ ξ p q : M, (xs 0).1 = ZFSet.pair ξ.1 q.1 ∧
                  ZFSet.pair ξ.1 p.1 ∈ f ∧ q.1 = ZFSet.funcRestrict p.1 β₀.toZFSet) :=
                (StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
                  (StDef.of_const_eq 0 ⟨β₀.toZFSet, hβ₀M⟩).and <|
                  ((isDef_isPair htr).relabel ![3, 1, 4]).and <|
                  (stDef_pairMem_const htr ⟨f, hfM⟩ 3 2).and <|
                  ((isDef_isFuncRestrict htr).relabel ![2, 0, 1])).congr fun xs ↦ by
                    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                      Matrix.cons_val, Subtype.ext_iff]
                    exact ⟨fun ⟨ξ, p, q, hz, hf, hr⟩ ↦
                        ⟨ξ, p, q, ⟨β₀.toZFSet, hβ₀M⟩, rfl, hz, hf, hr⟩,
                      fun ⟨ξ, p, q, b0, hb0, hz, hf, hr⟩ ↦ ⟨ξ, p, q, hz, hf, by rwa [hb0] at hr⟩⟩
              exact hDef.sep_mem htr hcomp (hrud.prod_mem hWM (hStage β₀ hβ₀κ).1)
            let B := gR.ran
            have hBM : B ∈ M := hZF.ran_mem hgRM
            have hBsub : B ⊆ P β₀ := fun q hq ↦ by
              obtain ⟨ξ, hξq⟩ := ZFSet.mem_ran_iff.mp hq
              exact (ZFSet.pair_mem_prod.mp (ZFSet.sep_subset hξq)).2
            have hBanti : ∀ q₁ ∈ B, ∀ q₂ ∈ B, q₁ ≠ q₂ →
                ¬ ∃ r₀ ∈ P β₀, ZFSet.pair r₀ q₁ ∈ leP β₀ ∧ ZFSet.pair r₀ q₂ ∈ leP β₀ := by
              rintro q₁ hq₁ q₂ hq₂ hqne ⟨r₀, hr₀, hr1, hr2⟩
              obtain ⟨ξ₁, h1⟩ := ZFSet.mem_ran_iff.mp hq₁
              obtain ⟨ξ₂, h2⟩ := ZFSet.mem_ran_iff.mp hq₂
              obtain ⟨h1p, ξ₁', p₁', q₁', hEq1, h1f, hq1r⟩ := ZFSet.mem_sep.mp h1
              obtain ⟨h2p, ξ₂', p₂', q₂', hEq2, h2f, hq2r⟩ := ZFSet.mem_sep.mp h2
              obtain ⟨hξ1Eq, hq1Eq⟩ := ZFSet.pair_injective hEq1
              obtain ⟨hξ2Eq, hq2Eq⟩ := ZFSet.pair_injective hEq2
              have hξ1W := (ZFSet.pair_mem_prod.mp h1p).1
              have hξ2W := (ZFSet.pair_mem_prod.mp h2p).1
              have hξne' : ξ₁ ≠ ξ₂ := fun hEq ↦ by
                have hpEq : p₁'.1 = p₂'.1 := (hfInj.1.2 ξ₁' (hWsub (hξ1Eq ▸ hξ1W))).unique h1f
                  ((hξ2Eq.symm.trans (hEq.symm.trans hξ1Eq)) ▸ h2f)
                exact hqne (hq1Eq.trans (hq1r.trans (by rw [hpEq, ← hq2r, ← hq2Eq])))
              exact hnone ⟨ξ₁, hξ1W, ξ₂, hξ2W, hξne', p₁'.1, p₂'.1,
                hξ1Eq ▸ h1f, hξ2Eq ▸ h2f, r₀, hr₀,
                (hq1Eq.trans hq1r) ▸ hr1, (hq2Eq.trans hq2r) ▸ hr2⟩
            have hBCnt : M.IsModelCountable B :=
              (hM.hasModelCCC_iff_countable.mp hIHβ₀.2.2).2.2.2.2 B hBM hBsub hBanti
            have hgRInj : ZFSet.IsZFInjection W B gR := by
              refine ⟨⟨fun z hz ↦ by
                  obtain ⟨ξ, hξ, q, _, rfl⟩ := ZFSet.mem_prod.mp (ZFSet.sep_subset hz)
                  exact ZFSet.pair_mem_prod.mpr ⟨hξ, ZFSet.mem_ran_iff.mpr ⟨ξ, hz⟩⟩,
                fun ξ hξW ↦ ?_⟩, fun ξ₁ hξ₁W ξ₂ hξ₂W q h1 h2 ↦ ?_⟩
              · obtain ⟨p, hξp, huniq⟩ := hfInj.1.2 ξ (hWsub hξW)
                have hpP : p ∈ P α := hAsub (ZFSet.pair_mem_prod.mp (hfInj.1.1 hξp)).2
                have hqP : ZFSet.funcRestrict p β₀.toZFSet ∈ P β₀ := hPrest β₀ α hβ₀α.le hακ p hpP
                refine ⟨ZFSet.funcRestrict p β₀.toZFSet, ZFSet.mem_sep.mpr
                    ⟨ZFSet.pair_mem_prod.mpr ⟨hξW, hqP⟩, ⟨ξ, htr.mem_of_mem hWM hξW⟩,
                      ⟨p, htr.mem_of_mem hPαM hpP⟩,
                      ⟨_, htr.mem_of_mem (hStage β₀ hβ₀κ).1 hqP⟩, rfl, hξp, rfl⟩,
                  fun q' hq' ↦ ?_⟩
                obtain ⟨_, ξ', p', q'', hEq', hξ'p', hq''r⟩ := ZFSet.mem_sep.mp hq'
                obtain ⟨hξEq, hqEq⟩ := ZFSet.pair_injective hEq'
                have hpEq : p'.1 = p := huniq p'.1 (hξEq ▸ hξ'p')
                rw [hqEq, hq''r, hpEq]
              · by_contra hne
                obtain ⟨_, ξ₁', p₁', q₁', hEq1, h1f, hq1r⟩ := ZFSet.mem_sep.mp h1
                obtain ⟨_, ξ₂', p₂', q₂', hEq2, h2f, hq2r⟩ := ZFSet.mem_sep.mp h2
                obtain ⟨hξ1Eq, hq1Eq⟩ := ZFSet.pair_injective hEq1
                obtain ⟨hξ2Eq, hq2Eq⟩ := ZFSet.pair_injective hEq2
                have hqP : q ∈ P β₀ := (ZFSet.pair_mem_prod.mp (ZFSet.sep_subset h1)).2
                exact hnone ⟨ξ₁, hξ₁W, ξ₂, hξ₂W, hne, p₁'.1, p₂'.1, hξ1Eq ▸ h1f, hξ2Eq ▸ h2f,
                  q, hqP, (hq1Eq.trans hq1r) ▸ hIHβ₀.1.2.2.1 q hqP,
                  (hq2Eq.trans hq2r) ▸ hIHβ₀.1.2.2.1 q hqP⟩
            obtain ⟨_, ιB, hιBM, hιB⟩ := hBCnt
            exact not_isModelCountable_of_unbounded_modelOmegaOne hM hWM hWsub hWunb
              ⟨hWM, ZFSet.funcComp W Ordinal.omega0.toZFSet gR ιB,
                hZF.funcComp_mem hWM hBM hωM hgRM hιBM hgRInj.1.1,
                ZFSet.isZFInjection_funcComp hgRInj hιB⟩
          -- Amalgamate `r₀ ∈ P β₀` with the disjoint tails of `p₁` and `p₂` above `β₀`.
          obtain ⟨ξ, hξW, η, hηW, hξη, p₁, p₂, hξp₁, hηp₂, r₀, hr₀P, hr₀1, hr₀2⟩ := hexCompat
          have hp₁A := (ZFSet.pair_mem_prod.mp (hfInj.1.1 hξp₁)).2
          have hp₂A := (ZFSet.pair_mem_prod.mp (hfInj.1.1 hηp₂)).2
          have hp₁P : p₁ ∈ P α := hAsub hp₁A
          have hp₂P : p₂ ∈ P α := hAsub hp₂A
          have hp₁ne : p₁ ≠ p₂ := fun hEq ↦
            hξη (hfInj.2 ξ (hWsub hξW) η (hWsub hηW) p₁ hξp₁ (hEq ▸ hηp₂))
          have hdisjDom : p₁.dom ∩ p₂.dom ⊆ β₀.toZFSet := fun x hx ↦
            hΔβ₀ ((hΔsys ξ hξW η hηW hξη p₁.dom p₂.dom
              (hDmapPair ξ p₁ hξp₁) (hDmapPair η p₂ hηp₂)) ▸ hx)
          let t₁ := ZFSet.funcRestrict p₁ (p₁.dom \ β₀.toZFSet)
          let t₂ := ZFSet.funcRestrict p₂ (p₂.dom \ β₀.toZFSet)
          have ht₁U : t₁ ∈ U := funcRestrict_mem_finPartialFuncsIn hZF
            (hrud.sdiff_mem (hZF.stDmMem (htr.mem_of_mem hPαM hp₁P)) hβ₀M) (hPsubU α hακ hp₁P)
          have ht₂U : t₂ ∈ U := funcRestrict_mem_finPartialFuncsIn hZF
            (hrud.sdiff_mem (hZF.stDmMem (htr.mem_of_mem hPαM hp₂P)) hβ₀M) (hPsubU α hακ hp₂P)
          have ht₁dom : ∀ a, a ∈ t₁.dom → a ∈ p₁.dom ∧ a ∉ β₀.toZFSet := fun a ha ↦ by
            obtain ⟨b, hb⟩ := ZFSet.mem_dom_iff.mp ha
            exact ZFSet.mem_sdiff.mp (ZFSet.pair_mem_funcRestrict_iff.mp hb).2
          have ht₂dom : ∀ a, a ∈ t₂.dom → a ∈ p₂.dom ∧ a ∉ β₀.toZFSet := fun a ha ↦ by
            obtain ⟨b, hb⟩ := ZFSet.mem_dom_iff.mp ha
            exact ZFSet.mem_sdiff.mp (ZFSet.pair_mem_funcRestrict_iff.mp hb).2
          have hr₀t₁U : r₀ ∪ t₁ ∈ U := union_mem_finPartialFuncsIn hZF
            (hPsubU β₀ hβ₀κ hr₀P) ht₁U fun a ha1 ha2 ↦ (ht₁dom a ha2).2 (hPdom β₀ hβ₀κ r₀ hr₀P ha1)
          let r := (r₀ ∪ t₁) ∪ t₂
          have hrU : r ∈ U := union_mem_finPartialFuncsIn hZF hr₀t₁U ht₂U fun a ha1 ha2 ↦ by
            obtain ⟨b, hb⟩ := ZFSet.mem_dom_iff.mp ha1
            rcases ZFSet.mem_union.mp hb with hb0 | hb1
            · exact (ht₂dom a ha2).2 (hPdom β₀ hβ₀κ r₀ hr₀P (ZFSet.mem_dom_iff.mpr ⟨b, hb0⟩))
            · have ha1' := ht₁dom a (ZFSet.mem_dom_iff.mpr ⟨b, hb1⟩)
              have ha2' := ht₂dom a ha2
              exact ha1'.2 (hdisjDom (ZFSet.mem_inter.mpr ⟨ha1'.1, ha2'.1⟩))
          have hrP : r ∈ P α := by
            refine (hPmemIff hακ).mpr ⟨hrU, fun γ q hγq ↦ ?_⟩
            rcases ZFSet.mem_union.mp hγq with h01 | h2
            · rcases ZFSet.mem_union.mp h01 with h0 | h1
              · obtain ⟨γo, hγβ, rfl, hq0, hqθ⟩ := ((hPmemIff hβ₀κ).mp hr₀P).2 γ q h0
                exact ⟨γo, hγβ.trans hβ₀α, rfl, hq0, hqθ⟩
              · exact ((hPmemIff hακ).mp hp₁P).2 γ q (ZFSet.pair_mem_funcRestrict_iff.mp h1).1
            · exact ((hPmemIff hακ).mp hp₂P).2 γ q (ZFSet.pair_mem_funcRestrict_iff.mp h2).1
          have hrpf := (mem_finPartialFuncsIn_iff.mp hrU).2.2.1
          have hrRestβ₀ : ∀ γ < β₀, ZFSet.funcRestrict r γ.toZFSet =
              ZFSet.funcRestrict r₀ γ.toZFSet ∧ r.coordVal γ.toZFSet = r₀.coordVal γ.toZFSet := by
            intro γ hγβ₀
            have hγm : γ.toZFSet ∈ β₀.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hγβ₀
            have hsubγ : ∀ a ∈ γ.toZFSet, a ∈ β₀.toZFSet := fun a ha ↦
              (ZFSet.isOrdinal_toZFSet β₀).isTransitive.mem_trans ha hγm
            have hrestEq : ZFSet.funcRestrict r γ.toZFSet = ZFSet.funcRestrict r₀ γ.toZFSet :=
              ZFSet.ext fun z ↦ by
                simp only [ZFSet.mem_funcRestrict_iff, r, ZFSet.mem_union]
                refine ⟨fun ⟨hz, a, ha, b, hEq⟩ ↦ ?_,
                  fun ⟨hz, a, ha, b, hEq⟩ ↦ ⟨.inl (.inl hz), a, ha, b, hEq⟩⟩
                rcases hz with (h0 | h1) | h2
                · exact ⟨h0, a, ha, b, hEq⟩
                · exact ((ht₁dom a (ZFSet.mem_dom_iff.mpr ⟨b, hEq ▸ h1⟩)).2 (hsubγ a ha)).elim
                · exact ((ht₂dom a (ZFSet.mem_dom_iff.mpr ⟨b, hEq ▸ h2⟩)).2 (hsubγ a ha)).elim
            have hvalEq : r.coordVal γ.toZFSet = r₀.coordVal γ.toZFSet := by
              have hr₀pf := (mem_finPartialFuncsIn_iff.mp (hPsubU β₀ hβ₀κ hr₀P)).2.2.1
              rw [ZFSet.coordVal_eq_iff hrpf]
              by_cases hdom : γ.toZFSet ∈ r₀.dom
              · exact .inl (ZFSet.mem_union.mpr (.inl (ZFSet.mem_union.mpr
                  (.inl (ZFSet.pair_coordVal_mem_of_mem_dom hdom)))))
              · refine .inr ⟨fun h ↦ ?_, ZFSet.coordVal_eq_empty_of_notMem_dom hdom⟩
                obtain ⟨b, hb⟩ := ZFSet.mem_dom_iff.mp h
                rcases ZFSet.mem_union.mp hb with h01 | h2
                · rcases ZFSet.mem_union.mp h01 with h0 | h1
                  · exact hdom (ZFSet.mem_dom_iff.mpr ⟨b, h0⟩)
                  · exact (ht₁dom γ.toZFSet (ZFSet.mem_dom_iff.mpr ⟨b, h1⟩)).2 hγm
                · exact (ht₂dom γ.toZFSet (ZFSet.mem_dom_iff.mpr ⟨b, h2⟩)).2 hγm
            exact ⟨hrestEq, hvalEq⟩
          have hrExt : ∀ {pk tk : ZFSet.{u}}, pk ∈ P α →
              ZFSet.pair r₀ (ZFSet.funcRestrict pk β₀.toZFSet) ∈ leP β₀ →
              tk = ZFSet.funcRestrict pk (pk.dom \ β₀.toZFSet) → tk ⊆ r →
              ZFSet.pair r pk ∈ leP α := by
            intro pk tk hpkP hr₀k htk htkSub
            have hpkpf := (mem_finPartialFuncsIn_iff.mp (hPsubU α hακ hpkP)).2.2.1
            refine (hleIff hακ).mpr ⟨hrP, hpkP, fun γ hγα ↦ ?_⟩
            by_cases hγβ₀ : γ < β₀
            · have hγm : γ.toZFSet ∈ β₀.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hγβ₀
              obtain ⟨hrestEq, hvalEq⟩ := hrRestβ₀ γ hγβ₀
              rw [hrestEq, hvalEq, ← ZFSet.coordVal_funcRestrict_of_mem hpkpf hγm]
              exact ((hleIff hβ₀κ).mp hr₀k).2.2 γ hγβ₀
            · have hIHγ := ih γ hγα (hγα.le.trans hακ)
              have hγnot : γ.toZFSet ∉ β₀.toZFSet := fun h ↦
                hγβ₀ (Ordinal.toZFSet_mem_toZFSet_iff.mp h)
              by_cases hdom : γ.toZFSet ∈ pk.dom
              · have hpairk := ZFSet.pair_coordVal_mem_of_mem_dom hdom
                have hpairr : ZFSet.pair γ.toZFSet (pk.coordVal γ.toZFSet) ∈ r :=
                  htkSub (htk ▸ ZFSet.pair_mem_funcRestrict_iff.mpr
                    ⟨hpairk, ZFSet.mem_sdiff.mpr ⟨hdom, hγnot⟩⟩)
                rw [ZFSet.coordVal_eq_of_mem hrpf hpairr]
                exact forcesCCCOn_refl hZF hIHγ.1 (hStage γ (hγα.le.trans hακ)).2.2.1
                  (hStage γ (hγα.le.trans hακ)).2.2.2.1 (hPrest γ α hγα.le hακ r hrP) hIHγ.2.1
                  (hPcoord hακ hγα hpkP)
              · rw [ZFSet.coordVal_eq_empty_of_notMem_dom hdom]
                exact forcesCCCOn_top hZF hIHγ.1 (hStage γ (hγα.le.trans hακ)).2.2.1
                  (hStage γ (hγα.le.trans hακ)).2.2.2.1 (hPrest γ α hγα.le hακ r hrP) hIHγ.2.1
                  (hPcoord hακ hγα hrP)
          have hr1 : ZFSet.pair r p₁ ∈ leP α := hrExt hp₁P hr₀1 rfl fun z hz ↦
            ZFSet.mem_union.mpr (.inl (ZFSet.mem_union.mpr (.inr hz)))
          have hr2 : ZFSet.pair r p₂ ∈ leP α := hrExt hp₂P hr₀2 rfl fun z hz ↦
            ZFSet.mem_union.mpr (.inr hz)
          exact hAanti p₁ hp₁A p₂ hp₂A hp₁ne ⟨r, hrP, hr1, hr2⟩
      exact ⟨hPos, hFCCC, hCCC⟩
  -- Step 5: Assemble the exported algebraic properties (5), (6), (7).
  have hleSub : ∀ α β, α ≤ β → β ≤ κ → ∀ p' ∈ P α, ∀ p ∈ P α,
      ZFSet.pair p' p ∈ leP α ↔ ZFSet.pair p' p ∈ leP β := by
    intro α β hαβ hβκ p' hp' p hp
    have hακ := hαβ.trans hβκ
    rw [hleIff hακ, hleIff hβκ]
    refine ⟨fun ⟨_, _, hall⟩ ↦ ⟨hPsub α β hαβ hβκ hp', hPsub α β hαβ hβκ hp, fun γ hγβ ↦ ?_⟩,
      fun ⟨_, _, hall⟩ ↦ ⟨hp', hp, fun γ hγα ↦ hall γ (hγα.trans_le hαβ)⟩⟩
    by_cases hγα : γ < α
    · exact hall γ hγα
    · have hγnot : γ.toZFSet ∉ p.dom := fun h ↦
        hγα (Ordinal.toZFSet_mem_toZFSet_iff.mp (hPdom α hακ p hp h))
      rw [ZFSet.coordVal_eq_empty_of_notMem_dom hγnot]
      have hIHγ := hInd γ (hγβ.le.trans hβκ)
      exact forcesCCCOn_top hZF hIHγ.1 (hStage γ (hγβ.le.trans hβκ)).2.2.1
        (hStage γ (hγβ.le.trans hβκ)).2.2.2.1
        (hPrest γ β hγβ.le hβκ p' (hPsub α β hαβ hβκ hp')) hIHγ.2.1
        (hPcoord hβκ hγβ (hPsub α β hαβ hβκ hp'))
  have hProjLe : ∀ α β, α ≤ β → β ≤ κ → ∀ r ∈ P β,
      ZFSet.funcRestrict r α.toZFSet ∈ P α ∧
      ZFSet.pair r (ZFSet.funcRestrict r α.toZFSet) ∈ leP β := by
    intro α β hαβ hβκ r hr
    have hrα := hPrest α β hαβ hβκ r hr
    have hrpf := (mem_finPartialFuncsIn_iff.mp (hPsubU β hβκ hr)).2.2.1
    refine ⟨hrα, (hleIff hβκ).mpr ⟨hr, hPsub α β hαβ hβκ hrα, fun γ hγβ ↦ ?_⟩⟩
    have hIHγ := hInd γ (hγβ.le.trans hβκ)
    by_cases hγα : γ < α
    · rw [ZFSet.coordVal_funcRestrict_of_mem hrpf (Ordinal.toZFSet_mem_toZFSet_iff.mpr hγα)]
      exact forcesCCCOn_refl hZF hIHγ.1 (hStage γ (hγβ.le.trans hβκ)).2.2.1
        (hStage γ (hγβ.le.trans hβκ)).2.2.2.1 (hPrest γ β hγβ.le hβκ r hr) hIHγ.2.1
        (hPcoord hβκ hγβ hr)
    · have hγnot : γ.toZFSet ∉ (ZFSet.funcRestrict r α.toZFSet).dom := fun h ↦
        hγα (Ordinal.toZFSet_mem_toZFSet_iff.mp (hPdom α (hαβ.trans hβκ) _ hrα h))
      rw [ZFSet.coordVal_eq_empty_of_notMem_dom hγnot]
      exact forcesCCCOn_top hZF hIHγ.1 (hStage γ (hγβ.le.trans hβκ)).2.2.1
        (hStage γ (hγβ.le.trans hβκ)).2.2.2.1 (hPrest γ β hγβ.le hβκ r hr) hIHγ.2.1
        (hPcoord hβκ hγβ hr)
  have hAmalg : ∀ α β, α ≤ β → β ≤ κ → ∀ r ∈ P β, ∀ q ∈ P α,
      ZFSet.pair q (ZFSet.funcRestrict r α.toZFSet) ∈ leP α →
      ∃ r' ∈ P β, ZFSet.pair r' r ∈ leP β ∧ ZFSet.pair r' q ∈ leP β ∧
        ZFSet.funcRestrict r' α.toZFSet = q := by
    intro α β hαβ hβκ r hr q hq hqr
    have hακ := hαβ.trans hβκ
    have hαM := hZF.stToZFSet_mm_ofle hακ hκM
    have hrpf := (mem_finPartialFuncsIn_iff.mp (hPsubU β hβκ hr)).2.2.1
    have hqpf := (mem_finPartialFuncsIn_iff.mp (hPsubU α hακ hq)).2.2.1
    let t := ZFSet.funcRestrict r (r.dom \ α.toZFSet)
    have htU : t ∈ U := funcRestrict_mem_finPartialFuncsIn hZF
      (hrud.sdiff_mem (hZF.stDmMem (htr.mem_of_mem (hStage β hβκ).1 hr)) hαM) (hPsubU β hβκ hr)
    have htdom : ∀ a, a ∈ t.dom → a ∈ r.dom ∧ a ∉ α.toZFSet := fun a ha ↦ by
      obtain ⟨b, hb⟩ := ZFSet.mem_dom_iff.mp ha
      exact ZFSet.mem_sdiff.mp (ZFSet.pair_mem_funcRestrict_iff.mp hb).2
    let r' := q ∪ t
    have hr'U : r' ∈ U := union_mem_finPartialFuncsIn hZF (hPsubU α hακ hq) htU fun a ha1 ha2 ↦
      (htdom a ha2).2 (hPdom α hακ q hq ha1)
    have hr'P : r' ∈ P β := (hPmemIff hβκ).mpr ⟨hr'U, fun γ v hγv ↦ by
      rcases ZFSet.mem_union.mp hγv with h1 | h2
      · obtain ⟨γo, hγα, rfl, hv0, hvθ⟩ := ((hPmemIff hακ).mp hq).2 γ v h1
        exact ⟨γo, hγα.trans_le hαβ, rfl, hv0, hvθ⟩
      · exact ((hPmemIff hβκ).mp hr).2 γ v (ZFSet.pair_mem_funcRestrict_iff.mp h2).1⟩
    have hr'pf := (mem_finPartialFuncsIn_iff.mp hr'U).2.2.1
    have hr'Rest : ZFSet.funcRestrict r' α.toZFSet = q := ZFSet.ext fun z ↦ by
      rw [ZFSet.mem_funcRestrict_iff]
      refine ⟨fun ⟨hz, a, ha, b, hEq⟩ ↦ ?_, fun hz ↦ ?_⟩
      · rcases ZFSet.mem_union.mp hz with h1 | h2
        · exact h1
        · exact ((htdom a (ZFSet.mem_dom_iff.mpr ⟨b, hEq ▸ h2⟩)).2 ha).elim
      · obtain ⟨a, b, rfl⟩ := hqpf.1 z hz
        exact ⟨ZFSet.mem_union.mpr (.inl hz), a, hPdom α hακ q hq (ZFSet.mem_dom_iff.mpr ⟨b, hz⟩),
          b, rfl⟩
    have hr'r : ZFSet.pair r' r ∈ leP β := by
      refine (hleIff hβκ).mpr ⟨hr'P, hr, fun γ hγβ ↦ ?_⟩
      by_cases hγα : γ < α
      · have hγm : γ.toZFSet ∈ α.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hγα
        rw [← funcRestrict_funcRestrict_ord hγα.le, hr'Rest,
          ← ZFSet.coordVal_funcRestrict_of_mem hr'pf hγm, hr'Rest,
          ← ZFSet.coordVal_funcRestrict_of_mem hrpf hγm]
        exact ((hleIff hακ).mp hqr).2.2 γ hγα
      · have hIHγ := hInd γ (hγβ.le.trans hβκ)
        have hγnot : γ.toZFSet ∉ α.toZFSet := fun h ↦ hγα (Ordinal.toZFSet_mem_toZFSet_iff.mp h)
        by_cases hdom : γ.toZFSet ∈ r.dom
        · have hpairr' : ZFSet.pair γ.toZFSet (r.coordVal γ.toZFSet) ∈ r' :=
            ZFSet.mem_union.mpr (.inr (ZFSet.pair_mem_funcRestrict_iff.mpr
              ⟨ZFSet.pair_coordVal_mem_of_mem_dom hdom, ZFSet.mem_sdiff.mpr ⟨hdom, hγnot⟩⟩))
          rw [ZFSet.coordVal_eq_of_mem hr'pf hpairr']
          exact forcesCCCOn_refl hZF hIHγ.1 (hStage γ (hγβ.le.trans hβκ)).2.2.1
            (hStage γ (hγβ.le.trans hβκ)).2.2.2.1 (hPrest γ β hγβ.le hβκ r' hr'P) hIHγ.2.1
            (hPcoord hβκ hγβ hr)
        · rw [ZFSet.coordVal_eq_empty_of_notMem_dom hdom]
          exact forcesCCCOn_top hZF hIHγ.1 (hStage γ (hγβ.le.trans hβκ)).2.2.1
            (hStage γ (hγβ.le.trans hβκ)).2.2.2.1 (hPrest γ β hγβ.le hβκ r' hr'P) hIHγ.2.1
            (hPcoord hβκ hγβ hr'P)
    have hr'q : ZFSet.pair r' q ∈ leP β := hr'Rest ▸ (hProjLe α β hαβ hβκ r' hr'P).2
    exact ⟨r', hr'P, hr'r, hr'q, hr'Rest⟩
  have hSuccSpec : ∀ α < κ,
      (∀ p ∈ P (α + 1), p.coordVal α.toZFSet ∈ θ α) ∧
      (∀ p' ∈ P (α + 1), ∀ p ∈ P (α + 1),
        ZFSet.pair p' p ∈ leP (α + 1) ↔
          ZFSet.pair (ZFSet.funcRestrict p' α.toZFSet) (ZFSet.funcRestrict p α.toZFSet) ∈ leP α ∧
          ZFSet.StFrcsMem (P α) (leP α) (ZFSet.funcRestrict p' α.toZFSet)
            (ZFSet.checkName ∅ (ZFSet.pair (p'.coordVal α.toZFSet) (p.coordVal α.toZFSet)))
            (leName α)) ∧
      (∀ p₀ ∈ P α, ∀ q ∈ θ α, ∃ p ∈ P (α + 1),
        ZFSet.funcRestrict p α.toZFSet = p₀ ∧ p.coordVal α.toZFSet = q) := by
    intro α hαlt
    have hα1κ : α + 1 ≤ κ := Order.succ_le_of_lt hαlt
    have hακ : α ≤ κ := hαlt.le
    refine ⟨fun p hp ↦ hPcoord hα1κ (Order.lt_succ α) hp, fun p' hp' p hp ↦ ?_,
      fun p₀ hp₀ q hq ↦ ?_⟩
    · have hp'pf := (mem_finPartialFuncsIn_iff.mp (hPsubU (α + 1) hα1κ hp')).2.2.1
      have hppf := (mem_finPartialFuncsIn_iff.mp (hPsubU (α + 1) hα1κ hp)).2.2.1
      rw [hleIff hα1κ, hleIff hακ]
      refine ⟨fun ⟨_, _, hall⟩ ↦ ⟨⟨hPrest α (α + 1) (Order.le_succ α) hα1κ p' hp',
          hPrest α (α + 1) (Order.le_succ α) hα1κ p hp, fun γ hγα ↦ ?_⟩, hall α (Order.lt_succ α)⟩,
        fun ⟨⟨_, _, hall⟩, hαf⟩ ↦ ⟨hp', hp, fun γ hγ ↦ ?_⟩⟩
      · have hγm := Ordinal.toZFSet_mem_toZFSet_iff.mpr hγα
        rw [funcRestrict_funcRestrict_ord hγα.le, ZFSet.coordVal_funcRestrict_of_mem hp'pf hγm,
          ZFSet.coordVal_funcRestrict_of_mem hppf hγm]
        exact hall γ (hγα.trans (Order.lt_succ α))
      · rcases eq_or_lt_of_le (Order.le_of_lt_succ hγ) with rfl | hγα
        · exact hαf
        · have hγm := Ordinal.toZFSet_mem_toZFSet_iff.mpr hγα
          have hstep := hall γ hγα
          rwa [funcRestrict_funcRestrict_ord hγα.le, ZFSet.coordVal_funcRestrict_of_mem hp'pf hγm,
            ZFSet.coordVal_funcRestrict_of_mem hppf hγm] at hstep
    · have hαM := hZF.stToZFSet_mm_ofle hακ hκM
      have hp₀U := hPsubU α hακ hp₀
      have hp₀pf := (mem_finPartialFuncsIn_iff.mp hp₀U).2.2.1
      have hp₀dom := hPdom α hακ p₀ hp₀
      have hαnot : α.toZFSet ∉ p₀.dom := fun h ↦ ZFSet.mem_irrefl _ (hp₀dom h)
      by_cases hq0 : q = ∅
      · exact ⟨p₀, hPsub α (α + 1) (Order.le_succ α) hα1κ hp₀,
          funcRestrict_eq_self_of_dom_subset hp₀pf hp₀dom,
          (ZFSet.coordVal_eq_empty_of_notMem_dom hαnot).trans hq0.symm⟩
      · have hqM := htr.mem_of_mem (hStage α hακ).2.2.1 hq
        have hqκ := (hθBasic α hακ).2 hq
        have hsingU : ({ZFSet.pair α.toZFSet q} : ZFSet.{u}) ∈ U := by
          refine mem_finPartialFuncsIn_iff.mpr ⟨fun z hz ↦ by
              rw [ZFSet.mem_singleton.mp hz]
              exact ZFSet.pair_mem_prod.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hαlt, hqκ⟩,
            hrud.singleton_mem (hrud.pair_mem hαM hqM),
            ⟨fun z hz ↦ ⟨α.toZFSet, q, ZFSet.mem_singleton.mp hz⟩,
              fun a b₁ b₂ h1 h2 ↦ (ZFSet.pair_injective (ZFSet.mem_singleton.mp h1)).2.trans
                (ZFSet.pair_injective (ZFSet.mem_singleton.mp h2)).2.symm⟩, ?_⟩
          have hdom : ({ZFSet.pair α.toZFSet q} : ZFSet.{u}).dom = insert α.toZFSet ∅ :=
            ZFSet.ext fun a ↦ by
              rw [ZFSet.mem_dom_iff, ZFSet.mem_insert_iff]
              refine ⟨fun ⟨b, hb⟩ ↦ .inl (ZFSet.pair_injective (ZFSet.mem_singleton.mp hb)).1,
                fun h ↦ by
                  rcases h with rfl | h
                  · exact ⟨q, ZFSet.mem_singleton.mpr rfl⟩
                  · exact (ZFSet.notMem_empty _ h).elim⟩
          rw [hdom]; exact hZF.isModelFinite_insert hαM hZF.isModelFinite_empty
        let p := p₀ ∪ {ZFSet.pair α.toZFSet q}
        have hpU : p ∈ U := union_mem_finPartialFuncsIn hZF hp₀U hsingU fun a ha1 ha2 ↦ by
          obtain ⟨b, hb⟩ := ZFSet.mem_dom_iff.mp ha2
          exact hαnot ((ZFSet.pair_injective (ZFSet.mem_singleton.mp hb)).1 ▸ ha1)
        have hpP : p ∈ P (α + 1) := (hPmemIff hα1κ).mpr ⟨hpU, fun γ v hγv ↦ by
          rcases ZFSet.mem_union.mp hγv with h1 | h2
          · obtain ⟨γo, hγα, rfl, hv0, hvθ⟩ := ((hPmemIff hακ).mp hp₀).2 γ v h1
            exact ⟨γo, hγα.trans (Order.lt_succ α), rfl, hv0, hvθ⟩
          · obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp h2)
            exact ⟨α, Order.lt_succ α, rfl, hq0, hq⟩⟩
        have hpfp := (mem_finPartialFuncsIn_iff.mp hpU).2.2.1
        have hrest : ZFSet.funcRestrict p α.toZFSet = p₀ := ZFSet.ext fun z ↦ by
          rw [ZFSet.mem_funcRestrict_iff]
          refine ⟨fun ⟨hz, a, ha, b, hEq⟩ ↦ ?_, fun hz ↦ ?_⟩
          · rcases ZFSet.mem_union.mp hz with h1 | h2
            · exact h1
            · exact (ZFSet.mem_irrefl α.toZFSet
                ((ZFSet.pair_injective (hEq.symm.trans (ZFSet.mem_singleton.mp h2))).1 ▸ ha)).elim
          · obtain ⟨a, b, rfl⟩ := hp₀pf.1 z hz
            exact ⟨ZFSet.mem_union.mpr (.inl hz), a, hp₀dom (ZFSet.mem_dom_iff.mpr ⟨b, hz⟩), b, rfl⟩
        exact ⟨p, hpP, hrest, ZFSet.coordVal_eq_of_mem hpfp
          (ZFSet.mem_union.mpr (.inr (ZFSet.mem_singleton.mpr rfl)))⟩
  refine ⟨F, e, leCohen, eC, Φ, P, leP, θ, leName,
    hFM, heM, hleCM, heCM, hΦM,
    heBij, heGodel,
    hCohenP, heCBij, h00eC, hleCSpec,
    hPoolM, hΦFunc, hΦSurj,
    fun α hακ ↦ ⟨(hStage α hακ).2.2.2.2.1, hPsubU α hακ, (hθBasic α hακ).1, (hθBasic α hακ).2,
      (hInd α hακ).2.2, (hInd α hακ).2.1, hPdom α hακ⟩,
    hPsub, hPdomRec, hleSub, hProjLe, fun _ _ h1 h2 _ _ h ↦ hleRest h1 h2 h,
    hAmalg, hSuccSpec, ?_, ?_⟩
  · intro α hαlt β hαe
    have hακ := hαlt.le
    have hαne : α.toZFSet ≠ κ.toZFSet := fun h ↦
      ZFSet.mem_irrefl _ (h ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hαlt)
    have hN := (hStage α hακ).2.2.2.2.2.2.2
    rcases hN with ⟨hEq, _⟩ | ⟨_, _, hθEq, hleEq⟩ | ⟨_, β', γ', _, _, hne, hαe', _⟩
    · exact (hαne hEq).elim
    · exact ⟨hθEq, hleEq⟩
    · have hEq := (heBij.1.2 α.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hαlt)).unique hαe' hαe
      exact (hne (ZFSet.pair_injective hEq).2).elim
  · intro α hαlt β γ θ₀ g₀ hγne hαe hγΦ
    have hακ := hαlt.le
    have hαne : α.toZFSet ≠ κ.toZFSet := fun h ↦
      ZFSet.mem_irrefl _ (h ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hαlt)
    have hN := (hStage α hακ).2.2.2.2.2.2.2
    rcases hN with ⟨hEq, _⟩ | ⟨_, ⟨β', hαe'⟩, _⟩ | ⟨_, β', γ', g', R', _, hαe', hγΦ', hR', hT'⟩
    · exact (hαne hEq).elim
    · have hEq := (heBij.1.2 α.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hαlt)).unique hαe hαe'
      exact (hγne (ZFSet.pair_injective hEq).2).elim
    · have hEq := (heBij.1.2 α.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hαlt)).unique hαe' hαe
      have hγEq : γ'.1 = γ := (ZFSet.pair_injective hEq).2
      have hγκ := (ZFSet.pair_mem_prod.mp (heBij.1.1 hαe)).2
      have hΦEq := (hΦFunc.2 γ (ZFSet.pair_mem_prod.mp hγκ).2).unique (hγEq ▸ hγΦ') hγΦ
      obtain ⟨hθEq, hgEq⟩ := ZFSet.pair_injective hΦEq
      exact ⟨hθEq, by dsimp only [P, leP, θ, leName]; rw [hT', hR', hθEq, hgEq]⟩

end IteratedForcing

end ZFClass
