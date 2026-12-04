module

public import PaperLib.SetTheory.IteratedProperForcing.SolovayTennenbaum.IteratedBookkeeping

/-!
# Finite-Support Iteration Poset Structure and Definability

Defines the coordinate lookup `ZFSet.coordVal`, the finite-support iteration poset
`ZFClass.iterPoset`, and its pointwise forcing preorder `ZFClass.iterLe`, together with
first-order definability in any transitive `ZF`-model `M`, `ForcesCCCOn` poset-axiom helpers,
partial-function algebra lemmas, and limit-ordinal finiteness / `(ω₁)^M`-unboundedness lemmas.

## Main declarations

- `ZFSet.coordVal`: coordinate lookup on partial functions (defaulting to `∅`).
- `ZFClass.iterPoset`, `ZFClass.iterLe`: finite-support stage poset and pointwise forcing order,
  with membership characterizations (`mem_iterPoset_iff`, `pair_mem_iterLe_iff`) and definability
  (`isDef_mem_iterPoset`, `isDef_isIterPoset`, `isDef_mem_iterLe`, `isDef_isIterLe`).
- `ZFClass.exists_lt_of_isModelFinite_subset_limit`: every `M`-finite subset of a limit ordinal
  is bounded below it.
-/

@[expose] public section

universe u

open Cardinal FirstOrder FirstOrder.Language Order Ordinal

/-! ### 1. Coordinate Value Lookup on Partial Functions -/

namespace ZFSet

/-- Value of a partial function `p` at coordinate `β`, defaulting to `∅` when `β ∉ p.dom`. -/
noncomputable def coordVal (p β : ZFSet.{u}) : ZFSet.{u} :=
  by classical exact if h : ∃ q, ZFSet.pair β q ∈ p then Classical.choose h else ∅

theorem coordVal_def (p β : ZFSet.{u}) :
    p.coordVal β =
      by classical exact if h : ∃ q, ZFSet.pair β q ∈ p then Classical.choose h else ∅ := rfl

@[simp]
theorem coordVal_empty (β : ZFSet.{u}) : (∅ : ZFSet.{u}).coordVal β = ∅ := by
  classical
  simp only [coordVal, ZFSet.notMem_empty, exists_false, ↓reduceDIte]

theorem coordVal_eq_of_mem {p β q : ZFSet.{u}} (hpf : p.IsPartialFunc)
    (h : ZFSet.pair β q ∈ p) : p.coordVal β = q := by
  classical
  have hex : ∃ w, ZFSet.pair β w ∈ p := ⟨q, h⟩
  simp only [coordVal, hex, ↓reduceDIte]
  exact hpf.2 β _ q (Classical.choose_spec hex) h

theorem coordVal_eq_empty_of_notMem_dom {p β : ZFSet.{u}} (h : β ∉ p.dom) :
    p.coordVal β = ∅ := by
  classical
  have hno : ¬ ∃ q, ZFSet.pair β q ∈ p := fun hex ↦ h (ZFSet.mem_dom_iff.mpr hex)
  simp only [coordVal, hno, ↓reduceDIte]

theorem pair_coordVal_mem_of_mem_dom {p β : ZFSet.{u}} (h : β ∈ p.dom) :
    ZFSet.pair β (p.coordVal β) ∈ p := by
  classical
  have hex : ∃ q, ZFSet.pair β q ∈ p := ZFSet.mem_dom_iff.mp h
  simp only [coordVal, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

theorem coordVal_eq_iff {p β q : ZFSet.{u}} (hpf : p.IsPartialFunc) :
    p.coordVal β = q ↔ ZFSet.pair β q ∈ p ∨ (β ∉ p.dom ∧ q = ∅) := by
  by_cases hdom : β ∈ p.dom
  · obtain ⟨w, hw⟩ := ZFSet.mem_dom_iff.mp hdom
    rw [coordVal_eq_of_mem hpf hw]
    exact ⟨fun h ↦ .inl (h ▸ hw), fun h ↦ by
      rcases h with hq | ⟨hno, _⟩
      · exact hpf.2 β w q hw hq
      · exact (hno hdom).elim⟩
  · rw [coordVal_eq_empty_of_notMem_dom hdom]
    exact ⟨fun h ↦ .inr ⟨hdom, h.symm⟩, fun h ↦ by
      rcases h with hq | ⟨_, rfl⟩
      · exact (hdom (ZFSet.mem_dom_iff.mpr ⟨q, hq⟩)).elim
      · rfl⟩

theorem coordVal_funcRestrict_of_mem {p d β : ZFSet.{u}} (hpf : p.IsPartialFunc) (hβ : β ∈ d) :
    (ZFSet.funcRestrict p d).coordVal β = p.coordVal β := by
  rw [coordVal_eq_iff hpf.restrict]
  by_cases hdom : β ∈ p.dom
  · exact .inl (ZFSet.pair_mem_funcRestrict_iff.mpr ⟨pair_coordVal_mem_of_mem_dom hdom, hβ⟩)
  · refine .inr ⟨fun h ↦ ?_, coordVal_eq_empty_of_notMem_dom hdom⟩
    obtain ⟨w, hw⟩ := ZFSet.mem_dom_iff.mp h
    exact hdom (ZFSet.mem_dom_iff.mpr ⟨w, (ZFSet.pair_mem_funcRestrict_iff.mp hw).1⟩)

end ZFSet

namespace ZFClass

section IteratedPoset

variable {M : ZFClass.{u}}

/-! ### 2. `ForcesCCCOn` Poset-Axiom Helpers -/

theorem forcesCCCOn_posetFormula (hZF : M.IsZFModel) {P leP r θ leName : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset P leP ∅)
    (hθM : θ ∈ M) (hleNameM : leName ∈ M) (hr : r ∈ P)
    (hCCC : M.ForcesCCCOn P leP ∅ ∅ θ leName) :
    M.StFrcs P leP Empty.elim (posetFormula (0 : Fin 4) 1 2) r
      ![⟨ZFSet.checkName ∅ θ, hZF.stChckNam_mem hZF.isRudimentaryClosed.empty_mem hθM⟩,
        ⟨leName, hleNameM⟩,
        ⟨ZFSet.checkName ∅ ∅,
          hZF.stChckNam_mem hZF.isRudimentaryClosed.empty_mem hZF.isRudimentaryClosed.empty_mem⟩,
        ⟨ZFSet.checkName ∅ Ordinal.omega0.toZFSet,
          hZF.stChckNam_mem hZF.isRudimentaryClosed.empty_mem hZF.stOmg0_toZFSet_mem⟩] := by
  have hF := ((forcesCCCOn_iff hZF hZF.isRudimentaryClosed.empty_mem hθM hleNameM).mp hCCC).mono
    hP hr (hP.2.2.2.2 r hr)
  rw [cccFormula_def, stFrcs_inf_iff hP] at hF
  exact hF.1

theorem forcesCCCOn_refl (hZF : M.IsZFModel) {P leP r θ leName q : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset P leP ∅) (hθM : θ ∈ M) (hleNameM : leName ∈ M)
    (hr : r ∈ P) (hCCC : M.ForcesCCCOn P leP ∅ ∅ θ leName) (hq : q ∈ θ) :
    ZFSet.StFrcsMem P leP r (ZFSet.checkName ∅ (ZFSet.pair q q)) leName :=
  forces_posetFormula_refl hZF hP hZF.isRudimentaryClosed.empty_mem hθM _ rfl rfl
    (forcesCCCOn_posetFormula hZF hP hθM hleNameM hr hCCC) hq

theorem forcesCCCOn_trans (hZF : M.IsZFModel) {P leP r θ leName q₁ q₂ q₃ : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset P leP ∅) (hθM : θ ∈ M) (hleNameM : leName ∈ M)
    (hr : r ∈ P) (hCCC : M.ForcesCCCOn P leP ∅ ∅ θ leName)
    (hq₁ : q₁ ∈ θ) (hq₂ : q₂ ∈ θ) (hq₃ : q₃ ∈ θ)
    (h12 : ZFSet.StFrcsMem P leP r (ZFSet.checkName ∅ (ZFSet.pair q₁ q₂)) leName)
    (h23 : ZFSet.StFrcsMem P leP r (ZFSet.checkName ∅ (ZFSet.pair q₂ q₃)) leName) :
    ZFSet.StFrcsMem P leP r (ZFSet.checkName ∅ (ZFSet.pair q₁ q₃)) leName :=
  forces_posetFormula_trans hZF hP hZF.isRudimentaryClosed.empty_mem hθM _ rfl rfl
    (forcesCCCOn_posetFormula hZF hP hθM hleNameM hr hCCC) hq₁ hq₂ hq₃ h12 h23

theorem forcesCCCOn_top (hZF : M.IsZFModel) {P leP r θ leName q : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset P leP ∅) (hθM : θ ∈ M) (hleNameM : leName ∈ M)
    (hr : r ∈ P) (hCCC : M.ForcesCCCOn P leP ∅ ∅ θ leName) (hq : q ∈ θ) :
    ZFSet.StFrcsMem P leP r (ZFSet.checkName ∅ (ZFSet.pair q ∅)) leName :=
  forces_posetFormula_top hZF hP hZF.isRudimentaryClosed.empty_mem hθM _ rfl rfl rfl
    (forcesCCCOn_posetFormula hZF hP hθM hleNameM hr hCCC) hq

/-! ### 3. Finite-Support Iteration Poset `iterPoset` and Pointwise Order `iterLe` -/

/-- Finite-support stage-`α` iteration poset extracted from ambient pool `U` and prefix sequence
`g` assigning each `β ∈ α` to `((P_β, leP_β), (θ_β, leName_β))`. -/
def iterPoset (U α g : ZFSet.{u}) : ZFSet.{u} :=
  U.sep fun p ↦ ∀ β q, ZFSet.pair β q ∈ p →
    β ∈ α ∧ q ≠ ∅ ∧ ∃ Pβ lePβ θβ leNβ,
      ZFSet.pair β (ZFSet.pair (ZFSet.pair Pβ lePβ) (ZFSet.pair θβ leNβ)) ∈ g ∧ q ∈ θβ

theorem iterPoset_def (U α g : ZFSet.{u}) :
    iterPoset U α g = U.sep fun p ↦ ∀ β q, ZFSet.pair β q ∈ p →
      β ∈ α ∧ q ≠ ∅ ∧ ∃ Pβ lePβ θβ leNβ,
        ZFSet.pair β (ZFSet.pair (ZFSet.pair Pβ lePβ) (ZFSet.pair θβ leNβ)) ∈ g ∧ q ∈ θβ := rfl

theorem mem_iterPoset_iff {U α g p : ZFSet.{u}} :
    p ∈ iterPoset U α g ↔ p ∈ U ∧ ∀ β q, ZFSet.pair β q ∈ p →
      β ∈ α ∧ q ≠ ∅ ∧ ∃ Pβ lePβ θβ leNβ,
        ZFSet.pair β (ZFSet.pair (ZFSet.pair Pβ lePβ) (ZFSet.pair θβ leNβ)) ∈ g ∧ q ∈ θβ :=
  ZFSet.mem_sep

@[simp]
theorem empty_mem_iterPoset_iff {U α g : ZFSet.{u}} :
    (∅ : ZFSet.{u}) ∈ iterPoset U α g ↔ (∅ : ZFSet.{u}) ∈ U := by
  simp only [mem_iterPoset_iff, ZFSet.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]

/-- Pointwise forcing preorder on `P` determined by prefix sequence `g` on `α`. -/
noncomputable def iterLe (P α g : ZFSet.{u}) : ZFSet.{u} :=
  (P.prod P).sep fun z ↦
    ∃ p' p, z = ZFSet.pair p' p ∧
      ∀ β ∈ α, ∀ Pβ lePβ θβ leNβ q' q,
        ZFSet.pair β (ZFSet.pair (ZFSet.pair Pβ lePβ) (ZFSet.pair θβ leNβ)) ∈ g →
        (ZFSet.pair β q' ∈ p' ∨ (β ∉ p'.dom ∧ q' = ∅)) →
        (ZFSet.pair β q ∈ p ∨ (β ∉ p.dom ∧ q = ∅)) →
        ZFSet.StFrcsMem Pβ lePβ (ZFSet.funcRestrict p' β)
          (ZFSet.checkName ∅ (ZFSet.pair q' q)) leNβ

theorem iterLe_def (P α g : ZFSet.{u}) :
    iterLe P α g = (P.prod P).sep fun z ↦
      ∃ p' p, z = ZFSet.pair p' p ∧
        ∀ β ∈ α, ∀ Pβ lePβ θβ leNβ q' q,
          ZFSet.pair β (ZFSet.pair (ZFSet.pair Pβ lePβ) (ZFSet.pair θβ leNβ)) ∈ g →
          (ZFSet.pair β q' ∈ p' ∨ (β ∉ p'.dom ∧ q' = ∅)) →
          (ZFSet.pair β q ∈ p ∨ (β ∉ p.dom ∧ q = ∅)) →
          ZFSet.StFrcsMem Pβ lePβ (ZFSet.funcRestrict p' β)
            (ZFSet.checkName ∅ (ZFSet.pair q' q)) leNβ := rfl

theorem pair_mem_iterLe_iff {P α g p' p : ZFSet.{u}}
    (hp'pf : p'.IsPartialFunc) (hppf : p.IsPartialFunc) :
    ZFSet.pair p' p ∈ iterLe P α g ↔ p' ∈ P ∧ p ∈ P ∧
      ∀ β ∈ α, ∀ Pβ lePβ θβ leNβ,
        ZFSet.pair β (ZFSet.pair (ZFSet.pair Pβ lePβ) (ZFSet.pair θβ leNβ)) ∈ g →
        ZFSet.StFrcsMem Pβ lePβ (ZFSet.funcRestrict p' β)
          (ZFSet.checkName ∅ (ZFSet.pair (p'.coordVal β) (p.coordVal β))) leNβ := by
  rw [iterLe_def, ZFSet.mem_sep, ZFSet.pair_mem_prod]
  refine ⟨fun ⟨⟨hp', hp⟩, p₁, p₂, hEq, hall⟩ ↦ ?_, fun ⟨hp', hp, hall⟩ ↦ ?_⟩
  · obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    refine ⟨hp', hp, fun β hβ Pβ lePβ θβ leNβ hg ↦
      hall β hβ Pβ lePβ θβ leNβ (p'.coordVal β) (p.coordVal β) hg
        ((ZFSet.coordVal_eq_iff hp'pf).mp rfl) ((ZFSet.coordVal_eq_iff hppf).mp rfl)⟩
  · refine ⟨⟨hp', hp⟩, p', p, rfl, fun β hβ Pβ lePβ θβ leNβ q' q hg hq' hq ↦ ?_⟩
    rw [← (ZFSet.coordVal_eq_iff hp'pf).mpr hq', ← (ZFSet.coordVal_eq_iff hppf).mpr hq]
    exact hall β hβ Pβ lePβ θβ leNβ hg

theorem isDef_isCoordVal (hM : M.IsTransitiveClass) (h0M : (∅ : ZFSet.{u}) ∈ M) :
    M.StDef 3 (fun xs ↦ ZFSet.pair (xs 1).1 (xs 2).1 ∈ (xs 0).1 ∨
      ((xs 1).1 ∉ (xs 0).1.dom ∧ (xs 2).1 = ∅)) :=
  (((isDef_pairMem hM).relabel ![1, 2, 0]).or <|
    ((StDef.ex ((isDef_pairMem hM).relabel ![2, 0, 1])).not).and
      (StDef.of_const_eq 2 ⟨∅, h0M⟩)).congr fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Subtype.ext_iff, ZFSet.mem_dom_iff]
    refine or_congr_right (and_congr_left fun _ ↦ not_congr ?_)
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨⟨w, pair_right_mem hM (hM.mem_of_mem (xs 0).2 hw)⟩, hw⟩,
      fun ⟨w, hw⟩ ↦ ⟨w.1, hw⟩⟩

theorem isDef_stageEntry (hM : M.IsTransitiveClass) (hrud : M.IsRudimentaryClosed) :
    M.StDef 6 (fun xs ↦
      ZFSet.pair (xs 1).1
        (ZFSet.pair (ZFSet.pair (xs 2).1 (xs 3).1) (ZFSet.pair (xs 4).1 (xs 5).1)) ∈ (xs 0).1) :=
  (StDef.ex <| StDef.ex <| StDef.ex <|
    ((isDef_isPair hM).relabel ![5, 6, 2]).and <|
    ((isDef_isPair hM).relabel ![7, 8, 1]).and <|
    ((isDef_isPair hM).relabel ![2, 1, 0]).and <|
    ((isDef_pairMem hM).relabel ![4, 0, 3])).congr fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun h ↦ ⟨⟨_, hrud.pair_mem (xs 2).2 (xs 3).2⟩, ⟨_, hrud.pair_mem (xs 4).2 (xs 5).2⟩,
        ⟨_, hrud.pair_mem (hrud.pair_mem (xs 2).2 (xs 3).2) (hrud.pair_mem (xs 4).2 (xs 5).2)⟩,
        rfl, rfl, rfl, h⟩,
      fun ⟨s1, s2, e, h1, h2, he, hm⟩ ↦ by rwa [he, h1, h2] at hm⟩

theorem isDef_mem_iterPoset (hZF : M.IsZFModel) :
    M.StDef 4 (fun xs ↦ (xs 3).1 ∈ iterPoset (xs 0).1 (xs 1).1 (xs 2).1) := by
  have htr := hZF.isTransitiveClass
  have hrud := hZF.isRudimentaryClosed
  have h0M : (∅ : ZFSet.{u}) ∈ M := hrud.empty_mem
  refine ((StDef.of_mem 3 0).and <|
    StDef.all <| StDef.all <| ((isDef_pairMem htr).relabel ![1, 0, 5]).imp <|
      (StDef.of_mem 1 3).and <| ((StDef.of_const_eq 0 ⟨∅, h0M⟩).not).and <|
      StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
        ((isDef_stageEntry htr hrud).relabel ![8, 5, 3, 2, 1, 0]).and
          (StDef.of_mem 4 1)).congr fun xs ↦ ?_
  simp only [mem_iterPoset_iff, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Subtype.ext_iff]
  refine and_congr_right fun _ ↦ ⟨fun h β q hβq ↦ ?_, fun h β q hβq ↦ ?_⟩
  · obtain ⟨hβα, hq0, Pβ, lePβ, θβ, leNβ, hg, hqθ⟩ := h β.1 q.1 hβq
    have hentM := pair_right_mem htr (htr.mem_of_mem (xs 2).2 hg)
    exact ⟨hβα, hq0, ⟨Pβ, pair_left_mem htr (pair_left_mem htr hentM)⟩,
      ⟨lePβ, pair_right_mem htr (pair_left_mem htr hentM)⟩,
      ⟨θβ, pair_left_mem htr (pair_right_mem htr hentM)⟩,
      ⟨leNβ, pair_right_mem htr (pair_right_mem htr hentM)⟩, hg, hqθ⟩
  · obtain ⟨hβα, hq0, Pβ, lePβ, θβ, leNβ, hg, hqθ⟩ :=
      h ⟨β, pair_left_mem htr (htr.mem_of_mem (xs 3).2 hβq)⟩
        ⟨q, pair_right_mem htr (htr.mem_of_mem (xs 3).2 hβq)⟩ hβq
    exact ⟨hβα, hq0, Pβ.1, lePβ.1, θβ.1, leNβ.1, hg, hqθ⟩

theorem IsZFModel.iterPoset_mem (hZF : M.IsZFModel) {U α g : ZFSet.{u}}
    (hUM : U ∈ M) (hαM : α ∈ M) (hgM : g ∈ M) : iterPoset U α g ∈ M := by
  have hDef : M.StDef 1 (fun xs ↦ (xs 0).1 ∈ iterPoset U α g) :=
    (((isDef_mem_iterPoset hZF).fix ⟨U, hUM⟩).fix ⟨α, hαM⟩).fix ⟨g, hgM⟩
  have hEq : iterPoset U α g = U.sep fun p ↦ p ∈ iterPoset U α g :=
    ZFSet.ext fun p ↦ by
      rw [ZFSet.mem_sep]
      exact ⟨fun h ↦ ⟨(mem_iterPoset_iff.mp h).1, h⟩, fun h ↦ h.2⟩
  exact hEq ▸ hDef.sep_mem hZF.isTransitiveClass hZF.satisfiesComprehension hUM

theorem isDef_isIterPoset (hZF : M.IsZFModel) :
    M.StDef 4 (fun xs ↦ (xs 3).1 = iterPoset (xs 0).1 (xs 1).1 (xs 2).1) :=
  (StDef.all ((StDef.of_mem 0 4).iff ((isDef_mem_iterPoset hZF).relabel ![1, 2, 3, 0]))).congr
    fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨fun hEq z ↦ by rw [hEq], fun hall ↦ ZFSet.ext fun z ↦ ?_⟩
      exact ⟨fun hz ↦ (hall ⟨z, hZF.isTransitiveClass.mem_of_mem (xs 3).2 hz⟩).mp hz,
        fun hz ↦ (hall ⟨z, hZF.isTransitiveClass.mem_of_mem
          (hZF.iterPoset_mem (xs 0).2 (xs 1).2 (xs 2).2) hz⟩).mpr hz⟩

private lemma isDef_iterLeBody (hZF : M.IsZFModel) :
    M.StDef 7 (fun xs ↦
      ZFSet.StFrcsMem (xs 2).1 (xs 3).1 (ZFSet.funcRestrict (xs 0).1 (xs 1).1)
        (ZFSet.checkName ∅ (ZFSet.pair (xs 5).1 (xs 6).1)) (xs 4).1) := by
  have htr := hZF.isTransitiveClass
  have hrud := hZF.isRudimentaryClosed
  have h0M : (∅ : ZFSet.{u}) ∈ M := hrud.empty_mem
  refine (StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
    (StDef.of_const_eq 3 ⟨∅, h0M⟩).and <|
    ((isDef_isFuncRestrict htr).relabel ![4, 5, 2]).and <|
    ((isDef_isPair htr).relabel ![9, 10, 1]).and <|
    ((isDef_isCheckName hZF).relabel ![3, 1, 0]).and <|
    ((isDef_forcesMem hZF).relabel ![6, 7, 2, 0, 8])).congr fun xs ↦ ?_
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨fun hF ↦ ⟨⟨∅, h0M⟩, ⟨_, hZF.funcRestrict_mem (xs 0).2 (xs 1).2⟩,
      ⟨_, hrud.pair_mem (xs 5).2 (xs 6).2⟩,
      ⟨_, hZF.stChckNam_mem h0M (hrud.pair_mem (xs 5).2 (xs 6).2)⟩, rfl, rfl, rfl, rfl, hF⟩,
    fun ⟨e0, r, pr, c, he0, hr, hpr, hc, hF⟩ ↦ ?_⟩
  rw [hc, congrArg Subtype.val he0, hpr, hr] at hF
  exact hF

theorem isDef_mem_iterLe (hZF : M.IsZFModel) :
    M.StDef 4 (fun xs ↦ (xs 3).1 ∈ iterLe (xs 0).1 (xs 1).1 (xs 2).1) := by
  have htr := hZF.isTransitiveClass
  have hrud := hZF.isRudimentaryClosed
  have h0M : (∅ : ZFSet.{u}) ∈ M := hrud.empty_mem
  refine (StDef.ex <| StDef.ex <|
    ((isDef_isPair htr).relabel ![1, 0, 5]).and <|
    (StDef.of_mem 1 2).and <| (StDef.of_mem 0 2).and <|
    StDef.all <| StDef.all <| StDef.all <| StDef.all <| StDef.all <| StDef.all <| StDef.all <|
      (StDef.of_mem 6 10).imp <|
      ((isDef_stageEntry htr hrud).relabel ![11, 6, 5, 4, 3, 2]).imp <|
      ((isDef_isCoordVal htr h0M).relabel ![8, 6, 1]).imp <|
      ((isDef_isCoordVal htr h0M).relabel ![7, 6, 0]).imp <|
      ((isDef_iterLeBody hZF).relabel ![8, 6, 5, 4, 2, 1, 0])).congr fun xs ↦ ?_
  simp only [iterLe_def, ZFSet.mem_sep, ZFSet.mem_prod, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨fun ⟨⟨p', hp', p, hp, hEq⟩, p₁, p₂, hEq', hall⟩ ↦ ?_,
    fun ⟨p', p, hEq, hp', hp, hall⟩ ↦ ?_⟩
  · obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective (hEq.symm.trans hEq')
    exact ⟨⟨p', htr.mem_of_mem (xs 0).2 hp'⟩, ⟨p, htr.mem_of_mem (xs 0).2 hp⟩, hEq, hp', hp,
      fun β Pβ lePβ θβ leNβ q' q hβα hg hq' hq ↦
        hall β.1 hβα Pβ.1 lePβ.1 θβ.1 leNβ.1 q'.1 q.1 hg hq' hq⟩
  · refine ⟨⟨p'.1, hp', p.1, hp, hEq⟩, p'.1, p.1, hEq,
      fun β hβα Pβ lePβ θβ leNβ q' q hg hq' hq ↦ ?_⟩
    have hentM := pair_right_mem htr (htr.mem_of_mem (xs 2).2 hg)
    have hq'M : q' ∈ M := by
      rcases hq' with h1 | ⟨_, rfl⟩
      · exact pair_right_mem htr (htr.mem_of_mem p'.2 h1)
      · exact h0M
    have hqM : q ∈ M := by
      rcases hq with h1 | ⟨_, rfl⟩
      · exact pair_right_mem htr (htr.mem_of_mem p.2 h1)
      · exact h0M
    exact hall ⟨β, htr.mem_of_mem (xs 1).2 hβα⟩
      ⟨Pβ, pair_left_mem htr (pair_left_mem htr hentM)⟩
      ⟨lePβ, pair_right_mem htr (pair_left_mem htr hentM)⟩
      ⟨θβ, pair_left_mem htr (pair_right_mem htr hentM)⟩
      ⟨leNβ, pair_right_mem htr (pair_right_mem htr hentM)⟩
      ⟨q', hq'M⟩ ⟨q, hqM⟩ hβα hg hq' hq

theorem IsZFModel.iterLe_mem (hZF : M.IsZFModel) {P α g : ZFSet.{u}}
    (hPM : P ∈ M) (hαM : α ∈ M) (hgM : g ∈ M) : iterLe P α g ∈ M := by
  have hDef : M.StDef 1 (fun xs ↦ (xs 0).1 ∈ iterLe P α g) :=
    (((isDef_mem_iterLe hZF).fix ⟨P, hPM⟩).fix ⟨α, hαM⟩).fix ⟨g, hgM⟩
  have hEq : iterLe P α g = (P.prod P).sep fun z ↦ z ∈ iterLe P α g :=
    ZFSet.ext fun z ↦ by
      rw [ZFSet.mem_sep]
      exact ⟨fun h ↦ ⟨(ZFSet.mem_sep.mp (iterLe_def P α g ▸ h)).1, h⟩, fun h ↦ h.2⟩
  exact hEq ▸ hDef.sep_mem hZF.isTransitiveClass hZF.satisfiesComprehension
    (hZF.isRudimentaryClosed.prod_mem hPM hPM)

theorem isDef_isIterLe (hZF : M.IsZFModel) :
    M.StDef 4 (fun xs ↦ (xs 3).1 = iterLe (xs 0).1 (xs 1).1 (xs 2).1) :=
  (StDef.all ((StDef.of_mem 0 4).iff ((isDef_mem_iterLe hZF).relabel ![1, 2, 3, 0]))).congr
    fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨fun hEq z ↦ by rw [hEq], fun hall ↦ ZFSet.ext fun z ↦ ?_⟩
      exact ⟨fun hz ↦ (hall ⟨z, hZF.isTransitiveClass.mem_of_mem (xs 3).2 hz⟩).mp hz,
        fun hz ↦ (hall ⟨z, hZF.isTransitiveClass.mem_of_mem
          (hZF.iterLe_mem (xs 0).2 (xs 1).2 (xs 2).2) hz⟩).mpr hz⟩

/-! ### 4. Structural Algebra of Finite-Support Iterations -/

/-- Nested restriction of a partial function to a smaller ordinal `γ ≤ β`. -/
theorem funcRestrict_funcRestrict_ord {p : ZFSet.{u}} {γ β : Ordinal.{u}} (hγβ : γ ≤ β) :
    ZFSet.funcRestrict (ZFSet.funcRestrict p β.toZFSet) γ.toZFSet =
      ZFSet.funcRestrict p γ.toZFSet := ZFSet.ext fun z ↦ by
  simp only [ZFSet.mem_funcRestrict_iff]
  refine ⟨fun ⟨⟨hp, _⟩, a, ha, b, hEq⟩ ↦ ⟨hp, a, ha, b, hEq⟩, fun ⟨hp, a, ha, b, hEq⟩ ↦ ?_⟩
  obtain ⟨ξ, hξγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
  exact ⟨⟨hp, ξ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr (hξγ.trans_le hγβ), b, hEq⟩,
    ξ.toZFSet, ha, b, hEq⟩

/-- Restricting a finite partial function in `M.finPartialFuncsIn A B` stays in it. -/
theorem funcRestrict_mem_finPartialFuncsIn (hZF : M.IsZFModel) {A B p d : ZFSet.{u}}
    (hdM : d ∈ M) (hp : p ∈ M.finPartialFuncsIn A B) :
    ZFSet.funcRestrict p d ∈ M.finPartialFuncsIn A B := by
  obtain ⟨hsub, hpM, hpf, hfin⟩ := mem_finPartialFuncsIn_iff.mp hp
  refine mem_finPartialFuncsIn_iff.mpr ⟨fun z hz ↦ hsub (ZFSet.mem_funcRestrict_iff.mp hz).1,
    hZF.funcRestrict_mem hpM hdM, hpf.restrict, hZF.isModelFinite_mono
      (hZF.stDmMem (hZF.funcRestrict_mem hpM hdM)) (fun a ha ↦ ?_) hfin⟩
  obtain ⟨b, hb⟩ := ZFSet.mem_dom_iff.mp ha
  exact ZFSet.mem_dom_iff.mpr ⟨b, (ZFSet.pair_mem_funcRestrict_iff.mp hb).1⟩

/-- A partial function `p` with `p.dom ⊆ d` satisfies `funcRestrict p d = p`. -/
theorem funcRestrict_eq_self_of_dom_subset {p d : ZFSet.{u}} (hpf : p.IsPartialFunc)
    (hdom : p.dom ⊆ d) : ZFSet.funcRestrict p d = p := ZFSet.ext fun z ↦ by
  rw [ZFSet.mem_funcRestrict_iff]
  refine ⟨fun h ↦ h.1, fun hz ↦ ?_⟩
  obtain ⟨a, b, rfl⟩ := hpf.1 z hz
  exact ⟨hz, a, hdom (ZFSet.mem_dom_iff.mpr ⟨b, hz⟩), b, rfl⟩

/-- `∅ ∈ M.finPartialFuncsIn A B`. -/
theorem empty_mem_finPartialFuncsIn (hZF : M.IsZFModel) (A B : ZFSet.{u}) :
    (∅ : ZFSet.{u}) ∈ M.finPartialFuncsIn A B := by
  refine mem_finPartialFuncsIn_iff.mpr
    ⟨ZFSet.empty_subset _, hZF.isRudimentaryClosed.empty_mem, ZFSet.isPartialFunc_empty, ?_⟩
  have hdom : (∅ : ZFSet.{u}).dom = ∅ := ZFSet.ext fun a ↦
    ⟨fun ha ↦ let ⟨_, hb⟩ := ZFSet.mem_dom_iff.mp ha; (ZFSet.notMem_empty _ hb).elim,
     fun ha ↦ (ZFSet.notMem_empty _ ha).elim⟩
  rw [hdom]; exact hZF.isModelFinite_empty

/-- Union of two partial functions with disjoint domains in `finPartialFuncsIn A B`. -/
theorem union_mem_finPartialFuncsIn (hZF : M.IsZFModel) {A B p₁ p₂ : ZFSet.{u}}
    (h1 : p₁ ∈ M.finPartialFuncsIn A B) (h2 : p₂ ∈ M.finPartialFuncsIn A B)
    (hdisj : ∀ a, a ∈ p₁.dom → a ∉ p₂.dom) :
    p₁ ∪ p₂ ∈ M.finPartialFuncsIn A B := by
  obtain ⟨hsub1, hp1M, hpf1, hfin1⟩ := mem_finPartialFuncsIn_iff.mp h1
  obtain ⟨hsub2, hp2M, hpf2, hfin2⟩ := mem_finPartialFuncsIn_iff.mp h2
  refine mem_finPartialFuncsIn_iff.mpr ⟨fun z hz ↦ by
      rcases ZFSet.mem_union.mp hz with hz1 | hz2
      · exact hsub1 hz1
      · exact hsub2 hz2,
    hZF.isRudimentaryClosed.union_mem hp1M hp2M, ⟨fun z hz ↦ by
        rcases ZFSet.mem_union.mp hz with hz1 | hz2
        · exact hpf1.1 z hz1
        · exact hpf2.1 z hz2,
      fun a b₁ b₂ ha1 ha2 ↦ by
        rcases ZFSet.mem_union.mp ha1 with h1a | h2a <;>
          rcases ZFSet.mem_union.mp ha2 with h1b | h2b
        · exact hpf1.2 a b₁ b₂ h1a h1b
        · exact (hdisj a (ZFSet.mem_dom_iff.mpr ⟨b₁, h1a⟩)
            (ZFSet.mem_dom_iff.mpr ⟨b₂, h2b⟩)).elim
        · exact (hdisj a (ZFSet.mem_dom_iff.mpr ⟨b₂, h1b⟩)
            (ZFSet.mem_dom_iff.mpr ⟨b₁, h2a⟩)).elim
        · exact hpf2.2 a b₁ b₂ h2a h2b⟩, ?_⟩
  have hdom : (p₁ ∪ p₂).dom = p₁.dom ∪ p₂.dom := ZFSet.ext fun a ↦ by
    simp only [ZFSet.mem_dom_iff, ZFSet.mem_union]
    exact ⟨fun ⟨b, hb⟩ ↦ hb.imp (fun h ↦ ⟨b, h⟩) (fun h ↦ ⟨b, h⟩),
      fun h ↦ h.elim (fun ⟨b, hb⟩ ↦ ⟨b, .inl hb⟩) (fun ⟨b, hb⟩ ↦ ⟨b, .inr hb⟩)⟩
  rw [hdom]
  exact hZF.isModelFinite_union hfin1 hfin2

/-- An unbounded subset `W ⊆ (ω₁)^M` in `M` is not `M`-countable. -/
theorem not_isModelCountable_of_unbounded_modelOmegaOne (hM : M.IsZFCModel) {W : ZFSet.{u}}
    (hWM : W ∈ M) (hWsub : W ⊆ M.modelOmegaOne.toZFSet)
    (hunb : ∀ β ∈ M.modelOmegaOne.toZFSet, ∃ α ∈ W, β ∈ α) :
    ¬ M.IsModelCountable W := by
  rintro ⟨_, g, hgM, hgInj⟩
  have hZF := hM.isZFModel; have htr := hZF.isTransitiveClass
  have hrud := hZF.isRudimentaryClosed; have hcomp := hZF.satisfiesComprehension
  have hωM := hZF.stOmg0_toZFSet_mem
  have hω1Spec := hZF.modelOmegaOne_spec
  have hω1M := hω1Spec.2.1.1
  have h0M : (∅ : ZFSet.{u}) ∈ M := hrud.empty_mem
  have h0ω1 : (∅ : ZFSet.{u}) ∈ M.modelOmegaOne.toZFSet := by
    rw [← Ordinal.toZFSet_zero]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans hω1Spec.1)
  let h : ZFSet.{u} := (Ordinal.omega0.toZFSet.prod M.modelOmegaOne.toZFSet).sep fun z ↦
    ∃ n α : M, z = ZFSet.pair n.1 α.1 ∧
      (ZFSet.pair α.1 n.1 ∈ g ∨ ((¬ ∃ w : M, ZFSet.pair w.1 n.1 ∈ g) ∧ α.1 = ∅))
  have hhM : h ∈ M := by
    have hDef : M.StDef 1 (fun xs ↦ ∃ n α : M, (xs 0).1 = ZFSet.pair n.1 α.1 ∧
        (ZFSet.pair α.1 n.1 ∈ g ∨ ((¬ ∃ w : M, ZFSet.pair w.1 n.1 ∈ g) ∧ α.1 = ∅))) :=
      (StDef.ex <| StDef.ex <| ((isDef_isPair htr).relabel ![1, 0, 2]).and <|
        ((stDef_pairMem_const htr ⟨g, hgM⟩ 0 1).or <|
          ((StDef.ex (stDef_pairMem_const htr ⟨g, hgM⟩ 0 2)).not).and
            (StDef.of_const_eq 0 ⟨∅, h0M⟩))).congr fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Subtype.ext_iff]
    exact hDef.sep_mem htr hcomp (hrud.prod_mem hωM hω1M)
  have hhF : ZFSet.IsFunc Ordinal.omega0.toZFSet M.modelOmegaOne.toZFSet h := by
    refine ⟨ZFSet.sep_subset, fun n hn ↦ ?_⟩
    by_cases hex : ∃ w : M, ZFSet.pair w.1 n ∈ g
    · obtain ⟨w, hwn⟩ := hex
      have hwW := (ZFSet.pair_mem_prod.mp (hgInj.1.1 hwn)).1
      refine ⟨w.1, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hn, hWsub hwW⟩,
        ⟨n, htr.mem_of_mem hωM hn⟩, w, rfl, .inl hwn⟩, fun α hα ↦ ?_⟩
      obtain ⟨_, n', α', hEq, hbr⟩ := ZFSet.mem_sep.mp hα
      obtain ⟨hnEq, hαEq⟩ := ZFSet.pair_injective hEq
      rcases hbr with hαg | ⟨hno, _⟩
      · exact hαEq.trans (hgInj.2 α'.1 (ZFSet.pair_mem_prod.mp (hgInj.1.1 hαg)).1
          w.1 hwW n (hnEq ▸ hαg) hwn)
      · exact (hno ⟨w, hnEq.symm ▸ hwn⟩).elim
    · refine ⟨∅, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hn, h0ω1⟩,
        ⟨n, htr.mem_of_mem hωM hn⟩, ⟨∅, h0M⟩, rfl, .inr ⟨hex, rfl⟩⟩, fun α hα ↦ ?_⟩
      obtain ⟨_, n', α', hEq, hbr⟩ := ZFSet.mem_sep.mp hα
      obtain ⟨hnEq, hαEq⟩ := ZFSet.pair_injective hEq
      rcases hbr with hαg | ⟨_, h0⟩
      · exact (hex ⟨α', hnEq ▸ hαg⟩).elim
      · exact hαEq.trans h0
  obtain ⟨δ, hδω1, hbdd⟩ := hZF.bdd_of_isInnerModelRegularCardinal
    hM.stInnerModelRegCardinal_modelOmegaOneCard hω1Spec.1 hhM hhF
  obtain ⟨α, hαW, hδα⟩ := hunb δ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hδω1)
  obtain ⟨n, hαn, _⟩ := hgInj.1.2 α hαW
  have hnω := (ZFSet.pair_mem_prod.mp (hgInj.1.1 hαn)).2
  have hpairh : ZFSet.pair n α ∈ h := ZFSet.mem_sep.mpr
    ⟨ZFSet.pair_mem_prod.mpr ⟨hnω, hWsub hαW⟩,
      ⟨n, htr.mem_of_mem hωM hnω⟩, ⟨α, htr.mem_of_mem hWM hαW⟩, rfl, .inl hαn⟩
  obtain ⟨β, hβω1, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hWsub hαW)
  have hβδ : β < δ := Ordinal.toZFSet_mem_toZFSet_iff.mp (hbdd n hnω β.toZFSet hpairh)
  have hδβ : δ < β := Ordinal.toZFSet_mem_toZFSet_iff.mp hδα
  exact lt_asymm hβδ hδβ

/-- Any `M`-finite subset of a limit ordinal `δo.toZFSet` is contained in `β₀.toZFSet` for some
`β₀ < δo`. -/
theorem exists_lt_of_isModelFinite_subset_limit {δ Δ : ZFSet.{u}}
    {δo : Ordinal.{u}} (hlim : Order.IsSuccLimit δo) (hδeq : δ = δo.toZFSet)
    (hΔfin : M.IsModelFinite Δ) (hΔsub : Δ ⊆ δ) :
    ∃ β₀ < δo, Δ ⊆ β₀.toZFSet := by
  classical
  obtain ⟨_, m, hmω, f, _, hfBij⟩ := isModelFinite_iff.mp hΔfin
  obtain ⟨n₀, hn₀, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hmω
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hn₀
  let val : Fin n → Ordinal.{u} := fun k ↦
    let hk : ((k : ℕ) : Ordinal.{u}).toZFSet ∈ (n : Ordinal.{u}).toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr k.2)
    let hx := (Classical.choose_spec (hfBij.2.2 _ hk)).1
    Classical.choose (Ordinal.mem_toZFSet_iff.mp (hδeq ▸ hΔsub hx))
  let mOrd : Ordinal.{u} := Finset.univ.sup val
  have hmδ : mOrd < δo := by
    rw [Finset.sup_lt_iff hlim.bot_lt]
    intro k _
    exact (Classical.choose_spec (Ordinal.mem_toZFSet_iff.mp
      (hδeq ▸ hΔsub (Classical.choose_spec (hfBij.2.2 _
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr k.2)))).1))).1
  refine ⟨Order.succ mOrd, hlim.succ_lt hmδ, fun x hx ↦ ?_⟩
  obtain ⟨y, hxy, _⟩ := hfBij.1.2 x hx
  have hyn : y ∈ (n : Ordinal.{u}).toZFSet := (ZFSet.pair_mem_prod.mp (hfBij.1.1 hxy)).2
  obtain ⟨ko, hko, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hyn
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp (hko.trans (Ordinal.lt_omega0.mpr ⟨n, rfl⟩))
  let kf : Fin n := ⟨k, Nat.cast_lt.mp hko⟩
  have hkf : ((kf : ℕ) : Ordinal.{u}).toZFSet ∈ (n : Ordinal.{u}).toZFSet :=
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr kf.2)
  have hspec := Classical.choose_spec (hfBij.2.2 _ hkf)
  have hxEq : x = Classical.choose (hfBij.2.2 _ hkf) :=
    hfBij.2.1 x hx _ hspec.1 _ hxy hspec.2
  have hγspec := Classical.choose_spec (Ordinal.mem_toZFSet_iff.mp (hδeq ▸ hΔsub hspec.1))
  have hle : val kf ≤ mOrd := Finset.le_sup (Finset.mem_univ kf)
  rw [hxEq, ← hγspec.2]
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ_of_le hle)

end IteratedPoset

end ZFClass
