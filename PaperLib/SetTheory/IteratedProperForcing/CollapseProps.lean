module

public import PaperLib.SetTheory.IteratedProperForcing.ForcedCollapse

/-!
# Semantics and Properness of `forcedCollapseLe`

This module establishes the forcing evaluation, poset laws, forced properness, and collapse
injection properties of `forcedCollapseLe`:

- `forces_fColLe_truth_iff`, `nameVal_forcedCollapseLe_iff`, `forcesMem_forcedCollapseLe_iff`.
- `IsZFCModel.isNamePoset_forcedCollapseLe`.
- `IsZFCModel.isForcedProper_forcedCollapseLe`.
- `IsZFCModel.forcedCollapseLe_exists_injection`.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Ordinal

namespace ZFClass

/-! ### 3. Evaluation, Poset Laws, Forced Properness, and Collapse Injection -/

section CollapseSemantics

private lemma colSliceOrd_pos (om1 β : ZFSet.{u}) : (0 : Ordinal.{u}) < colSliceOrd om1 β := by
  have h8 : (0 : Ordinal.{u}) < (8 : Ordinal.{u}) := by
    rw [← Nat.cast_zero (R := Ordinal.{u}), ← Nat.cast_ofNat (R := Ordinal.{u})]
    exact Nat.cast_lt.mpr (by decide : 0 < 8)
  exact zero_le.trans_lt (lt_add_of_pos_right _ h8)

private lemma nameVal_empty_eq {G : Set ZFSet.{u}} : ZFSet.nameVal G ∅ = ∅ :=
  ZFSet.ext fun z ↦ by simp [ZFSet.mem_nameVal_iff]

private lemma empty_mem_colSlice {M : ZFClass.{u}} (hM : M.IsZFModel) {pSet om1 β : ZFSet.{u}} :
    (∅ : ZFSet.{u}) ∈ nameSlice M pSet (colSliceOrd om1 β) :=
  mem_nameSlice_iff.mpr
    ⟨hM.isRudimentaryClosed.empty_mem, 0, colSliceOrd_pos om1 β, ZFSet.empty_subset _⟩

private lemma nameVal_mem_rankSlice_of_mem_nameSlice {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet ∅)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet ∅ G)
    {α : Ordinal.{u}} (hαM : α.toZFSet ∈ M) {τ : ZFSet.{u}}
    (hτ : τ ∈ nameSlice M pSet α) :
    ZFSet.nameVal G τ ∈ rankSlice (M.genericExtension G) α := by
  rw [← nameVal_nameSlice_prod_singleton hM hP hpM hleM hG hαM]
  exact ZFSet.mem_nameVal_iff.mpr
    ⟨τ, ∅, hG.2.1, ZFSet.pair_mem_prod.mpr ⟨hτ, ZFSet.mem_singleton.mpr rfl⟩, rfl⟩

/-- Semantic evaluation of `fColLe` forced on `nameSlice M pSet (colSliceOrd om1 β)` in any
generic extension `M[G]`. -/
theorem forces_fColLe_truth_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet om1 β : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet ∅)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hom1M : om1 ∈ M) (hβM : β ∈ M)
    (hom1 : om1.IsOrdinal) (hβ : β.IsOrdinal)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet ∅ G)
    {τ₁ τ₂ : ZFSet.{u}}
    (hτ₁ : τ₁ ∈ nameSlice M pSet (colSliceOrd om1 β))
    (hτ₂ : τ₂ ∈ nameSlice M pSet (colSliceOrd om1 β)) :
    (∃ p ∈ G, PfaForces (setClass (nameSlice M pSet (colSliceOrd om1 β))) pSet leSet p fColLe
      ![ZFSet.checkName ∅ om1, ZFSet.checkName ∅ β, τ₁, τ₂] default) ↔
      colProj om1 β (ZFSet.nameVal G τ₂) ⊆ colProj om1 β (ZFSet.nameVal G τ₁) := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let K := nameSlice M pSet (colSliceOrd om1 β)
  have hμM : colSliceSet om1 β ∈ M := colSliceSet_mem_of_isOrdinal hM hom1 hβ hom1M hβM
  have hKM : K ∈ M := hM.nameSlice_mem hpM hμM
  have hKnameM : K.prod {(∅ : ZFSet.{u})} ∈ M :=
    hrud.prod_mem hKM (hrud.singleton_mem hrud.empty_mem)
  let v : Fin 5 → M :=
    ![⟨K.prod {∅}, hKnameM⟩,
      ⟨ZFSet.checkName ∅ om1, hM.pfa_check_mem hrud.empty_mem hom1M⟩,
      ⟨ZFSet.checkName ∅ β, hM.pfa_check_mem hrud.empty_mem hβM⟩,
      ⟨τ₁, htr.mem_of_mem hKM hτ₁⟩, ⟨τ₂, htr.mem_of_mem hKM hτ₂⟩]
  have hvEq : (fun i : Fin 5 ↦ (v i).1) =
      Matrix.vecCons (K.prod {∅})
        ![ZFSet.checkName ∅ om1, ZFSet.checkName ∅ β, τ₁, τ₂] := by
    funext i; fin_cases i <;> rfl
  have hForIff : (∃ p ∈ G, PfaForces (setClass K) pSet leSet p fColLe
      ![ZFSet.checkName ∅ om1, ZFSet.checkName ∅ β, τ₁, τ₂] default) ↔
      Formula.Realize (M := M.genericExtension G) (relativizeBounded fColLe)
        (fun i ↦ ⟨ZFSet.nameVal G (v i).1, ⟨(v i).1, (v i).2, rfl⟩⟩) := by
    rw [forces_formula_truth_iff hM hP hpM hleM hG v (relativizeBounded fColLe)]
    refine exists_congr fun p ↦ and_congr_right fun _ ↦ ?_
    rw [hvEq]
    exact forces_setClass_iff_relativize htr hP hKM fColLe
  rw [hForIff]
  let MG := M.genericExtension G
  have hMGzf := genericExtension_isZFModel hM hP hpM hleM hG
  have hMGtr := hMGzf.isTransitiveClass
  have hKval : ZFSet.nameVal G (K.prod {∅}) = rankSlice MG (colSliceOrd om1 β) :=
    nameVal_nameSlice_prod_singleton hM hP hpM hleM hG hμM
  have h8 : (0 : Ordinal.{u}) < (8 : Ordinal.{u}) := by
    rw [← Nat.cast_zero (R := Ordinal.{u}), ← Nat.cast_ofNat (R := Ordinal.{u})]
    exact Nat.cast_lt.mpr (by decide : 0 < 8)
  have hMaxLt : max om1.rank β.rank < colSliceOrd om1 β := lt_add_of_pos_right _ h8
  have hom1Lt : om1.rank < colSliceOrd om1 β := (le_max_left _ _).trans_lt hMaxLt
  have hβLt : β.rank < colSliceOrd om1 β := (le_max_right _ _).trans_lt hMaxLt
  have hom1R : om1 ∈ rankSlice MG (colSliceOrd om1 β) := mem_rankSlice_iff.mpr
    ⟨ZFSet.mem_vonNeumann.mpr hom1Lt, pfa_subset_genExt hM hrud.empty_mem hG hom1M⟩
  have hβR : β ∈ rankSlice MG (colSliceOrd om1 β) := mem_rankSlice_iff.mpr
    ⟨ZFSet.mem_vonNeumann.mpr hβLt, pfa_subset_genExt hM hrud.empty_mem hG hβM⟩
  have hτ₁R : ZFSet.nameVal G τ₁ ∈ rankSlice MG (colSliceOrd om1 β) :=
    nameVal_mem_rankSlice_of_mem_nameSlice hM hP hpM hleM hG hμM hτ₁
  have hτ₂R : ZFSet.nameVal G τ₂ ∈ rankSlice MG (colSliceOrd om1 β) :=
    nameVal_mem_rankSlice_of_mem_nameSlice hM hP hpM hleM hG hμM hτ₂
  let KMG : MG :=
    ⟨rankSlice MG (colSliceOrd om1 β), hKval ▸ ⟨K.prod {∅}, hKnameM, rfl⟩⟩
  let xs : Fin 4 → MG :=
    ![⟨om1, (mem_rankSlice_iff.mp hom1R).2⟩, ⟨β, (mem_rankSlice_iff.mp hβR).2⟩,
      ⟨ZFSet.nameVal G τ₁, ⟨τ₁, htr.mem_of_mem hKM hτ₁, rfl⟩⟩,
      ⟨ZFSet.nameVal G τ₂, ⟨τ₂, htr.mem_of_mem hKM hτ₂, rfl⟩⟩]
  have hxsK : ∀ i : Fin 4, (xs i).1 ∈ KMG.1 := fun i ↦ by
    fin_cases i
    · exact hom1R
    · exact hβR
    · exact hτ₁R
    · exact hτ₂R
  have hVecEq :
      (fun i : Fin 5 ↦ (⟨ZFSet.nameVal G (v i).1, ⟨(v i).1, (v i).2, rfl⟩⟩ : MG)) =
      Matrix.vecCons KMG xs := by
    funext i; fin_cases i
    · exact Subtype.ext hKval
    · exact Subtype.ext (ZFSet.nameVal_checkName hG.2.1 om1)
    · exact Subtype.ext (ZFSet.nameVal_checkName hG.2.1 β)
    · exact Subtype.ext rfl
    · exact Subtype.ext rfl
  rw [hVecEq]
  change (relativizeBounded fColLe).Realize (Matrix.vecCons KMG xs) default ↔ _
  rw [relativizeBounded_realize hMGtr KMG fColLe xs default hxsK (fun j ↦ Fin.elim0 j)]
  have hxsEq :
      (fun i : Fin 4 ↦ (⟨(xs i).1, hxsK i⟩ : setClass (rankSlice MG (colSliceOrd om1 β)))) =
      ![⟨om1, hom1R⟩, ⟨β, hβR⟩, ⟨ZFSet.nameVal G τ₁, hτ₁R⟩,
        ⟨ZFSet.nameVal G τ₂, hτ₂R⟩] := by
    funext i; fin_cases i <;> rfl
  rw [hxsEq]
  exact realize_fColLe (rankSlice_isTransitive hMGtr _) hom1R hβR hτ₁R hτ₂R

/-- Exact evaluation of `forcedCollapseLe` in any `M`-generic extension `M[G]`. -/
theorem nameVal_forcedCollapseLe_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet om1 β Q enum : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet ∅)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hom1M : om1 ∈ M) (hβM : β ∈ M)
    (hom1 : om1.IsOrdinal) (hβ : β.IsOrdinal)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet ∅ G) {w : ZFSet.{u}} :
    w ∈ ZFSet.nameVal G (forcedCollapseLe M pSet leSet om1 β Q enum) ↔
      ∃ a ∈ Q, ∃ b ∈ Q, w = ZFSet.pair a b ∧
        colProj om1 β (ZFSet.nameVal G
          (candApp (nameSlice M pSet (colSliceOrd om1 β)) enum b)) ⊆
        colProj om1 β (ZFSet.nameVal G
          (candApp (nameSlice M pSet (colSliceOrd om1 β)) enum a)) := by
  let K := nameSlice M pSet (colSliceOrd om1 β)
  have heK : (∅ : ZFSet.{u}) ∈ K := empty_mem_colSlice hM
  rw [ZFSet.mem_nameVal_iff]
  constructor
  · rintro ⟨σ, p, hpG, hmem, rfl⟩
    obtain ⟨a, ha, b, hb, _, _, hEq, hfor⟩ := mem_forcedCollapseLe_iff.mp hmem
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    rw [ZFSet.nameVal_checkName hG.2.1]
    refine ⟨a, ha, b, hb, rfl, (forces_fColLe_truth_iff hM hP hpM hleM hom1M hβM hom1 hβ hG
      (candApp_mem_of_empty_mem heK) (candApp_mem_of_empty_mem heK)).mp ⟨p, hpG, hfor⟩⟩
  · rintro ⟨a, ha, b, hb, rfl, hsub⟩
    obtain ⟨p, hpG, hfor⟩ := (forces_fColLe_truth_iff hM hP hpM hleM hom1M hβM hom1 hβ hG
      (candApp_mem_of_empty_mem heK) (candApp_mem_of_empty_mem heK)).mpr hsub
    exact ⟨ZFSet.checkName ∅ (ZFSet.pair a b), p, hpG,
      mem_forcedCollapseLe_iff.mpr ⟨a, ha, b, hb, p, hG.1 p hpG, rfl, hfor⟩,
      ZFSet.nameVal_checkName hG.2.1 _⟩

/-- Atomic `ForcesMem` into `forcedCollapseLe` is equivalent to forcing `fColLe` on `K`. -/
theorem forcesMem_forcedCollapseLe_iff {M : ZFClass.{u}}
    {pSet leSet om1 β Q enum a b p : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet ∅) (ha : a ∈ Q) (hb : b ∈ Q) (hp : p ∈ pSet) :
    ForcesMem pSet leSet p (ZFSet.checkName ∅ (ZFSet.pair a b))
      (forcedCollapseLe M pSet leSet om1 β Q enum) ↔
      PfaForces (setClass (nameSlice M pSet (colSliceOrd om1 β))) pSet leSet p fColLe
        ![ZFSet.checkName ∅ om1, ZFSet.checkName ∅ β,
          candApp (nameSlice M pSet (colSliceOrd om1 β)) enum a,
          candApp (nameSlice M pSet (colSliceOrd om1 β)) enum b] default := by
  let K := nameSlice M pSet (colSliceOrd om1 β)
  constructor
  · intro hfm
    refine forces_of_dense hP hp fun q hq hqp ↦ ?_
    obtain ⟨r, hr, hrq, σ, s, hσs, hs, hrs, hEq⟩ := hfm.2 q hq hqp
    obtain ⟨a', _, b', _, _, _, hpairEq, hforS⟩ := mem_forcedCollapseLe_iff.mp hσs
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hpairEq
    have hEqPair : ZFSet.pair a b = ZFSet.pair a' b' :=
      (forcesEq_checkName_iff hP hr).mp hEq
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEqPair
    exact ⟨r, hr, hrq, hforS.mono hP hr hrs⟩
  · intro hfor
    exact forcesMem_of_pair_mem hP hp hp (hP.2.2.1 p hp)
      (mem_forcedCollapseLe_iff.mpr ⟨a, ha, b, hb, p, hp, rfl, hfor⟩)

private def ColSliceCtx (C : ZFClass.{u})
    (pSet K' c1 c2 om1 β : ZFSet.{u}) : Prop :=
  om1.IsOrdinal ∧ β.IsOrdinal ∧
  ∃ e ∈ C, e = ∅ ∧
  ∃ u ∈ C, u = om1 ∪ β ∧
  ∃ μ ∈ C, μ = succIter 8 u ∧
  ∃ K ∈ C, HasNameSlice C pSet μ K ∧
  ∃ se ∈ C, se = {e, e} ∧ K' = K.prod se ∧
  HasCheckName C om1 c1 ∧ HasCheckName C β c2

private theorem uDef_colSliceCtx :
    UniformDef IsTransitiveClass.{u} 6
      (fun C xs ↦ ColSliceCtx C (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1 (xs 4).1 (xs 5).1) := by
  refine UniformDef.congr (fun C _ xs ↦ ?_) <|
    (uDef_isOrd.relabel ![4]).and <| (uDef_isOrd.relabel ![5]).and <|
    UniformDef.ex <| (uDef_isEmpty.relabel ![0]).and <|
    UniformDef.ex <| (uDef_isUnion.relabel ![6, 7, 0]).and <|
    UniformDef.ex <| ((uDef_succIter 8).relabel ![1, 0]).and <|
    UniformDef.ex <| (uDef_hasNameSlice.relabel ![4, 1, 0]).and <|
    UniformDef.ex <| (uDef_isUpair.relabel ![4, 4, 0]).and <|
    (uDef_isProd.relabel ![1, 0, 6]).and <|
    (uDef_hasCheckName.relabel ![9, 7]).and (uDef_hasCheckName.relabel ![10, 8])
  simp only [ColSliceCtx, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨e, heC, he, u, huC, hu, μ, hμC, hμ, K, hKC, hK, se, hseC, hse, hK', hc1, hc2⟩
    exact ⟨⟨e, heC⟩, he, ⟨u, huC⟩, hu, ⟨μ, hμC⟩, hμ, ⟨K, hKC⟩, hK,
      ⟨se, hseC⟩, hse, hK', hc1, hc2⟩
  · rintro ⟨e, he, u, hu, μ, hμ, K, hK, se, hse, hK', hc1, hc2⟩
    exact ⟨e.1, e.2, he, u.1, u.2, hu, μ.1, μ.2, hμ, K.1, K.2, hK,
      se.1, se.2, hse, hK', hc1, hc2⟩

private lemma colSliceCtx_unpack {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet K' c1 c2 om1 β : ZFSet.{u}} (hpM : pSet ∈ M) (hom1M : om1 ∈ M) (hβM : β ∈ M)
    (h : ColSliceCtx M pSet K' c1 c2 om1 β) :
    om1.IsOrdinal ∧ β.IsOrdinal ∧
      K' = (nameSlice M pSet (colSliceOrd om1 β)).prod {∅} ∧
      c1 = ZFSet.checkName ∅ om1 ∧ c2 = ZFSet.checkName ∅ β := by
  obtain ⟨hom1, hβ, e, _, rfl, u, _, rfl, μ, _, hμ, K, _, hK, se, _, rfl, hK', hc1, hc2⟩ := h
  have hμEq : μ = colSliceSet om1 β := hμ.trans (colSliceSet_eq_succIter hom1 hβ).symm
  subst hμEq
  have hKEq : K = nameSlice M pSet (colSliceOrd om1 β) :=
    (hasNameSlice_iff_eq hM hpM (colSliceSet_mem_of_isOrdinal hM hom1 hβ hom1M hβM)).mp hK
  have hc1Eq : c1 = ZFSet.checkName ∅ om1 := (hasCheckName_iff_eq hM hom1M).mp hc1
  have hc2Eq : c2 = ZFSet.checkName ∅ β := (hasCheckName_iff_eq hM hβM).mp hc2
  have hseEq : ({∅, ∅} : ZFSet.{u}) = {∅} := by ext z; simp
  exact ⟨hom1, hβ, by rw [hK', hKEq, hseEq], hc1Eq, hc2Eq⟩

private lemma colSliceCtx_mk {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet om1 β : ZFSet.{u}} (hpM : pSet ∈ M) (hom1M : om1 ∈ M) (hβM : β ∈ M)
    (hom1 : om1.IsOrdinal) (hβ : β.IsOrdinal) :
    ColSliceCtx M pSet ((nameSlice M pSet (colSliceOrd om1 β)).prod {∅})
      (ZFSet.checkName ∅ om1) (ZFSet.checkName ∅ β) om1 β := by
  let hrud := hM.isRudimentaryClosed
  have heM : (∅ : ZFSet.{u}) ∈ M := hrud.empty_mem
  have hμM : colSliceSet om1 β ∈ M := colSliceSet_mem_of_isOrdinal hM hom1 hβ hom1M hβM
  have hKM : nameSlice M pSet (colSliceOrd om1 β) ∈ M := hM.nameSlice_mem hpM hμM
  have hseEq : ({∅, ∅} : ZFSet.{u}) = {∅} := by ext z; simp
  exact ⟨hom1, hβ, ∅, heM, rfl, om1 ∪ β, hrud.union_mem hom1M hβM, rfl,
    colSliceSet om1 β, hμM, colSliceSet_eq_succIter hom1 hβ,
    nameSlice M pSet (colSliceOrd om1 β), hKM, (hasNameSlice_iff_eq hM hpM hμM).mpr rfl,
    {∅}, hrud.singleton_mem heM, hseEq.symm, rfl,
    (hasCheckName_iff_eq hM hom1M).mpr rfl, (hasCheckName_iff_eq hM hβM).mpr rfl⟩

/-- `forcedCollapseLe` unconditionally defines a valid `P`-name forcing poset `(Q, leDot, ∅)`
over any transitive `ZFC` model `M` whenever `∅ ∈ Q`, `om1.IsOrdinal`, `β.IsOrdinal`. -/
theorem IsZFCModel.isNamePoset_forcedCollapseLe {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet om1 β Q enum : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet ∅)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hom1M : om1 ∈ M) (hβM : β ∈ M)
    (hom1 : om1.IsOrdinal) (hβ : β.IsOrdinal) (heQ : (∅ : ZFSet.{u}) ∈ Q) :
    IsNamePoset pSet leSet Q (forcedCollapseLe M pSet leSet om1 β Q enum) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  let K := nameSlice M pSet (colSliceOrd om1 β)
  have heM : (∅ : ZFSet.{u}) ∈ M := hrud.empty_mem
  have heK : (∅ : ZFSet.{u}) ∈ K := empty_mem_colSlice hzf
  have hμM : colSliceSet om1 β ∈ M := colSliceSet_mem_of_isOrdinal hzf hom1 hβ hom1M hβM
  have hKM : K ∈ M := hzf.nameSlice_mem hpM hμM
  have hKnameM : K.prod {∅} ∈ M := hrud.prod_mem hKM (hrud.singleton_mem heM)
  have hc1M : ZFSet.checkName ∅ om1 ∈ M := hzf.pfa_check_mem heM hom1M
  have hc2M : ZFSet.checkName ∅ β ∈ M := hzf.pfa_check_mem heM hβM
  -- Helper: prove `PfaForces (setClass K) ... fColLe ![c1, c2, τ₁, τ₂]` via reflection.
  have hRefl1 : ∀ (τ₁ τ₂ : ZFSet.{u}) (hτ₁ : τ₁ ∈ K) (hτ₂ : τ₂ ∈ K)
      (hRel : ∀ (M₀ : ZFClass.{u}) (hM₀ : M₀.IsZFCModel) (pSet₀ leSet₀ : ZFSet.{u})
        (_hp₀M : pSet₀ ∈ M₀) (_hle₀M : leSet₀ ∈ M₀)
        (_hP₀ : ZFSet.IsZFForcingPoset pSet₀ leSet₀ ∅)
        (om1₀ β₀ τ₁₀ τ₂₀ : ZFSet.{u}),
        om1₀ ∈ M₀ → β₀ ∈ M₀ → om1₀.IsOrdinal → β₀.IsOrdinal →
        τ₁₀ ∈ nameSlice M₀ pSet₀ (colSliceOrd om1₀ β₀) →
        τ₂₀ ∈ nameSlice M₀ pSet₀ (colSliceOrd om1₀ β₀) →
        (τ₁ = τ₂ → τ₁₀ = τ₂₀) → (τ₂ = ∅ → τ₂₀ = ∅) →
        ∀ G₀ : Set ZFSet.{u}, M₀.IsGenericFilter pSet₀ leSet₀ ∅ G₀ →
          colProj om1₀ β₀ (ZFSet.nameVal G₀ τ₂₀) ⊆
            colProj om1₀ β₀ (ZFSet.nameVal G₀ τ₁₀)),
      PfaForces (setClass K) pSet leSet ∅ fColLe
        ![ZFSet.checkName ∅ om1, ZFSet.checkName ∅ β, τ₁, τ₂] default := by
    intro τ₁ τ₂ hτ₁ hτ₂ hRel
    rw [forces_setClass_iff_relativize htr hP hKM fColLe]
    let v : Fin 5 → M :=
      ![⟨K.prod {∅}, hKnameM⟩, ⟨ZFSet.checkName ∅ om1, hc1M⟩,
        ⟨ZFSet.checkName ∅ β, hc2M⟩,
        ⟨τ₁, htr.mem_of_mem hKM hτ₁⟩, ⟨τ₂, htr.mem_of_mem hKM hτ₂⟩]
    let w : Fin 2 → M := ![⟨om1, hom1M⟩, ⟨β, hβM⟩]
    have hMemK : UniformDef IsTransitiveClass.{u} 4
        (fun C xs ↦
          ∃ K ∈ C, ∃ se ∈ C, (xs 0).1 = K.prod se ∧ (xs 1).1 ∈ K ∧ (xs 2).1 ∈ K) :=
      UniformDef.congr (fun _ _ xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨fun ⟨K, hKC, se, hseC, h⟩ ↦ ⟨⟨K, hKC⟩, ⟨se, hseC⟩, h⟩,
          fun ⟨K, se, h⟩ ↦ ⟨K.1, K.2, se.1, se.2, h⟩⟩) <|
        UniformDef.ex <| UniformDef.ex <|
          (uDef_isProd.relabel ![1, 0, 2]).and <|
          (UniformDef.of_mem 3 1).and (UniformDef.of_mem 4 1)
    let R : ∀ C : ZFClass.{u}, (Fin (3 + (5 + 2)) → C) → Prop := fun C xs ↦
      ColSliceCtx C (xs 0).1 (xs 3).1 (xs 4).1 (xs 5).1 (xs 8).1 (xs 9).1 ∧
      (∃ K ∈ C, ∃ se ∈ C, (xs 3).1 = K.prod se ∧ (xs 6).1 ∈ K ∧ (xs 7).1 ∈ K) ∧
      (τ₁ = τ₂ → (xs 6).1 = (xs 7).1) ∧ (τ₂ = ∅ → (xs 7).1 = ∅)
    have hRdef : UniformDef IsZFCModel.{u} (3 + (5 + 2)) R := by
      have h1 : UniformDef IsZFCModel.{u} (3 + (5 + 2))
          (fun C xs ↦ ColSliceCtx C (xs 0).1 (xs 3).1 (xs 4).1 (xs 5).1 (xs 8).1 (xs 9).1) :=
        (uDef_colSliceCtx.mono fun _ h ↦ h.isZFModel.isTransitiveClass).relabel
          ![0, 3, 4, 5, 8, 9]
      have h2 : UniformDef IsZFCModel.{u} (3 + (5 + 2))
          (fun C xs ↦ ∃ K ∈ C, ∃ se ∈ C,
            (xs 3).1 = K.prod se ∧ (xs 6).1 ∈ K ∧ (xs 7).1 ∈ K) :=
        (hMemK.mono fun _ h ↦ h.isZFModel.isTransitiveClass).relabel ![3, 6, 7, 0]
      have h3 : UniformDef IsZFCModel.{u} (3 + (5 + 2))
          (fun _ xs ↦ τ₁ = τ₂ → (xs 6).1 = (xs 7).1) := by
        by_cases h : τ₁ = τ₂
        · exact UniformDef.congr (fun _ _ xs ↦ by simp [h, Subtype.ext_iff])
            (UniformDef.of_eq 6 7)
        · exact UniformDef.congr (fun _ _ _ ↦ by simp [h])
            (UniformDef.of_eq (C := IsZFCModel.{u}) (n := 10) 0 0)
      have h4 : UniformDef IsZFCModel.{u} (3 + (5 + 2))
          (fun _ xs ↦ τ₂ = ∅ → (xs 7).1 = ∅) := by
        by_cases h : τ₂ = ∅
        · exact UniformDef.congr (fun _ _ xs ↦ by simp [h])
            ((uDef_isEmpty.mono fun _ hC ↦ hC.isZFModel.isTransitiveClass).relabel ![7])
        · exact UniformDef.congr (fun _ _ _ ↦ by simp [h])
            (UniformDef.of_eq (C := IsZFCModel.{u}) (n := 10) 0 0)
      exact h1.and (h2.and (h3.and h4))
    have hRM :
        R M (Fin.append ![⟨pSet, hpM⟩, ⟨leSet, hleM⟩, ⟨∅, heM⟩] (Fin.append v w)) :=
      ⟨colSliceCtx_mk hzf hpM hom1M hβM hom1 hβ,
        ⟨K, hKM, {∅}, hrud.singleton_mem heM, rfl, hτ₁, hτ₂⟩,
        fun h ↦ h, fun h ↦ h⟩
    have hvFun : (fun i : Fin 5 ↦ (v i).1) =
        Matrix.vecCons (K.prod {∅})
          ![ZFSet.checkName ∅ om1, ZFSet.checkName ∅ β, τ₁, τ₂] := by
      funext i; fin_cases i <;> rfl
    rw [← hvFun]
    refine hM.forces_of_countable_reflection (relativizeBounded fColLe) hRdef hP hpM hleM hP.1
      v w hRM fun M₀ _ hM₀ pSet₀ leSet₀ p₀' hp₀M hle₀M hP₀ _
        v₀ w₀ hR₀ G₀ _ hG₀ ↦ ?_
    obtain ⟨hCtx₀, ⟨K₀, _, se₀, hse₀C, hK'₀, hτ₁K₀, hτ₂K₀⟩,
      hEq12, hEq20⟩ := hR₀
    obtain ⟨hom1₀, hβ₀, hK'eq, hc1₀, hc2₀⟩ :=
      colSliceCtx_unpack hM₀.isZFModel hp₀M (w₀ 0).2 (w₀ 1).2 hCtx₀
    have hK₀eq : K₀ = nameSlice M₀ pSet₀ (colSliceOrd (w₀ 0).1 (w₀ 1).1) := by
      have hprodEq : K₀.prod se₀ =
          (nameSlice M₀ pSet₀ (colSliceOrd (w₀ 0).1 (w₀ 1).1)).prod {∅} :=
        hK'₀.symm.trans hK'eq
      have hne : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
      have hseNe : ∃ s, s ∈ se₀ := by
        have hmem : ZFSet.pair ∅ ∅ ∈ K₀.prod se₀ :=
          hprodEq ▸ ZFSet.pair_mem_prod.mpr ⟨empty_mem_colSlice hM₀.isZFModel, hne⟩
        exact ⟨∅, (ZFSet.pair_mem_prod.mp hmem).2⟩
      obtain ⟨s, hs⟩ := hseNe
      ext x
      constructor
      · intro hx
        exact (ZFSet.pair_mem_prod.mp (hprodEq ▸ ZFSet.pair_mem_prod.mpr ⟨hx, hs⟩)).1
      · intro hx
        exact (ZFSet.pair_mem_prod.mp (hprodEq.symm ▸ ZFSet.pair_mem_prod.mpr ⟨hx, hne⟩)).1
    rw [hK₀eq] at hτ₁K₀ hτ₂K₀
    have hSub := hRel M₀ hM₀ pSet₀ leSet₀ hp₀M hle₀M hP₀
      (w₀ 0).1 (w₀ 1).1 (v₀ 3).1 (v₀ 4).1 (w₀ 0).2 (w₀ 1).2
      hom1₀ hβ₀ hτ₁K₀ hτ₂K₀ hEq12 hEq20 G₀ hG₀
    obtain ⟨p, hpG₀, hfor⟩ := (forces_fColLe_truth_iff hM₀.isZFModel hP₀ hp₀M hle₀M
      (w₀ 0).2 (w₀ 1).2 hom1₀ hβ₀ hG₀ hτ₁K₀ hτ₂K₀).mpr hSub
    have hforRel := (forces_setClass_iff_relativize hM₀.isZFModel.isTransitiveClass hP₀
      (hM₀.isZFModel.nameSlice_mem hp₀M
        (colSliceSet_mem_of_isOrdinal hM₀.isZFModel hom1₀ hβ₀ (w₀ 0).2 (w₀ 1).2))
      fColLe).mp hfor
    have hv₀Eq : (fun i : Fin 5 ↦ (v₀ i).1) = Matrix.vecCons
        ((nameSlice M₀ pSet₀ (colSliceOrd (w₀ 0).1 (w₀ 1).1)).prod {∅})
        ![ZFSet.checkName ∅ (w₀ 0).1, ZFSet.checkName ∅ (w₀ 1).1,
          (v₀ 3).1, (v₀ 4).1] := by
      funext i; fin_cases i
      · exact hK'eq
      · exact hc1₀
      · exact hc2₀
      · rfl
      · rfl
    exact (forces_formula_truth_iff hM₀.isZFModel hP₀ hp₀M hle₀M hG₀ v₀
      (relativizeBounded fColLe)).mpr ⟨p, hpG₀, hv₀Eq ▸ hforRel⟩
  refine ⟨heQ, fun z hz ↦ by
      obtain ⟨a, ha, b, hb, p, hp, hzEq, _⟩ := mem_forcedCollapseLe_iff.mp hz
      exact ⟨a, ha, b, hb, p, hp, hzEq⟩,
    fun a ha ↦ (forcesMem_forcedCollapseLe_iff hP ha ha hP.1).mpr
      (hRefl1 _ _ (candApp_mem_of_empty_mem heK) (candApp_mem_of_empty_mem heK)
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h12 _ _ _ ↦ by rw [h12 rfl]),
    fun a ha ↦ (forcesMem_forcedCollapseLe_iff hP ha heQ hP.1).mpr
      (by
        rw [candApp_empty]
        exact hRefl1 _ ∅ (candApp_mem_of_empty_mem heK) heK
          fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h20 _ _ ↦ by
            rw [h20 rfl, nameVal_empty_eq, colProj_empty]; exact ZFSet.empty_subset _),
    fun a ha b hb d hd p hp hab hbd ↦ ?_⟩
  have hfab := (forcesMem_forcedCollapseLe_iff hP ha hb hp).mp hab
  have hfbd := (forcesMem_forcedCollapseLe_iff hP hb hd hp).mp hbd
  refine (forcesMem_forcedCollapseLe_iff hP ha hd hp).mpr ?_
  rw [forces_setClass_iff_relativize htr hP hKM fColLe]
  let ta := candApp K enum a; let tb := candApp K enum b; let td := candApp K enum d
  have htaK : ta ∈ K := candApp_mem_of_empty_mem heK
  have htbK : tb ∈ K := candApp_mem_of_empty_mem heK
  have htdK : td ∈ K := candApp_mem_of_empty_mem heK
  let v : Fin 5 → M :=
    ![⟨K.prod {∅}, hKnameM⟩, ⟨ZFSet.checkName ∅ om1, hc1M⟩,
      ⟨ZFSet.checkName ∅ β, hc2M⟩,
      ⟨ta, htr.mem_of_mem hKM htaK⟩, ⟨td, htr.mem_of_mem hKM htdK⟩]
  let w : Fin 4 → M :=
    ![⟨om1, hom1M⟩, ⟨β, hβM⟩, ⟨K, hKM⟩, ⟨tb, htr.mem_of_mem hKM htbK⟩]
  -- Args `0=pSet, 1=leSet, 2=p, 3=K', 4=c1, 5=c2, 6=ta, 7=td, 8=om1, 9=β, 10=K, 11=tb`.
  let R : ∀ C : ZFClass.{u}, (Fin (3 + (5 + 4)) → C) → Prop := fun C xs ↦
    ColSliceCtx C (xs 0).1 (xs 3).1 (xs 4).1 (xs 5).1 (xs 8).1 (xs 9).1 ∧
    (∃ e ∈ C, e = ∅ ∧ ∃ se ∈ C, se = {e, e} ∧ (xs 3).1 = (xs 10).1.prod se) ∧
    (xs 6).1 ∈ (xs 10).1 ∧ (xs 7).1 ∈ (xs 10).1 ∧ (xs 11).1 ∈ (xs 10).1 ∧
    ClassForces C (xs 10).1 (xs 0).1 (xs 1).1 (xs 2).1 fColLe
      ![(xs 4).1, (xs 5).1, (xs 6).1, (xs 11).1] default ∧
    ClassForces C (xs 10).1 (xs 0).1 (xs 1).1 (xs 2).1 fColLe
      ![(xs 4).1, (xs 5).1, (xs 11).1, (xs 7).1] default
  have hRdef : UniformDef IsZFCModel.{u} (3 + (5 + 4)) R := by
    have hKprod : UniformDef IsTransitiveClass.{u} 2
        (fun C ys ↦
          ∃ e ∈ C, e = ∅ ∧ ∃ se ∈ C, se = {e, e} ∧ (ys 0).1 = (ys 1).1.prod se) :=
      UniformDef.congr (fun _ _ ys ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨fun ⟨e, heC, he, se, hseC, hse, hEq⟩ ↦
            ⟨⟨e, heC⟩, he, ⟨se, hseC⟩, hse, hEq⟩,
          fun ⟨e, he, se, hse, hEq⟩ ↦ ⟨e.1, e.2, he, se.1, se.2, hse, hEq⟩⟩) <|
        UniformDef.ex <| (uDef_isEmpty.relabel ![0]).and <|
        UniformDef.ex <| (uDef_isUpair.relabel ![1, 1, 0]).and (uDef_isProd.relabel ![3, 0, 2])
    have hCF1 : UniformDef IsZFCModel.{u} (3 + (5 + 4))
        (fun C xs ↦ ClassForces C (xs 10).1 (xs 0).1 (xs 1).1 (xs 2).1 fColLe
          ![(xs 4).1, (xs 5).1, (xs 6).1, (xs 11).1] default) :=
      (uDef_classForces_fColLe.mono fun _ h ↦ h.isZFModel.isTransitiveClass).relabel
        ![10, 0, 1, 2, 4, 5, 6, 11]
    have hCF2 : UniformDef IsZFCModel.{u} (3 + (5 + 4))
        (fun C xs ↦ ClassForces C (xs 10).1 (xs 0).1 (xs 1).1 (xs 2).1 fColLe
          ![(xs 4).1, (xs 5).1, (xs 11).1, (xs 7).1] default) :=
      (uDef_classForces_fColLe.mono fun _ h ↦ h.isZFModel.isTransitiveClass).relabel
        ![10, 0, 1, 2, 4, 5, 11, 7]
    exact ((uDef_colSliceCtx.mono fun _ h ↦ h.isZFModel.isTransitiveClass).relabel
        ![0, 3, 4, 5, 8, 9]).and <|
      ((hKprod.mono fun _ h ↦ h.isZFModel.isTransitiveClass).relabel ![3, 10]).and <|
      (UniformDef.of_mem 6 10).and <| (UniformDef.of_mem 7 10).and <|
      (UniformDef.of_mem 11 10).and <| hCF1.and hCF2
  have hCFM : ∀ τ₁ τ₂, τ₁ ∈ K → τ₂ ∈ K →
      (ClassForces M K pSet leSet p fColLe
        ![ZFSet.checkName ∅ om1, ZFSet.checkName ∅ β, τ₁, τ₂] default ↔
      PfaForces (setClass K) pSet leSet p fColLe
        ![ZFSet.checkName ∅ om1, ZFSet.checkName ∅ β, τ₁, τ₂] default) :=
    fun τ₁ τ₂ h1 h2 ↦
    classForces_iff_forces fColLe (S := {z | z ∈ M})
      (fun τ hτ ↦ htr.mem_of_mem hKM hτ)
      (fun _ _ _ hσ hτ ↦ hasForcesEq_iff_forcesEq hzf hpM hleM hσ hτ)
      (fun _ _ _ hσ hτ ↦ hasForcesMem_iff_forcesMem hzf hpM hleM hσ hτ)
      (fun i ↦ by fin_cases i <;> [exact hc1M; exact hc2M; exact htr.mem_of_mem hKM h1;
        exact htr.mem_of_mem hKM h2])
      (fun j ↦ Fin.elim0 j)
  have hseEq : ({∅, ∅} : ZFSet.{u}) = {∅} := by ext z; simp
  have hRM : R M (Fin.append ![⟨pSet, hpM⟩, ⟨leSet, hleM⟩, ⟨p, htr.mem_of_mem hpM hp⟩]
      (Fin.append v w)) :=
    ⟨colSliceCtx_mk hzf hpM hom1M hβM hom1 hβ,
      ⟨∅, heM, rfl, {∅}, hrud.singleton_mem heM, hseEq.symm, rfl⟩,
      htaK, htdK, htbK, (hCFM ta tb htaK htbK).mpr hfab, (hCFM tb td htbK htdK).mpr hfbd⟩
  have hvFun : (fun i : Fin 5 ↦ (v i).1) =
      Matrix.vecCons (K.prod {∅}) ![ZFSet.checkName ∅ om1, ZFSet.checkName ∅ β, ta, td] := by
    funext i; fin_cases i <;> rfl
  rw [← hvFun]
  refine hM.forces_of_countable_reflection (relativizeBounded fColLe) hRdef hP hpM hleM hp v w hRM
    fun M₀ _ hM₀ pSet₀ leSet₀ p₀' hp₀M hle₀M hP₀ _
      v₀ w₀ hR₀ G₀ hp₀'G₀ hG₀ ↦ ?_
  obtain ⟨hCtx₀, ⟨e₀, _, rfl, se₀, _, rfl, hK'₀⟩,
    hta₀K, htd₀K, htb₀K, hCF1₀, hCF2₀⟩ := hR₀
  obtain ⟨hom1₀, hβ₀, hK'eq, hc1₀, hc2₀⟩ :=
    colSliceCtx_unpack hM₀.isZFModel hp₀M (w₀ 0).2 (w₀ 1).2 hCtx₀
  have hK₀eq : (w₀ 2).1 = nameSlice M₀ pSet₀ (colSliceOrd (w₀ 0).1 (w₀ 1).1) := by
    have hprodEq : (w₀ 2).1.prod {∅} =
        (nameSlice M₀ pSet₀ (colSliceOrd (w₀ 0).1 (w₀ 1).1)).prod {∅} := by
      rw [hseEq] at hK'₀
      exact hK'₀.symm.trans hK'eq
    have hne : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
    ext x
    constructor
    · intro hx
      exact (ZFSet.pair_mem_prod.mp (hprodEq ▸ ZFSet.pair_mem_prod.mpr ⟨hx, hne⟩)).1
    · intro hx
      exact (ZFSet.pair_mem_prod.mp (hprodEq.symm ▸ ZFSet.pair_mem_prod.mpr ⟨hx, hne⟩)).1
  change (v₀ 3).1 ∈ (w₀ 2).1 at hta₀K
  change (v₀ 4).1 ∈ (w₀ 2).1 at htd₀K
  change (w₀ 3).1 ∈ (w₀ 2).1 at htb₀K
  change ClassForces M₀ (w₀ 2).1 pSet₀ leSet₀ p₀' fColLe
    ![(v₀ 1).1, (v₀ 2).1, (v₀ 3).1, (w₀ 3).1] default at hCF1₀
  change ClassForces M₀ (w₀ 2).1 pSet₀ leSet₀ p₀' fColLe
    ![(v₀ 1).1, (v₀ 2).1, (w₀ 3).1, (v₀ 4).1] default at hCF2₀
  change (v₀ 1).1 = ZFSet.checkName ∅ (w₀ 0).1 at hc1₀
  change (v₀ 2).1 = ZFSet.checkName ∅ (w₀ 1).1 at hc2₀
  rw [hK₀eq] at hta₀K htd₀K htb₀K hCF1₀ hCF2₀
  rw [hc1₀, hc2₀] at hCF1₀ hCF2₀
  let hzf₀ := hM₀.isZFModel; let htr₀ := hzf₀.isTransitiveClass
  have hK₀M : nameSlice M₀ pSet₀ (colSliceOrd (w₀ 0).1 (w₀ 1).1) ∈ M₀ :=
    hzf₀.nameSlice_mem hp₀M
      (colSliceSet_mem_of_isOrdinal hzf₀ hom1₀ hβ₀ (w₀ 0).2 (w₀ 1).2)
  have hFor1₀ : PfaForces (setClass (nameSlice M₀ pSet₀ (colSliceOrd (w₀ 0).1 (w₀ 1).1)))
      pSet₀ leSet₀ p₀' fColLe
      ![ZFSet.checkName ∅ (w₀ 0).1, ZFSet.checkName ∅ (w₀ 1).1, (v₀ 3).1, (w₀ 3).1]
      default :=
    (classForces_iff_forces fColLe (S := {z | z ∈ M₀})
      (fun τ hτ ↦ htr₀.mem_of_mem hK₀M hτ)
      (fun _ _ _ hσ hτ ↦ hasForcesEq_iff_forcesEq hzf₀ hp₀M hle₀M hσ hτ)
      (fun _ _ _ hσ hτ ↦ hasForcesMem_iff_forcesMem hzf₀ hp₀M hle₀M hσ hτ)
      (fun i ↦ by fin_cases i <;> [exact hc1₀ ▸ (v₀ 1).2; exact hc2₀ ▸ (v₀ 2).2;
        exact (v₀ 3).2; exact (w₀ 3).2]) (fun j ↦ Fin.elim0 j)).mp hCF1₀
  have hFor2₀ : PfaForces (setClass (nameSlice M₀ pSet₀ (colSliceOrd (w₀ 0).1 (w₀ 1).1)))
      pSet₀ leSet₀ p₀' fColLe
      ![ZFSet.checkName ∅ (w₀ 0).1, ZFSet.checkName ∅ (w₀ 1).1, (w₀ 3).1, (v₀ 4).1]
      default :=
    (classForces_iff_forces fColLe (S := {z | z ∈ M₀})
      (fun τ hτ ↦ htr₀.mem_of_mem hK₀M hτ)
      (fun _ _ _ hσ hτ ↦ hasForcesEq_iff_forcesEq hzf₀ hp₀M hle₀M hσ hτ)
      (fun _ _ _ hσ hτ ↦ hasForcesMem_iff_forcesMem hzf₀ hp₀M hle₀M hσ hτ)
      (fun i ↦ by fin_cases i <;> [exact hc1₀ ▸ (v₀ 1).2; exact hc2₀ ▸ (v₀ 2).2;
        exact (w₀ 3).2; exact (v₀ 4).2]) (fun j ↦ Fin.elim0 j)).mp hCF2₀
  have hSub1 := (forces_fColLe_truth_iff hzf₀ hP₀ hp₀M hle₀M (w₀ 0).2 (w₀ 1).2
    hom1₀ hβ₀ hG₀ hta₀K htb₀K).mp ⟨p₀', hp₀'G₀, hFor1₀⟩
  have hSub2 := (forces_fColLe_truth_iff hzf₀ hP₀ hp₀M hle₀M (w₀ 0).2 (w₀ 1).2
    hom1₀ hβ₀ hG₀ htb₀K htd₀K).mp ⟨p₀', hp₀'G₀, hFor2₀⟩
  obtain ⟨r, hrG₀, hFor13⟩ := (forces_fColLe_truth_iff hzf₀ hP₀ hp₀M hle₀M
    (w₀ 0).2 (w₀ 1).2 hom1₀ hβ₀ hG₀ hta₀K htd₀K).mpr (hSub2.trans hSub1)
  have hFor13Rel := (forces_setClass_iff_relativize htr₀ hP₀ hK₀M fColLe).mp hFor13
  have hv₀Eq : (fun i : Fin 5 ↦ (v₀ i).1) = Matrix.vecCons
      ((nameSlice M₀ pSet₀ (colSliceOrd (w₀ 0).1 (w₀ 1).1)).prod {∅})
      ![ZFSet.checkName ∅ (w₀ 0).1, ZFSet.checkName ∅ (w₀ 1).1,
        (v₀ 3).1, (v₀ 4).1] := by
    funext i; fin_cases i
    · exact hK'eq
    · exact hc1₀
    · exact hc2₀
    · rfl
    · rfl
  exact (forces_formula_truth_iff hzf₀ hP₀ hp₀M hle₀M hG₀ v₀
    (relativizeBounded fColLe)).mpr ⟨r, hrG₀, hv₀Eq ▸ hFor13Rel⟩


private lemma niceSubName_mem_colSlice {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet om1 β F : ZFSet.{u}} (heP : (∅ : ZFSet.{u}) ∈ pSet)
    (hpM : pSet ∈ M) (hom1M : om1 ∈ M) (hβM : β ∈ M) (hFM : F ∈ M) :
    niceSubName (∅ : ZFSet.{u}) (om1.prod β) pSet F ∈
      nameSlice M pSet (colSliceOrd om1 β) := by
  let hrud := hM.isRudimentaryClosed; let htr := hM.isTransitiveClass
  have hNiceM : niceSubName ∅ (om1.prod β) pSet F ∈ M :=
    hM.niceSubName_mem hrud.empty_mem (hrud.prod_mem hom1M hβM) hpM hFM
  have h4lt8 : (4 : Ordinal.{u}) < 8 := by exact_mod_cast (by decide : 4 < 8)
  have hlt : max om1.rank β.rank + 4 < colSliceOrd om1 β := add_lt_add_right h4lt8 _
  refine mem_nameSlice_iff.mpr ⟨hNiceM, max om1.rank β.rank + 4, hlt, fun z hz ↦ ?_⟩
  obtain ⟨w, hw, p, hp, rfl, _⟩ := mem_niceSubName_iff.mp hz
  refine ZFSet.pair_mem_prod.mpr ⟨?_, hp⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp hw
  have hpairM : ZFSet.pair x y ∈ M :=
    hrud.pair_mem (htr.mem_of_mem hom1M hx) (htr.mem_of_mem hβM hy)
  have hrk : (ZFSet.pair x y).rank < max om1.rank β.rank + 4 := by
    have hltMax : max x.rank y.rank < max om1.rank β.rank :=
      max_lt ((ZFSet.rank_lt_of_mem hx).trans_le (le_max_left _ _))
        ((ZFSet.rank_lt_of_mem hy).trans_le (le_max_right _ _))
    have hPR : (ZFSet.pair x y).rank ≤ max x.rank y.rank + 2 :=
      ZFSet.subset_vonNeumann.mp fun u hu ↦ by
        rw [ZFSet.mem_vonNeumann]
        rcases ZFSet.mem_insert_iff.mp hu with rfl | hu'
        · have h1 : ({x} : ZFSet.{u}).rank ≤ x.rank + 1 :=
            ZFSet.subset_vonNeumann.mp fun t ht ↦ by
              rw [ZFSet.mem_vonNeumann, ZFSet.mem_singleton.mp ht]; exact Order.lt_succ _
          exact h1.trans_lt ((add_le_add_left (le_max_left _ _) 1).trans_lt
            (add_lt_add_right (by exact_mod_cast (by decide : 1 < 2)) _))
        · rw [ZFSet.mem_singleton.mp hu']
          have h2 : ({x, y} : ZFSet.{u}).rank ≤ max x.rank y.rank + 1 :=
            ZFSet.subset_vonNeumann.mp fun t ht ↦ by
              rw [ZFSet.mem_vonNeumann]
              rcases ZFSet.mem_insert_iff.mp ht with rfl | ht'
              · exact (le_max_left _ _).trans_lt (Order.lt_succ _)
              · rw [ZFSet.mem_singleton.mp ht']
                exact (le_max_right _ _).trans_lt (Order.lt_succ _)
          exact h2.trans_lt (add_lt_add_right (by exact_mod_cast (by decide : 1 < 2)) _)
    exact hPR.trans_lt ((add_le_add_left hltMax.le 2).trans_lt
      (add_lt_add_right (by exact_mod_cast (by decide : 2 < 4)) _))
  exact hM.checkName_mem_nameSlice heP hrud.empty_mem (ZFSet.pair x y) hpairM hrk

private lemma exists_colProjMap_mem {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet β Q enum : ZFSet.{u}}
    (hProp : M.IsModelProper pSet leSet ∅)
    (hβM : β ∈ M) (hβ : β.IsOrdinal) (hQM : Q ∈ M) (henumM : enum ∈ M)
    (henum : ZFSet.IsZFPartialFunc enum)
    (hCov : CoversColNames M pSet M.modelOmegaOne.toZFSet β Q enum)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet ∅ G) :
    let MG := M.genericExtension G
    let K := nameSlice M pSet (colSliceOrd M.modelOmegaOne.toZFSet β)
    ∃ π ∈ MG, ZFSet.IsFunc Q (collapsePoset MG β.rank) π ∧
      (∀ a ∈ Q, ZFSet.zfApp π a =
        colProj M.modelOmegaOne.toZFSet β (ZFSet.nameVal G (candApp K enum a))) ∧
      (∀ z ∈ collapsePoset MG β.rank, ∃ a ∈ Q, ZFSet.zfApp π a = z) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hP := hProp.1; have hpM := hProp.2.1; have hleM := hProp.2.2.1
  let om1 := M.modelOmegaOne.toZFSet
  have hom1M : om1 ∈ M := hzf.pfa_omegaOne_spec.2.1.1
  have hom1 : om1.IsOrdinal := ZFSet.isOrdinal_toZFSet _
  let K := nameSlice M pSet (colSliceOrd om1 β)
  have hμM : colSliceSet om1 β ∈ M := colSliceSet_mem_of_isOrdinal hzf hom1 hβ hom1M hβM
  have hKM : K ∈ M := hzf.nameSlice_mem hpM hμM
  have heM : (∅ : ZFSet.{u}) ∈ M := hrud.empty_mem
  let MG := M.genericExtension G
  have hMGzfc := genericExtension_isZFCModel hM hP hpM hleM hG
  have hMGzf := hMGzfc.isZFModel; have hMGtr := hMGzf.isTransitiveClass
  have hMGrud := hMGzf.isRudimentaryClosed
  have hω1Eq : MG.modelOmegaOne = M.modelOmegaOne := hM.isModelProper_preserves_omegaOne hProp hG
  -- Construct `rawMapName ∈ M` evaluating to `{(a, nameVal G (candApp K enum a)) | a ∈ Q}`.
  have hStepDef : ModelDef M 2 fun xs ↦
      (xs 1).1 = ZFSet.pair (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ (xs 0).1)
        (candApp K enum (xs 0).1)) ∅ := by
    have hU : UniformDef IsTransitiveClass.{u} 5 fun C ys ↦
        ∃ e ∈ C, e = ∅ ∧ ∃ ca ∈ C, HasCheckName C (ys 0).1 ca ∧
        ∃ ta ∈ C, IsClassCandApp C (ys 2).1 (ys 3).1 e (ys 0).1 ta ∧
        ∃ pn ∈ C, pn = ZFSet.pfaPairN e ca ta ∧ (ys 1).1 = ZFSet.pair pn e :=
      UniformDef.congr (fun _ _ ys ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨fun ⟨e, heC, he, ca, hcaC, hca, ta, htaC, hta, pn, hpnC, hpn, hEq⟩ ↦
            ⟨⟨e, heC⟩, he, ⟨ca, hcaC⟩, hca,
              ⟨ta, htaC⟩, hta, ⟨pn, hpnC⟩, hpn, hEq⟩,
          fun ⟨e, he, ca, hca, ta, hta, pn, hpn, hEq⟩ ↦
            ⟨e.1, e.2, he, ca.1, ca.2, hca, ta.1, ta.2, hta, pn.1, pn.2, hpn, hEq⟩⟩) <|
        UniformDef.ex <| (uDef_isEmpty.relabel ![0]).and <|
        UniformDef.ex <| (uDef_hasCheckName.relabel ![2, 0]).and <|
        UniformDef.ex <| (uDef_isClassCandApp.relabel ![0, 3, 5, 6, 2]).and <|
        UniformDef.ex <|
          (uDef_isPairName.relabel ![3, 2, 1, 0]).and (uDef_isPair.relabel ![0, 3, 5])
    refine ModelDef.congr (fun xs ↦ ?_)
      ((hU.toModelDef htr).fixSuffix ![⟨K, hKM⟩, ⟨enum, henumM⟩, ⟨∅, heM⟩])
    change (xs 1).1 = ZFSet.pair (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ (xs 0).1)
        (candApp K enum (xs 0).1)) ∅ ↔
      ∃ e ∈ M, e = ∅ ∧ ∃ ca ∈ M, HasCheckName M (xs 0).1 ca ∧
      ∃ ta ∈ M, IsClassCandApp M K enum e (xs 0).1 ta ∧
      ∃ pn ∈ M, pn = ZFSet.pfaPairN e ca ta ∧ (xs 1).1 = ZFSet.pair pn e
    constructor
    · intro hEq
      have hcaM := hzf.pfa_check_mem heM (xs 0).2
      have htaSpec :=
        (isClassCandApp_iff htr hKM henum heM).mpr (rfl : candApp K enum (xs 0).1 = _)
      have hpnM :
          ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ (xs 0).1) (candApp K enum (xs 0).1) ∈ M :=
        hrud.pfa_pairN_mem heM hcaM htaSpec.1
      exact ⟨∅, heM, rfl, _, hcaM, (hasCheckName_iff_eq hzf (xs 0).2).mpr rfl,
        _, htaSpec.1, htaSpec.2, _, hpnM, rfl, hEq⟩
    · rintro ⟨e, _, rfl, ca, _, hca, ta, htaM, hta, pn, _, rfl, hEq⟩
      rw [(hasCheckName_iff_eq hzf (xs 0).2).mp hca,
        (isClassCandApp_iff htr hKM henum heM).mp ⟨htaM, hta⟩] at hEq
      exact hEq
  have hUniq : ∀ a : M, a.1 ∈ Q → ∃! b : M,
      b.1 = ZFSet.pair (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a.1) (candApp K enum a.1)) ∅ := by
    intro a _
    have hcaM := hzf.pfa_check_mem heM a.2
    have htaM := ((isClassCandApp_iff htr hKM henum heM).mpr (rfl : candApp K enum a.1 = _)).1
    have hpnM : ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a.1) (candApp K enum a.1) ∈ M :=
      hrud.pfa_pairN_mem heM hcaM htaM
    exact ⟨⟨_, hrud.pair_mem hpnM heM⟩, rfl, fun c hc ↦ Subtype.ext hc⟩
  obtain ⟨rawName, hrawNameM, hrawNameSpec⟩ :=
    ModelDef.replacement hzf.satisfiesReplacement hQM
      (R := fun a b ↦
        b.1 = ZFSet.pair (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a.1) (candApp K enum a.1)) ∅)
      hStepDef hUniq
  let rawMap := ZFSet.nameVal G rawName
  have hrawMapMG : rawMap ∈ MG := ⟨rawName, hrawNameM, rfl⟩
  have hrawMapMem : ∀ a ∈ Q,
      ZFSet.pair a (ZFSet.nameVal G (candApp K enum a)) ∈ rawMap := fun a ha ↦ by
    refine ZFSet.mem_nameVal_iff.mpr
      ⟨ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) (candApp K enum a), ∅, hG.2.1, ?_, by
        rw [ZFSet.pfaVal_pairName hG.2.1, ZFSet.nameVal_checkName hG.2.1]⟩
    have haM : a ∈ M := htr.mem_of_mem hQM ha
    obtain ⟨b, hbEq, _⟩ := hUniq ⟨a, haM⟩ ha
    exact (hrawNameSpec _).mpr ⟨hbEq ▸ b.2, ⟨a, haM⟩, ha, rfl⟩
  have hrawMapUniq : ∀ a y, ZFSet.pair a y ∈ rawMap →
      y = ZFSet.nameVal G (candApp K enum a) := fun a y hay ↦ by
    obtain ⟨σ, p, _, hσp, hyEq⟩ := ZFSet.mem_nameVal_iff.mp hay
    obtain ⟨_, a', _, hpairEq⟩ := (hrawNameSpec _).mp hσp
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hpairEq
    rw [ZFSet.pfaVal_pairName hG.2.1, ZFSet.nameVal_checkName hG.2.1] at hyEq
    obtain ⟨haEq, hy⟩ := ZFSet.pair_injective hyEq
    rw [← haEq, ← hy]
  -- Now carve `π ∈ MG` out of `Q.prod (collapsePoset MG β.rank)`.
  have hQMG : Q ∈ MG := pfa_subset_genExt hzf heM hG hQM
  have hβMG : β.rank.toZFSet ∈ MG := by
    rw [hβ.toZFSet_rank_eq]; exact pfa_subset_genExt hzf heM hG hβM
  have hColMG : collapsePoset MG β.rank ∈ MG := hMGzf.collapsePoset_mem hβMG
  have hColIff : ∀ z ∈ MG, z ∈ collapsePoset MG β.rank ↔
      z ⊆ om1.prod β ∧ ZFSet.IsZFPartialFunc z ∧ ZFSet.pfaDm z ∈ om1 := fun z hzMG ↦ by
    rw [mem_collapsePoset_iff, hω1Eq, hβ.toZFSet_rank_eq]
    exact ⟨fun ⟨h1, _, h3, h4⟩ ↦ ⟨h1, h3, h4⟩,
      fun ⟨h1, h3, h4⟩ ↦ ⟨h1, hzMG, h3, h4⟩⟩
  let π := (Q.prod (collapsePoset MG β.rank)).sep fun w ↦
    ∃ a ∈ Q, ∃ z ∈ collapsePoset MG β.rank, w = ZFSet.pair a z ∧
      ∃ y ∈ MG, ZFSet.pair a y ∈ rawMap ∧
        ((y ∈ collapsePoset MG β.rank ∧ z = y) ∨
          (y ∉ collapsePoset MG β.rank ∧ z = ∅))
  have hπDef : ModelDef MG 1 fun xs ↦
      ∃ a ∈ Q, ∃ z ∈ collapsePoset MG β.rank, (xs 0).1 = ZFSet.pair a z ∧
        ∃ y ∈ MG, ZFSet.pair a y ∈ rawMap ∧
          ((y ∈ collapsePoset MG β.rank ∧ z = y) ∨
            (y ∉ collapsePoset MG β.rank ∧ z = ∅)) := by
    have hU : UniformDef IsTransitiveClass.{u} 5 fun C ys ↦
        ∃ a ∈ (ys 1).1, ∃ z ∈ (ys 2).1, (ys 0).1 = ZFSet.pair a z ∧
          ∃ y ∈ C, ZFSet.pair a y ∈ (ys 3).1 ∧
            ((y ∈ (ys 2).1 ∧ z = y) ∨ (y ∉ (ys 2).1 ∧ z = (ys 4).1)) :=
      UniformDef.congr (fun C hCtr ys ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Subtype.ext_iff]
        exact ⟨fun ⟨a, ha, z, hz, hw, y, hyC, hay, hdisj⟩ ↦
            ⟨⟨a, hCtr.mem_of_mem (ys 1).2 ha⟩, ha,
              ⟨z, hCtr.mem_of_mem (ys 2).2 hz⟩, hz, hw, ⟨y, hyC⟩, hay, hdisj⟩,
          fun ⟨a, ha, z, hz, hw, y, hay, hdisj⟩ ↦
            ⟨a.1, ha, z.1, hz, hw, y.1, y.2, hay, hdisj⟩⟩) <|
        UniformDef.ex <| (UniformDef.of_mem 0 2).and <|
        UniformDef.ex <| (UniformDef.of_mem 0 4).and <|
        (uDef_isPair.relabel ![1, 0, 2]).and <|
        UniformDef.ex <| (uDef_pairMem.relabel ![2, 0, 6]).and <|
          (((UniformDef.of_mem 0 5).and (UniformDef.of_eq 1 0)).or
            ((UniformDef.of_mem 0 5).not.and (UniformDef.of_eq 1 7)))
    exact ModelDef.congr (fun _ ↦ Iff.rfl) <|
      (hU.toModelDef hMGtr).fixSuffix
        ![⟨Q, hQMG⟩, ⟨collapsePoset MG β.rank, hColMG⟩, ⟨rawMap, hrawMapMG⟩,
          ⟨∅, hMGrud.empty_mem⟩]
  have hπMG : π ∈ MG :=
    hπDef.sep_mem hMGtr hMGzf.satisfiesComprehension (hMGrud.prod_mem hQMG hColMG)
  have hEmptyCol : (∅ : ZFSet.{u}) ∈ collapsePoset MG β.rank :=
    (hMGzf.collapsePoset_isZFForcingPoset β.rank).1
  have hπPair : ∀ a ∈ Q, ∀ z, ZFSet.pair a z ∈ π ↔
      z = colProj om1 β (ZFSet.nameVal G (candApp K enum a)) := fun a ha z ↦ by
    have hValMG : ZFSet.nameVal G (candApp K enum a) ∈ MG :=
      pfa_pairR_mem hMGtr (hMGtr.mem_of_mem hrawMapMG (hrawMapMem a ha))
    have hProjCol : colProj om1 β (ZFSet.nameVal G (candApp K enum a)) ∈
        collapsePoset MG β.rank := by
      by_cases hC : ZFSet.nameVal G (candApp K enum a) ⊆ om1.prod β ∧
          ZFSet.IsZFPartialFunc (ZFSet.nameVal G (candApp K enum a)) ∧
          ZFSet.pfaDm (ZFSet.nameVal G (candApp K enum a)) ∈ om1
      · rw [colProj_eq_self hC]; exact (hColIff _ hValMG).mpr hC
      · rw [colProj_eq_empty_of_not hC]; exact hEmptyCol
    rw [ZFSet.mem_sep]
    constructor
    · rintro ⟨_, a', _, z', _, hEq, y, hyMG, ha'y, ⟨hyCol, rfl⟩ | ⟨hyNot, rfl⟩⟩
      · obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
        have hzEq := hrawMapUniq a z ha'y
        rw [hzEq] at hyMG hyCol ⊢
        exact (colProj_eq_self ((hColIff _ hyMG).mp hyCol)).symm
      · obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
        have hyEq := hrawMapUniq a y ha'y
        subst hyEq
        exact (colProj_eq_empty_of_not fun hC ↦ hyNot ((hColIff _ hyMG).mpr hC)).symm
    · rintro rfl
      refine ⟨ZFSet.pair_mem_prod.mpr ⟨ha, hProjCol⟩, a, ha, _, hProjCol, rfl,
        ZFSet.nameVal G (candApp K enum a), hValMG, hrawMapMem a ha, ?_⟩
      by_cases hC : ZFSet.nameVal G (candApp K enum a) ⊆ om1.prod β ∧
          ZFSet.IsZFPartialFunc (ZFSet.nameVal G (candApp K enum a)) ∧
          ZFSet.pfaDm (ZFSet.nameVal G (candApp K enum a)) ∈ om1
      · exact .inl ⟨(hColIff _ hValMG).mpr hC, colProj_eq_self hC⟩
      · exact .inr ⟨fun hCol ↦ hC ((hColIff _ hValMG).mp hCol), colProj_eq_empty_of_not hC⟩
  have hπFunc : ZFSet.IsFunc Q (collapsePoset MG β.rank) π :=
    ⟨ZFSet.sep_subset, fun a ha ↦ ⟨colProj om1 β (ZFSet.nameVal G (candApp K enum a)),
      (hπPair a ha _).mpr rfl, fun z hz ↦ (hπPair a ha z).mp hz⟩⟩
  have hπApp : ∀ a ∈ Q, ZFSet.zfApp π a =
      colProj om1 β (ZFSet.nameVal G (candApp K enum a)) := fun a ha ↦
    ZFSet.zfApp_eq_of_pair_mem (ZFSet.isFunc_iff_partialFunc.mp hπFunc).1
      ((hπPair a ha _).mpr rfl)
  have hπSurj : ∀ z ∈ collapsePoset MG β.rank, ∃ a ∈ Q, ZFSet.zfApp π a = z := by
    intro z hzCol
    obtain ⟨hzSub, hzMG, hzPF, hzDom⟩ := mem_collapsePoset_iff.mp hzCol
    rw [hω1Eq, hβ.toZFSet_rank_eq] at hzSub
    rw [hω1Eq] at hzDom
    obtain ⟨σ, hσM, hσVal⟩ := hzMG
    obtain ⟨F, hFFunc, hFSpec⟩ :=
      hM.exists_niceSubName hP hpM hleM (hrud.prod_mem hom1M hβM) hσM
    have hFM : F ∈ M := htr.mem_of_mem
      (hzf.funcSpaceM_mem (hrud.prod_mem hom1M hβM) (hzf.antichainsM_mem hpM hleM)) hFFunc
    let τ := niceSubName ∅ (om1.prod β) pSet F
    have hτK : τ ∈ K := niceSubName_mem_colSlice hzf hP.1 hpM hom1M hβM hFM
    obtain ⟨a, haQ, haEq⟩ :=
      (coversColNames_iff hzf hpM hom1M hβM hom1 hβ henum).mp hCov τ hτK
    have hτVal : ZFSet.nameVal G τ = z := ZFSet.ext fun w ↦ by
      rw [hFSpec G hG w, hσVal]
      exact ⟨fun h ↦ h.2, fun hw ↦ ⟨hzSub hw, hw⟩⟩
    refine ⟨a, haQ, ?_⟩
    rw [hπApp a haQ, haEq, hτVal]
    exact colProj_eq_self ⟨hzSub, hzPF, hzDom⟩
  exact ⟨π, hπMG, hπFunc, hπApp, hπSurj⟩

/-- **Forced Properness of `forcedCollapseLe`**: over any `M`-proper forcing `(pSet, leSet, ∅)`,
if `enum` covers `nameSlice M pSet (colSliceOrd M.modelOmegaOne.toZFSet β)` on `Q`, then
`forcedCollapseLe` is globally `IsForcedProper` (it is forced to be `σ`-closed). -/
theorem IsZFCModel.isForcedProper_forcedCollapseLe {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet β Q enum : ZFSet.{u}}
    (hProp : M.IsModelProper pSet leSet ∅)
    (hβM : β ∈ M) (hβ : β.IsOrdinal) (hQM : Q ∈ M) (hQ : Q.IsOrdinal)
    (heQ : (∅ : ZFSet.{u}) ∈ Q)
    (henumM : enum ∈ M) (henum : ZFSet.IsZFPartialFunc enum)
    (hCov : CoversColNames M pSet M.modelOmegaOne.toZFSet β Q enum) :
    IsForcedProper M pSet leSet Q
      (forcedCollapseLe M pSet leSet M.modelOmegaOne.toZFSet β Q enum) := by
  let hzf := hM.isZFModel
  have hP := hProp.1; have hpM := hProp.2.1; have hleM := hProp.2.2.1
  let om1 := M.modelOmegaOne.toZFSet
  have hom1M : om1 ∈ M := hzf.pfa_omegaOne_spec.2.1.1
  have hom1 : om1.IsOrdinal := ZFSet.isOrdinal_toZFSet _
  let leDot := forcedCollapseLe M pSet leSet om1 β Q enum
  have hleDotM : leDot ∈ M :=
    hzf.forcedCollapseLe_mem hpM hleM hom1M hβM hQM henumM hom1 hβ henum
  have hNP : IsNamePoset pSet leSet Q leDot :=
    hM.isNamePoset_forcedCollapseLe hP hpM hleM hom1M hβM hom1 hβ heQ
  -- Side parameters `w = ![om1, β, enum]` (`k = 3`), indices:
  -- `0=pSet, 1=leSet, 2=Q, 3=leDot, 4=om1, 5=β, 6=enum`.
  let R : ∀ C : ZFClass.{u}, (Fin (4 + 3) → C) → Prop := fun C xs ↦
    (∃ e ∈ C, e = ∅ ∧ IsClassProper C (xs 0).1 (xs 1).1 e) ∧
    (xs 4).1 = C.modelOmegaOne.toZFSet ∧
    (xs 5).1.IsOrdinal ∧
    ZFSet.IsZFPartialFunc (xs 6).1 ∧
    IsClassForcedCollapseLe C (xs 0).1 (xs 1).1 (xs 4).1 (xs 5).1 (xs 2).1 (xs 6).1 (xs 3).1 ∧
    CoversColNames C (xs 0).1 (xs 4).1 (xs 5).1 (xs 2).1 (xs 6).1
  have hPropU : UniformDef IsTransitiveClass.{u} 2
      (fun C ys ↦ ∃ e ∈ C, e = ∅ ∧ IsClassProper C (ys 0).1 (ys 1).1 e) :=
    UniformDef.congr (fun _ _ ys ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨e, heC, he, hp⟩ ↦ ⟨⟨e, heC⟩, he, hp⟩,
        fun ⟨e, he, hp⟩ ↦ ⟨e.1, e.2, he, hp⟩⟩) <|
      UniformDef.ex <| (uDef_isEmpty.relabel ![0]).and (uDef_isClassProper.relabel ![1, 2, 0])
  have hRdef : UniformDef IsZFCModel.{u} (4 + 3) R :=
    ((hPropU.mono fun _ h ↦ h.isZFModel.isTransitiveClass).relabel ![0, 1]).and <|
    ((uDef_isModelOmegaOne.mono fun _ h ↦ h.isZFModel).relabel ![4]).and <|
    ((uDef_isOrd.mono fun _ h ↦ h.isZFModel.isTransitiveClass).relabel ![5]).and <|
    ((uDef_isPartialFunc.mono fun _ h ↦ h.isZFModel.isTransitiveClass).relabel ![6]).and <|
    ((uDef_isClassForcedCollapseLe.mono fun _ h ↦ h.isZFModel.isTransitiveClass).relabel
      ![0, 1, 4, 5, 2, 6, 3]).and <|
    ((uDef_coversColNames.mono fun _ h ↦ h.isZFModel.isTransitiveClass).relabel
      ![0, 4, 5, 2, 6])
  have hRM :
      R M (Fin.append ![⟨pSet, hpM⟩, ⟨leSet, hleM⟩, ⟨Q, hQM⟩, ⟨leDot, hleDotM⟩]
        ![⟨om1, hom1M⟩, ⟨β, hβM⟩, ⟨enum, henumM⟩]) :=
    ⟨⟨∅, hzf.isRudimentaryClosed.empty_mem, rfl,
        hM.isClassProper_iff_isModelProper.mpr hProp⟩,
      rfl, hβ, henum,
      (isClassForcedCollapseLe_iff_eq hzf hpM hleM hom1M hβM hQM hleDotM hom1 hβ henum).mpr rfl,
      hCov⟩
  refine hM.isForcedProper_of_countable_reflection (k := 3) hRdef hP hpM hleM hQM hQ hleDotM hNP
    ![⟨om1, hom1M⟩, ⟨β, hβM⟩, ⟨enum, henumM⟩] hRM
    fun M₀ _ hM₀ pSet₀ leSet₀ Q₀ leDot₀ hp₀M hle₀M hQ₀M hleDot₀M hP₀ _
      hNP₀ w₀ hR₀ G₀ hG₀ ↦ ?_
  obtain ⟨⟨e₀, _, rfl, hClassProp₀⟩, hom1₀Eq, hβ₀Ord,
    henum₀PF, hClassFC₀, hCov₀⟩ := hR₀
  change (w₀ 0).1 = M₀.modelOmegaOne.toZFSet at hom1₀Eq
  change (w₀ 1).1.IsOrdinal at hβ₀Ord
  change (w₀ 2).1.IsZFPartialFunc at henum₀PF
  change IsClassForcedCollapseLe M₀ pSet₀ leSet₀
    (w₀ 0).1 (w₀ 1).1 Q₀ (w₀ 2).1 leDot₀ at hClassFC₀
  change CoversColNames M₀ pSet₀ (w₀ 0).1 (w₀ 1).1 Q₀ (w₀ 2).1 at hCov₀
  have hProp₀ : M₀.IsModelProper pSet₀ leSet₀ ∅ :=
    hM₀.isClassProper_iff_isModelProper.mp hClassProp₀
  have hom1₀Ord : (w₀ 0).1.IsOrdinal := hom1₀Eq ▸ ZFSet.isOrdinal_toZFSet _
  have hleDot₀Eq : leDot₀ = forcedCollapseLe M₀ pSet₀ leSet₀ M₀.modelOmegaOne.toZFSet
      (w₀ 1).1 Q₀ (w₀ 2).1 := by
    have h := (isClassForcedCollapseLe_iff_eq hM₀.isZFModel hp₀M hle₀M
      (w₀ 0).2 (w₀ 1).2 hQ₀M hleDot₀M hom1₀Ord hβ₀Ord henum₀PF).mp hClassFC₀
    exact hom1₀Eq ▸ h
  have hCov₀' :
      CoversColNames M₀ pSet₀ M₀.modelOmegaOne.toZFSet (w₀ 1).1 Q₀ (w₀ 2).1 :=
    hom1₀Eq ▸ hCov₀
  let MG := M₀.genericExtension G₀
  have hMGzfc := genericExtension_isZFCModel hM₀ hP₀ hp₀M hle₀M hG₀
  have hMGzf := hMGzfc.isZFModel; have hMGrud := hMGzf.isRudimentaryClosed
  have hω1Eq : MG.modelOmegaOne = M₀.modelOmegaOne :=
    hM₀.isModelProper_preserves_omegaOne hProp₀ hG₀
  obtain ⟨π, hπMG, hπFunc, hπApp, hπSurj⟩ :=
    exists_colProjMap_mem hM₀ hProp₀ (w₀ 1).2 hβ₀Ord hQ₀M
      (w₀ 2).2 henum₀PF hCov₀' hG₀
  have hβMG : (w₀ 1).1.rank.toZFSet ∈ MG := by
    rw [hβ₀Ord.toZFSet_rank_eq]
    exact pfa_subset_genExt hM₀.isZFModel
      hM₀.isZFModel.isRudimentaryClosed.empty_mem hG₀ (w₀ 1).2
  have hSC := hMGzfc.collapsePoset_isModelSigmaClosed hβMG
  have hQP : ZFSet.IsZFForcingPoset Q₀ (ZFSet.nameVal G₀ leDot₀) ∅ :=
    hNP₀.isZFForcingPoset_nameVal hM₀.isZFModel hP₀ hp₀M hle₀M hQ₀M hleDot₀M hG₀
  have hQMG : Q₀ ∈ MG :=
    pfa_subset_genExt hM₀.isZFModel
      hM₀.isZFModel.isRudimentaryClosed.empty_mem hG₀ hQ₀M
  have hleMG : ZFSet.nameVal G₀ leDot₀ ∈ MG := ⟨leDot₀, hleDot₀M, rfl⟩
  have hOrderIff : ∀ a ∈ Q₀, ∀ b ∈ Q₀,
      ZFSet.pair a b ∈ ZFSet.nameVal G₀ leDot₀ ↔
        ZFSet.pair (ZFSet.zfApp π a) (ZFSet.zfApp π b) ∈ collapseLe MG (w₀ 1).1.rank := by
    intro a ha b hb
    rw [hleDot₀Eq, nameVal_forcedCollapseLe_iff hM₀.isZFModel hP₀ hp₀M hle₀M
      hM₀.isZFModel.pfa_omegaOne_spec.2.1.1 (w₀ 1).2
      (ZFSet.isOrdinal_toZFSet _) hβ₀Ord hG₀, pair_mem_collapseLe_iff]
    have haCol : ZFSet.zfApp π a ∈ collapsePoset MG (w₀ 1).1.rank :=
      (ZFSet.pair_mem_prod.mp (hπFunc.1 (ZFSet.pair_zfApp_mem
        ((ZFSet.isFunc_iff_partialFunc.mp hπFunc).2.1.symm ▸ ha)))).2
    have hbCol : ZFSet.zfApp π b ∈ collapsePoset MG (w₀ 1).1.rank :=
      (ZFSet.pair_mem_prod.mp (hπFunc.1 (ZFSet.pair_zfApp_mem
        ((ZFSet.isFunc_iff_partialFunc.mp hπFunc).2.1.symm ▸ hb)))).2
    rw [hπApp a ha] at haCol
    rw [hπApp b hb] at hbCol
    rw [hπApp a ha, hπApp b hb]
    constructor
    · rintro ⟨a', _, b', _, hEq, hsub⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      exact ⟨haCol, hbCol, hsub⟩
    · rintro ⟨_, _, hsub⟩
      exact ⟨a, ha, b, hb, rfl, hsub⟩
  refine hMGzfc.isModelProper_of_isModelSigmaClosed
    ⟨hQP, hQMG, hleMG, hMGrud.empty_mem, fun f hfMG hfFunc hfDec ↦ ?_⟩
  let g := ZFSet.pfaCmp Ordinal.omega0.toZFSet (collapsePoset MG (w₀ 1).1.rank) f π
  have hgMG : g ∈ MG :=
    hMGzf.pfaComp_mem hMGzf.pfa_omega0_mem (hMGzf.collapsePoset_mem hβMG) hfMG hπMG
  have hgFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet (collapsePoset MG (w₀ 1).1.rank) g :=
    ZFSet.zfComp_isFunc hfFunc hπFunc
  have hfMem : ∀ n : ℕ, ZFSet.zfApp f (n : Ordinal.{u}).toZFSet ∈ Q₀ := fun n ↦
    (ZFSet.pair_mem_prod.mp (hfFunc.1 (ZFSet.pair_zfApp_mem
      ((ZFSet.isFunc_iff_partialFunc.mp hfFunc).2.1.symm ▸
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n))))).2
  have hgApp : ∀ n : ℕ, ZFSet.zfApp g (n : Ordinal.{u}).toZFSet =
      ZFSet.zfApp π (ZFSet.zfApp f (n : Ordinal.{u}).toZFSet) := fun n ↦ by
    have hnω : (n : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)
    have hp1 : ZFSet.pair (n : Ordinal.{u}).toZFSet
        (ZFSet.zfApp f (n : Ordinal.{u}).toZFSet) ∈ f :=
      ZFSet.pair_zfApp_mem ((ZFSet.isFunc_iff_partialFunc.mp hfFunc).2.1.symm ▸ hnω)
    have hp2 : ZFSet.pair (ZFSet.zfApp f (n : Ordinal.{u}).toZFSet)
        (ZFSet.zfApp π (ZFSet.zfApp f (n : Ordinal.{u}).toZFSet)) ∈ π :=
      ZFSet.pair_zfApp_mem ((ZFSet.isFunc_iff_partialFunc.mp hπFunc).2.1.symm ▸ hfMem n)
    have hImg : ZFSet.zfApp π (ZFSet.zfApp f (n : Ordinal.{u}).toZFSet) ∈
        collapsePoset MG (w₀ 1).1.rank :=
      (ZFSet.pair_mem_prod.mp (hπFunc.1 hp2)).2
    exact ZFSet.zfApp_eq_of_pair_mem (ZFSet.isFunc_iff_partialFunc.mp hgFunc).1
      (ZFSet.pair_mem_zfComp_iff.mpr ⟨hnω, hImg, _, hp1, hp2⟩)
  have hgDec : ∀ n : ℕ,
      ZFSet.pair (ZFSet.zfApp g ((n + 1 : ℕ) : Ordinal.{u}).toZFSet)
        (ZFSet.zfApp g (n : Ordinal.{u}).toZFSet) ∈ collapseLe MG (w₀ 1).1.rank := fun n ↦ by
    rw [hgApp (n + 1), hgApp n]
    exact (hOrderIff _ (hfMem (n + 1)) _ (hfMem n)).mp (hfDec n)
  obtain ⟨qCol, hqCol, hqLow⟩ := hSC.2.2.2.2 g hgMG hgFunc hgDec
  obtain ⟨q, hqQ, hπq⟩ := hπSurj qCol hqCol
  refine ⟨q, hqQ, fun n ↦ (hOrderIff q hqQ _ (hfMem n)).mpr ?_⟩
  rw [hπq, ← hgApp n]
  exact hqLow n

/-- **Collapse Injection from an Intermediate Generic Filter**: if `G` is `M`-generic for an
`M`-proper forcing `P`, and `N.IsZFCModel` extends `M[G]` and contains an `M[G]`-generic filter
`H ∈ N` on `(Q, nameVal G (forcedCollapseLe M pSet leSet M.modelOmegaOne.toZFSet β Q enum), ∅)`
(with `CoversColNames`), then `N` contains a `ZFSet` injection `β → M.modelOmegaOne.toZFSet`. -/
theorem IsZFCModel.forcedCollapseLe_exists_injection {M N : ZFClass.{u}} (hM : M.IsZFCModel)
    (hN : N.IsZFCModel) {pSet leSet β Q enum : ZFSet.{u}}
    (hProp : M.IsModelProper pSet leSet ∅)
    (hβM : β ∈ M) (hβ : β.IsOrdinal) (hQM : Q ∈ M) (henumM : enum ∈ M)
    (henum : ZFSet.IsZFPartialFunc enum)
    (hCov : CoversColNames M pSet M.modelOmegaOne.toZFSet β Q enum)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet ∅ G)
    (hSub : M.genericExtension G ⊆ N)
    {Hset : ZFSet.{u}} (hHsetN : Hset ∈ N)
    (hHgen : (M.genericExtension G).IsGenericFilter Q
      (ZFSet.nameVal G (forcedCollapseLe M pSet leSet M.modelOmegaOne.toZFSet β Q enum)) ∅
      {a | a ∈ Hset}) :
    ∃ h ∈ N, ZFSet.IsZFInjection β M.modelOmegaOne.toZFSet h := by
  let hzf := hM.isZFModel; let hrud := hzf.isRudimentaryClosed
  have hP := hProp.1; have hpM := hProp.2.1; have hleM := hProp.2.2.1
  let om1 := M.modelOmegaOne.toZFSet
  have hom1M : om1 ∈ M := hzf.pfa_omegaOne_spec.2.1.1
  have hom1 : om1.IsOrdinal := ZFSet.isOrdinal_toZFSet _
  let MG := M.genericExtension G
  have hMGzfc := genericExtension_isZFCModel hM hP hpM hleM hG
  have hMGzf := hMGzfc.isZFModel; have hMGtr := hMGzf.isTransitiveClass
  have hMGrud := hMGzf.isRudimentaryClosed
  have hω1Eq : MG.modelOmegaOne = M.modelOmegaOne := hM.isModelProper_preserves_omegaOne hProp hG
  let hNzf := hN.isZFModel; let hNtr := hNzf.isTransitiveClass
  let hNrud := hNzf.isRudimentaryClosed
  obtain ⟨π, hπMG, hπFunc, hπApp, hπSurj⟩ :=
    exists_colProjMap_mem hM hProp hβM hβ hQM henumM henum hCov hG
  have hQMG : Q ∈ MG := pfa_subset_genExt hzf hrud.empty_mem hG hQM
  have hβMG : β ∈ MG := pfa_subset_genExt hzf hrud.empty_mem hG hβM
  have hom1MG : om1 ∈ MG := pfa_subset_genExt hzf hrud.empty_mem hG hom1M
  have hβrkMG : β.rank.toZFSet ∈ MG := hβ.toZFSet_rank_eq.symm ▸ hβMG
  have hOrderIff : ∀ a ∈ Q, ∀ b ∈ Q,
      ZFSet.pair a b ∈ ZFSet.nameVal G (forcedCollapseLe M pSet leSet om1 β Q enum) ↔
        ZFSet.pair (ZFSet.zfApp π a) (ZFSet.zfApp π b) ∈ collapseLe MG β.rank := by
    intro a ha b hb
    rw [nameVal_forcedCollapseLe_iff hzf hP hpM hleM hom1M hβM hom1 hβ hG,
      pair_mem_collapseLe_iff]
    have haCol : ZFSet.zfApp π a ∈ collapsePoset MG β.rank :=
      (ZFSet.pair_mem_prod.mp (hπFunc.1 (ZFSet.pair_zfApp_mem
        ((ZFSet.isFunc_iff_partialFunc.mp hπFunc).2.1.symm ▸ ha)))).2
    have hbCol : ZFSet.zfApp π b ∈ collapsePoset MG β.rank :=
      (ZFSet.pair_mem_prod.mp (hπFunc.1 (ZFSet.pair_zfApp_mem
        ((ZFSet.isFunc_iff_partialFunc.mp hπFunc).2.1.symm ▸ hb)))).2
    rw [hπApp a ha] at haCol
    rw [hπApp b hb] at hbCol
    rw [hπApp a ha, hπApp b hb]
    constructor
    · rintro ⟨a', _, b', _, hEq, hsub⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      exact ⟨haCol, hbCol, hsub⟩
    · rintro ⟨_, _, hsub⟩
      exact ⟨a, ha, b, hb, rfl, hsub⟩
  -- Form `F = {w ∈ om1 × β | ∃ a ∈ Hset, ∃ z, pair a z ∈ π ∧ w ∈ z} ∈ N`.
  let F := (om1.prod β).sep fun w ↦ ∃ a ∈ Hset, ∃ z, ZFSet.pair a z ∈ π ∧ w ∈ z
  have hπN : π ∈ N := hSub hπMG
  have hom1N : om1 ∈ N := hSub hom1MG
  have hβN : β ∈ N := hSub hβMG
  have hFDef :
      ModelDef N 1 fun xs ↦ ∃ a ∈ Hset, ∃ z, ZFSet.pair a z ∈ π ∧ (xs 0).1 ∈ z :=
    ModelDef.congr (fun xs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨a, ha, z, haz, hxz⟩ ↦
          ⟨⟨a, hNtr.mem_of_mem hHsetN ha⟩, ha,
            ⟨z, pfa_pairR_mem hNtr (hNtr.mem_of_mem hπN haz)⟩, haz, hxz⟩,
        fun ⟨a, ha, z, haz, hxz⟩ ↦ ⟨a.1, ha, z.1, haz, hxz⟩⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨Hset, hHsetN⟩).and <|
      ModelDef.ex <| (mDef_pairMem_const hNtr ⟨π, hπN⟩ 1 0).and
        (ModelDef.of_mem 2 0)
  have hFN : F ∈ N := hFDef.sep_mem hNtr hNzf.satisfiesComprehension (hNrud.prod_mem hom1N hβN)
  have hFPF : ZFSet.IsZFPartialFunc F := by
    refine ⟨fun w hw ↦ let ⟨x, _, y, _, hEq⟩ := ZFSet.mem_prod.mp (ZFSet.mem_sep.mp hw).1
        ⟨x, y, hEq⟩, fun x y₁ y₂ h1 h2 ↦ ?_⟩
    obtain ⟨_, a₁, ha₁, z₁, haz₁, h1z⟩ := ZFSet.mem_sep.mp h1
    obtain ⟨_, a₂, ha₂, z₂, haz₂, h2z⟩ := ZFSet.mem_sep.mp h2
    have hz₁Eq : z₁ = ZFSet.zfApp π a₁ :=
      (ZFSet.zfApp_eq_of_pair_mem (ZFSet.isFunc_iff_partialFunc.mp hπFunc).1 haz₁).symm
    have hz₂Eq : z₂ = ZFSet.zfApp π a₂ :=
      (ZFSet.zfApp_eq_of_pair_mem (ZFSet.isFunc_iff_partialFunc.mp hπFunc).1 haz₂).symm
    obtain ⟨r, hrH, hra₁, hra₂⟩ := hHgen.2.2.2.1 a₁ ha₁ a₂ ha₂
    have hrQ := hHgen.1 r hrH
    have ha₁Q := hHgen.1 a₁ ha₁
    have ha₂Q := hHgen.1 a₂ ha₂
    have hsub₁ := (pair_mem_collapseLe_iff.mp ((hOrderIff r hrQ a₁ ha₁Q).mp hra₁)).2.2
    have hsub₂ := (pair_mem_collapseLe_iff.mp ((hOrderIff r hrQ a₂ ha₂Q).mp hra₂)).2.2
    have hrCol := (pair_mem_collapseLe_iff.mp ((hOrderIff r hrQ a₁ ha₁Q).mp hra₁)).1
    exact (mem_collapsePoset_iff.mp hrCol).2.2.1.2 x y₁ y₂
      (hsub₁ (hz₁Eq ▸ h1z)) (hsub₂ (hz₂Eq ▸ h2z))
  have hSurj : ∀ ξ ∈ β, ∃ α ∈ om1, ZFSet.pair α ξ ∈ F := by
    intro ξ hξβ
    have hξMG : ξ ∈ MG := hMGtr.mem_of_mem hβMG hξβ
    let D := Q.sep fun a ↦ ∃ z, ZFSet.pair a z ∈ π ∧ ∃ α ∈ om1, ZFSet.pair α ξ ∈ z
    have hDDef : ModelDef MG 1 fun xs ↦
        ∃ z, ZFSet.pair (xs 0).1 z ∈ π ∧ ∃ α ∈ om1, ZFSet.pair α ξ ∈ z :=
      ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨fun ⟨z, haz, α, hα, hmem⟩ ↦
            ⟨⟨z, pfa_pairR_mem hMGtr (hMGtr.mem_of_mem hπMG haz)⟩, haz,
              ⟨α, hMGtr.mem_of_mem hom1MG hα⟩, hα, hmem⟩,
          fun ⟨z, haz, α, hα, hmem⟩ ↦ ⟨z.1, haz, α.1, hα, hmem⟩⟩) <|
        ModelDef.ex <| (mDef_pairMem_const hMGtr ⟨π, hπMG⟩ 1 0).and <|
        ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨om1, hom1MG⟩).and <|
          ((uDef_pairMem.toModelDef hMGtr).relabel ![1, 0, 2]).fix ⟨ξ, hξMG⟩
    have hDMG : D ∈ MG := hDDef.sep_mem hMGtr hMGzf.satisfiesComprehension hQMG
    have hDdense : ∀ a ∈ Q, ∃ b ∈ D,
        ZFSet.pair b a ∈ ZFSet.nameVal G (forcedCollapseLe M pSet leSet om1 β Q enum) := by
      intro a haQ
      let pCol := ZFSet.zfApp π a
      have hpCol : pCol ∈ collapsePoset MG β.rank :=
        (ZFSet.pair_mem_prod.mp (hπFunc.1 (ZFSet.pair_zfApp_mem
          ((ZFSet.isFunc_iff_partialFunc.mp hπFunc).2.1.symm ▸ haQ)))).2
      obtain ⟨hpSub, hpMG, hpPF, hpDomω1⟩ := mem_collapsePoset_iff.mp hpCol
      obtain ⟨γ, hγω1, hγEq⟩ := Ordinal.mem_toZFSet_iff.mp hpDomω1
      let qCol := insert (ZFSet.pair γ.toZFSet ξ) pCol
      have hγMG : γ.toZFSet ∈ MG := hMGtr.mem_of_mem (hω1Eq ▸ hom1MG) (hγEq ▸ hpDomω1)
      have hqMG : qCol ∈ MG := hMGrud.insert_mem (hMGrud.pair_mem hγMG hξMG) hpMG
      have hqSub : qCol ⊆ MG.modelOmegaOne.toZFSet.prod β.rank.toZFSet := fun w hw ↦ by
        rcases ZFSet.mem_insert_iff.mp hw with rfl | hwp
        · exact ZFSet.pair_mem_prod.mpr
            ⟨hγEq ▸ hpDomω1, hβ.toZFSet_rank_eq.symm ▸ hξβ⟩
        · exact hpSub hwp
      have hγNotDom : γ.toZFSet ∉ ZFSet.pfaDm pCol := fun hmem ↦
        (not_lt_of_ge (le_refl γ)) (Ordinal.toZFSet_mem_toZFSet_iff.mp (hγEq ▸ hmem))
      have hqPF : ZFSet.IsZFPartialFunc qCol := by
        refine ⟨fun w hw ↦ ?_, fun x b₁ b₂ h1 h2 ↦ ?_⟩
        · rcases ZFSet.mem_insert_iff.mp hw with rfl | hwp
          · exact ⟨γ.toZFSet, ξ, rfl⟩
          · exact hpPF.1 w hwp
        · rcases ZFSet.mem_insert_iff.mp h1 with h1' | h1p <;>
          rcases ZFSet.mem_insert_iff.mp h2 with h2' | h2p
          · exact (ZFSet.pair_injective (h1'.trans h2'.symm)).2
          · obtain ⟨rfl, _⟩ := ZFSet.pair_injective h1'
            exact (hγNotDom (ZFSet.pfa_mem_dom_i.mpr ⟨b₂, h2p⟩)).elim
          · obtain ⟨rfl, _⟩ := ZFSet.pair_injective h2'
            exact (hγNotDom (ZFSet.pfa_mem_dom_i.mpr ⟨b₁, h1p⟩)).elim
          · exact hpPF.2 x b₁ b₂ h1p h2p
      have hqDom : ZFSet.pfaDm qCol = (γ + 1).toZFSet := ZFSet.ext fun z ↦ by
        simp only [qCol, ZFSet.pfa_mem_dom_i, ZFSet.mem_insert_iff, Ordinal.mem_toZFSet_iff]
        constructor
        · rintro ⟨v, hpair | hvp⟩
          · obtain ⟨rfl, _⟩ := ZFSet.pair_injective hpair
            exact ⟨γ, Order.lt_succ γ, rfl⟩
          · obtain ⟨δ, hδγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp
              (hγEq ▸ ZFSet.pfa_mem_dom_i.mpr ⟨v, hvp⟩)
            exact ⟨δ, hδγ.trans (Order.lt_succ γ), rfl⟩
        · rintro ⟨δ, hδ, rfl⟩
          rcases (Order.lt_succ_iff.mp hδ).lt_or_eq with hlt | rfl
          · obtain ⟨v, hvp⟩ := ZFSet.pfa_mem_dom_i.mp
              (hγEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
            exact ⟨v, .inr hvp⟩
          · exact ⟨ξ, .inl rfl⟩
      have hγ1ω1 : γ + 1 < MG.modelOmegaOne :=
        (hMGzf.pfa_isSuccLim_card hMGzf.pfa_omegaOne_spec.1.le
          hMGzf.pfa_omegaOne_spec.2.1).succ_lt hγω1
      have hqCol : qCol ∈ collapsePoset MG β.rank := mem_collapsePoset_iff.mpr
        ⟨hqSub, hqMG, hqPF, hqDom ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hγ1ω1⟩
      obtain ⟨b, hbQ, hπb⟩ := hπSurj qCol hqCol
      have hbPair : ZFSet.pair b qCol ∈ π :=
        hπb ▸ ZFSet.pair_zfApp_mem ((ZFSet.isFunc_iff_partialFunc.mp hπFunc).2.1.symm ▸ hbQ)
      have hγom1 : γ.toZFSet ∈ om1 := by
        change γ.toZFSet ∈ M.modelOmegaOne.toZFSet
        rw [← hω1Eq]; exact hγEq ▸ hpDomω1
      refine ⟨b, ZFSet.mem_sep.mpr ⟨hbQ, qCol, hbPair, γ.toZFSet, hγom1,
        ZFSet.mem_insert_iff.mpr (.inl rfl)⟩, (hOrderIff b hbQ a haQ).mpr ?_⟩
      rw [hπb]
      exact pair_mem_collapseLe_iff.mpr
        ⟨hqCol, hpCol, fun w hw ↦ ZFSet.mem_insert_iff.mpr (.inr hw)⟩
    obtain ⟨b, hbH, hbD⟩ := hHgen.2.2.2.2 D hDMG ZFSet.sep_subset hDdense
    obtain ⟨_, z, hbz, α, hαom1, hαξz⟩ := ZFSet.mem_sep.mp hbD
    exact ⟨α, hαom1, ZFSet.mem_sep.mpr
      ⟨ZFSet.pair_mem_prod.mpr ⟨hαom1, hξβ⟩, b, hbH, z, hbz, hαξz⟩⟩
  obtain ⟨h, hhN, hhFunc, hhSpec⟩ := hN.pfa_exists_choice hβN hom1N
    (mDef_pairMem_const hNtr ⟨F, hFN⟩ 1 0) hSurj
  refine ⟨h, hhN, hhFunc, fun ξ₁ hξ₁ ξ₂ hξ₂ α h1 h2 ↦ ?_⟩
  exact hFPF.2 α ξ₁ ξ₂ (hhSpec ξ₁ hξ₁ α h1) (hhSpec ξ₂ hξ₂ α h2)

end CollapseSemantics

end ZFClass
