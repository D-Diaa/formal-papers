module

public import PaperLib.SetTheory.IteratedProperForcing.ShelahIter

/-!
# Laver Reflection and Forced Filter Bases for Baumgartner–Shelah `PFA`

This module provides the ultrapower reflection engine behind the consistency of the Proper Forcing
Axiom (`PFA`) along the length-`κ` countable-support Laver-bookkeeping proper iteration `F`:

1. **Comprehension and closure inside `uc.N`**:
   - `UltCollapse.prod_mem_N`, `UltCollapse.pairName_mem_N`, and `UltCollapse.sep_mem_N` transfer
     Cartesian products, `pfaPairN`, and first-order Separation from `rankSlice M θ` to the
     transitive ultrapower collapse `uc.N`.
2. **Stage-`κ` iteration operations in `uc.N`**:
   - Transfers forcing-poset structure, stage restriction / coordinate forcing (`r ↾ κ`),
     `iterPatch`, and `iterOverwrite` (with `checkName ∅ a`) from `F` in `rankSlice M θ` to
     `uc.jApp F` in `uc.N`.
3. **First-order forced filter base (`HasForcedBase`)**:
   - `HasForcedBase C P le Q leDot om1 Ddot p₀` expresses the existence of a set `τ ∈ C`
     (`τ ⊆ Q × P`, `pair ∅ p₀ ∈ τ`) coding a forced centered base on `(Q, leDot)` below `p₀` that
     densely meets every `ξ ∈ om1` slice of `Ddot`.
   - `uDef_hasForcedBase` establishes uniform first-order definability across transitive classes.
4. **Laver reflection theorem (`IsClassCSIter.exists_hasForcedBase`)**:
   - Uses Laver's guessing function `ℓ` (`IsZFCModel.exists_laver_function`), `UltCollapse`,
     `jApp_csPoset_kappa_eq`, `jApp_csStage_kappa_eq`, and `zfRestrict_j_mem_N` to construct
     `τ_N ∈ uc.N` from the pushed-forward stage-`κ` generic name and reflect `HasForcedBase`
     back to `M`.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Ordinal

namespace ZFClass

open PaperLib.SetTheory

/-! ### 1. Closure and Separation inside `uc.N` -/

section RankSliceAndUltClosure

private theorem add_k_lt_of_card {M : ZFClass.{u}} (hM : M.IsZFCModel) {θ α : Ordinal.{u}}
    (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ) (hα : α < θ) (k : ℕ) :
    α + (k : Ordinal.{u}) < θ := by
  induction k with
  | zero => simpa using hα
  | succ n ih =>
    have h1 := hM.add_one_lt_of_isInnerModelCardinal hωθ.le hθ ih
    simpa [Nat.cast_succ, add_assoc] using h1

private theorem prod_mem_rankSlice {M : ZFClass.{u}} (hM : M.IsZFCModel) {θ : Ordinal.{u}}
    (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    {a b : ZFSet.{u}} (ha : a ∈ rankSlice M θ) (hb : b ∈ rankSlice M θ) :
    a.prod b ∈ rankSlice M θ := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  obtain ⟨haV, haM⟩ := mem_rankSlice_iff.mp ha
  obtain ⟨hbV, hbM⟩ := mem_rankSlice_iff.mp hb
  let μ := max a.rank b.rank
  have hμθ : μ < θ := max_lt (ZFSet.mem_vonNeumann.mp haV) (ZFSet.mem_vonNeumann.mp hbV)
  have hrk : (a.prod b).rank ≤ μ + 2 := ZFSet.subset_vonNeumann.mp fun w hw ↦ by
    obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp hw
    have hxR : x ∈ rankSlice M μ := mem_rankSlice_iff.mpr
      ⟨ZFSet.mem_vonNeumann.mpr ((ZFSet.rank_lt_of_mem hx).trans_le (le_max_left _ _)),
        htr.mem_of_mem haM hx⟩
    have hyR : y ∈ rankSlice M μ := mem_rankSlice_iff.mpr
      ⟨ZFSet.mem_vonNeumann.mpr ((ZFSet.rank_lt_of_mem hy).trans_le (le_max_right _ _)),
        htr.mem_of_mem hbM hy⟩
    exact (mem_rankSlice_iff.mp (pair_mem_rankSlice hzf hxR hyR)).1
  have hlt : μ + 2 < θ := by simpa using add_k_lt_of_card hM hωθ hθ hμθ 2
  exact mem_rankSlice_iff.mpr
    ⟨ZFSet.mem_vonNeumann.mpr (hrk.trans_lt hlt), hzf.isRudimentaryClosed.prod_mem haM hbM⟩

private theorem upair_mem_rankSlice {M : ZFClass.{u}} (hM : M.IsZFCModel) {θ : Ordinal.{u}}
    (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    {a b : ZFSet.{u}} (ha : a ∈ rankSlice M θ) (hb : b ∈ rankSlice M θ) :
    ({a, b} : ZFSet.{u}) ∈ rankSlice M θ := by
  let hzf := hM.isZFModel
  obtain ⟨haV, haM⟩ := mem_rankSlice_iff.mp ha
  obtain ⟨hbV, hbM⟩ := mem_rankSlice_iff.mp hb
  let μ := max a.rank b.rank
  have hμθ : μ < θ := max_lt (ZFSet.mem_vonNeumann.mp haV) (ZFSet.mem_vonNeumann.mp hbV)
  have hrk : ({a, b} : ZFSet.{u}).rank ≤ μ + 1 := ZFSet.subset_vonNeumann.mp fun w hw ↦ by
    rw [ZFSet.mem_vonNeumann]
    rcases ZFSet.mem_insert_iff.mp hw with rfl | hw'
    · exact Order.lt_succ_of_le (le_max_left _ _)
    · rw [ZFSet.mem_singleton.mp hw']; exact Order.lt_succ_of_le (le_max_right _ _)
  have hlt : μ + 1 < θ := hM.add_one_lt_of_isInnerModelCardinal hωθ.le hθ hμθ
  exact mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (hrk.trans_lt hlt),
    hzf.isRudimentaryClosed.insert_mem haM (hzf.isRudimentaryClosed.singleton_mem hbM)⟩

private theorem singleton_mem_rankSlice {M : ZFClass.{u}} (hM : M.IsZFCModel) {θ : Ordinal.{u}}
    (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    {a : ZFSet.{u}} (ha : a ∈ rankSlice M θ) :
    ({a} : ZFSet.{u}) ∈ rankSlice M θ := by
  have hEq : ({a, a} : ZFSet.{u}) = {a} := ZFSet.ext fun z ↦ by
    simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton, or_self]
  exact hEq ▸ upair_mem_rankSlice hM hωθ hθ ha ha

private theorem pair_mem_rankSlice_card {M : ZFClass.{u}} (hM : M.IsZFCModel) {θ : Ordinal.{u}}
    (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    {a b : ZFSet.{u}} (ha : a ∈ rankSlice M θ) (hb : b ∈ rankSlice M θ) :
    ZFSet.pair a b ∈ rankSlice M θ :=
  pair_mem_rankSlice_of_card hM.isZFModel hωθ hθ ha hb

private theorem pairName_mem_rankSlice {M : ZFClass.{u}} (hM : M.IsZFCModel) {θ : Ordinal.{u}}
    (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    {e σ τ : ZFSet.{u}} (he : e ∈ rankSlice M θ) (hσ : σ ∈ rankSlice M θ)
    (hτ : τ ∈ rankSlice M θ) :
    ZFSet.pfaPairN e σ τ ∈ rankSlice M θ := by
  have hup : ∀ x y, x ∈ rankSlice M θ → y ∈ rankSlice M θ →
      ZFSet.pfaUpairN e x y ∈ rankSlice M θ := fun x y hx hy ↦
    upair_mem_rankSlice hM hωθ hθ
      (pair_mem_rankSlice_card hM hωθ hθ hx he)
      (pair_mem_rankSlice_card hM hωθ hθ hy he)
  have hsing : ZFSet.singletonName e σ ∈ rankSlice M θ :=
    singleton_mem_rankSlice hM hωθ hθ (pair_mem_rankSlice_card hM hωθ hθ hσ he)
  exact hup _ _ hsing (hup _ _ hσ hτ)

private theorem uniformAllHead : ∀ (k : ℕ)
    {P : ∀ C : ZFClass.{u}, (Fin k → C) → Prop},
    UniformDef IsTransitiveClass.{u} k P →
    UniformDef IsTransitiveClass.{u} 0 (fun C _ ↦ ∀ xs : Fin k → C, P C xs)
  | 0, _, hP =>
    UniformDef.congr (fun _ _ y ↦
      ⟨fun h ↦ h y,
       fun h xs ↦ (show y = xs from funext fun i ↦ Fin.elim0 i) ▸ h⟩) hP
  | k + 1, P, hP => by
    have hAll : UniformDef IsTransitiveClass.{u} k
        (fun C ys ↦ ∀ a : C, P C (Matrix.vecCons a ys)) := UniformDef.all hP
    refine UniformDef.congr (fun C _ _ ↦ ?_) (uniformAllHead k hAll)
    constructor
    · intro h ys a
      exact h (Matrix.vecCons a ys)
    · intro h xs
      have hcons : Matrix.vecCons (xs 0) (fun i : Fin k ↦ xs i.succ) = xs :=
        funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
      exact hcons ▸ h (fun i ↦ xs i.succ) (xs 0)

private theorem ultCollapse_prod_mem_N {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam θ : Ordinal.{u}} {Psub U : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    (uc : UltCollapse M Psub U (rankSlice M θ))
    {a b : ZFSet.{u}} (haN : a ∈ uc.N) (hbN : b ∈ uc.N) :
    a.prod b ∈ uc.N := by
  have hDef : UniformDef IsTransitiveClass.{u} 0
      (fun C _ ↦ ∀ x y : C, ∃ p : C, p.1 = x.1.prod y.1) :=
    UniformDef.all <| UniformDef.all <| UniformDef.ex (uDef_isProd.relabel ![2, 1, 0])
  have hV : ∀ x y : setClass (rankSlice M θ),
      ∃ p : setClass (rankSlice M θ), p.1 = x.1.prod y.1 := fun x y ↦
    ⟨⟨x.1.prod y.1, prod_mem_rankSlice hM hωθ hθ x.2 y.2⟩, rfl⟩
  obtain ⟨p, hpEq⟩ :=
    (uc.elementary_rankSlice hM hU hωθ hθ hDef Fin.elim0).mp hV ⟨a, haN⟩ ⟨b, hbN⟩
  exact hpEq ▸ p.2

private theorem ultCollapse_pairName_mem_N {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam θ : Ordinal.{u}} {Psub U : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    (uc : UltCollapse M Psub U (rankSlice M θ))
    {e σ τ : ZFSet.{u}} (heN : e ∈ uc.N) (hσN : σ ∈ uc.N) (hτN : τ ∈ uc.N) :
    ZFSet.pfaPairN e σ τ ∈ uc.N := by
  have hDef : UniformDef IsTransitiveClass.{u} 0
      (fun C _ ↦ ∀ e x y : C, ∃ p : C, p.1 = ZFSet.pfaPairN e.1 x.1 y.1) :=
    UniformDef.all <| UniformDef.all <| UniformDef.all <|
      UniformDef.ex (uDef_isPairName.relabel ![3, 2, 1, 0])
  have hV : ∀ e x y : setClass (rankSlice M θ),
      ∃ p : setClass (rankSlice M θ), p.1 = ZFSet.pfaPairN e.1 x.1 y.1 := fun e x y ↦
    ⟨⟨ZFSet.pfaPairN e.1 x.1 y.1, pairName_mem_rankSlice hM hωθ hθ e.2 x.2 y.2⟩, rfl⟩
  obtain ⟨p, hpEq⟩ :=
    (uc.elementary_rankSlice hM hU hωθ hθ hDef Fin.elim0).mp hV ⟨e, heN⟩ ⟨σ, hσN⟩ ⟨τ, hτN⟩
  exact hpEq ▸ p.2

end RankSliceAndUltClosure

end ZFClass

open ZFClass

namespace PaperLib.SetTheory

section RankSliceAndUltClosure

/-- First-order Comprehension (Separation) transfers from `rankSlice M θ` into `uc.N` for any
uniformly definable predicate `R` with arbitrary parameters inside `uc.N`. -/
theorem UltCollapse.sep_mem_N {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam θ : Ordinal.{u}} {Psub U : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    (uc : UltCollapse M Psub U (rankSlice M θ))
    {k : ℕ} {R : ∀ C : ZFClass.{u}, (Fin (k + 1) → C) → Prop}
    (hR : UniformDef IsTransitiveClass.{u} (k + 1) R)
    (params : Fin k → setClass uc.N) {A : ZFSet.{u}} (hAN : A ∈ uc.N) :
    ∃ B ∈ uc.N, B ⊆ A ∧
      ∀ w (hwA : w ∈ A),
        w ∈ B ↔ R (setClass uc.N) (Matrix.vecCons ⟨w, uc.hNtr A hAN hwA⟩ params) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  have hVθM : rankSlice M θ ∈ M := hzf.pfa_rSlice_mem hθ.1
  have hVθtr : (rankSlice M θ).IsTransitive := rankSlice_isTransitive htr θ
  have hSepAt : UniformDef IsTransitiveClass.{u} (k + 1)
      (fun C xs ↦ ∃ B : C, ∀ w : C, w.1 ∈ B.1 ↔
        w.1 ∈ (xs 0).1 ∧ R C (Matrix.vecCons w (fun i ↦ xs i.succ))) := by
    let relab : Fin (k + 1) → Fin (k + 3) := Fin.cases 0 (fun i ↦ i.succ.succ.succ)
    refine UniformDef.congr (fun C _ xs ↦ ?_) <|
      UniformDef.ex <| UniformDef.all <|
        (UniformDef.of_mem (0 : Fin (k + 3)) 1).iff <|
        (UniformDef.of_mem (0 : Fin (k + 3)) 2).and (hR.relabel relab)
    refine exists_congr fun B ↦ forall_congr' fun w ↦ iff_congr Iff.rfl (and_congr_right fun _ ↦ ?_)
    have hEq : (Matrix.vecCons w (Matrix.vecCons B xs)) ∘ relab =
        Matrix.vecCons w (fun i : Fin k ↦ xs i.succ) := by
      funext i; refine Fin.cases rfl (fun j ↦ rfl) i
    simp only [hEq]
  have hSent := uniformAllHead (k + 1) hSepAt
  have hV : ∀ xs : Fin (k + 1) → setClass (rankSlice M θ),
      ∃ B : setClass (rankSlice M θ), ∀ w : setClass (rankSlice M θ), w.1 ∈ B.1 ↔
        w.1 ∈ (xs 0).1 ∧ R (setClass (rankSlice M θ)) (Matrix.vecCons w (fun i ↦ xs i.succ)) := by
    intro xs
    obtain ⟨ψ, hψ⟩ := hR.relativize
    let K : M := ⟨rankSlice M θ, hVθM⟩
    let relF : Fin (k + 2) → M ⊕ Fin 1 := Fin.cases (Sum.inl K)
      (Fin.cases (Sum.inr 0) fun i ↦ Sum.inl ⟨(xs i.succ).1, htr.mem_of_mem hVθM (xs i.succ).2⟩)
    let pred : ZFSet.{u} → Prop := fun w ↦
      (rankSlice M θ).IsTransitive ∧
      ∃ h : ∀ i : Fin (k + 1), (Matrix.vecCons w (fun j ↦ (xs j.succ).1) i) ∈ rankSlice M θ,
        R (setClass (rankSlice M θ)) (fun i ↦ ⟨_, h i⟩)
    have hModDef : ModelDef M 1 (fun ys ↦ pred (ys 0).1) := by
      refine ⟨ψ.relabel relF, fun ys ↦ ?_⟩
      rw [Formula.realize_relabel]
      have hArg : (Sum.elim id ys ∘ relF : Fin (k + 2) → M) =
          Matrix.vecCons K (Matrix.vecCons (ys 0)
            (fun i : Fin k ↦ ⟨(xs i.succ).1, htr.mem_of_mem hVθM (xs i.succ).2⟩)) := by
        funext j
        refine Fin.cases rfl (fun j' ↦ Fin.cases rfl (fun _ ↦ rfl) j') j
      rw [hArg, ← hψ M htr]
      have hSub : ∀ j : Fin (k + 1),
          ((Matrix.vecCons K (Matrix.vecCons (ys 0)
            (fun i : Fin k ↦ ⟨(xs i.succ).1, htr.mem_of_mem hVθM (xs i.succ).2⟩))) j.succ).1 =
            Matrix.vecCons (ys 0).1 (fun i ↦ (xs i.succ).1) j := fun j ↦
        Fin.cases rfl (fun _ ↦ rfl) j
      simp only [pred, K, Matrix.cons_val_zero]
      exact and_congr_right fun _ ↦
        ⟨fun ⟨h, hR'⟩ ↦ ⟨fun i ↦ (hSub i).symm ▸ h i, by
            have hEq : (fun i : Fin (k + 1) ↦
                (⟨Matrix.vecCons (ys 0).1 (fun j ↦ (xs j.succ).1) i, h i⟩ :
                  setClass (rankSlice M θ))) =
                (fun i : Fin (k + 1) ↦
                  (⟨((Matrix.vecCons K (Matrix.vecCons (ys 0)
                    (fun j : Fin k ↦ ⟨(xs j.succ).1, htr.mem_of_mem hVθM (xs j.succ).2⟩)))
                      i.succ).1, (hSub i).symm ▸ h i⟩ : setClass (rankSlice M θ))) :=
              funext fun i ↦ Subtype.ext (hSub i).symm
            exact hEq ▸ hR'⟩,
         fun ⟨h, hR'⟩ ↦ ⟨fun i ↦ hSub i ▸ h i, by
            have hEq : (fun i : Fin (k + 1) ↦
                (⟨((Matrix.vecCons K (Matrix.vecCons (ys 0)
                  (fun j : Fin k ↦ ⟨(xs j.succ).1, htr.mem_of_mem hVθM (xs j.succ).2⟩)))
                    i.succ).1, h i⟩ : setClass (rankSlice M θ))) =
                (fun i : Fin (k + 1) ↦
                  (⟨Matrix.vecCons (ys 0).1 (fun j ↦ (xs j.succ).1) i, hSub i ▸ h i⟩ :
                    setClass (rankSlice M θ))) :=
              funext fun i ↦ Subtype.ext (hSub i)
            exact hEq ▸ hR'⟩⟩
    have hA0M : (xs 0).1 ∈ M := (mem_rankSlice_iff.mp (xs 0).2).2
    let B := (xs 0).1.sep pred
    have hBM : B ∈ M := hModDef.sep_mem htr hzf.satisfiesComprehension hA0M
    have hBθ : B ∈ rankSlice M θ := by
      have hyrk : (xs 0).1.rank < θ := ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp (xs 0).2).1
      have hBrk : B.rank ≤ (xs 0).1.rank := ZFSet.subset_vonNeumann.mp fun w hw ↦
        ZFSet.mem_vonNeumann.mpr (ZFSet.rank_lt_of_mem (ZFSet.sep_subset hw))
      exact mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (hBrk.trans_lt hyrk), hBM⟩
    refine ⟨⟨B, hBθ⟩, fun w ↦ ?_⟩
    change w.1 ∈ (xs 0).1.sep pred ↔ _
    rw [ZFSet.mem_sep]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨_, h, hR'⟩
      have hEq : (fun i : Fin (k + 1) ↦
          (⟨Matrix.vecCons w.1 (fun j ↦ (xs j.succ).1) i, h i⟩ : setClass (rankSlice M θ))) =
          Matrix.vecCons w (fun i ↦ xs i.succ) :=
        funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
      exact hEq ▸ hR'
    · intro hR'
      refine ⟨hVθtr, fun i ↦ Fin.cases w.2 (fun j ↦ (xs j.succ).2) i, ?_⟩
      have hEq : (fun i : Fin (k + 1) ↦
          (⟨Matrix.vecCons w.1 (fun j ↦ (xs j.succ).1) i,
            Fin.cases w.2 (fun j ↦ (xs j.succ).2) i⟩ : setClass (rankSlice M θ))) =
          Matrix.vecCons w (fun i ↦ xs i.succ) :=
        funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
      exact hEq.symm ▸ hR'
  have hN := (uc.elementary_rankSlice hM hU hωθ hθ hSent Fin.elim0).mp hV
  obtain ⟨B, hB⟩ := hN (Matrix.vecCons ⟨A, hAN⟩ params)
  refine ⟨B.1, B.2, fun w hwB ↦ ((hB ⟨w, uc.hNtr B.1 B.2 hwB⟩).mp hwB).1, fun w hwA ↦ ?_⟩
  have h1 := hB ⟨w, uc.hNtr A hAN hwA⟩
  have hTail : (fun i : Fin k ↦ Matrix.vecCons ⟨A, hAN⟩ params i.succ) = params :=
    funext fun _ ↦ rfl
  simp only [Matrix.cons_val_zero, hTail, hwA, true_and] at h1
  exact h1

end RankSliceAndUltClosure

end PaperLib.SetTheory

namespace ZFClass

open PaperLib.SetTheory

/-! ### 2. Transfer of Stage-`κ` Iteration Operations to `uc.N` -/

section IterOpsTransfer

private theorem uDef_stageRestrict :
    UniformDef IsTransitiveClass.{u} 4
      (fun C xs ↦
        ∀ α ∈ (xs 1).1, ∀ Pα leα Qα leDotα : C,
          IsStageAt (xs 0).1 α Pα.1 leα.1 Qα.1 leDotα.1 →
          (∀ r ∈ (xs 2).1, ZFSet.IsZFPartialFunc r ∧ ZFSet.zfRestrict r α ∈ Pα.1) ∧
          (∀ r₁ ∈ (xs 2).1, ∀ r₂ ∈ (xs 2).1, ZFSet.pair r₁ r₂ ∈ (xs 3).1 →
            ZFSet.pair (ZFSet.zfRestrict r₁ α) (ZFSet.zfRestrict r₂ α) ∈ leα.1) ∧
          (∀ r ∈ (xs 2).1, ∀ τ : C, ZFSet.pair α τ.1 ∈ r →
            ∃ e c : C, e.1 = ∅ ∧ HasCheckName C Qα.1 c.1 ∧
              HasForcesMem C Pα.1 leα.1 e.1 τ.1 c.1) ∧
          (∀ r₁ ∈ (xs 2).1, ∀ r₂ ∈ (xs 2).1, ZFSet.pair r₁ r₂ ∈ (xs 3).1 →
            ∀ σ : C, ZFSet.pair α σ.1 ∈ r₂ →
              ∃ τ e r₁α pr : C, ZFSet.pair α τ.1 ∈ r₁ ∧
                e.1 = ∅ ∧ r₁α.1 = ZFSet.zfRestrict r₁ α ∧
                pr.1 = ZFSet.pfaPairN e.1 τ.1 σ.1 ∧
                HasForcesMem C Pα.1 leα.1 r₁α.1 pr.1 leDotα.1)) := by
  refine UniformDef.congr (fun C htr xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · intro h α hα Pα leα Qα leDotα hst
      obtain ⟨h1, h2, h3, h4⟩ := h α.1 hα Pα leα Qα leDotα hst
      refine ⟨fun r hr ↦ ?_, fun r₁ hr₁ r₂ hr₂ hle ↦ ?_, fun r hr τ hατ ↦ h3 r.1 hr τ hατ,
        fun r₁ hr₁ r₂ hr₂ hle σ hασ ↦ h4 r₁.1 hr₁ r₂.1 hr₂ hle σ hασ⟩
      · obtain ⟨hpf, hres⟩ := h1 r.1 hr
        exact ⟨hpf, ⟨ZFSet.zfRestrict r.1 α.1, htr.mem_of_mem Pα.2 hres⟩, rfl, hres⟩
      · have hle' := h2 r₁.1 hr₁ r₂.1 hr₂ hle
        exact ⟨⟨ZFSet.zfRestrict r₁.1 α.1, pfa_pairL_mem htr (htr.mem_of_mem leα.2 hle')⟩,
          ⟨ZFSet.zfRestrict r₂.1 α.1, pfa_pairR_mem htr (htr.mem_of_mem leα.2 hle')⟩,
          rfl, rfl, hle'⟩
    · intro h α hα Pα leα Qα leDotα hst
      obtain ⟨h1, h2, h3, h4⟩ := h ⟨α, htr.mem_of_mem (xs 1).2 hα⟩ hα Pα leα Qα leDotα hst
      refine ⟨fun r hr ↦ ?_, fun r₁ hr₁ r₂ hr₂ hle ↦ ?_, fun r hr τ hατ ↦ ?_,
        fun r₁ hr₁ r₂ hr₂ hle σ hασ ↦ ?_⟩
      · obtain ⟨hpf, u, hu, huP⟩ := h1 ⟨r, htr.mem_of_mem (xs 2).2 hr⟩ hr
        exact ⟨hpf, hu ▸ huP⟩
      · obtain ⟨u₁, u₂, hu₁, hu₂, hmem⟩ := h2 ⟨r₁, htr.mem_of_mem (xs 2).2 hr₁⟩ hr₁
          ⟨r₂, htr.mem_of_mem (xs 2).2 hr₂⟩ hr₂ hle
        exact hu₁ ▸ hu₂ ▸ hmem
      · exact h3 ⟨r, htr.mem_of_mem (xs 2).2 hr⟩ hr τ hατ
      · exact h4 ⟨r₁, htr.mem_of_mem (xs 2).2 hr₁⟩ hr₁ ⟨r₂, htr.mem_of_mem (xs 2).2 hr₂⟩ hr₂
          hle σ hασ) <|
    UniformDef.all <| (UniformDef.of_mem 0 2).imp <|
    UniformDef.all <| UniformDef.all <| UniformDef.all <| UniformDef.all <|
      (uDef_isStageAt.relabel ![5, 4, 3, 2, 1, 0]).imp <|
      (UniformDef.all <| (UniformDef.of_mem 0 8).imp <|
        (uDef_isPartialFunc.relabel ![0]).and <|
        UniformDef.ex <| (uDef_isRestrict.relabel ![1, 6, 0]).and (UniformDef.of_mem 0 5)).and <|
      (UniformDef.all <| (UniformDef.of_mem 0 8).imp <|
        UniformDef.all <| (UniformDef.of_mem 0 9).imp <|
          (uDef_pairMem.relabel ![1, 0, 10]).imp <|
          UniformDef.ex <| UniformDef.ex <|
            (uDef_isRestrict.relabel ![3, 8, 1]).and <|
            (uDef_isRestrict.relabel ![2, 8, 0]).and <|
            (uDef_pairMem.relabel ![1, 0, 6])).and <|
      (UniformDef.all <| (UniformDef.of_mem 0 8).imp <|
        UniformDef.all <| (uDef_pairMem.relabel ![6, 0, 1]).imp <|
          UniformDef.ex <| UniformDef.ex <|
            (uDef_isEmpty.relabel ![1]).and <|
            (uDef_hasCheckName.relabel ![5, 0]).and <|
            (uDef_hasForcesMem.relabel ![7, 6, 1, 2, 0])).and <|
      (UniformDef.all <| (UniformDef.of_mem 0 8).imp <|
        UniformDef.all <| (UniformDef.of_mem 0 9).imp <|
          (uDef_pairMem.relabel ![1, 0, 10]).imp <|
          UniformDef.all <| (uDef_pairMem.relabel ![7, 0, 1]).imp <|
            UniformDef.ex <| UniformDef.ex <| UniformDef.ex <| UniformDef.ex <|
              (uDef_pairMem.relabel ![11, 3, 6]).and <|
              (uDef_isEmpty.relabel ![2]).and <|
              (uDef_isRestrict.relabel ![6, 11, 1]).and <|
              (uDef_isPairName.relabel ![2, 3, 4, 0]).and <|
              (uDef_hasForcesMem.relabel ![10, 9, 1, 0, 7]))

private theorem uDef_stagePatch :
    UniformDef IsTransitiveClass.{u} 4
      (fun C xs ↦
        ∀ α ∈ (xs 1).1, ∀ Pα leα Qα leDotα : C,
          IsStageAt (xs 0).1 α Pα.1 leα.1 Qα.1 leDotα.1 →
          ∀ r ∈ (xs 2).1, ∀ s ∈ Pα.1,
            ZFSet.pair s (ZFSet.zfRestrict r α) ∈ leα.1 →
            ∃ r' ∈ (xs 2).1,
              ZFSet.zfRestrict r' α = s ∧
              (∀ τ, ZFSet.pair α τ ∈ r → ZFSet.pair α τ ∈ r') ∧
              ZFSet.pair r' r ∈ (xs 3).1 ∧ ZFSet.pair r' s ∈ (xs 3).1) := by
  refine UniformDef.congr (fun C htr xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · intro h α hα Pα leα Qα leDotα hst r hr s hs rα hrα hsle
      obtain ⟨r', hr', hres, hkeep, hrr, hrs⟩ :=
        h α.1 hα Pα leα Qα leDotα hst r.1 hr s.1 hs (hrα ▸ hsle)
      exact ⟨⟨r', htr.mem_of_mem (xs 2).2 hr'⟩, hr', hres.symm, fun τ hατ ↦ hkeep τ.1 hατ,
        hrr, hrs⟩
    · intro h α hα Pα leα Qα leDotα hst r hr s hs hsle
      obtain ⟨r', hr', hres, hkeep, hrr, hrs⟩ :=
        h ⟨α, htr.mem_of_mem (xs 1).2 hα⟩ hα Pα leα Qα leDotα hst
          ⟨r, htr.mem_of_mem (xs 2).2 hr⟩ hr ⟨s, htr.mem_of_mem Pα.2 hs⟩ hs
          ⟨ZFSet.zfRestrict r α, pfa_pairR_mem htr (htr.mem_of_mem leα.2 hsle)⟩ rfl hsle
      exact ⟨r'.1, hr', hres.symm,
        fun τ hατ ↦ hkeep ⟨τ, pfa_pairR_mem htr (htr.mem_of_mem (htr.mem_of_mem (xs 2).2 hr) hατ)⟩
          hατ, hrr, hrs⟩) <|
    UniformDef.all <| (UniformDef.of_mem 0 2).imp <|
    UniformDef.all <| UniformDef.all <| UniformDef.all <| UniformDef.all <|
      (uDef_isStageAt.relabel ![5, 4, 3, 2, 1, 0]).imp <|
      UniformDef.all <| (UniformDef.of_mem 0 8).imp <|
      UniformDef.all <| (UniformDef.of_mem 0 5).imp <|
      UniformDef.all <| (uDef_isRestrict.relabel ![2, 7, 0]).imp <|
        (uDef_pairMem.relabel ![1, 0, 5]).imp <|
        UniformDef.ex <| (UniformDef.of_mem 0 11).and <|
          (uDef_isRestrict.relabel ![0, 8, 2]).and <|
          (UniformDef.all <| (uDef_pairMem.relabel ![9, 0, 4]).imp
            (uDef_pairMem.relabel ![9, 0, 1])).and <|
          (uDef_pairMem.relabel ![0, 3, 12]).and
            (uDef_pairMem.relabel ![0, 2, 12])

private theorem uDef_stageOverwrite :
    UniformDef IsTransitiveClass.{u} 4
      (fun C xs ↦
        ∀ α ∈ (xs 1).1, ∀ Pα leα Qα leDotα : C,
          IsStageAt (xs 0).1 α Pα.1 leα.1 Qα.1 leDotα.1 →
          ∀ r ∈ (xs 2).1, ∀ s ∈ Pα.1,
            ZFSet.pair s (ZFSet.zfRestrict r α) ∈ leα.1 →
            ∀ a ∈ Qα.1, ∀ ca : C, HasCheckName C a ca.1 →
              (∀ τ : C, ZFSet.pair α τ.1 ∈ r →
                ∃ e pr : C, e.1 = ∅ ∧ pr.1 = ZFSet.pfaPairN e.1 ca.1 τ.1 ∧
                  HasForcesMem C Pα.1 leα.1 s pr.1 leDotα.1) →
              ∃ r' ∈ (xs 2).1,
                ZFSet.zfRestrict r' α = s ∧
                ZFSet.pair α ca.1 ∈ r' ∧
                ZFSet.pair r' r ∈ (xs 3).1 ∧ ZFSet.pair r' s ∈ (xs 3).1) := by
  refine UniformDef.congr (fun C htr xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · intro h α hα Pα leα Qα leDotα hst r hr s hs rα hrα hsle a ha ca hca hαle
      obtain ⟨r', hr', hres, hmem, hrr, hrs⟩ :=
        h α.1 hα Pα leα Qα leDotα hst r.1 hr s.1 hs (hrα ▸ hsle) a.1 ha ca hca hαle
      exact ⟨⟨r', htr.mem_of_mem (xs 2).2 hr'⟩, hr', hres.symm, hmem, hrr, hrs⟩
    · intro h α hα Pα leα Qα leDotα hst r hr s hs hsle a ha ca hca hαle
      obtain ⟨r', hr', hres, hmem, hrr, hrs⟩ :=
        h ⟨α, htr.mem_of_mem (xs 1).2 hα⟩ hα Pα leα Qα leDotα hst
          ⟨r, htr.mem_of_mem (xs 2).2 hr⟩ hr ⟨s, htr.mem_of_mem Pα.2 hs⟩ hs
          ⟨ZFSet.zfRestrict r α, pfa_pairR_mem htr (htr.mem_of_mem leα.2 hsle)⟩ rfl hsle
          ⟨a, htr.mem_of_mem Qα.2 ha⟩ ha ca hca hαle
      exact ⟨r'.1, hr', hres.symm, hmem, hrr, hrs⟩) <|
    UniformDef.all <| (UniformDef.of_mem 0 2).imp <|
    UniformDef.all <| UniformDef.all <| UniformDef.all <| UniformDef.all <|
      (uDef_isStageAt.relabel ![5, 4, 3, 2, 1, 0]).imp <|
      UniformDef.all <| (UniformDef.of_mem 0 8).imp <|
      UniformDef.all <| (UniformDef.of_mem 0 5).imp <|
      UniformDef.all <| (uDef_isRestrict.relabel ![2, 7, 0]).imp <|
        (uDef_pairMem.relabel ![1, 0, 5]).imp <|
        UniformDef.all <| (UniformDef.of_mem 0 5).imp <|
        UniformDef.all <| (uDef_hasCheckName.relabel ![1, 0]).imp <|
          (UniformDef.all <| (uDef_pairMem.relabel ![10, 0, 5]).imp <|
            UniformDef.ex <| UniformDef.ex <|
              (uDef_isEmpty.relabel ![1]).and <|
              (uDef_isPairName.relabel ![1, 3, 2, 0]).and <|
              (uDef_hasForcesMem.relabel ![11, 10, 6, 0, 8])).imp <|
          UniformDef.ex <| (UniformDef.of_mem 0 13).and <|
            (uDef_isRestrict.relabel ![0, 10, 4]).and <|
            (uDef_pairMem.relabel ![10, 1, 0]).and <|
            (uDef_pairMem.relabel ![0, 5, 14]).and
              (uDef_pairMem.relabel ![0, 4, 14])

/-- Package of stage-`κ` operations inside `uc.N` transferred from `F` in `rankSlice M θ`. -/
private theorem ultCollapse_iter_ops_at_kappa {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam θ : Ordinal.{u}} {Psub U : ZFSet.{u}}
    (hκ : M.IsModelSupercompact κ) (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hκθ : κ < θ) (hθ : M.IsInnerModelCardinal θ)
    (uc : UltCollapse M Psub U (rankSlice M θ))
    {om1 E ℓ F Q leMix : ZFSet.{u}}
    (hom1V : om1 ∈ rankSlice M κ) (hom1 : om1.IsOrdinal)
    (hEBij : ZFSet.IsZFBijection κ.toZFSet (rankSlice M κ) E)
    (hEθ : E ∈ rankSlice M θ) (hℓFunc : ZFSet.IsFunc κ.toZFSet (rankSlice M κ) ℓ)
    (hℓθ : ℓ ∈ rankSlice M θ) (hFθ : F ∈ rankSlice M θ)
    (hF : IsClassCSIter M om1 E ℓ κ.toZFSet F)
    (hℓHit : ZFSet.pair κ.toZFSet (ZFSet.pair Q leMix) ∈ uc.jApp ℓ)
    (hFPN : IsClassForcedProper (setClass uc.N)
      (csPoset F κ.toZFSet) (csLe F κ.toZFSet) Q leMix) :
    let P := csPoset F κ.toZFSet
    let le := csLe F κ.toZFSet
    let jP := uc.jApp P
    let jle := uc.jApp le
    ZFSet.IsZFForcingPoset jP jle ∅ ∧
    (∀ r ∈ jP, ZFSet.IsZFPartialFunc r ∧ ZFSet.zfRestrict r κ.toZFSet ∈ P) ∧
    (∀ r₁ ∈ jP, ∀ r₂ ∈ jP, ZFSet.pair r₁ r₂ ∈ jle →
      ZFSet.pair (ZFSet.zfRestrict r₁ κ.toZFSet) (ZFSet.zfRestrict r₂ κ.toZFSet) ∈ le) ∧
    (∀ r ∈ jP, ∀ τ, ZFSet.pair κ.toZFSet τ ∈ r →
      ForcesMem P le ∅ τ (ZFSet.checkName ∅ Q)) ∧
    (∀ r₁ ∈ jP, ∀ r₂ ∈ jP, ZFSet.pair r₁ r₂ ∈ jle →
      ∀ σ, ZFSet.pair κ.toZFSet σ ∈ r₂ →
        ∃ τ, ZFSet.pair κ.toZFSet τ ∈ r₁ ∧
          ForcesMem P le (ZFSet.zfRestrict r₁ κ.toZFSet)
            (ZFSet.pfaPairN ∅ τ σ) leMix) ∧
    (∀ r ∈ jP, ∀ s ∈ P, ZFSet.pair s (ZFSet.zfRestrict r κ.toZFSet) ∈ le →
      ∃ r' ∈ jP, ZFSet.zfRestrict r' κ.toZFSet = s ∧
        (∀ τ, ZFSet.pair κ.toZFSet τ ∈ r → ZFSet.pair κ.toZFSet τ ∈ r') ∧
        ZFSet.pair r' r ∈ jle ∧ ZFSet.pair r' s ∈ jle) ∧
    (∀ r ∈ jP, ∀ s ∈ P, ZFSet.pair s (ZFSet.zfRestrict r κ.toZFSet) ∈ le →
      ∀ a ∈ Q,
        (∀ τ, ZFSet.pair κ.toZFSet τ ∈ r →
          ForcesMem P le s (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) τ) leMix) →
        ∃ r' ∈ jP, ZFSet.zfRestrict r' κ.toZFSet = s ∧
          ZFSet.pair κ.toZFSet (ZFSet.checkName ∅ a) ∈ r' ∧
          ZFSet.pair r' r ∈ jle ∧ ZFSet.pair r' s ∈ jle) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  have hωθ : Ordinal.omega0 < θ := hκ.1.trans hκθ
  have hVθM := hzf.pfa_rSlice_mem hθ.1
  have hVθtr := rankSlice_isTransitive htr θ
  have hVtc := setClass_isTransitiveClass hVθtr
  have hempθ : (∅ : ZFSet.{u}) ∈ rankSlice M θ :=
    empty_mem_rankSlice hzf (Ordinal.omega0_pos.trans hωθ)
  have hκOrd : κ.toZFSet.IsOrdinal := ZFSet.isOrdinal_toZFSet κ
  have hκA : κ.toZFSet ∈ insert κ.toZFSet κ.toZFSet := ZFSet.mem_insert _ _
  have hκθV : κ.toZFSet ∈ rankSlice M θ := ord_mem_rankSlice hκ.2.1.1 hκθ
  have hEM : E ∈ M := (mem_rankSlice_iff.mp hEθ).2
  have hFM : F ∈ M := (mem_rankSlice_iff.mp hFθ).2
  have hEpf := hEBij.1.isZFPartialFunc
  have hEord : ∀ η ∈ ZFSet.pfaDm E, η.IsOrdinal := fun η hη ↦ by
    obtain ⟨y, hy⟩ := ZFSet.pfa_mem_dom_i.mp hη
    exact hκOrd.mem (ZFSet.pair_mem_prod.mp (hEBij.1.1 hy)).1
  have hPos := hF.isZFForcingPoset_and_isNamePoset hM (mem_rankSlice_iff.mp hom1V).2
    hEM hFM hom1 hκOrd hEpf hEord
  have hFκ := hF.isStageAt_self hκA
  have hvκθ := pfa_pairR_mem hVtc (hVθtr F hFθ hFκ)
  have hPθ : csPoset F κ.toZFSet ∈ rankSlice M θ := pfa_pairL_mem hVtc (pfa_pairL_mem hVtc hvκθ)
  have hleθ : csLe F κ.toZFSet ∈ rankSlice M θ := pfa_pairR_mem hVtc (pfa_pairL_mem hVtc hvκθ)
  have hJF := uc.isClassCSIter_jApp hM hκ hU hκθ hθ hom1V hom1 hEBij hEθ hℓFunc hℓθ hFθ hF
  obtain ⟨hPeq, hleeq⟩ :=
    uc.jApp_csPoset_kappa_eq hM hκ hU hκθ hθ hom1V hom1 hEBij hEθ hℓFunc hℓθ hFθ hF
  obtain ⟨hQeq, hleDeq⟩ :=
    uc.jApp_csStage_kappa_eq hM hκ hU hκθ hθ hom1V hom1 hEBij hEθ hℓFunc hℓθ hFθ hF hℓHit hFPN
  have hκMem : κ.toZFSet ∈ uc.jApp κ.toZFSet :=
    uc.kappa_mem_jApp_kappa hM hU hVθM hVθtr hκθV
  have hκAj : κ.toZFSet ∈ insert (uc.jApp κ.toZFSet) (uc.jApp κ.toZFSet) :=
    ZFSet.mem_insert_iff.mpr (.inr hκMem)
  have hStJκ : IsStageAt (uc.jApp F) κ.toZFSet
      (csPoset F κ.toZFSet) (csLe F κ.toZFSet) Q leMix := by
    rw [← hPeq, ← hleeq, ← hQeq, ← hleDeq]
    exact hJF.isStageAt_self hκAj
  obtain ⟨hPN, hleN, hQN, hleMixN⟩ := by
    have h := hJF.stage_mem hκAj
    rw [hPeq, hleeq, hQeq, hleDeq] at h; exact h
  have hjPos : ZFSet.IsZFForcingPoset (uc.jApp (csPoset F κ.toZFSet))
      (uc.jApp (csLe F κ.toZFSet)) ∅ := by
    have hje := uc.jApp_empty hM hU hVθM hVθtr hempθ
    have h1 := (uc.elementary_rankSlice hM hU hωθ hθ uDef_isForcingPoset
      ![⟨csPoset F κ.toZFSet, hPθ⟩, ⟨csLe F κ.toZFSet, hleθ⟩, ⟨∅, hempθ⟩]).mp (hPos _ hκA).1
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hje] using h1
  let hArg : Fin 4 → setClass (rankSlice M θ) :=
    ![⟨F, hFθ⟩, ⟨κ.toZFSet, hκθV⟩, ⟨csPoset F κ.toZFSet, hPθ⟩, ⟨csLe F κ.toZFSet, hleθ⟩]
  -- Transfer `uDef_stageRestrict` from `rankSlice M θ` to `uc.N`.
  have hResV : ∀ α ∈ κ.toZFSet, ∀ Pα leα Qα leDotα : setClass (rankSlice M θ),
      IsStageAt F α Pα.1 leα.1 Qα.1 leDotα.1 →
      (∀ r ∈ csPoset F κ.toZFSet, ZFSet.IsZFPartialFunc r ∧ ZFSet.zfRestrict r α ∈ Pα.1) ∧
      (∀ r₁ ∈ csPoset F κ.toZFSet, ∀ r₂ ∈ csPoset F κ.toZFSet,
        ZFSet.pair r₁ r₂ ∈ csLe F κ.toZFSet →
        ZFSet.pair (ZFSet.zfRestrict r₁ α) (ZFSet.zfRestrict r₂ α) ∈ leα.1) ∧
      (∀ r ∈ csPoset F κ.toZFSet, ∀ τ : setClass (rankSlice M θ), ZFSet.pair α τ.1 ∈ r →
        ∃ e c : setClass (rankSlice M θ), e.1 = ∅ ∧
          HasCheckName (setClass (rankSlice M θ)) Qα.1 c.1 ∧
          HasForcesMem (setClass (rankSlice M θ)) Pα.1 leα.1 e.1 τ.1 c.1) ∧
      (∀ r₁ ∈ csPoset F κ.toZFSet, ∀ r₂ ∈ csPoset F κ.toZFSet,
        ZFSet.pair r₁ r₂ ∈ csLe F κ.toZFSet →
        ∀ σ : setClass (rankSlice M θ), ZFSet.pair α σ.1 ∈ r₂ →
          ∃ τ e r₁α pr : setClass (rankSlice M θ), ZFSet.pair α τ.1 ∈ r₁ ∧
            e.1 = ∅ ∧ r₁α.1 = ZFSet.zfRestrict r₁ α ∧
            pr.1 = ZFSet.pfaPairN e.1 τ.1 σ.1 ∧
            HasForcesMem (setClass (rankSlice M θ)) Pα.1 leα.1 r₁α.1 pr.1 leDotα.1) := by
    intro α hα Pα leα Qα leDotα hst
    have hαA : α ∈ insert κ.toZFSet κ.toZFSet := ZFSet.mem_insert_iff.mpr (.inr hα)
    have hPαeq := csPoset_of_isStageAt hF.1 hst
    have hleαeq := csLe_of_isStageAt hF.1 hst
    have hQαeq := csStageQ_of_isStageAt hF.1 hst
    have hleDαeq := csStageLe_of_isStageAt hF.1 hst
    refine ⟨fun r hr ↦ ?_, fun r₁ hr₁ r₂ hr₂ hle ↦ ?_, fun r hr τ hατ ↦ ?_,
      fun r₁ hr₁ r₂ hr₂ hle σ hασ ↦ ?_⟩
    · exact ⟨((hF.mem_csPoset_iff hzf hFM hκOrd hκA).mp hr).2.1,
        hPαeq ▸ hF.zfRestrict_mem_csPoset hzf hFM hκOrd hαA hκA hr⟩
    · exact hleαeq ▸ hF.zfRestrict_pair_mem_csLe hzf hFM hκOrd hαA hκA hle
    · have hcQθ := checkName_mem_rankSlice hM hωθ hθ Qα.2
      have hfor := ((hF.mem_csPoset_iff hzf hFM hκOrd hκA).mp hr).2.2.2.2 α τ.1 hατ
      refine ⟨⟨∅, hempθ⟩, ⟨ZFSet.checkName ∅ Qα.1, hcQθ⟩, rfl,
        (hasCheckName_rankSlice_iff hM hωθ hθ Qα.2).mpr rfl,
        (hasForcesMem_rankSlice_iff hM hωθ hθ Pα.2 leα.2 τ.2 hcQθ).mpr ?_⟩
      simpa only [hPαeq, hleαeq, hQαeq] using hfor.2.2
    · obtain ⟨_, _, hord⟩ := (hF.pair_mem_csLe_iff hzf hFM hκOrd hκA).mp hle
      obtain ⟨τ, hατ, hfor⟩ := hord α σ.1 hασ
      have hτθ : τ ∈ rankSlice M θ := pfa_pairR_mem hVtc (hVθtr _ (hVθtr _ hPθ hr₁) hατ)
      have hr₁αθ : ZFSet.zfRestrict r₁ α ∈ rankSlice M θ :=
        hVθtr _ Pα.2 (hPαeq ▸ hF.zfRestrict_mem_csPoset hzf hFM hκOrd hαA hκA hr₁)
      have hprθ : ZFSet.pfaPairN ∅ τ σ.1 ∈ rankSlice M θ :=
        pairName_mem_rankSlice hM hωθ hθ hempθ hτθ σ.2
      refine ⟨⟨τ, hτθ⟩, ⟨∅, hempθ⟩, ⟨ZFSet.zfRestrict r₁ α, hr₁αθ⟩,
        ⟨ZFSet.pfaPairN ∅ τ σ.1, hprθ⟩, hατ, rfl, rfl, rfl,
        (hasForcesMem_rankSlice_iff hM hωθ hθ Pα.2 leα.2 hprθ leDotα.2).mpr ?_⟩
      simpa only [hPαeq, hleαeq, hleDαeq] using hfor
  have hResN := (uc.elementary_rankSlice hM hU hωθ hθ uDef_stageRestrict hArg).mp hResV
  obtain ⟨hRes1, hRes2, hRes3, hRes4⟩ :=
    hResN κ.toZFSet hκMem ⟨_, hPN⟩ ⟨_, hleN⟩ ⟨_, hQN⟩ ⟨_, hleMixN⟩ hStJκ
  -- Transfer `uDef_stagePatch` from `rankSlice M θ` to `uc.N`.
  have hPatV : ∀ α ∈ κ.toZFSet, ∀ Pα leα Qα leDotα : setClass (rankSlice M θ),
      IsStageAt F α Pα.1 leα.1 Qα.1 leDotα.1 →
      ∀ r ∈ csPoset F κ.toZFSet, ∀ s ∈ Pα.1,
        ZFSet.pair s (ZFSet.zfRestrict r α) ∈ leα.1 →
        ∃ r' ∈ csPoset F κ.toZFSet,
          ZFSet.zfRestrict r' α = s ∧
          (∀ τ, ZFSet.pair α τ ∈ r → ZFSet.pair α τ ∈ r') ∧
          ZFSet.pair r' r ∈ csLe F κ.toZFSet ∧ ZFSet.pair r' s ∈ csLe F κ.toZFSet := by
    intro α hα Pα leα Qα leDotα hst r hr s hs hsle
    have hαA : α ∈ insert κ.toZFSet κ.toZFSet := ZFSet.mem_insert_iff.mpr (.inr hα)
    have hαSub : α ⊆ κ.toZFSet := fun _ hz ↦ hκOrd.isTransitive α hα hz
    have hPαeq := csPoset_of_isStageAt hF.1 hst
    have hleαeq := csLe_of_isStageAt hF.1 hst
    have hs' : s ∈ csPoset F α := hPαeq.symm ▸ hs
    have hsle' : ZFSet.pair s (ZFSet.zfRestrict r α) ∈ csLe F α := hleαeq.symm ▸ hsle
    obtain ⟨_, hspf, hsdom, _, _⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hαA).mp hs'
    refine ⟨iterPatch s r α, hF.iterPatch_mem_csPoset hM hFM hκOrd hαA hκA hαSub hs' hr,
      zfRestrict_iterPatch_eq hspf hsdom,
      fun τ hατ ↦ pair_mem_iterPatch_iff.mpr (.inr ⟨hατ, ZFSet.mem_irrefl α⟩),
      hF.iterPatch_pair_mem_csLe hM hFM hκOrd hPos hαA hκA hαSub hs' hr hsle',
      hF.iterPatch_pair_mem_csLe_left hM hFM hκOrd (hPos α hαA).1 hαA hκA hαSub hs' hr⟩
  have hPatN := (uc.elementary_rankSlice hM hU hωθ hθ uDef_stagePatch hArg).mp hPatV
    κ.toZFSet hκMem ⟨_, hPN⟩ ⟨_, hleN⟩ ⟨_, hQN⟩ ⟨_, hleMixN⟩ hStJκ
  -- Transfer `uDef_stageOverwrite` from `rankSlice M θ` to `uc.N`.
  have hOvV : ∀ α ∈ κ.toZFSet, ∀ Pα leα Qα leDotα : setClass (rankSlice M θ),
      IsStageAt F α Pα.1 leα.1 Qα.1 leDotα.1 →
      ∀ r ∈ csPoset F κ.toZFSet, ∀ s ∈ Pα.1,
        ZFSet.pair s (ZFSet.zfRestrict r α) ∈ leα.1 →
        ∀ a ∈ Qα.1, ∀ ca : setClass (rankSlice M θ),
          HasCheckName (setClass (rankSlice M θ)) a ca.1 →
          (∀ τ : setClass (rankSlice M θ), ZFSet.pair α τ.1 ∈ r →
            ∃ e pr : setClass (rankSlice M θ), e.1 = ∅ ∧
              pr.1 = ZFSet.pfaPairN e.1 ca.1 τ.1 ∧
              HasForcesMem (setClass (rankSlice M θ)) Pα.1 leα.1 s pr.1 leDotα.1) →
          ∃ r' ∈ csPoset F κ.toZFSet,
            ZFSet.zfRestrict r' α = s ∧
            ZFSet.pair α ca.1 ∈ r' ∧
            ZFSet.pair r' r ∈ csLe F κ.toZFSet ∧
            ZFSet.pair r' s ∈ csLe F κ.toZFSet := by
    intro α hα Pα leα Qα leDotα hst r hr s hs hsle a ha ca hca hαle
    have hαA : α ∈ insert κ.toZFSet κ.toZFSet := ZFSet.mem_insert_iff.mpr (.inr hα)
    have hαSub : α ⊆ κ.toZFSet := fun _ hz ↦ hκOrd.isTransitive α hα hz
    have hPαeq := csPoset_of_isStageAt hF.1 hst
    have hleαeq := csLe_of_isStageAt hF.1 hst
    have hQαeq := csStageQ_of_isStageAt hF.1 hst
    have hleDαeq := csStageLe_of_isStageAt hF.1 hst
    have hs' : s ∈ csPoset F α := hPαeq.symm ▸ hs
    have hsle' : ZFSet.pair s (ZFSet.zfRestrict r α) ∈ csLe F α := hleαeq.symm ▸ hsle
    have ha' : a ∈ csStageQ F α := hQαeq.symm ▸ ha
    have hcaEq : ca.1 = ZFSet.checkName ∅ a := hca.eq
    obtain ⟨_, hspf, hsdom, _, _⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hαA).mp hs'
    let p₁ := iterPatch s r α
    have hp₁P : p₁ ∈ csPoset F κ.toZFSet :=
      hF.iterPatch_mem_csPoset hM hFM hκOrd hαA hκA hαSub hs' hr
    have hp₁Res : ZFSet.zfRestrict p₁ α = s := zfRestrict_iterPatch_eq hspf hsdom
    have hp₁r : ZFSet.pair p₁ r ∈ csLe F κ.toZFSet :=
      hF.iterPatch_pair_mem_csLe hM hFM hκOrd hPos hαA hκA hαSub hs' hr hsle'
    have hQαOrd := hF.csStageQ_isOrdinal hzf hEM hEord hαA
    have hσSpace : ZFSet.checkName ∅ a ∈ ordNameSpace M (csPoset F α) (csStageQ F α) :=
      checkName_mem_ordNameSpace hzf (hPos α hαA).1.1 hQαOrd (hF.stage_mem hαA).2.2.1 ha'
    have hσFor : ForcesMem (csPoset F α) (csLe F α) ∅
        (ZFSet.checkName ∅ a) (ZFSet.checkName ∅ (csStageQ F α)) :=
      (forcesMem_checkName_iff (hPos α hαA).1 (hPos α hαA).1.1).mpr ha'
    have hr'P : iterOverwrite p₁ α (ZFSet.checkName ∅ a) ∈ csPoset F κ.toZFSet :=
      hF.iterOverwrite_mem_csPoset hM hFM hκOrd hκA hα hp₁P hσSpace hσFor
    have hr'p₁ : ZFSet.pair (iterOverwrite p₁ α (ZFSet.checkName ∅ a)) p₁ ∈
        csLe F κ.toZFSet := by
      refine hF.iterOverwrite_pair_mem_csLe hM hFM hκOrd hPos hκA hα hp₁P hσSpace hσFor ?_
      intro τ hατ
      rw [hp₁Res]
      rcases pair_mem_iterPatch_iff.mp hατ with hαs | ⟨hαr, _⟩
      · exact (ZFSet.mem_irrefl α (hsdom (ZFSet.pfa_mem_dom_i.mpr ⟨τ, hαs⟩))).elim
      · have hτθ : τ ∈ rankSlice M θ := pfa_pairR_mem hVtc (hVθtr _ (hVθtr _ hPθ hr) hαr)
        obtain ⟨e, pr, he0, hprEq, hfm⟩ := hαle ⟨τ, hτθ⟩ hαr
        have hfm' := (hasForcesMem_rankSlice_iff hM hωθ hθ Pα.2 leα.2 pr.2 leDotα.2).mp hfm
        rw [hprEq, he0, hcaEq] at hfm'
        simpa only [hPαeq, hleαeq, hleDαeq] using hfm'
    have hr'Res : ZFSet.zfRestrict (iterOverwrite p₁ α (ZFSet.checkName ∅ a)) α = s := by
      rw [zfRestrict_iterOverwrite_self, hp₁Res]
    refine ⟨iterOverwrite p₁ α (ZFSet.checkName ∅ a), hr'P, hr'Res,
      hcaEq.symm ▸ pair_mem_iterOverwrite_iff.mpr (.inl ⟨rfl, rfl⟩),
      (hPos _ hκA).1.2.2.2.1 _ hr'P _ hp₁P _ hr hr'p₁ hp₁r,
      hF.pair_mem_csLe_of_zfRestrict hzf hFM hκOrd hαA hκA hαSub hr'P hs'
        (hr'Res.symm ▸ (hPos α hαA).1.2.2.1 s hs')⟩
  have hOvN := (uc.elementary_rankSlice hM hU hωθ hθ uDef_stageOverwrite hArg).mp hOvV
    κ.toZFSet hκMem ⟨_, hPN⟩ ⟨_, hleN⟩ ⟨_, hQN⟩ ⟨_, hleMixN⟩ hStJκ
  have heN : (∅ : ZFSet.{u}) ∈ uc.N :=
    uc.jApp_empty hM hU hVθM hVθtr hempθ ▸ uc.jApp_mem_N hempθ
  refine ⟨hjPos, hRes1, hRes2, ?_, ?_, hPatN, ?_⟩
  · intro r hr τ hατ
    have hτN : τ ∈ uc.N :=
      pfa_pairR_mem (setClass_isTransitiveClass uc.hNtr)
        (uc.hNtr r (uc.hNtr _ (uc.jApp_mem_N hPθ) hr) hατ)
    obtain ⟨e, c, he0, hc, hfm⟩ := hRes3 r hr ⟨τ, hτN⟩ hατ
    rw [he0] at hfm
    exact hc.eq ▸ (uc.hasForcesMem_N_iff hM hU hωθ hθ hPN hleN hτN c.2).mp hfm
  · intro r₁ hr₁ r₂ hr₂ hle σ hασ
    have hσN : σ ∈ uc.N :=
      pfa_pairR_mem (setClass_isTransitiveClass uc.hNtr)
        (uc.hNtr r₂ (uc.hNtr _ (uc.jApp_mem_N hPθ) hr₂) hασ)
    obtain ⟨τ, e, r₁α, pr, hατ, he0, hr₁α, hprEq, hfm⟩ :=
      hRes4 r₁ hr₁ r₂ hr₂ hle ⟨σ, hσN⟩ hασ
    have hprN : ZFSet.pfaPairN ∅ τ.1 σ ∈ uc.N := by
      rw [← he0, ← hprEq]; exact pr.2
    rw [hr₁α, hprEq, he0] at hfm
    exact ⟨τ.1, hατ, (uc.hasForcesMem_N_iff hM hU hωθ hθ hPN hleN hprN hleMixN).mp hfm⟩
  · intro r hr s hs hsle a ha hαle
    have haN : a ∈ uc.N := uc.hNtr _ hQN ha
    obtain ⟨hcaN, hcaIff⟩ := uc.checkName_mem_N_and_hasCheckName_iff hM hU hωθ hθ haN
    refine hOvN r hr s hs hsle a ha ⟨ZFSet.checkName ∅ a, hcaN⟩ ((hcaIff _).mpr rfl) ?_
    intro τ hατ
    have hprN : ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) τ.1 ∈ uc.N :=
      ultCollapse_pairName_mem_N hM hU hωθ hθ uc heN hcaN τ.2
    exact ⟨⟨∅, heN⟩, ⟨_, hprN⟩, rfl, rfl,
      (uc.hasForcesMem_N_iff hM hU hωθ hθ hPN hleN hprN hleMixN).mpr (hαle τ.1 hατ)⟩

end IterOpsTransfer

/-! ### 3. First-Order Forced Filter Base `HasForcedBase` -/

section ForcedBase

/-- `HasForcedBase C P le Q leDot om1 Ddot p₀` asserts inside a transitive class `C` that there
exists a relation `τ ∈ C` (`τ ⊆ Q × P`, `pair ∅ p₀ ∈ τ`) representing a forced centered base of
`(Q, leDot, ∅)` below `p₀` densely meeting every `ξ ∈ om1` slice of `Ddot`. -/
def HasForcedBase (C : ZFClass.{u}) (P le Q leDot om1 Ddot p₀ : ZFSet.{u}) : Prop :=
  ∃ τ ∈ C,
    τ ⊆ Q.prod P ∧
    ZFSet.pair (∅ : ZFSet.{u}) p₀ ∈ τ ∧
    (∀ a₁ ∈ Q, ∀ a₂ ∈ Q, ∀ p₁ ∈ P, ∀ p₂ ∈ P,
      ZFSet.pair a₁ p₁ ∈ τ → ZFSet.pair a₂ p₂ ∈ τ →
      ∀ r ∈ P, ZFSet.pair r p₀ ∈ le → ZFSet.pair r p₁ ∈ le → ZFSet.pair r p₂ ∈ le →
        ∃ r' ∈ P, ZFSet.pair r' r ∈ le ∧
          ∃ d ∈ Q, ZFSet.pair d r' ∈ τ ∧
            (∃ c₁ ∈ C, HasCheckName C (ZFSet.pair d a₁) c₁ ∧
              HasForcesMem C P le r' c₁ leDot) ∧
            (∃ c₂ ∈ C, HasCheckName C (ZFSet.pair d a₂) c₂ ∧
              HasForcesMem C P le r' c₂ leDot)) ∧
    (∀ ξ ∈ om1, ∀ r ∈ P, ZFSet.pair r p₀ ∈ le →
      ∃ r' ∈ P, ZFSet.pair r' r ∈ le ∧
        ∃ a ∈ Q, ZFSet.pair a r' ∈ τ ∧
          ∃ c ∈ C, HasCheckName C (ZFSet.pair ξ a) c ∧
            HasForcesMem C P le r' c Ddot)

@[simp]
theorem hasForcedBase_iff {C : ZFClass.{u}} {P le Q leDot om1 Ddot p₀ : ZFSet.{u}} :
    HasForcedBase C P le Q leDot om1 Ddot p₀ ↔
      ∃ τ ∈ C,
        τ ⊆ Q.prod P ∧
        ZFSet.pair (∅ : ZFSet.{u}) p₀ ∈ τ ∧
        (∀ a₁ ∈ Q, ∀ a₂ ∈ Q, ∀ p₁ ∈ P, ∀ p₂ ∈ P,
          ZFSet.pair a₁ p₁ ∈ τ → ZFSet.pair a₂ p₂ ∈ τ →
          ∀ r ∈ P, ZFSet.pair r p₀ ∈ le → ZFSet.pair r p₁ ∈ le → ZFSet.pair r p₂ ∈ le →
            ∃ r' ∈ P, ZFSet.pair r' r ∈ le ∧
              ∃ d ∈ Q, ZFSet.pair d r' ∈ τ ∧
                (∃ c₁ ∈ C, HasCheckName C (ZFSet.pair d a₁) c₁ ∧
                  HasForcesMem C P le r' c₁ leDot) ∧
                (∃ c₂ ∈ C, HasCheckName C (ZFSet.pair d a₂) c₂ ∧
                  HasForcesMem C P le r' c₂ leDot)) ∧
        (∀ ξ ∈ om1, ∀ r ∈ P, ZFSet.pair r p₀ ∈ le →
          ∃ r' ∈ P, ZFSet.pair r' r ∈ le ∧
            ∃ a ∈ Q, ZFSet.pair a r' ∈ τ ∧
              ∃ c ∈ C, HasCheckName C (ZFSet.pair ξ a) c ∧
                HasForcesMem C P le r' c Ddot) := Iff.rfl

private theorem uDef_hasPairCheckForce :
    UniformDef IsTransitiveClass.{u} 6
      (fun C xs ↦ ∃ c ∈ C, HasCheckName C (ZFSet.pair (xs 0).1 (xs 1).1) c ∧
        HasForcesMem C (xs 2).1 (xs 3).1 (xs 4).1 c (xs 5).1) :=
  UniformDef.congr (fun C htr xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · rintro ⟨c, hcC, hchk, hfm⟩
      have ⟨T, hTC, _, _, _, hprT, _, _, _, _⟩ := hchk
      exact ⟨⟨ZFSet.pair (xs 0).1 (xs 1).1, htr.mem_of_mem hTC hprT⟩, ⟨c, hcC⟩, rfl, hchk, hfm⟩
    · rintro ⟨pr, c, hpr, hchk, hfm⟩
      exact ⟨c.1, c.2, hpr ▸ hchk, hfm⟩) <|
    UniformDef.ex <| UniformDef.ex <|
      (uDef_isPair.relabel ![2, 3, 1]).and <|
      (uDef_hasCheckName.relabel ![1, 0]).and <|
      (uDef_hasForcesMem.relabel ![4, 5, 6, 0, 7])

/-- `HasForcedBase` is uniformly definable across all transitive classes. -/
theorem uDef_hasForcedBase :
    UniformDef IsTransitiveClass.{u} 7
      (fun C xs ↦ HasForcedBase C (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1
        (xs 4).1 (xs 5).1 (xs 6).1) := by
  refine UniformDef.congr (fun C htr xs ↦ by
    simp only [hasForcedBase_iff, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    constructor
    · rintro ⟨τ, hτC, hsub, he0, hdir, hden⟩
      refine ⟨⟨τ, hτC⟩, ?_, ?_, ?_, ?_⟩
      · intro w hw
        obtain ⟨a, ha, p, hp, hEq⟩ := ZFSet.mem_prod.mp (hsub hw)
        exact ⟨⟨a, htr.mem_of_mem (xs 2).2 ha⟩, ⟨p, htr.mem_of_mem (xs 0).2 hp⟩, ha, hp, hEq⟩
      · exact ⟨⟨∅, pfa_pairL_mem htr (htr.mem_of_mem hτC he0)⟩, rfl, he0⟩
      · intro a₁ ha₁ a₂ ha₂ p₁ hp₁ p₂ hp₂ h1 h2 r hr hr0 hr1 hr2
        obtain ⟨r', hr', hrr', d, hd, hdr', hc1, hc2⟩ :=
          hdir a₁.1 ha₁ a₂.1 ha₂ p₁.1 hp₁ p₂.1 hp₂ h1 h2 r.1 hr hr0 hr1 hr2
        exact ⟨⟨r', htr.mem_of_mem (xs 0).2 hr'⟩, hr', hrr',
          ⟨d, htr.mem_of_mem (xs 2).2 hd⟩, hd, hdr', hc1, hc2⟩
      · intro ξ hξ r hr hr0
        obtain ⟨r', hr', hrr', a, ha, har', hc⟩ := hden ξ.1 hξ r.1 hr hr0
        exact ⟨⟨r', htr.mem_of_mem (xs 0).2 hr'⟩, hr', hrr',
          ⟨a, htr.mem_of_mem (xs 2).2 ha⟩, ha, har', hc⟩
    · rintro ⟨τ, hsub, ⟨e, he0, heMem⟩, hdir, hden⟩
      refine ⟨τ.1, τ.2, ?_, he0 ▸ heMem, ?_, ?_⟩
      · intro w hw
        obtain ⟨a, p, ha, hp, hEq⟩ := hsub ⟨w, htr.mem_of_mem τ.2 hw⟩ hw
        change w = ZFSet.pair a.1 p.1 at hEq
        rw [hEq]
        exact ZFSet.pair_mem_prod.mpr ⟨ha, hp⟩
      · intro a₁ ha₁ a₂ ha₂ p₁ hp₁ p₂ hp₂ h1 h2 r hr hr0 hr1 hr2
        obtain ⟨r', hr', hrr', d, hd, hdr', hc1, hc2⟩ :=
          hdir ⟨a₁, htr.mem_of_mem (xs 2).2 ha₁⟩ ha₁ ⟨a₂, htr.mem_of_mem (xs 2).2 ha₂⟩ ha₂
            ⟨p₁, htr.mem_of_mem (xs 0).2 hp₁⟩ hp₁ ⟨p₂, htr.mem_of_mem (xs 0).2 hp₂⟩ hp₂ h1 h2
            ⟨r, htr.mem_of_mem (xs 0).2 hr⟩ hr hr0 hr1 hr2
        exact ⟨r'.1, hr', hrr', d.1, hd, hdr', hc1, hc2⟩
      · intro ξ hξ r hr hr0
        obtain ⟨r', hr', hrr', a, ha, har', hc⟩ :=
          hden ⟨ξ, htr.mem_of_mem (xs 4).2 hξ⟩ hξ ⟨r, htr.mem_of_mem (xs 0).2 hr⟩ hr hr0
        exact ⟨r'.1, hr', hrr', a.1, ha, har', hc⟩) <|
    UniformDef.ex <|
      (UniformDef.all <| (UniformDef.of_mem 0 1).imp <|
        UniformDef.ex <| UniformDef.ex <|
          (UniformDef.of_mem 1 6).and <| (UniformDef.of_mem 0 4).and
            (uDef_isPair.relabel ![1, 0, 2])).and <|
      (UniformDef.ex <| (uDef_isEmpty.relabel ![0]).and (uDef_pairMem.relabel ![0, 8, 1])).and <|
      (UniformDef.all <| (UniformDef.of_mem 0 4).imp <|
        UniformDef.all <| (UniformDef.of_mem 0 5).imp <|
        UniformDef.all <| (UniformDef.of_mem 0 4).imp <|
        UniformDef.all <| (UniformDef.of_mem 0 5).imp <|
          (uDef_pairMem.relabel ![3, 1, 4]).imp <|
          (uDef_pairMem.relabel ![2, 0, 4]).imp <|
          UniformDef.all <| (UniformDef.of_mem 0 6).imp <|
            (uDef_pairMem.relabel ![0, 12, 7]).imp <|
            (uDef_pairMem.relabel ![0, 2, 7]).imp <|
            (uDef_pairMem.relabel ![0, 1, 7]).imp <|
            UniformDef.ex <| (UniformDef.of_mem 0 7).and <|
              (uDef_pairMem.relabel ![0, 1, 8]).and <|
              UniformDef.ex <| (UniformDef.of_mem 0 10).and <|
                (uDef_pairMem.relabel ![0, 1, 7]).and <|
                (uDef_hasPairCheckForce.relabel ![0, 6, 8, 9, 1, 11]).and <|
                (uDef_hasPairCheckForce.relabel ![0, 5, 8, 9, 1, 11])).and <|
      (UniformDef.all <| (UniformDef.of_mem 0 6).imp <|
        UniformDef.all <| (UniformDef.of_mem 0 3).imp <|
          (uDef_pairMem.relabel ![0, 9, 4]).imp <|
          UniformDef.ex <| (UniformDef.of_mem 0 4).and <|
            (uDef_pairMem.relabel ![0, 1, 5]).and <|
            UniformDef.ex <| (UniformDef.of_mem 0 7).and <|
              (uDef_pairMem.relabel ![0, 1, 4]).and <|
              (uDef_hasPairCheckForce.relabel ![3, 0, 5, 6, 1, 10]))

end ForcedBase

/-! ### 4. Laver Reflection Theorem for `PFA` -/

section LaverReflection

private theorem uDef_tauBody :
    UniformDef IsTransitiveClass.{u} 8
      (fun C xs ↦
        ∃ a ∈ (xs 1).1, ∃ b : C, ∃ p ∈ (xs 2).1,
          ZFSet.pair a b.1 ∈ (xs 3).1 ∧
          (xs 0).1 = ZFSet.pair b.1 p ∧
          (a = ∅ ∨
            ∃ σ r ca pr e : C,
              ZFSet.pair (xs 4).1 σ.1 ∈ p ∧
              r.1 = ZFSet.zfRestrict p (xs 4).1 ∧
              HasCheckName C a ca.1 ∧
              e.1 = ∅ ∧
              pr.1 = ZFSet.pfaPairN e.1 σ.1 ca.1 ∧
              HasForcesMem C (xs 5).1 (xs 6).1 r.1 pr.1 (xs 7).1)) := by
  refine UniformDef.congr (fun C htr xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · rintro ⟨a, ha, b, p, hp, hab, hw, hcase⟩
      exact ⟨⟨a, htr.mem_of_mem (xs 1).2 ha⟩, ha, b, ⟨p, htr.mem_of_mem (xs 2).2 hp⟩, hp, hab, hw,
        hcase⟩
    · rintro ⟨a, ha, b, p, hp, hab, hw, hcase⟩
      exact ⟨a.1, ha, b, p.1, hp, hab, hw, hcase⟩) <|
    UniformDef.ex <| (UniformDef.of_mem 0 2).and <|
    UniformDef.ex <| UniformDef.ex <| (UniformDef.of_mem 0 5).and <|
      (uDef_pairMem.relabel ![2, 1, 6]).and <|
      (uDef_isPair.relabel ![1, 0, 3]).and <|
      ((uDef_isEmpty.relabel ![2]).or <|
        UniformDef.ex <| UniformDef.ex <| UniformDef.ex <| UniformDef.ex <| UniformDef.ex <|
          (uDef_pairMem.relabel ![12, 4, 5]).and <|
          (uDef_isRestrict.relabel ![5, 12, 3]).and <|
          (uDef_hasCheckName.relabel ![7, 2]).and <|
          (uDef_isEmpty.relabel ![0]).and <|
          (uDef_isPairName.relabel ![0, 4, 2, 1]).and <|
          (uDef_hasForcesMem.relabel ![13, 14, 3, 1, 15]))

/-- Helper: build the forced filter base `τ_N ∈ uc.N` and verify `HasForcedBase` inside `uc.N`. -/
private theorem hasForcedBase_in_ult {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam θ : Ordinal.{u}} {Psub U : ZFSet.{u}}
    (hκ : M.IsModelSupercompact κ) (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hκθ : κ < θ) (hθ : M.IsInnerModelCardinal θ)
    (uc : UltCollapse M Psub U (rankSlice M θ))
    {E ℓ F Q leMix Ddot p₀ : ZFSet.{u}}
    (hEBij : ZFSet.IsZFBijection κ.toZFSet (rankSlice M κ) E)
    (hEθ : E ∈ rankSlice M θ) (hℓFunc : ZFSet.IsFunc κ.toZFSet (rankSlice M κ) ℓ)
    (hℓθ : ℓ ∈ rankSlice M θ) (hFθ : F ∈ rankSlice M θ)
    (hF : IsClassCSIter M M.modelOmegaOne.toZFSet E ℓ κ.toZFSet F)
    (hQθ : Q ∈ rankSlice M θ) (hQrk : Q.rank + 3 < θ)
    (hQcard : M.modelCard (ZFSet.trcl {Q}) ≤ lam) (heQ : (∅ : ZFSet.{u}) ∈ Q)
    (hleMixθ : leMix ∈ rankSlice M θ) (hDdotθ : Ddot ∈ rankSlice M θ)
    (hFP : IsForcedProper M (csPoset F κ.toZFSet) (csLe F κ.toZFSet) Q leMix)
    (hp₀ : p₀ ∈ csPoset F κ.toZFSet)
    (hℓHit : ZFSet.pair κ.toZFSet (ZFSet.pair Q leMix) ∈ uc.jApp ℓ)
    (hFPN : IsClassForcedProper (setClass uc.N)
      (csPoset F κ.toZFSet) (csLe F κ.toZFSet) Q leMix)
    (hdense : ∀ ξ ∈ M.modelOmegaOne.toZFSet, ∀ q ∈ Q, ∀ s₁ ∈ csPoset F κ.toZFSet,
      ZFSet.pair s₁ p₀ ∈ csLe F κ.toZFSet →
      ∃ s₂ ∈ csPoset F κ.toZFSet, ZFSet.pair s₂ s₁ ∈ csLe F κ.toZFSet ∧
        ∃ a ∈ Q,
          ForcesMem (csPoset F κ.toZFSet) (csLe F κ.toZFSet) s₂
            (ZFSet.checkName ∅ (ZFSet.pair ξ a)) Ddot ∧
          ForcesMem (csPoset F κ.toZFSet) (csLe F κ.toZFSet) s₂
            (ZFSet.checkName ∅ (ZFSet.pair a q)) leMix) :
    HasForcedBase (setClass uc.N)
      (uc.jApp (csPoset F κ.toZFSet)) (uc.jApp (csLe F κ.toZFSet))
      (uc.jApp Q) (uc.jApp leMix) M.modelOmegaOne.toZFSet (uc.jApp Ddot) p₀ := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  let om1 := M.modelOmegaOne.toZFSet
  let P := csPoset F κ.toZFSet; let le := csLe F κ.toZFSet
  have hωθ : Ordinal.omega0 < θ := hκ.1.trans hκθ
  have hθpos : 0 < θ := Ordinal.omega0_pos.trans hωθ
  have hVθM := hzf.pfa_rSlice_mem hθ.1
  have hVθtr := rankSlice_isTransitive htr θ
  have hVtc := setClass_isTransitiveClass hVθtr
  have hempθ : (∅ : ZFSet.{u}) ∈ rankSlice M θ := empty_mem_rankSlice hzf hθpos
  have hom1V : om1 ∈ rankSlice M κ :=
    ord_mem_rankSlice hzf.pfa_omegaOne_spec.2.1.1 (hM.modelOmegaOne_lt_of_isModelSupercompact hκ)
  have hsubV : rankSlice M κ ⊆ rankSlice M θ := rankSlice_subset_of_le hκθ.le
  have hκOrd : κ.toZFSet.IsOrdinal := ZFSet.isOrdinal_toZFSet κ
  have hκA : κ.toZFSet ∈ insert κ.toZFSet κ.toZFSet := ZFSet.mem_insert _ _
  have hκθV : κ.toZFSet ∈ rankSlice M θ := ord_mem_rankSlice hκ.2.1.1 hκθ
  have hEM : E ∈ M := (mem_rankSlice_iff.mp hEθ).2
  have hFM : F ∈ M := (mem_rankSlice_iff.mp hFθ).2
  have hEpf := hEBij.1.isZFPartialFunc
  have hEord : ∀ η ∈ ZFSet.pfaDm E, η.IsOrdinal := fun η hη ↦ by
    obtain ⟨y, hy⟩ := ZFSet.pfa_mem_dom_i.mp hη
    exact hκOrd.mem (ZFSet.pair_mem_prod.mp (hEBij.1.1 hy)).1
  have hPos := hF.isZFForcingPoset_and_isNamePoset hM (mem_rankSlice_iff.mp hom1V).2
    hEM hFM (ZFSet.isOrdinal_toZFSet _) hκOrd hEpf hEord
  have hPκ := (hPos κ.toZFSet hκA).1
  have hPsubκ : P ⊆ rankSlice M κ :=
    hF.csPoset_kappa_subset_rankSlice hM hκ hom1V hEM hFM (ZFSet.isOrdinal_toZFSet _) hEBij hℓFunc
  have hFκ := hF.isStageAt_self hκA
  have hvκθ := pfa_pairR_mem hVtc (hVθtr F hFθ hFκ)
  have hPθ : P ∈ rankSlice M θ := pfa_pairL_mem hVtc (pfa_pairL_mem hVtc hvκθ)
  have hleθ : le ∈ rankSlice M θ := pfa_pairR_mem hVtc (pfa_pairL_mem hVtc hvκθ)
  have hjP_N : uc.jApp P ∈ uc.N := uc.jApp_mem_N hPθ
  have hjle_N : uc.jApp le ∈ uc.N := uc.jApp_mem_N hleθ
  have hjQ_N : uc.jApp Q ∈ uc.N := uc.jApp_mem_N hQθ
  have hjleMix_N : uc.jApp leMix ∈ uc.N := uc.jApp_mem_N hleMixθ
  have hjD_N : uc.jApp Ddot ∈ uc.N := uc.jApp_mem_N hDdotθ
  have heN : (∅ : ZFSet.{u}) ∈ uc.N :=
    uc.jApp_empty hM hU hVθM hVθtr hempθ ▸ uc.jApp_mem_N hempθ
  have hκMem : κ.toZFSet ∈ uc.jApp κ.toZFSet := uc.kappa_mem_jApp_kappa hM hU hVθM hVθtr hκθV
  have hκN : κ.toZFSet ∈ uc.N := uc.hNtr _ (uc.jApp_mem_N hκθV) hκMem
  have hJF := uc.isClassCSIter_jApp hM hκ hU hκθ hθ hom1V (ZFSet.isOrdinal_toZFSet _)
    hEBij hEθ hℓFunc hℓθ hFθ hF
  obtain ⟨hPeq, hleeq⟩ := uc.jApp_csPoset_kappa_eq hM hκ hU hκθ hθ hom1V
    (ZFSet.isOrdinal_toZFSet _) hEBij hEθ hℓFunc hℓθ hFθ hF
  obtain ⟨hQeq, hleDeq⟩ := uc.jApp_csStage_kappa_eq hM hκ hU hκθ hθ hom1V
    (ZFSet.isOrdinal_toZFSet _) hEBij hEθ hℓFunc hℓθ hFθ hF hℓHit hFPN
  have hPN : P ∈ uc.N := by
    dsimp only [P]; rw [← hPeq]; exact (hJF.stage_mem (ZFSet.mem_insert_iff.mpr (.inr hκMem))).1
  have hleN : le ∈ uc.N := by
    dsimp only [le]; rw [← hleeq]; exact (hJF.stage_mem (ZFSet.mem_insert_iff.mpr (.inr hκMem))).2.1
  have hQN : Q ∈ uc.N := by
    rw [← hQeq]; exact (hJF.stage_mem (ZFSet.mem_insert_iff.mpr (.inr hκMem))).2.2.1
  have hleMixN : leMix ∈ uc.N := by
    rw [← hleDeq]; exact (hJF.stage_mem (ZFSet.mem_insert_iff.mpr (.inr hκMem))).2.2.2
  have hejN : ZFSet.zfRestrict uc.j Q ∈ uc.N :=
    uc.zfRestrict_j_mem_N hM hU hθ.1 hθpos hQθ hQrk hQcard
  have hJfix : ∀ x ∈ rankSlice M κ, uc.jApp x = x := fun x hx ↦
    uc.jApp_eq_self_of_mem_rankSlice_kappa hM hκ hU hVθM hVθtr hx (hsubV hx)
  have hje : uc.jApp ∅ = ∅ := uc.jApp_empty hM hU hVθM hVθtr hempθ
  have hjp₀ : uc.jApp p₀ = p₀ := hJfix p₀ (hPsubκ hp₀)
  have hp₀jP : p₀ ∈ uc.jApp P := hjp₀ ▸
    (uc.jApp_mem_iff hM.isZFModel hU hVθM (hsubV (hPsubκ hp₀)) hPθ).mpr hp₀
  have hOps := ultCollapse_iter_ops_at_kappa hM hκ hU hκθ hθ uc hom1V
    (ZFSet.isOrdinal_toZFSet _) hEBij hEθ hℓFunc hℓθ hFθ hF hℓHit hFPN
  obtain ⟨hJP, hRes1, hRes2, hRes3, hRes4, hPatN, hOvN⟩ := hOps
  have hProdN : (uc.jApp Q).prod (uc.jApp P) ∈ uc.N :=
    ultCollapse_prod_mem_N hM hU hωθ hθ uc hjQ_N hjP_N
  let params : Fin 7 → setClass uc.N :=
    ![⟨Q, hQN⟩, ⟨uc.jApp P, hjP_N⟩, ⟨ZFSet.zfRestrict uc.j Q, hejN⟩,
      ⟨κ.toZFSet, hκN⟩, ⟨P, hPN⟩, ⟨le, hleN⟩, ⟨leMix, hleMixN⟩]
  obtain ⟨τ, hτN, hτsub, hτiff⟩ := uc.sep_mem_N hM hU hωθ hθ uDef_tauBody params hProdN
  have hEjIff : ∀ a b, ZFSet.pair a b ∈ ZFSet.zfRestrict uc.j Q ↔ a ∈ Q ∧ b = uc.jApp a := by
    intro a b
    rw [ZFSet.pair_mem_zfRestrict_iff]
    constructor
    · rintro ⟨hab, haQ⟩
      exact ⟨haQ, (ZFSet.zfApp_eq_of_pair_mem uc.hjFunc.isZFPartialFunc hab).symm⟩
    · rintro ⟨haQ, rfl⟩
      exact ⟨pair_zfApp_mem_of_isFunc uc.hjFunc (hVθtr Q hQθ haQ), haQ⟩
  have hMemτ : ∀ b p, ZFSet.pair b p ∈ τ ↔
      p ∈ uc.jApp P ∧ ∃ a ∈ Q, b = uc.jApp a ∧
        (a = ∅ ∨ ∃ σ, ZFSet.pair κ.toZFSet σ ∈ p ∧
          ForcesMem P le (ZFSet.zfRestrict p κ.toZFSet)
            (ZFSet.pfaPairN ∅ σ (ZFSet.checkName ∅ a)) leMix) := by
    intro b p
    constructor
    · intro hbp
      have hprod := hτsub hbp
      obtain ⟨hb, hp⟩ := ZFSet.pair_mem_prod.mp hprod
      obtain ⟨a, haQ, b', p', hp', hab, hEq, hcase⟩ := (hτiff _ hprod).mp hbp
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      have hba := ((hEjIff a b'.1).mp hab).2
      refine ⟨hp', a, haQ, hba, ?_⟩
      rcases hcase with rfl | ⟨σ, r, ca, pr, e, hκσ, hrEq, hca, he0, hprEq, hfm⟩
      · exact .inl rfl
      · right
        have hprN : ZFSet.pfaPairN ∅ σ.1 (ZFSet.checkName ∅ a) ∈ uc.N := by
          rw [← hca.eq, ← he0, ← hprEq]; exact pr.2
        rw [hrEq, hprEq, he0, hca.eq] at hfm
        exact ⟨σ.1, hκσ, (uc.hasForcesMem_N_iff hM hU hωθ hθ hPN hleN hprN hleMixN).mp hfm⟩
    · rintro ⟨hp, a, haQ, rfl, hcase⟩
      have haθ : a ∈ rankSlice M θ := hVθtr Q hQθ haQ
      have hbQ : uc.jApp a ∈ uc.jApp Q :=
        (uc.jApp_mem_iff hzf hU hVθM haθ hQθ).mpr haQ
      have hprod : ZFSet.pair (uc.jApp a) p ∈ (uc.jApp Q).prod (uc.jApp P) :=
        ZFSet.pair_mem_prod.mpr ⟨hbQ, hp⟩
      refine (hτiff _ hprod).mpr ⟨a, haQ, ⟨uc.jApp a, uc.jApp_mem_N haθ⟩, p, hp,
        (hEjIff a (uc.jApp a)).mpr ⟨haQ, rfl⟩, rfl, ?_⟩
      rcases hcase with rfl | ⟨σ, hκσ, hfm⟩
      · exact .inl rfl
      · right
        have hpN : p ∈ uc.N := uc.hNtr _ hjP_N hp
        have hσN : σ ∈ uc.N :=
          pfa_pairR_mem (setClass_isTransitiveClass uc.hNtr) (uc.hNtr p hpN hκσ)
        have hrN : ZFSet.zfRestrict p κ.toZFSet ∈ uc.N := uc.hNtr _ hPN (hRes1 p hp).2
        obtain ⟨hcaN, hcaIff⟩ :=
          uc.checkName_mem_N_and_hasCheckName_iff hM hU hωθ hθ (uc.hNtr Q hQN haQ)
        have hprN : ZFSet.pfaPairN ∅ σ (ZFSet.checkName ∅ a) ∈ uc.N :=
          ultCollapse_pairName_mem_N hM hU hωθ hθ uc heN hσN hcaN
        exact ⟨⟨σ, hσN⟩, ⟨ZFSet.zfRestrict p κ.toZFSet, hrN⟩, ⟨ZFSet.checkName ∅ a, hcaN⟩,
          ⟨ZFSet.pfaPairN ∅ σ (ZFSet.checkName ∅ a), hprN⟩, ⟨∅, heN⟩,
          hκσ, rfl, (hcaIff _).mpr rfl, rfl, rfl,
          (uc.hasForcesMem_N_iff hM hU hωθ hθ hPN hleN hprN hleMixN).mpr hfm⟩
  -- Helper: push `ForcesMem P le s (check (pair x y)) tgt` into `HasForcesMem uc.N jP jle r'`.
  have hPush : ∀ {s r' x y tgt : ZFSet.{u}},
      s ∈ P → r' ∈ uc.jApp P → ZFSet.pair r' s ∈ uc.jApp le →
      x ∈ rankSlice M θ → y ∈ rankSlice M θ → tgt ∈ rankSlice M θ →
      ForcesMem P le s (ZFSet.checkName ∅ (ZFSet.pair x y)) tgt →
      ∃ c ∈ uc.N, HasCheckName (setClass uc.N) (ZFSet.pair (uc.jApp x) (uc.jApp y)) c ∧
        HasForcesMem (setClass uc.N) (uc.jApp P) (uc.jApp le) r' c (uc.jApp tgt) := by
    intro s r' x y tgt hs hr' hr's hxθ hyθ htgtθ hfm
    have hsθ : s ∈ rankSlice M θ := hsubV (hPsubκ hs)
    have hxyθ : ZFSet.pair x y ∈ rankSlice M θ := pair_mem_rankSlice_card hM hωθ hθ hxθ hyθ
    have hcθ : ZFSet.checkName ∅ (ZFSet.pair x y) ∈ rankSlice M θ :=
      checkName_mem_rankSlice hM hωθ hθ hxyθ
    have hjfm := (uc.forcesMem_jApp_iff hM hU hωθ hθ hPθ hleθ hsθ hcθ htgtθ).mp hfm
    rw [hJfix s (hPsubκ hs), uc.checkName_jApp hM hU hωθ hθ hxyθ,
      uc.jApp_pair hM hU hVθM hVθtr hempθ hxyθ] at hjfm
    have hmono := ForcesMem.mono hJP hr' hr's hjfm
    have hjxyN : ZFSet.pair (uc.jApp x) (uc.jApp y) ∈ uc.N :=
      uc.pair_mem_N hM hU hωθ hθ (uc.jApp_mem_N hxθ) (uc.jApp_mem_N hyθ)
    obtain ⟨hcN, hcIff⟩ := uc.checkName_mem_N_and_hasCheckName_iff hM hU hωθ hθ hjxyN
    exact ⟨ZFSet.checkName ∅ (ZFSet.pair (uc.jApp x) (uc.jApp y)), hcN, (hcIff _).mpr rfl,
      (uc.hasForcesMem_N_iff hM hU hωθ hθ hjP_N hjle_N hcN (uc.jApp_mem_N htgtθ)).mpr hmono⟩
  -- Helper: reflexivity / directedness / density for `τ`.
  have hNP : IsNamePoset P le Q leMix := hFP.2.1
  have hp₀Res : ZFSet.zfRestrict p₀ κ.toZFSet = p₀ := by
    obtain ⟨_, hpf, hdom, _, _⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hκA).mp hp₀
    exact zfRestrict_eq_self_of_zfDom_subset hpf hdom
  refine ⟨τ, hτN, hτsub,
    (hMemτ ∅ p₀).mpr ⟨hp₀jP, ∅, heQ, hje.symm, .inl rfl⟩, ?_, ?_⟩
  · -- Directedness of `τ` below `p₀`.
    intro b₁ _ b₂ _ p₁ hp₁ p₂ hp₂ hb₁ hb₂ r hr _ hrp₁ hrp₂
    obtain ⟨_, a₁, ha₁Q, rfl, hcase₁⟩ := (hMemτ b₁ p₁).mp hb₁
    obtain ⟨_, a₂, ha₂Q, rfl, hcase₂⟩ := (hMemτ b₂ p₂).mp hb₂
    have ha₁θ : a₁ ∈ rankSlice M θ := hVθtr Q hQθ ha₁Q
    have ha₂θ : a₂ ∈ rankSlice M θ := hVθtr Q hQθ ha₂Q
    have hr₀P : ZFSet.zfRestrict r κ.toZFSet ∈ P := (hRes1 r hr).2
    have hrpf : ZFSet.IsZFPartialFunc r := (hRes1 r hr).1
    by_cases hκDom : ∃ τr, ZFSet.pair κ.toZFSet τr ∈ r
    · obtain ⟨τr, hκτr⟩ := hκDom
      have hτrQ : ForcesMem P le ∅ τr (ZFSet.checkName ∅ Q) := hRes3 r hr τr hκτr
      have hτrQ₀ : ForcesMem P le (ZFSet.zfRestrict r κ.toZFSet) τr (ZFSet.checkName ∅ Q) :=
        ForcesMem.mono hPκ hr₀P (hPκ.2.2.2.2 _ hr₀P) hτrQ
      have hStep : ∀ {p a : ZFSet.{u}}, p ∈ uc.jApp P → ZFSet.pair r p ∈ uc.jApp le →
          a ∈ Q →
          (a = ∅ ∨ ∃ σ, ZFSet.pair κ.toZFSet σ ∈ p ∧
            ForcesMem P le (ZFSet.zfRestrict p κ.toZFSet)
              (ZFSet.pfaPairN ∅ σ (ZFSet.checkName ∅ a)) leMix) →
          ForcesMem P le (ZFSet.zfRestrict r κ.toZFSet)
            (ZFSet.pfaPairN ∅ τr (ZFSet.checkName ∅ a)) leMix := by
        intro p a hp hrp haQ hcase
        rcases hcase with rfl | ⟨σ, hκσ, hfm⟩
        · exact hNP.forcesMem_top hPκ hτrQ₀
        · obtain ⟨τ', hκτ', hτ'σ⟩ := hRes4 r hr p hp hrp σ hκσ
          have hEqτ : τ' = τr := hrpf.2 κ.toZFSet τ' τr hκτ' hκτr
          subst hEqτ
          have hσQ := ForcesMem.mono hPκ hr₀P (hPκ.2.2.2.2 _ hr₀P) (hRes3 p hp σ hκσ)
          have hrpRes := hRes2 r hr p hp hrp
          have hfm' := ForcesMem.mono hPκ hr₀P hrpRes hfm
          have haQfor : ForcesMem P le (ZFSet.zfRestrict r κ.toZFSet)
              (ZFSet.checkName ∅ a) (ZFSet.checkName ∅ Q) :=
            (forcesMem_checkName_iff hPκ hr₀P).mpr haQ
          exact hNP.forcesMem_trans hPκ hτrQ₀ hσQ haQfor hτ'σ hfm'
      have hle1 := hStep hp₁ hrp₁ ha₁Q hcase₁
      have hle2 := hStep hp₂ hrp₂ ha₂Q hcase₂
      obtain ⟨s, hsP, hsr₀, d, hdQ, hEqd⟩ :=
        forcesMem_checkName_left hτrQ (ZFSet.zfRestrict r κ.toZFSet) hr₀P
          (hPκ.2.2.2.2 _ hr₀P)
      have hdθ : d ∈ rankSlice M θ := hVθtr Q hQθ hdQ
      have hCongr : ∀ {a : ZFSet.{u}},
          ForcesMem P le (ZFSet.zfRestrict r κ.toZFSet)
            (ZFSet.pfaPairN ∅ τr (ZFSet.checkName ∅ a)) leMix →
          ForcesMem P le s (ZFSet.checkName ∅ (ZFSet.pair d a)) leMix := fun hfm ↦ by
        rw [ZFSet.checkName_pair]
        exact ForcesMem.congr_left hPκ
          (forcesEq_pairName hPκ hEqd (forcesEq_refl hPκ hsP))
          (ForcesMem.mono hPκ hsP hsr₀ hfm)
      have hda1 := hCongr hle1
      have hda2 := hCongr hle2
      obtain ⟨r', hr'P, hr'Res, hr'Keep, hr'r, hr's⟩ := hPatN r hr s hsP hsr₀
      have hτrd : ForcesMem P le s (ZFSet.pfaPairN ∅ τr (ZFSet.checkName ∅ d)) leMix := by
        have hrefl := ForcesMem.mono hPκ hsP (hPκ.2.2.2.2 s hsP) (hNP.2.2.1 d hdQ)
        rw [ZFSet.checkName_pair] at hrefl
        exact ForcesMem.congr_left hPκ
          (forcesEq_pairName hPκ hEqd.symm (forcesEq_refl hPκ hsP)) hrefl
      refine ⟨r', hr'P, hr'r, uc.jApp d,
        (uc.jApp_mem_iff hzf hU hVθM hdθ hQθ).mpr hdQ,
        (hMemτ _ _).mpr ⟨hr'P, d, hdQ, rfl, .inr ⟨τr, hr'Keep τr hκτr, hr'Res.symm ▸ hτrd⟩⟩,
        hPush hsP hr'P hr's hdθ ha₁θ hleMixθ hda1,
        hPush hsP hr'P hr's hdθ ha₂θ hleMixθ hda2⟩
    · have haEq0 : ∀ {p a : ZFSet.{u}}, p ∈ uc.jApp P → ZFSet.pair r p ∈ uc.jApp le →
          (a = ∅ ∨ ∃ σ, ZFSet.pair κ.toZFSet σ ∈ p ∧
            ForcesMem P le (ZFSet.zfRestrict p κ.toZFSet)
              (ZFSet.pfaPairN ∅ σ (ZFSet.checkName ∅ a)) leMix) → a = ∅ := by
        intro p a hp hrp hcase
        rcases hcase with h0 | ⟨σ, hκσ, _⟩
        · exact h0
        · obtain ⟨τ', hκτ', _⟩ := hRes4 r hr p hp hrp σ hκσ
          exact (hκDom ⟨τ', hκτ'⟩).elim
      have h10 := haEq0 hp₁ hrp₁ hcase₁
      have h20 := haEq0 hp₂ hrp₂ hcase₂
      subst h10; subst h20
      have hrefl0 : ForcesMem P le ∅ (ZFSet.checkName ∅ (ZFSet.pair ∅ ∅)) leMix :=
        hNP.2.2.1 ∅ heQ
      have hsr' : ZFSet.pair r ∅ ∈ uc.jApp le := hJP.2.2.2.2 r hr
      refine ⟨r, hr, hJP.2.2.1 r hr, uc.jApp ∅,
        (uc.jApp_mem_iff hzf hU hVθM hempθ hQθ).mpr heQ,
        (hMemτ _ _).mpr ⟨hr, ∅, heQ, rfl, .inl rfl⟩,
        hPush hPκ.1 hr hsr' hempθ hempθ hleMixθ hrefl0,
        hPush hPκ.1 hr hsr' hempθ hempθ hleMixθ hrefl0⟩
  · -- Density meeting of `τ` below `p₀`.
    intro ξ hξom1 r hr hrp₀
    have hξκ : ξ ∈ rankSlice M κ := rankSlice_isTransitive htr κ om1 hom1V hξom1
    have hξθ : ξ ∈ rankSlice M θ := hsubV hξκ
    have hr₀P : ZFSet.zfRestrict r κ.toZFSet ∈ P := (hRes1 r hr).2
    have hrpf : ZFSet.IsZFPartialFunc r := (hRes1 r hr).1
    have hr₀p₀ : ZFSet.pair (ZFSet.zfRestrict r κ.toZFSet) p₀ ∈ le := by
      have h := hRes2 r hr p₀ hp₀jP hrp₀
      rwa [hp₀Res] at h
    have hDec : ∃ s₁ ∈ P, ZFSet.pair s₁ (ZFSet.zfRestrict r κ.toZFSet) ∈ le ∧
        ∃ q ∈ Q, ∀ τ, ZFSet.pair κ.toZFSet τ ∈ r →
          ForcesEq P le s₁ τ (ZFSet.checkName ∅ q) := by
      by_cases hκDom : ∃ τr, ZFSet.pair κ.toZFSet τr ∈ r
      · obtain ⟨τr, hκτr⟩ := hκDom
        obtain ⟨s₁, hs₁P, hs₁r₀, q, hqQ, hEq⟩ :=
          forcesMem_checkName_left (hRes3 r hr τr hκτr) (ZFSet.zfRestrict r κ.toZFSet) hr₀P
            (hPκ.2.2.2.2 _ hr₀P)
        exact ⟨s₁, hs₁P, hs₁r₀, q, hqQ, fun τ hκτ ↦ hrpf.2 κ.toZFSet τ τr hκτ hκτr ▸ hEq⟩
      · exact ⟨ZFSet.zfRestrict r κ.toZFSet, hr₀P, hPκ.2.2.1 _ hr₀P, ∅, heQ,
          fun τ hκτ ↦ (hκDom ⟨τ, hκτ⟩).elim⟩
    obtain ⟨s₁, hs₁P, hs₁r₀, q, hqQ, hDecτ⟩ := hDec
    have hs₁p₀ : ZFSet.pair s₁ p₀ ∈ le := hPκ.2.2.2.1 s₁ hs₁P _ hr₀P p₀ hp₀ hs₁r₀ hr₀p₀
    obtain ⟨s₂, hs₂P, hs₂s₁, a, haQ, hfmD, hfmLe⟩ := hdense ξ hξom1 q hqQ s₁ hs₁P hs₁p₀
    have hs₂r₀ : ZFSet.pair s₂ (ZFSet.zfRestrict r κ.toZFSet) ∈ le :=
      hPκ.2.2.2.1 s₂ hs₂P s₁ hs₁P _ hr₀P hs₂s₁ hs₁r₀
    have haθ : a ∈ rankSlice M θ := hVθtr Q hQθ haQ
    obtain ⟨r', hr'P, hr'Res, hκa, hr'r, hr's₂⟩ := hOvN r hr s₂ hs₂P hs₂r₀ a haQ fun τ hκτ ↦ by
      have hEqτ := ForcesEq.mono hPκ hs₂P hs₂s₁ (hDecτ τ hκτ)
      rw [ZFSet.checkName_pair] at hfmLe
      exact ForcesMem.congr_left hPκ
        (forcesEq_pairName hPκ (forcesEq_refl hPκ hs₂P) hEqτ.symm) hfmLe
    have hrefla : ForcesMem P le s₂
        (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) (ZFSet.checkName ∅ a)) leMix := by
      have h := ForcesMem.mono hPκ hs₂P (hPκ.2.2.2.2 s₂ hs₂P) (hNP.2.2.1 a haQ)
      rwa [ZFSet.checkName_pair] at h
    have hPushD := hPush hs₂P hr'P hr's₂ hξθ haθ hDdotθ hfmD
    rw [hJfix ξ hξκ] at hPushD
    exact ⟨r', hr'P, hr'r, uc.jApp a, (uc.jApp_mem_iff hzf hU hVθM haθ hQθ).mpr haQ,
      (hMemτ _ _).mpr ⟨hr'P, a, haQ, rfl, .inr ⟨ZFSet.checkName ∅ a, hκa, hr'Res.symm ▸ hrefla⟩⟩,
      hPushD⟩

/-- **Laver Reflection for `PFA`**: along the length-`κ` countable-support Laver-bookkeeping proper
iteration `F`, any forced-proper ordinal poset `(Q, leMix, ∅)` and name `Ddot` whose `ω₁`-many
slices are densely forced below `p₀` admit a forced centered filter base `τ ∈ M` (`τ ⊆ Q × P`). -/
theorem IsClassCSIter.exists_hasForcedBase {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ) {E ℓ F : ZFSet.{u}}
    (hEM : E ∈ M) (hℓM : ℓ ∈ M) (hFM : F ∈ M)
    (hEBij : ZFSet.IsZFBijection κ.toZFSet (rankSlice M κ) E)
    (hℓFunc : ZFSet.IsFunc κ.toZFSet (rankSlice M κ) ℓ)
    (hℓGuess : ∀ lam : Ordinal.{u}, κ ≤ lam → M.IsInnerModelCardinal lam →
      ∀ x ∈ M, M.modelCard (ZFSet.trcl {x}) ≤ lam →
        ∃ Psub U : ZFSet.{u}, M.IsSupercompactMeasure κ lam Psub U ∧
          ∀ V ∈ M, V.IsTransitive → ℓ ∈ V → κ.toZFSet ∈ V → x ∈ V → (∅ : ZFSet.{u}) ∈ V →
            ∀ uc : UltCollapse M Psub U V, ZFSet.pair κ.toZFSet x ∈ uc.jApp ℓ)
    (hF : IsClassCSIter M M.modelOmegaOne.toZFSet E ℓ κ.toZFSet F)
    {Q leMix Ddot p₀ : ZFSet.{u}}
    (hQM : Q ∈ M) (hQ : Q.IsOrdinal) (heQ : (∅ : ZFSet.{u}) ∈ Q)
    (hleMixM : leMix ∈ M) (hDdotM : Ddot ∈ M)
    (hFP : IsForcedProper M (csPoset F κ.toZFSet) (csLe F κ.toZFSet) Q leMix)
    (hp₀ : p₀ ∈ csPoset F κ.toZFSet)
    (hdense : ∀ ξ ∈ M.modelOmegaOne.toZFSet, ∀ q ∈ Q, ∀ s₁ ∈ csPoset F κ.toZFSet,
      ZFSet.pair s₁ p₀ ∈ csLe F κ.toZFSet →
      ∃ s₂ ∈ csPoset F κ.toZFSet, ZFSet.pair s₂ s₁ ∈ csLe F κ.toZFSet ∧
        ∃ a ∈ Q,
          ForcesMem (csPoset F κ.toZFSet) (csLe F κ.toZFSet) s₂
            (ZFSet.checkName ∅ (ZFSet.pair ξ a)) Ddot ∧
          ForcesMem (csPoset F κ.toZFSet) (csLe F κ.toZFSet) s₂
            (ZFSet.checkName ∅ (ZFSet.pair a q)) leMix) :
    let P := csPoset F κ.toZFSet
    let le := csLe F κ.toZFSet
    ∃ τ ∈ M,
      τ ⊆ Q.prod P ∧
      ZFSet.pair (∅ : ZFSet.{u}) p₀ ∈ τ ∧
      (∀ a₁ ∈ Q, ∀ a₂ ∈ Q, ∀ p₁ ∈ P, ∀ p₂ ∈ P,
        ZFSet.pair a₁ p₁ ∈ τ → ZFSet.pair a₂ p₂ ∈ τ →
        ∀ r ∈ P, ZFSet.pair r p₀ ∈ le → ZFSet.pair r p₁ ∈ le → ZFSet.pair r p₂ ∈ le →
          ∃ r' ∈ P, ZFSet.pair r' r ∈ le ∧
            ∃ d ∈ Q, ZFSet.pair d r' ∈ τ ∧
              ForcesMem P le r' (ZFSet.checkName ∅ (ZFSet.pair d a₁)) leMix ∧
              ForcesMem P le r' (ZFSet.checkName ∅ (ZFSet.pair d a₂)) leMix) ∧
      (∀ ξ ∈ M.modelOmegaOne.toZFSet, ∀ r ∈ P, ZFSet.pair r p₀ ∈ le →
        ∃ r' ∈ P, ZFSet.pair r' r ∈ le ∧
          ∃ a ∈ Q, ZFSet.pair a r' ∈ τ ∧
            ForcesMem P le r' (ZFSet.checkName ∅ (ZFSet.pair ξ a)) Ddot) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  let P := csPoset F κ.toZFSet; let le := csLe F κ.toZFSet
  let om1 := M.modelOmegaOne.toZFSet
  have hκA : κ.toZFSet ∈ insert κ.toZFSet κ.toZFSet := ZFSet.mem_insert _ _
  obtain ⟨hPM, hleM, _, _⟩ := hF.stage_mem hκA
  have hp₀M : p₀ ∈ M := htr.mem_of_mem hPM hp₀
  have hom1M : om1 ∈ M := hzf.pfa_omegaOne_spec.2.1.1
  have hωM : Ordinal.omega0.toZFSet ∈ M := hzf.pfa_omega0_mem
  have hpsM : properSliceSet Q ∈ M := properSliceSet_mem_of_isOrdinal hzf hQ hQM
  have hps1M : (properSliceOrd Q + 1).toZFSet ∈ M := by
    rw [Ordinal.toZFSet_add_one]; exact hrud.insert_mem hpsM hpsM
  have hKM : nameSlice M P (properSliceOrd Q) ∈ M := hzf.nameSlice_mem hPM hpsM
  obtain ⟨Fns, hFnsM, hFnsPf, hFnsDom, _, hFnsApp, _⟩ := hzf.exists_nameSlice_witness hPM hpsM
  have hQLM : ZFSet.pair Q leMix ∈ M := hrud.pair_mem hQM hleMixM
  let pack : ZFSet.{u} :=
    {E, ℓ, F, Q, leMix, ZFSet.pair Q leMix, Ddot, P, le, p₀, κ.toZFSet, om1,
      Ordinal.omega0.toZFSet, properSliceSet Q, (properSliceOrd Q + 1).toZFSet,
      nameSlice M P (properSliceOrd Q), Fns}
  have hpackM : pack ∈ M :=
    hrud.insert_mem hEM <| hrud.insert_mem hℓM <| hrud.insert_mem hFM <| hrud.insert_mem hQM <|
    hrud.insert_mem hleMixM <| hrud.insert_mem hQLM <| hrud.insert_mem hDdotM <|
    hrud.insert_mem hPM <| hrud.insert_mem hleM <| hrud.insert_mem hp₀M <|
    hrud.insert_mem hκ.2.1.1 <| hrud.insert_mem hom1M <| hrud.insert_mem hωM <|
    hrud.insert_mem hpsM <| hrud.insert_mem hps1M <| hrud.insert_mem hKM <|
    hrud.singleton_mem hFnsM
  have hTpackM : ZFSet.trcl pack ∈ M := hzf.trcl_mem hpackM
  let lam := max κ (M.modelCard (ZFSet.trcl pack))
  have hκlam : κ ≤ lam := le_max_left _ _
  have hlamCard : M.IsInnerModelCardinal lam := by
    dsimp only [lam]
    rcases le_total κ (M.modelCard (ZFSet.trcl pack)) with h | h
    · rw [max_eq_right h]; exact hM.isInnerModelCardinal_modelCard hTpackM
    · rw [max_eq_left h]; exact hκ.2.1
  have hcardLe : ∀ x ∈ pack, M.modelCard (ZFSet.trcl {x}) ≤ lam := fun x hx ↦ by
    have hxM := htr.mem_of_mem hpackM hx
    have hsub : ZFSet.trcl {x} ⊆ ZFSet.trcl pack :=
      ZFSet.trcl_subset_of_isTransitive (ZFSet.isTransitive_trcl pack) fun z hz ↦
        ZFSet.subset_trcl pack (ZFSet.mem_singleton.mp hz ▸ hx)
    exact (hM.modelCard_le_of_subset (hzf.trcl_mem (hrud.singleton_mem hxM)) hTpackM hsub).trans
      (le_max_right _ _)
  obtain ⟨Psub, U, hU, hHit⟩ :=
    hℓGuess lam hκlam hlamCard (ZFSet.pair Q leMix) hQLM (hcardLe _ (by simp [pack]))
  let μ := max κ (pack.rank + 5)
  have hpack5M : (pack.rank + 5).toZFSet ∈ M := by
    have h1 := hzf.pfa_rank_mem hpackM
    have hEq : pack.rank + 5 = pack.rank + 1 + 1 + 1 + 1 + 1 := by
      simp only [add_assoc]; congr 1; exact_mod_cast (by decide : 5 = 1 + (1 + (1 + (1 + 1))))
    rw [hEq]
    exact hzf.succ_ord_mem (hzf.succ_ord_mem (hzf.succ_ord_mem
      (hzf.succ_ord_mem (hzf.succ_ord_mem h1))))
  have hμM : μ.toZFSet ∈ M := by
    dsimp only [μ]
    rcases le_total κ (pack.rank + 5) with h | h
    · rw [max_eq_right h]; exact hpack5M
    · rw [max_eq_left h]; exact hκ.2.1.1
  obtain ⟨hμlt, hθCard, _⟩ := hzf.pfa_ordSucc_spec hμM
  let θ := M.innerModelOrdSucc μ
  have hκθ : κ < θ := (le_max_left _ _).trans_lt hμlt
  have hωθ : Ordinal.omega0 < θ := hκ.1.trans hκθ
  have hθpos : 0 < θ := Ordinal.omega0_pos.trans hωθ
  have hmemθ : ∀ x ∈ pack, x ∈ rankSlice M θ := fun x hx ↦
    mem_rankSlice_iff.mpr
      ⟨ZFSet.mem_vonNeumann.mpr
        ((ZFSet.rank_lt_of_mem hx).trans
          ((le_self_add.trans (le_max_right _ _)).trans_lt hμlt)),
        htr.mem_of_mem hpackM hx⟩
  have hEθ : E ∈ rankSlice M θ := hmemθ E (by simp [pack])
  have hℓθ : ℓ ∈ rankSlice M θ := hmemθ ℓ (by simp [pack])
  have hFθ : F ∈ rankSlice M θ := hmemθ F (by simp [pack])
  have hQθ : Q ∈ rankSlice M θ := hmemθ Q (by simp [pack])
  have hleMixθ : leMix ∈ rankSlice M θ := hmemθ leMix (by simp [pack])
  have hQLθ : ZFSet.pair Q leMix ∈ rankSlice M θ := hmemθ _ (by simp [pack])
  have hDdotθ : Ddot ∈ rankSlice M θ := hmemθ Ddot (by simp [pack])
  have hPθ : P ∈ rankSlice M θ := hmemθ P (by simp [pack])
  have hleθ : le ∈ rankSlice M θ := hmemθ le (by simp [pack])
  have hp₀θ : p₀ ∈ rankSlice M θ := hmemθ p₀ (by simp [pack])
  have hκθV : κ.toZFSet ∈ rankSlice M θ := hmemθ κ.toZFSet (by simp [pack])
  have hom1θ : om1 ∈ rankSlice M θ := hmemθ om1 (by simp [pack])
  have hQrk : Q.rank + 3 < θ := by
    have hQle : Q.rank ≤ pack.rank := (ZFSet.rank_lt_of_mem (by simp [pack] : Q ∈ pack)).le
    have h35 : (3 : Ordinal.{u}) < 5 := by exact_mod_cast (by decide : (3 : ℕ) < 5)
    exact ((add_le_add_left hQle 3).trans_lt (add_lt_add_right h35 pack.rank)).trans
      ((le_max_right _ _).trans_lt hμlt)
  have hVθM := hzf.pfa_rSlice_mem hθCard.1
  have hVθtr := rankSlice_isTransitive htr θ
  have hempθ : (∅ : ZFSet.{u}) ∈ rankSlice M θ := empty_mem_rankSlice hzf hθpos
  obtain ⟨uc⟩ := exists_ultCollapse hM
    (isModelCountablyCompleteUltrafilterOn_of_isSupercompactMeasure hzf hU) hVθM hVθtr hempθ
  have hmemN : ∀ x ∈ pack, x ∈ uc.N := fun x hx ↦
    uc.mem_N_of_trcl_card_le hM hU hθCard.1 hθpos (hmemθ x hx) (hcardLe x hx)
  have hℓHit : ZFSet.pair κ.toZFSet (ZFSet.pair Q leMix) ∈ uc.jApp ℓ :=
    hHit (rankSlice M θ) hVθM hVθtr hℓθ hκθV hQLθ hempθ uc
  have hFPN : IsClassForcedProper (setClass uc.N) P le Q leMix := by
    refine uc.isClassForcedProper_N_of_sub hM hU hωθ hθCard
      (fun _ hz ↦ htr.mem_of_mem uc.hNM hz)
      (hmemN P (by simp [pack])) (hmemN le (by simp [pack])) (hmemN Q (by simp [pack]))
      (hmemN leMix (by simp [pack])) (hmemN Ordinal.omega0.toZFSet (by simp [pack]))
      (hmemN (properSliceSet Q) (by simp [pack]))
      (hmemN ((properSliceOrd Q + 1).toZFSet) (by simp [pack]))
      (hmemN (nameSlice M P (properSliceOrd Q)) (by simp [pack])) ?_ hFP
    intro F' _ hF'pf hF'dom hF'app
    have hF'eq : F' = Fns := by
      ext w
      constructor
      · intro hw
        obtain ⟨a, y, rfl⟩ := hF'pf.1 w hw
        have haDom : a ∈ (properSliceOrd Q + 1).toZFSet :=
          hF'dom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨y, hw⟩
        obtain ⟨β, hβlt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp haDom
        have hyEq : y = nameSlice M P β :=
          (ZFSet.zfApp_eq_of_pair_mem hF'pf hw).symm.trans (hF'app β hβlt)
        rw [hyEq, ← hFnsApp β hβlt]
        exact ZFSet.pair_zfApp_mem (hFnsDom.symm ▸ haDom)
      · intro hw
        obtain ⟨a, y, rfl⟩ := hFnsPf.1 w hw
        have haDom : a ∈ (properSliceOrd Q + 1).toZFSet :=
          hFnsDom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨y, hw⟩
        obtain ⟨β, hβlt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp haDom
        have hyEq : y = nameSlice M P β :=
          (ZFSet.zfApp_eq_of_pair_mem hFnsPf hw).symm.trans (hFnsApp β hβlt)
        rw [hyEq, ← hF'app β hβlt]
        exact ZFSet.pair_zfApp_mem (hF'dom.symm ▸ haDom)
    exact hF'eq ▸ hmemN Fns (by simp [pack])
  have hBaseN := hasForcedBase_in_ult hM hκ hU hκθ hθCard uc hEBij hEθ hℓFunc hℓθ hFθ hF
    hQθ hQrk (hcardLe Q (by simp [pack])) heQ hleMixθ hDdotθ hFP hp₀ hℓHit hFPN hdense
  have hom1V : om1 ∈ rankSlice M κ :=
    ord_mem_rankSlice hom1M (hM.modelOmegaOne_lt_of_isModelSupercompact hκ)
  have hJom1 : uc.jApp om1 = om1 :=
    uc.jApp_eq_self_of_mem_rankSlice_kappa hM hκ hU hVθM hVθtr hom1V hom1θ
  have hPsubκ : P ⊆ rankSlice M κ :=
    hF.csPoset_kappa_subset_rankSlice hM hκ hom1V hEM hFM (ZFSet.isOrdinal_toZFSet _) hEBij hℓFunc
  have hJp₀ : uc.jApp p₀ = p₀ :=
    uc.jApp_eq_self_of_mem_rankSlice_kappa hM hκ hU hVθM hVθtr (hPsubκ hp₀) hp₀θ
  have hBaseV : HasForcedBase (setClass (rankSlice M θ)) P le Q leMix om1 Ddot p₀ :=
    (uc.elementary_rankSlice hM hU hωθ hθCard uDef_hasForcedBase
      ![⟨P, hPθ⟩, ⟨le, hleθ⟩, ⟨Q, hQθ⟩, ⟨leMix, hleMixθ⟩, ⟨om1, hom1θ⟩,
        ⟨Ddot, hDdotθ⟩, ⟨p₀, hp₀θ⟩]).mpr
      (by simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hJom1, hJp₀] using hBaseN)
  obtain ⟨τ, hτθ, hτsub, he0, hdir, hden⟩ := hBaseV
  refine ⟨τ, (mem_rankSlice_iff.mp hτθ).2, hτsub, he0, ?_, ?_⟩
  · intro a₁ ha₁ a₂ ha₂ p₁ hp₁ p₂ hp₂ h1 h2 r hr hr0 hr1 hr2
    obtain ⟨r', hr', hrr', d, hd, hdr', ⟨c₁, hc₁θ, hck1, hfm1⟩, ⟨c₂, hc₂θ, hck2, hfm2⟩⟩ :=
      hdir a₁ ha₁ a₂ ha₂ p₁ hp₁ p₂ hp₂ h1 h2 r hr hr0 hr1 hr2
    exact ⟨r', hr', hrr', d, hd, hdr',
      hck1.eq ▸ (hasForcesMem_rankSlice_iff hM hωθ hθCard hPθ hleθ hc₁θ hleMixθ).mp hfm1,
      hck2.eq ▸ (hasForcesMem_rankSlice_iff hM hωθ hθCard hPθ hleθ hc₂θ hleMixθ).mp hfm2⟩
  · intro ξ hξ r hr hr0
    obtain ⟨r', hr', hrr', a, ha, har', c, hcθ, hck, hfm⟩ := hden ξ hξ r hr hr0
    exact ⟨r', hr', hrr', a, ha, har',
      hck.eq ▸ (hasForcesMem_rankSlice_iff hM hωθ hθCard hPθ hleθ hcθ hDdotθ).mp hfm⟩

end LaverReflection

end ZFClass
