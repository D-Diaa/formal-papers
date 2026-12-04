module

public import PaperLib.SetTheory.IteratedProperForcing.IterClub

/-!
# Limit-Stage Sequences and Step Relation for Countable-Support Iteration

Provides `exists_nat_rec_func`, `LimStepCore`, `LimStepRel`, its definability `mDef_limStepRel`,
and `IsClassCSIter.exists_limit_seqs` constructing the internal `ω`-enumerations of dense subsets
in `X` and a strictly increasing cofinal `ω`-sequence in `X ∩ β`.
-/

public section

universe u

namespace ZFClass

section LimitSeq

/-- If `κSet` is a `ZFSet` ordinal, then `insert κSet κSet` (i.e. `κSet + 1`) is also an ordinal. -/
theorem insert_self_isOrdinal {κSet : ZFSet.{u}} (hκOrd : κSet.IsOrdinal) :
    (insert κSet κSet).IsOrdinal := by
  rw [← hκOrd.toZFSet_rank_eq, ← Ordinal.toZFSet_add_one]
  exact ZFSet.isOrdinal_toZFSet _

/-- `IsModelGenericCond` is internally definable in any transitive class `M`. -/
theorem mDef_isModelGenericCond {M : ZFClass.{u}} (htr : M.IsTransitiveClass) :
    ModelDef M 4 fun xs ↦ IsModelGenericCond (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1 :=
  ModelDef.congr (fun xs ↦ by
    simp only [isModelGenericCond_iff, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · intro h D hDX hD r hr hrq
      obtain ⟨d, hdD, hdX, s, hsP, hsr, hsd⟩ := h D.1 hDX hD r.1 hr hrq
      exact ⟨⟨d, htr.mem_of_mem (xs 2).2 hdX⟩, hdD, hdX,
        ⟨s, htr.mem_of_mem (xs 0).2 hsP⟩, hsP, hsr, hsd⟩
    · intro h D hDX hD r hr hrq
      obtain ⟨d, hdD, hdX, s, hsP, hsr, hsd⟩ :=
        h ⟨D, htr.mem_of_mem (xs 2).2 hDX⟩ hDX hD ⟨r, htr.mem_of_mem (xs 0).2 hr⟩ hr hrq
      exact ⟨d.1, hdD, hdX, s.1, hsP, hsr, hsd⟩) <|
    ModelDef.all <| (ModelDef.of_mem 0 3).imp <|
      ((uDef_isDense.toModelDef htr).relabel ![1, 2, 0]).imp <|
        ModelDef.all <| (ModelDef.of_mem 0 2).imp <|
          ((uDef_pairMem.toModelDef htr).relabel ![0, 5, 3]).imp <|
            ModelDef.ex <| (ModelDef.of_mem 0 2).and <| (ModelDef.of_mem 0 5).and <|
              ModelDef.ex <| (ModelDef.of_mem 0 4).and <|
                ((uDef_pairMem.toModelDef htr).relabel ![0, 2, 5]).and
                  ((uDef_pairMem.toModelDef htr).relabel ![0, 1, 5])

/-- Being a maximal antichain below a condition `q` is internally definable in `M`. -/
theorem mDef_maxAntichainBelow {M : ZFClass.{u}} (htr : M.IsTransitiveClass) :
    ModelDef M 4 fun xs ↦
      IsModelAntichain (xs 0).1 (xs 1).1 (xs 3).1 ∧
      (∀ b ∈ (xs 3).1, ZFSet.pair b (xs 2).1 ∈ (xs 1).1) ∧
      (∀ r ∈ (xs 0).1, ZFSet.pair r (xs 2).1 ∈ (xs 1).1 →
        ∃ b ∈ (xs 3).1, IsModelCompat (xs 0).1 (xs 1).1 r b) :=
  ((uDef_isModelAntichain.toModelDef htr).relabel ![0, 1, 3]).and <|
  (ModelDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun h b hb ↦ h b.1 hb, fun h b hb ↦ h ⟨b, htr.mem_of_mem (xs 3).2 hb⟩ hb⟩) <|
    ModelDef.all <| (ModelDef.of_mem 0 4).imp <|
      (uDef_pairMem.toModelDef htr).relabel ![0, 3, 2]).and <|
  (ModelDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · intro h r hr hrq
      obtain ⟨b, hb, hc⟩ := h r.1 hr hrq
      exact ⟨⟨b, htr.mem_of_mem (xs 3).2 hb⟩, hb, hc⟩
    · intro h r hr hrq
      obtain ⟨b, hb, hc⟩ := h ⟨r, htr.mem_of_mem (xs 0).2 hr⟩ hr hrq
      exact ⟨b.1, hb, hc⟩) <|
    ModelDef.all <| (ModelDef.of_mem 0 1).imp <|
      ((uDef_pairMem.toModelDef htr).relabel ![0, 3, 2]).imp <|
        ModelDef.ex <| (ModelDef.of_mem 0 5).and <|
          (uDef_isModelCompat.toModelDef htr).relabel ![2, 3, 1, 0])

/-- Iterating an internal total function `stepFn : S → S` from `x₀ ∈ S` produces an internal
`ω`-sequence `seq : ω → S` with `seq(0) = x₀` and `seq(n+1) = stepFn(seq(n))`. -/
theorem exists_nat_rec_func {M : ZFClass.{u}} (hM : M.IsZFModel)
    {S x₀ stepFn : ZFSet.{u}} (hSM : S ∈ M) (hx₀ : x₀ ∈ S)
    (hstepM : stepFn ∈ M) (hstepFunc : ZFSet.IsFunc S S stepFn) :
    ∃ seq ∈ M, ZFSet.IsFunc Ordinal.omega0.toZFSet S seq ∧
      ZFSet.zfApp seq (0 : Ordinal.{u}).toZFSet = x₀ ∧
      ∀ n : ℕ, ZFSet.zfApp seq ((n + 1 : ℕ) : Ordinal.{u}).toZFSet =
        ZFSet.zfApp stepFn (ZFSet.zfApp seq (n : Ordinal.{u}).toZFSet) := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let Rel : M → M → Prop := fun x y ↦
    (x.1 ∈ S ∧ ZFSet.pair x.1 y.1 ∈ stepFn) ∨ (x.1 ∉ S ∧ y.1 = ∅)
  have hRelDef : ModelDef M 2 fun xs ↦ Rel (xs 0) (xs 1) :=
    ((ModelDef.of_mem_const 0 ⟨S, hSM⟩).and (mDef_pairMem_const htr ⟨stepFn, hstepM⟩ 0 1)).or <|
      (ModelDef.of_mem_const 0 ⟨S, hSM⟩).not.and ((uDef_isEmpty.toModelDef htr).relabel ![1])
  have hRelUniq : ∀ x : M, ∃! y : M, Rel x y := fun x ↦ by
    by_cases hxS : x.1 ∈ S
    · obtain ⟨y, hxy, huniq⟩ := hstepFunc.2 x.1 hxS
      refine ⟨⟨y, pfa_pairR_mem htr (htr.mem_of_mem hstepM hxy)⟩, .inl ⟨hxS, hxy⟩, fun y' hy' ↦ ?_⟩
      rcases hy' with ⟨_, hxy'⟩ | ⟨hno, _⟩
      · exact Subtype.ext (huniq y'.1 hxy')
      · exact (hno hxS).elim
    · refine ⟨⟨∅, hrud.empty_mem⟩, .inr ⟨hxS, rfl⟩, fun y' hy' ↦ ?_⟩
      rcases hy' with ⟨hx', _⟩ | ⟨_, hy'⟩
      · exact (hxS hx').elim
      · exact Subtype.ext hy'
  obtain ⟨seq, hseqM, hseqPf, hseqDom, hseq0, hseqStep⟩ :=
    hM.exists_nat_rec (htr.mem_of_mem hSM hx₀) hRelDef hRelUniq
  have hSeqAt : ∀ n : ℕ, ZFSet.zfApp seq (n : Ordinal.{u}).toZFSet ∈ S ∧
      ZFSet.pair (n : Ordinal.{u}).toZFSet (ZFSet.zfApp seq (n : Ordinal.{u}).toZFSet) ∈ seq := by
    intro n
    have hMem : ∀ k : ℕ, ZFSet.pair (k : Ordinal.{u}).toZFSet
        (ZFSet.zfApp seq (k : Ordinal.{u}).toZFSet) ∈ seq := fun k ↦ by
      have hkω : (k : Ordinal.{u}).toZFSet ∈ ZFSet.pfaDm seq :=
        hseqDom ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 k)
      obtain ⟨y, hky⟩ := ZFSet.pfa_mem_dom_i.mp hkω
      rwa [ZFSet.zfApp_eq_of_pair_mem hseqPf hky]
    induction n with
    | zero =>
      have h0eq : ZFSet.zfApp seq (0 : Ordinal.{u}).toZFSet = x₀ :=
        ZFSet.zfApp_eq_of_pair_mem hseqPf hseq0
      refine ⟨?_, ?_⟩
      · rw [Nat.cast_zero, h0eq]; exact hx₀
      · rw [Nat.cast_zero, h0eq]; exact hseq0
    | succ k ih =>
      have hpk := ih.2
      have hpk1 := hMem (k + 1)
      have hRel := hseqStep k ⟨_, pfa_pairR_mem htr (htr.mem_of_mem hseqM hpk)⟩
        ⟨_, pfa_pairR_mem htr (htr.mem_of_mem hseqM hpk1)⟩ hpk hpk1
      rcases hRel with ⟨_, hst⟩ | ⟨hno, _⟩
      · exact ⟨(ZFSet.pair_mem_prod.mp (hstepFunc.1 hst)).2, hpk1⟩
      · exact (hno ih.1).elim
  have hseqFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet S seq := by
    refine ⟨fun w hw ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨a, b, rfl⟩ := hseqPf.1 w hw
      have haω : a ∈ Ordinal.omega0.toZFSet := hseqDom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨b, hw⟩
      obtain ⟨δ, hδ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp haω
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hδ
      have hbEq : b = ZFSet.zfApp seq (n : Ordinal.{u}).toZFSet :=
        (ZFSet.zfApp_eq_of_pair_mem hseqPf hw).symm
      exact ZFSet.pair_mem_prod.mpr ⟨haω, hbEq ▸ (hSeqAt n).1⟩
    · obtain ⟨b, hab⟩ := ZFSet.pfa_mem_dom_i.mp (hseqDom.symm ▸ ha)
      exact ⟨b, hab, fun b' hab' ↦ hseqPf.2 a b' b hab' hab⟩
  refine ⟨seq, hseqM, hseqFunc, ZFSet.zfApp_eq_of_pair_mem hseqPf hseq0, fun n ↦ ?_⟩
  have hpn := (hSeqAt n).2
  have hpn1 := (hSeqAt (n + 1)).2
  have hRel := hseqStep n ⟨_, pfa_pairR_mem htr (htr.mem_of_mem hseqM hpn)⟩
    ⟨_, pfa_pairR_mem htr (htr.mem_of_mem hseqM hpn1)⟩ hpn hpn1
  rcases hRel with ⟨_, hst⟩ | ⟨hno, _⟩
  · exact (ZFSet.zfApp_eq_of_pair_mem hstepFunc.isZFPartialFunc hst).symm
  · exact (hno (hSeqAt n).1).elim

/-- Core one-step transition condition for the limit-stage `ω`-recursion linking `(q, B, u)` at
stage `γ` to `(q', B', u')` at stage `γ'` with target dense set `D`. -/
def LimStepCore (M : ZFClass.{u}) (X Pβ leβ γ γ' D P le P' le' q B u q' B' u' : ZFSet.{u}) :
    Prop :=
  (q' ∈ P' ∧ ZFSet.zfRestrict q' γ = q ∧
    (∀ ξ ∈ ZFSet.pfaDm q', ξ ∉ γ → ξ ∈ X) ∧
    IsModelGenericCond P' le' X q') ∧
  (IsModelAntichain P' le' B' ∧ (∀ b' ∈ B', ZFSet.pair b' q' ∈ le') ∧
    (∀ r ∈ P', ZFSet.pair r q' ∈ le' → ∃ b' ∈ B', IsModelCompat P' le' r b')) ∧
  (ZFSet.IsFunc B' (X ∩ Pβ) u' ∧
    ∀ b' ∈ B', ∀ d ∈ X ∩ Pβ, ZFSet.pair b' d ∈ u' →
      ZFSet.pair b' (ZFSet.zfRestrict d γ') ∈ le' ∧ d ∈ D) ∧
  (∃ A ∈ M.powersetM Pβ,
    IsModelAntichain P le A ∧ (∀ s ∈ A, ZFSet.pair s q ∈ le) ∧
    (∀ r ∈ P, ZFSet.pair r q ∈ le → ∃ s ∈ A, IsModelCompat P le r s) ∧
    ∀ s ∈ A, ∃ b' ∈ B', ∃ b ∈ B,
      ZFSet.pair s b ∈ le ∧
      (∀ d' ∈ X ∩ Pβ, ∀ d ∈ X ∩ Pβ, ZFSet.pair b' d' ∈ u' → ZFSet.pair b d ∈ u →
        ZFSet.pair d' d ∈ leβ) ∧
      (∀ r ∈ P', ZFSet.pair r q' ∈ le' →
        ZFSet.pair (ZFSet.zfRestrict r γ) s ∈ le → ZFSet.pair r b' ∈ le'))

@[simp]
theorem limStepCore_iff {M : ZFClass.{u}}
    {X Pβ leβ γ γ' D P le P' le' q B u q' B' u' : ZFSet.{u}} :
    LimStepCore M X Pβ leβ γ γ' D P le P' le' q B u q' B' u' ↔
      (q' ∈ P' ∧ ZFSet.zfRestrict q' γ = q ∧
        (∀ ξ ∈ ZFSet.pfaDm q', ξ ∉ γ → ξ ∈ X) ∧
        IsModelGenericCond P' le' X q') ∧
      (IsModelAntichain P' le' B' ∧ (∀ b' ∈ B', ZFSet.pair b' q' ∈ le') ∧
        (∀ r ∈ P', ZFSet.pair r q' ∈ le' → ∃ b' ∈ B', IsModelCompat P' le' r b')) ∧
      (ZFSet.IsFunc B' (X ∩ Pβ) u' ∧
        ∀ b' ∈ B', ∀ d ∈ X ∩ Pβ, ZFSet.pair b' d ∈ u' →
          ZFSet.pair b' (ZFSet.zfRestrict d γ') ∈ le' ∧ d ∈ D) ∧
      (∃ A ∈ M.powersetM Pβ,
        IsModelAntichain P le A ∧ (∀ s ∈ A, ZFSet.pair s q ∈ le) ∧
        (∀ r ∈ P, ZFSet.pair r q ∈ le → ∃ s ∈ A, IsModelCompat P le r s) ∧
        ∀ s ∈ A, ∃ b' ∈ B', ∃ b ∈ B,
          ZFSet.pair s b ∈ le ∧
          (∀ d' ∈ X ∩ Pβ, ∀ d ∈ X ∩ Pβ, ZFSet.pair b' d' ∈ u' → ZFSet.pair b d ∈ u →
            ZFSet.pair d' d ∈ leβ) ∧
          (∀ r ∈ P', ZFSet.pair r q' ∈ le' →
            ZFSet.pair (ZFSet.zfRestrict r γ) s ∈ le → ZFSet.pair r b' ∈ le')) :=
  Iff.rfl

/-- Packed state transition relation for the limit-stage `ω`-recursion linking
`(n, q, B, u)` to `(n+1, q', B', u')`. -/
def LimStepRel (M : ZFClass.{u}) (F βSeq dSeq X Pβ leβ st st' : ZFSet.{u}) : Prop :=
  ∃ n q B u n' q' B' u',
    st = ZFSet.pair n (ZFSet.pair q (ZFSet.pair B u)) ∧
    st' = ZFSet.pair n' (ZFSet.pair q' (ZFSet.pair B' u')) ∧
    n ∈ Ordinal.omega0.toZFSet ∧ n' = insert n n ∧
    ∃ γ γ' D P le P' le',
      ZFSet.pair n γ ∈ βSeq ∧ ZFSet.pair n' γ' ∈ βSeq ∧ ZFSet.pair n D ∈ dSeq ∧
      (∃ Q leDot, IsStageAt F γ P le Q leDot) ∧
      (∃ Q' leDot', IsStageAt F γ' P' le' Q' leDot') ∧
      LimStepCore M X Pβ leβ γ γ' D P le P' le' q B u q' B' u'

theorem limStepRel_iff {M : ZFClass.{u}} {F βSeq dSeq X Pβ leβ st st' : ZFSet.{u}} :
    LimStepRel M F βSeq dSeq X Pβ leβ st st' ↔
      ∃ n q B u n' q' B' u',
        st = ZFSet.pair n (ZFSet.pair q (ZFSet.pair B u)) ∧
        st' = ZFSet.pair n' (ZFSet.pair q' (ZFSet.pair B' u')) ∧
        n ∈ Ordinal.omega0.toZFSet ∧ n' = insert n n ∧
        ∃ γ γ' D P le P' le',
          ZFSet.pair n γ ∈ βSeq ∧ ZFSet.pair n' γ' ∈ βSeq ∧ ZFSet.pair n D ∈ dSeq ∧
          (∃ Q leDot, IsStageAt F γ P le Q leDot) ∧
          (∃ Q' leDot', IsStageAt F γ' P' le' Q' leDot') ∧
          LimStepCore M X Pβ leβ γ γ' D P le P' le' q B u q' B' u' :=
  Iff.rfl

/-- `LimStepRel` is internally definable in any ZF model `M`. -/
theorem mDef_limStepRel {M : ZFClass.{u}} (hM : M.IsZFModel)
    {F βSeq dSeq X Pβ leβ : ZFSet.{u}}
    (hFM : F ∈ M) (hβSeqM : βSeq ∈ M) (hdSeqM : dSeq ∈ M)
    (hXM : X ∈ M) (hPβM : Pβ ∈ M) (hleβM : leβ ∈ M) :
    ModelDef M 2 fun xs ↦ LimStepRel M F βSeq dSeq X Pβ leβ (xs 0).1 (xs 1).1 := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hωM : Ordinal.omega0.toZFSet ∈ M := hM.pfa_omega0_mem
  have hPPβM : M.powersetM Pβ ∈ M := hM.powersetM_mem hPβM
  have hXPβM : X ∩ Pβ ∈ M := hrud.inter_mem hXM hPβM
  have hStagePLe : ModelDef M 3 fun xs ↦
      ∃ Q leDot, IsStageAt F (xs 0).1 (xs 1).1 (xs 2).1 Q leDot :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨Q, leDot, hst⟩
        have hpair : ZFSet.pair (xs 0).1 (ZFSet.pair (ZFSet.pair (xs 1).1 (xs 2).1)
            (ZFSet.pair Q leDot)) ∈ F := isStageAt_iff.mp hst
        have hQleM := pfa_pairR_mem htr (pfa_pairR_mem htr (htr.mem_of_mem hFM hpair))
        exact ⟨⟨Q, pfa_pairL_mem htr hQleM⟩, ⟨leDot, pfa_pairR_mem htr hQleM⟩, hst⟩
      · rintro ⟨Q, leDot, hst⟩
        exact ⟨Q.1, leDot.1, hst⟩) <|
      ModelDef.ex <| ModelDef.ex <|
        ((uDef_isStageAt.toModelDef htr).fix ⟨F, hFM⟩).relabel ![2, 3, 4, 1, 0]
  have hQ : ModelDef M 5 fun xs ↦
      (xs 4).1 ∈ (xs 1).1 ∧ ZFSet.zfRestrict (xs 4).1 (xs 0).1 = (xs 3).1 ∧
      (∀ ξ ∈ ZFSet.pfaDm (xs 4).1, ξ ∉ (xs 0).1 → ξ ∈ X) ∧
      IsModelGenericCond (xs 1).1 (xs 2).1 X (xs 4).1 :=
    (ModelDef.of_mem 4 1).and <|
    (((uDef_isRestrict.toModelDef htr).relabel ![4, 0, 3]).congr (fun _ ↦ eq_comm)).and <|
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · intro h dom hdom ξ hξ hng
        exact h ξ.1 (hdom ▸ hξ) hng
      · intro h ξ hξ hng
        have hdomM := hM.zfDom_mem (xs 4).2
        exact h ⟨_, hdomM⟩ rfl ⟨ξ, htr.mem_of_mem hdomM hξ⟩ hξ hng) <|
      ModelDef.all <| ((uDef_isDom.toModelDef htr).relabel ![5, 0]).imp <|
        ModelDef.all <| (ModelDef.of_mem 0 1).imp <|
          (ModelDef.of_mem 0 2).not.imp (ModelDef.of_mem_const 0 ⟨X, hXM⟩)).and <|
    (((mDef_isModelGenericCond htr).relabel ![1, 2, 0, 3]).fix ⟨X, hXM⟩).relabel ![1, 2, 4]
  have hU : ModelDef M 5 fun xs ↦
      ZFSet.IsFunc (xs 3).1 (X ∩ Pβ) (xs 4).1 ∧
      ∀ b' ∈ (xs 3).1, ∀ d ∈ X ∩ Pβ, ZFSet.pair b' d ∈ (xs 4).1 →
        ZFSet.pair b' (ZFSet.zfRestrict d (xs 0).1) ∈ (xs 2).1 ∧ d ∈ (xs 1).1 :=
    ((((uDef_isFunc.toModelDef htr).relabel ![1, 0, 2]).fix ⟨X ∩ Pβ, hXPβM⟩).relabel ![3, 4]).and <|
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · intro h b' hb' d hd hbd
        obtain ⟨h1, h2⟩ := h b'.1 hb' d.1 hd hbd
        exact ⟨⟨_, hM.zfRestrict_mem d.2 (xs 0).2⟩, rfl, h1, h2⟩
      · intro h b' hb' d hd hbd
        obtain ⟨rd, hrd, h1, h2⟩ :=
          h ⟨b', htr.mem_of_mem (xs 3).2 hb'⟩ hb' ⟨d, htr.mem_of_mem hXPβM hd⟩ hd hbd
        exact ⟨hrd ▸ h1, h2⟩) <|
      ModelDef.all <| (ModelDef.of_mem 0 4).imp <|
        ModelDef.all <| (ModelDef.of_mem_const 0 ⟨X ∩ Pβ, hXPβM⟩).imp <|
          ((uDef_pairMem.toModelDef htr).relabel ![1, 0, 6]).imp <|
            ModelDef.ex <|
              ((uDef_isRestrict.toModelDef htr).relabel ![1, 3, 0]).and <|
              ((uDef_pairMem.toModelDef htr).relabel ![2, 0, 5]).and
                (ModelDef.of_mem 1 4)
  have hLinkOne : ModelDef M 11 fun xs ↦
      ∃ b' ∈ (xs 9).1, ∃ b ∈ (xs 6).1,
        ZFSet.pair (xs 0).1 b ∈ (xs 3).1 ∧
        (∀ d' ∈ X ∩ Pβ, ∀ d ∈ X ∩ Pβ, ZFSet.pair b' d' ∈ (xs 10).1 →
          ZFSet.pair b d ∈ (xs 7).1 → ZFSet.pair d' d ∈ leβ) ∧
        (∀ r ∈ (xs 4).1, ZFSet.pair r (xs 8).1 ∈ (xs 5).1 →
          ZFSet.pair (ZFSet.zfRestrict r (xs 1).1) (xs 0).1 ∈ (xs 3).1 →
          ZFSet.pair r b' ∈ (xs 5).1) :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨b', hb', b, hb, hsb, hdd, hrr⟩
        refine ⟨⟨b', htr.mem_of_mem (xs 9).2 hb'⟩, hb', ⟨b, htr.mem_of_mem (xs 6).2 hb⟩, hb,
          hsb, fun d' hd' d hd h1 h2 ↦ hdd d'.1 hd' d.1 hd h1 h2, fun r hr hrq rd hrd hrs ↦
            hrr r.1 hr hrq (hrd ▸ hrs)⟩
      · rintro ⟨b', hb', b, hb, hsb, hdd, hrr⟩
        refine ⟨b'.1, hb', b.1, hb, hsb, fun d' hd' d hd h1 h2 ↦
            hdd ⟨d', htr.mem_of_mem hXPβM hd'⟩ hd' ⟨d, htr.mem_of_mem hXPβM hd⟩ hd h1 h2,
          fun r hr hrq hrs ↦ hrr ⟨r, htr.mem_of_mem (xs 4).2 hr⟩ hr hrq
            ⟨_, hM.zfRestrict_mem (htr.mem_of_mem (xs 4).2 hr) (xs 1).2⟩ rfl hrs⟩) <|
      ModelDef.ex <| (ModelDef.of_mem 0 10).and <|
      ModelDef.ex <| (ModelDef.of_mem 0 8).and <|
        ((uDef_pairMem.toModelDef htr).relabel ![2, 0, 5]).and <|
        (ModelDef.all <| (ModelDef.of_mem_const 0 ⟨X ∩ Pβ, hXPβM⟩).imp <|
          ModelDef.all <| (ModelDef.of_mem_const 0 ⟨X ∩ Pβ, hXPβM⟩).imp <|
            ((uDef_pairMem.toModelDef htr).relabel ![3, 1, 14]).imp <|
              ((uDef_pairMem.toModelDef htr).relabel ![2, 0, 11]).imp <|
                mDef_pairMem_const htr ⟨leβ, hleβM⟩ 1 0).and <|
        (ModelDef.all <| (ModelDef.of_mem 0 7).imp <|
          ((uDef_pairMem.toModelDef htr).relabel ![0, 11, 8]).imp <|
            ModelDef.all <| ((uDef_isRestrict.toModelDef htr).relabel ![1, 5, 0]).imp <|
              ((uDef_pairMem.toModelDef htr).relabel ![0, 4, 7]).imp <|
                (uDef_pairMem.toModelDef htr).relabel ![1, 3, 9])
  have hLink : ModelDef M 11 fun xs ↦
      ∃ A ∈ M.powersetM Pβ,
        IsModelAntichain (xs 1).1 (xs 2).1 A ∧
        (∀ s ∈ A, ZFSet.pair s (xs 5).1 ∈ (xs 2).1) ∧
        (∀ r ∈ (xs 1).1, ZFSet.pair r (xs 5).1 ∈ (xs 2).1 →
          ∃ s ∈ A, IsModelCompat (xs 1).1 (xs 2).1 r s) ∧
        ∀ s ∈ A, ∃ b' ∈ (xs 9).1, ∃ b ∈ (xs 6).1,
          ZFSet.pair s b ∈ (xs 2).1 ∧
          (∀ d' ∈ X ∩ Pβ, ∀ d ∈ X ∩ Pβ, ZFSet.pair b' d' ∈ (xs 10).1 →
            ZFSet.pair b d ∈ (xs 7).1 → ZFSet.pair d' d ∈ leβ) ∧
          (∀ r ∈ (xs 3).1, ZFSet.pair r (xs 8).1 ∈ (xs 4).1 →
            ZFSet.pair (ZFSet.zfRestrict r (xs 0).1) s ∈ (xs 2).1 →
            ZFSet.pair r b' ∈ (xs 4).1) :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨A, hAP, hA1, hA2, hA3, hA4⟩
        exact ⟨⟨A, htr.mem_of_mem hPPβM hAP⟩, hAP, ⟨hA1, hA2, hA3⟩, fun s hs ↦ hA4 s.1 hs⟩
      · rintro ⟨A, hAP, ⟨hA1, hA2, hA3⟩, hA4⟩
        exact ⟨A.1, hAP, hA1, hA2, hA3, fun s hs ↦ hA4 ⟨s, htr.mem_of_mem A.2 hs⟩ hs⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨M.powersetM Pβ, hPPβM⟩).and <|
        ((mDef_maxAntichainBelow htr).relabel ![2, 3, 6, 0]).and <|
        (ModelDef.all <| (ModelDef.of_mem 0 1).imp <|
          hLinkOne.relabel ![0, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12])
  have hCore8 : ModelDef M 8 fun xs ↦
      (xs 0).1 ∈ Ordinal.omega0.toZFSet ∧ (xs 4).1 = insert (xs 0).1 (xs 0).1 ∧
      ∃ γ γ' D P le P' le',
        ZFSet.pair (xs 0).1 γ ∈ βSeq ∧ ZFSet.pair (xs 4).1 γ' ∈ βSeq ∧
        ZFSet.pair (xs 0).1 D ∈ dSeq ∧
        (∃ Q leDot, IsStageAt F γ P le Q leDot) ∧
        (∃ Q' leDot', IsStageAt F γ' P' le' Q' leDot') ∧
        LimStepCore M X Pβ leβ γ γ' D P le P' le'
          (xs 1).1 (xs 2).1 (xs 3).1 (xs 5).1 (xs 6).1 (xs 7).1 :=
    (ModelDef.of_mem_const 0 ⟨Ordinal.omega0.toZFSet, hωM⟩).and <|
    ((uDef_isInsert.toModelDef htr).relabel ![0, 0, 4]).and <|
    ModelDef.congr (fun xs ↦ by
      simp only [limStepCore_iff, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      constructor
      · rintro ⟨γ, γ', D, P, le, P', le', h1, h2, h3, h4, h5, hcore⟩
        have hγM := pfa_pairR_mem htr (htr.mem_of_mem hβSeqM h1)
        have hγ'M := pfa_pairR_mem htr (htr.mem_of_mem hβSeqM h2)
        have hDM := pfa_pairR_mem htr (htr.mem_of_mem hdSeqM h3)
        obtain ⟨Q, leDot, hst⟩ := h4
        have hp1 := pfa_pairR_mem htr (htr.mem_of_mem hFM (isStageAt_iff.mp hst))
        obtain ⟨Q', leDot', hst'⟩ := h5
        have hp2 := pfa_pairR_mem htr (htr.mem_of_mem hFM (isStageAt_iff.mp hst'))
        exact ⟨⟨γ, hγM⟩, ⟨γ', hγ'M⟩, ⟨D, hDM⟩,
          ⟨P, pfa_pairL_mem htr (pfa_pairL_mem htr hp1)⟩,
          ⟨le, pfa_pairR_mem htr (pfa_pairL_mem htr hp1)⟩,
          ⟨P', pfa_pairL_mem htr (pfa_pairL_mem htr hp2)⟩,
          ⟨le', pfa_pairR_mem htr (pfa_pairL_mem htr hp2)⟩,
          h1, h2, h3, ⟨Q, leDot, hst⟩, ⟨Q', leDot', hst'⟩, hcore⟩
      · rintro ⟨γ, γ', D, P, le, P', le', h1, h2, h3, h4, h5, hcore⟩
        exact ⟨γ.1, γ'.1, D.1, P.1, le.1, P'.1, le'.1, h1, h2, h3, h4, h5, hcore⟩) <|
      ModelDef.ex <| ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
      ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
        (mDef_pairMem_const htr ⟨βSeq, hβSeqM⟩ 7 6).and <|
        (mDef_pairMem_const htr ⟨βSeq, hβSeqM⟩ 11 5).and <|
        (mDef_pairMem_const htr ⟨dSeq, hdSeqM⟩ 7 4).and <|
        (hStagePLe.relabel ![6, 3, 2]).and <|
        (hStagePLe.relabel ![5, 1, 0]).and <|
        (hQ.relabel ![6, 1, 0, 8, 12]).and <|
        ((mDef_maxAntichainBelow htr).relabel ![1, 0, 12, 13]).and <|
        (hU.relabel ![5, 4, 0, 13, 14]).and <|
        (hLink.relabel ![6, 3, 2, 1, 0, 8, 9, 10, 12, 13, 14])
  exact ModelDef.congr (fun xs ↦ by
    simp only [limStepRel_iff, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    constructor
    · rintro ⟨n, q, B, u, n', q', B', u', hst, hst', hrest⟩
      have h1M : ZFSet.pair q (ZFSet.pair B u) ∈ M := pfa_pairR_mem htr (hst ▸ (xs 0).2)
      have h2M : ZFSet.pair B u ∈ M := pfa_pairR_mem htr h1M
      have h1'M : ZFSet.pair q' (ZFSet.pair B' u') ∈ M := pfa_pairR_mem htr (hst' ▸ (xs 1).2)
      have h2'M : ZFSet.pair B' u' ∈ M := pfa_pairR_mem htr h1'M
      exact ⟨⟨n, pfa_pairL_mem htr (hst ▸ (xs 0).2)⟩, ⟨_, h1M⟩, hst,
        ⟨q, pfa_pairL_mem htr h1M⟩, ⟨_, h2M⟩, rfl,
        ⟨B, pfa_pairL_mem htr h2M⟩, ⟨u, pfa_pairR_mem htr h2M⟩, rfl,
        ⟨n', pfa_pairL_mem htr (hst' ▸ (xs 1).2)⟩, ⟨_, h1'M⟩, hst',
        ⟨q', pfa_pairL_mem htr h1'M⟩, ⟨_, h2'M⟩, rfl,
        ⟨B', pfa_pairL_mem htr h2'M⟩, ⟨u', pfa_pairR_mem htr h2'M⟩, rfl, hrest⟩
    · rintro ⟨n, p1, hst, q, p2, hp1, B, u, hp2, n', p1', hst', q', p2', hp1', B', u', hp2', h⟩
      exact ⟨n.1, q.1, B.1, u.1, n'.1, q'.1, B'.1, u'.1,
        by rw [hst, hp1, hp2], by rw [hst', hp1', hp2'], h⟩) <|
    ModelDef.ex <| ModelDef.ex <| ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
    ModelDef.ex <| ModelDef.ex <| ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
    ModelDef.ex <| ModelDef.ex <| ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
    ModelDef.ex <| ModelDef.ex <| ((uDef_isPair.toModelDef htr).relabel ![1, 0, 9]).and <|
    ModelDef.ex <| ModelDef.ex <| ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
    ModelDef.ex <| ModelDef.ex <| ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
      hCore8.relabel ![11, 9, 7, 6, 5, 3, 1, 0]

/-- Builds the internal `ω`-enumeration `dSeq` of dense subsets of `P_β` in `X` and the strictly
increasing cofinal `ω`-sequence `βSeq` in `X ∩ β` starting at `β_0 = α`. -/
theorem IsClassCSIter.exists_limit_seqs {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {om1 E ℓ κSet F hDotMap X α : ZFSet.{u}} {β : Ordinal.{u}}
    (hκOrd : κSet.IsOrdinal) (hF : IsClassCSIter M om1 E ℓ κSet F)
    (hPos : ∀ γ ∈ insert κSet κSet,
      ZFSet.IsZFForcingPoset (csPoset F γ) (csLe F γ) ∅ ∧
      IsNamePoset (csPoset F γ) (csLe F γ) (csStageQ F γ) (csStageLe F γ))
    (hβA : β.toZFSet ∈ insert κSet κSet) (hβLim : Order.IsSuccLimit β)
    (hXM : X ∈ M) (hβX : β.toZFSet ∈ X) (hCl : IsIterClosed M κSet F hDotMap X)
    (hαX : α ∈ X) (hαβ : α ∈ β.toZFSet) :
    ∃ dSeq βSeq : ZFSet.{u},
      dSeq ∈ M ∧
      ZFSet.IsFunc Ordinal.omega0.toZFSet
        (X.sep fun D ↦ IsModelDenseSubset (csPoset F β.toZFSet) (csLe F β.toZFSet) D) dSeq ∧
      (∀ D ∈ X, IsModelDenseSubset (csPoset F β.toZFSet) (csLe F β.toZFSet) D →
        ∃ n : ℕ, ZFSet.pair (n : Ordinal.{u}).toZFSet D ∈ dSeq) ∧
      βSeq ∈ M ∧
      ZFSet.IsFunc Ordinal.omega0.toZFSet (X ∩ β.toZFSet) βSeq ∧
      ZFSet.zfApp βSeq (0 : Ordinal.{u}).toZFSet = α ∧
      (∀ n : ℕ, ZFSet.zfApp βSeq (n : Ordinal.{u}).toZFSet ∈
        ZFSet.zfApp βSeq ((n + 1 : ℕ) : Ordinal.{u}).toZFSet) ∧
      (∀ m n : ℕ, m ≤ n →
        ZFSet.zfApp βSeq (m : Ordinal.{u}).toZFSet ⊆
          ZFSet.zfApp βSeq (n : Ordinal.{u}).toZFSet) ∧
      (∀ γ ∈ X ∩ β.toZFSet,
        ∃ n : ℕ, γ ∈ ZFSet.zfApp βSeq ((n + 1 : ℕ) : Ordinal.{u}).toZFSet) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  let βS := β.toZFSet; let Pβ := csPoset F βS; let leβ := csLe F βS
  have hβOrd : βS.IsOrdinal := ZFSet.isOrdinal_toZFSet β
  have hβSubκ : βS ⊆ κSet := fun z hz ↦ by
    rcases ZFSet.mem_insert_iff.mp hβA with hEq | hlt
    · exact hEq ▸ hz
    · exact hκOrd.isTransitive βS hlt hz
  have hβM : βS ∈ M := htr.mem_of_mem hXM hβX
  have hωM : Ordinal.omega0.toZFSet ∈ M := hzf.pfa_omega0_mem
  obtain ⟨hPβM, hleβM, _, _⟩ := hF.stage_mem hβA
  have hPβPos := (hPos βS hβA).1
  have hXβM : X ∩ βS ∈ M := hrud.inter_mem hXM hβM
  have hCl' := isIterClosed_iff.mp hCl
  have hXcnt := hCl'.1
  have hSUCsP := hCl'.2.2.2.2.2.2.1
  have hSuccCl := hCl'.2.2.2.2.2.2.2.1
  have hXβCnt : M.IsModelCountable (X ∩ βS) :=
    hM.isModelCountable_subset hXβM hXcnt fun _ h ↦ (ZFSet.mem_inter.mp h).1
  obtain ⟨eSeq, heSeqM, heSeqFunc, heSeqSurj⟩ :=
    hM.exists_surj_omega_of_isModelCountable hXβCnt (ZFSet.mem_inter.mpr ⟨hαX, hαβ⟩)
  let DenseX := X.sep fun D ↦ IsModelDenseSubset Pβ leβ D
  have hDenseXM : DenseX ∈ M :=
    (((uDef_isDense.toModelDef htr).fix ⟨Pβ, hPβM⟩).fix ⟨leβ, hleβM⟩).sep_mem
      htr hzf.satisfiesComprehension hXM
  have hPβDense : Pβ ∈ DenseX := ZFSet.mem_sep.mpr ⟨(hSUCsP βS hβX hβA).2,
    isModelDenseSubset_iff.mpr ⟨fun _ h ↦ h, fun r hr ↦ ⟨r, hr, hPβPos.2.2.1 r hr⟩⟩⟩
  have hDenseXCnt : M.IsModelCountable DenseX :=
    hM.isModelCountable_subset hDenseXM hXcnt fun _ h ↦ (ZFSet.mem_sep.mp h).1
  obtain ⟨dSeq, hdSeqM, hdSeqFunc, hdSeqSurj⟩ :=
    hM.exists_surj_omega_of_isModelCountable hDenseXCnt hPβDense
  let Sβ := Ordinal.omega0.toZFSet.prod (X ∩ βS)
  have hSβM : Sβ ∈ M := hrud.prod_mem hωM hXβM
  let βStepOp : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} := fun k γ ↦
    ZFSet.pair (insert k k) (insert (γ ∪ ZFSet.zfApp eSeq k) (γ ∪ ZFSet.zfApp eSeq k))
  let Rβ : ZFSet.{u} → ZFSet.{u} → Prop := fun a b ↦
    ∃ k γ e u, a = ZFSet.pair k γ ∧ ZFSet.pair k e ∈ eSeq ∧ u = γ ∪ e ∧
      b = ZFSet.pair (insert k k) (insert u u)
  have hRβDef : ModelDef M 2 fun xs ↦ Rβ (xs 0).1 (xs 1).1 :=
    ModelDef.congr (fun xs ↦ by
      simp only [Rβ, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      constructor
      · rintro ⟨k, γ, e, u, ha, hke, hu, hb⟩
        have hkM := pfa_pairL_mem htr (ha ▸ (xs 0).2)
        have hγM := pfa_pairR_mem htr (ha ▸ (xs 0).2)
        have heM := pfa_pairR_mem htr (htr.mem_of_mem heSeqM hke)
        have huM := hu ▸ hrud.union_mem hγM heM
        exact ⟨⟨k, hkM⟩, ⟨γ, hγM⟩, ⟨e, heM⟩, ⟨u, huM⟩,
          ⟨insert k k, hrud.insert_mem hkM hkM⟩, ⟨insert u u, hrud.insert_mem huM huM⟩,
          ha, hke, hu, rfl, rfl, hb⟩
      · rintro ⟨k, γ, e, u, k1, u1, ha, hke, hu, hk1, hu1, hb⟩
        exact ⟨k.1, γ.1, e.1, u.1, ha, hke, hu, by rw [hb, hk1, hu1]⟩) <|
      ModelDef.ex <| ModelDef.ex <| ModelDef.ex <| ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
        ((uDef_isPair.toModelDef htr).relabel ![5, 4, 6]).and <|
        (mDef_pairMem_const htr ⟨eSeq, heSeqM⟩ 5 3).and <|
        ((uDef_isUnion.toModelDef htr).relabel ![4, 3, 2]).and <|
        ((uDef_isInsert.toModelDef htr).relabel ![5, 5, 1]).and <|
        ((uDef_isInsert.toModelDef htr).relabel ![2, 2, 0]).and <|
        ((uDef_isPair.toModelDef htr).relabel ![1, 0, 7])
  have hMaxStep : ∀ γ ∈ X ∩ βS, ∀ e ∈ X ∩ βS,
      insert (γ ∪ e) (γ ∪ e) ∈ X ∩ βS ∧ γ ∈ insert (γ ∪ e) (γ ∪ e) ∧
        e ∈ insert (γ ∪ e) (γ ∪ e) := fun γ hγ e he ↦ by
    obtain ⟨hγX, hγβ⟩ := ZFSet.mem_inter.mp hγ
    obtain ⟨heX, heβ⟩ := ZFSet.mem_inter.mp he
    obtain ⟨δ₁, hδ₁, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hγβ
    obtain ⟨δ₂, hδ₂, rfl⟩ := Ordinal.mem_toZFSet_iff.mp heβ
    have huEq : δ₁.toZFSet ∪ δ₂.toZFSet = (max δ₁ δ₂).toZFSet := by
      rcases le_total δ₁ δ₂ with hle | hle
      · rw [max_eq_right hle]
        ext z; simp only [ZFSet.mem_union]
        exact ⟨fun h ↦ h.elim (fun hz ↦ by
            obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
            exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hξ.trans_le hle)) id, .inr⟩
      · rw [max_eq_left hle]
        ext z; simp only [ZFSet.mem_union]
        exact ⟨fun h ↦ h.elim id (fun hz ↦ by
            obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
            exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hξ.trans_le hle)), .inl⟩
    have huX : δ₁.toZFSet ∪ δ₂.toZFSet ∈ X := by
      rcases le_total δ₁ δ₂ with hle | hle
      · rw [huEq, max_eq_right hle]; exact heX
      · rw [huEq, max_eq_left hle]; exact hγX
    have hmaxLt : max δ₁ δ₂ < β := max_lt hδ₁ hδ₂
    have huκ : δ₁.toZFSet ∪ δ₂.toZFSet ∈ κSet :=
      hβSubκ (huEq.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hmaxLt)
    have hSuccLt : max δ₁ δ₂ + 1 < β := by
      simpa [Order.succ_eq_add_one] using hβLim.succ_lt hmaxLt
    have hInsEq : insert (δ₁.toZFSet ∪ δ₂.toZFSet) (δ₁.toZFSet ∪ δ₂.toZFSet) =
        (max δ₁ δ₂ + 1).toZFSet := by rw [huEq, ← Ordinal.toZFSet_add_one]
    refine ⟨ZFSet.mem_inter.mpr ⟨hSuccCl _ huX huκ,
        hInsEq.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hSuccLt⟩, ?_, ?_⟩
    · rw [hInsEq, Ordinal.toZFSet_mem_toZFSet_iff]
      exact (le_max_left δ₁ δ₂).trans_lt (Order.lt_succ (max δ₁ δ₂))
    · rw [hInsEq, Ordinal.toZFSet_mem_toZFSet_iff]
      exact (le_max_right δ₁ δ₂).trans_lt (Order.lt_succ (max δ₁ δ₂))
  obtain ⟨βStepFn, hβStepM, hβStepFunc, hβStepMem⟩ :=
    exists_func_on_dom hzf hSβM hSβM (R := Rβ) hRβDef fun a ha ↦ by
      obtain ⟨k, hkω, γ, hγ, rfl⟩ := ZFSet.mem_prod.mp ha
      obtain ⟨δk, hδk, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hkω
      obtain ⟨nk, rfl⟩ := Ordinal.lt_omega0.mp hδk
      have hk1ω : insert (nk : Ordinal.{u}).toZFSet (nk : Ordinal.{u}).toZFSet ∈
          Ordinal.omega0.toZFSet := by
        rw [← Ordinal.toZFSet_add_one, ← Nat.cast_succ]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 (nk + 1))
      have hke := pair_zfApp_mem_of_isFunc heSeqFunc hkω
      have heMem := (ZFSet.pair_mem_prod.mp (heSeqFunc.1 hke)).2
      have hms := (hMaxStep γ hγ _ heMem).1
      refine ⟨βStepOp (nk : Ordinal.{u}).toZFSet γ,
        ⟨ZFSet.pair_mem_prod.mpr ⟨hk1ω, hms⟩, _, γ, _, _, rfl, hke, rfl, rfl⟩,
        fun y' ⟨_, k', γ', e', u', ha', hke', hu', hy'⟩ ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective ha'
      have heEq : e' = ZFSet.zfApp eSeq (nk : Ordinal.{u}).toZFSet :=
        (ZFSet.zfApp_eq_of_pair_mem heSeqFunc.isZFPartialFunc hke').symm
      rw [hy', hu', heEq]
  have h0ω : (0 : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
    Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos
  obtain ⟨βPairSeq, hβPSeqM, hβPSeqFunc, hβPSeq0, hβPSeqStep⟩ :=
    exists_nat_rec_func hzf hSβM
      (ZFSet.pair_mem_prod.mpr ⟨h0ω, ZFSet.mem_inter.mpr ⟨hαX, hαβ⟩⟩) hβStepM hβStepFunc
  let Rproj2 : ZFSet.{u} → ZFSet.{u} → Prop := fun n γ ↦
    ∃ k, ZFSet.pair n (ZFSet.pair k γ) ∈ βPairSeq
  have hRproj2Def : ModelDef M 2 fun xs ↦ Rproj2 (xs 0).1 (xs 1).1 :=
    ModelDef.congr (fun xs ↦ by
      simp only [Rproj2, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      constructor
      · rintro ⟨k, h⟩
        have hpM := pfa_pairR_mem htr (htr.mem_of_mem hβPSeqM h)
        exact ⟨⟨k, pfa_pairL_mem htr hpM⟩, ⟨ZFSet.pair k (xs 1).1, hpM⟩, rfl, h⟩
      · rintro ⟨k, w, hw, h⟩
        exact ⟨k.1, hw ▸ h⟩) <|
      ModelDef.ex <| ModelDef.ex <|
        ((uDef_isPair.toModelDef htr).relabel ![1, 3, 0]).and
          (mDef_pairMem_const htr ⟨βPairSeq, hβPSeqM⟩ 2 0)
  obtain ⟨βSeq, hβSeqM, hβSeqFunc, hβSeqMem⟩ :=
    exists_func_on_dom hzf hωM hXβM (R := Rproj2) hRproj2Def fun n hnω ↦ by
      have hp := pair_zfApp_mem_of_isFunc hβPSeqFunc hnω
      obtain ⟨k, _, γ, hγ, hEq⟩ := ZFSet.mem_prod.mp (ZFSet.pair_mem_prod.mp (hβPSeqFunc.1 hp)).2
      refine ⟨γ, ⟨hγ, k, hEq ▸ hp⟩, fun γ' ⟨_, k', h'⟩ ↦ ?_⟩
      have h1 := ZFSet.zfApp_eq_of_pair_mem hβPSeqFunc.isZFPartialFunc h'
      rw [hEq] at h1
      exact (ZFSet.pair_injective h1).2.symm
  let βAt : ℕ → ZFSet.{u} := fun n ↦ ZFSet.zfApp βSeq (n : Ordinal.{u}).toZFSet
  have hβPairAt : ∀ n : ℕ, ZFSet.zfApp βPairSeq (n : Ordinal.{u}).toZFSet =
      ZFSet.pair (n : Ordinal.{u}).toZFSet (βAt n) := by
    intro n
    induction n with
    | zero =>
      have h0p : ZFSet.pair (0 : Ordinal.{u}).toZFSet α ∈ βSeq :=
        (hβSeqMem _ h0ω α (ZFSet.mem_inter.mpr ⟨hαX, hαβ⟩)).mpr
          ⟨(0 : Ordinal.{u}).toZFSet, hβPSeq0 ▸ pair_zfApp_mem_of_isFunc hβPSeqFunc h0ω⟩
      have h0eq : βAt 0 = α := by
        simpa [βAt, Nat.cast_zero] using ZFSet.zfApp_eq_of_pair_mem hβSeqFunc.isZFPartialFunc h0p
      simpa [Nat.cast_zero, h0eq] using hβPSeq0
    | succ k ih =>
      have hkω : (k : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 k)
      have hk1ω : ((k + 1 : ℕ) : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 (k + 1))
      have hβk := zfApp_mem_of_isFunc hβSeqFunc hkω
      have hStepVal : ZFSet.zfApp βStepFn (ZFSet.pair (k : Ordinal.{u}).toZFSet (βAt k)) =
          βStepOp (k : Ordinal.{u}).toZFSet (βAt k) := by
        have hdom : ZFSet.pair (k : Ordinal.{u}).toZFSet (βAt k) ∈ Sβ :=
          ZFSet.pair_mem_prod.mpr ⟨hkω, hβk⟩
        have hke := pair_zfApp_mem_of_isFunc heSeqFunc hkω
        have hms := (hMaxStep (βAt k) hβk _ (ZFSet.pair_mem_prod.mp (heSeqFunc.1 hke)).2).1
        have hk1Eq : insert (k : Ordinal.{u}).toZFSet (k : Ordinal.{u}).toZFSet =
            ((k + 1 : ℕ) : Ordinal.{u}).toZFSet := by
          rw [← Ordinal.toZFSet_add_one, ← Nat.cast_succ]
        have hcod : βStepOp (k : Ordinal.{u}).toZFSet (βAt k) ∈ Sβ :=
          ZFSet.pair_mem_prod.mpr ⟨hk1Eq.symm ▸ hk1ω, hms⟩
        exact ZFSet.zfApp_eq_of_pair_mem hβStepFunc.isZFPartialFunc
          ((hβStepMem _ hdom _ hcod).mpr ⟨_, _, _, _, rfl, hke, rfl, rfl⟩)
      have hEq1 : ZFSet.zfApp βPairSeq ((k + 1 : ℕ) : Ordinal.{u}).toZFSet =
          ZFSet.pair ((k + 1 : ℕ) : Ordinal.{u}).toZFSet
            (insert (βAt k ∪ ZFSet.zfApp eSeq (k : Ordinal.{u}).toZFSet)
              (βAt k ∪ ZFSet.zfApp eSeq (k : Ordinal.{u}).toZFSet)) := by
        rw [hβPSeqStep k, ih, hStepVal]
        simp only [βStepOp]
        rw [← Ordinal.toZFSet_add_one, ← Nat.cast_succ]
      have hp1 := pair_zfApp_mem_of_isFunc hβPSeqFunc hk1ω
      rw [hEq1] at hp1
      have hke := pair_zfApp_mem_of_isFunc heSeqFunc hkω
      have hms := (hMaxStep (βAt k) hβk _ (ZFSet.pair_mem_prod.mp (heSeqFunc.1 hke)).2).1
      have hβk1 : βAt (k + 1) = insert (βAt k ∪ ZFSet.zfApp eSeq (k : Ordinal.{u}).toZFSet)
          (βAt k ∪ ZFSet.zfApp eSeq (k : Ordinal.{u}).toZFSet) :=
        ZFSet.zfApp_eq_of_pair_mem hβSeqFunc.isZFPartialFunc
          ((hβSeqMem _ hk1ω _ hms).mpr ⟨_, hp1⟩)
      rw [hEq1, hβk1]
  have hβ0 : ZFSet.zfApp βSeq (0 : Ordinal.{u}).toZFSet = α := by
    have h := hβPairAt 0; rw [Nat.cast_zero, hβPSeq0] at h
    exact (ZFSet.pair_injective h).2.symm
  have hβMem : ∀ n : ℕ, βAt n ∈ X ∩ βS := fun n ↦
    zfApp_mem_of_isFunc hβSeqFunc
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n))
  have hβStepMem' : ∀ n : ℕ, βAt n ∈ βAt (n + 1) ∧
      ZFSet.zfApp eSeq (n : Ordinal.{u}).toZFSet ∈ βAt (n + 1) := fun n ↦ by
    have hkω : (n : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)
    have hke := pair_zfApp_mem_of_isFunc heSeqFunc hkω
    have heMem := (ZFSet.pair_mem_prod.mp (heSeqFunc.1 hke)).2
    have hdom : ZFSet.pair (n : Ordinal.{u}).toZFSet (βAt n) ∈ Sβ :=
      ZFSet.pair_mem_prod.mpr ⟨hkω, hβMem n⟩
    have hms := hMaxStep (βAt n) (hβMem n) _ heMem
    have hk1Eq : insert (n : Ordinal.{u}).toZFSet (n : Ordinal.{u}).toZFSet =
        ((n + 1 : ℕ) : Ordinal.{u}).toZFSet := by
      rw [← Ordinal.toZFSet_add_one, ← Nat.cast_succ]
    have hk1ω : ((n + 1 : ℕ) : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 (n + 1))
    have hStepVal : ZFSet.zfApp βStepFn (ZFSet.pair (n : Ordinal.{u}).toZFSet (βAt n)) =
        βStepOp (n : Ordinal.{u}).toZFSet (βAt n) :=
      ZFSet.zfApp_eq_of_pair_mem hβStepFunc.isZFPartialFunc
        ((hβStepMem _ hdom _ (ZFSet.pair_mem_prod.mpr ⟨hk1Eq.symm ▸ hk1ω, hms.1⟩)).mpr
          ⟨_, _, _, _, rfl, hke, rfl, rfl⟩)
    have hEq := hβPairAt (n + 1)
    rw [hβPSeqStep n, hβPairAt n, hStepVal] at hEq
    have hβEq := (ZFSet.pair_injective hEq).2
    rw [← hβEq]
    exact ⟨hms.2.1, hms.2.2⟩
  have hβMono : ∀ m n : ℕ, m ≤ n → βAt m ⊆ βAt n := by
    intro m n hmn
    induction hmn with
    | refl => exact fun _ h ↦ h
    | @step k _ ih =>
      have hOrd := hβOrd.mem (ZFSet.mem_inter.mp (hβMem (k + 1))).2
      exact fun z hz ↦ hOrd.isTransitive (βAt k) (hβStepMem' k).1 (ih hz)
  have hβCofinal : ∀ γ ∈ X ∩ βS, ∃ n : ℕ, γ ∈ βAt (n + 1) := fun γ hγ ↦ by
    obtain ⟨n, hn⟩ := heSeqSurj γ hγ
    exact ⟨n, (ZFSet.zfApp_eq_of_pair_mem heSeqFunc.isZFPartialFunc hn) ▸ (hβStepMem' n).2⟩
  exact ⟨dSeq, βSeq, hdSeqM, hdSeqFunc, fun D hDX hD ↦ hdSeqSurj D (ZFSet.mem_sep.mpr ⟨hDX, hD⟩),
    hβSeqM, hβSeqFunc, hβ0, fun n ↦ (hβStepMem' n).1, hβMono, hβCofinal⟩

end LimitSeq

end ZFClass
