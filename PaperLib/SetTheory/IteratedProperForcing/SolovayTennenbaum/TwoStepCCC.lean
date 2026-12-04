module

public import PaperLib.SetTheory.IteratedProperForcing.SolovayTennenbaum.ForcingPreservation

/-!
# Two-Step CCC Forcing Iterations and Order-Isomorphism Transport

Construction (under standard Lean axioms) of the two-step forcing iteration `P * Q̇` (for a ground
forcing poset `(pSet, leP, oneP)` and a ground carrier `θ` equipped with a `P`-name `leName` forced
by `oneP` to be a ccc forcing preorder with top `oneQ`), together with:

1. Definability and internal membership of `(twoStepPoset, twoStepLe, twoStepOne)` in any
   transitive $\mathrm{ZF}$-model `M`.
2. Syntactic forcing consequences of `posetFormula` (`oneQ ∈ θ`, reflexivity, transitivity, top
   element), establishing `ZFSet.IsZFForcingPoset` for `P * Q̇`.
3. Direct constructive, purely-syntactic proof inside `M` (requiring no generic filter) that
   `M.HasModelCCC (P * Q̇)` holds whenever `M.HasModelCCC P` and `oneP ⊩ cccFormula(θ̌, leName,
   oneQ̌, ω̌)` (`ZFClass.hasModelCCC_twoStep`).
4. Transport of `M.HasModelCCC` across internal order isomorphisms
   (`ZFClass.hasModelCCC_of_orderIso`).

## Main declarations

- `ZFSet.StFrcsEq.pairName_congr`.
- `ZFSet.twoStepPoset`, `ZFSet.twoStepOne`, `ZFSet.twoStepLe`.
- `ZFClass.isZFForcingPoset_twoStep`.
- `ZFClass.IsZFCModel.isModelCountable_of_surj`, `ZFClass.IsZFCModel.isModelCountable_of_def_image`.
- `ZFClass.hasModelCCC_twoStep`, `ZFClass.hasModelCCC_of_orderIso`.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language

private lemma pair_left_mem {M : ZFClass.{u}} (hM : M.IsTransitiveClass) {a b : ZFSet.{u}}
    (h : ZFSet.pair a b ∈ M) : a ∈ M :=
  hM.mem_of_mem (hM.mem_of_mem h (ZFSet.mem_insert _ _)) (ZFSet.mem_singleton.mpr rfl)

private lemma pair_right_mem {M : ZFClass.{u}} (hM : M.IsTransitiveClass) {a b : ZFSet.{u}}
    (h : ZFSet.pair a b ∈ M) : b ∈ M :=
  hM.mem_of_mem (hM.mem_of_mem h (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)))
    (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))

namespace ZFSet

/-- `stPairNm` respects `StFrcsEq` in both arguments. -/
theorem StFrcsEq.pairName_congr {pSet leSet one p s s' t t' : ZFSet.{u}}
    (hP : IsZFForcingPoset pSet leSet one)
    (hs : StFrcsEq pSet leSet p s s') (ht : StFrcsEq pSet leSet p t t') :
    StFrcsEq pSet leSet p (stPairNm one s t) (stPairNm one s' t') := by
  rw [pairName_def, pairName_def]
  exact StFrcsEq.upairName_congr hP
    (StFrcsEq.upairName_congr hP hs hs) (StFrcsEq.upairName_congr hP hs ht)

/-! ### 1. Two-Step Forcing Poset `P * Q̇` -/

/-- Underlying condition set `P × θ` of the two-step iteration `P * Q̇`. -/
def twoStepPoset (pSet θ : ZFSet.{u}) : ZFSet.{u} := pSet.prod θ

theorem twoStepPoset_def (pSet θ : ZFSet.{u}) : twoStepPoset pSet θ = pSet.prod θ := rfl

@[simp]
theorem mem_twoStepPoset_iff {pSet θ z : ZFSet.{u}} :
    z ∈ twoStepPoset pSet θ ↔ ∃ p ∈ pSet, ∃ q ∈ θ, z = pair p q := by
  rw [twoStepPoset_def, mem_prod]

/-- Top condition `pair oneP oneQ` of the two-step iteration `P * Q̇`. -/
def twoStepOne (oneP oneQ : ZFSet.{u}) : ZFSet.{u} := pair oneP oneQ

theorem twoStepOne_def (oneP oneQ : ZFSet.{u}) : twoStepOne oneP oneQ = pair oneP oneQ := rfl

/-- Extension preorder on `twoStepPoset pSet θ`: `(p', q') ≤ (p, q)` iff `p' ≤_P p` and
`p' ⊩ (check q', check q) ∈ leName`. -/
def twoStepLe (pSet leP oneP θ leName : ZFSet.{u}) : ZFSet.{u} :=
  ((twoStepPoset pSet θ).prod (twoStepPoset pSet θ)).sep fun z ↦
    ∃ p' q' p q : ZFSet.{u}, z = pair (pair p' q') (pair p q) ∧
      pair p' p ∈ leP ∧ StFrcsMem pSet leP p' (checkName oneP (pair q' q)) leName

theorem twoStepLe_def (pSet leP oneP θ leName : ZFSet.{u}) :
    twoStepLe pSet leP oneP θ leName =
      ((twoStepPoset pSet θ).prod (twoStepPoset pSet θ)).sep fun z ↦
        ∃ p' q' p q : ZFSet.{u}, z = pair (pair p' q') (pair p q) ∧
          pair p' p ∈ leP ∧ StFrcsMem pSet leP p' (checkName oneP (pair q' q)) leName := rfl

@[simp]
theorem pair_mem_twoStepLe_iff {pSet leP oneP θ leName p' q' p q : ZFSet.{u}} :
    pair (pair p' q') (pair p q) ∈ twoStepLe pSet leP oneP θ leName ↔
      p' ∈ pSet ∧ q' ∈ θ ∧ p ∈ pSet ∧ q ∈ θ ∧ pair p' p ∈ leP ∧
        StFrcsMem pSet leP p' (checkName oneP (pair q' q)) leName := by
  rw [twoStepLe_def, mem_sep, pair_mem_prod, twoStepPoset_def, pair_mem_prod, pair_mem_prod]
  constructor
  · rintro ⟨⟨⟨hp', hq'⟩, ⟨hp, hq⟩⟩, p₁', q₁', p₁, q₁, hEq, hle, hFm⟩
    obtain ⟨hl, hr⟩ := pair_injective hEq
    obtain ⟨rfl, rfl⟩ := pair_injective hl
    obtain ⟨rfl, rfl⟩ := pair_injective hr
    exact ⟨hp', hq', hp, hq, hle, hFm⟩
  · rintro ⟨hp', hq', hp, hq, hle, hFm⟩
    exact ⟨⟨⟨hp', hq'⟩, ⟨hp, hq⟩⟩, p', q', p, q, rfl, hle, hFm⟩

end ZFSet

namespace ZFClass

variable {M : ZFClass.{u}}

theorem twoStepPoset_mem (hrud : M.IsRudimentaryClosed) {pSet θ : ZFSet.{u}}
    (hpM : pSet ∈ M) (hθM : θ ∈ M) : ZFSet.twoStepPoset pSet θ ∈ M :=
  hrud.prod_mem hpM hθM

theorem twoStepOne_mem (hrud : M.IsRudimentaryClosed) {oneP oneQ : ZFSet.{u}}
    (honePM : oneP ∈ M) (honeQM : oneQ ∈ M) : ZFSet.twoStepOne oneP oneQ ∈ M :=
  hrud.pair_mem honePM honeQM

theorem twoStepLe_mem (hZF : M.IsZFModel) {pSet leP oneP θ leName : ZFSet.{u}}
    (hpM : pSet ∈ M) (hlePM : leP ∈ M) (honePM : oneP ∈ M) (hθM : θ ∈ M) (hleNameM : leName ∈ M) :
    ZFSet.twoStepLe pSet leP oneP θ leName ∈ M := by
  have htr := hZF.isTransitiveClass
  have hrud := hZF.isRudimentaryClosed
  have hcomp := hZF.satisfiesComprehension
  have hdomM : (ZFSet.twoStepPoset pSet θ).prod (ZFSet.twoStepPoset pSet θ) ∈ M :=
    hrud.prod_mem (twoStepPoset_mem hrud hpM hθM) (twoStepPoset_mem hrud hpM hθM)
  have hFm : M.StDef (n := 3) fun ys ↦
      ZFSet.StFrcsMem pSet leP (ys 0).1 (ZFSet.checkName oneP (ZFSet.pair (ys 1).1 (ys 2).1))
        leName := by
    have hstep : M.StDef (n := 5) fun zs ↦
        (zs 0).1 = ZFSet.pair (zs 3).1 (zs 4).1 ∧
        (zs 1).1 = ZFSet.checkName oneP (zs 0).1 ∧
        ZFSet.StFrcsMem pSet leP (zs 2).1 (zs 1).1 leName := by
      have hp' := (isDef_isPair htr).relabel (n := 5) ![3, 4, 0]
      have hc' := ((isDef_isCheckName hZF).fix ⟨oneP, honePM⟩).relabel (n := 5) ![0, 1]
      have hm' := (((((isDef_forcesMem hZF).fix ⟨pSet, hpM⟩).fix ⟨leP, hlePM⟩).relabel
        (n := 3) ![1, 2, 0]).fix ⟨leName, hleNameM⟩).relabel (n := 5) ![2, 1]
      exact hp'.and (hc'.and hm')
    exact hstep.ex.ex.congr fun ys ↦
      ⟨fun h ↦ ⟨⟨ZFSet.checkName oneP (ZFSet.pair (ys 1).1 (ys 2).1),
          hZF.stChckNam_mem honePM (hrud.pair_mem (ys 1).2 (ys 2).2)⟩,
        ⟨ZFSet.pair (ys 1).1 (ys 2).1, hrud.pair_mem (ys 1).2 (ys 2).2⟩, rfl, rfl, h⟩,
       fun ⟨_, _, hpr, hc, h⟩ ↦ by rw [hc, hpr] at h; exact h⟩
  have hD : M.StDef (n := 1) fun xs ↦
      ∃ p' q' p q : M, (xs 0).1 = ZFSet.pair (ZFSet.pair p'.1 q'.1) (ZFSet.pair p.1 q.1) ∧
        ZFSet.pair p'.1 p.1 ∈ leP ∧
        ZFSet.StFrcsMem pSet leP p'.1 (ZFSet.checkName oneP (ZFSet.pair q'.1 q.1)) leName := by
    have h7 : M.StDef (n := 7) fun zs ↦
        (zs 0).1 = ZFSet.pair (zs 2).1 (zs 3).1 ∧
        (zs 1).1 = ZFSet.pair (zs 4).1 (zs 5).1 ∧
        (zs 6).1 = ZFSet.pair (zs 0).1 (zs 1).1 ∧
        ZFSet.pair (zs 2).1 (zs 4).1 ∈ leP ∧
        ZFSet.StFrcsMem pSet leP (zs 2).1 (ZFSet.checkName oneP (ZFSet.pair (zs 3).1 (zs 5).1))
          leName :=
      ((isDef_isPair htr).relabel (n := 7) ![2, 3, 0]).and <|
      ((isDef_isPair htr).relabel (n := 7) ![4, 5, 1]).and <|
      ((isDef_isPair htr).relabel (n := 7) ![0, 1, 6]).and <|
      ((stDef_pairMem_const htr ⟨leP, hlePM⟩ 0 1).relabel (n := 7) ![2, 4]).and <|
      (hFm.relabel (n := 7) ![2, 3, 5])
    exact h7.ex.ex.ex.ex.ex.ex.congr fun xs ↦
      ⟨fun ⟨p', q', p, q, hEq, hle, hf⟩ ↦
        ⟨q, p, q', p', ⟨ZFSet.pair p.1 q.1, hrud.pair_mem p.2 q.2⟩,
          ⟨ZFSet.pair p'.1 q'.1, hrud.pair_mem p'.2 q'.2⟩, rfl, rfl, hEq, hle, hf⟩,
       fun ⟨q, p, q', p', _, _, h1, h2, hEq, hle, hf⟩ ↦
        ⟨p', q', p, q, h1 ▸ h2 ▸ hEq, hle, hf⟩⟩
  have hEq : ZFSet.twoStepLe pSet leP oneP θ leName =
      ((ZFSet.twoStepPoset pSet θ).prod (ZFSet.twoStepPoset pSet θ)).sep (fun z ↦
        ∃ p' q' p q : M, z = ZFSet.pair (ZFSet.pair p'.1 q'.1) (ZFSet.pair p.1 q.1) ∧
          ZFSet.pair p'.1 p.1 ∈ leP ∧
          ZFSet.StFrcsMem pSet leP p'.1 (ZFSet.checkName oneP (ZFSet.pair q'.1 q.1)) leName) := by
    refine ZFSet.ext fun z ↦ ?_
    rw [ZFSet.twoStepLe_def, ZFSet.mem_sep, ZFSet.mem_sep]
    refine and_congr_right fun hz ↦ ⟨fun ⟨p', q', p, q, hEq, hle, hf⟩ ↦ ?_,
      fun ⟨p', q', p, q, hEq, hle, hf⟩ ↦ ⟨p'.1, q'.1, p.1, q.1, hEq, hle, hf⟩⟩
    have hzM := htr.mem_of_mem hdomM hz
    have hlM := pair_left_mem htr (hEq ▸ hzM)
    have hrM := pair_right_mem htr (hEq ▸ hzM)
    exact ⟨⟨p', pair_left_mem htr hlM⟩, ⟨q', pair_right_mem htr hlM⟩,
      ⟨p, pair_left_mem htr hrM⟩, ⟨q, pair_right_mem htr hrM⟩, hEq, hle, hf⟩
  rw [hEq]
  exact hD.sep_mem htr hcomp hdomM

/-! ### 2. Syntactic Consequences of `posetFormula` -/

private lemma eval_setVar {n : ℕ} (xs : Fin n → M) (i : Fin n) :
    ZFClass.evalNameM (setVar i) Empty.elim xs = xs i := rfl

/-- If `p ⊩ posetFormula 0 1 2 xs` with `xs 0 = check θ`, `xs 2 = check oneQ`, then `oneQ ∈ θ`. -/
theorem forces_posetFormula_one_mem {pSet leP oneP p θ oneQ : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leP oneP) {n : ℕ} {iP iR i1 : Fin n} (xs : Fin n → M)
    (h0 : (xs iP).1 = ZFSet.checkName oneP θ) (h2 : (xs i1).1 = ZFSet.checkName oneP oneQ)
    (hF : M.StFrcs pSet leP Empty.elim (posetFormula iP iR i1) p xs) :
    oneQ ∈ θ := by
  rw [posetFormula_def, stFrcs_inf_iff hP, stFrcs_inf_iff hP, stFrcs_inf_iff hP,
    stFrcs_inf_iff hP] at hF
  have hmem : ZFSet.StFrcsMem pSet leP p (xs i1).1 (xs iP).1 := hF.1.1.1.1
  rw [h0, h2] at hmem
  exact (ZFSet.stFrcsMem_checkName_iff hP hmem.mem_poset).mp hmem

private lemma forces_posetFormula_unpack {M : ZFClass.{u}} {pSet leP oneP p : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leP oneP) {n : ℕ} {iP iR i1 : Fin n} {xs : Fin n → M}
    (hF : M.StFrcs pSet leP Empty.elim (posetFormula iP iR i1) p xs) :
    p ∈ pSet ∧
    M.StFrcs pSet leP Empty.elim
      (∀' (((setVar (Fin.last n)).bdMem (setVar iP.castSucc)) ⟹
        pairMemFormula (Fin.last n) (Fin.last n) iR.castSucc)) p xs ∧
    M.StFrcs pSet leP Empty.elim
      (∀' (∀' (∀' (((setVar (Fin.last n).castSucc.castSucc).bdMem
        (setVar iP.castSucc.castSucc.castSucc)) ⟹
        (((setVar (Fin.last (n + 1)).castSucc).bdMem (setVar iP.castSucc.castSucc.castSucc)) ⟹
        (((setVar (Fin.last (n + 2))).bdMem (setVar iP.castSucc.castSucc.castSucc)) ⟹
        (pairMemFormula (Fin.last n).castSucc.castSucc (Fin.last (n + 1)).castSucc
          iR.castSucc.castSucc.castSucc ⟹
        (pairMemFormula (Fin.last (n + 1)).castSucc (Fin.last (n + 2))
          iR.castSucc.castSucc.castSucc ⟹
        pairMemFormula (Fin.last n).castSucc.castSucc (Fin.last (n + 2))
          iR.castSucc.castSucc.castSucc)))))))) p xs ∧
    M.StFrcs pSet leP Empty.elim
      (∀' (((setVar (Fin.last n)).bdMem (setVar iP.castSucc)) ⟹
        pairMemFormula (Fin.last n) i1.castSucc iR.castSucc)) p xs := by
  have hp := hF.mem_poset
  rw [posetFormula_def, stFrcs_inf_iff hP, stFrcs_inf_iff hP, stFrcs_inf_iff hP,
    stFrcs_inf_iff hP] at hF
  exact ⟨hp, hF.1.1.2, hF.1.2, hF.2⟩

/-- If `p ⊩ posetFormula` for `(check θ, leName, check oneQ)`, then
`p ⊩ (check q, check q) ∈ leName` for every `q ∈ θ`. -/
theorem forces_posetFormula_refl (hZF : M.IsZFModel) {pSet leP oneP p θ leName : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leP oneP) (honePM : oneP ∈ M)
    (hθM : θ ∈ M) {n : ℕ} {iP iR i1 : Fin n} (xs : Fin n → M)
    (h0 : (xs iP).1 = ZFSet.checkName oneP θ) (h1 : (xs iR).1 = leName)
    (hF : M.StFrcs pSet leP Empty.elim (posetFormula iP iR i1) p xs)
    {q : ZFSet.{u}} (hq : q ∈ θ) :
    ZFSet.StFrcsMem pSet leP p (ZFSet.checkName oneP (ZFSet.pair q q)) leName := by
  obtain ⟨hp, hRefl, _, _⟩ := forces_posetFormula_unpack hP hF
  let cq : M := ⟨ZFSet.checkName oneP q,
    hZF.stChckNam_mem honePM (hZF.isTransitiveClass.mem_of_mem hθM hq)⟩
  have hqMem : M.StFrcs pSet leP Empty.elim
      ((setVar (Fin.last n)).bdMem (setVar iP.castSucc)) p (Fin.snoc (α := fun _ ↦ M) xs cq) := by
    rw [forces_bdMem, eval_setVar, eval_setVar, Fin.snoc_last, Fin.snoc_castSucc, h0]
    exact (ZFSet.stFrcsMem_checkName_iff hP hp).mpr hq
  have hstep := (hRefl.2 cq).2 p hp (hP.2.2.1 p hp) hqMem
  have hres := (forces_pairMemFormula_checkName_iff hZF.isTransitiveClass hZF.isRudimentaryClosed
    hP honePM (Fin.last n) (Fin.last n) iR.castSucc (Fin.snoc (α := fun _ ↦ M) xs cq)
    (by rw [Fin.snoc_last]) (by rw [Fin.snoc_last])).mp hstep
  simpa only [Fin.snoc_castSucc, h1] using hres

/-- If `p ⊩ posetFormula` for `(check θ, leName, check oneQ)`, then `leName` is forced to be
transitive on check names of elements of `θ`. -/
theorem forces_posetFormula_trans (hZF : M.IsZFModel) {pSet leP oneP p θ leName : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leP oneP) (honePM : oneP ∈ M)
    (hθM : θ ∈ M) {n : ℕ} {iP iR i1 : Fin n} (xs : Fin n → M)
    (h0 : (xs iP).1 = ZFSet.checkName oneP θ) (h1 : (xs iR).1 = leName)
    (hF : M.StFrcs pSet leP Empty.elim (posetFormula iP iR i1) p xs)
    {q₁ q₂ q₃ : ZFSet.{u}} (hq₁ : q₁ ∈ θ) (hq₂ : q₂ ∈ θ) (hq₃ : q₃ ∈ θ)
    (h12 : ZFSet.StFrcsMem pSet leP p (ZFSet.checkName oneP (ZFSet.pair q₁ q₂)) leName)
    (h23 : ZFSet.StFrcsMem pSet leP p (ZFSet.checkName oneP (ZFSet.pair q₂ q₃)) leName) :
    ZFSet.StFrcsMem pSet leP p (ZFSet.checkName oneP (ZFSet.pair q₁ q₃)) leName := by
  obtain ⟨hp, _, hTrans, _⟩ := forces_posetFormula_unpack hP hF
  have htr := hZF.isTransitiveClass
  have hrud := hZF.isRudimentaryClosed
  let c1 : M := ⟨ZFSet.checkName oneP q₁, hZF.stChckNam_mem honePM (htr.mem_of_mem hθM hq₁)⟩
  let c2 : M := ⟨ZFSet.checkName oneP q₂, hZF.stChckNam_mem honePM (htr.mem_of_mem hθM hq₂)⟩
  let c3 : M := ⟨ZFSet.checkName oneP q₃, hZF.stChckNam_mem honePM (htr.mem_of_mem hθM hq₃)⟩
  let ys : Fin (n + 3) → M :=
    Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) xs c1) c2) c3
  have hyP : (ys iP.castSucc.castSucc.castSucc).1 = ZFSet.checkName oneP θ := by
    simp only [ys, Fin.snoc_castSucc, h0]
  have hyR : (ys iR.castSucc.castSucc.castSucc).1 = leName := by
    simp only [ys, Fin.snoc_castSucc, h1]
  have hy1 : (ys (Fin.last n).castSucc.castSucc).1 = ZFSet.checkName oneP q₁ := by
    simp only [ys, Fin.snoc_castSucc, Fin.snoc_last]; rfl
  have hy2 : (ys (Fin.last (n + 1)).castSucc).1 = ZFSet.checkName oneP q₂ := by
    simp only [ys, Fin.snoc_castSucc, Fin.snoc_last]; rfl
  have hy3 : (ys (Fin.last (n + 2))).1 = ZFSet.checkName oneP q₃ := by
    simp only [ys, Fin.snoc_last]; rfl
  have hm1 : M.StFrcs pSet leP Empty.elim
      ((setVar (Fin.last n).castSucc.castSucc).bdMem
        (setVar iP.castSucc.castSucc.castSucc)) p ys := by
    rw [forces_bdMem, eval_setVar, eval_setVar, hy1, hyP]
    exact (ZFSet.stFrcsMem_checkName_iff hP hp).mpr hq₁
  have hm2 : M.StFrcs pSet leP Empty.elim
      ((setVar (Fin.last (n + 1)).castSucc).bdMem (setVar iP.castSucc.castSucc.castSucc)) p ys := by
    rw [forces_bdMem, eval_setVar, eval_setVar, hy2, hyP]
    exact (ZFSet.stFrcsMem_checkName_iff hP hp).mpr hq₂
  have hm3 : M.StFrcs pSet leP Empty.elim
      ((setVar (Fin.last (n + 2))).bdMem (setVar iP.castSucc.castSucc.castSucc)) p ys := by
    rw [forces_bdMem, eval_setVar, eval_setVar, hy3, hyP]
    exact (ZFSet.stFrcsMem_checkName_iff hP hp).mpr hq₃
  have hp12 : M.StFrcs pSet leP Empty.elim
      (pairMemFormula (Fin.last n).castSucc.castSucc (Fin.last (n + 1)).castSucc
        iR.castSucc.castSucc.castSucc) p ys :=
    (forces_pairMemFormula_checkName_iff htr hrud hP honePM _ _ _ ys hy1 hy2).mpr (hyR ▸ h12)
  have hp23 : M.StFrcs pSet leP Empty.elim
      (pairMemFormula (Fin.last (n + 1)).castSucc (Fin.last (n + 2))
        iR.castSucc.castSucc.castSucc) p ys :=
    (forces_pairMemFormula_checkName_iff htr hrud hP honePM _ _ _ ys hy2 hy3).mpr (hyR ▸ h23)
  have htrStep := (((hTrans.2 c1).2 c2).2 c3)
  have href := hP.2.2.1 p hp
  have hp13 := (((((htrStep.2 p hp href hm1).2 p hp href hm2).2 p hp href hm3).2 p hp href hp12).2
    p hp href hp23)
  have hres := (forces_pairMemFormula_checkName_iff htr hrud hP honePM _ _ _ ys hy1 hy3).mp hp13
  rwa [hyR] at hres

/-- If `p ⊩ posetFormula` for `(check θ, leName, check oneQ)`, then `p ⊩ (check q, check oneQ) ∈
leName` for every `q ∈ θ`. -/
theorem forces_posetFormula_top (hZF : M.IsZFModel) {pSet leP oneP p θ leName oneQ : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leP oneP) (honePM : oneP ∈ M)
    (hθM : θ ∈ M) {n : ℕ} {iP iR i1 : Fin n} (xs : Fin n → M)
    (h0 : (xs iP).1 = ZFSet.checkName oneP θ) (h1 : (xs iR).1 = leName)
    (h2 : (xs i1).1 = ZFSet.checkName oneP oneQ)
    (hF : M.StFrcs pSet leP Empty.elim (posetFormula iP iR i1) p xs)
    {q : ZFSet.{u}} (hq : q ∈ θ) :
    ZFSet.StFrcsMem pSet leP p (ZFSet.checkName oneP (ZFSet.pair q oneQ)) leName := by
  obtain ⟨hp, _, _, hTop⟩ := forces_posetFormula_unpack hP hF
  have htr := hZF.isTransitiveClass
  have hrud := hZF.isRudimentaryClosed
  let cq : M := ⟨ZFSet.checkName oneP q, hZF.stChckNam_mem honePM (htr.mem_of_mem hθM hq)⟩
  have hqMem : M.StFrcs pSet leP Empty.elim
      ((setVar (Fin.last n)).bdMem (setVar iP.castSucc)) p (Fin.snoc (α := fun _ ↦ M) xs cq) := by
    rw [forces_bdMem]
    change ZFSet.StFrcsMem pSet leP p (Fin.snoc (α := fun _ ↦ M) xs cq (Fin.last n)).1
      (Fin.snoc (α := fun _ ↦ M) xs cq iP.castSucc).1
    rw [Fin.snoc_last, Fin.snoc_castSucc, h0]
    exact (ZFSet.stFrcsMem_checkName_iff hP hp).mpr hq
  have hstep := (hTop.2 cq).2 p hp (hP.2.2.1 p hp) hqMem
  have hres := (forces_pairMemFormula_checkName_iff htr hrud hP honePM (Fin.last n) i1.castSucc
    iR.castSucc (Fin.snoc (α := fun _ ↦ M) xs cq)
    (by rw [Fin.snoc_last]) (by rw [Fin.snoc_castSucc, h2])).mp hstep
  simpa only [Fin.snoc_castSucc, h1] using hres

/-- If `oneP ⊩ posetFormula` for `(check θ, leName, check oneQ)`, then `(twoStepPoset, twoStepLe,
twoStepOne)` is a `ZFSet.IsZFForcingPoset`. -/
theorem isZFForcingPoset_twoStep (hZF : M.IsZFModel) {pSet leP oneP θ leName oneQ : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leP oneP) (honePM : oneP ∈ M)
    (hθM : θ ∈ M) {n : ℕ} {iP iR i1 : Fin n} (xs : Fin n → M)
    (h0 : (xs iP).1 = ZFSet.checkName oneP θ) (h1 : (xs iR).1 = leName)
    (h2 : (xs i1).1 = ZFSet.checkName oneP oneQ)
    (hF : M.StFrcs pSet leP Empty.elim (posetFormula iP iR i1) oneP xs) :
    ZFSet.IsZFForcingPoset (ZFSet.twoStepPoset pSet θ)
      (ZFSet.twoStepLe pSet leP oneP θ leName) (ZFSet.twoStepOne oneP oneQ) := by
  have honeQθ : oneQ ∈ θ := forces_posetFormula_one_mem hP xs h0 h2 hF
  refine ⟨ZFSet.mem_twoStepPoset_iff.mpr ⟨oneP, hP.1, oneQ, honeQθ, rfl⟩,
    ZFSet.sep_subset, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp, q, hq, rfl⟩ := ZFSet.mem_twoStepPoset_iff.mp hx
    exact ZFSet.pair_mem_twoStepLe_iff.mpr ⟨hp, hq, hp, hq, hP.2.2.1 p hp,
      forces_posetFormula_refl hZF hP honePM hθM xs h0 h1
        (hF.mono hP hp (hP.2.2.2.2 p hp)) hq⟩
  · intro x hx y hy z hz hxy hyz
    obtain ⟨p₁, hp₁, q₁, hq₁, rfl⟩ := ZFSet.mem_twoStepPoset_iff.mp hx
    obtain ⟨p₂, hp₂, q₂, hq₂, rfl⟩ := ZFSet.mem_twoStepPoset_iff.mp hy
    obtain ⟨p₃, hp₃, q₃, hq₃, rfl⟩ := ZFSet.mem_twoStepPoset_iff.mp hz
    have h12 := ZFSet.pair_mem_twoStepLe_iff.mp hxy
    have h23 := ZFSet.pair_mem_twoStepLe_iff.mp hyz
    refine ZFSet.pair_mem_twoStepLe_iff.mpr
      ⟨hp₁, hq₁, hp₃, hq₃, hP.2.2.2.1 p₁ hp₁ p₂ hp₂ p₃ hp₃ h12.2.2.2.2.1 h23.2.2.2.2.1, ?_⟩
    exact forces_posetFormula_trans hZF hP honePM hθM xs h0 h1
      (hF.mono hP hp₁ (hP.2.2.2.2 p₁ hp₁)) hq₁ hq₂ hq₃
      h12.2.2.2.2.2 (h23.2.2.2.2.2.mono hP hp₁ h12.2.2.2.2.1)
  · intro x hx
    obtain ⟨p, hp, q, hq, rfl⟩ := ZFSet.mem_twoStepPoset_iff.mp hx
    exact ZFSet.pair_mem_twoStepLe_iff.mpr ⟨hp, hq, hP.1, honeQθ, hP.2.2.2.2 p hp,
      forces_posetFormula_top hZF hP honePM hθM xs h0 h1 h2
        (hF.mono hP hp (hP.2.2.2.2 p hp)) hq⟩

/-! ### 3. Countable Images under Surjections and Definable Operations -/

/-- Any surjective image in `M` of an `M`-countable set is `M`-countable. -/
theorem IsZFCModel.isModelCountable_of_surj (hM : M.IsZFCModel) {A B f : ZFSet.{u}}
    (hA : M.IsModelCountable A) (hBM : B ∈ M) (hfM : f ∈ M)
    (hf : ZFSet.IsFunc A B f) (hsurj : ∀ b ∈ B, ∃ a ∈ A, ZFSet.pair a b ∈ f) :
    M.IsModelCountable B := by
  have hZF := hM.isZFModel
  let R : ZFSet.{u} := ZFSet.funcInv B A f
  have hRM : R ∈ M := hZF.funcInv_mem hA.1 hBM hfM
  have hRtot : ∀ b ∈ B, ∃ a ∈ A, ZFSet.pair b a ∈ R := fun b hb ↦ by
    obtain ⟨a, ha, hab⟩ := hsurj b hb
    exact ⟨a, ha, ZFSet.pair_mem_funcInv_iff.mpr ⟨hb, ha, hab⟩⟩
  obtain ⟨g, hgM, hgf, hgR⟩ := hM.exists_choice_func hBM hA.1 hRM hRtot
  have hgInj : ZFSet.IsZFInjection B A g :=
    ⟨hgf, fun b₁ _ b₂ _ a h1 h2 ↦ by
      have ha1 := ZFSet.pair_mem_funcInv_iff.mp (hgR b₁ a h1)
      have ha2 := ZFSet.pair_mem_funcInv_iff.mp (hgR b₂ a h2)
      exact (hf.2 a ha1.2.1).unique ha1.2.2 ha2.2.2⟩
  exact hZF.isModelCountable_of_inj hBM hgM hgInj hA

/-- The image `{F x | x ∈ X}` of an `M`-countable set `X` under a first-order definable map `F`
preserving membership in `M` belongs to `M` and is `M`-countable. -/
theorem IsZFCModel.isModelCountable_of_def_image (hM : M.IsZFCModel) {X : ZFSet.{u}}
    (hX : M.IsModelCountable X) {F : ZFSet.{u} → ZFSet.{u}}
    (hFM : ∀ x ∈ X, F x ∈ M)
    (hDef : M.StDef 2 fun xs ↦ (xs 1).1 = F (xs 0).1) :
    ∃ ℱ ∈ M, (∀ z, z ∈ ℱ ↔ ∃ x ∈ X, z = F x) ∧ M.IsModelCountable ℱ := by
  have hZF := hM.isZFModel
  have htr := hZF.isTransitiveClass
  have hrud := hZF.isRudimentaryClosed
  have hcomp := hZF.satisfiesComprehension
  obtain ⟨ℱ, hℱM, hℱspec⟩ := hDef.replacement (P := fun x y ↦ y.1 = F x.1)
    hZF.satisfiesReplacement hX.1
    fun x hx ↦ ⟨⟨F x.1, hFM x.1 hx⟩, rfl, fun y hy ↦ Subtype.ext hy⟩
  have hmem : ∀ z, z ∈ ℱ ↔ ∃ x ∈ X, z = F x := fun z ↦ by
    rw [hℱspec]
    exact ⟨fun ⟨_, x, hx, hEq⟩ ↦ ⟨x.1, hx, hEq⟩,
      fun ⟨x, hx, hEq⟩ ↦ ⟨hEq ▸ hFM x hx, ⟨x, htr.mem_of_mem hX.1 hx⟩, hx, hEq⟩⟩
  let g : ZFSet.{u} := (X.prod ℱ).sep fun p ↦ ∃ x y : M, p = ZFSet.pair x.1 y.1 ∧ y.1 = F x.1
  have hgM : g ∈ M := by
    have hD : M.StDef (n := 1) fun xs ↦
        ∃ x y : M, (xs 0).1 = ZFSet.pair x.1 y.1 ∧ y.1 = F x.1 :=
      (((isDef_isPair htr).relabel (n := 3) ![1, 0, 2]).and
        (hDef.relabel (n := 3) ![1, 0])).ex.ex
    exact hD.sep_mem htr hcomp (hrud.prod_mem hX.1 hℱM)
  have hgf : ZFSet.IsFunc X ℱ g := by
    refine ⟨ZFSet.sep_subset, fun x hx ↦ ?_⟩
    have hFxℱ : F x ∈ ℱ := (hmem _).mpr ⟨x, hx, rfl⟩
    refine ⟨F x, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hx, hFxℱ⟩,
      ⟨x, htr.mem_of_mem hX.1 hx⟩, ⟨F x, hFM x hx⟩, rfl, rfl⟩, fun y hy ↦ ?_⟩
    obtain ⟨_, x', y', hEq, hyF⟩ := ZFSet.mem_sep.mp hy
    obtain ⟨hx', hy'⟩ := ZFSet.pair_injective hEq
    rw [hy', hyF, ← hx']
  have hsurj : ∀ y ∈ ℱ, ∃ x ∈ X, ZFSet.pair x y ∈ g := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := (hmem y).mp hy
    exact ⟨x, hx, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩,
      ⟨x, htr.mem_of_mem hX.1 hx⟩, ⟨F x, hFM x hx⟩, rfl, rfl⟩⟩
  exact ⟨ℱ, hℱM, hmem, hM.isModelCountable_of_surj hX hℱM hgM hgf hsurj⟩

/-! ### 4. Purely-Syntactic Two-Step CCC Preservation -/

private lemma forces_injFormula_tot (hZF : M.IsZFModel) {pSet leP oneP e r q Å f : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leP oneP) (honePM : oneP ∈ M)
    (hqM : q ∈ M) (xs : Fin 6 → M)
    (h3 : (xs 3).1 = ZFSet.checkName oneP Ordinal.omega0.toZFSet)
    (h4 : (xs 4).1 = Å) (h5 : (xs 5).1 = f)
    (hF : M.StFrcs pSet leP Empty.elim (injFormula 4 3 5) e xs)
    (hr : r ∈ pSet) (hre : ZFSet.pair r e ∈ leP)
    (hqÅ : ZFSet.StFrcsMem pSet leP r (ZFSet.checkName oneP q) Å) :
    ∃ r' ∈ pSet, ZFSet.pair r' r ∈ leP ∧ ∃ n ∈ Ordinal.omega0.toZFSet,
      ZFSet.StFrcsMem pSet leP r' (ZFSet.checkName oneP (ZFSet.pair q n)) f := by
  have htr := hZF.isTransitiveClass
  have hrud := hZF.isRudimentaryClosed
  have hFr := hF.mono hP hr hre
  rw [injFormula_def, stFrcs_inf_iff hP, funcFormula_def, stFrcs_inf_iff hP,
    stFrcs_inf_iff hP] at hFr
  let cq : M := ⟨ZFSet.checkName oneP q, hZF.stChckNam_mem honePM hqM⟩
  have hqMem : M.StFrcs pSet leP Empty.elim
      ((setVar (Fin.last 6)).bdMem (setVar (4 : Fin 6).castSucc)) r
      (Fin.snoc (α := fun _ ↦ M) xs cq) := by
    rw [forces_bdMem, eval_setVar, eval_setVar, Fin.snoc_last, Fin.snoc_castSucc, h4]
    exact hqÅ
  have hex := (hFr.1.1.2.2 cq).2 r hr (hP.2.2.1 r hr) hqMem
  obtain ⟨r₁, hr₁, hr₁r, y, hy⟩ := (stFrcs_ex_iff.mp hex).2 r hr (hP.2.2.1 r hr)
  rw [stFrcs_inf_iff hP, forces_bdMem, forces_pairMemFormula_iff htr hrud hP honePM] at hy
  have hyω : ZFSet.StFrcsMem pSet leP r₁ y.1 (ZFSet.checkName oneP Ordinal.omega0.toZFSet) := by
    simpa only [eval_setVar, Fin.snoc_last, Fin.snoc_castSucc, h3] using hy.1
  have hyf : ZFSet.StFrcsMem pSet leP r₁ (ZFSet.stPairNm oneP (ZFSet.checkName oneP q) y.1) f := by
    simpa only [Fin.snoc_last, Fin.snoc_castSucc, h5] using hy.2
  obtain ⟨r', hr', hr'r₁, σ, s, hmem, _, _, hEqy⟩ :=
    (ZFSet.stFrcsMem_iff.mp hyω).2 r₁ hr₁ (hP.2.2.1 r₁ hr₁)
  obtain ⟨n, hnω, hEqp⟩ := stM_checkName_iff.mp hmem
  obtain ⟨rfl, _⟩ := ZFSet.pair_injective hEqp
  have hEqPair : ZFSet.StFrcsEq pSet leP r'
      (ZFSet.stPairNm oneP (ZFSet.checkName oneP q) y.1)
      (ZFSet.checkName oneP (ZFSet.pair q n)) :=
    (ZFSet.StFrcsEq.pairName_congr hP (ZFSet.StFrcsEq.refl hP hr' _) hEqy).trans hP
      (ZFSet.forcesEq_pairName_checkName hP hr')
  exact ⟨r', hr', hP.2.2.2.1 r' hr' r₁ hr₁ r hr hr'r₁ hr₁r, n, hnω,
    (hyf.mono hP hr' hr'r₁).congr_left hP hEqPair⟩

private lemma forces_injFormula_inj (hZF : M.IsZFModel) {pSet leP oneP e s q₁ q₂ n f : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leP oneP) (honePM : oneP ∈ M)
    (hq₁M : q₁ ∈ M) (hq₂M : q₂ ∈ M) (hnM : n ∈ M) (xs : Fin 6 → M)
    (h5 : (xs 5).1 = f)
    (hF : M.StFrcs pSet leP Empty.elim (injFormula 4 3 5) e xs)
    (hs : s ∈ pSet) (hse : ZFSet.pair s e ∈ leP)
    (h1 : ZFSet.StFrcsMem pSet leP s (ZFSet.checkName oneP (ZFSet.pair q₁ n)) f)
    (h2 : ZFSet.StFrcsMem pSet leP s (ZFSet.checkName oneP (ZFSet.pair q₂ n)) f) :
    q₁ = q₂ := by
  have htr := hZF.isTransitiveClass
  have hrud := hZF.isRudimentaryClosed
  have hFs := hF.mono hP hs hse
  rw [injFormula_def, stFrcs_inf_iff hP] at hFs
  let c1 : M := ⟨ZFSet.checkName oneP q₁, hZF.stChckNam_mem honePM hq₁M⟩
  let c2 : M := ⟨ZFSet.checkName oneP q₂, hZF.stChckNam_mem honePM hq₂M⟩
  let cn : M := ⟨ZFSet.checkName oneP n, hZF.stChckNam_mem honePM hnM⟩
  let ys : Fin 9 → M :=
    Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) xs c1) c2) cn
  have hy1 : (ys (Fin.last 6).castSucc.castSucc).1 = ZFSet.checkName oneP q₁ := by
    simp only [ys, Fin.snoc_castSucc, Fin.snoc_last]; rfl
  have hy2 : (ys (Fin.last 7).castSucc).1 = ZFSet.checkName oneP q₂ := by
    simp only [ys, Fin.snoc_castSucc, Fin.snoc_last]; rfl
  have hyn : (ys (Fin.last 8)).1 = ZFSet.checkName oneP n := by
    simp only [ys, Fin.snoc_last]; rfl
  have hyf : (ys (5 : Fin 6).castSucc.castSucc.castSucc).1 = f := by
    simp only [ys, Fin.snoc_castSucc, h5]
  have hm1 : M.StFrcs pSet leP Empty.elim
      (pairMemFormula (Fin.last 6).castSucc.castSucc (Fin.last 8)
        (5 : Fin 6).castSucc.castSucc.castSucc) s ys :=
    (forces_pairMemFormula_checkName_iff htr hrud hP honePM _ _ _ ys hy1 hyn).mpr (hyf ▸ h1)
  have hm2 : M.StFrcs pSet leP Empty.elim
      (pairMemFormula (Fin.last 7).castSucc (Fin.last 8)
        (5 : Fin 6).castSucc.castSucc.castSucc) s ys :=
    (forces_pairMemFormula_checkName_iff htr hrud hP honePM _ _ _ ys hy2 hyn).mpr (hyf ▸ h2)
  have href := hP.2.2.1 s hs
  have hEq := ((((hFs.2.2 c1).2 c2).2 cn).2 s hs href hm1).2 s hs href hm2
  rw [forces_equal, eval_setVar, eval_setVar] at hEq
  have hEq' : ZFSet.StFrcsEq pSet leP s (ZFSet.checkName oneP q₁) (ZFSet.checkName oneP q₂) := by
    change ZFSet.StFrcsEq pSet leP s (ys (Fin.last 6).castSucc.castSucc).1
      (ys (Fin.last 7).castSucc).1 at hEq
    rwa [hy1, hy2] at hEq
  exact (ZFSet.stFrcsEq_checkName_iff hP hs).mp hEq'

/-- **Two-Step CCC Iteration Preservation**: if `P` is `M`-ccc and `oneP` forces that
`(check θ, leName, check oneQ)` satisfies `cccFormula`, then the two-step iteration `P * Q̇`
satisfies `M.HasModelCCC`. -/
theorem hasModelCCC_twoStep (hM : M.IsZFCModel) {pSet leP oneP θ leName oneQ : ZFSet.{u}}
    (hCCC : M.HasModelCCC pSet leP oneP)
    (hθM : θ ∈ M) (hleNameM : leName ∈ M) (honeQM : oneQ ∈ M)
    (hF : M.StFrcs pSet leP Empty.elim cccFormula oneP
      ![⟨ZFSet.checkName oneP θ, hM.isZFModel.stChckNam_mem hCCC.2.2.2.1 hθM⟩,
        ⟨leName, hleNameM⟩,
        ⟨ZFSet.checkName oneP oneQ, hM.isZFModel.stChckNam_mem hCCC.2.2.2.1 honeQM⟩,
        ⟨ZFSet.checkName oneP Ordinal.omega0.toZFSet,
          hM.isZFModel.stChckNam_mem hCCC.2.2.2.1 hM.isZFModel.stOmg0_toZFSet_mem⟩]) :
    M.HasModelCCC (ZFSet.twoStepPoset pSet θ)
      (ZFSet.twoStepLe pSet leP oneP θ leName) (ZFSet.twoStepOne oneP oneQ) := by
  have hZF := hM.isZFModel; have htr := hZF.isTransitiveClass
  have hrud := hZF.isRudimentaryClosed; have hcomp := hZF.satisfiesComprehension
  have hP := hCCC.1; have hpM := hCCC.2.1; have hlePM := hCCC.2.2.1; have honePM := hCCC.2.2.2.1
  have hωM : Ordinal.omega0.toZFSet ∈ M := hZF.stOmg0_toZFSet_mem
  let xs : Fin 4 → M :=
    ![⟨ZFSet.checkName oneP θ, hZF.stChckNam_mem honePM hθM⟩,
      ⟨leName, hleNameM⟩,
      ⟨ZFSet.checkName oneP oneQ, hZF.stChckNam_mem honePM honeQM⟩,
      ⟨ZFSet.checkName oneP Ordinal.omega0.toZFSet, hZF.stChckNam_mem honePM hωM⟩]
  have hF' : M.StFrcs pSet leP Empty.elim cccFormula oneP xs := hF
  rw [cccFormula_def, stFrcs_inf_iff hP] at hF'
  have hFpos := hF'.1
  have hFccc := hF'.2
  have hPQ : ZFSet.IsZFForcingPoset (ZFSet.twoStepPoset pSet θ)
      (ZFSet.twoStepLe pSet leP oneP θ leName) (ZFSet.twoStepOne oneP oneQ) :=
    isZFForcingPoset_twoStep hZF hP honePM hθM xs rfl rfl rfl hFpos
  rw [hM.hasModelCCC_iff_countable]
  refine ⟨hPQ, twoStepPoset_mem hrud hpM hθM,
    twoStepLe_mem hZF hpM hlePM honePM hθM hleNameM,
    twoStepOne_mem hrud honePM honeQM, fun A hAM hAsub hAanti ↦ ?_⟩
  -- 1. Build the `P`-name `Å := {⟨check q, p⟩ | ⟨p, q⟩ ∈ A} ∈ M` for the induced antichain in `Q̇`.
  have hÅex : ∃ Å ∈ M, ∀ z : ZFSet.{u}, z ∈ Å ↔
      ∃ p q : ZFSet.{u}, ZFSet.pair p q ∈ A ∧ z = ZFSet.pair (ZFSet.checkName oneP q) p := by
    have hR : M.StDef (n := 2) fun ys ↦
        ∃ p q : M, (ys 0).1 = ZFSet.pair p.1 q.1 ∧
          (ys 1).1 = ZFSet.pair (ZFSet.checkName oneP q.1) p.1 := by
      have h5 : M.StDef (n := 5) fun zs ↦
          (zs 3).1 = ZFSet.pair (zs 1).1 (zs 2).1 ∧
          (zs 0).1 = ZFSet.checkName oneP (zs 2).1 ∧
          (zs 4).1 = ZFSet.pair (zs 0).1 (zs 1).1 :=
        ((isDef_isPair htr).relabel (n := 5) ![1, 2, 3]).and <|
        (((isDef_isCheckName hZF).fix ⟨oneP, honePM⟩).relabel (n := 5) ![2, 0]).and <|
        ((isDef_isPair htr).relabel (n := 5) ![0, 1, 4])
      exact h5.ex.ex.ex.congr fun ys ↦
        ⟨fun ⟨p, q, h0, h1⟩ ↦ ⟨q, p, ⟨ZFSet.checkName oneP q.1, hZF.stChckNam_mem honePM q.2⟩,
            h0, rfl, h1⟩,
         fun ⟨q, p, _, h0, hc, h1⟩ ↦ ⟨p, q, h0, hc ▸ h1⟩⟩
    obtain ⟨Å, hÅM, hÅspec⟩ := hR.replacement
        (P := fun x y ↦ ∃ p q : M, x.1 = ZFSet.pair p.1 q.1 ∧
          y.1 = ZFSet.pair (ZFSet.checkName oneP q.1) p.1)
        hZF.satisfiesReplacement hAM fun x hx ↦ by
      obtain ⟨p, hpP, q, hqθ, hxEq⟩ := ZFSet.mem_twoStepPoset_iff.mp (hAsub hx)
      have hp' : p ∈ M := htr.mem_of_mem hpM hpP
      have hq' : q ∈ M := htr.mem_of_mem hθM hqθ
      refine ⟨⟨ZFSet.pair (ZFSet.checkName oneP q) p,
          hrud.pair_mem (hZF.stChckNam_mem honePM hq') hp'⟩,
        ⟨⟨p, hp'⟩, ⟨q, hq'⟩, hxEq, rfl⟩, fun y ⟨p', q', hEq, hy⟩ ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective (hxEq.symm.trans hEq)
      exact Subtype.ext hy
    refine ⟨Å, hÅM, fun z ↦ ?_⟩
    rw [hÅspec]
    refine ⟨fun ⟨_, x, hxA, p, q, hEq, hz⟩ ↦ ⟨p.1, q.1, hEq ▸ hxA, hz⟩,
      fun ⟨p, q, hpqA, hz⟩ ↦ ?_⟩
    have hpqM := htr.mem_of_mem hAM hpqA
    have hp' := pair_left_mem htr hpqM
    have hq' := pair_right_mem htr hpqM
    exact ⟨hz ▸ hrud.pair_mem (hZF.stChckNam_mem honePM hq') hp',
      ⟨ZFSet.pair p q, hpqM⟩, hpqA, ⟨p, hp'⟩, ⟨q, hq'⟩, rfl, hz⟩
  obtain ⟨Å, hÅM, hÅspec⟩ := hÅex
  let xsA : Fin 5 → M := Fin.snoc (α := fun _ ↦ M) xs ⟨Å, hÅM⟩
  have hxsA0 : (xsA 0).1 = ZFSet.checkName oneP θ := by
    change (Fin.snoc (α := fun _ ↦ M) xs ⟨Å, hÅM⟩ (0 : Fin 4).castSucc).1 = _
    rw [Fin.snoc_castSucc]; rfl
  have hxsA1 : (xsA 1).1 = leName := by
    change (Fin.snoc (α := fun _ ↦ M) xs ⟨Å, hÅM⟩ (1 : Fin 4).castSucc).1 = _
    rw [Fin.snoc_castSucc]; rfl
  have hxsA4 : (xsA 4).1 = Å := by
    change (Fin.snoc (α := fun _ ↦ M) xs ⟨Å, hÅM⟩ (Fin.last 4)).1 = _
    rw [Fin.snoc_last]
  -- 2. Prove `oneP ⊩ antichainFormula 0 1 4 xsA`.
  have hAntiF : M.StFrcs pSet leP Empty.elim (antichainFormula 0 1 4) oneP xsA := by
    rw [antichainFormula_def, stFrcs_inf_iff hP]
    refine ⟨⟨hP.1, fun τ ↦ ⟨hP.1, fun r hr _ hτÅ ↦ ?_⟩⟩,
      ⟨hP.1, fun τ₁ ↦ ⟨hP.1, fun τ₂ ↦ ⟨hP.1, fun r₁ hr₁ _ h1 ↦ ⟨hr₁, fun r₂ hr₂ hr₂₁ h2 ↦
        ⟨hr₂, fun r₃ hr₃ hr₃₂ hne ↦ stFrcs_not_iff.mpr ⟨hr₃, fun r₄ hr₄ hr₄₃ hex ↦ ?_⟩⟩⟩⟩⟩⟩⟩
    · rw [forces_bdMem, eval_setVar, eval_setVar, Fin.snoc_last, Fin.snoc_castSucc, hxsA4] at hτÅ
      rw [forces_bdMem, eval_setVar, eval_setVar, Fin.snoc_last, Fin.snoc_castSucc, hxsA0]
      refine ZFSet.StFrcsMem.dense hP hr fun q hq hqr ↦ ?_
      obtain ⟨w, hw, hwq, σ, s, hmem, _, _, hEq⟩ := (ZFSet.stFrcsMem_iff.mp hτÅ).2 q hq hqr
      obtain ⟨p, q₀, hpqA, hσs⟩ := (hÅspec _).mp hmem
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hσs
      have hq₀θ : q₀ ∈ θ := (ZFSet.pair_mem_prod.mp (hAsub hpqA)).2
      exact ⟨w, hw, hwq,
        ((ZFSet.stFrcsMem_checkName_iff hP hw).mpr hq₀θ).congr_left hP hEq.symm⟩
    · have hr₄₂ := hP.2.2.2.1 r₄ hr₄ r₃ hr₃ r₂ hr₂ hr₄₃ hr₃₂
      have hr₄₁ := hP.2.2.2.1 r₄ hr₄ r₂ hr₂ r₁ hr₁ hr₄₂ hr₂₁
      have h1' : ZFSet.StFrcsMem pSet leP r₄ τ₁.1 Å := by
        rw [forces_bdMem, eval_setVar, eval_setVar, Fin.snoc_castSucc, Fin.snoc_last,
          Fin.snoc_castSucc, Fin.snoc_castSucc, hxsA4] at h1
        exact h1.mono hP hr₄ hr₄₁
      have h2' : ZFSet.StFrcsMem pSet leP r₄ τ₂.1 Å := by
        rw [forces_bdMem, eval_setVar, eval_setVar, Fin.snoc_last, Fin.snoc_castSucc,
          Fin.snoc_castSucc, hxsA4] at h2
        exact h2.mono hP hr₄ hr₄₂
      obtain ⟨w₁, hw₁, hw₁r₄, z, hz⟩ := (stFrcs_ex_iff.mp hex).2 r₄ hr₄ (hP.2.2.1 r₄ hr₄)
      rw [stFrcs_inf_iff hP, stFrcs_inf_iff hP, forces_bdMem,
        forces_pairMemFormula_iff htr hrud hP honePM,
        forces_pairMemFormula_iff htr hrud hP honePM] at hz
      have hzθ : ZFSet.StFrcsMem pSet leP w₁ z.1 (ZFSet.checkName oneP θ) := by
        simpa only [eval_setVar, Fin.snoc_last, Fin.snoc_castSucc, hxsA0] using hz.1.1
      have hzx : ZFSet.StFrcsMem pSet leP w₁ (ZFSet.stPairNm oneP z.1 τ₁.1) leName := by
        simpa only [Fin.snoc_last, Fin.snoc_castSucc, hxsA1] using hz.1.2
      have hzy : ZFSet.StFrcsMem pSet leP w₁ (ZFSet.stPairNm oneP z.1 τ₂.1) leName := by
        simpa only [Fin.snoc_last, Fin.snoc_castSucc, hxsA1] using hz.2
      obtain ⟨w₂, hw₂, hw₂w₁, σc, _, hmemc, _, _, hEqz⟩ :=
        (ZFSet.stFrcsMem_iff.mp hzθ).2 w₁ hw₁ (hP.2.2.1 w₁ hw₁)
      obtain ⟨c, hcθ, hEqc⟩ := stM_checkName_iff.mp hmemc
      obtain ⟨rfl, _⟩ := ZFSet.pair_injective hEqc
      have hw₂r₄ := hP.2.2.2.1 w₂ hw₂ w₁ hw₁ r₄ hr₄ hw₂w₁ hw₁r₄
      obtain ⟨w₃, hw₃, hw₃w₂, σ₁, s₁, hmem₁, _, hw₃s₁, hEq1⟩ :=
        (ZFSet.stFrcsMem_iff.mp h1').2 w₂ hw₂ hw₂r₄
      obtain ⟨p₁, q₁, hpq₁A, hEqσ₁⟩ := (hÅspec _).mp hmem₁
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEqσ₁
      have hw₃r₄ := hP.2.2.2.1 w₃ hw₃ w₂ hw₂ r₄ hr₄ hw₃w₂ hw₂r₄
      obtain ⟨w₄, hw₄, hw₄w₃, σ₂, s₂, hmem₂, _, hw₄s₂, hEq2⟩ :=
        (ZFSet.stFrcsMem_iff.mp h2').2 w₃ hw₃ hw₃r₄
      obtain ⟨p₂, q₂, hpq₂A, hEqσ₂⟩ := (hÅspec _).mp hmem₂
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEqσ₂
      have hw₄w₂ := hP.2.2.2.1 w₄ hw₄ w₃ hw₃ w₂ hw₂ hw₄w₃ hw₃w₂
      have hw₄w₁ := hP.2.2.2.1 w₄ hw₄ w₂ hw₂ w₁ hw₁ hw₄w₂ hw₂w₁
      have hw₄s₁' :=
        hP.2.2.2.1 w₄ hw₄ w₃ hw₃ s₁ (ZFSet.pair_mem_prod.mp (hAsub hpq₁A)).1 hw₄w₃ hw₃s₁
      have hEq1' := hEq1.mono hP hw₄ hw₄w₃
      have hEqz' := hEqz.mono hP hw₄ hw₄w₂
      have hle1 : ZFSet.StFrcsMem pSet leP w₄ (ZFSet.checkName oneP (ZFSet.pair c q₁)) leName :=
        (hzx.mono hP hw₄ hw₄w₁).congr_left hP
          ((ZFSet.StFrcsEq.pairName_congr hP hEqz' hEq1').trans hP
            (ZFSet.forcesEq_pairName_checkName hP hw₄))
      have hle2 : ZFSet.StFrcsMem pSet leP w₄ (ZFSet.checkName oneP (ZFSet.pair c q₂)) leName :=
        (hzy.mono hP hw₄ hw₄w₁).congr_left hP
          ((ZFSet.StFrcsEq.pairName_congr hP hEqz' hEq2).trans hP
            (ZFSet.forcesEq_pairName_checkName hP hw₄))
      have hpair1 : ZFSet.pair (ZFSet.pair w₄ c) (ZFSet.pair s₁ q₁) ∈
          ZFSet.twoStepLe pSet leP oneP θ leName :=
        ZFSet.pair_mem_twoStepLe_iff.mpr ⟨hw₄, hcθ,
          (ZFSet.pair_mem_prod.mp (hAsub hpq₁A)).1,
          (ZFSet.pair_mem_prod.mp (hAsub hpq₁A)).2, hw₄s₁', hle1⟩
      have hpair2 : ZFSet.pair (ZFSet.pair w₄ c) (ZFSet.pair s₂ q₂) ∈
          ZFSet.twoStepLe pSet leP oneP θ leName :=
        ZFSet.pair_mem_twoStepLe_iff.mpr ⟨hw₄, hcθ,
          (ZFSet.pair_mem_prod.mp (hAsub hpq₂A)).1,
          (ZFSet.pair_mem_prod.mp (hAsub hpq₂A)).2, hw₄s₂, hle2⟩
      have hEqPQ : ZFSet.pair s₁ q₁ = ZFSet.pair s₂ q₂ := by
        by_contra hneq
        exact hAanti _ hpq₁A _ hpq₂A hneq
          ⟨ZFSet.pair w₄ c, ZFSet.mem_twoStepPoset_iff.mpr ⟨w₄, hw₄, c, hcθ, rfl⟩, hpair1, hpair2⟩
      obtain ⟨_, hqEq⟩ := ZFSet.pair_injective hEqPQ
      have hEqτ : ZFSet.StFrcsEq pSet leP w₄ τ₁.1 τ₂.1 :=
        hEq1'.trans hP ((hqEq ▸ hEq2).symm)
      have hw₄r₃ := hP.2.2.2.1 w₄ hw₄ r₄ hr₄ r₃ hr₃
        (hP.2.2.2.1 w₄ hw₄ w₁ hw₁ r₄ hr₄ hw₄w₁ hw₁r₄) hr₄₃
      exact (stFrcs_not_iff.mp hne).2 w₄ hw₄ hw₄r₃ (by
        rw [forces_equal]
        simpa only [eval_setVar, Fin.snoc_last, Fin.snoc_castSucc] using hEqτ)
  -- 3. Obtain a dense set `D ∈ M` of conditions forcing an injection `Å ↪ check ω`, and a
  --    maximal antichain `E ⊆ D` in `M` with chosen witnessing names `Fmap : E → B`.
  have hExF := (hFccc.2 ⟨Å, hÅM⟩).2 oneP hP.1 (hP.2.2.1 oneP hP.1) hAntiF
  have hDefInj : M.StDef (n := 2) fun ys ↦
      M.StFrcs pSet leP Empty.elim (injFormula 4 3 5) (ys 1).1
        (Fin.snoc (α := fun _ ↦ M) xsA (ys 0)) :=
    isDef_forces_fixed_snoc hZF hpM hlePM Empty.elim (injFormula 4 3 5) xsA
  let D : ZFSet.{u} := pSet.sep fun p ↦
    ∃ f : M, M.StFrcs pSet leP Empty.elim (injFormula 4 3 5) p (Fin.snoc (α := fun _ ↦ M) xsA f)
  have hDM : D ∈ M := hDefInj.ex.sep_mem htr hcomp hpM
  have hDdense : ∀ p ∈ pSet, ∃ d ∈ D, ZFSet.pair d p ∈ leP := fun p hp ↦ by
    obtain ⟨d, hd, hdp, f, hf⟩ := (stFrcs_ex_iff.mp hExF).2 p hp (hP.2.2.2.2 p hp)
    exact ⟨d, ZFSet.mem_sep.mpr ⟨hd, f, hf⟩, hdp⟩
  obtain ⟨E, hEM, hED, hEanti, hEmax⟩ :=
    hM.exists_maximal_antichain hP hpM hlePM hDM ZFSet.sep_subset
  have hEcnt : M.IsModelCountable E :=
    (hM.hasModelCCC_iff_countable.mp hCCC).2.2.2.2 E hEM (hED.trans ZFSet.sep_subset) hEanti
  obtain ⟨B, hBM, hBspec⟩ := hZF.collection hEM
    (hDefInj.relabel (n := 2) ![1, 0])
    fun e he ↦ (ZFSet.mem_sep.mp (hED he)).2
  let Rsel : ZFSet.{u} := (E.prod B).sep fun z ↦
    ∃ e f : M, z = ZFSet.pair e.1 f.1 ∧
      M.StFrcs pSet leP Empty.elim (injFormula 4 3 5) e.1 (Fin.snoc (α := fun _ ↦ M) xsA f)
  have hRselM : Rsel ∈ M :=
    (((isDef_isPair htr).relabel (n := 3) ![1, 0, 2]).and
      (hDefInj.relabel (n := 3) ![0, 1])).ex.ex.sep_mem htr hcomp (hrud.prod_mem hEM hBM)
  have hRtot : ∀ e ∈ E, ∃ f ∈ B, ZFSet.pair e f ∈ Rsel := fun e he ↦ by
    obtain ⟨f, hfB, hFf⟩ := hBspec ⟨e, htr.mem_of_mem hEM he⟩ he
    exact ⟨f.1, hfB, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨he, hfB⟩,
      ⟨e, htr.mem_of_mem hEM he⟩, f, rfl, hFf⟩⟩
  obtain ⟨Fmap, hFmapM, hFmapF, hFmapR⟩ := hM.exists_choice_func hEM hBM hRselM hRtot
  -- 4. Partition `A` into `A_{e, n}` for `(e, n) ∈ E × ω` and prove each `A_{e, n}` is countable.
  let Aen : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} := fun e n ↦
    A.sep fun z ↦ ∃ p q f r : ZFSet.{u}, z = ZFSet.pair p q ∧ ZFSet.pair e f ∈ Fmap ∧
      r ∈ pSet ∧ ZFSet.pair r e ∈ leP ∧ ZFSet.pair r p ∈ leP ∧
      ZFSet.StFrcsMem pSet leP r (ZFSet.checkName oneP (ZFSet.pair q n)) f
  have hDefFm3 : M.StDef (n := 4) fun ys ↦
      ZFSet.StFrcsMem pSet leP (ys 0).1 (ZFSet.checkName oneP (ZFSet.pair (ys 1).1 (ys 2).1))
        (ys 3).1 := by
    have hstep : M.StDef (n := 6) fun zs ↦
        (zs 0).1 = ZFSet.pair (zs 3).1 (zs 4).1 ∧
        (zs 1).1 = ZFSet.checkName oneP (zs 0).1 ∧
        ZFSet.StFrcsMem pSet leP (zs 2).1 (zs 1).1 (zs 5).1 :=
      ((isDef_isPair htr).relabel (n := 6) ![3, 4, 0]).and <|
      (((isDef_isCheckName hZF).fix ⟨oneP, honePM⟩).relabel (n := 6) ![0, 1]).and <|
      (((isDef_forcesMem hZF).fix ⟨pSet, hpM⟩).fix ⟨leP, hlePM⟩).relabel (n := 6) ![2, 1, 5]
    exact hstep.ex.ex.congr fun ys ↦
      ⟨fun h ↦ ⟨⟨ZFSet.checkName oneP (ZFSet.pair (ys 1).1 (ys 2).1),
          hZF.stChckNam_mem honePM (hrud.pair_mem (ys 1).2 (ys 2).2)⟩,
        ⟨ZFSet.pair (ys 1).1 (ys 2).1, hrud.pair_mem (ys 1).2 (ys 2).2⟩, rfl, rfl, h⟩,
       fun ⟨_, _, hpr, hc, h⟩ ↦ by rw [hc, hpr] at h; exact h⟩
  have hDefAenMem : M.StDef (n := 3) fun xs ↦ (xs 0).1 ∈ Aen (xs 1).1 (xs 2).1 := by
    have hstep : M.StDef (n := 7) fun zs ↦
        (zs 4).1 ∈ A ∧ (zs 4).1 = ZFSet.pair (zs 3).1 (zs 2).1 ∧
        ZFSet.pair (zs 5).1 (zs 1).1 ∈ Fmap ∧ (zs 0).1 ∈ pSet ∧
        ZFSet.pair (zs 0).1 (zs 5).1 ∈ leP ∧ ZFSet.pair (zs 0).1 (zs 3).1 ∈ leP ∧
        ZFSet.StFrcsMem pSet leP (zs 0).1 (ZFSet.checkName oneP (ZFSet.pair (zs 2).1 (zs 6).1))
          (zs 1).1 :=
      (StDef.of_mem_const 4 ⟨A, hAM⟩).and <|
      ((isDef_isPair htr).relabel (n := 7) ![3, 2, 4]).and <|
      ((stDef_pairMem_const htr ⟨Fmap, hFmapM⟩ 0 1).relabel (n := 7) ![5, 1]).and <|
      (StDef.of_mem_const 0 ⟨pSet, hpM⟩).and <|
      ((stDef_pairMem_const htr ⟨leP, hlePM⟩ 0 1).relabel (n := 7) ![0, 5]).and <|
      ((stDef_pairMem_const htr ⟨leP, hlePM⟩ 0 1).relabel (n := 7) ![0, 3]).and <|
      (hDefFm3.relabel (n := 7) ![0, 2, 6, 1])
    exact hstep.ex.ex.ex.ex.congr fun ys ↦ by
      rw [ZFSet.mem_sep]
      constructor
      · rintro ⟨hzA, p, q, f, r, hEq, hef, hrP, hre, hrp, hFm⟩
        have hzM := htr.mem_of_mem hAM hzA
        exact ⟨⟨p, pair_left_mem htr (hEq ▸ hzM)⟩, ⟨q, pair_right_mem htr (hEq ▸ hzM)⟩,
          ⟨f, pair_right_mem htr (htr.mem_of_mem hFmapM hef)⟩,
          ⟨r, htr.mem_of_mem hpM hrP⟩, hzA, hEq, hef, hrP, hre, hrp, hFm⟩
      · rintro ⟨p, q, f, r, hzA, hEq, hef, hrP, hre, hrp, hFm⟩
        exact ⟨hzA, p.1, q.1, f.1, r.1, hEq, hef, hrP, hre, hrp, hFm⟩
  have hAenM : ∀ e n : M, Aen e.1 n.1 ∈ M := fun e n ↦ by
    have hEq : Aen e.1 n.1 = A.sep fun z ↦ z ∈ Aen e.1 n.1 :=
      ZFSet.ext fun z ↦
        ⟨fun h ↦ ZFSet.mem_sep.mpr ⟨(ZFSet.mem_sep.mp h).1, h⟩, fun h ↦ (ZFSet.mem_sep.mp h).2⟩
    rw [hEq]
    exact (((hDefAenMem.relabel (n := 3) ![2, 0, 1]).fix e).fix n).sep_mem htr hcomp hAM
  have hAenCnt : ∀ e ∈ E, ∀ n ∈ Ordinal.omega0.toZFSet, M.IsModelCountable (Aen e n) := by
    intro e he n hn
    have heM := htr.mem_of_mem hEM he
    have hnM := htr.mem_of_mem hωM hn
    have hAenMem : Aen e n ∈ M := hAenM ⟨e, heM⟩ ⟨n, hnM⟩
    obtain ⟨f, hef, _⟩ := hFmapF.2 e he
    obtain ⟨_, e', f', hEqef, hFf⟩ := ZFSet.mem_sep.mp (hFmapR e f hef)
    obtain ⟨he'Eq, hf'Eq⟩ := ZFSet.pair_injective hEqef
    have hFf' : M.StFrcs pSet leP Empty.elim (injFormula 4 3 5) e
        (Fin.snoc (α := fun _ ↦ M) xsA f') := he'Eq ▸ hFf
    have hfEq : f'.1 = f := hf'Eq.symm
    let W : ZFSet.{u} := ((Aen e n).prod pSet).sep fun w ↦
      ∃ z r : ZFSet.{u}, w = ZFSet.pair z r ∧
        ∃ p q : ZFSet.{u}, z = ZFSet.pair p q ∧ ZFSet.pair r e ∈ leP ∧ ZFSet.pair r p ∈ leP ∧
          ZFSet.StFrcsMem pSet leP r (ZFSet.checkName oneP (ZFSet.pair q n)) f
    have hWM : W ∈ M := by
      have hfM : f ∈ M := pair_right_mem htr (htr.mem_of_mem hFmapM hef)
      have hD : M.StDef (n := 1) fun xs ↦
          ∃ z r p q : M, (xs 0).1 = ZFSet.pair z.1 r.1 ∧ z.1 = ZFSet.pair p.1 q.1 ∧
            ZFSet.pair r.1 e ∈ leP ∧ ZFSet.pair r.1 p.1 ∈ leP ∧
            ZFSet.StFrcsMem pSet leP r.1 (ZFSet.checkName oneP (ZFSet.pair q.1 n)) f := by
        have hFm1 : M.StDef (n := 2) fun ys ↦
            ZFSet.StFrcsMem pSet leP (ys 0).1 (ZFSet.checkName oneP (ZFSet.pair (ys 1).1 n)) f :=
          ((hDefFm3.relabel (n := 4) ![2, 3, 1, 0]).fix ⟨f, hfM⟩).fix ⟨n, hnM⟩
        have hleE : M.StDef (n := 1) fun ys ↦ ZFSet.pair (ys 0).1 e ∈ leP :=
          ((stDef_pairMem_const htr ⟨leP, hlePM⟩ 0 1).relabel (n := 2) ![1, 0]).fix ⟨e, heM⟩
        have h5 : M.StDef (n := 5) fun zs ↦
            (zs 4).1 = ZFSet.pair (zs 3).1 (zs 2).1 ∧
            (zs 3).1 = ZFSet.pair (zs 1).1 (zs 0).1 ∧
            ZFSet.pair (zs 2).1 e ∈ leP ∧
            ZFSet.pair (zs 2).1 (zs 1).1 ∈ leP ∧
            ZFSet.StFrcsMem pSet leP (zs 2).1 (ZFSet.checkName oneP (ZFSet.pair (zs 0).1 n)) f :=
          ((isDef_isPair htr).relabel (n := 5) ![3, 2, 4]).and <|
          ((isDef_isPair htr).relabel (n := 5) ![1, 0, 3]).and <|
          (hleE.relabel (n := 5) ![2]).and <|
          ((stDef_pairMem_const htr ⟨leP, hlePM⟩ 0 1).relabel (n := 5) ![2, 1]).and <|
          (hFm1.relabel (n := 5) ![2, 0])
        exact h5.ex.ex.ex.ex
      have hEqW : W = ((Aen e n).prod pSet).sep (fun w ↦
          ∃ z r p q : M, w = ZFSet.pair z.1 r.1 ∧ z.1 = ZFSet.pair p.1 q.1 ∧
            ZFSet.pair r.1 e ∈ leP ∧ ZFSet.pair r.1 p.1 ∈ leP ∧
            ZFSet.StFrcsMem pSet leP r.1 (ZFSet.checkName oneP (ZFSet.pair q.1 n)) f) := by
        refine ZFSet.ext fun w ↦ ?_
        rw [ZFSet.mem_sep, ZFSet.mem_sep]
        refine and_congr_right fun hw ↦ ⟨fun ⟨z, r, hEq, p, q, hz, hre, hrp, hFm⟩ ↦ ?_,
          fun ⟨z, r, p, q, hEq, hz, hre, hrp, hFm⟩ ↦ ⟨z.1, r.1, hEq, p.1, q.1, hz, hre, hrp, hFm⟩⟩
        have hwM := htr.mem_of_mem (hrud.prod_mem hAenMem hpM) hw
        have hzM := pair_left_mem htr (hEq ▸ hwM)
        exact ⟨⟨z, hzM⟩, ⟨r, pair_right_mem htr (hEq ▸ hwM)⟩,
          ⟨p, pair_left_mem htr (hz ▸ hzM)⟩, ⟨q, pair_right_mem htr (hz ▸ hzM)⟩,
          hEq, hz, hre, hrp, hFm⟩
      rw [hEqW]
      exact hD.sep_mem htr hcomp (hrud.prod_mem hAenMem hpM)
    have hWtot : ∀ z ∈ Aen e n, ∃ r ∈ pSet, ZFSet.pair z r ∈ W := fun z hz ↦ by
      obtain ⟨_, p, q, f₁, r, hzEq, hef₁, hrP, hre, hrp, hFm⟩ := ZFSet.mem_sep.mp hz
      have hf1Eq : f₁ = f := (hFmapF.2 e he).unique hef₁ hef
      exact ⟨r, hrP, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hz, hrP⟩,
        z, r, rfl, p, q, hzEq, hre, hrp, hf1Eq ▸ hFm⟩⟩
    obtain ⟨g, hgM, hgf, hgW⟩ := hM.exists_choice_func hAenMem hpM hWM hWtot
    have hcompat : ∀ z₁ ∈ Aen e n, ∀ z₂ ∈ Aen e n, ∀ r₁ r₂ s,
        ZFSet.pair z₁ r₁ ∈ g → ZFSet.pair z₂ r₂ ∈ g →
        s ∈ pSet → ZFSet.pair s r₁ ∈ leP → ZFSet.pair s r₂ ∈ leP → z₁ = z₂ := by
      intro z₁ hz₁ z₂ hz₂ r₁ r₂ s h1 h2 hs hs1 hs2
      obtain ⟨_, z₁', r₁', hEq1, p₁, q₁, hz₁Eq, hr₁e, hr₁p₁, hFm1⟩ :=
        ZFSet.mem_sep.mp (hgW z₁ r₁ h1)
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq1
      obtain ⟨_, z₂', r₂', hEq2, p₂, q₂, hz₂Eq, hr₂e, hr₂p₂, hFm2⟩ :=
        ZFSet.mem_sep.mp (hgW z₂ r₂ h2)
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq2
      have hr₁P := (ZFSet.pair_mem_prod.mp (hgf.1 h1)).2
      have hr₂P := (ZFSet.pair_mem_prod.mp (hgf.1 h2)).2
      have heP : e ∈ pSet := ZFSet.sep_subset (hED he)
      have hse := hP.2.2.2.1 s hs r₁ hr₁P e heP hs1 hr₁e
      have hz₁A : ZFSet.pair p₁ q₁ ∈ A := hz₁Eq ▸ (ZFSet.mem_sep.mp hz₁).1
      have hz₂A : ZFSet.pair p₂ q₂ ∈ A := hz₂Eq ▸ (ZFSet.mem_sep.mp hz₂).1
      have hp₁P := (ZFSet.pair_mem_prod.mp (hAsub hz₁A)).1
      have hq₁θ := (ZFSet.pair_mem_prod.mp (hAsub hz₁A)).2
      have hp₂P := (ZFSet.pair_mem_prod.mp (hAsub hz₂A)).1
      have hq₂θ := (ZFSet.pair_mem_prod.mp (hAsub hz₂A)).2
      have hqEq : q₁ = q₂ := forces_injFormula_inj hZF hP honePM
        (htr.mem_of_mem hθM hq₁θ) (htr.mem_of_mem hθM hq₂θ) hnM
        (Fin.snoc (α := fun _ ↦ M) xsA f')
        (by change (Fin.snoc (α := fun _ ↦ M) xsA f' (Fin.last 5)).1 = f
            rw [Fin.snoc_last, hfEq])
        hFf' hs hse (hFm1.mono hP hs hs1) (hFm2.mono hP hs hs2)
      subst hqEq
      have hsp₁ := hP.2.2.2.1 s hs r₁ hr₁P p₁ hp₁P hs1 hr₁p₁
      have hsp₂ := hP.2.2.2.1 s hs r₂ hr₂P p₂ hp₂P hs2 hr₂p₂
      have hrefl : ZFSet.StFrcsMem pSet leP s (ZFSet.checkName oneP (ZFSet.pair q₁ q₁)) leName :=
        forces_posetFormula_refl hZF hP honePM hθM xs rfl rfl (hFpos.mono hP hs (hP.2.2.2.2 s hs))
          hq₁θ
      by_contra hne
      exact hAanti z₁ (ZFSet.mem_sep.mp hz₁).1 z₂ (ZFSet.mem_sep.mp hz₂).1 hne
        ⟨ZFSet.pair s q₁, ZFSet.mem_twoStepPoset_iff.mpr ⟨s, hs, q₁, hq₁θ, rfl⟩,
          hz₁Eq ▸ ZFSet.pair_mem_twoStepLe_iff.mpr ⟨hs, hq₁θ, hp₁P, hq₁θ, hsp₁, hrefl⟩,
          hz₂Eq ▸ ZFSet.pair_mem_twoStepLe_iff.mpr ⟨hs, hq₁θ, hp₂P, hq₁θ, hsp₂, hrefl⟩⟩
    have hranM : g.ran ∈ M := hZF.ran_mem hgM
    have hranSub : g.ran ⊆ pSet := fun r hr ↦ by
      obtain ⟨z, hzr⟩ := ZFSet.mem_ran_iff.mp hr
      exact (ZFSet.pair_mem_prod.mp (hgf.1 hzr)).2
    have hranAnti : ∀ r₁ ∈ g.ran, ∀ r₂ ∈ g.ran, r₁ ≠ r₂ →
        ¬ ∃ s ∈ pSet, ZFSet.pair s r₁ ∈ leP ∧ ZFSet.pair s r₂ ∈ leP := by
      rintro r₁ hr₁ r₂ hr₂ hne ⟨s, hs, hs1, hs2⟩
      obtain ⟨z₁, h1⟩ := ZFSet.mem_ran_iff.mp hr₁
      obtain ⟨z₂, h2⟩ := ZFSet.mem_ran_iff.mp hr₂
      have hz1 := (ZFSet.pair_mem_prod.mp (hgf.1 h1)).1
      have hz2 := (ZFSet.pair_mem_prod.mp (hgf.1 h2)).1
      exact hne ((hgf.2 z₁ hz1).unique h1 ((hcompat z₁ hz1 z₂ hz2 r₁ r₂ s h1 h2 hs hs1 hs2) ▸ h2))
    have hranCnt : M.IsModelCountable g.ran :=
      (hM.hasModelCCC_iff_countable.mp hCCC).2.2.2.2 g.ran hranM hranSub hranAnti
    have hgInj : ZFSet.IsZFInjection (Aen e n) g.ran g := by
      refine ⟨⟨fun w hw ↦ ?_, hgf.2⟩, fun z₁ hz₁ z₂ hz₂ r h1 h2 ↦ ?_⟩
      · obtain ⟨z, hz, r, _, rfl⟩ := ZFSet.mem_prod.mp (hgf.1 hw)
        exact ZFSet.pair_mem_prod.mpr ⟨hz, ZFSet.mem_ran_iff.mpr ⟨z, hw⟩⟩
      · have hrP := (ZFSet.pair_mem_prod.mp (hgf.1 h1)).2
        exact hcompat z₁ hz₁ z₂ hz₂ r r r h1 h2 hrP (hP.2.2.1 r hrP) (hP.2.2.1 r hrP)
    exact hZF.isModelCountable_of_inj hAenMem hgM hgInj hranCnt
  -- 5. Combine `A_{e, n}` over `n ∈ ω`, then over `e ∈ E`.
  let Ae : ZFSet.{u} → ZFSet.{u} := fun e ↦
    A.sep fun z ↦ ∃ n ∈ Ordinal.omega0.toZFSet, z ∈ Aen e n
  have hDefAeMem : M.StDef (n := 2) fun xs ↦ (xs 0).1 ∈ Ae (xs 1).1 := by
    have hstep : M.StDef (n := 3) fun zs ↦
        (zs 1).1 ∈ A ∧ (zs 0).1 ∈ Ordinal.omega0.toZFSet ∧ (zs 1).1 ∈ Aen (zs 2).1 (zs 0).1 :=
      (StDef.of_mem_const 1 ⟨A, hAM⟩).and <|
      (StDef.of_mem_const 0 ⟨Ordinal.omega0.toZFSet, hωM⟩).and <|
      (hDefAenMem.relabel (n := 3) ![1, 2, 0])
    exact hstep.ex.congr fun ys ↦ by
      rw [ZFSet.mem_sep]
      exact ⟨fun ⟨hzA, n, hnω, hmem⟩ ↦ ⟨⟨n, htr.mem_of_mem hωM hnω⟩, hzA, hnω, hmem⟩,
        fun ⟨n, hzA, hnω, hmem⟩ ↦ ⟨hzA, n.1, hnω, hmem⟩⟩
  have hAeM : ∀ e : M, Ae e.1 ∈ M := fun e ↦ by
    have hEq : Ae e.1 = A.sep fun z ↦ z ∈ Ae e.1 :=
      ZFSet.ext fun z ↦
        ⟨fun h ↦ ZFSet.mem_sep.mpr ⟨(ZFSet.mem_sep.mp h).1, h⟩, fun h ↦ (ZFSet.mem_sep.mp h).2⟩
    rw [hEq]
    exact ((hDefAeMem.relabel (n := 2) ![1, 0]).fix e).sep_mem htr hcomp hAM
  have hωCnt : M.IsModelCountable Ordinal.omega0.toZFSet :=
    ⟨hωM, ZFSet.funcId Ordinal.omega0.toZFSet, hZF.funcId_mem hωM,
      (ZFSet.isZFBijection_funcId Ordinal.omega0.toZFSet).1,
      (ZFSet.isZFBijection_funcId Ordinal.omega0.toZFSet).2.1⟩
  have hAeCnt : ∀ e ∈ E, M.IsModelCountable (Ae e) := fun e he ↦ by
    have heM := htr.mem_of_mem hEM he
    have hDefImg : M.StDef (n := 2) fun ys ↦ (ys 1).1 = Aen e (ys 0).1 := by
      have h1 : M.StDef (n := 3) fun zs ↦
          ((zs 0).1 ∈ (zs 2).1 ↔ (zs 0).1 ∈ Aen e (zs 1).1) :=
        (StDef.of_mem 0 2).iff
          (((hDefAenMem.relabel (n := 3) ![1, 0, 2]).fix ⟨e, heM⟩).relabel (n := 3) ![0, 1])
      exact h1.all.congr fun ys ↦
        ⟨fun hEq z ↦ by
          change z.1 ∈ (ys 1).1 ↔ z.1 ∈ Aen e (ys 0).1
          rw [hEq],
         fun hall ↦ ZFSet.ext fun z ↦
          ⟨fun hz ↦ (hall ⟨z, htr.mem_of_mem (ys 1).2 hz⟩).mp hz,
           fun hz ↦ (hall ⟨z, htr.mem_of_mem (hAenM ⟨e, heM⟩ (ys 0)) hz⟩).mpr hz⟩⟩
    obtain ⟨ℱe, _, hℱespec, hℱecnt⟩ := hM.isModelCountable_of_def_image hωCnt
      (fun n hn ↦ hAenM ⟨e, heM⟩ ⟨n, htr.mem_of_mem hωM hn⟩) hDefImg
    have hEqU : Ae e = ℱe.sUnion := by
      refine ZFSet.ext fun z ↦ ?_
      rw [ZFSet.mem_sep, ZFSet.mem_sUnion]
      constructor
      · rintro ⟨_, n, hn, hz⟩
        exact ⟨Aen e n, (hℱespec _).mpr ⟨n, hn, rfl⟩, hz⟩
      · rintro ⟨S, hS, hz⟩
        obtain ⟨n, hn, rfl⟩ := (hℱespec S).mp hS
        exact ⟨(ZFSet.mem_sep.mp hz).1, n, hn, hz⟩
    rw [hEqU]
    refine hM.isModelCountable_sUnion hℱecnt fun S hS ↦ ?_
    obtain ⟨n, hn, rfl⟩ := (hℱespec S).mp hS
    exact hAenCnt e he n hn
  have hDefG : M.StDef (n := 2) fun ys ↦ (ys 1).1 = Ae (ys 0).1 := by
    have h1 : M.StDef (n := 3) fun zs ↦ ((zs 0).1 ∈ (zs 2).1 ↔ (zs 0).1 ∈ Ae (zs 1).1) :=
      (StDef.of_mem 0 2).iff (hDefAeMem.relabel (n := 3) ![0, 1])
    exact h1.all.congr fun ys ↦
      ⟨fun hEq z ↦ by
        change z.1 ∈ (ys 1).1 ↔ z.1 ∈ Ae (ys 0).1
        rw [hEq],
       fun hall ↦ ZFSet.ext fun z ↦
        ⟨fun hz ↦ (hall ⟨z, htr.mem_of_mem (ys 1).2 hz⟩).mp hz,
         fun hz ↦ (hall ⟨z, htr.mem_of_mem (hAeM (ys 0)) hz⟩).mpr hz⟩⟩
  obtain ⟨𝒢, _, h𝒢spec, h𝒢cnt⟩ := hM.isModelCountable_of_def_image hEcnt
    (fun e he ↦ hAeM ⟨e, htr.mem_of_mem hEM he⟩) hDefG
  have hEqA : A = 𝒢.sUnion := by
    refine ZFSet.ext fun z ↦ ?_
    rw [ZFSet.mem_sUnion]
    constructor
    · intro hzA
      obtain ⟨p, hpP, q, hqθ, rfl⟩ := ZFSet.mem_twoStepPoset_iff.mp (hAsub hzA)
      obtain ⟨d, hdD, hdp⟩ := hDdense p hpP
      obtain ⟨e, heE, r₀, hr₀P, hr₀d, hr₀e⟩ := hEmax d hdD
      have hr₀p := hP.2.2.2.1 r₀ hr₀P d (ZFSet.sep_subset hdD) p hpP hr₀d hdp
      obtain ⟨f, hef, _⟩ := hFmapF.2 e heE
      obtain ⟨_, e', f', hEqef, hFf⟩ := ZFSet.mem_sep.mp (hFmapR e f hef)
      obtain ⟨he'Eq, hf'Eq⟩ := ZFSet.pair_injective hEqef
      have hFf' : M.StFrcs pSet leP Empty.elim (injFormula 4 3 5) e
          (Fin.snoc (α := fun _ ↦ M) xsA f') := he'Eq ▸ hFf
      have hqÅ : ZFSet.StFrcsMem pSet leP r₀ (ZFSet.checkName oneP q) Å :=
        ZFSet.StFrcsMem.of_pair_mem hP hr₀P ((hÅspec _).mpr ⟨p, q, hzA, rfl⟩)
          hpP hr₀p (ZFSet.StFrcsEq.refl hP hr₀P _)
      obtain ⟨r, hrP, hrr₀, n, hnω, hFm⟩ := forces_injFormula_tot hZF hP honePM
        (htr.mem_of_mem hθM hqθ) (Fin.snoc (α := fun _ ↦ M) xsA f')
        (by change (Fin.snoc (α := fun _ ↦ M) xsA f' (3 : Fin 4).castSucc.castSucc).1 = _
            rw [Fin.snoc_castSucc]; dsimp only [xsA]; rw [Fin.snoc_castSucc]; rfl)
        (by change (Fin.snoc (α := fun _ ↦ M) xsA f' (Fin.last 4).castSucc).1 = Å
            rw [Fin.snoc_castSucc]; dsimp only [xsA]; rw [Fin.snoc_last])
        (by change (Fin.snoc (α := fun _ ↦ M) xsA f' (Fin.last 5)).1 = f
            rw [Fin.snoc_last, hf'Eq.symm])
        hFf' hr₀P hr₀e hqÅ
      have hre := hP.2.2.2.1 r hrP r₀ hr₀P e (ZFSet.sep_subset (hED heE)) hrr₀ hr₀e
      have hrp := hP.2.2.2.1 r hrP r₀ hr₀P p hpP hrr₀ hr₀p
      exact ⟨Ae e, (h𝒢spec _).mpr ⟨e, heE, rfl⟩,
        ZFSet.mem_sep.mpr ⟨hzA, n, hnω,
          ZFSet.mem_sep.mpr ⟨hzA, p, q, f, r, rfl, hef, hrP, hre, hrp, hFm⟩⟩⟩
    · rintro ⟨S, hS, hzS⟩
      obtain ⟨e, _, rfl⟩ := (h𝒢spec S).mp hS
      exact (ZFSet.mem_sep.mp hzS).1
  rw [hEqA]
  refine hM.isModelCountable_sUnion h𝒢cnt fun S hS ↦ ?_
  obtain ⟨e, he, rfl⟩ := (h𝒢spec S).mp hS
  exact hAeCnt e he

/-! ### 5. Transport of `HasModelCCC` across Internal Order Isomorphisms -/

/-- If `f ∈ M` is an order isomorphism from `(P₁, le₁, one₁)` to `(P₂, le₂, one₂)` and
`M.HasModelCCC P₁ le₁ one₁`, then `M.HasModelCCC P₂ le₂ one₂`. -/
theorem hasModelCCC_of_orderIso (hM : M.IsZFCModel)
    {P₁ le₁ one₁ P₂ le₂ one₂ f : ZFSet.{u}}
    (hCCC : M.HasModelCCC P₁ le₁ one₁)
    (hP₂ : ZFSet.IsZFForcingPoset P₂ le₂ one₂)
    (hP₂M : P₂ ∈ M) (hle₂M : le₂ ∈ M) (hone₂M : one₂ ∈ M)
    (hfM : f ∈ M) (hfBij : ZFSet.IsZFBijection P₁ P₂ f)
    (hiso : ∀ a₁ a₂ b₁ b₂ : ZFSet.{u},
      ZFSet.pair a₁ b₁ ∈ f → ZFSet.pair a₂ b₂ ∈ f →
        (ZFSet.pair a₁ a₂ ∈ le₁ ↔ ZFSet.pair b₁ b₂ ∈ le₂)) :
    M.HasModelCCC P₂ le₂ one₂ := by
  have hZF := hM.isZFModel; have htr := hZF.isTransitiveClass
  have hcomp := hZF.satisfiesComprehension
  rw [hM.hasModelCCC_iff_countable]
  refine ⟨hP₂, hP₂M, hle₂M, hone₂M, fun A₂ hA₂M hA₂sub hA₂anti ↦ ?_⟩
  let A₁ : ZFSet.{u} := P₁.sep fun a ↦ ∃ b ∈ A₂, ZFSet.pair a b ∈ f
  have hA₁M : A₁ ∈ M := by
    have hEq : A₁ = P₁.sep fun a ↦ ∃ b : M, b.1 ∈ A₂ ∧ ZFSet.pair a b.1 ∈ f :=
      ZFSet.ext fun a ↦ by
        rw [ZFSet.mem_sep, ZFSet.mem_sep]
        exact and_congr_right fun _ ↦
          ⟨fun ⟨b, hb, hab⟩ ↦ ⟨⟨b, htr.mem_of_mem hA₂M hb⟩, hb, hab⟩,
           fun ⟨b, hb, hab⟩ ↦ ⟨b.1, hb, hab⟩⟩
    rw [hEq]
    exact (StDef.ex ((StDef.of_mem_const 0 ⟨A₂, hA₂M⟩).and
      ((stDef_pairMem_const htr ⟨f, hfM⟩ 0 1).relabel (n := 2) ![1, 0]))).sep_mem
      htr hcomp hCCC.2.1
  have hA₁anti : ∀ p ∈ A₁, ∀ q ∈ A₁, p ≠ q →
      ¬ ∃ r ∈ P₁, ZFSet.pair r p ∈ le₁ ∧ ZFSet.pair r q ∈ le₁ := by
    rintro p hp q hq hne ⟨r, hr, hrp, hrq⟩
    obtain ⟨_, b₁, hb₁, hpb₁⟩ := ZFSet.mem_sep.mp hp
    obtain ⟨_, b₂, hb₂, hqb₂⟩ := ZFSet.mem_sep.mp hq
    obtain ⟨c, hrc, _⟩ := hfBij.1.2 r hr
    have hcP₂ := (ZFSet.pair_mem_prod.mp (hfBij.1.1 hrc)).2
    have hne₂ : b₁ ≠ b₂ := fun hEq ↦
      hne (hfBij.2.1 p (ZFSet.mem_sep.mp hp).1 q (ZFSet.mem_sep.mp hq).1 b₁ hpb₁ (hEq ▸ hqb₂))
    exact hA₂anti b₁ hb₁ b₂ hb₂ hne₂
      ⟨c, hcP₂, (hiso r p c b₁ hrc hpb₁).mp hrp, (hiso r q c b₂ hrc hqb₂).mp hrq⟩
  have hA₁cnt : M.IsModelCountable A₁ :=
    (hM.hasModelCCC_iff_countable.mp hCCC).2.2.2.2 A₁ hA₁M ZFSet.sep_subset hA₁anti
  let g : ZFSet.{u} := ZFSet.funcRestrict (ZFSet.funcInv P₂ P₁ f) A₂
  have hgM : g ∈ M := hZF.funcRestrict_mem (hZF.funcInv_mem hCCC.2.1 hP₂M hfM) hA₂M
  have hfInv := ZFSet.isZFBijection_funcInv hfBij
  have hgInj : ZFSet.IsZFInjection A₂ A₁ g := by
    refine ⟨⟨fun z hz ↦ ?_, fun b hb ↦ ?_⟩, fun b₁ hb₁ b₂ hb₂ a h1 h2 ↦ ?_⟩
    · obtain ⟨hz', b, hbA₂, a, rfl⟩ := ZFSet.mem_funcRestrict_iff.mp hz
      have hInv := ZFSet.pair_mem_funcInv_iff.mp hz'
      exact ZFSet.pair_mem_prod.mpr ⟨hbA₂, ZFSet.mem_sep.mpr ⟨hInv.2.1, b, hbA₂, hInv.2.2⟩⟩
    · obtain ⟨a, hba, huniq⟩ := hfInv.1.2 b (hA₂sub hb)
      exact ⟨a, ZFSet.pair_mem_funcRestrict_iff.mpr ⟨hba, hb⟩, fun c hc ↦
        huniq c (ZFSet.pair_mem_funcRestrict_iff.mp hc).1⟩
    · exact hfInv.2.1 b₁ (hA₂sub hb₁) b₂ (hA₂sub hb₂) a
        (ZFSet.pair_mem_funcRestrict_iff.mp h1).1 (ZFSet.pair_mem_funcRestrict_iff.mp h2).1
  exact hZF.isModelCountable_of_inj hA₂M hgM hgInj hA₁cnt

end ZFClass
