module

public import PaperLib.SetTheory.IteratedProperForcing.SolovayTennenbaum.TwoStepCCC

/-!
# Syntactic CCC Forcing Names and Conditional Order-Trimming

Syntactic forcing lemmas (under standard Lean axioms) for `posetFormula`, `cccFormula`, and
conditional name-trimming inside a transitive `ZF`-model class `M`, built on `TwoStepCCC`:

1. **Syntactic pair injectivity**: `ZFSet.StFrcsEq.pairName_injective` shows that forcing equality
   of two Kuratowski pair names forces componentwise equality.
2. **Syntactic forcing of ground posets and ccc**: `ZFClass.forces_posetFormula_checkName`,
   `ZFClass.forces_cccFormula_checkName_omega0` (every ground forcing poset on `ω` is forced to
   satisfy `cccFormula`), and `ZFClass.forces_cccFormula_indiscrete` (the indiscrete preorder
   `(θ, θ × θ, ∅)` is forced to satisfy `cccFormula`).
3. **Conditional trimming `trimLeName`**: given a candidate relation name `R` for a subset of
   `θ × θ`, `ZFClass.trimLeName M P leP oneP θ R` agrees with `restrictRelName P oneP θ R` below
   any condition forcing `cccFormula` and collapses to the indiscrete preorder `check (θ × θ)` below
   any condition forcing `∼cccFormula`, so `oneP` unconditionally forces `cccFormula` for
   `trimLeName`.

## Main declarations

- `ZFSet.StFrcsEq.pairName_injective`
- `ZFClass.forces_posetFormula_checkName`
- `ZFClass.forces_cccFormula_checkName_omega0`
- `ZFClass.forces_cccFormula_indiscrete`
- `ZFClass.ForcesCCCOn`, `ZFClass.ForcesNotCCCOn`, `ZFClass.restrictRelName`, `ZFClass.trimLeName`
- `ZFClass.isDef_forcesCCCOn`, `ZFClass.isDef_forcesNotCCCOn`, `ZFClass.isDef_isRestrictRelName`,
  `ZFClass.isDef_isTrimLeName`
- `ZFClass.forcesEq_trimLeName_of_forcesCCC`, `ZFClass.forcesEq_trimLeName_of_forcesNotCCC`,
  `ZFClass.forces_cccFormula_trimLeName`
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language

namespace ZFSet

private lemma forcesMem_upairName_iff {pSet leP oneP p τ s t : ZFSet.{u}}
    (hP : IsZFForcingPoset pSet leP oneP) :
    StFrcsMem pSet leP p τ (upairName oneP s t) ↔
      p ∈ pSet ∧ ∀ q ∈ pSet, pair q p ∈ leP →
        ∃ r ∈ pSet, pair r q ∈ leP ∧
          (StFrcsEq pSet leP r τ s ∨ StFrcsEq pSet leP r τ t) := by
  rw [stFrcsMem_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun q ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ exists_congr fun r ↦ and_congr_right fun hr ↦
      and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨σ, u, hmem, _, _, hEq⟩
    rw [upairName_def, mem_insert_iff, mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact .inl ((pair_injective h1).1 ▸ hEq)
    · exact .inr ((pair_injective h2).1 ▸ hEq)
  · rintro (hEq | hEq)
    · exact ⟨s, oneP, by rw [upairName_def, mem_insert_iff]; exact .inl rfl,
        hP.1, hP.2.2.2.2 r hr, hEq⟩
    · exact ⟨t, oneP, by rw [upairName_def, mem_insert_iff, mem_singleton]; exact .inr rfl,
        hP.1, hP.2.2.2.2 r hr, hEq⟩

private lemma forcesEq_of_upairName_singleton {pSet leP oneP p a c d : ZFSet.{u}}
    (hP : IsZFForcingPoset pSet leP oneP)
    (hEq : StFrcsEq pSet leP p (upairName oneP a a) (upairName oneP c d)) :
    StFrcsEq pSet leP p a c ∧ StFrcsEq pSet leP p a d := by
  have hp := hEq.mem_poset
  have hmem : ∀ x, (x = c ∨ x = d) → StFrcsMem pSet leP p x (upairName oneP a a) := fun x hx ↦ by
    have hxmem : pair x oneP ∈ upairName oneP c d := by
      rw [upairName_def, mem_insert_iff, mem_singleton]
      rcases hx with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    exact (StFrcsMem.of_pair_mem hP hp hxmem hP.1 (hP.2.2.2.2 p hp)
      (StFrcsEq.refl hP hp x)).congr_right hP hEq.symm
  have hget : ∀ x, (x = c ∨ x = d) → StFrcsEq pSet leP p a x := fun x hx ↦
    StFrcsEq.dense hP hp fun q hq hqp ↦ by
      obtain ⟨r, hr, hrq, h1 | h2⟩ := ((forcesMem_upairName_iff hP).mp (hmem x hx)).2 q hq hqp
      · exact ⟨r, hr, hrq, h1.symm⟩
      · exact ⟨r, hr, hrq, h2.symm⟩
  exact ⟨hget c (.inl rfl), hget d (.inr rfl)⟩

/-- Forcing equality of two Kuratowski pair names forces componentwise equality. -/
theorem StFrcsEq.pairName_injective {pSet leP oneP p a b c d : ZFSet.{u}}
    (hP : IsZFForcingPoset pSet leP oneP)
    (hEq : StFrcsEq pSet leP p (stPairNm oneP a b) (stPairNm oneP c d)) :
    StFrcsEq pSet leP p a c ∧ StFrcsEq pSet leP p b d := by
  have hp := hEq.mem_poset
  have hac : StFrcsEq pSet leP p a c := StFrcsEq.dense hP hp fun q hq hqp ↦ by
    have hmem : StFrcsMem pSet leP q (upairName oneP a a) (stPairNm oneP c d) :=
      (StFrcsMem.of_pair_mem hP hq
        (by rw [pairName_def, upairName_def, mem_insert_iff]; exact .inl rfl)
        hP.1 (hP.2.2.2.2 q hq) (StFrcsEq.refl hP hq _)).congr_right hP (hEq.mono hP hq hqp)
    obtain ⟨r, hr, hrq, h1 | h2⟩ :=
      ((forcesMem_upairName_iff hP).mp (pairName_def oneP c d ▸ hmem)).2 q hq (hP.2.2.1 q hq)
    · exact ⟨r, hr, hrq, (forcesEq_of_upairName_singleton hP h1).1⟩
    · exact ⟨r, hr, hrq, (forcesEq_of_upairName_singleton hP h2).1⟩
  refine ⟨hac, StFrcsEq.dense hP hp fun q hq hqp ↦ ?_⟩
  have hmemAB : StFrcsMem pSet leP q (upairName oneP a b) (stPairNm oneP c d) :=
    (StFrcsMem.of_pair_mem hP hq
      (by rw [pairName_def, upairName_def, mem_insert_iff, mem_singleton]; exact .inr rfl)
      hP.1 (hP.2.2.2.2 q hq) (StFrcsEq.refl hP hq _)).congr_right hP (hEq.mono hP hq hqp)
  obtain ⟨r₁, hr₁, hr₁q, h1 | h2⟩ :=
    ((forcesMem_upairName_iff hP).mp (pairName_def oneP c d ▸ hmemAB)).2 q hq (hP.2.2.1 q hq)
  · have hr₁p := hP.2.2.2.1 r₁ hr₁ q hq p hp hr₁q hqp
    obtain ⟨hca, hcb⟩ := forcesEq_of_upairName_singleton hP h1.symm
    have hmemCD : StFrcsMem pSet leP r₁ (upairName oneP c d) (stPairNm oneP a b) :=
      (StFrcsMem.of_pair_mem hP hr₁
        (by rw [pairName_def, upairName_def, mem_insert_iff, mem_singleton]; exact .inr rfl)
        hP.1 (hP.2.2.2.2 r₁ hr₁) (StFrcsEq.refl hP hr₁ _)).congr_right hP
        (hEq.symm.mono hP hr₁ hr₁p)
    obtain ⟨r₂, hr₂, hr₂r₁, h3 | h4⟩ :=
      ((forcesMem_upairName_iff hP).mp (pairName_def oneP a b ▸ hmemCD)).2 r₁ hr₁ (hP.2.2.1 r₁ hr₁)
    · obtain ⟨_, had⟩ := forcesEq_of_upairName_singleton hP h3.symm
      exact ⟨r₂, hr₂, hP.2.2.2.1 r₂ hr₂ r₁ hr₁ q hq hr₂r₁ hr₁q,
        (((hcb.mono hP hr₂ hr₂r₁).symm.trans hP (hca.mono hP hr₂ hr₂r₁)).trans hP had)⟩
    · have hmemD : StFrcsMem pSet leP r₂ d (upairName oneP a b) :=
        (StFrcsMem.of_pair_mem hP hr₂
          (by rw [upairName_def, mem_insert_iff, mem_singleton]; exact .inr rfl)
          hP.1 (hP.2.2.2.2 r₂ hr₂) (StFrcsEq.refl hP hr₂ d)).congr_right hP h4
      obtain ⟨r₃, hr₃, hr₃r₂, hda | hdb⟩ :=
        ((forcesMem_upairName_iff hP).mp hmemD).2 r₂ hr₂ (hP.2.2.1 r₂ hr₂)
      · have hr₃r₁ := hP.2.2.2.1 r₃ hr₃ r₂ hr₂ r₁ hr₁ hr₃r₂ hr₂r₁
        exact ⟨r₃, hr₃, hP.2.2.2.1 r₃ hr₃ r₁ hr₁ q hq hr₃r₁ hr₁q,
          (((hcb.mono hP hr₃ hr₃r₁).symm.trans hP (hca.mono hP hr₃ hr₃r₁)).trans hP hda.symm)⟩
      · exact ⟨r₃, hr₃, hP.2.2.2.1 r₃ hr₃ r₂ hr₂ q hq hr₃r₂
          (hP.2.2.2.1 r₂ hr₂ r₁ hr₁ q hq hr₂r₁ hr₁q), hdb.symm⟩
  · have hmemB : StFrcsMem pSet leP r₁ b (upairName oneP c d) :=
      (StFrcsMem.of_pair_mem hP hr₁
        (by rw [upairName_def, mem_insert_iff, mem_singleton]; exact .inr rfl)
        hP.1 (hP.2.2.2.2 r₁ hr₁) (StFrcsEq.refl hP hr₁ b)).congr_right hP h2
    obtain ⟨r₂, hr₂, hr₂r₁, hbc | hbd⟩ :=
      ((forcesMem_upairName_iff hP).mp hmemB).2 r₁ hr₁ (hP.2.2.1 r₁ hr₁)
    · have hr₂q := hP.2.2.2.1 r₂ hr₂ r₁ hr₁ q hq hr₂r₁ hr₁q
      have hr₂p := hP.2.2.2.1 r₂ hr₂ q hq p hp hr₂q hqp
      have hba : StFrcsEq pSet leP r₂ b a := hbc.trans hP (hac.mono hP hr₂ hr₂p).symm
      have hmemD : StFrcsMem pSet leP r₂ d (upairName oneP a b) :=
        (StFrcsMem.of_pair_mem hP hr₂
          (by rw [upairName_def, mem_insert_iff, mem_singleton]; exact .inr rfl)
          hP.1 (hP.2.2.2.2 r₂ hr₂) (StFrcsEq.refl hP hr₂ d)).congr_right hP
          (h2.symm.mono hP hr₂ hr₂r₁)
      obtain ⟨r₃, hr₃, hr₃r₂, hda | hdb⟩ :=
        ((forcesMem_upairName_iff hP).mp hmemD).2 r₂ hr₂ (hP.2.2.1 r₂ hr₂)
      · exact ⟨r₃, hr₃, hP.2.2.2.1 r₃ hr₃ r₂ hr₂ q hq hr₃r₂ hr₂q,
          (hba.mono hP hr₃ hr₃r₂).trans hP hda.symm⟩
      · exact ⟨r₃, hr₃, hP.2.2.2.1 r₃ hr₃ r₂ hr₂ q hq hr₃r₂ hr₂q, hdb.symm⟩
    · exact ⟨r₂, hr₂, hP.2.2.2.1 r₂ hr₂ r₁ hr₁ q hq hr₂r₁ hr₁q, hbd⟩

end ZFSet

namespace ZFClass

variable {M : ZFClass.{u}}

private lemma eval_setVar {n : ℕ} (xs : Fin n → M) (i : Fin n) :
    evalNameM (setVar i) Empty.elim xs = xs i := rfl

private lemma exists_checkName_eq_of_forcesMem {pSet leP oneP p τ X : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leP oneP)
    (hmem : ZFSet.StFrcsMem pSet leP p τ (ZFSet.checkName oneP X)) :
    ∃ r ∈ pSet, ZFSet.pair r p ∈ leP ∧
      ∃ x ∈ X, ZFSet.StFrcsEq pSet leP r τ (ZFSet.checkName oneP x) := by
  have hp := hmem.mem_poset
  obtain ⟨r, hr, hrp, σ, _, hσ, _, _, hEq⟩ :=
    (ZFSet.stFrcsMem_iff.mp hmem).2 p hp (hP.2.2.1 p hp)
  obtain ⟨x, hxX, hEqσ⟩ := stM_checkName_iff.mp hσ
  obtain ⟨rfl, _⟩ := ZFSet.pair_injective hEqσ
  exact ⟨r, hr, hrp, x, hxX, hEq⟩

/-! ### 1. Syntactic Forcing of Ground Posets and CCC -/

/-- Any ground-model forcing poset `(qSet, leQ, oneQ) ∈ M` is syntactically forced by `oneP` to
satisfy `posetFormula 0 1 2` in any forcing poset `(pSet, leP, oneP)`. -/
theorem forces_posetFormula_checkName (hZF : M.IsZFModel)
    {pSet leP oneP qSet leQ oneQ : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leP oneP) (honePM : oneP ∈ M)
    (hQ : ZFSet.IsZFForcingPoset qSet leQ oneQ)
    (hqM : qSet ∈ M) (hleQM : leQ ∈ M) (honeQM : oneQ ∈ M) :
    M.StFrcs pSet leP Empty.elim (posetFormula 0 1 2) oneP
      ![⟨ZFSet.checkName oneP qSet, hZF.stChckNam_mem honePM hqM⟩,
        ⟨ZFSet.checkName oneP leQ, hZF.stChckNam_mem honePM hleQM⟩,
        ⟨ZFSet.checkName oneP oneQ, hZF.stChckNam_mem honePM honeQM⟩,
        ⟨ZFSet.checkName oneP Ordinal.omega0.toZFSet,
          hZF.stChckNam_mem honePM hZF.stOmg0_toZFSet_mem⟩] := by
  have htr := hZF.isTransitiveClass
  have hrud := hZF.isRudimentaryClosed
  let xs : Fin 4 → M :=
    ![⟨ZFSet.checkName oneP qSet, hZF.stChckNam_mem honePM hqM⟩,
      ⟨ZFSet.checkName oneP leQ, hZF.stChckNam_mem honePM hleQM⟩,
      ⟨ZFSet.checkName oneP oneQ, hZF.stChckNam_mem honePM honeQM⟩,
      ⟨ZFSet.checkName oneP Ordinal.omega0.toZFSet,
        hZF.stChckNam_mem honePM hZF.stOmg0_toZFSet_mem⟩]
  rw [posetFormula_def, stFrcs_inf_iff hP, stFrcs_inf_iff hP, stFrcs_inf_iff hP, stFrcs_inf_iff hP]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [forces_bdMem, eval_setVar, eval_setVar]
    exact (ZFSet.stFrcsMem_checkName_iff hP hP.1).mpr hQ.1
  · refine ⟨hP.1, fun τ ↦ ⟨hP.1, fun q hq _ hmem ↦ ?_⟩⟩
    rw [forces_bdMem, eval_setVar, eval_setVar, Fin.snoc_last, Fin.snoc_castSucc] at hmem
    rw [stFrcs_ex_iff]
    refine ⟨hq, fun q' hq' hq'q ↦ ?_⟩
    obtain ⟨r, hr, hrq', z, hzle, hEqz⟩ :=
      exists_checkName_eq_of_forcesMem hP (hmem.mono hP hq' hq'q)
    obtain ⟨a, haQ, b, hbQ, rfl⟩ := ZFSet.mem_prod.mp (hQ.2.1 hzle)
    let ca : M := ⟨ZFSet.checkName oneP a, hZF.stChckNam_mem honePM (htr.mem_of_mem hqM haQ)⟩
    let cb : M := ⟨ZFSet.checkName oneP b, hZF.stChckNam_mem honePM (htr.mem_of_mem hqM hbQ)⟩
    refine ⟨r, hr, hrq', ca, stFrcs_ex_iff.mpr ⟨hr, fun s hs hsr ↦ ⟨s, hs, hP.2.2.1 s hs, cb, ?_⟩⟩⟩
    rw [stFrcs_inf_iff hP, stFrcs_inf_iff hP]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [forces_bdMem, eval_setVar, eval_setVar]
      simpa only [Fin.snoc_castSucc, Fin.snoc_last, Matrix.cons_val_zero] using
        (ZFSet.stFrcsMem_checkName_iff hP hs).mpr haQ
    · rw [forces_bdMem, eval_setVar, eval_setVar]
      simpa only [Fin.snoc_castSucc, Fin.snoc_last, Matrix.cons_val_zero] using
        (ZFSet.stFrcsMem_checkName_iff hP hs).mpr hbQ
    · rw [forces_pairFormula_iff htr hrud hP honePM]
      simpa only [Fin.snoc_castSucc, Fin.snoc_last] using
        (hEqz.mono hP hs hsr).trans hP (ZFSet.forcesEq_pairName_checkName hP hs).symm
  · refine ⟨hP.1, fun τ ↦ ⟨hP.1, fun q hq _ hmem ↦ ?_⟩⟩
    rw [forces_bdMem, eval_setVar, eval_setVar, Fin.snoc_last, Fin.snoc_castSucc] at hmem
    refine StFrcs.dense hP hq fun q' hq' hq'q ↦ ?_
    obtain ⟨r, hr, hrq', a, haQ, hEqa⟩ :=
      exists_checkName_eq_of_forcesMem hP (hmem.mono hP hq' hq'q)
    refine ⟨r, hr, hrq', (forces_pairMemFormula_iff htr hrud hP honePM _ _ _ _).mpr ?_⟩
    simpa only [Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_one, Matrix.cons_val_zero] using
      ((ZFSet.stFrcsMem_checkName_iff hP hr).mpr (hQ.2.2.1 a haQ)).congr_left hP
        ((ZFSet.StFrcsEq.pairName_congr hP hEqa hEqa).trans hP
          (ZFSet.forcesEq_pairName_checkName hP hr)).symm
  · refine ⟨hP.1, fun τ₁ ↦ ⟨hP.1, fun τ₂ ↦ ⟨hP.1, fun τ₃ ↦
      ⟨hP.1, fun q₁ hq₁ _ hm1 ↦ ⟨hq₁, fun q₂ hq₂ h21 hm2 ↦ ⟨hq₂, fun q₃ hq₃ h32 hm3 ↦
      ⟨hq₃, fun q₄ hq₄ h43 h12 ↦ ⟨hq₄, fun q₅ hq₅ h54 h23 ↦ ?_⟩⟩⟩⟩⟩⟩⟩⟩
    rw [forces_bdMem, eval_setVar, eval_setVar] at hm1 hm2 hm3
    rw [forces_pairMemFormula_iff htr hrud hP honePM] at h12 h23
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hm1 hm2 hm3 h12 h23
    have h53 := hP.2.2.2.1 q₅ hq₅ q₄ hq₄ q₃ hq₃ h54 h43
    have h52 := hP.2.2.2.1 q₅ hq₅ q₃ hq₃ q₂ hq₂ h53 h32
    have h51 := hP.2.2.2.1 q₅ hq₅ q₂ hq₂ q₁ hq₁ h52 h21
    refine StFrcs.dense hP hq₅ fun q' hq' hq'5 ↦ ?_
    obtain ⟨r₁, hr₁, hr₁q', a, haQ, hEqa⟩ :=
      exists_checkName_eq_of_forcesMem hP
        (hm1.mono hP hq' (hP.2.2.2.1 q' hq' q₅ hq₅ q₁ hq₁ hq'5 h51))
    have hr₁5 := hP.2.2.2.1 r₁ hr₁ q' hq' q₅ hq₅ hr₁q' hq'5
    obtain ⟨r₂, hr₂, hr₂r₁, b, hbQ, hEqb⟩ :=
      exists_checkName_eq_of_forcesMem hP
        (hm2.mono hP hr₁ (hP.2.2.2.1 r₁ hr₁ q₅ hq₅ q₂ hq₂ hr₁5 h52))
    have hr₂5 := hP.2.2.2.1 r₂ hr₂ r₁ hr₁ q₅ hq₅ hr₂r₁ hr₁5
    obtain ⟨r₃, hr₃, hr₃r₂, c, hcQ, hEqc⟩ :=
      exists_checkName_eq_of_forcesMem hP
        (hm3.mono hP hr₂ (hP.2.2.2.1 r₂ hr₂ q₅ hq₅ q₃ hq₃ hr₂5 h53))
    have hr₃r₁ := hP.2.2.2.1 r₃ hr₃ r₂ hr₂ r₁ hr₁ hr₃r₂ hr₂r₁
    have hr₃5 := hP.2.2.2.1 r₃ hr₃ r₂ hr₂ q₅ hq₅ hr₃r₂ hr₂5
    have hr₃4 := hP.2.2.2.1 r₃ hr₃ q₅ hq₅ q₄ hq₄ hr₃5 h54
    have hEqa' := hEqa.mono hP hr₃ hr₃r₁
    have hEqb' := hEqb.mono hP hr₃ hr₃r₂
    have hab : ZFSet.pair a b ∈ leQ :=
      (ZFSet.stFrcsMem_checkName_iff hP hr₃).mp <|
        (h12.mono hP hr₃ hr₃4).congr_left hP
          ((ZFSet.StFrcsEq.pairName_congr hP hEqa' hEqb').trans hP
            (ZFSet.forcesEq_pairName_checkName hP hr₃))
    have hbc : ZFSet.pair b c ∈ leQ :=
      (ZFSet.stFrcsMem_checkName_iff hP hr₃).mp <|
        (h23.mono hP hr₃ hr₃5).congr_left hP
          ((ZFSet.StFrcsEq.pairName_congr hP hEqb' hEqc).trans hP
            (ZFSet.forcesEq_pairName_checkName hP hr₃))
    have hac : ZFSet.pair a c ∈ leQ := hQ.2.2.2.1 a haQ b hbQ c hcQ hab hbc
    refine ⟨r₃, hr₃, hP.2.2.2.1 r₃ hr₃ r₁ hr₁ q' hq' hr₃r₁ hr₁q',
      (forces_pairMemFormula_iff htr hrud hP honePM _ _ _ _).mpr ?_⟩
    simpa only [Fin.snoc_castSucc, Fin.snoc_last, Matrix.cons_val_one, Matrix.cons_val_zero] using
      ((ZFSet.stFrcsMem_checkName_iff hP hr₃).mpr hac).congr_left hP
        ((ZFSet.StFrcsEq.pairName_congr hP hEqa' hEqc).trans hP
          (ZFSet.forcesEq_pairName_checkName hP hr₃)).symm
  · refine ⟨hP.1, fun τ ↦ ⟨hP.1, fun q hq _ hmem ↦ ?_⟩⟩
    rw [forces_bdMem, eval_setVar, eval_setVar, Fin.snoc_last, Fin.snoc_castSucc] at hmem
    refine StFrcs.dense hP hq fun q' hq' hq'q ↦ ?_
    obtain ⟨r, hr, hrq', a, haQ, hEqa⟩ :=
      exists_checkName_eq_of_forcesMem hP (hmem.mono hP hq' hq'q)
    refine ⟨r, hr, hrq', (forces_pairMemFormula_iff htr hrud hP honePM _ _ _ _).mpr ?_⟩
    simpa only [Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val] using
      ((ZFSet.stFrcsMem_checkName_iff hP hr).mpr (hQ.2.2.2.2 a haQ)).congr_left hP
        ((ZFSet.StFrcsEq.pairName_congr hP hEqa (ZFSet.StFrcsEq.refl hP hr _)).trans hP
          (ZFSet.forcesEq_pairName_checkName hP hr)).symm

/-- Shared syntactic witness proving `r ⊩ injFormula 4 3 5` for a check-value map `a ↦ f₀ a`
from `A₀` into `ω`. -/
private lemma forces_injFormula_of_checkMap (hZF : M.IsZFModel)
    {pSet leP oneP A₀ r Å g : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leP oneP) (honePM : oneP ∈ M)
    (hA₀M : A₀ ∈ M) (hÅM : Å ∈ M) (hgM : g ∈ M)
    (xs : Fin 4 → M) (hxs3 : (xs 3).1 = ZFSet.checkName oneP Ordinal.omega0.toZFSet)
    (f₀ : ZFSet.{u} → ZFSet.{u}) (hf₀ω : ∀ a ∈ A₀, f₀ a ∈ Ordinal.omega0.toZFSet)
    (hgspec : ∀ z, z ∈ g ↔ ∃ a ∈ A₀, ∃ q ∈ pSet,
      z = ZFSet.pair (ZFSet.checkName oneP (ZFSet.pair a (f₀ a))) q ∧
      ZFSet.StFrcsMem pSet leP q (ZFSet.checkName oneP a) Å)
    (hr : r ∈ pSet)
    (hrsub : ∀ τ : M, ∀ q ∈ pSet, ZFSet.pair q r ∈ leP →
      ZFSet.StFrcsMem pSet leP q τ.1 Å →
      ZFSet.StFrcsMem pSet leP q τ.1 (ZFSet.checkName oneP A₀))
    (hrinj : ∀ a₁ ∈ A₀, ∀ a₂ ∈ A₀, ∀ q ∈ pSet, ZFSet.pair q r ∈ leP →
      ZFSet.StFrcsMem pSet leP q (ZFSet.checkName oneP a₁) Å →
      ZFSet.StFrcsMem pSet leP q (ZFSet.checkName oneP a₂) Å → f₀ a₁ = f₀ a₂ → a₁ = a₂) :
    M.StFrcs pSet leP Empty.elim (injFormula 4 3 5) r
      (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) xs ⟨Å, hÅM⟩) ⟨g, hgM⟩) := by
  have htr := hZF.isTransitiveClass
  have hrud := hZF.isRudimentaryClosed
  let ys : Fin 6 → M :=
    Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) xs ⟨Å, hÅM⟩) ⟨g, hgM⟩
  have hy3 : (ys 3).1 = ZFSet.checkName oneP Ordinal.omega0.toZFSet := by
    change (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) xs ⟨Å, hÅM⟩) ⟨g, hgM⟩
      (3 : Fin 4).castSucc.castSucc).1 = _
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hxs3
  have hy4 : (ys 4).1 = Å := by
    change (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) xs ⟨Å, hÅM⟩) ⟨g, hgM⟩
      (Fin.last 4).castSucc).1 = Å
    rw [Fin.snoc_castSucc, Fin.snoc_last]
  have hy5 : (ys 5).1 = g := by
    change (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) xs ⟨Å, hÅM⟩) ⟨g, hgM⟩
      (Fin.last 5)).1 = g
    rw [Fin.snoc_last]
  have hdec : ∀ q ∈ pSet, ∀ τ₁ τ₂ : ZFSet.{u},
      ZFSet.StFrcsMem pSet leP q (ZFSet.stPairNm oneP τ₁ τ₂) g →
      ∃ s ∈ pSet, ZFSet.pair s q ∈ leP ∧ ∃ a ∈ A₀,
        ZFSet.StFrcsMem pSet leP s (ZFSet.checkName oneP a) Å ∧
        ZFSet.StFrcsEq pSet leP s τ₁ (ZFSet.checkName oneP a) ∧
        ZFSet.StFrcsEq pSet leP s τ₂ (ZFSet.checkName oneP (f₀ a)) := fun q hq τ₁ τ₂ hmem ↦ by
    obtain ⟨s, hs, hsq, σ, u, hσg, _, hsu, hEq⟩ :=
      (ZFSet.stFrcsMem_iff.mp hmem).2 q hq (hP.2.2.1 q hq)
    obtain ⟨a, haA₀, q₀, hq₀, hEqσ, hFm⟩ := (hgspec _).mp hσg
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEqσ
    have hEqp := hEq.trans hP (ZFSet.forcesEq_pairName_checkName hP hs).symm
    obtain ⟨h1, h2⟩ := hEqp.pairName_injective hP
    exact ⟨s, hs, hsq, a, haA₀, hFm.mono hP hs hsu, h1, h2⟩
  change M.StFrcs pSet leP Empty.elim (injFormula 4 3 5) r ys
  rw [injFormula_def, funcFormula_def, stFrcs_inf_iff hP, stFrcs_inf_iff hP, stFrcs_inf_iff hP]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · refine ⟨hr, fun τ ↦ ⟨hr, fun q hq _ hmem ↦ ?_⟩⟩
    rw [forces_bdMem, eval_setVar, eval_setVar, Fin.snoc_last, Fin.snoc_castSucc, hy5] at hmem
    rw [stFrcs_ex_iff]
    refine ⟨hq, fun q' hq' hq'q ↦ ?_⟩
    obtain ⟨s, hs, hsq', σ, u, hσg, _, hsu, hEq⟩ :=
      (ZFSet.stFrcsMem_iff.mp (hmem.mono hP hq' hq'q)).2 q' hq' (hP.2.2.1 q' hq')
    obtain ⟨a, haA₀, q₀, _, hEqσ, hFm⟩ := (hgspec _).mp hσg
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEqσ
    let ca : M := ⟨ZFSet.checkName oneP a, hZF.stChckNam_mem honePM (htr.mem_of_mem hA₀M haA₀)⟩
    let cb : M := ⟨ZFSet.checkName oneP (f₀ a),
      hZF.stChckNam_mem honePM (htr.mem_of_mem hZF.stOmg0_toZFSet_mem (hf₀ω a haA₀))⟩
    refine ⟨s, hs, hsq', ca, stFrcs_ex_iff.mpr ⟨hs, fun t ht hts ↦ ⟨t, ht, hP.2.2.1 t ht, cb, ?_⟩⟩⟩
    rw [stFrcs_inf_iff hP, stFrcs_inf_iff hP]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [forces_bdMem, eval_setVar, eval_setVar]
      simpa only [Fin.snoc_castSucc, Fin.snoc_last, hy4] using
        (hFm.mono hP hs hsu).mono hP ht hts
    · rw [forces_bdMem, eval_setVar, eval_setVar]
      simpa only [Fin.snoc_castSucc, Fin.snoc_last, hy3] using
        (ZFSet.stFrcsMem_checkName_iff hP ht).mpr (hf₀ω a haA₀)
    · rw [forces_pairFormula_iff htr hrud hP honePM]
      simpa only [Fin.snoc_castSucc, Fin.snoc_last] using
        (hEq.mono hP ht hts).trans hP (ZFSet.forcesEq_pairName_checkName hP ht).symm
  · refine ⟨hr, fun τ ↦ ⟨hr, fun q hq hqr hmem ↦ ?_⟩⟩
    rw [forces_bdMem, eval_setVar, eval_setVar, Fin.snoc_last, Fin.snoc_castSucc, hy4] at hmem
    rw [stFrcs_ex_iff]
    refine ⟨hq, fun q' hq' hq'q ↦ ?_⟩
    have hq'r := hP.2.2.2.1 q' hq' q hq r hr hq'q hqr
    obtain ⟨s, hs, hsq', a, haA₀, hEqa⟩ :=
      exists_checkName_eq_of_forcesMem hP (hrsub τ q' hq' hq'r (hmem.mono hP hq' hq'q))
    have hsr := hP.2.2.2.1 s hs q' hq' r hr hsq' hq'r
    have hsÅ : ZFSet.StFrcsMem pSet leP s (ZFSet.checkName oneP a) Å :=
      ((hmem.mono hP hq' hq'q).mono hP hs hsq').congr_left hP hEqa
    have hmemG : ZFSet.pair (ZFSet.checkName oneP (ZFSet.pair a (f₀ a))) s ∈ g :=
      (hgspec _).mpr ⟨a, haA₀, s, hs, rfl, hsÅ⟩
    let cb : M := ⟨ZFSet.checkName oneP (f₀ a),
      hZF.stChckNam_mem honePM (htr.mem_of_mem hZF.stOmg0_toZFSet_mem (hf₀ω a haA₀))⟩
    refine ⟨s, hs, hsq', cb, (stFrcs_inf_iff hP).mpr ⟨?_, ?_⟩⟩
    · rw [forces_bdMem, eval_setVar, eval_setVar]
      simpa only [Fin.snoc_castSucc, Fin.snoc_last, hy3] using
        (ZFSet.stFrcsMem_checkName_iff hP hs).mpr (hf₀ω a haA₀)
    · rw [forces_pairMemFormula_iff htr hrud hP honePM]
      simpa only [Fin.snoc_castSucc, Fin.snoc_last, hy5] using
        (ZFSet.StFrcsMem.of_pair_mem hP hs hmemG hs (hP.2.2.1 s hs)
          (ZFSet.StFrcsEq.refl hP hs _)).congr_left hP
          ((ZFSet.StFrcsEq.pairName_congr hP hEqa (ZFSet.StFrcsEq.refl hP hs _)).trans hP
            (ZFSet.forcesEq_pairName_checkName hP hs)).symm
  · refine ⟨hr, fun τ₁ ↦ ⟨hr, fun τ₂ ↦ ⟨hr, fun τ₃ ↦
      ⟨hr, fun q₁ hq₁ _ h1 ↦ ⟨hq₁, fun q₂ hq₂ h21 h2 ↦ ?_⟩⟩⟩⟩⟩
    rw [forces_pairMemFormula_iff htr hrud hP honePM] at h1 h2
    simp only [Fin.snoc_castSucc, Fin.snoc_last, hy5] at h1 h2
    rw [forces_equal, eval_setVar, eval_setVar]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    refine ZFSet.StFrcsEq.dense hP hq₂ fun q' hq' hq'2 ↦ ?_
    obtain ⟨s₁, hs₁, hs₁q', a₁, ha₁, _, hτ₁1, hτ₂1⟩ :=
      hdec q' hq' τ₁.1 τ₂.1 (h1.mono hP hq' (hP.2.2.2.1 q' hq' q₂ hq₂ q₁ hq₁ hq'2 h21))
    obtain ⟨s₂, hs₂, hs₂s₁, a₂, ha₂, _, hτ₁2, hτ₃2⟩ :=
      hdec s₁ hs₁ τ₁.1 τ₃.1 (h2.mono hP hs₁ (hP.2.2.2.1 s₁ hs₁ q' hq' q₂ hq₂ hs₁q' hq'2))
    have hEqA : a₁ = a₂ := (ZFSet.stFrcsEq_checkName_iff hP hs₂).mp
      ((hτ₁1.mono hP hs₂ hs₂s₁).symm.trans hP hτ₁2)
    exact ⟨s₂, hs₂, hP.2.2.2.1 s₂ hs₂ s₁ hs₁ q' hq' hs₂s₁ hs₁q',
      (hτ₂1.mono hP hs₂ hs₂s₁).trans hP (hEqA ▸ hτ₃2.symm)⟩
  · refine ⟨hr, fun τ₁ ↦ ⟨hr, fun τ₂ ↦ ⟨hr, fun τ₃ ↦
      ⟨hr, fun q₁ hq₁ h1r h1 ↦ ⟨hq₁, fun q₂ hq₂ h21 h2 ↦ ?_⟩⟩⟩⟩⟩
    rw [forces_pairMemFormula_iff htr hrud hP honePM] at h1 h2
    simp only [Fin.snoc_castSucc, Fin.snoc_last, hy5] at h1 h2
    rw [forces_equal, eval_setVar, eval_setVar]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    refine ZFSet.StFrcsEq.dense hP hq₂ fun q' hq' hq'2 ↦ ?_
    obtain ⟨s₁, hs₁, hs₁q', a₁, ha₁, hÅ1, hτ₁1, hτ₃1⟩ :=
      hdec q' hq' τ₁.1 τ₃.1 (h1.mono hP hq' (hP.2.2.2.1 q' hq' q₂ hq₂ q₁ hq₁ hq'2 h21))
    obtain ⟨s₂, hs₂, hs₂s₁, a₂, ha₂, hÅ2, hτ₂2, hτ₃2⟩ :=
      hdec s₁ hs₁ τ₂.1 τ₃.1 (h2.mono hP hs₁ (hP.2.2.2.1 s₁ hs₁ q' hq' q₂ hq₂ hs₁q' hq'2))
    have hs₂q' := hP.2.2.2.1 s₂ hs₂ s₁ hs₁ q' hq' hs₂s₁ hs₁q'
    have hs₂r := hP.2.2.2.1 s₂ hs₂ q₁ hq₁ r hr
      (hP.2.2.2.1 s₂ hs₂ q₂ hq₂ q₁ hq₁ (hP.2.2.2.1 s₂ hs₂ q' hq' q₂ hq₂ hs₂q' hq'2) h21) h1r
    have hfEq : f₀ a₁ = f₀ a₂ := (ZFSet.stFrcsEq_checkName_iff hP hs₂).mp
      ((hτ₃1.mono hP hs₂ hs₂s₁).symm.trans hP hτ₃2)
    have hEqA : a₁ = a₂ :=
      hrinj a₁ ha₁ a₂ ha₂ s₂ hs₂ hs₂r (hÅ1.mono hP hs₂ hs₂s₁) hÅ2 hfEq
    exact ⟨s₂, hs₂, hs₂q', (hτ₁1.mono hP hs₂ hs₂s₁).trans hP (hEqA ▸ hτ₂2.symm)⟩

private lemma sep_checkMap_mem (hZF : M.IsZFModel)
    {pSet leP oneP A₀ Å : ZFSet.{u}} (hpM : pSet ∈ M) (hlePM : leP ∈ M)
    (honePM : oneP ∈ M) (hA₀M : A₀ ∈ M) (hÅM : Å ∈ M)
    (f₀ : ZFSet.{u} → ZFSet.{u}) (hf₀ω : ∀ a ∈ A₀, f₀ a ∈ Ordinal.omega0.toZFSet)
    (hDefF₀ : M.StDef 2 (fun ys ↦ (ys 1).1 = f₀ (ys 0).1)) :
    let g := (((ZFSet.checkName oneP (A₀.prod Ordinal.omega0.toZFSet)).dom).prod pSet).sep
      fun z ↦ ∃ a ∈ A₀, ∃ q ∈ pSet,
        z = ZFSet.pair (ZFSet.checkName oneP (ZFSet.pair a (f₀ a))) q ∧
        ZFSet.StFrcsMem pSet leP q (ZFSet.checkName oneP a) Å
    g ∈ M ∧ ∀ z, z ∈ g ↔ ∃ a ∈ A₀, ∃ q ∈ pSet,
      z = ZFSet.pair (ZFSet.checkName oneP (ZFSet.pair a (f₀ a))) q ∧
      ZFSet.StFrcsMem pSet leP q (ZFSet.checkName oneP a) Å := by
  have htr := hZF.isTransitiveClass
  have hrud := hZF.isRudimentaryClosed
  have hωM := hZF.stOmg0_toZFSet_mem
  let B := ((ZFSet.checkName oneP (A₀.prod Ordinal.omega0.toZFSet)).dom).prod pSet
  have hBM : B ∈ M := hrud.prod_mem
    (hZF.stDmMem (hZF.stChckNam_mem honePM (hrud.prod_mem hA₀M hωM))) hpM
  have hDefFm : M.StDef 2 (fun ys ↦ ZFSet.StFrcsMem pSet leP (ys 0).1 (ys 1).1 Å) :=
    ((((isDef_forcesMem hZF).fix ⟨pSet, hpM⟩).fix ⟨leP, hlePM⟩).relabel (n := 3) ![1, 2, 0]).fix
      ⟨Å, hÅM⟩
  have hDefChk : M.StDef 2 (fun ys ↦ (ys 1).1 = ZFSet.checkName oneP (ys 0).1) :=
    (isDef_isCheckName hZF).fix ⟨oneP, honePM⟩
  -- Vars: 0:ca, 1:cp, 2:pab, 3:b, 4:q, 5:a, 6:z
  have hDefMem : M.StDef 1 (fun xs ↦ ∃ a q : M, a.1 ∈ A₀ ∧ q.1 ∈ pSet ∧
      (xs 0).1 = ZFSet.pair (ZFSet.checkName oneP (ZFSet.pair a.1 (f₀ a.1))) q.1 ∧
      ZFSet.StFrcsMem pSet leP q.1 (ZFSet.checkName oneP a.1) Å) :=
    (StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
      (StDef.of_mem_const 5 ⟨A₀, hA₀M⟩).and <| (StDef.of_mem_const 4 ⟨pSet, hpM⟩).and <|
      (hDefF₀.relabel ![5, 3]).and <| ((isDef_isPair htr).relabel ![5, 3, 2]).and <|
      (hDefChk.relabel ![2, 1]).and <| ((isDef_isPair htr).relabel ![1, 4, 6]).and <|
      (hDefChk.relabel ![5, 0]).and (hDefFm.relabel ![4, 0])).congr fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        refine ⟨fun ⟨a, q, ha, hq, hz, hFm⟩ ↦ ?_,
          fun ⟨a, q, b, pab, cp, ca, ha, hq, hb, hpab, hcp, hz, hca, hFm⟩ ↦
            ⟨a, q, ha, hq, by rw [hz, hcp, hpab, hb], hca ▸ hFm⟩⟩
        have hbM : f₀ a.1 ∈ M := htr.mem_of_mem hωM (hf₀ω a.1 ha)
        have hpabM := hrud.pair_mem a.2 hbM
        exact ⟨a, q, ⟨f₀ a.1, hbM⟩, ⟨ZFSet.pair a.1 (f₀ a.1), hpabM⟩,
          ⟨ZFSet.checkName oneP (ZFSet.pair a.1 (f₀ a.1)), hZF.stChckNam_mem honePM hpabM⟩,
          ⟨ZFSet.checkName oneP a.1, hZF.stChckNam_mem honePM a.2⟩,
          ha, hq, rfl, rfl, rfl, hz, rfl, hFm⟩
  have hEq : B.sep (fun z ↦ ∃ a ∈ A₀, ∃ q ∈ pSet,
        z = ZFSet.pair (ZFSet.checkName oneP (ZFSet.pair a (f₀ a))) q ∧
        ZFSet.StFrcsMem pSet leP q (ZFSet.checkName oneP a) Å) =
      B.sep (fun z ↦ ∃ a q : M, a.1 ∈ A₀ ∧ q.1 ∈ pSet ∧
        z = ZFSet.pair (ZFSet.checkName oneP (ZFSet.pair a.1 (f₀ a.1))) q.1 ∧
        ZFSet.StFrcsMem pSet leP q.1 (ZFSet.checkName oneP a.1) Å) := ZFSet.ext fun z ↦ by
    rw [ZFSet.mem_sep, ZFSet.mem_sep]
    exact and_congr_right fun _ ↦
      ⟨fun ⟨a, ha, q, hq, h1, h2⟩ ↦ ⟨⟨a, htr.mem_of_mem hA₀M ha⟩, ⟨q, htr.mem_of_mem hpM hq⟩,
        ha, hq, h1, h2⟩, fun ⟨a, q, ha, hq, h1, h2⟩ ↦ ⟨a.1, ha, q.1, hq, h1, h2⟩⟩
  refine ⟨hEq ▸ hDefMem.sep_mem htr hZF.satisfiesComprehension hBM, fun z ↦ ?_⟩
  rw [ZFSet.mem_sep]
  refine ⟨fun h ↦ h.2, fun ⟨a, ha, q, hq, hz, hFm⟩ ↦ ⟨?_, a, ha, q, hq, hz, hFm⟩⟩
  rw [hz]
  refine ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_dom_iff.mpr ⟨oneP, stM_checkName_iff.mpr
    ⟨ZFSet.pair a (f₀ a), ZFSet.pair_mem_prod.mpr ⟨ha, hf₀ω a ha⟩, rfl⟩⟩, hq⟩

/-- Every ground-model forcing poset `(ω, leQ, oneQ)` in `M` is syntactically forced by `oneP` to
satisfy `cccFormula`. -/
theorem forces_cccFormula_checkName_omega0 (hZF : M.IsZFModel)
    {pSet leP oneP leQ oneQ : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leP oneP)
    (hpM : pSet ∈ M) (hlePM : leP ∈ M) (honePM : oneP ∈ M)
    (hQ : ZFSet.IsZFForcingPoset Ordinal.omega0.toZFSet leQ oneQ)
    (hleQM : leQ ∈ M) (honeQM : oneQ ∈ M) :
    M.StFrcs pSet leP Empty.elim cccFormula oneP
      ![⟨ZFSet.checkName oneP Ordinal.omega0.toZFSet,
          hZF.stChckNam_mem honePM hZF.stOmg0_toZFSet_mem⟩,
        ⟨ZFSet.checkName oneP leQ, hZF.stChckNam_mem honePM hleQM⟩,
        ⟨ZFSet.checkName oneP oneQ, hZF.stChckNam_mem honePM honeQM⟩,
        ⟨ZFSet.checkName oneP Ordinal.omega0.toZFSet,
          hZF.stChckNam_mem honePM hZF.stOmg0_toZFSet_mem⟩] := by
  have hωM := hZF.stOmg0_toZFSet_mem
  rw [cccFormula_def, stFrcs_inf_iff hP]
  refine ⟨forces_posetFormula_checkName hZF hP honePM hQ hωM hleQM honeQM,
    ⟨hP.1, fun Å ↦ ⟨hP.1, fun r hr _ hAnti ↦ ?_⟩⟩⟩
  rw [antichainFormula_def, stFrcs_inf_iff hP] at hAnti
  obtain ⟨hgM, hgspec⟩ := sep_checkMap_mem hZF hpM hlePM honePM hωM Å.2 id (fun _ h ↦ h)
    ((StDef.of_eq 1 0).congr fun _ ↦ Subtype.ext_iff.symm)
  rw [stFrcs_ex_iff]
  refine ⟨hr, fun q hq hqr ↦ ⟨q, hq, hP.2.2.1 q hq, ⟨_, hgM⟩,
    forces_injFormula_of_checkMap hZF hP honePM hωM Å.2 hgM _ rfl id (fun _ h ↦ h) hgspec hq
      (fun τ s hs hsq hFm ↦ ?_) (fun _ _ _ _ _ _ _ _ _ h ↦ h)⟩⟩
  have hsr := hP.2.2.2.1 s hs q hq r hr hsq hqr
  have hstep := (hAnti.1.2 τ).2 s hs hsr (by
    rw [forces_bdMem, eval_setVar, eval_setVar, Fin.snoc_last, Fin.snoc_castSucc]; exact hFm)
  rw [forces_bdMem, eval_setVar, eval_setVar, Fin.snoc_last, Fin.snoc_castSucc] at hstep
  exact hstep

/-- For any `θ ∈ M` with `∅ ∈ θ`, the indiscrete preorder `(θ, θ × θ, ∅)` is a forcing poset and
is syntactically forced by `oneP` to satisfy `cccFormula`. -/
theorem forces_cccFormula_indiscrete (hZF : M.IsZFModel)
    {pSet leP oneP θ : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leP oneP)
    (hpM : pSet ∈ M) (hlePM : leP ∈ M) (honePM : oneP ∈ M)
    (hθM : θ ∈ M) (h0θ : (∅ : ZFSet.{u}) ∈ θ) :
    M.StFrcs pSet leP Empty.elim cccFormula oneP
      ![⟨ZFSet.checkName oneP θ, hZF.stChckNam_mem honePM hθM⟩,
        ⟨ZFSet.checkName oneP (θ.prod θ),
          hZF.stChckNam_mem honePM (hZF.isRudimentaryClosed.prod_mem hθM hθM)⟩,
        ⟨ZFSet.checkName oneP ∅, hZF.stChckNam_mem honePM hZF.isRudimentaryClosed.empty_mem⟩,
        ⟨ZFSet.checkName oneP Ordinal.omega0.toZFSet,
          hZF.stChckNam_mem honePM hZF.stOmg0_toZFSet_mem⟩] := by
  have htr := hZF.isTransitiveClass
  have hrud := hZF.isRudimentaryClosed
  have h0M : (∅ : ZFSet.{u}) ∈ M := hrud.empty_mem
  have h0ω : (∅ : ZFSet.{u}) ∈ Ordinal.omega0.toZFSet := by
    rw [← Ordinal.toZFSet_zero]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos
  have hQ : ZFSet.IsZFForcingPoset θ (θ.prod θ) ∅ :=
    ⟨h0θ, fun _ h ↦ h, fun a ha ↦ ZFSet.pair_mem_prod.mpr ⟨ha, ha⟩,
      fun a ha _ _ c hc _ _ ↦ ZFSet.pair_mem_prod.mpr ⟨ha, hc⟩,
      fun a ha ↦ ZFSet.pair_mem_prod.mpr ⟨ha, h0θ⟩⟩
  let xs : Fin 4 → M :=
    ![⟨ZFSet.checkName oneP θ, hZF.stChckNam_mem honePM hθM⟩,
      ⟨ZFSet.checkName oneP (θ.prod θ),
        hZF.stChckNam_mem honePM (hrud.prod_mem hθM hθM)⟩,
      ⟨ZFSet.checkName oneP ∅, hZF.stChckNam_mem honePM h0M⟩,
      ⟨ZFSet.checkName oneP Ordinal.omega0.toZFSet,
        hZF.stChckNam_mem honePM hZF.stOmg0_toZFSet_mem⟩]
  change M.StFrcs pSet leP Empty.elim cccFormula oneP xs
  rw [cccFormula_def, stFrcs_inf_iff hP]
  refine ⟨forces_posetFormula_checkName hZF hP honePM hQ hθM (hrud.prod_mem hθM hθM) h0M,
    ⟨hP.1, fun Å ↦ ⟨hP.1, fun r hr _ hAnti ↦ ?_⟩⟩⟩
  rw [antichainFormula_def, stFrcs_inf_iff hP] at hAnti
  obtain ⟨hgM, hgspec⟩ := sep_checkMap_mem hZF hpM hlePM honePM hθM Å.2 (fun _ ↦ ∅)
    (fun _ _ ↦ h0ω) ((StDef.of_const_eq 1 ⟨∅, h0M⟩).congr fun ys ↦
      ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩)
  rw [stFrcs_ex_iff]
  refine ⟨hr, fun q hq hqr ↦ ⟨q, hq, hP.2.2.1 q hq, ⟨_, hgM⟩,
    forces_injFormula_of_checkMap hZF hP honePM hθM Å.2 hgM xs rfl (fun _ ↦ ∅) (fun _ _ ↦ h0ω)
      hgspec hq (fun τ s hs hsq hFm ↦ ?_) (fun a₁ ha₁ a₂ ha₂ s hs hsq h1 h2 _ ↦ ?_)⟩⟩
  · have hsr := hP.2.2.2.1 s hs q hq r hr hsq hqr
    have hstep := (hAnti.1.2 τ).2 s hs hsr (by
      rw [forces_bdMem, eval_setVar, eval_setVar, Fin.snoc_last, Fin.snoc_castSucc]; exact hFm)
    rw [forces_bdMem, eval_setVar, eval_setVar, Fin.snoc_last, Fin.snoc_castSucc] at hstep
    exact hstep
  · by_contra hne
    have hsr := hP.2.2.2.1 s hs q hq r hr hsq hqr
    let c1 : M := ⟨ZFSet.checkName oneP a₁, hZF.stChckNam_mem honePM (htr.mem_of_mem hθM ha₁)⟩
    let c2 : M := ⟨ZFSet.checkName oneP a₂, hZF.stChckNam_mem honePM (htr.mem_of_mem hθM ha₂)⟩
    have hneqF : M.StFrcs pSet leP Empty.elim
        (∼((setVar (Fin.last 5).castSucc).bdEqual (setVar (Fin.last 6)))) s
        (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M)
          (Fin.snoc (α := fun _ ↦ M) xs Å) c1) c2) := by
      refine ⟨hs, fun t ht _ hEq ↦ ?_⟩
      rw [forces_equal, eval_setVar, eval_setVar, Fin.snoc_last, Fin.snoc_castSucc,
        Fin.snoc_last] at hEq
      exact hne ((ZFSet.stFrcsEq_checkName_iff hP ht).mp hEq)
    have hno := ((((hAnti.2.2 c1).2 c2).2 s hs hsr (by
      rw [forces_bdMem, eval_setVar, eval_setVar, Fin.snoc_castSucc, Fin.snoc_last,
        Fin.snoc_castSucc]; exact h1)).2 s hs (hP.2.2.1 s hs) (by
      rw [forces_bdMem, eval_setVar, eval_setVar, Fin.snoc_last, Fin.snoc_castSucc,
        Fin.snoc_castSucc]; exact h2)).2 s hs (hP.2.2.1 s hs) hneqF
    let c0 : M := ⟨ZFSet.checkName oneP ∅, hZF.stChckNam_mem honePM h0M⟩
    refine (stFrcs_not_iff.mp hno).2 s hs (hP.2.2.1 s hs)
      (stFrcs_ex_iff.mpr ⟨hs, fun t ht _ ↦ ⟨t, ht, hP.2.2.1 t ht, c0, ?_⟩⟩)
    rw [stFrcs_inf_iff hP, stFrcs_inf_iff hP]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [forces_bdMem, eval_setVar, eval_setVar]
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      exact (ZFSet.stFrcsMem_checkName_iff hP ht).mpr h0θ
    · rw [forces_pairMemFormula_iff htr hrud hP honePM]
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      exact ((ZFSet.stFrcsMem_checkName_iff hP ht).mpr
        (ZFSet.pair_mem_prod.mpr ⟨h0θ, ha₁⟩)).congr_left hP
        (ZFSet.forcesEq_pairName_checkName hP ht).symm
    · rw [forces_pairMemFormula_iff htr hrud hP honePM]
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      exact ((ZFSet.stFrcsMem_checkName_iff hP ht).mpr
        (ZFSet.pair_mem_prod.mpr ⟨h0θ, ha₂⟩)).congr_left hP
        (ZFSet.forcesEq_pairName_checkName hP ht).symm

/-! ### 2. Conditional Order-Trimming `trimLeName` -/

/-- Unbundled predicate asserting that `p` forces `cccFormula` on
`(check θ, leName, check ∅, check ω)` in `(P, leP)`. -/
def ForcesCCCOn (M : ZFClass.{u}) (P leP oneP p θ leName : ZFSet.{u}) : Prop :=
  ∃ (hθ : ZFSet.checkName oneP θ ∈ M) (hR : leName ∈ M)
    (h0 : ZFSet.checkName oneP ∅ ∈ M)
    (hω : ZFSet.checkName oneP Ordinal.omega0.toZFSet ∈ M),
    M.StFrcs P leP Empty.elim cccFormula p
      ![⟨ZFSet.checkName oneP θ, hθ⟩, ⟨leName, hR⟩,
        ⟨ZFSet.checkName oneP ∅, h0⟩, ⟨ZFSet.checkName oneP Ordinal.omega0.toZFSet, hω⟩]

theorem forcesCCCOn_def (M : ZFClass.{u}) (P leP oneP p θ leName : ZFSet.{u}) :
    M.ForcesCCCOn P leP oneP p θ leName =
      (∃ (hθ : ZFSet.checkName oneP θ ∈ M) (hR : leName ∈ M)
        (h0 : ZFSet.checkName oneP ∅ ∈ M)
        (hω : ZFSet.checkName oneP Ordinal.omega0.toZFSet ∈ M),
        M.StFrcs P leP Empty.elim cccFormula p
          ![⟨ZFSet.checkName oneP θ, hθ⟩, ⟨leName, hR⟩,
            ⟨ZFSet.checkName oneP ∅, h0⟩, ⟨ZFSet.checkName oneP Ordinal.omega0.toZFSet, hω⟩]) :=
  rfl

/-- Unbundled predicate asserting that `p` forces `∼cccFormula` on
`(check θ, leName, check ∅, check ω)` in `(P, leP)`. -/
def ForcesNotCCCOn (M : ZFClass.{u}) (P leP oneP p θ leName : ZFSet.{u}) : Prop :=
  ∃ (hθ : ZFSet.checkName oneP θ ∈ M) (hR : leName ∈ M)
    (h0 : ZFSet.checkName oneP ∅ ∈ M)
    (hω : ZFSet.checkName oneP Ordinal.omega0.toZFSet ∈ M),
    M.StFrcs P leP Empty.elim (∼cccFormula) p
      ![⟨ZFSet.checkName oneP θ, hθ⟩, ⟨leName, hR⟩,
        ⟨ZFSet.checkName oneP ∅, h0⟩, ⟨ZFSet.checkName oneP Ordinal.omega0.toZFSet, hω⟩]

theorem forcesNotCCCOn_def (M : ZFClass.{u}) (P leP oneP p θ leName : ZFSet.{u}) :
    M.ForcesNotCCCOn P leP oneP p θ leName =
      (∃ (hθ : ZFSet.checkName oneP θ ∈ M) (hR : leName ∈ M)
        (h0 : ZFSet.checkName oneP ∅ ∈ M)
        (hω : ZFSet.checkName oneP Ordinal.omega0.toZFSet ∈ M),
        M.StFrcs P leP Empty.elim (∼cccFormula) p
          ![⟨ZFSet.checkName oneP θ, hθ⟩, ⟨leName, hR⟩,
            ⟨ZFSet.checkName oneP ∅, h0⟩, ⟨ZFSet.checkName oneP Ordinal.omega0.toZFSet, hω⟩]) :=
  rfl

@[simp]
theorem forcesCCCOn_iff (hZF : M.IsZFModel) {P leP oneP p θ leName : ZFSet.{u}}
    (honePM : oneP ∈ M) (hθM : θ ∈ M) (hRM : leName ∈ M) :
    M.ForcesCCCOn P leP oneP p θ leName ↔
      M.StFrcs P leP Empty.elim cccFormula p
        ![⟨ZFSet.checkName oneP θ, hZF.stChckNam_mem honePM hθM⟩,
          ⟨leName, hRM⟩,
          ⟨ZFSet.checkName oneP ∅, hZF.stChckNam_mem honePM hZF.isRudimentaryClosed.empty_mem⟩,
          ⟨ZFSet.checkName oneP Ordinal.omega0.toZFSet,
            hZF.stChckNam_mem honePM hZF.stOmg0_toZFSet_mem⟩] :=
  ⟨fun ⟨_, _, _, _, h⟩ ↦ h, fun h ↦ ⟨_, _, _, _, h⟩⟩

@[simp]
theorem forcesNotCCCOn_iff (hZF : M.IsZFModel) {P leP oneP p θ leName : ZFSet.{u}}
    (honePM : oneP ∈ M) (hθM : θ ∈ M) (hRM : leName ∈ M) :
    M.ForcesNotCCCOn P leP oneP p θ leName ↔
      M.StFrcs P leP Empty.elim (∼cccFormula) p
        ![⟨ZFSet.checkName oneP θ, hZF.stChckNam_mem honePM hθM⟩,
          ⟨leName, hRM⟩,
          ⟨ZFSet.checkName oneP ∅, hZF.stChckNam_mem honePM hZF.isRudimentaryClosed.empty_mem⟩,
          ⟨ZFSet.checkName oneP Ordinal.omega0.toZFSet,
            hZF.stChckNam_mem honePM hZF.stOmg0_toZFSet_mem⟩] :=
  ⟨fun ⟨_, _, _, _, h⟩ ↦ h, fun h ↦ ⟨_, _, _, _, h⟩⟩

private lemma isDef_forcesFormulaOn (hZF : M.IsZFModel)
    (φ : Language.set.BoundedFormula Empty 4) :
    M.StDef 6 (fun xs ↦
      ∃ (hθ : ZFSet.checkName (xs 2).1 (xs 4).1 ∈ M) (hR : (xs 5).1 ∈ M)
        (h0 : ZFSet.checkName (xs 2).1 ∅ ∈ M)
        (hω : ZFSet.checkName (xs 2).1 Ordinal.omega0.toZFSet ∈ M),
        M.StFrcs (xs 0).1 (xs 1).1 Empty.elim φ (xs 3).1
          ![⟨ZFSet.checkName (xs 2).1 (xs 4).1, hθ⟩, ⟨(xs 5).1, hR⟩,
            ⟨ZFSet.checkName (xs 2).1 ∅, h0⟩,
            ⟨ZFSet.checkName (xs 2).1 Ordinal.omega0.toZFSet, hω⟩]) := by
  have h0M : (∅ : ZFSet.{u}) ∈ M := hZF.isRudimentaryClosed.empty_mem
  have hωM : Ordinal.omega0.toZFSet ∈ M := hZF.stOmg0_toZFSet_mem
  have hF : M.StDef 7 (fun ys ↦ M.StFrcs (ys 0).1 (ys 1).1 Empty.elim φ (ys 2).1
      ![ys 3, ys 4, ys 5, ys 6]) :=
    (isDef_forces hZF φ Empty.elim).congr fun ys ↦
      iff_of_eq (congrArg (M.StFrcs (ys 0).1 (ys 1).1 Empty.elim φ (ys 2).1)
        (funext fun i ↦ by fin_cases i <;> rfl))
  -- Vars: 0:cω, 1:c0, 2:cθ, 3:P, 4:leP, 5:oneP, 6:p, 7:θ, 8:R
  have hChk0 : M.StDef 2 (fun ys ↦ (ys 1).1 = ZFSet.checkName (ys 0).1 ∅) :=
    ((isDef_isCheckName hZF).relabel (n := 3) ![1, 0, 2]).fix ⟨∅, h0M⟩
  have hChkω : M.StDef 2 (fun ys ↦ (ys 1).1 = ZFSet.checkName (ys 0).1 Ordinal.omega0.toZFSet) :=
    ((isDef_isCheckName hZF).relabel (n := 3) ![1, 0, 2]).fix ⟨Ordinal.omega0.toZFSet, hωM⟩
  exact (StDef.ex <| StDef.ex <| StDef.ex <|
    ((isDef_isCheckName hZF).relabel ![5, 7, 2]).and <|
    (hChk0.relabel ![5, 1]).and <| (hChkω.relabel ![5, 0]).and <|
    (hF.relabel ![3, 4, 6, 2, 8, 1, 0])).congr fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨fun ⟨hθ, hR, h0, hω, h⟩ ↦
          ⟨⟨_, hθ⟩, ⟨_, h0⟩, ⟨_, hω⟩, rfl, rfl, rfl, h⟩,
        fun ⟨cθ, c0, cω, hcθ, hc0, hcω, h⟩ ↦ ?_⟩
      refine ⟨hcθ ▸ cθ.2, (xs 5).2, hc0 ▸ c0.2, hcω ▸ cω.2, ?_⟩
      have hvec : ![cθ, xs 5, c0, cω] =
          ![⟨ZFSet.checkName (xs 2).1 (xs 4).1, hcθ ▸ cθ.2⟩, xs 5,
            ⟨ZFSet.checkName (xs 2).1 ∅, hc0 ▸ c0.2⟩,
            ⟨ZFSet.checkName (xs 2).1 Ordinal.omega0.toZFSet, hcω ▸ cω.2⟩] := by
        funext i
        fin_cases i
        · exact Subtype.ext hcθ
        · rfl
        · exact Subtype.ext hc0
        · exact Subtype.ext hcω
      rwa [← hvec]

theorem isDef_forcesCCCOn (hZF : M.IsZFModel) :
    M.StDef 6 (fun xs ↦ M.ForcesCCCOn (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1 (xs 4).1 (xs 5).1) :=
  isDef_forcesFormulaOn hZF cccFormula

theorem isDef_forcesNotCCCOn (hZF : M.IsZFModel) :
    M.StDef 6 (fun xs ↦ M.ForcesNotCCCOn (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1 (xs 4).1 (xs 5).1) :=
  isDef_forcesFormulaOn hZF (∼cccFormula)

/-- Restrict a candidate relation name `R` to pairs `(check (pair a b), p)` with `a, b ∈ θ` and
`p ∈ P`. -/
noncomputable def restrictRelName (P oneP θ R : ZFSet.{u}) : ZFSet.{u} :=
  R.sep fun z ↦ ∃ a ∈ θ, ∃ b ∈ θ, ∃ p ∈ P,
    z = ZFSet.pair (ZFSet.checkName oneP (ZFSet.pair a b)) p

theorem restrictRelName_def (P oneP θ R : ZFSet.{u}) :
    restrictRelName P oneP θ R =
      R.sep fun z ↦ ∃ a ∈ θ, ∃ b ∈ θ, ∃ p ∈ P,
        z = ZFSet.pair (ZFSet.checkName oneP (ZFSet.pair a b)) p := rfl

@[simp]
theorem mem_restrictRelName_iff {P oneP θ R z : ZFSet.{u}} :
    z ∈ restrictRelName P oneP θ R ↔
      z ∈ R ∧ ∃ a ∈ θ, ∃ b ∈ θ, ∃ p ∈ P,
        z = ZFSet.pair (ZFSet.checkName oneP (ZFSet.pair a b)) p :=
  ZFSet.mem_sep

theorem isDef_mem_restrictRelName (hZF : M.IsZFModel) :
    M.StDef 5 (fun xs ↦ (xs 4).1 ∈ restrictRelName (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1) := by
  have htr := hZF.isTransitiveClass
  have hrud := hZF.isRudimentaryClosed
  -- Vars: 0:c, 1:ab, 2:p, 3:b, 4:a, 5:P, 6:oneP, 7:θ, 8:R, 9:z
  exact ((StDef.of_mem 4 3).and <| StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
    (StDef.of_mem 4 7).and <| (StDef.of_mem 3 7).and <| (StDef.of_mem 2 5).and <|
    ((isDef_isPair htr).relabel ![4, 3, 1]).and <|
    ((isDef_isCheckName hZF).relabel ![6, 1, 0]).and <|
    ((isDef_isPair htr).relabel ![0, 2, 9])).congr fun xs ↦ by
      simp only [mem_restrictRelName_iff, Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      refine and_congr_right fun _ ↦
        ⟨fun ⟨a, ha, b, hb, p, hp, hz⟩ ↦
          let abM := hrud.pair_mem (htr.mem_of_mem (xs 2).2 ha) (htr.mem_of_mem (xs 2).2 hb)
          ⟨⟨a, htr.mem_of_mem (xs 2).2 ha⟩, ⟨b, htr.mem_of_mem (xs 2).2 hb⟩,
            ⟨p, htr.mem_of_mem (xs 0).2 hp⟩, ⟨ZFSet.pair a b, abM⟩,
            ⟨ZFSet.checkName (xs 1).1 (ZFSet.pair a b), hZF.stChckNam_mem (xs 1).2 abM⟩,
            ha, hb, hp, rfl, rfl, hz⟩,
         fun ⟨a, b, p, ab, c, ha, hb, hp, hab, hc, hz⟩ ↦
          ⟨a.1, ha, b.1, hb, p.1, hp, by rw [hz, hc, hab]⟩⟩

theorem IsZFModel.restrictRelName_mem (hZF : M.IsZFModel) {P oneP θ R : ZFSet.{u}}
    (hPM : P ∈ M) (honePM : oneP ∈ M) (hθM : θ ∈ M) (hRM : R ∈ M) :
    restrictRelName P oneP θ R ∈ M := by
  have hDef : M.StDef 1 (fun xs ↦ (xs 0).1 ∈ restrictRelName P oneP θ R) :=
    ((((isDef_mem_restrictRelName hZF).fix ⟨P, hPM⟩).fix ⟨oneP, honePM⟩).fix
      ⟨θ, hθM⟩).fix ⟨R, hRM⟩
  have hEq : restrictRelName P oneP θ R = R.sep (fun z ↦ z ∈ restrictRelName P oneP θ R) :=
    ZFSet.ext fun z ↦ by
      rw [ZFSet.mem_sep]
      exact ⟨fun h ↦ ⟨(mem_restrictRelName_iff.mp h).1, h⟩, fun h ↦ h.2⟩
  exact hEq ▸ hDef.sep_mem hZF.isTransitiveClass hZF.satisfiesComprehension hRM

theorem isDef_isRestrictRelName (hZF : M.IsZFModel) :
    M.StDef 5 (fun xs ↦ (xs 4).1 = restrictRelName (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1) :=
  (StDef.all ((StDef.of_mem 0 5).iff ((isDef_mem_restrictRelName hZF).relabel
    ![1, 2, 3, 4, 0]))).congr fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨fun hEq z ↦ by rw [hEq], fun hall ↦ ZFSet.ext fun z ↦ ?_⟩
      refine ⟨fun hz ↦ (hall ⟨z, hZF.isTransitiveClass.mem_of_mem (xs 4).2 hz⟩).mp hz,
        fun hz ↦ (hall ⟨z, hZF.isTransitiveClass.mem_of_mem (xs 3).2
          (mem_restrictRelName_iff.mp hz).1⟩).mpr hz⟩

/-- Conditionally trimmed order name: agrees with `restrictRelName P oneP θ R` below conditions
forcing `cccFormula`, and equals the indiscrete preorder `check (θ × θ)` below conditions forcing
`∼cccFormula`. -/
noncomputable def trimLeName (M : ZFClass.{u}) (P leP oneP θ R : ZFSet.{u}) : ZFSet.{u} :=
  let R' := restrictRelName P oneP θ R
  (((ZFSet.checkName oneP (θ.prod θ)).dom).prod P).sep fun z ↦
    ∃ a ∈ θ, ∃ b ∈ θ, ∃ p ∈ P,
      z = ZFSet.pair (ZFSet.checkName oneP (ZFSet.pair a b)) p ∧
      ((M.ForcesCCCOn P leP oneP p θ R' ∧
          ZFSet.StFrcsMem P leP p (ZFSet.checkName oneP (ZFSet.pair a b)) R') ∨
        M.ForcesNotCCCOn P leP oneP p θ R')

theorem trimLeName_def (M : ZFClass.{u}) (P leP oneP θ R : ZFSet.{u}) :
    M.trimLeName P leP oneP θ R =
      (((ZFSet.checkName oneP (θ.prod θ)).dom).prod P).sep fun z ↦
        ∃ a ∈ θ, ∃ b ∈ θ, ∃ p ∈ P,
          z = ZFSet.pair (ZFSet.checkName oneP (ZFSet.pair a b)) p ∧
          ((M.ForcesCCCOn P leP oneP p θ (restrictRelName P oneP θ R) ∧
              ZFSet.StFrcsMem P leP p (ZFSet.checkName oneP (ZFSet.pair a b))
                (restrictRelName P oneP θ R)) ∨
            M.ForcesNotCCCOn P leP oneP p θ (restrictRelName P oneP θ R)) := rfl

@[simp]
theorem mem_trimLeName_iff {P leP oneP θ R z : ZFSet.{u}} :
    z ∈ M.trimLeName P leP oneP θ R ↔
      ∃ a ∈ θ, ∃ b ∈ θ, ∃ p ∈ P,
        z = ZFSet.pair (ZFSet.checkName oneP (ZFSet.pair a b)) p ∧
        ((M.ForcesCCCOn P leP oneP p θ (restrictRelName P oneP θ R) ∧
            ZFSet.StFrcsMem P leP p (ZFSet.checkName oneP (ZFSet.pair a b))
              (restrictRelName P oneP θ R)) ∨
          M.ForcesNotCCCOn P leP oneP p θ (restrictRelName P oneP θ R)) := by
  rw [trimLeName_def, ZFSet.mem_sep]
  refine ⟨fun h ↦ h.2, fun ⟨a, ha, b, hb, p, hp, hz, hcond⟩ ↦ ⟨?_, a, ha, b, hb, p, hp, hz, hcond⟩⟩
  rw [hz]
  exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_dom_iff.mpr ⟨oneP, stM_checkName_iff.mpr
    ⟨ZFSet.pair a b, ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩, rfl⟩⟩, hp⟩

theorem isDef_mem_trimLeName (hZF : M.IsZFModel) :
    M.StDef 6 (fun xs ↦
      (xs 5).1 ∈ M.trimLeName (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1 (xs 4).1) := by
  have htr := hZF.isTransitiveClass
  have hrud := hZF.isRudimentaryClosed
  -- Vars: 0:R', 1:c, 2:ab, 3:p, 4:b, 5:a, 6:P, 7:leP, 8:oneP, 9:θ, 10:R, 11:z
  exact (StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
    (StDef.of_mem 5 9).and <| (StDef.of_mem 4 9).and <| (StDef.of_mem 3 6).and <|
    ((isDef_isPair htr).relabel ![5, 4, 2]).and <|
    ((isDef_isCheckName hZF).relabel ![8, 2, 1]).and <|
    ((isDef_isPair htr).relabel ![1, 3, 11]).and <|
    ((isDef_isRestrictRelName hZF).relabel ![6, 8, 9, 10, 0]).and <|
    ((((isDef_forcesCCCOn hZF).relabel ![6, 7, 8, 3, 9, 0]).and
      ((isDef_forcesMem hZF).relabel ![6, 7, 3, 1, 0])).or
      ((isDef_forcesNotCCCOn hZF).relabel ![6, 7, 8, 3, 9, 0]))).congr fun xs ↦ by
        simp only [mem_trimLeName_iff, Function.comp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        refine ⟨fun ⟨a, ha, b, hb, p, hp, hz, hcond⟩ ↦ ?_,
          fun ⟨a, b, p, ab, c, R', ha, hb, hp, hab, hc, hz, hR', hcond⟩ ↦
            ⟨a.1, ha, b.1, hb, p.1, hp, by rw [hz, hc, hab], by
              rwa [hR', hc, hab] at hcond⟩⟩
        have abM := hrud.pair_mem (htr.mem_of_mem (xs 3).2 ha) (htr.mem_of_mem (xs 3).2 hb)
        exact ⟨⟨a, htr.mem_of_mem (xs 3).2 ha⟩, ⟨b, htr.mem_of_mem (xs 3).2 hb⟩,
          ⟨p, htr.mem_of_mem (xs 0).2 hp⟩, ⟨ZFSet.pair a b, abM⟩,
          ⟨ZFSet.checkName (xs 2).1 (ZFSet.pair a b), hZF.stChckNam_mem (xs 2).2 abM⟩,
          ⟨_, hZF.restrictRelName_mem (xs 0).2 (xs 2).2 (xs 3).2 (xs 4).2⟩,
          ha, hb, hp, rfl, rfl, hz, rfl, hcond⟩

theorem IsZFModel.trimLeName_mem (hZF : M.IsZFModel) {P leP oneP θ R : ZFSet.{u}}
    (hPM : P ∈ M) (hlePM : leP ∈ M) (honePM : oneP ∈ M) (hθM : θ ∈ M) (hRM : R ∈ M) :
    M.trimLeName P leP oneP θ R ∈ M := by
  have hrud := hZF.isRudimentaryClosed
  let B := ((ZFSet.checkName oneP (θ.prod θ)).dom).prod P
  have hBM : B ∈ M := hrud.prod_mem
    (hZF.stDmMem (hZF.stChckNam_mem honePM (hrud.prod_mem hθM hθM))) hPM
  have hDef : M.StDef 1 (fun xs ↦ (xs 0).1 ∈ M.trimLeName P leP oneP θ R) :=
    (((((isDef_mem_trimLeName hZF).fix ⟨P, hPM⟩).fix ⟨leP, hlePM⟩).fix ⟨oneP, honePM⟩).fix
      ⟨θ, hθM⟩).fix ⟨R, hRM⟩
  have hEq : M.trimLeName P leP oneP θ R = B.sep (fun z ↦ z ∈ M.trimLeName P leP oneP θ R) :=
    ZFSet.ext fun z ↦ by
      rw [ZFSet.mem_sep]
      exact ⟨fun h ↦ ⟨(ZFSet.mem_sep.mp (trimLeName_def M P leP oneP θ R ▸ h)).1, h⟩,
        fun h ↦ h.2⟩
  exact hEq ▸ hDef.sep_mem hZF.isTransitiveClass hZF.satisfiesComprehension hBM

theorem isDef_isTrimLeName (hZF : M.IsZFModel) :
    M.StDef 6 (fun xs ↦
      (xs 5).1 = M.trimLeName (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1 (xs 4).1) :=
  (StDef.all ((StDef.of_mem 0 6).iff ((isDef_mem_trimLeName hZF).relabel
    ![1, 2, 3, 4, 5, 0]))).congr fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨fun hEq z ↦ by rw [hEq], fun hall ↦ ZFSet.ext fun z ↦ ?_⟩
      refine ⟨fun hz ↦ (hall ⟨z, hZF.isTransitiveClass.mem_of_mem (xs 5).2 hz⟩).mp hz,
        fun hz ↦ (hall ⟨z, hZF.isTransitiveClass.mem_of_mem
          (hZF.trimLeName_mem (xs 0).2 (xs 1).2 (xs 2).2 (xs 3).2 (xs 4).2) hz⟩).mpr hz⟩

/-- Below any condition `p₀` forcing `cccFormula` on `restrictRelName P oneP θ R`,
`trimLeName` is forced equal to `restrictRelName P oneP θ R`. -/
theorem forcesEq_trimLeName_of_forcesCCC (hZF : M.IsZFModel)
    {P leP oneP p₀ θ R : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset P leP oneP)
    (hPM : P ∈ M) (honePM : oneP ∈ M) (hθM : θ ∈ M) (hRM : R ∈ M)
    (hCCC : M.ForcesCCCOn P leP oneP p₀ θ (restrictRelName P oneP θ R)) :
    ZFSet.StFrcsEq P leP p₀ (M.trimLeName P leP oneP θ R) (restrictRelName P oneP θ R) := by
  have hR'M := hZF.restrictRelName_mem hPM honePM hθM hRM
  have hF : M.StFrcs P leP Empty.elim cccFormula p₀ _ :=
    (forcesCCCOn_iff hZF honePM hθM hR'M).mp hCCC
  have hp₀ : p₀ ∈ P := hF.mem_poset
  rw [ZFSet.stFrcsEq_iff]
  refine ⟨hp₀, fun σ s hmem _ q hq hqp₀ hqs ↦ ?_, fun σ s hmem _ q hq hqp₀ hqs ↦ ?_⟩
  · obtain ⟨a, _, b, _, p, _, hEq, hcond⟩ := mem_trimLeName_iff.mp hmem
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    rcases hcond with ⟨_, hFm⟩ | hNot
    · obtain ⟨r, hr, hrq, σ', s', hσ', hs', hrs', hEq'⟩ :=
        (ZFSet.stFrcsMem_iff.mp (hFm.mono hP hq hqs)).2 q hq (hP.2.2.1 q hq)
      exact ⟨r, hr, hrq, σ', s', hσ', hs', hrs', hEq'⟩
    · have hNotF := (forcesNotCCCOn_iff hZF honePM hθM hR'M).mp hNot
      exact ((stFrcs_not_iff.mp hNotF).2 q hq hqs (hF.mono hP hq hqp₀)).elim
  · obtain ⟨_, a, ha, b, hb, p, hp, hEq⟩ := mem_restrictRelName_iff.mp hmem
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    have hqCCC : M.ForcesCCCOn P leP oneP q θ (restrictRelName P oneP θ R) :=
      (forcesCCCOn_iff hZF honePM hθM hR'M).mpr (hF.mono hP hq hqp₀)
    have hqFm : ZFSet.StFrcsMem P leP q (ZFSet.checkName oneP (ZFSet.pair a b))
        (restrictRelName P oneP θ R) :=
      ZFSet.StFrcsMem.of_pair_mem hP hq hmem hp hqs (ZFSet.StFrcsEq.refl hP hq _)
    exact ⟨q, hq, hP.2.2.1 q hq, ZFSet.checkName oneP (ZFSet.pair a b), q,
      mem_trimLeName_iff.mpr ⟨a, ha, b, hb, q, hq, rfl, .inl ⟨hqCCC, hqFm⟩⟩,
      hq, hP.2.2.1 q hq, ZFSet.StFrcsEq.refl hP hq _⟩

/-- Below any condition `p₀` forcing `∼cccFormula` on `restrictRelName P oneP θ R`,
`trimLeName` is forced equal to the indiscrete preorder `check (θ × θ)`. -/
theorem forcesEq_trimLeName_of_forcesNotCCC (hZF : M.IsZFModel)
    {P leP oneP p₀ θ R : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset P leP oneP)
    (hPM : P ∈ M) (honePM : oneP ∈ M) (hθM : θ ∈ M) (hRM : R ∈ M)
    (hNot : M.ForcesNotCCCOn P leP oneP p₀ θ (restrictRelName P oneP θ R)) :
    ZFSet.StFrcsEq P leP p₀ (M.trimLeName P leP oneP θ R)
      (ZFSet.checkName oneP (θ.prod θ)) := by
  have hR'M := hZF.restrictRelName_mem hPM honePM hθM hRM
  have hNotF := (forcesNotCCCOn_iff hZF honePM hθM hR'M).mp hNot
  have hp₀ : p₀ ∈ P := hNotF.mem_poset
  rw [ZFSet.stFrcsEq_iff]
  refine ⟨hp₀, fun σ s hmem _ q hq _ _ ↦ ?_, fun σ s hmem _ q hq hqp₀ _ ↦ ?_⟩
  · obtain ⟨a, ha, b, hb, _, _, hEq, _⟩ := mem_trimLeName_iff.mp hmem
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    exact ⟨q, hq, hP.2.2.1 q hq, ZFSet.checkName oneP (ZFSet.pair a b), oneP,
      stM_checkName_iff.mpr ⟨ZFSet.pair a b, ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩, rfl⟩,
      hP.1, hP.2.2.2.2 q hq, ZFSet.StFrcsEq.refl hP hq _⟩
  · obtain ⟨z, hz, hEq⟩ := stM_checkName_iff.mp hmem
    obtain ⟨rfl, hEq1⟩ := ZFSet.pair_injective hEq
    obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hz
    have hqNot : M.ForcesNotCCCOn P leP oneP q θ (restrictRelName P oneP θ R) :=
      (forcesNotCCCOn_iff hZF honePM hθM hR'M).mpr (hNotF.mono hP hq hqp₀)
    exact ⟨q, hq, hP.2.2.1 q hq, ZFSet.checkName oneP (ZFSet.pair a b), q,
      mem_trimLeName_iff.mpr ⟨a, ha, b, hb, q, hq, rfl, .inr hqNot⟩,
      hq, hP.2.2.1 q hq, ZFSet.StFrcsEq.refl hP hq _⟩

/-- Unconditionally, `oneP` forces `cccFormula` for `trimLeName M P leP oneP θ R`. -/
theorem forces_cccFormula_trimLeName (hZF : M.IsZFModel)
    {P leP oneP θ R : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset P leP oneP)
    (hPM : P ∈ M) (hlePM : leP ∈ M) (honePM : oneP ∈ M)
    (hθM : θ ∈ M) (hRM : R ∈ M) (h0θ : (∅ : ZFSet.{u}) ∈ θ) :
    M.ForcesCCCOn P leP oneP oneP θ (M.trimLeName P leP oneP θ R) := by
  have hTM := hZF.trimLeName_mem hPM hlePM honePM hθM hRM
  have hR'M := hZF.restrictRelName_mem hPM honePM hθM hRM
  rw [forcesCCCOn_iff hZF honePM hθM hTM]
  refine StFrcs.dense hP hP.1 fun q hq _ ↦ ?_
  by_cases hex : ∃ r ∈ P, ZFSet.pair r q ∈ leP ∧
      M.ForcesCCCOn P leP oneP r θ (restrictRelName P oneP θ R)
  · obtain ⟨r, hr, hrq, hCCC⟩ := hex
    have hEq := forcesEq_trimLeName_of_forcesCCC hZF hP hPM honePM hθM hRM hCCC
    refine ⟨r, hr, hrq, StFrcs.congr hP (fun e ↦ Empty.elim e) (fun i ↦ ?_)
      ((forcesCCCOn_iff hZF honePM hθM hR'M).mp hCCC)⟩
    fin_cases i
    · exact ZFSet.StFrcsEq.refl hP hr _
    · exact hEq.symm
    · exact ZFSet.StFrcsEq.refl hP hr _
    · exact ZFSet.StFrcsEq.refl hP hr _
  · have hNot : M.ForcesNotCCCOn P leP oneP q θ (restrictRelName P oneP θ R) :=
      (forcesNotCCCOn_iff hZF honePM hθM hR'M).mpr ⟨hq, fun r hr hrq hF ↦
        hex ⟨r, hr, hrq, (forcesCCCOn_iff hZF honePM hθM hR'M).mpr hF⟩⟩
    have hEq := forcesEq_trimLeName_of_forcesNotCCC hZF hP hPM honePM hθM hRM hNot
    have hInd := (forces_cccFormula_indiscrete hZF hP hPM hlePM honePM hθM h0θ).mono
      hP hq (hP.2.2.2.2 q hq)
    refine ⟨q, hq, hP.2.2.1 q hq, StFrcs.congr hP (fun e ↦ Empty.elim e) (fun i ↦ ?_) hInd⟩
    fin_cases i
    · exact ZFSet.StFrcsEq.refl hP hq _
    · exact hEq.symm
    · exact ZFSet.StFrcsEq.refl hP hq _
    · exact ZFSet.StFrcsEq.refl hP hq _

end ZFClass
