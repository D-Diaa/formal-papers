/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.DenefDriesCube
import PaperLib.Analysis.AnalyticOMinimality.DenefDriesFlatten

/-!
# Denef–van den Dries Quantifier Elimination for $\mathbb{R}_{\mathrm{an}, D, {}^{-1}}$

Derives full quantifier elimination and completeness for the Denef–van den Dries theory
`FirstOrder.Language.anDivInvTheory` from `FirstOrder.Language.hasCubeElim_all` and projective
analytic term flattening (`DenefDriesFlatten`):

* `FirstOrder.Language.hasQuantifierElimination_anDivInvTheory`: full quantifier elimination for
  `anDivInvTheory`.
* `FirstOrder.Language.models_realExpansionTheory_anDivInv_of_anDivInvTheory`: completeness of
  `anDivInvTheory` with respect to `realExpansionTheory Real.anDivInvFamily`.
* `FirstOrder.Language.hasQuantifierElimination_realExpansionTheory_anDivInv`: quantifier
  elimination for the complete theory `realExpansionTheory Real.anDivInvFamily`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Structure Filter Topology

namespace FirstOrder.Language

section QuantifierElimination

attribute [local instance] anDivInvField anDivInvLinearOrder

private noncomputable def modeGuard {N : ℕ} (c : Fin N → Fin 3) :
    anDivInvLang.Formula (Fin N) :=
  BoundedFormula.listInf ((List.finRange N).map fun i ↦
    if c i = 0 then
      anLe (anConst (-1)) (Term.var (Sum.inl i)) ⊓ anLe (Term.var (Sum.inl i)) (anConst 1)
    else if c i = 1 then anLt (anConst 1) (Term.var (Sum.inl i))
    else anLt (Term.var (Sum.inl i)) (anConst (-1)))

private lemma isQF_modeGuard {N : ℕ} (c : Fin N → Fin 3) : (modeGuard c).IsQF := by
  refine isQF_listInf fun φ hφ ↦ ?_
  rcases List.mem_map.mp hφ with ⟨i, _, rfl⟩
  split_ifs
  · exact (isQF_anLe _ _).inf (isQF_anLe _ _)
  · exact isQF_anLt _ _
  · exact isQF_anLt _ _

private noncomputable def modeEncode {N : ℕ} (c : Fin N → Fin 3) :
    Fin N → anDivInvLang.Term (Fin N) := fun i ↦
  if c i = 0 then Term.var i
  else if c i = 1 then anInv (Term.var i)
  else anNeg (anInv (Term.var i))

private lemma realize_modeGuard_iff {N : ℕ} (c : Fin N → Fin 3)
    (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory] (z : Fin N → M) :
    Formula.Realize (modeGuard c) z ↔
      ∀ i : Fin N, if c i = 0 then -1 ≤ z i ∧ z i ≤ 1
        else if c i = 1 then 1 < z i else z i < -1 := by
  simp only [modeGuard, Formula.Realize, BoundedFormula.realize_listInf, List.mem_map,
    List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff]
  refine forall_congr' fun i ↦ ?_
  split_ifs <;> simp [anDivInv_realize_anLe, anDivInv_realize_anLt, anDivInv_realize_anConst_one,
    anDivInv_realize_anConst_neg_one]

private lemma modeEncode_props {N : ℕ} {c : Fin N → Fin 3}
    {M : Type*} [anDivInvLang.Structure M] [M ⊨ anDivInvTheory] {z : Fin N → M}
    (hg : Formula.Realize (modeGuard c) z) :
    let u : Fin N → M := fun i ↦ (modeEncode c i).realize z
    InUnitCubeM M u ∧ OuterPos c u ∧ decodeCoord c u = z := by
  have _ : IsStrictOrderedRing M := anDivInvIsStrictOrderedRing M
  have hgi := (realize_modeGuard_iff c M z).mp hg
  refine ⟨fun i ↦ ?_, fun i hne ↦ ?_, funext fun i ↦ ?_⟩
  · have hi := hgi i
    by_cases h0 : c i = 0
    · simp only [h0, ↓reduceIte, modeEncode, Term.realize_var] at hi ⊢; exact hi
    · by_cases h1 : c i = 1
      · simp only [h1, Fin.reduceEq, ↓reduceIte, modeEncode, anDivInv_realize_anInv,
          Term.realize_var] at hi ⊢
        have hpos : 0 < (z i)⁻¹ := inv_pos.mpr (by linarith)
        have hle1 : (z i)⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).mpr hi.le
        exact ⟨by linarith, hle1⟩
      · simp only [h0, h1, ↓reduceIte, modeEncode, anDivInv_realize_anNeg,
          anDivInv_realize_anInv, Term.realize_var] at hi ⊢
        have hneg : 1 < -(z i) := by linarith
        have hpos : 0 < -(z i)⁻¹ := by rw [← inv_neg]; exact inv_pos.mpr (by linarith)
        have hle1 : -(z i)⁻¹ ≤ 1 := by
          rw [← inv_neg]; exact (inv_le_one₀ (by linarith)).mpr hneg.le
        exact ⟨by linarith, hle1⟩
  · have hi := hgi i
    by_cases h0 : c i = 0
    · exact (hne h0).elim
    · by_cases h1 : c i = 1
      · simp only [h1, Fin.reduceEq, ↓reduceIte, modeEncode, anDivInv_realize_anInv,
          Term.realize_var] at hi ⊢
        exact inv_pos.mpr (by linarith)
      · simp only [h0, h1, ↓reduceIte, modeEncode, anDivInv_realize_anNeg,
          anDivInv_realize_anInv, Term.realize_var] at hi ⊢
        rw [← inv_neg]; exact inv_pos.mpr (by linarith)
  · change (if c i = 0 then (modeEncode c i).realize z else
      if c i = 1 then ((modeEncode c i).realize z)⁻¹ else -((modeEncode c i).realize z)⁻¹) = z i
    dsimp only [modeEncode]
    by_cases h0 : c i = 0
    · simp [h0]
    · by_cases h1 : c i = 1
      · simp [h1, anDivInv_realize_anInv]
      · simp [h0, h1, anDivInv_realize_anNeg, anDivInv_realize_anInv]

/-- Eliminate one existential variable from a finite system of term equations and strict positivity
inequalities over `Fin (N + 1)` uniformly across all models of `anDivInvTheory`. -/
private lemma exists_qf_elim_clause {N r₁ r₂ : ℕ}
    (eqTs : Fin r₁ → anDivInvLang.Term (Fin (N + 1)))
    (posTs : Fin r₂ → anDivInvLang.Term (Fin (N + 1))) :
    ∃ χ : anDivInvLang.Formula (Fin N), χ.IsQF ∧
      ∀ (M : Type) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory] (z : Fin N → M),
        Formula.Realize χ z ↔
          ∃ x : M,
            (∀ α, (eqTs α).realize (Fin.snoc z x) = 0) ∧
            (∀ β, 0 < (posTs β).realize (Fin.snoc z x)) := by
  classical
  let allTs : Fin (r₁ + r₂) → anDivInvLang.Term (Fin (N + 1)) := Fin.addCases eqTs posTs
  have hmode : ∀ c : Fin (N + 1) → Fin 3,
      let cF : Fin N → Fin 3 := fun i ↦ c i.castSucc
      let cx : Fin 3 := c (Fin.last N)
      ∃ ψc : anDivInvLang.Formula (Fin N), ψc.IsQF ∧
        ∀ (M : Type) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory] (u : Fin N → M),
          InUnitCubeM M u → OuterPos cF u →
          (Formula.Realize ψc u ↔
            ∃ v : M, (-1 ≤ v ∧ v ≤ 1) ∧ (cx ≠ 0 → 0 < v) ∧
              let uv : Fin (N + 1) → M := Fin.snoc u v
              (∀ α, (eqTs α).realize (decodeCoord c uv) = 0) ∧
              (∀ β, 0 < (posTs β).realize (decodeCoord c uv))) := by
    intro c cF cx
    obtain ⟨TBs, hTBs⟩ := exists_tupleRep_of_projReps c allTs (fun j ↦ exists_projRep c (allTs j))
    have htb_elim : ∀ tb : TupleBranch (N + 1) (r₁ + r₂),
        ∃ ψ : anDivInvLang.Formula (Fin N), ψ.IsQF ∧
          ∀ (M : Type) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory] (u : Fin N → M),
            InUnitCubeM M u →
            (Formula.Realize ψ u ↔
              ∃ (v : M) (w : Fin tb.m → M), (-1 ≤ v ∧ v ≤ 1) ∧ (cx ≠ 0 → 0 < v) ∧
                tb.Satisfies M (Fin.snoc u v) w ∧
                (∀ α, evalAn M (tb.nums (Fin.castAdd r₂ α)) (tb.hnums _)
                  (Fin.append (Fin.snoc u v) w) = 0) ∧
                (∀ β, 0 < evalAn M (tb.nums (Fin.natAdd r₁ β)) (tb.hnums _)
                  (Fin.append (Fin.snoc u v) w))) := by
      intro tb
      let reidx : Fin ((N + 1) + tb.m) → Fin (N + (1 + tb.m)) :=
        Fin.cast (Nat.add_assoc N 1 tb.m)
      have hreidx_app : ∀ {α : Type} (u : Fin N → α) (v : α) (w : Fin tb.m → α),
          (fun i ↦ Fin.append u (Fin.append ![v] w) (reidx i)) =
            Fin.append (Fin.snoc u v) w := fun u v w ↦ by
        ext i
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
        · refine Fin.lastCases ?_ (fun a' ↦ ?_) a
          · have heq : reidx (Fin.castAdd tb.m (Fin.last N)) = Fin.natAdd N (Fin.castAdd tb.m 0) :=
              by ext; simp [reidx]
            rw [heq, Fin.append_right, Fin.append_left, Fin.append_left, Fin.snoc_last]; rfl
          · have heq : reidx (Fin.castAdd tb.m a'.castSucc) = Fin.castAdd (1 + tb.m) a' := by
              ext; simp [reidx]
            rw [heq, Fin.append_left, Fin.append_left, Fin.snoc_castSucc]
        · have heq : reidx (Fin.natAdd (N + 1) b) = Fin.natAdd N (Fin.natAdd 1 b) := by
            ext; simp [reidx]; omega
          rw [heq, Fin.append_right, Fin.append_right, Fin.append_right]
      let eqF : Fin (tb.rEq + r₁) → (Fin (N + (1 + tb.m)) → ℝ) → ℝ :=
        Fin.addCases
          (fun α p ↦ tb.fEq α (fun i ↦ p (reidx i)))
          (fun α p ↦ tb.nums (Fin.castAdd r₂ α) (fun i ↦ p (reidx i)))
      have heqF : ∀ i, AnalyticOnNhd ℝ (eqF i) (Real.unitCube (N + (1 + tb.m))) :=
        Fin.addCases
          (fun α ↦ by simpa only [eqF, Fin.addCases_left] using
            analyticOnNhd_comp_coord (tb.hfEq α) reidx)
          (fun α ↦ by simpa only [eqF, Fin.addCases_right] using
            analyticOnNhd_comp_coord (tb.hnums (Fin.castAdd r₂ α)) reidx)
      let vxFun : (Fin (N + (1 + tb.m)) → ℝ) → ℝ :=
        if cx = 0 then fun _ ↦ 1 else fun p ↦ p (Fin.natAdd N (Fin.castAdd tb.m 0))
      have hvxFun : AnalyticOnNhd ℝ vxFun (Real.unitCube (N + (1 + tb.m))) := by
        dsimp only [vxFun]; split_ifs
        · exact analyticOnNhd_const
        · exact analyticOnNhd_proj_unitCube _
      let posF0 : Fin (tb.rPos + (r₁ + r₂)) → (Fin (N + (1 + tb.m)) → ℝ) → ℝ :=
        Fin.addCases
          (fun β p ↦ tb.fPos β (fun i ↦ p (reidx i)))
          (fun j p ↦ tb.dens j (fun i ↦ p (reidx i)))
      have hposF0 : ∀ i, AnalyticOnNhd ℝ (posF0 i) (Real.unitCube (N + (1 + tb.m))) :=
        Fin.addCases
          (fun β ↦ by simpa only [posF0, Fin.addCases_left] using
            analyticOnNhd_comp_coord (tb.hfPos β) reidx)
          (fun j ↦ by simpa only [posF0, Fin.addCases_right] using
            analyticOnNhd_comp_coord (tb.hdens j) reidx)
      let posF1 : Fin ((tb.rPos + (r₁ + r₂)) + r₂) → (Fin (N + (1 + tb.m)) → ℝ) → ℝ :=
        Fin.addCases posF0 (fun β p ↦ tb.nums (Fin.natAdd r₁ β) (fun i ↦ p (reidx i)))
      have hposF1 : ∀ i, AnalyticOnNhd ℝ (posF1 i) (Real.unitCube (N + (1 + tb.m))) :=
        Fin.addCases
          (fun i ↦ by simpa only [posF1, Fin.addCases_left] using hposF0 i)
          (fun β ↦ by simpa only [posF1, Fin.addCases_right] using
            analyticOnNhd_comp_coord (tb.hnums (Fin.natAdd r₁ β)) reidx)
      let posF : Fin (((tb.rPos + (r₁ + r₂)) + r₂) + 1) → (Fin (N + (1 + tb.m)) → ℝ) → ℝ :=
        Fin.addCases posF1 (fun _ ↦ vxFun)
      have hposF : ∀ i, AnalyticOnNhd ℝ (posF i) (Real.unitCube (N + (1 + tb.m))) :=
        Fin.addCases
          (fun i ↦ by simpa only [posF, Fin.addCases_left] using hposF1 i)
          (fun _ ↦ by simpa only [posF, Fin.addCases_right] using hvxFun)
      obtain ⟨ψ, hψ_qf, hψ_iff⟩ := hasCubeElim_all (1 + tb.m) N _ _ eqF posF heqF hposF
      refine ⟨ψ, hψ_qf, fun M _ _ u hu ↦ ?_⟩
      have _ : IsStrictOrderedRing M := anDivInvIsStrictOrderedRing M
      rw [hψ_iff M u hu]
      have hcomp_re : ∀ (f : (Fin ((N + 1) + tb.m) → ℝ) → ℝ)
          (hf : AnalyticOnNhd ℝ f (Real.unitCube ((N + 1) + tb.m)))
          (v : M) (w : Fin tb.m → M),
          (-1 ≤ v ∧ v ≤ 1) → InUnitCubeM M w →
          evalAn M (fun p ↦ f (fun i ↦ p (reidx i))) (analyticOnNhd_comp_coord hf reidx)
            (Fin.append u (Fin.append ![v] w)) = evalAn M f hf (Fin.append (Fin.snoc u v) w) :=
        fun f hf v w hv hw ↦ by
          have hv1 : InUnitCubeM M (![v] : Fin 1 → M) := fun i ↦ by fin_cases i; exact hv
          have huv := inUnitCubeM_append.mpr ⟨hu, inUnitCubeM_append.mpr ⟨hv1, hw⟩⟩
          exact (evalAn_comp_coord hf reidx M huv).trans (congrArg _ (hreidx_app u v w))
      constructor
      · rintro ⟨vw, hvw, hE, hP⟩
        let v : M := vw (Fin.castAdd tb.m 0)
        let w : Fin tb.m → M := fun j ↦ vw (Fin.natAdd 1 j)
        have hvw_eq : Fin.append ![v] w = vw := by
          ext i
          refine Fin.addCases (fun a ↦ by fin_cases a; simp [v]) (fun _ ↦ by simp [w]) i
        rw [← hvw_eq] at hvw hE hP
        obtain ⟨hv1, hw⟩ := inUnitCubeM_append.mp hvw
        have hv : -1 ≤ v ∧ v ≤ 1 := hv1 0
        have huv := inUnitCubeM_append.mpr ⟨hu, hvw⟩
        refine ⟨v, w, hv, ?_, ⟨hw, fun α ↦ ?_, fun β ↦ ?_, fun j ↦ ?_⟩, fun α ↦ ?_, fun β ↦ ?_⟩
        · intro hcx
          have hp := hP (Fin.natAdd ((tb.rPos + (r₁ + r₂)) + r₂) 0)
          rw [evalAn_addCases_right hposF (fun _ ↦ hvxFun) M huv,
            evalAn_congr_of_eqOn hvxFun
              (analyticOnNhd_proj_unitCube (Fin.natAdd N (Fin.castAdd tb.m 0)))
              (fun _ _ ↦ by simp [vxFun, hcx]) M huv,
            evalAn_proj (Fin.natAdd N (Fin.castAdd tb.m 0)) M huv, Fin.append_right,
            Fin.append_left] at hp
          exact hp
        · have h := hE (Fin.castAdd r₁ α)
          rw [evalAn_addCases_left heqF (fun a ↦ analyticOnNhd_comp_coord (tb.hfEq a) reidx) M huv,
            hcomp_re _ (tb.hfEq α) v w hv hw] at h
          exact h
        · have h := hP (Fin.castAdd 1 (Fin.castAdd r₂ (Fin.castAdd (r₁ + r₂) β)))
          rw [evalAn_addCases_left hposF hposF1 M huv, evalAn_addCases_left hposF1 hposF0 M huv,
            evalAn_addCases_left hposF0 (fun b ↦ analyticOnNhd_comp_coord (tb.hfPos b) reidx) M huv,
            hcomp_re _ (tb.hfPos β) v w hv hw] at h
          exact h
        · have h := hP (Fin.castAdd 1 (Fin.castAdd r₂ (Fin.natAdd tb.rPos j)))
          rw [evalAn_addCases_left hposF hposF1 M huv, evalAn_addCases_left hposF1 hposF0 M huv,
            evalAn_addCases_right hposF0 (fun b ↦ analyticOnNhd_comp_coord (tb.hdens b) reidx)
              M huv, hcomp_re _ (tb.hdens j) v w hv hw] at h
          exact h
        · have h := hE (Fin.natAdd tb.rEq α)
          rw [evalAn_addCases_right heqF
              (fun a ↦ analyticOnNhd_comp_coord (tb.hnums (Fin.castAdd r₂ a)) reidx) M huv,
            hcomp_re _ (tb.hnums (Fin.castAdd r₂ α)) v w hv hw] at h
          exact h
        · have h := hP (Fin.castAdd 1 (Fin.natAdd (tb.rPos + (r₁ + r₂)) β))
          rw [evalAn_addCases_left hposF hposF1 M huv,
            evalAn_addCases_right hposF1
              (fun b ↦ analyticOnNhd_comp_coord (tb.hnums (Fin.natAdd r₁ b)) reidx) M huv,
            hcomp_re _ (tb.hnums (Fin.natAdd r₁ β)) v w hv hw] at h
          exact h
      · rintro ⟨v, w, hv, hvpos, ⟨hw, heq₁, hpos₁, hden₁⟩, hnumE, hnumP⟩
        have hv1 : InUnitCubeM M (![v] : Fin 1 → M) := fun i ↦ by fin_cases i; exact hv
        have hvw : InUnitCubeM M (Fin.append ![v] w) := inUnitCubeM_append.mpr ⟨hv1, hw⟩
        have huv := inUnitCubeM_append.mpr ⟨hu, hvw⟩
        refine ⟨Fin.append ![v] w, hvw, fun i ↦ ?_, fun i ↦ ?_⟩
        · refine Fin.addCases (fun α ↦ ?_) (fun α ↦ ?_) i
          · rw [evalAn_addCases_left heqF (fun a ↦ analyticOnNhd_comp_coord (tb.hfEq a) reidx)
                M huv, hcomp_re _ (tb.hfEq α) v w hv hw]
            exact heq₁ α
          · rw [evalAn_addCases_right heqF
                (fun a ↦ analyticOnNhd_comp_coord (tb.hnums (Fin.castAdd r₂ a)) reidx) M huv,
              hcomp_re _ (tb.hnums (Fin.castAdd r₂ α)) v w hv hw]
            exact hnumE α
        · refine Fin.addCases (fun j₁ ↦ ?_) (fun _ ↦ ?_) i
          · rw [evalAn_addCases_left hposF hposF1 M huv]
            refine Fin.addCases (fun j₃ ↦ ?_) (fun β ↦ ?_) j₁
            · rw [evalAn_addCases_left hposF1 hposF0 M huv]
              refine Fin.addCases (fun β ↦ ?_) (fun j ↦ ?_) j₃
              · rw [evalAn_addCases_left hposF0
                    (fun b ↦ analyticOnNhd_comp_coord (tb.hfPos b) reidx) M huv,
                  hcomp_re _ (tb.hfPos β) v w hv hw]
                exact hpos₁ β
              · rw [evalAn_addCases_right hposF0
                    (fun b ↦ analyticOnNhd_comp_coord (tb.hdens b) reidx) M huv,
                  hcomp_re _ (tb.hdens j) v w hv hw]
                exact hden₁ j
            · rw [evalAn_addCases_right hposF1
                  (fun b ↦ analyticOnNhd_comp_coord (tb.hnums (Fin.natAdd r₁ b)) reidx) M huv,
                hcomp_re _ (tb.hnums (Fin.natAdd r₁ β)) v w hv hw]
              exact hnumP β
          · rw [evalAn_addCases_right hposF (fun _ ↦ hvxFun) M huv]
            by_cases hcx : cx = 0
            · rw [evalAn_congr_of_eqOn hvxFun (analyticOnNhd_const (v := (1 : ℝ)))
                (fun _ _ ↦ by simp [vxFun, hcx]) M huv,
                evalAn_const 1 analyticOnNhd_const M huv, map_one]
              exact zero_lt_one
            · rw [evalAn_congr_of_eqOn hvxFun
                (analyticOnNhd_proj_unitCube (Fin.natAdd N (Fin.castAdd tb.m 0)))
                (fun _ _ ↦ by simp [vxFun, hcx]) M huv,
                evalAn_proj (Fin.natAdd N (Fin.castAdd tb.m 0)) M huv,
                Fin.append_right, Fin.append_left]
              exact hvpos hcx
    choose ψtb hψtb_qf hψtb_iff using htb_elim
    refine ⟨BoundedFormula.listSup (TBs.map ψtb), isQF_listSup fun φ hφ ↦ by
        rcases List.mem_map.mp hφ with ⟨tb, _, rfl⟩; exact hψtb_qf tb,
      fun M _ _ u hu hmv ↦ ?_⟩
    have _ : IsStrictOrderedRing M := anDivInvIsStrictOrderedRing M
    simp only [Formula.Realize, BoundedFormula.realize_listSup, List.mem_map,
      exists_exists_and_eq_and]
    constructor
    · rintro ⟨tb, htb, hreal⟩
      obtain ⟨v, w, hv, hvpos, hsat, hnumE, hnumP⟩ := (hψtb_iff tb M u hu).mp hreal
      have huv_cube : InUnitCubeM M (Fin.snoc u v) :=
        Fin.lastCases (by simpa only [Fin.snoc_last] using hv)
          (fun i ↦ by simpa only [Fin.snoc_castSucc] using hu i)
      have huv_mv : OuterPos c (Fin.snoc u v) :=
        Fin.lastCases (fun hne ↦ by simpa only [Fin.snoc_last] using hvpos hne)
          (fun i hne ↦ by simpa only [Fin.snoc_castSucc] using hmv i hne)
      have hfun := (hTBs M (Fin.snoc u v) huv_cube huv_mv).2 tb htb w hsat
      refine ⟨v, hv, hvpos, fun α ↦ ?_, fun β ↦ ?_⟩
      · have h := hfun (Fin.castAdd r₂ α)
        simp only [allTs, Fin.addCases_left] at h
        rw [hnumE α] at h
        exact (mul_eq_zero.mp h.symm).resolve_right (hsat.2.2.2 (Fin.castAdd r₂ α)).ne'
      · have h := hfun (Fin.natAdd r₁ β)
        simp only [allTs, Fin.addCases_right] at h
        have hp := hnumP β; rw [h] at hp
        exact pos_of_mul_pos_left hp (hsat.2.2.2 (Fin.natAdd r₁ β)).le
    · rintro ⟨v, hv, hvpos, heqV, hposV⟩
      have huv_cube : InUnitCubeM M (Fin.snoc u v) :=
        Fin.lastCases (by simpa only [Fin.snoc_last] using hv)
          (fun i ↦ by simpa only [Fin.snoc_castSucc] using hu i)
      have huv_mv : OuterPos c (Fin.snoc u v) :=
        Fin.lastCases (fun hne ↦ by simpa only [Fin.snoc_last] using hvpos hne)
          (fun i hne ↦ by simpa only [Fin.snoc_castSucc] using hmv i hne)
      obtain ⟨⟨tb, htb, w, hsat⟩, hfun⟩ := hTBs M (Fin.snoc u v) huv_cube huv_mv
      refine ⟨tb, htb, (hψtb_iff tb M u hu).mpr ⟨v, w, hv, hvpos, hsat, fun α ↦ ?_, fun β ↦ ?_⟩⟩
      · have h := hfun tb htb w hsat (Fin.castAdd r₂ α)
        simp only [allTs, Fin.addCases_left] at h
        rw [h, heqV α, zero_mul]
      · have h := hfun tb htb w hsat (Fin.natAdd r₁ β)
        simp only [allTs, Fin.addCases_right] at h
        rw [h]
        exact mul_pos (hposV β) (hsat.2.2.2 (Fin.natAdd r₁ β))
  choose ψc hψc_qf hψc_iff using hmode
  let eC := Fintype.equivFin (Fin (N + 1) → Fin 3)
  let piece : (Fin (N + 1) → Fin 3) → anDivInvLang.Formula (Fin N) := fun c ↦
    let cF : Fin N → Fin 3 := fun i ↦ c i.castSucc
    modeGuard cF ⊓ (ψc c).subst (modeEncode cF)
  let χ : anDivInvLang.Formula (Fin N) :=
    BoundedFormula.listSup ((List.finRange (Fintype.card (Fin (N + 1) → Fin 3))).map
      fun k ↦ piece (eC.symm k))
  have hχ_qf : χ.IsQF := isQF_listSup fun φ hφ ↦ by
    rcases List.mem_map.mp hφ with ⟨k, _, rfl⟩
    exact (isQF_modeGuard _).inf (isQF_subst (hψc_qf _) _)
  refine ⟨χ, hχ_qf, fun M _ _ z ↦ ?_⟩
  have _ : IsStrictOrderedRing M := anDivInvIsStrictOrderedRing M
  simp only [χ, Formula.Realize, BoundedFormula.realize_listSup, List.mem_map,
    List.mem_finRange, true_and, exists_exists_eq_and]
  constructor
  · rintro ⟨k, hreal⟩
    let c := eC.symm k
    let cF : Fin N → Fin 3 := fun i ↦ c i.castSucc
    simp only [piece, BoundedFormula.realize_inf, BoundedFormula.realize_subst] at hreal
    obtain ⟨hguard, hsub⟩ := hreal
    obtain ⟨hu_cube, hu_mv, hu_dec⟩ := modeEncode_props hguard
    let u : Fin N → M := fun i ↦ (modeEncode cF i).realize z
    obtain ⟨v, hv, hvpos, hE, hP⟩ := (hψc_iff c M u hu_cube hu_mv).mp hsub
    let x : M := if c (Fin.last N) = 0 then v else if c (Fin.last N) = 1 then v⁻¹ else -v⁻¹
    have hdec_eq : decodeCoord c (Fin.snoc u v) = Fin.snoc z x := by
      ext i
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · rw [decodeCoord_apply]; dsimp only [x]; simp
      · have := congrFun hu_dec i'
        rw [decodeCoord_apply] at this ⊢
        simpa only [cF, Fin.snoc_castSucc] using this
    rw [hdec_eq] at hE hP
    exact ⟨x, hE, hP⟩
  · rintro ⟨x, hE, hP⟩
    let cF : Fin N → Fin 3 := fun i ↦
      if -1 ≤ z i ∧ z i ≤ 1 then 0 else if 1 < z i then 1 else 2
    let cx : Fin 3 := if -1 ≤ x ∧ x ≤ 1 then 0 else if 1 < x then 1 else 2
    let c : Fin (N + 1) → Fin 3 := Fin.snoc cF cx
    have hguard : Formula.Realize (modeGuard cF) z :=
      (realize_modeGuard_iff cF M z).mpr fun i ↦ by
        dsimp only [cF]
        by_cases h0 : -1 ≤ z i ∧ z i ≤ 1
        · simp [h0]
        · by_cases h1 : 1 < z i
          · simp [h0, h1]
          · simp only [h0, h1, ↓reduceIte, Fin.reduceEq]
            rcases lt_or_ge (z i) (-1) with hlt | hge
            · exact hlt
            · exfalso; exact h0 ⟨hge, le_of_not_gt h1⟩
    obtain ⟨hu_cube, hu_mv, hu_dec⟩ := modeEncode_props hguard
    let u : Fin N → M := fun i ↦ (modeEncode cF i).realize z
    let v : M := if -1 ≤ x ∧ x ≤ 1 then x else if 1 < x then x⁻¹ else -x⁻¹
    have hv : (-1 ≤ v ∧ v ≤ 1) ∧ (cx ≠ 0 → 0 < v) ∧
        (if cx = 0 then v else if cx = 1 then v⁻¹ else -v⁻¹) = x := by
      dsimp only [v, cx]
      by_cases h0 : -1 ≤ x ∧ x ≤ 1
      · simp [h0]
      · by_cases h1 : 1 < x
        · simp only [h0, h1, ↓reduceIte, Fin.reduceEq, inv_inv]
          have hp : 0 < x⁻¹ := inv_pos.mpr (by linarith)
          have hle : x⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).mpr h1.le
          exact ⟨⟨by linarith, hle⟩, fun _ ↦ hp, trivial⟩
        · have hlt : x < -1 := by
            rcases lt_or_ge x (-1) with h | h
            · exact h
            · exfalso; exact h0 ⟨h, le_of_not_gt h1⟩
          simp only [h0, h1, ↓reduceIte, Fin.reduceEq, inv_neg, neg_neg, inv_inv]
          have hp : 0 < -x⁻¹ := by rw [← inv_neg]; exact inv_pos.mpr (by linarith)
          have hle : -x⁻¹ ≤ 1 := by
            rw [← inv_neg]; exact (inv_le_one₀ (by linarith)).mpr (by linarith)
          exact ⟨⟨by linarith, hle⟩, fun _ ↦ hp, trivial⟩
    have hdec_eq : decodeCoord c (Fin.snoc u v) = Fin.snoc z x := by
      ext i
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · rw [decodeCoord_apply]; dsimp only [c]; simp only [Fin.snoc_last]; exact hv.2.2
      · have := congrFun hu_dec i'
        rw [decodeCoord_apply] at this ⊢
        simpa only [c, Fin.snoc_castSucc] using this
    have hcF : (fun i ↦ c i.castSucc) = cF := funext fun i ↦ by simp [c]
    refine ⟨eC c, ?_⟩
    simp only [eC.symm_apply_apply, piece, hcF, BoundedFormula.realize_inf,
      BoundedFormula.realize_subst]
    refine ⟨hguard, (hψc_iff c M u hu_cube (by rwa [hcF])).mpr ⟨v, hv.1, ?_, ?_, ?_⟩⟩
    · simpa only [c, Fin.snoc_last] using hv.2.1
    · rwa [hdec_eq]
    · rwa [hdec_eq]

private def packVar (k n : ℕ) : Fin k ⊕ Fin (n + 1) → Fin (k + n + 1)
  | Sum.inl i => (Fin.castAdd n i).castSucc
  | Sum.inr j => Fin.lastCases (Fin.last (k + n)) (fun j' ↦ (Fin.natAdd k j').castSucc) j

private lemma snoc_append_comp_packVar {α : Type*} {k n : ℕ}
    (v : Fin k → α) (xs : Fin n → α) (x : α) :
    Fin.snoc (Fin.append v xs) x ∘ packVar k n = Sum.elim v (Fin.snoc xs x) := by
  ext (i | j)
  · simp [packVar]
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp [packVar]
    · dsimp only [Function.comp_apply, packVar, Sum.elim_inr]
      rw [Fin.lastCases_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.append_right]

/-- Convert a finite conjunction of literals in `anDivInvLang` over `Fin k ⊕ Fin (n + 1)` into a
finite list of `(eqTs, posTs)` clauses over `Fin (k + n + 1)`. -/
private lemma exists_clause_dnf_of_literals {k n : ℕ}
    (l : List (anDivInvLang.BoundedFormula (Fin k) (n + 1)))
    (hl : ∀ δ ∈ l, δ.IsLiteral) :
    ∃ clauses : List (List (anDivInvLang.Term (Fin (k + n + 1))) ×
        List (anDivInvLang.Term (Fin (k + n + 1)))),
      ∀ (M : Type) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
        (v : Fin k → M) (xs : Fin n → M) (x : M),
        (BoundedFormula.listInf l).Realize v (Fin.snoc xs x) ↔
          ∃ cl ∈ clauses,
            (∀ t ∈ cl.1, t.realize (Fin.snoc (Fin.append v xs) x) = 0) ∧
            (∀ t ∈ cl.2, 0 < t.realize (Fin.snoc (Fin.append v xs) x)) := by
  have hlit : ∀ δ : anDivInvLang.BoundedFormula (Fin k) (n + 1), δ.IsLiteral →
      ∃ cls : List (List (anDivInvLang.Term (Fin (k + n + 1))) ×
          List (anDivInvLang.Term (Fin (k + n + 1)))),
        ∀ (M : Type) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
          (v : Fin k → M) (xs : Fin n → M) (x : M),
          δ.Realize v (Fin.snoc xs x) ↔
            ∃ cl ∈ cls,
              (∀ t ∈ cl.1, t.realize (Fin.snoc (Fin.append v xs) x) = 0) ∧
              (∀ t ∈ cl.2, 0 < t.realize (Fin.snoc (Fin.append v xs) x)) := by
    intro δ hδ
    let pk := packVar k n
    have hrel_t : ∀ (t : anDivInvLang.Term (Fin k ⊕ Fin (n + 1)))
        (M : Type) [anDivInvLang.Structure M] (v : Fin k → M) (xs : Fin n → M) (x : M),
        (t.relabel pk).realize (Fin.snoc (Fin.append v xs) x) =
          t.realize (Sum.elim v (Fin.snoc xs x)) := fun t M _ v xs x ↦ by
      rw [Term.realize_relabel, snoc_append_comp_packVar]
    rcases hδ with hA | ⟨ψ, hA, rfl⟩
    · rcases hA with ⟨t₁, t₂⟩ | ⟨R, ts⟩
      · refine ⟨[([anSub (t₁.relabel pk) (t₂.relabel pk)], [])], fun M _ _ v xs x ↦ ?_⟩
        have _ : IsStrictOrderedRing M := anDivInvIsStrictOrderedRing M
        simp only [BoundedFormula.realize_bdEqual, List.mem_singleton, exists_eq_left,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_eq,
          anDivInv_realize_anSub, hrel_t, sub_eq_zero]
      · cases R
        refine ⟨[([anSub ((ts 1).relabel pk) ((ts 0).relabel pk)], []),
            ([], [anSub ((ts 1).relabel pk) ((ts 0).relabel pk)])], fun M _ _ v xs x ↦ ?_⟩
        have _ : IsStrictOrderedRing M := anDivInvIsStrictOrderedRing M
        have hr : (Relations.boundedFormula (L := anDivInvLang) RealExpansionRel.leSym
            ts).Realize v (Fin.snoc xs x) ↔
            (ts 0).realize (Sum.elim v (Fin.snoc xs x)) ≤
              (ts 1).realize (Sum.elim v (Fin.snoc xs x)) := by
          refine BoundedFormula.realize_rel.trans ?_
          rw [← anDivInv_relMap_le M]
          change RelMap (L := anDivInvLang) (leSymb : anDivInvLang.Relations 2) _ ↔ _
          refine iff_of_eq (congrArg _ ?_)
          ext i; fin_cases i <;> rfl
        rw [hr, le_iff_eq_or_lt]
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
          IsEmpty.forall_iff, implies_true, and_true, true_and, forall_eq,
          anDivInv_realize_anSub, hrel_t, sub_eq_zero, sub_pos]
        exact ⟨fun h ↦ h.elim (fun he ↦ Or.inl he.symm) Or.inr,
          fun h ↦ h.elim (fun he ↦ Or.inl he.symm) Or.inr⟩
    · rcases hA with ⟨t₁, t₂⟩ | ⟨R, ts⟩
      · refine ⟨[([], [anSub (t₁.relabel pk) (t₂.relabel pk)]),
            ([], [anSub (t₂.relabel pk) (t₁.relabel pk)])], fun M _ _ v xs x ↦ ?_⟩
        have _ : IsStrictOrderedRing M := anDivInvIsStrictOrderedRing M
        simp only [BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, List.mem_cons,
          List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
          IsEmpty.forall_iff, implies_true, true_and, forall_eq, anDivInv_realize_anSub,
          hrel_t, sub_pos]
        exact ne_iff_lt_or_gt.trans or_comm
      · cases R
        refine ⟨[([], [anSub ((ts 0).relabel pk) ((ts 1).relabel pk)])], fun M _ _ v xs x ↦ ?_⟩
        have _ : IsStrictOrderedRing M := anDivInvIsStrictOrderedRing M
        have hr : (Relations.boundedFormula (L := anDivInvLang) RealExpansionRel.leSym
            ts).Realize v (Fin.snoc xs x) ↔
            (ts 0).realize (Sum.elim v (Fin.snoc xs x)) ≤
              (ts 1).realize (Sum.elim v (Fin.snoc xs x)) := by
          refine BoundedFormula.realize_rel.trans ?_
          rw [← anDivInv_relMap_le M]
          change RelMap (L := anDivInvLang) (leSymb : anDivInvLang.Relations 2) _ ↔ _
          refine iff_of_eq (congrArg _ ?_)
          ext i; fin_cases i <;> rfl
        rw [BoundedFormula.realize_not, hr, not_le]
        simp only [List.mem_singleton, exists_eq_left, List.not_mem_nil, IsEmpty.forall_iff,
          implies_true, true_and, forall_eq, anDivInv_realize_anSub, hrel_t, sub_pos]
  induction l with
  | nil =>
    exact ⟨[([], [])], fun M _ _ _ _ _ ↦ by simp⟩
  | cons δ ls ih =>
    obtain ⟨cls₁, hcls₁⟩ := hlit δ (hl δ List.mem_cons_self)
    obtain ⟨cls₂, hcls₂⟩ := ih fun θ hθ ↦ hl θ (List.mem_cons_of_mem δ hθ)
    refine ⟨cls₁.flatMap fun c₁ ↦ cls₂.map fun c₂ ↦ (c₁.1 ++ c₂.1, c₁.2 ++ c₂.2),
      fun M _ _ v xs x ↦ ?_⟩
    rw [BoundedFormula.listInf_cons, BoundedFormula.realize_inf, hcls₁, hcls₂]
    simp only [List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨⟨c₁, hc₁, h₁E, h₁P⟩, ⟨c₂, hc₂, h₂E, h₂P⟩⟩
      exact ⟨(c₁.1 ++ c₂.1, c₁.2 ++ c₂.2), ⟨c₁, hc₁, c₂, hc₂, rfl⟩,
        fun t ht ↦ (List.mem_append.mp ht).elim (h₁E t) (h₂E t),
        fun t ht ↦ (List.mem_append.mp ht).elim (h₁P t) (h₂P t)⟩
    · rintro ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, hE, hP⟩
      exact ⟨⟨c₁, hc₁, fun t ht ↦ hE t (List.mem_append.mpr (Or.inl ht)),
          fun t ht ↦ hP t (List.mem_append.mpr (Or.inl ht))⟩,
        ⟨c₂, hc₂, fun t ht ↦ hE t (List.mem_append.mpr (Or.inr ht)),
          fun t ht ↦ hP t (List.mem_append.mpr (Or.inr ht))⟩⟩

private lemma exists_qf_ex_listInf_literal_fin {k n : ℕ}
    (l : List (anDivInvLang.BoundedFormula (Fin k) (n + 1)))
    (hl : ∀ δ ∈ l, δ.IsLiteral) :
    ∃ ψ : anDivInvLang.BoundedFormula (Fin k) n, ψ.IsQF ∧
      ((BoundedFormula.listInf l).ex ⇔[anDivInvTheory] ψ) := by
  obtain ⟨clauses, hclauses⟩ := exists_clause_dnf_of_literals l hl
  have hcl_elim : ∀ cl : List (anDivInvLang.Term (Fin (k + n + 1))) ×
      List (anDivInvLang.Term (Fin (k + n + 1))),
      ∃ χ : anDivInvLang.Formula (Fin (k + n)), χ.IsQF ∧
        ∀ (M : Type) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory] (z : Fin (k + n) → M),
          Formula.Realize χ z ↔
            ∃ x : M,
              (∀ t ∈ cl.1, t.realize (Fin.snoc z x) = 0) ∧
              (∀ t ∈ cl.2, 0 < t.realize (Fin.snoc z x)) := fun cl ↦ by
    obtain ⟨χ, hχ_qf, hχ_iff⟩ := exists_qf_elim_clause
      (fun α : Fin cl.1.length ↦ cl.1.get α) (fun β : Fin cl.2.length ↦ cl.2.get β)
    refine ⟨χ, hχ_qf, fun M _ _ z ↦ (hχ_iff M z).trans (exists_congr fun x ↦ ?_)⟩
    simp only [List.forall_mem_iff_get]
  choose χcl hχcl_qf hχcl_iff using hcl_elim
  let ψ0 : anDivInvLang.Formula (Fin (k + n)) := BoundedFormula.listSup (clauses.map χcl)
  have hψ0_qf : ψ0.IsQF := isQF_listSup fun φ hφ ↦ by
    rcases List.mem_map.mp hφ with ⟨cl, _, rfl⟩; exact hχcl_qf cl
  let g : Fin (k + n) → Fin k ⊕ Fin n := Fin.addCases Sum.inl Sum.inr
  let ψ : anDivInvLang.BoundedFormula (Fin k) n :=
    (BoundedFormula.relabel g ψ0).castLE (Nat.add_zero n).le
  refine ⟨ψ, (hψ0_qf.relabel g).castLE, fun M v xs ↦ ?_⟩
  have _ : M ⊨ anDivInvTheory := M.is_model
  rw [BoundedFormula.realize_iff, BoundedFormula.realize_ex]
  have hrel : ψ.Realize v xs ↔ Formula.Realize ψ0 (Fin.append v xs) := by
    dsimp only [ψ]
    rw [BoundedFormula.realize_castLE_of_eq (Nat.add_zero n), BoundedFormula.realize_relabel,
      Formula.Realize, show (Sum.elim v ((xs ∘ Fin.cast (Nat.add_zero n)) ∘ Fin.castAdd 0) ∘ g) =
        Fin.append v xs from by
          ext u; refine Fin.addCases (fun _ ↦ by simp [g]) (fun _ ↦ by simp [g]) u]
    exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))
  rw [hrel]
  simp only [ψ0, Formula.Realize, BoundedFormula.realize_listSup, List.mem_map,
    exists_exists_and_eq_and]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨cl, hcl, hE, hP⟩ := (hclauses M v xs x).mp hx
    exact ⟨cl, hcl, (hχcl_iff cl M (Fin.append v xs)).mpr ⟨x, hE, hP⟩⟩
  · rintro ⟨cl, hcl, hreal⟩
    obtain ⟨x, hE, hP⟩ := (hχcl_iff cl M (Fin.append v xs)).mp hreal
    exact ⟨x, (hclauses M v xs x).mpr ⟨cl, hcl, hE, hP⟩⟩

/-- **Denef–van den Dries Quantifier Elimination**: the universal-plus-RCF theory
`anDivInvTheory` in the expanded language `anDivInvLang` admits full quantifier elimination. -/
theorem hasQuantifierElimination_anDivInvTheory : anDivInvTheory.HasQuantifierElimination := by
  rw [Theory.hasQuantifierElimination_iff_fin]
  intro k n φ
  refine φ.induction_on_exists_not
    (P := fun {m} θ ↦ ∃ ψ : anDivInvLang.BoundedFormula (Fin k) m,
      ψ.IsQF ∧ (θ ⇔[anDivInvTheory] ψ))
    (fun hψ ↦ ⟨_, hψ, Theory.Iff.refl _⟩)
    (fun ⟨ψ, hψ, hIff⟩ ↦ ⟨ψ.not, hψ.not, hIff.not⟩)
    (fun {m} {θ} ⟨ψ, hψ, hIff⟩ ↦ ?_)
    (fun hEmpty ↦ ?_)
  · obtain ⟨clauses, hcl, hDNF⟩ := hψ.exists_literal_dnf (T := anDivInvTheory)
    have hclauses_ex : ∀ cs : List (List (anDivInvLang.BoundedFormula (Fin k) (m + 1))),
        (∀ c ∈ cs, ∀ δ ∈ c, δ.IsLiteral) →
        ∃ χ : anDivInvLang.BoundedFormula (Fin k) m, χ.IsQF ∧
          ((BoundedFormula.listSup (cs.map BoundedFormula.listInf)).ex ⇔[anDivInvTheory] χ) := by
      intro cs
      induction cs with
      | nil => intro _; exact ⟨⊥, BoundedFormula.isQF_bot, fun _ _ _ ↦ by simp⟩
      | cons c cs' ih =>
        intro hcs
        obtain ⟨ψ₁, hψ₁, h₁⟩ :=
          exists_qf_ex_listInf_literal_fin c (fun δ hδ ↦ hcs c List.mem_cons_self δ hδ)
        obtain ⟨ψ₂, hψ₂, h₂⟩ :=
          ih (fun c' hc' δ hδ ↦ hcs c' (List.mem_cons_of_mem c hc') δ hδ)
        refine ⟨ψ₁ ⊔ ψ₂, hψ₁.sup hψ₂, ?_⟩
        have hex_sup : (BoundedFormula.listSup ((c :: cs').map BoundedFormula.listInf)).ex
            ⇔[anDivInvTheory]
            (BoundedFormula.listInf c).ex ⊔
              (BoundedFormula.listSup (cs'.map BoundedFormula.listInf)).ex := fun _ v xs ↦ by
          rw [BoundedFormula.realize_iff, List.map_cons, BoundedFormula.listSup_cons,
            BoundedFormula.realize_ex, BoundedFormula.realize_sup, BoundedFormula.realize_ex,
            BoundedFormula.realize_ex]
          simp only [BoundedFormula.realize_sup, exists_or]
        exact hex_sup.trans (h₁.sup h₂)
    obtain ⟨χ, hχ, hχIff⟩ := hclauses_ex clauses hcl
    exact ⟨χ, hχ, hIff.ex.trans (hDNF.ex.trans hχIff)⟩
  · have hT := hEmpty.mono (Set.empty_subset anDivInvTheory)
    exact ⟨fun ⟨ψ, hψ, h⟩ ↦ ⟨ψ, hψ, hT.symm.trans h⟩,
      fun ⟨ψ, hψ, h⟩ ↦ ⟨ψ, hψ, hT.trans h⟩⟩

/-- **Completeness of `anDivInvTheory`**: every model of `anDivInvTheory` is a model of the
complete theory `realExpansionTheory Real.anDivInvFamily`. -/
theorem models_realExpansionTheory_anDivInv_of_anDivInvTheory
    (M : Type) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory] :
    M ⊨ realExpansionTheory Real.anDivInvFamily := by
  have _ : Nonempty M := ⟨anConstHom M 0⟩
  rw [Theory.model_iff]
  intro σ hσ
  obtain ⟨τ, hτ_qf, hIff⟩ := hasQuantifierElimination_anDivInvTheory Empty 0 σ
  have hR_iff : BoundedFormula.Realize σ (Empty.elim : Empty → ℝ) (default : Fin 0 → ℝ) ↔
      BoundedFormula.Realize τ (Empty.elim : Empty → ℝ) (default : Fin 0 → ℝ) :=
    BoundedFormula.realize_iff.mp
      (Theory.ModelsBoundedFormula.realize_boundedFormula hIff ℝ (v := Empty.elim) (xs := default))
  have hM_iff : BoundedFormula.Realize σ (Empty.elim : Empty → M) (default : Fin 0 → M) ↔
      BoundedFormula.Realize τ (Empty.elim : Empty → M) (default : Fin 0 → M) :=
    BoundedFormula.realize_iff.mp
      (Theory.ModelsBoundedFormula.realize_boundedFormula hIff M (v := Empty.elim) (xs := default))
  have hR_σ : BoundedFormula.Realize σ (Empty.elim : Empty → ℝ) (default : Fin 0 → ℝ) := by
    rw [mem_realExpansionTheory_iff, Sentence.Realize, Formula.Realize] at hσ
    convert hσ using 1
  have hR_τ : BoundedFormula.Realize τ (Empty.elim : Empty → ℝ) (default : Fin 0 → ℝ) :=
    hR_iff.mp hR_σ
  have hM_τ : BoundedFormula.Realize τ (Empty.elim : Empty → M) (default : Fin 0 → M) :=
    realize_of_realize_real_of_isQF (φ := τ) hτ_qf (fun xs ↦ by
      rw [Subsingleton.elim xs (default : Fin 0 → ℝ)]; exact hR_τ) M (default : Fin 0 → M)
  have hM_σ : BoundedFormula.Realize σ (Empty.elim : Empty → M) (default : Fin 0 → M) :=
    hM_iff.mpr hM_τ
  rw [Sentence.Realize, Formula.Realize]
  convert hM_σ using 1

/-- **Quantifier Elimination for $\mathrm{Th}(\mathbb{R}_{\mathrm{an}, D, {}^{-1}})$**:
the complete theory `realExpansionTheory Real.anDivInvFamily` admits quantifier elimination. -/
theorem hasQuantifierElimination_realExpansionTheory_anDivInv :
    (realExpansionTheory Real.anDivInvFamily).HasQuantifierElimination :=
  hasQuantifierElimination_anDivInvTheory.mono anDivInvTheory_subset_realExpansionTheory

end QuantifierElimination

end FirstOrder.Language
