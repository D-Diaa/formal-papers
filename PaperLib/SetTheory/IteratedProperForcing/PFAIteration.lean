module

public import PaperLib.SetTheory.IteratedProperForcing.PFAReflection
public import PaperLib.SetTheory.IteratedProperForcing.PFAConseq

/-!
# Baumgartner–Shelah Relative Consistency of the Proper Forcing Axiom (`PFA`)

This module assembles the final proof of `ZFClass.baumgartnerShelah_pfa_consistency`:
over any transitive $\mathrm{ZFC}$ ground model `M` with an $M$-supercompact cardinal $\kappa$,
the length-$\kappa$ countable-support Laver-bookkeeping proper iteration `F` yields an
$M$-proper $\kappa$-cc forcing poset `(csPoset F κ.toZFSet, csLe F κ.toZFSet, ∅) ∈ M` such that
for every $M$-generic filter `G`, the generic extension $M[G]$:

1. Extends `M`, is a transitive $\mathrm{ZFC}$ model, and preserves $(\omega_1)^M$;
2. Satisfies `HasModelOmegaTwoEq κ` (collapsing every cardinal in $((\omega_1)^M, \kappa)$ via
   the successor collapse stages `IsClassCSIter.succ_stage_spec` and preserving $\kappa$ via
   the $\kappa$-chain condition);
3. Satisfies `SatisfiesModelPFA` via Laver reflection (`IsClassCSIter.exists_hasForcedBase`),
   ordinal poset normalization (`exists_ordPoset_iso`), and countable elementary collapse of
   forcing conditions (`exists_countable_elementary_collapse`);
4. Satisfies `HasModelContinuumEq κ` and `SatisfiesModelSuslinHypothesis` via `PFAConseq`.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Ordinal

namespace ZFClass

open PaperLib.SetTheory

/-! ### 1. Comprehension, Elementarity, and Forcing-Collapse Helpers -/

section Helpers

private theorem sep_mem_of_uniformDef {M : ZFClass.{u}} (hM : M.IsZFModel)
    {k : ℕ} {R : ∀ C : ZFClass.{u}, (Fin (k + 1) → C) → Prop}
    (hR : UniformDef IsZFModel.{u} (k + 1) R) {A : ZFSet.{u}} (hAM : A ∈ M)
    (params : Fin k → M) {pred : ZFSet.{u} → Prop}
    (hiff : ∀ w : M, w.1 ∈ A → (pred w.1 ↔ R M (Matrix.vecCons w params))) :
    A.sep pred ∈ M := by
  let htr := hM.isTransitiveClass
  let pred' : ZFSet.{u} → Prop :=
    fun w ↦ ∃ hw : w ∈ M, R M (Matrix.vecCons ⟨w, hw⟩ params)
  have hEq : A.sep pred = A.sep pred' := ZFSet.ext fun w ↦ by
    simp only [ZFSet.mem_sep]
    exact and_congr_right fun hwA ↦ by
      have hwM := htr.mem_of_mem hAM hwA
      exact (hiff ⟨w, hwM⟩ hwA).trans ⟨fun h ↦ ⟨hwM, h⟩, fun ⟨_, h⟩ ↦ h⟩
  rw [hEq]
  obtain ⟨φ, hφ⟩ := hR
  let relF : Fin (k + 1) → M ⊕ Fin 1 :=
    Fin.cases (Sum.inr 0) (fun i ↦ Sum.inl (params i))
  have hMod : ModelDef M 1 (fun ys ↦ pred' (ys 0).1) := by
    refine ⟨φ.relabel relF, fun ys ↦ ?_⟩
    rw [Formula.realize_relabel]
    have hArg : (Sum.elim id ys ∘ relF : Fin (k + 1) → M) =
        Matrix.vecCons (ys 0) params :=
      funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
    rw [hArg, ← hφ M hM]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(ys 0).2, h⟩⟩
  exact hMod.sep_mem htr hM.satisfiesComprehension hAM

private theorem sep_mem_of_uDef_trans {M : ZFClass.{u}} (hM : M.IsZFModel)
    {k : ℕ} {R : ∀ C : ZFClass.{u}, (Fin (k + 1) → C) → Prop}
    (hR : UniformDef IsTransitiveClass.{u} (k + 1) R) {A : ZFSet.{u}} (hAM : A ∈ M)
    (params : Fin k → M) {pred : ZFSet.{u} → Prop}
    (hiff : ∀ w : M, w.1 ∈ A → (pred w.1 ↔ R M (Matrix.vecCons w params))) :
    A.sep pred ∈ M :=
  sep_mem_of_uniformDef hM (hR.mono fun _ h ↦ h.isTransitiveClass) hAM params hiff

private theorem elem_inj {M₀ M : ZFClass.{u}} (hM₀ : M₀.IsTransitiveClass)
    (hM : M.IsTransitiveClass) {j : ZFSet.{u} → ZFSet.{u}}
    (hj : IsElementaryEmbedding M₀ M j) {x y : ZFSet.{u}} (hx : x ∈ M₀) (hy : y ∈ M₀)
    (heq : j x = j y) : x = y := by
  have h := (UniformDef.of_eq (C := IsTransitiveClass.{u}) (0 : Fin 2) 1)
    |>.iff_of_isElementaryEmbedding hM₀ hM hj ![⟨x, hx⟩, ⟨y, hy⟩]
  exact congrArg Subtype.val (h.mpr (Subtype.ext heq))

private theorem elem_mem_iff {M₀ M : ZFClass.{u}} (hM₀ : M₀.IsTransitiveClass)
    (hM : M.IsTransitiveClass) {j : ZFSet.{u} → ZFSet.{u}}
    (hj : IsElementaryEmbedding M₀ M j) {x y : ZFSet.{u}} (hx : x ∈ M₀) (hy : y ∈ M₀) :
    x ∈ y ↔ j x ∈ j y :=
  (UniformDef.of_mem (C := IsTransitiveClass.{u}) (0 : Fin 2) 1).iff_of_isElementaryEmbedding
    hM₀ hM hj ![⟨x, hx⟩, ⟨y, hy⟩]

private theorem elem_empty {M₀ M : ZFClass.{u}} (hM₀ : M₀.IsZFModel)
    (hM : M.IsZFModel) {j : ZFSet.{u} → ZFSet.{u}}
    (hj : IsElementaryEmbedding M₀ M j) : j ∅ = ∅ :=
  (uDef_isEmpty.iff_of_isElementaryEmbedding hM₀.isTransitiveClass hM.isTransitiveClass hj
    ![⟨∅, hM₀.isRudimentaryClosed.empty_mem⟩]).mp rfl

private theorem elem_pair {M₀ M : ZFClass.{u}} (hM₀ : M₀.IsZFModel)
    (hM : M.IsZFModel) {j : ZFSet.{u} → ZFSet.{u}}
    (hj : IsElementaryEmbedding M₀ M j) {x y : ZFSet.{u}} (hx : x ∈ M₀) (hy : y ∈ M₀) :
    j (ZFSet.pair x y) = ZFSet.pair (j x) (j y) :=
  (uDef_isPair.iff_of_isElementaryEmbedding hM₀.isTransitiveClass hM.isTransitiveClass hj
    ![⟨x, hx⟩, ⟨y, hy⟩, ⟨ZFSet.pair x y, hM₀.isRudimentaryClosed.pair_mem hx hy⟩]).mp rfl

private theorem elem_checkName {M₀ M : ZFClass.{u}} (hM₀ : M₀.IsZFModel)
    (hM : M.IsZFModel) {j : ZFSet.{u} → ZFSet.{u}}
    (hj : IsElementaryEmbedding M₀ M j) {x : ZFSet.{u}} (hx : x ∈ M₀) :
    j (ZFSet.checkName ∅ x) = ZFSet.checkName ∅ (j x) :=
  (hasCheckName_iff_eq hM (hj.1 x hx)).mp <|
    (uDef_hasCheckName.iff_of_isElementaryEmbedding hM₀.isTransitiveClass hM.isTransitiveClass hj
      ![⟨x, hx⟩, ⟨ZFSet.checkName ∅ x,
        hM₀.pfa_check_mem hM₀.isRudimentaryClosed.empty_mem hx⟩]).mp
      ((hasCheckName_iff_eq hM₀ hx).mpr rfl)

private theorem uDef_denseSlice :
    UniformDef IsTransitiveClass.{u} 4
      (fun _ xs ↦
        ∀ ξ ∈ (xs 0).1, ∀ q ∈ (xs 1).1, ∃ a ∈ (xs 1).1,
          ZFSet.pair ξ a ∈ (xs 2).1 ∧ ZFSet.pair a q ∈ (xs 3).1) :=
  UniformDef.congr (fun _ htr xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · intro h ξ hξ q hq
      obtain ⟨a, ha, h1, h2⟩ := h ξ.1 hξ q.1 hq
      exact ⟨⟨a, htr.mem_of_mem (xs 1).2 ha⟩, ha, h1, h2⟩
    · intro h ξ hξ q hq
      obtain ⟨a, ha, h1, h2⟩ :=
        h ⟨ξ, htr.mem_of_mem (xs 0).2 hξ⟩ hξ ⟨q, htr.mem_of_mem (xs 1).2 hq⟩ hq
      exact ⟨a.1, ha, h1, h2⟩) <|
    UniformDef.all <| (UniformDef.of_mem 0 1).imp <|
    UniformDef.all <| (UniformDef.of_mem 0 3).imp <|
      UniformDef.ex <| (UniformDef.of_mem 0 4).and <|
        (uDef_pairMem.relabel ![2, 0, 5]).and (uDef_pairMem.relabel ![0, 1, 6])

private theorem uDef_pairCheckForce :
    UniformDef IsZFModel.{u} 6
      (fun _ xs ↦ ForcesMem (xs 2).1 (xs 3).1 (xs 4).1
        (ZFSet.checkName ∅ (ZFSet.pair (xs 0).1 (xs 1).1)) (xs 5).1) :=
  UniformDef.congr (fun M hzf xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · intro hfm
      have hprM : ZFSet.pair (xs 0).1 (xs 1).1 ∈ M :=
        hzf.isRudimentaryClosed.pair_mem (xs 0).2 (xs 1).2
      have hcM : ZFSet.checkName ∅ (ZFSet.pair (xs 0).1 (xs 1).1) ∈ M :=
        hzf.pfa_check_mem hzf.isRudimentaryClosed.empty_mem hprM
      exact ⟨⟨ZFSet.pair (xs 0).1 (xs 1).1, hprM⟩, ⟨_, hcM⟩, rfl,
        (hasCheckName_iff_eq hzf hprM).mpr rfl, hfm⟩
    · rintro ⟨pr, c, hpr, hchk, hfm⟩
      have hpr' : pr.1 = ZFSet.pair (xs 0).1 (xs 1).1 := hpr
      have hc' : c.1 = ZFSet.checkName ∅ pr.1 := (hasCheckName_iff_eq hzf pr.2).mp hchk
      rw [hc', hpr'] at hfm
      exact hfm) <|
    UniformDef.ex <| UniformDef.ex <|
      ((uDef_isPair.mono fun _ h ↦ h.isTransitiveClass).relabel ![2, 3, 1]).and <|
      ((uDef_hasCheckName.mono fun _ h ↦ h.isTransitiveClass).relabel ![1, 0]).and <|
      (uDef_forcesMem.relabel ![4, 5, 6, 0, 7])

/-- Generic countable-collapse helper for proving `ForcesMem P le p σ τ` from a forced formula
`φ(v)` whenever truth in every countable elementary submodel's generic extension containing `p'`
implies `nameVal G₀ σ₀ ∈ nameVal G₀ τ₀`. -/
private theorem forcesMem_of_countable_generic {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {k m : ℕ} {φ : Language.set.Formula (Fin k)}
    {P le p₀ p σ τ : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset P le ∅) (hPM : P ∈ M) (hleM : le ∈ M)
    (hp₀ : p₀ ∈ P) (hp : p ∈ P) (hpp₀ : ZFSet.pair p p₀ ∈ le)
    (hσM : σ ∈ M) (hτM : τ ∈ M)
    (v : Fin k → M) (w : Fin m → M)
    (hFor : PfaForces M P le p₀ φ (fun i ↦ (v i).1) default)
    (hStep : ∀ (M₀ : ZFClass.{u}) (_ : M₀.IsZFCModel) (j : ZFSet.{u} → ZFSet.{u}),
      IsElementaryEmbedding M₀ M j →
      ∀ (P₀ le₀ p₀' p' σ₀ τ₀ : ZFSet.{u}),
        P₀ ∈ M₀ → le₀ ∈ M₀ → p₀' ∈ M₀ → p' ∈ M₀ → σ₀ ∈ M₀ → τ₀ ∈ M₀ →
      ∀ (v₀ : Fin k → M₀) (w₀ : Fin m → M₀),
        j P₀ = P → j le₀ = le → j p₀' = p₀ → j p' = p → j σ₀ = σ → j τ₀ = τ →
        (∀ i, j (v₀ i).1 = (v i).1) → (∀ i, j (w₀ i).1 = (w i).1) →
        ZFSet.IsZFForcingPoset P₀ le₀ ∅ → p' ∈ P₀ → p₀' ∈ P₀ → ZFSet.pair p' p₀' ∈ le₀ →
        ∀ (G₀ : Set ZFSet.{u}), M₀.IsGenericFilter P₀ le₀ ∅ G₀ → p' ∈ G₀ →
          φ.Realize (fun i ↦ (⟨ZFSet.nameVal G₀ (v₀ i).1, ⟨_, (v₀ i).2, rfl⟩⟩ :
            M₀.genericExtension G₀)) →
          ZFSet.nameVal G₀ σ₀ ∈ ZFSet.nameVal G₀ τ₀) :
    ForcesMem P le p σ τ := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  have hp₀M : p₀ ∈ M := htr.mem_of_mem hPM hp₀
  have hpM : p ∈ M := htr.mem_of_mem hPM hp
  let tup : Fin (6 + k + m) → M := fun i ↦
    if h0 : i.1 = 0 then ⟨P, hPM⟩
    else if h1 : i.1 = 1 then ⟨le, hleM⟩
    else if h2 : i.1 = 2 then ⟨p₀, hp₀M⟩
    else if h3 : i.1 = 3 then ⟨p, hpM⟩
    else if h4 : i.1 = 4 then ⟨σ, hσM⟩
    else if h5 : i.1 = 5 then ⟨τ, hτM⟩
    else if hk : i.1 < 6 + k then v ⟨i.1 - 6, by omega⟩
    else w ⟨i.1 - (6 + k), by omega⟩
  obtain ⟨M₀, j, hM₀cnt, hM₀, hj, hcov⟩ := hM.exists_countable_elementary_collapse tup
  let hzf₀ := hM₀.isZFModel; let htr₀ := hzf₀.isTransitiveClass
  obtain ⟨P₀, hP₀M, hjP⟩ := hcov ⟨0, by omega⟩
  obtain ⟨le₀, hle₀M, hjle⟩ := hcov ⟨1, by omega⟩
  obtain ⟨p₀', hp₀'M, hjp₀⟩ := hcov ⟨2, by omega⟩
  obtain ⟨p', hp'M, hjp⟩ := hcov ⟨3, by omega⟩
  obtain ⟨σ₀, hσ₀M, hjσ⟩ := hcov ⟨4, by omega⟩
  obtain ⟨τ₀, hτ₀M, hjτ⟩ := hcov ⟨5, by omega⟩
  simp only [tup, ↓reduceDIte, Nat.reduceEqDiff] at hjP hjle hjp₀ hjp hjσ hjτ
  let v₀ : Fin k → M₀ := fun i ↦
    ⟨(hcov ⟨6 + i.1, by omega⟩).choose, (hcov ⟨6 + i.1, by omega⟩).choose_spec.1⟩
  have hjv : ∀ i : Fin k, j (v₀ i).1 = (v i).1 := fun i ↦ by
    have h := (hcov ⟨6 + i.1, by omega⟩).choose_spec.2
    have hlt : 6 + i.1 < 6 + k := by omega
    have hsub : 6 + i.1 - 6 = i.1 := by omega
    simpa [v₀, tup, hlt, hsub, (show 6 + i.1 ≠ 0 by omega), (show 6 + i.1 ≠ 1 by omega),
      (show 6 + i.1 ≠ 2 by omega), (show 6 + i.1 ≠ 3 by omega), (show 6 + i.1 ≠ 4 by omega),
      (show 6 + i.1 ≠ 5 by omega)] using h
  let w₀ : Fin m → M₀ := fun i ↦
    ⟨(hcov ⟨6 + k + i.1, by omega⟩).choose, (hcov ⟨6 + k + i.1, by omega⟩).choose_spec.1⟩
  have hjw : ∀ i : Fin m, j (w₀ i).1 = (w i).1 := fun i ↦ by
    have h := (hcov ⟨6 + k + i.1, by omega⟩).choose_spec.2
    have hnlt : ¬ 6 + k + i.1 < 6 + k := by omega
    have hsub : 6 + k + i.1 - (6 + k) = i.1 := by omega
    simpa [w₀, tup, hnlt, hsub, (show 6 + k + i.1 ≠ 0 by omega), (show 6 + k + i.1 ≠ 1 by omega),
      (show 6 + k + i.1 ≠ 2 by omega), (show 6 + k + i.1 ≠ 3 by omega),
      (show 6 + k + i.1 ≠ 4 by omega), (show 6 + k + i.1 ≠ 5 by omega)] using h
  have hje := elem_empty hzf₀ hzf hj
  have hP₀ : ZFSet.IsZFForcingPoset P₀ le₀ ∅ :=
    (uDef_isForcingPoset.iff_of_isElementaryEmbedding htr₀ htr hj
      ![⟨P₀, hP₀M⟩, ⟨le₀, hle₀M⟩, ⟨∅, hzf₀.isRudimentaryClosed.empty_mem⟩]).mpr
      (by simpa [hjP, hjle, hje] using hP)
  have hp₀'P : p₀' ∈ P₀ := (elem_mem_iff htr₀ htr hj hp₀'M hP₀M).mpr (by rw [hjp₀, hjP]; exact hp₀)
  have hp'P : p' ∈ P₀ := (elem_mem_iff htr₀ htr hj hp'M hP₀M).mpr (by rw [hjp, hjP]; exact hp)
  have hp'p₀' : ZFSet.pair p' p₀' ∈ le₀ :=
    (uDef_pairMem.iff_of_isElementaryEmbedding htr₀ htr hj
      ![⟨p', hp'M⟩, ⟨p₀', hp₀'M⟩, ⟨le₀, hle₀M⟩]).mpr (by simpa [hjp, hjp₀, hjle] using hpp₀)
  have hFor₀ : PfaForces M₀ P₀ le₀ p₀' φ (fun i ↦ (v₀ i).1) default := by
    let args₀ : Fin (3 + k) → M₀ := fun idx ↦
      if h0 : idx.1 = 0 then ⟨P₀, hP₀M⟩
      else if h1 : idx.1 = 1 then ⟨le₀, hle₀M⟩
      else if h2 : idx.1 = 2 then ⟨p₀', hp₀'M⟩
      else v₀ ⟨idx.1 - 3, by omega⟩
    have hne1 : ∀ i : Fin k, 3 + i.1 ≠ 1 := fun i ↦ by omega
    have hne2 : ∀ i : Fin k, 3 + i.1 ≠ 2 := fun i ↦ by omega
    have h1 := ((uDef_forces_formula φ).iff_of_isElementaryEmbedding hzf₀ hzf hj args₀).mpr (by
      simpa [args₀, hjP, hjle, hjp₀, hne1, hne2, hjv] using hFor)
    simpa [args₀, hne1, hne2] using h1
  have hfm₀ : ForcesMem P₀ le₀ p' σ₀ τ₀ := by
    refine forcesMem_of_dense hP₀ hp'P fun r hr hrp' ↦ ?_
    obtain ⟨G₀, hrG₀, hG₀⟩ := exists_isGenericFilter_of_countable hM₀cnt hP₀ hr
    have hp'G₀ : p' ∈ G₀ := hG₀.2.2.1 r hrG₀ p' hp'P hrp'
    have hp₀'G₀ : p₀' ∈ G₀ := hG₀.2.2.1 p' hp'G₀ p₀' hp₀'P hp'p₀'
    have hReal := (forces_formula_truth_iff hzf₀ hP₀ hP₀M hle₀M hG₀ v₀ φ).mpr ⟨p₀', hp₀'G₀, hFor₀⟩
    have hMem := hStep M₀ hM₀ j hj P₀ le₀ p₀' p' σ₀ τ₀ hP₀M hle₀M hp₀'M hp'M hσ₀M hτ₀M v₀ w₀
      hjP hjle hjp₀ hjp hjσ hjτ hjv hjw hP₀ hp'P hp₀'P hp'p₀' G₀ hG₀ hp'G₀ hReal
    obtain ⟨s, hsG₀, hsfm⟩ :=
      (pfaMem_truth_iff hzf₀ hP₀ hP₀M hle₀M hG₀ hσ₀M hτ₀M).mp hMem
    obtain ⟨t, htG₀, htr', hts⟩ := hG₀.2.2.2.1 r hrG₀ s hsG₀
    exact ⟨t, hG₀.1 t htG₀, htr', ForcesMem.mono hP₀ (hG₀.1 t htG₀) hts hsfm⟩
  have hRes := (uDef_forcesMem.iff_of_isElementaryEmbedding hzf₀ hzf hj
    ![⟨P₀, hP₀M⟩, ⟨le₀, hle₀M⟩, ⟨p', hp'M⟩, ⟨σ₀, hσ₀M⟩, ⟨τ₀, hτ₀M⟩]).mp hfm₀
  simpa [hjP, hjle, hjp, hjσ, hjτ] using hRes

end Helpers

/-! ### 2. Extraction of Forced-Proper Mixed Name and Dense Witnessing -/

section NameExtraction

private theorem extract_mixName_and_dense {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {P le : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset P le ∅) (hPM : P ∈ M) (hleM : le ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter P le ∅ G)
    {Q leG R_D : ZFSet.{u}} (hQM : Q ∈ M) (hQ : Q.IsOrdinal) (heQ : (∅ : ZFSet.{u}) ∈ Q)
    (hleGM : leG ∈ M.genericExtension G)
    (hQP : ZFSet.IsZFForcingPoset Q leG ∅)
    (hPropQ : (M.genericExtension G).IsModelProper Q leG ∅)
    (hRDM : R_D ∈ M.genericExtension G)
    (hRD : ∀ ξ ∈ M.modelOmegaOne.toZFSet, ∀ q ∈ Q, ∃ a ∈ Q,
      ZFSet.pair ξ a ∈ R_D ∧ ZFSet.pair a q ∈ leG) :
    ∃ p₀ ∈ G, ∃ leMix ∈ M, ∃ Ddot ∈ M,
      ZFSet.nameVal G leMix = leG ∧
      ZFSet.nameVal G Ddot = R_D ∧
      IsForcedProper M P le Q leMix ∧
      (∀ ξ ∈ M.modelOmegaOne.toZFSet, ∀ q ∈ Q, ∀ s₁ ∈ P, ZFSet.pair s₁ p₀ ∈ le →
        ∃ s₂ ∈ P, ZFSet.pair s₂ s₁ ∈ le ∧ ∃ a ∈ Q,
          ForcesMem P le s₂ (ZFSet.checkName ∅ (ZFSet.pair ξ a)) Ddot ∧
          ForcesMem P le s₂ (ZFSet.checkName ∅ (ZFSet.pair a q)) leMix) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  let om1 := M.modelOmegaOne.toZFSet
  have hom1M : om1 ∈ M := hzf.pfa_omegaOne_spec.2.1.1
  have hcQM : ZFSet.checkName ∅ Q ∈ M := hzf.pfa_check_mem hrud.empty_mem hQM
  have hc0M : ZFSet.checkName ∅ (∅ : ZFSet.{u}) ∈ M :=
    hzf.pfa_check_mem hrud.empty_mem hrud.empty_mem
  have hcom1M : ZFSet.checkName ∅ om1 ∈ M := hzf.pfa_check_mem hrud.empty_mem hom1M
  have hcQQM : ZFSet.checkName ∅ (Q.prod Q) ∈ M :=
    hzf.pfa_check_mem hrud.empty_mem (hrud.prod_mem hQM hQM)
  obtain ⟨leRaw, hleRawM, hleRawVal⟩ := hleGM
  obtain ⟨Ddot, hDdotM, hDdotVal⟩ := hRDM
  -- 1. `p₁ ∈ G` forcing `fProperCore`
  obtain ⟨p₁, hp₁G, hp₁For⟩ := exists_forces_fProperCore_of_isModelProper hM hP hPM hleM hQM hQ
    hleRawM hG (hleRawVal.symm ▸ hPropQ)
  -- 2. `p₂ ∈ G` forcing `leRaw ⊆ check (Q × Q)`
  obtain ⟨p₂, hp₂G, hp₂Sub⟩ := (forcesSub_truth_iff hzf hP hPM hleM hG hleRawM hcQQM).mp
    (by rw [ZFSet.nameVal_checkName hG.2.1, hleRawVal]; exact hQP.2.1)
  -- 3. `p₃ ∈ G` forcing `IsZFForcingPoset (check Q) leRaw (check ∅)`
  obtain ⟨φPos, hφPos⟩ := uDef_isForcingPoset
  let vPos : Fin 3 → M :=
    ![⟨ZFSet.checkName ∅ Q, hcQM⟩, ⟨leRaw, hleRawM⟩, ⟨ZFSet.checkName ∅ ∅, hc0M⟩]
  have hPosTruth : φPos.Realize
      (fun i ↦ (⟨ZFSet.nameVal G (vPos i).1, ⟨_, (vPos i).2, rfl⟩⟩ : M.genericExtension G)) := by
    rw [← hφPos (M.genericExtension G) (genericExtension_isTransitiveClass htr G)]
    simpa [vPos, ZFSet.nameVal_checkName hG.2.1, hleRawVal] using hQP
  obtain ⟨p₃, hp₃G, hp₃For⟩ := (forces_formula_truth_iff hzf hP hPM hleM hG vPos φPos).mp hPosTruth
  -- 4. `p₄ ∈ G` forcing `uDef_denseSlice` for `![check om1, check Q, Ddot, leRaw]`
  obtain ⟨φDen, hφDen⟩ := uDef_denseSlice
  let vDen : Fin 4 → M :=
    ![⟨ZFSet.checkName ∅ om1, hcom1M⟩, ⟨ZFSet.checkName ∅ Q, hcQM⟩,
      ⟨Ddot, hDdotM⟩, ⟨leRaw, hleRawM⟩]
  have hDenTruth : φDen.Realize
      (fun i ↦ (⟨ZFSet.nameVal G (vDen i).1, ⟨_, (vDen i).2, rfl⟩⟩ : M.genericExtension G)) := by
    rw [← hφDen (M.genericExtension G) (genericExtension_isTransitiveClass htr G)]
    simpa [vDen, ZFSet.nameVal_checkName hG.2.1, hDdotVal, hleRawVal] using hRD
  obtain ⟨p₄, hp₄G, hp₄For⟩ := (forces_formula_truth_iff hzf hP hPM hleM hG vDen φDen).mp hDenTruth
  -- Combine `p₁, p₂, p₃, p₄ ∈ G` into a common condition `p₀ ∈ G`.
  obtain ⟨p₁₂, hp₁₂G, h12_1, h12_2⟩ := hG.2.2.2.1 p₁ hp₁G p₂ hp₂G
  obtain ⟨p₃₄, hp₃₄G, h34_3, h34_4⟩ := hG.2.2.2.1 p₃ hp₃G p₄ hp₄G
  obtain ⟨p₀, hp₀G, hp₀12, hp₀34⟩ := hG.2.2.2.1 p₁₂ hp₁₂G p₃₄ hp₃₄G
  have hp₀P : p₀ ∈ P := hG.1 p₀ hp₀G
  have hp₀M : p₀ ∈ M := htr.mem_of_mem hPM hp₀P
  have hp₀1 : ZFSet.pair p₀ p₁ ∈ le :=
    hP.2.2.2.1 p₀ hp₀P p₁₂ (hG.1 _ hp₁₂G) p₁ (hG.1 _ hp₁G) hp₀12 h12_1
  have hp₀2 : ZFSet.pair p₀ p₂ ∈ le :=
    hP.2.2.2.1 p₀ hp₀P p₁₂ (hG.1 _ hp₁₂G) p₂ (hG.1 _ hp₂G) hp₀12 h12_2
  have hp₀3 : ZFSet.pair p₀ p₃ ∈ le :=
    hP.2.2.2.1 p₀ hp₀P p₃₄ (hG.1 _ hp₃₄G) p₃ (hG.1 _ hp₃G) hp₀34 h34_3
  have hp₀4 : ZFSet.pair p₀ p₄ ∈ le :=
    hP.2.2.2.1 p₀ hp₀P p₃₄ (hG.1 _ hp₃₄G) p₄ (hG.1 _ hp₄G) hp₀34 h34_4
  have hForProp := PfaForces.mono hP hp₀P hp₀1 hp₁For
  have hSub := ForcesSub.mono hP hp₀P hp₀2 hp₂Sub
  have hForPos : PfaForces M P le p₀ φPos (fun i ↦ (vPos i).1) default :=
    PfaForces.mono hP hp₀P hp₀3 hp₃For
  have hForDen : PfaForces M P le p₀ φDen (fun i ↦ (vDen i).1) default :=
    PfaForces.mono hP hp₀P hp₀4 hp₄For
  -- Helper: recover `IsZFForcingPoset Q₀ (nameVal G₀ (v₀ 1)) ∅` in any collapsed `M₀[G₀]`.
  have hPosOfReal : ∀ (M₀ : ZFClass.{u}) (hM₀ : M₀.IsZFCModel) (j : ZFSet.{u} → ZFSet.{u})
      (hj : IsElementaryEmbedding M₀ M j) (P₀ le₀ Q₀ : ZFSet.{u}) (hQ₀M : Q₀ ∈ M₀)
      (v₀ : Fin 3 → M₀) (G₀ : Set ZFSet.{u}) (hG₀ : M₀.IsGenericFilter P₀ le₀ ∅ G₀),
      j Q₀ = Q → (∀ i, j (v₀ i).1 = (vPos i).1) →
      φPos.Realize (fun i ↦ (⟨ZFSet.nameVal G₀ (v₀ i).1, ⟨_, (v₀ i).2, rfl⟩⟩ :
        M₀.genericExtension G₀)) →
      ZFSet.IsZFForcingPoset Q₀ (ZFSet.nameVal G₀ (v₀ 1).1) ∅ := by
    intro M₀ hM₀ j hj P₀ le₀ Q₀ hQ₀M v₀ G₀ hG₀ hjQ hjv hReal
    let hzf₀ := hM₀.isZFModel; let htr₀ := hzf₀.isTransitiveClass
    have hv0 : (v₀ 0).1 = ZFSet.checkName ∅ Q₀ :=
      elem_inj htr₀ htr hj (v₀ 0).2 (hzf₀.pfa_check_mem hzf₀.isRudimentaryClosed.empty_mem hQ₀M)
        (by rw [hjv 0, elem_checkName hzf₀ hzf hj hQ₀M, hjQ]; rfl)
    have hv2 : (v₀ 2).1 = ZFSet.checkName ∅ ∅ :=
      elem_inj htr₀ htr hj (v₀ 2).2
        (hzf₀.pfa_check_mem hzf₀.isRudimentaryClosed.empty_mem hzf₀.isRudimentaryClosed.empty_mem)
        (by rw [hjv 2, elem_checkName hzf₀ hzf hj hzf₀.isRudimentaryClosed.empty_mem,
          elem_empty hzf₀ hzf hj]; rfl)
    have hR := (hφPos (M₀.genericExtension G₀) (genericExtension_isTransitiveClass htr₀ G₀) _).mpr
      hReal
    simpa [hv0, hv2, ZFSet.nameVal_checkName hG₀.2.1] using hR
  -- Prove `hrefl`, `htop`, `htrans` below `p₀` for `leRaw`.
  have hrefl : ∀ a ∈ Q, ForcesMem P le p₀ (ZFSet.checkName ∅ (ZFSet.pair a a)) leRaw := by
    intro a haQ
    have haM : a ∈ M := htr.mem_of_mem hQM haQ
    have hσM : ZFSet.checkName ∅ (ZFSet.pair a a) ∈ M :=
      hzf.pfa_check_mem hrud.empty_mem (hrud.pair_mem haM haM)
    refine forcesMem_of_countable_generic hM hP hPM hleM hp₀P hp₀P (hP.2.2.1 p₀ hp₀P)
      hσM hleRawM vPos ![⟨Q, hQM⟩, ⟨a, haM⟩] hForPos fun M₀ hM₀ j hj P₀ le₀ _ _ σ₀ τ₀
      _ _ _ _ hσ₀M hτ₀M v₀ w₀ _ _ _ _ hjσ hjτ hjv hjw _ _ _ _ G₀ hG₀ _ hReal ↦ ?_
    let hzf₀ := hM₀.isZFModel; let htr₀ := hzf₀.isTransitiveClass
    have hjQ : j (w₀ 0).1 = Q := by simpa using hjw 0
    have hja : j (w₀ 1).1 = a := by simpa using hjw 1
    have hQP₀ := hPosOfReal M₀ hM₀ j hj P₀ le₀ (w₀ 0).1 (w₀ 0).2 v₀ G₀ hG₀ hjQ hjv hReal
    have ha₀Q : (w₀ 1).1 ∈ (w₀ 0).1 :=
      (elem_mem_iff htr₀ htr hj (w₀ 1).2 (w₀ 0).2).mpr (by rw [hja, hjQ]; exact haQ)
    have hσEq : σ₀ = ZFSet.checkName ∅ (ZFSet.pair (w₀ 1).1 (w₀ 1).1) :=
      elem_inj htr₀ htr hj hσ₀M (hzf₀.pfa_check_mem hzf₀.isRudimentaryClosed.empty_mem
        (hzf₀.isRudimentaryClosed.pair_mem (w₀ 1).2 (w₀ 1).2))
        (by rw [hjσ, elem_checkName hzf₀ hzf hj
          (hzf₀.isRudimentaryClosed.pair_mem (w₀ 1).2 (w₀ 1).2),
          elem_pair hzf₀ hzf hj (w₀ 1).2 (w₀ 1).2, hja])
    have hτEq : τ₀ = (v₀ 1).1 := elem_inj htr₀ htr hj hτ₀M (v₀ 1).2 (by rw [hjτ, hjv 1]; rfl)
    rw [hσEq, hτEq, ZFSet.nameVal_checkName hG₀.2.1]
    exact hQP₀.2.2.1 _ ha₀Q
  have htop : ∀ a ∈ Q, ForcesMem P le p₀ (ZFSet.checkName ∅ (ZFSet.pair a ∅)) leRaw := by
    intro a haQ
    have haM : a ∈ M := htr.mem_of_mem hQM haQ
    have hσM : ZFSet.checkName ∅ (ZFSet.pair a ∅) ∈ M :=
      hzf.pfa_check_mem hrud.empty_mem (hrud.pair_mem haM hrud.empty_mem)
    refine forcesMem_of_countable_generic hM hP hPM hleM hp₀P hp₀P (hP.2.2.1 p₀ hp₀P)
      hσM hleRawM vPos ![⟨Q, hQM⟩, ⟨a, haM⟩] hForPos fun M₀ hM₀ j hj P₀ le₀ _ _ σ₀ τ₀
      _ _ _ _ hσ₀M hτ₀M v₀ w₀ _ _ _ _ hjσ hjτ hjv hjw _ _ _ _ G₀ hG₀ _ hReal ↦ ?_
    let hzf₀ := hM₀.isZFModel; let htr₀ := hzf₀.isTransitiveClass
    have hjQ : j (w₀ 0).1 = Q := by simpa using hjw 0
    have hja : j (w₀ 1).1 = a := by simpa using hjw 1
    have hQP₀ := hPosOfReal M₀ hM₀ j hj P₀ le₀ (w₀ 0).1 (w₀ 0).2 v₀ G₀ hG₀ hjQ hjv hReal
    have ha₀Q : (w₀ 1).1 ∈ (w₀ 0).1 :=
      (elem_mem_iff htr₀ htr hj (w₀ 1).2 (w₀ 0).2).mpr (by rw [hja, hjQ]; exact haQ)
    have hσEq : σ₀ = ZFSet.checkName ∅ (ZFSet.pair (w₀ 1).1 ∅) :=
      elem_inj htr₀ htr hj hσ₀M (hzf₀.pfa_check_mem hzf₀.isRudimentaryClosed.empty_mem
        (hzf₀.isRudimentaryClosed.pair_mem (w₀ 1).2 hzf₀.isRudimentaryClosed.empty_mem))
        (by rw [hjσ, elem_checkName hzf₀ hzf hj
          (hzf₀.isRudimentaryClosed.pair_mem (w₀ 1).2 hzf₀.isRudimentaryClosed.empty_mem),
          elem_pair hzf₀ hzf hj (w₀ 1).2 hzf₀.isRudimentaryClosed.empty_mem,
          elem_empty hzf₀ hzf hj, hja])
    have hτEq : τ₀ = (v₀ 1).1 := elem_inj htr₀ htr hj hτ₀M (v₀ 1).2 (by rw [hjτ, hjv 1]; rfl)
    rw [hσEq, hτEq, ZFSet.nameVal_checkName hG₀.2.1]
    exact hQP₀.2.2.2.2 _ ha₀Q
  have htrans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ d ∈ Q, ∀ p ∈ P, ZFSet.pair p p₀ ∈ le →
      ForcesMem P le p (ZFSet.checkName ∅ (ZFSet.pair a b)) leRaw →
      ForcesMem P le p (ZFSet.checkName ∅ (ZFSet.pair b d)) leRaw →
      ForcesMem P le p (ZFSet.checkName ∅ (ZFSet.pair a d)) leRaw := by
    intro a haQ b hbQ d hdQ p hpP hpp₀ hfm₁ hfm₂
    have haM := htr.mem_of_mem hQM haQ; have hbM := htr.mem_of_mem hQM hbQ
    have hdM := htr.mem_of_mem hQM hdQ
    have hσM : ZFSet.checkName ∅ (ZFSet.pair a d) ∈ M :=
      hzf.pfa_check_mem hrud.empty_mem (hrud.pair_mem haM hdM)
    refine forcesMem_of_countable_generic hM hP hPM hleM hp₀P hpP hpp₀ hσM hleRawM
      vPos ![⟨Q, hQM⟩, ⟨a, haM⟩, ⟨b, hbM⟩, ⟨d, hdM⟩] hForPos fun M₀ hM₀ j hj P₀ le₀ _ p' σ₀ τ₀
      hP₀M hle₀M _ hp'M hσ₀M hτ₀M v₀ w₀ hjP hjle _ hjp hjσ hjτ hjv hjw hP₀ _ _ _ G₀ hG₀
      hp'G₀ hReal ↦ ?_
    let hzf₀ := hM₀.isZFModel; let htr₀ := hzf₀.isTransitiveClass
    let hrud₀ := hzf₀.isRudimentaryClosed
    have hjQ : j (w₀ 0).1 = Q := by simpa using hjw 0
    have hja : j (w₀ 1).1 = a := by simpa using hjw 1
    have hjb : j (w₀ 2).1 = b := by simpa using hjw 2
    have hjd : j (w₀ 3).1 = d := by simpa using hjw 3
    have hQP₀ := hPosOfReal M₀ hM₀ j hj P₀ le₀ (w₀ 0).1 (w₀ 0).2 v₀ G₀ hG₀ hjQ hjv hReal
    have ha₀Q : (w₀ 1).1 ∈ (w₀ 0).1 :=
      (elem_mem_iff htr₀ htr hj (w₀ 1).2 (w₀ 0).2).mpr (by rw [hja, hjQ]; exact haQ)
    have hb₀Q : (w₀ 2).1 ∈ (w₀ 0).1 :=
      (elem_mem_iff htr₀ htr hj (w₀ 2).2 (w₀ 0).2).mpr (by rw [hjb, hjQ]; exact hbQ)
    have hd₀Q : (w₀ 3).1 ∈ (w₀ 0).1 :=
      (elem_mem_iff htr₀ htr hj (w₀ 3).2 (w₀ 0).2).mpr (by rw [hjd, hjQ]; exact hdQ)
    have hτEq : τ₀ = (v₀ 1).1 := elem_inj htr₀ htr hj hτ₀M (v₀ 1).2 (by rw [hjτ, hjv 1]; rfl)
    have hchk : ∀ x y : M₀, j (ZFSet.checkName ∅ (ZFSet.pair x.1 y.1)) =
        ZFSet.checkName ∅ (ZFSet.pair (j x.1) (j y.1)) := fun x y ↦ by
      rw [elem_checkName hzf₀ hzf hj (hrud₀.pair_mem x.2 y.2), elem_pair hzf₀ hzf hj x.2 y.2]
    have hσEq : σ₀ = ZFSet.checkName ∅ (ZFSet.pair (w₀ 1).1 (w₀ 3).1) :=
      elem_inj htr₀ htr hj hσ₀M (hzf₀.pfa_check_mem hrud₀.empty_mem
        (hrud₀.pair_mem (w₀ 1).2 (w₀ 3).2)) (by rw [hjσ, hchk (w₀ 1) (w₀ 3), hja, hjd])
    have hcabM : ZFSet.checkName ∅ (ZFSet.pair (w₀ 1).1 (w₀ 2).1) ∈ M₀ :=
      hzf₀.pfa_check_mem hrud₀.empty_mem (hrud₀.pair_mem (w₀ 1).2 (w₀ 2).2)
    have hcbdM : ZFSet.checkName ∅ (ZFSet.pair (w₀ 2).1 (w₀ 3).1) ∈ M₀ :=
      hzf₀.pfa_check_mem hrud₀.empty_mem (hrud₀.pair_mem (w₀ 2).2 (w₀ 3).2)
    have hab₀ : ForcesMem P₀ le₀ p' (ZFSet.checkName ∅ (ZFSet.pair (w₀ 1).1 (w₀ 2).1)) (v₀ 1).1 :=
      (uDef_forcesMem.iff_of_isElementaryEmbedding hzf₀ hzf hj
        ![⟨P₀, hP₀M⟩, ⟨le₀, hle₀M⟩, ⟨p', hp'M⟩, ⟨_, hcabM⟩, v₀ 1]).mpr
        (by simpa [hjP, hjle, hjp, hchk, hja, hjb, hjv 1, vPos] using hfm₁)
    have hbd₀ : ForcesMem P₀ le₀ p' (ZFSet.checkName ∅ (ZFSet.pair (w₀ 2).1 (w₀ 3).1)) (v₀ 1).1 :=
      (uDef_forcesMem.iff_of_isElementaryEmbedding hzf₀ hzf hj
        ![⟨P₀, hP₀M⟩, ⟨le₀, hle₀M⟩, ⟨p', hp'M⟩, ⟨_, hcbdM⟩, v₀ 1]).mpr
        (by simpa [hjP, hjle, hjp, hchk, hjb, hjd, hjv 1, vPos] using hfm₂)
    have habG : ZFSet.pair (w₀ 1).1 (w₀ 2).1 ∈ ZFSet.nameVal G₀ (v₀ 1).1 := by
      have h := (pfaMem_truth_iff hzf₀ hP₀ hP₀M hle₀M hG₀ hcabM (v₀ 1).2).mpr
        ⟨p', hp'G₀, hab₀⟩
      rwa [ZFSet.nameVal_checkName hG₀.2.1] at h
    have hbdG : ZFSet.pair (w₀ 2).1 (w₀ 3).1 ∈ ZFSet.nameVal G₀ (v₀ 1).1 := by
      have h := (pfaMem_truth_iff hzf₀ hP₀ hP₀M hle₀M hG₀ hcbdM (v₀ 1).2).mpr
        ⟨p', hp'G₀, hbd₀⟩
      rwa [ZFSet.nameVal_checkName hG₀.2.1] at h
    rw [hσEq, hτEq, ZFSet.nameVal_checkName hG₀.2.1]
    exact hQP₀.2.2.2.1 _ ha₀Q _ hb₀Q _ hd₀Q habG hbdG
  -- Construct `leMix := mixNameLe P le Q p₀ leRaw`.
  let leMix := mixNameLe P le Q p₀ leRaw
  have hleMixM : leMix ∈ M := hzf.mixNameLe_mem hPM hleM hQM hp₀M hleRawM
  obtain ⟨hNPmix, hMixIff, _⟩ := isNamePoset_mixNameLe hP hp₀P heQ hrefl htop htrans
  have hMixVal : ZFSet.nameVal G leMix = leG := by
    rw [← hleRawVal]
    exact (pfaEq_truth_iff hzf hP hPM hleM hG hleMixM hleRawM).mpr
      ⟨p₀, hp₀G, forcesEq_mixNameLe_below hP hp₀P hSub⟩
  have hFP : IsForcedProper M P le Q leMix :=
    hM.isForcedProper_mixNameLe hP hPM hleM hQM hQ heQ hp₀P hNPmix hSub hForProp
  -- Prove the forced density step below `p₀` via countable elementary collapse.
  refine ⟨p₀, hp₀G, leMix, hleMixM, Ddot, hDdotM, hMixVal, hDdotVal, hFP, ?_⟩
  intro ξ hξom1 q hqQ s₁ hs₁P hs₁p₀
  have hξM : ξ ∈ M := htr.mem_of_mem hom1M hξom1
  have hqM : q ∈ M := htr.mem_of_mem hQM hqQ
  have hs₁M : s₁ ∈ M := htr.mem_of_mem hPM hs₁P
  let tup : Fin 12 → M :=
    ![⟨P, hPM⟩, ⟨le, hleM⟩, ⟨om1, hom1M⟩, ⟨ZFSet.checkName ∅ om1, hcom1M⟩,
      ⟨Q, hQM⟩, ⟨ZFSet.checkName ∅ Q, hcQM⟩, ⟨Ddot, hDdotM⟩, ⟨leRaw, hleRawM⟩,
      ⟨p₀, hp₀M⟩, ⟨s₁, hs₁M⟩, ⟨ξ, hξM⟩, ⟨q, hqM⟩]
  obtain ⟨M₀, j, hM₀cnt, hM₀, hj, hcov⟩ := hM.exists_countable_elementary_collapse tup
  let hzf₀ := hM₀.isZFModel; let htr₀ := hzf₀.isTransitiveClass
  let hrud₀ := hzf₀.isRudimentaryClosed
  obtain ⟨P₀, hP₀M, hjP⟩ := hcov 0
  obtain ⟨le₀, hle₀M, hjle⟩ := hcov 1
  obtain ⟨om1₀, hom1₀M, hjom1⟩ := hcov 2
  obtain ⟨com1₀, hcom1₀M, hjcom1⟩ := hcov 3
  obtain ⟨Q₀, hQ₀M, hjQ⟩ := hcov 4
  obtain ⟨cQ₀, hcQ₀M, hjcQ⟩ := hcov 5
  obtain ⟨D₀, hD₀M, hjD⟩ := hcov 6
  obtain ⟨leR₀, hleR₀M, hjleR⟩ := hcov 7
  obtain ⟨p₀', hp₀'M, hjp₀⟩ := hcov 8
  obtain ⟨s₁', hs₁'M, hjs₁⟩ := hcov 9
  obtain ⟨ξ₀, hξ₀M, hjξ⟩ := hcov 10
  obtain ⟨q₀, hq₀M, hjq⟩ := hcov 11
  simp only [tup, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at hjP hjle hjom1 hjcom1 hjQ hjcQ hjD hjleR hjp₀ hjs₁ hjξ hjq
  have hje := elem_empty hzf₀ hzf hj
  have hP₀ : ZFSet.IsZFForcingPoset P₀ le₀ ∅ :=
    (uDef_isForcingPoset.iff_of_isElementaryEmbedding htr₀ htr hj
      ![⟨P₀, hP₀M⟩, ⟨le₀, hle₀M⟩, ⟨∅, hrud₀.empty_mem⟩]).mpr (by simpa [hjP, hjle, hje] using hP)
  have hcom1Eq : com1₀ = ZFSet.checkName ∅ om1₀ :=
    elem_inj htr₀ htr hj hcom1₀M (hzf₀.pfa_check_mem hrud₀.empty_mem hom1₀M)
      (by rw [hjcom1, elem_checkName hzf₀ hzf hj hom1₀M, hjom1])
  have hcQEq : cQ₀ = ZFSet.checkName ∅ Q₀ :=
    elem_inj htr₀ htr hj hcQ₀M (hzf₀.pfa_check_mem hrud₀.empty_mem hQ₀M)
      (by rw [hjcQ, elem_checkName hzf₀ hzf hj hQ₀M, hjQ])
  have hp₀'P : p₀' ∈ P₀ := (elem_mem_iff htr₀ htr hj hp₀'M hP₀M).mpr (by rw [hjp₀, hjP]; exact hp₀P)
  have hs₁'P : s₁' ∈ P₀ := (elem_mem_iff htr₀ htr hj hs₁'M hP₀M).mpr (by rw [hjs₁, hjP]; exact hs₁P)
  have hs₁p₀' : ZFSet.pair s₁' p₀' ∈ le₀ :=
    (uDef_pairMem.iff_of_isElementaryEmbedding htr₀ htr hj
      ![⟨s₁', hs₁'M⟩, ⟨p₀', hp₀'M⟩, ⟨le₀, hle₀M⟩]).mpr (by simpa [hjs₁, hjp₀, hjle] using hs₁p₀)
  have hξ₀om1 : ξ₀ ∈ om1₀ :=
    (elem_mem_iff htr₀ htr hj hξ₀M hom1₀M).mpr (by rw [hjξ, hjom1]; exact hξom1)
  have hq₀Q : q₀ ∈ Q₀ := (elem_mem_iff htr₀ htr hj hq₀M hQ₀M).mpr (by rw [hjq, hjQ]; exact hqQ)
  let vDen₀ : Fin 4 → M₀ :=
    ![⟨com1₀, hcom1₀M⟩, ⟨cQ₀, hcQ₀M⟩, ⟨D₀, hD₀M⟩, ⟨leR₀, hleR₀M⟩]
  have hForDen₀ : PfaForces M₀ P₀ le₀ p₀' φDen (fun i ↦ (vDen₀ i).1) default := by
    let args₀ : Fin (3 + 4) → M₀ :=
      ![⟨P₀, hP₀M⟩, ⟨le₀, hle₀M⟩, ⟨p₀', hp₀'M⟩,
        ⟨com1₀, hcom1₀M⟩, ⟨cQ₀, hcQ₀M⟩, ⟨D₀, hD₀M⟩, ⟨leR₀, hleR₀M⟩]
    have h1 := ((uDef_forces_formula φDen).iff_of_isElementaryEmbedding hzf₀ hzf hj args₀).mpr (by
      have hEq : (fun i : Fin 4 ↦ j (args₀ ⟨3 + i.1, by omega⟩).1) = fun i ↦ (vDen i).1 := by
        funext i; fin_cases i <;> simp [args₀, vDen, hjcom1, hjcQ, hjD, hjleR]
      simpa [args₀, hjP, hjle, hjp₀, hEq] using hForDen)
    have hEq0 : (fun i : Fin 4 ↦ (args₀ ⟨3 + i.1, by omega⟩).1) = fun i ↦ (vDen₀ i).1 := by
      funext i; fin_cases i <;> rfl
    simpa [args₀, hEq0] using h1
  obtain ⟨G₀, hs₁'G₀, hG₀⟩ := exists_isGenericFilter_of_countable hM₀cnt hP₀ hs₁'P
  have hp₀'G₀ : p₀' ∈ G₀ := hG₀.2.2.1 s₁' hs₁'G₀ p₀' hp₀'P hs₁p₀'
  have hRealDen := (forces_formula_truth_iff hzf₀ hP₀ hP₀M hle₀M hG₀ vDen₀ φDen).mpr
    ⟨p₀', hp₀'G₀, hForDen₀⟩
  have hDenG₀ : ∀ ξ' ∈ om1₀, ∀ q' ∈ Q₀, ∃ a' ∈ Q₀,
      ZFSet.pair ξ' a' ∈ ZFSet.nameVal G₀ D₀ ∧ ZFSet.pair a' q' ∈ ZFSet.nameVal G₀ leR₀ := by
    have hR := (hφDen (M₀.genericExtension G₀) (genericExtension_isTransitiveClass htr₀ G₀) _).mpr
      hRealDen
    simpa [vDen₀, hcom1Eq, hcQEq, ZFSet.nameVal_checkName hG₀.2.1] using hR
  obtain ⟨a₀, ha₀Q, hξaD, haqL⟩ := hDenG₀ ξ₀ hξ₀om1 q₀ hq₀Q
  have ha₀M : a₀ ∈ M₀ := htr₀.mem_of_mem hQ₀M ha₀Q
  have hcξaM : ZFSet.checkName ∅ (ZFSet.pair ξ₀ a₀) ∈ M₀ :=
    hzf₀.pfa_check_mem hrud₀.empty_mem (hrud₀.pair_mem hξ₀M ha₀M)
  have hcaqM : ZFSet.checkName ∅ (ZFSet.pair a₀ q₀) ∈ M₀ :=
    hzf₀.pfa_check_mem hrud₀.empty_mem (hrud₀.pair_mem ha₀M hq₀M)
  obtain ⟨t₁, ht₁G₀, ht₁D⟩ := (pfaMem_truth_iff hzf₀ hP₀ hP₀M hle₀M hG₀ hcξaM hD₀M).mp
    (by rw [ZFSet.nameVal_checkName hG₀.2.1]; exact hξaD)
  obtain ⟨t₂, ht₂G₀, ht₂L⟩ := (pfaMem_truth_iff hzf₀ hP₀ hP₀M hle₀M hG₀ hcaqM hleR₀M).mp
    (by rw [ZFSet.nameVal_checkName hG₀.2.1]; exact haqL)
  obtain ⟨t₁₂, ht₁₂G₀, ht12_1, ht12_2⟩ := hG₀.2.2.2.1 t₁ ht₁G₀ t₂ ht₂G₀
  obtain ⟨s₂₀, hs₂₀G₀, hs₂₀s₁, hs₂₀12⟩ := hG₀.2.2.2.1 s₁' hs₁'G₀ t₁₂ ht₁₂G₀
  have hs₂₀P : s₂₀ ∈ P₀ := hG₀.1 s₂₀ hs₂₀G₀
  have hs₂₀M : s₂₀ ∈ M₀ := htr₀.mem_of_mem hP₀M hs₂₀P
  have hs₂₀D : ForcesMem P₀ le₀ s₂₀ (ZFSet.checkName ∅ (ZFSet.pair ξ₀ a₀)) D₀ :=
    ForcesMem.mono hP₀ hs₂₀P
      (hP₀.2.2.2.1 s₂₀ hs₂₀P t₁₂ (hG₀.1 _ ht₁₂G₀) t₁ (hG₀.1 _ ht₁G₀) hs₂₀12 ht12_1) ht₁D
  have hs₂₀L : ForcesMem P₀ le₀ s₂₀ (ZFSet.checkName ∅ (ZFSet.pair a₀ q₀)) leR₀ :=
    ForcesMem.mono hP₀ hs₂₀P
      (hP₀.2.2.2.1 s₂₀ hs₂₀P t₁₂ (hG₀.1 _ ht₁₂G₀) t₂ (hG₀.1 _ ht₂G₀) hs₂₀12 ht12_2) ht₂L
  have hjs₂P : j s₂₀ ∈ P := hjP ▸ (elem_mem_iff htr₀ htr hj hs₂₀M hP₀M).mp hs₂₀P
  have hjs₂s₁ : ZFSet.pair (j s₂₀) s₁ ∈ le := by
    have h1 := (uDef_pairMem.iff_of_isElementaryEmbedding htr₀ htr hj
      ![⟨s₂₀, hs₂₀M⟩, ⟨s₁', hs₁'M⟩, ⟨le₀, hle₀M⟩]).mp hs₂₀s₁
    simpa [hjs₁, hjle] using h1
  have hjaQ : j a₀ ∈ Q := hjQ ▸ (elem_mem_iff htr₀ htr hj ha₀M hQ₀M).mp ha₀Q
  have hjcξa : j (ZFSet.checkName ∅ (ZFSet.pair ξ₀ a₀)) =
      ZFSet.checkName ∅ (ZFSet.pair ξ (j a₀)) := by
    rw [elem_checkName hzf₀ hzf hj (hrud₀.pair_mem hξ₀M ha₀M),
      elem_pair hzf₀ hzf hj hξ₀M ha₀M, hjξ]
  have hjcaq : j (ZFSet.checkName ∅ (ZFSet.pair a₀ q₀)) =
      ZFSet.checkName ∅ (ZFSet.pair (j a₀) q) := by
    rw [elem_checkName hzf₀ hzf hj (hrud₀.pair_mem ha₀M hq₀M),
      elem_pair hzf₀ hzf hj ha₀M hq₀M, hjq]
  have hfmD : ForcesMem P le (j s₂₀) (ZFSet.checkName ∅ (ZFSet.pair ξ (j a₀))) Ddot := by
    have h1 := (uDef_forcesMem.iff_of_isElementaryEmbedding hzf₀ hzf hj
      ![⟨P₀, hP₀M⟩, ⟨le₀, hle₀M⟩, ⟨s₂₀, hs₂₀M⟩, ⟨_, hcξaM⟩, ⟨D₀, hD₀M⟩]).mp hs₂₀D
    simpa [hjP, hjle, hjcξa, hjD] using h1
  have hfmRaw : ForcesMem P le (j s₂₀) (ZFSet.checkName ∅ (ZFSet.pair (j a₀) q)) leRaw := by
    have h1 := (uDef_forcesMem.iff_of_isElementaryEmbedding hzf₀ hzf hj
      ![⟨P₀, hP₀M⟩, ⟨le₀, hle₀M⟩, ⟨s₂₀, hs₂₀M⟩, ⟨_, hcaqM⟩, ⟨leR₀, hleR₀M⟩]).mp hs₂₀L
    simpa [hjP, hjle, hjcaq, hjleR] using h1
  have hjs₂p₀ : ZFSet.pair (j s₂₀) p₀ ∈ le := hP.2.2.2.1 _ hjs₂P s₁ hs₁P p₀ hp₀P hjs₂s₁ hs₁p₀
  exact ⟨j s₂₀, hjs₂P, hjs₂s₁, j a₀, hjaQ, hfmD,
    (hMixIff _ hjaQ q hqQ _ hjs₂P hjs₂p₀).mpr hfmRaw⟩

end NameExtraction

/-! ### 3. Filter Construction from a Reflected Forced Base -/

section FilterFromBase

private theorem uDef_exPairRight :
    UniformDef IsTransitiveClass.{u} 3
      (fun _ xs ↦ ∃ y ∈ (xs 1).1, ZFSet.pair (xs 0).1 y ∈ (xs 2).1) :=
  UniformDef.congr (fun _ htr xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ⟨y, hy, hp⟩ ↦ ⟨⟨y, htr.mem_of_mem (xs 1).2 hy⟩, hy, hp⟩,
      fun ⟨y, hy, hp⟩ ↦ ⟨y.1, hy, hp⟩⟩) <|
    UniformDef.ex <| (UniformDef.of_mem 0 2).and (uDef_pairMem.relabel ![1, 0, 3])

private theorem uDef_exPairLeft :
    UniformDef IsTransitiveClass.{u} 3
      (fun _ xs ↦ ∃ a ∈ (xs 1).1, ZFSet.pair a (xs 0).1 ∈ (xs 2).1) :=
  UniformDef.congr (fun _ htr xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ⟨a, ha, hp⟩ ↦ ⟨⟨a, htr.mem_of_mem (xs 1).2 ha⟩, ha, hp⟩,
      fun ⟨a, ha, hp⟩ ↦ ⟨a.1, ha, hp⟩⟩) <|
    UniformDef.ex <| (UniformDef.of_mem 0 2).and (uDef_pairMem.relabel ![0, 1, 3])

private theorem uDef_dirDense :
    UniformDef IsZFModel.{u} 11
      (fun _ xs ↦
        ¬ IsModelCompat (xs 1).1 (xs 2).1 (xs 0).1 (xs 3).1 ∨
        ¬ IsModelCompat (xs 1).1 (xs 2).1 (xs 0).1 (xs 4).1 ∨
        ¬ IsModelCompat (xs 1).1 (xs 2).1 (xs 0).1 (xs 5).1 ∨
        ∃ d ∈ (xs 6).1, ZFSet.pair d (xs 0).1 ∈ (xs 7).1 ∧
          ForcesMem (xs 1).1 (xs 2).1 (xs 0).1
            (ZFSet.checkName ∅ (ZFSet.pair d (xs 8).1)) (xs 10).1 ∧
          ForcesMem (xs 1).1 (xs 2).1 (xs 0).1
            (ZFSet.checkName ∅ (ZFSet.pair d (xs 9).1)) (xs 10).1) :=
  UniformDef.congr (fun _ hzf xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact or_congr_right <| or_congr_right <| or_congr_right
      ⟨fun ⟨d, hd, h1, h2, h3⟩ ↦
          ⟨⟨d, hzf.isTransitiveClass.mem_of_mem (xs 6).2 hd⟩, hd, h1, h2, h3⟩,
       fun ⟨d, hd, h1, h2, h3⟩ ↦ ⟨d.1, hd, h1, h2, h3⟩⟩) <|
    ((uDef_isModelCompat.mono fun _ h ↦ h.isTransitiveClass).relabel ![1, 2, 0, 3]).not.or <|
    ((uDef_isModelCompat.mono fun _ h ↦ h.isTransitiveClass).relabel ![1, 2, 0, 4]).not.or <|
    ((uDef_isModelCompat.mono fun _ h ↦ h.isTransitiveClass).relabel ![1, 2, 0, 5]).not.or <|
    UniformDef.ex <| (UniformDef.of_mem 0 7).and <|
      ((uDef_pairMem.mono fun _ h ↦ h.isTransitiveClass).relabel ![0, 1, 8]).and <|
      (uDef_pairCheckForce.relabel ![0, 9, 2, 3, 1, 11]).and
        (uDef_pairCheckForce.relabel ![0, 10, 2, 3, 1, 11])

private theorem uDef_denDense :
    UniformDef IsZFModel.{u} 8
      (fun _ xs ↦
        ¬ IsModelCompat (xs 1).1 (xs 2).1 (xs 0).1 (xs 3).1 ∨
        ∃ a ∈ (xs 4).1, ZFSet.pair a (xs 0).1 ∈ (xs 5).1 ∧
          ForcesMem (xs 1).1 (xs 2).1 (xs 0).1
            (ZFSet.checkName ∅ (ZFSet.pair (xs 6).1 a)) (xs 7).1) :=
  UniformDef.congr (fun _ hzf xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact or_congr_right
      ⟨fun ⟨a, ha, h1, h2⟩ ↦ ⟨⟨a, hzf.isTransitiveClass.mem_of_mem (xs 4).2 ha⟩, ha, h1, h2⟩,
       fun ⟨a, ha, h1, h2⟩ ↦ ⟨a.1, ha, h1, h2⟩⟩) <|
    ((uDef_isModelCompat.mono fun _ h ↦ h.isTransitiveClass).relabel ![1, 2, 0, 3]).not.or <|
    UniformDef.ex <| (UniformDef.of_mem 0 5).and <|
      ((uDef_pairMem.mono fun _ h ↦ h.isTransitiveClass).relabel ![0, 1, 6]).and
        (uDef_pairCheckForce.relabel ![7, 0, 2, 3, 1, 8])

/-- Given a reflected forced filter base `τ ∈ M` below `p₀ ∈ G`, builds a filter `H ∈ M[G]` on
`(Q, leG, ∅)` meeting every `ξ ∈ M.modelOmegaOne.toZFSet` slice of `R_D`. -/
private theorem filter_of_forcedBase {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {P le Q leMix Ddot p₀ τ leG R_D : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset P le ∅) (hPM : P ∈ M) (hleM : le ∈ M)
    (hQM : Q ∈ M) (heQ : (∅ : ZFSet.{u}) ∈ Q)
    (hleMixM : leMix ∈ M) (hDdotM : Ddot ∈ M) (hτM : τ ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter P le ∅ G)
    (hp₀G : p₀ ∈ G) (hMixVal : ZFSet.nameVal G leMix = leG)
    (hDVal : ZFSet.nameVal G Ddot = R_D) (hQP : ZFSet.IsZFForcingPoset Q leG ∅)
    (hτ0 : ZFSet.pair (∅ : ZFSet.{u}) p₀ ∈ τ)
    (hdir : ∀ a₁ ∈ Q, ∀ a₂ ∈ Q, ∀ p₁ ∈ P, ∀ p₂ ∈ P,
      ZFSet.pair a₁ p₁ ∈ τ → ZFSet.pair a₂ p₂ ∈ τ →
      ∀ r ∈ P, ZFSet.pair r p₀ ∈ le → ZFSet.pair r p₁ ∈ le → ZFSet.pair r p₂ ∈ le →
        ∃ r' ∈ P, ZFSet.pair r' r ∈ le ∧ ∃ d ∈ Q, ZFSet.pair d r' ∈ τ ∧
          ForcesMem P le r' (ZFSet.checkName ∅ (ZFSet.pair d a₁)) leMix ∧
          ForcesMem P le r' (ZFSet.checkName ∅ (ZFSet.pair d a₂)) leMix)
    (hden : ∀ ξ ∈ M.modelOmegaOne.toZFSet, ∀ r ∈ P, ZFSet.pair r p₀ ∈ le →
      ∃ r' ∈ P, ZFSet.pair r' r ∈ le ∧ ∃ a ∈ Q, ZFSet.pair a r' ∈ τ ∧
        ForcesMem P le r' (ZFSet.checkName ∅ (ZFSet.pair ξ a)) Ddot) :
    ∃ H ∈ M.genericExtension G,
      IsModelFilterIn Q leG ∅ H ∧
      ∀ ξ ∈ M.modelOmegaOne.toZFSet, ∃ a ∈ H, ZFSet.pair ξ a ∈ R_D := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  let MG := M.genericExtension G
  have hMGzfc := genericExtension_isZFCModel hM hP hPM hleM hG
  have hMGzf := hMGzfc.isZFModel
  have hMsub : M ⊆ MG := pfa_subset_genExt hzf hrud.empty_mem hG
  have hp₀P : p₀ ∈ P := hG.1 p₀ hp₀G
  have hp₀M : p₀ ∈ M := htr.mem_of_mem hPM hp₀P
  have hQMG : Q ∈ MG := hMsub hQM
  have hτMG : τ ∈ MG := hMsub hτM
  have hleGMG : leG ∈ MG := ⟨leMix, hleMixM, hMixVal⟩
  obtain ⟨gName, hgNameM, hgSpec⟩ := hzf.exists_gName hPM hrud.empty_mem
  let gSet := ZFSet.nameVal G gName
  have hgSetMG : gSet ∈ MG := ⟨gName, hgNameM, rfl⟩
  have hgIff : ∀ z, z ∈ gSet ↔ z ∈ G := hgSpec G hG.1 hG.2.1
  -- Centered base `B := {a ∈ Q | ∃ p ∈ gSet, pair a p ∈ τ} ∈ MG`.
  let B := Q.sep fun a ↦ ∃ p ∈ gSet, ZFSet.pair a p ∈ τ
  have hBMG : B ∈ MG := sep_mem_of_uDef_trans hMGzf uDef_exPairRight hQMG
    ![⟨gSet, hgSetMG⟩, ⟨τ, hτMG⟩] (fun _ _ ↦ by simp)
  have hBiff : ∀ a, a ∈ B ↔ a ∈ Q ∧ ∃ p ∈ G, ZFSet.pair a p ∈ τ := fun a ↦ by
    simp only [B, ZFSet.mem_sep, hgIff]
  have hCompatG : ∀ p ∈ G, ∀ q ∈ G, IsModelCompat P le p q := fun p hp q hq ↦ by
    obtain ⟨r, hrG, hrp, hrq⟩ := hG.2.2.2.1 p hp q hq
    exact ⟨hG.1 p hp, hG.1 q hq, r, hG.1 r hrG, hrp, hrq⟩
  have h0B : (∅ : ZFSet.{u}) ∈ B := (hBiff ∅).mpr ⟨heQ, p₀, hp₀G, hτ0⟩
  have hBdir : ∀ a₁ ∈ B, ∀ a₂ ∈ B, ∃ d ∈ B, ZFSet.pair d a₁ ∈ leG ∧ ZFSet.pair d a₂ ∈ leG := by
    intro a₁ ha₁B a₂ ha₂B
    obtain ⟨ha₁Q, p₁, hp₁G, hp₁τ⟩ := (hBiff a₁).mp ha₁B
    obtain ⟨ha₂Q, p₂, hp₂G, hp₂τ⟩ := (hBiff a₂).mp ha₂B
    have ha₁M := htr.mem_of_mem hQM ha₁Q; have ha₂M := htr.mem_of_mem hQM ha₂Q
    have hp₁P := hG.1 p₁ hp₁G; have hp₂P := hG.1 p₂ hp₂G
    have hp₁M := htr.mem_of_mem hPM hp₁P; have hp₂M := htr.mem_of_mem hPM hp₂P
    let E := P.sep fun r' ↦
      ¬ IsModelCompat P le r' p₀ ∨ ¬ IsModelCompat P le r' p₁ ∨ ¬ IsModelCompat P le r' p₂ ∨
      ∃ d ∈ Q, ZFSet.pair d r' ∈ τ ∧
        ForcesMem P le r' (ZFSet.checkName ∅ (ZFSet.pair d a₁)) leMix ∧
        ForcesMem P le r' (ZFSet.checkName ∅ (ZFSet.pair d a₂)) leMix
    have hEM : E ∈ M := sep_mem_of_uniformDef hzf uDef_dirDense hPM
      ![⟨P, hPM⟩, ⟨le, hleM⟩, ⟨p₀, hp₀M⟩, ⟨p₁, hp₁M⟩, ⟨p₂, hp₂M⟩,
        ⟨Q, hQM⟩, ⟨τ, hτM⟩, ⟨a₁, ha₁M⟩, ⟨a₂, ha₂M⟩, ⟨leMix, hleMixM⟩]
      (fun _ _ ↦ by simp)
    have hEdense : ∀ r ∈ P, ∃ e ∈ E, ZFSet.pair e r ∈ le := by
      intro r hrP
      by_cases hc0 : IsModelCompat P le r p₀
      · obtain ⟨_, _, r₁, hr₁P, hr₁r, hr₁p₀⟩ := hc0
        by_cases hc1 : IsModelCompat P le r₁ p₁
        · obtain ⟨_, _, r₂, hr₂P, hr₂r₁, hr₂p₁⟩ := hc1
          have hr₂r := hP.2.2.2.1 r₂ hr₂P r₁ hr₁P r hrP hr₂r₁ hr₁r
          have hr₂p₀ := hP.2.2.2.1 r₂ hr₂P r₁ hr₁P p₀ hp₀P hr₂r₁ hr₁p₀
          by_cases hc2 : IsModelCompat P le r₂ p₂
          · obtain ⟨_, _, r₃, hr₃P, hr₃r₂, hr₃p₂⟩ := hc2
            have hr₃r := hP.2.2.2.1 r₃ hr₃P r₂ hr₂P r hrP hr₃r₂ hr₂r
            have hr₃p₀ := hP.2.2.2.1 r₃ hr₃P r₂ hr₂P p₀ hp₀P hr₃r₂ hr₂p₀
            have hr₃p₁ := hP.2.2.2.1 r₃ hr₃P r₂ hr₂P p₁ hp₁P hr₃r₂ hr₂p₁
            obtain ⟨r', hr'P, hr'r₃, d, hdQ, hdr'τ, hfm1, hfm2⟩ :=
              hdir a₁ ha₁Q a₂ ha₂Q p₁ hp₁P p₂ hp₂P hp₁τ hp₂τ r₃ hr₃P hr₃p₀ hr₃p₁ hr₃p₂
            exact ⟨r', ZFSet.mem_sep.mpr ⟨hr'P, .inr (.inr (.inr ⟨d, hdQ, hdr'τ, hfm1, hfm2⟩))⟩,
              hP.2.2.2.1 r' hr'P r₃ hr₃P r hrP hr'r₃ hr₃r⟩
          · exact ⟨r₂, ZFSet.mem_sep.mpr ⟨hr₂P, .inr (.inr (.inl hc2))⟩, hr₂r⟩
        · exact ⟨r₁, ZFSet.mem_sep.mpr ⟨hr₁P, .inr (.inl hc1)⟩, hr₁r⟩
      · exact ⟨r, ZFSet.mem_sep.mpr ⟨hrP, .inl hc0⟩, hP.2.2.1 r hrP⟩
    obtain ⟨r', hr'G, hr'E⟩ := hG.2.2.2.2 E hEM ZFSet.sep_subset hEdense
    have hr'Body := (ZFSet.mem_sep.mp hr'E).2
    rcases hr'Body with hnc0 | hnc1 | hnc2 | ⟨d, hdQ, hdr'τ, hfm1, hfm2⟩
    · exact (hnc0 (hCompatG r' hr'G p₀ hp₀G)).elim
    · exact (hnc1 (hCompatG r' hr'G p₁ hp₁G)).elim
    · exact (hnc2 (hCompatG r' hr'G p₂ hp₂G)).elim
    · have hdM := htr.mem_of_mem hQM hdQ
      have h1 : ZFSet.pair d a₁ ∈ leG := by
        have h := (pfaMem_truth_iff hzf hP hPM hleM hG
          (hzf.pfa_check_mem hrud.empty_mem (hrud.pair_mem hdM ha₁M)) hleMixM).mpr
          ⟨r', hr'G, hfm1⟩
        rwa [ZFSet.nameVal_checkName hG.2.1, hMixVal] at h
      have h2 : ZFSet.pair d a₂ ∈ leG := by
        have h := (pfaMem_truth_iff hzf hP hPM hleM hG
          (hzf.pfa_check_mem hrud.empty_mem (hrud.pair_mem hdM ha₂M)) hleMixM).mpr
          ⟨r', hr'G, hfm2⟩
        rwa [ZFSet.nameVal_checkName hG.2.1, hMixVal] at h
      exact ⟨d, (hBiff d).mpr ⟨hdQ, r', hr'G, hdr'τ⟩, h1, h2⟩
  have hBden : ∀ ξ ∈ M.modelOmegaOne.toZFSet, ∃ a ∈ B, ZFSet.pair ξ a ∈ R_D := by
    intro ξ hξ
    have hξM : ξ ∈ M := htr.mem_of_mem hzf.pfa_omegaOne_spec.2.1.1 hξ
    let E := P.sep fun r' ↦
      ¬ IsModelCompat P le r' p₀ ∨
      ∃ a ∈ Q, ZFSet.pair a r' ∈ τ ∧
        ForcesMem P le r' (ZFSet.checkName ∅ (ZFSet.pair ξ a)) Ddot
    have hEM : E ∈ M := sep_mem_of_uniformDef hzf uDef_denDense hPM
      ![⟨P, hPM⟩, ⟨le, hleM⟩, ⟨p₀, hp₀M⟩, ⟨Q, hQM⟩, ⟨τ, hτM⟩, ⟨ξ, hξM⟩, ⟨Ddot, hDdotM⟩]
      (fun _ _ ↦ by simp)
    have hEdense : ∀ r ∈ P, ∃ e ∈ E, ZFSet.pair e r ∈ le := by
      intro r hrP
      by_cases hc0 : IsModelCompat P le r p₀
      · obtain ⟨_, _, r₁, hr₁P, hr₁r, hr₁p₀⟩ := hc0
        obtain ⟨r', hr'P, hr'r₁, a, haQ, har'τ, hfm⟩ := hden ξ hξ r₁ hr₁P hr₁p₀
        exact ⟨r', ZFSet.mem_sep.mpr ⟨hr'P, .inr ⟨a, haQ, har'τ, hfm⟩⟩,
          hP.2.2.2.1 r' hr'P r₁ hr₁P r hrP hr'r₁ hr₁r⟩
      · exact ⟨r, ZFSet.mem_sep.mpr ⟨hrP, .inl hc0⟩, hP.2.2.1 r hrP⟩
    obtain ⟨r', hr'G, hr'E⟩ := hG.2.2.2.2 E hEM ZFSet.sep_subset hEdense
    rcases (ZFSet.mem_sep.mp hr'E).2 with hnc0 | ⟨a, haQ, har'τ, hfm⟩
    · exact (hnc0 (hCompatG r' hr'G p₀ hp₀G)).elim
    · have haM := htr.mem_of_mem hQM haQ
      have hRDmem : ZFSet.pair ξ a ∈ R_D := by
        have h := (pfaMem_truth_iff hzf hP hPM hleM hG
          (hzf.pfa_check_mem hrud.empty_mem (hrud.pair_mem hξM haM)) hDdotM).mpr
          ⟨r', hr'G, hfm⟩
        rwa [ZFSet.nameVal_checkName hG.2.1, hDVal] at h
      exact ⟨a, (hBiff a).mpr ⟨haQ, r', hr'G, har'τ⟩, hRDmem⟩
  -- Upward closure `H := {q ∈ Q | ∃ a ∈ B, pair a q ∈ leG} ∈ MG`.
  let H := Q.sep fun q ↦ ∃ a ∈ B, ZFSet.pair a q ∈ leG
  have hHMG : H ∈ MG := sep_mem_of_uDef_trans hMGzf uDef_exPairLeft hQMG
    ![⟨B, hBMG⟩, ⟨leG, hleGMG⟩] (fun _ _ ↦ by simp)
  refine ⟨H, hHMG, ⟨ZFSet.sep_subset, ZFSet.mem_sep.mpr ⟨heQ, ∅, h0B, hQP.2.2.1 ∅ heQ⟩,
    ?_, ?_⟩, ?_⟩
  · intro p hpH q hqQ hpq
    obtain ⟨hpQ, a, haB, hap⟩ := ZFSet.mem_sep.mp hpH
    exact ZFSet.mem_sep.mpr ⟨hqQ, a, haB,
      hQP.2.2.2.1 a (ZFSet.sep_subset haB) p hpQ q hqQ hap hpq⟩
  · intro p hpH q hqH
    obtain ⟨hpQ, a₁, ha₁B, ha₁p⟩ := ZFSet.mem_sep.mp hpH
    obtain ⟨hqQ, a₂, ha₂B, ha₂q⟩ := ZFSet.mem_sep.mp hqH
    obtain ⟨d, hdB, hda₁, hda₂⟩ := hBdir a₁ ha₁B a₂ ha₂B
    have hdQ : d ∈ Q := ZFSet.sep_subset hdB
    exact ⟨d, ZFSet.mem_sep.mpr ⟨hdQ, d, hdB, hQP.2.2.1 d hdQ⟩,
      hQP.2.2.2.1 d hdQ a₁ (ZFSet.sep_subset ha₁B) p hpQ hda₁ ha₁p,
      hQP.2.2.2.1 d hdQ a₂ (ZFSet.sep_subset ha₂B) q hqQ hda₂ ha₂q⟩
  · intro ξ hξ
    obtain ⟨a, haB, hξa⟩ := hBden ξ hξ
    have haQ : a ∈ Q := ZFSet.sep_subset haB
    exact ⟨a, ZFSet.mem_sep.mpr ⟨haQ, a, haB, hQP.2.2.1 a haQ⟩, hξa⟩

end FilterFromBase

/-! ### 4. Proper Forcing Axiom (`PFA`) in the Generic Extension -/

section PFAModel

private theorem uDef_denseRel :
    UniformDef IsTransitiveClass.{u} 5
      (fun _ xs ↦
        ∃ ξ a : ZFSet.{u}, (xs 0).1 = ZFSet.pair ξ a ∧
          ((∃ D ∈ (xs 1).1, ZFSet.pair D ξ ∈ (xs 2).1 ∧
              ∃ q ∈ D, ZFSet.pair q a ∈ (xs 3).1) ∨
           ((¬ ∃ D ∈ (xs 1).1, ZFSet.pair D ξ ∈ (xs 2).1) ∧
              ∃ q ∈ (xs 4).1, ZFSet.pair q a ∈ (xs 3).1))) :=
  UniformDef.congr (fun C htr xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · rintro ⟨ξ, a, hEq, hcase⟩
      have hξC : ξ ∈ C := pfa_pairL_mem htr (hEq ▸ (xs 0).2)
      have haC : a ∈ C := pfa_pairR_mem htr (hEq ▸ (xs 0).2)
      refine ⟨⟨ξ, hξC⟩, ⟨a, haC⟩, hEq, ?_⟩
      rcases hcase with ⟨D, hD, hDf, q, hqD, hqa⟩ | ⟨hno, q, hqD₀, hqa⟩
      · left
        have hDC : D ∈ C := htr.mem_of_mem (xs 1).2 hD
        exact ⟨⟨D, hDC⟩, hD, hDf, ⟨q, htr.mem_of_mem hDC hqD⟩, hqD, hqa⟩
      · right
        exact ⟨fun ⟨D, hD, hDf⟩ ↦ hno ⟨D.1, hD, hDf⟩,
          ⟨q, htr.mem_of_mem (xs 4).2 hqD₀⟩, hqD₀, hqa⟩
    · rintro ⟨ξ, a, hEq, hcase⟩
      refine ⟨ξ.1, a.1, hEq, ?_⟩
      rcases hcase with ⟨D, hD, hDf, q, hqD, hqa⟩ | ⟨hno, q, hqD₀, hqa⟩
      · exact .inl ⟨D.1, hD, hDf, q.1, hqD, hqa⟩
      · exact .inr ⟨fun ⟨D, hD, hDf⟩ ↦ hno ⟨⟨D, htr.mem_of_mem (xs 1).2 hD⟩, hD, hDf⟩,
          q.1, hqD₀, hqa⟩) <|
    UniformDef.ex <| UniformDef.ex <|
      (uDef_isPair.relabel ![1, 0, 2]).and <|
      (UniformDef.ex <| (UniformDef.of_mem 0 4).and <|
        (uDef_pairMem.relabel ![0, 2, 5]).and <|
        UniformDef.ex <| (UniformDef.of_mem 0 1).and (uDef_pairMem.relabel ![0, 2, 7])).or <|
      ((UniformDef.ex <| (UniformDef.of_mem 0 4).and (uDef_pairMem.relabel ![0, 2, 5])).not).and <|
        UniformDef.ex <| (UniformDef.of_mem 0 7).and (uDef_pairMem.relabel ![0, 1, 6])

private theorem satisfiesModelPFA_genericExtension {M : ZFClass.{u}} (hM : M.IsZFCModel)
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
    (hPropκ : M.IsModelProper (csPoset F κ.toZFSet) (csLe F κ.toZFSet) ∅)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter (csPoset F κ.toZFSet) (csLe F κ.toZFSet) ∅ G) :
    (M.genericExtension G).SatisfiesModelPFA := by
  let hzf := hM.isZFModel; let hrud := hzf.isRudimentaryClosed
  let P := csPoset F κ.toZFSet; let le := csLe F κ.toZFSet
  have hP := hPropκ.1; have hPM := hPropκ.2.1; have hleM := hPropκ.2.2.1
  let MG := M.genericExtension G
  have hMG := genericExtension_isZFCModel hM hP hPM hleM hG
  have hMGzf := hMG.isZFModel; have hMGtr := hMGzf.isTransitiveClass
  have hMGrud := hMGzf.isRudimentaryClosed
  have hω1Eq : MG.modelOmegaOne = M.modelOmegaOne :=
    hM.isModelProper_preserves_omegaOne hPropκ hG
  let om1 := M.modelOmegaOne.toZFSet
  have hom1M : om1 ∈ M := hzf.pfa_omegaOne_spec.2.1.1
  have hom1MG : om1 ∈ MG := pfa_subset_genExt hzf hrud.empty_mem hG hom1M
  intro Q₀ le₀ one₀ hQ₀P hQ₀M hle₀M hone₀M hProp₀ 𝒟₀ h𝒟₀M hDense₀ ⟨f, hfM, hfInj⟩
  have hfInj' : ZFSet.IsZFInjection 𝒟₀ om1 f := by rwa [hω1Eq] at hfInj
  by_cases hEmpty : ∃ D₀, D₀ ∈ 𝒟₀
  · obtain ⟨D₀, hD₀Mem⟩ := hEmpty
    have hD₀M : D₀ ∈ MG := hMGtr.mem_of_mem h𝒟₀M hD₀Mem
    -- Normalize `(Q₀, le₀, one₀)` to an ordinal poset `(Q, leG, ∅)` with `Q = γ.toZFSet ∈ M`.
    let γ := MG.modelCard Q₀
    obtain ⟨leG, e, hleGMG, heMG, hQP, heIso⟩ := hMG.exists_ordPoset_iso hQ₀P hQ₀M hle₀M
    let Q := γ.toZFSet
    have hQ : Q.IsOrdinal := ZFSet.isOrdinal_toZFSet γ
    have heQ : (∅ : ZFSet.{u}) ∈ Q := hQP.1
    have hQMG : Q ∈ MG := (hMG.isInnerModelCardinal_modelCard hQ₀M).1
    have hQM : Q ∈ M := (pfa_ord_mem_genExt_iff hzf hrud.empty_mem hG γ).mp hQMG
    have hPropQ : MG.IsModelProper Q leG ∅ :=
      hMG.isModelProper_of_iso hProp₀ hQP hQMG hleGMG hMGrud.empty_mem heMG heIso
    -- Encode all dense subsets as a single binary relation `R_D ⊆ om1 × Q` in `MG`.
    let R_D := (om1.prod Q).sep fun w ↦
      ∃ ξ a : ZFSet.{u}, w = ZFSet.pair ξ a ∧
        ((∃ D ∈ 𝒟₀, ZFSet.pair D ξ ∈ f ∧ ∃ q ∈ D, ZFSet.pair q a ∈ e) ∨
         ((¬ ∃ D ∈ 𝒟₀, ZFSet.pair D ξ ∈ f) ∧ ∃ q ∈ D₀, ZFSet.pair q a ∈ e))
    have hRDMG : R_D ∈ MG := sep_mem_of_uDef_trans hMGzf uDef_denseRel
      (hMGrud.prod_mem hom1MG hQMG) ![⟨𝒟₀, h𝒟₀M⟩, ⟨f, hfM⟩, ⟨e, heMG⟩, ⟨D₀, hD₀M⟩]
      (fun _ _ ↦ by simp)
    have hRDIff : ∀ ξ a, ZFSet.pair ξ a ∈ R_D ↔ ξ ∈ om1 ∧ a ∈ Q ∧
        ((∃ D ∈ 𝒟₀, ZFSet.pair D ξ ∈ f ∧ ∃ q ∈ D, ZFSet.pair q a ∈ e) ∨
         ((¬ ∃ D ∈ 𝒟₀, ZFSet.pair D ξ ∈ f) ∧ ∃ q ∈ D₀, ZFSet.pair q a ∈ e)) := by
      intro ξ a
      simp only [R_D, ZFSet.mem_sep, ZFSet.pair_mem_prod]
      constructor
      · rintro ⟨⟨hξ, ha⟩, ξ', a', hEq, hcase⟩
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
        exact ⟨hξ, ha, hcase⟩
      · rintro ⟨hξ, ha, hcase⟩
        exact ⟨⟨hξ, ha⟩, ξ, a, rfl, hcase⟩
    have hRDdense : ∀ ξ ∈ om1, ∀ q ∈ Q, ∃ a ∈ Q,
        ZFSet.pair ξ a ∈ R_D ∧ ZFSet.pair a q ∈ leG := by
      intro ξ hξ q hqQ
      obtain ⟨q₀, hq₀Q₀, hq₀q⟩ := heIso.1.2.2 q hqQ
      by_cases hex : ∃ D ∈ 𝒟₀, ZFSet.pair D ξ ∈ f
      · obtain ⟨D, hD𝒟, hDf⟩ := hex
        obtain ⟨d₀, hd₀D, hd₀le⟩ := (hDense₀ D hD𝒟).2 q₀ hq₀Q₀
        have hd₀Q₀ : d₀ ∈ Q₀ := (hDense₀ D hD𝒟).1 hd₀D
        obtain ⟨a, hd₀a, _⟩ := heIso.1.1.2 d₀ hd₀Q₀
        have haQ : a ∈ Q := (ZFSet.pair_mem_prod.mp (heIso.1.1.1 hd₀a)).2
        have haq : ZFSet.pair a q ∈ leG :=
          (heIso.2.2 d₀ hd₀Q₀ q₀ hq₀Q₀ a q hd₀a hq₀q).mp hd₀le
        exact ⟨a, haQ, (hRDIff ξ a).mpr ⟨hξ, haQ, .inl ⟨D, hD𝒟, hDf, d₀, hd₀D, hd₀a⟩⟩, haq⟩
      · obtain ⟨d₀, hd₀D₀, hd₀le⟩ := (hDense₀ D₀ hD₀Mem).2 q₀ hq₀Q₀
        have hd₀Q₀ : d₀ ∈ Q₀ := (hDense₀ D₀ hD₀Mem).1 hd₀D₀
        obtain ⟨a, hd₀a, _⟩ := heIso.1.1.2 d₀ hd₀Q₀
        have haQ : a ∈ Q := (ZFSet.pair_mem_prod.mp (heIso.1.1.1 hd₀a)).2
        have haq : ZFSet.pair a q ∈ leG :=
          (heIso.2.2 d₀ hd₀Q₀ q₀ hq₀Q₀ a q hd₀a hq₀q).mp hd₀le
        exact ⟨a, haQ, (hRDIff ξ a).mpr ⟨hξ, haQ, .inr ⟨hex, d₀, hd₀D₀, hd₀a⟩⟩, haq⟩
    -- Extract forced-proper mixed name `leMix`, `Ddot`, and `p₀ ∈ G`, reflect, and build `H ∈ MG`.
    obtain ⟨p₀, hp₀G, leMix, hleMixM, Ddot, hDdotM, hMixVal, hDVal, hFP, hdense⟩ :=
      extract_mixName_and_dense hM hP hPM hleM hG hQM hQ heQ hleGMG hQP hPropQ hRDMG hRDdense
    obtain ⟨τ, hτM, _, hτ0, hdir, hden⟩ :=
      hF.exists_hasForcedBase hM hκ hEM hℓM hFM hEBij hℓFunc hℓGuess hQM hQ heQ hleMixM hDdotM
        hFP (hG.1 p₀ hp₀G) hdense
    obtain ⟨H, hHMG, hHfilt, hHmeet⟩ :=
      filter_of_forcedBase hM hP hPM hleM hQM heQ hleMixM hDdotM hτM hG hp₀G hMixVal hDVal
        hQP hτ0 hdir hden
    -- Pull `H` back along the isomorphism `e` to a filter `H₀ ∈ MG` on `(Q₀, le₀, one₀)`.
    let H₀ := Q₀.sep fun q ↦ ∃ a ∈ H, ZFSet.pair q a ∈ e
    have hH₀MG : H₀ ∈ MG := sep_mem_of_uDef_trans hMGzf uDef_exPairRight hQ₀M
      ![⟨H, hHMG⟩, ⟨e, heMG⟩] (fun _ _ ↦ by simp)
    refine ⟨H₀, hH₀MG, ⟨ZFSet.sep_subset, ZFSet.mem_sep.mpr ⟨hQ₀P.1, ∅, hHfilt.2.1, heIso.2.1⟩,
      ?_, ?_⟩, ?_⟩
    · intro p hpH₀ q hqQ₀ hpq
      obtain ⟨hpQ₀, a, haH, hpa⟩ := ZFSet.mem_sep.mp hpH₀
      obtain ⟨b, hqb, _⟩ := heIso.1.1.2 q hqQ₀
      have hbQ : b ∈ Q := (ZFSet.pair_mem_prod.mp (heIso.1.1.1 hqb)).2
      have hab : ZFSet.pair a b ∈ leG := (heIso.2.2 p hpQ₀ q hqQ₀ a b hpa hqb).mp hpq
      exact ZFSet.mem_sep.mpr ⟨hqQ₀, b, hHfilt.2.2.1 a haH b hbQ hab, hqb⟩
    · intro p hpH₀ q hqH₀
      obtain ⟨hpQ₀, a, haH, hpa⟩ := ZFSet.mem_sep.mp hpH₀
      obtain ⟨hqQ₀, b, hbH, hqb⟩ := ZFSet.mem_sep.mp hqH₀
      obtain ⟨c, hcH, hca, hcb⟩ := hHfilt.2.2.2 a haH b hbH
      obtain ⟨r₀, hr₀Q₀, hr₀c⟩ := heIso.1.2.2 c (hHfilt.1 hcH)
      exact ⟨r₀, ZFSet.mem_sep.mpr ⟨hr₀Q₀, c, hcH, hr₀c⟩,
        (heIso.2.2 r₀ hr₀Q₀ p hpQ₀ c a hr₀c hpa).mpr hca,
        (heIso.2.2 r₀ hr₀Q₀ q hqQ₀ c b hr₀c hqb).mpr hcb⟩
    · intro D hD𝒟
      obtain ⟨ξ, hDf, _⟩ := hfInj'.1.2 D hD𝒟
      have hξom1 : ξ ∈ om1 := (ZFSet.pair_mem_prod.mp (hfInj'.1.1 hDf)).2
      obtain ⟨a, haH, hξaRD⟩ := hHmeet ξ hξom1
      rcases ((hRDIff ξ a).mp hξaRD).2.2 with ⟨D', hD'𝒟, hD'f, q, hqD', hqa⟩ | ⟨hno, _⟩
      · have hEqD : D' = D := hfInj'.2 D' hD'𝒟 D hD𝒟 ξ hD'f hDf
        subst hEqD
        have hqQ₀ : q ∈ Q₀ := (hDense₀ D' hD'𝒟).1 hqD'
        exact ⟨q, ZFSet.mem_sep.mpr ⟨hqQ₀, a, haH, hqa⟩, hqD'⟩
      · exact (hno ⟨D, hD𝒟, hDf⟩).elim
  · -- Degenerate case `𝒟₀ = ∅`: take the principal filter generated by `one₀`.
    let H₀ := Q₀.sep fun q ↦ ZFSet.pair one₀ q ∈ le₀
    have hH₀MG : H₀ ∈ MG := sep_mem_of_uDef_trans hMGzf (uDef_pairMem.relabel ![1, 0, 2]) hQ₀M
      ![⟨one₀, hone₀M⟩, ⟨le₀, hle₀M⟩] (fun _ _ ↦ by simp)
    refine ⟨H₀, hH₀MG, ⟨ZFSet.sep_subset,
      ZFSet.mem_sep.mpr ⟨hQ₀P.1, hQ₀P.2.2.1 one₀ hQ₀P.1⟩, ?_, ?_⟩, ?_⟩
    · intro p hpH₀ q hqQ₀ hpq
      obtain ⟨hpQ₀, h1p⟩ := ZFSet.mem_sep.mp hpH₀
      exact ZFSet.mem_sep.mpr ⟨hqQ₀, hQ₀P.2.2.2.1 one₀ hQ₀P.1 p hpQ₀ q hqQ₀ h1p hpq⟩
    · intro p hpH₀ q hqH₀
      exact ⟨one₀, ZFSet.mem_sep.mpr ⟨hQ₀P.1, hQ₀P.2.2.1 one₀ hQ₀P.1⟩,
        (ZFSet.mem_sep.mp hpH₀).2, (ZFSet.mem_sep.mp hqH₀).2⟩
    · intro D hD𝒟
      exact (hEmpty ⟨D, hD𝒟⟩).elim

end PFAModel

/-! ### 5. Cardinal Collapse to `(ω₂)^{M[G]} = κ` -/

section OmegaTwoCollapse

private theorem hasModelOmegaTwoEq_genericExtension {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ) {E ℓ F : ZFSet.{u}}
    (hEM : E ∈ M) (hFM : F ∈ M)
    (hEBij : ZFSet.IsZFBijection κ.toZFSet (rankSlice M κ) E)
    (hℓFunc : ZFSet.IsFunc κ.toZFSet (rankSlice M κ) ℓ)
    (hF : IsClassCSIter M M.modelOmegaOne.toZFSet E ℓ κ.toZFSet F)
    (hPropκ : M.IsModelProper (csPoset F κ.toZFSet) (csLe F κ.toZFSet) ∅)
    (hcc : M.HasModelChainCondition (csPoset F κ.toZFSet) (csLe F κ.toZFSet) ∅ κ)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter (csPoset F κ.toZFSet) (csLe F κ.toZFSet) ∅ G) :
    (M.genericExtension G).HasModelOmegaTwoEq κ := by
  let hzf := hM.isZFModel
  let om1 := M.modelOmegaOne.toZFSet
  have hom1M : om1 ∈ M := hzf.pfa_omegaOne_spec.2.1.1
  have hom1 : om1.IsOrdinal := ZFSet.isOrdinal_toZFSet _
  have hom1V : om1 ∈ rankSlice M κ :=
    ord_mem_rankSlice hom1M (hM.modelOmegaOne_lt_of_isModelSupercompact hκ)
  have hκOrd : κ.toZFSet.IsOrdinal := ZFSet.isOrdinal_toZFSet κ
  have hEpf : ZFSet.IsZFPartialFunc E := hEBij.1.isZFPartialFunc
  have hEord : ∀ η ∈ ZFSet.pfaDm E, η.IsOrdinal := fun η hη ↦ by
    obtain ⟨y, hy⟩ := ZFSet.pfa_mem_dom_i.mp hη
    exact hκOrd.mem (ZFSet.pair_mem_prod.mp (hEBij.1.1 hy)).1
  have hPos := hF.isZFForcingPoset_and_isNamePoset hM hom1M hEM hFM hom1 hκOrd hEpf hEord
  have hMG := genericExtension_isZFCModel hM hPropκ.1 hPropκ.2.1 hPropκ.2.2.1 hG
  have hω1Eq : (M.genericExtension G).modelOmegaOne = M.modelOmegaOne :=
    hM.isModelProper_preserves_omegaOne hPropκ hG
  have hκReg := hzf.isInnerModelRegularCardinal_of_isModelSupercompact hκ
  have hκCard : (M.genericExtension G).IsInnerModelCardinal κ :=
    hM.cc_preserves_cardinals_ge hκReg hcc hG hκ.2.1 le_rfl
  refine ⟨hκCard, hω1Eq.symm ▸ hM.modelOmegaOne_lt_of_isModelSupercompact hκ, ?_⟩
  intro γ hω1γ hγCard
  by_contra hnot
  have hγκ : γ < κ := lt_of_not_ge hnot
  have hlim := hzf.pfa_isSuccLim_card hκ.1.le hκ.2.1
  have hγ1κ : γ + 1 < κ := by
    simpa [Order.succ_eq_add_one] using hlim.succ_lt hγκ
  let α := (γ + 1).toZFSet
  have hακ : α ∈ κ.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hγ1κ
  have hαA : α ∈ insert κ.toZFSet κ.toZFSet := ZFSet.mem_insert_iff.mpr (.inr hακ)
  have hγM : γ.toZFSet ∈ M := hzf.ord_mem_of_lt hγκ hκ.2.1.1
  have hγOrd : γ.toZFSet.IsOrdinal := ZFSet.isOrdinal_toZFSet γ
  obtain ⟨hQEq, hleEq, hCov⟩ := hF.succ_stage_spec hM hκ hom1V hEM hFM hom1 hEBij hℓFunc hγ1κ
  have hPropα : M.IsModelProper (csPoset F α) (csLe F α) ∅ :=
    hF.isModelProper_stage hM hκ hEM hFM hEBij hℓFunc hγ1κ.le
  let K := nameSlice M (csPoset F α) (colSliceOrd om1 γ.toZFSet)
  have hKM : K ∈ M := hzf.nameSlice_mem hPropα.2.1
    (colSliceSet_mem_of_isOrdinal hzf hom1 hγOrd hom1M hγM)
  have hGα : M.IsGenericFilter (csPoset F α) (csLe F α) ∅ (iterFilter G F α) :=
    hF.iterFilter_isGenericFilter hM hFM hκOrd hPos hαA hG
  have hSub : M.genericExtension (iterFilter G F α) ⊆ M.genericExtension G :=
    hF.genericExtension_iterFilter_subset hzf hαA G
  let Hset := ZFSet.nameVal G (iterStageGenericName F κ.toZFSet α)
  have hHsetMG : Hset ∈ M.genericExtension G :=
    ⟨iterStageGenericName F κ.toZFSet α, hF.iterStageGenericName_mem hzf hFM hαA, rfl⟩
  have hQαOrd : (csStageQ F α).IsOrdinal := hQEq.symm ▸ csColQ_isOrdinal hEord
  have hHgen := hF.iterStageGeneric_isGenericFilter hM hFM hκOrd hPos hακ hQαOrd hG
  rw [hQEq, hleEq] at hHgen
  obtain ⟨h, hhMG, hhInj⟩ := hM.forcedCollapseLe_exists_injection hMG hPropα hγM hγOrd
    (hzf.csColQ_mem hEM hKM) (hzf.csColEnum_mem hEM hKM) (csColEnum_isZFPartialFunc hEpf hEord)
    hCov hGα hSub hHsetMG hHgen
  have hhInj' : ZFSet.IsZFInjection γ.toZFSet (M.genericExtension G).modelOmegaOne.toZFSet h := by
    rwa [hω1Eq]
  exact hMG.isZFModel.pfa_not_inj_of_card hγCard hω1γ
    ⟨h, hhMG, hhInj'⟩

end OmegaTwoCollapse

/-! ### 6. Main Theorem: Baumgartner–Shelah Consistency of `PFA` -/

/-- Proof in $\mathrm{ZFC}$ (formalized under standard Lean axioms) of the Baumgartner–Shelah
relative consistency theorem for `PFA`,
`SH`, $(\omega_2)^{M[G]} = \kappa$, and $(2^{\aleph_0})^{M[G]} = \kappa$ from an $M$-supercompact
cardinal $\kappa$. -/
theorem baumgartnerShelah_pfa_consistency_proof {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ) :
    ∃ pSet leSet one : ZFSet.{u},
      M.IsModelProper pSet leSet one ∧
      M.HasModelChainCondition pSet leSet one κ ∧
      ∀ G : Set ZFSet.{u}, M.IsGenericFilter pSet leSet one G →
        M ⊆ M.genericExtension G ∧
        (M.genericExtension G).IsZFCModel ∧
        (M.genericExtension G).modelOmegaOne = M.modelOmegaOne ∧
        (M.genericExtension G).HasModelOmegaTwoEq κ ∧
        (M.genericExtension G).HasModelContinuumEq κ ∧
        (M.genericExtension G).SatisfiesModelPFA ∧
        (M.genericExtension G).SatisfiesModelSuslinHypothesis := by
  let hzf := hM.isZFModel; let hrud := hzf.isRudimentaryClosed
  let om1 := M.modelOmegaOne.toZFSet
  have hom1M : om1 ∈ M := hzf.pfa_omegaOne_spec.2.1.1
  have hom1 : om1.IsOrdinal := ZFSet.isOrdinal_toZFSet _
  have hom1V : om1 ∈ rankSlice M κ :=
    ord_mem_rankSlice hom1M (hM.modelOmegaOne_lt_of_isModelSupercompact hκ)
  have hκOrd : κ.toZFSet.IsOrdinal := ZFSet.isOrdinal_toZFSet κ
  obtain ⟨E, hEM, hEBij⟩ := hM.exists_bijection_rankSlice_of_isModelSupercompact hκ
  obtain ⟨ℓ, hℓM, hℓFunc, hℓGuess⟩ := hM.exists_laver_function hκ
  have hEpf : ZFSet.IsZFPartialFunc E := hEBij.1.isZFPartialFunc
  have hEord : ∀ η ∈ ZFSet.pfaDm E, η.IsOrdinal := fun η hη ↦ by
    obtain ⟨y, hy⟩ := ZFSet.pfa_mem_dom_i.mp hη
    exact hκOrd.mem (ZFSet.pair_mem_prod.mp (hEBij.1.1 hy)).1
  obtain ⟨F, hFM, hF⟩ := hzf.exists_csIter hom1M hEM hℓM hκ.2.1.1 hom1 hκOrd hEpf hEord
    hℓFunc.isZFPartialFunc
  have hPropκ : M.IsModelProper (csPoset F κ.toZFSet) (csLe F κ.toZFSet) ∅ :=
    hF.isModelProper_kappa hM hκ hEM hFM hEBij hℓFunc
  have hcc : M.HasModelChainCondition (csPoset F κ.toZFSet) (csLe F κ.toZFSet) ∅ κ :=
    hF.hasModelChainCondition hM hκ hom1V hom1 hEM hEBij hℓM hℓFunc hFM
  have hpCard : M.modelCard (csPoset F κ.toZFSet) ≤ κ :=
    hF.csPoset_kappa_modelCard_le hM hκ hom1V hEM hFM hom1 hEBij hℓFunc
  refine ⟨csPoset F κ.toZFSet, csLe F κ.toZFSet, ∅, hPropκ, hcc, fun G hG ↦ ?_⟩
  have hSub : M ⊆ M.genericExtension G := pfa_subset_genExt hzf hrud.empty_mem hG
  have hMG : (M.genericExtension G).IsZFCModel :=
    genericExtension_isZFCModel hM hPropκ.1 hPropκ.2.1 hPropκ.2.2.1 hG
  have hω1Eq : (M.genericExtension G).modelOmegaOne = M.modelOmegaOne :=
    hM.isModelProper_preserves_omegaOne hPropκ hG
  have hω2 : (M.genericExtension G).HasModelOmegaTwoEq κ :=
    hasModelOmegaTwoEq_genericExtension hM hκ hEM hFM hEBij hℓFunc hF hPropκ hcc hG
  have hPFA : (M.genericExtension G).SatisfiesModelPFA :=
    satisfiesModelPFA_genericExtension hM hκ hEM hℓM hFM hEBij hℓFunc hℓGuess hF hPropκ hG
  have hContLe : (M.genericExtension G).modelCard
      ((M.genericExtension G).powersetM Ordinal.omega0.toZFSet) ≤ κ :=
    hM.cc_modelCard_powersetM_omega_le hκ hcc hpCard hG
  have hCont : (M.genericExtension G).HasModelContinuumEq κ :=
    hMG.hasModelContinuumEq_of_pfa_omegaTwo_le hPFA hω2 hContLe
  have hSH : (M.genericExtension G).SatisfiesModelSuslinHypothesis :=
    hMG.satisfiesModelSuslinHypothesis_of_pfa hPFA
  exact ⟨hSub, hMG, hω1Eq, hω2, hCont, hPFA, hSH⟩

end ZFClass
