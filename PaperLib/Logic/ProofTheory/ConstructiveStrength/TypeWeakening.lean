module

public import PaperLib.Logic.ProofTheory.ConstructiveStrength.TypeSystems
import PaperLib.Logic.ProofTheory.ConstructiveStrength.TypeSyntaxMeta

/-!
# Context Weakening and Non-Dependent Derived Rules for Martin-Löf Type Systems

This module proves admissibility of 1-step context weakening across all five mutually defined
judgement relations of `PaperLib.Logic.ProofTheory.ConstructiveStrength.TypeSystems`
(`MLCtxWellFormed`, `MLTypeWellFormed`, `MLDefEqType`, `MLDefEqTerm`, `MLDerivable`), together with
non-dependent $\Pi$/$\Sigma$ derived rules and closed-term context weakening:

1. Context insertion `PaperLib.ConstructiveStrength.shiftCtx` and its lookup commutation.
2. Arbitrary-position and top-of-context weakening (`*.weaken`, `*.weaken0`) for all five
   judgements.
3. Non-dependent derived rules (`MLDerivable.elim_nonDepPi`, `MLDerivable.intro_nonDepSigma`,
   `MLDerivable.elim_nonDepSigma_snd`) and closed-term weakening (`MLDerivable.weakenClosed`).

## Main definitions

- `PaperLib.ConstructiveStrength.shiftCtx`, `PaperLib.ConstructiveStrength.IsWeakeningType`:
  1-step context insertion at an arbitrary cutoff and weakening-type hypothesis wrapper.

## Main results

- `PaperLib.ConstructiveStrength.MLCtxWellFormed.weaken`,
  `PaperLib.ConstructiveStrength.MLTypeWellFormed.weaken`,
  `PaperLib.ConstructiveStrength.MLDefEqType.weaken`,
  `PaperLib.ConstructiveStrength.MLDefEqTerm.weaken`,
  `PaperLib.ConstructiveStrength.MLDerivable.weaken`:
  1-step context weakening at arbitrary positions across all five judgements.
- `PaperLib.ConstructiveStrength.MLTypeWellFormed.weaken0`,
  `PaperLib.ConstructiveStrength.MLDefEqType.weaken0`,
  `PaperLib.ConstructiveStrength.MLDefEqTerm.weaken0`,
  `PaperLib.ConstructiveStrength.MLDerivable.weaken0`:
  top-of-context 1-step weakening lemmas.
- `PaperLib.ConstructiveStrength.MLDerivable.elim_nonDepPi`,
  `PaperLib.ConstructiveStrength.MLDerivable.intro_nonDepSigma`,
  `PaperLib.ConstructiveStrength.MLDerivable.elim_nonDepSigma_snd`,
  `PaperLib.ConstructiveStrength.MLDerivable.weakenClosed`:
  non-dependent $\Pi$/$\Sigma$ derived rules and closed-term context weakening.

## References

- M. E. Maietti, S. Maschio, and M. Rathjen, *A realizability semantics for inductive formal
  topologies, Church's Thesis and Axiom of Choice*, Logical Methods in Computer Science (2021),
  `doi:10.23638/lmcs-17(2:21)2021`.
- N. G. de Bruijn, *Lambda calculus notation with nameless dummies, a tool for automatic formula
  manipulation, with application to the Church-Rosser theorem*, Indagationes Mathematicae (1972),
  `doi:10.1016/1385-7258(72)90034-0`.

## Tags

proof theory, Martin-Löf type theory, context weakening, De Bruijn indices
-/

public section

namespace PaperLib.ConstructiveStrength

/-- Inserts `W` into a context `Δ ++ Γ₀` at cutoff `Δ.length`, shifting each type in `Δ`
appropriately. -/
@[expose, simp] def shiftCtx : List MLType → MLType → List MLType → List MLType
  | [], W, Γ₀ => W :: Γ₀
  | A :: Δ, W, Γ₀ => A.shift 1 Δ.length :: shiftCtx Δ W Γ₀

private theorem shiftCtx_lookup {Δ Γ₀ : List MLType} {W A : MLType} {i : ℕ}
    (h : (Δ ++ Γ₀)[i]? = some A) :
    ∃ B : MLType, (shiftCtx Δ W Γ₀)[if i < Δ.length then i else i + 1]? = some B ∧
      (A.shift (i + 1) 0).shift 1 Δ.length =
        B.shift ((if i < Δ.length then i else i + 1) + 1) 0 := by
  induction Δ generalizing i A with
  | nil =>
    refine ⟨A, ?_, ?_⟩
    · simpa [shiftCtx] using h
    · simp only [List.length_nil, Nat.not_lt_zero, ↓reduceIte]
      have := mlType_shift_add A (i + 1) 1 0
      simpa using this
  | cons D Δ ih =>
    cases i with
    | zero =>
      simp only [List.cons_append, List.getElem?_cons_zero] at h
      injection h with hDA; subst hDA
      refine ⟨D.shift 1 Δ.length, ?_, ?_⟩
      · simp [shiftCtx]
      · simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceIte, Nat.zero_add]
        simpa [Nat.add_comm] using mlType_shift_comm D 1 1 0 Δ.length (Nat.zero_le _)
    | succ j =>
      simp only [List.cons_append, List.getElem?_cons_succ] at h
      obtain ⟨B, hB_get, hB_eq⟩ := ih h
      refine ⟨B, ?_, ?_⟩
      · by_cases hj : j < Δ.length
        · have hj1 : j + 1 < (D :: Δ).length := Nat.succ_lt_succ hj
          simpa [shiftCtx, hj, hj1] using hB_get
        · have hj1 : ¬ j + 1 < (D :: Δ).length := fun hlt ↦ hj (Nat.lt_of_succ_lt_succ hlt)
          simpa [shiftCtx, hj, hj1] using hB_get
      · have hstep : (A.shift (j + 2) 0).shift 1 (Δ.length + 1) =
            ((A.shift (j + 1) 0).shift 1 Δ.length).shift 1 0 := by
          have h1 : A.shift (j + 2) 0 = (A.shift (j + 1) 0).shift 1 0 := by
            rw [mlType_shift_add]
          rw [h1]
          exact mlType_shift_comm (A.shift (j + 1) 0) 1 1 0 Δ.length (Nat.zero_le _)
        simp only [List.length_cons]
        rw [hstep, hB_eq]
        by_cases hj : j < Δ.length
        · have hj1 : j + 1 < Δ.length + 1 := Nat.succ_lt_succ hj
          simp [hj, hj1, mlType_shift_add]
        · have hj1 : ¬ j + 1 < Δ.length + 1 := fun hlt ↦ hj (Nat.lt_of_succ_lt_succ hlt)
          simp [hj, hj1, mlType_shift_add]

/-- Wrapper head for weakening-type hypotheses so dot-notation on `MLTypeWellFormed` binds the
target judgement rather than `hW`. -/
@[expose] def IsWeakeningType (F : MLFeatureFlags) (Γ₀ : List MLType) (W : MLType) : Prop :=
  MLTypeWellFormed F Γ₀ W

private theorem e₁ {X : MLType} {Γ Δ Γ₀ : List MLType} (e : Γ = Δ ++ Γ₀) :
    X :: Γ = (X :: Δ) ++ Γ₀ := congrArg (X :: ·) e

private theorem e₂ {X Y : MLType} {Γ Δ Γ₀ : List MLType} (e : Γ = Δ ++ Γ₀) :
    Y :: X :: Γ = (Y :: X :: Δ) ++ Γ₀ := congrArg (fun l ↦ Y :: X :: l) e

private theorem e₃ {X Y Z : MLType} {Γ Δ Γ₀ : List MLType} (e : Γ = Δ ++ Γ₀) :
    Z :: Y :: X :: Γ = (Z :: Y :: X :: Δ) ++ Γ₀ := congrArg (fun l ↦ Z :: Y :: X :: l) e

private theorem natStepType_shift (C : MLType) (k : ℕ) :
    (MLType.pi .nat (nonDepPi C ((C.shift 1 1).subst0 (.succ (.var 0))))).shift 1 k =
      .pi .nat (nonDepPi (C.shift 1 (k + 1))
        (((C.shift 1 (k + 1)).shift 1 1).subst0 (.succ (.var 0)))) := by
  refine congrArg₂ MLType.pi rfl ?_
  rw [mlType_nonDepPi_shift]; refine congrArg₂ nonDepPi rfl ?_
  have h1 := mlType_shift_substAt (C.shift 1 1) 1 (k + 1) 0 (.succ (.var 0))
  have h2 := mlType_shift_comm C 1 1 1 (k + 1) (by omega)
  simpa [MLType.subst0_def, Nat.add_assoc, h2] using h1

private theorem indCovTrBranch_shift (s i c v a j : MLTerm) (k : ℕ) :
    (MLType.pi (.el s) (nonDepPi
      (.el (.app (.app (.app (c.shift 1 0) (a.shift 1 0)) (j.shift 1 0)) (.var 0)))
      (.el (.codeIndCov (s.shift 1 0) (i.shift 1 0) (c.shift 1 0) (v.shift 1 0)
        (.var 0))))).shift 1 k =
      .pi (.el (s.shift 1 k)) (nonDepPi
        (.el (.app (.app (.app ((c.shift 1 k).shift 1 0)
          ((a.shift 1 k).shift 1 0)) ((j.shift 1 k).shift 1 0)) (.var 0)))
        (.el (.codeIndCov ((s.shift 1 k).shift 1 0) ((i.shift 1 k).shift 1 0)
          ((c.shift 1 k).shift 1 0) ((v.shift 1 k).shift 1 0) (.var 0)))) := by
  have hs1 := mlTerm_shift_comm s 1 1 0 k (Nat.zero_le _)
  have hi1 := mlTerm_shift_comm i 1 1 0 k (Nat.zero_le _)
  have hc1 := mlTerm_shift_comm c 1 1 0 k (Nat.zero_le _)
  have hv1 := mlTerm_shift_comm v 1 1 0 k (Nat.zero_le _)
  have ha1 := mlTerm_shift_comm a 1 1 0 k (Nat.zero_le _)
  have hj1 := mlTerm_shift_comm j 1 1 0 k (Nat.zero_le _)
  have h0 : 0 < k + 1 := by omega
  simp [mlType_nonDepPi_shift, h0, hs1, hi1, hc1, hv1, ha1, hj1]

private theorem indCovMotiveCtx_shift (s i c v : MLTerm) (Δ : List MLType) (W : MLType)
    (Γ₀ : List MLType) :
    shiftCtx (.el (.codeIndCov (s.shift 1 0) (i.shift 1 0) (c.shift 1 0)
        (v.shift 1 0) (.var 0)) :: .el s :: Δ) W Γ₀ =
      .el (.codeIndCov ((s.shift 1 Δ.length).shift 1 0) ((i.shift 1 Δ.length).shift 1 0)
        ((c.shift 1 Δ.length).shift 1 0) ((v.shift 1 Δ.length).shift 1 0) (.var 0)) ::
        .el (s.shift 1 Δ.length) :: shiftCtx Δ W Γ₀ := by
  have hs1 := mlTerm_shift_comm s 1 1 0 Δ.length (Nat.zero_le _)
  have hi1 := mlTerm_shift_comm i 1 1 0 Δ.length (Nat.zero_le _)
  have hc1 := mlTerm_shift_comm c 1 1 0 Δ.length (Nat.zero_le _)
  have hv1 := mlTerm_shift_comm v 1 1 0 Δ.length (Nat.zero_le _)
  have h0 : 0 < Δ.length + 1 := by omega
  simp [shiftCtx, h0, hs1, hi1, hc1, hv1]

private theorem mlType_shift_subst2 (P : MLType) (a p : MLTerm) (k : ℕ) :
    (P.subst2 a p).shift 1 k = (P.shift 1 (k + 2)).subst2 (a.shift 1 k) (p.shift 1 k) := by
  simp only [MLType.subst2_def]
  rw [mlType_shift_subst0 _ 1 k p, mlType_shift_substAt P 1 k 1 a]

mutual
private theorem MLCtxWellFormed.wk {F : MLFeatureFlags} {Γ₀ : List MLType} {W : MLType}
    (hW : IsWeakeningType F Γ₀ W) :
    ∀ {Γ : List MLType}, MLCtxWellFormed F Γ →
      ∀ (Δ : List MLType), Γ = Δ ++ Γ₀ → MLCtxWellFormed F (shiftCtx Δ W Γ₀)
  | _, .nil, [], e => by simp only [List.nil_append] at e; exact .cons (e ▸ .nil) hW
  | _, .nil, _ :: _, h => by simp at h
  | _, .cons hΓ hA, [], e => by
    simp only [List.nil_append] at e; exact .cons (e ▸ .cons hΓ hA) hW
  | _, .cons hΓ hA, _ :: Δ, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, e⟩ := h
    exact .cons (hΓ.wk hW Δ e) (hA.wk hW Δ e)

private theorem MLTypeWellFormed.wk {F : MLFeatureFlags} {Γ₀ : List MLType} {W : MLType}
    (hW : IsWeakeningType F Γ₀ W) :
    ∀ {Γ : List MLType} {A : MLType},
      MLTypeWellFormed F Γ A →
        ∀ (Δ : List MLType), Γ = Δ ++ Γ₀ →
          MLTypeWellFormed F (shiftCtx Δ W Γ₀) (A.shift 1 Δ.length)
  | _, _, .empty hΓ, Δ, e => .empty (hΓ.wk hW Δ e)
  | _, _, .unit hΓ, Δ, e => .unit (hΓ.wk hW Δ e)
  | _, _, .nat hΓ, Δ, e => .nat (hΓ.wk hW Δ e)
  | _, _, .univ hΓ, Δ, e => .univ (hΓ.wk hW Δ e)
  | _, _, .iterSet hv hΓ, Δ, e => .iterSet hv (hΓ.wk hW Δ e)
  | _, _, .pi (A := A) hA hB, Δ, e => .pi (hA.wk hW Δ e) (hB.wk hW (A :: Δ) (e₁ e))
  | _, _, .sigma (A := A) hA hB, Δ, e => .sigma (hA.wk hW Δ e) (hB.wk hW (A :: Δ) (e₁ e))
  | _, _, .sum hA hB, Δ, e => .sum (hA.wk hW Δ e) (hB.wk hW Δ e)
  | _, _, .idType hA ha hb, Δ, e => .idType (hA.wk hW Δ e) (ha.wk hW Δ e) (hb.wk hW Δ e)
  | _, _, .el hc, Δ, e => .el (hc.wk hW Δ e)

private theorem MLDefEqType.wk {F : MLFeatureFlags} {Γ₀ : List MLType} {W : MLType}
    (hW : MLTypeWellFormed F Γ₀ W) :
    ∀ {Γ : List MLType} {A B : MLType},
      MLDefEqType F Γ A B →
        ∀ (Δ : List MLType), Γ = Δ ++ Γ₀ →
          MLDefEqType F (shiftCtx Δ W Γ₀) (A.shift 1 Δ.length) (B.shift 1 Δ.length)
  | _, _, _, .refl hA, Δ, e => .refl (hA.wk hW Δ e)
  | _, _, _, .symm h, Δ, e => .symm (h.wk hW Δ e)
  | _, _, _, .trans h1 h2, Δ, e => .trans (h1.wk hW Δ e) (h2.wk hW Δ e)
  | _, _, _, .pi_congr (A₁ := A₁) hA hB, Δ, e =>
    .pi_congr (hA.wk hW Δ e) (hB.wk hW (A₁ :: Δ) (e₁ e))
  | _, _, _, .sigma_congr (A₁ := A₁) hA hB, Δ, e =>
    .sigma_congr (hA.wk hW Δ e) (hB.wk hW (A₁ :: Δ) (e₁ e))
  | _, _, _, .sum_congr hA hB, Δ, e => .sum_congr (hA.wk hW Δ e) (hB.wk hW Δ e)
  | _, _, _, .id_congr hA ha hb, Δ, e =>
    .id_congr (hA.wk hW Δ e) (ha.wk hW Δ e) (hb.wk hW Δ e)
  | _, _, _, .el_congr hc, Δ, e => .el_congr (hc.wk hW Δ e)
  | _, _, _, .el_codeEmpty hΓ, Δ, e => .el_codeEmpty (hΓ.wk hW Δ e)
  | _, _, _, .el_codeUnit hΓ, Δ, e => .el_codeUnit (hΓ.wk hW Δ e)
  | _, _, _, .el_codeNat hΓ, Δ, e => .el_codeNat (hΓ.wk hW Δ e)
  | _, _, _, .el_codePi (a := a) (f := f) ha hf, Δ, e => by
    have hf' : MLDerivable F (shiftCtx Δ W Γ₀) (f.shift 1 Δ.length)
        (nonDepPi (.el (a.shift 1 Δ.length)) .univ) := by
      simpa [mlType_nonDepPi_shift] using hf.wk hW Δ e
    have hcomm : (f.shift 1 0).shift 1 (Δ.length + 1) = (f.shift 1 Δ.length).shift 1 0 := by
      simpa [Nat.add_comm] using mlTerm_shift_comm f 1 1 0 Δ.length (Nat.zero_le _)
    simpa [hcomm] using MLDefEqType.el_codePi (ha.wk hW Δ e) hf'
  | _, _, _, .el_codeSigma (a := a) (f := f) ha hf, Δ, e => by
    have hf' : MLDerivable F (shiftCtx Δ W Γ₀) (f.shift 1 Δ.length)
        (nonDepPi (.el (a.shift 1 Δ.length)) .univ) := by
      simpa [mlType_nonDepPi_shift] using hf.wk hW Δ e
    have hcomm : (f.shift 1 0).shift 1 (Δ.length + 1) = (f.shift 1 Δ.length).shift 1 0 := by
      simpa [Nat.add_comm] using mlTerm_shift_comm f 1 1 0 Δ.length (Nat.zero_le _)
    simpa [hcomm] using MLDefEqType.el_codeSigma (ha.wk hW Δ e) hf'
  | _, _, _, .el_codeSum ha hb, Δ, e => .el_codeSum (ha.wk hW Δ e) (hb.wk hW Δ e)
  | _, _, _, .el_codeId ha hx hy, Δ, e =>
    .el_codeId (ha.wk hW Δ e) (hx.wk hW Δ e) (hy.wk hW Δ e)
  | _, _, _, .el_subInj_uDom hs ha hb, Δ, e => by
    have hb' := by simpa [mlType_nonDepPi_shift] using hb.wk hW Δ e
    exact .el_subInj_uDom hs (ha.wk hW Δ e) hb'
  | _, _, _, .el_subInj_uBase hs ha hb hz, Δ, e => by
    have hb' := by simpa [mlType_nonDepPi_shift] using hb.wk hW Δ e
    exact .el_subInj_uBase hs (ha.wk hW Δ e) hb' (hz.wk hW Δ e)
  | _, _, _, .el_subInj_uEmpty hs hΓ, Δ, e => .el_subInj_uEmpty hs (hΓ.wk hW Δ e)
  | _, _, _, .el_subInj_uUnit hs hΓ, Δ, e => .el_subInj_uUnit hs (hΓ.wk hW Δ e)
  | _, _, _, .el_subInj_uNat hs hΓ, Δ, e => .el_subInj_uNat hs (hΓ.wk hW Δ e)
  | _, _, _, .el_subInj_uPi (g := g) hs ha hb hc hg, Δ, e => by
    have hb' := by simpa [mlType_nonDepPi_shift] using hb.wk hW Δ e
    have hg' := by simpa [mlType_nonDepPi_shift] using hg.wk hW Δ e
    have hcomm : (g.shift 1 0).shift 1 (Δ.length + 1) = (g.shift 1 Δ.length).shift 1 0 := by
      simpa [Nat.add_comm] using mlTerm_shift_comm g 1 1 0 Δ.length (Nat.zero_le _)
    simpa [hcomm] using
      MLDefEqType.el_subInj_uPi hs (ha.wk hW Δ e) hb' (hc.wk hW Δ e) hg'
  | _, _, _, .el_subInj_uSigma (g := g) hs ha hb hc hg, Δ, e => by
    have hb' := by simpa [mlType_nonDepPi_shift] using hb.wk hW Δ e
    have hg' := by simpa [mlType_nonDepPi_shift] using hg.wk hW Δ e
    have hcomm : (g.shift 1 0).shift 1 (Δ.length + 1) = (g.shift 1 Δ.length).shift 1 0 := by
      simpa [Nat.add_comm] using mlTerm_shift_comm g 1 1 0 Δ.length (Nat.zero_le _)
    simpa [hcomm] using
      MLDefEqType.el_subInj_uSigma hs (ha.wk hW Δ e) hb' (hc.wk hW Δ e) hg'
  | _, _, _, .el_subInj_uSum hs ha hb hc1 hc2, Δ, e => by
    have hb' := by simpa [mlType_nonDepPi_shift] using hb.wk hW Δ e
    exact .el_subInj_uSum hs (ha.wk hW Δ e) hb' (hc1.wk hW Δ e) (hc2.wk hW Δ e)
  | _, _, _, .el_subInj_uId hs ha hb hc hx hy, Δ, e => by
    have hb' := by simpa [mlType_nonDepPi_shift] using hb.wk hW Δ e
    exact .el_subInj_uId hs (ha.wk hW Δ e) hb' (hc.wk hW Δ e) (hx.wk hW Δ e) (hy.wk hW Δ e)
  | _, _, _, .el_subInj_uW (g := g) hs ha hb hc hg, Δ, e => by
    have hb' := by simpa [mlType_nonDepPi_shift] using hb.wk hW Δ e
    have hg' := by simpa [mlType_nonDepPi_shift] using hg.wk hW Δ e
    have hcomm : (g.shift 1 0).shift 1 (Δ.length + 1) = (g.shift 1 Δ.length).shift 1 0 := by
      simpa [Nat.add_comm] using mlTerm_shift_comm g 1 1 0 Δ.length (Nat.zero_le _)
    have h0 : 0 < Δ.length + 1 := Nat.zero_lt_succ _
    simpa [hcomm, h0] using
      MLDefEqType.el_subInj_uW hs (ha.wk hW Δ e) hb' (hc.wk hW Δ e) hg'

private theorem MLDefEqTerm.wk {F : MLFeatureFlags} {Γ₀ : List MLType} {W : MLType}
    (hW : MLTypeWellFormed F Γ₀ W) :
    ∀ {Γ : List MLType} {t₁ t₂ : MLTerm} {A : MLType},
      MLDefEqTerm F Γ t₁ t₂ A →
        ∀ (Δ : List MLType), Γ = Δ ++ Γ₀ →
          MLDefEqTerm F (shiftCtx Δ W Γ₀) (t₁.shift 1 Δ.length) (t₂.shift 1 Δ.length)
            (A.shift 1 Δ.length)
  | _, _, _, _, .refl ht, Δ, e => .refl (ht.wk hW Δ e)
  | _, _, _, _, .symm h, Δ, e => .symm (h.wk hW Δ e)
  | _, _, _, _, .trans h1 h2, Δ, e => .trans (h1.wk hW Δ e) (h2.wk hW Δ e)
  | _, _, _, _, .conv h hAB, Δ, e => .conv (h.wk hW Δ e) (hAB.wk hW Δ e)
  | _, _, _, _, .app_congr (a₁ := a₁) (B := B) hv hf ha, Δ, e => by
    have hv' : (a₁.shift 1 Δ.length).IsAtom = true ∨
        (B.shift 1 (Δ.length + 1)).NoVarUnderLam 0 = true :=
      hv.imp (fun h ↦ by rwa [mlTerm_isAtom_shift])
        (fun h ↦ noVarUnderLam_shift_lt B 1 (Δ.length + 1) 0 (Nat.zero_lt_succ _) h)
    simpa [mlType_shift_subst0 B 1 Δ.length a₁] using
      MLDefEqTerm.app_congr hv' (hf.wk hW Δ e) (ha.wk hW Δ e)
  | _, _, _, _, .succ_congr ht, Δ, e => .succ_congr (ht.wk hW Δ e)
  | _, _, _, _, .natElim_congr (C := C) (n₁ := n₁) hv hC hz hs hn, Δ, e => by
    have hv' := noVarUnderLam_shift_lt C 1 (Δ.length + 1) 0 (by omega) hv
    have hz' := by simpa [mlType_shift_subst0 C 1 Δ.length .zero] using hz.wk hW Δ e
    simpa [mlType_shift_subst0 C 1 Δ.length n₁] using
      MLDefEqTerm.natElim_congr hv' (hC.wk hW (.nat :: Δ) (e₁ e)) hz'
        (natStepType_shift C Δ.length ▸ hs.wk hW Δ e) (hn.wk hW Δ e)
  | _, _, _, _, .natPair_congr ha hb, Δ, e => .natPair_congr (ha.wk hW Δ e) (hb.wk hW Δ e)
  | _, _, _, _, .pair_congr (A := A) (B := B) (a₁ := a₁) hv hB ha hb, Δ, e => by
    have hv' : (a₁.shift 1 Δ.length).IsAtom = true ∨
        (B.shift 1 (Δ.length + 1)).NoVarUnderLam 0 = true :=
      hv.imp (fun h ↦ by rwa [mlTerm_isAtom_shift])
        (fun h ↦ noVarUnderLam_shift_lt B 1 (Δ.length + 1) 0 (Nat.zero_lt_succ _) h)
    have hsub := mlType_shift_subst0 B 1 Δ.length a₁
    have hb' := by simpa [hsub] using hb.wk hW Δ e
    exact .pair_congr hv' (hB.wk hW (A :: Δ) (e₁ e)) (ha.wk hW Δ e) hb'
  | _, _, _, _, .fst_congr hp, Δ, e => .fst_congr (hp.wk hW Δ e)
  | _, _, _, _, .snd_congr (B := B) (p₁ := p₁) hv hp, Δ, e => by
    have hv' := noVarUnderLam_shift_lt B 1 (Δ.length + 1) 0 (Nat.zero_lt_succ _) hv
    have hsub := mlType_shift_subst0 B 1 Δ.length (.fst p₁)
    simpa [hsub] using MLDefEqTerm.snd_congr hv' (hp.wk hW Δ e)
  | _, _, _, _, .inl_congr hB ha, Δ, e => .inl_congr (hB.wk hW Δ e) (ha.wk hW Δ e)
  | _, _, _, _, .inr_congr hA hb, Δ, e => .inr_congr (hA.wk hW Δ e) (hb.wk hW Δ e)
  | _, _, _, _, .codePi_congr ha hf, Δ, e => by
    have hf' := by simpa [mlType_nonDepPi_shift] using hf.wk hW Δ e
    exact .codePi_congr (ha.wk hW Δ e) hf'
  | _, _, _, _, .codeSigma_congr ha hf, Δ, e => by
    have hf' := by simpa [mlType_nonDepPi_shift] using hf.wk hW Δ e
    exact .codeSigma_congr (ha.wk hW Δ e) hf'
  | _, _, _, _, .codeSum_congr ha hb, Δ, e => .codeSum_congr (ha.wk hW Δ e) (hb.wk hW Δ e)
  | _, _, _, _, .codeId_congr ha hx hy, Δ, e =>
    .codeId_congr (ha.wk hW Δ e) (hx.wk hW Δ e) (hy.wk hW Δ e)
  | _, _, _, _, .codeW_congr hs ha hb, Δ, e => by
    have hb' := by simpa [mlType_nonDepPi_shift] using hb.wk hW Δ e
    exact .codeW_congr hs (ha.wk hW Δ e) hb'
  | _, _, _, _, .codeSuperUniv_congr hs ha hb, Δ, e => by
    have hb' := by simpa [mlType_nonDepPi_shift] using hb.wk hW Δ e
    exact .codeSuperUniv_congr hs (ha.wk hW Δ e) hb'
  | _, _, _, _, .subInj_congr hs ha hb hc, Δ, e => by
    have hb' := by simpa [mlType_nonDepPi_shift] using hb.wk hW Δ e
    exact .subInj_congr hs (ha.wk hW Δ e) hb' (hc.wk hW Δ e)
  | _, _, _, _, .uDom_congr hs ha hb, Δ, e => by
    have hb' := by simpa [mlType_nonDepPi_shift] using hb.wk hW Δ e
    exact .uDom_congr hs (ha.wk hW Δ e) hb'
  | _, _, _, _, .uBase_congr hs ha hb hz, Δ, e => by
    have hb' := by simpa [mlType_nonDepPi_shift] using hb.wk hW Δ e
    exact .uBase_congr hs (ha.wk hW Δ e) hb' (hz.wk hW Δ e)
  | _, _, _, _, .uPi_congr hs ha hb hc hg, Δ, e => by
    have hb' := by simpa [mlType_nonDepPi_shift] using hb.wk hW Δ e
    have hg' := by simpa [mlType_nonDepPi_shift] using hg.wk hW Δ e
    exact .uPi_congr hs (ha.wk hW Δ e) hb' (hc.wk hW Δ e) hg'
  | _, _, _, _, .uSigma_congr hs ha hb hc hg, Δ, e => by
    have hb' := by simpa [mlType_nonDepPi_shift] using hb.wk hW Δ e
    have hg' := by simpa [mlType_nonDepPi_shift] using hg.wk hW Δ e
    exact .uSigma_congr hs (ha.wk hW Δ e) hb' (hc.wk hW Δ e) hg'
  | _, _, _, _, .uSum_congr hs ha hb hc hd, Δ, e => by
    have hb' := by simpa [mlType_nonDepPi_shift] using hb.wk hW Δ e
    exact .uSum_congr hs (ha.wk hW Δ e) hb' (hc.wk hW Δ e) (hd.wk hW Δ e)
  | _, _, _, _, .uId_congr hs ha hb hc hx hy, Δ, e => by
    have hb' := by simpa [mlType_nonDepPi_shift] using hb.wk hW Δ e
    exact .uId_congr hs (ha.wk hW Δ e) hb' (hc.wk hW Δ e) (hx.wk hW Δ e) (hy.wk hW Δ e)
  | _, _, _, _, .uW_congr hs ha hb hc hg, Δ, e => by
    have hb' := by simpa [mlType_nonDepPi_shift] using hb.wk hW Δ e
    have hg' := by simpa [mlType_nonDepPi_shift] using hg.wk hW Δ e
    exact .uW_congr hs (ha.wk hW Δ e) hb' (hc.wk hW Δ e) hg'
  | _, _, _, _, .beta_pi (A := A) (B := B) (body := body) (a := a) hv hA hb ha, Δ, e => by
    have hv' : (a.shift 1 Δ.length).IsAtom = true ∨
        ((body.shift 1 (Δ.length + 1)).NoVarUnderLam 0 = true ∧
          (B.shift 1 (Δ.length + 1)).NoVarUnderLam 0 = true) :=
      hv.imp (fun h ↦ by rwa [mlTerm_isAtom_shift]) fun ⟨h1, h2⟩ ↦
        ⟨term_noVarUnderLam_shift_lt body 1 (Δ.length + 1) 0 (Nat.zero_lt_succ _) h1,
          noVarUnderLam_shift_lt B 1 (Δ.length + 1) 0 (Nat.zero_lt_succ _) h2⟩
    simpa [mlTerm_shift_subst0 body 1 Δ.length a,
      mlType_shift_subst0 B 1 Δ.length a] using
      MLDefEqTerm.beta_pi hv' (hA.wk hW Δ e) (hb.wk hW (A :: Δ) (e₁ e)) (ha.wk hW Δ e)
  | _, _, _, _, .beta_pi2 (A := A) (B := B) (C := C) (body := body) (a₁ := a₁) (a₂ := a₂)
      hv hA hB hb ha1 ha2, Δ, e => by
    have hv' := And.intro (noVarUnderLam_shift_lt B 1 (Δ.length + 1) 0 (by omega) hv.1)
      (And.intro (term_noVarUnderLam_shift_lt body 1 (Δ.length + 2) 0 (by omega) hv.2.1)
      (And.intro (term_noVarUnderLam_shift_lt body 1 (Δ.length + 2) 1 (by omega) hv.2.2.1)
      (And.intro (noVarUnderLam_shift_lt C 1 (Δ.length + 2) 0 (by omega) hv.2.2.2.1)
        (noVarUnderLam_shift_lt C 1 (Δ.length + 2) 1 (by omega) hv.2.2.2.2))))
    have ha2' := by
      simpa [mlType_shift_subst0 B 1 Δ.length a₁] using ha2.wk hW Δ e
    have htm : (body.subst2 a₁ a₂).shift 1 Δ.length =
        (body.shift 1 (Δ.length + 2)).subst2 (a₁.shift 1 Δ.length) (a₂.shift 1 Δ.length) := by
      simp only [MLTerm.subst2_def]
      rw [mlTerm_shift_subst0 _ 1 Δ.length a₂, mlTerm_shift_substAt body 1 Δ.length 1 a₁]
    simpa [htm, mlType_shift_subst2 C a₁ a₂ Δ.length] using
      MLDefEqTerm.beta_pi2 hv' (hA.wk hW Δ e) (hB.wk hW (A :: Δ) (e₁ e))
        (hb.wk hW (B :: A :: Δ) (e₂ e)) (ha1.wk hW Δ e) ha2'
  | _, _, _, _, .beta_pi3 (A := A) (B := B) (C := C) (D := D) (body := body)
      (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) hv hA hB hC hb ha1 ha2 ha3, Δ, e => by
    have hv' := And.intro (noVarUnderLam_shift_lt B 1 (Δ.length + 1) 0 (by omega) hv.1)
      (And.intro (noVarUnderLam_shift_lt C 1 (Δ.length + 2) 0 (by omega) hv.2.1)
      (And.intro (noVarUnderLam_shift_lt C 1 (Δ.length + 2) 1 (by omega) hv.2.2.1)
      (And.intro (term_noVarUnderLam_shift_lt body 1 (Δ.length + 3) 0 (by omega) hv.2.2.2.1)
      (And.intro (term_noVarUnderLam_shift_lt body 1 (Δ.length + 3) 1 (by omega) hv.2.2.2.2.1)
      (And.intro (term_noVarUnderLam_shift_lt body 1 (Δ.length + 3) 2 (by omega) hv.2.2.2.2.2.1)
      (And.intro (noVarUnderLam_shift_lt D 1 (Δ.length + 3) 0 (by omega) hv.2.2.2.2.2.2.1)
      (And.intro (noVarUnderLam_shift_lt D 1 (Δ.length + 3) 1 (by omega) hv.2.2.2.2.2.2.2.1)
        (noVarUnderLam_shift_lt D 1 (Δ.length + 3) 2 (by omega) hv.2.2.2.2.2.2.2.2))))))))
    have ha2' := by
      simpa [mlType_shift_subst0 B 1 Δ.length a₁] using ha2.wk hW Δ e
    have ha3' := by
      simpa [mlType_shift_subst2 C a₁ a₂ Δ.length] using ha3.wk hW Δ e
    have htm : (((body.substAt 2 a₁).substAt 1 a₂).subst0 a₃).shift 1 Δ.length =
        (((body.shift 1 (Δ.length + 3)).substAt 2 (a₁.shift 1 Δ.length)).substAt 1
          (a₂.shift 1 Δ.length)).subst0 (a₃.shift 1 Δ.length) := by
      rw [mlTerm_shift_subst0 _ 1 Δ.length a₃, mlTerm_shift_substAt _ 1 Δ.length 1 a₂,
        mlTerm_shift_substAt body 1 Δ.length 2 a₁]
    have hty : (((D.substAt 2 a₁).substAt 1 a₂).subst0 a₃).shift 1 Δ.length =
        (((D.shift 1 (Δ.length + 3)).substAt 2 (a₁.shift 1 Δ.length)).substAt 1
          (a₂.shift 1 Δ.length)).subst0 (a₃.shift 1 Δ.length) := by
      rw [mlType_shift_subst0 _ 1 Δ.length a₃, mlType_shift_substAt _ 1 Δ.length 1 a₂,
        mlType_shift_substAt D 1 Δ.length 2 a₁]
    simpa [htm, hty] using
      MLDefEqTerm.beta_pi3 hv' (hA.wk hW Δ e) (hB.wk hW (A :: Δ) (e₁ e))
        (hC.wk hW (B :: A :: Δ) (e₂ e)) (hb.wk hW (C :: B :: A :: Δ) (e₃ e))
        (ha1.wk hW Δ e) ha2' ha3'
  | _, _, _, _, .beta_iComb hA ha, Δ, e => .beta_iComb (hA.wk hW Δ e) (ha.wk hW Δ e)
  | _, _, _, _, .beta_kComb hA hb ha, Δ, e =>
    .beta_kComb (hA.wk hW Δ e) (hb.wk hW Δ e) (ha.wk hW Δ e)
  | _, _, _, _, .beta_sComb (A := A) (B := B) (C := C) (g := g) (a := a)
      hv hA hB hC hf hg ha, Δ, e => by
    have hv' := And.intro (noVarUnderLam_shift_lt C 1 (Δ.length + 2) 0 (by omega) hv.1)
      (noVarUnderLam_shift_lt C 1 (Δ.length + 2) 1 (by omega) hv.2)
    have hty : ((C.substAt 1 a).subst0 (.app g a)).shift 1 Δ.length =
        ((C.shift 1 (Δ.length + 2)).substAt 1 (a.shift 1 Δ.length)).subst0
          (.app (g.shift 1 Δ.length) (a.shift 1 Δ.length)) := by
      rw [mlType_shift_subst0 _ 1 Δ.length (.app g a), mlType_shift_substAt C 1 Δ.length 1 a]
      rfl
    simpa [hty] using
      MLDefEqTerm.beta_sComb hv' (hA.wk hW Δ e) (hB.wk hW (A :: Δ) (e₁ e))
        (hC.wk hW (B :: A :: Δ) (e₂ e)) (hf.wk hW Δ e) (hg.wk hW Δ e) (ha.wk hW Δ e)
  | _, _, _, _, .beta_unit (C := C) hC hc, Δ, e => by
    have hsub := mlType_shift_subst0 C 1 Δ.length .star
    have hc' := by simpa [hsub] using hc.wk hW Δ e
    simpa [hsub] using
      MLDefEqTerm.beta_unit (hC.wk hW (.unit :: Δ) (e₁ e)) hc'
  | _, _, _, _, .beta_nat_zero (C := C) hC hz hs, Δ, e => by
    have hsub0 := mlType_shift_subst0 C 1 Δ.length .zero
    have hz' := by simpa [hsub0] using hz.wk hW Δ e
    simpa [hsub0] using
      MLDefEqTerm.beta_nat_zero (hC.wk hW (.nat :: Δ) (e₁ e)) hz'
        (natStepType_shift C Δ.length ▸ hs.wk hW Δ e)
  | _, _, _, _, .beta_nat_succ (C := C) (n := n) hv hC hz hs hn, Δ, e => by
    have hv' := noVarUnderLam_shift_lt C 1 (Δ.length + 1) 0 (by omega) hv
    have hz' := by simpa [mlType_shift_subst0 C 1 Δ.length .zero] using hz.wk hW Δ e
    simpa [mlType_shift_subst0 C 1 Δ.length (.succ n)] using
      MLDefEqTerm.beta_nat_succ hv' (hC.wk hW (.nat :: Δ) (e₁ e)) hz'
        (natStepType_shift C Δ.length ▸ hs.wk hW Δ e) (hn.wk hW Δ e)
  | _, _, _, _, .beta_nat_fst_pair ha hb, Δ, e =>
    .beta_nat_fst_pair (ha.wk hW Δ e) (hb.wk hW Δ e)
  | _, _, _, _, .beta_nat_snd_pair ha hb, Δ, e =>
    .beta_nat_snd_pair (ha.wk hW Δ e) (hb.wk hW Δ e)
  | _, _, _, _, .beta_nat_pair_eta ht, Δ, e => .beta_nat_pair_eta (ht.wk hW Δ e)
  | _, _, _, _, .beta_nat_pair_numeral m n hΓ, Δ, e => by
    simpa [MLTerm.numeral_shift] using MLDefEqTerm.beta_nat_pair_numeral m n (hΓ.wk hW Δ e)
  | _, _, _, _, .beta_nat_pair_szudzik ha hb, Δ, e =>
    .beta_nat_pair_szudzik (ha.wk hW Δ e) (hb.wk hW Δ e)
  | _, _, _, _, .beta_primrec_zero ht, Δ, e => .beta_primrec_zero (ht.wk hW Δ e)
  | _, _, _, _, .beta_primrec_succ ht, Δ, e => .beta_primrec_succ (ht.wk hW Δ e)
  | _, _, _, _, .beta_primrec_id ht, Δ, e => .beta_primrec_id (ht.wk hW Δ e)
  | _, _, _, _, .beta_primrec_pair ht, Δ, e => .beta_primrec_pair (ht.wk hW Δ e)
  | _, _, _, _, .beta_primrec_comp ht, Δ, e => .beta_primrec_comp (ht.wk hW Δ e)
  | _, _, _, _, .beta_primrec_prec_zero hx, Δ, e => .beta_primrec_prec_zero (hx.wk hW Δ e)
  | _, _, _, _, .beta_primrec_prec_succ hx hy, Δ, e =>
    .beta_primrec_prec_succ (hx.wk hW Δ e) (hy.wk hW Δ e)
  | _, _, _, _, .primrec_congr ht, Δ, e => .primrec_congr (ht.wk hW Δ e)
  | _, _, _, _, .beta_kleeneTBool he hx hz, Δ, e =>
    .beta_kleeneTBool (he.wk hW Δ e) (hx.wk hW Δ e) (hz.wk hW Δ e)
  | _, _, _, _, .kleeneTBool_congr he hx hz, Δ, e =>
    .kleeneTBool_congr (he.wk hW Δ e) (hx.wk hW Δ e) (hz.wk hW Δ e)
  | _, _, _, _, .beta_sigma_fst (A := A) (B := B) (a := a) hB ha hb, Δ, e => by
    have hb' := by simpa [mlType_shift_subst0 B 1 Δ.length a] using hb.wk hW Δ e
    exact .beta_sigma_fst (hB.wk hW (A :: Δ) (e₁ e)) (ha.wk hW Δ e) hb'
  | _, _, _, _, .beta_sigma_snd (A := A) (B := B) (a := a) hv hB ha hb, Δ, e => by
    have hv' : (a.shift 1 Δ.length).IsAtom = true ∨
        (B.shift 1 (Δ.length + 1)).NoVarUnderLam 0 = true :=
      hv.imp (fun h ↦ by rwa [mlTerm_isAtom_shift])
        (fun h ↦ noVarUnderLam_shift_lt B 1 (Δ.length + 1) 0 (by omega) h)
    have hsub := mlType_shift_subst0 B 1 Δ.length a
    have hb' := by simpa [hsub] using hb.wk hW Δ e
    simpa [hsub] using
      MLDefEqTerm.beta_sigma_snd hv' (hB.wk hW (A :: Δ) (e₁ e)) (ha.wk hW Δ e) hb'
  | _, _, _, _, .beta_sum_inl (A := A) (B := B) (C := C) (a := a) hv hC hf hg ha, Δ, e => by
    have hv' := noVarUnderLam_shift_lt C 1 (Δ.length + 1) 0 (by omega) hv
    have hf_ty : (MLType.pi A ((C.shift 1 1).subst0 (.inl (.var 0)))).shift 1 Δ.length =
        .pi (A.shift 1 Δ.length)
          (((C.shift 1 (Δ.length + 1)).shift 1 1).subst0 (.inl (.var 0))) := by
      have h1 := mlType_shift_substAt (C.shift 1 1) 1 (Δ.length + 1) 0 (.inl (.var 0))
      have h2 := mlType_shift_comm C 1 1 1 (Δ.length + 1) (by omega)
      simpa [MLType.subst0_def, Nat.add_assoc, h2] using h1
    have hg_ty : (MLType.pi B ((C.shift 1 1).subst0 (.inr (.var 0)))).shift 1 Δ.length =
        .pi (B.shift 1 Δ.length)
          (((C.shift 1 (Δ.length + 1)).shift 1 1).subst0 (.inr (.var 0))) := by
      have h1 := mlType_shift_substAt (C.shift 1 1) 1 (Δ.length + 1) 0 (.inr (.var 0))
      have h2 := mlType_shift_comm C 1 1 1 (Δ.length + 1) (by omega)
      simpa [MLType.subst0_def, Nat.add_assoc, h2] using h1
    have hsub := mlType_shift_subst0 C 1 Δ.length (.inl a)
    simpa [hsub] using
      MLDefEqTerm.beta_sum_inl hv' (hC.wk hW (.sum A B :: Δ) (e₁ e))
        (hf_ty ▸ hf.wk hW Δ e) (hg_ty ▸ hg.wk hW Δ e) (ha.wk hW Δ e)
  | _, _, _, _, .beta_sum_inr (A := A) (B := B) (C := C) (b := b) hv hC hf hg hb, Δ, e => by
    have hv' := noVarUnderLam_shift_lt C 1 (Δ.length + 1) 0 (by omega) hv
    have hf_ty : (MLType.pi A ((C.shift 1 1).subst0 (.inl (.var 0)))).shift 1 Δ.length =
        .pi (A.shift 1 Δ.length)
          (((C.shift 1 (Δ.length + 1)).shift 1 1).subst0 (.inl (.var 0))) := by
      have h1 := mlType_shift_substAt (C.shift 1 1) 1 (Δ.length + 1) 0 (.inl (.var 0))
      have h2 := mlType_shift_comm C 1 1 1 (Δ.length + 1) (by omega)
      simpa [MLType.subst0_def, Nat.add_assoc, h2] using h1
    have hg_ty : (MLType.pi B ((C.shift 1 1).subst0 (.inr (.var 0)))).shift 1 Δ.length =
        .pi (B.shift 1 Δ.length)
          (((C.shift 1 (Δ.length + 1)).shift 1 1).subst0 (.inr (.var 0))) := by
      have h1 := mlType_shift_substAt (C.shift 1 1) 1 (Δ.length + 1) 0 (.inr (.var 0))
      have h2 := mlType_shift_comm C 1 1 1 (Δ.length + 1) (by omega)
      simpa [MLType.subst0_def, Nat.add_assoc, h2] using h1
    have hsub := mlType_shift_subst0 C 1 Δ.length (.inr b)
    simpa [hsub] using
      MLDefEqTerm.beta_sum_inr hv' (hC.wk hW (.sum A B :: Δ) (e₁ e))
        (hf_ty ▸ hf.wk hW Δ e) (hg_ty ▸ hg.wk hW Δ e) (hb.wk hW Δ e)
  | _, _, _, _, .beta_id (A := A) (C := C) (a := a) hv hA hC hd ha, Δ, e => by
    have hv' : (a.shift 1 Δ.length).IsAtom = true ∨
        ((C.shift 1 (Δ.length + 3)).NoVarUnderLam 0 = true ∧
          (C.shift 1 (Δ.length + 3)).NoVarUnderLam 1 = true ∧
          (C.shift 1 (Δ.length + 3)).NoVarUnderLam 2 = true) :=
      hv.imp (fun h ↦ by rwa [mlTerm_isAtom_shift]) fun ⟨h0, h1, h2⟩ ↦
        ⟨noVarUnderLam_shift_lt C 1 (Δ.length + 3) 0 (by omega) h0,
          noVarUnderLam_shift_lt C 1 (Δ.length + 3) 1 (by omega) h1,
          noVarUnderLam_shift_lt C 1 (Δ.length + 3) 2 (by omega) h2⟩
    have hC_ctx : shiftCtx (.idType (A.shift 2 0) (.var 1) (.var 0) :: A.shift 1 0 :: A :: Δ) W Γ₀ =
        .idType ((A.shift 1 Δ.length).shift 2 0) (.var 1) (.var 0) ::
          (A.shift 1 Δ.length).shift 1 0 :: A.shift 1 Δ.length :: shiftCtx Δ W Γ₀ := by
      have h1 : (A.shift 1 0).shift 1 (Δ.length + 1) = (A.shift 1 Δ.length).shift 1 0 := by
        simpa [Nat.add_comm] using mlType_shift_comm A 1 1 0 Δ.length (Nat.zero_le _)
      have h2 : (A.shift 2 0).shift 1 (Δ.length + 2) = (A.shift 1 Δ.length).shift 2 0 := by
        simpa [Nat.add_comm] using mlType_shift_comm A 2 1 0 Δ.length (Nat.zero_le _)
      have hv1 : 1 < Δ.length + 2 := by omega
      have hv0 : 0 < Δ.length + 2 := by omega
      simp [shiftCtx, h1, h2, hv1, hv0]
    have hC' := hC_ctx ▸ hC.wk hW
      (.idType (A.shift 2 0) (.var 1) (.var 0) :: A.shift 1 0 :: A :: Δ)
      (e₃ e)
    have hd_ty : (MLType.pi A ((((C.shift 1 3).substAt 2 (.var 0)).substAt 1 (.var 0)).subst0
        (.refl (.var 0)))).shift 1 Δ.length =
        .pi (A.shift 1 Δ.length) (((((C.shift 1 (Δ.length + 3)).shift 1 3).substAt 2
          (.var 0)).substAt 1 (.var 0)).subst0 (.refl (.var 0))) := by
      refine congrArg₂ MLType.pi rfl ?_
      rw [MLType.subst0_def, MLType.subst0_def]
      rw [mlType_shift_substAt _ 1 (Δ.length + 1) 0 (.refl (.var 0)),
        mlType_shift_substAt _ 1 (Δ.length + 1) 1 (.var 0),
        mlType_shift_substAt (C.shift 1 3) 1 (Δ.length + 1) 2 (.var 0)]
      have hcomm := mlType_shift_comm C 1 1 3 (Δ.length + 3) (by omega)
      have hv0 : 0 < Δ.length + 1 := by omega
      have heq : Δ.length + 1 + 2 + 1 = Δ.length + 3 + 1 := by omega
      simp [hv0, heq, hcomm]
    have hres : (((C.substAt 2 a).substAt 1 a).subst0 (.refl a)).shift 1 Δ.length =
        (((C.shift 1 (Δ.length + 3)).substAt 2 (a.shift 1 Δ.length)).substAt 1
          (a.shift 1 Δ.length)).subst0 (.refl (a.shift 1 Δ.length)) := by
      rw [mlType_shift_subst0 _ 1 Δ.length (.refl a),
        mlType_shift_substAt _ 1 Δ.length 1 a,
        mlType_shift_substAt C 1 Δ.length 2 a]
      rfl
    simpa [hres] using
      MLDefEqTerm.beta_id hv' (hA.wk hW Δ e) hC' (hd_ty ▸ hd.wk hW Δ e) (ha.wk hW Δ e)
  | _, _, _, _, .beta_W (a := a) (b := b) (x := x) (f := f) (C := C)
      hs hv ha hb hC hh hx hf, Δ, e => by
    have hv' := noVarUnderLam_shift_lt C 1 (Δ.length + 1) 0 (by omega) hv
    have hb' := by simpa [mlType_nonDepPi_shift] using hb.wk hW Δ e
    have hh' := by simpa [wElimStepType_shift] using hh.wk hW Δ e
    have hf' := by simpa [mlType_nonDepPi_shift] using hf.wk hW Δ e
    simpa [wElimChild_shift, mlType_shift_subst0 C 1 Δ.length (.wSup x f)] using
      MLDefEqTerm.beta_W hs hv' (ha.wk hW Δ e) hb'
        (hC.wk hW (.el (.codeW a b) :: Δ) (e₁ e)) hh' (hx.wk hW Δ e) hf'
  | _, _, _, _, .beta_V (a := a) (f := f) (C := C) hv hvC hC hh ha hf, Δ, e => by
    have hvC' := noVarUnderLam_shift_lt C 1 (Δ.length + 1) 0 (by omega) hvC
    have hh' := by simpa [elimVStepType_shift] using hh.wk hW Δ e
    have hf' := by simpa [mlType_nonDepPi_shift] using hf.wk hW Δ e
    simpa [elimVChild_shift, mlType_shift_subst0 C 1 Δ.length (.supV a f)] using
      MLDefEqTerm.beta_V hv hvC' (hC.wk hW (.iterSet :: Δ) (e₁ e)) hh' (ha.wk hW Δ e) hf'
  | _, _, _, _, .beta_indCovRf (s := s) (i := i) (c := c) (v := v) (a := a) (r := r) (P := P)
      hi hvP hs hi' hc hv hP hq1 hq2 ha hr, Δ, e => by
    have hvP' := And.intro (noVarUnderLam_shift_lt P 1 (Δ.length + 2) 0 (by omega) hvP.1)
      (noVarUnderLam_shift_lt P 1 (Δ.length + 2) 1 (by omega) hvP.2)
    have hi'' := by simpa [mlType_nonDepPi_shift] using hi'.wk hW Δ e
    have hc' := by simpa [axCovCType_shift] using hc.wk hW Δ e
    have hv' := by simpa [mlType_nonDepPi_shift] using hv.wk hW Δ e
    have hP' := indCovMotiveCtx_shift s i c v Δ W Γ₀ ▸ hP.wk hW
      (.el (.codeIndCov (s.shift 1 0) (i.shift 1 0) (c.shift 1 0) (v.shift 1 0) (.var 0)) ::
        .el s :: Δ) (e₂ e)
    have hq1' := by simpa [indCovQ1Type_shift] using hq1.wk hW Δ e
    have hq2' := by simpa [indCovQ2Type_shift] using hq2.wk hW Δ e
    simpa [mlType_shift_subst2 P a (.indCovRf a r) Δ.length] using
      MLDefEqTerm.beta_indCovRf hi hvP' (hs.wk hW Δ e) hi'' hc' hv' hP' hq1' hq2'
        (ha.wk hW Δ e) (hr.wk hW Δ e)
  | _, _, _, _, .beta_indCovTr (s := s) (i := i) (c := c) (v := v) (a := a) (j := j) (k := k)
      (P := P) hi hvP hs hi' hc hv hP hq1 hq2 ha hj hk, Δ, e => by
    have hvP' := And.intro (noVarUnderLam_shift_lt P 1 (Δ.length + 2) 0 (by omega) hvP.1)
      (noVarUnderLam_shift_lt P 1 (Δ.length + 2) 1 (by omega) hvP.2)
    have hi'' := by simpa [mlType_nonDepPi_shift] using hi'.wk hW Δ e
    have hc' := by simpa [axCovCType_shift] using hc.wk hW Δ e
    have hv' := by simpa [mlType_nonDepPi_shift] using hv.wk hW Δ e
    have hP' := indCovMotiveCtx_shift s i c v Δ W Γ₀ ▸ hP.wk hW
      (.el (.codeIndCov (s.shift 1 0) (i.shift 1 0) (c.shift 1 0) (v.shift 1 0) (.var 0)) ::
        .el s :: Δ) (e₂ e)
    have hq1' := by simpa [indCovQ1Type_shift] using hq1.wk hW Δ e
    have hq2' := by simpa [indCovQ2Type_shift] using hq2.wk hW Δ e
    have hk' := indCovTrBranch_shift s i c v a j Δ.length ▸ hk.wk hW Δ e
    simpa [indCovChild_shift, mlType_shift_subst2 P a (.indCovTr a j k) Δ.length] using
      MLDefEqTerm.beta_indCovTr hi hvP' (hs.wk hW Δ e) hi'' hc' hv' hP' hq1' hq2'
        (ha.wk hW Δ e) (hj.wk hW Δ e) hk'
  | _, _, _, _, .beta_indCovChild (s := s) (i := i) (c := c) (v := v) (a := a) (j := j) (k := k)
      (z := z) (u := u) (P := P) hi hvP hs hi' hc hv hP hq1 hq2 ha hj hk hz hu, Δ, e => by
    have hvP' := And.intro (noVarUnderLam_shift_lt P 1 (Δ.length + 2) 0 (by omega) hvP.1)
      (noVarUnderLam_shift_lt P 1 (Δ.length + 2) 1 (by omega) hvP.2)
    have hi'' := by simpa [mlType_nonDepPi_shift] using hi'.wk hW Δ e
    have hc' := by simpa [axCovCType_shift] using hc.wk hW Δ e
    have hv' := by simpa [mlType_nonDepPi_shift] using hv.wk hW Δ e
    have hP' := indCovMotiveCtx_shift s i c v Δ W Γ₀ ▸ hP.wk hW
      (.el (.codeIndCov (s.shift 1 0) (i.shift 1 0) (c.shift 1 0) (v.shift 1 0) (.var 0)) ::
        .el s :: Δ) (e₂ e)
    have hq1' := by simpa [indCovQ1Type_shift] using hq1.wk hW Δ e
    have hq2' := by simpa [indCovQ2Type_shift] using hq2.wk hW Δ e
    have hk' := indCovTrBranch_shift s i c v a j Δ.length ▸ hk.wk hW Δ e
    simpa [indCovChild_shift, mlType_shift_subst2 P z (.app (.app k z) u) Δ.length] using
      MLDefEqTerm.beta_indCovChild hi hvP' (hs.wk hW Δ e) hi'' hc' hv' hP' hq1' hq2'
        (ha.wk hW Δ e) (hj.wk hW Δ e) hk' (hz.wk hW Δ e) (hu.wk hW Δ e)

private theorem MLDerivable.wk {F : MLFeatureFlags} {Γ₀ : List MLType} {W : MLType}
    (hW : MLTypeWellFormed F Γ₀ W) :
    ∀ {Γ : List MLType} {t : MLTerm} {A : MLType},
      MLDerivable F Γ t A →
        ∀ (Δ : List MLType), Γ = Δ ++ Γ₀ →
          MLDerivable F (shiftCtx Δ W Γ₀) (t.shift 1 Δ.length) (A.shift 1 Δ.length)
  | _, _, _, .var (i := i) hΓ hi, Δ, e => by
    rw [e] at hi
    obtain ⟨B, hB_get, hB_eq⟩ := shiftCtx_lookup (W := W) hi
    have hite : (MLTerm.var i).shift 1 Δ.length = .var (if i < Δ.length then i else i + 1) := by
      by_cases h : i < Δ.length <;> simp [h]
    rw [hite, hB_eq]; exact .var (hΓ.wk hW Δ e) hB_get
  | _, _, _, .conv ht hAB, Δ, e => .conv (ht.wk hW Δ e) (hAB.wk hW Δ e)
  | _, _, _, .elim_empty he hC, Δ, e => .elim_empty (he.wk hW Δ e) (hC.wk hW Δ e)
  | _, _, _, .intro_unit hΓ, Δ, e => .intro_unit (hΓ.wk hW Δ e)
  | _, _, _, .elim_unit (C := C) (u := u) hv hC hc hu, Δ, e => by
    have hv' : (u.shift 1 Δ.length).IsAtom = true ∨
        (C.shift 1 (Δ.length + 1)).NoVarUnderLam 0 = true :=
      hv.imp (fun h ↦ by rwa [mlTerm_isAtom_shift])
        (fun h ↦ noVarUnderLam_shift_lt C 1 (Δ.length + 1) 0 (by omega) h)
    have hsub0 := mlType_shift_subst0 C 1 Δ.length .star
    have hsubU := mlType_shift_subst0 C 1 Δ.length u
    simpa [hsubU] using
      MLDerivable.elim_unit hv' (hC.wk hW (.unit :: Δ) (e₁ e))
        (by simpa [hsub0] using hc.wk hW Δ e) (hu.wk hW Δ e)
  | _, _, _, .intro_zero hΓ, Δ, e => .intro_zero (hΓ.wk hW Δ e)
  | _, _, _, .intro_succ ht, Δ, e => .intro_succ (ht.wk hW Δ e)
  | _, _, _, .elim_nat (C := C) (n := n) hv hC hz hs hn, Δ, e => by
    have hv' := noVarUnderLam_shift_lt C 1 (Δ.length + 1) 0 (by omega) hv
    have hz' := by simpa [mlType_shift_subst0 C 1 Δ.length .zero] using hz.wk hW Δ e
    simpa [mlType_shift_subst0 C 1 Δ.length n] using
      MLDerivable.elim_nat hv' (hC.wk hW (.nat :: Δ) (e₁ e)) hz'
        (natStepType_shift C Δ.length ▸ hs.wk hW Δ e) (hn.wk hW Δ e)
  | _, _, _, .intro_natPair ha hb, Δ, e => .intro_natPair (ha.wk hW Δ e) (hb.wk hW Δ e)
  | _, _, _, .app_primrec ht, Δ, e => .app_primrec (ht.wk hW Δ e)
  | _, _, _, .intro_kleeneTBool he hx hz, Δ, e =>
    .intro_kleeneTBool (he.wk hW Δ e) (hx.wk hW Δ e) (hz.wk hW Δ e)
  | _, _, _, .intro_pi (A := A) hA hb, Δ, e => .intro_pi (hA.wk hW Δ e) (hb.wk hW (A :: Δ) (e₁ e))
  | _, _, _, .intro_iComb hA, Δ, e => by
    simpa [mlType_nonDepPi_shift] using MLDerivable.intro_iComb (hA.wk hW Δ e)
  | _, _, _, .intro_kComb hA hB, Δ, e => by
    simpa [mlType_nonDepPi_shift] using
      MLDerivable.intro_kComb (hA.wk hW Δ e) (hB.wk hW Δ e)
  | _, _, _, .intro_sComb (A := A) (B := B) (C := C) hv hA hB hC, Δ, e => by
    have hv' := noVarUnderLam_shift_lt C 1 (Δ.length + 2) 0 (by omega) hv
    simpa [sCombType_shift] using
      MLDerivable.intro_sComb hv' (hA.wk hW Δ e) (hB.wk hW (A :: Δ) (e₁ e))
        (hC.wk hW (B :: A :: Δ) (e₂ e))
  | _, _, _, .elim_pi (B := B) (a := a) hv hf ha, Δ, e => by
    have hv' : (a.shift 1 Δ.length).IsAtom = true ∨
        (B.shift 1 (Δ.length + 1)).NoVarUnderLam 0 = true :=
      hv.imp (fun h ↦ by rwa [mlTerm_isAtom_shift])
        (fun h ↦ noVarUnderLam_shift_lt B 1 (Δ.length + 1) 0 (by omega) h)
    simpa [mlType_shift_subst0 B 1 Δ.length a] using
      MLDerivable.elim_pi hv' (hf.wk hW Δ e) (ha.wk hW Δ e)
  | _, _, _, .intro_sigma (A := A) (B := B) (a := a) hv hB ha hb, Δ, e => by
    have hv' : (a.shift 1 Δ.length).IsAtom = true ∨
        (B.shift 1 (Δ.length + 1)).NoVarUnderLam 0 = true :=
      hv.imp (fun h ↦ by rwa [mlTerm_isAtom_shift])
        (fun h ↦ noVarUnderLam_shift_lt B 1 (Δ.length + 1) 0 (by omega) h)
    have hb' := by simpa [mlType_shift_subst0 B 1 Δ.length a] using hb.wk hW Δ e
    exact .intro_sigma hv' (hB.wk hW (A :: Δ) (e₁ e)) (ha.wk hW Δ e) hb'
  | _, _, _, .elim_sigma_fst hp, Δ, e => .elim_sigma_fst (hp.wk hW Δ e)
  | _, _, _, .elim_sigma_snd (B := B) (p := p) hv hp, Δ, e => by
    have hv' := noVarUnderLam_shift_lt B 1 (Δ.length + 1) 0 (by omega) hv
    simpa [mlType_shift_subst0 B 1 Δ.length (.fst p)] using
      MLDerivable.elim_sigma_snd hv' (hp.wk hW Δ e)
  | _, _, _, .intro_inl hB ha, Δ, e => .intro_inl (hB.wk hW Δ e) (ha.wk hW Δ e)
  | _, _, _, .intro_inr hA hb, Δ, e => .intro_inr (hA.wk hW Δ e) (hb.wk hW Δ e)
  | _, _, _, .elim_sum (A := A) (B := B) (C := C) (s := s) hv hC hf hg hs, Δ, e => by
    have hv' := noVarUnderLam_shift_lt C 1 (Δ.length + 1) 0 (by omega) hv
    have hf_ty : (MLType.pi A ((C.shift 1 1).subst0 (.inl (.var 0)))).shift 1 Δ.length =
        .pi (A.shift 1 Δ.length)
          (((C.shift 1 (Δ.length + 1)).shift 1 1).subst0 (.inl (.var 0))) := by
      have h1 := mlType_shift_substAt (C.shift 1 1) 1 (Δ.length + 1) 0 (.inl (.var 0))
      have h2 := mlType_shift_comm C 1 1 1 (Δ.length + 1) (by omega)
      simpa [MLType.subst0_def, Nat.add_assoc, h2] using h1
    have hg_ty : (MLType.pi B ((C.shift 1 1).subst0 (.inr (.var 0)))).shift 1 Δ.length =
        .pi (B.shift 1 Δ.length)
          (((C.shift 1 (Δ.length + 1)).shift 1 1).subst0 (.inr (.var 0))) := by
      have h1 := mlType_shift_substAt (C.shift 1 1) 1 (Δ.length + 1) 0 (.inr (.var 0))
      have h2 := mlType_shift_comm C 1 1 1 (Δ.length + 1) (by omega)
      simpa [MLType.subst0_def, Nat.add_assoc, h2] using h1
    simpa [mlType_shift_subst0 C 1 Δ.length s] using
      MLDerivable.elim_sum hv' (hC.wk hW (.sum A B :: Δ) (e₁ e))
        (hf_ty ▸ hf.wk hW Δ e) (hg_ty ▸ hg.wk hW Δ e) (hs.wk hW Δ e)
  | _, _, _, .intro_id ha, Δ, e => .intro_id (ha.wk hW Δ e)
  | _, _, _, .elim_id (A := A) (C := C) (a := a) (b := b) (p := p) hv hA hC hd ha hb hp, Δ, e => by
    have hv' := And.intro (noVarUnderLam_shift_lt C 1 (Δ.length + 3) 0 (by omega) hv.1)
      (And.intro (noVarUnderLam_shift_lt C 1 (Δ.length + 3) 1 (by omega) hv.2.1)
        (noVarUnderLam_shift_lt C 1 (Δ.length + 3) 2 (by omega) hv.2.2))
    have hC_ctx : shiftCtx (.idType (A.shift 2 0) (.var 1) (.var 0) :: A.shift 1 0 :: A :: Δ) W Γ₀ =
        .idType ((A.shift 1 Δ.length).shift 2 0) (.var 1) (.var 0) ::
          (A.shift 1 Δ.length).shift 1 0 :: A.shift 1 Δ.length :: shiftCtx Δ W Γ₀ := by
      have h1 : (A.shift 1 0).shift 1 (Δ.length + 1) = (A.shift 1 Δ.length).shift 1 0 := by
        simpa [Nat.add_comm] using mlType_shift_comm A 1 1 0 Δ.length (Nat.zero_le _)
      have h2 : (A.shift 2 0).shift 1 (Δ.length + 2) = (A.shift 1 Δ.length).shift 2 0 := by
        simpa [Nat.add_comm] using mlType_shift_comm A 2 1 0 Δ.length (Nat.zero_le _)
      have hv1 : 1 < Δ.length + 2 := by omega
      have hv0 : 0 < Δ.length + 2 := by omega
      simp [shiftCtx, h1, h2, hv1, hv0]
    have hC' := hC_ctx ▸ hC.wk hW
      (.idType (A.shift 2 0) (.var 1) (.var 0) :: A.shift 1 0 :: A :: Δ)
      (e₃ e)
    have hd_ty : (MLType.pi A ((((C.shift 1 3).substAt 2 (.var 0)).substAt 1 (.var 0)).subst0
        (.refl (.var 0)))).shift 1 Δ.length =
        .pi (A.shift 1 Δ.length) (((((C.shift 1 (Δ.length + 3)).shift 1 3).substAt 2
          (.var 0)).substAt 1 (.var 0)).subst0 (.refl (.var 0))) := by
      refine congrArg₂ MLType.pi rfl ?_
      rw [MLType.subst0_def, MLType.subst0_def]
      rw [mlType_shift_substAt _ 1 (Δ.length + 1) 0 (.refl (.var 0)),
        mlType_shift_substAt _ 1 (Δ.length + 1) 1 (.var 0),
        mlType_shift_substAt (C.shift 1 3) 1 (Δ.length + 1) 2 (.var 0)]
      have hcomm := mlType_shift_comm C 1 1 3 (Δ.length + 3) (by omega)
      have hv0 : 0 < Δ.length + 1 := by omega
      have heq : Δ.length + 1 + 2 + 1 = Δ.length + 3 + 1 := by omega
      simp [hv0, heq, hcomm]
    have hres : (((C.substAt 2 a).substAt 1 b).subst0 p).shift 1 Δ.length =
        (((C.shift 1 (Δ.length + 3)).substAt 2 (a.shift 1 Δ.length)).substAt 1
          (b.shift 1 Δ.length)).subst0 (p.shift 1 Δ.length) := by
      rw [mlType_shift_subst0 _ 1 Δ.length p,
        mlType_shift_substAt _ 1 Δ.length 1 b,
        mlType_shift_substAt C 1 Δ.length 2 a]
    simpa [hres] using
      MLDerivable.elim_id hv' (hA.wk hW Δ e) hC' (hd_ty ▸ hd.wk hW Δ e)
        (ha.wk hW Δ e) (hb.wk hW Δ e) (hp.wk hW Δ e)
  | _, _, _, .form_codeEmpty hΓ, Δ, e => .form_codeEmpty (hΓ.wk hW Δ e)
  | _, _, _, .form_codeUnit hΓ, Δ, e => .form_codeUnit (hΓ.wk hW Δ e)
  | _, _, _, .form_codeNat hΓ, Δ, e => .form_codeNat (hΓ.wk hW Δ e)
  | _, _, _, .form_codePi ha hf, Δ, e => by
    have hf' := by simpa [mlType_nonDepPi_shift] using hf.wk hW Δ e
    exact .form_codePi (ha.wk hW Δ e) hf'
  | _, _, _, .form_codeSigma ha hf, Δ, e => by
    have hf' := by simpa [mlType_nonDepPi_shift] using hf.wk hW Δ e
    exact .form_codeSigma (ha.wk hW Δ e) hf'
  | _, _, _, .form_codeSum ha hb, Δ, e => .form_codeSum (ha.wk hW Δ e) (hb.wk hW Δ e)
  | _, _, _, .form_codeId ha hx hy, Δ, e =>
    .form_codeId (ha.wk hW Δ e) (hx.wk hW Δ e) (hy.wk hW Δ e)
  | _, _, _, .form_codeW hs ha hb, Δ, e => by
    have hb' := by simpa [mlType_nonDepPi_shift] using hb.wk hW Δ e
    exact .form_codeW hs (ha.wk hW Δ e) hb'
  | _, _, _, .intro_W hs ha hb hx hf, Δ, e => by
    have hb' := by simpa [mlType_nonDepPi_shift] using hb.wk hW Δ e
    have hf' := by simpa [mlType_nonDepPi_shift] using hf.wk hW Δ e
    exact .intro_W hs (ha.wk hW Δ e) hb' (hx.wk hW Δ e) hf'
  | _, _, _, .elim_W (a := a) (b := b) (C := C) (w := w) hs hv ha hb hC hh hw, Δ, e => by
    have hv' := noVarUnderLam_shift_lt C 1 (Δ.length + 1) 0 (by omega) hv
    have hb' := by simpa [mlType_nonDepPi_shift] using hb.wk hW Δ e
    have hh' := by simpa [wElimStepType_shift] using hh.wk hW Δ e
    simpa [mlType_shift_subst0 C 1 Δ.length w] using
      MLDerivable.elim_W hs hv' (ha.wk hW Δ e) hb' (hC.wk hW (.el (.codeW a b) :: Δ) (e₁ e))
        hh' (hw.wk hW Δ e)
  | _, _, _, .form_indCov hi hs hi' hc hv ha, Δ, e => by
    have hi'' := by simpa [mlType_nonDepPi_shift] using hi'.wk hW Δ e
    have hc' := by simpa [axCovCType_shift] using hc.wk hW Δ e
    have hv' := by simpa [mlType_nonDepPi_shift] using hv.wk hW Δ e
    exact .form_indCov hi (hs.wk hW Δ e) hi'' hc' hv' (ha.wk hW Δ e)
  | _, _, _, .intro_indCovRf hi hs hi' hc hv ha hr, Δ, e => by
    have hi'' := by simpa [mlType_nonDepPi_shift] using hi'.wk hW Δ e
    have hc' := by simpa [axCovCType_shift] using hc.wk hW Δ e
    have hv' := by simpa [mlType_nonDepPi_shift] using hv.wk hW Δ e
    exact .intro_indCovRf hi (hs.wk hW Δ e) hi'' hc' hv' (ha.wk hW Δ e) (hr.wk hW Δ e)
  | _, _, _, .intro_indCovTr (s := s) (i := i) (c := c) (v := v) (a := a) (j := j)
      hi hs hi' hc hv ha hj hr, Δ, e => by
    have hi'' := by simpa [mlType_nonDepPi_shift] using hi'.wk hW Δ e
    have hc' := by simpa [axCovCType_shift] using hc.wk hW Δ e
    have hv' := by simpa [mlType_nonDepPi_shift] using hv.wk hW Δ e
    exact .intro_indCovTr hi (hs.wk hW Δ e) hi'' hc' hv' (ha.wk hW Δ e) (hj.wk hW Δ e)
      (indCovTrBranch_shift s i c v a j Δ.length ▸ hr.wk hW Δ e)
  | _, _, _, .elim_indCov (s := s) (i := i) (c := c) (v := v) (a := a) (p := p) (P := P)
      hi hvP hs hi' hc hv hP hq1 hq2 ha hp, Δ, e => by
    have hvP' := And.intro (noVarUnderLam_shift_lt P 1 (Δ.length + 2) 0 (by omega) hvP.1)
      (noVarUnderLam_shift_lt P 1 (Δ.length + 2) 1 (by omega) hvP.2)
    have hi'' := by simpa [mlType_nonDepPi_shift] using hi'.wk hW Δ e
    have hc' := by simpa [axCovCType_shift] using hc.wk hW Δ e
    have hv' := by simpa [mlType_nonDepPi_shift] using hv.wk hW Δ e
    have hP' := indCovMotiveCtx_shift s i c v Δ W Γ₀ ▸ hP.wk hW
      (.el (.codeIndCov (s.shift 1 0) (i.shift 1 0) (c.shift 1 0) (v.shift 1 0) (.var 0)) ::
        .el s :: Δ) (e₂ e)
    have hq1' := by simpa [indCovQ1Type_shift] using hq1.wk hW Δ e
    have hq2' := by simpa [indCovQ2Type_shift] using hq2.wk hW Δ e
    simpa [mlType_shift_subst2 P a p Δ.length] using
      MLDerivable.elim_indCov hi hvP' (hs.wk hW Δ e) hi'' hc' hv' hP' hq1' hq2'
        (ha.wk hW Δ e) (hp.wk hW Δ e)
  | _, _, _, .form_coindPos hc0 hs hi' hc hv ha, Δ, e => by
    have hi'' := by simpa [mlType_nonDepPi_shift] using hi'.wk hW Δ e
    have hc' := by simpa [axCovCType_shift] using hc.wk hW Δ e
    have hv' := by simpa [mlType_nonDepPi_shift] using hv.wk hW Δ e
    exact .form_coindPos hc0 (hs.wk hW Δ e) hi'' hc' hv' (ha.wk hW Δ e)
  | _, _, _, .elim_coindAx1 hc0 hs hi' hc hv ha hq, Δ, e => by
    have hi'' := by simpa [mlType_nonDepPi_shift] using hi'.wk hW Δ e
    have hc' := by simpa [axCovCType_shift] using hc.wk hW Δ e
    have hv' := by simpa [mlType_nonDepPi_shift] using hv.wk hW Δ e
    exact .elim_coindAx1 hc0 (hs.wk hW Δ e) hi'' hc' hv' (ha.wk hW Δ e) (hq.wk hW Δ e)
  | _, _, _, .elim_coindAx2 hc0 hs hi' hc hv ha hj hq, Δ, e => by
    have hi'' := by simpa [mlType_nonDepPi_shift] using hi'.wk hW Δ e
    have hc' := by simpa [axCovCType_shift] using hc.wk hW Δ e
    have hv' := by simpa [mlType_nonDepPi_shift] using hv.wk hW Δ e
    simpa [coindAx2Type_shift] using
      MLDerivable.elim_coindAx2 hc0 (hs.wk hW Δ e) hi'' hc' hv' (ha.wk hW Δ e)
        (hj.wk hW Δ e) (hq.wk hW Δ e)
  | _, _, _, .intro_coindAx3 (s := s) (v := v) (a := a) (P := P)
      hc0 hvP hs hi' hc hv hP ha hm hq1 hq2, Δ, e => by
    have hvP' := noVarUnderLam_shift_lt P 1 (Δ.length + 1) 0 (by omega) hvP
    have hi'' := by simpa [mlType_nonDepPi_shift] using hi'.wk hW Δ e
    have hc' := by simpa [axCovCType_shift] using hc.wk hW Δ e
    have hv' := by simpa [mlType_nonDepPi_shift] using hv.wk hW Δ e
    have hm' := by simpa [mlType_shift_subst0 P 1 Δ.length a] using hm.wk hW Δ e
    have hq1_ty : (MLType.pi (.el s)
        (nonDepPi P (.el (.app (v.shift 1 0) (.var 0))))).shift 1 Δ.length =
        .pi (.el (s.shift 1 Δ.length)) (nonDepPi (P.shift 1 (Δ.length + 1))
          (.el (.app ((v.shift 1 Δ.length).shift 1 0) (.var 0)))) := by
      have hv1 := mlTerm_shift_comm v 1 1 0 Δ.length (Nat.zero_le _)
      have h0 : 0 < Δ.length + 1 := by omega
      simp [mlType_nonDepPi_shift, h0, hv1]
    have hq2' := by simpa [coindQ2Type_shift] using hq2.wk hW Δ e
    exact .intro_coindAx3 hc0 hvP' (hs.wk hW Δ e) hi'' hc' hv' (hP.wk hW (.el s :: Δ) (e₁ e))
      (ha.wk hW Δ e) hm' (hq1_ty ▸ hq1.wk hW Δ e) hq2'
  | _, _, _, .form_superUniv hs ha hb, Δ, e => by
    have hb' := by simpa [mlType_nonDepPi_shift] using hb.wk hW Δ e
    exact .form_superUniv hs (ha.wk hW Δ e) hb'
  | _, _, _, .elim_subInj hs ha hb hc, Δ, e => by
    have hb' := by simpa [mlType_nonDepPi_shift] using hb.wk hW Δ e
    exact .elim_subInj hs (ha.wk hW Δ e) hb' (hc.wk hW Δ e)
  | _, _, _, .intro_uDom hs ha hb, Δ, e => by
    have hb' := by simpa [mlType_nonDepPi_shift] using hb.wk hW Δ e
    exact .intro_uDom hs (ha.wk hW Δ e) hb'
  | _, _, _, .intro_uBase hs ha hb hz, Δ, e => by
    have hb' := by simpa [mlType_nonDepPi_shift] using hb.wk hW Δ e
    exact .intro_uBase hs (ha.wk hW Δ e) hb' (hz.wk hW Δ e)
  | _, _, _, .intro_uEmpty hs ha hb, Δ, e => by
    have hb' := by simpa [mlType_nonDepPi_shift] using hb.wk hW Δ e
    exact .intro_uEmpty hs (ha.wk hW Δ e) hb'
  | _, _, _, .intro_uUnit hs ha hb, Δ, e => by
    have hb' := by simpa [mlType_nonDepPi_shift] using hb.wk hW Δ e
    exact .intro_uUnit hs (ha.wk hW Δ e) hb'
  | _, _, _, .intro_uNat hs ha hb, Δ, e => by
    have hb' := by simpa [mlType_nonDepPi_shift] using hb.wk hW Δ e
    exact .intro_uNat hs (ha.wk hW Δ e) hb'
  | _, _, _, .intro_uPi hs ha hb hc hg, Δ, e => by
    have hb' := by simpa [mlType_nonDepPi_shift] using hb.wk hW Δ e
    have hg' := by simpa [mlType_nonDepPi_shift] using hg.wk hW Δ e
    exact .intro_uPi hs (ha.wk hW Δ e) hb' (hc.wk hW Δ e) hg'
  | _, _, _, .intro_uSigma hs ha hb hc hg, Δ, e => by
    have hb' := by simpa [mlType_nonDepPi_shift] using hb.wk hW Δ e
    have hg' := by simpa [mlType_nonDepPi_shift] using hg.wk hW Δ e
    exact .intro_uSigma hs (ha.wk hW Δ e) hb' (hc.wk hW Δ e) hg'
  | _, _, _, .intro_uSum hs ha hb hc1 hc2, Δ, e => by
    have hb' := by simpa [mlType_nonDepPi_shift] using hb.wk hW Δ e
    exact .intro_uSum hs (ha.wk hW Δ e) hb' (hc1.wk hW Δ e) (hc2.wk hW Δ e)
  | _, _, _, .intro_uId hs ha hb hc hx hy, Δ, e => by
    have hb' := by simpa [mlType_nonDepPi_shift] using hb.wk hW Δ e
    exact .intro_uId hs (ha.wk hW Δ e) hb' (hc.wk hW Δ e) (hx.wk hW Δ e) (hy.wk hW Δ e)
  | _, _, _, .intro_uW hs ha hb hc hg, Δ, e => by
    have hb' := by simpa [mlType_nonDepPi_shift] using hb.wk hW Δ e
    have hg' := by simpa [mlType_nonDepPi_shift] using hg.wk hW Δ e
    exact .intro_uW hs (ha.wk hW Δ e) hb' (hc.wk hW Δ e) hg'
  | _, _, _, .intro_V hv ha hf, Δ, e => by
    have hf' := by simpa [mlType_nonDepPi_shift] using hf.wk hW Δ e
    exact .intro_V hv (ha.wk hW Δ e) hf'
  | _, _, _, .elim_V (C := C) (v := v) hv hvC hC hh hw, Δ, e => by
    have hvC' := noVarUnderLam_shift_lt C 1 (Δ.length + 1) 0 (by omega) hvC
    have hh' := by simpa [elimVStepType_shift] using hh.wk hW Δ e
    simpa [mlType_shift_subst0 C 1 Δ.length v] using
      MLDerivable.elim_V hv hvC' (hC.wk hW (.iterSet :: Δ) (e₁ e)) hh' (hw.wk hW Δ e)
  | _, _, _, .intro_ct hct hf, Δ, e => by
    have hf' := by simpa [mlType_nonDepPi_shift] using hf.wk hW Δ e
    simpa [ctTypeFor_shift] using MLDerivable.intro_ct hct hf'
end

/-- Arbitrary-position 1-step context weakening for `MLCtxWellFormed`, inserting a well-formed
type `W` between `Δ` and `Γ₀` via `shiftCtx`. -/
theorem MLCtxWellFormed.weaken {F : MLFeatureFlags} {Γ₀ : List MLType} {W : MLType}
    (hW : IsWeakeningType F Γ₀ W) (Δ : List MLType) (h : MLCtxWellFormed F (Δ ++ Γ₀)) :
    MLCtxWellFormed F (shiftCtx Δ W Γ₀) :=
  h.wk hW Δ rfl

/-- Arbitrary-position 1-step context weakening for `MLTypeWellFormed`, inserting a well-formed
type `W` between `Δ` and `Γ₀` and shifting `A` at cutoff `Δ.length`. -/
theorem MLTypeWellFormed.weaken {F : MLFeatureFlags} {Γ₀ : List MLType} {W : MLType}
    (hW : IsWeakeningType F Γ₀ W) (Δ : List MLType) {A : MLType}
    (h : MLTypeWellFormed F (Δ ++ Γ₀) A) :
    MLTypeWellFormed F (shiftCtx Δ W Γ₀) (A.shift 1 Δ.length) :=
  h.wk hW Δ rfl

/-- Arbitrary-position 1-step context weakening for `MLDefEqType`, inserting a well-formed type `W`
between `Δ` and `Γ₀` and shifting both types at cutoff `Δ.length`. -/
theorem MLDefEqType.weaken {F : MLFeatureFlags} {Γ₀ : List MLType} {W : MLType}
    (hW : MLTypeWellFormed F Γ₀ W) (Δ : List MLType) {A B : MLType}
    (h : MLDefEqType F (Δ ++ Γ₀) A B) :
    MLDefEqType F (shiftCtx Δ W Γ₀) (A.shift 1 Δ.length) (B.shift 1 Δ.length) :=
  h.wk hW Δ rfl

/-- Arbitrary-position 1-step context weakening for `MLDefEqTerm`, inserting a well-formed type `W`
between `Δ` and `Γ₀` and shifting both terms and their type at cutoff `Δ.length`. -/
theorem MLDefEqTerm.weaken {F : MLFeatureFlags} {Γ₀ : List MLType} {W : MLType}
    (hW : MLTypeWellFormed F Γ₀ W) (Δ : List MLType) {t₁ t₂ : MLTerm} {A : MLType}
    (h : MLDefEqTerm F (Δ ++ Γ₀) t₁ t₂ A) :
    MLDefEqTerm F (shiftCtx Δ W Γ₀) (t₁.shift 1 Δ.length) (t₂.shift 1 Δ.length)
      (A.shift 1 Δ.length) :=
  h.wk hW Δ rfl

/-- Arbitrary-position 1-step context weakening for `MLDerivable`, inserting a well-formed type `W`
between `Δ` and `Γ₀` and shifting the term and type at cutoff `Δ.length`. -/
theorem MLDerivable.weaken {F : MLFeatureFlags} {Γ₀ : List MLType} {W : MLType}
    (hW : MLTypeWellFormed F Γ₀ W) (Δ : List MLType) {t : MLTerm} {A : MLType}
    (h : MLDerivable F (Δ ++ Γ₀) t A) :
    MLDerivable F (shiftCtx Δ W Γ₀) (t.shift 1 Δ.length) (A.shift 1 Δ.length) :=
  h.wk hW Δ rfl

/-- Top-of-context 1-step weakening for `MLTypeWellFormed`. -/
theorem MLTypeWellFormed.weaken0 {F : MLFeatureFlags} {Γ : List MLType} {W A : MLType}
    (hW : IsWeakeningType F Γ W) (hA : MLTypeWellFormed F Γ A) :
    MLTypeWellFormed F (W :: Γ) (A.shift 1 0) :=
  hA.weaken hW []

/-- Top-of-context 1-step weakening for `MLDefEqType`. -/
theorem MLDefEqType.weaken0 {F : MLFeatureFlags} {Γ : List MLType} {W A B : MLType}
    (hW : MLTypeWellFormed F Γ W) (h : MLDefEqType F Γ A B) :
    MLDefEqType F (W :: Γ) (A.shift 1 0) (B.shift 1 0) :=
  h.weaken hW []

/-- Top-of-context 1-step weakening for `MLDefEqTerm`. -/
theorem MLDefEqTerm.weaken0 {F : MLFeatureFlags} {Γ : List MLType} {W A : MLType} {t₁ t₂ : MLTerm}
    (hW : MLTypeWellFormed F Γ W) (h : MLDefEqTerm F Γ t₁ t₂ A) :
    MLDefEqTerm F (W :: Γ) (t₁.shift 1 0) (t₂.shift 1 0) (A.shift 1 0) :=
  h.weaken hW []

/-- Top-of-context 1-step weakening for `MLDerivable`. -/
theorem MLDerivable.weaken0 {F : MLFeatureFlags} {Γ : List MLType} {W A : MLType} {t : MLTerm}
    (hW : MLTypeWellFormed F Γ W) (ht : MLDerivable F Γ t A) :
    MLDerivable F (W :: Γ) (t.shift 1 0) (A.shift 1 0) :=
  ht.weaken hW []

/-- Non-dependent function elimination without manual `.subst0` rewriting. -/
theorem MLDerivable.elim_nonDepPi {F : MLFeatureFlags} {Γ : List MLType} {P Q : MLType}
    {f a : MLTerm} (hf : MLDerivable F Γ f (nonDepPi P Q)) (ha : MLDerivable F Γ a P) :
    MLDerivable F Γ (.app f a) Q := by
  have h := MLDerivable.elim_pi (Or.inr (mlType_noVarUnderLam_shift1_zero Q)) hf ha
  rwa [mlType_shift1_subst0] at h

/-- Non-dependent pair introduction without manual `.subst0` rewriting. -/
theorem MLDerivable.intro_nonDepSigma {F : MLFeatureFlags} {Γ : List MLType} {P Q : MLType}
    {a b : MLTerm} (hP : MLTypeWellFormed F Γ P) (hQ : MLTypeWellFormed F Γ Q)
    (ha : MLDerivable F Γ a P) (hb : MLDerivable F Γ b Q) :
    MLDerivable F Γ (.pair a b) (nonDepSigma P Q) := by
  refine MLDerivable.intro_sigma (Or.inr (mlType_noVarUnderLam_shift1_zero Q))
    (hQ.weaken0 hP) ha ?_
  rwa [mlType_shift1_subst0]

/-- Non-dependent second projection without manual `.subst0` rewriting. -/
theorem MLDerivable.elim_nonDepSigma_snd {F : MLFeatureFlags} {Γ : List MLType} {P Q : MLType}
    {p : MLTerm} (hp : MLDerivable F Γ p (nonDepSigma P Q)) :
    MLDerivable F Γ (.snd p) Q := by
  have h := MLDerivable.elim_sigma_snd (mlType_noVarUnderLam_shift1_zero Q) hp
  rwa [mlType_shift1_subst0] at h

/-- Weakens a closed-term derivation from `[]` to any well-formed context `Γ`. -/
theorem MLDerivable.weakenClosed {F : MLFeatureFlags} {t : MLTerm} {A : MLType}
    (ht : MLDerivable F [] t A) (ht_cl : ∀ d c : ℕ, t.shift d c = t)
    (hA_cl : ∀ d c : ℕ, A.shift d c = A) :
    ∀ {Γ : List MLType}, MLCtxWellFormed F Γ → MLDerivable F Γ t A
  | [], _ => ht
  | _ :: _, .cons hΓ hW => by
    simpa [ht_cl 1 0, hA_cl 1 0] using (MLDerivable.weakenClosed ht ht_cl hA_cl hΓ).weaken0 hW

/- Non-degenerate standard-Lean-axiom witness for `MLFeatureFlags.mls` and
`MLFeatureFlags.mlsStar`: both theories prove the $\Pi^0_1$ pairing-projection and primitive
recursion identities $\forall n,\; \pi_1(\langle 0, n \rangle) = 0$ and
$\forall n,\; \mathrm{prec}(0, \mathrm{id})(\langle n, 0 \rangle) = 0$, and `MLFeatureFlags.mls`
forms and inhabits a superuniverse $W$-type code `uW` inside `codeSuperUniv`. -/
example :
    MLFeatureFlags.mlsStar.toPi01Theory.ProvesPi01 (.comp .fst (.pair .zero .id)) ∧
    MLFeatureFlags.mlsStar.toPi01Theory.ProvesPi01 (.comp (.prec .zero .id) (.pair .id .zero)) ∧
    (∃ c w : MLTerm,
      MLDerivable .mls [] c (.el (.codeSuperUniv .codeNat (.lam .codeNat))) ∧
      MLDerivable .mls [] w (.el (.subInj c))) := by
  let su : MLTerm := .codeSuperUniv .codeNat (.lam .codeNat)
  let fam : MLTerm := .lam .uEmpty
  let b' : MLTerm := .lam (.subInj (.app (fam.shift 1 0) (.var 0)))
  have ha : MLDerivable .mls [] .codeNat .univ := .form_codeNat .nil
  have hb : MLDerivable .mls [] (.lam .codeNat) (nonDepPi (.el .codeNat) .univ) :=
    .intro_pi (.el ha) (.form_codeNat (.cons .nil (.el ha)))
  have hc : MLDerivable .mls [] .uNat (.el su) := .intro_uNat rfl ha hb
  have hsubNat : MLDerivable .mls [] (.subInj .uNat) .univ := .elim_subInj rfl ha hb hc
  have hgOf : ∀ {Γ : List MLType}, MLCtxWellFormed .mls Γ →
      MLDerivable .mls Γ fam (nonDepPi (.el (.subInj .uNat)) (.el su)) := fun {Γ} hΓ ↦ by
    have ha' : MLDerivable .mls Γ .codeNat .univ := .form_codeNat hΓ
    have hb' : MLDerivable .mls Γ (.lam .codeNat) (nonDepPi (.el .codeNat) .univ) :=
      .intro_pi (.el ha') (.form_codeNat (.cons hΓ (.el ha')))
    have hc' : MLDerivable .mls Γ .uNat (.el su) := .intro_uNat rfl ha' hb'
    have hsub' : MLTypeWellFormed .mls Γ (.el (.subInj .uNat)) :=
      .el (.elim_subInj rfl ha' hb' hc')
    have hctx' : MLCtxWellFormed .mls (.el (.subInj .uNat) :: Γ) := .cons hΓ hsub'
    have ha'' : MLDerivable .mls (.el (.subInj .uNat) :: Γ) .codeNat .univ := .form_codeNat hctx'
    have hb'' : MLDerivable .mls (.el (.subInj .uNat) :: Γ) (.lam .codeNat)
        (nonDepPi (.el .codeNat) .univ) :=
      .intro_pi (.el ha'') (.form_codeNat (.cons hctx' (.el ha'')))
    exact .intro_pi hsub' (.intro_uEmpty rfl ha'' hb'')
  have hg := hgOf .nil
  have hbfamOf : ∀ {Γ : List MLType}, MLCtxWellFormed .mls Γ →
      MLDerivable .mls Γ b' (nonDepPi (.el (.subInj .uNat)) .univ) := fun {Γ} hΓ ↦ by
    have ha' : MLDerivable .mls Γ .codeNat .univ := .form_codeNat hΓ
    have hb' : MLDerivable .mls Γ (.lam .codeNat) (nonDepPi (.el .codeNat) .univ) :=
      .intro_pi (.el ha') (.form_codeNat (.cons hΓ (.el ha')))
    have hc' : MLDerivable .mls Γ .uNat (.el su) := .intro_uNat rfl ha' hb'
    have hsub' : MLTypeWellFormed .mls Γ (.el (.subInj .uNat)) :=
      .el (.elim_subInj rfl ha' hb' hc')
    have hctx' : MLCtxWellFormed .mls (.el (.subInj .uNat) :: Γ) := .cons hΓ hsub'
    have ha'' : MLDerivable .mls (.el (.subInj .uNat) :: Γ) .codeNat .univ := .form_codeNat hctx'
    have hb'' : MLDerivable .mls (.el (.subInj .uNat) :: Γ) (.lam .codeNat)
        (nonDepPi (.el .codeNat) .univ) :=
      .intro_pi (.el ha'') (.form_codeNat (.cons hctx' (.el ha'')))
    have hg' := hgOf hctx'
    have hv0 : MLDerivable .mls (.el (.subInj .uNat) :: Γ) (.var 0) (.el (.subInj .uNat)) :=
      .var (i := 0) (A := .el (.subInj .uNat)) hctx' rfl
    exact .intro_pi hsub' (.elim_subInj rfl ha'' hb'' (.elim_pi (Or.inl rfl) hg' hv0))
  have hbfam := hbfamOf .nil
  have hz : MLDerivable .mls [] .zero (.el (.subInj .uNat)) :=
    .conv (.intro_zero .nil) (.symm (.el_subInj_uNat rfl .nil))
  have hdomWf : MLTypeWellFormed .mls [] (.el (.app b' .zero)) :=
    .el (.elim_pi (Or.inl rfl) hbfam hz)
  have hctxDom : MLCtxWellFormed .mls [.el (.app b' .zero)] := .cons .nil hdomWf
  have haDom : MLDerivable .mls [.el (.app b' .zero)] .codeNat .univ := .form_codeNat hctxDom
  have hbDom : MLDerivable .mls [.el (.app b' .zero)] (.lam .codeNat)
      (nonDepPi (.el .codeNat) .univ) :=
    .intro_pi (.el haDom) (.form_codeNat (.cons hctxDom (.el haDom)))
  have hcDom : MLDerivable .mls [.el (.app b' .zero)] .uNat (.el su) :=
    .intro_uNat rfl haDom hbDom
  have hsubDom : MLTypeWellFormed .mls [.el (.app b' .zero)] (.el (.subInj .uNat)) :=
    .el (.elim_subInj rfl haDom hbDom hcDom)
  have hctxSubDom : MLCtxWellFormed .mls [.el (.subInj .uNat), .el (.app b' .zero)] :=
    .cons hctxDom hsubDom
  have haSubDom : MLDerivable .mls [.el (.subInj .uNat), .el (.app b' .zero)] .codeNat .univ :=
    .form_codeNat hctxSubDom
  have hbSubDom : MLDerivable .mls [.el (.subInj .uNat), .el (.app b' .zero)] (.lam .codeNat)
      (nonDepPi (.el .codeNat) .univ) :=
    .intro_pi (.el haSubDom) (.form_codeNat (.cons hctxSubDom (.el haSubDom)))
  have hbfamBodyDom : MLDerivable .mls [.el (.subInj .uNat), .el (.app b' .zero)]
      (.subInj (.app (fam.shift 1 0) (.var 0))) .univ :=
    .elim_subInj rfl haSubDom hbSubDom (.elim_pi (Or.inl rfl) (hgOf hctxSubDom)
      (.var (i := 0) (A := .el (.subInj .uNat)) hctxSubDom rfl))
  have hzDom : MLDerivable .mls [.el (.app b' .zero)] .zero (.el (.subInj .uNat)) :=
    .conv (.intro_zero hctxDom) (.symm (.el_subInj_uNat rfl hctxDom))
  have hbeta1 : MLDefEqTerm .mls [.el (.app b' .zero)] (.app b' .zero)
      (.subInj (.app fam .zero)) .univ :=
    .beta_pi (Or.inl rfl) hsubDom hbfamBodyDom hzDom
  have hbeta2 : MLDefEqTerm .mls [.el (.app b' .zero)] (.app fam .zero) .uEmpty (.el su) :=
    .beta_pi (Or.inl rfl) hsubDom (.intro_uEmpty rfl haSubDom hbSubDom) hzDom
  have heqEmpty : MLDefEqType .mls [.el (.app b' .zero)] (.el (.app b' .zero)) .empty :=
    .trans (.el_congr (.trans hbeta1 (.subInj_congr rfl haDom hbDom hbeta2)))
      (.el_subInj_uEmpty rfl hctxDom)
  have hv0Dom : MLDerivable .mls [.el (.app b' .zero)] (.var 0) .empty :=
    .conv (.var (i := 0) (A := .el (.app b' .zero)) hctxDom rfl) heqEmpty
  have hcodeWDom : MLTypeWellFormed .mls [.el (.app b' .zero)] (.el (.codeW (.subInj .uNat) b')) :=
    .el (.form_codeW rfl (.elim_subInj rfl haDom hbDom hcDom) (hbfamOf hctxDom))
  have hf : MLDerivable .mls [] (.lam (.abort (.var 0)))
      (nonDepPi (.el (.app b' .zero)) (.el (.codeW (.subInj .uNat) b'))) :=
    .intro_pi hdomWf (.elim_empty hv0Dom hcodeWDom)
  have hwW : MLDerivable .mls [] (.wSup .zero (.lam (.abort (.var 0))))
      (.el (.codeW (.subInj .uNat) b')) :=
    .intro_W rfl hsubNat hbfam hz hf
  exact ⟨mlProves_pi01_fst_pair_zero .mlsStar, mlProves_pi01_prec_zero_id .mlsStar,
    .uW .uNat fam, .wSup .zero (.lam (.abort (.var 0))),
    .intro_uW rfl ha hb hc hg, .conv hwW (.symm (.el_subInj_uW rfl ha hb hc hg))⟩

end PaperLib.ConstructiveStrength
