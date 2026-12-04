module

public import PaperLib.ModelTheory.SequentialTheory.FactFDepth

import TauCeti.ModelTheory.Semantics

/-!
# Definable Cut and Bounded Evaluation Table for First-Order Terms

This module constructs an arithmetic definable cut `seqCutTerm` and a ternary term-evaluation
formula `seqTermValF` (`![t, env, v]`) over any sequential theory `T` in a finite computable
language `L` (`[Finite L.Symbols] [ComputableLanguage L]`) interpreting `paMinusTheory`.

## Main declarations

- `FirstOrder.Language.encode_inr_fin`: Gödel encoding `2 * j.1 + 1` of `Sum.inr j`.
- `FirstOrder.Language.varOddCodeF`, `FirstOrder.Language.varOddCodeF_def`,
  `FirstOrder.Language.realize_varOddCodeF_iff`, `FirstOrder.Language.realize_varOddCodeF_nat`:
  arithmetic formula recognizing odd variable codes `varCode (2 * v + 1)`.
- `FirstOrder.Language.seqTermValF`: ternary formula evaluating term code `t` under environment
  `env` to ambient element `v` using finite evaluation tables via `extSeqFormula`.
- `FirstOrder.Language.seqCutTerm`, `FirstOrder.Language.isDefinableCut_seqCutTerm`,
  `FirstOrder.Language.seqCutTerm_realize_of_proj_eq`: `T`-provable definable cut of `I` on which
  `seqTermValF` is `I`-extensional, total, uniquely functional in `M`, satisfies the Tarskian
  recursion clauses for variables and function symbols, and agrees with `Term.realize` on every
  standard term `t : L.Term (Empty ⊕ Fin k)`.
- `FirstOrder.Language.varOddCodeF_nat_witness`, `FirstOrder.Language.seqCutTerm_nat_witness`,
  `FirstOrder.Language.seqTermValF_nat_witness`: `[Nontrivial]` positive and negative witnesses
  on `ℕ`.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder FirstOrder.Arithmetic BoundedFormula

section TermCut

universe u v w w'

/-- Encoded index of a bounded variable `Sum.inr j : Empty ⊕ Fin k`. -/
lemma encode_inr_fin {k : ℕ} (j : Fin k) :
    Encodable.encode (Sum.inr j : Empty ⊕ Fin k) = 2 * j.1 + 1 := rfl

private noncomputable def funcFinEquiv (L : Language.{0, 0}) [Finite L.Symbols] :
    (Σ n, L.Functions n) ≃ Fin (Nat.card (Σ n, L.Functions n)) := by
  classical
  have _ : Finite (Σ n, L.Functions n) :=
    Finite.of_injective (Sum.inl : (Σ n, L.Functions n) → L.Symbols) Sum.inl_injective
  let _ := Fintype.ofFinite (Σ n, L.Functions n)
  exact (Fintype.equivFin (Σ n, L.Functions n)).trans (finCongr Fintype.card_eq_nat_card)

/-- Arithmetic formula asserting `c = varCode (2 * v + 1)` (`![v, c]`). -/
def varOddCodeF : Language.arithmetic.BoundedFormula Empty 2 :=
  pairFormula.substBound ![0, (&0 + &0) + 1, &1]

/-- Definitional unfolding of `varOddCodeF`. -/
theorem varOddCodeF_def :
    varOddCodeF = pairFormula.substBound ![0, (&0 + &0) + 1, &1] := rfl

/-- Semantic characterization of `varOddCodeF`. -/
theorem realize_varOddCodeF_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (v c : M) :
    varOddCodeF.Realize Empty.elim ![v, c] ↔
      pairFormula.Realize Empty.elim ![0, v + v + 1, c] := by
  rw [varOddCodeF_def, realize_substBound]
  refine iff_of_eq (congrArg (pairFormula.Realize Empty.elim) ?_)
  ext j; fin_cases j <;> simp

/-- Over `ℕ`, `varOddCodeF` characterizes odd variable codes `varCode (2 * v + 1)`. -/
@[simp]
theorem realize_varOddCodeF_nat (v c : ℕ) :
    varOddCodeF.Realize Empty.elim ![v, c] ↔ c = varCode (2 * v + 1) := by
  rw [realize_varOddCodeF_iff, realize_pairFormula_iff, eq_comm]
  have h2v : v + v + 1 = 2 * v + 1 := by omega
  rw [h2v]
  rfl

private lemma varOddCodeF_to_varCodeF {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] {v c : M} (h : varOddCodeF.Realize Empty.elim ![v, c]) :
    varCodeF.Realize Empty.elim ![v + v + 1, c] :=
  (realize_varCodeF_iff (v + v + 1) c).mpr ((realize_varOddCodeF_iff v c).mp h)

private lemma varOddCodeF_inj_of_paMinus {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ paMinusTheory] {v₁ v₂ c : M}
    (h₁ : varOddCodeF.Realize Empty.elim ![v₁, c])
    (h₂ : varOddCodeF.Realize Empty.elim ![v₂, c]) : v₁ = v₂ := by
  rw [realize_varOddCodeF_iff] at h₁ h₂
  exact two_mul_add_one_inj_paMinus (pairFormula_inj_of_paMinus h₁ h₂).2

private lemma varOddCodeF_ne_zero_of_paMinus {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ paMinusTheory] {v c : M}
    (h : varOddCodeF.Realize Empty.elim ![v, c]) : c ≠ 0 := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have hle := (pairFormula_le_of_paMinus ((realize_varOddCodeF_iff v c).mp h)).2.1
  have hpos : (0 : M) < v + v + 1 := add_pos_of_nonneg_of_pos zero_le zero_lt_one
  exact ne_of_gt (lt_of_lt_of_le hpos hle)

private lemma varOddCodeF_ne_funcCode_of_paMinus {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ paMinusTheory] {v n f args c : M}
    (h₁ : varOddCodeF.Realize Empty.elim ![v, c])
    (h₂ : funcCodeF.Realize Empty.elim ![n, f, args, c]) : False :=
  varCode_ne_funcCode_of_paMinus (varOddCodeF_to_varCodeF h₁) h₂

private lemma varOddCodeF_natCast_paMinus {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ paMinusTheory] (j : ℕ) :
    varOddCodeF.Realize Empty.elim ![(j : M), ((varCode (2 * j + 1) : ℕ) : M)] := by
  rw [realize_varOddCodeF_iff, Language.varCode_def]
  have h2j : (j : M) + (j : M) + 1 = ((2 * j + 1 : ℕ) : M) := by push_cast; ring
  rw [h2j]
  simpa only [Nat.cast_zero] using pairFormula_natCast_paMinus (M := M) 0 (2 * j + 1)

private def transListCode {L : Language.{u, v}}
    (I : L.SyntacticInterpretation Language.arithmetic) (n : ℕ) {k : ℕ}
    (i₀ : Fin k) (is : Fin n → Fin k) : L.BoundedFormula Empty k :=
  (I.translateFormula false (listCodeFormula n)).substBound
    (Fin.cons (α := fun _ ↦ L.Term (Empty ⊕ Fin k)) &i₀ fun i ↦ &(is i))

private lemma realize_transListCode_iff {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [Language.arithmetic.Structure N]
    {I : L.SyntacticInterpretation Language.arithmetic} {π : M → N} (hI : I.Interprets M N π)
    {n k : ℕ} {i₀ : Fin k} {is : Fin n → Fin k} {xs : Fin k → M}
    (hi₀ : xs i₀ ∈ I.domSet M) (his : ∀ i : Fin n, xs (is i) ∈ I.domSet M) :
    (transListCode I n i₀ is).Realize Empty.elim xs ↔
      (listCodeFormula n).Realize Empty.elim
        (Fin.cons (π (xs i₀)) fun i ↦ π (xs (is i))) := by
  rw [transListCode, realize_substBound]
  have hterm : (fun j : Fin (n + 1) ↦ Term.realize (Sum.elim Empty.elim xs)
      (Fin.cons (α := fun _ ↦ L.Term (Empty ⊕ Fin k)) &i₀ (fun i ↦ &(is i)) j)) =
      Fin.cons (xs i₀) (fun i ↦ xs (is i)) := by
    ext j; refine Fin.cases rfl (fun _ ↦ rfl) j
  rw [hterm, I.realize_translateFormula_iff hI (listCodeFormula n) false (v := Empty.elim)
      (fun e ↦ e.elim) (fun j ↦ Fin.cases hi₀ his j),
    Subsingleton.elim (π ∘ Empty.elim) Empty.elim]
  refine iff_of_eq (congrArg ((listCodeFormula n).Realize Empty.elim) ?_)
  ext j; refine Fin.cases rfl (fun _ ↦ rfl) j

private def hasVarOddF {L : Language.{u, v}}
    (I : L.SyntacticInterpretation Language.arithmetic) : L.BoundedFormula Empty 1 :=
  ∃' (domTerm I 1 ⊓ transArith2 I varOddCodeF 1 0)

private lemma realize_hasVarOddF_iff {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic}
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (hI : I.Interprets M N π) {c : M} (hc : c ∈ I.domSet M) :
    (hasVarOddF I).Realize Empty.elim ![c] ↔
      ∃ v : N, varOddCodeF.Realize Empty.elim ![v, π c] := by
  rw [hasVarOddF]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_domTerm_iff]
  constructor
  · rintro ⟨v, hv, hvar⟩
    rw [realize_transArith2_iff hI varOddCodeF 1 0 hv hc] at hvar
    exact ⟨π v, hvar⟩
  · rintro ⟨v, hvar⟩
    obtain ⟨vm, hvm, hπv⟩ := hI.surjOn_dom v
    refine ⟨vm, hvm, ?_⟩
    rw [realize_transArith2_iff hI varOddCodeF 1 0 hvm hc]
    simpa [hπv] using hvar

private lemma addCases_left_mk {α : Type*} {m n : ℕ} (f : Fin m → α) (g : Fin n → α)
    {k : ℕ} (hk : k < m + n) (hkm : k < m) :
    Fin.addCases (motive := fun _ ↦ α) f g ⟨k, hk⟩ = f ⟨k, hkm⟩ := by
  simp [Fin.addCases, hkm]

private lemma addCases_right_mk {α : Type*} {m n : ℕ} (f : Fin m → α) (g : Fin n → α)
    {k j : ℕ} (hk : k < m + n) (hj : j < n) (hkj : k = m + j) :
    Fin.addCases (motive := fun _ ↦ α) f g ⟨k, hk⟩ = g ⟨j, hj⟩ := by
  subst hkj; simp [Fin.addCases]

private lemma addCases_left_nat {α : Type*} {m n : ℕ} (f : Fin m → α) (g : Fin n → α)
    (k : ℕ) [NeZero (m + n)] (hk : k < m) :
    Fin.addCases (motive := fun _ ↦ α) f g (OfNat.ofNat k) = f ⟨k, hk⟩ := by
  have hk' : (OfNat.ofNat k : Fin (m + n)) = ⟨k, by omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (by omega))
  rw [hk']; simp [Fin.addCases, hk]

private lemma addCases_right_nat {α : Type*} {m n : ℕ} (f : Fin m → α) (g : Fin n → α)
    (k j : ℕ) [NeZero (m + n)] (hj : j < n) (hk : k = m + j) :
    Fin.addCases (motive := fun _ ↦ α) f g (OfNat.ofNat k) = g ⟨j, hj⟩ := by
  have hk' : (OfNat.ofNat k : Fin (m + n)) = ⟨m + j, by omega⟩ := by
    ext
    change k % (m + n) = m + j
    rw [Nat.mod_eq_of_lt (by omega), hk]
  rw [hk']; simp [Fin.addCases]

private def funcBranchF {L : Language.{u, v}}
    (I : L.SyntacticInterpretation Language.arithmetic) (n fCode : ℕ) :
    L.BoundedFormula Empty 1 :=
  exsN (3 + n)
    (subst1 (I.numeralFormula n) &1 ⊓
      subst1 (I.numeralFormula fCode) &2 ⊓
      domTerm I 3 ⊓
      conjFin n (fun i ↦ domTerm I ⟨4 + i.1, by have := i.isLt; omega⟩) ⊓
      transArith4 I funcCodeF 1 2 3 0 ⊓
      transListCode I n 3 fun i ↦ ⟨4 + i.1, by have := i.isLt; omega⟩)

private lemma realize_funcBranchF_iff {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic}
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (hI : I.Interprets M N π) (n fCode : ℕ) {c : M} (hc : c ∈ I.domSet M) :
    (funcBranchF I n fCode).Realize Empty.elim ![c] ↔
      ∃ (args : N) (a : Fin n → N),
        funcCodeF.Realize Empty.elim ![evalNumeral N n, evalNumeral N fCode, args, π c] ∧
        (listCodeFormula n).Realize Empty.elim (Fin.cons args a) := by
  rw [funcBranchF, realize_exsN_iff]
  simp only [BoundedFormula.realize_inf, realize_subst1_iff, realize_domTerm_iff,
    realize_conjFin_iff, Function.comp_apply, Term.realize_var, Sum.elim_inr]
  have addCase0 : ∀ ys : Fin (3 + n) → M,
      Fin.addCases (motive := fun _ ↦ M) ![c] ys 0 = c := fun _ ↦ rfl
  have addCase1 : ∀ ys : Fin (3 + n) → M,
      Fin.addCases (motive := fun _ ↦ M) ![c] ys 1 = ys 0 := fun ys ↦
    (addCases_right_nat ![c] ys 1 0 (by omega) rfl).trans
      (congrArg ys (Fin.ext (Nat.mod_eq_of_lt (by omega : 0 < 3 + n)).symm))
  have addCase2 : ∀ ys : Fin (3 + n) → M,
      Fin.addCases (motive := fun _ ↦ M) ![c] ys 2 = ys ⟨1, by omega⟩ := fun ys ↦
    addCases_right_nat ![c] ys 2 1 (by omega) rfl
  have addCase3 : ∀ ys : Fin (3 + n) → M,
      Fin.addCases (motive := fun _ ↦ M) ![c] ys 3 = ys ⟨2, by omega⟩ := fun ys ↦
    addCases_right_nat ![c] ys 3 2 (by omega) rfl
  have addCase4 : ∀ (ys : Fin (3 + n) → M) (i : Fin n),
      Fin.addCases (motive := fun _ ↦ M) ![c] ys ⟨4 + i.1, by have := i.isLt; omega⟩ =
        ys ⟨3 + i.1, by have := i.isLt; omega⟩ := fun ys i ↦
    addCases_right_mk ![c] ys (by have := i.isLt; omega) (by have := i.isLt; omega) (by omega)
  constructor
  · rintro ⟨ys, ⟨⟨⟨⟨⟨hn_num, hf_num⟩, hargs⟩, ha⟩, hfunc⟩, hlist⟩⟩
    rw [addCase1, I.realize_numeralFormula_iff hI n] at hn_num
    rw [addCase2, I.realize_numeralFormula_iff hI fCode] at hf_num
    rw [addCase3] at hargs
    have ha' : ∀ i : Fin n,
        ys ⟨3 + i.1, by have := i.isLt; omega⟩ ∈ I.domSet M := fun i ↦ by
      simpa only [addCase4] using ha i
    have hc' : Fin.addCases (motive := fun _ ↦ M) ![c] ys 0 ∈ I.domSet M := by
      simpa only [addCase0] using hc
    have hf' : Fin.addCases (motive := fun _ ↦ M) ![c] ys 2 ∈ I.domSet M := by
      rw [addCase2]; exact hf_num.1
    have hn' : Fin.addCases (motive := fun _ ↦ M) ![c] ys 1 ∈ I.domSet M := by
      rw [addCase1]; exact hn_num.1
    have hargs' : Fin.addCases (motive := fun _ ↦ M) ![c] ys 3 ∈ I.domSet M := by
      rw [addCase3]; exact hargs
    rw [realize_transArith4_iff hI funcCodeF 1 2 3 0 hn' hf' hargs' hc'] at hfunc
    rw [realize_transListCode_iff hI hargs' (fun i ↦ by simpa [addCase4] using ha' i)] at hlist
    refine ⟨π (ys ⟨2, by omega⟩),
      fun i ↦ π (ys ⟨3 + i.1, by have := i.isLt; omega⟩), ?_, ?_⟩
    · simpa only [addCase0, addCase1, addCase2, addCase3, hn_num.2, hf_num.2] using hfunc
    · simpa only [addCase3, addCase4] using hlist
  · rintro ⟨args, a, hfunc, hlist⟩
    obtain ⟨nm, hnm, hπn⟩ := hI.surjOn_dom (evalNumeral N n)
    obtain ⟨fm, hfm, hπf⟩ := hI.surjOn_dom (evalNumeral N fCode)
    obtain ⟨argsm, hargsm, hπargs⟩ := hI.surjOn_dom args
    choose am ham hπam using fun i : Fin n ↦ hI.surjOn_dom (a i)
    let ys : Fin (3 + n) → M := Fin.addCases (motive := fun _ ↦ M) ![nm, fm, argsm] am
    have hy0 : ys 0 = nm := rfl
    have hy1 : ys ⟨1, by omega⟩ = fm := rfl
    have hy2 : ys ⟨2, by omega⟩ = argsm := rfl
    have hy3 : ∀ i : Fin n, ys ⟨3 + i.1, by have := i.isLt; omega⟩ = am i := fun i ↦
      addCases_right_mk ![nm, fm, argsm] am (by have := i.isLt; omega) i.isLt rfl
    refine ⟨ys, ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
    · rw [addCase1, hy0, I.realize_numeralFormula_iff hI n]; exact ⟨hnm, hπn⟩
    · rw [addCase2, hy1, I.realize_numeralFormula_iff hI fCode]; exact ⟨hfm, hπf⟩
    · rw [addCase3, hy2]; exact hargsm
    · intro i; rw [addCase4, hy3]; exact ham i
    · rw [realize_transArith4_iff hI funcCodeF 1 2 3 0 (by simpa [addCase1, hy0] using hnm)
        (by simpa [addCase2, hy1] using hfm) (by simpa [addCase3, hy2] using hargsm)
        (by simpa [addCase0] using hc)]
      simpa only [addCase0, addCase1, addCase2, addCase3, hy0, hy1, hy2, hπn, hπf, hπargs]
        using hfunc
    · rw [realize_transListCode_iff hI (by simpa [addCase3, hy2] using hargsm)
        (fun i ↦ by simpa [addCase4, hy3] using ham i)]
      simpa only [addCase3, addCase4, hy2, hy3, hπargs, hπam] using hlist

private noncomputable def hasFuncCodeF (L : Language.{0, 0}) [Finite L.Symbols]
    [ComputableLanguage L] (I : L.SyntacticInterpretation Language.arithmetic) :
    L.BoundedFormula Empty 1 :=
  disjFin (Nat.card (Σ n, L.Functions n)) fun idx ↦
    let p := (funcFinEquiv L).symm idx
    funcBranchF I p.1 (ComputableLanguage.encodeFunc p.2)

private lemma realize_hasFuncCodeF_iff {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {I : L.SyntacticInterpretation Language.arithmetic}
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (hI : I.Interprets M N π) {c : M} (hc : c ∈ I.domSet M) :
    (hasFuncCodeF L I).Realize Empty.elim ![c] ↔
      ∃ (n : ℕ) (f : L.Functions n) (args : N) (a : Fin n → N),
        funcCodeF.Realize Empty.elim
          ![evalNumeral N n, evalNumeral N (ComputableLanguage.encodeFunc f), args, π c] ∧
        (listCodeFormula n).Realize Empty.elim (Fin.cons args a) := by
  rw [hasFuncCodeF, realize_disjFin_iff]
  constructor
  · rintro ⟨idx, hidx⟩
    obtain ⟨args, a, hfunc, hlist⟩ := (realize_funcBranchF_iff hI _ _ hc).mp hidx
    exact ⟨((funcFinEquiv L).symm idx).1, ((funcFinEquiv L).symm idx).2, args, a, hfunc, hlist⟩
  · rintro ⟨n, f, args, a, hfunc, hlist⟩
    refine ⟨funcFinEquiv L ⟨n, f⟩, ?_⟩
    have hsym := (funcFinEquiv L).symm_apply_apply ⟨n, f⟩
    dsimp only; rw [hsym]
    exact (realize_funcBranchF_iff hI n (ComputableLanguage.encodeFunc f) hc).mpr
      ⟨args, a, hfunc, hlist⟩

private def hasUniqueEnvAtF {L : Language.{u, v}}
    (I : L.SyntacticInterpretation Language.arithmetic) (β : L.BoundedFormula Empty 3) :
    L.BoundedFormula Empty 2 :=
  ∃' (subst3 (extSeqFormula I β) &2 &0 &1 ⊓
    ∀' (subst3 (extSeqFormula I β) &3 &0 &1 ⟹ (&3 =' &2)))

private lemma realize_hasUniqueEnvAtF_iff {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} [L.Structure M] (v env : M) :
    (hasUniqueEnvAtF I β).Realize Empty.elim ![v, env] ↔
      ∃! x : M, (extSeqFormula I β).Realize Empty.elim ![x, v, env] := by
  rw [hasUniqueEnvAtF]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_subst3_iff,
    Function.comp_apply, Term.realize_var, Sum.elim_inr]
  refine exists_congr fun x ↦ and_congr Iff.rfl (forall_congr' fun x' ↦ ?_)
  simp [Fin.snoc]

private def termFuncBranchCond {L : Language.{0, 0}} [ComputableLanguage L]
    (I : L.SyntacticInterpretation Language.arithmetic) (β : L.BoundedFormula Empty 3)
    (n : ℕ) (f : L.Functions n) : L.BoundedFormula Empty 4 :=
  subst1 (funcBranchF I n (ComputableLanguage.encodeFunc f)) &0 ⟹
    exsN (3 + n + n)
      (subst1 (I.numeralFormula n) &4 ⊓
        subst1 (I.numeralFormula (ComputableLanguage.encodeFunc f)) &5 ⊓
        domTerm I 6 ⊓
        conjFin n (fun i ↦ domTerm I ⟨7 + i.1, by have := i.isLt; omega⟩) ⊓
        transArith4 I funcCodeF 4 5 6 0 ⊓
        transListCode I n 6 (fun i ↦ ⟨7 + i.1, by have := i.isLt; omega⟩) ⊓
        conjFin n (fun i ↦ subst3 (extSeqFormula I β)
          &(⟨7 + n + i.1, by have := i.isLt; omega⟩)
          &(⟨7 + i.1, by have := i.isLt; omega⟩) &2) ⊓
        ((&3 : L.Term (Empty ⊕ Fin (4 + (3 + n + n)))) ='
          Term.func f fun i ↦ &(⟨7 + n + i.1, by have := i.isLt; omega⟩)))

private noncomputable def termCellCond (L : Language.{0, 0}) [Finite L.Symbols]
    [ComputableLanguage L] (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) : L.BoundedFormula Empty 4 :=
  let varCase :=
    subst1 (hasVarOddF I) &0 ⟹
      ∃' (domTerm I 4 ⊓ transArith2 I varOddCodeF 4 0 ⊓
        ((subst2 (hasUniqueEnvAtF I β) &4 &1 ⊓ subst3 (extSeqFormula I β) &3 &4 &1) ⊔
         (∼(subst2 (hasUniqueEnvAtF I β) &4 &1) ⊓ (&3 =' &1))))
  let funcCase :=
    conjFin (Nat.card (Σ n, L.Functions n)) fun idx ↦
      let p := (funcFinEquiv L).symm idx
      termFuncBranchCond I β p.1 p.2
  let otherCase :=
    (∼(subst1 (hasVarOddF I) &0) ⊓ ∼(subst1 (hasFuncCodeF L I) &0)) ⟹ (&3 =' &1)
  varCase ⊓ funcCase ⊓ otherCase

private def TermCellProp (L : Language.{0, 0}) [ComputableLanguage L]
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M N : Type*} [L.Structure M] [Language.arithmetic.Structure N] (π : M → N)
    (c env w val : M) : Prop :=
  ((∃ v : N, varOddCodeF.Realize Empty.elim ![v, π c]) →
    ∃ v : M, v ∈ I.domSet M ∧ varOddCodeF.Realize Empty.elim ![π v, π c] ∧
      (((∃! x : M, (extSeqFormula I β).Realize Empty.elim ![x, v, env]) ∧
          (extSeqFormula I β).Realize Empty.elim ![val, v, env]) ∨
        (¬ (∃! x : M, (extSeqFormula I β).Realize Empty.elim ![x, v, env]) ∧ val = env))) ∧
  (∀ (n : ℕ) (f : L.Functions n),
    (∃ args : N, ∃ a : Fin n → N,
      funcCodeF.Realize Empty.elim
        ![evalNumeral N n, evalNumeral N (ComputableLanguage.encodeFunc f), args, π c] ∧
      (listCodeFormula n).Realize Empty.elim (Fin.cons args a)) →
    ∃ (args : M) (a : Fin n → M) (y : Fin n → M),
      args ∈ I.domSet M ∧ (∀ i, a i ∈ I.domSet M) ∧
      funcCodeF.Realize Empty.elim
        ![evalNumeral N n, evalNumeral N (ComputableLanguage.encodeFunc f), π args, π c] ∧
      (listCodeFormula n).Realize Empty.elim (Fin.cons (π args) (fun i ↦ π (a i))) ∧
      (∀ i, (extSeqFormula I β).Realize Empty.elim ![y i, a i, w]) ∧
      val = Structure.funMap f y) ∧
  ((¬ (∃ v : N, varOddCodeF.Realize Empty.elim ![v, π c]) ∧
    ¬ (∃ (n : ℕ) (f : L.Functions n) (args : N) (a : Fin n → N),
        funcCodeF.Realize Empty.elim
          ![evalNumeral N n, evalNumeral N (ComputableLanguage.encodeFunc f), args, π c] ∧
        (listCodeFormula n).Realize Empty.elim (Fin.cons args a))) →
    val = env)

private lemma realize_termFuncBranchCond_iff {L : Language.{0, 0}} [ComputableLanguage L]
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (hI : I.Interprets M N π) {c : M} (hc : c ∈ I.domSet M) (env w val : M)
    (n : ℕ) (f : L.Functions n) :
    (termFuncBranchCond I β n f).Realize Empty.elim ![c, env, w, val] ↔
      ((∃ args : N, ∃ a : Fin n → N,
        funcCodeF.Realize Empty.elim
          ![evalNumeral N n, evalNumeral N (ComputableLanguage.encodeFunc f), args, π c] ∧
        (listCodeFormula n).Realize Empty.elim (Fin.cons args a)) →
      ∃ (args : M) (a : Fin n → M) (y : Fin n → M),
        args ∈ I.domSet M ∧ (∀ i, a i ∈ I.domSet M) ∧
        funcCodeF.Realize Empty.elim
          ![evalNumeral N n, evalNumeral N (ComputableLanguage.encodeFunc f), π args, π c] ∧
        (listCodeFormula n).Realize Empty.elim (Fin.cons (π args) (fun i ↦ π (a i))) ∧
        (∀ i, (extSeqFormula I β).Realize Empty.elim ![y i, a i, w]) ∧
        val = Structure.funMap f y) := by
  rw [termFuncBranchCond]
  simp only [BoundedFormula.realize_imp, realize_subst1_iff, Function.comp_apply, Term.realize_var,
    Sum.elim_inr, Matrix.cons_val_zero, realize_funcBranchF_iff hI n _ hc]
  refine imp_congr_right fun _ ↦ ?_
  rw [realize_exsN_iff]
  simp only [BoundedFormula.realize_inf, realize_subst1_iff, realize_domTerm_iff,
    realize_conjFin_iff, realize_subst3_iff, BoundedFormula.realize_bdEqual, Term.realize_func,
    Term.realize_var, Sum.elim_inr]
  have addCase0 : ∀ ys : Fin (3 + n + n) → M,
      Fin.addCases (motive := fun _ ↦ M) ![c, env, w, val] ys 0 = c := fun _ ↦ rfl
  have addCase2 : ∀ ys : Fin (3 + n + n) → M,
      Fin.addCases (motive := fun _ ↦ M) ![c, env, w, val] ys 2 = w := fun ys ↦
    (addCases_left_nat ![c, env, w, val] ys 2 (by omega)).trans rfl
  have addCase3 : ∀ ys : Fin (3 + n + n) → M,
      Fin.addCases (motive := fun _ ↦ M) ![c, env, w, val] ys 3 = val := fun ys ↦
    (addCases_left_nat ![c, env, w, val] ys 3 (by omega)).trans rfl
  have addCase4 : ∀ ys : Fin (3 + n + n) → M,
      Fin.addCases (motive := fun _ ↦ M) ![c, env, w, val] ys 4 = ys 0 := fun ys ↦
    (addCases_right_nat ![c, env, w, val] ys 4 0 (by omega) rfl).trans
      (congrArg ys (Fin.ext (Nat.mod_eq_of_lt (by omega : 0 < 3 + n + n)).symm))
  have addCase5 : ∀ ys : Fin (3 + n + n) → M,
      Fin.addCases (motive := fun _ ↦ M) ![c, env, w, val] ys 5 =
        ys ⟨1, by omega⟩ := fun ys ↦
    addCases_right_nat ![c, env, w, val] ys 5 1 (by omega) rfl
  have addCase6 : ∀ ys : Fin (3 + n + n) → M,
      Fin.addCases (motive := fun _ ↦ M) ![c, env, w, val] ys 6 =
        ys ⟨2, by omega⟩ := fun ys ↦
    addCases_right_nat ![c, env, w, val] ys 6 2 (by omega) rfl
  have addCaseA : ∀ (ys : Fin (3 + n + n) → M) (i : Fin n),
      Fin.addCases (motive := fun _ ↦ M) ![c, env, w, val] ys
          ⟨7 + i.1, by have := i.isLt; omega⟩ =
        ys ⟨3 + i.1, by have := i.isLt; omega⟩ := fun ys i ↦
    addCases_right_mk ![c, env, w, val] ys (by have := i.isLt; omega)
      (by have := i.isLt; omega) (by omega)
  have addCaseY : ∀ (ys : Fin (3 + n + n) → M) (i : Fin n),
      Fin.addCases (motive := fun _ ↦ M) ![c, env, w, val] ys
        ⟨7 + n + i.1, by have := i.isLt; omega⟩ =
          ys ⟨3 + n + i.1, by have := i.isLt; omega⟩ := fun ys i ↦
    addCases_right_mk ![c, env, w, val] ys (by have := i.isLt; omega)
      (by have := i.isLt; omega) (by omega)
  constructor
  · rintro ⟨ys, ⟨⟨⟨⟨⟨⟨⟨hn_num, hf_num⟩, hargs⟩, ha⟩,
        hfunc⟩, hlist⟩, hext⟩, hval⟩⟩
    rw [addCase4, I.realize_numeralFormula_iff hI n] at hn_num
    rw [addCase5, I.realize_numeralFormula_iff hI _] at hf_num
    rw [addCase6] at hargs
    have ha' : ∀ i : Fin n,
        ys ⟨3 + i.1, by have := i.isLt; omega⟩ ∈ I.domSet M := fun i ↦ by
      simpa only [addCaseA] using ha i
    have hc' : Fin.addCases (motive := fun _ ↦ M) ![c, env, w, val] ys 0 ∈ I.domSet M := by
      rw [addCase0]; exact hc
    have hn' : Fin.addCases (motive := fun _ ↦ M) ![c, env, w, val] ys 4 ∈ I.domSet M := by
      rw [addCase4]; exact hn_num.1
    have hf' : Fin.addCases (motive := fun _ ↦ M) ![c, env, w, val] ys 5 ∈ I.domSet M := by
      rw [addCase5]; exact hf_num.1
    have hargs' : Fin.addCases (motive := fun _ ↦ M) ![c, env, w, val] ys 6 ∈ I.domSet M := by
      rw [addCase6]; exact hargs
    rw [realize_transArith4_iff hI funcCodeF 4 5 6 0 hn' hf' hargs' hc'] at hfunc
    rw [realize_transListCode_iff hI hargs' (fun i ↦ by rw [addCaseA]; exact ha' i)] at hlist
    refine ⟨ys ⟨2, by omega⟩, fun i ↦ ys ⟨3 + i.1, by have := i.isLt; omega⟩,
      fun i ↦ ys ⟨3 + n + i.1, by have := i.isLt; omega⟩, hargs, ha', ?_, ?_, ?_, ?_⟩
    · simpa only [addCase0, addCase4, addCase5, addCase6, hn_num.2, hf_num.2] using hfunc
    · simpa only [addCase6, addCaseA] using hlist
    · intro i; have := hext i; rwa [addCaseY, addCaseA, addCase2] at this
    · rw [addCase3] at hval
      simpa only [addCaseY] using hval
  · rintro ⟨args, a, y, hargs, ha, hfunc, hlist, hext, hval⟩
    obtain ⟨nm, hnm, hπn⟩ := hI.surjOn_dom (evalNumeral N n)
    obtain ⟨fm, hfm, hπf⟩ := hI.surjOn_dom (evalNumeral N (ComputableLanguage.encodeFunc f))
    let p : Fin (3 + n) → M := Fin.addCases (motive := fun _ ↦ M) ![nm, fm, args] a
    let ys : Fin (3 + n + n) → M := Fin.addCases (motive := fun _ ↦ M) p y
    have hy0 : ys 0 = nm := by
      dsimp only [ys]; rw [addCases_left_nat p y 0 (by omega)]; dsimp only [p]
      exact addCases_left_mk ![nm, fm, args] a (k := 0) (by omega) (by omega)
    have hy1 : ys ⟨1, by omega⟩ = fm := by
      dsimp only [ys]; rw [addCases_left_mk p y (k := 1) (by omega) (by omega)]; dsimp only [p]
      exact addCases_left_mk ![nm, fm, args] a (k := 1) (by omega) (by omega)
    have hy2 : ys ⟨2, by omega⟩ = args := by
      dsimp only [ys]; rw [addCases_left_mk p y (k := 2) (by omega) (by omega)]; dsimp only [p]
      exact addCases_left_mk ![nm, fm, args] a (k := 2) (by omega) (by omega)
    have hya : ∀ i : Fin n, ys ⟨3 + i.1, by have := i.isLt; omega⟩ = a i := fun i ↦ by
      dsimp only [ys]
      rw [addCases_left_mk p y (k := 3 + i.1) (by have := i.isLt; omega)
        (by have := i.isLt; omega)]
      dsimp only [p]
      exact addCases_right_mk ![nm, fm, args] a (by have := i.isLt; omega) i.isLt rfl
    have hyy : ∀ i : Fin n, ys ⟨3 + n + i.1, by have := i.isLt; omega⟩ = y i := fun i ↦
      addCases_right_mk p y (by have := i.isLt; omega) i.isLt rfl
    refine ⟨ys, ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
    · rw [addCase4, hy0, I.realize_numeralFormula_iff hI n]; exact ⟨hnm, hπn⟩
    · rw [addCase5, hy1, I.realize_numeralFormula_iff hI _]; exact ⟨hfm, hπf⟩
    · rw [addCase6, hy2]; exact hargs
    · intro i; rw [addCaseA, hya]; exact ha i
    · rw [realize_transArith4_iff hI funcCodeF 4 5 6 0 (by rw [addCase4, hy0]; exact hnm)
        (by rw [addCase5, hy1]; exact hfm) (by rw [addCase6, hy2]; exact hargs)
        (by rw [addCase0]; exact hc)]
      simpa only [addCase0, addCase4, addCase5, addCase6, hy0, hy1, hy2, hπn, hπf] using hfunc
    · rw [realize_transListCode_iff hI (by rw [addCase6, hy2]; exact hargs)
        (fun i ↦ by rw [addCaseA, hya]; exact ha i)]
      simpa only [addCase6, addCaseA, hy2, hya] using hlist
    · intro i; rw [addCaseY, addCaseA, addCase2, hyy, hya]; exact hext i
    · rw [addCase3]; simpa only [addCaseY, hyy] using hval

private lemma realize_termCellCond_iff {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} {M : Type w} {N : Type w'}
    [L.Structure M] [Language.arithmetic.Structure N] {π : M → N} (hI : I.Interprets M N π)
    {c : M} (hc : c ∈ I.domSet M) (env w val : M) :
    (termCellCond L I β).Realize Empty.elim ![c, env, w, val] ↔
      TermCellProp L (I := I) (β := β) π c env w val := by
  rw [termCellCond]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_imp, BoundedFormula.realize_not,
    realize_subst1_iff, realize_conjFin_iff, Function.comp_apply, Term.realize_var,
    Sum.elim_inr, Matrix.cons_val_zero, realize_hasVarOddF_iff hI hc,
    realize_hasFuncCodeF_iff hI hc]
  rw [TermCellProp, and_assoc]
  refine and_congr (imp_congr_right fun _ ↦ ?_) (and_congr ?_ (imp_congr_right fun _ ↦ ?_))
  · simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
      BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_domTerm_iff,
      realize_subst2_iff, realize_subst3_iff, Term.realize_var, Sum.elim_inr]
    refine exists_congr fun v ↦ ?_
    let vs : Fin 5 → M := Fin.snoc (α := fun _ ↦ M) ![c, env, w, val] v
    have hvs0 : vs 0 = c := rfl
    have hvs1 : vs 1 = env := rfl
    have hvs3 : vs 3 = val := rfl
    have hvs4 : vs 4 = v := rfl
    change (v ∈ I.domSet M ∧
        (transArith2 I varOddCodeF 4 0).Realize Empty.elim vs) ∧
        (((hasUniqueEnvAtF I β).Realize Empty.elim ![vs 4, vs 1] ∧
            (extSeqFormula I β).Realize Empty.elim ![vs 3, vs 4, vs 1]) ∨
          (¬ (hasUniqueEnvAtF I β).Realize Empty.elim ![vs 4, vs 1] ∧ vs 3 = vs 1)) ↔ _
    rw [hvs1, hvs3, hvs4, realize_hasUniqueEnvAtF_iff, and_assoc]
    refine and_congr_right fun hv ↦ and_congr ?_ Iff.rfl
    rw [realize_transArith2_iff hI varOddCodeF 4 0 hv hc, hvs4, hvs0]
  · constructor
    · intro h n f
      have hi := h (funcFinEquiv L ⟨n, f⟩)
      have hsym := (funcFinEquiv L).symm_apply_apply ⟨n, f⟩
      rw [hsym] at hi
      exact (realize_termFuncBranchCond_iff hI hc env w val n f).mp hi
    · intro h idx
      exact (realize_termFuncBranchCond_iff hI hc env w val _ _).mpr (h _ _)
  · rw [BoundedFormula.realize_bdEqual]; rfl

private noncomputable def isTermTableF (L : Language.{0, 0}) [Finite L.Symbols]
    [ComputableLanguage L] (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) : L.BoundedFormula Empty 3 :=
  domTerm I 0 ⊓
  ∀' ((domTerm I 3 ⊓ transArith2 I (Term.le (L := Language.arithmetic) (&0) (&1)) 3 0) ⟹
    (∃' (subst3 (extSeqFormula I β) &4 &3 &2 ⊓
        (termCellCond L I β).substBound ![&3, &1, &2, &4]) ⊓
      ∀' ∀' ((subst3 (extSeqFormula I β) &4 &3 &2 ⊓
        subst3 (extSeqFormula I β) &5 &3 &2) ⟹ (&4 =' &5))))

private def IsTermTable (L : Language.{0, 0}) [ComputableLanguage L]
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M N : Type*} [L.Structure M] [Language.arithmetic.Structure N] (π : M → N)
    (m env w : M) : Prop :=
  m ∈ I.domSet M ∧
  ∀ c ∈ I.domSet M,
    Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![π c, π m] →
    (∃ val : M, (extSeqFormula I β).Realize Empty.elim ![val, c, w] ∧
        TermCellProp L (I := I) (β := β) π c env w val) ∧
      (∀ v₁ v₂ : M, (extSeqFormula I β).Realize Empty.elim ![v₁, c, w] →
        (extSeqFormula I β).Realize Empty.elim ![v₂, c, w] → v₁ = v₂)

private lemma realize_isTermTableF_iff {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} {M : Type w} {N : Type w'}
    [L.Structure M] [Language.arithmetic.Structure N] {π : M → N} (hI : I.Interprets M N π)
    (m env w : M) :
    (isTermTableF L I β).Realize Empty.elim ![m, env, w] ↔
      IsTermTable L (I := I) (β := β) π m env w := by
  let _ := FirstOrder.Arithmetic.leOfStructure N
  have hle_N : ∀ a b : N,
      (Term.le (L := Language.arithmetic) (&0) (&1)).Realize Empty.elim ![a, b] ↔
        Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![a, b] := fun a b ↦ by
    simp only [Term.realize_le, leOfStructure_le_iff]; rfl
  rw [isTermTableF]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual, realize_domTerm_iff,
    realize_subst3_iff, realize_substBound, Function.comp_apply, Term.realize_var, Sum.elim_inr]
  refine and_congr_right fun hm ↦ forall_congr' fun c ↦ ?_
  change m ∈ I.domSet M at hm
  let v : Fin 4 → M := Fin.snoc (α := fun _ ↦ M) ![m, env, w] c
  have hv0 : v 0 = m := rfl
  have hv3 : v 3 = c := rfl
  have h_imp : ∀ P : Prop,
      (((v 3 ∈ I.domSet M ∧
          (transArith2 I (Term.le (L := Language.arithmetic) (&0) (&1)) 3 0).Realize
            Empty.elim v) → P) ↔
        (∀ _hc : c ∈ I.domSet M,
          Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![π c, π m] → P)) := by
    intro P; rw [hv3]
    refine ⟨fun h hc hle' ↦ h ⟨hc, ?_⟩, fun h ⟨hc, hle'⟩ ↦ ?_⟩
    · rw [realize_transArith2_iff hI _ 3 0 hc hm, hv3, hv0, hle_N]; exact hle'
    · rw [realize_transArith2_iff hI _ 3 0 hc hm, hv3, hv0, hle_N] at hle'; exact h hc hle'
  refine (h_imp _).trans (forall_congr' fun hc ↦ imp_congr_right fun _ ↦ ?_)
  refine and_congr (exists_congr fun val ↦ ?_) ?_
  · have hcell : (termCellCond L I β).Realize Empty.elim
        (fun i ↦ Term.realize (Sum.elim Empty.elim (Fin.snoc (α := fun _ ↦ M) v val))
          (![(&3 : L.Term (Empty ⊕ Fin 5)), &1, &2, &4] i)) ↔
        (termCellCond L I β).Realize Empty.elim ![c, env, w, val] :=
      iff_of_eq (congrArg ((termCellCond L I β).Realize Empty.elim) (funext fun i ↦ by
        fin_cases i <;> rfl))
    have hseq : (extSeqFormula I β).Realize Empty.elim
        ![Fin.snoc (α := fun _ ↦ M) v val 4, Fin.snoc (α := fun _ ↦ M) v val 3,
          Fin.snoc (α := fun _ ↦ M) v val 2] ↔
        (extSeqFormula I β).Realize Empty.elim ![val, c, w] := Iff.rfl
    dsimp only [v, Function.comp_apply] at hcell hseq
    change (_ ∧ _) ↔ _
    rw [hseq, hcell, realize_termCellCond_iff hI hc env w val]
  · refine forall₂_congr fun v₁ v₂ ↦ ?_
    change ((extSeqFormula I β).Realize Empty.elim ![v₁, c, w] ∧
        (extSeqFormula I β).Realize Empty.elim ![v₂, c, w] → v₁ = v₂) ↔ _
    exact and_imp

private noncomputable def termInductiveF (L : Language.{0, 0}) [Finite L.Symbols]
    [ComputableLanguage L] (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) : L.BoundedFormula Empty 1 :=
  domTerm I 0 ⊓
  ∀' (∃' (subst3 (isTermTableF L I β) &0 &1 &2) ⊓
    ∀' ∀' ((subst3 (isTermTableF L I β) &0 &1 &2 ⊓
        subst3 (isTermTableF L I β) &0 &1 &3) ⟹
      ∀' ((domTerm I 4 ⊓ transArith2 I (Term.le (L := Language.arithmetic) (&0) (&1)) 4 0) ⟹
        ∀' ∀' ((subst3 (extSeqFormula I β) &5 &4 &2 ⊓
          subst3 (extSeqFormula I β) &6 &4 &3) ⟹ (&5 =' &6)))))

private def TermInductiveProp (L : Language.{0, 0}) [ComputableLanguage L]
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M N : Type*} [L.Structure M] [Language.arithmetic.Structure N] (π : M → N)
    (m : M) : Prop :=
  m ∈ I.domSet M ∧
  ∀ env : M,
    (∃ w : M, IsTermTable L (I := I) (β := β) π m env w) ∧
    (∀ w₁ w₂ : M,
      IsTermTable L (I := I) (β := β) π m env w₁ →
      IsTermTable L (I := I) (β := β) π m env w₂ →
      ∀ c ∈ I.domSet M,
        Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![π c, π m] →
        ∀ v₁ v₂ : M, (extSeqFormula I β).Realize Empty.elim ![v₁, c, w₁] →
          (extSeqFormula I β).Realize Empty.elim ![v₂, c, w₂] → v₁ = v₂)

private lemma realize_termInductiveF_iff {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} {M : Type w} {N : Type w'}
    [L.Structure M] [Language.arithmetic.Structure N] {π : M → N} (hI : I.Interprets M N π)
    (m : M) :
    (termInductiveF L I β).Realize Empty.elim ![m] ↔
      TermInductiveProp L (I := I) (β := β) π m := by
  let _ := FirstOrder.Arithmetic.leOfStructure N
  have hle_N : ∀ a b : N,
      (Term.le (L := Language.arithmetic) (&0) (&1)).Realize Empty.elim ![a, b] ↔
        Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![a, b] := fun a b ↦ by
    simp only [Term.realize_le, leOfStructure_le_iff]; rfl
  rw [termInductiveF]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_domTerm_iff,
    realize_subst3_iff, Function.comp_apply, Term.realize_var, Sum.elim_inr]
  have hm0 : ![m] 0 = m := rfl
  rw [hm0]
  refine and_congr_right fun hm ↦ forall_congr' fun env ↦ ?_
  let v : Fin 2 → M := Fin.snoc (α := fun _ ↦ M) ![m] env
  refine and_congr (exists_congr fun w ↦ ?_) ?_
  · have ht : (isTermTableF L I β).Realize Empty.elim
        ![Fin.snoc (α := fun _ ↦ M) v w 0, Fin.snoc (α := fun _ ↦ M) v w 1,
          Fin.snoc (α := fun _ ↦ M) v w 2] ↔
        (isTermTableF L I β).Realize Empty.elim ![m, env, w] := Iff.rfl
    exact ht.trans (realize_isTermTableF_iff hI m env w)
  · refine forall₂_congr fun w₁ w₂ ↦ ?_
    let xs : Fin 4 → M := Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) v w₁) w₂
    have ht1 : (isTermTableF L I β).Realize Empty.elim ![xs 0, xs 1, xs 2] ↔
        IsTermTable L (I := I) (β := β) π m env w₁ :=
      realize_isTermTableF_iff hI m env w₁
    have ht2 : (isTermTableF L I β).Realize Empty.elim ![xs 0, xs 1, xs 3] ↔
        IsTermTable L (I := I) (β := β) π m env w₂ :=
      realize_isTermTableF_iff hI m env w₂
    change (_ ∧ _) → _ ↔ _
    rw [ht1, ht2, and_imp]
    refine imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ forall_congr' fun c ↦ ?_
    let u : Fin 5 → M := Fin.snoc (α := fun _ ↦ M) xs c
    have hu0 : u 0 = m := rfl
    have hu4 : u 4 = c := rfl
    have h_imp : ∀ P : Prop,
        (((u 4 ∈ I.domSet M ∧
            (transArith2 I (Term.le (L := Language.arithmetic) (&0) (&1)) 4 0).Realize
              Empty.elim u) → P) ↔
          (∀ _hc : c ∈ I.domSet M,
            Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![π c, π m] → P)) := by
      intro P; rw [hu4]
      refine ⟨fun h hc hle' ↦ h ⟨hc, ?_⟩, fun h ⟨hc, hle'⟩ ↦ ?_⟩
      · rw [realize_transArith2_iff hI _ 4 0 hc hm, hu4, hu0, hle_N]; exact hle'
      · rw [realize_transArith2_iff hI _ 4 0 hc hm, hu4, hu0, hle_N] at hle'; exact h hc hle'
    refine (h_imp _).trans (forall_congr' fun _ ↦ imp_congr_right fun _ ↦
      forall₂_congr fun v₁ v₂ ↦ ?_)
    change ((extSeqFormula I β).Realize Empty.elim ![v₁, c, w₁] ∧
        (extSeqFormula I β).Realize Empty.elim ![v₂, c, w₂] → v₁ = v₂) ↔ _
    exact and_imp

private lemma termCellProp_congr_w {L : Language.{0, 0}} [ComputableLanguage L]
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M N : Type*} [L.Structure M]
    [CommSemiring N] [LinearOrder N] [CompatibleArithmetic N] [N ⊨ paMinusTheory]
    {π : M → N} {c env w w' val : M}
    (hw : ∀ a : M, a ∈ I.domSet M → π a < π c →
      ∀ y : M, ((extSeqFormula I β).Realize Empty.elim ![y, a, w'] ↔
        (extSeqFormula I β).Realize Empty.elim ![y, a, w]))
    (hcell : TermCellProp L (I := I) (β := β) π c env w val) :
    TermCellProp L (I := I) (β := β) π c env w' val := by
  refine ⟨hcell.1, fun n f hf ↦ ?_, hcell.2.2⟩
  obtain ⟨args, a, y, hargs, ha, hfunc, hlist, hext, hval⟩ := hcell.2.1 n f hf
  have hlt_args := funcCodeF_lt_of_paMinus hfunc
  refine ⟨args, a, y, hargs, ha, hfunc, hlist, fun i ↦ ?_, hval⟩
  have hlt_i := (listCodeFormula_lt_of_paMinus hlist i).trans hlt_args
  exact (hw (a i) (ha i) hlt_i (y i)).mpr (hext i)

private lemma termCellProp_uniq {L : Language.{0, 0}} [ComputableLanguage L]
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M N : Type*} [L.Structure M]
    [CommSemiring N] [LinearOrder N] [CompatibleArithmetic N] [N ⊨ paMinusTheory]
    {π : M → N} (hI : I.Interprets M N π)
    {c env w₁ w₂ val₁ val₂ : M}
    (h1 : TermCellProp L (I := I) (β := β) π c env w₁ val₁)
    (h2 : TermCellProp L (I := I) (β := β) π c env w₂ val₂)
    (hagree : ∀ a ∈ I.domSet M, π a < π c →
      ∀ y₁ y₂ : M, (extSeqFormula I β).Realize Empty.elim ![y₁, a, w₁] →
        (extSeqFormula I β).Realize Empty.elim ![y₂, a, w₂] → y₁ = y₂) :
    val₁ = val₂ := by
  by_cases hvar : ∃ v : N, varOddCodeF.Realize Empty.elim ![v, π c]
  · obtain ⟨v₁, hv₁_dom, hv1, hcase1⟩ := h1.1 hvar
    obtain ⟨v₂, hv₂_dom, hv2, hcase2⟩ := h2.1 hvar
    have hveq := varOddCodeF_inj_of_paMinus hv1 hv2
    have hcongr : ∀ x : M, (extSeqFormula I β).Realize Empty.elim ![x, v₁, env] ↔
        (extSeqFormula I β).Realize Empty.elim ![x, v₂, env] := fun x ↦
      realize_extSeqFormula_congr hI hv₁_dom hv₂_dom hveq
    have heu_iff : (∃! x : M, (extSeqFormula I β).Realize Empty.elim ![x, v₁, env]) ↔
        (∃! x : M, (extSeqFormula I β).Realize Empty.elim ![x, v₂, env]) :=
      existsUnique_congr hcongr
    rcases hcase1 with ⟨hu1, he1⟩ | ⟨hnu1, rfl⟩
    · rcases hcase2 with ⟨⟨x, _, hx⟩, he2⟩ | ⟨hnu2, _⟩
      · exact (hx val₁ ((hcongr val₁).mp he1)).trans (hx val₂ he2).symm
      · exact absurd (heu_iff.mp hu1) hnu2
    · rcases hcase2 with ⟨hu2, _⟩ | ⟨_, rfl⟩
      · exact absurd (heu_iff.mpr hu2) hnu1
      · rfl
  · by_cases hfunc : ∃ (n : ℕ) (f : L.Functions n) (args : N) (a : Fin n → N),
        funcCodeF.Realize Empty.elim
          ![evalNumeral N n, evalNumeral N (ComputableLanguage.encodeFunc f), args, π c] ∧
        (listCodeFormula n).Realize Empty.elim (Fin.cons args a)
    · obtain ⟨n, f, args, a, hf, hl⟩ := hfunc
      obtain ⟨args₁, a₁, y₁, _, ha₁, hfunc₁, hlist₁, hext₁, rfl⟩ :=
        h1.2.1 n f ⟨args, a, hf, hl⟩
      obtain ⟨args₂, a₂, y₂, _, ha₂, hfunc₂, hlist₂, hext₂, rfl⟩ :=
        h2.2.1 n f ⟨args, a, hf, hl⟩
      have hargs_eq := (taggedTripleCodeF_inj_of_paMinus hfunc₁ hfunc₂).2.2.2
      have hlist₂' : (listCodeFormula n).Realize Empty.elim
          (Fin.cons (π args₁) (fun i ↦ π (a₂ i))) := hargs_eq ▸ hlist₂
      have ha_eq : (fun i ↦ π (a₁ i)) = (fun i ↦ π (a₂ i)) :=
        listCodeFormula_inj_of_paMinus hlist₁ hlist₂'
      have hlt_args := funcCodeF_lt_of_paMinus hfunc₁
      have hy_eq : y₁ = y₂ := funext fun i ↦ by
        have haeq_i : π (a₁ i) = π (a₂ i) := congrFun ha_eq i
        have hlt_i := (listCodeFormula_lt_of_paMinus hlist₁ i).trans hlt_args
        have hext₂' :=
          (realize_extSeqFormula_congr hI (ha₂ i) (ha₁ i) haeq_i.symm).mp (hext₂ i)
        exact hagree (a₁ i) (ha₁ i) hlt_i (y₁ i) (y₂ i) (hext₁ i) hext₂'
      rw [hy_eq]
    · exact (h1.2.2 ⟨hvar, hfunc⟩).trans (h2.2.2 ⟨hvar, hfunc⟩).symm

private lemma interpretsVia_robinsonQ_of_paMinus {L : Language.{u, v}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic}
    (hI : T.InterpretsVia paMinusTheory I) : T.InterpretsVia robinsonQ I :=
  ⟨hI.1, fun σ hσ ↦ Theory.models_sentence_iff.2 fun M ↦ by
    let hV := hI.validIn_of_models M
    let _ := hV.quotientStructure
    have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
    have _ := models_robinsonQ_of_models_paMinusTheory (I.InterpretedQuotient M hV.equivalence)
    exact (I.realize_translateSentence_iff hV.interprets_quotient σ).mpr
      (Theory.realize_sentence_of_mem robinsonQ hσ)⟩

private lemma termInductiveF_ind (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) :
    I.IsExtensional T (termInductiveF L I β) ∧
      T ⊨ᵇ I.atNumeral (termInductiveF L I β) 0 ∧
      T ⊨ᵇ I.cutClosedSuccSentence (termInductiveF L I β) := by
  have hExt : I.IsExtensional T (termInductiveF L I β) := by
    rw [I.isExtensional_iff, Theory.models_sentence_iff]; intro M
    let hV := hI.validIn_of_models M
    let _ := hV.quotientStructure
    rw [SyntacticInterpretation.realize_extensionalitySentence_iff]; intro x y hx hy heq
    have hπ := (hV.interprets_quotient.eqFormula_iff hx hy).mp heq
    rw [realize_termInductiveF_iff hV.interprets_quotient x,
      realize_termInductiveF_iff hV.interprets_quotient y]
    have htbl_eq : ∀ {m₁ m₂ : M}, m₁ ∈ I.domSet M → m₂ ∈ I.domSet M →
        hV.proj m₁ = hV.proj m₂ → ∀ env w : M,
        IsTermTable L (I := I) (β := β) hV.proj m₁ env w ↔
          IsTermTable L (I := I) (β := β) hV.proj m₂ env w := fun hm₁ hm₂ hπm env w ↦ by
      simp only [IsTermTable, hm₁, hm₂, hπm, true_and]
    simp only [TermInductiveProp, hx, hy, hπ, true_and]
    exact forall_congr' fun env ↦ and_congr
      (exists_congr fun w ↦ htbl_eq hx hy hπ env w)
      (forall₂_congr fun w₁ w₂ ↦ imp_congr (htbl_eq hx hy hπ env w₁)
        (imp_congr (htbl_eq hx hy hπ env w₂) Iff.rfl))
  have h0 : T ⊨ᵇ I.atNumeral (termInductiveF L I β) 0 := by
    rw [Theory.models_sentence_iff]; intro M
    let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
    let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
    let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
    let _ := compatibleArithmeticOfPaMinus Q; have _ := isStrictOrderedRingOfPaMinus Q
    have _ := canonicallyOrderedAddOfPaMinus Q
    have hIM := hV.interprets_quotient
    rw [I.realize_atNumeral_iff hIM]
    obtain ⟨z0, hz0, hπz0⟩ := hIM.surjOn_dom (evalNumeral Q 0)
    have hπ0 : hV.proj z0 = 0 := hπz0.trans (evalNumeral_zero Q)
    have hSeq' : T.IsSequentialVia I β := ⟨interpretsVia_robinsonQ_of_paMinus hI, hSeq⟩
    have hext := (realize_pudlakSeqExtensionSentence_iff hIM).mp
      (hSeq'.extSeq.2.realize_sentence M)
    have hzero_cell : ∀ c ∈ I.domSet M, hV.proj c = 0 →
        ¬ (∃ v : Q, varOddCodeF.Realize Empty.elim ![v, hV.proj c]) ∧
        ¬ (∃ (n : ℕ) (f : L.Functions n) (args : Q) (a : Fin n → Q),
            funcCodeF.Realize Empty.elim
              ![evalNumeral Q n, evalNumeral Q (ComputableLanguage.encodeFunc f), args,
                hV.proj c] ∧
            (listCodeFormula n).Realize Empty.elim (Fin.cons args a)) := fun c _ hc0 ↦
      ⟨fun ⟨v, hv⟩ ↦ varOddCodeF_ne_zero_of_paMinus hv hc0,
       fun ⟨n, f, args, _, hfunc, _⟩ ↦ by
         have hlt := funcCodeF_lt_of_paMinus hfunc
         rw [hc0] at hlt
         exact not_le_of_gt hlt zero_le⟩
    refine ⟨z0, hz0, hπz0, (realize_termInductiveF_iff hIM z0).mpr ⟨hz0, fun env ↦ ?_⟩⟩
    obtain ⟨w0, hw0⟩ := hext (Classical.arbitrary M) env z0
    have hw_entry : ∀ c ∈ I.domSet M,
        Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![hV.proj c, hV.proj z0] →
        ∀ y : M, (extSeqFormula I β).Realize Empty.elim ![y, c, w0] ↔
          y = env := fun c hc hle y ↦ by
      have hc0 : hV.proj c = 0 :=
        le_antisymm ((relMap_le ![hV.proj c, 0]).mp (hπ0 ▸ hle)) zero_le
      rw [hw0 c y hz0 hc hle, hπ0, hc0]; simp
    have htbl0 : IsTermTable L (I := I) (β := β) hV.proj z0 env w0 := by
      refine ⟨hz0, fun c hc hle ↦ ?_⟩
      have hzc := hzero_cell c hc
        (le_antisymm ((relMap_le ![hV.proj c, 0]).mp (hπ0 ▸ hle)) zero_le)
      refine ⟨⟨env, (hw_entry c hc hle env).mpr rfl,
          ⟨fun h ↦ absurd h hzc.1, fun n f h ↦ absurd ⟨n, f, h⟩ hzc.2,
            fun _ ↦ rfl⟩⟩,
        fun v₁ v₂ h1 h2 ↦ by
          rw [(hw_entry c hc hle v₁).mp h1, (hw_entry c hc hle v₂).mp h2]⟩
    refine ⟨⟨w0, htbl0⟩, fun w₁ w₂ ht₁ ht₂ c hc hle v₁ v₂ he1 he2 ↦ ?_⟩
    obtain ⟨val₁, hes₁, hcell₁⟩ := (ht₁.2 c hc hle).1
    obtain ⟨val₂, hes₂, hcell₂⟩ := (ht₂.2 c hc hle).1
    have hzc := hzero_cell c hc
      (le_antisymm ((relMap_le ![hV.proj c, 0]).mp (hπ0 ▸ hle)) zero_le)
    calc v₁ = val₁ := (ht₁.2 c hc hle).2 v₁ val₁ he1 hes₁
      _ = env := hcell₁.2.2 hzc
      _ = val₂ := (hcell₂.2.2 hzc).symm
      _ = v₂ := (ht₂.2 c hc hle).2 val₂ v₂ hes₂ he2
  have hSucc : T ⊨ᵇ I.cutClosedSuccSentence (termInductiveF L I β) := by
    rw [Theory.models_sentence_iff]; intro M
    let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
    let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
    have _ : Q ⊨ robinsonQ := models_robinsonQ_of_models_paMinusTheory Q
    have _ : Q ⊨ theoryR := models_theoryR_of_models_robinsonQ Q
    let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
    let _ := compatibleArithmeticOfPaMinus Q; have _ := isStrictOrderedRingOfPaMinus Q
    have _ := canonicallyOrderedAddOfPaMinus Q; have _ := succAddOrderOfPaMinus Q
    have hIM := hV.interprets_quotient
    have hSeq' : T.IsSequentialVia I β := ⟨interpretsVia_robinsonQ_of_paMinus hI, hSeq⟩
    have hext := (realize_pudlakSeqExtensionSentence_iff hIM).mp
      (hSeq'.extSeq.2.realize_sentence M)
    rw [I.realize_cutClosedSuccSentence_iff hIM]
    intro m m' hm hm' hΦm hπm'
    have hsucc : hV.proj m' = hV.proj m + 1 := by simpa [funMap_add, funMap_one] using hπm'
    obtain ⟨_, hΦenv⟩ := (realize_termInductiveF_iff hIM m).mp hΦm
    have hlt_le : ∀ {x : Q}, x < hV.proj m' → x ≤ hV.proj m := fun {x} hx ↦
      Order.lt_add_one_iff.mp (hsucc ▸ hx)
    have hle_succ : ∀ {x : Q},
        Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![x, hV.proj m'] →
        (x ≤ hV.proj m ∧ x < hV.proj m') ∨ x = hV.proj m' := fun {x} hx ↦ by
      have hx' : x ≤ hV.proj m + 1 := hsucc ▸ (relMap_le ![x, hV.proj m']).mp hx
      rcases lt_or_eq_of_le hx' with hlt | heq
      · exact Or.inl ⟨Order.lt_add_one_iff.mp hlt, hsucc ▸ hlt⟩
      · exact Or.inr (heq.trans hsucc.symm)
    refine (realize_termInductiveF_iff hIM m').mpr ⟨hm', fun env ↦ ?_⟩
    obtain ⟨⟨w, htbl⟩, huniq⟩ := hΦenv env
    have hval_m' : ∃ valM : M, TermCellProp L (I := I) (β := β) hV.proj m' env w valM := by
      by_cases hvar : ∃ v : Q, varOddCodeF.Realize Empty.elim ![v, hV.proj m']
      · obtain ⟨v, hv⟩ := hvar
        obtain ⟨vm, hvm, hπv⟩ := hIM.surjOn_dom v
        have hvm' : varOddCodeF.Realize Empty.elim ![hV.proj vm, hV.proj m'] := by
          simpa [hπv] using hv
        by_cases hu : ∃! x : M, (extSeqFormula I β).Realize Empty.elim ![x, vm, env]
        · obtain ⟨x₀, hx₀, hx₀u⟩ := hu
          refine ⟨x₀,
            fun _ ↦ ⟨vm, hvm, hvm', Or.inl ⟨⟨x₀, hx₀, hx₀u⟩, hx₀⟩⟩,
            fun n f ⟨args, _, hfunc, _⟩ ↦
              False.elim (varOddCodeF_ne_funcCode_of_paMinus hv hfunc),
            fun ⟨hn, _⟩ ↦ absurd ⟨v, hv⟩ hn⟩
        · refine ⟨env, fun _ ↦ ⟨vm, hvm, hvm', Or.inr ⟨hu, rfl⟩⟩,
            fun n f ⟨args, _, hfunc, _⟩ ↦
              False.elim (varOddCodeF_ne_funcCode_of_paMinus hv hfunc),
            fun ⟨hn, _⟩ ↦ absurd ⟨v, hv⟩ hn⟩
      · by_cases hfunc : ∃ (n : ℕ) (f : L.Functions n) (args : Q) (a : Fin n → Q),
            funcCodeF.Realize Empty.elim
              ![evalNumeral Q n, evalNumeral Q (ComputableLanguage.encodeFunc f), args,
                hV.proj m'] ∧
            (listCodeFormula n).Realize Empty.elim (Fin.cons args a)
        · obtain ⟨n, f, args, a, hfc, hlc⟩ := hfunc
          obtain ⟨argsm, hargsm, hπargs⟩ := hIM.surjOn_dom args
          choose am ham hπam using fun i : Fin n ↦ hIM.surjOn_dom (a i)
          have hlt_args : hV.proj argsm < hV.proj m' :=
            hπargs.symm ▸ funcCodeF_lt_of_paMinus hfc
          have hlc' : (listCodeFormula n).Realize Empty.elim
              (Fin.cons (hV.proj argsm) (fun i ↦ hV.proj (am i))) := by
            simpa [hπargs, hπam] using hlc
          have ha_le : ∀ i : Fin n, Structure.RelMap
              (leSymb : Language.arithmetic.Relations 2) ![hV.proj (am i), hV.proj m] := fun i ↦
            (relMap_le _).mpr (hlt_le ((listCodeFormula_lt_of_paMinus hlc' i).trans hlt_args))
          choose ym hym using fun i : Fin n ↦ (htbl.2 (am i) (ham i) (ha_le i)).1
          refine ⟨Structure.funMap f ym, fun hv ↦ False.elim <| by
              obtain ⟨v, hv'⟩ := hv; exact varOddCodeF_ne_funcCode_of_paMinus hv' hfc,
            fun n' f' ⟨args', a', hfc', _⟩ ↦ ?_,
            fun ⟨_, hn⟩ ↦ absurd ⟨n, f, args, a, hfc, hlc⟩ hn⟩
          have hinj := taggedTripleCodeF_inj_of_paMinus hfc hfc'
          obtain rfl : n = n' := evalNumeral_injective (M := Q) hinj.2.1
          obtain rfl : f = f' :=
            ComputableLanguage.encodeFunc_injective (evalNumeral_injective (M := Q) hinj.2.2.1)
          exact ⟨argsm, am, ym, hargsm, ham, by simpa [hπargs] using hfc, hlc',
            fun i ↦ (hym i).1, rfl⟩
        · refine ⟨env, fun h ↦ absurd h hvar,
            fun n f h ↦ absurd ⟨n, f, h⟩ hfunc, fun _ ↦ rfl⟩
    obtain ⟨valM, hcell_m'⟩ := hval_m'
    obtain ⟨w', hw'⟩ := hext w valM m'
    have hpres : ∀ a : M, a ∈ I.domSet M → hV.proj a < hV.proj m' →
        ∀ y : M, ((extSeqFormula I β).Realize Empty.elim ![y, a, w'] ↔
          (extSeqFormula I β).Realize Empty.elim ![y, a, w]) := fun a ha hlt y ↦ by
      have hle' : Structure.RelMap (leSymb : Language.arithmetic.Relations 2)
          ![hV.proj a, hV.proj m'] := (relMap_le _).mpr hlt.le
      rw [hw' a y hm' ha hle', relMap_le, relMap_le]
      simp [hlt.le, hlt.not_ge, hlt.ne]
    have htbl' : IsTermTable L (I := I) (β := β) hV.proj m' env w' := by
      refine ⟨hm', fun c hc hle ↦ ?_⟩
      rcases hle_succ hle with ⟨hcm, hclt⟩ | hceq
      · have hle_m : Structure.RelMap (leSymb : Language.arithmetic.Relations 2)
            ![hV.proj c, hV.proj m] := (relMap_le _).mpr hcm
        obtain ⟨val, hes, hcell⟩ := (htbl.2 c hc hle_m).1
        exact ⟨⟨val, (hpres c hc hclt val).mpr hes,
            termCellProp_congr_w (fun a ha hac ↦ hpres a ha (hac.trans hclt)) hcell⟩,
          fun v₁ v₂ h1 h2 ↦ (htbl.2 c hc hle_m).2 v₁ v₂
            ((hpres c hc hclt v₁).mp h1) ((hpres c hc hclt v₂).mp h2)⟩
      · have hw_c : ∀ y : M,
            (extSeqFormula I β).Realize Empty.elim ![y, c, w'] ↔ y = valM := fun y ↦ by
          rw [hw' c y hm' hc hle]; simp [hceq]
        have hcell_c : TermCellProp L (I := I) (β := β) hV.proj c env w valM := by
          simpa only [TermCellProp, hceq] using hcell_m'
        exact ⟨⟨valM, (hw_c valM).mpr rfl,
            termCellProp_congr_w (fun a ha hac ↦ hpres a ha (hceq ▸ hac)) hcell_c⟩,
          fun v₁ v₂ h1 h2 ↦ by rw [(hw_c v₁).mp h1, (hw_c v₂).mp h2]⟩
    refine ⟨⟨w', htbl'⟩, fun w₁ w₂ ht₁ ht₂ c hc hle v₁ v₂ he1 he2 ↦ ?_⟩
    have h_down : ∀ u : M, IsTermTable L (I := I) (β := β) hV.proj m' env u →
        IsTermTable L (I := I) (β := β) hV.proj m env u := fun u ht ↦
      ⟨hm, fun x hx hlex ↦ ht.2 x hx ((relMap_le _).mpr <|
        ((relMap_le ![hV.proj x, hV.proj m]).mp hlex).trans (hsucc ▸ le_self_add))⟩
    have ht₁_m := h_down w₁ ht₁
    have ht₂_m := h_down w₂ ht₂
    rcases hle_succ hle with ⟨hcm, _⟩ | hceq
    · exact huniq w₁ w₂ ht₁_m ht₂_m c hc ((relMap_le _).mpr hcm) v₁ v₂ he1 he2
    · obtain ⟨val₁, hes₁, hcell₁⟩ := (ht₁.2 c hc hle).1
      obtain ⟨val₂, hes₂, hcell₂⟩ := (ht₂.2 c hc hle).1
      have hagree : ∀ a ∈ I.domSet M, hV.proj a < hV.proj c →
          ∀ y₁ y₂ : M, (extSeqFormula I β).Realize Empty.elim ![y₁, a, w₁] →
            (extSeqFormula I β).Realize Empty.elim ![y₂, a, w₂] →
              y₁ = y₂ := fun a ha hac ↦
        huniq w₁ w₂ ht₁_m ht₂_m a ha ((relMap_le _).mpr (hlt_le (hceq ▸ hac)))
      have hval_eq := termCellProp_uniq hIM hcell₁ hcell₂ hagree
      calc v₁ = val₁ := (ht₁.2 c hc hle).2 v₁ val₁ he1 hes₁
        _ = val₂ := hval_eq
        _ = v₂ := (ht₂.2 c hc hle).2 val₂ v₂ hes₂ he2
  exact ⟨hExt, h0, hSucc⟩

/-- Ternary formula asserting that term code `t` evaluates under environment `env` to ambient
element `v` (`![t, env, v]`). -/
@[no_expose]
noncomputable def seqTermValF (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    (I : L.SyntacticInterpretation Language.arithmetic) (β : L.BoundedFormula Empty 3) :
    L.BoundedFormula Empty 3 :=
  domTerm I 0 ⊓
    ∃' (subst3 (isTermTableF L I β) &0 &1 &3 ⊓ subst3 (extSeqFormula I β) &2 &0 &3)

private lemma realize_seqTermValF_iff {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} {M : Type w} {N : Type w'}
    [L.Structure M] [Language.arithmetic.Structure N] {π : M → N} (hI : I.Interprets M N π)
    (t env v : M) :
    (seqTermValF L I β).Realize Empty.elim ![t, env, v] ↔
      t ∈ I.domSet M ∧ ∃ w : M, IsTermTable L (I := I) (β := β) π t env w ∧
        (extSeqFormula I β).Realize Empty.elim ![v, t, w] := by
  rw [seqTermValF]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_ex, realize_domTerm_iff,
    realize_subst3_iff, Function.comp_apply, Term.realize_var, Sum.elim_inr]
  refine and_congr_right fun _ ↦ exists_congr fun w ↦ and_congr ?_ ?_
  · simpa using realize_isTermTableF_iff hI t env w
  · rfl

/-- `T`-provable definable cut of `I` on which every term code `t` has a unique value
`seqTermValF` under every environment `env`. -/
@[no_expose]
noncomputable def seqCutTerm (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) : L.BoundedFormula Empty 1 :=
  Classical.choose (I.exists_isDefinableCut_of_inductive hI
    (termInductiveF_ind L hI hSeq).1 (termInductiveF_ind L hI hSeq).2.1
    (termInductiveF_ind L hI hSeq).2.2)

/-- `seqCutTerm L I β hI hSeq` is a definable cut of `I` in `T`. -/
@[simp]
theorem isDefinableCut_seqCutTerm (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) :
    I.IsDefinableCut T (seqCutTerm L I β hI hSeq) :=
  (Classical.choose_spec (I.exists_isDefinableCut_of_inductive hI
    (termInductiveF_ind L hI hSeq).1 (termInductiveF_ind L hI hSeq).2.1
    (termInductiveF_ind L hI hSeq).2.2)).1

private lemma seqCutTerm_imp_termInductiveF (L : Language.{0, 0}) [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) :
    T ⊨ᵇ ∀' (seqCutTerm L I β hI hSeq ⟹ termInductiveF L I β) :=
  (Classical.choose_spec (I.exists_isDefinableCut_of_inductive hI
    (termInductiveF_ind L hI hSeq).1 (termInductiveF_ind L hI hSeq).2.1
    (termInductiveF_ind L hI hSeq).2.2)).2

private lemma termInductive_of_seqCutTerm {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {t : M} (ht_cut : (seqCutTerm L I β hI hSeq).Realize Empty.elim ![t]) :
    let hV := hI.validIn_of_models M
    let _ := hV.quotientStructure
    TermInductiveProp L (I := I) (β := β) hV.proj t := by
  let hV := hI.validIn_of_models M
  let _ := hV.quotientStructure
  have himp := (seqCutTerm_imp_termInductiveF L I β hI hSeq).realize_sentence M
  simp only [Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_all,
    BoundedFormula.realize_imp] at himp
  have h1 : Fin.snoc (α := fun _ ↦ M) default t = ![t] := by ext i; fin_cases i; rfl
  have hΦ := himp t (by simpa [h1] using ht_cut)
  rw [h1] at hΦ
  exact (realize_termInductiveF_iff hV.interprets_quotient t).mp hΦ

/-- Congruence of `seqTermValF` with respect to `I`-equivalence on the term-code argument. -/
theorem seqTermValF_congr {L : Language.{0, 0}} [Finite L.Symbols] [ComputableLanguage L]
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (hI : I.Interprets M N π) {t₁ t₂ : M}
    (ht₁ : t₁ ∈ I.domSet M) (ht₂ : t₂ ∈ I.domSet M)
    (hπt : π t₁ = π t₂) (env v : M) :
    (seqTermValF L I β).Realize Empty.elim ![t₁, env, v] ↔
      (seqTermValF L I β).Realize Empty.elim ![t₂, env, v] := by
  rw [realize_seqTermValF_iff hI, realize_seqTermValF_iff hI]
  simp only [ht₁, ht₂, true_and]
  refine exists_congr fun w ↦ and_congr
    (by simp only [IsTermTable, ht₁, ht₂, hπt, true_and])
    (realize_extSeqFormula_congr hI ht₁ ht₂ hπt)

/-- Existence and `M`-uniqueness of `seqTermValF` for `t ∈ seqCutTerm` and every `env : M`. -/
theorem seqTermValF_existsUnique_of_mem_seqCutTerm {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {t : M} (ht_cut : (seqCutTerm L I β hI hSeq).Realize Empty.elim ![t]) (env : M) :
    ∃! v : M, (seqTermValF L I β).Realize Empty.elim ![t, env, v] := by
  let hV := hI.validIn_of_models M
  let Q := I.InterpretedQuotient M hV.equivalence
  let _ : Language.arithmetic.Structure Q := hV.quotientStructure
  have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q
  have hIM := hV.interprets_quotient
  obtain ⟨ht, hΦ⟩ := termInductive_of_seqCutTerm hI hSeq ht_cut
  obtain ⟨⟨w, htbl⟩, huniq⟩ := hΦ env
  have htt : Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![hV.proj t, hV.proj t] :=
    (relMap_le _).mpr le_rfl
  obtain ⟨v, hes, _⟩ := (htbl.2 t ht htt).1
  refine ⟨v, (realize_seqTermValF_iff hIM t env v).mpr ⟨ht, w, htbl, hes⟩, ?_⟩
  intro v' hv'
  obtain ⟨_, w', htbl', hes'⟩ := (realize_seqTermValF_iff hIM t env v').mp hv'
  exact huniq w' w htbl' htbl t ht htt v' v hes' hes

private lemma exists_termCell_of_mem_seqCutTerm {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {t : M} (ht_cut : (seqCutTerm L I β hI hSeq).Realize Empty.elim ![t]) (env : M) :
    let hV := hI.validIn_of_models M
    let _ := hV.quotientStructure
    ∃ v₀ w : M,
      (seqTermValF L I β).Realize Empty.elim ![t, env, v₀] ∧
      (∀ v : M, (seqTermValF L I β).Realize Empty.elim ![t, env, v] → v = v₀) ∧
      IsTermTable L (I := I) (β := β) hV.proj t env w ∧
      TermCellProp L (I := I) (β := β) hV.proj t env w v₀ := by
  let hV := hI.validIn_of_models M
  let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure
  have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q
  have hIM := hV.interprets_quotient
  obtain ⟨v₀, hv₀, hv₀u⟩ := seqTermValF_existsUnique_of_mem_seqCutTerm hI hSeq ht_cut env
  obtain ⟨ht, w, htbl, hes⟩ := (realize_seqTermValF_iff hIM t env v₀).mp hv₀
  obtain ⟨val₀, hes₀, hcell₀⟩ := (htbl.2 t ht ((relMap_le _).mpr le_rfl)).1
  have hv₀eq : v₀ = val₀ := (htbl.2 t ht ((relMap_le _).mpr le_rfl)).2 v₀ val₀ hes hes₀
  subst hv₀eq
  exact ⟨v₀, w, hv₀, hv₀u, htbl, hcell₀⟩

private lemma seqCutTerm_downward_of_lt {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {t a : M} (ht_cut : (seqCutTerm L I β hI hSeq).Realize Empty.elim ![t])
    (ha : a ∈ I.domSet M)
    (hlt : let hV := hI.validIn_of_models M
      let _ := hV.quotientStructure
      have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
      let _ := linearOrderOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      hV.proj a < hV.proj t) :
    (seqCutTerm L I β hI hSeq).Realize Empty.elim ![a] := by
  let hV := hI.validIn_of_models M
  let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure
  have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := linearOrderOfPaMinus Q; let _ := commSemiringOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q
  have ht := (termInductive_of_seqCutTerm hI hSeq ht_cut).1
  have hdown := (I.realize_cutDownwardClosedSentence_iff hV.interprets_quotient
    (seqCutTerm L I β hI hSeq)).mp
    ((isDefinableCut_seqCutTerm L I β hI hSeq).2.2.2.2.2.2.realize_sentence M)
  exact hdown t a ht ha ht_cut ((relMap_le _).mpr hlt.le)

/-- Variable-code evaluation clause for `seqTermValF` on `seqCutTerm`. -/
theorem seqTermValF_var_of_mem_seqCutTerm {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {t tm env val : M} (ht_cut : (seqCutTerm L I β hI hSeq).Realize Empty.elim ![t])
    (htm : tm ∈ I.domSet M)
    (hvar : let hV := hI.validIn_of_models M
      let _ := hV.quotientStructure
      have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
      let _ := commSemiringOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      let _ := linearOrderOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      let _ := compatibleArithmeticOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      varOddCodeF.Realize Empty.elim ![hV.proj tm, hV.proj t])
    (henv : ∃! x : M, (extSeqFormula I β).Realize Empty.elim ![x, tm, env]) :
    (seqTermValF L I β).Realize Empty.elim ![t, env, val] ↔
      (extSeqFormula I β).Realize Empty.elim ![val, tm, env] := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q; have hIM := hV.interprets_quotient
  obtain ⟨v₀, _, hv₀, hv₀u, _, hcell₀⟩ :=
    exists_termCell_of_mem_seqCutTerm hI hSeq ht_cut env
  obtain ⟨v', hv', hvar', hcase⟩ := hcell₀.1 ⟨hV.proj tm, hvar⟩
  have hveq : hV.proj v' = hV.proj tm := varOddCodeF_inj_of_paMinus hvar' hvar
  have hcongr : ∀ x : M, (extSeqFormula I β).Realize Empty.elim ![x, v', env] ↔
      (extSeqFormula I β).Realize Empty.elim ![x, tm, env] := fun x ↦
    realize_extSeqFormula_congr hIM hv' htm hveq
  have hu' : ∃! x : M, (extSeqFormula I β).Realize Empty.elim ![x, v', env] :=
    (existsUnique_congr hcongr).mpr henv
  rcases hcase with ⟨_, he'⟩ | ⟨hnu, _⟩
  · have hv₀_env : (extSeqFormula I β).Realize Empty.elim ![v₀, tm, env] :=
      (hcongr v₀).mp he'
    obtain ⟨x, _, hxu⟩ := henv
    have hv₀x : v₀ = x := hxu v₀ hv₀_env
    have huniq_val : (seqTermValF L I β).Realize Empty.elim ![t, env, val] ↔ val = v₀ :=
      ⟨fun hv ↦ hv₀u val hv, fun hv ↦ hv ▸ hv₀⟩
    rw [huniq_val]
    exact ⟨fun hv ↦ hv ▸ hv₀_env, fun hv ↦ (hxu val hv).trans hv₀x.symm⟩
  · exact absurd hu' hnu

/-- Function-symbol evaluation clause for `seqTermValF` on `seqCutTerm`. -/
theorem seqTermValF_func_of_mem_seqCutTerm {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {n : ℕ} (f : L.Functions n) {t argsm env val : M} (am : Fin n → M)
    (ht_cut : (seqCutTerm L I β hI hSeq).Realize Empty.elim ![t])
    (ham : ∀ i : Fin n, am i ∈ I.domSet M)
    (hfunc : let hV := hI.validIn_of_models M
      let _ := hV.quotientStructure
      have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
      let _ := commSemiringOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      let _ := linearOrderOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      let _ := compatibleArithmeticOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      funcCodeF.Realize Empty.elim
        ![evalNumeral _ n, evalNumeral _ (ComputableLanguage.encodeFunc f), hV.proj argsm,
          hV.proj t])
    (hlist : let hV := hI.validIn_of_models M
      let _ := hV.quotientStructure
      have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
      let _ := commSemiringOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      let _ := linearOrderOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      let _ := compatibleArithmeticOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      (listCodeFormula n).Realize Empty.elim
        (Fin.cons (hV.proj argsm) (fun i ↦ hV.proj (am i)))) :
    ((∀ i : Fin n, (seqCutTerm L I β hI hSeq).Realize Empty.elim ![am i]) ∧
      ((seqTermValF L I β).Realize Empty.elim ![t, env, val] ↔
        ∃ y : Fin n → M,
          (∀ i : Fin n, (seqTermValF L I β).Realize Empty.elim ![am i, env, y i]) ∧
          val = Structure.funMap f y)) := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q; have hIM := hV.interprets_quotient
  have hlt_args := funcCodeF_lt_of_paMinus hfunc
  have ha_lt : ∀ i : Fin n, hV.proj (am i) < hV.proj t := fun i ↦
    (listCodeFormula_lt_of_paMinus hlist i).trans hlt_args
  have ha_cut : ∀ i : Fin n, (seqCutTerm L I β hI hSeq).Realize Empty.elim ![am i] := fun i ↦
    seqCutTerm_downward_of_lt hI hSeq ht_cut (ham i) (ha_lt i)
  refine ⟨ha_cut, ?_⟩
  obtain ⟨v₀, w, hv₀, hv₀u, htbl, hcell₀⟩ :=
    exists_termCell_of_mem_seqCutTerm hI hSeq ht_cut env
  obtain ⟨args', a', y₀, _, ha', hfunc', hlist', hext', hval₀⟩ :=
    hcell₀.2.1 n f ⟨hV.proj argsm, fun i ↦ hV.proj (am i), hfunc, hlist⟩
  have hargs_eq := (taggedTripleCodeF_inj_of_paMinus hfunc hfunc').2.2.2
  have ha_eq : (fun i ↦ hV.proj (am i)) = (fun i ↦ hV.proj (a' i)) :=
    listCodeFormula_inj_of_paMinus (hargs_eq ▸ hlist) hlist'
  have hy₀_eval :
      ∀ i : Fin n, (seqTermValF L I β).Realize Empty.elim ![am i, env, y₀ i] := fun i ↦ by
    have ha'_tbl : IsTermTable L (I := I) (β := β) hV.proj (a' i) env w :=
      ⟨ha' i, fun x hx hle ↦ htbl.2 x hx ((relMap_le _).mpr <|
        ((relMap_le ![hV.proj x, hV.proj (a' i)]).mp hle).trans
          ((congrFun ha_eq i ▸ (ha_lt i).le)))⟩
    exact (seqTermValF_congr hIM (ha' i) (ham i) (congrFun ha_eq.symm i) env (y₀ i)).mp
      ((realize_seqTermValF_iff hIM (a' i) env (y₀ i)).mpr ⟨ha' i, w, ha'_tbl, hext' i⟩)
  have hy_uniq : ∀ (y : Fin n → M),
      (∀ i : Fin n, (seqTermValF L I β).Realize Empty.elim ![am i, env, y i]) →
        y = y₀ := fun y hy ↦
    funext fun i ↦ by
      obtain ⟨_, _, huniq⟩ := seqTermValF_existsUnique_of_mem_seqCutTerm hI hSeq (ha_cut i) env
      exact (huniq (y i) (hy i)).trans (huniq (y₀ i) (hy₀_eval i)).symm
  constructor
  · intro hv
    exact ⟨y₀, hy₀_eval, (hv₀u val hv).trans hval₀⟩
  · rintro ⟨y, hy, rfl⟩
    rw [hy_uniq y hy, ← hval₀]
    exact hv₀

/-- Any domain element `cm ∈ I.domSet M` projecting to a standard numeral belongs to
`seqCutTerm L I β hI hSeq`. -/
theorem seqCutTerm_realize_of_proj_eq {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] (c : ℕ) {cm : M} (hcm : cm ∈ I.domSet M)
    (hπc : (hI.validIn_of_models M).proj cm =
      @evalNumeral _ (hI.validIn_of_models M).quotientStructure c) :
    (seqCutTerm L I β hI hSeq).Realize Empty.elim ![cm] := by
  let hV := hI.validIn_of_models M
  let _ : Language.arithmetic.Structure (I.InterpretedQuotient M hV.equivalence) :=
    hV.quotientStructure
  have hCut := isDefinableCut_seqCutTerm L I β hI hSeq
  obtain ⟨cm', hcm', hπcm', hcm'_cut⟩ := hCut.evalNumeral_mem hI M c
  have hextM := (I.realize_extensionalitySentence_iff M _).mp (hCut.1.realize_sentence M)
  exact (hextM cm' cm hcm' hcm ((hV.interprets_quotient.eqFormula_iff hcm' hcm).mpr
    (hπcm'.trans hπc.symm))).mp hcm'_cut

/-- On numeral `0`, `seqTermValF` evaluates to `env`. -/
theorem seqTermValF_zero_evalNumeral {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) (M : Type w) [Nonempty M] [L.Structure M]
    [M ⊨ T] (cm env v : M) (hcm : cm ∈ I.domSet M)
    (hπc : (hI.validIn_of_models M).proj cm =
      @evalNumeral _ (hI.validIn_of_models M).quotientStructure 0) :
    (seqTermValF L I β).Realize Empty.elim ![cm, env, v] ↔ v = env := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q; have _ := canonicallyOrderedAddOfPaMinus Q
  have hcm_cut := seqCutTerm_realize_of_proj_eq hI hSeq 0 hcm hπc
  have hπ0 : hV.proj cm = 0 := hπc.trans (evalNumeral_zero Q)
  obtain ⟨v₀, _, hv₀, hv₀u, _, hcell₀⟩ :=
    exists_termCell_of_mem_seqCutTerm hI hSeq hcm_cut env
  have hv₀_env : v₀ = env := hcell₀.2.2
    ⟨fun ⟨x, hx⟩ ↦ varOddCodeF_ne_zero_of_paMinus hx hπ0,
     by
       rintro ⟨n, f, args, _, hf, _⟩
       exact not_le_of_gt (hπ0 ▸ funcCodeF_lt_of_paMinus hf) zero_le⟩
  subst hv₀_env
  exact ⟨fun hv ↦ hv₀u v hv, fun hv ↦ hv ▸ hv₀⟩

/-- On every standard term `t : L.Term (Empty ⊕ Fin k)` and environment `env` coding
`xs : Fin k → M`, `seqTermValF` evaluates `encodeTerm t` to
`t.realize (Sum.elim Empty.elim xs)`. -/
theorem seqTermValF_encodeTerm_iff {L : Language.{0, 0}} [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) (M : Type w) [Nonempty M] [L.Structure M]
    [M ⊨ T] {k : ℕ} (env : M) (xs : Fin k → M)
    (henv : ∀ j : Fin k, ∀ jm ∈ I.domSet M,
      (hI.validIn_of_models M).proj jm =
        @evalNumeral _ (hI.validIn_of_models M).quotientStructure j.1 →
      ∀ y : M, (extSeqFormula I β).Realize Empty.elim ![y, jm, env] ↔ y = xs j)
    (t : L.Term (Empty ⊕ Fin k)) (cm : M) (hcm : cm ∈ I.domSet M)
    (hπc : (hI.validIn_of_models M).proj cm =
      @evalNumeral _ (hI.validIn_of_models M).quotientStructure (encodeTerm t)) (v : M) :
    (seqTermValF L I β).Realize Empty.elim ![cm, env, v] ↔
      v = t.realize (Sum.elim Empty.elim xs) := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q; have hIM := hV.interprets_quotient
  induction t generalizing cm v with
  | var x =>
    rcases x with e | j
    · exact e.elim
    · have hcm_cut := seqCutTerm_realize_of_proj_eq hI hSeq _ hcm hπc
      obtain ⟨jm, hjm, hπj⟩ := hIM.surjOn_dom (evalNumeral Q j.1)
      have hvar : varOddCodeF.Realize Empty.elim ![hV.proj jm, hV.proj cm] := by
        rw [hπj, hπc, evalNumeral_eq_natCast, evalNumeral_eq_natCast, encodeTerm_var,
          encode_inr_fin]
        exact varOddCodeF_natCast_paMinus j.1
      have hj_env : ∀ y : M, (extSeqFormula I β).Realize Empty.elim ![y, jm, env] ↔ y = xs j :=
        henv j jm hjm hπj
      have hu : ∃! y : M, (extSeqFormula I β).Realize Empty.elim ![y, jm, env] :=
        ⟨xs j, (hj_env (xs j)).mpr rfl, fun y hy ↦ (hj_env y).mp hy⟩
      rw [seqTermValF_var_of_mem_seqCutTerm hI hSeq hcm_cut hjm hvar hu, hj_env v]
      rfl
  | @func n f ts ih =>
    have hcm_cut := seqCutTerm_realize_of_proj_eq hI hSeq _ hcm hπc
    let argsNat : ℕ := Encodable.encode (List.ofFn fun i : Fin n ↦ encodeTerm (ts i))
    obtain ⟨argsm, _, hπargs⟩ := hIM.surjOn_dom (evalNumeral Q argsNat)
    choose am ham hπam using fun i : Fin n ↦ hIM.surjOn_dom (evalNumeral Q (encodeTerm (ts i)))
    have hfunc : funcCodeF.Realize Empty.elim
        ![evalNumeral Q n, evalNumeral Q (ComputableLanguage.encodeFunc f),
          hV.proj argsm, hV.proj cm] := by
      rw [hπargs, hπc]
      simp only [evalNumeral_eq_natCast, encodeTerm_func]
      exact funcCodeF_natCast_paMinus n (ComputableLanguage.encodeFunc f) argsNat
    have hlist : (listCodeFormula n).Realize Empty.elim
        (Fin.cons (hV.proj argsm) (fun i ↦ hV.proj (am i))) := by
      rw [hπargs]
      simp only [hπam, evalNumeral_eq_natCast]
      exact listCodeFormula_natCast_paMinus (fun i ↦ encodeTerm (ts i))
    obtain ⟨_, heq⟩ :=
      seqTermValF_func_of_mem_seqCutTerm hI hSeq f am hcm_cut ham hfunc hlist
    rw [heq, Term.realize_func]
    constructor
    · rintro ⟨y, hy, rfl⟩
      congr 1; ext i; exact (ih i (am i) (ham i) (hπam i) (y i)).mp (hy i)
    · rintro rfl
      exact ⟨fun i ↦ (ts i).realize (Sum.elim Empty.elim xs),
        fun i ↦ (ih i (am i) (ham i) (hπam i) _).mpr rfl, rfl⟩

section NontrivialWitnesses

/-- Positive and negative `[Nontrivial]` witnesses for `varOddCodeF` on `ℕ`: `varCode 3`
satisfies `varOddCodeF` at variable `1`, whereas `0` does not. -/
theorem varOddCodeF_nat_witness :
    Nontrivial ℕ ∧
      varOddCodeF.Realize Empty.elim ![(1 : ℕ), varCode 3] ∧
      ¬ varOddCodeF.Realize Empty.elim ![(1 : ℕ), 0] := by
  refine ⟨inferInstance, (realize_varOddCodeF_nat 1 (varCode 3)).mpr rfl, ?_⟩
  rw [realize_varOddCodeF_nat, varCode_def]
  decide

/-- Positive `[Nontrivial]` witness for `seqCutTerm` on `ℕ` over `peanoTheory`: every standard
numeral has a representative satisfying `seqCutTerm`. -/
theorem seqCutTerm_nat_witness :
    Nontrivial ℕ ∧ ℕ ⊨ peanoTheory ∧
      ∃ (I : Language.arithmetic.SyntacticInterpretation Language.arithmetic)
        (β : Language.arithmetic.BoundedFormula Empty 3)
        (hI : peanoTheory.InterpretsVia paMinusTheory I)
        (hSeq : peanoTheory ⊨ᵇ pudlakSeqExtensionSentence I β),
      ∀ n : ℕ, ∃ cm ∈ I.domSet ℕ,
        (seqCutTerm Language.arithmetic I β hI hSeq).Realize Empty.elim ![cm] ∧
        let hV := hI.validIn_of_models ℕ
        let _ := hV.quotientStructure
        hV.proj cm = @evalNumeral _ hV.quotientStructure n := by
  obtain ⟨I₀, β, hSeq₀⟩ := FirstOrder.Arithmetic.peanoTheory_isSequential
  let I := I₀.restrictCut I₀.paCutFormula
  have hI : peanoTheory.InterpretsVia paMinusTheory I :=
    hSeq₀.interpretsVia_robinsonQ.restrictCut_paCut
  have hSeq : peanoTheory ⊨ᵇ pudlakSeqExtensionSentence I β := hSeq₀.restrictCut_paCut.2
  let hV := hI.validIn_of_models ℕ
  let _ := hV.quotientStructure
  refine ⟨inferInstance, inferInstance, I, β, hI, hSeq, fun n ↦ ?_⟩
  obtain ⟨cm, hcm, hπ⟩ := hV.interprets_quotient.surjOn_dom (evalNumeral _ n)
  exact ⟨cm, hcm, seqCutTerm_realize_of_proj_eq hI hSeq n hcm hπ, hπ⟩

/-- Positive and negative `[Nontrivial]` witnesses for `seqTermValF` on `ℕ` over `peanoTheory`:
for the closed arithmetic term `1 + 1`, `seqTermValF` evaluates its code under `0` to `2`
and refutes `3`. -/
theorem seqTermValF_nat_witness :
    Nontrivial ℕ ∧ ℕ ⊨ peanoTheory ∧
      ∃ (I : Language.arithmetic.SyntacticInterpretation Language.arithmetic)
        (β : Language.arithmetic.BoundedFormula Empty 3),
        peanoTheory.InterpretsVia paMinusTheory I ∧
        peanoTheory ⊨ᵇ pudlakSeqExtensionSentence I β ∧
        ∃ cm ∈ I.domSet ℕ,
          (seqTermValF Language.arithmetic I β).Realize Empty.elim ![cm, 0, 2] ∧
          ¬ (seqTermValF Language.arithmetic I β).Realize Empty.elim ![cm, 0, 3] := by
  obtain ⟨I₀, β, hSeq₀⟩ := FirstOrder.Arithmetic.peanoTheory_isSequential
  let I := I₀.restrictCut I₀.paCutFormula
  have hI : peanoTheory.InterpretsVia paMinusTheory I :=
    hSeq₀.interpretsVia_robinsonQ.restrictCut_paCut
  have hSeq : peanoTheory ⊨ᵇ pudlakSeqExtensionSentence I β := hSeq₀.restrictCut_paCut.2
  let hV := hI.validIn_of_models ℕ
  let _ := hV.quotientStructure
  let t : Language.arithmetic.Term (Empty ⊕ Fin 0) := 1 + 1
  obtain ⟨cm, hcm, hπ⟩ := hV.interprets_quotient.surjOn_dom (evalNumeral _ (encodeTerm t))
  have heval := seqTermValF_encodeTerm_iff hI hSeq ℕ (0 : ℕ) Fin.elim0
    (fun j ↦ j.elim0) t cm hcm hπ
  have htval : t.realize (Sum.elim Empty.elim (Fin.elim0 : Fin 0 → ℕ)) = 2 := by simp [t]
  refine ⟨inferInstance, inferInstance, I, β, hI, hSeq, cm, hcm, (heval 2).mpr htval.symm, ?_⟩
  rw [heval 3, htval]; decide

end NontrivialWitnesses

end TermCut

end FirstOrder.Language
