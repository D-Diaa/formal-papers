module

public import PaperLib.ModelTheory.SequentialTheory.ArithDelta0Table
public import PaperLib.ModelTheory.SequentialTheory.ArithTermEval
public import PaperLib.ModelTheory.SequentialTheory.Hierarchy

import TauCeti.ModelTheory.Semantics

/-!
# Uniform $\Delta_0$-Satisfaction in $\mathrm{I}\Delta_0 + \mathsf{Exp}$

This module defines the uniform $\Sigma_1$ $\Delta_0$-satisfaction formula `arithDelta0SatFormula`
over `Language.arithmetic` and proves its correctness (`realize_arithDelta0SatFormula_iff`) inside
any compatible model of `FirstOrder.Arithmetic.iDelta0ExpTheory`. Completeness of bounded
$\Delta_0$-satisfaction tables (`exists_bdDelta0SatTable_of_isOrderDelta0`) is proved without
$\Sigma_1$-collection by bounded $\Delta_0$-induction (`realize_delta0_induction`) concatenating
evaluation tables along bounded quantifier ranges.

## Main declarations

- `FirstOrder.Arithmetic.delta0BoundDeg`, `FirstOrder.Arithmetic.delta0Depth`,
  `FirstOrder.Arithmetic.delta0MaxLen`:
  syntactic degree, quantifier-nesting depth, and table-length bounds for bounded formulas.
- `FirstOrder.Arithmetic.arithDelta0SatFormula`,
  `FirstOrder.Arithmetic.arithDelta0SatFormula_def`,
  `FirstOrder.Arithmetic.isOrderSigma1_arithDelta0SatFormula`:
  uniform $\Sigma_1$ $\Delta_0$-satisfaction formula over `IsArithEnv` environments.
- `FirstOrder.Arithmetic.realize_arithDelta0SatFormula_iff`:
  uniform $\Delta_0$-satisfaction equivalence in models of `iDelta0ExpTheory`.
- `FirstOrder.Arithmetic.realize_arithDelta0SatFormula_bot_iff`:
  refutation of code `0` (`⊥`) under any `IsArithEnv` environment.
- `FirstOrder.Arithmetic.nat_realize_arithDelta0SatFormula_bdAll`,
  `FirstOrder.Arithmetic.nat_not_realize_arithDelta0SatFormula_bot`:
  `[Nontrivial]` positive and negative witnesses on `ℕ`.
-/

@[expose] public section

namespace FirstOrder.Arithmetic

open FirstOrder FirstOrder.Language Structure BoundedFormula

/-! ### 1. Syntactic Degree, Depth, and Table-Length Bounds -/

section SyntacticBounds

/-- Syntactic value-bound degree for bounded formulas in `Language.arithmetic`. -/
def delta0BoundDeg : ∀ {k : ℕ}, Language.arithmetic.BoundedFormula Empty k → ℕ
  | _, .falsum => 1
  | _, .equal t₁ t₂ => max (termBoundDeg t₁) (termBoundDeg t₂)
  | _, .rel (l := l) _ ts =>
    if hl : l = 2 then
      max (termBoundDeg (ts ⟨0, hl ▸ by decide⟩))
        (termBoundDeg (ts ⟨1, hl ▸ by decide⟩))
    else 1
  | _, .imp φ₁ φ₂ => max (delta0BoundDeg φ₁) (delta0BoundDeg φ₂)
  | _, .all θ => (delta0BoundDeg θ + 1) * (delta0BoundDeg θ + 1)

@[simp]
theorem delta0BoundDeg_falsum {k : ℕ} :
    delta0BoundDeg (falsum : Language.arithmetic.BoundedFormula Empty k) = 1 :=
  rfl

theorem delta0BoundDeg_bot {k : ℕ} :
    delta0BoundDeg (⊥ : Language.arithmetic.BoundedFormula Empty k) = 1 :=
  rfl

@[simp]
theorem delta0BoundDeg_equal {k : ℕ} (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    delta0BoundDeg (equal t₁ t₂) = max (termBoundDeg t₁) (termBoundDeg t₂) :=
  rfl

@[simp]
theorem delta0BoundDeg_rel2 {k : ℕ} (R : Language.arithmetic.Relations 2)
    (ts : Fin 2 → Language.arithmetic.Term (Empty ⊕ Fin k)) :
    delta0BoundDeg (rel R ts) = max (termBoundDeg (ts 0)) (termBoundDeg (ts 1)) := by
  simp [delta0BoundDeg]

@[simp]
theorem delta0BoundDeg_imp {k : ℕ} (φ₁ φ₂ : Language.arithmetic.BoundedFormula Empty k) :
    delta0BoundDeg (φ₁.imp φ₂) = max (delta0BoundDeg φ₁) (delta0BoundDeg φ₂) :=
  rfl

@[simp]
theorem delta0BoundDeg_all {k : ℕ} (θ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    delta0BoundDeg θ.all = (delta0BoundDeg θ + 1) * (delta0BoundDeg θ + 1) :=
  rfl

lemma delta0BoundDeg_pos {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k) :
    1 ≤ delta0BoundDeg φ := by
  induction φ with
  | falsum => exact le_rfl
  | equal t₁ _ => exact (termBoundDeg_pos t₁).trans (le_max_left _ _)
  | rel _ ts =>
    dsimp [delta0BoundDeg]; split_ifs
    · exact (termBoundDeg_pos _).trans (le_max_left _ _)
    · exact le_rfl
  | imp _ _ ih₁ _ => exact ih₁.trans (le_max_left _ _)
  | all _ _ => exact (by omega : 1 ≤ _ + 1).trans (Nat.le_mul_self _)

private lemma termBoundDeg_relabel {k m : ℕ} (g : Empty ⊕ Fin k → Empty ⊕ Fin m)
    (t : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    termBoundDeg (t.relabel g) = termBoundDeg t := by
  induction t with
  | var _ => rfl
  | func _ ts ih =>
    simp only [Term.relabel, termBoundDeg_func_def]
    split_ifs <;> simp [ih]

@[simp]
theorem delta0BoundDeg_not {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k) :
    delta0BoundDeg (∼φ) = delta0BoundDeg φ :=
  max_eq_left (delta0BoundDeg_pos φ)

@[simp]
theorem delta0BoundDeg_bdAllLe {k : ℕ} (t : Language.arithmetic.Term (Empty ⊕ Fin k))
    (ψ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    delta0BoundDeg (bdAllLe t ψ) =
      (max (termBoundDeg t) (delta0BoundDeg ψ) + 1) *
        (max (termBoundDeg t) (delta0BoundDeg ψ) + 1) := by
  rw [bdAllLe_def, delta0BoundDeg_all, delta0BoundDeg_imp, Term.le, Relations.boundedFormula₂,
    Relations.boundedFormula, delta0BoundDeg_rel2]
  simp [termBoundDeg_relabel, max_eq_right (termBoundDeg_pos t)]

@[simp]
theorem delta0BoundDeg_bdExLe {k : ℕ} (t : Language.arithmetic.Term (Empty ⊕ Fin k))
    (ψ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    delta0BoundDeg (bdExLe t ψ) =
      (max (termBoundDeg t) (delta0BoundDeg ψ) + 1) *
        (max (termBoundDeg t) (delta0BoundDeg ψ) + 1) := by
  have hinf : ∀ a b : Language.arithmetic.BoundedFormula Empty (k + 1),
      delta0BoundDeg (a ⊓ b) = max (delta0BoundDeg a) (delta0BoundDeg b) :=
    fun a b ↦ by change delta0BoundDeg (∼(a.imp (∼b))) = _; simp
  rw [bdExLe_def, BoundedFormula.ex, delta0BoundDeg_not, delta0BoundDeg_all, delta0BoundDeg_not,
    hinf, Term.le, Relations.boundedFormula₂, Relations.boundedFormula, delta0BoundDeg_rel2]
  simp [termBoundDeg_relabel, max_eq_right (termBoundDeg_pos t)]

/-- Quantifier-nesting depth of bounded formulas in `Language.arithmetic`. -/
def delta0Depth : ∀ {k : ℕ}, Language.arithmetic.BoundedFormula Empty k → ℕ
  | _, .falsum | _, .equal _ _ | _, .rel _ _ => 0
  | _, .imp φ₁ φ₂ => max (delta0Depth φ₁) (delta0Depth φ₂)
  | _, .all θ => delta0Depth θ + 1

@[simp]
theorem delta0Depth_bdAllLe {k : ℕ} (t : Language.arithmetic.Term (Empty ⊕ Fin k))
    (ψ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    delta0Depth (bdAllLe t ψ) = delta0Depth ψ + 1 := by
  rw [bdAllLe_def, delta0Depth, delta0Depth]; rfl

@[simp]
theorem delta0Depth_bdExLe {k : ℕ} (t : Language.arithmetic.Term (Empty ⊕ Fin k))
    (ψ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    delta0Depth (bdExLe t ψ) = delta0Depth ψ + 1 := by
  have hnot : ∀ {n : ℕ} (a : Language.arithmetic.BoundedFormula Empty n),
      delta0Depth (∼a) = delta0Depth a :=
    fun a ↦ max_eq_left (Nat.zero_le _)
  have hinf : ∀ (a b : Language.arithmetic.BoundedFormula Empty (k + 1)),
      delta0Depth (a ⊓ b) = max (delta0Depth a) (delta0Depth b) := fun a b ↦ by
    change delta0Depth (∼(a.imp (∼b))) = _
    rw [hnot]; change max (delta0Depth a) (delta0Depth (∼b)) = _; rw [hnot]
  rw [bdExLe_def, BoundedFormula.ex, hnot, delta0Depth, hnot, hinf,
    Term.le, Relations.boundedFormula₂, Relations.boundedFormula]
  exact congrArg (· + 1) (Nat.zero_max _)

/-- Upper bound on the satisfaction-table length for bounded formulas in `Language.arithmetic`. -/
def delta0MaxLen {M : Type*} [CommSemiring M] (B : M) :
    ∀ {k : ℕ}, Language.arithmetic.BoundedFormula Empty k → M
  | _, .falsum | _, .equal _ _ | _, .rel _ _ => 1
  | _, .imp φ₁ φ₂ => delta0MaxLen B φ₁ + delta0MaxLen B φ₂ + 1
  | _, .all θ => B * delta0MaxLen B θ + 1

private lemma delta0MaxLen_bdAllLe {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ paMinusTheory] (B : M) {k : ℕ}
    (t : Language.arithmetic.Term (Empty ⊕ Fin k))
    (ψ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    delta0MaxLen B ψ * B + 1 ≤ delta0MaxLen B (bdAllLe t ψ) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rw [bdAllLe_def, mul_comm, Term.le, Relations.boundedFormula₂, Relations.boundedFormula]
  dsimp only [delta0MaxLen]
  have h1 : delta0MaxLen B ψ ≤ 1 + delta0MaxLen B ψ + 1 :=
    le_add_self.trans le_self_add
  exact add_le_add (mul_le_mul_of_nonneg_left h1 zero_le) le_rfl

private lemma delta0MaxLen_bdExLe {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ paMinusTheory] (B : M) {k : ℕ}
    (t : Language.arithmetic.Term (Empty ⊕ Fin k))
    (ψ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    delta0MaxLen B ψ * B + 1 ≤ delta0MaxLen B (bdExLe t ψ) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have hnot : ∀ {n : ℕ} (a : Language.arithmetic.BoundedFormula Empty n),
      delta0MaxLen B a ≤ delta0MaxLen B (∼a) := fun a ↦ by
    change delta0MaxLen B a ≤ delta0MaxLen B (a.imp ⊥)
    dsimp only [delta0MaxLen]
    exact le_self_add.trans le_self_add
  have hinf_r : ∀ (a b : Language.arithmetic.BoundedFormula Empty (k + 1)),
      delta0MaxLen B b ≤ delta0MaxLen B (a ⊓ b) := fun a b ↦ by
    change delta0MaxLen B b ≤ delta0MaxLen B (∼(a.imp (∼b)))
    have hmid : delta0MaxLen B (∼b) ≤ delta0MaxLen B (a.imp (∼b)) := by
      dsimp only [delta0MaxLen]; exact le_add_self.trans le_self_add
    exact (hnot b).trans (hmid.trans (hnot _))
  let leAtom := (Term.var (Sum.inr (Fin.last k))).le (t.relabel (Sum.map id Fin.castSucc))
  rw [bdExLe_def, mul_comm, BoundedFormula.ex]
  have hall : B * delta0MaxLen B ψ + 1 ≤ delta0MaxLen B ((∼(leAtom ⊓ ψ)).all) := by
    change B * delta0MaxLen B ψ + 1 ≤ B * delta0MaxLen B (∼(leAtom ⊓ ψ)) + 1
    exact add_le_add (mul_le_mul_of_nonneg_left ((hinf_r leAtom ψ).trans (hnot _)) zero_le) le_rfl
  exact hall.trans (hnot _)

private lemma termTableLen_le_encodeTerm {k : ℕ}
    (t : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    termTableLen t ≤ Language.encodeTerm t := by
  have hpair_ge : ∀ a b : ℕ, a + b ≤ Nat.pair a b := fun a b ↦ by
    have := Nat.unpair_add_le (Nat.pair a b); rwa [Nat.unpair_pair] at this
  induction t with
  | var v =>
    rcases v with e | i
    · exact e.elim
    · simp only [termTableLen_var, Language.encodeTerm_var, Language.varCode_def]
      have := hpair_ge 0 (Encodable.encode (Sum.inr i : Empty ⊕ Fin k))
      have : Encodable.encode (Sum.inr i : Empty ⊕ Fin k) = 2 * i.val + 1 := rfl
      omega
  | @func l f ts ih =>
    have hbin : ∀ (g : Language.arithmetic.Functions 2)
        (us : Fin 2 → Language.arithmetic.Term (Empty ⊕ Fin k)),
        termTableLen (us 0) ≤ Language.encodeTerm (us 0) →
        termTableLen (us 1) ≤ Language.encodeTerm (us 1) →
        termTableLen (us 0) + termTableLen (us 1) + 1 ≤
          Language.encodeTerm (Term.func g us) := fun g us ih0 ih1 ↦ by
      rw [Language.encodeTerm_func, Language.funcCode_def]
      have hof : (List.ofFn fun i : Fin 2 ↦ Language.encodeTerm (us i)) =
          [Language.encodeTerm (us 0), Language.encodeTerm (us 1)] := by
        simp only [List.ofFn_succ, List.ofFn_zero]; rfl
      rw [hof]
      set a := Language.encodeTerm (us 0); set b := Language.encodeTerm (us 1)
      set fg := ComputableLanguage.encodeFunc g
      set enc := Encodable.encode [a, b]
      have hlist : enc = Nat.pair a (Nat.pair b 0 + 1) + 1 := rfl
      have h1 := hpair_ge b 0
      have h2 := hpair_ge a (Nat.pair b 0 + 1)
      have h3 := hpair_ge fg enc
      have h4 := hpair_ge 2 (Nat.pair fg enc)
      have h5 := hpair_ge 1 (Nat.pair 2 (Nat.pair fg enc))
      omega
    have hconst : ∀ (g : Language.arithmetic.Functions 0)
        (us : Fin 0 → Language.arithmetic.Term (Empty ⊕ Fin k)),
        1 ≤ Language.encodeTerm (Term.func g us) := fun g us ↦ by
      rw [Language.encodeTerm_func, Language.funcCode_def]
      set rest := Nat.pair 0 (Nat.pair (ComputableLanguage.encodeFunc g)
        (Encodable.encode (List.ofFn fun i ↦ Language.encodeTerm (us i))))
      have := hpair_ge 1 rest
      omega
    rcases f with f_sr | f_ord
    · cases f_sr with
      | zero => rw [termTableLen_func_zero]; exact hconst zeroFunc ts
      | one => rw [termTableLen_func_one]; exact hconst oneFunc ts
      | add => rw [termTableLen_func_add]; exact hbin addFunc ts (ih 0) (ih 1)
      | mul => rw [termTableLen_func_mul]; exact hbin mulFunc ts (ih 0) (ih 1)
    · exact Empty.elim f_ord

private lemma encodeTerm_bdAllLe_le {k : ℕ} (t : Language.arithmetic.Term (Empty ⊕ Fin k))
    (ψ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    Language.encodeTerm t ≤ Language.encodeBoundedFormula (bdAllLe t ψ) := by
  have hle_eq : Language.encodeBoundedFormula
      ((Term.var (Sum.inr (Fin.last k))).le (t.relabel (Sum.map id Fin.castSucc))) =
      Language.relCode 2 (ComputableLanguage.encodeRel (L := Language.arithmetic) leSymb)
        (Encodable.encode [Language.varCode (2 * k + 1), Language.encodeTerm t]) :=
    encode_leAtom_last_M t
  rw [bdAllLe_def, Language.encodeBoundedFormula_all, Language.encodeBoundedFormula_imp, hle_eq]
  exact ((Language.lt_relCode_of_mem (by simp)).trans
    ((Language.lt_impCode_left _ _).trans (Language.lt_allCode _))).le

private lemma encodeTerm_bdExLe_le {k : ℕ} (t : Language.arithmetic.Term (Empty ⊕ Fin k))
    (ψ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    Language.encodeTerm t ≤ Language.encodeBoundedFormula (bdExLe t ψ) := by
  have hl : Language.encodeTerm t < Language.encodeBoundedFormula
      ((Term.var (Sum.inr (Fin.last k))).le (t.relabel (Sum.map id Fin.castSucc))) := by
    have hle_eq : Language.encodeBoundedFormula
        ((Term.var (Sum.inr (Fin.last k))).le (t.relabel (Sum.map id Fin.castSucc))) =
        Language.relCode 2 (ComputableLanguage.encodeRel (L := Language.arithmetic) leSymb)
          (Encodable.encode [Language.varCode (2 * k + 1), Language.encodeTerm t]) :=
      encode_leAtom_last_M t
    rw [hle_eq]; exact Language.lt_relCode_of_mem (by simp)
  rw [bdExLe_def, Language.encodeBoundedFormula_ex, Language.encodeBoundedFormula_inf,
    Language.exCode_def, Language.negCode_def, Language.andCode_def, Language.negCode_def]
  have h1 := hl.trans
    (Language.lt_impCode_left _ (Language.negCode (Language.encodeBoundedFormula ψ)))
  have h2 := h1.trans (Language.lt_impCode_left _ Language.falsumCode)
  have h3 := h2.trans (Language.lt_impCode_left _ Language.falsumCode)
  have h4 := h3.trans (Language.lt_allCode _)
  exact (h4.trans (Language.lt_impCode_left _ Language.falsumCode)).le

private lemma encodeBoundedFormula_bdAllLe_sub {k : ℕ}
    (t : Language.arithmetic.Term (Empty ⊕ Fin k))
    (ψ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    Language.encodeBoundedFormula ψ ≤ Language.encodeBoundedFormula (bdAllLe t ψ) := by
  rw [bdAllLe_def, Language.encodeBoundedFormula_all, Language.encodeBoundedFormula_imp]
  exact ((Language.lt_impCode_right _ _).trans (Language.lt_allCode _)).le

private lemma encodeBoundedFormula_bdExLe_sub {k : ℕ}
    (t : Language.arithmetic.Term (Empty ⊕ Fin k))
    (ψ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    Language.encodeBoundedFormula ψ ≤ Language.encodeBoundedFormula (bdExLe t ψ) := by
  rw [bdExLe_def, Language.encodeBoundedFormula_ex, Language.encodeBoundedFormula_inf,
    Language.exCode_def, Language.negCode_def, Language.andCode_def, Language.negCode_def,
    Language.negCode_def]
  set L := Language.encodeBoundedFormula
    ((Term.var (Sum.inr (Fin.last k))).le (t.relabel (Sum.map id Fin.castSucc)))
  set R := Language.encodeBoundedFormula ψ
  have h1 : R < Language.impCode R Language.falsumCode := Language.lt_impCode_left _ _
  have h2 := h1.trans (Language.lt_impCode_right L _)
  have h3 := h2.trans (Language.lt_impCode_left _ Language.falsumCode)
  have h4 := h3.trans (Language.lt_impCode_left _ Language.falsumCode)
  have h5 := h4.trans (Language.lt_allCode _)
  exact (h5.trans (Language.lt_impCode_left _ Language.falsumCode)).le

end SyntacticBounds

/-! ### 2. Completeness of Bounded $\Delta_0$-Satisfaction Tables -/

section Completeness

private lemma exists_bdTermEval_of_term {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory]
    {c d E m_env code_env m_t V B : M}
    (hw : expWitnessFormula.Realize Empty.elim ![E, pow2 E, c, d])
    (hm_envE : m_env ≤ E)
    {k : ℕ} (xs : Fin k → M) (hmk : m_env * (k : M) ≤ E)
    (henv : ∀ i : Fin k, modM (divM code_env (pow2 (m_env * (i.val : M)))) (pow2 m_env) = xs i)
    (hV : ∀ i : Fin k, xs i ≤ V) (hB2 : B * B ≤ pow2 m_t) (hmc : pow2 m_t ≤ c)
    (hmE : m_t ≤ E) (hmtB : m_t * B ≤ E)
    (t : Language.arithmetic.Term (Empty ⊕ Fin k))
    (htB : ((Language.encodeTerm t : ℕ) : M) < B) (hvB : (V + 2) ^ termBoundDeg t < B) :
    bdTermEvalFormula.Realize Empty.elim
      ![c, d, E, (k : M), m_env, code_env, ((Language.encodeTerm t : ℕ) : M),
        t.realize (Sum.elim Empty.elim xs)] ∧
    t.realize (Sum.elim Empty.elim xs) ≤ c := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have henvE : ∀ i : Fin k, m_env ≤ E ∧ m_env * (i.val : M) ≤ E ∧
      modM (divM code_env (pow2 (m_env * (i.val : M)))) (pow2 m_env) = xs i := fun i ↦
    ⟨hm_envE, (mul_le_mul_of_nonneg_left (natCast_strictMono_M i.isLt).le zero_le).trans hmk,
      henv i⟩
  have hL_lt : (termTableLen t : M) < B :=
    (natCast_strictMono_M.monotone (termTableLen_le_encodeTerm t)).trans_lt htB
  have hLE : m_t * (termTableLen t : M) ≤ E :=
    (mul_le_mul_of_nonneg_left hL_lt.le zero_le).trans hmtB
  have hL_leE : (termTableLen t : M) ≤ E := by
    have hm1 : (1 : M) ≤ m_t := by
      by_contra h0
      have hm0 : m_t = 0 := le_antisymm (Order.lt_add_one_iff.mp (by simpa using not_le.mp h0))
        zero_le
      rw [hm0, pow2_zero] at hB2
      have h1_lt_B : (1 : M) < B :=
        (one_le_of_pos_M (pow_pos (add_pos_of_nonneg_of_pos zero_le two_pos_M) _)).trans_lt hvB
      exact lt_irrefl _ (((mul_lt_mul_of_pos_left h1_lt_B zero_lt_one).trans
        (mul_lt_mul_of_pos_right h1_lt_B (zero_lt_one.trans h1_lt_B))).trans_le
        (by simpa using hB2))
    exact (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hm1 zero_le : (termTableLen t : M) ≤ m_t * _).trans hLE
  obtain ⟨code_t, hct_lt, htab, hp_t⟩ :=
    exists_bdTermTable_of_term hw xs henvE hV hB2 hmc t htB hvB hmE hLE
  have hLpos := termTableLen_pos t
  let j : M := ((termTableLen t - 1 : ℕ) : M)
  have hj_lt : j < (termTableLen t : M) := natCast_strictMono_M (by omega)
  have hj_le : m_t * j ≤ E := (mul_le_mul_of_nonneg_left hj_lt.le zero_le).trans hLE
  have hc_pow : pow2 (m_t * (termTableLen t : M)) ≤ c :=
    (pow2_mono hLE).trans (pow2_le_of_expWitness hw le_rfl).1
  let entry := modM (divM code_t (pow2 (m_t * j))) (pow2 m_t)
  have hent_le : entry ≤ c := (divMod_spec (pow2_pos m_t)).1.le.trans hmc
  have hv_le : t.realize (Sum.elim Empty.elim xs) ≤ c := (pairFormula_le_M hp_t).2.trans hent_le
  exact ⟨(realize_bdTermEvalFormula_iff hw).mpr
    ⟨m_t, hmE, (termTableLen t : M), hL_leE, code_t, hct_lt.le.trans hc_pow, j, hj_lt, entry,
      hent_le, htab, ⟨hmE, hj_le, rfl⟩, hp_t⟩, hv_le⟩

private lemma exists_bdDelta0SatTable_quant_concat {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory]
    {c d E m_env m_s L_max c₀ k_M env val_t p_k : M}
    (hw : expWitnessFormula.Realize Empty.elim ![E, pow2 E, c, d])
    (hLE : m_s * (L_max * (val_t + 1)) ≤ E)
    (hstep_x : ∀ x ≤ val_t, ∃ L_x : M, L_x ≤ L_max ∧
      ∃ code_x < pow2 (m_s * L_x),
        bdDelta0SatTableFormula.Realize Empty.elim ![c, d, E, m_env, m_s, L_x, code_x] ∧
        ∃ v_x ≤ (1 : M), ∃ j_x < L_x, tableEntryFormula.Realize Empty.elim
          ![c, d, E, m_env, m_s, L_x, code_x, j_x, c₀, k_M + 1, env + x * p_k, v_x]) :
    ∃ len_all ≤ L_max * (val_t + 1), ∃ code_all < pow2 (m_s * len_all),
      bdDelta0SatTableFormula.Realize Empty.elim ![c, d, E, m_env, m_s, len_all, code_all] ∧
      ∀ x ≤ val_t, ∃ v_x ≤ (1 : M), ∃ j' < len_all,
        tableEntryFormula.Realize Empty.elim
          ![c, d, E, m_env, m_s, len_all, code_all, j', c₀, k_M + 1, env + x * p_k, v_x] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  let Φ : Language.arithmetic.BoundedFormula Empty 12 :=
    Term.le (L := Language.arithmetic) (&11) (&9 + 1) ⟹
      bdExLe (&5 * &11) (bdExLe (&0) (
        bdExLe (&0) (
          betaRemFormula.substBound ![&0, &1, &4 * &12, &14] ⊓
          Term.lt (L := Language.arithmetic) (&13) (&14)) ⊓
        bdDelta0SatTableFormula.substBound ![&0, &1, &2, &3, &4, &12, &13] ⊓
        bdAllLe (&11) (
          Term.lt (L := Language.arithmetic) (&14) (&11) ⟹
            bdExLe 1 (bdExLe (&12) (
              Term.lt (L := Language.arithmetic) (&16) (&12) ⊓
              tableEntryFormula.substBound
                ![&0, &1, &2, &3, &4, &12, &13, &16, &6, &7 + 1, &8 + &14 * &10, &15])))))
  have hΦ_d0 : Φ.IsOrderDelta0 :=
    (isOrderDelta0_term_le_M _ _).imp (.bdExLe _ (.bdExLe _
      (((IsOrderDelta0.bdExLe _ ((isOrderDelta0_betaRemFormula.substBound _).inf
        (isOrderDelta0_term_lt_M _ _))).inf
        (isOrderDelta0_bdDelta0SatTableFormula.substBound _)).inf
        (IsOrderDelta0.bdAllLe _ ((isOrderDelta0_term_lt_M _ _).imp (.bdExLe _ (.bdExLe _
          ((isOrderDelta0_term_lt_M _ _).inf
            (isOrderDelta0_tableEntryFormula.substBound _)))))))))
  let params : Fin 11 → M := ![c, d, E, m_env, m_s, L_max, c₀, k_M, env, val_t, p_k]
  have hΦ : ∀ N : M, Φ.Realize Empty.elim (Fin.snoc params N) ↔
      N ≤ val_t + 1 →
        ∃ len_N ≤ L_max * N, ∃ code_N ≤ c,
          (∃ p_N ≤ c, betaRemFormula.Realize Empty.elim ![c, d, m_s * len_N, p_N] ∧
            code_N < p_N) ∧
          bdDelta0SatTableFormula.Realize Empty.elim ![c, d, E, m_env, m_s, len_N, code_N] ∧
          ∀ x ≤ N, x < N → ∃ v_x ≤ (1 : M), ∃ j' ≤ len_N, j' < len_N ∧
            tableEntryFormula.Realize Empty.elim
              ![c, d, E, m_env, m_s, len_N, code_N, j', c₀, k_M + 1, env + x * p_k, v_x] := by
    intro N
    have hbr : ∀ len_N code_N p_N : M,
        (betaRemFormula.substBound ![&0, &1, &4 * &12, &14]).Realize Empty.elim
          ![c, d, E, m_env, m_s, L_max, c₀, k_M, env, val_t, p_k, N, len_N, code_N, p_N] ↔
        betaRemFormula.Realize Empty.elim ![c, d, m_s * len_N, p_N] := by
      intro len_N code_N p_N; rw [realize_substBound]
      have hs : (fun i : Fin 4 ↦ (![&0, &1, &4 * &12, &14] i :
          Language.arithmetic.Term (Empty ⊕ Fin 15)).realize (Sum.elim Empty.elim
            ![c, d, E, m_env, m_s, L_max, c₀, k_M, env, val_t, p_k, N, len_N, code_N, p_N])) =
          ![c, d, m_s * len_N, p_N] := by
        ext i; fin_cases i <;> first | rfl | simp
      rw [hs]
    have htab_s : ∀ len_N code_N : M,
        (bdDelta0SatTableFormula.substBound ![&0, &1, &2, &3, &4, &12, &13]).Realize
          Empty.elim ![c, d, E, m_env, m_s, L_max, c₀, k_M, env, val_t, p_k, N, len_N, code_N] ↔
        bdDelta0SatTableFormula.Realize Empty.elim ![c, d, E, m_env, m_s, len_N, code_N] := by
      intro len_N code_N; rw [realize_substBound]
      have hs : (fun i : Fin 7 ↦ (![&0, &1, &2, &3, &4, &12, &13] i :
          Language.arithmetic.Term (Empty ⊕ Fin 14)).realize (Sum.elim Empty.elim
            ![c, d, E, m_env, m_s, L_max, c₀, k_M, env, val_t, p_k, N, len_N, code_N])) =
          ![c, d, E, m_env, m_s, len_N, code_N] := by
        ext i; fin_cases i <;> rfl
      rw [hs]
    have hte_s : ∀ len_N code_N x v_x j' : M,
        (tableEntryFormula.substBound
          ![&0, &1, &2, &3, &4, &12, &13, &16, &6, &7 + 1, &8 + &14 * &10, &15]).Realize
          Empty.elim ![c, d, E, m_env, m_s, L_max, c₀, k_M, env, val_t, p_k,
            N, len_N, code_N, x, v_x, j'] ↔
        tableEntryFormula.Realize Empty.elim
          ![c, d, E, m_env, m_s, len_N, code_N, j', c₀, k_M + 1, env + x * p_k, v_x] := by
      intro len_N code_N x v_x j'; rw [realize_substBound]
      have hs : (fun i : Fin 12 ↦ (![&0, &1, &2, &3, &4, &12, &13, &16, &6, &7 + 1,
          &8 + &14 * &10, &15] i :
          Language.arithmetic.Term (Empty ⊕ Fin 17)).realize (Sum.elim Empty.elim
            ![c, d, E, m_env, m_s, L_max, c₀, k_M, env, val_t, p_k,
              N, len_N, code_N, x, v_x, j'])) =
          ![c, d, E, m_env, m_s, len_N, code_N, j', c₀, k_M + 1, env + x * p_k, v_x] := by
        ext i; fin_cases i <;> first | rfl | simp
      rw [hs]
    simp only [Φ, params, BoundedFormula.realize_imp, Term.realize_le, realize_bdExLe,
      BoundedFormula.realize_inf, realize_bdAllLe, Term.realize_lt, realize_add, realize_one,
      realize_mul, realize_bvar_M, snoc_vecCons_M, snoc_vecEmpty_M, hbr, htab_s, hte_s, and_assoc]
    rfl
  have hbase : Φ.Realize Empty.elim (Fin.snoc params 0) := (hΦ 0).mpr fun _ ↦ by
    obtain ⟨hc0, hbr0⟩ := pow2_le_of_expWitness hw zero_le
    refine ⟨0, by simp, 0, zero_le, ⟨pow2 0, hc0, by simpa using hbr0, pow2_pos 0⟩, ?_,
      fun _ _ hx ↦ absurd hx (not_lt_of_ge zero_le)⟩
    rw [realize_bdDelta0SatTableFormula_iff]
    exact fun _ hj ↦ absurd hj (not_lt_of_ge zero_le)
  have hstep : ∀ N : M, Φ.Realize Empty.elim (Fin.snoc params N) →
      Φ.Realize Empty.elim (Fin.snoc params (N + 1)) := fun N hN ↦
      (hΦ (N + 1)).mpr fun hN1 ↦ by
    have hN_le : N ≤ val_t := (add_le_add_iff_right 1).mp hN1
    have hN_le1 : N ≤ val_t + 1 := hN_le.trans le_self_add
    obtain ⟨len_N, hlen_N, code_N, _, ⟨p_N, _, hbr_N, hcp_N⟩, htab_N, hent_N⟩ :=
      (hΦ N).mp hN hN_le1
    have hmN : m_s * len_N ≤ E :=
      (mul_le_mul_of_nonneg_left (hlen_N.trans (mul_le_mul_of_nonneg_left hN_le1 zero_le))
        zero_le).trans hLE
    rw [betaRemFormula_unique hbr_N (betaRem_of_expWitness_le hw hmN)] at hcp_N
    obtain ⟨L_x, hL_x, code_x, hcx_lt, htab_x, v_x, hv_x, j_x, hj_x, hte_x⟩ := hstep_x N hN_le
    have hlen' : len_N + L_x ≤ L_max * (N + 1) := by
      rw [mul_add, mul_one]; exact add_le_add hlen_N hL_x
    have hm' : m_s * (len_N + L_x) ≤ E :=
      (mul_le_mul_of_nonneg_left (hlen'.trans (mul_le_mul_of_nonneg_left hN1 zero_le))
        zero_le).trans hLE
    let code' := code_N + code_x * pow2 (m_s * len_N)
    have hc'_lt : code' < pow2 (m_s * (len_N + L_x)) := concat_lt_pow2 hcp_N hcx_lt
    obtain ⟨hp_le, hbr'⟩ := pow2_le_of_expWitness hw hm'
    refine ⟨len_N + L_x, hlen', code', hc'_lt.le.trans hp_le,
      ⟨pow2 (m_s * (len_N + L_x)), hp_le, hbr', hc'_lt⟩,
      bdDelta0SatTableFormula_concat hw hcp_N hm' htab_N htab_x, fun x _ hx ↦ ?_⟩
    rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp hx) with hlt | rfl
    · obtain ⟨v₀, hv₀, j', _, hj', hte'⟩ := hent_N x hlt.le hlt
      have hj'_lt : j' < len_N + L_x := hj'.trans_le le_self_add
      exact ⟨v₀, hv₀, j', hj'_lt.le, hj'_lt, tableEntryFormula_concat_lt hw hj' hte'⟩
    · have hjx_lt : len_N + j_x < len_N + L_x := add_lt_add_right hj_x len_N
      exact ⟨v_x, hv_x, len_N + j_x, hjx_lt.le, hjx_lt,
        tableEntryFormula_concat_ge hw hcp_N
          ((mul_le_mul_of_nonneg_left hjx_lt.le zero_le).trans hm') hte_x⟩
  obtain ⟨len_all, hlen_all, code_all, _, ⟨p_all, _, hbr_all, hcp_all⟩,
      htab_all, hent_all⟩ :=
    (hΦ (val_t + 1)).mp (realize_delta0_induction hΦ_d0 params hbase hstep (val_t + 1)) le_rfl
  have hm_all : m_s * len_all ≤ E :=
    (mul_le_mul_of_nonneg_left hlen_all zero_le).trans hLE
  rw [betaRemFormula_unique hbr_all (betaRem_of_expWitness_le hw hm_all)] at hcp_all
  refine ⟨len_all, hlen_all, code_all, hcp_all, htab_all, fun x hx ↦ ?_⟩
  have hx1 : x < val_t + 1 := Order.lt_add_one_iff.mpr hx
  obtain ⟨v_x, hv_x, j', _, hj', hte'⟩ := hent_all x hx1.le hx1
  exact ⟨v_x, hv_x, j', hj', hte'⟩

/-- Completeness of `bdDelta0SatTableFormula`: every `IsOrderDelta0` formula admits a valid bounded
satisfaction table evaluating to `1` if satisfied and `0` otherwise. -/
lemma exists_bdDelta0SatTable_of_isOrderDelta0 {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory]
    {c d E m_env m_t m_s B K_max : M}
    (hw : expWitnessFormula.Realize Empty.elim ![E, pow2 E, c, d])
    (h1B : (1 : M) < B) (hBm_env : B ≤ pow2 m_env) (hm_envE : m_env ≤ E)
    (hK_env : m_env * K_max ≤ E)
    (hB2 : B * B ≤ pow2 m_t) (hm_tc : pow2 m_t ≤ c) (hm_tE : m_t ≤ E)
    (hmt_len : m_t * B ≤ E)
    (hm_sc : pow2 m_s ≤ c)
    (hs_bound : ∀ c' k' env' v' : M, c' < B → k' ≤ K_max →
      env' < pow2 (m_env * k') → v' ≤ 1 →
      ∀ entry : M, quadPackFormula.Realize Empty.elim ![c', k', env', v', entry] →
      entry < pow2 m_s) :
    ∀ {k : ℕ} {φ : Language.arithmetic.BoundedFormula Empty k},
      φ.IsOrderDelta0 →
      ∀ (xs : Fin k → M) {V env : M},
        (V + 2) ^ delta0BoundDeg φ < B →
        (∀ i : Fin k, xs i ≤ V) →
        env < pow2 (m_env * (k : M)) →
        (∀ i : Fin k, modM (divM env (pow2 (m_env * (i.val : M)))) (pow2 m_env) = xs i) →
        ((Language.encodeBoundedFormula φ : ℕ) : M) < B →
        (k : M) + (delta0Depth φ : M) ≤ K_max →
        m_s * delta0MaxLen B φ ≤ E →
        ∃ L_s : M, L_s ≤ delta0MaxLen B φ ∧
          ∃ code_s < pow2 (m_s * L_s),
            bdDelta0SatTableFormula.Realize Empty.elim ![c, d, E, m_env, m_s, L_s, code_s] ∧
            ∃ j < L_s, tableEntryFormula.Realize Empty.elim
              ![c, d, E, m_env, m_s, L_s, code_s, j,
                ((Language.encodeBoundedFormula φ : ℕ) : M), (k : M), env,
                @ite _ (φ.Realize Empty.elim xs) (Classical.propDecidable _) 1 0] := by
  classical
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have hc_le : ∀ x : M, x ≤ E → x ≤ c := fun x hx ↦
    (lt_pow2 x).le.trans ((pow2_mono hx).trans (pow2_le_of_expWitness hw le_rfl).1)
  have hB_c : B ≤ c := hBm_env.trans ((pow2_mono hm_envE).trans
    (pow2_le_of_expWitness hw le_rfl).1)
  have hK_c : K_max ≤ c := by
    have hm1 : (1 : M) ≤ m_env := by
      by_contra h0
      have hm0 : m_env = 0 := le_antisymm (Order.lt_add_one_iff.mp (by simpa using not_le.mp h0))
        zero_le
      rw [hm0, pow2_zero] at hBm_env
      exact lt_irrefl _ (h1B.trans_le hBm_env)
    exact hc_le K_max ((by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hm1 zero_le : K_max ≤ m_env * K_max).trans hK_env)
  have mk_singleton : ∀ (c' k' env' v' : M),
      c' < B → k' ≤ K_max → env' < pow2 (m_env * k') → v' ≤ 1 → m_s ≤ E →
      ∃ entry < pow2 m_s,
        tableEntryFormula.Realize Empty.elim ![c, d, E, m_env, m_s, 1, entry, 0,
          c', k', env', v'] ∧
        c' ≤ c ∧ k' ≤ c ∧ env' ≤ c := fun c' k' env' v' hc hk he hv hmE ↦ by
    obtain ⟨entry, hq⟩ := exists_quadPack_M c' k' env' v'
    have hlt := hs_bound c' k' env' v' hc hk he hv entry hq
    have hdig : modM (divM entry (pow2 (m_s * 0))) (pow2 m_s) = entry := by
      rw [mul_zero, pow2_zero, divM_one_M, modM_of_lt hlt]
    have hmk_le : m_env * k' ≤ E := (mul_le_mul_of_nonneg_left hk zero_le).trans hK_env
    have he_c : env' ≤ c := he.le.trans ((pow2_mono hmk_le).trans
      (pow2_le_of_expWitness hw le_rfl).1)
    exact ⟨entry, hlt, tableEntryFormula_of_lt_entry hw hmE (by simp [zero_le.trans hmE])
      hm_sc hlt hdig hq, hc.le.trans hB_c, hk.trans hK_c, he_c⟩
  intro k φ hφ
  induction hφ with
  | @falsum k =>
    intro xs V env _ _ henv_lt _ hcB hkK hmE
    have hm_sE : m_s ≤ E := by simpa [delta0MaxLen] using hmE
    obtain ⟨entry, hent_lt, hte, _, hk_c, henv_c⟩ :=
      mk_singleton 0 (k : M) env 0 (zero_lt_one.trans h1B)
        (le_self_add.trans hkK) henv_lt zero_le hm_sE
    refine ⟨1, le_rfl, entry, by simpa [mul_one] using hent_lt, ?_, 0, zero_lt_one, ?_⟩
    · rw [realize_bdDelta0SatTableFormula_iff]; intro j hj
      obtain rfl : j = 0 := le_antisymm (Order.lt_add_one_iff.mp (by simpa using hj)) zero_le
      exact realize_bdDelta0SatStepFormula_iff.mpr
        ⟨0, zero_le, (k : M), hk_c, env, henv_c, 0, zero_le, hte,
          Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
    · have h0_eq : Language.encodeBoundedFormula
          (BoundedFormula.falsum : Language.arithmetic.BoundedFormula Empty k) = 0 := rfl
      have hfals : ¬ (BoundedFormula.falsum :
          Language.arithmetic.BoundedFormula Empty k).Realize Empty.elim xs := by
        change ¬ (⊥ : Language.arithmetic.BoundedFormula Empty k).Realize Empty.elim xs
        simp
      have hite0 : (@ite M ((BoundedFormula.falsum :
          Language.arithmetic.BoundedFormula Empty k).Realize Empty.elim xs)
          (Classical.propDecidable _) 1 0) = 0 :=
        ite_eq_right_iff.mpr (fun h ↦ absurd h hfals)
      rw [h0_eq, Nat.cast_zero, hite0]
      exact hte
  | @of_isAtomic k φ ha =>
    intro xs V env hvB hV henv_lt henv hcB hkK hmE
    have hlen1 : delta0MaxLen B φ = 1 := by
      cases ha with
      | equal t₁ t₂ => rfl
      | rel R ts => rfl
    have hm_sE : m_s ≤ E := by rw [hlen1, mul_one] at hmE; exact hmE
    have h1V : (1 : M) ≤ V + 2 := one_le_of_pos_M (add_pos_of_nonneg_of_pos zero_le two_pos_M)
    have hmk : m_env * (k : M) ≤ E :=
      (mul_le_mul_of_nonneg_left (le_self_add.trans hkK) zero_le).trans hK_env
    let v : M := @ite M (φ.Realize Empty.elim xs) (Classical.propDecidable _) 1 0
    have hv01 : v = 0 ∨ v = 1 := by dsimp [v]; split_ifs <;> simp
    have hv_le : v ≤ 1 := by dsimp [v]; split_ifs <;> simp
    obtain ⟨entry, hent_lt, hte, hc_c, hk_c, henv_c⟩ :=
      mk_singleton ((Language.encodeBoundedFormula φ : ℕ) : M) (k : M) env v
        hcB (le_self_add.trans hkK) henv_lt hv_le hm_sE
    refine ⟨1, hlen1.symm.le, entry, by simpa [mul_one] using hent_lt, ?_,
      0, zero_lt_one, hte⟩
    rw [realize_bdDelta0SatTableFormula_iff]; intro j hj
    obtain rfl : j = 0 := le_antisymm (Order.lt_add_one_iff.mp (by simpa using hj)) zero_le
    refine realize_bdDelta0SatStepFormula_iff.mpr
      ⟨_, hc_c, (k : M), hk_c, env, henv_c, v, hv_le, hte, hv01, ?_⟩
    cases ha with
    | equal t₁ t₂ =>
      have heq_code : Language.encodeBoundedFormula (t₁.bdEqual t₂) =
          Language.equalCode (Language.encodeTerm t₁) (Language.encodeTerm t₂) := by
        rw [Term.bdEqual, Language.encodeBoundedFormula_equal]
      have ht1_le :
          Language.encodeTerm t₁ ≤ Language.encodeBoundedFormula (t₁.bdEqual t₂) := by
        rw [heq_code]; exact (Language.lt_equalCode_left _ _).le
      have ht2_le :
          Language.encodeTerm t₂ ≤ Language.encodeBoundedFormula (t₁.bdEqual t₂) := by
        rw [heq_code]; exact (Language.lt_equalCode_right _ _).le
      have ht1B : ((Language.encodeTerm t₁ : ℕ) : M) < B :=
        (natCast_strictMono_M.monotone ht1_le).trans_lt hcB
      have ht2B : ((Language.encodeTerm t₂ : ℕ) : M) < B :=
        (natCast_strictMono_M.monotone ht2_le).trans_lt hcB
      have hvB' : (V + 2) ^ max (termBoundDeg t₁) (termBoundDeg t₂) < B := by
        rw [Term.bdEqual, delta0BoundDeg_equal] at hvB; exact hvB
      have hd1 : (V + 2) ^ termBoundDeg t₁ < B :=
        (pow_le_pow_right₀ h1V (le_max_left _ _)).trans_lt hvB'
      have hd2 : (V + 2) ^ termBoundDeg t₂ < B :=
        (pow_le_pow_right₀ h1V (le_max_right _ _)).trans_lt hvB'
      obtain ⟨hbe1, hv1_c⟩ := exists_bdTermEval_of_term hw hm_envE xs hmk henv hV hB2 hm_tc
        hm_tE hmt_len t₁ ht1B hd1
      obtain ⟨hbe2, hv2_c⟩ := exists_bdTermEval_of_term hw hm_envE xs hmk henv hV hB2 hm_tc
        hm_tE hmt_len t₂ ht2B hd2
      refine Or.inr (Or.inl ((realize_atomSatBranch_iff false).mpr
        ⟨_, natCast_strictMono_M.monotone ht1_le,
         _, natCast_strictMono_M.monotone ht2_le,
         _, hv1_c, _, hv2_c, ⟨isEqCodeArith_iff.mpr ⟨_, _, rfl, rfl, heq_code⟩, ?_⟩,
         hbe1, hbe2⟩))
      dsimp [v]; split_ifs with hr
      · exact ⟨fun _ ↦ hr, fun _ ↦ rfl⟩
      · exact ⟨fun h01 ↦ absurd h01 zero_ne_one, fun heq ↦ absurd heq hr⟩
    | @rel l R ts =>
      have hR_le : ∃ hl : l = 2, hl ▸ R = (leSymb : Language.arithmetic.Relations 2) := by
        rcases R with r | r
        · exact r.elim
        · cases r; exact ⟨rfl, rfl⟩
      obtain ⟨rfl, hR_eq⟩ := hR_le
      obtain rfl : R = leSymb := hR_eq
      have hrel_code : Language.encodeBoundedFormula (leSymb.boundedFormula ts) =
          Language.relCode 2 (ComputableLanguage.encodeRel (L := Language.arithmetic) leSymb)
            (Encodable.encode [Language.encodeTerm (ts 0), Language.encodeTerm (ts 1)]) := by
        rw [Relations.boundedFormula, Language.encodeBoundedFormula_rel]
        simp only [List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one]
      have ht1_le : Language.encodeTerm (ts 0) ≤
          Language.encodeBoundedFormula (leSymb.boundedFormula ts) := by
        rw [hrel_code]; exact (Language.lt_relCode_of_mem (by simp)).le
      have ht2_le : Language.encodeTerm (ts 1) ≤
          Language.encodeBoundedFormula (leSymb.boundedFormula ts) := by
        rw [hrel_code]; exact (Language.lt_relCode_of_mem (by simp)).le
      have ht1B := (natCast_strictMono_M.monotone ht1_le).trans_lt hcB
      have ht2B := (natCast_strictMono_M.monotone ht2_le).trans_lt hcB
      have hvB' : (V + 2) ^ max (termBoundDeg (ts 0)) (termBoundDeg (ts 1)) < B := by
        rw [Relations.boundedFormula, delta0BoundDeg_rel2] at hvB; exact hvB
      have hd1 := (pow_le_pow_right₀ h1V (le_max_left _ _)).trans_lt hvB'
      have hd2 := (pow_le_pow_right₀ h1V (le_max_right _ _)).trans_lt hvB'
      obtain ⟨hbe1, hv1_c⟩ := exists_bdTermEval_of_term hw hm_envE xs hmk henv hV hB2 hm_tc
        hm_tE hmt_len (ts 0) ht1B hd1
      obtain ⟨hbe2, hv2_c⟩ := exists_bdTermEval_of_term hw hm_envE xs hmk henv hV hB2 hm_tc
        hm_tE hmt_len (ts 1) ht2B hd2
      refine Or.inr (Or.inr (Or.inl ((realize_atomSatBranch_iff true).mpr
        ⟨_, natCast_strictMono_M.monotone ht1_le,
         _, natCast_strictMono_M.monotone ht2_le,
         _, hv1_c, _, hv2_c, ⟨isLeCodeArith_iff.mpr ⟨_, _, rfl, rfl, hrel_code⟩,
           ?_⟩, hbe1, hbe2⟩)))
      dsimp [v]; split_ifs with hr
      · rw [BoundedFormula.realize_rel] at hr
        exact ⟨fun _ ↦ by simpa [relMap_leSymb] using hr, fun _ ↦ rfl⟩
      · rw [BoundedFormula.realize_rel] at hr
        exact ⟨fun h01 ↦ absurd h01 zero_ne_one,
          fun hle ↦ absurd (by simpa [relMap_leSymb] using hle) hr⟩
  | @imp k φ₁ φ₂ _ _ ih₁ ih₂ =>
    intro xs V env hvB hV henv_lt henv hcB hkK hmE
    have h1V : (1 : M) ≤ V + 2 := one_le_of_pos_M (add_pos_of_nonneg_of_pos zero_le two_pos_M)
    have hv1 : (V + 2) ^ delta0BoundDeg φ₁ < B :=
      (pow_le_pow_right₀ h1V (le_max_left _ _)).trans_lt hvB
    have hv2 : (V + 2) ^ delta0BoundDeg φ₂ < B :=
      (pow_le_pow_right₀ h1V (le_max_right _ _)).trans_lt hvB
    have hc1_le :
        Language.encodeBoundedFormula φ₁ ≤ Language.encodeBoundedFormula (φ₁.imp φ₂) :=
      (Language.lt_impCode_left _ _).le
    have hc2_le :
        Language.encodeBoundedFormula φ₂ ≤ Language.encodeBoundedFormula (φ₁.imp φ₂) :=
      (Language.lt_impCode_right _ _).le
    have hk1 : (k : M) + (delta0Depth φ₁ : M) ≤ K_max :=
      (add_le_add le_rfl
        (natCast_strictMono_M.monotone (le_max_left (delta0Depth φ₁) (delta0Depth φ₂)))).trans
        hkK
    have hk2 : (k : M) + (delta0Depth φ₂ : M) ≤ K_max :=
      (add_le_add le_rfl (natCast_strictMono_M.monotone
        (le_max_right (delta0Depth φ₁) (delta0Depth φ₂)))).trans hkK
    have hm1 : m_s * delta0MaxLen B φ₁ ≤ E :=
      (mul_le_mul_of_nonneg_left (le_self_add.trans le_self_add) zero_le).trans hmE
    have hm2 : m_s * delta0MaxLen B φ₂ ≤ E :=
      (mul_le_mul_of_nonneg_left (le_add_self.trans le_self_add) zero_le).trans hmE
    have hm_sE : m_s ≤ E :=
      (le_mul_of_one_le_right zero_le
        (le_add_self : (1 : M) ≤ delta0MaxLen B (φ₁.imp φ₂))).trans hmE
    obtain ⟨L₁, hL₁, code₁, hc₁_lt, htab₁, j₁, hj₁, hte₁⟩ :=
      ih₁ xs hv1 hV henv_lt henv ((natCast_strictMono_M.monotone hc1_le).trans_lt hcB) hk1 hm1
    obtain ⟨L₂, hL₂, code₂, hc₂_lt, htab₂, j₂, hj₂, hte₂⟩ :=
      ih₂ xs hv2 hV henv_lt henv ((natCast_strictMono_M.monotone hc2_le).trans_lt hcB) hk2 hm2
    have hm12 : m_s * (L₁ + L₂) ≤ E :=
      (mul_le_mul_of_nonneg_left ((add_le_add hL₁ hL₂).trans le_self_add) zero_le).trans hmE
    have htab₁₂ := bdDelta0SatTableFormula_concat hw hc₁_lt hm12 htab₁ htab₂
    let code₁₂ := code₁ + code₂ * pow2 (m_s * L₁)
    have hc₁₂_lt : code₁₂ < pow2 (m_s * (L₁ + L₂)) := concat_lt_pow2 hc₁_lt hc₂_lt
    let v : M := if (φ₁.imp φ₂).Realize Empty.elim xs then 1 else 0
    have hv01 : v = 0 ∨ v = 1 := by dsimp [v]; split_ifs <;> simp
    have hv_le : v ≤ 1 := by dsimp [v]; split_ifs <;> simp
    obtain ⟨entry, hent_lt, hte_top0, hc_c, hk_c, henv_c⟩ :=
      mk_singleton ((Language.encodeBoundedFormula (φ₁.imp φ₂) : ℕ) : M) (k : M) env v
        hcB (le_self_add.trans hkK) henv_lt hv_le hm_sE
    obtain ⟨_, _, ⟨_, _, hdig0⟩, hq_top⟩ := (realize_tableEntryFormula_iff hw).mp hte_top0
    rw [mul_zero, pow2_zero, divM_one_M, modM_of_lt hent_lt] at hdig0; subst hdig0
    let L_s := L₁ + L₂ + 1
    let code_s := code₁₂ + entry * pow2 (m_s * (L₁ + L₂))
    have hL_s : L_s ≤ delta0MaxLen B (φ₁.imp φ₂) :=
      add_le_add (add_le_add hL₁ hL₂) le_rfl
    have hcs_lt : code_s < pow2 (m_s * L_s) :=
      concat_lt_pow2 hc₁₂_lt (by simpa [mul_one] using hent_lt)
    have hdig_top : modM (divM code_s (pow2 (m_s * (L₁ + L₂)))) (pow2 m_s) = entry := by
      have hge := digit_concat_ge (m := m_s) (L₁ := L₁ + L₂)
        (code₁ := code₁₂) (code₂ := entry) (j := 0) hc₁₂_lt
      simpa [pow2_zero, divM_one_M, modM_of_lt hent_lt] using hge
    have hte_top : tableEntryFormula.Realize Empty.elim
        ![c, d, E, m_env, m_s, L_s, code_s, L₁ + L₂,
          ((Language.encodeBoundedFormula (φ₁.imp φ₂) : ℕ) : M), (k : M), env, v] :=
      tableEntryFormula_of_lt_entry hw hm_sE hm12 hm_sc hent_lt hdig_top hq_top
    refine ⟨L_s, hL_s, code_s, hcs_lt, ?_,
      L₁ + L₂, lt_add_of_pos_right _ zero_lt_one, hte_top⟩
    rw [realize_bdDelta0SatTableFormula_iff]; intro j hj
    by_cases hj12 : j < L₁ + L₂
    · exact bdDelta0SatStepFormula_concat_lt hw hj12
        ((realize_bdDelta0SatTableFormula_iff.mp htab₁₂) j hj12)
    · obtain rfl : j = L₁ + L₂ := le_antisymm (Order.lt_add_one_iff.mp hj) (not_lt.mp hj12)
      have hj1_lt : j₁ < L₁ + L₂ := hj₁.trans_le le_self_add
      have hj2_lt : L₁ + j₂ < L₁ + L₂ := add_lt_add_right hj₂ L₁
      have hte1' := tableEntryFormula_concat_lt (L₂ := L_s) (code₂ := entry) hw hj1_lt
        (tableEntryFormula_concat_lt (L₂ := L₁ + L₂) (code₂ := code₂) hw hj₁ hte₁)
      have hte2' := tableEntryFormula_concat_lt (L₂ := L_s) (code₂ := entry) hw hj2_lt
        (tableEntryFormula_concat_ge (L₂ := L₁ + L₂) hw hc₁_lt
          ((mul_le_mul_of_nonneg_left hj2_lt.le zero_le).trans hm12) hte₂)
      refine realize_bdDelta0SatStepFormula_iff.mpr
        ⟨_, hc_c, (k : M), hk_c, env, henv_c, v, hv_le, hte_top, hv01,
          Or.inr (Or.inr (Or.inr (Or.inl (realize_impSatBranch_iff.mpr
            ⟨_, natCast_strictMono_M.monotone hc1_le,
             _, natCast_strictMono_M.monotone hc2_le,
             j₁, hj1_lt, L₁ + j₂, hj2_lt,
             _, by split_ifs <;> simp, _, by split_ifs <;> simp,
             isImpCodeArith_iff.mpr ⟨_, _, rfl, rfl, rfl⟩, hte1', hte2', ?_⟩))))⟩
      dsimp [v]
      rw [BoundedFormula.realize_imp]
      by_cases h1 : φ₁.Realize Empty.elim xs <;> by_cases h2 : φ₂.Realize Empty.elim xs <;>
        simp [h1, h2, zero_ne_one]
  | @bdAllLe k t ψ hψ ih =>
    intro xs V env hvB hV henv_lt henv hcB hkK hmE
    have h1V : (1 : M) ≤ V + 2 := one_le_of_pos_M (add_pos_of_nonneg_of_pos zero_le two_pos_M)
    have h2V : (2 : M) ≤ V + 2 := le_add_of_nonneg_left zero_le
    set Mdeg := max (termBoundDeg t) (delta0BoundDeg ψ)
    have hMpos : 1 ≤ Mdeg := (termBoundDeg_pos t).trans (le_max_left _ _)
    have hvB_sq : (V + 2) ^ ((Mdeg + 1) * (Mdeg + 1)) < B := by
      simpa [delta0BoundDeg_bdAllLe, Mdeg] using hvB
    have hdeg_t : termBoundDeg t ≤ (Mdeg + 1) * (Mdeg + 1) :=
      (le_max_left _ _).trans ((Nat.le_succ _).trans (Nat.le_mul_self _))
    have ht_pow : (V + 2) ^ termBoundDeg t < B := (pow_le_pow_right₀ h1V hdeg_t).trans_lt hvB_sq
    let val_t := t.realize (Sum.elim Empty.elim xs)
    have hvt_pow : val_t ≤ (V + 2) ^ Mdeg :=
      (term_realize_le_pow xs hV t).trans (pow_le_pow_right₀ h1V (le_max_left _ _))
    have hvt_lt_B : val_t < B := (term_realize_le_pow xs hV t).trans_lt ht_pow
    have hvt1_le_B : val_t + 1 ≤ B := Order.add_one_le_iff.mpr hvt_lt_B
    have hsub_pow : (max V val_t + 2) ^ delta0BoundDeg ψ < B := by
      have hbase_le : max V val_t + 2 ≤ (V + 2) ^ (Mdeg + 1) := by
        have hV_le : V + 2 ≤ (V + 2) ^ Mdeg := by
          simpa only [pow_one] using pow_le_pow_right₀ h1V hMpos
        have hm_le : max V val_t ≤ (V + 2) ^ Mdeg :=
          max_le ((le_self_add : V ≤ V + 2).trans hV_le) hvt_pow
        calc max V val_t + 2 ≤ (V + 2) ^ Mdeg + (V + 2) ^ Mdeg :=
              add_le_add hm_le (h2V.trans hV_le)
          _ = (V + 2) ^ Mdeg * 2 := by ring
          _ ≤ (V + 2) ^ Mdeg * (V + 2) := mul_le_mul_of_nonneg_left h2V (pow_nonneg zero_le _)
          _ = (V + 2) ^ (Mdeg + 1) := (_root_.pow_succ (V + 2) Mdeg).symm
      calc (max V val_t + 2) ^ delta0BoundDeg ψ
          ≤ ((V + 2) ^ (Mdeg + 1)) ^ (Mdeg + 1) :=
            (pow_le_pow_left₀ zero_le hbase_le _).trans
              (pow_le_pow_right₀ (one_le_pow₀ h1V)
                ((le_max_right _ _).trans (Nat.le_succ _)))
        _ = (V + 2) ^ ((Mdeg + 1) * (Mdeg + 1)) := (pow_mul _ _ _).symm
        _ < B := hvB_sq
    have hmk : m_env * (k : M) ≤ E :=
      (mul_le_mul_of_nonneg_left (le_self_add.trans hkK) zero_le).trans hK_env
    have ht_code_le := encodeTerm_bdAllLe_le t ψ
    have hc0_le := encodeBoundedFormula_bdAllLe_sub t ψ
    obtain ⟨hbe_t, hvt_c⟩ := exists_bdTermEval_of_term hw hm_envE xs hmk henv hV hB2 hm_tc
      hm_tE hmt_len t ((natCast_strictMono_M.monotone ht_code_le).trans_lt hcB) ht_pow
    have hL_bound : delta0MaxLen B ψ * (val_t + 1) + 1 ≤ delta0MaxLen B (bdAllLe t ψ) :=
      (add_le_add (mul_le_mul_of_nonneg_left hvt1_le_B zero_le) le_rfl).trans
        (delta0MaxLen_bdAllLe B t ψ)
    have hm_subE : m_s * (delta0MaxLen B ψ * (val_t + 1)) ≤ E :=
      (mul_le_mul_of_nonneg_left (le_self_add.trans hL_bound) zero_le).trans hmE
    have hm_sE : m_s ≤ E :=
      (le_mul_of_one_le_right zero_le (le_add_self.trans hL_bound)).trans hmE
    have hstep_x : ∀ x ≤ val_t, ∃ L_x : M, L_x ≤ delta0MaxLen B ψ ∧
        ∃ code_x < pow2 (m_s * L_x),
          bdDelta0SatTableFormula.Realize Empty.elim ![c, d, E, m_env, m_s, L_x, code_x] ∧
          ∃ v_x ≤ (1 : M), ∃ j_x < L_x, tableEntryFormula.Realize Empty.elim
            ![c, d, E, m_env, m_s, L_x, code_x, j_x,
              ((Language.encodeBoundedFormula ψ : ℕ) : M), (k : M) + 1,
              env + x * pow2 (m_env * (k : M)), v_x] := fun x hx ↦ by
      have hx_pow : x < pow2 m_env := (hx.trans_lt hvt_lt_B).trans_le hBm_env
      have he_snoc : env + x * pow2 (m_env * (k : M)) < pow2 (m_env * ((k + 1 : ℕ) : M)) := by
        rw [Nat.cast_succ]; exact concat_lt_pow2 henv_lt (by simpa [mul_one] using hx_pow)
      have hdig_snoc := modM_divM_snoc henv_lt hx_pow henv
      have hV_snoc : ∀ i : Fin (k + 1), Fin.snoc (α := fun _ ↦ M) xs x i ≤ max V val_t :=
        Fin.lastCases (by simp [hx]) fun r ↦ by simp [(hV r).trans (le_max_left _ _)]
      have hk_sub : ((k + 1 : ℕ) : M) + (delta0Depth ψ : M) ≤ K_max := by
        have : (k : M) + (delta0Depth (bdAllLe t ψ) : M) =
            ((k + 1 : ℕ) : M) + (delta0Depth ψ : M) := by
          simp [Nat.cast_add, Nat.cast_one]; ring
        exact this ▸ hkK
      have hm_one : m_s * delta0MaxLen B ψ ≤ E :=
        (mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right zero_le (le_add_self : (1 : M) ≤ val_t + 1)) zero_le).trans
          hm_subE
      obtain ⟨L_x, hL_x, code_x, hcx_lt, htab_x, j_x, hj_x, hte_x⟩ :=
        ih (Fin.snoc (α := fun _ ↦ M) xs x) hsub_pow hV_snoc he_snoc hdig_snoc
          ((natCast_strictMono_M.monotone hc0_le).trans_lt hcB) hk_sub hm_one
      exact ⟨L_x, hL_x, code_x, hcx_lt, htab_x,
        if ψ.Realize Empty.elim (Fin.snoc (α := fun _ ↦ M) xs x) then 1 else 0,
        by split_ifs <;> simp, j_x, hj_x,
        by simpa [Nat.cast_add, Nat.cast_one] using hte_x⟩
    obtain ⟨len_all, hlen_all, code_all, hcall_lt, htab_all, hent_all⟩ :=
      exists_bdDelta0SatTable_quant_concat hw hm_subE hstep_x
    let v : M := if (bdAllLe t ψ).Realize Empty.elim xs then 1 else 0
    have hv01 : v = 0 ∨ v = 1 := by dsimp [v]; split_ifs <;> simp
    have hv_le : v ≤ 1 := by dsimp [v]; split_ifs <;> simp
    obtain ⟨entry, hent_lt, hte_top0, hc_c, hk_c, henv_c⟩ :=
      mk_singleton ((Language.encodeBoundedFormula (bdAllLe t ψ) : ℕ) : M) (k : M) env v
        hcB (le_self_add.trans hkK) henv_lt hv_le hm_sE
    obtain ⟨_, _, ⟨_, _, hdig0⟩, hq_top⟩ := (realize_tableEntryFormula_iff hw).mp hte_top0
    rw [mul_zero, pow2_zero, divM_one_M, modM_of_lt hent_lt] at hdig0; subst hdig0
    let L_s := len_all + 1
    let code_s := code_all + entry * pow2 (m_s * len_all)
    have hL_s : L_s ≤ delta0MaxLen B (bdAllLe t ψ) :=
      (add_le_add hlen_all le_rfl).trans hL_bound
    have hmallE : m_s * len_all ≤ E :=
      (mul_le_mul_of_nonneg_left hlen_all zero_le).trans hm_subE
    have hcs_lt : code_s < pow2 (m_s * L_s) :=
      concat_lt_pow2 hcall_lt (by simpa [mul_one] using hent_lt)
    have hdig_top : modM (divM code_s (pow2 (m_s * len_all))) (pow2 m_s) = entry := by
      have hge := digit_concat_ge (m := m_s) (L₁ := len_all)
        (code₁ := code_all) (code₂ := entry) (j := 0) hcall_lt
      simpa [pow2_zero, divM_one_M, modM_of_lt hent_lt] using hge
    have hte_top : tableEntryFormula.Realize Empty.elim
        ![c, d, E, m_env, m_s, L_s, code_s, len_all,
          ((Language.encodeBoundedFormula (bdAllLe t ψ) : ℕ) : M), (k : M), env, v] :=
      tableEntryFormula_of_lt_entry hw hm_sE hmallE hm_sc hent_lt hdig_top hq_top
    refine ⟨L_s, hL_s, code_s, hcs_lt, ?_, len_all, lt_add_of_pos_right _ zero_lt_one, hte_top⟩
    rw [realize_bdDelta0SatTableFormula_iff]; intro j hj
    by_cases hj_lt : j < len_all
    · exact bdDelta0SatStepFormula_concat_lt hw hj_lt
        ((realize_bdDelta0SatTableFormula_iff.mp htab_all) j hj_lt)
    · have hj_eq : j = len_all := le_antisymm (Order.lt_add_one_iff.mp hj) (not_lt.mp hj_lt)
      subst j
      refine realize_bdDelta0SatStepFormula_iff.mpr
        ⟨_, hc_c, (k : M), hk_c, env, henv_c, v, hv_le, hte_top, hv01,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((realize_bdQuantSatBranch_iff false hw).mpr
            ⟨_, natCast_strictMono_M.monotone ht_code_le,
             _, natCast_strictMono_M.monotone hc0_le,
             val_t, hvt_c, isBdAllCodeArith_fwd t ψ, hbe_t, hm_envE, hmk,
             hvt_lt_B.trans_le hBm_env, henv_lt, ?_⟩)))))⟩
      have hsound_x : ∀ x ≤ val_t, ∃ j' < len_all,
          tableEntryFormula.Realize Empty.elim ![c, d, E, m_env, m_s, L_s, code_s, j',
            ((Language.encodeBoundedFormula ψ : ℕ) : M), (k : M) + 1,
            env + x * pow2 (m_env * (k : M)),
            if ψ.Realize Empty.elim (Fin.snoc (α := fun _ ↦ M) xs x) then 1 else 0] :=
          fun x hx ↦ by
        obtain ⟨v_x, hv_x, j', hj', hte'⟩ := hent_all x hx
        have hx_pow : x < pow2 m_env := (hx.trans_lt hvt_lt_B).trans_le hBm_env
        have hdig_snoc := modM_divM_snoc henv_lt hx_pow henv
        have hiff := bdDelta0SatTableFormula_sound hw htab_all hψ
          (Fin.snoc (α := fun _ ↦ M) xs x) hdig_snoc hj'
          (by simpa [Nat.cast_add, Nat.cast_one] using hte')
        have hv01_x : v_x = 0 ∨ v_x = 1 := by
          obtain ⟨v0, hv0⟩ :=
            le_natCast_iff_M.mp (by simpa using hv_x : v_x ≤ ((1 : ℕ) : M))
          rcases (by omega : v0 = 0 ∨ v0 = 1) with rfl | rfl
          · exact Or.inl (by simpa using hv0)
          · exact Or.inr (by simpa using hv0)
        have hv_eq :
            v_x = if ψ.Realize Empty.elim (Fin.snoc (α := fun _ ↦ M) xs x) then 1 else 0 := by
          split_ifs with hr
          · exact hiff.mpr hr
          · rcases hv01_x with rfl | h1
            · rfl
            · exact absurd (hiff.mp h1) hr
        exact ⟨j', hj', hv_eq ▸ tableEntryFormula_concat_lt hw hj' hte'⟩
      dsimp [v]
      by_cases hall : (bdAllLe t ψ).Realize Empty.elim xs
      · rw [ite_eq_left hall]; left; refine ⟨rfl, fun x hx ↦ ?_⟩
        have hr := (realize_bdAllLe.mp hall) x hx
        obtain ⟨j', hj', hte'⟩ := hsound_x x hx
        rw [ite_eq_left hr] at hte'
        exact ⟨j', hj', hte'⟩
      · rw [ite_eq_right hall]; right
        rw [realize_bdAllLe, not_forall] at hall
        obtain ⟨x, hx_not⟩ := hall
        rw [not_imp] at hx_not
        obtain ⟨j', hj', hte'⟩ := hsound_x x hx_not.1
        rw [ite_eq_right hx_not.2] at hte'
        exact ⟨rfl, x, hx_not.1, j', hj', hte'⟩
  | @bdExLe k t ψ hψ ih =>
    intro xs V env hvB hV henv_lt henv hcB hkK hmE
    have h1V : (1 : M) ≤ V + 2 := one_le_of_pos_M (add_pos_of_nonneg_of_pos zero_le two_pos_M)
    have h2V : (2 : M) ≤ V + 2 := le_add_of_nonneg_left zero_le
    set Mdeg := max (termBoundDeg t) (delta0BoundDeg ψ)
    have hMpos : 1 ≤ Mdeg := (termBoundDeg_pos t).trans (le_max_left _ _)
    have hvB_sq : (V + 2) ^ ((Mdeg + 1) * (Mdeg + 1)) < B := by
      simpa [delta0BoundDeg_bdExLe, Mdeg] using hvB
    have hdeg_t : termBoundDeg t ≤ (Mdeg + 1) * (Mdeg + 1) :=
      (le_max_left _ _).trans ((Nat.le_succ _).trans (Nat.le_mul_self _))
    have ht_pow : (V + 2) ^ termBoundDeg t < B := (pow_le_pow_right₀ h1V hdeg_t).trans_lt hvB_sq
    let val_t := t.realize (Sum.elim Empty.elim xs)
    have hvt_pow : val_t ≤ (V + 2) ^ Mdeg :=
      (term_realize_le_pow xs hV t).trans (pow_le_pow_right₀ h1V (le_max_left _ _))
    have hvt_lt_B : val_t < B := (term_realize_le_pow xs hV t).trans_lt ht_pow
    have hvt1_le_B : val_t + 1 ≤ B := Order.add_one_le_iff.mpr hvt_lt_B
    have hsub_pow : (max V val_t + 2) ^ delta0BoundDeg ψ < B := by
      have hbase_le : max V val_t + 2 ≤ (V + 2) ^ (Mdeg + 1) := by
        have hV_le : V + 2 ≤ (V + 2) ^ Mdeg := by
          simpa only [pow_one] using pow_le_pow_right₀ h1V hMpos
        have hm_le : max V val_t ≤ (V + 2) ^ Mdeg :=
          max_le ((le_self_add : V ≤ V + 2).trans hV_le) hvt_pow
        calc max V val_t + 2 ≤ (V + 2) ^ Mdeg + (V + 2) ^ Mdeg :=
              add_le_add hm_le (h2V.trans hV_le)
          _ = (V + 2) ^ Mdeg * 2 := by ring
          _ ≤ (V + 2) ^ Mdeg * (V + 2) := mul_le_mul_of_nonneg_left h2V (pow_nonneg zero_le _)
          _ = (V + 2) ^ (Mdeg + 1) := (_root_.pow_succ (V + 2) Mdeg).symm
      calc (max V val_t + 2) ^ delta0BoundDeg ψ
          ≤ ((V + 2) ^ (Mdeg + 1)) ^ (Mdeg + 1) :=
            (pow_le_pow_left₀ zero_le hbase_le _).trans
              (pow_le_pow_right₀ (one_le_pow₀ h1V)
                ((le_max_right _ _).trans (Nat.le_succ _)))
        _ = (V + 2) ^ ((Mdeg + 1) * (Mdeg + 1)) := (pow_mul _ _ _).symm
        _ < B := hvB_sq
    have hmk : m_env * (k : M) ≤ E :=
      (mul_le_mul_of_nonneg_left (le_self_add.trans hkK) zero_le).trans hK_env
    have ht_code_le := encodeTerm_bdExLe_le t ψ
    have hc0_le := encodeBoundedFormula_bdExLe_sub t ψ
    obtain ⟨hbe_t, hvt_c⟩ := exists_bdTermEval_of_term hw hm_envE xs hmk henv hV hB2 hm_tc
      hm_tE hmt_len t ((natCast_strictMono_M.monotone ht_code_le).trans_lt hcB) ht_pow
    have hL_bound : delta0MaxLen B ψ * (val_t + 1) + 1 ≤ delta0MaxLen B (bdExLe t ψ) :=
      (add_le_add (mul_le_mul_of_nonneg_left hvt1_le_B zero_le) le_rfl).trans
        (delta0MaxLen_bdExLe B t ψ)
    have hm_subE : m_s * (delta0MaxLen B ψ * (val_t + 1)) ≤ E :=
      (mul_le_mul_of_nonneg_left (le_self_add.trans hL_bound) zero_le).trans hmE
    have hm_sE : m_s ≤ E :=
      (le_mul_of_one_le_right zero_le (le_add_self.trans hL_bound)).trans hmE
    have hstep_x : ∀ x ≤ val_t, ∃ L_x : M, L_x ≤ delta0MaxLen B ψ ∧
        ∃ code_x < pow2 (m_s * L_x),
          bdDelta0SatTableFormula.Realize Empty.elim ![c, d, E, m_env, m_s, L_x, code_x] ∧
          ∃ v_x ≤ (1 : M), ∃ j_x < L_x, tableEntryFormula.Realize Empty.elim
            ![c, d, E, m_env, m_s, L_x, code_x, j_x,
              ((Language.encodeBoundedFormula ψ : ℕ) : M), (k : M) + 1,
              env + x * pow2 (m_env * (k : M)), v_x] := fun x hx ↦ by
      have hx_pow : x < pow2 m_env := (hx.trans_lt hvt_lt_B).trans_le hBm_env
      have he_snoc : env + x * pow2 (m_env * (k : M)) < pow2 (m_env * ((k + 1 : ℕ) : M)) := by
        rw [Nat.cast_succ]; exact concat_lt_pow2 henv_lt (by simpa [mul_one] using hx_pow)
      have hdig_snoc := modM_divM_snoc henv_lt hx_pow henv
      have hV_snoc : ∀ i : Fin (k + 1), Fin.snoc (α := fun _ ↦ M) xs x i ≤ max V val_t :=
        Fin.lastCases (by simp [hx]) fun r ↦ by simp [(hV r).trans (le_max_left _ _)]
      have hk_sub : ((k + 1 : ℕ) : M) + (delta0Depth ψ : M) ≤ K_max := by
        have : (k : M) + (delta0Depth (bdExLe t ψ) : M) =
            ((k + 1 : ℕ) : M) + (delta0Depth ψ : M) := by
          simp [Nat.cast_add, Nat.cast_one]; ring
        exact this ▸ hkK
      have hm_one : m_s * delta0MaxLen B ψ ≤ E :=
        (mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right zero_le (le_add_self : (1 : M) ≤ val_t + 1)) zero_le).trans
          hm_subE
      obtain ⟨L_x, hL_x, code_x, hcx_lt, htab_x, j_x, hj_x, hte_x⟩ :=
        ih (Fin.snoc (α := fun _ ↦ M) xs x) hsub_pow hV_snoc he_snoc hdig_snoc
          ((natCast_strictMono_M.monotone hc0_le).trans_lt hcB) hk_sub hm_one
      exact ⟨L_x, hL_x, code_x, hcx_lt, htab_x,
        if ψ.Realize Empty.elim (Fin.snoc (α := fun _ ↦ M) xs x) then 1 else 0,
        by split_ifs <;> simp, j_x, hj_x,
        by simpa [Nat.cast_add, Nat.cast_one] using hte_x⟩
    obtain ⟨len_all, hlen_all, code_all, hcall_lt, htab_all, hent_all⟩ :=
      exists_bdDelta0SatTable_quant_concat hw hm_subE hstep_x
    let v : M := if (bdExLe t ψ).Realize Empty.elim xs then 1 else 0
    have hv01 : v = 0 ∨ v = 1 := by dsimp [v]; split_ifs <;> simp
    have hv_le : v ≤ 1 := by dsimp [v]; split_ifs <;> simp
    obtain ⟨entry, hent_lt, hte_top0, hc_c, hk_c, henv_c⟩ :=
      mk_singleton ((Language.encodeBoundedFormula (bdExLe t ψ) : ℕ) : M) (k : M) env v
        hcB (le_self_add.trans hkK) henv_lt hv_le hm_sE
    obtain ⟨_, _, ⟨_, _, hdig0⟩, hq_top⟩ := (realize_tableEntryFormula_iff hw).mp hte_top0
    rw [mul_zero, pow2_zero, divM_one_M, modM_of_lt hent_lt] at hdig0; subst hdig0
    let L_s := len_all + 1
    let code_s := code_all + entry * pow2 (m_s * len_all)
    have hL_s : L_s ≤ delta0MaxLen B (bdExLe t ψ) :=
      (add_le_add hlen_all le_rfl).trans hL_bound
    have hmallE : m_s * len_all ≤ E :=
      (mul_le_mul_of_nonneg_left hlen_all zero_le).trans hm_subE
    have hcs_lt : code_s < pow2 (m_s * L_s) :=
      concat_lt_pow2 hcall_lt (by simpa [mul_one] using hent_lt)
    have hdig_top : modM (divM code_s (pow2 (m_s * len_all))) (pow2 m_s) = entry := by
      have hge := digit_concat_ge (m := m_s) (L₁ := len_all)
        (code₁ := code_all) (code₂ := entry) (j := 0) hcall_lt
      simpa [pow2_zero, divM_one_M, modM_of_lt hent_lt] using hge
    have hte_top : tableEntryFormula.Realize Empty.elim
        ![c, d, E, m_env, m_s, L_s, code_s, len_all,
          ((Language.encodeBoundedFormula (bdExLe t ψ) : ℕ) : M), (k : M), env, v] :=
      tableEntryFormula_of_lt_entry hw hm_sE hmallE hm_sc hent_lt hdig_top hq_top
    refine ⟨L_s, hL_s, code_s, hcs_lt, ?_, len_all, lt_add_of_pos_right _ zero_lt_one, hte_top⟩
    rw [realize_bdDelta0SatTableFormula_iff]; intro j hj
    by_cases hj_lt : j < len_all
    · exact bdDelta0SatStepFormula_concat_lt hw hj_lt
        ((realize_bdDelta0SatTableFormula_iff.mp htab_all) j hj_lt)
    · have hj_eq : j = len_all := le_antisymm (Order.lt_add_one_iff.mp hj) (not_lt.mp hj_lt)
      subst j
      refine realize_bdDelta0SatStepFormula_iff.mpr
        ⟨_, hc_c, (k : M), hk_c, env, henv_c, v, hv_le, hte_top, hv01,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((realize_bdQuantSatBranch_iff true hw).mpr
            ⟨_, natCast_strictMono_M.monotone ht_code_le,
             _, natCast_strictMono_M.monotone hc0_le,
             val_t, hvt_c, isBdExCodeArith_fwd t ψ, hbe_t, hm_envE, hmk,
             hvt_lt_B.trans_le hBm_env, henv_lt, ?_⟩)))))⟩
      have hsound_x : ∀ x ≤ val_t, ∃ j' < len_all,
          tableEntryFormula.Realize Empty.elim ![c, d, E, m_env, m_s, L_s, code_s, j',
            ((Language.encodeBoundedFormula ψ : ℕ) : M), (k : M) + 1,
            env + x * pow2 (m_env * (k : M)),
            if ψ.Realize Empty.elim (Fin.snoc (α := fun _ ↦ M) xs x) then 1 else 0] :=
          fun x hx ↦ by
        obtain ⟨v_x, hv_x, j', hj', hte'⟩ := hent_all x hx
        have hx_pow : x < pow2 m_env := (hx.trans_lt hvt_lt_B).trans_le hBm_env
        have hdig_snoc := modM_divM_snoc henv_lt hx_pow henv
        have hiff := bdDelta0SatTableFormula_sound hw htab_all hψ
          (Fin.snoc (α := fun _ ↦ M) xs x) hdig_snoc hj'
          (by simpa [Nat.cast_add, Nat.cast_one] using hte')
        have hv01_x : v_x = 0 ∨ v_x = 1 := by
          obtain ⟨v0, hv0⟩ :=
            le_natCast_iff_M.mp (by simpa using hv_x : v_x ≤ ((1 : ℕ) : M))
          rcases (by omega : v0 = 0 ∨ v0 = 1) with rfl | rfl
          · exact Or.inl (by simpa using hv0)
          · exact Or.inr (by simpa using hv0)
        have hv_eq :
            v_x = if ψ.Realize Empty.elim (Fin.snoc (α := fun _ ↦ M) xs x) then 1 else 0 := by
          split_ifs with hr
          · exact hiff.mpr hr
          · rcases hv01_x with rfl | h1
            · rfl
            · exact absurd (hiff.mp h1) hr
        exact ⟨j', hj', hv_eq ▸ tableEntryFormula_concat_lt hw hj' hte'⟩
      dsimp [v]
      by_cases hex : (bdExLe t ψ).Realize Empty.elim xs
      · rw [ite_eq_left hex]; left
        obtain ⟨x, hx, hr⟩ := realize_bdExLe.mp hex
        obtain ⟨j', hj', hte'⟩ := hsound_x x hx
        rw [ite_eq_left hr] at hte'
        exact ⟨rfl, x, hx, j', hj', hte'⟩
      · rw [ite_eq_right hex]; right; refine ⟨rfl, fun x hx ↦ ?_⟩
        have hnot : ¬ ψ.Realize Empty.elim (Fin.snoc (α := fun _ ↦ M) xs x) :=
          fun hr ↦ hex (realize_bdExLe.mpr ⟨x, hx, hr⟩)
        obtain ⟨j', hj', hte'⟩ := hsound_x x hx
        rw [ite_eq_right hnot] at hte'
        exact ⟨j', hj', hte'⟩

end Completeness

/-! ### 3. Uniform $\Delta_0$-Satisfaction Formula and Correctness -/

section UniformDelta0Sat

/-- Uniform $\Sigma_1$-formula `arithDelta0SatFormula` (`&0 = c_φ, &1 = e`) asserting that the
ordered $\Delta_0$-formula coded by `c_φ` is satisfied under environment `e` inside models of
`iDelta0ExpTheory`. -/
def arithDelta0SatFormula : Language.arithmetic.BoundedFormula Empty 2 :=
  ∃' ∃' ∃' ∃' ∃' ∃' ∃' ∃' ∃' ∃' ∃' (
    expWitnessFormula.substBound ![&4, &5, &2, &3] ⊓
    pairFormula.substBound ![&6, &9, &1] ⊓
    pairFormula.substBound ![&7, &8, &9] ⊓
    expGraphFormula.substBound ![&10 * &6, &12] ⊓
    Term.lt (L := Language.arithmetic) (&11) (&12) ⊓
    bdAllLe (&6) (Term.lt (L := Language.arithmetic) (&13) (&6) ⟹ bdExLe (&2) (
      bdSeqAtFormula.substBound ![&2, &3, &4, &7, &8, &13, &14] ⊓
      bdSeqAtFormula.substBound ![&2, &3, &4, &10, &11, &13, &14])) ⊓
    bdDelta0SatFormula.substBound ![&2, &3, &4, &10, &0, &6, &11, 1])

theorem arithDelta0SatFormula_def :
    arithDelta0SatFormula =
      ∃' ∃' ∃' ∃' ∃' ∃' ∃' ∃' ∃' ∃' ∃' (
        expWitnessFormula.substBound ![&4, &5, &2, &3] ⊓
        pairFormula.substBound ![&6, &9, &1] ⊓
        pairFormula.substBound ![&7, &8, &9] ⊓
        expGraphFormula.substBound ![&10 * &6, &12] ⊓
        Term.lt (L := Language.arithmetic) (&11) (&12) ⊓
        bdAllLe (&6) (Term.lt (L := Language.arithmetic) (&13) (&6) ⟹ bdExLe (&2) (
          bdSeqAtFormula.substBound ![&2, &3, &4, &7, &8, &13, &14] ⊓
          bdSeqAtFormula.substBound ![&2, &3, &4, &10, &11, &13, &14])) ⊓
        bdDelta0SatFormula.substBound ![&2, &3, &4, &10, &0, &6, &11, 1]) :=
  rfl

/-- `arithDelta0SatFormula` is an ordered $\Sigma_1$-formula. -/
theorem isOrderSigma1_arithDelta0SatFormula : arithDelta0SatFormula.IsOrderSigma1 :=
  .ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex
    ((((((((isOrderDelta0_expWitnessFormula.substBound _).inf
      (isOrderDelta0_pairFormula.substBound _)).inf
      (isOrderDelta0_pairFormula.substBound _)).isOrderSigma1.inf
      (isOrderSigma1_expGraphFormula.substBound _)).inf
      (isOrderDelta0_term_lt_M _ _).isOrderSigma1).inf
      ((IsOrderDelta0.bdAllLe _ ((isOrderDelta0_term_lt_M _ _).imp (.bdExLe _
        ((isOrderDelta0_bdSeqAtFormula.substBound _).inf
          (isOrderDelta0_bdSeqAtFormula.substBound _))))).isOrderSigma1)).inf
      (isOrderDelta0_bdDelta0SatFormula.substBound _).isOrderSigma1))))))))))))

/-- Uniform $\Delta_0$-satisfaction theorem in `iDelta0ExpTheory`: for every ordered
$\Delta_0$-formula `φ` and `IsArithEnv xs e`, `arithDelta0SatFormula` holds at
`[encodeBoundedFormula φ, e]` iff `φ.Realize Empty.elim xs`. -/
theorem realize_arithDelta0SatFormula_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory] {k : ℕ}
    {φ : Language.arithmetic.BoundedFormula Empty k} (hφ : φ.IsOrderDelta0)
    {xs : Fin k → M} {e : M} (he : IsArithEnv xs e) :
    arithDelta0SatFormula.Realize Empty.elim
        ![((Language.encodeBoundedFormula φ : ℕ) : M), e] ↔
      φ.Realize Empty.elim xs := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨w, hpw, hw⟩ := he
  let c_φ : M := ((Language.encodeBoundedFormula φ : ℕ) : M)
  have houter : ∀ c d E y_E k' m0 code0 w0 m_env code_env B_env : M,
      (expWitnessFormula.substBound ![&4, &5, &2, &3]).Realize Empty.elim
          ![c_φ, e, c, d, E, y_E, k', m0, code0, w0, m_env, code_env, B_env] ∧
      (pairFormula.substBound ![&6, &9, &1]).Realize Empty.elim
          ![c_φ, e, c, d, E, y_E, k', m0, code0, w0, m_env, code_env, B_env] ∧
      (pairFormula.substBound ![&7, &8, &9]).Realize Empty.elim
          ![c_φ, e, c, d, E, y_E, k', m0, code0, w0, m_env, code_env, B_env] ∧
      (expGraphFormula.substBound ![&10 * &6, &12]).Realize Empty.elim
          ![c_φ, e, c, d, E, y_E, k', m0, code0, w0, m_env, code_env, B_env] ∧
      (bdDelta0SatFormula.substBound ![&2, &3, &4, &10, &0, &6, &11, 1]).Realize Empty.elim
          ![c_φ, e, c, d, E, y_E, k', m0, code0, w0, m_env, code_env, B_env] ↔
        expWitnessFormula.Realize Empty.elim ![E, y_E, c, d] ∧
        pairFormula.Realize Empty.elim ![k', w0, e] ∧
        pairFormula.Realize Empty.elim ![m0, code0, w0] ∧
        expGraphFormula.Realize Empty.elim ![m_env * k', B_env] ∧
        bdDelta0SatFormula.Realize Empty.elim ![c, d, E, m_env, c_φ, k', code_env, 1] := by
    intro c d E y_E k' m0 code0 w0 m_env code_env B_env
    let v13 := ![c_φ, e, c, d, E, y_E, k', m0, code0, w0, m_env, code_env, B_env]
    have h1 : (fun i : Fin 4 ↦ (![&4, &5, &2, &3] i :
        Language.arithmetic.Term (Empty ⊕ Fin 13)).realize (Sum.elim Empty.elim v13)) =
        ![E, y_E, c, d] := by ext i; fin_cases i <;> rfl
    have h2 : (fun i : Fin 3 ↦ (![&6, &9, &1] i :
        Language.arithmetic.Term (Empty ⊕ Fin 13)).realize (Sum.elim Empty.elim v13)) =
        ![k', w0, e] := by ext i; fin_cases i <;> rfl
    have h3 : (fun i : Fin 3 ↦ (![&7, &8, &9] i :
        Language.arithmetic.Term (Empty ⊕ Fin 13)).realize (Sum.elim Empty.elim v13)) =
        ![m0, code0, w0] := by ext i; fin_cases i <;> rfl
    have h4 : (fun i : Fin 2 ↦ (![&10 * &6, &12] i :
        Language.arithmetic.Term (Empty ⊕ Fin 13)).realize (Sum.elim Empty.elim v13)) =
        ![m_env * k', B_env] := by ext i; fin_cases i <;> [simp [v13]; rfl]
    have h5 : (fun i : Fin 8 ↦ (![&2, &3, &4, &10, &0, &6, &11, 1] i :
        Language.arithmetic.Term (Empty ⊕ Fin 13)).realize (Sum.elim Empty.elim v13)) =
        ![c, d, E, m_env, c_φ, k', code_env, 1] := by
      ext i; fin_cases i <;> first | rfl | simp
    change _ ↔ _; rw [realize_substBound, h1, realize_substBound, h2, realize_substBound, h3,
      realize_substBound, h4, realize_substBound, h5]
  have hcopy_step : ∀ c d E y_E k' m0 code0 w0 m_env code_env B_env i y : M,
      (bdSeqAtFormula.substBound ![&2, &3, &4, &7, &8, &13, &14]).Realize Empty.elim
          ![c_φ, e, c, d, E, y_E, k', m0, code0, w0, m_env, code_env, B_env, i, y] ∧
      (bdSeqAtFormula.substBound ![&2, &3, &4, &10, &11, &13, &14]).Realize Empty.elim
          ![c_φ, e, c, d, E, y_E, k', m0, code0, w0, m_env, code_env, B_env, i, y] ↔
        bdSeqAtFormula.Realize Empty.elim ![c, d, E, m0, code0, i, y] ∧
        bdSeqAtFormula.Realize Empty.elim ![c, d, E, m_env, code_env, i, y] := by
    intro c d E y_E k' m0 code0 w0 m_env code_env B_env i y
    let v15 := ![c_φ, e, c, d, E, y_E, k', m0, code0, w0, m_env, code_env, B_env, i, y]
    have h1 : (fun r : Fin 7 ↦ (![&2, &3, &4, &7, &8, &13, &14] r :
        Language.arithmetic.Term (Empty ⊕ Fin 15)).realize (Sum.elim Empty.elim v15)) =
        ![c, d, E, m0, code0, i, y] := by ext r; fin_cases r <;> rfl
    have h2 : (fun r : Fin 7 ↦ (![&2, &3, &4, &10, &11, &13, &14] r :
        Language.arithmetic.Term (Empty ⊕ Fin 15)).realize (Sum.elim Empty.elim v15)) =
        ![c, d, E, m_env, code_env, i, y] := by ext r; fin_cases r <;> rfl
    change _ ↔ _; rw [realize_substBound, h1, realize_substBound, h2]
  simp only [arithDelta0SatFormula_def, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_bdAllLe, BoundedFormula.realize_imp, Term.realize_lt, realize_bdExLe,
    realize_bvar_M, snoc_vecCons_M, snoc_vecEmpty_M]
  constructor
  · rintro ⟨c, d, E, y_E, k', m0, code0, w0, m_env, code_env, B_env,
      ⟨⟨⟨⟨⟨⟨hexpW, hp_e⟩, hp_w⟩, hexpB⟩, _⟩, hcopy⟩, hbs⟩⟩
    obtain ⟨hexpW', hp_e', hp_w', _, hbs'⟩ :=
      (houter c d E y_E k' m0 code0 w0 m_env code_env B_env).mp ⟨hexpW, hp_e, hp_w, hexpB, hbs⟩
    have hyE : y_E = pow2 E := (expGraphFormula_iff_eq_pow2 E y_E).mp
      ((realize_expGraphFormula_iff E y_E).mpr ⟨c, d, hexpW'⟩)
    subst hyE
    obtain ⟨rfl, rfl⟩ := pairFormula_inj_M hp_e' hpw
    have henv0 : ∀ i : Fin k,
        modM (divM code0 (pow2 (m0 * (i.val : M)))) (pow2 m0) = xs i := fun i ↦ by
      obtain ⟨m', c', hp', hd'⟩ := (realize_base2mSeqFormula_iff _ _ _).mp (hw i)
      obtain ⟨rfl, rfl⟩ := pairFormula_inj_M hp' hp_w'; exact hd'
    have henv : ∀ i : Fin k,
        modM (divM code_env (pow2 (m_env * (i.val : M)))) (pow2 m_env) = xs i := fun i ↦ by
      obtain ⟨y, _, h12⟩ := hcopy (i.val : M) (natCast_strictMono_M i.isLt).le
        (natCast_strictMono_M i.isLt)
      obtain ⟨h1, h2⟩ :=
        (hcopy_step c d E (pow2 E) (k : M) m0 code0 w0 m_env code_env B_env (i.val : M) y).mp h12
      rw [realize_bdSeqAtFormula_iff hexpW'] at h1 h2
      rw [h2.2.2, ← h1.2.2, henv0 i]
    obtain ⟨m_s, _, L_s, _, code_s, _, j, hj, htab, hte⟩ :=
      realize_bdDelta0SatFormula_iff.mp hbs'
    exact (bdDelta0SatTableFormula_sound hexpW' htab hφ xs henv hj hte).mp rfl
  · intro hreal
    obtain ⟨⟨m0, code0⟩, hp_w, _⟩ := (existsUnique_unpair_of_models_iDelta0 w).exists
    have henv0 : ∀ i : Fin k,
        modM (divM code0 (pow2 (m0 * (i.val : M)))) (pow2 m0) = xs i := fun i ↦ by
      obtain ⟨m', c', hp', hd'⟩ := (realize_base2mSeqFormula_iff _ _ _).mp (hw i)
      obtain ⟨rfl, rfl⟩ := pairFormula_inj_M hp' hp_w; exact hd'
    let V : M := maxFin xs
    have hV : ∀ i : Fin k, xs i ≤ V := le_maxFin xs
    let K_max : M := (k : M) + (delta0Depth φ : M) + 1
    let B : M := c_φ + (V + 2) ^ delta0BoundDeg φ + K_max + 2
    have h1B : (1 : M) < B := by
      dsimp [B]; rw [← one_add_one_eq_two, ← add_assoc]
      exact lt_add_of_le_of_pos le_add_self zero_lt_one
    have hcB : c_φ < B :=
      ((le_self_add.trans le_self_add) :
        c_φ ≤ c_φ + (V + 2) ^ delta0BoundDeg φ + K_max).trans_lt
        (lt_add_of_pos_right _ two_pos_M)
    have hvB : (V + 2) ^ delta0BoundDeg φ < B :=
      ((le_add_self.trans le_self_add) :
        (V + 2) ^ delta0BoundDeg φ ≤ c_φ + (V + 2) ^ delta0BoundDeg φ + K_max).trans_lt
        (lt_add_of_pos_right _ two_pos_M)
    have hKB : K_max < B :=
      (le_add_self : K_max ≤ c_φ + (V + 2) ^ delta0BoundDeg φ + K_max).trans_lt
        (lt_add_of_pos_right _ two_pos_M)
    let m_env : M := B
    have hBm_env : B ≤ pow2 m_env := (lt_pow2 B).le
    have hxs_pow : ∀ i : Fin k, xs i < pow2 m_env := fun i ↦ by
      have h1V : (1 : M) ≤ V + 2 := one_le_of_pos_M (add_pos_of_nonneg_of_pos zero_le two_pos_M)
      have hv_le : V ≤ (V + 2) ^ delta0BoundDeg φ :=
        (le_self_add : V ≤ V + 2).trans
          (by simpa only [pow_one] using pow_le_pow_right₀ h1V (delta0BoundDeg_pos φ))
      exact ((hV i).trans (hv_le.trans hvB.le)).trans_lt (lt_pow2 B)
    obtain ⟨code_env, hc_env, hdig_env⟩ := exists_clean_env_code xs m_env hxs_pow
    let m_t : M := 2 * B
    have hB2 : B * B ≤ pow2 m_t := by
      dsimp [m_t]; rw [two_mul, pow2_add]
      exact mul_le_mul (lt_pow2 B).le (lt_pow2 B).le zero_le (pow2_pos B).le
    let m_s : M := 4 * (m_env * K_max)
    let L_max : M := delta0MaxLen B φ
    let E : M := m0 * (k : M) + m0 + m_env * K_max + m_env + m_t * B + m_t +
      m_s * L_max + m_s + L_max
    obtain ⟨c, d, hexpW⟩ := (realize_expGraphFormula_iff E (pow2 E)).mp (pow2_spec E)
    have hm0E : m0 ≤ E := le_add_self.trans (le_self_add.trans (le_self_add.trans
      (le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))))))
    have hK_env : m_env * K_max ≤ E := le_add_self.trans (le_self_add.trans (le_self_add.trans
      (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))))
    have hm_envE : m_env ≤ E := le_add_self.trans (le_self_add.trans (le_self_add.trans
      (le_self_add.trans (le_self_add.trans le_self_add))))
    have hmt_len : m_t * B ≤ E := le_add_self.trans (le_self_add.trans (le_self_add.trans
      (le_self_add.trans le_self_add)))
    have hm_tE : m_t ≤ E := le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))
    have hms_L : m_s * L_max ≤ E := le_add_self.trans (le_self_add.trans le_self_add)
    have hm_sE : m_s ≤ E := le_add_self.trans le_self_add
    have hL_E : L_max ≤ E := le_add_self
    have hm_tc : pow2 m_t ≤ c := (pow2_mono hm_tE).trans (pow2_le_of_expWitness hexpW le_rfl).1
    have hm_sc : pow2 m_s ≤ c := (pow2_mono hm_sE).trans (pow2_le_of_expWitness hexpW le_rfl).1
    have hs_bound : ∀ c' k' env' v' : M, c' < B → k' ≤ K_max →
        env' < pow2 (m_env * k') → v' ≤ 1 →
        ∀ entry : M, quadPackFormula.Realize Empty.elim ![c', k', env', v', entry] →
        entry < pow2 m_s := fun c' k' env' v' hc' hk' henv' hv' entry hq ↦ by
      have hK1 : (1 : M) ≤ K_max := le_add_self
      have hmK : m_env ≤ m_env * K_max := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hK1 zero_le
      have hc'_p : c' < pow2 (m_env * K_max) := hc'.trans_le (hBm_env.trans (pow2_mono hmK))
      have hk'_p : k' < pow2 (m_env * K_max) :=
        (hk'.trans_lt hKB).trans_le (hBm_env.trans (pow2_mono hmK))
      have he'_p : env' < pow2 (m_env * K_max) :=
        henv'.trans_le (pow2_mono (mul_le_mul_of_nonneg_left hk' zero_le))
      have hv'_p : v' < pow2 (m_env * K_max) :=
        (hv'.trans_lt h1B).trans_le (hBm_env.trans (pow2_mono hmK))
      exact quadPack_lt_pow4_M hq hc'_p hk'_p he'_p hv'_p
    obtain ⟨L_s, hL_s, code_s, hcs_lt, htab, j, hj, hte⟩ :=
      exists_bdDelta0SatTable_of_isOrderDelta0 hexpW h1B hBm_env hm_envE hK_env hB2 hm_tc hm_tE
        hmt_len hm_sc hs_bound hφ xs hvB hV hc_env hdig_env hcB le_self_add hms_L
    have hcs_c : code_s ≤ c := hcs_lt.le.trans ((pow2_mono
      ((mul_le_mul_of_nonneg_left hL_s zero_le).trans hms_L)).trans
      (pow2_le_of_expWitness hexpW le_rfl).1)
    have hite1 : (@ite M (φ.Realize Empty.elim xs) (Classical.propDecidable _) 1 0) = 1 :=
      @ite_eq_left _ (Classical.propDecidable _) hreal M 1 0
    rw [hite1] at hte
    have hbs_ok : bdDelta0SatFormula.Realize Empty.elim
        ![c, d, E, m_env, c_φ, (k : M), code_env, 1] :=
      realize_bdDelta0SatFormula_iff.mpr
        ⟨m_s, hm_sE, L_s, hL_s.trans hL_E, code_s, hcs_c, j, hj, htab, hte⟩
    obtain ⟨hexpW', hp_e', hp_w', hexpB', hbs'⟩ :=
      (houter c d E (pow2 E) (k : M) m0 code0 w m_env code_env (pow2 (m_env * (k : M)))).mpr
        ⟨hexpW, hpw, hp_w, pow2_spec _, hbs_ok⟩
    refine ⟨c, d, E, pow2 E, (k : M), m0, code0, w, m_env, code_env, pow2 (m_env * (k : M)),
      ⟨⟨⟨⟨⟨⟨hexpW', hp_e'⟩, hp_w'⟩, hexpB'⟩, hc_env⟩, ?_⟩, hbs'⟩⟩
    intro i_M _ hi_M
    obtain ⟨i, rfl⟩ := lt_natCast_iff_M.mp hi_M
    have hmi0 : m0 * (i.val : M) ≤ E :=
      (mul_le_mul_of_nonneg_left (natCast_strictMono_M i.isLt).le zero_le).trans
        (le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans
          (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))))))
    have hmi_env : m_env * (i.val : M) ≤ E :=
      (mul_le_mul_of_nonneg_left ((natCast_strictMono_M i.isLt).le.trans
        (le_self_add.trans le_self_add)) zero_le).trans hK_env
    refine ⟨xs i, (hxs_pow i).le.trans
      ((pow2_mono hm_envE).trans (pow2_le_of_expWitness hexpW le_rfl).1), ?_⟩
    exact (hcopy_step c d E (pow2 E) (k : M) m0 code0 w m_env code_env
      (pow2 (m_env * (k : M))) (i.val : M) (xs i)).mpr
      ⟨(realize_bdSeqAtFormula_iff hexpW).mpr ⟨hm0E, hmi0, henv0 i⟩,
       (realize_bdSeqAtFormula_iff hexpW).mpr ⟨hm_envE, hmi_env, hdig_env i⟩⟩

/-- Code `0` (`falsumCode`) is never satisfied under any valid `IsArithEnv` environment. -/
theorem realize_arithDelta0SatFormula_bot_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory] {k : ℕ} {xs : Fin k → M} {e : M}
    (he : IsArithEnv xs e) :
    arithDelta0SatFormula.Realize Empty.elim ![0, e] ↔ False := by
  have h := realize_arithDelta0SatFormula_iff
    (φ := (⊥ : Language.arithmetic.BoundedFormula Empty k)) isOrderDelta0_bot he
  have h0 : Language.encodeBoundedFormula
      (⊥ : Language.arithmetic.BoundedFormula Empty k) = 0 := rfl
  rw [h0, Nat.cast_zero, BoundedFormula.realize_bot] at h
  exact h

/-! ### 4. `[Nontrivial]` Witnesses on `ℕ` -/

/-- Positive `[Nontrivial]` witness on `ℕ`: `arithDelta0SatFormula` realizes the bounded universal
sentence `∀ x ≤ 1 + 1, x ≤ 1 + 1` under the empty environment `0`. -/
theorem nat_realize_arithDelta0SatFormula_bdAll :
    let ψ : Language.arithmetic.Sentence :=
      bdAllLe (1 + 1) (Term.le (L := Language.arithmetic) (&0) (1 + 1))
    arithDelta0SatFormula.Realize (M := ℕ) Empty.elim
      ![Language.encodeBoundedFormula ψ, 0] := by
  intro ψ
  have hψ : ψ.IsOrderDelta0 := .bdAllLe _ (isOrderDelta0_term_le_M _ _)
  have he : IsArithEnv (Matrix.vecEmpty : Fin 0 → ℕ) 0 :=
    ⟨0, by simp [Nat.pair], fun i ↦ Fin.elim0 i⟩
  have h := (realize_arithDelta0SatFormula_iff (M := ℕ) hψ he).mpr
  rw [Nat.cast_id] at h
  apply h
  rw [realize_bdAllLe]
  intro x hx
  simpa using hx

/-- Negative `[Nontrivial]` witness on `ℕ`: `arithDelta0SatFormula` refutes `⊥` (`code = 0`)
under the empty environment `0`. -/
theorem nat_not_realize_arithDelta0SatFormula_bot :
    ¬ arithDelta0SatFormula.Realize (M := ℕ) Empty.elim ![0, 0] := by
  have he : IsArithEnv (Matrix.vecEmpty : Fin 0 → ℕ) 0 :=
    ⟨0, by simp [Nat.pair], fun i ↦ Fin.elim0 i⟩
  rw [realize_arithDelta0SatFormula_bot_iff he]
  exact id

end UniformDelta0Sat

end FirstOrder.Arithmetic
