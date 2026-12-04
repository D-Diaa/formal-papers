module

public import PaperLib.ModelTheory.Arithmetic.EndExtension
public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import PaperLib.ModelTheory.Interpretation.PrenexHierarchy
public import PaperLib.SetTheory.CumulativeHierarchy.Reflection

/-!
# Syntactic Formula Hierarchies for First-Order Theories

This module develops three syntactic quantifier-alternation hierarchies on
`FirstOrder.Language.BoundedFormula` for sequential theories, bounded arithmetic, and
Kripke–Platek / Zermelo–Fraenkel set theory, together with Gödel-code computability for the
unbounded alternation hierarchy $\Sigma_n^* / \Pi_n^*$:

1. **Quantifier-alternation depth hierarchy $\Sigma_n^* / \Pi_n^*$**: `starDepth`,
   `sigmaStarDepth`, `piStarDepth`, `IsSigmaStar`, `IsPiStar`, level-`0` characterization as `IsQF`,
   closure, duality, inclusion of prenex `IsSigma` and `IsPi`, primitive recursive `starDepthCode`,
   `computablePred_theoryCodes_of_depth`, `computablePred_isSigmaStar_codes`, and
   `computablePred_isPiStar_codes`.
2. **Collapsing-depth combinator and arithmetical hierarchy $\Sigma_n / \Pi_n$ over $\Delta_0$**:
   `collapseDepth`, `arithDepth`, `arithSigmaDepth`, `arithPiDepth`, `IsArithSigma`, `IsArithPi`
   over `[L.IsOrdered]`, characterization of level `0` as `IsOrderDelta0`, closure, duality, and
   sharpness separation `exists_isOrderSigma1_not_isArithSigma_one` from `IsOrderSigma1`.
3. **Lévy hierarchy $\Delta_0^{\mathrm{Levy}} / \Sigma_n^{\mathrm{Levy}} / \Pi_n^{\mathrm{Levy}}$**:
   `instComputableLanguageSetTheory`, `bdAllMem`, `bdExMem`, `IsLevyDelta0`, `levyDepth`,
   `levySigmaDepth`, `levyPiDepth`, `IsLevySigma`, `IsLevyPi`, characterization of level `0` as
   `IsLevyDelta0`, closure, and duality.
4. **Strict hierarchy separation and nontriviality witnesses**: `instNontrivialBoundedFormula`,
   `altDepthWitness`, and level-by-level positive and negative separation witnesses
   `exists_isSigmaStar_and_not_isSigmaStar`, `exists_isArithSigma_and_not_isArithSigma`, and
   `exists_isLevySigma_and_not_isLevySigma`.

Effective Gödel-code evaluators and `ComputablePred` recognizers for the bounded-quantifier
hierarchies (`IsArithSigma`, `IsArithPi`, `IsLevySigma`, `IsLevyPi`) are developed in
`PaperLib.ModelTheory.SequentialTheory.HierarchyCoding`.

## Main declarations

- `FirstOrder.Language.BoundedFormula.starDepth`,
  `FirstOrder.Language.BoundedFormula.sigmaStarDepth`,
  `FirstOrder.Language.BoundedFormula.piStarDepth`,
  `FirstOrder.Language.BoundedFormula.IsSigmaStar`,
  `FirstOrder.Language.BoundedFormula.IsPiStar`,
  `FirstOrder.Language.starDepthCode`, `FirstOrder.Language.sigmaStarDepthCode`,
  `FirstOrder.Language.piStarDepthCode`,
  `FirstOrder.Language.computablePred_theoryCodes_of_depth`,
  `FirstOrder.Language.computablePred_isSigmaStar_codes`,
  `FirstOrder.Language.computablePred_isPiStar_codes`: Visser quantifier-alternation depth
  hierarchy and effective code recognizers.
- `FirstOrder.Language.BoundedFormula.collapseDepth`,
  `FirstOrder.Language.BoundedFormula.arithDepth`,
  `FirstOrder.Language.BoundedFormula.arithSigmaDepth`,
  `FirstOrder.Language.BoundedFormula.arithPiDepth`,
  `FirstOrder.Language.BoundedFormula.IsArithSigma`,
  `FirstOrder.Language.BoundedFormula.IsArithPi`,
  `FirstOrder.Language.BoundedFormula.exists_isOrderSigma1_not_isArithSigma_one`: arithmetical
  hierarchy over `IsOrderDelta0` and separation from `IsOrderSigma1`.
- `FirstOrder.Language.instComputableLanguageSetTheory`,
  `FirstOrder.Language.BoundedFormula.bdAllMem`, `FirstOrder.Language.BoundedFormula.bdExMem`,
  `FirstOrder.Language.BoundedFormula.IsLevyDelta0`,
  `FirstOrder.Language.BoundedFormula.levyDepth`,
  `FirstOrder.Language.BoundedFormula.levySigmaDepth`,
  `FirstOrder.Language.BoundedFormula.levyPiDepth`,
  `FirstOrder.Language.BoundedFormula.IsLevySigma`,
  `FirstOrder.Language.BoundedFormula.IsLevyPi`: Lévy hierarchy on `Language.setTheory`.
- `FirstOrder.Language.BoundedFormula.instNontrivialBoundedFormula`,
  `FirstOrder.Language.BoundedFormula.altDepthWitness`,
  `FirstOrder.Language.BoundedFormula.exists_isSigmaStar_and_not_isSigmaStar`,
  `FirstOrder.Language.BoundedFormula.exists_isArithSigma_and_not_isArithSigma`,
  `FirstOrder.Language.BoundedFormula.exists_isLevySigma_and_not_isLevySigma`: nontriviality and
  strict hierarchy separation witnesses across all three hierarchies.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder

section PrimrecHelpers

private lemma primrec_max : Primrec₂ (max : ℕ → ℕ → ℕ) :=
  (Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst).to₂.of_eq
    fun a b ↦ by
      dsimp; split_ifs with h
      · exact (max_eq_right h).symm
      · exact (max_eq_left (Nat.le_of_not_ge h)).symm

private lemma primrec_unpair1 : Primrec (fun n : ℕ ↦ n.unpair.1) := Primrec.fst.comp Primrec.unpair
private lemma primrec_unpair2 : Primrec (fun n : ℕ ↦ n.unpair.2) := Primrec.snd.comp Primrec.unpair

private lemma list_getD_range_map {α : Type*} (f : ℕ → α) (d : α) (c x : ℕ) :
    ((List.range c).map f).getD x d = if x < c then f x else d := by
  by_cases hx : x < c <;> simp [hx, List.getD_eq_getElem?_getD]

end PrimrecHelpers

/-! ### 1. Quantifier-Alternation Depth Hierarchy $\Sigma_n^* / \Pi_n^*$ -/

namespace BoundedFormula

section SigmaStar

variable {L : Language} {α β : Type*} {k l m n n' : ℕ}

/-- Simultaneous Visser-style quantifier-alternation depth `(σ, π)` of a bounded formula. -/
def starDepth : ∀ {k : ℕ}, L.BoundedFormula α k → ℕ × ℕ
  | _, .falsum | _, .equal _ _ | _, .rel _ _ => (0, 0)
  | _, .imp φ ψ => let p := starDepth φ; let q := starDepth ψ; (max p.2 q.1, max p.1 q.2)
  | _, .all φ => let p := starDepth φ; (max 1 p.2 + 1, max 1 p.2)

/-- The $\Sigma^*$-alternation depth of a bounded formula. -/
def sigmaStarDepth (φ : L.BoundedFormula α k) : ℕ := (starDepth φ).1
/-- The $\Pi^*$-alternation depth of a bounded formula. -/
def piStarDepth (φ : L.BoundedFormula α k) : ℕ := (starDepth φ).2

theorem sigmaStarDepth_def (φ : L.BoundedFormula α k) : sigmaStarDepth φ = (starDepth φ).1 := rfl
theorem piStarDepth_def (φ : L.BoundedFormula α k) : piStarDepth φ = (starDepth φ).2 := rfl

@[simp, grind =] theorem sigmaStarDepth_falsum :
    sigmaStarDepth (falsum : L.BoundedFormula α k) = 0 := rfl
@[simp, grind =] theorem piStarDepth_falsum :
    piStarDepth (falsum : L.BoundedFormula α k) = 0 := rfl
@[simp, grind =] theorem sigmaStarDepth_bot : sigmaStarDepth (⊥ : L.BoundedFormula α k) = 0 := rfl
@[simp, grind =] theorem piStarDepth_bot : piStarDepth (⊥ : L.BoundedFormula α k) = 0 := rfl
@[simp, grind =] theorem sigmaStarDepth_equal (t₁ t₂ : L.Term (α ⊕ Fin k)) :
    sigmaStarDepth (equal t₁ t₂) = 0 := rfl
@[simp, grind =] theorem piStarDepth_equal (t₁ t₂ : L.Term (α ⊕ Fin k)) :
    piStarDepth (equal t₁ t₂) = 0 := rfl
@[simp, grind =] theorem sigmaStarDepth_bdEqual (t₁ t₂ : L.Term (α ⊕ Fin k)) :
    sigmaStarDepth (t₁.bdEqual t₂) = 0 := rfl
@[simp, grind =] theorem piStarDepth_bdEqual (t₁ t₂ : L.Term (α ⊕ Fin k)) :
    piStarDepth (t₁.bdEqual t₂) = 0 := rfl
@[simp, grind =] theorem sigmaStarDepth_rel (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin k)) :
    sigmaStarDepth (rel R ts) = 0 := rfl
@[simp, grind =] theorem piStarDepth_rel (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin k)) :
    piStarDepth (rel R ts) = 0 := rfl
@[simp, grind =] theorem sigmaStarDepth_imp (φ ψ : L.BoundedFormula α k) :
    sigmaStarDepth (φ.imp ψ) = max (piStarDepth φ) (sigmaStarDepth ψ) := rfl
@[simp, grind =] theorem piStarDepth_imp (φ ψ : L.BoundedFormula α k) :
    piStarDepth (φ.imp ψ) = max (sigmaStarDepth φ) (piStarDepth ψ) := rfl
@[simp, grind =] theorem sigmaStarDepth_all (φ : L.BoundedFormula α (k + 1)) :
    sigmaStarDepth φ.all = max 1 (piStarDepth φ) + 1 := rfl
@[simp, grind =] theorem piStarDepth_all (φ : L.BoundedFormula α (k + 1)) :
    piStarDepth φ.all = max 1 (piStarDepth φ) := rfl
@[simp, grind =] theorem sigmaStarDepth_not (φ : L.BoundedFormula α k) :
    sigmaStarDepth (∼φ) = piStarDepth φ := by change sigmaStarDepth (φ.imp ⊥) = _; simp
@[simp, grind =] theorem piStarDepth_not (φ : L.BoundedFormula α k) :
    piStarDepth (∼φ) = sigmaStarDepth φ := by change piStarDepth (φ.imp ⊥) = _; simp
@[simp, grind =] theorem sigmaStarDepth_top : sigmaStarDepth (⊤ : L.BoundedFormula α k) = 0 := rfl
@[simp, grind =] theorem piStarDepth_top : piStarDepth (⊤ : L.BoundedFormula α k) = 0 := rfl
@[simp, grind =] theorem sigmaStarDepth_inf (φ ψ : L.BoundedFormula α k) :
    sigmaStarDepth (φ ⊓ ψ) = max (sigmaStarDepth φ) (sigmaStarDepth ψ) := by
  change sigmaStarDepth (∼(φ.imp (∼ψ))) = _; simp
@[simp, grind =] theorem piStarDepth_inf (φ ψ : L.BoundedFormula α k) :
    piStarDepth (φ ⊓ ψ) = max (piStarDepth φ) (piStarDepth ψ) := by
  change piStarDepth (∼(φ.imp (∼ψ))) = _; simp
@[simp, grind =] theorem sigmaStarDepth_sup (φ ψ : L.BoundedFormula α k) :
    sigmaStarDepth (φ ⊔ ψ) = max (sigmaStarDepth φ) (sigmaStarDepth ψ) := by
  change sigmaStarDepth ((∼φ).imp ψ) = _; simp
@[simp, grind =] theorem piStarDepth_sup (φ ψ : L.BoundedFormula α k) :
    piStarDepth (φ ⊔ ψ) = max (piStarDepth φ) (piStarDepth ψ) := by
  change piStarDepth ((∼φ).imp ψ) = _; simp
@[simp, grind =] theorem sigmaStarDepth_ex (φ : L.BoundedFormula α (k + 1)) :
    sigmaStarDepth φ.ex = max 1 (sigmaStarDepth φ) := by change sigmaStarDepth (∼(∼φ).all) = _; simp
@[simp, grind =] theorem piStarDepth_ex (φ : L.BoundedFormula α (k + 1)) :
    piStarDepth φ.ex = max 1 (sigmaStarDepth φ) + 1 := by change piStarDepth (∼(∼φ).all) = _; simp

private lemma starDepth_bound (φ : L.BoundedFormula α k) :
    sigmaStarDepth φ ≤ piStarDepth φ + 1 ∧ piStarDepth φ ≤ sigmaStarDepth φ + 1 := by
  induction φ with
  | falsum | equal _ _ | rel _ _ => simp
  | imp _ _ _ _ => simp only [sigmaStarDepth_imp, piStarDepth_imp]; omega
  | all _ _ => simp only [sigmaStarDepth_all, piStarDepth_all]; omega

/-- A bounded formula `φ` belongs to $\Sigma_n^*$ if `sigmaStarDepth φ ≤ n`. -/
def IsSigmaStar (n : ℕ) (φ : L.BoundedFormula α k) : Prop := sigmaStarDepth φ ≤ n
/-- A bounded formula `φ` belongs to $\Pi_n^*$ if `piStarDepth φ ≤ n`. -/
def IsPiStar (n : ℕ) (φ : L.BoundedFormula α k) : Prop := piStarDepth φ ≤ n

theorem isSigmaStar_def (n : ℕ) (φ : L.BoundedFormula α k) :
    φ.IsSigmaStar n = (sigmaStarDepth φ ≤ n) := rfl
theorem isPiStar_def (n : ℕ) (φ : L.BoundedFormula α k) :
    φ.IsPiStar n = (piStarDepth φ ≤ n) := rfl
@[simp, grind =] theorem isSigmaStar_iff (n : ℕ) (φ : L.BoundedFormula α k) :
    φ.IsSigmaStar n ↔ sigmaStarDepth φ ≤ n := Iff.rfl
@[simp, grind =] theorem isPiStar_iff (n : ℕ) (φ : L.BoundedFormula α k) :
    φ.IsPiStar n ↔ piStarDepth φ ≤ n := Iff.rfl

private lemma starDepth_zero_iff_isQF (φ : L.BoundedFormula α k) :
    (sigmaStarDepth φ = 0 ↔ φ.IsQF) ∧ (piStarDepth φ = 0 ↔ φ.IsQF) := by
  induction φ with
  | falsum => exact ⟨⟨fun _ ↦ .falsum, fun _ ↦ rfl⟩, ⟨fun _ ↦ .falsum, fun _ ↦ rfl⟩⟩
  | equal t₁ t₂ => exact ⟨⟨fun _ ↦ (IsAtomic.equal t₁ t₂).isQF, fun _ ↦ rfl⟩,
    ⟨fun _ ↦ (IsAtomic.equal t₁ t₂).isQF, fun _ ↦ rfl⟩⟩
  | rel R ts => exact ⟨⟨fun _ ↦ (IsAtomic.rel R ts).isQF, fun _ ↦ rfl⟩,
    ⟨fun _ ↦ (IsAtomic.rel R ts).isQF, fun _ ↦ rfl⟩⟩
  | imp φ ψ ih₁ ih₂ =>
    have hqf : φ.IsQF ∧ ψ.IsQF ↔ (φ.imp ψ).IsQF := ⟨fun ⟨a, b⟩ ↦ a.imp b,
      fun h ↦ by cases h with | of_isAtomic ha => cases ha | imp a b => exact ⟨a, b⟩⟩
    exact ⟨by simpa only [sigmaStarDepth_imp, Nat.max_eq_zero_iff, ih₁.2, ih₂.1] using hqf,
      by simpa only [piStarDepth_imp, Nat.max_eq_zero_iff, ih₁.1, ih₂.2] using hqf⟩
  | all θ _ => simp [not_all_isQF θ]

@[simp, grind =] theorem sigmaStarDepth_eq_zero_iff (φ : L.BoundedFormula α k) :
    sigmaStarDepth φ = 0 ↔ φ.IsQF := (starDepth_zero_iff_isQF φ).1
@[simp, grind =] theorem piStarDepth_eq_zero_iff (φ : L.BoundedFormula α k) :
    piStarDepth φ = 0 ↔ φ.IsQF := (starDepth_zero_iff_isQF φ).2
@[grind =] theorem isSigmaStar_zero_iff (φ : L.BoundedFormula α k) :
    φ.IsSigmaStar 0 ↔ φ.IsQF := by simp
@[grind =] theorem isPiStar_zero_iff (φ : L.BoundedFormula α k) :
    φ.IsPiStar 0 ↔ φ.IsQF := by simp
@[grind =] theorem isSigmaStar_not_iff (n : ℕ) (φ : L.BoundedFormula α k) :
    (∼φ).IsSigmaStar n ↔ φ.IsPiStar n := by simp
@[grind =] theorem isPiStar_not_iff (n : ℕ) (φ : L.BoundedFormula α k) :
    (∼φ).IsPiStar n ↔ φ.IsSigmaStar n := by simp

theorem IsSigmaStar.inf {φ ψ : L.BoundedFormula α k} (hφ : φ.IsSigmaStar n) (hψ : ψ.IsSigmaStar n) :
    (φ ⊓ ψ).IsSigmaStar n := by simp_all
theorem IsSigmaStar.sup {φ ψ : L.BoundedFormula α k} (hφ : φ.IsSigmaStar n) (hψ : ψ.IsSigmaStar n) :
    (φ ⊔ ψ).IsSigmaStar n := by simp_all
theorem IsPiStar.inf {φ ψ : L.BoundedFormula α k} (hφ : φ.IsPiStar n) (hψ : ψ.IsPiStar n) :
    (φ ⊓ ψ).IsPiStar n := by simp_all
theorem IsPiStar.sup {φ ψ : L.BoundedFormula α k} (hφ : φ.IsPiStar n) (hψ : ψ.IsPiStar n) :
    (φ ⊔ ψ).IsPiStar n := by simp_all
theorem IsSigmaStar.imp {φ ψ : L.BoundedFormula α k} (hφ : φ.IsPiStar n) (hψ : ψ.IsSigmaStar n) :
    (φ.imp ψ).IsSigmaStar n := by simp_all
theorem IsPiStar.imp {φ ψ : L.BoundedFormula α k} (hφ : φ.IsSigmaStar n) (hψ : ψ.IsPiStar n) :
    (φ.imp ψ).IsPiStar n := by simp_all
theorem IsSigmaStar.ex {φ : L.BoundedFormula α (k + 1)} (hφ : φ.IsSigmaStar (n + 1)) :
    φ.ex.IsSigmaStar (n + 1) := by simp only [isSigmaStar_iff, sigmaStarDepth_ex] at hφ ⊢; omega
theorem IsPiStar.all {φ : L.BoundedFormula α (k + 1)} (hφ : φ.IsPiStar (n + 1)) :
    φ.all.IsPiStar (n + 1) := by simp only [isPiStar_iff, piStarDepth_all] at hφ ⊢; omega
theorem IsSigmaStar.mono {φ : L.BoundedFormula α k} (hφ : φ.IsSigmaStar m) (hmn : m ≤ n) :
    φ.IsSigmaStar n := le_trans hφ hmn
theorem IsPiStar.mono {φ : L.BoundedFormula α k} (hφ : φ.IsPiStar m) (hmn : m ≤ n) :
    φ.IsPiStar n := le_trans hφ hmn
theorem IsSigmaStar.isPiStar_succ {φ : L.BoundedFormula α k} (hφ : φ.IsSigmaStar n) :
    φ.IsPiStar (n + 1) := le_trans (starDepth_bound φ).2 (Nat.add_le_add_right hφ 1)
theorem IsPiStar.isSigmaStar_succ {φ : L.BoundedFormula α k} (hφ : φ.IsPiStar n) :
    φ.IsSigmaStar (n + 1) := le_trans (starDepth_bound φ).1 (Nat.add_le_add_right hφ 1)

private theorem isSigma_and_isPi_to_star : ∀ n : ℕ,
    (∀ {k : ℕ} {φ : L.BoundedFormula α k}, IsSigma n φ → φ.IsSigmaStar n) ∧
      (∀ {k : ℕ} {φ : L.BoundedFormula α k}, IsPi n φ → φ.IsPiStar n)
  | 0 => ⟨fun h ↦ (isSigmaStar_zero_iff _).2 h, fun h ↦ (isPiStar_zero_iff _).2 h⟩
  | n + 1 =>
    let ih := isSigma_and_isPi_to_star n
    ⟨fun h ↦ IsSigmaSucc.recOn h (fun h' ↦ (ih.2 h').isSigmaStar_succ) fun _ ihEx ↦ ihEx.ex,
     fun h ↦ IsPiSucc.recOn h (fun h' ↦ (ih.1 h').isPiStar_succ) fun _ ihAll ↦ ihAll.all⟩

/-- Every syntactic prenex $\Sigma_n$ formula is $\Sigma_n^*$. -/
theorem IsSigma.isSigmaStar {φ : L.BoundedFormula α k} (h : IsSigma n φ) : φ.IsSigmaStar n :=
  (isSigma_and_isPi_to_star n).1 h
/-- Every syntactic prenex $\Pi_n$ formula is $\Pi_n^*$. -/
theorem IsPi.isPiStar {φ : L.BoundedFormula α k} (h : IsPi n φ) : φ.IsPiStar n :=
  (isSigma_and_isPi_to_star n).2 h

private lemma starDepth_relabel (g : α → β ⊕ Fin m) :
    ∀ {k : ℕ} (φ : L.BoundedFormula α k), starDepth (φ.relabel g) = starDepth φ
  | _, .falsum | _, .equal _ _ | _, .rel _ _ => rfl
  | _, .imp φ ψ => by simp [starDepth, relabel_imp, starDepth_relabel g φ, starDepth_relabel g ψ]
  | _, .all φ => by simp [starDepth, relabel_all, starDepth_relabel g φ]

private lemma starDepth_castLE :
    ∀ {m n : ℕ} (h : m ≤ n) (φ : L.BoundedFormula α m), starDepth (φ.castLE h) = starDepth φ
  | _, _, _, .falsum | _, _, _, .equal _ _ | _, _, _, .rel _ _ => rfl
  | _, _, h, .imp φ ψ => by
    simp [starDepth, BoundedFormula.castLE, starDepth_castLE h φ, starDepth_castLE h ψ]
  | _, _, h, .all φ => by
    simp [starDepth, BoundedFormula.castLE, starDepth_castLE (Nat.add_le_add_right h 1) φ]

private lemma starDepth_liftAt :
    ∀ {k : ℕ} (n' m : ℕ) (φ : L.BoundedFormula α k), starDepth (φ.liftAt n' m) = starDepth φ
  | _, _, _, .falsum | _, _, _, .equal _ _ | _, _, _, .rel _ _ => rfl
  | _, n', m, .imp φ ψ => by
    change starDepth ((φ.liftAt n' m).imp (ψ.liftAt n' m)) = _
    simp [starDepth, starDepth_liftAt n' m φ, starDepth_liftAt n' m ψ]
  | _, n', m, .all φ => by
    change starDepth (((φ.liftAt n' m).castLE _).all) = _
    simp [starDepth, starDepth_castLE, starDepth_liftAt n' m φ]

theorem IsSigmaStar.relabel {φ : L.BoundedFormula α k} (h : φ.IsSigmaStar n) (g : α → β ⊕ Fin m) :
    (φ.relabel g).IsSigmaStar n := by simpa [IsSigmaStar, sigmaStarDepth, starDepth_relabel] using h
theorem IsPiStar.relabel {φ : L.BoundedFormula α k} (h : φ.IsPiStar n) (g : α → β ⊕ Fin m) :
    (φ.relabel g).IsPiStar n := by simpa [IsPiStar, piStarDepth, starDepth_relabel] using h
theorem IsSigmaStar.castLE {hle : m ≤ l} {φ : L.BoundedFormula α m} (h : φ.IsSigmaStar n) :
    (φ.castLE hle).IsSigmaStar n := by simpa [IsSigmaStar, sigmaStarDepth, starDepth_castLE] using h
theorem IsPiStar.castLE {hle : m ≤ l} {φ : L.BoundedFormula α m} (h : φ.IsPiStar n) :
    (φ.castLE hle).IsPiStar n := by simpa [IsPiStar, piStarDepth, starDepth_castLE] using h
theorem IsSigmaStar.liftAt {φ : L.BoundedFormula α k} (h : φ.IsSigmaStar n) :
    (φ.liftAt n' m).IsSigmaStar n := by
  simpa [IsSigmaStar, sigmaStarDepth, starDepth_liftAt] using h
theorem IsPiStar.liftAt {φ : L.BoundedFormula α k} (h : φ.IsPiStar n) :
    (φ.liftAt n' m).IsPiStar n := by simpa [IsPiStar, piStarDepth, starDepth_liftAt] using h

end SigmaStar

end BoundedFormula

section SigmaStarCoding

/-- Gödel-code computation of `(sigmaStarDepth, piStarDepth)` on bounded-formula codes. -/
def starDepthCode (c : ℕ) : ℕ × ℕ :=
  match c.unpair.1 with
  | 3 =>
    let b₁ := c.unpair.2.unpair.1; let b₂ := c.unpair.2.unpair.2
    let p₁ := if _ : b₁ < c then starDepthCode b₁ else (0, 0)
    let p₂ := if _ : b₂ < c then starDepthCode b₂ else (0, 0)
    (max p₁.2 p₂.1, max p₁.1 p₂.2)
  | 4 =>
    let b := c.unpair.2
    let p := if _ : b < c then starDepthCode b else (0, 0)
    (max 1 p.2 + 1, max 1 p.2)
  | _ => (0, 0)
termination_by c

/-- Gödel-code computation of `sigmaStarDepth`. -/
def sigmaStarDepthCode (c : ℕ) : ℕ := (starDepthCode c).1
/-- Gödel-code computation of `piStarDepth`. -/
def piStarDepthCode (c : ℕ) : ℕ := (starDepthCode c).2
theorem sigmaStarDepthCode_def (c : ℕ) : sigmaStarDepthCode c = (starDepthCode c).1 := rfl
theorem piStarDepthCode_def (c : ℕ) : piStarDepthCode c = (starDepthCode c).2 := rfl

/-- `starDepthCode` is primitive recursive. -/
theorem primrec_starDepthCode : Primrec starDepthCode := by
  let S := ℕ × ℕ
  have htag := primrec_unpair1.comp (Primrec.list_length (α := S))
  have hbody := primrec_unpair2.comp (Primrec.list_length (α := S))
  have hget : ∀ {f : List S → ℕ}, Primrec f →
      Primrec fun hist : List S ↦ hist.getD (f hist) (0, 0) :=
    fun hf ↦ (Primrec.list_getD ((0, 0) : S)).comp (Primrec.id (α := List S)) hf
  have h1 := hget (primrec_unpair1.comp hbody); have h2 := hget (primrec_unpair2.comp hbody)
  have himp := (primrec_max.comp (Primrec.snd.comp h1) (Primrec.fst.comp h2)).pair
    (primrec_max.comp (Primrec.fst.comp h1) (Primrec.snd.comp h2))
  have hall := (Primrec.succ.comp (primrec_max.comp (Primrec.const 1)
    (Primrec.snd.comp (hget hbody)))).pair (primrec_max.comp (Primrec.const 1)
      (Primrec.snd.comp (hget hbody)))
  have hstep : Primrec₂ fun (_ : Unit) (hist : List S) ↦ some (if hist.length.unpair.1 = 3 then
      (max (hist.getD hist.length.unpair.2.unpair.1 (0, 0)).2
        (hist.getD hist.length.unpair.2.unpair.2 (0, 0)).1,
       max (hist.getD hist.length.unpair.2.unpair.1 (0, 0)).1
        (hist.getD hist.length.unpair.2.unpair.2 (0, 0)).2)
    else if hist.length.unpair.1 = 4 then
      (max 1 (hist.getD hist.length.unpair.2 (0, 0)).2 + 1,
       max 1 (hist.getD hist.length.unpair.2 (0, 0)).2) else (0, 0)) :=
    (Primrec.option_some.comp (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) himp
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) hall (Primrec.const (0, 0))))).comp
      Primrec.snd |>.to₂
  refine (Primrec.nat_strong_rec (fun (_ : Unit) c ↦ starDepthCode c) hstep fun _ c ↦ ?_).comp
    (Primrec.const ()) Primrec.id
  conv_rhs => rw [starDepthCode]
  simp only [List.length_map, List.length_range, Option.some.injEq]
  rcases h : c.unpair.1 with _ | _ | _ | _ | _ | _ <;>
    simp only [↓reduceIte, list_getD_range_map] <;> rfl

/-- `sigmaStarDepthCode` is primitive recursive. -/
theorem primrec_sigmaStarDepthCode : Primrec sigmaStarDepthCode :=
  Primrec.fst.comp primrec_starDepthCode
/-- `piStarDepthCode` is primitive recursive. -/
theorem primrec_piStarDepthCode : Primrec piStarDepthCode :=
  Primrec.snd.comp primrec_starDepthCode

/-- `starDepthCode` computes `(sigmaStarDepth, piStarDepth)` on encoded bounded formulas. -/
theorem starDepthCode_encodeBoundedFormula {L : Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] {k : ℕ} (φ : L.BoundedFormula α k) :
    starDepthCode (encodeBoundedFormula φ) = BoundedFormula.starDepth φ := by
  induction φ with
  | falsum => rw [starDepthCode]; rfl
  | equal _ _ => rw [starDepthCode, encodeBoundedFormula_equal, equalCode_def, Nat.unpair_pair]; rfl
  | rel _ _ => rw [starDepthCode, encodeBoundedFormula_rel, relCode_def, Nat.unpair_pair]; rfl
  | imp φ₁ φ₂ ih₁ ih₂ =>
    have h₁ := lt_impCode_left (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
    have h₂ := lt_impCode_right (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
    rw [starDepthCode, encodeBoundedFormula_imp, impCode_def, Nat.unpair_pair]
    dsimp only; rw [Nat.unpair_pair]
    simp only [impCode_def] at h₁ h₂; simp only [h₁, h₂, ↓reduceDIte, ih₁, ih₂]; rfl
  | all φ ih =>
    have hlt := lt_allCode (encodeBoundedFormula φ)
    rw [starDepthCode, encodeBoundedFormula_all, allCode_def, Nat.unpair_pair]
    dsimp only; simp only [allCode_def] at hlt; simp only [hlt, ↓reduceDIte, ih]; rfl

@[simp, grind =] theorem sigmaStarDepthCode_encodeBoundedFormula {L : Language.{0, 0}}
    [ComputableLanguage L] {α : Type*} [Encodable α] {k : ℕ} (φ : L.BoundedFormula α k) :
    sigmaStarDepthCode (encodeBoundedFormula φ) = BoundedFormula.sigmaStarDepth φ :=
  congrArg Prod.fst (starDepthCode_encodeBoundedFormula φ)

@[simp, grind =] theorem piStarDepthCode_encodeBoundedFormula {L : Language.{0, 0}}
    [ComputableLanguage L] {α : Type*} [Encodable α] {k : ℕ} (φ : L.BoundedFormula α k) :
    piStarDepthCode (encodeBoundedFormula φ) = BoundedFormula.piStarDepth φ :=
  congrArg Prod.snd (starDepthCode_encodeBoundedFormula φ)

/-- If membership of a sentence `σ` in `P` is characterized by `d (encodeBoundedFormula σ) ≤ n`
for a computable function `d : ℕ → ℕ`, then `theoryCodes L {σ | P σ}` is computable. -/
theorem computablePred_theoryCodes_of_depth (L : Language.{0, 0}) [ComputableLanguage L]
    {P : L.Sentence → Prop} {d : ℕ → ℕ} (hd : Computable d) (n : ℕ)
    (hiff : ∀ σ : L.Sentence, P σ ↔ d (encodeBoundedFormula σ) ≤ n) :
    ComputablePred (theoryCodes L {σ : L.Sentence | P σ}) := by
  classical
  have hle : ComputablePred fun c : ℕ ↦ d c ≤ n := Computable.computablePred
    ((Primrec.nat_le.decide.to_comp.comp hd (Computable.const n)).of_eq fun _ ↦ by simp)
  have hand : ComputablePred fun c : ℕ ↦ isSentenceCode L c ∧ d c ≤ n := Computable.computablePred
    ((Primrec.and.to_comp.comp (computablePred_isSentenceCode L).decide hle.decide).of_eq
      fun _ ↦ by simp)
  refine hand.of_eq fun c ↦ ⟨fun ⟨⟨σ, hσ⟩, hc⟩ ↦ ⟨σ, (hiff σ).2
    (by simpa [← hσ, encodeSentence_def, encodeFormula_def] using hc), hσ⟩,
    fun ⟨σ, hσ, hEq⟩ ↦ ⟨⟨σ, hEq⟩,
      by simpa [← hEq, encodeSentence_def, encodeFormula_def] using (hiff σ).1 hσ⟩⟩

/-- The set of Gödel codes of $\Sigma_n^*$ sentences in any computable language `L` is
computable. -/
theorem computablePred_isSigmaStar_codes (L : Language.{0, 0}) [ComputableLanguage L] (n : ℕ) :
    ComputablePred (theoryCodes L {σ : L.Sentence | σ.IsSigmaStar n}) :=
  computablePred_theoryCodes_of_depth L primrec_sigmaStarDepthCode.to_comp n fun σ ↦ by
    simp [BoundedFormula.isSigmaStar_iff]

/-- The set of Gödel codes of $\Pi_n^*$ sentences in any computable language `L` is
computable. -/
theorem computablePred_isPiStar_codes (L : Language.{0, 0}) [ComputableLanguage L] (n : ℕ) :
    ComputablePred (theoryCodes L {σ : L.Sentence | σ.IsPiStar n}) :=
  computablePred_theoryCodes_of_depth L primrec_piStarDepthCode.to_comp n fun σ ↦ by
    simp [BoundedFormula.isPiStar_iff]

end SigmaStarCoding

/-! ### 2. Shared Collapsing-Depth Helper and Arithmetical Hierarchy $\Sigma_n / \Pi_n$ -/

namespace BoundedFormula

section CollapseHelper

/-- Simultaneous $(\Sigma_n, \Pi_n)$ depth collapsing every subformula satisfying `C` to
`(0, 0)`. -/
noncomputable def collapseDepth {L : Language} {α : Type*}
    (C : ∀ {k : ℕ}, L.BoundedFormula α k → Prop) : ∀ {k : ℕ}, L.BoundedFormula α k → ℕ × ℕ
  | _, .falsum | _, .equal _ _ | _, .rel _ _ => (0, 0)
  | _, .imp φ ψ => @ite _ (C (φ.imp ψ)) (Classical.propDecidable _) (0, 0)
      (let p := collapseDepth C φ; let q := collapseDepth C ψ; (max p.2 q.1, max p.1 q.2))
  | _, .all φ => @ite _ (C φ.all) (Classical.propDecidable _) (0, 0)
      (let p := collapseDepth C φ; (max 1 p.2 + 1, max 1 p.2))

@[simp, grind =] theorem collapseDepth_falsum {L : Language} {α : Type*}
    (C : ∀ {k : ℕ}, L.BoundedFormula α k → Prop) {k : ℕ} :
    collapseDepth C (falsum : L.BoundedFormula α k) = (0, 0) := rfl

@[simp, grind =] theorem collapseDepth_bot {L : Language} {α : Type*}
    (C : ∀ {k : ℕ}, L.BoundedFormula α k → Prop) {k : ℕ} :
    collapseDepth C (⊥ : L.BoundedFormula α k) = (0, 0) := rfl

@[simp, grind =] theorem collapseDepth_equal {L : Language} {α : Type*}
    (C : ∀ {k : ℕ}, L.BoundedFormula α k → Prop) {k : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin k)) :
    collapseDepth C (equal t₁ t₂) = (0, 0) := rfl

@[simp, grind =] theorem collapseDepth_rel {L : Language} {α : Type*}
    (C : ∀ {k : ℕ}, L.BoundedFormula α k → Prop) {k l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin k)) :
    collapseDepth C (rel R ts) = (0, 0) := rfl

/-- Every formula satisfying `C` has `collapseDepth C φ = (0, 0)`. -/
theorem collapseDepth_of {L : Language} {α : Type*}
    (C : ∀ {k : ℕ}, L.BoundedFormula α k → Prop) {k : ℕ} {φ : L.BoundedFormula α k}
    (h : C φ) : collapseDepth C φ = (0, 0) := by cases φ <;> simp [collapseDepth, h]

/-- Non-collapsed implication step for `collapseDepth`. -/
theorem collapseDepth_imp_of_not {L : Language} {α : Type*}
    (C : ∀ {k : ℕ}, L.BoundedFormula α k → Prop) {k : ℕ} {φ ψ : L.BoundedFormula α k}
    (h : ¬ C (φ.imp ψ)) :
    collapseDepth C (φ.imp ψ) =
      (max (collapseDepth C φ).2 (collapseDepth C ψ).1,
       max (collapseDepth C φ).1 (collapseDepth C ψ).2) := by
  simp [collapseDepth, h]

/-- Non-collapsed universal quantification step for `collapseDepth`. -/
theorem collapseDepth_all_of_not {L : Language} {α : Type*}
    (C : ∀ {k : ℕ}, L.BoundedFormula α k → Prop) {k : ℕ} {φ : L.BoundedFormula α (k + 1)}
    (h : ¬ C φ.all) :
    collapseDepth C φ.all =
      (max 1 (collapseDepth C φ).2 + 1, max 1 (collapseDepth C φ).2) := by
  simp [collapseDepth, h]

private lemma collapseDepth_bound {L : Language} {α : Type*}
    (C : ∀ {k : ℕ}, L.BoundedFormula α k → Prop) :
    ∀ {k : ℕ} (φ : L.BoundedFormula α k),
      (collapseDepth C φ).1 ≤ (collapseDepth C φ).2 + 1 ∧
      (collapseDepth C φ).2 ≤ (collapseDepth C φ).1 + 1
  | _, .falsum | _, .equal _ _ | _, .rel _ _ => ⟨by simp, by simp⟩
  | _, .imp φ ψ => by
    by_cases h : C (φ.imp ψ)
    · simp [collapseDepth_of C h]
    · have := collapseDepth_bound C φ; have := collapseDepth_bound C ψ
      simp [collapseDepth, h]; omega
  | _, .all φ => by
    by_cases h : C φ.all
    · simp [collapseDepth_of C h]
    · simp [collapseDepth, h]; omega

private lemma collapseDepth_zero_iff {L : Language} {α : Type*}
    (C : ∀ {k : ℕ}, L.BoundedFormula α k → Prop)
    (h0 : ∀ {k}, C (falsum : L.BoundedFormula α k))
    (heq : ∀ {k} (t₁ t₂ : L.Term (α ⊕ Fin k)), C (equal t₁ t₂))
    (hrel : ∀ {k l} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin k)), C (rel R ts))
    (himp : ∀ {k} {φ ψ : L.BoundedFormula α k}, C φ → C ψ → C (φ.imp ψ)) :
    ∀ {k : ℕ} (φ : L.BoundedFormula α k),
      ((collapseDepth C φ).1 = 0 ↔ C φ) ∧ ((collapseDepth C φ).2 = 0 ↔ C φ)
  | _, .falsum => ⟨⟨fun _ ↦ h0, fun _ ↦ rfl⟩, ⟨fun _ ↦ h0, fun _ ↦ rfl⟩⟩
  | _, .equal t₁ t₂ => ⟨⟨fun _ ↦ heq t₁ t₂, fun _ ↦ rfl⟩, ⟨fun _ ↦ heq t₁ t₂, fun _ ↦ rfl⟩⟩
  | _, .rel R ts => ⟨⟨fun _ ↦ hrel R ts, fun _ ↦ rfl⟩, ⟨fun _ ↦ hrel R ts, fun _ ↦ rfl⟩⟩
  | _, .imp φ ψ => by
    by_cases h : C (φ.imp ψ)
    · simp [collapseDepth_of C h, h]
    · have ih₁ := collapseDepth_zero_iff C h0 heq hrel himp φ
      have ih₂ := collapseDepth_zero_iff C h0 heq hrel himp ψ
      have hnot : ¬ (C φ ∧ C ψ) := fun ⟨h₁, h₂⟩ ↦ h (himp h₁ h₂)
      simp only [collapseDepth, h, ↓reduceIte, Nat.max_eq_zero_iff, ih₁.1, ih₁.2,
        ih₂.1, ih₂.2, iff_false]; exact ⟨hnot, hnot⟩
  | _, .all φ => by by_cases h : C φ.all <;> simp [collapseDepth, h]

private lemma collapseDepth_relabel_le {L : Language} {α β : Type*}
    (C₁ : ∀ {k : ℕ}, L.BoundedFormula α k → Prop)
    (C₂ : ∀ {k : ℕ}, L.BoundedFormula β k → Prop) {m : ℕ} (g : α → β ⊕ Fin m)
    (hC : ∀ {k} {φ : L.BoundedFormula α k}, C₁ φ → C₂ (φ.relabel g)) :
    ∀ {k : ℕ} (φ : L.BoundedFormula α k),
      (collapseDepth C₂ (φ.relabel g)).1 ≤ (collapseDepth C₁ φ).1 ∧
      (collapseDepth C₂ (φ.relabel g)).2 ≤ (collapseDepth C₁ φ).2
  | _, .falsum | _, .equal _ _ | _, .rel _ _ => ⟨le_rfl, le_rfl⟩
  | _, .imp φ ψ => by
    rw [relabel_imp]
    by_cases h : C₁ (φ.imp ψ)
    · simp [collapseDepth_of C₂ (relabel_imp g φ ψ ▸ hC h)]
    · have := collapseDepth_relabel_le C₁ C₂ g hC φ; have := collapseDepth_relabel_le C₁ C₂ g hC ψ
      by_cases hr : C₂ (φ.relabel g ⟹ ψ.relabel g)
      · simp [collapseDepth_of C₂ hr]
      · simp only [collapseDepth, h, hr, ↓reduceIte]; constructor <;> omega
  | _, .all φ => by
    rw [relabel_all]
    by_cases h : C₁ φ.all
    · simp [collapseDepth_of C₂ (relabel_all g φ ▸ hC h)]
    · have := collapseDepth_relabel_le C₁ C₂ g hC φ
      by_cases hr : C₂ (∀' φ.relabel g)
      · simp [collapseDepth_of C₂ hr]
      · simp only [collapseDepth, h, hr, ↓reduceIte]; constructor <;> omega

private lemma collapseDepth_castLE_eq {L : Language} {α : Type*}
    (C : ∀ {k : ℕ}, L.BoundedFormula α k → Prop) {m k : ℕ} (h : m = k) (h' : m ≤ k)
    (φ : L.BoundedFormula α m) : collapseDepth C (φ.castLE h') = collapseDepth C φ := by
  subst h; simp

private lemma collapseDepth_liftAt_le {L : Language} {α : Type*}
    (C : ∀ {k : ℕ}, L.BoundedFormula α k → Prop)
    (hC : ∀ {k n' m : ℕ} {φ : L.BoundedFormula α k}, m ≤ k → C φ → C (φ.liftAt n' m)) :
    ∀ {k n' m : ℕ}, m ≤ k → ∀ (φ : L.BoundedFormula α k),
      (collapseDepth C (φ.liftAt n' m)).1 ≤ (collapseDepth C φ).1 ∧
      (collapseDepth C (φ.liftAt n' m)).2 ≤ (collapseDepth C φ).2
  | _, _, _, _, .falsum | _, _, _, _, .equal _ _ | _, _, _, _, .rel _ _ => ⟨le_rfl, le_rfl⟩
  | _, n', m, hm, .imp φ ψ => by
    by_cases h : C (φ.imp ψ)
    · simp [collapseDepth_of C (hC hm h)]
    · have := collapseDepth_liftAt_le C hC (n' := n') hm φ
      have := collapseDepth_liftAt_le C hC (n' := n') hm ψ
      change (collapseDepth C ((φ.liftAt n' m).imp (ψ.liftAt n' m))).1 ≤ _ ∧
        (collapseDepth C ((φ.liftAt n' m).imp (ψ.liftAt n' m))).2 ≤ _
      by_cases hr : C ((φ.liftAt n' m).imp (ψ.liftAt n' m))
      · simp [collapseDepth_of C hr]
      · simp only [collapseDepth, h, hr, ↓reduceIte]; constructor <;> omega
  | k, n', m, hm, .all φ => by
    by_cases h : C φ.all
    · simp [collapseDepth_of C (hC hm h)]
    · have := collapseDepth_liftAt_le C hC (n' := n') (hm.trans k.le_succ) φ
      have hle : k + 1 + n' ≤ k + n' + 1 := by omega
      change (collapseDepth C (((φ.liftAt n' m).castLE hle).all)).1 ≤ _ ∧
        (collapseDepth C (((φ.liftAt n' m).castLE hle).all)).2 ≤ _
      by_cases hr : C (((φ.liftAt n' m).castLE hle).all)
      · rw [collapseDepth_of C hr]; simp
      · have hcast := collapseDepth_castLE_eq C (by omega) hle (φ.liftAt n' m)
        simp only [collapseDepth, h, hr, ↓reduceIte, hcast]; constructor <;> omega

end CollapseHelper

section ArithHierarchy

variable {L : Language} [L.IsOrdered] {α β : Type*} {k l m n n' : ℕ}

/-- Simultaneous $(\Sigma_n, \Pi_n)$ depth over `IsOrderDelta0` for bounded formulas over an
ordered language `L`, collapsing every `IsOrderDelta0` subformula to `(0, 0)`. -/
noncomputable def arithDepth (φ : L.BoundedFormula α k) : ℕ × ℕ := collapseDepth IsOrderDelta0 φ
/-- The arithmetical $\Sigma$-depth over `IsOrderDelta0`. -/
noncomputable def arithSigmaDepth (φ : L.BoundedFormula α k) : ℕ := (arithDepth φ).1
/-- The arithmetical $\Pi$-depth over `IsOrderDelta0`. -/
noncomputable def arithPiDepth (φ : L.BoundedFormula α k) : ℕ := (arithDepth φ).2

theorem arithDepth_def (φ : L.BoundedFormula α k) : arithDepth φ = collapseDepth IsOrderDelta0 φ :=
  rfl
theorem arithSigmaDepth_def (φ : L.BoundedFormula α k) : arithSigmaDepth φ = (arithDepth φ).1 := rfl
theorem arithPiDepth_def (φ : L.BoundedFormula α k) : arithPiDepth φ = (arithDepth φ).2 := rfl

@[simp, grind =] theorem arithSigmaDepth_falsum :
    arithSigmaDepth (falsum : L.BoundedFormula α k) = 0 := rfl
@[simp, grind =] theorem arithPiDepth_falsum :
    arithPiDepth (falsum : L.BoundedFormula α k) = 0 := rfl
@[simp, grind =] theorem arithSigmaDepth_bot : arithSigmaDepth (⊥ : L.BoundedFormula α k) = 0 := rfl
@[simp, grind =] theorem arithPiDepth_bot : arithPiDepth (⊥ : L.BoundedFormula α k) = 0 := rfl
@[simp, grind =] theorem arithSigmaDepth_equal (t₁ t₂ : L.Term (α ⊕ Fin k)) :
    arithSigmaDepth (equal t₁ t₂) = 0 := rfl
@[simp, grind =] theorem arithPiDepth_equal (t₁ t₂ : L.Term (α ⊕ Fin k)) :
    arithPiDepth (equal t₁ t₂) = 0 := rfl
@[simp, grind =] theorem arithSigmaDepth_bdEqual (t₁ t₂ : L.Term (α ⊕ Fin k)) :
    arithSigmaDepth (t₁.bdEqual t₂) = 0 := rfl
@[simp, grind =] theorem arithPiDepth_bdEqual (t₁ t₂ : L.Term (α ⊕ Fin k)) :
    arithPiDepth (t₁.bdEqual t₂) = 0 := rfl
@[simp, grind =] theorem arithSigmaDepth_rel (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin k)) :
    arithSigmaDepth (rel R ts) = 0 := rfl
@[simp, grind =] theorem arithPiDepth_rel (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin k)) :
    arithPiDepth (rel R ts) = 0 := rfl

theorem arithDepth_of_isOrderDelta0 {φ : L.BoundedFormula α k} (h : φ.IsOrderDelta0) :
    arithDepth φ = (0, 0) := collapseDepth_of IsOrderDelta0 h
theorem arithSigmaDepth_of_isOrderDelta0 {φ : L.BoundedFormula α k} (h : φ.IsOrderDelta0) :
    arithSigmaDepth φ = 0 := congrArg Prod.fst (arithDepth_of_isOrderDelta0 h)
theorem arithPiDepth_of_isOrderDelta0 {φ : L.BoundedFormula α k} (h : φ.IsOrderDelta0) :
    arithPiDepth φ = 0 := congrArg Prod.snd (arithDepth_of_isOrderDelta0 h)
theorem arithSigmaDepth_imp_of_not {φ ψ : L.BoundedFormula α k} (h : ¬ (φ.imp ψ).IsOrderDelta0) :
    arithSigmaDepth (φ.imp ψ) = max (arithPiDepth φ) (arithSigmaDepth ψ) := by
  simp [arithSigmaDepth, arithPiDepth, arithDepth, collapseDepth, h]
theorem arithPiDepth_imp_of_not {φ ψ : L.BoundedFormula α k} (h : ¬ (φ.imp ψ).IsOrderDelta0) :
    arithPiDepth (φ.imp ψ) = max (arithSigmaDepth φ) (arithPiDepth ψ) := by
  simp [arithSigmaDepth, arithPiDepth, arithDepth, collapseDepth, h]
theorem arithSigmaDepth_all_of_not {φ : L.BoundedFormula α (k + 1)} (h : ¬ φ.all.IsOrderDelta0) :
    arithSigmaDepth φ.all = max 1 (arithPiDepth φ) + 1 := by
  simp [arithSigmaDepth, arithPiDepth, arithDepth, collapseDepth, h]
theorem arithPiDepth_all_of_not {φ : L.BoundedFormula α (k + 1)} (h : ¬ φ.all.IsOrderDelta0) :
    arithPiDepth φ.all = max 1 (arithPiDepth φ) := by
  simp [arithPiDepth, arithDepth, collapseDepth, h]

theorem arithSigmaDepth_imp_le (φ ψ : L.BoundedFormula α k) :
    arithSigmaDepth (φ.imp ψ) ≤ max (arithPiDepth φ) (arithSigmaDepth ψ) := by
  by_cases h : (φ.imp ψ).IsOrderDelta0
  · simp [arithSigmaDepth_of_isOrderDelta0 h]
  · simp [arithSigmaDepth_imp_of_not h]
theorem arithPiDepth_imp_le (φ ψ : L.BoundedFormula α k) :
    arithPiDepth (φ.imp ψ) ≤ max (arithSigmaDepth φ) (arithPiDepth ψ) := by
  by_cases h : (φ.imp ψ).IsOrderDelta0
  · simp [arithPiDepth_of_isOrderDelta0 h]
  · simp [arithPiDepth_imp_of_not h]
theorem arithSigmaDepth_not_le (φ : L.BoundedFormula α k) :
    arithSigmaDepth (∼φ) ≤ arithPiDepth φ := (arithSigmaDepth_imp_le φ ⊥).trans (by simp)
theorem arithPiDepth_not_le (φ : L.BoundedFormula α k) :
    arithPiDepth (∼φ) ≤ arithSigmaDepth φ := (arithPiDepth_imp_le φ ⊥).trans (by simp)

/-- A bounded formula `φ` over `[L.IsOrdered]` belongs to $\Sigma_n$ over $\Delta_0$ if
`arithSigmaDepth φ ≤ n`. -/
def IsArithSigma (n : ℕ) (φ : L.BoundedFormula α k) : Prop := arithSigmaDepth φ ≤ n
/-- A bounded formula `φ` over `[L.IsOrdered]` belongs to $\Pi_n$ over $\Delta_0$ if
`arithPiDepth φ ≤ n`. -/
def IsArithPi (n : ℕ) (φ : L.BoundedFormula α k) : Prop := arithPiDepth φ ≤ n

theorem isArithSigma_def (n : ℕ) (φ : L.BoundedFormula α k) :
    φ.IsArithSigma n = (arithSigmaDepth φ ≤ n) := rfl
theorem isArithPi_def (n : ℕ) (φ : L.BoundedFormula α k) :
    φ.IsArithPi n = (arithPiDepth φ ≤ n) := rfl
@[simp, grind =] theorem isArithSigma_iff (n : ℕ) (φ : L.BoundedFormula α k) :
    φ.IsArithSigma n ↔ arithSigmaDepth φ ≤ n := Iff.rfl
@[simp, grind =] theorem isArithPi_iff (n : ℕ) (φ : L.BoundedFormula α k) :
    φ.IsArithPi n ↔ arithPiDepth φ ≤ n := Iff.rfl

private lemma arithDepth_zero_iff_isOrderDelta0 (φ : L.BoundedFormula α k) :
    (arithSigmaDepth φ = 0 ↔ φ.IsOrderDelta0) ∧ (arithPiDepth φ = 0 ↔ φ.IsOrderDelta0) :=
  collapseDepth_zero_iff IsOrderDelta0 .falsum (fun t₁ t₂ ↦ (IsAtomic.equal t₁ t₂).isOrderDelta0)
    (fun R ts ↦ (IsAtomic.rel R ts).isOrderDelta0) (fun {_ _ _} h₁ h₂ ↦ h₁.imp h₂) φ

@[simp, grind =] theorem arithSigmaDepth_eq_zero_iff (φ : L.BoundedFormula α k) :
    arithSigmaDepth φ = 0 ↔ φ.IsOrderDelta0 := (arithDepth_zero_iff_isOrderDelta0 φ).1
@[simp, grind =] theorem arithPiDepth_eq_zero_iff (φ : L.BoundedFormula α k) :
    arithPiDepth φ = 0 ↔ φ.IsOrderDelta0 := (arithDepth_zero_iff_isOrderDelta0 φ).2
@[grind =] theorem isArithSigma_zero_iff (φ : L.BoundedFormula α k) :
    φ.IsArithSigma 0 ↔ φ.IsOrderDelta0 := by simp
@[grind =] theorem isArithPi_zero_iff (φ : L.BoundedFormula α k) :
    φ.IsArithPi 0 ↔ φ.IsOrderDelta0 := by simp

theorem IsOrderDelta0.isArithSigma {φ : L.BoundedFormula α k} (h : φ.IsOrderDelta0) (n : ℕ) :
    φ.IsArithSigma n := by simp [IsArithSigma, arithSigmaDepth_of_isOrderDelta0 h]
theorem IsOrderDelta0.isArithPi {φ : L.BoundedFormula α k} (h : φ.IsOrderDelta0) (n : ℕ) :
    φ.IsArithPi n := by simp [IsArithPi, arithPiDepth_of_isOrderDelta0 h]
theorem IsArithPi.not {φ : L.BoundedFormula α k} (h : φ.IsArithPi n) : (∼φ).IsArithSigma n :=
  le_trans (arithSigmaDepth_not_le φ) h
theorem IsArithSigma.not {φ : L.BoundedFormula α k} (h : φ.IsArithSigma n) : (∼φ).IsArithPi n :=
  le_trans (arithPiDepth_not_le φ) h

private lemma arithDepth_bdExLe_inner (t : L.Term (α ⊕ Fin k))
    {ψ : L.BoundedFormula α (k + 1)} (hψ : ψ.IsOrderDelta0) :
    let θ := ∀' (((Term.var (Sum.inr (Fin.last k))).le
      (t.relabel (Sum.map id Fin.castSucc))) ⊓ ψ).not
    arithSigmaDepth θ ≤ 2 ∧ arithPiDepth θ ≤ 1 := by
  intro θ; by_cases ha : θ.IsOrderDelta0
  · simp [arithSigmaDepth_of_isOrderDelta0 ha, arithPiDepth_of_isOrderDelta0 ha]
  · have hatm : ((Term.var (Sum.inr (Fin.last k))).le
        (t.relabel (Sum.map id Fin.castSucc))).IsOrderDelta0 :=
      (IsAtomic.rel leSymb _).isOrderDelta0
    have h0 := arithSigmaDepth_of_isOrderDelta0 (hatm.inf hψ)
    have hpi : arithPiDepth (((Term.var (Sum.inr (Fin.last k))).le
        (t.relabel (Sum.map id Fin.castSucc))) ⊓ ψ).not ≤ 0 :=
      (arithPiDepth_not_le _).trans (by rw [h0])
    rw [arithSigmaDepth_all_of_not ha, arithPiDepth_all_of_not ha]; exact ⟨by omega, by omega⟩

/-- For `1 ≤ n`, `∼φ` is $\Sigma_n$ over $\Delta_0$ iff `φ` is $\Pi_n$ over $\Delta_0$. -/
theorem isArithSigma_not_iff (hn : 1 ≤ n) (φ : L.BoundedFormula α k) :
    (∼φ).IsArithSigma n ↔ φ.IsArithPi n := by
  refine ⟨fun h ↦ ?_, IsArithPi.not⟩
  by_cases hd : (∼φ).IsOrderDelta0
  · cases hd with
    | of_isAtomic ha => cases ha
    | imp h1 _ => exact h1.isArithPi n
    | bdExLe t hψ => exact le_trans (arithDepth_bdExLe_inner t hψ).2 hn
  · simp only [isArithSigma_iff, isArithPi_iff] at h ⊢
    change arithSigmaDepth (φ.imp ⊥) ≤ n at h
    rw [arithSigmaDepth_imp_of_not hd] at h; exact le_trans (le_max_left _ _) h

/-- For `2 ≤ n`, `∼φ` is $\Pi_n$ over $\Delta_0$ iff `φ` is $\Sigma_n$ over $\Delta_0$. -/
theorem isArithPi_not_iff (hn : 2 ≤ n) (φ : L.BoundedFormula α k) :
    (∼φ).IsArithPi n ↔ φ.IsArithSigma n := by
  refine ⟨fun h ↦ ?_, IsArithSigma.not⟩
  by_cases hd : (∼φ).IsOrderDelta0
  · cases hd with
    | of_isAtomic ha => cases ha
    | imp h1 _ => exact h1.isArithSigma n
    | bdExLe t hψ => exact le_trans (arithDepth_bdExLe_inner t hψ).1 hn
  · simp only [isArithPi_iff, isArithSigma_iff] at h ⊢
    change arithPiDepth (φ.imp ⊥) ≤ n at h
    rw [arithPiDepth_imp_of_not hd] at h; exact le_trans (le_max_left _ _) h

theorem IsArithSigma.imp {φ ψ : L.BoundedFormula α k} (hφ : φ.IsArithPi n) (hψ : ψ.IsArithSigma n) :
    (φ.imp ψ).IsArithSigma n := le_trans (arithSigmaDepth_imp_le φ ψ) (max_le hφ hψ)
theorem IsArithPi.imp {φ ψ : L.BoundedFormula α k} (hφ : φ.IsArithSigma n) (hψ : ψ.IsArithPi n) :
    (φ.imp ψ).IsArithPi n := le_trans (arithPiDepth_imp_le φ ψ) (max_le hφ hψ)
theorem IsArithSigma.inf {φ ψ : L.BoundedFormula α k} (hφ : φ.IsArithSigma n)
    (hψ : ψ.IsArithSigma n) : (φ ⊓ ψ).IsArithSigma n := (IsArithPi.imp hφ hψ.not).not
theorem IsArithSigma.sup {φ ψ : L.BoundedFormula α k} (hφ : φ.IsArithSigma n)
    (hψ : ψ.IsArithSigma n) : (φ ⊔ ψ).IsArithSigma n := IsArithSigma.imp hφ.not hψ
theorem IsArithPi.inf {φ ψ : L.BoundedFormula α k} (hφ : φ.IsArithPi n) (hψ : ψ.IsArithPi n) :
    (φ ⊓ ψ).IsArithPi n := (IsArithSigma.imp hφ hψ.not).not
theorem IsArithPi.sup {φ ψ : L.BoundedFormula α k} (hφ : φ.IsArithPi n) (hψ : ψ.IsArithPi n) :
    (φ ⊔ ψ).IsArithPi n := IsArithPi.imp hφ.not hψ
theorem IsArithPi.all {φ : L.BoundedFormula α (k + 1)} (hφ : φ.IsArithPi (n + 1)) :
    φ.all.IsArithPi (n + 1) := by
  by_cases h : φ.all.IsOrderDelta0
  · exact h.isArithPi (n + 1)
  · simp only [isArithPi_iff, arithPiDepth_all_of_not h] at hφ ⊢; omega
theorem IsArithSigma.ex {φ : L.BoundedFormula α (k + 1)} (hφ : φ.IsArithSigma (n + 1)) :
    φ.ex.IsArithSigma (n + 1) := by
  refine IsArithPi.not ?_
  by_cases h : (∼φ).all.IsOrderDelta0
  · exact h.isArithPi (n + 1)
  · rw [isArithPi_iff, arithPiDepth_all_of_not h]
    have := le_trans (arithPiDepth_not_le φ) hφ; omega
theorem IsArithSigma.bdExLe (hn : 1 ≤ n) (t : L.Term (α ⊕ Fin k))
    {φ : L.BoundedFormula α (k + 1)} (hφ : φ.IsArithSigma n) : (bdExLe t φ).IsArithSigma n := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  have hatm : ((Term.var (Sum.inr (Fin.last k))).le
      (t.relabel (Sum.map id Fin.castSucc))).IsOrderDelta0 := (IsAtomic.rel leSymb _).isOrderDelta0
  exact ((hatm.isArithSigma (m + 1)).inf hφ).ex
theorem IsArithPi.bdAllLe (hn : 1 ≤ n) (t : L.Term (α ⊕ Fin k))
    {φ : L.BoundedFormula α (k + 1)} (hφ : φ.IsArithPi n) : (bdAllLe t φ).IsArithPi n := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  have hatm : ((Term.var (Sum.inr (Fin.last k))).le
      (t.relabel (Sum.map id Fin.castSucc))).IsOrderDelta0 := (IsAtomic.rel leSymb _).isOrderDelta0
  exact (IsArithPi.imp (hatm.isArithSigma (m + 1)) hφ).all
theorem IsArithSigma.mono {φ : L.BoundedFormula α k} (hφ : φ.IsArithSigma m) (hmn : m ≤ n) :
    φ.IsArithSigma n := le_trans hφ hmn
theorem IsArithPi.mono {φ : L.BoundedFormula α k} (hφ : φ.IsArithPi m) (hmn : m ≤ n) :
    φ.IsArithPi n := le_trans hφ hmn
theorem IsArithSigma.isArithPi_succ {φ : L.BoundedFormula α k} (hφ : φ.IsArithSigma n) :
    φ.IsArithPi (n + 1) :=
  le_trans (collapseDepth_bound IsOrderDelta0 φ).2 (Nat.add_le_add_right hφ 1)
theorem IsArithPi.isArithSigma_succ {φ : L.BoundedFormula α k} (hφ : φ.IsArithPi n) :
    φ.IsArithSigma (n + 1) :=
  le_trans (collapseDepth_bound IsOrderDelta0 φ).1 (Nat.add_le_add_right hφ 1)
theorem IsArithSigma.relabel {φ : L.BoundedFormula α k} (h : φ.IsArithSigma n)
    (g : α → β ⊕ Fin m) : (φ.relabel g).IsArithSigma n :=
  le_trans (collapseDepth_relabel_le IsOrderDelta0 IsOrderDelta0 g (fun h' ↦ h'.relabel g) φ).1 h
theorem IsArithPi.relabel {φ : L.BoundedFormula α k} (h : φ.IsArithPi n) (g : α → β ⊕ Fin m) :
    (φ.relabel g).IsArithPi n :=
  le_trans (collapseDepth_relabel_le IsOrderDelta0 IsOrderDelta0 g (fun h' ↦ h'.relabel g) φ).2 h
theorem IsArithSigma.castLE_of_eq {φ : L.BoundedFormula α m} (hφ : φ.IsArithSigma n) (h : m = k)
    (h' : m ≤ k) : (φ.castLE h').IsArithSigma n := by subst h; simpa using hφ
theorem IsArithPi.castLE_of_eq {φ : L.BoundedFormula α m} (hφ : φ.IsArithPi n) (h : m = k)
    (h' : m ≤ k) : (φ.castLE h').IsArithPi n := by subst h; simpa using hφ
theorem IsArithSigma.liftAt_of_le {φ : L.BoundedFormula α k} (h : φ.IsArithSigma n) (hm : m ≤ k) :
    (φ.liftAt n' m).IsArithSigma n :=
  le_trans (collapseDepth_liftAt_le IsOrderDelta0 (fun hm' h' ↦ h'.liftAt_of_le hm') hm φ).1 h
theorem IsArithPi.liftAt_of_le {φ : L.BoundedFormula α k} (h : φ.IsArithPi n) (hm : m ≤ k) :
    (φ.liftAt n' m).IsArithPi n :=
  le_trans (collapseDepth_liftAt_le IsOrderDelta0 (fun hm' h' ↦ h'.liftAt_of_le hm') hm φ).2 h

@[simp, grind =] theorem isOrderDelta0_bdAllLe_iff
    (t : L.Term (α ⊕ Fin k)) (φ : L.BoundedFormula α (k + 1)) :
    (bdAllLe t φ).IsOrderDelta0 ↔ φ.IsOrderDelta0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ .bdAllLe t h⟩
  generalize hψ : bdAllLe t φ = ψ at h
  cases h with
  | falsum | imp _ _ | bdExLe _ _ => cases hψ
  | of_isAtomic ha => rw [← hψ] at ha; cases ha
  | bdAllLe _ h' =>
    simp only [bdAllLe_def, BoundedFormula.all.injEq, BoundedFormula.imp.injEq] at hψ
    exact hψ.2 ▸ h'

@[simp, grind =] theorem isOrderDelta0_bdExLe_iff
    (t : L.Term (α ⊕ Fin k)) (φ : L.BoundedFormula α (k + 1)) :
    (bdExLe t φ).IsOrderDelta0 ↔ φ.IsOrderDelta0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ .bdExLe t h⟩
  generalize hψ : bdExLe t φ = ψ at h
  cases h with
  | falsum | bdAllLe _ _ => cases hψ
  | of_isAtomic ha => rw [← hψ] at ha; cases ha
  | imp h₁ _ =>
    change (∀' ∼(((Term.var (Sum.inr (Fin.last k))).le
      (t.relabel (Sum.map id Fin.castSucc))) ⊓ φ)).imp ⊥ = _ at hψ
    simp only [BoundedFormula.imp.injEq] at hψ; rw [← hψ.1] at h₁
    cases h₁ with
    | of_isAtomic ha => cases ha
  | @bdExLe _ t' ψ' h' =>
    change (∀' ((((Term.var (Sum.inr (Fin.last k))).le
      (t.relabel (Sum.map id Fin.castSucc))).imp (φ.imp ⊥)).imp ⊥).imp ⊥).imp ⊥ =
      (∀' ((((Term.var (Sum.inr (Fin.last k))).le
        (t'.relabel (Sum.map id Fin.castSucc))).imp (ψ'.imp ⊥)).imp ⊥).imp ⊥).imp ⊥ at hψ
    simp only [BoundedFormula.imp.injEq, BoundedFormula.all.injEq] at hψ
    exact hψ.1.1.1.2.1 ▸ h'

private lemma not_isOrderDelta0_ex_bot :
    ¬ ((⊥ : Language.arithmetic.BoundedFormula Empty (k + 1)).ex).IsOrderDelta0 := by
  intro h; cases h with
  | of_isAtomic ha => cases ha
  | imp h₁ _ => cases h₁ with | of_isAtomic ha => cases ha

/-- Sharpness separation: `IsOrderSigma1` from `EndExtension` includes `bdAllLe` over unbounded
`∃`, which has `arithSigmaDepth = 3` and is not syntactic `IsArithSigma 1` without Collection. -/
theorem exists_isOrderSigma1_not_isArithSigma_one :
    ∃ φ : Language.arithmetic.BoundedFormula Empty 1, φ.IsOrderSigma1 ∧ ¬ φ.IsArithSigma 1 := by
  let b : Language.arithmetic.BoundedFormula Empty 2 :=
    (⊥ : Language.arithmetic.BoundedFormula Empty 3).ex
  let t : Language.arithmetic.Term (Empty ⊕ Fin 1) := Term.var (Sum.inr 0)
  refine ⟨bdAllLe t b, IsOrderSigma1.bdAllLe _ IsOrderDelta0.falsum.isOrderSigma1.ex, fun h ↦ ?_⟩
  have hnot_all : ¬ (bdAllLe t b).IsOrderDelta0 := by simp [b, not_isOrderDelta0_ex_bot]
  have hnot_all' : ¬ (∀' (∼(⊥ : Language.arithmetic.BoundedFormula Empty 3))).IsOrderDelta0 :=
    fun hd ↦ by cases hd with | of_isAtomic ha => cases ha
  have hnot_imp : ¬ (((Term.var (Sum.inr (Fin.last 1))).le
      (t.relabel (Sum.map id Fin.castSucc))).imp b).IsOrderDelta0 := fun hd ↦ by
    cases hd with | of_isAtomic ha => cases ha | imp _ h₂ => exact not_isOrderDelta0_ex_bot h₂
  have hsg : arithSigmaDepth (∀' (∼(⊥ : Language.arithmetic.BoundedFormula Empty 3))) = 2 := by
    rw [arithSigmaDepth_all_of_not hnot_all',
      arithPiDepth_of_isOrderDelta0 isOrderDelta0_bot.not]; simp
  have hpi : arithPiDepth b = 2 := by
    change arithPiDepth ((∀' (∼(⊥ : Language.arithmetic.BoundedFormula Empty 3))).imp ⊥) = 2
    rw [arithPiDepth_imp_of_not not_isOrderDelta0_ex_bot, hsg]; simp
  have hs : arithSigmaDepth (bdAllLe t b) = 3 := by
    change arithSigmaDepth (∀' (((Term.var (Sum.inr (Fin.last 1))).le
      (t.relabel (Sum.map id Fin.castSucc))).imp b)) = 3
    rw [arithSigmaDepth_all_of_not hnot_all, arithPiDepth_imp_of_not hnot_imp, hpi]
    change max 1 (max (arithSigmaDepth (rel leSymb _)) 2) + 1 = 3
    rw [arithSigmaDepth_rel]; simp
  rw [isArithSigma_iff, hs] at h; omega

end ArithHierarchy

end BoundedFormula

/-! ### 3. Lévy Hierarchy $\Delta_0^{\mathrm{Levy}} / \Sigma_n^{\mathrm{Levy}}$ -/

/-- `Language.setTheory` is a computable language with no function symbols and `.mem` encoded as
`0`. -/
instance instComputableLanguageSetTheory : ComputableLanguage Language.setTheory where
  encodeFunc {_} f := f.elim
  encodeFunc_injective {_} f := f.elim
  encodeRel {_} | .mem => 0
  encodeRel_injective {_} r₁ r₂ _ := by cases r₁; cases r₂; rfl
  computablePred_funcRange :=
    (Computable.computablePred (p := fun _ : ℕ × ℕ ↦ (false : Bool) = true)
      (Computable.const false)).of_eq fun _ ↦
      ⟨fun h ↦ False.elim (Bool.false_ne_true h), fun ⟨f, _⟩ ↦ f.elim⟩
  computablePred_relRange := by
    classical
    refine (Computable.computablePred (p := fun p : ℕ × ℕ ↦ p = (2, 0))
      (Primrec.eq.decide.to_comp.comp Computable.id (Computable.const (2, 0)))).of_eq fun p ↦ ?_
    rcases p with ⟨n, c⟩
    exact ⟨fun h ↦ by cases h; exact ⟨Language.setTheory.memSymb, rfl⟩,
      fun ⟨r, hr⟩ ↦ by cases r; exact Prod.ext rfl hr.symm⟩

@[simp] theorem encodeRel_setTheory_memSymb :
    ComputableLanguage.encodeRel Language.setTheory.memSymb = 0 := rfl

namespace BoundedFormula

section LevyHierarchy

variable {α β : Type*} {k l m n n' : ℕ}

/-- Bounded universal quantification $(\forall v_k \in t)\,\varphi$ over `Language.setTheory`. -/
def bdAllMem (t : Language.setTheory.Term (α ⊕ Fin k))
    (φ : Language.setTheory.BoundedFormula α (k + 1)) : Language.setTheory.BoundedFormula α k :=
  ∀' (BoundedFormula.rel Language.setTheory.memSymb
    ![&(Fin.last k), t.relabel (Sum.map id Fin.castSucc)] ⟹ φ)

theorem bdAllMem_def (t : Language.setTheory.Term (α ⊕ Fin k))
    (φ : Language.setTheory.BoundedFormula α (k + 1)) :
    bdAllMem t φ = ∀' (BoundedFormula.rel Language.setTheory.memSymb
      ![&(Fin.last k), t.relabel (Sum.map id Fin.castSucc)] ⟹ φ) := rfl

/-- Bounded existential quantification $(\exists v_k \in t)\,\varphi$ over `Language.setTheory`. -/
def bdExMem (t : Language.setTheory.Term (α ⊕ Fin k))
    (φ : Language.setTheory.BoundedFormula α (k + 1)) : Language.setTheory.BoundedFormula α k :=
  ∼(bdAllMem t (∼φ))

theorem bdExMem_def (t : Language.setTheory.Term (α ⊕ Fin k))
    (φ : Language.setTheory.BoundedFormula α (k + 1)) : bdExMem t φ = ∼(bdAllMem t (∼φ)) := rfl

private lemma sumElim_snoc_comp_castSucc_set {M : Type*} (v : α → M) (xs : Fin k → M) (x : M) :
    Sum.elim v (Fin.snoc xs x) ∘ Sum.map id Fin.castSucc = Sum.elim v xs :=
  funext fun | .inl _ => rfl | .inr i => @Fin.snoc_castSucc k (fun _ ↦ M) x xs i

/-- Realization of `bdAllMem t φ` in any `Language.setTheory`-structure `M`. -/
@[simp, grind =] theorem realize_bdAllMem {M : Type*} [Language.setTheory.Structure M]
    {t : Language.setTheory.Term (α ⊕ Fin k)} {φ : Language.setTheory.BoundedFormula α (k + 1)}
    {v : α → M} {xs : Fin k → M} :
    (bdAllMem t φ).Realize v xs ↔
      ∀ x : M, Structure.RelMap Language.setTheory.memSymb ![x, t.realize (Sum.elim v xs)] →
        φ.Realize v (Fin.snoc xs x) := by
  simp only [bdAllMem, realize_all, realize_imp]
  refine forall_congr' fun x ↦ imp_congr ?_ Iff.rfl
  change Structure.RelMap Language.setTheory.memSymb
      (fun i ↦ (![&(Fin.last k), t.relabel (Sum.map id Fin.castSucc)] i).realize
        (Sum.elim v (Fin.snoc xs x))) ↔ _
  refine iff_of_eq (congrArg (Structure.RelMap Language.setTheory.memSymb) (funext fun i ↦ ?_))
  fin_cases i <;> simp [Term.realize_relabel, sumElim_snoc_comp_castSucc_set]

/-- Realization of `bdExMem t φ` in any `Language.setTheory`-structure `M`. -/
@[simp, grind =] theorem realize_bdExMem {M : Type*} [Language.setTheory.Structure M]
    {t : Language.setTheory.Term (α ⊕ Fin k)} {φ : Language.setTheory.BoundedFormula α (k + 1)}
    {v : α → M} {xs : Fin k → M} :
    (bdExMem t φ).Realize v xs ↔
      ∃ x : M, Structure.RelMap Language.setTheory.memSymb ![x, t.realize (Sum.elim v xs)] ∧
        φ.Realize v (Fin.snoc xs x) := by simp [bdExMem]

/-- *Lévy $\Delta_0$-formulas* over `Language.setTheory`. -/
inductive IsLevyDelta0 : ∀ {k : ℕ}, Language.setTheory.BoundedFormula α k → Prop
  /-- Falsum `⊥` is Lévy $\Delta_0$. -/
  | falsum {k : ℕ} : IsLevyDelta0 (falsum : Language.setTheory.BoundedFormula α k)
  /-- Atomic term equality `t₁ = t₂` is Lévy $\Delta_0$. -/
  | equal {k : ℕ} (t₁ t₂ : Language.setTheory.Term (α ⊕ Fin k)) :
      IsLevyDelta0 (BoundedFormula.equal t₁ t₂)
  /-- Atomic relation formulas (membership `∈`) are Lévy $\Delta_0$. -/
  | rel {k l : ℕ} (R : Language.setTheory.Relations l)
      (ts : Fin l → Language.setTheory.Term (α ⊕ Fin k)) : IsLevyDelta0 (BoundedFormula.rel R ts)
  /-- Lévy $\Delta_0$-formulas are closed under implication. -/
  | imp {k : ℕ} {φ₁ φ₂ : Language.setTheory.BoundedFormula α k} :
      IsLevyDelta0 φ₁ → IsLevyDelta0 φ₂ → IsLevyDelta0 (φ₁.imp φ₂)
  /-- Lévy $\Delta_0$-formulas are closed under bounded universal quantification `bdAllMem`. -/
  | bdAllMem {k : ℕ} (t : Language.setTheory.Term (α ⊕ Fin k))
      {φ : Language.setTheory.BoundedFormula α (k + 1)} :
      IsLevyDelta0 φ → IsLevyDelta0 (BoundedFormula.bdAllMem t φ)

@[simp] theorem isLevyDelta0_bot :
    (⊥ : Language.setTheory.BoundedFormula α k).IsLevyDelta0 := IsLevyDelta0.falsum
theorem IsAtomic.isLevyDelta0 {φ : Language.setTheory.BoundedFormula α k} (h : φ.IsAtomic) :
    φ.IsLevyDelta0 := by cases h <;> constructor
theorem IsQF.isLevyDelta0 {φ : Language.setTheory.BoundedFormula α k} (h : φ.IsQF) :
    φ.IsLevyDelta0 :=
  IsQF.recOn h .falsum (fun ha ↦ ha.isLevyDelta0) fun _ _ ih₁ ih₂ ↦ ih₁.imp ih₂
theorem IsLevyDelta0.not {φ : Language.setTheory.BoundedFormula α k} (h : φ.IsLevyDelta0) :
    (∼φ).IsLevyDelta0 := h.imp .falsum
@[simp] theorem IsLevyDelta0.top :
    (⊤ : Language.setTheory.BoundedFormula α k).IsLevyDelta0 := isLevyDelta0_bot.not
theorem IsLevyDelta0.sup {φ ψ : Language.setTheory.BoundedFormula α k}
    (hφ : φ.IsLevyDelta0) (hψ : ψ.IsLevyDelta0) : (φ ⊔ ψ).IsLevyDelta0 := hφ.not.imp hψ
theorem IsLevyDelta0.inf {φ ψ : Language.setTheory.BoundedFormula α k}
    (hφ : φ.IsLevyDelta0) (hψ : ψ.IsLevyDelta0) : (φ ⊓ ψ).IsLevyDelta0 := (hφ.imp hψ.not).not
theorem IsLevyDelta0.bdExMem (t : Language.setTheory.Term (α ⊕ Fin k))
    {φ : Language.setTheory.BoundedFormula α (k + 1)} (hφ : φ.IsLevyDelta0) :
    (bdExMem t φ).IsLevyDelta0 := (IsLevyDelta0.bdAllMem t hφ.not).not

@[simp, grind =] theorem isLevyDelta0_bdAllMem_iff
    (t : Language.setTheory.Term (α ⊕ Fin k))
    (φ : Language.setTheory.BoundedFormula α (k + 1)) :
    (bdAllMem t φ).IsLevyDelta0 ↔ φ.IsLevyDelta0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ .bdAllMem t h⟩
  generalize hψ : bdAllMem t φ = ψ at h
  cases h with
  | falsum | equal _ _ | rel _ _ | imp _ _ => cases hψ
  | bdAllMem _ h' =>
    simp only [bdAllMem_def, BoundedFormula.all.injEq, BoundedFormula.imp.injEq] at hψ
    exact hψ.2 ▸ h'

private lemma relabel_bdAllMem (g : α → β ⊕ Fin m)
    (t : Language.setTheory.Term (α ⊕ Fin k)) (φ : Language.setTheory.BoundedFormula α (k + 1)) :
    (bdAllMem t φ).relabel g = bdAllMem (t.relabel (relabelAux g k)) (φ.relabel g) := by
  simp only [bdAllMem, relabel_all, relabel_imp]
  congr 1; simp only [BoundedFormula.relabel, mapTermRel, id_eq]
  congr 1; congr 1; funext i; fin_cases i
  · simp [relabelAux, finSumFinEquiv]
  · dsimp; simp only [Term.relabel_relabel]
    refine congrArg (fun f ↦ Term.relabel f t) (funext fun x ↦ ?_)
    rcases x with x | _
    · simp only [Function.comp_apply, Sum.map_inl, id_eq, relabelAux]
      cases g x <;> simp [Fin.ext_iff]
    · simp [relabelAux]

theorem IsLevyDelta0.relabel {φ : Language.setTheory.BoundedFormula α k}
    (hφ : φ.IsLevyDelta0) (g : α → β ⊕ Fin m) : (φ.relabel g).IsLevyDelta0 :=
  IsLevyDelta0.recOn hφ .falsum (fun _ _ ↦ .equal _ _) (fun _ _ ↦ .rel _ _)
    (fun _ _ ih₁ ih₂ ↦ ih₁.imp ih₂)
    fun t _ _ ih ↦ (relabel_bdAllMem g t _).symm ▸ IsLevyDelta0.bdAllMem _ ih

theorem IsLevyDelta0.castLE_of_eq {φ : Language.setTheory.BoundedFormula α m}
    (hφ : φ.IsLevyDelta0) (h : m = k) (h' : m ≤ k) : (φ.castLE h').IsLevyDelta0 := by
  subst h; simpa using hφ

private lemma liftAt_bdAllMem_of_le (hm : m ≤ k)
    (t : Language.setTheory.Term (α ⊕ Fin k)) (φ : Language.setTheory.BoundedFormula α (k + 1)) :
    (bdAllMem t φ).liftAt n' m =
      bdAllMem (t.liftAt n' m) ((φ.liftAt n' m).castLE (by omega : k + 1 + n' ≤ k + n' + 1)) := by
  change (∀' (BoundedFormula.rel Language.setTheory.memSymb
    ![&(Fin.last k), t.relabel (Sum.map id Fin.castSucc)] ⟹ φ)).liftAt n' m = _
  simp only [BoundedFormula.liftAt, mapTermRel, id_eq, bdAllMem]; congr 1
  simp only [BoundedFormula.castLE]; congr 1; congr 1; funext i; fin_cases i
  · dsimp; simp only [Term.liftAt, Term.relabel_relabel]
    refine congrArg Term.var (congrArg Sum.inr (Fin.ext ?_))
    dsimp only [Function.comp_apply, Sum.map_inr, Fin.val_cast]; rw [Fin.val_last]
    split_ifs <;> simp; omega
  · dsimp; simp only [Term.liftAt, Term.relabel_relabel]
    refine congrArg (fun f ↦ Term.relabel f t) (funext fun x ↦ ?_)
    rcases x with _ | j
    · rfl
    · simp only [Function.comp_apply, Sum.map_inr, Sum.inr.injEq, Fin.ext_iff, Fin.val_castSucc]
      split_ifs <;> simp

theorem IsLevyDelta0.liftAt_of_le {φ : Language.setTheory.BoundedFormula α k}
    (hφ : φ.IsLevyDelta0) : ∀ {n' m : ℕ}, m ≤ k → (φ.liftAt n' m).IsLevyDelta0 := by
  induction hφ with
  | falsum => exact fun _ ↦ .falsum
  | equal _ _ => exact fun _ ↦ .equal _ _
  | rel _ _ => exact fun _ ↦ .rel _ _
  | imp _ _ ih₁ ih₂ => exact fun hm ↦ (ih₁ hm).imp (ih₂ hm)
  | @bdAllMem k t _ _ ih =>
    exact fun hm ↦ (liftAt_bdAllMem_of_le hm t _) ▸
      IsLevyDelta0.bdAllMem _ ((ih (hm.trans k.le_succ)).castLE_of_eq (by omega) _)

/-- Simultaneous Lévy $(\Sigma_n, \Pi_n)$ depth over `IsLevyDelta0`. -/
noncomputable def levyDepth (φ : Language.setTheory.BoundedFormula α k) : ℕ × ℕ :=
  collapseDepth IsLevyDelta0 φ
/-- The Lévy $\Sigma$-depth over `IsLevyDelta0`. -/
noncomputable def levySigmaDepth (φ : Language.setTheory.BoundedFormula α k) : ℕ :=
  (levyDepth φ).1
/-- The Lévy $\Pi$-depth over `IsLevyDelta0`. -/
noncomputable def levyPiDepth (φ : Language.setTheory.BoundedFormula α k) : ℕ :=
  (levyDepth φ).2

theorem levyDepth_def (φ : Language.setTheory.BoundedFormula α k) :
    levyDepth φ = collapseDepth IsLevyDelta0 φ := rfl
theorem levySigmaDepth_def (φ : Language.setTheory.BoundedFormula α k) :
    levySigmaDepth φ = (levyDepth φ).1 := rfl
theorem levyPiDepth_def (φ : Language.setTheory.BoundedFormula α k) :
    levyPiDepth φ = (levyDepth φ).2 := rfl
@[simp, grind =] theorem levySigmaDepth_falsum :
    levySigmaDepth (falsum : Language.setTheory.BoundedFormula α k) = 0 := rfl
@[simp, grind =] theorem levyPiDepth_falsum :
    levyPiDepth (falsum : Language.setTheory.BoundedFormula α k) = 0 := rfl
@[simp, grind =] theorem levySigmaDepth_bot :
    levySigmaDepth (⊥ : Language.setTheory.BoundedFormula α k) = 0 := rfl
@[simp, grind =] theorem levyPiDepth_bot :
    levyPiDepth (⊥ : Language.setTheory.BoundedFormula α k) = 0 := rfl

theorem levyDepth_of_isLevyDelta0 {φ : Language.setTheory.BoundedFormula α k}
    (h : φ.IsLevyDelta0) : levyDepth φ = (0, 0) := collapseDepth_of IsLevyDelta0 h
theorem levySigmaDepth_of_isLevyDelta0 {φ : Language.setTheory.BoundedFormula α k}
    (h : φ.IsLevyDelta0) : levySigmaDepth φ = 0 := congrArg Prod.fst (levyDepth_of_isLevyDelta0 h)
theorem levyPiDepth_of_isLevyDelta0 {φ : Language.setTheory.BoundedFormula α k}
    (h : φ.IsLevyDelta0) : levyPiDepth φ = 0 := congrArg Prod.snd (levyDepth_of_isLevyDelta0 h)

@[simp, grind =] theorem levySigmaDepth_imp (φ ψ : Language.setTheory.BoundedFormula α k) :
    levySigmaDepth (φ.imp ψ) = max (levyPiDepth φ) (levySigmaDepth ψ) := by
  by_cases h : (φ.imp ψ).IsLevyDelta0
  · cases h with | imp h₁ h₂ => simp [levySigmaDepth_of_isLevyDelta0 (h₁.imp h₂),
      levyPiDepth_of_isLevyDelta0 h₁, levySigmaDepth_of_isLevyDelta0 h₂]
  · simp [levySigmaDepth, levyPiDepth, levyDepth, collapseDepth, h]

@[simp, grind =] theorem levyPiDepth_imp (φ ψ : Language.setTheory.BoundedFormula α k) :
    levyPiDepth (φ.imp ψ) = max (levySigmaDepth φ) (levyPiDepth ψ) := by
  by_cases h : (φ.imp ψ).IsLevyDelta0
  · cases h with | imp h₁ h₂ => simp [levyPiDepth_of_isLevyDelta0 (h₁.imp h₂),
      levySigmaDepth_of_isLevyDelta0 h₁, levyPiDepth_of_isLevyDelta0 h₂]
  · simp [levySigmaDepth, levyPiDepth, levyDepth, collapseDepth, h]

@[simp, grind =] theorem levySigmaDepth_not (φ : Language.setTheory.BoundedFormula α k) :
    levySigmaDepth (∼φ) = levyPiDepth φ := by change levySigmaDepth (φ.imp ⊥) = _; simp
@[simp, grind =] theorem levyPiDepth_not (φ : Language.setTheory.BoundedFormula α k) :
    levyPiDepth (∼φ) = levySigmaDepth φ := by change levyPiDepth (φ.imp ⊥) = _; simp
theorem levySigmaDepth_all_of_not {φ : Language.setTheory.BoundedFormula α (k + 1)}
    (h : ¬ φ.all.IsLevyDelta0) : levySigmaDepth φ.all = max 1 (levyPiDepth φ) + 1 := by
  simp [levySigmaDepth, levyPiDepth, levyDepth, collapseDepth, h]
theorem levyPiDepth_all_of_not {φ : Language.setTheory.BoundedFormula α (k + 1)}
    (h : ¬ φ.all.IsLevyDelta0) : levyPiDepth φ.all = max 1 (levyPiDepth φ) := by
  simp [levyPiDepth, levyDepth, collapseDepth, h]

/-- A bounded `Language.setTheory`-formula `φ` is $\Sigma_n^{\mathrm{Levy}}$ if
`levySigmaDepth φ ≤ n`. -/
def IsLevySigma (n : ℕ) (φ : Language.setTheory.BoundedFormula α k) : Prop := levySigmaDepth φ ≤ n
/-- A bounded `Language.setTheory`-formula `φ` is $\Pi_n^{\mathrm{Levy}}$ if
`levyPiDepth φ ≤ n`. -/
def IsLevyPi (n : ℕ) (φ : Language.setTheory.BoundedFormula α k) : Prop := levyPiDepth φ ≤ n

theorem isLevySigma_def (n : ℕ) (φ : Language.setTheory.BoundedFormula α k) :
    φ.IsLevySigma n = (levySigmaDepth φ ≤ n) := rfl
theorem isLevyPi_def (n : ℕ) (φ : Language.setTheory.BoundedFormula α k) :
    φ.IsLevyPi n = (levyPiDepth φ ≤ n) := rfl
@[simp, grind =] theorem isLevySigma_iff (n : ℕ) (φ : Language.setTheory.BoundedFormula α k) :
    φ.IsLevySigma n ↔ levySigmaDepth φ ≤ n := Iff.rfl
@[simp, grind =] theorem isLevyPi_iff (n : ℕ) (φ : Language.setTheory.BoundedFormula α k) :
    φ.IsLevyPi n ↔ levyPiDepth φ ≤ n := Iff.rfl

private lemma levyDepth_zero_iff_isLevyDelta0 (φ : Language.setTheory.BoundedFormula α k) :
    (levySigmaDepth φ = 0 ↔ φ.IsLevyDelta0) ∧ (levyPiDepth φ = 0 ↔ φ.IsLevyDelta0) :=
  collapseDepth_zero_iff IsLevyDelta0 .falsum .equal .rel (fun {_ _ _} h₁ h₂ ↦ h₁.imp h₂) φ

@[simp, grind =] theorem levySigmaDepth_eq_zero_iff
    (φ : Language.setTheory.BoundedFormula α k) :
    levySigmaDepth φ = 0 ↔ φ.IsLevyDelta0 := (levyDepth_zero_iff_isLevyDelta0 φ).1
@[simp, grind =] theorem levyPiDepth_eq_zero_iff
    (φ : Language.setTheory.BoundedFormula α k) :
    levyPiDepth φ = 0 ↔ φ.IsLevyDelta0 := (levyDepth_zero_iff_isLevyDelta0 φ).2
@[grind =] theorem isLevySigma_zero_iff (φ : Language.setTheory.BoundedFormula α k) :
    φ.IsLevySigma 0 ↔ φ.IsLevyDelta0 := by simp
@[grind =] theorem isLevyPi_zero_iff (φ : Language.setTheory.BoundedFormula α k) :
    φ.IsLevyPi 0 ↔ φ.IsLevyDelta0 := by simp
@[grind =] theorem isLevySigma_not_iff (n : ℕ) (φ : Language.setTheory.BoundedFormula α k) :
    (∼φ).IsLevySigma n ↔ φ.IsLevyPi n := by simp
@[grind =] theorem isLevyPi_not_iff (n : ℕ) (φ : Language.setTheory.BoundedFormula α k) :
    (∼φ).IsLevyPi n ↔ φ.IsLevySigma n := by simp

theorem IsLevyDelta0.isLevySigma {φ : Language.setTheory.BoundedFormula α k}
    (h : φ.IsLevyDelta0) (n : ℕ) : φ.IsLevySigma n := by
  simp [IsLevySigma, levySigmaDepth_of_isLevyDelta0 h]
theorem IsLevyDelta0.isLevyPi {φ : Language.setTheory.BoundedFormula α k}
    (h : φ.IsLevyDelta0) (n : ℕ) : φ.IsLevyPi n := by
  simp [IsLevyPi, levyPiDepth_of_isLevyDelta0 h]
theorem IsLevySigma.imp {φ ψ : Language.setTheory.BoundedFormula α k}
    (hφ : φ.IsLevyPi n) (hψ : ψ.IsLevySigma n) : (φ.imp ψ).IsLevySigma n := by simp_all
theorem IsLevyPi.imp {φ ψ : Language.setTheory.BoundedFormula α k}
    (hφ : φ.IsLevySigma n) (hψ : ψ.IsLevyPi n) : (φ.imp ψ).IsLevyPi n := by simp_all
theorem IsLevySigma.inf {φ ψ : Language.setTheory.BoundedFormula α k}
    (hφ : φ.IsLevySigma n) (hψ : ψ.IsLevySigma n) : (φ ⊓ ψ).IsLevySigma n :=
  (isLevySigma_not_iff _ _).2 (IsLevyPi.imp hφ ((isLevyPi_not_iff _ _).2 hψ))
theorem IsLevySigma.sup {φ ψ : Language.setTheory.BoundedFormula α k}
    (hφ : φ.IsLevySigma n) (hψ : ψ.IsLevySigma n) : (φ ⊔ ψ).IsLevySigma n :=
  IsLevySigma.imp ((isLevyPi_not_iff _ _).2 hφ) hψ
theorem IsLevyPi.inf {φ ψ : Language.setTheory.BoundedFormula α k}
    (hφ : φ.IsLevyPi n) (hψ : ψ.IsLevyPi n) : (φ ⊓ ψ).IsLevyPi n :=
  (isLevyPi_not_iff _ _).2 (IsLevySigma.imp hφ ((isLevySigma_not_iff _ _).2 hψ))
theorem IsLevyPi.sup {φ ψ : Language.setTheory.BoundedFormula α k}
    (hφ : φ.IsLevyPi n) (hψ : ψ.IsLevyPi n) : (φ ⊔ ψ).IsLevyPi n :=
  IsLevyPi.imp ((isLevySigma_not_iff _ _).2 hφ) hψ
theorem IsLevyPi.all {φ : Language.setTheory.BoundedFormula α (k + 1)}
    (hφ : φ.IsLevyPi (n + 1)) : φ.all.IsLevyPi (n + 1) := by
  by_cases h : φ.all.IsLevyDelta0
  · exact h.isLevyPi (n + 1)
  · simp only [isLevyPi_iff, levyPiDepth_all_of_not h] at hφ ⊢; omega
theorem IsLevySigma.ex {φ : Language.setTheory.BoundedFormula α (k + 1)}
    (hφ : φ.IsLevySigma (n + 1)) : φ.ex.IsLevySigma (n + 1) :=
  (isLevySigma_not_iff _ _).2 ((isLevyPi_not_iff _ _).2 hφ |>.all)
theorem IsLevyPi.bdAllMem (hn : 1 ≤ n) (t : Language.setTheory.Term (α ⊕ Fin k))
    {φ : Language.setTheory.BoundedFormula α (k + 1)} (hφ : φ.IsLevyPi n) :
    (bdAllMem t φ).IsLevyPi n := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  exact (IsLevyPi.imp (IsLevyDelta0.rel _ _ |>.isLevySigma (m + 1)) hφ).all
theorem IsLevySigma.bdExMem (hn : 1 ≤ n) (t : Language.setTheory.Term (α ⊕ Fin k))
    {φ : Language.setTheory.BoundedFormula α (k + 1)} (hφ : φ.IsLevySigma n) :
    (bdExMem t φ).IsLevySigma n :=
  (isLevySigma_not_iff _ _).2 (IsLevyPi.bdAllMem hn t ((isLevyPi_not_iff _ _).2 hφ))
theorem IsLevySigma.mono {φ : Language.setTheory.BoundedFormula α k}
    (hφ : φ.IsLevySigma m) (hmn : m ≤ n) : φ.IsLevySigma n := le_trans hφ hmn
theorem IsLevyPi.mono {φ : Language.setTheory.BoundedFormula α k}
    (hφ : φ.IsLevyPi m) (hmn : m ≤ n) : φ.IsLevyPi n := le_trans hφ hmn
theorem IsLevySigma.isLevyPi_succ {φ : Language.setTheory.BoundedFormula α k}
    (hφ : φ.IsLevySigma n) : φ.IsLevyPi (n + 1) :=
  le_trans (collapseDepth_bound IsLevyDelta0 φ).2 (Nat.add_le_add_right hφ 1)
theorem IsLevyPi.isLevySigma_succ {φ : Language.setTheory.BoundedFormula α k}
    (hφ : φ.IsLevyPi n) : φ.IsLevySigma (n + 1) :=
  le_trans (collapseDepth_bound IsLevyDelta0 φ).1 (Nat.add_le_add_right hφ 1)
theorem IsLevySigma.relabel {φ : Language.setTheory.BoundedFormula α k}
    (h : φ.IsLevySigma n) (g : α → β ⊕ Fin m) : (φ.relabel g).IsLevySigma n :=
  le_trans (collapseDepth_relabel_le IsLevyDelta0 IsLevyDelta0 g (fun h' ↦ h'.relabel g) φ).1 h
theorem IsLevyPi.relabel {φ : Language.setTheory.BoundedFormula α k}
    (h : φ.IsLevyPi n) (g : α → β ⊕ Fin m) : (φ.relabel g).IsLevyPi n :=
  le_trans (collapseDepth_relabel_le IsLevyDelta0 IsLevyDelta0 g (fun h' ↦ h'.relabel g) φ).2 h
theorem IsLevySigma.castLE_of_eq {φ : Language.setTheory.BoundedFormula α m}
    (hφ : φ.IsLevySigma n) (h : m = k) (h' : m ≤ k) : (φ.castLE h').IsLevySigma n := by
  subst h; simpa using hφ
theorem IsLevyPi.castLE_of_eq {φ : Language.setTheory.BoundedFormula α m}
    (hφ : φ.IsLevyPi n) (h : m = k) (h' : m ≤ k) : (φ.castLE h').IsLevyPi n := by
  subst h; simpa using hφ
theorem IsLevySigma.liftAt_of_le {φ : Language.setTheory.BoundedFormula α k}
    (h : φ.IsLevySigma n) (hm : m ≤ k) : (φ.liftAt n' m).IsLevySigma n :=
  le_trans (collapseDepth_liftAt_le IsLevyDelta0 (fun hm' h' ↦ h'.liftAt_of_le hm') hm φ).1 h
theorem IsLevyPi.liftAt_of_le {φ : Language.setTheory.BoundedFormula α k}
    (h : φ.IsLevyPi n) (hm : m ≤ k) : (φ.liftAt n' m).IsLevyPi n :=
  le_trans (collapseDepth_liftAt_le IsLevyDelta0 (fun hm' h' ↦ h'.liftAt_of_le hm') hm φ).2 h

end LevyHierarchy

/-! ### 4. Strict Hierarchy Separation and Nontriviality Witnesses -/

section HierarchyWitnesses

/-- Bounded formula types are syntactically nontrivial (`⊥ ≠ ⊤`) at every arity. -/
instance instNontrivialBoundedFormula {L : Language} {α : Type*} {k : ℕ} :
    Nontrivial (L.BoundedFormula α k) :=
  ⟨⟨⊥, ⊤, fun h ↦ by cases h⟩⟩

/-- Canonical alternating-quantifier witness formula of exact $\Sigma$-depth `n` across
`IsSigmaStar`, `IsArithSigma`, and `IsLevySigma`. -/
def altDepthWitness (L : Language) (α : Type*) : ℕ → ∀ k : ℕ, L.BoundedFormula α k
  | 0, _ => ⊥
  | n + 1, k =>
    (∀' (((⊥ : L.BoundedFormula α (k + 1)).imp ⊥).imp (altDepthWitness L α n (k + 1)))).imp ⊥

@[simp, grind =] theorem altDepthWitness_zero (L : Language) (α : Type*) (k : ℕ) :
    altDepthWitness L α 0 k = ⊥ := rfl

theorem altDepthWitness_succ (L : Language) (α : Type*) (n k : ℕ) :
    altDepthWitness L α (n + 1) k =
      (∀' (((⊥ : L.BoundedFormula α (k + 1)).imp ⊥).imp (altDepthWitness L α n (k + 1)))).imp ⊥ :=
  rfl

theorem starDepth_altDepthWitness_zero (L : Language) (α : Type*) (k : ℕ) :
    starDepth (altDepthWitness L α 0 k) = (0, 0) := rfl

/-- For every `n`, `altDepthWitness L α (n + 1) k` has exact `starDepth` `(n + 1, n + 2)`. -/
@[simp, grind =] theorem starDepth_altDepthWitness_succ (L : Language) (α : Type*) :
    ∀ (n k : ℕ), starDepth (altDepthWitness L α (n + 1) k) = (n + 1, n + 2)
  | 0, _ => rfl
  | m + 1, k => by
    have ih := starDepth_altDepthWitness_succ L α m (k + 1)
    rw [altDepthWitness_succ]; simp only [starDepth, ih]
    exact Prod.ext (by omega) (by omega)

private lemma collapseDepth_altDepthWitness_succ {L : Language} {α : Type*}
    (C : ∀ {k : ℕ}, L.BoundedFormula α k → Prop)
    (h0 : ∀ {k}, C (⊥ : L.BoundedFormula α k))
    (himp : ∀ {k} {φ ψ : L.BoundedFormula α k}, C φ → C ψ → C (φ.imp ψ))
    (htop_imp : ∀ {k} {θ : L.BoundedFormula α k},
      C (((⊥ : L.BoundedFormula α k).imp ⊥).imp θ) → C θ)
    (hall : ∀ {k} (θ : L.BoundedFormula α (k + 1)),
      ¬ C (∀' (((⊥ : L.BoundedFormula α (k + 1)).imp ⊥).imp θ)))
    (hex : ∀ {k} (θ : L.BoundedFormula α (k + 1)),
      ¬ C ((∀' (((⊥ : L.BoundedFormula α (k + 1)).imp ⊥).imp θ)).imp ⊥)) :
    ∀ (n k : ℕ), collapseDepth C (altDepthWitness L α (n + 1) k) = (n + 1, n + 2)
  | 0, k => by
    let B : L.BoundedFormula α (k + 1) := ((⊥ : L.BoundedFormula α (k + 1)).imp ⊥).imp ⊥
    have hB : collapseDepth C B = (0, 0) := collapseDepth_of C (himp (himp h0 h0) h0)
    have hA : collapseDepth C (∀' B) = (2, 1) := by
      rw [collapseDepth_all_of_not C (hall ⊥), hB]; rfl
    change collapseDepth C ((∀' B).imp ⊥) = (1, 2)
    rw [collapseDepth_imp_of_not C (hex ⊥), hA, collapseDepth_bot]; rfl
  | m + 1, k => by
    have ih := collapseDepth_altDepthWitness_succ C h0 himp htop_imp hall hex m (k + 1)
    let w := altDepthWitness L α (m + 1) (k + 1)
    let B : L.BoundedFormula α (k + 1) := ((⊥ : L.BoundedFormula α (k + 1)).imp ⊥).imp w
    have hnotW : ¬ C w := fun hc ↦ by rw [collapseDepth_of C hc] at ih; cases ih
    have hnotB : ¬ C B := fun hc ↦ hnotW (htop_imp hc)
    have htop : collapseDepth C ((⊥ : L.BoundedFormula α (k + 1)).imp ⊥) = (0, 0) :=
      collapseDepth_of C (himp h0 h0)
    have hB : collapseDepth C B = (m + 1, m + 2) := by
      rw [collapseDepth_imp_of_not C hnotB, htop, ih]; simp
    have hA : collapseDepth C (∀' B) = (m + 3, m + 2) := by
      rw [collapseDepth_all_of_not C (hall w), hB]; exact Prod.ext (by omega) (by omega)
    change collapseDepth C ((∀' B).imp ⊥) = (m + 2, m + 3)
    rw [collapseDepth_imp_of_not C (hex w), hA, collapseDepth_bot]; simp

theorem arithDepth_altDepthWitness_zero {L : Language} [L.IsOrdered]
    (α : Type*) (k : ℕ) : arithDepth (altDepthWitness L α 0 k) = (0, 0) := rfl

/-- Over any ordered language `L`, `altDepthWitness L α (n + 1) k` has exact `arithDepth`
`(n + 1, n + 2)`. -/
@[simp, grind =] theorem arithDepth_altDepthWitness_succ {L : Language} [L.IsOrdered]
    (α : Type*) (n k : ℕ) :
    arithDepth (altDepthWitness L α (n + 1) k) = (n + 1, n + 2) := by
  have hall : ∀ {m : ℕ} (θ : L.BoundedFormula α (m + 1)),
      ¬ (∀' (((⊥ : L.BoundedFormula α (m + 1)).imp ⊥).imp θ)).IsOrderDelta0 := by
    intro m θ hc
    generalize hψ : ∀' (((⊥ : L.BoundedFormula α (m + 1)).imp ⊥).imp θ) = ψ at hc
    cases hc with
    | falsum | imp _ _ | bdExLe _ _ => cases hψ
    | of_isAtomic ha => rw [← hψ] at ha; cases ha
    | bdAllLe _ _ =>
      simp only [bdAllLe_def, BoundedFormula.all.injEq, BoundedFormula.imp.injEq] at hψ
      cases hψ.1
  refine collapseDepth_altDepthWitness_succ IsOrderDelta0 .falsum (fun h₁ h₂ ↦ h₁.imp h₂)
    ?_ hall ?_ n k
  · intro m θ hc
    generalize hψ : ((⊥ : L.BoundedFormula α m).imp ⊥).imp θ = ψ at hc
    cases hc with
    | falsum | bdAllLe _ _ => cases hψ
    | of_isAtomic ha => rw [← hψ] at ha; cases ha
    | imp _ h₂ => simp only [BoundedFormula.imp.injEq] at hψ; exact hψ.2 ▸ h₂
    | @bdExLe _ t' ψ' _ =>
      change ((⊥ : L.BoundedFormula α m).imp ⊥).imp θ =
        (∀' ∼(((Term.var (Sum.inr (Fin.last m))).le
          (t'.relabel (Sum.map id Fin.castSucc))) ⊓ ψ')).imp ⊥ at hψ
      cases hψ
  · intro m θ hc
    generalize hψ : (∀' (((⊥ : L.BoundedFormula α (m + 1)).imp ⊥).imp θ)).imp ⊥ = ψ at hc
    cases hc with
    | falsum | bdAllLe _ _ => cases hψ
    | of_isAtomic ha => rw [← hψ] at ha; cases ha
    | imp h₁ _ => simp only [BoundedFormula.imp.injEq] at hψ; exact hall θ (hψ.1 ▸ h₁)
    | @bdExLe _ t' ψ' _ =>
      change (∀' (((⊥ : L.BoundedFormula α (m + 1)).imp ⊥).imp θ)).imp ⊥ =
        (∀' ((((Term.var (Sum.inr (Fin.last m))).le
          (t'.relabel (Sum.map id Fin.castSucc))).imp (ψ'.imp ⊥)).imp ⊥).imp ⊥).imp ⊥ at hψ
      simp only [BoundedFormula.imp.injEq, BoundedFormula.all.injEq] at hψ
      cases hψ.1.1.1

theorem levyDepth_altDepthWitness_zero (α : Type*) (k : ℕ) :
    levyDepth (altDepthWitness Language.setTheory α 0 k) = (0, 0) := rfl

/-- Over `Language.setTheory`, `altDepthWitness Language.setTheory α (n + 1) k` has exact
`levyDepth` `(n + 1, n + 2)`. -/
@[simp, grind =] theorem levyDepth_altDepthWitness_succ (α : Type*) (n k : ℕ) :
    levyDepth (altDepthWitness Language.setTheory α (n + 1) k) = (n + 1, n + 2) := by
  have hall : ∀ {m : ℕ} (θ : Language.setTheory.BoundedFormula α (m + 1)),
      ¬ (∀' (((⊥ : Language.setTheory.BoundedFormula α (m + 1)).imp ⊥).imp θ)).IsLevyDelta0 := by
    intro m θ hc
    generalize hψ : ∀' (((⊥ : Language.setTheory.BoundedFormula α (m + 1)).imp ⊥).imp θ) = ψ at hc
    cases hc with
    | falsum | equal _ _ | rel _ _ | imp _ _ => cases hψ
    | bdAllMem _ _ => simp [bdAllMem_def] at hψ
  refine collapseDepth_altDepthWitness_succ IsLevyDelta0 .falsum (fun h₁ h₂ ↦ h₁.imp h₂)
    (fun hc ↦ by cases hc with | imp _ h₂ => exact h₂) hall
    (fun θ hc ↦ by cases hc with | imp h₁ _ => exact hall θ h₁) n k

/-- Strict positive and negative witnesses for `IsSigmaStar` and `IsPiStar` at every level `n` on
the nontrivial carrier `L.BoundedFormula α k`. -/
theorem exists_isSigmaStar_and_not_isSigmaStar (L : Language) (α : Type*) (n k : ℕ) :
    (∃ φ : L.BoundedFormula α k, φ.IsSigmaStar n) ∧
      (∃ ψ : L.BoundedFormula α k,
        ψ.IsSigmaStar (n + 1) ∧ ¬ ψ.IsSigmaStar n ∧ ¬ ψ.IsPiStar (n + 1)) := by
  refine ⟨⟨altDepthWitness L α n k, ?_⟩, ⟨altDepthWitness L α (n + 1) k, ?_, ?_, ?_⟩⟩
  · rcases n with _ | m
    · simp
    · simp [sigmaStarDepth_def]
  · simp [sigmaStarDepth_def]
  · simp [sigmaStarDepth_def]
  · simp [piStarDepth_def]

/-- Strict positive and negative witnesses for `IsArithSigma` and `IsArithPi` at every level `n`
over any ordered language `L` on the nontrivial carrier `L.BoundedFormula α k`. -/
theorem exists_isArithSigma_and_not_isArithSigma (L : Language) [L.IsOrdered] (α : Type*)
    (n k : ℕ) :
    (∃ φ : L.BoundedFormula α k, φ.IsArithSigma n) ∧
      (∃ ψ : L.BoundedFormula α k,
        ψ.IsArithSigma (n + 1) ∧ ¬ ψ.IsArithSigma n ∧ ¬ ψ.IsArithPi (n + 1)) := by
  refine ⟨⟨altDepthWitness L α n k, ?_⟩, ⟨altDepthWitness L α (n + 1) k, ?_, ?_, ?_⟩⟩
  · rcases n with _ | m
    · simp
    · simp [arithSigmaDepth_def]
  · simp [arithSigmaDepth_def]
  · simp [arithSigmaDepth_def]
  · simp [arithPiDepth_def]

/-- Strict positive and negative witnesses for `IsLevySigma` and `IsLevyPi` at every level `n` on
the nontrivial carrier `Language.setTheory.BoundedFormula α k`. -/
theorem exists_isLevySigma_and_not_isLevySigma (α : Type*) (n k : ℕ) :
    (∃ φ : Language.setTheory.BoundedFormula α k, φ.IsLevySigma n) ∧
      (∃ ψ : Language.setTheory.BoundedFormula α k,
        ψ.IsLevySigma (n + 1) ∧ ¬ ψ.IsLevySigma n ∧ ¬ ψ.IsLevyPi (n + 1)) := by
  refine ⟨⟨altDepthWitness Language.setTheory α n k, ?_⟩,
    ⟨altDepthWitness Language.setTheory α (n + 1) k, ?_, ?_, ?_⟩⟩
  · rcases n with _ | m
    · simp
    · simp [levySigmaDepth_def]
  · simp [levySigmaDepth_def]
  · simp [levySigmaDepth_def]
  · simp [levyPiDepth_def]

end HierarchyWitnesses

end BoundedFormula

end FirstOrder.Language

end
