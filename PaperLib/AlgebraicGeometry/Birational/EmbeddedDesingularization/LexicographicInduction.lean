module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Desingularization
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.MarkedIdeal
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NodeResolution
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NormalCrossing
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SurfacePrincipalization
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.NNRat.Lemmas
public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.PiLex

/-!
# Lexicographic Orderings, Companion Marked Ideals, and Resolution Helpers

Order-theoretic and scheme-theoretic building blocks for embedded desingularization:
* Bounded-denominator rational lattices `BoundedDenomRat d`, fixed-scale (`BMRationalStages`) and
  prefix-dependent dynamic (`BMDynamicRatStages`) rational lexicographic spaces, their exact
  order isomorphisms to `BMNatLexStages`, and resulting well-foundedness
  (`wellFounded_bmInvariantLt`, `wellFounded_bmDynamicInvariantLt`,
  `wellFounded_bmDynamicRatStages`).
* Companion marked ideals (`companionMarkedIdeal`), abstract chart-factor transitions
  (`ChartMarkedFactor`, `InductiveStepTransition`), and base-dimension (`0`, `1`) lemmas.
* Scheme-theoretic consequences of upstream resolution theorems
  (`smooth_id_strong_and_log_resolution`,
  `isPrincipalization_comp_blowupToBase_of_isStrongResolution`,
  `isEffectiveCartier_of_isRegular_dim_le_one`,
  `isPrincipalization_fromNormalization_of_isNagataScheme`,
  `exists_surface_blowupTower_isPrincipalization`).
* Unbounded-denominator sharpness counterexample (`harmonicNNRatSeq`, `not_wellFounded_lt_nnrat`,
  `not_wellFounded_lt_nnrat_lex_nat`) and concrete witnesses across dimensions `1`, `2`, and `3`.

## Main declarations (`PaperLib.AlgebraicGeometry.EmbeddedDesingularization.LexicographicInduction`)

* `BMStagePair`, `BoundedDenomRat`, `BoundedDenomRatStage`, `BMInvariant`, `BMRationalStages`,
  `BMNatLexStages`, `BMInvariantLt`, `bmTruncatePrefix`, `BMDynamicInvariantLt`,
  `ratTruncatePrefix`, `BMDynamicRatStages`, `natOrderIsoBoundedDenomRat`,
  `boundedDenomRatStageOrderIso`, `bmRationalStagesOrderIsoNatLex`,
  `bmInvariantOrderIsoRationalStages`, `bmDynamicRatStagesOrderIsoNatLex`,
  `wellFounded_bmInvariantLt`, `wellFounded_bmDynamicInvariantLt`, `wellFounded_bmDynamicRatStages`.
* `companionMarkedIdeal`, `ChartMarkedFactor`, `CompositeStepRatInvariant`,
  `InductiveStepTransition`, `isResolved_one_iff_eq_top`,
  `isPrincipalization_of_isResolved_one_factorization`, `singularLocus_companionMarkedIdeal`,
  `markedTransform_mul_of_permissible`, `eq_top_of_isRegular_dim_zero`,
  `controlledTransform_pow_self_le`, `orderAt_pointIdeal_pow_of_coheight_eq_one`,
  `compositeInvariant_lt_of_transition`, `wellFounded_inductiveStepTransition`,
  `exists_iterate_terminal_of_step`.
* `smooth_id_strong_and_log_resolution`,
  `isPrincipalization_comp_blowupToBase_of_isStrongResolution`,
  `isEffectiveCartier_of_isRegular_dim_le_one`,
  `isPrincipalization_fromNormalization_of_isNagataScheme`,
  `exists_surface_blowupTower_isPrincipalization`,
  `exists_blowupTower_isPrincipalization_of_strongResolution_surface`.
* `harmonicNNRatSeq`, `not_wellFounded_lt_nnrat`, `not_wellFounded_lt_nnrat_lex_nat`,
  `harmonicNNRatSeq_notMem_boundedDenomRat_self`, `bmInvCusp_chain`, `bmDynamicRatCusp_lt`.
-/

public section
universe u
open CategoryTheory CategoryTheory.Limits IsLocalRing TopologicalSpace AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry.EmbeddedDesingularization.LexicographicInduction

/-! ### 1. Bounded-Denominator Stage Pairs and Lexicographic Invariants -/
section BMInvariant

/-- A single stage `(m_r, s_r)` storing the bounded-denominator clean-order numerator `cleanNum`
and `oldExceptionalCount`. -/
@[ext] structure BMStagePair where
  /-- Nonnegative integer numerator `m_r` of the scaled clean residual order `ν_r = m_r / D_r`. -/
  cleanNum : ℕ
  /-- Number `s_r` of old exceptional divisors accumulated at stage `r`. -/
  oldExceptionalCount : ℕ
  deriving DecidableEq, Repr

/-- Scaled rational clean order `ν_d(p) = m / d ∈ ℚ≥0` relative to denominator `d : ℕ+`. -/
@[expose] def BMStagePair.scaledOrder (d : ℕ+) (p : BMStagePair) : ℚ≥0 :=
  (p.cleanNum : ℚ≥0) / (d : ℚ≥0)

/-- Canonical projection of `BMStagePair` to the integer lexicographic product `ℕ ×ₗ ℕ`. -/
@[expose] def BMStagePair.toLexNatProd (p : BMStagePair) : ℕ ×ₗ ℕ :=
  toLex (p.cleanNum, p.oldExceptionalCount)

/-- Injectivity of `BMStagePair.toLexNatProd`. -/
theorem BMStagePair.toLexNatProd_injective : Function.Injective BMStagePair.toLexNatProd :=
  fun _ _ h ↦ BMStagePair.ext (congrArg Prod.fst (congrArg ofLex h))
    (congrArg Prod.snd (congrArg ofLex h))

/-- Scaled rational lexicographic pair `(ν_d(p), s) ∈ ℚ≥0 ×ₗ ℕ` relative to `d : ℕ+`. -/
@[expose] def BMStagePair.toLexRatProd (d : ℕ+) (p : BMStagePair) : ℚ≥0 ×ₗ ℕ :=
  toLex (p.scaledOrder d, p.oldExceptionalCount)

/-- Lexicographic linear order on `BMStagePair` induced by `(cleanNum, oldExceptionalCount)`. -/
instance BMStagePair.instLinearOrder : LinearOrder BMStagePair :=
  LinearOrder.lift' BMStagePair.toLexNatProd BMStagePair.toLexNatProd_injective

/-- Order isomorphism `BMStagePair ≃o (ℕ ×ₗ ℕ)`. -/
def BMStagePair.orderIsoLexNatProd : BMStagePair ≃o (ℕ ×ₗ ℕ) where
  toFun := BMStagePair.toLexNatProd
  invFun q := ⟨(ofLex q).1, (ofLex q).2⟩
  left_inv p := by
    cases p
    rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Well-foundedness of `<` on `BMStagePair`. -/
instance BMStagePair.instWellFoundedLT : WellFoundedLT BMStagePair :=
  InvImage.wf BMStagePair.toLexNatProd (WellFounded.prod_lex wellFounded_lt wellFounded_lt)

/-- The `d`-bounded nonnegative rational lattice `Λ_d = (1 / d) • ℕ ⊆ ℚ≥0`. -/
@[expose] def BoundedDenomRat (d : ℕ+) : Set ℚ≥0 :=
  Set.range fun m : ℕ ↦ (m : ℚ≥0) / (d : ℚ≥0)

/-- Membership characterization for `BoundedDenomRat d`. -/
theorem mem_boundedDenomRat_iff {d : ℕ+} {q : ℚ≥0} :
    q ∈ BoundedDenomRat d ↔ ∃ m : ℕ, (m : ℚ≥0) / (d : ℚ≥0) = q := Iff.rfl

/-- Divisibility refinement of bounded-denominator lattices (`d₁ ∣ d₂ → Λ_{d₁} ⊆ Λ_{d₂}`). -/
theorem boundedDenomRat_mono_of_dvd {d₁ d₂ : ℕ+} (hdvd : (d₁ : ℕ) ∣ (d₂ : ℕ)) :
    BoundedDenomRat d₁ ⊆ BoundedDenomRat d₂ := by
  rintro _ ⟨m, rfl⟩
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : (k : ℚ≥0) ≠ 0 := fun hk_zero ↦ d₂.ne_zero (by
    rw [hk, Nat.cast_eq_zero.mp hk_zero, mul_zero])
  have hd₂ : (d₂ : ℚ≥0) = (d₁ : ℚ≥0) * (k : ℚ≥0) := by exact_mod_cast hk
  refine ⟨m * k, ?_⟩
  change ((m * k : ℕ) : ℚ≥0) / (d₂ : ℚ≥0) = (m : ℚ≥0) / (d₁ : ℚ≥0)
  rw [Nat.cast_mul, hd₂, mul_div_mul_right _ _ hk0]

/-- Comparing scaled rational orders reduces to comparing integer numerators. -/
@[simp] theorem scaledOrder_le_iff (d : ℕ+) (p₁ p₂ : BMStagePair) :
    p₁.scaledOrder d ≤ p₂.scaledOrder d ↔ p₁.cleanNum ≤ p₂.cleanNum := by
  dsimp only [BMStagePair.scaledOrder]
  rw [div_le_div_iff_of_pos_right (Nat.cast_pos.mpr d.pos), Nat.cast_le]

/-- Strict comparison of scaled rational orders reduces to strict comparison of numerators. -/
@[simp] theorem scaledOrder_lt_iff (d : ℕ+) (p₁ p₂ : BMStagePair) :
    p₁.scaledOrder d < p₂.scaledOrder d ↔ p₁.cleanNum < p₂.cleanNum := by
  dsimp only [BMStagePair.scaledOrder]
  rw [div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr d.pos), Nat.cast_lt]

/-- Equality of scaled rational orders holds iff integer numerators agree. -/
theorem scaledOrder_inj (d : ℕ+) {p₁ p₂ : BMStagePair} :
    p₁.scaledOrder d = p₂.scaledOrder d ↔ p₁.cleanNum = p₂.cleanNum := by
  rw [le_antisymm_iff, scaledOrder_le_iff, scaledOrder_le_iff, ← le_antisymm_iff]

/-- Rational lexicographic comparison of stage pairs agrees with integer lexicographic order. -/
theorem toLexRatProd_lt_iff (d : ℕ+) (p₁ p₂ : BMStagePair) :
    p₁.toLexRatProd d < p₂.toLexRatProd d ↔ p₁ < p₂ := by
  dsimp only [BMStagePair.toLexRatProd]
  change Prod.Lex (· < ·) (· < ·) (p₁.scaledOrder d, p₁.oldExceptionalCount)
      (p₂.scaledOrder d, p₂.oldExceptionalCount) ↔
    Prod.Lex (· < ·) (· < ·) (p₁.cleanNum, p₁.oldExceptionalCount)
      (p₂.cleanNum, p₂.oldExceptionalCount)
  rw [Prod.lex_def, Prod.lex_def, scaledOrder_lt_iff, scaledOrder_inj]

/-- Order isomorphism `ℕ ≃o BoundedDenomRat d` sending `m ↦ m / d`. -/
noncomputable def natOrderIsoBoundedDenomRat (d : ℕ+) : ℕ ≃o BoundedDenomRat d :=
  let f : ℕ → BoundedDenomRat d := fun m ↦ ⟨(m : ℚ≥0) / (d : ℚ≥0), ⟨m, rfl⟩⟩
  have hle : ∀ m₁ m₂ : ℕ, f m₁ ≤ f m₂ ↔ m₁ ≤ m₂ := fun m₁ m₂ ↦ by
    change (m₁ : ℚ≥0) / (d : ℚ≥0) ≤ (m₂ : ℚ≥0) / (d : ℚ≥0) ↔ m₁ ≤ m₂
    rw [div_le_div_iff_of_pos_right (Nat.cast_pos.mpr d.pos), Nat.cast_le]
  have hinj : Function.Injective f := fun m₁ m₂ h ↦
    le_antisymm ((hle m₁ m₂).mp h.le) ((hle m₂ m₁).mp h.ge)
  { Equiv.ofBijective f ⟨hinj, fun q ↦ let ⟨m, hm⟩ := q.2; ⟨m, Subtype.ext hm⟩⟩ with
    map_rel_iff' := fun {a b} ↦ hle a b }

/-- Underlying rational value of `natOrderIsoBoundedDenomRat d m`. -/
@[simp] theorem natOrderIsoBoundedDenomRat_apply_coe (d : ℕ+) (m : ℕ) :
    ((natOrderIsoBoundedDenomRat d m : BoundedDenomRat d) : ℚ≥0) = (m : ℚ≥0) / (d : ℚ≥0) := by
  rfl
/-- The `d`-bounded rational stage space `(BoundedDenomRat d) ×ₗ ℕ`. -/
abbrev BoundedDenomRatStage (d : ℕ+) : Type := BoundedDenomRat d ×ₗ ℕ

/-- Exact single-stage order isomorphism `BoundedDenomRatStage d ≃o (ℕ ×ₗ ℕ)`. -/
noncomputable def boundedDenomRatStageOrderIso (d : ℕ+) :
    BoundedDenomRatStage d ≃o (ℕ ×ₗ ℕ) :=
  let fwd : BoundedDenomRatStage d → ℕ ×ₗ ℕ :=
    fun x ↦ toLex ((natOrderIsoBoundedDenomRat d).symm (ofLex x).1, (ofLex x).2)
  { toFun := fwd
    invFun := fun y ↦ toLex (natOrderIsoBoundedDenomRat d (ofLex y).1, (ofLex y).2)
    left_inv := fun x ↦
      congrArg toLex (Prod.ext ((natOrderIsoBoundedDenomRat d).apply_symm_apply _) rfl)
    right_inv := fun y ↦
      congrArg toLex (Prod.ext ((natOrderIsoBoundedDenomRat d).symm_apply_apply _) rfl)
    map_rel_iff' := fun {x y} ↦ by
      change fwd x ≤ fwd y ↔ x ≤ y
      rw [le_iff_lt_or_eq, le_iff_lt_or_eq]
      refine or_congr ?_ ?_
      · change Prod.Lex (· < ·) (· < ·) (ofLex (fwd x)) (ofLex (fwd y)) ↔
          Prod.Lex (· < ·) (· < ·) (ofLex x) (ofLex y)
        simp only [fwd, ofLex_toLex, Prod.lex_def, OrderIso.lt_iff_lt,
          (natOrderIsoBoundedDenomRat d).symm.injective.eq_iff]
      · exact ⟨fun h ↦ congrArg toLex (Prod.ext ((natOrderIsoBoundedDenomRat d).symm.injective
          (congrArg (fun z ↦ (ofLex z).1) h)) (congrArg (fun z ↦ (ofLex z).2) h)),
          fun h ↦ h ▸ rfl⟩ }

/-- Stage order isomorphism `BMStagePair ≃o BoundedDenomRatStage d`. -/
noncomputable def bmStagePairOrderIsoBoundedDenom (d : ℕ+) :
    BMStagePair ≃o BoundedDenomRatStage d :=
  BMStagePair.orderIsoLexNatProd.trans (boundedDenomRatStageOrderIso d).symm

/-- An `n`-stage Bierstone–Milman local invariant `(inv_0, …, inv_{n - 1})`. -/
abbrev BMInvariant (n : ℕ) : Type := Fin n → BMStagePair
/-- Multi-stage bounded-denominator rational lexicographic space `Πₗ r : Fin n, Σ_{scale r}`. -/
abbrev BMRationalStages (n : ℕ) (scale : Fin n → ℕ+) : Type :=
  Πₗ r : Fin n, BoundedDenomRatStage (scale r)
/-- Multi-stage integer-pair lexicographic space `Πₗ _ : Fin n, (ℕ ×ₗ ℕ)`. -/
abbrev BMNatLexStages (n : ℕ) : Type := Πₗ _ : Fin n, (ℕ ×ₗ ℕ)
/-- Realization of a stage pair in `BoundedDenomRatStage d`. -/
@[expose] def bmToRationalStage (d : ℕ+) (p : BMStagePair) : BoundedDenomRatStage d :=
  toLex (⟨p.scaledOrder d, ⟨p.cleanNum, rfl⟩⟩, p.oldExceptionalCount)
/-- Scaled rational realization `Ψ_scale(inv)` in `BMRationalStages n scale`. -/
@[expose] def bmToRationalStages {n : ℕ} (scale : Fin n → ℕ+) (inv : BMInvariant n) :
    BMRationalStages n scale := toLex fun r ↦ bmToRationalStage (scale r) (inv r)
/-- Integer-pair lexicographic realization in `BMNatLexStages n`. -/
@[expose] def bmToNatLexStages {n : ℕ} (inv : BMInvariant n) : BMNatLexStages n :=
  toLex fun r ↦ (inv r).toLexNatProd

/-- Coordinatewise `OrderIso` congruence across `Πₗ r : Fin n, α r`. -/
noncomputable def piLexCongrOrderIso {n : ℕ} {α β : Fin n → Type*}
    [∀ r, PartialOrder (α r)] [∀ r, PartialOrder (β r)]
    (e : ∀ r : Fin n, α r ≃o β r) : (Πₗ r, α r) ≃o (Πₗ r, β r) :=
  let fwd : (Πₗ r, α r) → (Πₗ r, β r) := fun x ↦ toLex fun r ↦ e r (ofLex x r)
  { toFun := fwd
    invFun := fun y ↦ toLex fun r ↦ (e r).symm (ofLex y r)
    left_inv := fun x ↦ congrArg toLex (funext fun r ↦ (e r).symm_apply_apply (ofLex x r))
    right_inv := fun y ↦ congrArg toLex (funext fun r ↦ (e r).apply_symm_apply (ofLex y r))
    map_rel_iff' := fun {x y} ↦ by
      change fwd x ≤ fwd y ↔ x ≤ y
      rw [le_iff_lt_or_eq, le_iff_lt_or_eq]
      refine or_congr ?_ ?_
      · exact ⟨fun ⟨r, heq, hr⟩ ↦ ⟨r, fun i hi ↦ (e i).injective (heq i hi), (e r).lt_iff_lt.mp hr⟩,
          fun ⟨r, heq, hr⟩ ↦ ⟨r, fun i hi ↦ congrArg (e i) (heq i hi), (e r).lt_iff_lt.mpr hr⟩⟩
      · exact ⟨fun h ↦ congrArg toLex
          (funext fun r ↦ (e r).injective (congrFun (congrArg ofLex h) r)), fun h ↦ h ▸ rfl⟩ }

/-- Multi-stage rational-to-integer order isomorphism
`BMRationalStages n scale ≃o BMNatLexStages n`. -/
noncomputable def bmRationalStagesOrderIsoNatLex (n : ℕ) (scale : Fin n → ℕ+) :
    BMRationalStages n scale ≃o BMNatLexStages n :=
  piLexCongrOrderIso fun r ↦ boundedDenomRatStageOrderIso (scale r)

/-- Order isomorphism `Lex (BMInvariant n) ≃o BMRationalStages n scale`. -/
noncomputable def bmInvariantOrderIsoRationalStages (n : ℕ) (scale : Fin n → ℕ+) :
    Lex (BMInvariant n) ≃o BMRationalStages n scale :=
  piLexCongrOrderIso fun r ↦ bmStagePairOrderIsoBoundedDenom (scale r)

/-- Fixed-scale strict lexicographic comparison `BMInvariantLt n scale` on `BMInvariant n`. -/
@[expose] def BMInvariantLt (n : ℕ) (scale : Fin n → ℕ+) (inv₁ inv₂ : BMInvariant n) : Prop :=
  @Pi.Lex (Fin n) (fun _ ↦ BMStagePair) (· < ·)
    (fun {r} p₁ p₂ ↦ p₁.toLexRatProd (scale r) < p₂.toLexRatProd (scale r)) inv₁ inv₂

/-- `BMInvariantLt n scale inv₁ inv₂` iff `toLex inv₁ < toLex inv₂` in `Lex (BMInvariant n)`. -/
theorem bmInvariantLt_iff_toLex_lt (n : ℕ) (scale : Fin n → ℕ+) (inv₁ inv₂ : BMInvariant n) :
    BMInvariantLt n scale inv₁ inv₂ ↔ (toLex inv₁ : Lex (BMInvariant n)) < toLex inv₂ :=
  ⟨fun ⟨r, heq, hr⟩ ↦ ⟨r, heq, (toLexRatProd_lt_iff (scale r) _ _).mp hr⟩,
    fun ⟨r, heq, hr⟩ ↦ ⟨r, heq, (toLexRatProd_lt_iff (scale r) _ _).mpr hr⟩⟩

/-- `BMInvariantLt n scale inv₁ inv₂` iff `bmToRationalStages scale inv₁ <
bmToRationalStages scale inv₂`. -/
theorem bmInvariantLt_iff_rationalStages_lt (n : ℕ) (scale : Fin n → ℕ+)
    (inv₁ inv₂ : BMInvariant n) :
    BMInvariantLt n scale inv₁ inv₂ ↔
      bmToRationalStages scale inv₁ < bmToRationalStages scale inv₂ := by
  refine ⟨fun ⟨r, heq, hr⟩ ↦ ⟨r, fun i hi ↦ congrArg (bmToRationalStage (scale i)) (heq i hi), ?_⟩,
    fun ⟨r, heq, hr⟩ ↦ ⟨r, fun i hi ↦ ?_, ?_⟩⟩
  · change Prod.Lex (· < ·) (· < ·) (ofLex ((inv₁ r).toLexRatProd (scale r)))
      (ofLex ((inv₂ r).toLexRatProd (scale r))) at hr
    change Prod.Lex (· < ·) (· < ·) (ofLex (bmToRationalStage (scale r) (inv₁ r)))
      (ofLex (bmToRationalStage (scale r) (inv₂ r)))
    rw [Prod.lex_def] at hr ⊢
    exact hr.elim Or.inl fun ⟨h1, h2⟩ ↦ Or.inr ⟨Subtype.ext h1, h2⟩
  · have hp := congrArg ofLex (heq i hi)
    exact BMStagePair.ext ((scaledOrder_inj (scale i)).mp
      (congrArg Subtype.val (congrArg Prod.fst hp))) (congrArg Prod.snd hp)
  · change Prod.Lex (· < ·) (· < ·) (ofLex (bmToRationalStage (scale r) (inv₁ r)))
      (ofLex (bmToRationalStage (scale r) (inv₂ r))) at hr
    change Prod.Lex (· < ·) (· < ·) (ofLex ((inv₁ r).toLexRatProd (scale r)))
      (ofLex ((inv₂ r).toLexRatProd (scale r)))
    rw [Prod.lex_def] at hr ⊢
    exact hr.elim Or.inl fun ⟨h1, h2⟩ ↦ Or.inr ⟨congrArg Subtype.val h1, h2⟩

/-- Well-foundedness of `Pi.Lex` across `Fin n` for any family of well-founded orders. -/
theorem wellFounded_piLex_fin :
    ∀ (n : ℕ) (β : Fin n → Type*) [∀ r, LT (β r)] [∀ r, WellFoundedLT (β r)],
      WellFounded (Pi.Lex (· < ·) (· < ·) : (∀ r, β r) → (∀ r, β r) → Prop)
  | 0, _, _, _ => WellFounded.intro fun x ↦ Acc.intro x fun _ ⟨r, _, _⟩ ↦ Fin.elim0 r
  | n + 1, β, _, _ => by
    let split : (∀ r : Fin (n + 1), β r) → β 0 × (∀ i : Fin n, β i.succ) :=
      fun x ↦ (x 0, fun i ↦ x i.succ)
    have hwf_prod := WellFounded.prod_lex (ra := ((· < ·) : β 0 → β 0 → Prop)) wellFounded_lt
      (wellFounded_piLex_fin n (fun i : Fin n ↦ β i.succ))
    refine WellFounded.mono (InvImage.wf split hwf_prod) fun x y ⟨r, heq, hr⟩ ↦ ?_
    refine Fin.cases (motive := fun r : Fin (n + 1) ↦
      (∀ i < r, x i = y i) → x r < y r →
        Prod.Lex (· < ·) (Pi.Lex (· < ·) (· < ·)) (split x) (split y))
      (fun _ h0 ↦ Prod.Lex.left _ _ h0) (fun j hj_eq hj_lt ↦ ?_) r heq hr
    have h0 : x 0 = y 0 := hj_eq 0 (Fin.succ_pos j)
    have h1 : (split x).1 = (split y).1 := h0
    rw [show split x = ((split y).1, (split x).2) from Prod.ext h1 rfl]
    exact Prod.Lex.right _ ⟨j, fun i hi ↦ hj_eq i.succ (Fin.succ_lt_succ_iff.mpr hi), hj_lt⟩

/-- `Lex (BMInvariant n)` satisfies `WellFoundedLT` in every dimension `n : ℕ`. -/
theorem instWellFoundedLTLexBMInvariant (n : ℕ) : WellFoundedLT (Lex (BMInvariant n)) :=
  wellFounded_piLex_fin n fun _ ↦ BMStagePair
attribute [local instance] instWellFoundedLTLexBMInvariant

/-- `BMNatLexStages n` satisfies `WellFoundedLT` in every dimension `n : ℕ`. -/
theorem instWellFoundedLTBMNatLexStages (n : ℕ) : WellFoundedLT (BMNatLexStages n) :=
  wellFounded_piLex_fin n fun _ ↦ ℕ ×ₗ ℕ

/-- Well-foundedness of the fixed-scale lexicographic ordering `BMInvariantLt n scale` on
`BMInvariant n`. -/
theorem wellFounded_bmInvariantLt (n : ℕ) (scale : Fin n → ℕ+) :
    WellFounded (BMInvariantLt n scale) :=
  WellFounded.mono (wellFounded_piLex_fin n fun _ ↦ BMStagePair) fun inv₁ inv₂ h ↦
    (bmInvariantLt_iff_toLex_lt n scale inv₁ inv₂).mp h

/-- Prefix truncation `τ_{m ≤ n}` restricting an `n`-stage invariant to its first `m` stages. -/
@[expose] def bmTruncatePrefix {n m : ℕ} (h : m ≤ n) (inv : BMInvariant n) : BMInvariant m :=
  fun i ↦ inv (Fin.castLE h i)
/-- Stage evaluation of `bmTruncatePrefix`. -/
@[simp] theorem bmTruncatePrefix_apply {n m : ℕ} (h : m ≤ n) (inv : BMInvariant n) (i : Fin m) :
    bmTruncatePrefix h inv i = inv (Fin.castLE h i) := rfl

/-- Numerator-encoded prefix-dependent scaling comparison `BMDynamicInvariantLt n dynScale` on
`BMInvariant n`. -/
@[expose] def BMDynamicInvariantLt (n : ℕ) (dynScale : ∀ r : Fin n, BMInvariant r.val → ℕ+)
    (inv₁ inv₂ : BMInvariant n) : Prop :=
  ∃ r : Fin n, (∀ i : Fin n, i < r → inv₁ i = inv₂ i) ∧
    (inv₁ r).toLexRatProd (dynScale r (bmTruncatePrefix r.isLt.le inv₁)) <
      (inv₂ r).toLexRatProd (dynScale r (bmTruncatePrefix r.isLt.le inv₂))

/-- `BMDynamicInvariantLt n dynScale` agrees with `toLex inv₁ < toLex inv₂` because prefixes `< r`
coincide at the first disagreement `r`. -/
theorem bmDynamicInvariantLt_iff_toLex_lt (n : ℕ)
    (dynScale : ∀ r : Fin n, BMInvariant r.val → ℕ+) (inv₁ inv₂ : BMInvariant n) :
    BMDynamicInvariantLt n dynScale inv₁ inv₂ ↔
      (toLex inv₁ : Lex (BMInvariant n)) < toLex inv₂ := by
  refine ⟨fun ⟨r, heq, hr⟩ ↦ ?_, fun ⟨r, heq, hr⟩ ↦ ?_⟩
  · have hpref : bmTruncatePrefix r.isLt.le inv₁ = bmTruncatePrefix r.isLt.le inv₂ :=
      funext fun i ↦ heq (Fin.castLE r.isLt.le i) i.isLt
    rw [hpref] at hr
    exact ⟨r, heq, (toLexRatProd_lt_iff _ _ _).mp hr⟩
  · have hpref : bmTruncatePrefix r.isLt.le inv₁ = bmTruncatePrefix r.isLt.le inv₂ :=
      funext fun i ↦ heq (Fin.castLE r.isLt.le i) i.isLt
    refine ⟨r, heq, ?_⟩
    rw [hpref]
    exact (toLexRatProd_lt_iff _ _ _).mpr hr

/-- Well-foundedness of the numerator-encoded prefix-dependent comparison
`BMDynamicInvariantLt n dynScale` on `BMInvariant n`. -/
theorem wellFounded_bmDynamicInvariantLt (n : ℕ)
    (dynScale : ∀ r : Fin n, BMInvariant r.val → ℕ+) :
    WellFounded (BMDynamicInvariantLt n dynScale) :=
  WellFounded.mono (wellFounded_piLex_fin n fun _ ↦ BMStagePair) fun inv₁ inv₂ h ↦
    (bmDynamicInvariantLt_iff_toLex_lt n dynScale inv₁ inv₂).mp h

/-- For a prefix-independent denominator profile, `BMDynamicInvariantLt` equals `BMInvariantLt`. -/
theorem bmDynamicInvariantLt_const_iff (n : ℕ) (scale : Fin n → ℕ+) (inv₁ inv₂ : BMInvariant n) :
    BMDynamicInvariantLt n (fun r _ ↦ scale r) inv₁ inv₂ ↔ BMInvariantLt n scale inv₁ inv₂ := by
  rw [bmDynamicInvariantLt_iff_toLex_lt, bmInvariantLt_iff_toLex_lt]

/-- Prefix truncation restricting an `n`-stage rational tuple `q : Fin n → ℚ≥0 ×ₗ ℕ` to its
first `m` coordinates (`m ≤ n`). -/
@[expose] def ratTruncatePrefix {n m : ℕ} (h : m ≤ n) (q : Fin n → ℚ≥0 ×ₗ ℕ) :
    Fin m → ℚ≥0 ×ₗ ℕ :=
  fun i ↦ q (Fin.castLE h i)

/-- Stage evaluation of `ratTruncatePrefix`. -/
@[simp] theorem ratTruncatePrefix_apply {n m : ℕ} (h : m ≤ n) (q : Fin n → ℚ≥0 ×ₗ ℕ)
    (i : Fin m) : ratTruncatePrefix h q i = q (Fin.castLE h i) := rfl

/-- Subtype of `n`-stage rational tuples `q : Fin n → ℚ≥0 ×ₗ ℕ` whose `r`-th rational entry
lies in `BoundedDenomRat (dynScale r (ratTruncatePrefix r.isLt.le q))` for every `r : Fin n`. -/
@[expose] def BMDynamicRatStages (n : ℕ)
    (dynScale : ∀ r : Fin n, (Fin r.val → ℚ≥0 ×ₗ ℕ) → ℕ+) : Type :=
  {q : Fin n → ℚ≥0 ×ₗ ℕ //
    ∀ r : Fin n, (ofLex (q r)).1 ∈ BoundedDenomRat (dynScale r (ratTruncatePrefix r.isLt.le q))}

/-- Extensionality for `BMDynamicRatStages`. -/
@[ext] theorem BMDynamicRatStages.ext {n : ℕ}
    {dynScale : ∀ r : Fin n, (Fin r.val → ℚ≥0 ×ₗ ℕ) → ℕ+}
    {x y : BMDynamicRatStages n dynScale} (h : x.1 = y.1) : x = y :=
  Subtype.ext h

/-- Genuine lexicographic linear order on `BMDynamicRatStages n dynScale` lifted from
`Πₗ _ : Fin n, (ℚ≥0 ×ₗ ℕ)`. -/
noncomputable instance BMDynamicRatStages.instLinearOrder (n : ℕ)
    (dynScale : ∀ r : Fin n, (Fin r.val → ℚ≥0 ×ₗ ℕ) → ℕ+) :
    LinearOrder (BMDynamicRatStages n dynScale) :=
  LinearOrder.lift' (fun x ↦ (toLex x.1 : Πₗ _ : Fin n, (ℚ≥0 ×ₗ ℕ)))
    (fun _ _ h ↦ Subtype.ext (congrArg ofLex h))

/-- Strict inequality in `BMDynamicRatStages n dynScale` is the genuine lexicographic order on
`Πₗ _ : Fin n, (ℚ≥0 ×ₗ ℕ)`. -/
theorem bmDynamicRatStages_lt_iff {n : ℕ}
    {dynScale : ∀ r : Fin n, (Fin r.val → ℚ≥0 ×ₗ ℕ) → ℕ+}
    (x y : BMDynamicRatStages n dynScale) :
    x < y ↔ (toLex x.1 : Πₗ _ : Fin n, (ℚ≥0 ×ₗ ℕ)) < toLex y.1 := Iff.rfl

/-- Non-strict inequality in `BMDynamicRatStages n dynScale` is the genuine lexicographic order on
`Πₗ _ : Fin n, (ℚ≥0 ×ₗ ℕ)`. -/
theorem bmDynamicRatStages_le_iff {n : ℕ}
    {dynScale : ∀ r : Fin n, (Fin r.val → ℚ≥0 ×ₗ ℕ) → ℕ+}
    (x y : BMDynamicRatStages n dynScale) :
    x ≤ y ↔ (toLex x.1 : Πₗ _ : Fin n, (ℚ≥0 ×ₗ ℕ)) ≤ toLex y.1 := Iff.rfl

private theorem boundedDenomRat_symm_eq {d₁ d₂ : ℕ+} (hd : d₁ = d₂)
    {q₁ q₂ : ℚ≥0} (hq₁ : q₁ ∈ BoundedDenomRat d₁) (hq₂ : q₂ ∈ BoundedDenomRat d₂) :
    (natOrderIsoBoundedDenomRat d₁).symm ⟨q₁, hq₁⟩ =
      (natOrderIsoBoundedDenomRat d₂).symm ⟨q₂, hq₂⟩ ↔ q₁ = q₂ := by
  subst hd
  exact (natOrderIsoBoundedDenomRat d₁).symm.injective.eq_iff.trans Subtype.ext_iff

private theorem boundedDenomRat_symm_lt {d₁ d₂ : ℕ+} (hd : d₁ = d₂)
    {q₁ q₂ : ℚ≥0} (hq₁ : q₁ ∈ BoundedDenomRat d₁) (hq₂ : q₂ ∈ BoundedDenomRat d₂) :
    (natOrderIsoBoundedDenomRat d₁).symm ⟨q₁, hq₁⟩ <
      (natOrderIsoBoundedDenomRat d₂).symm ⟨q₂, hq₂⟩ ↔ q₁ < q₂ := by
  subst hd
  exact (natOrderIsoBoundedDenomRat d₁).symm.lt_iff_lt

private theorem boundedDenomRat_apply_symm {d₁ d₂ : ℕ+} (hd : d₁ = d₂)
    {q : ℚ≥0} (hq : q ∈ BoundedDenomRat d₂) :
    ((natOrderIsoBoundedDenomRat d₁ ((natOrderIsoBoundedDenomRat d₂).symm ⟨q, hq⟩) :
      BoundedDenomRat d₁) : ℚ≥0) = q := by
  subst hd
  exact congrArg Subtype.val ((natOrderIsoBoundedDenomRat d₁).apply_symm_apply ⟨q, hq⟩)

private noncomputable def bmDynamicRatToNatLex {n : ℕ}
    (dynScale : ∀ r : Fin n, (Fin r.val → ℚ≥0 ×ₗ ℕ) → ℕ+)
    (x : BMDynamicRatStages n dynScale) : BMNatLexStages n :=
  toLex fun r ↦
    toLex ((natOrderIsoBoundedDenomRat (dynScale r (ratTruncatePrefix r.isLt.le x.1))).symm
      ⟨(ofLex (x.1 r)).1, x.2 r⟩, (ofLex (x.1 r)).2)

private noncomputable def bmDynamicNatLexToRatAux {n : ℕ}
    (dynScale : ∀ r : Fin n, (Fin r.val → ℚ≥0 ×ₗ ℕ) → ℕ+)
    (y : BMNatLexStages n) : ℕ → ℚ≥0 ×ₗ ℕ :=
  WellFounded.fix Nat.lt_wfRel.wf fun r rec ↦
    if hr : r < n then
      let d := dynScale ⟨r, hr⟩ fun i ↦ rec i.1 i.isLt
      toLex (((natOrderIsoBoundedDenomRat d (ofLex (ofLex y ⟨r, hr⟩)).1 :
        BoundedDenomRat d) : ℚ≥0), (ofLex (ofLex y ⟨r, hr⟩)).2)
    else
      toLex (0, 0)

private theorem bmDynamicNatLexToRatAux_fin {n : ℕ}
    (dynScale : ∀ r : Fin n, (Fin r.val → ℚ≥0 ×ₗ ℕ) → ℕ+)
    (y : BMNatLexStages n) (r : Fin n) :
    bmDynamicNatLexToRatAux dynScale y r.1 =
      let d := dynScale r (ratTruncatePrefix r.isLt.le
        (fun s ↦ bmDynamicNatLexToRatAux dynScale y s.1))
      toLex (((natOrderIsoBoundedDenomRat d (ofLex (ofLex y r)).1 : BoundedDenomRat d) : ℚ≥0),
        (ofLex (ofLex y r)).2) := by
  rw [bmDynamicNatLexToRatAux, WellFounded.fix_eq]
  simp only [r.isLt, ↓reduceDIte]
  rfl

private noncomputable def bmDynamicNatLexToRat {n : ℕ}
    (dynScale : ∀ r : Fin n, (Fin r.val → ℚ≥0 ×ₗ ℕ) → ℕ+)
    (y : BMNatLexStages n) : BMDynamicRatStages n dynScale :=
  ⟨fun r ↦ bmDynamicNatLexToRatAux dynScale y r.1, fun r ↦ by
    dsimp only
    rw [bmDynamicNatLexToRatAux_fin]
    exact (natOrderIsoBoundedDenomRat _ (ofLex (ofLex y r)).1).2⟩

private theorem bmDynamicRatToNatLex_prefix_eq {n : ℕ}
    {dynScale : ∀ r : Fin n, (Fin r.val → ℚ≥0 ×ₗ ℕ) → ℕ+}
    {x₁ x₂ : BMDynamicRatStages n dynScale} (k : ℕ)
    (heq : ∀ i : Fin n, i.1 < k →
      ofLex (bmDynamicRatToNatLex dynScale x₁) i = ofLex (bmDynamicRatToNatLex dynScale x₂) i) :
    ∀ i : Fin n, i.1 < k → x₁.1 i = x₂.1 i := by
  induction k with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i.1)
  | succ k ih =>
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
    · exact ih (fun j hj ↦ heq j (Nat.lt_succ_of_lt hj)) i hik
    · have hagree : ratTruncatePrefix i.isLt.le x₁.1 = ratTruncatePrefix i.isLt.le x₂.1 :=
        funext fun j ↦ ih (fun j' hj' ↦ heq j' (Nat.lt_succ_of_lt hj'))
          (Fin.castLE i.isLt.le j) j.isLt
      have heqi := heq i (Nat.lt_succ_self _)
      have h1 : (ofLex (x₁.1 i)).1 = (ofLex (x₂.1 i)).1 :=
        (boundedDenomRat_symm_eq (congrArg (dynScale i) hagree) (x₁.2 i) (x₂.2 i)).mp
          (congrArg (fun z ↦ (ofLex z).1) heqi)
      exact congrArg toLex (Prod.ext h1 (congrArg (fun z ↦ (ofLex z).2) heqi))

/-- **Order Isomorphism for Dynamic Bounded-Denominator Rational Tuples**:
`BMDynamicRatStages n dynScale ≃o BMNatLexStages n`, proving that the genuine lexicographic order
on prefix-bounded rational tuples `Fin n → ℚ≥0 ×ₗ ℕ` is order-isomorphic to `BMNatLexStages n`. -/
noncomputable def bmDynamicRatStagesOrderIsoNatLex (n : ℕ)
    (dynScale : ∀ r : Fin n, (Fin r.val → ℚ≥0 ×ₗ ℕ) → ℕ+) :
    BMDynamicRatStages n dynScale ≃o BMNatLexStages n where
  toFun := bmDynamicRatToNatLex dynScale
  invFun := bmDynamicNatLexToRat dynScale
  left_inv x := by
    ext r
    have hstrong : ∀ k (hk : k < n),
        (bmDynamicNatLexToRat dynScale (bmDynamicRatToNatLex dynScale x)).1 ⟨k, hk⟩ =
          x.1 ⟨k, hk⟩ := by
      intro k hk
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        have hpref : ratTruncatePrefix hk.le
            (bmDynamicNatLexToRat dynScale (bmDynamicRatToNatLex dynScale x)).1 =
            ratTruncatePrefix hk.le x.1 :=
          funext fun i ↦ ih i.1 i.isLt (i.isLt.trans hk)
        change bmDynamicNatLexToRatAux dynScale (bmDynamicRatToNatLex dynScale x) k = x.1 ⟨k, hk⟩
        rw [bmDynamicNatLexToRatAux_fin dynScale _ ⟨k, hk⟩]
        dsimp only [bmDynamicRatToNatLex]
        exact congrArg toLex (Prod.ext
          (boundedDenomRat_apply_symm (congrArg (dynScale ⟨k, hk⟩) hpref) (x.2 ⟨k, hk⟩)) rfl)
    exact hstrong r.1 r.isLt
  right_inv y := by
    apply congrArg toLex
    funext r
    have haux := bmDynamicNatLexToRatAux_fin dynScale y r
    dsimp only [bmDynamicRatToNatLex, bmDynamicNatLexToRat]
    exact congrArg toLex (Prod.ext (by
      have hsub : (⟨(ofLex (bmDynamicNatLexToRatAux dynScale y r.1)).1,
          (bmDynamicNatLexToRat dynScale y).2 r⟩ :
          BoundedDenomRat (dynScale r (ratTruncatePrefix r.isLt.le
            (fun s ↦ bmDynamicNatLexToRatAux dynScale y s.1)))) =
          natOrderIsoBoundedDenomRat (dynScale r (ratTruncatePrefix r.isLt.le
            (fun s ↦ bmDynamicNatLexToRatAux dynScale y s.1))) (ofLex (ofLex y r)).1 :=
        Subtype.ext (congrArg (fun z ↦ (ofLex z).1) haux)
      change (natOrderIsoBoundedDenomRat _).symm _ = _
      rw [hsub, OrderIso.symm_apply_apply]; rfl) (congrArg (fun z ↦ (ofLex z).2) haux))
  map_rel_iff' {x₁ x₂} := by
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq]
    have hlt : bmDynamicRatToNatLex dynScale x₁ < bmDynamicRatToNatLex dynScale x₂ ↔ x₁ < x₂ := by
      constructor
      · rintro ⟨r, heq, hr⟩
        have hpref : ∀ i < r, x₁.1 i = x₂.1 i :=
          bmDynamicRatToNatLex_prefix_eq r.1 fun i hi ↦ heq i hi
        have hd : dynScale r (ratTruncatePrefix r.isLt.le x₁.1) =
            dynScale r (ratTruncatePrefix r.isLt.le x₂.1) :=
          congrArg (dynScale r) (funext fun j ↦ hpref (Fin.castLE r.isLt.le j) j.isLt)
        refine (bmDynamicRatStages_lt_iff x₁ x₂).mpr ⟨r, hpref, ?_⟩
        change Prod.Lex (· < ·) (· < ·)
          (ofLex (ofLex (bmDynamicRatToNatLex dynScale x₁) r))
          (ofLex (ofLex (bmDynamicRatToNatLex dynScale x₂) r)) at hr
        change Prod.Lex (· < ·) (· < ·) (ofLex (x₁.1 r)) (ofLex (x₂.1 r))
        rw [Prod.lex_def] at hr ⊢
        rcases hr with h1 | ⟨h1, h2⟩
        · exact Or.inl ((boundedDenomRat_symm_lt hd (x₁.2 r) (x₂.2 r)).mp h1)
        · exact Or.inr ⟨(boundedDenomRat_symm_eq hd (x₁.2 r) (x₂.2 r)).mp h1, h2⟩
      · intro hlt_x
        obtain ⟨r, hpref, hr⟩ := (bmDynamicRatStages_lt_iff x₁ x₂).mp hlt_x
        refine ⟨r, fun i hi ↦ congrArg toLex (Prod.ext ?_ ?_), ?_⟩
        · exact (boundedDenomRat_symm_eq (congrArg (dynScale i)
            (funext fun j ↦ hpref (Fin.castLE i.isLt.le j) (lt_trans j.isLt hi)))
            (x₁.2 i) (x₂.2 i)).mpr (congrArg (fun z ↦ (ofLex z).1) (hpref i hi))
        · exact congrArg (fun z ↦ (ofLex z).2) (hpref i hi)
        · have hd : dynScale r (ratTruncatePrefix r.isLt.le x₁.1) =
              dynScale r (ratTruncatePrefix r.isLt.le x₂.1) :=
            congrArg (dynScale r) (funext fun j ↦ hpref (Fin.castLE r.isLt.le j) j.isLt)
          change Prod.Lex (· < ·) (· < ·) (ofLex (x₁.1 r)) (ofLex (x₂.1 r)) at hr
          change Prod.Lex (· < ·) (· < ·)
            (ofLex (ofLex (bmDynamicRatToNatLex dynScale x₁) r))
            (ofLex (ofLex (bmDynamicRatToNatLex dynScale x₂) r))
          rw [Prod.lex_def] at hr ⊢
          rcases hr with h1 | ⟨h1, h2⟩
          · exact Or.inl ((boundedDenomRat_symm_lt hd (x₁.2 r) (x₂.2 r)).mpr h1)
          · exact Or.inr ⟨(boundedDenomRat_symm_eq hd (x₁.2 r) (x₂.2 r)).mpr h1, h2⟩
    refine or_congr hlt ⟨fun heq ↦ BMDynamicRatStages.ext (funext ?_), fun heq ↦ congrArg _ heq⟩
    exact fun i ↦ bmDynamicRatToNatLex_prefix_eq n (fun j _ ↦ congrFun (congrArg ofLex heq) j) i
      i.isLt

/-- `BMDynamicRatStages n dynScale` satisfies `WellFoundedLT` for any prefix-dependent
denominator family `dynScale`. -/
instance BMDynamicRatStages.instWellFoundedLT (n : ℕ)
    (dynScale : ∀ r : Fin n, (Fin r.val → ℚ≥0 ×ₗ ℕ) → ℕ+) :
    WellFoundedLT (BMDynamicRatStages n dynScale) :=
  WellFounded.mono (InvImage.wf (bmDynamicRatStagesOrderIsoNatLex n dynScale)
    (instWellFoundedLTBMNatLexStages n)) fun _ _ h ↦
      (bmDynamicRatStagesOrderIsoNatLex n dynScale).lt_iff_lt.mpr h

/-- **Well-Foundedness of Dynamic Bounded-Denominator Rational Tuples**: the genuine
lexicographic order on `BMDynamicRatStages n dynScale` is well-founded in every dimension `n`. -/
theorem wellFounded_bmDynamicRatStages (n : ℕ)
    (dynScale : ∀ r : Fin n, (Fin r.val → ℚ≥0 ×ₗ ℕ) → ℕ+) :
    WellFounded ((· < ·) : BMDynamicRatStages n dynScale → BMDynamicRatStages n dynScale → Prop) :=
  BMDynamicRatStages.instWellFoundedLT n dynScale

/-- Canonical order-preserving realization of `BMInvariant n` into `BMDynamicRatStages n dynScale`
via `bmDynamicRatStagesOrderIsoNatLex`. -/
noncomputable def bmToDynamicRatStages {n : ℕ}
    (dynScale : ∀ r : Fin n, (Fin r.val → ℚ≥0 ×ₗ ℕ) → ℕ+) (inv : BMInvariant n) :
    BMDynamicRatStages n dynScale :=
  (bmDynamicRatStagesOrderIsoNatLex n dynScale).symm (bmToNatLexStages inv)

/-- Comparing `BMInvariant n` realizations in `BMDynamicRatStages n dynScale` matches the
lexicographic order on `Lex (BMInvariant n)`. -/
theorem bmToDynamicRatStages_lt_iff {n : ℕ}
    (dynScale : ∀ r : Fin n, (Fin r.val → ℚ≥0 ×ₗ ℕ) → ℕ+) (inv₁ inv₂ : BMInvariant n) :
    bmToDynamicRatStages dynScale inv₁ < bmToDynamicRatStages dynScale inv₂ ↔
      (toLex inv₁ : Lex (BMInvariant n)) < toLex inv₂ := by
  rw [bmToDynamicRatStages, bmToDynamicRatStages, OrderIso.lt_iff_lt]
  refine ⟨fun ⟨r, heq, hr⟩ ↦ ⟨r, fun i hi ↦ BMStagePair.toLexNatProd_injective (heq i hi), hr⟩,
    fun ⟨r, heq, hr⟩ ↦ ⟨r, fun i hi ↦ congrArg BMStagePair.toLexNatProd (heq i hi), hr⟩⟩

/-- **Lexicographic Step Drop**: unchanged prefix `< r` and strict drop at stage `r` imply
`BMInvariantLt n scale inv' inv`. -/
theorem bmInvariantLt_of_prefix_eq_of_stage_lt {n : ℕ} {scale : Fin n → ℕ+}
    {inv' inv : BMInvariant n} (r : Fin n) (hpref : ∀ i : Fin n, i < r → inv' i = inv i)
    (hr : (inv' r).toLexRatProd (scale r) < (inv r).toLexRatProd (scale r)) :
    BMInvariantLt n scale inv' inv := ⟨r, hpref, hr⟩

/-- **Clean-Order Drop Law**: dropping `scaledOrder` at stage `r` strictly decreases the invariant
even if `oldExceptionalCount` at `r` and all later entries `j > r` grow arbitrarily. -/
theorem bmInvariantLt_of_scaledOrder_lt {n : ℕ} {scale : Fin n → ℕ+}
    {inv' inv : BMInvariant n} (r : Fin n) (hpref : ∀ i : Fin n, i < r → inv' i = inv i)
    (hord : (inv' r).scaledOrder (scale r) < (inv r).scaledOrder (scale r)) :
    BMInvariantLt n scale inv' inv := ⟨r, hpref, Prod.Lex.left _ _ hord⟩

/-- **Old-Exceptional Count Drop Law**: at constant `scaledOrder` at stage `r`, dropping
`oldExceptionalCount` strictly decreases the invariant. -/
theorem bmInvariantLt_of_oldExceptionalCount_lt {n : ℕ} {scale : Fin n → ℕ+}
    {inv' inv : BMInvariant n} (r : Fin n) (hpref : ∀ i : Fin n, i < r → inv' i = inv i)
    (hord : (inv' r).scaledOrder (scale r) = (inv r).scaledOrder (scale r))
    (hs : (inv' r).oldExceptionalCount < (inv r).oldExceptionalCount) :
    BMInvariantLt n scale inv' inv :=
  ⟨r, hpref, by dsimp only [BMStagePair.toLexRatProd]; rw [hord]; exact Prod.Lex.right _ hs⟩

/-- Dynamic-denominator clean-order drop law at stage `r`. -/
theorem bmDynamicInvariantLt_of_scaledOrder_lt {n : ℕ}
    {dynScale : ∀ r : Fin n, BMInvariant r.val → ℕ+} {inv' inv : BMInvariant n} (r : Fin n)
    (hpref : ∀ i : Fin n, i < r → inv' i = inv i)
    (hord : (inv' r).scaledOrder (dynScale r (bmTruncatePrefix r.isLt.le inv)) <
      (inv r).scaledOrder (dynScale r (bmTruncatePrefix r.isLt.le inv))) :
    BMDynamicInvariantLt n dynScale inv' inv :=
  ⟨r, hpref, by
    rw [show bmTruncatePrefix r.isLt.le inv' = bmTruncatePrefix r.isLt.le inv from
      funext fun i ↦ hpref (Fin.castLE r.isLt.le i) i.isLt]
    exact Prod.Lex.left _ _ hord⟩

/-- Dynamic-denominator old-exceptional count drop law at stage `r`. -/
theorem bmDynamicInvariantLt_of_oldExceptionalCount_lt {n : ℕ}
    {dynScale : ∀ r : Fin n, BMInvariant r.val → ℕ+} {inv' inv : BMInvariant n} (r : Fin n)
    (hpref : ∀ i : Fin n, i < r → inv' i = inv i)
    (hord : (inv' r).scaledOrder (dynScale r (bmTruncatePrefix r.isLt.le inv)) =
      (inv r).scaledOrder (dynScale r (bmTruncatePrefix r.isLt.le inv)))
    (hs : (inv' r).oldExceptionalCount < (inv r).oldExceptionalCount) :
    BMDynamicInvariantLt n dynScale inv' inv :=
  ⟨r, hpref, by
    rw [show bmTruncatePrefix r.isLt.le inv' = bmTruncatePrefix r.isLt.le inv from
      funext fun i ↦ hpref (Fin.castLE r.isLt.le i) i.isLt]
    dsimp only [BMStagePair.toLexRatProd]
    rw [hord]
    exact Prod.Lex.right _ hs⟩

end BMInvariant

/-! ### 2. Companion Marked Ideals and Abstract Chart-Factor Transitions -/
section DimensionInduction

/-- Companion marked ideal `(I_clean^d ⊔ M_mon^b, d * b)` on `X`. -/
@[expose] def companionMarkedIdeal {X : Scheme.{u}} (I_clean M_mon : X.IdealSheafData)
    (b d : ℕ) : MarkedIdeal X :=
  ((⟨I_clean, b⟩ : MarkedIdeal X) ^ d).hadd ((⟨M_mon, d⟩ : MarkedIdeal X) ^ b)
/-- Underlying ideal sheaf of `companionMarkedIdeal`. -/
@[simp] theorem companionMarkedIdeal_ideal {X : Scheme.{u}}
    (I_clean M_mon : X.IdealSheafData) (b d : ℕ) :
    (companionMarkedIdeal I_clean M_mon b d).ideal = I_clean ^ d ⊔ M_mon ^ b := rfl
/-- Marking multiplicity `d * b` of `companionMarkedIdeal`. -/
@[simp] theorem companionMarkedIdeal_mult {X : Scheme.{u}}
    (I_clean M_mon : X.IdealSheafData) (b d : ℕ) :
    (companionMarkedIdeal I_clean M_mon b d).mult = d * b := rfl

/-- **Multiplicity-`1` Triviality Equivalence**: `(J, 1)` is resolved iff `J = ⊤`. -/
theorem isResolved_one_iff_eq_top {X : Scheme.{u}} (J : X.IdealSheafData) :
    (⟨J, 1⟩ : MarkedIdeal X).IsResolved ↔ J = ⊤ := by
  rw [MarkedIdeal.isResolved_iff, MarkedIdeal.singularLocus_one, Closeds.coe_eq_empty,
    Scheme.IdealSheafData.support_eq_bot_iff]

/-- **Structural Criterion for Principalization from a Resolved Factor**: if a desingularization
`f` factors `I.comap f = E * J` with `E` effective Cartier, `(J, 1)` resolved, and `f` an
isomorphism over `Reg(X) \ V(I)`, then `J = ⊤`, `I.comap f = E`, and `IsPrincipalization I f`. -/
theorem isPrincipalization_of_isResolved_one_factorization {Y X : Scheme.{u}}
    {I : X.IdealSheafData} {E J : Y.IdealSheafData} (f : Y ⟶ X) [IsDesingularization f]
    (hfac : I.comap f = E * J) (hE : E.IsEffectiveCartier)
    (hJ : (⟨J, 1⟩ : MarkedIdeal Y).IsResolved)
    (hiso : ∀ U : X.Opens, (U : Set X) ⊆ X.regularLocus ∩ (I.support : Set X)ᶜ → IsIso (f ∣_ U)) :
    J = ⊤ ∧ I.comap f = E ∧ IsPrincipalization I f := by
  have hJtop : J = ⊤ := (isResolved_one_iff_eq_top J).mp hJ
  have hIE : I.comap f = E := by rw [hfac, hJtop, Scheme.IdealSheafData.mul_top]
  exact ⟨hJtop, hIE,
    { toIsDesingularization := inferInstance
      isEffectiveCartier_comap := hIE ▸ hE
      isIso_morphismRestrict_of_subset_regularLocus_diff_support := hiso }⟩

/-- **Trivial Resolved Factorization of a Principalization**: every principalization `f` of `I`
admits the trivial factorization `I.comap f = (I.comap f) * ⊤` with `I.comap f` effective Cartier
and `(⊤, 1)` resolved. -/
theorem exists_resolved_one_factorization_of_isPrincipalization {Y X : Scheme.{u}}
    (I : X.IdealSheafData) (f : Y ⟶ X) [IsPrincipalization I f] :
    ∃ E J : Y.IdealSheafData, I.comap f = E * J ∧ E.IsEffectiveCartier ∧
      (⟨J, 1⟩ : MarkedIdeal Y).IsResolved :=
  ⟨I.comap f, ⊤, (Scheme.IdealSheafData.mul_top (I.comap f)).symm,
    IsPrincipalization.isEffectiveCartier_comap (I := I) (f := f), MarkedIdeal.isResolved_top_one Y⟩

/-- **Singular Locus of Companion Marked Ideal**: intersection of `Sing((I_clean, b)^d)` and
`Sing((M_mon, d)^b)`. -/
theorem singularLocus_companionMarkedIdeal {X : Scheme.{u}}
    (I_clean M_mon : X.IdealSheafData) (b d : ℕ) :
    (companionMarkedIdeal I_clean M_mon b d).singularLocus =
      ((⟨I_clean, b⟩ : MarkedIdeal X) ^ d).singularLocus ∩
        ((⟨M_mon, d⟩ : MarkedIdeal X) ^ b).singularLocus :=
  MarkedIdeal.singularLocus_hadd (Nat.mul_comm d b)
/-- `Sing(I_clean, b) ∩ Sing(M_mon, d) ⊆ Sing(Comp(I_clean, M_mon, b, d))`. -/
theorem inter_singularLocus_subset_companionMarkedIdeal {X : Scheme.{u}}
    (I_clean M_mon : X.IdealSheafData) (b d : ℕ) :
    (⟨I_clean, b⟩ : MarkedIdeal X).singularLocus ∩ (⟨M_mon, d⟩ : MarkedIdeal X).singularLocus ⊆
      (companionMarkedIdeal I_clean M_mon b d).singularLocus := by
  rw [singularLocus_companionMarkedIdeal]
  exact Set.inter_subset_inter (MarkedIdeal.singularLocus_subset_pow _ d)
    (MarkedIdeal.singularLocus_subset_pow _ b)
/-- Permissibility of `C` for `(I_clean, b)` and `(M_mon, d)` implies permissibility for
`companionMarkedIdeal I_clean M_mon b d`. -/
theorem isPermissibleCenter_companionMarkedIdeal {X : Scheme.{u}}
    {I_clean M_mon C : X.IdealSheafData} {b d : ℕ}
    (hclean : (⟨I_clean, b⟩ : MarkedIdeal X).IsPermissibleCenter C)
    (hmon : (⟨M_mon, d⟩ : MarkedIdeal X).IsPermissibleCenter C) :
    (companionMarkedIdeal I_clean M_mon b d).IsPermissibleCenter C := by
  rw [MarkedIdeal.isPermissibleCenter_iff, companionMarkedIdeal_ideal, companionMarkedIdeal_mult]
  exact sup_le ((pow_le_pow_left₀ bot_le hclean d).trans_eq
    ((pow_mul C b d).symm.trans (congrArg (C ^ ·) (Nat.mul_comm b d))))
    ((pow_le_pow_left₀ bot_le hmon b).trans_eq (pow_mul C d b).symm)
/-- Permissibility of `C` for `(M_mon, μ - b)` and `(I_clean, b)` (`b ≤ μ`) implies permissibility
for `(M_mon * I_clean, μ)`. -/
theorem isPermissibleCenter_mul_of_permissible {X : Scheme.{u}}
    {I_clean M_mon C : X.IdealSheafData} {b μ : ℕ} (hbμ : b ≤ μ)
    (hmon : (⟨M_mon, μ - b⟩ : MarkedIdeal X).IsPermissibleCenter C)
    (hclean : (⟨I_clean, b⟩ : MarkedIdeal X).IsPermissibleCenter C) :
    (⟨M_mon * I_clean, μ⟩ : MarkedIdeal X).IsPermissibleCenter C := by
  rw [MarkedIdeal.isPermissibleCenter_iff] at hmon hclean ⊢
  have hprod : M_mon * I_clean ≤ C ^ (μ - b) * C ^ b := fun U ↦ Ideal.mul_mono (hmon U) (hclean U)
  exact hprod.trans_eq
    ((pow_add C (μ - b) b).symm.trans (congrArg (C ^ ·) (Nat.sub_add_cancel hbμ)))
/-- **Multiplicative Marked-Transform Factorization** along a permissible center `C`. -/
theorem markedTransform_mul_of_permissible {X : Scheme.{u}}
    {I_clean M_mon C : X.IdealSheafData} {b μ : ℕ} (hbμ : b ≤ μ)
    (hmon : (⟨M_mon, μ - b⟩ : MarkedIdeal X).IsPermissibleCenter C)
    (hclean : (⟨I_clean, b⟩ : MarkedIdeal X).IsPermissibleCenter C) :
    ((⟨M_mon * I_clean, μ⟩ : MarkedIdeal X).markedTransform C).ideal =
      ((⟨M_mon, μ - b⟩ : MarkedIdeal X).markedTransform C).ideal *
        ((⟨I_clean, b⟩ : MarkedIdeal X).markedTransform C).ideal := by
  simpa only [MarkedIdeal.markedTransform_ideal, Nat.sub_add_cancel hbμ] using
    Scheme.IdealSheafData.controlledTransform_mul_of_le_pow hmon hclean
/-- In any regular local ring `A` of Krull dimension `≤ 0`, `maximalIdeal A = ⊥`. -/
theorem maximalIdeal_eq_bot_of_isRegularLocalRing_dim_zero {A : Type*} [CommRing A]
    [IsRegularLocalRing A] (hdim : ringKrullDim A ≤ 0) : maximalIdeal A = ⊥ := by
  have heq0 : ringKrullDim A = ((0 : ℕ) : WithBot ℕ∞) :=
    le_antisymm hdim ringKrullDim_nonneg_of_nontrivial
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal] at heq0
  have hzero : (maximalIdeal A).spanFinrank = 0 := by exact_mod_cast heq0
  exact (Submodule.spanFinrank_eq_zero_iff_eq_bot (maximalIdeal A).fg_of_isNoetherianRing).mp hzero
/-- **Base Dimension `n = 0`**: on any regular scheme `X` with `topologicalKrullDim X ≤ 0`, every
ideal sheaf `I` with dense support complement equals `⊤`. -/
theorem eq_top_of_isRegular_dim_zero {X : Scheme.{u}} [IsRegular X]
    (hdim : topologicalKrullDim X ≤ 0) {I : X.IdealSheafData}
    (hI : Dense (I.support.compl : Set X)) : I = ⊤ := by
  rw [← Scheme.IdealSheafData.support_eq_bot_iff, ← Closeds.coe_eq_empty,
    Set.eq_empty_iff_forall_notMem]
  intro x hx
  have _ : IsRegularLocalRing (X.presheaf.stalk x) := ‹IsRegular X›.isRegularLocalRing_stalk x
  have hdim_x : ringKrullDim (X.presheaf.stalk x) ≤ 0 := by
    rw [ringKrullDim_stalk_eq_coheight]
    exact (TauCeti.coheight_le_topologicalKrullDim x).trans hdim
  have hle_max : I.stalkIdeal x ≤ maximalIdeal (X.presheaf.stalk x) := by
    simpa only [pow_one] using (I.natCast_le_orderAt_iff x 1).mp ((I.one_le_orderAt_iff x).mpr hx)
  exact stalkIdeal_ne_bot_of_dense_support_compl hI x
    (le_bot_iff.mp (hle_max.trans_eq (maximalIdeal_eq_bot_of_isRegularLocalRing_dim_zero hdim_x)))
/-- **Unconditional `0`-Dimensional Resolution & Principalization** on regular schemes. -/
theorem zero_dim_regular_resolution_and_principalization {X : Scheme.{u}} [IsRegular X]
    (hdim : topologicalKrullDim X ≤ 0) {I : X.IdealSheafData}
    (hI : Dense (I.support.compl : Set X)) {μ : ℕ} (hμ : 1 ≤ μ) :
    I = ⊤ ∧ (⟨I, μ⟩ : MarkedIdeal X).IsResolved ∧ IsPrincipalization I (𝟙 X) ∧
      IsBlowupTower 0 (𝟙 X) := by
  have htop : I = ⊤ := eq_top_of_isRegular_dim_zero hdim hI
  refine ⟨htop, htop ▸ MarkedIdeal.isResolved_top_of_one_le hμ, ?_, IsBlowupTower.id X⟩
  rw [htop, isPrincipalization_top_iff]; exact IsStrongResolution.of_isIso (𝟙 X)
/-- On any smooth `0`-dimensional `K`-scheme, `𝟙 X` is a `0`-step `IsLogResolution K I (𝟙 X)`. -/
theorem zero_dim_smooth_resolution_and_logResolution (K : Type u) [Field K] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Smooth (X ↘ Spec (.of K))]
    (hdim : topologicalKrullDim X ≤ 0) {I : X.IdealSheafData}
    (hI : Dense (I.support.compl : Set X)) :
    I = ⊤ ∧ IsLogResolution K I (𝟙 X) ∧ IsBlowupTower 0 (𝟙 X) := by
  have _ : IsRegular X := IsRegular.of_smooth (X ↘ Spec (.of K))
  have htop : I = ⊤ := eq_top_of_isRegular_dim_zero hdim hI
  refine ⟨htop, ?_, IsBlowupTower.id X⟩
  rw [htop, isLogResolution_top_iff]; exact IsStrongResolution.of_isIso (𝟙 X)
/-- **Dimension-`1` Controlled Power Law**: `C.controlledTransform (C ^ b) μ = E_C ^ (b - μ)`. -/
theorem controlledTransform_pow_self_le {X : Scheme.{u}} (C : X.IdealSheafData) {μ b : ℕ}
    (hμb : μ ≤ b) : C.controlledTransform (C ^ b) μ = C.exceptionalIdealSheaf ^ (b - μ) := by
  have hb : C ^ b = C ^ μ * C ^ (b - μ) := by rw [← pow_add, Nat.add_sub_of_le hμb]
  rw [hb, C.controlledTransform_pow_mul, C.totalTransform_pow, C.totalTransform_self]
/-- **One-Blowup Order Drop to `0`**: blowing up `C` once resolves `(C ^ b, b)` (`1 ≤ b`). -/
theorem one_step_markedTransform_pow_self {X : Scheme.{u}} (C : X.IdealSheafData) {b : ℕ}
    (hb : 1 ≤ b) :
    (⟨C ^ b, b⟩ : MarkedIdeal X).IsPermissibleCenter C ∧
      (⟨C ^ b, b⟩ : MarkedIdeal X).markedTransform C = ⟨⊤, b⟩ ∧
      ((⟨C ^ b, b⟩ : MarkedIdeal X).markedTransform C).IsResolved :=
  have hmt : (⟨C ^ b, b⟩ : MarkedIdeal X).markedTransform C = ⟨⊤, b⟩ :=
    MarkedIdeal.ext (by simp [MarkedIdeal.markedTransform_ideal]) rfl
  ⟨le_rfl, hmt, hmt ▸ MarkedIdeal.isResolved_top_of_one_le hb⟩
/-- At a closed point `p` of coheight `1` on a regular scheme `X`, `(pointIdeal X p hp) ^ b` has
exact local vanishing order `b`. -/
theorem orderAt_pointIdeal_pow_of_coheight_eq_one {X : Scheme.{u}} [IsRegular X] {p : X}
    (hp : IsClosed ({p} : Set X)) (hco : Order.coheight p = 1) (b : ℕ) :
    ((pointIdeal X p hp) ^ b).orderAt p = b := by
  let A := X.presheaf.stalk p
  have _ : IsRegularLocalRing A := ‹IsRegular X›.isRegularLocalRing_stalk p
  have _ : IsDiscreteValuationRing A :=
    TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr
      (by rw [ringKrullDim_stalk_eq_coheight, hco]; rfl)
  rw [Scheme.IdealSheafData.orderAt_def, Scheme.IdealSheafData.stalkIdeal_pow,
    stalkIdeal_pointIdeal_self X p hp]
  refine le_antisymm ?_ ((Ideal.natCast_le_localOrder_iff _ b).mpr le_rfl)
  by_contra hnot
  have hb1 : ((b + 1 : ℕ) : ℕ∞) ≤ (maximalIdeal A ^ b).localOrder :=
    ENat.natCast_add_one_le_iff.mpr (not_le.mp hnot)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hmax : maximalIdeal A = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
  rw [Ideal.natCast_le_localOrder_iff, hmax, Ideal.span_singleton_pow, Ideal.span_singleton_pow,
    Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton] at hb1
  obtain ⟨c, hc⟩ := hb1
  exact hπ.not_isUnit (IsUnit.of_mul_eq_one c (mul_left_cancel₀ (pow_ne_zero b hπ.ne_zero)
    (by rw [mul_one, ← mul_assoc, ← pow_succ, hc])).symm)
/-- **Dimension-`1` Point-Blowup Resolution**: `((pointIdeal X p hp) ^ b, b)` is unresolved at `p`
before blowup and resolved everywhere after `1` blowup. -/
theorem one_dim_pointIdeal_pow_unresolved_and_resolved {X : Scheme.{u}} [IsRegular X] {p : X}
    (hp : IsClosed ({p} : Set X)) (hco : Order.coheight p = 1) {b : ℕ} (hb : 1 ≤ b) :
    p ∈ (⟨(pointIdeal X p hp) ^ b, b⟩ : MarkedIdeal X).singularLocus ∧
      ¬ (⟨(pointIdeal X p hp) ^ b, b⟩ : MarkedIdeal X).IsResolved ∧
      ((⟨(pointIdeal X p hp) ^ b, b⟩ : MarkedIdeal X).markedTransform
        (pointIdeal X p hp)).IsResolved :=
  have hmem : p ∈ (⟨(pointIdeal X p hp) ^ b, b⟩ : MarkedIdeal X).singularLocus := by
    rw [MarkedIdeal.mem_singularLocus_iff, orderAt_pointIdeal_pow_of_coheight_eq_one hp hco b]
  ⟨hmem, fun hnot ↦ by
    rw [MarkedIdeal.isResolved_iff, Set.eq_empty_iff_forall_notMem] at hnot
    exact hnot p hmem, (one_step_markedTransform_pow_self (pointIdeal X p hp) hb).2.2⟩

/-- Local chart factor of an `(m + 1)`-dimensional marked ideal decomposition `(M_mon * I_clean, μ)`
carrying its clean multiplicity, monomial exponent sum, and `m`-dimensional slice invariant. -/
@[ext] structure ChartMarkedFactor (X : Scheme.{u}) (m : ℕ) where
  /-- Ambient marking multiplicity threshold `μ`. -/
  threshold : ℕ
  /-- Current clean residual multiplicity `b` (`0` in the purely monomial regime). -/
  cleanMult : ℕ
  /-- Sum of exceptional divisor exponents in the monomial factor. -/
  monomialExpSum : ℕ
  /-- Clean residual ideal sheaf `I_clean`. -/
  cleanIdeal : X.IdealSheafData
  /-- Monomial exceptional ideal sheaf `M_mon`. -/
  monomialIdeal : X.IdealSheafData
  /-- Bierstone–Milman invariant of the `m`-dimensional maximal-contact coefficient slice. -/
  sliceInv : BMInvariant m

/-- Underlying marked ideal `(M_mon * I_clean, threshold)` of `S : ChartMarkedFactor X m`. -/
@[expose] def ChartMarkedFactor.toMarkedIdeal {X : Scheme.{u}} {m : ℕ}
    (S : ChartMarkedFactor X m) : MarkedIdeal X :=
  ⟨S.monomialIdeal * S.cleanIdeal, S.threshold⟩
/-- Underlying ideal sheaf of `ChartMarkedFactor.toMarkedIdeal`. -/
@[simp] theorem ChartMarkedFactor.toMarkedIdeal_ideal {X : Scheme.{u}} {m : ℕ}
    (S : ChartMarkedFactor X m) :
    S.toMarkedIdeal.ideal = S.monomialIdeal * S.cleanIdeal := rfl
/-- Marking multiplicity of `ChartMarkedFactor.toMarkedIdeal`. -/
@[simp] theorem ChartMarkedFactor.toMarkedIdeal_mult {X : Scheme.{u}} {m : ℕ}
    (S : ChartMarkedFactor X m) : S.toMarkedIdeal.mult = S.threshold := rfl
/-- Terminal resolution predicate (`cleanMult = 0 ∧ monomialExpSum < threshold`). -/
@[expose] def ChartMarkedFactor.IsTerminalResolved {X : Scheme.{u}} {m : ℕ}
    (S : ChartMarkedFactor X m) : Prop :=
  S.cleanMult = 0 ∧ S.monomialExpSum < S.threshold
/-- Characterization of `ChartMarkedFactor.IsTerminalResolved`. -/
theorem ChartMarkedFactor.isTerminalResolved_iff {X : Scheme.{u}} {m : ℕ}
    (S : ChartMarkedFactor X m) :
    S.IsTerminalResolved ↔ S.cleanMult = 0 ∧ S.monomialExpSum < S.threshold := Iff.rfl

/-- Composite `(m + 1)`-dimensional lexicographic invariant space
`ℕ ×ₗ (ℕ ×ₗ BMRationalStages m scale)`. -/
abbrev CompositeStepRatInvariant (m : ℕ) (scale : Fin m → ℕ+) : Type :=
  ℕ ×ₗ (ℕ ×ₗ BMRationalStages m scale)

/-- Well-foundedness of `<` on `CompositeStepRatInvariant m scale`. -/
theorem instWellFoundedLTCompositeStepRatInvariant (m : ℕ) (scale : Fin m → ℕ+) :
    WellFoundedLT (CompositeStepRatInvariant m scale) := by
  let e := (bmInvariantOrderIsoRationalStages m scale).symm
  have hwf_slice : WellFounded ((· < ·) : BMRationalStages m scale → _ → Prop) :=
    WellFounded.mono (InvImage.wf e (wellFounded_piLex_fin m fun _ ↦ BMStagePair))
      fun _ _ hab ↦ e.lt_iff_lt.mpr hab
  exact WellFounded.prod_lex wellFounded_lt (WellFounded.prod_lex wellFounded_lt hwf_slice)
attribute [local instance] instWellFoundedLTCompositeStepRatInvariant

/-- Composite lexicographic invariant `(cleanMult, (monomialExpSum, Ψ_scale(sliceInv)))`. -/
@[expose] def ChartMarkedFactor.compositeInvariant {X : Scheme.{u}} {m : ℕ} (scale : Fin m → ℕ+)
    (S : ChartMarkedFactor X m) : CompositeStepRatInvariant m scale :=
  toLex (S.cleanMult, toLex (S.monomialExpSum, bmToRationalStages scale S.sliceInv))

/-- Abstract step relation `S ⇝ S'` between chart factors: clean-order drop, slice-invariant
drop at fixed `(cleanMult, monomialExpSum)`, or monomial exponent drop at `cleanMult = 0`. -/
@[expose] def InductiveStepTransition {m : ℕ} (scale : Fin m → ℕ+) {X X' : Scheme.{u}}
    (S' : ChartMarkedFactor X' m) (S : ChartMarkedFactor X m) : Prop :=
  S'.cleanMult < S.cleanMult ∨
    (S'.cleanMult = S.cleanMult ∧ S'.monomialExpSum = S.monomialExpSum ∧
      BMInvariantLt m scale S'.sliceInv S.sliceInv) ∨
    (S'.cleanMult = 0 ∧ S.cleanMult = 0 ∧ S'.monomialExpSum < S.monomialExpSum)

/-- Unfolding characterization of `InductiveStepTransition`. -/
theorem inductiveStepTransition_iff {m : ℕ} (scale : Fin m → ℕ+) {X X' : Scheme.{u}}
    (S' : ChartMarkedFactor X' m) (S : ChartMarkedFactor X m) :
    InductiveStepTransition scale S' S ↔
      S'.cleanMult < S.cleanMult ∨
        (S'.cleanMult = S.cleanMult ∧ S'.monomialExpSum = S.monomialExpSum ∧
          BMInvariantLt m scale S'.sliceInv S.sliceInv) ∨
        (S'.cleanMult = 0 ∧ S.cleanMult = 0 ∧ S'.monomialExpSum < S.monomialExpSum) := Iff.rfl

/-- Every `InductiveStepTransition` strictly decreases `compositeInvariant scale`. -/
theorem compositeInvariant_lt_of_transition {m : ℕ} {scale : Fin m → ℕ+} {X X' : Scheme.{u}}
    {S' : ChartMarkedFactor X' m} {S : ChartMarkedFactor X m}
    (htr : InductiveStepTransition scale S' S) :
    S'.compositeInvariant scale < S.compositeInvariant scale := by
  dsimp only [ChartMarkedFactor.compositeInvariant]
  rcases htr with hclean | ⟨hc_eq, hm_eq, hslice⟩ | ⟨hc1, hc2, hmon⟩
  · exact Prod.Lex.left _ _ hclean
  · rw [hc_eq, hm_eq]
    exact Prod.Lex.right _ (Prod.Lex.right _
      ((bmInvariantLt_iff_rationalStages_lt m scale _ _).mp hslice))
  · rw [hc1, hc2]
    exact Prod.Lex.right _ (Prod.Lex.left _ _ hmon)

/-- Well-foundedness of `InductiveStepTransition` across pairs `(X, S)`. -/
theorem wellFounded_inductiveStepTransition (m : ℕ) (scale : Fin m → ℕ+) :
    WellFounded (fun (p' p : Σ X : Scheme.{u}, ChartMarkedFactor X m) ↦
      InductiveStepTransition scale p'.2 p.2) :=
  WellFounded.mono
    (InvImage.wf (fun p : Σ X : Scheme.{u}, ChartMarkedFactor X m ↦ p.2.compositeInvariant scale)
      wellFounded_lt)
    fun _ _ htr ↦ compositeInvariant_lt_of_transition htr

/-- Any step operator performing an `InductiveStepTransition` from every non-terminal state reaches
a terminal state in finitely many iterations. -/
theorem exists_iterate_terminal_of_step {m : ℕ} (scale : Fin m → ℕ+)
    (step : (Σ X : Scheme.{u}, ChartMarkedFactor X m) → (Σ X : Scheme.{u}, ChartMarkedFactor X m))
    (hstep : ∀ p, ¬ p.2.IsTerminalResolved → InductiveStepTransition scale (step p).2 p.2)
    (p₀ : Σ X : Scheme.{u}, ChartMarkedFactor X m) :
    ∃ N : ℕ, (step^[N] p₀).2.IsTerminalResolved := by
  refine WellFounded.induction (C := fun p ↦ ∃ N : ℕ, (step^[N] p).2.IsTerminalResolved)
    (wellFounded_inductiveStepTransition m scale) p₀ fun p ih ↦ ?_
  by_cases hterm : p.2.IsTerminalResolved
  · exact ⟨0, hterm⟩
  · obtain ⟨k, hk⟩ := ih (step p) (hstep p hterm)
    refine ⟨k + 1, ?_⟩
    rwa [Function.iterate_succ_apply]

end DimensionInduction

/-! ### 3. Unconditional Self-Contained Scheme-Theoretic Resolutions & Principalizations -/
section SchemeResolutions

/-- **Smooth `K`-Schemes (`0`-Step Canonical Strong and Log Resolution)**: `𝟙 X` is a strong
resolution, a `0`-step blowup tower, and an `IsLogResolution K ⊤ (𝟙 X)`. -/
theorem smooth_id_strong_and_log_resolution (K : Type u) [Field K] (X : Scheme.{u})
    [Scheme.Over X (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] :
    IsStrongResolution (𝟙 X) ∧ IsBlowupTower 0 (𝟙 X) ∧
      IsLogResolution K (⊤ : X.IdealSheafData) (𝟙 X) := by
  have _ : IsRegular X := IsRegular.of_smooth (X ↘ Spec (.of K))
  have hsr : IsStrongResolution (𝟙 X) := IsStrongResolution.of_isIso (𝟙 X)
  exact ⟨hsr, IsBlowupTower.id X, (isLogResolution_top_iff K (𝟙 X)).mpr hsr⟩

/-- **Tautological One-Blowup Principalization & Strong-Resolution Composition**: for any `I` with
dense support complement on a locally Noetherian scheme `X` and any strong resolution
`g : W ⟶ I.blowup`, `g ≫ I.blowupToBase` principalizes `I` and resolves
`((⟨I, 1⟩.markedTransform I).comap g)`. -/
theorem isPrincipalization_comp_blowupToBase_of_isStrongResolution {X W : Scheme.{u}}
    [IsLocallyNoetherian X] (I : X.IdealSheafData) (hdense : Dense (I.support.compl : Set X))
    (g : W ⟶ I.blowup) [IsStrongResolution g] :
    IsPrincipalization I (g ≫ I.blowupToBase) ∧
      (((⟨I, 1⟩ : MarkedIdeal X).markedTransform I).comap g).IsResolved := by
  have _ : IsModification I.blowupToBase := I.isModification_blowupToBase_of_isLocallyNoetherian
    hdense
  let f : W ⟶ X := g ≫ I.blowupToBase
  have _ : IsDesingularization f := inferInstance
  have hdenseW : Dense ((I.comap f).support.compl : Set W) := by
    rw [I.compl_support_comap f]
    exact (IsModification.toIsBirational (f := f)).dense_preimage hdense
  have hCartW : (I.comap f).IsEffectiveCartier := by
    rw [isEffectiveCartier_iff_nonCartierLocus_eq_empty hdenseW, Set.eq_empty_iff_forall_notMem]
    intro w hw
    rw [mem_nonCartierLocus_iff] at hw
    apply hw
    rw [show I.comap f = (I.comap I.blowupToBase).comap g from I.comap_comp g I.blowupToBase,
      Scheme.IdealSheafData.stalkIdeal_comap]
    obtain ⟨U, hgU, a, -, hUa⟩ :=
      (Scheme.IdealSheafData.isEffectiveCartier_iff _).mp I.isEffectiveCartier_comap_blowupToBase
        (g w)
    rw [(I.comap I.blowupToBase).stalkIdeal_eq_map_germ U (g w) hgU, hUa, Ideal.map_map,
      Ideal.map_span, Set.image_singleton]
    exact ⟨⟨_, rfl⟩⟩
  refine ⟨{
    toIsDesingularization := inferInstance
    isEffectiveCartier_comap := hCartW
    isIso_morphismRestrict_of_subset_regularLocus_diff_support := fun U hU ↦ ?_ }, ?_⟩
  · have hπU : IsIso (I.blowupToBase ∣_ U) := I.isIso_blowupToBase_restrict_of_disjoint_support
      (Set.disjoint_left.mpr fun _ hxU hxI ↦ (hU hxU).2 hxI)
    have _ : IsRegular (U : Scheme.{u}) :=
      (X.isRegular_opens_iff_subset_regularLocus U).mpr (hU.trans Set.inter_subset_left)
    have hregPre : IsRegular (I.blowupToBase ⁻¹ᵁ U : Scheme.{u}) :=
      IsRegular.of_isOpenImmersion (I.blowupToBase ∣_ U)
    have hpre_sub : ((I.blowupToBase ⁻¹ᵁ U : I.blowup.Opens) : Set I.blowup) ⊆
        I.blowup.regularLocus := fun y hy ↦ by
      let y' : (I.blowupToBase ⁻¹ᵁ U : Scheme.{u}) := ⟨y, hy⟩
      have hyB := (isRegularLocalRing_stalk_iff_of_isOpenImmersion (I.blowupToBase ⁻¹ᵁ U).ι y').mpr
        (hregPre.isRegularLocalRing_stalk y')
      rw [Scheme.Opens.ι_apply] at hyB
      exact Scheme.mem_regularLocus.mpr hyB
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' (IsStrongResolution.isIso_morphismRestrict_of_subset_regularLocus _
      hpre_sub) hπU
  · rw [MarkedIdeal.markedTransform_one_self, MarkedIdeal.comap_def,
      Scheme.IdealSheafData.comap_top]
    exact MarkedIdeal.isResolved_top_one W

/-- Blowup-tower upgrade of `isPrincipalization_comp_blowupToBase_of_isStrongResolution`. -/
theorem isBlowupTower_and_isPrincipalization_comp_blowupToBase {X W : Scheme.{u}}
    [IsLocallyNoetherian X] (I : X.IdealSheafData) (hdense : Dense (I.support.compl : Set X))
    {k : ℕ} (g : W ⟶ I.blowup) [IsStrongResolution g] (hg : IsBlowupTower k g) :
    IsBlowupTower (k + 1) (g ≫ I.blowupToBase) ∧
      IsPrincipalization I (g ≫ I.blowupToBase) ∧
      (((⟨I, 1⟩ : MarkedIdeal X).markedTransform I).comap g).IsResolved := by
  have _ : IsModification I.blowupToBase :=
    I.isModification_blowupToBase_of_isLocallyNoetherian hdense
  have hpr := isPrincipalization_comp_blowupToBase_of_isStrongResolution I hdense g
  exact ⟨.succ I g hg, hpr.1, hpr.2⟩

/-- **Regular Curves (`dim ≤ 1`)**: every ideal sheaf `J` with dense support complement on a
regular scheme `Y` of Krull dimension `≤ 1` is already an effective Cartier divisor. -/
theorem isEffectiveCartier_of_isRegular_dim_le_one {Y : Scheme.{u}} [IsRegular Y]
    (hdim : topologicalKrullDim Y ≤ 1) {J : Y.IdealSheafData}
    (hJ : Dense (J.support.compl : Set Y)) : J.IsEffectiveCartier := by
  rw [isEffectiveCartier_iff_nonCartierLocus_eq_empty hJ, Set.eq_empty_iff_forall_notMem]
  intro y hy
  rw [mem_nonCartierLocus_iff] at hy
  have _ : IsRegularLocalRing (Y.presheaf.stalk y) := ‹IsRegular Y›.isRegularLocalRing_stalk y
  have hdim_y : ringKrullDim (Y.presheaf.stalk y) ≤ 1 := by
    rw [ringKrullDim_stalk_eq_coheight]
    exact (TauCeti.coheight_le_topologicalKrullDim y).trans hdim
  have _ := TauCeti.IsRegularLocalRing.valuationRing_of_ringKrullDim_le_one hdim_y
  exact hy (IsPrincipalIdealRing.principal (J.stalkIdeal y))

/-- **Unconditional Curve Desingularization & Principalization (`dim ≤ 1`)** on integral Nagata
curves via normalization. -/
theorem isPrincipalization_fromNormalization_of_isNagataScheme (X : Scheme.{u}) [IsIntegral X]
    [IsNagataScheme X] (hdim : topologicalKrullDim X ≤ 1) (I : X.IdealSheafData)
    (hI : Dense (I.support.compl : Set X)) :
    IsStrongResolution X.fromNormalization ∧ IsFinite X.fromNormalization ∧
      IsPrincipalization I X.fromNormalization := by
  have hsr : IsStrongResolution X.fromNormalization :=
    IsNagataScheme.isStrongResolution_fromNormalization X hdim
  have hdimN : topologicalKrullDim X.normalization ≤ 1 := by
    rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
    refine iSup_le fun z ↦ ?_
    obtain ⟨_, ⟨U, hU, rfl⟩, hfzU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (X.fromNormalization z)) isOpen_univ
    let V : X.normalization.Opens := X.fromNormalization ⁻¹ᵁ U
    have hV : IsAffineOpen V := hU.preimage X.fromNormalization
    let _ : Algebra Γ(X, U) Γ(X.normalization, V) := (X.fromNormalization.app U).hom.toAlgebra
    have : Algebra.IsIntegral Γ(X, U) Γ(X.normalization, V) :=
      ⟨X.fromNormalization.isIntegral_app U hU⟩
    let zV : (V : Scheme.{u}) := ⟨z, hfzU⟩
    have hc : Order.coheight (V.ι zV) = Order.coheight zV := coheight_eq_of_isOpenImmersion V.ι
    rw [Scheme.Opens.ι_apply] at hc
    have h1 : (Order.coheight z : WithBot ℕ∞) ≤ topologicalKrullDim (V : Scheme.{u}) :=
      hc ▸ TauCeti.coheight_le_topologicalKrullDim zV
    have h2 : topologicalKrullDim (V : Scheme.{u}) = ringKrullDim Γ(X.normalization, V) :=
      hV.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.trans
        (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)
    have h3 : ringKrullDim Γ(X, U) = topologicalKrullDim (U : Scheme.{u}) :=
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).symm.trans
        hU.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.symm
    exact h1.trans (h2.le.trans (TauCeti.ringKrullDim_le_of_isIntegral.trans
      (h3.le.trans ((Scheme.Opens.ι U).isOpenEmbedding.isInducing.topologicalKrullDim_le.trans
        hdim))))
  have hCartN : (I.comap X.fromNormalization).IsEffectiveCartier :=
    isEffectiveCartier_of_isRegular_dim_le_one hdimN (by
      rw [I.compl_support_comap X.fromNormalization]
      exact (IsModification.toIsBirational (f := X.fromNormalization)).dense_preimage hI)
  have _ : IsPrincipalization (I.comap X.fromNormalization) (𝟙 X.normalization) :=
    { toIsDesingularization := IsDesingularization.of_isIso (𝟙 X.normalization)
      isEffectiveCartier_comap := by rwa [Scheme.IdealSheafData.comap_id]
      isIso_morphismRestrict_of_subset_regularLocus_diff_support := fun _ _ ↦ inferInstance }
  have hpr :=
    IsPrincipalization.comp_of_isStrongResolution I X.fromNormalization (𝟙 X.normalization)
  rw [Category.id_comp] at hpr
  exact ⟨hsr, inferInstance, hpr⟩

/-- **Unified Zariski Surface Point-Blowup Principalization (`dim ≤ 2`)**: closed-point blowups
produce a projective `k`-step blowup-tower principalization with RNC exceptional locus. -/
theorem exists_surface_blowupTower_isPrincipalization {Y : Scheme.{u}} [IsRegular Y]
    [IsNoetherian Y] (hdim : topologicalKrullDim Y ≤ 2) (I : Y.IdealSheafData)
    (hI : Dense (I.support.compl : Set Y)) :
    ∃ (k : ℕ) (Z : Scheme.{u}) (h : Z ⟶ Y),
      IsPrincipalization I h ∧ IsPointBlowupTower k h ∧ IsBlowupTower k h ∧ IsProjective h ∧
        ∃ E : Z.IdealSheafData, E.IsRegularNormalCrossings ∧
          (E.support : Set Z) = h.exceptionalLocus := by
  obtain ⟨k, Z, h, hpbt, hcart, hiso⟩ := exists_pointBlowupTower_principalization hdim I hI
  have hpr : IsPrincipalization I h :=
    { toIsDesingularization :=
        { toIsModification := hpbt.isModification
          isRegular_source := (hpbt.isRegular_and_dim hdim).1 }
      isEffectiveCartier_comap := hcart
      isIso_morphismRestrict_of_subset_regularLocus_diff_support := fun U hU ↦ hiso U ((by
        rw [I.comap_eq_top_iff, eq_top_iff]
        exact fun u _ ↦ (hU u.2).2 : I.comap U.ι = ⊤) ▸
          Scheme.IdealSheafData.isEffectiveCartier_top U) }
  exact ⟨k, Z, h, hpr, hpbt, hpbt.isBlowupTower, hpbt.isProjective_of_isNoetherian,
    hpbt.exists_isRegularNormalCrossings_exceptional hdim⟩

/-- Composing a `k₁`-step blowup-tower strong resolution `f : Y ⟶ X` into a Noetherian surface `Y`
with Zariski point-blowup principalization produces a `(k₂ + k₁)`-step blowup-tower
principalization of `I` on `X`. -/
theorem exists_blowupTower_isPrincipalization_of_strongResolution_surface {X Y : Scheme.{u}}
    {k₁ : ℕ} (f : Y ⟶ X) [IsStrongResolution f] [IsNoetherian Y]
    (hf : IsBlowupTower k₁ f) (hdimY : topologicalKrullDim Y ≤ 2)
    (I : X.IdealSheafData) (hI : Dense (I.support.compl : Set X)) :
    ∃ (k₂ : ℕ) (Z : Scheme.{u}) (g : Z ⟶ Y),
      IsPrincipalization I (g ≫ f) ∧ IsBlowupTower (k₂ + k₁) (g ≫ f) := by
  have hIY : Dense ((I.comap f).support.compl : Set Y) := by
    rw [I.compl_support_comap f]
    exact (IsModification.toIsBirational (f := f)).dense_preimage hI
  obtain ⟨k₂, Z, g, _, _, hbt_g, _, _⟩ :=
    exists_surface_blowupTower_isPrincipalization hdimY (I.comap f) hIY
  exact ⟨k₂, Z, g, IsPrincipalization.comp_of_isStrongResolution I f g, hbt_g.comp hf⟩

/-- Over any DVR `(R, (π))`, every `A_{m - 1}` double point `Spec (.of (NodeAlgebra R (π ^ m)))`
has an `⌊m / 2⌋`-step blowup-tower strong resolution principalizing `⊤` and resolving `(⊤, 1)`.
-/
theorem exists_nodeAlgebra_blowupTower_principalization_top {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {π : R} (hπ : Irreducible π) (m : ℕ) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ Spec (.of (TauCeti.NodeAlgebra R (π ^ m)))),
      IsStrongResolution f ∧ IsBlowupTower (m / 2) f ∧ IsPrincipalization ⊤ f ∧
        ((⟨⊤, 1⟩ : MarkedIdeal (Spec (.of (TauCeti.NodeAlgebra R (π ^ m))))).comap f).IsResolved :=
  by
  obtain ⟨Y, f, hsr, hbt⟩ := exists_blowupTower_strongResolution_nodeAlgebra_pow hπ m
  refine ⟨Y, f, hsr, hbt, inferInstance, ?_⟩
  rw [MarkedIdeal.comap_def, Scheme.IdealSheafData.comap_top]
  exact MarkedIdeal.isResolved_top_one Y

end SchemeResolutions

/-! ### 4. Unbounded-Denominator Sharpness Counterexample in `ℚ≥0` -/
section SharpnessCounterexample

/-- Harmonic sequence `q_m = 1 / (m + 1) ∈ ℚ≥0`, witnessing unbounded-denominator non-termination.
-/
@[expose] def harmonicNNRatSeq (m : ℕ) : ℚ≥0 := 1 / ((m : ℚ≥0) + 1)

/-- Every step `m ↦ m + 1` strictly decreases `harmonicNNRatSeq`. -/
theorem harmonicNNRatSeq_succ_lt (m : ℕ) : harmonicNNRatSeq (m + 1) < harmonicNNRatSeq m := by
  dsimp only [harmonicNNRatSeq]
  have hpos : (0 : ℚ≥0) < (m : ℚ≥0) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) zero_lt_one
  have hlt : (m : ℚ≥0) + 1 < ((m + 1 : ℕ) : ℚ≥0) + 1 := by
    rw [Nat.cast_add, Nat.cast_one]
    exact lt_add_of_pos_right _ zero_lt_one
  exact one_div_lt_one_div_of_lt hpos hlt

/-- `harmonicNNRatSeq` is strictly antitone on `ℕ`. -/
theorem harmonicNNRatSeq_strictAnti : StrictAnti harmonicNNRatSeq :=
  strictAnti_nat_of_succ_lt harmonicNNRatSeq_succ_lt

/-- **Failure of Well-Foundedness for `ℚ≥0`**: `(· < ·)` on `ℚ≥0` is not well-founded. -/
theorem not_wellFounded_lt_nnrat : ¬ WellFounded ((· < ·) : ℚ≥0 → ℚ≥0 → Prop) := fun hwf ↦
  let ⟨m, hm⟩ := @WellFounded.not_rel_apply_succ ℚ≥0 (· < ·) hwf harmonicNNRatSeq
  hm (harmonicNNRatSeq_succ_lt m)

/-- **Failure of Well-Foundedness for `ℚ≥0 ×ₗ ℕ`** with unbounded denominators. -/
theorem not_wellFounded_lt_nnrat_lex_nat :
    ¬ WellFounded ((· < ·) : (ℚ≥0 ×ₗ ℕ) → (ℚ≥0 ×ₗ ℕ) → Prop) := fun hwf ↦
  let ⟨m, hm⟩ := @WellFounded.not_rel_apply_succ (ℚ≥0 ×ₗ ℕ) (· < ·) hwf
    (fun m ↦ toLex (harmonicNNRatSeq m, 0))
  hm (Prod.Lex.left 0 0 (harmonicNNRatSeq_succ_lt m))

/-- For every denominator bound `d : ℕ+`, `q_d = 1 / (d + 1)` does not lie in `BoundedDenomRat d`.
-/
theorem harmonicNNRatSeq_notMem_boundedDenomRat_self (d : ℕ+) :
    harmonicNNRatSeq (d : ℕ) ∉ BoundedDenomRat d := by
  rintro ⟨m, hm⟩
  dsimp only [harmonicNNRatSeq] at hm
  have hd1 : ((d : ℚ≥0) + 1) ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _)
    zero_lt_one)
  have hd0 : (d : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr d.ne_zero
  have heq_q : (m : ℚ≥0) * ((d : ℚ≥0) + 1) = (d : ℚ≥0) :=
    (div_eq_div_iff hd0 hd1).mp hm |>.trans (one_mul (d : ℚ≥0))
  have heq_nat : m * ((d : ℕ) + 1) = (d : ℕ) := by exact_mod_cast heq_q
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [zero_mul] at heq_nat
    exact d.ne_zero heq_nat.symm
  · have hge : (d : ℕ) + 1 ≤ m * ((d : ℕ) + 1) := Nat.le_mul_of_pos_left _ hm_pos
    omega

/-- The harmonic sequence `(q_m)_{m ∈ ℕ}` is never contained in `BoundedDenomRat d`. -/
theorem not_forall_harmonicNNRatSeq_mem_boundedDenomRat (d : ℕ+) :
    ¬ ∀ m : ℕ, harmonicNNRatSeq m ∈ BoundedDenomRat d :=
  fun hall ↦ harmonicNNRatSeq_notMem_boundedDenomRat_self d (hall (d : ℕ))

end SharpnessCounterexample

/-! ### 5. Concrete Witnesses in Dimensions `1, 2, 3` and Scheme-Theoretic Resolutions -/
section ConcreteWitnesses

/-- Stage pair `(2, 0)` at the origin of the plane cusp prior to blowup. -/
@[expose] def bmStageCuspOrigin : BMStagePair := ⟨2, 0⟩
/-- Stage pair `(1, 1)` after blowing up the origin once. -/
@[expose] def bmStageCuspBlowup1 : BMStagePair := ⟨1, 1⟩
/-- Stage pair `(1, 2)` prior to a divisor-separation blowup at fixed clean order. -/
@[expose] def bmStageMonomialBefore : BMStagePair := ⟨1, 2⟩
/-- Stage pair `(1, 1)` after dropping one old exceptional divisor at fixed clean order. -/
@[expose] def bmStageMonomialAfter : BMStagePair := ⟨1, 1⟩

/-- Concrete positive witnesses for `BMStagePair` strict comparisons under both drop regimes. -/
theorem bmStage_witness_lt :
    bmStageCuspBlowup1.toLexRatProd 1 < bmStageCuspOrigin.toLexRatProd 1 ∧
      bmStageMonomialAfter.toLexRatProd 2 < bmStageMonomialBefore.toLexRatProd 2 := by
  rw [toLexRatProd_lt_iff, toLexRatProd_lt_iff]
  exact ⟨Prod.Lex.left _ _ (by decide), Prod.Lex.right _ (by decide)⟩

/-- Positive witness `(3 : ℚ≥0) / 2 ∈ BoundedDenomRat 2`. -/
theorem threeHalves_mem_boundedDenomRat_two : (3 : ℚ≥0) / 2 ∈ BoundedDenomRat 2 := ⟨3, rfl⟩
/-- Negative witness `(1 : ℚ≥0) / 3 ∉ BoundedDenomRat 2`. -/
theorem oneThird_notMem_boundedDenomRat_two : (1 : ℚ≥0) / 3 ∉ BoundedDenomRat 2 :=
  (show (1 : ℚ≥0) / 3 = harmonicNNRatSeq 2 by dsimp only [harmonicNNRatSeq]; norm_num) ▸
    harmonicNNRatSeq_notMem_boundedDenomRat_self 2
/-- Factorial refinement witness `(1 : ℚ≥0) / 3 ∈ BoundedDenomRat 6` (`3! = 6`). -/
theorem oneThird_mem_boundedDenomRat_six : (1 : ℚ≥0) / 3 ∈ BoundedDenomRat 6 := ⟨2, by norm_num⟩

/-- Dimension-`1` `BMInvariant` before blowing up `𝔪_p^3`. -/
@[expose] def bmInvDim1Before : BMInvariant 1 := ![⟨3, 0⟩]
/-- Dimension-`1` `BMInvariant` after blowing up `𝔪_p^3`. -/
@[expose] def bmInvDim1After : BMInvariant 1 := ![⟨0, 0⟩]
/-- Strict `BMInvariantLt` drop in dimension `1`. -/
theorem bmInvDim1_lt : BMInvariantLt 1 ![1] bmInvDim1After bmInvDim1Before :=
  bmInvariantLt_of_scaledOrder_lt 0 (fun i hi ↦ absurd hi (Nat.not_lt_zero i.1))
    (by rw [scaledOrder_lt_iff]; decide)

/-- Initial `2`-dimensional invariant `(1, 0; 3/2, 0)` of `y^2 - x^3 = 0` under scale `![1, 2]`. -/
@[expose] def bmInvCusp0 : BMInvariant 2 := ![⟨1, 0⟩, ⟨3, 0⟩]
/-- First blowup state `(1, 0; 1, 1)` of `y^2 - x^3 = 0`. -/
@[expose] def bmInvCusp1 : BMInvariant 2 := ![⟨1, 0⟩, ⟨2, 1⟩]
/-- Second blowup state `(1, 0; 1, 0)` of `y^2 - x^3 = 0` (`s_2` drops `1 ↦ 0`). -/
@[expose] def bmInvCusp2 : BMInvariant 2 := ![⟨1, 0⟩, ⟨2, 0⟩]
/-- Third blowup normal-crossings state `(1, 0; 0, 0)` of `y^2 - x^3 = 0`. -/
@[expose] def bmInvCusp3 : BMInvariant 2 := ![⟨1, 0⟩, ⟨0, 0⟩]

/-- **Four-State Plane Cusp Trajectory (`dim = 2`)**: `bmInvCusp3 < bmInvCusp2 < bmInvCusp1 <
bmInvCusp0`. -/
theorem bmInvCusp_chain :
    BMInvariantLt 2 ![1, 2] bmInvCusp3 bmInvCusp2 ∧
      BMInvariantLt 2 ![1, 2] bmInvCusp2 bmInvCusp1 ∧
      BMInvariantLt 2 ![1, 2] bmInvCusp1 bmInvCusp0 :=
  have hp0 {a b : BMInvariant 2} (h0 : a 0 = b 0) : ∀ i : Fin 2, i < 1 → a i = b i :=
    fun i hi ↦ (show i = (0 : Fin 2) from Fin.ext (Nat.lt_one_iff.mp hi)) ▸ h0
  ⟨bmInvariantLt_of_scaledOrder_lt 1 (hp0 rfl) (by rw [scaledOrder_lt_iff]; decide),
    bmInvariantLt_of_oldExceptionalCount_lt 1 (hp0 rfl) rfl (by decide),
    bmInvariantLt_of_scaledOrder_lt 1 (hp0 rfl) (by rw [scaledOrder_lt_iff]; decide)⟩

/-- Prefix-dependent factorial denominator family `(1, ((inv_0.cleanNum + 1))!)` in dimension `2`.
-/
@[expose] def bmDynamicScaleDim2 : ∀ r : Fin 2, BMInvariant r.val → ℕ+
  | ⟨0, _⟩, _ => 1
  | ⟨1, _⟩, pref => ⟨Nat.factorial ((pref ⟨0, Nat.zero_lt_one⟩).cleanNum + 1),
      Nat.factorial_pos _⟩

/-- Concrete `BMDynamicInvariantLt` drop in dimension `1`. -/
theorem bmDynamicInvDim1_lt :
    BMDynamicInvariantLt 1 (fun _ _ ↦ 1) bmInvDim1After bmInvDim1Before :=
  (bmDynamicInvariantLt_iff_toLex_lt 1 (fun _ _ ↦ 1) bmInvDim1After bmInvDim1Before).mpr
    ((bmInvariantLt_iff_toLex_lt 1 ![1] bmInvDim1After bmInvDim1Before).mp bmInvDim1_lt)
/-- Concrete prefix-dependent `BMDynamicInvariantLt` drop on the plane cusp (`2! = 2`). -/
theorem bmDynamicInvCusp_step1 :
    BMDynamicInvariantLt 2 bmDynamicScaleDim2 bmInvCusp1 bmInvCusp0 :=
  (bmDynamicInvariantLt_iff_toLex_lt 2 bmDynamicScaleDim2 bmInvCusp1 bmInvCusp0).mpr
    ((bmInvariantLt_iff_toLex_lt 2 ![1, 2] bmInvCusp1 bmInvCusp0).mp bmInvCusp_chain.2.2)
/-- Prefix-dependent rational denominator family `(1, (q_0.1.num + 1)!)` in dimension `2`. -/
@[expose] def bmDynamicRatScaleDim2 : ∀ r : Fin 2, (Fin r.val → ℚ≥0 ×ₗ ℕ) → ℕ+
  | ⟨0, _⟩, _ => 1
  | ⟨1, _⟩, pref => ⟨Nat.factorial ((ofLex (pref ⟨0, Nat.zero_lt_one⟩)).1.num + 1),
      Nat.factorial_pos _⟩
/-- Initial rational tuple `((1 : ℚ≥0), 0; 3/2, 0)` in `BMDynamicRatStages 2 bmDynamicRatScaleDim2`.
-/
@[expose] def bmDynamicRatCusp0 : BMDynamicRatStages 2 bmDynamicRatScaleDim2 :=
  ⟨![toLex ((1 : ℚ≥0), 0), toLex ((3 : ℚ≥0) / 2, 0)], fun r ↦ by
    fin_cases r
    · exact ⟨1, by simp [bmDynamicRatScaleDim2]⟩
    · exact ⟨3, by simp [bmDynamicRatScaleDim2, ratTruncatePrefix]⟩⟩
/-- Reduced rational tuple `((1 : ℚ≥0), 0; 1, 1)` in `BMDynamicRatStages 2 bmDynamicRatScaleDim2`.
-/
@[expose] def bmDynamicRatCusp1 : BMDynamicRatStages 2 bmDynamicRatScaleDim2 :=
  ⟨![toLex ((1 : ℚ≥0), 0), toLex ((1 : ℚ≥0), 1)], fun r ↦ by
    fin_cases r
    · exact ⟨1, by simp [bmDynamicRatScaleDim2]⟩
    · exact ⟨2, by simp [bmDynamicRatScaleDim2, ratTruncatePrefix]⟩⟩
/-- Genuine rational-tuple lexicographic drop `bmDynamicRatCusp1 < bmDynamicRatCusp0` inside
`BMDynamicRatStages 2 bmDynamicRatScaleDim2`. -/
theorem bmDynamicRatCusp_lt : bmDynamicRatCusp1 < bmDynamicRatCusp0 := by
  rw [bmDynamicRatStages_lt_iff]
  refine ⟨⟨1, by decide⟩, fun i hi ↦ ?_, ?_⟩
  · fin_cases i; exacts [rfl, absurd hi (lt_irrefl _)]
  · exact Prod.Lex.left _ _ (by norm_num)

/-- Initial `3`-dimensional invariant under factorial scale `![1, 2, 6]`. -/
@[expose] def bmInvDim3Step0 : BMInvariant 3 := ![⟨1, 0⟩, ⟨2, 0⟩, ⟨9, 0⟩]
/-- Intermediate `3`-dimensional state dropping stage `2` (`9/6 ↦ 6/6`, `s_2 : 0 ↦ 1`). -/
@[expose] def bmInvDim3Step1 : BMInvariant 3 := ![⟨1, 0⟩, ⟨2, 0⟩, ⟨6, 1⟩]
/-- Subsequent `3`-dimensional state dropping stage `1` while stage `2` resets to `(20/6, 5)`. -/
@[expose] def bmInvDim3Step2 : BMInvariant 3 := ![⟨1, 0⟩, ⟨1, 2⟩, ⟨20, 5⟩]
/-- **Three-Dimensional Factorial-Denominator Trajectory (`dim = 3`)**. -/
theorem bmInvDim3_chain :
    BMInvariantLt 3 ![1, 2, 6] bmInvDim3Step2 bmInvDim3Step1 ∧
      BMInvariantLt 3 ![1, 2, 6] bmInvDim3Step1 bmInvDim3Step0 := by
  refine ⟨bmInvariantLt_of_scaledOrder_lt 1 (fun i hi ↦ ?_) (by rw [scaledOrder_lt_iff]; decide),
    bmInvariantLt_of_scaledOrder_lt 2 (fun i hi ↦ ?_) (by rw [scaledOrder_lt_iff]; decide)⟩
  · fin_cases i <;> first | rfl | exact absurd hi (by decide)
  · fin_cases i <;> first | rfl | exact absurd hi (by decide)

/-- Concrete companion marked ideal on `Spec (.of ℤ)` for `I_clean = (4)` (`b = 2`), `M_mon = (2)`
(`d = 1`). -/
noncomputable def companionSpecIntMarked : MarkedIdeal (Spec (.of ℤ)) :=
  companionMarkedIdeal (Scheme.IdealSheafData.specIntPrincipalIdealSheaf 4)
    (Scheme.IdealSheafData.specIntPrincipalIdealSheaf 2) 2 1

/-- `(2) ∈ Spec (.of ℤ)` lies in the singular locus of `companionSpecIntMarked`. -/
theorem mem_singularLocus_companionSpecIntMarked :
    specIntPrimeTwo ∈ companionSpecIntMarked.singularLocus := by
  refine inter_singularLocus_subset_companionMarkedIdeal _ _ 2 1
    ⟨MarkedIdeal.mem_singularLocus_specInt_four_two, ?_⟩
  rw [MarkedIdeal.mem_singularLocus_iff]
  change (1 : ℕ∞) ≤ (Scheme.IdealSheafData.specIntPrincipalIdealSheaf 2).orderAt specIntPrimeTwo
  have hkeq : Scheme.IdealSheafData.specIntPrincipalIdealSheaf 2 =
      Scheme.IdealSheafData.ofIdealTop
        ((Ideal.span {(2 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom) := by
    have hk : (Scheme.ΓSpecIso (.of ℤ)).inv.hom ((2 : ℤ) : CommRingCat.of ℤ) =
        ((2 : ℤ) : Γ(Spec (.of ℤ), ⊤)) := map_intCast (Scheme.ΓSpecIso (.of ℤ)).inv.hom 2
    rw [Scheme.IdealSheafData.specIntPrincipalIdealSheaf_def, Ideal.map_span,
      Set.image_singleton, hk]
  rw [hkeq, Scheme.IdealSheafData.orderAt_ofIdealTop_map_ΓSpecIso_inv (R := .of ℤ)
    (Ideal.span {(2 : ℤ)}) specIntPrimeTwo]
  exact (Ideal.one_le_orderAt_iff (Ideal.span {(2 : ℤ)}) specIntPrimeTwo).mpr le_rfl

/-- Concrete companion marked ideal on `𝔸²_ℚ` combining `(Y^2 - X^3)` (`b = 1`) and `(X)` (`d = 1`).
-/
noncomputable def companionAffinePlaneMarked :
    MarkedIdeal (Spec (.of (MvPolynomial (Fin 2) ℚ))) :=
  companionMarkedIdeal
    (affinePlanePrincipalIdealSheafRat (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3))
    (affinePlanePrincipalIdealSheafRat (MvPolynomial.X 0)) 1 1

/-- `companionAffinePlaneMarked` on `𝔸²_ℚ` is not resolved. -/
theorem not_isResolved_companionAffinePlaneMarked :
    ¬ companionAffinePlaneMarked.IsResolved := by
  intro hres
  have heq : companionAffinePlaneMarked.ideal = ⊤ :=
    (isResolved_one_iff_eq_top _).mp (by
      have h1 : companionAffinePlaneMarked = ⟨companionAffinePlaneMarked.ideal, 1⟩ :=
        MarkedIdeal.ext rfl (by simp [companionAffinePlaneMarked])
      exact h1 ▸ hres)
  let e := (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℚ))).symm.commRingCatIsoToRingEquiv
  have htop_ideal := congrArg (fun I : (Spec (.of (MvPolynomial (Fin 2) ℚ))).IdealSheafData ↦
    I.ideal ⟨⊤, isAffineOpen_top (Spec (.of (MvPolynomial (Fin 2) ℚ)))⟩) heq
  simp only [companionAffinePlaneMarked, companionMarkedIdeal_ideal, pow_one,
    Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, ideal_top_affinePlanePrincipalIdealSheafRat,
    Scheme.IdealSheafData.ideal_top, Pi.top_apply] at htop_ideal
  have he : (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℚ))).inv.hom = e.toRingHom := rfl
  rw [he] at htop_ideal
  have hmem1 : e 1 ∈ ((Ideal.span {MvPolynomial.X (R := ℚ) 1 ^ 2 - MvPolynomial.X 0 ^ 3} ⊔
      Ideal.span {MvPolynomial.X 0}).map e.toRingHom) := by
    rw [Ideal.map_sup, htop_ideal]
    exact Submodule.mem_top
  obtain ⟨p, hp, hp1⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hmem1
  rw [e.injective hp1] at hp
  have hker : Ideal.span {MvPolynomial.X (R := ℚ) 1 ^ 2 - MvPolynomial.X 0 ^ 3} ⊔
      Ideal.span {MvPolynomial.X 0} ≤
      RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin 2) ℚ →+* ℚ) := by
    refine sup_le ?_ ?_ <;> (rw [Ideal.span_singleton_le_iff_mem]; change _ = 0; simp)
  have h01 : MvPolynomial.constantCoeff (1 : MvPolynomial (Fin 2) ℚ) = 0 := hker hp
  simp at h01

/-- Initial concrete `ChartMarkedFactor` on `𝔸²_ℚ` for the cuspidal cubic (`cleanMult = 2`). -/
noncomputable def chartFactorCusp0 :
    ChartMarkedFactor (Spec (.of (MvPolynomial (Fin 2) ℚ))) 1 :=
  ⟨2, 2, 0, affinePlanePrincipalIdealSheafRat (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3),
    ⊤, ![⟨3, 0⟩]⟩
/-- Post-blowup slice-reduced `ChartMarkedFactor` on `𝔸²_ℚ` (`sliceInv` drops `3/2 ↦ 1`). -/
noncomputable def chartFactorCusp1 :
    ChartMarkedFactor (Spec (.of (MvPolynomial (Fin 2) ℚ))) 1 :=
  ⟨2, 2, 0, affinePlanePrincipalIdealSheafRat (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3),
    affinePlanePrincipalIdealSheafRat (MvPolynomial.X 0), ![⟨2, 1⟩]⟩
/-- Pre-monomial-blowup `ChartMarkedFactor` on `Spec (.of ℤ)` (`cleanMult = 0, monomialExpSum = 3`).
-/
noncomputable def chartFactorMonomial0 : ChartMarkedFactor (Spec (.of ℤ)) 1 :=
  ⟨2, 0, 3, ⊤, Scheme.IdealSheafData.specIntPrincipalIdealSheaf 8, ![⟨0, 0⟩]⟩
/-- Terminal resolved `ChartMarkedFactor` on `Spec (.of ℤ)` (`cleanMult = 0`, `monomialExpSum = 1`).
-/
noncomputable def chartFactorMonomial1 : ChartMarkedFactor (Spec (.of ℤ)) 1 :=
  ⟨2, 0, 1, ⊤, Scheme.IdealSheafData.specIntPrincipalIdealSheaf 2, ![⟨0, 0⟩]⟩
/-- Terminal resolved `ChartMarkedFactor` on `𝔸²_ℚ` after cusp clean-factor elimination. -/
noncomputable def chartFactorCuspResolved :
    ChartMarkedFactor (Spec (.of (MvPolynomial (Fin 2) ℚ))) 1 :=
  ⟨2, 0, 1, ⊤, affinePlanePrincipalIdealSheafRat (MvPolynomial.X 0), ![⟨0, 0⟩]⟩

/-- `chartFactorMonomial1` satisfies `ChartMarkedFactor.IsTerminalResolved` on `Spec (.of ℤ)`. -/
theorem isTerminalResolved_chartFactorMonomial1 :
    ChartMarkedFactor.IsTerminalResolved chartFactorMonomial1 := ⟨rfl, by decide⟩

/-- `chartFactorCuspResolved` satisfies `ChartMarkedFactor.IsTerminalResolved` on `𝔸²_ℚ`. -/
theorem isTerminalResolved_chartFactorCuspResolved :
    ChartMarkedFactor.IsTerminalResolved chartFactorCuspResolved := ⟨rfl, by decide⟩

/-- Concrete companion-slice and monomial transitions strictly decreasing `compositeInvariant` and
reaching a terminally resolved factor. -/
theorem chartFactor_witness_transitions :
    InductiveStepTransition ![2] chartFactorCusp1 chartFactorCusp0 ∧
      chartFactorCusp1.compositeInvariant ![2] < chartFactorCusp0.compositeInvariant ![2] ∧
      InductiveStepTransition ![2] chartFactorMonomial1 chartFactorMonomial0 ∧
      chartFactorMonomial1.IsTerminalResolved ∧ ¬ chartFactorMonomial0.IsTerminalResolved := by
  have htr1 : InductiveStepTransition ![2] chartFactorCusp1 chartFactorCusp0 :=
    Or.inr (Or.inl ⟨rfl, rfl, bmInvariantLt_of_scaledOrder_lt 0
      (fun i hi ↦ absurd hi (Nat.not_lt_zero i.1)) (by rw [scaledOrder_lt_iff]; decide)⟩)
  have htr2 : InductiveStepTransition ![2] chartFactorMonomial1 chartFactorMonomial0 :=
    Or.inr (Or.inr ⟨rfl, rfl, by decide⟩)
  refine ⟨htr1, compositeInvariant_lt_of_transition htr1, htr2, ⟨rfl, by decide⟩, fun h ↦ ?_⟩
  rw [ChartMarkedFactor.isTerminalResolved_iff] at h
  exact absurd h.2 (by decide)

/-- Smooth `0`-dimensional witness: `𝟙 (Spec (.of ℚ))` is a strong and log resolution of `⊤`. -/
theorem smooth_specRat_logResolution_top :
    IsStrongResolution (𝟙 (Spec (.of ℚ))) ∧ IsBlowupTower 0 (𝟙 (Spec (.of ℚ))) ∧
      IsLogResolution ℚ (⊤ : (Spec (.of ℚ)).IdealSheafData) (𝟙 (Spec (.of ℚ))) := by
  have _ : Smooth (Spec (.of ℚ) ↘ Spec (.of ℚ)) := by
    rw [specOverSpec_over]
    change Smooth (Spec.map (𝟙 (CommRingCat.of ℚ)))
    rw [Spec.map_id]
    infer_instance
  exact smooth_id_strong_and_log_resolution ℚ (Spec (.of ℚ))

/-- Smooth `2`-dimensional witness: `𝟙 𝔸²_ℚ` is a strong and log resolution of `⊤` over `ℚ`. -/
theorem smooth_affinePlaneRat_logResolution_top :
    IsStrongResolution (𝟙 (Spec (.of (MvPolynomial (Fin 2) ℚ)))) ∧
      IsBlowupTower 0 (𝟙 (Spec (.of (MvPolynomial (Fin 2) ℚ)))) ∧
      IsLogResolution ℚ (⊤ : (Spec (.of (MvPolynomial (Fin 2) ℚ))).IdealSheafData)
        (𝟙 (Spec (.of (MvPolynomial (Fin 2) ℚ)))) := by
  have _ : Smooth (Spec (.of (MvPolynomial (Fin 2) ℚ)) ↘ Spec (.of ℚ)) :=
    isNormalCrossings_coordCross_affinePlaneRat.smooth_over
  exact smooth_id_strong_and_log_resolution ℚ (Spec (.of (MvPolynomial (Fin 2) ℚ)))

/-- Singular curve principalization witness on `Spec (.of cuspidalSubalgebraRat)`. -/
theorem cuspidalCurveRat_principalization_top :
    ¬ IsRegular (Spec (.of cuspidalSubalgebraRat)) ∧
      IsStrongResolution (Spec (.of cuspidalSubalgebraRat)).fromNormalization ∧
      IsPrincipalization ⊤ (Spec (.of cuspidalSubalgebraRat)).fromNormalization ∧
      ¬ IsIso (Spec (.of cuspidalSubalgebraRat)).fromNormalization := by
  have _ : IsNagataScheme (Spec (.of cuspidalSubalgebraRat)) :=
    isNagataScheme_spec_cuspidalSubalgebraRat
  have h := isPrincipalization_fromNormalization_of_isNagataScheme
    (Spec (.of cuspidalSubalgebraRat)) topologicalKrullDim_spec_cuspidalSubalgebraRat_eq_one.le ⊤
    (by rw [Closeds.coe_compl, Scheme.IdealSheafData.support_top, Closeds.coe_bot, Set.compl_empty]
        exact dense_univ)
  exact ⟨not_isRegular_spec_cuspidalSubalgebraRat, h.1, h.2.2,
    Scheme.not_isIso_fromNormalization_spec_cuspidalSubalgebraRat⟩

/-- Singular `A_3` surface witness over `ℚ[T]_{(T)}`: `2`-step blowup-tower strong resolution. -/
theorem nodeA3RatPoly_two_step_strong_and_principalization :
    ¬ IsRegular (Spec (.of (TauCeti.NodeAlgebra ratPolyLocX (ratPolyUniformizer ^ 4)))) ∧
      ¬ IsStrongResolution (nodeOriginBlowupProj ratPolyUniformizer 2) ∧
      ∃ (Y : Scheme.{0})
        (f : Y ⟶ Spec (.of (TauCeti.NodeAlgebra ratPolyLocX (ratPolyUniformizer ^ 4)))),
        IsStrongResolution f ∧ IsBlowupTower 2 f ∧ IsPrincipalization ⊤ f := by
  obtain ⟨Y, f, hsr, hbt, hpr, _⟩ :=
    exists_nodeAlgebra_blowupTower_principalization_top irreducible_ratPolyUniformizer 4
  exact ⟨not_isRegular_spec_nodeAlgebra_ratPolyUniformizer_four,
    not_isStrongResolution_nodeOriginBlowupProj_ratPolyUniformizer_two, Y, f, hsr, hbt, hpr⟩

end ConcreteWitnesses

end PaperLib.AlgebraicGeometry.EmbeddedDesingularization.LexicographicInduction
