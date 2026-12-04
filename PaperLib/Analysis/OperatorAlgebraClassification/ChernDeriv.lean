module

public import PaperLib.Analysis.OperatorAlgebraClassification.ChernProd

/-!
# Formal Moyal Derivatives of Differential Form Products

Defines the tuple wedge-sign `extTupleSign`, iterated ring and differential-form products
`ringListProdFrom` and `formProdFrom`, Lie derivatives `SmoothTraceAlg.formLie`, algebraic Moyal
brackets `SmoothTraceAlg.moyalB` and `SmoothTraceAlg.formMoyalB`, formal Moyal derivatives
`ringListProdDeriv`, `formProdDeriv`, and `SmoothTraceAlg.chernDerivExpr`, and proves the exact
bridge expansions `formProdFrom_diff_of0_apply` and `formProdDeriv_diff_of0_apply`.

## Main declarations
- `CStarAlgebra.extTupleSign`, `CStarAlgebra.ringListProdFrom`, `CStarAlgebra.formProdFrom`,
  `CStarAlgebra.formProdFrom_const`
- `CStarAlgebra.SmoothTraceAlg.moyalB`, `CStarAlgebra.SmoothTraceAlg.formLie`,
  `CStarAlgebra.SmoothTraceAlg.formLie_mul`, `CStarAlgebra.SmoothTraceAlg.formLie_diff`,
  `CStarAlgebra.SmoothTraceAlg.formLie_pow`, `CStarAlgebra.SmoothTraceAlg.formMoyalB`
- `CStarAlgebra.ringListProdDeriv`, `CStarAlgebra.formProdDeriv`,
  `CStarAlgebra.SmoothTraceAlg.chernDerivExpr`
- `CStarAlgebra.formProdFrom_diff_of0_apply`, `CStarAlgebra.formProdDeriv_diff_of0_apply`
-/

@[expose] public section

namespace CStarAlgebra

section ChernDeriv

/-- Sign of the wedge product $e_{a_0} \wedge \cdots \wedge e_{a_{k-1}}$ at subset `u`. -/
def extTupleSign {n : ℕ} : ∀ {k : ℕ}, (Fin k → Fin n) → Finset (Fin n) → ℂ
  | 0, _, u => if u = ∅ then 1 else 0
  | k + 1, a, u =>
      if a (Fin.last k) ∈ u then
        extSign (u.erase (a (Fin.last k))) {a (Fin.last k)} *
          extTupleSign (a ∘ Fin.castSucc) (u.erase (a (Fin.last k)))
      else 0

/-- Evaluating `extTupleSign` on an empty tuple gives `1` on `∅` and `0` otherwise. -/
@[simp] lemma extTupleSign_zero {n : ℕ} (a : Fin 0 → Fin n) (u : Finset (Fin n)) :
    extTupleSign a u = if u = ∅ then 1 else 0 := rfl

/-- Recursive unfolding of `extTupleSign` on a `(k + 1)`-tuple via its last index. -/
lemma extTupleSign_succ {n k : ℕ} (a : Fin (k + 1) → Fin n) (u : Finset (Fin n)) :
    extTupleSign a u =
      if a (Fin.last k) ∈ u then
        extSign (u.erase (a (Fin.last k))) {a (Fin.last k)} *
          extTupleSign (a ∘ Fin.castSucc) (u.erase (a (Fin.last k)))
      else 0 := rfl

/-- Left-associated ring product `x₀ * f 0 * ... * f (k - 1)`. -/
def ringListProdFrom {E : Type*} [Ring E] (x₀ : E) : ∀ {k : ℕ}, (Fin k → E) → E
  | 0, _ => x₀
  | _ + 1, f => ringListProdFrom x₀ (f ∘ Fin.castSucc) * f (Fin.last _)

/-- The empty left-associated ring product starting at `x₀` equals `x₀`. -/
@[simp] lemma ringListProdFrom_zero {E : Type*} [Ring E] (x₀ : E) (f : Fin 0 → E) :
    ringListProdFrom x₀ f = x₀ := rfl

/-- Recursive step for `ringListProdFrom`, multiplying on the right by the last entry. -/
lemma ringListProdFrom_succ {E : Type*} [Ring E] (x₀ : E) {k : ℕ} (f : Fin (k + 1) → E) :
    ringListProdFrom x₀ f = ringListProdFrom x₀ (f ∘ Fin.castSucc) * f (Fin.last k) := rfl

/-- Left-associated differential-form product `α₀ * β 0 * ... * β (k - 1)`. -/
def formProdFrom {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (α₀ : DiffForm n E) : ∀ {k : ℕ}, (Fin k → DiffForm n E) → DiffForm n E
  | 0, _ => α₀
  | _ + 1, β => formMul (formProdFrom α₀ (β ∘ Fin.castSucc)) (β (Fin.last _))

/-- The empty left-associated differential-form product starting at `α₀` equals `α₀`. -/
@[simp] lemma formProdFrom_zero {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (α₀ : DiffForm n E) (β : Fin 0 → DiffForm n E) :
    formProdFrom α₀ β = α₀ := rfl

/-- Recursive step for `formProdFrom`, multiplying on the right by the last form. -/
lemma formProdFrom_succ {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (α₀ : DiffForm n E) {k : ℕ} (β : Fin (k + 1) → DiffForm n E) :
    formProdFrom α₀ β = formMul (formProdFrom α₀ (β ∘ Fin.castSucc)) (β (Fin.last k)) := rfl

/-- Iterated product with `k` copies of `ω` equals `formMul α₀ (formPow ω k)`. -/
lemma formProdFrom_const {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (α₀ ω : DiffForm n E) : ∀ k : ℕ,
    formProdFrom α₀ (fun _ : Fin k ↦ ω) = formMul α₀ (formPow ω k)
  | 0 => by rw [formProdFrom_zero, formPow_zero, formMul_one_right]
  | k + 1 => by
    rw [formProdFrom_succ]
    change formMul (formProdFrom α₀ (fun _ : Fin k ↦ ω)) ω = formMul α₀ (formPow ω (k + 1))
    rw [formProdFrom_const α₀ ω k, formMul_assoc, formPow_succ]

/-- Algebraic Moyal bidifferential operator
`B_θ(x, y) = π i ∑_{a, b} θ_{ab} (δ_a x) (δ_b y)`. -/
noncomputable def SmoothTraceAlg.moyalB {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (θ : Matrix (Fin n) (Fin n) ℝ) (x y : E) : E :=
  (Real.pi * Complex.I) • ∑ a : Fin n, ∑ b : Fin n,
    (θ a b : ℂ) • (S.deriv a x * S.deriv b y)

/-- Definitional expansion of the algebraic Moyal bidifferential operator `S.moyalB`. -/
lemma SmoothTraceAlg.moyalB_def {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (θ : Matrix (Fin n) (Fin n) ℝ) (x y : E) :
    S.moyalB θ x y = (Real.pi * Complex.I) • ∑ a : Fin n, ∑ b : Fin n,
      (θ a b : ℂ) • (S.deriv a x * S.deriv b y) := rfl

/-- The algebraic Moyal bidifferential operator vanishes for the zero matrix. -/
@[simp] lemma SmoothTraceAlg.moyalB_zero_matrix {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (x y : E) :
    S.moyalB (0 : Matrix (Fin n) (Fin n) ℝ) x y = 0 := by
  simp [SmoothTraceAlg.moyalB]

/-- Additivity of `S.moyalB θ` in its first algebra argument. -/
lemma SmoothTraceAlg.moyalB_add_left {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (θ : Matrix (Fin n) (Fin n) ℝ) (x₁ x₂ y : E) :
    S.moyalB θ (x₁ + x₂) y = S.moyalB θ x₁ y + S.moyalB θ x₂ y := by
  simp only [SmoothTraceAlg.moyalB, map_add, add_mul, smul_add, Finset.sum_add_distrib]

/-- Complex-scalar homogeneity of `S.moyalB θ` in its first algebra argument. -/
lemma SmoothTraceAlg.moyalB_smul_left {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (θ : Matrix (Fin n) (Fin n) ℝ) (c : ℂ) (x y : E) :
    S.moyalB θ (c • x) y = c • S.moyalB θ x y := by
  simp only [SmoothTraceAlg.moyalB, map_smul, smul_mul_assoc]
  have h1 : ∀ a b : Fin n, (θ a b : ℂ) • (c • (S.deriv a x * S.deriv b y)) =
      c • ((θ a b : ℂ) • (S.deriv a x * S.deriv b y)) := fun _ _ ↦ smul_comm _ _ _
  simp_rw [h1, ← Finset.smul_sum]
  exact smul_comm _ _ _

/-- Finite-sum linearity of `S.moyalB θ` in its first algebra argument. -/
lemma SmoothTraceAlg.moyalB_sum_left {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E] {ι : Type*}
    (S : SmoothTraceAlg n E) (θ : Matrix (Fin n) (Fin n) ℝ) (I : Finset ι) (f : ι → E) (y : E) :
    S.moyalB θ (∑ i ∈ I, f i) y = ∑ i ∈ I, S.moyalB θ (f i) y := by
  induction I using Finset.cons_induction with
  | empty => simp [SmoothTraceAlg.moyalB]
  | cons i s hi ih => rw [Finset.sum_cons, S.moyalB_add_left, ih, Finset.sum_cons]

/-- Coefficientwise Lie derivative `L_a α` induced by `S.deriv a`. -/
def SmoothTraceAlg.formLie {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (a : Fin n) (α : DiffForm n E) : DiffForm n E :=
  fun u ↦ S.deriv a (α u)

/-- Coefficient evaluation of the Lie derivative `S.formLie a α` at subset `u`. -/
lemma SmoothTraceAlg.formLie_apply {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (a : Fin n) (α : DiffForm n E) (u : Finset (Fin n)) :
    S.formLie a α u = S.deriv a (α u) := rfl

/-- The Lie derivative `S.formLie a` acts on `0`-forms by applying `S.deriv a`. -/
lemma SmoothTraceAlg.formLie_of0 {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (a : Fin n) (x : E) :
    S.formLie a (formOf0 x) = formOf0 (S.deriv a x) := by
  ext u; simp only [SmoothTraceAlg.formLie, formOf0_apply, Pi.single_apply]
  split_ifs <;> simp

/-- Graded Leibniz rule for `S.formLie a` with respect to the differential-form product. -/
lemma SmoothTraceAlg.formLie_mul {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (a : Fin n) (α β : DiffForm n E) :
    S.formLie a (formMul α β) = formMul (S.formLie a α) β + formMul α (S.formLie a β) := by
  ext u
  simp only [SmoothTraceAlg.formLie, formMul_apply, Pi.add_apply, map_sum, map_smul,
    S.deriv_mul, smul_add, Finset.sum_add_distrib]

/-- The Lie derivative `S.formLie a` commutes with the exterior differential `S.formDiff`. -/
lemma SmoothTraceAlg.formLie_diff {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (a : Fin n) (α : DiffForm n E) :
    S.formLie a (S.formDiff α) = S.formDiff (S.formLie a α) := by
  ext u
  simp only [SmoothTraceAlg.formLie, SmoothTraceAlg.formDiff_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [S.deriv_comm a b]

/-- The Lie derivative `S.formLie a` preserves homogeneous differential-form degree. -/
lemma SmoothTraceAlg.isHomogForm_lie {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (a : Fin n) {d : ℕ} {α : DiffForm n E} (hα : IsHomogForm d α) :
    IsHomogForm d (S.formLie a α) := fun s hs ↦ by
  rw [SmoothTraceAlg.formLie_apply, hα s hs, map_zero]

/-- Power rule for the Lie derivative `S.formLie a` applied to `formPow ω m`. -/
lemma SmoothTraceAlg.formLie_pow {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (a : Fin n) (ω : DiffForm n E) : ∀ m : ℕ,
    S.formLie a (formPow ω m) =
      ∑ i ∈ Finset.range m, formMul (formMul (formPow ω i) (S.formLie a ω)) (formPow ω (m - 1 - i))
  | 0 => by
    ext u
    simp only [formPow_zero, formOne_def, S.formLie_of0, S.deriv_one, formOf0_zero,
      Finset.range_zero, Finset.sum_empty]
  | m + 1 => by
    rw [formPow_succ, S.formLie_mul, S.formLie_pow a ω m, formMul_sum_left,
      Finset.sum_range_succ]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i < m := Finset.mem_range.mp hi
      rw [formMul_assoc, ← formPow_succ, show m - 1 - i + 1 = m - i by omega,
        show m + 1 - 1 - i = m - i by omega]
    · simp [formPow_zero, formMul_one_right]

/-- Form-valued Moyal bidifferential operator
`B_θ(α, β) = π i ∑_{a, b} θ_{ab} (L_a α) ∧ (L_b β)`. -/
noncomputable def SmoothTraceAlg.formMoyalB {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (θ : Matrix (Fin n) (Fin n) ℝ)
    (α β : DiffForm n E) : DiffForm n E :=
  (Real.pi * Complex.I) • ∑ a : Fin n, ∑ b : Fin n,
    (θ a b : ℂ) • formMul (S.formLie a α) (S.formLie b β)

/-- Definitional expansion of the form-valued Moyal operator `S.formMoyalB`. -/
lemma SmoothTraceAlg.formMoyalB_def {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (θ : Matrix (Fin n) (Fin n) ℝ)
    (α β : DiffForm n E) :
    S.formMoyalB θ α β = (Real.pi * Complex.I) • ∑ a : Fin n, ∑ b : Fin n,
      (θ a b : ℂ) • formMul (S.formLie a α) (S.formLie b β) := rfl

/-- The form-valued Moyal operator vanishes for the zero matrix. -/
@[simp] lemma SmoothTraceAlg.formMoyalB_zero_matrix {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (α β : DiffForm n E) :
    S.formMoyalB (0 : Matrix (Fin n) (Fin n) ℝ) α β = 0 := by
  simp [SmoothTraceAlg.formMoyalB]

/-- On `0`-forms, `S.formMoyalB θ` agrees with `S.moyalB θ` embedded via `formOf0`. -/
lemma SmoothTraceAlg.formMoyalB_of0 {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (θ : Matrix (Fin n) (Fin n) ℝ) (x y : E) :
    S.formMoyalB θ (formOf0 x) (formOf0 y) = formOf0 (S.moyalB θ x y) := by
  ext u
  simp only [SmoothTraceAlg.formMoyalB, SmoothTraceAlg.moyalB, S.formLie_of0, ← formOf0_mul,
    formOf0_apply, Pi.smul_apply, Finset.sum_apply, Pi.single_apply]
  split_ifs <;> simp

/-- Formal Moyal derivative of `ringListProdFrom x₀ f`. -/
noncomputable def ringListProdDeriv {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (θ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ x₀' : E) : ∀ {k : ℕ}, (Fin k → E) → (Fin k → E) → E
  | 0, _, _ => x₀'
  | _ + 1, f, f' =>
      ringListProdDeriv S θ x₀ x₀' (f ∘ Fin.castSucc) (f' ∘ Fin.castSucc) * f (Fin.last _) +
      ringListProdFrom x₀ (f ∘ Fin.castSucc) * f' (Fin.last _) +
      S.moyalB θ (ringListProdFrom x₀ (f ∘ Fin.castSucc)) (f (Fin.last _))

/-- The formal Moyal derivative of an empty ring product starting at `x₀` is `x₀'`. -/
@[simp] lemma ringListProdDeriv_zero {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (θ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ x₀' : E) (f f' : Fin 0 → E) :
    ringListProdDeriv S θ x₀ x₀' f f' = x₀' := rfl

/-- Recursive Leibniz-Moyal step for `ringListProdDeriv` on a `(k + 1)`-tuple. -/
lemma ringListProdDeriv_succ {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (θ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ x₀' : E) {k : ℕ} (f f' : Fin (k + 1) → E) :
    ringListProdDeriv S θ x₀ x₀' f f' =
      ringListProdDeriv S θ x₀ x₀' (f ∘ Fin.castSucc) (f' ∘ Fin.castSucc) * f (Fin.last k) +
      ringListProdFrom x₀ (f ∘ Fin.castSucc) * f' (Fin.last k) +
      S.moyalB θ (ringListProdFrom x₀ (f ∘ Fin.castSucc)) (f (Fin.last k)) := rfl

/-- Formal Moyal derivative of `formProdFrom α₀ β`. -/
noncomputable def formProdDeriv {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (θ : Matrix (Fin n) (Fin n) ℝ)
    (α₀ α₀' : DiffForm n E) :
    ∀ {k : ℕ}, (Fin k → DiffForm n E) → (Fin k → DiffForm n E) → DiffForm n E
  | 0, _, _ => α₀'
  | _ + 1, β, β' =>
      formMul (formProdDeriv S θ α₀ α₀' (β ∘ Fin.castSucc) (β' ∘ Fin.castSucc)) (β (Fin.last _)) +
      formMul (formProdFrom α₀ (β ∘ Fin.castSucc)) (β' (Fin.last _)) +
      S.formMoyalB θ (formProdFrom α₀ (β ∘ Fin.castSucc)) (β (Fin.last _))

/-- The formal Moyal derivative of an empty form product starting at `α₀` is `α₀'`. -/
@[simp] lemma formProdDeriv_zero {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (θ : Matrix (Fin n) (Fin n) ℝ)
    (α₀ α₀' : DiffForm n E) (β β' : Fin 0 → DiffForm n E) :
    formProdDeriv S θ α₀ α₀' β β' = α₀' := rfl

/-- Recursive Leibniz-Moyal step for `formProdDeriv` on a `(k + 1)`-tuple. -/
lemma formProdDeriv_succ {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (θ : Matrix (Fin n) (Fin n) ℝ)
    (α₀ α₀' : DiffForm n E) {k : ℕ} (β β' : Fin (k + 1) → DiffForm n E) :
    formProdDeriv S θ α₀ α₀' β β' =
      formMul (formProdDeriv S θ α₀ α₀' (β ∘ Fin.castSucc) (β' ∘ Fin.castSucc)) (β (Fin.last k)) +
      formMul (formProdFrom α₀ (β ∘ Fin.castSucc)) (β' (Fin.last k)) +
      S.formMoyalB θ (formProdFrom α₀ (β ∘ Fin.castSucc)) (β (Fin.last k)) := rfl

/-- Formal Moyal derivative of `S.chernDeg r p` along a tangent vector `q'`. -/
noncomputable def SmoothTraceAlg.chernDerivExpr {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (θ : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (p q' : E) : ExtForm n :=
  ((2 * Real.pi * Complex.I) ^ r / (r.factorial : ℂ)) •
    S.formTr (formProdDeriv S θ (formOf0 p) (formOf0 q')
      (fun _ : Fin (2 * r) ↦ S.formDiff (formOf0 p))
      (fun _ : Fin (2 * r) ↦ S.formDiff (formOf0 q')))

/-- Definitional expansion of `S.chernDerivExpr θ r p q'`. -/
lemma SmoothTraceAlg.chernDerivExpr_def {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (θ : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (p q' : E) :
    S.chernDerivExpr θ r p q' =
      ((2 * Real.pi * Complex.I) ^ r / (r.factorial : ℂ)) •
        S.formTr (formProdDeriv S θ (formOf0 p) (formOf0 q')
          (fun _ : Fin (2 * r) ↦ S.formDiff (formOf0 p))
          (fun _ : Fin (2 * r) ↦ S.formDiff (formOf0 q'))) := rfl

private lemma formMul_diff_of0_apply {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (α : DiffForm n E) (y : E) (u : Finset (Fin n)) :
    formMul α (S.formDiff (formOf0 y)) u =
      ∑ c : Fin n, if c ∈ u then
        extSign (u.erase c) {c} • (α (u.erase c) * S.deriv c y) else 0 := by
  rw [formMul_apply]
  have hrhs : (∑ c : Fin n, if c ∈ u then
        extSign (u.erase c) {c} • (α (u.erase c) * S.deriv c y) else 0) =
      ∑ c ∈ u, extSign (u.erase c) {c} • (α (u.erase c) * S.deriv c y) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hrhs]
  let P : Finset (Finset (Fin n)) := u.powerset.filter fun s ↦ (u \ s).card = 1
  have hsub : ∑ s ∈ u.powerset, extSign s (u \ s) • (α s * S.formDiff (formOf0 y) (u \ s)) =
      ∑ s ∈ P, extSign s (u \ s) • (α s * S.formDiff (formOf0 y) (u \ s)) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun s hs hnot ↦ ?_).symm
    have hne : (u \ s).card ≠ 1 := by
      simp only [Finset.mem_filter, hs, true_and] at hnot; exact hnot
    have h0 : S.formDiff (formOf0 y) (u \ s) = 0 :=
      S.isHomogForm_diff (isHomogForm_of0 y) (u \ s) hne
    rw [h0, mul_zero, smul_zero]
  rw [hsub]
  refine (Finset.sum_bij (fun c _ ↦ u.erase c)
    (fun c hc ↦ by
      simp only [P, Finset.mem_filter, Finset.mem_powerset]
      have hsd : u \ u.erase c = {c} := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨hxu, hne⟩; by_contra hxc; exact hne ⟨hxc, hxu⟩
        · rintro rfl; exact ⟨hc, fun h ↦ h.1 rfl⟩
      exact ⟨Finset.erase_subset c u, by rw [hsd, Finset.card_singleton]⟩)
    (fun c₁ hc₁ c₂ _ heq ↦ by
      have h1 : c₁ ∉ u.erase c₁ := Finset.notMem_erase c₁ u
      rw [heq] at h1
      by_contra hne
      exact h1 (Finset.mem_erase.mpr ⟨hne, hc₁⟩))
    (fun s hs ↦ by
      simp only [P, Finset.mem_filter, Finset.mem_powerset] at hs
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hs.2
      have hcu : c ∈ u := (Finset.mem_sdiff.mp (hc ▸ Finset.mem_singleton_self c)).1
      refine ⟨c, hcu, ?_⟩
      ext x
      simp only [Finset.mem_erase]
      constructor
      · rintro ⟨hxc, hxu⟩
        by_contra hxs
        have hxmem : x ∈ ({c} : Finset (Fin n)) := hc ▸ Finset.mem_sdiff.mpr ⟨hxu, hxs⟩
        exact hxc (Finset.mem_singleton.mp hxmem)
      · intro hxs
        refine ⟨fun hxc ↦ ?_, hs.1 hxs⟩
        have hcmem : c ∈ u \ s := hc ▸ Finset.mem_singleton_self c
        exact (Finset.mem_sdiff.mp hcmem).2 (hxc ▸ hxs))
    (fun c hc ↦ by
      have hsd : u \ u.erase c = {c} := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨hxu, hne⟩; by_contra hxc; exact hne ⟨hxc, hxu⟩
        · rintro rfl; exact ⟨hc, fun h ↦ h.1 rfl⟩
      rw [hsd, S.formDiff_of0_singleton])).symm

private lemma sum_fin_succ_eq {n k : ℕ} {V : Type*} [AddCommMonoid V]
    (F : (Fin (k + 1) → Fin n) → V) :
    ∑ a : Fin (k + 1) → Fin n, F a =
      ∑ c : Fin n, ∑ a' : Fin k → Fin n, F (Fin.snoc (α := fun _ ↦ Fin n) a' c) := by
  let e : (Fin k → Fin n) × Fin n ≃ (Fin (k + 1) → Fin n) :=
    { toFun := fun p ↦ Fin.snoc (α := fun _ ↦ Fin n) p.1 p.2
      invFun := fun a ↦ (a ∘ Fin.castSucc, a (Fin.last k))
      left_inv := fun ⟨a', c⟩ ↦ by
        refine Prod.ext ?_ (Fin.snoc_last (α := fun _ ↦ Fin n) c a')
        funext i; exact Fin.snoc_castSucc (α := fun _ ↦ Fin n) c a' i
      right_inv := fun a ↦ by
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · exact Fin.snoc_last (α := fun _ ↦ Fin n) _ _
        · exact Fin.snoc_castSucc (α := fun _ ↦ Fin n) _ _ j }
  rw [← Fintype.sum_equiv e (fun p ↦ F (Fin.snoc (α := fun _ ↦ Fin n) p.1 p.2)) F (fun _ ↦ rfl),
    Fintype.sum_prod_type_right]

/-- Expand an iterated product of `0`-form and exact `1`-forms into a finite sum of ring
products. -/
theorem formProdFrom_diff_of0_apply {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (x₀ : E) : ∀ {k : ℕ} (x : Fin k → E) (u : Finset (Fin n)),
    formProdFrom (formOf0 x₀) (fun j ↦ S.formDiff (formOf0 (x j))) u =
      ∑ a : Fin k → Fin n, extTupleSign a u • ringListProdFrom x₀ (fun j ↦ S.deriv (a j) (x j))
  | 0, _, u => by
    simp only [formProdFrom_zero, formOf0_apply, Pi.single_apply, ringListProdFrom_zero,
      extTupleSign_zero]
    rw [Fintype.sum_unique]
    split_ifs <;> simp
  | k + 1, x, u => by
    rw [formProdFrom_succ]
    change formMul (formProdFrom (formOf0 x₀)
        (fun j : Fin k ↦ S.formDiff (formOf0 ((x ∘ Fin.castSucc) j))))
        (S.formDiff (formOf0 (x (Fin.last k)))) u = _
    rw [formMul_diff_of0_apply, sum_fin_succ_eq]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hc : c ∈ u
    · rw [ite_eq_left hc, formProdFrom_diff_of0_apply S x₀ (x ∘ Fin.castSucc) (u.erase c),
        Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      have hlast : Fin.snoc (α := fun _ ↦ Fin n) a' c (Fin.last k) = c :=
        Fin.snoc_last (α := fun _ ↦ Fin n) c a'
      have hcast : (Fin.snoc (α := fun _ ↦ Fin n) a' c ∘ Fin.castSucc : Fin k → Fin n) = a' := by
        funext j; exact Fin.snoc_castSucc (α := fun _ ↦ Fin n) c a' j
      rw [extTupleSign_succ, hlast, ite_eq_left hc, hcast, smul_mul_assoc, smul_smul,
        ringListProdFrom_succ, hlast]
      have hfn : (fun j : Fin k ↦ S.deriv (Fin.snoc (α := fun _ ↦ Fin n) a' c j.castSucc)
          (x j.castSucc)) = (fun j : Fin k ↦ S.deriv (a' j) ((x ∘ Fin.castSucc) j)) := by
        funext j; rw [Fin.snoc_castSucc (α := fun _ ↦ Fin n) c a' j]; rfl
      change (extSign (u.erase c) {c} * extTupleSign a' (u.erase c)) •
          (ringListProdFrom x₀ (fun j ↦ S.deriv (a' j) ((x ∘ Fin.castSucc) j)) *
            S.deriv c (x (Fin.last k))) =
        (extSign (u.erase c) {c} * extTupleSign a' (u.erase c)) •
          (ringListProdFrom x₀ (fun j ↦ S.deriv (Fin.snoc (α := fun _ ↦ Fin n) a' c j.castSucc)
            (x j.castSucc)) * S.deriv c (x (Fin.last k)))
      rw [hfn]
    · rw [ite_eq_right hc]
      symm
      refine Finset.sum_eq_zero fun a' _ ↦ ?_
      rw [extTupleSign_succ, Fin.snoc_last (α := fun _ ↦ Fin n), ite_eq_right hc, zero_smul]

/-- Expand the formal Moyal derivative of a product of `0`-form and exact `1`-forms into a finite
sum of formal Moyal ring-product derivatives. -/
theorem formProdDeriv_diff_of0_apply {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (θ : Matrix (Fin n) (Fin n) ℝ) (x₀ x₀' : E) :
    ∀ {k : ℕ} (x x' : Fin k → E) (u : Finset (Fin n)),
    formProdDeriv S θ (formOf0 x₀) (formOf0 x₀')
        (fun j ↦ S.formDiff (formOf0 (x j))) (fun j ↦ S.formDiff (formOf0 (x' j))) u =
      ∑ a : Fin k → Fin n, extTupleSign a u •
        ringListProdDeriv S θ x₀ x₀' (fun j ↦ S.deriv (a j) (x j)) (fun j ↦ S.deriv (a j) (x' j))
  | 0, _, _, u => by
    simp only [formProdDeriv_zero, formOf0_apply, Pi.single_apply, ringListProdDeriv_zero,
      extTupleSign_zero]
    rw [Fintype.sum_unique]
    split_ifs <;> simp
  | k + 1, x, x', u => by
    rw [formProdDeriv_succ]
    let F : DiffForm n E := formProdFrom (formOf0 x₀)
      (fun j : Fin k ↦ S.formDiff (formOf0 ((x ∘ Fin.castSucc) j)))
    let F' : DiffForm n E := formProdDeriv S θ (formOf0 x₀) (formOf0 x₀')
      (fun j : Fin k ↦ S.formDiff (formOf0 ((x ∘ Fin.castSucc) j)))
      (fun j : Fin k ↦ S.formDiff (formOf0 ((x' ∘ Fin.castSucc) j)))
    let y : E := x (Fin.last k)
    let y' : E := x' (Fin.last k)
    change (formMul F' (S.formDiff (formOf0 y)) + formMul F (S.formDiff (formOf0 y')) +
        S.formMoyalB θ F (S.formDiff (formOf0 y))) u = _
    simp only [Pi.add_apply]
    have hmoy : S.formMoyalB θ F (S.formDiff (formOf0 y)) u =
        ∑ c : Fin n, if c ∈ u then
          extSign (u.erase c) {c} • S.moyalB θ (F (u.erase c)) (S.deriv c y) else 0 := by
      rw [SmoothTraceAlg.formMoyalB_def]
      simp only [Pi.smul_apply, Finset.sum_apply]
      have hterm : ∀ a b : Fin n,
          formMul (S.formLie a F) (S.formLie b (S.formDiff (formOf0 y))) u =
            ∑ c : Fin n, if c ∈ u then
              extSign (u.erase c) {c} • (S.deriv a (F (u.erase c)) * S.deriv b (S.deriv c y))
            else 0 := fun a b ↦ by
        rw [S.formLie_diff, S.formLie_of0, formMul_diff_of0_apply]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        split_ifs
        · rw [S.formLie_apply, S.deriv_comm c b]
        · rfl
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hswap : (∑ b : Fin n, ∑ a : Fin n, (θ a b : ℂ) • ∑ c : Fin n, if c ∈ u then
            extSign (u.erase c) {c} • (S.deriv a (F (u.erase c)) * S.deriv b (S.deriv c y))
          else 0) =
          ∑ b : Fin n, ∑ c : Fin n, ∑ a : Fin n, (θ a b : ℂ) • (if c ∈ u then
            extSign (u.erase c) {c} • (S.deriv a (F (u.erase c)) * S.deriv b (S.deriv c y))
          else 0) :=
        Finset.sum_congr rfl fun _ _ ↦ by simp_rw [Finset.smul_sum]; exact Finset.sum_comm
      rw [hswap, Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hc : c ∈ u
      · rw [ite_eq_left hc]
        simp_rw [ite_eq_left hc]
        rw [SmoothTraceAlg.moyalB_def, smul_comm (extSign (u.erase c) {c}) (Real.pi * Complex.I)]
        congr 1
        rw [Finset.smul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ smul_comm _ _ _
      · rw [ite_eq_right hc]
        simp_rw [ite_eq_right hc, smul_zero, Finset.sum_const_zero, smul_zero]
    rw [formMul_diff_of0_apply, formMul_diff_of0_apply, hmoy,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, sum_fin_succ_eq]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hc : c ∈ u
    · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc]
      have hF : F (u.erase c) = ∑ a' : Fin k → Fin n, extTupleSign a' (u.erase c) •
          ringListProdFrom x₀ (fun j ↦ S.deriv (a' j) ((x ∘ Fin.castSucc) j)) :=
        formProdFrom_diff_of0_apply S x₀ (x ∘ Fin.castSucc) (u.erase c)
      have hF' : F' (u.erase c) = ∑ a' : Fin k → Fin n, extTupleSign a' (u.erase c) •
          ringListProdDeriv S θ x₀ x₀' (fun j ↦ S.deriv (a' j) ((x ∘ Fin.castSucc) j))
            (fun j ↦ S.deriv (a' j) ((x' ∘ Fin.castSucc) j)) :=
        formProdDeriv_diff_of0_apply S θ x₀ x₀' (x ∘ Fin.castSucc) (x' ∘ Fin.castSucc) (u.erase c)
      rw [hF, hF', Finset.sum_mul, Finset.sum_mul, S.moyalB_sum_left,
        Finset.smul_sum, Finset.smul_sum, Finset.smul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      have hlast : Fin.snoc (α := fun _ ↦ Fin n) a' c (Fin.last k) = c :=
        Fin.snoc_last (α := fun _ ↦ Fin n) c a'
      have hcast : (Fin.snoc (α := fun _ ↦ Fin n) a' c ∘ Fin.castSucc : Fin k → Fin n) = a' := by
        funext j; exact Fin.snoc_castSucc (α := fun _ ↦ Fin n) c a' j
      rw [extTupleSign_succ, hlast, ite_eq_left hc, hcast, ringListProdDeriv_succ, hlast,
        smul_mul_assoc, smul_mul_assoc, S.moyalB_smul_left, smul_smul, smul_smul, smul_smul,
        ← smul_add, ← smul_add]
      have hfn1 : (fun j : Fin k ↦ S.deriv (Fin.snoc (α := fun _ ↦ Fin n) a' c j.castSucc)
          (x j.castSucc)) = (fun j : Fin k ↦ S.deriv (a' j) ((x ∘ Fin.castSucc) j)) := by
        funext j; rw [Fin.snoc_castSucc (α := fun _ ↦ Fin n) c a' j]; rfl
      have hfn2 : (fun j : Fin k ↦ S.deriv (Fin.snoc (α := fun _ ↦ Fin n) a' c j.castSucc)
          (x' j.castSucc)) = (fun j : Fin k ↦ S.deriv (a' j) ((x' ∘ Fin.castSucc) j)) := by
        funext j; rw [Fin.snoc_castSucc (α := fun _ ↦ Fin n) c a' j]; rfl
      congr 1
      change ringListProdDeriv S θ x₀ x₀' (fun j ↦ S.deriv (a' j) ((x ∘ Fin.castSucc) j))
            (fun j ↦ S.deriv (a' j) ((x' ∘ Fin.castSucc) j)) * S.deriv c y +
          ringListProdFrom x₀ (fun j ↦ S.deriv (a' j) ((x ∘ Fin.castSucc) j)) * S.deriv c y' +
          S.moyalB θ (ringListProdFrom x₀ (fun j ↦ S.deriv (a' j) ((x ∘ Fin.castSucc) j)))
            (S.deriv c y) =
        ringListProdDeriv S θ x₀ x₀'
            (fun j ↦ S.deriv (Fin.snoc (α := fun _ ↦ Fin n) a' c j.castSucc) (x j.castSucc))
            (fun j ↦ S.deriv (Fin.snoc (α := fun _ ↦ Fin n) a' c j.castSucc) (x' j.castSucc)) *
            S.deriv c y +
          ringListProdFrom x₀ (fun j ↦ S.deriv (Fin.snoc (α := fun _ ↦ Fin n) a' c j.castSucc)
            (x j.castSucc)) * S.deriv c y' +
          S.moyalB θ (ringListProdFrom x₀ (fun j ↦ S.deriv (Fin.snoc (α := fun _ ↦ Fin n) a' c
            j.castSucc) (x j.castSucc))) (S.deriv c y)
      rw [hfn1, hfn2]
    · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc, add_zero, add_zero]
      symm
      refine Finset.sum_eq_zero fun a' _ ↦ ?_
      rw [extTupleSign_succ, Fin.snoc_last (α := fun _ ↦ Fin n), ite_eq_right hc, zero_smul]

end ChernDeriv

end CStarAlgebra
