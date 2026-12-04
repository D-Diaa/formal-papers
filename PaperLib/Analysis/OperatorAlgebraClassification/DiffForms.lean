module

public import PaperLib.Analysis.OperatorAlgebraClassification.ChernForms

/-!
# Differential Trace Algebras, Differential Forms, and Algebraic Chern Character

Defines `SmoothTraceAlg n E`, matrix lifts `SmoothTraceAlg.matrix`, algebraic differential
forms `DiffForm n E`, exterior derivative `formDiff`, contraction Leibniz rule `formContr_mul`,
closed graded trace `formTr`, and the algebraic Chern character `chernDeg` / `chernChar`.

## Main declarations

* `CStarAlgebra.SmoothTraceAlg`, `CStarAlgebra.SmoothTraceAlg.deriv_one`,
  `CStarAlgebra.SmoothTraceAlg.matrix`, `CStarAlgebra.SmoothTraceAlg.matrix_deriv_apply`,
  `CStarAlgebra.SmoothTraceAlg.matrix_tr_apply`.
* `CStarAlgebra.DiffForm`, `CStarAlgebra.formOf0`, `CStarAlgebra.formOne`,
  `CStarAlgebra.formMul`, `CStarAlgebra.formPow`, `CStarAlgebra.IsHomogForm`,
  `CStarAlgebra.formMul_assoc`, `CStarAlgebra.isHomogForm_mul`, `CStarAlgebra.isHomogForm_pow`.
* `CStarAlgebra.SmoothTraceAlg.formDiff`, `CStarAlgebra.SmoothTraceAlg.formDiff_diff`,
  `CStarAlgebra.SmoothTraceAlg.formDiff_mul`, `CStarAlgebra.formContr_mul`,
  `CStarAlgebra.SmoothTraceAlg.formContr_diff_of0`.
* `CStarAlgebra.SmoothTraceAlg.formTr`, `CStarAlgebra.SmoothTraceAlg.formTr_diff`,
  `CStarAlgebra.SmoothTraceAlg.formTr_contr`, `CStarAlgebra.SmoothTraceAlg.formTr_mul_comm`.
* `CStarAlgebra.SmoothTraceAlg.chernDeg`, `CStarAlgebra.SmoothTraceAlg.chernChar`,
  `CStarAlgebra.SmoothTraceAlg.chernDeg_zero_empty`, `CStarAlgebra.SmoothTraceAlg.chernChar_empty`,
  `CStarAlgebra.SmoothTraceAlg.chernChar_apply_of_card`,
  `CStarAlgebra.SmoothTraceAlg.chernChar_odd`, `CStarAlgebra.SmoothTraceAlg.chernDeg_map`,
  `CStarAlgebra.SmoothTraceAlg.chernChar_map`.
* `CStarAlgebra.SmoothTraceAlg.complexZeroDeriv`,
  `CStarAlgebra.SmoothTraceAlg.exists_nontrivial_witness`: non-vacuity and non-tautology witness
  on the nontrivial algebra `ℂ`.
-/

@[expose] public section

namespace CStarAlgebra

/-! ### Section 2: Differential Trace Algebras, Differential Forms, and Chern Character -/

section SmoothTraceAlgebra

/-- A `ℂ`-algebra equipped with `n` commuting `ℂ`-linear derivations and a closed `ℂ`-linear
trace functional. -/
structure SmoothTraceAlg (n : ℕ) (E : Type*) [Ring E] [Algebra ℂ E] where
  /-- Commuting `ℂ`-linear derivations `δ a : E →ₗ[ℂ] E`. -/
  deriv : Fin n → (E →ₗ[ℂ] E)
  /-- Leibniz rule for each derivation. -/
  deriv_mul : ∀ a x y, deriv a (x * y) = deriv a x * y + x * deriv a y
  /-- Pairwise commutativity of derivations. -/
  deriv_comm : ∀ a b x, deriv a (deriv b x) = deriv b (deriv a x)
  /-- `ℂ`-linear trace functional `τ : E →ₗ[ℂ] ℂ`. -/
  tr : E →ₗ[ℂ] ℂ
  /-- Traciality `τ (x * y) = τ (y * x)`. -/
  tr_mul_comm : ∀ x y, tr (x * y) = tr (y * x)
  /-- Closedness `τ (δ a x) = 0`. -/
  tr_deriv : ∀ a x, tr (deriv a x) = 0

/-- Every derivation of a `SmoothTraceAlg` annihilates `1`. -/
lemma SmoothTraceAlg.deriv_one {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (a : Fin n) : S.deriv a 1 = 0 := by
  have h := S.deriv_mul a 1 1
  simp only [mul_one, one_mul] at h
  have h' := congrArg (fun z ↦ z - S.deriv a 1) h
  simpa using h'.symm

/-- Matrix lift of a `SmoothTraceAlg n E` to `Matrix (Fin m) (Fin m) E` with entrywise derivations
and matrix trace `M ↦ ∑ i, S.tr (M i i)`. -/
def SmoothTraceAlg.matrix {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (m : ℕ) : SmoothTraceAlg n (Matrix (Fin m) (Fin m) E) where
  deriv a :=
    { toFun := fun M i j ↦ S.deriv a (M i j)
      map_add' := fun M N ↦ by ext i j; exact map_add (S.deriv a) (M i j) (N i j)
      map_smul' := fun c M ↦ by ext i j; exact map_smul (S.deriv a) c (M i j) }
  deriv_mul a M N := by
    ext i j
    change S.deriv a ((M * N) i j) = _
    simp only [Matrix.mul_apply, map_sum, S.deriv_mul, Finset.sum_add_distrib]
    rfl
  deriv_comm a b M := by
    ext i j; exact S.deriv_comm a b (M i j)
  tr :=
    { toFun := fun M ↦ ∑ i : Fin m, S.tr (M i i)
      map_add' := fun M N ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c M ↦ by simp [Finset.mul_sum] }
  tr_mul_comm M N := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ S.tr_mul_comm _ _
  tr_deriv a M := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    exact Finset.sum_eq_zero fun i _ ↦ S.tr_deriv a (M i i)

/-- Entrywise evaluation of the matrix-lift derivation `(S.matrix m).deriv`. -/
@[simp] lemma SmoothTraceAlg.matrix_deriv_apply {n m : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (a : Fin n) (M : Matrix (Fin m) (Fin m) E) (i j : Fin m) :
    (S.matrix m).deriv a M i j = S.deriv a (M i j) := rfl

/-- Evaluation of the matrix-lift trace `(S.matrix m).tr` as the sum of diagonal traces. -/
@[simp] lemma SmoothTraceAlg.matrix_tr_apply {n m : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (M : Matrix (Fin m) (Fin m) E) :
    (S.matrix m).tr M = ∑ i : Fin m, S.tr (M i i) := rfl

/-- Differential forms on `Fin n` with values in `E`. -/
abbrev DiffForm (n : ℕ) (E : Type*) : Type _ := Finset (Fin n) → E

/-- Embed an element of `E` as a `0`-form supported at `∅`. -/
def formOf0 {n : ℕ} {E : Type*} [Zero E] (x : E) : DiffForm n E :=
  Pi.single ∅ x

/-- Evaluation of the `0`-form embedding `formOf0 x` on a subset `u : Finset (Fin n)`. -/
lemma formOf0_apply {n : ℕ} {E : Type*} [Zero E] (x : E) (u : Finset (Fin n)) :
    formOf0 x u = (Pi.single ∅ x : DiffForm n E) u := rfl

/-- Unit `0`-form `1`. -/
def formOne {n : ℕ} {E : Type*} [Zero E] [One E] : DiffForm n E :=
  formOf0 1

/-- Definitional unfolding of the unit `0`-form `formOne` as `formOf0 1`. -/
lemma formOne_def {n : ℕ} {E : Type*} [Zero E] [One E] :
    (formOne : DiffForm n E) = formOf0 1 := rfl

/-- Graded wedge-algebra product on `DiffForm n E`. -/
def formMul {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E] (α β : DiffForm n E) : DiffForm n E :=
  fun u ↦ ∑ s ∈ u.powerset, extSign s (u \ s) • (α s * β (u \ s))

/-- Coefficient formula for the graded wedge product `formMul α β` on a subset `u`. -/
lemma formMul_apply {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E] (α β : DiffForm n E)
    (u : Finset (Fin n)) :
    formMul α β u = ∑ s ∈ u.powerset, extSign s (u \ s) • (α s * β (u \ s)) := rfl

/-- `k`-th power of a differential form under `formMul`. -/
def formPow {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E] (α : DiffForm n E) : ℕ → DiffForm n E
  | 0 => formOne
  | k + 1 => formMul (formPow α k) α

/-- A differential form `α` is homogeneous of degree `d` if it vanishes on subsets of cardinality
`≠ d`. -/
def IsHomogForm {n : ℕ} {E : Type*} [Zero E] (d : ℕ) (α : DiffForm n E) : Prop :=
  ∀ s : Finset (Fin n), s.card ≠ d → α s = 0

/-- Embedding `0 : E` as a `0`-form yields the zero differential form. -/
@[simp] lemma formOf0_zero {n : ℕ} {E : Type*} [Zero E] :
    (formOf0 (0 : E) : DiffForm n E) = 0 := by
  ext u; simp [formOf0]

/-- Additivity of the `0`-form embedding `formOf0`. -/
lemma formOf0_add {n : ℕ} {E : Type*} [AddMonoid E] (x y : E) :
    (formOf0 (x + y) : DiffForm n E) = formOf0 x + formOf0 y := by
  ext u; simp [formOf0, Pi.single_apply]; split_ifs <;> simp

/-- Subtraction compatibility of the `0`-form embedding `formOf0`. -/
lemma formOf0_sub {n : ℕ} {E : Type*} [AddGroup E] (x y : E) :
    (formOf0 (x - y) : DiffForm n E) = formOf0 x - formOf0 y := by
  ext u; simp [formOf0, Pi.single_apply]; split_ifs <;> simp

/-- `ℂ`-scalar homogeneity of the `0`-form embedding `formOf0`. -/
lemma formOf0_smul {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] (c : ℂ) (x : E) :
    (formOf0 (c • x) : DiffForm n E) = c • formOf0 x := by
  ext u; simp [formOf0, Pi.single_apply]

/-- Every embedded `0`-form `formOf0 x` is homogeneous of degree `0`. -/
lemma isHomogForm_of0 {n : ℕ} {E : Type*} [Zero E] (x : E) : IsHomogForm 0 (formOf0 (n := n) x) :=
  fun s hs ↦ by
    have hne : s ≠ ∅ := fun h ↦ hs (by simp [h])
    simp [formOf0, hne]

/-- The zero differential form is homogeneous of every degree `d`. -/
lemma isHomogForm_zero {n : ℕ} {E : Type*} [Zero E] (d : ℕ) : IsHomogForm d (0 : DiffForm n E) :=
  fun _ _ ↦ rfl

/-- Sum of two homogeneous forms of degree `d` is homogeneous of degree `d`. -/
lemma isHomogForm_add {n : ℕ} {E : Type*} [AddMonoid E] {d : ℕ} {α β : DiffForm n E}
    (hα : IsHomogForm d α) (hβ : IsHomogForm d β) : IsHomogForm d (α + β) :=
  fun s hs ↦ by simp [hα s hs, hβ s hs]

/-- Scalar multiple of a homogeneous form of degree `d` is homogeneous of degree `d`. -/
lemma isHomogForm_smul {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] {d : ℕ} {α : DiffForm n E}
    (c : ℂ) (hα : IsHomogForm d α) : IsHomogForm d (c • α) :=
  fun s hs ↦ by simp [hα s hs]

/-- Left absorption of `0` under the graded wedge product `formMul`. -/
lemma formMul_zero_left {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E] (β : DiffForm n E) :
    formMul 0 β = 0 := by ext u; simp [formMul]

/-- Right absorption of `0` under the graded wedge product `formMul`. -/
lemma formMul_zero_right {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E] (α : DiffForm n E) :
    formMul α 0 = 0 := by ext u; simp [formMul]

/-- Left additivity of the graded wedge product `formMul`. -/
lemma formMul_add_left {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E] (α₁ α₂ β : DiffForm n E) :
    formMul (α₁ + α₂) β = formMul α₁ β + formMul α₂ β := by
  ext u
  simp only [formMul, Pi.add_apply, add_mul, smul_add, Finset.sum_add_distrib]

/-- Right additivity of the graded wedge product `formMul`. -/
lemma formMul_add_right {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E] (α β₁ β₂ : DiffForm n E) :
    formMul α (β₁ + β₂) = formMul α β₁ + formMul α β₂ := by
  ext u
  simp only [formMul, Pi.add_apply, mul_add, smul_add, Finset.sum_add_distrib]

/-- Left subtraction compatibility of the graded wedge product `formMul`. -/
lemma formMul_sub_left {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E] (α₁ α₂ β : DiffForm n E) :
    formMul (α₁ - α₂) β = formMul α₁ β - formMul α₂ β := by
  ext u
  simp only [formMul, Pi.sub_apply, sub_mul, smul_sub, Finset.sum_sub_distrib]

/-- Right subtraction compatibility of the graded wedge product `formMul`. -/
lemma formMul_sub_right {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E] (α β₁ β₂ : DiffForm n E) :
    formMul α (β₁ - β₂) = formMul α β₁ - formMul α β₂ := by
  ext u
  simp only [formMul, Pi.sub_apply, mul_sub, smul_sub, Finset.sum_sub_distrib]

/-- Left negation compatibility of the graded wedge product `formMul`. -/
lemma formMul_neg_left {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E] (α β : DiffForm n E) :
    formMul (-α) β = -formMul α β := by
  ext u
  simp only [formMul, Pi.neg_apply, neg_mul, smul_neg, Finset.sum_neg_distrib]

/-- Right negation compatibility of the graded wedge product `formMul`. -/
lemma formMul_neg_right {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E] (α β : DiffForm n E) :
    formMul α (-β) = -formMul α β := by
  ext u
  simp only [formMul, Pi.neg_apply, mul_neg, smul_neg, Finset.sum_neg_distrib]

/-- Left `ℂ`-scalar homogeneity of the graded wedge product `formMul`. -/
lemma formMul_smul_left {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E] (c : ℂ) (α β : DiffForm n E) :
    formMul (c • α) β = c • formMul α β := by
  ext u
  simp only [formMul, Pi.smul_apply, smul_mul_assoc, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ smul_comm _ _ _

/-- Right `ℂ`-scalar homogeneity of the graded wedge product `formMul`. -/
lemma formMul_smul_right {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E] (c : ℂ) (α β : DiffForm n E) :
    formMul α (c • β) = c • formMul α β := by
  ext u
  simp only [formMul, Pi.smul_apply, mul_smul_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ smul_comm _ _ _

/-- Left finite-sum distributivity of the graded wedge product `formMul`. -/
lemma formMul_sum_left {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E] {ι : Type*}
    (I : Finset ι) (f : ι → DiffForm n E) (β : DiffForm n E) :
    formMul (∑ i ∈ I, f i) β = ∑ i ∈ I, formMul (f i) β := by
  induction I using Finset.cons_induction with
  | empty => simp [formMul_zero_left]
  | cons i s hi ih => rw [Finset.sum_cons, formMul_add_left, ih, Finset.sum_cons]

/-- Right finite-sum distributivity of the graded wedge product `formMul`. -/
lemma formMul_sum_right {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E] {ι : Type*}
    (I : Finset ι) (α : DiffForm n E) (f : ι → DiffForm n E) :
    formMul α (∑ i ∈ I, f i) = ∑ i ∈ I, formMul α (f i) := by
  induction I using Finset.cons_induction with
  | empty => simp [formMul_zero_right]
  | cons i s hi ih => rw [Finset.sum_cons, formMul_add_right, ih, Finset.sum_cons]

/-- Left multiplication by a `0`-form `formOf0 x` acts coefficientwise by `x * ·`. -/
lemma formMul_of0_left {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E] (x : E) (β : DiffForm n E) :
    formMul (formOf0 x) β = fun u ↦ x * β u := by
  ext u
  simp only [formMul, formOf0]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro s _ hs; simp [hs]
  · intro h0; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset u)) h0

/-- Right multiplication by a `0`-form `formOf0 y` acts coefficientwise by `· * y`. -/
lemma formMul_of0_right {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E] (α : DiffForm n E) (y : E) :
    formMul α (formOf0 y) = fun u ↦ α u * y := by
  ext u
  simp only [formMul, formOf0]
  rw [Finset.sum_eq_single u]
  · simp
  · intro s hs hsu
    have hne : u \ s ≠ ∅ := by
      intro h0
      exact hsu (Finset.Subset.antisymm (Finset.mem_powerset.mp hs)
        (Finset.sdiff_eq_empty_iff_subset.mp h0))
    simp [hne]
  · intro hu; exact absurd (Finset.mem_powerset.mpr Finset.Subset.rfl) hu

/-- Left identity law for `formOne` under `formMul`. -/
lemma formMul_one_left {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E] (β : DiffForm n E) :
    formMul formOne β = β := by
  ext u; simp [formOne, formMul_of0_left]

/-- Right identity law for `formOne` under `formMul`. -/
lemma formMul_one_right {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E] (α : DiffForm n E) :
    formMul α formOne = α := by
  ext u; simp [formOne, formMul_of0_right]

/-- Multiplicativity of the `0`-form embedding `formOf0` into `formMul`. -/
lemma formOf0_mul {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E] (x y : E) :
    (formOf0 (x * y) : DiffForm n E) = formMul (formOf0 x) (formOf0 y) := by
  ext u; rw [formMul_of0_left]; simp [formOf0, Pi.single_apply]

/-- Associativity of the graded wedge product `formMul`. -/
lemma formMul_assoc {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E] (α β γ : DiffForm n E) :
    formMul (formMul α β) γ = formMul α (formMul β γ) := by
  ext u
  simp only [formMul, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, smul_mul_assoc,
    mul_smul_comm, smul_smul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij
    (fun p _ ↦ ⟨p.2, p.1 \ p.2⟩)
    (fun p hp ↦ by
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hp ⊢
      exact ⟨hp.2.trans hp.1, Finset.sdiff_subset_sdiff hp.1 Finset.Subset.rfl⟩)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ by
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hp₁ hp₂
      have hfst : p₁.2 = p₂.2 := congrArg Sigma.fst heq
      have hsnd : p₁.1 \ p₁.2 = p₂.1 \ p₂.2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      have hp1 : p₁.1 = p₂.1 := by
        rw [← Finset.union_sdiff_of_subset hp₁.2, ← Finset.union_sdiff_of_subset hp₂.2, hsnd, hfst]
      exact Sigma.ext hp1 (heq_of_eq hfst))
    (fun q hq ↦ by
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hq
      have hdisj : Disjoint q.1 q.2 :=
        Finset.disjoint_of_subset_right hq.2 Finset.disjoint_sdiff
      refine ⟨⟨q.1 ∪ q.2, q.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_powerset]
        exact ⟨Finset.union_subset hq.1 (hq.2.trans Finset.sdiff_subset), Finset.subset_union_left⟩
      · refine Sigma.ext rfl (heq_of_eq (Finset.union_sdiff_cancel_left hdisj)) )
    (fun p hp ↦ by
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
      have h1 : (u \ p.2) \ (p.1 \ p.2) = u \ p.1 := by
        ext x; simp only [Finset.mem_sdiff]; tauto
      have hdisj1 : Disjoint p.2 (p.1 \ p.2) := Finset.disjoint_sdiff
      have hdisj2 : Disjoint p.2 (u \ p.1) :=
        Finset.disjoint_of_subset_left hp.2 Finset.disjoint_sdiff
      have hdisj3 : Disjoint (p.1 \ p.2) (u \ p.1) :=
        Finset.disjoint_of_subset_left Finset.sdiff_subset Finset.disjoint_sdiff
      have hunion1 : p.2 ∪ (p.1 \ p.2) = p.1 := Finset.union_sdiff_of_subset hp.2
      have hunion2 : (p.1 \ p.2) ∪ (u \ p.1) = u \ p.2 := by
        ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
        exact ⟨fun h ↦ h.elim (fun hx ↦ ⟨hp.1 hx.1, hx.2⟩)
            (fun hx ↦ ⟨hx.1, fun hm ↦ hx.2 (hp.2 hm)⟩),
          fun hx ↦ if h : x ∈ p.1 then Or.inl ⟨h, hx.2⟩ else Or.inr ⟨hx.1, h⟩⟩
      rw [h1, mul_assoc]
      congr 1
      have hass := extSign_assoc hdisj1 hdisj2 hdisj3
      rw [hunion1, hunion2] at hass
      rw [mul_comm (extSign p.1 (u \ p.1)), hass, mul_comm])

/-- Product of homogeneous forms of degrees `p` and `q` is homogeneous of degree `p + q`. -/
lemma isHomogForm_mul {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E] {p q : ℕ}
    {α β : DiffForm n E} (hα : IsHomogForm p α) (hβ : IsHomogForm q β) :
    IsHomogForm (p + q) (formMul α β) := fun u hu ↦ by
  simp only [formMul]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  by_cases hsp : s.card = p
  · have hsd : (u \ s).card ≠ q := by
      have hc := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hs)
      omega
    rw [hβ _ hsd, mul_zero, smul_zero]
  · rw [hα _ hsp, zero_mul, smul_zero]

/-- The `0`-th power `formPow α 0` equals the unit `0`-form `formOne`. -/
lemma formPow_zero {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E] (α : DiffForm n E) :
    formPow α 0 = formOne := rfl

/-- The `1`-st power `formPow α 1` equals `α`. -/
lemma formPow_one {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E] (α : DiffForm n E) :
    formPow α 1 = α := formMul_one_left α

/-- Recursive step `formPow α (k + 1) = formMul (formPow α k) α`. -/
lemma formPow_succ {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E] (α : DiffForm n E) (k : ℕ) :
    formPow α (k + 1) = formMul (formPow α k) α := rfl

/-- Exponent addition law `formPow α (j + k) = formMul (formPow α j) (formPow α k)`. -/
lemma formPow_add {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E] (α : DiffForm n E) (j k : ℕ) :
    formPow α (j + k) = formMul (formPow α j) (formPow α k) := by
  induction k with
  | zero => simp [formPow_zero, formMul_one_right]
  | succ k ih => rw [← Nat.add_assoc, formPow_succ, ih, formPow_succ, formMul_assoc]

/-- Left-multiplied recursive step `formPow α (k + 1) = formMul α (formPow α k)`. -/
lemma formPow_succ' {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E] (α : DiffForm n E) (k : ℕ) :
    formPow α (k + 1) = formMul α (formPow α k) := by
  rw [Nat.add_comm, formPow_add, formPow_one]

/-- The `k`-th power of a degree-`d` homogeneous form is homogeneous of degree `k * d`. -/
lemma isHomogForm_pow {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E] {d : ℕ} {α : DiffForm n E}
    (hα : IsHomogForm d α) : ∀ k : ℕ, IsHomogForm (k * d) (formPow α k)
  | 0 => by simpa [formPow_zero, formOne] using isHomogForm_of0 (1 : E)
  | k + 1 => by
    rw [formPow_succ, Nat.add_mul, one_mul]
    exact isHomogForm_mul (isHomogForm_pow hα k) hα

/-- Exterior differential $d : \Omega(E, n) \to \Omega(E, n)$ induced by `S.deriv`. -/
def SmoothTraceAlg.formDiff {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (α : DiffForm n E) : DiffForm n E :=
  fun u ↦ ∑ a ∈ u, ((-1 : ℂ) ^ ((u.erase a).filter (· < a)).card) • S.deriv a (α (u.erase a))

/-- Coefficient formula for the exterior differential `S.formDiff α` on a subset `u`. -/
lemma SmoothTraceAlg.formDiff_apply {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (α : DiffForm n E) (u : Finset (Fin n)) :
    S.formDiff α u =
      ∑ a ∈ u, ((-1 : ℂ) ^ ((u.erase a).filter (· < a)).card) • S.deriv a (α (u.erase a)) := rfl

/-- The exterior differential `S.formDiff` maps `0` to `0`. -/
lemma SmoothTraceAlg.formDiff_zero {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) : S.formDiff 0 = 0 := by
  ext u; simp [SmoothTraceAlg.formDiff]

/-- Additivity of the exterior differential `S.formDiff`. -/
lemma SmoothTraceAlg.formDiff_add {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (α β : DiffForm n E) :
    S.formDiff (α + β) = S.formDiff α + S.formDiff β := by
  ext u; simp [SmoothTraceAlg.formDiff, smul_add, Finset.sum_add_distrib]

/-- Subtraction compatibility of the exterior differential `S.formDiff`. -/
lemma SmoothTraceAlg.formDiff_sub {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (α β : DiffForm n E) :
    S.formDiff (α - β) = S.formDiff α - S.formDiff β := by
  ext u; simp [SmoothTraceAlg.formDiff, smul_sub, Finset.sum_sub_distrib]

/-- `ℂ`-scalar homogeneity of the exterior differential `S.formDiff`. -/
lemma SmoothTraceAlg.formDiff_smul {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (c : ℂ) (α : DiffForm n E) :
    S.formDiff (c • α) = c • S.formDiff α := by
  ext u
  simp only [SmoothTraceAlg.formDiff, Pi.smul_apply, map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ smul_comm _ _ _

/-- Evaluation of `S.formDiff (formOf0 x)` on a subset `u : Finset (Fin n)`. -/
lemma SmoothTraceAlg.formDiff_of0 {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (x : E) (u : Finset (Fin n)) :
    S.formDiff (formOf0 x) u =
      ∑ a ∈ u, if u.erase a = ∅ then S.deriv a x else 0 := by
  simp only [SmoothTraceAlg.formDiff, formOf0]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : u.erase a = ∅
  · simp [h]
  · simp [h]

/-- On a singleton `{a}`, `S.formDiff (formOf0 x)` recovers `S.deriv a x`. -/
lemma SmoothTraceAlg.formDiff_of0_singleton {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (x : E) (a : Fin n) :
    S.formDiff (formOf0 x) {a} = S.deriv a x := by
  rw [S.formDiff_of0]; simp

/-- The exterior differential annihilates the unit `0`-form `formOne`. -/
lemma SmoothTraceAlg.formDiff_one {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) : S.formDiff formOne = 0 := by
  ext u; simp [formOne, S.formDiff_of0, S.deriv_one]

/-- The exterior differential maps degree-`d` homogeneous forms to degree-`d + 1`. -/
lemma SmoothTraceAlg.isHomogForm_diff {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) {d : ℕ} {α : DiffForm n E} (hα : IsHomogForm d α) :
    IsHomogForm (d + 1) (S.formDiff α) := fun u hu ↦ by
  simp only [SmoothTraceAlg.formDiff]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  have hne : (u.erase a).card ≠ d := by
    have := Finset.card_erase_add_one ha
    omega
  simp [hα _ hne]

/-- Nilpotency `d^2 = 0` of the exterior differential `S.formDiff`. -/
lemma SmoothTraceAlg.formDiff_diff {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (α : DiffForm n E) : S.formDiff (S.formDiff α) = 0 := by
  ext u
  simp only [SmoothTraceAlg.formDiff, Pi.zero_apply, map_sum, map_smul, Finset.smul_sum,
    smul_smul]
  let f : Fin n × Fin n → E := fun p ↦
    ((-1 : ℂ) ^ ((u.erase p.1).filter (· < p.1)).card *
      (-1 : ℂ) ^ (((u.erase p.1).erase p.2).filter (· < p.2)).card) •
        S.deriv p.1 (S.deriv p.2 (α ((u.erase p.1).erase p.2)))
  let P : Finset (Fin n × Fin n) := (u ×ˢ u).filter fun p ↦ p.1 ≠ p.2
  have hsum : ∑ a ∈ u, ∑ b ∈ u.erase a, f (a, b) = ∑ p ∈ P, f p := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun q _ ↦ (q.1, q.2))
      (fun q hq ↦ by
        simp only [Finset.mem_sigma, Finset.mem_erase] at hq
        simp only [P, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hq.1, hq.2.2⟩, hq.2.1.symm⟩)
      (fun q₁ _ q₂ _ heq ↦ Sigma.ext (congrArg Prod.fst heq) (heq_of_eq (congrArg Prod.snd heq)))
      (fun p hp ↦ by
        simp only [P, Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨⟨p.1, p.2⟩, by simp [hp.1.1, hp.1.2, hp.2.symm], rfl⟩)
      (fun _ _ ↦ rfl)
  change ∑ a ∈ u, ∑ b ∈ u.erase a, f (a, b) = 0
  rw [hsum]
  have hswap : ∑ p ∈ P, f p = ∑ p ∈ P, f (p.2, p.1) :=
    Finset.sum_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by
        simp only [P, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩)
      (fun p₁ _ p₂ _ heq ↦ Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
      (fun q hq ↦ by
        simp only [P, Finset.mem_filter, Finset.mem_product] at hq
        exact ⟨(q.2, q.1), by simp [P, hq.1.1, hq.1.2, hq.2.symm], rfl⟩)
      (fun _ _ ↦ rfl)
  have hanti : ∀ p ∈ P, f (p.2, p.1) = -f p := fun ⟨a, b⟩ hp ↦ by
    simp only [P, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨ha, hb⟩, hab⟩ := hp
    simp only [f]
    rw [Finset.erase_right_comm, S.deriv_comm b a, ← neg_smul]
    congr 1
    have h1 : ((u.erase a).filter (· < a)).card =
        (((u.erase a).erase b).filter (· < a)).card + (if b < a then 1 else 0) := by
      have hba : b ∈ u.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
      have heq : u.erase a = insert b ((u.erase a).erase b) := (Finset.insert_erase hba).symm
      conv_lhs => rw [heq, Finset.filter_insert]
      split_ifs with hlt
      · rw [Finset.card_insert_of_notMem (by simp)]
      · simp
    have h2 : ((u.erase b).filter (· < b)).card =
        (((u.erase a).erase b).filter (· < b)).card + (if a < b then 1 else 0) := by
      have hab' : a ∈ u.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
      have heq : u.erase b = insert a ((u.erase a).erase b) := by
        rw [Finset.erase_right_comm, Finset.insert_erase hab']
      conv_lhs => rw [heq, Finset.filter_insert]
      split_ifs with hlt
      · rw [Finset.card_insert_of_notMem (by simp)]
      · simp
    rw [h1, h2]
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · simp [hlt, not_lt.mpr hlt.le, pow_succ]; ring
    · simp [hgt, not_lt.mpr hgt.le, pow_succ]; ring
  have h2 : (2 : ℂ) • (∑ p ∈ P, f p) = 0 := by
    rw [two_smul]
    calc ∑ p ∈ P, f p + ∑ p ∈ P, f p
        = ∑ p ∈ P, f p + ∑ p ∈ P, f (p.2, p.1) := by rw [← hswap]
      _ = ∑ p ∈ P, f p + ∑ p ∈ P, -f p := by rw [Finset.sum_congr rfl hanti]
      _ = ∑ p ∈ P, f p + -∑ p ∈ P, f p := by rw [Finset.sum_neg_distrib]
      _ = 0 := add_neg_cancel _
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  exact (smul_eq_zero.mp h2).resolve_left h2ne

/-- Graded Leibniz rule for `S.formDiff` on a homogeneous form `α` of degree `p`. -/
lemma SmoothTraceAlg.formDiff_mul {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) {p : ℕ} {α : DiffForm n E} (hα : IsHomogForm p α)
    (β : DiffForm n E) :
    S.formDiff (formMul α β) =
      formMul (S.formDiff α) β + ((-1 : ℂ) ^ p) • formMul α (S.formDiff β) := by
  ext u
  simp only [SmoothTraceAlg.formDiff, formMul, Pi.add_apply, Pi.smul_apply, map_sum, map_smul,
    S.deriv_mul, Finset.smul_sum, smul_add, Finset.sum_add_distrib, Finset.sum_mul,
    Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  · rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij
      (fun q _ ↦ ⟨insert q.1 q.2, q.1⟩)
      (fun q hq ↦ by
        simp only [Finset.mem_sigma, Finset.mem_powerset] at hq ⊢
        exact ⟨Finset.insert_subset hq.1 (hq.2.trans (Finset.erase_subset _ _)),
          Finset.mem_insert_self _ _⟩)
      (fun q₁ hq₁ q₂ hq₂ heq ↦ by
        simp only [Finset.mem_sigma, Finset.mem_powerset] at hq₁ hq₂
        have h2 : q₁.1 = q₂.1 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        have h1 : insert q₁.1 q₁.2 = insert q₂.1 q₂.2 := congrArg Sigma.fst heq
        have hq₁_not : q₁.1 ∉ q₁.2 := fun hm ↦ (Finset.mem_erase.mp (hq₁.2 hm)).1 rfl
        have hq₂_not : q₂.1 ∉ q₂.2 := fun hm ↦ (Finset.mem_erase.mp (hq₂.2 hm)).1 rfl
        have hset : q₁.2 = q₂.2 := by
          rw [← Finset.erase_insert hq₁_not, ← Finset.erase_insert hq₂_not, h1, h2]
        exact Sigma.ext h2 (heq_of_eq hset))
      (fun r hr ↦ by
        simp only [Finset.mem_sigma, Finset.mem_powerset] at hr
        refine ⟨⟨r.2, r.1.erase r.2⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_powerset]
          exact ⟨hr.1 hr.2, Finset.erase_subset_erase r.2 hr.1⟩
        · refine Sigma.ext (Finset.insert_erase hr.2) (heq_of_eq rfl))
      (fun q hq ↦ by
        simp only [Finset.mem_sigma, Finset.mem_powerset] at hq
        have hnot : q.1 ∉ q.2 := fun hm ↦ (Finset.mem_erase.mp (hq.2 hm)).1 rfl
        have hsd : u \ insert q.1 q.2 = (u.erase q.1) \ q.2 := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        rw [Finset.erase_insert hnot, hsd]
        congr 1
        rw [extSign_insert_left hnot]
        have hu_split : u.erase q.1 = q.2 ∪ ((u.erase q.1) \ q.2) :=
          (Finset.union_sdiff_of_subset hq.2).symm
        have hdisj : Disjoint q.2 ((u.erase q.1) \ q.2) := Finset.disjoint_sdiff
        have hfilt : ((u.erase q.1).filter (· < q.1)).card =
            (q.2.filter (· < q.1)).card + (((u.erase q.1) \ q.2).filter (· < q.1)).card := by
          conv_lhs => rw [hu_split, Finset.filter_union]
          exact Finset.card_union_of_disjoint
            (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj)
        rw [hfilt, pow_add]; ring)
  · rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij
      (fun q _ ↦ ⟨q.2, q.1⟩)
      (fun q hq ↦ by
        simp only [Finset.mem_sigma, Finset.mem_powerset] at hq ⊢
        have hnot : q.1 ∉ q.2 := fun hm ↦ (Finset.mem_erase.mp (hq.2 hm)).1 rfl
        exact ⟨hq.2.trans (Finset.erase_subset _ _), Finset.mem_sdiff.mpr ⟨hq.1, hnot⟩⟩)
      (fun q₁ _ q₂ _ heq ↦
        Sigma.ext (eq_of_heq (Sigma.mk.inj_iff.mp heq).2) (heq_of_eq (congrArg Sigma.fst heq)))
      (fun r hr ↦ by
        simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_sdiff] at hr
        refine ⟨⟨r.2, r.1⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_powerset]
        exact ⟨hr.2.1, fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hr.2.2 (h ▸ hx), hr.1 hx⟩⟩)
      (fun q hq ↦ by
        simp only [Finset.mem_sigma, Finset.mem_powerset] at hq
        have hnot : q.1 ∉ q.2 := fun hm ↦ (Finset.mem_erase.mp (hq.2 hm)).1 rfl
        have hsd : (u \ q.2).erase q.1 = (u.erase q.1) \ q.2 := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
        rw [hsd]
        by_cases hcard : q.2.card = p
        · congr 1
          have hsd_ins : u \ q.2 = insert q.1 ((u.erase q.1) \ q.2) := by
            rw [← hsd, Finset.insert_erase (Finset.mem_sdiff.mpr ⟨hq.1, hnot⟩)]
          have hnot' : q.1 ∉ (u.erase q.1) \ q.2 := by simp
          rw [hsd_ins, extSign_insert_right q.2 hnot']
          have hu_split : u.erase q.1 = q.2 ∪ ((u.erase q.1) \ q.2) :=
            (Finset.union_sdiff_of_subset hq.2).symm
          have hdisj : Disjoint q.2 ((u.erase q.1) \ q.2) := Finset.disjoint_sdiff
          have hfilt : ((u.erase q.1).filter (· < q.1)).card =
              (q.2.filter (· < q.1)).card + (((u.erase q.1) \ q.2).filter (· < q.1)).card := by
            conv_lhs => rw [hu_split, Finset.filter_union]
            exact Finset.card_union_of_disjoint
              (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj)
          have hq2_split : (q.2.filter (· < q.1)).card + (q.2.filter (q.1 < ·)).card = p := by
            rw [← Finset.card_union_of_disjoint]
            · have huq : q.2.filter (· < q.1) ∪ q.2.filter (q.1 < ·) = q.2 := by
                ext x; simp only [Finset.mem_union, Finset.mem_filter]
                refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
                have hne : x ≠ q.1 := fun h ↦ hnot (h ▸ hx)
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · exact Or.inl ⟨hx, hlt⟩
                · exact Or.inr ⟨hx, hgt⟩
              rw [huq, hcard]
            · refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦
                lt_asymm (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
          rw [hfilt, ← hq2_split, pow_add, pow_add]
          have hsq : ((-1 : ℂ) ^ (q.2.filter (q.1 < ·)).card) *
              ((-1 : ℂ) ^ (q.2.filter (q.1 < ·)).card) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
          linear_combination
            ((-1 : ℂ) ^ (q.2.filter (· < q.1)).card *
              (-1 : ℂ) ^ (((u.erase q.1) \ q.2).filter (· < q.1)).card *
              extSign q.2 ((u.erase q.1) \ q.2)) * hsq.symm
        · rw [hα q.2 hcard, zero_mul, smul_zero, smul_zero])

/-- Every wedge power `(d x)^k` of an exact `1`-form `S.formDiff (formOf0 x)` is closed. -/
lemma SmoothTraceAlg.formDiff_pow_diff {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (x : E) : ∀ k : ℕ,
    S.formDiff (formPow (S.formDiff (formOf0 x)) k) = 0
  | 0 => S.formDiff_one
  | k + 1 => by
    rw [formPow_succ, S.formDiff_mul (isHomogForm_pow (S.isHomogForm_diff (isHomogForm_of0 x)) k),
      S.formDiff_pow_diff x k, S.formDiff_diff, formMul_zero_left, formMul_zero_right,
      smul_zero, add_zero]

private lemma filter_lt_add_filter_gt_card {n : ℕ} {s : Finset (Fin n)} {a : Fin n} (ha : a ∉ s) :
    (s.filter (· < a)).card + (s.filter (a < ·)).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x; simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
    have hne : x ≠ a := fun h ↦ ha (h ▸ hx)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨hx, hlt⟩
    · exact Or.inr ⟨hx, hgt⟩
  · refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      lt_asymm (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2

/-- Graded Leibniz rule for `formContr a` on a homogeneous form `α` of degree `p`. -/
lemma formContr_mul {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E] (a : Fin n)
    {p : ℕ} {α : DiffForm n E} (hα : IsHomogForm p α) (β : DiffForm n E) :
    formContr a (formMul α β) =
      formMul (formContr a α) β + ((-1 : ℂ) ^ p) • formMul α (formContr a β) := by
  ext u
  simp only [formContr_apply, formMul, Pi.add_apply, Pi.smul_apply, Finset.smul_sum]
  by_cases ha : a ∈ u
  · simp only [ha, ↓reduceIte]
    have h1 : ∑ s ∈ u.powerset, extSign s (u \ s) •
        ((if a ∈ s then 0 else ((-1 : ℂ) ^ (s.filter (· < a)).card) • α (insert a s)) *
          β (u \ s)) =
        ∑ s ∈ u.powerset.filter (a ∉ ·),
          (extSign s (u \ s) * (-1 : ℂ) ^ (s.filter (· < a)).card) •
            (α (insert a s) * β (u \ s)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs <;> simp [smul_smul]
    have h2 : ∑ s ∈ u.powerset, ((-1 : ℂ) ^ p) • extSign s (u \ s) •
        (α s * if a ∈ u \ s then 0
          else ((-1 : ℂ) ^ ((u \ s).filter (· < a)).card) • β (insert a (u \ s))) =
        ∑ s ∈ u.powerset.filter (a ∈ ·),
          ((-1 : ℂ) ^ p * extSign s (u \ s) * (-1 : ℂ) ^ ((u \ s).filter (· < a)).card) •
            (α s * β (insert a (u \ s))) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hiff : a ∈ u \ s ↔ a ∉ s := by simp [ha]
      by_cases has : a ∈ s
      · have hnsd : a ∉ u \ s := by simp [has]
        simp [has, hnsd, smul_smul, mul_assoc]
      · have hsd : a ∈ u \ s := hiff.mpr has
        simp [has, hsd]
    rw [h1, h2]
    have hbij : ∑ s ∈ u.powerset.filter (a ∈ ·),
        ((-1 : ℂ) ^ p * extSign s (u \ s) * (-1 : ℂ) ^ ((u \ s).filter (· < a)).card) •
          (α s * β (insert a (u \ s))) =
        ∑ s ∈ u.powerset.filter (a ∉ ·),
          -((extSign s (u \ s) * (-1 : ℂ) ^ (s.filter (· < a)).card) •
            (α (insert a s) * β (u \ s))) := by
      refine (Finset.sum_bij (fun s _ ↦ insert a s)
        (fun s hs ↦ by
          simp only [Finset.mem_filter, Finset.mem_powerset] at hs ⊢
          exact ⟨Finset.insert_subset ha hs.1, Finset.mem_insert_self a s⟩)
        (fun s₁ hs₁ s₂ hs₂ heq ↦ by
          simp only [Finset.mem_filter] at hs₁ hs₂
          rw [← Finset.erase_insert hs₁.2, ← Finset.erase_insert hs₂.2, heq])
        (fun r hr ↦ by
          simp only [Finset.mem_filter, Finset.mem_powerset] at hr
          exact ⟨r.erase a,
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset a r).trans hr.1),
              Finset.notMem_erase a r⟩,
            Finset.insert_erase hr.2⟩)
        (fun s hs ↦ ?_)).symm
      simp only [Finset.mem_filter, Finset.mem_powerset] at hs
      have hsd_eq : u \ insert a s = (u \ s).erase a := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
      have hsd_ins : insert a (u \ insert a s) = u \ s := by
        rw [hsd_eq, Finset.insert_erase (Finset.mem_sdiff.mpr ⟨ha, hs.2⟩)]
      rw [hsd_ins]
      by_cases hcard : (insert a s).card = p
      · rw [← neg_smul]
        congr 1
        have hs_card : s.card + 1 = p := by rwa [Finset.card_insert_of_notMem hs.2] at hcard
        have hnot' : a ∉ u \ insert a s := by simp
        rw [extSign_insert_left hs.2,
          show u \ s = insert a (u \ insert a s) from hsd_ins.symm,
          extSign_insert_right s hnot']
        rw [← hs_card, pow_succ, ← filter_lt_add_filter_gt_card hs.2, pow_add]
        have hsq1 : (-1 : ℂ) ^ ((u \ insert a s).filter (· < a)).card *
            (-1 : ℂ) ^ ((u \ insert a s).filter (· < a)).card = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        have hsq2 : (-1 : ℂ) ^ (s.filter (· < a)).card *
            (-1 : ℂ) ^ (s.filter (· < a)).card = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        have h1' : (-1 : ℂ) ^ (s.filter (· < a)).card * (-1 : ℂ) ^ (s.filter (a < ·)).card *
            (-1 : ℂ) * ((-1 : ℂ) ^ ((u \ insert a s).filter (· < a)).card *
              extSign s (u \ insert a s)) *
            (-1 : ℂ) ^ ((u \ insert a s).filter (· < a)).card =
            -((-1 : ℂ) ^ (s.filter (a < ·)).card * extSign s (u \ insert a s) *
              (-1 : ℂ) ^ (s.filter (· < a)).card) := by
          calc _ = -((-1 : ℂ) ^ (s.filter (a < ·)).card * extSign s (u \ insert a s) *
                (-1 : ℂ) ^ (s.filter (· < a)).card) *
                ((-1 : ℂ) ^ ((u \ insert a s).filter (· < a)).card *
                  (-1 : ℂ) ^ ((u \ insert a s).filter (· < a)).card) := by ring
            _ = _ := by rw [hsq1, mul_one]
        exact h1'.symm
      · rw [hα _ hcard, zero_mul, smul_zero, smul_zero, neg_zero]
    rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]
  · simp only [ha, ↓reduceIte]
    have hsplit : (insert a u).powerset =
        (insert a u).powerset.filter (a ∈ ·) ∪ (insert a u).powerset.filter (a ∉ ·) := by
      ext s; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint ((insert a u).powerset.filter (a ∈ ·))
        ((insert a u).powerset.filter (a ∉ ·)) := by
      refine Finset.disjoint_left.mpr fun s h1 h2 ↦
        (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [hsplit, Finset.sum_union hdisj]
    congr 1
    · refine (Finset.sum_bij (fun s _ ↦ insert a s)
        (fun s hs ↦ by
          simp only [Finset.mem_powerset] at hs
          simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.insert_subset_insert a hs, Finset.mem_insert_self a s⟩)
        (fun s₁ hs₁ s₂ hs₂ heq ↦ by
          have h1 : a ∉ s₁ := fun h ↦ ha (Finset.mem_powerset.mp hs₁ h)
          have h2 : a ∉ s₂ := fun h ↦ ha (Finset.mem_powerset.mp hs₂ h)
          rw [← Finset.erase_insert h1, ← Finset.erase_insert h2, heq])
        (fun r hr ↦ by
          simp only [Finset.mem_filter, Finset.mem_powerset] at hr
          refine ⟨r.erase a, Finset.mem_powerset.mpr fun x hx ↦ ?_, Finset.insert_erase hr.2⟩
          obtain ⟨hxa, hxr⟩ := Finset.mem_erase.mp hx
          exact (Finset.mem_insert.mp (hr.1 hxr)).resolve_left hxa)
        (fun s hs ↦ ?_)).symm
      have hnot : a ∉ s := fun h ↦ ha (Finset.mem_powerset.mp hs h)
      have hsd : insert a u \ insert a s = u \ s := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hxu, hn⟩
          · exact absurd (Or.inl rfl) hn
          · exact ⟨hxu, fun hxs ↦ hn (Or.inr hxs)⟩
        · rintro ⟨hxu, hxs⟩
          exact ⟨Or.inr hxu, fun h ↦ h.elim (fun hxa ↦ ha (hxa ▸ hxu)) hxs⟩
      simp only [hnot, ↓reduceIte, smul_mul_assoc, smul_smul, hsd]
      congr 1
      rw [extSign_insert_left hnot]
      have hu_split : u = s ∪ (u \ s) :=
        (Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hs)).symm
      have hfilt : (u.filter (· < a)).card =
          (s.filter (· < a)).card + ((u \ s).filter (· < a)).card := by
        conv_lhs => rw [hu_split, Finset.filter_union]
        exact Finset.card_union_of_disjoint
          (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            Finset.disjoint_sdiff)
      rw [hfilt, pow_add]
      have hsq : (-1 : ℂ) ^ ((u \ s).filter (· < a)).card *
          (-1 : ℂ) ^ ((u \ s).filter (· < a)).card = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      calc extSign s (u \ s) * (-1 : ℂ) ^ (s.filter (· < a)).card =
            ((-1 : ℂ) ^ (s.filter (· < a)).card * extSign s (u \ s)) *
              ((-1 : ℂ) ^ ((u \ s).filter (· < a)).card *
                (-1 : ℂ) ^ ((u \ s).filter (· < a)).card) := by rw [hsq, mul_one]; ring
        _ = _ := by ring
    · refine (Finset.sum_bij (fun s _ ↦ s)
        (fun s hs ↦ by
          simp only [Finset.mem_powerset] at hs
          simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨hs.trans (Finset.subset_insert a u), fun h ↦ ha (hs h)⟩)
        (fun _ _ _ _ h ↦ h)
        (fun r hr ↦ by
          simp only [Finset.mem_filter, Finset.mem_powerset] at hr
          refine ⟨r, Finset.mem_powerset.mpr fun x hx ↦
            (Finset.mem_insert.mp (hr.1 hx)).resolve_left (fun h ↦ hr.2 (h ▸ hx)), rfl⟩)
        (fun s hs ↦ ?_)).symm
      have hnot : a ∉ s := fun h ↦ ha (Finset.mem_powerset.mp hs h)
      have hnot_sd : a ∉ u \ s := fun h ↦ ha (Finset.mem_sdiff.mp h).1
      have hsd : insert a u \ s = insert a (u \ s) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hxu, hxs⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxu, hxs⟩
        · rintro (rfl | ⟨hxu, hxs⟩)
          · exact ⟨Or.inl rfl, hnot⟩
          · exact ⟨Or.inr hxu, hxs⟩
      simp only [hnot_sd, ↓reduceIte, mul_smul_comm, smul_smul, hsd]
      by_cases hcard : s.card = p
      · congr 1
        rw [extSign_insert_right s hnot_sd]
        have hu_split : u = s ∪ (u \ s) :=
          (Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hs)).symm
        have hfilt : (u.filter (· < a)).card =
            (s.filter (· < a)).card + ((u \ s).filter (· < a)).card := by
          conv_lhs => rw [hu_split, Finset.filter_union]
          exact Finset.card_union_of_disjoint
            (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
              Finset.disjoint_sdiff)
        rw [hfilt, ← hcard, ← filter_lt_add_filter_gt_card hnot, pow_add, pow_add]
        ring
      · rw [hα s hcard, zero_mul, smul_zero, smul_zero]

/-- Contracting any `0`-form `formOf0 x` along `a : Fin n` yields `0`. -/
lemma formContr_of0 {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E] (a : Fin n) (x : E) :
    formContr a (formOf0 (n := n) x) = 0 := by
  ext t
  simp only [formContr_apply, formOf0, Pi.zero_apply]
  split_ifs with ht
  · rfl
  · have hne : insert a t ≠ ∅ := Finset.insert_ne_empty a t
    simp [hne]

/-- Contraction of `S.formDiff (formOf0 x)` along `a` equals `formOf0 (S.deriv a x)`. -/
lemma SmoothTraceAlg.formContr_diff_of0 {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (a : Fin n) (x : E) :
    formContr a (S.formDiff (formOf0 x)) = formOf0 (S.deriv a x) := by
  ext t
  simp only [formContr_apply, formOf0]
  by_cases ht : t = ∅
  · subst ht
    simp only [Finset.notMem_empty, ↓reduceIte, Finset.filter_empty, Finset.card_empty,
      pow_zero, one_smul, Pi.single_eq_same]
    exact S.formDiff_of0_singleton x a
  · simp only [Pi.single_apply, ht, ↓reduceIte]
    split_ifs with hat
    · rfl
    · have hne : (insert a t).card ≠ 1 := by
        rw [Finset.card_insert_of_notMem hat]
        have hpos : 0 < t.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ht)
        omega
      have hz : S.formDiff (formOf0 x) (insert a t) = 0 :=
        S.isHomogForm_diff (isHomogForm_of0 x) (insert a t) hne
      change _ • S.formDiff (formOf0 x) (insert a t) = 0
      rw [hz, smul_zero]

/-- Trace applied coefficientwise to a differential form: `DiffForm n E → ExtForm n`. -/
def SmoothTraceAlg.formTr {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (α : DiffForm n E) : ExtForm n :=
  fun u ↦ S.tr (α u)

/-- Coefficientwise evaluation of the graded form trace `S.formTr α` on `u`. -/
lemma SmoothTraceAlg.formTr_apply {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (α : DiffForm n E) (u : Finset (Fin n)) :
    S.formTr α u = S.tr (α u) := rfl

/-- The graded form trace `S.formTr` maps `0` to `0`. -/
@[simp] lemma SmoothTraceAlg.formTr_zero {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) : S.formTr 0 = 0 := by
  ext u; simp [SmoothTraceAlg.formTr]

/-- Additivity of the graded form trace `S.formTr`. -/
lemma SmoothTraceAlg.formTr_add {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (α β : DiffForm n E) :
    S.formTr (α + β) = S.formTr α + S.formTr β := by
  ext u; simp [SmoothTraceAlg.formTr]

/-- Subtraction compatibility of the graded form trace `S.formTr`. -/
lemma SmoothTraceAlg.formTr_sub {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (α β : DiffForm n E) :
    S.formTr (α - β) = S.formTr α - S.formTr β := by
  ext u; simp [SmoothTraceAlg.formTr]

/-- `ℂ`-scalar homogeneity of the graded form trace `S.formTr`. -/
lemma SmoothTraceAlg.formTr_smul {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (c : ℂ) (α : DiffForm n E) :
    S.formTr (c • α) = c • S.formTr α := by
  ext u; simp [SmoothTraceAlg.formTr]

/-- Finite-sum additivity of the graded form trace `S.formTr`. -/
lemma SmoothTraceAlg.formTr_sum {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E] {ι : Type*}
    (S : SmoothTraceAlg n E) (I : Finset ι) (f : ι → DiffForm n E) :
    S.formTr (∑ i ∈ I, f i) = ∑ i ∈ I, S.formTr (f i) := by
  ext u; simp [SmoothTraceAlg.formTr, Finset.sum_apply]

/-- Closedness `τ_Ω ∘ d = 0` of the graded form trace `S.formTr`. -/
lemma SmoothTraceAlg.formTr_diff {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (α : DiffForm n E) : S.formTr (S.formDiff α) = 0 := by
  ext u
  simp only [SmoothTraceAlg.formTr, SmoothTraceAlg.formDiff, map_sum, map_smul, Pi.zero_apply]
  exact Finset.sum_eq_zero fun a _ ↦ by rw [S.tr_deriv, smul_zero]

/-- The graded form trace `S.formTr` commutes with contraction along `a : Fin n`. -/
lemma SmoothTraceAlg.formTr_contr {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (a : Fin n) (α : DiffForm n E) :
    extContr a (S.formTr α) = S.formTr (formContr a α) :=
  formContr_map S.tr a α

/-- Graded cyclicity of `S.formTr` for homogeneous forms `α` (degree `p`) and `β` (degree `q`). -/
lemma SmoothTraceAlg.formTr_mul_comm {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) {p q : ℕ} {α β : DiffForm n E}
    (hα : IsHomogForm p α) (hβ : IsHomogForm q β) :
    S.formTr (formMul α β) = ((-1 : ℂ) ^ (p * q)) • S.formTr (formMul β α) := by
  ext u
  simp only [SmoothTraceAlg.formTr, formMul, Pi.smul_apply, smul_eq_mul, map_sum, map_smul,
    Finset.mul_sum]
  refine Finset.sum_bij (fun s _ ↦ u \ s)
    (fun s _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset)
    (fun s₁ hs₁ s₂ hs₂ heq ↦ by
      rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hs₁),
        ← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hs₂), heq])
    (fun t ht ↦ ⟨u \ t, Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp ht)⟩)
    (fun s hs ↦ ?_)
  have hs_sub : s ⊆ u := Finset.mem_powerset.mp hs
  rw [Finset.sdiff_sdiff_eq_self hs_sub]
  by_cases hsp : s.card = p
  · by_cases hsq : (u \ s).card = q
    · rw [S.tr_mul_comm (α s) (β (u \ s))]
      have hcomm := extSign_comm (s := u \ s) (t := s) Finset.disjoint_sdiff.symm
      rw [hsp, hsq, mul_comm q p] at hcomm
      rw [hcomm]; ring
    · rw [hβ _ hsq, mul_zero, zero_mul, map_zero, mul_zero, mul_zero, mul_zero]
  · rw [hα _ hsp, zero_mul, mul_zero, map_zero, mul_zero, mul_zero, mul_zero]

/-- Degree-`2r` component of the algebraic Chern character of `p : E`:
$\mathrm{ch}_r(p) = \frac{(2\pi i)^r}{r!} \tau_\Omega(p \cdot (dp)^{2r})$. -/
noncomputable def SmoothTraceAlg.chernDeg {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (r : ℕ) (p : E) : ExtForm n :=
  ((2 * Real.pi * Complex.I) ^ r / (r.factorial : ℂ)) •
    S.formTr (formMul (formOf0 p) (formPow (S.formDiff (formOf0 p)) (2 * r)))

/-- Definitional unfolding of the degree-`2r` Chern component `S.chernDeg r p`. -/
lemma SmoothTraceAlg.chernDeg_def {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (r : ℕ) (p : E) :
    S.chernDeg r p = ((2 * Real.pi * Complex.I) ^ r / (r.factorial : ℂ)) •
      S.formTr (formMul (formOf0 p) (formPow (S.formDiff (formOf0 p)) (2 * r))) := rfl

/-- Total algebraic Chern character
$\mathrm{ch}(p) = \sum_{r=0}^{\lfloor n/2 \rfloor} \mathrm{ch}_r(p)$. -/
noncomputable def SmoothTraceAlg.chernChar {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (p : E) : ExtForm n :=
  ∑ r ∈ Finset.range (n / 2 + 1), S.chernDeg r p

/-- Definitional unfolding of the total algebraic Chern character `S.chernChar p`. -/
lemma SmoothTraceAlg.chernChar_def {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (p : E) :
    S.chernChar p = ∑ r ∈ Finset.range (n / 2 + 1), S.chernDeg r p := rfl

/-- The degree-`2r` Chern component `S.chernDeg r p` vanishes on subsets of size `≠ 2 * r`. -/
lemma SmoothTraceAlg.chernDeg_eq_zero_of_ne_card {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (r : ℕ) (p : E) {u : Finset (Fin n)} (hu : u.card ≠ 2 * r) :
    S.chernDeg r p u = 0 := by
  simp only [SmoothTraceAlg.chernDeg, Pi.smul_apply, smul_eq_mul, SmoothTraceAlg.formTr]
  have hh : IsHomogForm (2 * r)
      (formMul (formOf0 p) (formPow (S.formDiff (formOf0 p)) (2 * r))) := by
    simpa using isHomogForm_mul (isHomogForm_of0 p)
      (isHomogForm_pow (S.isHomogForm_diff (isHomogForm_of0 p)) (2 * r))
  rw [hh u hu, map_zero, mul_zero]

/-- The degree-`0` Chern component evaluated at `∅` equals `S.tr p`. -/
lemma SmoothTraceAlg.chernDeg_zero_empty {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (p : E) :
    S.chernDeg 0 p ∅ = S.tr p := by
  simp [SmoothTraceAlg.chernDeg, SmoothTraceAlg.formTr, formPow_zero, formMul_one_right, formOf0]

/-- The total Chern character `S.chernChar p` evaluated at `∅` equals `S.tr p`. -/
lemma SmoothTraceAlg.chernChar_empty {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (p : E) :
    S.chernChar p ∅ = S.tr p := by
  rw [SmoothTraceAlg.chernChar, Finset.sum_apply, Finset.sum_eq_single 0]
  · exact S.chernDeg_zero_empty p
  · intro r _ hr
    exact S.chernDeg_eq_zero_of_ne_card r p (by simp [hr])
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

/-- On a subset of even size `2 * r`, `S.chernChar p` reduces to `S.chernDeg r p`. -/
lemma SmoothTraceAlg.chernChar_apply_of_card {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (p : E) {u : Finset (Fin n)} {r : ℕ} (hu : u.card = 2 * r) :
    S.chernChar p u = S.chernDeg r p u := by
  have hr_lt : r < n / 2 + 1 := by
    have hle : u.card ≤ n := by simpa using u.card_le_univ
    omega
  rw [SmoothTraceAlg.chernChar, Finset.sum_apply, Finset.sum_eq_single r]
  · intro k _ hkr
    exact S.chernDeg_eq_zero_of_ne_card k p (by omega)
  · intro hr; exact absurd (Finset.mem_range.mpr hr_lt) hr

/-- The total Chern character `S.chernChar p` vanishes on every subset of odd cardinality. -/
lemma SmoothTraceAlg.chernChar_odd {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (p : E) {u : Finset (Fin n)} (hu : Odd u.card) :
    S.chernChar p u = 0 := by
  rw [SmoothTraceAlg.chernChar, Finset.sum_apply]
  refine Finset.sum_eq_zero fun r _ ↦ S.chernDeg_eq_zero_of_ne_card r p ?_
  obtain ⟨k, hk⟩ := hu
  omega

/-- Every Chern character component `S.chernDeg r 0` of `0 : E` vanishes. -/
lemma SmoothTraceAlg.chernDeg_zero_elem {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (r : ℕ) : S.chernDeg r 0 = 0 := by
  ext u
  simp [SmoothTraceAlg.chernDeg, formOf0_zero, formMul_zero_left]

/-- The total algebraic Chern character `S.chernChar 0` of `0 : E` vanishes. -/
lemma SmoothTraceAlg.chernChar_zero_elem {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) : S.chernChar 0 = 0 := by
  ext u; simp [SmoothTraceAlg.chernChar, S.chernDeg_zero_elem]

/-- Functoriality of `chernDeg` along a `ℂ`-algebra homomorphism intertwining derivations and
trace. -/
lemma SmoothTraceAlg.chernDeg_map {n : ℕ} {E F : Type*} [Ring E] [Algebra ℂ E]
    [Ring F] [Algebra ℂ F] (SE : SmoothTraceAlg n E) (SF : SmoothTraceAlg n F)
    (φ : E →ₐ[ℂ] F)
    (hderiv : ∀ a x, SF.deriv a (φ x) = φ (SE.deriv a x))
    (htr : ∀ x, SF.tr (φ x) = SE.tr x) (r : ℕ) (p : E) :
    SF.chernDeg r (φ p) = SE.chernDeg r p := by
  have hmul : ∀ α β : DiffForm n E,
      formMul (fun u ↦ φ (α u)) (fun u ↦ φ (β u)) = fun u ↦ φ (formMul α β u) := fun α β ↦ by
    ext u; simp [formMul, map_sum, map_smul, map_mul]
  have hof0 : ∀ x : E, formOf0 (n := n) (φ x) = fun u ↦ φ (formOf0 x u) := fun x ↦ by
    ext u; simp [formOf0, Pi.single_apply]; split_ifs <;> simp
  have hdiff : ∀ α : DiffForm n E,
      SF.formDiff (fun u ↦ φ (α u)) = fun u ↦ φ (SE.formDiff α u) := fun α ↦ by
    ext u; simp [SmoothTraceAlg.formDiff, map_sum, map_smul, hderiv]
  have hpow : ∀ (α : DiffForm n E) (k : ℕ),
      formPow (fun u ↦ φ (α u)) k = fun u ↦ φ (formPow α k u) := fun α k ↦ by
    induction k with
    | zero => ext u; simp only [formPow_zero, formOne]; rw [← map_one φ, hof0 1]
    | succ k ih => rw [formPow_succ, ih, hmul, ← formPow_succ]
  ext u
  simp only [SmoothTraceAlg.chernDeg, Pi.smul_apply, smul_eq_mul, SmoothTraceAlg.formTr]
  rw [hof0 p, hdiff, hpow, hmul, htr]

/-- Functoriality of `chernChar` along a `ℂ`-algebra homomorphism intertwining derivations and
trace. -/
lemma SmoothTraceAlg.chernChar_map {n : ℕ} {E F : Type*} [Ring E] [Algebra ℂ E]
    [Ring F] [Algebra ℂ F] (SE : SmoothTraceAlg n E) (SF : SmoothTraceAlg n F)
    (φ : E →ₐ[ℂ] F)
    (hderiv : ∀ a x, SF.deriv a (φ x) = φ (SE.deriv a x))
    (htr : ∀ x, SF.tr (φ x) = SE.tr x) (p : E) :
    SF.chernChar (φ p) = SE.chernChar p := by
  simp only [SmoothTraceAlg.chernChar]
  exact Finset.sum_congr rfl fun r _ ↦ chernDeg_map SE SF φ hderiv htr r p

/-- Zero-derivation `SmoothTraceAlg n ℂ` with identity trace on `ℂ`. -/
def SmoothTraceAlg.complexZeroDeriv (n : ℕ) : SmoothTraceAlg n ℂ where
  deriv _ := 0
  deriv_mul _ _ _ := by simp
  deriv_comm _ _ _ := rfl
  tr := LinearMap.id
  tr_mul_comm x y := mul_comm x y
  tr_deriv _ _ := rfl

/-- Each derivation of `SmoothTraceAlg.complexZeroDeriv n` is zero. -/
@[simp] lemma SmoothTraceAlg.complexZeroDeriv_deriv (n : ℕ) (a : Fin n) :
    (SmoothTraceAlg.complexZeroDeriv n).deriv a = 0 := rfl

/-- The trace of `SmoothTraceAlg.complexZeroDeriv n` is `LinearMap.id`. -/
@[simp] lemma SmoothTraceAlg.complexZeroDeriv_tr (n : ℕ) :
    (SmoothTraceAlg.complexZeroDeriv n).tr = LinearMap.id := rfl

/-- Non-vacuity and non-tautology witness on the nontrivial algebra `ℂ`:
`SmoothTraceAlg.complexZeroDeriv 2` has a degree-`0` homogeneous unit form `formOne` that is not
homogeneous of degree `1`, and achieves `chernDeg 0 1 ∅ = 1` and `chernChar 1 ∅ = 1`. -/
lemma SmoothTraceAlg.exists_nontrivial_witness :
    ∃ (S : SmoothTraceAlg 2 ℂ),
      IsHomogForm 0 (formOne : DiffForm 2 ℂ) ∧
      ¬ IsHomogForm 1 (formOne : DiffForm 2 ℂ) ∧
      S.chernDeg 0 1 ∅ = 1 ∧ S.chernChar 1 ∅ = 1 := by
  refine ⟨SmoothTraceAlg.complexZeroDeriv 2, isHomogForm_of0 (1 : ℂ), ?_, ?_, ?_⟩
  · intro h1
    have h0 : (formOne : DiffForm 2 ℂ) ∅ = 0 := h1 ∅ (by simp)
    simp [formOne, formOf0] at h0
  · simp [SmoothTraceAlg.chernDeg_zero_empty]
  · simp [SmoothTraceAlg.chernChar_empty]

end SmoothTraceAlgebra

end CStarAlgebra
