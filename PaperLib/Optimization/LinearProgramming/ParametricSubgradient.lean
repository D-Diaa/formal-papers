module

public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Parametric Right-Hand-Side Linear Programming Value Functions and Supergradients

Duality, effective domains, concavity, and exact supergradient characterizations for parametric
right-hand-side linear programs $\max \{c^\top z : A z \le B x + b,\; z \ge 0\}$
($z \in K^\ell$, $x \in K^m$):

1. **Parametric primal–dual predicates and effective domain**:
   `LinearProgramming.ParamLPPrimalFeasible`, `LinearProgramming.ParamLPPrimalOptimal`,
   `LinearProgramming.ParamLPDualFeasible`, `LinearProgramming.ParamLPDualOptimal`, and
   `LinearProgramming.ParamLPDomain`, with `_def`, `_iff`, projection APIs,
   and bridges to `PaperLib.Optimization.LinearProgramming.StrongDuality`.
2. **Weak duality, complementary slackness, and strong duality**:
   `LinearProgramming.paramLP_weak_duality`,
   `LinearProgramming.paramLP_complementary_slackness_iff`,
   `LinearProgramming.exists_paramLPPrimalOptimal_and_dualOptimal_of_mem_domain`,
   `LinearProgramming.mem_paramLPDomain_iff_exists_feasible_and_dualFeasible`, and
   `LinearProgramming.convex_paramLPDomain`.
3. **Real optimal value function and concavity**:
   `LinearProgramming.paramLPValue`, `LinearProgramming.paramLPValue_def`,
   `LinearProgramming.ParamLPPrimalOptimal.dotProduct_eq_paramLPValue`,
   `LinearProgramming.ParamLPDualOptimal.dotProduct_eq_paramLPValue`, and
   `LinearProgramming.concaveOn_paramLPValue`.
4. **Exact supergradient characterization and specializations**:
   `LinearProgramming.mem_supergrad_paramLPValue_iff`,
   `LinearProgramming.mem_supergrad_paramLPValue_euclideanSpace_iff`,
   `LinearProgramming.neg_mem_subdifferential_neg_paramLPValue_iff`, and nonnegative-orthant
   specializations.

## Main declarations

- `LinearProgramming.ParamLPPrimalFeasible`, `LinearProgramming.ParamLPPrimalOptimal`,
  `LinearProgramming.ParamLPDualFeasible`, `LinearProgramming.ParamLPDualOptimal`,
  `LinearProgramming.ParamLPDomain`, `LinearProgramming.paramLPValue`.
- `LinearProgramming.paramLP_weak_duality`,
  `LinearProgramming.paramLP_complementary_slackness_iff`,
  `LinearProgramming.isParamLPPrimalOptimal_of_complementary_slackness`,
  `LinearProgramming.isParamLPDualOptimal_of_complementary_slackness`,
  `LinearProgramming.paramLP_optimality_of_feasible_eq`,
  `LinearProgramming.mem_paramLPDomain_of_feasible_of_dualFeasible`,
  `LinearProgramming.exists_paramLPPrimalOptimal_and_dualOptimal_of_mem_domain`,
  `LinearProgramming.mem_paramLPDomain_iff_exists_feasible_and_dualFeasible`,
  `LinearProgramming.convex_paramLPDomain`, `LinearProgramming.concaveOn_paramLPValue`.
- `LinearProgramming.mem_supergrad_paramLPValue_iff`,
  `LinearProgramming.mem_supergrad_paramLPValue_euclideanSpace_iff`,
  `LinearProgramming.neg_mem_subdifferential_neg_paramLPValue_iff`,
  `LinearProgramming.nonnegOrthant_subset_paramLPDomain`,
  `LinearProgramming.paramLPDomain_eq_nonnegOrthant_of_nonneg`,
  `LinearProgramming.mem_orthantSupergrad_paramLPValue_iff`.
-/

public section

open scoped InnerProductSpace Matrix

namespace LinearProgramming

/-! ### 1. Parametric LP definitions, effective domain, and strong duality -/

section PrimalDefs
variable {k l m R : Type*} [Fintype l] [Fintype m] [CommSemiring R] [PartialOrder R]

/-- Primal feasibility for `max {c ⬝ᵥ z | A *ᵥ z ≤ B *ᵥ x + b, z ≥ 0}`. -/
@[expose]
def ParamLPPrimalFeasible (A : Matrix k l R) (B : Matrix k m R) (b : k → R)
    (x : m → R) (z : l → R) : Prop := (∀ j, (A *ᵥ z) j ≤ (B *ᵥ x + b) j) ∧ ∀ i, 0 ≤ z i

lemma paramLPPrimalFeasible_def (A : Matrix k l R) (B : Matrix k m R) (b : k → R) (x : m → R)
    (z : l → R) :
    ParamLPPrimalFeasible A B b x z = ((∀ j, (A *ᵥ z) j ≤ (B *ᵥ x + b) j) ∧ ∀ i, 0 ≤ z i) := rfl

variable {A : Matrix k l R} {B : Matrix k m R} {b : k → R} {c : l → R} {x : m → R} {z z' : l → R}

lemma paramLPPrimalFeasible_iff :
    ParamLPPrimalFeasible A B b x z ↔ (∀ j, (A *ᵥ z) j ≤ (B *ᵥ x + b) j) ∧ ∀ i, 0 ≤ z i := .rfl

/-- Coordinatewise constraint `(A *ᵥ z) j ≤ (B *ᵥ x + b) j` for parametric primal feasibility. -/
theorem ParamLPPrimalFeasible.mulVec_le (hz : ParamLPPrimalFeasible A B b x z) (j : k) :
    (A *ᵥ z) j ≤ (B *ᵥ x + b) j := hz.1 j

/-- Nonnegativity `0 ≤ z i` for parametric primal feasibility. -/
theorem ParamLPPrimalFeasible.nonneg (hz : ParamLPPrimalFeasible A B b x z) (i : l) : 0 ≤ z i :=
  hz.2 i

/-- Parametric primal feasibility coincides with `IsIneqDualFeasible Aᵀ (B *ᵥ x + b) z`. -/
theorem paramLPPrimalFeasible_iff_isIneqDualFeasible :
    ParamLPPrimalFeasible A B b x z ↔ IsIneqDualFeasible Aᵀ (B *ᵥ x + b) z := .rfl

/-- Coercion from `ParamLPPrimalFeasible` to `IsIneqDualFeasible`. -/
theorem ParamLPPrimalFeasible.to_isIneqDualFeasible (hz : ParamLPPrimalFeasible A B b x z) :
    IsIneqDualFeasible Aᵀ (B *ᵥ x + b) z := hz

/-- Primal optimality for `max {c ⬝ᵥ z | A *ᵥ z ≤ B *ᵥ x + b, z ≥ 0}` at parameter `x`. -/
@[expose]
def ParamLPPrimalOptimal (A : Matrix k l R) (B : Matrix k m R) (b : k → R) (c : l → R)
    (x : m → R) (z : l → R) : Prop :=
  ParamLPPrimalFeasible A B b x z ∧ ∀ z', ParamLPPrimalFeasible A B b x z' → c ⬝ᵥ z' ≤ c ⬝ᵥ z

lemma paramLPPrimalOptimal_def (A : Matrix k l R) (B : Matrix k m R) (b : k → R) (c : l → R)
    (x : m → R) (z : l → R) : ParamLPPrimalOptimal A B b c x z = (ParamLPPrimalFeasible A B b x z ∧
      ∀ z', ParamLPPrimalFeasible A B b x z' → c ⬝ᵥ z' ≤ c ⬝ᵥ z) := rfl

lemma paramLPPrimalOptimal_iff : ParamLPPrimalOptimal A B b c x z ↔
    ParamLPPrimalFeasible A B b x z ∧ ∀ z', ParamLPPrimalFeasible A B b x z' → c ⬝ᵥ z' ≤ c ⬝ᵥ z :=
  .rfl

/-- A parametric primal optimal vector is primal feasible. -/
theorem ParamLPPrimalOptimal.isParamLPPrimalFeasible (hz : ParamLPPrimalOptimal A B b c x z) :
    ParamLPPrimalFeasible A B b x z := hz.1

/-- Objective maximality `c ⬝ᵥ z' ≤ c ⬝ᵥ z` for parametric primal optimality. -/
theorem ParamLPPrimalOptimal.dotProduct_le (hz : ParamLPPrimalOptimal A B b c x z)
    (hz' : ParamLPPrimalFeasible A B b x z') : c ⬝ᵥ z' ≤ c ⬝ᵥ z := hz.2 z' hz'

/-- Parametric primal optimality coincides with `IsIneqDualOptimal Aᵀ c (B *ᵥ x + b) z`. -/
theorem paramLPPrimalOptimal_iff_isIneqDualOptimal :
    ParamLPPrimalOptimal A B b c x z ↔ IsIneqDualOptimal Aᵀ c (B *ᵥ x + b) z := .rfl

/-- Coercion from `ParamLPPrimalOptimal` to `IsIneqDualOptimal`. -/
theorem ParamLPPrimalOptimal.to_isIneqDualOptimal (hz : ParamLPPrimalOptimal A B b c x z) :
    IsIneqDualOptimal Aᵀ c (B *ᵥ x + b) z := hz

end PrimalDefs

section DualDefs
variable {k l m R : Type*} [Fintype k] [CommSemiring R] [PartialOrder R]

/-- Dual feasibility for a parametric right-hand-side linear program (independent of `x`). -/
@[expose]
def ParamLPDualFeasible (A : Matrix k l R) (c : l → R) (pi : k → R) : Prop :=
  (∀ i, c i ≤ (Aᵀ *ᵥ pi) i) ∧ ∀ j, 0 ≤ pi j

lemma paramLPDualFeasible_def (A : Matrix k l R) (c : l → R) (pi : k → R) :
    ParamLPDualFeasible A c pi = ((∀ i, c i ≤ (Aᵀ *ᵥ pi) i) ∧ ∀ j, 0 ≤ pi j) := rfl

variable {A : Matrix k l R} {c : l → R} {pi pi' : k → R}

lemma paramLPDualFeasible_iff :
    ParamLPDualFeasible A c pi ↔ (∀ i, c i ≤ (Aᵀ *ᵥ pi) i) ∧ ∀ j, 0 ≤ pi j := .rfl

/-- Coordinatewise dual constraint `c i ≤ (Aᵀ *ᵥ pi) i`. -/
theorem ParamLPDualFeasible.le_transpose_mulVec (hpi : ParamLPDualFeasible A c pi) (i : l) :
    c i ≤ (Aᵀ *ᵥ pi) i := hpi.1 i

/-- Nonnegativity `0 ≤ pi j` for parametric dual feasibility. -/
theorem ParamLPDualFeasible.nonneg (hpi : ParamLPDualFeasible A c pi) (j : k) : 0 ≤ pi j := hpi.2 j

/-- Parametric dual feasibility coincides with `IsIneqPrimalFeasible Aᵀ c pi`. -/
theorem paramLPDualFeasible_iff_isIneqPrimalFeasible :
    ParamLPDualFeasible A c pi ↔ IsIneqPrimalFeasible Aᵀ c pi := .rfl

/-- Coercion from `ParamLPDualFeasible` to `IsIneqPrimalFeasible`. -/
theorem ParamLPDualFeasible.to_isIneqPrimalFeasible (hpi : ParamLPDualFeasible A c pi) :
    IsIneqPrimalFeasible Aᵀ c pi := hpi

variable [Fintype m]

/-- Dual optimality for a parametric right-hand-side linear program at parameter `x`. -/
@[expose]
def ParamLPDualOptimal (A : Matrix k l R) (B : Matrix k m R) (b : k → R) (c : l → R)
    (x : m → R) (pi : k → R) : Prop := ParamLPDualFeasible A c pi ∧
  ∀ pi', ParamLPDualFeasible A c pi' → (B *ᵥ x + b) ⬝ᵥ pi ≤ (B *ᵥ x + b) ⬝ᵥ pi'

lemma paramLPDualOptimal_def (A : Matrix k l R) (B : Matrix k m R) (b : k → R) (c : l → R)
    (x : m → R) (pi : k → R) : ParamLPDualOptimal A B b c x pi = (ParamLPDualFeasible A c pi ∧
      ∀ pi', ParamLPDualFeasible A c pi' → (B *ᵥ x + b) ⬝ᵥ pi ≤ (B *ᵥ x + b) ⬝ᵥ pi') := rfl

lemma paramLPDualOptimal_iff {B : Matrix k m R} {b : k → R} {x : m → R} :
    ParamLPDualOptimal A B b c x pi ↔ ParamLPDualFeasible A c pi ∧
      ∀ pi', ParamLPDualFeasible A c pi' → (B *ᵥ x + b) ⬝ᵥ pi ≤ (B *ᵥ x + b) ⬝ᵥ pi' := .rfl

/-- A parametric dual optimal multiplier is dual feasible. -/
theorem ParamLPDualOptimal.isParamLPDualFeasible {B : Matrix k m R} {b : k → R} {x : m → R}
    (hpi : ParamLPDualOptimal A B b c x pi) : ParamLPDualFeasible A c pi := hpi.1

/-- Dual objective minimality `(B *ᵥ x + b) ⬝ᵥ pi ≤ (B *ᵥ x + b) ⬝ᵥ pi'`. -/
theorem ParamLPDualOptimal.le_dotProduct {B : Matrix k m R} {b : k → R} {x : m → R}
    (hpi : ParamLPDualOptimal A B b c x pi) (hpi' : ParamLPDualFeasible A c pi') :
    (B *ᵥ x + b) ⬝ᵥ pi ≤ (B *ᵥ x + b) ⬝ᵥ pi' := hpi.2 pi' hpi'

/-- Parametric dual optimality coincides with `IsIneqPrimalOptimal Aᵀ c (B *ᵥ x + b) pi`. -/
theorem paramLPDualOptimal_iff_isIneqPrimalOptimal {B : Matrix k m R} {b : k → R} {x : m → R} :
    ParamLPDualOptimal A B b c x pi ↔ IsIneqPrimalOptimal Aᵀ c (B *ᵥ x + b) pi := .rfl

/-- Coercion from `ParamLPDualOptimal` to `IsIneqPrimalOptimal`. -/
theorem ParamLPDualOptimal.to_isIneqPrimalOptimal {B : Matrix k m R} {b : k → R} {x : m → R}
    (hpi : ParamLPDualOptimal A B b c x pi) :
    IsIneqPrimalOptimal Aᵀ c (B *ᵥ x + b) pi := hpi

end DualDefs

section DomainDefs
variable {k l m R : Type*} [Fintype l] [Fintype m] [CommSemiring R] [PartialOrder R]

/-- Effective domain of a parametric right-hand-side linear program. -/
@[expose]
def ParamLPDomain (A : Matrix k l R) (B : Matrix k m R) (b : k → R) (c : l → R) : Set (m → R) :=
  {x | (∃ z, ParamLPPrimalFeasible A B b x z) ∧
    BddAbove ((c ⬝ᵥ ·) '' {z | ParamLPPrimalFeasible A B b x z})}

lemma paramLPDomain_def (A : Matrix k l R) (B : Matrix k m R) (b : k → R) (c : l → R) :
    ParamLPDomain A B b c = {x | (∃ z, ParamLPPrimalFeasible A B b x z) ∧
      BddAbove ((c ⬝ᵥ ·) '' {z | ParamLPPrimalFeasible A B b x z})} := rfl

lemma mem_paramLPDomain_iff {A : Matrix k l R} {B : Matrix k m R}
    {b : k → R} {c : l → R} {x : m → R} : x ∈ ParamLPDomain A B b c ↔
      (∃ z, ParamLPPrimalFeasible A B b x z) ∧
        BddAbove ((c ⬝ᵥ ·) '' {z | ParamLPPrimalFeasible A B b x z}) := .rfl

/-- Primal feasibility witness for `x ∈ ParamLPDomain A B b c`. -/
theorem exists_paramLPPrimalFeasible_of_mem_domain {A : Matrix k l R} {B : Matrix k m R}
    {b : k → R} {c : l → R} {x : m → R} (hx : x ∈ ParamLPDomain A B b c) :
    ∃ z, ParamLPPrimalFeasible A B b x z := hx.1

/-- Upper-boundedness of the primal objective image for `x ∈ ParamLPDomain A B b c`. -/
theorem bddAbove_paramLP_of_mem_domain {A : Matrix k l R} {B : Matrix k m R}
    {b : k → R} {c : l → R} {x : m → R} (hx : x ∈ ParamLPDomain A B b c) :
    BddAbove ((c ⬝ᵥ ·) '' {z | ParamLPPrimalFeasible A B b x z}) := hx.2

end DomainDefs

section DomainHelpers

private lemma isIneqPrimalFeasible_neg_iff {k l R : Type*} [Fintype l] [CommRing R]
    [PartialOrder R] [IsOrderedAddMonoid R] (A : Matrix k l R) (rhs : k → R) (z : l → R) :
    IsIneqPrimalFeasible (-A) (-rhs) z ↔ (∀ j, (A *ᵥ z) j ≤ rhs j) ∧ ∀ i, 0 ≤ z i := by
  simp only [isIneqPrimalFeasible_iff, Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff]

private lemma isIneqDualFeasible_neg_iff {k l R : Type*} [Fintype k]
    [CommRing R] [PartialOrder R] [IsOrderedAddMonoid R]
    (A : Matrix k l R) (c : l → R) (pi : k → R) :
    IsIneqDualFeasible (-A) (-c) pi ↔ ParamLPDualFeasible A c pi := by
  simp only [isIneqDualFeasible_iff, paramLPDualFeasible_iff, Matrix.transpose_neg,
    Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff]

private lemma paramLPPrimalFeasible_smul_add {k l m R : Type*} [Fintype l] [Fintype m]
    [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix k l R} {B : Matrix k m R} {b : k → R} {x₁ x₂ : m → R} {z₁ z₂ : l → R} {a t : R}
    (hz₁ : ParamLPPrimalFeasible A B b x₁ z₁) (hz₂ : ParamLPPrimalFeasible A B b x₂ z₂)
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hat : a + t = 1) :
    ParamLPPrimalFeasible A B b (a • x₁ + t • x₂) (a • z₁ + t • z₂) := by
  refine ⟨fun j ↦ ?_, fun i ↦ add_nonneg (mul_nonneg ha (hz₁.nonneg i))
    (mul_nonneg ht (hz₂.nonneg i))⟩
  have h1 := mul_le_mul_of_nonneg_left (hz₁.mulVec_le j) ha
  have h2 := mul_le_mul_of_nonneg_left (hz₂.mulVec_le j) ht
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    at h1 h2 ⊢
  calc a * (A *ᵥ z₁) j + t * (A *ᵥ z₂) j
      ≤ a * ((B *ᵥ x₁) j + b j) + t * ((B *ᵥ x₂) j + b j) := add_le_add h1 h2
    _ = a * (B *ᵥ x₁) j + t * (B *ᵥ x₂) j + (a + t) * b j := by ring
    _ = a * (B *ᵥ x₁) j + t * (B *ᵥ x₂) j + b j := by rw [hat, one_mul]

private lemma exists_pos_paramLPPrimalFeasible_add_smul {k l m : Type*}
    [Finite k] [Fintype l] [Fintype m]
    {A : Matrix k l ℝ} {B : Matrix k m ℝ} {b : k → ℝ} {x r : m → ℝ} {z w : l → ℝ}
    (hz : ParamLPPrimalFeasible A B b x z) (hw : ∀ i, z i = 0 → 0 ≤ w i)
    (hwr : ∀ j, (A *ᵥ z) j = (B *ᵥ x + b) j → (A *ᵥ w) j ≤ (B *ᵥ r) j) :
    ∃ ε : ℝ, 0 < ε ∧ ParamLPPrimalFeasible A B b (x + ε • r) (z + ε • w) := by
  classical
  cases nonempty_fintype k
  let slack : k → ℝ := fun j ↦ (B *ᵥ x + b) j - (A *ᵥ z) j
  let diff : k → ℝ := fun j ↦ (A *ᵥ w) j - (B *ᵥ r) j
  let bound : Option (l ⊕ k) → ℝ := fun u ↦ match u with
    | none => 1
    | some (.inl i) => if 0 < z i ∧ w i < 0 then z i / (-w i) else 1
    | some (.inr j) => if 0 < slack j ∧ 0 < diff j then slack j / diff j else 1
  have hbound_pos : ∀ u : Option (l ⊕ k), 0 < bound u := by
    rintro (_ | (i | j))
    · exact zero_lt_one
    · dsimp [bound]; split_ifs with h <;> [exact div_pos h.1 (neg_pos.mpr h.2); exact zero_lt_one]
    · dsimp [bound]; split_ifs with h <;> [exact div_pos h.1 h.2; exact zero_lt_one]
  let S : Finset ℝ := Finset.univ.image bound
  have hSne : S.Nonempty := ⟨bound none, Finset.mem_image_of_mem bound (Finset.mem_univ none)⟩
  let ε : ℝ := S.min' hSne
  have hε_pos : 0 < ε := (Finset.lt_min'_iff S hSne).mpr fun y hy ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy; exact hbound_pos u
  refine ⟨ε, hε_pos, fun j ↦ ?_, fun i ↦ ?_⟩
  · have hslack_nn : 0 ≤ slack j := sub_nonneg.mpr (hz.mulVec_le j)
    have hstep : ε * diff j ≤ slack j := by
      rcases hslack_nn.eq_or_lt with hsl0 | hsl_pos
      · have hdiff_le : diff j ≤ 0 := sub_nonpos.mpr (hwr j (sub_eq_zero.mp hsl0.symm).symm)
        nlinarith
      · rcases le_or_gt (diff j) 0 with hdiff_le | hdiff_pos
        · nlinarith
        · let u₀ : Option (l ⊕ k) := some (.inr j)
          have hle : ε ≤ slack j / diff j := by
            simpa [bound, u₀, hsl_pos, hdiff_pos] using
              Finset.min'_le S (bound u₀) (Finset.mem_image_of_mem bound (Finset.mem_univ u₀))
          exact (le_div_iff₀ hdiff_pos).mp hle
    dsimp [slack, diff] at hstep
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      at hstep ⊢
    linarith
  · rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases (hz.nonneg i).eq_or_lt with hzi0 | hzi_pos
    · have hwi := hw i hzi0.symm; nlinarith
    · rcases le_or_gt 0 (w i) with hwi | hwi
      · nlinarith
      · let u₀ : Option (l ⊕ k) := some (.inl i)
        have hle : ε ≤ z i / (-w i) := by
          simpa [bound, u₀, hzi_pos, hwi] using
            Finset.min'_le S (bound u₀) (Finset.mem_image_of_mem bound (Finset.mem_univ u₀))
        have hmul := (le_div_iff₀ (neg_pos.mpr hwi)).mp hle
        linarith

end DomainHelpers

section DualityAndDomain
variable {k l m R : Type*} [Fintype k] [Fintype l] [Fintype m]

/-- **Weak duality for parametric right-hand-side LPs**: `c ⬝ᵥ z ≤ (B *ᵥ x + b) ⬝ᵥ pi`. -/
theorem paramLP_weak_duality [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix k l R} {B : Matrix k m R} {b : k → R} {c : l → R} {x : m → R}
    {z : l → R} {pi : k → R}
    (hz : ParamLPPrimalFeasible A B b x z) (hpi : ParamLPDualFeasible A c pi) :
    c ⬝ᵥ z ≤ (B *ᵥ x + b) ⬝ᵥ pi :=
  ineq_weak_duality hpi.to_isIneqPrimalFeasible hz.to_isIneqDualFeasible

/-- Joint primal feasibility at `x` and dual feasibility implies `x ∈ ParamLPDomain A B b c`. -/
theorem mem_paramLPDomain_of_feasible_of_dualFeasible [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {A : Matrix k l R} {B : Matrix k m R} {b : k → R} {c : l → R} {x : m → R}
    (hP : ∃ z, ParamLPPrimalFeasible A B b x z) (hD : ∃ pi, ParamLPDualFeasible A c pi) :
    x ∈ ParamLPDomain A B b c := by
  obtain ⟨pi, hpi⟩ := hD
  exact ⟨hP, ⟨(B *ᵥ x + b) ⬝ᵥ pi, by rintro _ ⟨z, hz, rfl⟩; exact paramLP_weak_duality hz hpi⟩⟩

/-- Zero-gap optimality certificate for parametric primal and dual feasible solutions. -/
theorem paramLP_optimality_of_feasible_eq [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix k l R} {B : Matrix k m R} {b : k → R} {c : l → R} {x : m → R}
    {z : l → R} {pi : k → R} (hz : ParamLPPrimalFeasible A B b x z)
    (hpi : ParamLPDualFeasible A c pi) (hEq : c ⬝ᵥ z = (B *ᵥ x + b) ⬝ᵥ pi) :
    ParamLPPrimalOptimal A B b c x z ∧ ParamLPDualOptimal A B b c x pi :=
  ⟨⟨hz, fun _ hz' ↦ (paramLP_weak_duality hz' hpi).trans_eq hEq.symm⟩,
   ⟨hpi, fun _ hpi' ↦ hEq.symm.trans_le (paramLP_weak_duality hz hpi')⟩⟩

/-- **Complementary slackness for parametric LPs**: `(B *ᵥ x + b) ⬝ᵥ pi = c ⬝ᵥ z` iff
`((B *ᵥ x + b) j - (A *ᵥ z) j) * pi j = 0` and `((Aᵀ *ᵥ pi) i - c i) * z i = 0`. -/
theorem paramLP_complementary_slackness_iff [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix k l R} {B : Matrix k m R} {b : k → R} {c : l → R} {x : m → R}
    {z : l → R} {pi : k → R}
    (hz : ParamLPPrimalFeasible A B b x z) (hpi : ParamLPDualFeasible A c pi) :
    (B *ᵥ x + b) ⬝ᵥ pi = c ⬝ᵥ z ↔ (∀ j, ((B *ᵥ x + b) j - (A *ᵥ z) j) * pi j = 0) ∧
      ∀ i, ((Aᵀ *ᵥ pi) i - c i) * z i = 0 := by
  simpa [dualSlack_apply] using
    ineq_complementary_slackness_iff hpi.to_isIneqPrimalFeasible hz.to_isIneqDualFeasible

/-- Complementary slackness certifies parametric primal optimality. -/
theorem isParamLPPrimalOptimal_of_complementary_slackness [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {A : Matrix k l R} {B : Matrix k m R} {b : k → R} {c : l → R} {x : m → R}
    {z : l → R} {pi : k → R} (hz : ParamLPPrimalFeasible A B b x z)
    (hpi : ParamLPDualFeasible A c pi) (hcs₁ : ∀ j, ((B *ᵥ x + b) j - (A *ᵥ z) j) * pi j = 0)
    (hcs₂ : ∀ i, ((Aᵀ *ᵥ pi) i - c i) * z i = 0) : ParamLPPrimalOptimal A B b c x z :=
  (paramLP_optimality_of_feasible_eq hz hpi
    ((paramLP_complementary_slackness_iff hz hpi).mpr ⟨hcs₁, hcs₂⟩).symm).1

/-- Complementary slackness certifies parametric dual optimality. -/
theorem isParamLPDualOptimal_of_complementary_slackness [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {A : Matrix k l R} {B : Matrix k m R} {b : k → R} {c : l → R} {x : m → R}
    {z : l → R} {pi : k → R} (hz : ParamLPPrimalFeasible A B b x z)
    (hpi : ParamLPDualFeasible A c pi) (hcs₁ : ∀ j, ((B *ᵥ x + b) j - (A *ᵥ z) j) * pi j = 0)
    (hcs₂ : ∀ i, ((Aᵀ *ᵥ pi) i - c i) * z i = 0) : ParamLPDualOptimal A B b c x pi :=
  (paramLP_optimality_of_feasible_eq hz hpi
    ((paramLP_complementary_slackness_iff hz hpi).mpr ⟨hcs₁, hcs₂⟩).symm).2

/-- **Unconditional strong duality on `ParamLPDomain`** over any linearly ordered field `K`. -/
theorem exists_paramLPPrimalOptimal_and_dualOptimal_of_mem_domain
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : Matrix k l K} {B : Matrix k m K} {b : k → K} {c : l → K} {x : m → K}
    (hx : x ∈ ParamLPDomain A B b c) :
    ∃ z pi, ParamLPPrimalOptimal A B b c x z ∧ ParamLPDualOptimal A B b c x pi ∧
      c ⬝ᵥ z = (B *ᵥ x + b) ⬝ᵥ pi := by
  let rhs : k → K := B *ᵥ x + b
  obtain ⟨z₀, hz₀⟩ := hx.1; obtain ⟨u, hu⟩ := hx.2
  have hfeas' : ∃ z, IsIneqPrimalFeasible (-A) (-rhs) z :=
    ⟨z₀, (isIneqPrimalFeasible_neg_iff A rhs z₀).mpr hz₀⟩
  have hbdd' : BddBelow (((-c) ⬝ᵥ ·) '' {z | IsIneqPrimalFeasible (-A) (-rhs) z}) :=
    ⟨-u, by rintro _ ⟨z, hz, rfl⟩; dsimp only; rw [neg_dotProduct, neg_le_neg_iff]
            exact hu ⟨z, (isIneqPrimalFeasible_neg_iff A rhs z).mp hz, rfl⟩⟩
  obtain ⟨z, pi, hz_opt, hpi_opt, hEq⟩ :=
    exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow hfeas' hbdd'
  refine ⟨z, pi, ⟨(isIneqPrimalFeasible_neg_iff A rhs z).mp hz_opt.isIneqPrimalFeasible,
    fun z' hz' ↦ ?_⟩, ⟨(isIneqDualFeasible_neg_iff A c pi).mp hpi_opt.isIneqDualFeasible,
    fun pi' hpi' ↦ ?_⟩, by rwa [neg_dotProduct, neg_dotProduct, neg_inj] at hEq⟩
  · have hle := hz_opt.le_dotProduct ((isIneqPrimalFeasible_neg_iff A rhs z').mpr hz')
    rwa [neg_dotProduct, neg_dotProduct, neg_le_neg_iff] at hle
  · have hle := hpi_opt.dotProduct_le ((isIneqDualFeasible_neg_iff A c pi').mpr hpi')
    rwa [neg_dotProduct, neg_dotProduct, neg_le_neg_iff] at hle

/-- Over any linearly ordered field `K`, `x ∈ ParamLPDomain A B b c` iff both primal (at `x`)
and dual programs are feasible. -/
theorem mem_paramLPDomain_iff_exists_feasible_and_dualFeasible
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : Matrix k l K} {B : Matrix k m K} {b : k → K} {c : l → K} {x : m → K} :
    x ∈ ParamLPDomain A B b c ↔
      (∃ z, ParamLPPrimalFeasible A B b x z) ∧ (∃ pi, ParamLPDualFeasible A c pi) := by
  refine ⟨fun hx ↦ ?_, fun ⟨hP, hD⟩ ↦ mem_paramLPDomain_of_feasible_of_dualFeasible hP hD⟩
  obtain ⟨_, pi, _, hpi, _⟩ := exists_paramLPPrimalOptimal_and_dualOptimal_of_mem_domain hx
  exact ⟨hx.1, ⟨pi, hpi.isParamLPDualFeasible⟩⟩

end DualityAndDomain

section DomainConvexity

/-- Over any linearly ordered field `K`, `ParamLPDomain A B b c` is convex. -/
theorem convex_paramLPDomain {k l m K : Type*} [Finite k] [Fintype l] [Fintype m]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : Matrix k l K) (B : Matrix k m K) (b : k → K) (c : l → K) :
    Convex K (ParamLPDomain A B b c) := by
  cases nonempty_fintype k
  intro x₁ hx₁ x₂ hx₂ a t ha ht hat
  rw [mem_paramLPDomain_iff_exists_feasible_and_dualFeasible] at hx₁ hx₂ ⊢
  obtain ⟨⟨z₁, hz₁⟩, hD⟩ := hx₁; obtain ⟨⟨z₂, hz₂⟩, _⟩ := hx₂
  exact ⟨⟨a • z₁ + t • z₂, paramLPPrimalFeasible_smul_add hz₁ hz₂ ha ht hat⟩, hD⟩

end DomainConvexity

/-! ### 2. Real optimal value function and concavity -/

section RealValue
variable {k l m : Type*} [Fintype l] [Fintype m]

/-- Optimal value function `x ↦ sSup ((c ⬝ᵥ ·) '' {z | ParamLPPrimalFeasible A B b x z})` over
`ℝ` (with Mathlib's real `sSup ∅ = 0` outside `ParamLPDomain A B b c`). -/
@[expose]
noncomputable def paramLPValue (A : Matrix k l ℝ) (B : Matrix k m ℝ) (b : k → ℝ) (c : l → ℝ)
    (x : m → ℝ) : ℝ := sSup ((c ⬝ᵥ ·) '' {z | ParamLPPrimalFeasible A B b x z})

lemma paramLPValue_def (A : Matrix k l ℝ) (B : Matrix k m ℝ) (b : k → ℝ) (c : l → ℝ)
    (x : m → ℝ) :
    paramLPValue A B b c x = sSup ((c ⬝ᵥ ·) '' {z | ParamLPPrimalFeasible A B b x z}) := rfl

/-- Any parametric primal optimal vector over `ℝ` attains `paramLPValue A B b c x`. -/
theorem ParamLPPrimalOptimal.dotProduct_eq_paramLPValue {A : Matrix k l ℝ} {B : Matrix k m ℝ}
    {b : k → ℝ} {c : l → ℝ} {x : m → ℝ} {z : l → ℝ} (hz : ParamLPPrimalOptimal A B b c x z) :
    c ⬝ᵥ z = paramLPValue A B b c x :=
  (show IsGreatest ((c ⬝ᵥ ·) '' {z' | ParamLPPrimalFeasible A B b x z'}) (c ⬝ᵥ z) from
    ⟨⟨z, hz.isParamLPPrimalFeasible, rfl⟩,
      by rintro _ ⟨z', hz', rfl⟩; exact hz.dotProduct_le hz'⟩).csSup_eq.symm

/-- Lower bound `c ⬝ᵥ z ≤ paramLPValue A B b c x` for any primal feasible `z` on the domain. -/
theorem le_paramLPValue_of_feasible {A : Matrix k l ℝ} {B : Matrix k m ℝ} {b : k → ℝ} {c : l → ℝ}
    {x : m → ℝ} {z : l → ℝ} (hx : x ∈ ParamLPDomain A B b c)
    (hz : ParamLPPrimalFeasible A B b x z) : c ⬝ᵥ z ≤ paramLPValue A B b c x :=
  le_csSup (bddAbove_paramLP_of_mem_domain hx) ⟨z, hz, rfl⟩

/-- Concavity of `paramLPValue A B b c` on `ParamLPDomain A B b c`. -/
theorem concaveOn_paramLPValue [Finite k] (A : Matrix k l ℝ) (B : Matrix k m ℝ) (b : k → ℝ)
    (c : l → ℝ) : ConcaveOn ℝ (ParamLPDomain A B b c) (paramLPValue A B b c) := by
  cases nonempty_fintype k
  refine ⟨convex_paramLPDomain A B b c, fun x₁ hx₁ x₂ hx₂ a t ha ht hat ↦ ?_⟩
  obtain ⟨z₁, _, hz₁, _, _⟩ := exists_paramLPPrimalOptimal_and_dualOptimal_of_mem_domain hx₁
  obtain ⟨z₂, _, hz₂, _, _⟩ := exists_paramLPPrimalOptimal_and_dualOptimal_of_mem_domain hx₂
  have hle := le_paramLPValue_of_feasible ((convex_paramLPDomain A B b c) hx₁ hx₂ ha ht hat)
    (paramLPPrimalFeasible_smul_add hz₁.isParamLPPrimalFeasible hz₂.isParamLPPrimalFeasible
      ha ht hat)
  rwa [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    hz₁.dotProduct_eq_paramLPValue, hz₂.dotProduct_eq_paramLPValue] at hle

end RealValue

section RealDualValue
variable {k l m : Type*} [Fintype k] [Fintype m]

/-- Dual optimal objective `(B *ᵥ x + b) ⬝ᵥ pi` equals the infimum of dual feasible values. -/
theorem ParamLPDualOptimal.dotProduct_eq_sInf
    {A : Matrix k l ℝ} {B : Matrix k m ℝ} {b : k → ℝ} {c : l → ℝ} {x : m → ℝ} {pi : k → ℝ}
    (hpi : ParamLPDualOptimal A B b c x pi) : (B *ᵥ x + b) ⬝ᵥ pi =
      sInf (((B *ᵥ x + b) ⬝ᵥ ·) '' {pi' : k → ℝ | ParamLPDualFeasible A c pi'}) :=
  hpi.to_isIneqPrimalOptimal.dotProduct_eq_sInf

variable [Fintype l]

/-- Any parametric dual optimal multiplier over `ℝ` attains `paramLPValue A B b c x`. -/
theorem ParamLPDualOptimal.dotProduct_eq_paramLPValue
    {A : Matrix k l ℝ} {B : Matrix k m ℝ} {b : k → ℝ} {c : l → ℝ} {x : m → ℝ} {pi : k → ℝ}
    (hpi : ParamLPDualOptimal A B b c x pi) : (B *ᵥ x + b) ⬝ᵥ pi = paramLPValue A B b c x := by
  obtain ⟨z, hz, hEq⟩ := exists_isIneqDualOptimal_of_isIneqPrimalOptimal hpi.to_isIneqPrimalOptimal
  have hz' : ParamLPPrimalOptimal A B b c x z := hz
  exact hEq.symm.trans hz'.dotProduct_eq_paramLPValue

/-- Weak duality upper bound `paramLPValue A B b c x ≤ (B *ᵥ x + b) ⬝ᵥ pi` on the domain. -/
theorem paramLPValue_le_dotProduct_of_dualFeasible
    {A : Matrix k l ℝ} {B : Matrix k m ℝ} {b : k → ℝ} {c : l → ℝ} {x : m → ℝ} {pi : k → ℝ}
    (hx : x ∈ ParamLPDomain A B b c) (hpi : ParamLPDualFeasible A c pi) :
    paramLPValue A B b c x ≤ (B *ᵥ x + b) ⬝ᵥ pi := by
  obtain ⟨z, _, hz, _, _⟩ := exists_paramLPPrimalOptimal_and_dualOptimal_of_mem_domain hx
  rw [← hz.dotProduct_eq_paramLPValue]; exact paramLP_weak_duality hz.isParamLPPrimalFeasible hpi

/-- Zero-gap domain membership and exact value evaluation for `paramLPValue`. -/
theorem mem_domain_and_paramLPValue_eq_of_feasible_eq
    {A : Matrix k l ℝ} {B : Matrix k m ℝ} {b : k → ℝ} {c : l → ℝ} {x : m → ℝ}
    {z : l → ℝ} {pi : k → ℝ} (hz : ParamLPPrimalFeasible A B b x z)
    (hpi : ParamLPDualFeasible A c pi) (hEq : c ⬝ᵥ z = (B *ᵥ x + b) ⬝ᵥ pi) :
    x ∈ ParamLPDomain A B b c ∧ paramLPValue A B b c x = c ⬝ᵥ z :=
  ⟨mem_paramLPDomain_of_feasible_of_dualFeasible ⟨z, hz⟩ ⟨pi, hpi⟩,
    (paramLP_optimality_of_feasible_eq hz hpi hEq).1.dotProduct_eq_paramLPValue.symm⟩

end RealDualValue

/-! ### 3. Exact supergradient characterization and specializations -/

section Supergradient
variable {k l m : Type*} [Fintype k] [Fintype l] [Fintype m]

private noncomputable def dualSystemMatrix (A : Matrix k l ℝ) (B : Matrix k m ℝ)
    (b : k → ℝ) (x : m → ℝ) (z : l → ℝ) : Matrix ((m ⊕ m) ⊕ (l ⊕ l) ⊕ (k ⊕ k)) k ℝ :=
  let _ := Classical.decEq k
  Matrix.of fun row j ↦ match row with
    | .inl (.inl s) => B j s
    | .inl (.inr s) => -B j s
    | .inr (.inl (.inl i)) => -A j i
    | .inr (.inl (.inr i)) => if 0 < z i then A j i else 0
    | .inr (.inr (.inl j')) => if j' = j then (-1 : ℝ) else 0
    | .inr (.inr (.inr j')) =>
        if (A *ᵥ z) j' < (B *ᵥ x + b) j' then (if j' = j then (1 : ℝ) else 0) else 0

private noncomputable def dualSystemRhs (c : l → ℝ) (z : l → ℝ) (g : m → ℝ) :
    (m ⊕ m) ⊕ (l ⊕ l) ⊕ (k ⊕ k) → ℝ := fun row ↦ match row with
  | .inl (.inl s) => g s
  | .inl (.inr s) => -g s
  | .inr (.inl (.inl i)) => -c i
  | .inr (.inl (.inr i)) => if 0 < z i then c i else 0
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr _)) => 0

private lemma dualSystemMatrix_mulVec_le_iff
    {A : Matrix k l ℝ} {B : Matrix k m ℝ} {b : k → ℝ} {c : l → ℝ} {x g : m → ℝ} {z : l → ℝ}
    (hz : ParamLPPrimalOptimal A B b c x z) (pi : k → ℝ) :
    dualSystemMatrix A B b x z *ᵥ pi ≤ dualSystemRhs c z g ↔
      ParamLPDualOptimal A B b c x pi ∧ Bᵀ *ᵥ pi = g := by
  classical
  have h1 : ∀ s, (dualSystemMatrix A B b x z *ᵥ pi) (.inl (.inl s)) = (Bᵀ *ᵥ pi) s := fun s ↦
    Finset.sum_congr rfl fun j _ ↦ by simp [dualSystemMatrix, Matrix.transpose_apply]
  have h2 : ∀ s, (dualSystemMatrix A B b x z *ᵥ pi) (.inl (.inr s)) = -((Bᵀ *ᵥ pi) s) :=
    fun s ↦ by simp [dualSystemMatrix, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
  have h3 : ∀ i, (dualSystemMatrix A B b x z *ᵥ pi) (.inr (.inl (.inl i))) = -((Aᵀ *ᵥ pi) i) :=
    fun i ↦ by simp [dualSystemMatrix, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
  have h4 : ∀ i, (dualSystemMatrix A B b x z *ᵥ pi) (.inr (.inl (.inr i))) =
      if 0 < z i then (Aᵀ *ᵥ pi) i else 0 := fun i ↦ by
    by_cases hi : 0 < z i <;> simp [dualSystemMatrix, Matrix.mulVec, dotProduct, hi]
  have h5 : ∀ j, (dualSystemMatrix A B b x z *ᵥ pi) (.inr (.inr (.inl j))) = -pi j := fun j ↦ by
    simp [dualSystemMatrix, Matrix.mulVec, dotProduct]
  have h6 : ∀ j, (dualSystemMatrix A B b x z *ᵥ pi) (.inr (.inr (.inr j))) =
      if (A *ᵥ z) j < (B *ᵥ x + b) j then pi j else 0 := fun j ↦ by
    simp [dualSystemMatrix, Matrix.mulVec, dotProduct]
  constructor
  · intro hM
    have hg : Bᵀ *ᵥ pi = g := funext fun s ↦ le_antisymm
      ((h1 s).symm.trans_le (hM (.inl (.inl s))))
      (neg_le_neg_iff.mp ((h2 s).symm.trans_le (hM (.inl (.inr s)))))
    have hpi : ParamLPDualFeasible A c pi :=
      ⟨fun i ↦ neg_le_neg_iff.mp ((h3 i).symm.trans_le (hM (.inr (.inl (.inl i))))),
       fun j ↦ by simpa [h5 j, dualSystemRhs] using hM (.inr (.inr (.inl j)))⟩
    refine ⟨isParamLPDualOptimal_of_complementary_slackness hz.isParamLPPrimalFeasible hpi
      (fun j ↦ ?_) (fun i ↦ ?_), hg⟩
    · rcases (hz.isParamLPPrimalFeasible.mulVec_le j).eq_or_lt with hj | hj
      · rw [hj, sub_self, zero_mul]
      · have h := hM (.inr (.inr (.inr j))); rw [h6 j, dualSystemRhs, ite_eq_left hj] at h
        rw [le_antisymm h (hpi.nonneg j), mul_zero]
    · rcases (hz.isParamLPPrimalFeasible.nonneg i).eq_or_lt with hi | hi
      · rw [← hi, mul_zero]
      · have hle : (Aᵀ *ᵥ pi) i ≤ c i := by
          simpa [h4 i, dualSystemRhs, hi] using hM (.inr (.inl (.inr i)))
        rw [le_antisymm hle (hpi.le_transpose_mulVec i), sub_self, zero_mul]
  · rintro ⟨hpi, hg⟩
    obtain ⟨hcs₁, hcs₂⟩ := (paramLP_complementary_slackness_iff hz.isParamLPPrimalFeasible
      hpi.isParamLPDualFeasible).mp
      (hpi.dotProduct_eq_paramLPValue.trans hz.dotProduct_eq_paramLPValue.symm)
    rintro ((s | s) | ((i | i) | (j | j)))
    · rw [h1 s]; exact (congrFun hg s).le
    · rw [h2 s]; exact neg_le_neg_iff.mpr (congrFun hg s).ge
    · rw [h3 i]; exact neg_le_neg_iff.mpr (hpi.isParamLPDualFeasible.le_transpose_mulVec i)
    · rw [h4 i]; dsimp only [dualSystemRhs]; split_ifs with hi
      · rcases mul_eq_zero.mp (hcs₂ i) with hzero | hzero
        · exact (sub_eq_zero.mp hzero).le
        · exact absurd hzero hi.ne'
      · exact le_rfl
    · rw [h5 j]; dsimp only [dualSystemRhs]
      exact neg_nonpos.mpr (hpi.isParamLPDualFeasible.nonneg j)
    · rw [h6 j]; dsimp only [dualSystemRhs]; split_ifs with hj
      · rcases mul_eq_zero.mp (hcs₁ j) with hzero | hzero
        · exact absurd (sub_eq_zero.mp hzero) hj.ne'
        · exact hzero.le
      · exact le_rfl

private lemma exists_perturb_dir_of_not_dualOptimal
    {A : Matrix k l ℝ} {B : Matrix k m ℝ} {b : k → ℝ} {c : l → ℝ} {x g : m → ℝ} {z : l → ℝ}
    (hz : ParamLPPrimalOptimal A B b c x z)
    (hno : ¬ ∃ pi : k → ℝ, ParamLPDualOptimal A B b c x pi ∧ Bᵀ *ᵥ pi = g) :
    ∃ (w : l → ℝ) (r : m → ℝ), (∀ i, z i = 0 → 0 ≤ w i) ∧
      (∀ j, (A *ᵥ z) j = (B *ᵥ x + b) j → (A *ᵥ w) j ≤ (B *ᵥ r) j) ∧ g ⬝ᵥ r < c ⬝ᵥ w := by
  classical
  have hno' : ¬ ∃ pi : k → ℝ, dualSystemMatrix A B b x z *ᵥ pi ≤ dualSystemRhs c z g := by
    rintro ⟨pi, hpi⟩; exact hno ⟨pi, (dualSystemMatrix_mulVec_le_iff hz pi).mp hpi⟩
  have hdual : ∃ u : (m ⊕ m) ⊕ (l ⊕ l) ⊕ (k ⊕ k) → ℝ,
      0 ≤ u ∧ (dualSystemMatrix A B b x z)ᵀ *ᵥ u = 0 ∧ u ⬝ᵥ dualSystemRhs c z g < 0 := by
    by_contra hcon; exact hno' (((dualSystemMatrix A B b x z).exists_mulVec_le_iff_not_exists_dual
      (dualSystemRhs c z g)).mpr hcon)
  obtain ⟨u, hu0, hMu, hurhs⟩ := hdual
  let w : l → ℝ := fun i ↦
    u (.inr (.inl (.inl i))) - if 0 < z i then u (.inr (.inl (.inr i))) else 0
  let r : m → ℝ := fun s ↦ u (.inl (.inl s)) - u (.inl (.inr s))
  refine ⟨w, r, fun i hi ↦ ?_, fun j hj ↦ ?_, ?_⟩
  · have hnot : ¬ 0 < z i := by rw [hi]; exact lt_irrefl 0
    simp only [w, hnot, ↓reduceIte, sub_zero]; exact hu0 (.inr (.inl (.inl i)))
  · have hMj := congrFun hMu j
    simp only [dualSystemMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.of_apply, Fintype.sum_sum_type, Pi.zero_apply, neg_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_neg_distrib] at hMj
    have hsum6 : (∑ x_1 : k, (if ∑ x_2 : l, A x_1 x_2 * z x_2 < (B *ᵥ x + b) x_1 then
        (if x_1 = j then u (.inr (.inr (.inr x_1))) else 0) else 0)) = 0 :=
      Finset.sum_eq_zero fun j' _ ↦ by
        split_ifs with h1 h2
        · subst h2; exact absurd hj (by simpa [Matrix.mulVec, dotProduct] using h1.ne)
        · rfl
        · rfl
    rw [hsum6, add_zero] at hMj
    have hBr : (B *ᵥ r) j =
        (∑ s : m, B j s * u (.inl (.inl s))) - ∑ s : m, B j s * u (.inl (.inr s)) := by
      simp [r, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    have hAw : (A *ᵥ w) j = (∑ i : l, A j i * u (.inr (.inl (.inl i)))) -
        ∑ i : l, (if 0 < z i then A j i * u (.inr (.inl (.inr i))) else 0) := by
      simp only [w, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    have hsj : 0 ≤ u (.inr (.inr (.inl j))) := hu0 (.inr (.inr (.inl j)))
    linarith
  · simp only [dualSystemRhs, dotProduct, Fintype.sum_sum_type, mul_zero, Finset.sum_const_zero,
      add_zero, mul_neg, Finset.sum_neg_distrib] at hurhs
    have hgr : g ⬝ᵥ r = (∑ s : m, u (.inl (.inl s)) * g s) - ∑ s : m, u (.inl (.inr s)) * g s := by
      simp [r, dotProduct, mul_sub, Finset.sum_sub_distrib, mul_comm]
    have hcw : c ⬝ᵥ w = (∑ i : l, u (.inr (.inl (.inl i))) * c i) -
        ∑ i : l, u (.inr (.inl (.inr i))) * (if 0 < z i then c i else 0) := by
      simp only [w, dotProduct, mul_sub, Finset.sum_sub_distrib]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by
        first | exact mul_comm _ _ | split_ifs <;> ring
    linarith

/-- **Exact supergradient characterization of parametric LP value functions**: for
`x ∈ ParamLPDomain A B b c`, `g` is a supergradient of `paramLPValue A B b c` on
`ParamLPDomain A B b c` at `x` iff `g = Bᵀ *ᵥ pi` for some dual optimal `pi` at `x`. -/
theorem mem_supergrad_paramLPValue_iff
    {A : Matrix k l ℝ} {B : Matrix k m ℝ} {b : k → ℝ} {c : l → ℝ} {x g : m → ℝ}
    (hx : x ∈ ParamLPDomain A B b c) :
    (∀ t ∈ ParamLPDomain A B b c,
        paramLPValue A B b c t ≤ paramLPValue A B b c x + g ⬝ᵥ (t - x)) ↔
      ∃ pi : k → ℝ, ParamLPDualOptimal A B b c x pi ∧ Bᵀ *ᵥ pi = g := by
  constructor
  · intro hsup; by_contra hno
    obtain ⟨z, pi₀, hz, hpi₀, _⟩ := exists_paramLPPrimalOptimal_and_dualOptimal_of_mem_domain hx
    obtain ⟨w, r, hw, hwr, hgr_lt⟩ := exists_perturb_dir_of_not_dualOptimal hz hno
    obtain ⟨ε, hε_pos, hz_eps⟩ :=
      exists_pos_paramLPPrimalFeasible_add_smul hz.isParamLPPrimalFeasible hw hwr
    let t : m → ℝ := x + ε • r
    have ht_dom : t ∈ ParamLPDomain A B b c := mem_paramLPDomain_of_feasible_of_dualFeasible
      ⟨z + ε • w, hz_eps⟩ ⟨pi₀, hpi₀.isParamLPDualFeasible⟩
    have hval_ge : c ⬝ᵥ z + ε * (c ⬝ᵥ w) ≤ paramLPValue A B b c t := by
      have hle := le_paramLPValue_of_feasible ht_dom hz_eps
      rwa [dotProduct_add, dotProduct_smul, smul_eq_mul] at hle
    have hval_le : paramLPValue A B b c t ≤ c ⬝ᵥ z + ε * (g ⬝ᵥ r) := by
      have hle := hsup t ht_dom; have hsub : t - x = ε • r := by simp [t]
      rwa [← hz.dotProduct_eq_paramLPValue, hsub, dotProduct_smul, smul_eq_mul] at hle
    exact not_lt_of_ge (le_of_mul_le_mul_left (by linarith) hε_pos) hgr_lt
  · rintro ⟨pi, hpi, rfl⟩ t ht
    obtain ⟨z_t, _, hz_t, _, _⟩ := exists_paramLPPrimalOptimal_and_dualOptimal_of_mem_domain ht
    have hweak := paramLP_weak_duality hz_t.isParamLPPrimalFeasible hpi.isParamLPDualFeasible
    have hswap : (Bᵀ *ᵥ pi) ⬝ᵥ (t - x) = (B *ᵥ t + b) ⬝ᵥ pi - (B *ᵥ x + b) ⬝ᵥ pi := by
      have h1 : (Bᵀ *ᵥ pi) ⬝ᵥ (t - x) = (B *ᵥ (t - x)) ⬝ᵥ pi := by
        rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]
      have h2 : B *ᵥ (t - x) = (B *ᵥ t + b) - (B *ᵥ x + b) := by rw [Matrix.mulVec_sub]; abel
      rw [h1, h2, sub_dotProduct]
    rw [← hz_t.dotProduct_eq_paramLPValue, ← hpi.dotProduct_eq_paramLPValue, hswap]; linarith

/-- Hilbert-space (`EuclideanSpace ℝ m`) inner-product specialization of
`LinearProgramming.mem_supergrad_paramLPValue_iff`. -/
theorem mem_supergrad_paramLPValue_euclideanSpace_iff
    {A : Matrix k l ℝ} {B : Matrix k m ℝ} {b : k → ℝ} {c : l → ℝ}
    {x g : EuclideanSpace ℝ m} (hx : x.ofLp ∈ ParamLPDomain A B b c) :
    (∀ t : EuclideanSpace ℝ m, t.ofLp ∈ ParamLPDomain A B b c →
        paramLPValue A B b c t.ofLp ≤ paramLPValue A B b c x.ofLp + ⟪g, t - x⟫_ℝ) ↔
      ∃ pi : k → ℝ, ParamLPDualOptimal A B b c x.ofLp pi ∧ WithLp.toLp 2 (Bᵀ *ᵥ pi) = g := by
  have hiff : (∀ t : EuclideanSpace ℝ m, t.ofLp ∈ ParamLPDomain A B b c →
      paramLPValue A B b c t.ofLp ≤ paramLPValue A B b c x.ofLp + ⟪g, t - x⟫_ℝ) ↔
      ∀ t ∈ ParamLPDomain A B b c,
        paramLPValue A B b c t ≤ paramLPValue A B b c x.ofLp + g.ofLp ⬝ᵥ (t - x.ofLp) := by
    refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
    · have h1 := h (WithLp.toLp 2 t) ht
      have hinner : ⟪g, WithLp.toLp 2 t - x⟫_ℝ = g.ofLp ⬝ᵥ (t - x.ofLp) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct_comm]
      rwa [hinner] at h1
    · have h1 := h t.ofLp ht
      have hinner : ⟪g, t - x⟫_ℝ = g.ofLp ⬝ᵥ (t.ofLp - x.ofLp) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct_comm]
      rwa [← hinner] at h1
  rw [hiff, mem_supergrad_paramLPValue_iff hx]
  exact exists_congr fun pi ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ by rw [h], fun h ↦ by simpa using congrArg WithLp.ofLp h⟩

/-- Convex subdifferential (`TauCeti.subdifferential`) specialization of
`LinearProgramming.mem_supergrad_paramLPValue_iff`. -/
theorem neg_mem_subdifferential_neg_paramLPValue_iff
    {A : Matrix k l ℝ} {B : Matrix k m ℝ} {b : k → ℝ} {c : l → ℝ} {x g : m → ℝ}
    (hx : x ∈ ParamLPDomain A B b c) [DecidablePred (· ∈ ParamLPDomain A B b c)] :
    -WithLp.toLp 2 g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ m))
        (fun y : EuclideanSpace ℝ m ↦ if y.ofLp ∈ ParamLPDomain A B b c then
          ((-paramLPValue A B b c y.ofLp : ℝ) : EReal) else ⊤) (WithLp.toLp 2 x) ↔
      ∃ pi : k → ℝ, ParamLPDualOptimal A B b c x pi ∧ Bᵀ *ᵥ pi = g := by
  let Ω : Set (EuclideanSpace ℝ m) := {y | y.ofLp ∈ ParamLPDomain A B b c}
  have hxΩ : WithLp.toLp 2 x ∈ Ω := hx
  change -WithLp.toLp 2 g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ m))
    (fun y : EuclideanSpace ℝ m ↦
      if y ∈ Ω then ((-paramLPValue A B b c y.ofLp : ℝ) : EReal) else ⊤)
    (WithLp.toLp 2 x) ↔ _
  rw [TauCeti.mem_subdifferential_ite_iff (B := innerₗ (EuclideanSpace ℝ m))
    (y := -WithLp.toLp 2 g) (Ω := Ω)
    (u := fun y : EuclideanSpace ℝ m ↦ -paramLPValue A B b c y.ofLp) hxΩ]
  have hiff :
      (∀ t : EuclideanSpace ℝ m, t ∈ Ω → -paramLPValue A B b c (WithLp.toLp 2 x).ofLp +
          (innerₗ (EuclideanSpace ℝ m)) (t - WithLp.toLp 2 x) (-WithLp.toLp 2 g) ≤
          -paramLPValue A B b c t.ofLp) ↔
      ∀ t : EuclideanSpace ℝ m, t.ofLp ∈ ParamLPDomain A B b c →
        paramLPValue A B b c t.ofLp ≤ paramLPValue A B b c (WithLp.toLp 2 x).ofLp +
          ⟪WithLp.toLp 2 g, t - WithLp.toLp 2 x⟫_ℝ := by
    refine forall₂_congr fun t _ ↦ ?_
    rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm]; constructor <;> intro h <;> linarith
  rw [hiff, mem_supergrad_paramLPValue_euclideanSpace_iff (x := WithLp.toLp 2 x)
    (g := WithLp.toLp 2 g) hx]
  exact exists_congr fun pi ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ by simpa using congrArg WithLp.ofLp h, fun h ↦ by rw [h]⟩

/-- When `0 ≤ b`, `0 ≤ B` entrywise, and the parametric dual is feasible, every nonnegative
parameter vector `x ≥ 0` lies in `ParamLPDomain A B b c` (witnessed by `z = 0`). -/
theorem nonnegOrthant_subset_paramLPDomain
    {A : Matrix k l ℝ} {B : Matrix k m ℝ} {b : k → ℝ} {c : l → ℝ}
    (hb : ∀ j, 0 ≤ b j) (hB : ∀ j s, 0 ≤ B j s) (hD : ∃ pi₀, ParamLPDualFeasible A c pi₀) :
    {x : m → ℝ | ∀ s, 0 ≤ x s} ⊆ ParamLPDomain A B b c := by
  intro x hx
  refine mem_paramLPDomain_of_feasible_of_dualFeasible ⟨0, fun j ↦ ?_, fun _ ↦ le_rfl⟩ hD
  rw [Matrix.mulVec_zero, Pi.zero_apply, Pi.add_apply]
  exact add_nonneg (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hB j s) (hx s)) (hb j)

/-- For entrywise nonnegative `A ≥ 0` with `B = 1`, `b = 0`, and feasible dual,
`ParamLPDomain A 1 0 c` coincides with the nonnegative orthant `{x : m → ℝ | ∀ j, 0 ≤ x j}`. -/
theorem paramLPDomain_eq_nonnegOrthant_of_nonneg [DecidableEq m]
    {A : Matrix m l ℝ} {c : l → ℝ} (hA : ∀ j i, 0 ≤ A j i)
    (hD : ∃ pi₀, ParamLPDualFeasible A c pi₀) :
    ParamLPDomain A (1 : Matrix m m ℝ) 0 c = {x : m → ℝ | ∀ j, 0 ≤ x j} := by
  refine subset_antisymm ?_ (nonnegOrthant_subset_paramLPDomain (fun _ ↦ le_rfl)
    (fun j s ↦ by by_cases h : j = s <;> simp [Matrix.one_apply, h]) hD)
  intro x hx; obtain ⟨z, hz⟩ := hx.1; intro j
  have hAz : 0 ≤ (A *ᵥ z) j := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hA j i) (hz.nonneg i)
  have hle := hz.mulVec_le j
  simp only [Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply, add_zero] at hle
  exact hAz.trans hle

/-- Nonnegative-orthant supergradient characterization when `ParamLPDomain A B b c` equals
`{x : m → ℝ | ∀ s, 0 ≤ x s}`. -/
theorem mem_orthantSupergrad_paramLPValue_iff
    {A : Matrix k l ℝ} {B : Matrix k m ℝ} {b : k → ℝ} {c : l → ℝ}
    (hDom : ParamLPDomain A B b c = {x : m → ℝ | ∀ s, 0 ≤ x s})
    {x g : m → ℝ} (hx : ∀ s, 0 ≤ x s) :
    (∀ t : m → ℝ, (∀ s, 0 ≤ t s) →
        paramLPValue A B b c t ≤ paramLPValue A B b c x + g ⬝ᵥ (t - x)) ↔
      ∃ pi : k → ℝ, ParamLPDualOptimal A B b c x pi ∧ Bᵀ *ᵥ pi = g := by
  have hxDom : x ∈ ParamLPDomain A B b c := hDom ▸ hx
  simpa [hDom] using mem_supergrad_paramLPValue_iff (A := A) (B := B) (b := b) (c := c) hxDom

end Supergradient

/-! ### 4. Nontrivial `Fin 2` supergradient and domain witnesses -/

section Witnesses

private def witnessA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun j i ↦ if j = 1 ∧ i = 1 then 0 else 1

private def witnessB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun j s ↦ if j = 0 ∧ s = 0 then 2 else if j = 1 ∧ s = 0 then 0 else 1

private def witnessC : Fin 2 → ℝ := ![3, 1]

private lemma witness_primalFeas_iff (x z : Fin 2 → ℝ) :
    ParamLPPrimalFeasible witnessA witnessB 0 x z ↔
      (z 0 + z 1 ≤ 2 * x 0 + x 1 ∧ z 0 ≤ x 1) ∧ (0 ≤ z 0 ∧ 0 ≤ z 1) := by
  rw [paramLPPrimalFeasible_iff, Fin.forall_fin_two, Fin.forall_fin_two]
  simp [witnessA, witnessB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma witness_dualFeas_iff (pi : Fin 2 → ℝ) :
    ParamLPDualFeasible witnessA witnessC pi ↔
      (3 ≤ pi 0 + pi 1 ∧ 1 ≤ pi 0) ∧ (0 ≤ pi 0 ∧ 0 ≤ pi 1) := by
  rw [paramLPDualFeasible_iff, Fin.forall_fin_two, Fin.forall_fin_two]
  simp [witnessA, witnessC, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma witness_eval_eq (x z pi : Fin 2 → ℝ) :
    witnessC ⬝ᵥ z = 3 * z 0 + z 1 ∧
      (witnessB *ᵥ x + 0) ⬝ᵥ pi = (2 * x 0 + x 1) * pi 0 + x 1 * pi 1 ∧
      witnessBᵀ *ᵥ pi = ![2 * pi 0, pi 0 + pi 1] := by
  refine ⟨?_, ?_, ?_⟩
  · simp [witnessC, dotProduct, Fin.sum_univ_two]
  · simp [witnessB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext s; fin_cases s <;> simp [witnessB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma witness_supergrad_of_cert (x z pi g : Fin 2 → ℝ)
    (hz : (z 0 + z 1 ≤ 2 * x 0 + x 1 ∧ z 0 ≤ x 1) ∧ (0 ≤ z 0 ∧ 0 ≤ z 1))
    (hpi : (3 ≤ pi 0 + pi 1 ∧ 1 ≤ pi 0) ∧ (0 ≤ pi 0 ∧ 0 ≤ pi 1))
    (hEq : 3 * z 0 + z 1 = (2 * x 0 + x 1) * pi 0 + x 1 * pi 1)
    (hg : ![2 * pi 0, pi 0 + pi 1] = g) :
    x ∈ ParamLPDomain witnessA witnessB 0 witnessC ∧
      (∀ t ∈ ParamLPDomain witnessA witnessB 0 witnessC,
        paramLPValue witnessA witnessB 0 witnessC t ≤
          paramLPValue witnessA witnessB 0 witnessC x + g ⬝ᵥ (t - x)) ∧
      ParamLPDualOptimal witnessA witnessB 0 witnessC x pi ∧ witnessBᵀ *ᵥ pi = g := by
  have hz' := (witness_primalFeas_iff x z).mpr hz
  have hpi' := (witness_dualFeas_iff pi).mpr hpi
  obtain ⟨hc, hbx, hbt⟩ := witness_eval_eq x z pi
  have hdom := mem_paramLPDomain_of_feasible_of_dualFeasible ⟨z, hz'⟩ ⟨pi, hpi'⟩
  have hopt := (paramLP_optimality_of_feasible_eq hz' hpi' (hc.trans (hEq.trans hbx.symm))).2
  exact ⟨hdom, (mem_supergrad_paramLPValue_iff hdom).mpr ⟨pi, hopt, hbt.trans hg⟩,
    hopt, hbt.trans hg⟩

/-- Positive `Fin 2` witness at a smooth point `x = ![1, 1]` with `g = ![2, 3] = Bᵀ *ᵥ ![1, 2]`.
-/
theorem exists_paramLP_supergrad_witness_fin2 :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (b c x g : Fin 2 → ℝ),
      x ∈ ParamLPDomain A B b c ∧
      (∀ t ∈ ParamLPDomain A B b c,
        paramLPValue A B b c t ≤ paramLPValue A B b c x + g ⬝ᵥ (t - x)) ∧
      ∃ pi : Fin 2 → ℝ, ParamLPDualOptimal A B b c x pi ∧ Bᵀ *ᵥ pi = g := by
  obtain ⟨hdom, hsup, hopt, hg⟩ := witness_supergrad_of_cert ![1, 1] ![1, 2] ![1, 2] ![2, 3]
    (by norm_num) (by norm_num) (by norm_num) (by ext s; fin_cases s <;> norm_num)
  exact ⟨witnessA, witnessB, 0, witnessC, ![1, 1], ![2, 3], hdom, hsup, ⟨![1, 2], hopt, hg⟩⟩

/-- Positive `Fin 2` witness at kink `x = ![0, 1]`: both `![2, 3]` and interior slope `![4, 3]`
are supergradients of `paramLPValue witnessA witnessB 0 witnessC` at `x`. -/
theorem exists_paramLP_kink_supergrad_witness_fin2 :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (b c x g₁ g₂ : Fin 2 → ℝ),
      x ∈ ParamLPDomain A B b c ∧ g₁ ≠ g₂ ∧
      (∀ t ∈ ParamLPDomain A B b c,
        paramLPValue A B b c t ≤ paramLPValue A B b c x + g₁ ⬝ᵥ (t - x)) ∧
      (∀ t ∈ ParamLPDomain A B b c,
        paramLPValue A B b c t ≤ paramLPValue A B b c x + g₂ ⬝ᵥ (t - x)) := by
  obtain ⟨hdom, hsup₁, _⟩ := witness_supergrad_of_cert ![0, 1] ![1, 0] ![1, 2] ![2, 3]
    (by norm_num) (by norm_num) (by norm_num) (by ext s; fin_cases s <;> norm_num)
  obtain ⟨_, hsup₂, _⟩ := witness_supergrad_of_cert ![0, 1] ![1, 0] ![2, 1] ![4, 3]
    (by norm_num) (by norm_num) (by norm_num) (by ext s; fin_cases s <;> norm_num)
  exact ⟨witnessA, witnessB, 0, witnessC, ![0, 1], ![2, 3], ![4, 3], hdom,
    fun h ↦ by have h0 := congrFun h 0; norm_num at h0, hsup₁, hsup₂⟩

/-- Negative `Fin 2` witness: at `x = ![1, 1]`, `g = ![4, 3]` is not a supergradient. -/
theorem exists_not_paramLP_supergrad_witness_fin2 :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (b c x g : Fin 2 → ℝ),
      x ∈ ParamLPDomain A B b c ∧
      ¬ (∀ t ∈ ParamLPDomain A B b c,
        paramLPValue A B b c t ≤ paramLPValue A B b c x + g ⬝ᵥ (t - x)) ∧
      ¬ ∃ pi : Fin 2 → ℝ, ParamLPDualOptimal A B b c x pi ∧ Bᵀ *ᵥ pi = g := by
  have hzx := (witness_primalFeas_iff ![1, 1] ![1, 2]).mpr (by norm_num)
  have hzt := (witness_primalFeas_iff ![0, 1] ![1, 0]).mpr (by norm_num)
  have hpi := (witness_dualFeas_iff ![1, 2]).mpr (by norm_num)
  obtain ⟨hc_x, hbx_x, _⟩ := witness_eval_eq ![1, 1] ![1, 2] ![1, 2]
  obtain ⟨hc_t, hbx_t, _⟩ := witness_eval_eq ![0, 1] ![1, 0] ![1, 2]
  obtain ⟨hx_dom, hval_x⟩ := mem_domain_and_paramLPValue_eq_of_feasible_eq hzx hpi
    (by rw [hc_x, hbx_x]; norm_num)
  obtain ⟨ht_dom, hval_t⟩ := mem_domain_and_paramLPValue_eq_of_feasible_eq hzt hpi
    (by rw [hc_t, hbx_t]; norm_num)
  have hnot_sup : ¬ (∀ t' ∈ ParamLPDomain witnessA witnessB 0 witnessC,
      paramLPValue witnessA witnessB 0 witnessC t' ≤
        paramLPValue witnessA witnessB 0 witnessC ![1, 1] +
          (![4, 3] : Fin 2 → ℝ) ⬝ᵥ (t' - ![1, 1])) := by
    intro hsup; have hle := hsup ![0, 1] ht_dom; rw [hval_t, hval_x, hc_t, hc_x] at hle
    simp [dotProduct, Fin.sum_univ_two] at hle; norm_num at hle
  exact ⟨witnessA, witnessB, 0, witnessC, ![1, 1], ![4, 3], hx_dom, hnot_sup,
    fun hpi_ex ↦ hnot_sup ((mem_supergrad_paramLPValue_iff hx_dom).mpr hpi_ex)⟩

/-- Negative `Fin 2` domain witness: `x = ![-1, 1] ∉ ParamLPDomain witnessA witnessB 0 witnessC`.
-/
theorem exists_not_mem_paramLPDomain_witness_fin2 :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (b c x : Fin 2 → ℝ), x ∉ ParamLPDomain A B b c := by
  refine ⟨witnessA, witnessB, 0, witnessC, ![-1, 1], fun hx ↦ ?_⟩
  obtain ⟨z, hz⟩ := hx.1
  obtain ⟨⟨h0, _⟩, hz0, hz1⟩ := (witness_primalFeas_iff ![-1, 1] z).mp hz
  norm_num at h0; linarith

end Witnesses

end LinearProgramming
