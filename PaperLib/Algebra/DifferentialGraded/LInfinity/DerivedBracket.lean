module

public import PaperLib.Algebra.DifferentialGraded.Lie
public import PaperLib.Algebra.DifferentialGraded.LInfinity.ThreeBracket
public import Mathlib.Algebra.CharP.Invertible

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Ring.NegOnePow

/-!
# Higher Derived Brackets for 3-Bracket $L_\infty$-Algebras

This module formalizes the Voronov--Uchino higher derived bracket construction producing
`3`-bracket $L_\infty$-algebras on abelian graded subspaces of a graded Lie algebra of degree `-1`,
its binary specialization to degree-`0` differential graded Lie algebras, and a nontrivial witness
over `ℚ`.

## Main declarations

- `PaperLib.LInfty.derivedBracketThreeOps`: multilinear operations of a `3`-bracket
  $L_\infty$-algebra from unary, binary, and ternary derived brackets `l₁`, `l₂`, `l₃`.
- `PaperLib.LInfty.derivedBracketThreeOps_zero`, `PaperLib.LInfty.derivedBracketThreeOps_one_def`,
  `PaperLib.LInfty.derivedBracketThreeOps_one_apply`,
  `PaperLib.LInfty.derivedBracketThreeOps_two_def`,
  `PaperLib.LInfty.derivedBracketThreeOps_two_apply`,
  `PaperLib.LInfty.derivedBracketThreeOps_three_def`,
  `PaperLib.LInfty.derivedBracketThreeOps_three_apply`,
  `PaperLib.LInfty.derivedBracketThreeOps_of_four_le`: definitional, evaluation, and vanishing
  lemmas for `derivedBracketThreeOps`.
- `PaperLib.LInfty.isLInftyAlgebra_derivedBracketThreeOps`: Voronov--Uchino higher derived bracket
  theorem for `3`-bracket $L_\infty$-algebras over any commutative ring `R` with `2` invertible.
- `PaperLib.LInfty.isDGLieAlgebra_derivedBracketTwo`: binary specialization (`ϕ₁ = 0`) yielding a
  degree-`0` differential graded Lie algebra `TauCeti.IsDGLieAlgebra 𝒜 0 l₂ l₁`.
-/

public section

namespace PaperLib.LInfty

/-! ### 1. Multilinear operations from unary, binary, and ternary derived brackets -/

section DerivedBrackets

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Multilinear operations of a `3`-bracket $L_\infty$-algebra formed from unary, binary, and
ternary derived brackets `l₁`, `l₂`, `l₃` (vanishing in arities `0` and `≥ 4`). -/
def derivedBracketThreeOps (l₁ : A →ₗ[R] A) (l₂ : A →ₗ[R] A →ₗ[R] A)
    (l₃ : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ A) A
  | 1 => ofUnary l₁
  | 2 => ofBinary l₂
  | 3 => ofTernary l₃
  | 0 | _ + 4 => 0

/-- Definitional formula for `derivedBracketThreeOps l₁ l₂ l₃ 0`. -/
@[simp]
theorem derivedBracketThreeOps_zero (l₁ : A →ₗ[R] A) (l₂ : A →ₗ[R] A →ₗ[R] A)
    (l₃ : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) : derivedBracketThreeOps l₁ l₂ l₃ 0 = 0 := by
  rfl

/-- Definitional formula for `derivedBracketThreeOps l₁ l₂ l₃ 1`. -/
theorem derivedBracketThreeOps_one_def (l₁ : A →ₗ[R] A) (l₂ : A →ₗ[R] A →ₗ[R] A)
    (l₃ : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) :
    derivedBracketThreeOps l₁ l₂ l₃ 1 = ofUnary l₁ := by
  rfl

/-- Evaluation formula for `derivedBracketThreeOps l₁ l₂ l₃ 1`. -/
@[simp, grind =]
theorem derivedBracketThreeOps_one_apply (l₁ : A →ₗ[R] A) (l₂ : A →ₗ[R] A →ₗ[R] A)
    (l₃ : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) (x : Fin 1 → A) :
    derivedBracketThreeOps l₁ l₂ l₃ 1 x = l₁ (x 0) := by
  rw [derivedBracketThreeOps_one_def, ofUnary_apply]

/-- Definitional formula for `derivedBracketThreeOps l₁ l₂ l₃ 2`. -/
theorem derivedBracketThreeOps_two_def (l₁ : A →ₗ[R] A) (l₂ : A →ₗ[R] A →ₗ[R] A)
    (l₃ : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) :
    derivedBracketThreeOps l₁ l₂ l₃ 2 = ofBinary l₂ := by
  rfl

/-- Evaluation formula for `derivedBracketThreeOps l₁ l₂ l₃ 2`. -/
@[simp, grind =]
theorem derivedBracketThreeOps_two_apply (l₁ : A →ₗ[R] A) (l₂ : A →ₗ[R] A →ₗ[R] A)
    (l₃ : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) (x : Fin 2 → A) :
    derivedBracketThreeOps l₁ l₂ l₃ 2 x = l₂ (x 0) (x 1) := by
  rw [derivedBracketThreeOps_two_def, ofBinary_apply]

/-- Definitional formula for `derivedBracketThreeOps l₁ l₂ l₃ 3`. -/
theorem derivedBracketThreeOps_three_def (l₁ : A →ₗ[R] A) (l₂ : A →ₗ[R] A →ₗ[R] A)
    (l₃ : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) :
    derivedBracketThreeOps l₁ l₂ l₃ 3 = ofTernary l₃ := by
  rfl

/-- Evaluation formula for `derivedBracketThreeOps l₁ l₂ l₃ 3`. -/
@[simp, grind =]
theorem derivedBracketThreeOps_three_apply (l₁ : A →ₗ[R] A) (l₂ : A →ₗ[R] A →ₗ[R] A)
    (l₃ : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) (x : Fin 3 → A) :
    derivedBracketThreeOps l₁ l₂ l₃ 3 x = l₃ (x 0) (x 1) (x 2) := by
  rw [derivedBracketThreeOps_three_def, ofTernary_apply]

/-- Vanishing of `derivedBracketThreeOps l₁ l₂ l₃ k` for `4 ≤ k`. -/
@[simp]
theorem derivedBracketThreeOps_of_four_le (l₁ : A →ₗ[R] A) (l₂ : A →ₗ[R] A →ₗ[R] A)
    (l₃ : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) {k : ℕ} (hk : 4 ≤ k) :
    derivedBracketThreeOps l₁ l₂ l₃ k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

end DerivedBrackets

/-! ### 2. Higher derived bracket identities and Voronov--Uchino theorem -/

section DerivedBracketProofs

private structure DerivedSetup {R L A : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ℤ → Submodule R L) (bracket : L →ₗ[R] L →ₗ[R] L)
    [AddCommGroup A] [Module R A] (𝒜 : ℤ → Submodule R A) (ι : A →ₗ[R] L)
    (μ₂ μ₁ ϕ₁ : L) (l₁ : A →ₗ[R] A) (l₂ : A →ₗ[R] A →ₗ[R] A)
    (l₃ : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) : Prop where
  lie : TauCeti.IsGradedLieAlgebra ℒ (-1) bracket
  inj : Function.Injective ι
  mem : ∀ ⦃p : ℤ⦄ ⦃x : A⦄, x ∈ 𝒜 p → ι x ∈ ℒ p
  comm : ∀ ⦃p q : ℤ⦄ ⦃x y : A⦄, x ∈ 𝒜 p → y ∈ 𝒜 q → bracket (ι x) (ι y) = 0
  hμ₂ : μ₂ ∈ ℒ 2
  hμ₁ : μ₁ ∈ ℒ 2
  hϕ₁ : ϕ₁ ∈ ℒ 2
  mc22 : bracket μ₂ μ₂ = 0
  mc12 : bracket μ₁ μ₂ = 0
  mc11 : bracket μ₁ μ₁ + (2 : R) • bracket μ₂ ϕ₁ = 0
  mc1p : bracket μ₁ ϕ₁ = 0
  mcpp : bracket ϕ₁ ϕ₁ = 0
  l1_mem : ∀ ⦃p : ℤ⦄ ⦃x : A⦄, x ∈ 𝒜 p → l₁ x ∈ 𝒜 (p + 1)
  l2_mem : ∀ ⦃p q : ℤ⦄ ⦃x y : A⦄, x ∈ 𝒜 p → y ∈ 𝒜 q → l₂ x y ∈ 𝒜 (p + q)
  l3_mem : ∀ ⦃p q r : ℤ⦄ ⦃x y z : A⦄,
    x ∈ 𝒜 p → y ∈ 𝒜 q → z ∈ 𝒜 r → l₃ x y z ∈ 𝒜 (p + q + r - 1)
  l1_eq : ∀ ⦃p : ℤ⦄ ⦃x : A⦄, x ∈ 𝒜 p → ι (l₁ x) = bracket μ₂ (ι x)
  l2_eq : ∀ ⦃p q : ℤ⦄ ⦃x y : A⦄, x ∈ 𝒜 p → y ∈ 𝒜 q →
    ι (l₂ x y) = (p - 1).negOnePow • bracket (bracket μ₁ (ι x)) (ι y)
  l3_eq : ∀ ⦃p q r : ℤ⦄ ⦃x y z : A⦄, x ∈ 𝒜 p → y ∈ 𝒜 q → z ∈ 𝒜 r →
    ι (l₃ x y z) = (q - 1).negOnePow • bracket (bracket (bracket ϕ₁ (ι x)) (ι y)) (ι z)

variable {R L A : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  {ℒ : ℤ → Submodule R L} {bracket : L →ₗ[R] L →ₗ[R] L}
  [AddCommGroup A] [Module R A] {𝒜 : ℤ → Submodule R A} {ι : A →ₗ[R] L}
  {μ₂ μ₁ ϕ₁ : L} {l₁ : A →ₗ[R] A} {l₂ : A →ₗ[R] A →ₗ[R] A}
  {l₃ : A →ₗ[R] A →ₗ[R] A →ₗ[R] A}

private lemma db_swap_right (S : DerivedSetup ℒ bracket 𝒜 ι μ₂ μ₁ ϕ₁ l₁ l₂ l₃)
    {p q r : ℤ} {x : L} {a b : A} (hx : x ∈ ℒ p) (ha : a ∈ 𝒜 q) (hb : b ∈ 𝒜 r) :
    bracket (bracket x (ι a)) (ι b) =
      ((q - 1) * (r - 1)).negOnePow • bracket (bracket x (ι b)) (ι a) := by
  have h1 := S.lie.jacobi hx (S.mem ha) (S.mem hb)
  rw [S.comm ha hb, map_zero] at h1
  have h2 : bracket (bracket x (ι a)) (ι b) =
      -(((p + -1) * (q + -1)).negOnePow • bracket (ι a) (bracket x (ι b))) :=
    eq_neg_of_add_eq_zero_left h1.symm
  rw [h2, S.lie.skew (S.mem ha) (S.lie.bracket_mem hx (S.mem hb)),
    smul_neg, neg_inj, smul_smul, ← Int.negOnePow_add]
  refine congrArg (· • _) ?_
  rw [Int.negOnePow_eq_iff]; exact ⟨(q - 1) * (1 - r), by ring⟩

private lemma db_sq_zero_mc [Invertible (2 : R)]
    (S : DerivedSetup ℒ bracket 𝒜 ι μ₂ μ₁ ϕ₁ l₁ l₂ l₃)
    {ξ y : L} {p : ℤ} (hξ : ξ ∈ ℒ 2) (hmc : bracket ξ ξ = 0) (hy : y ∈ ℒ p) :
    bracket ξ (bracket ξ y) = 0 := by
  have hj := S.lie.jacobi hξ hξ hy
  rw [hmc, map_zero, LinearMap.zero_apply, zero_add,
    show ((2 + -1) * (2 + -1) : ℤ) = 1 by norm_num, Int.negOnePow_one,
    Units.neg_smul, one_smul] at hj
  have h2 : (2 : R) • bracket ξ (bracket ξ y) = 0 := by
    rw [two_smul R]; conv_lhs => enter [2]; rw [hj]
    exact add_neg_cancel _
  simpa using congrArg (fun z : L ↦ ⅟(2 : R) • z) h2

private lemma db_μ1_μ1 [Invertible (2 : R)]
    (S : DerivedSetup ℒ bracket 𝒜 ι μ₂ μ₁ ϕ₁ l₁ l₂ l₃) {y : L} {p : ℤ} (hy : y ∈ ℒ p) :
    bracket μ₁ (bracket μ₁ y) = -bracket (bracket μ₂ ϕ₁) y := by
  have hj := S.lie.jacobi S.hμ₁ S.hμ₁ hy
  have hmc : bracket μ₁ μ₁ = -((2 : R) • bracket μ₂ ϕ₁) := eq_neg_of_add_eq_zero_left S.mc11
  rw [hmc, map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply,
    show ((2 + -1) * (2 + -1) : ℤ) = 1 by norm_num, Int.negOnePow_one,
    Units.neg_smul, one_smul] at hj
  have h2 : (2 : R) • bracket μ₁ (bracket μ₁ y) = (2 : R) • (-bracket (bracket μ₂ ϕ₁) y) := by
    rw [two_smul R, smul_neg]; conv_lhs => enter [2]; rw [hj]
    abel
  simpa using congrArg (fun z : L ↦ ⅟(2 : R) • z) h2

private lemma db_l2_skew (S : DerivedSetup ℒ bracket 𝒜 ι μ₂ μ₁ ϕ₁ l₁ l₂ l₃)
    {p q : ℤ} {a b : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) :
    l₂ b a = -(p * q).negOnePow • l₂ a b := by
  apply S.inj
  rw [LinearMap.map_smul_of_tower, S.l2_eq hb ha, S.l2_eq ha hb,
    db_swap_right S S.hμ₁ hb ha, smul_smul, smul_smul]
  refine congrArg (· • _) ?_
  rw [neg_mul, ← Int.negOnePow_add, ← Int.negOnePow_add]
  exact Int.negOnePow_eq_neg_of_odd_sub ⟨-p, by ring⟩

private lemma db_l3_swap01 (S : DerivedSetup ℒ bracket 𝒜 ι μ₂ μ₁ ϕ₁ l₁ l₂ l₃)
    {p q r : ℤ} {a b c : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) (hc : c ∈ 𝒜 r) :
    l₃ b a c = -(p * q).negOnePow • l₃ a b c := by
  apply S.inj
  rw [LinearMap.map_smul_of_tower, S.l3_eq hb ha hc, S.l3_eq ha hb hc,
    db_swap_right S S.hϕ₁ hb ha, LinearMap.map_smul_of_tower, LinearMap.smul_apply,
    smul_smul, smul_smul]
  refine congrArg (· • _) ?_
  rw [neg_mul, ← Int.negOnePow_add, ← Int.negOnePow_add]
  exact Int.negOnePow_eq_neg_of_odd_sub ⟨-q, by ring⟩

private lemma db_l3_swap12 (S : DerivedSetup ℒ bracket 𝒜 ι μ₂ μ₁ ϕ₁ l₁ l₂ l₃)
    {p q r : ℤ} {a b c : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) (hc : c ∈ 𝒜 r) :
    l₃ a c b = -(q * r).negOnePow • l₃ a b c := by
  apply S.inj
  rw [LinearMap.map_smul_of_tower, S.l3_eq ha hc hb, S.l3_eq ha hb hc,
    db_swap_right S (S.lie.bracket_mem S.hϕ₁ (S.mem ha)) hc hb, smul_smul, smul_smul]
  refine congrArg (· • _) ?_
  rw [neg_mul, ← Int.negOnePow_add, ← Int.negOnePow_add]
  exact Int.negOnePow_eq_neg_of_odd_sub ⟨-q, by ring⟩

private lemma db_comm_ξ (S : DerivedSetup ℒ bracket 𝒜 ι μ₂ μ₁ ϕ₁ l₁ l₂ l₃)
    {k q : ℤ} {ξ : L} {u y : A} (hξ : ξ ∈ ℒ 2) (hu : u ∈ 𝒜 k) (hy : y ∈ 𝒜 q) :
    bracket (bracket ξ (ι u)) (ι y) = -((k - 1).negOnePow • bracket (ι u) (bracket ξ (ι y))) := by
  have hj := S.lie.jacobi hξ (S.mem hu) (S.mem hy)
  rw [S.comm hu hy, map_zero, show ((2 + -1) * (k + -1)).negOnePow = (k - 1).negOnePow by
    congr 1; ring] at hj
  exact eq_neg_of_add_eq_zero_left hj.symm

private lemma db_comm_ξ_flip (S : DerivedSetup ℒ bracket 𝒜 ι μ₂ μ₁ ϕ₁ l₁ l₂ l₃)
    {k q : ℤ} {ξ : L} {u y : A} (hξ : ξ ∈ ℒ 2) (hu : u ∈ 𝒜 k) (hy : y ∈ 𝒜 q) :
    bracket (ι u) (bracket ξ (ι y)) =
      -((k - 1).negOnePow • bracket (bracket ξ (ι u)) (ι y)) := by
  have h := congrArg ((k - 1).negOnePow • ·) (db_comm_ξ S hξ hu hy)
  rw [smul_neg, smul_smul, Int.units_mul_self, one_smul] at h
  exact neg_eq_iff_eq_neg.mp h.symm

private lemma db_l2_left (S : DerivedSetup ℒ bracket 𝒜 ι μ₂ μ₁ ϕ₁ l₁ l₂ l₃)
    {k q : ℤ} {u y : A} (hu : u ∈ 𝒜 k) (hy : y ∈ 𝒜 q) :
    ι (l₂ u y) = -bracket (ι u) (bracket μ₁ (ι y)) := by
  rw [S.l2_eq hu hy, db_comm_ξ S S.hμ₁ hu hy, smul_neg, smul_smul, Int.units_mul_self, one_smul]

private lemma db_l3_left_outer (S : DerivedSetup ℒ bracket 𝒜 ι μ₂ μ₁ ϕ₁ l₁ l₂ l₃)
    {k q r : ℤ} {u y z : A} (hu : u ∈ 𝒜 k) (hy : y ∈ 𝒜 q) (hz : z ∈ 𝒜 r) :
    ι (l₃ u y z) = -(q - 1 + (k - 1)).negOnePow •
      bracket (bracket (ι u) (bracket ϕ₁ (ι y))) (ι z) := by
  rw [S.l3_eq hu hy hz, db_comm_ξ S S.hϕ₁ hu hy, map_neg, LinearMap.map_smul_of_tower,
    LinearMap.neg_apply, LinearMap.smul_apply, smul_neg, smul_smul, ← Int.negOnePow_add,
    Units.neg_smul]

private lemma db_l3_left (S : DerivedSetup ℒ bracket 𝒜 ι μ₂ μ₁ ϕ₁ l₁ l₂ l₃)
    {k q r : ℤ} {u y z : A} (hu : u ∈ 𝒜 k) (hy : y ∈ 𝒜 q) (hz : z ∈ 𝒜 r) :
    ι (l₃ u y z) = -(q - 1 + (k - 1)).negOnePow •
      bracket (ι u) (bracket (bracket ϕ₁ (ι y)) (ι z)) := by
  rw [db_l3_left_outer S hu hy hz]
  have hj := S.lie.jacobi (S.mem hu) (S.lie.bracket_mem S.hϕ₁ (S.mem hy)) (S.mem hz)
  rw [S.comm hu hz, map_zero, smul_zero, add_zero] at hj
  rw [hj]

private lemma db_jacobi_pair (S : DerivedSetup ℒ bracket 𝒜 ι μ₂ μ₁ ϕ₁ l₁ l₂ l₃)
    {α β γ : ℤ} {X Y : L} {w : A} (hX : X ∈ ℒ α) (hY : Y ∈ ℒ β) (hw : w ∈ 𝒜 γ) :
    bracket (bracket X (ι w)) Y =
      ((β - 1) * (γ - 1) + (α - 1) * (β + γ - 2)).negOnePow • bracket (bracket Y (ι w)) X +
        ((β - 1) * (γ - 1)).negOnePow • bracket (bracket X Y) (ι w) := by
  have hj := S.lie.jacobi hX (S.mem hw) hY
  rw [S.lie.skew hY (S.mem hw), map_neg, LinearMap.map_smul_of_tower,
    S.lie.skew (S.lie.bracket_mem hY (S.mem hw)) hX,
    S.lie.skew (S.lie.bracket_mem hX hY) (S.mem hw)] at hj
  simp only [smul_neg, neg_neg, smul_smul, ← Int.negOnePow_add] at hj
  have hlhs : bracket (bracket X (ι w)) Y =
      ((β + -1) * (γ + -1) + (α + -1) * (β + γ + -1 + -1)).negOnePow •
        bracket (bracket Y (ι w)) X +
      ((α + -1) * (γ + -1) + (γ + -1) * (α + β + -1 + -1)).negOnePow •
        bracket (bracket X Y) (ι w) := by
    have hsub := eq_sub_of_add_eq hj.symm
    simpa [sub_eq_add_neg, add_assoc, mul_comm] using hsub
  rw [hlhs]; congr 1
  · refine congrArg (· • _) ?_
    rw [Int.negOnePow_eq_iff]; exact ⟨0, by ring⟩
  · refine congrArg (· • _) ?_
    rw [Int.negOnePow_eq_iff]; exact ⟨(γ - 1) * (α - 1), by ring⟩

private lemma db_pair_BP (S : DerivedSetup ℒ bracket 𝒜 ι μ₂ μ₁ ϕ₁ l₁ l₂ l₃)
    {a b c d : ℤ} {ξ₁ ξ₂ : L} {u v w z : A} (hξ₁ : ξ₁ ∈ ℒ 2) (hξ₂ : ξ₂ ∈ ℒ 2)
    (hu : u ∈ 𝒜 a) (hv : v ∈ 𝒜 b) (hw : w ∈ 𝒜 c) (hz : z ∈ 𝒜 d) :
    bracket (bracket (bracket (bracket ξ₁ (ι u)) (ι v)) (ι z)) (bracket ξ₂ (ι w)) =
      (c * (d - 1) + (a + b - 1) * (c + d - 1)).negOnePow •
        bracket (bracket (bracket ξ₂ (ι w)) (ι z)) (bracket (bracket ξ₁ (ι u)) (ι v)) +
      (c * (d - 1)).negOnePow •
        bracket (bracket (bracket (bracket ξ₁ (ι u)) (ι v)) (bracket ξ₂ (ι w))) (ι z) := by
  have h := db_jacobi_pair S (S.lie.bracket_mem (S.lie.bracket_mem hξ₁ (S.mem hu)) (S.mem hv))
    (S.lie.bracket_mem hξ₂ (S.mem hw)) hz
  rwa [show (2 + a + -1 + b + -1 - 1 : ℤ) = a + b - 1 by ring,
    show (2 + c + -1 - 1 : ℤ) = c by ring,
    show (2 + c + -1 + d - 2 : ℤ) = c + d - 1 by ring] at h

private lemma db_pair_BB (S : DerivedSetup ℒ bracket 𝒜 ι μ₂ μ₁ ϕ₁ l₁ l₂ l₃)
    {a b c e f : ℤ} {ξ₁ ξ₂ : L} {u v w s t : A} (hξ₁ : ξ₁ ∈ ℒ 2) (hξ₂ : ξ₂ ∈ ℒ 2)
    (hu : u ∈ 𝒜 a) (hv : v ∈ 𝒜 b) (hw : w ∈ 𝒜 c) (hs : s ∈ 𝒜 e) (ht : t ∈ 𝒜 f) :
    bracket (bracket (bracket (bracket ξ₁ (ι u)) (ι v)) (ι t))
        (bracket (bracket ξ₂ (ι w)) (ι s)) =
      ((c + e - 1) * (f - 1) + (a + b - 1) * (c + e + f - 2)).negOnePow •
        bracket (bracket (bracket (bracket ξ₂ (ι w)) (ι s)) (ι t))
          (bracket (bracket ξ₁ (ι u)) (ι v)) +
      ((c + e - 1) * (f - 1)).negOnePow •
        bracket (bracket (bracket (bracket ξ₁ (ι u)) (ι v))
          (bracket (bracket ξ₂ (ι w)) (ι s))) (ι t) := by
  have h := db_jacobi_pair S (S.lie.bracket_mem (S.lie.bracket_mem hξ₁ (S.mem hu)) (S.mem hv))
    (S.lie.bracket_mem (S.lie.bracket_mem hξ₂ (S.mem hw)) (S.mem hs)) ht
  rwa [show (2 + a + -1 + b + -1 - 1 : ℤ) = a + b - 1 by ring,
    show (2 + c + -1 + e + -1 - 1 : ℤ) = c + e - 1 by ring,
    show (2 + c + -1 + e + -1 + f - 2 : ℤ) = c + e + f - 2 by ring] at h

private lemma db_pair_PPm (S : DerivedSetup ℒ bracket 𝒜 ι μ₂ μ₁ ϕ₁ l₁ l₂ l₃)
    {a b c : ℤ} {u v w : A} (hu : u ∈ 𝒜 a) (hv : v ∈ 𝒜 b) (hw : w ∈ 𝒜 c) :
    bracket (bracket (bracket ϕ₁ (ι u)) (ι w)) (bracket μ₁ (ι v)) =
      ((b - 1) + b * (c - 1) + a * (b + c - 1)).negOnePow •
        bracket (ι (l₂ v w)) (bracket ϕ₁ (ι u)) +
      (b * (c - 1)).negOnePow •
        bracket (bracket (bracket ϕ₁ (ι u)) (bracket μ₁ (ι v))) (ι w) := by
  have h := db_jacobi_pair S (S.lie.bracket_mem S.hϕ₁ (S.mem hu))
    (S.lie.bracket_mem S.hμ₁ (S.mem hv)) hw
  have h0' : bracket (bracket (bracket μ₁ (ι v)) (ι w)) (bracket ϕ₁ (ι u)) =
      (b - 1).negOnePow • bracket (ι (l₂ v w)) (bracket ϕ₁ (ι u)) := by
    rw [S.l2_eq hv hw, LinearMap.map_smul_of_tower, LinearMap.smul_apply, smul_smul,
      Int.units_mul_self, one_smul]
  rw [h0', smul_smul, ← Int.negOnePow_add] at h
  rw [show (2 + a + -1 - 1 : ℤ) = a by ring, show (2 + b + -1 - 1 : ℤ) = b by ring,
    show (2 + b + -1 + c - 2 : ℤ) = b + c - 1 by ring] at h
  refine h.trans ?_; congr 1
  refine congrArg (· • _) ?_; congr 1; ring

private lemma db_jacobi_1 [Invertible (2 : R)]
    (S : DerivedSetup ℒ bracket 𝒜 ι μ₂ μ₁ ϕ₁ l₁ l₂ l₃)
    {d : Fin 1 → ℤ} {x : Fin 1 → A} (hx : ∀ a, x a ∈ 𝒜 (d a)) :
    linftyJacobiTerm (derivedBracketThreeOps l₁ l₂ l₃) 1 d x = 0 := by
  rw [linftyJacobiTerm_one_eq]
  simp only [derivedBracketThreeOps_one_apply, Matrix.cons_val_zero]
  suffices h : l₁ (l₁ (x 0)) = 0 by rw [h, neg_zero]
  apply S.inj; rw [map_zero, S.l1_eq (S.l1_mem (hx 0)), S.l1_eq (hx 0)]
  exact db_sq_zero_mc S S.hμ₂ S.mc22 (S.mem (hx 0))

private lemma db_jacobi_2 (S : DerivedSetup ℒ bracket 𝒜 ι μ₂ μ₁ ϕ₁ l₁ l₂ l₃)
    {d : Fin 2 → ℤ} {x : Fin 2 → A} (hx : ∀ a, x a ∈ 𝒜 (d a)) :
    linftyJacobiTerm (derivedBracketThreeOps l₁ l₂ l₃) 2 d x = 0 := by
  rw [linftyJacobiTerm_two_eq]
  simp only [derivedBracketThreeOps_one_apply, derivedBracketThreeOps_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  apply S.inj
  have h12 : bracket μ₂ (bracket μ₁ (ι (x 0))) = -bracket μ₁ (bracket μ₂ (ι (x 0))) := by
    have hj := S.lie.jacobi S.hμ₂ S.hμ₁ (S.mem (hx 0))
    have h21 : bracket μ₂ μ₁ = 0 := by rw [S.lie.skew S.hμ₁ S.hμ₂, S.mc12, smul_zero, neg_zero]
    rw [h21, map_zero, LinearMap.zero_apply, zero_add,
      show ((2 + -1) * (2 + -1) : ℤ) = 1 by norm_num, Int.negOnePow_one,
      Units.neg_smul, one_smul] at hj
    exact hj
  have hj := S.lie.jacobi S.hμ₂ (S.lie.bracket_mem S.hμ₁ (S.mem (hx 0))) (S.mem (hx 1))
  rw [show ((2 + -1) * (2 + d 0 + -1 + -1)).negOnePow = (d 0).negOnePow by congr 1; ring] at hj
  simp only [map_add, map_neg, map_sub, map_zero, LinearMap.map_smul_of_tower]
  rw [S.l1_eq (S.l2_mem (hx 0) (hx 1)), S.l2_eq (hx 0) (hx 1), LinearMap.map_smul_of_tower,
    hj, h12, S.l2_eq (S.l1_mem (hx 0)) (hx 1), S.l2_eq (S.l1_mem (hx 1)) (hx 0),
    db_swap_right S S.hμ₁ (S.l1_mem (hx 1)) (hx 0), S.l1_eq (hx 0), S.l1_eq (hx 1)]
  simp only [map_neg, LinearMap.neg_apply, smul_add, smul_neg, smul_smul, ← Int.negOnePow_add]
  have es1 : (d 0 - 1).negOnePow = -(d 0).negOnePow :=
    Int.negOnePow_eq_neg_of_odd_sub ⟨-1, by ring⟩
  have es3 : (d 0 * d 1 + (d 1 + 1 - 1 + (d 1 + 1 - 1) * (d 0 - 1))).negOnePow = 1 :=
    Int.negOnePow_even _ ⟨d 0 * d 1, by ring⟩
  have es4 : (d 0 + 1 - 1).negOnePow = (d 0).negOnePow := by congr 1; ring
  have es5 : (d 0 - 1 + d 0).negOnePow = -1 := Int.negOnePow_odd _ ⟨d 0 - 1, by ring⟩
  simp only [es4, es5, es3, es1, Units.neg_smul, one_smul]
  abel

private lemma db_jacobi_3 [Invertible (2 : R)]
    (S : DerivedSetup ℒ bracket 𝒜 ι μ₂ μ₁ ϕ₁ l₁ l₂ l₃)
    {d : Fin 3 → ℤ} {x : Fin 3 → A} (hx : ∀ a, x a ∈ 𝒜 (d a)) :
    linftyJacobiTerm (derivedBracketThreeOps l₁ l₂ l₃) 3 d x = 0 := by
  rw [linftyJacobiTerm_three_eq]
  simp only [derivedBracketThreeOps_one_apply, derivedBracketThreeOps_two_apply,
    derivedBracketThreeOps_three_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  apply S.inj
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
  set p := d 0; set q := d 1; set r := d 2; set a := x 0; set b := x 1; set c := x 2
  have hPa := S.lie.bracket_mem S.hϕ₁ (S.mem h0)
  have hPab := S.lie.bracket_mem hPa (S.mem h1)
  have hD0 := S.l1_mem h0; have hD1 := S.l1_mem h1; have hD2 := S.l1_mem h2
  have hU02 := S.l2_mem h0 h2; have hU12 := S.l2_mem h1 h2
  have hj1 : bracket μ₂ (bracket (bracket (bracket ϕ₁ (ι a)) (ι b)) (ι c)) =
      bracket (bracket μ₂ (bracket (bracket ϕ₁ (ι a)) (ι b))) (ι c) +
        (p + q - 1).negOnePow •
          bracket (bracket (bracket ϕ₁ (ι a)) (ι b)) (ι (l₁ c)) := by
    have h := S.lie.jacobi S.hμ₂ hPab (S.mem h2)
    rw [S.l1_eq h2] at *
    rwa [show ((2 + -1) * (2 + p + -1 + q + -1 + -1)).negOnePow = (p + q - 1).negOnePow by
      congr 1; ring] at h
  have hj2 : bracket μ₂ (bracket (bracket ϕ₁ (ι a)) (ι b)) =
      bracket (bracket μ₂ (bracket ϕ₁ (ι a))) (ι b) +
        p.negOnePow • bracket (bracket ϕ₁ (ι a)) (ι (l₁ b)) := by
    have h := S.lie.jacobi S.hμ₂ hPa (S.mem h1)
    rw [S.l1_eq h1] at *
    rwa [show ((2 + -1) * (2 + p + -1 + -1)).negOnePow = p.negOnePow by congr 1; ring] at h
  have hj3 : bracket μ₂ (bracket ϕ₁ (ι a)) =
      bracket (bracket μ₂ ϕ₁) (ι a) - bracket ϕ₁ (ι (l₁ a)) := by
    have h := S.lie.jacobi S.hμ₂ S.hϕ₁ (S.mem h0)
    rw [← S.l1_eq h0, show ((2 + -1) * (2 + -1) : ℤ) = 1 by norm_num, Int.negOnePow_one,
      Units.neg_smul, one_smul, ← sub_eq_add_neg] at h
    exact h
  have hDB0 : bracket (bracket (bracket ϕ₁ (ι a)) (ι b)) (ι (l₁ c)) =
      -((p + q - 1) * r).negOnePow •
        bracket (ι (l₁ c)) (bracket (bracket ϕ₁ (ι a)) (ι b)) := by
    have h := S.lie.skew (S.mem hD2) hPab
    rwa [show ((r + 1 + -1) * (2 + p + -1 + q + -1 + -1)).negOnePow =
      ((p + q - 1) * r).negOnePow by congr 1; ring, ← Units.neg_smul] at h
  have hDB1 : bracket (bracket (bracket ϕ₁ (ι a)) (ι (l₁ b))) (ι c) =
      -((p * q).negOnePow • bracket (ι (l₁ b)) (bracket (bracket ϕ₁ (ι a)) (ι c))) := by
    have hsk := S.lie.skew (S.mem hD1) hPa
    rw [show ((q + 1 + -1) * (2 + p + -1 + -1)).negOnePow = (p * q).negOnePow by
      congr 1; ring] at hsk
    have hjj := S.lie.jacobi (S.mem hD1) hPa (S.mem h2)
    rw [S.comm hD1 h2, map_zero, smul_zero, add_zero] at hjj
    rw [hsk, map_neg, LinearMap.map_smul_of_tower, LinearMap.neg_apply,
      LinearMap.smul_apply, hjj]
  have hDB2 : bracket (bracket (bracket ϕ₁ (ι (l₁ a))) (ι b)) (ι c) =
      -(p.negOnePow • bracket (ι (l₁ a)) (bracket (bracket ϕ₁ (ι b)) (ι c))) := by
    have hjj := S.lie.jacobi (S.mem hD0) (S.lie.bracket_mem S.hϕ₁ (S.mem h1)) (S.mem h2)
    rw [S.comm hD0 h2, map_zero, smul_zero, add_zero] at hjj
    rw [db_comm_ξ S S.hϕ₁ hD0 h1, show (p + 1 - 1 : ℤ) = p by ring, map_neg,
      LinearMap.map_smul_of_tower, LinearMap.neg_apply, LinearMap.smul_apply, hjj]
  have hMa := S.lie.bracket_mem S.hμ₁ (S.mem h0)
  have hMc := S.lie.bracket_mem S.hμ₁ (S.mem h2)
  have hP012 : bracket (bracket μ₁ (ι a)) (bracket (ι b) (bracket μ₁ (ι c))) =
      bracket (bracket (bracket μ₁ (ι a)) (ι b)) (bracket μ₁ (ι c)) +
        (p * (q - 1)).negOnePow •
          bracket (ι b) (bracket (bracket μ₁ (ι a)) (bracket μ₁ (ι c))) := by
    have h := S.lie.jacobi hMa (S.mem h1) hMc
    rwa [show ((2 + p + -1 + -1) * (q + -1)).negOnePow = (p * (q - 1)).negOnePow by
      congr 1; ring] at h
  have hx1Pc : bracket (ι b) (bracket μ₁ (ι c)) = -ι (l₂ b c) := by
    have hsk := S.lie.skew hMc (S.mem h1)
    rw [show ((2 + r + -1 + -1) * (q + -1)).negOnePow = (r * (q - 1)).negOnePow by
      congr 1; ring] at hsk
    have hcb : bracket (bracket μ₁ (ι c)) (ι b) = (r - 1).negOnePow • ι (l₂ c b) := by
      rw [S.l2_eq h2 h1, smul_smul, Int.units_mul_self, one_smul]
    simp only [hsk, hcb, db_l2_skew S h1 h2, Units.neg_smul, map_neg, LinearMap.map_smul_of_tower,
      smul_neg, neg_neg, smul_smul, ← Int.negOnePow_add]
    have hs := Int.negOnePow_eq_neg_of_odd_sub (a := r * (q - 1) + (r - 1) + q * r) (b := 0)
      ⟨q * r - 1, by ring⟩
    rw [Int.negOnePow_zero] at hs
    rw [← add_assoc] at *
    rw [hs, Units.neg_smul, one_smul]
  have hMaU12 : bracket (bracket μ₁ (ι a)) (ι (l₂ b c)) =
      -((p * (q + r - 1)).negOnePow • bracket (ι (l₂ b c)) (bracket μ₁ (ι a))) := by
    have h := S.lie.skew (S.mem hU12) hMa
    rwa [show ((q + r + -1) * (2 + p + -1 + -1)).negOnePow = (p * (q + r - 1)).negOnePow by
      congr 1; ring] at h
  have hbMaMc : bracket (ι b) (bracket (bracket μ₁ (ι a)) (bracket μ₁ (ι c))) =
      -((q - 1) * (p + r)).negOnePow •
        bracket (bracket (bracket μ₁ (ι a)) (bracket μ₁ (ι c))) (ι b) := by
    have h := S.lie.skew (S.lie.bracket_mem hMa hMc) (S.mem h1)
    rwa [show ((2 + p + -1 + (2 + r + -1) + -1 + -1) * (q + -1)).negOnePow =
      ((q - 1) * (p + r)).negOnePow by congr 1; ring, ← Units.neg_smul] at h
  have hjμaμc : bracket μ₁ (bracket (bracket μ₁ (ι a)) (ι c)) =
      bracket (bracket μ₁ (bracket μ₁ (ι a))) (ι c) +
        p.negOnePow • bracket (bracket μ₁ (ι a)) (bracket μ₁ (ι c)) := by
    have h := S.lie.jacobi S.hμ₁ hMa (S.mem h2)
    rwa [show ((2 + -1) * (2 + p + -1 + -1)).negOnePow = p.negOnePow by congr 1; ring] at h
  have hμac_rhs : bracket (bracket μ₁ (ι a)) (bracket μ₁ (ι c)) =
      p.negOnePow • (bracket μ₁ ((p - 1).negOnePow • ι (l₂ a c)) +
        bracket (bracket (bracket μ₂ ϕ₁) (ι a)) (ι c)) := by
    have h' : bracket μ₁ (bracket (bracket μ₁ (ι a)) (ι c)) +
        bracket (bracket (bracket μ₂ ϕ₁) (ι a)) (ι c) =
        p.negOnePow • bracket (bracket μ₁ (ι a)) (bracket μ₁ (ι c)) := by
      rw [hjμaμc, db_μ1_μ1 S (S.mem h0), map_neg, LinearMap.neg_apply]; abel
    have hmul := congrArg (p.negOnePow • ·) h'
    rw [smul_smul, Int.units_mul_self, one_smul] at hmul
    rw [← hmul, S.l2_eq h0 h2, smul_smul, Int.units_mul_self, one_smul]
  have hμ1U02 : bracket (bracket μ₁ (ι (l₂ a c))) (ι b) =
      -((p + r - 1).negOnePow • bracket (ι (l₂ a c)) (bracket μ₁ (ι b))) :=
    db_comm_ξ S S.hμ₁ hU02 h1
  simp only [map_add, map_sub, map_neg, map_zero, LinearMap.map_smul_of_tower]
  rw [db_l3_left S hD0 h1 h2, db_l3_left S hD1 h0 h2, db_l3_left S hD2 h0 h1,
    db_l2_left S (S.l2_mem h0 h1) h2, db_l2_left S hU02 h1, db_l2_left S hU12 h0,
    S.l1_eq (S.l3_mem h0 h1 h2), S.l3_eq h0 h1 h2, LinearMap.map_smul_of_tower,
    hj1, hj2, hj3]
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.map_smul_of_tower, LinearMap.smul_apply]
  rw [hDB0, hDB1, hDB2]
  rw [S.l2_eq h0 h1, LinearMap.map_smul_of_tower, LinearMap.smul_apply]
  have hStep : bracket (bracket (bracket μ₁ (ι a)) (ι b)) (bracket μ₁ (ι c)) =
      (p * (q + r - 1)).negOnePow • bracket (ι (l₂ b c)) (bracket μ₁ (ι a)) +
        (p * (q - 1) + (q - 1) * (p + r)).negOnePow •
          bracket (bracket (bracket μ₁ (ι a)) (bracket μ₁ (ι c))) (ι b) := by
    simp only [eq_sub_of_add_eq hP012.symm, hx1Pc, hbMaMc, map_neg, hMaU12, Units.neg_smul,
      neg_neg, smul_neg, sub_neg_eq_add, smul_smul, ← Int.negOnePow_add]
  rw [hStep, hμac_rhs]
  simp only [map_add, LinearMap.map_smul_of_tower, LinearMap.add_apply, LinearMap.smul_apply,
    hμ1U02, db_swap_right S (S.lie.bracket_mem (S.lie.bracket_mem S.hμ₂ S.hϕ₁) (S.mem h0)) h2 h1,
    smul_add, smul_sub, smul_neg, smul_smul, Units.neg_smul, ← Int.negOnePow_add]
  have e1 : (q - 1 + (p + 1 - 1)).negOnePow = (q - 1 + p).negOnePow := by congr 1; ring
  have e2 : (p * q + (p - 1 + (q + 1 - 1))).negOnePow = (q - 1 + (p + p * q)).negOnePow := by
    congr 1; ring
  have e3 : (p * r + q * r + (p - 1 + (r + 1 - 1))).negOnePow =
      -(q - 1 + (p + q - 1 + (p + q - 1) * r)).negOnePow :=
    Int.negOnePow_eq_neg_of_odd_sub ⟨r - q, by ring⟩
  have e4 : (p - 1 + p * (q + r - 1)).negOnePow = -(p * q + p * r).negOnePow :=
    Int.negOnePow_eq_neg_of_odd_sub ⟨-1, by ring⟩
  have e5 : (p - 1 + (p * (q - 1) + (q - 1) * (p + r) +
      (p + (p - 1) + (p + r - 1)))).negOnePow = -(q * r).negOnePow :=
    Int.negOnePow_eq_neg_of_odd_sub ⟨p * q + p - 2, by ring⟩
  have e6 : (p - 1 + (p * (q - 1) + (q - 1) * (p + r) +
      (p + (r - 1) * (q - 1)))).negOnePow = -(q - 1).negOnePow :=
    Int.negOnePow_eq_neg_of_odd_sub ⟨p * q + q * r - q - r, by ring⟩
  rw [e1, e2, e3, e4, e5, e6]
  simp only [Units.neg_smul]; abel

private lemma db_jacobi_4 (S : DerivedSetup ℒ bracket 𝒜 ι μ₂ μ₁ ϕ₁ l₁ l₂ l₃)
    {d : Fin 4 → ℤ} {x : Fin 4 → A} (hx : ∀ a, x a ∈ 𝒜 (d a)) :
    linftyJacobiTerm (derivedBracketThreeOps l₁ l₂ l₃) 4 d x = 0 := by
  rw [linftyJacobiTerm_four_eq _ (fun _ hk ↦ derivedBracketThreeOps_of_four_le l₁ l₂ l₃ hk)]
  simp only [derivedBracketThreeOps_two_apply, derivedBracketThreeOps_three_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  apply S.inj
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
  set d0 := d 0; set d1 := d 1; set d2 := d 2; set d3 := d 3
  set x0 := x 0; set x1 := x 1; set x2 := x 2; set x3 := x 3
  have hP0 := S.lie.bracket_mem S.hϕ₁ (S.mem h0)
  have hP1 := S.lie.bracket_mem S.hϕ₁ (S.mem h1)
  have hB01 := S.lie.bracket_mem hP0 (S.mem h1)
  have hPm0 := S.lie.bracket_mem S.hμ₁ (S.mem h0)
  have hU01 := S.l2_mem h0 h1; have hU02 := S.l2_mem h0 h2; have hU12 := S.l2_mem h1 h2
  have hU03 := S.l2_mem h0 h3; have hU13 := S.l2_mem h1 h3; have hU23 := S.l2_mem h2 h3
  have h3_012 := S.l3_mem h0 h1 h2
  have hU_0123 : bracket (ι (l₃ x0 x1 x2)) (bracket μ₁ (ι x3)) =
      -((d0 + d1 + d2 - 2).negOnePow • bracket (bracket μ₁ (ι (l₃ x0 x1 x2))) (ι x3)) := by
    have h := db_comm_ξ_flip S S.hμ₁ h3_012 h3
    rwa [show (d0 + d1 + d2 - 1 - 1 : ℤ) = d0 + d1 + d2 - 2 by ring] at h
  have hμ1U3 : bracket μ₁ (bracket (bracket (bracket ϕ₁ (ι x0)) (ι x1)) (ι x2)) =
      bracket (bracket μ₁ (bracket (bracket ϕ₁ (ι x0)) (ι x1))) (ι x2) +
        (d0 + d1 - 1).negOnePow •
          bracket (bracket (bracket ϕ₁ (ι x0)) (ι x1)) (bracket μ₁ (ι x2)) := by
    have h := S.lie.jacobi S.hμ₁ hB01 (S.mem h2)
    rwa [show ((2 + -1) * (2 + d0 + -1 + d1 + -1 + -1)).negOnePow = (d0 + d1 - 1).negOnePow by
      congr 1; ring] at h
  have hϕU01 : bracket (bracket (ι (l₂ x0 x1)) (bracket ϕ₁ (ι x2))) (ι x3) =
      -((d0 + d1 - 1).negOnePow •
        bracket (bracket (bracket ϕ₁ (ι (l₂ x0 x1))) (ι x2)) (ι x3)) := by
    rw [db_comm_ξ_flip S S.hϕ₁ hU01 h2, map_neg, LinearMap.map_smul_of_tower,
      LinearMap.neg_apply, LinearMap.smul_apply]
  have hμ1B01 : bracket μ₁ (bracket (bracket ϕ₁ (ι x0)) (ι x1)) =
      bracket (bracket μ₁ (bracket ϕ₁ (ι x0))) (ι x1) +
        d0.negOnePow • bracket (bracket ϕ₁ (ι x0)) (bracket μ₁ (ι x1)) := by
    have h := S.lie.jacobi S.hμ₁ hP0 (S.mem h1)
    rwa [show ((2 + -1) * (2 + d0 + -1 + -1)).negOnePow = d0.negOnePow by congr 1; ring] at h
  have hϕ1U01 : bracket ϕ₁ (ι (l₂ x0 x1)) =
      (d0 - 1).negOnePow • (bracket (bracket ϕ₁ (bracket μ₁ (ι x0))) (ι x1) +
        d0.negOnePow • bracket (bracket μ₁ (ι x0)) (bracket ϕ₁ (ι x1))) := by
    rw [S.l2_eq h0 h1, LinearMap.map_smul_of_tower]
    have h := S.lie.jacobi S.hϕ₁ hPm0 (S.mem h1)
    rw [show ((2 + -1) * (2 + d0 + -1 + -1)).negOnePow = d0.negOnePow by congr 1; ring] at h
    rw [h]
  have hϕμ0 : bracket ϕ₁ (bracket μ₁ (ι x0)) = -bracket μ₁ (bracket ϕ₁ (ι x0)) := by
    have h := S.lie.jacobi S.hϕ₁ S.hμ₁ (S.mem h0)
    have hpm : bracket ϕ₁ μ₁ = 0 := by rw [S.lie.skew S.hμ₁ S.hϕ₁, S.mc1p, smul_zero, neg_zero]
    rw [hpm, map_zero, LinearMap.zero_apply, zero_add,
      show ((2 + -1) * (2 + -1) : ℤ) = 1 by norm_num, Int.negOnePow_one,
      Units.neg_smul, one_smul] at h
    exact h
  have hP1Pm0 : bracket (bracket ϕ₁ (ι x1)) (bracket μ₁ (ι x0)) =
      -((d0 * d1).negOnePow • bracket (bracket μ₁ (ι x0)) (bracket ϕ₁ (ι x1))) := by
    have h := S.lie.skew hPm0 hP1
    rwa [show ((2 + d0 + -1 + -1) * (2 + d1 + -1 + -1)).negOnePow = (d0 * d1).negOnePow by
      congr 1; ring] at h
  simp only [map_sub, map_add, map_zero, LinearMap.map_smul_of_tower]
  rw [db_l3_left_outer S hU01 h2 h3, db_l3_left_outer S hU02 h1 h3, db_l3_left S hU03 h1 h2,
    db_l3_left_outer S hU12 h0 h3, db_l3_left S hU13 h0 h2, db_l3_left S hU23 h0 h1,
    db_l2_left S h3_012 h3, db_l2_left S (S.l3_mem h0 h1 h3) h2,
    db_l2_left S (S.l3_mem h0 h2 h3) h1, db_l2_left S (S.l3_mem h1 h2 h3) h0]
  rw [S.l3_eq h0 h1 h3, S.l3_eq h0 h2 h3, S.l3_eq h1 h2 h3,
    S.l2_eq h0 h3, S.l2_eq h1 h3, S.l2_eq h2 h3]
  simp only [LinearMap.map_smul_of_tower, LinearMap.smul_apply]
  rw [db_pair_BP S S.hϕ₁ S.hμ₁ h0 h1 h2 h3, db_pair_BP S S.hϕ₁ S.hμ₁ h0 h2 h1 h3,
    db_pair_BP S S.hϕ₁ S.hμ₁ h1 h2 h0 h3, hU_0123, S.l3_eq h0 h1 h2,
    LinearMap.map_smul_of_tower, hμ1U3, hϕU01]
  simp only [map_add, LinearMap.add_apply, LinearMap.map_smul_of_tower, LinearMap.smul_apply,
    db_pair_PPm S h0 h1 h2, db_pair_PPm S h1 h0 h2, hμ1B01, hϕ1U01, hϕμ0, hP1Pm0]
  simp only [map_neg, LinearMap.neg_apply, LinearMap.map_smul_of_tower, LinearMap.smul_apply,
    smul_add, smul_neg, smul_smul, neg_mul, neg_neg, Units.neg_smul, ← Int.negOnePow_add]
  have p1 : (d2 - 1 + (d0 + d1 - 1) + (d0 + d1 - 1 + (d0 - 1))).negOnePow =
      -(d0 + d1 + d2 - 2 + (d1 - 1)).negOnePow :=
    Int.negOnePow_eq_neg_of_odd_sub ⟨d0 - 1, by ring⟩
  have p2 : (d2 - 1 + (d0 + d1 - 1) + (d0 + d1 - 1 + (d0 - 1 + d0))).negOnePow =
      -(d0 * d1 + d0 * d2 + d0 * d3 +
        (d2 - 1 + (d0 * (d3 - 1) + (d0 * (d2 - 1) + d0 * d1)))).negOnePow :=
    Int.negOnePow_eq_neg_of_odd_sub ⟨3 * d0 + d1 - d0 * d1 - d0 * d2 - d0 * d3 - 2, by ring⟩
  have p3 : (d1 * d2 + (d1 - 1 + (d0 + d2 - 1))).negOnePow =
      (d0 * d1 + d0 * d2 + d0 * d3 + (d2 - 1 + (d0 * (d3 - 1) +
        (d0 - 1 + d0 * (d2 - 1) + d1 * (d0 + d2 - 1))))).negOnePow := by
    rw [Int.negOnePow_eq_iff]; exact ⟨d0 + d1 - d0 * d1 - d0 * d2 - d0 * d3, by ring⟩
  have p4 : (d1 * d3 + d2 * d3 + (d1 - 1 + (d0 + d3 - 1) + (d0 - 1))).negOnePow =
      -(d0 * d1 + d0 * d2 + d0 * d3 +
        (d2 - 1 + (d0 * (d3 - 1) + (d1 + d2 - 1) * (d0 + d3 - 1)))).negOnePow :=
    Int.negOnePow_eq_neg_of_odd_sub ⟨-d0 * d1 - d0 * d2 - d0 * d3 + 2 * d0 + d1 + d3 - 2, by ring⟩
  have p5 : (d0 * d1 + d0 * d2 + (d0 - 1 + (d1 + d2 - 1))).negOnePow =
      (d1 * d2 + d1 * d3 + (d2 - 1 + (d1 * (d3 - 1) +
        (d1 - 1 + d1 * (d2 - 1) + d0 * (d1 + d2 - 1))))).negOnePow := by
    rw [Int.negOnePow_eq_iff]; exact ⟨d0 + d1 - d1 * d2 - d1 * d3, by ring⟩
  have p6 : (d0 * d1 + d0 * d3 + d2 * d3 + (d0 - 1 + (d1 + d3 - 1) + (d1 - 1))).negOnePow =
      -(d1 * d2 + d1 * d3 +
        (d2 - 1 + (d1 * (d3 - 1) + (d0 + d2 - 1) * (d1 + d3 - 1)))).negOnePow :=
    Int.negOnePow_eq_neg_of_odd_sub ⟨-d1 * d2 - d1 * d3 + d0 + 2 * d1 + d3 - 2, by ring⟩
  have p7 : (d0 * d2 + d0 * d3 + d1 * d2 + d1 * d3 +
        (d0 - 1 + (d2 + d3 - 1) + (d2 - 1))).negOnePow =
      -(d2 * d3 + (d1 - 1 + (d2 * (d3 - 1) + (d0 + d1 - 1) * (d2 + d3 - 1)))).negOnePow :=
    Int.negOnePow_eq_neg_of_odd_sub ⟨-d2 * d3 + d0 + 2 * d2 + d3 - 2, by ring⟩
  have p8 : (d0 + d1 + d2 - 2 + (d1 - 1 + d0)).negOnePow =
      (d1 * d2 + d1 * d3 + (d2 - 1 + (d1 * (d3 - 1) + d1 * (d2 - 1)))).negOnePow := by
    rw [Int.negOnePow_eq_iff]; exact ⟨d0 + 2 * d1 - d1 * d2 - d1 * d3 - 1, by ring⟩
  have p9 : (d0 + d1 + d2 - 2 + (d1 - 1 + (d0 + d1 - 1))).negOnePow =
      -(d2 * d3 + (d1 - 1 + d2 * (d3 - 1))).negOnePow :=
    Int.negOnePow_eq_neg_of_odd_sub ⟨d0 + d1 + d2 - d2 * d3 - 2, by ring⟩
  rw [p1, p2, p3, p4, p5, p6, p7, p8, p9]
  simp only [Units.neg_smul]; abel

private lemma db_jacobi_5 [Invertible (2 : R)]
    (S : DerivedSetup ℒ bracket 𝒜 ι μ₂ μ₁ ϕ₁ l₁ l₂ l₃)
    {d : Fin 5 → ℤ} {x : Fin 5 → A} (hx : ∀ a, x a ∈ 𝒜 (d a)) :
    linftyJacobiTerm (derivedBracketThreeOps l₁ l₂ l₃) 5 d x = 0 := by
  rw [linftyJacobiTerm_five_eq _ (fun _ hk ↦ derivedBracketThreeOps_of_four_le l₁ l₂ l₃ hk)]
  simp only [derivedBracketThreeOps_three_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  apply S.inj
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4 := hx 4
  set d0 := d 0; set d1 := d 1; set d2 := d 2; set d3 := d 3; set d4 := d 4
  set x0 := x 0; set x1 := x 1; set x2 := x 2; set x3 := x 3; set x4 := x 4
  have hP0 := S.lie.bracket_mem S.hϕ₁ (S.mem h0)
  have hP1 := S.lie.bracket_mem S.hϕ₁ (S.mem h1)
  have hP2 := S.lie.bracket_mem S.hϕ₁ (S.mem h2)
  have hB01 := S.lie.bracket_mem hP0 (S.mem h1)
  have hB02 := S.lie.bracket_mem hP0 (S.mem h2)
  have hB12 := S.lie.bracket_mem hP1 (S.mem h2)
  have hB13 := S.lie.bracket_mem hP1 (S.mem h3)
  have hB23 := S.lie.bracket_mem hP2 (S.mem h3)
  have hU012 := S.l3_mem h0 h1 h2
  have hB23_01 : bracket (bracket (bracket ϕ₁ (ι x2)) (ι x3))
        (bracket (bracket ϕ₁ (ι x0)) (ι x1)) =
      -(((d0 + d1 - 1) * (d2 + d3 - 1)).negOnePow •
        bracket (bracket (bracket ϕ₁ (ι x0)) (ι x1))
          (bracket (bracket ϕ₁ (ι x2)) (ι x3))) := by
    have h := S.lie.skew hB01 hB23
    rwa [show ((2 + d0 + -1 + d1 + -1 + -1) * (2 + d2 + -1 + d3 + -1 + -1)).negOnePow =
      ((d0 + d1 - 1) * (d2 + d3 - 1)).negOnePow by congr 1; ring] at h
  have hB13_02 : bracket (bracket (bracket ϕ₁ (ι x1)) (ι x3))
        (bracket (bracket ϕ₁ (ι x0)) (ι x2)) =
      -(((d0 + d2 - 1) * (d1 + d3 - 1)).negOnePow •
        bracket (bracket (bracket ϕ₁ (ι x0)) (ι x2))
          (bracket (bracket ϕ₁ (ι x1)) (ι x3))) := by
    have h := S.lie.skew hB02 hB13
    rwa [show ((2 + d0 + -1 + d2 + -1 + -1) * (2 + d1 + -1 + d3 + -1 + -1)).negOnePow =
      ((d0 + d2 - 1) * (d1 + d3 - 1)).negOnePow by congr 1; ring] at h
  have hU012_P3 : bracket (ι (l₃ x0 x1 x2)) (bracket ϕ₁ (ι x3)) =
      -((d0 + d1 + d2 - 2).negOnePow • bracket (bracket ϕ₁ (ι (l₃ x0 x1 x2))) (ι x3)) := by
    have h := db_comm_ξ_flip S S.hϕ₁ hU012 h3
    rwa [show (d0 + d1 + d2 - 1 - 1 : ℤ) = d0 + d1 + d2 - 2 by ring] at h
  have hϕU012 : bracket ϕ₁ (ι (l₃ x0 x1 x2)) =
      d0.negOnePow • bracket (bracket (bracket ϕ₁ (ι x0)) (ι x1)) (bracket ϕ₁ (ι x2)) -
      (d0 + d1 * d2).negOnePow •
        bracket (bracket (bracket ϕ₁ (ι x0)) (ι x2)) (bracket ϕ₁ (ι x1)) +
      (d1 + d0 * d1 + d0 * d2).negOnePow •
        bracket (bracket (bracket ϕ₁ (ι x1)) (ι x2)) (bracket ϕ₁ (ι x0)) := by
    have hj1 := S.lie.jacobi S.hϕ₁ hB01 (S.mem h2)
    rw [show ((2 + -1) * (2 + d0 + -1 + d1 + -1 + -1)).negOnePow = (d0 + d1 - 1).negOnePow by
      congr 1; ring] at hj1
    have hj2 := S.lie.jacobi S.hϕ₁ hP0 (S.mem h1)
    rw [db_sq_zero_mc S S.hϕ₁ S.mcpp (S.mem h0), map_zero, LinearMap.zero_apply, zero_add,
      show ((2 + -1) * (2 + d0 + -1 + -1)).negOnePow = d0.negOnePow by congr 1; ring] at hj2
    have hj3 := S.lie.jacobi hP0 hP1 (S.mem h2)
    rw [show ((2 + d0 + -1 + -1) * (2 + d1 + -1 + -1)).negOnePow = (d0 * d1).negOnePow by
      congr 1; ring] at hj3
    have hPPx2 : bracket (bracket (bracket ϕ₁ (ι x0)) (bracket ϕ₁ (ι x1))) (ι x2) =
        -(d0 * (d1 + d2 - 1)).negOnePow •
          bracket (bracket (bracket ϕ₁ (ι x1)) (ι x2)) (bracket ϕ₁ (ι x0)) +
        (d0 * d1 + d1 * (d0 + d2 - 1)).negOnePow •
          bracket (bracket (bracket ϕ₁ (ι x0)) (ι x2)) (bracket ϕ₁ (ι x1)) := by
      have hskA := S.lie.skew hB12 hP0
      rw [show ((2 + d1 + -1 + d2 + -1 + -1) * (2 + d0 + -1 + -1)).negOnePow =
        (d0 * (d1 + d2 - 1)).negOnePow by congr 1; ring] at hskA
      have hskB := S.lie.skew hB02 hP1
      rw [show ((2 + d0 + -1 + d2 + -1 + -1) * (2 + d1 + -1 + -1)).negOnePow =
        (d1 * (d0 + d2 - 1)).negOnePow by congr 1; ring] at hskB
      calc bracket (bracket (bracket ϕ₁ (ι x0)) (bracket ϕ₁ (ι x1))) (ι x2)
          = bracket (bracket ϕ₁ (ι x0)) (bracket (bracket ϕ₁ (ι x1)) (ι x2)) -
              (d0 * d1).negOnePow •
                bracket (bracket ϕ₁ (ι x1)) (bracket (bracket ϕ₁ (ι x0)) (ι x2)) :=
            eq_sub_of_add_eq hj3.symm
        _ = _ := by
          rw [hskA, hskB, smul_neg, sub_neg_eq_add, smul_smul, ← Int.negOnePow_add, Units.neg_smul]
    rw [S.l3_eq h0 h1 h2, LinearMap.map_smul_of_tower, hj1, hj2, LinearMap.map_smul_of_tower,
      LinearMap.smul_apply, hPPx2]
    simp only [smul_add, smul_neg, smul_smul, Units.neg_smul, ← Int.negOnePow_add]
    have e1 : ((d1 - 1) + (d0 + d1 - 1)).negOnePow = d0.negOnePow := by
      rw [Int.negOnePow_eq_iff]; exact ⟨d1 - 1, by ring⟩
    have e2 : ((d1 - 1) + (d0 + (d0 * d1 + d1 * (d0 + d2 - 1)))).negOnePow =
        -(d0 + d1 * d2).negOnePow :=
      Int.negOnePow_eq_neg_of_odd_sub ⟨d0 * d1 - 1, by ring⟩
    have e3 : ((d1 - 1) + (d0 + d0 * (d1 + d2 - 1))).negOnePow =
        -(d1 + d0 * d1 + d0 * d2).negOnePow :=
      Int.negOnePow_eq_neg_of_odd_sub ⟨-1, by ring⟩
    rw [e1, e2, e3, Units.neg_smul, Units.neg_smul]; abel
  simp only [map_neg, map_add, map_sub, map_zero, LinearMap.map_smul_of_tower]
  rw [db_l3_left_outer S hU012 h3 h4, db_l3_left_outer S (S.l3_mem h0 h1 h3) h2 h4,
    db_l3_left S (S.l3_mem h0 h1 h4) h2 h3, db_l3_left_outer S (S.l3_mem h0 h2 h3) h1 h4,
    db_l3_left S (S.l3_mem h0 h2 h4) h1 h3, db_l3_left S (S.l3_mem h0 h3 h4) h1 h2,
    db_l3_left_outer S (S.l3_mem h1 h2 h3) h0 h4, db_l3_left S (S.l3_mem h1 h2 h4) h0 h3,
    db_l3_left S (S.l3_mem h1 h3 h4) h0 h2, db_l3_left S (S.l3_mem h2 h3 h4) h0 h1]
  rw [S.l3_eq h0 h1 h3, S.l3_eq h0 h2 h3, S.l3_eq h1 h2 h3,
    S.l3_eq h0 h1 h4, S.l3_eq h0 h2 h4, S.l3_eq h0 h3 h4,
    S.l3_eq h1 h2 h4, S.l3_eq h1 h3 h4, S.l3_eq h2 h3 h4]
  simp only [LinearMap.map_smul_of_tower, LinearMap.smul_apply]
  rw [db_pair_BB S S.hϕ₁ S.hϕ₁ h0 h1 h2 h3 h4, db_pair_BB S S.hϕ₁ S.hϕ₁ h0 h2 h1 h3 h4,
    db_pair_BB S S.hϕ₁ S.hϕ₁ h0 h3 h1 h2 h4, db_pair_BP S S.hϕ₁ S.hϕ₁ h0 h1 h2 h3,
    db_pair_BP S S.hϕ₁ S.hϕ₁ h0 h2 h1 h3, db_pair_BP S S.hϕ₁ S.hϕ₁ h1 h2 h0 h3,
    hB23_01, hB13_02, hU012_P3, hϕU012]
  simp only [map_add, map_sub, map_neg, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.neg_apply, LinearMap.map_smul_of_tower, LinearMap.smul_apply,
    smul_add, smul_sub, smul_neg, smul_smul, neg_mul, neg_neg,
    Units.neg_smul, ← Int.negOnePow_add]
  have p_234 : (d2 * d4 + d3 * d4 + ((d2 - 1 + (d0 + d1 + d4 - 1 - 1)) +
      ((d1 - 1) + ((d2 + d3 - 1) * (d4 - 1) +
        (d0 + d1 - 1) * (d2 + d3 + d4 - 2))))).negOnePow =
      -(d0 * d2 + d0 * d3 + d0 * d4 + d1 * d2 + d1 * d3 + d1 * d4 +
        ((d0 - 1 + (d2 + d3 + d4 - 1 - 1)) + (d3 - 1))).negOnePow :=
    Int.negOnePow_eq_neg_of_odd_sub ⟨1 - d0 - d2 + d2 * d4 - 2 * d3 + d3 * d4 - d4, by ring⟩
  have p_134 : (d1 * d2 + d1 * d4 + d3 * d4 + ((d1 - 1 + (d0 + d2 + d4 - 1 - 1)) +
      ((d2 - 1) + ((d1 + d3 - 1) * (d4 - 1) +
        (d0 + d2 - 1) * (d1 + d3 + d4 - 2))))).negOnePow =
      -(d0 * d1 + d0 * d3 + d0 * d4 + d2 * d3 + d2 * d4 +
        ((d0 - 1 + (d1 + d3 + d4 - 1 - 1)) + (d3 - 1))).negOnePow :=
    Int.negOnePow_eq_neg_of_odd_sub
      ⟨1 - d0 - d1 + d1 * d2 + d1 * d4 - 2 * d3 + d3 * d4 - d4, by ring⟩
  have p_124 : (d1 * d3 + d1 * d4 + d2 * d3 + d2 * d4 + ((d1 - 1 + (d0 + d3 + d4 - 1 - 1)) +
      ((d3 - 1) + ((d1 + d2 - 1) * (d4 - 1) +
        (d0 + d3 - 1) * (d1 + d2 + d4 - 2))))).negOnePow =
      -(d0 * d1 + d0 * d2 + d0 * d4 + d3 * d4 +
        ((d0 - 1 + (d1 + d2 + d4 - 1 - 1)) + (d2 - 1))).negOnePow :=
    Int.negOnePow_eq_neg_of_odd_sub
      ⟨1 - d0 - d1 + d1 * d3 + d1 * d4 - 2 * d2 + d2 * d3 + d2 * d4 - d4, by ring⟩
  have k_01_23 : (d2 * d4 + d3 * d4 + ((d2 - 1 + (d0 + d1 + d4 - 1 - 1)) +
      ((d1 - 1) + (d2 + d3 - 1) * (d4 - 1)))).negOnePow =
      -(d2 * d3 + ((d2 - 1 + (d0 + d1 + d3 - 1 - 1)) + ((d1 - 1) +
        ((d2 * (d3 - 1) + (d0 + d1 - 1) * (d2 + d3 - 1)) +
          (d0 + d1 - 1) * (d2 + d3 - 1))))).negOnePow :=
    Int.negOnePow_eq_neg_of_odd_sub
      ⟨-1 + d0 - d0 * d2 - d0 * d3 + d1 - d1 * d2 - d1 * d3 + d2 - d2 * d3 + d2 * d4 + d3 * d4,
        by ring⟩
  have k_02_13 : (d1 * d2 + d1 * d4 + d3 * d4 + ((d1 - 1 + (d0 + d2 + d4 - 1 - 1)) +
      ((d2 - 1) + (d1 + d3 - 1) * (d4 - 1)))).negOnePow =
      -(d1 * d2 + d1 * d3 + ((d1 - 1 + (d0 + d2 + d3 - 1 - 1)) + ((d2 - 1) +
        ((d1 * (d3 - 1) + (d0 + d2 - 1) * (d1 + d3 - 1)) +
          (d0 + d2 - 1) * (d1 + d3 - 1))))).negOnePow :=
    Int.negOnePow_eq_neg_of_odd_sub
      ⟨-1 + d0 - d0 * d1 - d0 * d3 + d1 - d1 * d2 - d1 * d3 + d1 * d4 + d2 - d2 * d3 + d3 * d4,
        by ring⟩
  have k_03_12 : (d1 * d3 + d1 * d4 + d2 * d3 + d2 * d4 + ((d1 - 1 + (d0 + d3 + d4 - 1 - 1)) +
      ((d3 - 1) + (d1 + d2 - 1) * (d4 - 1)))).negOnePow =
      (d0 * d1 + d0 * d2 + d0 * d3 + ((d0 - 1 + (d1 + d2 + d3 - 1 - 1)) + ((d2 - 1) +
        (d0 * (d3 - 1) + (d1 + d2 - 1) * (d0 + d3 - 1))))).negOnePow := by
    rw [Int.negOnePow_eq_iff]
    exact ⟨d0 - d0 * d1 - d0 * d2 - d0 * d3 + d1 * d4 - d2 + d2 * d4 + d3, by ring⟩
  have g_01_2 : (d2 * d3 + ((d2 - 1 + (d0 + d1 + d3 - 1 - 1)) +
      ((d1 - 1) + d2 * (d3 - 1)))).negOnePow =
      -((d3 - 1 + (d0 + d1 + d2 - 1 - 1)) + ((d0 + d1 + d2 - 2) + d0)).negOnePow :=
    Int.negOnePow_eq_neg_of_odd_sub ⟨-d0 - d2 + d2 * d3, by ring⟩
  have g_02_1 : (d1 * d2 + d1 * d3 + ((d1 - 1 + (d0 + d2 + d3 - 1 - 1)) +
      ((d2 - 1) + d1 * (d3 - 1)))).negOnePow =
      -((d3 - 1 + (d0 + d1 + d2 - 1 - 1)) + ((d0 + d1 + d2 - 2) + (d0 + d1 * d2))).negOnePow :=
    Int.negOnePow_eq_neg_of_odd_sub ⟨-d0 - d1 + d1 * d3, by ring⟩
  have g_12_0 : (d0 * d1 + d0 * d2 + d0 * d3 + ((d0 - 1 + (d1 + d2 + d3 - 1 - 1)) +
      ((d2 - 1) + d0 * (d3 - 1)))).negOnePow =
      -((d3 - 1 + (d0 + d1 + d2 - 1 - 1)) +
        ((d0 + d1 + d2 - 2) + (d1 + d0 * d1 + d0 * d2))).negOnePow :=
    Int.negOnePow_eq_neg_of_odd_sub ⟨-d0 + d0 * d3 - d1, by ring⟩
  rw [p_234, p_134, p_124, k_01_23, k_02_13, k_03_12, g_01_2, g_02_1, g_12_0]
  simp only [Units.neg_smul]; abel

end DerivedBracketProofs

section DerivedBracketMain

/-- **Voronov--Uchino higher derived bracket theorem** for `3`-bracket $L_\infty$-algebras: given
a graded Lie algebra `(L, ℒ, -1, bracket)` of degree `-1` over a commutative ring `R` with `2`
invertible, an abelian graded submodule `(A, 𝒜)` embedded injectively via `ι : A →ₗ[R] L`, and
degree-`2` Maurer--Cartan components `μ₂, μ₁, ϕ₁ ∈ ℒ 2` (generating the unary, binary, and
ternary brackets respectively) satisfying `[μ₂, μ₂] = 0`, `[μ₁, μ₂] = 0`,
`[μ₁, μ₁] + 2 • [μ₂, ϕ₁] = 0`, `[μ₁, ϕ₁] = 0`, and `[ϕ₁, ϕ₁] = 0`, the induced unary, binary,
and ternary derived brackets `l₁, l₂, l₃` define a `3`-bracket $L_\infty$-algebra
`derivedBracketThreeOps l₁ l₂ l₃` on `(A, 𝒜)`. -/
theorem isLInftyAlgebra_derivedBracketThreeOps {R L A : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup L] [Module R L] {ℒ : ℤ → Submodule R L} {bracket : L →ₗ[R] L →ₗ[R] L}
    [hLie : TauCeti.IsGradedLieAlgebra ℒ (-1) bracket]
    [AddCommGroup A] [Module R A] {𝒜 : ℤ → Submodule R A} {ι : A →ₗ[R] L}
    (hι : Function.Injective ι) (hmem : ∀ ⦃p : ℤ⦄ ⦃x : A⦄, x ∈ 𝒜 p → ι x ∈ ℒ p)
    (hcomm : ∀ ⦃p q : ℤ⦄ ⦃x y : A⦄, x ∈ 𝒜 p → y ∈ 𝒜 q → bracket (ι x) (ι y) = 0)
    {μ₂ μ₁ ϕ₁ : L} (hμ₂ : μ₂ ∈ ℒ 2) (hμ₁ : μ₁ ∈ ℒ 2) (hϕ₁ : ϕ₁ ∈ ℒ 2)
    (hmc22 : bracket μ₂ μ₂ = 0) (hmc12 : bracket μ₁ μ₂ = 0)
    (hmc11 : bracket μ₁ μ₁ + (2 : R) • bracket μ₂ ϕ₁ = 0)
    (hmc1p : bracket μ₁ ϕ₁ = 0) (hmcpp : bracket ϕ₁ ϕ₁ = 0)
    {l₁ : A →ₗ[R] A} {l₂ : A →ₗ[R] A →ₗ[R] A} {l₃ : A →ₗ[R] A →ₗ[R] A →ₗ[R] A}
    (hl1_mem : ∀ ⦃p : ℤ⦄ ⦃x : A⦄, x ∈ 𝒜 p → l₁ x ∈ 𝒜 (p + 1))
    (hl2_mem : ∀ ⦃p q : ℤ⦄ ⦃x y : A⦄, x ∈ 𝒜 p → y ∈ 𝒜 q → l₂ x y ∈ 𝒜 (p + q))
    (hl3_mem : ∀ ⦃p q r : ℤ⦄ ⦃x y z : A⦄,
      x ∈ 𝒜 p → y ∈ 𝒜 q → z ∈ 𝒜 r → l₃ x y z ∈ 𝒜 (p + q + r - 1))
    (hl1 : ∀ ⦃p : ℤ⦄ ⦃x : A⦄, x ∈ 𝒜 p → ι (l₁ x) = bracket μ₂ (ι x))
    (hl2 : ∀ ⦃p q : ℤ⦄ ⦃x y : A⦄, x ∈ 𝒜 p → y ∈ 𝒜 q →
      ι (l₂ x y) = (p - 1).negOnePow • bracket (bracket μ₁ (ι x)) (ι y))
    (hl3 : ∀ ⦃p q r : ℤ⦄ ⦃x y z : A⦄, x ∈ 𝒜 p → y ∈ 𝒜 q → z ∈ 𝒜 r →
      ι (l₃ x y z) = (q - 1).negOnePow • bracket (bracket (bracket ϕ₁ (ι x)) (ι y)) (ι z)) :
    IsLInftyAlgebra 𝒜 (derivedBracketThreeOps l₁ l₂ l₃) := by
  let S : DerivedSetup ℒ bracket 𝒜 ι μ₂ μ₁ ϕ₁ l₁ l₂ l₃ :=
    ⟨hLie, hι, hmem, hcomm, hμ₂, hμ₁, hϕ₁, hmc22, hmc12, hmc11, hmc1p, hmcpp,
      hl1_mem, hl2_mem, hl3_mem, hl1, hl2, hl3⟩
  refine isLInftyAlgebra_of_three 𝒜 (derivedBracketThreeOps l₁ l₂ l₃)
    (derivedBracketThreeOps_zero l₁ l₂ l₃)
    (fun k hk ↦ derivedBracketThreeOps_of_four_le l₁ l₂ l₃ hk) ?_ ?_ ?_
  · intro k hk1 hk3 d x hx
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
    · rw [derivedBracketThreeOps_one_apply]; simpa [Fin.sum_univ_one] using hl1_mem (hx 0)
    · rw [derivedBracketThreeOps_two_apply]
      simpa [Fin.sum_univ_two] using hl2_mem (hx 0) (hx 1)
    · rw [derivedBracketThreeOps_three_apply]
      convert hl3_mem (hx 0) (hx 1) (hx 2) using 2; simp [Fin.sum_univ_three]; ring
  · intro k hk1 hk3 σ d x hx
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
    · obtain rfl : σ = 1 := Subsingleton.elim σ 1; simp
    · refine skew_of_swap2 (derivedBracketThreeOps l₁ l₂ l₃ 2) (fun {d x} hx ↦ ?_) σ hx
      simp only [derivedBracketThreeOps_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact db_l2_skew S (hx 0) (hx 1)
    · refine skew_of_swap3 (derivedBracketThreeOps l₁ l₂ l₃ 3)
        (fun {d x} hx ↦ by
          simp only [derivedBracketThreeOps_three_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two]
          exact db_l3_swap01 S (hx 0) (hx 1) (hx 2))
        (fun {d x} hx ↦ by
          simp only [derivedBracketThreeOps_three_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two]
          exact db_l3_swap12 S (hx 0) (hx 1) (hx 2)) σ hx
  · intro n hn1 hn5 d x hx
    rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5) with
      rfl | rfl | rfl | rfl | rfl
    · exact db_jacobi_1 S hx
    · exact db_jacobi_2 S hx
    · exact db_jacobi_3 S hx
    · exact db_jacobi_4 S hx
    · exact db_jacobi_5 S hx

/-- **Binary specialization of derived brackets**: when `ϕ₁ = 0` (`[μ₁, μ₁] = 0`) and `𝒜` has a
direct-sum decomposition, the unary and binary derived brackets `(l₁, l₂)` endow `(A, 𝒜)` with the
structure of a differential graded Lie algebra `TauCeti.IsDGLieAlgebra 𝒜 0 l₂ l₁` of degree `0`. -/
theorem isDGLieAlgebra_derivedBracketTwo {R L A : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup L] [Module R L] {ℒ : ℤ → Submodule R L} {bracket : L →ₗ[R] L →ₗ[R] L}
    [hLie : TauCeti.IsGradedLieAlgebra ℒ (-1) bracket]
    [AddCommGroup A] [Module R A] {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜]
    {ι : A →ₗ[R] L}
    (hι : Function.Injective ι) (hmem : ∀ ⦃p : ℤ⦄ ⦃x : A⦄, x ∈ 𝒜 p → ι x ∈ ℒ p)
    (hcomm : ∀ ⦃p q : ℤ⦄ ⦃x y : A⦄, x ∈ 𝒜 p → y ∈ 𝒜 q → bracket (ι x) (ι y) = 0)
    {μ₂ μ₁ : L} (hμ₂ : μ₂ ∈ ℒ 2) (hμ₁ : μ₁ ∈ ℒ 2)
    (hmc22 : bracket μ₂ μ₂ = 0) (hmc12 : bracket μ₁ μ₂ = 0) (hmc11 : bracket μ₁ μ₁ = 0)
    {l₁ : A →ₗ[R] A} {l₂ : A →ₗ[R] A →ₗ[R] A}
    (hl1_mem : ∀ ⦃p : ℤ⦄ ⦃x : A⦄, x ∈ 𝒜 p → l₁ x ∈ 𝒜 (p + 1))
    (hl2_mem : ∀ ⦃p q : ℤ⦄ ⦃x y : A⦄, x ∈ 𝒜 p → y ∈ 𝒜 q → l₂ x y ∈ 𝒜 (p + q))
    (hl1 : ∀ ⦃p : ℤ⦄ ⦃x : A⦄, x ∈ 𝒜 p → ι (l₁ x) = bracket μ₂ (ι x))
    (hl2 : ∀ ⦃p q : ℤ⦄ ⦃x y : A⦄, x ∈ 𝒜 p → y ∈ 𝒜 q →
      ι (l₂ x y) = (p - 1).negOnePow • bracket (bracket μ₁ (ι x)) (ι y)) :
    TauCeti.IsDGLieAlgebra 𝒜 0 l₂ l₁ := by
  let S : DerivedSetup ℒ bracket 𝒜 ι μ₂ μ₁ 0 l₁ l₂ 0 :=
    ⟨hLie, hι, hmem, hcomm, hμ₂, hμ₁, zero_mem _, hmc22, hmc12,
      by simp [hmc11], by simp, by simp, hl1_mem, hl2_mem, fun _ _ _ _ _ _ _ _ _ ↦ zero_mem _,
      hl1, hl2, fun _ _ _ _ _ _ _ _ _ ↦ by simp⟩
  refine
    { bracket_mem := fun {p q x y} hx hy ↦ by simpa using hl2_mem hx hy
      skew := fun {p q x y} hx hy ↦ by simpa using db_l2_skew S hx hy
      jacobi := fun {p q r x y z} hx hy hz ↦ ?_
      map_mem := hl1_mem
      sq_zero := fun x ↦ ?_
      leibniz := fun {p x} hx y ↦ ?_ }
  · have h3 := db_jacobi_3 S (d := ![p, q, r]) (x := ![x, y, z])
      (fun i ↦ by fin_cases i <;> assumption)
    rw [linftyJacobiTerm_three_eq] at h3
    simp only [derivedBracketThreeOps_one_apply, derivedBracketThreeOps_two_apply,
      derivedBracketThreeOps_three_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, LinearMap.zero_apply,
      map_zero, sub_zero, smul_zero, add_zero, neg_zero, zero_add] at h3
    rw [db_l2_skew S hy (hl2_mem hx hz), db_l2_skew S hx (hl2_mem hy hz)] at h3
    simp only [smul_smul] at h3
    have hs1 : (q * r).negOnePow * -(q * (p + r)).negOnePow =
        -((p + 0) * (q + 0)).negOnePow := by
      rw [mul_neg, neg_inj, add_zero, add_zero]
      exact TauCeti.negOnePow_mul_negOnePow_of_even ⟨q * r, by ring⟩
    have hs2 : (p * q + p * r).negOnePow * -(p * (q + r)).negOnePow = -1 := by
      rw [mul_neg, neg_inj, ← Int.negOnePow_zero]
      exact TauCeti.negOnePow_mul_negOnePow_of_even ⟨p * q + p * r, by ring⟩
    rw [hs1, hs2, Units.neg_smul, sub_neg_eq_add, Units.neg_smul, one_smul] at h3
    exact (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm, add_left_comm] using h3)).symm
  · induction x using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add u v hu hv => simp [map_add, hu, hv]
    | @homogeneous p u =>
      have h1 := db_jacobi_1 S (d := ![p]) (x := ![u]) (fun i ↦ by fin_cases i; exact u.2)
      rw [linftyJacobiTerm_one_eq] at h1; simpa using h1
  · induction y using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add u v hu hv => simp only [map_add, smul_add, hu, hv]; abel
    | @homogeneous q y =>
      have h2 := db_jacobi_2 S (d := ![p, q]) (x := ![x, y])
        (fun i ↦ by fin_cases i <;> [exact hx; exact y.2])
      rw [linftyJacobiTerm_two_eq] at h2
      simp only [derivedBracketThreeOps_one_apply, derivedBracketThreeOps_two_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h2
      rw [db_l2_skew S hx (hl1_mem y.2)] at h2
      simp only [smul_smul] at h2
      have hsign : (p * q).negOnePow * -(p * (q + 1)).negOnePow = -(p + 0).negOnePow := by
        rw [mul_neg, neg_inj, add_zero]
        exact TauCeti.negOnePow_mul_negOnePow_of_even ⟨p * q, by ring⟩
      rw [hsign, Units.neg_smul, sub_neg_eq_add] at h2
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm, add_left_comm] using h2)

end DerivedBracketMain

/-! ### 3. Concrete rational witness -/

section Witnesses

private def subCoordZero (n : ℕ) (j : Fin n) : Submodule ℚ (Fin n → ℚ) where
  carrier := {x | x j = 0}
  zero_mem' := rfl
  add_mem' := by intro a b ha hb; simp_all
  smul_mem' := by intro c a ha; simp_all

private lemma mem_subCoordZero {n : ℕ} {j : Fin n} {x : Fin n → ℚ} :
    x ∈ subCoordZero n j ↔ x j = 0 :=
  Iff.rfl

private def subTailZero (n : ℕ) : Submodule ℚ (Fin (n + 1) → ℚ) where
  carrier := {x | ∀ i : Fin (n + 1), i ≠ 0 → x i = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := by intro a b ha hb i hi; simp [Pi.add_apply, ha i hi, hb i hi]
  smul_mem' := by intro c a ha i hi; simp [ha i hi]

private lemma mem_subTailZero {n : ℕ} {x : Fin (n + 1) → ℚ} :
    x ∈ subTailZero n ↔ ∀ i : Fin (n + 1), i ≠ 0 → x i = 0 :=
  Iff.rfl

private def gradingTwo : ℤ → Submodule ℚ (Fin 2 → ℚ)
  | 1 => subCoordZero 2 1
  | 2 => subCoordZero 2 0
  | _ => ⊥

private lemma mem_gradingTwo_one {x : Fin 2 → ℚ} : x ∈ gradingTwo 1 ↔ x 1 = 0 :=
  Iff.rfl

private lemma mem_gradingTwo_two {x : Fin 2 → ℚ} : x ∈ gradingTwo 2 ↔ x 0 = 0 :=
  Iff.rfl

private lemma mem_gradingTwo_ne_one {p : ℤ} {x : Fin 2 → ℚ} (hx : x ∈ gradingTwo p)
    (hp : p ≠ 1) : x 0 = 0 := by
  by_cases hp2 : p = 2
  · subst hp2; exact mem_gradingTwo_two.mp hx
  · have hbot : gradingTwo p = ⊥ := by rcases p with (_ | _ | n) | n <;> simp_all [gradingTwo]
    rw [hbot, Submodule.mem_bot] at hx; simp [hx]

private def lin1 (c : ℚ) : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  (LinearMap.proj 0).smulRight ![0, c]

private def lin2 (c : ℚ) : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  (LinearMap.proj 0).smulRight (lin1 c)

private def lin3 (c : ℚ) :
    (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  (LinearMap.proj 0).smulRight (lin2 c)

@[simp] private lemma lin1_apply (c : ℚ) (x : Fin 2 → ℚ) : lin1 c x = ![0, x 0 * c] := by
  ext i; fin_cases i <;> simp [lin1]

@[simp] private lemma lin2_apply (c : ℚ) (x y : Fin 2 → ℚ) :
    lin2 c x y = ![0, x 0 * (y 0 * c)] := by
  ext i; fin_cases i <;> simp [lin2, lin1]

@[simp] private lemma lin3_apply (c : ℚ) (x y z : Fin 2 → ℚ) :
    lin3 c x y z = ![0, x 0 * (y 0 * (z 0 * c))] := by
  ext i; fin_cases i <;> simp [lin3, lin2, lin1]

private def br7Raw (x y : Fin 7 → ℚ) : Fin 7 → ℚ :=
  ![0, (x 2 * y 0 - x 0 * y 2) + (x 5 * y 0 - x 0 * y 5), 0, 0, 0,
    (x 3 * y 0 - x 0 * y 3) + (x 6 * y 0 - x 0 * y 6), x 4 * y 0 - x 0 * y 4]

private def br7 : (Fin 7 → ℚ) →ₗ[ℚ] (Fin 7 → ℚ) →ₗ[ℚ] (Fin 7 → ℚ) where
  toFun x :=
    { toFun := br7Raw x,
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp [br7Raw] <;> ring,
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp [br7Raw] <;> ring }
  map_add' a b := by ext y i; fin_cases i <;> simp [br7Raw] <;> ring
  map_smul' c a := by ext y i; fin_cases i <;> simp [br7Raw] <;> ring

private lemma br7_zero (x y : Fin 7 → ℚ) : br7 x y 0 = 0 := by
  simp [br7, br7Raw]

/-- Nontrivial witness for the higher derived bracket construction over `ℚ`: a graded Lie algebra
`(Fin 7 → ℚ, ℒ, -1, bracket)` of degree `-1` and an abelian graded subspace `(Fin 2 → ℚ, 𝒜)`
yielding a `3`-bracket $L_\infty$-algebra `derivedBracketThreeOps l₁ l₂ l₃` with
`l₁, l₂, l₃ ≠ 0`. -/
private theorem witness_derivedBracketThreeOps_rat :
    ∃ (ℒ : ℤ → Submodule ℚ (Fin 7 → ℚ))
      (bracket : (Fin 7 → ℚ) →ₗ[ℚ] (Fin 7 → ℚ) →ₗ[ℚ] (Fin 7 → ℚ))
      (𝒜 : ℤ → Submodule ℚ (Fin 2 → ℚ))
      (l₁ : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ))
      (l₂ : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ))
      (l₃ : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)),
      TauCeti.IsGradedLieAlgebra ℒ (-1) bracket ∧
        IsLInftyAlgebra 𝒜 (derivedBracketThreeOps l₁ l₂ l₃) ∧
        l₁ ≠ 0 ∧ l₂ ≠ 0 ∧ l₃ ≠ 0 := by
  let ℒ : ℤ → Submodule ℚ (Fin 7 → ℚ) | 1 => subTailZero 6 | 2 => subCoordZero 7 0 | _ => ⊥
  have hL0 : ∀ {p : ℤ} {x : Fin 7 → ℚ}, x ∈ ℒ p → p ≠ 1 → p ≠ 2 → x = 0 := fun {p x} hx hp1 hp2 ↦ by
    have hbot : ℒ p = ⊥ := by rcases p with (_ | _ | n) | n <;> simp_all [ℒ]
    rw [hbot, Submodule.mem_bot] at hx; exact hx
  have hL1 : ∀ {p : ℤ} {x : Fin 7 → ℚ}, x ∈ ℒ p → p ≠ 1 → x 0 = 0 := fun {p x} hx hp ↦ by
    by_cases hp2 : p = 2
    · subst hp2; exact mem_subCoordZero.mp hx
    · rw [hL0 hx hp hp2]; rfl
  have hL2 : ∀ {p : ℤ} {x : Fin 7 → ℚ}, x ∈ ℒ p → p ≠ 2 → ∀ i : Fin 7, i ≠ 0 → x i = 0 :=
    fun {p x} hx hp i hi ↦ by
      by_cases hp1 : p = 1
      · subst hp1; exact mem_subTailZero.mp hx i hi
      · rw [hL0 hx hp1 hp]; rfl
  have hbrz : ∀ {p q : ℤ} {x y : Fin 7 → ℚ},
      x ∈ ℒ p → y ∈ ℒ q → ¬((p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1)) → br7 x y = 0 :=
    fun {p q x y} hx hy h12 ↦ by
      by_cases hp1 : p = 1
      · have hx' := hL2 hx (by omega); have hy' := hL2 hy (fun h ↦ h12 (Or.inl ⟨hp1, h⟩))
        ext i; fin_cases i <;> simp [br7, br7Raw, hx', hy']
      · by_cases hq1 : q = 1
        · have hx' := hL2 hx (fun h ↦ h12 (Or.inr ⟨h, hq1⟩)); have hy' := hL2 hy (by omega)
          ext i; fin_cases i <;> simp [br7, br7Raw, hx', hy']
        · have hx0 := hL1 hx hp1; have hy0 := hL1 hy hq1
          ext i; fin_cases i <;> simp [br7, br7Raw, hx0, hy0]
  have hLie : TauCeti.IsGradedLieAlgebra ℒ (-1) br7 :=
    { bracket_mem := fun {p q x y} hx hy ↦ by
        by_cases h12 : (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1)
        · rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact mem_subCoordZero.mpr (br7_zero x y)
        · rw [hbrz hx hy h12]; exact zero_mem _
      skew := fun {p q x y} hx hy ↦ by
        have hskew : br7 y x = -br7 x y := by ext i; fin_cases i <;> simp [br7, br7Raw] <;> ring
        by_cases h12 : (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1)
        · rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hskew]
        · rw [hskew, hbrz hx hy h12, smul_zero, neg_zero]
      jacobi := fun {p q r x y z} hx hy hz ↦ by
        have h22_0 : ∀ {u v : Fin 7 → ℚ}, u 0 = 0 → v 0 = 0 → br7 u v = 0 := fun hu hv ↦ by
          ext i; fin_cases i <;> simp [br7, br7Raw, hu, hv]
        by_cases hp : p = 1 ∨ p = 2
        · by_cases hq : q = 1 ∨ q = 2
          · by_cases hr : r = 1 ∨ r = 2
            · rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl
              · rw [hbrz (p := 1) (q := 1) hy hz (by decide),
                  hbrz (p := 1) (q := 1) hx hy (by decide),
                  hbrz (p := 1) (q := 1) hx hz (by decide)]; simp
              · ext i; fin_cases i <;>
                  simp [br7, br7Raw, mem_subTailZero.mp hx, mem_subTailZero.mp hy,
                    mem_subCoordZero.mp hz] <;> ring
              · ext i; fin_cases i <;>
                  simp [br7, br7Raw, mem_subTailZero.mp hx, mem_subCoordZero.mp hy,
                    mem_subTailZero.mp hz] <;> ring
              · rw [hbrz (p := 2) (q := 2) hy hz (by decide),
                  h22_0 (br7_zero x y) (mem_subCoordZero.mp hz),
                  h22_0 (mem_subCoordZero.mp hy) (br7_zero x z)]; simp
              · ext i; fin_cases i <;>
                  simp [br7, br7Raw, mem_subCoordZero.mp hx, mem_subTailZero.mp hy,
                    mem_subTailZero.mp hz] <;> ring
              · rw [hbrz (p := 2) (q := 2) hx hz (by decide),
                  h22_0 (mem_subCoordZero.mp hx) (br7_zero y z),
                  h22_0 (br7_zero x y) (mem_subCoordZero.mp hz)]; simp
              · rw [hbrz (p := 2) (q := 2) hx hy (by decide),
                  h22_0 (mem_subCoordZero.mp hx) (br7_zero y z),
                  h22_0 (mem_subCoordZero.mp hy) (br7_zero x z)]; simp
              · rw [hbrz (p := 2) (q := 2) hy hz (by decide),
                  hbrz (p := 2) (q := 2) hx hy (by decide),
                  hbrz (p := 2) (q := 2) hx hz (by decide)]; simp
            · obtain rfl : z = 0 := hL0 hz (by omega) (by omega); simp
          · obtain rfl : y = 0 := hL0 hy (by omega) (by omega); simp
        · obtain rfl : x = 0 := hL0 hx (by omega) (by omega); simp }
  let ι : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 7 → ℚ) :=
    { toFun := fun a ↦ ![a 0, a 1, 0, 0, 0, 0, 0],
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp,
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp }
  let μ₂ : Fin 7 → ℚ := ![0, 0, 1, 0, 0, 0, 0]
  let μ₁ : Fin 7 → ℚ := ![0, 0, 0, 1, 0, 0, 0]
  let ϕ₁ : Fin 7 → ℚ := ![0, 0, 0, 0, 1, 0, 0]
  have hDB := @isLInftyAlgebra_derivedBracketThreeOps ℚ (Fin 7 → ℚ) (Fin 2 → ℚ) _ _ _ _
    ℒ br7 hLie _ _ gradingTwo ι
    (fun a b h ↦ by
      ext i; fin_cases i <;> [simpa [ι] using congrFun h 0; simpa [ι] using congrFun h 1])
    (fun {p x} hx ↦ by
      by_cases hp1 : p = 1
      · subst hp1; intro i hi
        fin_cases i <;> [exact absurd rfl hi; exact mem_gradingTwo_one.mp hx;
          simp [ι]; simp [ι]; simp [ι]; simp [ι]; simp [ι]]
      · by_cases hp2 : p = 2
        · subst hp2; exact mem_subCoordZero.mpr (mem_gradingTwo_two.mp hx)
        · have hbot : gradingTwo p = ⊥ := by
            rcases p with (_ | _ | n) | n <;> simp_all [gradingTwo]
          rw [hbot, Submodule.mem_bot] at hx; rw [hx, map_zero]; exact zero_mem _)
    (fun {p q x y} _ _ ↦ by ext i; fin_cases i <;> simp [br7, br7Raw, ι])
    μ₂ μ₁ ϕ₁ (mem_subCoordZero.mpr (by simp [μ₂])) (mem_subCoordZero.mpr (by simp [μ₁]))
    (mem_subCoordZero.mpr (by simp [ϕ₁]))
    (by ext i; fin_cases i <;> simp [br7, br7Raw, μ₂])
    (by ext i; fin_cases i <;> simp [br7, br7Raw, μ₁, μ₂])
    (by ext i; fin_cases i <;> simp [br7, br7Raw, μ₁, μ₂, ϕ₁])
    (by ext i; fin_cases i <;> simp [br7, br7Raw, μ₁, ϕ₁])
    (by ext i; fin_cases i <;> simp [br7, br7Raw, ϕ₁])
    (lin1 1) (lin2 1) (lin3 1)
    (fun {p x} hx ↦ by
      by_cases hp : p = 1
      · subst hp; exact mem_gradingTwo_two.mpr (by simp [lin1])
      · have h0 := mem_gradingTwo_ne_one hx hp
        have : lin1 1 x = 0 := by ext i; fin_cases i <;> simp [h0]
        rw [this]; exact zero_mem _)
    (fun {p q x y} hx hy ↦ by
      by_cases hpq : p = 1 ∧ q = 1
      · rw [hpq.1, hpq.2]; exact mem_gradingTwo_two.mpr (by simp)
      · have hz : x 0 = 0 ∨ y 0 = 0 := by
          by_cases h1 : p = 1
          · exact Or.inr (mem_gradingTwo_ne_one hy fun h2 ↦ hpq ⟨h1, h2⟩)
          · exact Or.inl (mem_gradingTwo_ne_one hx h1)
        have : lin2 1 x y = 0 := by rcases hz with hz | hz <;> ext i <;> fin_cases i <;> simp [hz]
        rw [this]; exact zero_mem _)
    (fun {p q r x y z} hx hy hz ↦ by
      by_cases hpqr : p = 1 ∧ q = 1 ∧ r = 1
      · rw [hpqr.1, hpqr.2.1, hpqr.2.2]; exact mem_gradingTwo_two.mpr (by simp)
      · have hz0 : x 0 = 0 ∨ y 0 = 0 ∨ z 0 = 0 := by
          by_cases h1 : p = 1
          · by_cases h2 : q = 1
            · exact Or.inr (Or.inr (mem_gradingTwo_ne_one hz fun h3 ↦ hpqr ⟨h1, h2, h3⟩))
            · exact Or.inr (Or.inl (mem_gradingTwo_ne_one hy h2))
          · exact Or.inl (mem_gradingTwo_ne_one hx h1)
        have : lin3 1 x y z = 0 := by
          rcases hz0 with hz0 | hz0 | hz0 <;> ext i <;> fin_cases i <;> simp [hz0]
        rw [this]; exact zero_mem _)
    (fun {p x} _ ↦ by ext i; fin_cases i <;> simp [ι, br7, br7Raw, μ₂])
    (fun {p q x y} hx _ ↦ by
      by_cases hp : p = 1
      · subst hp; ext i; fin_cases i <;> simp [ι, br7, br7Raw, μ₁]
      · have hx0 := mem_gradingTwo_ne_one hx hp
        ext i; fin_cases i <;> simp [ι, br7, br7Raw, μ₁, hx0])
    (fun {p q r x y z} _ hy _ ↦ by
      by_cases hq : q = 1
      · subst hq; rw [sub_self, Int.negOnePow_zero, one_smul]
        ext i; fin_cases i <;> simp [ι, br7, br7Raw, ϕ₁]; ring
      · have hy0 := mem_gradingTwo_ne_one hy hq
        ext i; fin_cases i <;> simp [ι, br7, br7Raw, ϕ₁, hy0])
  let e₀ : Fin 2 → ℚ := ![1, 0]
  refine ⟨ℒ, br7, gradingTwo, lin1 1, lin2 1, lin3 1, hLie, hDB, ?_, ?_, ?_⟩
  · intro h; have := congrFun (congrArg (fun f ↦ f e₀) h) 1; simp [e₀] at this
  · intro h; have := congrFun (congrArg (fun f ↦ f e₀ e₀) h) 1; simp [e₀] at this
  · intro h; have := congrFun (congrArg (fun f ↦ f e₀ e₀ e₀) h) 1; simp [e₀] at this

end Witnesses

end PaperLib.LInfty
