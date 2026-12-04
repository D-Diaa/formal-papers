module

public import PaperLib.Algebra.NonAssociative.Jordan.Basic

import Mathlib.Tactic.LinearCombination

/-!
# Albert Peirce Decompositions in Commutative Jordan Algebras

For any idempotent $e = e \circ e$ in a commutative Jordan `R`-algebra with `Invertible (2 : R)`,
left multiplication $L_e$ satisfies the cubic identity $2 L_e^3 - 3 L_e^2 + L_e = 0$, the
mutually orthogonal idempotent projections `CommJordan.peirceProjOne`,
`CommJordan.peirceProjHalf`, and `CommJordan.peirceProjZero` decompose
$J = J_1(e) \oplus J_{1/2}(e) \oplus J_0(e)$, and the Peirce submodules obey all six Albert
multiplication laws.

## Main declarations

- `CommJordan.peirceProjOne`, `CommJordan.peirceProjHalf`, `CommJordan.peirceProjZero`,
  `CommJordan.peirceOne`, `CommJordan.peirceHalf`, `CommJordan.peirceZero`
- `CommJordan.mulLeft_idempotent_cubic`,
  `CommJordan.peirceOne_sup_peirceHalf_sup_peirceZero`
- `CommJordan.mul_mem_peirceOne`, `CommJordan.mul_mem_peirceZero`,
  `CommJordan.mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero`,
  `CommJordan.mul_mem_peirceHalf_of_mem_peirceOne`,
  `CommJordan.mul_mem_peirceHalf_of_mem_peirceZero`,
  `CommJordan.mul_mem_peirceOne_sup_peirceZero_of_mem_peirceHalf`
-/

public section

namespace CommJordan

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Albert Peirce decomposition and multiplication laws -/

section PeirceProjectionsDefs

variable (R : Type*) {J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J]
  [Module R J] [SMulCommClass R J J]

/-- The Peirce $1$-projection $P_1(e) = 2 L_e^2 - L_e \in \mathrm{End}_R(J)$. -/
def peirceProjOne (e : J) : Module.End R J :=
  (2 : R) • (LinearMap.mulLeft R e * LinearMap.mulLeft R e) - LinearMap.mulLeft R e

/-- Operator definition of `CommJordan.peirceProjOne`. -/
theorem peirceProjOne_def (e : J) :
    peirceProjOne R e =
      (2 : R) • (LinearMap.mulLeft R e * LinearMap.mulLeft R e) - LinearMap.mulLeft R e := by rfl

/-- Pointwise evaluation of the Peirce $1$-projection $P_1(e)(x) = 2 (e \circ (e \circ x)) -
e \circ x$. -/
@[simp, grind =]
theorem peirceProjOne_apply (e x : J) :
    peirceProjOne R e x = (2 : R) • (e * (e * x)) - e * x := by rfl

/-- The Peirce $1/2$-projection $P_{1/2}(e) = 4(L_e - L_e^2) \in \mathrm{End}_R(J)$. -/
def peirceProjHalf (e : J) : Module.End R J :=
  (4 : R) • (LinearMap.mulLeft R e - LinearMap.mulLeft R e * LinearMap.mulLeft R e)

/-- Operator definition of `CommJordan.peirceProjHalf`. -/
theorem peirceProjHalf_def (e : J) :
    peirceProjHalf R e =
      (4 : R) • (LinearMap.mulLeft R e - LinearMap.mulLeft R e * LinearMap.mulLeft R e) := by rfl

/-- Pointwise evaluation of the Peirce $1/2$-projection $P_{1/2}(e)(x) = 4 (e \circ x -
e \circ (e \circ x))$. -/
@[simp, grind =]
theorem peirceProjHalf_apply (e x : J) :
    peirceProjHalf R e x = (4 : R) • (e * x - e * (e * x)) := by rfl

/-- The Peirce $0$-projection $P_0(e) = \mathrm{id}_J - 3 L_e + 2 L_e^2 \in \mathrm{End}_R(J)$. -/
def peirceProjZero (e : J) : Module.End R J :=
  1 - (3 : R) • LinearMap.mulLeft R e + (2 : R) • (LinearMap.mulLeft R e * LinearMap.mulLeft R e)

/-- Operator definition of `CommJordan.peirceProjZero`. -/
theorem peirceProjZero_def (e : J) :
    peirceProjZero R e =
      1 - (3 : R) • LinearMap.mulLeft R e +
        (2 : R) • (LinearMap.mulLeft R e * LinearMap.mulLeft R e) := by rfl

/-- Pointwise evaluation of the Peirce $0$-projection $P_0(e)(x) = x - 3 (e \circ x) +
2 (e \circ (e \circ x))$. -/
@[simp, grind =]
theorem peirceProjZero_apply (e x : J) :
    peirceProjZero R e x = x - (3 : R) • (e * x) + (2 : R) • (e * (e * x)) := by rfl

/-- Partition of unity $P_1(e) + P_{1/2}(e) + P_0(e) = \mathrm{id}_J$ in $\mathrm{End}_R(J)$. -/
theorem peirceProjOne_add_peirceProjHalf_add_peirceProjZero (e : J) :
    peirceProjOne R e + peirceProjHalf R e + peirceProjZero R e = 1 := by
  ext x
  simp only [LinearMap.add_apply, peirceProjOne_apply, peirceProjHalf_apply,
    peirceProjZero_apply, one_apply_eq_self]
  module

/-- Every element `x : J` decomposes as $P_1(e)(x) + P_{1/2}(e)(x) + P_0(e)(x)$. -/
theorem eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero (e x : J) :
    x = peirceProjOne R e x + peirceProjHalf R e x + peirceProjZero R e x := by
  have h := DFunLike.congr_fun (peirceProjOne_add_peirceProjHalf_add_peirceProjZero R e) x
  simpa only [LinearMap.add_apply, one_apply_eq_self] using h.symm

/-- For an idempotent $e = e \circ e$, the Peirce $1$-projection agrees with $U_e$. -/
theorem peirceProjOne_eq_quadOp {e : J} (he : IsIdempotentElem e) :
    peirceProjOne R e = quadOp R e := by rw [peirceProjOne_def, quadOp_def, he.eq]

/-- The Peirce $1$-submodule $J_1(e) = \{x \in J : e \circ x = x\}$. -/
def peirceOne (e : J) : Submodule R J := LinearMap.ker (LinearMap.mulLeft R e - 1)

/-- Kernel definition of `CommJordan.peirceOne`. -/
theorem peirceOne_def (e : J) :
    peirceOne R e = LinearMap.ker (LinearMap.mulLeft R e - 1) := by rfl

/-- Membership characterization for the Peirce $1$-submodule $J_1(e)$. -/
@[simp, grind =]
theorem mem_peirceOne_iff {e x : J} : x ∈ peirceOne R e ↔ e * x = x := by
  rw [peirceOne_def, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulLeft_apply,
    one_apply_eq_self, sub_eq_zero]

/-- The Peirce $0$-submodule $J_0(e) = \{x \in J : e \circ x = 0\}$. -/
def peirceZero (e : J) : Submodule R J := LinearMap.ker (LinearMap.mulLeft R e)

/-- Kernel definition of `CommJordan.peirceZero`. -/
theorem peirceZero_def (e : J) : peirceZero R e = LinearMap.ker (LinearMap.mulLeft R e) := by rfl

/-- Membership characterization for the Peirce $0$-submodule $J_0(e)$. -/
@[simp, grind =]
theorem mem_peirceZero_iff {e x : J} : x ∈ peirceZero R e ↔ e * x = 0 := by rfl

/-- The Peirce $1/2$-submodule $J_{1/2}(e) = \{x \in J : e \circ x = 2^{-1} x\}$. -/
def peirceHalf [Invertible (2 : R)] (e : J) : Submodule R J :=
  LinearMap.ker (LinearMap.mulLeft R e - ⅟(2 : R) • (1 : Module.End R J))

/-- Kernel definition of `CommJordan.peirceHalf`. -/
theorem peirceHalf_def [Invertible (2 : R)] (e : J) :
    peirceHalf R e = LinearMap.ker (LinearMap.mulLeft R e - ⅟(2 : R) • (1 : Module.End R J)) := by
  rfl

/-- Membership characterization for the Peirce $1/2$-submodule $J_{1/2}(e)$. -/
@[simp, grind =]
theorem mem_peirceHalf_iff [Invertible (2 : R)] {e x : J} :
    x ∈ peirceHalf R e ↔ e * x = ⅟(2 : R) • x := by
  rw [peirceHalf_def, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulLeft_apply,
    LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero]

/-- The Peirce $1$-projection acts as the identity on $J_1(e)$. -/
theorem peirceProjOne_eq_self_of_mem_peirceOne {e x : J} (hx : x ∈ peirceOne R e) :
    peirceProjOne R e x = x := by
  have hx' := (mem_peirceOne_iff R).mp hx
  rw [peirceProjOne_apply, hx', hx']; module

/-- The Peirce $1/2$-projection vanishes on $J_1(e)$. -/
theorem peirceProjHalf_eq_zero_of_mem_peirceOne {e x : J} (hx : x ∈ peirceOne R e) :
    peirceProjHalf R e x = 0 := by
  have hx' := (mem_peirceOne_iff R).mp hx
  rw [peirceProjHalf_apply, hx', hx', sub_self, smul_zero]

/-- The Peirce $0$-projection vanishes on $J_1(e)$. -/
theorem peirceProjZero_eq_zero_of_mem_peirceOne {e x : J} (hx : x ∈ peirceOne R e) :
    peirceProjZero R e x = 0 := by
  have hx' := (mem_peirceOne_iff R).mp hx
  rw [peirceProjZero_apply, hx', hx']; module

/-- The Peirce $1$-projection vanishes on $J_0(e)$. -/
theorem peirceProjOne_eq_zero_of_mem_peirceZero {e x : J} (hx : x ∈ peirceZero R e) :
    peirceProjOne R e x = 0 := by
  rw [peirceProjOne_apply, (mem_peirceZero_iff R).mp hx, mul_zero, smul_zero, sub_zero]

/-- The Peirce $1/2$-projection vanishes on $J_0(e)$. -/
theorem peirceProjHalf_eq_zero_of_mem_peirceZero {e x : J} (hx : x ∈ peirceZero R e) :
    peirceProjHalf R e x = 0 := by
  rw [peirceProjHalf_apply, (mem_peirceZero_iff R).mp hx, mul_zero, sub_zero, smul_zero]

/-- The Peirce $0$-projection acts as the identity on $J_0(e)$. -/
theorem peirceProjZero_eq_self_of_mem_peirceZero {e x : J} (hx : x ∈ peirceZero R e) :
    peirceProjZero R e x = x := by
  rw [peirceProjZero_apply, (mem_peirceZero_iff R).mp hx, mul_zero, smul_zero, smul_zero,
    sub_zero, add_zero]

/-- The Peirce $1$- and $0$-submodules are disjoint. -/
theorem disjoint_peirceOne_peirceZero (e : J) : Disjoint (peirceOne R e) (peirceZero R e) := by
  rw [Submodule.disjoint_def]
  intro x hx₁ hx₀
  rw [← peirceProjOne_eq_self_of_mem_peirceOne R hx₁,
    peirceProjOne_eq_zero_of_mem_peirceZero R hx₀]

end PeirceProjectionsDefs

section PeirceZeroQuadOp

variable (R : Type*) {J : Type*} [CommRing R] [NonAssocCommRing J]
  [Module R J] [SMulCommClass R J J]

/-- For an idempotent $e = e \circ e$ in a unital commutative nonassociative `R`-algebra,
$P_0(e) = U_{1 - e}$. -/
theorem peirceProjZero_eq_quadOp_one_sub {e : J} (he : IsIdempotentElem e) :
    peirceProjZero R e = quadOp R (1 - e) := by
  have h1e : (1 - e) * (1 - e) = 1 - e := by
    rw [sub_mul, one_mul, mul_sub, mul_one, he.eq, sub_self, sub_zero]
  ext x
  rw [peirceProjZero_apply, quadOp_apply, h1e]
  simp only [sub_mul, mul_sub, one_mul]; module

end PeirceZeroQuadOp

section PeirceHalfEigenspaces

variable (R : Type*) {J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] [Invertible (2 : R)]

private lemma invOf_two_add_self : ⅟(2 : R) + ⅟(2 : R) = 1 := by
  rw [← two_mul, mul_invOf_self]

private lemma two_mul_invOf_two_sq : (2 : R) * (⅟(2 : R) * ⅟(2 : R)) = ⅟(2 : R) := by
  rw [← mul_assoc, mul_invOf_self, one_mul]

private lemma four_mul_invOf_two_sq : (4 : R) * (⅟(2 : R) * ⅟(2 : R)) = 1 := by
  have h4 : (4 : R) = 2 * 2 := by norm_num
  rw [h4, mul_assoc, ← mul_assoc (2 : R) (⅟(2 : R)), mul_invOf_self, one_mul, mul_invOf_self]

/-- The Peirce $1$-projection vanishes on $J_{1/2}(e)$. -/
theorem peirceProjOne_eq_zero_of_mem_peirceHalf {e x : J} (hx : x ∈ peirceHalf R e) :
    peirceProjOne R e x = 0 := by
  have hx' := (mem_peirceHalf_iff R).mp hx
  have hxx : e * (e * x) = (⅟(2 : R) * ⅟(2 : R)) • x := by
    rw [hx', mul_smul_comm, hx', smul_smul]
  rw [peirceProjOne_apply, hxx, hx', smul_smul, two_mul_invOf_two_sq R, sub_self]

/-- The Peirce $1/2$-projection acts as the identity on $J_{1/2}(e)$. -/
theorem peirceProjHalf_eq_self_of_mem_peirceHalf {e x : J} (hx : x ∈ peirceHalf R e) :
    peirceProjHalf R e x = x := by
  have hx' := (mem_peirceHalf_iff R).mp hx
  have hxx : e * (e * x) = (⅟(2 : R) * ⅟(2 : R)) • x := by
    rw [hx', mul_smul_comm, hx', smul_smul]
  have h42 : (4 : R) * ⅟(2 : R) = 2 := by
    have h4 : (4 : R) = 2 * 2 := by norm_num
    rw [h4, mul_assoc, mul_invOf_self, mul_one]
  rw [peirceProjHalf_apply, hxx, hx', smul_sub, smul_smul, smul_smul, h42,
    four_mul_invOf_two_sq R]
  module

/-- The Peirce $0$-projection vanishes on $J_{1/2}(e)$. -/
theorem peirceProjZero_eq_zero_of_mem_peirceHalf {e x : J} (hx : x ∈ peirceHalf R e) :
    peirceProjZero R e x = 0 := by
  have hx' := eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero R e x
  rw [peirceProjOne_eq_zero_of_mem_peirceHalf R hx,
    peirceProjHalf_eq_self_of_mem_peirceHalf R hx, zero_add] at hx'
  linear_combination (norm := abel) -hx'

/-- Uniqueness of Peirce components: if $x = x_1 + x_{1/2} + x_0$ with $x_\lambda \in J_\lambda(e)$,
then $x_\lambda = P_\lambda(e)(x)$ for each $\lambda \in \{1, 1/2, 0\}$. -/
theorem peirce_decomp_unique {e x x₁ x₂ x₀ : J}
    (hx₁ : x₁ ∈ peirceOne R e) (hx₂ : x₂ ∈ peirceHalf R e) (hx₀ : x₀ ∈ peirceZero R e)
    (hx : x = x₁ + x₂ + x₀) :
    x₁ = peirceProjOne R e x ∧ x₂ = peirceProjHalf R e x ∧ x₀ = peirceProjZero R e x := by
  subst hx
  refine ⟨?_, ?_, ?_⟩
  · simp only [map_add, peirceProjOne_eq_self_of_mem_peirceOne R hx₁,
      peirceProjOne_eq_zero_of_mem_peirceHalf R hx₂,
      peirceProjOne_eq_zero_of_mem_peirceZero R hx₀, add_zero]
  · simp only [map_add, peirceProjHalf_eq_zero_of_mem_peirceOne R hx₁,
      peirceProjHalf_eq_self_of_mem_peirceHalf R hx₂,
      peirceProjHalf_eq_zero_of_mem_peirceZero R hx₀, zero_add, add_zero]
  · simp only [map_add, peirceProjZero_eq_zero_of_mem_peirceOne R hx₁,
      peirceProjZero_eq_zero_of_mem_peirceHalf R hx₂,
      peirceProjZero_eq_self_of_mem_peirceZero R hx₀, zero_add]

/-- The Peirce $1$- and $1/2$-submodules are disjoint. -/
theorem disjoint_peirceOne_peirceHalf (e : J) : Disjoint (peirceOne R e) (peirceHalf R e) := by
  rw [Submodule.disjoint_def]
  intro x hx₁ hx₂
  rw [← peirceProjOne_eq_self_of_mem_peirceOne R hx₁,
    peirceProjOne_eq_zero_of_mem_peirceHalf R hx₂]

/-- The Peirce $1/2$- and $0$-submodules are disjoint. -/
theorem disjoint_peirceHalf_peirceZero (e : J) : Disjoint (peirceHalf R e) (peirceZero R e) := by
  rw [Submodule.disjoint_def]
  intro x hx₂ hx₀
  rw [← peirceProjHalf_eq_self_of_mem_peirceHalf R hx₂,
    peirceProjHalf_eq_zero_of_mem_peirceZero R hx₀]

/-- The sum $J_1(e) \oplus J_{1/2}(e)$ is disjoint from $J_0(e)$. -/
theorem disjoint_peirceOne_sup_peirceHalf_peirceZero (e : J) :
    Disjoint (peirceOne R e ⊔ peirceHalf R e) (peirceZero R e) := by
  rw [Submodule.disjoint_def]
  intro x hx₁₂ hx₀
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx₁₂
  rw [← peirceProjZero_eq_self_of_mem_peirceZero R hx₀, map_add,
    peirceProjZero_eq_zero_of_mem_peirceOne R hx₁,
    peirceProjZero_eq_zero_of_mem_peirceHalf R hx₂, add_zero]

end PeirceHalfEigenspaces

section PeirceDecomposition

variable (R : Type*) {J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] [IsCommJordan J] [Invertible (2 : R)]

/-- Cubic polynomial identity $2 L_e^3 - 3 L_e^2 + L_e = 0$ in $\mathrm{End}_R(J)$ for an
idempotent $e = e \circ e$ in a commutative Jordan `R`-algebra. -/
theorem mulLeft_idempotent_cubic {e : J} (he : IsIdempotentElem e) :
    (2 : R) • (LinearMap.mulLeft R e : Module.End R J) ^ 3 -
      (3 : R) • (LinearMap.mulLeft R e : Module.End R J) ^ 2 +
      LinearMap.mulLeft R e = 0 := by
  have h := mulLeft_mul_mul R e e e
  rw [he.eq, he.eq] at h
  simp only [pow_succ, pow_zero, one_mul]
  ext x
  have hx := DFunLike.congr_fun h x
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    _root_.mul_apply_eq_comp, LinearMap.mulLeft_apply, LinearMap.zero_apply] at hx ⊢
  linear_combination (norm := module) hx

private lemma two_smul_eee {e : J} (he : IsIdempotentElem e) (x : J) :
    (2 : R) • (e * (e * (e * x))) = (3 : R) • (e * (e * x)) - e * x := by
  have h := DFunLike.congr_fun (mulLeft_idempotent_cubic R he) x
  simp only [pow_succ, pow_zero, one_mul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, _root_.mul_apply_eq_comp, LinearMap.mulLeft_apply,
    LinearMap.zero_apply] at h
  linear_combination (norm := abel) h

/-- For an idempotent $e$, $P_1(e)(x) \in J_1(e)$ for all `x : J`. -/
theorem peirceProjOne_mem_peirceOne {e : J} (he : IsIdempotentElem e) (x : J) :
    peirceProjOne R e x ∈ peirceOne R e := by
  rw [mem_peirceOne_iff, peirceProjOne_apply, mul_sub, mul_smul_comm, two_smul_eee R he x]
  module

/-- For an idempotent $e$, $P_{1/2}(e)(x) \in J_{1/2}(e)$ for all `x : J`. -/
theorem peirceProjHalf_mem_peirceHalf {e : J} (he : IsIdempotentElem e) (x : J) :
    peirceProjHalf R e x ∈ peirceHalf R e := by
  rw [mem_peirceHalf_iff, peirceProjHalf_apply, mul_smul_comm, mul_sub]
  have h4 : (4 : R) • (e * (e * x) - e * (e * (e * x))) =
      (2 : R) • ((2 : R) • (e * (e * x)) - (2 : R) • (e * (e * (e * x)))) := by module
  rw [h4, two_smul_eee R he x]
  have h2 : ⅟(2 : R) * 4 = 2 := by
    have h4' : (4 : R) = 2 * 2 := by norm_num
    rw [h4', ← mul_assoc, invOf_mul_self, one_mul]
  rw [smul_smul, h2]; module

/-- For an idempotent $e$, $P_0(e)(x) \in J_0(e)$ for all `x : J`. -/
theorem peirceProjZero_mem_peirceZero {e : J} (he : IsIdempotentElem e) (x : J) :
    peirceProjZero R e x ∈ peirceZero R e := by
  rw [mem_peirceZero_iff, peirceProjZero_apply, mul_add, mul_sub, mul_smul_comm, mul_smul_comm,
    two_smul_eee R he x]
  module

/-- For an idempotent $e$, `peirceProjOne R e` is an idempotent endomorphism. -/
theorem isIdempotentElem_peirceProjOne {e : J} (he : IsIdempotentElem e) :
    IsIdempotentElem (peirceProjOne R e) :=
  LinearMap.ext fun x ↦
    peirceProjOne_eq_self_of_mem_peirceOne R (peirceProjOne_mem_peirceOne R he x)

/-- For an idempotent $e$, `peirceProjHalf R e` is an idempotent endomorphism. -/
theorem isIdempotentElem_peirceProjHalf {e : J} (he : IsIdempotentElem e) :
    IsIdempotentElem (peirceProjHalf R e) :=
  LinearMap.ext fun x ↦
    peirceProjHalf_eq_self_of_mem_peirceHalf R (peirceProjHalf_mem_peirceHalf R he x)

/-- For an idempotent $e$, `peirceProjZero R e` is an idempotent endomorphism. -/
theorem isIdempotentElem_peirceProjZero {e : J} (he : IsIdempotentElem e) :
    IsIdempotentElem (peirceProjZero R e) :=
  LinearMap.ext fun x ↦
    peirceProjZero_eq_self_of_mem_peirceZero R (peirceProjZero_mem_peirceZero R he x)

/-- Orthogonality $P_1(e) P_{1/2}(e) = 0$. -/
theorem peirceProjOne_mul_peirceProjHalf {e : J} (he : IsIdempotentElem e) :
    peirceProjOne R e * peirceProjHalf R e = 0 :=
  LinearMap.ext fun x ↦
    peirceProjOne_eq_zero_of_mem_peirceHalf R (peirceProjHalf_mem_peirceHalf R he x)

/-- Orthogonality $P_{1/2}(e) P_1(e) = 0$. -/
theorem peirceProjHalf_mul_peirceProjOne {e : J} (he : IsIdempotentElem e) :
    peirceProjHalf R e * peirceProjOne R e = 0 :=
  LinearMap.ext fun x ↦
    peirceProjHalf_eq_zero_of_mem_peirceOne R (peirceProjOne_mem_peirceOne R he x)

/-- Orthogonality $P_1(e) P_0(e) = 0$. -/
theorem peirceProjOne_mul_peirceProjZero {e : J} (he : IsIdempotentElem e) :
    peirceProjOne R e * peirceProjZero R e = 0 :=
  LinearMap.ext fun x ↦
    peirceProjOne_eq_zero_of_mem_peirceZero R (peirceProjZero_mem_peirceZero R he x)

/-- Orthogonality $P_0(e) P_1(e) = 0$. -/
theorem peirceProjZero_mul_peirceProjOne {e : J} (he : IsIdempotentElem e) :
    peirceProjZero R e * peirceProjOne R e = 0 :=
  LinearMap.ext fun x ↦
    peirceProjZero_eq_zero_of_mem_peirceOne R (peirceProjOne_mem_peirceOne R he x)

/-- Orthogonality $P_{1/2}(e) P_0(e) = 0$. -/
theorem peirceProjHalf_mul_peirceProjZero {e : J} (he : IsIdempotentElem e) :
    peirceProjHalf R e * peirceProjZero R e = 0 :=
  LinearMap.ext fun x ↦
    peirceProjHalf_eq_zero_of_mem_peirceZero R (peirceProjZero_mem_peirceZero R he x)

/-- Orthogonality $P_0(e) P_{1/2}(e) = 0$. -/
theorem peirceProjZero_mul_peirceProjHalf {e : J} (he : IsIdempotentElem e) :
    peirceProjZero R e * peirceProjHalf R e = 0 :=
  LinearMap.ext fun x ↦
    peirceProjZero_eq_zero_of_mem_peirceHalf R (peirceProjHalf_mem_peirceHalf R he x)

/-- The image of $P_1(e)$ is the Peirce $1$-submodule $J_1(e)$. -/
theorem range_peirceProjOne {e : J} (he : IsIdempotentElem e) :
    LinearMap.range (peirceProjOne R e) = peirceOne R e :=
  Submodule.ext fun x ↦ ⟨by rintro ⟨y, rfl⟩; exact peirceProjOne_mem_peirceOne R he y,
    fun hx ↦ ⟨x, peirceProjOne_eq_self_of_mem_peirceOne R hx⟩⟩

/-- The image of $P_{1/2}(e)$ is the Peirce $1/2$-submodule $J_{1/2}(e)$. -/
theorem range_peirceProjHalf {e : J} (he : IsIdempotentElem e) :
    LinearMap.range (peirceProjHalf R e) = peirceHalf R e :=
  Submodule.ext fun x ↦ ⟨by rintro ⟨y, rfl⟩; exact peirceProjHalf_mem_peirceHalf R he y,
    fun hx ↦ ⟨x, peirceProjHalf_eq_self_of_mem_peirceHalf R hx⟩⟩

/-- The image of $P_0(e)$ is the Peirce $0$-submodule $J_0(e)$. -/
theorem range_peirceProjZero {e : J} (he : IsIdempotentElem e) :
    LinearMap.range (peirceProjZero R e) = peirceZero R e :=
  Submodule.ext fun x ↦ ⟨by rintro ⟨y, rfl⟩; exact peirceProjZero_mem_peirceZero R he y,
    fun hx ↦ ⟨x, peirceProjZero_eq_self_of_mem_peirceZero R hx⟩⟩

/-- Internal direct-sum spanning $J_1(e) \sqcup J_{1/2}(e) \sqcup J_0(e) = \top$ for an idempotent
$e = e \circ e$. -/
theorem peirceOne_sup_peirceHalf_sup_peirceZero {e : J} (he : IsIdempotentElem e) :
    peirceOne R e ⊔ peirceHalf R e ⊔ peirceZero R e = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero R e x]
  exact Submodule.add_mem_sup
    (Submodule.add_mem_sup (peirceProjOne_mem_peirceOne R he x)
      (peirceProjHalf_mem_peirceHalf R he x))
    (peirceProjZero_mem_peirceZero R he x)

private lemma peirce_mul_aux {e : J} (he : IsIdempotentElem e) (w u : J) :
    e * w * u = e * (w * u) + (2 : R) • (e * w * (e * u)) - (2 : R) • (e * (w * (e * u))) := by
  have h := mul_mul_mul_apply R e e w u
  rw [he.eq] at h
  linear_combination (norm := module) h

/-- Peirce multiplication rule $J_1(e) \circ J_1(e) \subseteq J_1(e)$. -/
theorem mul_mem_peirceOne {e x y : J} (he : IsIdempotentElem e)
    (hx : x ∈ peirceOne R e) (hy : y ∈ peirceOne R e) :
    x * y ∈ peirceOne R e := by
  have h := peirce_mul_aux R he x y
  rw [(mem_peirceOne_iff R).mp hx, (mem_peirceOne_iff R).mp hy] at h
  rw [mem_peirceOne_iff]
  linear_combination (norm := module) h

/-- Peirce multiplication rule $J_0(e) \circ J_0(e) \subseteq J_0(e)$. -/
theorem mul_mem_peirceZero {e x y : J} (he : IsIdempotentElem e)
    (hx : x ∈ peirceZero R e) (hy : y ∈ peirceZero R e) :
    x * y ∈ peirceZero R e := by
  have h := peirce_mul_aux R he x y
  rw [(mem_peirceZero_iff R).mp hx, (mem_peirceZero_iff R).mp hy, zero_mul, mul_zero,
    mul_zero, mul_zero, smul_zero, add_zero, sub_zero] at h
  exact (mem_peirceZero_iff R).mpr h.symm

/-- Peirce orthogonality $J_1(e) \circ J_0(e) = \{0\}$. -/
theorem mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero {e x y : J} (he : IsIdempotentElem e)
    (hx : x ∈ peirceOne R e) (hy : y ∈ peirceZero R e) :
    x * y = 0 := by
  have h₁ := peirce_mul_aux R he x y
  rw [(mem_peirceOne_iff R).mp hx, (mem_peirceZero_iff R).mp hy, mul_zero, mul_zero,
    smul_zero, add_zero, sub_zero] at h₁
  have h₂ := peirce_mul_aux R he y x
  rw [(mem_peirceZero_iff R).mp hy, (mem_peirceOne_iff R).mp hx, zero_mul, mul_comm y x] at h₂
  linear_combination (norm := module) h₁ + h₂

/-- Peirce multiplication rule $J_{1/2}(e) \circ J_1(e) \subseteq J_{1/2}(e)$. -/
theorem mul_mem_peirceHalf_of_mem_peirceOne {e x y : J} (he : IsIdempotentElem e)
    (hx : x ∈ peirceHalf R e) (hy : y ∈ peirceOne R e) :
    x * y ∈ peirceHalf R e := by
  have h := peirce_mul_aux R he x y
  rw [(mem_peirceHalf_iff R).mp hx, (mem_peirceOne_iff R).mp hy, mul_comm (⅟(2 : R) • x),
    mul_smul_comm, mul_comm y x, smul_smul, mul_invOf_self, one_smul] at h
  rw [mem_peirceHalf_iff]
  have hsub : x * y - ⅟(2 : R) • (x * y) = ⅟(2 : R) • (x * y) := by
    calc
      x * y - ⅟(2 : R) • (x * y) = (1 - ⅟(2 : R)) • (x * y) := by rw [sub_smul, one_smul]
      _ = ⅟(2 : R) • (x * y) := by rw [← invOf_two_add_self R, add_sub_cancel_right]
  linear_combination (norm := module) h + hsub

/-- Peirce multiplication rule $J_{1/2}(e) \circ J_0(e) \subseteq J_{1/2}(e)$. -/
theorem mul_mem_peirceHalf_of_mem_peirceZero {e x y : J} (he : IsIdempotentElem e)
    (hx : x ∈ peirceHalf R e) (hy : y ∈ peirceZero R e) :
    x * y ∈ peirceHalf R e := by
  have h := peirce_mul_aux R he x y
  rw [(mem_peirceHalf_iff R).mp hx, (mem_peirceZero_iff R).mp hy, mul_zero, mul_zero, mul_zero,
    smul_zero, add_zero, sub_zero, mul_comm (⅟(2 : R) • x), mul_smul_comm, mul_comm y x] at h
  exact (mem_peirceHalf_iff R).mpr h.symm

/-- Peirce multiplication rule $J_{1/2}(e) \circ J_{1/2}(e) \subseteq J_1(e) \oplus J_0(e)$. -/
theorem mul_mem_peirceOne_sup_peirceZero_of_mem_peirceHalf {e y z : J} (he : IsIdempotentElem e)
    (hy : y ∈ peirceHalf R e) (hz : z ∈ peirceHalf R e) :
    y * z ∈ peirceOne R e ⊔ peirceZero R e := by
  have hy' := (mem_peirceHalf_iff R).mp hy
  have hz' := (mem_peirceHalf_iff R).mp hz
  have hcyc := DFunLike.congr_fun (lie_mulLeft_add_cyclic R y e z) e
  simp only [LinearMap.add_apply, Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
    LinearMap.mulLeft_apply, LinearMap.zero_apply] at hcyc
  have ha : ∀ a b : J, e * a = ⅟(2 : R) • a → e * b = ⅟(2 : R) • b →
      a * (e * b * e) - e * b * (a * e) = 0 := by
    intro a b ha' hb'
    have h1 : a * (e * b * e) = (⅟(2 : R) * ⅟(2 : R)) • (a * b) := by
      rw [mul_comm (e * b) e, hb', mul_smul_comm, hb', mul_smul_comm, mul_smul_comm, smul_smul]
    have h2 : e * b * (a * e) = (⅟(2 : R) * ⅟(2 : R)) • (a * b) := by
      rw [hb', mul_comm a e, ha', mul_smul_comm, mul_comm (⅟(2 : R) • b), mul_smul_comm, smul_smul]
    rw [h1, h2, sub_self]
  have t₁ : y * (e * z * e) - e * z * (y * e) = 0 := ha y z hy' hz'
  have t₃ : z * (y * e * e) - y * e * (z * e) = 0 := by
    rw [mul_comm y e]; exact ha z y hz' hy'
  rw [t₁, t₃, zero_add, add_zero, he.eq, mul_comm z y, mul_comm (y * z) e] at hcyc
  have hp : peirceProjHalf R e (y * z) = 0 := by
    have h0 : e * (y * z) - e * (e * (y * z)) = 0 := by linear_combination (norm := abel) -hcyc
    rw [peirceProjHalf_apply, h0, smul_zero]
  have hdecomp := eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero R e (y * z)
  rw [hp, add_zero] at hdecomp
  rw [hdecomp]
  exact Submodule.add_mem_sup (peirceProjOne_mem_peirceOne R he (y * z))
    (peirceProjZero_mem_peirceZero R he (y * z))

end PeirceDecomposition

end CommJordan
