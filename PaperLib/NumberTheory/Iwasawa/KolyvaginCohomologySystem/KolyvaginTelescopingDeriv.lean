module

public import PaperLib.NumberTheory.Iwasawa.KolyvaginCohomologySystem.EulerSystemNorms
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.FiveTerm
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Transgression

/-!
# Kolyvagin Derivative Operators, Telescoping Identities, and Transgression Descent

Foundational algebraic and cohomological infrastructure for Kolyvagin's derivative construction over
cyclic abelian prime towers in continuous Galois cohomology:

1. **Cyclic norm and Kolyvagin derivative operators (`cyclicNormAlg`, `kolyvaginDerivAlg`,
   `cyclicNormOp`, `kolyvaginDerivOp`)**: Definitions in `MonoidAlgebra ℤ G` and as additive
   endomorphisms on any `AddCommGroup A` with `DistribMulAction G A`, satisfying the exact
   telescoping identities `(σ - 1) D_σ = d - N_σ` and `σ • D_σ(x) - D_σ(x) = d • x - N_σ(x)`,
   commutativity, and equivariance under `G`-equivariant additive homomorphisms and `smulH1`.
2. **Product Kolyvagin derivative operators (`kolyvaginProdDerivOp`)**: Commuting finite products
   `D_S = ∏_{q ∈ S} D_q`, functorial under empty sets, singletons, insertions, disjoint unions,
   `G`-equivariant additive maps, and satisfying the product telescoping identity.
3. **Cyclic abelian prime towers and Galois invariance (`CyclicAbelianPrimeTower`,
   `kolyvaginDeriv_mem_H1ConjInvariants`)**: Abelian prime towers equipped with cyclic step
   generators whose powers form coset transversals, yielding `Res ∘ Cor = N_q` and Rubin's
   inductive Galois-invariance theorem `D_S c_S ∈ H¹(U(S), T)^G` for `M`-torsion Euler systems
   when `M ∣ deg q` and `P_q(1)` annihilates `T`.
4. **Transgression descent (`exists_descent_of_transgression_eq_zero`, `descentEquiv`,
   `kolyvaginClass`)**: Descent of Galois-invariant classes via the five-term exact sequence
   `H¹(G ⧸ N, T^N) → H¹(G, T) → H¹(N, T)^G → H²(G ⧸ N, T^N)`, canonical isomorphism when
   `H¹(G ⧸ N, T^N)` and `H²(G ⧸ N, T^N)` vanish (in particular when `T^N = 0`), and the canonical
   Kolyvagin derivative class `κ_{S, M} ∈ H¹(G, T)`.
5. **Non-vacuity and sharpness witnesses**: Concrete two-prime modulo-`9` (`3^2`) witnesses
   verifying telescoping, Galois invariance, explicit descent, and vanishing-`H⁰` canonical
   descent, together with a negative sharpness witness showing failure of Galois invariance when
   `M ∤ deg q`.

All proofs use standard Lean axioms only.
-/

public section

namespace PaperLib.KolyvaginCohomologySystem

open TauCeti.ContCohomology
open scoped Polynomial

/-! ### Section 1: Cyclic Norm and Kolyvagin Derivative Operators -/

section GroupRingOperators

variable {G : Type*} [Monoid G]

/-- The cyclic norm element `N_σ = ∑_{i=0}^{d-1} σ^i` in `MonoidAlgebra ℤ G`. -/
noncomputable def cyclicNormAlg (σ : G) (d : ℕ) : MonoidAlgebra ℤ G :=
  ∑ i ∈ Finset.range d, MonoidAlgebra.single (σ ^ i) (1 : ℤ)

/-- The Kolyvagin derivative element `D_σ = ∑_{i=0}^{d-1} i · σ^i` in `MonoidAlgebra ℤ G`. -/
noncomputable def kolyvaginDerivAlg (σ : G) (d : ℕ) : MonoidAlgebra ℤ G :=
  ∑ i ∈ Finset.range d, MonoidAlgebra.single (σ ^ i) (i : ℤ)

/-- Defining equation of `cyclicNormAlg`. -/
theorem cyclicNormAlg_def (σ : G) (d : ℕ) :
    cyclicNormAlg σ d = ∑ i ∈ Finset.range d, MonoidAlgebra.single (σ ^ i) (1 : ℤ) := by
  rw [cyclicNormAlg]

/-- Defining equation of `kolyvaginDerivAlg`. -/
theorem kolyvaginDerivAlg_def (σ : G) (d : ℕ) :
    kolyvaginDerivAlg σ d = ∑ i ∈ Finset.range d, MonoidAlgebra.single (σ ^ i) (i : ℤ) := by
  rw [kolyvaginDerivAlg]

/-- The degree-zero cyclic norm element vanishes. -/
@[simp] theorem cyclicNormAlg_zero (σ : G) : cyclicNormAlg σ 0 = 0 := by simp [cyclicNormAlg_def]

/-- The degree-zero Kolyvagin derivative element vanishes. -/
@[simp] theorem kolyvaginDerivAlg_zero (σ : G) : kolyvaginDerivAlg σ 0 = 0 := by
  simp [kolyvaginDerivAlg_def]

/-- The degree-one Kolyvagin derivative element vanishes. -/
@[simp] theorem kolyvaginDerivAlg_one (σ : G) : kolyvaginDerivAlg σ 1 = 0 := by
  simp [kolyvaginDerivAlg_def]

/-- Since the `i = 0` term vanishes, `kolyvaginDerivAlg σ d` equals the sum over `1 ≤ i < d`. -/
theorem kolyvaginDerivAlg_eq_sum_Ico (σ : G) (d : ℕ) :
    kolyvaginDerivAlg σ d = ∑ i ∈ Finset.Ico 1 d, MonoidAlgebra.single (σ ^ i) (i : ℤ) := by
  cases d with
  | zero => simp [kolyvaginDerivAlg_def]
  | succ m =>
    rw [kolyvaginDerivAlg_def, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]; simp

/-- **Exact group-ring telescoping identity (left multiplication)**: if `σ ^ d = 1`, then
`(σ - 1) * D_σ = d - N_σ` in `MonoidAlgebra ℤ G`. -/
theorem mul_sub_one_kolyvaginDerivAlg (σ : G) (d : ℕ) (hσ : σ ^ d = 1) :
    (MonoidAlgebra.single σ (1 : ℤ) - MonoidAlgebra.single (1 : G) (1 : ℤ)) *
        kolyvaginDerivAlg σ d =
      MonoidAlgebra.single (1 : G) (d : ℤ) - cyclicNormAlg σ d := by
  cases d with
  | zero => simp [kolyvaginDerivAlg_def, cyclicNormAlg_def]
  | succ m =>
    rw [kolyvaginDerivAlg_def, cyclicNormAlg_def, sub_mul, Finset.mul_sum, Finset.mul_sum]
    have hL : (∑ i ∈ Finset.range (m + 1), MonoidAlgebra.single σ (1 : ℤ) *
        MonoidAlgebra.single (σ ^ i) (i : ℤ)) =
        (∑ i ∈ Finset.range m, MonoidAlgebra.single (σ ^ (i + 1)) (i : ℤ)) +
          MonoidAlgebra.single (1 : G) (m : ℤ) := by
      rw [Finset.sum_range_succ]; congr 1
      · exact Finset.sum_congr rfl fun i _ => by
          rw [MonoidAlgebra.single_mul_single, one_mul, ← pow_succ']
      · rw [MonoidAlgebra.single_mul_single, one_mul, ← pow_succ', hσ]
    have hR : (∑ i ∈ Finset.range (m + 1), MonoidAlgebra.single (1 : G) (1 : ℤ) *
        MonoidAlgebra.single (σ ^ i) (i : ℤ)) =
        ∑ i ∈ Finset.range m, MonoidAlgebra.single (σ ^ (i + 1)) ((i : ℤ) + 1) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, MonoidAlgebra.single_zero, mul_zero, add_zero]
      exact Finset.sum_congr rfl fun i _ => by
        rw [MonoidAlgebra.single_mul_single, one_mul, one_mul, Nat.cast_succ]
    have hdiff : (∑ i ∈ Finset.range m, MonoidAlgebra.single (σ ^ (i + 1)) (i : ℤ)) -
        (∑ i ∈ Finset.range m, MonoidAlgebra.single (σ ^ (i + 1)) ((i : ℤ) + 1)) =
        -(∑ i ∈ Finset.range m, MonoidAlgebra.single (σ ^ (i + 1)) (1 : ℤ)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← MonoidAlgebra.single_sub, ← MonoidAlgebra.single_neg]; congr 1; ring
    rw [hL, hR, Finset.sum_range_succ', pow_zero, Nat.cast_succ, MonoidAlgebra.single_add,
      add_sub_right_comm, hdiff]; abel

/-- **Exact group-ring telescoping identity (right multiplication)**: if `σ ^ d = 1`, then
`D_σ * (σ - 1) = d - N_σ` in `MonoidAlgebra ℤ G`. -/
theorem kolyvaginDerivAlg_mul_sub_one (σ : G) (d : ℕ) (hσ : σ ^ d = 1) :
    kolyvaginDerivAlg σ d *
        (MonoidAlgebra.single σ (1 : ℤ) - MonoidAlgebra.single (1 : G) (1 : ℤ)) =
      MonoidAlgebra.single (1 : G) (d : ℤ) - cyclicNormAlg σ d := by
  have hcomm : kolyvaginDerivAlg σ d *
      (MonoidAlgebra.single σ (1 : ℤ) - MonoidAlgebra.single (1 : G) (1 : ℤ)) =
      (MonoidAlgebra.single σ (1 : ℤ) - MonoidAlgebra.single (1 : G) (1 : ℤ)) *
        kolyvaginDerivAlg σ d := by
    rw [kolyvaginDerivAlg_def, mul_sub, sub_mul, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum,
      Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
    · rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        mul_one, one_mul, ← pow_succ, ← pow_succ']
    · rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        mul_one, one_mul, mul_one, one_mul]
  rw [hcomm]; exact mul_sub_one_kolyvaginDerivAlg σ d hσ

end GroupRingOperators

section AdditiveOperators

variable {G : Type*} [Monoid G]
variable {A : Type*} [AddCommGroup A] [DistribMulAction G A]

/-- The cyclic norm endomorphism `N_σ(x) = ∑_{i=0}^{d-1} σ^i • x` on a `G`-module `A`. -/
def cyclicNormOp (σ : G) (d : ℕ) : A →+ A where
  toFun x := ∑ i ∈ Finset.range d, (σ ^ i) • x
  map_zero' := by simp
  map_add' x y := by simp [smul_add, Finset.sum_add_distrib]

/-- The Kolyvagin derivative endomorphism `D_σ(x) = ∑_{i=0}^{d-1} i • (σ^i • x)` on a
`G`-module `A`. -/
def kolyvaginDerivOp (σ : G) (d : ℕ) : A →+ A where
  toFun x := ∑ i ∈ Finset.range d, i • ((σ ^ i) • x)
  map_zero' := by simp
  map_add' x y := by simp [smul_add, Finset.sum_add_distrib]

/-- Pointwise evaluation of `cyclicNormOp`. -/
@[simp] theorem cyclicNormOp_apply (σ : G) (d : ℕ) (x : A) :
    cyclicNormOp σ d x = ∑ i ∈ Finset.range d, (σ ^ i) • x := by rw [cyclicNormOp]; rfl

/-- Pointwise evaluation of `kolyvaginDerivOp`. -/
@[simp] theorem kolyvaginDerivOp_apply (σ : G) (d : ℕ) (x : A) :
    kolyvaginDerivOp σ d x = ∑ i ∈ Finset.range d, i • ((σ ^ i) • x) := by
  rw [kolyvaginDerivOp]; rfl

/-- The degree-zero cyclic norm operator vanishes. -/
@[simp] theorem cyclicNormOp_zero (σ : G) : cyclicNormOp (A := A) σ 0 = 0 := by ext x; simp

/-- The degree-zero Kolyvagin derivative operator vanishes. -/
@[simp] theorem kolyvaginDerivOp_zero (σ : G) : kolyvaginDerivOp (A := A) σ 0 = 0 := by
  ext x; simp

/-- The degree-one Kolyvagin derivative operator vanishes. -/
@[simp] theorem kolyvaginDerivOp_one (σ : G) : kolyvaginDerivOp (A := A) σ 1 = 0 := by
  ext x; simp

/-- Since the `i = 0` term vanishes, `kolyvaginDerivOp σ d x` equals the sum over `1 ≤ i < d`. -/
theorem kolyvaginDerivOp_eq_sum_Ico (σ : G) (d : ℕ) (x : A) :
    kolyvaginDerivOp σ d x = ∑ i ∈ Finset.Ico 1 d, i • ((σ ^ i) • x) := by
  cases d with
  | zero => simp
  | succ m =>
    rw [kolyvaginDerivOp_apply, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]; simp

/-- **Exact operator telescoping identity**: if `(σ ^ d) • x = x`, then
`σ • D_σ(x) - D_σ(x) = d • x - N_σ(x)`. -/
theorem smul_sub_kolyvaginDerivOp (σ : G) (d : ℕ) {x : A} (hσ : (σ ^ d) • x = x) :
    σ • kolyvaginDerivOp σ d x - kolyvaginDerivOp σ d x =
      d • x - cyclicNormOp σ d x := by
  cases d with
  | zero => simp
  | succ m =>
    rw [kolyvaginDerivOp_apply, cyclicNormOp_apply, Finset.smul_sum]
    have hL : (∑ i ∈ Finset.range (m + 1), σ • (i • ((σ ^ i) • x))) =
        (∑ i ∈ Finset.range m, i • ((σ ^ (i + 1)) • x)) + m • x := by
      rw [Finset.sum_range_succ]; congr 1
      · exact Finset.sum_congr rfl fun i _ => by rw [smul_comm σ i, ← mul_smul, ← pow_succ']
      · rw [smul_comm σ m, ← mul_smul, ← pow_succ', hσ]
    have hR : (∑ i ∈ Finset.range (m + 1), i • ((σ ^ i) • x)) =
        ∑ i ∈ Finset.range m, (i + 1) • ((σ ^ (i + 1)) • x) := by
      rw [Finset.sum_range_succ']; simp
    have hdiff : (∑ i ∈ Finset.range m, i • ((σ ^ (i + 1)) • x)) -
        (∑ i ∈ Finset.range m, (i + 1) • ((σ ^ (i + 1)) • x)) =
        -(∑ i ∈ Finset.range m, (σ ^ (i + 1)) • x) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [add_nsmul, one_nsmul]; abel
    rw [hL, hR, Finset.sum_range_succ', pow_zero, one_smul, add_nsmul, one_nsmul,
      add_sub_right_comm, hdiff]; abel

/-- Operator telescoping identity when `σ ^ d = 1` in `G`. -/
theorem smul_sub_kolyvaginDerivOp_of_pow_eq_one (σ : G) (d : ℕ) (hσ : σ ^ d = 1) (x : A) :
    σ • kolyvaginDerivOp σ d x - kolyvaginDerivOp σ d x =
      d • x - cyclicNormOp σ d x :=
  smul_sub_kolyvaginDerivOp σ d (by rw [hσ, one_smul])

private theorem pow_smul_comm_of_smul_comm {σ τ : G}
    (hcomm : ∀ y : A, τ • (σ • y) = σ • (τ • y)) :
    ∀ (k : ℕ) (y : A), τ • ((σ ^ k) • y) = (σ ^ k) • (τ • y) := fun k =>
  Nat.rec (fun _ => by simp)
    (fun _ ih y => by rw [pow_succ', mul_smul, hcomm, ih, ← mul_smul, ← pow_succ']) k

/-- If `τ` and `σ` commute on `A`, then `τ • ·` commutes with `cyclicNormOp σ d`. -/
theorem smul_cyclicNormOp_comm {σ τ : G} (d : ℕ)
    (hcomm : ∀ y : A, τ • (σ • y) = σ • (τ • y)) (x : A) :
    τ • cyclicNormOp σ d x = cyclicNormOp σ d (τ • x) := by
  rw [cyclicNormOp_apply, cyclicNormOp_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => pow_smul_comm_of_smul_comm hcomm i x

/-- If `τ` and `σ` commute on `A`, then `τ • ·` commutes with `kolyvaginDerivOp σ d`. -/
theorem smul_kolyvaginDerivOp_comm {σ τ : G} (d : ℕ)
    (hcomm : ∀ y : A, τ • (σ • y) = σ • (τ • y)) (x : A) :
    τ • kolyvaginDerivOp σ d x = kolyvaginDerivOp σ d (τ • x) := by
  rw [kolyvaginDerivOp_apply, kolyvaginDerivOp_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_comm τ i, pow_smul_comm_of_smul_comm hcomm i x]

/-- If `σ` and `τ` commute on `A`, then `cyclicNormOp σ d₁` and `cyclicNormOp τ d₂` commute. -/
theorem cyclicNormOp_comm {σ τ : G} (d₁ d₂ : ℕ)
    (hcomm : ∀ y : A, σ • (τ • y) = τ • (σ • y)) :
    (cyclicNormOp (A := A) σ d₁).comp (cyclicNormOp τ d₂) =
      (cyclicNormOp τ d₂).comp (cyclicNormOp σ d₁) := by
  ext x; simp only [AddMonoidHom.comp_apply, cyclicNormOp_apply,
    Finset.smul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    pow_smul_comm_of_smul_comm
      (fun y => (pow_smul_comm_of_smul_comm (fun z => (hcomm z).symm) i y).symm) j x

/-- If `σ` and `τ` commute on `A`, then `kolyvaginDerivOp σ d₁` and `kolyvaginDerivOp τ d₂`
commute. -/
theorem kolyvaginDerivOp_comm {σ τ : G} (d₁ d₂ : ℕ)
    (hcomm : ∀ y : A, σ • (τ • y) = τ • (σ • y)) :
    (kolyvaginDerivOp (A := A) σ d₁).comp (kolyvaginDerivOp τ d₂) =
      (kolyvaginDerivOp τ d₂).comp (kolyvaginDerivOp σ d₁) := by
  ext x; simp only [AddMonoidHom.comp_apply, kolyvaginDerivOp_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm (σ ^ i) j, smul_comm (τ ^ j) i, smul_comm i j, pow_smul_comm_of_smul_comm
    (fun y => (pow_smul_comm_of_smul_comm (fun z => (hcomm z).symm) i y).symm) j x]

/-- If `σ` and `τ` commute on `A`, then `kolyvaginDerivOp σ d₁` commutes with
`cyclicNormOp τ d₂`. -/
theorem kolyvaginDerivOp_cyclicNormOp_comm {σ τ : G} (d₁ d₂ : ℕ)
    (hcomm : ∀ y : A, σ • (τ • y) = τ • (σ • y)) :
    (kolyvaginDerivOp (A := A) σ d₁).comp (cyclicNormOp τ d₂) =
      (cyclicNormOp τ d₂).comp (kolyvaginDerivOp σ d₁) := by
  ext x; simp only [AddMonoidHom.comp_apply, kolyvaginDerivOp_apply, cyclicNormOp_apply,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm (τ ^ j) i, pow_smul_comm_of_smul_comm
    (fun y => (pow_smul_comm_of_smul_comm (fun z => (hcomm z).symm) i y).symm) j x]

private theorem map_pow_smul {B : Type*} [AddCommGroup B] [DistribMulAction G B]
    (f : A →+ B) {σ : G} (hf : ∀ y : A, f (σ • y) = σ • f y) :
    ∀ (k : ℕ) (y : A), f ((σ ^ k) • y) = (σ ^ k) • f y := fun k =>
  Nat.rec (fun _ => by simp)
    (fun _ ih y => by rw [pow_succ', mul_smul, hf, ih, ← mul_smul, ← pow_succ']) k

/-- Any additive homomorphism equivariant for `σ` commutes with `cyclicNormOp σ d`. -/
theorem map_cyclicNormOp {B : Type*} [AddCommGroup B] [DistribMulAction G B]
    (f : A →+ B) {σ : G} (hf : ∀ y : A, f (σ • y) = σ • f y) (d : ℕ) (x : A) :
    f (cyclicNormOp σ d x) = cyclicNormOp σ d (f x) := by
  rw [cyclicNormOp_apply, cyclicNormOp_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_pow_smul f hf i x

/-- Any additive homomorphism equivariant for `σ` commutes with `kolyvaginDerivOp σ d`. -/
theorem map_kolyvaginDerivOp {B : Type*} [AddCommGroup B] [DistribMulAction G B]
    (f : A →+ B) {σ : G} (hf : ∀ y : A, f (σ • y) = σ • f y) (d : ℕ) (x : A) :
    f (kolyvaginDerivOp σ d x) = kolyvaginDerivOp σ d (f x) := by
  rw [kolyvaginDerivOp_apply, kolyvaginDerivOp_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_nsmul, map_pow_smul f hf i x]

end AdditiveOperators

section CohomologySmulH1

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
variable {T : Type*} [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]
  [DistribMulAction G T] [ContinuousSMul G T]

/-- Scoped `DistribMulAction G (H¹(N, T))` extending the conjugation `MulAction` via additivity
of `explicitConj1`. -/
noncomputable scoped instance instDistribMulActionH1 (N : Subgroup G) [N.Normal] :
    DistribMulAction G (H1 N T) where
  smul_zero g := by rw [← explicitConj1_apply_eq_smul, map_zero]
  smul_add g x y := by
    rw [← explicitConj1_apply_eq_smul, ← explicitConj1_apply_eq_smul,
      ← explicitConj1_apply_eq_smul, map_add]

variable {O : Type*} [Ring O] [Module O T] [SMulCommClass G O T] [ContinuousConstSMul O T]

/-- `kolyvaginDerivOp` commutes with the coefficient-ring action `smulH1` on `H¹(N, T)`. -/
theorem kolyvaginDerivOp_smulH1 (N : Subgroup G) [N.Normal] (σ : G) (d : ℕ) (a : O) (x : H1 N T) :
    kolyvaginDerivOp σ d (smulH1 a x) = smulH1 a (kolyvaginDerivOp σ d x) :=
  (map_kolyvaginDerivOp (smulH1 (G := N) (M := T) a)
    (fun y => (smul_smulH1 N σ a y).symm) d x).symm

/-- `cyclicNormOp` commutes with the coefficient-ring action `smulH1` on `H¹(N, T)`. -/
theorem cyclicNormOp_smulH1 (N : Subgroup G) [N.Normal] (σ : G) (d : ℕ) (a : O) (x : H1 N T) :
    cyclicNormOp σ d (smulH1 a x) = smulH1 a (cyclicNormOp σ d x) :=
  (map_cyclicNormOp (smulH1 (G := N) (M := T) a)
    (fun y => (smul_smulH1 N σ a y).symm) d x).symm

end CohomologySmulH1

/-! ### Section 2: Product Kolyvagin Derivative Operators -/

section ProductOperators

variable {G : Type*} [Monoid G] {A : Type*} [AddCommGroup A] [DistribMulAction G A] {Q : Type*}

private def kolyvaginDerivEnd (gen : Q → G) (deg : Q → ℕ) (q : Q) : AddMonoid.End A :=
  kolyvaginDerivOp (A := A) (gen q) (deg q)
private theorem kolyvaginDerivEnd_commute (gen : Q → G) (deg : Q → ℕ)
    (hcomm : ∀ (q₁ q₂ : Q) (x : A), gen q₁ • (gen q₂ • x) = gen q₂ • (gen q₁ • x)) (q₁ q₂ : Q) :
    Commute (kolyvaginDerivEnd (A := A) gen deg q₁) (kolyvaginDerivEnd gen deg q₂) :=
  kolyvaginDerivOp_comm (A := A) (deg q₁) (deg q₂) (hcomm q₁ q₂)
private def kolyvaginProdDerivEnd (gen : Q → G) (deg : Q → ℕ)
    (hcomm : ∀ (q₁ q₂ : Q) (x : A), gen q₁ • (gen q₂ • x) = gen q₂ • (gen q₁ • x))
    (S : Finset Q) : AddMonoid.End A :=
  S.noncommProd (kolyvaginDerivEnd (A := A) gen deg)
    (fun q₁ _ q₂ _ _ => kolyvaginDerivEnd_commute gen deg hcomm q₁ q₂)

/-- Product Kolyvagin derivative operator `D_S = ∏_{q ∈ S} D_q` on a `G`-module `A` for a family
of pairwise commuting generators `gen : Q → G` and degrees `deg : Q → ℕ`. -/
def kolyvaginProdDerivOp (gen : Q → G) (deg : Q → ℕ)
    (hcomm : ∀ (q₁ q₂ : Q) (x : A), gen q₁ • (gen q₂ • x) = gen q₂ • (gen q₁ • x))
    (S : Finset Q) : A →+ A :=
  kolyvaginProdDerivEnd (A := A) gen deg hcomm S

/-- The empty product Kolyvagin derivative operator is the identity. -/
@[simp] theorem kolyvaginProdDerivOp_empty (gen : Q → G) (deg : Q → ℕ)
    (hcomm : ∀ (q₁ q₂ : Q) (x : A), gen q₁ • (gen q₂ • x) = gen q₂ • (gen q₁ • x)) :
    kolyvaginProdDerivOp (A := A) gen deg hcomm ∅ = AddMonoidHom.id A := by
  rw [kolyvaginProdDerivOp, kolyvaginProdDerivEnd]
  exact Finset.noncommProd_empty (β := AddMonoid.End A) _ _

/-- A singleton product Kolyvagin derivative operator is `kolyvaginDerivOp`. -/
@[simp] theorem kolyvaginProdDerivOp_singleton (gen : Q → G) (deg : Q → ℕ)
    (hcomm : ∀ (q₁ q₂ : Q) (x : A), gen q₁ • (gen q₂ • x) = gen q₂ • (gen q₁ • x)) (q : Q) :
    kolyvaginProdDerivOp (A := A) gen deg hcomm {q} = kolyvaginDerivOp (gen q) (deg q) := by
  rw [kolyvaginProdDerivOp, kolyvaginProdDerivEnd]
  exact Finset.noncommProd_singleton (β := AddMonoid.End A) q _

/-- Inserting `q ∉ S` composes `kolyvaginDerivOp (gen q) (deg q)` on the left. -/
theorem kolyvaginProdDerivOp_insert [DecidableEq Q] (gen : Q → G) (deg : Q → ℕ)
    (hcomm : ∀ (q₁ q₂ : Q) (x : A), gen q₁ • (gen q₂ • x) = gen q₂ • (gen q₁ • x))
    (S : Finset Q) {q : Q} (hq : q ∉ S) :
    kolyvaginProdDerivOp (A := A) gen deg hcomm (insert q S) =
      (kolyvaginDerivOp (gen q) (deg q)).comp (kolyvaginProdDerivOp gen deg hcomm S) := by
  rw [kolyvaginProdDerivOp, kolyvaginProdDerivEnd, kolyvaginProdDerivOp, kolyvaginProdDerivEnd]
  exact Finset.noncommProd_insert_of_notMem (β := AddMonoid.End A) S q _ _ hq

/-- Inserting `q ∉ S` also composes `kolyvaginDerivOp (gen q) (deg q)` on the right. -/
theorem kolyvaginProdDerivOp_insert_right [DecidableEq Q] (gen : Q → G) (deg : Q → ℕ)
    (hcomm : ∀ (q₁ q₂ : Q) (x : A), gen q₁ • (gen q₂ • x) = gen q₂ • (gen q₁ • x))
    (S : Finset Q) {q : Q} (hq : q ∉ S) :
    kolyvaginProdDerivOp (A := A) gen deg hcomm (insert q S) =
      (kolyvaginProdDerivOp gen deg hcomm S).comp (kolyvaginDerivOp (gen q) (deg q)) := by
  rw [kolyvaginProdDerivOp_insert gen deg hcomm S hq]
  induction S using Finset.induction_on with
  | empty => simp
  | insert r S hr ih =>
    rw [kolyvaginProdDerivOp_insert gen deg hcomm S hr, ← AddMonoidHom.comp_assoc,
      kolyvaginDerivOp_comm (deg q) (deg r) (hcomm q r), AddMonoidHom.comp_assoc,
      ih (fun h => hq (Finset.mem_insert_of_mem h)), ← AddMonoidHom.comp_assoc]

/-- Disjoint union corresponds to composition of product Kolyvagin derivative operators. -/
theorem kolyvaginProdDerivOp_union [DecidableEq Q] (gen : Q → G) (deg : Q → ℕ)
    (hcomm : ∀ (q₁ q₂ : Q) (x : A), gen q₁ • (gen q₂ • x) = gen q₂ • (gen q₁ • x))
    (S₁ S₂ : Finset Q) (h : Disjoint S₁ S₂) :
    kolyvaginProdDerivOp (A := A) gen deg hcomm (S₁ ∪ S₂) =
      (kolyvaginProdDerivOp gen deg hcomm S₁).comp (kolyvaginProdDerivOp gen deg hcomm S₂) := by
  rw [kolyvaginProdDerivOp, kolyvaginProdDerivEnd, kolyvaginProdDerivOp, kolyvaginProdDerivEnd,
    kolyvaginProdDerivOp, kolyvaginProdDerivEnd]
  exact Finset.noncommProd_union_of_disjoint (β := AddMonoid.End A) h _ _

/-- If `τ` commutes with every `gen q` (`q ∈ S`) on `A`, then `τ • ·` commutes with `D_S`. -/
theorem kolyvaginProdDerivOp_smul_comm (gen : Q → G) (deg : Q → ℕ)
    (hcomm : ∀ (q₁ q₂ : Q) (x : A), gen q₁ • (gen q₂ • x) = gen q₂ • (gen q₁ • x))
    (S : Finset Q) (τ : G)
    (hτ : ∀ q ∈ S, ∀ y : A, τ • (gen q • y) = gen q • (τ • y)) (x : A) :
    τ • kolyvaginProdDerivOp gen deg hcomm S x =
      kolyvaginProdDerivOp gen deg hcomm S (τ • x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert q S hq ih =>
    rw [kolyvaginProdDerivOp_insert gen deg hcomm S hq, AddMonoidHom.comp_apply,
      AddMonoidHom.comp_apply, smul_kolyvaginDerivOp_comm (deg q)
        (hτ q (Finset.mem_insert_self q S)), ih (fun r hr => hτ r (Finset.mem_insert_of_mem hr))]

/-- If `τ` commutes with every `gen q` (`q ∈ S`) on `A`, then `D_S` commutes with
`cyclicNormOp τ d`. -/
theorem kolyvaginProdDerivOp_cyclicNormOp_comm (gen : Q → G) (deg : Q → ℕ)
    (hcomm : ∀ (q₁ q₂ : Q) (x : A), gen q₁ • (gen q₂ • x) = gen q₂ • (gen q₁ • x))
    (S : Finset Q) (τ : G) (d : ℕ)
    (hτ : ∀ q ∈ S, ∀ y : A, gen q • (τ • y) = τ • (gen q • y)) (x : A) :
    kolyvaginProdDerivOp gen deg hcomm S (cyclicNormOp τ d x) =
      cyclicNormOp τ d (kolyvaginProdDerivOp gen deg hcomm S x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert q S hq ih =>
    rw [kolyvaginProdDerivOp_insert gen deg hcomm S hq, AddMonoidHom.comp_apply,
      AddMonoidHom.comp_apply, ih (fun r hr => hτ r (Finset.mem_insert_of_mem hr)),
      ← AddMonoidHom.comp_apply,
      kolyvaginDerivOp_cyclicNormOp_comm (deg q) d (hτ q (Finset.mem_insert_self q S)),
      AddMonoidHom.comp_apply]

/-- Any additive homomorphism equivariant for `gen q` (`q ∈ S`) commutes with `D_S`. -/
theorem map_kolyvaginProdDerivOp {B : Type*} [AddCommGroup B] [DistribMulAction G B]
    (gen : Q → G) (deg : Q → ℕ)
    (hcommA : ∀ (q₁ q₂ : Q) (x : A), gen q₁ • (gen q₂ • x) = gen q₂ • (gen q₁ • x))
    (hcommB : ∀ (q₁ q₂ : Q) (y : B), gen q₁ • (gen q₂ • y) = gen q₂ • (gen q₁ • y))
    (f : A →+ B) (S : Finset Q)
    (hf : ∀ q ∈ S, ∀ y : A, f (gen q • y) = gen q • f y) (x : A) :
    f (kolyvaginProdDerivOp gen deg hcommA S x) =
      kolyvaginProdDerivOp gen deg hcommB S (f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert q S hq ih =>
    rw [kolyvaginProdDerivOp_insert gen deg hcommA S hq,
      kolyvaginProdDerivOp_insert gen deg hcommB S hq, AddMonoidHom.comp_apply,
      AddMonoidHom.comp_apply, map_kolyvaginDerivOp f (hf q (Finset.mem_insert_self q S)),
      ih (fun r hr => hf r (Finset.mem_insert_of_mem hr))]

/-- **Product telescoping identity**: for `q ∉ S`, if `(gen q ^ deg q) • x = x`, then
`gen q • D_{insert q S}(x) - D_{insert q S}(x) = deg q • D_S(x) - N_q(D_S(x))`. -/
theorem smul_sub_kolyvaginProdDerivOp_insert [DecidableEq Q] (gen : Q → G) (deg : Q → ℕ)
    (hcomm : ∀ (q₁ q₂ : Q) (x : A), gen q₁ • (gen q₂ • x) = gen q₂ • (gen q₁ • x))
    (S : Finset Q) {q : Q} (hq : q ∉ S) {x : A} (hpow : (gen q ^ deg q) • x = x) :
    gen q • kolyvaginProdDerivOp gen deg hcomm (insert q S) x -
        kolyvaginProdDerivOp gen deg hcomm (insert q S) x =
      deg q • kolyvaginProdDerivOp gen deg hcomm S x -
        cyclicNormOp (gen q) (deg q) (kolyvaginProdDerivOp gen deg hcomm S x) := by
  rw [kolyvaginProdDerivOp_insert gen deg hcomm S hq, AddMonoidHom.comp_apply]
  exact smul_sub_kolyvaginDerivOp (gen q) (deg q) (by
    rw [kolyvaginProdDerivOp_smul_comm gen deg hcomm S (gen q ^ deg q)
      (fun r _ y => (pow_smul_comm_of_smul_comm (fun z => (hcomm q r z).symm) (deg q) y).symm),
      hpow])

end ProductOperators

/-! ### Section 3: Cyclic Abelian Prime Towers and Galois Invariance -/

/-- A cyclic abelian prime tower extends `AbelianPrimeTower` with cyclic step generators
`gen : Q → G` of positive orders `deg : Q → ℕ` whose powers form complete coset transversals
of `subgroup S ⧸ subgroup (insert q S)` and which together with `subgroup S` generate `G`. -/
structure CyclicAbelianPrimeTower (G : Type*) [Group G] [TopologicalSpace G] (Q : Type*)
    [DecidableEq Q] extends AbelianPrimeTower G Q where
  /-- Cyclic step generator `σ_q ∈ G` attached to each prime `q`. -/
  gen : Q → G
  /-- Order `d_q > 0` of the cyclic quotient `subgroup S ⧸ subgroup (insert q S)`. -/
  deg : Q → ℕ
  /-- Every step degree is strictly positive. -/
  deg_pos : ∀ q, 0 < deg q
  /-- For `q ∉ S`, the generator `gen q` belongs to `subgroup S`. -/
  gen_mem_of_notMem : ∀ (S : Finset Q) (q : Q), q ∉ S → gen q ∈ subgroup S
  /-- The `deg q`-th power of `gen q` belongs to `subgroup S` for every finite prime set `S`. -/
  gen_pow_mem : ∀ (S : Finset Q) (q : Q), gen q ^ deg q ∈ subgroup S
  /-- For `q ∉ S`, the powers `gen q ^ i` (`0 ≤ i < deg q`) form a complete coset transversal of
  `subgroup S ⧸ subgroup (insert q S)`. -/
  transversal_bijective : ∀ (S : Finset Q) (q : Q) (hq : q ∉ S),
    Function.Bijective fun i : Fin (deg q) =>
      (QuotientGroup.mk ⟨gen q ^ (i : ℕ),
          Subgroup.pow_mem (subgroup S) (gen_mem_of_notMem S q hq) (i : ℕ)⟩ :
        subgroup S ⧸ toAbelianPrimeTower.relSubgroup (Finset.subset_insert q S))
  /-- For every finite prime set `S`, the generators `gen q` (`q ∈ S`) together with `subgroup S`
  generate the ambient group `G`. -/
  generated_by_gens : ∀ (S : Finset Q) (g : G),
    g ∈ Subgroup.closure (Set.range (fun q : S => gen q.1) ∪ (subgroup S : Set G))

namespace CyclicAbelianPrimeTower

section TowerInvariance

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {Q : Type*} [DecidableEq Q] (ctower : CyclicAbelianPrimeTower G Q)
variable {T : Type*} [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]
  [DistribMulAction G T] [ContinuousSMul G T]

/-- The product Kolyvagin derivative operator `D_R` acting on `H¹(ctower.subgroup S, T)`. -/
noncomputable def derivOp (S R : Finset Q) :
    H1 (ctower.subgroup S) T →+ H1 (ctower.subgroup S) T :=
  kolyvaginProdDerivOp ctower.gen ctower.deg
    (fun q₁ q₂ x => ctower.toAbelianPrimeTower.smul_comm_of_abelian S (ctower.gen q₁)
      (ctower.gen q₂) x) R

/-- Defining equation of `CyclicAbelianPrimeTower.derivOp`. -/
theorem derivOp_def (S R : Finset Q) :
    ctower.derivOp (T := T) S R =
      kolyvaginProdDerivOp ctower.gen ctower.deg
        (fun q₁ q₂ x => ctower.toAbelianPrimeTower.smul_comm_of_abelian S (ctower.gen q₁)
          (ctower.gen q₂) x) R := by rw [derivOp]

/-- The empty derivative operator in a cyclic abelian prime tower is the identity. -/
@[simp] theorem derivOp_empty (S : Finset Q) :
    ctower.derivOp (T := T) S ∅ = AddMonoidHom.id _ := by
  rw [derivOp_def, kolyvaginProdDerivOp_empty]

/-- **Cyclic trace formula**: for `q ∉ S`, `Res ∘ Cor = N_q` on `H¹(subgroup (insert q S), T)`. -/
theorem towerRes_comp_towerCor_insert_eq_cyclicNormOp (S : Finset Q) (q : Q) (hq : q ∉ S)
    (x : H1 (ctower.subgroup (insert q S)) T) :
    ctower.toAbelianPrimeTower.towerRes (Finset.subset_insert q S)
        (ctower.toAbelianPrimeTower.towerCor (Finset.subset_insert q S) x) =
      cyclicNormOp (ctower.gen q) (ctower.deg q) x := by
  let hsub := Finset.subset_insert q S
  let e := Equiv.ofBijective _ (ctower.transversal_bijective S q hq)
  let t : ctower.subgroup S ⧸ ctower.toAbelianPrimeTower.relSubgroup hsub → ctower.subgroup S :=
    fun u => ⟨ctower.gen q ^ (e.symm u : ℕ),
      Subgroup.pow_mem (ctower.subgroup S) (ctower.gen_mem_of_notMem S q hq) (e.symm u : ℕ)⟩
  let _ : Fintype (ctower.subgroup S ⧸ ctower.toAbelianPrimeTower.relSubgroup hsub) :=
    Subgroup.fintypeQuotientOfFiniteIndex
  rw [ctower.toAbelianPrimeTower.towerRes_comp_towerCor_eq_sum hsub t
    (fun u => e.apply_symm_apply u) x, cyclicNormOp_apply]
  exact (Fintype.sum_equiv e.symm _ (fun i : Fin (ctower.deg q) => (ctower.gen q ^ (i : ℕ)) • x)
    (fun _ => rfl)).trans (Fin.sum_univ_eq_sum_range (fun i => (ctower.gen q ^ i) • x) _)

/-- A class in `H¹(subgroup S, T)` fixed by every `gen q` (`q ∈ S`) is `G`-invariant. -/
theorem mem_H1ConjInvariants_of_gen_smul_eq (S : Finset Q)
    {x : H1 (ctower.subgroup S) T}
    (hfix : ∀ q ∈ S, ctower.gen q • x = x) :
    x ∈ H1ConjInvariants G T (ctower.subgroup S) := by
  rw [mem_H1ConjInvariants_iff]; intro g; change g • x = x
  have hle : Subgroup.closure
      (Set.range (fun q : S => ctower.gen q.1) ∪ (ctower.subgroup S : Set G)) ≤
      MulAction.stabilizer G x :=
    (Subgroup.closure_le _).mpr (by
      rintro h (⟨⟨q, hq⟩, rfl⟩ | hh)
      · exact hfix q hq
      · exact smul_eq_self_of_mem (ctower.subgroup S) ⟨h, hh⟩ x)
  exact hle (ctower.generated_by_gens S g)

/-- Restriction `towerRes` commutes with `derivOp`. -/
theorem towerRes_derivOp {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂) (R : Finset Q)
    (x : H1 (ctower.subgroup S₁) T) :
    ctower.toAbelianPrimeTower.towerRes h (ctower.derivOp S₁ R x) =
      ctower.derivOp S₂ R (ctower.toAbelianPrimeTower.towerRes h x) :=
  map_kolyvaginProdDerivOp ctower.gen ctower.deg _ _ (ctower.toAbelianPrimeTower.towerRes h) R
    (fun q _ y => ctower.toAbelianPrimeTower.towerRes_smul_conj h (ctower.gen q) y) x

section GaloisInvariance

variable {O : Type*} [CommRing O] [Module O T] [SMulCommClass G O T] [ContinuousConstSMul O T]

omit [IsTopologicalGroup G] in
private theorem smulH1_eq_zero_of_forall_smul_eq_zero {H : Subgroup G} {a : O}
    (ha : ∀ t : T, a • t = 0) (x : H1 H T) : smulH1 a x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [smulH1_mk, show cocyclesMap1 H T H T (ContinuousMonoidHom.id H)
      (DistribSMul.toAddMonoidHom T a)
      (continuous_const_smul a : Continuous (DistribSMul.toAddMonoidHom T a))
      (fun h m => (smul_comm h a m).symm) c = 0 from
      Subtype.ext (funext fun h => (cocyclesMap1_apply H T H T _ _ _ _ c h).trans (ha _)),
      QuotientAddGroup.mk_zero]

private theorem derivOp_evalPolyConj (S R : Finset Q) (P : O[X]) (g : G)
    (x : H1 (ctower.subgroup S) T) :
    ctower.derivOp S R (evalPolyConj (ctower.subgroup S) P g x) =
      evalPolyConj (ctower.subgroup S) P g (ctower.derivOp S R x) := by
  rw [derivOp_def]
  exact (map_kolyvaginProdDerivOp ctower.gen ctower.deg _ _
    (evalPolyConj (ctower.subgroup S) P g) R (fun q _ y => by
      rw [evalPolyConj_apply, evalPolyConj_apply, Polynomial.sum, Polynomial.sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => by
        rw [smul_smulH1, ctower.toAbelianPrimeTower.smul_comm_of_abelian S]) x).symm

private theorem derivOp_cyclicNormOp_classAt_eq_zero
    {frob : Q → G} {eulerPoly : Q → O[X]}
    (c : EulerCohomologyFamily O T ctower.toAbelianPrimeTower frob eulerPoly)
    {S S' : Finset Q} {q : Q} (hq' : q ∉ S') (hEq : insert q S' = S)
    (hIH : ctower.derivOp S' S' (c.classAt S') ∈ H1ConjInvariants G T (ctower.subgroup S'))
    (hpolyq : ∀ t : T, (eulerPoly q).eval 1 • t = 0) :
    ctower.derivOp S S' (cyclicNormOp (ctower.gen q) (ctower.deg q) (c.classAt S)) = 0 := by
  subst hEq
  rw [← ctower.towerRes_comp_towerCor_insert_eq_cyclicNormOp S' q hq',
    c.norm_rel S' q hq', ← ctower.towerRes_derivOp (Finset.subset_insert q S') S',
    eulerFactorOp_apply, ctower.derivOp_evalPolyConj S' S' (eulerPoly q) (frob q)⁻¹]
  have hfrob : frob q • ctower.derivOp S' S' (c.classAt S') =
      ctower.derivOp S' S' (c.classAt S') :=
    (mem_H1ConjInvariants_iff (G := G) (M := T) (N := ctower.subgroup S')).mp hIH (frob q)
  rw [← eulerFactorOp_apply, eulerFactorOp_of_invariant _ _ _ hfrob,
    smulH1_eq_zero_of_forall_smul_eq_zero hpolyq, map_zero]

/-- **Main Galois-invariance theorem for Kolyvagin derivatives** (Rubin Ch. IV, Lemma 4.4.2):
for an `M`-torsion coefficient module `T` and a finite prime set `S` such that `M ∣ deg q` and
`P_q(1)` annihilates `T` for every `q ∈ S`, the Kolyvagin derivative `D_S(c_S)` lies in the
`G`-invariants `H¹(U(S), T)^G`. -/
theorem kolyvaginDeriv_mem_H1ConjInvariants
    {frob : Q → G} {eulerPoly : Q → O[X]}
    (c : EulerCohomologyFamily O T ctower.toAbelianPrimeTower frob eulerPoly)
    (M : ℕ) (hM : ∀ t : T, M • t = 0) (S : Finset Q)
    (hdeg : ∀ q ∈ S, M ∣ ctower.deg q)
    (hpoly : ∀ q ∈ S, ∀ t : T, (eulerPoly q).eval 1 • t = 0) :
    ctower.derivOp S S (c.classAt S) ∈ H1ConjInvariants G T (ctower.subgroup S) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    apply ctower.mem_H1ConjInvariants_of_gen_smul_eq S; intro q hq
    let S' := S.erase q
    have hq' : q ∉ S' := Finset.notMem_erase q S
    have hEq : insert q S' = S := Finset.insert_erase hq
    have hIH := ih S' (Finset.erase_ssubset hq) (fun r hr => hdeg r (Finset.mem_of_mem_erase hr))
      (fun r hr => hpoly r (Finset.mem_of_mem_erase hr))
    have hpow := smul_eq_self_of_mem (ctower.subgroup S) ⟨_, ctower.gen_pow_mem S q⟩ (c.classAt S)
    have htel : ctower.gen q • ctower.derivOp S S (c.classAt S) - ctower.derivOp S S (c.classAt S) =
        ctower.deg q • ctower.derivOp S S' (c.classAt S) -
          cyclicNormOp (ctower.gen q) (ctower.deg q) (ctower.derivOp S S' (c.classAt S)) := by
      simpa only [hEq, derivOp_def] using
        smul_sub_kolyvaginProdDerivOp_insert (A := H1 (ctower.subgroup S) T) ctower.gen ctower.deg
          (fun _ _ y => ctower.toAbelianPrimeTower.smul_comm_of_abelian S _ _ y) S' hq' hpow
    have hterm1 : ctower.deg q • ctower.derivOp S S' (c.classAt S) = 0 := by
      obtain ⟨k, hk⟩ := hdeg q hq; rw [hk, mul_comm, mul_nsmul, nsmul_H1_eq_zero hM]
    have hterm2 :
        cyclicNormOp (ctower.gen q) (ctower.deg q) (ctower.derivOp S S' (c.classAt S)) = 0 := by
      rw [derivOp_def, ← kolyvaginProdDerivOp_cyclicNormOp_comm ctower.gen ctower.deg
        (fun _ _ y => ctower.toAbelianPrimeTower.smul_comm_of_abelian S _ _ y) S' (ctower.gen q)
        (ctower.deg q) (fun _ _ y => ctower.toAbelianPrimeTower.smul_comm_of_abelian S _ _ y),
        ← derivOp_def]
      exact ctower.derivOp_cyclicNormOp_classAt_eq_zero c hq' hEq hIH (hpoly q hq)
    rw [hterm1, hterm2, sub_self] at htel; exact sub_eq_zero.mp htel

/-- Variant of `kolyvaginDeriv_mem_H1ConjInvariants` stated directly via divisibility
`(M : O) ∣ (eulerPoly q).eval 1`. -/
theorem kolyvaginDeriv_mem_H1ConjInvariants_of_dvd
    {frob : Q → G} {eulerPoly : Q → O[X]}
    (c : EulerCohomologyFamily O T ctower.toAbelianPrimeTower frob eulerPoly)
    (M : ℕ) (hM : ∀ t : T, M • t = 0) (S : Finset Q)
    (hdeg : ∀ q ∈ S, M ∣ ctower.deg q)
    (hpoly : ∀ q ∈ S, (M : O) ∣ (eulerPoly q).eval 1) :
    ctower.derivOp S S (c.classAt S) ∈ H1ConjInvariants G T (ctower.subgroup S) :=
  ctower.kolyvaginDeriv_mem_H1ConjInvariants c M hM S hdeg fun q hq t => by
    obtain ⟨b, hb⟩ := hpoly q hq; rw [hb, mul_smul, Nat.cast_smul_eq_nsmul, hM]

end GaloisInvariance
end TowerInvariance
end CyclicAbelianPrimeTower

/-! ### Section 4: Transgression Descent and Canonical Kolyvagin Derivative Classes -/

section TransgressionDescent

variable {G : Type*} [Group G] [TopologicalSpace G]
variable {T : Type*} [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]
  [DistribMulAction G T]

/-- If `T ^ N = 0`, then `H¹(G ⧸ N, T ^ N)` is subsingleton. -/
theorem subsingleton_H1_quotient_of_subsingleton_fixedPoints (N : Subgroup G) [N.Normal]
    [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N T)]
    [Subsingleton (FixedPoints.addSubgroup N T)] :
    Subsingleton (H1 (G ⧸ N) (FixedPoints.addSubgroup N T)) :=
  subsingleton_H1_of_subsingleton_coefficients (G ⧸ N) (FixedPoints.addSubgroup N T)

/-- If `T ^ N = 0`, then `H²(G ⧸ N, T ^ N)` is subsingleton. -/
theorem subsingleton_H2_quotient_of_subsingleton_fixedPoints [IsTopologicalGroup G]
    (N : Subgroup G) [N.Normal]
    [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N T)]
    [Subsingleton (FixedPoints.addSubgroup N T)] :
    Subsingleton (H2 (G ⧸ N) (FixedPoints.addSubgroup N T)) :=
  subsingleton_H2_of_subsingleton_coefficients (G ⧸ N) (FixedPoints.addSubgroup N T)

variable [ContinuousSMul G T]

/-- Two classes in `H¹(G, T)` with identical restriction to `N` differ by an inflated class from
`H¹(G ⧸ N, T ^ N)`. -/
theorem sub_mem_range_explicitInfl1_of_explicitRes1_eq (N : Subgroup G) [N.Normal]
    [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N T)]
    {κ₁ κ₂ : H1 G T} (h : explicitRes1 G T N κ₁ = explicitRes1 G T N κ₂) :
    κ₁ - κ₂ ∈ (explicitInfl1 G T N).range := by
  rw [explicitInfRes_exact, AddMonoidHom.mem_ker, map_sub, h, sub_self]

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [DiscreteTopology T]

section DescentBySubgroup

variable (N : Subgroup G) [N.Normal] [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N T)]

/-- **Transgression descent**: if `y ∈ H¹(N, T)^G` has vanishing transgression in
`H²(G ⧸ N, T^N)`, then `y` is the restriction of a class `κ ∈ H¹(G, T)`, unique up to the image
of inflation `H¹(G ⧸ N, T^N) → H¹(G, T)`. -/
theorem exists_descent_of_transgression_eq_zero (hN : IsClosed (N : Set G))
    {y : H1 N T} (hy : y ∈ H1ConjInvariants G T N)
    (htg : transgression G T N hN ⟨y, hy⟩ = 0) :
    ∃ κ : H1 G T, explicitRes1 G T N κ = y ∧
      ∀ κ' : H1 G T, explicitRes1 G T N κ' = y → κ' - κ ∈ (explicitInfl1 G T N).range := by
  obtain ⟨κ, hκ⟩ := (fiveTerm_exact_H1N G T N hN ▸ htg :
    (⟨y, hy⟩ : H1ConjInvariants G T N) ∈ (explicitResConj1 G T N).range)
  have hres : explicitRes1 G T N κ = y := by rw [← coe_explicitResConj1 G T N κ, hκ]
  exact ⟨κ, hres, fun κ' hκ' =>
    sub_mem_range_explicitInfl1_of_explicitRes1_eq N (hκ'.trans hres.symm)⟩

/-- When `H¹(G ⧸ N, T^N)` and `H²(G ⧸ N, T^N)` are subsingleton, restriction
`explicitResConj1 : H¹(G, T) →+ H¹(N, T)^G` is bijective. -/
theorem explicitResConj1_bijective_of_subsingleton (hN : IsClosed (N : Set G))
    [Subsingleton (H1 (G ⧸ N) (FixedPoints.addSubgroup N T))]
    [Subsingleton (H2 (G ⧸ N) (FixedPoints.addSubgroup N T))] :
    Function.Bijective (explicitResConj1 G T N) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx => ?_, fun y => ?_⟩
  · have hmem : x ∈ (explicitInfl1 G T N).range := by rw [explicitInfResConj_exact]; exact hx
    obtain ⟨z, rfl⟩ := hmem; rw [Subsingleton.elim z 0, map_zero]
  · change y ∈ (explicitResConj1 G T N).range
    rw [fiveTerm_exact_H1N G T N hN]; exact Subsingleton.elim _ _

/-- Corollary: when `T ^ N = 0`, `explicitResConj1 : H¹(G, T) →+ H¹(N, T)^G` is bijective. -/
theorem explicitResConj1_bijective_of_subsingleton_fixedPoints (hN : IsClosed (N : Set G))
    [Subsingleton (FixedPoints.addSubgroup N T)] :
    Function.Bijective (explicitResConj1 G T N) :=
  explicitResConj1_bijective_of_subsingleton N hN

/-- The canonical descent isomorphism `H¹(G, T) ≃+ H¹(N, T)^G` when `H¹(G ⧸ N, T^N)` and
`H²(G ⧸ N, T^N)` are subsingleton. -/
noncomputable def descentEquiv (hN : IsClosed (N : Set G))
    [Subsingleton (H1 (G ⧸ N) (FixedPoints.addSubgroup N T))]
    [Subsingleton (H2 (G ⧸ N) (FixedPoints.addSubgroup N T))] :
    H1 G T ≃+ H1ConjInvariants G T N :=
  AddEquiv.ofBijective (explicitResConj1 G T N) (explicitResConj1_bijective_of_subsingleton N hN)

/-- Applying `descentEquiv` to `κ ∈ H¹(G, T)` yields `explicitResConj1 G T N κ`. -/
@[simp] theorem descentEquiv_apply (hN : IsClosed (N : Set G))
    [Subsingleton (H1 (G ⧸ N) (FixedPoints.addSubgroup N T))]
    [Subsingleton (H2 (G ⧸ N) (FixedPoints.addSubgroup N T))] (κ : H1 G T) :
    descentEquiv N hN κ = explicitResConj1 G T N κ := by rw [descentEquiv]; rfl

/-- Restricting the inverse of `descentEquiv` recovers the underlying invariant class. -/
@[simp] theorem explicitRes1_descentEquiv_symm (hN : IsClosed (N : Set G))
    [Subsingleton (H1 (G ⧸ N) (FixedPoints.addSubgroup N T))]
    [Subsingleton (H2 (G ⧸ N) (FixedPoints.addSubgroup N T))] (y : H1ConjInvariants G T N) :
    explicitRes1 G T N ((descentEquiv N hN).symm y) = y := by
  rw [← coe_explicitResConj1 G T N, ← descentEquiv_apply N hN, AddEquiv.apply_symm_apply]

end DescentBySubgroup

section KolyvaginClass

variable {O : Type*} [CommRing O] [Module O T] [SMulCommClass G O T] [ContinuousConstSMul O T]
variable {Q : Type*} [DecidableEq Q]

/-- The canonical **Kolyvagin derivative class** `κ_{S, M} ∈ H¹(G, T)` obtained by descending
the `G`-invariant derivative `D_S(c_S) ∈ H¹(U(S), T)^G` via `descentEquiv`. -/
noncomputable def kolyvaginClass (ctower : CyclicAbelianPrimeTower G Q)
    {frob : Q → G} {eulerPoly : Q → O[X]}
    (c : EulerCohomologyFamily O T ctower.toAbelianPrimeTower frob eulerPoly)
    (M : ℕ) (hM : ∀ t : T, M • t = 0) (S : Finset Q) (hdeg : ∀ q ∈ S, M ∣ ctower.deg q)
    (hpoly : ∀ q ∈ S, ∀ t : T, (eulerPoly q).eval 1 • t = 0)
    [ContinuousSMul (G ⧸ ctower.subgroup S) (FixedPoints.addSubgroup (ctower.subgroup S) T)]
    [Subsingleton (H1 (G ⧸ ctower.subgroup S) (FixedPoints.addSubgroup (ctower.subgroup S) T))]
    [Subsingleton (H2 (G ⧸ ctower.subgroup S) (FixedPoints.addSubgroup (ctower.subgroup S) T))] :
    H1 G T :=
  (descentEquiv (ctower.subgroup S)
    (Subgroup.isClosed_of_isOpen (ctower.subgroup S) (ctower.isOpen S))).symm
    ⟨ctower.derivOp S S (c.classAt S),
      ctower.kolyvaginDeriv_mem_H1ConjInvariants c M hM S hdeg hpoly⟩

/-- Restricting the Kolyvagin derivative class `κ_{S, M}` to `subgroup S` recovers `D_S(c_S)`. -/
@[simp] theorem explicitRes1_kolyvaginClass (ctower : CyclicAbelianPrimeTower G Q)
    {frob : Q → G} {eulerPoly : Q → O[X]}
    (c : EulerCohomologyFamily O T ctower.toAbelianPrimeTower frob eulerPoly)
    (M : ℕ) (hM : ∀ t : T, M • t = 0) (S : Finset Q) (hdeg : ∀ q ∈ S, M ∣ ctower.deg q)
    (hpoly : ∀ q ∈ S, ∀ t : T, (eulerPoly q).eval 1 • t = 0)
    [ContinuousSMul (G ⧸ ctower.subgroup S) (FixedPoints.addSubgroup (ctower.subgroup S) T)]
    [Subsingleton (H1 (G ⧸ ctower.subgroup S) (FixedPoints.addSubgroup (ctower.subgroup S) T))]
    [Subsingleton (H2 (G ⧸ ctower.subgroup S) (FixedPoints.addSubgroup (ctower.subgroup S) T))] :
    explicitRes1 G T (ctower.subgroup S) (kolyvaginClass ctower c M hM S hdeg hpoly) =
      ctower.derivOp S S (c.classAt S) := by
  rw [kolyvaginClass, explicitRes1_descentEquiv_symm]

/-- Uniqueness of the Kolyvagin derivative class: any `κ ∈ H¹(G, T)` restricting to `D_S(c_S)`
equals `kolyvaginClass`. -/
theorem kolyvaginClass_unique (ctower : CyclicAbelianPrimeTower G Q)
    {frob : Q → G} {eulerPoly : Q → O[X]}
    (c : EulerCohomologyFamily O T ctower.toAbelianPrimeTower frob eulerPoly)
    (M : ℕ) (hM : ∀ t : T, M • t = 0) (S : Finset Q) (hdeg : ∀ q ∈ S, M ∣ ctower.deg q)
    (hpoly : ∀ q ∈ S, ∀ t : T, (eulerPoly q).eval 1 • t = 0)
    [ContinuousSMul (G ⧸ ctower.subgroup S) (FixedPoints.addSubgroup (ctower.subgroup S) T)]
    [Subsingleton (H1 (G ⧸ ctower.subgroup S) (FixedPoints.addSubgroup (ctower.subgroup S) T))]
    [Subsingleton (H2 (G ⧸ ctower.subgroup S) (FixedPoints.addSubgroup (ctower.subgroup S) T))]
    (κ : H1 G T)
    (hκ : explicitRes1 G T (ctower.subgroup S) κ = ctower.derivOp S S (c.classAt S)) :
    κ = kolyvaginClass ctower c M hM S hdeg hpoly :=
  (descentEquiv (ctower.subgroup S)
    (Subgroup.isClosed_of_isOpen (ctower.subgroup S) (ctower.isOpen S))).injective (Subtype.ext
      (by rw [descentEquiv_apply, coe_explicitResConj1, descentEquiv_apply, coe_explicitResConj1,
        explicitRes1_kolyvaginClass, hκ]))

/-- At the empty prime set `S = ∅`, the Kolyvagin derivative class restricts to the base Euler
system class `c.classAt ∅`. -/
theorem explicitRes1_kolyvaginClass_empty (ctower : CyclicAbelianPrimeTower G Q)
    {frob : Q → G} {eulerPoly : Q → O[X]}
    (c : EulerCohomologyFamily O T ctower.toAbelianPrimeTower frob eulerPoly)
    (M : ℕ) (hM : ∀ t : T, M • t = 0)
    [ContinuousSMul (G ⧸ ctower.subgroup ∅) (FixedPoints.addSubgroup (ctower.subgroup ∅) T)]
    [Subsingleton (H1 (G ⧸ ctower.subgroup ∅) (FixedPoints.addSubgroup (ctower.subgroup ∅) T))]
    [Subsingleton (H2 (G ⧸ ctower.subgroup ∅) (FixedPoints.addSubgroup (ctower.subgroup ∅) T))] :
    explicitRes1 G T (ctower.subgroup ∅)
        (kolyvaginClass ctower c M hM ∅ (fun _ h => absurd h (Finset.notMem_empty _))
          (fun _ h => absurd h (Finset.notMem_empty _))) =
      c.classAt ∅ := by
  rw [explicitRes1_kolyvaginClass, ctower.derivOp_empty, AddMonoidHom.id_apply]

end KolyvaginClass
end TransgressionDescent

/-! ### Section 5: Concrete Two-Prime Modulo-9 and Sharpness Witnesses -/

section Witnesses

private local instance instTopZ9 : TopologicalSpace (ZMod 9) := ⊥
private local instance instDiscZ9 : DiscreteTopology (ZMod 9) := ⟨rfl⟩
private local instance instTopAddZ9 : IsTopologicalAddGroup (ZMod 9) :=
  { continuous_add := continuous_of_discreteTopology
    continuous_neg := continuous_of_discreteTopology }
private local instance instContConstSMulZ9 : ContinuousConstSMul (ZMod 9) (ZMod 9) :=
  ⟨fun _ => continuous_of_discreteTopology⟩
private theorem nine_nsmul_zmod9 (t : ZMod 9) : (9 : ℕ) • t = 0 := by
  rw [nsmul_eq_mul, show ((9 : ℕ) : ZMod 9) = 0 by decide, zero_mul]
private theorem discreteQuotient {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (N : Subgroup G) : DiscreteTopology (G ⧸ N) :=
  ⟨eq_bot_iff.mpr fun _ _ => isOpen_coinduced.mpr (isOpen_discrete _)⟩

private def signAct (e : ZMod 2) (x : ZMod 9) : ZMod 9 := if e = 0 then x else -x
private theorem signAct_add (e₁ e₂ : ZMod 2) (x : ZMod 9) :
    signAct (e₁ + e₂) x = signAct e₁ (signAct e₂ x) := by decide +revert
private theorem signAct_add_arg (e : ZMod 2) (x y : ZMod 9) :
    signAct e (x + y) = signAct e x + signAct e y := by
  simp only [signAct]; split_ifs <;> abel

private theorem towerRes_explicitRes1 {G Q T : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]
    [DistribMulAction G T] [ContinuousSMul G T]
    (tower : AbelianPrimeTower G Q) {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂) (x : H1 G T) :
    tower.towerRes h (explicitRes1 G T (tower.subgroup S₁) x) =
      explicitRes1 G T (tower.subgroup S₂) x := by
  induction x using QuotientAddGroup.induction_on with
  | _ z =>
    rw [explicitRes1_mk, explicitRes1_mk, AbelianPrimeTower.towerRes_def, explicitMap1_mk]
    exact congrArg (fun w : Z1 (tower.subgroup S₂) T => (w : H1 (tower.subgroup S₂) T))
      (Subtype.ext (funext fun u => by simp [cocyclesMap1_apply]))

/-! #### Shared Two-Prime Tower `H × Multiplicative (ZMod n × ZMod n)` -/

private abbrev ProdTwoPrime (H : Type) (n : ℕ) : Type := H × Multiplicative (ZMod n × ZMod n)
private local instance instTopPTP (H : Type) (n : ℕ) : TopologicalSpace (ProdTwoPrime H n) := ⊥
private local instance instDiscPTP (H : Type) (n : ℕ) : DiscreteTopology (ProdTwoPrime H n) := ⟨rfl⟩
private local instance instTopGrpPTP (H : Type) [Group H] (n : ℕ) :
    IsTopologicalGroup (ProdTwoPrime H n) :=
  { continuous_mul := continuous_of_discreteTopology
    continuous_inv := continuous_of_discreteTopology }

private def ptpSubgroup {H : Type} [Group H] {n : ℕ} (S : Finset (Fin 2)) :
    Subgroup (ProdTwoPrime H n) where
  carrier := { g | (0 ∈ S → (Multiplicative.toAdd g.2).1 = 0) ∧
    (1 ∈ S → (Multiplicative.toAdd g.2).2 = 0) }
  one_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  mul_mem' ha hb := ⟨fun h0 => by simp [ha.1 h0, hb.1 h0], fun h1 => by simp [ha.2 h1, hb.2 h1]⟩
  inv_mem' ha := ⟨fun h0 => by simp [ha.1 h0], fun h1 => by simp [ha.2 h1]⟩

private def ptpGen {H : Type} [Group H] {n : ℕ} (q : Fin 2) : ProdTwoPrime H n :=
  if q = 0 then (1, Multiplicative.ofAdd ((1 : ZMod n), (0 : ZMod n)))
  else (1, Multiplicative.ofAdd ((0 : ZMod n), (1 : ZMod n)))

private theorem ptpGen_pow_zero {H : Type} [Group H] {n : ℕ} (k : ℕ) :
    ptpGen (H := H) (n := n) 0 ^ k = (1, Multiplicative.ofAdd ((k : ZMod n), (0 : ZMod n))) :=
  Nat.rec (by simp [pow_zero]; rfl) (fun k ih => by
    rw [pow_succ, ih]; simp only [ptpGen, ↓reduceIte, Prod.mk_mul_mk, mul_one]
    congr 1; exact Multiplicative.toAdd.injective (by simp [Nat.cast_succ])) k

private theorem ptpGen_pow_one {H : Type} [Group H] {n : ℕ} (k : ℕ) :
    ptpGen (H := H) (n := n) 1 ^ k = (1, Multiplicative.ofAdd ((0 : ZMod n), (k : ZMod n))) :=
  Nat.rec (by simp [pow_zero]; rfl) (fun k ih => by
    rw [pow_succ, ih]; simp only [ptpGen, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte,
      Prod.mk_mul_mk, mul_one]
    congr 1; exact Multiplicative.toAdd.injective (by simp [Nat.cast_succ])) k

private def ptpCyclicTower (H : Type) [Group H] [Finite H] (n : ℕ) [NeZero n] :
    CyclicAbelianPrimeTower (ProdTwoPrime H n) (Fin 2) where
  subgroup := ptpSubgroup
  normal _ := ⟨fun _ hx _ => ⟨fun h0 => by simp [hx.1 h0], fun h1 => by simp [hx.2 h1]⟩⟩
  isOpen _ := isOpen_discrete _
  finiteIndex _ := Subgroup.finiteIndex_of_finite
  base_eq_top := by ext g; simp [ptpSubgroup]
  antitone h _ hg := ⟨fun h0 => hg.1 (h h0), fun h1 => hg.2 (h h1)⟩
  abelian _ _ _ :=
    ⟨fun _ => by simp only [Prod.snd_mul, Prod.snd_inv, toAdd_mul, toAdd_inv, Prod.fst_add,
      Prod.fst_neg]; abel,
    fun _ => by simp only [Prod.snd_mul, Prod.snd_inv, toAdd_mul, toAdd_inv, Prod.snd_add,
      Prod.snd_neg]; abel⟩
  gen := ptpGen
  deg := fun _ => n
  deg_pos _ := Nat.pos_of_ne_zero (NeZero.ne n)
  gen_mem_of_notMem _ q hq := by
    fin_cases q
    · exact ⟨fun h => absurd h hq, fun _ => rfl⟩
    · exact ⟨fun _ => rfl, fun h => absurd h hq⟩
  gen_pow_mem _ q := by
    fin_cases q
    · change ptpGen (H := H) (n :=
      n) 0 ^ n ∈ _; rw [ptpGen_pow_zero]; exact ⟨fun _ => by simp, fun _ => rfl⟩
    · change ptpGen (H := H) (n :=
      n) 1 ^ n ∈ _; rw [ptpGen_pow_one]; exact ⟨fun _ => rfl, fun _ => by simp⟩
  transversal_bijective S q hq := by
    refine ⟨fun i j hij => ?_, fun u => ?_⟩
    · rw [QuotientGroup.eq] at hij
      fin_cases q
      · have h0 := hij.1 (Finset.mem_insert_self 0 S)
        change (Multiplicative.toAdd (((ptpGen (H := H) (n := n) 0 ^ (i : ℕ))⁻¹ *
          ptpGen 0 ^ (j : ℕ)).2)).1 = 0 at h0
        rw [ptpGen_pow_zero, ptpGen_pow_zero] at h0
        have hv := congrArg ZMod.val (neg_add_eq_zero.mp (by simpa using h0))
        rw [ZMod.val_natCast_of_lt i.2, ZMod.val_natCast_of_lt j.2] at hv; exact Fin.ext hv
      · have h1 := hij.2 (Finset.mem_insert_self 1 S)
        change (Multiplicative.toAdd (((ptpGen (H := H) (n := n) 1 ^ (i : ℕ))⁻¹ *
          ptpGen 1 ^ (j : ℕ)).2)).2 = 0 at h1
        rw [ptpGen_pow_one, ptpGen_pow_one] at h1
        have hv := congrArg ZMod.val (neg_add_eq_zero.mp (by simpa using h1))
        rw [ZMod.val_natCast_of_lt i.2, ZMod.val_natCast_of_lt j.2] at hv; exact Fin.ext hv
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective u
      fin_cases q
      · refine ⟨⟨(Multiplicative.toAdd (g : ProdTwoPrime H n).2).1.val, ZMod.val_lt _⟩,
          QuotientGroup.eq.mpr ?_⟩
        change (ptpGen (H := H) (n := n) 0 ^ _)⁻¹ * (g : ProdTwoPrime H n) ∈ ptpSubgroup _
        exact ⟨fun _ => by simp [ptpGen_pow_zero], fun h1 => by
          simp [ptpGen_pow_zero, g.2.2 ((Finset.mem_insert.mp h1).resolve_left (by decide))]⟩
      · refine ⟨⟨(Multiplicative.toAdd (g : ProdTwoPrime H n).2).2.val, ZMod.val_lt _⟩,
          QuotientGroup.eq.mpr ?_⟩
        change (ptpGen (H := H) (n := n) 1 ^ _)⁻¹ * (g : ProdTwoPrime H n) ∈ ptpSubgroup _
        exact ⟨fun h0 => by
          simp [ptpGen_pow_one, g.2.1 ((Finset.mem_insert.mp h0).resolve_left (by decide))],
          fun _ => by simp [ptpGen_pow_one]⟩
  generated_by_gens S g := by
    let a := (Multiplicative.toAdd g.2).1; let b := (Multiplicative.toAdd g.2).2
    let g0 : ProdTwoPrime H n := if 0 ∈ S then ptpGen 0 ^ a.val else 1
    let g1 : ProdTwoPrime H n := if 1 ∈ S then ptpGen 1 ^ b.val else 1
    let h : ProdTwoPrime H n := (g.1, Multiplicative.ofAdd
      (if 0 ∈ S then (0 : ZMod n) else a, if 1 ∈ S then (0 : ZMod n) else b))
    rw [show g = g0 * g1 * h from (Prod.ext
      (by simp only [g0, g1, h, Prod.fst_mul]; split_ifs <;> simp [ptpGen_pow_zero, ptpGen_pow_one])
      (Multiplicative.toAdd.injective (Prod.ext
        (by simp only [g0, g1, h, Prod.snd_mul, toAdd_mul, toAdd_ofAdd]
            split_ifs <;> simp [ptpGen_pow_zero, ptpGen_pow_one, a])
        (by simp only [g0, g1, h, Prod.snd_mul, toAdd_mul, toAdd_ofAdd]
            split_ifs <;> simp [ptpGen_pow_zero, ptpGen_pow_one, b])))).symm]
    refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_)
      (Subgroup.subset_closure (Or.inr ⟨fun h0 => by simp [h, h0], fun h1 => by simp [h, h1]⟩))
    · dsimp only [g0]; split_ifs with h0
      · exact Subgroup.pow_mem _ (Subgroup.subset_closure (Or.inl ⟨⟨0, h0⟩, rfl⟩)) _
      · exact one_mem _
    · dsimp only [g1]; split_ifs with h1
      · exact Subgroup.pow_mem _ (Subgroup.subset_closure (Or.inl ⟨⟨1, h1⟩, rfl⟩)) _
      · exact one_mem _

private theorem ptp_relIndex (H : Type) [Group H] [Finite H] (n : ℕ) [NeZero n]
    (S : Finset (Fin 2)) (q : Fin 2) (hq : q ∉ S) :
    ((ptpCyclicTower H n).subgroup (insert q S)).relIndex
      ((ptpCyclicTower H n).subgroup S) = n := by
  let e := Equiv.ofBijective _ ((ptpCyclicTower H n).transversal_bijective S q hq)
  rw [Subgroup.relIndex, Subgroup.index_eq_card]
  change Nat.card ((ptpCyclicTower H n).subgroup S ⧸
    (ptpCyclicTower H n).toAbelianPrimeTower.relSubgroup (Finset.subset_insert q S)) = n
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl

/-! #### Witness 1: Two-Prime Modulo-`9` (`3^2`) Nontrivial Derivative, Invariance, and Descent -/

private abbrev W1G : Type := ProdTwoPrime (Multiplicative (ZMod 9)) 9
private abbrev W1Fn : Type := ZMod 9 × ZMod 9 → ZMod 9

private def w1Sub : Submodule (ZMod 9) W1Fn where
  carrier := { f | (∀ j, ∑ i : ZMod 9, f (i, j) = 0) ∧ (∀ i, ∑ j : ZMod 9, f (i, j) = 0) }
  zero_mem' := ⟨fun _ => by simp, fun _ => by simp⟩
  add_mem' := fun ⟨h1, h2⟩ ⟨h3, h4⟩ =>
    ⟨fun j => by simp [Finset.sum_add_distrib, h1, h3],
     fun i => by simp [Finset.sum_add_distrib, h2, h4]⟩
  smul_mem' := fun a _ ⟨h1, h2⟩ =>
    ⟨fun j => by simp [← Finset.mul_sum, h1], fun i => by simp [← Finset.mul_sum, h2]⟩

private abbrev W1Mod : Type := w1Sub
private local instance instTopW1 : TopologicalSpace W1Mod := ⊥
private local instance instDiscW1 : DiscreteTopology W1Mod := ⟨rfl⟩
private local instance instTopAddW1 : IsTopologicalAddGroup W1Mod :=
  { continuous_add := continuous_of_discreteTopology
    continuous_neg := continuous_of_discreteTopology }
private local instance instContConstSMulW1 : ContinuousConstSMul (ZMod 9) W1Mod :=
  ⟨fun _ => continuous_of_discreteTopology⟩

private local instance instActW1 : DistribMulAction W1G W1Mod where
  smul g f :=
    ⟨fun p => f.1 (p.1 - (Multiplicative.toAdd g.2).1, p.2 - (Multiplicative.toAdd g.2).2),
    ⟨fun j => (Equiv.sum_comp (Equiv.subRight (Multiplicative.toAdd g.2).1)
        (fun x => f.1 (x, j - (Multiplicative.toAdd g.2).2))).trans (f.2.1 _),
     fun i => (Equiv.sum_comp (Equiv.subRight (Multiplicative.toAdd g.2).2)
        (fun y => f.1 (i - (Multiplicative.toAdd g.2).1, y))).trans (f.2.2 _)⟩⟩
  one_smul f := Subtype.ext (funext fun p => by
    change f.1 (p.1 - 0, p.2 - 0) = f.1 p; simp)
  mul_smul g₁ g₂ f := Subtype.ext (funext fun p => by
    change f.1 (p.1 - ((Multiplicative.toAdd g₁.2).1 + (Multiplicative.toAdd g₂.2).1),
      p.2 - ((Multiplicative.toAdd g₁.2).2 + (Multiplicative.toAdd g₂.2).2)) =
      f.1 (p.1 - (Multiplicative.toAdd g₁.2).1 - (Multiplicative.toAdd g₂.2).1,
        p.2 - (Multiplicative.toAdd g₁.2).2 - (Multiplicative.toAdd g₂.2).2)
    rw [sub_sub, sub_sub])
  smul_zero _ := Subtype.ext rfl
  smul_add _ _ _ := Subtype.ext rfl

private local instance instContSMulW1 : ContinuousSMul W1G W1Mod := ⟨continuous_of_discreteTopology⟩
private local instance instSMulCommW1 : SMulCommClass W1G (ZMod 9) W1Mod := ⟨fun _ _ _ => rfl⟩
private abbrev tpgTower : CyclicAbelianPrimeTower W1G (Fin 2) :=
  ptpCyclicTower (Multiplicative (ZMod 9)) 9
private theorem w1_smul_val (g : W1G) (t : W1Mod) (p : ZMod 9 × ZMod 9) :
    (g • t).1 p = t.1 (p.1 - (Multiplicative.toAdd g.2).1, p.2 - (Multiplicative.toAdd g.2).2) :=
  rfl
private theorem w1Mod_nine_nsmul (t : W1Mod) : (9 : ℕ) • t = 0 :=
  Subtype.ext (funext fun p => nine_nsmul_zmod9 (t.1 p))
private theorem w1_smul_eq_self_of_snd_zero {g : W1G} (h2 : g.2 = 1) (t : W1Mod) : g • t = t :=
  Subtype.ext (funext fun p => by rw [w1_smul_val, h2]; simp)
private theorem w1_triv_on_pair {R : Finset (Fin 2)} (hR : R = {0, 1})
    (u : tpgTower.subgroup R) (t : W1Mod) : u • t = t :=
  w1_smul_eq_self_of_snd_zero
    (Multiplicative.toAdd.injective (Prod.ext (u.2.1 (hR ▸ by decide)) (u.2.2 (hR ▸ by decide)))) t

private theorem w1_norm_eq_zero (q : Fin 2) (t : W1Mod) :
    ∑ k ∈ Finset.range 9, (tpgTower.gen q ^ k) • t = 0 := by
  apply Subtype.ext; ext ⟨x, y⟩; rw [Submodule.coe_sum, Finset.sum_apply]; change _ = (0 : ZMod 9)
  fin_cases q
  · change (∑ k ∈ Finset.range 9, ((ptpGen 0 ^ k) • t).1 (x, y)) = 0
    simp_rw [w1_smul_val, ptpGen_pow_zero, toAdd_ofAdd, sub_zero]; rw [← Fin.sum_univ_eq_sum_range]
    exact (Equiv.sum_comp (Equiv.subLeft x) (fun i : ZMod 9 => t.1 (i, y))).trans (t.2.1 y)
  · change (∑ k ∈ Finset.range 9, ((ptpGen 1 ^ k) • t).1 (x, y)) = 0
    simp_rw [w1_smul_val, ptpGen_pow_one, toAdd_ofAdd, sub_zero]; rw [← Fin.sum_univ_eq_sum_range]
    exact (Equiv.sum_comp (Equiv.subLeft y) (fun j : ZMod 9 => t.1 (x, j))).trans (t.2.2 x)

private def w1U (x : ZMod 9) : ZMod 9 := (if x = -1 then 1 else 0) - if x = 0 then 1 else 0
private def w1V0 : W1Mod :=
  ⟨fun p => w1U p.1 * w1U p.2,
    ⟨fun j => by dsimp; rw [← Finset.sum_mul, show ∑ i : ZMod 9, w1U i = 0 by decide, zero_mul],
     fun i => by dsimp; rw [← Finset.mul_sum, show ∑ j : ZMod 9, w1U j = 0 by decide, mul_zero]⟩⟩
private def w1E0 : W1Mod :=
  ⟨fun _ => 1, ⟨fun _ => by change ∑ _ : ZMod 9, (1 : ZMod 9) = 0; decide,
    fun _ => by change ∑ _ : ZMod 9, (1 : ZMod 9) = 0; decide⟩⟩
private theorem w1E0_ne_zero : w1E0 ≠ 0 :=
  fun h => (by decide : (1 : ZMod 9) ≠ 0) (congrFun (congrArg Subtype.val h) (0, 0))

private theorem w1_deriv_apply (q : Fin 2) (t : W1Mod) (p : ZMod 9 × ZMod 9) :
    (kolyvaginDerivOp (tpgTower.gen q) 9 t).1 p =
      ∑ i ∈ Finset.range 9, (i : ZMod 9) * ((tpgTower.gen q ^ i) • t).1 p := by
  rw [kolyvaginDerivOp_apply, Submodule.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [AddSubmonoidClass.coe_nsmul, Pi.smul_apply,
    nsmul_eq_mul]

private theorem w1_deriv_v0 :
    kolyvaginDerivOp (tpgTower.gen 0) 9 (kolyvaginDerivOp (tpgTower.gen 1) 9 w1V0) = w1E0 := by
  have hu : ∀ z : ZMod 9, ∑ i ∈ Finset.range 9, (i : ZMod 9) * w1U (z - (i : ZMod 9)) = 1 := by
    decide
  have hg0 : ∀ i : ℕ, tpgTower.gen 0 ^ i = (1, Multiplicative.ofAdd ((i : ZMod 9), 0)) :=
    ptpGen_pow_zero
  have hg1 : ∀ j : ℕ, tpgTower.gen 1 ^ j = (1, Multiplicative.ofAdd (0, (j : ZMod 9))) :=
    ptpGen_pow_one
  apply Subtype.ext; ext ⟨x, y⟩; rw [w1_deriv_apply]; change _ = (1 : ZMod 9)
  trans ∑ i ∈ Finset.range 9,
      ((i : ZMod 9) * w1U (x - (i : ZMod 9))) *
        (∑ j ∈ Finset.range 9, (j : ZMod 9) * w1U (y - (j : ZMod 9)))
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [w1_smul_val, hg0, toAdd_ofAdd, sub_zero, w1_deriv_apply, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [w1_smul_val, hg1, toAdd_ofAdd, sub_zero]; change _ * (_ * (w1U _ * w1U _)) = _; ring
  · simp_rw [hu, mul_one]; exact hu x

private theorem w1_deriv_e0 :
    kolyvaginDerivOp (tpgTower.gen 0) 9 (kolyvaginDerivOp (tpgTower.gen 1) 9 w1E0) = 0 := by
  suffices h1 : kolyvaginDerivOp (tpgTower.gen 1) 9 w1E0 = 0 by rw [h1, map_zero]
  apply Subtype.ext; ext p; rw [w1_deriv_apply]
  change ∑ i ∈ Finset.range 9, (i : ZMod 9) * 1 = 0; decide

private def w1Kappa0Z1 : Z1 W1G W1Mod :=
  ⟨fun g => Multiplicative.toAdd g.1 • w1E0,
    mem_Z1_iff.mpr ⟨continuous_of_discreteTopology, fun g₁ g₂ => by
      simp only [Prod.fst_mul, toAdd_mul, add_smul]
      rw [smul_comm g₁, show g₁ • w1E0 = w1E0 from rfl, add_comm]⟩⟩
private noncomputable def w1Kappa0 : H1 W1G W1Mod := (w1Kappa0Z1 : H1 W1G W1Mod)

private theorem w1ResKappa0_ne_zero (S : Finset (Fin 2)) :
    explicitRes1 W1G W1Mod (tpgTower.subgroup S) w1Kappa0 ≠ 0 := fun h0 => by
  rw [w1Kappa0, explicitRes1_mk, H1pi_eq_zero_iff, mem_B1_iff] at h0
  obtain ⟨t, ht⟩ := h0
  let u₁ : tpgTower.subgroup S :=
    ⟨(Multiplicative.ofAdd (1 : ZMod 9), 1), ⟨fun _ => rfl, fun _ => rfl⟩⟩
  have hval := ht u₁; change (u₁ : W1G) • t - t = _ at hval
  rw [w1_smul_eq_self_of_snd_zero rfl t, sub_self, cocyclesMap1_apply] at hval
  exact w1E0_ne_zero (by simpa [w1Kappa0Z1, u₁] using hval.symm)

private def w1Cocycle {R : Finset (Fin 2)} (hR : R = {0, 1}) (w : W1Mod) :
    Z1 (tpgTower.subgroup R) W1Mod :=
  ⟨fun u => Multiplicative.toAdd (u : W1G).1 • w,
    mem_Z1_iff.mpr ⟨continuous_of_discreteTopology, fun u₁ u₂ => by
      simp only [Subgroup.coe_mul, Prod.fst_mul, toAdd_mul, add_smul, w1_triv_on_pair hR u₁]; abel⟩⟩

private noncomputable def w1Phi : W1Mod →+ H1 (tpgTower.subgroup {0, 1}) W1Mod where
  toFun w := (w1Cocycle rfl w : H1 (tpgTower.subgroup {0, 1}) W1Mod)
  map_zero' := by rw [show w1Cocycle (R := {0, 1}) rfl 0 = 0 from
    Subtype.ext (funext fun _ => smul_zero _), QuotientAddGroup.mk_zero]
  map_add' x y := by rw [show w1Cocycle (R := {0, 1}) rfl (x + y) =
    w1Cocycle rfl x + w1Cocycle rfl y from Subtype.ext (funext fun _ => smul_add _ _ _),
    QuotientAddGroup.mk_add]

private theorem w1Phi_smul (g : W1G) (w : W1Mod) : w1Phi (g • w) = g • w1Phi w := by
  change (QuotientAddGroup.mk (w1Cocycle rfl (g • w)) : H1 (tpgTower.subgroup {0, 1}) W1Mod) =
    g • (QuotientAddGroup.mk (w1Cocycle rfl w) : H1 (tpgTower.subgroup {0, 1}) W1Mod)
  rw [smul_mk]
  refine congrArg (fun z : Z1 (tpgTower.subgroup {0, 1}) W1Mod =>
      (QuotientAddGroup.mk z : H1 (tpgTower.subgroup {0,
        1}) W1Mod)) (Subtype.ext (funext fun u => by
    rw [cocyclesMap1_apply, DistribSMul.toAddMonoidHom_apply,
      show (tpgTower.subgroup {0, 1}).inverseConjugationHom g u = u from
        Subtype.ext (by simp [Subgroup.inverseConjugationHom_apply, mul_comm])]
    exact (smul_comm g _ w).symm))

private theorem w1Phi_e0 :
    w1Phi w1E0 = explicitRes1 W1G W1Mod (tpgTower.subgroup {0, 1}) w1Kappa0 := by
  rw [w1Kappa0, explicitRes1_mk]
  exact congrArg (fun z : Z1 (tpgTower.subgroup {0, 1}) W1Mod =>
      (QuotientAddGroup.mk z : H1 (tpgTower.subgroup {0, 1}) W1Mod))
    (Subtype.ext (funext fun u => by simp [w1Cocycle, w1Kappa0Z1, cocyclesMap1_apply]))

private theorem w1_towerCor_z01 (S : Finset (Fin 2)) (q : Fin 2) (hq : q ∉ S)
    (hEq : insert q S = {0, 1}) :
    tpgTower.toAbelianPrimeTower.towerCor (Finset.subset_insert q S)
      (w1Cocycle hEq w1V0 : H1 (tpgTower.subgroup (insert q S)) W1Mod) = 0 := by
  let U := tpgTower.subgroup S; let V := (tpgTower.subgroup (insert q S)).subgroupOf U
  let e : Fin 9 ≃ U ⧸ V := Equiv.ofBijective _ (tpgTower.transversal_bijective S q hq)
  let _ : Fintype (U ⧸ V) := Subgroup.fintypeQuotientOfFiniteIndex
  let t : U ⧸ V → U := fun u => ⟨tpgTower.gen q ^ (e.symm u : ℕ),
    Subgroup.pow_mem U (tpgTower.gen_mem_of_notMem S q hq) (e.symm u : ℕ)⟩
  have ht : ∀ u, (QuotientGroup.mk (t u) : U ⧸ V) = u := fun u => e.apply_symm_apply u
  have ht1 : ∀ u, (t u : W1G).1 = 1 := fun u => by
    fin_cases q
    · exact congrArg Prod.fst (ptpGen_pow_zero (H := Multiplicative (ZMod 9)) (n := 9) _)
    · exact congrArg Prod.fst (ptpGen_pow_one (H := Multiplicative (ZMod 9)) (n := 9) _)
  rw [AbelianPrimeTower.towerCor_def, explicitCor1Le_mk, ← explicitCor1_mk,
    explicitCor1_eq_transversal U W1Mod V t ht, explicitCor1Transversal_mk]
  suffices hz : cocyclesCor1 U W1Mod V t ht _ _ = 0 by rw [hz, QuotientAddGroup.mk_zero]
  apply Subtype.ext; refine funext fun γ => ?_; rw [coe_cocyclesCor1, cochainsCor1_apply]
  trans ∑ u : U ⧸ V, Multiplicative.toAdd (γ : W1G).1 • ((t u : W1G) • w1V0)
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [cocyclesMap1_apply, AddMonoidHom.id_apply]
    change (t u : W1G) • (Multiplicative.toAdd ((TauCeti.lWord V t u γ : U) : W1G).1 • w1V0) = _
    rw [show ((TauCeti.lWord V t u γ : U) : W1G).1 = (γ : W1G).1 from by
      rw [TauCeti.lWord_def]; simp only [Subgroup.coe_mul, Subgroup.coe_inv, Prod.fst_mul,
        Prod.fst_inv, ht1, inv_one, one_mul, mul_one], smul_comm]
  · rw [← Finset.smul_sum, show (∑ u : U ⧸ V, (t u : W1G) • w1V0) = 0 from
      (Fintype.sum_equiv e.symm _ (fun k : Fin 9 => (tpgTower.gen q ^ (k : ℕ)) • w1V0)
        (fun _ => rfl)).trans (by
          rw [Fin.sum_univ_eq_sum_range (fun k => (tpgTower.gen q ^ k) • w1V0)]
          exact w1_norm_eq_zero q w1V0), smul_zero]; rfl

private noncomputable def tpgEulerSystem :
    EulerCohomologyFamily (ZMod 9) W1Mod tpgTower.toAbelianPrimeTower
      (fun _ => (1 : W1G)) (fun _ => Polynomial.X - Polynomial.C 1) where
  classAt S := explicitRes1 W1G W1Mod (tpgTower.subgroup S) w1Kappa0 +
    if h : S = {0, 1} then (w1Cocycle h w1V0 : H1 (tpgTower.subgroup S) W1Mod) else 0
  norm_rel S q hq := by
    have hev : (Polynomial.X - Polynomial.C (1 : ZMod 9)).eval 1 = 0 := by simp
    have h1 := smul_eq_self_of_mem (tpgTower.subgroup S) ⟨1, Subgroup.one_mem _⟩
      (explicitRes1 W1G W1Mod (tpgTower.subgroup S) w1Kappa0 +
        if h : S = {0, 1} then (w1Cocycle h w1V0 : H1 (tpgTower.subgroup S) W1Mod) else 0)
    rw [eulerFactorOp_of_invariant _ _ _ h1, hev, smulH1_zero, map_add,
      show tpgTower.toAbelianPrimeTower.towerCor (Finset.subset_insert q S)
          (explicitRes1 W1G W1Mod (tpgTower.subgroup (insert q S)) w1Kappa0) = 0 from by
        rw [← towerRes_explicitRes1 tpgTower.toAbelianPrimeTower (Finset.subset_insert q S),
          tpgTower.toAbelianPrimeTower.towerCor_comp_towerRes,
          ptp_relIndex (Multiplicative (ZMod 9)) 9 S q hq]
        exact nsmul_H1_eq_zero w1Mod_nine_nsmul _, zero_add]
    split_ifs with hEq
    · exact w1_towerCor_z01 S q hq hEq
    · exact map_zero _

private theorem tpgDeriv_eq_res :
    tpgTower.derivOp {0, 1} {0, 1} (tpgEulerSystem.classAt {0, 1}) =
      explicitRes1 W1G W1Mod (tpgTower.subgroup {0, 1}) w1Kappa0 := by
  have hc : tpgEulerSystem.classAt {0, 1} = w1Phi (w1E0 + w1V0) := by
    simp only [tpgEulerSystem, ↓reduceDIte, map_add, w1Phi_e0]; rfl
  rw [hc, CyclicAbelianPrimeTower.derivOp_def,
    kolyvaginProdDerivOp_insert _ _ _ {1} (by decide), AddMonoidHom.comp_apply,
    kolyvaginProdDerivOp_singleton]
  have h1 := map_kolyvaginDerivOp (G := W1G) (A := W1Mod)
    (B := H1 (tpgTower.subgroup {0, 1}) W1Mod)
    w1Phi (w1Phi_smul (tpgTower.gen 1)) (tpgTower.deg 1) (w1E0 + w1V0)
  have h0 := map_kolyvaginDerivOp (G := W1G) (A := W1Mod)
    (B := H1 (tpgTower.subgroup {0, 1}) W1Mod)
    w1Phi (w1Phi_smul (tpgTower.gen 0)) (tpgTower.deg 0)
    (kolyvaginDerivOp (tpgTower.gen 1) (tpgTower.deg 1) (w1E0 + w1V0))
  rw [← h1, ← h0, map_add, map_add]
  change w1Phi (kolyvaginDerivOp (tpgTower.gen 0) 9 (kolyvaginDerivOp (tpgTower.gen 1) 9 w1E0) +
    kolyvaginDerivOp (tpgTower.gen 0) 9 (kolyvaginDerivOp (tpgTower.gen 1) 9 w1V0)) = _
  rw [w1_deriv_e0, w1_deriv_v0, zero_add, w1Phi_e0]

/-- **Two-prime modulo-`9` (`3^2`) witness**: constructs a profinite group
`G = (ZMod 9) × (ZMod 9)^2`, a finite discrete `9`-torsion `ZMod 9`-module `T`, a two-prime
cyclic abelian prime tower of step degree `9 = 3^2`, and a nontrivial Euler system `c`
(`c.classAt ∅ ≠ 0`) with **nontrivial** Kolyvagin derivative `D_{0, 1}(c_{0, 1}) ≠ 0` verifying
exact telescoping for both primes, Galois invariance, and descent to a **nonzero** class
`κ ∈ H¹(G, T)`. -/
theorem exists_two_prime_kolyvagin_telescoping_and_invariance :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : TotallyDisconnectedSpace G)
      (T : Type) (_ : AddCommGroup T) (_ : TopologicalSpace T) (_ : IsTopologicalAddGroup T)
      (_ : DiscreteTopology T) (_ : Finite T)
      (_ : Module (ZMod 9) T) (_ : ContinuousConstSMul (ZMod 9) T)
      (_ : DistribMulAction G T) (_ : ContinuousSMul G T) (_ : SMulCommClass G (ZMod 9) T)
      (ctower : CyclicAbelianPrimeTower G (Fin 2))
      (frob : Fin 2 → G) (eulerPoly : Fin 2 → (ZMod 9)[X])
      (c : EulerCohomologyFamily (ZMod 9) T ctower.toAbelianPrimeTower frob eulerPoly),
      let S : Finset (Fin 2) := {0, 1}
      (∀ t : T, (9 : ℕ) • t = 0) ∧
      c.classAt ∅ ≠ 0 ∧ (∀ q ∈ S, 3 ^ 2 ∣ ctower.deg q) ∧
      ctower.derivOp S S (c.classAt S) ≠ 0 ∧
      ctower.derivOp S S (c.classAt S) ∈ H1ConjInvariants G T (ctower.subgroup S) ∧
      (ctower.gen 0 • ctower.derivOp S S (c.classAt S) - ctower.derivOp S S (c.classAt S) =
        ctower.deg 0 • ctower.derivOp S {1} (c.classAt S) -
          cyclicNormOp (ctower.gen 0) (ctower.deg 0) (ctower.derivOp S {1} (c.classAt S))) ∧
      (ctower.gen 1 • ctower.derivOp S S (c.classAt S) - ctower.derivOp S S (c.classAt S) =
        ctower.deg 1 • ctower.derivOp S {0} (c.classAt S) -
          cyclicNormOp (ctower.gen 1) (ctower.deg 1) (ctower.derivOp S {0} (c.classAt S))) ∧
      (∃ κ : H1 G T, κ ≠ 0 ∧
        explicitRes1 G T (ctower.subgroup S) κ = ctower.derivOp S S (c.classAt S)) := by
  have hdeg : ∀ q ∈ ({0, 1} : Finset (Fin 2)), 3 ^ 2 ∣ tpgTower.deg q := fun _ _ => dvd_rfl
  have htel : ∀ (q : Fin 2) (R : Finset (Fin 2)), q ∉ R → insert q R = {0, 1} →
      tpgTower.gen q • tpgTower.derivOp {0, 1} {0, 1} (tpgEulerSystem.classAt {0, 1}) -
          tpgTower.derivOp {0, 1} {0, 1} (tpgEulerSystem.classAt {0, 1}) =
        tpgTower.deg q • tpgTower.derivOp {0, 1} R (tpgEulerSystem.classAt {0, 1}) -
          cyclicNormOp (tpgTower.gen q) (tpgTower.deg q)
            (tpgTower.derivOp {0, 1} R (tpgEulerSystem.classAt {0, 1})) := fun q R hq hEq => by
    simpa only [hEq, CyclicAbelianPrimeTower.derivOp_def] using
      smul_sub_kolyvaginProdDerivOp_insert (A := H1 (tpgTower.subgroup {0, 1}) W1Mod) tpgTower.gen
        tpgTower.deg (fun _ _ y => tpgTower.toAbelianPrimeTower.smul_comm_of_abelian {0, 1} _ _ y)
        R hq (smul_eq_self_of_mem (tpgTower.subgroup {0, 1})
          ⟨_, tpgTower.gen_pow_mem {0, 1} q⟩ (tpgEulerSystem.classAt {0, 1}))
  refine ⟨W1G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    W1Mod, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, tpgTower, _, _, tpgEulerSystem,
    w1Mod_nine_nsmul, by simpa [tpgEulerSystem, (by decide : (∅ : Finset (Fin 2)) ≠ {0, 1})] using
      w1ResKappa0_ne_zero ∅, hdeg, tpgDeriv_eq_res ▸ w1ResKappa0_ne_zero {0, 1},
    tpgTower.kolyvaginDeriv_mem_H1ConjInvariants tpgEulerSystem (3 ^ 2) w1Mod_nine_nsmul {0, 1}
      hdeg (fun _ _ _ => by simp), htel 0 {1} (by decide) rfl, htel 1 {0} (by decide) (by decide),
    w1Kappa0, fun h0 => w1ResKappa0_ne_zero {0, 1} (by rw [h0, map_zero]), tpgDeriv_eq_res.symm⟩

/-! #### Witness 2: Vanishing-`H⁰` Canonical Descent on Nontrivial `H¹` (`D_9 × (ZMod 9)^2`) -/

private structure SignSemidirect9 where
  val : ZMod 9
  sign : ZMod 2
  deriving DecidableEq
private theorem sd9_ext {x y : SignSemidirect9} (h1 : x.val = y.val) (h2 : x.sign = y.sign) :
    x = y := by cases x; cases y; congr
private local instance instFiniteSD9 : Finite SignSemidirect9 :=
  Finite.of_equiv (ZMod 9 × ZMod 2)
    ⟨fun p => ⟨p.1, p.2⟩, fun x => (x.val, x.sign), fun _ => rfl, fun _ => rfl⟩
private local instance instGroupSD9 : Group SignSemidirect9 where
  one := ⟨0, 0⟩
  mul x y := ⟨x.val + signAct x.sign y.val, x.sign + y.sign⟩
  inv x := ⟨-signAct x.sign x.val, x.sign⟩
  mul_assoc x y z := sd9_ext (by
      change (x.val + signAct x.sign y.val) + signAct (x.sign + y.sign) z.val =
        x.val + signAct x.sign (y.val + signAct y.sign z.val)
      rw [signAct_add_arg, ← signAct_add, add_assoc]) (add_assoc _ _ _)
  one_mul x := sd9_ext (by change 0 + signAct 0 x.val = x.val; simp [signAct]) (zero_add _)
  mul_one x := sd9_ext (by change x.val + signAct x.sign 0 = x.val; simp [signAct]) (add_zero _)
  inv_mul_cancel x := sd9_ext (neg_add_cancel _)
    (by change x.sign + x.sign = 0; generalize x.sign = e; fin_cases e <;> decide)

private abbrev W2G : Type := ProdTwoPrime SignSemidirect9 9
private local instance instSignActSD : DistribMulAction W2G (ZMod 9) where
  smul g x := signAct g.1.sign x
  one_smul x := by change signAct (0 : ZMod 2) x = x; rfl
  mul_smul _ _ x := signAct_add _ _ x
  smul_zero g := by change signAct g.1.sign 0 = 0; simp only [signAct]; split_ifs <;> simp
  smul_add g x y := signAct_add_arg g.1.sign x y
private local instance instContSMulSD : ContinuousSMul W2G (ZMod 9) :=
  ⟨continuous_of_discreteTopology⟩
private local instance instSMulCommSD : SMulCommClass W2G (ZMod 9) (ZMod 9) where
  smul_comm g a x := by
    change signAct g.1.sign (a * x) = a * signAct g.1.sign x
    simp only [signAct]; split_ifs <;> ring
private abbrev stpgTower : CyclicAbelianPrimeTower W2G (Fin 2) := ptpCyclicTower SignSemidirect9 9

private def w2Kappa0Z1 : Z1 W2G (ZMod 9) :=
  ⟨fun g => g.1.val, mem_Z1_iff.mpr ⟨continuous_of_discreteTopology, fun g₁ g₂ => by
    change g₁.1.val + signAct g₁.1.sign g₂.1.val = signAct g₁.1.sign g₂.1.val + g₁.1.val; ring⟩⟩
private noncomputable def w2Kappa0 : H1 W2G (ZMod 9) := (w2Kappa0Z1 : H1 W2G (ZMod 9))

private theorem w2ResKappa0_ne_zero (S : Finset (Fin 2)) :
    explicitRes1 W2G (ZMod 9) (stpgTower.subgroup S) w2Kappa0 ≠ 0 := fun h0 => by
  rw [w2Kappa0, explicitRes1_mk, H1pi_eq_zero_iff, mem_B1_iff] at h0
  obtain ⟨t, ht⟩ := h0
  let u₁ : stpgTower.subgroup S := ⟨(⟨1, 0⟩, 1), ⟨fun _ => rfl, fun _ => rfl⟩⟩
  have hval := ht u₁; rw [cocyclesMap1_apply, show u₁ • t = t from rfl, sub_self] at hval
  exact (show (1 : ZMod 9) ≠ 0 by decide) (by simpa [w2Kappa0Z1, u₁] using hval.symm)

private noncomputable def w2EulerSystem :
    EulerCohomologyFamily (ZMod 9) (ZMod 9) stpgTower.toAbelianPrimeTower
      (fun _ => (1 : W2G)) (fun _ => Polynomial.X - Polynomial.C 1) where
  classAt S := explicitRes1 W2G (ZMod 9) (stpgTower.subgroup S) w2Kappa0
  norm_rel S q hq := by
    have hev : (Polynomial.X - Polynomial.C (1 : ZMod 9)).eval 1 = 0 := by simp
    have h1 := smul_eq_self_of_mem (stpgTower.subgroup S) ⟨1, Subgroup.one_mem _⟩
      (explicitRes1 W2G (ZMod 9) (stpgTower.subgroup S) w2Kappa0)
    rw [← towerRes_explicitRes1 stpgTower.toAbelianPrimeTower (Finset.subset_insert q S),
      stpgTower.toAbelianPrimeTower.towerCor_comp_towerRes,
      ptp_relIndex SignSemidirect9 9 S q hq, eulerFactorOp_of_invariant _ _ _ h1, hev, smulH1_zero]
    exact nsmul_H1_eq_zero nine_nsmul_zmod9 _

/-- **Vanishing-`H⁰` descent witness**: on `G = (ZMod 9 ⋊ ZMod 2) × (ZMod 9)^2` acting on
`ZMod 9` via the `ZMod 2` sign character, `H¹(G, ZMod 9)` is **nontrivial** (the projection
cocycle `((a, e), (u, v)) ↦ a` is non-coboundary with nonzero restriction), `c.classAt ∅ ≠ 0`,
the fixed-point submodule `T^{U(S)}` vanishes, `explicitResConj1` is bijective, and
`kolyvaginClass` uniquely lifts `D_{0, 1}(c_{0, 1})`. -/
theorem exists_nontrivial_descentEquiv_vanishing_H0 :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : TotallyDisconnectedSpace G)
      (_ : DistribMulAction G (ZMod 9)) (_ : ContinuousSMul G (ZMod 9))
      (_ : SMulCommClass G (ZMod 9) (ZMod 9))
      (ctower : CyclicAbelianPrimeTower G (Fin 2))
      (frob : Fin 2 → G) (eulerPoly : Fin 2 → (ZMod 9)[X])
      (c : EulerCohomologyFamily (ZMod 9) (ZMod 9) ctower.toAbelianPrimeTower frob eulerPoly),
      Nontrivial (H1 G (ZMod 9)) ∧
      c.classAt ∅ ≠ 0 ∧
      Subsingleton (FixedPoints.addSubgroup (ctower.subgroup {0, 1}) (ZMod 9)) ∧
      Function.Bijective (explicitResConj1 G (ZMod 9) (ctower.subgroup {0, 1})) ∧
      (∃ κ₀ : H1 G (ZMod 9), κ₀ ≠ 0 ∧
        explicitRes1 G (ZMod 9) (ctower.subgroup {0, 1}) κ₀ ≠ 0) ∧
      (∃ κ : H1 G (ZMod 9),
        explicitRes1 G (ZMod 9) (ctower.subgroup {0, 1}) κ =
          ctower.derivOp {0, 1} {0, 1} (c.classAt {0, 1})) := by
  have hsub : Subsingleton (FixedPoints.addSubgroup (stpgTower.subgroup {0, 1}) (ZMod 9)) := by
    refine ⟨fun x y => Subtype.ext ?_⟩
    have hz : ∀ z : FixedPoints.addSubgroup (stpgTower.subgroup {0, 1}) (ZMod 9),
        (z : ZMod 9) = 0 := fun z => by
      have hu : -(z : ZMod 9) = (z : ZMod 9) := z.2 ⟨(⟨0, 1⟩, 1), ⟨fun _ => rfl, fun _ => rfl⟩⟩
      have h2 : (2 : ZMod 9) * (z : ZMod 9) = 0 := by
        rw [two_mul]; conv_rhs => rw [← add_neg_cancel (z : ZMod 9)]; rw [hu]
      rw [show (z : ZMod 9) = (5 : ZMod 9) * ((2 : ZMod 9) * (z : ZMod 9)) by
        rw [← mul_assoc, show (5 : ZMod 9) * (2 : ZMod 9) = 1 by decide, one_mul], h2, mul_zero]
    rw [hz x, hz y]
  have : DiscreteTopology (W2G ⧸ stpgTower.subgroup {0, 1}) :=
    discreteQuotient (stpgTower.subgroup {0, 1})
  have : ContinuousSMul (W2G ⧸ stpgTower.subgroup {0, 1})
      (FixedPoints.addSubgroup (stpgTower.subgroup {0, 1}) (ZMod 9)) :=
    ⟨continuous_of_discreteTopology⟩
  have hκ₀ne : w2Kappa0 ≠ 0 := fun h0 => w2ResKappa0_ne_zero {0, 1} (by rw [h0, map_zero])
  refine ⟨W2G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, stpgTower, _, _, w2EulerSystem,
    ⟨⟨0, w2Kappa0, hκ₀ne.symm⟩⟩, w2ResKappa0_ne_zero ∅, hsub,
    explicitResConj1_bijective_of_subsingleton_fixedPoints (G := W2G) (T := ZMod 9)
      (stpgTower.subgroup {0, 1}) (Subgroup.isClosed_of_isOpen _ (stpgTower.isOpen {0, 1})),
    ⟨w2Kappa0, hκ₀ne, w2ResKappa0_ne_zero {0, 1}⟩,
    kolyvaginClass stpgTower w2EulerSystem (3 ^ 2) nine_nsmul_zmod9 {0, 1} (fun _ _ => dvd_rfl)
      (fun _ _ _ => by simp), explicitRes1_kolyvaginClass _ _ _ _ _ _ _⟩

/-! #### Witness 3: Negative Sharpness Witness (`M ∤ deg q` Breaks Galois Invariance) -/

private abbrev W3G : Type := ProdTwoPrime (Multiplicative (ZMod 9)) 2
private local instance instSharpAct : DistribMulAction W3G (ZMod 9) where
  smul g x := signAct (Multiplicative.toAdd g.2).1 x
  one_smul x := by change signAct (Multiplicative.toAdd (1 : W3G).2).1 x = x; rfl
  mul_smul _ _ x := signAct_add _ _ x
  smul_zero g := by
    change signAct (Multiplicative.toAdd g.2).1 0 = 0; simp only [signAct]; split_ifs <;> simp
  smul_add g x y := signAct_add_arg _ x y
private local instance instContSMulSharp : ContinuousSMul W3G (ZMod 9) :=
  ⟨continuous_of_discreteTopology⟩
private local instance instSMulCommSharp : SMulCommClass W3G (ZMod 9) (ZMod 9) where
  smul_comm g a x := by
    change signAct (Multiplicative.toAdd g.2).1 (a * x) = a * signAct (Multiplicative.toAdd g.2).1 x
    simp only [signAct]; split_ifs <;> ring
private abbrev sharpTower : CyclicAbelianPrimeTower W3G (Fin 2) :=
  ptpCyclicTower (Multiplicative (ZMod 9)) 2
private theorem sharp_singleton_triv (u : sharpTower.subgroup {0}) (x : ZMod 9) : u • x = x := by
  change signAct (Multiplicative.toAdd (u : W3G).2).1 x = x
  simp [signAct, u.2.1 (Finset.mem_singleton_self 0)]
private noncomputable def sharpClass : H1 (sharpTower.subgroup {0}) (ZMod 9) :=
  (H1EquivOfSmulEqSelf (G := sharpTower.subgroup {0}) (M := ZMod 9) sharp_singleton_triv).symm
    (Additive.ofMul ⟨⟨⟨fun u => (u : W3G).1, rfl⟩, fun _ _ => rfl⟩, continuous_of_discreteTopology⟩)

private theorem sharpGen0_smul_eq_neg (S : Finset (Fin 2))
    (y : H1 (sharpTower.subgroup S) (ZMod 9)) : sharpTower.gen 0 • y = -y := by
  rw [show -y = smulH1 (-1 : ZMod 9) y by rw [smulH1_neg, smulH1_one]]
  induction y using QuotientAddGroup.induction_on with
  | _ c =>
    rw [smul_mk, smulH1_mk]
    refine congrArg (fun w : Z1 (sharpTower.subgroup S) (ZMod 9) =>
      (w : H1 (sharpTower.subgroup S) (ZMod 9))) (Subtype.ext (funext fun u =>
        (cocyclesMap1_apply _ _ _ _ _ _ _ _ c u).trans (Eq.trans (by
          rw [show (sharpTower.subgroup S).inverseConjugationHom (sharpTower.gen 0) u = u from
            Subtype.ext (by simp [Subgroup.inverseConjugationHom_apply, mul_comm])]
          change signAct (Multiplicative.toAdd
            (ptpGen (H := Multiplicative (ZMod 9)) (n := 2) 0).2).1 _ = (-1 : ZMod 9) * _
          simp [signAct, ptpGen]) (cocyclesMap1_apply _ _ _ _ _ _ _ _ c u).symm)))

private theorem sharp_H1_eq_zero_of_notMem {S : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ S)
    (y : H1 (sharpTower.subgroup S) (ZMod 9)) : y = 0 := by
  have h2 : (2 : ℕ) • y = 0 := by
    rw [two_nsmul, ← add_neg_cancel y, ← sharpGen0_smul_eq_neg S y,
      smul_eq_self_of_mem (sharpTower.subgroup S) ⟨_, sharpTower.gen_mem_of_notMem S 0 h0⟩ y]
  calc y = (10 : ℕ) • y - (9 : ℕ) • y := by
        rw [show (10 : ℕ) = 9 + 1 by decide, add_nsmul, one_nsmul, add_sub_cancel_left]
    _ = (5 : ℕ) • ((2 : ℕ) • y) - 0 := by rw [← mul_nsmul, nsmul_H1_eq_zero nine_nsmul_zmod9]
    _ = 0 := by rw [h2, smul_zero, sub_self]

/-- **Negative sharpness witness**: when the divisibility hypothesis `M ∣ deg q` fails (`M = 9`,
`deg 0 = 2`), all remaining hypotheses of `kolyvaginDeriv_mem_H1ConjInvariants` hold for an
explicit Euler system over `Multiplicative (ZMod 9) × Multiplicative (ZMod 2 × ZMod 2)` with
`ZMod 9` coefficients, yet `D_{0}(c_{0})` fails to lie in `H¹(U({0}), ZMod 9)^G`. -/
theorem exists_not_invariant_without_modulus_dvd :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : DistribMulAction G (ZMod 9)) (_ : ContinuousSMul G (ZMod 9))
      (_ : SMulCommClass G (ZMod 9) (ZMod 9))
      (ctower : CyclicAbelianPrimeTower G (Fin 2))
      (frob : Fin 2 → G) (eulerPoly : Fin 2 → (ZMod 9)[X])
      (c : EulerCohomologyFamily (ZMod 9) (ZMod 9) ctower.toAbelianPrimeTower frob eulerPoly),
      (∀ t : ZMod 9, (9 : ℕ) • t = 0) ∧
      (∀ t : ZMod 9, (eulerPoly 0).eval 1 • t = 0) ∧
      ¬ (9 ∣ ctower.deg 0) ∧
      ctower.derivOp {0} {0} (c.classAt {0}) ∉
        H1ConjInvariants G (ZMod 9) (ctower.subgroup {0}) := by
  let c : EulerCohomologyFamily (ZMod 9) (ZMod 9) sharpTower.toAbelianPrimeTower (fun _ => 1)
      (fun _ => Polynomial.X - Polynomial.C 1) :=
    { classAt := fun S => if h : S = {0} then h ▸ sharpClass else 0
      norm_rel := fun S q hq => by
        by_cases h0 : (0 : Fin 2) ∈ S
        · have hne : insert q S ≠ ({0} : Finset (Fin 2)) := fun hEq =>
            hq ((Finset.mem_singleton.mp (hEq ▸ Finset.mem_insert_self q S)) ▸ h0)
          have h1 := smul_eq_self_of_mem (sharpTower.subgroup S) ⟨1, Subgroup.one_mem _⟩
            (if h : S = {0} then h ▸ sharpClass else (0 : H1 (sharpTower.subgroup S) (ZMod 9)))
          have hev : (Polynomial.X - Polynomial.C (1 : ZMod 9)).eval 1 = 0 := by simp
          simp only [hne, ↓reduceDIte, map_zero]
          rw [eulerFactorOp_of_invariant _ _ _ h1, hev, smulH1_zero]
        · exact (sharp_H1_eq_zero_of_notMem h0 _).trans (sharp_H1_eq_zero_of_notMem h0 _).symm }
  refine ⟨W3G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, sharpTower, _, _, c, nine_nsmul_zmod9, fun _ => by simp, by decide,
    fun hinv => ?_⟩
  have hfix : sharpTower.gen 0 • sharpTower.derivOp {0} {0} (c.classAt {0}) =
      sharpTower.derivOp {0} {0} (c.classAt {0}) :=
    (mem_H1ConjInvariants_iff (G := W3G) (M := ZMod 9)
      (N := sharpTower.subgroup {0})).mp hinv (sharpTower.gen 0)
  have hD : sharpTower.derivOp {0} {0} sharpClass = -sharpClass := by
    rw [CyclicAbelianPrimeTower.derivOp_def, kolyvaginProdDerivOp_singleton, kolyvaginDerivOp_apply]
    change (∑ i ∈ Finset.range 2, i • ((sharpTower.gen 0 ^ i) • sharpClass)) = -sharpClass
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp [sharpGen0_smul_eq_neg]
  rw [show c.classAt {0} = sharpClass by simp [c], hD, smul_neg, sharpGen0_smul_eq_neg,
    neg_neg] at hfix
  have h2 : (2 : ℕ) • sharpClass = 0 := by rw [two_nsmul, ← add_neg_cancel sharpClass, ← hfix]
  have heq := congrArg (H1EquivOfSmulEqSelf (G := sharpTower.subgroup {0}) (M := ZMod 9)
    sharp_singleton_triv) h2
  rw [map_nsmul, sharpClass, AddEquiv.apply_symm_apply, map_zero] at heq
  have hval := congrArg
    (fun f : Additive (ContinuousMonoidHom (sharpTower.subgroup {0}) (Multiplicative (ZMod 9))) =>
      (Additive.toMul f) ⟨(Multiplicative.ofAdd (1 : ZMod 9), 1), ⟨fun _ => rfl, fun _ => rfl⟩⟩) heq
  exact (show (2 : ℕ) • (1 : ZMod 9) ≠ 0 by decide) (congrArg Multiplicative.toAdd hval)

end Witnesses

end PaperLib.KolyvaginCohomologySystem

end
