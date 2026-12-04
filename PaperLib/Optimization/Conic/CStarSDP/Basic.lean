module

public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# C*-Algebra Semidefinite Programs, Sum-of-Squares Cones, and Moment Matrix Relaxations

Reusable foundations for conic semidefinite programming on (possibly non-unital) complex
C*-algebras, finite-dimensional sum-of-squares inner approximations, the Gram-like lifting map
$\phi : \mathbb{C}^{n \times n} \to \mathcal{A}$, dual-quotient annihilator identifications,
and matrix SDP relaxations, proved under standard Lean axioms.

## Main definitions

- `PaperLib.Optimization.CStarSDP.posCone`: the positive cone
  $\mathcal{P}_+(\mathcal{A}) = \{a \in \mathcal{A} \mid 0 \le a\}$.
- `PaperLib.Optimization.CStarSDP.dualPosCone`: the algebraic dual positive cone
  $\mathcal{P}_+(\mathcal{A})^*$ of complex linear functionals
  $\omega : \mathcal{A} \to_{\mathbb{C}} \mathbb{C}$ satisfying $\omega(x x^*) \ge 0$ for all
  $x \in \mathcal{A}$.
- `PaperLib.Optimization.CStarSDP.Program`: a C*-SDP instance given by self-adjoint elements
  $F_0, F_1, \dots, F_m$ in $\mathcal{A}$ and real bounds $f_1, \dots, f_m$.
- `PaperLib.Optimization.CStarSDP.Program.IsFeasible`,
  `PaperLib.Optimization.CStarSDP.Program.IsOptimal`,
  `PaperLib.Optimization.CStarSDP.Program.val`,
  `PaperLib.Optimization.CStarSDP.Program.jnc`,
  `PaperLib.Optimization.CStarSDP.Program.dualFeasible`,
  `PaperLib.Optimization.CStarSDP.Program.dualVal`.
- `PaperLib.Optimization.CStarSDP.gramMap`:
  $\phi_\gamma : \mathbb{C}^{n \times n} \to_{\mathbb{C}} \mathcal{A}$,
  $M \mapsto \sum_{i, j} M_{i,j} \gamma_i \gamma_j^*$.
- `PaperLib.Optimization.CStarSDP.genSubspace`, `PaperLib.Optimization.CStarSDP.quadSubspace`,
  `PaperLib.Optimization.CStarSDP.sosCone`, `PaperLib.Optimization.CStarSDP.sosDualCone`,
  `PaperLib.Optimization.CStarSDP.quadSosDualCone`.
- `PaperLib.Optimization.CStarSDP.Program.relaxVal`,
  `PaperLib.Optimization.CStarSDP.momentMatrix`,
  `PaperLib.Optimization.CStarSDP.Program.matrixRelaxVal`.

## Main results

- `PaperLib.Optimization.CStarSDP.mem_posCone_iff_exists_mul_star`,
  `PaperLib.Optimization.CStarSDP.mem_dualPosCone_iff_forall_nonneg`,
  `PaperLib.Optimization.CStarSDP.continuous_of_mem_dualPosCone`: equivalence of positivity,
  squares $x x^*$, and automatic continuity of positive linear functionals.
- `PaperLib.Optimization.CStarSDP.Program.dualVal_le_val`: weak duality for C*-SDPs.
- `PaperLib.Optimization.CStarSDP.gramMap_posSemidef_nonneg`,
  `PaperLib.Optimization.CStarSDP.exists_posSemidef_gramMap_eq`,
  `PaperLib.Optimization.CStarSDP.sosCone_eq_image_posSemidef`: positivity of $\phi_\gamma$ on PSD
  matrices and characterization of $\Sigma_2(\gamma)$ as the image of PSD matrices.
- `PaperLib.Optimization.CStarSDP.Program.relaxVal_le_val`: outer sum-of-squares relaxation lower
  bound.
- `PaperLib.Optimization.CStarSDP.quadQuotEquiv`,
  `PaperLib.Optimization.CStarSDP.dualQuadEquivAnnihilator`,
  `PaperLib.Optimization.CStarSDP.trace_momentMatrix_mul`,
  `PaperLib.Optimization.CStarSDP.mem_quadSosDualCone_iff_posSemidef_momentMatrix`: quotient
  duality $Q^* \simeq_{\mathbb{C}} (\ker \phi_\gamma)^\perp$ and PSD moment-matrix
  characterization.
- `PaperLib.Optimization.CStarSDP.Program.matrixRelaxVal_eq_relaxVal`: equivalence between the
  abstract SOS-dual relaxation and the finite matrix SDP relaxation.

## References

- S. Pironio, M. Navascués, and A. Acín, *Convergent Relaxations of Polynomial Optimization
  Problems with Noncommuting Variables*, SIAM J. Optim. 20 (2010), 2157–2180,
  `doi:10.1137/090760155`.
- J. W. Helton, *Positive Noncommutative Polynomials Are Sums of Squares*, Ann. of Math. 156
  (2002), 675–694, `doi:10.2307/3597203`.
- J. B. Lasserre, *Global Optimization with Polynomials and the Problem of Moments*, SIAM J.
  Optim. 11 (2001), 796–817, `doi:10.1137/s1052623400366802`.
- P. A. Parrilo, *Semidefinite programming relaxations for semialgebraic problems*, Math. Program.
  96 (2003), 293–320, `doi:10.1007/s10107-003-0387-5`.
- K. R. Davidson, *C*-Algebras by Example*, Fields Inst. Monogr. 6, Amer. Math. Soc. (1996),
  `doi:10.1090/fim/006`.
- M. Takesaki, *Theory of Operator Algebras I*, Springer (1979),
  `doi:10.1007/978-1-4612-6188-9`.
- J. B. Lasserre, *Moments, Positive Polynomials and Their Applications*, Imperial College Press
  (2009), `doi:10.1142/p665`.
- G. Blekherman, P. A. Parrilo, and R. R. Thomas, *Semidefinite Optimization and Convex Algebraic
  Geometry*, MOS-SIAM Ser. Optim. 13, SIAM (2012), `doi:10.1137/1.9781611972290`.
-/

public section

open scoped ComplexOrder MatrixOrder BigOperators ComplexConjugate Matrix

namespace PaperLib.Optimization.CStarSDP

/-! ### Helper: Spectral Rank-One Decomposition of Complex PSD Matrices -/

private lemma posSemidef_eq_sum_vecMulVec {n : Type*} [Fintype n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    ∃ (ev : n → ℝ) (v : n → n → ℂ),
      (∀ k, 0 ≤ ev k) ∧
      M = ∑ k : n, (ev k : ℂ) • Matrix.vecMulVec (v k) (star (v k)) := by
  classical
  let U : Matrix n n ℂ := (hM.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  let ev : n → ℝ := hM.isHermitian.eigenvalues
  refine ⟨ev, fun k i ↦ U i k, hM.eigenvalues_nonneg, ?_⟩
  ext i j
  conv_lhs => rw [hM.isHermitian.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Function.comp_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner :
      (∑ x : n, U i x * if x = k then (ev x : ℂ) else 0) = U i k * (ev k : ℂ) := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro x _ hxk
      simp [hxk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hstar : (star (hM.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) k j = star (U j k) := by
    simp [U, Matrix.star_apply]
  change (∑ x : n, U i x * if x = k then (ev x : ℂ) else 0) *
      (star (hM.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) k j =
    (ev k : ℂ) * (U i k * star (U j k))
  rw [hinner, hstar]
  ring

private lemma complex_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) := by
  rw [Complex.nonneg_iff]
  exact ⟨by simpa using hr, by simp⟩

private lemma complex_ofReal_le_ofReal {a b : ℝ} : (a : ℂ) ≤ (b : ℂ) ↔ a ≤ b := by
  rw [Complex.le_def]
  simp

private lemma complex_coe_smul_eq {A : Type*} [NonUnitalCStarAlgebra A] (r : ℝ) (a : A) :
    (r : ℂ) • a = r • a :=
  Complex.coe_smul r a

/-! ### Positive Cones and Dual Cones in C*-Algebras -/

section PosConeBasic

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]

variable (A) in
/-- The positive cone $\mathcal{P}_+(\mathcal{A}) = \{a \in \mathcal{A} \mid 0 \le a\}$ of a
C*-algebra $\mathcal{A}$. -/
def posCone : Set A :=
  {a : A | 0 ≤ a}

/-- Definitional characterization of `PaperLib.Optimization.CStarSDP.posCone`. -/
lemma posCone_def : posCone A = {a : A | 0 ≤ a} := by rfl

/-- Membership in `PaperLib.Optimization.CStarSDP.posCone A` is nonnegativity `0 ≤ a`. -/
@[simp, grind =]
lemma mem_posCone_iff {a : A} : a ∈ posCone A ↔ 0 ≤ a := by rfl

/-- Zero belongs to `PaperLib.Optimization.CStarSDP.posCone A`. -/
theorem zero_mem_posCone : (0 : A) ∈ posCone A := le_rfl

end PosConeBasic

section PosConeOrdered

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- An element of a C*-algebra is positive if and only if it has the form $x x^*$. -/
theorem mem_posCone_iff_exists_mul_star {a : A} :
    a ∈ posCone A ↔ ∃ x : A, a = x * star x := by
  rw [mem_posCone_iff]
  constructor
  · intro ha
    refine ⟨CFC.sqrt a, ?_⟩
    have hsa : IsSelfAdjoint (CFC.sqrt a) := (CFC.sqrt_nonneg a).isSelfAdjoint
    rw [hsa.star_eq, CFC.sqrt_mul_sqrt_self a]
  · rintro ⟨x, rfl⟩
    exact mul_star_self_nonneg x

/-- An element of a C*-algebra is positive if and only if it has the form $x^* x$. -/
theorem mem_posCone_iff_exists_star_mul {a : A} :
    a ∈ posCone A ↔ ∃ x : A, a = star x * x :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self

/-- `PaperLib.Optimization.CStarSDP.posCone A` is closed under addition. -/
theorem add_mem_posCone {a b : A} (ha : a ∈ posCone A) (hb : b ∈ posCone A) :
    a + b ∈ posCone A :=
  add_nonneg ha hb

/-- `PaperLib.Optimization.CStarSDP.posCone A` is closed under multiplication by nonnegative real
scalars. -/
theorem smul_mem_posCone {c : ℝ} (hc : 0 ≤ c) {a : A} (ha : a ∈ posCone A) :
    c • a ∈ posCone A :=
  smul_nonneg hc ha

/-- `PaperLib.Optimization.CStarSDP.posCone A` is a convex subset of `A` over `ℝ`. -/
theorem convex_posCone : Convex ℝ (posCone A) :=
  fun _ hx _ hy _ _ ha hb _ ↦ add_nonneg (smul_nonneg ha hx) (smul_nonneg hb hy)

/-- `PaperLib.Optimization.CStarSDP.posCone A` is topologically closed in `A`. -/
theorem isClosed_posCone : IsClosed (posCone A) :=
  isClosed_Ici

end PosConeOrdered

section DualConeBasic

variable {A : Type*} [NonUnitalCStarAlgebra A]

variable (A) in
/-- The dual positive cone $\mathcal{P}_+(\mathcal{A})^*$ of a C*-algebra $\mathcal{A}$,
consisting of all $\mathbb{C}$-linear functionals $\omega : \mathcal{A} \to_{\mathbb{C}} \mathbb{C}$
with $\omega(x x^*) \ge 0$ for all $x \in \mathcal{A}$. -/
def dualPosCone : Set (A →ₗ[ℂ] ℂ) :=
  {ω : A →ₗ[ℂ] ℂ | ∀ x : A, 0 ≤ ω (x * star x)}

/-- Definitional characterization of `PaperLib.Optimization.CStarSDP.dualPosCone`. -/
lemma dualPosCone_def :
    dualPosCone A = {ω : A →ₗ[ℂ] ℂ | ∀ x : A, 0 ≤ ω (x * star x)} := by rfl

/-- Membership in `PaperLib.Optimization.CStarSDP.dualPosCone A` means nonnegativity on all
elements `x * star x`. -/
@[grind =]
lemma mem_dualPosCone_iff {ω : A →ₗ[ℂ] ℂ} :
    ω ∈ dualPosCone A ↔ ∀ x : A, 0 ≤ ω (x * star x) := by rfl

/-- Zero belongs to `PaperLib.Optimization.CStarSDP.dualPosCone A`. -/
theorem zero_mem_dualPosCone : (0 : A →ₗ[ℂ] ℂ) ∈ dualPosCone A :=
  fun _ ↦ le_rfl

/-- `PaperLib.Optimization.CStarSDP.dualPosCone A` is closed under addition. -/
theorem add_mem_dualPosCone {ω₁ ω₂ : A →ₗ[ℂ] ℂ}
    (h₁ : ω₁ ∈ dualPosCone A) (h₂ : ω₂ ∈ dualPosCone A) :
    ω₁ + ω₂ ∈ dualPosCone A :=
  fun x ↦ add_nonneg (h₁ x) (h₂ x)

/-- `PaperLib.Optimization.CStarSDP.dualPosCone A` is closed under nonnegative real scalar
multiplication. -/
theorem smul_mem_dualPosCone {c : ℝ} (hc : 0 ≤ c) {ω : A →ₗ[ℂ] ℂ} (hω : ω ∈ dualPosCone A) :
    c • ω ∈ dualPosCone A := by
  intro x
  change 0 ≤ (c : ℂ) * ω (x * star x)
  exact mul_nonneg (complex_ofReal_nonneg hc) (hω x)

/-- `PaperLib.Optimization.CStarSDP.dualPosCone A` is convex over `ℝ`. -/
theorem convex_dualPosCone : Convex ℝ (dualPosCone A) :=
  fun _ h₁ _ h₂ _ _ ha hb _ ↦
    add_mem_dualPosCone (smul_mem_dualPosCone ha h₁) (smul_mem_dualPosCone hb h₂)

end DualConeBasic

section DualConeOrdered

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A complex linear functional belongs to `dualPosCone A` iff it is nonnegative on `posCone A`. -/
theorem mem_dualPosCone_iff_forall_nonneg {ω : A →ₗ[ℂ] ℂ} :
    ω ∈ dualPosCone A ↔ ∀ a : A, 0 ≤ a → 0 ≤ ω a := by
  constructor
  · intro h a ha
    obtain ⟨x, rfl⟩ := mem_posCone_iff_exists_mul_star.mp ha
    exact h x
  · intro h x
    exact h (x * star x) (mul_star_self_nonneg x)

/-- Every functional in `dualPosCone A` is real-valued on self-adjoint elements. -/
theorem im_apply_eq_zero_of_mem_dualPosCone {ω : A →ₗ[ℂ] ℂ} (hω : ω ∈ dualPosCone A)
    {a : A} (ha : IsSelfAdjoint a) : (ω a).im = 0 := by
  have hpos : ∀ b : A, 0 ≤ b → 0 ≤ ω b := mem_dualPosCone_iff_forall_nonneg.mp hω
  have hdecomp : a = a⁺ - a⁻ := (CFC.posPart_sub_negPart a ha).symm
  rw [hdecomp, map_sub, Complex.sub_im]
  have hp : (ω a⁺).im = 0 :=
    (Complex.nonneg_iff.mp (hpos _ (CFC.posPart_nonneg a))).2.symm
  have hn : (ω a⁻).im = 0 :=
    (Complex.nonneg_iff.mp (hpos _ (CFC.negPart_nonneg a))).2.symm
  simp [hp, hn]

/-- For a positive functional `ω ∈ dualPosCone A` and a self-adjoint element `a`, `ω a` equals
the complex coercion of `(ω a).re`. -/
theorem ofReal_re_apply_of_mem_dualPosCone {ω : A →ₗ[ℂ] ℂ} (hω : ω ∈ dualPosCone A)
    {a : A} (ha : IsSelfAdjoint a) : ((ω a).re : ℂ) = ω a := by
  apply Complex.ext
  · simp
  · simp [im_apply_eq_zero_of_mem_dualPosCone hω ha]

/-- Every functional in `dualPosCone A` induces a bundled `PositiveLinearMap` `A →ₚ[ℂ] ℂ`
(and is hence automatically bounded/continuous on `A`). -/
def toPositiveLinearMap {ω : A →ₗ[ℂ] ℂ} (hω : ω ∈ dualPosCone A) : A →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ ω fun _ ha ↦ mem_dualPosCone_iff_forall_nonneg.mp hω _ ha

/-- Evaluation of `PaperLib.Optimization.CStarSDP.toPositiveLinearMap`. -/
@[simp, grind =]
lemma toPositiveLinearMap_apply {ω : A →ₗ[ℂ] ℂ} (hω : ω ∈ dualPosCone A) (a : A) :
    toPositiveLinearMap hω a = ω a := by rfl

/-- Every functional in `dualPosCone A` is automatically continuous on `A`. -/
theorem continuous_of_mem_dualPosCone {ω : A →ₗ[ℂ] ℂ} (hω : ω ∈ dualPosCone A) :
    Continuous ω :=
  map_continuous (toPositiveLinearMap hω)

end DualConeOrdered

/-! ### C*-Algebra Semidefinite Programs and Joint Numerical Cone -/

/-- A C*-algebra semidefinite program ($\mathcal{C}^\star$-SDP) on `A` indexed by a constraint
type `ι`: minimize $\omega(F_0)$ over $\omega \in \mathcal{P}_+(\mathcal{A})^*$ subject to
$\omega(F_i) \le f_i$ for all $i \in \iota$, where $F_0$ and each $F_i$ are self-adjoint. -/
structure Program (A : Type*) (ι : Type*) [Star A] where
  /-- The self-adjoint objective element $F_0 \in \mathcal{A}$. -/
  obj : A
  /-- Self-adjointness of the objective element $F_0$. -/
  isSelfAdjoint_obj : IsSelfAdjoint obj
  /-- The family of self-adjoint constraint elements $F_i \in \mathcal{A}$. -/
  constr : ι → A
  /-- Self-adjointness of every constraint element $F_i$. -/
  isSelfAdjoint_constr : ∀ i, IsSelfAdjoint (constr i)
  /-- The real upper bounds $f_i \in \mathbb{R}$ for the inequality constraints. -/
  rhs : ι → ℝ

namespace Program

section Basic

variable {A : Type*} [NonUnitalCStarAlgebra A]
variable {ι : Type*} (P : Program A ι)

/-- The subspace $\mathcal{F} \subseteq \mathcal{A}$ spanned by the objective $F_0$ and all
constraint elements $F_i$. -/
def observableSubspace : Submodule ℂ A :=
  Submodule.span ℂ ({P.obj} ∪ Set.range P.constr)

/-- Definitional formula for `Program.observableSubspace`. -/
lemma observableSubspace_def :
    P.observableSubspace = Submodule.span ℂ ({P.obj} ∪ Set.range P.constr) := by rfl

/-- The objective $F_0$ lies in `P.observableSubspace`. -/
theorem obj_mem_observableSubspace : P.obj ∈ P.observableSubspace :=
  Submodule.subset_span (Set.mem_union_left _ rfl)

/-- Every constraint element $F_i$ lies in `P.observableSubspace`. -/
theorem constr_mem_observableSubspace (i : ι) : P.constr i ∈ P.observableSubspace :=
  Submodule.subset_span (Set.mem_union_right _ ⟨i, rfl⟩)

/-- A functional $\omega : \mathcal{A} \to_{\mathbb{C}} \mathbb{C}$ is primal-feasible for `P`
if $\omega \in \mathcal{P}_+(\mathcal{A})^*$ and $\mathrm{Re} \omega(F_i) \le f_i$
for all $i \in \iota$. -/
def IsFeasible (ω : A →ₗ[ℂ] ℂ) : Prop :=
  ω ∈ dualPosCone A ∧ ∀ i, (ω (P.constr i)).re ≤ P.rhs i

/-- Definitional characterization of `Program.IsFeasible`. -/
@[grind =]
lemma isFeasible_iff {ω : A →ₗ[ℂ] ℂ} :
    P.IsFeasible ω ↔ ω ∈ dualPosCone A ∧ ∀ i, (ω (P.constr i)).re ≤ P.rhs i := by rfl

/-- A C*-SDP is feasible if it admits at least one feasible positive linear functional. -/
def Feasible : Prop :=
  ∃ ω, P.IsFeasible ω

/-- Definitional characterization of `Program.Feasible`. -/
lemma feasible_def : P.Feasible ↔ ∃ ω, P.IsFeasible ω := by rfl

/-- A functional `ω₀` is an optimal solution of `P` if it is feasible and minimizes
$\mathrm{Re} \omega(F_0)$ over all feasible functionals `ω`. -/
def IsOptimal (ω₀ : A →ₗ[ℂ] ℂ) : Prop :=
  P.IsFeasible ω₀ ∧ ∀ ω, P.IsFeasible ω → (ω₀ P.obj).re ≤ (ω P.obj).re

/-- Definitional characterization of `Program.IsOptimal`. -/
@[grind =]
lemma isOptimal_iff {ω₀ : A →ₗ[ℂ] ℂ} :
    P.IsOptimal ω₀ ↔
      P.IsFeasible ω₀ ∧ ∀ ω, P.IsFeasible ω → (ω₀ P.obj).re ≤ (ω P.obj).re := by rfl

/-- The extended-real optimal value of a C*-SDP `P`:
$\inf \{\mathrm{Re} \omega(F_0) \mid \omega \text{ feasible for } P\} \in [-\infty, \infty]$.
Equals `⊤` when `P` is infeasible and `⊥` when `P` is unbounded below. -/
noncomputable def val : EReal :=
  sInf ((fun ω : A →ₗ[ℂ] ℂ ↦ ((ω P.obj).re : EReal)) '' {ω | P.IsFeasible ω})

/-- Definitional formula for `Program.val`. -/
lemma val_def :
    P.val =
      sInf ((fun ω : A →ₗ[ℂ] ℂ ↦ ((ω P.obj).re : EReal)) '' {ω | P.IsFeasible ω}) := by rfl

/-- The optimal value `P.val` is at most `(ω P.obj).re` for every feasible `ω`. -/
theorem val_le_of_isFeasible {ω : A →ₗ[ℂ] ℂ} (hω : P.IsFeasible ω) :
    P.val ≤ ((ω P.obj).re : EReal) :=
  sInf_le ⟨ω, hω, rfl⟩

/-- If `ω₀` is optimal for `P`, then `P.val = (ω₀ P.obj).re`. -/
theorem val_eq_of_isOptimal {ω₀ : A →ₗ[ℂ] ℂ} (hω₀ : P.IsOptimal ω₀) :
    P.val = ((ω₀ P.obj).re : EReal) := by
  apply le_antisymm (P.val_le_of_isFeasible hω₀.1)
  refine le_sInf ?_
  rintro _ ⟨ω, hω, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (hω₀.2 ω hω)

/-- The restricted dual positive cone $\mathcal{F}_+^* = \mathcal{P}_+(\mathcal{A})^*|_{\mathcal{F}}
\subseteq \mathcal{F}^*$. -/
def restrictedDualCone : Set (P.observableSubspace →ₗ[ℂ] ℂ) :=
  (fun ω : A →ₗ[ℂ] ℂ ↦ ω.domRestrict P.observableSubspace) '' dualPosCone A

/-- Definitional formula for `Program.restrictedDualCone`. -/
lemma restrictedDualCone_def :
    P.restrictedDualCone =
      (fun ω : A →ₗ[ℂ] ℂ ↦ ω.domRestrict P.observableSubspace) '' dualPosCone A := by rfl

/-- The optimal value computed over `P.restrictedDualCone` equals `P.val`. -/
theorem val_eq_restricted :
    P.val = sInf ((fun ψ : P.observableSubspace →ₗ[ℂ] ℂ ↦
      ((ψ ⟨P.obj, P.obj_mem_observableSubspace⟩).re : EReal)) ''
      {ψ ∈ P.restrictedDualCone |
        ∀ i, (ψ ⟨P.constr i, P.constr_mem_observableSubspace i⟩).re ≤ P.rhs i}) := by
  rw [val_def]
  congr 1
  ext r
  constructor
  · rintro ⟨ω, ⟨hω, hle⟩, rfl⟩
    exact ⟨ω.domRestrict P.observableSubspace, ⟨⟨ω, hω, rfl⟩, hle⟩, rfl⟩
  · rintro ⟨ψ, ⟨⟨ω, hω, rfl⟩, hle⟩, rfl⟩
    exact ⟨ω, ⟨hω, hle⟩, rfl⟩

/-- The joint numerical cone $\mathrm{JNC}_{\vec{F}}$ of a C*-SDP `P`:
$\{(\mathrm{Re} \omega(F_0), (\mathrm{Re} \omega(F_i))_{i \in \iota}) \mid
\omega \in \mathcal{P}_+(\mathcal{A})^*\} \subseteq \mathbb{R} \times (\iota \to \mathbb{R})$. -/
def jnc : Set (ℝ × (ι → ℝ)) :=
  {y | ∃ ω ∈ dualPosCone A, y = ((ω P.obj).re, fun i ↦ (ω (P.constr i)).re)}

/-- Definitional formula for `Program.jnc`. -/
lemma jnc_def :
    P.jnc = {y | ∃ ω ∈ dualPosCone A, y = ((ω P.obj).re, fun i ↦ (ω (P.constr i)).re)} := by rfl

/-- Membership in `Program.jnc`. -/
@[grind =]
lemma mem_jnc_iff {y : ℝ × (ι → ℝ)} :
    y ∈ P.jnc ↔
      ∃ ω ∈ dualPosCone A, y = ((ω P.obj).re, fun i ↦ (ω (P.constr i)).re) := by rfl

/-- Zero belongs to `Program.jnc`. -/
theorem zero_mem_jnc : (0 : ℝ × (ι → ℝ)) ∈ P.jnc :=
  ⟨0, zero_mem_dualPosCone, by ext <;> simp⟩

/-- `Program.jnc` is closed under addition. -/
theorem add_mem_jnc {y₁ y₂ : ℝ × (ι → ℝ)} (h₁ : y₁ ∈ P.jnc) (h₂ : y₂ ∈ P.jnc) :
    y₁ + y₂ ∈ P.jnc := by
  rcases h₁ with ⟨ω₁, hω₁, rfl⟩
  rcases h₂ with ⟨ω₂, hω₂, rfl⟩
  exact ⟨ω₁ + ω₂, add_mem_dualPosCone hω₁ hω₂, by ext <;> simp⟩

/-- `Program.jnc` is closed under nonnegative real scaling. -/
theorem smul_mem_jnc {c : ℝ} (hc : 0 ≤ c) {y : ℝ × (ι → ℝ)} (hy : y ∈ P.jnc) :
    c • y ∈ P.jnc := by
  rcases hy with ⟨ω, hω, rfl⟩
  refine ⟨c • ω, smul_mem_dualPosCone hc hω, ?_⟩
  ext <;> simp [Complex.real_smul]

/-- `Program.jnc` is convex over `ℝ`. -/
theorem convex_jnc : Convex ℝ P.jnc :=
  fun _ h₁ _ h₂ _ _ ha hb _ ↦ add_mem_jnc P (smul_mem_jnc P ha h₁) (smul_mem_jnc P hb h₂)

/-- The C*-SDP optimal value `P.val` equals the conic program over the joint numerical cone
`P.jnc`: $\inf \{y_0 \mid (y_0, y') \in \mathrm{JNC}_{\vec{F}},\ \forall i,\, y'_i \le f_i\}$. -/
theorem val_eq_jnc :
    P.val = sInf ((fun y : ℝ × (ι → ℝ) ↦ (y.1 : EReal)) ''
      {y ∈ P.jnc | ∀ i, y.2 i ≤ P.rhs i}) := by
  rw [val_def]
  congr 1
  ext r
  constructor
  · rintro ⟨ω, ⟨hω, hle⟩, rfl⟩
    exact ⟨((ω P.obj).re, fun i ↦ (ω (P.constr i)).re), ⟨⟨ω, hω, rfl⟩, hle⟩, rfl⟩
  · rintro ⟨y, ⟨⟨ω, hω, rfl⟩, hle⟩, rfl⟩
    exact ⟨ω, ⟨hω, hle⟩, rfl⟩

end Basic

section DualDef

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
variable {ι : Type*} (P : Program A ι)

/-- The dual feasible set of a C*-SDP `P`: nonpositive multipliers $\mu : \iota \to \mathbb{R}$
with $F_0 - \sum_i \mu_i F_i \in \mathcal{P}_+(\mathcal{A})$, giving lower bounds
$\sum_i f_i \mu_i \le \mathrm{Re} \omega(F_0)$ on every primal feasible functional. -/
def dualFeasible [Fintype ι] : Set (ι → ℝ) :=
  {μ : ι → ℝ | (∀ i, μ i ≤ 0) ∧ P.obj - ∑ i, (μ i : ℂ) • P.constr i ∈ posCone A}

/-- Definitional characterization of `Program.dualFeasible`. -/
lemma dualFeasible_def [Fintype ι] :
    P.dualFeasible =
      {μ : ι → ℝ | (∀ i, μ i ≤ 0) ∧ P.obj - ∑ i, (μ i : ℂ) • P.constr i ∈ posCone A} := by rfl

/-- Membership in `Program.dualFeasible`. -/
@[grind =]
lemma mem_dualFeasible_iff [Fintype ι] {μ : ι → ℝ} :
    μ ∈ P.dualFeasible ↔
      (∀ i, μ i ≤ 0) ∧ P.obj - ∑ i, (μ i : ℂ) • P.constr i ∈ posCone A := by rfl

/-- The dual optimal value of `P`:
$\sup \{\sum_i f_i \mu_i \mid \mu \in \mathrm{dualFeasible}(P)\} \in [-\infty, \infty]$. -/
noncomputable def dualVal [Fintype ι] : EReal :=
  sSup ((fun μ : ι → ℝ ↦ ((∑ i, P.rhs i * μ i : ℝ) : EReal)) '' P.dualFeasible)

/-- Definitional formula for `Program.dualVal`. -/
lemma dualVal_def [Fintype ι] :
    P.dualVal =
      sSup ((fun μ : ι → ℝ ↦ ((∑ i, P.rhs i * μ i : ℝ) : EReal)) '' P.dualFeasible) := by rfl

end DualDef

section Ordered

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {ι : Type*} (P : Program A ι)

/-- For a feasible functional `ω`, the complex inequality `ω (P.constr i) ≤ P.rhs i` holds. -/
theorem isFeasible_iff_complex {ω : A →ₗ[ℂ] ℂ} :
    P.IsFeasible ω ↔ ω ∈ dualPosCone A ∧ ∀ i, ω (P.constr i) ≤ (P.rhs i : ℂ) := by
  refine and_congr_right fun hω ↦ forall_congr' fun i ↦ ?_
  rw [← ofReal_re_apply_of_mem_dualPosCone hω (P.isSelfAdjoint_constr i), complex_ofReal_le_ofReal]
  simp

/-- Weak duality for C*-SDPs: every dual feasible multiplier $\mu$ yields a lower bound
$\sum_i f_i \mu_i \le \mathrm{Re} \omega(F_0)$ for every primal feasible $\omega$. -/
theorem sum_rhs_mul_le_of_isFeasible [Fintype ι] {ω : A →ₗ[ℂ] ℂ} {μ : ι → ℝ}
    (hω : P.IsFeasible ω) (hμ : μ ∈ P.dualFeasible) :
    ∑ i, P.rhs i * μ i ≤ (ω P.obj).re := by
  have hpos : 0 ≤ ω (P.obj - ∑ i, (μ i : ℂ) • P.constr i) :=
    mem_dualPosCone_iff_forall_nonneg.mp hω.1 _ hμ.2
  have hre : 0 ≤ (ω (P.obj - ∑ i, (μ i : ℂ) • P.constr i)).re := (Complex.nonneg_iff.mp hpos).1
  rw [map_sub, map_sum, Complex.sub_re, Complex.re_sum] at hre
  have hterm : ∀ i, (ω ((μ i : ℂ) • P.constr i)).re = μ i * (ω (P.constr i)).re := fun i ↦ by
    rw [map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  simp_rw [hterm] at hre
  have hsum : ∑ i, P.rhs i * μ i ≤ ∑ i, μ i * (ω (P.constr i)).re := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_comm (P.rhs i) (μ i)]
    exact mul_le_mul_of_nonpos_left (hω.2 i) (hμ.1 i)
  linarith

/-- Weak duality for C*-SDPs at the optimal-value level: `P.dualVal ≤ P.val`. -/
theorem dualVal_le_val [Fintype ι] : P.dualVal ≤ P.val := by
  rw [dualVal_def, val_def]
  refine sSup_le ?_
  rintro _ ⟨μ, hμ, rfl⟩
  refine le_sInf ?_
  rintro _ ⟨ω, hω, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (P.sum_rhs_mul_le_of_isFeasible hω hμ)

end Ordered

end Program

/-! ### Gram Lifting Map and Sum-of-Squares Cones -/

section SubspacesAndSos

variable {A : Type*} [NonUnitalCStarAlgebra A]
variable {n : Type*}

/-- The linear span $V_\gamma = \mathrm{span}_{\mathbb{C}}(\{\gamma_i\}) \subseteq \mathcal{A}$. -/
def genSubspace (γ : n → A) : Submodule ℂ A :=
  Submodule.span ℂ (Set.range γ)

/-- Definitional formula for `PaperLib.Optimization.CStarSDP.genSubspace`. -/
lemma genSubspace_def (γ : n → A) :
    genSubspace γ = Submodule.span ℂ (Set.range γ) := by rfl

/-- Every generator `γ i` lies in `PaperLib.Optimization.CStarSDP.genSubspace γ`. -/
theorem apply_mem_genSubspace (γ : n → A) (i : n) : γ i ∈ genSubspace γ := by
  exact Submodule.subset_span ⟨i, rfl⟩

/-- The sum-of-squares cone $\Sigma_2(\gamma) = \mathrm{conv}\{v v^* \mid v \in V_\gamma\}
\subseteq \mathcal{A}$. -/
noncomputable def sosCone (γ : n → A) : Set A :=
  convexHull ℝ {x : A | ∃ v ∈ genSubspace γ, x = v * star v}

/-- Definitional formula for `PaperLib.Optimization.CStarSDP.sosCone`. -/
lemma sosCone_def (γ : n → A) :
    sosCone γ = convexHull ℝ {x : A | ∃ v ∈ genSubspace γ, x = v * star v} := by rfl

/-- Every square $v v^*$ with $v \in V_\gamma$ belongs to `sosCone γ`. -/
theorem mul_star_mem_sosCone (γ : n → A) {v : A} (hv : v ∈ genSubspace γ) :
    v * star v ∈ sosCone γ :=
  subset_convexHull ℝ _ ⟨v, hv, rfl⟩

/-- `sosCone γ` is convex over `ℝ`. -/
theorem convex_sosCone (γ : n → A) : Convex ℝ (sosCone γ) :=
  convex_convexHull ℝ _

/-- `sosCone γ` contains zero. -/
theorem zero_mem_sosCone (γ : n → A) : (0 : A) ∈ sosCone γ := by
  have h := mul_star_mem_sosCone γ (Submodule.zero_mem (genSubspace γ))
  simpa using h

/-- `sosCone γ` is closed under nonnegative real scalar multiplication. -/
theorem smul_mem_sosCone (γ : n → A) {c : ℝ} (hc : 0 ≤ c) {x : A} (hx : x ∈ sosCone γ) :
    c • x ∈ sosCone γ := by
  let S : Set A := {z : A | ∃ v ∈ genSubspace γ, z = v * star v}
  have hS : (LinearMap.lsmul ℝ A c) '' S ⊆ S := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨(Real.sqrt c : ℂ) • v, Submodule.smul_mem _ _ hv, ?_⟩
    change c • (v * star v) = ((Real.sqrt c : ℂ) • v) * star ((Real.sqrt c : ℂ) • v)
    rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hc, complex_coe_smul_eq]
  have himg : c • x ∈ (LinearMap.lsmul ℝ A c) '' convexHull ℝ S := ⟨x, hx, rfl⟩
  rw [LinearMap.image_convexHull] at himg
  exact convexHull_mono hS himg

/-- `sosCone γ` is closed under addition. -/
theorem add_mem_sosCone (γ : n → A) {x y : A} (hx : x ∈ sosCone γ) (hy : y ∈ sosCone γ) :
    x + y ∈ sosCone γ := by
  have hhalf : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ sosCone γ :=
    (convex_sosCone γ) hx hy (by norm_num) (by norm_num) (by norm_num)
  have h2 := smul_mem_sosCone γ (by norm_num : (0 : ℝ) ≤ 2) hhalf
  simpa [smul_add, smul_smul] using h2

/-- The dual cone of $\Sigma_2(\gamma)$ on `A`: linear functionals $\omega : \mathcal{A}
\to_{\mathbb{C}} \mathbb{C}$ that are nonnegative on $\Sigma_2(\gamma)$. -/
def sosDualCone (γ : n → A) : Set (A →ₗ[ℂ] ℂ) :=
  {ω : A →ₗ[ℂ] ℂ | ∀ x ∈ sosCone γ, 0 ≤ ω x}

/-- Definitional formula for `PaperLib.Optimization.CStarSDP.sosDualCone`. -/
lemma sosDualCone_def (γ : n → A) :
    sosDualCone γ = {ω : A →ₗ[ℂ] ℂ | ∀ x ∈ sosCone γ, 0 ≤ ω x} := by rfl

/-- Membership in `PaperLib.Optimization.CStarSDP.sosDualCone`. -/
@[grind =]
lemma mem_sosDualCone_iff {γ : n → A} {ω : A →ₗ[ℂ] ℂ} :
    ω ∈ sosDualCone γ ↔ ∀ x ∈ sosCone γ, 0 ≤ ω x := by rfl

/-- Monotonicity of `sosCone` under enlarging the spanning subspace. -/
theorem sosCone_mono {m : Type*} {γ : n → A} {δ : m → A}
    (h : genSubspace γ ≤ genSubspace δ) :
    sosCone γ ⊆ sosCone δ :=
  convexHull_mono fun _ ⟨v, hv, hx⟩ ↦ ⟨v, h hv, hx⟩

/-- Antitonicity of `sosDualCone` under enlarging the spanning subspace. -/
theorem sosDualCone_anti {m : Type*} {γ : n → A} {δ : m → A}
    (h : genSubspace γ ≤ genSubspace δ) :
    sosDualCone δ ⊆ sosDualCone γ :=
  fun _ hω _ hx ↦ hω _ (sosCone_mono h hx)

/-- `sosCone γ` is an inner approximation of `posCone A`: $\Sigma_2(\gamma) \subseteq
\mathcal{P}_+(\mathcal{A})$. -/
theorem sosCone_subset_posCone [PartialOrder A] [StarOrderedRing A] (γ : n → A) :
    sosCone γ ⊆ posCone A := by
  refine convexHull_min ?_ convex_posCone
  rintro _ ⟨v, _, rfl⟩
  exact mul_star_self_nonneg v

/-- Outer approximation of dual cones: $\mathcal{P}_+(\mathcal{A})^* \subseteq
\Sigma_2(\gamma)^*$. -/
theorem dualPosCone_subset_sosDualCone [PartialOrder A] [StarOrderedRing A] (γ : n → A) :
    dualPosCone A ⊆ sosDualCone γ :=
  fun _ hω _ hx ↦ mem_dualPosCone_iff_forall_nonneg.mp hω _ (sosCone_subset_posCone γ hx)

end SubspacesAndSos

section GramMap

variable {A : Type*} [NonUnitalCStarAlgebra A]
variable {n : Type*} [Fintype n]

/-- Given a finite family $\gamma : n \to \mathcal{A}$, the Gram lifting linear map
$\phi_\gamma : \mathbb{C}^{n \times n} \to_{\mathbb{C}} \mathcal{A}$ sending
$M \mapsto \sum_{i, j} M_{i,j} \gamma_i \gamma_j^*$. -/
def gramMap (γ : n → A) : Matrix n n ℂ →ₗ[ℂ] A where
  toFun M := ∑ i, ∑ j, M i j • (γ i * star (γ j))
  map_add' M N := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]

/-- Definitional formula for `PaperLib.Optimization.CStarSDP.gramMap`. -/
lemma gramMap_def (γ : n → A) (M : Matrix n n ℂ) :
    gramMap γ M = ∑ i, ∑ j, M i j • (γ i * star (γ j)) := by rfl

/-- Evaluation of `PaperLib.Optimization.CStarSDP.gramMap`. -/
@[grind =]
lemma gramMap_apply (γ : n → A) (M : Matrix n n ℂ) :
    gramMap γ M = ∑ i, ∑ j, M i j • (γ i * star (γ j)) := by rfl

/-- `gramMap γ` evaluated on a matrix unit `Matrix.single i j (1 : ℂ)` equals
$\gamma_i \gamma_j^*$. -/
theorem gramMap_single [DecidableEq n] (γ : n → A) (i j : n) :
    gramMap γ (Matrix.single i j (1 : ℂ)) = γ i * star (γ j) := by
  rw [gramMap_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [Matrix.single]
    · intro b _ hbj
      simp [Matrix.single, Ne.symm hbj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro a _ hai
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [Matrix.single, Ne.symm hai]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- On a rank-one outer product `Matrix.vecMulVec c (star c)`, `gramMap γ` equals
$(\sum_i c_i \gamma_i)(\sum_j c_j \gamma_j)^*$. -/
theorem gramMap_vecMulVec_self_star (γ : n → A) (c : n → ℂ) :
    gramMap γ (Matrix.vecMulVec c (star c)) =
      (∑ i, c i • γ i) * star (∑ j, c j • γ j) := by
  rw [gramMap_apply, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, star_smul, smul_mul_assoc,
    mul_smul_comm, smul_smul, mul_comm (c i) (star (c j))]

/-- **Fundamental Lemma (positivity)**: For any finite family $\gamma : n \to \mathcal{A}$ in a
C*-algebra, $\phi_\gamma$ maps every positive semidefinite matrix $M \succeq 0$ to a positive
element $\phi_\gamma(M) \in \mathcal{P}_+(\mathcal{A})$. -/
theorem gramMap_posSemidef_nonneg [PartialOrder A] [StarOrderedRing A]
    (γ : n → A) {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    0 ≤ gramMap γ M := by
  obtain ⟨ev, v, hev, rfl⟩ := posSemidef_eq_sum_vecMulVec hM
  rw [map_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [map_smul, gramMap_vecMulVec_self_star, complex_coe_smul_eq]
  exact smul_nonneg (hev k) (mul_star_self_nonneg _)

/-- `gramMap γ` is a `PositiveLinearMap` from `(Matrix n n ℂ)` (with the Loewner order) to `A`. -/
noncomputable def gramPositiveLinearMap [PartialOrder A] [StarOrderedRing A] (γ : n → A) :
    Matrix n n ℂ →ₚ[ℂ] A :=
  PositiveLinearMap.mk₀ (gramMap γ) fun _ hM ↦
    gramMap_posSemidef_nonneg γ (Matrix.nonneg_iff_posSemidef.mp hM)

/-- Evaluation of `PaperLib.Optimization.CStarSDP.gramPositiveLinearMap`. -/
@[simp, grind =]
lemma gramPositiveLinearMap_apply [PartialOrder A] [StarOrderedRing A]
    (γ : n → A) (M : Matrix n n ℂ) :
    gramPositiveLinearMap γ M = gramMap γ M := by rfl

/-- `gramMap γ` preserves adjoints: $\phi_\gamma(M^*) = \phi_\gamma(M)^*$. -/
theorem gramMap_conjTranspose (γ : n → A) (M : Matrix n n ℂ) :
    gramMap γ Mᴴ = star (gramMap γ M) := by
  rw [gramMap_apply, gramMap_apply, star_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.conjTranspose_apply, star_smul, star_mul, star_star]

/-- If `M` is Hermitian, then `gramMap γ M` is self-adjoint. -/
theorem isSelfAdjoint_gramMap_of_isHermitian (γ : n → A) {M : Matrix n n ℂ}
    (hM : M.IsHermitian) : IsSelfAdjoint (gramMap γ M) := by
  change star (gramMap γ M) = gramMap γ M
  rw [← gramMap_conjTranspose, hM.eq]

/-- **Fundamental Lemma (lifting squares)**: For any $y \in \mathrm{span}_{\mathbb{C}}(\gamma)$,
there exists a positive semidefinite matrix $M \succeq 0$ such that $\phi_\gamma(M) = y y^*$. -/
theorem exists_posSemidef_gramMap_eq (γ : n → A) {y : A}
    (hy : y ∈ Submodule.span ℂ (Set.range γ)) :
    ∃ M : Matrix n n ℂ, M.PosSemidef ∧ gramMap γ M = y * star y := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hy
  rcases hy with ⟨c, rfl⟩
  refine ⟨Matrix.vecMulVec c (star c), Matrix.posSemidef_vecMulVec_self_star c, ?_⟩
  exact gramMap_vecMulVec_self_star γ c

/-- The quadratic subspace $Q_\gamma = \mathrm{range}(\phi_\gamma) =
\mathrm{span}_{\mathbb{C}}\{\gamma_i \gamma_j^*\} \subseteq \mathcal{A}$. -/
def quadSubspace (γ : n → A) : Submodule ℂ A :=
  LinearMap.range (gramMap γ)

/-- Definitional formula for `PaperLib.Optimization.CStarSDP.quadSubspace`. -/
lemma quadSubspace_def (γ : n → A) : quadSubspace γ = LinearMap.range (gramMap γ) := by rfl

/-- Every value `gramMap γ M` lies in `PaperLib.Optimization.CStarSDP.quadSubspace γ`. -/
theorem gramMap_mem_quadSubspace (γ : n → A) (M : Matrix n n ℂ) :
    gramMap γ M ∈ quadSubspace γ := by
  exact ⟨M, rfl⟩

/-- Characterization of `quadSubspace γ` as the span of pairwise products $\gamma_i \gamma_j^*$. -/
theorem quadSubspace_eq_span (γ : n → A) :
    quadSubspace γ = Submodule.span ℂ (Set.range fun p : n × n ↦ γ p.1 * star (γ p.2)) := by
  classical
  apply le_antisymm
  · rintro _ ⟨M, rfl⟩
    rw [gramMap_apply]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact ⟨Matrix.single i j (1 : ℂ), gramMap_single γ i j⟩

/-- Every product $v w^*$ with $v, w \in V_\gamma$ belongs to $Q_\gamma$. -/
theorem mul_star_mem_quadSubspace (γ : n → A) {v w : A}
    (hv : v ∈ genSubspace γ) (hw : w ∈ genSubspace γ) :
    v * star w ∈ quadSubspace γ := by
  rw [genSubspace_def, Submodule.mem_span_range_iff_exists_fun] at hv hw
  rcases hv with ⟨c, rfl⟩
  rcases hw with ⟨d, rfl⟩
  refine ⟨Matrix.vecMulVec c (star d), ?_⟩
  rw [gramMap_apply, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, star_smul, smul_mul_assoc,
    mul_smul_comm, smul_smul, mul_comm (c i) (star (d j))]

/-- The quadratic subspace $Q_\gamma$ equals the convex hull of
$\{v w^* \mid v, w \in V_\gamma\}$. -/
theorem quadSubspace_eq_convexHull_mul_star (γ : n → A) :
    (quadSubspace γ : Set A) =
      convexHull ℝ {x : A | ∃ v ∈ genSubspace γ, ∃ w ∈ genSubspace γ, x = v * star w} := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [quadSubspace_eq_span, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun] at hx
    rcases hx with ⟨c, rfl⟩
    have hcard : (0 : ℝ) = (Fintype.card (n × n) : ℝ) ∨ 0 < (Fintype.card (n × n) : ℝ) :=
      (Nat.cast_nonneg _).eq_or_lt
    rcases hcard with hzero | hpos
    · have : IsEmpty (n × n) := Fintype.card_eq_zero_iff.mp (Nat.cast_eq_zero.mp hzero.symm)
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact subset_convexHull ℝ _ ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, by simp⟩
    · set N : ℝ := (Fintype.card (n × n) : ℝ)
      have hN : N ≠ 0 := hpos.ne'
      have hsum : ∑ p : n × n, c p • (γ p.1 * star (γ p.2)) =
          ∑ p : n × n, (N⁻¹ : ℝ) • ((N : ℂ) • c p • (γ p.1 * star (γ p.2))) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← complex_coe_smul_eq, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hN,
          Complex.ofReal_one, one_smul]
      rw [hsum]
      refine (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ inv_nonneg.mpr hpos.le) ?_ fun p _ ↦ ?_
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_inv_cancel₀ hN
      · apply subset_convexHull ℝ _
        refine ⟨((N : ℂ) * c p) • γ p.1,
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨p.1, rfl⟩),
          γ p.2, Submodule.subset_span ⟨p.2, rfl⟩, ?_⟩
        simp [smul_mul_assoc, mul_smul]
  · refine convexHull_min ?_ ((quadSubspace γ).restrictScalars ℝ).convex
    rintro _ ⟨v, hv, w, hw, rfl⟩
    exact mul_star_mem_quadSubspace γ hv hw

/-- Exact characterization of `sosCone γ` as the image of positive semidefinite matrices
under `gramMap γ`. -/
theorem sosCone_eq_image_posSemidef (γ : n → A) :
    sosCone γ = gramMap γ '' {M : Matrix n n ℂ | M.PosSemidef} := by
  classical
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨M, hM, hEq⟩ := exists_posSemidef_gramMap_eq γ hv
      exact ⟨M, hM, hEq⟩
    · intro x hx y hy a b ha hb _
      rcases hx with ⟨M₁, hM₁, rfl⟩
      rcases hy with ⟨M₂, hM₂, rfl⟩
      refine ⟨(a : ℂ) • M₁ + (b : ℂ) • M₂, ?_, ?_⟩
      · exact (hM₁.smul (complex_ofReal_nonneg ha)).add (hM₂.smul (complex_ofReal_nonneg hb))
      · rw [map_add, map_smul, map_smul, complex_coe_smul_eq, complex_coe_smul_eq]
  · rintro _ ⟨M, hM, rfl⟩
    obtain ⟨ev, v, hev, rfl⟩ := posSemidef_eq_sum_vecMulVec hM
    rw [map_sum]
    have hsum_mem : ∀ s : Finset n,
        ∑ k ∈ s, gramMap γ ((ev k : ℂ) • Matrix.vecMulVec (v k) (star (v k))) ∈ sosCone γ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using zero_mem_sosCone γ
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        refine add_mem_sosCone γ ?_ ih
        rw [map_smul, gramMap_vecMulVec_self_star, complex_coe_smul_eq]
        refine smul_mem_sosCone γ (hev a) ?_
        exact mul_star_mem_sosCone γ
          (Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    exact hsum_mem Finset.univ

/-- `sosCone γ` is contained in `quadSubspace γ`. -/
theorem sosCone_subset_quadSubspace (γ : n → A) :
    sosCone γ ⊆ (quadSubspace γ : Set A) := by
  rw [sosCone_eq_image_posSemidef]
  rintro _ ⟨M, _, rfl⟩
  exact ⟨M, rfl⟩

/-- The dual cone of $\Sigma_2(\gamma)$ inside $Q_\gamma^*$. -/
def quadSosDualCone (γ : n → A) : Set (quadSubspace γ →ₗ[ℂ] ℂ) :=
  {σ : quadSubspace γ →ₗ[ℂ] ℂ | ∀ x : quadSubspace γ, (x : A) ∈ sosCone γ → 0 ≤ σ x}

/-- Definitional formula for `PaperLib.Optimization.CStarSDP.quadSosDualCone`. -/
lemma quadSosDualCone_def (γ : n → A) :
    quadSosDualCone γ =
      {σ : quadSubspace γ →ₗ[ℂ] ℂ | ∀ x : quadSubspace γ, (x : A) ∈ sosCone γ → 0 ≤ σ x} := by rfl

/-- Membership in `PaperLib.Optimization.CStarSDP.quadSosDualCone`. -/
@[grind =]
lemma mem_quadSosDualCone_iff {γ : n → A} {σ : quadSubspace γ →ₗ[ℂ] ℂ} :
    σ ∈ quadSosDualCone γ ↔ ∀ x : quadSubspace γ, (x : A) ∈ sosCone γ → 0 ≤ σ x := by rfl

/-- Restriction of any functional in `sosDualCone γ` to `quadSubspace γ` lies in
`quadSosDualCone γ`. -/
theorem domRestrict_mem_quadSosDualCone {γ : n → A} {ω : A →ₗ[ℂ] ℂ} (hω : ω ∈ sosDualCone γ) :
    ω.domRestrict (quadSubspace γ) ∈ quadSosDualCone γ :=
  fun x hx ↦ hω x.1 hx

/-- Any functional $\sigma \in \mathrm{quadSosDualCone}(\gamma)$ extends to a global functional
$\omega \in \mathrm{sosDualCone}(\gamma)$ on all of $\mathcal{A}$ (since $\Sigma_2(\gamma)
\subseteq Q_\gamma$). -/
theorem exists_extend_mem_sosDualCone {γ : n → A} {σ : quadSubspace γ →ₗ[ℂ] ℂ}
    (hσ : σ ∈ quadSosDualCone γ) :
    ∃ ω ∈ sosDualCone γ, ω.domRestrict (quadSubspace γ) = σ := by
  obtain ⟨ω, hω⟩ := σ.exists_extend
  refine ⟨ω, fun x hx ↦ ?_, hω⟩
  have hxQ : x ∈ quadSubspace γ := sosCone_subset_quadSubspace γ hx
  have heq : ω x = σ ⟨x, hxQ⟩ := by
    have := LinearMap.congr_fun hω ⟨x, hxQ⟩
    simpa using this
  rw [heq]
  exact hσ ⟨x, hxQ⟩ hx

end GramMap

/-! ### Quotient Duality, Trace Duality, and Moment Matrices -/

section TraceDuality

variable {n : Type*} [Fintype n]

variable (n) in
/-- Trace duality isomorphism between $\mathbb{C}^{n \times n}$ and $(\mathbb{C}^{n \times n})^*$
via $\Gamma \mapsto (M \mapsto \mathrm{tr}(\Gamma M))$. -/
noncomputable def traceDualEquiv :
    Matrix n n ℂ ≃ₗ[ℂ] Module.Dual ℂ (Matrix n n ℂ) := by
  classical
  exact
    { toFun := fun Γ ↦
        { toFun := fun M ↦ (Γ * M).trace
          map_add' := fun M₁ M₂ ↦ by rw [Matrix.mul_add, Matrix.trace_add]
          map_smul' := fun c M ↦ by
            rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }
      map_add' := fun Γ₁ Γ₂ ↦ by
        ext M
        simp [Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun c Γ ↦ by
        ext M
        simp [Matrix.trace_smul]
      invFun := fun g ↦ Matrix.of fun i j ↦ g (Matrix.single j i (1 : ℂ))
      left_inv := fun Γ ↦ by
        ext i j
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.trace, Matrix.diag,
          Matrix.mul_apply]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp [Matrix.single]
          · intro k _ hkj
            simp [Matrix.single, Ne.symm hkj]
          · intro hj
            exact absurd (Finset.mem_univ j) hj
        · intro k _ hki
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          simp [Matrix.single, Ne.symm hki]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      right_inv := fun g ↦ by
        ext M
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Matrix.of_apply]
        have hdecomp : M = ∑ j, ∑ i, M j i • Matrix.single j i (1 : ℂ) := by
          ext a b
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single b]
            · simp [Matrix.single]
            · intro k _ hkb
              simp [Matrix.single, hkb]
            · intro hb
              exact absurd (Finset.mem_univ b) hb
          · intro k _ hka
            refine Finset.sum_eq_zero fun l _ ↦ ?_
            simp [Matrix.single, hka]
          · intro ha
            exact absurd (Finset.mem_univ a) ha
        conv_rhs => rw [hdecomp]
        simp only [map_sum, map_smul, smul_eq_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring }

/-- Evaluation of `PaperLib.Optimization.CStarSDP.traceDualEquiv`. -/
@[simp, grind =]
lemma traceDualEquiv_apply (Γ M : Matrix n n ℂ) :
    traceDualEquiv n Γ M = (Γ * M).trace := by
  dsimp only [traceDualEquiv]
  rfl

/-- Evaluation of the inverse of `PaperLib.Optimization.CStarSDP.traceDualEquiv`. -/
@[simp, grind =]
lemma traceDualEquiv_symm_apply [DecidableEq n] (g : Module.Dual ℂ (Matrix n n ℂ)) (i j : n) :
    (traceDualEquiv n).symm g i j = g (Matrix.single j i (1 : ℂ)) := by
  have h := LinearMap.congr_fun ((traceDualEquiv n).apply_symm_apply g) (Matrix.single j i (1 : ℂ))
  rw [traceDualEquiv_apply] at h
  have htr : ((traceDualEquiv n).symm g * Matrix.single j i (1 : ℂ)).trace =
      (traceDualEquiv n).symm g i j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [Matrix.single]
      · intro k _ hkj
        simp [Matrix.single, Ne.symm hkj]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    · intro k _ hki
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      simp [Matrix.single, Ne.symm hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [← htr, h]

/-- Trace pairing of a matrix $\rho \in \mathbb{C}^{n \times n}$ with a rank-one outer product
`Matrix.vecMulVec c (star c)` equals the quadratic form `star c ⬝ᵥ (ρ *ᵥ c)` on $\rho$. -/
theorem trace_mul_vecMulVec_self_star (ρ : Matrix n n ℂ) (c : n → ℂ) :
    (ρ * Matrix.vecMulVec c (star c)).trace = star c ⬝ᵥ (ρ *ᵥ c) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- A complex matrix $\rho \in \mathbb{C}^{n \times n}$ is positive semidefinite iff
$\mathrm{tr}(\rho M) \ge 0$ for every positive semidefinite matrix $M \in \mathbb{C}^{n \times n}$
(Fejér self-duality for complex PSD matrices under the trace pairing $\mathrm{tr}(\rho M)$). -/
theorem posSemidef_iff_forall_trace_mul_nonneg {ρ : Matrix n n ℂ} :
    ρ.PosSemidef ↔ ∀ M : Matrix n n ℂ, M.PosSemidef → 0 ≤ (ρ * M).trace := by
  classical
  constructor
  · intro hρ M hM
    obtain ⟨ev, v, hev, rfl⟩ := posSemidef_eq_sum_vecMulVec hM
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_vecMulVec_self_star]
    exact mul_nonneg (complex_ofReal_nonneg (hev k)) (hρ.dotProduct_mulVec_nonneg (v k))
  · intro h
    have hquad : ∀ c : n → ℂ, 0 ≤ star c ⬝ᵥ (ρ *ᵥ c) := fun c ↦ by
      rw [← trace_mul_vecMulVec_self_star]
      exact h _ (Matrix.posSemidef_vecMulVec_self_star c)
    have hHerm : ρ.IsHermitian := by
      refine Matrix.isHermitian_iff_isSelfAdjoint.mpr ?_
      change ρᴴ = ρ
      have hre : ∀ c : n → ℂ, (star c ⬝ᵥ (ρ *ᵥ c)).im = 0 :=
        fun c ↦ (Complex.nonneg_iff.mp (hquad c)).2.symm
      have hself : ∀ v : n → ℂ, star (star v ⬝ᵥ (ρ *ᵥ v)) = star v ⬝ᵥ (ρ *ᵥ v) := fun v ↦ by
        apply Complex.ext
        · simp
        · simp [hre v]
      have hconj : ∀ x y : n → ℂ,
          star (star x ⬝ᵥ (ρ *ᵥ y)) = star y ⬝ᵥ (ρ *ᵥ x) := by
        intro x y
        let a : ℂ := star x ⬝ᵥ (ρ *ᵥ y)
        let b : ℂ := star y ⬝ᵥ (ρ *ᵥ x)
        have hexp1 : star (x + y) ⬝ᵥ (ρ *ᵥ (x + y)) =
            star x ⬝ᵥ (ρ *ᵥ x) + a + b + star y ⬝ᵥ (ρ *ᵥ y) := by
          simp only [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, a, b]
          ring
        have hexp2 : star (x + Complex.I • y) ⬝ᵥ (ρ *ᵥ (x + Complex.I • y)) =
            star x ⬝ᵥ (ρ *ᵥ x) + Complex.I * a - Complex.I * b + star y ⬝ᵥ (ρ *ᵥ y) := by
          simp only [star_add, star_smul, Complex.star_def, Complex.conj_I, Matrix.mulVec_add,
            Matrix.mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, a, b]
          ring_nf
          simp [Complex.I_sq]
        have h1 := hself (x + y)
        rw [hexp1] at h1
        simp only [star_add, hself x, hself y] at h1
        have h1' : star a + star b = a + b := by linear_combination h1
        have h2 := hself (x + Complex.I • y)
        rw [hexp2] at h2
        simp only [star_add, star_sub, star_mul', Complex.star_def, Complex.conj_I,
          hself x, hself y] at h2
        have h2' : -(Complex.I * star a) + Complex.I * star b = Complex.I * a - Complex.I * b := by
          simp only [← Complex.star_def] at h2
          linear_combination h2
        have hcomb : (2 : ℂ) * (star a - b) = 0 := by
          calc
            (2 : ℂ) * (star a - b)
                = (star a + star b - (a + b)) +
                  Complex.I * (-(Complex.I * star a) + Complex.I * star b -
                    (Complex.I * a - Complex.I * b)) := by
                  ring_nf; simp [Complex.I_sq]; ring
            _ = 0 := by rw [h1', h2']; simp
        exact sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left (by norm_num))
      ext i j
      have hunit := hconj (Pi.single j (1 : ℂ)) (Pi.single i (1 : ℂ))
      have heval : ∀ a b : n,
          star (Pi.single a (1 : ℂ)) ⬝ᵥ (ρ *ᵥ Pi.single b (1 : ℂ)) = ρ a b := by
        intro a b
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Pi.single_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [Finset.sum_eq_single a]
        · simp
        · intro k _ hka
          simp [hka]
        · intro ha
          exact absurd (Finset.mem_univ a) ha
      rw [heval j i, heval i j] at hunit
      simpa [Matrix.conjTranspose_apply] using hunit
    exact Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, hquad⟩

end TraceDuality

section QuotientDuality

variable {A : Type*} [NonUnitalCStarAlgebra A]
variable {n : Type*} [Fintype n]

/-- First isomorphism theorem for `gramMap γ`:
$\hat{\phi}_\gamma : \mathbb{C}^{n \times n} / \ker(\phi_\gamma) \simeq_{\mathbb{C}} Q_\gamma$. -/
noncomputable def quadQuotEquiv (γ : n → A) :
    (Matrix n n ℂ ⧸ LinearMap.ker (gramMap γ)) ≃ₗ[ℂ] quadSubspace γ :=
  (gramMap γ).quotKerEquivRange

/-- Evaluating `quadQuotEquiv γ` on a coset `Submodule.Quotient.mk M` gives
`⟨gramMap γ M, ...⟩`. -/
@[simp, grind =]
lemma quadQuotEquiv_mk (γ : n → A) (M : Matrix n n ℂ) :
    (quadQuotEquiv γ (Submodule.Quotient.mk M) : A) = gramMap γ M := by
  dsimp only [quadQuotEquiv]
  rfl

/-- **Proposition (Identification of $Q^*$)**: The dual space $Q_\gamma^*$ is canonically
linearly isomorphic to the annihilator $(\ker \phi_\gamma)^\perp \subseteq
(\mathbb{C}^{n \times n})^*$ via $\sigma \mapsto \sigma \circ \phi_\gamma$. -/
noncomputable def dualQuadEquivAnnihilator (γ : n → A) :
    Module.Dual ℂ (quadSubspace γ) ≃ₗ[ℂ]
      (LinearMap.ker (gramMap γ)).dualAnnihilator :=
  (quadQuotEquiv γ).dualMap.trans
    (LinearMap.ker (gramMap γ)).dualQuotEquivDualAnnihilator

/-- Evaluation of `dualQuadEquivAnnihilator γ`: for $\sigma \in Q_\gamma^*$ and
$M \in \mathbb{C}^{n \times n}$, the corresponding functional evaluates to
$\sigma(\phi_\gamma(M))$. -/
@[simp, grind =]
lemma dualQuadEquivAnnihilator_apply (γ : n → A)
    (σ : Module.Dual ℂ (quadSubspace γ)) (M : Matrix n n ℂ) :
    (dualQuadEquivAnnihilator γ σ : Module.Dual ℂ (Matrix n n ℂ)) M =
      σ ⟨gramMap γ M, gramMap_mem_quadSubspace γ M⟩ := by
  dsimp only [dualQuadEquivAnnihilator, quadQuotEquiv]
  rfl

/-- A functional $g \in (\mathbb{C}^{n \times n})^*$ lies in the image of $\sigma \mapsto
\sigma \circ \phi_\gamma$ (i.e., identifies with a functional in $Q_\gamma^*$) if and only if
$g$ annihilates $\ker(\phi_\gamma)$. -/
theorem mem_range_pullback_iff_annihilates_ker (γ : n → A)
    (g : Module.Dual ℂ (Matrix n n ℂ)) :
    (∃ σ : Module.Dual ℂ (quadSubspace γ),
        ∀ M, g M = σ ⟨gramMap γ M, gramMap_mem_quadSubspace γ M⟩) ↔
      ∀ M ∈ LinearMap.ker (gramMap γ), g M = 0 := by
  constructor
  · rintro ⟨σ, hσ⟩ M hM
    rw [hσ M]
    have h0 : (⟨gramMap γ M, gramMap_mem_quadSubspace γ M⟩ : quadSubspace γ) = 0 :=
      Subtype.ext (LinearMap.mem_ker.mp hM)
    rw [h0, map_zero]
  · intro hg
    have hmem : g ∈ (LinearMap.ker (gramMap γ)).dualAnnihilator :=
      (Submodule.mem_dualAnnihilator g).mpr hg
    refine ⟨(dualQuadEquivAnnihilator γ).symm ⟨g, hmem⟩, fun M ↦ ?_⟩
    have hEq := (dualQuadEquivAnnihilator γ).apply_symm_apply ⟨g, hmem⟩
    have hval := congrArg
      (fun f : (LinearMap.ker (gramMap γ)).dualAnnihilator ↦
        (f : Module.Dual ℂ (Matrix n n ℂ)) M) hEq
    rw [dualQuadEquivAnnihilator_apply] at hval
    exact hval.symm

/-- The **moment matrix** $\Gamma^\sigma \in \mathbb{C}^{n \times n}$ associated to a linear
functional $\sigma \in Q_\gamma^*$: $\Gamma^\sigma_{i,j} = \sigma(\gamma_j \gamma_i^*)$,
satisfying $\mathrm{tr}(\Gamma^\sigma M) = \sigma(\phi_\gamma(M))$. -/
noncomputable def momentMatrix (γ : n → A) :
    Module.Dual ℂ (quadSubspace γ) →ₗ[ℂ] Matrix n n ℂ :=
  (traceDualEquiv n).symm.toLinearMap.comp
    ((LinearMap.ker (gramMap γ)).dualAnnihilator.subtype.comp
      (dualQuadEquivAnnihilator γ).toLinearMap)

/-- **Corollary (Moment matrix trace identity)**: For every $\sigma \in Q_\gamma^*$ and every
$M \in \mathbb{C}^{n \times n}$, $\mathrm{tr}(\Gamma^\sigma M) = \sigma(\phi_\gamma(M))$. -/
@[simp, grind =]
theorem trace_momentMatrix_mul (γ : n → A) (σ : Module.Dual ℂ (quadSubspace γ))
    (M : Matrix n n ℂ) :
    (momentMatrix γ σ * M).trace = σ ⟨gramMap γ M, gramMap_mem_quadSubspace γ M⟩ := by
  have h := (traceDualEquiv n).apply_symm_apply
    ((dualQuadEquivAnnihilator γ σ : Module.Dual ℂ (Matrix n n ℂ)))
  have hM := LinearMap.congr_fun h M
  change traceDualEquiv n (momentMatrix γ σ) M = σ ⟨gramMap γ M, gramMap_mem_quadSubspace γ M⟩
  calc
    traceDualEquiv n (momentMatrix γ σ) M
        = (dualQuadEquivAnnihilator γ σ : Module.Dual ℂ (Matrix n n ℂ)) M := hM
    _ = σ ⟨gramMap γ M, gramMap_mem_quadSubspace γ M⟩ := dualQuadEquivAnnihilator_apply γ σ M

/-- Explicit entry formula for `momentMatrix`:
$\Gamma^\sigma_{i,j} = \sigma(\gamma_j \gamma_i^*)$. -/
theorem momentMatrix_apply (γ : n → A) (σ : Module.Dual ℂ (quadSubspace γ))
    (i j : n) :
    momentMatrix γ σ i j =
      σ ⟨γ j * star (γ i), mul_star_mem_quadSubspace γ
        (apply_mem_genSubspace γ j) (apply_mem_genSubspace γ i)⟩ := by
  classical
  have h := trace_momentMatrix_mul γ σ (Matrix.single j i (1 : ℂ))
  have hL : (momentMatrix γ σ * Matrix.single j i (1 : ℂ)).trace = momentMatrix γ σ i j := by
    simpa [traceDualEquiv_apply] using
      congrFun (congrFun ((traceDualEquiv n).left_inv (momentMatrix γ σ)) i) j
  rw [hL] at h
  rw [h]
  congr 1
  exact Subtype.ext (gramMap_single γ j i)

/-- `momentMatrix γ` is injective. -/
theorem momentMatrix_injective (γ : n → A) : Function.Injective (momentMatrix γ) := by
  intro σ₁ σ₂ h
  ext x
  rcases x with ⟨_, hx⟩
  rw [quadSubspace_def] at hx
  rcases hx with ⟨M, rfl⟩
  rw [← trace_momentMatrix_mul γ σ₁ M, ← trace_momentMatrix_mul γ σ₂ M, h]

/-- A functional $\sigma \in Q_\gamma^*$ belongs to `quadSosDualCone γ` if and only if its
moment matrix $\Gamma^\sigma$ is positive semidefinite. -/
theorem mem_quadSosDualCone_iff_posSemidef_momentMatrix (γ : n → A)
    (σ : Module.Dual ℂ (quadSubspace γ)) :
    σ ∈ quadSosDualCone γ ↔ (momentMatrix γ σ).PosSemidef := by
  rw [posSemidef_iff_forall_trace_mul_nonneg]
  constructor
  · intro hσ M hM
    rw [trace_momentMatrix_mul]
    exact hσ ⟨gramMap γ M, gramMap_mem_quadSubspace γ M⟩
      ((sosCone_eq_image_posSemidef γ).symm ▸ ⟨M, hM, rfl⟩)
  · intro h x hx
    rw [sosCone_eq_image_posSemidef] at hx
    rcases hx with ⟨M, hM, hEq⟩
    have hxEq : x = ⟨gramMap γ M, gramMap_mem_quadSubspace γ M⟩ := Subtype.ext hEq.symm
    rw [hxEq, ← trace_momentMatrix_mul]
    exact h M hM

/-- A positive semidefinite matrix $\rho \in \mathbb{C}^{n \times n}$ is the moment matrix of a
unique functional $\sigma \in \mathrm{quadSosDualCone}(\gamma)$ if and only if $\mathrm{tr}(\rho K)
= 0$ for every $K \in \ker(\phi_\gamma)$. -/
theorem existsUnique_quadSosDualCone_momentMatrix_eq_iff (γ : n → A) {ρ : Matrix n n ℂ} :
    (∃! σ : Module.Dual ℂ (quadSubspace γ), σ ∈ quadSosDualCone γ ∧ momentMatrix γ σ = ρ) ↔
      ρ.PosSemidef ∧ ∀ K ∈ LinearMap.ker (gramMap γ), (ρ * K).trace = 0 := by
  constructor
  · rintro ⟨σ, ⟨hσ, rfl⟩, -⟩
    refine ⟨(mem_quadSosDualCone_iff_posSemidef_momentMatrix γ σ).mp hσ, fun K hK ↦ ?_⟩
    rw [trace_momentMatrix_mul]
    have h0 : (⟨gramMap γ K, gramMap_mem_quadSubspace γ K⟩ : quadSubspace γ) = 0 :=
      Subtype.ext (LinearMap.mem_ker.mp hK)
    rw [h0, map_zero]
  · rintro ⟨hρ, hker⟩
    have hmem : traceDualEquiv n ρ ∈ (LinearMap.ker (gramMap γ)).dualAnnihilator :=
      (Submodule.mem_dualAnnihilator _).mpr fun K hK ↦ hker K hK
    let σ : Module.Dual ℂ (quadSubspace γ) :=
      (dualQuadEquivAnnihilator γ).symm ⟨traceDualEquiv n ρ, hmem⟩
    have hmom : momentMatrix γ σ = ρ := by
      simp only [momentMatrix, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        Submodule.coe_subtype, σ, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
    have hσ : σ ∈ quadSosDualCone γ :=
      (mem_quadSosDualCone_iff_posSemidef_momentMatrix γ σ).mpr (hmom ▸ hρ)
    exact ⟨σ, ⟨hσ, hmom⟩, fun σ' ⟨_, hmom'⟩ ↦ momentMatrix_injective γ (hmom'.trans hmom.symm)⟩

end QuotientDuality

/-! ### Matrix SDP Formulation of the Relaxation -/

namespace Program

section RelaxGeneral

variable {A : Type*} [NonUnitalCStarAlgebra A]
variable {ι n : Type*} (P : Program A ι)

/-- The abstract $\Sigma_2(\gamma)^*$ relaxation value of a C*-SDP `P`:
$\inf \{\mathrm{Re} \omega(F_0) \mid \omega \in \Sigma_2(\gamma)^*,\
\forall i,\, \mathrm{Re} \omega(F_i) \le f_i\}$. -/
noncomputable def relaxVal (γ : n → A) : EReal :=
  sInf ((fun ω : A →ₗ[ℂ] ℂ ↦ ((ω P.obj).re : EReal)) ''
    {ω ∈ sosDualCone γ | ∀ i, (ω (P.constr i)).re ≤ P.rhs i})

/-- Definitional formula for `Program.relaxVal`. -/
lemma relaxVal_def (γ : n → A) :
    P.relaxVal γ = sInf ((fun ω : A →ₗ[ℂ] ℂ ↦ ((ω P.obj).re : EReal)) ''
      {ω ∈ sosDualCone γ | ∀ i, (ω (P.constr i)).re ≤ P.rhs i}) := by rfl

/-- **Proposition (Outer relaxation lower bound)**: The $\Sigma_2(\gamma)^*$ relaxation bounds
the true C*-SDP value from below: `P.relaxVal γ ≤ P.val`. -/
theorem relaxVal_le_val [PartialOrder A] [StarOrderedRing A] (γ : n → A) :
    P.relaxVal γ ≤ P.val := by
  rw [relaxVal_def, val_def]
  refine sInf_le_sInf ?_
  rintro _ ⟨ω, ⟨hω, hle⟩, rfl⟩
  exact ⟨ω, ⟨dualPosCone_subset_sosDualCone γ hω, hle⟩, rfl⟩

/-- Monotonicity of relaxation values as the generating subspace grows: if
$V_\gamma \subseteq V_\delta$, then `P.relaxVal γ ≤ P.relaxVal δ`. -/
theorem relaxVal_mono {m : Type*} {γ : n → A} {δ : m → A}
    (h : genSubspace γ ≤ genSubspace δ) :
    P.relaxVal γ ≤ P.relaxVal δ := by
  rw [relaxVal_def, relaxVal_def]
  refine sInf_le_sInf ?_
  rintro _ ⟨ω, ⟨hω, hle⟩, rfl⟩
  exact ⟨ω, ⟨sosDualCone_anti h hω, hle⟩, rfl⟩

end RelaxGeneral

section MatrixRelaxation

variable {A : Type*} [NonUnitalCStarAlgebra A]
variable {ι n κ : Type*} [Fintype n] (P : Program A ι)

/-- When $Q_\gamma$ contains $\mathcal{F}$, the $\Sigma_2(\gamma)^*$ relaxation value computed
over global functionals on $\mathcal{A}$ equals the relaxation value computed over functionals
in `quadSosDualCone γ` on $Q_\gamma$. -/
theorem relaxVal_eq_quadRelaxVal (γ : n → A)
    (hobj : P.obj ∈ quadSubspace γ) (hconstr : ∀ i, P.constr i ∈ quadSubspace γ) :
    P.relaxVal γ = sInf ((fun σ : Module.Dual ℂ (quadSubspace γ) ↦
      ((σ ⟨P.obj, hobj⟩).re : EReal)) ''
      {σ ∈ quadSosDualCone γ | ∀ i, (σ ⟨P.constr i, hconstr i⟩).re ≤ P.rhs i}) := by
  rw [relaxVal_def]
  congr 1
  ext r
  constructor
  · rintro ⟨ω, ⟨hω, hle⟩, rfl⟩
    exact ⟨ω.domRestrict (quadSubspace γ), ⟨domRestrict_mem_quadSosDualCone hω, hle⟩, rfl⟩
  · rintro ⟨σ, ⟨hσ, hle⟩, rfl⟩
    obtain ⟨ω, hω, hres⟩ := exists_extend_mem_sosDualCone hσ
    have hω_eval : ∀ x : quadSubspace γ, ω x.1 = σ x := fun x ↦ by
      simpa using LinearMap.congr_fun hres x
    refine ⟨ω, ⟨hω, fun i ↦ ?_⟩, ?_⟩
    · rw [hω_eval ⟨P.constr i, hconstr i⟩]
      exact hle i
    · dsimp only
      rw [hω_eval ⟨P.obj, hobj⟩]

/-- The $n \times n$ matrix-valued SDP relaxation of a C*-SDP `P` built from preimage matrices
$M_0$ (with $\phi_\gamma(M_0) = F_0$), $M_i$ (with $\phi_\gamma(M_i) = F_i$), and kernel
generators $\{K_j\}_{j \in \kappa}$ (spanning $\ker \phi_\gamma$):
$\inf \{\mathrm{Re} \mathrm{tr}(\rho M_0) \mid \rho \succeq 0,\
\forall i,\, \mathrm{Re} \mathrm{tr}(\rho M_i) \le f_i,\
\forall j,\, \mathrm{tr}(\rho K_j) = 0\}$. -/
noncomputable def matrixRelaxVal (M₀ : Matrix n n ℂ) (M : ι → Matrix n n ℂ)
    (K : κ → Matrix n n ℂ) : EReal :=
  sInf ((fun ρ : Matrix n n ℂ ↦ (((ρ * M₀).trace).re : EReal)) ''
    {ρ : Matrix n n ℂ | ρ.PosSemidef ∧
      (∀ i, ((ρ * M i).trace).re ≤ P.rhs i) ∧
      (∀ j, (ρ * K j).trace = 0)})

/-- Definitional formula for `Program.matrixRelaxVal`. -/
lemma matrixRelaxVal_def (M₀ : Matrix n n ℂ) (M : ι → Matrix n n ℂ)
    (K : κ → Matrix n n ℂ) :
    P.matrixRelaxVal M₀ M K =
      sInf ((fun ρ : Matrix n n ℂ ↦ (((ρ * M₀).trace).re : EReal)) ''
        {ρ : Matrix n n ℂ | ρ.PosSemidef ∧
          (∀ i, ((ρ * M i).trace).re ≤ P.rhs i) ∧
          (∀ j, (ρ * K j).trace = 0)}) := by rfl

/-- **Main Theorem (Matrix SDP Formulation of the Relaxation)**: For any finite family
$\gamma : n \to \mathcal{A}$, any preimage matrices $M_0, M_i \in \mathbb{C}^{n \times n}$ with
$\phi_\gamma(M_0) = F_0$ and $\phi_\gamma(M_i) = F_i$, and any family $\{K_j\}_{j \in \kappa}$
spanning $\ker(\phi_\gamma)$, the $n \times n$ matrix SDP value `P.matrixRelaxVal M₀ M K`
equals the abstract $\Sigma_2(\gamma)^*$ relaxation value `P.relaxVal γ`. -/
theorem matrixRelaxVal_eq_relaxVal (γ : n → A)
    {M₀ : Matrix n n ℂ} {M : ι → Matrix n n ℂ} {K : κ → Matrix n n ℂ}
    (hM₀ : gramMap γ M₀ = P.obj)
    (hM : ∀ i, gramMap γ (M i) = P.constr i)
    (hK : Submodule.span ℂ (Set.range K) = LinearMap.ker (gramMap γ)) :
    P.matrixRelaxVal M₀ M K = P.relaxVal γ := by
  have hobj : P.obj ∈ quadSubspace γ := hM₀ ▸ gramMap_mem_quadSubspace γ M₀
  have hconstr : ∀ i, P.constr i ∈ quadSubspace γ := fun i ↦ hM i ▸ gramMap_mem_quadSubspace γ (M i)
  rw [P.relaxVal_eq_quadRelaxVal γ hobj hconstr, matrixRelaxVal_def]
  congr 1
  ext r
  constructor
  · rintro ⟨ρ, ⟨hρ, hle, hkerK⟩, rfl⟩
    have hkerAll : ∀ N ∈ LinearMap.ker (gramMap γ), (ρ * N).trace = 0 := by
      intro N hN
      rw [← hK] at hN
      have hsub : Submodule.span ℂ (Set.range K) ≤ LinearMap.ker (traceDualEquiv n ρ) := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact hkerK j
      exact LinearMap.mem_ker.mp (hsub hN)
    obtain ⟨σ, ⟨hσ, hmom⟩, -⟩ :=
      (existsUnique_quadSosDualCone_momentMatrix_eq_iff γ).mpr ⟨hρ, hkerAll⟩
    have heval : ∀ (N : Matrix n n ℂ) (x : quadSubspace γ),
        gramMap γ N = x.1 → (ρ * N).trace = σ x := by
      intro N x hNx
      rw [← hmom, trace_momentMatrix_mul]
      congr 1
      exact Subtype.ext hNx
    refine ⟨σ, ⟨hσ, fun i ↦ ?_⟩, ?_⟩
    · rw [← heval (M i) ⟨P.constr i, hconstr i⟩ (hM i)]
      exact hle i
    · dsimp only
      rw [heval M₀ ⟨P.obj, hobj⟩ hM₀]
  · rintro ⟨σ, ⟨hσ, hle⟩, rfl⟩
    refine ⟨momentMatrix γ σ, ⟨(mem_quadSosDualCone_iff_posSemidef_momentMatrix γ σ).mp hσ,
      fun i ↦ ?_, fun j ↦ ?_⟩, ?_⟩
    · have hEq : (momentMatrix γ σ * M i).trace = σ ⟨P.constr i, hconstr i⟩ := by
        rw [trace_momentMatrix_mul]
        congr 1
        exact Subtype.ext (hM i)
      rw [hEq]
      exact hle i
    · have hKj : K j ∈ LinearMap.ker (gramMap γ) := hK ▸ Submodule.subset_span ⟨j, rfl⟩
      rw [trace_momentMatrix_mul]
      have h0 : (⟨gramMap γ (K j), gramMap_mem_quadSubspace γ (K j)⟩ : quadSubspace γ) = 0 :=
        Subtype.ext (LinearMap.mem_ker.mp hKj)
      rw [h0, map_zero]
    · dsimp only
      have hEq : (momentMatrix γ σ * M₀).trace = σ ⟨P.obj, hobj⟩ := by
        rw [trace_momentMatrix_mul]
        congr 1
        exact Subtype.ext hM₀
      rw [hEq]

/-- Corollary: The concrete $n \times n$ matrix SDP relaxation bounds the true C*-SDP value
from below: `P.matrixRelaxVal M₀ M K ≤ P.val`. -/
theorem matrixRelaxVal_le_val [PartialOrder A] [StarOrderedRing A] (γ : n → A)
    {M₀ : Matrix n n ℂ} {M : ι → Matrix n n ℂ} {K : κ → Matrix n n ℂ}
    (hM₀ : gramMap γ M₀ = P.obj)
    (hM : ∀ i, gramMap γ (M i) = P.constr i)
    (hK : Submodule.span ℂ (Set.range K) = LinearMap.ker (gramMap γ)) :
    P.matrixRelaxVal M₀ M K ≤ P.val :=
  (P.matrixRelaxVal_eq_relaxVal γ hM₀ hM hK).trans_le (P.relaxVal_le_val γ)

end MatrixRelaxation

end Program

end PaperLib.Optimization.CStarSDP
