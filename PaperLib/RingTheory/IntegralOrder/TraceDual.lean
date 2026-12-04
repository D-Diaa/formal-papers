module

public import PaperLib.RingTheory.IntegralOrder.Matrix
public import TauCeti.RingTheory.IntegralOrder.LeftOrder

import TauCeti.RingTheory.Semisimple.Trace.Form

/-!
# Regular Trace Duality, Codifferents, and Order Discriminants

This module develops Frobenius symmetry and matrix evaluation for the regular trace bilinear form
`Algebra.regularTraceForm`, the regular trace dual `TauCeti.IntegralOrder.regularTraceDual` and
codifferent `TauCeti.IntegralOrder.codifferent`, and the basis-independent order discriminant
submodule `TauCeti.IntegralOrder.discrSubmodule`:

- **Frobenius symmetry and matrix trace**: over any commutative ring $R$ and $R$-algebra $S$, the
  regular trace form $B_{S/R}(x, y) = \mathrm{Tr}_{S/R}(L_{xy})$ is symmetric
  (`Algebra.regularTraceForm_comm`, `Algebra.isSymm_regularTraceForm`,
  `Algebra.flip_regularTraceForm`), Frobenius-associative (`Algebra.regularTraceForm_mul_left`,
  `Algebra.regularTraceForm_mul_right`), invariant under $R$-algebra equivalences
  (`Algebra.regularTraceForm_algEquiv`), and evaluates on $M_n(R)$ to $|n| \cdot \mathrm{tr}(A C)$
  (`Algebra.trace_lmul_matrix`, `Algebra.trace_mul_matrix`,
  `Algebra.regularTraceForm_matrix_apply`).
- **Regular trace duals and codifferents**: relative to a scalar tower $R \to F \to E$ with $F$ a
  field, dualizing an $R$-submodule $M \subseteq E$ against `Algebra.regularTraceForm F E` defines
  `TauCeti.IntegralOrder.regularTraceDual` and, on $R$-subalgebras,
  `TauCeti.IntegralOrder.codifferent`. We establish antitonicity, left-order and right-multiplier
  swap laws, two-sided $\Lambda$-bimodule stability, containment $\Lambda \le \Lambda^\sharp$ and
  the self-duality maximality criterion over integrally closed domains, full-lattice preservation
  over Noetherian base rings, double duality $(M^\sharp)^\sharp = M$ for free lattices, and the
  exact left-order identity $\mathcal{O}_\ell(\Lambda^\sharp) = \Lambda$
  (`TauCeti.IntegralOrder.leftOrder_codifferent`).
- **Order discriminant submodules, rigidity, and squarefree maximality**: for an $F$-algebra $E$,
  `TauCeti.IntegralOrder.discrSubmodule` spans all $d \times d$ regular-trace Gram determinants
  ($d = \mathrm{finrank}_F E$) of tuples in $\Lambda$. We prove monotonicity, $F$-algebra
  isomorphism invariance, integrality containment in $1 \subseteq F$, single-generator basis and
  transition-matrix determinant formulas, nondegeneracy and characteristic-zero semisimplicity
  characterizations over principal ideal domains, discriminant rigidity
  (`TauCeti.IntegralOrder.eq_of_le_of_discrSubmodule_eq`), squarefree-discriminant maximality
  (`TauCeti.IntegralOrder.isMaximalOrder_of_squarefree_det`), and concrete $\mathbb{Z}$/$\mathbb{Q}$
  and $M_2(\mathbb{Q})$ separation witnesses.

## Main declarations

- `Algebra.regularTraceForm_comm`, `Algebra.isSymm_regularTraceForm`,
  `Algebra.flip_regularTraceForm`, `Algebra.regularTraceForm_mul_left`,
  `Algebra.regularTraceForm_mul_right`, `Algebra.regularTraceForm_algEquiv`,
  `Algebra.trace_lmul_matrix`, `Algebra.trace_mul_matrix`, `Algebra.regularTraceForm_matrix_apply`:
  Frobenius symmetry, associativity, isomorphism invariance, and matrix evaluation of
  `Algebra.regularTraceForm`.
- `TauCeti.IntegralOrder.regularTraceDual`, `TauCeti.IntegralOrder.codifferent`: regular trace dual
  of an $R$-submodule and codifferent of an $R$-subalgebra.
- `TauCeti.IntegralOrder.isMaximalOrder_of_codifferent_eq`,
  `TauCeti.IntegralOrder.isLattice_regularTraceDual`,
  `TauCeti.IntegralOrder.regularTraceDual_regularTraceDual`,
  `TauCeti.IntegralOrder.leftOrder_codifferent`: self-dual maximality, Noetherian lattice
  preservation, double duality, and exact left order of the codifferent.
- `TauCeti.IntegralOrder.discrSubmodule`,
  `TauCeti.IntegralOrder.discrSubmodule_eq_span_singleton_of_basis`,
  `TauCeti.IntegralOrder.det_toMatrix_regularTraceForm_eq_mul_sq_of_le`,
  `TauCeti.IntegralOrder.discrSubmodule_ne_bot_iff_nondegenerate`,
  `TauCeti.IntegralOrder.discrSubmodule_ne_bot_iff_isSemisimpleRing`: order discriminant submodule,
  basis and transition formulas, and nondegeneracy/semisimplicity criteria.
- `TauCeti.IntegralOrder.eq_of_le_of_discrSubmodule_eq`,
  `TauCeti.IntegralOrder.isMaximalOrder_of_squarefree_det`: discriminant rigidity and squarefree
  maximality over principal ideal domains.
- `TauCeti.IntegralOrder.codifferent_bot_int_rat`,
  `TauCeti.IntegralOrder.discrSubmodule_bot_int_rat`,
  `TauCeti.IntegralOrder.exists_isOrder_selfDual_codifferent`,
  `TauCeti.IntegralOrder.half_one_mem_codifferent_matrixOrder_fin_two`,
  `TauCeti.IntegralOrder.half_one_notMem_matrixOrder_fin_two`,
  `TauCeti.IntegralOrder.lt_codifferent_matrixOrder_fin_two`,
  `TauCeti.IntegralOrder.exists_isMaximalOrder_lt_codifferent`,
  `TauCeti.IntegralOrder.discrSubmodule_eichlerUpperOrder_int_two_lt_matrixOrder`: concrete
  `[Nontrivial]` self-dual, strict-codifferent, and discriminant-separation witnesses over
  $\mathbb{Z}$ and $\mathbb{Q}$.
-/

public section

open Module Submodule
open scoped Matrix

namespace Algebra

section Frobenius

variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S]

/-- The regular trace form of any (possibly noncommutative) $R$-algebra $S$ is symmetric:
$B_{S/R}(x, y) = B_{S/R}(y, x)$ because $L_{xy} = L_x \circ L_y$ and endomorphism trace is
commutative on products. -/
theorem regularTraceForm_comm (x y : S) :
    regularTraceForm R S x y = regularTraceForm R S y x := by
  rw [regularTraceForm_apply, regularTraceForm_apply, map_mul (lmul R S), map_mul (lmul R S)]
  exact LinearMap.trace_mul_comm R (lmul R S x) (lmul R S y)

/-- The regular trace bilinear form of an $R$-algebra $S$ is symmetric in the sense of
`LinearMap.BilinForm.IsSymm`. -/
theorem isSymm_regularTraceForm : (regularTraceForm R S).IsSymm :=
  ⟨regularTraceForm_comm⟩

/-- Flipping the arguments of `Algebra.regularTraceForm` leaves it unchanged. -/
@[simp]
theorem flip_regularTraceForm : (regularTraceForm R S).flip = regularTraceForm R S := by
  ext x y
  exact regularTraceForm_comm y x

/-- Left Frobenius associativity of the regular trace form:
$B_{S/R}(x y, z) = B_{S/R}(x, y z)$. -/
theorem regularTraceForm_mul_left (x y z : S) :
    regularTraceForm R S (x * y) z = regularTraceForm R S x (y * z) := by
  rw [regularTraceForm_apply, regularTraceForm_apply, mul_assoc]

/-- Swapped Frobenius associativity of the regular trace form:
$B_{S/R}(y x, z) = B_{S/R}(x, z y)$. -/
theorem regularTraceForm_mul_right (x y z : S) :
    regularTraceForm R S (y * x) z = regularTraceForm R S x (z * y) := by
  rw [regularTraceForm_mul_left, regularTraceForm_comm, regularTraceForm_mul_left]

end Frobenius

section AlgEquiv

variable {R S T : Type*} [CommRing R] [Ring S] [Ring T] [Algebra R S] [Algebra R T]

/-- An $R$-algebra equivalence preserves the regular trace bilinear form. -/
theorem regularTraceForm_algEquiv (e : S ≃ₐ[R] T) (x y : S) :
    regularTraceForm R T (e x) (e y) = regularTraceForm R S x y := by
  rw [regularTraceForm_apply, regularTraceForm_apply, ← map_mul,
    ← LinearMap.trace_conj' (lmul R S (x * y)) e.toLinearEquiv]
  congr 1
  ext z
  simp

end AlgEquiv

section Matrix

variable {R n : Type*} [CommRing R] [Fintype n]

/-- In the matrix algebra $M_n(R)$, the trace of left multiplication by $M$ equals
$|n| \cdot \mathrm{tr}(M)$. -/
theorem trace_lmul_matrix [DecidableEq n] (M : Matrix n n R) :
    LinearMap.trace R (Matrix n n R) (lmul R (Matrix n n R) M) =
      (Fintype.card n : R) * Matrix.trace M := by
  let b : Basis (n × n) R (Matrix n n R) := Matrix.stdBasis R n n
  have hb (p q : n) : b (p, q) = Matrix.single p q (1 : R) := Matrix.stdBasis_eq_single R p q
  have hrepr (X : Matrix n n R) (pq : n × n) : b.repr X pq = X pq.1 pq.2 := by
    have hX : X = ∑ ij : n × n, X ij.1 ij.2 • b ij := by
      ext i j
      rw [Matrix.sum_apply, ← Finset.univ_product_univ, Finset.sum_product]
      rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
      · simp [hb]
      · intro q _ hq
        simp [hb, hq]
      · simp
      · intro p _ hp
        exact Finset.sum_eq_zero fun q _ ↦ by simp [hb, hp]
      · simp
    conv_lhs => rw [hX]
    rw [← Finsupp.lapply_apply (R := R) pq, map_sum, map_sum, Finset.sum_eq_single pq]
    · simp [Basis.repr_self]
    · intro ij _ hij
      simp [Basis.repr_self, hij]
    · simp
  rw [LinearMap.trace_eq_matrix_trace R b, Matrix.trace]
  have hdiag (pq : n × n) :
      LinearMap.toMatrix b b (lmul R (Matrix n n R) M) pq pq = M pq.1 pq.1 := by
    rw [LinearMap.toMatrix_apply, hrepr]
    change (M * b (pq.1, pq.2)) pq.1 pq.2 = M pq.1 pq.1
    rw [hb, Matrix.mul_apply]
    simp [Matrix.single_apply]
  simp_rw [Matrix.diag_apply, hdiag, ← Finset.univ_product_univ, Finset.sum_product]
  simp [Matrix.trace, Matrix.diag, mul_comm, Finset.mul_sum]

/-- In the matrix algebra $M_n(R)$, the trace of `LinearMap.mul R (Matrix n n R) M` equals
$|n| \cdot \mathrm{tr}(M)$. -/
@[simp]
theorem trace_mul_matrix (M : Matrix n n R) :
    LinearMap.trace R (Matrix n n R) (LinearMap.mul R (Matrix n n R) M) =
      (Fintype.card n : R) * Matrix.trace M := by
  classical
  exact trace_lmul_matrix M

/-- On $M_n(R)$, the regular trace form evaluates to $|n| \cdot \mathrm{tr}(A C)$. -/
theorem regularTraceForm_matrix_apply [DecidableEq n] (A C : Matrix n n R) :
    regularTraceForm R (Matrix n n R) A C = (Fintype.card n : R) * Matrix.trace (A * C) := by
  rw [regularTraceForm_apply, trace_lmul_matrix]

end Matrix

end Algebra

namespace TauCeti.IntegralOrder

open PaperLib.IntegralOrder

section TraceDualDefs

variable {R F E : Type*} [CommRing R] [Field F] [Ring E]
  [Algebra R F] [Algebra F E] [Algebra R E] [IsScalarTower R F E]

variable (R F) in
/-- Given a scalar tower $R \to F \to E$ with $F$ a field, the **regular trace dual** $M^\sharp$ of
an $R$-submodule $M \subseteq E$ is the dual submodule of $M$ with respect to
`Algebra.regularTraceForm F E`: the set of $x \in E$ such that $B_{E/F}(x, m) \in 1 \subseteq F$
for every $m \in M$. -/
noncomputable def regularTraceDual (M : Submodule R E) : Submodule R E :=
  (Algebra.regularTraceForm F E).dualSubmodule M

variable (R F) in
/-- Explicit unfolding equation for `TauCeti.IntegralOrder.regularTraceDual`. -/
theorem regularTraceDual_def (M : Submodule R E) :
    regularTraceDual R F M = (Algebra.regularTraceForm F E).dualSubmodule M :=
  (rfl)

/-- An element $x \in E$ belongs to the regular trace dual $M^\sharp$ if and only if
$B_{E/F}(x, m) \in (1 : \mathrm{Submodule}\,R\,F)$ for every $m \in M$. -/
@[simp, grind =]
theorem mem_regularTraceDual_iff {M : Submodule R E} {x : E} :
    x ∈ regularTraceDual R F M ↔
      ∀ m ∈ M, Algebra.regularTraceForm F E x m ∈ (1 : Submodule R F) :=
  LinearMap.BilinForm.mem_dualSubmodule (Algebra.regularTraceForm F E)

variable (F) in
/-- The **codifferent** $\Lambda^\sharp$ of an $R$-subalgebra $\Lambda \subseteq E$ relative to the
regular trace form over $F$ is the regular trace dual of $\Lambda$ viewed as an $R$-submodule of
$E$. -/
noncomputable def codifferent (Λ : Subalgebra R E) : Submodule R E :=
  regularTraceDual R F (Subalgebra.toSubmodule Λ)

variable (F) in
/-- Explicit unfolding equation for `TauCeti.IntegralOrder.codifferent`. -/
theorem codifferent_def (Λ : Subalgebra R E) :
    codifferent F Λ = regularTraceDual R F (Subalgebra.toSubmodule Λ) :=
  (rfl)

/-- An element $x \in E$ belongs to the codifferent $\Lambda^\sharp$ if and only if
$B_{E/F}(x, a) \in (1 : \mathrm{Submodule}\,R\,F)$ for every $a \in \Lambda$. -/
@[simp, grind =]
theorem mem_codifferent_iff {Λ : Subalgebra R E} {x : E} :
    x ∈ codifferent F Λ ↔ ∀ a ∈ Λ, Algebra.regularTraceForm F E x a ∈ (1 : Submodule R F) :=
  mem_regularTraceDual_iff

/-- Taking regular trace duals reverses submodule inclusions. -/
theorem regularTraceDual_anti {M N : Submodule R E} (h : M ≤ N) :
    regularTraceDual R F N ≤ regularTraceDual R F M :=
  (Algebra.regularTraceForm F E).dualSubmodule_anti h

/-- Taking codifferents reverses subalgebra inclusions. -/
theorem codifferent_anti {Λ Γ : Subalgebra R E} (h : Λ ≤ Γ) :
    codifferent F Γ ≤ codifferent F Λ :=
  regularTraceDual_anti (Subalgebra.toSubmodule.monotone h)

/-- Right-multiplying an element of $M^\sharp$ by an element of the left order $\mathcal{O}_\ell(M)$
keeps it in $M^\sharp$, since $B_{E/F}(x a, m) = B_{E/F}(x, a m)$. -/
theorem mul_mem_regularTraceDual_of_mem_leftOrder {M : Submodule R E} {a x : E}
    (ha : a ∈ M.leftOrder) (hx : x ∈ regularTraceDual R F M) :
    x * a ∈ regularTraceDual R F M := by
  rw [mem_regularTraceDual_iff] at hx ⊢
  intro m hm
  rw [Algebra.regularTraceForm_mul_left]
  exact hx (a * m) (Submodule.mem_leftOrder_iff.1 ha m hm)

/-- Left-multiplying an element of $M^\sharp$ by a right multiplier $b$ of $M$ ($M b \subseteq M$)
keeps it in $M^\sharp$, since $B_{E/F}(b x, m) = B_{E/F}(x, m b)$. -/
theorem mul_mem_regularTraceDual_of_forall_mul_mem {M : Submodule R E} {b x : E}
    (hb : ∀ m ∈ M, m * b ∈ M) (hx : x ∈ regularTraceDual R F M) :
    b * x ∈ regularTraceDual R F M := by
  rw [mem_regularTraceDual_iff] at hx ⊢
  intro m hm
  rw [Algebra.regularTraceForm_mul_right]
  exact hx (m * b) (hb m hm)

/-- The codifferent $\Lambda^\sharp$ of an $R$-subalgebra $\Lambda$ is closed under left
multiplication by elements of $\Lambda$. -/
theorem mul_mem_codifferent_left {Λ : Subalgebra R E} {a x : E}
    (ha : a ∈ Λ) (hx : x ∈ codifferent F Λ) :
    a * x ∈ codifferent F Λ :=
  mul_mem_regularTraceDual_of_forall_mul_mem (fun _ hm ↦ Λ.mul_mem hm ha) hx

/-- The codifferent $\Lambda^\sharp$ of an $R$-subalgebra $\Lambda$ is closed under right
multiplication by elements of $\Lambda$. -/
theorem mul_mem_codifferent_right {Λ : Subalgebra R E} {x a : E}
    (hx : x ∈ codifferent F Λ) (ha : a ∈ Λ) :
    x * a ∈ codifferent F Λ := by
  rw [codifferent_def] at hx ⊢
  refine mul_mem_regularTraceDual_of_mem_leftOrder ?_ hx
  rwa [Subalgebra.leftOrder_toSubmodule]

end TraceDualDefs

section CodifferentIntegral

variable {R F E : Type*} [CommRing R] [Field F] [Ring E]
  [Algebra R F] [IsFractionRing R F] [Algebra F E] [Algebra R E] [IsScalarTower R F E]
  [IsIntegrallyClosed R] [FiniteDimensional F E]

/-- Over an integrally closed domain $R$ with fraction field $F$, every $R$-subalgebra of
$E$ consisting of integral elements lies in its own codifferent. -/
theorem le_codifferent_of_isIntegral {Γ : Subalgebra R E} (hint : ∀ x ∈ Γ, IsIntegral R x) :
    Subalgebra.toSubmodule Γ ≤ codifferent F Γ :=
  toSubmodule_le_dualSubmodule_regularTraceForm hint

/-- Every $R$-order $\Lambda$ in a finite-dimensional $F$-algebra $E$ over an integrally closed
domain $R$ is contained in its codifferent $\Lambda^\sharp$. -/
theorem le_codifferent_of_isOrder {Λ : Subalgebra R E} (hΛ : IsOrder F Λ) :
    Subalgebra.toSubmodule Λ ≤ codifferent F Λ :=
  le_codifferent_of_isIntegral fun _ hx ↦ hΛ.isIntegral hx

/-- The multiplicative identity $1 \in E$ belongs to the codifferent of any $R$-order over an
integrally closed domain $R$. -/
theorem one_mem_codifferent_of_isOrder {Λ : Subalgebra R E} (hΛ : IsOrder F Λ) :
    (1 : E) ∈ codifferent F Λ :=
  le_codifferent_of_isOrder hΛ Λ.one_mem

/-- **Self-dual orders are maximal.** Over an integrally closed domain $R$ with fraction field $F$,
if an $R$-order $\Lambda \subseteq E$ equals its codifferent $\Lambda^\sharp$ as an $R$-submodule,
then $\Lambda$ is a maximal $R$-order in $E$. -/
theorem isMaximalOrder_of_codifferent_eq {Λ : Subalgebra R E} (hΛ : IsOrder F Λ)
    (heq : codifferent F Λ = Subalgebra.toSubmodule Λ) :
    IsMaximalOrder F Λ := by
  rw [isMaximalOrder_iff_maximal]
  refine ⟨hΛ, fun Γ hΓ hle ↦ ?_⟩
  have hsub : Subalgebra.toSubmodule Γ ≤ Subalgebra.toSubmodule Λ :=
    (le_codifferent_of_isOrder hΓ).trans ((codifferent_anti hle).trans heq.le)
  exact fun x hx ↦ hsub hx

end CodifferentIntegral

section LatticeDuality

variable {R F E : Type*} [CommRing R] [Field F] [Ring E]
  [Algebra R F] [IsFractionRing R F] [Algebra F E] [Algebra R E] [IsScalarTower R F E]

/-- Over a Noetherian ring $R$ with fraction field $F$, when the regular trace form on $E$ is
nondegenerate, the regular trace dual $M^\sharp$ of an $R$-lattice $M \subseteq E$ is again an
$R$-lattice in $E$. -/
theorem isLattice_regularTraceDual [IsNoetherianRing R] [FiniteDimensional F E]
    (hB : (Algebra.regularTraceForm F E).Nondegenerate)
    (M : Submodule R E) [M.IsFullLattice F] :
    (regularTraceDual R F M).IsFullLattice F := by
  classical
  let b := Basis.ofSpan (IsFullLattice.span_eq_top (A := F) (M := M)).ge
  have hb : ∀ i, b i ∈ M := fun i ↦ Basis.ofSpan_subset _ ⟨i, rfl⟩
  let bDual := (Algebra.regularTraceForm F E).dualBasis hB b
  have hle : regularTraceDual R F M ≤ span R (Set.range bDual) := by
    rw [← LinearMap.BilinForm.dualSubmodule_span_of_basis _ hB b, ← regularTraceDual_def]
    exact regularTraceDual_anti (span_le.2 (Set.range_subset_iff.2 hb))
  have hfg : (regularTraceDual R F M).FG := (fg_span (Set.finite_range _)).of_le hle
  obtain ⟨r, hr0, hr⟩ := IsLattice.exists_ne_zero_forall_smul_mem F (span R (Set.range b))
    (by rw [span_span_of_tower, b.span_eq]) (IsLattice.fg (A := F) (M := M))
  have hrDual (i) : r • bDual i ∈ regularTraceDual R F M := by
    rw [mem_regularTraceDual_iff]
    intro m hm
    have hmem : bDual i ∈ (Algebra.regularTraceForm F E).dualSubmodule (span R (Set.range b)) := by
      rw [LinearMap.BilinForm.dualSubmodule_span_of_basis _ hB b]
      exact subset_span ⟨i, rfl⟩
    rw [LinearMap.BilinForm.smul_left_of_tower, ← LinearMap.BilinForm.smul_right_of_tower]
    exact hmem (r • m) (hr m hm)
  have hrF : algebraMap R F r ≠ 0 :=
    fun h ↦ hr0 (IsFractionRing.injective R F (h.trans (map_zero _).symm))
  refine { toIsLattice := IsLattice.of_fg F hfg, span_eq_top := eq_top_iff.2 ?_ }
  rw [← bDual.span_eq, span_le, Set.range_subset_iff]
  intro i
  have hsmul : (algebraMap R F r)⁻¹ • (r • bDual i) ∈
      span F (regularTraceDual R F M : Set E) :=
    smul_mem _ _ (subset_span (hrDual i))
  rwa [← algebraMap_smul F r (bDual i), smul_smul, inv_mul_cancel₀ hrF, one_smul] at hsmul

/-- Over a Noetherian ring $R$ with fraction field $F$, when the regular trace form on $E$ is
nondegenerate, the codifferent of an $R$-order $\Lambda \subseteq E$ is an $R$-lattice in $E$. -/
theorem isLattice_codifferent [IsNoetherianRing R] [FiniteDimensional F E]
    (hB : (Algebra.regularTraceForm F E).Nondegenerate) {Λ : Subalgebra R E} (hΛ : IsOrder F Λ) :
    (codifferent F Λ).IsFullLattice F := by
  have : (Subalgebra.toSubmodule Λ).IsFullLattice F := isOrder_iff_isFullLattice.1 hΛ
  exact isLattice_regularTraceDual hB (Subalgebra.toSubmodule Λ)

omit [IsFractionRing R F] in
/-- **Double duality for the regular trace dual.** When the regular trace form on $E$ is
nondegenerate, taking the regular trace dual twice on an $R$-free full lattice $M \subseteq E$
recovers $M$. -/
@[simp]
theorem regularTraceDual_regularTraceDual
    (hB : (Algebra.regularTraceForm F E).Nondegenerate)
    (M : Submodule R E) [M.IsFullLattice F] [Module.Free R M] :
    regularTraceDual R F (regularTraceDual R F M) = M := by
  simpa [regularTraceDual_def] using
    (Algebra.regularTraceForm F E).dualSubmodule_flip_dualSubmodule hB M

/-- **Exact left order of the codifferent.** When the regular trace form on $E$ is nondegenerate and
$\Lambda \subseteq E$ is an $R$-order that is free as an $R$-module, the left order
$\mathcal{O}_\ell(\Lambda^\sharp)$ of its codifferent equals $\Lambda$. -/
theorem leftOrder_codifferent (hB : (Algebra.regularTraceForm F E).Nondegenerate)
    {Λ : Subalgebra R E} [Module.Free R Λ] (hΛ : IsOrder F Λ) :
    (codifferent F Λ).leftOrder = Λ := by
  have : (Subalgebra.toSubmodule Λ).IsFullLattice F := isOrder_iff_isFullLattice.1 hΛ
  refine le_antisymm (fun a ha ↦ ?_) fun a ha ↦
    Submodule.mem_leftOrder_iff.2 fun x hx ↦ mul_mem_codifferent_left ha hx
  change a ∈ Subalgebra.toSubmodule Λ
  rw [← regularTraceDual_regularTraceDual hB (Subalgebra.toSubmodule Λ), ← codifferent_def,
    mem_regularTraceDual_iff]
  intro x hx
  have hax : a * x ∈ codifferent F Λ := Submodule.mem_leftOrder_iff.1 ha x hx
  have h1 := mem_codifferent_iff.1 hax 1 Λ.one_mem
  rwa [Algebra.regularTraceForm_mul_left, mul_one] at h1

end LatticeDuality

section DiscrSubmoduleBasic

variable {R F E : Type*} [CommRing R] [CommRing F] [Ring E]
  [Algebra R F] [Algebra F E] [Algebra R E]

variable (F) in
/-- Given commutative rings $R$ and $F$ with $F$ an $R$-algebra and an $F$-algebra $E$ that is an
$R$-algebra, the **order discriminant $R$-submodule** $\mathfrak{d}_R(\Lambda; F)$ of an
$R$-subalgebra $\Lambda \subseteq E$ is the $R$-submodule of $F$ spanned by all $d \times d$
regular-trace Gram determinants $\det(B_{E/F}(x_i, x_j))$ for $d$-tuples
$x : \mathrm{Fin}\,d \to \Lambda$, where $d = \mathrm{finrank}_F E$ (the rank of $E$ when $E$ is
finite free over $F$, and $0$ otherwise). -/
noncomputable def discrSubmodule (Λ : Subalgebra R E) : Submodule R F :=
  Submodule.span R (Set.range fun x : Fin (Module.finrank F E) → Λ ↦
    (Matrix.of fun i j ↦ Algebra.regularTraceForm F E (x i : E) (x j : E)).det)

variable (F) in
/-- Explicit unfolding equation for `TauCeti.IntegralOrder.discrSubmodule`. -/
theorem discrSubmodule_def (Λ : Subalgebra R E) :
    discrSubmodule F Λ =
      Submodule.span R (Set.range fun x : Fin (Module.finrank F E) → Λ ↦
        (Matrix.of fun i j ↦ Algebra.regularTraceForm F E (x i : E) (x j : E)).det) :=
  (rfl)

/-- Every $d \times d$ regular-trace Gram determinant of elements of $\Lambda$ belongs to
`TauCeti.IntegralOrder.discrSubmodule F Λ`. -/
theorem det_mem_discrSubmodule {Λ : Subalgebra R E} (x : Fin (Module.finrank F E) → Λ) :
    (Matrix.of fun i j ↦ Algebra.regularTraceForm F E (x i : E) (x j : E)).det ∈
      discrSubmodule F Λ :=
  Submodule.subset_span ⟨x, rfl⟩

/-- The order discriminant submodule is monotone with respect to subalgebra inclusion. -/
theorem discrSubmodule_mono {Λ Γ : Subalgebra R E} (h : Λ ≤ Γ) :
    discrSubmodule F Λ ≤ discrSubmodule F Γ := by
  rw [discrSubmodule_def, discrSubmodule_def]
  refine Submodule.span_mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨fun i ↦ ⟨(x i : E), h (x i).2⟩, rfl⟩

end DiscrSubmoduleBasic

section DiscrSubmoduleAlgEquiv

variable {R F E E' : Type*} [CommRing R] [CommRing F] [Ring E] [Ring E']
  [Algebra R F] [Algebra F E] [Algebra R E] [IsScalarTower R F E]
  [Algebra F E'] [Algebra R E'] [IsScalarTower R F E']

private lemma discrSubmodule_map_algEquiv_le (e : E ≃ₐ[F] E') (Λ : Subalgebra R E) :
    discrSubmodule F (Λ.map (e.restrictScalars R).toAlgHom) ≤ discrSubmodule F Λ := by
  rw [discrSubmodule_def, span_le, Set.range_subset_iff]
  intro y
  choose a ha hya using fun i ↦ Subalgebra.mem_map.1 (y i).2
  let σ : Fin (Module.finrank F E') ≃ Fin (Module.finrank F E) :=
    finCongr e.symm.toLinearEquiv.finrank_eq
  let x : Fin (Module.finrank F E) → Λ := fun j ↦ ⟨a (σ.symm j), ha (σ.symm j)⟩
  have hmat : (Matrix.of fun i j ↦ Algebra.regularTraceForm F E' (y i : E') (y j : E')) =
      Matrix.reindex σ.symm σ.symm
        (Matrix.of fun i j ↦ Algebra.regularTraceForm F E (x i : E) (x j : E)) := by
    ext i j
    have hyi : (y i : E') = e (x (σ i)) := by
      simpa [x, σ] using (hya i).symm
    have hyj : (y j : E') = e (x (σ j)) := by
      simpa [x, σ] using (hya j).symm
    rw [Matrix.of_apply, hyi, hyj, Algebra.regularTraceForm_algEquiv]
    simp [Matrix.reindex_apply]
  rw [hmat, Matrix.det_reindex_self]
  exact det_mem_discrSubmodule x

/-- Transporting an $R$-subalgebra along an $F$-algebra isomorphism leaves its order discriminant
$R$-submodule in $F$ invariant. -/
theorem discrSubmodule_map_algEquiv (e : E ≃ₐ[F] E') (Λ : Subalgebra R E) :
    discrSubmodule F (Λ.map (e.restrictScalars R).toAlgHom) = discrSubmodule F Λ := by
  refine le_antisymm (discrSubmodule_map_algEquiv_le e Λ) ?_
  have hmap : (Λ.map (e.restrictScalars R).toAlgHom).map
      (e.symm.restrictScalars R).toAlgHom = Λ := by
    ext z
    simp [AlgEquiv.symm_apply_eq]
  have hle := discrSubmodule_map_algEquiv_le e.symm (Λ.map (e.restrictScalars R).toAlgHom)
  rwa [hmap] at hle

end DiscrSubmoduleAlgEquiv

section DiscrSubmoduleIntegral

variable {R F E : Type*} [CommRing R] [Field F] [Ring E]
  [Algebra R F] [IsFractionRing R F] [Algebra F E] [Algebra R E] [IsScalarTower R F E]
  [IsIntegrallyClosed R] [FiniteDimensional F E]

/-- Over an integrally closed domain $R$ with fraction field $F$, if every element of $\Lambda$ is
integral over $R$, then $\mathfrak{d}_R(\Lambda; F) \le (1 : \mathrm{Submodule}\,R\,F)$. -/
theorem discrSubmodule_le_one_of_isIntegral {Λ : Subalgebra R E}
    (hint : ∀ x ∈ Λ, IsIntegral R x) :
    discrSubmodule F Λ ≤ (1 : Submodule R F) := by
  rw [discrSubmodule_def, span_le, Set.range_subset_iff]
  intro x
  have hmem := toSubmodule_le_dualSubmodule_regularTraceForm (F := F) hint
  choose G hG using fun i j ↦ Submodule.mem_one.1 (hmem (x i).2 (x j) (x j).2)
  have hmat : (Matrix.of fun i j ↦ Algebra.regularTraceForm F E (x i : E) (x j : E)) =
      (algebraMap R F).mapMatrix (Matrix.of G) := by
    ext i j
    exact (hG i j).symm
  rw [hmat, ← RingHom.map_det]
  exact Submodule.mem_one.2 ⟨(Matrix.of G).det, rfl⟩

/-- Over an integrally closed domain $R$ with fraction field $F$, the discriminant submodule of any
$R$-order $\Lambda \subseteq E$ lies in $(1 : \mathrm{Submodule}\,R\,F)$. -/
theorem discrSubmodule_le_one_of_isOrder {Λ : Subalgebra R E} (hΛ : IsOrder F Λ) :
    discrSubmodule F Λ ≤ (1 : Submodule R F) :=
  discrSubmodule_le_one_of_isIntegral fun _ hx ↦ hΛ.isIntegral hx

end DiscrSubmoduleIntegral

section DiscrSubmoduleBasis

variable {R F E : Type*} [CommRing R] [Field F] [Ring E]
  [Algebra R F] [Algebra F E] [Algebra R E] [IsScalarTower R F E]

private lemma gramMatrix_eq_mul_toMatrix_mul_transpose
    {κ : Type*} [Fintype κ] [DecidableEq κ] (B : LinearMap.BilinForm F E)
    (e : Basis κ F E) (v : κ → E) (M : Matrix κ κ R)
    (hv : ∀ p, v p = ∑ k, M p k • e k) :
    (Matrix.of fun p q ↦ B (v p) (v q)) =
      (algebraMap R F).mapMatrix M * LinearMap.BilinForm.toMatrix e B *
        ((algebraMap R F).mapMatrix M)ᵀ := by
  ext p q
  have hlhs : B (v p) (v q) =
      ∑ k, ∑ l, algebraMap R F (M p k) * (algebraMap R F (M q l) * B (e k) (e l)) := by
    rw [hv p, hv q, LinearMap.map_sum₂]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [LinearMap.BilinForm.smul_left_of_tower, LinearMap.BilinForm.smul_right_of_tower,
      Algebra.smul_def, Algebra.smul_def]
  rw [Matrix.of_apply, hlhs, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    LinearMap.BilinForm.toMatrix_apply]
  ring

/-- **Basis formula for the order discriminant submodule.** If an $R$-order $\Lambda \subseteq E$
admits a finite $R$-basis $b$, then $\mathfrak{d}_R(\Lambda; F)$ is generated as an $R$-submodule of
$F$ by the single Gram determinant of the extended $F$-basis $\tilde{b}$ of $E$. -/
theorem discrSubmodule_eq_span_singleton_of_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Λ : Subalgebra R E} [(Subalgebra.toSubmodule Λ).IsFullLattice F]
    (b : Basis ι R (Subalgebra.toSubmodule Λ)) :
    discrSubmodule F Λ = Submodule.span R
      {(LinearMap.BilinForm.toMatrix (b.extendOfIsFullLattice F)
        (Algebra.regularTraceForm F E)).det} := by
  let b' : Basis ι F E := b.extendOfIsFullLattice F
  let σ : Fin (Module.finrank F E) ≃ ι :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b').symm |>.symm
  refine le_antisymm ?_ (Submodule.span_singleton_le_iff_mem _ _ |>.2 ?_)
  · rw [discrSubmodule_def, span_le, Set.range_subset_iff]
    intro x
    let b₀ : Basis (Fin (Module.finrank F E)) R (Subalgebra.toSubmodule Λ) := b.reindex σ.symm
    let b₀' : Basis (Fin (Module.finrank F E)) F E := b'.reindex σ.symm
    let M : Matrix (Fin (Module.finrank F E)) (Fin (Module.finrank F E)) R :=
      Matrix.of fun p k ↦ b₀.repr ⟨(x p : E), (x p).2⟩ k
    have hx (p : Fin (Module.finrank F E)) : (x p : E) = ∑ k, M p k • b₀' k := by
      have hrepr := b₀.sum_repr ⟨(x p : E), (x p).2⟩
      have hval := congrArg (Submodule.subtype (Subalgebra.toSubmodule Λ)) hrepr
      rw [map_sum] at hval
      refine hval.symm.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
      simp only [M, Matrix.of_apply, b₀, b₀', Basis.reindex_apply, Equiv.symm_symm, b',
        Basis.extendOfIsFullLattice_apply, map_smul, Submodule.coe_subtype]
    have hgram := gramMatrix_eq_mul_toMatrix_mul_transpose (Algebra.regularTraceForm F E)
      b₀' (fun p ↦ (x p : E)) M hx
    have hreindex : LinearMap.BilinForm.toMatrix b₀' (Algebra.regularTraceForm F E) =
        Matrix.reindex σ.symm σ.symm
          (LinearMap.BilinForm.toMatrix b' (Algebra.regularTraceForm F E)) := by
      ext p q
      simp [b₀']
    rw [hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← RingHom.map_det,
      hreindex, Matrix.det_reindex_self]
    refine Submodule.mem_span_singleton.2 ⟨M.det ^ 2, ?_⟩
    rw [Algebra.smul_def, map_pow]
    ring
  · let x : Fin (Module.finrank F E) → Λ := fun i ↦ ⟨(b (σ i) : E), (b (σ i)).2⟩
    have hmat : (LinearMap.BilinForm.toMatrix b' (Algebra.regularTraceForm F E)) =
        Matrix.reindex σ σ
          (Matrix.of fun i j ↦ Algebra.regularTraceForm F E (x i : E) (x j : E)) := by
      ext i j
      simp [x, b', Basis.extendOfIsFullLattice_apply]
    rw [hmat, Matrix.det_reindex_self]
    exact det_mem_discrSubmodule x

/-- **Transition-matrix formula for regular-trace Gram determinants.** If $\Lambda \le \Gamma$ are
full $R$-lattice subalgebras of $E$ with finite $R$-bases $b$ and $c$ indexed by the same finite
type $\iota$, then the Gram determinant of $\tilde{b}$ equals the Gram determinant of $\tilde{c}$
multiplied by the square of the transition determinant of the inclusion $\Lambda \hookrightarrow
\Gamma$. -/
theorem det_toMatrix_regularTraceForm_eq_mul_sq_of_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {Λ Γ : Subalgebra R E}
    [(Subalgebra.toSubmodule Λ).IsFullLattice F] [(Subalgebra.toSubmodule Γ).IsFullLattice F]
    (hle : Λ ≤ Γ)
    (b : Basis ι R (Subalgebra.toSubmodule Λ)) (c : Basis ι R (Subalgebra.toSubmodule Γ)) :
    (LinearMap.BilinForm.toMatrix (b.extendOfIsFullLattice F) (Algebra.regularTraceForm F E)).det =
      (LinearMap.BilinForm.toMatrix (c.extendOfIsFullLattice F)
        (Algebra.regularTraceForm F E)).det *
        algebraMap R F
          ((LinearMap.toMatrix b c
            (Submodule.inclusion (Subalgebra.toSubmodule.monotone hle))).det ^ 2) := by
  let T : Matrix ι ι R :=
    LinearMap.toMatrix b c (Submodule.inclusion (Subalgebra.toSubmodule.monotone hle))
  have hb (i : ι) : b.extendOfIsFullLattice F i = ∑ j, Tᵀ i j • c.extendOfIsFullLattice F j := by
    have hrepr := c.sum_repr (Submodule.inclusion (Subalgebra.toSubmodule.monotone hle) (b i))
    have hval := congrArg (Submodule.subtype (Subalgebra.toSubmodule Γ)) hrepr
    rw [map_sum] at hval
    rw [Basis.extendOfIsFullLattice_apply]
    refine hval.symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    simp only [T, Matrix.transpose_apply, LinearMap.toMatrix_apply,
      Basis.extendOfIsFullLattice_apply, map_smul, Submodule.coe_subtype]
  have hgram : LinearMap.BilinForm.toMatrix (b.extendOfIsFullLattice F)
    (Algebra.regularTraceForm F E) =
      (algebraMap R F).mapMatrix Tᵀ *
        LinearMap.BilinForm.toMatrix (c.extendOfIsFullLattice F) (Algebra.regularTraceForm F E) *
        ((algebraMap R F).mapMatrix Tᵀ)ᵀ := by
    rw [← gramMatrix_eq_mul_toMatrix_mul_transpose (Algebra.regularTraceForm F E)
      (c.extendOfIsFullLattice F) (b.extendOfIsFullLattice F) Tᵀ hb]
    ext p q
    rw [LinearMap.BilinForm.toMatrix_apply, Matrix.of_apply]
  rw [hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← RingHom.map_det,
    Matrix.det_transpose, map_pow]
  ring

end DiscrSubmoduleBasis

section DiscrSubmodulePID

variable {R F E : Type*} [CommRing R] [IsPrincipalIdealRing R] [Field F] [Ring E]
  [Algebra R F] [IsFractionRing R F] [Algebra F E] [Algebra R E] [IsScalarTower R F E]

private lemma free_of_isLattice_of_pid (N : Submodule R E) [N.IsLattice F] :
    Module.Free R N := by
  have : IsDomain R := IsDomain.of_faithfulSMul R F
  have : Module.Finite R N := .of_fg (IsLattice.fg (A := F) (M := N))
  have : Module.IsTorsionFree R F :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (IsFractionRing.injective R F)
  have : Module.IsTorsionFree R E := Module.IsTorsionFree.trans F
  have : Module.IsTorsionFree R N := Subtype.val_injective.moduleIsTorsionFree _ fun _ _ ↦ rfl
  exact Module.free_of_finite_type_torsion_free'

omit [IsPrincipalIdealRing R] [Field F] [Algebra R F] [IsFractionRing R F]
  [Algebra F E] [IsScalarTower R F E] in
private lemma eq_of_le_of_isUnit_det_toMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Λ Γ : Subalgebra R E} (hle : Λ ≤ Γ)
    (b : Basis ι R (Subalgebra.toSubmodule Λ)) (c : Basis ι R (Subalgebra.toSubmodule Γ))
    (hunit : IsUnit (LinearMap.toMatrix b c
      (Submodule.inclusion (Subalgebra.toSubmodule.monotone hle))).det) :
    Λ = Γ := by
  refine le_antisymm hle fun y hy ↦ ?_
  let f := Submodule.inclusion (Subalgebra.toSubmodule.monotone hle)
  have hT : IsUnit (LinearMap.toMatrix b c f) :=
    (Matrix.isUnit_iff_isUnit_det _).2 hunit
  obtain ⟨u, hu⟩ := hT
  let x : Subalgebra.toSubmodule Λ := b.equivFun.symm ((↑u⁻¹ : Matrix ι ι R) *ᵥ c.equivFun ⟨y, hy⟩)
  have hfx : f x = ⟨y, hy⟩ := by
    apply c.equivFun.injective
    change c.repr (f x) = c.equivFun ⟨y, hy⟩
    rw [← LinearMap.toMatrix_mulVec_repr b c f x]
    change LinearMap.toMatrix b c f *ᵥ b.equivFun x = c.equivFun ⟨y, hy⟩
    rw [← hu]
    simp only [x, LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, Units.mul_inv,
      Matrix.one_mulVec]
  have hyx : (x : E) = y := congrArg Subtype.val hfx
  exact hyx ▸ x.2

/-- Over a principal ideal domain $R$ with fraction field $F$, the discriminant submodule of an
$R$-order $\Lambda \subseteq E$ is nonzero if and only if the regular trace form on $E$ is
nondegenerate. -/
theorem discrSubmodule_ne_bot_iff_nondegenerate {Λ : Subalgebra R E} (hΛ : IsOrder F Λ) :
    discrSubmodule F Λ ≠ ⊥ ↔ (Algebra.regularTraceForm F E).Nondegenerate := by
  classical
  have : (Subalgebra.toSubmodule Λ).IsFullLattice F := isOrder_iff_isFullLattice.1 hΛ
  have : Module.Free R (Subalgebra.toSubmodule Λ) :=
    free_of_isLattice_of_pid (F := F) (Subalgebra.toSubmodule Λ)
  have : Module.Finite R (Subalgebra.toSubmodule Λ) := hΛ.finite
  let b := Module.Free.chooseBasis R (Subalgebra.toSubmodule Λ)
  let _ : Fintype (Module.Free.ChooseBasisIndex R (Subalgebra.toSubmodule Λ)) :=
    Fintype.ofFinite _
  rw [discrSubmodule_eq_span_singleton_of_basis b, ne_eq, Submodule.span_singleton_eq_bot,
    ← ne_eq, ← LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (b.extendOfIsFullLattice F)]

/-- Over a principal ideal domain $R$ whose fraction field $F$ has characteristic zero, the
discriminant submodule of an $R$-order $\Lambda \subseteq E$ is nonzero if and only if $E$ is a
semisimple ring. -/
theorem discrSubmodule_ne_bot_iff_isSemisimpleRing [CharZero F] {Λ : Subalgebra R E}
    (hΛ : IsOrder F Λ) :
    discrSubmodule F Λ ≠ ⊥ ↔ IsSemisimpleRing E := by
  have : (Subalgebra.toSubmodule Λ).IsFullLattice F := isOrder_iff_isFullLattice.1 hΛ
  have : FiniteDimensional F E := Module.Finite.of_isFullLattice (Subalgebra.toSubmodule Λ)
  rw [discrSubmodule_ne_bot_iff_nondegenerate hΛ,
    TauCeti.isSemisimpleRing_iff_nondegenerate_regularTraceForm (K := F) (A := E)]

/-- **Discriminant rigidity.** Over a principal ideal domain $R$ with fraction field $F$, if the
regular trace form on $E$ is nondegenerate and $\Lambda \le \Gamma$ are $R$-orders in $E$ with equal
order discriminant submodules $\mathfrak{d}_R(\Lambda; F) = \mathfrak{d}_R(\Gamma; F)$, then
$\Lambda = \Gamma$. -/
theorem eq_of_le_of_discrSubmodule_eq (hB : (Algebra.regularTraceForm F E).Nondegenerate)
    {Λ Γ : Subalgebra R E} (hΛ : IsOrder F Λ) (hΓ : IsOrder F Γ)
    (hle : Λ ≤ Γ) (hdiscr : discrSubmodule F Λ = discrSubmodule F Γ) :
    Λ = Γ := by
  classical
  have : IsDomain R := IsDomain.of_faithfulSMul R F
  have : (Subalgebra.toSubmodule Λ).IsFullLattice F := isOrder_iff_isFullLattice.1 hΛ
  have : (Subalgebra.toSubmodule Γ).IsFullLattice F := isOrder_iff_isFullLattice.1 hΓ
  have : Module.Free R (Subalgebra.toSubmodule Λ) :=
    free_of_isLattice_of_pid (F := F) (Subalgebra.toSubmodule Λ)
  have : Module.Free R (Subalgebra.toSubmodule Γ) :=
    free_of_isLattice_of_pid (F := F) (Subalgebra.toSubmodule Γ)
  have : Module.Finite R (Subalgebra.toSubmodule Λ) := hΛ.finite
  have : Module.Finite R (Subalgebra.toSubmodule Γ) := hΓ.finite
  let b₀ := Module.Free.chooseBasis R (Subalgebra.toSubmodule Λ)
  let c := Module.Free.chooseBasis R (Subalgebra.toSubmodule Γ)
  let _ : Fintype (Module.Free.ChooseBasisIndex R (Subalgebra.toSubmodule Λ)) :=
    Fintype.ofFinite _
  let _ : Fintype (Module.Free.ChooseBasisIndex R (Subalgebra.toSubmodule Γ)) :=
    Fintype.ofFinite _
  let b := b₀.reindex ((b₀.extendOfIsFullLattice F).indexEquiv (c.extendOfIsFullLattice F))
  let db :=
    (LinearMap.BilinForm.toMatrix (b.extendOfIsFullLattice F) (Algebra.regularTraceForm F E)).det
  let dc :=
    (LinearMap.BilinForm.toMatrix (c.extendOfIsFullLattice F) (Algebra.regularTraceForm F E)).det
  have hspan : Submodule.span R {db} = Submodule.span R {dc} := by
    rw [← discrSubmodule_eq_span_singleton_of_basis b,
      ← discrSubmodule_eq_span_singleton_of_basis c, hdiscr]
  have hdc_mem : dc ∈ Submodule.span R {db} :=
    hspan ▸ Submodule.mem_span_singleton_self dc
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hdc_mem
  let T := LinearMap.toMatrix b c (Submodule.inclusion (Subalgebra.toSubmodule.monotone hle))
  have hdet : db = dc * algebraMap R F (T.det ^ 2) :=
    det_toMatrix_regularTraceForm_eq_mul_sq_of_le hle b c
  have hdc0 : dc ≠ 0 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (c.extendOfIsFullLattice F)).1 hB
  have hmul : dc * algebraMap R F (T.det ^ 2 * r) = dc * 1 := by
    calc
      dc * algebraMap R F (T.det ^ 2 * r)
        = algebraMap R F r * (dc * algebraMap R F (T.det ^ 2)) := by rw [map_mul]; ring
      _ = r • db := by rw [← hdet, Algebra.smul_def]
      _ = dc * 1 := by rw [hr, mul_one]
  have hone : T.det * (T.det * r) = 1 := by
    apply IsFractionRing.injective R F
    rw [← mul_assoc, ← sq, map_one]
    exact mul_left_cancel₀ hdc0 hmul
  exact eq_of_le_of_isUnit_det_toMatrix hle b c (IsUnit.of_mul_eq_one _ hone)

/-- **Squarefree discriminant maximality.** Over a principal ideal domain $R$ with fraction field
$F$, if an $R$-order $\Lambda \subseteq E$ has a finite $R$-basis $b$ whose extended $F$-basis has
regular-trace Gram determinant $\iota(d)$ for a squarefree element $d \in R$, then $\Lambda$ is a
maximal $R$-order in $E$. -/
theorem isMaximalOrder_of_squarefree_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Λ : Subalgebra R E} [(Subalgebra.toSubmodule Λ).IsFullLattice F]
    (b : Basis ι R (Subalgebra.toSubmodule Λ)) {d : R}
    (hd : algebraMap R F d =
      (LinearMap.BilinForm.toMatrix (b.extendOfIsFullLattice F) (Algebra.regularTraceForm F E)).det)
    (hsq : Squarefree d) :
    IsMaximalOrder F Λ := by
  classical
  have : IsDomain R := IsDomain.of_faithfulSMul R F
  have : FiniteDimensional F E := Module.Finite.of_isFullLattice (Subalgebra.toSubmodule Λ)
  have hΛ : IsOrder F Λ := isOrder_iff_isFullLattice.2 inferInstance
  rw [isMaximalOrder_iff_maximal]
  refine ⟨hΛ, fun Γ hΓ hle ↦ ?_⟩
  have : (Subalgebra.toSubmodule Γ).IsFullLattice F := isOrder_iff_isFullLattice.1 hΓ
  have : Module.Free R (Subalgebra.toSubmodule Γ) :=
    free_of_isLattice_of_pid (F := F) (Subalgebra.toSubmodule Γ)
  have : Module.Finite R (Subalgebra.toSubmodule Γ) := hΓ.finite
  let c₀ := Module.Free.chooseBasis R (Subalgebra.toSubmodule Γ)
  let _ : Fintype (Module.Free.ChooseBasisIndex R (Subalgebra.toSubmodule Γ)) :=
    Fintype.ofFinite _
  let c := c₀.reindex ((c₀.extendOfIsFullLattice F).indexEquiv (b.extendOfIsFullLattice F))
  have hc_mem : (LinearMap.BilinForm.toMatrix (c.extendOfIsFullLattice F)
      (Algebra.regularTraceForm F E)).det ∈ (1 : Submodule R F) := by
    refine discrSubmodule_le_one_of_isOrder hΓ ?_
    rw [discrSubmodule_eq_span_singleton_of_basis c]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨dΓ, hdΓ⟩ := Submodule.mem_one.1 hc_mem
  let T := LinearMap.toMatrix b c (Submodule.inclusion (Subalgebra.toSubmodule.monotone hle))
  have hdet := det_toMatrix_regularTraceForm_eq_mul_sq_of_le (F := F) hle b c
  rw [← hd, ← hdΓ, ← map_mul] at hdet
  have hd_eq : d = T.det * T.det * dΓ := by
    have h := IsFractionRing.injective R F hdet
    linear_combination h
  have hunit : IsUnit T.det := hsq T.det ⟨dΓ, by rw [hd_eq, mul_assoc]⟩
  exact (eq_of_le_of_isUnit_det_toMatrix hle b c hunit).ge

end DiscrSubmodulePID

section ConcreteWitnesses

/-- Over $\mathbb{Z} \subseteq \mathbb{Q}$, the codifferent of the bottom $\mathbb{Z}$-order
$\bot \subseteq \mathbb{Q}$ equals $\bot$ itself. -/
@[simp]
theorem codifferent_bot_int_rat :
    codifferent ℚ (⊥ : Subalgebra ℤ ℚ) = Subalgebra.toSubmodule (⊥ : Subalgebra ℤ ℚ) := by
  refine le_antisymm (fun x hx ↦ ?_) (le_codifferent_of_isOrder isOrder_bot)
  have h1 := mem_codifferent_iff.1 hx 1 (Subalgebra.one_mem _)
  rw [Algebra.regularTraceForm_eq_traceForm, Algebra.traceForm_apply, mul_one,
    Algebra.trace_self_apply] at h1
  rwa [Algebra.toSubmodule_bot]

/-- Over $\mathbb{Z} \subseteq \mathbb{Q}$, the order discriminant submodule of
$\bot \subseteq \mathbb{Q}$ equals $(1 : \mathrm{Submodule}\,\mathbb{Z}\,\mathbb{Q})$. -/
@[simp]
theorem discrSubmodule_bot_int_rat :
    discrSubmodule ℚ (⊥ : Subalgebra ℤ ℚ) = (1 : Submodule ℤ ℚ) := by
  refine le_antisymm (discrSubmodule_le_one_of_isOrder isOrder_bot) (Submodule.one_le.2 ?_)
  have hfin : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  let e : Fin (Module.finrank ℚ ℚ) ≃ Fin 1 := finCongr hfin
  let x : Fin (Module.finrank ℚ ℚ) → (⊥ : Subalgebra ℤ ℚ) := fun _ ↦ 1
  have hmat : (1 : ℚ) =
      (Matrix.of fun i j ↦ Algebra.regularTraceForm ℚ ℚ (x i : ℚ) (x j : ℚ)).det := by
    have h1 : (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℚ)).det = 1 := by simp
    rw [← h1, ← Matrix.det_reindex_self e.symm]
    congr 1
    ext i j
    simp [x, Algebra.regularTraceForm_eq_traceForm]
  rw [hmat]
  exact det_mem_discrSubmodule x

/-- In $M_2(\mathbb{Q})$, the scalar matrix $\frac{1}{2} I_2$ belongs to the regular-trace
codifferent of $\mathcal{M}_2(\mathbb{Z}, \mathbb{Q})$ (`matrixOrder ℤ ℚ (Fin 2)`) because
$B_{M_2(\mathbb{Q})/\mathbb{Q}}(\frac{1}{2} I_2, Y) = \mathrm{tr}(Y) \in \mathbb{Z}$ for every
$Y \in \mathcal{M}_2(\mathbb{Z}, \mathbb{Q})$. -/
theorem half_one_mem_codifferent_matrixOrder_fin_two :
    ((2⁻¹ : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ)) ∈ codifferent ℚ (matrixOrder ℤ ℚ (Fin 2)) := by
  rw [mem_codifferent_iff]
  intro Y hY
  rw [mem_matrixOrder_iff] at hY
  obtain ⟨a₀₀, ha₀₀⟩ := hY 0 0
  obtain ⟨a₁₁, ha₁₁⟩ := hY 1 1
  rw [Algebra.regularTraceForm_matrix_apply, smul_mul_assoc, one_mul, Matrix.trace_smul,
    Fintype.card_fin, smul_eq_mul, ← mul_assoc]
  have htwo : ((2 : ℕ) : ℚ) * (2⁻¹ : ℚ) = 1 := by norm_num
  rw [htwo, one_mul, Matrix.trace_fin_two]
  refine Submodule.mem_one.2 ⟨a₀₀ + a₁₁, ?_⟩
  simpa using congrArg₂ (· + ·) ha₀₀ ha₁₁

/-- The scalar matrix $\frac{1}{2} I_2 \in M_2(\mathbb{Q})$ does not belong to
`matrixOrder ℤ ℚ (Fin 2)`. -/
theorem half_one_notMem_matrixOrder_fin_two :
    ((2⁻¹ : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ)) ∉ matrixOrder ℤ ℚ (Fin 2) := by
  intro hmem
  obtain ⟨a₀₀, ha₀₀⟩ := (mem_matrixOrder_iff.1 hmem) 0 0
  have hval : (a₀₀ : ℚ) = 2⁻¹ := by simpa using ha₀₀
  have hmul : (2 : ℚ) * (a₀₀ : ℚ) = 1 := by rw [hval]; norm_num
  have hint : 2 * a₀₀ = 1 := by exact_mod_cast hmul
  omega

/-- **Strict codifferent inclusion in $M_2(\mathbb{Q})$.** The standard integer matrix subalgebra
$\Lambda_2 = \mathcal{M}_2(\mathbb{Z}, \mathbb{Q})$ (`matrixOrder ℤ ℚ (Fin 2)`) is a maximal
$\mathbb{Z}$-order in $M_2(\mathbb{Q})$ whose regular-trace codifferent $\Lambda_2^\sharp$ strictly
contains $\Lambda_2$. -/
theorem lt_codifferent_matrixOrder_fin_two :
    IsMaximalOrder ℚ (matrixOrder ℤ ℚ (Fin 2)) ∧
      Subalgebra.toSubmodule (matrixOrder ℤ ℚ (Fin 2)) <
        codifferent ℚ (matrixOrder ℤ ℚ (Fin 2)) :=
  ⟨matrixOrder_isMaximalOrder ℤ ℚ (Fin 2),
    lt_of_le_not_ge (le_codifferent_of_isOrder (matrixOrder_isOrder ℤ ℚ (Fin 2))) fun hge ↦
      half_one_notMem_matrixOrder_fin_two (hge half_one_mem_codifferent_matrixOrder_fin_two)⟩

/-- There exists a nontrivial self-dual $\mathbb{Z}$-order in $\mathbb{Q}$ over $\mathbb{Q}$
with nonzero order discriminant submodule. -/
theorem exists_isOrder_selfDual_codifferent :
    ∃ Λ : Subalgebra ℤ ℚ,
      Nontrivial Λ ∧ IsOrder ℚ Λ ∧
        codifferent ℚ Λ = Subalgebra.toSubmodule Λ ∧ discrSubmodule ℚ Λ ≠ ⊥ := by
  refine ⟨⊥, inferInstance, isOrder_bot, codifferent_bot_int_rat, ?_⟩
  rw [discrSubmodule_bot_int_rat]
  intro hbot
  have h1 : (1 : ℚ) ∈ (⊥ : Submodule ℤ ℚ) := hbot ▸ Submodule.mem_one.2 ⟨1, map_one _⟩
  exact one_ne_zero ((Submodule.mem_bot ℤ).1 h1)

/-- There exists a nontrivial maximal $\mathbb{Z}$-order in $M_2(\mathbb{Q})$ over $\mathbb{Q}$
whose regular-trace codifferent strictly contains it. -/
theorem exists_isMaximalOrder_lt_codifferent :
    ∃ Λ : Subalgebra ℤ (Matrix (Fin 2) (Fin 2) ℚ),
      Nontrivial Λ ∧ IsMaximalOrder ℚ Λ ∧
        Subalgebra.toSubmodule Λ < codifferent ℚ Λ :=
  ⟨matrixOrder ℤ ℚ (Fin 2), inferInstance, lt_codifferent_matrixOrder_fin_two⟩

/-- In the nontrivial algebra $M_2(\mathbb{Q})$, the congruence Eichler $\mathbb{Z}$-order
`eichlerUpperOrder ℤ ℚ (Ideal.span {(2 : ℤ)})` has strictly smaller order discriminant submodule
than the maximal matrix order `matrixOrder ℤ ℚ (Fin 2)`. -/
theorem discrSubmodule_eichlerUpperOrder_int_two_lt_matrixOrder :
    discrSubmodule ℚ (eichlerUpperOrder ℤ ℚ (Ideal.span {(2 : ℤ)})) <
      discrSubmodule ℚ (matrixOrder ℤ ℚ (Fin 2)) := by
  have hle : eichlerUpperOrder ℤ ℚ (Ideal.span {(2 : ℤ)}) ≤ matrixOrder ℤ ℚ (Fin 2) :=
    eichlerUpperOrder_le_matrixOrder ℤ ℚ _
  have hlt : eichlerUpperOrder ℤ ℚ (Ideal.span {(2 : ℤ)}) < matrixOrder ℤ ℚ (Fin 2) :=
    eichlerUpperOrder_span_singleton_lt_matrixOrder ℤ ℚ
      (fun h ↦ by rcases Int.isUnit_iff.1 h with h | h <;> omega)
  have hsep : (Algebra.regularTraceForm ℚ (Matrix (Fin 2) (Fin 2) ℚ)).SeparatingLeft := by
    intro A hA
    ext i j
    have h := hA (Matrix.single j i (1 : ℚ))
    rw [Algebra.regularTraceForm_matrix_apply, Fintype.card_fin] at h
    rcases mul_eq_zero.1 h with h2 | htr
    · norm_num at h2
    · fin_cases i <;> fin_cases j <;>
        simpa [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]
          using htr
  have hB : (Algebra.regularTraceForm ℚ (Matrix (Fin 2) (Fin 2) ℚ)).Nondegenerate :=
    ⟨hsep, fun A hA ↦ hsep A fun C ↦ by rw [Algebra.regularTraceForm_comm]; exact hA C⟩
  refine lt_of_le_of_ne (discrSubmodule_mono hle) fun heq ↦ hlt.ne ?_
  exact eq_of_le_of_discrSubmodule_eq hB
    eichlerUpperOrder_int_two_isEichlerOrder_and_not_isMaximalOrder.1.isOrder
    (matrixOrder_isOrder ℤ ℚ (Fin 2)) hle heq

end ConcreteWitnesses

end TauCeti.IntegralOrder
