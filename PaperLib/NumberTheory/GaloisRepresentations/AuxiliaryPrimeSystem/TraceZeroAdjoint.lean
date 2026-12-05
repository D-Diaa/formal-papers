module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Trace-Zero Adjoint Space, Regular Frobenius Splitting, and Inertia Quotients

This module develops the local linear-algebraic and arithmetic foundations of the trace-zero
adjoint representation $\mathrm{ad}^0 = \mathfrak{sl}_2(k)$ and level-$N$ auxiliary congruence
primes in the Taylor--Wiles patching method for two-dimensional Galois representations. Working
over an arbitrary field $k$ on genuine $2 \times 2$ matrix and cyclic unit-group carriers, we
construct the Chevalley basis $(H, E, F)$ of $\mathfrak{sl}_2(k)$, the conjugation representation
$\mathrm{Ad} : \mathrm{GL}_2(k) \to \mathrm{Aut}_k(\mathfrak{sl}_2(k))$, and the invariant trace
bilinear pairing $\langle X, Y \rangle = \mathrm{tr}(X Y)$, proving its $\mathrm{Ad}$-invariance,
Gram determinant $-2$, and nondegeneracy with explicit dual reconstruction whenever $2 \neq 0$ in
$k$. For any regular diagonal Frobenius element $\mathrm{diag}(\alpha, \beta)$ with
$\alpha \neq \beta$, we establish the exact one-dimensional invariant line $k \cdot H$, the
two-dimensional root image $\mathrm{span}_k\{E, F\}$, the trace-orthogonal internal direct sum
$\mathrm{ad}^0 = (\mathrm{ad}^0)^{\mathrm{Frob}} \oplus
(\mathrm{Ad}(g) - \mathrm{id})\mathrm{ad}^0$, one-dimensional coinvariants, and cyclotomic
Tate-twist invariance at $q \equiv 1 \pmod{p^N}$ with canonical Cartan separation. Finally, for
any level-$N$ Taylor--Wiles congruence prime $q \equiv 1 \pmod{p^N}$ ($q \neq p$), we construct a
surjective group homomorphism $(\mathbb{Z}/q\mathbb{Z})^\times \twoheadrightarrow \Delta_{q, N} =
\mathrm{Multiplicative}(\mathbb{Z}/p^N\mathbb{Z})$ of cardinality $p^N$, prove its polynomial and
group-ring annihilation identities, and provide concrete witnesses and sharpness counterexamples.

## Main declarations

In `namespace NumberTheory.GaloisRepresentations.AuxiliaryPrimeSystem.TraceZeroAdjoint`:

- `traceZeroSubmodule`, `cartanH`, `rootE`, `rootF`, `chevalleyBasis`, `finrank_traceZeroSubmodule`:
  the trace-zero $k$-submodule $\mathfrak{sl}_2(k) \subseteq M_2(k)$, Chevalley basis $(H, E, F)$,
  Lie bracket identities, and exact dimension $3$.
- `adjointAction`, `adjointMonoidHom`, `tracePairing`, `det_chevalleyGramMatrix`,
  `tracePairing_nondegenerate_left`, `tracePairingDualEquiv`: conjugation action
  $X \mapsto g X g^{-1}$, group homomorphism laws, $\mathrm{Ad}$-invariant trace pairing,
  Chevalley Gram determinant $-2$, and nondegeneracy / dual isomorphism when $2 \neq 0$.
- `RegularDiagonalFrobenius`, `diagUnit`, `frobeniusFixedSubspace`, `frobeniusImageSubspace`,
  `finrank_frobeniusFixedSubspace_eq_one`, `isCompl_frobeniusFixed_frobeniusImage`,
  `finrank_frobeniusCoinvariants_eq_one`, `cartanProjection`, `tateTwistedAdjoint`: regular
  semisimple Frobenius splitting, $1$-dimensional invariants and coinvariants, trace-orthogonal
  direct sum, Tate-twist invariance at $q \equiv 1 \pmod{p^N}$, and Cartan separation.
- `IsTaylorWilesPrimeMod`, `inertiaQuotientHom`, `inertiaQuotientHom_surjective`,
  `natCard_multiplicative_zmod_pow`, `isCyclic_zmod_units_fact`, `natCard_zmod_units_fact`,
  `groupRing_pow_sub_one_eq_zero`, `groupRing_augmentation_pow_eq_zero_charP`,
  `scalar_frobenius_fixed_finrank_eq_three`, `char_two_tracePairing_degenerate_on_cartanH`:
  Taylor--Wiles primes, inertia surjection onto $\Delta_{q, N}$, and sharpness counterexamples.

## References

- R. Taylor and A. Wiles (1995), *Ring-theoretic properties of certain Hecke algebras*,
  Ann. of Math. 141, 553--572, Section 1.
- A. Wiles (1995), *Modular elliptic curves and Fermat's Last Theorem*,
  Ann. of Math. 141, 443--551, Section 1.
- F. Diamond (1997), *The Taylor--Wiles method for modules*, Invent. Math. 128, 379--391.
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.AuxiliaryPrimeSystem.TraceZeroAdjoint

/-! ### Part 1: Trace-Zero Adjoint Space $\mathfrak{sl}_2(k)$, Chevalley Basis, and Pairing -/

private lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma matrix_fin2_ext {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  rcases fin2_eq_zero_or_one i with rfl | rfl
  · rcases fin2_eq_zero_or_one j with rfl | rfl
    · exact h00
    · exact h01
  · rcases fin2_eq_zero_or_one j with rfl | rfl
    · exact h10
    · exact h11

private lemma trace_fin2_eq {R : Type*} [AddCommMonoid R] (A : Matrix (Fin 2) (Fin 2) R) :
    Matrix.trace A = A 0 0 + A 1 1 := by
  rw [Matrix.trace, Fin.sum_univ_two]
  rfl

private lemma mul_fin2_apply {R : Type*} [Semiring R] (A B : Matrix (Fin 2) (Fin 2) R)
    (i j : Fin 2) : (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

/-- The $k$-submodule $\mathrm{ad}^0(k) = \mathfrak{sl}_2(k)$ of $2 \times 2$ matrices over $k$
with vanishing trace (`\label{def:tza-trace-zero-chevalley}`). -/
def traceZeroSubmodule (k : Type*) [Field k] : Submodule k (Matrix (Fin 2) (Fin 2) k) where
  carrier := {A | Matrix.trace A = 0}
  add_mem' {A B} hA hB := by
    change Matrix.trace (A + B) = 0
    rw [Matrix.trace_add, hA, hB, add_zero]
  zero_mem' := Matrix.trace_zero (Fin 2) k
  smul_mem' c {A} hA := by
    change Matrix.trace (c • A) = 0
    rw [Matrix.trace_smul, hA, smul_zero]

@[scoped simp]
theorem mem_traceZeroSubmodule_iff {k : Type*} [Field k] (A : Matrix (Fin 2) (Fin 2) k) :
    A ∈ traceZeroSubmodule k ↔ Matrix.trace A = 0 := Iff.rfl

/-- Membership in `traceZeroSubmodule k` is equivalent to $A_{0,0} + A_{1,1} = 0$. -/
theorem mem_traceZeroSubmodule_iff_add_diag_eq_zero {k : Type*} [Field k]
    (A : Matrix (Fin 2) (Fin 2) k) : A ∈ traceZeroSubmodule k ↔ A 0 0 + A 1 1 = 0 := by
  rw [mem_traceZeroSubmodule_iff, trace_fin2_eq]

/-- Every matrix $X \in \mathrm{ad}^0(k)$ satisfies $X_{1,1} = - X_{0,0}$. -/
theorem entry_one_one_eq_neg {k : Type*} [Field k] (X : traceZeroSubmodule k) :
    X.1 1 1 = -X.1 0 0 :=
  eq_neg_of_add_eq_zero_right ((mem_traceZeroSubmodule_iff_add_diag_eq_zero X.1).mp X.2)

/-- Two trace-zero $2 \times 2$ matrices agree iff entries $(0,0)$, $(0,1)$, and $(1,0)$ agree. -/
@[ext] theorem traceZeroSubmodule_ext {k : Type*} [Field k] {X Y : traceZeroSubmodule k}
    (h00 : X.1 0 0 = Y.1 0 0) (h01 : X.1 0 1 = Y.1 0 1) (h10 : X.1 1 0 = Y.1 1 0) : X = Y :=
  Subtype.ext (matrix_fin2_ext h00 h01 h10
    (by rw [entry_one_one_eq_neg, entry_one_one_eq_neg, h00]))

/-- The Cartan basis element $H = \mathrm{diag}(1, -1)$ (`\label{def:tza-trace-zero-chevalley}`). -/
def cartanH (k : Type*) [Field k] : traceZeroSubmodule k := ⟨Matrix.diagonal ![1, -1], by simp⟩

/-- The upper Chevalley root element $E = E_{0,1}$ (`\label{def:tza-trace-zero-chevalley}`). -/
def rootE (k : Type*) [Field k] : traceZeroSubmodule k := ⟨Matrix.single 0 1 1, by simp⟩

/-- The lower Chevalley root element $F = E_{1,0}$ (`\label{def:tza-trace-zero-chevalley}`). -/
def rootF (k : Type*) [Field k] : traceZeroSubmodule k := ⟨Matrix.single 1 0 1, by simp⟩

@[scoped simp] theorem cartanH_apply_zero_zero (k : Type*) [Field k] : (cartanH k).1 0 0 = 1 := rfl

@[scoped simp] theorem cartanH_apply_zero_one (k : Type*) [Field k] : (cartanH k).1 0 1 = 0 := rfl

@[scoped simp] theorem cartanH_apply_one_zero (k : Type*) [Field k] : (cartanH k).1 1 0 = 0 := rfl

@[scoped simp] theorem cartanH_apply_one_one (k : Type*) [Field k] : (cartanH k).1 1 1 = -1 := rfl

@[scoped simp] theorem rootE_apply_zero_zero (k : Type*) [Field k] : (rootE k).1 0 0 = 0 := rfl

@[scoped simp] theorem rootE_apply_zero_one (k : Type*) [Field k] : (rootE k).1 0 1 = 1 := rfl

@[scoped simp] theorem rootE_apply_one_zero (k : Type*) [Field k] : (rootE k).1 1 0 = 0 := rfl

@[scoped simp] theorem rootE_apply_one_one (k : Type*) [Field k] : (rootE k).1 1 1 = 0 := rfl

@[scoped simp] theorem rootF_apply_zero_zero (k : Type*) [Field k] : (rootF k).1 0 0 = 0 := rfl

@[scoped simp] theorem rootF_apply_zero_one (k : Type*) [Field k] : (rootF k).1 0 1 = 0 := rfl

@[scoped simp] theorem rootF_apply_one_zero (k : Type*) [Field k] : (rootF k).1 1 0 = 1 := rfl

@[scoped simp] theorem rootF_apply_one_one (k : Type*) [Field k] : (rootF k).1 1 1 = 0 := rfl

/-- The Cartan generator $H$ is nonzero over every field $k$. -/
theorem cartanH_ne_zero (k : Type*) [Field k] : cartanH k ≠ 0 :=
  fun h ↦ one_ne_zero (congrArg (fun X ↦ X.1 0 0) h)

/-- The upper root generator $E$ is nonzero over every field $k$. -/
theorem rootE_ne_zero (k : Type*) [Field k] : rootE k ≠ 0 :=
  fun h ↦ one_ne_zero (congrArg (fun X ↦ X.1 0 1) h)

/-- The lower root generator $F$ is nonzero over every field $k$. -/
theorem rootF_ne_zero (k : Type*) [Field k] : rootF k ≠ 0 :=
  fun h ↦ one_ne_zero (congrArg (fun X ↦ X.1 1 0) h)

/-- Chevalley bracket $[H, E] = 2 E$ in $M_2(k)$ (`\label{prop:tza-chevalley-finrank}`). -/
theorem commutator_cartanH_rootE (k : Type*) [Field k] :
    (cartanH k).1 * (rootE k).1 - (rootE k).1 * (cartanH k).1 = (2 : k) • (rootE k).1 := by
  refine matrix_fin2_ext (by simp [mul_fin2_apply]) ?_ (by simp [mul_fin2_apply])
    (by simp [mul_fin2_apply])
  simp [mul_fin2_apply]
  ring

/-- Chevalley bracket $[H, F] = -2 F$ in $M_2(k)$ (`\label{prop:tza-chevalley-finrank}`). -/
theorem commutator_cartanH_rootF (k : Type*) [Field k] :
    (cartanH k).1 * (rootF k).1 - (rootF k).1 * (cartanH k).1 = -(2 : k) • (rootF k).1 := by
  refine matrix_fin2_ext (by simp [mul_fin2_apply]) (by simp [mul_fin2_apply]) ?_
    (by simp [mul_fin2_apply])
  simp [mul_fin2_apply]
  ring

/-- Chevalley bracket $[E, F] = H$ in $M_2(k)$ (`\label{prop:tza-chevalley-finrank}`). -/
theorem commutator_rootE_rootF (k : Type*) [Field k] :
    (rootE k).1 * (rootF k).1 - (rootF k).1 * (rootE k).1 = (cartanH k).1 :=
  matrix_fin2_ext (by simp [mul_fin2_apply]) (by simp [mul_fin2_apply])
    (by simp [mul_fin2_apply]) (by simp [mul_fin2_apply])

/-- Every $X \in \mathrm{ad}^0(k)$ expands as $X = X_{0,0} H + X_{0,1} E + X_{1,0} F$
(`\label{prop:tza-chevalley-finrank}`). -/
theorem eq_chevalley_linear_combination {k : Type*} [Field k] (X : traceZeroSubmodule k) :
    X = X.1 0 0 • cartanH k + X.1 0 1 • rootE k + X.1 1 0 • rootF k :=
  traceZeroSubmodule_ext (by simp) (by simp) (by simp)

/-- Coordinate linear equivalence $\mathrm{ad}^0(k) \simeq_k (k^3)$ sending
$X \mapsto (X_{0,0}, X_{0,1}, X_{1,0})$ (`\label{prop:tza-chevalley-finrank}`). -/
def chevalleyCoordEquiv (k : Type*) [Field k] : traceZeroSubmodule k ≃ₗ[k] (Fin 3 → k) where
  toFun X := ![X.1 0 0, X.1 0 1, X.1 1 0]
  map_add' _ _ := List.ofFn_inj.mp (by simp)
  map_smul' _ _ := List.ofFn_inj.mp (by simp)
  invFun v := v 0 • cartanH k + v 1 • rootE k + v 2 • rootF k
  left_inv X := (eq_chevalley_linear_combination X).symm
  right_inv _ := List.ofFn_inj.mp (by simp)

@[scoped simp] theorem chevalleyCoordEquiv_symm_apply {k : Type*} [Field k] (v : Fin 3 → k) :
    (chevalleyCoordEquiv k).symm v = v 0 • cartanH k + v 1 • rootE k + v 2 • rootF k := rfl

/-- The Chevalley $k$-basis $(H, E, F)$ of `traceZeroSubmodule k` indexed by `Fin 3`
(`\label{prop:tza-chevalley-finrank}`). -/
noncomputable def chevalleyBasis (k : Type*) [Field k] :
    Module.Basis (Fin 3) k (traceZeroSubmodule k) :=
  Module.Basis.ofEquivFun (chevalleyCoordEquiv k)

@[scoped simp]
theorem chevalleyBasis_zero (k : Type*) [Field k] : chevalleyBasis k 0 = cartanH k := by
  simp [chevalleyBasis, Module.Basis.coe_ofEquivFun]

@[scoped simp] theorem chevalleyBasis_one (k : Type*) [Field k] : chevalleyBasis k 1 = rootE k := by
  simp [chevalleyBasis, Module.Basis.coe_ofEquivFun]

@[scoped simp] theorem chevalleyBasis_two (k : Type*) [Field k] : chevalleyBasis k 2 = rootF k := by
  simp [chevalleyBasis, Module.Basis.coe_ofEquivFun]

private lemma chevalleyBasis_eq_tuple (k : Type*) [Field k] :
    (chevalleyBasis k : Fin 3 → traceZeroSubmodule k) = ![cartanH k, rootE k, rootF k] :=
  List.ofFn_inj.mp (by simp)

/-- The Chevalley triple $(H, E, F)$ is $k$-linearly independent over every field $k$
(`\label{prop:tza-chevalley-finrank}`). -/
theorem linearIndependent_chevalley (k : Type*) [Field k] :
    LinearIndependent k ![cartanH k, rootE k, rootF k] := by
  rw [← chevalleyBasis_eq_tuple k]
  exact (chevalleyBasis k).linearIndependent

/-- The Chevalley elements $\{H, E, F\}$ span `traceZeroSubmodule k` over every field $k$
(`\label{prop:tza-chevalley-finrank}`). -/
theorem span_chevalley_eq_top (k : Type*) [Field k] :
    Submodule.span k ({cartanH k, rootE k, rootF k} : Set (traceZeroSubmodule k)) = ⊤ := by
  rw [eq_top_iff]
  intro X _
  rw [eq_chevalley_linear_combination X]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- The trace-zero adjoint space $\mathrm{ad}^0(k) = \mathfrak{sl}_2(k)$ has exact dimension $3$
over every field $k$ (`\label{prop:tza-chevalley-finrank}`). -/
theorem finrank_traceZeroSubmodule (k : Type*) [Field k] :
    Module.finrank k (traceZeroSubmodule k) = 3 :=
  (chevalleyCoordEquiv k).finrank_eq.trans (Module.finrank_fin_fun k)

private lemma trace_conj_unit {k : Type*} [Field k] (g : (Matrix (Fin 2) (Fin 2) k)ˣ)
    (A : Matrix (Fin 2) (Fin 2) k) :
    Matrix.trace (g.val * A * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) k)) = Matrix.trace A := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

private lemma conj_inv_conj {k : Type*} [Field k] (g : (Matrix (Fin 2) (Fin 2) k)ˣ)
    (A : Matrix (Fin 2) (Fin 2) k) :
    (↑g⁻¹ : Matrix (Fin 2) (Fin 2) k) *
      (g.val * A * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) k)) * g.val = A := by
  calc
    (↑g⁻¹ : Matrix (Fin 2) (Fin 2) k) *
          (g.val * A * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) k)) * g.val
        = ((↑g⁻¹ : Matrix (Fin 2) (Fin 2) k) * g.val) * A *
            ((↑g⁻¹ : Matrix (Fin 2) (Fin 2) k) * g.val) := by simp only [Matrix.mul_assoc]
    _ = A := by simp

/-- The adjoint conjugation action $\mathrm{Ad}(g)(X) = g X g^{-1}$ of a matrix unit
$g \in \mathrm{GL}_2(k)$ as a $k$-linear automorphism of `traceZeroSubmodule k`
(`\label{def:tza-adjoint-trace-pairing}`). -/
def adjointAction {k : Type*} [Field k] (g : (Matrix (Fin 2) (Fin 2) k)ˣ) :
    traceZeroSubmodule k ≃ₗ[k] traceZeroSubmodule k where
  toFun X := ⟨g.val * X.1 * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) k), by
    rw [mem_traceZeroSubmodule_iff, trace_conj_unit, X.2]⟩
  map_add' X Y := Subtype.ext (by
    change g.val * (X.1 + Y.1) * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) k) = _
    rw [Matrix.mul_add, Matrix.add_mul]
    rfl)
  map_smul' c X := Subtype.ext (by
    change g.val * (c • X.1) * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) k) = _
    rw [Matrix.mul_smul, Matrix.smul_mul]
    rfl)
  invFun X := ⟨(↑g⁻¹ : Matrix (Fin 2) (Fin 2) k) * X.1 * g.val, by
    have h_inv : (↑(g⁻¹)⁻¹ : Matrix (Fin 2) (Fin 2) k) = g.val := by simp
    rw [mem_traceZeroSubmodule_iff, ← h_inv, trace_conj_unit g⁻¹, X.2]⟩
  left_inv X := by exact Subtype.ext (conj_inv_conj g X.1)
  right_inv X := by exact Subtype.ext (by simpa using conj_inv_conj g⁻¹ X.1)

@[scoped simp]
theorem coe_adjointAction_apply {k : Type*} [Field k] (g : (Matrix (Fin 2) (Fin 2) k)ˣ)
    (X : traceZeroSubmodule k) :
    ((adjointAction g X : traceZeroSubmodule k) : Matrix (Fin 2) (Fin 2) k) =
      g.val * X.1 * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) k) := rfl

@[scoped simp]
theorem coe_adjointAction_symm_apply {k : Type*} [Field k] (g : (Matrix (Fin 2) (Fin 2) k)ˣ)
    (X : traceZeroSubmodule k) :
    (((adjointAction g).symm X : traceZeroSubmodule k) : Matrix (Fin 2) (Fin 2) k) =
      (↑g⁻¹ : Matrix (Fin 2) (Fin 2) k) * X.1 * g.val := rfl

/-- Identity law $\mathrm{Ad}(1) = \mathrm{id}$ (`\label{thm:tza-trace-pairing-nondegenerate}`). -/
@[scoped simp] theorem adjointAction_one (k : Type*) [Field k] :
    adjointAction (1 : (Matrix (Fin 2) (Fin 2) k)ˣ) =
      LinearEquiv.refl k (traceZeroSubmodule k) :=
  LinearEquiv.ext fun _ ↦ traceZeroSubmodule_ext (by simp) (by simp) (by simp)

/-- Pointwise composition law $\mathrm{Ad}(g h)(X) = \mathrm{Ad}(g)(\mathrm{Ad}(h)(X))$
(`\label{thm:tza-trace-pairing-nondegenerate}`). -/
theorem adjointAction_mul_apply {k : Type*} [Field k] (g h : (Matrix (Fin 2) (Fin 2) k)ˣ)
    (X : traceZeroSubmodule k) :
    adjointAction (g * h) X = adjointAction g (adjointAction h X) :=
  Subtype.ext (by simp only [coe_adjointAction_apply, Units.val_mul, mul_inv_rev, Matrix.mul_assoc])

/-- Multiplicative homomorphism law $\mathrm{Ad}(g h) = \mathrm{Ad}(g) \cdot \mathrm{Ad}(h)$
(`\label{thm:tza-trace-pairing-nondegenerate}`). -/
theorem adjointAction_mul {k : Type*} [Field k] (g h : (Matrix (Fin 2) (Fin 2) k)ˣ) :
    adjointAction (g * h) = adjointAction g * adjointAction h :=
  LinearEquiv.ext (adjointAction_mul_apply g h)

/-- Inversion law $\mathrm{Ad}(g^{-1}) = \mathrm{Ad}(g)^{-1}$
(`\label{thm:tza-trace-pairing-nondegenerate}`). -/
theorem adjointAction_inv {k : Type*} [Field k] (g : (Matrix (Fin 2) (Fin 2) k)ˣ) :
    adjointAction g⁻¹ = (adjointAction g).symm :=
  LinearEquiv.ext fun _ ↦ traceZeroSubmodule_ext (by simp) (by simp) (by simp)

/-- Bundled group homomorphism $\mathrm{Ad} : \mathrm{GL}_2(k) \to \mathrm{Aut}_k(\mathrm{ad}^0(k))$
(`\label{def:tza-adjoint-trace-pairing}`). -/
def adjointMonoidHom (k : Type*) [Field k] :
    (Matrix (Fin 2) (Fin 2) k)ˣ →* (traceZeroSubmodule k ≃ₗ[k] traceZeroSubmodule k) where
  toFun := adjointAction
  map_one' := adjointAction_one k
  map_mul' := adjointAction_mul

/-- The invariant trace pairing $\langle X, Y \rangle = \mathrm{tr}(X Y)$ on $\mathrm{ad}^0(k)$
(`\label{def:tza-adjoint-trace-pairing}`). -/
def tracePairing {k : Type*} [Field k] (X Y : traceZeroSubmodule k) : k :=
  Matrix.trace (X.1 * Y.1)

/-- Coordinate formula $\langle X, Y \rangle = 2 X_{0,0} Y_{0,0} + X_{0,1} Y_{1,0} +
X_{1,0} Y_{0,1}$. -/
theorem tracePairing_eq_coord {k : Type*} [Field k] (X Y : traceZeroSubmodule k) :
    tracePairing X Y =
      2 * (X.1 0 0 * Y.1 0 0) + X.1 0 1 * Y.1 1 0 + X.1 1 0 * Y.1 0 1 := by
  rw [tracePairing, trace_fin2_eq, mul_fin2_apply, mul_fin2_apply, entry_one_one_eq_neg X,
    entry_one_one_eq_neg Y]
  ring

/-- Symmetry $\langle X, Y \rangle = \langle Y, X \rangle$ of the trace pairing. -/
theorem tracePairing_symm {k : Type*} [Field k] (X Y : traceZeroSubmodule k) :
    tracePairing X Y = tracePairing Y X :=
  Matrix.trace_mul_comm X.1 Y.1

@[scoped simp] theorem tracePairing_cartanH_self (k : Type*) [Field k] :
    tracePairing (cartanH k) (cartanH k) = 2 := by simp [tracePairing_eq_coord]

@[scoped simp] theorem tracePairing_cartanH_rootE (k : Type*) [Field k] :
    tracePairing (cartanH k) (rootE k) = 0 := by simp [tracePairing_eq_coord]

@[scoped simp] theorem tracePairing_cartanH_rootF (k : Type*) [Field k] :
    tracePairing (cartanH k) (rootF k) = 0 := by simp [tracePairing_eq_coord]

@[scoped simp] theorem tracePairing_rootE_cartanH (k : Type*) [Field k] :
    tracePairing (rootE k) (cartanH k) = 0 := by simp [tracePairing_eq_coord]

@[scoped simp] theorem tracePairing_rootF_cartanH (k : Type*) [Field k] :
    tracePairing (rootF k) (cartanH k) = 0 := by simp [tracePairing_eq_coord]

@[scoped simp] theorem tracePairing_rootE_self (k : Type*) [Field k] :
    tracePairing (rootE k) (rootE k) = 0 := by simp [tracePairing_eq_coord]

@[scoped simp] theorem tracePairing_rootF_self (k : Type*) [Field k] :
    tracePairing (rootF k) (rootF k) = 0 := by simp [tracePairing_eq_coord]

@[scoped simp] theorem tracePairing_rootE_rootF (k : Type*) [Field k] :
    tracePairing (rootE k) (rootF k) = 1 := by simp [tracePairing_eq_coord]

@[scoped simp] theorem tracePairing_rootF_rootE (k : Type*) [Field k] :
    tracePairing (rootF k) (rootE k) = 1 := by simp [tracePairing_eq_coord]

/-- Bundled $k$-bilinear map $X \mapsto (Y \mapsto \langle X, Y \rangle)$ on `traceZeroSubmodule k`
(`\label{def:tza-adjoint-trace-pairing}`). -/
def tracePairingBilin (k : Type*) [Field k] :
    traceZeroSubmodule k →ₗ[k] traceZeroSubmodule k →ₗ[k] k where
  toFun X :=
    { toFun := fun Y ↦ tracePairing X Y
      map_add' := fun Y₁ Y₂ ↦ by
        simp only [tracePairing, Submodule.coe_add, Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c Y ↦ by
        simp only [tracePairing, SetLike.val_smul, Matrix.mul_smul, Matrix.trace_smul,
          RingHom.id_apply] }
  map_add' X₁ X₂ := LinearMap.ext fun Y ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, tracePairing,
      Submodule.coe_add, Matrix.add_mul, Matrix.trace_add]
  map_smul' c X := LinearMap.ext fun Y ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, tracePairing,
      SetLike.val_smul, Matrix.smul_mul, Matrix.trace_smul, RingHom.id_apply]

@[scoped simp] theorem tracePairingBilin_apply {k : Type*} [Field k] (X Y : traceZeroSubmodule k) :
    tracePairingBilin k X Y = tracePairing X Y := rfl

/-- Exact $\mathrm{Ad}(g)$-invariance $\langle \mathrm{Ad}(g)X, \mathrm{Ad}(g)Y \rangle =
\langle X, Y \rangle$ of the trace pairing (`\label{thm:tza-trace-pairing-nondegenerate}`). -/
theorem tracePairing_adjointAction {k : Type*} [Field k] (g : (Matrix (Fin 2) (Fin 2) k)ˣ)
    (X Y : traceZeroSubmodule k) :
    tracePairing (adjointAction g X) (adjointAction g Y) = tracePairing X Y := by
  unfold tracePairing
  rw [coe_adjointAction_apply, coe_adjointAction_apply]
  have h_mid :
      (g.val * X.1 * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) k)) *
          (g.val * Y.1 * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) k)) =
        g.val * (X.1 * Y.1) * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) k) := by
    calc
      (g.val * X.1 * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) k)) *
            (g.val * Y.1 * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) k))
          = g.val * X.1 * ((↑g⁻¹ : Matrix (Fin 2) (Fin 2) k) * g.val) * Y.1 *
              (↑g⁻¹ : Matrix (Fin 2) (Fin 2) k) := by simp only [Matrix.mul_assoc]
      _ = g.val * (X.1 * Y.1) * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) k) := by simp [Matrix.mul_assoc]
  rw [h_mid, trace_conj_unit]

/-- The $3 \times 3$ Gram matrix of `tracePairing` with respect to `chevalleyBasis k`
(`\label{def:tza-adjoint-trace-pairing}`). -/
noncomputable def chevalleyGramMatrix (k : Type*) [Field k] : Matrix (Fin 3) (Fin 3) k :=
  Matrix.of fun i j ↦ tracePairing (chevalleyBasis k i) (chevalleyBasis k j)

/-- The Chevalley Gram matrix has determinant $-2$ over every field $k$
(`\label{thm:tza-trace-pairing-nondegenerate}`). -/
theorem det_chevalleyGramMatrix (k : Type*) [Field k] :
    Matrix.det (chevalleyGramMatrix k) = -2 := by
  rw [Matrix.det_fin_three]
  simp [chevalleyGramMatrix]

/-- The Chevalley Gram determinant is nonzero if and only if $(2 : k) \neq 0$. -/
theorem det_chevalleyGramMatrix_ne_zero_iff (k : Type*) [Field k] :
    Matrix.det (chevalleyGramMatrix k) ≠ 0 ↔ (2 : k) ≠ 0 := by
  rw [det_chevalleyGramMatrix, neg_ne_zero]

/-- Left nondegeneracy of `tracePairing` whenever $(2 : k) \neq 0$
(`\label{thm:tza-trace-pairing-nondegenerate}`). -/
theorem tracePairing_nondegenerate_left {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    {X : traceZeroSubmodule k} (h : ∀ Y : traceZeroSubmodule k, tracePairing X Y = 0) : X = 0 := by
  have hH : 2 * X.1 0 0 = 0 := by simpa [tracePairing_eq_coord] using h (cartanH k)
  exact traceZeroSubmodule_ext ((mul_eq_zero.mp hH).resolve_left h2)
    (by simpa [tracePairing_eq_coord] using h (rootF k))
    (by simpa [tracePairing_eq_coord] using h (rootE k))

/-- Right nondegeneracy of `tracePairing` whenever $(2 : k) \neq 0$
(`\label{thm:tza-trace-pairing-nondegenerate}`). -/
theorem tracePairing_nondegenerate_right {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    {Y : traceZeroSubmodule k} (h : ∀ X : traceZeroSubmodule k, tracePairing X Y = 0) : Y = 0 :=
  tracePairing_nondegenerate_left h2 (fun X ↦ (tracePairing_symm Y X).trans (h X))

/-- Explicit $k$-linear isomorphism $\mathrm{ad}^0(k) \simeq_k (\mathrm{ad}^0(k))^*$ induced by
`tracePairing` whenever $(2 : k) \neq 0$, with explicit dual reconstruction
$\varphi \mapsto 2^{-1}\varphi(H) H + \varphi(F) E + \varphi(E) F$
(`\label{thm:tza-trace-pairing-nondegenerate}`). -/
def tracePairingDualEquiv {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    traceZeroSubmodule k ≃ₗ[k] Module.Dual k (traceZeroSubmodule k) where
  toFun := tracePairingBilin k
  map_add' := (tracePairingBilin k).map_add
  map_smul' := (tracePairingBilin k).map_smul
  invFun φ := (2⁻¹ * φ (cartanH k)) • cartanH k + φ (rootF k) • rootE k + φ (rootE k) • rootF k
  left_inv X := traceZeroSubmodule_ext (by simp [tracePairing_eq_coord, h2])
    (by simp [tracePairing_eq_coord]) (by simp [tracePairing_eq_coord])
  right_inv φ := LinearMap.ext fun Y ↦ by
    change tracePairing
      ((2⁻¹ * φ (cartanH k)) • cartanH k + φ (rootF k) • rootE k + φ (rootE k) • rootF k) Y = φ Y
    conv_rhs => rw [eq_chevalley_linear_combination Y]
    rw [tracePairing_eq_coord]
    simp only [map_add, map_smul, smul_eq_mul, Submodule.coe_add, Matrix.add_apply,
      SetLike.val_smul, Matrix.smul_apply, cartanH_apply_zero_zero, cartanH_apply_zero_one,
      cartanH_apply_one_zero, rootE_apply_zero_zero, rootE_apply_zero_one, rootE_apply_one_zero,
      rootF_apply_zero_zero, rootF_apply_zero_one, rootF_apply_one_zero]
    calc
      2 * ((2⁻¹ * φ (cartanH k) * 1 + φ (rootF k) * 0 + φ (rootE k) * 0) * Y.1 0 0) +
            (2⁻¹ * φ (cartanH k) * 0 + φ (rootF k) * 1 + φ (rootE k) * 0) * Y.1 1 0 +
            (2⁻¹ * φ (cartanH k) * 0 + φ (rootF k) * 0 + φ (rootE k) * 1) * Y.1 0 1
          = (2 * 2⁻¹) * φ (cartanH k) * Y.1 0 0 + Y.1 0 1 * φ (rootE k) +
              Y.1 1 0 * φ (rootF k) := by ring
      _ = Y.1 0 0 * φ (cartanH k) + Y.1 0 1 * φ (rootE k) + Y.1 1 0 * φ (rootF k) := by
            rw [mul_inv_cancel₀ h2]
            ring

/-! ### Part 2: Regular Semisimple Frobenius Splitting and Tate-Twisted Invariants -/

/-- The invertible diagonal $2 \times 2$ matrix unit $\mathrm{diag}(\alpha, \beta) \in
\mathrm{GL}_2(k)$ associated to units $\alpha, \beta \in k^\times$
(`\label{def:tza-regular-frobenius}`). -/
def diagUnit {k : Type*} [Field k] (α β : kˣ) : (Matrix (Fin 2) (Fin 2) k)ˣ where
  val := Matrix.diagonal ![(α : k), (β : k)]
  inv := Matrix.diagonal ![(↑α⁻¹ : k), (↑β⁻¹ : k)]
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    exact matrix_fin2_ext (by simp) (by simp) (by simp) (by simp)
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    exact matrix_fin2_ext (by simp) (by simp) (by simp) (by simp)

@[scoped simp] theorem val_diagUnit {k : Type*} [Field k] (α β : kˣ) :
    (diagUnit α β : Matrix (Fin 2) (Fin 2) k) = Matrix.diagonal ![(α : k), (β : k)] := rfl

@[scoped simp] theorem val_diagUnit_inv {k : Type*} [Field k] (α β : kˣ) :
    (↑(diagUnit α β)⁻¹ : Matrix (Fin 2) (Fin 2) k) =
      Matrix.diagonal ![(↑α⁻¹ : k), (↑β⁻¹ : k)] := rfl

/-- Data of a regular semisimple diagonal Frobenius element over $k$, consisting of distinct
eigenvalue units $\alpha \neq \beta$ in $k^\times$ (`\label{def:tza-regular-frobenius}`). -/
structure RegularDiagonalFrobenius (k : Type*) [Field k] where
  /-- First Frobenius eigenvalue unit $\alpha \in k^\times$. -/
  α : kˣ
  /-- Second Frobenius eigenvalue unit $\beta \in k^\times$. -/
  β : kˣ
  /-- Regularity condition $\alpha \neq \beta$ distinguishing the two Frobenius eigenvalues. -/
  h_distinct : α ≠ β

/-- The matrix unit $\mathrm{diag}(\alpha, \beta) \in \mathrm{GL}_2(k)$ attached to `F`
(`\label{def:tza-regular-frobenius}`). -/
def RegularDiagonalFrobenius.unit {k : Type*} [Field k] (F : RegularDiagonalFrobenius k) :
    (Matrix (Fin 2) (Fin 2) k)ˣ := diagUnit F.α F.β

/-- Under $\alpha \neq \beta$, the upper root eigenvalue ratio $\alpha \beta^{-1}$ is not $1$
(`\label{lem:tza-root-eigenaction}`). -/
theorem RegularDiagonalFrobenius.mul_inv_ne_one {k : Type*} [Field k]
    (F : RegularDiagonalFrobenius k) : F.α * F.β⁻¹ ≠ 1 :=
  fun h ↦ F.h_distinct (mul_inv_eq_one.mp h)

/-- Under $\alpha \neq \beta$, the lower root eigenvalue ratio $\alpha^{-1} \beta$ is not $1$
(`\label{lem:tza-root-eigenaction}`). -/
theorem RegularDiagonalFrobenius.inv_mul_ne_one {k : Type*} [Field k]
    (F : RegularDiagonalFrobenius k) : F.α⁻¹ * F.β ≠ 1 := by
  intro h
  have h_eq : F.β = F.α := by
    calc
      F.β = F.α * (F.α⁻¹ * F.β) := by simp
      _ = F.α * 1 := by rw [h]
      _ = F.α := mul_one F.α
  exact F.h_distinct h_eq.symm

/-- Scalar nonvanishing $(\alpha \beta^{-1} : k) - 1 \neq 0$ for a regular diagonal Frobenius. -/
theorem RegularDiagonalFrobenius.eigenRatioE_sub_one_ne_zero {k : Type*} [Field k]
    (F : RegularDiagonalFrobenius k) : ((F.α * F.β⁻¹ : kˣ) : k) - 1 ≠ 0 :=
  fun h ↦ F.mul_inv_ne_one (Units.ext (sub_eq_zero.mp h))

/-- Scalar nonvanishing $(\alpha^{-1} \beta : k) - 1 \neq 0$ for a regular diagonal Frobenius. -/
theorem RegularDiagonalFrobenius.eigenRatioF_sub_one_ne_zero {k : Type*} [Field k]
    (F : RegularDiagonalFrobenius k) : ((F.α⁻¹ * F.β : kˣ) : k) - 1 ≠ 0 :=
  fun h ↦ F.inv_mul_ne_one (Units.ext (sub_eq_zero.mp h))

/-- Diagonal conjugation preserves the $(0,0)$ Cartan coordinate of any $X \in \mathrm{ad}^0(k)$. -/
@[scoped simp] theorem adjointAction_diagUnit_entry_zero_zero {k : Type*} [Field k] (α β : kˣ)
    (X : traceZeroSubmodule k) : (adjointAction (diagUnit α β) X).1 0 0 = X.1 0 0 := by
  rw [coe_adjointAction_apply, val_diagUnit, val_diagUnit_inv, mul_fin2_apply, mul_fin2_apply,
    mul_fin2_apply]
  simp only [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
    not_false_eq_true, Matrix.cons_val_zero, zero_mul, mul_zero, add_zero]
  rw [mul_right_comm, Units.mul_inv, one_mul]

/-- Diagonal conjugation scales the $(0,1)$ upper-root coordinate by $\alpha \beta^{-1}$. -/
@[scoped simp] theorem adjointAction_diagUnit_entry_zero_one {k : Type*} [Field k] (α β : kˣ)
    (X : traceZeroSubmodule k) :
    (adjointAction (diagUnit α β) X).1 0 1 = ((α * β⁻¹ : kˣ) : k) * X.1 0 1 := by
  rw [coe_adjointAction_apply, val_diagUnit, val_diagUnit_inv, mul_fin2_apply, mul_fin2_apply,
    mul_fin2_apply, Units.val_mul]
  simp only [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one,
    not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    zero_mul, mul_zero, add_zero, zero_add]
  ring

/-- Diagonal conjugation scales the $(1,0)$ lower-root coordinate by $\alpha^{-1} \beta$. -/
@[scoped simp] theorem adjointAction_diagUnit_entry_one_zero {k : Type*} [Field k] (α β : kˣ)
    (X : traceZeroSubmodule k) :
    (adjointAction (diagUnit α β) X).1 1 0 = ((α⁻¹ * β : kˣ) : k) * X.1 1 0 := by
  rw [coe_adjointAction_apply, val_diagUnit, val_diagUnit_inv, mul_fin2_apply, mul_fin2_apply,
    mul_fin2_apply, Units.val_mul]
  simp only [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, one_ne_zero,
    not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    zero_mul, mul_zero, add_zero, zero_add]
  ring

/-- Eigen-action $\mathrm{Ad}(\mathrm{diag}(\alpha, \beta))(H) = H$
(`\label{lem:tza-root-eigenaction}`). -/
@[scoped simp] theorem adjointAction_diagUnit_cartanH {k : Type*} [Field k] (α β : kˣ) :
    adjointAction (diagUnit α β) (cartanH k) = cartanH k :=
  traceZeroSubmodule_ext (by simp) (by simp) (by simp)

/-- Eigen-action $\mathrm{Ad}(\mathrm{diag}(\alpha, \beta))(E) = (\alpha \beta^{-1}) E$
(`\label{lem:tza-root-eigenaction}`). -/
@[scoped simp] theorem adjointAction_diagUnit_rootE {k : Type*} [Field k] (α β : kˣ) :
    adjointAction (diagUnit α β) (rootE k) = ((α * β⁻¹ : kˣ) : k) • rootE k :=
  traceZeroSubmodule_ext (by simp) (by simp) (by simp)

/-- Eigen-action $\mathrm{Ad}(\mathrm{diag}(\alpha, \beta))(F) = (\alpha^{-1} \beta) F$
(`\label{lem:tza-root-eigenaction}`). -/
@[scoped simp] theorem adjointAction_diagUnit_rootF {k : Type*} [Field k] (α β : kˣ) :
    adjointAction (diagUnit α β) (rootF k) = ((α⁻¹ * β : kˣ) : k) • rootF k :=
  traceZeroSubmodule_ext (by simp) (by simp) (by simp)

/-- Frobenius displacement $\mathrm{Ad}(g) - \mathrm{id}$ (`\label{def:tza-regular-frobenius}`). -/
def frobeniusDisplacement {k : Type*} [Field k] (g : (Matrix (Fin 2) (Fin 2) k)ˣ) :
    traceZeroSubmodule k →ₗ[k] traceZeroSubmodule k :=
  (adjointAction g).toLinearMap - LinearMap.id

@[scoped simp]
theorem frobeniusDisplacement_apply {k : Type*} [Field k] (g : (Matrix (Fin 2) (Fin 2) k)ˣ)
    (X : traceZeroSubmodule k) : frobeniusDisplacement g X = adjointAction g X - X := rfl

/-- Frobenius-invariant subspace $\ker(\mathrm{Ad}(g) - \mathrm{id})$
(`\label{def:tza-regular-frobenius}`). -/
def frobeniusFixedSubspace {k : Type*} [Field k] (g : (Matrix (Fin 2) (Fin 2) k)ˣ) :
    Submodule k (traceZeroSubmodule k) := LinearMap.ker (frobeniusDisplacement g)

@[scoped simp] theorem mem_frobeniusFixedSubspace_iff {k : Type*} [Field k]
    (g : (Matrix (Fin 2) (Fin 2) k)ˣ) (X : traceZeroSubmodule k) :
    X ∈ frobeniusFixedSubspace g ↔ adjointAction g X = X := by
  rw [frobeniusFixedSubspace, LinearMap.mem_ker, frobeniusDisplacement_apply, sub_eq_zero]

/-- Frobenius coboundary image $(\mathrm{Ad}(g) - \mathrm{id})(\mathrm{ad}^0(k))$
(`\label{def:tza-regular-frobenius}`). -/
def frobeniusImageSubspace {k : Type*} [Field k] (g : (Matrix (Fin 2) (Fin 2) k)ˣ) :
    Submodule k (traceZeroSubmodule k) := LinearMap.range (frobeniusDisplacement g)

/-- Frobenius coinvariant quotient $(\mathrm{ad}^0(k))_{\mathrm{Frob}}$
(`\label{def:tza-regular-frobenius}`). -/
abbrev FrobeniusCoinvariants {k : Type*} [Field k] (g : (Matrix (Fin 2) (Fin 2) k)ˣ) : Type _ :=
  traceZeroSubmodule k ⧸ frobeniusImageSubspace g

/-- Two-dimensional off-diagonal Chevalley root plane $\mathrm{span}_k\{E, F\}$
(`\label{def:tza-regular-frobenius}`). -/
def rootPlaneSubspace (k : Type*) [Field k] : Submodule k (traceZeroSubmodule k) :=
  Submodule.span k ({rootE k, rootF k} : Set (traceZeroSubmodule k))

/-- An element $X \in \mathrm{ad}^0(k)$ lies in `rootPlaneSubspace k` iff $X_{0,0} = 0$. -/
theorem mem_rootPlaneSubspace_iff {k : Type*} [Field k] (X : traceZeroSubmodule k) :
    X ∈ rootPlaneSubspace k ↔ X.1 0 0 = 0 := by
  constructor
  · intro hX
    refine Submodule.span_induction ?_ rfl ?_ ?_ hX
    · intro Y hY
      rcases Set.mem_insert_iff.mp hY with rfl | hF
      · rfl
      · rw [Set.mem_singleton_iff.mp hF]
        rfl
    · intro Y Z _ _ hY0 hZ0
      change Y.1 0 0 + Z.1 0 0 = 0
      rw [hY0, hZ0, add_zero]
    · intro c Y _ hY0
      change c * Y.1 0 0 = 0
      rw [hY0, mul_zero]
  · intro h00
    rw [eq_chevalley_linear_combination X, h00, zero_smul, zero_add]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- Canonical Cartan projection $\pi_{\mathrm{Cartan}}(X) = X_{0,0}$
(`\label{def:tza-regular-frobenius}`). -/
def cartanProjection (k : Type*) [Field k] : traceZeroSubmodule k →ₗ[k] k where
  toFun X := X.1 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[scoped simp] theorem cartanProjection_apply {k : Type*} [Field k] (X : traceZeroSubmodule k) :
    cartanProjection k X = X.1 0 0 := rfl

/-- For a regular diagonal Frobenius ($\alpha \neq \beta$), $(\mathrm{ad}^0(k))^{\mathrm{Frob}} =
k \cdot H$ (`\label{thm:tza-frobenius-direct-sum}`). -/
theorem frobeniusFixedSubspace_eq_span_cartanH {k : Type*} [Field k]
    (F : RegularDiagonalFrobenius k) :
    frobeniusFixedSubspace F.unit =
      Submodule.span k ({cartanH k} : Set (traceZeroSubmodule k)) := by
  ext X
  rw [mem_frobeniusFixedSubspace_iff, Submodule.mem_span_singleton]
  constructor
  · intro hX
    have h01_eq : ((F.α * F.β⁻¹ : kˣ) : k) * X.1 0 1 = X.1 0 1 := by
      simpa [RegularDiagonalFrobenius.unit] using congrArg (fun Y ↦ Y.1 0 1) hX
    have h01 : X.1 0 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination h01_eq :
        (((F.α * F.β⁻¹ : kˣ) : k) - 1) * X.1 0 1 = 0)).resolve_left F.eigenRatioE_sub_one_ne_zero
    have h10_eq : ((F.α⁻¹ * F.β : kˣ) : k) * X.1 1 0 = X.1 1 0 := by
      simpa [RegularDiagonalFrobenius.unit] using congrArg (fun Y ↦ Y.1 1 0) hX
    have h10 : X.1 1 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination h10_eq :
        (((F.α⁻¹ * F.β : kˣ) : k) - 1) * X.1 1 0 = 0)).resolve_left F.eigenRatioF_sub_one_ne_zero
    exact ⟨X.1 0 0, traceZeroSubmodule_ext (by simp) (by simp [h01]) (by simp [h10])⟩
  · rintro ⟨c, rfl⟩
    simp [RegularDiagonalFrobenius.unit]

/-- Linear isomorphism $(\mathrm{ad}^0(k))^{\mathrm{Frob}} \simeq_k k$ via `cartanProjection`. -/
def frobeniusFixedEquivField {k : Type*} [Field k] (F : RegularDiagonalFrobenius k) :
    frobeniusFixedSubspace F.unit ≃ₗ[k] k where
  toFun X := X.1.1 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨c • cartanH k, by
    rw [mem_frobeniusFixedSubspace_iff, map_smul]
    simp [RegularDiagonalFrobenius.unit]⟩
  left_inv X := by
    apply Subtype.ext
    have hmem : X.1 ∈ Submodule.span k ({cartanH k} : Set (traceZeroSubmodule k)) := by
      rw [← frobeniusFixedSubspace_eq_span_cartanH F]
      exact X.2
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    exact traceZeroSubmodule_ext (by simp [← hc]) (by simp [← hc]) (by simp [← hc])
  right_inv c := by simp

/-- Under a regular diagonal Frobenius ($\alpha \neq \beta$),
$\dim_k (\mathrm{ad}^0(k))^{\mathrm{Frob}} = 1$ (`\label{thm:tza-frobenius-direct-sum}`). -/
theorem finrank_frobeniusFixedSubspace_eq_one {k : Type*} [Field k]
    (F : RegularDiagonalFrobenius k) :
    Module.finrank k (frobeniusFixedSubspace F.unit) = 1 :=
  (frobeniusFixedEquivField F).finrank_eq.trans (CommSemiring.finrank_self k)

private lemma frobeniusDisplacement_root_combo {k : Type*} [Field k] (α β : kˣ) (cE cF : k) :
    frobeniusDisplacement (diagUnit α β) (cE • rootE k + cF • rootF k) =
      ((((α * β⁻¹ : kˣ) : k) - 1) * cE) • rootE k +
        ((((α⁻¹ * β : kˣ) : k) - 1) * cF) • rootF k := by
  refine traceZeroSubmodule_ext (by simp [frobeniusDisplacement]) ?_ ?_
  · simp [frobeniusDisplacement]
    ring
  · simp [frobeniusDisplacement]
    ring

/-- Under a regular diagonal Frobenius ($\alpha \neq \beta$),
$(\mathrm{Ad}(g) - \mathrm{id})(\mathrm{ad}^0(k)) = \mathrm{span}_k\{E, F\}$
(`\label{thm:tza-frobenius-direct-sum}`). -/
theorem frobeniusImageSubspace_eq_rootPlaneSubspace {k : Type*} [Field k]
    (F : RegularDiagonalFrobenius k) :
    frobeniusImageSubspace F.unit = rootPlaneSubspace k := by
  ext Y
  rw [frobeniusImageSubspace, LinearMap.mem_range, mem_rootPlaneSubspace_iff]
  constructor
  · rintro ⟨X, rfl⟩
    change (adjointAction F.unit X).1 0 0 - X.1 0 0 = 0
    simp [RegularDiagonalFrobenius.unit]
  · intro hY00
    let rE : k := ((F.α * F.β⁻¹ : kˣ) : k) - 1
    let rF : k := ((F.α⁻¹ * F.β : kˣ) : k) - 1
    refine ⟨(rE⁻¹ * Y.1 0 1) • rootE k + (rF⁻¹ * Y.1 1 0) • rootF k, ?_⟩
    rw [RegularDiagonalFrobenius.unit, frobeniusDisplacement_root_combo]
    change (rE * (rE⁻¹ * Y.1 0 1)) • rootE k + (rF * (rF⁻¹ * Y.1 1 0)) • rootF k = Y
    rw [← mul_assoc rE, mul_inv_cancel₀ F.eigenRatioE_sub_one_ne_zero, one_mul,
      ← mul_assoc rF, mul_inv_cancel₀ F.eigenRatioF_sub_one_ne_zero, one_mul]
    exact traceZeroSubmodule_ext (by simp [hY00]) (by simp) (by simp)

/-- Coordinate linear equivalence $\mathrm{span}_k\{E, F\} \simeq_k k^2$. -/
def rootPlaneCoordEquiv (k : Type*) [Field k] : rootPlaneSubspace k ≃ₗ[k] (Fin 2 → k) where
  toFun Y := ![Y.1.1 0 1, Y.1.1 1 0]
  map_add' _ _ := List.ofFn_inj.mp (by simp)
  map_smul' _ _ := List.ofFn_inj.mp (by simp)
  invFun v := ⟨v 0 • rootE k + v 1 • rootF k, by simp [mem_rootPlaneSubspace_iff]⟩
  left_inv Y := by
    apply Subtype.ext
    have h00 : Y.1.1 0 0 = 0 := (mem_rootPlaneSubspace_iff Y.1).mp Y.2
    exact traceZeroSubmodule_ext (by simp [h00]) (by simp) (by simp)
  right_inv _ := List.ofFn_inj.mp (by simp)

/-- The Chevalley root plane $\mathrm{span}_k\{E, F\}$ has exact dimension $2$. -/
theorem finrank_rootPlaneSubspace (k : Type*) [Field k] :
    Module.finrank k (rootPlaneSubspace k) = 2 :=
  (rootPlaneCoordEquiv k).finrank_eq.trans (Module.finrank_fin_fun k)

/-- Under a regular diagonal Frobenius ($\alpha \neq \beta$),
$\dim_k (\mathrm{Ad}(g) - \mathrm{id})(\mathrm{ad}^0(k)) = 2$
(`\label{thm:tza-frobenius-direct-sum}`). -/
theorem finrank_frobeniusImageSubspace_eq_two {k : Type*} [Field k]
    (F : RegularDiagonalFrobenius k) :
    Module.finrank k (frobeniusImageSubspace F.unit) = 2 := by
  rw [frobeniusImageSubspace_eq_rootPlaneSubspace F]
  exact finrank_rootPlaneSubspace k

/-- General trace-orthogonality between `frobeniusFixedSubspace g` and `frobeniusImageSubspace g`
for every $g \in \mathrm{GL}_2(k)$ (`\label{thm:tza-frobenius-direct-sum}`). -/
theorem tracePairing_eq_zero_of_mem_fixed_of_mem_image {k : Type*} [Field k]
    {g : (Matrix (Fin 2) (Fin 2) k)ˣ} {X Y : traceZeroSubmodule k}
    (hX : X ∈ frobeniusFixedSubspace g) (hY : Y ∈ frobeniusImageSubspace g) :
    tracePairing X Y = 0 := by
  rcases LinearMap.mem_range.mp hY with ⟨Z, rfl⟩
  have hXg : adjointAction g X = X := (mem_frobeniusFixedSubspace_iff g X).mp hX
  calc
    tracePairing X (frobeniusDisplacement g Z)
        = tracePairing X (adjointAction g Z) - tracePairing X Z :=
          map_sub (tracePairingBilin k X) _ _
    _ = tracePairing (adjointAction g X) (adjointAction g Z) - tracePairing X Z := by rw [hXg]
    _ = 0 := by rw [tracePairing_adjointAction, sub_self]

/-- Internal direct sum decomposition $\mathrm{ad}^0(k) = (\mathrm{ad}^0(k))^{\mathrm{Frob}} \oplus
(\mathrm{Ad}(g) - \mathrm{id})(\mathrm{ad}^0(k))$ (`\label{thm:tza-frobenius-direct-sum}`). -/
theorem isCompl_frobeniusFixed_frobeniusImage {k : Type*} [Field k]
    (F : RegularDiagonalFrobenius k) :
    IsCompl (frobeniusFixedSubspace F.unit) (frobeniusImageSubspace F.unit) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · ext X
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hfix, himg⟩ ↦ ?_, fun h0 ↦ h0.symm ▸ ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩
    rw [frobeniusImageSubspace_eq_rootPlaneSubspace F, mem_rootPlaneSubspace_iff] at himg
    rw [frobeniusFixedSubspace_eq_span_cartanH F, Submodule.mem_span_singleton] at hfix
    rcases hfix with ⟨c, rfl⟩
    have hc : c = 0 := by simpa using himg
    rw [hc, zero_smul]
  · ext X
    simp only [Submodule.mem_top, iff_true]
    have h_fix : X.1 0 0 • cartanH k ∈ frobeniusFixedSubspace F.unit := by
      rw [frobeniusFixedSubspace_eq_span_cartanH F]
      exact Submodule.mem_span_singleton.mpr ⟨X.1 0 0, rfl⟩
    have h_img : X.1 0 1 • rootE k + X.1 1 0 • rootF k ∈ frobeniusImageSubspace F.unit := by
      rw [frobeniusImageSubspace_eq_rootPlaneSubspace F, mem_rootPlaneSubspace_iff]
      simp
    have h_sum : X = X.1 0 0 • cartanH k + (X.1 0 1 • rootE k + X.1 1 0 • rootF k) := by
      rw [← add_assoc]
      exact eq_chevalley_linear_combination X
    exact h_sum ▸ Submodule.add_mem_sup h_fix h_img

/-- Canonical $k$-linear isomorphism $(\mathrm{ad}^0(k))^{\mathrm{Frob}} \simeq_k
(\mathrm{ad}^0(k))_{\mathrm{Frob}}$ (`\label{thm:tza-frobenius-direct-sum}`). -/
noncomputable def frobeniusFixedEquivCoinvariants {k : Type*} [Field k]
    (F : RegularDiagonalFrobenius k) :
    frobeniusFixedSubspace F.unit ≃ₗ[k] FrobeniusCoinvariants F.unit :=
  (Submodule.quotientEquivOfIsCompl (frobeniusImageSubspace F.unit)
    (frobeniusFixedSubspace F.unit) (isCompl_frobeniusFixed_frobeniusImage F).symm).symm

/-- Under a regular diagonal Frobenius ($\alpha \neq \beta$),
$\dim_k (\mathrm{ad}^0(k))_{\mathrm{Frob}} = 1$ (`\label{thm:tza-frobenius-direct-sum}`). -/
theorem finrank_frobeniusCoinvariants_eq_one {k : Type*} [Field k]
    (F : RegularDiagonalFrobenius k) :
    Module.finrank k (FrobeniusCoinvariants F.unit) = 1 :=
  (frobeniusFixedEquivCoinvariants F).symm.finrank_eq.trans
    (finrank_frobeniusFixedSubspace_eq_one F)

/-- Away from characteristic $2$, $\pi_{\mathrm{Cartan}}(X) = \frac{1}{2} \langle H, X \rangle$
(`\label{thm:tza-tate-twist-cartan}`). -/
theorem cartanProjection_eq_half_tracePairing {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    (X : traceZeroSubmodule k) : cartanProjection k X = 2⁻¹ * tracePairing (cartanH k) X := by
  rw [cartanProjection_apply, tracePairing_eq_coord]
  simp [h2]

/-- `cartanProjection` vanishes identically on $(\mathrm{Ad}(g) - \mathrm{id})(\mathrm{ad}^0(k))$
(`\label{thm:tza-tate-twist-cartan}`). -/
theorem cartanProjection_vanishes_on_frobeniusImage {k : Type*} [Field k]
    (F : RegularDiagonalFrobenius k) {Y : traceZeroSubmodule k}
    (hY : Y ∈ frobeniusImageSubspace F.unit) : cartanProjection k Y = 0 := by
  rw [frobeniusImageSubspace_eq_rootPlaneSubspace F, mem_rootPlaneSubspace_iff] at hY
  exact hY

/-- `cartanProjection` separates every nonzero element of $(\mathrm{ad}^0(k))^{\mathrm{Frob}}$
(`\label{thm:tza-tate-twist-cartan}`). -/
theorem cartanProjection_separates_frobeniusFixed {k : Type*} [Field k]
    (F : RegularDiagonalFrobenius k) {X : traceZeroSubmodule k}
    (hX : X ∈ frobeniusFixedSubspace F.unit) : cartanProjection k X = 0 ↔ X = 0 := by
  refine ⟨fun h00 ↦ ?_, fun h0 ↦ h0.symm ▸ rfl⟩
  rw [frobeniusFixedSubspace_eq_span_cartanH F, Submodule.mem_span_singleton] at hX
  rcases hX with ⟨c, rfl⟩
  have hc : c = 0 := by simpa using h00
  rw [hc, zero_smul]

/-- Tate-twisted adjoint action $\mathrm{Ad}(1)(\chi_q, g)(X) = \chi_q \cdot \mathrm{Ad}(g)(X)$ on
$\mathrm{ad}^0(1)$ (`\label{thm:tza-tate-twist-cartan}`). -/
def tateTwistedAdjoint {k : Type*} [Field k] (χ_q : kˣ) (g : (Matrix (Fin 2) (Fin 2) k)ˣ) :
    traceZeroSubmodule k ≃ₗ[k] traceZeroSubmodule k where
  toFun X := (χ_q : k) • adjointAction g X
  map_add' X Y := by rw [map_add, smul_add]
  map_smul' c X := by
    rw [map_smul]
    exact smul_comm (χ_q : k) c (adjointAction g X)
  invFun X := (↑χ_q⁻¹ : k) • (adjointAction g).symm X
  left_inv X := by simp [smul_smul]
  right_inv X := by simp [smul_smul]

/-- Frobenius-invariant subspace of $\mathrm{ad}^0(1)$ (`\label{thm:tza-tate-twist-cartan}`). -/
def tateTwistedFixedSubspace {k : Type*} [Field k] (χ_q : kˣ)
    (g : (Matrix (Fin 2) (Fin 2) k)ˣ) : Submodule k (traceZeroSubmodule k) :=
  LinearMap.ker ((tateTwistedAdjoint χ_q g).toLinearMap - LinearMap.id)

@[scoped simp] theorem mem_tateTwistedFixedSubspace_iff {k : Type*} [Field k] (χ_q : kˣ)
    (g : (Matrix (Fin 2) (Fin 2) k)ˣ) (X : traceZeroSubmodule k) :
    X ∈ tateTwistedFixedSubspace χ_q g ↔ (χ_q : k) • adjointAction g X = X := by
  rw [tateTwistedFixedSubspace, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  rfl

/-- Contragredient Tate-twisted action $\varphi \mapsto \chi_q (\varphi \circ \mathrm{Ad}(g)^{-1})$
on $(\mathrm{ad}^0(k))^*(1)$ (`\label{thm:tza-tate-twist-cartan}`). -/
def tateTwistedDualAction {k : Type*} [Field k] (χ_q : kˣ) (g : (Matrix (Fin 2) (Fin 2) k)ˣ) :
    Module.Dual k (traceZeroSubmodule k) ≃ₗ[k] Module.Dual k (traceZeroSubmodule k) where
  toFun φ := (χ_q : k) • (φ.comp (adjointAction g).symm.toLinearMap)
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp [mul_add]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [mul_left_comm]
  invFun φ := (↑χ_q⁻¹ : k) • (φ.comp (adjointAction g).toLinearMap)
  left_inv _ := LinearMap.ext fun _ ↦ by simp
  right_inv _ := LinearMap.ext fun _ ↦ by simp

/-- Frobenius-invariant subspace of $(\mathrm{ad}^0(k))^*(1)$
(`\label{thm:tza-tate-twist-cartan}`). -/
def tateTwistedDualFixedSubspace {k : Type*} [Field k] (χ_q : kˣ)
    (g : (Matrix (Fin 2) (Fin 2) k)ˣ) : Submodule k (Module.Dual k (traceZeroSubmodule k)) :=
  LinearMap.ker ((tateTwistedDualAction χ_q g).toLinearMap - LinearMap.id)

/-- Equivariance of `tracePairingDualEquiv` between $\mathrm{ad}^0(1)$ and
$(\mathrm{ad}^0)^*(1)$. -/
theorem tracePairingDualEquiv_tateTwisted_equivariant {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    (χ_q : kˣ) (g : (Matrix (Fin 2) (Fin 2) k)ˣ) (X : traceZeroSubmodule k) :
    tracePairingDualEquiv h2 (tateTwistedAdjoint χ_q g X) =
      tateTwistedDualAction χ_q g (tracePairingDualEquiv h2 X) := LinearMap.ext fun Y ↦ by
  change tracePairing ((χ_q : k) • adjointAction g X) Y =
    (χ_q : k) * tracePairing X ((adjointAction g).symm Y)
  have h_inv : tracePairing (adjointAction g X) Y = tracePairing X ((adjointAction g).symm Y) := by
    conv_lhs => rw [← (adjointAction g).apply_symm_apply Y]
    exact tracePairing_adjointAction g X _
  rw [← h_inv]
  change tracePairingBilin k ((χ_q : k) • adjointAction g X) Y =
    (χ_q : k) * tracePairingBilin k (adjointAction g X) Y
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

private lemma zmod_natCast_eq_one_of_modEq {p N q : ℕ} (hq : q ≡ 1 [MOD p ^ N]) :
    (q : ZMod (p ^ N)) = 1 :=
  Nat.cast_one (R := ZMod (p ^ N)) ▸ (ZMod.natCast_eq_natCast_iff q 1 (p ^ N)).mpr hq

/-- If $q \equiv 1 \pmod{p^N}$ ($1 \le N$), then $(q : R) = 1$ in any characteristic-$p$ ring $R$
(`\label{thm:tza-tate-twist-cartan}`). -/
theorem natCast_eq_one_of_modEq_pow {R : Type*} [Semiring R] {p N q : ℕ} [CharP R p]
    (hN : 1 ≤ N) (hq : q ≡ 1 [MOD p ^ N]) : (q : R) = 1 := by
  have hq_mod_p : q ≡ 1 [MOD p] :=
    Nat.ModEq.of_dvd (dvd_pow_self p (Nat.one_le_iff_ne_zero.mp hN)) hq
  rcases le_or_gt 1 q with h1q | hq0
  · rcases (Nat.modEq_iff_dvd' h1q).mp hq_mod_p.symm with ⟨m, hm⟩
    have hq_eq : q = p * m + 1 := by omega
    rw [hq_eq, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero, zero_mul, zero_add, Nat.cast_one]
  · interval_cases q
    have h01 : 0 % p = 1 % p := hq_mod_p
    rcases eq_or_ne p 1 with rfl | hp1
    · have h10 : (1 : R) = 0 := by simpa only [Nat.cast_one] using CharP.cast_eq_zero R 1
      rw [Nat.cast_zero, h10]
    · rcases eq_or_ne p 0 with rfl | hp0
      · simp [Nat.ModEq] at hq_mod_p
      · have hp2 : 2 ≤ p := by omega
        rw [Nat.zero_mod, Nat.mod_eq_of_lt hp2] at h01
        omega

/-- At $q \equiv 1 \pmod{p^N}$ ($1 \le N$) in characteristic $p$, $\mathrm{ad}^0(1)$ has Frobenius
invariants equal to $k \cdot H$ (`\label{thm:tza-tate-twist-cartan}`). -/
theorem tateTwistedFixedSubspace_eq_span_cartanH_of_modEq {k : Type*} [Field k] {p N q : ℕ}
    [CharP k p] (hN : 1 ≤ N) (hq : q ≡ 1 [MOD p ^ N]) (χ_q : kˣ) (hχ : (χ_q : k) = (q : k))
    (F : RegularDiagonalFrobenius k) :
    tateTwistedFixedSubspace χ_q F.unit =
      Submodule.span k ({cartanH k} : Set (traceZeroSubmodule k)) := by
  have hq1 : (χ_q : k) = 1 := hχ.trans (natCast_eq_one_of_modEq_pow hN hq)
  have h_eq : tateTwistedFixedSubspace χ_q F.unit = frobeniusFixedSubspace F.unit := by
    ext X
    rw [mem_tateTwistedFixedSubspace_iff, mem_frobeniusFixedSubspace_iff, hq1, one_smul]
  rw [h_eq, frobeniusFixedSubspace_eq_span_cartanH F]

/-- At $q \equiv 1 \pmod{p^N}$ ($1 \le N$) in characteristic $p$, $\mathrm{ad}^0(1)$ has exact
$1$-dimensional Frobenius invariants (`\label{thm:tza-tate-twist-cartan}`). -/
theorem finrank_tateTwistedFixedSubspace_eq_one_of_modEq {k : Type*} [Field k] {p N q : ℕ}
    [CharP k p] (hN : 1 ≤ N) (hq : q ≡ 1 [MOD p ^ N]) (χ_q : kˣ) (hχ : (χ_q : k) = (q : k))
    (F : RegularDiagonalFrobenius k) :
    Module.finrank k (tateTwistedFixedSubspace χ_q F.unit) = 1 := by
  have hq1 : (χ_q : k) = 1 := hχ.trans (natCast_eq_one_of_modEq_pow hN hq)
  have h_eq : tateTwistedFixedSubspace χ_q F.unit = frobeniusFixedSubspace F.unit := by
    ext X
    rw [mem_tateTwistedFixedSubspace_iff, mem_frobeniusFixedSubspace_iff, hq1, one_smul]
  rw [h_eq]
  exact finrank_frobeniusFixedSubspace_eq_one F

/-- When $(2 : k) \neq 0$ and $\chi_q = 1$, the Tate-twisted dual module $(\mathrm{ad}^0(k))^*(1)$
has Frobenius invariants of exact dimension $1$ (`\label{thm:tza-tate-twist-cartan}`). -/
theorem finrank_tateTwistedDualFixedSubspace_eq_one {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    (F : RegularDiagonalFrobenius k) :
    Module.finrank k (tateTwistedDualFixedSubspace (1 : kˣ) F.unit) = 1 := by
  let e := tracePairingDualEquiv h2
  have h_map :
      Submodule.map e.toLinearMap (tateTwistedFixedSubspace (1 : kˣ) F.unit) =
        tateTwistedDualFixedSubspace (1 : kˣ) F.unit := by
    ext φ
    constructor
    · rintro ⟨X, hX, rfl⟩
      rw [tateTwistedDualFixedSubspace, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
      change tateTwistedDualAction 1 F.unit (tracePairingDualEquiv h2 X) =
        tracePairingDualEquiv h2 X
      rw [← tracePairingDualEquiv_tateTwisted_equivariant h2 1 F.unit X]
      have hX' : tateTwistedAdjoint 1 F.unit X = X := by
        simpa [tateTwistedAdjoint] using (mem_tateTwistedFixedSubspace_iff 1 F.unit X).mp hX
      rw [hX']
    · intro hφ
      refine ⟨e.symm φ, ?_, e.apply_symm_apply φ⟩
      change e.symm φ ∈ tateTwistedFixedSubspace (1 : kˣ) F.unit
      rw [mem_tateTwistedFixedSubspace_iff, Units.val_one, one_smul]
      apply e.injective
      have h_eqv := tracePairingDualEquiv_tateTwisted_equivariant h2 1 F.unit (e.symm φ)
      have h_act : tateTwistedAdjoint 1 F.unit (e.symm φ) = adjointAction F.unit (e.symm φ) := by
        simp [tateTwistedAdjoint]
      rw [← h_act]
      change tracePairingDualEquiv h2 (tateTwistedAdjoint 1 F.unit (e.symm φ)) =
        tracePairingDualEquiv h2 (e.symm φ)
      rw [h_eqv, e.apply_symm_apply]
      exact sub_eq_zero.mp (LinearMap.mem_ker.mp hφ)
  rw [← h_map, LinearEquiv.finrank_map_eq]
  have h_untwist : tateTwistedFixedSubspace (1 : kˣ) F.unit = frobeniusFixedSubspace F.unit := by
    ext X
    simp
  rw [h_untwist]
  exact finrank_frobeniusFixedSubspace_eq_one F

/-! ### Part 3: Taylor--Wiles Congruence Prime Inertia Quotient $\Delta_{q, N}$ -/

/-- Predicate asserting that $q$ is a level-$N$ Taylor--Wiles auxiliary congruence prime for $p$:
$p$ and $q$ are distinct primes, $1 \le N$, and $p^N \mid (q - 1)$
(`\label{def:tza-tw-prime-inertia}`). -/
structure IsTaylorWilesPrimeMod (p N q : ℕ) : Prop where
  /-- Residual characteristic $p$ is prime. -/
  prime_p : Nat.Prime p
  /-- Patching level $N$ satisfies $1 \le N$. -/
  one_le_level : 1 ≤ N
  /-- Auxiliary prime $q$ is prime. -/
  prime_q : Nat.Prime q
  /-- Auxiliary prime $q$ is distinct from $p$. -/
  ne_prime : q ≠ p
  /-- Congruence divisibility $p^N \mid (q - 1)$. -/
  pow_dvd_pred : p ^ N ∣ (q - 1)

/-- Explicit conjunction characterization of `IsTaylorWilesPrimeMod p N q`. -/
theorem isTaylorWilesPrimeMod_iff (p N q : ℕ) :
    IsTaylorWilesPrimeMod p N q ↔
      Nat.Prime p ∧ 1 ≤ N ∧ Nat.Prime q ∧ q ≠ p ∧ p ^ N ∣ (q - 1) :=
  ⟨fun h ↦ ⟨h.prime_p, h.one_le_level, h.prime_q, h.ne_prime, h.pow_dvd_pred⟩,
    fun ⟨hp, hN, hq, hne, hdvd⟩ ↦ ⟨hp, hN, hq, hne, hdvd⟩⟩

/-- Positivity $0 < p^N$ for any Taylor--Wiles prime datum. -/
theorem IsTaylorWilesPrimeMod.pow_pos {p N q : ℕ} (h : IsTaylorWilesPrimeMod p N q) : 0 < p ^ N :=
  Nat.pow_pos h.prime_p.pos

/-- Lower bound $2 \le p^N$ for any Taylor--Wiles prime datum. -/
theorem IsTaylorWilesPrimeMod.two_le_pow {p N q : ℕ} (h : IsTaylorWilesPrimeMod p N q) :
    2 ≤ p ^ N :=
  le_trans (by simpa using h.prime_p.two_le : 2 ≤ p ^ 1)
    (Nat.pow_le_pow_right h.prime_p.pos h.one_le_level)

/-- Every Taylor--Wiles prime $q$ satisfies $3 \le q$
(`\label{thm:tza-inertia-surjection-annihilation}`). -/
theorem IsTaylorWilesPrimeMod.three_le_q {p N q : ℕ} (h : IsTaylorWilesPrimeMod p N q) :
    3 ≤ q := by
  have h2q : 2 ≤ q := h.prime_q.two_le
  have h_le : p ^ N ≤ q - 1 := Nat.le_of_dvd (by omega) h.pow_dvd_pred
  have h2_pow : 2 ≤ p ^ N := h.two_le_pow
  omega

/-- Modular congruence $q \equiv 1 \pmod{p^N}$ for any level-$N$ Taylor--Wiles prime
(`\label{thm:tza-inertia-surjection-annihilation}`). -/
theorem IsTaylorWilesPrimeMod.modEq_one {p N q : ℕ} (h : IsTaylorWilesPrimeMod p N q) :
    q ≡ 1 [MOD p ^ N] :=
  ((Nat.modEq_iff_dvd' (le_trans (by decide : 1 ≤ 3) h.three_le_q)).mpr h.pow_dvd_pred).symm

/-- Residual congruence $q \equiv 1 \pmod{p}$ for any level-$N$ Taylor--Wiles prime. -/
theorem IsTaylorWilesPrimeMod.modEq_prime_one {p N q : ℕ} (h : IsTaylorWilesPrimeMod p N q) :
    q ≡ 1 [MOD p] :=
  Nat.ModEq.of_dvd (dvd_pow_self p (Nat.one_le_iff_ne_zero.mp h.one_le_level)) h.modEq_one

/-- Exact cardinality `Nat.card (Multiplicative (ZMod (p ^ N))) = p ^ N`. -/
theorem natCard_multiplicative_zmod_pow (p N : ℕ) :
    Nat.card (Multiplicative (ZMod (p ^ N))) = p ^ N :=
  (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod (p ^ N))

/-- Functorial lift of $A \to_+ B$ to `Multiplicative A →* Multiplicative B`. -/
def multiplicativeMapOfAddHom {A B : Type*} [AddMonoid A] [AddMonoid B] (f : A →+ B) :
    Multiplicative A →* Multiplicative B where
  toFun x := Multiplicative.ofAdd (f (Multiplicative.toAdd x))
  map_one' := by simp
  map_mul' x y := by simp [← ofAdd_add]

/-- Cyclicity of $(\mathbb{Z}/q\mathbb{Z})^\times$ for any prime $q$. -/
theorem isCyclic_zmod_units_fact (q : ℕ) [Fact q.Prime] : IsCyclic (ZMod q)ˣ := inferInstance

/-- Exact cardinality `Nat.card (ZMod q)ˣ = q - 1` for any prime $q$. -/
theorem natCard_zmod_units_fact (q : ℕ) [Fact q.Prime] : Nat.card (ZMod q)ˣ = q - 1 :=
  Nat.card_eq_fintype_card.trans (ZMod.card_units q)

/-- Canonical surjective group homomorphism $(\mathbb{Z}/q\mathbb{Z})^\times \to
\mathrm{Multiplicative}(\mathbb{Z}/p^N\mathbb{Z})$ onto the maximal $p^N$-quotient $\Delta_{q, N}$
of tame inertia at a level-$N$ Taylor--Wiles prime (`\label{def:tza-tw-prime-inertia}`). -/
noncomputable def inertiaQuotientHom {p N q : ℕ} (h : IsTaylorWilesPrimeMod p N q) :
    (ZMod q)ˣ →* Multiplicative (ZMod (p ^ N)) :=
  have h_cyc : IsCyclic (ZMod q)ˣ := @isCyclic_zmod_units_fact q ⟨h.prime_q⟩
  have h_dvd : p ^ N ∣ Nat.card (ZMod q)ˣ := by
    rw [@natCard_zmod_units_fact q ⟨h.prime_q⟩]
    exact h.pow_dvd_pred
  (multiplicativeMapOfAddHom
    (ZMod.castHom h_dvd (ZMod (p ^ N))).toAddMonoidHom).comp
    (zmodCyclicMulEquiv h_cyc).symm.toMonoidHom

/-- Surjectivity of `inertiaQuotientHom h` onto $\Delta_{q, N}$
(`\label{thm:tza-inertia-surjection-annihilation}`). -/
theorem inertiaQuotientHom_surjective {p N q : ℕ} (h : IsTaylorWilesPrimeMod p N q) :
    Function.Surjective (inertiaQuotientHom h) := by
  intro δ
  let h_cyc : IsCyclic (ZMod q)ˣ := @isCyclic_zmod_units_fact q ⟨h.prime_q⟩
  have h_dvd : p ^ N ∣ Nat.card (ZMod q)ˣ := by
    rw [@natCard_zmod_units_fact q ⟨h.prime_q⟩]
    exact h.pow_dvd_pred
  rcases ZMod.castHom_surjective h_dvd (Multiplicative.toAdd δ) with ⟨a, ha⟩
  refine ⟨zmodCyclicMulEquiv h_cyc (Multiplicative.ofAdd a), ?_⟩
  change multiplicativeMapOfAddHom (ZMod.castHom h_dvd (ZMod (p ^ N))).toAddMonoidHom
    ((zmodCyclicMulEquiv h_cyc).symm (zmodCyclicMulEquiv h_cyc (Multiplicative.ofAdd a))) = δ
  rw [MulEquiv.symm_apply_apply]
  change Multiplicative.ofAdd (ZMod.castHom h_dvd (ZMod (p ^ N)) a) = δ
  rw [ha, ofAdd_toAdd]

/-- Existence of a surjective homomorphism $(\mathbb{Z}/q\mathbb{Z})^\times \twoheadrightarrow
\Delta_{q, N}$ of exact cardinality $p^N$ (`\label{thm:tza-inertia-surjection-annihilation}`). -/
theorem exists_surjective_inertiaQuotientHom {p N q : ℕ} (h : IsTaylorWilesPrimeMod p N q) :
    ∃ φ : (ZMod q)ˣ →* Multiplicative (ZMod (p ^ N)),
      Function.Surjective φ ∧ Nat.card (Multiplicative (ZMod (p ^ N))) = p ^ N :=
  ⟨inertiaQuotientHom h, inertiaQuotientHom_surjective h, natCard_multiplicative_zmod_pow p N⟩

/-- First isomorphism $(\mathbb{Z}/q\mathbb{Z})^\times / \ker(\mathrm{inertiaQuotientHom}) \simeq_*
\Delta_{q, N}$ (`\label{thm:tza-inertia-surjection-annihilation}`). -/
noncomputable def quotientKerEquivInertiaQuotient {p N q : ℕ} (h : IsTaylorWilesPrimeMod p N q) :
    (ZMod q)ˣ ⧸ (inertiaQuotientHom h).ker ≃* Multiplicative (ZMod (p ^ N)) :=
  QuotientGroup.quotientKerEquivOfSurjective
    (inertiaQuotientHom h) (inertiaQuotientHom_surjective h)

/-- Every $\delta \in \Delta_{q, N}$ satisfies $\delta^{p^N} = 1$
(`\label{thm:tza-inertia-surjection-annihilation}`). -/
theorem delta_pow_eq_one (p N : ℕ) (δ : Multiplicative (ZMod (p ^ N))) :
    δ ^ (p ^ N) = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- Every unit $u \in (\mathbb{Z}/q\mathbb{Z})^\times$ has $p^N$-torsion image in $\Delta_{q, N}$
(`\label{thm:tza-inertia-surjection-annihilation}`). -/
theorem inertiaQuotientHom_pow_eq_one {p N q : ℕ} (h : IsTaylorWilesPrimeMod p N q)
    (u : (ZMod q)ˣ) : (inertiaQuotientHom h u) ^ (p ^ N) = 1 :=
  delta_pow_eq_one p N (inertiaQuotientHom h u)

/-- Existence of a unit $u \in (\mathbb{Z}/q\mathbb{Z})^\times$ whose image in $\Delta_{q, N}$ has
exact multiplicative order $p^N$ (`\label{thm:tza-inertia-surjection-annihilation}`). -/
theorem exists_unit_map_orderOf_eq_pow {p N q : ℕ} (h : IsTaylorWilesPrimeMod p N q) :
    ∃ u : (ZMod q)ˣ, orderOf (inertiaQuotientHom h u) = p ^ N := by
  rcases inertiaQuotientHom_surjective h (Multiplicative.ofAdd (1 : ZMod (p ^ N))) with ⟨u, hu⟩
  exact ⟨u, by rw [hu, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]⟩

/-- Group-ring annihilation $[\delta]^{p^N} - 1 = 0$ in $R[\Delta_{q, N}]$ over any `CommRing R`
(`\label{thm:tza-inertia-surjection-annihilation}`). -/
theorem groupRing_pow_sub_one_eq_zero (R : Type*) [CommRing R] (p N : ℕ)
    (δ : Multiplicative (ZMod (p ^ N))) :
    (MonoidAlgebra.single δ (1 : R)) ^ (p ^ N) - 1 = 0 := by
  rw [MonoidAlgebra.single_pow, delta_pow_eq_one, one_pow, MonoidAlgebra.one_def, sub_self]

/-- Polynomial annihilation $(X^{p^N} - 1)([\delta]) = 0$ in $R[\Delta_{q, N}]$. -/
theorem aeval_X_pow_sub_one_groupRing_eq_zero (R : Type*) [CommRing R] (p N : ℕ)
    (δ : Multiplicative (ZMod (p ^ N))) :
    Polynomial.aeval (MonoidAlgebra.single δ (1 : R))
      (Polynomial.X ^ (p ^ N) - 1 : Polynomial R) = 0 := by
  simp only [map_sub, map_pow, Polynomial.aeval_X, map_one]
  exact groupRing_pow_sub_one_eq_zero R p N δ

private instance instCharPMonoidAlgebra (R G : Type*) [CommRing R] [Monoid G] (p : ℕ) [CharP R p] :
    CharP (MonoidAlgebra R G) p where
  cast_eq_zero_iff x := by
    rw [MonoidAlgebra.natCast_def, MonoidAlgebra.single_eq_zero, CharP.cast_eq_zero_iff R p x]

/-- Mod-$p$ augmentation nilpotence $([\delta] - 1)^{p^N} = 0$ in $R[\Delta_{q, N}]$ in
characteristic $p$ (`\label{thm:tza-inertia-surjection-annihilation}`). -/
theorem groupRing_augmentation_pow_eq_zero_charP (R : Type*) [CommRing R] {p : ℕ} [Fact p.Prime]
    [CharP R p] (N : ℕ) (δ : Multiplicative (ZMod (p ^ N))) :
    (MonoidAlgebra.single δ (1 : R) - 1) ^ (p ^ N) = 0 := by
  rw [sub_pow_char_pow, one_pow]
  exact groupRing_pow_sub_one_eq_zero R p N δ

/-! ### Part 4: Non-Vacuity Witnesses and Sharpness Counterexamples -/

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Direct-head Taylor--Wiles prime witness at $(p, N, q) = (3, 1, 7)$
(`\label{prop:tza-concrete-witnesses}`). -/
theorem isTaylorWilesPrimeMod_three_one_seven : IsTaylorWilesPrimeMod 3 1 7 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Direct-head Taylor--Wiles prime witness at $(p, N, q) = (5, 2, 101)$
(`\label{prop:tza-concrete-witnesses}`). -/
theorem isTaylorWilesPrimeMod_five_two_oneHundredOne : IsTaylorWilesPrimeMod 5 2 101 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Direct-head higher-level Taylor--Wiles prime witness at $(p, N, q) = (3, 2, 19)$
(`\label{prop:tza-concrete-witnesses}`). -/
theorem isTaylorWilesPrimeMod_three_two_nineteen : IsTaylorWilesPrimeMod 3 2 19 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Concrete inertia surjection $(\mathbb{Z}/7\mathbb{Z})^\times \twoheadrightarrow \Delta_{7, 1}$
of cardinality $3$. -/
theorem witness_inertiaQuotient_three_one_seven :
    Function.Surjective (inertiaQuotientHom isTaylorWilesPrimeMod_three_one_seven) ∧
      Nat.card (Multiplicative (ZMod (3 ^ 1))) = 3 ∧
      ∃ u : (ZMod 7)ˣ, orderOf (inertiaQuotientHom isTaylorWilesPrimeMod_three_one_seven u) = 3 :=
  ⟨inertiaQuotientHom_surjective isTaylorWilesPrimeMod_three_one_seven,
    natCard_multiplicative_zmod_pow 3 1,
    exists_unit_map_orderOf_eq_pow isTaylorWilesPrimeMod_three_one_seven⟩

/-- Concrete inertia surjection $(\mathbb{Z}/101\mathbb{Z})^\times \twoheadrightarrow
\Delta_{101, 2}$ of cardinality $25$. -/
theorem witness_inertiaQuotient_five_two_oneHundredOne :
    Function.Surjective (inertiaQuotientHom isTaylorWilesPrimeMod_five_two_oneHundredOne) ∧
      Nat.card (Multiplicative (ZMod (5 ^ 2))) = 25 ∧ ∃ u : (ZMod 101)ˣ,
        orderOf (inertiaQuotientHom isTaylorWilesPrimeMod_five_two_oneHundredOne u) = 25 :=
  ⟨inertiaQuotientHom_surjective isTaylorWilesPrimeMod_five_two_oneHundredOne,
    natCard_multiplicative_zmod_pow 5 2,
    exists_unit_map_orderOf_eq_pow isTaylorWilesPrimeMod_five_two_oneHundredOne⟩

/-- Explicit unit $2 \in (\mathbb{Z}/5\mathbb{Z})^\times$ with inverse $3$. -/
def unitTwoZMod5 : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩

/-- Explicit unit $3 \in (\mathbb{Z}/5\mathbb{Z})^\times$ with inverse $2$. -/
def unitThreeZMod5 : (ZMod 5)ˣ := ⟨3, 2, by decide, by decide⟩

/-- Direct-head `RegularDiagonalFrobenius` witness over $\mathbb{F}_5$ (`\alpha = 2, \beta = 3`,
`\label{prop:tza-concrete-witnesses}`). -/
def regularFrobeniusZMod5 : RegularDiagonalFrobenius (ZMod 5) :=
  ⟨unitTwoZMod5, unitThreeZMod5, by decide⟩

/-- Explicit unit $2 \in (\mathbb{Z}/7\mathbb{Z})^\times$ with inverse $4$. -/
def unitTwoZMod7 : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩

/-- Explicit unit $4 \in (\mathbb{Z}/7\mathbb{Z})^\times$ with inverse $2$. -/
def unitFourZMod7 : (ZMod 7)ˣ := ⟨4, 2, by decide, by decide⟩

/-- Direct-head `RegularDiagonalFrobenius` witness over $\mathbb{F}_7$ (`\alpha = 2, \beta = 4`,
`\label{prop:tza-concrete-witnesses}`). -/
def regularFrobeniusZMod7 : RegularDiagonalFrobenius (ZMod 7) :=
  ⟨unitTwoZMod7, unitFourZMod7, by decide⟩

/-- Concrete regular Frobenius splitting over $\mathbb{F}_5$ at $(\alpha, \beta) = (2, 3)$
(`\label{prop:tza-concrete-witnesses}`). -/
theorem witness_regularFrobenius_zmod5_splitting :
    ∃ F : RegularDiagonalFrobenius (ZMod 5), (F.α : ZMod 5) = 2 ∧ (F.β : ZMod 5) = 3 ∧
      Module.finrank (ZMod 5) (frobeniusFixedSubspace F.unit) = 1 ∧
      Module.finrank (ZMod 5) (frobeniusImageSubspace F.unit) = 2 ∧
      Module.finrank (ZMod 5) (FrobeniusCoinvariants F.unit) = 1 :=
  ⟨regularFrobeniusZMod5, rfl, rfl, finrank_frobeniusFixedSubspace_eq_one regularFrobeniusZMod5,
    finrank_frobeniusImageSubspace_eq_two regularFrobeniusZMod5,
    finrank_frobeniusCoinvariants_eq_one regularFrobeniusZMod5⟩

/-- Concrete regular Frobenius splitting over $\mathbb{F}_7$ at $(\alpha, \beta) = (2, 4)$
(`\label{prop:tza-concrete-witnesses}`). -/
theorem witness_regularFrobenius_zmod7_splitting :
    ∃ F : RegularDiagonalFrobenius (ZMod 7), (F.α : ZMod 7) = 2 ∧ (F.β : ZMod 7) = 4 ∧
      Module.finrank (ZMod 7) (frobeniusFixedSubspace F.unit) = 1 ∧
      Module.finrank (ZMod 7) (frobeniusImageSubspace F.unit) = 2 ∧
      Module.finrank (ZMod 7) (FrobeniusCoinvariants F.unit) = 1 :=
  ⟨regularFrobeniusZMod7, rfl, rfl, finrank_frobeniusFixedSubspace_eq_one regularFrobeniusZMod7,
    finrank_frobeniusImageSubspace_eq_two regularFrobeniusZMod7,
    finrank_frobeniusCoinvariants_eq_one regularFrobeniusZMod7⟩

/-- Scalar diagonal matrices $\mathrm{diag}(\alpha, \alpha)$ act trivially on $\mathrm{ad}^0(k)$. -/
@[scoped simp] theorem adjointAction_diagUnit_self {k : Type*} [Field k] (α : kˣ) :
    adjointAction (diagUnit α α) = LinearEquiv.refl k (traceZeroSubmodule k) :=
  LinearEquiv.ext fun _ ↦ traceZeroSubmodule_ext (by simp) (by simp) (by simp)

/-- When $\alpha = \beta$, `frobeniusFixedSubspace (diagUnit α α)` equals `⊤`. -/
theorem frobeniusFixedSubspace_diagUnit_self_eq_top {k : Type*} [Field k] (α : kˣ) :
    frobeniusFixedSubspace (diagUnit α α) = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ by simp

/-- Sharpness counterexample 1: when $\alpha = \beta$ (violating $\alpha \neq \beta$),
`frobeniusFixedSubspace` jumps from dimension $1$ to dimension $3$
(`\label{prop:tza-sharpness-counterexamples}`). -/
theorem scalar_frobenius_fixed_finrank_eq_three (k : Type*) [Field k] (α : kˣ) :
    Module.finrank k (frobeniusFixedSubspace (diagUnit α α)) = 3 := by
  rw [frobeniusFixedSubspace_diagUnit_self_eq_top α]
  exact (Submodule.topEquiv (R := k) (M := traceZeroSubmodule k)).finrank_eq.trans
    (finrank_traceZeroSubmodule k)

/-- Companion sharpness statement for $\alpha = \beta$: `frobeniusImageSubspace` collapses from
dimension $2$ to dimension $0$ (`\label{prop:tza-sharpness-counterexamples}`). -/
theorem scalar_frobenius_image_finrank_eq_zero (k : Type*) [Field k] (α : kˣ) :
    Module.finrank k (frobeniusImageSubspace (diagUnit α α)) = 0 := by
  have hd : frobeniusDisplacement (diagUnit α α) = 0 :=
    LinearMap.ext fun X ↦ by
      rw [frobeniusDisplacement_apply, adjointAction_diagUnit_self, LinearEquiv.refl_apply,
        sub_self, LinearMap.zero_apply]
  have h_bot : frobeniusImageSubspace (diagUnit α α) = ⊥ := by
    rw [frobeniusImageSubspace, hd, LinearMap.range_zero]
  rw [h_bot]
  exact finrank_bot k (traceZeroSubmodule k)

/-- Sharpness counterexample 2: in characteristic $2$ (`ZMod 2`), $H \neq 0$ satisfies
$\langle H, H \rangle = 0$ and lies in the radical of `tracePairing`, proving necessity of
$(2 : k) \neq 0$ (`\label{prop:tza-sharpness-counterexamples}`). -/
theorem char_two_tracePairing_degenerate_on_cartanH :
    tracePairing (cartanH (ZMod 2)) (cartanH (ZMod 2)) = 0 ∧
      cartanH (ZMod 2) ≠ 0 ∧
      ∀ Y : traceZeroSubmodule (ZMod 2), tracePairing (cartanH (ZMod 2)) Y = 0 := by
  refine ⟨?_, cartanH_ne_zero (ZMod 2), ?_⟩
  · rw [tracePairing_cartanH_self]
    decide
  · intro Y
    rw [tracePairing_eq_coord]
    have h20 : (2 : ZMod 2) = 0 := by decide
    simp [h20]

/-- Sharpness counterexample 3: when $\chi_q = 2 \in (\mathbb{Z}/5\mathbb{Z})^\times$ violates
$q \equiv 1 \pmod{5}$, `tateTwistedFixedSubspace` for `regularFrobeniusZMod5` drops from
dimension $1$ to dimension $0$ (`\label{prop:tza-sharpness-counterexamples}`). -/
theorem non_tw_prime_tateTwisted_fixed_finrank_eq_zero :
    Module.finrank (ZMod 5) (tateTwistedFixedSubspace unitTwoZMod5 regularFrobeniusZMod5.unit) =
      0 := by
  have h_bot : tateTwistedFixedSubspace unitTwoZMod5 regularFrobeniusZMod5.unit = ⊥ := by
    ext X
    rw [mem_tateTwistedFixedSubspace_iff, Submodule.mem_bot]
    refine ⟨fun hX ↦ ?_, fun h0 ↦ h0.symm ▸ by simp⟩
    have h00_eq : (2 : ZMod 5) * X.1 0 0 = X.1 0 0 := by
      have h0 := congrArg (fun Y : traceZeroSubmodule (ZMod 5) ↦ Y.1 0 0) hX
      rw [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, regularFrobeniusZMod5,
        RegularDiagonalFrobenius.unit, adjointAction_diagUnit_entry_zero_zero] at h0
      exact h0
    have h00 : X.1 0 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination h00_eq :
        ((2 : ZMod 5) - 1) * X.1 0 0 = 0)).resolve_left (by decide)
    have h01_eq : (2 : ZMod 5) * (4 * X.1 0 1) = X.1 0 1 := by
      have h0 := congrArg (fun Y : traceZeroSubmodule (ZMod 5) ↦ Y.1 0 1) hX
      rw [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, regularFrobeniusZMod5,
        RegularDiagonalFrobenius.unit, adjointAction_diagUnit_entry_zero_one] at h0
      have h_ev : ((unitTwoZMod5 * unitThreeZMod5⁻¹ : (ZMod 5)ˣ) : ZMod 5) = 4 := by decide
      rw [h_ev] at h0
      exact h0
    have h01 : X.1 0 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination h01_eq :
        ((2 : ZMod 5) * 4 - 1) * X.1 0 1 = 0)).resolve_left (by decide)
    have h10_eq : (2 : ZMod 5) * (4 * X.1 1 0) = X.1 1 0 := by
      have h0 := congrArg (fun Y : traceZeroSubmodule (ZMod 5) ↦ Y.1 1 0) hX
      rw [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, regularFrobeniusZMod5,
        RegularDiagonalFrobenius.unit, adjointAction_diagUnit_entry_one_zero] at h0
      have h_fv : ((unitTwoZMod5⁻¹ * unitThreeZMod5 : (ZMod 5)ˣ) : ZMod 5) = 4 := by decide
      rw [h_fv] at h0
      exact h0
    have h10 : X.1 1 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination h10_eq :
        ((2 : ZMod 5) * 4 - 1) * X.1 1 0 = 0)).resolve_left (by decide)
    exact traceZeroSubmodule_ext h00 h01 h10
  rw [h_bot]
  exact finrank_bot (ZMod 5) (traceZeroSubmodule (ZMod 5))

end NumberTheory.GaloisRepresentations.AuxiliaryPrimeSystem.TraceZeroAdjoint

end
