module

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Algebraic Rank-$r$ Drinfeld $F[T]$-Modules, Torsion, and Triangular Coefficient Relations

Over a finite field $F$ of cardinality $q = |F| \ge 2$ and $A = F[T]$, an algebraic rank-$r$
Drinfeld $A$-module over a commutative $A$-algebra $R$ is given by coefficients
$g : \mathrm{Fin}\, r \to R$ ($g_1, \dots, g_r$ with discriminant $\Delta = g_r \ne 0$). Building
on `PaperLib.FieldTheory.Finite.LinearizedPolynomial` (`IsQLinearized`, `qLinearizedMap`,
`subspacePolynomial`) and `TauCeti.FieldTheory.Finite.Frobenius`, this module develops:

1. Rank-$r$ Drinfeld generator polynomials `drinfeldGenPoly`, operator endomorphisms
   `drinfeldGenEnd`, `drinfeldHom`, and operator polynomials `drinfeldPoly F g a`, with
   $q$-linearized structure, symbolic composition $\phi_a \circ \phi_b = \phi_{ab}$, derivative
   $\phi_a' = a$, degree $\deg(\phi_a) = q^{r \deg a}$, and top coefficient formula
   $\mathrm{lc}(\phi_a) = \Delta^{(q^{r d} - 1)/(q^r - 1)}$ for monic $a$ of degree $d$.
2. Torsion `drinfeldTorsion` and reciprocal torsion polynomial `recipTorsionPoly` ($S_a$):
   separability, torsion rank and cardinality over algebraically closed fields, factorization via
   `Submodule.subspacePolynomial`, evaluation identity
   $S_a(z) = \Delta_a^{-1} z^{q^{rd}} \phi_a(z^{-1})$, product expansion
   $S_a(X) = \prod_{0 \ne u \in \ker \phi_a} (1 - u X)$, and support sparsity
   ($q - 1 \mid k$ and $q \mid k \lor q \mid (k + 1)$).
3. Triangular algebraic relations between $(g_k)$, $(\alpha_k)$, and $(E_{q^k - 1})$ (with
   $\alpha_0 = 1$, $E_0 = -1$), equality of generated subalgebras when $T^{q^k} - T$ is a unit,
   and universal weighted-homogeneous polynomiality of every Drinfeld coefficient ${}_a \ell_j$ in
   $g_1, \dots, g_r$ of weight $q^j - 1$.
4. Concrete non-vacuity witnesses over $\mathbb{F}_2$ in rank $r = 2$.

## Main declarations

* `DrinfeldModular.drinfeldGenPoly`, `DrinfeldModular.drinfeldGenEnd`,
  `DrinfeldModular.drinfeldHom`, `DrinfeldModular.drinfeldPoly`,
  `DrinfeldModular.isQLinearized_drinfeldPoly`, `DrinfeldModular.drinfeldPoly_comp`,
  `DrinfeldModular.coeff_drinfeldPoly_one`, `DrinfeldModular.derivative_drinfeldPoly`,
  `DrinfeldModular.natDegree_drinfeldPoly`, `DrinfeldModular.leadingCoeff_drinfeldPoly_of_monic`.
* `DrinfeldModular.separable_drinfeldPoly`, `DrinfeldModular.drinfeldTorsion`,
  `DrinfeldModular.finrank_drinfeldTorsion`, `DrinfeldModular.natCard_drinfeldTorsion`,
  `DrinfeldModular.drinfeldPoly_eq_leadingCoeff_mul_subspacePolynomial`.
* `DrinfeldModular.recipTorsionPoly`, `DrinfeldModular.coeff_zero_recipTorsionPoly`,
  `DrinfeldModular.eval_recipTorsionPoly`, `DrinfeldModular.inv_eval_drinfeldPoly_inv`,
  `DrinfeldModular.recipTorsionPoly_eq_prod`, `DrinfeldModular.recipTorsionPoly_support_spec`,
  `DrinfeldModular.recipTorsionPoly_coeff_cong`.
* `DrinfeldModular.IsDrinfeldCoeffRel`, `DrinfeldModular.IsExpEisensteinRel`,
  `DrinfeldModular.adjoin_basicCoeff_eq_eisenstein`,
  `DrinfeldModular.adjoin_expCoeff_eq_eisenstein`, `DrinfeldModular.adjoin_basicCoeff_eq_expCoeff`.
* `DrinfeldModular.drinfeldCoeffWeight`, `DrinfeldModular.universalDrinfeldPoly`,
  `DrinfeldModular.isWeightedHomogeneous_coeff_universalDrinfeldPoly`,
  `DrinfeldModular.coeff_drinfeldPoly_mem_adjoin_range`.
-/

@[expose] public section

open Polynomial

namespace DrinfeldModular

/-! ### 1. Algebraic Rank-$r$ Drinfeld $F[T]$-Modules and Operator Polynomials -/

section GenPoly

variable {F R : Type*} [Field F] [CommRing R] [Algebra F[X] R]

variable (F) in
/-- Generator polynomial $\phi_T(X) = T X + \sum_{i : \mathrm{Fin}\, r} g_i X^{q^{i+1}} \in R[X]$
of an algebraic rank-$r$ Drinfeld $F[T]$-module with coefficients `g : Fin r → R`. -/
noncomputable def drinfeldGenPoly {r : ℕ} (g : Fin r → R) : R[X] :=
  C (algebraMap F[X] R X) * X + ∑ i : Fin r, C (g i) * X ^ (Nat.card F ^ (i.1 + 1))

variable (F) in
/-- Explicit definitional unfolding of `DrinfeldModular.drinfeldGenPoly`. -/
theorem drinfeldGenPoly_def {r : ℕ} (g : Fin r → R) :
    drinfeldGenPoly F g =
      C (algebraMap F[X] R X) * X + ∑ i : Fin r, C (g i) * X ^ (Nat.card F ^ (i.1 + 1)) := rfl

/-- The generator polynomial `drinfeldGenPoly F g` is $|F|$-linearized. -/
theorem isQLinearized_drinfeldGenPoly {r : ℕ} (g : Fin r → R) :
    (drinfeldGenPoly F g).IsQLinearized (Nat.card F) := by
  rw [drinfeldGenPoly_def]
  refine (IsQLinearized.C_mul_X (Nat.card F) _).add ?_
  have hsum : ∀ s : Finset (Fin r),
      (∑ i ∈ s, C (g i) * X ^ (Nat.card F ^ (i.1 + 1))).IsQLinearized (Nat.card F) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (IsQLinearized.C_mul_X_pow (Nat.card F) (a.1 + 1) (g a)).add ih
  exact hsum Finset.univ

/-- Pointwise evaluation of `drinfeldGenPoly F g`. -/
@[simp, grind =] theorem eval_drinfeldGenPoly {r : ℕ} (g : Fin r → R) (x : R) :
    (drinfeldGenPoly F g).eval x =
      algebraMap F[X] R X * x + ∑ i : Fin r, g i * x ^ (Nat.card F ^ (i.1 + 1)) := by
  rw [drinfeldGenPoly_def, eval_add, eval_mul, eval_C, eval_X]
  congr 1
  change evalRingHom x (∑ i : Fin r, C (g i) * X ^ (Nat.card F ^ (i.1 + 1))) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

end GenPoly

section Basic

variable {F R : Type*} [Field F] [Finite F] [CommRing R] [Algebra F R] [Algebra F[X] R]

variable (F) in
/-- The $F$-linear generator endomorphism $\phi_T \in \mathrm{End}_F(R)$ sending $x$ to
$\phi_T(x) = T x + \sum_{i : \mathrm{Fin}\, r} g_i x^{q^{i+1}}$. -/
noncomputable def drinfeldGenEnd {r : ℕ} (g : Fin r → R) : Module.End F R :=
  (isQLinearized_drinfeldGenPoly (F := F) g).evalLinearMap

variable (F) in
/-- Explicit definitional unfolding of `DrinfeldModular.drinfeldGenEnd`. -/
theorem drinfeldGenEnd_def {r : ℕ} (g : Fin r → R) :
    drinfeldGenEnd F g = (isQLinearized_drinfeldGenPoly (F := F) g).evalLinearMap := rfl

@[simp, grind =] theorem drinfeldGenEnd_apply {r : ℕ} (g : Fin r → R) (x : R) :
    drinfeldGenEnd F g x =
      algebraMap F[X] R X * x + ∑ i : Fin r, g i * x ^ (Nat.card F ^ (i.1 + 1)) := by
  rw [drinfeldGenEnd_def, IsQLinearized.evalLinearMap_apply, eval_drinfeldGenPoly]

variable (F) in
/-- The Drinfeld $F[T]$-action homomorphism $\phi : F[X] \to_{\mathrm{Alg}_F} \mathrm{End}_F(R)$
generated by `drinfeldGenEnd F g`. -/
noncomputable def drinfeldHom {r : ℕ} (g : Fin r → R) : F[X] →ₐ[F] Module.End F R :=
  aeval (drinfeldGenEnd F g)

variable (F) in
/-- Explicit definitional unfolding of `DrinfeldModular.drinfeldHom`. -/
theorem drinfeldHom_def {r : ℕ} (g : Fin r → R) :
    drinfeldHom F g = aeval (drinfeldGenEnd F g) := rfl

@[simp, grind =] theorem drinfeldHom_C {r : ℕ} (g : Fin r → R) (c : F) :
    drinfeldHom F g (C c) = algebraMap F (Module.End F R) c := aeval_C (drinfeldGenEnd F g) c

theorem drinfeldHom_C_apply {r : ℕ} (g : Fin r → R) (c : F) (x : R) :
    drinfeldHom F g (C c) x = c • x := by rw [drinfeldHom_C, Module.algebraMap_end_apply]

@[simp, grind =] theorem drinfeldHom_X {r : ℕ} (g : Fin r → R) :
    drinfeldHom F g X = drinfeldGenEnd F g := aeval_X (drinfeldGenEnd F g)

theorem drinfeldHom_X_apply {r : ℕ} (g : Fin r → R) (x : R) :
    drinfeldHom F g X x =
      algebraMap F[X] R X * x + ∑ i : Fin r, g i * x ^ (Nat.card F ^ (i.1 + 1)) := by
  rw [drinfeldHom_X, drinfeldGenEnd_apply]

theorem drinfeldHom_one_apply {r : ℕ} (g : Fin r → R) (x : R) : drinfeldHom F g 1 x = x := by
  rw [map_one, one_apply_eq_self]

theorem drinfeldHom_zero_apply {r : ℕ} (g : Fin r → R) (x : R) : drinfeldHom F g 0 x = 0 := by
  rw [map_zero, LinearMap.zero_apply]

theorem drinfeldHom_add_apply {r : ℕ} (g : Fin r → R) (a b : F[X]) (x : R) :
    drinfeldHom F g (a + b) x = drinfeldHom F g a x + drinfeldHom F g b x := by
  rw [map_add, LinearMap.add_apply]

theorem drinfeldHom_mul_apply {r : ℕ} (g : Fin r → R) (a b : F[X]) (x : R) :
    drinfeldHom F g (a * b) x = drinfeldHom F g a (drinfeldHom F g b x) := by
  rw [map_mul, mul_apply_eq_comp]

end Basic

section Naturality

variable {F R S : Type*} [Field F] [Finite F] [CommRing R] [CommRing S]
  [Algebra F R] [Algebra F[X] R] [IsScalarTower F F[X] R]
  [Algebra F S] [Algebra F[X] S] [IsScalarTower F F[X] S]

/-- Every $F[X]$-algebra homomorphism $\varphi : R \to_{\mathrm{Alg}_{F[X]}} S$ intertwines
the Drinfeld homomorphisms attached to `g` and `φ ∘ g`. -/
theorem algHom_drinfeldHom {r : ℕ} (g : Fin r → R) (φ : R →ₐ[F[X]] S) (a : F[X]) (x : R) :
    φ (drinfeldHom F g a x) = drinfeldHom F (φ ∘ g) a (φ x) := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq => rw [drinfeldHom_add_apply, drinfeldHom_add_apply, map_add, hp, hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, drinfeldHom_mul_apply, drinfeldHom_mul_apply,
      drinfeldHom_C_apply, drinfeldHom_C_apply]
    have hsmul : ∀ y : R, φ (c • y) = c • φ y := fun y ↦ by
      rw [← IsScalarTower.algebraMap_smul F[X] c y, AlgHom.map_smul_of_tower,
        IsScalarTower.algebraMap_smul]
    rw [hsmul]; congr 1
    induction n generalizing x with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, drinfeldHom_mul_apply, drinfeldHom_mul_apply, ih, drinfeldHom_X_apply,
        drinfeldHom_X_apply, map_add, map_mul, AlgHom.commutes, map_sum (g := φ)]
      exact congrArg _ (congrArg _
        (Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, map_pow, Function.comp_apply]))

end Naturality

section OperatorPoly

variable {F R : Type*} [Field F] [Finite F] [CommRing R] [Algebra F R] [Algebra F[X] R]

variable (F) in
/-- The $F$-linear operator polynomial generator on $R[X]$ given by left composition with
`drinfeldGenPoly F g`, i.e., $P \mapsto \phi_T(P)$. -/
noncomputable def drinfeldPolyGenEnd {r : ℕ} (g : Fin r → R) : Module.End F R[X] :=
  ((isQLinearized_drinfeldGenPoly (F := F) g).map C).evalLinearMap

variable (F) in
/-- The operator polynomial $\phi_a(X) \in R[X]$ of the algebraic rank-$r$ Drinfeld module
attached to `g : Fin r → R`, obtained by applying `aeval (drinfeldPolyGenEnd F g) a` to `X`. -/
noncomputable def drinfeldPoly {r : ℕ} (g : Fin r → R) (a : F[X]) : R[X] :=
  aeval (drinfeldPolyGenEnd F g) a X

variable (F) in
/-- Explicit definitional unfolding of `DrinfeldModular.drinfeldPoly`. -/
theorem drinfeldPoly_def {r : ℕ} (g : Fin r → R) (a : F[X]) :
    drinfeldPoly F g a = aeval (drinfeldPolyGenEnd F g) a X := rfl

private lemma drinfeldPolyGenEnd_apply {r : ℕ} (g : Fin r → R) (P : R[X]) :
    drinfeldPolyGenEnd F g P = (drinfeldGenPoly F g).comp P := by
  rw [drinfeldPolyGenEnd, IsQLinearized.evalLinearMap_apply, eval_map, comp_eq_aeval, aeval_def,
    Polynomial.algebraMap_eq]

@[simp] theorem drinfeldPoly_zero {r : ℕ} (g : Fin r → R) : drinfeldPoly F g 0 = 0 := by
  rw [drinfeldPoly_def, map_zero, LinearMap.zero_apply]

@[simp] theorem drinfeldPoly_one {r : ℕ} (g : Fin r → R) : drinfeldPoly F g 1 = X := by
  rw [drinfeldPoly_def, map_one, one_apply_eq_self]

@[simp] theorem drinfeldPoly_C {r : ℕ} (g : Fin r → R) (c : F) :
    drinfeldPoly F g (C c) = C (algebraMap F R c) * X := by
  rw [drinfeldPoly_def, aeval_C, Module.algebraMap_end_apply, ← smul_eq_C_mul,
    ← IsScalarTower.algebraMap_smul R c (X : R[X])]

@[simp] theorem drinfeldPoly_X {r : ℕ} (g : Fin r → R) :
    drinfeldPoly F g X = drinfeldGenPoly F g := by
  rw [drinfeldPoly_def, aeval_X, drinfeldPolyGenEnd_apply, comp_X]

theorem drinfeldPoly_add {r : ℕ} (g : Fin r → R) (a b : F[X]) :
    drinfeldPoly F g (a + b) = drinfeldPoly F g a + drinfeldPoly F g b := by
  rw [drinfeldPoly_def, map_add, LinearMap.add_apply, ← drinfeldPoly_def, ← drinfeldPoly_def]

theorem drinfeldPoly_smul {r : ℕ} (g : Fin r → R) (c : F) (a : F[X]) :
    drinfeldPoly F g (c • a) = c • drinfeldPoly F g a := by
  rw [drinfeldPoly_def, map_smul, LinearMap.smul_apply, ← drinfeldPoly_def]

private lemma aeval_drinfeldPolyGenEnd_apply {r : ℕ} (g : Fin r → R) (a : F[X]) (P : R[X]) :
    aeval (drinfeldPolyGenEnd F g) a P = (drinfeldPoly F g a).comp P := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, hp, hq, drinfeldPoly_add, add_comp]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, LinearMap.smul_apply,
      drinfeldPoly_smul, smul_comp]
    congr 1
    induction n generalizing P with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', map_mul, mul_apply_eq_comp, aeval_X, drinfeldPolyGenEnd_apply, ih,
        ← comp_assoc, ← drinfeldPolyGenEnd_apply]
      congr 1
      rw [drinfeldPoly_def, drinfeldPoly_def, map_mul, mul_apply_eq_comp, aeval_X]

/-- **Symbolic composition of Drinfeld operator polynomials**:
$\phi_a(\phi_b(X)) = \phi_{a b}(X)$ in $R[X]$. -/
theorem drinfeldPoly_comp {r : ℕ} (g : Fin r → R) (a b : F[X]) :
    (drinfeldPoly F g a).comp (drinfeldPoly F g b) = drinfeldPoly F g (a * b) := by
  rw [← aeval_drinfeldPolyGenEnd_apply, drinfeldPoly_def, drinfeldPoly_def, map_mul,
    mul_apply_eq_comp]

/-- Drinfeld operator polynomials commute under composition. -/
theorem drinfeldPoly_comp_comm {r : ℕ} (g : Fin r → R) (a b : F[X]) :
    (drinfeldPoly F g a).comp (drinfeldPoly F g b) =
      (drinfeldPoly F g b).comp (drinfeldPoly F g a) := by
  rw [drinfeldPoly_comp, mul_comm, ← drinfeldPoly_comp]

/-- Evaluating `drinfeldPoly F g a` at $x \in R$ recovers `drinfeldHom F g a x`. -/
@[simp] theorem eval_drinfeldPoly {r : ℕ} (g : Fin r → R) (a : F[X]) (x : R) :
    (drinfeldPoly F g a).eval x = drinfeldHom F g a x := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq => rw [drinfeldPoly_add, eval_add, drinfeldHom_add_apply, hp, hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, drinfeldPoly_smul, eval_smul,
      map_smul, LinearMap.smul_apply]
    congr 1
    induction n generalizing x with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← drinfeldPoly_comp, eval_comp, drinfeldPoly_X, eval_drinfeldGenPoly, ih,
        drinfeldHom_mul_apply, drinfeldHom_X_apply]

/-- Mapping coefficients of `drinfeldPoly F g a` along an $F[X]$-algebra homomorphism $\varphi$
yields `drinfeldPoly F (φ ∘ g) a`. -/
theorem map_drinfeldPoly [IsScalarTower F F[X] R] {S : Type*} [CommRing S] [Algebra F S]
    [Algebra F[X] S] [IsScalarTower F F[X] S] {r : ℕ} (g : Fin r → R) (φ : R →ₐ[F[X]] S)
    (a : F[X]) : (drinfeldPoly F g a).map φ.toRingHom = drinfeldPoly F (φ ∘ g) a := by
  have hgen : (drinfeldGenPoly F g).map φ.toRingHom = drinfeldGenPoly F (φ ∘ g) := by
    rw [drinfeldGenPoly_def, drinfeldGenPoly_def, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.commutes, Polynomial.map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by simp)
  induction a using Polynomial.induction_on' with
  | add p q hp hq => rw [drinfeldPoly_add, Polynomial.map_add, hp, hq, drinfeldPoly_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, drinfeldPoly_smul, drinfeldPoly_smul]
    have hmap_smul : ∀ P : R[X], (c • P).map φ.toRingHom = c • P.map φ.toRingHom := fun P ↦ by
      ext k
      rw [coeff_map, AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply,
        ← IsScalarTower.algebraMap_smul F[X] c (P.coeff k), AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, AlgHom.map_smul_of_tower, IsScalarTower.algebraMap_smul, coeff_map]
      rfl
    rw [hmap_smul]; congr 1
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← drinfeldPoly_comp, ← drinfeldPoly_comp, drinfeldPoly_X, drinfeldPoly_X,
        map_comp, hgen, ih]

omit [Algebra F[X] R] in
private lemma isQLinearized_pow_natCard_pow {P : R[X]} (hP : P.IsQLinearized (Nat.card F))
    (k : ℕ) : (P ^ (Nat.card F ^ k)).IsQLinearized (Nat.card F) := by
  induction k with
  | zero => simpa using hP
  | succ k ih => rw [pow_succ, pow_mul]; exact ih.pow_natCard

/-- Every operator polynomial `drinfeldPoly F g a` is $|F|$-linearized. -/
theorem isQLinearized_drinfeldPoly {r : ℕ} (g : Fin r → R) (a : F[X]) :
    (drinfeldPoly F g a).IsQLinearized (Nat.card F) := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq => rw [drinfeldPoly_add]; exact hp.add hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, drinfeldPoly_smul]
    refine IsQLinearized.smul ?_ c
    induction n with
    | zero => rw [pow_zero, drinfeldPoly_one]; exact IsQLinearized.X (Nat.card F)
    | succ k ih =>
      rw [pow_succ', ← drinfeldPoly_comp, drinfeldPoly_X, drinfeldGenPoly_def, add_comp, mul_comp,
        C_comp, X_comp, sum_comp]
      refine (ih.C_mul _).add ?_
      have hsum : ∀ s : Finset (Fin r),
          (∑ i ∈ s, (C (g i) * X ^ (Nat.card F ^ (i.1 + 1))).comp
            (drinfeldPoly F g (X ^ k))).IsQLinearized (Nat.card F) := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert j s hj ihs =>
          rw [Finset.sum_insert hj, mul_comp, C_comp, pow_comp, X_comp]
          exact ((isQLinearized_pow_natCard_pow ih (j.1 + 1)).C_mul (g j)).add ihs
      exact hsum Finset.univ

theorem eval_zero_drinfeldPoly {r : ℕ} (g : Fin r → R) (a : F[X]) :
    (drinfeldPoly F g a).eval 0 = 0 :=
  (isQLinearized_drinfeldPoly g a).eval_zero Finite.one_lt_card

theorem X_dvd_drinfeldPoly {r : ℕ} (g : Fin r → R) (a : F[X]) : X ∣ drinfeldPoly F g a := by
  rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_zero_drinfeldPoly]

/-- Divisibility $d \mid a$ in $F[X]$ implies $\phi_d \mid \phi_a$ in $R[X]$. -/
theorem drinfeldPoly_dvd_of_dvd {r : ℕ} (g : Fin r → R) {d a : F[X]} (hda : d ∣ a) :
    drinfeldPoly F g d ∣ drinfeldPoly F g a := by
  rcases hda with ⟨m, rfl⟩
  obtain ⟨H, hH⟩ := X_dvd_drinfeldPoly (F := F) g m
  rw [mul_comm d m, ← drinfeldPoly_comp, hH, mul_comp, X_comp]
  exact dvd_mul_right _ _

omit [Field F] [Finite F] [Algebra F R] [Algebra F[X] R] in
private lemma coeff_pow_one_eq_zero_of_X_dvd {P : R[X]} (hX : X ∣ P) {m : ℕ} (hm : 2 ≤ m) :
    (P ^ m).coeff 1 = 0 := by
  rcases hX with ⟨H, rfl⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [mul_pow, pow_add, mul_assoc, coeff_X_pow_mul']
  simp

/-- The linear coefficient $[X^1]\phi_a(X)$ equals $\iota(a) \in R$. -/
@[simp] theorem coeff_drinfeldPoly_one [IsScalarTower F F[X] R] {r : ℕ} (g : Fin r → R)
    (a : F[X]) : (drinfeldPoly F g a).coeff 1 = algebraMap F[X] R a := by
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  induction a using Polynomial.induction_on' with
  | add p q hp hq' => rw [drinfeldPoly_add, coeff_add, hp, hq', map_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, drinfeldPoly_smul,
      AddMonoidAlgebra.coeff_smul_apply, Algebra.smul_def, Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply F F[X] R]
    congr 1
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← drinfeldPoly_comp, drinfeldPoly_X, drinfeldGenPoly_def, add_comp, mul_comp,
        C_comp, X_comp, sum_comp, coeff_add, coeff_C_mul, ih, map_mul, finsetSum_coeff]
      have hzero : ∑ i : Fin r,
          ((C (g i) * X ^ (Nat.card F ^ (i.1 + 1))).comp (drinfeldPoly F g (X ^ k))).coeff 1 =
            0 := Finset.sum_eq_zero fun i _ ↦ by
        rw [mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul]
        have h2 : 2 ≤ Nat.card F ^ (i.1 + 1) :=
          hq.trans (Nat.le_self_pow (Nat.succ_ne_zero i.1) (Nat.card F))
        rw [coeff_pow_one_eq_zero_of_X_dvd (X_dvd_drinfeldPoly g (X ^ k)) h2, mul_zero]
      rw [hzero, add_zero]

/-- The formal derivative of $\phi_a(X)$ is the constant polynomial $C(\iota(a))$. -/
@[simp] theorem derivative_drinfeldPoly [IsScalarTower F F[X] R] {r : ℕ} (g : Fin r → R)
    (a : F[X]) : derivative (drinfeldPoly F g a) = C (algebraMap F[X] R a) := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  obtain ⟨f, hf⟩ :=
    (isQLinearized_iff_mem_range_qLinearizedMap hq).mp (isQLinearized_drinfeldPoly g a)
  have hf0 : f.coeff 0 = algebraMap F[X] R a := by
    have h1 := coeff_qLinearizedMap_pow hq f 0
    rw [pow_zero, hf, coeff_drinfeldPoly_one] at h1; exact h1.symm
  rw [← hf]
  have hcast : ((Nat.card F : ℕ) : R) = 0 := by
    let _ := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card, ← map_natCast (algebraMap F R),
      FiniteField.cast_card_eq_zero, map_zero]
  have hderiv : ∀ p : R[X], derivative (qLinearizedMap R (Nat.card F) p) = C (p.coeff 0) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => rw [map_add, derivative_add, h₁, h₂, coeff_add, C_add]
    | monomial i c =>
      rw [qLinearizedMap_monomial, derivative_monomial, coeff_monomial_apply]
      cases i with
      | zero => simp
      | succ j =>
        rw [ite_eq_right (Nat.succ_ne_zero j), map_zero, pow_succ', Nat.cast_mul, hcast, zero_mul,
          mul_zero, monomial_zero_right]
  rw [hderiv f, hf0]

/-! ### 2. Degree and Top Coefficient Formula -/

private lemma geom_pow_sub_one_dvd (q r d : ℕ) : q ^ r - 1 ∣ q ^ (r * d) - 1 := by
  rw [pow_mul]; exact Nat.sub_one_dvd_pow_sub_one (q ^ r) d

private lemma geom_exp_succ (q r d : ℕ) (hq : 1 < q) (hr : 1 ≤ r) :
    (q ^ (r * (d + 1)) - 1) / (q ^ r - 1) =
      1 + q ^ r * ((q ^ (r * d) - 1) / (q ^ r - 1)) := by
  have hqr : 1 < q ^ r := Nat.one_lt_pow (by omega) hq
  have hpos : 0 < q ^ r - 1 := by omega
  have hmul : (q ^ r - 1) * ((q ^ (r * d) - 1) / (q ^ r - 1)) = q ^ (r * d) - 1 :=
    Nat.mul_div_cancel' (geom_pow_sub_one_dvd q r d)
  have h1 : 1 ≤ q ^ (r * d) := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ q ^ r := by omega
  have h12 : 1 ≤ q ^ r * q ^ (r * d) := Nat.mul_pos h2 h1
  have hnum : q ^ (r * (d + 1)) - 1 =
      (q ^ r - 1) * (1 + q ^ r * ((q ^ (r * d) - 1) / (q ^ r - 1))) := by
    calc q ^ (r * (d + 1)) - 1
        = q ^ r * q ^ (r * d) - 1 := by rw [mul_add, mul_one, pow_add, mul_comm]
      _ = (q ^ r - 1) + q ^ r * (q ^ (r * d) - 1) := by zify [h1, h2, h12]; ring
      _ = (q ^ r - 1) + q ^ r * ((q ^ r - 1) * ((q ^ (r * d) - 1) / (q ^ r - 1))) := by rw [hmul]
      _ = (q ^ r - 1) * (1 + q ^ r * ((q ^ (r * d) - 1) / (q ^ r - 1))) := by ring
  rw [hnum, Nat.mul_div_cancel_left _ hpos]

end OperatorPoly

section DegreeAndLeadingCoeff

variable {F R : Type*} [Field F] [Finite F] [CommRing R] [IsDomain R]
  [Algebra F R] [Algebra F[X] R]

private lemma drinfeldPoly_X_pow_degree_and_lc {r : ℕ} (hr : 1 ≤ r) (g : Fin r → R)
    (hΔ : g ⟨r - 1, by omega⟩ ≠ 0) (k : ℕ) :
    (drinfeldPoly F g (X ^ k)).natDegree = Nat.card F ^ (r * k) ∧
      (drinfeldPoly F g (X ^ k)).leadingCoeff =
        (g ⟨r - 1, by omega⟩) ^ ((Nat.card F ^ (r * k) - 1) / (Nat.card F ^ r - 1)) := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  set Δ : R := g ⟨r - 1, by omega⟩
  set lastIdx : Fin r := ⟨r - 1, by omega⟩
  induction k with
  | zero => simp [drinfeldPoly_one]
  | succ k ih =>
    rcases ih with ⟨hdeg, hlc⟩
    set P : R[X] := drinfeldPoly F g (X ^ k)
    have hP_ne : P ≠ 0 := fun h0 ↦
      pow_ne_zero _ hΔ (by rw [h0, leadingCoeff_zero] at hlc; exact hlc.symm)
    have hstep : drinfeldPoly F g (X ^ (k + 1)) =
        C (algebraMap F[X] R X) * P +
          ∑ i : Fin r, C (g i) * P ^ (Nat.card F ^ (i.1 + 1)) := by
      rw [pow_succ', ← drinfeldPoly_comp, drinfeldPoly_X, drinfeldGenPoly_def, add_comp, mul_comp,
        C_comp, X_comp, sum_comp]
      exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [mul_comp, C_comp, pow_comp, X_comp])
    set topTerm : R[X] := C Δ * P ^ (Nat.card F ^ r)
    have hlast_eq : C (g lastIdx) * P ^ (Nat.card F ^ (lastIdx.1 + 1)) = topTerm := by
      have : lastIdx.1 + 1 = r := by dsimp [lastIdx]; omega
      rw [this]
    have htop_lc : topTerm.leadingCoeff =
        Δ ^ ((Nat.card F ^ (r * (k + 1)) - 1) / (Nat.card F ^ r - 1)) := by
      rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow, hlc, ← pow_mul, ← pow_succ',
        geom_exp_succ (Nat.card F) r k hq hr, add_comm 1, mul_comm (Nat.card F ^ r)]
    have htop_ne : topTerm ≠ 0 := fun h0 ↦
      pow_ne_zero _ hΔ (by rw [h0, leadingCoeff_zero] at htop_lc; exact htop_lc.symm)
    have htop_deg : topTerm.natDegree = Nat.card F ^ (r * (k + 1)) := by
      rw [natDegree_C_mul hΔ, natDegree_pow, hdeg, ← pow_add, mul_add, mul_one, add_comm]
    let rest : R[X] := C (algebraMap F[X] R X) * P +
      ∑ i ∈ Finset.univ.erase lastIdx, C (g i) * P ^ (Nat.card F ^ (i.1 + 1))
    have hdecomp : drinfeldPoly F g (X ^ (k + 1)) = rest + topTerm := by
      rw [hstep, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ lastIdx), hlast_eq]; ring
    have hdeg_lt : rest.degree < topTerm.degree := by
      rw [degree_eq_natDegree htop_ne, htop_deg]
      refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · refine (degree_mul_le _ _).trans_lt ?_
        refine (add_le_add degree_C_le (le_of_eq (degree_eq_natDegree hP_ne))).trans_lt ?_
        rw [zero_add, hdeg]
        exact WithBot.coe_lt_coe.mpr ((Nat.pow_lt_pow_iff_right hq).mpr (by nlinarith))
      · refine (degree_sum_le _ _).trans_lt ?_
        rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
        intro i hi
        have hi_lt : i.1 + 1 < r := by
          have : i.1 ≠ r - 1 := fun heq ↦ (Finset.mem_erase.mp hi).1 (Fin.ext heq)
          omega
        refine (degree_mul_le _ _).trans_lt ?_
        refine (add_le_add degree_C_le (le_of_eq (degree_eq_natDegree
          (pow_ne_zero _ hP_ne)))).trans_lt ?_
        rw [zero_add, natDegree_pow, hdeg, ← pow_add]
        exact WithBot.coe_lt_coe.mpr ((Nat.pow_lt_pow_iff_right hq).mpr (by nlinarith))
    exact ⟨by rw [hdecomp, natDegree_add_eq_right_of_degree_lt hdeg_lt, htop_deg],
      by rw [hdecomp, leadingCoeff_add_of_degree_lt hdeg_lt, htop_lc]⟩

private lemma coeff_drinfeldPoly_of_natDegree_le {r : ℕ} (hr : 1 ≤ r) (g : Fin r → R)
    (hΔ : g ⟨r - 1, by omega⟩ ≠ 0) (a : F[X]) {m : ℕ} (hm : a.natDegree ≤ m) :
    (drinfeldPoly F g a).natDegree ≤ Nat.card F ^ (r * m) ∧
      (drinfeldPoly F g a).coeff (Nat.card F ^ (r * m)) =
        algebraMap F R (a.coeff m) *
          (g ⟨r - 1, by omega⟩) ^ ((Nat.card F ^ (r * m) - 1) / (Nat.card F ^ r - 1)) := by
  classical
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hexp : drinfeldPoly F g a = ∑ k ∈ a.support, a.coeff k • drinfeldPoly F g (X ^ k) := by
    conv_lhs => rw [a.as_sum_support_C_mul_X_pow]
    simp_rw [← smul_eq_C_mul]
    induction a.support using Finset.induction_on with
    | empty => simp
    | insert k s hks ih =>
      rw [Finset.sum_insert hks, drinfeldPoly_add, drinfeldPoly_smul, ih, Finset.sum_insert hks]
  refine ⟨?_, ?_⟩
  · rw [hexp]
    refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ (natDegree_smul_le _ _).trans ?_
    rw [(drinfeldPoly_X_pow_degree_and_lc hr g hΔ k).1]
    exact Nat.pow_le_pow_right (zero_lt_one.trans hq)
      (Nat.mul_le_mul_left r ((le_natDegree_of_mem_supp k hk).trans hm))
  · rw [hexp, finsetSum_coeff]
    have hterm : ∀ k ∈ a.support, k ≠ m →
        (a.coeff k • drinfeldPoly F g (X ^ k)).coeff (Nat.card F ^ (r * m)) = 0 := fun k hk hne ↦ by
      have hlt : (drinfeldPoly F g (X ^ k)).natDegree < Nat.card F ^ (r * m) := by
        rw [(drinfeldPoly_X_pow_degree_and_lc hr g hΔ k).1]
        exact (Nat.pow_lt_pow_iff_right hq).mpr (Nat.mul_lt_mul_of_pos_left
          (lt_of_le_of_ne ((le_natDegree_of_mem_supp k hk).trans hm) hne) (by omega))
      rw [AddMonoidAlgebra.coeff_smul_apply, coeff_eq_zero_of_natDegree_lt hlt, smul_zero]
    by_cases hmem : m ∈ a.support
    · rw [Finset.sum_eq_single m (fun k hk hne ↦ hterm k hk hne) fun h ↦ False.elim (h hmem)]
      have hprops := drinfeldPoly_X_pow_degree_and_lc (F := F) hr g hΔ m
      rw [AddMonoidAlgebra.coeff_smul_apply, Algebra.smul_def]
      congr 1
      conv_lhs => rw [← hprops.1]
      exact hprops.2
    · rw [Finset.sum_eq_zero fun k hk ↦ hterm k hk fun hkm ↦ hmem (hkm ▸ hk),
        notMem_support_iff.mp hmem, map_zero, zero_mul]

/-- **Degree of a rank-$r$ Drinfeld operator polynomial**: for $a \ne 0$ and $\Delta = g_r \ne 0$,
$\deg(\phi_a) = q^{r \deg a}$. -/
theorem natDegree_drinfeldPoly {r : ℕ} (hr : 1 ≤ r) (g : Fin r → R)
    (hΔ : g ⟨r - 1, by omega⟩ ≠ 0) {a : F[X]} (ha : a ≠ 0) :
    (drinfeldPoly F g a).natDegree = Nat.card F ^ (r * a.natDegree) := by
  have ⟨hle, htop⟩ := coeff_drinfeldPoly_of_natDegree_le hr g hΔ a le_rfl
  refine le_antisymm hle (le_natDegree_of_ne_zero ?_)
  rw [htop, coeff_natDegree]
  exact mul_ne_zero ((map_ne_zero_iff _ (RingHom.injective (algebraMap F R))).mpr
    (leadingCoeff_ne_zero.mpr ha)) (pow_ne_zero _ hΔ)

/-- For $a \ne 0$ and $\Delta = g_r \ne 0$, the operator polynomial $\phi_a$ is nonzero. -/
theorem drinfeldPoly_ne_zero {r : ℕ} (hr : 1 ≤ r) (g : Fin r → R)
    (hΔ : g ⟨r - 1, by omega⟩ ≠ 0) {a : F[X]} (ha : a ≠ 0) : drinfeldPoly F g a ≠ 0 := by
  intro h0
  have htop := (coeff_drinfeldPoly_of_natDegree_le hr g hΔ a le_rfl).2
  rw [h0, coeff_zero, coeff_natDegree] at htop
  exact mul_ne_zero ((map_ne_zero_iff _ (RingHom.injective (algebraMap F R))).mpr
    (leadingCoeff_ne_zero.mpr ha)) (pow_ne_zero _ hΔ) htop.symm

/-- **Leading coefficient of a rank-$r$ Drinfeld operator polynomial**: for $a \ne 0$ and
$\Delta = g_r \ne 0$,
$\mathrm{lc}(\phi_a) = \mathrm{lc}(a) \cdot \Delta^{(q^{r \deg a} - 1) / (q^r - 1)}$. -/
theorem leadingCoeff_drinfeldPoly {r : ℕ} (hr : 1 ≤ r) (g : Fin r → R)
    (hΔ : g ⟨r - 1, by omega⟩ ≠ 0) {a : F[X]} (ha : a ≠ 0) :
    (drinfeldPoly F g a).leadingCoeff =
      algebraMap F R a.leadingCoeff *
        (g ⟨r - 1, by omega⟩) ^ ((Nat.card F ^ (r * a.natDegree) - 1) / (Nat.card F ^ r - 1)) := by
  rw [leadingCoeff, natDegree_drinfeldPoly hr g hΔ ha,
    (coeff_drinfeldPoly_of_natDegree_le hr g hΔ a le_rfl).2, leadingCoeff]

/-- **Top coefficient formula for monic $a$**: for monic $a \in F[X]$ of degree $d$ and
$\Delta = g_r \ne 0$, $\mathrm{lc}(\phi_a) = \Delta^{(q^{r d} - 1)/(q^r - 1)}$. -/
theorem leadingCoeff_drinfeldPoly_of_monic {r : ℕ} (hr : 1 ≤ r) (g : Fin r → R)
    (hΔ : g ⟨r - 1, by omega⟩ ≠ 0) {a : F[X]} (ha : a.Monic) :
    (drinfeldPoly F g a).leadingCoeff =
      (g ⟨r - 1, by omega⟩) ^ ((Nat.card F ^ (r * a.natDegree) - 1) / (Nat.card F ^ r - 1)) := by
  rw [leadingCoeff_drinfeldPoly hr g hΔ ha.ne_zero, ha.leadingCoeff, map_one, one_mul]

/-- For nonzero $a \in F[X]$ and $\Delta = g_r \ne 0$, $\mathrm{lc}(\phi_a) \ne 0$. -/
theorem leadingCoeff_drinfeldPoly_ne_zero {r : ℕ} (hr : 1 ≤ r) (g : Fin r → R)
    (hΔ : g ⟨r - 1, by omega⟩ ≠ 0) {a : F[X]} (ha : a ≠ 0) :
    (drinfeldPoly F g a).leadingCoeff ≠ 0 :=
  leadingCoeff_ne_zero.mpr (drinfeldPoly_ne_zero hr g hΔ ha)

end DegreeAndLeadingCoeff

/-! ### 3. Torsion and Reciprocal Torsion Polynomial $S_a(X)$ -/

section TorsionAndRecip

variable {F L : Type*} [Field F] [Finite F] [Field L] [Algebra F L] [Algebra F[X] L]

/-- **Separability of Drinfeld operator polynomials**: if $\iota(a) \ne 0$ in $L$, then
$\phi_a(X) \in L[X]$ is separable. -/
theorem separable_drinfeldPoly [IsScalarTower F F[X] L] {r : ℕ} (g : Fin r → L) {a : F[X]}
    (haL : algebraMap F[X] L a ≠ 0) : (drinfeldPoly F g a).Separable := by
  rw [Separable, derivative_drinfeldPoly]
  exact ⟨0, C (algebraMap F[X] L a)⁻¹, by
    rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ haL, C_1]⟩

variable (F) in
/-- The $F$-linear $a$-torsion submodule $\ker(\phi_a) = \{x \in L : \phi_a(x) = 0\} \subseteq L$
of the rank-$r$ Drinfeld module attached to `g : Fin r → L`. -/
noncomputable def drinfeldTorsion {r : ℕ} (g : Fin r → L) (a : F[X]) : Submodule F L :=
  (isQLinearized_drinfeldPoly (F := F) g a).rootSubmodule

variable (F) in
/-- Explicit definitional unfolding of `DrinfeldModular.drinfeldTorsion`. -/
theorem drinfeldTorsion_def {r : ℕ} (g : Fin r → L) (a : F[X]) :
    drinfeldTorsion F g a = (isQLinearized_drinfeldPoly (F := F) g a).rootSubmodule := rfl

@[simp, grind =] theorem mem_drinfeldTorsion_iff {r : ℕ} {g : Fin r → L} {a : F[X]} {x : L} :
    x ∈ drinfeldTorsion F g a ↔ (drinfeldPoly F g a).eval x = 0 := Iff.rfl

theorem mem_drinfeldTorsion_iff_hom {r : ℕ} {g : Fin r → L} {a : F[X]} {x : L} :
    x ∈ drinfeldTorsion F g a ↔ drinfeldHom F g a x = 0 := by
  rw [mem_drinfeldTorsion_iff, eval_drinfeldPoly]

/-- For $a \ne 0$ and $\Delta = g_r \ne 0$, `drinfeldTorsion F g a` is finite. -/
theorem finite_drinfeldTorsion {r : ℕ} (hr : 1 ≤ r) (g : Fin r → L)
    (hΔ : g ⟨r - 1, by omega⟩ ≠ 0) {a : F[X]} (ha : a ≠ 0) :
    Finite (drinfeldTorsion F g a) :=
  Set.Finite.to_subtype
    ((Polynomial.finite_setOfPred_isRoot (drinfeldPoly_ne_zero hr g hΔ ha)).subset fun x hx ↦ by
      rwa [Set.mem_ofPred_eq, IsRoot.def, ← mem_drinfeldTorsion_iff])

/-- Over an algebraically closed field $L$ with $\iota(a) \ne 0$ and $\Delta = g_r \ne 0$,
the cardinality of the $a$-torsion submodule is $q^{r \deg a}$. -/
theorem natCard_drinfeldTorsion [IsScalarTower F F[X] L] [IsAlgClosed L] {r : ℕ} (hr : 1 ≤ r)
    (g : Fin r → L) (hΔ : g ⟨r - 1, by omega⟩ ≠ 0) {a : F[X]} (haL : algebraMap F[X] L a ≠ 0) :
    Nat.card (drinfeldTorsion F g a) = Nat.card F ^ (r * a.natDegree) := by
  classical
  have ha : a ≠ 0 := fun h0 ↦ haL (by rw [h0, map_zero])
  have hne : drinfeldPoly F g a ≠ 0 := drinfeldPoly_ne_zero hr g hΔ ha
  let S : Finset L := (drinfeldPoly F g a).roots.toFinset
  have hmem : ∀ x : L, x ∈ S ↔ x ∈ drinfeldTorsion F g a := fun x ↦ by
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, mem_drinfeldTorsion_iff]
  let e : S ≃ drinfeldTorsion F g a :=
    ⟨fun x ↦ ⟨x.1, (hmem x.1).mp x.2⟩, fun y ↦ ⟨y.1, (hmem y.1).mpr y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Multiset.toFinset_card_of_nodup (nodup_roots (separable_drinfeldPoly g haL)),
    ← (IsAlgClosed.splits (drinfeldPoly F g a)).natDegree_eq_card_roots,
    natDegree_drinfeldPoly hr g hΔ ha]

/-- Over an algebraically closed field $L$ with $\iota(a) \ne 0$ and $\Delta = g_r \ne 0$,
the $F$-dimension of the $a$-torsion submodule is $r \deg a$. -/
theorem finrank_drinfeldTorsion [IsScalarTower F F[X] L] [IsAlgClosed L] {r : ℕ} (hr : 1 ≤ r)
    (g : Fin r → L) (hΔ : g ⟨r - 1, by omega⟩ ≠ 0) {a : F[X]} (haL : algebraMap F[X] L a ≠ 0) :
    Module.finrank F (drinfeldTorsion F g a) = r * a.natDegree := by
  have ha : a ≠ 0 := fun h0 ↦ haL (by rw [h0, map_zero])
  have := finite_drinfeldTorsion hr g hΔ ha
  have := Module.finite_of_finite F (M := drinfeldTorsion F g a)
  have hcard := Module.natCard_eq_pow_finrank (K := F) (V := drinfeldTorsion F g a)
  rw [natCard_drinfeldTorsion hr g hΔ haL] at hcard
  exact Nat.pow_right_injective Finite.one_lt_card hcard.symm

/-- Over an algebraically closed field $L$ with $\iota(a) \ne 0$ and $\Delta = g_r \ne 0$,
$\phi_a(X) = \mathrm{lc}(\phi_a) \cdot P_{\ker \phi_a}(X)$. -/
theorem drinfeldPoly_eq_leadingCoeff_mul_subspacePolynomial [IsScalarTower F F[X] L]
    [IsAlgClosed L] {r : ℕ} (hr : 1 ≤ r) (g : Fin r → L) (hΔ : g ⟨r - 1, by omega⟩ ≠ 0)
    {a : F[X]} (haL : algebraMap F[X] L a ≠ 0) [Module.Finite F (drinfeldTorsion F g a)] :
    drinfeldPoly F g a =
      C (drinfeldPoly F g a).leadingCoeff * (drinfeldTorsion F g a).subspacePolynomial := by
  classical
  have ha : a ≠ 0 := fun h0 ↦ haL (by rw [h0, map_zero])
  have hlc_ne : (drinfeldPoly F g a).leadingCoeff ≠ 0 :=
    leadingCoeff_drinfeldPoly_ne_zero hr g hΔ ha
  let M : L[X] := C (drinfeldPoly F g a).leadingCoeff⁻¹ * drinfeldPoly F g a
  have hM_monic : M.Monic := by
    rw [Monic.def, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc_ne]
  have hM_deg : M.natDegree = Nat.card F ^ (r * a.natDegree) := by
    rw [natDegree_C_mul (inv_ne_zero hlc_ne), natDegree_drinfeldPoly hr g hΔ ha]
  have hPW_monic : (drinfeldTorsion F g a).subspacePolynomial.Monic :=
    Submodule.monic_subspacePolynomial _
  have hPW_deg : (drinfeldTorsion F g a).subspacePolynomial.natDegree =
      Nat.card F ^ (r * a.natDegree) := by
    rw [Submodule.natDegree_subspacePolynomial, finrank_drinfeldTorsion hr g hΔ haL]
  have hdvd : (drinfeldTorsion F g a).subspacePolynomial ∣ M := by
    have := Module.finite_of_finite F (M := drinfeldTorsion F g a)
    let _ : Fintype (drinfeldTorsion F g a) := Fintype.ofFinite _
    rw [Submodule.subspacePolynomial_eq_prod]
    let emb : drinfeldTorsion F g a ↪ L := ⟨Subtype.val, Subtype.val_injective⟩
    have hprod_eq : ∏ w : drinfeldTorsion F g a, (X - C (w : L)) =
        ((Finset.univ.map emb).val.map fun x : L ↦ X - C x).prod := by
      rw [← Finset.prod_eq_multiset_prod, Finset.prod_map]; rfl
    rw [hprod_eq, Multiset.prod_X_sub_C_dvd_iff_le_roots hM_monic.ne_zero,
      Multiset.le_iff_subset (Finset.nodup _)]
    intro x hx
    obtain ⟨w, -, rfl⟩ := Finset.mem_map.mp hx
    rw [mem_roots hM_monic.ne_zero, IsRoot.def, eval_mul, eval_C]
    have hw : (drinfeldPoly F g a).eval (emb w) = 0 := mem_drinfeldTorsion_iff.mp w.2
    rw [hw, mul_zero]
  have hMeq : M = (drinfeldTorsion F g a).subspacePolynomial :=
    eq_of_monic_of_dvd_of_natDegree_le hPW_monic hM_monic hdvd (by omega)
  rw [← hMeq]
  simp only [M, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hlc_ne, C_1, one_mul]

variable (F) in
/-- The reciprocal torsion polynomial
$S_a(X) = \mathrm{lc}(\phi_a)^{-1} \cdot \mathrm{reverse}(\phi_a)
= \mathrm{lc}(\phi_a)^{-1} X^{\deg \phi_a} \phi_a(X^{-1})$. -/
noncomputable def recipTorsionPoly {r : ℕ} (g : Fin r → L) (a : F[X]) : L[X] :=
  C (drinfeldPoly F g a).leadingCoeff⁻¹ * (drinfeldPoly F g a).reverse

variable (F) in
/-- Explicit definitional unfolding of `DrinfeldModular.recipTorsionPoly`. -/
theorem recipTorsionPoly_def {r : ℕ} (g : Fin r → L) (a : F[X]) :
    recipTorsionPoly F g a =
      C (drinfeldPoly F g a).leadingCoeff⁻¹ * (drinfeldPoly F g a).reverse := rfl

@[simp] theorem coeff_zero_recipTorsionPoly {r : ℕ} (hr : 1 ≤ r) (g : Fin r → L)
    (hΔ : g ⟨r - 1, by omega⟩ ≠ 0) {a : F[X]} (ha : a ≠ 0) :
    (recipTorsionPoly F g a).coeff 0 = 1 := by
  rw [recipTorsionPoly_def, coeff_C_mul, coeff_zero_reverse,
    inv_mul_cancel₀ (leadingCoeff_drinfeldPoly_ne_zero hr g hΔ ha)]

@[simp] theorem eval_zero_recipTorsionPoly {r : ℕ} (hr : 1 ≤ r) (g : Fin r → L)
    (hΔ : g ⟨r - 1, by omega⟩ ≠ 0) {a : F[X]} (ha : a ≠ 0) :
    (recipTorsionPoly F g a).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_recipTorsionPoly hr g hΔ ha]

/-- Explicit coefficient expansion of $S_a(X)$ in terms of the $|F|$-linearized coefficients of
$\phi_a(X)$:
$S_a(X) = \mathrm{lc}(\phi_a)^{-1} \sum_{j = 0}^{r \deg a} {}_a\ell_j X^{q^{r \deg a} - q^j}$. -/
theorem recipTorsionPoly_eq_sum {r : ℕ} (hr : 1 ≤ r) (g : Fin r → L)
    (hΔ : g ⟨r - 1, by omega⟩ ≠ 0) {a : F[X]} (ha : a ≠ 0) :
    recipTorsionPoly F g a =
      C (drinfeldPoly F g a).leadingCoeff⁻¹ *
        ∑ j ∈ Finset.range (r * a.natDegree + 1),
          C ((drinfeldPoly F g a).coeff (Nat.card F ^ j)) *
            X ^ (Nat.card F ^ (r * a.natDegree) - Nat.card F ^ j) := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hdeg : (drinfeldPoly F g a).natDegree = Nat.card F ^ (r * a.natDegree) :=
    natDegree_drinfeldPoly hr g hΔ ha
  rw [recipTorsionPoly_def]; congr 1; ext k
  rw [coeff_reverse, hdeg, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow]
  by_cases hk : k ≤ Nat.card F ^ (r * a.natDegree)
  · rw [revAt_le hk]
    by_cases hex : ∃ j : ℕ, Nat.card F ^ (r * a.natDegree) - k = Nat.card F ^ j
    · rcases hex with ⟨j, hj⟩
      have hpow_j : Nat.card F ^ j ≤ Nat.card F ^ (r * a.natDegree) := by omega
      have hj_mem : j ∈ Finset.range (r * a.natDegree + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.pow_le_pow_iff_right hq).mp hpow_j))
      have hk_eq : k = Nat.card F ^ (r * a.natDegree) - Nat.card F ^ j := by omega
      rw [Finset.sum_eq_single j]
      · simp only [hk_eq, ↓reduceIte, mul_one]; rw [Nat.sub_sub_self hpow_j]
      · intro i hi hine
        have hpow_i : Nat.card F ^ i ≤ Nat.card F ^ (r * a.natDegree) :=
          Nat.pow_le_pow_right (zero_lt_one.trans hq) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        have hne : k ≠ Nat.card F ^ (r * a.natDegree) - Nat.card F ^ i := by
          intro hki
          have hpow : Nat.card F ^ i = Nat.card F ^ j := by omega
          exact hine (Nat.pow_right_injective hq hpow)
        simp [hne]
      · exact fun h ↦ False.elim (h hj_mem)
    · push Not at hex
      have hzero : (drinfeldPoly F g a).coeff (Nat.card F ^ (r * a.natDegree) - k) = 0 := by
        by_contra hne
        obtain ⟨j, hj⟩ := isQLinearized_drinfeldPoly g a _ hne
        exact hex j hj
      rw [hzero]; symm
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hpow_le : Nat.card F ^ j ≤ Nat.card F ^ (r * a.natDegree) :=
        Nat.pow_le_pow_right (zero_lt_one.trans hq) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      have hne : k ≠ Nat.card F ^ (r * a.natDegree) - Nat.card F ^ j :=
        fun hkj ↦ hex j (by omega)
      simp [hne]
  · push Not at hk
    rw [revAt_eq_self_of_lt hk, coeff_eq_zero_of_natDegree_lt (by omega)]; symm
    exact Finset.sum_eq_zero fun j _ ↦ by
      simp [show k ≠ Nat.card F ^ (r * a.natDegree) - Nat.card F ^ j by omega]

/-- **Evaluation formula for $S_a$**: for $z \ne 0$, $a \ne 0$, and $\Delta = g_r \ne 0$,
$S_a(z) = \mathrm{lc}(\phi_a)^{-1} \cdot z^{q^{r \deg a}} \cdot \phi_a(z^{-1})$. -/
theorem eval_recipTorsionPoly {r : ℕ} (hr : 1 ≤ r) (g : Fin r → L)
    (hΔ : g ⟨r - 1, by omega⟩ ≠ 0) {a : F[X]} (ha : a ≠ 0) {z : L} (hz : z ≠ 0) :
    (recipTorsionPoly F g a).eval z =
      (drinfeldPoly F g a).leadingCoeff⁻¹ *
        z ^ (Nat.card F ^ (r * a.natDegree)) * (drinfeldPoly F g a).eval z⁻¹ := by
  let _ : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  have hrev := eval₂_reverse_mul_pow (RingHom.id L) z⁻¹ (drinfeldPoly F g a)
  rw [invOf_eq_right_inv (inv_mul_cancel₀ hz), natDegree_drinfeldPoly hr g hΔ ha] at hrev
  have heval_rev : (drinfeldPoly F g a).reverse.eval z =
      z ^ (Nat.card F ^ (r * a.natDegree)) * (drinfeldPoly F g a).eval z⁻¹ := by
    have h1 : (drinfeldPoly F g a).reverse.eval z *
        (z⁻¹) ^ (Nat.card F ^ (r * a.natDegree)) = (drinfeldPoly F g a).eval z⁻¹ := hrev
    calc (drinfeldPoly F g a).reverse.eval z
        = (drinfeldPoly F g a).reverse.eval z *
            ((z⁻¹) ^ (Nat.card F ^ (r * a.natDegree)) * z ^ (Nat.card F ^ (r * a.natDegree))) := by
          rw [← mul_pow, inv_mul_cancel₀ hz, one_pow, mul_one]
      _ = ((drinfeldPoly F g a).reverse.eval z * (z⁻¹) ^ (Nat.card F ^ (r * a.natDegree))) *
            z ^ (Nat.card F ^ (r * a.natDegree)) := by ring
      _ = z ^ (Nat.card F ^ (r * a.natDegree)) * (drinfeldPoly F g a).eval z⁻¹ := by
          rw [h1, mul_comm]
  rw [recipTorsionPoly_def, eval_mul, eval_C, heval_rev, mul_assoc]

/-- **Reciprocal evaluation identity**: for $z \ne 0$, $a \ne 0$, and $\Delta = g_r \ne 0$,
$(\phi_a(z^{-1}))^{-1} = \mathrm{lc}(\phi_a)^{-1} z^{q^{r \deg a}} / S_a(z)$. -/
theorem inv_eval_drinfeldPoly_inv {r : ℕ} (hr : 1 ≤ r) (g : Fin r → L)
    (hΔ : g ⟨r - 1, by omega⟩ ≠ 0) {a : F[X]} (ha : a ≠ 0) {z : L} (hz : z ≠ 0) :
    ((drinfeldPoly F g a).eval z⁻¹)⁻¹ =
      (drinfeldPoly F g a).leadingCoeff⁻¹ * z ^ (Nat.card F ^ (r * a.natDegree)) /
        (recipTorsionPoly F g a).eval z := by
  have hlc : (drinfeldPoly F g a).leadingCoeff ≠ 0 := leadingCoeff_drinfeldPoly_ne_zero hr g hΔ ha
  rw [eval_recipTorsionPoly hr g hΔ ha hz]
  have hne : (drinfeldPoly F g a).leadingCoeff⁻¹ * z ^ (Nat.card F ^ (r * a.natDegree)) ≠ 0 :=
    mul_ne_zero (inv_ne_zero hlc) (pow_ne_zero _ hz)
  by_cases hφ : (drinfeldPoly F g a).eval z⁻¹ = 0
  · simp [hφ]
  · field_simp [hne, hφ]

omit [Field F] [Finite F] [Algebra F L] [Algebra F[X] L] in
private lemma reverse_X_sub_C (u : L) : (X - C u : L[X]).reverse = 1 - C u * X := by
  rw [reverse, natDegree_X_sub_C]
  ext k
  rw [coeff_reflect, coeff_sub, coeff_sub, coeff_one, coeff_C_mul, coeff_X]
  match k with
  | 0 => simp [revAt_le]
  | 1 => simp [revAt_le]
  | k + 2 =>
    rw [revAt_eq_self_of_lt (by omega : 1 < k + 2), coeff_X, coeff_C]
    simp

/-- **Product expansion of $S_a(X)$**: over an algebraically closed field $L$ with $\iota(a) \ne 0$
and $\Delta = g_r \ne 0$, $S_a(X) = \prod_{0 \ne u \in \ker \phi_a} (1 - u X)$. -/
theorem recipTorsionPoly_eq_prod [IsScalarTower F F[X] L] [IsAlgClosed L] {r : ℕ} (hr : 1 ≤ r)
    (g : Fin r → L) (hΔ : g ⟨r - 1, by omega⟩ ≠ 0) {a : F[X]} (haL : algebraMap F[X] L a ≠ 0)
    [Fintype (drinfeldTorsion F g a)] [DecidableEq (drinfeldTorsion F g a)] :
    recipTorsionPoly F g a =
      ∏ u ∈ (Finset.univ : Finset (drinfeldTorsion F g a)).erase 0, (1 - C (u : L) * X) := by
  have ha : a ≠ 0 := fun h0 ↦ haL (by rw [h0, map_zero])
  have hlc_ne : (drinfeldPoly F g a).leadingCoeff ≠ 0 :=
    leadingCoeff_drinfeldPoly_ne_zero hr g hΔ ha
  have _ : Module.Finite F (drinfeldTorsion F g a) :=
    Module.Finite.of_finite (R := F) (M := drinfeldTorsion F g a)
  have hfac := drinfeldPoly_eq_leadingCoeff_mul_subspacePolynomial hr g hΔ haL
  have hrev_fac : (drinfeldPoly F g a).reverse =
      C (drinfeldPoly F g a).leadingCoeff * (drinfeldTorsion F g a).subspacePolynomial.reverse := by
    conv_lhs => rw [hfac]
    rw [reverse_mul_of_domain, reverse_C]
  rw [recipTorsionPoly_def, hrev_fac, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hlc_ne, C_1, one_mul,
    Submodule.subspacePolynomial_eq_prod]
  have hprod_rev : ∀ s : Finset (drinfeldTorsion F g a),
      (∏ u ∈ s, (X - C (u : L))).reverse = ∏ u ∈ s, (X - C (u : L)).reverse := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.prod_empty, ← C_1, reverse_C, C_1]
    | insert x s hx ih =>
      rw [Finset.prod_insert hx, reverse_mul_of_domain, ih, Finset.prod_insert hx]
  rw [hprod_rev,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : drinfeldTorsion F g a))]
  have h0 : (X - C ((0 : drinfeldTorsion F g a) : L)).reverse = 1 := by
    rw [reverse_X_sub_C, Submodule.coe_zero, map_zero, zero_mul, sub_zero]
  rw [h0, one_mul]
  exact Finset.prod_congr rfl fun u _ ↦ reverse_X_sub_C (u : L)

/-- **Support sparsity of $S_a(X)$**: every nonzero coefficient $[X^k] S_a(X)$ has degree
$k = q^{r \deg a} - q^j$ for some $0 \le j \le r \deg a$. -/
theorem recipTorsionPoly_support_spec {r : ℕ} (hr : 1 ≤ r) (g : Fin r → L)
    (hΔ : g ⟨r - 1, by omega⟩ ≠ 0) {a : F[X]} (ha : a ≠ 0) {k : ℕ}
    (hk : (recipTorsionPoly F g a).coeff k ≠ 0) :
    ∃ j ≤ r * a.natDegree, k = Nat.card F ^ (r * a.natDegree) - Nat.card F ^ j := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hdeg : (drinfeldPoly F g a).natDegree = Nat.card F ^ (r * a.natDegree) :=
    natDegree_drinfeldPoly hr g hΔ ha
  rw [recipTorsionPoly_def, coeff_C_mul, coeff_reverse, hdeg] at hk
  have hcoeff_ne : (drinfeldPoly F g a).coeff (revAt (Nat.card F ^ (r * a.natDegree)) k) ≠ 0 :=
    right_ne_zero_of_mul hk
  have hk_le : k ≤ Nat.card F ^ (r * a.natDegree) := by
    by_contra hgt; push Not at hgt
    rw [revAt_eq_self_of_lt hgt] at hcoeff_ne
    exact hcoeff_ne (coeff_eq_zero_of_natDegree_lt (by omega))
  rw [revAt_le hk_le] at hcoeff_ne
  obtain ⟨j, hj⟩ := isQLinearized_drinfeldPoly g a _ hcoeff_ne
  exact ⟨j, (Nat.pow_le_pow_iff_right hq).mp (by omega), by omega⟩

/-- **Coefficient degree congruences for $S_a(X)$**: every nonzero coefficient $[X^k] S_a(X)$
satisfies $(q - 1) \mid k$ and either $q \mid k$ or $q \mid (k + 1)$. -/
theorem recipTorsionPoly_coeff_cong {r : ℕ} (hr : 1 ≤ r) (g : Fin r → L)
    (hΔ : g ⟨r - 1, by omega⟩ ≠ 0) {a : F[X]} (ha : a ≠ 0) {k : ℕ}
    (hk : (recipTorsionPoly F g a).coeff k ≠ 0) :
    (Nat.card F - 1) ∣ k ∧ (Nat.card F ∣ k ∨ Nat.card F ∣ (k + 1)) := by
  obtain ⟨j, hj_le, rfl⟩ := recipTorsionPoly_support_spec hr g hΔ ha hk
  set q := Nat.card F
  set N := r * a.natDegree
  have hq_pos : 0 < q := zero_lt_one.trans Finite.one_lt_card
  refine ⟨?_, ?_⟩
  · have hsplit : q ^ N - q ^ j = q ^ j * (q ^ (N - j) - 1) := by
      rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hj_le]
    rw [hsplit]
    exact dvd_mul_of_dvd_right (Nat.sub_one_dvd_pow_sub_one q (N - j)) _
  · cases j with
    | zero =>
      rw [pow_zero]
      cases N with
      | zero => left; simp
      | succ m =>
        right
        rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ hq_pos), pow_succ']
        exact dvd_mul_right q _
    | succ j' =>
      left
      exact Nat.dvd_sub (dvd_pow_self q (by omega)) (dvd_pow_self q (Nat.succ_ne_zero j'))

end TorsionAndRecip

/-! ### 4. Triangular Relations Between $(g_k)$, $(\alpha_k)$, and $(E_{q^k - 1})$ -/

section TriangularRelations

/-- Algebraic recursion relating basic Drinfeld coefficient forms `g : ℕ → R` ($g_1, \dots, g_r$)
and special Eisenstein series `E : ℕ → R` ($E_k$ standing for $E_{q^k - 1}$, with $E_0 = -1$):
$g_k = (T^{q^k} - T) E_k + \sum_{1 \le j < k} E_{k - j} g_j^{q^{k - j}}$ ($1 \le k \le r$). -/
def IsDrinfeldCoeffRel (F : Type*) [Field F] {R : Type*} [CommRing R] [Algebra F[X] R]
    (r : ℕ) (g E : ℕ → R) : Prop :=
  E 0 = -1 ∧ ∀ k, 1 ≤ k → k ≤ r →
    g k = (algebraMap F[X] R X ^ (Nat.card F ^ k) - algebraMap F[X] R X) * E k +
      ∑ j ∈ Finset.Ico 1 k, E (k - j) * g j ^ (Nat.card F ^ (k - j))

theorem isDrinfeldCoeffRel_def {F R : Type*} [Field F] [CommRing R] [Algebra F[X] R]
    (r : ℕ) (g E : ℕ → R) :
    IsDrinfeldCoeffRel F r g E =
      (E 0 = -1 ∧ ∀ k, 1 ≤ k → k ≤ r →
        g k = (algebraMap F[X] R X ^ (Nat.card F ^ k) - algebraMap F[X] R X) * E k +
          ∑ j ∈ Finset.Ico 1 k, E (k - j) * g j ^ (Nat.card F ^ (k - j))) := rfl

@[simp, grind =] theorem isDrinfeldCoeffRel_iff {F R : Type*} [Field F] [CommRing R]
    [Algebra F[X] R] (r : ℕ) (g E : ℕ → R) :
    IsDrinfeldCoeffRel F r g E ↔
      (E 0 = -1 ∧ ∀ k, 1 ≤ k → k ≤ r →
        g k = (algebraMap F[X] R X ^ (Nat.card F ^ k) - algebraMap F[X] R X) * E k +
          ∑ j ∈ Finset.Ico 1 k, E (k - j) * g j ^ (Nat.card F ^ (k - j))) := Iff.rfl

/-- Algebraic recursion relating para-Eisenstein coefficients `α : ℕ → R` ($\alpha_0 = 1$) and
special Eisenstein series `E : ℕ → R` ($E_0 = -1$):
$\sum_{i = 0}^{k} \alpha_i E_{k - i}^{q^i} = 0$ ($1 \le k \le r$). -/
def IsExpEisensteinRel (F : Type*) {R : Type*} [CommRing R]
    (r : ℕ) (α E : ℕ → R) : Prop :=
  α 0 = 1 ∧ E 0 = -1 ∧ ∀ k, 1 ≤ k → k ≤ r →
    ∑ i ∈ Finset.range (k + 1), α i * E (k - i) ^ (Nat.card F ^ i) = 0

theorem isExpEisensteinRel_def {F R : Type*} [CommRing R]
    (r : ℕ) (α E : ℕ → R) :
    IsExpEisensteinRel F r α E =
      (α 0 = 1 ∧ E 0 = -1 ∧ ∀ k, 1 ≤ k → k ≤ r →
        ∑ i ∈ Finset.range (k + 1), α i * E (k - i) ^ (Nat.card F ^ i) = 0) := rfl

@[simp, grind =] theorem isExpEisensteinRel_iff {F R : Type*} [CommRing R]
    (r : ℕ) (α E : ℕ → R) :
    IsExpEisensteinRel F r α E ↔
      (α 0 = 1 ∧ E 0 = -1 ∧ ∀ k, 1 ≤ k → k ≤ r →
        ∑ i ∈ Finset.range (k + 1), α i * E (k - i) ^ (Nat.card F ^ i) = 0) := Iff.rfl

/-- From `IsExpEisensteinRel`, $\alpha_k = E_k + \sum_{i = 1}^{k - 1} \alpha_i E_{k - i}^{q^i}$
over any commutative $F$-algebra $R$. -/
theorem expCoeff_eq_eisenstein_add_sum {F R : Type*} [Field F] [Finite F] [CommRing R]
    [Algebra F R] {r : ℕ} {α E : ℕ → R} (hrel : IsExpEisensteinRel F r α E) {k : ℕ}
    (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    α k = E k + ∑ i ∈ Finset.Ico 1 k, α i * E (k - i) ^ (Nat.card F ^ i) := by
  have hneg1_pow : ∀ m : ℕ, (-1 : R) ^ (Nat.card F ^ m) = -1 := fun m ↦ by
    let _ := Fintype.ofFinite F
    have hF : (-1 : F) ^ (Nat.card F ^ m) = -1 := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, pow_mul, ih, Nat.card_eq_fintype_card, FiniteField.pow_card]
    simpa only [map_pow, map_neg, map_one] using congrArg (algebraMap F R) hF
  have hsum := hrel.2.2 k hk1 hkr
  rw [Finset.sum_range_succ, Nat.sub_self, hrel.2.1, hneg1_pow k, mul_neg, mul_one] at hsum
  have hrange : Finset.range k = insert 0 (Finset.Ico 1 k) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp), hrel.1, one_mul, Nat.sub_zero, pow_zero, pow_one] at hsum
  linear_combination -hsum

/-- Over any commutative $K$-algebra $R$ (with $F[X] \to K \to R$) where $T^{q^k} - T$ is a unit
for $1 \le k \le r$, `IsDrinfeldCoeffRel` implies $K[g_1, \dots, g_r] = K[E_1, \dots, E_r]$. -/
theorem adjoin_basicCoeff_eq_eisenstein {F K R : Type*} [Field F] [CommRing K]
    [CommRing R] [Algebra F[X] K] [Algebra F[X] R] [Algebra K R] [IsScalarTower F[X] K R]
    {r : ℕ} {g E : ℕ → R} (hrel : IsDrinfeldCoeffRel F r g E)
    (hunit : ∀ k, 1 ≤ k → k ≤ r →
      IsUnit (algebraMap F[X] K X ^ (Nat.card F ^ k) - algebraMap F[X] K X)) :
    Algebra.adjoin K (g '' Set.Icc 1 r) = Algebra.adjoin K (E '' Set.Icc 1 r) := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨k, ⟨hk1, hkr⟩, rfl⟩
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rw [hrel.2 k hk1 hkr]
      have hT : algebraMap F[X] R X ^ (Nat.card F ^ k) - algebraMap F[X] R X ∈
          Algebra.adjoin K (E '' Set.Icc 1 r) := by
        rw [IsScalarTower.algebraMap_apply F[X] K R, ← map_pow, ← map_sub]
        exact Subalgebra.algebraMap_mem _ _
      refine Subalgebra.add_mem _ (Subalgebra.mul_mem _ hT
        (Algebra.subset_adjoin ⟨k, ⟨hk1, hkr⟩, rfl⟩)) (Subalgebra.sum_mem _ fun j hj ↦ ?_)
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjk : j < k := (Finset.mem_Ico.mp hj).2
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨k - j, ⟨by omega, by omega⟩, rfl⟩)
        (Subalgebra.pow_mem _ (ih j hjk hj1 (hjk.le.trans hkr)) _)
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨k, ⟨hk1, hkr⟩, rfl⟩
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      obtain ⟨u, hu⟩ := hunit k hk1 hkr
      have hEq : E k = algebraMap K R (u⁻¹ : Kˣ) *
          (g k - ∑ j ∈ Finset.Ico 1 k, E (k - j) * g j ^ (Nat.card F ^ (k - j))) := by
        have hdiff : (algebraMap F[X] R X ^ (Nat.card F ^ k) - algebraMap F[X] R X) * E k =
            g k - ∑ j ∈ Finset.Ico 1 k, E (k - j) * g j ^ (Nat.card F ^ (k - j)) := by
          linear_combination -(hrel.2 k hk1 hkr)
        have huR : algebraMap K R (u : K) =
            algebraMap F[X] R X ^ (Nat.card F ^ k) - algebraMap F[X] R X := by
          rw [hu, map_sub, map_pow, ← IsScalarTower.algebraMap_apply F[X] K R]
        rw [← hdiff, ← huR, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
      rw [hEq]
      refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.sub_mem _
        (Algebra.subset_adjoin ⟨k, ⟨hk1, hkr⟩, rfl⟩) (Subalgebra.sum_mem _ fun j hj ↦ ?_))
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjk : j < k := (Finset.mem_Ico.mp hj).2
      exact Subalgebra.mul_mem _ (ih (k - j) (by omega) (by omega) (by omega))
        (Subalgebra.pow_mem _
          (Algebra.subset_adjoin (Set.mem_image_of_mem g (Set.mem_Icc.mpr ⟨hj1, hjk.le.trans hkr⟩)))
          _)

/-- Over any commutative $K$-algebra $R$ (that is also an $F$-algebra), `IsExpEisensteinRel`
implies $K[\alpha_1, \dots, \alpha_r] = K[E_1, \dots, E_r]$. -/
theorem adjoin_expCoeff_eq_eisenstein {F K R : Type*} [Field F] [Finite F] [CommRing K]
    [CommRing R] [Algebra F R] [Algebra K R] {r : ℕ} {α E : ℕ → R}
    (hrel : IsExpEisensteinRel F r α E) :
    Algebra.adjoin K (α '' Set.Icc 1 r) = Algebra.adjoin K (E '' Set.Icc 1 r) := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨k, ⟨hk1, hkr⟩, rfl⟩
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rw [expCoeff_eq_eisenstein_add_sum hrel hk1 hkr]
      refine Subalgebra.add_mem _ (Algebra.subset_adjoin (Set.mem_image_of_mem E ⟨hk1, hkr⟩))
        (Subalgebra.sum_mem _ fun i hi ↦ ?_)
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have hik : i < k := (Finset.mem_Ico.mp hi).2
      exact Subalgebra.mul_mem _ (ih i hik hi1 (hik.le.trans hkr))
        (Subalgebra.pow_mem _
          (Algebra.subset_adjoin (Set.mem_image_of_mem E (Set.mem_Icc.mpr ⟨by omega, by omega⟩))) _)
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨k, ⟨hk1, hkr⟩, rfl⟩
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hEk : E k = α k - ∑ i ∈ Finset.Ico 1 k, α i * E (k - i) ^ (Nat.card F ^ i) := by
        linear_combination -(expCoeff_eq_eisenstein_add_sum hrel hk1 hkr)
      rw [hEk]
      refine Subalgebra.sub_mem _ (Algebra.subset_adjoin (Set.mem_image_of_mem α ⟨hk1, hkr⟩))
        (Subalgebra.sum_mem _ fun i hi ↦ ?_)
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have hik : i < k := (Finset.mem_Ico.mp hi).2
      exact Subalgebra.mul_mem _
        (Algebra.subset_adjoin (Set.mem_image_of_mem α ⟨hi1, hik.le.trans hkr⟩))
        (Subalgebra.pow_mem _ (ih (k - i) (by omega) (by omega) (by omega)) _)

/-- Combining both triangular recursions yields
$K[g_1, \dots, g_r] = K[\alpha_1, \dots, \alpha_r] = K[E_1, \dots, E_r]$. -/
theorem adjoin_basicCoeff_eq_expCoeff {F K R : Type*} [Field F] [Finite F] [CommRing K]
    [CommRing R] [Algebra F R] [Algebra F[X] K] [Algebra F[X] R] [Algebra K R]
    [IsScalarTower F[X] K R] {r : ℕ} {g α E : ℕ → R}
    (hgE : IsDrinfeldCoeffRel F r g E) (hαE : IsExpEisensteinRel F r α E)
    (hunit : ∀ k, 1 ≤ k → k ≤ r →
      IsUnit (algebraMap F[X] K X ^ (Nat.card F ^ k) - algebraMap F[X] K X)) :
    Algebra.adjoin K (g '' Set.Icc 1 r) = Algebra.adjoin K (α '' Set.Icc 1 r) :=
  (adjoin_basicCoeff_eq_eisenstein hgE hunit).trans (adjoin_expCoeff_eq_eisenstein hαE).symm

end TriangularRelations

/-! ### 5. Universal Polynomiality and Weighted Homogeneity of Drinfeld Coefficients -/

section WeightedHomogeneity

/-- Modular weight function on universal Drinfeld coefficients $g_1, \dots, g_r$:
`i : Fin r` has weight $q^{i+1} - 1$. -/
noncomputable def drinfeldCoeffWeight (F : Type*) (r : ℕ) (i : Fin r) : ℕ :=
  Nat.card F ^ (i.1 + 1) - 1

theorem drinfeldCoeffWeight_def (F : Type*) (r : ℕ) (i : Fin r) :
    drinfeldCoeffWeight F r i = Nat.card F ^ (i.1 + 1) - 1 := rfl

@[simp, grind =] theorem drinfeldCoeffWeight_apply (F : Type*) (r : ℕ) (i : Fin r) :
    drinfeldCoeffWeight F r i = Nat.card F ^ (i.1 + 1) - 1 := rfl

/-- Canonical $F$-algebra structure on $F[X][g_1, \dots, g_r]$ via
`MvPolynomial.C ∘ Polynomial.C`. -/
@[instance_reducible] noncomputable def mvPolyFAlgebra (F : Type*) [CommSemiring F] (r : ℕ) :
    Algebra F (MvPolynomial (Fin r) F[X]) :=
  (MvPolynomial.C.comp Polynomial.C).toAlgebra

/-- The universal rank-$r$ Drinfeld operator polynomial $\Phi_a^{\mathrm{univ}}(X)$ over
$F[T][g_1, \dots, g_r] = \mathrm{MvPolynomial}\,(\mathrm{Fin}\,r)\,F[X]$. -/
noncomputable def universalDrinfeldPoly (F : Type*) [Field F] [Finite F] (r : ℕ) (a : F[X]) :
    (MvPolynomial (Fin r) F[X])[X] :=
  @drinfeldPoly F (MvPolynomial (Fin r) F[X]) _ _ _ (mvPolyFAlgebra F r) _ r MvPolynomial.X a

theorem universalDrinfeldPoly_def (F : Type*) [Field F] [Finite F] (r : ℕ) (a : F[X]) :
    universalDrinfeldPoly F r a =
      @drinfeldPoly F (MvPolynomial (Fin r) F[X]) _ _ _ (mvPolyFAlgebra F r) _ r
        MvPolynomial.X a := rfl

/-- Specialization of `universalDrinfeldPoly F r a` along `aeval g` recovers `drinfeldPoly F g a`.
-/
theorem map_universalDrinfeldPoly (F : Type*) [Field F] [Finite F] {R : Type*} [CommRing R]
    [Algebra F R] [Algebra F[X] R] [IsScalarTower F F[X] R] {r : ℕ} (g : Fin r → R) (a : F[X]) :
    (universalDrinfeldPoly F r a).map (MvPolynomial.aeval g).toRingHom =
      drinfeldPoly F g a := by
  let _ : Algebra F (MvPolynomial (Fin r) F[X]) := mvPolyFAlgebra F r
  have _ : IsScalarTower F F[X] (MvPolynomial (Fin r) F[X]) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have h := map_drinfeldPoly (F := F) (R := MvPolynomial (Fin r) F[X]) (S := R)
    (MvPolynomial.X : Fin r → MvPolynomial (Fin r) F[X]) (MvPolynomial.aeval g) a
  have hcomp : ((MvPolynomial.aeval g : MvPolynomial (Fin r) F[X] →ₐ[F[X]] R) ∘
      MvPolynomial.X) = g := by ext i; simp
  rw [hcomp] at h
  exact h

private lemma coeff_pow_natCard_pow_of_isQLinearized (F : Type*) [Field F] [Finite F]
    {R : Type*} [CommRing R] [Algebra F R] {P : R[X]} (hlin : P.IsQLinearized (Nat.card F))
    (m j : ℕ) :
    (P ^ (Nat.card F ^ m)).coeff (Nat.card F ^ j) =
      if m ≤ j then (P.coeff (Nat.card F ^ (j - m))) ^ (Nat.card F ^ m) else 0 := by
  let _ := Fintype.ofFinite F
  have hq : 1 < Nat.card F := Finite.one_lt_card
  obtain ⟨f, rfl⟩ := (isQLinearized_iff_mem_range_qLinearizedMap hq).mp hlin
  have hfrob : ∀ p : R[X],
      (FiniteField.frobeniusAlgHom F R[X] ^ m) (qLinearizedMap R (Nat.card F) p) =
        qLinearizedMap R (Nat.card F)
          (X ^ m * p.map (FiniteField.frobeniusAlgHom F R ^ m).toRingHom) := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, Polynomial.map_add, mul_add, map_add]
    | monomial k c =>
      rw [qLinearizedMap_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow,
        TauCeti.FiniteField.frobeniusAlgHom_pow_apply F R[X] m (C c),
        TauCeti.FiniteField.frobeniusAlgHom_pow_apply F R[X] m X,
        ← C_pow, ← pow_mul, ← pow_add, Polynomial.map_monomial,
        ← C_mul_X_pow_eq_monomial, ← mul_assoc, mul_comm (X ^ m) (C _), mul_assoc, ← pow_add,
        qLinearizedMap_C_mul_X_pow]
      congr 2
      simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using
        (TauCeti.FiniteField.frobeniusAlgHom_pow_apply F R m c).symm
  have hpow_eq : (qLinearizedMap R (Nat.card F) f) ^ (Nat.card F ^ m) =
      (FiniteField.frobeniusAlgHom F R[X] ^ m) (qLinearizedMap R (Nat.card F) f) :=
    (TauCeti.FiniteField.frobeniusAlgHom_pow_apply F R[X] m _).symm
  rw [hpow_eq, hfrob f, coeff_qLinearizedMap_pow hq, coeff_X_pow_mul']
  split_ifs with hle
  · rw [coeff_map, coeff_qLinearizedMap_pow hq]
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using
      TauCeti.FiniteField.frobeniusAlgHom_pow_apply F R m (f.coeff (j - m))
  · rfl

/-- **Weighted homogeneity of universal Drinfeld operator coefficients**: for every $a \in F[X]$
and every $j \ge 0$, ${}_a\ell_j = [X^{q^j}]\Phi_a^{\mathrm{univ}}(X) \in F[T][g_1, \dots, g_r]$
is weighted-homogeneous of weight $q^j - 1$ with respect to `drinfeldCoeffWeight F r`. -/
theorem isWeightedHomogeneous_coeff_universalDrinfeldPoly (F : Type*) [Field F] [Finite F]
    (r : ℕ) (a : F[X]) (j : ℕ) :
    MvPolynomial.IsWeightedHomogeneous (drinfeldCoeffWeight F r)
      ((universalDrinfeldPoly F r a).coeff (Nat.card F ^ j)) (Nat.card F ^ j - 1) := by
  let _ : Algebra F (MvPolynomial (Fin r) F[X]) := mvPolyFAlgebra F r
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hq_pos : 0 < Nat.card F := zero_lt_one.trans hq
  suffices ∀ a : F[X], ∀ j : ℕ,
      MvPolynomial.IsWeightedHomogeneous (drinfeldCoeffWeight F r)
        ((universalDrinfeldPoly F r a).coeff (Nat.card F ^ j)) (Nat.card F ^ j - 1) from
    this a j
  intro a
  induction a using Polynomial.induction_on' with
  | add p q hp hq' =>
    intro j
    rw [universalDrinfeldPoly_def, drinfeldPoly_add, coeff_add]
    exact (hp j).add (hq' j)
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul]
    have hsmul : ∀ b : F[X],
        (∀ j, MvPolynomial.IsWeightedHomogeneous (drinfeldCoeffWeight F r)
          ((universalDrinfeldPoly F r b).coeff (Nat.card F ^ j)) (Nat.card F ^ j - 1)) →
        ∀ j, MvPolynomial.IsWeightedHomogeneous (drinfeldCoeffWeight F r)
          ((universalDrinfeldPoly F r (c • b)).coeff (Nat.card F ^ j)) (Nat.card F ^ j - 1) := by
      intro b hb j
      rw [universalDrinfeldPoly_def, drinfeldPoly_smul]
      have hcoeff_smul : (c • drinfeldPoly F (MvPolynomial.X : Fin r → MvPolynomial (Fin r) F[X])
          b).coeff (Nat.card F ^ j) =
          MvPolynomial.C (Polynomial.C c) *
            (universalDrinfeldPoly F r b).coeff (Nat.card F ^ j) := by
        rw [← IsScalarTower.algebraMap_smul (MvPolynomial (Fin r) F[X]) c, smul_eq_C_mul,
          coeff_C_mul]
        rfl
      rw [hcoeff_smul]
      exact (hb j).C_mul (Polynomial.C c)
    refine hsmul (X ^ n) ?_
    induction n with
    | zero =>
      intro j
      rw [pow_zero, universalDrinfeldPoly_def, drinfeldPoly_one, coeff_X]
      cases j with
      | zero =>
        simp only [pow_zero, ↓reduceIte, tsub_self]
        exact MvPolynomial.isWeightedHomogeneous_one F[X] (drinfeldCoeffWeight F r)
      | succ j' =>
        have hne : 1 ≠ Nat.card F ^ (j' + 1) := (Nat.one_lt_pow (Nat.succ_ne_zero j') hq).ne
        simp only [hne, ↓reduceIte]
        exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
    | succ k ih =>
      intro j
      set P := universalDrinfeldPoly F r (X ^ k)
      have hstep : universalDrinfeldPoly F r (X ^ (k + 1)) =
          C (MvPolynomial.C (X : F[X])) * P +
            ∑ i : Fin r, C (MvPolynomial.X i) * P ^ (Nat.card F ^ (i.1 + 1)) := by
        rw [universalDrinfeldPoly_def, pow_succ', ← drinfeldPoly_comp, drinfeldPoly_X,
          drinfeldGenPoly_def, add_comp, mul_comp, C_comp, X_comp, sum_comp]
        exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
          rw [mul_comp, C_comp, pow_comp, X_comp]; rfl)
      rw [hstep, coeff_add, coeff_C_mul, finsetSum_coeff]
      refine ((ih j).C_mul X).add (MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i _ ↦ ?_)
      rw [coeff_C_mul]
      have hP_lin : P.IsQLinearized (Nat.card F) :=
        isQLinearized_drinfeldPoly MvPolynomial.X (X ^ k)
      rw [coeff_pow_natCard_pow_of_isQLinearized F hP_lin (i.1 + 1) j]
      split_ifs with hle
      · have hhom_X : MvPolynomial.IsWeightedHomogeneous (drinfeldCoeffWeight F r)
            (MvPolynomial.X i : MvPolynomial (Fin r) F[X]) (Nat.card F ^ (i.1 + 1) - 1) :=
          MvPolynomial.isWeightedHomogeneous_X _ _ i
        have hwt : (Nat.card F ^ (i.1 + 1) - 1) +
            (Nat.card F ^ (i.1 + 1)) * (Nat.card F ^ (j - (i.1 + 1)) - 1) =
            Nat.card F ^ j - 1 := by
          have h1 : 1 ≤ Nat.card F ^ (i.1 + 1) := Nat.one_le_pow _ _ hq_pos
          have h2 : 1 ≤ Nat.card F ^ (j - (i.1 + 1)) := Nat.one_le_pow _ _ hq_pos
          have h3 : 1 ≤ Nat.card F ^ j := Nat.one_le_pow _ _ hq_pos
          have hexp : Nat.card F ^ (i.1 + 1) * Nat.card F ^ (j - (i.1 + 1)) = Nat.card F ^ j := by
            rw [← pow_add, Nat.add_sub_of_le hle]
          zify [h1, h2, h3]
          linarith [show ((Nat.card F ^ (i.1 + 1) : ℕ) : ℤ) *
              ((Nat.card F ^ (j - (i.1 + 1)) : ℕ) : ℤ) = ((Nat.card F ^ j : ℕ) : ℤ) by
            exact_mod_cast hexp]
        rw [← hwt]
        exact hhom_X.mul ((ih (j - (i.1 + 1))).pow (Nat.card F ^ (i.1 + 1)))
      · rw [mul_zero]; exact MvPolynomial.isWeightedHomogeneous_zero _ _ _

/-- Every coefficient of `drinfeldPoly F g a` lies in the $F[X]$-subalgebra generated by
$g_1, \dots, g_r$. -/
theorem coeff_drinfeldPoly_mem_adjoin_range (F : Type*) [Field F] [Finite F] {R : Type*}
    [CommRing R] [Algebra F R] [Algebra F[X] R] [IsScalarTower F F[X] R] {r : ℕ} (g : Fin r → R)
    (a : F[X]) (m : ℕ) : (drinfeldPoly F g a).coeff m ∈ Algebra.adjoin F[X] (Set.range g) := by
  rw [← map_universalDrinfeldPoly F g a, coeff_map]
  change MvPolynomial.aeval g ((universalDrinfeldPoly F r a).coeff m) ∈
    Algebra.adjoin F[X] (Set.range g)
  rw [← MvPolynomial.aeval_range]
  exact ⟨(universalDrinfeldPoly F r a).coeff m, rfl⟩

/-- Every $q^j$-th coefficient ${}_a\ell_j$ of `drinfeldPoly F g a` is the evaluation at `g` of a
universal weighted-homogeneous polynomial over $F[X]$ of weight $q^j - 1$. -/
theorem exists_weightedHomogeneous_coeff_drinfeldPoly (F : Type*) [Field F] [Finite F]
    {R : Type*} [CommRing R] [Algebra F R] [Algebra F[X] R] [IsScalarTower F F[X] R] {r : ℕ}
    (g : Fin r → R) (a : F[X]) (j : ℕ) :
    ∃ P : MvPolynomial (Fin r) F[X],
      MvPolynomial.IsWeightedHomogeneous (drinfeldCoeffWeight F r) P (Nat.card F ^ j - 1) ∧
        MvPolynomial.aeval g P = (drinfeldPoly F g a).coeff (Nat.card F ^ j) :=
  ⟨(universalDrinfeldPoly F r a).coeff (Nat.card F ^ j),
    isWeightedHomogeneous_coeff_universalDrinfeldPoly F r a j, by
      rw [← map_universalDrinfeldPoly F g a, coeff_map]; rfl⟩

end WeightedHomogeneity

/-! ### 6. Non-Vacuity Witnesses ($\mathbb{F}_2$, Rank $2$) -/

section Witnesses

/-- Concrete rank-$2$ Drinfeld coefficients over $\mathbb{F}_2[T]$: $g_1 = T$, $g_2 = 1$. -/
noncomputable def zmodTwoRankTwoCoeffs : Fin 2 → (ZMod 2)[X] := ![X, 1]

theorem zmodTwoRankTwoCoeffs_def : zmodTwoRankTwoCoeffs = ![X, 1] := rfl

theorem zmodTwoRankTwoCoeffs_disc_ne_zero :
    zmodTwoRankTwoCoeffs ⟨1, by decide⟩ ≠ 0 := by simp [zmodTwoRankTwoCoeffs_def]

/-- Non-vacuity witness for degree and top coefficient in rank $2$ over $\mathbb{F}_2[T]$:
for $a = T^2 + T$, $\deg(\phi_a) = 16$ and $\mathrm{lc}(\phi_a) = 1$. -/
theorem witness_drinfeldPoly_zmodTwo_rankTwo :
    (drinfeldPoly (ZMod 2) zmodTwoRankTwoCoeffs (X ^ 2 + X)).natDegree = 16 ∧
      (drinfeldPoly (ZMod 2) zmodTwoRankTwoCoeffs (X ^ 2 + X)).leadingCoeff = 1 := by
  have hlt : (X : (ZMod 2)[X]).degree < (X ^ 2 : (ZMod 2)[X]).degree := by
    rw [degree_X, degree_X_pow]; decide
  have ha_monic : (X ^ 2 + X : (ZMod 2)[X]).Monic := (monic_X_pow 2).add_of_left hlt
  have ha_deg : (X ^ 2 + X : (ZMod 2)[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]
  refine ⟨?_, ?_⟩
  · rw [natDegree_drinfeldPoly (by omega) zmodTwoRankTwoCoeffs zmodTwoRankTwoCoeffs_disc_ne_zero
      ha_monic.ne_zero, ha_deg, Nat.card_zmod 2]
    norm_num
  · rw [leadingCoeff_drinfeldPoly_of_monic (by omega) zmodTwoRankTwoCoeffs
      zmodTwoRankTwoCoeffs_disc_ne_zero ha_monic]
    simp [zmodTwoRankTwoCoeffs_def]

/-- Positive witness for `IsDrinfeldCoeffRel` over $\mathbb{F}_2[T]$ in rank $2$. -/
theorem exists_isDrinfeldCoeffRel_zmodTwo :
    ∃ g E : ℕ → (ZMod 2)[X], IsDrinfeldCoeffRel (ZMod 2) 2 g E := by
  refine ⟨fun _ ↦ 0, fun k ↦ if k = 0 then -1 else 0, by simp, fun k hk1 _ ↦ ?_⟩
  have hk0 : k ≠ 0 := by omega
  simp [hk0]

/-- Negative witness for `IsDrinfeldCoeffRel` over $\mathbb{F}_2[T]$ in rank $2$. -/
theorem exists_not_isDrinfeldCoeffRel_zmodTwo :
    ∃ g E : ℕ → (ZMod 2)[X], ¬ IsDrinfeldCoeffRel (ZMod 2) 2 g E :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, fun h ↦ one_ne_zero (neg_eq_zero.mp h.1.symm)⟩

/-- Positive witness for `IsExpEisensteinRel` over $\mathbb{F}_2[T]$ in rank $2$. -/
theorem exists_isExpEisensteinRel_zmodTwo :
    ∃ α E : ℕ → (ZMod 2)[X], IsExpEisensteinRel (ZMod 2) 2 α E := by
  refine ⟨fun k ↦ if k = 0 then 1 else 0, fun k ↦ if k = 0 then -1 else 0,
    by simp, by simp, fun k hk1 _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_⟩
  by_cases hi : i = 0
  · subst hi
    have hk0 : k ≠ 0 := by omega
    simp [hk0]
  · simp [hi]

/-- Negative witness for `IsExpEisensteinRel` over $\mathbb{F}_2[T]$ in rank $2$. -/
theorem exists_not_isExpEisensteinRel_zmodTwo :
    ∃ α E : ℕ → (ZMod 2)[X], ¬ IsExpEisensteinRel (ZMod 2) 2 α E :=
  ⟨fun _ ↦ 0, fun _ ↦ -1, fun h ↦ zero_ne_one h.1⟩

end Witnesses

end DrinfeldModular
