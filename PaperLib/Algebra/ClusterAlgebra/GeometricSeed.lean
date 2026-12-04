module

public import PaperLib.Algebra.ClusterAlgebra.WideMatrix
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# Geometric-Type Cluster Seeds, Subalgebras, and Universal Evaluation

This module develops geometric-type cluster seeds with frozen variables over wide extended exchange
matrices `B : Matrix K (K ⊕ M) ℤ`, their ground, seed Laurent, cluster, and upper cluster
subalgebras, the universal Laurent-ring evaluation isomorphism under algebraic independence, and
universal geometric seeds in rational function fields:

1. **Geometric-type cluster seeds and seed mutation**: `ClusterAlgebra.GeometricSeed`,
   `ClusterAlgebra.frozenLaurentSubring`, directional mutable and frozen monomials,
   `ClusterAlgebra.GeometricSeed.exchangePoly`, `ClusterAlgebra.GeometricSeed.mutate`,
   `ClusterAlgebra.GeometricSeed.mutateWord`, involutivity, zero-coupling commutativity, and ring
   homomorphism pushforward `ClusterAlgebra.GeometricSeed.map`.
2. **Cluster and upper cluster subalgebras and Laurent evaluation**:
   `ClusterAlgebra.GeometricSeed.groundSubalgebra`,
   `ClusterAlgebra.GeometricSeed.laurentSubalgebra`,
   `ClusterAlgebra.GeometricSeed.clusterVariables`, `ClusterAlgebra.GeometricSeed.clusterAlgebra`,
   `ClusterAlgebra.GeometricSeed.upperClusterAlgebra`, and
   `ClusterAlgebra.GeometricSeed.laurentEval` inducing
   `ClusterAlgebra.GeometricSeed.laurentAlgEquiv` for algebraically independent seeds.
3. **Universal geometric seeds and specialization**: `ClusterAlgebra.universalGeometricSeed`,
   `ClusterAlgebra.universalExchangeMvPoly`, preservation of algebraic independence under
   zero-diagonal and skew-symmetrizable word mutation, word reversal inversion, and canonical
   specialization `ClusterAlgebra.GeometricSeed.liftFromUniversal`.

## Main declarations

- `ClusterAlgebra.GeometricSeed`, `ClusterAlgebra.frozenLaurentSubring`,
  `ClusterAlgebra.GeometricSeed.exchangePoly`, `ClusterAlgebra.GeometricSeed.map`,
  `ClusterAlgebra.GeometricSeed.mutate`, `ClusterAlgebra.GeometricSeed.mutateWord`,
  `ClusterAlgebra.GeometricSeed.mutate_mutate`, `ClusterAlgebra.GeometricSeed.mutate_comm`
- `ClusterAlgebra.GeometricSeed.groundSubalgebra`, `ClusterAlgebra.GeometricSeed.laurentSubalgebra`,
  `ClusterAlgebra.GeometricSeed.clusterVariables`, `ClusterAlgebra.GeometricSeed.clusterAlgebra`,
  `ClusterAlgebra.GeometricSeed.upperClusterAlgebra`, `ClusterAlgebra.GeometricSeed.laurentEval`,
  `ClusterAlgebra.GeometricSeed.laurentAlgEquiv`
- `ClusterAlgebra.universalGeometricSeed`, `ClusterAlgebra.universalExchangeMvPoly`,
  `ClusterAlgebra.algebraicIndependent_universalGeometricSeed`,
  `ClusterAlgebra.GeometricSeed.algebraicIndependent_mutate`,
  `ClusterAlgebra.GeometricSeed.algebraicIndependent_mutateWord`,
  `ClusterAlgebra.GeometricSeed.mutateWord_reverse_of_algebraicIndependent`,
  `ClusterAlgebra.GeometricSeed.liftFromUniversal`,
  `ClusterAlgebra.GeometricSeed.map_liftFromUniversal_mutateWord`
-/

@[expose] public section

open TauCeti

namespace ClusterAlgebra

/-- A *geometric-type cluster seed* on mutable index type `K` and frozen index type `M` with values
in `F`, consisting of mutable cluster variables `x : K → F`, frozen (coefficient) variables
`f : M → F`, and a wide extended exchange matrix `B : Matrix K (K ⊕ M) ℤ`. -/
@[ext]
structure GeometricSeed (K M F : Type*) where
  /-- The tuple of mutable cluster variables indexed by `K`. -/
  x : K → F
  /-- The tuple of frozen variables indexed by `M`. -/
  f : M → F
  /-- The wide extended integer exchange matrix indexed by `K × (K ⊕ M)`. -/
  B : Matrix K (K ⊕ M) ℤ

/-- The frozen Laurent $R$-subalgebra $R[f_m^{\pm 1} : m \in M]$ generated in `F` by `f : M → F`
and its coordinatewise inverses. -/
def frozenLaurentSubring (R : Type*) [CommSemiring R] {M F : Type*} [DivisionSemiring F]
    [Algebra R F] (f : M → F) : Subalgebra R F :=
  seedLaurentSubalgebra R f

theorem frozenLaurentSubring_def (R : Type*) [CommSemiring R] {M F : Type*} [DivisionSemiring F]
    [Algebra R F] (f : M → F) :
    frozenLaurentSubring R f = seedLaurentSubalgebra R f := rfl

namespace GeometricSeed

section Monomials

variable {K M F : Type*}

/-- Positive mutable cluster monomial $\prod_{i \in K} x_i^{(B_{k, \mathrm{inl}(i)})^+}$ of `s` in
direction `k`. -/
def clusterPosMonomial [Fintype K] [CommSemiring F] (s : GeometricSeed K M F) (k : K) : F :=
  ∏ i : K, s.x i ^ (s.B k (Sum.inl i))⁺.natAbs

theorem clusterPosMonomial_def [Fintype K] [CommSemiring F] (s : GeometricSeed K M F) (k : K) :
    s.clusterPosMonomial k = ∏ i : K, s.x i ^ (s.B k (Sum.inl i))⁺.natAbs := rfl

/-- Negative mutable cluster monomial $\prod_{i \in K} x_i^{(B_{k, \mathrm{inl}(i)})^-}$ of `s` in
direction `k`. -/
def clusterNegMonomial [Fintype K] [CommSemiring F] (s : GeometricSeed K M F) (k : K) : F :=
  ∏ i : K, s.x i ^ (s.B k (Sum.inl i))⁻.natAbs

theorem clusterNegMonomial_def [Fintype K] [CommSemiring F] (s : GeometricSeed K M F) (k : K) :
    s.clusterNegMonomial k = ∏ i : K, s.x i ^ (s.B k (Sum.inl i))⁻.natAbs := rfl

/-- Positive frozen monomial $\prod_{m \in M} f_m^{(B_{k, \mathrm{inr}(m)})^+}$ of `s` in
direction `k`. -/
def stablePosMonomial [Fintype M] [CommSemiring F] (s : GeometricSeed K M F) (k : K) : F :=
  ∏ m : M, s.f m ^ (s.B k (Sum.inr m))⁺.natAbs

theorem stablePosMonomial_def [Fintype M] [CommSemiring F] (s : GeometricSeed K M F) (k : K) :
    s.stablePosMonomial k = ∏ m : M, s.f m ^ (s.B k (Sum.inr m))⁺.natAbs := rfl

/-- Negative frozen monomial $\prod_{m \in M} f_m^{(B_{k, \mathrm{inr}(m)})^-}$ of `s` in
direction `k`. -/
def stableNegMonomial [Fintype M] [CommSemiring F] (s : GeometricSeed K M F) (k : K) : F :=
  ∏ m : M, s.f m ^ (s.B k (Sum.inr m))⁻.natAbs

theorem stableNegMonomial_def [Fintype M] [CommSemiring F] (s : GeometricSeed K M F) (k : K) :
    s.stableNegMonomial k = ∏ m : M, s.f m ^ (s.B k (Sum.inr m))⁻.natAbs := rfl

/-- Geometric exchange binomial
$\prod_{i \in K} x_i^{(B_{k, \mathrm{inl}(i)})^+} \prod_{m \in M} f_m^{(B_{k, \mathrm{inr}(m)})^+}
+ \prod_{i \in K} x_i^{(B_{k, \mathrm{inl}(i)})^-}
  \prod_{m \in M} f_m^{(B_{k, \mathrm{inr}(m)})^-}$ of `s` in direction `k`. -/
def exchangePoly [Fintype K] [Fintype M] [CommSemiring F] (s : GeometricSeed K M F) (k : K) : F :=
  s.clusterPosMonomial k * s.stablePosMonomial k +
    s.clusterNegMonomial k * s.stableNegMonomial k

theorem exchangePoly_def [Fintype K] [Fintype M] [CommSemiring F] (s : GeometricSeed K M F)
    (k : K) :
    s.exchangePoly k =
      s.clusterPosMonomial k * s.stablePosMonomial k +
        s.clusterNegMonomial k * s.stableNegMonomial k := rfl

/-- Push a `GeometricSeed` forward along a ring homomorphism `φ : F →+* F'`. -/
def map {F' : Type*} [CommSemiring F] [CommSemiring F'] (φ : F →+* F')
    (s : GeometricSeed K M F) : GeometricSeed K M F' where
  x := φ ∘ s.x
  f := φ ∘ s.f
  B := s.B

theorem map_def {F' : Type*} [CommSemiring F] [CommSemiring F'] (φ : F →+* F')
    (s : GeometricSeed K M F) : s.map φ = ⟨φ ∘ s.x, φ ∘ s.f, s.B⟩ := rfl

@[simp, grind =] theorem map_x {F' : Type*} [CommSemiring F] [CommSemiring F'] (φ : F →+* F')
    (s : GeometricSeed K M F) : (s.map φ).x = φ ∘ s.x := rfl

@[simp, grind =] theorem map_f {F' : Type*} [CommSemiring F] [CommSemiring F'] (φ : F →+* F')
    (s : GeometricSeed K M F) : (s.map φ).f = φ ∘ s.f := rfl

@[simp, grind =] theorem map_B {F' : Type*} [CommSemiring F] [CommSemiring F'] (φ : F →+* F')
    (s : GeometricSeed K M F) : (s.map φ).B = s.B := rfl

/-- Ring homomorphisms preserve `GeometricSeed.exchangePoly`. -/
@[simp, grind =] theorem map_exchangePoly {F' : Type*} [Fintype K] [Fintype M] [CommSemiring F]
    [CommSemiring F'] (φ : F →+* F') (s : GeometricSeed K M F) (k : K) :
    φ (s.exchangePoly k) = (s.map φ).exchangePoly k := by
  simp [exchangePoly_def, clusterPosMonomial_def, clusterNegMonomial_def, stablePosMonomial_def,
    stableNegMonomial_def, map_prod]

end Monomials

private lemma wideMatrixMutation_row_eq_of_col_zero {K M : Type*} [DecidableEq K]
    (B : Matrix K (K ⊕ M) ℤ) {k r : K} (hr : r ≠ k) (h0 : B r (Sum.inl k) = 0) (c : K ⊕ M) :
    wideMatrixMutation B k r c = B r c := by
  by_cases hc : c = Sum.inl k
  · subst hc; simp [h0]
  · simp [wideMatrixMutation_apply_of_ne B hr hc, h0]

section Mutation

variable {K M F F' : Type*} [Fintype K] [Fintype M] [DecidableEq K] [Field F]

/-- Mutate a geometric seed `s` in mutable direction `k : K`, replacing `s.x k` by
`(s.x k)⁻¹ * s.exchangePoly k`, keeping `s.f` unchanged, and mutating `s.B` via
`wideMatrixMutation s.B k`. -/
def mutate (s : GeometricSeed K M F) (k : K) : GeometricSeed K M F where
  x := Function.update s.x k ((s.x k)⁻¹ * s.exchangePoly k)
  f := s.f
  B := wideMatrixMutation s.B k

theorem mutate_def (s : GeometricSeed K M F) (k : K) :
    s.mutate k =
      ⟨Function.update s.x k ((s.x k)⁻¹ * s.exchangePoly k), s.f, wideMatrixMutation s.B k⟩ := rfl

@[simp, grind =] theorem mutate_x (s : GeometricSeed K M F) (k : K) :
    (s.mutate k).x = Function.update s.x k ((s.x k)⁻¹ * s.exchangePoly k) := rfl

@[simp, grind =] theorem mutate_f (s : GeometricSeed K M F) (k : K) : (s.mutate k).f = s.f := rfl

@[simp, grind =] theorem mutate_B (s : GeometricSeed K M F) (k : K) :
    (s.mutate k).B = wideMatrixMutation s.B k := rfl

theorem mutate_x_same (s : GeometricSeed K M F) (k : K) :
    (s.mutate k).x k = (s.x k)⁻¹ * s.exchangePoly k := by simp [mutate_x]

theorem mutate_x_of_ne (s : GeometricSeed K M F) {k i : K} (h : i ≠ k) :
    (s.mutate k).x i = s.x i := by simp [mutate_x, h]

/-- Geometric exchange relation: when `s.x k ≠ 0`,
`s.x k * (s.mutate k).x k = s.exchangePoly k`. -/
theorem mul_mutate_x_same {s : GeometricSeed K M F} {k : K} (hx : s.x k ≠ 0) :
    s.x k * (s.mutate k).x k = s.exchangePoly k := by
  rw [mutate_x_same, mul_inv_cancel_left₀ hx]

/-- When `s.B k (Sum.inl k) = 0`, mutating `s` in direction `k` leaves `exchangePoly` in direction
`k` unchanged. -/
theorem exchangePoly_mutate_same {s : GeometricSeed K M F} {k : K}
    (hB : s.B k (Sum.inl k) = 0) :
    (s.mutate k).exchangePoly k = s.exchangePoly k := by
  have hcp : (s.mutate k).clusterPosMonomial k = s.clusterNegMonomial k := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hik : i = k
    · subst hik; simp [hB]
    · simp [hik]
  have hcn : (s.mutate k).clusterNegMonomial k = s.clusterPosMonomial k := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hik : i = k
    · subst hik; simp [hB]
    · simp [hik]
  rw [exchangePoly_def, hcp, hcn,
    show (s.mutate k).stablePosMonomial k = s.stableNegMonomial k by
      simp [stablePosMonomial_def, stableNegMonomial_def],
    show (s.mutate k).stableNegMonomial k = s.stablePosMonomial k by
      simp [stablePosMonomial_def, stableNegMonomial_def],
    add_comm, ← exchangePoly_def]

/-- Involutivity of geometric seed mutation: when `s.B k (Sum.inl k) = 0`, `s.x k ≠ 0`, and
`s.exchangePoly k ≠ 0`, mutating twice in direction `k` recovers `s`. -/
theorem mutate_mutate {s : GeometricSeed K M F} {k : K} (hB : s.B k (Sum.inl k) = 0)
    (hx : s.x k ≠ 0) (hE : s.exchangePoly k ≠ 0) :
    (s.mutate k).mutate k = s := by
  refine GeometricSeed.ext ?_ rfl (wideMatrixMutation_wideMatrixMutation s.B k)
  ext i
  by_cases hik : i = k
  · subst hik
    simp only [mutate_x, Function.update_self, exchangePoly_mutate_same hB]
    have hx' : (s.x i)⁻¹ * s.exchangePoly i ≠ 0 := mul_ne_zero (inv_ne_zero hx) hE
    rw [inv_mul_eq_iff_eq_mul₀ hx', mul_right_comm, inv_mul_cancel₀ hx, one_mul]
  · simp [hik]

private lemma exchangePoly_mutate_of_col_zero (s : GeometricSeed K M F) {i j : K}
    (hji_ne : j ≠ i) (hji : s.B j (Sum.inl i) = 0) :
    (s.mutate i).exchangePoly j = s.exchangePoly j := by
  have hrow := wideMatrixMutation_row_eq_of_col_zero s.B hji_ne hji
  have hcp : (s.mutate i).clusterPosMonomial j = s.clusterPosMonomial j := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    by_cases hri : r = i
    · subst hri; simp [hji]
    · simp [hri, hrow]
  have hcn : (s.mutate i).clusterNegMonomial j = s.clusterNegMonomial j := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    by_cases hri : r = i
    · subst hri; simp [hji]
    · simp [hri, hrow]
  simp [exchangePoly_def, hcp, hcn, stablePosMonomial_def, stableNegMonomial_def, hrow]

/-- Mutations of a geometric seed in directions `i` and `j` commute whenever
`s.B i (Sum.inl j) = 0` and `s.B j (Sum.inl i) = 0`. -/
theorem mutate_comm (s : GeometricSeed K M F) {i j : K}
    (hij : s.B i (Sum.inl j) = 0) (hji : s.B j (Sum.inl i) = 0) :
    (s.mutate i).mutate j = (s.mutate j).mutate i := by
  by_cases heq : i = j
  · subst heq; rfl
  have hji_ne : j ≠ i := Ne.symm heq
  have hex_j := exchangePoly_mutate_of_col_zero s hji_ne hji
  have hex_i := exchangePoly_mutate_of_col_zero s heq hij
  refine GeometricSeed.ext ?_ rfl (wideMatrixMutation_comm s.B hij hji)
  ext r
  by_cases hri : r = i
  · subst hri; simp [heq, hji_ne, hex_i]
  by_cases hrj : r = j
  · subst hrj; simp [hji_ne, hex_j]
  simp [hri, hrj]

/-- Iterated left-to-right geometric seed mutation along a finite word `w : List K`. -/
def mutateWord (s : GeometricSeed K M F) (w : List K) : GeometricSeed K M F :=
  w.foldl GeometricSeed.mutate s

theorem mutateWord_def (s : GeometricSeed K M F) (w : List K) :
    s.mutateWord w = w.foldl GeometricSeed.mutate s := rfl

@[simp, grind =] theorem mutateWord_nil (s : GeometricSeed K M F) : s.mutateWord [] = s := rfl

@[simp, grind =] theorem mutateWord_cons (s : GeometricSeed K M F) (k : K) (w : List K) :
    s.mutateWord (k :: w) = (s.mutate k).mutateWord w := rfl

@[grind =] theorem mutateWord_singleton (s : GeometricSeed K M F) (k : K) :
    s.mutateWord [k] = s.mutate k := rfl

@[simp, grind =] theorem mutateWord_append (s : GeometricSeed K M F) (w₁ w₂ : List K) :
    s.mutateWord (w₁ ++ w₂) = (s.mutateWord w₁).mutateWord w₂ :=
  List.foldl_append

@[simp, grind =] theorem mutateWord_f (s : GeometricSeed K M F) (w : List K) :
    (s.mutateWord w).f = s.f := by
  induction w generalizing s with
  | nil => rfl
  | cons k w ih => simpa using ih (s.mutate k)

@[simp, grind =] theorem mutateWord_B (s : GeometricSeed K M F) (w : List K) :
    (s.mutateWord w).B = wideMatrixMutationWord s.B w := by
  induction w generalizing s with
  | nil => rfl
  | cons k w ih => simpa using ih (s.mutate k)

/-- Field homomorphisms commute strictly with `GeometricSeed.mutate`. -/
@[simp, grind =] theorem map_mutate [Field F'] (φ : F →+* F') (s : GeometricSeed K M F) (k : K) :
    (s.mutate k).map φ = (s.map φ).mutate k := by
  refine GeometricSeed.ext ?_ rfl rfl
  ext i
  by_cases hik : i = k
  · subst hik; simp [map_inv₀]
  · simp [hik]

/-- Field homomorphisms commute strictly with `GeometricSeed.mutateWord`. -/
@[simp, grind =] theorem map_mutateWord [Field F'] (φ : F →+* F') (s : GeometricSeed K M F)
    (w : List K) : (s.mutateWord w).map φ = (s.map φ).mutateWord w := by
  induction w generalizing s with
  | nil => rfl
  | cons k w ih => simp only [mutateWord_cons, ih, map_mutate]

end Mutation

section LaurentSubalgebra

variable (R : Type*) [CommSemiring R] {K M F : Type*} [DivisionSemiring F] [Algebra R F]

/-- Ground frozen Laurent $R$-subalgebra $R[f_m^{\pm 1} : m \in M]$ of a geometric seed `s`. -/
def groundSubalgebra (s : GeometricSeed K M F) : Subalgebra R F :=
  frozenLaurentSubring R s.f

theorem groundSubalgebra_def (s : GeometricSeed K M F) :
    s.groundSubalgebra R =
      Algebra.adjoin R (Set.range s.f ∪ Set.range fun m ↦ (s.f m)⁻¹) := rfl

/-- Extended seed Laurent $R$-subalgebra $R[x_k^{\pm 1}, f_m^{\pm 1}]$ of a geometric seed `s`. -/
def laurentSubalgebra (s : GeometricSeed K M F) : Subalgebra R F :=
  seedLaurentSubalgebra R (Sum.elim s.x s.f)

theorem laurentSubalgebra_def (s : GeometricSeed K M F) :
    s.laurentSubalgebra R = seedLaurentSubalgebra R (Sum.elim s.x s.f) := rfl

/-- Explicit four-range generator presentation of `GeometricSeed.laurentSubalgebra`. -/
theorem laurentSubalgebra_eq_adjoin (s : GeometricSeed K M F) :
    s.laurentSubalgebra R =
      Algebra.adjoin R (Set.range s.x ∪ Set.range (fun i ↦ (s.x i)⁻¹) ∪
        Set.range s.f ∪ Set.range (fun m ↦ (s.f m)⁻¹)) := by
  rw [laurentSubalgebra_def, seedLaurentSubalgebra_def]
  congr 1; ext y
  simp only [Set.mem_union, Set.mem_range, Sum.exists, Sum.elim_inl, Sum.elim_inr]; tauto

variable {R}

@[simp] theorem mem_laurentSubalgebra_x (s : GeometricSeed K M F) (i : K) :
    s.x i ∈ s.laurentSubalgebra R :=
  mem_seedLaurentSubalgebra_self (Sum.elim s.x s.f) (Sum.inl i)

@[simp] theorem inv_mem_laurentSubalgebra_x (s : GeometricSeed K M F) (i : K) :
    (s.x i)⁻¹ ∈ s.laurentSubalgebra R :=
  inv_mem_seedLaurentSubalgebra (Sum.elim s.x s.f) (Sum.inl i)

@[simp] theorem mem_laurentSubalgebra_f (s : GeometricSeed K M F) (m : M) :
    s.f m ∈ s.laurentSubalgebra R :=
  mem_seedLaurentSubalgebra_self (Sum.elim s.x s.f) (Sum.inr m)

@[simp] theorem inv_mem_laurentSubalgebra_f (s : GeometricSeed K M F) (m : M) :
    (s.f m)⁻¹ ∈ s.laurentSubalgebra R :=
  inv_mem_seedLaurentSubalgebra (Sum.elim s.x s.f) (Sum.inr m)

/-- The frozen Laurent subalgebra `s.groundSubalgebra R` is contained in
`s.laurentSubalgebra R`. -/
theorem groundSubalgebra_le_laurentSubalgebra (s : GeometricSeed K M F) :
    s.groundSubalgebra R ≤ s.laurentSubalgebra R :=
  seedLaurentSubalgebra_le_iff.mpr ⟨s.mem_laurentSubalgebra_f, s.inv_mem_laurentSubalgebra_f⟩

end LaurentSubalgebra

section ClusterSubalgebras

/-- An $R$-algebra homomorphism between fields maps `s.laurentSubalgebra R` onto
`(s.map φ.toRingHom).laurentSubalgebra R`. -/
theorem map_laurentSubalgebra {R K M F F' : Type*} [CommSemiring R] [Field F] [Field F']
    [Algebra R F] [Algebra R F'] (φ : F →ₐ[R] F') (s : GeometricSeed K M F) :
    (s.laurentSubalgebra R).map φ = (s.map φ.toRingHom).laurentSubalgebra R := by
  rw [laurentSubalgebra_def, laurentSubalgebra_def, seedLaurentSubalgebra_def,
    seedLaurentSubalgebra_def, AlgHom.map_adjoin]
  congr 1; ext y
  simp only [Set.mem_image, Set.mem_union, Set.mem_range, Sum.exists, Sum.elim_inl, Sum.elim_inr,
    map_x, map_f, Function.comp_apply]
  constructor
  · rintro ⟨a, (⟨i, rfl⟩ | ⟨m, rfl⟩) | (⟨i, rfl⟩ | ⟨m, rfl⟩), rfl⟩
    · exact Or.inl (Or.inl ⟨i, rfl⟩)
    · exact Or.inl (Or.inr ⟨m, rfl⟩)
    · exact Or.inr (Or.inl ⟨i, (map_inv₀ φ _).symm⟩)
    · exact Or.inr (Or.inr ⟨m, (map_inv₀ φ _).symm⟩)
  · rintro ((⟨i, rfl⟩ | ⟨m, rfl⟩) | (⟨i, rfl⟩ | ⟨m, rfl⟩))
    · exact ⟨s.x i, Or.inl (Or.inl ⟨i, rfl⟩), rfl⟩
    · exact ⟨s.f m, Or.inl (Or.inr ⟨m, rfl⟩), rfl⟩
    · exact ⟨(s.x i)⁻¹, Or.inr (Or.inl ⟨i, rfl⟩), map_inv₀ φ _⟩
    · exact ⟨(s.f m)⁻¹, Or.inr (Or.inr ⟨m, rfl⟩), map_inv₀ φ _⟩

variable {K M F : Type*} [Fintype K] [Fintype M] [DecidableEq K] [Field F]

/-- All mutable cluster variables `(s₀.mutateWord w).x i` reachable from `s₀`. -/
def clusterVariables (s₀ : GeometricSeed K M F) : Set F :=
  { y | ∃ (w : List K) (i : K), (s₀.mutateWord w).x i = y }

theorem clusterVariables_def (s₀ : GeometricSeed K M F) :
    s₀.clusterVariables = { y | ∃ (w : List K) (i : K), (s₀.mutateWord w).x i = y } := rfl

@[simp, grind =] theorem mem_clusterVariables {s₀ : GeometricSeed K M F} {y : F} :
    y ∈ s₀.clusterVariables ↔ ∃ (w : List K) (i : K), (s₀.mutateWord w).x i = y := Iff.rfl

/-- Geometric cluster $R$-algebra generated in `F` by all reachable mutable cluster variables
together with the frozen variables and their inverses. -/
def clusterAlgebra (R : Type*) [CommSemiring R] [Algebra R F]
    (s₀ : GeometricSeed K M F) : Subalgebra R F :=
  Algebra.adjoin R (s₀.clusterVariables ∪ Set.range s₀.f ∪ Set.range fun m ↦ (s₀.f m)⁻¹)

theorem clusterAlgebra_def (R : Type*) [CommSemiring R] [Algebra R F]
    (s₀ : GeometricSeed K M F) :
    s₀.clusterAlgebra R =
      Algebra.adjoin R (s₀.clusterVariables ∪ Set.range s₀.f ∪ Set.range fun m ↦ (s₀.f m)⁻¹) :=
  rfl

/-- The frozen ground Laurent subalgebra `s₀.groundSubalgebra R` is contained in
`s₀.clusterAlgebra R` (in particular, `s₀.groundSubalgebra ℤ ≤ s₀.clusterAlgebra ℤ`). -/
theorem groundSubalgebra_le_clusterAlgebra (R : Type*) [CommSemiring R] [Algebra R F]
    (s₀ : GeometricSeed K M F) :
    s₀.groundSubalgebra R ≤ s₀.clusterAlgebra R := by
  rw [groundSubalgebra_def, clusterAlgebra_def]
  refine Algebra.adjoin_mono fun y hy ↦ ?_
  rcases hy with hy | hy
  · exact Or.inl (Or.inr hy)
  · exact Or.inr hy

/-- Upper cluster $R$-algebra $\bigcap_{w \in K^*} \mathcal{L}_R(\mu_w(s_0))$ of `s₀`. -/
def upperClusterAlgebra (R : Type*) [CommSemiring R] [Algebra R F]
    (s₀ : GeometricSeed K M F) : Subalgebra R F :=
  ⨅ w : List K, (s₀.mutateWord w).laurentSubalgebra R

theorem upperClusterAlgebra_def (R : Type*) [CommSemiring R] [Algebra R F]
    (s₀ : GeometricSeed K M F) :
    s₀.upperClusterAlgebra R = ⨅ w : List K, (s₀.mutateWord w).laurentSubalgebra R := rfl

@[simp, grind =] theorem mem_upperClusterAlgebra {R : Type*} [CommSemiring R] [Algebra R F]
    {s₀ : GeometricSeed K M F} {z : F} :
    z ∈ s₀.upperClusterAlgebra R ↔ ∀ w : List K, z ∈ (s₀.mutateWord w).laurentSubalgebra R := by
  simp [upperClusterAlgebra_def]

end ClusterSubalgebras

section LaurentEvalSemiring

variable {K M F : Type*} [Field F]

/-- Universal Laurent-ring evaluation homomorphism
`AddMonoidAlgebra R ((K ⊕ M) →₀ ℤ) →ₐ[R] F` sending each Laurent monomial
`single ν r` to `r • ∏ v, (Sum.elim s.x s.f v) ^ (ν v)` for a seed `s` with nonzero coordinates. -/
noncomputable def laurentEval (R : Type*) [CommSemiring R] [Algebra R F]
    {s : GeometricSeed K M F} (hx : ∀ k, s.x k ≠ 0) (hf : ∀ m, s.f m ≠ 0) :
    AddMonoidAlgebra R ((K ⊕ M) →₀ ℤ) →ₐ[R] F :=
  AddMonoidAlgebra.lift R F ((K ⊕ M) →₀ ℤ)
    { toFun m := m.toAdd.prod fun v e ↦ Sum.elim s.x s.f v ^ e
      map_one' := Finsupp.prod_zero_index
      map_mul' _ _ :=
        Finsupp.prod_add_index' (fun _ ↦ zpow_zero _)
          (fun v ↦ zpow_add₀ (Sum.rec hx hf v)) }

@[simp]
theorem laurentEval_single {R : Type*} [CommSemiring R] [Algebra R F]
    {s : GeometricSeed K M F} (hx : ∀ k, s.x k ≠ 0) (hf : ∀ m, s.f m ≠ 0)
    (ν : (K ⊕ M) →₀ ℤ) (r : R) :
    s.laurentEval R hx hf (AddMonoidAlgebra.single ν r) =
      r • ν.prod fun v e ↦ Sum.elim s.x s.f v ^ e :=
  AddMonoidAlgebra.lift_single _ ν r

/-- The image of `GeometricSeed.laurentEval` equals `s.laurentSubalgebra R`. -/
theorem range_laurentEval_eq_laurentSubalgebra {R : Type*} [CommSemiring R] [Algebra R F]
    {s : GeometricSeed K M F} (hx : ∀ k, s.x k ≠ 0) (hf : ∀ m, s.f m ≠ 0) :
    (s.laurentEval R hx hf).range = s.laurentSubalgebra R := by
  apply le_antisymm
  · rintro _ ⟨p, rfl⟩
    change s.laurentEval R hx hf p ∈ s.laurentSubalgebra R
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => exact zero_mem _
    | add f g hf' hg' => rw [map_add]; exact add_mem hf' hg'
    | single ν r =>
      rw [laurentEval_single]
      refine Subalgebra.smul_mem _ ?_ r
      rw [Finsupp.prod]
      refine prod_mem fun v _ ↦ ?_
      rcases Int.eq_nat_or_neg (ν v) with ⟨n, hn | hn⟩
      · rw [hn, zpow_natCast]
        exact pow_mem (mem_seedLaurentSubalgebra_self _ v) n
      · rw [hn, zpow_neg, zpow_natCast, ← inv_pow]
        exact pow_mem (inv_mem_seedLaurentSubalgebra _ v) n
  · refine seedLaurentSubalgebra_le_iff.mpr ⟨fun v ↦ ?_, fun v ↦ ?_⟩
    · refine ⟨AddMonoidAlgebra.single (Finsupp.single v 1) 1, ?_⟩
      change s.laurentEval R hx hf _ = _
      rw [laurentEval_single, one_smul, Finsupp.prod_single_index (zpow_zero _), zpow_one]
    · refine ⟨AddMonoidAlgebra.single (Finsupp.single v (-1)) 1, ?_⟩
      change s.laurentEval R hx hf _ = _
      rw [laurentEval_single, one_smul, Finsupp.prod_single_index (zpow_zero _), zpow_neg_one]

end LaurentEvalSemiring

section LaurentEvalDomain

variable {R K M F : Type*} [CommRing R] [Field F] [Algebra R F]

private lemma ne_zero_of_algebraicIndependent {ι : Type*} [Nontrivial R] {z : ι → F}
    (hz : AlgebraicIndependent R z) (i : ι) : z i ≠ 0 := by
  intro h0
  have hX : MvPolynomial.aeval z (MvPolynomial.X i : MvPolynomial ι R) = 0 := by simp [h0]
  exact MvPolynomial.X_ne_zero i (hz (by simpa using hX))

/-- Every mutable variable of an algebraically independent geometric seed over a nontrivial
commutative ring is nonzero. -/
theorem x_ne_zero_of_algebraicIndependent [Nontrivial R] {s : GeometricSeed K M F}
    (hs : AlgebraicIndependent R (Sum.elim s.x s.f)) (k : K) : s.x k ≠ 0 :=
  ne_zero_of_algebraicIndependent (R := R) hs (Sum.inl k)

/-- Every frozen variable of an algebraically independent geometric seed over a nontrivial
commutative ring is nonzero. -/
theorem f_ne_zero_of_algebraicIndependent [Nontrivial R] {s : GeometricSeed K M F}
    (hs : AlgebraicIndependent R (Sum.elim s.x s.f)) (m : M) : s.f m ≠ 0 :=
  ne_zero_of_algebraicIndependent (R := R) hs (Sum.inr m)

/-- When `Sum.elim s.x s.f` is algebraically independent over an integral domain `R`,
`GeometricSeed.laurentEval` is injective. -/
theorem laurentEval_injective_of_algebraicIndependent [IsDomain R] {s : GeometricSeed K M F}
    (hs : AlgebraicIndependent R (Sum.elim s.x s.f)) :
    Function.Injective (s.laurentEval R
      (s.x_ne_zero_of_algebraicIndependent hs)
      (s.f_ne_zero_of_algebraicIndependent hs)) := by
  classical
  set z := Sum.elim s.x s.f
  let φ := s.laurentEval R
    (s.x_ne_zero_of_algebraicIndependent hs)
    (s.f_ne_zero_of_algebraicIndependent hs)
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro p hp
  change φ p = 0 at hp
  set pf : ((K ⊕ M) →₀ ℤ) →₀ R := p.coeff
  let N : (K ⊕ M) →₀ ℕ :=
    pf.support.sup fun m ↦ m.mapRange (fun e ↦ e⁻.natAbs) (by simp)
  let Nz : (K ⊕ M) →₀ ℤ := N.mapRange Nat.cast (by simp)
  let q : AddMonoidAlgebra R ((K ⊕ M) →₀ ℤ) := AddMonoidAlgebra.single Nz 1 * p
  have hq0 : φ q = 0 := by rw [map_mul, hp, mul_zero]
  let P : MvPolynomial (K ⊕ M) R :=
    ∑ m ∈ pf.support, MvPolynomial.monomial ((Nz + m).mapRange Int.natAbs (by simp)) (pf m)
  have hnonneg : ∀ u ∈ pf.support, ∀ v, 0 ≤ (Nz + u) v := fun u hu v ↦ by
    have hle : (u v)⁻.natAbs ≤ N v := by
      simpa using Finsupp.le_def.mp
        (Finset.le_sup (f := fun μ : (K ⊕ M) →₀ ℤ ↦
          μ.mapRange (fun e ↦ e⁻.natAbs) (by simp)) hu) v
    have := posPart_sub_negPart (u v)
    have : ((u v)⁻.natAbs : ℤ) = (u v)⁻ := Int.natAbs_of_nonneg (negPart_nonneg _)
    have := posPart_nonneg (u v)
    change 0 ≤ (N v : ℤ) + u v
    omega
  have haeval : MvPolynomial.aeval z P = φ q := by
    have hp_sum : p = ∑ m ∈ pf.support, AddMonoidAlgebra.single m (pf m) :=
      (AddMonoidAlgebra.sum_coeff_single p).symm
    have hq_sum : q = ∑ m ∈ pf.support, AddMonoidAlgebra.single (Nz + m) (pf m) := by
      change AddMonoidAlgebra.single Nz 1 * p = _
      rw [hp_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by simp [one_mul]
    rw [hq_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [MvPolynomial.aeval_monomial, laurentEval_single, Algebra.smul_def]
    congr 1
    rw [Finsupp.prod_mapRange_index (by simp)]
    refine Finsupp.prod_congr fun v _ ↦ ?_
    rw [← zpow_natCast, Int.natAbs_of_nonneg (hnonneg m hm v)]
  have hP0 : P = 0 := hs (by rw [haeval, hq0, map_zero])
  ext m
  simp only [AddMonoidAlgebra.coeff_zero]
  by_cases hm : m ∈ pf.support
  · exfalso
    have hc : P.coeff ((Nz + m).mapRange Int.natAbs (by simp)) = pf m := by
      simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single m]
      · simp
      · intro m' hm' hne
        suffices (Nz + m').mapRange Int.natAbs (by simp) ≠
            (Nz + m).mapRange Int.natAbs (by simp) by simp [this]
        intro heq
        apply hne
        ext v
        have hv := congrArg (fun f : (K ⊕ M) →₀ ℕ ↦ (f v : ℤ)) heq
        simp only [Finsupp.mapRange_apply, Finsupp.add_apply] at hv
        have h1 : 0 ≤ Nz v + m' v := hnonneg m' hm' v
        have h2 : 0 ≤ Nz v + m v := hnonneg m hm v
        omega
      · intro h; exact absurd hm h
    simp [hP0] at hc
    exact Finsupp.mem_support_iff.mp hm hc.symm
  · exact Finsupp.notMem_support_iff.mp hm

/-- When `Sum.elim s.x s.f` is algebraically independent over an integral domain `R`, the universal
Laurent-ring evaluation induces an $R$-algebra isomorphism
`AddMonoidAlgebra R ((K ⊕ M) →₀ ℤ) ≃ₐ[R] s.laurentSubalgebra R`. -/
noncomputable def laurentAlgEquiv [IsDomain R] {s : GeometricSeed K M F}
    (hs : AlgebraicIndependent R (Sum.elim s.x s.f)) :
    AddMonoidAlgebra R ((K ⊕ M) →₀ ℤ) ≃ₐ[R] s.laurentSubalgebra R :=
  (AlgEquiv.ofInjective _ (laurentEval_injective_of_algebraicIndependent hs)).trans
    (Subalgebra.equivOfEq _ _ (range_laurentEval_eq_laurentSubalgebra _ _))

end LaurentEvalDomain

end GeometricSeed

section UniversalSeed

/-- The universal geometric seed attached to `B : Matrix K (K ⊕ M) ℤ` inside the rational function
field `FractionRing (MvPolynomial (K ⊕ M) ℤ)`. -/
noncomputable def universalGeometricSeed {K M : Type*} (B : Matrix K (K ⊕ M) ℤ) :
    GeometricSeed K M (FractionRing (MvPolynomial (K ⊕ M) ℤ)) where
  x k := algebraMap (MvPolynomial (K ⊕ M) ℤ) _ (MvPolynomial.X (Sum.inl k))
  f m := algebraMap (MvPolynomial (K ⊕ M) ℤ) _ (MvPolynomial.X (Sum.inr m))
  B := B

theorem universalGeometricSeed_def {K M : Type*} (B : Matrix K (K ⊕ M) ℤ) :
    universalGeometricSeed B =
      ⟨fun k ↦ algebraMap (MvPolynomial (K ⊕ M) ℤ) _ (MvPolynomial.X (Sum.inl k)),
       fun m ↦ algebraMap (MvPolynomial (K ⊕ M) ℤ) _ (MvPolynomial.X (Sum.inr m)), B⟩ := rfl

@[simp, grind =] theorem universalGeometricSeed_x {K M : Type*} (B : Matrix K (K ⊕ M) ℤ) (k : K) :
    (universalGeometricSeed B).x k =
      algebraMap (MvPolynomial (K ⊕ M) ℤ) _ (MvPolynomial.X (Sum.inl k)) := rfl

@[simp, grind =] theorem universalGeometricSeed_f {K M : Type*} (B : Matrix K (K ⊕ M) ℤ) (m : M) :
    (universalGeometricSeed B).f m =
      algebraMap (MvPolynomial (K ⊕ M) ℤ) _ (MvPolynomial.X (Sum.inr m)) := rfl

@[simp, grind =] theorem universalGeometricSeed_B {K M : Type*} (B : Matrix K (K ⊕ M) ℤ) :
    (universalGeometricSeed B).B = B := rfl

/-- The extended variables of `universalGeometricSeed B` are algebraically independent over `ℤ`. -/
theorem algebraicIndependent_universalGeometricSeed {K M : Type*} (B : Matrix K (K ⊕ M) ℤ) :
    AlgebraicIndependent ℤ
      (Sum.elim (universalGeometricSeed B).x (universalGeometricSeed B).f) := by
  have heq : MvPolynomial.aeval (R := ℤ)
      (Sum.elim (universalGeometricSeed B).x (universalGeometricSeed B).f) =
      IsScalarTower.toAlgHom ℤ (MvPolynomial (K ⊕ M) ℤ)
        (FractionRing (MvPolynomial (K ⊕ M) ℤ)) := by
    ext (k | m) <;> simp
  rw [AlgebraicIndependent, heq]
  exact IsFractionRing.injective (MvPolynomial (K ⊕ M) ℤ) _

/-- The universal exchange binomial in `MvPolynomial (K ⊕ M) ℤ` attached to row `k` of a wide
extended exchange matrix `B : Matrix K (K ⊕ M) ℤ`. -/
noncomputable def universalExchangeMvPoly {K M : Type*} [Fintype K] [Fintype M]
    (B : Matrix K (K ⊕ M) ℤ) (k : K) : MvPolynomial (K ⊕ M) ℤ :=
  (∏ i : K, MvPolynomial.X (Sum.inl i) ^ (B k (Sum.inl i))⁺.natAbs) *
    (∏ m : M, MvPolynomial.X (Sum.inr m) ^ (B k (Sum.inr m))⁺.natAbs) +
  (∏ i : K, MvPolynomial.X (Sum.inl i) ^ (B k (Sum.inl i))⁻.natAbs) *
    (∏ m : M, MvPolynomial.X (Sum.inr m) ^ (B k (Sum.inr m))⁻.natAbs)

theorem universalExchangeMvPoly_def {K M : Type*} [Fintype K] [Fintype M]
    (B : Matrix K (K ⊕ M) ℤ) (k : K) :
    universalExchangeMvPoly B k =
      (∏ i : K, MvPolynomial.X (Sum.inl i) ^ (B k (Sum.inl i))⁺.natAbs) *
        (∏ m : M, MvPolynomial.X (Sum.inr m) ^ (B k (Sum.inr m))⁺.natAbs) +
      (∏ i : K, MvPolynomial.X (Sum.inl i) ^ (B k (Sum.inl i))⁻.natAbs) *
        (∏ m : M, MvPolynomial.X (Sum.inr m) ^ (B k (Sum.inr m))⁻.natAbs) := rfl

/-- Evaluating `universalExchangeMvPoly s.B k` at the extended variables of `s` recovers
`s.exchangePoly k`. -/
@[simp, grind =] theorem aeval_universalExchangeMvPoly {K M F : Type*} [Fintype K] [Fintype M]
    [CommRing F] (s : GeometricSeed K M F) (k : K) :
    MvPolynomial.aeval (Sum.elim s.x s.f) (universalExchangeMvPoly s.B k) = s.exchangePoly k := by
  simp [universalExchangeMvPoly_def, GeometricSeed.exchangePoly_def,
    GeometricSeed.clusterPosMonomial_def, GeometricSeed.clusterNegMonomial_def,
    GeometricSeed.stablePosMonomial_def, GeometricSeed.stableNegMonomial_def, map_prod]

/-- Evaluating `universalExchangeMvPoly B k` at the all-ones tuple yields `2`. -/
@[simp, grind =] theorem eval_one_universalExchangeMvPoly {K M : Type*} [Fintype K] [Fintype M]
    (B : Matrix K (K ⊕ M) ℤ) (k : K) :
    MvPolynomial.eval (fun _ ↦ 1) (universalExchangeMvPoly B k) = 2 := by
  simp [universalExchangeMvPoly_def]

/-- Every universal exchange binomial `universalExchangeMvPoly B k` is nonzero. -/
theorem universalExchangeMvPoly_ne_zero {K M : Type*} [Fintype K] [Fintype M]
    (B : Matrix K (K ⊕ M) ℤ) (k : K) : universalExchangeMvPoly B k ≠ 0 := by
  intro h; have := eval_one_universalExchangeMvPoly B k; rw [h, map_zero] at this; omega

/-- When `B k (Sum.inl k) = 0`, `universalExchangeMvPoly B k` has degree zero in `X (Sum.inl k)`. -/
theorem degreeOf_universalExchangeMvPoly_self {K M : Type*} [Fintype K] [Fintype M]
    {B : Matrix K (K ⊕ M) ℤ} {k : K} (hB : B k (Sum.inl k) = 0) :
    (universalExchangeMvPoly B k).degreeOf (Sum.inl k) = 0 := by
  classical
  have hterm (f₁ : K → ℕ) (hfk : f₁ k = 0) (f₂ : M → ℕ) :
      ((∏ i : K, (MvPolynomial.X (Sum.inl i) : MvPolynomial (K ⊕ M) ℤ) ^ f₁ i) *
        ∏ m : M, MvPolynomial.X (Sum.inr m) ^ f₂ m).degreeOf (Sum.inl k) = 0 := by
    refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le _ _ _).trans ?_)
    have h1 : (∏ i : K, (MvPolynomial.X (Sum.inl i) : MvPolynomial (K ⊕ M) ℤ) ^ f₁ i).degreeOf
        (Sum.inl k) ≤ 0 :=
      (MvPolynomial.degreeOf_prod_le _ _ _).trans (Nat.le_zero.mpr (Finset.sum_eq_zero fun i _ ↦ by
        by_cases hik : i = k
        · subst hik; simp [hfk]
        · exact MvPolynomial.degreeOf_X_pow_of_ne _ (fun h ↦ hik (Sum.inl.inj h).symm)))
    have h2 : (∏ m : M, (MvPolynomial.X (Sum.inr m) : MvPolynomial (K ⊕ M) ℤ) ^ f₂ m).degreeOf
        (Sum.inl k) ≤ 0 :=
      (MvPolynomial.degreeOf_prod_le _ _ _).trans (Nat.le_zero.mpr (Finset.sum_eq_zero fun _ _ ↦
        MvPolynomial.degreeOf_X_pow_of_ne _ Sum.inl_ne_inr))
    omega
  rw [universalExchangeMvPoly_def]
  refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le _ _ _).trans ?_)
  rw [hterm _ (by simp [hB]) _, hterm _ (by simp [hB]) _]; simp

private lemma killVar_eq_self_of_degreeOf_eq_zero {σ : Type*} [DecidableEq σ] {v₀ : σ}
    {P : MvPolynomial σ ℤ} (hdeg : P.degreeOf v₀ = 0) :
    MvPolynomial.aeval (Function.update MvPolynomial.X v₀ (0 : MvPolynomial σ ℤ)) P = P := by
  conv_rhs => rw [P.as_sum]
  conv_lhs => rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm0 : m v₀ = 0 :=
    Nat.eq_zero_of_le_zero ((MvPolynomial.le_degreeOf_of_mem_support v₀ hm).trans hdeg.le)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.monomial_eq]
  congr 1; refine Finsupp.prod_congr fun v _ ↦ ?_
  by_cases hv : v = v₀
  · subst hv; simp [hm0]
  · simp [hv]

private lemma algebraicIndependent_update_inv_mul {σ F : Type*} [DecidableEq σ] [Field F]
    {z : σ → F} (hz : AlgebraicIndependent ℤ z) (v₀ : σ) {P : MvPolynomial σ ℤ}
    (hP : P ≠ 0) (hdeg : P.degreeOf v₀ = 0) :
    AlgebraicIndependent ℤ (Function.update z v₀ ((z v₀)⁻¹ * MvPolynomial.aeval z P)) := by
  have hzv : z v₀ ≠ 0 := GeometricSeed.ne_zero_of_algebraicIndependent (R := ℤ) hz v₀
  set z' := Function.update z v₀ ((z v₀)⁻¹ * MvPolynomial.aeval z P)
  rw [AlgebraicIndependent, RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro Q hQ0; by_contra hQ
  set d := Q.degreeOf v₀
  obtain ⟨m₀, hm₀, hm₀d⟩ : ∃ m₀ ∈ Q.support, m₀ v₀ = d := by
    obtain ⟨m₀, hm₀, hsup⟩ :=
      Finset.exists_mem_eq_sup Q.support (MvPolynomial.support_nonempty.mpr hQ) (fun m ↦ m v₀)
    exact ⟨m₀, hm₀, by rw [← MvPolynomial.degreeOf_eq_sup v₀ Q] at hsup; exact hsup.symm⟩
  let R_Q : MvPolynomial σ ℤ :=
    ∑ m ∈ Q.support,
      MvPolynomial.monomial (m.erase v₀) (Q.coeff m) * P ^ (m v₀) * MvPolynomial.X v₀ ^ (d - m v₀)
  have haeval : MvPolynomial.aeval z R_Q = MvPolynomial.aeval z' Q * z v₀ ^ d := by
    conv_rhs => rw [Q.as_sum, map_sum, Finset.sum_mul]
    simp only [R_Q, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hle : m v₀ ≤ d := MvPolynomial.le_degreeOf_of_mem_support v₀ hm
    have hsplit : MvPolynomial.monomial m (Q.coeff m) =
        MvPolynomial.monomial (m.erase v₀) (Q.coeff m) * MvPolynomial.X v₀ ^ (m v₀) := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]; congr 2
      ext w; by_cases hw : w = v₀
      · subst hw; simp
      · simp [hw]
    have herase : MvPolynomial.aeval z' (MvPolynomial.monomial (m.erase v₀) (Q.coeff m)) =
        MvPolynomial.aeval z (MvPolynomial.monomial (m.erase v₀) (Q.coeff m)) := by
      simp only [MvPolynomial.aeval_monomial]; congr 1
      refine Finsupp.prod_congr fun w hw ↦ ?_
      have hwne : w ≠ v₀ := by rintro rfl; exact Finsupp.mem_support_iff.mp hw Finsupp.erase_same
      simp [z', hwne]
    rw [hsplit, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X, herase]
    have hd : z v₀ ^ d = z v₀ ^ m v₀ * z v₀ ^ (d - m v₀) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    have hpow_ne : z v₀ ^ m v₀ ≠ 0 := pow_ne_zero _ hzv
    have hzk : z' v₀ ^ m v₀ * z v₀ ^ d =
        (MvPolynomial.aeval z P) ^ m v₀ * z v₀ ^ (d - m v₀) := by
      simp only [z', Function.update_self, mul_pow, inv_pow]; rw [hd]
      calc ((z v₀ ^ m v₀)⁻¹ * (MvPolynomial.aeval z P) ^ m v₀) *
            (z v₀ ^ m v₀ * z v₀ ^ (d - m v₀))
          = ((z v₀ ^ m v₀)⁻¹ * z v₀ ^ m v₀) * (MvPolynomial.aeval z P) ^ m v₀ *
              z v₀ ^ (d - m v₀) := by ring
        _ = (MvPolynomial.aeval z P) ^ m v₀ * z v₀ ^ (d - m v₀) := by
            rw [inv_mul_cancel₀ hpow_ne, one_mul]
    linear_combination MvPolynomial.aeval z (MvPolynomial.monomial (m.erase v₀) (Q.coeff m)) *
      hzk.symm
  change MvPolynomial.aeval z' Q = 0 at hQ0
  have hR0 : R_Q = 0 := hz (by rw [haeval, hQ0, zero_mul, map_zero])
  let killV : MvPolynomial σ ℤ →ₐ[ℤ] MvPolynomial σ ℤ :=
    MvPolynomial.aeval (Function.update MvPolynomial.X v₀ (0 : MvPolynomial σ ℤ))
  have hkill : killV R_Q =
      (∑ m ∈ Q.support,
        if m v₀ = d then MvPolynomial.monomial (m.erase v₀) (Q.coeff m) else 0) * P ^ d := by
    simp only [R_Q, killV, map_sum, Finset.sum_mul, map_mul, map_pow,
      killVar_eq_self_of_degreeOf_eq_zero hdeg]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hle : m v₀ ≤ d := MvPolynomial.le_degreeOf_of_mem_support v₀ hm
    have her : MvPolynomial.aeval (Function.update MvPolynomial.X v₀ (0 : MvPolynomial σ ℤ))
          (MvPolynomial.monomial (m.erase v₀) (Q.coeff m)) =
        MvPolynomial.monomial (m.erase v₀) (Q.coeff m) :=
      killVar_eq_self_of_degreeOf_eq_zero
        (by rw [MvPolynomial.degreeOf_monomial_eq _ _ (MvPolynomial.mem_support_iff.mp hm)]
            exact Finsupp.erase_same)
    rw [her, MvPolynomial.aeval_X, Function.update_self]
    by_cases hmd : m v₀ = d
    · simp [hmd]
    · simp [hmd, zero_pow (show d - m v₀ ≠ 0 by omega)]
  have hsum0 : (∑ m ∈ Q.support,
      if m v₀ = d then MvPolynomial.monomial (m.erase v₀) (Q.coeff m) else 0) = 0 := by
    have := congrArg killV hR0; rw [hkill, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero d hP)
  have hc0 := congrArg (fun p : MvPolynomial σ ℤ ↦ p.coeff (m₀.erase v₀)) hsum0
  simp only [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
    Pi.zero_apply] at hc0
  rw [Finset.sum_eq_single m₀] at hc0
  · simp only [hm₀d, ↓reduceIte, MvPolynomial.coeff_monomial, ↓reduceIte] at hc0
    exact MvPolynomial.mem_support_iff.mp hm₀ hc0
  · intro m _ hne
    by_cases hmd : m v₀ = d
    · have her_ne : m.erase v₀ ≠ m₀.erase v₀ := fun heq ↦ hne <| Finsupp.ext fun w ↦ by
        by_cases hw : w = v₀
        · subst hw; rw [hmd, hm₀d]
        · simpa [hw] using congrArg (fun f : σ →₀ ℕ ↦ f w) heq
      simp [hmd, MvPolynomial.coeff_monomial, her_ne]
    · simp [hmd]
  · intro h; exact absurd hm₀ h

namespace GeometricSeed

/-- Mutating an algebraically independent geometric seed at a zero-diagonal pivot preserves
algebraic independence over `ℤ`. -/
theorem algebraicIndependent_mutate {K M F : Type*} [Fintype K] [Fintype M] [DecidableEq K]
    [Field F] {s : GeometricSeed K M F} {k : K} (hB : s.B k (Sum.inl k) = 0)
    (hs : AlgebraicIndependent ℤ (Sum.elim s.x s.f)) :
    AlgebraicIndependent ℤ (Sum.elim (s.mutate k).x (s.mutate k).f) := by
  classical
  have hupd : Sum.elim (s.mutate k).x (s.mutate k).f =
      Function.update (Sum.elim s.x s.f) (Sum.inl k)
        ((Sum.elim s.x s.f (Sum.inl k))⁻¹ *
          MvPolynomial.aeval (Sum.elim s.x s.f) (universalExchangeMvPoly s.B k)) := by
    ext (i | m)
    · by_cases hik : i = k
      · subst hik; simp [aeval_universalExchangeMvPoly]
      · simp [hik, show (Sum.inl i : K ⊕ M) ≠ Sum.inl k from fun h ↦ hik (Sum.inl.inj h)]
    · simp
  rw [hupd]
  exact algebraicIndependent_update_inv_mul hs (Sum.inl k)
    (universalExchangeMvPoly_ne_zero s.B k) (degreeOf_universalExchangeMvPoly_self hB)

/-- Word mutation preserves algebraic independence whenever `principalPart s.B` admits a
skew-symmetrizer. -/
theorem algebraicIndependent_mutateWord {K M F : Type*} [Fintype K] [Fintype M] [DecidableEq K]
    [Field F] {s : GeometricSeed K M F} {d : K → ℤ}
    (hd : (principalPart s.B).IsSkewSymmetrizer d)
    (hs : AlgebraicIndependent ℤ (Sum.elim s.x s.f)) (w : List K) :
    AlgebraicIndependent ℤ (Sum.elim (s.mutateWord w).x (s.mutateWord w).f) := by
  induction w generalizing s with
  | nil => exact hs
  | cons k w ih =>
    exact ih (hd.wideMatrixMutation k) (s.algebraicIndependent_mutate (hd.apply_self k) hs)

/-- Reversing a mutation word inverts `mutateWord` on any algebraically independent seed with
skew-symmetrizable principal part. -/
theorem mutateWord_reverse_of_algebraicIndependent {K M F : Type*} [Fintype K] [Fintype M]
    [DecidableEq K] [Field F] {s : GeometricSeed K M F} {d : K → ℤ}
    (hd : (principalPart s.B).IsSkewSymmetrizer d)
    (hs : AlgebraicIndependent ℤ (Sum.elim s.x s.f)) (w : List K) :
    (s.mutateWord w).mutateWord w.reverse = s := by
  induction w generalizing s with
  | nil => rfl
  | cons k w ih =>
    have hB0 : s.B k (Sum.inl k) = 0 := hd.apply_self k
    have hx : s.x k ≠ 0 := s.x_ne_zero_of_algebraicIndependent hs k
    have hE : s.exchangePoly k ≠ 0 := fun h0 ↦
      universalExchangeMvPoly_ne_zero s.B k
        (hs (by simpa [aeval_universalExchangeMvPoly] using h0))
    rw [mutateWord_cons, List.reverse_cons, mutateWord_append,
      ih (hd.wideMatrixMutation k) (s.algebraicIndependent_mutate hB0 hs),
      mutateWord_singleton, s.mutate_mutate hB0 hx hE]

/-- Canonical field homomorphism `FractionRing (MvPolynomial (K ⊕ M) ℤ) →+* F` specializing
`universalGeometricSeed s.B` to any algebraically independent seed `s : GeometricSeed K M F`. -/
noncomputable def liftFromUniversal {K M F : Type*} [Field F] {s : GeometricSeed K M F}
    (hs : AlgebraicIndependent ℤ (Sum.elim s.x s.f)) :
    FractionRing (MvPolynomial (K ⊕ M) ℤ) →+* F :=
  IsFractionRing.lift (g := (MvPolynomial.aeval (R := ℤ) (Sum.elim s.x s.f)).toRingHom)
    (hs : Function.Injective (MvPolynomial.aeval (R := ℤ) (Sum.elim s.x s.f)))

@[simp] theorem liftFromUniversal_algebraMap {K M F : Type*} [Field F] {s : GeometricSeed K M F}
    (hs : AlgebraicIndependent ℤ (Sum.elim s.x s.f)) (p : MvPolynomial (K ⊕ M) ℤ) :
    s.liftFromUniversal hs (algebraMap _ _ p) = MvPolynomial.aeval (Sum.elim s.x s.f) p :=
  IsFractionRing.lift_algebraMap _ p

/-- Specializing `universalGeometricSeed s.B` along `s.liftFromUniversal hs` recovers `s`. -/
@[simp] theorem map_liftFromUniversal {K M F : Type*} [Field F] {s : GeometricSeed K M F}
    (hs : AlgebraicIndependent ℤ (Sum.elim s.x s.f)) :
    (universalGeometricSeed s.B).map (s.liftFromUniversal hs) = s := by
  ext i <;> simp

/-- Specializing `(universalGeometricSeed s.B).mutateWord w` along `s.liftFromUniversal hs`
recovers `s.mutateWord w`. -/
@[grind =] theorem map_liftFromUniversal_mutateWord {K M F : Type*} [Fintype K] [Fintype M]
    [DecidableEq K] [Field F] {s : GeometricSeed K M F}
    (hs : AlgebraicIndependent ℤ (Sum.elim s.x s.f)) (w : List K) :
    ((universalGeometricSeed s.B).mutateWord w).map (s.liftFromUniversal hs) =
      s.mutateWord w := by
  rw [map_mutateWord, map_liftFromUniversal]

end GeometricSeed

end UniversalSeed

end ClusterAlgebra
