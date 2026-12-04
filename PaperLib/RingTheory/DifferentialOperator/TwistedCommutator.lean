module

public import TauCeti.RingTheory.Derivation.PrincipalSymbol

/-!
# Twisted Scalar Commutators and Alternating Subset Expansions

Given commutative `R`-algebras `B` and `A`, a ring homomorphism `φ : B →+* A`, a `B`-module `M`
with compatible `R`-action, and an `A`-module `N` (whose underlying additive monoid is an abelian
group) with compatible `R`-action, Grothendieck's twisted scalar commutator
`DifferentialOperator.smulCommutatorAlong R φ b` acts `R`-linearly on `M →ₗ[R] N` by sending `D` to
`x ↦ D (b • x) - φ b • D x`, even when `φ` is not `R`-linear.

This file develops the algebraic identities of twisted scalar commutators, list- and tuple-indexed
iterated twisted commutators, permutation invariance, and closed-form alternating subset and
complementary subset expansions over finite power sets, together with their untwisted
specializations to `TauCeti.smulCommutator` and `TauCeti.commutatorSymbol`.

## Main declarations

* `DifferentialOperator.smulCommutatorAlong`, `DifferentialOperator.smulCommutatorAlong_id`,
  `DifferentialOperator.smulCommutatorAlong_comm`,
  `DifferentialOperator.smulCommutatorAlong_mul_apply`: twisted scalar commutator along
  `φ : B →+* A`, agreement with `TauCeti.smulCommutator` along `RingHom.id A`, symmetry, and
  twisted product rule.
* `DifferentialOperator.iterSmulCommutatorAlong`,
  `DifferentialOperator.iterSmulCommutatorAlongFin`,
  `DifferentialOperator.iterSmulCommutatorAlong_perm`,
  `DifferentialOperator.iterSmulCommutatorAlongFin_comp_perm`: list- and tuple-indexed iterated
  twisted commutators and permutation symmetry.
* `DifferentialOperator.iterSmulCommutatorAlong_map_apply_eq_sum_powerset`,
  `DifferentialOperator.iterSmulCommutatorAlongFin_apply_eq_sum_powerset`,
  `DifferentialOperator.iterSmulCommutatorAlongFin_apply_eq_sum_powerset_compl`: alternating subset
  and complementary subset expansions along `φ`.
* `DifferentialOperator.list_prod_smulCommutator_apply_eq_sum_powerset`,
  `DifferentialOperator.list_prod_smulCommutator_apply_eq_sum_powerset_compl`,
  `DifferentialOperator.commutatorSymbol_apply_eq_sum_powerset`,
  `DifferentialOperator.commutatorSymbol_apply_eq_sum_powerset_compl`: untwisted subset expansions
  for `TauCeti.smulCommutator` and `TauCeti.commutatorSymbol`.
-/

public section

open TauCeti

namespace DifferentialOperator

/-! ### Twisted scalar commutators along a ring homomorphism -/

section SmulCommutatorAlong

variable (R : Type*) {B A M N : Type*} [CommSemiring R] [CommSemiring B] [CommSemiring A]
  [Algebra R B] [Algebra R A]
  [AddCommMonoid M] [Module B M] [Module R M] [IsScalarTower R B M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- Given commutative `R`-algebras `B` and `A`, a ring homomorphism `φ : B →+* A`, a `B`-module `M`
with compatible `R`-action, and an `A`-module `N` (abelian group) with compatible `R`-action, the
twisted scalar commutator `smulCommutatorAlong R φ b` with `b : B` is the `R`-linear endomorphism of
`M →ₗ[R] N` sending `D` to `x ↦ D (b • x) - φ b • D x`. -/
def smulCommutatorAlong (φ : B →+* A) (b : B) : Module.End R (M →ₗ[R] N) where
  toFun D := D ∘ₗ Algebra.lsmul R R M b - Algebra.lsmul R R N (φ b) ∘ₗ D
  map_add' D₁ D₂ := by
    ext x
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, Algebra.lsmul_coe,
      smul_add]
    abel
  map_smul' r D := by
    ext x
    simp [smul_sub, smul_comm (φ b) r]

variable {R}

/-- Operator-level unfolding of `smulCommutatorAlong` in terms of `Algebra.lsmul`. -/
theorem smulCommutatorAlong_def (φ : B →+* A) (b : B) (D : M →ₗ[R] N) :
    smulCommutatorAlong R φ b D =
      D ∘ₗ Algebra.lsmul R R M b - Algebra.lsmul R R N (φ b) ∘ₗ D :=
  (rfl)

/-- Pointwise evaluation of the twisted scalar commutator `smulCommutatorAlong R φ b D`. -/
@[simp, grind =]
theorem smulCommutatorAlong_apply_apply (φ : B →+* A) (b : B) (D : M →ₗ[R] N) (x : M) :
    smulCommutatorAlong R φ b D x = D (b • x) - φ b • D x := by
  simp [smulCommutatorAlong]

/-- Rewrites `D (b • x)` in terms of `smulCommutatorAlong R φ b D x` and `φ b • D x`. -/
theorem apply_smul_eq_smulCommutatorAlong_add (φ : B →+* A) (b : B) (D : M →ₗ[R] N) (x : M) :
    D (b • x) = smulCommutatorAlong R φ b D x + φ b • D x := by
  simp

/-- Vanishing of `smulCommutatorAlong R φ b D` characterizes `φ`-semilinearity with respect to
scalar multiplication by `b`. -/
@[simp]
theorem smulCommutatorAlong_eq_zero_iff {φ : B →+* A} {b : B} {D : M →ₗ[R] N} :
    smulCommutatorAlong R φ b D = 0 ↔ ∀ x : M, D (b • x) = φ b • D x := by
  simp [LinearMap.ext_iff, sub_eq_zero]

@[simp]
theorem smulCommutatorAlong_zero (φ : B →+* A) :
    smulCommutatorAlong R φ (0 : B) = (0 : Module.End R (M →ₗ[R] N)) := by
  ext D x
  simp

@[simp]
theorem smulCommutatorAlong_one (φ : B →+* A) :
    smulCommutatorAlong R φ (1 : B) = (0 : Module.End R (M →ₗ[R] N)) := by
  ext D x
  simp

/-- Additivity of `smulCommutatorAlong` in the scalar argument `b : B`. -/
theorem smulCommutatorAlong_add (φ : B →+* A) (b₁ b₂ : B) :
    smulCommutatorAlong R φ (b₁ + b₂) =
      (smulCommutatorAlong R φ b₁ + smulCommutatorAlong R φ b₂ :
        Module.End R (M →ₗ[R] N)) := by
  ext D x
  simp only [smulCommutatorAlong_apply_apply, add_smul, map_add, LinearMap.add_apply]
  abel

/-- If `φ (r • b) = r • φ b` for `r : R` and `b : B`, then `smulCommutatorAlong R φ` pulls out the
scalar `r`. -/
theorem smulCommutatorAlong_smul_of_map_smul (φ : B →+* A) {r : R} {b : B}
    (hφ : φ (r • b) = r • φ b) :
    smulCommutatorAlong R φ (r • b) =
      (r • smulCommutatorAlong R φ b : Module.End R (M →ₗ[R] N)) := by
  ext D x
  simp only [smulCommutatorAlong_apply_apply, LinearMap.smul_apply]
  rw [smul_assoc r b x, D.map_smul, hφ, smul_assoc r (φ b) (D x), ← smul_sub]

/-- If `φ (r • 1) = r • φ 1`, then `smulCommutatorAlong R φ` vanishes at `algebraMap R B r`. -/
theorem smulCommutatorAlong_algebraMap_of_map_smul (φ : B →+* A) {r : R}
    (hφ : φ (r • (1 : B)) = r • φ 1) :
    smulCommutatorAlong R φ (algebraMap R B r) = (0 : Module.End R (M →ₗ[R] N)) := by
  rw [Algebra.algebraMap_eq_smul_one, smulCommutatorAlong_smul_of_map_smul φ hφ,
    smulCommutatorAlong_one, smul_zero]

/-- Along an `R`-algebra homomorphism `ψ : B →ₐ[R] A`, `smulCommutatorAlong` is `R`-homogeneous in
the scalar argument. -/
theorem smulCommutatorAlong_algHom_smul (ψ : B →ₐ[R] A) (r : R) (b : B) :
    smulCommutatorAlong R (ψ : B →+* A) (r • b) =
      (r • smulCommutatorAlong R (ψ : B →+* A) b : Module.End R (M →ₗ[R] N)) :=
  smulCommutatorAlong_smul_of_map_smul (ψ : B →+* A) (ψ.map_smul_of_tower r b)

@[simp]
theorem smulCommutatorAlong_algHom_algebraMap (ψ : B →ₐ[R] A) (r : R) :
    smulCommutatorAlong R (ψ : B →+* A) (algebraMap R B r) =
      (0 : Module.End R (M →ₗ[R] N)) :=
  smulCommutatorAlong_algebraMap_of_map_smul (ψ : B →+* A) (ψ.map_smul_of_tower r 1)

/-- Twisted scalar commutators along `φ` with any two elements `b₁, b₂ : B` commute. -/
theorem smulCommutatorAlong_comm (φ : B →+* A) (b₁ b₂ : B) (D : M →ₗ[R] N) :
    smulCommutatorAlong R φ b₁ (smulCommutatorAlong R φ b₂ D) =
      smulCommutatorAlong R φ b₂ (smulCommutatorAlong R φ b₁ D) := by
  ext x
  simp only [smulCommutatorAlong_apply_apply, smul_sub, ← mul_smul, ← map_mul, mul_comm b₁ b₂]
  abel

/-- Any two twisted scalar commutator endomorphisms `smulCommutatorAlong R φ b₁` and
`smulCommutatorAlong R φ b₂` commute in `Module.End R (M →ₗ[R] N)`. -/
theorem commute_smulCommutatorAlong (φ : B →+* A) (b₁ b₂ : B) :
    Commute (smulCommutatorAlong R φ b₁ : Module.End R (M →ₗ[R] N))
      (smulCommutatorAlong R φ b₂) :=
  LinearMap.ext fun D ↦ smulCommutatorAlong_comm φ b₁ b₂ D

/-- Multiplying the values of `D` by a target scalar `g : A` commutes with
`smulCommutatorAlong R φ b`. -/
theorem smulCommutatorAlong_apply_smul (φ : B →+* A) (b : B) (g : A) (D : M →ₗ[R] N) :
    smulCommutatorAlong R φ b (g • D) = g • smulCommutatorAlong R φ b D := by
  ext x
  simp [smul_sub, smul_comm g (φ b)]

/-- Twisted product rule for `smulCommutatorAlong` with a product `b₁ * b₂ : B`. -/
theorem smulCommutatorAlong_mul_apply (φ : B →+* A) (b₁ b₂ : B) (D : M →ₗ[R] N) (x : M) :
    smulCommutatorAlong R φ (b₁ * b₂) D x =
      smulCommutatorAlong R φ b₁ D (b₂ • x) + φ b₁ • smulCommutatorAlong R φ b₂ D x := by
  simp only [smulCommutatorAlong_apply_apply, mul_smul, map_mul, smul_sub]
  abel

end SmulCommutatorAlong

section SmulCommutatorAlongId

variable {R A M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- Along `RingHom.id A`, `smulCommutatorAlong` coincides with `TauCeti.smulCommutator`. -/
@[simp, grind =]
theorem smulCommutatorAlong_id (a : A) :
    smulCommutatorAlong R (RingHom.id A) a =
      (smulCommutator R a : Module.End R (M →ₗ[R] N)) := by
  ext D x
  simp

end SmulCommutatorAlongId

section SmulCommutatorAlongNeg

variable {R B A M N : Type*} [CommSemiring R] [CommRing B] [CommSemiring A]
  [Algebra R B] [Algebra R A]
  [AddCommMonoid M] [Module B M] [Module R M] [IsScalarTower R B M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]

@[simp]
theorem smulCommutatorAlong_neg (φ : B →+* A) (b : B) :
    smulCommutatorAlong R φ (-b) =
      (-smulCommutatorAlong R φ b : Module.End R (M →ₗ[R] N)) := by
  ext D x
  have hD : D ((-b) • x) = -D (b • x) :=
    eq_neg_of_add_eq_zero_left (by rw [← map_add, ← add_smul, neg_add_cancel, zero_smul, map_zero])
  have hφ : φ (-b) • D x = -(φ b • D x) :=
    eq_neg_of_add_eq_zero_left (by rw [← add_smul, ← map_add, neg_add_cancel, map_zero, zero_smul])
  simp only [smulCommutatorAlong_apply_apply, LinearMap.neg_apply, hD, hφ]
  abel

/-- Subtraction of scalars in `smulCommutatorAlong` when `B` is a commutative ring. -/
theorem smulCommutatorAlong_sub (φ : B →+* A) (b₁ b₂ : B) :
    smulCommutatorAlong R φ (b₁ - b₂) =
      (smulCommutatorAlong R φ b₁ - smulCommutatorAlong R φ b₂ :
        Module.End R (M →ₗ[R] N)) := by
  rw [sub_eq_add_neg, smulCommutatorAlong_add, smulCommutatorAlong_neg, ← sub_eq_add_neg]

end SmulCommutatorAlongNeg

/-! ### Iterated twisted commutators and alternating subset expansions -/

section IterSmulCommutatorAlong

variable (R : Type*) {B A M N : Type*} [CommSemiring R] [CommSemiring B] [CommSemiring A]
  [Algebra R B] [Algebra R A]
  [AddCommMonoid M] [Module B M] [Module R M] [IsScalarTower R B M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- The list-indexed iterated twisted scalar commutator along `φ : B →+* A`, defined as the product
of `smulCommutatorAlong R φ b` for `b ∈ bs` in `Module.End R (M →ₗ[R] N)`. -/
def iterSmulCommutatorAlong (φ : B →+* A) (bs : List B) : Module.End R (M →ₗ[R] N) :=
  (bs.map (smulCommutatorAlong R φ)).prod

/-- The `Fin k`-indexed iterated twisted scalar commutator along `φ : B →+* A`, defined as the
product of `smulCommutatorAlong R φ (f i)` for `i : Fin k` in `Module.End R (M →ₗ[R] N)`. -/
def iterSmulCommutatorAlongFin (φ : B →+* A) (k : ℕ) (f : Fin k → B) :
    Module.End R (M →ₗ[R] N) :=
  (List.ofFn fun i ↦ smulCommutatorAlong R φ (f i)).prod

variable {R}

/-- Definitional unfolding of `iterSmulCommutatorAlong` as a list product of endomorphisms. -/
theorem iterSmulCommutatorAlong_def (φ : B →+* A) (bs : List B) :
    iterSmulCommutatorAlong R φ bs =
      (bs.map (smulCommutatorAlong R φ : B → Module.End R (M →ₗ[R] N))).prod :=
  (rfl)

/-- Definitional unfolding of `iterSmulCommutatorAlongFin` as an `ofFn` product of endomorphisms. -/
theorem iterSmulCommutatorAlongFin_def (φ : B →+* A) (k : ℕ) (f : Fin k → B) :
    iterSmulCommutatorAlongFin R φ k f =
      (List.ofFn fun i ↦ (smulCommutatorAlong R φ (f i) : Module.End R (M →ₗ[R] N))).prod :=
  (rfl)

@[simp, grind =]
theorem iterSmulCommutatorAlong_nil (φ : B →+* A) :
    iterSmulCommutatorAlong R φ ([] : List B) = (1 : Module.End R (M →ₗ[R] N)) := by
  simp [iterSmulCommutatorAlong]

@[simp, grind =]
theorem iterSmulCommutatorAlong_cons (φ : B →+* A) (b : B) (bs : List B) :
    iterSmulCommutatorAlong R φ (b :: bs) =
      (smulCommutatorAlong R φ b * iterSmulCommutatorAlong R φ bs :
        Module.End R (M →ₗ[R] N)) := by
  simp [iterSmulCommutatorAlong]

/-- Evaluation of `iterSmulCommutatorAlong` on a singleton list `[b]`. -/
theorem iterSmulCommutatorAlong_singleton (φ : B →+* A) (b : B) :
    iterSmulCommutatorAlong R φ [b] =
      (smulCommutatorAlong R φ b : Module.End R (M →ₗ[R] N)) := by
  simp

@[simp, grind =]
theorem iterSmulCommutatorAlong_append (φ : B →+* A) (as bs : List B) :
    iterSmulCommutatorAlong R φ (as ++ bs) =
      (iterSmulCommutatorAlong R φ as * iterSmulCommutatorAlong R φ bs :
        Module.End R (M →ₗ[R] N)) := by
  simp [iterSmulCommutatorAlong]

@[simp, grind =]
theorem iterSmulCommutatorAlongFin_zero (φ : B →+* A) (f : Fin 0 → B) :
    iterSmulCommutatorAlongFin R φ 0 f = (1 : Module.End R (M →ₗ[R] N)) := by
  simp [iterSmulCommutatorAlongFin]

@[simp, grind =]
theorem iterSmulCommutatorAlongFin_succ (φ : B →+* A) (k : ℕ) (f : Fin (k + 1) → B) :
    iterSmulCommutatorAlongFin R φ (k + 1) f =
      (smulCommutatorAlong R φ (f 0) * iterSmulCommutatorAlongFin R φ k (Fin.tail f) :
        Module.End R (M →ₗ[R] N)) := by
  simp [iterSmulCommutatorAlongFin, List.ofFn_succ, Fin.tail]

/-- Equivalence between `iterSmulCommutatorAlongFin` and `iterSmulCommutatorAlong` on
`List.ofFn f`. -/
theorem iterSmulCommutatorAlongFin_eq_iterSmulCommutatorAlong (φ : B →+* A) (k : ℕ)
    (f : Fin k → B) :
    (iterSmulCommutatorAlongFin R φ k f : Module.End R (M →ₗ[R] N)) =
      iterSmulCommutatorAlong R φ (List.ofFn f) := by
  simp [iterSmulCommutatorAlongFin, iterSmulCommutatorAlong, Function.comp_def]

/-- Every single `smulCommutatorAlong R φ b` commutes with `iterSmulCommutatorAlong R φ bs`. -/
theorem commute_smulCommutatorAlong_iter (φ : B →+* A) (b : B) (bs : List B) :
    Commute (smulCommutatorAlong R φ b : Module.End R (M →ₗ[R] N))
      (iterSmulCommutatorAlong R φ bs) :=
  Commute.list_prod_right _ _ fun _ hc ↦ by
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hc
    exact commute_smulCommutatorAlong φ b c

/-- Permutation invariance of `iterSmulCommutatorAlong`: if `as.Perm bs`, then the iterated twisted
commutators along `as` and `bs` coincide. -/
theorem iterSmulCommutatorAlong_perm (φ : B →+* A) {as bs : List B} (h : as.Perm bs) :
    (iterSmulCommutatorAlong R φ as : Module.End R (M →ₗ[R] N)) =
      iterSmulCommutatorAlong R φ bs := by
  induction h with
  | nil => rfl
  | cons c _ ih => simp [ih]
  | swap b₁ b₂ l =>
    simp only [iterSmulCommutatorAlong_cons, ← mul_assoc,
      (commute_smulCommutatorAlong φ b₂ b₁).eq]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Permutation invariance of `iterSmulCommutatorAlongFin` under `σ : Equiv.Perm (Fin k)`. -/
theorem iterSmulCommutatorAlongFin_comp_perm (φ : B →+* A) (k : ℕ) (f : Fin k → B)
    (σ : Equiv.Perm (Fin k)) :
    (iterSmulCommutatorAlongFin R φ k (f ∘ σ) : Module.End R (M →ₗ[R] N)) =
      iterSmulCommutatorAlongFin R φ k f := by
  rw [iterSmulCommutatorAlongFin_eq_iterSmulCommutatorAlong,
    iterSmulCommutatorAlongFin_eq_iterSmulCommutatorAlong]
  exact iterSmulCommutatorAlong_perm φ (σ.ofFn_comp_perm f)

end IterSmulCommutatorAlong

section IterSmulCommutatorAlongId

variable {R A M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]

@[simp, grind =]
theorem iterSmulCommutatorAlong_id (as : List A) :
    iterSmulCommutatorAlong R (RingHom.id A) as =
      (as.map (smulCommutator R : A → Module.End R (M →ₗ[R] N))).prod := by
  rw [iterSmulCommutatorAlong_def]
  exact congrArg List.prod (List.map_congr_left fun a _ ↦ smulCommutatorAlong_id a)

@[simp, grind =]
theorem iterSmulCommutatorAlongFin_id (k : ℕ) (f : Fin k → A) :
    iterSmulCommutatorAlongFin R (RingHom.id A) k f =
      (List.ofFn fun i ↦ (smulCommutator R (f i) : Module.End R (M →ₗ[R] N))).prod := by
  simp [iterSmulCommutatorAlongFin_def]

end IterSmulCommutatorAlongId

section SubsetExpansionAlong

variable {R B A M N : Type*} [CommSemiring R] [CommSemiring B] [CommRing A]
  [Algebra R B] [Algebra R A]
  [AddCommMonoid M] [Module B M] [Module R M] [IsScalarTower R B M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- Alternating subset expansion for `iterSmulCommutatorAlong` along a duplicate-free list `l`
mapped by `f : ι → B`, when the target algebra `A` is a commutative ring. -/
theorem iterSmulCommutatorAlong_map_apply_eq_sum_powerset
    {ι : Type*} [DecidableEq ι] (φ : B →+* A) (D : M →ₗ[R] N) (f : ι → B)
    {l : List ι} (hl : l.Nodup) (x : M) :
    iterSmulCommutatorAlong R φ (l.map f) D x =
      ∑ S ∈ l.toFinset.powerset,
        ((-1 : A) ^ S.card * φ (∏ i ∈ S, f i)) • D ((∏ i ∈ l.toFinset \ S, f i) • x) := by
  induction l generalizing x with
  | nil => simp
  | cons a as ih =>
    obtain ⟨ha, has⟩ := List.nodup_cons.mp hl
    have ha_fin : a ∉ as.toFinset := by simpa using ha
    rw [List.map_cons, iterSmulCommutatorAlong_cons, mul_apply_eq_comp,
      smulCommutatorAlong_apply_apply, ih has (f a • x), ih has x,
      List.toFinset_cons, Finset.powerset_insert]
    have hdisj :
        Disjoint as.toFinset.powerset (Finset.image (insert a) as.toFinset.powerset) := by
      rw [Finset.disjoint_left]
      intro S hS himg
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp himg
      exact ha_fin (Finset.mem_powerset.mp hS (Finset.mem_insert_self a T))
    rw [Finset.sum_union hdisj, Finset.sum_image (by
      intro S₁ hS₁ S₂ hS₂ heq
      have ha₁ : a ∉ S₁ := fun h ↦ ha_fin (Finset.mem_powerset.mp hS₁ h)
      have ha₂ : a ∉ S₂ := fun h ↦ ha_fin (Finset.mem_powerset.mp hS₂ h)
      simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using
        congrArg (Finset.erase · a) heq)]
    rw [Finset.smul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      have haS : a ∉ S := fun h ↦ ha_fin (Finset.mem_powerset.mp hS h)
      congr 2
      rw [Finset.insert_sdiff_of_notMem _ haS, Finset.prod_insert (by simp [ha_fin]),
        mul_comm (f a), mul_smul]
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      have haS : a ∉ S := fun h ↦ ha_fin (Finset.mem_powerset.mp hS h)
      have hins_sdiff : insert a as.toFinset \ insert a S = as.toFinset \ S := by
        ext j
        simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
        exact ⟨fun ⟨h1, hne, hjS⟩ ↦ ⟨h1.resolve_left hne, hjS⟩,
          fun ⟨hj, hjS⟩ ↦ ⟨Or.inr hj, fun h ↦ ha_fin (h ▸ hj), hjS⟩⟩
      rw [hins_sdiff, Finset.card_insert_of_notMem haS, Finset.prod_insert haS, map_mul, pow_succ,
        ← neg_smul, ← mul_smul]
      congr 1
      ring

/-- Alternating subset expansion for `iterSmulCommutatorAlongFin` indexed by the subset `S` of
factors pulled outside `D`. -/
theorem iterSmulCommutatorAlongFin_apply_eq_sum_powerset
    (φ : B →+* A) (k : ℕ) (D : M →ₗ[R] N) (f : Fin k → B) (x : M) :
    iterSmulCommutatorAlongFin R φ k f D x =
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
        ((-1 : A) ^ S.card * φ (∏ i ∈ S, f i)) • D ((∏ i ∈ Sᶜ, f i) • x) := by
  rw [iterSmulCommutatorAlongFin_eq_iterSmulCommutatorAlong, List.ofFn_eq_map,
    iterSmulCommutatorAlong_map_apply_eq_sum_powerset φ D f (List.nodup_finRange k) x]
  simp only [List.toFinset_finRange]
  rfl

/-- Complementary alternating subset expansion for `iterSmulCommutatorAlongFin` indexed by the
subset `S` of factors acting inside `D`. -/
theorem iterSmulCommutatorAlongFin_apply_eq_sum_powerset_compl
    (φ : B →+* A) (k : ℕ) (D : M →ₗ[R] N) (f : Fin k → B) (x : M) :
    iterSmulCommutatorAlongFin R φ k f D x =
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
        ((-1 : A) ^ Sᶜ.card * φ (∏ i ∈ Sᶜ, f i)) • D ((∏ i ∈ S, f i) • x) := by
  rw [iterSmulCommutatorAlongFin_apply_eq_sum_powerset]
  refine Finset.sum_bij (fun S _ ↦ Sᶜ)
    (fun S _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ Sᶜ))
    (fun S₁ _ S₂ _ h ↦ compl_inj_iff.mp h)
    (fun S _ ↦ ⟨Sᶜ, Finset.mem_powerset.mpr (Finset.subset_univ Sᶜ), compl_compl S⟩)
    fun S _ ↦ by rw [compl_compl]

end SubsetExpansionAlong

section SubsetExpansionUntwisted

variable {R A M N : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- Untwisted alternating subset expansion for a `k`-fold product of `TauCeti.smulCommutator`. -/
theorem list_prod_smulCommutator_apply_eq_sum_powerset
    (k : ℕ) (D : M →ₗ[R] N) (f : Fin k → A) (x : M) :
    (List.ofFn fun i ↦ smulCommutator R (f i)).prod D x =
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
        ((-1 : A) ^ S.card * ∏ i ∈ S, f i) • D ((∏ i ∈ Sᶜ, f i) • x) := by
  simpa [← iterSmulCommutatorAlongFin_id] using
    iterSmulCommutatorAlongFin_apply_eq_sum_powerset (RingHom.id A) k D f x

/-- Complementary untwisted alternating subset expansion for a `k`-fold product of
`TauCeti.smulCommutator`. -/
theorem list_prod_smulCommutator_apply_eq_sum_powerset_compl
    (k : ℕ) (D : M →ₗ[R] N) (f : Fin k → A) (x : M) :
    (List.ofFn fun i ↦ smulCommutator R (f i)).prod D x =
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
        ((-1 : A) ^ Sᶜ.card * ∏ i ∈ Sᶜ, f i) • D ((∏ i ∈ S, f i) • x) := by
  simpa [← iterSmulCommutatorAlongFin_id] using
    iterSmulCommutatorAlongFin_apply_eq_sum_powerset_compl (RingHom.id A) k D f x

/-- Alternating subset expansion for `TauCeti.commutatorSymbol` of an operator of order at most
`k`. -/
theorem commutatorSymbol_apply_eq_sum_powerset
    (k : ℕ) (D : differentialOperators R A M N k) (f : Fin k → A) (x : M) :
    commutatorSymbol R A M N k D f x =
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
        ((-1 : A) ^ S.card * ∏ i ∈ S, f i) • (D : M →ₗ[R] N) ((∏ i ∈ Sᶜ, f i) • x) := by
  rw [commutatorSymbol_apply_apply, list_prod_smulCommutator_apply_eq_sum_powerset]

/-- Complementary alternating subset expansion for `TauCeti.commutatorSymbol` of an operator of
order at most `k`. -/
theorem commutatorSymbol_apply_eq_sum_powerset_compl
    (k : ℕ) (D : differentialOperators R A M N k) (f : Fin k → A) (x : M) :
    commutatorSymbol R A M N k D f x =
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
        ((-1 : A) ^ Sᶜ.card * ∏ i ∈ Sᶜ, f i) • (D : M →ₗ[R] N) ((∏ i ∈ S, f i) • x) := by
  rw [commutatorSymbol_apply_apply, list_prod_smulCommutator_apply_eq_sum_powerset_compl]

end SubsetExpansionUntwisted

end DifferentialOperator
