module

public import PaperLib.Algebra.LieSuperalgebra.Basic

/-!
# Supertriple Systems, Lie Supertriple Systems, and Bol Superalgebras

Foundational definitions, Lie superalgebra bridges, substructures, ideals, centers, and bundled
homomorphisms and automorphisms for internally `ZMod 2`-graded supertriple systems, Lie
supertriple systems, and Bol superalgebras over commutative rings.

## Main declarations

- `Superalgebra.IsSupertripleSystem`, `Superalgebra.IsLieSupertripleSystem`: graded ternary
  systems satisfying left graded skew-symmetry, the cyclic super ternary Jacobi identity, and the
  super ternary Nambu derivation identity.
- `LieSuperalgebra.lieTripleMap`, `LieSuperalgebra.isLieSupertripleSystem`: the canonical Lie
  supertriple system `(x, y, z) ↦ [[x, y], z]` on any Lie superalgebra.
- `Superalgebra.BolSuperalgebra`, `Superalgebra.BolSuperalgebra.toIsLieSupertripleSystem`,
  `Superalgebra.BolSuperalgebra.ofIsLieSupertripleSystem`,
  `Superalgebra.BolSuperalgebra.ofIsLieSupertripleSystemZeroMul`,
  `LieSuperalgebra.toBolSuperalgebra`: Bol superalgebras and canonical constructions.
- `Superalgebra.BolSuperalgebra.IsSubsuperalgebra`,
  `Superalgebra.BolSuperalgebra.IsInvariantSubsuperalgebra`,
  `Superalgebra.BolSuperalgebra.IsIdeal`, `Superalgebra.BolSuperalgebra.centerSubmodule`,
  `Superalgebra.BolSuperalgebra.isIdeal_centerSubmodule`: graded substructures, ideals, and center.
- `Superalgebra.BolSuperalgebra.BolSuperalgebraHom`,
  `Superalgebra.BolSuperalgebra.BolSuperalgebraEquiv`: bundled even morphisms and automorphisms of
  Bol superalgebras.
-/

public section

namespace Superalgebra

private lemma bol_units_smul_map {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma bol_units_smul_apply {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommGroup N] [Module R N] (u : ℤˣ) (f : M →ₗ[R] N) (x : M) : (u • f) x = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-! ### Supertriple systems and Lie supertriple systems -/

section SupertripleSystem
variable {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B]

/-- An `R`-trilinear map `triple : B →ₗ[R] B →ₗ[R] B →ₗ[R] B` on a `ZMod 2`-graded `R`-module
`(B, ℬ)` defines a *supertriple system* if it preserves total parity, is super-skew-symmetric in
its first two arguments, and satisfies the cyclic super ternary Jacobi identity on homogeneous
elements. -/
@[expose] def IsSupertripleSystem (ℬ : ZMod 2 → Submodule R B)
    (triple : B →ₗ[R] B →ₗ[R] B →ₗ[R] B) : Prop :=
  (∀ ⦃i j k : ZMod 2⦄ ⦃x y z : B⦄,
    x ∈ ℬ i → y ∈ ℬ j → z ∈ ℬ k → triple x y z ∈ ℬ (i + j + k)) ∧
  (∀ ⦃i j : ZMod 2⦄ ⦃x y : B⦄ (z : B),
    x ∈ ℬ i → y ∈ ℬ j → triple x y z = -(koszulSign i j • triple y x z)) ∧
  (∀ ⦃i j k : ZMod 2⦄ ⦃x y z : B⦄,
    x ∈ ℬ i → y ∈ ℬ j → z ∈ ℬ k →
      triple x y z + koszulSign i (j + k) • triple y z x +
        koszulSign k (i + j) • triple z x y = 0)

theorem isSupertripleSystem_def (ℬ : ZMod 2 → Submodule R B)
    (triple : B →ₗ[R] B →ₗ[R] B →ₗ[R] B) :
    IsSupertripleSystem ℬ triple =
      ((∀ ⦃i j k : ZMod 2⦄ ⦃x y z : B⦄,
        x ∈ ℬ i → y ∈ ℬ j → z ∈ ℬ k → triple x y z ∈ ℬ (i + j + k)) ∧
      (∀ ⦃i j : ZMod 2⦄ ⦃x y : B⦄ (z : B),
        x ∈ ℬ i → y ∈ ℬ j → triple x y z = -(koszulSign i j • triple y x z)) ∧
      (∀ ⦃i j k : ZMod 2⦄ ⦃x y z : B⦄,
        x ∈ ℬ i → y ∈ ℬ j → z ∈ ℬ k →
          triple x y z + koszulSign i (j + k) • triple y z x +
            koszulSign k (i + j) • triple z x y = 0)) := rfl

@[simp, grind =] theorem isSupertripleSystem_iff {ℬ : ZMod 2 → Submodule R B}
    {triple : B →ₗ[R] B →ₗ[R] B →ₗ[R] B} :
    IsSupertripleSystem ℬ triple ↔
      (∀ ⦃i j k : ZMod 2⦄ ⦃x y z : B⦄,
        x ∈ ℬ i → y ∈ ℬ j → z ∈ ℬ k → triple x y z ∈ ℬ (i + j + k)) ∧
      (∀ ⦃i j : ZMod 2⦄ ⦃x y : B⦄ (z : B),
        x ∈ ℬ i → y ∈ ℬ j → triple x y z = -(koszulSign i j • triple y x z)) ∧
      (∀ ⦃i j k : ZMod 2⦄ ⦃x y z : B⦄,
        x ∈ ℬ i → y ∈ ℬ j → z ∈ ℬ k →
          triple x y z + koszulSign i (j + k) • triple y z x +
            koszulSign k (i + j) • triple z x y = 0) := Iff.rfl

/-- A supertriple system `(B, ℬ, triple)` is a *Lie supertriple system* if it additionally
satisfies the super ternary Nambu identity on homogeneous elements. -/
@[expose] def IsLieSupertripleSystem (ℬ : ZMod 2 → Submodule R B)
    (triple : B →ₗ[R] B →ₗ[R] B →ₗ[R] B) : Prop :=
  IsSupertripleSystem ℬ triple ∧
  (∀ ⦃i j k l : ZMod 2⦄ ⦃x y u v : B⦄ (w : B),
    x ∈ ℬ i → y ∈ ℬ j → u ∈ ℬ k → v ∈ ℬ l →
      triple x y (triple u v w) =
        triple (triple x y u) v w + koszulSign k (i + j) • triple u (triple x y v) w +
          koszulSign (i + j) (k + l) • triple u v (triple x y w))

theorem isLieSupertripleSystem_def (ℬ : ZMod 2 → Submodule R B)
    (triple : B →ₗ[R] B →ₗ[R] B →ₗ[R] B) :
    IsLieSupertripleSystem ℬ triple =
      (IsSupertripleSystem ℬ triple ∧
      (∀ ⦃i j k l : ZMod 2⦄ ⦃x y u v : B⦄ (w : B),
        x ∈ ℬ i → y ∈ ℬ j → u ∈ ℬ k → v ∈ ℬ l →
          triple x y (triple u v w) =
            triple (triple x y u) v w + koszulSign k (i + j) • triple u (triple x y v) w +
              koszulSign (i + j) (k + l) • triple u v (triple x y w))) := rfl

@[simp, grind =] theorem isLieSupertripleSystem_iff {ℬ : ZMod 2 → Submodule R B}
    {triple : B →ₗ[R] B →ₗ[R] B →ₗ[R] B} :
    IsLieSupertripleSystem ℬ triple ↔
      IsSupertripleSystem ℬ triple ∧
      (∀ ⦃i j k l : ZMod 2⦄ ⦃x y u v : B⦄ (w : B),
        x ∈ ℬ i → y ∈ ℬ j → u ∈ ℬ k → v ∈ ℬ l →
          triple x y (triple u v w) =
            triple (triple x y u) v w + koszulSign k (i + j) • triple u (triple x y v) w +
              koszulSign (i + j) (k + l) • triple u v (triple x y w)) := Iff.rfl

/-- The zero trilinear map defines a Lie supertriple system on any `ZMod 2`-graded `R`-module. -/
theorem isLieSupertripleSystem_zero (ℬ : ZMod 2 → Submodule R B) :
    IsLieSupertripleSystem ℬ (0 : B →ₗ[R] B →ₗ[R] B →ₗ[R] B) :=
  ⟨⟨fun _ _ _ _ _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ _ ↦ by simp,
    fun _ _ _ _ _ _ _ _ _ ↦ by simp⟩, fun _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by simp⟩

end SupertripleSystem

end Superalgebra

namespace LieSuperalgebra

open Superalgebra

section LieTriple
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- The canonical trilinear map `(x, y, z) ↦ [[x, y], z]` on a Lie superalgebra `(L, ℒ)`. -/
@[expose] def lieTripleMap : L →ₗ[R] L →ₗ[R] L →ₗ[R] L :=
  LinearMap.mk₂ R (fun x y ↦ bracket ℒ (bracket ℒ x y))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

/-- Definitional unfolding of `LieSuperalgebra.lieTripleMap`. -/
theorem lieTripleMap_def :
    lieTripleMap ℒ = LinearMap.mk₂ R (fun x y ↦ bracket ℒ (bracket ℒ x y))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) :=
  rfl

/-- Evaluation of `LieSuperalgebra.lieTripleMap ℒ x y z` as `[[x, y], z]`. -/
@[simp, grind =] theorem lieTripleMap_apply (x y z : L) :
    lieTripleMap ℒ x y z = bracket ℒ (bracket ℒ x y) z := rfl

private lemma ad_hom_bracket {d p : ZMod 2} {a b : L} (ha : a ∈ ℒ d) (hb : b ∈ ℒ p) (w : L) :
    bracket ℒ a (bracket ℒ b w) =
      bracket ℒ (bracket ℒ a b) w + koszulSign d p • bracket ℒ b (bracket ℒ a w) :=
  bracket_jacobi w ha hb

/-- Every Lie superalgebra `(L, ℒ)` forms a Lie supertriple system under
`(x, y, z) ↦ [[x, y], z]`. -/
theorem isLieSupertripleSystem : IsLieSupertripleSystem ℒ (lieTripleMap ℒ) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro _ _ _ _ _ _ hx hy hz
    exact bracket_mem_grading (bracket_mem_grading hx hy) hz
  · intro _ _ _ _ z hx hy
    simp only [lieTripleMap_apply]
    rw [bracket_skew hx hy, map_neg, bol_units_smul_map, LinearMap.neg_apply,
      bol_units_smul_apply]
  · intro i j k x y z hx hy hz
    simp only [lieTripleMap_apply]
    have h1 := bracket_bracket_left ℒ z hx hy
    have h2 : bracket ℒ x (bracket ℒ y z) =
        -(koszulSign i (j + k) • bracket ℒ (bracket ℒ y z) x) :=
      bracket_skew hx (bracket_mem_grading hy hz)
    have h3 : koszulSign i j • bracket ℒ y (bracket ℒ x z) =
        koszulSign k (i + j) • bracket ℒ (bracket ℒ z x) y := by
      rw [bracket_skew hx hz, map_neg, bol_units_smul_map, smul_neg, smul_smul,
        bracket_skew hy (bracket_mem_grading hz hx), smul_neg, neg_neg, smul_smul]
      have hs : koszulSign i j * koszulSign i k * koszulSign j (k + i) = koszulSign k (i + j) := by
        rcases eq_zero_or_eq_one i with rfl | rfl <;>
          rcases eq_zero_or_eq_one j with rfl | rfl <;>
          rcases eq_zero_or_eq_one k with rfl | rfl <;> decide
      rw [hs]
    rw [h1, h2, h3]
    abel
  · intro i j k l x y u v w hx hy hu hv
    simp only [lieTripleMap_apply]
    have hxy : bracket ℒ x y ∈ ℒ (i + j) := bracket_mem_grading hx hy
    have huv : bracket ℒ u v ∈ ℒ (k + l) := bracket_mem_grading hu hv
    rw [ad_hom_bracket ℒ hxy huv w, ad_hom_bracket ℒ hxy hu v]
    simp only [map_add, LinearMap.add_apply, bol_units_smul_map, bol_units_smul_apply,
      koszulSign_comm (i + j) k]

end LieTriple

end LieSuperalgebra

namespace Superalgebra

/-! ### Bol superalgebras -/

/-- A *Bol superalgebra* structure over a commutative ring `R` on an internally `ZMod 2`-graded
`R`-module `(B, ℬ)` consists of an `R`-bilinear multiplication `mul` and an `R`-trilinear product
`triple` preserving the `ZMod 2`-grading and satisfying `(BS_1)`–`(BS_5)`. -/
structure BolSuperalgebra (R : Type*) {B : Type*} [CommRing R] [AddCommGroup B] [Module R B]
    (ℬ : ZMod 2 → Submodule R B) [DirectSum.Decomposition ℬ] where
  /-- The `R`-bilinear binary product `x · y`. -/
  mul : B →ₗ[R] B →ₗ[R] B
  /-- The `R`-trilinear ternary bracket `[x, y, z]`. -/
  triple : B →ₗ[R] B →ₗ[R] B →ₗ[R] B
  /-- Parity preservation for `mul`: `ℬ i · ℬ j ⊆ ℬ (i + j)`. -/
  mul_mem_grading :
    ∀ ⦃i j : ZMod 2⦄ ⦃x y : B⦄, x ∈ ℬ i → y ∈ ℬ j → mul x y ∈ ℬ (i + j)
  /-- Parity preservation for `triple`: `[ℬ i, ℬ j, ℬ k] ⊆ ℬ (i + j + k)`. -/
  triple_mem_grading :
    ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : B⦄,
      x ∈ ℬ i → y ∈ ℬ j → z ∈ ℬ k → triple x y z ∈ ℬ (i + j + k)
  /-- `(BS_1)`: Graded skew-symmetry of `mul`: `x · y = -((-1)^{i j} • (y · x))`. -/
  mul_skew :
    ∀ ⦃i j : ZMod 2⦄ ⦃x y : B⦄, x ∈ ℬ i → y ∈ ℬ j → mul x y = -(koszulSign i j • mul y x)
  /-- `(BS_2)`: Left graded skew-symmetry of `triple`: `[x, y, z] = -((-1)^{i j} • [y, x, z])`. -/
  triple_skew_left :
    ∀ ⦃i j : ZMod 2⦄ ⦃x y : B⦄ (z : B),
      x ∈ ℬ i → y ∈ ℬ j → triple x y z = -(koszulSign i j • triple y x z)
  /-- `(BS_3)`: Cyclic super ternary Jacobi identity. -/
  triple_jacobi_cyclic :
    ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : B⦄,
      x ∈ ℬ i → y ∈ ℬ j → z ∈ ℬ k →
        triple x y z + koszulSign i (j + k) • triple y z x +
          koszulSign k (i + j) • triple z x y = 0
  /-- `(BS_4)`: Super ternary Nambu identity. -/
  triple_nambu :
    ∀ ⦃i j k l : ZMod 2⦄ ⦃x y u v : B⦄ (w : B),
      x ∈ ℬ i → y ∈ ℬ j → u ∈ ℬ k → v ∈ ℬ l →
        triple x y (triple u v w) =
          triple (triple x y u) v w + koszulSign k (i + j) • triple u (triple x y v) w +
            koszulSign (i + j) (k + l) • triple u v (triple x y w)
  /-- `(BS_5)`: Pseudo-superderivation compatibility between `triple` and `mul`. -/
  triple_mul :
    ∀ ⦃i j k l : ZMod 2⦄ ⦃x y u v : B⦄,
      x ∈ ℬ i → y ∈ ℬ j → u ∈ ℬ k → v ∈ ℬ l →
        triple x y (mul u v) =
          koszulSign k (i + j) • mul u (triple x y v) + mul (triple x y u) v +
            koszulSign (i + j) (k + l) • triple u v (mul x y) + mul (mul x y) (mul u v)

namespace BolSuperalgebra

section CoreAPI
variable {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B]
variable {ℬ : ZMod 2 → Submodule R B} [DirectSum.Decomposition ℬ]

/-- Underlying Lie supertriple system of a Bol superalgebra. -/
theorem toIsLieSupertripleSystem (bs : BolSuperalgebra R ℬ) :
    IsLieSupertripleSystem ℬ bs.triple :=
  ⟨⟨bs.triple_mem_grading, bs.triple_skew_left, bs.triple_jacobi_cyclic⟩, bs.triple_nambu⟩

/-- Equivalence characterization: a Lie supertriple system `(ℬ, triple)` equipped with an even
super-anticommutative binary map `mul` satisfying `(BS_5)` forms a Bol superalgebra. -/
@[expose] def ofIsLieSupertripleSystem {triple : B →ₗ[R] B →ₗ[R] B →ₗ[R] B}
    (ht : IsLieSupertripleSystem ℬ triple) (mul : B →ₗ[R] B →ₗ[R] B)
    (hmul_mem : ∀ ⦃i j : ZMod 2⦄ ⦃x y : B⦄, x ∈ ℬ i → y ∈ ℬ j → mul x y ∈ ℬ (i + j))
    (hmul_skew :
      ∀ ⦃i j : ZMod 2⦄ ⦃x y : B⦄, x ∈ ℬ i → y ∈ ℬ j → mul x y = -(koszulSign i j • mul y x))
    (hmul_triple :
      ∀ ⦃i j k l : ZMod 2⦄ ⦃x y u v : B⦄,
        x ∈ ℬ i → y ∈ ℬ j → u ∈ ℬ k → v ∈ ℬ l →
          triple x y (mul u v) =
            koszulSign k (i + j) • mul u (triple x y v) + mul (triple x y u) v +
              koszulSign (i + j) (k + l) • triple u v (mul x y) + mul (mul x y) (mul u v)) :
    BolSuperalgebra R ℬ where
  mul := mul
  triple := triple
  mul_mem_grading := hmul_mem
  triple_mem_grading := ht.1.1
  mul_skew := hmul_skew
  triple_skew_left := ht.1.2.1
  triple_jacobi_cyclic := ht.1.2.2
  triple_nambu := ht.2
  triple_mul := hmul_triple

/-- Every Lie supertriple system becomes a Bol superalgebra with zero binary product. -/
@[expose] def ofIsLieSupertripleSystemZeroMul {triple : B →ₗ[R] B →ₗ[R] B →ₗ[R] B}
    (ht : IsLieSupertripleSystem ℬ triple) : BolSuperalgebra R ℬ :=
  ofIsLieSupertripleSystem ht 0
    (fun _ _ _ _ _ _ ↦ by simp)
    (fun _ _ _ _ _ _ ↦ by simp)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ by simp)

/-- The trivial (abelian) Bol superalgebra with zero binary and ternary operations. -/
@[expose] def abelian : BolSuperalgebra R ℬ :=
  ofIsLieSupertripleSystemZeroMul (isLieSupertripleSystem_zero ℬ)

@[simp, grind =] theorem abelian_mul : (abelian (R := R) (ℬ := ℬ)).mul = 0 := rfl

@[simp, grind =] theorem abelian_triple : (abelian (R := R) (ℬ := ℬ)).triple = 0 := rfl

/-- Right graded skew-symmetry of `mul`: `x · y = 0 ↔ y · x = 0` on homogeneous elements. -/
theorem mul_eq_zero_comm_of_mem (bs : BolSuperalgebra R ℬ) {i j : ZMod 2} {x y : B}
    (hx : x ∈ ℬ i) (hy : y ∈ ℬ j) : bs.mul x y = 0 ↔ bs.mul y x = 0 :=
  ⟨fun h ↦ by rw [bs.mul_skew hy hx, h, smul_zero, neg_zero],
   fun h ↦ by rw [bs.mul_skew hx hy, h, smul_zero, neg_zero]⟩

/-! ### Subsuperalgebras, invariant subsuperalgebras, ideals, and center -/

/-- A graded submodule `H ≤ B` is a *subsuperalgebra* of `bs` if it is closed under `bs.mul` and
`bs.triple`. -/
@[expose] def IsSubsuperalgebra (bs : BolSuperalgebra R ℬ) (H : Submodule R B) : Prop :=
  IsGradedSubmodule ℬ H ∧
    (∀ x ∈ H, ∀ y ∈ H, bs.mul x y ∈ H) ∧
    (∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, bs.triple x y z ∈ H)

theorem isSubsuperalgebra_def (bs : BolSuperalgebra R ℬ) (H : Submodule R B) :
    bs.IsSubsuperalgebra H =
      (IsGradedSubmodule ℬ H ∧
        (∀ x ∈ H, ∀ y ∈ H, bs.mul x y ∈ H) ∧
        (∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, bs.triple x y z ∈ H)) := rfl

@[simp, grind =] theorem isSubsuperalgebra_iff (bs : BolSuperalgebra R ℬ) {H : Submodule R B} :
    bs.IsSubsuperalgebra H ↔
      IsGradedSubmodule ℬ H ∧
        (∀ x ∈ H, ∀ y ∈ H, bs.mul x y ∈ H) ∧
        (∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, bs.triple x y z ∈ H) := Iff.rfl

/-- A subsuperalgebra `H` of `bs` is an *invariant subsuperalgebra* if `[B, B, H] ⊆ H`. -/
@[expose] def IsInvariantSubsuperalgebra (bs : BolSuperalgebra R ℬ) (H : Submodule R B) : Prop :=
  bs.IsSubsuperalgebra H ∧ ∀ x : B, ∀ y : B, ∀ h ∈ H, bs.triple x y h ∈ H

theorem isInvariantSubsuperalgebra_def (bs : BolSuperalgebra R ℬ) (H : Submodule R B) :
    bs.IsInvariantSubsuperalgebra H =
      (bs.IsSubsuperalgebra H ∧ ∀ x : B, ∀ y : B, ∀ h ∈ H, bs.triple x y h ∈ H) := rfl

@[simp, grind =] theorem isInvariantSubsuperalgebra_iff (bs : BolSuperalgebra R ℬ)
    {H : Submodule R B} :
    bs.IsInvariantSubsuperalgebra H ↔
      bs.IsSubsuperalgebra H ∧ ∀ x : B, ∀ y : B, ∀ h ∈ H, bs.triple x y h ∈ H := Iff.rfl

/-- A graded submodule `H ≤ B` is a two-sided *ideal* of `bs` if `B · H ⊆ H`, `[B, B, H] ⊆ H`, and
`[B, H, B] ⊆ H` (from which `H · B ⊆ H` and `[H, B, B] ⊆ H` follow by graded skew-symmetry). -/
@[expose] def IsIdeal (bs : BolSuperalgebra R ℬ) (H : Submodule R B) : Prop :=
  IsGradedSubmodule ℬ H ∧
    (∀ x : B, ∀ h ∈ H, bs.mul x h ∈ H) ∧
    (∀ x : B, ∀ y : B, ∀ h ∈ H, bs.triple x y h ∈ H) ∧
    (∀ x : B, ∀ h ∈ H, ∀ y : B, bs.triple x h y ∈ H)

theorem isIdeal_def (bs : BolSuperalgebra R ℬ) (H : Submodule R B) :
    bs.IsIdeal H =
      (IsGradedSubmodule ℬ H ∧
        (∀ x : B, ∀ h ∈ H, bs.mul x h ∈ H) ∧
        (∀ x : B, ∀ y : B, ∀ h ∈ H, bs.triple x y h ∈ H) ∧
        (∀ x : B, ∀ h ∈ H, ∀ y : B, bs.triple x h y ∈ H)) := rfl

@[simp, grind =] theorem isIdeal_iff (bs : BolSuperalgebra R ℬ) {H : Submodule R B} :
    bs.IsIdeal H ↔
      IsGradedSubmodule ℬ H ∧
        (∀ x : B, ∀ h ∈ H, bs.mul x h ∈ H) ∧
        (∀ x : B, ∀ y : B, ∀ h ∈ H, bs.triple x y h ∈ H) ∧
        (∀ x : B, ∀ h ∈ H, ∀ y : B, bs.triple x h y ∈ H) := Iff.rfl

/-- Every ideal of `bs` is an invariant subsuperalgebra. -/
theorem IsIdeal.toIsInvariantSubsuperalgebra {bs : BolSuperalgebra R ℬ} {H : Submodule R B}
    (hH : bs.IsIdeal H) : bs.IsInvariantSubsuperalgebra H :=
  ⟨⟨hH.1, fun x _ y hy ↦ hH.2.1 x y hy, fun x _ y _ z hz ↦ hH.2.2.1 x y z hz⟩, hH.2.2.1⟩

/-- Every ideal `H` satisfies `h · x ∈ H` for `h ∈ H` and `x : B`. -/
theorem IsIdeal.mul_right_mem {bs : BolSuperalgebra R ℬ} {H : Submodule R B}
    (hH : bs.IsIdeal H) {h : B} (hh : h ∈ H) (x : B) : bs.mul h x ∈ H := by
  have hhom : ∀ {i j : ZMod 2} {a b : B}, a ∈ ℬ i → b ∈ ℬ j → a ∈ H → bs.mul a b ∈ H :=
    fun {i j a b} ha hb haH ↦ by
      rw [bs.mul_skew ha hb, neg_mem_iff]
      let m : H := ⟨bs.mul b a, hH.2.1 b a haH⟩
      have hm : (Submodule.subtype H) (koszulSign i j • m) ∈ H :=
        Submodule.coe_mem (koszulSign i j • m)
      rwa [bol_units_smul_map (Submodule.subtype H)] at hm
  rw [← proj_zero_add_proj_one ℬ h, ← proj_zero_add_proj_one ℬ x]
  simp only [map_add, LinearMap.add_apply]
  refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_) <;>
    exact hhom (proj_mem ℬ _ _) (proj_mem ℬ _ _) (hH.1 _ h hh)

/-- Every ideal `H` satisfies `[h, x, y] ∈ H` for `h ∈ H` and `x, y : B`. -/
theorem IsIdeal.triple_left_mem {bs : BolSuperalgebra R ℬ} {H : Submodule R B}
    (hH : bs.IsIdeal H) {h : B} (hh : h ∈ H) (x y : B) : bs.triple h x y ∈ H := by
  have hhom : ∀ {i j : ZMod 2} {a b : B}, a ∈ ℬ i → b ∈ ℬ j → a ∈ H → bs.triple a b y ∈ H :=
    fun {i j a b} ha hb haH ↦ by
      rw [bs.triple_skew_left y ha hb, neg_mem_iff]
      let m : H := ⟨bs.triple b a y, hH.2.2.2 b a haH y⟩
      have hm : (Submodule.subtype H) (koszulSign i j • m) ∈ H :=
        Submodule.coe_mem (koszulSign i j • m)
      rwa [bol_units_smul_map (Submodule.subtype H)] at hm
  rw [← proj_zero_add_proj_one ℬ h, ← proj_zero_add_proj_one ℬ x]
  simp only [map_add, LinearMap.add_apply]
  refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_) <;>
    exact hhom (proj_mem ℬ _ _) (proj_mem ℬ _ _) (hH.1 _ h hh)

/-- The center `Z(B) = {x ∈ B | ∀ y z, x · y = 0 ∧ [x, y, z] = 0}` of a Bol superalgebra. -/
def centerSubmodule (bs : BolSuperalgebra R ℬ) : Submodule R B where
  carrier := {x : B | (∀ y : B, bs.mul x y = 0) ∧ (∀ y z : B, bs.triple x y z = 0)}
  zero_mem' := ⟨fun _ ↦ by simp, fun _ _ ↦ by simp⟩
  add_mem' {a b} ha hb :=
    ⟨fun y ↦ by rw [map_add, LinearMap.add_apply, ha.1 y, hb.1 y, add_zero],
     fun y z ↦ by rw [map_add, LinearMap.add_apply, LinearMap.add_apply, ha.2 y z, hb.2 y z,
       add_zero]⟩
  smul_mem' r {a} ha :=
    ⟨fun y ↦ by rw [map_smul, LinearMap.smul_apply, ha.1 y, smul_zero],
     fun y z ↦ by rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, ha.2 y z, smul_zero]⟩

@[simp, grind =] theorem mem_centerSubmodule_iff (bs : BolSuperalgebra R ℬ) {x : B} :
    x ∈ bs.centerSubmodule ↔ (∀ y : B, bs.mul x y = 0) ∧ (∀ y z : B, bs.triple x y z = 0) :=
  Iff.rfl

/-- The center `Z(B)` of any Bol superalgebra `B` is an ideal of `B`. -/
theorem isIdeal_centerSubmodule (bs : BolSuperalgebra R ℬ) : bs.IsIdeal bs.centerSubmodule := by
  have hx_mul_proj : ∀ {x : B}, x ∈ bs.centerSubmodule → ∀ (j : ZMod 2) (w : B),
      bs.mul (proj ℬ j x) w = 0 := by
    intro x hx j w
    have hhom : ∀ {k : ZMod 2} {u : B}, u ∈ ℬ k → bs.mul (proj ℬ j x) u = 0 := by
      intro k u hu
      have hsum : bs.mul (proj ℬ j x) u + bs.mul (proj ℬ (j + 1) x) u = 0 := by
        rcases eq_zero_or_eq_one j with rfl | rfl
        · rw [zero_add, ← LinearMap.add_apply, ← map_add, proj_zero_add_proj_one, hx.1 u]
        · have hj1 : (1 : ZMod 2) + 1 = 0 := by decide
          rw [hj1, add_comm, ← LinearMap.add_apply, ← map_add, proj_zero_add_proj_one, hx.1 u]
      have hp := congrArg (proj ℬ (j + k)) hsum
      have hne : (j + 1) + k ≠ j + k := by
        rcases eq_zero_or_eq_one j with rfl | rfl <;> rcases eq_zero_or_eq_one k with rfl | rfl <;>
          decide
      rw [map_add, map_zero,
        proj_of_mem_same ℬ (bs.mul_mem_grading (proj_mem ℬ j x) hu),
        proj_of_mem_ne ℬ (bs.mul_mem_grading (proj_mem ℬ (j + 1) x) hu) hne,
        add_zero] at hp
      exact hp
    rw [← proj_zero_add_proj_one ℬ w, map_add, hhom (proj_mem ℬ 0 w), hhom (proj_mem ℬ 1 w),
      add_zero]
  have hx_triple_proj : ∀ {x : B}, x ∈ bs.centerSubmodule → ∀ (j : ZMod 2) (y z : B),
      bs.triple (proj ℬ j x) y z = 0 := by
    intro x hx j y z
    have hhom : ∀ {k l : ZMod 2} {u v : B}, u ∈ ℬ k → v ∈ ℬ l →
        bs.triple (proj ℬ j x) u v = 0 := by
      intro k l u v hu hv
      have hsum : bs.triple (proj ℬ j x) u v + bs.triple (proj ℬ (j + 1) x) u v = 0 := by
        rcases eq_zero_or_eq_one j with rfl | rfl
        · rw [zero_add, ← LinearMap.add_apply, ← LinearMap.add_apply, ← map_add,
            proj_zero_add_proj_one, hx.2 u v]
        · have hj1 : (1 : ZMod 2) + 1 = 0 := by decide
          rw [hj1, add_comm, ← LinearMap.add_apply, ← LinearMap.add_apply, ← map_add,
            proj_zero_add_proj_one, hx.2 u v]
      have hp := congrArg (proj ℬ (j + k + l)) hsum
      have hne : (j + 1) + k + l ≠ j + k + l := by
        rcases eq_zero_or_eq_one j with rfl | rfl <;> rcases eq_zero_or_eq_one k with rfl | rfl <;>
          rcases eq_zero_or_eq_one l with rfl | rfl <;> decide
      rw [map_add, map_zero,
        proj_of_mem_same ℬ (bs.triple_mem_grading (proj_mem ℬ j x) hu hv),
        proj_of_mem_ne ℬ (bs.triple_mem_grading (proj_mem ℬ (j + 1) x) hu hv) hne,
        add_zero] at hp
      exact hp
    rw [← proj_zero_add_proj_one ℬ y, ← proj_zero_add_proj_one ℬ z]
    simp only [map_add, LinearMap.add_apply]
    rw [hhom (proj_mem ℬ 0 y) (proj_mem ℬ 0 z), hhom (proj_mem ℬ 0 y) (proj_mem ℬ 1 z),
      hhom (proj_mem ℬ 1 y) (proj_mem ℬ 0 z), hhom (proj_mem ℬ 1 y) (proj_mem ℬ 1 z)]
    simp
  refine ⟨fun j x hx ↦ ⟨hx_mul_proj hx j, hx_triple_proj hx j⟩, ?_, ?_, ?_⟩
  · intro x h hh
    refine ⟨fun y ↦ ?_, fun y z ↦ ?_⟩
    · have hhom : ∀ {i j : ZMod 2} {a b : B}, a ∈ ℬ i → b ∈ ℬ j →
          (∀ w : B, bs.mul b w = 0) → bs.mul (bs.mul a b) y = 0 := fun ha hb hb0 ↦ by
        rw [bs.mul_skew ha hb, hb0, smul_zero, neg_zero, map_zero, LinearMap.zero_apply]
      rw [← proj_zero_add_proj_one ℬ x, ← proj_zero_add_proj_one ℬ h]
      simp only [map_add, LinearMap.add_apply]
      rw [hhom (proj_mem ℬ 0 x) (proj_mem ℬ 0 h) (hx_mul_proj hh 0),
        hhom (proj_mem ℬ 0 x) (proj_mem ℬ 1 h) (hx_mul_proj hh 1),
        hhom (proj_mem ℬ 1 x) (proj_mem ℬ 0 h) (hx_mul_proj hh 0),
        hhom (proj_mem ℬ 1 x) (proj_mem ℬ 1 h) (hx_mul_proj hh 1)]
      simp
    · have hhom : ∀ {i j : ZMod 2} {a b : B}, a ∈ ℬ i → b ∈ ℬ j →
          (∀ w : B, bs.mul b w = 0) → bs.triple (bs.mul a b) y z = 0 := fun ha hb hb0 ↦ by
        rw [bs.mul_skew ha hb, hb0, smul_zero, neg_zero, map_zero, LinearMap.zero_apply,
          LinearMap.zero_apply]
      rw [← proj_zero_add_proj_one ℬ x, ← proj_zero_add_proj_one ℬ h]
      simp only [map_add, LinearMap.add_apply]
      rw [hhom (proj_mem ℬ 0 x) (proj_mem ℬ 0 h) (hx_mul_proj hh 0),
        hhom (proj_mem ℬ 0 x) (proj_mem ℬ 1 h) (hx_mul_proj hh 1),
        hhom (proj_mem ℬ 1 x) (proj_mem ℬ 0 h) (hx_mul_proj hh 0),
        hhom (proj_mem ℬ 1 x) (proj_mem ℬ 1 h) (hx_mul_proj hh 1)]
      simp
  · have htriple_zero : ∀ (x y : B) {h : B}, h ∈ bs.centerSubmodule → bs.triple x y h = 0 := by
      intro x y h hh
      have hhom : ∀ {i j k : ZMod 2} {a b c : B}, a ∈ ℬ i → b ∈ ℬ j → c ∈ ℬ k →
          (∀ u v : B, bs.triple c u v = 0) → bs.triple a b c = 0 := by
        intro i j k a b c ha hb hc hc0
        have hcyc := bs.triple_jacobi_cyclic ha hb hc
        rw [hc0 a b, smul_zero, add_zero, bs.triple_skew_left a hb hc, hc0 b a, smul_zero,
          neg_zero, smul_zero, add_zero] at hcyc
        exact hcyc
      rw [← proj_zero_add_proj_one ℬ x, ← proj_zero_add_proj_one ℬ y, ← proj_zero_add_proj_one ℬ h]
      simp only [map_add, LinearMap.add_apply]
      rw [hhom (proj_mem ℬ 0 x) (proj_mem ℬ 0 y) (proj_mem ℬ 0 h) (hx_triple_proj hh 0),
        hhom (proj_mem ℬ 0 x) (proj_mem ℬ 0 y) (proj_mem ℬ 1 h) (hx_triple_proj hh 1),
        hhom (proj_mem ℬ 0 x) (proj_mem ℬ 1 y) (proj_mem ℬ 0 h) (hx_triple_proj hh 0),
        hhom (proj_mem ℬ 0 x) (proj_mem ℬ 1 y) (proj_mem ℬ 1 h) (hx_triple_proj hh 1),
        hhom (proj_mem ℬ 1 x) (proj_mem ℬ 0 y) (proj_mem ℬ 0 h) (hx_triple_proj hh 0),
        hhom (proj_mem ℬ 1 x) (proj_mem ℬ 0 y) (proj_mem ℬ 1 h) (hx_triple_proj hh 1),
        hhom (proj_mem ℬ 1 x) (proj_mem ℬ 1 y) (proj_mem ℬ 0 h) (hx_triple_proj hh 0),
        hhom (proj_mem ℬ 1 x) (proj_mem ℬ 1 y) (proj_mem ℬ 1 h) (hx_triple_proj hh 1)]
      simp
    intro x y h hh
    rw [htriple_zero x y hh]
    exact zero_mem _
  · have htriple_mid_zero : ∀ (x : B) {h : B} (y : B),
        h ∈ bs.centerSubmodule → bs.triple x h y = 0 := by
      intro x h y hh
      have hhom : ∀ {i j : ZMod 2} {a b : B}, a ∈ ℬ i → b ∈ ℬ j →
          (∀ u v : B, bs.triple b u v = 0) → bs.triple a b y = 0 := fun {i j a b} ha hb hb0 ↦ by
        rw [bs.triple_skew_left y ha hb, hb0 a y, smul_zero, neg_zero]
      rw [← proj_zero_add_proj_one ℬ x, ← proj_zero_add_proj_one ℬ h]
      simp only [map_add, LinearMap.add_apply]
      rw [hhom (proj_mem ℬ 0 x) (proj_mem ℬ 0 h) (hx_triple_proj hh 0),
        hhom (proj_mem ℬ 0 x) (proj_mem ℬ 1 h) (hx_triple_proj hh 1),
        hhom (proj_mem ℬ 1 x) (proj_mem ℬ 0 h) (hx_triple_proj hh 0),
        hhom (proj_mem ℬ 1 x) (proj_mem ℬ 1 h) (hx_triple_proj hh 1)]
      simp
    intro x h hh y
    rw [htriple_mid_zero x y hh]
    exact zero_mem _

end CoreAPI

/-! ### Bundled homomorphisms and automorphisms -/

section Morphisms
variable {R A B C : Type*} [CommRing R] [AddCommGroup A] [Module R A]
variable [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
variable {𝒜 : ZMod 2 → Submodule R A} [DirectSum.Decomposition 𝒜]
variable {ℬ : ZMod 2 → Submodule R B} [DirectSum.Decomposition ℬ]
variable {𝒞 : ZMod 2 → Submodule R C} [DirectSum.Decomposition 𝒞]

/-- An even morphism of Bol superalgebras `(A, 𝒜, bsA) → (B, ℬ, bsB)`. -/
structure BolSuperalgebraHom (bsA : BolSuperalgebra R 𝒜) (bsB : BolSuperalgebra R ℬ) where
  /-- The underlying `R`-linear map. -/
  toLinearMap : A →ₗ[R] B
  /-- Evenness: `toLinearMap (𝒜 i) ⊆ ℬ i`. -/
  map_hom' : ∀ ⦃i : ZMod 2⦄ ⦃x : A⦄, x ∈ 𝒜 i → toLinearMap x ∈ ℬ i
  /-- Compatibility with binary multiplication. -/
  map_mul' : ∀ (x y : A), toLinearMap (bsA.mul x y) = bsB.mul (toLinearMap x) (toLinearMap y)
  /-- Compatibility with the ternary product. -/
  map_triple' : ∀ (x y z : A),
    toLinearMap (bsA.triple x y z) = bsB.triple (toLinearMap x) (toLinearMap y) (toLinearMap z)

namespace BolSuperalgebraHom

instance (bsA : BolSuperalgebra R 𝒜) (bsB : BolSuperalgebra R ℬ) :
    FunLike (BolSuperalgebraHom bsA bsB) A B where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

@[ext] theorem ext {bsA : BolSuperalgebra R 𝒜} {bsB : BolSuperalgebra R ℬ}
    {f g : BolSuperalgebraHom bsA bsB} (h : ∀ x : A, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =] theorem coe_toLinearMap {bsA : BolSuperalgebra R 𝒜} {bsB : BolSuperalgebra R ℬ}
    (f : BolSuperalgebraHom bsA bsB) : (f.toLinearMap : A → B) = f := rfl

@[simp, grind =] theorem map_zero {bsA : BolSuperalgebra R 𝒜} {bsB : BolSuperalgebra R ℬ}
    (f : BolSuperalgebraHom bsA bsB) : f 0 = 0 :=
  f.toLinearMap.map_zero

@[simp, grind =] theorem map_add {bsA : BolSuperalgebra R 𝒜} {bsB : BolSuperalgebra R ℬ}
    (f : BolSuperalgebraHom bsA bsB) (x y : A) : f (x + y) = f x + f y :=
  f.toLinearMap.map_add x y

@[simp, grind =] theorem map_smul {bsA : BolSuperalgebra R 𝒜} {bsB : BolSuperalgebra R ℬ}
    (f : BolSuperalgebraHom bsA bsB) (r : R) (x : A) : f (r • x) = r • f x :=
  f.toLinearMap.map_smul r x

theorem map_hom {bsA : BolSuperalgebra R 𝒜} {bsB : BolSuperalgebra R ℬ}
    (f : BolSuperalgebraHom bsA bsB) {i : ZMod 2} {x : A} (hx : x ∈ 𝒜 i) : f x ∈ ℬ i :=
  f.map_hom' hx

@[simp, grind =] theorem map_mul {bsA : BolSuperalgebra R 𝒜} {bsB : BolSuperalgebra R ℬ}
    (f : BolSuperalgebraHom bsA bsB) (x y : A) :
    f (bsA.mul x y) = bsB.mul (f x) (f y) :=
  f.map_mul' x y

@[simp, grind =] theorem map_triple {bsA : BolSuperalgebra R 𝒜} {bsB : BolSuperalgebra R ℬ}
    (f : BolSuperalgebraHom bsA bsB) (x y z : A) :
    f (bsA.triple x y z) = bsB.triple (f x) (f y) (f z) :=
  f.map_triple' x y z

/-- The identity morphism of a Bol superalgebra. -/
@[expose] def id (bs : BolSuperalgebra R 𝒜) : BolSuperalgebraHom bs bs where
  toLinearMap := LinearMap.id
  map_hom' _ _ hx := hx
  map_mul' _ _ := rfl
  map_triple' _ _ _ := rfl

@[simp, grind =] theorem id_apply (bs : BolSuperalgebra R 𝒜) (x : A) : id bs x = x := rfl

/-- Composition of Bol superalgebra morphisms. -/
@[expose] def comp {bsA : BolSuperalgebra R 𝒜} {bsB : BolSuperalgebra R ℬ}
    {bsC : BolSuperalgebra R 𝒞} (g : BolSuperalgebraHom bsB bsC)
    (f : BolSuperalgebraHom bsA bsB) : BolSuperalgebraHom bsA bsC where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_hom' _ _ hx := g.map_hom' (f.map_hom' hx)
  map_mul' x y := by simp
  map_triple' x y z := by simp

@[simp, grind =] theorem comp_apply {bsA : BolSuperalgebra R 𝒜} {bsB : BolSuperalgebra R ℬ}
    {bsC : BolSuperalgebra R 𝒞} (g : BolSuperalgebraHom bsB bsC) (f : BolSuperalgebraHom bsA bsB)
    (x : A) : comp g f x = g (f x) := rfl

end BolSuperalgebraHom

/-- An even isomorphism of Bol superalgebras `(A, 𝒜, bsA) ≃ (B, ℬ, bsB)`. -/
structure BolSuperalgebraEquiv (bsA : BolSuperalgebra R 𝒜) (bsB : BolSuperalgebra R ℬ) where
  /-- The underlying `R`-linear equivalence. -/
  toLinearEquiv : A ≃ₗ[R] B
  /-- Evenness: `toLinearEquiv (𝒜 i) ⊆ ℬ i`. -/
  map_hom' : ∀ ⦃i : ZMod 2⦄ ⦃x : A⦄, x ∈ 𝒜 i → toLinearEquiv x ∈ ℬ i
  /-- Compatibility with binary multiplication. -/
  map_mul' : ∀ (x y : A), toLinearEquiv (bsA.mul x y) = bsB.mul (toLinearEquiv x) (toLinearEquiv y)
  /-- Compatibility with the ternary product. -/
  map_triple' : ∀ (x y z : A),
    toLinearEquiv (bsA.triple x y z) =
      bsB.triple (toLinearEquiv x) (toLinearEquiv y) (toLinearEquiv z)

namespace BolSuperalgebraEquiv

instance (bsA : BolSuperalgebra R 𝒜) (bsB : BolSuperalgebra R ℬ) :
    EquivLike (BolSuperalgebraEquiv bsA bsB) A B where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv
  right_inv e := e.toLinearEquiv.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁
    cases e₂
    congr
    exact DFunLike.coe_injective h₁

@[ext] theorem ext {bsA : BolSuperalgebra R 𝒜} {bsB : BolSuperalgebra R ℬ}
    {e₁ e₂ : BolSuperalgebraEquiv bsA bsB} (h : ∀ x : A, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem coe_toLinearEquiv {bsA : BolSuperalgebra R 𝒜} {bsB : BolSuperalgebra R ℬ}
    (e : BolSuperalgebraEquiv bsA bsB) : (e.toLinearEquiv : A → B) = e := rfl

@[simp, grind =] theorem map_mul {bsA : BolSuperalgebra R 𝒜} {bsB : BolSuperalgebra R ℬ}
    (e : BolSuperalgebraEquiv bsA bsB) (x y : A) :
    e (bsA.mul x y) = bsB.mul (e x) (e y) :=
  e.map_mul' x y

@[simp, grind =] theorem map_triple {bsA : BolSuperalgebra R 𝒜} {bsB : BolSuperalgebra R ℬ}
    (e : BolSuperalgebraEquiv bsA bsB) (x y z : A) :
    e (bsA.triple x y z) = bsB.triple (e x) (e y) (e z) :=
  e.map_triple' x y z

/-- Forgetful conversion from `BolSuperalgebraEquiv` to `BolSuperalgebraHom`. -/
def toBolSuperalgebraHom {bsA : BolSuperalgebra R 𝒜} {bsB : BolSuperalgebra R ℬ}
    (e : BolSuperalgebraEquiv bsA bsB) : BolSuperalgebraHom bsA bsB where
  toLinearMap := e.toLinearEquiv.toLinearMap
  map_hom' := e.map_hom'
  map_mul' := e.map_mul'
  map_triple' := e.map_triple'

/-- The identity isomorphism of a Bol superalgebra. -/
@[expose] def refl (bs : BolSuperalgebra R 𝒜) : BolSuperalgebraEquiv bs bs where
  toLinearEquiv := LinearEquiv.refl R A
  map_hom' _ _ hx := hx
  map_mul' _ _ := rfl
  map_triple' _ _ _ := rfl

@[simp, grind =] theorem refl_apply (bs : BolSuperalgebra R 𝒜) (x : A) : refl bs x = x := rfl

end BolSuperalgebraEquiv

end Morphisms

end BolSuperalgebra

end Superalgebra

namespace LieSuperalgebra

open Superalgebra

section LieBol
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- Every Lie superalgebra `(L, ℒ)` is canonically a Bol superalgebra with binary product `[x, y]`
and ternary bracket `[[x, y], z]`. -/
@[expose] def toBolSuperalgebra : BolSuperalgebra R ℒ :=
  BolSuperalgebra.ofIsLieSupertripleSystem (isLieSupertripleSystem ℒ) (bracket ℒ)
    (fun {_ _ _ _} hx hy ↦ bracket_mem_grading hx hy)
    (fun {_ _ _ _} hx hy ↦ bracket_skew hx hy)
    (fun {i j k l x y u v} hx hy hu hv ↦ by
      simp only [lieTripleMap_apply]
      have hxy : bracket ℒ x y ∈ ℒ (i + j) := bracket_mem_grading hx hy
      have huv : bracket ℒ u v ∈ ℒ (k + l) := bracket_mem_grading hu hv
      have hjac := bracket_jacobi v hxy hu
      have hskew : koszulSign (i + j) (k + l) • bracket ℒ (bracket ℒ u v) (bracket ℒ x y) =
          -(bracket ℒ (bracket ℒ x y) (bracket ℒ u v)) := by
        rw [bracket_skew huv hxy, smul_neg, smul_smul, koszulSign_comm (k + l) (i + j),
          koszulSign_mul_self, one_smul]
      rw [hskew, koszulSign_comm k (i + j), hjac]
      abel)

@[simp, grind =] theorem toBolSuperalgebra_mul : (toBolSuperalgebra ℒ).mul = bracket ℒ := rfl

@[simp, grind =] theorem toBolSuperalgebra_triple :
    (toBolSuperalgebra ℒ).triple = lieTripleMap ℒ := rfl

end LieBol

end LieSuperalgebra
