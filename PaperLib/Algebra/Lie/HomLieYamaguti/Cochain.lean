module

public import PaperLib.Algebra.Lie.HomLieYamaguti
public import PaperLib.Algebra.Lie.LieYamaguti.Cochain

/-!
# Equivariant Pair-Alternating Cochains for Hom-Lie-Yamaguti Algebras

This module defines the `R`-submodule `PaperLib.Algebra.Lie.HomLieYamagutiCochain` of
twist-equivariant pair-alternating `m`-cochains and the paired `(2n, 2n+1)`-cochain space
`PaperLib.Algebra.Lie.HomLieYamagutiPairedCochain` for a Hom-Lie-Yamaguti algebra with
coefficients in a representation, together with constructors from equivariant `1`-, `2`-, and
`3`-linear maps.

All declarations are proved under standard Lean axioms.
-/

public section

namespace PaperLib.Algebra.Lie

universe u v w

section CochainModule

variable {R : Type u} {A : Type v} {V : Type w}
variable [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]

/-- The `R`-submodule of equivariant pair-alternating `m`-cochains on `L` with values in `M`. -/
def HomLieYamagutiCochain (L : HomLieYamaguti R A) (M : HomLieYamagutiRepresentation L V)
    (m : ℕ) : Submodule R (LieYamagutiCochain R A V m) where
  carrier := { f | LieYamagutiCochain.pullback L.twist f = LieYamagutiCochain.postcomp M.twist f }
  zero_mem' := by ext x; simp
  add_mem' {f g} hf hg := by
    ext x; have hf' := DFunLike.congr_fun hf x; have hg' := DFunLike.congr_fun hg x
    simp only [LieYamagutiCochain.pullback_apply, LieYamagutiCochain.postcomp_apply] at hf' hg'
    simp only [LieYamagutiCochain.pullback_apply, LieYamagutiCochain.postcomp_apply,
      LieYamagutiCochain.add_apply, map_add, hf', hg']
  smul_mem' c {f} hf := by
    ext x; have hf' := DFunLike.congr_fun hf x
    simp only [LieYamagutiCochain.pullback_apply, LieYamagutiCochain.postcomp_apply] at hf'
    simp only [LieYamagutiCochain.pullback_apply, LieYamagutiCochain.postcomp_apply,
      LieYamagutiCochain.smul_apply, map_smul, hf']

/-- Membership characterization for `HomLieYamagutiCochain`. -/
@[simp] theorem mem_homLieYamagutiCochain_iff (L : HomLieYamaguti R A)
    (M : HomLieYamagutiRepresentation L V) (m : ℕ) (f : LieYamagutiCochain R A V m) :
    f ∈ HomLieYamagutiCochain L M m ↔
      LieYamagutiCochain.pullback L.twist f = LieYamagutiCochain.postcomp M.twist f := by rfl

/-- Pointwise membership characterization for `HomLieYamagutiCochain`. -/
theorem mem_homLieYamagutiCochain_apply_iff (L : HomLieYamaguti R A)
    (M : HomLieYamagutiRepresentation L V) (m : ℕ) (f : LieYamagutiCochain R A V m) :
    f ∈ HomLieYamagutiCochain L M m ↔ ∀ x : Fin m → A, f (L.twist ∘ x) = M.twist (f x) := by
  rw [mem_homLieYamagutiCochain_iff, LieYamagutiCochain.ext_iff]; rfl

/-- Extensionality for elements of `HomLieYamagutiCochain`. -/
@[ext] theorem HomLieYamagutiCochain.ext {L : HomLieYamaguti R A}
    {M : HomLieYamagutiRepresentation L V} {m : ℕ}
    {f g : HomLieYamagutiCochain L M m} (h : ∀ x : Fin m → A, f.1 x = g.1 x) : f = g :=
  Subtype.ext (LieYamagutiCochain.ext h)

/-- Equivariance of an element of `HomLieYamagutiCochain` with respect to the twists. -/
@[simp] theorem HomLieYamagutiCochain.map_twist {L : HomLieYamaguti R A}
    {M : HomLieYamagutiRepresentation L V} {m : ℕ}
    (f : HomLieYamagutiCochain L M m) (x : Fin m → A) :
    f.1 (L.twist ∘ x) = M.twist (f.1 x) := DFunLike.congr_fun f.2 x

/-- Equivariance of a `1`-cochain in `HomLieYamagutiCochain` viewed via `toOne`. -/
theorem HomLieYamagutiCochain.toOne_map_twist {L : HomLieYamaguti R A}
    {M : HomLieYamagutiRepresentation L V} (f : HomLieYamagutiCochain L M 1) (a : A) :
    LieYamagutiCochain.toOne f.1 (L.twist a) = M.twist (LieYamagutiCochain.toOne f.1 a) := by
  rw [LieYamagutiCochain.toOne_apply, LieYamagutiCochain.toOne_apply,
    ← HomLieYamagutiCochain.map_twist f (fun _ ↦ a)]; rfl

/-- Construct an equivariant `1`-cochain from an intertwining linear map `f : A →ₗ[R] V`. -/
def HomLieYamagutiCochain.ofOne {L : HomLieYamaguti R A} (M : HomLieYamagutiRepresentation L V)
    (f : A →ₗ[R] V) (hf : f ∘ₗ L.twist = M.twist ∘ₗ f) : HomLieYamagutiCochain L M 1 :=
  ⟨LieYamagutiCochain.ofOne f, (mem_homLieYamagutiCochain_apply_iff L M 1 _).mpr fun x ↦
    DFunLike.congr_fun hf (x 0)⟩

/-- `toOne` recovers the underlying linear map of `HomLieYamagutiCochain.ofOne`. -/
theorem HomLieYamagutiCochain.toOne_ofOne {L : HomLieYamaguti R A}
    (M : HomLieYamagutiRepresentation L V) (f : A →ₗ[R] V)
    (hf : f ∘ₗ L.twist = M.twist ∘ₗ f) (a : A) :
    LieYamagutiCochain.toOne (ofOne M f hf).1 a = f a := by
  simp [ofOne]

/-- Construct an equivariant `2`-cochain from an alternating equivariant bilinear map. -/
def HomLieYamagutiCochain.ofTwo {L : HomLieYamaguti R A} (M : HomLieYamagutiRepresentation L V)
    (F : A →ₗ[R] A →ₗ[R] V) (hself : ∀ x, F x x = 0)
    (htw : ∀ x y, F (L.twist x) (L.twist y) = M.twist (F x y)) : HomLieYamagutiCochain L M 2 :=
  ⟨LieYamagutiCochain.ofTwo F hself, (mem_homLieYamagutiCochain_apply_iff L M 2 _).mpr fun x ↦
    htw (x 0) (x 1)⟩

/-- Evaluation of `HomLieYamagutiCochain.ofTwo`. -/
@[simp] theorem HomLieYamagutiCochain.ofTwo_apply {L : HomLieYamaguti R A}
    (M : HomLieYamagutiRepresentation L V) (F : A →ₗ[R] A →ₗ[R] V) (hself : ∀ x, F x x = 0)
    (htw : ∀ x y, F (L.twist x) (L.twist y) = M.twist (F x y)) (x : Fin 2 → A) :
    (ofTwo M F hself htw).1 x = F (x 0) (x 1) := by
  simp [ofTwo]

/-- Construct an equivariant `3`-cochain from a left-alternating equivariant trilinear map. -/
def HomLieYamagutiCochain.ofThree {L : HomLieYamaguti R A} (M : HomLieYamagutiRepresentation L V)
    (G : A →ₗ[R] A →ₗ[R] A →ₗ[R] V) (hself : ∀ x z, G x x z = 0)
    (htw : ∀ x y z, G (L.twist x) (L.twist y) (L.twist z) = M.twist (G x y z)) :
    HomLieYamagutiCochain L M 3 :=
  ⟨LieYamagutiCochain.ofThree G hself, (mem_homLieYamagutiCochain_apply_iff L M 3 _).mpr fun x ↦
    htw (x 0) (x 1) (x 2)⟩

/-- Evaluation of `HomLieYamagutiCochain.ofThree`. -/
@[simp] theorem HomLieYamagutiCochain.ofThree_apply {L : HomLieYamaguti R A}
    (M : HomLieYamagutiRepresentation L V) (G : A →ₗ[R] A →ₗ[R] A →ₗ[R] V)
    (hself : ∀ x z, G x x z = 0)
    (htw : ∀ x y z, G (L.twist x) (L.twist y) (L.twist z) = M.twist (G x y z)) (x : Fin 3 → A) :
    (ofThree M G hself htw).1 x = G (x 0) (x 1) (x 2) := by
  simp [ofThree]

/-- Paired `(2n, 2n+1)`-cochains for a Hom-Lie-Yamaguti representation. -/
abbrev HomLieYamagutiPairedCochain (L : HomLieYamaguti R A)
    (M : HomLieYamagutiRepresentation L V) (n : ℕ) : Type _ :=
  HomLieYamagutiCochain L M (2 * n) × HomLieYamagutiCochain L M (2 * n + 1)

end CochainModule

end PaperLib.Algebra.Lie
