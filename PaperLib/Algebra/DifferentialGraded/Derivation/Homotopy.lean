module

public import PaperLib.Algebra.DifferentialGraded.SemifreeDifferential
public import PaperLib.Algebra.DifferentialGraded.Derivation.Basic

/-!
# Relative Graded Derivations, Algebraic Derivation Homotopies, and Separation Witnesses

This module develops relative `(f, g)`-graded derivations of degree `-1`, the subalgebra equalizer
principle, bundled algebraic derivation homotopies between morphisms of internally `ℤ`-graded
differential graded `R`-algebras (`TauCeti.IsDGAlgebra`), cohomology and quasi-isomorphism
invariance, and nontrivial separation witnesses over any nontrivial commutative ring `R`:

- **Relative graded derivations and subalgebra equalizer**: `TauCeti.IsRelativeGradedDerivation`
  governs degree-`(-1)` `(f, g)`-derivations, whose homotopy equalizer locus forms an `R`-subalgebra
  `TauCeti.IsRelativeGradedDerivation.homotopyEqualizerSubalgebra`, yielding the algebra-generation
  principle `TauCeti.IsRelativeGradedDerivation.homotopy_eq_of_adjoin_eq_top`.
- **Algebraic derivation homotopies and cohomology invariance**: bundled
  `TauCeti.DGAlgDerivationHomotopy` carries `FunLike`/`LinearMapClass` instances, zero and
  left/right whiskering operations, algebra-generator promotion (`ofAdjoin`), and cohomology and
  quasi-isomorphism invariance (`TauCeti.DGAlgHom.cohomologyMap_eq_of_chainHomotopy`,
  `TauCeti.DGAlgHom.isQuasiIso_iff_of_chainHomotopy`,
  `TauCeti.DGAlgDerivationHomotopy.cohomologyMap_eq`,
  `TauCeti.DGAlgDerivationHomotopy.isQuasiIso_iff`).
- **Nontrivial separation witnesses**: over every `[CommRing R] [Nontrivial R]`, explicit nontrivial
  differential graded algebras realizing nonzero closed derivations, graded derivations that are not
  closed, homogeneous linear endomorphisms failing `IsGradedDerivation` in every degree, distinct
  morphisms `f ≠ g` linked by a nonzero `DGAlgDerivationHomotopy`, and homogeneous linear maps
  failing `IsRelativeGradedDerivation`.

## Main declarations

- `TauCeti.IsRelativeGradedDerivation`, `TauCeti.isRelativeGradedDerivation_iff`,
  `TauCeti.IsRelativeGradedDerivation.d_apply_add_apply_d_mul`,
  `TauCeti.IsRelativeGradedDerivation.homotopyEqualizerSubalgebra`,
  `TauCeti.IsRelativeGradedDerivation.homotopy_eq_of_adjoin_eq_top`.
- `TauCeti.DGAlgDerivationHomotopy`, `TauCeti.DGAlgDerivationHomotopy.zero`,
  `TauCeti.DGAlgDerivationHomotopy.compLeft`, `TauCeti.DGAlgDerivationHomotopy.compRight`,
  `TauCeti.DGAlgDerivationHomotopy.ofAdjoin`,
  `TauCeti.DGAlgHom.cohomologyMap_eq_of_chainHomotopy`,
  `TauCeti.DGAlgHom.isQuasiIso_iff_of_chainHomotopy`,
  `TauCeti.DGAlgDerivationHomotopy.cohomologyMap_eq`,
  `TauCeti.DGAlgDerivationHomotopy.isQuasiIso_iff`.
- `TauCeti.exists_nontrivial_isDGDerivation_ne_zero`,
  `TauCeti.exists_nontrivial_isGradedDerivation_not_isDGDerivation`,
  `TauCeti.exists_nontrivial_not_isGradedDerivation_forall`,
  `TauCeti.exists_nontrivial_dgAlgDerivationHomotopy_ne`,
  `TauCeti.exists_nontrivial_not_isRelativeGradedDerivation`.
-/

@[expose] public section

open DirectSum
open PaperLib.Algebra.DifferentialGraded

namespace TauCeti

/-! ### 3. Algebraic derivation homotopies and the subalgebra equalizer principle -/

section RelativeDerivationAndHomotopy

universe uR uA uB uC uD

variable {R : Type uR} {A : Type uA} {B : Type uB} {C : Type uC} {D : Type uD}
  [CommRing R] [Ring A] [Ring B] [Ring C] [Ring D]
  [Algebra R A] [Algebra R B] [Algebra R C] [Algebra R D]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
  {𝒞 : ℤ → Submodule R C} {𝒟 : ℤ → Submodule R D}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞] [GradedAlgebra 𝒟]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C} {dD : D →ₗ[R] D}
  {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
  {hC : IsDGAlgebra 𝒞 dC} {hD : IsDGAlgebra 𝒟 dD}

/-- An `R`-linear map `H : A →ₗ[R] B` is a **relative `(f, g)`-graded derivation of degree `-1`**
between morphisms `f, g : DGAlgHom hA hB` of differential graded algebras if `H` lowers homogeneous
degree by `1` (`H(𝒜 p) ⊆ ℬ (p - 1)`) and satisfies
`H (a * b) = H a * g b + p.negOnePow • (f a * H b)` for all `a ∈ 𝒜 p` and `b : A`. -/
class IsRelativeGradedDerivation (f g : DGAlgHom hA hB) (H : A →ₗ[R] B) : Prop where
  /-- `H` shifts homogeneous degrees by `-1`. -/
  map_mem : ∀ ⦃p : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 p → H a ∈ ℬ (p - 1)
  /-- Relative `(f, g)`-Leibniz rule of degree `-1` on homogeneous left factors. -/
  leibniz : ∀ ⦃p : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 p → ∀ b : A,
    H (a * b) = H a * g b + p.negOnePow • (f a * H b)

attribute [grind =>] IsRelativeGradedDerivation.map_mem

/-- Characterization of `IsRelativeGradedDerivation` by degree shift `-1` and the relative
`(f, g)`-Leibniz rule. -/
@[simp, grind =]
theorem isRelativeGradedDerivation_iff {f g : DGAlgHom hA hB} {H : A →ₗ[R] B} :
    IsRelativeGradedDerivation f g H ↔
      (∀ ⦃p : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 p → H a ∈ ℬ (p - 1)) ∧
        ∀ ⦃p : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 p → ∀ b : A,
          H (a * b) = H a * g b + p.negOnePow • (f a * H b) :=
  ⟨fun h ↦ ⟨h.map_mem, h.leibniz⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Every relative `(f, g)`-graded derivation of degree `-1` annihilates `1`. -/
theorem IsRelativeGradedDerivation.map_one {f g : DGAlgHom hA hB} {H : A →ₗ[R] B}
    (hH : IsRelativeGradedDerivation f g H) : H 1 = 0 := by
  have key := hH.leibniz (SetLike.one_mem_graded 𝒜) 1
  rw [mul_one, OneHomClass.map_one g, OneHomClass.map_one f, mul_one, one_mul,
    Int.negOnePow_zero, one_smul] at key
  exact left_eq_add.mp key

/-- Every relative `(f, g)`-graded derivation of degree `-1` annihilates scalars from `R`. -/
theorem IsRelativeGradedDerivation.map_algebraMap {f g : DGAlgHom hA hB} {H : A →ₗ[R] B}
    (hH : IsRelativeGradedDerivation f g H) (r : R) :
    H (algebraMap R A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hH.map_one, smul_zero]

/-- **Exact product formula for the homotopy boundary `x ↦ dB (H x) + H (dA x)`**: for any relative
`(f, g)`-graded derivation `H` of degree `-1` and arbitrary (not necessarily homogeneous)
`a, b : A`,
`dB (H (a * b)) + H (dA (a * b)) = (dB (H a) + H (dA a)) * g b + f a * (dB (H b) + H (dA b))`
is an unweighted `(f, g)`-derivation of degree `0`. -/
theorem IsRelativeGradedDerivation.d_apply_add_apply_d_mul {f g : DGAlgHom hA hB} {H : A →ₗ[R] B}
    (hH : IsRelativeGradedDerivation f g H) (a b : A) :
    dB (H (a * b)) + H (dA (a * b)) =
      (dB (H a) + H (dA a)) * g b + f a * (dB (H b) + H (dA b)) := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add a₁ a₂ ih₁ ih₂ =>
    have hL : dB (H ((a₁ + a₂) * b)) + H (dA ((a₁ + a₂) * b)) =
        (dB (H (a₁ * b)) + H (dA (a₁ * b))) + (dB (H (a₂ * b)) + H (dA (a₂ * b))) := by
      simp only [add_mul, map_add]
      abel
    have hR : (dB (H (a₁ + a₂)) + H (dA (a₁ + a₂))) * g b +
          f (a₁ + a₂) * (dB (H b) + H (dA b)) =
        ((dB (H a₁) + H (dA a₁)) * g b + f a₁ * (dB (H b) + H (dA b))) +
          ((dB (H a₂) + H (dA a₂)) * g b + f a₂ * (dB (H b) + H (dA b))) := by
      simp only [map_add, add_mul]
      abel
    rw [hL, ih₁, ih₂, hR]
  | @homogeneous p a =>
    obtain ⟨a, ha⟩ := a
    simp only
    have hHa : H a ∈ ℬ (p - 1) := hH.map_mem ha
    have hfa : f a ∈ ℬ p := GradedFunLike.map_mem f ha
    have hdAa : dA a ∈ 𝒜 (p + 1) := hA.map_mem ha
    have hpm1 : (p - 1).negOnePow = -p.negOnePow := by
      have h := Int.negOnePow_succ (p - 1)
      rw [sub_add_cancel] at h
      exact neg_eq_iff_eq_neg.mp h.symm
    have h1 : dB (H (a * b)) =
        dB (H a) * g b - p.negOnePow • (H a * g (dA b)) +
          p.negOnePow • (f (dA a) * H b) + f a * dB (H b) := by
      rw [hH.leibniz ha b, map_add, LinearMap.map_smul_of_tower,
        hB.leibniz hHa (g b), hB.leibniz hfa (H b), g.map_d, f.map_d,
        hpm1, Units.neg_smul, smul_add, smul_smul, Int.units_mul_self, one_smul]
      abel
    have h2 : H (dA (a * b)) =
        H (dA a) * g b - p.negOnePow • (f (dA a) * H b) +
          p.negOnePow • (H a * g (dA b)) + f a * H (dA b) := by
      rw [hA.leibniz ha b, map_add, LinearMap.map_smul_of_tower,
        hH.leibniz hdAa b, hH.leibniz ha (dA b),
        Int.negOnePow_succ, Units.neg_smul, smul_add, smul_smul, Int.units_mul_self, one_smul]
      abel
    rw [h1, h2, add_mul, mul_add]
    abel

/-- The **homotopy equalizer subalgebra**
`E_H = {a ∈ A | f a - g a = dB (H a) + H (dA a)}` of a relative `(f, g)`-graded derivation `H` of
degree `-1`. -/
def IsRelativeGradedDerivation.homotopyEqualizerSubalgebra {f g : DGAlgHom hA hB} {H : A →ₗ[R] B}
    (hH : IsRelativeGradedDerivation f g H) : Subalgebra R A where
  carrier := {a | f a - g a = dB (H a) + H (dA a)}
  mul_mem' {a b} ha hb := by
    change f (a * b) - g (a * b) = dB (H (a * b)) + H (dA (a * b))
    rw [hH.d_apply_add_apply_d_mul, ← ha, ← hb, sub_mul, mul_sub, MulHomClass.map_mul f,
      MulHomClass.map_mul g]
    abel
  one_mem' := by
    change f 1 - g 1 = dB (H 1) + H (dA 1)
    rw [OneHomClass.map_one f, OneHomClass.map_one g, sub_self, hH.map_one, hA.map_one_eq_zero,
      map_zero, map_zero, add_zero]
  add_mem' {a b} ha hb := by
    change f (a + b) - g (a + b) = dB (H (a + b)) + H (dA (a + b))
    have ha' : f a - g a = dB (H a) + H (dA a) := ha
    have hb' : f b - g b = dB (H b) + H (dA b) := hb
    rw [AddHomClass.map_add f, AddHomClass.map_add g, map_add H, map_add dB, map_add dA, map_add H]
    calc
      (f a + f b) - (g a + g b) = (f a - g a) + (f b - g b) := by abel
      _ = (dB (H a) + H (dA a)) + (dB (H b) + H (dA b)) := by rw [ha', hb']
      _ = (dB (H a) + dB (H b)) + (H (dA a) + H (dA b)) := by abel
  zero_mem' := by
    change f 0 - g 0 = dB (H 0) + H (dA 0)
    simp
  algebraMap_mem' r := by
    change f (algebraMap R A r) - g (algebraMap R A r) =
      dB (H (algebraMap R A r)) + H (dA (algebraMap R A r))
    rw [AlgHomClass.commutes f, AlgHomClass.commutes g, sub_self, hH.map_algebraMap,
      hA.map_algebraMap, map_zero, map_zero, add_zero]

/-- Definitional carrier equality for `IsRelativeGradedDerivation.homotopyEqualizerSubalgebra`. -/
theorem IsRelativeGradedDerivation.homotopyEqualizerSubalgebra_def {f g : DGAlgHom hA hB}
    {H : A →ₗ[R] B} (hH : IsRelativeGradedDerivation f g H) :
    (hH.homotopyEqualizerSubalgebra : Set A) = {a | f a - g a = dB (H a) + H (dA a)} :=
  rfl

/-- Membership in `homotopyEqualizerSubalgebra` is the cochain homotopy identity at `a`. -/
@[simp, grind =]
theorem IsRelativeGradedDerivation.mem_homotopyEqualizerSubalgebra {f g : DGAlgHom hA hB}
    {H : A →ₗ[R] B} (hH : IsRelativeGradedDerivation f g H) {a : A} :
    a ∈ hH.homotopyEqualizerSubalgebra ↔ f a - g a = dB (H a) + H (dA a) :=
  Iff.rfl

/-- **Algebra-generation principle for derivation homotopies**: if `H` is a relative
`(f, g)`-graded derivation of degree `-1` and the homotopy identity
`f s - g s = dB (H s) + H (dA s)` holds on a subset `S ⊆ A` with `Algebra.adjoin R S = ⊤`, then it
holds on every element of `A`. -/
theorem IsRelativeGradedDerivation.homotopy_eq_of_adjoin_eq_top {f g : DGAlgHom hA hB}
    {H : A →ₗ[R] B} (hH : IsRelativeGradedDerivation f g H) {S : Set A}
    (hS : Algebra.adjoin R S = ⊤) (heq : ∀ s ∈ S, f s - g s = dB (H s) + H (dA s))
    (a : A) : f a - g a = dB (H a) + H (dA a) := by
  have htop : hH.homotopyEqualizerSubalgebra = ⊤ :=
    top_unique (hS ▸ Algebra.adjoin_le fun s hs ↦ hH.mem_homotopyEqualizerSubalgebra.mpr (heq s hs))
  exact hH.mem_homotopyEqualizerSubalgebra.mp (htop ▸ Algebra.mem_top)

/-- An **algebraic derivation homotopy** from `f` to `g` (`f, g : DGAlgHom hA hB`) is an `R`-linear
map `H : A →ₗ[R] B` of degree `-1` that is an `(f, g)`-graded derivation satisfying the cochain
homotopy equation `f a - g a = dB (H a) + H (dA a)` for all `a : A`. -/
structure DGAlgDerivationHomotopy (f g : DGAlgHom hA hB) where
  /-- The underlying `R`-linear cochain homotopy map `A →ₗ[R] B`. -/
  toLinearMap : A →ₗ[R] B
  /-- `toLinearMap` shifts homogeneous degrees by `-1`. -/
  map_mem' : ∀ ⦃p : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 p → toLinearMap a ∈ ℬ (p - 1)
  /-- Relative `(f, g)`-Leibniz identity of degree `-1`. -/
  leibniz' : ∀ ⦃p : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 p → ∀ b : A,
    toLinearMap (a * b) = toLinearMap a * g b + p.negOnePow • (f a * toLinearMap b)
  /-- Cochain homotopy identity between `f` and `g`. -/
  homotopy' (a : A) : f a - g a = dB (toLinearMap a) + toLinearMap (dA a)

namespace DGAlgDerivationHomotopy

variable {f g : DGAlgHom hA hB}

/-- `FunLike` coercion of an algebraic derivation homotopy to its underlying function `A → B`. -/
instance instFunLike : FunLike (DGAlgDerivationHomotopy f g) A B where
  coe H := H.toLinearMap
  coe_injective H₁ H₂ h := by
    cases H₁
    cases H₂
    congr
    exact LinearMap.ext (congrFun h)

/-- `LinearMapClass` instance for algebraic derivation homotopies. -/
instance instLinearMapClass : LinearMapClass (DGAlgDerivationHomotopy f g) R A B where
  map_add H := H.toLinearMap.map_add
  map_smulₛₗ H := H.toLinearMap.map_smul

/-- The function coercion of `H.toLinearMap` coincides with the function coercion of `H`. -/
@[simp, grind =]
theorem coe_toLinearMap (H : DGAlgDerivationHomotopy f g) : ⇑H.toLinearMap = H :=
  rfl

/-- Evaluating `H.toLinearMap` at `a` equals `H a`. -/
@[simp, grind =]
theorem toLinearMap_apply (H : DGAlgDerivationHomotopy f g) (a : A) :
    H.toLinearMap a = H a :=
  rfl

/-- The function coercion of `DGAlgDerivationHomotopy.mk L hm hl hh` is `L`. -/
@[simp]
theorem coe_mk (L : A →ₗ[R] B) (hm hl hh) :
    ⇑(DGAlgDerivationHomotopy.mk L hm hl hh : DGAlgDerivationHomotopy f g) = L :=
  rfl

/-- Two algebraic derivation homotopies are equal if they agree pointwise on `A`. -/
@[ext]
theorem ext {H₁ H₂ : DGAlgDerivationHomotopy f g} (h : ∀ a : A, H₁ a = H₂ a) : H₁ = H₂ :=
  DFunLike.ext H₁ H₂ h

/-- Every `DGAlgDerivationHomotopy f g` is a relative `(f, g)`-graded derivation of degree `-1`. -/
theorem isRelativeGradedDerivation (H : DGAlgDerivationHomotopy f g) :
    IsRelativeGradedDerivation f g H.toLinearMap :=
  ⟨H.map_mem', H.leibniz'⟩

/-- An algebraic derivation homotopy lowers homogeneous degrees by `1`. -/
theorem map_mem (H : DGAlgDerivationHomotopy f g) {p : ℤ} {a : A} (ha : a ∈ 𝒜 p) :
    H a ∈ ℬ (p - 1) :=
  H.map_mem' ha

/-- Relative `(f, g)`-Leibniz identity for an algebraic derivation homotopy. -/
theorem leibniz (H : DGAlgDerivationHomotopy f g) {p : ℤ} {a : A} (ha : a ∈ 𝒜 p) (b : A) :
    H (a * b) = H a * g b + p.negOnePow • (f a * H b) :=
  H.leibniz' ha b

/-- Cochain homotopy equation `f a - g a = dB (H a) + H (dA a)` for an algebraic derivation
homotopy. -/
theorem homotopy (H : DGAlgDerivationHomotopy f g) (a : A) :
    f a - g a = dB (H a) + H (dA a) :=
  H.homotopy' a

/-- Every algebraic derivation homotopy annihilates `1`. -/
@[simp]
theorem map_one (H : DGAlgDerivationHomotopy f g) : H 1 = 0 :=
  H.isRelativeGradedDerivation.map_one

/-- Every algebraic derivation homotopy annihilates scalars from `R`. -/
@[simp]
theorem map_algebraMap (H : DGAlgDerivationHomotopy f g) (r : R) : H (algebraMap R A r) = 0 :=
  H.isRelativeGradedDerivation.map_algebraMap r

/-- The zero algebraic derivation homotopy from any morphism `f` to itself. -/
def zero (f : DGAlgHom hA hB) : DGAlgDerivationHomotopy f f where
  toLinearMap := 0
  map_mem' {_ _} _ := zero_mem _
  leibniz' {_ _} _ _ := by simp
  homotopy' _ := by simp

/-- Definitional `toLinearMap` equality for `DGAlgDerivationHomotopy.zero`. -/
theorem zero_def (f : DGAlgHom hA hB) :
    (zero f).toLinearMap = (0 : A →ₗ[R] B) :=
  rfl

/-- Evaluating the zero derivation homotopy `zero f` at `a` gives `0`. -/
@[simp, grind =]
theorem zero_apply (f : DGAlgHom hA hB) (a : A) : zero f a = 0 :=
  rfl

/-- Left whiskering of an algebraic derivation homotopy `H : f ⇒ g` along `k : DGAlgHom hB hC`,
producing a derivation homotopy `k ∘ H : k.comp f ⇒ k.comp g`. -/
def compLeft (k : DGAlgHom hB hC) (H : DGAlgDerivationHomotopy f g) :
    DGAlgDerivationHomotopy (k.comp f) (k.comp g) where
  toLinearMap := k.toGradedAlgHom.toAlgHom.toLinearMap ∘ₗ H.toLinearMap
  map_mem' {_ _} ha := GradedFunLike.map_mem k (H.map_mem' ha)
  leibniz' {_ _} ha b := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, GradedAlgHom.coe_toAlgHom,
      DGAlgHom.coe_toGradedAlgHom, DGAlgHom.comp_apply, H.leibniz' ha b, map_add,
      LinearMap.map_smul_of_tower k.toGradedAlgHom.toAlgHom.toLinearMap, MulHomClass.map_mul k]
  homotopy' a := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, GradedAlgHom.coe_toAlgHom,
      DGAlgHom.coe_toGradedAlgHom, DGAlgHom.comp_apply, k.map_d, ← map_add k, ← H.homotopy' a,
      map_sub k]

/-- Definitional `toLinearMap` formula for `DGAlgDerivationHomotopy.compLeft`. -/
theorem compLeft_def (k : DGAlgHom hB hC) (H : DGAlgDerivationHomotopy f g) :
    (H.compLeft k).toLinearMap = k.toGradedAlgHom.toAlgHom.toLinearMap ∘ₗ H.toLinearMap :=
  rfl

/-- Pointwise evaluation of left whiskering `H.compLeft k` at `a`. -/
@[simp, grind =]
theorem compLeft_apply (k : DGAlgHom hB hC) (H : DGAlgDerivationHomotopy f g) (a : A) :
    H.compLeft k a = k (H a) :=
  rfl

/-- Right whiskering of an algebraic derivation homotopy `H : f ⇒ g` along `j : DGAlgHom hD hA`,
producing a derivation homotopy `H ∘ j : f.comp j ⇒ g.comp j`. -/
def compRight (H : DGAlgDerivationHomotopy f g) (j : DGAlgHom hD hA) :
    DGAlgDerivationHomotopy (f.comp j) (g.comp j) where
  toLinearMap := H.toLinearMap ∘ₗ j.toGradedAlgHom.toAlgHom.toLinearMap
  map_mem' {_ _} hx := H.map_mem' (GradedFunLike.map_mem j hx)
  leibniz' {_ _} hx y := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, GradedAlgHom.coe_toAlgHom,
      DGAlgHom.coe_toGradedAlgHom, DGAlgHom.comp_apply, MulHomClass.map_mul j,
      H.leibniz' (GradedFunLike.map_mem j hx) (j y)]
  homotopy' x := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, GradedAlgHom.coe_toAlgHom,
      DGAlgHom.coe_toGradedAlgHom, DGAlgHom.comp_apply, ← j.map_d, H.homotopy' (j x)]

/-- Definitional `toLinearMap` formula for `DGAlgDerivationHomotopy.compRight`. -/
theorem compRight_def (H : DGAlgDerivationHomotopy f g) (j : DGAlgHom hD hA) :
    (H.compRight j).toLinearMap = H.toLinearMap ∘ₗ j.toGradedAlgHom.toAlgHom.toLinearMap :=
  rfl

/-- Pointwise evaluation of right whiskering `H.compRight j` at `x`. -/
@[simp, grind =]
theorem compRight_apply (H : DGAlgDerivationHomotopy f g) (j : DGAlgHom hD hA) (x : D) :
    H.compRight j x = H (j x) :=
  rfl

/-- Construct an algebraic derivation homotopy from a relative `(f, g)`-graded derivation `H` of
degree `-1` whose homotopy equation holds on an `R`-algebra generating set `S`
(`adjoin R S = ⊤`). -/
def ofAdjoin {H : A →ₗ[R] B} (hH : IsRelativeGradedDerivation f g H) {S : Set A}
    (hS : Algebra.adjoin R S = ⊤) (heq : ∀ s ∈ S, f s - g s = dB (H s) + H (dA s)) :
    DGAlgDerivationHomotopy f g where
  toLinearMap := H
  map_mem' := hH.map_mem
  leibniz' := hH.leibniz
  homotopy' := hH.homotopy_eq_of_adjoin_eq_top hS heq

/-- Definitional `toLinearMap` equality for `DGAlgDerivationHomotopy.ofAdjoin`. -/
theorem ofAdjoin_def {H : A →ₗ[R] B} (hH : IsRelativeGradedDerivation f g H) {S : Set A}
    (hS : Algebra.adjoin R S = ⊤) (heq : ∀ s ∈ S, f s - g s = dB (H s) + H (dA s)) :
    (ofAdjoin hH hS heq).toLinearMap = H :=
  rfl

/-- Pointwise evaluation of `ofAdjoin hH hS heq` at `a` equals `H a`. -/
@[simp, grind =]
theorem ofAdjoin_apply {H : A →ₗ[R] B} (hH : IsRelativeGradedDerivation f g H) {S : Set A}
    (hS : Algebra.adjoin R S = ⊤) (heq : ∀ s ∈ S, f s - g s = dB (H s) + H (dA s)) (a : A) :
    ofAdjoin hH hS heq a = H a :=
  rfl

end DGAlgDerivationHomotopy

/-- **Cohomology invariance under cochain homotopy**: if `f, g : DGAlgHom hA hB` satisfy
`f a - g a = dB (H a) + H (dA a)` for an `R`-linear map `H : A →ₗ[R] B`, then their induced graded
algebra homomorphisms on cohomology coincide (`f.cohomologyMap = g.cohomologyMap`). -/
theorem DGAlgHom.cohomologyMap_eq_of_chainHomotopy {f g : DGAlgHom hA hB} (H : A →ₗ[R] B)
    (hH : ∀ a : A, f a - g a = dB (H a) + H (dA a)) :
    f.cohomologyMap = g.cohomologyMap := by
  apply GradedAlgHom.ext
  intro x
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [f.cohomologyMap_mk, g.cohomologyMap_mk, Ideal.Quotient.eq,
    TwoSidedIdeal.mem_asIdeal, hB.mem_boundaries]
  refine ⟨H (z : A), ?_⟩
  rw [Subalgebra.coe_sub, f.cyclesMap_apply_coe, g.cyclesMap_apply_coe]
  have hz : dA (z : A) = 0 := hA.mem_cycles.mp z.2
  have key := hH (z : A)
  rw [hz, map_zero, add_zero] at key
  exact key.symm

/-- Quasi-isomorphism invariance under linear cochain homotopy: if `f, g : DGAlgHom hA hB` satisfy
`f a - g a = dB (H a) + H (dA a)` for an `R`-linear map `H : A →ₗ[R] B`, then `f` is a
quasi-isomorphism if and only if `g` is a quasi-isomorphism. -/
theorem DGAlgHom.isQuasiIso_iff_of_chainHomotopy {f g : DGAlgHom hA hB} (H : A →ₗ[R] B)
    (hH : ∀ a : A, f a - g a = dB (H a) + H (dA a)) :
    DGAlgHom.IsQuasiIso f ↔ DGAlgHom.IsQuasiIso g := by
  rw [DGAlgHom.isQuasiIso_iff, DGAlgHom.isQuasiIso_iff,
    DGAlgHom.cohomologyMap_eq_of_chainHomotopy H hH]

/-- Derivation-homotopic morphisms of differential graded algebras induce identical graded algebra
homomorphisms on cohomology. -/
theorem DGAlgDerivationHomotopy.cohomologyMap_eq {f g : DGAlgHom hA hB}
    (H : DGAlgDerivationHomotopy f g) :
    f.cohomologyMap = g.cohomologyMap :=
  DGAlgHom.cohomologyMap_eq_of_chainHomotopy H.toLinearMap H.homotopy

/-- Quasi-isomorphism invariance along an algebraic derivation homotopy: `f` is a quasi-isomorphism
if and only if `g` is a quasi-isomorphism. -/
theorem DGAlgDerivationHomotopy.isQuasiIso_iff {f g : DGAlgHom hA hB}
    (H : DGAlgDerivationHomotopy f g) :
    DGAlgHom.IsQuasiIso f ↔ DGAlgHom.IsQuasiIso g := by
  rw [DGAlgHom.isQuasiIso_iff, DGAlgHom.isQuasiIso_iff, H.cohomologyMap_eq]

end RelativeDerivationAndHomotopy

/-! ### 4. Nontrivial separation witnesses -/

section Witnesses

universe u

private abbrev WitnessAlgebra (R : Type*) := TrivSqZeroExt R (R × R)

private def witnessGrading (R : Type*) [CommRing R] (p : ℤ) : Submodule R (WitnessAlgebra R) :=
  if p = 0 then
    { carrier := {z | z.snd.2 = 0}
      zero_mem' := rfl
      add_mem' {a b} ha hb := by change a.snd.2 + b.snd.2 = 0; rw [ha, hb, add_zero]
      smul_mem' r {a} ha := by change r * a.snd.2 = 0; rw [ha, mul_zero] }
  else if p = 1 then
    { carrier := {z | z.fst = 0 ∧ z.snd.1 = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' {a b} ha hb :=
        ⟨by change a.fst + b.fst = 0; rw [ha.1, hb.1, add_zero],
         by change a.snd.1 + b.snd.1 = 0; rw [ha.2, hb.2, add_zero]⟩
      smul_mem' r {a} ha :=
        ⟨by change r * a.fst = 0; rw [ha.1, mul_zero],
         by change r * a.snd.1 = 0; rw [ha.2, mul_zero]⟩ }
  else ⊥

private lemma mem_witnessGrading_zero {R : Type*} [CommRing R] {z : WitnessAlgebra R} :
    z ∈ witnessGrading R 0 ↔ z.snd.2 = 0 :=
  Iff.rfl

private lemma mem_witnessGrading_one {R : Type*} [CommRing R] {z : WitnessAlgebra R} :
    z ∈ witnessGrading R 1 ↔ z.fst = 0 ∧ z.snd.1 = 0 := by
  simp [witnessGrading]

private lemma witnessGrading_eq_bot {R : Type*} [CommRing R] {p : ℤ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    witnessGrading R p = ⊥ := by
  simp [witnessGrading, hp0, hp1]

@[instance_reducible]
private def gradedAlgebraWitnessGrading (R : Type*) [CommRing R] :
    GradedAlgebra (witnessGrading R) := by
  let p0 : WitnessAlgebra R →ₗ[R] ↥(witnessGrading R 0) :=
    { toFun z := ⟨TrivSqZeroExt.inl z.fst + TrivSqZeroExt.inr (z.snd.1, 0),
        by simp [mem_witnessGrading_zero]⟩
      map_add' a b := by apply Subtype.ext; ext <;> simp
      map_smul' r a := by apply Subtype.ext; ext <;> simp }
  let p1 : WitnessAlgebra R →ₗ[R] ↥(witnessGrading R 1) :=
    { toFun z := ⟨TrivSqZeroExt.inr (0, z.snd.2), by rw [mem_witnessGrading_one]; exact ⟨rfl, rfl⟩⟩
      map_add' a b := by apply Subtype.ext; ext <;> simp
      map_smul' r a := by apply Subtype.ext; ext <;> simp }
  let dec : WitnessAlgebra R →ₗ[R] ⨁ p : ℤ, ↥(witnessGrading R p) :=
    (DirectSum.lof R ℤ (fun p ↦ ↥(witnessGrading R p)) 0).comp p0 +
      (DirectSum.lof R ℤ (fun p ↦ ↥(witnessGrading R p)) 1).comp p1
  refine
    { one_mem := rfl
      mul_mem := fun i j a b ha hb ↦ ?_
      decompose' := dec
      left_inv := fun z ↦ by
        ext <;> simp [dec, p0, p1, DirectSum.lof_eq_of]
      right_inv := fun w ↦ ?_ }
  · rcases eq_or_ne i 0 with rfl | hi0
    · rcases eq_or_ne j 0 with rfl | hj0
      · rw [zero_add, mem_witnessGrading_zero]
        rw [mem_witnessGrading_zero] at ha hb
        simp [TrivSqZeroExt.snd_mul, ha, hb]
      · rcases eq_or_ne j 1 with rfl | hj1
        · rw [zero_add, mem_witnessGrading_one]
          rw [mem_witnessGrading_zero] at ha
          rw [mem_witnessGrading_one] at hb
          exact ⟨by simp [hb.1], by simp [TrivSqZeroExt.snd_mul, hb.1, hb.2]⟩
        · rw [(Submodule.eq_bot_iff _).mp (witnessGrading_eq_bot hj0 hj1) b hb, mul_zero]
          exact zero_mem _
    · rcases eq_or_ne i 1 with rfl | hi1
      · rcases eq_or_ne j 0 with rfl | hj0
        · rw [add_zero, mem_witnessGrading_one]
          rw [mem_witnessGrading_one] at ha
          rw [mem_witnessGrading_zero] at hb
          exact ⟨by simp [ha.1], by simp [TrivSqZeroExt.snd_mul, ha.1, ha.2]⟩
        · rcases eq_or_ne j 1 with rfl | hj1
          · rw [mem_witnessGrading_one] at ha hb
            have hab : a * b = 0 := by ext <;> simp [TrivSqZeroExt.snd_mul, ha.1, hb.1]
            rw [hab]
            exact zero_mem _
          · rw [(Submodule.eq_bot_iff _).mp (witnessGrading_eq_bot hj0 hj1) b hb, mul_zero]
            exact zero_mem _
      · rw [(Submodule.eq_bot_iff _).mp (witnessGrading_eq_bot hi0 hi1) a ha, zero_mul]
        exact zero_mem _
  · induction w using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | of p x =>
      rcases eq_or_ne p 0 with rfl | hp0
      · have hx2 : x.1.snd.2 = 0 := mem_witnessGrading_zero.mp x.2
        have hp0x : p0 x.1 = x := by apply Subtype.ext; ext <;> simp [p0, hx2]
        have hp1x : p1 x.1 = 0 := by apply Subtype.ext; ext <;> simp [p1, hx2]
        simp [dec, DirectSum.lof_eq_of, hp0x, hp1x]
      · rcases eq_or_ne p 1 with rfl | hp1
        · obtain ⟨hxf, hxs1⟩ := mem_witnessGrading_one.mp x.2
          have hp0x : p0 x.1 = 0 := by apply Subtype.ext; ext <;> simp [p0, hxf, hxs1]
          have hp1x : p1 x.1 = x := by apply Subtype.ext; ext <;> simp [p1, hxf, hxs1]
          simp [dec, DirectSum.lof_eq_of, hp0x, hp1x]
        · have hx0 : x = 0 :=
            Subtype.ext ((Submodule.eq_bot_iff _).mp (witnessGrading_eq_bot hp0 hp1) x.1 x.2)
          subst hx0
          simp

private def witnessDiff (R : Type*) [CommRing R] : WitnessAlgebra R →ₗ[R] WitnessAlgebra R where
  toFun z := TrivSqZeroExt.inr (0, z.snd.1)
  map_add' a b := by ext <;> simp
  map_smul' r a := by ext <;> simp

private lemma isDGAlgebra_witness (R : Type*) [CommRing R] :
    @IsDGAlgebra R (WitnessAlgebra R) _ _ _ (witnessGrading R) (gradedAlgebraWitnessGrading R)
      (witnessDiff R) := by
  let _ : GradedAlgebra (witnessGrading R) := gradedAlgebraWitnessGrading R
  refine
    { map_mem := fun {p a} ha ↦ ?_
      sq_zero := fun a ↦ by ext <;> simp [witnessDiff]
      leibniz := fun {p a} ha b ↦ ?_ }
  · rcases eq_or_ne p 0 with rfl | hp0
    · rw [zero_add, mem_witnessGrading_one]
      exact ⟨rfl, rfl⟩
    · rcases eq_or_ne p 1 with rfl | hp1
      · obtain ⟨_, ha1⟩ := mem_witnessGrading_one.mp ha
        have hda : witnessDiff R a = 0 := by ext <;> simp [witnessDiff, ha1]
        rw [hda]
        exact zero_mem _
      · rw [(Submodule.eq_bot_iff _).mp (witnessGrading_eq_bot hp0 hp1) a ha, map_zero]
        exact zero_mem _
  · rcases eq_or_ne p 0 with rfl | hp0
    · ext <;> simp [witnessDiff, TrivSqZeroExt.snd_mul]
      ring
    · rcases eq_or_ne p 1 with rfl | hp1
      · obtain ⟨haf, ha1⟩ := mem_witnessGrading_one.mp ha
        ext <;> simp [witnessDiff, TrivSqZeroExt.snd_mul, haf, ha1]
      · rw [(Submodule.eq_bot_iff _).mp (witnessGrading_eq_bot hp0 hp1) a ha]
        simp

private def witnessHomotopy (R : Type*) [CommRing R] : WitnessAlgebra R →ₗ[R] WitnessAlgebra R where
  toFun z := TrivSqZeroExt.inr (z.snd.2, 0)
  map_add' a b := by ext <;> simp
  map_smul' r a := by ext <;> simp

/-- Over every nontrivial commutative ring `R`, there exists a nontrivial differential graded
`R`-algebra admitting a nonzero closed graded derivation `IsDGDerivation`. -/
theorem exists_nontrivial_isDGDerivation_ne_zero (R : Type u) [CommRing R] [Nontrivial R] :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra R A) (_ : Nontrivial A)
      (𝒜 : ℤ → Submodule R A) (_ : GradedAlgebra 𝒜) (d : A →ₗ[R] A),
      IsDGAlgebra 𝒜 d ∧ ∃ (k : ℤ) (D : A →ₗ[R] A), D ≠ 0 ∧ IsDGDerivation 𝒜 d k D := by
  let _ : GradedAlgebra (witnessGrading R) := gradedAlgebraWitnessGrading R
  have hA : IsDGAlgebra (witnessGrading R) (witnessDiff R) := isDGAlgebra_witness R
  refine ⟨WitnessAlgebra R, inferInstance, inferInstance, inferInstance, witnessGrading R,
    gradedAlgebraWitnessGrading R, witnessDiff R, hA, 1, witnessDiff R, ?_, hA.isDGDerivation_self⟩
  intro h0
  have h10 := LinearMap.congr_fun h0 (TrivSqZeroExt.inr ((1 : R), (0 : R)))
  have h10' : (1 : R) = 0 := congrArg (fun z : WitnessAlgebra R ↦ z.snd.2) h10
  exact one_ne_zero h10'

/-- Over every nontrivial commutative ring `R`, there exists a nontrivial differential graded
`R`-algebra and a graded derivation `D` of degree `-1` that is **not** closed
(`IsGradedDerivation 𝒜 (-1) D ∧ ¬ IsDGDerivation 𝒜 d (-1) D`). -/
theorem exists_nontrivial_isGradedDerivation_not_isDGDerivation (R : Type u) [CommRing R]
    [Nontrivial R] :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra R A) (_ : Nontrivial A)
      (𝒜 : ℤ → Submodule R A) (_ : GradedAlgebra 𝒜) (d : A →ₗ[R] A),
      IsDGAlgebra 𝒜 d ∧ ∃ D : A →ₗ[R] A,
        IsGradedDerivation 𝒜 (-1) D ∧ ¬ IsDGDerivation 𝒜 d (-1) D := by
  let _ : GradedAlgebra (witnessGrading R) := gradedAlgebraWitnessGrading R
  have hA : IsDGAlgebra (witnessGrading R) (witnessDiff R) := isDGAlgebra_witness R
  refine ⟨WitnessAlgebra R, inferInstance, inferInstance, inferInstance, witnessGrading R,
    gradedAlgebraWitnessGrading R, witnessDiff R, hA, witnessHomotopy R, ?_, ?_⟩
  · refine { map_mem := fun {p a} ha ↦ ?_, leibniz := fun {p a} ha b ↦ ?_ }
    · rcases eq_or_ne p 0 with rfl | hp0
      · have ha2 : a.snd.2 = 0 := mem_witnessGrading_zero.mp ha
        have hHa : witnessHomotopy R a = 0 := by ext <;> simp [witnessHomotopy, ha2]
        rw [hHa]
        exact zero_mem _
      · rcases eq_or_ne p 1 with rfl | hp1
        · rw [add_neg_cancel]
          exact rfl
        · rw [(Submodule.eq_bot_iff _).mp (witnessGrading_eq_bot hp0 hp1) a ha, map_zero]
          exact zero_mem _
    · rcases eq_or_ne p 0 with rfl | hp0
      · have ha2 : a.snd.2 = 0 := mem_witnessGrading_zero.mp ha
        ext <;> simp [witnessHomotopy, TrivSqZeroExt.snd_mul, ha2]
      · rcases eq_or_ne p 1 with rfl | hp1
        · obtain ⟨haf, _⟩ := mem_witnessGrading_one.mp ha
          ext <;> simp [witnessHomotopy, TrivSqZeroExt.snd_mul, haf]
          ring
        · rw [(Submodule.eq_bot_iff _).mp (witnessGrading_eq_bot hp0 hp1) a ha]
          simp
  · intro hDG
    have h := hDG.map_d_eq (TrivSqZeroExt.inr ((1 : R), (0 : R)))
    have h' : (0 : R) = -(1 : R) := by
      simpa [witnessDiff, witnessHomotopy] using
        congrArg (fun z : WitnessAlgebra R ↦ z.snd.1) h
    exact one_ne_zero (neg_eq_zero.mp h'.symm)

/-- Over every nontrivial commutative ring `R`, there exists a nontrivial differential graded
`R`-algebra and a homogeneous `R`-linear endomorphism (`LinearMap.id`) that fails
`IsGradedDerivation` for every integer degree `k : ℤ`. -/
theorem exists_nontrivial_not_isGradedDerivation_forall (R : Type u) [CommRing R] [Nontrivial R] :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra R A) (_ : Nontrivial A)
      (𝒜 : ℤ → Submodule R A) (_ : GradedAlgebra 𝒜) (D : A →ₗ[R] A),
      LinearMap.IsHomogeneous D 𝒜 𝒜 0 ∧ ∀ k : ℤ, ¬ IsGradedDerivation 𝒜 k D := by
  let _ : GradedAlgebra (witnessGrading R) := gradedAlgebraWitnessGrading R
  refine ⟨WitnessAlgebra R, inferInstance, inferInstance, inferInstance, witnessGrading R,
    gradedAlgebraWitnessGrading R, LinearMap.id, LinearMap.isHomogeneous_id _, fun k hk ↦ ?_⟩
  have h1 : (LinearMap.id : WitnessAlgebra R →ₗ[R] WitnessAlgebra R) 1 = 0 := hk.map_one
  exact one_ne_zero h1

/-- Over every nontrivial commutative ring `R`, there exists a nontrivial differential graded
`R`-algebra and two distinct morphisms `f ≠ g` linked by a nonzero `DGAlgDerivationHomotopy f g`. -/
theorem exists_nontrivial_dgAlgDerivationHomotopy_ne (R : Type u) [CommRing R] [Nontrivial R] :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra R A) (_ : Nontrivial A)
      (𝒜 : ℤ → Submodule R A) (_ : GradedAlgebra 𝒜) (d : A →ₗ[R] A)
      (hA : IsDGAlgebra 𝒜 d) (f g : DGAlgHom hA hA) (H : DGAlgDerivationHomotopy f g),
      f ≠ g ∧ H.toLinearMap ≠ 0 := by
  let _ : GradedAlgebra (witnessGrading R) := gradedAlgebraWitnessGrading R
  have hA : IsDGAlgebra (witnessGrading R) (witnessDiff R) := isDGAlgebra_witness R
  let f : DGAlgHom hA hA := DGAlgHom.id hA
  let gAlg : WitnessAlgebra R →ₐ[R] WitnessAlgebra R :=
    (TrivSqZeroExt.inlAlgHom R R (R × R)).comp (TrivSqZeroExt.fstHom R R (R × R))
  let gGrad : witnessGrading R →ₐᵍ[R] witnessGrading R :=
    { toAlgHom := gAlg
      map_mem := fun {p z} hz ↦ by
        rcases eq_or_ne p 0 with rfl | hp0
        · exact rfl
        · rcases eq_or_ne p 1 with rfl | hp1
          · obtain ⟨hzf, _⟩ := mem_witnessGrading_one.mp hz
            simp [gAlg, hzf]
          · rw [(Submodule.eq_bot_iff _).mp (witnessGrading_eq_bot hp0 hp1) z hz, map_zero]
            exact zero_mem _ }
  let g : DGAlgHom hA hA :=
    { toGradedAlgHom := gGrad
      map_d' z := by ext <;> simp [gGrad, gAlg, witnessDiff] }
  let H : DGAlgDerivationHomotopy f g :=
    { toLinearMap := witnessHomotopy R
      map_mem' := fun {p a} ha ↦ by
        rcases eq_or_ne p 0 with rfl | hp0
        · have ha2 : a.snd.2 = 0 := mem_witnessGrading_zero.mp ha
          have hHa : witnessHomotopy R a = 0 := by ext <;> simp [witnessHomotopy, ha2]
          rw [hHa]
          exact zero_mem _
        · rcases eq_or_ne p 1 with rfl | hp1
          · rw [sub_self]
            exact rfl
          · rw [(Submodule.eq_bot_iff _).mp (witnessGrading_eq_bot hp0 hp1) a ha, map_zero]
            exact zero_mem _
      leibniz' := fun {p a} ha b ↦ by
        rcases eq_or_ne p 0 with rfl | hp0
        · have ha2 : a.snd.2 = 0 := mem_witnessGrading_zero.mp ha
          ext <;> simp [witnessHomotopy, f, g, gGrad, gAlg, TrivSqZeroExt.snd_mul, ha2]
        · rcases eq_or_ne p 1 with rfl | hp1
          · obtain ⟨haf, _⟩ := mem_witnessGrading_one.mp ha
            ext <;> simp [witnessHomotopy, f, g, gGrad, gAlg, TrivSqZeroExt.snd_mul, haf]
            ring
          · rw [(Submodule.eq_bot_iff _).mp (witnessGrading_eq_bot hp0 hp1) a ha]
            simp [f]
      homotopy' := fun a ↦ by
        have hfa : f a = a := DGAlgHom.id_apply hA a
        have hga : g a = gAlg a := rfl
        rw [hfa, hga]
        ext <;> simp [gAlg, witnessHomotopy, witnessDiff] }
  refine ⟨WitnessAlgebra R, inferInstance, inferInstance, inferInstance, witnessGrading R,
    gradedAlgebraWitnessGrading R, witnessDiff R, hA, f, g, H, ?_, ?_⟩
  · intro hfg
    have h1 := DFunLike.congr_fun hfg (TrivSqZeroExt.inr ((1 : R), (0 : R)))
    have h1' : (1 : R) = 0 := by
      simpa [f, g, gGrad, gAlg] using congrArg (fun z : WitnessAlgebra R ↦ z.snd.1) h1
    exact one_ne_zero h1'
  · intro hH0
    have h1 := LinearMap.congr_fun hH0 (TrivSqZeroExt.inr ((0 : R), (1 : R)))
    have h1' : (1 : R) = 0 := congrArg (fun z : WitnessAlgebra R ↦ z.snd.1) h1
    exact one_ne_zero h1'

/-- Over every nontrivial commutative ring `R`, there exists a nontrivial differential graded
`R`-algebra, a morphism `f`, and a homogeneous `R`-linear map (`LinearMap.id`) failing
`IsRelativeGradedDerivation f f`. -/
theorem exists_nontrivial_not_isRelativeGradedDerivation (R : Type u) [CommRing R] [Nontrivial R] :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra R A) (_ : Nontrivial A)
      (𝒜 : ℤ → Submodule R A) (_ : GradedAlgebra 𝒜) (d : A →ₗ[R] A)
      (hA : IsDGAlgebra 𝒜 d) (f : DGAlgHom hA hA) (H : A →ₗ[R] A),
      LinearMap.IsHomogeneous H 𝒜 𝒜 0 ∧ ¬ IsRelativeGradedDerivation f f H := by
  let _ : GradedAlgebra (witnessGrading R) := gradedAlgebraWitnessGrading R
  have hA : IsDGAlgebra (witnessGrading R) (witnessDiff R) := isDGAlgebra_witness R
  refine ⟨WitnessAlgebra R, inferInstance, inferInstance, inferInstance, witnessGrading R,
    gradedAlgebraWitnessGrading R, witnessDiff R, hA, DGAlgHom.id hA, LinearMap.id,
    LinearMap.isHomogeneous_id _, fun hH ↦ ?_⟩
  have h1 : (LinearMap.id : WitnessAlgebra R →ₗ[R] WitnessAlgebra R) 1 = 0 := hH.map_one
  exact one_ne_zero h1

end Witnesses

end TauCeti
