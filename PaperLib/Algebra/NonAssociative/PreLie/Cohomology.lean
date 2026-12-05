module

public import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import PaperLib.Topology.LeibnizCohomology.ChevalleyComparison.LowDegree
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.LinearAlgebra.Alternating.Derivation

/-!
# Right Pre-Lie Bimodules and Dzhumadil'daev's Right Pre-Lie Cohomology

This module develops Gerstenhaber's bimodule representation theory and Dzhumadil'daev's full-degree
cochain complex and cohomology for right pre-Lie algebras over an arbitrary commutative ring `R`,
without characteristic or invertibility assumptions:

1. **Right pre-Lie bimodules and induced Lie modules**:
   over a right pre-Lie `R`-algebra `P`, we define `RightPreLieBimodule R P N` via left and right
   `R`-bilinear actions `(lact, ract)` satisfying Gerstenhaber's two associator-symmetry
   identities, construct the regular bimodule `RightPreLieBimodule.self R P` and trivial bimodule
   `RightPreLieBimodule.zero R P N`, and equip the type synonym
   `RightPreLieBimodule.LieModuleCarrier R P N B` with the commutator Lie action
   `⁅x, n⁆ = B.lact x n - B.ract n x` (`RightPreLieBimodule.toLieModule`).
2. **Dzhumadil'daev's cochain complex and Cartan calculus**:
   we define the graded cochain modules `RightPreLieCochain R P N` (`C^0 = 0`,
   `C^{m+1} = Hom_R(P, Alt_R^m(P, N))`), the coboundary `rightPreLieCoboundary`, explicit
   evaluation formulas in general degree and degrees `1, 2, 3`, left insertion `preLieInterior`,
   the coadjoint action `preLieCoadjoint`, Cartan's magic homotopy formula
   `preLieInterior_coboundary`, the Lie–insertion commutator `preLieCoadjoint_preLieInterior`, the
   coadjoint commutator `preLieCoadjoint_commutator`, coboundary equivariance
   `preLieCoadjoint_coboundary`, and an inductive Cartan proof of the square-zero identity
   `rightPreLieCoboundary_comp_rightPreLieCoboundary = 0`.
3. **Categorical cochain complex, cohomology, and non-associative witness**:
   we package the complex as `rightPreLieCochainComplex R P N B` in
   `CochainComplex (ModuleCat R) ℕ`, define `rightPreLieCocycles`, `rightPreLieCoboundaries`,
   `rightPreLieCohomology`, and the quotient class map `rightPreLieCohomology.mk`
   (`rightPreLieCohomology.mk_surjective`, `rightPreLieCohomology.mk_eq_zero_iff`), and exhibit
   a concrete two-dimensional non-associative right pre-Lie algebra with nontrivial degree-`1`
   cohomology over every nontrivial commutative ring.

## Main declarations

- `RightPreLieBimodule`, `RightPreLieBimodule.self`, `RightPreLieBimodule.zero`,
  `RightPreLieBimodule.LieModuleCarrier`, `RightPreLieBimodule.toLieModule`: right pre-Lie
  bimodules and their induced Lie modules.
- `RightPreLieCochain`, `rightPreLieCoboundary`, `rightPreLieCoboundary_succ_apply`,
  `rightPreLieCoboundary_one_apply`, `rightPreLieCoboundary_two_apply`,
  `rightPreLieCoboundary_three_apply`: Dzhumadil'daev cochains and coboundary operators.
- `preLieInterior`, `preLieCoadjoint`, `preLieInterior_coboundary`,
  `preLieCoadjoint_preLieInterior`, `preLieCoadjoint_commutator`, `preLieCoadjoint_coboundary`,
  `rightPreLieCoboundary_comp_rightPreLieCoboundary`: Cartan calculus and square-zero theorem.
- `rightPreLieCochainComplex`, `rightPreLieCocycles`, `rightPreLieCoboundaries`,
  `rightPreLieCohomology`, `rightPreLieCohomology.mk`, `rightPreLieCohomology.mk_surjective`,
  `rightPreLieCohomology.mk_eq_zero_iff`: categorical cochain complex and cohomology API.
-/

universe u v w

@[expose] public section

/-! ### Section 1: Right Pre-Lie Bimodules and Induced Lie Modules -/

/-- A right pre-Lie bimodule over a right pre-Lie `R`-algebra `P` is an `R`-module `N` equipped
with `R`-bilinear left and right actions `lact : P →ₗ[R] N →ₗ[R] N` and
`ract : N →ₗ[R] P →ₗ[R] N` satisfying Gerstenhaber's two associator-symmetry identities. -/
@[ext]
structure RightPreLieBimodule (R : Type u) (P : Type v) (N : Type w) [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N] where
  /-- Left `R`-bilinear action `P × N → N`. -/
  lact : P →ₗ[R] N →ₗ[R] N
  /-- Right `R`-bilinear action `N × P → N`. -/
  ract : N →ₗ[R] P →ₗ[R] N
  /-- Left-right associator symmetry identity:
  `lact (a * b) n - lact a (lact b n) = ract (lact a n) b - lact a (ract n b)`. -/
  lact_assoc_symm : ∀ (a b : P) (n : N),
    lact (a * b) n - lact a (lact b n) = ract (lact a n) b - lact a (ract n b)
  /-- Right-right associator symmetry identity:
  `ract (ract n a) b - ract n (a * b) = ract (ract n b) a - ract n (b * a)`. -/
  ract_assoc_symm : ∀ (n : N) (a b : P),
    ract (ract n a) b - ract n (a * b) = ract (ract n b) a - ract n (b * a)

namespace RightPreLieBimodule

section CanonicalBimodules

variable (R : Type u) (P : Type v) [CommRing R] [RightPreLieRing P] [RightPreLieAlgebra R P]

/-- Every right pre-Lie `R`-algebra `P` is a right pre-Lie bimodule over itself via its left and
right multiplication maps. -/
def self : RightPreLieBimodule R P P where
  lact := LinearMap.mul R P
  ract := LinearMap.mul R P
  lact_assoc_symm a b n := by
    simpa [associator_apply] using RightPreLieRing.assoc_symm a b n
  ract_assoc_symm n a b := by
    simpa [associator_apply] using RightPreLieRing.assoc_symm n a b

/-- Evaluating the left action of `RightPreLieBimodule.self R P` gives `a * b`. -/
@[simp, grind =]
theorem self_lact_apply (a b : P) : (self R P).lact a b = a * b := rfl

/-- Evaluating the right action of `RightPreLieBimodule.self R P` gives `a * b`. -/
@[simp, grind =]
theorem self_ract_apply (a b : P) : (self R P).ract a b = a * b := rfl

variable (N : Type w) [AddCommGroup N] [Module R N]

/-- The trivial (zero) right pre-Lie `P`-bimodule structure on an `R`-module `N`. -/
def zero : RightPreLieBimodule R P N where
  lact := 0
  ract := 0
  lact_assoc_symm _ _ _ := by simp
  ract_assoc_symm _ _ _ := by simp

/-- The left action of `RightPreLieBimodule.zero R P N` vanishes. -/
@[simp, grind =]
theorem zero_lact : (zero R P N).lact = 0 := rfl

/-- The right action of `RightPreLieBimodule.zero R P N` vanishes. -/
@[simp, grind =]
theorem zero_ract : (zero R P N).ract = 0 := rfl

/-- `RightPreLieBimodule R P N` is inhabited by `zero R P N`. -/
instance instInhabited : Inhabited (RightPreLieBimodule R P N) := ⟨zero R P N⟩

end CanonicalBimodules

section InducedLieModule

variable (R : Type u) (P : Type v) (N : Type w) [CommRing R]
variable [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]

/-- Type synonym equipping `N` with the commutator Lie `P`-module structure
`⁅x, n⁆ = B.lact x n - B.ract n x` induced by a right pre-Lie bimodule `B`. -/
@[nolint unusedArguments]
def LieModuleCarrier (_B : RightPreLieBimodule R P N) : Type w := N

namespace LieModuleCarrier

variable {R P N}

/-- Canonical equivalence between `N` and `LieModuleCarrier R P N B`. -/
def ofCarrier (B : RightPreLieBimodule R P N) : N ≃ LieModuleCarrier R P N B :=
  Equiv.refl N

/-- Additive commutative group structure on `LieModuleCarrier R P N B` inherited from `N`. -/
instance instAddCommGroup (B : RightPreLieBimodule R P N) :
    AddCommGroup (LieModuleCarrier R P N B) :=
  inferInstanceAs (AddCommGroup N)

/-- `R`-module structure on `LieModuleCarrier R P N B` inherited from `N`. -/
instance instModule (B : RightPreLieBimodule R P N) :
    Module R (LieModuleCarrier R P N B) :=
  inferInstanceAs (Module R N)

/-- Lie bracket action `⁅x, n⁆ = B.lact x n - B.ract n x` on `LieModuleCarrier R P N B`. -/
instance instBracket (B : RightPreLieBimodule R P N) :
    Bracket P (LieModuleCarrier R P N B) where
  bracket x n := ofCarrier B (B.lact x ((ofCarrier B).symm n) - B.ract ((ofCarrier B).symm n) x)

@[simp]
theorem symm_zero (B : RightPreLieBimodule R P N) :
    (ofCarrier B).symm (0 : LieModuleCarrier R P N B) = 0 := rfl

@[simp]
theorem symm_add (B : RightPreLieBimodule R P N) (m n : LieModuleCarrier R P N B) :
    (ofCarrier B).symm (m + n) = (ofCarrier B).symm m + (ofCarrier B).symm n := rfl

@[simp]
theorem symm_smul (B : RightPreLieBimodule R P N) (r : R) (n : LieModuleCarrier R P N B) :
    (ofCarrier B).symm (r • n) = r • (ofCarrier B).symm n := rfl

/-- Formula for the commutator Lie module action under `(ofCarrier B).symm`. -/
@[simp, grind =]
theorem symm_lie (B : RightPreLieBimodule R P N) (x : P) (n : LieModuleCarrier R P N B) :
    (ofCarrier B).symm ⁅x, n⁆ =
      B.lact x ((ofCarrier B).symm n) - B.ract ((ofCarrier B).symm n) x := rfl

/-- Formula for the commutator Lie module action on `ofCarrier B n`. -/
@[simp, grind =]
theorem lie_ofCarrier (B : RightPreLieBimodule R P N) (x : P) (n : N) :
    ⁅x, ofCarrier B n⁆ = ofCarrier B (B.lact x n - B.ract n x) := rfl

/-- Left additivity of the induced Lie module action on `LieModuleCarrier R P N B`. -/
theorem add_lie (B : RightPreLieBimodule R P N) (x y : P) (n : LieModuleCarrier R P N B) :
    ⁅x + y, n⁆ = ⁅x, n⁆ + ⁅y, n⁆ :=
  (ofCarrier B).symm.injective <| by
    simp only [symm_lie, symm_add, map_add, LinearMap.add_apply]; abel

/-- Right additivity of the induced Lie module action on `LieModuleCarrier R P N B`. -/
theorem lie_add (B : RightPreLieBimodule R P N) (x : P) (m n : LieModuleCarrier R P N B) :
    ⁅x, m + n⁆ = ⁅x, m⁆ + ⁅x, n⁆ :=
  (ofCarrier B).symm.injective <| by
    simp only [symm_lie, symm_add, map_add, LinearMap.add_apply]; abel

/-- Leibniz (Jacobi) identity for the induced Lie module action on `LieModuleCarrier R P N B`. -/
theorem leibniz_lie (B : RightPreLieBimodule R P N) (x y : P) (n : LieModuleCarrier R P N B) :
    ⁅x, ⁅y, n⁆⁆ = ⁅⁅x, y⁆, n⁆ + ⁅y, ⁅x, n⁆⁆ := by
  apply (ofCarrier B).symm.injective
  set m := (ofCarrier B).symm n
  have h1 := B.lact_assoc_symm x y m
  have h2 := B.lact_assoc_symm y x m
  have h3 := B.ract_assoc_symm m y x
  simp only [symm_lie, symm_add, map_sub, LinearMap.sub_apply, Ring.lie_def x y]
  grind

/-- Left `R`-linearity of the induced Lie module action on `LieModuleCarrier R P N B`. -/
theorem smul_lie (B : RightPreLieBimodule R P N) (r : R) (x : P)
    (n : LieModuleCarrier R P N B) : ⁅r • x, n⁆ = r • ⁅x, n⁆ :=
  (ofCarrier B).symm.injective <| by simp [symm_lie, smul_sub]

/-- Right `R`-linearity of the induced Lie module action on `LieModuleCarrier R P N B`. -/
theorem lie_smul (B : RightPreLieBimodule R P N) (r : R) (x : P)
    (n : LieModuleCarrier R P N B) : ⁅x, r • n⁆ = r • ⁅x, n⁆ :=
  (ofCarrier B).symm.injective <| by simp [symm_lie, smul_sub]

/-- `LieRingModule` instance on `LieModuleCarrier R P N B`. -/
instance instLieRingModule (B : RightPreLieBimodule R P N) :
    LieRingModule P (LieModuleCarrier R P N B) where
  add_lie := add_lie B
  lie_add := lie_add B
  leibniz_lie := leibniz_lie B

end LieModuleCarrier

/-- Induced `LieModule R P` instance on `RightPreLieBimodule.LieModuleCarrier R P N B` via the
commutator action `⁅x, n⁆ = B.lact x n - B.ract n x`. -/
instance toLieModule (B : RightPreLieBimodule R P N) :
    LieModule R P (LieModuleCarrier R P N B) where
  smul_lie := LieModuleCarrier.smul_lie B
  lie_smul := LieModuleCarrier.lie_smul B

end InducedLieModule

/-- On the regular bimodule `self R P`, every diagonal bracket
`⁅x, LieModuleCarrier.ofCarrier (self R P) x⁆` vanishes. -/
theorem LieModuleCarrier.self_lie_self (R : Type u) {P : Type v} [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] (x : P) :
    ⁅x, LieModuleCarrier.ofCarrier (self R P) x⁆ = 0 :=
  (LieModuleCarrier.ofCarrier (self R P)).symm.injective <| by
    rw [LieModuleCarrier.symm_lie, LieModuleCarrier.symm_zero]
    exact sub_self (x * x)

end RightPreLieBimodule

/-! ### Section 2: Dzhumadil'daev Cochains, Coboundary, and Cartan Calculus -/

section CochainsAndCoboundary

/-- Degree-`n` cochain `R`-module `C^n(P; N)` of Dzhumadil'daev's right pre-Lie cochain complex:
`C^0(P; N) = 0` (`PUnit`) and `C^{m+1}(P; N) = Hom_R(P, Alt_R^m(P, N))`. -/
abbrev RightPreLieCochain (R : Type u) (P : Type v) (N : Type w) [CommRing R]
    [AddCommMonoid P] [Module R P] [AddCommGroup N] [Module R N] : ℕ → Type (max v w)
  | 0 => PUnit.{max v w + 1}
  | m + 1 => P →ₗ[R] AlternatingMap R P N (Fin m)

/-- Additive commutative group structure on `RightPreLieCochain R P N n`. -/
instance instAddCommGroupRightPreLieCochain (R : Type u) (P : Type v) (N : Type w) [CommRing R]
    [AddCommMonoid P] [Module R P] [AddCommGroup N] [Module R N] :
    ∀ n : ℕ, AddCommGroup (RightPreLieCochain R P N n)
  | 0 => PUnit.addCommGroup
  | _ + 1 => LinearMap.addCommGroup

/-- `R`-module structure on `RightPreLieCochain R P N n`. -/
instance instModuleRightPreLieCochain (R : Type u) (P : Type v) (N : Type w) [CommRing R]
    [AddCommMonoid P] [Module R P] [AddCommGroup N] [Module R N] :
    ∀ n : ℕ, Module R (RightPreLieCochain R P N n)
  | 0 => PUnit.module
  | _ + 1 => LinearMap.module

/-- Degree-`0` right pre-Lie cochains form a subsingleton. -/
instance instSubsingletonRightPreLieCochainZero (R : Type u) (P : Type v) (N : Type w)
    [CommRing R] [AddCommMonoid P] [Module R P] [AddCommGroup N] [Module R N] :
    Subsingleton (RightPreLieCochain R P N 0) :=
  inferInstanceAs (Subsingleton PUnit.{max v w + 1})

end CochainsAndCoboundary

end

public section

namespace RightPreLieCochain

/-- First summand of Dzhumadil'daev's coboundary: left action `a₀ · f(vᵢ)(v_{\hat{i}})`. -/
def coboundaryTerm1 (R : Type u) (P : Type v) (N : Type w) [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (m : ℕ) :
    (P →ₗ[R] AlternatingMap R P N (Fin m)) →ₗ[R]
      (P →ₗ[R] AlternatingMap R P N (Fin (m + 1))) where
  toFun f :=
    { toFun := fun a₀ ↦
        AlternatingMap.alternatizeUncurryFin
          ((LinearMap.compAlternatingMapₗ R (B.lact a₀)).comp f)
      map_add' := fun a₀ b₀ ↦ by
        have h : (LinearMap.compAlternatingMapₗ R (B.lact (a₀ + b₀))).comp f =
            (LinearMap.compAlternatingMapₗ R (B.lact a₀)).comp f +
              (LinearMap.compAlternatingMapₗ R (B.lact b₀)).comp f := by
          ext x v; simp
        rw [h, AlternatingMap.alternatizeUncurryFin_add]
      map_smul' := fun r a₀ ↦ by
        have h : (LinearMap.compAlternatingMapₗ R (B.lact (r • a₀))).comp f =
            r • ((LinearMap.compAlternatingMapₗ R (B.lact a₀)).comp f) := by
          ext x v; simp
        rw [h, AlternatingMap.alternatizeUncurryFin_smul, RingHom.id_apply] }
  map_add' f g := LinearMap.ext fun a₀ ↦ by
    have h : (LinearMap.compAlternatingMapₗ R (B.lact a₀)).comp (f + g) =
        (LinearMap.compAlternatingMapₗ R (B.lact a₀)).comp f +
          (LinearMap.compAlternatingMapₗ R (B.lact a₀)).comp g := by
      ext x v; simp
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [h, AlternatingMap.alternatizeUncurryFin_add]
  map_smul' r f := LinearMap.ext fun a₀ ↦ by
    have h : (LinearMap.compAlternatingMapₗ R (B.lact a₀)).comp (r • f) =
        r • ((LinearMap.compAlternatingMapₗ R (B.lact a₀)).comp f) := by
      ext x v; simp
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
    rw [h, AlternatingMap.alternatizeUncurryFin_smul]

/-- Second summand of Dzhumadil'daev's coboundary: multiplied first slot
`f(a₀ * vᵢ)(v_{\hat{i}})`. -/
def coboundaryTerm2 (R : Type u) (P : Type v) (N : Type w) [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (m : ℕ) :
    (P →ₗ[R] AlternatingMap R P N (Fin m)) →ₗ[R]
      (P →ₗ[R] AlternatingMap R P N (Fin (m + 1))) where
  toFun f :=
    { toFun := fun a₀ ↦
        AlternatingMap.alternatizeUncurryFin (f.comp (LinearMap.mulLeft R a₀))
      map_add' := fun a₀ b₀ ↦ by
        have h : f.comp (LinearMap.mulLeft R (a₀ + b₀)) =
            f.comp (LinearMap.mulLeft R a₀) + f.comp (LinearMap.mulLeft R b₀) := by
          ext x v; simp [add_mul]
        rw [h, AlternatingMap.alternatizeUncurryFin_add]
      map_smul' := fun r a₀ ↦ by
        have h : f.comp (LinearMap.mulLeft R (r • a₀)) =
            r • (f.comp (LinearMap.mulLeft R a₀)) := by
          ext x v; simp [smul_mul_assoc]
        rw [h, AlternatingMap.alternatizeUncurryFin_smul, RingHom.id_apply] }
  map_add' f g := LinearMap.ext fun a₀ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [LinearMap.add_comp, AlternatingMap.alternatizeUncurryFin_add]
  map_smul' r f := LinearMap.ext fun a₀ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
    rw [LinearMap.smul_comp, AlternatingMap.alternatizeUncurryFin_smul]

/-- Bracket-contraction coboundary term on alternating maps, equal to the negated trivial-module
Chevalley–Eilenberg differential in positive degrees. -/
def bracketCoboundaryTerm (R : Type u) (P : Type v) (N : Type w) [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N] :
    (m : ℕ) → AlternatingMap R P N (Fin m) →ₗ[R] AlternatingMap R P N (Fin (m + 1))
  | 0 => 0
  | k + 1 =>
    -((LeibnizBimodule.trivial R P N).chevalleyCoboundary
      LeibnizBimodule.isSymmetric_trivial (k + 1))

/-- Pointwise evaluation formula for `bracketCoboundaryTerm`. -/
theorem bracketCoboundaryTerm_apply {R : Type u} {P : Type v} {N : Type w} [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (m : ℕ) (ω : AlternatingMap R P N (Fin m)) (v : Fin (m + 1) → P) :
    bracketCoboundaryTerm R P N m ω v =
      ∑ i : Fin m, ∑ j ∈ Finset.Ici i,
        (-1 : ℤ) ^ i.val •
          ω (Function.update (i.castSucc.removeNth v) j ⁅v i.castSucc, v j.succ⁆) := by
  cases m with
  | zero => simp [bracketCoboundaryTerm]
  | succ k =>
    rw [bracketCoboundaryTerm, LinearMap.neg_apply, neg_apply,
      LeibnizBimodule.chevalleyCoboundary_apply,
      LeibnizBimodule.coboundary_apply_of_isSymmetric LeibnizBimodule.isSymmetric_trivial]
    simp only [LeibnizBimodule.trivial_lact, LinearMap.zero_apply, smul_zero, Finset.sum_const_zero,
      zero_add, AlternatingMap.coe_multilinearMap, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ, mul_neg_one, neg_smul, neg_neg]

/-- Third summand of Dzhumadil'daev's coboundary: Lie bracket contractions among alternating
arguments. -/
def coboundaryTerm3 (R : Type u) (P : Type v) (N : Type w) [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (m : ℕ) :
    (P →ₗ[R] AlternatingMap R P N (Fin m)) →ₗ[R]
      (P →ₗ[R] AlternatingMap R P N (Fin (m + 1))) where
  toFun f := (bracketCoboundaryTerm R P N m).comp f
  map_add' f g := LinearMap.ext fun a₀ ↦ map_add (bracketCoboundaryTerm R P N m) (f a₀) (g a₀)
  map_smul' r f := LinearMap.ext fun a₀ ↦ map_smul (bracketCoboundaryTerm R P N m) r (f a₀)

/-- Auxiliary `R`-linear map `x ↦ (v ↦ B.ract (ω v) x)` pairing an alternating map with the right
bimodule action. -/
def ractAlternatingMap (R : Type u) (P : Type v) (N : Type w) [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) {m : ℕ} (ω : AlternatingMap R P N (Fin m)) :
    P →ₗ[R] AlternatingMap R P N (Fin m) where
  toFun x := (B.ract.flip x).compAlternatingMap ω
  map_add' x y := by ext v; simp
  map_smul' r x := by ext v; simp

/-- Fourth summand of Dzhumadil'daev's coboundary: right action
`B.ract (f a₀ v_{\hat{i}}) (vᵢ)`. -/
def coboundaryTerm4 (R : Type u) (P : Type v) (N : Type w) [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (m : ℕ) :
    (P →ₗ[R] AlternatingMap R P N (Fin m)) →ₗ[R]
      (P →ₗ[R] AlternatingMap R P N (Fin (m + 1))) where
  toFun f :=
    { toFun := fun a₀ ↦
        AlternatingMap.alternatizeUncurryFin (ractAlternatingMap R P N B (f a₀))
      map_add' := fun a₀ b₀ ↦ by
        have h : ractAlternatingMap R P N B (f (a₀ + b₀)) =
            ractAlternatingMap R P N B (f a₀) + ractAlternatingMap R P N B (f b₀) := by
          ext x v; simp [ractAlternatingMap]
        rw [h, AlternatingMap.alternatizeUncurryFin_add]
      map_smul' := fun r a₀ ↦ by
        have h : ractAlternatingMap R P N B (f (r • a₀)) =
            r • ractAlternatingMap R P N B (f a₀) := by
          ext x v; simp [ractAlternatingMap]
        rw [h, AlternatingMap.alternatizeUncurryFin_smul, RingHom.id_apply] }
  map_add' f g := LinearMap.ext fun a₀ ↦ by
    have h : ractAlternatingMap R P N B (f a₀ + g a₀) =
        ractAlternatingMap R P N B (f a₀) + ractAlternatingMap R P N B (g a₀) := by
      ext x v; simp [ractAlternatingMap]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [h, AlternatingMap.alternatizeUncurryFin_add]
  map_smul' r f := LinearMap.ext fun a₀ ↦ by
    have h : ractAlternatingMap R P N B (r • f a₀) =
        r • ractAlternatingMap R P N B (f a₀) := by
      ext x v; simp [ractAlternatingMap]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
    rw [h, AlternatingMap.alternatizeUncurryFin_smul]

end RightPreLieCochain

end

@[expose] public section

section CochainsAndCoboundary

/-- Dzhumadil'daev's degree-`n` right pre-Lie coboundary operator
`δ^n : C^n(P; N) →ₗ[R] C^{n+1}(P; N)` with coefficients in `B : RightPreLieBimodule R P N`. -/
def rightPreLieCoboundary (R : Type u) (P : Type v) (N : Type w) [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) :
    (n : ℕ) → RightPreLieCochain R P N n →ₗ[R] RightPreLieCochain R P N (n + 1)
  | 0 => 0
  | m + 1 =>
    RightPreLieCochain.coboundaryTerm1 R P N B m - RightPreLieCochain.coboundaryTerm2 R P N m +
      RightPreLieCochain.coboundaryTerm3 R P N m + RightPreLieCochain.coboundaryTerm4 R P N B m

/-- In degree `0`, `rightPreLieCoboundary` vanishes identically. -/
@[simp]
theorem rightPreLieCoboundary_zero {R : Type u} {P : Type v} {N : Type w} [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) :
    rightPreLieCoboundary R P N B 0 = 0 := rfl

/-- Pointwise evaluation formula for `rightPreLieCoboundary R P N B (m + 1)`. -/
@[grind =]
theorem rightPreLieCoboundary_succ_apply {R : Type u} {P : Type v} {N : Type w} [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (m : ℕ)
    (f : RightPreLieCochain R P N (m + 1)) (a₀ : P) (v : Fin (m + 1) → P) :
    (rightPreLieCoboundary R P N B (m + 1) f) a₀ v =
      (∑ i : Fin (m + 1), (-1 : ℤ) ^ i.val • B.lact a₀ (f (v i) (i.removeNth v))) -
      (∑ i : Fin (m + 1), (-1 : ℤ) ^ i.val • f (a₀ * v i) (i.removeNth v)) +
      (∑ i : Fin m, ∑ j ∈ Finset.Ici i,
        (-1 : ℤ) ^ i.val •
          (f a₀) (Function.update (i.castSucc.removeNth v) j ⁅v i.castSucc, v j.succ⁆)) +
      ∑ i : Fin (m + 1), (-1 : ℤ) ^ i.val • B.ract (f a₀ (i.removeNth v)) (v i) := by
  simp only [rightPreLieCoboundary, LinearMap.add_apply, LinearMap.sub_apply,
    RightPreLieCochain.coboundaryTerm1, RightPreLieCochain.coboundaryTerm2,
    RightPreLieCochain.coboundaryTerm3, RightPreLieCochain.coboundaryTerm4,
    RightPreLieCochain.ractAlternatingMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_comp,
    Function.comp_apply, add_apply, sub_apply, AlternatingMap.alternatizeUncurryFin_apply,
    LinearMap.compAlternatingMapₗ_apply, LinearMap.compAlternatingMap_apply,
    LinearMap.mulLeft_apply, LinearMap.flip_apply, RightPreLieCochain.bracketCoboundaryTerm_apply]

/-- Explicit degree-`1` coboundary evaluation formula
`(δ^1 f)(a₀; a₁) = B.lact a₀ (f a₁ 0) - f (a₀ * a₁) 0 + B.ract (f a₀ 0) a₁`. -/
theorem rightPreLieCoboundary_one_apply {R : Type u} {P : Type v} {N : Type w} [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (f : RightPreLieCochain R P N 1) (a₀ a₁ : P) :
    (rightPreLieCoboundary R P N B 1 f) a₀ ![a₁] =
      B.lact a₀ (f a₁ 0) - f (a₀ * a₁) 0 + B.ract (f a₀ 0) a₁ := by
  rw [rightPreLieCoboundary_succ_apply]
  have hr0 : (0 : Fin 1).removeNth ![a₁] = 0 := Subsingleton.elim _ _
  simp [hr0]

/-- Explicit degree-`2` coboundary evaluation formula `(δ^2 f)(a₀; a₁, a₂)`. -/
theorem rightPreLieCoboundary_two_apply {R : Type u} {P : Type v} {N : Type w} [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (f : RightPreLieCochain R P N 2) (a₀ a₁ a₂ : P) :
    (rightPreLieCoboundary R P N B 2 f) a₀ ![a₁, a₂] =
      B.lact a₀ (f a₁ ![a₂]) - B.lact a₀ (f a₂ ![a₁]) -
      f (a₀ * a₁) ![a₂] + f (a₀ * a₂) ![a₁] +
      f a₀ ![⁅a₁, a₂⁆] +
      B.ract (f a₀ ![a₂]) a₁ - B.ract (f a₀ ![a₁]) a₂ := by
  rw [rightPreLieCoboundary_succ_apply]
  have hr0 : (0 : Fin 2).removeNth ![a₁, a₂] = ![a₂] := by ext k; fin_cases k; rfl
  have hr1 : (1 : Fin 2).removeNth ![a₁, a₂] = ![a₁] := by ext k; fin_cases k; rfl
  have hI0 : Finset.Ici (0 : Fin 1) = {0} := by ext k; fin_cases k; simp
  have hu00 : Function.update ![a₂] (0 : Fin 1) ⁅a₁, a₂⁆ = ![⁅a₁, a₂⁆] := by
    ext k; fin_cases k; rfl
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, hr0, hr1,
    Fin.castSucc_zero, Fin.succ_zero_eq_one, hI0, Finset.sum_singleton, hu00]
  abel

/-- Explicit degree-`3` coboundary evaluation formula `(δ^3 f)(a₀; a₁, a₂, a₃)`. -/
theorem rightPreLieCoboundary_three_apply {R : Type u} {P : Type v} {N : Type w} [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (f : RightPreLieCochain R P N 3) (a₀ a₁ a₂ a₃ : P) :
    (rightPreLieCoboundary R P N B 3 f) a₀ ![a₁, a₂, a₃] =
      B.lact a₀ (f a₁ ![a₂, a₃]) - B.lact a₀ (f a₂ ![a₁, a₃]) + B.lact a₀ (f a₃ ![a₁, a₂]) -
      f (a₀ * a₁) ![a₂, a₃] + f (a₀ * a₂) ![a₁, a₃] - f (a₀ * a₃) ![a₁, a₂] +
      f a₀ ![⁅a₁, a₂⁆, a₃] + f a₀ ![a₂, ⁅a₁, a₃⁆] - f a₀ ![a₁, ⁅a₂, a₃⁆] +
      B.ract (f a₀ ![a₂, a₃]) a₁ - B.ract (f a₀ ![a₁, a₃]) a₂ + B.ract (f a₀ ![a₁, a₂]) a₃ := by
  rw [rightPreLieCoboundary_succ_apply]
  have hr0 : (0 : Fin 3).removeNth ![a₁, a₂, a₃] = ![a₂, a₃] := by ext k; fin_cases k <;> rfl
  have hr1 : (1 : Fin 3).removeNth ![a₁, a₂, a₃] = ![a₁, a₃] := by ext k; fin_cases k <;> rfl
  have hr2 : (2 : Fin 3).removeNth ![a₁, a₂, a₃] = ![a₁, a₂] := by ext k; fin_cases k <;> rfl
  have hI0 : Finset.Ici (0 : Fin 2) = {0, 1} := by ext k; fin_cases k <;> simp
  have hI1 : Finset.Ici (1 : Fin 2) = {1} := by ext k; fin_cases k <;> simp
  have hu00 : Function.update ![a₂, a₃] (0 : Fin 2) ⁅a₁, a₂⁆ = ![⁅a₁, a₂⁆, a₃] := by
    ext k; fin_cases k <;> rfl
  have hu01 : Function.update ![a₂, a₃] (1 : Fin 2) ⁅a₁, a₃⁆ = ![a₂, ⁅a₁, a₃⁆] := by
    ext k; fin_cases k <;> rfl
  have hu11 : Function.update ![a₁, a₃] (1 : Fin 2) ⁅a₂, a₃⁆ = ![a₁, ⁅a₂, a₃⁆] := by
    ext k; fin_cases k <;> rfl
  have h1 : (![a₁, a₂, a₃] : Fin 3 → P) 1 = a₂ := rfl
  have h2 : (![a₁, a₂, a₃] : Fin 3 → P) 2 = a₃ := rfl
  have hv2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  have hs0 : (0 : Fin 2).succ = (1 : Fin 3) := rfl
  have hs1 : (1 : Fin 2).succ = (2 : Fin 3) := rfl
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one,
    hv2, h2, pow_zero, pow_one, one_smul, neg_smul, hr0, hr1, hr2, Fin.castSucc_zero,
    Fin.castSucc_one, hI0, hI1]
  rw [Finset.sum_pair (by decide), Finset.sum_singleton, hs0, hs1, h1, h2, hu00, hu01, hu11]
  norm_num
  abel

/-! ### Section 3: Cartan Calculus and Square-Zero Identity -/

/-- Left insertion (interior product) `ι_x : C^{m+2}(P; N) →ₗ[R] C^{m+1}(P; N)` contracting the
first alternating slot of a right pre-Lie `(m + 2)`-cochain with `x : P`. -/
def preLieInterior (R : Type u) (P : Type v) (N : Type w) [CommRing R]
    [AddCommMonoid P] [Module R P] [AddCommGroup N] [Module R N] (m : ℕ) :
    P →ₗ[R] RightPreLieCochain R P N (m + 2) →ₗ[R] RightPreLieCochain R P N (m + 1) where
  toFun x :=
    { toFun := fun f ↦ AlternatingMap.curryLeftLinearMap.flip x ∘ₗ f
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_add' x y := LinearMap.ext fun f ↦ LinearMap.ext fun a₀ ↦ by
    ext v; exact (f a₀).map_vecCons_add v x y
  map_smul' r x := LinearMap.ext fun f ↦ LinearMap.ext fun a₀ ↦ by
    ext v; exact (f a₀).map_vecCons_smul v r x

/-- Pointwise evaluation formula for `preLieInterior R P N m x f`. -/
@[grind =]
theorem preLieInterior_apply {R : Type u} {P : Type v} {N : Type w} [CommRing R]
    [AddCommMonoid P] [Module R P] [AddCommGroup N] [Module R N] (m : ℕ) (x : P)
    (f : RightPreLieCochain R P N (m + 2)) (a₀ : P) (v : Fin m → P) :
    preLieInterior R P N m x f a₀ v = f a₀ (Matrix.vecCons x v) := rfl

/-- Two `(m + 2)`-cochains agree whenever their left insertions `preLieInterior R P N m x` agree
for every `x : P`. -/
theorem ext_of_preLieInterior {R : Type u} {P : Type v} {N : Type w} [CommRing R]
    [AddCommMonoid P] [Module R P] [AddCommGroup N] [Module R N] {m : ℕ}
    {f g : RightPreLieCochain R P N (m + 2)}
    (h : ∀ x : P, preLieInterior R P N m x f = preLieInterior R P N m x g) : f = g := by
  ext a₀ w
  rw [← Fin.cons_self_tail w]
  exact DFunLike.congr_fun (DFunLike.congr_fun (h (w 0)) a₀) (Fin.tail w)

/-- Coadjoint Lie action `θ_x : C^{m+1}(P; N) →ₗ[R] C^{m+1}(P; N)` on right pre-Lie
`(m + 1)`-cochains. -/
def preLieCoadjoint (R : Type u) (P : Type v) (N : Type w) [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (m : ℕ) :
    P →ₗ[R] RightPreLieCochain R P N (m + 1) →ₗ[R] RightPreLieCochain R P N (m + 1) where
  toFun x :=
    { toFun := fun f ↦
        { toFun := fun a₀ ↦
            (B.lact a₀).compAlternatingMap (f x) - f (a₀ * x) +
              (B.ract.flip x).compAlternatingMap (f a₀) +
              (LeftLeibnizAlgebra.bracketBil R P x).alternatingDerivation (f a₀)
          map_add' := fun a₀ b₀ ↦ by
            ext v
            simp only [map_add, LinearMap.add_apply, add_mul, add_apply, sub_apply,
              LinearMap.compAlternatingMap_apply, LinearMap.flip_apply,
              LinearMap.alternatingDerivation_apply]
            abel
          map_smul' := fun r a₀ ↦ by
            ext v
            simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, RingHom.id_apply,
              smul_apply, add_apply, sub_apply, LinearMap.compAlternatingMap_apply,
              LinearMap.flip_apply, LinearMap.alternatingDerivation_apply, smul_add, smul_sub] }
      map_add' := fun f g ↦ LinearMap.ext fun a₀ ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_apply, sub_apply,
          LinearMap.compAlternatingMap_apply, LinearMap.flip_apply, map_add,
          LinearMap.alternatingDerivation_apply]
        abel
      map_smul' := fun r f ↦ LinearMap.ext fun a₀ ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          smul_apply, add_apply, sub_apply, LinearMap.compAlternatingMap_apply,
          LinearMap.flip_apply, map_smul, LinearMap.alternatingDerivation_apply,
          smul_add, smul_sub] }
  map_add' x y := LinearMap.ext fun f ↦ LinearMap.ext fun a₀ ↦ by
    ext v
    simp only [map_add, mul_add, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_apply,
      sub_apply, LinearMap.compAlternatingMap_apply, LinearMap.flip_apply,
      LinearMap.alternatingDerivation_apply, (f a₀).map_update_add, Finset.sum_add_distrib]
    abel
  map_smul' r x := LinearMap.ext fun f ↦ LinearMap.ext fun a₀ ↦ by
    ext v
    simp only [map_smul, mul_smul_comm, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smul_apply, smul_apply, add_apply, sub_apply, LinearMap.compAlternatingMap_apply,
      LinearMap.flip_apply, LinearMap.alternatingDerivation_apply,
      (f a₀).map_update_smul, Finset.smul_sum, smul_add, smul_sub]

/-- Pointwise evaluation formula for `preLieCoadjoint R P N B m x f`. -/
@[grind =]
theorem preLieCoadjoint_apply {R : Type u} {P : Type v} {N : Type w} [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (m : ℕ) (x : P)
    (f : RightPreLieCochain R P N (m + 1)) (a₀ : P) (v : Fin m → P) :
    preLieCoadjoint R P N B m x f a₀ v =
      B.lact a₀ (f x v) - f (a₀ * x) v + B.ract (f a₀ v) x +
        ∑ k : Fin m, (f a₀) (Function.update v k ⁅x, v k⁆) := by
  simp [preLieCoadjoint, LinearMap.alternatingDerivation_apply]

/-- Degree-`1` Cartan identity `ι_x (δ^1 f) = θ_x f` on `1`-cochains. -/
theorem preLieInterior_coboundary_one {R : Type u} {P : Type v} {N : Type w} [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (x : P) (f : RightPreLieCochain R P N 1) :
    preLieInterior R P N 0 x (rightPreLieCoboundary R P N B 1 f) =
      preLieCoadjoint R P N B 0 x f := by
  ext a₀ v
  have hv0 : v = 0 := Subsingleton.elim _ _
  have hcons : Matrix.vecCons x v = ![x] := by funext i; fin_cases i; rfl
  rw [preLieInterior_apply, hcons, rightPreLieCoboundary_one_apply, preLieCoadjoint_apply]
  simp [hv0]

private lemma removeNth_succ_vecCons {α : Type*} {n : ℕ} (j : Fin (n + 1)) (x : α)
    (v : Fin (n + 1) → α) :
    j.succ.removeNth (Matrix.vecCons x v) = Matrix.vecCons x (j.removeNth v) :=
  Fin.cons_comp_succ_succAbove x v j

/-- Cartan's magic homotopy formula `ι_x (δ^{m+2} f) + δ^{m+1} (ι_x f) = θ_x f` on right pre-Lie
`(m + 2)`-cochains (`m ≥ 0`). -/
theorem preLieInterior_coboundary {R : Type u} {P : Type v} {N : Type w} [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (m : ℕ) (x : P)
    (f : RightPreLieCochain R P N (m + 2)) :
    preLieInterior R P N (m + 1) x (rightPreLieCoboundary R P N B (m + 2) f) +
      rightPreLieCoboundary R P N B (m + 1) (preLieInterior R P N m x f) =
      preLieCoadjoint R P N B (m + 1) x f := by
  ext a₀ v
  set w : Fin (m + 2) → P := Matrix.vecCons x v
  have hw0 : w 0 = x := rfl
  have hwr0 : (0 : Fin (m + 2)).removeNth w = v := Fin.removeNth_zero w
  rw [LinearMap.add_apply, add_apply, preLieInterior_apply,
    rightPreLieCoboundary_succ_apply, rightPreLieCoboundary_succ_apply, preLieCoadjoint_apply]
  have h1 : (∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val • B.lact a₀ (f (w i) (i.removeNth w))) =
      B.lact a₀ (f x v) -
        ∑ j : Fin (m + 1), (-1 : ℤ) ^ j.val •
          B.lact a₀ (f (v j) (Matrix.vecCons x (j.removeNth v))) := by
    rw [Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · simp [hw0, hwr0]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, w, Matrix.cons_val_succ,
        removeNth_succ_vecCons]
  have h2 : (∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val • f (a₀ * w i) (i.removeNth w)) =
      f (a₀ * x) v -
        ∑ j : Fin (m + 1), (-1 : ℤ) ^ j.val •
          f (a₀ * v j) (Matrix.vecCons x (j.removeNth v)) := by
    rw [Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · simp [hw0, hwr0]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, w, Matrix.cons_val_succ,
        removeNth_succ_vecCons]
  have h3 : (∑ i : Fin (m + 1), ∑ j ∈ Finset.Ici i,
      (-1 : ℤ) ^ i.val •
        (f a₀) (Function.update (i.castSucc.removeNth w) j ⁅w i.castSucc, w j.succ⁆)) =
      (∑ j : Fin (m + 1), (f a₀) (Function.update v j ⁅x, v j⁆)) -
        ∑ i : Fin m, ∑ j ∈ Finset.Ici i,
          (-1 : ℤ) ^ i.val •
            (f a₀) (Matrix.vecCons x
              (Function.update (i.castSucc.removeNth v) j ⁅v i.castSucc, v j.succ⁆)) := by
    rw [Fin.sum_univ_succ, sub_eq_add_neg]
    congr 1
    · have hIci : Finset.Ici (0 : Fin (m + 1)) = Finset.univ := by ext j; simp
      rw [hIci]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [w]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun (i : Fin m) _ ↦ ?_
      rw [Fin.sum_Ici_succ, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpow : (-1 : ℤ) ^ (i.val + 1) = -((-1 : ℤ) ^ i.val) := by
        rw [pow_succ, mul_neg_one]
      have hrm : i.succ.castSucc.removeNth w = Matrix.vecCons x (i.castSucc.removeNth v) :=
        removeNth_succ_vecCons i.castSucc x v
      have hwi : w i.succ.castSucc = v i.castSucc := rfl
      have hwj : w j.succ.succ = v j.succ := rfl
      let hbr : P := ⁅v i.castSucc, v j.succ⁆
      have hu :
          Function.update (i.succ.castSucc.removeNth w) j.succ
            ⁅w i.succ.castSucc, w j.succ.succ⁆ =
          Matrix.vecCons x (Function.update (i.castSucc.removeNth v) j hbr) := by
        rw [hrm, hwi, hwj]
        exact (Fin.cons_update (α := fun _ ↦ P) x (i.castSucc.removeNth v) j hbr).symm
      rw [Fin.val_succ, hpow, neg_smul, hu]
  have h4 : (∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val • B.ract (f a₀ (i.removeNth w)) (w i)) =
      B.ract (f a₀ v) x -
        ∑ j : Fin (m + 1), (-1 : ℤ) ^ j.val •
          B.ract (f a₀ (Matrix.vecCons x (j.removeNth v))) (v j) := by
    rw [Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · simp [hw0, hwr0]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, w, Matrix.cons_val_succ,
        removeNth_succ_vecCons]
  have hi : ∀ (z : P) (g : RightPreLieCochain R P N (m + 2)) (a : P) (u : Fin m → P),
      preLieInterior R P N m z g a u = g a (Matrix.vecCons z u) := fun _ _ _ _ ↦ rfl
  rw [h1, h2, h3, h4]
  simp only [hi]
  abel

/-- Rearranged Cartan homotopy formula
`ι_x (δ^{m+2} f) = θ_x f - δ^{m+1} (ι_x f)`. -/
theorem preLieInterior_coboundary_succ {R : Type u} {P : Type v} {N : Type w} [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (m : ℕ) (x : P)
    (f : RightPreLieCochain R P N (m + 2)) :
    preLieInterior R P N (m + 1) x (rightPreLieCoboundary R P N B (m + 2) f) =
      preLieCoadjoint R P N B (m + 1) x f -
        rightPreLieCoboundary R P N B (m + 1) (preLieInterior R P N m x f) :=
  eq_sub_of_add_eq (preLieInterior_coboundary B m x f)

/-- Lie–insertion commutator identity `θ_x (ι_y f) - ι_y (θ_x f) = -ι_{⁅x, y⁆} f`. -/
theorem preLieCoadjoint_preLieInterior {R : Type u} {P : Type v} {N : Type w} [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (m : ℕ) (x y : P)
    (f : RightPreLieCochain R P N (m + 2)) :
    preLieCoadjoint R P N B m x (preLieInterior R P N m y f) -
      preLieInterior R P N m y (preLieCoadjoint R P N B (m + 1) x f) =
      -preLieInterior R P N m ⁅x, y⁆ f := by
  ext a₀ v
  have hi : ∀ (z : P) (g : RightPreLieCochain R P N (m + 2)) (a : P) (u : Fin m → P),
      preLieInterior R P N m z g a u = g a (Matrix.vecCons z u) := fun _ _ _ _ ↦ rfl
  rw [LinearMap.sub_apply, LinearMap.neg_apply, sub_apply, neg_apply,
    preLieCoadjoint_apply B m x, preLieInterior_apply m y f,
    preLieInterior_apply m y (preLieCoadjoint R P N B (m + 1) x f),
    preLieCoadjoint_apply B (m + 1) x f a₀ (Matrix.vecCons y v),
    preLieInterior_apply m ⁅x, y⁆ f, Fin.sum_univ_succ]
  simp only [hi, Matrix.vecCons, Fin.cons_zero, Fin.update_cons_zero, Fin.cons_succ,
    Fin.cons_update]
  abel

/-- Rearranged Lie–insertion identity
`ι_y (θ_x f) = θ_x (ι_y f) + ι_{⁅x, y⁆} f`. -/
theorem preLieInterior_preLieCoadjoint {R : Type u} {P : Type v} {N : Type w} [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (m : ℕ) (x y : P)
    (f : RightPreLieCochain R P N (m + 2)) :
    preLieInterior R P N m y (preLieCoadjoint R P N B (m + 1) x f) =
      preLieCoadjoint R P N B m x (preLieInterior R P N m y f) +
        preLieInterior R P N m ⁅x, y⁆ f := by
  have h := preLieCoadjoint_preLieInterior B m x y f
  grind

/-- Coadjoint anti-homomorphism commutator identity
`θ_x (θ_y f) - θ_y (θ_x f) = -θ_{⁅x, y⁆} f` in every degree `m + 1`. -/
theorem preLieCoadjoint_commutator {R : Type u} {P : Type v} {N : Type w} [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (m : ℕ) :
    ∀ (x y : P) (f : RightPreLieCochain R P N (m + 1)),
      preLieCoadjoint R P N B m x (preLieCoadjoint R P N B m y f) -
        preLieCoadjoint R P N B m y (preLieCoadjoint R P N B m x f) =
        -preLieCoadjoint R P N B m ⁅x, y⁆ f := by
  induction m with
  | zero =>
    intro x y f
    ext a₀ v
    have hsub : ∀ (g h : RightPreLieCochain R P N 1) (a : P) (u : Fin 0 → P),
        (g - h) a u = g a u - h a u := fun _ _ _ _ ↦ rfl
    have hneg : ∀ (g : RightPreLieCochain R P N 1) (a : P) (u : Fin 0 → P),
        (-g) a u = -(g a u) := fun _ _ _ ↦ rfl
    have h0 : ∀ (u : P) (g : RightPreLieCochain R P N 1) (a : P) (w : Fin 0 → P),
        preLieCoadjoint R P N B 0 u g a w =
          B.lact a (g u w) - g (a * u) w + B.ract (g a w) u := by
      intro u g a w
      rw [preLieCoadjoint_apply]
      simp
    rw [hsub, hneg]
    repeat rw [h0]
    have h1 := B.lact_assoc_symm a₀ x (f y v)
    have h2 := B.lact_assoc_symm a₀ y (f x v)
    have h3 := B.ract_assoc_symm (f a₀ v) y x
    have h4 := RightPreLieRing.assoc_symm a₀ x y
    simp only [associator_apply] at h4
    have hf4 : f (a₀ * x * y - a₀ * (x * y)) v = f (a₀ * y * x - a₀ * (y * x)) v :=
      congrArg (fun u ↦ f u v) h4
    rw [f.map_sub, sub_apply, f.map_sub, sub_apply] at hf4
    rw [Ring.lie_def x y, mul_sub, f.map_sub, sub_apply]
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, sub_apply]
    grind
  | succ m ih =>
    intro x y f
    refine ext_of_preLieInterior fun z ↦ ?_
    have h1 := preLieInterior_preLieCoadjoint B m x z (preLieCoadjoint R P N B (m + 1) y f)
    have h2 := preLieInterior_preLieCoadjoint B m y z (preLieCoadjoint R P N B (m + 1) x f)
    have h3 := preLieInterior_preLieCoadjoint B m y z f
    have h4 := preLieInterior_preLieCoadjoint B m x z f
    have h5 := preLieInterior_preLieCoadjoint B m y ⁅x, z⁆ f
    have h6 := preLieInterior_preLieCoadjoint B m x ⁅y, z⁆ f
    have h7 := preLieInterior_preLieCoadjoint B m ⁅x, y⁆ z f
    have hih := ih x y (preLieInterior R P N m z f)
    have hih' :
        preLieCoadjoint R P N B m x (preLieCoadjoint R P N B m y (preLieInterior R P N m z f)) =
        preLieCoadjoint R P N B m y (preLieCoadjoint R P N B m x (preLieInterior R P N m z f)) -
          preLieCoadjoint R P N B m ⁅x, y⁆ (preLieInterior R P N m z f) := by
      rw [eq_add_of_sub_eq hih]
      abel
    have hleib : preLieInterior R P N m ⁅⁅x, y⁆, z⁆ f =
        preLieInterior R P N m ⁅x, ⁅y, z⁆⁆ f - preLieInterior R P N m ⁅y, ⁅x, z⁆⁆ f := by
      rw [← LinearMap.sub_apply, ← map_sub]
      exact congrArg (fun u ↦ preLieInterior R P N m u f)
        (eq_sub_of_add_eq (leibniz_lie x y z).symm)
    rw [map_sub, map_neg, h1, h2, h3, h4, h5, h6, h7, map_add, map_add, hih', hleib]
    abel

private theorem rightPreLieCoboundary_two_comp_one {R : Type u} {P : Type v} {N : Type w}
    [CommRing R] [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (f : RightPreLieCochain R P N 1) :
    rightPreLieCoboundary R P N B 2 (rightPreLieCoboundary R P N B 1 f) = 0 := by
  ext a₀ v
  obtain ⟨a₁, a₂, rfl⟩ : ∃ a₁ a₂ : P, v = ![a₁, a₂] :=
    ⟨v 0, v 1, by funext i; fin_cases i <;> rfl⟩
  rw [rightPreLieCoboundary_two_apply,
    rightPreLieCoboundary_one_apply B f a₁ a₂,
    rightPreLieCoboundary_one_apply B f a₂ a₁,
    rightPreLieCoboundary_one_apply B f (a₀ * a₁) a₂,
    rightPreLieCoboundary_one_apply B f (a₀ * a₂) a₁,
    rightPreLieCoboundary_one_apply B f a₀ ⁅a₁, a₂⁆,
    rightPreLieCoboundary_one_apply B f a₀ a₂,
    rightPreLieCoboundary_one_apply B f a₀ a₁]
  simp only [zero_apply, LinearMap.zero_apply]
  have h1 := B.lact_assoc_symm a₀ a₁ (f a₂ 0)
  have h2 := B.lact_assoc_symm a₀ a₂ (f a₁ 0)
  have h3 := B.ract_assoc_symm (f a₀ 0) a₂ a₁
  have h4 := RightPreLieRing.assoc_symm a₀ a₁ a₂
  simp only [associator_apply] at h4
  have hf4 : f (a₀ * a₁ * a₂ - a₀ * (a₁ * a₂)) 0 = f (a₀ * a₂ * a₁ - a₀ * (a₂ * a₁)) 0 :=
    congrArg (fun u ↦ f u 0) h4
  rw [f.map_sub, sub_apply, f.map_sub, sub_apply] at hf4
  rw [Ring.lie_def a₁ a₂, mul_sub, f.map_sub, sub_apply]
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, sub_apply]
  grind

/-- Equivariance of Dzhumadil'daev's coboundary under the coadjoint action:
`θ_x (δ^{m+1} f) = δ^{m+1} (θ_x f)` in every degree `m ≥ 0`. -/
theorem preLieCoadjoint_coboundary {R : Type u} {P : Type v} {N : Type w} [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (m : ℕ) :
    ∀ (x : P) (f : RightPreLieCochain R P N (m + 1)),
      preLieCoadjoint R P N B (m + 1) x (rightPreLieCoboundary R P N B (m + 1) f) =
        rightPreLieCoboundary R P N B (m + 1) (preLieCoadjoint R P N B m x f) := by
  induction m with
  | zero =>
    intro x f
    have h := preLieInterior_coboundary B 0 x (rightPreLieCoboundary R P N B (0 + 1) f)
    calc
      preLieCoadjoint R P N B (0 + 1) x (rightPreLieCoboundary R P N B (0 + 1) f)
        = preLieInterior R P N 1 x
            (rightPreLieCoboundary R P N B 2 (rightPreLieCoboundary R P N B 1 f)) +
          rightPreLieCoboundary R P N B 1
            (preLieInterior R P N 0 x (rightPreLieCoboundary R P N B 1 f)) := h.symm
      _ = 0 + rightPreLieCoboundary R P N B 1 (preLieCoadjoint R P N B 0 x f) := by
            rw [rightPreLieCoboundary_two_comp_one B f, map_zero, preLieInterior_coboundary_one]
      _ = rightPreLieCoboundary R P N B (0 + 1) (preLieCoadjoint R P N B 0 x f) :=
            zero_add _
  | succ m ih =>
    intro x f
    refine ext_of_preLieInterior fun y ↦ ?_
    have hcomm :
        preLieCoadjoint R P N B (m + 1) x (preLieCoadjoint R P N B (m + 1) y f) +
          preLieCoadjoint R P N B (m + 1) ⁅x, y⁆ f =
        preLieCoadjoint R P N B (m + 1) y (preLieCoadjoint R P N B (m + 1) x f) := by
      have h0 := preLieCoadjoint_commutator B (m + 1) x y f
      grind
    calc
      preLieInterior R P N (m + 1) y
          (preLieCoadjoint R P N B (m + 2) x (rightPreLieCoboundary R P N B (m + 2) f))
        = preLieCoadjoint R P N B (m + 1) x
            (preLieInterior R P N (m + 1) y (rightPreLieCoboundary R P N B (m + 2) f)) +
          preLieInterior R P N (m + 1) ⁅x, y⁆ (rightPreLieCoboundary R P N B (m + 2) f) :=
            preLieInterior_preLieCoadjoint B (m + 1) x y
              (rightPreLieCoboundary R P N B (m + 2) f)
      _ = preLieCoadjoint R P N B (m + 1) x
            (preLieCoadjoint R P N B (m + 1) y f -
              rightPreLieCoboundary R P N B (m + 1) (preLieInterior R P N m y f)) +
          (preLieCoadjoint R P N B (m + 1) ⁅x, y⁆ f -
            rightPreLieCoboundary R P N B (m + 1) (preLieInterior R P N m ⁅x, y⁆ f)) := by
            rw [preLieInterior_coboundary_succ, preLieInterior_coboundary_succ]
      _ = (preLieCoadjoint R P N B (m + 1) x (preLieCoadjoint R P N B (m + 1) y f) +
            preLieCoadjoint R P N B (m + 1) ⁅x, y⁆ f) -
          (preLieCoadjoint R P N B (m + 1) x
            (rightPreLieCoboundary R P N B (m + 1) (preLieInterior R P N m y f)) +
            rightPreLieCoboundary R P N B (m + 1) (preLieInterior R P N m ⁅x, y⁆ f)) := by
            rw [map_sub]; abel
      _ = preLieCoadjoint R P N B (m + 1) y (preLieCoadjoint R P N B (m + 1) x f) -
          rightPreLieCoboundary R P N B (m + 1)
            (preLieCoadjoint R P N B m x (preLieInterior R P N m y f) +
              preLieInterior R P N m ⁅x, y⁆ f) := by
            rw [hcomm, ih x (preLieInterior R P N m y f), map_add]
      _ = preLieCoadjoint R P N B (m + 1) y (preLieCoadjoint R P N B (m + 1) x f) -
          rightPreLieCoboundary R P N B (m + 1)
            (preLieInterior R P N m y (preLieCoadjoint R P N B (m + 1) x f)) := by
            rw [← preLieInterior_preLieCoadjoint]
      _ = preLieInterior R P N (m + 1) y
            (rightPreLieCoboundary R P N B (m + 2) (preLieCoadjoint R P N B (m + 1) x f)) :=
            (preLieInterior_coboundary_succ B m y
              (preLieCoadjoint R P N B (m + 1) x f)).symm

private theorem rightPreLieCoboundary_coboundary_succ_apply {R : Type u} {P : Type v} {N : Type w}
    [CommRing R] [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (m : ℕ) :
    ∀ f : RightPreLieCochain R P N (m + 1),
      rightPreLieCoboundary R P N B (m + 2) (rightPreLieCoboundary R P N B (m + 1) f) = 0 := by
  induction m with
  | zero => exact rightPreLieCoboundary_two_comp_one B
  | succ m ih =>
    intro f
    refine ext_of_preLieInterior fun x ↦ ?_
    calc
      preLieInterior R P N (m + 2) x
          (rightPreLieCoboundary R P N B (m + 3) (rightPreLieCoboundary R P N B (m + 2) f))
        = preLieCoadjoint R P N B (m + 2) x (rightPreLieCoboundary R P N B (m + 2) f) -
            rightPreLieCoboundary R P N B (m + 2)
              (preLieInterior R P N (m + 1) x (rightPreLieCoboundary R P N B (m + 2) f)) :=
            preLieInterior_coboundary_succ B (m + 1) x
              (rightPreLieCoboundary R P N B (m + 2) f)
      _ = rightPreLieCoboundary R P N B (m + 2) (preLieCoadjoint R P N B (m + 1) x f) -
            rightPreLieCoboundary R P N B (m + 2)
              (preLieCoadjoint R P N B (m + 1) x f -
                rightPreLieCoboundary R P N B (m + 1) (preLieInterior R P N m x f)) := by
            rw [preLieCoadjoint_coboundary B (m + 1) x f, preLieInterior_coboundary_succ B m x f]
      _ = rightPreLieCoboundary R P N B (m + 2)
            (rightPreLieCoboundary R P N B (m + 1) (preLieInterior R P N m x f)) := by
            rw [map_sub, sub_sub_self]
      _ = 0 := ih (preLieInterior R P N m x f)
      _ = preLieInterior R P N (m + 2) x 0 :=
            (map_zero (preLieInterior R P N (m + 2) x)).symm

/-- Square-zero law for Dzhumadil'daev's coboundary: `δ^{n+1} (δ^n f) = 0` for all `n ≥ 0`. -/
theorem rightPreLieCoboundary_coboundary_apply {R : Type u} {P : Type v} {N : Type w}
    [CommRing R] [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (n : ℕ) :
    ∀ f : RightPreLieCochain R P N n,
      rightPreLieCoboundary R P N B (n + 1) (rightPreLieCoboundary R P N B n f) = 0 :=
  match n with
  | 0 => fun f ↦ by simp
  | m + 1 => rightPreLieCoboundary_coboundary_succ_apply B m

/-- Operator square-zero law `(δ^{n+1}) ∘ (δ^n) = 0` in all degrees `n ≥ 0`. -/
theorem rightPreLieCoboundary_comp_rightPreLieCoboundary {R : Type u} {P : Type v} {N : Type w}
    [CommRing R] [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (n : ℕ) :
    (rightPreLieCoboundary R P N B (n + 1)).comp (rightPreLieCoboundary R P N B n) = 0 :=
  LinearMap.ext (rightPreLieCoboundary_coboundary_apply B n)

end CochainsAndCoboundary

/-! ### Section 4: Cochain Complex, Cohomology, and Non-Associative Witness -/

section Cohomology

open CategoryTheory

/-- Dzhumadil'daev's nonnegatively graded right pre-Lie cochain complex
`C^•(P; N)` in `ModuleCat R`. -/
noncomputable def rightPreLieCochainComplex (R : Type u) (P : Type v) (N : Type w) [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) : CochainComplex (ModuleCat.{max v w} R) ℕ :=
  CochainComplex.of
    (fun n ↦ ModuleCat.of R (RightPreLieCochain R P N n))
    (fun n ↦ ModuleCat.ofHom (rightPreLieCoboundary R P N B n))
    (fun n ↦ ModuleCat.hom_ext (rightPreLieCoboundary_comp_rightPreLieCoboundary B n))

/-- Canonical identification of `(rightPreLieCochainComplex R P N B).X n` with
`RightPreLieCochain R P N n`. -/
noncomputable def rightPreLieCochainComplexXIso (R : Type u) (P : Type v) (N : Type w)
    [CommRing R] [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (n : ℕ) :
    (rightPreLieCochainComplex R P N B).X n ≅ ModuleCat.of R (RightPreLieCochain R P N n) := by
  unfold rightPreLieCochainComplex
  exact Iso.refl _

/-- Under `rightPreLieCochainComplexXIso`, the categorical differential is
`rightPreLieCoboundary R P N B n`. -/
@[reassoc]
theorem rightPreLieCochainComplex_d {R : Type u} {P : Type v} {N : Type w} [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (n : ℕ) :
    (rightPreLieCochainComplex R P N B).d n (n + 1) ≫
        (rightPreLieCochainComplexXIso R P N B (n + 1)).hom =
      (rightPreLieCochainComplexXIso R P N B n).hom ≫
        ModuleCat.ofHom (rightPreLieCoboundary R P N B n) := by
  dsimp +instances [rightPreLieCochainComplexXIso, rightPreLieCochainComplex]
  simp

/-- Degree-`n` right pre-Lie cocycles `Z^n(P; N) := ker δ^n`. -/
def rightPreLieCocycles (R : Type u) (P : Type v) (N : Type w) [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (n : ℕ) : Submodule R (RightPreLieCochain R P N n) :=
  LinearMap.ker (rightPreLieCoboundary R P N B n)

/-- Definitional characterization of `rightPreLieCocycles R P N B n`. -/
theorem rightPreLieCocycles_def {R : Type u} {P : Type v} {N : Type w} [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (n : ℕ) :
    rightPreLieCocycles R P N B n = LinearMap.ker (rightPreLieCoboundary R P N B n) := rfl

/-- Membership characterization for `rightPreLieCocycles R P N B n`. -/
@[simp, grind =]
theorem mem_rightPreLieCocycles_iff {R : Type u} {P : Type v} {N : Type w} [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) {n : ℕ} (f : RightPreLieCochain R P N n) :
    f ∈ rightPreLieCocycles R P N B n ↔ rightPreLieCoboundary R P N B n f = 0 :=
  LinearMap.mem_ker

/-- Degree-`n` right pre-Lie coboundaries `B^0(P; N) := ⊥` and
`B^{n+1}(P; N) := range δ^n`. -/
def rightPreLieCoboundaries (R : Type u) (P : Type v) (N : Type w) [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) : (n : ℕ) → Submodule R (RightPreLieCochain R P N n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (rightPreLieCoboundary R P N B n)

/-- Degree-`0` right pre-Lie coboundaries vanish. -/
@[simp]
theorem rightPreLieCoboundaries_zero {R : Type u} {P : Type v} {N : Type w} [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) : rightPreLieCoboundaries R P N B 0 = ⊥ := rfl

/-- Degree-`(n + 1)` right pre-Lie coboundaries equal the range of `δ^n`. -/
@[simp]
theorem rightPreLieCoboundaries_succ {R : Type u} {P : Type v} {N : Type w} [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (n : ℕ) :
    rightPreLieCoboundaries R P N B (n + 1) =
      LinearMap.range (rightPreLieCoboundary R P N B n) := rfl

/-- Membership characterization for `rightPreLieCoboundaries R P N B (n + 1)`. -/
theorem mem_rightPreLieCoboundaries_succ_iff {R : Type u} {P : Type v} {N : Type w} [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (n : ℕ) (f : RightPreLieCochain R P N (n + 1)) :
    f ∈ rightPreLieCoboundaries R P N B (n + 1) ↔
      ∃ g : RightPreLieCochain R P N n, rightPreLieCoboundary R P N B n g = f :=
  LinearMap.mem_range

/-- Every right pre-Lie coboundary is a cocycle (`B^n(P; N) ≤ Z^n(P; N)`). -/
theorem rightPreLieCoboundaries_le_rightPreLieCocycles {R : Type u} {P : Type v} {N : Type w}
    [CommRing R] [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (n : ℕ) :
    rightPreLieCoboundaries R P N B n ≤ rightPreLieCocycles R P N B n := by
  cases n with
  | zero => simp
  | succ n =>
    exact LinearMap.range_le_ker_iff.mpr
      (rightPreLieCoboundary_comp_rightPreLieCoboundary B n)

/-- Degree-`n` Dzhumadil'daev right pre-Lie cohomology `R`-module
`H^n(P; N)` defined as the categorical homology `(rightPreLieCochainComplex R P N B).homology n`
in `ModuleCat R`. -/
noncomputable def rightPreLieCohomology (R : Type u) (P : Type v) (N : Type w) [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (n : ℕ) : Type (max v w) :=
  (rightPreLieCochainComplex R P N B).homology n

/-- Additive commutative group structure on `rightPreLieCohomology R P N B n`. -/
noncomputable instance instAddCommGroupRightPreLieCohomology
    (R : Type u) (P : Type v) (N : Type w) [CommRing R] [RightPreLieRing P]
    [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (n : ℕ) :
    AddCommGroup (rightPreLieCohomology R P N B n) :=
  inferInstanceAs (AddCommGroup ((rightPreLieCochainComplex R P N B).homology n))

/-- `R`-module structure on `rightPreLieCohomology R P N B n`. -/
noncomputable instance instModuleRightPreLieCohomology
    (R : Type u) (P : Type v) (N : Type w) [CommRing R] [RightPreLieRing P]
    [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (n : ℕ) :
    Module R (rightPreLieCohomology R P N B n) :=
  inferInstanceAs (Module R ((rightPreLieCochainComplex R P N B).homology n))

theorem rightPreLieCocycles_iff_d_inv_eq_zero {R : Type u} {P : Type v} {N : Type w}
    [CommRing R] [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (k : ℕ) (z : RightPreLieCochain R P N k) :
    z ∈ rightPreLieCocycles R P N B k ↔
      (rightPreLieCochainComplex R P N B).d k (k + 1)
        ((rightPreLieCochainComplexXIso R P N B k).inv z) = 0 := by
  rw [mem_rightPreLieCocycles_iff,
    (rightPreLieCochainComplex R P N B).moduleCat_d_inv_eq_zero_iff
      (rightPreLieCoboundary R P N B) (rightPreLieCochainComplex_d B) z]

theorem rightPreLieCoboundaries_iff_exists_d_eq_inv {R : Type u} {P : Type v} {N : Type w}
    [CommRing R] [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (k : ℕ) (z : RightPreLieCochain R P N k) :
    z ∈ rightPreLieCoboundaries R P N B k ↔
      ∃ y : (rightPreLieCochainComplex R P N B).X ((ComplexShape.up ℕ).prev k),
        (rightPreLieCochainComplex R P N B).d ((ComplexShape.up ℕ).prev k) k y =
          (rightPreLieCochainComplexXIso R P N B k).inv z :=
  (rightPreLieCochainComplex R P N B).moduleCat_mem_iff_exists_d_eq_inv
    (rightPreLieCoboundaries R P N B) (rightPreLieCoboundary R P N B)
    (rightPreLieCochainComplex_d B) (rightPreLieCoboundaries_zero B)
    (rightPreLieCoboundaries_succ B) k z

namespace rightPreLieCohomology

/-- Quotient class homomorphism `Z^n(P; N) →ₗ[R] rightPreLieCohomology R P N B n` sending a
right pre-Lie cocycle to its cohomology class. -/
noncomputable def mk (R : Type u) (P : Type v) (N : Type w) [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (n : ℕ) :
    rightPreLieCocycles R P N B n →ₗ[R] rightPreLieCohomology R P N B n :=
  (rightPreLieCochainComplex R P N B).moduleCatCohomologyClassOfIso
    (RightPreLieCochain R P N) (rightPreLieCocycles R P N B)
    (rightPreLieCochainComplexXIso R P N B) (rightPreLieCocycles_iff_d_inv_eq_zero B) n

/-- Every right pre-Lie cohomology class is represented by a cocycle. -/
theorem mk_surjective {R : Type u} {P : Type v} {N : Type w} [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (n : ℕ) :
    Function.Surjective (mk R P N B n) :=
  (rightPreLieCochainComplex R P N B).moduleCatCohomologyClassOfIso_surjective
    (RightPreLieCochain R P N) (rightPreLieCocycles R P N B)
    (rightPreLieCochainComplexXIso R P N B) (rightPreLieCocycles_iff_d_inv_eq_zero B) n

/-- A right pre-Lie cocycle represents the zero cohomology class if and only if it is a
coboundary. -/
@[simp, grind =]
theorem mk_eq_zero_iff {R : Type u} {P : Type v} {N : Type w} [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (n : ℕ) (z : rightPreLieCocycles R P N B n) :
    mk R P N B n z = 0 ↔ z.1 ∈ rightPreLieCoboundaries R P N B n :=
  (rightPreLieCochainComplex R P N B).moduleCatCohomologyClassOfIso_eq_zero_iff
    (RightPreLieCochain R P N) (rightPreLieCocycles R P N B)
    (rightPreLieCoboundaries R P N B) (rightPreLieCochainComplexXIso R P N B)
    (rightPreLieCocycles_iff_d_inv_eq_zero B) (rightPreLieCoboundaries_iff_exists_d_eq_inv B) n z

/-- Two right pre-Lie cocycles represent the same cohomology class if and only if their difference
is a coboundary. -/
theorem mk_eq_iff {R : Type u} {P : Type v} {N : Type w} [CommRing R]
    [RightPreLieRing P] [RightPreLieAlgebra R P] [AddCommGroup N] [Module R N]
    (B : RightPreLieBimodule R P N) (n : ℕ) (z w : rightPreLieCocycles R P N B n) :
    mk R P N B n z = mk R P N B n w ↔
      (z - w).1 ∈ rightPreLieCoboundaries R P N B n :=
  (rightPreLieCochainComplex R P N B).moduleCatCohomologyClassOfIso_eq_iff
    (RightPreLieCochain R P N) (rightPreLieCocycles R P N B)
    (rightPreLieCoboundaries R P N B) (rightPreLieCochainComplexXIso R P N B)
    (rightPreLieCocycles_iff_d_inv_eq_zero B) (rightPreLieCoboundaries_iff_exists_d_eq_inv B) n z w

/-! ### Section 5: Non-Associative Benchmark Witness -/

/-- Two-dimensional non-associative right pre-Lie algebra over a commutative ring `R`, with
product `(x₁, y₁) * (x₂, y₂) = (0, y₁ * x₂)`. -/
@[ext]
structure NonAssocPlane (R : Type u) where
  /-- First coordinate of `NonAssocPlane R`. -/
  fst : R
  /-- Second coordinate of `NonAssocPlane R`. -/
  snd : R

namespace NonAssocPlane

variable {R : Type u} [CommRing R]

instance : Zero (NonAssocPlane R) := ⟨⟨0, 0⟩⟩

instance : Add (NonAssocPlane R) := ⟨fun u v ↦ ⟨u.fst + v.fst, u.snd + v.snd⟩⟩

instance : Neg (NonAssocPlane R) := ⟨fun u ↦ ⟨-u.fst, -u.snd⟩⟩

instance : Sub (NonAssocPlane R) := ⟨fun u v ↦ ⟨u.fst - v.fst, u.snd - v.snd⟩⟩

instance : SMul ℕ (NonAssocPlane R) := ⟨fun n u ↦ ⟨n • u.fst, n • u.snd⟩⟩

instance : SMul ℤ (NonAssocPlane R) := ⟨fun z u ↦ ⟨z • u.fst, z • u.snd⟩⟩

instance : SMul R (NonAssocPlane R) := ⟨fun r u ↦ ⟨r * u.fst, r * u.snd⟩⟩

instance : Mul (NonAssocPlane R) := ⟨fun u v ↦ ⟨0, u.snd * v.fst⟩⟩

@[simp] theorem zero_fst : (0 : NonAssocPlane R).fst = 0 := rfl

@[simp] theorem zero_snd : (0 : NonAssocPlane R).snd = 0 := rfl

@[simp] theorem add_fst (u v : NonAssocPlane R) : (u + v).fst = u.fst + v.fst := rfl

@[simp] theorem add_snd (u v : NonAssocPlane R) : (u + v).snd = u.snd + v.snd := rfl

@[simp] theorem neg_fst (u : NonAssocPlane R) : (-u).fst = -u.fst := rfl

@[simp] theorem neg_snd (u : NonAssocPlane R) : (-u).snd = -u.snd := rfl

@[simp] theorem sub_fst (u v : NonAssocPlane R) : (u - v).fst = u.fst - v.fst := rfl

@[simp] theorem sub_snd (u v : NonAssocPlane R) : (u - v).snd = u.snd - v.snd := rfl

@[simp] theorem smul_fst (r : R) (u : NonAssocPlane R) : (r • u).fst = r * u.fst := rfl

@[simp] theorem smul_snd (r : R) (u : NonAssocPlane R) : (r • u).snd = r * u.snd := rfl

@[simp] theorem mul_fst (u v : NonAssocPlane R) : (u * v).fst = 0 := rfl

@[simp] theorem mul_snd (u v : NonAssocPlane R) : (u * v).snd = u.snd * v.fst := rfl

instance instAddCommGroup : AddCommGroup (NonAssocPlane R) where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul := (· • ·)
  nsmul_zero a := by ext <;> exact zero_smul ℕ _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  zsmul := (· • ·)
  zsmul_zero' a := by ext <;> exact zero_smul ℤ _
  zsmul_succ' n a := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  add_comm a b := by ext <;> exact add_comm _ _

instance instRightPreLieRing : RightPreLieRing (NonAssocPlane R) where
  left_distrib a b c := by ext <;> simp [mul_add]
  right_distrib a b c := by ext <;> simp [add_mul]
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  assoc_symm' a b c := by
    ext
    · simp [associator_apply]
    · simp only [associator_apply, sub_snd, mul_snd, mul_fst, mul_zero, sub_zero]
      exact mul_right_comm a.snd b.fst c.fst

instance instModule : Module R (NonAssocPlane R) where
  one_smul a := by ext <;> exact one_mul _
  mul_smul r s a := by ext <;> exact mul_assoc _ _ _
  smul_zero r := by ext <;> exact mul_zero _
  smul_add r a b := by ext <;> exact mul_add _ _ _
  add_smul r s a := by ext <;> exact add_mul _ _ _
  zero_smul a := by ext <;> exact zero_mul _

instance instRightPreLieAlgebra : RightPreLieAlgebra R (NonAssocPlane R) where
  smul_assoc r a b := by ext <;> simp [mul_assoc]
  smul_comm r a b := by ext <;> simp [mul_left_comm]

/-- Over any nontrivial commutative ring `R`, `NonAssocPlane R` is non-associative. -/
theorem exists_mul_assoc_ne [Nontrivial R] :
    ∃ a b c : NonAssocPlane R, (a * b) * c ≠ a * (b * c) := by
  refine ⟨⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, fun h ↦ ?_⟩
  have hsnd := congrArg NonAssocPlane.snd h
  simp at hsnd

/-- Over any nontrivial commutative ring `R`, the commutator Lie algebra of `NonAssocPlane R` is
non-abelian. -/
theorem exists_lie_ne_zero [Nontrivial R] :
    ∃ a b : NonAssocPlane R, ⁅a, b⁆ ≠ 0 := by
  refine ⟨⟨0, 1⟩, ⟨1, 0⟩, fun h ↦ ?_⟩
  have hsnd := congrArg NonAssocPlane.snd h
  simp [Ring.lie_def] at hsnd

end NonAssocPlane

/-- Over any nontrivial commutative ring `R`, the degree-`1` Dzhumadil'daev cohomology of
`NonAssocPlane R` with coefficients in the trivial bimodule `RightPreLieBimodule.zero` is
nontrivial. -/
theorem nontrivial_cohomology_one_nonAssocPlane (R : Type u) [CommRing R] [Nontrivial R] :
    Nontrivial
      (rightPreLieCohomology R (NonAssocPlane R) R
        (RightPreLieBimodule.zero R (NonAssocPlane R) R) 1) := by
  let B := RightPreLieBimodule.zero R (NonAssocPlane R) R
  let g : RightPreLieCochain R (NonAssocPlane R) R 1 :=
    { toFun := fun u ↦ AlternatingMap.constOfIsEmpty R (NonAssocPlane R) (Fin 0) u.fst
      map_add' := fun u v ↦ by ext _; simp
      map_smul' := fun r u ↦ by ext _; simp }
  have hg : g ∈ rightPreLieCocycles R (NonAssocPlane R) R B 1 := by
    rw [mem_rightPreLieCocycles_iff]
    ext u v
    have hv : v = ![v 0] := by funext i; fin_cases i; rfl
    rw [hv, rightPreLieCoboundary_one_apply]
    simp [B, g]
  refine ⟨⟨0, mk R (NonAssocPlane R) R B 1 ⟨g, hg⟩, fun h0 ↦ ?_⟩⟩
  have hmem : g ∈ rightPreLieCoboundaries R (NonAssocPlane R) R B 1 :=
    (mk_eq_zero_iff B 1 ⟨g, hg⟩).mp h0.symm
  rw [rightPreLieCoboundaries_succ, LinearMap.mem_range] at hmem
  rcases hmem with ⟨z, hz⟩
  have hz0 : z = 0 := Subsingleton.elim z 0
  rw [hz0, map_zero] at hz
  have h1 := DFunLike.congr_fun (LinearMap.ext_iff.mp hz ⟨1, 0⟩) 0
  simp [g] at h1

end rightPreLieCohomology

end Cohomology
