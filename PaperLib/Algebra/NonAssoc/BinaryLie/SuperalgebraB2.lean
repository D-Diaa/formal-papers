module

public import PaperLib.Algebra.NonAssoc.BinaryLie.Basic

/-!
# Superalgebra Equivalences and the Two-Dimensional Binary Lie Superalgebra `B₂`

Isomorphisms of `ZMod 2`-graded non-associative superalgebras, structure-transfer theorems, the
two-dimensional simple non-Lie binary Lie superalgebra `B₂(R)`, and concrete `ℚ`-witnesses:

1. **Superalgebra equivalences (`SuperAlgEquiv`)**: `R`-linear bijections preserving multiplication
   and `ZMod 2`-grading, with `refl`, `symm`, `trans`, homogeneous projection compatibility
   `map_proj`, and transport of `IsBinaryLieSuperalgebra`, `IsSimpleSuperalgebra`, and
   `IsLieSuperalgebra`.
2. **The two-dimensional superalgebra `B₂` (`SuperalgebraB2`)**: carried by `R × R` with
   `e * e = 0`, `e * x = -x * e = x`, `x * x = e`, proved to be a binary Lie superalgebra over
   any commutative ring `R`, simple over any field `K`, and not a Lie superalgebra whenever
   `(3 : R) ≠ 0`.
3. **Non-vacuity and non-tautology witnesses (`AbelianAlg`, `witness_b2_rat`,
   `witness_abelian_rat`)**: separating Lie, binary Lie, and simple superalgebras on nontrivial
   `ℚ`-algebras.

## Main declarations

- `BinaryLie.SuperAlgEquiv`, `BinaryLie.SuperAlgEquiv.refl`, `BinaryLie.SuperAlgEquiv.symm`,
  `BinaryLie.SuperAlgEquiv.trans`, `BinaryLie.SuperAlgEquiv.map_proj`,
  `BinaryLie.SuperAlgEquiv.isBinaryLieSuperalgebra_iff`,
  `BinaryLie.SuperAlgEquiv.isSimpleSuperalgebra_iff`,
  `BinaryLie.SuperAlgEquiv.isLieSuperalgebra_iff`
- `BinaryLie.SuperalgebraB2`, `BinaryLie.b2Grading`, `BinaryLie.instIsBinaryLieSuperalgebraB2`,
  `BinaryLie.isSimpleSuperalgebra_b2`, `BinaryLie.not_isLieSuperalgebra_b2`
- `BinaryLie.AbelianAlg`, `BinaryLie.witness_b2_rat`, `BinaryLie.witness_abelian_rat`
-/

@[expose] public section

namespace BinaryLie

open Superalgebra

/-! ### 1. Superalgebra equivalences and transport of structure -/

/-- An isomorphism of `ZMod 2`-graded non-unital non-associative `R`-algebras. -/
structure SuperAlgEquiv (R : Type*) {S T : Type*} [CommRing R]
    [NonUnitalNonAssocRing S] [Module R S] [NonUnitalNonAssocRing T] [Module R T]
    (𝒮 : ZMod 2 → Submodule R S) (𝒯 : ZMod 2 → Submodule R T) extends S ≃ₗ[R] T where
  /-- Preserves multiplication. -/
  map_mul' : ∀ x y : S, toFun (x * y) = toFun x * toFun y
  /-- Preserves homogeneous components. -/
  map_grading' : ∀ (i : ZMod 2) (x : S), x ∈ 𝒮 i ↔ toFun x ∈ 𝒯 i

namespace SuperAlgEquiv

section Basic
variable {R S T U : Type*} [CommRing R]
variable [NonUnitalNonAssocRing S] [Module R S] [NonUnitalNonAssocRing T] [Module R T]
variable [NonUnitalNonAssocRing U] [Module R U]
variable {𝒮 : ZMod 2 → Submodule R S} {𝒯 : ZMod 2 → Submodule R T} {𝒰 : ZMod 2 → Submodule R U}

attribute [coe] SuperAlgEquiv.toLinearEquiv

/-- Coercion from a superalgebra equivalence to its underlying `R`-linear equivalence. -/
instance instCoeToLinearEquiv : CoeOut (SuperAlgEquiv R 𝒮 𝒯) (S ≃ₗ[R] T) :=
  ⟨SuperAlgEquiv.toLinearEquiv⟩

/-- `EquivLike` instance for superalgebra equivalences. -/
instance instEquivLike : EquivLike (SuperAlgEquiv R 𝒮 𝒯) S T where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact LinearEquiv.ext (congrFun h₁)

/-- `LinearEquivClass` instance for superalgebra equivalences. -/
instance instLinearEquivClass : LinearEquivClass (SuperAlgEquiv R 𝒮 𝒯) R S T where
  map_add e x y := e.toLinearEquiv.map_add x y
  map_smulₛₗ e r x := e.toLinearEquiv.map_smul r x

@[simp] theorem toFun_eq_coe (e : SuperAlgEquiv R 𝒮 𝒯) : e.toFun = ⇑e := rfl

@[simp, norm_cast] theorem coe_toLinearEquiv (e : SuperAlgEquiv R 𝒮 𝒯) :
    ⇑(e : S ≃ₗ[R] T) = e := rfl

@[simp, grind =] theorem map_mul (e : SuperAlgEquiv R 𝒮 𝒯) (x y : S) : e (x * y) = e x * e y :=
  e.map_mul' x y

@[simp] theorem map_grading_iff (e : SuperAlgEquiv R 𝒮 𝒯) (i : ZMod 2) (x : S) :
    e x ∈ 𝒯 i ↔ x ∈ 𝒮 i := (e.map_grading' i x).symm

theorem map_mem (e : SuperAlgEquiv R 𝒮 𝒯) {i : ZMod 2} {x : S} (hx : x ∈ 𝒮 i) : e x ∈ 𝒯 i :=
  (e.map_grading' i x).mp hx

@[ext] theorem ext {e₁ e₂ : SuperAlgEquiv R 𝒮 𝒯} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

end Basic

/-- The identity superalgebra equivalence on `(S, 𝒮)`. -/
def refl (R : Type*) {S : Type*} [CommRing R] [NonUnitalNonAssocRing S] [Module R S]
    (𝒮 : ZMod 2 → Submodule R S) : SuperAlgEquiv R 𝒮 𝒮 :=
  ⟨LinearEquiv.refl R S, fun _ _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩

section BasicOps
variable {R S T U : Type*} [CommRing R]
variable [NonUnitalNonAssocRing S] [Module R S] [NonUnitalNonAssocRing T] [Module R T]
variable [NonUnitalNonAssocRing U] [Module R U]
variable {𝒮 : ZMod 2 → Submodule R S} {𝒯 : ZMod 2 → Submodule R T} {𝒰 : ZMod 2 → Submodule R U}

@[simp] theorem refl_apply (x : S) : refl R 𝒮 x = x := rfl

/-- The inverse of a superalgebra equivalence. -/
@[symm] def symm (e : SuperAlgEquiv R 𝒮 𝒯) : SuperAlgEquiv R 𝒯 𝒮 where
  toLinearEquiv := e.toLinearEquiv.symm
  map_mul' x y := e.toLinearEquiv.injective <| by
    change e (e.toLinearEquiv.symm (x * y)) = e (e.toLinearEquiv.symm x * e.toLinearEquiv.symm y)
    rw [e.map_mul, ← coe_toLinearEquiv, e.toLinearEquiv.apply_symm_apply,
      e.toLinearEquiv.apply_symm_apply, e.toLinearEquiv.apply_symm_apply]
  map_grading' i y := by
    change y ∈ 𝒯 i ↔ e.toLinearEquiv.symm y ∈ 𝒮 i
    have h := e.map_grading_iff i (e.toLinearEquiv.symm y)
    rwa [← coe_toLinearEquiv, e.toLinearEquiv.apply_symm_apply] at h

@[simp] theorem symm_apply_apply (e : SuperAlgEquiv R 𝒮 𝒯) (x : S) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

@[simp] theorem apply_symm_apply (e : SuperAlgEquiv R 𝒮 𝒯) (y : T) : e (e.symm y) = y :=
  e.toLinearEquiv.apply_symm_apply y

@[simp] theorem symm_symm (e : SuperAlgEquiv R 𝒮 𝒯) : e.symm.symm = e := rfl

/-- Composition of superalgebra equivalences. -/
@[trans] def trans (e₁ : SuperAlgEquiv R 𝒮 𝒯) (e₂ : SuperAlgEquiv R 𝒯 𝒰) :
    SuperAlgEquiv R 𝒮 𝒰 where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_mul' _ _ := by simp
  map_grading' i x := (e₁.map_grading' i x).trans (e₂.map_grading' i (e₁ x))

@[simp] theorem trans_apply (e₁ : SuperAlgEquiv R 𝒮 𝒯) (e₂ : SuperAlgEquiv R 𝒯 𝒰) (x : S) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

@[simp] theorem map_sblExpr (e : SuperAlgEquiv R 𝒮 𝒯) (i j k l : ZMod 2) (x y z t : S) :
    e (sblExpr i j k l x y z t) = sblExpr i j k l (e x) (e y) (e z) (e t) := by
  have hu : ∀ (u : ℤˣ) (a : S), e (u • a) = u • e a := fun u a ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  simp only [sblExpr_apply, map_add, map_sub, map_mul, hu]

/-- A superalgebra equivalence commutes with homogeneous projections. -/
theorem map_proj [DirectSum.Decomposition 𝒮] [DirectSum.Decomposition 𝒯]
    (e : SuperAlgEquiv R 𝒮 𝒯) (i : ZMod 2) (x : S) : e (proj 𝒮 i x) = proj 𝒯 i (e x) := by
  have hx : e (proj 𝒮 0 x) + e (proj 𝒮 1 x) = e x := by rw [← map_add, proj_zero_add_proj_one]
  have h0 : e (proj 𝒮 0 x) ∈ 𝒯 0 := e.map_mem (proj_mem 𝒮 0 x)
  have h1 : e (proj 𝒮 1 x) ∈ 𝒯 1 := e.map_mem (proj_mem 𝒮 1 x)
  conv_rhs => rw [← hx]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [map_add, proj_of_mem_same 𝒯 h0, proj_of_mem_ne 𝒯 h1 (by decide), add_zero]
  · rw [map_add, proj_of_mem_ne 𝒯 h0 (by decide), proj_of_mem_same 𝒯 h1, zero_add]
end BasicOps

section Transfer
variable {R S T : Type*} [CommRing R]
variable [NonUnitalNonAssocRing S] [Module R S] [NonUnitalNonAssocRing T] [Module R T]
variable {𝒮 : ZMod 2 → Submodule R S} [DirectSum.Decomposition 𝒮]
variable {𝒯 : ZMod 2 → Submodule R T} [DirectSum.Decomposition 𝒯]

private theorem isBinaryLieSuperalgebra_of_equiv [IsScalarTower R S S] [SMulCommClass R S S]
    [IsScalarTower R T T] [SMulCommClass R T T] (e : SuperAlgEquiv R 𝒮 𝒯)
    (hS : IsBinaryLieSuperalgebra R 𝒮) : IsBinaryLieSuperalgebra R 𝒯 where
  mul_mem_grading := fun {i j x y} hx hy ↦ by
    rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← e.map_mul]
    exact e.map_mem (hS.mul_mem_grading (e.symm.map_mem hx) (e.symm.map_mem hy))
  mul_skew := fun {i j x y} hx hy ↦ by
    have hf := congrArg e (hS.mul_skew (e.symm.map_mem hx) (e.symm.map_mem hy))
    have hu : ∀ (u : ℤˣ) (a : S), e (u • a) = u • e a := fun u a ↦ by
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    simpa only [e.map_mul, e.apply_symm_apply, map_neg, hu] using hf
  sbl_eq_zero := fun {i j k l x y z t} hx hy hz ht ↦ by
    have hf := congrArg e (hS.sbl_eq_zero (e.symm.map_mem hx) (e.symm.map_mem hy)
      (e.symm.map_mem hz) (e.symm.map_mem ht))
    simpa only [e.map_sblExpr, e.apply_symm_apply, map_zero] using hf

/-- `IsBinaryLieSuperalgebra` is preserved under superalgebra equivalences. -/
theorem isBinaryLieSuperalgebra_iff [IsScalarTower R S S] [SMulCommClass R S S]
    [IsScalarTower R T T] [SMulCommClass R T T] (e : SuperAlgEquiv R 𝒮 𝒯) :
    IsBinaryLieSuperalgebra R 𝒮 ↔ IsBinaryLieSuperalgebra R 𝒯 :=
  ⟨isBinaryLieSuperalgebra_of_equiv e, isBinaryLieSuperalgebra_of_equiv e.symm⟩

private theorem isSimpleSuperalgebra_of_equiv (e : SuperAlgEquiv R 𝒮 𝒯)
    (hS : IsSimpleSuperalgebra R 𝒮) : IsSimpleSuperalgebra R 𝒯 := by
  obtain ⟨⟨x, y, hxy⟩, hId⟩ := hS
  refine ⟨⟨e x, e y, fun h ↦ hxy (e.toLinearEquiv.injective (by
    change e (x * y) = e 0; rw [e.map_mul, h, map_zero]))⟩, fun J hJ ↦ ?_⟩
  let I : Submodule R S := J.comap e.toLinearEquiv.toLinearMap
  have hI_gr : IsGradedSubmodule 𝒮 I := fun i a ha ↦ by
    change e (proj 𝒮 i a) ∈ J; rw [e.map_proj]; exact hJ.1 i (e a) ha
  have hI_id : IsTwoSidedIdeal R I := hJ.2.comap R e.map_mul
  rcases hId I ⟨hI_gr, hI_id⟩ with hbot | htop
  · left; rw [eq_bot_iff]; intro b hb
    have hmem : e.symm b ∈ I := by change e (e.symm b) ∈ J; rwa [e.apply_symm_apply]
    rw [hbot, Submodule.mem_bot] at hmem
    rw [Submodule.mem_bot, ← e.apply_symm_apply b, hmem, map_zero]
  · right; rw [eq_top_iff]; intro b _
    have hmem : e.symm b ∈ I := htop.symm ▸ (trivial : e.symm b ∈ (⊤ : Submodule R S))
    change e (e.symm b) ∈ J at hmem; rwa [e.apply_symm_apply] at hmem

/-- `IsSimpleSuperalgebra` is preserved under superalgebra equivalences. -/
theorem isSimpleSuperalgebra_iff (e : SuperAlgEquiv R 𝒮 𝒯) :
    IsSimpleSuperalgebra R 𝒮 ↔ IsSimpleSuperalgebra R 𝒯 :=
  ⟨isSimpleSuperalgebra_of_equiv e, isSimpleSuperalgebra_of_equiv e.symm⟩

private theorem isLieSuperalgebra_of_equiv [IsScalarTower R S S] [SMulCommClass R S S]
    [IsScalarTower R T T] [SMulCommClass R T T] (e : SuperAlgEquiv R 𝒮 𝒯)
    (hS : IsLieSuperalgebra R 𝒮) : IsLieSuperalgebra R 𝒯 where
  mul_mem_grading := fun {i j x y} hx hy ↦ by
    rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← e.map_mul]
    exact e.map_mem (hS.mul_mem_grading (e.symm.map_mem hx) (e.symm.map_mem hy))
  mul_skew := fun {i j x y} hx hy ↦ by
    have hf := congrArg e (hS.mul_skew (e.symm.map_mem hx) (e.symm.map_mem hy))
    have hu : ∀ (u : ℤˣ) (a : S), e (u • a) = u • e a := fun u a ↦ by
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    simpa only [e.map_mul, e.apply_symm_apply, map_neg, hu] using hf
  mul_jacobi := fun {i j k x y z} hx hy hz ↦ by
    have hf := congrArg e (hS.mul_jacobi (e.symm.map_mem hx) (e.symm.map_mem hy)
      (e.symm.map_mem hz))
    have hu : ∀ (u : ℤˣ) (a : S), e (u • a) = u • e a := fun u a ↦ by
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    simpa only [map_add, map_zero, e.map_mul, e.apply_symm_apply, hu] using hf

/-- `IsLieSuperalgebra` is preserved under superalgebra equivalences. -/
theorem isLieSuperalgebra_iff [IsScalarTower R S S] [SMulCommClass R S S]
    [IsScalarTower R T T] [SMulCommClass R T T] (e : SuperAlgEquiv R 𝒮 𝒯) :
    IsLieSuperalgebra R 𝒮 ↔ IsLieSuperalgebra R 𝒯 :=
  ⟨isLieSuperalgebra_of_equiv e, isLieSuperalgebra_of_equiv e.symm⟩
end Transfer
end SuperAlgEquiv

/-! ### 2. The two-dimensional simple non-Lie binary Lie superalgebra `B₂` -/

/-- The two-dimensional superalgebra `B₂(R) = R · e ⊕ R · x` carried by `R × R` with
`e * e = 0`, `e * x = -x * e = x`, `x * x = e`. -/
def SuperalgebraB2 (R : Type*) : Type _ := R × R

namespace SuperalgebraB2
variable {R : Type*}
/-- Constructs `a • e + b • x` in `SuperalgebraB2 R`. -/
def of (a b : R) : SuperalgebraB2 R := (a, b)

/-- Even coordinate of an element of `SuperalgebraB2 R`. -/
def fst (p : SuperalgebraB2 R) : R := p.1

/-- Odd coordinate of an element of `SuperalgebraB2 R`. -/
def snd (p : SuperalgebraB2 R) : R := p.2

@[simp, grind =] theorem fst_of (a b : R) : fst (of a b) = a := rfl

@[simp, grind =] theorem snd_of (a b : R) : snd (of a b) = b := rfl

@[ext] theorem ext {p q : SuperalgebraB2 R} (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q :=
  Prod.ext h1 h2

/-- The canonical even basis element `e = (1, 0)` of `SuperalgebraB2 R`. -/
def e (R : Type*) [CommRing R] : SuperalgebraB2 R := of 1 0

/-- The canonical odd basis element `x = (0, 1)` of `SuperalgebraB2 R`. -/
def x (R : Type*) [CommRing R] : SuperalgebraB2 R := of 0 1

section Ring
variable [CommRing R]

/-- Additive commutative group structure on `SuperalgebraB2 R` inherited from `R × R`. -/
instance instAddCommGroup : AddCommGroup (SuperalgebraB2 R) :=
  inferInstanceAs (AddCommGroup (R × R))

/-- `R`-module structure on `SuperalgebraB2 R` inherited from `R × R`. -/
instance instModule : Module R (SuperalgebraB2 R) := inferInstanceAs (Module R (R × R))

/-- `SuperalgebraB2 R` is nontrivial whenever `R` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (SuperalgebraB2 R) :=
  ⟨⟨e R, 0, fun h ↦ one_ne_zero (congrArg fst h)⟩⟩

@[simp] theorem fst_zero : fst (0 : SuperalgebraB2 R) = 0 := rfl

@[simp] theorem snd_zero : snd (0 : SuperalgebraB2 R) = 0 := rfl

@[simp] theorem fst_add (p q : SuperalgebraB2 R) : fst (p + q) = fst p + fst q := rfl

@[simp] theorem snd_add (p q : SuperalgebraB2 R) : snd (p + q) = snd p + snd q := rfl

@[simp] theorem fst_neg (p : SuperalgebraB2 R) : fst (-p) = -fst p := rfl

@[simp] theorem snd_neg (p : SuperalgebraB2 R) : snd (-p) = -snd p := rfl

@[simp] theorem fst_sub (p q : SuperalgebraB2 R) : fst (p - q) = fst p - fst q := rfl

@[simp] theorem snd_sub (p q : SuperalgebraB2 R) : snd (p - q) = snd p - snd q := rfl

@[simp] theorem fst_smul (r : R) (p : SuperalgebraB2 R) : fst (r • p) = r * fst p := rfl

@[simp] theorem snd_smul (r : R) (p : SuperalgebraB2 R) : snd (r • p) = r * snd p := rfl

/-- Non-unital non-associative multiplication on `SuperalgebraB2 R` satisfying
`e * e = 0`, `e * x = -x * e = x`, and `x * x = e`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (SuperalgebraB2 R) :=
  { (inferInstance : AddCommGroup (SuperalgebraB2 R)) with
    mul := fun p q ↦ of (p.snd * q.snd) (p.fst * q.snd - p.snd * q.fst)
    left_distrib := fun p q r ↦ ext (mul_add _ _ _) (by
      change p.fst * (q.snd + r.snd) - p.snd * (q.fst + r.fst) =
        (p.fst * q.snd - p.snd * q.fst) + (p.fst * r.snd - p.snd * r.fst); ring)
    right_distrib := fun p q r ↦ ext (add_mul _ _ _) (by
      change (p.fst + q.fst) * r.snd - (p.snd + q.snd) * r.fst =
        (p.fst * r.snd - p.snd * r.fst) + (q.fst * r.snd - q.snd * r.fst); ring)
    zero_mul := fun p ↦ ext (zero_mul _) (by change 0 * p.snd - 0 * p.fst = 0; ring)
    mul_zero := fun p ↦ ext (mul_zero _) (by change p.fst * 0 - p.snd * 0 = 0; ring) }

@[simp, grind =] theorem fst_mul (p q : SuperalgebraB2 R) : fst (p * q) = snd p * snd q := rfl

@[simp, grind =] theorem snd_mul (p q : SuperalgebraB2 R) :
    snd (p * q) = fst p * snd q - snd p * fst q := rfl

@[simp] theorem e_mul_e : e R * e R = 0 := by ext <;> simp [e]

@[simp] theorem e_mul_x : e R * x R = x R := by ext <;> simp [e, x]

@[simp] theorem x_mul_e : x R * e R = -x R := by ext <;> simp [e, x]

@[simp] theorem x_mul_x : x R * x R = e R := by ext <;> simp [e, x]

/-- Left `R`-scalar compatibility for multiplication on `SuperalgebraB2 R`. -/
instance instIsScalarTower : IsScalarTower R (SuperalgebraB2 R) (SuperalgebraB2 R) :=
  ⟨fun _ _ _ ↦ ext (by simp [mul_assoc]) (by simp; ring)⟩

/-- Right `R`-scalar compatibility for multiplication on `SuperalgebraB2 R`. -/
instance instSMulCommClass : SMulCommClass R (SuperalgebraB2 R) (SuperalgebraB2 R) :=
  ⟨fun _ _ _ ↦ ext (by simp [mul_left_comm]) (by simp; ring)⟩
end Ring
end SuperalgebraB2

/-- Canonical `ZMod 2`-grading on `SuperalgebraB2 R`: even `R · e`, odd `R · x`. -/
def b2Grading (R : Type*) [CommRing R] : ZMod 2 → Submodule R (SuperalgebraB2 R) :=
  Superalgebra.prodGrading R R R

theorem b2Grading_def (R : Type*) [CommRing R] : b2Grading R = Superalgebra.prodGrading R R R := rfl

@[simp, grind =] theorem mem_b2Grading_zero_iff {R : Type*} [CommRing R] {p : SuperalgebraB2 R} :
    p ∈ b2Grading R 0 ↔ p.snd = 0 := Superalgebra.mem_prodGrading_zero_iff R R R

@[simp, grind =] theorem mem_b2Grading_one_iff {R : Type*} [CommRing R] {p : SuperalgebraB2 R} :
    p ∈ b2Grading R 1 ↔ p.fst = 0 := Superalgebra.mem_prodGrading_one_iff R R R

/-- Direct-sum decomposition of `SuperalgebraB2 R` into its even and odd components. -/
instance instDecompositionB2Grading (R : Type*) [CommRing R] :
    DirectSum.Decomposition (b2Grading R) := Superalgebra.instDecompositionProdGrading R R R

/-- Over any commutative ring `R`, `SuperalgebraB2 R` is a binary Lie superalgebra. -/
instance instIsBinaryLieSuperalgebraB2 (R : Type*) [CommRing R] :
    IsBinaryLieSuperalgebra R (b2Grading R) where
  mul_mem_grading := fun {i j p q} hp hq ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simp only [add_zero, mem_b2Grading_zero_iff, SuperalgebraB2.snd_mul] at hp hq ⊢
      rw [hp, hq]; ring
    · simp only [zero_add, mem_b2Grading_zero_iff, mem_b2Grading_one_iff,
        SuperalgebraB2.fst_mul] at hp hq ⊢; rw [hp, zero_mul]
    · simp only [add_zero, mem_b2Grading_zero_iff, mem_b2Grading_one_iff,
        SuperalgebraB2.fst_mul] at hp hq ⊢; rw [hq, mul_zero]
    · rw [show (1 : ZMod 2) + 1 = 0 by decide, mem_b2Grading_zero_iff, SuperalgebraB2.snd_mul]
      rw [mem_b2Grading_one_iff] at hp hq; rw [hp, hq]; ring
  mul_skew := fun {i j p q} hp hq ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [mem_b2Grading_zero_iff] at hp hq; ext <;> simp [hp, hq]
    · rw [mem_b2Grading_zero_iff] at hp; rw [mem_b2Grading_one_iff] at hq
      ext <;> simp [hp, hq, mul_comm]
    · rw [mem_b2Grading_one_iff] at hp; rw [mem_b2Grading_zero_iff] at hq
      ext <;> simp [hp, hq, mul_comm]
    · rw [mem_b2Grading_one_iff] at hp hq; ext <;> simp [hp, hq, mul_comm]
  sbl_eq_zero := fun {i j k l p q r s} hp hq hr hs ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases eq_zero_or_eq_one k with rfl | rfl <;> rcases eq_zero_or_eq_one l with rfl | rfl <;>
      · simp only [mem_b2Grading_zero_iff, mem_b2Grading_one_iff] at hp hq hr hs
        refine SuperalgebraB2.ext ?_ ?_ <;>
          (simp only [sblExpr_apply, koszulSign_zero_left, koszulSign_zero_right,
            koszulSign_one_one, one_smul, Units.neg_smul, SuperalgebraB2.fst_add,
            SuperalgebraB2.fst_sub, SuperalgebraB2.fst_neg, SuperalgebraB2.fst_mul,
            SuperalgebraB2.fst_zero, SuperalgebraB2.snd_add, SuperalgebraB2.snd_sub,
            SuperalgebraB2.snd_neg, SuperalgebraB2.snd_mul, SuperalgebraB2.snd_zero,
            hp, hq, hr, hs]; ring)

/-- Over any field `K`, `SuperalgebraB2 K` is a simple superalgebra. -/
theorem isSimpleSuperalgebra_b2 (K : Type*) [Field K] : IsSimpleSuperalgebra K (b2Grading K) := by
  refine ⟨⟨SuperalgebraB2.x K, SuperalgebraB2.x K, fun h ↦
    one_ne_zero (congrArg SuperalgebraB2.fst (SuperalgebraB2.x_mul_x.symm.trans h))⟩,
    fun I ⟨hI_gr, hI_L, _⟩ ↦ ?_⟩
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right; rw [eq_top_iff]
    obtain ⟨p, hpI, hp0⟩ := (Submodule.ne_bot_iff I).mp hbot
    have hp0_mem : SuperalgebraB2.of p.fst 0 ∈ I := by
      have h := hI_gr 0 p hpI
      rwa [show Superalgebra.proj (b2Grading K) 0 p = SuperalgebraB2.of p.fst 0 from
        Superalgebra.proj_prodGrading_zero K K K p] at h
    have hp1_mem : SuperalgebraB2.of 0 p.snd ∈ I := by
      have h := hI_gr 1 p hpI
      rwa [show Superalgebra.proj (b2Grading K) 1 p = SuperalgebraB2.of 0 p.snd from
        Superalgebra.proj_prodGrading_one K K K p] at h
    have he_x : SuperalgebraB2.e K ∈ I ∧ SuperalgebraB2.x K ∈ I := by
      by_cases hf : p.fst ≠ 0
      · have he : SuperalgebraB2.e K ∈ I := by
          have : p.fst⁻¹ • SuperalgebraB2.of p.fst 0 = SuperalgebraB2.e K := by
            ext <;> simp [SuperalgebraB2.e, inv_mul_cancel₀ hf]
          exact this ▸ I.smul_mem p.fst⁻¹ hp0_mem
        have hx : SuperalgebraB2.x K ∈ I := by
          have := hI_L (SuperalgebraB2.x K) (SuperalgebraB2.e K) he
          rw [SuperalgebraB2.x_mul_e] at this; exact neg_neg (SuperalgebraB2.x K) ▸ neg_mem this
        exact ⟨he, hx⟩
      · push Not at hf
        have hs : p.snd ≠ 0 := fun hs ↦ hp0 (SuperalgebraB2.ext hf hs)
        have hx : SuperalgebraB2.x K ∈ I := by
          have : p.snd⁻¹ • SuperalgebraB2.of 0 p.snd = SuperalgebraB2.x K := by
            ext <;> simp [SuperalgebraB2.x, inv_mul_cancel₀ hs]
          exact this ▸ I.smul_mem p.snd⁻¹ hp1_mem
        have he : SuperalgebraB2.e K ∈ I := by
          have := hI_L (SuperalgebraB2.x K) (SuperalgebraB2.x K) hx
          rwa [SuperalgebraB2.x_mul_x] at this
        exact ⟨he, hx⟩
    intro q _
    have hq : q = q.fst • SuperalgebraB2.e K + q.snd • SuperalgebraB2.x K := by
      ext <;> simp [SuperalgebraB2.e, SuperalgebraB2.x]
    rw [hq]; exact add_mem (I.smul_mem q.fst he_x.1) (I.smul_mem q.snd he_x.2)

/-- Whenever `(3 : R) ≠ 0`, `SuperalgebraB2 R` is not a Lie superalgebra. -/
theorem not_isLieSuperalgebra_b2 (R : Type*) [CommRing R] (h3 : (3 : R) ≠ 0) :
    ¬ IsLieSuperalgebra R (b2Grading R) := fun hLie ↦ by
  have hx : SuperalgebraB2.x R ∈ b2Grading R 1 := by simp [SuperalgebraB2.x]
  have hjac := hLie.mul_jacobi hx hx hx
  simp only [koszulSign_one_one, Units.neg_smul, one_smul, SuperalgebraB2.x_mul_x,
    SuperalgebraB2.e_mul_x] at hjac
  have hsnd := congrArg SuperalgebraB2.snd hjac
  simp only [SuperalgebraB2.snd_add, SuperalgebraB2.snd_neg, SuperalgebraB2.snd_zero,
    SuperalgebraB2.x, SuperalgebraB2.snd_of] at hsnd
  have h3' : -(3 : R) = 0 := by rw [show -(3 : R) = -1 + -1 + -1 by ring]; exact hsnd
  exact h3 (neg_eq_zero.mp h3')

/-! ### 3. Non-vacuity and non-tautology witnesses over `ℚ` -/

/-- Witness: over `ℚ`, `SuperalgebraB2 ℚ` is a nontrivial simple non-Lie binary Lie superalgebra. -/
theorem witness_b2_rat :
    IsBinaryLieSuperalgebra ℚ (b2Grading ℚ) ∧
      IsSimpleSuperalgebra ℚ (b2Grading ℚ) ∧
      ¬ IsLieSuperalgebra ℚ (b2Grading ℚ) :=
  ⟨instIsBinaryLieSuperalgebraB2 ℚ, isSimpleSuperalgebra_b2 ℚ,
    not_isLieSuperalgebra_b2 ℚ (by norm_num)⟩

/-- Type synonym carrying the zero-multiplication (abelian) non-unital non-associative algebra
structure on `R`, used for nontrivial Lie and non-simple witnesses. -/
def AbelianAlg (R : Type*) : Type _ := R

namespace AbelianAlg

/-- Additive commutative group structure on `AbelianAlg R` inherited from `R`. -/
instance instAddCommGroup (R : Type*) [CommRing R] : AddCommGroup (AbelianAlg R) :=
  inferInstanceAs (AddCommGroup R)

/-- `R`-module structure on `AbelianAlg R` inherited from `R`. -/
instance instModule (R : Type*) [CommRing R] : Module R (AbelianAlg R) :=
  inferInstanceAs (Module R R)

/-- `AbelianAlg R` is nontrivial whenever `R` is nontrivial. -/
instance instNontrivial (R : Type*) [Nontrivial R] : Nontrivial (AbelianAlg R) :=
  inferInstanceAs (Nontrivial R)

/-- Zero-multiplication non-unital non-associative ring structure on `AbelianAlg R`. -/
instance instNonUnitalNonAssocRing (R : Type*) [CommRing R] :
    NonUnitalNonAssocRing (AbelianAlg R) :=
  { (inferInstance : AddCommGroup (AbelianAlg R)) with
    mul := fun _ _ ↦ 0, left_distrib := fun _ _ _ ↦ (add_zero 0).symm,
    right_distrib := fun _ _ _ ↦ (add_zero 0).symm,
    zero_mul := fun _ ↦ rfl, mul_zero := fun _ ↦ rfl }

/-- Left `R`-scalar compatibility for zero multiplication on `AbelianAlg R`. -/
instance instIsScalarTower (R : Type*) [CommRing R] :
    IsScalarTower R (AbelianAlg R) (AbelianAlg R) := ⟨fun _ _ _ ↦ (smul_zero _).symm⟩

/-- Right `R`-scalar compatibility for zero multiplication on `AbelianAlg R`. -/
instance instSMulCommClass (R : Type*) [CommRing R] :
    SMulCommClass R (AbelianAlg R) (AbelianAlg R) := ⟨fun _ _ _ ↦ smul_zero _⟩

/-- Every abelian algebra with its purely even grading is a Lie superalgebra. -/
instance instIsLieSuperalgebra (R : Type*) [CommRing R] :
    IsLieSuperalgebra R (purelyEvenGrading R (AbelianAlg R)) where
  mul_mem_grading _ _ _ _ _ _ := zero_mem _
  mul_skew _ _ _ _ _ _ := by
    change (0 : AbelianAlg R) = -(koszulSign _ _ • (0 : AbelianAlg R)); simp
  mul_jacobi _ _ _ _ _ _ _ _ _ := by
    change koszulSign _ _ • (0 : AbelianAlg R) + koszulSign _ _ • (0 : AbelianAlg R) +
      koszulSign _ _ • (0 : AbelianAlg R) = 0
    simp
end AbelianAlg

/-- Witness: over `ℚ`, `AbelianAlg ℚ` is a nontrivial non-simple Lie (and binary Lie)
superalgebra. -/
theorem witness_abelian_rat :
    IsLieSuperalgebra ℚ (purelyEvenGrading ℚ (AbelianAlg ℚ)) ∧
      IsBinaryLieSuperalgebra ℚ (purelyEvenGrading ℚ (AbelianAlg ℚ)) ∧
      ¬ IsSimpleSuperalgebra ℚ (purelyEvenGrading ℚ (AbelianAlg ℚ)) :=
  ⟨AbelianAlg.instIsLieSuperalgebra ℚ,
    (AbelianAlg.instIsLieSuperalgebra ℚ).toIsBinaryLieSuperalgebra,
    fun ⟨⟨_, _, h⟩, _⟩ ↦ h rfl⟩

end BinaryLie
