module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Nilpotent.Defs

import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Find
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Zeon Algebras, Blade Bases, Universal Property, and Nilpotency Invariants

This module develops the commutative zeon (nil-Clifford) algebra $\mathcal{Z}_\iota(R)$ over a
commutative semiring `R` on an arbitrary index type `ι` without requiring `[DecidableEq ι]` on the
carrier or its ring and algebra instances. Elements are finitely supported formal `R`-linear
combinations of finite subsets `I : Finset ι` (basis blades $\zeta_I$), multiplied by the
disjoint-union rule $\zeta_I \zeta_J = \zeta_{I \cup J}$ when `Disjoint I J` and `0` otherwise.

## Main definitions

- `PaperLib.ZeonAlgebra`: the zeon algebra $\mathcal{Z}_\iota(R)$ over `R` on index type `ι`.
- `PaperLib.ZeonAlgebra.coeff`, `PaperLib.ZeonAlgebra.support`, `PaperLib.ZeonAlgebra.blade`,
  `PaperLib.ZeonAlgebra.gen`: blade coordinates, finite support, basis blades $\zeta_I$, and
  generators $\zeta_i$.
- `PaperLib.ZeonAlgebra.bladeBasis`: the canonical `R`-module basis indexed by `Finset ι`.
- `PaperLib.ZeonAlgebra.lift`, `PaperLib.ZeonAlgebra.mapEmbed`,
  `PaperLib.ZeonAlgebra.mvPolynomialQuotientAlgEquiv`: universal property for square-zero families,
  injective functoriality along `ι ↪ κ`, and the polynomial quotient isomorphism
  $R[X_i \mid i \in \iota] / \langle X_i^2 \rangle \simeq \mathcal{Z}_\iota(R)$.
- `PaperLib.ZeonAlgebra.gradeProj`, `PaperLib.ZeonAlgebra.scalarPart`,
  `PaperLib.ZeonAlgebra.dualPart`, `PaperLib.ZeonAlgebra.scalarSum`,
  `PaperLib.ZeonAlgebra.nilpotencyIndex`, `PaperLib.ZeonAlgebra.minGrade`:
  homogeneous grade projections $\langle z \rangle_k$, scalar part $\mathfrak{R} z$, nilpotent dual
  part $\mathfrak{D} z$, scalar sum $\langle\!\langle z \rangle\!\rangle$, nilpotency index
  $\kappa(z)$, and minimal grade $\natural z$.

## Main results

- `PaperLib.ZeonAlgebra.coeff_mul`: subset-convolution formula for blade coordinates of a product.
- `PaperLib.ZeonAlgebra.prod_gen`, `PaperLib.ZeonAlgebra.gen_sq`: generator product and square-zero
  identities.
- `PaperLib.ZeonAlgebra.mapEmbed_injective`: injectivity of functorial embeddings along `ι ↪ κ`.
- `PaperLib.ZeonAlgebra.gradeProj_mul_gradeProj`: multiplicativity of the homogeneous grading.
- `PaperLib.ZeonAlgebra.sum_gen_pow`, `PaperLib.ZeonAlgebra.nilpotencyIndex_sum_gen`: factorial
  power law and sharp nilpotency index for sums of generators.
- `PaperLib.ZeonAlgebra.isNilpotent_dualPart`,
  `PaperLib.ZeonAlgebra.isNilpotent_iff_scalarPart_eq_zero`:
  nilpotency of the dual part and characterization of nilpotent elements over reduced rings.

## References

- R. Schott and G. S. Staples, *Operator Calculus on Graphs*, Imperial College Press, 2012.
  DOI: 10.1142/p843.
- A. F. Neto and P. H. R. dos Anjos, *Zeon Algebra and Combinatorial Identities*, SIAM Review
  56 (2014), 353–370. DOI: 10.1137/130906684.
- D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, GTM 150, Springer,
  1995. DOI: 10.1007/978-1-4612-5350-1.
-/

public noncomputable section

namespace PaperLib

open Finset

/-- The zeon (nil-Clifford) algebra $\mathcal{Z}_\iota(R)$ over `R` on an index type `ι`,
represented as finitely supported formal `R`-linear combinations of finite subsets of `ι`. -/
structure ZeonAlgebra (R : Type*) (ι : Type*) [CommSemiring R] where
  /-- Underlying finitely supported coefficient function on `Finset ι`. -/
  toFinsupp : Finset ι →₀ R

namespace ZeonAlgebra

section CommSemiring

variable {R ι : Type*} [CommSemiring R]

/-- The `I`-th blade coefficient $z_I$ of a zeon element `z`. -/
def coeff (z : ZeonAlgebra R ι) (I : Finset ι) : R :=
  z.toFinsupp I

/-- The finite support $\{I \in \mathcal{F}(\iota) \mid z_I \neq 0\}$ of a zeon element `z`. -/
def support (z : ZeonAlgebra R ι) : Finset (Finset ι) :=
  z.toFinsupp.support

theorem coeff_def (z : ZeonAlgebra R ι) (I : Finset ι) : z.coeff I = z.toFinsupp I := by rfl

theorem support_def (z : ZeonAlgebra R ι) : z.support = z.toFinsupp.support := by rfl

theorem toFinsupp_injective : Function.Injective (toFinsupp : ZeonAlgebra R ι → Finset ι →₀ R) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk h

@[ext]
theorem ext {z w : ZeonAlgebra R ι} (h : ∀ I : Finset ι, z.coeff I = w.coeff I) : z = w :=
  toFinsupp_injective (Finsupp.ext h)

@[simp, grind =]
theorem mem_support_iff {z : ZeonAlgebra R ι} {I : Finset ι} :
    I ∈ z.support ↔ z.coeff I ≠ 0 :=
  Finsupp.mem_support_iff

/-- Zero element of `ZeonAlgebra R ι`. -/
instance : Zero (ZeonAlgebra R ι) := ⟨⟨0⟩⟩

/-- Default inhabitant of `ZeonAlgebra R ι`. -/
instance : Inhabited (ZeonAlgebra R ι) := ⟨0⟩

/-- Pointwise addition on `ZeonAlgebra R ι`. -/
instance : Add (ZeonAlgebra R ι) := ⟨fun z w ↦ ⟨z.toFinsupp + w.toFinsupp⟩⟩

/-- Natural-number scalar multiplication on `ZeonAlgebra R ι`. -/
instance : SMul ℕ (ZeonAlgebra R ι) := ⟨fun n z ↦ ⟨n • z.toFinsupp⟩⟩

/-- Scalar action of `R` on `ZeonAlgebra R ι`. -/
instance : SMul R (ZeonAlgebra R ι) := ⟨fun r z ↦ ⟨r • z.toFinsupp⟩⟩

/-- Additive commutative monoid structure on `ZeonAlgebra R ι`. -/
instance : AddCommMonoid (ZeonAlgebra R ι) :=
  toFinsupp_injective.addCommMonoid toFinsupp rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `ZeonAlgebra R ι`. -/
instance : Module R (ZeonAlgebra R ι) :=
  toFinsupp_injective.module R ⟨⟨toFinsupp, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)

@[simp, grind =]
theorem coeff_zero (I : Finset ι) : (0 : ZeonAlgebra R ι).coeff I = 0 := by rfl

@[simp]
theorem support_zero : (0 : ZeonAlgebra R ι).support = ∅ := Finsupp.support_zero

@[simp, grind =]
theorem coeff_add (z w : ZeonAlgebra R ι) (I : Finset ι) :
    (z + w).coeff I = z.coeff I + w.coeff I := by rfl

theorem coeff_nsmul (n : ℕ) (z : ZeonAlgebra R ι) (I : Finset ι) :
    (n • z).coeff I = n • z.coeff I := by rfl

@[simp, grind =]
theorem coeff_smul (r : R) (z : ZeonAlgebra R ι) (I : Finset ι) :
    (r • z).coeff I = r * z.coeff I := by rfl

@[simp]
theorem coeff_sum {α : Type*} (s : Finset α) (f : α → ZeonAlgebra R ι) (I : Finset ι) :
    (∑ a ∈ s, f a).coeff I = ∑ a ∈ s, (f a).coeff I := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Canonical `R`-linear equivalence between `ZeonAlgebra R ι` and `Finset ι →₀ R`. -/
def toFinsuppLinearEquiv (R' ι' : Type*) [CommSemiring R'] :
    ZeonAlgebra R' ι' ≃ₗ[R'] (Finset ι' →₀ R') where
  toFun := toFinsupp
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The canonical `R`-module basis of `ZeonAlgebra R ι` indexed by `Finset ι`. -/
def bladeBasis (R' : Type*) (ι' : Type*) [CommSemiring R'] :
    Module.Basis (Finset ι') R' (ZeonAlgebra R' ι') :=
  Module.Basis.ofRepr (toFinsuppLinearEquiv R' ι')

/-- The basis blade $\zeta_I \in \mathcal{Z}_\iota(R)$ indexed by a finite subset `I : Finset ι`. -/
def blade (R' : Type*) [CommSemiring R'] {ι' : Type*} (I : Finset ι') :
    ZeonAlgebra R' ι' :=
  ⟨Finsupp.single I 1⟩

/-- The $i$-th zeon generator $\zeta_i := \zeta_{\{i\}} \in \mathcal{Z}_\iota(R)$. -/
def gen (R' : Type*) [CommSemiring R'] {ι' : Type*} (i : ι') :
    ZeonAlgebra R' ι' :=
  blade R' {i}

/-- Multiplicative identity $1 := \zeta_\varnothing$ of `ZeonAlgebra R ι`. -/
instance : One (ZeonAlgebra R ι) := ⟨blade R ∅⟩

theorem gen_def (i : ι) : gen R i = blade R {i} := by rfl

@[simp]
theorem blade_empty : blade R (∅ : Finset ι) = 1 := by rfl

@[simp]
theorem blade_singleton (i : ι) : blade R ({i} : Finset ι) = gen R i := by rfl

@[simp]
theorem bladeBasis_apply (I : Finset ι) : bladeBasis R ι I = blade R I := by rfl

@[simp]
theorem bladeBasis_repr_apply (z : ZeonAlgebra R ι) (I : Finset ι) :
    (bladeBasis R ι).repr z I = z.coeff I := by rfl

@[simp]
theorem coeff_one_empty : (1 : ZeonAlgebra R ι).coeff ∅ = 1 :=
  Finsupp.single_eq_same

@[simp]
theorem coeff_one [DecidableEq ι] (I : Finset ι) :
    (1 : ZeonAlgebra R ι).coeff I = if I = ∅ then 1 else 0 := by
  change Finsupp.single (∅ : Finset ι) (1 : R) I = if I = ∅ then 1 else 0
  rw [Finsupp.single_apply]
  by_cases h : I = ∅
  · subst h; simp
  · simp [h, Ne.symm h]

@[simp]
theorem coeff_blade [DecidableEq ι] (I J : Finset ι) :
    (blade R I).coeff J = if I = J then 1 else 0 :=
  Finsupp.single_apply

@[simp]
theorem coeff_blade_self (I : Finset ι) : (blade R I).coeff I = 1 :=
  Finsupp.single_eq_same

@[simp]
theorem coeff_gen [DecidableEq ι] (i : ι) (J : Finset ι) :
    (gen R i).coeff J = if {i} = J then 1 else 0 :=
  Finsupp.single_apply

@[simp]
theorem coeff_gen_self (i : ι) : (gen R i).coeff {i} = 1 :=
  Finsupp.single_eq_same

theorem blade_ne_zero [Nontrivial R] (I : Finset ι) : blade R I ≠ 0 := by
  intro h
  have hc := congrArg (fun z ↦ z.coeff I) h
  simp at hc

@[simp]
theorem blade_eq_zero_iff [Nontrivial R] (I : Finset ι) : blade R I = 0 ↔ False :=
  iff_false_intro (blade_ne_zero I)

theorem gen_ne_zero [Nontrivial R] (i : ι) : gen R i ≠ 0 :=
  blade_ne_zero {i}

/-- Canonical expansion of a zeon element over its finite support in the blade basis. -/
theorem sum_support_coeff_smul_blade (z : ZeonAlgebra R ι) :
    ∑ I ∈ z.support, z.coeff I • blade R I = z := by
  classical
  ext J
  rw [coeff_sum]
  by_cases hJ : J ∈ z.support
  · rw [Finset.sum_eq_single J]
    · simp
    · intro I _ hIJ; simp [hIJ]
    · intro hnot; exact (hnot hJ).elim
  · have hzJ : z.coeff J = 0 := by simpa using hJ
    rw [hzJ]
    refine Finset.sum_eq_zero fun I hI ↦ ?_
    have hIJ : I ≠ J := fun hEq ↦ hJ (hEq ▸ hI)
    simp [hIJ]

/-- Linear induction principle on `ZeonAlgebra R ι` along scalar multiples of basis blades. -/
theorem induction_on {motive : ZeonAlgebra R ι → Prop} (z : ZeonAlgebra R ι)
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul_blade : ∀ (r : R) (I : Finset ι), motive (r • blade R I)) : motive z := by
  rcases z with ⟨f⟩
  refine Finsupp.induction_linear f zero (fun g₁ g₂ h₁ h₂ ↦ add ⟨g₁⟩ ⟨g₂⟩ h₁ h₂) fun I r ↦ ?_
  have hsingle : (⟨Finsupp.single I r⟩ : ZeonAlgebra R ι) = r • blade R I := by
    classical
    ext J
    change Finsupp.single I r J = r * Finsupp.single I (1 : R) J
    rw [Finsupp.single_apply, Finsupp.single_apply]
    by_cases hIJ : I = J <;> simp [hIJ]
  rw [hsingle]
  exact smul_blade r I

/-- Auxiliary disjoint-union product term on `Finset ι →₀ R`. -/
def bladeMulTerm (I : Finset ι) (r : R) (J : Finset ι) (s : R) : Finset ι →₀ R := by
  classical
  exact if h : Disjoint I J then Finsupp.single (I.disjUnion J h) (r * s) else 0

/-- Disjoint-union blade multiplication on `ZeonAlgebra R ι`, requiring no `[DecidableEq ι]`. -/
instance : Mul (ZeonAlgebra R ι) where
  mul z w := ⟨z.toFinsupp.sum fun I r ↦ w.toFinsupp.sum (bladeMulTerm I r)⟩

protected theorem zero_mul (z : ZeonAlgebra R ι) : (0 : ZeonAlgebra R ι) * z = 0 := by
  apply toFinsupp_injective
  change (0 : Finset ι →₀ R).sum (fun I r ↦ z.toFinsupp.sum (bladeMulTerm I r)) = 0
  exact Finsupp.sum_zero_index

protected theorem mul_zero (z : ZeonAlgebra R ι) : z * (0 : ZeonAlgebra R ι) = 0 := by
  apply toFinsupp_injective
  change z.toFinsupp.sum (fun I r ↦ (0 : Finset ι →₀ R).sum (bladeMulTerm I r)) = 0
  exact Finset.sum_eq_zero fun I _ ↦
    (Finsupp.sum_zero_index : (0 : Finset ι →₀ R).sum (bladeMulTerm I (z.toFinsupp I)) = 0)

protected theorem left_distrib (x y z : ZeonAlgebra R ι) : x * (y + z) = x * y + x * z := by
  apply toFinsupp_injective
  change (x.toFinsupp.sum fun I r ↦ (y.toFinsupp + z.toFinsupp).sum (bladeMulTerm I r)) =
    (x.toFinsupp.sum fun I r ↦ y.toFinsupp.sum (bladeMulTerm I r)) +
      (x.toFinsupp.sum fun I r ↦ z.toFinsupp.sum (bladeMulTerm I r))
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun I _ ↦ ?_
  refine Finsupp.sum_add_index' (fun J ↦ ?_) (fun J s₁ s₂ ↦ ?_)
  · dsimp only [bladeMulTerm]; split_ifs <;> simp
  · dsimp only [bladeMulTerm]; split_ifs with h
    · rw [mul_add, Finsupp.single_add]
    · simp

protected theorem right_distrib (x y z : ZeonAlgebra R ι) : (x + y) * z = x * z + y * z := by
  apply toFinsupp_injective
  change ((x.toFinsupp + y.toFinsupp).sum fun I r ↦ z.toFinsupp.sum (bladeMulTerm I r)) =
    (x.toFinsupp.sum fun I r ↦ z.toFinsupp.sum (bladeMulTerm I r)) +
      (y.toFinsupp.sum fun I r ↦ z.toFinsupp.sum (bladeMulTerm I r))
  refine Finsupp.sum_add_index' (fun I ↦ ?_) (fun I r₁ r₂ ↦ ?_)
  · refine Finset.sum_eq_zero fun J _ ↦ ?_
    dsimp only [bladeMulTerm]; split_ifs <;> simp
  · rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun J _ ↦ ?_
    dsimp only [bladeMulTerm]; split_ifs with h
    · rw [add_mul, Finsupp.single_add]
    · simp

protected theorem smul_mul_assoc (r : R) (x y : ZeonAlgebra R ι) : (r • x) * y = r • (x * y) := by
  apply toFinsupp_injective
  change ((r • x.toFinsupp).sum fun I a ↦ y.toFinsupp.sum (bladeMulTerm I a)) =
    r • (x.toFinsupp.sum fun I a ↦ y.toFinsupp.sum (bladeMulTerm I a))
  rw [Finsupp.sum_smul_index' (fun I ↦ ?_), Finsupp.smul_sum]
  · refine Finsupp.sum_congr fun I _ ↦ ?_
    rw [Finsupp.smul_sum]
    refine Finsupp.sum_congr fun J _ ↦ ?_
    dsimp only [bladeMulTerm]; split_ifs with h
    · rw [smul_eq_mul, mul_assoc, ← smul_eq_mul, Finsupp.smul_single]
    · simp
  · refine Finset.sum_eq_zero fun J _ ↦ ?_
    dsimp only [bladeMulTerm]; split_ifs <;> simp

protected theorem mul_smul_comm (r : R) (x y : ZeonAlgebra R ι) : x * (r • y) = r • (x * y) := by
  apply toFinsupp_injective
  change (x.toFinsupp.sum fun I a ↦ (r • y.toFinsupp).sum (bladeMulTerm I a)) =
    r • (x.toFinsupp.sum fun I a ↦ y.toFinsupp.sum (bladeMulTerm I a))
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun I _ ↦ ?_
  rw [Finsupp.sum_smul_index' (fun J ↦ ?_), Finsupp.smul_sum]
  · refine Finsupp.sum_congr fun J _ ↦ ?_
    dsimp only [bladeMulTerm]; split_ifs with h
    · rw [smul_eq_mul, mul_left_comm, ← smul_eq_mul, Finsupp.smul_single]
    · simp
  · dsimp only [bladeMulTerm]; split_ifs <;> simp

@[simp]
theorem blade_mul_blade [DecidableEq ι] (I J : Finset ι) :
    blade R I * blade R J = if Disjoint I J then blade R (I ∪ J) else 0 := by
  apply toFinsupp_injective
  change ((Finsupp.single I (1 : R)).sum fun A r ↦
    (Finsupp.single J (1 : R)).sum (bladeMulTerm A r)) =
    (if Disjoint I J then blade R (I ∪ J) else 0).toFinsupp
  rw [Finsupp.sum_single_index (by
      refine Finset.sum_eq_zero fun B _ ↦ ?_
      dsimp only [bladeMulTerm]; split_ifs <;> simp)]
  rw [Finsupp.sum_single_index (by dsimp only [bladeMulTerm]; split_ifs <;> simp)]
  dsimp only [bladeMulTerm]
  by_cases h : Disjoint I J
  · simp [h, blade, Finset.disjUnion_eq_union]
  · simp only [h, ↓reduceDIte, ↓reduceIte]; rfl

theorem blade_mul_blade_of_disjoint [DecidableEq ι] {I J : Finset ι} (h : Disjoint I J) :
    blade R I * blade R J = blade R (I ∪ J) := by
  simp [blade_mul_blade, h]

theorem blade_mul_blade_of_not_disjoint {I J : Finset ι} (h : ¬ Disjoint I J) :
    blade R I * blade R J = 0 := by
  classical
  simp [blade_mul_blade, h]

protected theorem mul_comm (x y : ZeonAlgebra R ι) : x * y = y * x := by
  classical
  induction x using induction_on with
  | zero => rw [ZeonAlgebra.zero_mul, ZeonAlgebra.mul_zero]
  | add x₁ x₂ ih₁ ih₂ => rw [ZeonAlgebra.right_distrib, ZeonAlgebra.left_distrib, ih₁, ih₂]
  | smul_blade r I =>
    induction y using induction_on with
    | zero => rw [ZeonAlgebra.mul_zero, ZeonAlgebra.zero_mul]
    | add y₁ y₂ ihy₁ ihy₂ =>
      rw [ZeonAlgebra.left_distrib, ZeonAlgebra.right_distrib, ihy₁, ihy₂]
    | smul_blade s J =>
      rw [ZeonAlgebra.smul_mul_assoc, ZeonAlgebra.mul_smul_comm,
        ZeonAlgebra.smul_mul_assoc, ZeonAlgebra.mul_smul_comm, smul_comm]
      congr 2
      by_cases h : Disjoint I J
      · simp [blade_mul_blade, h, h.symm, Finset.union_comm]
      · have h' : ¬ Disjoint J I := fun hJI ↦ h hJI.symm
        simp [blade_mul_blade, h, h']

protected theorem one_mul (z : ZeonAlgebra R ι) : (1 : ZeonAlgebra R ι) * z = z := by
  classical
  induction z using induction_on with
  | zero => exact ZeonAlgebra.mul_zero 1
  | add z₁ z₂ ih₁ ih₂ => rw [ZeonAlgebra.left_distrib, ih₁, ih₂]
  | smul_blade r I =>
    rw [ZeonAlgebra.mul_smul_comm, ← blade_empty, blade_mul_blade]
    simp

protected theorem mul_assoc (x y z : ZeonAlgebra R ι) : (x * y) * z = x * (y * z) := by
  classical
  induction x using induction_on with
  | zero => simp [ZeonAlgebra.zero_mul]
  | add x₁ x₂ ih₁ ih₂ => simp [ZeonAlgebra.right_distrib, ih₁, ih₂]
  | smul_blade r I =>
    induction y using induction_on with
    | zero => simp [ZeonAlgebra.zero_mul, ZeonAlgebra.mul_zero]
    | add y₁ y₂ ihy₁ ihy₂ =>
      rw [ZeonAlgebra.left_distrib, ZeonAlgebra.right_distrib, ZeonAlgebra.right_distrib,
        ZeonAlgebra.left_distrib, ihy₁, ihy₂]
    | smul_blade s J =>
      induction z using induction_on with
      | zero => simp [ZeonAlgebra.mul_zero]
      | add z₁ z₂ ihz₁ ihz₂ =>
        rw [ZeonAlgebra.left_distrib, ZeonAlgebra.left_distrib, ZeonAlgebra.left_distrib,
          ihz₁, ihz₂]
      | smul_blade t K =>
        simp only [ZeonAlgebra.smul_mul_assoc, ZeonAlgebra.mul_smul_comm]
        congr 3
        by_cases h : Disjoint I J ∧ Disjoint I K ∧ Disjoint J K
        · rcases h with ⟨hIJ, hIK, hJK⟩
          rw [blade_mul_blade_of_disjoint hIJ,
            blade_mul_blade_of_disjoint (Finset.disjoint_union_left.mpr ⟨hIK, hJK⟩),
            blade_mul_blade_of_disjoint hJK,
            blade_mul_blade_of_disjoint (Finset.disjoint_union_right.mpr ⟨hIJ, hIK⟩),
            Finset.union_assoc]
        · have hL : (blade R I * blade R J) * blade R K = 0 := by
            by_cases hIJ : Disjoint I J
            · rw [blade_mul_blade_of_disjoint hIJ, blade_mul_blade_of_not_disjoint]
              rw [Finset.disjoint_union_left]; tauto
            · rw [blade_mul_blade_of_not_disjoint hIJ, ZeonAlgebra.zero_mul]
          have hR : blade R I * (blade R J * blade R K) = 0 := by
            by_cases hJK : Disjoint J K
            · rw [blade_mul_blade_of_disjoint hJK, blade_mul_blade_of_not_disjoint]
              rw [Finset.disjoint_union_right]; tauto
            · rw [blade_mul_blade_of_not_disjoint hJK, ZeonAlgebra.mul_zero]
          rw [hL, hR]

/-- Commutative semiring structure on `ZeonAlgebra R ι`, without `[DecidableEq ι]`. -/
instance : CommSemiring (ZeonAlgebra R ι) where
  left_distrib := ZeonAlgebra.left_distrib
  right_distrib := ZeonAlgebra.right_distrib
  zero_mul := ZeonAlgebra.zero_mul
  mul_zero := ZeonAlgebra.mul_zero
  mul_assoc := ZeonAlgebra.mul_assoc
  one_mul := ZeonAlgebra.one_mul
  mul_one x := (ZeonAlgebra.mul_comm x 1).trans (ZeonAlgebra.one_mul x)
  mul_comm := ZeonAlgebra.mul_comm

/-- Commutative `R`-algebra structure on `ZeonAlgebra R ι`, without `[DecidableEq ι]`. -/
instance : Algebra R (ZeonAlgebra R ι) :=
  Algebra.ofModule ZeonAlgebra.smul_mul_assoc ZeonAlgebra.mul_smul_comm

theorem algebraMap_eq_smul_one (r : R) :
    algebraMap R (ZeonAlgebra R ι) r = r • (1 : ZeonAlgebra R ι) := rfl

@[simp]
theorem coeff_algebraMap_empty (r : R) :
    (algebraMap R (ZeonAlgebra R ι) r).coeff ∅ = r := by
  rw [algebraMap_eq_smul_one, coeff_smul, coeff_one_empty, mul_one]

@[simp]
theorem coeff_algebraMap [DecidableEq ι] (r : R) (I : Finset ι) :
    (algebraMap R (ZeonAlgebra R ι) r).coeff I = if I = ∅ then r else 0 := by
  rw [algebraMap_eq_smul_one, coeff_smul, coeff_one]
  by_cases h : I = ∅ <;> simp [h]

/-- Subset-convolution formula for blade coordinates of a product in `ZeonAlgebra R ι`. -/
theorem coeff_mul [DecidableEq ι] (z w : ZeonAlgebra R ι) (K : Finset ι) :
    (z * w).coeff K = ∑ I ∈ K.powerset, z.coeff I * w.coeff (K \ I) := by
  induction z using induction_on with
  | zero => simp
  | add z₁ z₂ ih₁ ih₂ =>
    rw [add_mul, coeff_add, ih₁, ih₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [coeff_add, add_mul]
  | smul_blade r I₀ =>
    induction w using induction_on with
    | zero => simp
    | add w₁ w₂ ihw₁ ihw₂ =>
      rw [mul_add, coeff_add, ihw₁, ihw₂, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [coeff_add, mul_add]
    | smul_blade s J₀ =>
      simp only [smul_mul_assoc, mul_smul_comm, coeff_smul]
      have hbody : (blade R I₀ * blade R J₀).coeff K =
          ∑ I ∈ K.powerset, (blade R I₀).coeff I * (blade R J₀).coeff (K \ I) := by
        by_cases h : Disjoint I₀ J₀ ∧ I₀ ∪ J₀ = K
        · rcases h with ⟨hdisj, rfl⟩
          rw [blade_mul_blade_of_disjoint hdisj, coeff_blade_self]
          have hmem : I₀ ∈ (I₀ ∪ J₀).powerset := Finset.mem_powerset.mpr Finset.subset_union_left
          rw [Finset.sum_eq_single I₀]
          · simp [Finset.union_sdiff_cancel_left hdisj]
          · intro I _ hne; simp [hne.symm]
          · intro hnot; exact (hnot hmem).elim
        · have hL : (blade R I₀ * blade R J₀).coeff K = 0 := by
            by_cases hdisj : Disjoint I₀ J₀
            · have hne : I₀ ∪ J₀ ≠ K := fun heq ↦ h ⟨hdisj, heq⟩
              simp [blade_mul_blade_of_disjoint hdisj, hne]
            · simp [blade_mul_blade_of_not_disjoint hdisj]
          rw [hL]
          symm
          refine Finset.sum_eq_zero fun I hI ↦ ?_
          rw [Finset.mem_powerset] at hI
          by_cases hII₀ : I₀ = I
          · subst hII₀
            have hJ : J₀ ≠ K \ I₀ := fun hJeq ↦
              h ⟨hJeq ▸ Finset.disjoint_sdiff, hJeq ▸ Finset.union_sdiff_of_subset hI⟩
            simp [hJ]
          · simp [hII₀]
      rw [hbody, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      ring

@[simp]
theorem gen_mul_self (i : ι) : gen R i * gen R i = 0 := by
  classical
  rw [← blade_singleton, blade_mul_blade_of_not_disjoint]
  simp

@[simp]
theorem gen_sq (i : ι) : gen R i ^ 2 = 0 := by
  rw [sq, gen_mul_self]

/-- Any generator raised to an exponent $k \ge 2$ vanishes in `ZeonAlgebra R ι`. -/
theorem gen_pow_eq_zero_of_two_le (i : ι) {k : ℕ} (hk : 2 ≤ k) : gen R i ^ k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, gen_sq, zero_mul]

/-- The product of generators over a finite subset `I` equals the basis blade `blade R I`. -/
theorem prod_gen (I : Finset ι) : ∏ i ∈ I, gen R i = blade R I := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdisj : Disjoint ({a} : Finset ι) s := Finset.disjoint_singleton_left.mpr ha
    rw [Finset.prod_insert ha, ih, ← blade_singleton, blade_mul_blade_of_disjoint hdisj,
      Finset.singleton_union]

/-- Two `R`-algebra homomorphisms out of `ZeonAlgebra R ι` into a commutative `R`-algebra `A`
agree if they agree on generators. -/
theorem algHom_ext {A : Type*} [CommSemiring A] [Algebra R A]
    {φ ψ : ZeonAlgebra R ι →ₐ[R] A} (h : ∀ i : ι, φ (gen R i) = ψ (gen R i)) : φ = ψ := by
  suffices hlin : φ.toLinearMap = ψ.toLinearMap by
    ext z
    exact DFunLike.congr_fun hlin z
  refine (bladeBasis R ι).ext fun I ↦ ?_
  simp only [bladeBasis_apply, AlgHom.toLinearMap_apply, ← prod_gen]
  rw [map_prod, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ h i

protected theorem lift_map_mul {A : Type*} [CommSemiring A] [Algebra R A]
    (f : {f : ι → A // ∀ i, f i ^ 2 = 0}) (x y : ZeonAlgebra R ι) :
    ((bladeBasis R ι).constr R fun I ↦ ∏ i ∈ I, f.1 i) (x * y) =
      ((bladeBasis R ι).constr R fun I ↦ ∏ i ∈ I, f.1 i) x *
        ((bladeBasis R ι).constr R fun I ↦ ∏ i ∈ I, f.1 i) y := by
  classical
  let F := (bladeBasis R ι).constr R fun I ↦ ∏ i ∈ I, f.1 i
  change F (x * y) = F x * F y
  induction x using induction_on with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => rw [add_mul, map_add, map_add, add_mul, ih₁, ih₂]
  | smul_blade r I =>
    induction y using induction_on with
    | zero => simp
    | add y₁ y₂ ihy₁ ihy₂ => rw [mul_add, map_add, map_add, mul_add, ihy₁, ihy₂]
    | smul_blade s J =>
      rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, map_smul, map_smul,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      congr 2
      have hF : ∀ K : Finset ι, F (blade R K) = ∏ i ∈ K, f.1 i := fun K ↦ by
        simp [F, ← bladeBasis_apply]
      by_cases hdisj : Disjoint I J
      · rw [blade_mul_blade_of_disjoint hdisj, hF, hF, hF, Finset.prod_union hdisj]
      · rw [blade_mul_blade_of_not_disjoint hdisj, map_zero, hF, hF]
        obtain ⟨i₀, hi₀I, hi₀J⟩ := Finset.not_disjoint_iff.mp hdisj
        rw [← Finset.mul_prod_erase I f.1 hi₀I, ← Finset.mul_prod_erase J f.1 hi₀J]
        symm
        calc
          (f.1 i₀ * ∏ u ∈ I.erase i₀, f.1 u) * (f.1 i₀ * ∏ v ∈ J.erase i₀, f.1 v)
              = f.1 i₀ ^ 2 * ((∏ u ∈ I.erase i₀, f.1 u) * ∏ v ∈ J.erase i₀, f.1 v) := by ring
          _ = 0 := by rw [f.2 i₀, zero_mul]

/-- Universal property of `ZeonAlgebra R ι`: `R`-algebra homomorphisms into a commutative
`R`-algebra `A` correspond bijectively to square-zero families `ι → A`. -/
def lift (R' : Type*) {ι' A : Type*} [CommSemiring R'] [CommSemiring A] [Algebra R' A] :
    {f : ι' → A // ∀ i, f i ^ 2 = 0} ≃ (ZeonAlgebra R' ι' →ₐ[R'] A) where
  toFun f :=
    AlgHom.ofLinearMap
      ((bladeBasis R' ι').constr R' fun I ↦ ∏ i ∈ I, f.1 i)
      (by rw [← blade_empty, ← bladeBasis_apply, Module.Basis.constr_basis, Finset.prod_empty])
      (ZeonAlgebra.lift_map_mul f)
  invFun φ := ⟨fun i ↦ φ (gen R' i), fun i ↦ by rw [← map_pow, gen_sq, map_zero]⟩
  left_inv f := by
    ext i
    simp [← blade_singleton, ← bladeBasis_apply]
  right_inv φ := by
    refine algHom_ext fun i ↦ ?_
    simp [← blade_singleton, ← bladeBasis_apply]

@[simp]
theorem lift_blade {A : Type*} [CommSemiring A] [Algebra R A]
    (f : {f : ι → A // ∀ i, f i ^ 2 = 0}) (I : Finset ι) :
    lift R f (blade R I) = ∏ i ∈ I, f.1 i := by
  simp [lift, ← bladeBasis_apply]

@[simp]
theorem lift_gen {A : Type*} [CommSemiring A] [Algebra R A]
    (f : {f : ι → A // ∀ i, f i ^ 2 = 0}) (i : ι) :
    lift R f (gen R i) = f.1 i := by
  rw [← blade_singleton, lift_blade, Finset.prod_singleton]

@[simp]
theorem lift_symm_apply {A : Type*} [CommSemiring A] [Algebra R A]
    (φ : ZeonAlgebra R ι →ₐ[R] A) (i : ι) :
    ((lift R).symm φ).1 i = φ (gen R i) := by rfl

/-- Functorial `R`-algebra homomorphism induced by an embedding `e : ι ↪ κ` of index sets. -/
def mapEmbed (R' : Type*) [CommSemiring R'] {ι' κ : Type*} (e : ι' ↪ κ) :
    ZeonAlgebra R' ι' →ₐ[R'] ZeonAlgebra R' κ :=
  lift R' ⟨fun i ↦ gen R' (e i), fun i ↦ gen_sq (e i)⟩

@[simp]
theorem mapEmbed_gen {κ : Type*} (e : ι ↪ κ) (i : ι) :
    mapEmbed R e (gen R i) = gen R (e i) :=
  lift_gen (R := R) _ i

@[simp]
theorem mapEmbed_blade {κ : Type*} (e : ι ↪ κ) (I : Finset ι) :
    mapEmbed R e (blade R I) = blade R (I.map e) := by
  rw [mapEmbed, lift_blade, ← prod_gen, Finset.prod_map]

/-- An injective map of index sets `e : ι ↪ κ` induces an injective `R`-algebra homomorphism
`ZeonAlgebra R ι →ₐ[R] ZeonAlgebra R κ`. -/
theorem mapEmbed_injective {κ : Type*} (e : ι ↪ κ) : Function.Injective (mapEmbed R e) := by
  classical
  have hcoeff : ∀ (z : ZeonAlgebra R ι) (I : Finset ι),
      (mapEmbed R e z).coeff (I.map e) = z.coeff I := by
    intro z I
    conv_lhs => rw [← sum_support_coeff_smul_blade z]
    rw [map_sum, coeff_sum]
    by_cases hI : I ∈ z.support
    · rw [Finset.sum_eq_single I]
      · simp [mapEmbed_blade]
      · intro J _ hJI
        have hmap : J.map e ≠ I.map e := fun hEq ↦ hJI (Finset.map_injective e hEq)
        simp [mapEmbed_blade, hmap]
      · intro hnot; exact (hnot hI).elim
    · have hzI : z.coeff I = 0 := by simpa using hI
      rw [hzI]
      refine Finset.sum_eq_zero fun J hJ ↦ ?_
      have hJI : J ≠ I := fun hEq ↦ hI (hEq ▸ hJ)
      have hmap : J.map e ≠ I.map e := fun hEq ↦ hJI (Finset.map_injective e hEq)
      simp [mapEmbed_blade, hmap]
  intro z w hzw
  ext I
  rw [← hcoeff z I, ← hcoeff w I, hzw]

/-- Homogeneous grade-$k$ projection $\langle z \rangle_k$ on `ZeonAlgebra R ι`. -/
def gradeProj (R' : Type*) [CommSemiring R'] {ι' : Type*} (k : ℕ) :
    ZeonAlgebra R' ι' →ₗ[R'] ZeonAlgebra R' ι' :=
  (bladeBasis R' ι').constr R' fun I ↦ if #I = k then blade R' I else 0

@[simp]
theorem gradeProj_blade (k : ℕ) (I : Finset ι) :
    gradeProj R k (blade R I) = if #I = k then blade R I else 0 := by
  simp [gradeProj, ← bladeBasis_apply]

@[simp]
theorem coeff_gradeProj (k : ℕ) (z : ZeonAlgebra R ι) (I : Finset ι) :
    (gradeProj R k z).coeff I = if #I = k then z.coeff I else 0 := by
  classical
  conv_lhs => rw [← sum_support_coeff_smul_blade z]
  rw [map_sum, coeff_sum]
  by_cases hI : I ∈ z.support
  · rw [Finset.sum_eq_single I]
    · by_cases hk : #I = k <;> simp [gradeProj_blade, hk]
    · intro J _ hJI
      by_cases hk : #J = k <;> simp [gradeProj_blade, hk, hJI]
    · intro hnot; exact (hnot hI).elim
  · have hzI : z.coeff I = 0 := by simpa using hI
    rw [hzI, ite_self]
    refine Finset.sum_eq_zero fun J hJ ↦ ?_
    have hJI : J ≠ I := fun hEq ↦ hI (hEq ▸ hJ)
    by_cases hk : #J = k <;> simp [gradeProj_blade, hk, hJI]

@[simp]
theorem gradeProj_idem (k : ℕ) (z : ZeonAlgebra R ι) :
    gradeProj R k (gradeProj R k z) = gradeProj R k z := by
  ext I
  by_cases hk : #I = k <;> simp [hk]

theorem gradeProj_of_ne {k l : ℕ} (hkl : k ≠ l) (z : ZeonAlgebra R ι) :
    gradeProj R k (gradeProj R l z) = 0 := by
  ext I
  by_cases hk : #I = k <;> simp [hk, hkl]

/-- Product of homogeneous projections of grades `p` and `q` lies in grade `p + q`. -/
theorem gradeProj_mul_gradeProj (p q : ℕ) (z w : ZeonAlgebra R ι) :
    gradeProj R p z * gradeProj R q w =
      gradeProj R (p + q) (gradeProj R p z * gradeProj R q w) := by
  classical
  ext K
  rw [coeff_gradeProj]
  by_cases hK : #K = p + q
  · simp [hK]
  · simp only [hK, ↓reduceIte, coeff_mul]
    refine Finset.sum_eq_zero fun I hI ↦ ?_
    rw [Finset.mem_powerset] at hI
    rw [coeff_gradeProj, coeff_gradeProj]
    by_cases hp : #I = p
    · have hq : #(K \ I) ≠ q := by
        intro hqeq
        have hadd := Finset.card_sdiff_add_card_eq_card hI
        omega
      simp [hp, hq]
    · simp [hp]

/-- The scalar (grade-$0$) part $\mathfrak{R} : \mathcal{Z}_\iota(R) \to R$, sending $z \mapsto
z_\varnothing$. -/
def scalarPart (R' : Type*) [CommSemiring R'] {ι' : Type*} :
    ZeonAlgebra R' ι' →ₐ[R'] R' where
  toFun z := z.coeff ∅
  map_one' := coeff_one_empty
  map_mul' z w := by
    classical
    simp [coeff_mul]
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' := coeff_algebraMap_empty

theorem scalarPart_def (z : ZeonAlgebra R ι) : scalarPart R z = z.coeff ∅ := by rfl

theorem scalarPart_blade [DecidableEq ι] (I : Finset ι) :
    scalarPart R (blade R I) = if I = ∅ then 1 else 0 := by
  rw [scalarPart_def, coeff_blade]

@[simp]
theorem scalarPart_gen (i : ι) : scalarPart R (gen R i) = 0 := by
  classical
  simp [scalarPart_def]

/-- The scalar sum $\langle\!\langle z \rangle\!\rangle = \sum_{I \in \mathrm{supp}(z)} z_I$,
packaged as an `R`-linear functional. -/
def scalarSum (R' : Type*) [CommSemiring R'] {ι' : Type*} :
    ZeonAlgebra R' ι' →ₗ[R'] R' :=
  (bladeBasis R' ι').constr R' fun _ ↦ 1

theorem scalarSum_def (z : ZeonAlgebra R ι) :
    scalarSum R z = ∑ I ∈ z.support, z.coeff I := by
  conv_lhs => rw [← sum_support_coeff_smul_blade z]
  rw [map_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  simp [scalarSum, ← bladeBasis_apply]

@[simp]
theorem scalarSum_blade (I : Finset ι) : scalarSum R (blade R I) = 1 := by
  simp [scalarSum, ← bladeBasis_apply]

@[simp]
theorem scalarSum_gen (i : ι) : scalarSum R (gen R i) = 1 := by
  rw [← blade_singleton, scalarSum_blade]

@[simp]
theorem scalarSum_one : scalarSum R (1 : ZeonAlgebra R ι) = 1 := by
  rw [← blade_empty, scalarSum_blade]

@[simp]
theorem scalarSum_algebraMap (r : R) :
    scalarSum R (algebraMap R (ZeonAlgebra R ι) r) = r := by
  rw [algebraMap_eq_smul_one, map_smul, scalarSum_one, smul_eq_mul, mul_one]

private theorem exists_one_le_pow_eq_zero_iff (z : ZeonAlgebra R ι) :
    (∃ k : ℕ, 1 ≤ k ∧ z ^ k = 0) ↔ IsNilpotent z := by
  constructor
  · rintro ⟨k, _, hk⟩; exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · refine ⟨1, le_rfl, ?_⟩
      rw [pow_zero] at hk
      rw [pow_one, ← mul_one z, hk, mul_zero]
    · exact ⟨k, hpos, hk⟩

/-- The nilpotency index $\kappa(z)$ of $z \in \mathcal{Z}_\iota(R)$: the smallest integer
$k \ge 1$ with $z^k = 0$ when `IsNilpotent z`, and `0` otherwise. -/
def nilpotencyIndex (z : ZeonAlgebra R ι) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, 1 ≤ k ∧ z ^ k = 0 then Nat.find h else 0

@[simp]
theorem nilpotencyIndex_zero : (0 : ZeonAlgebra R ι).nilpotencyIndex = 1 := by
  classical
  have h : ∃ k : ℕ, 1 ≤ k ∧ (0 : ZeonAlgebra R ι) ^ k = 0 := ⟨1, le_rfl, pow_one 0⟩
  simp only [nilpotencyIndex, h, ↓reduceDIte]
  exact (Nat.find_eq_iff h).mpr ⟨⟨le_rfl, pow_one 0⟩, fun _ hm ⟨hm1, _⟩ ↦ Nat.not_le_of_lt hm hm1⟩

theorem nilpotencyIndex_of_not_isNilpotent {z : ZeonAlgebra R ι} (hz : ¬ IsNilpotent z) :
    z.nilpotencyIndex = 0 := by
  classical
  have h : ¬ ∃ k : ℕ, 1 ≤ k ∧ z ^ k = 0 := fun hex ↦
    hz ((exists_one_le_pow_eq_zero_iff z).mp hex)
  simp [nilpotencyIndex, h]

/-- Every nilpotent zeon element has nilpotency index at least `1`. -/
theorem one_le_nilpotencyIndex {z : ZeonAlgebra R ι} (hz : IsNilpotent z) :
    1 ≤ z.nilpotencyIndex := by
  classical
  have h := (exists_one_le_pow_eq_zero_iff z).mpr hz
  simp only [nilpotencyIndex, h, ↓reduceDIte]
  exact (Nat.find_spec h).1

/-- Raising a nilpotent zeon element to its nilpotency index gives `0`. -/
theorem pow_nilpotencyIndex {z : ZeonAlgebra R ι} (hz : IsNilpotent z) :
    z ^ z.nilpotencyIndex = 0 := by
  classical
  have h := (exists_one_le_pow_eq_zero_iff z).mpr hz
  simp only [nilpotencyIndex, h, ↓reduceDIte]
  exact (Nat.find_spec h).2

/-- Positive powers strictly below `z.nilpotencyIndex` are nonzero. -/
theorem pow_ne_zero_of_lt_nilpotencyIndex {z : ZeonAlgebra R ι} {m : ℕ}
    (hm1 : 1 ≤ m) (hmlt : m < z.nilpotencyIndex) : z ^ m ≠ 0 := by
  classical
  by_cases h : ∃ k : ℕ, 1 ≤ k ∧ z ^ k = 0
  · simp only [nilpotencyIndex, h, ↓reduceDIte] at hmlt
    exact fun hzm ↦ Nat.find_min h hmlt ⟨hm1, hzm⟩
  · simp only [nilpotencyIndex, h, ↓reduceDIte] at hmlt
    omega

/-- Characterization of `z.nilpotencyIndex = k` for positive `k`. -/
theorem nilpotencyIndex_eq_iff {z : ZeonAlgebra R ι} {k : ℕ} (hk : 1 ≤ k) :
    z.nilpotencyIndex = k ↔ z ^ k = 0 ∧ ∀ m : ℕ, 1 ≤ m → m < k → z ^ m ≠ 0 := by
  classical
  constructor
  · intro heq
    have hpos : 0 < z.nilpotencyIndex := by omega
    have hz : IsNilpotent z := by
      by_contra hnot
      rw [nilpotencyIndex_of_not_isNilpotent hnot] at hpos
      omega
    exact ⟨heq ▸ pow_nilpotencyIndex hz,
      fun m hm1 hmk ↦ pow_ne_zero_of_lt_nilpotencyIndex hm1 (heq ▸ hmk)⟩
  · rintro ⟨hzk, hmin⟩
    have h : ∃ n : ℕ, 1 ≤ n ∧ z ^ n = 0 := ⟨k, hk, hzk⟩
    simp only [nilpotencyIndex, h, ↓reduceDIte]
    exact (Nat.find_eq_iff h).mpr ⟨⟨hk, hzk⟩, fun m hmk ⟨hm1, hzm⟩ ↦ hmin m hm1 hmk hzm⟩

/-- Characterization of `z.nilpotencyIndex - 1 = m` for a nilpotent zeon element `z`. -/
theorem nilpotencyIndex_sub_one_eq_iff {z : ZeonAlgebra R ι} {m : ℕ} (hz : IsNilpotent z) :
    z.nilpotencyIndex - 1 = m ↔ z ^ (m + 1) = 0 ∧ (1 ≤ m → z ^ m ≠ 0) := by
  have h1 : 1 ≤ z.nilpotencyIndex := one_le_nilpotencyIndex hz
  have hsub : z.nilpotencyIndex - 1 = m ↔ z.nilpotencyIndex = m + 1 := by omega
  rw [hsub, nilpotencyIndex_eq_iff (by omega)]
  constructor
  · rintro ⟨h0, hlt⟩
    exact ⟨h0, fun hm1 ↦ hlt m hm1 (Nat.lt_succ_self m)⟩
  · rintro ⟨h0, hm⟩
    refine ⟨h0, fun j hj1 hjm ↦ ?_⟩
    have hjle : j ≤ m := Nat.lt_succ_iff.mp hjm
    have hm1 : 1 ≤ m := le_trans hj1 hjle
    intro hzj
    apply hm hm1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjle
    rw [pow_add, hzj, zero_mul]

/-- Power law for sums of zeon generators over a finite subset `S`:
$\bigl(\sum_{i \in S} \zeta_i\bigr)^k = k! \sum_{I \in \mathcal{P}_k(S)} \zeta_I$. -/
theorem sum_gen_pow (S : Finset ι) (k : ℕ) :
    (∑ i ∈ S, gen R i) ^ k = k.factorial • ∑ I ∈ S.powersetCard k, blade R I := by
  classical
  induction k with
  | zero =>
    simp [Finset.powersetCard_zero]
  | succ k ih =>
    rw [pow_succ, ih, smul_mul_assoc]
    have hstep :
        (∑ I ∈ S.powersetCard k, blade R I) * (∑ j ∈ S, gen R j) =
          (k + 1) • ∑ J ∈ S.powersetCard (k + 1), blade R J := by
      ext K
      rw [Finset.sum_mul, coeff_sum, coeff_nsmul, coeff_sum]
      simp_rw [Finset.mul_sum, coeff_sum, ← blade_singleton, blade_mul_blade]
      rw [Finset.sum_comm]
      by_cases hK : K ∈ S.powersetCard (k + 1)
      · rw [Finset.mem_powersetCard] at hK
        rcases hK with ⟨hKS, hcardK⟩
        have hRHS : (∑ x ∈ S.powersetCard (k + 1), (blade R x).coeff K) = 1 := by
          rw [Finset.sum_eq_single K]
          · exact coeff_blade_self K
          · intro J _ hJK; simp [hJK]
          · intro hnot; exact (hnot (Finset.mem_powersetCard.mpr ⟨hKS, hcardK⟩)).elim
        rw [hRHS, nsmul_eq_mul, mul_one]
        have hLHS :
            (∑ j ∈ S, ∑ I ∈ S.powersetCard k,
              (if Disjoint I {j} then blade R (I ∪ {j}) else 0).coeff K) =
              ∑ j ∈ S, if j ∈ K then (1 : R) else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hjK : j ∈ K
          · simp only [hjK, ↓reduceIte]
            rw [Finset.sum_eq_single (K.erase j)]
            · have hdisj : Disjoint (K.erase j) {j} :=
                Finset.disjoint_singleton_right.mpr (Finset.notMem_erase j K)
              have hunion : K.erase j ∪ {j} = K := by
                rw [Finset.union_comm, Finset.singleton_union, Finset.insert_erase hjK]
              simp [hdisj, hunion]
            · intro I _ hIerase
              by_cases hdisj : Disjoint I {j}
              · have hne : insert j I ≠ K := by
                  intro hEq
                  apply hIerase
                  rw [← hEq, Finset.erase_insert (Finset.disjoint_singleton_right.mp hdisj)]
                simp [hdisj, hne]
              · simp [hdisj]
            · intro hnot
              exfalso
              apply hnot
              rw [Finset.mem_powersetCard]
              refine ⟨le_trans (Finset.erase_subset j K) hKS, ?_⟩
              rw [Finset.card_erase_of_mem hjK, hcardK, Nat.add_sub_cancel]
          · simp only [hjK, ↓reduceIte]
            refine Finset.sum_eq_zero fun I _ ↦ ?_
            by_cases hdisj : Disjoint I {j}
            · have hne : insert j I ≠ K := fun hEq ↦
                hjK (hEq ▸ Finset.mem_insert_self j I)
              simp [hdisj, hne]
            · simp [hdisj]
        rw [hLHS, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr hKS, Finset.sum_const, hcardK, nsmul_eq_mul, mul_one]
      · have hRHS : (∑ x ∈ S.powersetCard (k + 1), (blade R x).coeff K) = 0 := by
          refine Finset.sum_eq_zero fun J hJ ↦ ?_
          have hJK : J ≠ K := fun hEq ↦ hK (hEq ▸ hJ)
          simp [hJK]
        rw [hRHS, smul_zero]
        refine Finset.sum_eq_zero fun j hjS ↦ Finset.sum_eq_zero fun I hI ↦ ?_
        rw [Finset.mem_powersetCard] at hI
        rcases hI with ⟨hIS, hcardI⟩
        by_cases hdisj : Disjoint I {j}
        · have hne : insert j I ≠ K := by
            intro hEq
            apply hK
            rw [← hEq, Finset.mem_powersetCard]
            refine ⟨Finset.insert_subset hjS hIS, ?_⟩
            rw [Finset.card_insert_of_notMem (Finset.disjoint_singleton_right.mp hdisj), hcardI]
          simp [hdisj, hne]
        · simp [hdisj]
    rw [hstep, smul_smul, mul_comm, ← Nat.factorial_succ]

/-- Top nonvanishing power of a generator sum over `S`. -/
theorem sum_gen_pow_card (S : Finset ι) :
    (∑ i ∈ S, gen R i) ^ #S = (#S).factorial • blade R S := by
  rw [sum_gen_pow, Finset.powersetCard_self, Finset.sum_singleton]

/-- Vanishing of the `(#S + 1)`-st power of a generator sum over `S`. -/
theorem sum_gen_pow_card_succ (S : Finset ι) :
    (∑ i ∈ S, gen R i) ^ (#S + 1) = 0 := by
  rw [sum_gen_pow, Finset.powersetCard_eq_empty.mpr (Nat.lt_succ_self #S), Finset.sum_empty,
    smul_zero]

/-- Over a commutative semiring of characteristic zero, $\sum_{i \in S} \zeta_i$ has nilpotency
index `#S + 1`. -/
theorem nilpotencyIndex_sum_gen [CharZero R] (S : Finset ι) :
    (∑ i ∈ S, gen R i).nilpotencyIndex = #S + 1 := by
  have hz : IsNilpotent (∑ i ∈ S, gen R i) := ⟨#S + 1, sum_gen_pow_card_succ S⟩
  have hsub : (∑ i ∈ S, gen R i).nilpotencyIndex - 1 = #S := by
    rw [nilpotencyIndex_sub_one_eq_iff hz]
    refine ⟨sum_gen_pow_card_succ S, fun _ hzero ↦ ?_⟩
    have hc := congrArg (fun x ↦ x.coeff S) hzero
    rw [sum_gen_pow_card, coeff_nsmul, coeff_blade_self, coeff_zero, nsmul_eq_mul, mul_one,
      Nat.cast_eq_zero] at hc
    exact Nat.factorial_ne_zero #S hc
  have h1 := one_le_nilpotencyIndex hz
  omega

end CommSemiring

section CommRing

variable {R ι : Type*} [CommRing R]

/-- Negation on `ZeonAlgebra R ι`. -/
instance : Neg (ZeonAlgebra R ι) := ⟨fun z ↦ ⟨-z.toFinsupp⟩⟩

/-- Subtraction on `ZeonAlgebra R ι`. -/
instance : Sub (ZeonAlgebra R ι) := ⟨fun z w ↦ ⟨z.toFinsupp - w.toFinsupp⟩⟩

/-- Integer scalar multiplication on `ZeonAlgebra R ι`. -/
instance : SMul ℤ (ZeonAlgebra R ι) := ⟨fun n z ↦ ⟨n • z.toFinsupp⟩⟩

/-- Additive commutative group structure on `ZeonAlgebra R ι`. -/
instance : AddCommGroup (ZeonAlgebra R ι) :=
  toFinsupp_injective.addCommGroup toFinsupp rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Commutative ring structure on `ZeonAlgebra R ι`, without `[DecidableEq ι]`. -/
instance : CommRing (ZeonAlgebra R ι) where
  intCast n := algebraMap R (ZeonAlgebra R ι) n
  intCast_ofNat n := by
    rw [Int.cast_natCast, algebraMap_eq_smul_one, Nat.cast_smul_eq_nsmul, nsmul_one]
  intCast_negSucc n := by
    simp [algebraMap_eq_smul_one, add_smul, Nat.cast_smul_eq_nsmul]

@[simp, grind =]
theorem coeff_neg (z : ZeonAlgebra R ι) (I : Finset ι) : (-z).coeff I = -z.coeff I := by rfl

@[simp, grind =]
theorem coeff_sub (z w : ZeonAlgebra R ι) (I : Finset ι) :
    (z - w).coeff I = z.coeff I - w.coeff I := by rfl

theorem coeff_zsmul (n : ℤ) (z : ZeonAlgebra R ι) (I : Finset ι) :
    (n • z).coeff I = n • z.coeff I := by rfl

/-- Polynomial quotient presentation $R[X_i \mid i \in \iota] / \langle X_i^2 \rangle \simeq_R
\mathcal{Z}_\iota(R)$. -/
def mvPolynomialQuotientAlgEquiv (R' : Type*) (ι' : Type*) [CommRing R'] :
    (MvPolynomial ι' R' ⧸
      Ideal.span (Set.range fun i : ι' ↦ (MvPolynomial.X i : MvPolynomial ι' R') ^ 2)) ≃ₐ[R']
      ZeonAlgebra R' ι' := by
  let J : Ideal (MvPolynomial ι' R') :=
    Ideal.span (Set.range fun i : ι' ↦ (MvPolynomial.X i : MvPolynomial ι' R') ^ 2)
  let hJ : ∀ p ∈ J, (MvPolynomial.aeval (gen R')) p = 0 := fun p hp ↦ by
    have hle : J ≤ RingHom.ker (MvPolynomial.aeval (R := R') (gen R')).toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      simp
    exact hle hp
  let toZeon : (MvPolynomial ι' R' ⧸ J) →ₐ[R'] ZeonAlgebra R' ι' :=
    Ideal.Quotient.liftₐ J (MvPolynomial.aeval (gen R')) hJ
  let fromZeon : ZeonAlgebra R' ι' →ₐ[R'] (MvPolynomial ι' R' ⧸ J) :=
    lift R' ⟨fun i ↦ Ideal.Quotient.mkₐ R' J (MvPolynomial.X i), fun i ↦ by
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)⟩
  refine AlgEquiv.ofAlgHom toZeon fromZeon ?_ ?_
  · refine algHom_ext fun i ↦ ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply, fromZeon, lift_gen]
    have hmk := DFunLike.congr_fun
      (Ideal.Quotient.liftₐ_comp J (MvPolynomial.aeval (gen R')) hJ) (MvPolynomial.X i)
    simpa [toZeon] using hmk
  · refine Ideal.Quotient.algHom_ext R' (MvPolynomial.algHom_ext fun i ↦ ?_)
    have hmk := DFunLike.congr_fun
      (Ideal.Quotient.liftₐ_comp J (MvPolynomial.aeval (gen R')) hJ) (MvPolynomial.X i)
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at hmk ⊢
    rw [show toZeon ((Ideal.Quotient.mkₐ R' J) (MvPolynomial.X i)) = gen R' i by
      simpa [toZeon] using hmk]
    simp [fromZeon]
    rfl

@[simp]
theorem mvPolynomialQuotientAlgEquiv_symm_gen (i : ι) :
    (mvPolynomialQuotientAlgEquiv R ι).symm (gen R i) =
      Ideal.Quotient.mk _ (MvPolynomial.X i) := by
  simp [mvPolynomialQuotientAlgEquiv, Ideal.Quotient.mkₐ_eq_mk]

@[simp]
theorem mvPolynomialQuotientAlgEquiv_mk_X (i : ι) :
    mvPolynomialQuotientAlgEquiv R ι (Ideal.Quotient.mk _ (MvPolynomial.X i)) = gen R i := by
  rw [← mvPolynomialQuotientAlgEquiv_symm_gen, AlgEquiv.apply_symm_apply]

/-- The dual (purely nilpotent) part $\mathfrak{D} z := z - (\mathfrak{R} z)\cdot 1$ of a zeon
element `z`. -/
def dualPart (z : ZeonAlgebra R ι) : ZeonAlgebra R ι :=
  z - algebraMap R (ZeonAlgebra R ι) (scalarPart R z)

theorem dualPart_def (z : ZeonAlgebra R ι) :
    z.dualPart = z - algebraMap R (ZeonAlgebra R ι) (scalarPart R z) := by rfl

@[simp]
theorem coeff_dualPart_empty (z : ZeonAlgebra R ι) : z.dualPart.coeff ∅ = 0 := by
  simp [dualPart_def, scalarPart_def]

theorem coeff_dualPart_of_nonempty (z : ZeonAlgebra R ι) {I : Finset ι} (hI : I.Nonempty) :
    z.dualPart.coeff I = z.coeff I := by
  classical
  have hne : I ≠ ∅ := hI.ne_empty
  simp [dualPart_def, hne]

@[simp]
theorem scalarPart_dualPart (z : ZeonAlgebra R ι) : scalarPart R z.dualPart = 0 := by
  rw [scalarPart_def, coeff_dualPart_empty]

@[simp]
theorem scalarPart_add_dualPart (z : ZeonAlgebra R ι) :
    algebraMap R (ZeonAlgebra R ι) (scalarPart R z) + z.dualPart = z :=
  add_sub_cancel _ _

@[simp]
theorem dualPart_eq_zero_iff (z : ZeonAlgebra R ι) :
    z.dualPart = 0 ↔ z = algebraMap R (ZeonAlgebra R ι) (scalarPart R z) :=
  sub_eq_zero

/-- The dual part $\mathfrak{D} z$ of every zeon element is nilpotent. -/
theorem isNilpotent_dualPart (z : ZeonAlgebra R ι) : IsNilpotent z.dualPart := by
  classical
  rw [← sum_support_coeff_smul_blade z.dualPart]
  refine Finset.sum_induction _ IsNilpotent
    (fun a b ha hb ↦ (Commute.all a b).isNilpotent_add ha hb) IsNilpotent.zero fun I hI ↦ ?_
  have hne : I ≠ ∅ := by
    intro hEq
    subst hEq
    exact (mem_support_iff.mp hI) (coeff_dualPart_empty z)
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hdisj : ¬ Disjoint I I := Finset.not_disjoint_iff.mpr ⟨x, hx, hx⟩
  refine ⟨2, ?_⟩
  rw [smul_pow, sq (blade R I), blade_mul_blade_of_not_disjoint hdisj, smul_zero]

/-- Over a reduced commutative ring `R`, a zeon element is nilpotent if and only if its scalar
part vanishes. -/
theorem isNilpotent_iff_scalarPart_eq_zero [IsReduced R] (z : ZeonAlgebra R ι) :
    IsNilpotent z ↔ scalarPart R z = 0 := by
  constructor
  · rintro ⟨n, hn⟩
    exact IsNilpotent.eq_zero ⟨n, by rw [← map_pow, hn, map_zero]⟩
  · intro hs
    have hz : z = z.dualPart := by
      conv_lhs => rw [← scalarPart_add_dualPart z]
      rw [hs, map_zero, zero_add]
    rw [hz]
    exact isNilpotent_dualPart z

private theorem exists_gradeProj_dualPart_ne_zero_iff (z : ZeonAlgebra R ι) :
    (∃ k : ℕ, 1 ≤ k ∧ gradeProj R k z.dualPart ≠ 0) ↔ z.dualPart ≠ 0 := by
  constructor
  · rintro ⟨k, _, hk⟩ hzero
    rw [hzero, map_zero] at hk
    exact hk rfl
  · intro hne
    have hex : ∃ I : Finset ι, z.dualPart.coeff I ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (ext fun I ↦ by simp [hall I])
    obtain ⟨I, hI⟩ := hex
    have hnonempty : I.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      exact hI (coeff_dualPart_empty z)
    refine ⟨#I, Finset.one_le_card.mpr hnonempty, fun hproj ↦ hI ?_⟩
    have hc := congrArg (fun w ↦ w.coeff I) hproj
    simpa using hc

private theorem gradeProj_dualPart_ne_zero_iff (z : ZeonAlgebra R ι) {k : ℕ} (hk : 1 ≤ k) :
    gradeProj R k z.dualPart ≠ 0 ↔ ∃ I : Finset ι, #I = k ∧ z.coeff I ≠ 0 := by
  constructor
  · intro hne
    have hex : ∃ I : Finset ι, (gradeProj R k z.dualPart).coeff I ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (ext fun I ↦ by simp [hall I])
    obtain ⟨I, hI⟩ := hex
    rw [coeff_gradeProj] at hI
    by_cases hcard : #I = k
    · simp only [hcard, ↓reduceIte] at hI
      have hnonempty : I.Nonempty := Finset.card_pos.mp (by omega)
      rw [coeff_dualPart_of_nonempty z hnonempty] at hI
      exact ⟨I, hcard, hI⟩
    · simp [hcard] at hI
  · rintro ⟨I, hcard, hzI⟩ hzero
    have hc := congrArg (fun w ↦ w.coeff I) hzero
    have hnonempty : I.Nonempty := Finset.card_pos.mp (by omega)
    simp only [coeff_gradeProj, hcard, ↓reduceIte, coeff_dualPart_of_nonempty z hnonempty,
      coeff_zero] at hc
    exact hzI hc

/-- The minimal grade $\natural z$ of a zeon element `z`: `0` when `z.dualPart = 0`, and
otherwise the smallest $k \ge 1$ with `gradeProj R k z.dualPart ≠ 0`. -/
def minGrade (z : ZeonAlgebra R ι) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, 1 ≤ k ∧ gradeProj R k z.dualPart ≠ 0 then Nat.find h else 0

@[simp]
theorem minGrade_eq_zero_iff (z : ZeonAlgebra R ι) :
    z.minGrade = 0 ↔ z.dualPart = 0 := by
  classical
  by_cases h : ∃ k : ℕ, 1 ≤ k ∧ gradeProj R k z.dualPart ≠ 0
  · have h1 : 1 ≤ Nat.find h := (Nat.find_spec h).1
    have hne : z.dualPart ≠ 0 := (exists_gradeProj_dualPart_ne_zero_iff z).mp h
    simp only [minGrade, h, ↓reduceDIte]
    exact ⟨fun h0 ↦ by omega, fun hz0 ↦ (hne hz0).elim⟩
  · have hz0 : z.dualPart = 0 := by
      by_contra hne
      exact h ((exists_gradeProj_dualPart_ne_zero_iff z).mpr hne)
    simp only [minGrade, h, ↓reduceDIte]
    exact ⟨fun _ ↦ hz0, fun _ ↦ trivial⟩

/-- Characterization of `z.minGrade = k` for $k \ge 1$ in terms of blade coefficients. -/
theorem minGrade_eq_iff_of_pos (z : ZeonAlgebra R ι) {k : ℕ} (hk : 1 ≤ k) :
    z.minGrade = k ↔
      (∃ I : Finset ι, #I = k ∧ z.coeff I ≠ 0) ∧
        ∀ I : Finset ι, 1 ≤ #I → #I < k → z.coeff I = 0 := by
  classical
  constructor
  · intro heq
    have h : ∃ n : ℕ, 1 ≤ n ∧ gradeProj R n z.dualPart ≠ 0 := by
      by_contra hnot
      simp only [minGrade, hnot, ↓reduceDIte] at heq
      omega
    simp only [minGrade, h, ↓reduceDIte] at heq
    rw [Nat.find_eq_iff h] at heq
    rcases heq with ⟨⟨_, hproj⟩, hmin⟩
    refine ⟨(gradeProj_dualPart_ne_zero_iff z hk).mp hproj, fun I hI1 hIk ↦ ?_⟩
    by_contra hzI
    have hprojI : gradeProj R #I z.dualPart ≠ 0 :=
      (gradeProj_dualPart_ne_zero_iff z hI1).mpr ⟨I, rfl, hzI⟩
    exact hmin #I hIk ⟨hI1, hprojI⟩
  · rintro ⟨hex, hlow⟩
    have hproj : gradeProj R k z.dualPart ≠ 0 :=
      (gradeProj_dualPart_ne_zero_iff z hk).mpr hex
    have h : ∃ n : ℕ, 1 ≤ n ∧ gradeProj R n z.dualPart ≠ 0 := ⟨k, hk, hproj⟩
    simp only [minGrade, h, ↓reduceDIte]
    refine (Nat.find_eq_iff h).mpr ⟨⟨hk, hproj⟩, fun m hmk ⟨hm1, hprojm⟩ ↦ ?_⟩
    obtain ⟨I, hcard, hzI⟩ := (gradeProj_dualPart_ne_zero_iff z hm1).mp hprojm
    exact hzI (hlow I (hcard ▸ hm1) (hcard ▸ hmk))

/-- Any nonempty blade in the support of `z` bounds `z.minGrade` from above by its cardinality. -/
theorem minGrade_le_card_of_coeff_ne_zero (z : ZeonAlgebra R ι) {I : Finset ι}
    (hI : I.Nonempty) (hzI : z.coeff I ≠ 0) : z.minGrade ≤ #I := by
  classical
  have h1 : 1 ≤ #I := Finset.one_le_card.mpr hI
  have hproj : gradeProj R #I z.dualPart ≠ 0 :=
    (gradeProj_dualPart_ne_zero_iff z h1).mpr ⟨I, rfl, hzI⟩
  have h : ∃ n : ℕ, 1 ≤ n ∧ gradeProj R n z.dualPart ≠ 0 := ⟨#I, h1, hproj⟩
  simp only [minGrade, h, ↓reduceDIte]
  exact Nat.find_min' h ⟨h1, hproj⟩

end CommRing

end ZeonAlgebra

end PaperLib
