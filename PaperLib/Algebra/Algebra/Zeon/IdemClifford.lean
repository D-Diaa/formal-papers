module

public import PaperLib.Algebra.Algebra.Zeon.Generalized
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Idem-Clifford Algebras and Tensor-Product Blade Bases

This module develops the commutative idem-Clifford (union-semilattice) algebra
$\mathcal{I}_\iota(R)$ over a commutative semiring `R` on an arbitrary index type `ι` without
requiring `[DecidableEq ι]` on the carrier or its ring and algebra instances, together with its
universal property for families of idempotents, functoriality along injections, polynomial
quotient presentation $R[X_i \mid i \in \iota] / \langle X_i^2 - X_i \rangle \simeq
\mathcal{I}_\iota(R)$, coproduct tensor isomorphism $\mathcal{I}_\iota(R) \otimes_R
\mathcal{I}_\kappa(R) \simeq \mathcal{I}_{\iota \sqcup \kappa}(R)$, canonical tensor-product
blade bases for $\mathcal{Z}_\iota(R) \otimes_R \mathcal{I}_\kappa(R)$,
$\mathcal{Z}_{\mathbf{s}}(R) \otimes_R \mathcal{I}_\kappa(R)$, and
$\mathcal{I}_\iota(R) \otimes_R \mathcal{I}_\kappa(R)$, and concrete identities in
$\mathcal{I}_6(\mathbb{R})$.

## Main definitions

- `PaperLib.IdemCliffordAlgebra`: the idem-Clifford algebra $\mathcal{I}_\iota(R)$ over `R` on
  index type `ι`.
- `PaperLib.IdemCliffordAlgebra.coeff`, `PaperLib.IdemCliffordAlgebra.support`,
  `PaperLib.IdemCliffordAlgebra.blade`, `PaperLib.IdemCliffordAlgebra.gen`,
  `PaperLib.IdemCliffordAlgebra.bladeBasis`: blade coordinates, finite support, idempotent blades
  $\varepsilon_I$, generators $\varepsilon_i$, and canonical `R`-module basis.
- `PaperLib.IdemCliffordAlgebra.lift`, `PaperLib.IdemCliffordAlgebra.mapEmbed`,
  `PaperLib.IdemCliffordAlgebra.mvPolynomialQuotientAlgEquiv`,
  `PaperLib.IdemCliffordAlgebra.tensorAlgEquiv`: universal property, injective functoriality,
  polynomial quotient presentation, and tensor coproduct isomorphism.
- `PaperLib.IdemCliffordAlgebra.idemTensorBasis`, `PaperLib.ZeonAlgebra.idemTensorBasis`,
  `PaperLib.GenZeonAlgebra.idemTensorBasis`: canonical tensor-product blade bases.

## Main results

- `PaperLib.IdemCliffordAlgebra.blade_mul_blade`, `PaperLib.IdemCliffordAlgebra.gen_sq`,
  `PaperLib.IdemCliffordAlgebra.prod_gen`: union-semilattice blade arithmetic and idempotence.
- `PaperLib.IdemCliffordAlgebra.mapEmbed_injective`: injectivity of functorial embeddings along
  `ι ↪ κ`.
- `PaperLib.IdemCliffordAlgebra.blade_tmul_blade_mul`,
  `PaperLib.ZeonAlgebra.blade_tmul_idem_blade_mul`,
  `PaperLib.GenZeonAlgebra.monomial_tmul_idem_blade_mul`: pure-tensor multiplication rules.
- `PaperLib.IdemCliffordAlgebra.example_fin6_sq`, `PaperLib.IdemCliffordAlgebra.example_fin6_mul`:
  concrete identities in `PaperLib.IdemCliffordAlgebra ℝ (Fin 6)`.

## References

- G. S. Staples, *Clifford Algebras and Zeons*, World Scientific, 2019. DOI: 10.1142/11340.
- R. Schott and G. S. Staples, *Operator Calculus on Graphs*, Imperial College Press, 2012.
  DOI: 10.1142/p843.
- P. Feinsilver, *Zeon algebra, Fock space, and Markov chains*, Communications on Stochastic
  Analysis 2 (2008). DOI: 10.31390/cosa.2.2.06.
- A. F. Neto and P. H. R. dos Anjos, *Zeon Algebra and Combinatorial Identities*, SIAM Review
  56 (2014), 353–370. DOI: 10.1137/130906684.
- D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, GTM 150, Springer,
  1995. DOI: 10.1007/978-1-4612-5350-1.
-/

public noncomputable section

namespace PaperLib

open Finset
open scoped TensorProduct

/-- The idem-Clifford (union-semilattice) algebra $\mathcal{I}_\iota(R)$ over `R` on an index type
`ι`, represented as finitely supported formal `R`-linear combinations of finite subsets of `ι`
with union multiplication $\varepsilon_I \varepsilon_J = \varepsilon_{I \cup J}$. -/
structure IdemCliffordAlgebra (R : Type*) (ι : Type*) [CommSemiring R] where
  /-- Underlying finitely supported coefficient function on `Finset ι`. -/
  toFinsupp : Finset ι →₀ R

namespace IdemCliffordAlgebra

section CommSemiring

variable {R ι : Type*} [CommSemiring R]

/-- The `I`-th blade coefficient $u_I$ of an idem-Clifford element `u`. -/
def coeff (u : IdemCliffordAlgebra R ι) (I : Finset ι) : R :=
  u.toFinsupp I

/-- The finite support $\{I \in \mathcal{F}(\iota) \mid u_I \neq 0\}$ of an idem-Clifford element
`u`. -/
def support (u : IdemCliffordAlgebra R ι) : Finset (Finset ι) :=
  u.toFinsupp.support

theorem coeff_def (u : IdemCliffordAlgebra R ι) (I : Finset ι) : u.coeff I = u.toFinsupp I := by
  rfl

theorem support_def (u : IdemCliffordAlgebra R ι) : u.support = u.toFinsupp.support := by rfl

theorem toFinsupp_injective :
    Function.Injective (toFinsupp : IdemCliffordAlgebra R ι → Finset ι →₀ R) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk h

@[ext]
theorem ext {u v : IdemCliffordAlgebra R ι} (h : ∀ I : Finset ι, u.coeff I = v.coeff I) : u = v :=
  toFinsupp_injective (Finsupp.ext h)

@[simp, grind =]
theorem mem_support_iff {u : IdemCliffordAlgebra R ι} {I : Finset ι} :
    I ∈ u.support ↔ u.coeff I ≠ 0 :=
  Finsupp.mem_support_iff

/-- Zero element of `IdemCliffordAlgebra R ι`. -/
instance : Zero (IdemCliffordAlgebra R ι) := ⟨⟨0⟩⟩

/-- Default inhabitant of `IdemCliffordAlgebra R ι`. -/
instance : Inhabited (IdemCliffordAlgebra R ι) := ⟨0⟩

/-- Pointwise addition on `IdemCliffordAlgebra R ι`. -/
instance : Add (IdemCliffordAlgebra R ι) := ⟨fun u v ↦ ⟨u.toFinsupp + v.toFinsupp⟩⟩

/-- Natural-number scalar multiplication on `IdemCliffordAlgebra R ι`. -/
instance : SMul ℕ (IdemCliffordAlgebra R ι) := ⟨fun n u ↦ ⟨n • u.toFinsupp⟩⟩

/-- Scalar action of `R` on `IdemCliffordAlgebra R ι`. -/
instance : SMul R (IdemCliffordAlgebra R ι) := ⟨fun r u ↦ ⟨r • u.toFinsupp⟩⟩

/-- Additive commutative monoid structure on `IdemCliffordAlgebra R ι`. -/
instance : AddCommMonoid (IdemCliffordAlgebra R ι) :=
  toFinsupp_injective.addCommMonoid toFinsupp rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `IdemCliffordAlgebra R ι`. -/
instance : Module R (IdemCliffordAlgebra R ι) :=
  toFinsupp_injective.module R ⟨⟨toFinsupp, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)

@[simp, grind =]
theorem coeff_zero (I : Finset ι) : (0 : IdemCliffordAlgebra R ι).coeff I = 0 := by rfl

@[simp]
theorem support_zero : (0 : IdemCliffordAlgebra R ι).support = ∅ := Finsupp.support_zero

@[simp, grind =]
theorem coeff_add (u v : IdemCliffordAlgebra R ι) (I : Finset ι) :
    (u + v).coeff I = u.coeff I + v.coeff I := by rfl

theorem coeff_nsmul (n : ℕ) (u : IdemCliffordAlgebra R ι) (I : Finset ι) :
    (n • u).coeff I = n • u.coeff I := by rfl

@[simp, grind =]
theorem coeff_smul (r : R) (u : IdemCliffordAlgebra R ι) (I : Finset ι) :
    (r • u).coeff I = r * u.coeff I := by rfl

@[simp]
theorem coeff_sum {α : Type*} (s : Finset α) (f : α → IdemCliffordAlgebra R ι) (I : Finset ι) :
    (∑ a ∈ s, f a).coeff I = ∑ a ∈ s, (f a).coeff I := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Canonical `R`-linear equivalence between `IdemCliffordAlgebra R ι` and `Finset ι →₀ R`. -/
def toFinsuppLinearEquiv (R' ι' : Type*) [CommSemiring R'] :
    IdemCliffordAlgebra R' ι' ≃ₗ[R'] (Finset ι' →₀ R') where
  toFun := toFinsupp
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The canonical `R`-module basis of `IdemCliffordAlgebra R ι` indexed by `Finset ι`. -/
def bladeBasis (R' : Type*) (ι' : Type*) [CommSemiring R'] :
    Module.Basis (Finset ι') R' (IdemCliffordAlgebra R' ι') :=
  Module.Basis.ofRepr (toFinsuppLinearEquiv R' ι')

/-- The idempotent basis blade $\varepsilon_I \in \mathcal{I}_\iota(R)$ indexed by `I : Finset ι`.
-/
def blade (R' : Type*) [CommSemiring R'] {ι' : Type*} (I : Finset ι') :
    IdemCliffordAlgebra R' ι' :=
  ⟨Finsupp.single I 1⟩

/-- The $i$-th idem-Clifford generator $\varepsilon_i := \varepsilon_{\{i\}} \in
\mathcal{I}_\iota(R)$. -/
def gen (R' : Type*) [CommSemiring R'] {ι' : Type*} (i : ι') :
    IdemCliffordAlgebra R' ι' :=
  blade R' {i}

/-- Multiplicative identity $1 := \varepsilon_\varnothing$ of `IdemCliffordAlgebra R ι`. -/
instance : One (IdemCliffordAlgebra R ι) := ⟨blade R ∅⟩

theorem gen_def (i : ι) : gen R i = blade R {i} := by rfl

@[simp]
theorem blade_empty : blade R (∅ : Finset ι) = 1 := by rfl

@[simp]
theorem blade_singleton (i : ι) : blade R ({i} : Finset ι) = gen R i := by rfl

@[simp]
theorem bladeBasis_apply (I : Finset ι) : bladeBasis R ι I = blade R I := by rfl

@[simp]
theorem bladeBasis_repr_apply (u : IdemCliffordAlgebra R ι) (I : Finset ι) :
    (bladeBasis R ι).repr u I = u.coeff I := by rfl

@[simp]
theorem coeff_one_empty : (1 : IdemCliffordAlgebra R ι).coeff ∅ = 1 :=
  Finsupp.single_eq_same

@[simp]
theorem coeff_one [DecidableEq ι] (I : Finset ι) :
    (1 : IdemCliffordAlgebra R ι).coeff I = if I = ∅ then 1 else 0 := by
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
  have hc := congrArg (fun u ↦ u.coeff I) h
  simp at hc

@[simp]
theorem blade_eq_zero_iff [Nontrivial R] (I : Finset ι) : blade R I = 0 ↔ False :=
  iff_false_intro (blade_ne_zero I)

theorem gen_ne_zero [Nontrivial R] (i : ι) : gen R i ≠ 0 :=
  blade_ne_zero {i}

/-- Canonical expansion of an idem-Clifford element over its finite support in the blade basis. -/
theorem sum_support_coeff_smul_blade (u : IdemCliffordAlgebra R ι) :
    ∑ I ∈ u.support, u.coeff I • blade R I = u := by
  classical
  ext J
  rw [coeff_sum]
  by_cases hJ : J ∈ u.support
  · rw [Finset.sum_eq_single J]
    · simp
    · intro I _ hIJ; simp [hIJ]
    · intro hnot; exact (hnot hJ).elim
  · have huJ : u.coeff J = 0 := by simpa using hJ
    rw [huJ]
    refine Finset.sum_eq_zero fun I hI ↦ ?_
    have hIJ : I ≠ J := fun hEq ↦ hJ (hEq ▸ hI)
    simp [hIJ]

/-- Linear induction principle on `IdemCliffordAlgebra R ι` along scalar multiples of blades. -/
theorem induction_on {motive : IdemCliffordAlgebra R ι → Prop} (u : IdemCliffordAlgebra R ι)
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul_blade : ∀ (r : R) (I : Finset ι), motive (r • blade R I)) : motive u := by
  rcases u with ⟨f⟩
  refine Finsupp.induction_linear f zero (fun g₁ g₂ h₁ h₂ ↦ add ⟨g₁⟩ ⟨g₂⟩ h₁ h₂) fun I r ↦ ?_
  have hsingle : (⟨Finsupp.single I r⟩ : IdemCliffordAlgebra R ι) = r • blade R I := by
    classical
    ext J
    change Finsupp.single I r J = r * Finsupp.single I (1 : R) J
    rw [Finsupp.single_apply, Finsupp.single_apply]
    by_cases hIJ : I = J <;> simp [hIJ]
  rw [hsingle]
  exact smul_blade r I

/-- Auxiliary union-product term on `Finset ι →₀ R`. -/
def bladeMulTerm (I : Finset ι) (r : R) (J : Finset ι) (s : R) : Finset ι →₀ R := by
  classical
  exact Finsupp.single (I ∪ J) (r * s)

/-- Union-semilattice blade multiplication on `IdemCliffordAlgebra R ι`, requiring no
`[DecidableEq ι]`. -/
instance : Mul (IdemCliffordAlgebra R ι) where
  mul u v := ⟨u.toFinsupp.sum fun I r ↦ v.toFinsupp.sum (bladeMulTerm I r)⟩

protected theorem zero_mul (u : IdemCliffordAlgebra R ι) :
    (0 : IdemCliffordAlgebra R ι) * u = 0 := by
  apply toFinsupp_injective
  change (0 : Finset ι →₀ R).sum (fun I r ↦ u.toFinsupp.sum (bladeMulTerm I r)) = 0
  exact Finsupp.sum_zero_index

protected theorem mul_zero (u : IdemCliffordAlgebra R ι) :
    u * (0 : IdemCliffordAlgebra R ι) = 0 := by
  apply toFinsupp_injective
  change u.toFinsupp.sum (fun I r ↦ (0 : Finset ι →₀ R).sum (bladeMulTerm I r)) = 0
  exact Finset.sum_eq_zero fun I _ ↦
    (Finsupp.sum_zero_index : (0 : Finset ι →₀ R).sum (bladeMulTerm I (u.toFinsupp I)) = 0)

protected theorem left_distrib (x y z : IdemCliffordAlgebra R ι) : x * (y + z) = x * y + x * z := by
  apply toFinsupp_injective
  change (x.toFinsupp.sum fun I r ↦ (y.toFinsupp + z.toFinsupp).sum (bladeMulTerm I r)) =
    (x.toFinsupp.sum fun I r ↦ y.toFinsupp.sum (bladeMulTerm I r)) +
      (x.toFinsupp.sum fun I r ↦ z.toFinsupp.sum (bladeMulTerm I r))
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun I _ ↦ ?_
  refine Finsupp.sum_add_index' (fun _ ↦ by simp [bladeMulTerm]) (fun J s₁ s₂ ↦ ?_)
  dsimp only [bladeMulTerm]; rw [mul_add, Finsupp.single_add]

protected theorem right_distrib (x y z : IdemCliffordAlgebra R ι) :
    (x + y) * z = x * z + y * z := by
  apply toFinsupp_injective
  change ((x.toFinsupp + y.toFinsupp).sum fun I r ↦ z.toFinsupp.sum (bladeMulTerm I r)) =
    (x.toFinsupp.sum fun I r ↦ z.toFinsupp.sum (bladeMulTerm I r)) +
      (y.toFinsupp.sum fun I r ↦ z.toFinsupp.sum (bladeMulTerm I r))
  refine Finsupp.sum_add_index' (fun I ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [bladeMulTerm])
    (fun I r₁ r₂ ↦ ?_)
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun J _ ↦ ?_
  dsimp only [bladeMulTerm]; rw [add_mul, Finsupp.single_add]

protected theorem smul_mul_assoc (r : R) (x y : IdemCliffordAlgebra R ι) :
    (r • x) * y = r • (x * y) := by
  apply toFinsupp_injective
  change ((r • x.toFinsupp).sum fun I a ↦ y.toFinsupp.sum (bladeMulTerm I a)) =
    r • (x.toFinsupp.sum fun I a ↦ y.toFinsupp.sum (bladeMulTerm I a))
  rw [Finsupp.sum_smul_index' (fun I ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [bladeMulTerm]),
    Finsupp.smul_sum]
  refine Finsupp.sum_congr fun I _ ↦ ?_
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun J _ ↦ ?_
  dsimp only [bladeMulTerm]; rw [smul_eq_mul, mul_assoc, ← smul_eq_mul, Finsupp.smul_single]

protected theorem mul_smul_comm (r : R) (x y : IdemCliffordAlgebra R ι) :
    x * (r • y) = r • (x * y) := by
  apply toFinsupp_injective
  change (x.toFinsupp.sum fun I a ↦ (r • y.toFinsupp).sum (bladeMulTerm I a)) =
    r • (x.toFinsupp.sum fun I a ↦ y.toFinsupp.sum (bladeMulTerm I a))
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun I _ ↦ ?_
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp [bladeMulTerm]), Finsupp.smul_sum]
  refine Finsupp.sum_congr fun J _ ↦ ?_
  dsimp only [bladeMulTerm]; rw [smul_eq_mul, mul_left_comm, ← smul_eq_mul, Finsupp.smul_single]

@[simp]
theorem blade_mul_blade [DecidableEq ι] (I J : Finset ι) :
    blade R I * blade R J = blade R (I ∪ J) := by
  apply toFinsupp_injective
  change ((Finsupp.single I (1 : R)).sum fun A r ↦
    (Finsupp.single J (1 : R)).sum (bladeMulTerm A r)) =
    Finsupp.single (I ∪ J) 1
  rw [Finsupp.sum_single_index (Finset.sum_eq_zero fun _ _ ↦ by simp [bladeMulTerm])]
  rw [Finsupp.sum_single_index (by simp [bladeMulTerm])]
  dsimp only [bladeMulTerm]
  rw [one_mul]
  congr 1
  ext x
  simp

protected theorem mul_comm (x y : IdemCliffordAlgebra R ι) : x * y = y * x := by
  classical
  induction x using induction_on with
  | zero => rw [IdemCliffordAlgebra.zero_mul, IdemCliffordAlgebra.mul_zero]
  | add x₁ x₂ ih₁ ih₂ =>
    rw [IdemCliffordAlgebra.right_distrib, IdemCliffordAlgebra.left_distrib, ih₁, ih₂]
  | smul_blade r I =>
    induction y using induction_on with
    | zero => rw [IdemCliffordAlgebra.mul_zero, IdemCliffordAlgebra.zero_mul]
    | add y₁ y₂ ihy₁ ihy₂ =>
      rw [IdemCliffordAlgebra.left_distrib, IdemCliffordAlgebra.right_distrib, ihy₁, ihy₂]
    | smul_blade s J =>
      rw [IdemCliffordAlgebra.smul_mul_assoc, IdemCliffordAlgebra.mul_smul_comm,
        IdemCliffordAlgebra.smul_mul_assoc, IdemCliffordAlgebra.mul_smul_comm, smul_comm,
        blade_mul_blade, blade_mul_blade, Finset.union_comm]

protected theorem one_mul (u : IdemCliffordAlgebra R ι) :
    (1 : IdemCliffordAlgebra R ι) * u = u := by
  classical
  induction u using induction_on with
  | zero => exact IdemCliffordAlgebra.mul_zero 1
  | add u₁ u₂ ih₁ ih₂ => rw [IdemCliffordAlgebra.left_distrib, ih₁, ih₂]
  | smul_blade r I =>
    rw [IdemCliffordAlgebra.mul_smul_comm, ← blade_empty, blade_mul_blade, Finset.empty_union]

protected theorem mul_assoc (x y z : IdemCliffordAlgebra R ι) : (x * y) * z = x * (y * z) := by
  classical
  induction x using induction_on with
  | zero => simp [IdemCliffordAlgebra.zero_mul]
  | add x₁ x₂ ih₁ ih₂ => simp [IdemCliffordAlgebra.right_distrib, ih₁, ih₂]
  | smul_blade r I =>
    induction y using induction_on with
    | zero => simp [IdemCliffordAlgebra.zero_mul, IdemCliffordAlgebra.mul_zero]
    | add y₁ y₂ ihy₁ ihy₂ =>
      rw [IdemCliffordAlgebra.left_distrib, IdemCliffordAlgebra.right_distrib,
        IdemCliffordAlgebra.right_distrib, IdemCliffordAlgebra.left_distrib, ihy₁, ihy₂]
    | smul_blade s J =>
      induction z using induction_on with
      | zero => simp [IdemCliffordAlgebra.mul_zero]
      | add z₁ z₂ ihz₁ ihz₂ =>
        rw [IdemCliffordAlgebra.left_distrib, IdemCliffordAlgebra.left_distrib,
          IdemCliffordAlgebra.left_distrib, ihz₁, ihz₂]
      | smul_blade t K =>
        simp only [IdemCliffordAlgebra.smul_mul_assoc, IdemCliffordAlgebra.mul_smul_comm,
          blade_mul_blade, Finset.union_assoc]

/-- Commutative semiring structure on `IdemCliffordAlgebra R ι`, without `[DecidableEq ι]`. -/
instance : CommSemiring (IdemCliffordAlgebra R ι) where
  left_distrib := IdemCliffordAlgebra.left_distrib
  right_distrib := IdemCliffordAlgebra.right_distrib
  zero_mul := IdemCliffordAlgebra.zero_mul
  mul_zero := IdemCliffordAlgebra.mul_zero
  mul_assoc := IdemCliffordAlgebra.mul_assoc
  one_mul := IdemCliffordAlgebra.one_mul
  mul_one x := (IdemCliffordAlgebra.mul_comm x 1).trans (IdemCliffordAlgebra.one_mul x)
  mul_comm := IdemCliffordAlgebra.mul_comm

/-- Commutative `R`-algebra structure on `IdemCliffordAlgebra R ι`, without `[DecidableEq ι]`. -/
instance : Algebra R (IdemCliffordAlgebra R ι) :=
  Algebra.ofModule IdemCliffordAlgebra.smul_mul_assoc IdemCliffordAlgebra.mul_smul_comm

theorem algebraMap_eq_smul_one (r : R) :
    algebraMap R (IdemCliffordAlgebra R ι) r = r • (1 : IdemCliffordAlgebra R ι) := by rfl

@[simp]
theorem coeff_algebraMap_empty (r : R) :
    (algebraMap R (IdemCliffordAlgebra R ι) r).coeff ∅ = r := by
  rw [algebraMap_eq_smul_one, coeff_smul, coeff_one_empty, mul_one]

@[simp]
theorem coeff_algebraMap [DecidableEq ι] (r : R) (I : Finset ι) :
    (algebraMap R (IdemCliffordAlgebra R ι) r).coeff I = if I = ∅ then r else 0 := by
  rw [algebraMap_eq_smul_one, coeff_smul, coeff_one]
  by_cases h : I = ∅ <;> simp [h]

theorem blade_sq (I : Finset ι) : blade R I ^ 2 = blade R I := by
  classical
  rw [sq, blade_mul_blade, Finset.union_idempotent]

@[simp]
theorem gen_mul_self (i : ι) : gen R i * gen R i = gen R i := by
  classical
  rw [← blade_singleton, blade_mul_blade, Finset.union_idempotent]

@[simp]
theorem gen_sq (i : ι) : gen R i ^ 2 = gen R i := by
  rw [sq, gen_mul_self]

/-- Every positive power of an idem-Clifford generator equals the generator itself. -/
theorem gen_pow_succ (i : ι) (k : ℕ) : gen R i ^ (k + 1) = gen R i := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, gen_mul_self]

/-- The product of generators over a finite subset `I` equals `blade R I`. -/
theorem prod_gen (I : Finset ι) : ∏ i ∈ I, gen R i = blade R I := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, ← blade_singleton, blade_mul_blade, Finset.singleton_union]

/-- Two `R`-algebra homomorphisms out of `IdemCliffordAlgebra R ι` into a commutative `R`-algebra
`A` agree if they agree on generators. -/
theorem algHom_ext {A : Type*} [CommSemiring A] [Algebra R A]
    {φ ψ : IdemCliffordAlgebra R ι →ₐ[R] A}
    (h : ∀ i : ι, φ (gen R i) = ψ (gen R i)) : φ = ψ := by
  suffices hlin : φ.toLinearMap = ψ.toLinearMap by
    ext u
    exact DFunLike.congr_fun hlin u
  refine (bladeBasis R ι).ext fun I ↦ ?_
  simp only [bladeBasis_apply, AlgHom.toLinearMap_apply, ← prod_gen]
  rw [map_prod, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ h i

private theorem prod_idem_absorb {A : Type*} [CommSemiring A] {f : ι → A}
    (hf : ∀ i, f i ^ 2 = f i) (I : Finset ι) :
    ∀ {S : Finset ι}, S ⊆ I → (∏ i ∈ I, f i) * (∏ s ∈ S, f s) = ∏ i ∈ I, f i := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | insert x S hx ih =>
    intro hxS
    have hxI : x ∈ I := hxS (Finset.mem_insert_self x S)
    have hsub : S ⊆ I := le_trans (Finset.subset_insert x S) hxS
    rw [Finset.prod_insert hx, ← mul_assoc]
    have habs : (∏ i ∈ I, f i) * f x = ∏ i ∈ I, f i := by
      rw [← Finset.mul_prod_erase I f hxI]
      calc
        (f x * ∏ a ∈ I.erase x, f a) * f x = f x ^ 2 * ∏ a ∈ I.erase x, f a := by ring
        _ = f x * ∏ a ∈ I.erase x, f a := by rw [hf x]
    rw [habs, ih hsub]

protected theorem lift_map_mul {A : Type*} [CommSemiring A] [Algebra R A]
    (f : {f : ι → A // ∀ i, f i ^ 2 = f i}) (x y : IdemCliffordAlgebra R ι) :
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
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, blade_mul_blade]
      congr 2
      have hF : ∀ K : Finset ι, F (blade R K) = ∏ i ∈ K, f.1 i := fun K ↦ by
        simp [F, ← bladeBasis_apply]
      rw [hF, hF, hF]
      have hJ : J = (J \ I) ∪ (J ∩ I) := (Finset.sdiff_union_inter J I).symm
      have hdisjJI : Disjoint (J \ I) (J ∩ I) := Finset.disjoint_sdiff_inter J I
      have hdisjIJ : Disjoint I (J \ I) := Finset.disjoint_sdiff
      symm
      calc
        (∏ i ∈ I, f.1 i) * (∏ j ∈ J, f.1 j)
            = (∏ i ∈ I, f.1 i) * ((∏ j ∈ J \ I, f.1 j) * (∏ j ∈ J ∩ I, f.1 j)) := by
              conv_lhs => rw [hJ]
              rw [Finset.prod_union hdisjJI]
        _ = ((∏ i ∈ I, f.1 i) * (∏ j ∈ J ∩ I, f.1 j)) * (∏ j ∈ J \ I, f.1 j) := by
              ring
        _ = (∏ i ∈ I, f.1 i) * (∏ j ∈ J \ I, f.1 j) := by
              rw [prod_idem_absorb f.2 I Finset.inter_subset_right]
        _ = ∏ k ∈ I ∪ (J \ I), f.1 k := (Finset.prod_union hdisjIJ).symm
        _ = ∏ k ∈ I ∪ J, f.1 k := by rw [Finset.union_sdiff_self_eq_union]

/-- Universal property of `IdemCliffordAlgebra R ι`: `R`-algebra homomorphisms into a commutative
`R`-algebra `A` correspond bijectively to idempotent families `ι → A`. -/
def lift (R' : Type*) {ι' A : Type*} [CommSemiring R']
    [CommSemiring A] [Algebra R' A] :
    {f : ι' → A // ∀ i, f i ^ 2 = f i} ≃ (IdemCliffordAlgebra R' ι' →ₐ[R'] A) where
  toFun f :=
    AlgHom.ofLinearMap
      ((bladeBasis R' ι').constr R' fun I ↦ ∏ i ∈ I, f.1 i)
      (by rw [← blade_empty, ← bladeBasis_apply, Module.Basis.constr_basis, Finset.prod_empty])
      (IdemCliffordAlgebra.lift_map_mul f)
  invFun φ := ⟨fun i ↦ φ (gen R' i), fun i ↦ by rw [← map_pow, gen_sq]⟩
  left_inv f := by
    ext i
    simp [← blade_singleton, ← bladeBasis_apply]
  right_inv φ := by
    refine algHom_ext fun i ↦ ?_
    simp [← blade_singleton, ← bladeBasis_apply]

@[simp]
theorem lift_blade {A : Type*} [CommSemiring A] [Algebra R A]
    (f : {f : ι → A // ∀ i, f i ^ 2 = f i}) (I : Finset ι) :
    lift R f (blade R I) = ∏ i ∈ I, f.1 i := by
  simp [lift, ← bladeBasis_apply]

@[simp]
theorem lift_gen {A : Type*} [CommSemiring A] [Algebra R A]
    (f : {f : ι → A // ∀ i, f i ^ 2 = f i}) (i : ι) :
    lift R f (gen R i) = f.1 i := by
  rw [← blade_singleton, lift_blade, Finset.prod_singleton]

@[simp]
theorem lift_symm_apply {A : Type*} [CommSemiring A] [Algebra R A]
    (φ : IdemCliffordAlgebra R ι →ₐ[R] A) (i : ι) :
    ((lift R).symm φ).1 i = φ (gen R i) := by rfl

/-- Functorial `R`-algebra homomorphism induced by an embedding `e : ι ↪ κ` of index sets. -/
def mapEmbed (R' : Type*) [CommSemiring R'] {ι' κ : Type*} (e : ι' ↪ κ) :
    IdemCliffordAlgebra R' ι' →ₐ[R'] IdemCliffordAlgebra R' κ :=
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
`IdemCliffordAlgebra R ι →ₐ[R] IdemCliffordAlgebra R κ`. -/
theorem mapEmbed_injective {κ : Type*} (e : ι ↪ κ) : Function.Injective (mapEmbed R e) := by
  classical
  have hcoeff : ∀ (u : IdemCliffordAlgebra R ι) (I : Finset ι),
      (mapEmbed R e u).coeff (I.map e) = u.coeff I := by
    intro u I
    conv_lhs => rw [← sum_support_coeff_smul_blade u]
    rw [map_sum, coeff_sum]
    by_cases hI : I ∈ u.support
    · rw [Finset.sum_eq_single I]
      · simp [mapEmbed_blade]
      · intro J _ hJI
        have hmap : J.map e ≠ I.map e := fun hEq ↦ hJI (Finset.map_injective e hEq)
        simp [mapEmbed_blade, hmap]
      · intro hnot; exact (hnot hI).elim
    · have huI : u.coeff I = 0 := by simpa using hI
      rw [huI]
      refine Finset.sum_eq_zero fun J hJ ↦ ?_
      have hJI : J ≠ I := fun hEq ↦ hI (hEq ▸ hJ)
      have hmap : J.map e ≠ I.map e := fun hEq ↦ hJI (Finset.map_injective e hEq)
      simp [mapEmbed_blade, hmap]
  intro u v huv
  ext I
  rw [← hcoeff u I, ← hcoeff v I, huv]

/-- Coproduct tensor isomorphism $\mathcal{I}_\iota(R) \otimes_R \mathcal{I}_\kappa(R) \simeq_R
\mathcal{I}_{\iota \sqcup \kappa}(R)$. -/
def tensorAlgEquiv (R' : Type*) (ι' κ : Type*) [CommSemiring R'] :
    (IdemCliffordAlgebra R' ι' ⊗[R'] IdemCliffordAlgebra R' κ) ≃ₐ[R']
      IdemCliffordAlgebra R' (ι' ⊕ κ) := by
  let toSum : (IdemCliffordAlgebra R' ι' ⊗[R'] IdemCliffordAlgebra R' κ) →ₐ[R']
      IdemCliffordAlgebra R' (ι' ⊕ κ) :=
    Algebra.TensorProduct.lift
      (mapEmbed R' Function.Embedding.inl)
      (mapEmbed R' Function.Embedding.inr)
      fun _ _ ↦ Commute.all _ _
  let fromSum : IdemCliffordAlgebra R' (ι' ⊕ κ) →ₐ[R']
      (IdemCliffordAlgebra R' ι' ⊗[R'] IdemCliffordAlgebra R' κ) :=
    lift R' ⟨Sum.elim (fun i ↦ gen R' i ⊗ₜ[R'] (1 : IdemCliffordAlgebra R' κ))
      (fun j ↦ (1 : IdemCliffordAlgebra R' ι') ⊗ₜ[R'] gen R' j), fun x ↦ by
        cases x with
        | inl i => simp [sq]
        | inr j => simp [sq]⟩
  refine AlgEquiv.ofAlgHom toSum fromSum ?_ ?_
  · refine algHom_ext fun x ↦ ?_
    cases x with
    | inl i => simp [toSum, fromSum]
    | inr j => simp [toSum, fromSum]
  · refine Algebra.TensorProduct.ext (algHom_ext fun i ↦ ?_) (algHom_ext fun j ↦ ?_)
    · simp [toSum, fromSum]
    · simp [toSum, fromSum]

@[simp]
theorem tensorAlgEquiv_tmul_blade {κ : Type*} [DecidableEq (ι ⊕ κ)]
    (I : Finset ι) (J : Finset κ) :
    tensorAlgEquiv R ι κ (blade R I ⊗ₜ[R] blade R J) =
      blade R (I.map Function.Embedding.inl ∪ J.map Function.Embedding.inr) := by
  simp [tensorAlgEquiv]

@[simp]
theorem tensorAlgEquiv_symm_gen_inl {κ : Type*} (i : ι) :
    (tensorAlgEquiv R ι κ).symm (gen R (Sum.inl i)) =
      gen R i ⊗ₜ[R] (1 : IdemCliffordAlgebra R κ) := by
  simp [tensorAlgEquiv]

@[simp]
theorem tensorAlgEquiv_symm_gen_inr {κ : Type*} (j : κ) :
    (tensorAlgEquiv R ι κ).symm (gen R (Sum.inr j)) =
      (1 : IdemCliffordAlgebra R ι) ⊗ₜ[R] gen R j := by
  simp [tensorAlgEquiv]

/-- Canonical tensor-product blade basis of `IdemCliffordAlgebra R ι ⊗[R] IdemCliffordAlgebra R κ`.
-/
def idemTensorBasis (R' ι' κ : Type*) [CommSemiring R'] :
    Module.Basis (Finset ι' × Finset κ) R'
      (IdemCliffordAlgebra R' ι' ⊗[R'] IdemCliffordAlgebra R' κ) :=
  (bladeBasis R' ι').tensorProduct (bladeBasis R' κ)

@[simp]
theorem idemTensorBasis_apply {κ : Type*} (I : Finset ι) (J : Finset κ) :
    idemTensorBasis R ι κ (I, J) = blade R I ⊗ₜ[R] blade R J := by
  simp [idemTensorBasis]

@[simp]
theorem idemTensorBasis_repr_tmul {κ : Type*}
    (u : IdemCliffordAlgebra R ι) (v : IdemCliffordAlgebra R κ)
    (I : Finset ι) (J : Finset κ) :
    (idemTensorBasis R ι κ).repr (u ⊗ₜ[R] v) (I, J) = u.coeff I * v.coeff J := by
  simp [idemTensorBasis, mul_comm]

/-- Pure-tensor blade multiplication rule in
`IdemCliffordAlgebra R ι ⊗[R] IdemCliffordAlgebra R κ`. -/
theorem blade_tmul_blade_mul {κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (I₁ I₂ : Finset ι) (J₁ J₂ : Finset κ) :
    (blade R I₁ ⊗ₜ[R] blade R J₁) * (blade R I₂ ⊗ₜ[R] blade R J₂) =
      blade R (I₁ ∪ I₂) ⊗ₜ[R] blade R (J₁ ∪ J₂) := by
  simp

end CommSemiring

section CommRing

variable {R ι : Type*} [CommRing R]

/-- Negation on `IdemCliffordAlgebra R ι`. -/
instance : Neg (IdemCliffordAlgebra R ι) := ⟨fun u ↦ ⟨-u.toFinsupp⟩⟩

/-- Subtraction on `IdemCliffordAlgebra R ι`. -/
instance : Sub (IdemCliffordAlgebra R ι) := ⟨fun u v ↦ ⟨u.toFinsupp - v.toFinsupp⟩⟩

/-- Integer scalar multiplication on `IdemCliffordAlgebra R ι`. -/
instance : SMul ℤ (IdemCliffordAlgebra R ι) := ⟨fun n u ↦ ⟨n • u.toFinsupp⟩⟩

/-- Additive commutative group structure on `IdemCliffordAlgebra R ι`. -/
instance : AddCommGroup (IdemCliffordAlgebra R ι) :=
  toFinsupp_injective.addCommGroup toFinsupp rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Commutative ring structure on `IdemCliffordAlgebra R ι`, without `[DecidableEq ι]`. -/
instance : CommRing (IdemCliffordAlgebra R ι) where
  intCast n := algebraMap R (IdemCliffordAlgebra R ι) n
  intCast_ofNat n := by
    rw [Int.cast_natCast, algebraMap_eq_smul_one, Nat.cast_smul_eq_nsmul, nsmul_one]
  intCast_negSucc n := by
    simp [algebraMap_eq_smul_one, add_smul, Nat.cast_smul_eq_nsmul]

@[simp, grind =]
theorem coeff_neg (u : IdemCliffordAlgebra R ι) (I : Finset ι) : (-u).coeff I = -u.coeff I := by
  rfl

@[simp, grind =]
theorem coeff_sub (u v : IdemCliffordAlgebra R ι) (I : Finset ι) :
    (u - v).coeff I = u.coeff I - v.coeff I := by rfl

theorem coeff_zsmul (n : ℤ) (u : IdemCliffordAlgebra R ι) (I : Finset ι) :
    (n • u).coeff I = n • u.coeff I := by rfl

/-- Polynomial quotient presentation
$R[X_i \mid i \in \iota] / \langle X_i^2 - X_i \rangle \simeq_R \mathcal{I}_\iota(R)$. -/
def mvPolynomialQuotientAlgEquiv (R' : Type*) (ι' : Type*) [CommRing R'] :
    (MvPolynomial ι' R' ⧸
      Ideal.span (Set.range fun i : ι' ↦
        (MvPolynomial.X i : MvPolynomial ι' R') ^ 2 - MvPolynomial.X i)) ≃ₐ[R']
      IdemCliffordAlgebra R' ι' := by
  let J : Ideal (MvPolynomial ι' R') :=
    Ideal.span (Set.range fun i : ι' ↦
      (MvPolynomial.X i : MvPolynomial ι' R') ^ 2 - MvPolynomial.X i)
  let hJ : ∀ p ∈ J, (MvPolynomial.aeval (gen R')) p = 0 := fun p hp ↦ by
    have hle : J ≤ RingHom.ker (MvPolynomial.aeval (R := R') (gen R')).toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      simp
    exact hle hp
  let toIdem : (MvPolynomial ι' R' ⧸ J) →ₐ[R'] IdemCliffordAlgebra R' ι' :=
    Ideal.Quotient.liftₐ J (MvPolynomial.aeval (gen R')) hJ
  let fromIdem : IdemCliffordAlgebra R' ι' →ₐ[R'] (MvPolynomial ι' R' ⧸ J) :=
    lift R' ⟨fun i ↦ Ideal.Quotient.mkₐ R' J (MvPolynomial.X i), fun i ↦ by
      rw [← map_pow, ← sub_eq_zero, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)⟩
  refine AlgEquiv.ofAlgHom toIdem fromIdem ?_ ?_
  · refine algHom_ext fun i ↦ ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply, fromIdem, lift_gen]
    have hmk := DFunLike.congr_fun
      (Ideal.Quotient.liftₐ_comp J (MvPolynomial.aeval (gen R')) hJ) (MvPolynomial.X i)
    simpa [toIdem] using hmk
  · refine Ideal.Quotient.algHom_ext R' (MvPolynomial.algHom_ext fun i ↦ ?_)
    have hmk := DFunLike.congr_fun
      (Ideal.Quotient.liftₐ_comp J (MvPolynomial.aeval (gen R')) hJ) (MvPolynomial.X i)
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at hmk ⊢
    rw [show toIdem ((Ideal.Quotient.mkₐ R' J) (MvPolynomial.X i)) = gen R' i by
      simpa [toIdem] using hmk]
    simp [fromIdem]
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

/-- Concrete calculation $(\varepsilon_2 - 4\varepsilon_6)^2 = \varepsilon_2 -
8\varepsilon_{\{2, 6\}} + 16\varepsilon_6$ in $\mathcal{I}_6(\mathbb{R})$. -/
theorem example_fin6_sq :
    (gen ℝ (1 : Fin 6) - 4 • gen ℝ (5 : Fin 6)) ^ 2 =
      gen ℝ (1 : Fin 6) - 8 • blade ℝ ({1, 5} : Finset (Fin 6)) +
        16 • gen ℝ (5 : Fin 6) := by
  have h15 : gen ℝ (1 : Fin 6) * gen ℝ (5 : Fin 6) = blade ℝ ({1, 5} : Finset (Fin 6)) := by
    rw [← blade_singleton, ← blade_singleton, blade_mul_blade]
    rfl
  calc
    (gen ℝ (1 : Fin 6) - 4 • gen ℝ (5 : Fin 6)) ^ 2
        = gen ℝ (1 : Fin 6) ^ 2 - 8 • (gen ℝ (1 : Fin 6) * gen ℝ (5 : Fin 6)) +
            16 • gen ℝ (5 : Fin 6) ^ 2 := by
          simp only [nsmul_eq_mul]
          ring
    _ = gen ℝ (1 : Fin 6) - 8 • blade ℝ ({1, 5} : Finset (Fin 6)) +
          16 • gen ℝ (5 : Fin 6) := by
        rw [gen_sq, gen_sq, h15]

/-- Concrete calculation $(3\varepsilon_{\{1, 2\}} + \varepsilon_3)(\varepsilon_1 - 2\varepsilon_4)
= 3\varepsilon_{\{1, 2\}} - 6\varepsilon_{\{1, 2, 4\}} + \varepsilon_{\{1, 3\}} -
2\varepsilon_{\{3, 4\}}$ in $\mathcal{I}_6(\mathbb{R})$. -/
theorem example_fin6_mul :
    (3 • blade ℝ ({0, 1} : Finset (Fin 6)) + gen ℝ (2 : Fin 6)) *
        (gen ℝ (0 : Fin 6) - 2 • gen ℝ (3 : Fin 6)) =
      3 • blade ℝ ({0, 1} : Finset (Fin 6)) -
        6 • blade ℝ ({0, 1, 3} : Finset (Fin 6)) +
        blade ℝ ({0, 2} : Finset (Fin 6)) -
        2 • blade ℝ ({2, 3} : Finset (Fin 6)) := by
  have h01_0 : blade ℝ ({0, 1} : Finset (Fin 6)) * gen ℝ (0 : Fin 6) =
      blade ℝ ({0, 1} : Finset (Fin 6)) := by
    rw [← blade_singleton, blade_mul_blade]
    congr 1; decide
  have h01_3 : blade ℝ ({0, 1} : Finset (Fin 6)) * gen ℝ (3 : Fin 6) =
      blade ℝ ({0, 1, 3} : Finset (Fin 6)) := by
    rw [← blade_singleton, blade_mul_blade]
    rfl
  have h2_0 : gen ℝ (2 : Fin 6) * gen ℝ (0 : Fin 6) =
      blade ℝ ({0, 2} : Finset (Fin 6)) := by
    rw [← blade_singleton, ← blade_singleton, blade_mul_blade]
    congr 1; decide
  have h2_3 : gen ℝ (2 : Fin 6) * gen ℝ (3 : Fin 6) =
      blade ℝ ({2, 3} : Finset (Fin 6)) := by
    rw [← blade_singleton, ← blade_singleton, blade_mul_blade]
    rfl
  calc
    (3 • blade ℝ ({0, 1} : Finset (Fin 6)) + gen ℝ (2 : Fin 6)) *
        (gen ℝ (0 : Fin 6) - 2 • gen ℝ (3 : Fin 6))
        = 3 • (blade ℝ ({0, 1} : Finset (Fin 6)) * gen ℝ (0 : Fin 6)) -
            6 • (blade ℝ ({0, 1} : Finset (Fin 6)) * gen ℝ (3 : Fin 6)) +
            gen ℝ (2 : Fin 6) * gen ℝ (0 : Fin 6) -
            2 • (gen ℝ (2 : Fin 6) * gen ℝ (3 : Fin 6)) := by
          simp only [nsmul_eq_mul]
          ring
    _ = 3 • blade ℝ ({0, 1} : Finset (Fin 6)) -
          6 • blade ℝ ({0, 1, 3} : Finset (Fin 6)) +
          blade ℝ ({0, 2} : Finset (Fin 6)) -
          2 • blade ℝ ({2, 3} : Finset (Fin 6)) := by
        rw [h01_0, h01_3, h2_0, h2_3]

end CommRing

end IdemCliffordAlgebra

namespace ZeonAlgebra

section TensorBasis

variable {R ι κ : Type*} [CommSemiring R]

/-- Canonical tensor-product blade basis of `ZeonAlgebra R ι ⊗[R] IdemCliffordAlgebra R κ`. -/
def idemTensorBasis (R' ι' κ' : Type*) [CommSemiring R'] :
    Module.Basis (Finset ι' × Finset κ') R' (ZeonAlgebra R' ι' ⊗[R'] IdemCliffordAlgebra R' κ') :=
  (ZeonAlgebra.bladeBasis R' ι').tensorProduct (IdemCliffordAlgebra.bladeBasis R' κ')

@[simp]
theorem idemTensorBasis_apply (I : Finset ι) (J : Finset κ) :
    idemTensorBasis R ι κ (I, J) =
      ZeonAlgebra.blade R I ⊗ₜ[R] IdemCliffordAlgebra.blade R J := by
  simp [idemTensorBasis]

@[simp]
theorem idemTensorBasis_repr_tmul (z : ZeonAlgebra R ι) (w : IdemCliffordAlgebra R κ)
    (I : Finset ι) (J : Finset κ) :
    (idemTensorBasis R ι κ).repr (z ⊗ₜ[R] w) (I, J) = z.coeff I * w.coeff J := by
  simp [idemTensorBasis, mul_comm]

/-- Pure-tensor blade multiplication rule in `ZeonAlgebra R ι ⊗[R] IdemCliffordAlgebra R κ`. -/
theorem blade_tmul_idem_blade_mul [DecidableEq ι] [DecidableEq κ]
    (I₁ I₂ : Finset ι) (J₁ J₂ : Finset κ) :
    (ZeonAlgebra.blade R I₁ ⊗ₜ[R] IdemCliffordAlgebra.blade R J₁) *
        (ZeonAlgebra.blade R I₂ ⊗ₜ[R] IdemCliffordAlgebra.blade R J₂) =
      if Disjoint I₁ I₂ then
        ZeonAlgebra.blade R (I₁ ∪ I₂) ⊗ₜ[R] IdemCliffordAlgebra.blade R (J₁ ∪ J₂)
      else 0 := by
  by_cases h : Disjoint I₁ I₂ <;> simp [h]

end TensorBasis

end ZeonAlgebra

namespace GenZeonAlgebra

section TensorBasis

variable {R ι κ : Type*} [CommRing R] {s : ι → ℕ}

/-- Canonical tensor-product basis of `GenZeonAlgebra R s ⊗[R] IdemCliffordAlgebra R κ` when
`∀ i, 0 < s i`. -/
def idemTensorBasis (R' : Type*) [CommRing R'] {ι' κ' : Type*} {s' : ι' → ℕ}
    (hs : ∀ i, 0 < s' i) :
    Module.Basis (GenZeonAlgebra.TruncExp s' × Finset κ') R'
      (GenZeonAlgebra R' s' ⊗[R'] IdemCliffordAlgebra R' κ') :=
  (GenZeonAlgebra.basis R' hs).tensorProduct (IdemCliffordAlgebra.bladeBasis R' κ')

@[simp]
theorem idemTensorBasis_apply (hs : ∀ i, 0 < s i)
    (a : GenZeonAlgebra.TruncExp s) (J : Finset κ) :
    idemTensorBasis (κ' := κ) R hs (a, J) =
      GenZeonAlgebra.monomial R s a.1 ⊗ₜ[R] IdemCliffordAlgebra.blade R J := by
  simp [idemTensorBasis]

@[simp]
theorem idemTensorBasis_repr_tmul (hs : ∀ i, 0 < s i)
    (z : GenZeonAlgebra R s) (w : IdemCliffordAlgebra R κ)
    (a : GenZeonAlgebra.TruncExp s) (J : Finset κ) :
    (idemTensorBasis (κ' := κ) R hs).repr (z ⊗ₜ[R] w) (a, J) =
      (GenZeonAlgebra.basis R hs).repr z a * w.coeff J := by
  simp [idemTensorBasis, mul_comm]

/-- Pure-tensor monomial-blade multiplication rule in
`GenZeonAlgebra R s ⊗[R] IdemCliffordAlgebra R κ`. -/
theorem monomial_tmul_idem_blade_mul [DecidableEq κ] (a b : ι →₀ ℕ)
    [Decidable (∀ i, a i + b i < s i)] (J₁ J₂ : Finset κ) :
    (GenZeonAlgebra.monomial R s a ⊗ₜ[R] IdemCliffordAlgebra.blade R J₁) *
        (GenZeonAlgebra.monomial R s b ⊗ₜ[R] IdemCliffordAlgebra.blade R J₂) =
      if ∀ i, a i + b i < s i then
        GenZeonAlgebra.monomial R s (a + b) ⊗ₜ[R] IdemCliffordAlgebra.blade R (J₁ ∪ J₂)
      else 0 := by
  by_cases h : ∀ i, a i + b i < s i <;> simp [h]

end TensorBasis

end GenZeonAlgebra

end PaperLib
