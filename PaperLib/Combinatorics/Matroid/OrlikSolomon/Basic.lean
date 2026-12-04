/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Matroid.Rank
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-!
# Orlik–Solomon Algebra: Boundary Complex, Homotopy, and Vanishing

Constructs the graded exterior boundary derivation $\partial$, ordered exterior products
`PaperLib.Matroid.extProd`, degree-$r$ exterior pieces `PaperLib.Matroid.extGrade`,
Orlik–Solomon relation submodules `PaperLib.Matroid.osRel`, quotient pieces
`PaperLib.Matroid.OSPiece`, boundary differentials `PaperLib.Matroid.osBoundary`, and contracting
homotopies `PaperLib.Matroid.osHomotopy` of a matroid `M : Matroid α` over a commutative ring `k`.

## Main definitions

- `PaperLib.Matroid.extParity`, `PaperLib.Matroid.boundaryMatrixHom`,
  `PaperLib.Matroid.extBoundary`, `PaperLib.Matroid.augLinear`, `PaperLib.Matroid.extProd`:
  parity automorphism, graded boundary derivation $\partial$, and ordered exterior products on
  `ExteriorAlgebra k V`.
- `PaperLib.Matroid.extGrade`, `PaperLib.Matroid.osGen`, `PaperLib.Matroid.osRel`,
  `PaperLib.Matroid.OSPiece`, `PaperLib.Matroid.osMapOfLinearMap`,
  `PaperLib.Matroid.osBoundary`, `PaperLib.Matroid.osHomotopy`: degree-`r` exterior pieces,
  Orlik–Solomon relation submodules, quotient pieces $\mathrm{OS}_{M,r}$, induced boundary maps,
  and contracting homotopies.
- `PaperLib.Matroid.osPieceZeroEquiv`, `PaperLib.Matroid.osPieceFreeOnEquiv`: canonical linear
  equivalences in degree `0` for loopless matroids and on free matroids.

## Main results

- `PaperLib.Matroid.extBoundary_mul`, `PaperLib.Matroid.extBoundary_comp_extBoundary`,
  `PaperLib.Matroid.extBoundary_homotopy`, `PaperLib.Matroid.extBoundary_extProd`: graded
  Leibniz rule, square-zero identity, contracting homotopy, and explicit alternating formula.
- `PaperLib.Matroid.range_osBoundary_eq_ker`, `PaperLib.Matroid.surjective_osBoundary_zero`:
  exactness of the augmented Orlik–Solomon complex whenever `M.E.Nonempty`.
- `PaperLib.Matroid.extProd_mem_osRel_of_not_indep`,
  `PaperLib.Matroid.subsingleton_osPiece_of_rank_lt`, `PaperLib.Matroid.finrank_osPiece_freeOn`:
  vanishing of dependent tuples, high-degree vanishing above `M.rank`, and Boolean matroid
  dimensions.

## References

- P. Orlik and L. Solomon, *Combinatorics and topology of complements of hyperplanes*,
  Invent. Math. 56 (1980), 167–189, DOI `10.1007/BF01392549`.
- P. Orlik and H. Terao, *Arrangements of Hyperplanes*, Grundlehren Math. Wiss. 300,
  Springer, 1992, DOI `10.1007/978-3-662-02772-1`.
- J. G. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011,
  DOI `10.1093/acprof:oso/9780198566946.001.0001`.
-/

public section

open Set Function
open scoped BigOperators

namespace PaperLib.Matroid

open _root_.Matroid

/-! ### 1. Graded Exterior Algebra and Boundary Derivation -/

section BoundaryDerivation

/-- Parity algebra automorphism `x ↦ (-1)^deg x` on `ExteriorAlgebra k V`. -/
def extParity (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] :
    ExteriorAlgebra k V →ₐ[k] ExteriorAlgebra k V := ExteriorAlgebra.map (-LinearMap.id)

/-- Unfolded definition of `PaperLib.Matroid.extParity`. -/
theorem extParity_def (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] :
    extParity k V = ExteriorAlgebra.map (-LinearMap.id) := by rfl

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- Action of `extParity` on generators `ExteriorAlgebra.ι k v`. -/
@[simp, grind =] theorem extParity_ι (v : V) :
    extParity k V (ExteriorAlgebra.ι k v) = - ExteriorAlgebra.ι k v := by simp [extParity]

/-- `extParity` is an involution on `ExteriorAlgebra k V`. -/
@[simp] theorem extParity_comp_extParity (x : ExteriorAlgebra k V) :
    extParity k V (extParity k V x) = x := by
  induction x using ExteriorAlgebra.induction <;> simp [*]

/-- `extParity` commutes with `ExteriorAlgebra.map f`. -/
theorem extParity_map {W' : Type*} [AddCommGroup W'] [Module k W']
    (f : V →ₗ[k] W') (x : ExteriorAlgebra k V) :
    extParity k W' (ExteriorAlgebra.map f x) = ExteriorAlgebra.map f (extParity k V x) := by
  induction x using ExteriorAlgebra.induction <;> simp [*]

/-- Upper-triangular `2 × 2` algebra lift encoding both `extParity` and `extBoundary`. -/
def boundaryMatrixHom (φ : V →ₗ[k] k) :
    ExteriorAlgebra k V →ₐ[k] Matrix (Fin 2) (Fin 2) (ExteriorAlgebra k V) :=
  ExteriorAlgebra.lift k
    ⟨{ toFun := fun v ↦ Matrix.of fun i j : Fin 2 ↦ match i, j with
         | 0, 0 => - ExteriorAlgebra.ι k v
         | 0, 1 => algebraMap k (ExteriorAlgebra k V) (φ v)
         | 1, 0 => 0
         | 1, 1 => ExteriorAlgebra.ι k v
       map_add' := fun u v ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [map_add, add_comm]
       map_smul' := fun c v ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [Algebra.smul_def] },
     fun v ↦ by
       ext i j; fin_cases i <;> fin_cases j <;>
         simp [Matrix.mul_apply, Fin.sum_univ_two, Algebra.commutes]⟩

private theorem boundaryMatrixHom_entries (φ : V →ₗ[k] k) (x : ExteriorAlgebra k V) :
    boundaryMatrixHom φ x 0 0 = extParity k V x ∧
    boundaryMatrixHom φ x 1 0 = 0 ∧ boundaryMatrixHom φ x 1 1 = x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply]
  | ι v => simp [boundaryMatrixHom]
  | mul a b ha hb =>
    simp only [map_mul, Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2.1, ha.2.2,
      hb.1, hb.2.1, hb.2.2, mul_zero, zero_mul, add_zero, zero_add, and_self]
  | add a b ha hb => simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]

/-- Graded boundary derivation `∂` on `ExteriorAlgebra k V` associated to `φ : V →ₗ[k] k`. -/
def extBoundary (φ : V →ₗ[k] k) : ExteriorAlgebra k V →ₗ[k] ExteriorAlgebra k V where
  toFun x := boundaryMatrixHom φ x 0 1
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- Unfolded definition of `PaperLib.Matroid.extBoundary`. -/
theorem extBoundary_def (φ : V →ₗ[k] k) (x : ExteriorAlgebra k V) :
    extBoundary φ x = boundaryMatrixHom φ x 0 1 := by rfl

/-- On generators `ExteriorAlgebra.ι k v`, `extBoundary φ` evaluates to `φ v • 1`. -/
@[simp, grind =] theorem extBoundary_ι (φ : V →ₗ[k] k) (v : V) :
    extBoundary φ (ExteriorAlgebra.ι k v) = algebraMap k (ExteriorAlgebra k V) (φ v) := by
  simp [extBoundary, boundaryMatrixHom]

/-- `extBoundary φ` vanishes on scalars `algebraMap k _ c`. -/
@[simp] theorem extBoundary_algebraMap (φ : V →ₗ[k] k) (c : k) :
    extBoundary φ (algebraMap k (ExteriorAlgebra k V) c) = 0 := by
  simp [extBoundary, Algebra.algebraMap_eq_smul_one]

/-- `extBoundary φ` vanishes on `1`. -/
@[simp] theorem extBoundary_one (φ : V →ₗ[k] k) : extBoundary φ 1 = 0 := by
  simpa using extBoundary_algebraMap φ 1

/-- Graded Leibniz rule for `extBoundary φ`: `∂(x * y) = ∂(x) * y + extParity(x) * ∂(y)`. -/
theorem extBoundary_mul (φ : V →ₗ[k] k) (x y : ExteriorAlgebra k V) :
    extBoundary φ (x * y) = extBoundary φ x * y + extParity k V x * extBoundary φ y := by
  have hx := boundaryMatrixHom_entries φ x; have hy := boundaryMatrixHom_entries φ y
  change boundaryMatrixHom φ (x * y) 0 1 = _
  rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, hx.1, hy.2.2, add_comm]; rfl

/-- `extParity` anticommutes with `extBoundary φ`. -/
theorem extParity_extBoundary (φ : V →ₗ[k] k) (x : ExteriorAlgebra k V) :
    extParity k V (extBoundary φ x) = - extBoundary φ (extParity k V x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι v => simp
  | mul a b ha hb =>
    simp only [extBoundary_mul, map_add, map_mul, ha, hb, extParity_comp_extParity, neg_add,
      neg_mul, mul_neg]
  | add a b ha hb => simp only [map_add, ha, hb, neg_add]

/-- Square-zero identity `∂ ∘ ∂ = 0` for `extBoundary φ`. -/
@[simp] theorem extBoundary_comp_extBoundary (φ : V →ₗ[k] k) (x : ExteriorAlgebra k V) :
    extBoundary φ (extBoundary φ x) = 0 := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι v => simp
  | mul a b ha hb =>
    rw [extBoundary_mul, map_add, extBoundary_mul, extBoundary_mul, ha, hb, zero_mul, mul_zero,
      zero_add, add_zero, extParity_extBoundary, neg_mul, neg_add_cancel]
  | add a b ha hb => simp [ha, hb]

/-- Contracting homotopy identity `∂(ι v * x) + ι v * ∂(x) = x` whenever `φ v = 1`. -/
theorem extBoundary_homotopy (φ : V →ₗ[k] k) {v : V} (hv : φ v = 1) (x : ExteriorAlgebra k V) :
    extBoundary φ (ExteriorAlgebra.ι k v * x) + ExteriorAlgebra.ι k v * extBoundary φ x = x := by
  rw [extBoundary_mul, extBoundary_ι, hv, map_one, one_mul, extParity_ι, neg_mul,
    add_assoc, neg_add_cancel, add_zero]

/-- Functoriality of `extBoundary` under linear maps commuting with the augmentation form. -/
theorem extBoundary_map {W' : Type*} [AddCommGroup W'] [Module k W']
    (φ : V →ₗ[k] k) (ψ : W' →ₗ[k] k) (f : V →ₗ[k] W') (hψ : ψ.comp f = φ)
    (x : ExteriorAlgebra k V) :
    extBoundary ψ (ExteriorAlgebra.map f x) = ExteriorAlgebra.map f (extBoundary φ x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι v => simp [← DFunLike.congr_fun hψ v]
  | mul a b ha hb => simp [extBoundary_mul, ha, hb, extParity_map]
  | add a b ha hb => simp [ha, hb]

end BoundaryDerivation

section AugmentationAndProd

variable (k E : Type*) [CommRing k]

/-- Augmentation linear functional `v ↦ ∑ e, v e` on `E →₀ k`. -/
noncomputable def augLinear : (E →₀ k) →ₗ[k] k := Finsupp.lsum k (fun _ : E ↦ LinearMap.id)

/-- Unfolded definition of `PaperLib.Matroid.augLinear`. -/
theorem augLinear_def : augLinear k E = Finsupp.lsum k (fun _ : E ↦ LinearMap.id) := by rfl

/-- Evaluation of `augLinear k E` on a point mass `Finsupp.single e c`. -/
@[simp, grind =] theorem augLinear_single (e : E) (c : k) :
    augLinear k E (Finsupp.single e c) = c := by simp [augLinear]

/-- `augLinear` is preserved under pushforward `Finsupp.lmapDomain`. -/
@[simp] theorem augLinear_comp_lmapDomain {E' : Type*} (f : E → E') :
    (augLinear k E').comp (Finsupp.lmapDomain k k f) = augLinear k E := by ext e; simp

variable {k E}

/-- Ordered `n`-fold exterior product `ι(e_{f 0}) * ... * ι(e_{f (n-1)})`. -/
noncomputable def extProd (n : ℕ) (f : Fin n → E) : ExteriorAlgebra k (E →₀ k) :=
  ExteriorAlgebra.ιMulti k n (fun i ↦ Finsupp.single (f i) 1)

/-- Unfolded definition of `PaperLib.Matroid.extProd`. -/
theorem extProd_def (n : ℕ) (f : Fin n → E) :
    extProd (k := k) n f = ExteriorAlgebra.ιMulti k n (fun i ↦ Finsupp.single (f i) 1) := by rfl

/-- The empty exterior product `extProd 0 f` equals `1`. -/
@[simp] theorem extProd_zero (f : Fin 0 → E) : extProd (k := k) 0 f = 1 :=
  ExteriorAlgebra.ιMulti_zero_apply _

/-- Recursive expansion of `extProd (n + 1) f`. -/
theorem extProd_succ {n : ℕ} (f : Fin (n + 1) → E) :
    extProd (k := k) (n + 1) f =
      ExteriorAlgebra.ι k (Finsupp.single (f 0) 1) * extProd (k := k) n (f ∘ Fin.succ) :=
  ExteriorAlgebra.ιMulti_succ_apply _

/-- Concatenation of `extProd` along `Fin.append`. -/
theorem extProd_mul {m n : ℕ} (f : Fin m → E) (g : Fin n → E) :
    extProd (k := k) m f * extProd (k := k) n g = extProd (k := k) (m + n) (Fin.append f g) := by
  rw [extProd, extProd, extProd, ExteriorAlgebra.ιMulti_mul_ιMulti]
  congr 1; ext i; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp

/-- Reindexing `extProd n f` by a permutation `σ` scales by `Equiv.Perm.sign σ`. -/
theorem extProd_perm {n : ℕ} (f : Fin n → E) (σ : Equiv.Perm (Fin n)) :
    extProd (k := k) n (f ∘ σ) = (Equiv.Perm.sign σ : ℤˣ) • extProd (k := k) n f :=
  (ExteriorAlgebra.ιMulti k n).map_perm (fun i ↦ Finsupp.single (f i) 1) σ

/-- An exterior product `extProd n f` vanishes whenever `f` fails to be injective. -/
theorem extProd_eq_zero_of_not_inj {n : ℕ} {f : Fin n → E} (hf : ¬ Function.Injective f) :
    extProd (k := k) n f = 0 :=
  ExteriorAlgebra.ιMulti_eq_zero_of_not_inj fun h ↦
    hf fun _ _ hij ↦ h (congrArg (fun a : E ↦ Finsupp.single a (1 : k)) hij)

/-- `extParity` acts on `extProd n f` by `(-1 : k) ^ n`. -/
@[simp] theorem extParity_extProd (n : ℕ) (f : Fin n → E) :
    extParity k (E →₀ k) (extProd (k := k) n f) = (-1 : k) ^ n • extProd (k := k) n f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [extProd_succ, map_mul, extParity_ι, ih, neg_mul, mul_smul_comm, ← extProd_succ,
      pow_succ', neg_one_mul, neg_smul]

/-- Explicit alternating sum formula for `extBoundary (augLinear k E) (extProd (n + 1) f)`. -/
theorem extBoundary_extProd (n : ℕ) (f : Fin (n + 1) → E) :
    extBoundary (augLinear k E) (extProd (k := k) (n + 1) f) =
      ∑ i : Fin (n + 1), (-1 : k) ^ (i : ℕ) • extProd (k := k) n (f ∘ Fin.succAbove i) := by
  induction n with
  | zero => rw [Fin.sum_univ_one]; simp [extProd_succ]
  | succ n ih =>
    rw [extProd_succ, extBoundary_mul, extBoundary_ι, augLinear_single, map_one, one_mul,
      extParity_ι, ih, neg_mul, Finset.mul_sum]
    conv_rhs => rw [Fin.sum_univ_succ]
    congr 1
    · simp [Fin.succAbove_zero]
    · rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj0 : j.succ.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos j)
      have htail : (f ∘ j.succ.succAbove) ∘ Fin.succ = (f ∘ Fin.succ) ∘ j.succAbove := by
        ext m; apply congrArg f; apply Fin.ext
        simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> simp only [Fin.val_succ, Fin.val_castSucc] <;> omega
      have hcons : extProd (k := k) (n + 1) (f ∘ j.succ.succAbove) =
          ExteriorAlgebra.ι k (Finsupp.single (f 0) 1) *
            extProd (k := k) n ((f ∘ Fin.succ) ∘ j.succAbove) := by
        rw [extProd_succ (f ∘ j.succ.succAbove), Function.comp_apply, hj0, htail]
      rw [mul_smul_comm, ← hcons, Fin.val_succ, pow_succ', neg_one_mul, neg_smul]

end AugmentationAndProd

/-! ### 2. Orlik–Solomon Algebra Pieces, Boundary Complex, and Homotopy -/

section OSPieceSection

variable (k : Type*) [CommRing k] {α : Type*} (M : Matroid α)

/-- Degree-`r` homogeneous piece of `ExteriorAlgebra k (M.E →₀ k)`, spanned by `extProd r f`. -/
@[expose] noncomputable def extGrade (r : ℕ) : Submodule k (ExteriorAlgebra k (M.E →₀ k)) :=
  Submodule.span k (Set.range (extProd (k := k) r (E := M.E)))

/-- Unfolded definition of `PaperLib.Matroid.extGrade`. -/
theorem extGrade_def (r : ℕ) :
    extGrade k M r = Submodule.span k (Set.range (extProd (k := k) r (E := M.E))) := by rfl

/-- Every `extProd r f` belongs to `extGrade k M r`. -/
@[simp] theorem extProd_mem_extGrade {r : ℕ} (f : Fin r → M.E) :
    extProd (k := k) r f ∈ extGrade k M r := Submodule.subset_span ⟨f, rfl⟩

/-- `extGrade k M r` coincides with Mathlib's `r`-th exterior power `⋀[k]^r (M.E →₀ k)`. -/
theorem extGrade_eq_exteriorPower (r : ℕ) :
    extGrade k M r = ExteriorAlgebra.exteriorPower k r (M.E →₀ k) := by
  have htop : Submodule.span k (Set.range fun e : M.E ↦ Finsupp.single e (1 : k)) = ⊤ := by
    rw [eq_top_iff]; intro v _
    refine Finsupp.induction v (Submodule.zero_mem _) fun a b g _ _ hg ↦ ?_
    have hs : Finsupp.single a b = b • Finsupp.single a (1 : k) := by simp
    rw [hs]; exact Submodule.add_mem _ (Submodule.smul_mem _ b (Submodule.subset_span ⟨a, rfl⟩)) hg
  rw [← exteriorPower.ιMulti_span_fixedDegree_of_span_eq_top k r (M.E →₀ k) htop, extGrade]
  congr 1; ext x; simp only [Set.mem_range, Set.mem_image]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨fun i ↦ Finsupp.single (f i) 1, fun _ ⟨i, h⟩ ↦ h ▸ ⟨f i, rfl⟩, hf⟩,
    fun ⟨v, hv, hx⟩ ↦ ?_⟩
  choose f hf using fun i ↦ hv ⟨i, rfl⟩
  exact ⟨f, by simpa [extProd, funext hf] using hx⟩

/-- When `M` is a finite matroid, each exterior piece `extGrade k M r` is module-finite over `k`. -/
instance instModuleFiniteExtGrade [M.Finite] (r : ℕ) : Module.Finite k (extGrade k M r) := by
  have : Finite M.E := M.ground_finite.to_subtype
  have : Module.Finite k (M.E →₀ k) := Module.Finite.of_basis Finsupp.basisSingleOne
  rw [extGrade_eq_exteriorPower]; infer_instance

/-- The boundary derivation `∂` maps `extGrade k M (r + 1)` into `extGrade k M r`. -/
theorem extBoundary_mem_extGrade {r : ℕ} {x : ExteriorAlgebra k (M.E →₀ k)}
    (hx : x ∈ extGrade k M (r + 1)) : extBoundary (augLinear k M.E) x ∈ extGrade k M r := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨f, rfl⟩; rw [extBoundary_extProd]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (extProd_mem_extGrade k M (f ∘ Fin.succAbove i))
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- Left multiplication by `ι(e_a)` maps `extGrade k M r` into `extGrade k M (r + 1)`. -/
theorem ι_single_mul_mem_extGrade (a : M.E) {r : ℕ} {x : ExteriorAlgebra k (M.E →₀ k)}
    (hx : x ∈ extGrade k M r) :
    ExteriorAlgebra.ι k (Finsupp.single a 1) * x ∈ extGrade k M (r + 1) := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨f, rfl⟩
    have hcons : ExteriorAlgebra.ι k (Finsupp.single a 1) * extProd (k := k) r f =
        extProd (k := k) (r + 1) (Fin.cons a f) := by
      simpa using (extProd_succ (k := k) (Fin.cons a f)).symm
    rw [hcons]; exact extProd_mem_extGrade k M _
  | zero => simp
  | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul c _ _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha

/-- Circuit-boundary generator `∂(extProd (c + 1) f) * extProd s g` in `extGrade k M r`. -/
noncomputable def osGen {c s r : ℕ} (hcs : c + s = r) (f : Fin (c + 1) → M.E) (g : Fin s → M.E) :
    extGrade k M r :=
  ⟨extBoundary (augLinear k M.E) (extProd (k := k) (c + 1) f) * extProd (k := k) s g, by
    subst hcs; rw [extBoundary_extProd, Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [smul_mul_assoc, extProd_mul]; exact Submodule.smul_mem _ _ (extProd_mem_extGrade k M _)⟩

/-- Unfolded definition of `PaperLib.Matroid.osGen`. -/
theorem osGen_def {c s r : ℕ} (hcs : c + s = r) (f : Fin (c + 1) → M.E) (g : Fin s → M.E) :
    (osGen k M hcs f g : ExteriorAlgebra k (M.E →₀ k)) =
      extBoundary (augLinear k M.E) (extProd (k := k) (c + 1) f) * extProd (k := k) s g := by rfl

/-- Orlik–Solomon relation submodule in degree `r`, spanned by `∂(e_C) * e_S`. -/
@[expose] noncomputable def osRel (r : ℕ) : Submodule k (extGrade k M r) :=
  Submodule.span k {x : extGrade k M r | ∃ (c s : ℕ) (hcs : c + s = r)
    (f : Fin (c + 1) → M.E) (g : Fin s → M.E),
    Function.Injective f ∧ M.IsCircuit (Set.range (Subtype.val ∘ f)) ∧ x = osGen k M hcs f g}

/-- Unfolded definition of `PaperLib.Matroid.osRel`. -/
theorem osRel_def (r : ℕ) :
    osRel k M r = Submodule.span k {x : extGrade k M r | ∃ (c s : ℕ) (hcs : c + s = r)
      (f : Fin (c + 1) → M.E) (g : Fin s → M.E),
      Function.Injective f ∧ M.IsCircuit (Set.range (Subtype.val ∘ f)) ∧
        x = osGen k M hcs f g} := by
  rfl

/-- Every generator `osGen k M hcs f g` attached to an injective circuit enumeration `f`
lies in `osRel k M r`. -/
theorem osGen_mem_osRel {c s r : ℕ} (hcs : c + s = r) (f : Fin (c + 1) → M.E) (g : Fin s → M.E)
    (hf : Function.Injective f) (hC : M.IsCircuit (Set.range (Subtype.val ∘ f))) :
    osGen k M hcs f g ∈ osRel k M r := Submodule.subset_span ⟨c, s, hcs, f, g, hf, hC, rfl⟩

/-- Degree-`r` piece `(extGrade k M r) ⧸ (osRel k M r)` of the Orlik–Solomon algebra. -/
abbrev OSPiece (r : ℕ) : Type _ := (extGrade k M r) ⧸ (osRel k M r)

/-- When `M` is a finite matroid, each Orlik–Solomon piece `OSPiece k M r` is module-finite. -/
instance instModuleFiniteOSPiece [M.Finite] (r : ℕ) : Module.Finite k (OSPiece k M r) :=
  Module.Finite.quotient k (osRel k M r)

end OSPieceSection

section OSFunctorialHelpers

variable {k : Type*} [CommRing k]

/-- Quotient equality in `OSPiece k M r` from equality in `ExteriorAlgebra k (M.E →₀ k)`. -/
theorem osPiece_mk_eq {α : Type*} {M : Matroid α} {r : ℕ}
    {x y : extGrade k M r} (h : (x : ExteriorAlgebra k (M.E →₀ k)) = y) :
    (Submodule.Quotient.mk x : OSPiece k M r) = Submodule.Quotient.mk y :=
  congrArg Submodule.Quotient.mk (Subtype.ext h)

/-- Induction principle on `OSPiece k M r` reducing to `extProd r f` generators. -/
theorem osPiece_span_induction {α : Type*} (M : Matroid α) (r : ℕ)
    {P : OSPiece k M r → Prop}
    (hgen : ∀ f : Fin r → M.E,
      P (Submodule.Quotient.mk ⟨extProd (k := k) r f, extProd_mem_extGrade k M f⟩))
    (h0 : P 0) (hadd : ∀ a b : OSPiece k M r, P a → P b → P (a + b))
    (hsmul : ∀ (c : k) (a : OSPiece k M r), P a → P (c • a)) (x : OSPiece k M r) : P x := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction hu using Submodule.span_induction with
  | mem _ h => rcases h with ⟨f, rfl⟩; exact hgen f
  | zero => exact h0
  | add u v hu hv ihu ihv =>
    change P (Submodule.Quotient.mk (⟨u, hu⟩ + ⟨v, hv⟩))
    rw [Submodule.Quotient.mk_add]; exact hadd _ _ ihu ihv
  | smul c u hu ihu =>
    change P (Submodule.Quotient.mk (c • ⟨u, hu⟩))
    rw [Submodule.Quotient.mk_smul]; exact hsmul c _ ihu

/-- A linear map sending every `extProd r₁ f` into `extGrade k M₂ r₂` sends `extGrade k M₁ r₁`
into `extGrade k M₂ r₂`. -/
theorem map_mem_extGrade {E₁ E₂ : Type*} {M₁ : Matroid E₁} {M₂ : Matroid E₂}
    (Φ : ExteriorAlgebra k (M₁.E →₀ k) →ₗ[k] ExteriorAlgebra k (M₂.E →₀ k)) {r₁ r₂ : ℕ}
    (hgrade : ∀ f : Fin r₁ → M₁.E, Φ (extProd (k := k) r₁ f) ∈ extGrade k M₂ r₂)
    {x : ExteriorAlgebra k (M₁.E →₀ k)} (hx : x ∈ extGrade k M₁ r₁) : Φ x ∈ extGrade k M₂ r₂ := by
  induction hx using Submodule.span_induction with
  | mem _ h => rcases h with ⟨f, rfl⟩; exact hgrade f
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- Functoriality builder for linear maps between Orlik–Solomon pieces induced by
degree-sending linear maps on ambient exterior algebras. -/
noncomputable def osMapOfLinearMap {E₁ E₂ : Type*} {M₁ : Matroid E₁} {M₂ : Matroid E₂}
    (Φ : ExteriorAlgebra k (M₁.E →₀ k) →ₗ[k] ExteriorAlgebra k (M₂.E →₀ k)) {r₁ r₂ : ℕ}
    (hgrade : ∀ f : Fin r₁ → M₁.E, Φ (extProd (k := k) r₁ f) ∈ extGrade k M₂ r₂)
    (hgen : ∀ (c s : ℕ) (hcs : c + s = r₁) (f : Fin (c + 1) → M₁.E) (g : Fin s → M₁.E),
      Function.Injective f → M₁.IsCircuit (Set.range (Subtype.val ∘ f)) →
      ∃ z ∈ osRel k M₂ r₂, (z : ExteriorAlgebra k (M₂.E →₀ k)) = Φ (osGen k M₁ hcs f g).1) :
    OSPiece k M₁ r₁ →ₗ[k] OSPiece k M₂ r₂ :=
  let L : extGrade k M₁ r₁ →ₗ[k] extGrade k M₂ r₂ :=
    { toFun := fun x ↦ ⟨Φ x.1, map_mem_extGrade Φ hgrade x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add Φ x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul Φ c x.1) }
  Submodule.mapQ (osRel k M₁ r₁) (osRel k M₂ r₂) L <|
    Submodule.span_le.mpr <| by
      rintro _ ⟨c, s, hcs, f, g, hf, hC, rfl⟩
      obtain ⟨z, hz, heq⟩ := hgen c s hcs f g hf hC
      change L (osGen k M₁ hcs f g) ∈ osRel k M₂ r₂
      exact (Subtype.ext heq.symm : L (osGen k M₁ hcs f g) = z) ▸ hz

/-- Evaluation of `osMapOfLinearMap` on a quotient representative. -/
@[simp, grind =] theorem osMapOfLinearMap_apply_mk {E₁ E₂ : Type*} {M₁ : Matroid E₁}
    {M₂ : Matroid E₂}
    (Φ : ExteriorAlgebra k (M₁.E →₀ k) →ₗ[k] ExteriorAlgebra k (M₂.E →₀ k)) {r₁ r₂ : ℕ}
    (hgrade : ∀ f : Fin r₁ → M₁.E, Φ (extProd (k := k) r₁ f) ∈ extGrade k M₂ r₂)
    (hgen) (x : extGrade k M₁ r₁) :
    osMapOfLinearMap Φ hgrade hgen (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨Φ x.1, map_mem_extGrade Φ hgrade x.2⟩ := by rfl

end OSFunctorialHelpers

section OSComplex

variable (k : Type*) [CommRing k] {α : Type*} (M : Matroid α)

/-- Induced boundary differential `osBoundary k M r : OSPiece k M (r + 1) →ₗ[k] OSPiece k M r`. -/
noncomputable def osBoundary (r : ℕ) : OSPiece k M (r + 1) →ₗ[k] OSPiece k M r :=
  osMapOfLinearMap (extBoundary (augLinear k M.E))
    (fun f ↦ extBoundary_mem_extGrade k M (extProd_mem_extGrade k M f))
    fun c s hcs f g hf hC ↦ by
      cases s with
      | zero =>
        obtain rfl := Subsingleton.elim g Fin.elim0
        exact ⟨0, Submodule.zero_mem _, by simp [osGen_def]⟩
      | succ s' =>
        have hcs' : c + s' = r := by omega
        refine ⟨(-1 : k) ^ c • ∑ j : Fin (s' + 1),
            (-1 : k) ^ (j : ℕ) • osGen k M hcs' f (g ∘ Fin.succAbove j),
          Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦
            Submodule.smul_mem _ _ (osGen_mem_osRel k M hcs' f (g ∘ Fin.succAbove j) hf hC)), ?_⟩
        have hpar : extParity k (M.E →₀ k)
            (extBoundary (augLinear k M.E) (extProd (k := k) (c + 1) f)) =
            (-1 : k) ^ c • extBoundary (augLinear k M.E) (extProd (k := k) (c + 1) f) := by
          rw [extBoundary_extProd, map_sum, Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, extParity_extProd, smul_comm]
        rw [SetLike.val_smul, Submodule.coe_sum]; simp_rw [SetLike.val_smul, osGen_def]
        rw [extBoundary_mul, extBoundary_comp_extBoundary, zero_mul, zero_add, hpar, smul_mul_assoc]
        congr 1; rw [extBoundary_extProd, extBoundary_extProd, Finset.sum_mul]
        simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
          rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc]

/-- Evaluation of `osBoundary k M r` on a quotient representative. -/
@[simp, grind =] theorem osBoundary_apply_mk (r : ℕ) (x : extGrade k M (r + 1)) :
    osBoundary k M r (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        ⟨extBoundary (augLinear k M.E) x.1, extBoundary_mem_extGrade k M x.2⟩ := by rfl

/-- The Orlik–Solomon boundary maps satisfy `osBoundary r ∘ osBoundary (r + 1) = 0`. -/
@[simp] theorem osBoundary_comp_osBoundary (r : ℕ) :
    (osBoundary k M r).comp (osBoundary k M (r + 1)) = 0 := by
  ext x
  change osBoundary k M r (osBoundary k M (r + 1) (Submodule.Quotient.mk x)) =
    Submodule.Quotient.mk 0
  rw [osBoundary_apply_mk, osBoundary_apply_mk]; apply osPiece_mk_eq; simp

/-- Contracting homotopy `osHomotopy k M a r : OSPiece k M r →ₗ[k] OSPiece k M (r + 1)`
induced by left multiplication by `ι(e_a)` for `a : M.E`. -/
noncomputable def osHomotopy (a : M.E) (r : ℕ) : OSPiece k M r →ₗ[k] OSPiece k M (r + 1) :=
  osMapOfLinearMap (LinearMap.mulLeft k (ExteriorAlgebra.ι k (Finsupp.single a 1)))
    (fun f ↦ ι_single_mul_mem_extGrade k M a (extProd_mem_extGrade k M f))
    fun c s hcs f g hf hC ↦ by
      have hcs' : c + (s + 1) = r + 1 := by omega
      refine ⟨(-1 : k) ^ c • osGen k M hcs' f (Fin.cons a g),
        Submodule.smul_mem _ _ (osGen_mem_osRel k M hcs' f (Fin.cons a g) hf hC), ?_⟩
      have hcons : extProd (k := k) (s + 1) (Fin.cons a g) =
          ExteriorAlgebra.ι k (Finsupp.single a 1) * extProd (k := k) s g := by
        simpa using extProd_succ (k := k) (Fin.cons a g)
      rw [LinearMap.mulLeft_apply, SetLike.val_smul, osGen_def, osGen_def, hcons,
        extBoundary_extProd, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcomm : ExteriorAlgebra.ι k (Finsupp.single a 1) *
          extProd (k := k) c (f ∘ Fin.succAbove i) =
          (-1 : k) ^ c • (extProd (k := k) c (f ∘ Fin.succAbove i) *
            ExteriorAlgebra.ι k (Finsupp.single a 1)) := by
        have h := ExteriorAlgebra.ι_mul_ιMulti_anticomm (R := k) (Finsupp.single a (1 : k))
          (fun j ↦ Finsupp.single (f (Fin.succAbove i j)) (1 : k))
        simpa [extProd, Units.smul_def, ← Int.cast_smul_eq_zsmul (R := k)] using h
      symm
      rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, hcomm, smul_mul_assoc,
        smul_comm ((-1 : k) ^ (i : ℕ)), mul_assoc, ← smul_mul_assoc]

/-- Evaluation of `osHomotopy k M a r` on a quotient representative. -/
@[simp, grind =] theorem osHomotopy_apply_mk (a : M.E) (r : ℕ) (x : extGrade k M r) :
    osHomotopy k M a r (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        ⟨ExteriorAlgebra.ι k (Finsupp.single a 1) * x.1, ι_single_mul_mem_extGrade k M a x.2⟩ := by
  rfl

private theorem extBoundary_ι_mul_eq_self_of_mem_zero (a : M.E)
    {x : ExteriorAlgebra k (M.E →₀ k)} (hx : x ∈ extGrade k M 0) :
    extBoundary (augLinear k M.E) (ExteriorAlgebra.ι k (Finsupp.single a 1) * x) = x := by
  induction hx using Submodule.span_induction with
  | mem _ h => rcases h with ⟨f, rfl⟩; simp
  | zero => simp
  | add _ _ _ _ ha hb => rw [mul_add, map_add, ha, hb]
  | smul c _ _ ha => rw [mul_smul_comm, map_smul, ha]

/-- Degree-`0` homotopy identity: `osBoundary 0 ∘ osHomotopy a 0 = id`. -/
theorem osBoundary_comp_osHomotopy_zero (a : M.E) :
    (osBoundary k M 0).comp (osHomotopy k M a 0) = LinearMap.id := by
  ext ⟨x, hx⟩
  change osBoundary k M 0 (osHomotopy k M a 0 (Submodule.Quotient.mk ⟨x, hx⟩)) =
    Submodule.Quotient.mk ⟨x, hx⟩
  rw [osHomotopy_apply_mk, osBoundary_apply_mk]
  exact osPiece_mk_eq (extBoundary_ι_mul_eq_self_of_mem_zero k M a hx)

/-- Higher-degree homotopy identity: `osBoundary (r + 1) ∘ osHomotopy a (r + 1) +
osHomotopy a r ∘ osBoundary r = id`. -/
theorem osBoundary_comp_osHomotopy_succ (a : M.E) (r : ℕ) :
    (osBoundary k M (r + 1)).comp (osHomotopy k M a (r + 1)) +
      (osHomotopy k M a r).comp (osBoundary k M r) = LinearMap.id := by
  ext x
  change osBoundary k M (r + 1) (osHomotopy k M a (r + 1) (Submodule.Quotient.mk x)) +
      osHomotopy k M a r (osBoundary k M r (Submodule.Quotient.mk x)) = Submodule.Quotient.mk x
  rw [osHomotopy_apply_mk, osBoundary_apply_mk, osBoundary_apply_mk, osHomotopy_apply_mk,
    ← Submodule.Quotient.mk_add]
  exact osPiece_mk_eq (extBoundary_homotopy (augLinear k M.E) (augLinear_single k M.E a 1) x.1)

/-- Surjectivity of `osBoundary k M 0` whenever `M.E.Nonempty`. -/
theorem surjective_osBoundary_zero (hne : M.E.Nonempty) : Function.Surjective (osBoundary k M 0) :=
  let ⟨a, ha⟩ := hne
  fun y ↦ ⟨osHomotopy k M ⟨a, ha⟩ 0 y,
    by simpa using DFunLike.congr_fun (osBoundary_comp_osHomotopy_zero k M ⟨a, ha⟩) y⟩

/-- Exactness of the Orlik–Solomon boundary complex at every positive degree `r + 1` whenever
`M.E.Nonempty`: `range (osBoundary (r + 1)) = ker (osBoundary r)`. -/
theorem range_osBoundary_eq_ker (hne : M.E.Nonempty) (r : ℕ) :
    LinearMap.range (osBoundary k M (r + 1)) = LinearMap.ker (osBoundary k M r) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, osBoundary_comp_osBoundary, LinearMap.zero_apply]
  · obtain ⟨a, ha⟩ := hne; intro x hx; rw [LinearMap.mem_ker] at hx
    have hid := DFunLike.congr_fun (osBoundary_comp_osHomotopy_succ k M ⟨a, ha⟩ r) x
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply, hx,
      map_zero, add_zero] at hid
    exact ⟨osHomotopy k M ⟨a, ha⟩ (r + 1) x, hid⟩

private theorem extProd_append_mem_osRel (c s : ℕ) (f : Fin (c + 1) → M.E) (g : Fin s → M.E)
    (hf : Function.Injective f) (hC : M.IsCircuit (Set.range (Subtype.val ∘ f))) :
    (⟨extProd (k := k) (c + 1 + s) (Fin.append f g),
        extProd_mem_extGrade k M _⟩ : extGrade k M (c + 1 + s)) ∈ osRel k M (c + 1 + s) := by
  have hcs' : c + (1 + s) = c + 1 + s := by omega
  let g' : Fin (1 + s) → M.E := Fin.append (fun _ : Fin 1 ↦ f 0) g
  have hval : extProd (k := k) (c + 1 + s) (Fin.append f g) =
      (-1 : k) ^ c • (extBoundary (augLinear k M.E) (extProd (k := k) (c + 1) f) *
        extProd (k := k) (1 + s) g') := by
    have hg' : extProd (k := k) (1 + s) g' =
        ExteriorAlgebra.ι k (Finsupp.single (f 0) 1) * extProd (k := k) s g := by
      have hmul := (extProd_mul (k := k) (fun _ : Fin 1 ↦ f 0) g).symm
      rwa [extProd_succ, extProd_zero, mul_one] at hmul
    rw [← extProd_mul, hg', extBoundary_extProd, Finset.sum_mul]
    have hterm : ∀ i : Fin (c + 1),
        ((-1 : k) ^ (i : ℕ) • extProd (k := k) c (f ∘ Fin.succAbove i)) *
          (ExteriorAlgebra.ι k (Finsupp.single (f 0) 1) * extProd (k := k) s g) =
        if i = 0 then
          (-1 : k) ^ c • (extProd (k := k) (c + 1) f * extProd (k := k) s g)
        else 0 := by
      intro i; rw [← mul_assoc, smul_mul_assoc]
      have hcomm : extProd (k := k) c (f ∘ Fin.succAbove i) *
          ExteriorAlgebra.ι k (Finsupp.single (f 0) 1) =
          (-1 : k) ^ c • (ExteriorAlgebra.ι k (Finsupp.single (f 0) 1) *
            extProd (k := k) c (f ∘ Fin.succAbove i)) := by
        have h := congrArg (((-1 : ℤˣ) ^ c) • ·)
          (ExteriorAlgebra.ι_mul_ιMulti_anticomm (R := k) (Finsupp.single (f 0) (1 : k))
            (fun j ↦ Finsupp.single (f (Fin.succAbove i j)) (1 : k))).symm
        rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at h
        simpa [extProd, Units.smul_def, ← Int.cast_smul_eq_zsmul (R := k)] using h
      rcases eq_or_ne i 0 with rfl | hi
      · simp only [Fin.val_zero, pow_zero, one_smul, ↓reduceIte, hcomm, smul_mul_assoc]
        congr 2; rw [Fin.succAbove_zero, ← extProd_succ f]
      · simp only [hi, ↓reduceIte]; obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hi
        have hcpos : 0 < c := j.pos
        have hcons : ExteriorAlgebra.ι k (Finsupp.single (f 0) 1) *
            extProd (k := k) c (f ∘ Fin.succAbove j.succ) =
            extProd (k := k) (c + 1) (Fin.cons (f 0) (f ∘ Fin.succAbove j.succ)) := by
          simpa using (extProd_succ (k := k) (Fin.cons (f 0) (f ∘ Fin.succAbove j.succ))).symm
        let z0 : Fin c := ⟨0, hcpos⟩
        let fn : Fin (c + 1) → M.E := Fin.cons (f 0) (f ∘ Fin.succAbove j.succ)
        have hnotinj : ¬ Function.Injective fn := fun hinj ↦ Fin.succ_ne_zero z0 (hinj (by
          have hj0 : j.succ.succAbove z0 = 0 :=
            Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos j)
          change fn 0 = fn z0.succ
          simp [fn, hj0])).symm
        rw [hcomm, hcons, extProd_eq_zero_of_not_inj hnotinj, smul_zero, smul_zero, zero_mul]
    rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), Finset.sum_ite_eq' Finset.univ 0,
      ite_eq_left (Finset.mem_univ 0), smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
      one_smul]
  exact (Subtype.ext hval : (⟨extProd (k := k) (c + 1 + s) (Fin.append f g),
      extProd_mem_extGrade k M _⟩ : extGrade k M (c + 1 + s)) =
      (-1 : k) ^ c • osGen k M hcs' f g') ▸
    Submodule.smul_mem _ _ (osGen_mem_osRel k M hcs' f g' hf hC)

/-- Every tuple `f : Fin r → M.E` whose range is dependent in `M` maps to `0` in `OSPiece k M r`. -/
theorem extProd_mem_osRel_of_not_indep [M.Finite] {r : ℕ} (f : Fin r → M.E)
    (hdep : ¬ M.Indep (Set.range (Subtype.val ∘ f))) :
    (⟨extProd (k := k) r f, extProd_mem_extGrade k M f⟩ : extGrade k M r) ∈ osRel k M r := by
  by_cases hinj : Function.Injective f
  · have hsubE : Set.range (Subtype.val ∘ f) ⊆ M.E := by
      rintro _ ⟨i, rfl⟩; exact (f i).2
    have hDep : M.Dep (Set.range (Subtype.val ∘ f)) := (not_indep_iff hsubE).mp hdep
    obtain ⟨C, hCsub, hC⟩ := hDep.exists_isCircuit_subset
    have hCfin : C.Finite := M.set_finite C hC.subset_ground
    obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (ncard_pos hCfin |>.mpr hC.nonempty).ne'
    let eC : Fin (c + 1) ≃ C := (hCfin.equivFinOfCardEq hc).symm
    choose φ hφ using (fun j : Fin (c + 1) ↦ hCsub (eC j).2)
    have hφ_val : ∀ j, (f (φ j) : α) = (eC j).1 := hφ
    have hφ_inj : Function.Injective φ := fun j₁ j₂ hij ↦
      eC.injective (Subtype.ext (by rw [← hφ_val j₁, ← hφ_val j₂, hij]))
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le
      (by simpa using Fintype.card_le_of_injective φ hφ_inj : c + 1 ≤ r)
    let emb : Fin (c + 1) ↪ Fin r := ⟨φ, hφ_inj⟩
    let rest : Fin s ≃ ↥(Set.range emb)ᶜ :=
      (Fintype.equivFinOfCardEq (by
        have hc1 := Fintype.card_compl_set (Set.range emb)
        rw [Fintype.card_range, Fintype.card_fin, Fintype.card_fin] at hc1; omega)).symm
    have hC_range : Set.range (Subtype.val ∘ (f ∘ φ)) = C := by
      ext x; simp only [Set.mem_range, Function.comp_apply]
      refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ (hφ_val j ▸ (eC j).2), fun hx ↦ ?_⟩
      obtain ⟨j, hj⟩ := eC.surjective ⟨x, hx⟩
      exact ⟨j, by rw [hφ_val j, hj]⟩
    have hmem := extProd_append_mem_osRel k M c s (f ∘ φ)
      (fun j ↦ f (rest j).1) (hinj.comp hφ_inj) (hC_range ▸ hC)
    subst hs
    let σ : Equiv.Perm (Fin (c + 1 + s)) :=
      finSumFinEquiv.symm.trans
        ((emb.toEquivRange.sumCongr rest).trans (Equiv.Set.sumCompl (Set.range emb)))
    have hcomp : Fin.append (f ∘ φ) (fun j ↦ f (rest j).1) = f ∘ σ := by
      ext i; obtain ⟨k' | k', rfl⟩ := finSumFinEquiv.surjective i
      · simp [σ, emb, Fin.append_left]; rfl
      · simp [σ, emb, Fin.append_right]
    have hperm_eq : (⟨extProd (k := k) (c + 1 + s) f, extProd_mem_extGrade k M f⟩ :
        extGrade k M (c + 1 + s)) =
        (Equiv.Perm.sign σ : ℤˣ) •
          ⟨extProd (k := k) (c + 1 + s) (Fin.append (f ∘ φ) (fun j ↦ f (rest j).1)),
            extProd_mem_extGrade k M _⟩ := Subtype.ext <| by
      change extProd (k := k) (c + 1 + s) f =
        (Equiv.Perm.sign σ : ℤˣ) •
          extProd (k := k) (c + 1 + s) (Fin.append (f ∘ φ) (fun j ↦ f (rest j).1))
      rw [hcomp, extProd_perm, smul_smul, Int.units_mul_self, one_smul]
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul (R := k)] at hperm_eq
    exact hperm_eq ▸ Submodule.smul_mem _ _ hmem
  · exact (Subtype.ext (extProd_eq_zero_of_not_inj hinj) :
      (⟨extProd (k := k) r f, extProd_mem_extGrade k M f⟩ : extGrade k M r) = 0) ▸
      Submodule.zero_mem _

/-- If every circuit of `M` has cardinality `> r + 1`, then `osRel k M r = ⊥`. -/
theorem osRel_eq_bot_of_forall_circuit_lt {r : ℕ}
    (hcirc : ∀ C : Set α, M.IsCircuit C → (r + 1 : ℕ∞) < C.encard) : osRel k M r = ⊥ := by
  rw [osRel, Submodule.span_eq_bot]; rintro x ⟨c, s, hcs, f, g, hf, hC, rfl⟩
  have hlt := hcirc _ hC
  have hcard : (Set.range (Subtype.val ∘ f)).encard = (c + 1 : ℕ) := by
    rw [← (Set.finite_range _).cast_ncard_eq,
      Set.ncard_range_of_injective (Subtype.val_injective.comp hf), Nat.card_fin]
  rw [hcard] at hlt; exact absurd (Nat.cast_le.mpr (by omega : c + 1 ≤ r + 1)) hlt.not_ge

/-- If `M` has no circuits, then `osRel k M r = ⊥` in every degree `r`. -/
theorem osRel_eq_bot_of_forall_not_isCircuit (r : ℕ) (hcirc : ∀ C : Set α, ¬ M.IsCircuit C) :
    osRel k M r = ⊥ :=
  osRel_eq_bot_of_forall_circuit_lt k M fun C hC ↦ absurd hC (hcirc C)

/-- For a loopless matroid `M`, `osRel k M 0 = ⊥`. -/
@[simp] theorem osRel_zero_eq_bot [M.Loopless] : osRel k M 0 = ⊥ := by
  refine osRel_eq_bot_of_forall_circuit_lt k M fun C hC ↦ ?_
  rw [CharP.cast_eq_zero, zero_add]; by_contra! hle
  obtain ⟨x, rfl⟩ := Set.encard_eq_one.mp
    (le_antisymm hle (Set.one_le_encard_iff_nonempty.mpr hC.nonempty))
  exact M.not_isLoop x (singleton_isCircuit.mp hC)

/-- Every element `x ∈ extGrade k M 0` satisfies `ExteriorAlgebra.algebraMapInv x • 1 = x`. -/
theorem algebraMapInv_smul_one_of_mem_zero {x : ExteriorAlgebra k (M.E →₀ k)}
    (hx : x ∈ extGrade k M 0) : ExteriorAlgebra.algebraMapInv x • 1 = x := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨f, rfl⟩
    have h1 : ExteriorAlgebra.algebraMapInv (1 : ExteriorAlgebra k (M.E →₀ k)) = 1 :=
      ExteriorAlgebra.algebraMap_leftInverse (M.E →₀ k) 1
    simp [h1]
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add, add_smul, ha, hb]
  | smul c _ _ ha => rw [map_smul, smul_eq_mul, mul_smul, ha]

/-- For a loopless matroid `M`, `OSPiece k M 0` is canonically linearly equivalent to `k`. -/
noncomputable def osPieceZeroEquiv [M.Loopless] : OSPiece k M 0 ≃ₗ[k] k :=
  (Submodule.quotEquivOfEqBot (osRel k M 0) (osRel_zero_eq_bot k M)).trans
    { toFun := fun x ↦ ExteriorAlgebra.algebraMapInv x.1
      invFun := fun c ↦ ⟨c • 1, Submodule.smul_mem _ c
        (by simpa using extProd_mem_extGrade k M Fin.elim0)⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (algebraMapInv_smul_one_of_mem_zero k M hx)
      right_inv := fun c ↦ by
        dsimp; rw [← Algebra.algebraMap_eq_smul_one]
        exact ExteriorAlgebra.algebraMap_leftInverse (M.E →₀ k) c
      map_add' := fun x y ↦ by simp [map_add]
      map_smul' := fun c x ↦ by simp [map_smul] }

/-- Evaluation of `osPieceZeroEquiv k M` on `Submodule.Quotient.mk ⟨1, _⟩`. -/
@[simp] theorem osPieceZeroEquiv_apply_one [M.Loopless]
    (h1 : (1 : ExteriorAlgebra k (M.E →₀ k)) ∈ extGrade k M 0) :
    osPieceZeroEquiv k M (Submodule.Quotient.mk ⟨1, h1⟩) = 1 := by
  exact ExteriorAlgebra.algebraMap_leftInverse (M.E →₀ k) 1

/-- Inverse of `osPieceZeroEquiv k M`. -/
@[simp] theorem osPieceZeroEquiv_symm_apply [M.Loopless] (c : k) :
    (osPieceZeroEquiv k M).symm c = Submodule.Quotient.mk
      ⟨c • 1, Submodule.smul_mem _ c (by simpa using extProd_mem_extGrade k M Fin.elim0)⟩ := by rfl

/-- In a finite matroid `M`, `OSPiece k M r` vanishes (`Subsingleton`) for all `r > M.rank`. -/
theorem subsingleton_osPiece_of_rank_lt [M.Finite] {r : ℕ} (hr : M.rank < r) :
    Subsingleton (OSPiece k M r) := by
  refine subsingleton_iff.mpr fun x y ↦ ?_
  suffices h0 : ∀ z : OSPiece k M r, z = 0 from (h0 x).trans (h0 y).symm
  intro z; induction z using osPiece_span_induction M r with
  | hgen f =>
    rw [Submodule.Quotient.mk_eq_zero]
    by_cases hinj : Function.Injective f
    · refine extProd_mem_osRel_of_not_indep k M f fun hind ↦ ?_
      have hle : (Set.range (Subtype.val ∘ f)).ncard ≤ M.rank :=
        hind.rk_eq_ncard ▸ M.rk_le_rank _
      have hcard : (Set.range (Subtype.val ∘ f)).ncard = r := by
        rw [Set.ncard_range_of_injective (Subtype.val_injective.comp hinj), Nat.card_fin]
      omega
    · exact (Subtype.ext (extProd_eq_zero_of_not_inj hinj) :
        (⟨extProd (k := k) r f, extProd_mem_extGrade k M f⟩ : extGrade k M r) = 0) ▸
        Submodule.zero_mem _
  | h0 => rfl
  | hadd a b ha hb => simp [ha, hb]
  | hsmul c a ha => simp [ha]

end OSComplex

/-- Every Orlik–Solomon relation submodule of a free matroid `Matroid.freeOn E` is trivial (`⊥`). -/
@[simp] theorem osRel_freeOn_eq_bot (k : Type*) [CommRing k] {α : Type*} (E : Set α) (i : ℕ) :
    osRel k (freeOn E) i = ⊥ :=
  osRel_eq_bot_of_forall_not_isCircuit k (freeOn E) i fun _ hC ↦
    hC.not_indep (freeOn_indep_iff.mpr hC.subset_ground)

/-- Canonical linear equivalence `OSPiece k (freeOn E) i ≃ₗ[k] extGrade k (freeOn E) i`. -/
noncomputable def osPieceFreeOnEquiv (k : Type*) [CommRing k] {α : Type*} (E : Set α) (i : ℕ) :
    OSPiece k (freeOn E) i ≃ₗ[k] extGrade k (freeOn E) i :=
  Submodule.quotEquivOfEqBot (osRel k (freeOn E) i) (osRel_freeOn_eq_bot k E i)

/-- Dimension of the degree-`i` Orlik–Solomon piece of the Boolean matroid on `Fin m`:
$\dim_k \mathrm{OS}_{B_m, i} = \binom{m}{i}$. -/
theorem finrank_osPiece_freeOn (k : Type*) [Field k] (m i : ℕ) :
    Module.finrank k (OSPiece k (freeOn (Set.univ : Set (Fin m))) i) = Nat.choose m i := by
  rw [(osPieceFreeOnEquiv k Set.univ i).finrank_eq, extGrade_eq_exteriorPower,
    exteriorPower.finrank_eq]
  let e : ((freeOn (Set.univ : Set (Fin m))).E →₀ k) ≃ₗ[k] (Fin m → k) :=
    (Finsupp.linearEquivFunOnFinite k k (freeOn (Set.univ : Set (Fin m))).E).trans
      (LinearEquiv.funCongrLeft k k (Equiv.Set.univ (Fin m)).symm)
  rw [e.finrank_eq, Module.finrank_fin_fun]

end PaperLib.Matroid
