module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RightSkewDerivation
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Transpose–Opposite Equivalence, Diagonal Twists, and Coinvariant Generation

This module constructs `NicholsAlgebra qᵀ ≃ₐ[R] (NicholsAlgebra q)ᵐᵒᵖ`,
diagonal scaling automorphisms `nicholsDiagTwist` and `kerRightDiagTwist`, root-vector generation of
`kerRightSubalgebra`, and the noncommutative $q$-binomial expansion.

## Main declarations

- `NicholsAlgebra.nicholsTransposeAlgEquiv`,
  `NicholsAlgebra.finrank_nicholsBidegSubmodule_transpose`,
  `NicholsAlgebra.finite_nicholsAlgebra_transpose`.
- `NicholsAlgebra.nicholsDiagTwist`, `NicholsAlgebra.kerRightDiagTwist`.
- `NicholsAlgebra.kerRightSubalgebra_eq_adjoin_rootVectors`,
  `NicholsAlgebra.iterate_nicholsRightSkewDeriv_zero_succ_one_eq_zero`,
  `NicholsAlgebra.add_pow_of_mul_eq_smul_mul`.
-/

@[expose] public section

open scoped Matrix

namespace NicholsAlgebra

theorem nichols_algHom_ext {I R B : Type*} [CommRing R] [Semiring B] [Algebra R B]
    (q : Matrix I I R) {f g : NicholsAlgebra q →ₐ[R] B}
    (h : ∀ a : I, f (ι q a) = g (ι q a)) : f = g := by
  refine AlgHom.ext fun x ↦ ?_
  obtain ⟨u, rfl⟩ := mk_surjective q x
  induction u using FreeAlgebra.induction with
  | grade0 r => simp [AlgHom.commutes]
  | grade1 a => simpa only [mk_ι] using h a
  | mul u v ihu ihv => simp only [map_mul]; rw [ihu, ihv]
  | add u v ihu ihv => simp only [map_add]; rw [ihu, ihv]

private theorem iterate_linearMap_zero {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (f : M →ₗ[R] M) (n : ℕ) : f^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

private theorem iterate_linearMap_add {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (f : M →ₗ[R] M) (n : ℕ) (x y : M) : f^[n] (x + y) = f^[n] x + f^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_add]

private theorem iterate_linearMap_smul {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (f : M →ₗ[R] M) (n : ℕ) (c : R) (x : M) : f^[n] (c • x) = c • f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]

private theorem iterate_algHom_zero {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (f : A →ₐ[R] A) (n : ℕ) : f^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

/-! ### 1. Transpose–opposite algebra equivalence `B(qᵀ) ≃ₐ[R] B(q)ᵐᵒᵖ` -/

section TransposeOpposite

/-- Algebra homomorphism `FreeAlgebra R I →ₐ[R] (FreeAlgebra R I)ᵐᵒᵖ` reversing multiplication on
generators. -/
noncomputable def freeRevHom (R : Type*) [CommRing R] (I : Type*) :
    FreeAlgebra R I →ₐ[R] (FreeAlgebra R I)ᵐᵒᵖ :=
  FreeAlgebra.lift R fun a : I ↦ MulOpposite.op (FreeAlgebra.ι R a)

/-- The order-reversing involution on `FreeAlgebra R I` sending `ι a₁ * ... * ι aₖ` to
`ι aₖ * ... * ι a₁`. -/
noncomputable def freeRev (R : Type*) [CommRing R] (I : Type*) (u : FreeAlgebra R I) :
    FreeAlgebra R I :=
  MulOpposite.unop (freeRevHom R I u)

variable {I R : Type*} [CommRing R]

@[simp] theorem freeRev_one : freeRev R I (1 : FreeAlgebra R I) = 1 := by
  simp [freeRev]

@[simp] theorem freeRev_zero : freeRev R I (0 : FreeAlgebra R I) = 0 := by
  simp [freeRev]

@[simp] theorem freeRev_ι (a : I) : freeRev R I (FreeAlgebra.ι R a) = FreeAlgebra.ι R a := by
  simp [freeRev, freeRevHom]

@[simp] theorem freeRev_algebraMap (r : R) :
    freeRev R I (algebraMap R (FreeAlgebra R I) r) = algebraMap R (FreeAlgebra R I) r := by
  simp [freeRev]

theorem freeRev_add (u v : FreeAlgebra R I) :
    freeRev R I (u + v) = freeRev R I u + freeRev R I v := by
  simp [freeRev]

theorem freeRev_smul (r : R) (u : FreeAlgebra R I) :
    freeRev R I (r • u) = r • freeRev R I u := by
  simp [freeRev]

theorem freeRev_mul (u v : FreeAlgebra R I) :
    freeRev R I (u * v) = freeRev R I v * freeRev R I u := by
  simp [freeRev, map_mul]

@[simp] theorem freeRev_freeRev (u : FreeAlgebra R I) :
    freeRev R I (freeRev R I u) = u := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 a => simp
  | mul u v ihu ihv => rw [freeRev_mul, freeRev_mul, ihu, ihv]
  | add u v ihu ihv => rw [freeRev_add, freeRev_add, ihu, ihv]

theorem algebraMapInv_freeRev (u : FreeAlgebra R I) :
    FreeAlgebra.algebraMapInv (freeRev R I u) = FreeAlgebra.algebraMapInv u := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 a => simp
  | mul u v ihu ihv => rw [freeRev_mul, map_mul, map_mul, ihu, ihv, mul_comm]
  | add u v ihu ihv => rw [freeRev_add, map_add, map_add, ihu, ihv]

theorem freeRev_colTwist_transpose (q : Matrix I I R) (k : I) (u : FreeAlgebra R I) :
    freeRev R I (colTwist qᵀ k u) = rowTwist q k (freeRev R I u) := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 a => simp [colTwist_ι, rowTwist_ι, freeRev_smul]
  | mul u v ihu ihv => rw [map_mul, freeRev_mul, ihu, ihv, freeRev_mul, map_mul]
  | add u v ihu ihv => rw [map_add, freeRev_add, ihu, ihv, freeRev_add, map_add]

theorem freeRev_skewDeriv_transpose (q : Matrix I I R) (k : I) (u : FreeAlgebra R I) :
    freeRev R I (skewDeriv qᵀ k u) = rightSkewDeriv q k (freeRev R I u) := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp [skewDeriv_algebraMap, rightSkewDeriv_algebraMap]
  | grade1 a =>
    by_cases hak : a = k
    · subst hak; simp [skewDeriv_ι_self, rightSkewDeriv_ι_self]
    · simp [skewDeriv_ι_of_ne _ hak, rightSkewDeriv_ι_of_ne _ hak]
  | mul u v ihu ihv =>
    rw [skewDeriv_mul, freeRev_add, freeRev_mul, freeRev_mul, ihu, ihv,
      freeRev_colTwist_transpose, freeRev_mul, rightSkewDeriv_mul, add_comm]
  | add u v ihu ihv =>
    rw [map_add, freeRev_add, ihu, ihv, freeRev_add, map_add]

/-- Iterated right braided skew derivation along a word `w : List I`. -/
noncomputable def iteratedRightSkewDeriv (q : Matrix I I R) :
    List I → FreeAlgebra R I →ₗ[R] FreeAlgebra R I
  | [] => LinearMap.id
  | k :: rest => (rightSkewDeriv q k).comp (iteratedRightSkewDeriv q rest)

theorem freeRev_iteratedSkewDeriv_transpose (q : Matrix I I R) (w : List I)
    (u : FreeAlgebra R I) :
    freeRev R I (iteratedSkewDeriv qᵀ w u) = iteratedRightSkewDeriv q w (freeRev R I u) := by
  induction w with
  | nil => rfl
  | cons k rest ih =>
    change freeRev R I (skewDeriv qᵀ k (iteratedSkewDeriv qᵀ rest u)) =
      rightSkewDeriv q k (iteratedRightSkewDeriv q rest (freeRev R I u))
    rw [freeRev_skewDeriv_transpose, ih]

theorem skewDeriv_iteratedRightSkewDeriv_comm (q : Matrix I I R) (j : I) (w : List I)
    (u : FreeAlgebra R I) :
    skewDeriv q j (iteratedRightSkewDeriv q w u) =
      iteratedRightSkewDeriv q w (skewDeriv q j u) := by
  induction w with
  | nil => rfl
  | cons k rest ih =>
    change skewDeriv q j (rightSkewDeriv q k (iteratedRightSkewDeriv q rest u)) =
      rightSkewDeriv q k (iteratedRightSkewDeriv q rest (skewDeriv q j u))
    rw [skewDeriv_rightSkewDeriv_comm, ih]

theorem algebraMapInv_iteratedRightSkewDeriv (q : Matrix I I R) (w : List I)
    (u : FreeAlgebra R I) :
    FreeAlgebra.algebraMapInv (iteratedRightSkewDeriv q w u) =
      FreeAlgebra.algebraMapInv (iteratedSkewDeriv q w.reverse u) := by
  induction w generalizing u with
  | nil => rfl
  | cons k rest ih =>
    rw [List.reverse_cons, iteratedSkewDeriv_append, LinearMap.comp_apply]
    change FreeAlgebra.algebraMapInv (rightSkewDeriv q k (iteratedRightSkewDeriv q rest u)) =
      FreeAlgebra.algebraMapInv (iteratedSkewDeriv q rest.reverse (skewDeriv q k u))
    rw [algebraMapInv_rightSkewDeriv_eq_skewDeriv, skewDeriv_iteratedRightSkewDeriv_comm, ih]

theorem freeRev_mem_nicholsRadical_iff (q : Matrix I I R) (u : FreeAlgebra R I) :
    freeRev R I u ∈ nicholsRadical q ↔ u ∈ nicholsRadical qᵀ := by
  constructor
  · intro hu w
    rw [← algebraMapInv_freeRev, freeRev_iteratedSkewDeriv_transpose,
      algebraMapInv_iteratedRightSkewDeriv]
    exact hu w.reverse
  · intro hu w
    have hw := hu w.reverse
    rw [← algebraMapInv_freeRev, freeRev_iteratedSkewDeriv_transpose,
      algebraMapInv_iteratedRightSkewDeriv, List.reverse_reverse] at hw
    exact hw

/-- Transpose–opposite algebra equivalence `NicholsAlgebra qᵀ ≃ₐ[R] (NicholsAlgebra q)ᵐᵒᵖ`. -/
noncomputable def nicholsTransposeAlgEquiv (q : Matrix I I R) :
    NicholsAlgebra qᵀ ≃ₐ[R] (NicholsAlgebra q)ᵐᵒᵖ :=
  let fwd : ∀ (M : Matrix I I R), NicholsAlgebra Mᵀ →ₐ[R] (NicholsAlgebra M)ᵐᵒᵖ := fun M ↦
    lift Mᵀ ((AlgHom.op (mk M)).comp (freeRevHom R I)) fun u hu ↦ by
      change MulOpposite.op (mk M (freeRev R I u)) = 0
      rw [← MulOpposite.op_zero]
      congr 1
      rw [mk_eq_zero_iff, freeRev_mem_nicholsRadical_iff]
      exact hu
  let bwd : (NicholsAlgebra q)ᵐᵒᵖ →ₐ[R] NicholsAlgebra qᵀ :=
    AlgHom.opComm (fwd qᵀ)
  have hfwd : ∀ (M : Matrix I I R) (a : I), fwd M (ι Mᵀ a) = MulOpposite.op (ι M a) := fun M a ↦ by
    rw [← mk_ι]
    change MulOpposite.op (mk M (freeRev R I (FreeAlgebra.ι R a))) = MulOpposite.op (ι M a)
    rw [freeRev_ι, mk_ι]
  have hbwd : ∀ a : I, bwd (MulOpposite.op (ι q a)) = ι qᵀ a := fun a ↦ by
    change MulOpposite.unop (fwd qᵀ (ι (qᵀ)ᵀ a)) = ι qᵀ a
    rw [hfwd qᵀ a, MulOpposite.unop_op]
  AlgEquiv.ofAlgHom (fwd q) bwd
    (by
      apply AlgHom.op.symm.injective
      apply nichols_algHom_ext q
      intro a
      change MulOpposite.unop (fwd q (bwd (MulOpposite.op (ι q a)))) = ι q a
      rw [hbwd, hfwd, MulOpposite.unop_op])
    (by
      apply nichols_algHom_ext qᵀ
      intro a
      change bwd (fwd q (ι qᵀ a)) = ι qᵀ a
      rw [hfwd, hbwd])

@[simp] theorem nicholsTransposeAlgEquiv_mk (q : Matrix I I R) (u : FreeAlgebra R I) :
    nicholsTransposeAlgEquiv q (mk qᵀ u) = MulOpposite.op (mk q (freeRev R I u)) := rfl

theorem freeRev_mem_freeBidegSubmodule {d : ℕ × ℕ} {u : FreeAlgebra R (Fin 2)}
    (hu : u ∈ freeBidegSubmodule R d) : freeRev R (Fin 2) u ∈ freeBidegSubmodule R d := by
  have hbasis : ∀ l : List (Fin 2),
      freeRev R (Fin 2) (FreeAlgebra.basisFreeMonoid R (Fin 2) (FreeMonoid.ofList l)) =
        FreeAlgebra.basisFreeMonoid R (Fin 2) (FreeMonoid.ofList l.reverse) := fun l ↦ by
    induction l with
    | nil => simp [TauCeti.basisFreeMonoid_apply]
    | cons a l ih =>
      simp only [TauCeti.basisFreeMonoid_apply, List.map_cons, List.prod_cons, freeRev_mul,
        freeRev_ι, List.reverse_cons, List.map_append, List.prod_append, List.map_nil,
        List.prod_nil, mul_one] at ih ⊢
      rw [ih]
  rw [freeBideg_repr_sum u]
  have hmap : ∀ (s : Finset (FreeMonoid (Fin 2))) (f : FreeMonoid (Fin 2) → FreeAlgebra R (Fin 2)),
      freeRev R (Fin 2) (∑ w ∈ s, f w) = ∑ w ∈ s, freeRev R (Fin 2) (f w) := fun s f ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, freeRev_add, ih]
  rw [hmap]
  refine sum_mem fun w hw ↦ ?_
  have hwd : wordBideg w = d := by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp hw) (hu w hne)
  rw [freeRev_smul, show w = FreeMonoid.ofList w.toList from rfl, hbasis]
  refine Submodule.smul_mem _ _ (basisFreeMonoid_mem_freeBidegSubmodule ?_)
  rw [wordBideg_def, FreeMonoid.toList_ofList, List.count_reverse, List.count_reverse,
    ← wordBideg_def, hwd]

/-- Transposing a rank-`2` braiding matrix preserves every bidegree dimension. -/
theorem finrank_nicholsBidegSubmodule_transpose {K : Type*} [Field K]
    (q : Matrix (Fin 2) (Fin 2) K) (d : ℕ × ℕ) :
    Module.finrank K (nicholsBidegSubmodule qᵀ d) =
      Module.finrank K (nicholsBidegSubmodule q d) := by
  let lin : NicholsAlgebra qᵀ ≃ₗ[K] NicholsAlgebra q :=
    (nicholsTransposeAlgEquiv q).toLinearEquiv.trans (MulOpposite.opLinearEquiv K).symm
  have hlin_mk : ∀ u : FreeAlgebra K (Fin 2), lin (mk qᵀ u) = mk q (freeRev K (Fin 2) u) := fun u ↦
    by simp [lin]
  have hmap : ∀ x : NicholsAlgebra qᵀ,
      x ∈ nicholsBidegSubmodule qᵀ d ↔ lin x ∈ nicholsBidegSubmodule q d := fun x ↦ by
    obtain ⟨u, rfl⟩ := mk_surjective qᵀ x
    rw [hlin_mk]
    constructor
    · intro hx
      obtain ⟨v, hv, hvu⟩ := mem_nicholsBidegSubmodule_iff.mp hx
      have hdiff : v - u ∈ nicholsRadical qᵀ := by
        rw [← mk_eq_zero_iff, map_sub, hvu, sub_self]
      have hrev : mk q (freeRev K (Fin 2) u) = mk q (freeRev K (Fin 2) v) := by
        symm
        rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff, sub_eq_add_neg,
          ← neg_one_smul K (freeRev K (Fin 2) u), ← freeRev_smul, ← freeRev_add, neg_one_smul,
          ← sub_eq_add_neg, freeRev_mem_nicholsRadical_iff]
        exact hdiff
      rw [hrev]
      exact mk_mem_nicholsBidegSubmodule q (freeRev_mem_freeBidegSubmodule hv)
    · intro hx
      obtain ⟨v, hv, hvu⟩ := mem_nicholsBidegSubmodule_iff.mp hx
      have hdiff : v - freeRev K (Fin 2) u ∈ nicholsRadical q := by
        rw [← mk_eq_zero_iff, map_sub, hvu, sub_self]
      have hrev : mk qᵀ u = mk qᵀ (freeRev K (Fin 2) v) := by
        symm
        rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff, ← freeRev_mem_nicholsRadical_iff,
          sub_eq_add_neg, ← neg_one_smul K u, freeRev_add, freeRev_smul, neg_one_smul,
          ← sub_eq_add_neg, freeRev_freeRev]
        exact hdiff
      rw [hrev]
      exact mk_mem_nicholsBidegSubmodule qᵀ (freeRev_mem_freeBidegSubmodule hv)
  let e : nicholsBidegSubmodule qᵀ d ≃ₗ[K] nicholsBidegSubmodule q d :=
    LinearEquiv.ofBijective
      ((lin.toLinearMap.domRestrict (nicholsBidegSubmodule qᵀ d)).codRestrict
        (nicholsBidegSubmodule q d) fun x ↦ (hmap x.1).mp x.2)
      ⟨fun x y hxy ↦ Subtype.ext (lin.injective (congrArg Subtype.val hxy)),
       fun ⟨y, hy⟩ ↦ ⟨⟨lin.symm y, (hmap (lin.symm y)).mpr (by simpa using hy)⟩,
         Subtype.ext (lin.apply_symm_apply y)⟩⟩
  exact e.finrank_eq

/-- Transposing a braiding matrix preserves finite-dimensionality of its Nichols algebra. -/
theorem finite_nicholsAlgebra_transpose {K : Type*} [Field K] (q : Matrix I I K)
    [Module.Finite K (NicholsAlgebra q)] : Module.Finite K (NicholsAlgebra qᵀ) := by
  let lin : NicholsAlgebra q ≃ₗ[K] NicholsAlgebra qᵀ :=
    (MulOpposite.opLinearEquiv K).trans (nicholsTransposeAlgEquiv q).toLinearEquiv.symm
  exact Module.Finite.equiv lin

end TransposeOpposite

/-! ### 2. Diagonal twist automorphisms and generation of `kerRightSubalgebra` -/

section DiagTwist

/-- Diagonal scaling automorphism of `FreeAlgebra R (Fin 2)` sending `ι a ↦ (c a : R) • ι a`. -/
noncomputable def freeDiagTwist (R : Type*) [CommRing R] (c : Fin 2 → Rˣ) :
    FreeAlgebra R (Fin 2) ≃ₐ[R] FreeAlgebra R (Fin 2) :=
  AlgEquiv.ofAlgHom
    (FreeAlgebra.lift R fun a : Fin 2 ↦ (c a : R) • FreeAlgebra.ι R a)
    (FreeAlgebra.lift R fun a : Fin 2 ↦ (((c a)⁻¹ : Rˣ) : R) • FreeAlgebra.ι R a)
    (by ext a; simp [smul_smul])
    (by ext a; simp [smul_smul])

variable {R : Type*} [CommRing R]

@[simp] theorem freeDiagTwist_ι (c : Fin 2 → Rˣ) (a : Fin 2) :
    freeDiagTwist R c (FreeAlgebra.ι R a) = (c a : R) • FreeAlgebra.ι R a := by
  simp [freeDiagTwist]

@[simp] theorem freeDiagTwist_symm (c : Fin 2 → Rˣ) :
    (freeDiagTwist R c).symm = freeDiagTwist R fun a ↦ (c a)⁻¹ := rfl

theorem algebraMapInv_freeDiagTwist (c : Fin 2 → Rˣ) (u : FreeAlgebra R (Fin 2)) :
    FreeAlgebra.algebraMapInv (freeDiagTwist R c u) = FreeAlgebra.algebraMapInv u := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 a => simp
  | mul u v ihu ihv => simp [map_mul, ihu, ihv]
  | add u v ihu ihv => simp [map_add, ihu, ihv]

theorem freeDiagTwist_colTwist (q : Matrix (Fin 2) (Fin 2) R) (c : Fin 2 → Rˣ) (k : Fin 2)
    (u : FreeAlgebra R (Fin 2)) :
    freeDiagTwist R c (colTwist q k u) = colTwist q k (freeDiagTwist R c u) := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 a => rw [colTwist_ι, map_smul, freeDiagTwist_ι, map_smul, colTwist_ι, smul_comm]
  | mul u v ihu ihv => simp [map_mul, ihu, ihv]
  | add u v ihu ihv => simp [map_add, ihu, ihv]

theorem freeDiagTwist_rowTwist (q : Matrix (Fin 2) (Fin 2) R) (c : Fin 2 → Rˣ) (i : Fin 2)
    (u : FreeAlgebra R (Fin 2)) :
    freeDiagTwist R c (rowTwist q i u) = rowTwist q i (freeDiagTwist R c u) := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 a => rw [rowTwist_ι, map_smul, freeDiagTwist_ι, map_smul, rowTwist_ι, smul_comm]
  | mul u v ihu ihv => simp [map_mul, ihu, ihv]
  | add u v ihu ihv => simp [map_add, ihu, ihv]

theorem skewDeriv_freeDiagTwist (q : Matrix (Fin 2) (Fin 2) R) (c : Fin 2 → Rˣ) (k : Fin 2)
    (u : FreeAlgebra R (Fin 2)) :
    skewDeriv q k (freeDiagTwist R c u) = (c k : R) • freeDiagTwist R c (skewDeriv q k u) := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp [skewDeriv_algebraMap]
  | grade1 a =>
    by_cases hak : a = k
    · subst hak; simp [skewDeriv_ι_self]
    · simp [skewDeriv_ι_of_ne _ hak]
  | mul u v ihu ihv =>
    rw [map_mul, skewDeriv_mul, ihu, ihv, ← freeDiagTwist_colTwist, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, ← smul_add, skewDeriv_mul, map_add, map_mul, map_mul]
  | add u v ihu ihv =>
    rw [map_add, map_add, map_add, map_add, ihu, ihv, smul_add]

theorem rightSkewDeriv_freeDiagTwist (q : Matrix (Fin 2) (Fin 2) R) (c : Fin 2 → Rˣ) (k : Fin 2)
    (u : FreeAlgebra R (Fin 2)) :
    rightSkewDeriv q k (freeDiagTwist R c u) =
      (c k : R) • freeDiagTwist R c (rightSkewDeriv q k u) := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp [rightSkewDeriv_algebraMap]
  | grade1 a =>
    by_cases hak : a = k
    · subst hak; simp [rightSkewDeriv_ι_self]
    · simp [rightSkewDeriv_ι_of_ne _ hak]
  | mul u v ihu ihv =>
    rw [map_mul, rightSkewDeriv_mul, ihu, ihv, ← freeDiagTwist_rowTwist, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, ← smul_add, rightSkewDeriv_mul, map_add, map_mul, map_mul]
  | add u v ihu ihv =>
    rw [map_add, map_add, map_add, map_add, ihu, ihv, smul_add]

theorem freeDiagTwist_mem_nicholsRadical (q : Matrix (Fin 2) (Fin 2) R) (c : Fin 2 → Rˣ)
    {u : FreeAlgebra R (Fin 2)} (hu : u ∈ nicholsRadical q) :
    freeDiagTwist R c u ∈ nicholsRadical q := by
  have hiter : ∀ (w : List (Fin 2)) (v : FreeAlgebra R (Fin 2)),
      iteratedSkewDeriv q w (freeDiagTwist R c v) =
        (((w.map c).prod : Rˣ) : R) • freeDiagTwist R c (iteratedSkewDeriv q w v) := fun w ↦ by
    induction w with
    | nil => intro v; simp
    | cons k rest ih =>
      intro v
      rw [iteratedSkewDeriv_cons_apply, iteratedSkewDeriv_cons_apply, ih, map_smul,
        skewDeriv_freeDiagTwist, smul_smul, List.map_cons, List.prod_cons, Units.val_mul, mul_comm]
  intro w
  rw [hiter, map_smul, algebraMapInv_freeDiagTwist, hu w, smul_zero]

/-- Diagonal scaling automorphism of `NicholsAlgebra q` sending `ι q a ↦ (c a : R) • ι q a`. -/
noncomputable def nicholsDiagTwist (q : Matrix (Fin 2) (Fin 2) R) (c : Fin 2 → Rˣ) :
    NicholsAlgebra q ≃ₐ[R] NicholsAlgebra q :=
  let fwd : ∀ (d : Fin 2 → Rˣ), NicholsAlgebra q →ₐ[R] NicholsAlgebra q := fun d ↦
    lift q ((mk q).comp (freeDiagTwist R d).toAlgHom) fun _ hu ↦
      mk_eq_zero_iff.mpr (freeDiagTwist_mem_nicholsRadical q d hu)
  have hfwd : ∀ (d : Fin 2 → Rˣ) (u : FreeAlgebra R (Fin 2)),
      fwd d (mk q u) = mk q (freeDiagTwist R d u) := fun _ _ ↦ rfl
  AlgEquiv.ofAlgHom (fwd c) (fwd fun a ↦ (c a)⁻¹)
    (by
      apply nichols_algHom_ext q
      intro a
      rw [AlgHom.comp_apply, AlgHom.id_apply, ← mk_ι, hfwd, hfwd, freeDiagTwist_ι, map_smul,
        freeDiagTwist_ι, smul_smul, Units.inv_mul, one_smul, mk_ι])
    (by
      apply nichols_algHom_ext q
      intro a
      rw [AlgHom.comp_apply, AlgHom.id_apply, ← mk_ι, hfwd, hfwd, freeDiagTwist_ι, map_smul,
        freeDiagTwist_ι, smul_smul, Units.mul_inv, one_smul, mk_ι])

@[simp] theorem nicholsDiagTwist_mk (q : Matrix (Fin 2) (Fin 2) R) (c : Fin 2 → Rˣ)
    (u : FreeAlgebra R (Fin 2)) :
    nicholsDiagTwist q c (mk q u) = mk q (freeDiagTwist R c u) := rfl

@[simp] theorem nicholsDiagTwist_ι (q : Matrix (Fin 2) (Fin 2) R) (c : Fin 2 → Rˣ) (a : Fin 2) :
    nicholsDiagTwist q c (ι q a) = (c a : R) • ι q a := by
  rw [← mk_ι, nicholsDiagTwist_mk, freeDiagTwist_ι, map_smul, mk_ι]

@[simp] theorem nicholsDiagTwist_symm (q : Matrix (Fin 2) (Fin 2) R) (c : Fin 2 → Rˣ) :
    (nicholsDiagTwist q c).symm = nicholsDiagTwist q fun a ↦ (c a)⁻¹ := rfl

theorem nicholsDiagTwist_comp (q : Matrix (Fin 2) (Fin 2) R) (c₁ c₂ : Fin 2 → Rˣ)
    (x : NicholsAlgebra q) :
    nicholsDiagTwist q c₁ (nicholsDiagTwist q c₂ x) =
      nicholsDiagTwist q (fun a ↦ c₁ a * c₂ a) x := by
  have h : ((nicholsDiagTwist q c₁).toAlgHom.comp (nicholsDiagTwist q c₂).toAlgHom) =
      (nicholsDiagTwist q fun a ↦ c₁ a * c₂ a).toAlgHom := by
    apply nichols_algHom_ext q
    intro a
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, nicholsDiagTwist_ι, map_smul, smul_smul,
      Units.val_mul, mul_comm]
  exact congrFun (congrArg DFunLike.coe h) x

theorem nicholsDiagTwist_comm (q : Matrix (Fin 2) (Fin 2) R) (c₁ c₂ : Fin 2 → Rˣ)
    (x : NicholsAlgebra q) :
    nicholsDiagTwist q c₁ (nicholsDiagTwist q c₂ x) =
      nicholsDiagTwist q c₂ (nicholsDiagTwist q c₁ x) := by
  rw [nicholsDiagTwist_comp, nicholsDiagTwist_comp]
  have hf : (fun a ↦ c₁ a * c₂ a) = (fun a ↦ c₂ a * c₁ a) := funext fun a ↦ mul_comm _ _
  rw [hf]

theorem nicholsDiagTwist_one (q : Matrix (Fin 2) (Fin 2) R) (x : NicholsAlgebra q) :
    nicholsDiagTwist q (fun _ ↦ 1) x = x := by
  have h : (nicholsDiagTwist q fun _ ↦ 1).toAlgHom = AlgHom.id R (NicholsAlgebra q) := by
    apply nichols_algHom_ext q
    intro a
    simp only [AlgEquiv.coe_toAlgHom, AlgHom.id_apply, nicholsDiagTwist_ι, Units.val_one, one_smul]
  exact congrFun (congrArg DFunLike.coe h) x

@[simp] theorem counit_nicholsDiagTwist (q : Matrix (Fin 2) (Fin 2) R) (c : Fin 2 → Rˣ)
    (x : NicholsAlgebra q) : counit q (nicholsDiagTwist q c x) = counit q x := by
  obtain ⟨u, rfl⟩ := mk_surjective q x
  rw [nicholsDiagTwist_mk, counit_mk, counit_mk, algebraMapInv_freeDiagTwist]

theorem nicholsSkewDeriv_nicholsDiagTwist (q : Matrix (Fin 2) (Fin 2) R) (c : Fin 2 → Rˣ)
    (k : Fin 2) (x : NicholsAlgebra q) :
    nicholsSkewDeriv q k (nicholsDiagTwist q c x) =
      (c k : R) • nicholsDiagTwist q c (nicholsSkewDeriv q k x) := by
  obtain ⟨u, rfl⟩ := mk_surjective q x
  rw [nicholsDiagTwist_mk, nicholsSkewDeriv_mk, nicholsSkewDeriv_mk, skewDeriv_freeDiagTwist,
    map_smul, nicholsDiagTwist_mk]

theorem nicholsRightSkewDeriv_nicholsDiagTwist (q : Matrix (Fin 2) (Fin 2) R) (c : Fin 2 → Rˣ)
    (k : Fin 2) (x : NicholsAlgebra q) :
    nicholsRightSkewDeriv q k (nicholsDiagTwist q c x) =
      (c k : R) • nicholsDiagTwist q c (nicholsRightSkewDeriv q k x) := by
  obtain ⟨u, rfl⟩ := mk_surjective q x
  rw [nicholsDiagTwist_mk, nicholsRightSkewDeriv_mk, nicholsRightSkewDeriv_mk,
    rightSkewDeriv_freeDiagTwist, map_smul, nicholsDiagTwist_mk]

theorem nicholsRowTwist_eq_nicholsDiagTwist (q : Matrix (Fin 2) (Fin 2) Rˣ) (i : Fin 2)
    (x : NicholsAlgebra (valMatrix q)) :
    nicholsRowTwist (valMatrix q) i x = nicholsDiagTwist (valMatrix q) (fun a ↦ q i a) x := by
  have h : nicholsRowTwist (valMatrix q) i =
      (nicholsDiagTwist (valMatrix q) fun a ↦ q i a).toAlgHom := by
    apply nichols_algHom_ext (valMatrix q)
    intro a
    simp [nicholsRowTwist_ι, valMatrix_apply]
  exact congrFun (congrArg DFunLike.coe h) x

theorem nicholsColTwist_eq_nicholsDiagTwist (q : Matrix (Fin 2) (Fin 2) Rˣ) (k : Fin 2)
    (x : NicholsAlgebra (valMatrix q)) :
    nicholsColTwist (valMatrix q) k x = nicholsDiagTwist (valMatrix q) (fun a ↦ q a k) x := by
  have h : nicholsColTwist (valMatrix q) k =
      (nicholsDiagTwist (valMatrix q) fun a ↦ q a k).toAlgHom := by
    apply nichols_algHom_ext (valMatrix q)
    intro a
    simp [nicholsColTwist_ι, valMatrix_apply]
  exact congrFun (congrArg DFunLike.coe h) x

theorem freeDiagTwist_eq_smul_of_mem_freeBidegSubmodule (c : Fin 2 → Rˣ) {a b : ℕ}
    {u : FreeAlgebra R (Fin 2)} (hu : u ∈ freeBidegSubmodule R (a, b)) :
    freeDiagTwist R c u = ((c 0 : R) ^ a * (c 1 : R) ^ b) • u := by
  have hbasis : ∀ l : List (Fin 2),
      freeDiagTwist R c (FreeAlgebra.basisFreeMonoid R (Fin 2) (FreeMonoid.ofList l)) =
        ((c 0 : R) ^ l.count 0 * (c 1 : R) ^ l.count 1) •
          FreeAlgebra.basisFreeMonoid R (Fin 2) (FreeMonoid.ofList l) := fun l ↦ by
    induction l with
    | nil => simp [TauCeti.basisFreeMonoid_apply]
    | cons x l ih =>
      simp only [TauCeti.basisFreeMonoid_apply, List.map_cons, List.prod_cons, map_mul,
        freeDiagTwist_ι] at ih ⊢
      rw [ih, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      congr 1
      rcases fin2_eq_zero_or_one x with rfl | rfl
      · simp only [List.count_cons, beq_self_eq_true, ↓reduceIte,
          show ((0 : Fin 2) == 1) = false by decide, Bool.false_eq_true]
        ring
      · simp only [List.count_cons, beq_self_eq_true, ↓reduceIte,
          show ((1 : Fin 2) == 0) = false by decide, Bool.false_eq_true]
        ring
  rw [freeBideg_repr_sum u, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hwd : wordBideg w = (a, b) := by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp hw) (hu w hne)
  have h0 : w.toList.count 0 = a := congrArg Prod.fst hwd
  have h1 : w.toList.count 1 = b := congrArg Prod.snd hwd
  rw [map_smul, show w = FreeMonoid.ofList w.toList from rfl, hbasis, h0, h1, smul_comm]

theorem nicholsDiagTwist_eq_smul_of_mem_bidegSubmodule (q : Matrix (Fin 2) (Fin 2) R)
    (c : Fin 2 → Rˣ) {a b : ℕ} {x : NicholsAlgebra q} (hx : x ∈ nicholsBidegSubmodule q (a, b)) :
    nicholsDiagTwist q c x = ((c 0 : R) ^ a * (c 1 : R) ^ b) • x := by
  obtain ⟨u, hu, rfl⟩ := mem_nicholsBidegSubmodule_iff.mp hx
  rw [nicholsDiagTwist_mk, freeDiagTwist_eq_smul_of_mem_freeBidegSubmodule c hu, map_smul]

theorem nicholsDiagTwist_mem_bidegSubmodule (q : Matrix (Fin 2) (Fin 2) R) (c : Fin 2 → Rˣ)
    {d : ℕ × ℕ} {x : NicholsAlgebra q} (hx : x ∈ nicholsBidegSubmodule q d) :
    nicholsDiagTwist q c x ∈ nicholsBidegSubmodule q d := by
  rw [nicholsDiagTwist_eq_smul_of_mem_bidegSubmodule q c hx]
  exact Submodule.smul_mem _ _ hx

theorem nicholsBraidedAdjoint_mul (q : Matrix (Fin 2) (Fin 2) R) (i : Fin 2)
    (x y : NicholsAlgebra q) :
    nicholsBraidedAdjoint q i (x * y) =
      nicholsBraidedAdjoint q i x * y + nicholsRowTwist q i x * nicholsBraidedAdjoint q i y := by
  simp only [nicholsBraidedAdjoint_apply, map_mul, sub_mul, mul_sub, mul_assoc]
  abel

theorem nicholsBraidedAdjoint_zero_mem_bidegSubmodule (q : Matrix (Fin 2) (Fin 2) R) {a b : ℕ}
    {x : NicholsAlgebra q} (hx : x ∈ nicholsBidegSubmodule q (a, b)) :
    nicholsBraidedAdjoint q 0 x ∈ nicholsBidegSubmodule q (a + 1, b) := by
  rw [nicholsBraidedAdjoint_apply]
  refine Submodule.sub_mem _ ?_ ?_
  · have h1 := mul_mem_nicholsBidegSubmodule q (ι_zero_mem_nicholsBidegSubmodule q) hx
    rwa [Prod.mk_add_mk, add_comm 1 a, zero_add] at h1
  · obtain ⟨u, hu, rfl⟩ := mem_nicholsBidegSubmodule_iff.mp hx
    have hrow : nicholsRowTwist q 0 (mk q u) ∈ nicholsBidegSubmodule q (a, b) := by
      rw [nicholsRowTwist_mk]
      refine mk_mem_nicholsBidegSubmodule q fun w hw ↦ ?_
      have hbasis : ∀ l : List (Fin 2),
          rowTwist q 0 (FreeAlgebra.basisFreeMonoid R (Fin 2) (FreeMonoid.ofList l)) =
            (q 0 0 ^ l.count 0 * q 0 1 ^ l.count 1) •
              FreeAlgebra.basisFreeMonoid R (Fin 2) (FreeMonoid.ofList l) := fun l ↦ by
        induction l with
        | nil => simp [TauCeti.basisFreeMonoid_apply]
        | cons t l ih =>
          simp only [TauCeti.basisFreeMonoid_apply, List.map_cons, List.prod_cons, map_mul,
            rowTwist_ι] at ih ⊢
          rw [ih, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
          congr 1
          rcases fin2_eq_zero_or_one t with rfl | rfl
          · simp only [List.count_cons, beq_self_eq_true, ↓reduceIte,
              show ((0 : Fin 2) == 1) = false by decide, Bool.false_eq_true]
            ring
          · simp only [List.count_cons, beq_self_eq_true, ↓reduceIte,
              show ((1 : Fin 2) == 0) = false by decide, Bool.false_eq_true]
            ring
      rw [freeBideg_repr_sum u, map_sum, map_sum]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hvd : wordBideg v = (a, b) := by
        by_contra hne
        exact (Finsupp.mem_support_iff.mp hv) (hu v hne)
      rw [map_smul, show v = FreeMonoid.ofList v.toList from rfl, hbasis, map_smul, map_smul,
        FreeAlgebra.coeff_basisFreeMonoid_of_ne (by intro h; subst h; exact hw hvd),
        smul_zero, smul_zero]
    have h2 := mul_mem_nicholsBidegSubmodule q hrow (ι_zero_mem_nicholsBidegSubmodule q)
    rwa [Prod.mk_add_mk, add_zero] at h2

theorem nicholsRightSkewDeriv_one_nicholsRootVector (q : Matrix (Fin 2) (Fin 2) R) (k : ℕ) :
    nicholsRightSkewDeriv q 1 (nicholsRootVector q 0 1 k) =
      (∏ s ∈ Finset.range k, (1 - q 0 0 ^ s * mutualBraiding q 0 1)) • ι q 0 ^ k := by
  induction k with
  | zero => simp [nicholsRootVector_zero, nicholsRightSkewDeriv_ι_self]
  | succ k ih =>
    rw [nicholsRootVector_succ, nicholsBraidedAdjoint_apply, nicholsRowTwist_nicholsRootVector,
      Algebra.smul_mul_assoc, map_sub, map_smul, nicholsRightSkewDeriv_mul,
      nicholsRightSkewDeriv_ι_of_ne q (by decide : (0 : Fin 2) ≠ 1), zero_mul, zero_add,
      nicholsRightSkewDeriv_mul, nicholsRightSkewDeriv_ι_of_ne q (by decide : (0 : Fin 2) ≠ 1),
      mul_zero, add_zero, nicholsRowTwist_ι, ih, Algebra.mul_smul_comm, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, smul_smul, smul_smul, ← pow_succ', ← pow_succ,
      Algebra.smul_def, Algebra.smul_def, ← sub_mul, ← map_sub, ← Algebra.smul_def,
      Finset.prod_range_succ]
    congr 1
    rw [mutualBraiding_def]
    ring

theorem iterate_nicholsRightSkewDeriv_zero_ι_pow_self (q : Matrix (Fin 2) (Fin 2) R) (k : ℕ) :
    (nicholsRightSkewDeriv q 0)^[k] (ι q 0 ^ k) =
      QAnalogue.qFactorial (q 0 0) k • (1 : NicholsAlgebra q) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, nicholsRightSkewDeriv_ι_pow_self_succ,
      iterate_linearMap_smul, ih, smul_smul, QAnalogue.qFactorial_succ, mul_comm]

theorem iterate_nicholsRightSkewDeriv_zero_ι_pow_self_of_lt (q : Matrix (Fin 2) (Fin 2) R)
    {k n : ℕ} (h : k < n) : (nicholsRightSkewDeriv q 0)^[n] (ι q 0 ^ k) = 0 := by
  have hsplit : n = (n - (k + 1)) + 1 + k := by omega
  rw [hsplit, Function.iterate_add_apply, iterate_nicholsRightSkewDeriv_zero_ι_pow_self,
    Function.iterate_add_apply, Function.iterate_one, map_smul, nicholsRightSkewDeriv_one,
    smul_zero]
  exact iterate_linearMap_zero (nicholsRightSkewDeriv q 0) _

theorem iterate_nicholsRightSkewDeriv_zero_one_nicholsRootVector (q : Matrix (Fin 2) (Fin 2) R)
    (k : ℕ) :
    (nicholsRightSkewDeriv q 0)^[k] (nicholsRightSkewDeriv q 1 (nicholsRootVector q 0 1 k)) =
      (∏ s ∈ Finset.range k, serreFactor q 0 1 s) • (1 : NicholsAlgebra q) := by
  rw [nicholsRightSkewDeriv_one_nicholsRootVector, iterate_linearMap_smul,
    iterate_nicholsRightSkewDeriv_zero_ι_pow_self, smul_smul]
  congr 1
  have hfac : ∀ n : ℕ, (∏ s ∈ Finset.range n, (1 - q 0 0 ^ s * mutualBraiding q 0 1)) *
      QAnalogue.qFactorial (q 0 0) n = ∏ s ∈ Finset.range n, serreFactor q 0 1 s := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, QAnalogue.qFactorial_succ, Finset.prod_range_succ, ← ih,
        serreFactor_def]
      ring
  exact hfac k

theorem iterate_nicholsRightSkewDeriv_mul (q : Matrix (Fin 2) (Fin 2) R) (k : Fin 2) (n : ℕ)
    (x y : NicholsAlgebra q) :
    (nicholsRightSkewDeriv q k)^[n] (x * y) =
      ∑ j ∈ Finset.range (n + 1),
        QAnalogue.qBinom (q k k) n j •
          ((nicholsRightSkewDeriv q k)^[j] x *
            (nicholsRowTwist q k)^[j] ((nicholsRightSkewDeriv q k)^[n - j] y)) := by
  obtain ⟨u, rfl⟩ := mk_surjective q x
  obtain ⟨v, rfl⟩ := mk_surjective q y
  have hiter_d : ∀ (r : ℕ) (w : FreeAlgebra R (Fin 2)),
      (nicholsRightSkewDeriv q k)^[r] (mk q w) = mk q ((rightSkewDeriv q k)^[r] w) := fun r ↦ by
    induction r with
    | zero => intro w; rfl
    | succ r ih =>
      intro w
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, nicholsRightSkewDeriv_mk]
  have hiter_r : ∀ (r : ℕ) (w : FreeAlgebra R (Fin 2)),
      (nicholsRowTwist q k)^[r] (mk q w) = mk q ((rowTwist q k)^[r] w) := fun r ↦ by
    induction r with
    | zero => intro w; rfl
    | succ r ih =>
      intro w
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, nicholsRowTwist_mk]
  rw [← map_mul, hiter_d, iterate_rightSkewDeriv_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_mul, hiter_d, hiter_d, hiter_r]

end DiagTwist

/-! ### 3. Generation of `kerRightSubalgebra` and the reflection endomorphism subalgebra -/

section ReflectionAlgebra

variable {K : Type*} [Field K]

/-- Restriction of `nicholsDiagTwist q c` to an algebra automorphism of `kerRightSubalgebra q`. -/
noncomputable def kerRightDiagTwist (q : Matrix (Fin 2) (Fin 2) K) (c : Fin 2 → Kˣ) :
    kerRightSubalgebra q ≃ₐ[K] kerRightSubalgebra q :=
  let toMap : ∀ (d : Fin 2 → Kˣ), kerRightSubalgebra q →ₐ[K] kerRightSubalgebra q := fun d ↦
    { toFun := fun a ↦ ⟨nicholsDiagTwist q d a.1, by
        rw [mem_kerRightSubalgebra_iff, nicholsRightSkewDeriv_nicholsDiagTwist, a.2, map_zero,
          smul_zero]⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      commutes' := fun r ↦ Subtype.ext (AlgEquiv.commutes _ r) }
  AlgEquiv.ofAlgHom (toMap c) (toMap fun a ↦ (c a)⁻¹)
    (by
      ext a
      change nicholsDiagTwist q c (nicholsDiagTwist q (fun i ↦ (c i)⁻¹) a.1) = a.1
      rw [← nicholsDiagTwist_symm]
      exact (nicholsDiagTwist q c).apply_symm_apply a.1)
    (by
      ext a
      change nicholsDiagTwist q (fun i ↦ (c i)⁻¹) (nicholsDiagTwist q c a.1) = a.1
      rw [← nicholsDiagTwist_symm]
      exact (nicholsDiagTwist q c).symm_apply_apply a.1)

@[simp] theorem kerRightDiagTwist_coe (q : Matrix (Fin 2) (Fin 2) K) (c : Fin 2 → Kˣ)
    (a : kerRightSubalgebra q) :
    ((kerRightDiagTwist q c a : kerRightSubalgebra q) : NicholsAlgebra q) =
      nicholsDiagTwist q c a.1 := rfl

theorem ι_pow_eq_zero_of_quantumTruncOrder_eq_coe (q : Matrix (Fin 2) (Fin 2) K) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (q 0 0) = (N₀ : ℕ∞)) : ι q 0 ^ N₀ = 0 := by
  rw [ι_pow_eq_zero_iff]
  exact (qFactorial_eq_zero_iff_of_quantumTruncOrder_eq_coe hN₀ N₀).mpr le_rfl

theorem nicholsBraidedAdjoint_zero_mem_kerRightSubalgebra (q : Matrix (Fin 2) (Fin 2) K)
    {x : NicholsAlgebra q} (hx : x ∈ kerRightSubalgebra q) :
    nicholsBraidedAdjoint q 0 x ∈ kerRightSubalgebra q := by
  rw [mem_kerRightSubalgebra_iff] at hx ⊢
  rw [nicholsBraidedAdjoint_apply, map_sub, nicholsRightSkewDeriv_mul, nicholsRightSkewDeriv_mul,
    nicholsRightSkewDeriv_ι_self, one_mul, hx, mul_zero, add_zero,
    nicholsRightSkewDeriv_nicholsRowTwist, hx, map_zero, smul_zero, zero_mul, zero_add, mul_one,
    sub_self]

/-- In a rank-`2` Nichols algebra with finite truncation order at `0` and admissibility at `(0, 1)`,
`kerRightSubalgebra q` is generated as a `K`-algebra by the root vectors
`z_0, ..., z_m` (`m = rootStringLen q 0 1`). -/
theorem kerRightSubalgebra_eq_adjoin_rootVectors (q : Matrix (Fin 2) (Fin 2) K) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (q 0 0) = (N₀ : ℕ∞)) (hadm : IsAdmissibleAt q 0 1) :
    Algebra.adjoin K
      (Set.range fun k : Fin (rootStringLen q 0 1 + 1) ↦
        (⟨nicholsRootVector q 0 1 k.val,
          nicholsRightSkewDeriv_nicholsRootVector_eq_zero q (by decide : (0 : Fin 2) ≠ 1)
            k.val⟩ : kerRightSubalgebra q)) = ⊤ := by
  set m := rootStringLen q 0 1
  let zA : Fin (m + 1) → kerRightSubalgebra q := fun k ↦
    ⟨nicholsRootVector q 0 1 k.val,
      nicholsRightSkewDeriv_nicholsRootVector_eq_zero q (by decide : (0 : Fin 2) ≠ 1) k.val⟩
  set S : Subalgebra K (kerRightSubalgebra q) := Algebra.adjoin K (Set.range zA)
  have hrhoS : ∀ a : kerRightSubalgebra q, a ∈ S →
      (⟨nicholsRowTwist q 0 a.1, by
        rw [mem_kerRightSubalgebra_iff, nicholsRightSkewDeriv_nicholsRowTwist, a.2, map_zero,
          smul_zero]⟩ : kerRightSubalgebra q) ∈ S := by
    intro a ha
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨k, rfl⟩
      have heq : (⟨nicholsRowTwist q 0 (zA k).1, by
          rw [mem_kerRightSubalgebra_iff, nicholsRightSkewDeriv_nicholsRowTwist, (zA k).2,
            map_zero, smul_zero]⟩ : kerRightSubalgebra q) =
          (q 0 0 ^ k.val * q 0 1) • zA k := by
        ext; exact nicholsRowTwist_nicholsRootVector q 0 0 1 k.val
      rw [heq]
      exact S.smul_mem (Algebra.subset_adjoin ⟨k, rfl⟩) _
    · intro r
      have heq : (⟨nicholsRowTwist q 0 (algebraMap K (kerRightSubalgebra q) r).1, by
          rw [mem_kerRightSubalgebra_iff, nicholsRightSkewDeriv_nicholsRowTwist,
            (algebraMap K (kerRightSubalgebra q) r).2, map_zero, smul_zero]⟩ :
          kerRightSubalgebra q) = algebraMap K (kerRightSubalgebra q) r := by
        ext; exact AlgHom.commutes (nicholsRowTwist q 0) r
      rw [heq]
      exact S.algebraMap_mem r
    · intro x y _ _ ihx ihy
      have heq : (⟨nicholsRowTwist q 0 (x + y).1, by
          rw [mem_kerRightSubalgebra_iff, nicholsRightSkewDeriv_nicholsRowTwist, (x + y).2,
            map_zero, smul_zero]⟩ : kerRightSubalgebra q) =
          ⟨nicholsRowTwist q 0 x.1, by
            rw [mem_kerRightSubalgebra_iff, nicholsRightSkewDeriv_nicholsRowTwist, x.2, map_zero,
              smul_zero]⟩ +
          ⟨nicholsRowTwist q 0 y.1, by
            rw [mem_kerRightSubalgebra_iff, nicholsRightSkewDeriv_nicholsRowTwist, y.2, map_zero,
              smul_zero]⟩ := by ext; exact map_add _ _ _
      rw [heq]
      exact S.add_mem ihx ihy
    · intro x y _ _ ihx ihy
      have heq : (⟨nicholsRowTwist q 0 (x * y).1, by
          rw [mem_kerRightSubalgebra_iff, nicholsRightSkewDeriv_nicholsRowTwist, (x * y).2,
            map_zero, smul_zero]⟩ : kerRightSubalgebra q) =
          ⟨nicholsRowTwist q 0 x.1, by
            rw [mem_kerRightSubalgebra_iff, nicholsRightSkewDeriv_nicholsRowTwist, x.2, map_zero,
              smul_zero]⟩ *
          ⟨nicholsRowTwist q 0 y.1, by
            rw [mem_kerRightSubalgebra_iff, nicholsRightSkewDeriv_nicholsRowTwist, y.2, map_zero,
              smul_zero]⟩ := by ext; exact map_mul _ _ _
      rw [heq]
      exact S.mul_mem ihx ihy
  have hadS : ∀ a : kerRightSubalgebra q, a ∈ S →
      (⟨nicholsBraidedAdjoint q 0 a.1,
        nicholsBraidedAdjoint_zero_mem_kerRightSubalgebra q a.2⟩ : kerRightSubalgebra q) ∈ S := by
    intro a ha
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨k, rfl⟩
      by_cases hkm : k.val < m
      · have heq : (⟨nicholsBraidedAdjoint q 0 (zA k).1,
            nicholsBraidedAdjoint_zero_mem_kerRightSubalgebra q (zA k).2⟩ :
            kerRightSubalgebra q) = zA ⟨k.val + 1, by omega⟩ := by
          ext; exact (nicholsRootVector_succ q 0 1 k.val).symm
        rw [heq]
        exact Algebra.subset_adjoin ⟨⟨k.val + 1, by omega⟩, rfl⟩
      · have hkeq : k.val = m := by omega
        have heq : (⟨nicholsBraidedAdjoint q 0 (zA k).1,
            nicholsBraidedAdjoint_zero_mem_kerRightSubalgebra q (zA k).2⟩ :
            kerRightSubalgebra q) = 0 := by
          ext
          change nicholsBraidedAdjoint q 0 (nicholsRootVector q 0 1 k.val) = 0
          rw [← nicholsRootVector_succ, hkeq]
          exact nicholsRootVector_rootStringLen_succ_eq_zero (by decide : (0 : Fin 2) ≠ 1) hadm
        rw [heq]
        exact S.zero_mem
    · intro r
      have heq : (⟨nicholsBraidedAdjoint q 0 (algebraMap K (kerRightSubalgebra q) r).1,
          nicholsBraidedAdjoint_zero_mem_kerRightSubalgebra q
            (algebraMap K (kerRightSubalgebra q) r).2⟩ : kerRightSubalgebra q) = 0 := by
        ext
        change nicholsBraidedAdjoint q 0 (algebraMap K (NicholsAlgebra q) r) = 0
        rw [nicholsBraidedAdjoint_apply, AlgHom.commutes, Algebra.commutes, sub_self]
      rw [heq]
      exact S.zero_mem
    · intro x y _ _ ihx ihy
      have heq : (⟨nicholsBraidedAdjoint q 0 (x + y).1,
          nicholsBraidedAdjoint_zero_mem_kerRightSubalgebra q (x + y).2⟩ :
          kerRightSubalgebra q) =
          ⟨nicholsBraidedAdjoint q 0 x.1,
            nicholsBraidedAdjoint_zero_mem_kerRightSubalgebra q x.2⟩ +
          ⟨nicholsBraidedAdjoint q 0 y.1,
            nicholsBraidedAdjoint_zero_mem_kerRightSubalgebra q y.2⟩ := by
        ext; exact map_add _ _ _
      rw [heq]
      exact S.add_mem ihx ihy
    · intro x y hx _ ihx ihy
      have heq : (⟨nicholsBraidedAdjoint q 0 (x * y).1,
          nicholsBraidedAdjoint_zero_mem_kerRightSubalgebra q (x * y).2⟩ :
          kerRightSubalgebra q) =
          ⟨nicholsBraidedAdjoint q 0 x.1,
            nicholsBraidedAdjoint_zero_mem_kerRightSubalgebra q x.2⟩ * y +
          ⟨nicholsRowTwist q 0 x.1, by
            rw [mem_kerRightSubalgebra_iff, nicholsRightSkewDeriv_nicholsRowTwist, x.2, map_zero,
              smul_zero]⟩ *
          ⟨nicholsBraidedAdjoint q 0 y.1,
            nicholsBraidedAdjoint_zero_mem_kerRightSubalgebra q y.2⟩ := by
        ext; exact nicholsBraidedAdjoint_mul q 0 x.1 y.1
      rw [heq]
      exact S.add_mem (S.mul_mem ihx ‹y ∈ S›) (S.mul_mem (hrhoS x hx) ihy)
  let W : Submodule K (NicholsAlgebra q) :=
    LinearMap.range ((kerRightMulLinearMap q N₀).comp (LinearMap.pi fun r ↦ S.val.toLinearMap.comp
      (LinearMap.proj r)))
  have hmemW : ∀ (a : kerRightSubalgebra q) (r : Fin N₀), a ∈ S →
      a.1 * ι q 0 ^ r.val ∈ W := fun a r ha ↦ by
    refine ⟨fun s ↦ if s = r then ⟨a, ha⟩ else 0, ?_⟩
    rw [LinearMap.comp_apply, kerRightMulLinearMap_apply]
    simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      AlgHom.toLinearMap_apply, Subalgebra.coe_val]
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hsr; simp [hsr]
    · intro hnot; exact absurd (Finset.mem_univ r) hnot
  have hN₀_pos : 0 < N₀ := by have := two_le_of_quantumTruncOrder_eq_coe hN₀; omega
  have h1W : (1 : NicholsAlgebra q) ∈ W := by
    have h := hmemW 1 ⟨0, hN₀_pos⟩ S.one_mem
    simpa using h
  have hmul0 : ∀ x ∈ W, ι q 0 * x ∈ W := by
    rintro _ ⟨f, rfl⟩
    change ι q 0 * ∑ r : Fin N₀, (f r : kerRightSubalgebra q).1 * ι q 0 ^ r.val ∈ W
    have hsum : ∀ (t : Finset (Fin N₀)),
        ι q 0 * ∑ r ∈ t, (f r : kerRightSubalgebra q).1 * ι q 0 ^ r.val ∈ W := fun t ↦ by
      classical
      induction t using Finset.induction_on with
      | empty => simp [W.zero_mem]
      | insert r t hr iht =>
        rw [Finset.sum_insert hr, mul_add]
        refine W.add_mem ?_ iht
        have hcomm : ι q 0 * ((f r : kerRightSubalgebra q).1 * ι q 0 ^ r.val) =
            nicholsBraidedAdjoint q 0 (f r : kerRightSubalgebra q).1 * ι q 0 ^ r.val +
              nicholsRowTwist q 0 (f r : kerRightSubalgebra q).1 * ι q 0 ^ (r.val + 1) := by
          rw [nicholsBraidedAdjoint_apply, sub_mul, mul_assoc, mul_assoc, ← pow_succ']
          abel
        rw [hcomm]
        refine W.add_mem (hmemW ⟨_, nicholsBraidedAdjoint_zero_mem_kerRightSubalgebra q (f r).1.2⟩
          r (hadS (f r).1 (f r).2)) ?_
        by_cases hrlt : r.val + 1 < N₀
        · exact hmemW ⟨_, by
            rw [mem_kerRightSubalgebra_iff, nicholsRightSkewDeriv_nicholsRowTwist, (f r).1.2,
              map_zero, smul_zero]⟩ ⟨r.val + 1, hrlt⟩ (hrhoS (f r).1 (f r).2)
        · have hreq : r.val + 1 = N₀ := by omega
          rw [hreq, ι_pow_eq_zero_of_quantumTruncOrder_eq_coe q hN₀, mul_zero]
          exact W.zero_mem
    exact hsum Finset.univ
  have hmul1 : ∀ x ∈ W, ι q 1 * x ∈ W := by
    rintro _ ⟨f, rfl⟩
    change ι q 1 * ∑ r : Fin N₀, (f r : kerRightSubalgebra q).1 * ι q 0 ^ r.val ∈ W
    have hsum : ∀ (t : Finset (Fin N₀)),
        ι q 1 * ∑ r ∈ t, (f r : kerRightSubalgebra q).1 * ι q 0 ^ r.val ∈ W := fun t ↦ by
      classical
      induction t using Finset.induction_on with
      | empty => simp [W.zero_mem]
      | insert r t hr iht =>
        rw [Finset.sum_insert hr, mul_add]
        refine W.add_mem ?_ iht
        have hz0 : (zA ⟨0, Nat.succ_pos m⟩).1 = ι q 1 := nicholsRootVector_zero q 0 1
        rw [← hz0, ← mul_assoc]
        exact hmemW (zA ⟨0, Nat.succ_pos m⟩ * (f r).1) r
          (S.mul_mem (Algebra.subset_adjoin ⟨⟨0, Nat.succ_pos m⟩, rfl⟩) (f r).2)
    exact hsum Finset.univ
  have hall : ∀ u : FreeAlgebra K (Fin 2), ∀ x ∈ W, mk q u * x ∈ W := fun u ↦ by
    induction u using FreeAlgebra.induction with
    | grade0 r =>
      intro x hx
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact W.smul_mem r hx
    | grade1 a =>
      intro x hx
      rcases fin2_eq_zero_or_one a with rfl | rfl
      · exact hmul0 x hx
      · exact hmul1 x hx
    | mul u v ihu ihv =>
      intro x hx
      rw [map_mul, mul_assoc]
      exact ihu _ (ihv x hx)
    | add u v ihu ihv =>
      intro x hx
      rw [map_add, add_mul]
      exact W.add_mem (ihu x hx) (ihv x hx)
  rw [eq_top_iff]
  intro a _
  obtain ⟨u, hu⟩ := mk_surjective q a.1
  have haW : a.1 ∈ W := by
    have := hall u 1 h1W
    rwa [hu, mul_one] at this
  obtain ⟨f, hf⟩ := haW
  have hEq : kerRightMulLinearMap q N₀ (fun r ↦ (f r : kerRightSubalgebra q)) =
      kerRightMulLinearMap q N₀ (fun r ↦ if r.val = 0 then a else 0) := by
    rw [kerRightMulLinearMap_apply, kerRightMulLinearMap_apply]
    have hfl : (∑ r : Fin N₀, (f r : kerRightSubalgebra q).1 * ι q 0 ^ r.val) = a.1 := by
      rw [LinearMap.comp_apply, kerRightMulLinearMap_apply] at hf
      simpa only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        AlgHom.toLinearMap_apply, Subalgebra.coe_val] using hf
    rw [hfl, Finset.sum_eq_single ⟨0, hN₀_pos⟩]
    · simp
    · intro r _ hr
      have hr0 : r.val ≠ 0 := fun h ↦ hr (Fin.ext h)
      simp [hr0]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hfun := (kerRightMulLinearMap_bijective q hN₀).1 hEq
  have h0 := congrFun hfun ⟨0, hN₀_pos⟩
  simp only [↓reduceIte] at h0
  rw [← h0]
  exact (f ⟨0, hN₀_pos⟩).2

theorem iterate_nicholsRightSkewDeriv_zero_mul_right_ker (q : Matrix (Fin 2) (Fin 2) K) (n : ℕ)
    (x : NicholsAlgebra q) {y : NicholsAlgebra q} (hy : y ∈ kerRightSubalgebra q) :
    (nicholsRightSkewDeriv q 0)^[n] (x * y) =
      (nicholsRightSkewDeriv q 0)^[n] x * (nicholsRowTwist q 0)^[n] y := by
  rw [iterate_nicholsRightSkewDeriv_mul, Finset.sum_eq_single n]
  · simp
  · intro j hj hjn
    have hpos : 0 < n - j := by
      have := Finset.mem_range.mp hj; omega
    have hzero : (nicholsRightSkewDeriv q 0)^[n - j] y = 0 := by
      rw [show n - j = (n - j - 1) + 1 by omega, Function.iterate_add_apply, Function.iterate_one,
        (mem_kerRightSubalgebra_iff q).mp hy]
      exact iterate_linearMap_zero (nicholsRightSkewDeriv q 0) _
    rw [hzero, iterate_algHom_zero (nicholsRowTwist q 0) j, mul_zero, smul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot

theorem iterate_nicholsRightSkewDeriv_zero_mul_left_ker (q : Matrix (Fin 2) (Fin 2) K) (n : ℕ)
    {x : NicholsAlgebra q} (hx : x ∈ kerRightSubalgebra q) (y : NicholsAlgebra q) :
    (nicholsRightSkewDeriv q 0)^[n] (x * y) = x * (nicholsRightSkewDeriv q 0)^[n] y := by
  rw [iterate_nicholsRightSkewDeriv_mul, Finset.sum_eq_single 0]
  · simp
  · intro j hj hj0
    have hzero : (nicholsRightSkewDeriv q 0)^[j] x = 0 := by
      rw [show j = (j - 1) + 1 by omega, Function.iterate_add_apply, Function.iterate_one,
        (mem_kerRightSubalgebra_iff q).mp hx]
      exact iterate_linearMap_zero (nicholsRightSkewDeriv q 0) _
    rw [hzero, zero_mul, smul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hnot

theorem iterate_nicholsRightSkewDeriv_zero_one_mul (q : Matrix (Fin 2) (Fin 2) K) (n : ℕ)
    {a b : NicholsAlgebra q} (ha : a ∈ kerRightSubalgebra q) (hb : b ∈ kerRightSubalgebra q) :
    (nicholsRightSkewDeriv q 0)^[n] (nicholsRightSkewDeriv q 1 (a * b)) =
      (nicholsRightSkewDeriv q 0)^[n] (nicholsRightSkewDeriv q 1 a) *
          (nicholsRowTwist q 0)^[n] (nicholsRowTwist q 1 b) +
        a * (nicholsRightSkewDeriv q 0)^[n] (nicholsRightSkewDeriv q 1 b) := by
  have hrb : nicholsRowTwist q 1 b ∈ kerRightSubalgebra q := by
    rw [mem_kerRightSubalgebra_iff, nicholsRightSkewDeriv_nicholsRowTwist,
      (mem_kerRightSubalgebra_iff q).mp hb, map_zero, smul_zero]
  rw [nicholsRightSkewDeriv_mul, iterate_linearMap_add,
    iterate_nicholsRightSkewDeriv_zero_mul_right_ker q n _ hrb,
    iterate_nicholsRightSkewDeriv_zero_mul_left_ker q n ha]

/-- For every `a ∈ kerRightSubalgebra q`, `(∂_0^R)^[m + 1] (∂_1^R a) = 0`. -/
theorem iterate_nicholsRightSkewDeriv_zero_succ_one_eq_zero (q : Matrix (Fin 2) (Fin 2) K)
    {N₀ : ℕ} (hN₀ : quantumTruncOrder (q 0 0) = (N₀ : ℕ∞)) (hadm : IsAdmissibleAt q 0 1)
    (a : kerRightSubalgebra q) :
    (nicholsRightSkewDeriv q 0)^[rootStringLen q 0 1 + 1] (nicholsRightSkewDeriv q 1 a.1) = 0 := by
  set m := rootStringLen q 0 1
  have hmem : a ∈ Algebra.adjoin K
      (Set.range fun k : Fin (m + 1) ↦
        (⟨nicholsRootVector q 0 1 k.val,
          nicholsRightSkewDeriv_nicholsRootVector_eq_zero q (by decide : (0 : Fin 2) ≠ 1)
            k.val⟩ : kerRightSubalgebra q)) := by
    rw [kerRightSubalgebra_eq_adjoin_rootVectors q hN₀ hadm]
    trivial
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨k, rfl⟩
    change (nicholsRightSkewDeriv q 0)^[m + 1]
      (nicholsRightSkewDeriv q 1 (nicholsRootVector q 0 1 k.val)) = 0
    rw [nicholsRightSkewDeriv_one_nicholsRootVector, iterate_linearMap_smul,
      iterate_nicholsRightSkewDeriv_zero_ι_pow_self_of_lt q k.isLt, smul_zero]
  · intro r
    change (nicholsRightSkewDeriv q 0)^[m + 1]
      (nicholsRightSkewDeriv q 1 (algebraMap K (NicholsAlgebra q) r)) = 0
    rw [Algebra.algebraMap_eq_smul_one, map_smul, nicholsRightSkewDeriv_one, smul_zero]
    exact iterate_linearMap_zero (nicholsRightSkewDeriv q 0) _
  · intro x y _ _ ihx ihy
    change (nicholsRightSkewDeriv q 0)^[m + 1] (nicholsRightSkewDeriv q 1 (x.1 + y.1)) = 0
    rw [map_add, iterate_linearMap_add, ihx, ihy, add_zero]
  · intro x y _ _ ihx ihy
    change (nicholsRightSkewDeriv q 0)^[m + 1] (nicholsRightSkewDeriv q 1 (x.1 * y.1)) = 0
    rw [iterate_nicholsRightSkewDeriv_zero_one_mul q (m + 1) x.2 y.2, ihx, ihy, zero_mul,
      mul_zero, add_zero]

/-- Noncommutative $q$-binomial expansion: if `y * x = v • (x * y)` in a `K`-algebra, then
`(x + y)^n = ∑ j ≤ n, qBinom v n j • (x^(n - j) * y^j)`. -/
theorem add_pow_of_mul_eq_smul_mul {B : Type*} [Ring B] [Algebra K B] {v : K}
    {x y : B} (hxy : y * x = v • (x * y)) (n : ℕ) :
    (x + y) ^ n =
      ∑ j ∈ Finset.range (n + 1), QAnalogue.qBinom v n j • (x ^ (n - j) * y ^ j) := by
  have hyx_pow : ∀ j : ℕ, y ^ j * x = v ^ j • (x * y ^ j) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, mul_assoc, hxy, Algebra.mul_smul_comm, ← mul_assoc, ih,
        Algebra.smul_mul_assoc, smul_smul, mul_assoc, ← pow_succ', pow_succ']
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, mul_add, Finset.sum_mul, Finset.sum_mul]
    have h1 : (∑ j ∈ Finset.range (n + 1), QAnalogue.qBinom v n j • (x ^ (n - j) * y ^ j) * x) =
        ∑ j ∈ Finset.range (n + 2),
          (v ^ j * QAnalogue.qBinom v n j) • (x ^ (n + 1 - j) * y ^ j) := by
      rw [Finset.sum_range_succ _ (n + 1),
        QAnalogue.qBinom_eq_zero_of_lt v (Nat.lt_succ_self n), mul_zero, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Algebra.smul_mul_assoc, mul_assoc, hyx_pow j, Algebra.mul_smul_comm, smul_smul,
        ← mul_assoc, ← pow_succ, show n - j + 1 = n + 1 - j by omega, mul_comm (v ^ j)]
    have h2 : (∑ j ∈ Finset.range (n + 1), QAnalogue.qBinom v n j • (x ^ (n - j) * y ^ j) * y) =
        ∑ j ∈ Finset.range (n + 2),
          (if j = 0 then 0 else QAnalogue.qBinom v n (j - 1)) • (x ^ (n + 1 - j) * y ^ j) := by
      rw [Finset.sum_range_succ' _ (n + 1)]
      simp only [↓reduceIte, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_succ_eq_sub, Nat.sub_zero,
        Algebra.smul_mul_assoc, mul_assoc, ← pow_succ]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases j with
    | zero => simp
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ← add_smul,
        QAnalogue.qBinom_succ_succ]

end ReflectionAlgebra

end NicholsAlgebra
