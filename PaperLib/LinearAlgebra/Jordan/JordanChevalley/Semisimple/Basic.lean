module

public import Mathlib.Algebra.Lie.AdjointAction.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.LinearAlgebra.JordanChevalley.Prod

import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Dual.Exp
import TauCeti.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.Semisimple

/-!
# Closure Properties, Contragredient Duality, and Split Commuting Operations

This module develops functorial closure properties of semisimple and nilpotent linear
endomorphisms, characteristic-free contragredient duality, and commuting operations and adjoint
actions for split semisimple endomorphisms over arbitrary fields:
1. Surjective intertwiners (`PaperLib.Module.End.IsSemisimple.of_surjective`), invariant
   quotients (`PaperLib.Module.End.IsSemisimple.mapQ`), retracts
   (`PaperLib.Module.End.IsSemisimple.of_retract`), binary products
   (`PaperLib.Module.End.isSemisimple_prodMap_iff`, `PaperLib.LinearMap.isNilpotent_prodMap_iff`),
   external direct sums (`PaperLib.Module.End.isSemisimple_lmap_iff`,
   `PaperLib.DirectSum.isNilpotent_lmap_iff`), and finite dependent products
   (`PaperLib.Module.End.isSemisimple_piMap_iff`, `PaperLib.LinearMap.isNilpotent_piMap_iff`).
2. Characteristic-free contragredient transposes (`PaperLib.Module.End.aeval_dualMap`,
   `PaperLib.LinearMap.dualMap_injective`, `PaperLib.Module.End.isNilpotent_dualMap_iff`,
   `PaperLib.Module.End.minpoly_dualMap`, `PaperLib.Module.End.isSemisimple_dualMap_iff`) and
   `GeneralLinearGroup` semisimplicity and unipotence equivalences without `[PerfectField K]`.
3. Simultaneous eigenspaces (`PaperLib.Module.End.iSup_inf_eigenspace_eq_top_of_commute`), `f + g`,
   `f - g`, `f * g`, and `LieAlgebra.ad K (Module.End K V) s` semisimplicity for split
   endomorphisms over arbitrary fields without `[PerfectField K]`.

All results are proved from standard Lean axioms without additional assumptions.

## Main declarations

- `PaperLib.Module.End.IsSemisimple.of_surjective`, `PaperLib.Module.End.IsSemisimple.mapQ`,
  `PaperLib.Module.End.IsSemisimple.of_retract`,
  `PaperLib.Module.End.IsSemisimple.of_retract_or_section`,
  `PaperLib.Module.End.isSemisimple_prodMap_iff`, `PaperLib.Module.End.isSemisimple_lmap_iff`,
  `PaperLib.Module.End.isSemisimple_piMap_iff`,
  `PaperLib.Module.End.isSemisimple_directSum_pi_tfae`.
- `PaperLib.Module.End.aeval_dualMap`, `PaperLib.LinearMap.dualMap_injective`,
  `PaperLib.Module.End.isNilpotent_dualMap_iff`, `PaperLib.Module.End.minpoly_dualMap`,
  `PaperLib.Module.End.isSemisimple_dualMap_iff`,
  `PaperLib.LinearMap.GeneralLinearGroup.isSemisimple_ofLinearEquiv_dualMap_iff`,
  `PaperLib.LinearMap.GeneralLinearGroup.isSemisimple_ofLinearEquiv_symm_dualMap_iff`.
- `PaperLib.Module.End.iSup_inf_eigenspace_eq_top_of_commute`,
  `PaperLib.Module.End.iSup_eigenspace_add_eq_top_of_commute`,
  `PaperLib.Module.End.iSup_eigenspace_sub_eq_top_of_commute`,
  `PaperLib.Module.End.iSup_eigenspace_mul_eq_top_of_commute`,
  `PaperLib.Module.End.iSup_eigenspace_eq_top_of_aeval_prod_X_sub_C`,
  `PaperLib.Module.End.iSup_eigenspace_ad_eq_top`,
  `PaperLib.Module.End.isSemisimple_ad_of_iSup_eigenspace_eq_top`.

## References

* N. Bourbaki, *Algebra II. Chapters 4–7*, Elements of Mathematics, Springer-Verlag, Berlin (1990),
  ISBN 3-540-19375-8.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Graduate Texts in
  Mathematics 9, Springer-Verlag, New York–Berlin (1972), doi:10.1007/978-1-4612-6398-2.
* A. Borel, *Linear Algebraic Groups*, 2nd ed., Graduate Texts in Mathematics 126, Springer,
  New York (1991), doi:10.1007/978-1-4612-0941-6.
-/

public section

namespace PaperLib

open _root_.DirectSum _root_.Module _root_.Polynomial

/-! ### 1. Surjective intertwiners, invariant quotients, retracts, products, and direct sums -/

namespace LinearMap

open _root_.LinearMap

section BinaryProd

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

private lemma prodMap_pow_eq (f : End R M) (g : End R N) (k : ℕ) :
    (f.prodMap g) ^ k = (f ^ k).prodMap (g ^ k) := by
  induction k with
  | zero => exact prodMap_one.symm
  | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih, prodMap_mul]

/-- A componentwise product of linear endomorphisms is nilpotent if and only if both factors are
nilpotent. -/
@[grind =]
theorem isNilpotent_prodMap_iff {f : End R M} {g : End R N} :
    IsNilpotent (f.prodMap g) ↔ IsNilpotent f ∧ IsNilpotent g := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨hf, hg⟩ ↦ hf.prodMap hg⟩
  rw [prodMap_pow_eq] at hk
  refine ⟨⟨k, _root_.LinearMap.ext fun x ↦
      congr_arg Prod.fst (_root_.LinearMap.congr_fun hk (x, 0))⟩,
    ⟨k, _root_.LinearMap.ext fun y ↦
      congr_arg Prod.snd (_root_.LinearMap.congr_fun hk (0, y))⟩⟩

end BinaryProd

section DependentPi

variable {R ι : Type*} [Semiring R] {M : ι → Type*} [(i : ι) → AddCommMonoid (M i)]
  [(i : ι) → Module R (M i)]

/-- Componentwise powers of `LinearMap.piMap f` equal `LinearMap.piMap (fun i ↦ f i ^ k)`. -/
@[simp, grind =]
theorem piMap_pow (f : (i : ι) → End R (M i)) (k : ℕ) :
    (_root_.LinearMap.piMap f) ^ k = _root_.LinearMap.piMap fun i ↦ f i ^ k := by
  induction k with
  | zero => ext x i; rfl
  | succ k ih => ext x i; simp [pow_succ', ih]

/-- On a finite dependent product of modules, `LinearMap.piMap f` is nilpotent if and only if
every coordinate endomorphism `f i` is nilpotent. -/
@[grind =]
theorem isNilpotent_piMap_iff [Finite ι] {f : (i : ι) → End R (M i)} :
    IsNilpotent (_root_.LinearMap.piMap f) ↔ ∀ i, IsNilpotent (f i) := by
  classical
  refine ⟨fun ⟨k, hk⟩ i ↦ ⟨k, _root_.LinearMap.ext fun x ↦ by
    simpa [piMap_pow] using
      congr_fun (_root_.LinearMap.congr_fun hk (Pi.single i x)) i⟩, fun hf ↦ ?_⟩
  cases nonempty_fintype ι
  choose n hn using hf
  refine ⟨Finset.univ.sup n, ?_⟩
  rw [piMap_pow]
  refine _root_.LinearMap.ext fun x ↦ funext fun i ↦ ?_
  change (f i ^ Finset.univ.sup n) (x i) = 0
  rw [← Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ i)), pow_add, hn i, mul_zero]
  rfl

end DependentPi

end LinearMap

namespace DirectSum

open _root_.DirectSum

variable {R ι : Type*} [Semiring R] {M : ι → Type*} [(i : ι) → AddCommMonoid (M i)]
  [(i : ι) → Module R (M i)]

/-- Summandwise powers of `DirectSum.lmap f` equal `DirectSum.lmap (fun i ↦ f i ^ k)`. -/
@[simp, grind =]
theorem lmap_pow (f : (i : ι) → End R (M i)) (k : ℕ) :
    (_root_.DirectSum.lmap f) ^ k = _root_.DirectSum.lmap fun i ↦ f i ^ k := by
  induction k with
  | zero => ext x; simp
  | succ k ih => ext x; simp [pow_succ', ih]

/-- On a finite external direct sum of modules, `DirectSum.lmap f` is nilpotent if and only if
every summand endomorphism `f i` is nilpotent. -/
@[grind =]
theorem isNilpotent_lmap_iff [Finite ι] {f : (i : ι) → End R (M i)} :
    IsNilpotent (_root_.DirectSum.lmap f) ↔ ∀ i, IsNilpotent (f i) := by
  classical
  refine ⟨fun ⟨k, hk⟩ i ↦ ⟨k, _root_.LinearMap.ext fun x ↦ ?_⟩, fun hf ↦ ?_⟩
  · simpa [lmap_pow] using
      (by rw [hk]; rfl : ((_root_.DirectSum.lmap f ^ k) (lof R ι M i x)) i = 0)
  · cases nonempty_fintype ι
    choose n hn using hf
    refine ⟨Finset.univ.sup n, ?_⟩
    rw [lmap_pow]
    ext i x
    have hpow : f i ^ Finset.univ.sup n = 0 := by
      rw [← Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ i)), pow_add, hn i, mul_zero]
    simp [hpow]

end DirectSum

namespace Module.End

open _root_.Module.End

section Intertwiners

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **Semisimplicity descends along a surjective intertwiner.** If `p : M →ₗ[R] N` is surjective
and satisfies `p ∘ₗ f = g ∘ₗ p`, and `f` is semisimple, then `g` is semisimple. -/
theorem IsSemisimple.of_surjective {f : End R M} {g : End R N} (hf : f.IsSemisimple)
    (p : M →ₗ[R] N) (hp : Function.Surjective p) (hcomm : p ∘ₗ f = g ∘ₗ p) :
    g.IsSemisimple := by
  have : IsSemisimpleModule R[X] (AEval' f) := hf
  let P : AEval' f →ₗ[R[X]] AEval' g :=
    _root_.LinearMap.ofAEval _ ((AEval'.of g).toLinearMap ∘ₗ p) fun x ↦ by
      simpa [AEval'.X_smul_of] using congr(AEval'.of g ($hcomm x))
  have hsurj : Function.Surjective P :=
    (AEval'.of g).surjective.comp hp |>.comp (AEval'.of f).symm.surjective
  exact IsSemisimpleModule.congr (P.quotKerEquivOfSurjective hsurj).symm

/-- **Semisimplicity passes to quotient modules modulo invariant submodules.** If `W` is an
`f`-invariant submodule of `M` (`W ≤ W.comap f`) and `f` is semisimple, then the induced quotient
endomorphism `W.mapQ W f hW` on `M ⧸ W` is semisimple. -/
theorem IsSemisimple.mapQ {f : End R M} (hf : f.IsSemisimple) (W : Submodule R M)
    (hW : W ≤ W.comap f) : IsSemisimple (W.mapQ W f hW) :=
  IsSemisimple.of_surjective hf W.mkQ (Submodule.mkQ_surjective W)
    (_root_.LinearMap.ext fun _ ↦ rfl)

/-- **Semisimplicity passes to equivariant linear retracts.** If `r ∘ₗ i = id` and `r` intertwines
a semisimple endomorphism `f` with `g`, then `g` is semisimple. -/
theorem IsSemisimple.of_retract {f : End R M} {g : End R N} (hf : f.IsSemisimple)
    (i : N →ₗ[R] M) (r : M →ₗ[R] N) (hri : r ∘ₗ i = _root_.LinearMap.id)
    (hcomm : r ∘ₗ f = g ∘ₗ r) : g.IsSemisimple :=
  IsSemisimple.of_surjective hf r (_root_.LinearMap.surjective_of_comp_eq_id i r hri) hcomm

/-- **Semisimplicity passes to linear retracts and sections.** If `r ∘ₗ i = id` and either `r`
intertwines `f` with `g` (`r ∘ₗ f = g ∘ₗ r`) or `i` intertwines `g` with `f` (`f ∘ₗ i = i ∘ₗ g`),
and `f` is semisimple, then `g` is semisimple. -/
theorem IsSemisimple.of_retract_or_section {f : End R M} {g : End R N} (hf : f.IsSemisimple)
    (i : N →ₗ[R] M) (r : M →ₗ[R] N) (hri : r ∘ₗ i = _root_.LinearMap.id)
    (hcomm : r ∘ₗ f = g ∘ₗ r ∨ f ∘ₗ i = i ∘ₗ g) : g.IsSemisimple :=
  hcomm.elim (IsSemisimple.of_retract hf i r hri) fun hi ↦
    hf.of_injective i (_root_.LinearMap.injective_of_comp_eq_id i r hri) hi.symm

/-- A componentwise product `f.prodMap g` of linear endomorphisms is semisimple if and only if
both `f` and `g` are semisimple. -/
@[grind =]
theorem isSemisimple_prodMap_iff {f : End R M} {g : End R N} :
    IsSemisimple (f.prodMap g) ↔ f.IsSemisimple ∧ g.IsSemisimple := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hf, hg⟩ ↦ hf.prodMap hg⟩
  · exact h.of_injective (_root_.LinearMap.inl R M N) _root_.LinearMap.inl_injective
      (by ext x <;> simp)
  · exact h.of_injective (_root_.LinearMap.inr R M N) _root_.LinearMap.inr_injective
      (by ext y <;> simp)

end Intertwiners

section IndexedSums

variable {R ι : Type*} [CommRing R] {M : ι → Type*} [(i : ι) → AddCommGroup (M i)]
  [(i : ι) → Module R (M i)]

/-- The external direct-sum endomorphism `DirectSum.lmap f` on `⨁ i, M i` is semisimple if and
only if every summand endomorphism `f i` is semisimple (with no finiteness assumption on `ι`). -/
@[grind =]
theorem isSemisimple_lmap_iff {f : (i : ι) → End R (M i)} :
    IsSemisimple (_root_.DirectSum.lmap f) ↔ ∀ i, (f i).IsSemisimple := by
  classical
  refine ⟨fun hf i ↦ hf.of_injective (_root_.DirectSum.lof R ι M i)
    (DFinsupp.single_injective (β := M) (i := i)) (by ext x; simp), fun hf ↦ ?_⟩
  have : ∀ i, IsSemisimpleModule R[X] (AEval' (f i)) := hf
  let e0 : (⨁ i, M i) ≃ₗ[R] (Π₀ i, AEval' (f i)) :=
    DFinsupp.mapRange.linearEquiv fun i ↦ AEval'.of (f i)
  refine IsSemisimpleModule.congr (_root_.LinearEquiv.ofAEval _ e0 fun x ↦ ?_)
  ext i
  change AEval'.of (f i) ((_root_.DirectSum.lmap f x) i) = (X : R[X]) • AEval'.of (f i) (x i)
  rw [_root_.DirectSum.lmap_apply, AEval'.X_smul_of]

/-- On a finite dependent product `(i : ι) → M i`, the coordinatewise endomorphism
`LinearMap.piMap f` is semisimple if and only if every coordinate endomorphism `f i` is
semisimple. -/
@[grind =]
theorem isSemisimple_piMap_iff [Finite ι] {f : (i : ι) → End R (M i)} :
    IsSemisimple (_root_.LinearMap.piMap f) ↔ ∀ i, (f i).IsSemisimple := by
  classical
  refine ⟨fun hf i ↦ hf.of_injective (_root_.LinearMap.single R M i)
    (Pi.single_injective (M := M) i)
    (_root_.LinearMap.ext fun x ↦ funext fun j ↦
      (Pi.apply_single (fun k ↦ f k) (fun k ↦ map_zero (f k)) i x j).symm), fun hf ↦ ?_⟩
  have : ∀ i, IsSemisimpleModule R[X] (AEval' (f i)) := hf
  let e0 : ((i : ι) → M i) ≃ₗ[R] ((i : ι) → AEval' (f i)) :=
    LinearEquiv.piCongrRight fun i ↦ AEval'.of (f i)
  exact IsSemisimpleModule.congr
    (_root_.LinearEquiv.ofAEval _ e0 fun x ↦ funext fun i ↦ by simp [e0, AEval'.X_smul_of])

/-- Over any commutative ring `R` and finite index type `ι`, semisimplicity of `DirectSum.lmap f`
on `⨁ i, M i`, semisimplicity of `LinearMap.piMap f` on `(i : ι) → M i`, and coordinatewise
semisimplicity `∀ i, (f i).IsSemisimple` are all equivalent. -/
theorem isSemisimple_directSum_pi_tfae [Finite ι] (f : (i : ι) → End R (M i)) :
    List.TFAE [IsSemisimple (_root_.DirectSum.lmap f),
      IsSemisimple (_root_.LinearMap.piMap f), ∀ i, (f i).IsSemisimple] := by
  tfae_have 1 ↔ 3 := isSemisimple_lmap_iff
  tfae_have 2 ↔ 3 := isSemisimple_piMap_iff
  tfae_finish

end IndexedSums

end Module.End

namespace LinearMap.GeneralLinearGroup

open _root_.LinearMap _root_.LinearMap.GeneralLinearGroup

variable {R V W : Type*}

/-- A product automorphism `prodMap g h` is unipotent if and only if both `g` and `h` are
unipotent. -/
@[grind =]
theorem isUnipotent_prodMap_iff [Semiring R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {g : GeneralLinearGroup R V} {h : GeneralLinearGroup R W} :
    IsUnipotent (_root_.LinearMap.GeneralLinearGroup.prodMap g h) ↔
      IsUnipotent g ∧ IsUnipotent h := by
  rw [isUnipotent_def, isUnipotent_def, isUnipotent_def,
    _root_.LinearMap.GeneralLinearGroup.coe_prodMap]
  have hsub : ((g : End R V).prodMap (h : End R W)) - 1 =
      ((g : End R V) - 1).prodMap ((h : End R W) - 1) := by ext x <;> simp
  rw [hsub, PaperLib.LinearMap.isNilpotent_prodMap_iff]

/-- A product automorphism `prodMap g h` is semisimple if and only if both `g` and `h` are
semisimple. -/
@[grind =]
theorem isSemisimple_prodMap_iff [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {g : GeneralLinearGroup R V} {h : GeneralLinearGroup R W} :
    IsSemisimple (_root_.LinearMap.GeneralLinearGroup.prodMap g h) ↔
      IsSemisimple g ∧ IsSemisimple h := by
  rw [isSemisimple_def, isSemisimple_def, isSemisimple_def,
    _root_.LinearMap.GeneralLinearGroup.coe_prodMap,
    PaperLib.Module.End.isSemisimple_prodMap_iff]

end LinearMap.GeneralLinearGroup

/-! ### 2. Contragredient duals and transposes over arbitrary fields without perfectness -/

namespace LinearMap

open _root_.LinearMap

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Over a field `K` (with no finite-dimensionality assumption on `V` or `W`), linear map
transposition `LinearMap.dualMap : (V →ₗ[K] W) → (Dual K W →ₗ[K] Dual K V)` is injective. -/
theorem dualMap_injective :
    Function.Injective
      (_root_.LinearMap.dualMap : (V →ₗ[K] W) → (Dual K W →ₗ[K] Dual K V)) := by
  intro f g hfg
  rw [← sub_eq_zero]
  by_contra hne
  obtain ⟨x, hx⟩ : ∃ x : V, (f - g) x ≠ 0 := by
    by_contra! hall; exact hne (_root_.LinearMap.ext hall)
  obtain ⟨φ, hφ⟩ := _root_.Module.Projective.exists_dual_ne_zero K hx
  exact hφ (by
    simpa [sub_eq_zero] using DFunLike.congr_fun (_root_.LinearMap.congr_fun hfg φ) x)

/-- Over a field `K`, the transpose `f.dualMap` vanishes if and only if `f = 0`. -/
@[simp, grind =]
theorem dualMap_eq_zero_iff (f : V →ₗ[K] W) : f.dualMap = 0 ↔ f = 0 :=
  ⟨fun h ↦ dualMap_injective (by rw [h]; ext; simp), fun h ↦ by rw [h]; ext; simp⟩

end LinearMap

namespace Module.End

open _root_.Module.End

section DualCommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Polynomial evaluation commutes with taking the transpose endomorphism `f.dualMap` over any
commutative ring `R`. -/
theorem aeval_dualMap (f : End R M) (P : R[X]) :
    aeval f.dualMap P = (aeval f P).dualMap := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]; ext φ x; simp
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul,
      ← _root_.LinearMap.dualMap_pow]
    ext φ x; simp

end DualCommRing

section DualField

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Over an arbitrary field `K`, the `k`-th power of the transpose `f.dualMap` vanishes if and
only if `f ^ k = 0`. -/
@[simp, grind =]
theorem dualMap_pow_eq_zero_iff (f : End K V) (k : ℕ) : f.dualMap ^ k = 0 ↔ f ^ k = 0 := by
  rw [← _root_.LinearMap.dualMap_pow, PaperLib.LinearMap.dualMap_eq_zero_iff]

/-- Over an arbitrary field `K` and a `K`-vector space `V` of arbitrary dimension, the transpose
`f.dualMap` is nilpotent if and only if `f` is nilpotent. -/
@[simp, grind =]
theorem isNilpotent_dualMap_iff (f : End K V) : IsNilpotent f.dualMap ↔ IsNilpotent f := by
  simp only [IsNilpotent, dualMap_pow_eq_zero_iff]

/-- Over an arbitrary field `K`, an endomorphism `f` and its transpose `f.dualMap` have identical
nilpotency index. -/
@[simp, grind =]
theorem nilpotencyClass_dualMap (f : End K V) :
    nilpotencyClass f.dualMap = nilpotencyClass f := by
  simp only [nilpotencyClass, dualMap_pow_eq_zero_iff]

/-- Over an arbitrary field `K` and a `K`-vector space `V` of arbitrary dimension, the minimal
polynomial of the transpose `f.dualMap` equals the minimal polynomial of `f`. -/
@[simp, grind =]
theorem minpoly_dualMap (f : End K V) : minpoly K f.dualMap = minpoly K f := by
  have haeval : ∀ P : K[X], aeval f.dualMap P = 0 ↔ aeval f P = 0 := fun P ↦ by
    rw [aeval_dualMap, PaperLib.LinearMap.dualMap_eq_zero_iff]
  have hint : IsIntegral K f.dualMap ↔ IsIntegral K f :=
    exists_congr fun P ↦ and_congr_right fun _ ↦ haeval P
  by_cases hf : IsIntegral K f
  · symm
    refine minpoly.unique K f.dualMap (minpoly.monic hf)
      ((haeval _).mpr (minpoly.aeval K f)) fun q hqm hq ↦
      minpoly.min K f hqm ((haeval q).mp hq)
  · rw [minpoly.eq_zero hf, minpoly.eq_zero (hint.not.mpr hf)]

/-- **Characteristic-free dual semisimplicity**: on a finite-dimensional vector space `V` over an
arbitrary field `K` (with no `[PerfectField K]` assumption), the transpose endomorphism `f.dualMap`
is semisimple if and only if `f` is semisimple. -/
@[simp, grind =]
theorem isSemisimple_dualMap_iff [FiniteDimensional K V] (f : End K V) :
    IsSemisimple f.dualMap ↔ f.IsSemisimple := by
  refine ⟨fun h ↦ isSemisimple_of_squarefree_aeval_eq_zero
    (minpoly_dualMap f ▸ h.minpoly_squarefree) (minpoly.aeval K f), fun h ↦ ?_⟩
  refine isSemisimple_of_squarefree_aeval_eq_zero h.minpoly_squarefree ?_
  rw [aeval_dualMap, minpoly.aeval K f, PaperLib.LinearMap.dualMap_eq_zero_iff]

end DualField

end Module.End

namespace LinearMap.GeneralLinearGroup

open _root_.LinearMap _root_.LinearMap.GeneralLinearGroup

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Over an arbitrary field `K`, `g* - 1` is nilpotent on `V*` if and only if `g` is unipotent
on `V`. -/
@[simp, grind =]
theorem isNilpotent_toLinearMap_dualMap_sub_one_iff (g : GeneralLinearGroup K V) :
    _root_.IsNilpotent (g.toLinearEquiv.dualMap.toLinearMap - 1) ↔ IsUnipotent g := by
  rw [isUnipotent_def]
  have hsub : g.toLinearEquiv.dualMap.toLinearMap - 1 = ((g : End K V) - 1).dualMap := by
    ext; simp
  rw [hsub, PaperLib.Module.End.isNilpotent_dualMap_iff]

/-- Over an arbitrary field `K`, `(g⁻¹)* - 1` is nilpotent on `V*` if and only if `g` is unipotent
on `V`. -/
@[simp, grind =]
theorem isNilpotent_toLinearMap_symm_dualMap_sub_one_iff (g : GeneralLinearGroup K V) :
    _root_.IsNilpotent (g.toLinearEquiv.symm.dualMap.toLinearMap - 1) ↔ IsUnipotent g := by
  have heq : g.toLinearEquiv.symm = (g⁻¹).toLinearEquiv := rfl
  rw [heq, isNilpotent_toLinearMap_dualMap_sub_one_iff, isUnipotent_inv_iff]

/-- The transpose automorphism `ofLinearEquiv g.toLinearEquiv.dualMap` in `GL(V*)` is unipotent
if and only if `g` is unipotent (in arbitrary dimension over any field `K`). -/
theorem isUnipotent_ofLinearEquiv_dualMap_iff (g : GeneralLinearGroup K V) :
    IsUnipotent (ofLinearEquiv g.toLinearEquiv.dualMap) ↔ IsUnipotent g := by simp

/-- The contragredient automorphism `ofLinearEquiv g.toLinearEquiv.symm.dualMap =
(ofLinearEquiv g.toLinearEquiv.dualMap)⁻¹` in `GL(V*)` is unipotent if and only if `g` is
unipotent (in arbitrary dimension over any field `K`). -/
theorem isUnipotent_ofLinearEquiv_symm_dualMap_iff (g : GeneralLinearGroup K V) :
    IsUnipotent (ofLinearEquiv g.toLinearEquiv.symm.dualMap) ↔ IsUnipotent g := by simp

/-- Over an arbitrary field `K` (without `[PerfectField K]`) and finite-dimensional `V`, the
transpose automorphism `ofLinearEquiv g.toLinearEquiv.dualMap` in `GL(V*)` is semisimple if and
only if `g` is semisimple. -/
@[simp, grind =]
theorem isSemisimple_ofLinearEquiv_dualMap_iff [FiniteDimensional K V]
    (g : GeneralLinearGroup K V) :
    IsSemisimple (ofLinearEquiv g.toLinearEquiv.dualMap) ↔ IsSemisimple g := by
  rw [isSemisimple_def, isSemisimple_def, val_ofLinearEquiv]
  exact PaperLib.Module.End.isSemisimple_dualMap_iff (g : End K V)

/-- Over an arbitrary field `K` (without `[PerfectField K]`) and finite-dimensional `V`, the
contragredient automorphism `ofLinearEquiv g.toLinearEquiv.symm.dualMap` (the inverse of
`ofLinearEquiv g.toLinearEquiv.dualMap`) in `GL(V*)` is semisimple if and only if `g` is
semisimple. -/
@[simp, grind =]
theorem isSemisimple_ofLinearEquiv_symm_dualMap_iff [FiniteDimensional K V]
    (g : GeneralLinearGroup K V) :
    IsSemisimple (ofLinearEquiv g.toLinearEquiv.symm.dualMap) ↔ IsSemisimple g := by
  have hinv : ofLinearEquiv g.toLinearEquiv.symm.dualMap =
      (ofLinearEquiv g.toLinearEquiv.dualMap)⁻¹ := by ext; rfl
  rw [hinv, isSemisimple_inv_iff, isSemisimple_ofLinearEquiv_dualMap_iff]

end LinearMap.GeneralLinearGroup

/-! ### 3. Diagonalizable commuting operations and adjoint action without perfectness -/

namespace Module.End

open _root_.Module.End

section SplitCommute

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma eq_iSup_inf_eigenspace {p : Submodule K V} {f : End K V}
    (hp : ∀ x ∈ p, f x ∈ p) (hf : ⨆ μ : K, f.eigenspace μ = ⊤) :
    p = ⨆ μ : K, p ⊓ f.eigenspace μ := by
  refine le_antisymm (fun m hm₀ ↦ ?_) (iSup_le fun _ ↦ inf_le_left)
  classical
  have hm₁ : m ∈ ⨆ μ : K, f.eigenspace μ := hf ▸ Submodule.mem_top
  obtain ⟨u, hu, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hm₁
  suffices ∀ μ, u μ ∈ p from
    (Submodule.mem_iSup_iff_exists_finsupp _ _).mpr ⟨u, fun μ ↦ ⟨this μ, hu μ⟩, rfl⟩
  intro μ
  by_cases hμ : μ ∈ u.support; swap
  · simp [Finsupp.notMem_support_iff.mp hμ]
  let P : K[X] := ∏ ν ∈ u.support.erase μ, (X - C ν)
  have hP_eval : ∀ ν, ∀ v ∈ f.eigenspace ν, (aeval f P) v = P.eval ν • v := fun ν v hv ↦
    aeval_apply_of_mem_apply_eq_smul (mem_eigenspace_iff.mp hv)
  have hP_sum : (aeval f P) (u.sum fun _ x ↦ x) = P.eval μ • u μ := by
    rw [map_finsuppSum, Finsupp.sum, Finset.sum_eq_single μ]
    · exact hP_eval μ (u μ) (hu μ)
    · intro ν hν hνμ
      rw [hP_eval ν (u ν) (hu ν), Polynomial.eval_prod,
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hνμ, hν⟩) (by simp), zero_smul]
    · exact fun hμ' ↦ absurd hμ hμ'
  have hP_ne : P.eval μ ≠ 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun ν hν ↦ ?_
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
    exact (Finset.mem_erase.mp hν).1.symm
  have hP_mem : (aeval f P) (u.sum fun _ x ↦ x) ∈ p :=
    aeval_apply_smul_mem_of_le_comap hm₀ P f fun x hx ↦ hp x hx
  rw [hP_sum] at hP_mem
  simpa [inv_smul_smul₀ hP_ne] using p.smul_mem (P.eval μ)⁻¹ hP_mem

/-- For any two endomorphisms `f, g : End K V` over a field `K`, the family of joint eigenspaces
`fun p : K × K ↦ f.eigenspace p.1 ⊓ g.eigenspace p.2` is linearly independent. -/
theorem iSupIndep_inf_eigenspace (f g : End K V) :
    iSupIndep fun p : K × K ↦ f.eigenspace p.1 ⊓ g.eigenspace p.2 := by
  rw [iSupIndep_def]
  rintro ⟨μ₀, ν₀⟩
  rw [Submodule.disjoint_def]
  intro x hx₀ hx
  have hle : (⨆ j : K × K, ⨆ (_ : j ≠ (μ₀, ν₀)), f.eigenspace j.1 ⊓ g.eigenspace j.2) ≤
      (f.eigenspace μ₀ ⊓ ⨆ (ν : K) (_ : ν ≠ ν₀), g.eigenspace ν) ⊔
        (⨆ (μ : K) (_ : μ ≠ μ₀), f.eigenspace μ) := by
    refine iSup₂_le fun ⟨μ, ν⟩ hne ↦ ?_
    rcases eq_or_ne μ μ₀ with rfl | hμ
    · have hν : ν ≠ ν₀ := fun h ↦ hne (Prod.ext rfl h)
      exact le_sup_of_le_left (inf_le_inf_left _ (le_iSup₂ (f := fun (c : K) (_ : c ≠ ν₀) ↦
        g.eigenspace c) ν hν))
    · exact le_sup_of_le_right (inf_le_left.trans (le_iSup₂ (f := fun (c : K) (_ : c ≠ μ₀) ↦
        f.eigenspace c) μ hμ))
  rcases Submodule.mem_sup.mp (hle hx) with ⟨y, hy, z, hz, hyz⟩
  have hz₀ : z ∈ f.eigenspace μ₀ := by
    have hsub : z = x - y := eq_sub_of_add_eq' hyz
    rw [hsub]
    exact Submodule.sub_mem _ hx₀.1 hy.1
  have hz_eq : z = 0 :=
    Submodule.disjoint_def.mp (iSupIndep_def.mp f.eigenspaces_iSupIndep μ₀) z hz₀ hz
  have hx_eq : x = y := by simpa [hz_eq] using hyz.symm
  exact Submodule.disjoint_def.mp (iSupIndep_def.mp g.eigenspaces_iSupIndep ν₀) x hx₀.2
    (hx_eq ▸ hy.2)

/-- **Simultaneous diagonalization of two commuting split endomorphisms** over an arbitrary field
`K` in arbitrary dimension: if `f` and `g` commute and both have spanning eigenspaces, then their
joint eigenspaces `f.eigenspace μ ⊓ g.eigenspace ν` span `V`. -/
theorem iSup_inf_eigenspace_eq_top_of_commute {f g : End K V} (hfg : Commute f g)
    (hf : ⨆ μ : K, f.eigenspace μ = ⊤) (hg : ⨆ ν : K, g.eigenspace ν = ⊤) :
    (⨆ p : K × K, f.eigenspace p.1 ⊓ g.eigenspace p.2) = ⊤ := by
  rw [iSup_prod]
  conv_rhs => rw [← hf]
  exact iSup_congr fun μ ↦
    (eq_iSup_inf_eigenspace (fun x hx ↦ mapsTo_genEigenspace_of_comm hfg μ 1 hx) hg).symm

private lemma iSup_eigenspace_eq_top_of_joint {f g h : End K V} (hfg : Commute f g)
    (hf : ⨆ μ : K, f.eigenspace μ = ⊤) (hg : ⨆ ν : K, g.eigenspace ν = ⊤) (op : K → K → K)
    (hop : ∀ (μ ν : K) (x : V), f x = μ • x → g x = ν • x → h x = op μ ν • x) :
    (⨆ μ : K, h.eigenspace μ) = ⊤ := by
  rw [eq_top_iff, ← iSup_inf_eigenspace_eq_top_of_commute hfg hf hg]
  refine iSup_le fun p ↦ le_trans (fun x hx ↦ ?_) (le_iSup h.eigenspace (op p.1 p.2))
  rcases Submodule.mem_inf.mp hx with ⟨hx₁, hx₂⟩
  exact mem_eigenspace_iff.mpr (hop p.1 p.2 x (mem_eigenspace_iff.mp hx₁)
    (mem_eigenspace_iff.mp hx₂))

/-- If `f` and `g` commute and both have spanning eigenspaces over `K` (in arbitrary dimension),
then `f + g` has spanning eigenspaces over `K`. -/
theorem iSup_eigenspace_add_eq_top_of_commute {f g : End K V} (hfg : Commute f g)
    (hf : ⨆ μ : K, f.eigenspace μ = ⊤) (hg : ⨆ ν : K, g.eigenspace ν = ⊤) :
    (⨆ μ : K, (f + g).eigenspace μ) = ⊤ :=
  iSup_eigenspace_eq_top_of_joint hfg hf hg (· + ·) fun _ _ _ hx₁ hx₂ ↦ by
    rw [_root_.LinearMap.add_apply, hx₁, hx₂, add_smul]

/-- If `f` and `g` commute and both have spanning eigenspaces over `K` (in arbitrary dimension),
then `f - g` has spanning eigenspaces over `K`. -/
theorem iSup_eigenspace_sub_eq_top_of_commute {f g : End K V} (hfg : Commute f g)
    (hf : ⨆ μ : K, f.eigenspace μ = ⊤) (hg : ⨆ ν : K, g.eigenspace ν = ⊤) :
    (⨆ μ : K, (f - g).eigenspace μ) = ⊤ :=
  iSup_eigenspace_eq_top_of_joint hfg hf hg (· - ·) fun _ _ _ hx₁ hx₂ ↦ by
    rw [_root_.LinearMap.sub_apply, hx₁, hx₂, sub_smul]

/-- If `f` and `g` commute and both have spanning eigenspaces over `K` (in arbitrary dimension),
then `f * g` has spanning eigenspaces over `K`. -/
theorem iSup_eigenspace_mul_eq_top_of_commute {f g : End K V} (hfg : Commute f g)
    (hf : ⨆ μ : K, f.eigenspace μ = ⊤) (hg : ⨆ ν : K, g.eigenspace ν = ⊤) :
    (⨆ μ : K, (f * g).eigenspace μ) = ⊤ :=
  iSup_eigenspace_eq_top_of_joint hfg hf hg (· * ·) fun _ _ _ hx₁ hx₂ ↦ by
    rw [mul_apply_eq_comp, hx₂, map_smul, hx₁, smul_smul, mul_comm]

/-- Over an arbitrary field `K` (without `[PerfectField K]` or finite dimension), the sum of two
commuting diagonalizable endomorphisms is semisimple. -/
theorem isSemisimple_add_of_commute_of_iSup_eigenspace_eq_top {f g : End K V} (hfg : Commute f g)
    (hf : ⨆ μ : K, f.eigenspace μ = ⊤) (hg : ⨆ ν : K, g.eigenspace ν = ⊤) :
    (f + g).IsSemisimple :=
  TauCeti.isSemisimple_of_iSup_eigenspace_eq_top (iSup_eigenspace_add_eq_top_of_commute hfg hf hg)

/-- Over an arbitrary field `K` (without `[PerfectField K]` or finite dimension), the difference of
two commuting diagonalizable endomorphisms is semisimple. -/
theorem isSemisimple_sub_of_commute_of_iSup_eigenspace_eq_top {f g : End K V} (hfg : Commute f g)
    (hf : ⨆ μ : K, f.eigenspace μ = ⊤) (hg : ⨆ ν : K, g.eigenspace ν = ⊤) :
    (f - g).IsSemisimple :=
  TauCeti.isSemisimple_of_iSup_eigenspace_eq_top (iSup_eigenspace_sub_eq_top_of_commute hfg hf hg)

/-- Over an arbitrary field `K` (without `[PerfectField K]` or finite dimension), the product of
two commuting diagonalizable endomorphisms is semisimple. -/
theorem isSemisimple_mul_of_commute_of_iSup_eigenspace_eq_top {f g : End K V} (hfg : Commute f g)
    (hf : ⨆ μ : K, f.eigenspace μ = ⊤) (hg : ⨆ ν : K, g.eigenspace ν = ⊤) :
    (f * g).IsSemisimple :=
  TauCeti.isSemisimple_of_iSup_eigenspace_eq_top (iSup_eigenspace_mul_eq_top_of_commute hfg hf hg)

/-- If an endomorphism `f` is annihilated by a product of distinct linear factors
`∏ c ∈ A, (X - C c)`, then its eigenspaces span the ambient module `M`. -/
theorem iSup_eigenspace_eq_top_of_aeval_prod_X_sub_C {M : Type*} [AddCommGroup M]
    [Module K M] {f : End K M} {A : Finset K} (hP : aeval f (∏ c ∈ A, (X - C c)) = 0) :
    (⨆ μ : K, f.eigenspace μ) = ⊤ := by
  classical
  rw [eq_top_iff]
  suffices ∀ (S : Finset K) (x : M),
      (aeval f (∏ c ∈ S, (X - C c))) x = 0 → x ∈ ⨆ μ : K, f.eigenspace μ from
    fun x _ ↦ this A x (by rw [hP]; rfl)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro x hx
    exact (by simpa using hx : x = 0) ▸ Submodule.zero_mem _
  | insert a s ha ih =>
    intro x hx
    let P₁ : K[X] := X - C a
    let Q : K[X] := ∏ c ∈ s, (X - C c)
    have hcop : IsCoprime P₁ Q := IsCoprime.prod_right fun c hc ↦
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero_of_ne (fun h : a = c ↦ ha (h ▸ hc))).isUnit
    rcases hcop with ⟨u, v, huv⟩
    have hxPQ : (aeval f (P₁ * Q)) x = 0 := by simpa [P₁, Q, Finset.prod_insert ha] using hx
    have h1 : x = (aeval f (u * P₁)) x + (aeval f (v * Q)) x := by
      simpa [map_add] using (_root_.LinearMap.congr_fun
        (congr_arg (aeval f) huv : aeval f (u * P₁ + v * Q) = aeval f 1) x).symm
    have hy₁ : (aeval f (u * P₁)) x ∈ ⨆ μ : K, f.eigenspace μ := by
      refine ih _ ?_
      rw [← mul_apply_eq_comp, ← map_mul, show Q * (u * P₁) = u * (P₁ * Q) by ring,
        map_mul, mul_apply_eq_comp, hxPQ, map_zero]
    have hy₂ : (aeval f (v * Q)) x ∈ ⨆ μ : K, f.eigenspace μ := by
      refine Submodule.mem_iSup_of_mem a (mem_eigenspace_iff.mpr ?_)
      have hsub : f ((aeval f (v * Q)) x) - a • (aeval f (v * Q)) x =
          (aeval f (P₁ * (v * Q))) x := by rw [map_mul, mul_apply_eq_comp]; simp [P₁]
      rw [← sub_eq_zero, hsub, show P₁ * (v * Q) = v * (P₁ * Q) by ring,
        map_mul, mul_apply_eq_comp, hxPQ, map_zero]
    exact h1 ▸ Submodule.add_mem _ hy₁ hy₂

private lemma exists_finset_aeval_prod_X_sub_C_eq_zero_of_iSup_eigenspace_eq_top
    [FiniteDimensional K V] {s : End K V} (hs : ⨆ μ : K, s.eigenspace μ = ⊤) :
    ∃ A : Finset K, aeval s (∏ c ∈ A, (X - C c)) = 0 := by
  classical
  let ft : Fintype {μ : K // s.eigenspace μ ≠ ⊥} :=
    s.eigenspaces_iSupIndep.fintypeNeBotOfFiniteDimensional
  let A : Finset K := ft.elems.map ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨A, _root_.LinearMap.ker_eq_top.mp (top_unique ?_)⟩
  have htop : (⨆ μ ∈ A, s.eigenspace μ) = ⊤ := by
    rw [eq_top_iff, ← hs]
    refine iSup_le fun μ ↦ ?_
    by_cases hμ : s.eigenspace μ = ⊥
    · simp [hμ]
    · exact le_biSup s.eigenspace (Finset.mem_map.mpr ⟨⟨μ, hμ⟩, ft.complete _, rfl⟩)
  rw [← htop]
  refine iSup₂_le fun μ hμ x hx ↦ ?_
  rw [_root_.LinearMap.mem_ker, aeval_apply_of_mem_apply_eq_smul (mem_eigenspace_iff.mp hx),
    Polynomial.eval_prod, Finset.prod_eq_zero hμ (by simp), zero_smul]

/-- On a finite-dimensional vector space `V` over an arbitrary field `K`, if `s` has spanning
eigenspaces, then left multiplication `LinearMap.mulLeft K s : End K (End K V)` has spanning
eigenspaces. -/
theorem iSup_eigenspace_mulLeft_eq_top [FiniteDimensional K V] {s : End K V}
    (hs : ⨆ μ : K, s.eigenspace μ = ⊤) :
    (⨆ μ : K, eigenspace (_root_.LinearMap.mulLeft K s) μ) = ⊤ := by
  obtain ⟨A, hA⟩ := exists_finset_aeval_prod_X_sub_C_eq_zero_of_iSup_eigenspace_eq_top hs
  refine iSup_eigenspace_eq_top_of_aeval_prod_X_sub_C (A := A) ?_
  have hlmul : _root_.LinearMap.mulLeft K s = Algebra.lmul K (End K V) s := by ext f x; rfl
  rw [hlmul, Polynomial.aeval_algHom_apply, hA, map_zero]

/-- On a finite-dimensional vector space `V` over an arbitrary field `K`, if `s` has spanning
eigenspaces, then right multiplication `LinearMap.mulRight K s : End K (End K V)` has spanning
eigenspaces. -/
theorem iSup_eigenspace_mulRight_eq_top [FiniteDimensional K V] {s : End K V}
    (hs : ⨆ μ : K, s.eigenspace μ = ⊤) :
    (⨆ μ : K, eigenspace (_root_.LinearMap.mulRight K s) μ) = ⊤ := by
  obtain ⟨A, hA⟩ := exists_finset_aeval_prod_X_sub_C_eq_zero_of_iSup_eigenspace_eq_top hs
  refine iSup_eigenspace_eq_top_of_aeval_prod_X_sub_C (A := A) ?_
  have hrmul : _root_.LinearMap.mulRight K s =
      Algebra.lsmul (A := (End K V)ᵐᵒᵖ) K K (End K V) (MulOpposite.op s) := by ext; simp
  rw [hrmul, Polynomial.aeval_algHom_apply, Polynomial.aeval_op_apply, hA,
    MulOpposite.op_zero, map_zero]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- On a finite-dimensional vector space `V` over an arbitrary field `K` (without
`[PerfectField K]`), if `s : End K V` has spanning eigenspaces, then its Lie adjoint operator
`LieAlgebra.ad K (End K V) s` on `End K V` also has spanning eigenspaces. -/
theorem iSup_eigenspace_ad_eq_top [FiniteDimensional K V] {s : End K V}
    (hs : ⨆ μ : K, s.eigenspace μ = ⊤) :
    (⨆ μ : K, (LieAlgebra.ad K (End K V) s).eigenspace μ) = ⊤ := by
  have had : LieAlgebra.ad K (End K V) s =
      _root_.LinearMap.mulLeft K s - _root_.LinearMap.mulRight K s := by
    rw [LieAlgebra.ad_eq_lmul_left_sub_lmul_right]; rfl
  rw [had]
  exact iSup_eigenspace_sub_eq_top_of_commute (_root_.LinearMap.commute_mulLeft_right s s)
    (iSup_eigenspace_mulLeft_eq_top hs) (iSup_eigenspace_mulRight_eq_top hs)

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **Split adjoint semisimplicity without perfectness**: on a finite-dimensional vector space `V`
over any field `K` (with no `[PerfectField K]` assumption), if `s : End K V` has spanning
eigenspaces, then `LieAlgebra.ad K (End K V) s` is semisimple. -/
theorem isSemisimple_ad_of_iSup_eigenspace_eq_top [FiniteDimensional K V] {s : End K V}
    (hs : ⨆ μ : K, s.eigenspace μ = ⊤) :
    (LieAlgebra.ad K (End K V) s).IsSemisimple :=
  TauCeti.isSemisimple_of_iSup_eigenspace_eq_top (iSup_eigenspace_ad_eq_top hs)

end SplitCommute

end Module.End

end PaperLib
