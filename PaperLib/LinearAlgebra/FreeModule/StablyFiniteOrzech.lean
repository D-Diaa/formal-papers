/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.InvariantBasisNumber

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.FiniteType
import TauCeti.Algebra.MonoidAlgebra.Augmentation

/-!
# Stable Finiteness, Orzech's Property, and Lam's Noncommutative Rank Hierarchy

This module develops Lam's noncommutative rank hierarchy connecting Orzech's property, stable
finiteness, Dedekind finiteness, the strong rank condition, the rank condition, and invariant basis
number on top of `Mathlib`'s `IsDedekindFiniteMonoid`, `IsStablyFiniteRing`, `OrzechProperty`,
`StrongRankCondition`, `RankCondition`, and `InvariantBasisNumber`, together with permanence under
matrix rings, direct products, and unital ring homomorphisms, as well as sharp counterexamples
separating the non-equivalent rungs. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.LinearAlgebra.InvariantBasisNumber.shiftLeftEnd`,
  `PaperLib.LinearAlgebra.InvariantBasisNumber.shiftRightEnd`: one-sided shift endomorphisms on the
  countably infinite free module `ℕ →₀ K`.
- `PaperLib.LinearAlgebra.InvariantBasisNumber.endFinsuppNatEquivFinTwo`: explicit parity-splitting
  left `E`-linear isomorphism `E ≃ₗ[E] (Fin 2 → E)` for `E = Module.End K (ℕ →₀ K)`.

## Main results

- `PaperLib.LinearAlgebra.InvariantBasisNumber.isStablyFiniteRing_matrix_iff_of_nonempty`,
  `PaperLib.LinearAlgebra.InvariantBasisNumber.isStablyFiniteRing_matrix_iff`: for any nonempty
  finite index type `ι` (in particular `Fin m` with `0 < m`), `Matrix ι ι R` is stably finite if
  and only if `R` is stably finite.
- `PaperLib.LinearAlgebra.InvariantBasisNumber.stablyFinite_implies_strongRank_implies_ibn`,
  `PaperLib.LinearAlgebra.InvariantBasisNumber.orzech_implies_stablyFinite_and_strongRank_and_ibn`:
  Lam's rank hierarchy and the full collapse of all five properties under `OrzechProperty`.
- `PaperLib.LinearAlgebra.InvariantBasisNumber.isStablyFiniteRing_iff_directSummand_cancel_free`,
  `PaperLib.LinearAlgebra.InvariantBasisNumber.subsingleton_of_prod_linearEquiv`,
  `isStablyFiniteRing_iff_subsingleton_of_prod_linearEquiv` (in
  `PaperLib.LinearAlgebra.InvariantBasisNumber`): bijectivity and complementary direct-summand
  cancellation characterizations of stable finiteness.
- `PaperLib.LinearAlgebra.InvariantBasisNumber.isStablyFiniteRing_pi`: arbitrary direct products of
  stably finite semirings are stably finite.
- `PaperLib.LinearAlgebra.InvariantBasisNumber.rankCondition_of_ringHom`,
  `PaperLib.LinearAlgebra.InvariantBasisNumber.invariantBasisNumber_of_ringHom`,
  `PaperLib.LinearAlgebra.InvariantBasisNumber.rankCondition_of_ringHom_commSemiring`,
  `PaperLib.LinearAlgebra.InvariantBasisNumber.invariantBasisNumber_of_ringHom_commSemiring`:
  pullback of `RankCondition` and `InvariantBasisNumber` along unital ring homomorphisms.
- `PaperLib.LinearAlgebra.InvariantBasisNumber.not_isDedekindFiniteMonoid_end_finsupp_nat`,
  `PaperLib.LinearAlgebra.InvariantBasisNumber.not_isStablyFiniteRing_end_finsupp_nat`,
  `PaperLib.LinearAlgebra.InvariantBasisNumber.not_invariantBasisNumber_end_finsupp_nat`,
  `PaperLib.LinearAlgebra.InvariantBasisNumber.not_rankCondition_end_finsupp_nat`,
  `PaperLib.LinearAlgebra.InvariantBasisNumber.not_strongRankCondition_end_finsupp_nat`: failure of
  every property in the hierarchy for `Module.End K (ℕ →₀ K)`.
- `isStablyFiniteRing_monoidAlgebra_freeMonoid_of_field`,
  `not_strongRankCondition_monoidAlgebra_freeMonoid`,
  `isStablyFiniteRing_freeAlgebra_rat_fin_two`,
  `exists_stablyFinite_not_strongRank`, and
  `strongRankCondition_not_pulled_back_by_surjective_ringHom` (in
  `PaperLib.LinearAlgebra.InvariantBasisNumber`): free associative algebras `K⟨α⟩` on finite
  alphabets of size `≥ 2` are stably finite (hence satisfy `RankCondition` and
  `InvariantBasisNumber`) yet fail `StrongRankCondition`, and `StrongRankCondition` does not pull
  back along surjective ring homomorphisms.

## References

* [T. Y. Lam, *Lectures on Modules and Rings*][lam_1999] (1999), Graduate Texts in Mathematics
  189, Springer New York, NY, Ch. 1, §§1A–1D, doi:10.1007/978-1-4612-0525-8.
* [M. Orzech, *Onto endomorphisms are isomorphisms*][orzech1971] (1971), Amer. Math. Monthly 78,
  357–362, doi:10.2307/2316897, MR280475.

## Tags

stably finite, Dedekind finite, Orzech property, strong rank condition, rank condition,
invariant basis number, free algebra
-/

public section

namespace PaperLib.LinearAlgebra.InvariantBasisNumber

universe u v

section RankHierarchy

private lemma matrix_scalar_injective {R : Type u} [Semiring R] {ι : Type v} [Fintype ι]
    [Nonempty ι] [DecidableEq ι] : Function.Injective (Matrix.scalar ι : R →+* Matrix ι ι R) := by
  intro r s hrs
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h00 := congrFun (congrFun hrs i₀) i₀
  simpa [Matrix.scalar_apply, Matrix.diagonal_apply] using h00

/-- For any nonempty finite index type `ι`, the square matrix semiring `Matrix ι ι R` is stably
finite if and only if `R` is stably finite. -/
theorem isStablyFiniteRing_matrix_iff_of_nonempty (R : Type u) [Semiring R] {ι : Type v}
    [Fintype ι] [Nonempty ι] [DecidableEq ι] :
    IsStablyFiniteRing (Matrix ι ι R) ↔ IsStablyFiniteRing R :=
  ⟨fun _ ↦ IsStablyFiniteRing.of_injective (Matrix.scalar ι) matrix_scalar_injective,
   fun _ ↦ inferInstance⟩

/-- For `0 < m`, `Matrix (Fin m) (Fin m) R` is stably finite if and only if `R` is stably finite. -/
theorem isStablyFiniteRing_matrix_iff (R : Type u) [Semiring R] {m : ℕ} (hm : 0 < m) :
    IsStablyFiniteRing (Matrix (Fin m) (Fin m) R) ↔ IsStablyFiniteRing R := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  exact isStablyFiniteRing_matrix_iff_of_nonempty R

/-- **Lam's noncommutative rank hierarchy** for a nontrivial semiring `R`:
(1) stable finiteness implies Dedekind finiteness, the rank condition, and invariant basis number;
(2) the strong rank condition implies the rank condition and invariant basis number. -/
theorem stablyFinite_implies_strongRank_implies_ibn (R : Type u) [Semiring R] [Nontrivial R] :
    (IsStablyFiniteRing R →
      IsDedekindFiniteMonoid R ∧ RankCondition R ∧ InvariantBasisNumber R) ∧
    (StrongRankCondition R → RankCondition R ∧ InvariantBasisNumber R) :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance, inferInstance⟩,
   fun _ ↦ ⟨inferInstance, inferInstance⟩⟩

/-- Under Orzech's property for a nontrivial semiring `R`, all five properties in Lam's hierarchy
hold simultaneously: stable finiteness, Dedekind finiteness, the strong rank condition, the rank
condition, and invariant basis number. -/
theorem orzech_implies_stablyFinite_and_strongRank_and_ibn (R : Type u) [Semiring R] [Nontrivial R]
    [OrzechProperty R] :
    IsStablyFiniteRing R ∧ IsDedekindFiniteMonoid R ∧ StrongRankCondition R ∧
      RankCondition R ∧ InvariantBasisNumber R :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- A semiring `R` is stably finite if and only if every surjective endomorphism of a finitely
generated free module `Fin n → R` is bijective. -/
theorem isStablyFiniteRing_iff_directSummand_cancel_free (R : Type u) [Semiring R] :
    IsStablyFiniteRing R ↔
      ∀ n : ℕ, ∀ f : (Fin n → R) →ₗ[R] Fin n → R,
        Function.Surjective f → Function.Bijective f := by
  rw [isStablyFiniteRing_iff_injective_of_surjective]
  exact ⟨fun h n f hf ↦ ⟨h n f hf, hf⟩, fun h n f hf ↦ (h n f hf).1⟩

/-- Over a stably finite semiring `R`, any complementary direct summand `K` appearing in a linear
isomorphism `(Fin n → R) × K ≃ₗ[R] (Fin n → R)` is a subsingleton. -/
theorem subsingleton_of_prod_linearEquiv {R : Type u} [Semiring R] [IsStablyFiniteRing R]
    {n : ℕ} {K : Type v} [AddCommMonoid K] [Module R K]
    (e : ((Fin n → R) × K) ≃ₗ[R] (Fin n → R)) : Subsingleton K := by
  let p : ((Fin n → R) × K) →ₗ[R] (Fin n → R) := LinearMap.fst R (Fin n → R) K
  let g : Module.End R (Fin n → R) := p ∘ₗ e.symm.toLinearMap
  have hg_surj : Function.Surjective g := fun y ↦ ⟨e (y, 0), by simp [g, p]⟩
  have hg_inj : Function.Injective g := Module.End.injective_of_surjective_fin hg_surj
  have hp_inj : Function.Injective p := fun a b hab ↦
    e.injective (hg_inj (by simpa [g] using hab))
  refine ⟨fun x y ↦ ?_⟩
  have hxy : ((0 : Fin n → R), x) = ((0 : Fin n → R), y) :=
    hp_inj (show p ((0 : Fin n → R), x) = p ((0 : Fin n → R), y) from rfl)
  exact congrArg Prod.snd hxy

private noncomputable def splittingProdEquiv {R : Type u} [Ring R] {n : ℕ}
    (f : Module.End R (Fin n → R)) (hf : Function.Surjective f) :
    ((Fin n → R) × LinearMap.ker f) ≃ₗ[R] (Fin n → R) := by
  classical
  let s : (Fin n → R) →ₗ[R] (Fin n → R) :=
    (Module.projective_lifting_property f .id hf).choose
  have hs : f ∘ₗ s = .id := (Module.projective_lifting_property f .id hf).choose_spec
  have hfs : ∀ y : Fin n → R, f (s y) = y := fun y ↦ congrArg (fun φ ↦ φ y) hs
  exact
    { toFun := fun p ↦ s p.1 + p.2.1
      invFun := fun y ↦
        (f y, ⟨y - s (f y), by simp [LinearMap.mem_ker, map_sub, hfs]⟩)
      left_inv := fun ⟨x, k, hk⟩ ↦ by
        simp only [LinearMap.mem_ker] at hk
        ext i
        · simp [map_add, hfs, hk]
        · simp [map_add, hfs, hk]
      right_inv := fun y ↦ by simp
      map_add' := fun p q ↦ by simp [map_add]; abel
      map_smul' := fun r p ↦ by simp [map_smul, smul_add] }

/-- A ring `R` is stably finite if and only if every complementary direct summand `K` in an
isomorphism `(Fin n → R) × K ≃ₗ[R] (Fin n → R)` is a subsingleton. -/
theorem isStablyFiniteRing_iff_subsingleton_of_prod_linearEquiv (R : Type u) [Ring R] :
    IsStablyFiniteRing R ↔
      ∀ (n : ℕ) (K : Type u) [AddCommGroup K] [Module R K],
        Nonempty (((Fin n → R) × K) ≃ₗ[R] (Fin n → R)) → Subsingleton K := by
  refine ⟨fun h n K _ _ ⟨e⟩ ↦ subsingleton_of_prod_linearEquiv e, fun h ↦ ?_⟩
  rw [isStablyFiniteRing_iff_injective_of_surjective]
  intro n f hf
  have hsub : Subsingleton (LinearMap.ker f) :=
    h n (LinearMap.ker f) ⟨splittingProdEquiv f hf⟩
  refine LinearMap.ker_eq_bot.mp (Submodule.eq_bot_iff _ |>.mpr fun x hx ↦ ?_)
  exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : LinearMap.ker f) 0)

/-- An arbitrary direct product of stably finite semirings is stably finite. -/
theorem isStablyFiniteRing_pi {ι : Type u} (R : ι → Type v) [∀ i, Semiring (R i)]
    (hR : ∀ i, IsStablyFiniteRing (R i)) : IsStablyFiniteRing (∀ i, R i) := by
  refine (_root_.isStablyFiniteRing_iff (∀ i, R i)).mpr fun n ↦ ?_
  have : ∀ i, IsDedekindFiniteMonoid (Matrix (Fin n) (Fin n) (R i)) :=
    fun i ↦ (_root_.isStablyFiniteRing_iff (R i)).mp (hR i) n
  let φ : Matrix (Fin n) (Fin n) (∀ i, R i) →* ∀ i, Matrix (Fin n) (Fin n) (R i) :=
    { toFun := fun M i ↦ M.map (Pi.evalRingHom R i)
      map_one' := by
        ext i r c
        by_cases hrc : r = c <;> simp [Matrix.one_apply, hrc]
      map_mul' := fun A B ↦ by
        ext i r c
        simp [Matrix.mul_apply, map_sum, map_mul] }
  have hφ : Function.Injective φ := by
    intro A B hAB
    ext r c i
    exact congrFun (congrFun (congrFun hAB i) r) c
  exact IsDedekindFiniteMonoid.of_injective φ hφ

end RankHierarchy

section RingHomPullback

private lemma mapMatrix_mul_eq_one {R : Type u} {S : Type v} [Semiring R] [Semiring S]
    (f : R →+* S) {n m : ℕ} {A : Matrix (Fin m) (Fin n) R} {B : Matrix (Fin n) (Fin m) R}
    (h : A * B = 1) : A.map f * B.map f = 1 := by
  ext i k
  simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite f] using
    congrArg f (congrFun (congrFun h i) k)

/-- The rank condition pulls back along any unital ring homomorphism `f : R →+* S`. -/
theorem rankCondition_of_ringHom {R : Type u} {S : Type v} [Semiring R] [Semiring S]
    (f : R →+* S) [RankCondition S] : RankCondition R := by
  rw [rankCondition_iff_matrix]
  intro n m F G hGF
  exact rankCondition_iff_matrix.mp ‹RankCondition S› n m (F.map f) (G.map f)
    (mapMatrix_mul_eq_one f hGF)

/-- Invariant basis number pulls back along any unital ring homomorphism `f : R →+* S`. -/
theorem invariantBasisNumber_of_ringHom {R : Type u} {S : Type v} [Semiring R] [Semiring S]
    (f : R →+* S) [InvariantBasisNumber S] : InvariantBasisNumber R := by
  rw [invariantBasisNumber_iff_matrix]
  intro n m F G hFG hGF
  exact invariantBasisNumber_iff_matrix.mp ‹InvariantBasisNumber S› n m (F.map f) (G.map f)
    (mapMatrix_mul_eq_one f hFG) (mapMatrix_mul_eq_one f hGF)

/-- Any semiring admitting a unital ring homomorphism into a nontrivial commutative semiring has
invariant basis number. -/
theorem invariantBasisNumber_of_ringHom_commSemiring {R : Type u} {S : Type v} [Semiring R]
    [CommSemiring S] [Nontrivial S] (f : R →+* S) : InvariantBasisNumber R :=
  invariantBasisNumber_of_ringHom f

/-- Any semiring admitting a unital ring homomorphism into a nontrivial commutative semiring
satisfies the rank condition. -/
theorem rankCondition_of_ringHom_commSemiring {R : Type u} {S : Type v} [Semiring R]
    [CommSemiring S] [Nontrivial S] (f : R →+* S) : RankCondition R :=
  rankCondition_of_ringHom f

end RingHomPullback

section EndomorphismCounterexamples

/-- Left-shift endomorphism on `ℕ →₀ K`, sending the standard basis vector `e_0` to `0` and
`e_{n + 1}` to `e_n`. -/
noncomputable def shiftLeftEnd (K : Type u) [Semiring K] : Module.End K (ℕ →₀ K) :=
  Finsupp.linearCombination K fun n : ℕ ↦
    match n with
    | 0 => 0
    | k + 1 => Finsupp.single k (1 : K)

/-- Right-shift endomorphism on `ℕ →₀ K`, sending the standard basis vector `e_n` to `e_{n + 1}`. -/
noncomputable def shiftRightEnd (K : Type u) [Semiring K] : Module.End K (ℕ →₀ K) :=
  Finsupp.lmapDomain K K (fun n : ℕ ↦ n + 1)

/-- Action of `shiftLeftEnd K` on `Finsupp.single 0 c`. -/
@[simp]
theorem shiftLeftEnd_single_zero {K : Type u} [Semiring K] (c : K) :
    shiftLeftEnd K (Finsupp.single 0 c) = 0 := by
  simp [shiftLeftEnd]

/-- Action of `shiftLeftEnd K` on `Finsupp.single (n + 1) c`. -/
@[simp]
theorem shiftLeftEnd_single_succ {K : Type u} [Semiring K] (n : ℕ) (c : K) :
    shiftLeftEnd K (Finsupp.single (n + 1) c) = Finsupp.single n c := by
  simp [shiftLeftEnd]

/-- Action of `shiftLeftEnd K` on standard basis vectors `Finsupp.single n c`. -/
theorem shiftLeftEnd_single {K : Type u} [Semiring K] (n : ℕ) (c : K) :
    shiftLeftEnd K (Finsupp.single n c) =
      match n with
      | 0 => 0
      | k + 1 => Finsupp.single k c := by
  cases n with
  | zero => exact shiftLeftEnd_single_zero c
  | succ k => exact shiftLeftEnd_single_succ k c

/-- Action of `shiftRightEnd K` on standard basis vectors `Finsupp.single n c`. -/
@[simp]
theorem shiftRightEnd_single {K : Type u} [Semiring K] (n : ℕ) (c : K) :
    shiftRightEnd K (Finsupp.single n c) = Finsupp.single (n + 1) c := by
  simp [shiftRightEnd]

/-- The left shift is a left inverse to the right shift: `shiftLeftEnd K * shiftRightEnd K = 1`. -/
@[simp]
theorem shiftLeftEnd_mul_shiftRightEnd (K : Type u) [Semiring K] :
    shiftLeftEnd K * shiftRightEnd K = 1 := by
  refine Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    mul_apply_eq_comp, one_apply_eq_self]
  rw [shiftRightEnd_single, shiftLeftEnd_single_succ]

/-- When `K` is nontrivial, `shiftRightEnd K * shiftLeftEnd K ≠ 1` (since it kills `e_0`). -/
theorem shiftRightEnd_mul_shiftLeftEnd_ne_one (K : Type u) [Semiring K] [Nontrivial K] :
    shiftRightEnd K * shiftLeftEnd K ≠ 1 := by
  intro h
  have h0 : (shiftRightEnd K * shiftLeftEnd K) (Finsupp.single 0 (1 : K)) =
      (1 : Module.End K (ℕ →₀ K)) (Finsupp.single 0 (1 : K)) :=
    DFunLike.congr_fun h (Finsupp.single 0 (1 : K))
  rw [mul_apply_eq_comp, shiftLeftEnd_single_zero, (shiftRightEnd K).map_zero,
    one_apply_eq_self] at h0
  have h00 := congrArg (fun x : ℕ →₀ K ↦ x 0) h0
  simp only [Finsupp.zero_apply, Finsupp.single_eq_same] at h00
  exact zero_ne_one h00

/-- For every nontrivial semiring `K`, `Module.End K (ℕ →₀ K)` is not Dedekind-finite. -/
theorem not_isDedekindFiniteMonoid_end_finsupp_nat (K : Type u) [Semiring K] [Nontrivial K] :
    ¬ IsDedekindFiniteMonoid (Module.End K (ℕ →₀ K)) := fun _ ↦
  shiftRightEnd_mul_shiftLeftEnd_ne_one K
    (mul_eq_one_symm (shiftLeftEnd_mul_shiftRightEnd K))

/-- For every nontrivial semiring `K`, `Module.End K (ℕ →₀ K)` is not stably finite. -/
theorem not_isStablyFiniteRing_end_finsupp_nat (K : Type u) [Semiring K] [Nontrivial K] :
    ¬ IsStablyFiniteRing (Module.End K (ℕ →₀ K)) := fun _ ↦
  not_isDedekindFiniteMonoid_end_finsupp_nat K inferInstance

private noncomputable def evenIncl (K : Type u) [Semiring K] : Module.End K (ℕ →₀ K) :=
  Finsupp.lmapDomain K K (fun q : ℕ ↦ 2 * q)

private noncomputable def oddIncl (K : Type u) [Semiring K] : Module.End K (ℕ →₀ K) :=
  Finsupp.lmapDomain K K (fun q : ℕ ↦ 2 * q + 1)

private noncomputable def evenProj (K : Type u) [Semiring K] : Module.End K (ℕ →₀ K) :=
  Finsupp.linearCombination K fun n : ℕ ↦
    if n % 2 = 0 then Finsupp.single (n / 2) (1 : K) else 0

private noncomputable def oddProj (K : Type u) [Semiring K] : Module.End K (ℕ →₀ K) :=
  Finsupp.linearCombination K fun n : ℕ ↦
    if n % 2 = 1 then Finsupp.single (n / 2) (1 : K) else 0

private lemma evenProj_mul_evenIncl (K : Type u) [Semiring K] :
    evenProj K * evenIncl K = 1 := by
  refine Finsupp.lhom_ext' fun q ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    mul_apply_eq_comp, one_apply_eq_self, evenIncl, evenProj, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, Finsupp.linearCombination_single, one_smul]
  have hmod : (2 * q) % 2 = 0 := by omega
  have hdiv : (2 * q) / 2 = q := by omega
  simp [hmod, hdiv]

private lemma oddProj_mul_oddIncl (K : Type u) [Semiring K] :
    oddProj K * oddIncl K = 1 := by
  refine Finsupp.lhom_ext' fun q ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    mul_apply_eq_comp, one_apply_eq_self, oddIncl, oddProj, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, Finsupp.linearCombination_single, one_smul]
  have hmod : (2 * q + 1) % 2 = 1 := by omega
  have hdiv : (2 * q + 1) / 2 = q := by omega
  simp [hmod, hdiv]

private lemma evenProj_mul_oddIncl (K : Type u) [Semiring K] :
    evenProj K * oddIncl K = 0 := by
  refine Finsupp.lhom_ext' fun q ↦ LinearMap.ext_ring ?_
  simp [evenProj, oddIncl]

private lemma oddProj_mul_evenIncl (K : Type u) [Semiring K] :
    oddProj K * evenIncl K = 0 := by
  refine Finsupp.lhom_ext' fun q ↦ LinearMap.ext_ring ?_
  simp [oddProj, evenIncl]

private lemma evenIncl_mul_evenProj_add_oddIncl_mul_oddProj (K : Type u) [Semiring K] :
    evenIncl K * evenProj K + oddIncl K * oddProj K = 1 := by
  refine Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    LinearMap.add_apply, mul_apply_eq_comp, one_apply_eq_self, evenIncl, oddIncl,
    evenProj, oddProj, Finsupp.lmapDomain_apply, Finsupp.linearCombination_single, one_smul]
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · have hrec : 2 * (n / 2) = n := by omega
    simp [h0, hrec]
  · have hrec : 2 * (n / 2) + 1 = n := by omega
    simp [h1, hrec]

/-- Explicit left `E`-linear isomorphism `E ≃ₗ[E] (Fin 2 → E)` for the endomorphism semiring
`E = Module.End K (ℕ →₀ K)` obtained by splitting `ℕ` into even (`2q`) and odd (`2q + 1`)
coordinates. -/
noncomputable def endFinsuppNatEquivFinTwo (K : Type u) [Semiring K] :
    Module.End K (ℕ →₀ K) ≃ₗ[Module.End K (ℕ →₀ K)] (Fin 2 → Module.End K (ℕ →₀ K)) where
  toFun T i := T * if i = 0 then evenIncl K else oddIncl K
  invFun v := v 0 * evenProj K + v 1 * oddProj K
  left_inv T := by
    change T * evenIncl K * evenProj K + T * oddIncl K * oddProj K = T
    rw [mul_assoc, mul_assoc, ← mul_add, evenIncl_mul_evenProj_add_oddIncl_mul_oddProj, mul_one]
  right_inv v := by
    funext i
    fin_cases i
    · change (v 0 * evenProj K + v 1 * oddProj K) * evenIncl K = v 0
      rw [add_mul, mul_assoc, mul_assoc, evenProj_mul_evenIncl, oddProj_mul_evenIncl,
        mul_one, mul_zero, add_zero]
    · change (v 0 * evenProj K + v 1 * oddProj K) * oddIncl K = v 1
      rw [add_mul, mul_assoc, mul_assoc, evenProj_mul_oddIncl, oddProj_mul_oddIncl,
        mul_zero, mul_one, zero_add]
  map_add' S T := by
    funext i
    simp only [Pi.add_apply]
    rw [add_mul]
  map_smul' S T := by
    funext i
    simp [smul_eq_mul, mul_assoc]

/-- Action of the zeroth coordinate of `endFinsuppNatEquivFinTwo K T` on `Finsupp.single q c`. -/
@[simp]
theorem endFinsuppNatEquivFinTwo_apply_zero_single (K : Type u) [Semiring K]
    (T : Module.End K (ℕ →₀ K)) (q : ℕ) (c : K) :
    endFinsuppNatEquivFinTwo K T 0 (Finsupp.single q c) = T (Finsupp.single (2 * q) c) := by
  change (T * evenIncl K) (Finsupp.single q c) = T (Finsupp.single (2 * q) c)
  simp [evenIncl]

/-- Action of the first coordinate of `endFinsuppNatEquivFinTwo K T` on `Finsupp.single q c`. -/
@[simp]
theorem endFinsuppNatEquivFinTwo_apply_one_single (K : Type u) [Semiring K]
    (T : Module.End K (ℕ →₀ K)) (q : ℕ) (c : K) :
    endFinsuppNatEquivFinTwo K T 1 (Finsupp.single q c) = T (Finsupp.single (2 * q + 1) c) := by
  change (T * oddIncl K) (Finsupp.single q c) = T (Finsupp.single (2 * q + 1) c)
  simp [oddIncl]

/-- Action of `(endFinsuppNatEquivFinTwo K).symm v` on `Finsupp.single n c`. -/
theorem endFinsuppNatEquivFinTwo_symm_apply_single (K : Type u) [Semiring K]
    (v : Fin 2 → Module.End K (ℕ →₀ K)) (n : ℕ) (c : K) :
    (endFinsuppNatEquivFinTwo K).symm v (Finsupp.single n c) =
      if n % 2 = 0 then v 0 (Finsupp.single (n / 2) c) else v 1 (Finsupp.single (n / 2) c) := by
  change (v 0 * evenProj K + v 1 * oddProj K) (Finsupp.single n c) = _
  simp only [LinearMap.add_apply, mul_apply_eq_comp, evenProj, oddProj,
    Finsupp.linearCombination_single]
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · simp [h0]
  · simp [h1]

/-- For every semiring `K`, `Module.End K (ℕ →₀ K)` fails invariant basis number. -/
theorem not_invariantBasisNumber_end_finsupp_nat (K : Type u) [Semiring K] :
    ¬ InvariantBasisNumber (Module.End K (ℕ →₀ K)) := by
  intro hibn
  let R := Module.End K (ℕ →₀ K)
  let e : (Fin 1 → R) ≃ₗ[R] (Fin 2 → R) :=
    (LinearEquiv.funUnique (Fin 1) R R).trans (endFinsuppNatEquivFinTwo K)
  have h12 : 1 = 2 := @eq_of_fin_equiv R _ hibn 1 2 e
  omega

/-- For every semiring `K`, `Module.End K (ℕ →₀ K)` fails the rank condition. -/
theorem not_rankCondition_end_finsupp_nat (K : Type u) [Semiring K] :
    ¬ RankCondition (Module.End K (ℕ →₀ K)) := fun _ ↦
  not_invariantBasisNumber_end_finsupp_nat K inferInstance

/-- For every semiring `K`, `Module.End K (ℕ →₀ K)` fails the strong rank condition. -/
theorem not_strongRankCondition_end_finsupp_nat (K : Type u) [Semiring K] :
    ¬ StrongRankCondition (Module.End K (ℕ →₀ K)) := fun _ ↦
  not_rankCondition_end_finsupp_nat K inferInstance

end EndomorphismCounterexamples

section FreeAlgebraSeparation

private noncomputable def wordSplits {α : Type v} (w : FreeMonoid α) :
    Finset (FreeMonoid α × FreeMonoid α) := by
  classical
  exact (Finset.range (w.toList.length + 1)).image fun k ↦
    (FreeMonoid.ofList (w.toList.take k), FreeMonoid.ofList (w.toList.drop k))

private lemma mem_wordSplits_iff {α : Type v} {w : FreeMonoid α}
    {p : FreeMonoid α × FreeMonoid α} :
    p ∈ wordSplits w ↔ p.1 * p.2 = w := by
  classical
  simp only [wordSplits, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, _, rfl⟩
    apply FreeMonoid.toListEquiv.injective
    change (FreeMonoid.ofList (w.toList.take k) * FreeMonoid.ofList (w.toList.drop k)).toList =
      w.toList
    rw [FreeMonoid.toList_mul, FreeMonoid.toList_ofList, FreeMonoid.toList_ofList,
      List.take_append_drop]
  · intro hp
    refine ⟨p.1.toList.length, ?_, ?_⟩
    · have hlen := congrArg (fun u : FreeMonoid α ↦ u.toList.length) hp
      simp only [FreeMonoid.toList_mul, List.length_append] at hlen
      omega
    · have hlist := congrArg FreeMonoid.toList hp
      rw [FreeMonoid.toList_mul] at hlist
      refine Prod.ext ?_ ?_
      · apply FreeMonoid.toListEquiv.injective
        change (FreeMonoid.ofList (w.toList.take p.1.toList.length)).toList = p.1.toList
        simp [← hlist]
      · apply FreeMonoid.toListEquiv.injective
        change (FreeMonoid.ofList (w.toList.drop p.1.toList.length)).toList = p.2.toList
        simp [← hlist]

private def truncCon (K : Type u) (α : Type v) [Semiring K] (d : ℕ) :
    RingCon (MonoidAlgebra K (FreeMonoid α)) where
  r a b := ∀ w : FreeMonoid α, w.toList.length < d → a.coeff w = b.coeff w
  iseqv := ⟨fun _ _ _ ↦ rfl, fun h w hw ↦ (h w hw).symm,
    fun h₁ h₂ w hw ↦ (h₁ w hw).trans (h₂ w hw)⟩
  add' {a b c e} hab hce w hw := by
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, hab w hw, hce w hw]
  mul' {a b c e} hab hce w hw := by
    rw [MonoidAlgebra.coeff_mul_antidiag a c w (wordSplits w) mem_wordSplits_iff,
      MonoidAlgebra.coeff_mul_antidiag b e w (wordSplits w) mem_wordSplits_iff]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hmul : p.1 * p.2 = w := mem_wordSplits_iff.mp hp
    have hlen := congrArg (fun u : FreeMonoid α ↦ u.toList.length) hmul
    simp only [FreeMonoid.toList_mul, List.length_append] at hlen
    rw [hab p.1 (by omega), hce p.2 (by omega)]

private abbrev ShortWord (α : Type v) (d : ℕ) := {w : FreeMonoid α // w.toList.length < d}

private lemma finite_shortWord {α : Type v} [Finite α] (d : ℕ) : Finite (ShortWord α d) := by
  let f : ShortWord α d → (Fin d → Option α) := fun w i ↦ w.1.toList[i.1]?
  refine Finite.of_injective f ?_
  intro w₁ w₂ h
  apply Subtype.ext
  apply FreeMonoid.toListEquiv.injective
  change w₁.1.toList = w₂.1.toList
  refine List.ext_getElem? fun k ↦ ?_
  by_cases hk : k < d
  · exact congrFun h ⟨k, hk⟩
  · have h1 : w₁.1.toList.length ≤ k := by have := w₁.2; omega
    have h2 : w₂.1.toList.length ≤ k := by have := w₂.2; omega
    rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

private lemma finiteDimensional_truncQuotient (K : Type u) (α : Type v) [Field K] [Finite α]
    (d : ℕ) : Module.Finite K (truncCon K α d).Quotient := by
  have hfin : Finite (ShortWord α d) := finite_shortWord d
  let instFintype : Fintype (ShortWord α d) := Fintype.ofFinite (ShortWord α d)
  let ψ : (ShortWord α d → K) →ₗ[K] (truncCon K α d).Quotient :=
    { toFun := fun f ↦
        (truncCon K α d).mkₐ K (∑ w : ShortWord α d, MonoidAlgebra.single w.1 (f w))
      map_add' := fun f g ↦ by
        rw [← map_add]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        simp [MonoidAlgebra.single_add]
      map_smul' := fun r f ↦ by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        simp [MonoidAlgebra.smul_single] }
  refine Module.Finite.of_surjective ψ ?_
  intro q
  rcases RingCon.mkₐ_surjective (α := K) (truncCon K α d) q with ⟨a, rfl⟩
  refine ⟨fun w ↦ a.coeff w.1, ?_⟩
  change ((∑ w : ShortWord α d,
    MonoidAlgebra.single w.1 (a.coeff w.1) : MonoidAlgebra K (FreeMonoid α)) :
    (truncCon K α d).Quotient) = (a : (truncCon K α d).Quotient)
  rw [RingCon.eq]
  intro u hu
  have hcoeff :
      (∑ w : ShortWord α d, MonoidAlgebra.single w.1 (a.coeff w.1)).coeff u =
        ∑ w : ShortWord α d, (MonoidAlgebra.single w.1 (a.coeff w.1)).coeff u := by
    simp [MonoidAlgebra.coeff_sum]
  rw [hcoeff]
  rw [Finset.sum_eq_single ⟨u, hu⟩]
  · simp [MonoidAlgebra.coeff_single]
  · intro w _ hne
    have hne' : w.1 ≠ u := fun heq ↦ hne (Subtype.ext heq)
    simp [MonoidAlgebra.coeff_single, hne']
  · intro habs
    exact absurd (Finset.mem_univ _) habs

private noncomputable def truncPiHom (K : Type u) (α : Type v) [Semiring K] :
    MonoidAlgebra K (FreeMonoid α) →+* ∀ d : ℕ, (truncCon K α d).Quotient where
  toFun a d := (truncCon K α d).mk' a
  map_one' := by ext d; exact map_one (truncCon K α d).mk'
  map_mul' a b := by ext d; exact map_mul (truncCon K α d).mk' a b
  map_zero' := by ext d; exact map_zero (truncCon K α d).mk'
  map_add' a b := by ext d; exact map_add (truncCon K α d).mk' a b

private lemma truncPiHom_injective (K : Type u) (α : Type v) [Semiring K] :
    Function.Injective (truncPiHom K α) := by
  intro a b hab
  apply MonoidAlgebra.coeff_injective
  ext w
  have hd : (truncCon K α (w.toList.length + 1)).mk' a =
      (truncCon K α (w.toList.length + 1)).mk' b :=
    congrFun hab (w.toList.length + 1)
  have hrel : truncCon K α (w.toList.length + 1) a b :=
    (truncCon K α (w.toList.length + 1)).eq.mp hd
  exact hrel w (Nat.lt_succ_self _)

/-- Over any field `K` and finite alphabet `α`, the free associative algebra
`MonoidAlgebra K (FreeMonoid α)` is stably finite, via embedding into the direct product of its
finite-dimensional graded truncation quotients modulo words of length at least `d`. -/
theorem isStablyFiniteRing_monoidAlgebra_freeMonoid_of_field (K : Type u) (α : Type v)
    [Field K] [Finite α] : IsStablyFiniteRing (MonoidAlgebra K (FreeMonoid α)) := by
  have : IsStablyFiniteRing (∀ d : ℕ, (truncCon K α d).Quotient) :=
    isStablyFiniteRing_pi (fun d ↦ (truncCon K α d).Quotient) fun d ↦ by
      have hfinDim := finiteDimensional_truncQuotient K α d
      exact IsStablyFiniteRing.of_injective (Algebra.lmul K (truncCon K α d).Quotient).toRingHom
        Algebra.lmul_injective
  exact IsStablyFiniteRing.of_injective (truncPiHom K α) (truncPiHom_injective K α)

private lemma freeMonoid_mul_of_inj {α : Type v} {w₁ w₂ : FreeMonoid α} {i j : α}
    (h : w₁ * FreeMonoid.of i = w₂ * FreeMonoid.of j) : w₁ = w₂ ∧ i = j := by
  have hlist := congrArg FreeMonoid.toList h
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of] at hlist
  have hpair := List.append_inj' hlist (by simp)
  exact ⟨FreeMonoid.toListEquiv.injective hpair.1, (List.cons.inj hpair.2).1⟩

private lemma coeff_mul_single_of_right_eq {K : Type u} [Semiring K] {α : Type v}
    {a : MonoidAlgebra K (FreeMonoid α)} {w : FreeMonoid α} {c : α} :
    (a * MonoidAlgebra.single (FreeMonoid.of c) (1 : K)).coeff (w * FreeMonoid.of c) =
      a.coeff w :=
  (MonoidAlgebra.coeff_mul_single_eq_coeff_mul w fun _ _ ↦
    ⟨fun hm ↦ (freeMonoid_mul_of_inj hm).1, fun hm ↦ congrArg (· * FreeMonoid.of c) hm⟩).trans
    (mul_one _)

private lemma coeff_mul_single_of_right_ne {K : Type u} [Semiring K] {α : Type v}
    {a : MonoidAlgebra K (FreeMonoid α)} {w : FreeMonoid α} {c d : α} (hcd : c ≠ d) :
    (a * MonoidAlgebra.single (FreeMonoid.of c) (1 : K)).coeff (w * FreeMonoid.of d) = 0 :=
  MonoidAlgebra.coeff_mul_single_of_forall_mul_ne (1 : K) a fun _ hm ↦
    hcd (freeMonoid_mul_of_inj hm).2

/-- Over any semiring `K`, if an alphabet `α` contains two distinct elements `a₀ ≠ a₁`,
then `MonoidAlgebra K (FreeMonoid α)` fails the strong rank condition, witnessed by the injective
left-linear map `(u, v) ↦ u * x_{a₀} + v * x_{a₁}`. -/
theorem not_strongRankCondition_monoidAlgebra_freeMonoid {K : Type u} [Semiring K]
    {α : Type v} {a₀ a₁ : α} (hne : a₀ ≠ a₁) :
    ¬ StrongRankCondition (MonoidAlgebra K (FreeMonoid α)) := by
  intro hsrc
  let A := MonoidAlgebra K (FreeMonoid α)
  let x₀ : A := MonoidAlgebra.single (FreeMonoid.of a₀) 1
  let x₁ : A := MonoidAlgebra.single (FreeMonoid.of a₁) 1
  let f : (Fin 2 → A) →ₗ[A] (Fin 1 → A) :=
    { toFun := fun v _ ↦ v 0 * x₀ + v 1 * x₁
      map_add' := fun u v ↦ by
        funext _
        simp [add_mul, add_add_add_comm]
      map_smul' := fun a v ↦ by
        funext _
        simp [mul_add, mul_assoc] }
  have hf : Function.Injective f := by
    intro u v huv
    have heq : u 0 * x₀ + u 1 * x₁ = v 0 * x₀ + v 1 * x₁ := congrFun huv 0
    funext i
    fin_cases i
    · apply MonoidAlgebra.coeff_injective
      ext w
      have h0 := congrArg (fun a : A ↦ a.coeff (w * FreeMonoid.of a₀)) heq
      dsimp only [x₀, x₁] at h0
      rw [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add,
        Finsupp.add_apply, Finsupp.add_apply,
        coeff_mul_single_of_right_eq (K := K) (α := α),
        coeff_mul_single_of_right_ne (K := K) (α := α) hne.symm,
        coeff_mul_single_of_right_eq (K := K) (α := α),
        coeff_mul_single_of_right_ne (K := K) (α := α) hne.symm,
        add_zero, add_zero] at h0
      exact h0
    · apply MonoidAlgebra.coeff_injective
      ext w
      have h1 := congrArg (fun a : A ↦ a.coeff (w * FreeMonoid.of a₁)) heq
      dsimp only [x₀, x₁] at h1
      rw [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add,
        Finsupp.add_apply, Finsupp.add_apply,
        coeff_mul_single_of_right_ne (K := K) (α := α) hne,
        coeff_mul_single_of_right_eq (K := K) (α := α),
        coeff_mul_single_of_right_ne (K := K) (α := α) hne,
        coeff_mul_single_of_right_eq (K := K) (α := α),
        zero_add, zero_add] at h1
      exact h1
  have hle : 2 ≤ 1 := le_of_fin_injective A f hf
  omega

/-- The rational free algebra `ℚ⟨x, y⟩ = MonoidAlgebra ℚ (FreeMonoid (Fin 2))` is stably
finite. -/
theorem isStablyFiniteRing_freeAlgebra_rat_fin_two :
    IsStablyFiniteRing (MonoidAlgebra ℚ (FreeMonoid (Fin 2))) :=
  isStablyFiniteRing_monoidAlgebra_freeMonoid_of_field ℚ (Fin 2)

/-- **Strict separation between stable finiteness / rank condition / IBN and the strong rank**:
the rational free algebra `MonoidAlgebra ℚ (FreeMonoid (Fin 2))` is stably finite, satisfies the
rank condition, and has invariant basis number, yet fails the strong rank condition. -/
theorem exists_stablyFinite_not_strongRank :
    IsStablyFiniteRing (MonoidAlgebra ℚ (FreeMonoid (Fin 2))) ∧
      RankCondition (MonoidAlgebra ℚ (FreeMonoid (Fin 2))) ∧
      InvariantBasisNumber (MonoidAlgebra ℚ (FreeMonoid (Fin 2))) ∧
      ¬ StrongRankCondition (MonoidAlgebra ℚ (FreeMonoid (Fin 2))) :=
  ⟨isStablyFiniteRing_freeAlgebra_rat_fin_two,
   rankCondition_of_ringHom_commSemiring (MonoidAlgebra.augmentation ℚ (FreeMonoid (Fin 2))),
   invariantBasisNumber_of_ringHom_commSemiring (MonoidAlgebra.augmentation ℚ (FreeMonoid (Fin 2))),
   not_strongRankCondition_monoidAlgebra_freeMonoid (K := ℚ) (by decide : (0 : Fin 2) ≠ 1)⟩

/-- Unlike `RankCondition` and `InvariantBasisNumber`, the strong rank condition does NOT pull
back along arbitrary surjective ring homomorphisms: the augmentation map
`MonoidAlgebra ℚ (FreeMonoid (Fin 2)) →+* ℚ` is surjective onto a field (`StrongRankCondition ℚ`)
yet its domain fails `StrongRankCondition`. -/
theorem strongRankCondition_not_pulled_back_by_surjective_ringHom :
    ∃ (f : MonoidAlgebra ℚ (FreeMonoid (Fin 2)) →+* ℚ),
      Function.Surjective f ∧ StrongRankCondition ℚ ∧
        ¬ StrongRankCondition (MonoidAlgebra ℚ (FreeMonoid (Fin 2))) := by
  refine ⟨MonoidAlgebra.augmentation ℚ (FreeMonoid (Fin 2)), ?_, inferInstance,
    not_strongRankCondition_monoidAlgebra_freeMonoid (K := ℚ) (by decide : (0 : Fin 2) ≠ 1)⟩
  intro q
  exact ⟨MonoidAlgebra.single (1 : FreeMonoid (Fin 2)) q,
    MonoidAlgebra.augmentation_single ℚ (1 : FreeMonoid (Fin 2)) q⟩

end FreeAlgebraSeparation

section PositiveWitnesses

example :
    (IsStablyFiniteRing ℤ ∧ IsDedekindFiniteMonoid ℤ ∧ StrongRankCondition ℤ ∧
      RankCondition ℤ ∧ InvariantBasisNumber ℤ) ∧
    (IsStablyFiniteRing ℚ ∧ IsDedekindFiniteMonoid ℚ ∧ StrongRankCondition ℚ ∧
      RankCondition ℚ ∧ InvariantBasisNumber ℚ) ∧
    (IsStablyFiniteRing (Matrix (Fin 2) (Fin 2) ℚ) ∧
      IsDedekindFiniteMonoid (Matrix (Fin 2) (Fin 2) ℚ) ∧
      StrongRankCondition (Matrix (Fin 2) (Fin 2) ℚ) ∧
      RankCondition (Matrix (Fin 2) (Fin 2) ℚ) ∧
      InvariantBasisNumber (Matrix (Fin 2) (Fin 2) ℚ)) :=
  ⟨orzech_implies_stablyFinite_and_strongRank_and_ibn ℤ,
   orzech_implies_stablyFinite_and_strongRank_and_ibn ℚ,
   orzech_implies_stablyFinite_and_strongRank_and_ibn (Matrix (Fin 2) (Fin 2) ℚ)⟩

end PositiveWitnesses

end PaperLib.LinearAlgebra.InvariantBasisNumber
