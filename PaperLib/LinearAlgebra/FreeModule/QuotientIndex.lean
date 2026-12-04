/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FreeModule.ModN
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import TauCeti.Algebra.Module.Primitive
public import TauCeti.LinearAlgebra.Exact

import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.LinearAlgebra.FreeModule.ModN
import TauCeti.RingTheory.Length.Determinant

/-!
# Annihilator-Scaled Inverses, Endomorphism Cokernel Towers, and Modular Reduction

This module develops cokernel annihilators, endomorphism cokernel towers over principal ideal
domains, and functorial modular reduction on $G / n G$:
1. **Annihilator-scaled inverses, adjugates, and integral cokernel exponents**: uniqueness and
   three-way `List.TFAE` characterization of $r$-scaled inverses of injective linear maps,
   `PaperLib.LinearMap.adjugateOfBases` over commutative rings, and integral cokernel exponent
   bounds with the $2 < 4$ separation witness on $\mathbb{Z}^2$.
2. **Composable cokernel exact sequences, cardinality, length, and algebra dimension**:
   injectivity of `LinearMap.cokerToCokerComp` (`PaperLib.LinearMap.injective_cokerToCokerComp`)
   with unconditional `Nat.card` multiplicativity, PID Jordan–Hölder length
   $\mathrm{length}_R(M / \mathrm{im}(f)) = \mathrm{ord}_R(\det(f))$ and additivity, and
   $F$-dimension formulas specializing over $F[X]$ to $\dim_F(M / \mathrm{im}(f)) = \deg(\det(f))$.
3. **Functorial reduction, Chinese remainder decomposition, and prime detection on `ModN`**:
   `PaperLib.ModN.map`, `PaperLib.ModN.congr`, `PaperLib.ModN.factor`, and
   `PaperLib.ModN.chineseRemainderEquiv` on arbitrary abelian groups, matrix and determinant
   reduction compatibility, and arbitrary-rank prime detection of `TauCeti.IsPrimitive`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.LinearMap.adjugateOfBases`: the $R$-linear map $N \to M$ whose matrix relative to
  bases $b_N$ and $b_M$ is the adjugate of $[f]_{b_M, b_N}$.
* `PaperLib.ModN.map`, `PaperLib.ModN.congr`, `PaperLib.ModN.factor`,
  `PaperLib.ModN.chineseRemainderEquiv`: functorial $(\mathbb{Z}/n\mathbb{Z})$-linear reduction,
  isomorphism transport, modulus transition, and Chinese remainder decomposition on `ModN`.

## Main results

* `PaperLib.LinearMap.eq_of_comp_eq_smul_id`, `PaperLib.LinearMap.scaled_inverse_tfae`,
  `PaperLib.LinearMap.exists_comp_eq_smul_id_iff_mem_annihilator`,
  `PaperLib.LinearMap.exists_comp_eq_smul_id_iff_forall_smul_mem_range`,
  `PaperLib.LinearMap.existsUnique_comp_eq_smul_id_of_mem_annihilator`: uniqueness and three-way
  characterization of scaled inverses via cokernel annihilators.
* `PaperLib.LinearMap.toMatrix_adjugateOfBases`, `PaperLib.LinearMap.comp_adjugateOfBases`,
  `PaperLib.LinearMap.adjugateOfBases_comp`,
  `PaperLib.LinearMap.det_toMatrix_mem_annihilator_quotient_range`: adjugate annihilation over
  arbitrary commutative rings.
* `PaperLib.LinearMap.exponent_quotient_range_dvd_index`,
  `PaperLib.LinearMap.exists_comp_eq_nsmul_id_iff_exponent_dvd`,
  `PaperLib.LinearMap.finite_quotient_range_of_injective`,
  `PaperLib.LinearMap.exponent_quotient_range_pos`,
  `PaperLib.LinearMap.exponent_lt_index_two_nsmul_intProd`: integral cokernel exponent bounds and
  separation from subgroup index on $\mathbb{Z}^2$.
* `PaperLib.LinearMap.injective_cokerToCokerComp`, `PaperLib.LinearMap.card_quotient_range_comp`,
  `PaperLib.LinearMap.length_quotient_range_comp`,
  `PaperLib.LinearMap.length_quotient_range_eq_ord_det`: composable cokernel exactness, `Nat.card`
  multiplicativity, and PID cokernel length formulas.
* `PaperLib.LinearMap.lift_rank_quotient_range_eq_lift_rank_quotient_span_det`,
  `PaperLib.LinearMap.rank_quotient_range_eq_rank_quotient_span_det`,
  `PaperLib.LinearMap.finiteDimensional_quotient_range_iff`,
  `PaperLib.LinearMap.finrank_quotient_range_eq_finrank_quotient_span_det`,
  `PaperLib.LinearMap.finiteDimensional_quotient_range_polynomial`,
  `PaperLib.LinearMap.finrank_quotient_range_eq_natDegree_det`: base-field rank/dimension
  identities over PID $F$-algebras and $F[X]$.
* `PaperLib.ModN.toMatrix_map`, `PaperLib.ModN.det_map`,
  `PaperLib.ModN.bijective_map_iff_isUnit_det`,
  `PaperLib.ModN.bijective_map_iff_coprime_natAbs_det`,
  `PaperLib.FreeModule.isPrimitive_iff_forall_prime_mkQ_ne_zero`: modular matrix reduction,
  invertibility criteria, and local-to-global prime detection of `TauCeti.IsPrimitive`.

## References

* [N. Bourbaki, *Algebra. II. Chapters 4–7*][bourbaki1981] (1990), Springer-Verlag, Berlin, Ch. VII,
  §§2–4, ISBN 3-540-19375-8, MR1080964.
* W. Fulton, *Intersection Theory* (1998), Springer-Verlag, Berlin, Appendix A.2, ISBN
  978-3-540-62046-4.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. II, §2; Ch. III, §7;
  Ch. XIII, §§4–5, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

cokernel, annihilator, adjugate, exponent, Jordan–Hölder length, Smith normal form, ModN,
Chinese remainder theorem, primitive vector
-/

public section

namespace PaperLib

section LinearMapSection

open _root_.LinearMap (cokerToCokerComp cokerToCokerComp_mk det_eq_zero_iff_ker_ne_bot det_toMatrix
  finrank_range_of_inj ker_eq_bot lsmul lsmul_apply range range_comp range_comp_le_range toMatrix
  toMatrix_apply toMatrix_comp toMatrix_id toMatrix_mulVec_repr)

namespace LinearMap

/-! ### Annihilator-scaled inverses, adjugate bounds, and integral cokernel exponents -/

section ScaledInverse

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

/-- For an injective $R$-linear map $f : M \to N$ and $r \in R$, at most one $R$-linear map
$g : N \to M$ satisfies $f \circ g = r \cdot \mathrm{id}_N$. -/
theorem eq_of_comp_eq_smul_id {f : M →ₗ[R] N} (hf : Function.Injective f) {r : R}
    {g₁ g₂ : N →ₗ[R] M} (h₁ : f ∘ₗ g₁ = r • LinearMap.id) (h₂ : f ∘ₗ g₂ = r • LinearMap.id) :
    g₁ = g₂ := by
  ext y
  exact hf (by simpa using DFunLike.congr_fun (h₁.trans h₂.symm) y)

/-- Three-way `List.TFAE` equivalence for an injective $R$-linear map $f : M \to N$ and $r \in R$:
existence of a two-sided $r$-scaled inverse, $r \in \mathrm{ann}_R(N / \mathrm{im}(f))$, and
$\forall y \in N,\; r \cdot y \in \mathrm{im}(f)$. -/
theorem scaled_inverse_tfae {f : M →ₗ[R] N} (hf : Function.Injective f) (r : R) :
    [∃ g : N →ₗ[R] M, f ∘ₗ g = r • LinearMap.id ∧ g ∘ₗ f = r • LinearMap.id,
     r ∈ Module.annihilator R (N ⧸ range f),
     ∀ y : N, r • y ∈ range f].TFAE := by
  tfae_have 1 → 3
  | ⟨g, hfg, _⟩, y => ⟨g y, by simpa using DFunLike.congr_fun hfg y⟩
  tfae_have 3 → 2
  | h => Module.mem_annihilator.mpr fun q ↦ by
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact (Submodule.Quotient.mk_eq_zero _).mpr (h y)
  tfae_have 2 → 3
  | h, y =>
      (Submodule.Quotient.mk_eq_zero _).mp (Module.mem_annihilator.mp h (Submodule.Quotient.mk y))
  tfae_have 3 → 1
  | h => by
    let g : N →ₗ[R] M :=
      (LinearEquiv.ofInjective f hf).symm.toLinearMap ∘ₗ
        (r • LinearMap.id).codRestrict (range f) h
    have hfg : f ∘ₗ g = r • LinearMap.id := by ext y; simp [g]
    exact ⟨g, hfg, LinearMap.ext fun x ↦ hf (by simpa using DFunLike.congr_fun hfg (f x))⟩
  tfae_finish

/-- An injective $R$-linear map $f : M \to N$ admits a two-sided $r$-scaled inverse if and only if
$r$ annihilates the cokernel $N / \mathrm{im}(f)$. -/
theorem exists_comp_eq_smul_id_iff_mem_annihilator {f : M →ₗ[R] N} (hf : Function.Injective f)
    (r : R) :
    (∃ g : N →ₗ[R] M, f ∘ₗ g = r • LinearMap.id ∧ g ∘ₗ f = r • LinearMap.id) ↔
      r ∈ Module.annihilator R (N ⧸ range f) :=
  (scaled_inverse_tfae hf r).out 1 2

/-- An injective $R$-linear map $f : M \to N$ admits a two-sided $r$-scaled inverse if and only if
$r \cdot y \in \mathrm{im}(f)$ for every $y \in N$. -/
theorem exists_comp_eq_smul_id_iff_forall_smul_mem_range {f : M →ₗ[R] N}
    (hf : Function.Injective f) (r : R) :
    (∃ g : N →ₗ[R] M, f ∘ₗ g = r • LinearMap.id ∧ g ∘ₗ f = r • LinearMap.id) ↔
      ∀ y : N, r • y ∈ range f :=
  (scaled_inverse_tfae hf r).out 1 3

/-- Unique existence of a two-sided $r$-scaled inverse when $f : M \to N$ is injective and
$r \in \mathrm{ann}_R(N / \mathrm{im}(f))$. -/
theorem existsUnique_comp_eq_smul_id_of_mem_annihilator {f : M →ₗ[R] N}
    (hf : Function.Injective f) {r : R} (hr : r ∈ Module.annihilator R (N ⧸ range f)) :
    ∃! g : N →ₗ[R] M, f ∘ₗ g = r • LinearMap.id ∧ g ∘ₗ f = r • LinearMap.id := by
  obtain ⟨g, hg⟩ := (exists_comp_eq_smul_id_iff_mem_annihilator hf r).mpr hr
  exact ⟨g, hg, fun g' hg' ↦ eq_of_comp_eq_smul_id hf hg'.1 hg.1⟩

end ScaledInverse

section Adjugate

variable {R M N ι : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  [Fintype ι]

/-- Given finite bases $b_M$ of $M$ and $b_N$ of $N$ indexed by $\iota$ over a commutative ring
$R$, `PaperLib.LinearMap.adjugateOfBases bM bN f` is the $R$-linear map $N \to M$ whose matrix
relative to $b_N$ and $b_M$ is $\mathrm{adj}([f]_{b_M, b_N})$. -/
noncomputable def adjugateOfBases (bM : Module.Basis ι R M) (bN : Module.Basis ι R N)
    (f : M →ₗ[R] N) : N →ₗ[R] M := by
  classical
  exact Matrix.toLin bN bM (toMatrix bM bN f).adjugate

/-- Definitional characterization of `PaperLib.LinearMap.adjugateOfBases` via `Matrix.toLin`. -/
theorem adjugateOfBases_def [DecidableEq ι] (bM : Module.Basis ι R M) (bN : Module.Basis ι R N)
    (f : M →ₗ[R] N) :
    adjugateOfBases bM bN f = Matrix.toLin bN bM (toMatrix bM bN f).adjugate := by
  unfold adjugateOfBases
  congr!

/-- The matrix of `PaperLib.LinearMap.adjugateOfBases bM bN f` relative to `bN` and `bM` is the
adjugate of the matrix of `f` relative to `bM` and `bN`. -/
@[simp, grind =]
theorem toMatrix_adjugateOfBases [DecidableEq ι] (bM : Module.Basis ι R M)
    (bN : Module.Basis ι R N) (f : M →ₗ[R] N) :
    toMatrix bN bM (adjugateOfBases bM bN f) = (toMatrix bM bN f).adjugate := by
  rw [adjugateOfBases_def, LinearMap.toMatrix_toLin]

/-- Right composition with `PaperLib.LinearMap.adjugateOfBases` scales $\mathrm{id}_N$ by
$\det([f]_{b_M, b_N})$. -/
@[simp, grind =]
theorem comp_adjugateOfBases [DecidableEq ι] (bM : Module.Basis ι R M) (bN : Module.Basis ι R N)
    (f : M →ₗ[R] N) :
    f ∘ₗ adjugateOfBases bM bN f = (toMatrix bM bN f).det • LinearMap.id := by
  apply (toMatrix bN bN).injective
  rw [toMatrix_comp bN bM bN, toMatrix_adjugateOfBases, Matrix.mul_adjugate, map_smul, toMatrix_id]

/-- Left composition with `PaperLib.LinearMap.adjugateOfBases` scales $\mathrm{id}_M$ by
$\det([f]_{b_M, b_N})$. -/
@[simp, grind =]
theorem adjugateOfBases_comp [DecidableEq ι] (bM : Module.Basis ι R M) (bN : Module.Basis ι R N)
    (f : M →ₗ[R] N) :
    adjugateOfBases bM bN f ∘ₗ f = (toMatrix bM bN f).det • LinearMap.id := by
  apply (toMatrix bM bM).injective
  rw [toMatrix_comp bM bN bM, toMatrix_adjugateOfBases, Matrix.adjugate_mul, map_smul, toMatrix_id]

/-- Evaluating `f (adjugateOfBases bM bN f y)` scales `y` by $\det([f]_{b_M, b_N})$. -/
@[simp, grind =]
theorem apply_adjugateOfBases_apply [DecidableEq ι] (bM : Module.Basis ι R M)
    (bN : Module.Basis ι R N) (f : M →ₗ[R] N) (y : N) :
    f (adjugateOfBases bM bN f y) = (toMatrix bM bN f).det • y :=
  DFunLike.congr_fun (comp_adjugateOfBases bM bN f) y

/-- Evaluating `adjugateOfBases bM bN f (f x)` scales `x` by $\det([f]_{b_M, b_N})$. -/
@[simp, grind =]
theorem adjugateOfBases_apply_apply [DecidableEq ι] (bM : Module.Basis ι R M)
    (bN : Module.Basis ι R N) (f : M →ₗ[R] N) (x : M) :
    adjugateOfBases bM bN f (f x) = (toMatrix bM bN f).det • x :=
  DFunLike.congr_fun (adjugateOfBases_comp bM bN f) x

/-- Over any commutative ring $R$, $\det([f]_{b_M, b_N})$ annihilates $N / \mathrm{im}(f)$. -/
theorem det_toMatrix_mem_annihilator_quotient_range [DecidableEq ι] (bM : Module.Basis ι R M)
    (bN : Module.Basis ι R N) (f : M →ₗ[R] N) :
    (toMatrix bM bN f).det ∈ Module.annihilator R (N ⧸ range f) := by
  rw [Module.mem_annihilator]
  intro q
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    ⟨adjugateOfBases bM bN f y, apply_adjugateOfBases_apply bM bN f y⟩

end Adjugate

section IntGeneral

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- For any $\mathbb{Z}$-linear map $f : M \to N$, $\mathrm{exp}(N / \mathrm{im}(f))$ divides the
subgroup index $[N : \mathrm{im}(f)]$. -/
theorem exponent_quotient_range_dvd_index (f : M →ₗ[ℤ] N) :
    AddMonoid.exponent (N ⧸ range f) ∣ (range f).toAddSubgroup.index := by
  rw [AddSubgroup.index_eq_card]
  exact AddGroup.exponent_dvd_nat_card

/-- For an injective $\mathbb{Z}$-linear map $f : M \to N$ and $c \in \mathbb{N}$, there exists
$g : N \to_{\mathbb{Z}} M$ with $f \circ g = c \cdot \mathrm{id}_N$ and
$g \circ f = c \cdot \mathrm{id}_M$ if and only if $\mathrm{exp}(N / \mathrm{im}(f)) \mid c$. -/
theorem exists_comp_eq_nsmul_id_iff_exponent_dvd {f : M →ₗ[ℤ] N} (hf : Function.Injective f)
    (c : ℕ) :
    (∃ g : N →ₗ[ℤ] M, f ∘ₗ g = c • LinearMap.id ∧ g ∘ₗ f = c • LinearMap.id) ↔
      AddMonoid.exponent (N ⧸ range f) ∣ c := by
  have hlhs :
      (∃ g : N →ₗ[ℤ] M, f ∘ₗ g = c • LinearMap.id ∧ g ∘ₗ f = c • LinearMap.id) ↔
        (∃ g : N →ₗ[ℤ] M, f ∘ₗ g = (c : ℤ) • LinearMap.id ∧ g ∘ₗ f = (c : ℤ) • LinearMap.id) := by
    simp only [natCast_zsmul]
  rw [hlhs, exists_comp_eq_smul_id_iff_mem_annihilator hf (c : ℤ), Module.mem_annihilator,
    AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero]
  simp only [natCast_zsmul]

end IntGeneral

section IntFiniteFree

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]

/-- If $f : M \to N$ is an injective $\mathbb{Z}$-linear map into a finitely generated free
$\mathbb{Z}$-module $N$ of equal `Module.finrank`, then $N / \mathrm{im}(f)$ is finite. -/
theorem finite_quotient_range_of_injective {f : M →ₗ[ℤ] N} (hf : Function.Injective f)
    (hrank : Module.finrank ℤ M = Module.finrank ℤ N) :
    Finite (N ⧸ range f) :=
  Submodule.finiteQuotientOfFreeOfRankEq _ ((finrank_range_of_inj hf).trans hrank)

/-- If $f : M \to N$ is an injective $\mathbb{Z}$-linear map into a finitely generated free
$\mathbb{Z}$-module $N$ of equal `Module.finrank`, then $\mathrm{exp}(N / \mathrm{im}(f)) > 0$. -/
theorem exponent_quotient_range_pos {f : M →ₗ[ℤ] N} (hf : Function.Injective f)
    (hrank : Module.finrank ℤ M = Module.finrank ℤ N) :
    0 < AddMonoid.exponent (N ⧸ range f) := by
  have : Finite (N ⧸ range f) := finite_quotient_range_of_injective hf hrank
  exact Nat.pos_of_ne_zero AddMonoid.exponent_ne_zero_of_finite

end IntFiniteFree

section IntWitness

private lemma lsmul_two_intProd_eq_two_nsmul_id :
    lsmul ℤ (ℤ × ℤ) (2 : ℕ) = (2 : ℕ) • (LinearMap.id : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ)) := by
  ext <;> simp

/-- On $\mathbb{Z} \times \mathbb{Z}$, $f = 2 \cdot \mathrm{id}$ has cokernel exponent $2$. -/
theorem exponent_quotient_range_two_nsmul_intProd :
    AddMonoid.exponent ((ℤ × ℤ) ⧸ range ((2 : ℕ) • (LinearMap.id : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ)))) =
      2 := by
  rw [← lsmul_two_intProd_eq_two_nsmul_id]
  change AddMonoid.exponent (_root_.ModN (ℤ × ℤ) 2) = 2
  have hdiv : AddMonoid.exponent (_root_.ModN (ℤ × ℤ) 2) ∣ 2 := by
    refine AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun q ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, by simp⟩
  have hnt : Nontrivial (_root_.ModN (ℤ × ℤ) 2) := by
    refine ⟨⟨0, _root_.ModN.mkQ 2 (1, 0), fun h ↦ ?_⟩⟩
    obtain ⟨⟨a, b⟩, hab⟩ := (Submodule.Quotient.mk_eq_zero _).mp h.symm
    have ha : 2 * a = 1 := by simpa [two_mul] using (Prod.ext_iff.mp hab).1
    omega
  exact Nat.le_antisymm (Nat.le_of_dvd (by decide) hdiv) AddMonoid.one_lt_exponent

/-- On $\mathbb{Z} \times \mathbb{Z}$, $f = 2 \cdot \mathrm{id}$ has image of index $4$. -/
theorem index_range_two_nsmul_intProd :
    (range ((2 : ℕ) • (LinearMap.id : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ)))).toAddSubgroup.index = 4 := by
  rw [AddSubgroup.index_eq_card, ← lsmul_two_intProd_eq_two_nsmul_id]
  change Nat.card (_root_.ModN (ℤ × ℤ) 2) = 4
  rw [_root_.ModN.natCard_eq, Module.finrank_prod, Module.finrank_self]
  norm_num

/-- Strict separation witness on $\mathbb{Z} \times \mathbb{Z}$: cokernel exponent $2 < 4$ index. -/
theorem exponent_lt_index_two_nsmul_intProd :
    AddMonoid.exponent ((ℤ × ℤ) ⧸ range ((2 : ℕ) • (LinearMap.id : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ)))) <
      (range ((2 : ℕ) • (LinearMap.id : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ)))).toAddSubgroup.index := by
  rw [exponent_quotient_range_two_nsmul_intProd, index_range_two_nsmul_intProd]
  decide

end IntWitness

/-! ### Composable cokernel exact sequences, cardinality, length, and algebra dimension -/

section CokernelExact

variable {R L M N : Type*} [Ring R] [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]
  [Module R L] [Module R M] [Module R N]

/-- When $g : M \to N$ is injective, `f.cokerToCokerComp g` is injective. -/
theorem injective_cokerToCokerComp (f : L →ₗ[R] M) {g : M →ₗ[R] N} (hg : Function.Injective g) :
    Function.Injective (cokerToCokerComp f g) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [cokerToCokerComp_mk, Submodule.Quotient.mk_eq_zero] at hq
  obtain ⟨x, hx⟩ := hq
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, hg hx⟩

/-- Unconditional `Nat.card` multiplicativity for composable cokernels when $g : M \to N$ is
injective: $|N / \mathrm{im}(g \circ f)|_0 = |N / \mathrm{im}(g)|_0 \cdot |M / \mathrm{im}(f)|_0$.
-/
theorem card_quotient_range_comp (f : L →ₗ[R] M) {g : M →ₗ[R] N} (hg : Function.Injective g) :
    Nat.card (N ⧸ range (g ∘ₗ f)) =
      Nat.card (N ⧸ range g) * Nat.card (M ⧸ range f) := by
  let S := range (cokerToCokerComp f g)
  have hlagrange := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup S.toAddSubgroup
  have hquot : ((N ⧸ range (g ∘ₗ f)) ⧸ S) ≃ₗ[R] (N ⧸ range g) :=
    Function.Exact.linearEquivOfSurjective
      (_root_.LinearMap.exact_cokerToCokerComp_factor f g)
      (Submodule.factor_surjective (range_comp_le_range f g))
  have hsub : S ≃ₗ[R] (M ⧸ range f) :=
    (LinearEquiv.ofInjective (cokerToCokerComp f g) (injective_cokerToCokerComp f hg)).symm
  have hcard1 : Nat.card ((N ⧸ range (g ∘ₗ f)) ⧸ S.toAddSubgroup) = Nat.card (N ⧸ range g) :=
    Nat.card_congr hquot.toEquiv
  have hcard2 : Nat.card S.toAddSubgroup = Nat.card (M ⧸ range f) :=
    Nat.card_congr hsub.toEquiv
  rw [hlagrange, hcard1, hcard2]

end CokernelExact

section DomainLength

variable {R M : Type*} [CommRing R] [IsDomain R]
  [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]

/-- Over an integral domain $R$, for $f, g \in \mathrm{End}_R(M)$ on a finitely generated free
$R$-module $M$ with $\det(g) \neq 0$,
$\mathrm{length}_R(M / \mathrm{im}(g \circ f)) = \mathrm{length}_R(M / \mathrm{im}(g)) +
\mathrm{length}_R(M / \mathrm{im}(f))$. -/
theorem length_quotient_range_comp (f : M →ₗ[R] M) {g : M →ₗ[R] M} (hg : g.det ≠ 0) :
    Module.length R (M ⧸ range (g ∘ₗ f)) =
      Module.length R (M ⧸ range g) + Module.length R (M ⧸ range f) := by
  have hg_inj : Function.Injective g :=
    ker_eq_bot.mp (not_ne_iff.mp (mt det_eq_zero_iff_ker_ne_bot.mpr hg))
  exact TauCeti.length_quotient_range_comp hg_inj f

end DomainLength

section PIDLength

variable {R M : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]

/-- Over a principal ideal domain $R$, for $f \in \mathrm{End}_R(M)$ on a finitely generated free
$R$-module $M$ with $\det(f) \neq 0$,
$\mathrm{length}_R(M / \mathrm{im}(f)) = \mathrm{ord}_R(\det(f))$. -/
theorem length_quotient_range_eq_ord_det {f : M →ₗ[R] M} (hf : f.det ≠ 0) :
    Module.length R (M ⧸ range f) = Ring.ord R f.det := by
  classical
  let b := Module.Free.chooseBasis R M
  have hA : (toMatrix b b f).det ≠ 0 := by rwa [det_toMatrix]
  rw [b.length_quotient_range_eq_length_quotient_range_toMatrix f,
    Matrix.length_quotient_range_mulVecLin_eq_ord_det _ hA, det_toMatrix]

end PIDLength

section AlgebraDimension

universe u v w

private lemma rank_pi_fin (F : Type u) [Field F] :
    ∀ (m : ℕ) (φ : Fin m → Type v) [∀ i, AddCommGroup (φ i)] [∀ i, Module F (φ i)],
      Module.rank F (∀ i, φ i) = ∑ i, Module.rank F (φ i)
  | 0, φ, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact rank_subsingleton' F _
  | m + 1, φ, _, _ => by
    rw [(Fin.consLinearEquiv F φ).symm.rank_eq, rank_prod', Fin.sum_univ_succ,
      rank_pi_fin F m (fun i ↦ φ i.succ)]

private lemma rank_quotient_span_mul {F R : Type*} [Field F] [CommRing R] [IsDomain R]
    [Algebra F R] (a b : R) (ha : a ≠ 0) :
    Module.rank F (R ⧸ Ideal.span {a * b}) =
      Module.rank F (R ⧸ Ideal.span {a}) + Module.rank F (R ⧸ Ideal.span {b}) := by
  let φ : (R ⧸ Ideal.span {b}) →ₗ[R] (R ⧸ Ideal.span {a * b}) :=
    Submodule.mapQ (Ideal.span {b}) (Ideal.span {a * b}) (lsmul R R a)
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (Ideal.mem_span_singleton.mpr (dvd_refl (a * b)))))
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (a * r) = (0 : R ⧸ Ideal.span {a * b}) at hx
    rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at hx ⊢
    exact (mul_dvd_mul_iff_left ha).mp hx
  let ψ : (R ⧸ Ideal.span {a * b}) →ₗ[R] (R ⧸ Ideal.span {a}) :=
    Submodule.factor (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right a b))
  have hψ_surj : Function.Surjective ψ := Submodule.factor_surjective _
  have hexact : Function.Exact φ ψ := by
    intro y
    obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective _ y
    change ψ (Submodule.mkQ _ r) = 0 ↔ Submodule.mkQ _ r ∈ range φ
    rw [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Ideal.mem_span_singleton]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨Submodule.Quotient.mk c, rfl⟩
    · rintro ⟨z, hz⟩
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      have hsub : a * c - r ∈ Ideal.span ({a * b} : Set R) := (Submodule.Quotient.eq _).mp hz
      obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hsub
      exact ⟨c - b * k, by linear_combination -hk⟩
  let φF := φ.restrictScalars F
  let ψF := ψ.restrictScalars F
  have h1 := rank_quotient_add_rank_of_divisionRing (K := F) (range φF)
  have h2 : ((R ⧸ Ideal.span {a * b}) ⧸ range φF) ≃ₗ[F] (R ⧸ Ideal.span {a}) :=
    Function.Exact.linearEquivOfSurjective (f := φF) (g := ψF) hexact hψ_surj
  have h3 : range φF ≃ₗ[F] (R ⧸ Ideal.span {b}) := (LinearEquiv.ofInjective φF hφ_inj).symm
  rw [h2.rank_eq, h3.rank_eq] at h1
  exact h1.symm

private lemma rank_quotient_span_prod {F R ι : Type*} [Field F] [CommRing R] [IsDomain R]
    [Algebra F R] (a : ι → R) (ha : ∀ i, a i ≠ 0) (s : Finset ι) :
    Module.rank F (R ⧸ Ideal.span {∏ i ∈ s, a i}) =
      ∑ i ∈ s, Module.rank F (R ⧸ Ideal.span {a i}) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, Ideal.span_singleton_one]
    have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Submodule.Quotient.subsingleton_iff.mpr rfl
    exact rank_subsingleton' F _
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, rank_quotient_span_mul (a i) _ (ha i), ih]

private lemma associated_det_prod_smithNormalFormCoeffs {R M ι : Type*}
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M]
    [Fintype ι] (b : Module.Basis ι R M) {f : M →ₗ[R] M}
    (e : M ≃ₗ[R] range f) (he : ∀ x : M, (e x : M) = f x)
    (h : Module.finrank R (range f) = Module.finrank R M) :
    Associated f.det (∏ i, Submodule.smithNormalFormCoeffs b h i) := by
  classical
  let a := Submodule.smithNormalFormCoeffs b h
  let b' := Submodule.smithNormalFormTopBasis b h
  let e' : M ≃ₗ[R] range f :=
    b'.equiv (Submodule.smithNormalFormBotBasis b h) (Equiv.refl _)
  have hdiag : toMatrix b' b' ((range f).subtype ∘ₗ (e' : M →ₗ[R] range f)) =
      Matrix.diagonal a := by
    ext i j
    rw [toMatrix_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    have he' : e' (b' j) = Submodule.smithNormalFormBotBasis b h j := by
      simp [e']
    rw [he', Submodule.coe_subtype, Submodule.smithNormalFormBotBasis_def,
      map_smul, Finsupp.smul_apply, smul_eq_mul, b'.repr_self, Finsupp.single_apply]
    by_cases hij : j = i
    · subst hij
      simp [a]
    · simp [hij, Ne.symm hij]
  have hdet : LinearMap.det ((range f).subtype ∘ₗ (e' : M →ₗ[R] range f)) = ∏ i, a i := by
    rw [← det_toMatrix b', hdiag, Matrix.det_diagonal]
  rw [← hdet]
  convert _root_.LinearMap.associated_det_comp_equiv (range f).subtype e e' using 2
  ext x
  exact (he x).symm

/-- Universe-polymorphic cardinal $F$-dimension identity for $f \in \mathrm{End}_R(M)$ with
$\det(f) \neq 0$ over a PID $F$-algebra $R$: $\dim_F(M / \mathrm{im}(f)) =
\dim_F(R / (\det(f)))$ without finiteness hypotheses over $F$. -/
theorem lift_rank_quotient_range_eq_lift_rank_quotient_span_det
    (F : Type u) {R : Type v} {M : Type w}
    [Field F] [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Algebra F R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    [Module F M] [IsScalarTower F R M] {f : M →ₗ[R] M} (hf : f.det ≠ 0) :
    Cardinal.lift.{v} (Module.rank F (M ⧸ range f)) =
      Cardinal.lift.{w} (Module.rank F (R ⧸ Ideal.span {f.det})) := by
  classical
  let b := Module.Free.chooseBasis R M
  have hinj : Function.Injective f :=
    ker_eq_bot.mp (not_ne_iff.mp (mt det_eq_zero_iff_ker_ne_bot.mpr hf))
  let e : M ≃ₗ[R] range f := LinearEquiv.ofInjective f hinj
  have h : Module.finrank R (range f) = Module.finrank R M := e.finrank_eq.symm
  let n := Module.finrank R M
  let bFin : Module.Basis (Fin n) R M := b.reindex (Fintype.equivFinOfCardEq
    (Module.finrank_eq_card_chooseBasisIndex R M).symm)
  let a := Submodule.smithNormalFormCoeffs bFin h
  have hassoc : Associated f.det (∏ i, a i) :=
    associated_det_prod_smithNormalFormCoeffs bFin e (fun _ ↦ rfl) h
  have ha_ne : ∀ i, a i ≠ 0 := Submodule.smithNormalFormCoeffs_ne_zero bFin h
  have heq_span : Ideal.span ({f.det} : Set R) = Ideal.span ({∏ i, a i} : Set R) :=
    Ideal.span_singleton_eq_span_singleton.mpr hassoc
  have hequiv : (M ⧸ range f) ≃ₗ[F] (Π i : Fin n, R ⧸ Ideal.span ({a i} : Set R)) :=
    (Submodule.quotientEquivPiSpan (range f) bFin h).restrictScalars F
  have hpi : Module.rank F (Π i : Fin n, R ⧸ Ideal.span ({a i} : Set R)) =
      Module.rank F (R ⧸ Ideal.span {f.det}) := by
    rw [rank_pi_fin F n, heq_span, rank_quotient_span_prod a ha_ne Finset.univ]
  rw [← hpi]
  exact LinearEquiv.lift_rank_eq hequiv

/-- Same-universe cardinal $F$-dimension identity: for $f \in \mathrm{End}_R(M)$ with
$\det(f) \neq 0$ over a PID $F$-algebra $R$, $\dim_F(M / \mathrm{im}(f)) =
\dim_F(R / (\det(f)))$. -/
theorem rank_quotient_range_eq_rank_quotient_span_det
    (F : Type u) {R M : Type v}
    [Field F] [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Algebra F R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    [Module F M] [IsScalarTower F R M] {f : M →ₗ[R] M} (hf : f.det ≠ 0) :
    Module.rank F (M ⧸ range f) = Module.rank F (R ⧸ Ideal.span {f.det}) := by
  simpa using lift_rank_quotient_range_eq_lift_rank_quotient_span_det F hf

/-- Over a PID $F$-algebra $R$, for $f \in \mathrm{End}_R(M)$ with $\det(f) \neq 0$,
$M / \mathrm{im}(f)$ is finite-dimensional over $F$ if and only if $R / (\det(f))$ is. -/
theorem finiteDimensional_quotient_range_iff
    (F : Type u) {R : Type v} {M : Type w}
    [Field F] [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Algebra F R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    [Module F M] [IsScalarTower F R M] {f : M →ₗ[R] M} (hf : f.det ≠ 0) :
    FiniteDimensional F (M ⧸ range f) ↔
      FiniteDimensional F (R ⧸ Ideal.span {f.det}) := by
  simp only [← Module.rank_lt_aleph0_iff]
  have h1 : Module.rank F (M ⧸ range f) < Cardinal.aleph0 ↔
      Cardinal.lift.{v} (Module.rank F (M ⧸ range f)) < Cardinal.aleph0 :=
    Cardinal.lift_lt_aleph0.symm
  have h2 : Module.rank F (R ⧸ Ideal.span {f.det}) < Cardinal.aleph0 ↔
      Cardinal.lift.{w} (Module.rank F (R ⧸ Ideal.span {f.det})) < Cardinal.aleph0 :=
    Cardinal.lift_lt_aleph0.symm
  rw [h1, h2, lift_rank_quotient_range_eq_lift_rank_quotient_span_det F hf]

/-- Over a PID $F$-algebra $R$, for $f \in \mathrm{End}_R(M)$ with $\det(f) \neq 0$ and
$R / (\det(f))$ finite-dimensional over $F$, `Module.finrank F (M ⧸ range f)` equals
`Module.finrank F (R ⧸ Ideal.span {f.det})` (and in fact holds unconditionally since both vanish
when infinite-dimensional). -/
theorem finrank_quotient_range_eq_finrank_quotient_span_det
    (F : Type u) {R : Type v} {M : Type w}
    [Field F] [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Algebra F R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    [Module F M] [IsScalarTower F R M] {f : M →ₗ[R] M} (hf : f.det ≠ 0) :
    Module.finrank F (M ⧸ range f) =
      Module.finrank F (R ⧸ Ideal.span {f.det}) := by
  simpa [Module.finrank] using
    congrArg Cardinal.toNat (lift_rank_quotient_range_eq_lift_rank_quotient_span_det F hf)

section Polynomial

open Polynomial

/-- Over $F[X]$ for a field $F$, every $f \in \mathrm{End}_{F[X]}(M)$ on a finitely generated free
$F[X]$-module $M$ with $\det(f) \neq 0$ has $F$-finite-dimensional cokernel $M / \mathrm{im}(f)$. -/
theorem finiteDimensional_quotient_range_polynomial
    {F : Type u} {M : Type w} [Field F]
    [AddCommGroup M] [Module F[X] M] [Module.Free F[X] M] [Module.Finite F[X] M]
    [Module F M] [IsScalarTower F F[X] M] {f : M →ₗ[F[X]] M} (hf : f.det ≠ 0) :
    FiniteDimensional F (M ⧸ range f) := by
  rw [finiteDimensional_quotient_range_iff F hf]
  exact (AdjoinRoot.powerBasis hf).finite

/-- Over $F[X]$ for a field $F$, every $f \in \mathrm{End}_{F[X]}(M)$ on a finitely generated free
$F[X]$-module $M$ with $\det(f) \neq 0$ satisfies $\dim_F(M / \mathrm{im}(f)) = \deg(\det(f))$. -/
theorem finrank_quotient_range_eq_natDegree_det
    {F : Type u} {M : Type w} [Field F]
    [AddCommGroup M] [Module F[X] M] [Module.Free F[X] M] [Module.Finite F[X] M]
    [Module F M] [IsScalarTower F F[X] M] {f : M →ₗ[F[X]] M} (hf : f.det ≠ 0) :
    Module.finrank F (M ⧸ range f) = f.det.natDegree := by
  rw [finrank_quotient_range_eq_finrank_quotient_span_det F hf,
    finrank_quotient_span_eq_natDegree]

end Polynomial

end AlgebraDimension

end LinearMap

end LinearMapSection

/-! ### Functorial reduction, Chinese remainder decomposition, and prime detection on `ModN` -/

section ModNSection

open _root_.ModN (basis basis_apply_eq_mkQ basis_repr_mkQ mkQ natCard_eq)

namespace ModN

section Functorial

variable {G H K : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K]

/-- Functorial $(\mathbb{Z}/n\mathbb{Z})$-linear map $G / n G \to H / n H$ induced by
$f : G \to_+ H$. -/
def map (n : ℕ) (f : G →+ H) : _root_.ModN G n →ₗ[ZMod n] _root_.ModN H n :=
  (Submodule.mapQ (_root_.LinearMap.range (_root_.LinearMap.lsmul ℤ G n))
    (_root_.LinearMap.range (_root_.LinearMap.lsmul ℤ H n)) f.toIntLinearMap
    (by rintro _ ⟨g, rfl⟩; exact ⟨f g, by simp⟩)).toAddMonoidHom.toZModLinearMap n

/-- Definitional characterization of `PaperLib.ModN.map` via `Submodule.mapQ` and
`toZModLinearMap`. -/
theorem map_def (n : ℕ) (f : G →+ H) :
    map n f =
      (Submodule.mapQ (_root_.LinearMap.range (_root_.LinearMap.lsmul ℤ G n))
        (_root_.LinearMap.range (_root_.LinearMap.lsmul ℤ H n)) f.toIntLinearMap
        (by rintro _ ⟨g, rfl⟩; exact ⟨f g, by simp⟩)).toAddMonoidHom.toZModLinearMap n := by
  rfl

/-- Evaluating `PaperLib.ModN.map n f` on `ModN.mkQ n g` gives `ModN.mkQ n (f g)`. -/
@[simp, grind =]
theorem map_mkQ (n : ℕ) (f : G →+ H) (g : G) :
    map n f (mkQ n g) = mkQ n (f g) := by
  rfl

/-- Evaluating `PaperLib.ModN.map n f` on `Submodule.Quotient.mk g` gives
`Submodule.Quotient.mk (f g)`. -/
@[simp, grind =]
theorem map_mk (n : ℕ) (f : G →+ H) (g : G) :
    map n f (Submodule.Quotient.mk g) = Submodule.Quotient.mk (f g) := by
  rfl

/-- Functoriality of `PaperLib.ModN.map` on the identity homomorphism `AddMonoidHom.id G`. -/
@[simp, grind =]
theorem map_id (n : ℕ) :
    map n (AddMonoidHom.id G) = _root_.LinearMap.id := by
  refine _root_.LinearMap.ext fun x ↦ ?_
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- Functoriality of `PaperLib.ModN.map` under composition of additive homomorphisms. -/
@[simp, grind =]
theorem map_comp (n : ℕ) (g : H →+ K) (f : G →+ H) :
    map n (g.comp f) = map n g ∘ₗ map n f := by
  refine _root_.LinearMap.ext fun x ↦ ?_
  obtain ⟨x₀, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- Functorial $(\mathbb{Z}/n\mathbb{Z})$-linear equivalence
$G / n G \simeq_{\mathbb{Z}/n\mathbb{Z}} H / n H$ induced by $e : G \simeq_+ H$. -/
def congr (n : ℕ) (e : G ≃+ H) : _root_.ModN G n ≃ₗ[ZMod n] _root_.ModN H n :=
  LinearEquiv.ofLinearMap (map n e.toAddMonoidHom) (map n e.symm.toAddMonoidHom)
    (by
      have hc : e.toAddMonoidHom.comp e.symm.toAddMonoidHom = AddMonoidHom.id H := by ext; simp
      rw [← map_comp, hc, map_id])
    (by
      have hc : e.symm.toAddMonoidHom.comp e.toAddMonoidHom = AddMonoidHom.id G := by ext; simp
      rw [← map_comp, hc, map_id])

/-- Definitional characterization of `PaperLib.ModN.congr` via `LinearEquiv.ofLinearMap` on
`PaperLib.ModN.map`. -/
theorem congr_def (n : ℕ) (e : G ≃+ H) :
    congr n e =
      LinearEquiv.ofLinearMap (map n e.toAddMonoidHom) (map n e.symm.toAddMonoidHom)
        (by
          have hc : e.toAddMonoidHom.comp e.symm.toAddMonoidHom = AddMonoidHom.id H := by ext; simp
          rw [← map_comp, hc, map_id])
        (by
          have hc : e.symm.toAddMonoidHom.comp e.toAddMonoidHom = AddMonoidHom.id G := by ext; simp
          rw [← map_comp, hc, map_id]) := by
  rfl

/-- Application of `PaperLib.ModN.congr n e` agrees with `PaperLib.ModN.map n e.toAddMonoidHom`. -/
@[simp, grind =]
theorem congr_apply (n : ℕ) (e : G ≃+ H) (x : _root_.ModN G n) :
    congr n e x = map n e.toAddMonoidHom x := by
  rfl

/-- Application of `(PaperLib.ModN.congr n e).symm` agrees with
`PaperLib.ModN.map n e.symm.toAddMonoidHom`. -/
@[simp, grind =]
theorem congr_symm_apply (n : ℕ) (e : G ≃+ H) (y : _root_.ModN H n) :
    (congr n e).symm y = map n e.symm.toAddMonoidHom y := by
  rfl

/-- `PaperLib.ModN.congr` sends `AddEquiv.refl G` to `LinearEquiv.refl (ZMod n) (ModN G n)`. -/
@[simp, grind =]
theorem congr_refl (n : ℕ) :
    congr n (AddEquiv.refl G) = LinearEquiv.refl (ZMod n) (_root_.ModN G n) := by
  refine LinearEquiv.ext fun x ↦ ?_
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- `PaperLib.ModN.congr` respects composition `e₁.trans e₂` of additive equivalences. -/
@[simp, grind =]
theorem congr_trans (n : ℕ) (e₁ : G ≃+ H) (e₂ : H ≃+ K) :
    congr n (e₁.trans e₂) = (congr n e₁).trans (congr n e₂) := by
  refine LinearEquiv.ext fun x ↦ ?_
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- Inclusion $m G \subseteq d G$ whenever $d \mid m$ in $\mathbb{N}$. -/
theorem range_lsmul_le_of_dvd {d m : ℕ} (h : d ∣ m) :
    _root_.LinearMap.range (_root_.LinearMap.lsmul ℤ G m) ≤
      _root_.LinearMap.range (_root_.LinearMap.lsmul ℤ G d) := by
  obtain ⟨k, rfl⟩ := h
  rintro _ ⟨g, rfl⟩
  exact ⟨k • g, by simp [mul_comm d k, mul_smul]⟩

/-- Canonical reduction homomorphism $G / m G \to_+ G / d G$ for $d \mid m$. -/
def factor {d m : ℕ} (h : d ∣ m) : _root_.ModN G m →+ _root_.ModN G d :=
  (Submodule.factor (range_lsmul_le_of_dvd (G := G) h)).toAddMonoidHom

/-- Definitional characterization of `PaperLib.ModN.factor` as `Submodule.factor`. -/
theorem factor_def {d m : ℕ} (h : d ∣ m) :
    factor (G := G) h =
      (Submodule.factor (range_lsmul_le_of_dvd (G := G) h)).toAddMonoidHom := by
  rfl

/-- Evaluating `PaperLib.ModN.factor h` on `ModN.mkQ m g` gives `ModN.mkQ d g`. -/
@[simp, grind =]
theorem factor_mkQ {d m : ℕ} (h : d ∣ m) (g : G) :
    factor h (mkQ m g) = mkQ d g := by
  rfl

/-- Evaluating `PaperLib.ModN.factor h` on `Submodule.Quotient.mk g` gives
`Submodule.Quotient.mk g`. -/
@[simp, grind =]
theorem factor_mk {d m : ℕ} (h : d ∣ m) (g : G) :
    factor h (Submodule.Quotient.mk g : _root_.ModN G m) = Submodule.Quotient.mk g := by
  rfl

/-- The modulus reduction homomorphism `PaperLib.ModN.factor h` ($G / m G \to G / d G$) is
surjective. -/
theorem factor_surjective {d m : ℕ} (h : d ∣ m) :
    Function.Surjective (factor (G := G) h) :=
  Submodule.factor_surjective (range_lsmul_le_of_dvd (G := G) h)

/-- Reflexivity of `PaperLib.ModN.factor` at `dvd_refl m`. -/
@[simp, grind =]
theorem factor_refl (m : ℕ) :
    factor (G := G) (dvd_refl m) = AddMonoidHom.id (_root_.ModN G m) := by
  refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- Transitivity of `PaperLib.ModN.factor` along divisibility `k ∣ d` and `d ∣ m`. -/
@[simp, grind =]
theorem factor_trans {k d m : ℕ} (h₁ : k ∣ d) (h₂ : d ∣ m) :
    (factor (G := G) h₁).comp (factor (G := G) h₂) = factor (dvd_trans h₁ h₂) := by
  refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

end Functorial

section ChineseRemainder

variable {G : Type*} [AddCommGroup G]

private lemma lsmul_ker_mkQ_mul {k : ℕ} (a b : ℕ) (c : ℤ) (hab : a * b = k) :
    _root_.LinearMap.range (_root_.LinearMap.lsmul ℤ G a) ≤
      _root_.LinearMap.ker ((mkQ k).toIntLinearMap ∘ₗ
        _root_.LinearMap.lsmul ℤ G ((b : ℤ) * c)) := by
  subst hab
  rintro _ ⟨g, rfl⟩
  rw [_root_.LinearMap.mem_ker, _root_.LinearMap.comp_apply,
    _root_.LinearMap.lsmul_apply, _root_.LinearMap.lsmul_apply]
  change mkQ (a * b) (((b : ℤ) * c) • ((a : ℤ) • g)) = 0
  refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨c • g, ?_⟩
  simp only [_root_.LinearMap.lsmul_apply, smul_smul, Nat.cast_mul]
  congr 1; ring

private def crtInvHom (m n : ℕ) :
    _root_.ModN G m × _root_.ModN G n →+ _root_.ModN G (m * n) :=
  let invL := (Submodule.liftQ _ _ (lsmul_ker_mkQ_mul m n (Nat.gcdB m n) rfl)).toAddMonoidHom
  let invR :=
    (Submodule.liftQ _ _ (lsmul_ker_mkQ_mul n m (Nat.gcdA m n) (mul_comm n m))).toAddMonoidHom
  invL.coprod invR

private lemma mkQ_bezout_left {m : ℕ} {a b u : ℤ} (ha : a = 1 - u * m) (hb : b = u * m)
    (x y : G) :
    mkQ m (a • x + b • y) = mkQ m x := by
  change (Submodule.Quotient.mk (a • x + b • y) : _root_.ModN G m) = Submodule.Quotient.mk x
  rw [Submodule.Quotient.eq]
  refine ⟨u • (y - x), ?_⟩
  simp only [_root_.LinearMap.lsmul_apply, ha, hb]
  module

private lemma coprime_bezout {m n : ℕ} (h : Nat.Coprime m n) :
    (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n = 1 := by
  have hgcd := Nat.gcd_eq_gcd_ab m n
  rw [h.gcd_eq_one, Nat.cast_one] at hgcd
  exact hgcd.symm

/-- Chinese remainder isomorphism $G / (m n) G \simeq_+ (G / m G) \times (G / n G)$ for any
additive abelian group $G$ and coprime $m, n \in \mathbb{N}$ (including $(0, 1)$ and $(1, 0)$). -/
def chineseRemainderEquiv {m n : ℕ} (h : Nat.Coprime m n) :
    _root_.ModN G (m * n) ≃+ _root_.ModN G m × _root_.ModN G n where
  toFun := AddMonoidHom.prod (factor (Nat.dvd_mul_right m n)) (factor (Nat.dvd_mul_left n m))
  invFun := crtInvHom m n
  left_inv q := by
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change mkQ (m * n) (((n : ℤ) * Nat.gcdB m n) • g + ((m : ℤ) * Nat.gcdA m n) • g) =
      mkQ (m * n) g
    congr 1
    rw [← add_smul, add_comm, coprime_bezout h, one_smul]
  right_inv := by
    rintro ⟨p₁, p₂⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ p₁
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ p₂
    have hb := coprime_bezout h
    refine Prod.ext ?_ ?_
    · change mkQ m (((n : ℤ) * Nat.gcdB m n) • x + ((m : ℤ) * Nat.gcdA m n) • y) = mkQ m x
      exact mkQ_bezout_left (u := Nat.gcdA m n) (by linear_combination hb) (mul_comm _ _) x y
    · change mkQ n (((n : ℤ) * Nat.gcdB m n) • x + ((m : ℤ) * Nat.gcdA m n) • y) = mkQ n y
      rw [add_comm]
      exact mkQ_bezout_left (u := Nat.gcdB m n) (by linear_combination hb) (mul_comm _ _) y x
  map_add' := map_add _

/-- Evaluating `PaperLib.ModN.chineseRemainderEquiv h` on `ModN.mkQ (m * n) g` gives
`(ModN.mkQ m g, ModN.mkQ n g)`. -/
@[simp, grind =]
theorem chineseRemainderEquiv_mkQ {m n : ℕ} (h : Nat.Coprime m n) (g : G) :
    chineseRemainderEquiv h (mkQ (m * n) g) = (mkQ m g, mkQ n g) := by
  rfl

/-- Evaluating `PaperLib.ModN.chineseRemainderEquiv h` on `Submodule.Quotient.mk g` gives
`(Submodule.Quotient.mk g, Submodule.Quotient.mk g)`. -/
@[simp, grind =]
theorem chineseRemainderEquiv_mk {m n : ℕ} (h : Nat.Coprime m n) (g : G) :
    chineseRemainderEquiv h (Submodule.Quotient.mk g) =
      (Submodule.Quotient.mk g, Submodule.Quotient.mk g) := by
  rfl

/-- Explicit `Nat.gcdA` / `Nat.gcdB` formula for `(PaperLib.ModN.chineseRemainderEquiv h).symm`
on `(ModN.mkQ m x, ModN.mkQ n y)`. -/
@[simp, grind =]
theorem chineseRemainderEquiv_symm_mkQ {m n : ℕ} (h : Nat.Coprime m n) (x y : G) :
    (chineseRemainderEquiv (G := G) h).symm (mkQ m x, mkQ n y) =
      mkQ (m * n) (((n : ℤ) * Nat.gcdB m n) • x + ((m : ℤ) * Nat.gcdA m n) • y) := by
  rfl

/-- Explicit Bézout formula for `(PaperLib.ModN.chineseRemainderEquiv h).symm` given
$u m + v n = 1$. -/
theorem chineseRemainderEquiv_symm_mkQ_of_bezout {m n : ℕ} (h : Nat.Coprime m n)
    {u v : ℤ} (huv : u * m + v * n = 1) (x y : G) :
    (chineseRemainderEquiv (G := G) h).symm (mkQ m x, mkQ n y) =
      mkQ (m * n) ((v * n) • x + (u * m) • y) := by
  apply (chineseRemainderEquiv (G := G) h).injective
  rw [AddEquiv.apply_symm_apply, chineseRemainderEquiv_mkQ]
  refine Prod.ext (mkQ_bezout_left (by linear_combination huv) rfl x y).symm ?_
  change mkQ n y = mkQ n ((v * n) • x + (u * m) • y)
  rw [add_comm]
  exact (mkQ_bezout_left (by linear_combination huv) rfl y x).symm

end ChineseRemainder

section MatrixAndDet

variable {G H ι κ : Type*} [AddCommGroup G] [AddCommGroup H] {n : ℕ} [NeZero n]

/-- When $G$ is a free $\mathbb{Z}$-module and $n \neq 0$, $G / n G$ is free over
$\mathbb{Z}/n\mathbb{Z}$ (scoped in `namespace PaperLib.ModN` to avoid a global orphan
instance). -/
scoped instance instModuleFree [Module.Free ℤ G] : Module.Free (ZMod n) (_root_.ModN G n) :=
  Module.Free.of_basis (basis (n := n) (Module.Free.chooseBasis ℤ G))

/-- Matrix reduction compatibility: the matrix of `PaperLib.ModN.map n f.toAddMonoidHom` relative to
`ModN.basis bG` and `ModN.basis bH` equals the entrywise reduction modulo $n$ of $[f]_{b_G, b_H}$.
-/
@[simp, grind =]
theorem toMatrix_map [Fintype ι] [DecidableEq ι] [Finite κ]
    (bG : Module.Basis ι ℤ G) (bH : Module.Basis κ ℤ H) (f : G →ₗ[ℤ] H) :
    _root_.LinearMap.toMatrix (basis (n := n) bG) (basis (n := n) bH) (map n f.toAddMonoidHom) =
      (_root_.LinearMap.toMatrix bG bH f).map (Int.castRingHom (ZMod n)) := by
  ext j i
  rw [_root_.LinearMap.toMatrix_apply, Matrix.map_apply, _root_.LinearMap.toMatrix_apply,
    basis_apply_eq_mkQ, map_mkQ, basis_repr_mkQ, Int.coe_castRingHom]
  rfl

/-- For $f \in \mathrm{End}_{\mathbb{Z}}(G)$ on a finitely generated free $\mathbb{Z}$-module $G$
and $n \ge 1$, $\det(f_n) = (\det(f) \bmod n)$ in $\mathbb{Z}/n\mathbb{Z}$. -/
@[simp, grind =]
theorem det_map [Module.Free ℤ G] [Module.Finite ℤ G] (f : G →ₗ[ℤ] G) :
    (map n f.toAddMonoidHom).det = (f.det : ZMod n) := by
  classical
  let b := Module.Free.chooseBasis ℤ G
  rw [← _root_.LinearMap.det_toMatrix (basis (n := n) b), toMatrix_map b b f,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det, _root_.LinearMap.det_toMatrix,
    Int.coe_castRingHom]

/-- For $f \in \mathrm{End}_{\mathbb{Z}}(G)$ on a finitely generated free $\mathbb{Z}$-module $G$
and $n \ge 1$, $f_n : G / n G \to G / n G$ is bijective if and only if $(\det(f) \bmod n)$ is a
unit in $\mathbb{Z}/n\mathbb{Z}$. -/
theorem bijective_map_iff_isUnit_det [Module.Free ℤ G] [Module.Finite ℤ G] (f : G →ₗ[ℤ] G) :
    Function.Bijective (map n f.toAddMonoidHom) ↔ IsUnit (f.det : ZMod n) := by
  rw [← det_map (n := n), ← _root_.LinearMap.isUnit_iff_isUnit_det (map n f.toAddMonoidHom),
    Module.End.isUnit_iff]

/-- Arithmetic coprimality form of `PaperLib.ModN.bijective_map_iff_isUnit_det`: for $n \ge 1$,
$f_n : G / n G \to G / n G$ is bijective if and only if $\gcd(|\det(f)|, n) = 1$. -/
theorem bijective_map_iff_coprime_natAbs_det [Module.Free ℤ G] [Module.Finite ℤ G]
    (f : G →ₗ[ℤ] G) :
    Function.Bijective (map n f.toAddMonoidHom) ↔ Nat.Coprime f.det.natAbs n := by
  rw [bijective_map_iff_isUnit_det, ← ZMod.isUnit_iff_coprime]
  rcases Int.natAbs_eq f.det with h | h
  · conv_lhs => rw [h]
    rw [Int.cast_natCast]
  · conv_lhs => rw [h]
    rw [Int.cast_neg, IsUnit.neg_iff, Int.cast_natCast]

end MatrixAndDet

end ModN

end ModNSection

namespace FreeModule

open TauCeti (IsPrimitive isPrimitive_def exists_eq_zsmul_isPrimitive)

section Primitivity

variable {G : Type*} [AddCommGroup G] [Module.Free ℤ G]

/-- Local-to-global prime characterization of `TauCeti.IsPrimitive` in a free $\mathbb{Z}$-module
$G$ of arbitrary (possibly infinite) rank: $v \in G$ is primitive if and only if `ModN.mkQ p v ≠ 0`
in $G / p G$ for every prime $p$. -/
theorem isPrimitive_iff_forall_prime_mkQ_ne_zero (v : G) :
    IsPrimitive v ↔ ∀ p : ℕ, Nat.Prime p → _root_.ModN.mkQ p v ≠ 0 := by
  constructor
  · intro hv p hp hzero
    obtain ⟨w, hw⟩ : v ∈ _root_.LinearMap.range (_root_.LinearMap.lsmul ℤ G p) :=
      (Submodule.Quotient.mk_eq_zero _).mp hzero
    have hp1 : p = 1 := hv.eq_one_of_eq_nsmul (by simpa using hw.symm)
    exact hp.ne_one hp1
  · intro hall
    have hv0 : v ≠ 0 := by
      intro rfl
      exact hall 2 Nat.prime_two (map_zero _)
    obtain ⟨d, w, hd_pos, hw_prim, hvw⟩ := exists_eq_zsmul_isPrimitive hv0
    lift d to ℕ using hd_pos.le
    by_cases hd1 : d = 1
    · subst hd1
      rw [hvw, Nat.cast_one, one_smul]
      exact hw_prim
    · set p := d.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hd1
      obtain ⟨k, hk⟩ : p ∣ d := Nat.minFac_dvd d
      refine absurd ?_ (hall p hp)
      refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨k • w, ?_⟩
      rw [_root_.LinearMap.lsmul_apply, natCast_zsmul, hvw, hk, natCast_zsmul, mul_smul]

end Primitivity

section Witnesses

/-- Concrete positive witness on $\mathbb{Z} \times \mathbb{Z}$: $(2, 3)$ is a primitive vector. -/
theorem isPrimitive_two_three_intProd : IsPrimitive ((2, 3) : ℤ × ℤ) := by
  refine isPrimitive_def.mpr ⟨_root_.LinearMap.snd ℤ ℤ ℤ - _root_.LinearMap.fst ℤ ℤ ℤ, ?_⟩
  norm_num

/-- Concrete negative witness on $\mathbb{Z} \times \mathbb{Z}$: $(2, 4)$ is not primitive. -/
theorem not_isPrimitive_two_four_intProd : ¬ IsPrimitive ((2, 4) : ℤ × ℤ) := by
  rw [isPrimitive_iff_forall_prime_mkQ_ne_zero]
  push Not
  refine ⟨2, Nat.prime_two, ?_⟩
  refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨(1, 2), ?_⟩
  ext <;> simp

end Witnesses

end FreeModule

end PaperLib
