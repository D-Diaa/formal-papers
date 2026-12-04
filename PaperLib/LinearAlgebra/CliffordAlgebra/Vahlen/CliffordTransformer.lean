module

public import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
public import TauCeti.LinearAlgebra.CliffordAlgebra.Vectors

import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.ReverseNorm

/-!
# Clifford–Vahlen Transformers, Vector Similitudes, and Maks's Rank-Four Obstruction

This module develops the algebraic theory of Clifford–Vahlen transformers inside the Clifford
algebra `CliffordAlgebra Q` of an arbitrary quadratic form `Q : QuadraticForm R M` over a
commutative ring `R`:

1. **Clifford–Vahlen transformers (`PaperLib.CliffordAlgebra.IsVahlenTransformer`)**: elements
   `x : CliffordAlgebra Q` whose two-sided reverse products `x * reverse x` and `reverse x * x`
   coincide with a common scalar `algebraMap R (CliffordAlgebra Q) r` and whose vector sandwich
   operations `v ↦ x * ι Q v * reverse x` and `v ↦ reverse x * ι Q v * x` both preserve the vector
   submodule `LinearMap.range (ι Q)`. Characteristic-free closure under `0`, `1`, scalars,
   generators `ι Q u` (including isotropic vectors), multiplication, powers, scalar multiples,
   negation, `reverse`, `involute`, `star`, and vector lists yields the submonoid
   `PaperLib.CliffordAlgebra.vahlenTransformerSubmonoid Q`, containing `lipschitzGroup Q` whenever
   `2` is invertible in `R`.
2. **Vector sandwich endomorphisms (`PaperLib.CliffordAlgebra.vahlenSandwich`)**: when `2` is
   invertible in `R`, extracting the vector part via `CliffordAlgebra.ιInv` yields a linear
   endomorphism `vahlenSandwich Q x : M →ₗ[R] M` that scales `Q` by `r ^ 2` for every transformer
   `x` of scalar reverse norm `r`.
3. **Rank-one sufficiency**: over an integral domain `R` with `2` invertible, for the scaled
   squaring form `c • QuadraticMap.sq` on `R`, every Clifford element with scalar `x * reverse x`
   is either a scalar or a vector, hence automatically a Clifford–Vahlen transformer.
4. **Maks's rank-four obstruction (`PaperLib.CliffordAlgebra.maksElement`)**: in the rank-four
   Euclidean Clifford algebra over `R`, the inhomogeneous element `e₀ + e₁ * e₂` satisfies
   `x * reverse x = reverse x * x = 2` (so it is a unit when `2` is invertible), yet sandwiches
   `e₃` to `-(2 : R) • (e₀ * e₁ * e₂ * e₃)`, which lies outside `LinearMap.range (ι Q)` whenever
   `R` is nontrivial and `2` is invertible.

## Main declarations

- `PaperLib.CliffordAlgebra.IsVahlenTransformer`: predicate cutting out Clifford–Vahlen
  transformers.
- `PaperLib.CliffordAlgebra.vahlenTransformerSubmonoid`: multiplicative submonoid of
  Clifford–Vahlen transformers inside `CliffordAlgebra Q`.
- `PaperLib.CliffordAlgebra.prod_map_ι_mul_reverse_prod_map_ι`: characteristic-free right reverse
  norm of a product of generating vectors.
- `PaperLib.CliffordAlgebra.IsVahlenTransformer.of_mem_lipschitzGroup`: every unit in
  `lipschitzGroup Q` is a Clifford–Vahlen transformer when `2` is invertible.
- `PaperLib.CliffordAlgebra.vahlenSandwich`: linear endomorphism
  `v ↦ ιInv Q (x * ι Q v * reverse x)` on `M`.
- `PaperLib.CliffordAlgebra.quadraticForm_vahlenSandwich`: quadratic similitude identity
  `Q (vahlenSandwich Q x v) = r ^ 2 * Q v`.
- `PaperLib.CliffordAlgebra.mul_reverse_mem_range_algebraMap_iff_rank_one`: rank-one
  scalar-or-vector dichotomy for elements with scalar reverse norm over an integral domain.
- `PaperLib.CliffordAlgebra.isVahlenTransformer_iff_exists_mul_reverse_eq_algebraMap_rank_one`:
  rank-one equivalence between `IsVahlenTransformer` and scalar reverse norm.
- `PaperLib.CliffordAlgebra.euclideanQuadForm4`, `PaperLib.CliffordAlgebra.maksElement`,
  `PaperLib.CliffordAlgebra.maksElementUnit`, `PaperLib.CliffordAlgebra.ringInverse_maksElement`:
  the rank-four sum-of-squares form, Maks's inhomogeneous element `e₀ + e₁ * e₂`, and its explicit
  inverse `⅟(2 : R) • reverse (maksElement R)`.
- `PaperLib.CliffordAlgebra.not_isVahlenTransformer_maksElement`,
  `PaperLib.CliffordAlgebra.maksElementUnit_notMem_lipschitzGroup`: Maks's element belongs to
  neither `IsVahlenTransformer` nor `lipschitzGroup` when `R` is nontrivial and `2` is invertible.

## References

- Lars V. Ahlfors, *Möbius Transformations in Several Dimensions*, Ordway Professorship Lectures
  in Mathematics, University of Minnesota, Minneapolis, MN, 1981.
- Jürgen Elstrodt, Fritz Grunewald, and Jens Mennicke, *Vahlen's group of Clifford matrices and
  spin-groups*, Mathematische Zeitschrift **196** (1987), 369–390,
  <https://doi.org/10.1007/bf01200359>.
- John E. Gilbert and Margaret A. M. Murray, *Clifford Algebras and Dirac Operators in Harmonic
  Analysis*, Cambridge Studies in Advanced Mathematics **26**, Cambridge University Press,
  Cambridge, 1991, <https://doi.org/10.1017/cbo9780511611582>.
- Pertti Lounesto, *Clifford Algebras and Spinors*, 2nd ed., London Mathematical Society Lecture
  Note Series **286**, Cambridge University Press, Cambridge, 2001,
  <https://doi.org/10.1017/cbo9780511526022>.
- Peter L. Waterman, *Möbius Transformations in Several Dimensions*, Advances in Mathematics
  **101** (1993), 87–113, <https://doi.org/10.1006/aima.1993.1043>.
-/

public section

namespace PaperLib.CliffordAlgebra

open _root_.CliffordAlgebra

/-! ### Clifford–Vahlen transformers and their characteristic-free closure -/

section VahlenTransformer

variable {R : Type*} {M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- An element `x` of `CliffordAlgebra Q` is a Clifford–Vahlen transformer if its two-sided
reverse norms `x * reverse x` and `reverse x * x` equal a common scalar in the image of
`algebraMap R (CliffordAlgebra Q)` and both two-sided sandwich operations preserve the vector
submodule `LinearMap.range (ι Q)`. -/
def IsVahlenTransformer (Q : QuadraticForm R M) (x : CliffordAlgebra Q) : Prop :=
  (∃ r : R, x * reverse x = algebraMap R (CliffordAlgebra Q) r ∧
    reverse x * x = algebraMap R (CliffordAlgebra Q) r) ∧
    (∀ v : M, x * ι Q v * reverse x ∈ LinearMap.range (ι Q) ∧
      reverse x * ι Q v * x ∈ LinearMap.range (ι Q))

/-- Explicit equation for `PaperLib.CliffordAlgebra.IsVahlenTransformer`. -/
theorem isVahlenTransformer_def (Q : QuadraticForm R M) (x : CliffordAlgebra Q) :
    IsVahlenTransformer Q x =
      ((∃ r : R, x * reverse x = algebraMap R (CliffordAlgebra Q) r ∧
        reverse x * x = algebraMap R (CliffordAlgebra Q) r) ∧
        (∀ v : M, x * ι Q v * reverse x ∈ LinearMap.range (ι Q) ∧
          reverse x * ι Q v * x ∈ LinearMap.range (ι Q))) := by
  rw [IsVahlenTransformer]

/-- Logical equivalence characterizing `PaperLib.CliffordAlgebra.IsVahlenTransformer`. -/
@[grind =]
theorem isVahlenTransformer_iff {Q : QuadraticForm R M} {x : CliffordAlgebra Q} :
    IsVahlenTransformer Q x ↔
      (∃ r : R, x * reverse x = algebraMap R (CliffordAlgebra Q) r ∧
        reverse x * x = algebraMap R (CliffordAlgebra Q) r) ∧
        (∀ v : M, x * ι Q v * reverse x ∈ LinearMap.range (ι Q) ∧
          reverse x * ι Q v * x ∈ LinearMap.range (ι Q)) :=
  Iff.rfl

/-- Zero is a Clifford–Vahlen transformer for every quadratic form. -/
@[simp]
theorem isVahlenTransformer_zero {Q : QuadraticForm R M} :
    IsVahlenTransformer Q 0 :=
  ⟨⟨0, by simp, by simp⟩, fun v ↦ ⟨by simp, by simp⟩⟩

/-- One is a Clifford–Vahlen transformer for every quadratic form. -/
@[simp]
theorem isVahlenTransformer_one {Q : QuadraticForm R M} :
    IsVahlenTransformer Q 1 :=
  ⟨⟨1, by simp, by simp⟩, fun v ↦ by simp⟩

/-- Every scalar `algebraMap R (CliffordAlgebra Q) a` is a Clifford–Vahlen transformer with
reverse norm `a ^ 2`. -/
theorem isVahlenTransformer_algebraMap {Q : QuadraticForm R M} (a : R) :
    IsVahlenTransformer Q (algebraMap R (CliffordAlgebra Q) a) := by
  have hsand (v : M) :
      ι Q (a ^ 2 • v) =
        algebraMap R (CliffordAlgebra Q) a * ι Q v *
          reverse (algebraMap R (CliffordAlgebra Q) a) := by
    rw [reverse.commutes, mul_assoc, ← Algebra.commutes a (ι Q v), ← mul_assoc, ← map_mul, ← sq,
      ← Algebra.smul_def, map_smul]
  refine ⟨⟨a ^ 2, ?_, ?_⟩, fun v ↦ ⟨⟨a ^ 2 • v, hsand v⟩, ⟨a ^ 2 • v, ?_⟩⟩⟩
  · rw [reverse.commutes, ← map_mul, sq]
  · rw [reverse.commutes, ← map_mul, sq]
  · simpa only [reverse.commutes] using hsand v

/-- Every vector generator `ι Q u` (including isotropic vectors with `Q u = 0`) is a
Clifford–Vahlen transformer in arbitrary characteristic. -/
theorem isVahlenTransformer_ι {Q : QuadraticForm R M} (u : M) :
    IsVahlenTransformer Q (ι Q u) := by
  refine ⟨⟨Q u, by rw [reverse_ι, ι_sq_scalar], by rw [reverse_ι, ι_sq_scalar]⟩, fun v ↦ ?_⟩
  rw [reverse_ι, ι_mul_ι_mul_ι]
  exact ⟨LinearMap.mem_range_self _ _, LinearMap.mem_range_self _ _⟩

/-- Clifford–Vahlen transformers are closed under multiplication. -/
theorem IsVahlenTransformer.mul {Q : QuadraticForm R M} {x y : CliffordAlgebra Q}
    (hx : IsVahlenTransformer Q x) (hy : IsVahlenTransformer Q y) :
    IsVahlenTransformer Q (x * y) := by
  rcases hx with ⟨⟨rx, hx1, hx2⟩, hxv⟩
  rcases hy with ⟨⟨ry, hy1, hy2⟩, hyv⟩
  refine ⟨⟨rx * ry, ?_, ?_⟩, fun v ↦ ⟨?_, ?_⟩⟩
  · calc (x * y) * reverse (x * y)
        = x * (y * reverse y) * reverse x := by simp only [reverse.map_mul, mul_assoc]
      _ = algebraMap R _ ry * (x * reverse x) := by
          rw [hy1, ← Algebra.commutes ry x, mul_assoc]
      _ = algebraMap R _ (rx * ry) := by rw [hx1, ← map_mul, mul_comm]
  · calc reverse (x * y) * (x * y)
        = reverse y * (reverse x * x) * y := by simp only [reverse.map_mul, mul_assoc]
      _ = algebraMap R _ rx * (reverse y * y) := by
          rw [hx2, ← Algebra.commutes rx (reverse y), mul_assoc]
      _ = algebraMap R _ (rx * ry) := by rw [hy2, ← map_mul]
  · obtain ⟨w, hw⟩ := (hyv v).1
    have hmul : (x * y) * ι Q v * reverse (x * y) = x * (y * ι Q v * reverse y) * reverse x := by
      simp only [reverse.map_mul, mul_assoc]
    rw [hmul, ← hw]
    exact (hxv w).1
  · obtain ⟨w, hw⟩ := (hxv v).2
    have hmul : reverse (x * y) * ι Q v * (x * y) = reverse y * (reverse x * ι Q v * x) * y := by
      simp only [reverse.map_mul, mul_assoc]
    rw [hmul, ← hw]
    exact (hyv w).2

/-- Clifford–Vahlen transformers are closed under natural-number powers. -/
theorem IsVahlenTransformer.pow {Q : QuadraticForm R M} {x : CliffordAlgebra Q}
    (hx : IsVahlenTransformer Q x) (n : ℕ) :
    IsVahlenTransformer Q (x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using isVahlenTransformer_one
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hx

/-- Clifford–Vahlen transformers are closed under `R`-scalar multiplication. -/
theorem IsVahlenTransformer.smul {Q : QuadraticForm R M} {x : CliffordAlgebra Q}
    (c : R) (hx : IsVahlenTransformer Q x) :
    IsVahlenTransformer Q (c • x) := by
  rw [Algebra.smul_def]
  exact (isVahlenTransformer_algebraMap c).mul hx

/-- Clifford–Vahlen transformers are closed under negation. -/
theorem IsVahlenTransformer.neg {Q : QuadraticForm R M} {x : CliffordAlgebra Q}
    (hx : IsVahlenTransformer Q x) :
    IsVahlenTransformer Q (-x) := by
  rw [← neg_one_smul R x]
  exact hx.smul (-1)

/-- Clifford reversal preserves Clifford–Vahlen transformers. -/
theorem IsVahlenTransformer.reverse {Q : QuadraticForm R M} {x : CliffordAlgebra Q}
    (hx : IsVahlenTransformer Q x) :
    IsVahlenTransformer Q (CliffordAlgebra.reverse x) := by
  rcases hx with ⟨⟨r, hx1, hx2⟩, hxv⟩
  refine ⟨⟨r, ?_, ?_⟩, fun v ↦ ?_⟩
  · simpa only [reverse_reverse] using hx2
  · simpa only [reverse_reverse] using hx1
  · simpa only [reverse_reverse] using (hxv v).symm

/-- Reversing an element preserves the Clifford–Vahlen transformer predicate in both directions. -/
@[simp, grind =]
theorem isVahlenTransformer_reverse_iff {Q : QuadraticForm R M} {x : CliffordAlgebra Q} :
    IsVahlenTransformer Q (CliffordAlgebra.reverse x) ↔ IsVahlenTransformer Q x :=
  ⟨fun h ↦ by simpa only [reverse_reverse] using h.reverse, fun h ↦ h.reverse⟩

/-- Grade involution preserves Clifford–Vahlen transformers. -/
theorem IsVahlenTransformer.involute {Q : QuadraticForm R M} {x : CliffordAlgebra Q}
    (hx : IsVahlenTransformer Q x) :
    IsVahlenTransformer Q (CliffordAlgebra.involute x) := by
  rcases hx with ⟨⟨r, hx1, hx2⟩, hxv⟩
  refine ⟨⟨r, ?_, ?_⟩, fun v ↦ ⟨?_, ?_⟩⟩
  · rw [reverse_involute, ← map_mul, hx1, AlgHom.commutes]
  · rw [reverse_involute, ← map_mul, hx2, AlgHom.commutes]
  · obtain ⟨w, hw⟩ := (hxv (-v)).1
    refine ⟨-w, ?_⟩
    calc ι Q (-w)
        = CliffordAlgebra.involute (ι Q w) := by rw [map_neg, involute_ι]
      _ = CliffordAlgebra.involute (x * ι Q (-v) * CliffordAlgebra.reverse x) := by rw [hw]
      _ = CliffordAlgebra.involute x * ι Q v *
            CliffordAlgebra.reverse (CliffordAlgebra.involute x) := by
          rw [map_mul, map_mul, map_neg, map_neg, involute_ι, neg_neg, reverse_involute]
  · obtain ⟨w, hw⟩ := (hxv (-v)).2
    refine ⟨-w, ?_⟩
    calc ι Q (-w)
        = CliffordAlgebra.involute (ι Q w) := by rw [map_neg, involute_ι]
      _ = CliffordAlgebra.involute (CliffordAlgebra.reverse x * ι Q (-v) * x) := by rw [hw]
      _ = CliffordAlgebra.reverse (CliffordAlgebra.involute x) * ι Q v *
            CliffordAlgebra.involute x := by
          rw [map_mul, map_mul, map_neg, map_neg, involute_ι, neg_neg, reverse_involute]

/-- Grade involution preserves the Clifford–Vahlen transformer predicate in both directions. -/
@[simp, grind =]
theorem isVahlenTransformer_involute_iff {Q : QuadraticForm R M} {x : CliffordAlgebra Q} :
    IsVahlenTransformer Q (CliffordAlgebra.involute x) ↔ IsVahlenTransformer Q x :=
  ⟨fun h ↦ by simpa only [involute_involute] using h.involute, fun h ↦ h.involute⟩

/-- Clifford conjugation `star = reverse ∘ involute` preserves Clifford–Vahlen transformers. -/
theorem IsVahlenTransformer.star {Q : QuadraticForm R M} {x : CliffordAlgebra Q}
    (hx : IsVahlenTransformer Q x) :
    IsVahlenTransformer Q (star x) := by
  rw [star_def]
  exact hx.involute.reverse

/-- Clifford conjugation `star` preserves the Clifford–Vahlen transformer predicate in both
directions. -/
@[simp, grind =]
theorem isVahlenTransformer_star_iff {Q : QuadraticForm R M} {x : CliffordAlgebra Q} :
    IsVahlenTransformer Q (star x) ↔ IsVahlenTransformer Q x := by
  rw [star_def, isVahlenTransformer_reverse_iff, isVahlenTransformer_involute_iff]

/-- Every product of generating vectors `(l.map (ι Q)).prod` is a Clifford–Vahlen transformer in
arbitrary characteristic, without any anisotropy hypothesis on the factors. -/
theorem isVahlenTransformer_prod_map_ι {Q : QuadraticForm R M} (l : List M) :
    IsVahlenTransformer Q (l.map (ι Q)).prod := by
  induction l with
  | nil => simpa only [List.map_nil, List.prod_nil] using isVahlenTransformer_one
  | cons u l ih =>
    rw [List.map_cons, List.prod_cons]
    exact (isVahlenTransformer_ι u).mul ih

/-- The right reverse norm `(l.map (ι Q)).prod * reverse (l.map (ι Q)).prod` of a product of
generating vectors equals the product `(l.map Q).prod` of their quadratic norms in arbitrary
characteristic (complementing `CliffordAlgebra.reverse_prod_map_ι_mul_prod_map_ι`). -/
theorem prod_map_ι_mul_reverse_prod_map_ι {Q : QuadraticForm R M} (l : List M) :
    (l.map (ι Q)).prod * CliffordAlgebra.reverse (l.map (ι Q)).prod =
      algebraMap R (CliffordAlgebra Q) (l.map Q).prod := by
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [List.map_cons, List.prod_cons, reverse.map_mul, reverse_ι, ← mul_assoc,
      mul_assoc (ι Q u), ih, ← Algebra.commutes, mul_assoc, ι_sq_scalar, ← map_mul,
      mul_comm (l.map Q).prod (Q u), List.map_cons, List.prod_cons]

/-- The multiplicative submonoid of `CliffordAlgebra Q` consisting of all Clifford–Vahlen
transformers. -/
def vahlenTransformerSubmonoid (Q : QuadraticForm R M) : Submonoid (CliffordAlgebra Q) where
  carrier := {x | IsVahlenTransformer Q x}
  one_mem' := isVahlenTransformer_one
  mul_mem' hx hy := hx.mul hy

/-- Explicit definition of `PaperLib.CliffordAlgebra.vahlenTransformerSubmonoid`. -/
theorem vahlenTransformerSubmonoid_def (Q : QuadraticForm R M) :
    vahlenTransformerSubmonoid Q =
      { carrier := {x | IsVahlenTransformer Q x}
        one_mem' := isVahlenTransformer_one
        mul_mem' := fun hx hy ↦ hx.mul hy } := by
  rw [vahlenTransformerSubmonoid]

/-- Membership in `vahlenTransformerSubmonoid Q` is equivalent to `IsVahlenTransformer Q`. -/
@[simp, grind =]
theorem mem_vahlenTransformerSubmonoid_iff {Q : QuadraticForm R M} {x : CliffordAlgebra Q} :
    x ∈ vahlenTransformerSubmonoid Q ↔ IsVahlenTransformer Q x :=
  Iff.rfl

end VahlenTransformer

/-! ### Lipschitz units, vector sandwich endomorphisms, and quadratic similitudes -/

section VahlenSandwich

variable {R : Type*} {M : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]

/-- Every unit belonging to `lipschitzGroup Q` is a Clifford–Vahlen transformer when `2` is
invertible in `R`. -/
theorem IsVahlenTransformer.of_mem_lipschitzGroup {Q : QuadraticForm R M}
    {u : (CliffordAlgebra Q)ˣ} (hu : u ∈ lipschitzGroup Q) :
    IsVahlenTransformer Q (u : CliffordAlgebra Q) := by
  let uLip : lipschitzGroup Q := ⟨u, hu⟩
  let c : R := (cliffordNorm Q uLip : R)
  have hrev_self : CliffordAlgebra.reverse (u : CliffordAlgebra Q) * (u : CliffordAlgebra Q) =
      algebraMap R (CliffordAlgebra Q) c :=
    reverse_mul_self_eq_algebraMap_cliffordNorm uLip
  have hself_rev : (u : CliffordAlgebra Q) * CliffordAlgebra.reverse (u : CliffordAlgebra Q) =
      algebraMap R (CliffordAlgebra Q) c :=
    self_mul_reverse_of_reverse_mul_self hrev_self
  have hrev_eq : CliffordAlgebra.reverse (u : CliffordAlgebra Q) =
      c • ((u⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
    calc CliffordAlgebra.reverse (u : CliffordAlgebra Q)
        = ((u⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
            ((u : CliffordAlgebra Q) * CliffordAlgebra.reverse (u : CliffordAlgebra Q)) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ((u⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
            algebraMap R (CliffordAlgebra Q) c := by rw [hself_rev]
      _ = c • ((u⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
          rw [← Algebra.commutes, ← Algebra.smul_def]
  refine ⟨⟨c, hself_rev, hrev_self⟩, fun v ↦ ⟨?_, ?_⟩⟩
  · rw [hrev_eq, mul_smul_comm]
    exact Submodule.smul_mem _ c (by
      simpa only [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct] using
        lipschitzGroup.conjAct_smul_ι_mem_range_ι hu v)
  · rw [hrev_eq, smul_mul_assoc, smul_mul_assoc]
    exact Submodule.smul_mem _ c (by
      simpa only [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, inv_inv] using
        lipschitzGroup.conjAct_smul_ι_mem_range_ι (inv_mem hu) v)

/-- The linear endomorphism of `M` induced by the vector part of the Clifford sandwich
`v ↦ x * ι Q v * reverse x`, defined when `2` is invertible in `R`. -/
noncomputable def vahlenSandwich (Q : QuadraticForm R M) (x : CliffordAlgebra Q) : M →ₗ[R] M :=
  (ιInv Q).comp
    ((LinearMap.mulRight R (CliffordAlgebra.reverse x)).comp
      ((LinearMap.mulLeft R x).comp (ι Q)))

/-- Explicit linear-map composition defining `PaperLib.CliffordAlgebra.vahlenSandwich`. -/
theorem vahlenSandwich_def (Q : QuadraticForm R M) (x : CliffordAlgebra Q) :
    vahlenSandwich Q x =
      (ιInv Q).comp
        ((LinearMap.mulRight R (CliffordAlgebra.reverse x)).comp
          ((LinearMap.mulLeft R x).comp (ι Q))) := by
  rw [vahlenSandwich]

/-- Evaluating `vahlenSandwich Q x` on `v : M` extracts the vector part of
`x * ι Q v * reverse x`. -/
@[simp, grind =]
theorem vahlenSandwich_apply (Q : QuadraticForm R M) (x : CliffordAlgebra Q) (v : M) :
    vahlenSandwich Q x v = ιInv Q (x * ι Q v * CliffordAlgebra.reverse x) := by
  rw [vahlenSandwich_def]
  rfl

/-- Embedding `vahlenSandwich Q x v` back into `CliffordAlgebra Q` via `ι Q` recovers the exact
sandwich `x * ι Q v * reverse x` whenever `x` is a Clifford–Vahlen transformer. -/
theorem ι_vahlenSandwich_of_isVahlenTransformer {Q : QuadraticForm R M} {x : CliffordAlgebra Q}
    (hx : IsVahlenTransformer Q x) (v : M) :
    ι Q (vahlenSandwich Q x v) = x * ι Q v * CliffordAlgebra.reverse x :=
  (mem_range_ι_iff Q).mp (hx.2 v).1

/-- The sandwich endomorphism of `0` is the zero linear map. -/
@[simp, grind =]
theorem vahlenSandwich_zero (Q : QuadraticForm R M) :
    vahlenSandwich Q 0 = 0 := by
  ext v
  simp

/-- The sandwich endomorphism of `1` is the identity linear map. -/
@[simp, grind =]
theorem vahlenSandwich_one (Q : QuadraticForm R M) :
    vahlenSandwich Q 1 = LinearMap.id := by
  ext v
  simp

/-- A scalar `algebraMap R (CliffordAlgebra Q) a` acts via `vahlenSandwich` as scaling by
`a ^ 2`. -/
theorem vahlenSandwich_algebraMap (Q : QuadraticForm R M) (a : R) :
    vahlenSandwich Q (algebraMap R (CliffordAlgebra Q) a) = (a ^ 2) • LinearMap.id := by
  ext v
  apply ι_injective Q
  rw [ι_vahlenSandwich_of_isVahlenTransformer (isVahlenTransformer_algebraMap a) v,
    LinearMap.smul_apply, LinearMap.id_apply, map_smul, reverse.commutes, mul_assoc,
    ← Algebra.commutes a (ι Q v), ← mul_assoc, ← map_mul, ← sq, ← Algebra.smul_def]

/-- A vector generator `ι Q u` acts via `vahlenSandwich` by the unnormalized reflection-similitude
`v ↦ polar Q u v • u - Q u • v`. -/
theorem vahlenSandwich_ι (Q : QuadraticForm R M) (u v : M) :
    vahlenSandwich Q (ι Q u) v = QuadraticMap.polar Q u v • u - Q u • v := by
  rw [vahlenSandwich_apply, reverse_ι, ι_mul_ι_mul_ι, ιInv_ι]

/-- Multiplicativity of `vahlenSandwich`: whenever `y` is a Clifford–Vahlen transformer,
`vahlenSandwich Q (x * y)` equals the composition `(vahlenSandwich Q x).comp (vahlenSandwich Q y)`
for any `x : CliffordAlgebra Q`. -/
theorem vahlenSandwich_mul {Q : QuadraticForm R M} (x : CliffordAlgebra Q)
    {y : CliffordAlgebra Q} (hy : IsVahlenTransformer Q y) :
    vahlenSandwich Q (x * y) = (vahlenSandwich Q x).comp (vahlenSandwich Q y) := by
  ext v
  have hmul : (x * y) * ι Q v * CliffordAlgebra.reverse (x * y) =
      x * (y * ι Q v * CliffordAlgebra.reverse y) * CliffordAlgebra.reverse x := by
    simp only [reverse.map_mul, mul_assoc]
  rw [vahlenSandwich_apply, hmul, ← ι_vahlenSandwich_of_isVahlenTransformer hy v,
    LinearMap.comp_apply]
  rfl

/-- Quadratic similitude law for Clifford–Vahlen transformers: if `x` is a Clifford–Vahlen
transformer with `reverse x * x = algebraMap R (CliffordAlgebra Q) r`, then `vahlenSandwich Q x`
scales the quadratic form `Q` by `r ^ 2`. -/
theorem quadraticForm_vahlenSandwich {Q : QuadraticForm R M} {x : CliffordAlgebra Q} {r : R}
    (hx : IsVahlenTransformer Q x)
    (hr : CliffordAlgebra.reverse x * x = algebraMap R (CliffordAlgebra Q) r)
    (v : M) :
    Q (vahlenSandwich Q x v) = r ^ 2 * Q v := by
  obtain ⟨s, hs1, hs2⟩ := hx.1
  have hxr : x * CliffordAlgebra.reverse x = algebraMap R (CliffordAlgebra Q) r :=
    hs1.trans (hs2.symm.trans hr)
  apply algebraMap_injective Q
  calc algebraMap R (CliffordAlgebra Q) (Q (vahlenSandwich Q x v))
      = ι Q (vahlenSandwich Q x v) * ι Q (vahlenSandwich Q x v) := (ι_sq_scalar Q _).symm
    _ = (x * ι Q v * CliffordAlgebra.reverse x) * (x * ι Q v * CliffordAlgebra.reverse x) := by
        rw [ι_vahlenSandwich_of_isVahlenTransformer hx v]
    _ = x * ι Q v * (CliffordAlgebra.reverse x * x) * ι Q v * CliffordAlgebra.reverse x := by
        simp only [mul_assoc]
    _ = algebraMap R _ r * (x * (ι Q v * ι Q v) * CliffordAlgebra.reverse x) := by
        rw [hr, ← Algebra.commutes r (x * ι Q v)]
        simp only [mul_assoc]
    _ = algebraMap R _ r * (algebraMap R _ (Q v) * (x * CliffordAlgebra.reverse x)) := by
        rw [ι_sq_scalar, ← Algebra.commutes (Q v) x, mul_assoc]
    _ = algebraMap R (CliffordAlgebra Q) (r ^ 2 * Q v) := by
        rw [hxr, ← map_mul, ← map_mul, sq]
        congr 1
        ring

/-- Polarized similitude law for Clifford–Vahlen transformers: if `x` is a Clifford–Vahlen
transformer with `reverse x * x = algebraMap R (CliffordAlgebra Q) r`, then `vahlenSandwich Q x`
scales the polar bilinear form `QuadraticMap.polar Q` by `r ^ 2`. -/
theorem polar_vahlenSandwich {Q : QuadraticForm R M} {x : CliffordAlgebra Q} {r : R}
    (hx : IsVahlenTransformer Q x)
    (hr : CliffordAlgebra.reverse x * x = algebraMap R (CliffordAlgebra Q) r)
    (v w : M) :
    QuadraticMap.polar Q (vahlenSandwich Q x v) (vahlenSandwich Q x w) =
      r ^ 2 * QuadraticMap.polar Q v w := by
  simp only [QuadraticMap.polar, ← map_add (vahlenSandwich Q x),
    quadraticForm_vahlenSandwich hx hr]
  ring

end VahlenSandwich

/-! ### Rank-one sufficiency over integral domains -/

section RankOne

section CommRing

variable {R : Type*} [CommRing R]

private lemma rankOne_ι_one_mul_self (c : R) :
    ι (c • QuadraticMap.sq (R := R)) (1 : R) * ι (c • QuadraticMap.sq (R := R)) (1 : R) =
      algebraMap R (CliffordAlgebra (c • QuadraticMap.sq (R := R))) c := by
  rw [ι_sq_scalar]
  congr 1
  simp

/-- Every element of the rank-one Clifford algebra `CliffordAlgebra (c • QuadraticMap.sq)` over a
commutative ring `R` decomposes as `algebraMap R _ a + b • ι _ 1` for scalars `a, b : R`. -/
theorem exists_eq_algebraMap_add_smul_ι_one (c : R)
    (x : CliffordAlgebra (c • QuadraticMap.sq (R := R))) :
    ∃ a b : R, x = algebraMap R _ a + b • ι (c • QuadraticMap.sq (R := R)) (1 : R) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    exact ⟨r, 0, by simp⟩
  | ι m =>
    refine ⟨0, m, ?_⟩
    have hm : (m : R) = m • (1 : R) := (mul_one m).symm
    conv_lhs => rw [hm]
    rw [map_smul, map_zero, zero_add]
  | add x y ihx ihy =>
    rcases ihx with ⟨a₁, b₁, rfl⟩
    rcases ihy with ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
    rw [map_add, add_smul]
    abel
  | mul x y ihx ihy =>
    rcases ihx with ⟨a₁, b₁, rfl⟩
    rcases ihy with ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ * a₂ + b₁ * b₂ * c, a₁ * b₂ + b₁ * a₂, ?_⟩
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      rankOne_ι_one_mul_self c, Algebra.algebraMap_eq_smul_one, mul_one, one_mul]
    module

/-- Reversal acts as the identity on the rank-one Clifford algebra
`CliffordAlgebra (c • QuadraticMap.sq)`. -/
theorem reverse_eq_self_rank_one (c : R)
    (x : CliffordAlgebra (c • QuadraticMap.sq (R := R))) :
    CliffordAlgebra.reverse x = x := by
  obtain ⟨a, b, rfl⟩ := exists_eq_algebraMap_add_smul_ι_one c x
  rw [map_add, reverse.commutes, map_smul, reverse_ι]

end CommRing

section Domain

variable {R : Type*} [CommRing R] [IsDomain R] [Invertible (2 : R)]

/-- Over an integral domain `R` with `2` invertible, an element `x` of the rank-one Clifford
algebra `CliffordAlgebra (c • QuadraticMap.sq)` has scalar `x * reverse x` if and only if `x` is
either a scalar or a vector. -/
theorem mul_reverse_mem_range_algebraMap_iff_rank_one (c : R)
    (x : CliffordAlgebra (c • QuadraticMap.sq (R := R))) :
    (∃ r : R, x * CliffordAlgebra.reverse x = algebraMap R _ r) ↔
      (∃ a : R, x = algebraMap R _ a) ∨
        (∃ m : R, x = ι (c • QuadraticMap.sq (R := R)) m) := by
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨a, b, hx⟩ := exists_eq_algebraMap_add_smul_ι_one c x
    rw [reverse_eq_self_rank_one] at hr
    have hsq :
        x * x =
          algebraMap R _ (a * a + b * b * c) +
            ι (c • QuadraticMap.sq (R := R)) (2 * a * b) := by
      have hvec :
          ι (c • QuadraticMap.sq (R := R)) (2 * a * b) =
            (2 * a * b) • ι (c • QuadraticMap.sq (R := R)) (1 : R) := by
        conv_lhs => rw [← mul_one (2 * a * b), ← smul_eq_mul, map_smul]
      rw [hx, hvec]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
        rankOne_ι_one_mul_self c, Algebra.algebraMap_eq_smul_one, mul_one, one_mul]
      module
    have hι :
        ι (c • QuadraticMap.sq (R := R)) (2 * a * b) =
          algebraMap R _ (r - (a * a + b * b * c)) := by
      rw [map_sub, eq_sub_iff_add_eq', ← hsq, hr]
    have h2ab : 2 * a * b = 0 :=
      ((ι_eq_algebraMap_iff (c • QuadraticMap.sq (R := R)) _ _).mp hι).1
    have hab : a * b = 0 := by
      rw [mul_assoc] at h2ab
      exact (isUnit_of_invertible (2 : R)).mul_right_eq_zero.mp h2ab
    rcases mul_eq_zero.mp hab with rfl | rfl
    · right
      refine ⟨b, ?_⟩
      rw [hx, map_zero, zero_add, ← map_smul, smul_eq_mul, mul_one]
    · left
      exact ⟨a, by rw [hx, zero_smul, add_zero]⟩
  · rintro (⟨a, rfl⟩ | ⟨m, rfl⟩)
    · exact ⟨a * a, by rw [reverse.commutes, ← map_mul]⟩
    · exact ⟨(c • QuadraticMap.sq (R := R)) m, by rw [reverse_ι, ι_sq_scalar]⟩

/-- Over an integral domain `R` with `2` invertible, an element `x` of the rank-one Clifford
algebra `CliffordAlgebra (c • QuadraticMap.sq)` is a Clifford–Vahlen transformer if and only if
`x * reverse x` lies in the scalar subalgebra. -/
theorem isVahlenTransformer_iff_exists_mul_reverse_eq_algebraMap_rank_one (c : R)
    (x : CliffordAlgebra (c • QuadraticMap.sq (R := R))) :
    IsVahlenTransformer (c • QuadraticMap.sq (R := R)) x ↔
      ∃ r : R, x * CliffordAlgebra.reverse x = algebraMap R _ r := by
  refine ⟨fun hx ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨r, hr1, _⟩ := hx.1
    exact ⟨r, hr1⟩
  · rcases (mul_reverse_mem_range_algebraMap_iff_rank_one c x).mp h with ⟨a, rfl⟩ | ⟨m, rfl⟩
    · exact isVahlenTransformer_algebraMap a
    · exact isVahlenTransformer_ι m

end Domain

end RankOne

/-! ### Maks's rank-four obstruction -/

section MaksObstruction

/-- The standard rank-four Euclidean (sum-of-squares) quadratic form on `Fin 4 → R` over any
commutative ring `R`. -/
def euclideanQuadForm4 (R : Type*) [CommRing R] : QuadraticForm R (Fin 4 → R) :=
  ∑ i : Fin 4, QuadraticMap.sq.comp (LinearMap.proj i)

/-- Explicit sum-of-projections formula defining `PaperLib.CliffordAlgebra.euclideanQuadForm4`. -/
theorem euclideanQuadForm4_def (R : Type*) [CommRing R] :
    euclideanQuadForm4 R = ∑ i : Fin 4, QuadraticMap.sq.comp (LinearMap.proj i) := by
  rw [euclideanQuadForm4]

/-- Evaluating `euclideanQuadForm4 R` on a four-tuple `v : Fin 4 → R` yields `∑ i, v i * v i`. -/
@[simp, grind =]
theorem euclideanQuadForm4_apply {R : Type*} [CommRing R] (v : Fin 4 → R) :
    euclideanQuadForm4 R v = ∑ i : Fin 4, v i * v i :=
  sum_apply _ _ _

private def maksGen (R : Type*) [CommRing R] (i : Fin 4) :
    CliffordAlgebra (euclideanQuadForm4 R) :=
  ι (euclideanQuadForm4 R) (Pi.single i 1)

private lemma euclideanQuadForm4_single {R : Type*} [CommRing R] (i : Fin 4) :
    euclideanQuadForm4 R (Pi.single i (1 : R)) = 1 := by
  rw [euclideanQuadForm4_apply, Fintype.sum_eq_single i]
  · simp
  · intro j hj
    simp [Pi.single_eq_of_ne hj]

private lemma isOrtho_euclideanQuadForm4_single {R : Type*} [CommRing R] {i j : Fin 4}
    (hij : i ≠ j) :
    (euclideanQuadForm4 R).IsOrtho (Pi.single i (1 : R)) (Pi.single j (1 : R)) := by
  rw [QuadraticMap.IsOrtho, euclideanQuadForm4_apply, euclideanQuadForm4_apply,
    euclideanQuadForm4_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hki : k = i
  · subst hki
    simp [Pi.single_eq_of_ne hij]
  · by_cases hkj : k = j
    · subst hkj
      simp [Pi.single_eq_of_ne hij.symm]
    · simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]

private lemma maksGen_mul_self {R : Type*} [CommRing R] (i : Fin 4) :
    maksGen R i * maksGen R i = 1 := by
  rw [maksGen, ι_sq_scalar, euclideanQuadForm4_single, map_one]

private lemma maksGen_anticomm {R : Type*} [CommRing R] {i j : Fin 4} (hij : i ≠ j) :
    maksGen R i * maksGen R j = -(maksGen R j * maksGen R i) :=
  ι_mul_ι_comm_of_isOrtho (isOrtho_euclideanQuadForm4_single hij)

private lemma maksGen_one_two_sq {R : Type*} [CommRing R] :
    (maksGen R 1 * maksGen R 2) * (maksGen R 1 * maksGen R 2) = -1 := by
  calc (maksGen R 1 * maksGen R 2) * (maksGen R 1 * maksGen R 2)
      = maksGen R 1 * (maksGen R 2 * maksGen R 1) * maksGen R 2 := by simp only [mul_assoc]
    _ = -(maksGen R 1 * maksGen R 1 * (maksGen R 2 * maksGen R 2)) := by
        rw [maksGen_anticomm (by decide : (2 : Fin 4) ≠ 1)]
        simp only [mul_neg, neg_mul, mul_assoc]
    _ = -1 := by rw [maksGen_mul_self, maksGen_mul_self, mul_one]

private lemma maksGen_comm_one_two {R : Type*} [CommRing R] {i : Fin 4}
    (hi1 : i ≠ 1) (hi2 : i ≠ 2) :
    maksGen R i * (maksGen R 1 * maksGen R 2) = (maksGen R 1 * maksGen R 2) * maksGen R i := by
  calc maksGen R i * (maksGen R 1 * maksGen R 2)
      = (maksGen R i * maksGen R 1) * maksGen R 2 := (mul_assoc _ _ _).symm
    _ = -(maksGen R 1 * (maksGen R i * maksGen R 2)) := by
        rw [maksGen_anticomm hi1, neg_mul, mul_assoc]
    _ = (maksGen R 1 * maksGen R 2) * maksGen R i := by
        rw [maksGen_anticomm hi2, mul_neg, neg_neg, mul_assoc]

/-- Maks's inhomogeneous rank-four Clifford element `e₀ + e₁ * e₂` inside
`CliffordAlgebra (euclideanQuadForm4 R)`. -/
def maksElement (R : Type*) [CommRing R] : CliffordAlgebra (euclideanQuadForm4 R) :=
  ι (euclideanQuadForm4 R) (Pi.single 0 1) +
    ι (euclideanQuadForm4 R) (Pi.single 1 1) * ι (euclideanQuadForm4 R) (Pi.single 2 1)

/-- Explicit formula defining `PaperLib.CliffordAlgebra.maksElement`. -/
theorem maksElement_def (R : Type*) [CommRing R] :
    maksElement R =
      ι (euclideanQuadForm4 R) (Pi.single 0 1) +
        ι (euclideanQuadForm4 R) (Pi.single 1 1) * ι (euclideanQuadForm4 R) (Pi.single 2 1) := by
  rw [maksElement]

private lemma maksElement_eq_maksGen (R : Type*) [CommRing R] :
    maksElement R = maksGen R 0 + maksGen R 1 * maksGen R 2 :=
  rfl

/-- Reversing Maks's element `e₀ + e₁ * e₂` yields `e₀ - e₁ * e₂`. -/
theorem reverse_maksElement (R : Type*) [CommRing R] :
    CliffordAlgebra.reverse (maksElement R) =
      ι (euclideanQuadForm4 R) (Pi.single 0 1) -
        ι (euclideanQuadForm4 R) (Pi.single 1 1) * ι (euclideanQuadForm4 R) (Pi.single 2 1) := by
  rw [maksElement_eq_maksGen, map_add, reverse.map_mul]
  simp only [maksGen, reverse_ι]
  change maksGen R 0 + maksGen R 2 * maksGen R 1 = maksGen R 0 - maksGen R 1 * maksGen R 2
  rw [maksGen_anticomm (by decide : (2 : Fin 4) ≠ 1), sub_eq_add_neg]

private lemma reverse_maksElement_eq_maksGen (R : Type*) [CommRing R] :
    CliffordAlgebra.reverse (maksElement R) = maksGen R 0 - maksGen R 1 * maksGen R 2 :=
  reverse_maksElement R

/-- The right reverse product `maksElement R * reverse (maksElement R)` equals the scalar `2`. -/
theorem maksElement_mul_reverse (R : Type*) [CommRing R] :
    maksElement R * CliffordAlgebra.reverse (maksElement R) =
      algebraMap R (CliffordAlgebra (euclideanQuadForm4 R)) 2 := by
  rw [reverse_maksElement_eq_maksGen, maksElement_eq_maksGen]
  calc (maksGen R 0 + maksGen R 1 * maksGen R 2) * (maksGen R 0 - maksGen R 1 * maksGen R 2)
      = maksGen R 0 * maksGen R 0 -
          maksGen R 0 * (maksGen R 1 * maksGen R 2) +
          (maksGen R 1 * maksGen R 2) * maksGen R 0 -
          (maksGen R 1 * maksGen R 2) * (maksGen R 1 * maksGen R 2) := by
        rw [mul_sub, add_mul, add_mul]
        abel
    _ = 1 - (-1) := by
        rw [maksGen_mul_self, maksGen_comm_one_two (by decide) (by decide), maksGen_one_two_sq,
          sub_add_cancel]
    _ = algebraMap R (CliffordAlgebra (euclideanQuadForm4 R)) 2 := by
        rw [sub_neg_eq_add, one_add_one_eq_two,
          ← map_ofNat (algebraMap R (CliffordAlgebra (euclideanQuadForm4 R))) 2]

/-- The left reverse product `reverse (maksElement R) * maksElement R` equals the scalar `2`. -/
theorem reverse_mul_maksElement (R : Type*) [CommRing R] :
    CliffordAlgebra.reverse (maksElement R) * maksElement R =
      algebraMap R (CliffordAlgebra (euclideanQuadForm4 R)) 2 := by
  rw [reverse_maksElement_eq_maksGen, maksElement_eq_maksGen]
  calc (maksGen R 0 - maksGen R 1 * maksGen R 2) * (maksGen R 0 + maksGen R 1 * maksGen R 2)
      = maksGen R 0 * maksGen R 0 +
          maksGen R 0 * (maksGen R 1 * maksGen R 2) -
          (maksGen R 1 * maksGen R 2) * maksGen R 0 -
          (maksGen R 1 * maksGen R 2) * (maksGen R 1 * maksGen R 2) := by
        rw [mul_add, sub_mul, sub_mul]
        abel
    _ = 1 - (-1) := by
        rw [maksGen_mul_self, maksGen_comm_one_two (by decide) (by decide), maksGen_one_two_sq,
          add_sub_cancel_right]
    _ = algebraMap R (CliffordAlgebra (euclideanQuadForm4 R)) 2 := by
        rw [sub_neg_eq_add, one_add_one_eq_two,
          ← map_ofNat (algebraMap R (CliffordAlgebra (euclideanQuadForm4 R))) 2]

/-- When `2` is invertible in `R`, Maks's element `maksElement R` packaged as a constructive unit
in `(CliffordAlgebra (euclideanQuadForm4 R))ˣ` with inverse
`⅟(2 : R) • reverse (maksElement R)`. -/
def maksElementUnit (R : Type*) [CommRing R] [Invertible (2 : R)] :
    (CliffordAlgebra (euclideanQuadForm4 R))ˣ where
  val := maksElement R
  inv := ⅟(2 : R) • CliffordAlgebra.reverse (maksElement R)
  val_inv := by
    rw [mul_smul_comm, maksElement_mul_reverse, Algebra.smul_def, ← map_mul, invOf_mul_self,
      map_one]
  inv_val := by
    rw [smul_mul_assoc, reverse_mul_maksElement, Algebra.smul_def, ← map_mul, invOf_mul_self,
      map_one]

/-- Explicit unit structure defining `PaperLib.CliffordAlgebra.maksElementUnit`. -/
theorem maksElementUnit_def (R : Type*) [CommRing R] [Invertible (2 : R)] :
    maksElementUnit R =
      { val := maksElement R
        inv := ⅟(2 : R) • CliffordAlgebra.reverse (maksElement R)
        val_inv := by
          rw [mul_smul_comm, maksElement_mul_reverse, Algebra.smul_def, ← map_mul,
            invOf_mul_self, map_one]
        inv_val := by
          rw [smul_mul_assoc, reverse_mul_maksElement, Algebra.smul_def, ← map_mul,
            invOf_mul_self, map_one] } := by
  rw [maksElementUnit]

/-- The underlying Clifford element of `maksElementUnit R` is `maksElement R`. -/
@[simp, grind =]
theorem val_maksElementUnit (R : Type*) [CommRing R] [Invertible (2 : R)] :
    (maksElementUnit R : CliffordAlgebra (euclideanQuadForm4 R)) = maksElement R := by
  rw [maksElementUnit_def]

/-- The inverse of `maksElementUnit R` has underlying element
`⅟(2 : R) • CliffordAlgebra.reverse (maksElement R)`. -/
@[simp, grind =]
theorem val_inv_maksElementUnit (R : Type*) [CommRing R] [Invertible (2 : R)] :
    (↑(maksElementUnit R)⁻¹ : CliffordAlgebra (euclideanQuadForm4 R)) =
      ⅟(2 : R) • CliffordAlgebra.reverse (maksElement R) := by
  rw [maksElementUnit_def]
  rfl

/-- When `2` is invertible in `R`, Maks's element `maksElement R` is a unit in
`CliffordAlgebra (euclideanQuadForm4 R)`. -/
theorem isUnit_maksElement (R : Type*) [CommRing R] [Invertible (2 : R)] :
    IsUnit (maksElement R) :=
  (maksElementUnit R).isUnit

/-- Explicit `Ring.inverse` formula `⅟(2 : R) • reverse (maksElement R)` for `maksElement R`
whenever `2` is invertible in `R`. -/
theorem ringInverse_maksElement (R : Type*) [CommRing R] [Invertible (2 : R)] :
    Ring.inverse (maksElement R) = ⅟(2 : R) • CliffordAlgebra.reverse (maksElement R) := by
  simpa using Ring.inverse_unit (maksElementUnit R)

/-- Sandwiching the fourth basis vector `e₃` by Maks's element `e₀ + e₁ * e₂` produces the pure
four-vector `-(2 : R) • (e₀ * e₁ * e₂ * e₃)`. -/
theorem maksElement_sandwich_e3 (R : Type*) [CommRing R] :
    maksElement R * ι (euclideanQuadForm4 R) (Pi.single 3 1) *
        CliffordAlgebra.reverse (maksElement R) =
      -(2 : R) •
        (ι (euclideanQuadForm4 R) (Pi.single 0 1) *
          ι (euclideanQuadForm4 R) (Pi.single 1 1) *
          ι (euclideanQuadForm4 R) (Pi.single 2 1) *
          ι (euclideanQuadForm4 R) (Pi.single 3 1)) := by
  rw [reverse_maksElement_eq_maksGen, maksElement_eq_maksGen]
  change (maksGen R 0 + maksGen R 1 * maksGen R 2) * maksGen R 3 *
      (maksGen R 0 - maksGen R 1 * maksGen R 2) =
    -(2 : R) • (maksGen R 0 * maksGen R 1 * maksGen R 2 * maksGen R 3)
  have h1 : maksGen R 0 * maksGen R 3 * maksGen R 0 = -maksGen R 3 := by
    calc maksGen R 0 * maksGen R 3 * maksGen R 0
        = -(maksGen R 3 * (maksGen R 0 * maksGen R 0)) := by
          rw [maksGen_anticomm (by decide : (0 : Fin 4) ≠ 3), neg_mul, mul_assoc]
      _ = -maksGen R 3 := by rw [maksGen_mul_self, mul_one]
  have h2 : maksGen R 0 * maksGen R 3 * (maksGen R 1 * maksGen R 2) =
      maksGen R 0 * maksGen R 1 * maksGen R 2 * maksGen R 3 := by
    rw [mul_assoc (maksGen R 0), maksGen_comm_one_two (by decide) (by decide)]
    simp only [mul_assoc]
  have h3 : maksGen R 1 * maksGen R 2 * maksGen R 3 * maksGen R 0 =
      -(maksGen R 0 * maksGen R 1 * maksGen R 2 * maksGen R 3) := by
    calc maksGen R 1 * maksGen R 2 * maksGen R 3 * maksGen R 0
        = (maksGen R 1 * maksGen R 2) * (maksGen R 3 * maksGen R 0) := by simp only [mul_assoc]
      _ = -((maksGen R 1 * maksGen R 2) * maksGen R 0 * maksGen R 3) := by
          rw [maksGen_anticomm (by decide : (3 : Fin 4) ≠ 0)]
          simp only [mul_neg, mul_assoc]
      _ = -(maksGen R 0 * maksGen R 1 * maksGen R 2 * maksGen R 3) := by
          rw [← maksGen_comm_one_two (by decide) (by decide)]
          simp only [mul_assoc]
  have h4 : maksGen R 1 * maksGen R 2 * maksGen R 3 * (maksGen R 1 * maksGen R 2) =
      -maksGen R 3 := by
    calc maksGen R 1 * maksGen R 2 * maksGen R 3 * (maksGen R 1 * maksGen R 2)
        = (maksGen R 1 * maksGen R 2) * (maksGen R 3 * (maksGen R 1 * maksGen R 2)) := by
          simp only [mul_assoc]
      _ = ((maksGen R 1 * maksGen R 2) * (maksGen R 1 * maksGen R 2)) * maksGen R 3 := by
          rw [maksGen_comm_one_two (by decide) (by decide)]
          simp only [mul_assoc]
      _ = -maksGen R 3 := by rw [maksGen_one_two_sq, neg_one_mul]
  have hexp :
      (maksGen R 0 + maksGen R 1 * maksGen R 2) * maksGen R 3 *
          (maksGen R 0 - maksGen R 1 * maksGen R 2) =
        maksGen R 0 * maksGen R 3 * maksGen R 0 -
          maksGen R 0 * maksGen R 3 * (maksGen R 1 * maksGen R 2) +
          maksGen R 1 * maksGen R 2 * maksGen R 3 * maksGen R 0 -
          maksGen R 1 * maksGen R 2 * maksGen R 3 * (maksGen R 1 * maksGen R 2) := by
    rw [add_mul, mul_sub, add_mul, add_mul]
    abel
  rw [hexp, h1, h2, h3, h4, neg_smul, ← one_add_one_eq_two, add_smul, one_smul]
  abel

/-- Over a nontrivial commutative ring `R` in which `2` is invertible, the sandwich
`maksElement R * ι _ e₃ * reverse (maksElement R)` does not lie in `LinearMap.range (ι _)`. -/
theorem maksElement_sandwich_e3_not_mem_range_ι (R : Type*) [CommRing R] [Nontrivial R]
    [Invertible (2 : R)] :
    maksElement R * ι (euclideanQuadForm4 R) (Pi.single 3 1) *
        CliffordAlgebra.reverse (maksElement R) ∉
      LinearMap.range (ι (euclideanQuadForm4 R)) := by
  rintro ⟨w, hw⟩
  rw [maksElement_sandwich_e3] at hw
  let ω : CliffordAlgebra (euclideanQuadForm4 R) :=
    maksGen R 0 * maksGen R 1 * maksGen R 2 * maksGen R 3
  change ι (euclideanQuadForm4 R) w = (-2 : R) • ω at hw
  have hinv_ω : CliffordAlgebra.involute ω = ω := by
    simp [ω, maksGen]
  have htwo : (2 : R) • ω = -((2 : R) • ω) := by
    have h := congrArg CliffordAlgebra.involute hw
    rw [involute_ι, hw, map_smul, hinv_ω, neg_smul, neg_neg] at h
    exact h
  have hfour : ((2 : R) * 2) • ω = 0 := by
    have hsum : (2 : R) • ω + (2 : R) • ω = 0 := add_eq_zero_iff_eq_neg.mpr htwo
    rwa [← add_smul, ← mul_two] at hsum
  have htwo_ω : (2 : R) • ω = 0 := by
    have h := congrArg (⅟(2 : R) • ·) hfour
    simpa only [smul_smul, ← mul_assoc, invOf_mul_self, one_mul, smul_zero] using h
  have hω0 : ω = 0 := by
    have h := congrArg (⅟(2 : R) • ·) htwo_ω
    simpa only [smul_smul, invOf_mul_self, one_smul, smul_zero] using h
  have hω_inv : ω * (maksGen R 3 * maksGen R 2 * maksGen R 1 * maksGen R 0) = 1 := by
    calc (maksGen R 0 * maksGen R 1 * maksGen R 2 * maksGen R 3) *
          (maksGen R 3 * maksGen R 2 * maksGen R 1 * maksGen R 0)
        = maksGen R 0 * maksGen R 1 * maksGen R 2 * (maksGen R 3 * maksGen R 3) *
            maksGen R 2 * maksGen R 1 * maksGen R 0 := by simp only [mul_assoc]
      _ = maksGen R 0 * maksGen R 1 * (maksGen R 2 * maksGen R 2) *
            maksGen R 1 * maksGen R 0 := by
          rw [maksGen_mul_self, mul_one]
          simp only [mul_assoc]
      _ = maksGen R 0 * (maksGen R 1 * maksGen R 1) * maksGen R 0 := by
          rw [maksGen_mul_self, mul_one]
          simp only [mul_assoc]
      _ = 1 := by rw [maksGen_mul_self, mul_one, maksGen_mul_self]
  have hone_zero : (1 : CliffordAlgebra (euclideanQuadForm4 R)) = 0 := by
    rw [← hω_inv, hω0, zero_mul]
  have hR : (1 : R) = 0 :=
    algebraMap_injective (euclideanQuadForm4 R) (by simp [hone_zero])
  exact one_ne_zero hR

/-- Maks's rank-four obstruction: over any nontrivial commutative ring `R` with `2` invertible,
`maksElement R` is not a Clifford–Vahlen transformer despite having scalar two-sided reverse
norm `2` and being a unit. -/
theorem not_isVahlenTransformer_maksElement (R : Type*) [CommRing R] [Nontrivial R]
    [Invertible (2 : R)] :
    ¬ IsVahlenTransformer (euclideanQuadForm4 R) (maksElement R) := fun h ↦
  maksElement_sandwich_e3_not_mem_range_ι R (h.2 (Pi.single 3 1)).1

/-- Over any nontrivial commutative ring `R` with `2` invertible, Maks's unit `maksElementUnit R`
does not belong to `lipschitzGroup (euclideanQuadForm4 R)`. -/
theorem maksElementUnit_notMem_lipschitzGroup (R : Type*) [CommRing R] [Nontrivial R]
    [Invertible (2 : R)] :
    maksElementUnit R ∉ lipschitzGroup (euclideanQuadForm4 R) := fun h ↦
  not_isVahlenTransformer_maksElement R (.of_mem_lipschitzGroup h)

/-- Over any nontrivial commutative ring `R` with `2` invertible, no unit in
`lipschitzGroup (euclideanQuadForm4 R)` has underlying Clifford element `maksElement R`. -/
theorem ne_maksElement_of_mem_lipschitzGroup {R : Type*} [CommRing R] [Nontrivial R]
    [Invertible (2 : R)] {u : (CliffordAlgebra (euclideanQuadForm4 R))ˣ}
    (hu : u ∈ lipschitzGroup (euclideanQuadForm4 R)) :
    (u : CliffordAlgebra (euclideanQuadForm4 R)) ≠ maksElement R := fun h ↦
  not_isVahlenTransformer_maksElement R (h ▸ .of_mem_lipschitzGroup hu)

/-- Positive non-vacuity witness: on any nontrivial module `M` over a nontrivial commutative ring
`R` in which `2` is invertible, there exists a Clifford–Vahlen transformer distinct from both `0`
and `1`. -/
theorem exists_isVahlenTransformer_ne_zero_ne_one {R : Type*} {M : Type*} [CommRing R]
    [Nontrivial R] [Invertible (2 : R)] [AddCommGroup M] [Module R M] [Nontrivial M]
    (Q : QuadraticForm R M) :
    ∃ x : CliffordAlgebra Q, IsVahlenTransformer Q x ∧ x ≠ 0 ∧ x ≠ 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  exact ⟨ι Q v, isVahlenTransformer_ι v, (ι_eq_zero_iff Q v).not.mpr hv, ι_ne_one Q v⟩

/-- Negative non-tautology witness: in rank four over any nontrivial commutative ring `R` in which
`2` is invertible, there exists a unit in `CliffordAlgebra (euclideanQuadForm4 R)` whose two-sided
reverse norm is a scalar yet which is not a Clifford–Vahlen transformer. -/
theorem exists_isUnit_scalar_reverse_norm_not_isVahlenTransformer (R : Type*) [CommRing R]
    [Nontrivial R] [Invertible (2 : R)] :
    ∃ x : CliffordAlgebra (euclideanQuadForm4 R),
      IsUnit x ∧
        (∃ r : R, x * CliffordAlgebra.reverse x = algebraMap R _ r ∧
          CliffordAlgebra.reverse x * x = algebraMap R _ r) ∧
        ¬ IsVahlenTransformer (euclideanQuadForm4 R) x :=
  ⟨maksElement R, isUnit_maksElement R,
    ⟨2, maksElement_mul_reverse R, reverse_mul_maksElement R⟩,
    not_isVahlenTransformer_maksElement R⟩

end MaksObstruction

end PaperLib.CliffordAlgebra
