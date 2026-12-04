module

public import PaperLib.Algebra.NonAssociative.Multilinear.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.LinearAlgebra.Matrix.Alternating
import Mathlib.LinearAlgebra.Determinant

/-!
# Filippov Algebras and Standard Cross-Product Algebras

An $m$-ary **Filippov algebra** (or **$m$-Lie algebra**) over a commutative ring $R$ is an
$R$-module $M$ equipped with an alternating $m$-ary multilinear bracket $\mu : M^m \to M$ whose
inner multiplication operators act as derivations of $(M, \mu)$ (the Filippov fundamental
identity). This module develops alternating, anticommutative, and Filippov multiplications and the
standard $(m+1)$-dimensional exterior cross-product algebra $\mu_m$
(`PaperLib.MultilinearMap.filippovStd`) on $R^{m+1}$:

1. *Alternating, anticommutative, and Filippov multiplications*:
   `PaperLib.MultilinearMap.IsAlternatingMul`, `PaperLib.MultilinearMap.IsAnticommutativeMul`,
   `PaperLib.MultilinearMap.IsAlternatingMul.isAnticommutativeMul` over any commutative ring,
   `PaperLib.MultilinearMap.IsAnticommutativeMul.isAlternatingMul` under $2$-torsion-freeness (with
   a `ZMod 2` separation witness), `PaperLib.MultilinearMap.IsFilippov`,
   `PaperLib.MultilinearMap.isFilippov_succ_iff`, and `AlgEquiv` invariance.
2. *Trace-determinant identity and standard cross-product Filippov algebra*:
   `PaperLib.MultilinearMap.filippovStd R m`, determinant pairing
   `PaperLib.MultilinearMap.dotProduct_filippovStd`, universal trace-determinant identities
   `PaperLib.MultilinearMap.sum_det_update_eq_trace_mul_det` and
   `PaperLib.MultilinearMap.sum_filippovStd_update_apply`, basis multiplication table
   `PaperLib.MultilinearMap.filippovStd_succAbove_single`,
   `PaperLib.MultilinearMap.isFilippov_filippovStd` over any commutative ring, and simplicity
   `PaperLib.MultilinearMap.isSimple_filippovStd` over fields for $m \ge 2$.
3. *Derivations, local derivations, and $2$-local derivations*: universal matrix characterization
   $M + M^{\mathsf{T}} = \mathrm{tr}(M) I_{m+1}$, zero-diagonal skew-symmetry over
   characteristic-zero integral domains for $m \ge 2$, free $R$-basis of rank
   $\binom{m+1}{2} = (m+1)m/2$, global rigidity of local and $2$-local derivations for $m \ge 2$,
   bridge `filippovStd ℚ 2 = crossMulRat`, and sharpness at $m = 1$ on $\mathbb{Q}^2$.

## Main definitions

* `PaperLib.MultilinearMap.IsAlternatingMul`,
  `PaperLib.MultilinearMap.IsAlternatingMul.toAlternatingMap`,
  `PaperLib.MultilinearMap.IsAnticommutativeMul`, `PaperLib.MultilinearMap.IsFilippov`:
  alternating, anticommutative, and Filippov multilinear multiplications.
* `PaperLib.MultilinearMap.filippovStd`: the standard $(m+1)$-dimensional $m$-ary exterior
  cross-product multiplication on $R^{m+1}$.
* `PaperLib.MultilinearMap.derivationLieAlgebraFilippovStdEquiv`,
  `PaperLib.MultilinearMap.derivationLieAlgebraFilippovStdBasis`: strict-upper coordinate
  isomorphism and canonical $R$-basis of `derivationLieAlgebra (filippovStd R m)` for $m \ge 2$.

## Main results

* `PaperLib.AlternatingMap.isAlternatingMul_toMultilinearMap`,
  `PaperLib.MultilinearMap.IsAlternatingMul.isAnticommutativeMul`,
  `PaperLib.MultilinearMap.IsAnticommutativeMul.isAlternatingMul`,
  `PaperLib.MultilinearMap.isFilippov_succ_iff`,
  `PaperLib.MultilinearMap.AlgEquiv.isFilippov_iff`: alternating/anticommutative comparison,
  Filippov fundamental identity in `Fin.cons` coordinates, and isomorphism invariance.
* `PaperLib.MultilinearMap.dotProduct_filippovStd`,
  `PaperLib.MultilinearMap.sum_det_update_eq_trace_mul_det`,
  `PaperLib.MultilinearMap.sum_filippovStd_update_apply`,
  `PaperLib.MultilinearMap.filippovStd_succAbove_single`,
  `PaperLib.MultilinearMap.isFilippov_filippovStd`,
  `PaperLib.MultilinearMap.isSimple_filippovStd`: determinant pairing, universal trace-determinant
  identities, basis multiplication table, Filippov identity, and simplicity.
* `PaperLib.MultilinearMap.mem_derivationLieAlgebra_filippovStd_iff_add_transpose`,
  `PaperLib.MultilinearMap.mem_derivationLieAlgebra_filippovStd_iff_diag_and_add_eq_zero`,
  `PaperLib.MultilinearMap.mem_derivationLieAlgebra_filippovStd_iff_skew_toMatrix`,
  `PaperLib.MultilinearMap.finrank_derivationLieAlgebra_filippovStd`,
  `PaperLib.MultilinearMap.IsLocalDerivation.mem_derivationLieAlgebra_filippovStd`,
  `PaperLib.MultilinearMap.IsTwoLocalDerivation.existsUnique_derivation_filippovStd`,
  `PaperLib.MultilinearMap.id_mem_derivationLieAlgebra_filippovStd_one`: derivation
  characterizations, rank $\binom{m+1}{2}$, local and $2$-local derivation rigidity, and $m = 1$
  sharpness witness.

## References

* V. T. Filippov, *$n$-Lie algebras*, Siberian Math. J. **26** (1985), no. 6, 879–891,
  DOI `10.1007/bf00969110`.
* A. P. Pojidaev, *Enveloping algebras of Filippov algebras*, Comm. Algebra (2003),
  DOI `10.1081/agb-120017349`.
* J. A. de Azcárraga and J. M. Izquierdo, *$n$-ary algebras: a review with applications*, J. Phys.
  A **43** (2010), no. 29, 293001, DOI `10.1088/1751-8113/43/29/293001`.
* I. Kaygorodov, *$(n + 1)$-ary derivations of semisimple Filippov algebras*, Math. Notes (2014),
  DOI `10.1134/s0001434614070220`.
* R. D. Schafer, *An Introduction to Nonassociative Algebras*, Academic Press, 1966.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Springer-Verlag,
  New York-Berlin, 1972, DOI `10.1007/978-1-4612-6398-2`.
-/

public section

open Function Finset
open scoped Matrix

namespace PaperLib.MultilinearMap

/-! ### 1. Alternating, anticommutative, and Filippov multiplications -/

section AlternatingMul
variable {R ι M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- An `ι`-ary multilinear multiplication `μ` on `M` is **alternating** if `μ x = 0` whenever
`x i = x j` for distinct indices `i ≠ j`. -/
def IsAlternatingMul (μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M) : Prop :=
  ∀ (x : ι → M) (i j : ι), i ≠ j → x i = x j → μ x = 0

/-- Explicit definition of `PaperLib.MultilinearMap.IsAlternatingMul`. -/
theorem isAlternatingMul_def (μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M) :
    IsAlternatingMul μ = ∀ (x : ι → M) (i j : ι), i ≠ j → x i = x j → μ x = 0 := by rfl

@[grind =] theorem isAlternatingMul_iff
    {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M} :
    IsAlternatingMul μ ↔ ∀ (x : ι → M) (i j : ι), i ≠ j → x i = x j → μ x = 0 := Iff.rfl

/-- Bundle an alternating multilinear multiplication `μ` as an `AlternatingMap R M M ι`. -/
def IsAlternatingMul.toAlternatingMap {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    (h : IsAlternatingMul μ) : M [⋀^ι]→ₗ[R] M :=
  ⟨μ, fun x i j hx hij ↦ h x i j hij hx⟩

@[simp, grind =] theorem IsAlternatingMul.toAlternatingMap_apply
    {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M} (h : IsAlternatingMul μ) (x : ι → M) :
    h.toAlternatingMap x = μ x := by rfl

@[simp] theorem IsAlternatingMul.coe_toAlternatingMap
    {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M} (h : IsAlternatingMul μ) :
    (h.toAlternatingMap : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M) = μ := by rfl

end AlternatingMul
end PaperLib.MultilinearMap

namespace PaperLib.AlternatingMap
open PaperLib.MultilinearMap
variable {R ι M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The underlying multilinear map of any `f : M [⋀^ι]→ₗ[R] M` satisfies
`PaperLib.MultilinearMap.IsAlternatingMul`. -/
theorem isAlternatingMul_toMultilinearMap (f : M [⋀^ι]→ₗ[R] M) :
    IsAlternatingMul (f : _root_.MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M) :=
  fun x i j hij hx ↦ f.map_eq_zero_of_eq x (i := i) (j := j) hx hij

end PaperLib.AlternatingMap

namespace PaperLib.MultilinearMap

section AlternatingMulEquiv
variable {R ι M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M']

/-- Forward transport of `PaperLib.MultilinearMap.IsAlternatingMul` along `e : AlgEquiv μ μ'`. -/
theorem IsAlternatingMul.map {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    {μ' : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M') M'} (e : AlgEquiv μ μ')
    (h : IsAlternatingMul μ) :
    IsAlternatingMul μ' := by
  intro y i j hij hy
  let x : ι → M := fun k ↦ e.symm (y k)
  have hy_eq : y = fun k ↦ e (x k) := funext fun k ↦ (e.apply_symm_apply (y k)).symm
  rw [hy_eq, ← e.apply_multilinear, h x i j hij (congrArg e.symm hy)]; exact _root_.map_zero e

/-- `PaperLib.MultilinearMap.IsAlternatingMul` is invariant under
`PaperLib.MultilinearMap.AlgEquiv`. -/
theorem AlgEquiv.isAlternatingMul_iff {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    {μ' : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M') M'} (e : AlgEquiv μ μ') :
    IsAlternatingMul μ ↔ IsAlternatingMul μ' :=
  ⟨fun h ↦ h.map e, fun h ↦ h.map e.symm⟩

end AlternatingMulEquiv

section AnticommutativeMul
variable {R ι M : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module R M]

/-- An `ι`-ary multilinear multiplication `μ` on `M` is **anticommutative** if permuting inputs by
`σ : Equiv.Perm ι` multiplies `μ x` by `Equiv.Perm.sign σ`. -/
def IsAnticommutativeMul (μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M) : Prop :=
  ∀ (x : ι → M) (σ : Equiv.Perm ι), μ (x ∘ σ) = Equiv.Perm.sign σ • μ x

/-- Explicit definition of `PaperLib.MultilinearMap.IsAnticommutativeMul`. -/
theorem isAnticommutativeMul_def (μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M) :
    IsAnticommutativeMul μ =
      ∀ (x : ι → M) (σ : Equiv.Perm ι), μ (x ∘ σ) = Equiv.Perm.sign σ • μ x := by rfl

@[grind =] theorem isAnticommutativeMul_iff
    {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M} :
    IsAnticommutativeMul μ ↔
      ∀ (x : ι → M) (σ : Equiv.Perm ι), μ (x ∘ σ) = Equiv.Perm.sign σ • μ x := Iff.rfl

/-- Every alternating multilinear multiplication over any commutative ring `R` is
anticommutative. -/
theorem IsAlternatingMul.isAnticommutativeMul {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    (h : IsAlternatingMul μ) : IsAnticommutativeMul μ :=
  fun x σ ↦ h.toAlternatingMap.map_perm x σ

/-- Swapping two distinct coordinates `i ≠ j` in an anticommutative multiplication negates `μ x`. -/
theorem IsAnticommutativeMul.map_swap {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    (h : IsAnticommutativeMul μ) (x : ι → M) {i j : ι} (hij : i ≠ j) :
    μ (x ∘ Equiv.swap i j) = -μ x := by
  simpa [Equiv.Perm.sign_swap hij] using h x (Equiv.swap i j)

/-- Every anticommutative multilinear multiplication on a module without `2`-torsion
(`∀ m : M, (2 : R) • m = 0 → m = 0`) is alternating. -/
theorem IsAnticommutativeMul.isAlternatingMul {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    (h : IsAnticommutativeMul μ) (h2 : ∀ m : M, (2 : R) • m = 0 → m = 0) :
    IsAlternatingMul μ := by
  intro x i j hij hx; refine h2 (μ x) ?_
  have hcomp : x ∘ Equiv.swap i j = x := by
    ext k; rcases eq_or_ne k i with rfl | hki
    · simp [hx]
    · rcases eq_or_ne k j with rfl | hkj
      · simp [hx]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hneg : μ x = -μ x := (congrArg μ hcomp.symm).trans (h.map_swap x hij)
  rw [two_smul]; nth_rewrite 1 [hneg]; exact neg_add_cancel (μ x)

/-- Every anticommutative multilinear multiplication on a `ℕ`-torsion-free module is alternating. -/
theorem IsAnticommutativeMul.isAlternatingMul_of_noZeroSMulDivisors [NoZeroSMulDivisors ℕ M]
    {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M} (h : IsAnticommutativeMul μ) :
    IsAlternatingMul μ :=
  h.isAlternatingMul fun m hm ↦ by
    have hnsmul : (2 : ℕ) • m = 0 := by rwa [two_nsmul, ← two_smul R m]
    exact (smul_eq_zero.mp hnsmul).resolve_left (by decide)

/-- Every anticommutative multilinear multiplication over a ring with `Invertible (2 : R)` is
alternating. -/
theorem IsAnticommutativeMul.isAlternatingMul_of_invertible_two [Invertible (2 : R)]
    {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M} (h : IsAnticommutativeMul μ) :
    IsAlternatingMul μ :=
  h.isAlternatingMul fun m hm ↦ by simpa [smul_smul] using congrArg ((⅟(2 : R)) • ·) hm

/-- Equivalence between `PaperLib.MultilinearMap.IsAlternatingMul` and
`PaperLib.MultilinearMap.IsAnticommutativeMul` when `(2 : R)` has trivial annihilator on `M`. -/
theorem isAlternatingMul_iff_isAnticommutativeMul
    {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    (h2 : ∀ m : M, (2 : R) • m = 0 → m = 0) : IsAlternatingMul μ ↔ IsAnticommutativeMul μ :=
  ⟨IsAlternatingMul.isAnticommutativeMul, fun h ↦ h.isAlternatingMul h2⟩

/-- Characteristic-$2$ separation witness: binary multiplication on `ZMod 2` is anticommutative
(`Equiv.Perm.sign σ = ±1` acts trivially in characteristic $2$) yet not alternating (`1 * 1 = 1`).
-/
theorem isAnticommutativeMul_not_isAlternatingMul_zmod_two :
    IsAnticommutativeMul (_root_.MultilinearMap.mkPiAlgebra (ZMod 2) (Fin 2) (ZMod 2)) ∧
      ¬ IsAlternatingMul (_root_.MultilinearMap.mkPiAlgebra (ZMod 2) (Fin 2) (ZMod 2)) := by
  refine ⟨fun x σ ↦ ?_, fun halt ↦ ?_⟩
  · have hprod : ∏ i : Fin 2, x (σ i) = ∏ i : Fin 2, x i := Equiv.prod_comp σ x
    have hsign (u : ℤˣ) (z : ZMod 2) : u • z = z := by
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    simp only [_root_.MultilinearMap.mkPiAlgebra_apply, Function.comp_def, hprod, hsign]
  · have h1 := halt (fun _ ↦ 1) 0 1 (by decide) rfl; simp at h1

end AnticommutativeMul

section FilippovAlgebra
variable {R ι M M' : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

/-- An `ι`-ary multilinear multiplication `μ` on `M` defines a **Filippov algebra** if `μ` is
alternating and every inner multiplication operator `μ.toLinearMap y j` (`x ↦ μ (update y j x)`)
is a derivation of `μ`. -/
def IsFilippov (μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M) : Prop :=
  IsAlternatingMul μ ∧ ∀ (y : ι → M) (j : ι), IsDerivation μ (μ.toLinearMap y j)

/-- Explicit definition of `PaperLib.MultilinearMap.IsFilippov`. -/
theorem isFilippov_def (μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M) :
    IsFilippov μ =
      (IsAlternatingMul μ ∧ ∀ (y : ι → M) (j : ι), IsDerivation μ (μ.toLinearMap y j)) := by rfl

@[grind =] theorem isFilippov_iff {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M} :
    IsFilippov μ ↔
      IsAlternatingMul μ ∧ ∀ (y : ι → M) (j : ι), IsDerivation μ (μ.toLinearMap y j) := Iff.rfl

/-- Every Filippov algebra multiplication is alternating. -/
theorem IsFilippov.isAlternatingMul {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    (h : IsFilippov μ) : IsAlternatingMul μ := h.1

/-- Every Filippov algebra multiplication is anticommutative. -/
theorem IsFilippov.isAnticommutativeMul {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    (h : IsFilippov μ) : IsAnticommutativeMul μ := h.1.isAnticommutativeMul

/-- Every inner multiplication operator `μ.toLinearMap y j` of a Filippov algebra belongs to
`derivationLieAlgebra μ`. -/
theorem IsFilippov.toLinearMap_mem_derivationLieAlgebra
    {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    (h : IsFilippov μ) (y : ι → M) (j : ι) : μ.toLinearMap y j ∈ derivationLieAlgebra μ := by
  rw [mem_derivationLieAlgebra]; exact h.2 y j

/-- Forward transport of `PaperLib.MultilinearMap.IsAnticommutativeMul` along
`e : AlgEquiv μ μ'`. -/
theorem IsAnticommutativeMul.map {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    {μ' : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M') M'} (e : AlgEquiv μ μ')
    (h : IsAnticommutativeMul μ) :
    IsAnticommutativeMul μ' := by
  intro y σ
  let x : ι → M := fun k ↦ e.symm (y k)
  have hy_eq : y = fun k ↦ e (x k) := funext fun k ↦ (e.apply_symm_apply (y k)).symm
  have hyσ : y ∘ σ = fun k ↦ e ((x ∘ σ) k) := funext fun k ↦ (e.apply_symm_apply (y (σ k))).symm
  have hsmul (u : ℤˣ) (m : M) : e (u • m) = u • e m := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  rw [hyσ, ← e.apply_multilinear, h x σ, hsmul, e.apply_multilinear, ← hy_eq]

/-- `PaperLib.MultilinearMap.IsAnticommutativeMul` is invariant under
`PaperLib.MultilinearMap.AlgEquiv`. -/
theorem AlgEquiv.isAnticommutativeMul_iff {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    {μ' : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M') M'} (e : AlgEquiv μ μ') :
    IsAnticommutativeMul μ ↔ IsAnticommutativeMul μ' :=
  ⟨fun h ↦ h.map e, fun h ↦ h.map e.symm⟩

/-- Forward transport of `PaperLib.MultilinearMap.IsFilippov` along `e : AlgEquiv μ μ'`. -/
theorem IsFilippov.map {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    {μ' : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M') M'} (e : AlgEquiv μ μ')
    (h : IsFilippov μ) :
    IsFilippov μ' := by
  refine ⟨h.1.map e, fun y j ↦ ?_⟩
  let x : ι → M := fun k ↦ e.symm (y k)
  have hconj : μ'.toLinearMap y j = e.toLinearEquiv.lieConj (μ.toLinearMap x j) := by
    ext w; simp only [_root_.MultilinearMap.toLinearMap_apply, LinearEquiv.lieConj_apply,
      LinearEquiv.conj_apply_apply, AlgEquiv.coe_toLinearEquiv, AlgEquiv.coe_toLinearEquiv_symm,
      e.apply_multilinear]
    refine congrArg μ' (funext fun k ↦ ?_)
    rcases eq_or_ne k j with rfl | hkj <;> simp [x, *]
  rw [← mem_derivationLieAlgebra, hconj, e.lieConj_mem_derivationLieAlgebra_iff]
  exact h.toLinearMap_mem_derivationLieAlgebra x j

/-- `PaperLib.MultilinearMap.IsFilippov` is invariant under `PaperLib.MultilinearMap.AlgEquiv`. -/
theorem AlgEquiv.isFilippov_iff {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    {μ' : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M') M'} (e : AlgEquiv μ μ') :
    IsFilippov μ ↔ IsFilippov μ' :=
  ⟨fun h ↦ h.map e, fun h ↦ h.map e.symm⟩

end FilippovAlgebra

section FilippovSucc
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {k : ℕ}

/-- On `Fin (k + 1)`, `PaperLib.MultilinearMap.IsFilippov` is equivalent to
`PaperLib.MultilinearMap.IsAlternatingMul` together with the **Filippov fundamental identity**
`[[x₀, …, x_k], y₁, …, y_k] = ∑ i, [x₀, …, [x_i, y₁, …, y_k], …, x_k]`. -/
theorem isFilippov_succ_iff {μ : MultilinearMap (RingHom.id R) (fun _ : Fin (k + 1) ↦ M) M} :
    IsFilippov μ ↔ IsAlternatingMul μ ∧ ∀ (x : Fin (k + 1) → M) (y : Fin k → M),
      μ (Fin.cons (μ x) y) = ∑ i : Fin (k + 1), μ (Function.update x i (μ (Fin.cons (x i) y))) := by
  rw [isFilippov_iff]
  refine and_congr_right fun hAlt ↦ ⟨fun hDer x y ↦ ?_, fun hId y j ↦ ?_⟩
  · simpa [Fin.update_cons_zero] using isDerivation_iff.mp (hDer (Fin.cons 0 y) 0) x
  · have hDer0 (z : Fin k → M) : μ.toLinearMap (Fin.cons 0 z) 0 ∈ derivationLieAlgebra μ := by
      rw [mem_derivationLieAlgebra, isDerivation_iff]
      intro x; simpa [Fin.update_cons_zero] using hId x z
    rw [← mem_derivationLieAlgebra]
    rcases eq_or_ne j 0 with rfl | hj0
    · have heq : μ.toLinearMap y 0 = μ.toLinearMap (Fin.cons 0 (Fin.tail y)) 0 := by
        ext v; simp only [_root_.MultilinearMap.toLinearMap_apply]
        exact congrArg μ (funext fun r ↦ by cases r using Fin.cases <;> simp [Fin.tail])
      rw [heq]; exact hDer0 (Fin.tail y)
    · let z : Fin k → M := fun r ↦ y (Equiv.swap 0 j r.succ)
      have hswap (v : M) : Function.update y j v ∘ Equiv.swap 0 j = Fin.cons v z := by
        ext r; cases r using Fin.cases with
        | zero => simp
        | succ r =>
          have hne : Equiv.swap (0 : Fin (k + 1)) j r.succ ≠ j := fun hEq ↦
            Fin.succ_ne_zero r ((Equiv.swap 0 j).injective (by simpa using hEq))
          simp [z, Function.update_of_ne hne]
      have hneg : μ.toLinearMap y j = -μ.toLinearMap (Fin.cons 0 z) 0 := by
        ext v; simp only [_root_.MultilinearMap.toLinearMap_apply, LinearMap.neg_apply,
          Fin.update_cons_zero]
        have hperm := hAlt.isAnticommutativeMul.map_swap (Function.update y j v) hj0.symm
        rw [hswap v] at hperm; exact neg_eq_iff_eq_neg.mp hperm.symm
      rw [hneg]; exact (derivationLieAlgebra μ).neg_mem (hDer0 z)

/-- The **Filippov fundamental identity** in `Fin.cons` coordinates for any `(k + 1)`-ary Filippov
algebra. -/
theorem IsFilippov.filippov_identity {μ : MultilinearMap (RingHom.id R) (fun _ : Fin (k + 1) ↦ M) M}
    (h : IsFilippov μ) (x : Fin (k + 1) → M) (y : Fin k → M) :
    μ (Fin.cons (μ x) y) = ∑ i : Fin (k + 1), μ (Function.update x i (μ (Fin.cons (x i) y))) :=
  (isFilippov_succ_iff.mp h).2 x y

end FilippovSucc

/-! ### 2. Standard $(m+1)$-dimensional $m$-ary cross-product algebra and trace-determinant lemma -/

section StandardFilippov
variable (R : Type*) [CommRing R] (m : ℕ)

/-- The **standard $(m+1)$-dimensional $m$-ary cross-product multiplication**
`filippovStd R m : ((Fin (m + 1) → R)^m) →ₘₗ[R] (Fin (m + 1) → R)`, defined coordinatewise by
`filippovStd R m x i = Matrix.det (Fin.snoc x (Pi.single i 1))`. -/
def filippovStd :
    MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ (Fin (m + 1) → R)) (Fin (m + 1) → R) :=
  _root_.MultilinearMap.pi fun i : Fin (m + 1) ↦
    (LinearMap.applyₗ (Pi.single i (1 : R))).compMultilinearMap
      (Matrix.detRowAlternating :
        (Fin (m + 1) → R) [⋀^Fin (m + 1)]→ₗ[R] R).toMultilinearMap.curryRight

/-- Explicit construction of `PaperLib.MultilinearMap.filippovStd` via
`Matrix.detRowAlternating`. -/
theorem filippovStd_def :
    filippovStd R m = _root_.MultilinearMap.pi fun i : Fin (m + 1) ↦
      (LinearMap.applyₗ (Pi.single i (1 : R))).compMultilinearMap
        (Matrix.detRowAlternating :
          (Fin (m + 1) → R) [⋀^Fin (m + 1)]→ₗ[R] R).toMultilinearMap.curryRight := by rfl

@[simp, grind =] theorem filippovStd_apply (x : Fin m → Fin (m + 1) → R) (i : Fin (m + 1)) :
    filippovStd R m x i = Matrix.det (Fin.snoc x (Pi.single i (1 : R))) := by rfl

end StandardFilippov

section TraceDetAndStructure
variable {R : Type*} [CommRing R]

/-- **Determinant dot-product pairing** for `PaperLib.MultilinearMap.filippovStd`: for all
`x : Fin m → Fin (m + 1) → R` and `y : Fin (m + 1) → R`,
`dotProduct (filippovStd R m x) y = Matrix.det (Fin.snoc x y)`. -/
theorem dotProduct_filippovStd {m : ℕ} (x : Fin m → Fin (m + 1) → R) (y : Fin (m + 1) → R) :
    dotProduct (filippovStd R m x) y = Matrix.det (Fin.snoc x y) := by
  let f : (Fin (m + 1) → R) →ₗ[R] R :=
    (Matrix.detRowAlternating :
      (Fin (m + 1) → R) [⋀^Fin (m + 1)]→ₗ[R] R).toMultilinearMap.curryRight x
  have hf (z : Fin (m + 1) → R) : f z = Matrix.det (Fin.snoc x z) := rfl
  have hy : y = ∑ i : Fin (m + 1), y i • Pi.single i (1 : R) := by ext j; simp [Pi.single_apply]
  calc dotProduct (filippovStd R m x) y
      = ∑ i : Fin (m + 1), y i * f (Pi.single i (1 : R)) := by simp [dotProduct, mul_comm, hf]
    _ = f (∑ i : Fin (m + 1), y i • Pi.single i (1 : R)) := by
          simp [_root_.map_sum, map_smul, smul_eq_mul]
    _ = Matrix.det (Fin.snoc x y) := by rw [← hy, hf]

/-- **Universal trace-determinant identity (row form)**: for any finite index type `n`, any
`D : Module.End R (n → R)` with standard-basis matrix `M`, and any `v : n → n → R`,
`∑ k : n, Matrix.det (Function.update v k (D (v k))) = M.trace * Matrix.det v`. -/
theorem sum_det_update_eq_trace_mul_det {n : Type*} [Fintype n] [DecidableEq n]
    (D : Module.End R (n → R)) (v : n → n → R) :
    ∑ k : n, Matrix.det (Function.update v k (D (v k))) =
      (LinearMap.toMatrix (Pi.basisFun R n) (Pi.basisFun R n) D).trace * Matrix.det v := by
  let b := Pi.basisFun R n; let M := LinearMap.toMatrix b b D
  let F : (n → R) [⋀^n]→ₗ[R] R := D.alternatingDerivation b.det
  have hFb : F b = M.trace := by
    simp only [F, LinearMap.alternatingDerivation_apply, Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hDbk : D (b k) = ∑ j : n, M j k • b j := by
      simpa only [M, LinearMap.toMatrix_apply] using (b.sum_repr (D (b k))).symm
    rw [hDbk, b.det.map_update_sum, Finset.sum_eq_single k]
    · rw [b.det.map_update_smul, Function.update_eq_self, b.det_self, smul_eq_mul, mul_one]
    · intro j _ hjk; rw [b.det.map_update_smul, b.det.map_update_self b hjk.symm, smul_zero]
    · exact fun hk ↦ absurd (Finset.mem_univ k) hk
  have hFeq : F v = F b * b.det v := by
    simpa [smul_eq_mul] using DFunLike.congr_fun (F.eq_smul_basis_det b) v
  have hFv : F v = ∑ k : n, Matrix.det (Function.update v k (D (v k))) := by
    simp [F, LinearMap.alternatingDerivation_apply, b, Pi.basisFun_det, Matrix.det]
  have hbdet : b.det v = Matrix.det v := by simp [b, Pi.basisFun_det, Matrix.det]
  rw [← hFv, hFeq, hFb, hbdet]

private lemma toMatrix_basisFun_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (D : Module.End R (n → R)) (y : n → R) :
    (LinearMap.toMatrix (Pi.basisFun R n) (Pi.basisFun R n) D).mulVec y = D y := by
  ext i
  have hrepr : ⇑((Pi.basisFun R n).repr y) = y := funext fun j ↦ Pi.basisFun_repr R n y j
  have h := congrFun (LinearMap.toMatrix_mulVec_repr (Pi.basisFun R n) (Pi.basisFun R n) D y) i
  rw [hrepr] at h; simpa only [Pi.basisFun_repr] using h

/-- **Universal trace-determinant identity for `filippovStd`**: for any `D : Module.End R (R^{m+1})`
with standard-basis matrix `M` and any `x : Fin m → Fin (m + 1) → R`,
`∑ k, filippovStd R m (update x k (D (x k))) = (M.trace • 1 - Mᵀ).mulVec (filippovStd R m x)`. -/
theorem sum_filippovStd_update_apply {m : ℕ} (D : Module.End R (Fin (m + 1) → R))
    (x : Fin m → Fin (m + 1) → R) :
    ∑ k : Fin m, filippovStd R m (Function.update x k (D (x k))) =
      ((LinearMap.toMatrix (Pi.basisFun R (Fin (m + 1))) (Pi.basisFun R (Fin (m + 1))) D).trace •
          (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) -
        (LinearMap.toMatrix (Pi.basisFun R (Fin (m + 1))) (Pi.basisFun R (Fin (m + 1))) D)ᵀ).mulVec
        (filippovStd R m x) := by
  let b := Pi.basisFun R (Fin (m + 1)); let M := LinearMap.toMatrix b b D
  let u := filippovStd R m x; ext i; let y : Fin (m + 1) → R := Pi.single i 1
  have htr := sum_det_update_eq_trace_mul_det D (Fin.snoc x y)
  rw [Fin.sum_univ_castSucc] at htr
  simp_rw [Fin.snoc_castSucc, ← Fin.snoc_update, Fin.snoc_last, Fin.update_snoc_last,
    ← dotProduct_filippovStd] at htr
  have hDy : dotProduct u (D y) = (Mᵀ.mulVec u) i := by
    rw [← toMatrix_basisFun_mulVec D y, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp [y, M, b]
  have huy : dotProduct u y = u i := by simp [y]
  have hsumy : (∑ k : Fin m, dotProduct (filippovStd R m (Function.update x k (D (x k)))) y) =
      (∑ k : Fin m, filippovStd R m (Function.update x k (D (x k)))) i := by
    simp [y, Finset.sum_apply]
  rw [hsumy, hDy, huy] at htr
  change (∑ k : Fin m, filippovStd R m (Function.update x k (D (x k)))) i =
    ((M.trace • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) - Mᵀ).mulVec u) i
  have hrhs : ((M.trace • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) - Mᵀ).mulVec u) i =
      M.trace * u i - (Mᵀ.mulVec u) i := by simp [Matrix.sub_mulVec, Matrix.smul_mulVec]
  rw [hrhs]; exact eq_sub_of_add_eq htr

end TraceDetAndStructure

section FilippovStdStructure
variable (R : Type*) [CommRing R]

/-- The standard cross-product multiplication `filippovStd R m` is alternating. -/
theorem isAlternatingMul_filippovStd (m : ℕ) : IsAlternatingMul (filippovStd R m) := by
  intro x p q hpq hx; ext i; rw [filippovStd_apply, Pi.zero_apply]
  exact (Matrix.detRowAlternating : (Fin (m + 1) → R) [⋀^Fin (m + 1)]→ₗ[R] R).map_eq_zero_of_eq
    (Fin.snoc x (Pi.single i 1)) (by simp [hx]) ((Fin.castSucc_injective m).ne hpq)

/-- The standard cross-product multiplication `filippovStd R m` is anticommutative. -/
theorem isAnticommutativeMul_filippovStd (m : ℕ) : IsAnticommutativeMul (filippovStd R m) :=
  (isAlternatingMul_filippovStd R m).isAnticommutativeMul

/-- **Basis multiplication table** for `filippovStd R m` (in exponent `m + i.val`): omitting the
`i`-th standard basis vector yields `(-1) ^ (m + i.val) • Pi.single i 1`. -/
theorem filippovStd_succAbove_single_eq_pow_add (m : ℕ) (i : Fin (m + 1)) :
    filippovStd R m (fun k : Fin m ↦ Pi.single (i.succAbove k) (1 : R)) =
      (-1 : R) ^ (m + i.val) • Pi.single i (1 : R) := by
  ext j; rcases eq_or_ne j i with rfl | hji
  · rw [filippovStd_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    let A : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
      Matrix.of (Fin.snoc (fun k : Fin m ↦ Pi.single (j.succAbove k) (1 : R))
        (Pi.single j (1 : R)))
    change A.det = (-1 : R) ^ (m + j.val)
    rw [Matrix.det_succ_row A (Fin.last m), Finset.sum_eq_single j]
    · have hAj : A (Fin.last m) j = 1 := by simp [A]
      have hsub : A.submatrix Fin.castSucc j.succAbove = 1 := by
        ext r s; simp [A, Pi.single_apply, Matrix.one_apply, eq_comm,
          (Fin.succAbove_right_injective (p := j)).eq_iff]
      rw [hAj, Fin.succAbove_last, hsub, Matrix.det_one]; simp
    · intro l _ hlj; have hAl : A (Fin.last m) l = 0 := by simp [A, Pi.single_eq_of_ne hlj]
      simp [hAl]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  · rw [filippovStd_apply, Pi.smul_apply, Pi.single_eq_of_ne hji, smul_zero]
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    exact (Matrix.detRowAlternating : (Fin (m + 1) → R) [⋀^Fin (m + 1)]→ₗ[R] R).map_eq_zero_of_eq
      _ (i := k.castSucc) (j := Fin.last m) (by simp) (Fin.castSucc_ne_last k)

/-- **Basis multiplication table** for `filippovStd R m` matching $1$-indexed source notation
$(-1)^{m + (i + 1) + 1} e_i$. -/
theorem filippovStd_succAbove_single (m : ℕ) (i : Fin (m + 1)) :
    filippovStd R m (fun k : Fin m ↦ Pi.single (i.succAbove k) (1 : R)) =
      (-1 : R) ^ (m + (i.val + 1) + 1) • Pi.single i (1 : R) := by
  have hpow : (-1 : R) ^ (m + (i.val + 1) + 1) = (-1 : R) ^ (m + i.val) := by
    rw [show m + (i.val + 1) + 1 = m + i.val + 2 by omega, pow_add]; simp
  rw [hpow, filippovStd_succAbove_single_eq_pow_add]

/-- **Basis multiplication table** for `filippovStd R m` with exponent $m - i$. -/
theorem filippovStd_succAbove_single_eq_pow_sub (m : ℕ) (i : Fin (m + 1)) :
    filippovStd R m (fun k : Fin m ↦ Pi.single (i.succAbove k) (1 : R)) =
      (-1 : R) ^ (m - i.val) • Pi.single i (1 : R) := by
  have hpow : (-1 : R) ^ (m + i.val) = (-1 : R) ^ (m - i.val) := by
    rw [show m + i.val = (m - i.val) + 2 * i.val by omega, pow_add, pow_mul]; simp
  rw [filippovStd_succAbove_single_eq_pow_add, hpow]

/-- Every standard basis vector belongs to the range of `filippovStd R m` up to sign, so
`filippovStd R m` is **perfect** (`derivedSubmodule = ⊤`) over every commutative ring `R`. -/
theorem derivedSubmodule_filippovStd_eq_top (m : ℕ) :
    derivedSubmodule (filippovStd R m) = ⊤ := by
  refine top_unique fun v _ ↦ ?_
  rw [← Finset.univ_sum_single v]; refine Submodule.sum_mem _ fun i _ ↦ ?_
  have hsingle : Pi.single i (1 : R) = (-1 : R) ^ (m + i.val) •
      filippovStd R m (fun k : Fin m ↦ Pi.single (i.succAbove k) (1 : R)) := by
    rw [filippovStd_succAbove_single_eq_pow_add, smul_smul, ← pow_add, ← two_mul, pow_mul]; simp
  have hvi : Pi.single i (v i) = v i • Pi.single i (1 : R) := by
    ext j; rcases eq_or_ne j i with rfl | hji <;> [simp; simp [hji]]
  rw [hvi, hsingle]
  exact Submodule.smul_mem _ (v i)
    (Submodule.smul_mem _ _ (apply_mem_derivedSubmodule (filippovStd R m) _))

/-- Over every commutative ring `R` and for every arity `m : ℕ`, `filippovStd R m` is an $m$-ary
**Filippov algebra**. -/
theorem isFilippov_filippovStd (m : ℕ) : IsFilippov (filippovStd R m) := by
  rw [isFilippov_iff]; refine ⟨isAlternatingMul_filippovStd R m, fun y r ↦ ?_⟩
  let D : Module.End R (Fin (m + 1) → R) := (filippovStd R m).toLinearMap y r
  let b := Pi.basisFun R (Fin (m + 1)); let M := LinearMap.toMatrix b b D
  have hM_entry (i j : Fin (m + 1)) :
      M i j = Matrix.det (Fin.snoc (Function.update y r (Pi.single j 1)) (Pi.single i 1)) := by
    simp [M, b, D]
  have hM_diag (i : Fin (m + 1)) : M i i = 0 := by
    rw [hM_entry]
    exact (Matrix.detRowAlternating : (Fin (m + 1) → R) [⋀^Fin (m + 1)]→ₗ[R] R).map_eq_zero_of_eq
      _ (i := r.castSucc) (j := Fin.last m) (by simp) (Fin.castSucc_ne_last r)
  have hM_trace : M.trace = 0 := Finset.sum_eq_zero fun i _ ↦ hM_diag i
  have hM_skew : Mᵀ = -M := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, hM_entry]
    let A : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
      Matrix.of (Fin.snoc (Function.update y r (Pi.single j 1)) (Pi.single i 1))
    have hsub : Matrix.of (Fin.snoc (Function.update y r (Pi.single i (1 : R))) (Pi.single j 1)) =
        A.submatrix (Equiv.swap r.castSucc (Fin.last m)) id := by
      ext s c; refine Fin.lastCases ?_ (fun t ↦ ?_) s
      · simp [A, (Fin.castSucc_ne_last r).symm]
      · rcases eq_or_ne t r with rfl | htr
        · simp [A, (Fin.castSucc_ne_last t).symm]
        · simp [A, Equiv.swap_apply_of_ne_of_ne ((Fin.castSucc_injective m).ne htr)
            (Fin.castSucc_ne_last t), htr]
    change (Matrix.of (Fin.snoc (Function.update y r (Pi.single i 1)) (Pi.single j 1))).det = -A.det
    rw [hsub, Matrix.det_permute, Equiv.Perm.sign_swap (Fin.castSucc_ne_last r)]; simp
  rw [isDerivation_iff]; intro x; have hsum := sum_filippovStd_update_apply D x
  change D (filippovStd R m x) = ∑ k : Fin m, filippovStd R m (Function.update x k (D (x k)))
  rw [hsum]; change D (filippovStd R m x) =
    (M.trace • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) - Mᵀ).mulVec (filippovStd R m x)
  rw [hM_trace, zero_smul, zero_sub, hM_skew, neg_neg, toMatrix_basisFun_mulVec]

/-- Explicit **Filippov fundamental identity** for `filippovStd R (k + 1)` over any `CommRing R`. -/
theorem filippovStd_filippov_identity (k : ℕ)
    (x : Fin (k + 1) → Fin (k + 2) → R) (y : Fin k → Fin (k + 2) → R) :
    filippovStd R (k + 1) (Fin.cons (filippovStd R (k + 1) x) y) = ∑ i : Fin (k + 1),
      filippovStd R (k + 1) (Function.update x i (filippovStd R (k + 1) (Fin.cons (x i) y))) :=
  (isFilippov_filippovStd R (k + 1)).filippov_identity x y

end FilippovStdStructure

section FilippovStdSimplicity

/-- Helper for simplicity of `filippovStd`: bracketing a vector `w` against the `k` standard basis
vectors complementary to `{a, b}` (`a ≠ b`) kills all coordinates outside `{a, b}` and swaps the
`a`- and `b`-coordinates up to signs `±1`. -/
private lemma exists_filippovStd_compl_pair {R : Type*} [CommRing R] {k : ℕ}
    {a b : Fin (k + 2)} (hab : a ≠ b) :
    ∃ (f : Fin k → Fin (k + 2)) (ε₁ ε₂ : ℤˣ),
      (∀ (N : Submodule R (Fin (k + 2) → R)), IsIdeal (filippovStd R (k + 1)) N →
        ∀ w ∈ N, filippovStd R (k + 1) (Fin.cons w (fun s ↦ Pi.single (f s) 1)) ∈ N) ∧
      ∀ w : Fin (k + 2) → R,
        filippovStd R (k + 1) (Fin.cons w (fun s ↦ Pi.single (f s) 1)) =
          (w a * (ε₁ : R)) • Pi.single b (1 : R) + (w b * (ε₂ : R)) • Pi.single a (1 : R) := by
  obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq hab.symm
  let f : Fin k → Fin (k + 2) := fun s ↦ a.succAbove (b'.succAbove s)
  have hf_inj : Function.Injective f :=
    (Fin.succAbove_right_injective (p := a)).comp (Fin.succAbove_right_injective (p := b'))
  have hf_ne_a (s : Fin k) : f s ≠ a := Fin.succAbove_ne a _
  have hf_ne_b (s : Fin k) : f s ≠ b := fun hEq ↦
    Fin.succAbove_ne b' s (Fin.succAbove_right_injective (hb' ▸ hEq))
  have hf_cover (j : Fin (k + 2)) (hja : j ≠ a) (hjb : j ≠ b) : ∃ s : Fin k, f s = j := by
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hja
    have hj'b' : j' ≠ b' := fun h ↦ hjb (by rw [h, hb'])
    obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hj'b'
    exact ⟨s, rfl⟩
  let L : (Fin (k + 2) → R) →ₗ[R] (Fin (k + 2) → R) :=
    (filippovStd R (k + 1)).toLinearMap (Fin.cons 0 (fun s ↦ Pi.single (f s) 1)) 0
  have hL_apply (w : Fin (k + 2) → R) :
      L w = filippovStd R (k + 1) (Fin.cons w (fun s ↦ Pi.single (f s) 1)) := by
    simp [L, Fin.update_cons_zero]
  have hL_other (j : Fin (k + 2)) (hja : j ≠ a) (hjb : j ≠ b) : L (Pi.single j 1) = 0 := by
    obtain ⟨s, rfl⟩ := hf_cover j hja hjb; rw [hL_apply]
    exact isAlternatingMul_filippovStd R (k + 1) _ 0 s.succ (Fin.succ_ne_zero s).symm (by simp)
  have hunit_pair (x y : Fin (k + 2)) (hxy : x = a ∧ y = b ∨ x = b ∧ y = a) :
      ∃ ε : ℤˣ, L (Pi.single x 1) = (ε : R) • Pi.single y (1 : R) := by
    let g : Fin (k + 1) → Fin (k + 2) := Fin.cons x f
    let σ : Fin (k + 2) → Fin (k + 2) := Fin.snoc g y
    have hσ_inj : Function.Injective σ := by
      have hxy_ne : x ≠ y := by
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hab; exact hab.symm]
      have hfx (s : Fin k) : f s ≠ x := by
        rcases hxy with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> [exact hf_ne_a s; exact hf_ne_b s]
      have hfy (s : Fin k) : f s ≠ y := by
        rcases hxy with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> [exact hf_ne_b s; exact hf_ne_a s]
      intro u v
      refine Fin.lastCases ?_ (fun u' ↦ ?_) u <;> refine Fin.lastCases ?_ (fun v' ↦ ?_) v <;>
        intro huv
      · rfl
      · simp only [σ, g, Fin.snoc_last, Fin.snoc_castSucc] at huv
        exact Fin.cases (fun h ↦ absurd h.symm hxy_ne) (fun s h ↦ absurd h.symm (hfy s)) v' huv
      · simp only [σ, g, Fin.snoc_last, Fin.snoc_castSucc] at huv
        exact Fin.cases (fun h ↦ absurd h hxy_ne) (fun s h ↦ absurd h (hfy s)) u' huv
      · simp only [σ, g, Fin.snoc_castSucc] at huv; congr 1; revert huv
        refine Fin.cases ?_ (fun s ↦ ?_) u' <;> refine Fin.cases ?_ (fun t ↦ ?_) v'
        · exact fun _ ↦ rfl
        · exact fun h ↦ absurd h.symm (hfx _)
        · exact fun h ↦ absurd h (hfx _)
        · exact fun h ↦ congrArg Fin.succ (hf_inj (by simpa [g] using h))
    let eσ : Equiv.Perm (Fin (k + 2)) :=
      Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
    refine ⟨Equiv.Perm.sign eσ, ?_⟩; ext q; rw [hL_apply, filippovStd_apply]
    rcases eq_or_ne q y with rfl | hqy
    · simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      have hmat : Matrix.of (Fin.snoc (Fin.cons (Pi.single x (1 : R)) (fun s ↦ Pi.single (f s) 1))
          (Pi.single q 1)) = (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) R).submatrix eσ id := by
        ext r c; refine Fin.lastCases ?_ (fun r' ↦ ?_) r
        · simp [eσ, σ, Matrix.submatrix_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
        · have heσ : eσ r'.castSucc = g r' := by simp [eσ, σ]
          rw [Matrix.of_apply, Fin.snoc_castSucc, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
            heσ]
          cases r' using Fin.cases <;> simp [g, Pi.single_apply, eq_comm]
      change (Matrix.of (Fin.snoc (Fin.cons (Pi.single x (1 : R)) (fun s ↦ Pi.single (f s) 1))
        (Pi.single q 1))).det = _
      rw [hmat, Matrix.det_permute, Matrix.det_one, mul_one]
    · simp only [Pi.smul_apply, Pi.single_eq_of_ne hqy, smul_zero]
      obtain ⟨r, hr⟩ : ∃ r : Fin (k + 1), g r = q := by
        obtain ⟨u, hu⟩ := eσ.surjective q; revert hu
        refine Fin.lastCases (fun hu ↦ ?_) (fun r hu ↦ ⟨r, ?_⟩) u
        · simp only [eσ, Equiv.ofBijective_apply, σ, Fin.snoc_last] at hu; exact absurd hu.symm hqy
        · simpa only [eσ, Equiv.ofBijective_apply, σ, Fin.snoc_castSucc] using hu
      refine (Matrix.detRowAlternating : (Fin (k + 2) → R) [⋀^Fin (k + 2)]→ₗ[R] R).map_eq_zero_of_eq
        _ (i := r.castSucc) (j := Fin.last (k + 1)) ?_ (Fin.castSucc_ne_last r)
      rw [Fin.snoc_castSucc, Fin.snoc_last, ← hr]; cases r using Fin.cases <;> simp [g]
  obtain ⟨ε₁, hε₁⟩ := hunit_pair a b (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨ε₂, hε₂⟩ := hunit_pair b a (Or.inr ⟨rfl, rfl⟩)
  refine ⟨f, ε₁, ε₂, fun N hN w hw ↦ isIdeal_iff.mp hN 0 _ (by simpa using hw), fun w ↦ ?_⟩
  rw [← hL_apply]
  have hw_sum : w = ∑ j : Fin (k + 2), w j • Pi.single j (1 : R) := by ext c; simp [Pi.single_apply]
  conv_lhs => rw [hw_sum]
  rw [_root_.map_sum]
  have hsplit : (∑ j : Fin (k + 2), L (w j • Pi.single j 1)) =
      L (w a • Pi.single a 1) + L (w b • Pi.single b 1) := by
    rw [Fintype.sum_eq_add a b hab]; rintro j ⟨hja, hjb⟩
    rw [_root_.map_smul, hL_other j hja hjb, smul_zero]
  rw [hsplit, _root_.map_smul, _root_.map_smul, hε₁, hε₂, smul_smul, smul_smul]

/-- **Simplicity of `filippovStd K m` over fields for `2 ≤ m`**: for every field `K` and every
integer `m ≥ 2`, `(K^{m+1}, filippovStd K m)` is a simple $m$-ary Filippov algebra. -/
theorem isSimple_filippovStd (K : Type*) [Field K] {m : ℕ} (hm : 2 ≤ m) :
    IsSimple (filippovStd K m) := by
  rw [isSimple_iff]; refine ⟨inferInstance, ?_, fun N hN ↦ ?_⟩
  · intro hzero
    have hval := congrFun (DFunLike.congr_fun hzero
      (fun k : Fin m ↦ Pi.single ((Fin.last m).succAbove k) (1 : K))) (Fin.last m)
    rw [congrFun (filippovStd_succAbove_single_eq_pow_sub K m (Fin.last m)) (Fin.last m)] at hval
    simp at hval
  · by_cases hbot : N = ⊥
    · exact Or.inl hbot
    · right
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
      obtain ⟨v, hvN, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      obtain ⟨p, hp⟩ : ∃ p : Fin (k + 2), v p ≠ 0 := by
        by_contra hall; push Not at hall; exact hv0 (funext hall)
      have hcard : 1 < (Finset.univ.erase p).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_fin]; omega
      obtain ⟨r, hr, t, ht, hrt⟩ := Finset.one_lt_card.mp hcard
      have hrp : r ≠ p := Finset.ne_of_mem_erase hr
      have htp : t ≠ p := Finset.ne_of_mem_erase ht
      obtain ⟨f₁, ε₁, _, hf₁_mem, hf₁_eq⟩ := exists_filippovStd_compl_pair (R := K) hrp.symm
      let u := filippovStd K (k + 1) (Fin.cons v (fun s ↦ Pi.single (f₁ s) 1))
      have huN : u ∈ N := hf₁_mem N hN v hvN
      have hur : u r = v p * (ε₁ : K) := by
        rw [show u = _ from hf₁_eq v]; simp [Pi.single_eq_of_ne hrp]
      obtain ⟨f₂, ε₃, _, hf₂_mem, hf₂_eq⟩ := exists_filippovStd_compl_pair (R := K) hrt
      let z := filippovStd K (k + 1) (Fin.cons u (fun s ↦ Pi.single (f₂ s) 1))
      have hzN : z ∈ N := hf₂_mem N hN u huN
      have hut : u t = 0 := by
        rw [show u = _ from hf₁_eq v]; simp [Pi.single_eq_of_ne hrt.symm, Pi.single_eq_of_ne htp]
      have hz_eq : z = (v p * (ε₁ : K) * (ε₃ : K)) • Pi.single t (1 : K) := by
        rw [show z = _ from hf₂_eq u, hur, hut, zero_mul, zero_smul, add_zero]
      have hε₁_ne : (ε₁ : K) ≠ 0 := by rcases Int.units_eq_one_or ε₁ with rfl | rfl <;> simp
      have hε₃_ne : (ε₃ : K) ≠ 0 := by rcases Int.units_eq_one_or ε₃ with rfl | rfl <;> simp
      have hc_ne : v p * (ε₁ : K) * (ε₃ : K) ≠ 0 := mul_ne_zero (mul_ne_zero hp hε₁_ne) hε₃_ne
      have het : Pi.single t (1 : K) ∈ N := by
        rw [hz_eq] at hzN; have hmem := N.smul_mem (v p * (ε₁ : K) * (ε₃ : K))⁻¹ hzN
        rwa [inv_smul_smul₀ hc_ne] at hmem
      have hall_basis (i : Fin (k + 2)) : Pi.single i (1 : K) ∈ N := by
        rcases eq_or_ne i t with rfl | hit
        · exact het
        · obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hit.symm
          have hprod : filippovStd K (k + 1) (fun q ↦ Pi.single (i.succAbove q) (1 : K)) ∈ N :=
            isIdeal_iff.mp hN s _ (by simpa [hs] using het)
          rw [filippovStd_succAbove_single_eq_pow_add] at hprod
          have hsign := N.smul_mem ((-1 : K) ^ ((k + 1) + i.val)) hprod
          simpa [smul_smul, ← pow_add, ← two_mul, pow_mul] using hsign
      refine top_unique fun w _ ↦ ?_
      rw [← Finset.univ_sum_single w]; refine Submodule.sum_mem N fun i _ ↦ ?_
      have hwi : Pi.single i (w i) = w i • Pi.single i (1 : K) := by
        ext j; rcases eq_or_ne j i with rfl | hji <;> [simp; simp [hji]]
      rw [hwi]; exact N.smul_mem (w i) (hall_basis i)

end FilippovStdSimplicity

/-! ### 3. Derivations, local derivations, and $2$-local derivations of `filippovStd` -/

section DerivationsUniversal
variable {R : Type*} [CommRing R]

/-- **Universal matrix characterization of `Der_R(R^{m+1}, filippovStd R m)`**: over any
commutative ring `R`, an endomorphism `D : Module.End R (Fin (m + 1) → R)` with standard-basis
matrix `M` is a derivation of `filippovStd R m` if and only if `M + Mᵀ = M.trace • 1`. -/
theorem mem_derivationLieAlgebra_filippovStd_iff_add_transpose {m : ℕ}
    (D : Module.End R (Fin (m + 1) → R)) :
    D ∈ derivationLieAlgebra (filippovStd R m) ↔
      LinearMap.toMatrix (Pi.basisFun R (Fin (m + 1))) (Pi.basisFun R (Fin (m + 1))) D +
        (LinearMap.toMatrix (Pi.basisFun R (Fin (m + 1))) (Pi.basisFun R (Fin (m + 1))) D)ᵀ =
      (LinearMap.toMatrix (Pi.basisFun R (Fin (m + 1))) (Pi.basisFun R (Fin (m + 1))) D).trace •
        (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) := by
  let b := Pi.basisFun R (Fin (m + 1)); let M := LinearMap.toMatrix b b D
  rw [mem_derivationLieAlgebra, isDerivation_iff]
  refine ⟨fun hD ↦ ?_, fun hM x ↦ ?_⟩
  · have hmul (i : Fin (m + 1)) :
        M.mulVec (Pi.single i 1) = (M.trace • 1 - Mᵀ).mulVec (Pi.single i 1) := by
      let x : Fin m → Fin (m + 1) → R := fun k ↦ Pi.single (i.succAbove k) 1
      have heq := hD x
      rw [sum_filippovStd_update_apply, ← toMatrix_basisFun_mulVec D] at heq
      change M.mulVec (filippovStd R m x) = (M.trace • 1 - Mᵀ).mulVec (filippovStd R m x) at heq
      rw [filippovStd_succAbove_single_eq_pow_add] at heq
      simpa [Matrix.mulVec_smul, smul_smul, ← pow_add, ← two_mul, pow_mul] using
        congrArg (((-1 : R) ^ (m + i.val)) • ·) heq
    have hsub : M = M.trace • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) - Mᵀ := by
      ext i j; simpa using congrFun (hmul j) i
    exact eq_sub_iff_add_eq.mp hsub
  · have hsub : M = M.trace • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) - Mᵀ :=
      eq_sub_iff_add_eq.mpr hM
    rw [sum_filippovStd_update_apply, ← toMatrix_basisFun_mulVec D]
    change M.mulVec (filippovStd R m x) = (M.trace • 1 - Mᵀ).mulVec (filippovStd R m x)
    rw [← hsub]

end DerivationsUniversal

section DerivationsCharZero
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

private lemma eq_zero_of_add_self_eq_zero {x : R} (hx : x + x = 0) : x = 0 :=
  (mul_eq_zero.mp ((two_mul x).trans hx)).resolve_left
    (by exact_mod_cast (by decide : (2 : ℕ) ≠ 0))

/-- **Zero-diagonal and off-diagonal skew-symmetry characterization** of
`Der_R(R^{m+1}, filippovStd R m)` over any characteristic-zero integral domain `R` for `2 ≤ m`. -/
theorem mem_derivationLieAlgebra_filippovStd_iff_diag_and_add_eq_zero {m : ℕ} (hm : 2 ≤ m)
    (D : Module.End R (Fin (m + 1) → R)) :
    D ∈ derivationLieAlgebra (filippovStd R m) ↔
      (∀ i : Fin (m + 1),
        LinearMap.toMatrix (Pi.basisFun R (Fin (m + 1))) (Pi.basisFun R (Fin (m + 1))) D i i = 0) ∧
      (∀ i j : Fin (m + 1), i ≠ j →
        LinearMap.toMatrix (Pi.basisFun R (Fin (m + 1))) (Pi.basisFun R (Fin (m + 1))) D i j +
          LinearMap.toMatrix (Pi.basisFun R (Fin (m + 1)))
            (Pi.basisFun R (Fin (m + 1))) D j i = 0) := by
  let b := Pi.basisFun R (Fin (m + 1))
  let M := LinearMap.toMatrix b b D
  rw [mem_derivationLieAlgebra_filippovStd_iff_add_transpose]
  change M + Mᵀ = M.trace • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) ↔
    (∀ i, M i i = 0) ∧ (∀ i j, i ≠ j → M i j + M j i = 0)
  refine ⟨fun hM ↦ ?_, fun ⟨hdiag, hoff⟩ ↦ ?_⟩
  · have htr_eq := congrArg Matrix.trace hM
    simp only [Matrix.trace_add, Matrix.trace_transpose, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul] at htr_eq
    have hm1 : (((m - 1 : ℕ) : R)) * M.trace = 0 := by
      have hcast : ((m + 1 : ℕ) : R) = ((m - 1 : ℕ) : R) + 2 := by
        exact_mod_cast (show m + 1 = (m - 1) + 2 by omega)
      rw [hcast] at htr_eq; linear_combination -htr_eq
    have htr0 : M.trace = 0 :=
      (mul_eq_zero.mp hm1).resolve_left (Nat.cast_ne_zero.mpr (by omega))
    rw [htr0, zero_smul] at hM
    refine ⟨fun i ↦ ?_, fun i j _ ↦ ?_⟩
    · have hii := congrFun (congrFun hM i) i
      simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at hii
      exact eq_zero_of_add_self_eq_zero hii
    · simpa [Matrix.transpose_apply] using congrFun (congrFun hM i) j
  · have htr0 : M.trace = 0 := Finset.sum_eq_zero fun i _ ↦ hdiag i
    rw [htr0, zero_smul]
    ext i j; rcases eq_or_ne i j with rfl | hij
    · simp [hdiag i]
    · simpa [Matrix.transpose_apply] using hoff i j hij

/-- **Matrix skew-symmetry characterization** (`M i i = 0` and `Mᵀ = -M`) of
`Der_R(R^{m+1}, filippovStd R m)` over a characteristic-zero integral domain `R` for `2 ≤ m`. -/
theorem mem_derivationLieAlgebra_filippovStd_iff_skew_toMatrix {m : ℕ} (hm : 2 ≤ m)
    (D : Module.End R (Fin (m + 1) → R)) :
    D ∈ derivationLieAlgebra (filippovStd R m) ↔
      (∀ i : Fin (m + 1),
        LinearMap.toMatrix (Pi.basisFun R (Fin (m + 1))) (Pi.basisFun R (Fin (m + 1))) D i i = 0) ∧
      (LinearMap.toMatrix (Pi.basisFun R (Fin (m + 1))) (Pi.basisFun R (Fin (m + 1))) D)ᵀ =
        -LinearMap.toMatrix (Pi.basisFun R (Fin (m + 1))) (Pi.basisFun R (Fin (m + 1))) D := by
  rw [mem_derivationLieAlgebra_filippovStd_iff_diag_and_add_eq_zero hm]
  refine and_congr_right fun hdiag ↦ ⟨fun hoff ↦ ?_, fun hskew i j _ ↦ ?_⟩
  · ext i j; rcases eq_or_ne i j with rfl | hij
    · simp only [Matrix.transpose_apply, Matrix.neg_apply, hdiag i, neg_zero]
    · simp only [Matrix.transpose_apply, Matrix.neg_apply]
      exact eq_neg_of_add_eq_zero_left (hoff j i hij.symm)
  · have h := congrFun (congrFun hskew j) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    exact add_eq_zero_iff_eq_neg.mpr h

/-- Concise antisymmetry characterization `Mᵀ = -M` of `Der_R(R^{m+1}, filippovStd R m)` over a
characteristic-zero integral domain `R` for `2 ≤ m`. -/
theorem mem_derivationLieAlgebra_filippovStd_iff_transpose_eq_neg {m : ℕ} (hm : 2 ≤ m)
    (D : Module.End R (Fin (m + 1) → R)) :
    D ∈ derivationLieAlgebra (filippovStd R m) ↔
      (LinearMap.toMatrix (Pi.basisFun R (Fin (m + 1))) (Pi.basisFun R (Fin (m + 1))) D)ᵀ =
        -LinearMap.toMatrix (Pi.basisFun R (Fin (m + 1))) (Pi.basisFun R (Fin (m + 1))) D := by
  rw [mem_derivationLieAlgebra_filippovStd_iff_skew_toMatrix hm]
  exact ⟨And.right, fun hskew ↦
    ⟨Matrix.diag_eq_zero_of_transpose_eq_neg hskew (fun _ ↦ eq_zero_of_add_self_eq_zero), hskew⟩⟩

/-- Strict-upper coordinate `R`-linear isomorphism between `derivationLieAlgebra (filippovStd R m)`
and `{p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2} → R` over a characteristic-zero integral domain
`R` for `2 ≤ m`. -/
noncomputable def derivationLieAlgebraFilippovStdEquiv {m : ℕ} (hm : 2 ≤ m) :
    derivationLieAlgebra (filippovStd R m) ≃ₗ[R]
      ({p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2} → R) where
  toFun D p := LinearMap.toMatrix (Pi.basisFun R (Fin (m + 1))) (Pi.basisFun R (Fin (m + 1)))
    (D : Module.End R (Fin (m + 1) → R)) p.1.1 p.1.2
  invFun c :=
    ⟨Matrix.toLin (Pi.basisFun R (Fin (m + 1))) (Pi.basisFun R (Fin (m + 1)))
        (Matrix.ofStrictUpper c), by
      rw [mem_derivationLieAlgebra_filippovStd_iff_transpose_eq_neg hm, LinearMap.toMatrix_toLin]
      exact Matrix.transpose_ofStrictUpper c⟩
  map_add' D₁ D₂ := by ext p; simp
  map_smul' r D := by ext p; simp
  left_inv D := Subtype.ext <|
    (LinearMap.toMatrix (Pi.basisFun R (Fin (m + 1))) (Pi.basisFun R (Fin (m + 1)))).injective <| by
      rw [LinearMap.toMatrix_toLin]
      exact Matrix.ofStrictUpper_eq_of_transpose_eq_neg (fun _ ↦ eq_zero_of_add_self_eq_zero) _
        ((mem_derivationLieAlgebra_filippovStd_iff_transpose_eq_neg hm D.1).mp D.2)
  right_inv c := funext fun p ↦
    (congrFun (congrFun (LinearMap.toMatrix_toLin (Pi.basisFun R (Fin (m + 1)))
      (Pi.basisFun R (Fin (m + 1))) (Matrix.ofStrictUpper c)) p.1.1) p.1.2).trans
      (Matrix.ofStrictUpper_apply_of_lt c p)

@[simp, grind =] theorem derivationLieAlgebraFilippovStdEquiv_apply {m : ℕ} (hm : 2 ≤ m)
    (D : derivationLieAlgebra (filippovStd R m))
    (p : {p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2}) :
    derivationLieAlgebraFilippovStdEquiv hm D p =
      LinearMap.toMatrix (Pi.basisFun R (Fin (m + 1))) (Pi.basisFun R (Fin (m + 1)))
        (D : Module.End R (Fin (m + 1) → R)) p.1.1 p.1.2 := by rfl

@[simp, grind =] theorem toMatrix_derivationLieAlgebraFilippovStdEquiv_symm {m : ℕ} (hm : 2 ≤ m)
    (c : {p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2} → R) :
    LinearMap.toMatrix'
      ((derivationLieAlgebraFilippovStdEquiv hm).symm c : Module.End R (Fin (m + 1) → R)) =
      Matrix.ofStrictUpper c := by
  rw [← LinearMap.toMatrix_eq_toMatrix']
  exact LinearMap.toMatrix_toLin _ _ (Matrix.ofStrictUpper c)

/-- Canonical `R`-basis `{E_{ij} - E_{ji} : i < j}` of `derivationLieAlgebra (filippovStd R m)`
indexed by `{p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2}` for `2 ≤ m`. -/
noncomputable def derivationLieAlgebraFilippovStdBasis {m : ℕ} (hm : 2 ≤ m) :
    Module.Basis {p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2} R
      (derivationLieAlgebra (filippovStd R m)) :=
  (Pi.basisFun R _).map (derivationLieAlgebraFilippovStdEquiv hm).symm

/-- Over a characteristic-zero integral domain `R` and `2 ≤ m`,
`derivationLieAlgebra (filippovStd R m)` is a free `R`-module. -/
theorem free_derivationLieAlgebra_filippovStd {m : ℕ} (hm : 2 ≤ m) :
    Module.Free R (derivationLieAlgebra (filippovStd R m)) :=
  Module.Free.of_basis (derivationLieAlgebraFilippovStdBasis hm)

/-- Over a characteristic-zero integral domain `R` and `2 ≤ m`,
`derivationLieAlgebra (filippovStd R m)` is a finitely generated `R`-module. -/
theorem finite_derivationLieAlgebra_filippovStd {m : ℕ} (hm : 2 ≤ m) :
    Module.Finite R (derivationLieAlgebra (filippovStd R m)) :=
  Module.Finite.of_basis (derivationLieAlgebraFilippovStdBasis hm)

variable (R) in
/-- Over any characteristic-zero integral domain `R` and `2 ≤ m`,
`derivationLieAlgebra (filippovStd R m)` has rank `(m + 1).choose 2`. -/
theorem finrank_derivationLieAlgebra_filippovStd_choose {m : ℕ} (hm : 2 ≤ m) :
    Module.finrank R (derivationLieAlgebra (filippovStd R m)) = (m + 1).choose 2 := by
  rw [Module.finrank_eq_card_basis (derivationLieAlgebraFilippovStdBasis (R := R) hm),
    Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]

variable (R) in
/-- Over any characteristic-zero integral domain `R` (in particular any characteristic-zero field)
and `2 ≤ m`, `Module.finrank R (derivationLieAlgebra (filippovStd R m)) = (m + 1) * m / 2`. -/
theorem finrank_derivationLieAlgebra_filippovStd {m : ℕ} (hm : 2 ≤ m) :
    Module.finrank R (derivationLieAlgebra (filippovStd R m)) = (m + 1) * m / 2 := by
  rw [finrank_derivationLieAlgebra_filippovStd_choose R hm, Nat.choose_two_right,
    Nat.add_sub_cancel]

/-- **Local derivation rigidity of `filippovStd R m` (`2 ≤ m`)**: over any characteristic-zero
integral domain `R`, every local derivation of `filippovStd R m` is a global derivation. -/
theorem IsLocalDerivation.mem_derivationLieAlgebra_filippovStd {m : ℕ} (hm : 2 ≤ m)
    {Δ : Module.End R (Fin (m + 1) → R)} (hΔ : IsLocalDerivation (filippovStd R m) Δ) :
    Δ ∈ derivationLieAlgebra (filippovStd R m) :=
  hΔ.mem_derivationLieAlgebra_of_iff_skew_toMatrix (Pi.basisFun R (Fin (m + 1)))
    (mem_derivationLieAlgebra_filippovStd_iff_skew_toMatrix hm)

/-- Over a characteristic-zero integral domain `R` and `2 ≤ m`, `filippovStd R m` admits no proper
local derivations. -/
theorem not_isProperLocalDerivation_filippovStd {m : ℕ} (hm : 2 ≤ m)
    (Δ : Module.End R (Fin (m + 1) → R)) : ¬ IsProperLocalDerivation (filippovStd R m) Δ := by
  rw [isProperLocalDerivation_iff]
  exact fun ⟨hloc, hnot⟩ ↦ hnot (hloc.mem_derivationLieAlgebra_filippovStd hm)

/-- **$2$-local derivation rigidity of `filippovStd R m` (`2 ≤ m`)**: over any characteristic-zero
integral domain `R`, every $2$-local derivation of `filippovStd R m` coincides pointwise with a
unique global derivation. -/
theorem IsTwoLocalDerivation.existsUnique_derivation_filippovStd {m : ℕ} (hm : 2 ≤ m)
    {Δ : (Fin (m + 1) → R) → (Fin (m + 1) → R)}
    (hΔ : IsTwoLocalDerivation (filippovStd R m) Δ) :
    ∃! D : derivationLieAlgebra (filippovStd R m),
      ∀ x : Fin (m + 1) → R, Δ x = (D : Module.End R (Fin (m + 1) → R)) x :=
  hΔ.existsUnique_derivation_of_iff_skew_toMatrix (Pi.basisFun R (Fin (m + 1)))
    (mem_derivationLieAlgebra_filippovStd_iff_skew_toMatrix hm)

end DerivationsCharZero

section RationalBridgeAndSharpness

/-- Bridge to `crossMulRat`: at `m = 2` over `ℚ`, `filippovStd ℚ 2 = crossMulRat`. -/
theorem filippovStd_two_rat_eq_crossMulRat : filippovStd ℚ 2 = crossMulRat := by
  ext x k
  have hdet (y : Fin 3 → ℚ) : Matrix.det (Fin.snoc x y) =
      y 0 * (x 0 1 * x 1 2 - x 0 2 * x 1 1) - y 1 * (x 0 0 * x 1 2 - x 0 2 * x 1 0) +
        y 2 * (x 0 0 * x 1 1 - x 0 1 * x 1 0) := by
    have h0 : (Fin.snoc x y : Fin 3 → Fin 3 → ℚ) 0 = x 0 := rfl
    have h1 : (Fin.snoc x y : Fin 3 → Fin 3 → ℚ) 1 = x 1 := rfl
    have h2 : (Fin.snoc x y : Fin 3 → Fin 3 → ℚ) 2 = y := rfl
    change (Matrix.of (Fin.snoc x y)).det = _
    rw [Matrix.det_fin_three]; simp only [Matrix.of_apply, h0, h1, h2]; ring
  fin_cases k
  · simp [hdet]
  · rw [Fin.mk_one, filippovStd_apply, crossMulRat_apply_one, hdet]
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1)]; ring
  · simp [hdet]

/-- Coordinate formula for `filippovStd R 1` on `R²`: `(-x 0 1, x 0 0)`. -/
theorem filippovStd_one_apply {R : Type*} [CommRing R] (x : Fin 1 → Fin 2 → R) :
    filippovStd R 1 x 0 = -x 0 1 ∧ filippovStd R 1 x 1 = x 0 0 := by
  have h0 (y : Fin 2 → R) : (Fin.snoc x y : Fin 2 → Fin 2 → R) 0 = x 0 := rfl
  have h1 (y : Fin 2 → R) : (Fin.snoc x y : Fin 2 → Fin 2 → R) 1 = y := rfl
  refine ⟨?_, ?_⟩
  · rw [filippovStd_apply]; change (Matrix.of (Fin.snoc x (Pi.single 0 (1 : R)))).det = -x 0 1
    rw [Matrix.det_fin_two]; simp [h0, h1]
  · rw [filippovStd_apply]; change (Matrix.of (Fin.snoc x (Pi.single 1 (1 : R)))).det = x 0 0
    rw [Matrix.det_fin_two]; simp [h0, h1]

/-- **Sharpness at `m = 1`**: `LinearMap.id ∈ derivationLieAlgebra (filippovStd ℚ 1)`, showing that
`2 ≤ m` cannot be dropped in skew-symmetry of `Der_R(R^{m+1}, filippovStd R m)`. -/
theorem id_mem_derivationLieAlgebra_filippovStd_one :
    (LinearMap.id : Module.End ℚ (Fin 2 → ℚ)) ∈ derivationLieAlgebra (filippovStd ℚ 1) := by
  rw [mem_derivationLieAlgebra_filippovStd_iff_add_transpose, LinearMap.toMatrix_id]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.trace, two_smul]

/-- **Failure of zero-diagonal skew-symmetry at `m = 1`**: the matrix `1 : Matrix (Fin 2) (Fin 2) ℚ`
of `LinearMap.id ∈ derivationLieAlgebra (filippovStd ℚ 1)` has nonzero diagonal and `1 + 1ᵀ ≠ 0`. -/
theorem toMatrix_id_filippovStd_one_not_skew :
    LinearMap.toMatrix (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 2))
        (LinearMap.id : Module.End ℚ (Fin 2 → ℚ)) = (1 : Matrix (Fin 2) (Fin 2) ℚ) ∧
      (1 : Matrix (Fin 2) (Fin 2) ℚ) 0 0 ≠ 0 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℚ) + (1 : Matrix (Fin 2) (Fin 2) ℚ)ᵀ ≠ 0 := by
  refine ⟨LinearMap.toMatrix_id _, by simp, fun h ↦ ?_⟩
  have h00 := congrFun (congrFun h 0) 0; norm_num at h00

end RationalBridgeAndSharpness
end PaperLib.MultilinearMap
