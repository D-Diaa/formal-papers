module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.Triangular
public import PaperLib.Meta.Megatheorem
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Spectrum.Prime.RingHom

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Affine Plane Cancellation and Bonnet–Miyanishi–Kambayashi Quotient Surjectivity

This module formalizes the Fujita–Miyanishi–Sugie–Russell–Kambayashi Affine Plane Cancellation
Theorem (`PaperLib.Algebra.nonempty_algEquiv_mvPolynomial_fin_two_of_mvPolynomial`) over perfect
fields and the Bonnet–Miyanishi–Kambayashi Quotient Surjectivity Theorem
(`PaperLib.AffineSurfaceFibration.exists_algEquiv_kerSubalgebra_and_surjective_comap`) over
characteristic-zero fields as canonical `PaperLib` megatheorems, alongside the bivariate polynomial
kernel predicate (`PaperLib.Derivation.HasBivariatePolynomialKernel`), base-case witnesses,
sharpness counterexamples, and unconditional `@[megatheorem_corollary]` consequences including
Miyanishi's Threefold Kernel Theorem
(`PaperLib.Derivation.hasBivariatePolynomialKernel_of_isLocallyNilpotent`).

Under standard Lean axioms, results establish conjugation invariance and the algebraically
independent two-generator characterization of `PaperLib.Derivation.HasBivariatePolynomialKernel`,
base-case witnesses for `pderiv 0`, the non-slice scaled derivation `X 1 • pderiv 0`, `m = 0`, and
`A = k[X_0, X_1]`, sharp counterexamples for the zero derivation, the dimension mismatch
`A = k[X_0]`, the general characteristic-`p` Frobenius obstruction for `pderiv 0`, the
non-locally-nilpotent Euler derivation `X 0 • pderiv 0 + X 1 • pderiv 1 + X 2 • pderiv 2`, and the
non-surjective bivariate embedding `k[X_0, X_0 * X_1 - 1] ↪ k[X_0, X_1, X_2]`, the
characteristic-zero derivation-transport reduction from `A[T] ≃ₐ[k] k[X_0, X_1, X_2]` to a
locally nilpotent derivation with slice and kernel `A`, the slice polynomial equivalence, and the
four-way equivalence (`List.TFAE`) between `D.plinthIdeal = ⊤`, existence of a slice `D s = 1`,
irreducibility of coordinate rank `1`, and automorphism conjugacy to `pderiv 0`. Unconditional
`@[megatheorem_corollary]` consequences deduce univariate `𝔸^2`-cancellation, Miyanishi's threefold
kernel theorem, two-generator kernels, slice bivariate kernels, the unconditional slice-vs-rank-one
`TFAE`, and the rank lower bound `2 ≤ D.rank` for slice-free irreducible locally nilpotent
derivations in characteristic zero.

## Main declarations

- `PaperLib.Derivation.HasBivariatePolynomialKernel`,
  `PaperLib.Derivation.hasBivariatePolynomialKernel_def`,
  `PaperLib.Derivation.hasBivariatePolynomialKernel_iff`: bivariate polynomial kernel predicate
  (under standard Lean axioms).
- `PaperLib.Derivation.hasBivariatePolynomialKernel_conjAlgEquiv_iff`,
  `PaperLib.Derivation.hasBivariatePolynomialKernel_iff_exists_algebraicIndependent`: conjugation
  invariance and algebraically independent two-generator characterization.
- `PaperLib.Derivation.hasBivariatePolynomialKernel_pderiv_zero`,
  `PaperLib.Derivation.hasBivariatePolynomialKernel_X_one_smul_pderiv_zero`,
  `PaperLib.Derivation.not_hasBivariatePolynomialKernel_zero`,
  `PaperLib.Derivation.not_hasBivariatePolynomialKernel_pderiv_zero_of_charP`,
  `PaperLib.Derivation.ne_zero_pderiv_zero_zmod_two`,
  `PaperLib.Derivation.isLocallyNilpotent_pderiv_zero_zmod_two`,
  `PaperLib.Derivation.not_hasBivariatePolynomialKernel_pderiv_zero_zmod_two`,
  `PaperLib.Derivation.not_hasBivariatePolynomialKernel_euler`,
  `PaperLib.Derivation.exists_nontrivial_hasBivariatePolynomialKernel`,
  `PaperLib.Derivation.exists_nontrivial_not_hasBivariatePolynomialKernel`,
  `PaperLib.AffineSurfaceFibration.exists_algEquiv_kerSubalgebra_and_surjective_comap_pderiv_zero`,
  `PaperLib.AffineSurfaceFibration.exists_injective_mvPolynomial_fin_two_not_surjective_comap`:
  proved in Lean with standard axioms, base-case witnesses, characteristic-`p`, Euler, and
  surjectivity sharpness counterexamples, and `[Nontrivial]` witnesses.
- `PaperLib.Algebra.nonempty_algEquiv_mvPolynomial_fin_two_of_fin_zero`,
  `PaperLib.Algebra.nonempty_algEquiv_mvPolynomial_fin_two_self`,
  `PaperLib.Algebra.not_nonempty_algEquiv_mvPolynomial_fin_two_of_fin_one`,
  `PaperLib.Algebra.exists_derivation_kerSubalgebra_algEquiv_of_polynomial`,
  `PaperLib.Derivation.exists_algEquiv_polynomial_kerSubalgebra_of_exists_apply_eq_one`,
  `PaperLib.Derivation.slice_rank_one_tfae`: base cases, dimension-match sharpness,
  derivation-transport bridge, slice polynomial algebra isomorphism, and slice/rank-one four-way
  equivalence under standard Lean axioms.
- `PaperLib.Algebra.nonempty_algEquiv_mvPolynomial_fin_two_of_mvPolynomial`,
  `PaperLib.AffineSurfaceFibration.exists_algEquiv_kerSubalgebra_and_surjective_comap`: canonical
  `megatheorem`s for Fujita–Miyanishi–Sugie–Russell–Kambayashi Affine Plane Cancellation and
  Bonnet–Miyanishi–Kambayashi Quotient Surjectivity.
- `PaperLib.Algebra.nonempty_algEquiv_mvPolynomial_fin_two_of_polynomial`,
  `PaperLib.Derivation.hasBivariatePolynomialKernel_of_isLocallyNilpotent`,
  `PaperLib.Derivation.exists_algebraicIndependent_kerSubalgebra_eq_adjoin`,
  `PaperLib.Derivation.hasBivariatePolynomialKernel_of_exists_apply_eq_one`,
  `PaperLib.Derivation.slice_rank_one_tfae_of_isLocallyNilpotent`,
  `PaperLib.Derivation.two_le_rank_of_plinthIdeal_ne_top`: `@[megatheorem_corollary]` consequences.

## References

- P. Bonnet, *Surjectivity of quotient maps for algebraic $(\mathbb{C}, +)$-actions and polynomial
  maps with contractible fibers*, Transformation Groups 7 (2002), no. 1, 3–14, Theorem 1.2
  (DOI: `10.1007/BF01253462`, MR1888473, Zbl 1013.14017).
- M. Miyanishi, *Normal affine subalgebras of a polynomial ring*, in *Algebraic and Topological
  Theories*, Kinokuniya, Tokyo, 1985, 37–51 (MR1102251, Zbl 0614.13012).
- T. Kambayashi, *On the absence of nontrivial separable forms of the affine plane*, J. Algebra 35
  (1975), 449–456 (DOI: `10.1016/0021-8693(75)90058-7`, MR0379504, Zbl 0311.14015).
- T. Fujita, *On Zariski problem*, Proc. Japan Acad. Ser. A 55 (1979), 106–110
  (DOI: `10.3792/pjaa.55.106`).
- M. Miyanishi and T. Sugie, *Affine surfaces containing cylinderlike open sets*, J. Math. Kyoto
  Univ. 20 (1980), 11–42 (DOI: `10.1215/kjm/1250522319`).
- P. Russell, *On affine-ruled rational surfaces*, Math. Ann. 255 (1981), 287–302
  (DOI: `10.1007/bf01450704`).
- G. Freudenburg, *Algebraic Theory of Locally Nilpotent Derivations*, 2nd ed., Springer, 2017,
  Section 5.2 (DOI: `10.1007/978-3-662-55350-3`).
-/

public section

universe u v

/-! ### 1. Bivariate polynomial kernels -/

section

open Derivation

namespace PaperLib.Derivation

/-- Over any commutative semiring `k`, a `k`-derivation `D` on `k[X_0, X_1, X_2]` has a *bivariate
polynomial kernel* if `k[X_0, X_1] ≃ₐ[k] D.kerSubalgebra`. -/
@[expose]
def HasBivariatePolynomialKernel {k : Type*} [CommSemiring k]
    (D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)) : Prop :=
  Nonempty (MvPolynomial (Fin 2) k ≃ₐ[k] D.kerSubalgebra)

/-- Definitional unfolding of `PaperLib.Derivation.HasBivariatePolynomialKernel`. -/
theorem hasBivariatePolynomialKernel_def {k : Type*} [CommSemiring k]
    (D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)) :
    HasBivariatePolynomialKernel D = Nonempty (MvPolynomial (Fin 2) k ≃ₐ[k] D.kerSubalgebra) :=
  rfl

@[simp, grind =]
theorem hasBivariatePolynomialKernel_iff {k : Type*} [CommSemiring k]
    (D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)) :
    HasBivariatePolynomialKernel D ↔ Nonempty (MvPolynomial (Fin 2) k ≃ₐ[k] D.kerSubalgebra) :=
  Iff.rfl

/-! ### 2. Conjugation invariance and two-generator characterization -/

/-- Over any commutative semiring `k`, `PaperLib.Derivation.HasBivariatePolynomialKernel` is
invariant under conjugation by `k`-algebra automorphisms of `k[X_0, X_1, X_2]`. -/
theorem hasBivariatePolynomialKernel_conjAlgEquiv_iff {k : Type*} [CommSemiring k]
    (D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k))
    (σ : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k) :
    HasBivariatePolynomialKernel (D.conjAlgEquiv σ) ↔ HasBivariatePolynomialKernel D := by
  rw [hasBivariatePolynomialKernel_iff, hasBivariatePolynomialKernel_iff]
  exact ⟨fun ⟨φ⟩ ↦ ⟨φ.trans (D.kerSubalgebraAlgEquiv σ).symm⟩,
    fun ⟨φ⟩ ↦ ⟨φ.trans (D.kerSubalgebraAlgEquiv σ)⟩⟩

private theorem range_fin_two_eq_pair {α : Type*} (f g : α) :
    Set.range ![f, g] = ({f, g} : Set α) := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> [left; right] <;> exact hi.symm,
    fun hx ↦ hx.elim (fun h ↦ ⟨0, h.symm⟩) (fun h ↦ ⟨1, h.symm⟩)⟩

/-- Over any commutative ring `k` (in particular over any field `k`), a `k`-derivation `D` on
`k[X_0, X_1, X_2]` has a bivariate polynomial kernel if and only if `D.kerSubalgebra = k[f, g]` for
two polynomials `f, g ∈ k[X_0, X_1, X_2]` that are algebraically independent over `k`. -/
theorem hasBivariatePolynomialKernel_iff_exists_algebraicIndependent {k : Type*} [CommRing k]
    (D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)) :
    HasBivariatePolynomialKernel D ↔
      ∃ f g : MvPolynomial (Fin 3) k,
        AlgebraicIndependent k ![f, g] ∧ D.kerSubalgebra = Algebra.adjoin k {f, g} := by
  rw [hasBivariatePolynomialKernel_iff]
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun ⟨f, g, hind, hker⟩ ↦
    ⟨hind.aevalEquiv.trans
      (Subalgebra.equivOfEq _ _ ((range_fin_two_eq_pair f g).symm ▸ hker.symm))⟩⟩
  let ψ : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 3) k :=
    D.kerSubalgebra.val.comp φ.toAlgHom
  let x : Fin 2 → MvPolynomial (Fin 3) k := ψ ∘ MvPolynomial.X
  have hind : AlgebraicIndependent k x :=
    (MvPolynomial.algebraicIndependent_X (Fin 2) k).map' (Subtype.val_injective.comp φ.injective)
  have hx_eq : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  refine ⟨x 0, x 1, hx_eq ▸ hind, ?_⟩
  rw [← range_fin_two_eq_pair, ← hx_eq]
  have hmap : Algebra.adjoin k (Set.range x) =
      (⊤ : Subalgebra k (MvPolynomial (Fin 2) k)).map ψ := by
    rw [← MvPolynomial.adjoin_range_X, AlgHom.map_adjoin, ← Set.range_comp]
  rw [hmap]
  ext p
  simp only [Subalgebra.mem_map, Algebra.mem_top, true_and, ψ, AlgHom.coe_comp,
    Function.comp_apply, Subalgebra.coe_val]
  exact ⟨fun hp ↦ ⟨φ.symm ⟨p, hp⟩, congr_arg Subtype.val (φ.apply_symm_apply ⟨p, hp⟩)⟩,
    fun ⟨q, hq⟩ ↦ hq ▸ (φ q).2⟩

/-! ### 3. Unconditional base cases and sharpness counterexamples for Miyanishi's theorem -/

/-- Over any characteristic-zero integral domain `R` (in particular over any characteristic-zero
field), the formal partial derivative `MvPolynomial.pderiv 0` on `R[X_0, X_1, X_2]` unconditionally
has a bivariate polynomial kernel. -/
theorem hasBivariatePolynomialKernel_pderiv_zero {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] :
    HasBivariatePolynomialKernel
      (MvPolynomial.pderiv (0 : Fin 3) :
        Derivation R (MvPolynomial (Fin 3) R) (MvPolynomial (Fin 3) R)) := by
  rw [hasBivariatePolynomialKernel_iff_exists_algebraicIndependent]
  refine ⟨MvPolynomial.X 1, MvPolynomial.X 2, ?_, ?_⟩
  · have hfn : (![MvPolynomial.X (1 : Fin 3), MvPolynomial.X 2] :
        Fin 2 → MvPolynomial (Fin 3) R) =
        (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) R) ∘ Fin.succ := by
      ext i; fin_cases i <;> rfl
    rw [hfn]
    exact (MvPolynomial.algebraicIndependent_X (Fin 3) R).comp Fin.succ (Fin.succ_injective 2)
  · rw [MvPolynomial.kerSubalgebra_pderiv_zero_eq_adjoin_range_succ]
    congr 1
    ext p
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨j, hj⟩ ↦ by fin_cases j <;> [left; right] <;> exact hj.symm,
      fun hp ↦ hp.elim (fun h ↦ ⟨0, h.symm⟩) (fun h ↦ ⟨1, h.symm⟩)⟩

/-- Over any characteristic-zero integral domain `R`, the scaled derivation `X_1 ∂_0` on
`R[X_0, X_1, X_2]` is nonzero, locally nilpotent, admits no slice (`plinthIdeal ≠ ⊤`), and
unconditionally has a bivariate polynomial kernel. -/
theorem hasBivariatePolynomialKernel_X_one_smul_pderiv_zero {R : Type*} [CommRing R]
    [IsDomain R] [CharZero R] :
    let D : Derivation R (MvPolynomial (Fin 3) R) (MvPolynomial (Fin 3) R) :=
      (MvPolynomial.X 1 : MvPolynomial (Fin 3) R) • MvPolynomial.pderiv 0
    D ≠ 0 ∧ D.IsLocallyNilpotent ∧ D.plinthIdeal ≠ ⊤ ∧ HasBivariatePolynomialKernel D := by
  let D : Derivation R (MvPolynomial (Fin 3) R) (MvPolynomial (Fin 3) R) :=
    (MvPolynomial.X 1 : MvPolynomial (Fin 3) R) • MvPolynomial.pderiv 0
  have hD_ne : D ≠ 0 := by
    intro h0
    have h1 := DFunLike.congr_fun h0 (MvPolynomial.X 0)
    simp [D] at h1
  have hD_lnp : D.IsLocallyNilpotent := by
    refine (smul_isLocallyNilpotent_iff _ (MvPolynomial.X_ne_zero 1)).mpr
      ⟨?_, isLocallyNilpotent_pderiv R (0 : Fin 3)⟩
    rw [mem_kerSubalgebra_iff, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0)]
  have hD_pl : D.plinthIdeal ≠ ⊤ := by
    rw [ne_eq, D.plinthIdeal_eq_top_iff]
    rintro ⟨s, hs⟩
    have hdiv : (MvPolynomial.X 1 : MvPolynomial (Fin 3) R) ∣ 1 :=
      ⟨MvPolynomial.pderiv 0 s, hs.symm⟩
    have hu0 : IsUnit ((MvPolynomial.aeval (0 : Fin 3 → R)) (MvPolynomial.X 1)) :=
      (isUnit_of_dvd_one hdiv).map (MvPolynomial.aeval (0 : Fin 3 → R)).toRingHom
    simp at hu0
  have hker_eq : D.kerSubalgebra =
      (MvPolynomial.pderiv (0 : Fin 3) :
        Derivation R (MvPolynomial (Fin 3) R) (MvPolynomial (Fin 3) R)).kerSubalgebra := by
    ext p
    simp only [mem_kerSubalgebra_iff, D, smul_apply, smul_eq_mul, mul_eq_zero,
      MvPolynomial.X_ne_zero, false_or]
  have hbiv : HasBivariatePolynomialKernel D := by
    obtain ⟨φ⟩ := hasBivariatePolynomialKernel_pderiv_zero (R := R)
    exact ⟨φ.trans (Subalgebra.equivOfEq _ _ hker_eq.symm)⟩
  exact ⟨hD_ne, hD_lnp, hD_pl, hbiv⟩

/-- Over any integral domain `R` (in particular over any field), the zero derivation on
`R[X_0, X_1, X_2]` does not have a bivariate polynomial kernel. -/
theorem not_hasBivariatePolynomialKernel_zero {R : Type*} [CommRing R] [IsDomain R] :
    ¬ HasBivariatePolynomialKernel
      (0 : Derivation R (MvPolynomial (Fin 3) R) (MvPolynomial (Fin 3) R)) := by
  rintro ⟨φ⟩
  have htr := ((φ.trans (Subalgebra.equivOfEq _ _ kerSubalgebra_zero)).trans
    Subalgebra.topEquiv).trdeg_eq
  rw [MvPolynomial.trdeg_of_isDomain, MvPolynomial.trdeg_of_isDomain] at htr
  simp only [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast] at htr
  norm_cast at htr

/-- For any prime `p` and any field `k` of characteristic `p`, the formal partial derivative
`MvPolynomial.pderiv 0` on `k[X_0, X_1, X_2]` is nonzero and locally nilpotent yet does *not* have
a bivariate polynomial kernel, witnessing sharpness of the characteristic-zero hypothesis in
Miyanishi's Threefold Kernel Theorem. -/
theorem not_hasBivariatePolynomialKernel_pderiv_zero_of_charP
    (p : ℕ) [Fact p.Prime] {k : Type*} [Field k] [CharP k p] :
    let D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k) := MvPolynomial.pderiv 0
    D ≠ 0 ∧ D.IsLocallyNilpotent ∧ ¬ HasBivariatePolynomialKernel D := by
  let D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k) := MvPolynomial.pderiv 0
  have hD_ne : D ≠ 0 := by
    intro h0
    have h1 := DFunLike.congr_fun h0 (MvPolynomial.X 0)
    simp [D] at h1
  refine ⟨hD_ne, isLocallyNilpotent_pderiv k (0 : Fin 3), fun ⟨φ⟩ ↦ ?_⟩
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hX0_pow : (MvPolynomial.X 0 ^ p : MvPolynomial (Fin 3) k) ∈ D.kerSubalgebra := by
    rw [mem_kerSubalgebra_iff]
    change MvPolynomial.pderiv 0 (MvPolynomial.X 0 ^ p) = 0
    rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one]
    have hp0 : (p : MvPolynomial (Fin 3) k) = 0 := by
      have hc := _root_.map_natCast (MvPolynomial.C : k →+* MvPolynomial (Fin 3) k) p
      rw [CharP.cast_eq_zero k p, map_zero] at hc
      exact hc.symm
    rw [hp0, zero_mul]
  have hX1 : (MvPolynomial.X 1 : MvPolynomial (Fin 3) k) ∈ D.kerSubalgebra := by
    rw [mem_kerSubalgebra_iff]
    exact MvPolynomial.pderiv_X_of_ne (by decide)
  have hX2 : (MvPolynomial.X 2 : MvPolynomial (Fin 3) k) ∈ D.kerSubalgebra := by
    rw [mem_kerSubalgebra_iff]
    exact MvPolynomial.pderiv_X_of_ne (by decide)
  let v : Fin 3 → D.kerSubalgebra :=
    ![⟨MvPolynomial.X 0 ^ p, hX0_pow⟩, ⟨MvPolynomial.X 1, hX1⟩, ⟨MvPolynomial.X 2, hX2⟩]
  let w : Fin 3 → MvPolynomial (Fin 3) k :=
    ![MvPolynomial.X 0 ^ p, MvPolynomial.X 1, MvPolynomial.X 2]
  have hv_coe : D.kerSubalgebra.val ∘ v = w := by ext i; fin_cases i <;> rfl
  have hind_ambient : AlgebraicIndependent k w := by
    rw [algebraicIndependent_iff]
    intro q hq
    let mulP : (Fin 3 →₀ ℕ) → (Fin 3 →₀ ℕ) := fun d ↦ d.update 0 (p * d 0)
    have hmulP_inj : Function.Injective mulP := fun d₁ d₂ h ↦ by
      ext i
      fin_cases i <;> dsimp only
      · have h0 := DFunLike.congr_fun h 0
        simp only [mulP, Finsupp.coe_update, Function.update_self] at h0
        exact Nat.eq_of_mul_eq_mul_left hp_pos h0
      · simpa [mulP] using DFunLike.congr_fun h 1
      · simpa [mulP] using DFunLike.congr_fun h 2
    have haeval_mon : ∀ (d : Fin 3 →₀ ℕ) (r : k),
        MvPolynomial.aeval w (MvPolynomial.monomial d r) = MvPolynomial.monomial (mulP d) r := by
      intro d r
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
        Fin.prod_univ_three]
      change MvPolynomial.C r * ((MvPolynomial.X 0 ^ p) ^ d 0 * MvPolynomial.X 1 ^ d 1 *
          MvPolynomial.X 2 ^ d 2) = MvPolynomial.monomial (mulP d) r
      rw [← pow_mul, MvPolynomial.monomial_eq,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
        Fin.prod_univ_three]
      simp [mulP]
    ext d
    change q.coeff d = 0
    have hsum : MvPolynomial.aeval w q =
        ∑ m ∈ q.support, MvPolynomial.monomial (mulP m) (q.coeff m) := by
      conv_lhs => rw [q.as_sum]
      rw [map_sum]
      exact Finset.sum_congr rfl fun m _ ↦ haeval_mon m (q.coeff m)
    have hcoeff0 : (MvPolynomial.aeval w q).coeff (mulP d) = 0 := by
      change (MvPolynomial.aeval w q).coeff (mulP d) =
        (0 : MvPolynomial (Fin 3) k).coeff (mulP d)
      rw [hq]
    rw [hsum, MvPolynomial.coeff_sum] at hcoeff0
    by_cases hd : d ∈ q.support
    · rw [Finset.sum_eq_single d] at hcoeff0
      · simpa using hcoeff0
      · intro m _ hmd
        rw [MvPolynomial.coeff_monomial, ite_eq_right (fun h ↦ hmd (hmulP_inj h))]
      · exact fun hnot ↦ False.elim (hnot hd)
    · exact MvPolynomial.notMem_support_iff.mp hd
  have hind_ker : AlgebraicIndependent k v :=
    (AlgHom.algebraicIndependent_iff D.kerSubalgebra.val Subtype.val_injective).mp
      (hv_coe.symm ▸ hind_ambient)
  have hind_fin2 : AlgebraicIndependent k (φ.symm.toAlgHom ∘ v) :=
    hind_ker.map' φ.symm.injective
  have hle := hind_fin2.lift_cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain] at hle
  simp only [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast] at hle
  exact absurd (Nat.cast_le.mp hle) (by decide)

/-- Over `𝔽_2` (`ZMod 2`), the partial derivative `MvPolynomial.pderiv 0` on `𝔽_2[X_0, X_1, X_2]` is
nonzero. -/
theorem ne_zero_pderiv_zero_zmod_two :
    (MvPolynomial.pderiv (0 : Fin 3) :
      Derivation (ZMod 2) (MvPolynomial (Fin 3) (ZMod 2))
        (MvPolynomial (Fin 3) (ZMod 2))) ≠ 0 :=
  (not_hasBivariatePolynomialKernel_pderiv_zero_of_charP 2 (k := ZMod 2)).1

/-- Over `𝔽_2` (`ZMod 2`), the partial derivative `MvPolynomial.pderiv 0` on `𝔽_2[X_0, X_1, X_2]` is
locally nilpotent. -/
theorem isLocallyNilpotent_pderiv_zero_zmod_two :
    (MvPolynomial.pderiv (0 : Fin 3) :
      Derivation (ZMod 2) (MvPolynomial (Fin 3) (ZMod 2))
        (MvPolynomial (Fin 3) (ZMod 2))).IsLocallyNilpotent :=
  isLocallyNilpotent_pderiv (ZMod 2) (0 : Fin 3)

/-- Over `𝔽_2` (`ZMod 2`), the nonzero locally nilpotent derivation `MvPolynomial.pderiv 0` on
`𝔽_2[X_0, X_1, X_2]` does *not* have a bivariate polynomial kernel, witnessing sharpness of the
characteristic-zero hypothesis in Miyanishi's Threefold Kernel Theorem. -/
theorem not_hasBivariatePolynomialKernel_pderiv_zero_zmod_two :
    ¬ HasBivariatePolynomialKernel
      (MvPolynomial.pderiv (0 : Fin 3) :
        Derivation (ZMod 2) (MvPolynomial (Fin 3) (ZMod 2))
          (MvPolynomial (Fin 3) (ZMod 2))) :=
  (not_hasBivariatePolynomialKernel_pderiv_zero_of_charP 2 (k := ZMod 2)).2.2

/-- On `ℚ[X_0, X_1, X_2]`, the Euler derivation `X_0 ∂_0 + X_1 ∂_1 + X_2 ∂_2` is nonzero, is not
locally nilpotent, and does not have a bivariate polynomial kernel (its kernel is `ℚ`), witnessing
sharpness of the local nilpotency hypothesis in Miyanishi's Threefold Kernel Theorem. -/
theorem not_hasBivariatePolynomialKernel_euler :
    let E : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) :=
      (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) • MvPolynomial.pderiv 0 +
        (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℚ) • MvPolynomial.pderiv 1 +
        (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℚ) • MvPolynomial.pderiv 2
    E ≠ 0 ∧ ¬ E.IsLocallyNilpotent ∧ ¬ HasBivariatePolynomialKernel E := by
  let E : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) :=
    (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) • MvPolynomial.pderiv 0 +
      (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℚ) • MvPolynomial.pderiv 1 +
      (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℚ) • MvPolynomial.pderiv 2
  have hE_X0 : E (MvPolynomial.X 0) = MvPolynomial.X 0 := by
    simp [E]
  have hE_ne : E ≠ 0 := by
    intro h0
    have h1 := DFunLike.congr_fun h0 (MvPolynomial.X 0)
    rw [hE_X0, zero_apply] at h1
    exact MvPolynomial.X_ne_zero 0 h1
  have hE_iter : ∀ n : ℕ, (⇑E)^[n] (MvPolynomial.X 0) = MvPolynomial.X 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hE_X0]
  have hE_not_lnp : ¬ E.IsLocallyNilpotent := by
    intro hlnp
    obtain ⟨n, hn⟩ := hlnp (MvPolynomial.X 0)
    rw [hE_iter n] at hn
    exact MvPolynomial.X_ne_zero 0 hn
  have hE_not_biv : ¬ HasBivariatePolynomialKernel E := by
    rintro ⟨φ⟩
    have hker_const : ∀ q ∈ E.kerSubalgebra, q = MvPolynomial.C (q.coeff 0) := by
      intro q hq
      have hEq : E q = 0 := (E.mem_kerSubalgebra_iff q).mp hq
      ext d
      by_cases hd0 : d = 0
      · subst hd0; simp
      · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hd0)]
        have hsum : E q =
            ∑ m ∈ q.support,
              ((m 0 + m 1 + m 2 : ℕ) : ℚ) • MvPolynomial.monomial m (q.coeff m) := by
          conv_lhs => rw [q.as_sum]
          rw [map_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [E, add_apply, smul_apply, smul_eq_mul, MvPolynomial.X_mul_pderiv_monomial,
            Nat.cast_add, add_smul, Nat.cast_smul_eq_nsmul ℚ]
        have hcoeff0 : (E q).coeff d = 0 := by simp [hEq]
        rw [hsum, MvPolynomial.coeff_sum] at hcoeff0
        have hsingle : (∑ m ∈ q.support,
              (((m 0 + m 1 + m 2 : ℕ) : ℚ) • MvPolynomial.monomial m (q.coeff m)).coeff d) =
            ((d 0 + d 1 + d 2 : ℕ) : ℚ) * q.coeff d := by
          by_cases hmem : d ∈ q.support
          · rw [Finset.sum_eq_single d]
            · simp
            · intro m _ hmd
              rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, ite_eq_right hmd, smul_zero]
            · exact fun hnot ↦ False.elim (hnot hmem)
          · rw [MvPolynomial.notMem_support_iff.mp hmem, mul_zero]
            refine Finset.sum_eq_zero fun m hm ↦ ?_
            rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
              ite_eq_right (fun h : m = d ↦ hmem (h ▸ hm)), smul_zero]
        rw [hsingle] at hcoeff0
        have hd_pos : d 0 + d 1 + d 2 ≠ 0 :=
          fun h0 ↦ hd0 (by ext i; fin_cases i <;> simp <;> omega)
        exact (mul_eq_zero.mp hcoeff0).resolve_left (Nat.cast_ne_zero.mpr hd_pos)
    let r : ℚ := (φ (MvPolynomial.X 0)).1.coeff 0
    have hEq_val : (φ (MvPolynomial.X 0)).1 = (φ (MvPolynomial.C r)).1 := by
      have hC : (φ (MvPolynomial.C r)).1 = MvPolynomial.C r := by
        simpa [MvPolynomial.algebraMap_eq] using congr_arg Subtype.val (φ.commutes r)
      rw [hC]
      exact hker_const (φ (MvPolynomial.X 0)).1 (φ (MvPolynomial.X 0)).2
    have hX0_C : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C r :=
      φ.injective (Subtype.ext hEq_val)
    have hc := congr_arg (fun p : MvPolynomial (Fin 2) ℚ ↦ p.coeff (Finsupp.single 0 1)) hX0_C
    rw [MvPolynomial.coeff_X, MvPolynomial.coeff_C, ite_eq_left rfl,
      ite_eq_right (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero))] at hc
    exact one_ne_zero hc
  exact ⟨hE_ne, hE_not_lnp, hE_not_biv⟩

/-- Non-degenerate positive witness for `PaperLib.Derivation.HasBivariatePolynomialKernel` over a
nontrivial field (`ℚ[X_0, X_1, X_2]` with `MvPolynomial.pderiv 0`). -/
theorem exists_nontrivial_hasBivariatePolynomialKernel :
    ∃ (k : Type) (_ : Field k) (_ : Nontrivial k)
      (D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)),
      D ≠ 0 ∧ D.IsLocallyNilpotent ∧ HasBivariatePolynomialKernel D := by
  refine ⟨ℚ, inferInstance, inferInstance, MvPolynomial.pderiv 0, ?_,
    isLocallyNilpotent_pderiv ℚ 0, hasBivariatePolynomialKernel_pderiv_zero⟩
  intro h0
  have h1 := DFunLike.congr_fun h0 (MvPolynomial.X 0)
  simp at h1

/-- Non-degenerate negative witness for `PaperLib.Derivation.HasBivariatePolynomialKernel` among
nonzero locally nilpotent derivations over a nontrivial field (`𝔽_2[X_0, X_1, X_2]` with
`MvPolynomial.pderiv 0`). -/
theorem exists_nontrivial_not_hasBivariatePolynomialKernel :
    ∃ (k : Type) (_ : Field k) (_ : Nontrivial k)
      (D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)),
      D ≠ 0 ∧ D.IsLocallyNilpotent ∧ ¬ HasBivariatePolynomialKernel D :=
  ⟨ZMod 2, inferInstance, inferInstance, MvPolynomial.pderiv 0,
    ne_zero_pderiv_zero_zmod_two, isLocallyNilpotent_pderiv_zero_zmod_two,
    not_hasBivariatePolynomialKernel_pderiv_zero_zmod_two⟩

end PaperLib.Derivation

end

/-! ### 4. Unconditional base cases, sharpness, and affine plane cancellation bridges -/

namespace PaperLib.Algebra

private noncomputable def mvPolynomialMvPolynomialAlgEquiv (k : Type*) [CommSemiring k] (m n : ℕ) :
    MvPolynomial (Fin m) (MvPolynomial (Fin n) k) ≃ₐ[k] MvPolynomial (Fin (m + n)) k :=
  (MvPolynomial.sumAlgEquiv k (Fin m) (Fin n)).symm.trans
    (MvPolynomial.renameEquiv k finSumFinEquiv)

/-- At `m = 0`, `A[∅] ≃ₐ[k] k[X_0, X_1]` unconditionally implies `A ≃ₐ[k] k[X_0, X_1]` over any
commutative semiring `k`. -/
theorem nonempty_algEquiv_mvPolynomial_fin_two_of_fin_zero {k A : Type*} [CommSemiring k]
    [CommSemiring A] [Algebra k A]
    (h : Nonempty (MvPolynomial (Fin 0) A ≃ₐ[k] MvPolynomial (Fin 2) k)) :
    Nonempty (A ≃ₐ[k] MvPolynomial (Fin 2) k) := by
  rcases h with ⟨e⟩
  exact ⟨((MvPolynomial.isEmptyAlgEquiv A (Fin 0)).restrictScalars k).symm.trans e⟩

/-- Over any commutative semiring `k` and any `m : ℕ`, the bivariate polynomial algebra
`k[X_0, X_1]` itself satisfies the `m`-variable affine plane cancellation hypothesis and
conclusion. -/
theorem nonempty_algEquiv_mvPolynomial_fin_two_self {k : Type*} [CommSemiring k] (m : ℕ) :
    Nonempty (MvPolynomial (Fin m) (MvPolynomial (Fin 2) k) ≃ₐ[k]
      MvPolynomial (Fin (m + 2)) k) ∧
    Nonempty (MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k) :=
  ⟨⟨mvPolynomialMvPolynomialAlgEquiv k m 2⟩, ⟨AlgEquiv.refl⟩⟩

/-- Over any field `k` and any `m : ℕ`, `A := k[X_0]` satisfies
`A[T_0, ..., T_{m-1}] ≃ₐ[k] k[X_0, ..., X_m]` yet is not isomorphic to `k[X_0, X_1]`, witnessing
sharpness of the dimension match `m + 2` in affine plane cancellation. -/
theorem not_nonempty_algEquiv_mvPolynomial_fin_two_of_fin_one {k : Type*} [Field k] (m : ℕ) :
    Nonempty (MvPolynomial (Fin m) (MvPolynomial (Fin 1) k) ≃ₐ[k]
      MvPolynomial (Fin (m + 1)) k) ∧
    ¬ Nonempty (MvPolynomial (Fin 1) k ≃ₐ[k] MvPolynomial (Fin 2) k) := by
  refine ⟨⟨mvPolynomialMvPolynomialAlgEquiv k m 1⟩, fun ⟨e⟩ ↦ ?_⟩
  have htr := e.trdeg_eq
  rw [MvPolynomial.trdeg_of_isDomain, MvPolynomial.trdeg_of_isDomain] at htr
  simp only [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast] at htr
  norm_cast at htr

/-- Over any characteristic-zero field `k` and commutative `k`-algebra `A`, any `k`-algebra
isomorphism `Polynomial A ≃ₐ[k] k[X_0, X_1, X_2]` induces a nonzero locally nilpotent `k`-derivation
`D` on `k[X_0, X_1, X_2]` admitting a slice `D s = 1` with `A ≃ₐ[k] D.kerSubalgebra`. -/
theorem exists_derivation_kerSubalgebra_algEquiv_of_polynomial
    {k : Type u} [Field k] [CharZero k] {A : Type v} [CommRing A] [Algebra k A]
    (h : Nonempty (Polynomial A ≃ₐ[k] MvPolynomial (Fin 3) k)) :
    ∃ D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k),
      D ≠ 0 ∧ D.IsLocallyNilpotent ∧ (∃ s : MvPolynomial (Fin 3) k, D s = 1) ∧
        Nonempty (A ≃ₐ[k] D.kerSubalgebra) := by
  rcases h with ⟨e⟩
  let dA : Derivation k (Polynomial A) (Polynomial A) :=
    Polynomial.derivative'.restrictScalars k
  have hdA_X : dA Polynomial.X = 1 := Polynomial.derivative_X
  have hdA_lnp : dA.IsLocallyNilpotent := by
    rw [Derivation.isLocallyNilpotent_iff]
    intro P
    refine Polynomial.induction_on' P
      (fun p q ⟨n, hn⟩ ⟨m, hm⟩ ↦ (dA.locallyNilpotentSubalgebra).add_mem ⟨n, hn⟩ ⟨m, hm⟩)
      (fun m a ↦ ⟨m + 1, ?_⟩)
    have hiter : ∀ (j m : ℕ) (a : A),
        ∃ c : A, (⇑dA)^[j] (Polynomial.monomial m a) = Polynomial.monomial (m - j) c := by
      intro j
      induction j with
      | zero => exact fun m a ↦ ⟨a, rfl⟩
      | succ j ih =>
        intro m a
        rcases ih m a with ⟨c, hc⟩
        rw [Function.iterate_succ_apply', hc]
        change ∃ c', Polynomial.derivative (Polynomial.monomial (m - j) c) =
          Polynomial.monomial (m - (j + 1)) c'
        exact ⟨c * ((m - j : ℕ) : A), by rw [Polynomial.derivative_monomial, Nat.sub_sub]⟩
    have hstep : ∀ (j m : ℕ) (a : A), m < j → (⇑dA)^[j] (Polynomial.monomial m a) = 0 := by
      intro j
      induction j with
      | zero => intro m _ hlt; omega
      | succ j ih =>
        intro m a hlt
        by_cases hmj : m = j
        · subst hmj
          rcases hiter m m a with ⟨c, hc⟩
          rw [Function.iterate_succ_apply', hc, Nat.sub_self, Polynomial.monomial_zero_left]
          exact Polynomial.derivative_C
        · rw [Function.iterate_succ_apply', ih m a (by omega), map_zero]
    exact hstep (m + 1) m a (Nat.lt_succ_self m)
  have hker_dA : ∀ P : Polynomial A, P ∈ dA.kerSubalgebra ↔ ∃ a : A, Polynomial.C a = P := by
    intro P
    rw [Derivation.mem_kerSubalgebra_iff]
    refine ⟨fun hP ↦ ⟨P.coeff 0, ?_⟩, fun ⟨a, ha⟩ ↦ by subst ha; exact Polynomial.derivative_C⟩
    ext m
    rcases m with _ | m
    · simp
    · rw [Polynomial.coeff_C_succ]
      have hdA_eq : Polynomial.derivative P = 0 := hP
      have hm : (Polynomial.derivative P).coeff m = 0 := by rw [hdA_eq, Polynomial.coeff_zero]
      rw [Polynomial.coeff_derivative] at hm
      have hcast : ((m + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hsmul : ((m + 1 : ℕ) : k)⁻¹ • (P.coeff (m + 1) * ((m + 1 : ℕ) : A)) = 0 := by
        simpa using congr_arg (((m + 1 : ℕ) : k)⁻¹ • ·) hm
      have hunit : ((m + 1 : ℕ) : k)⁻¹ • (P.coeff (m + 1) * ((m + 1 : ℕ) : A)) =
          P.coeff (m + 1) := by
        have hmul : P.coeff (m + 1) * ((m + 1 : ℕ) : A) = ((m + 1 : ℕ) : k) • P.coeff (m + 1) := by
          rw [Algebra.smul_def, _root_.map_natCast, mul_comm]
        rw [hmul, smul_smul, inv_mul_cancel₀ hcast, one_smul]
      exact (hunit.symm.trans hsmul).symm
  let D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k) :=
    { toLinearMap :=
        e.toLinearEquiv.toLinearMap.comp (dA.toLinearMap.comp e.symm.toLinearEquiv.toLinearMap)
      map_one_eq_zero' := by simp
      leibniz' := fun a b ↦ by
        change e (dA (e.symm (a * b))) = a • e (dA (e.symm b)) + b • e (dA (e.symm a))
        rw [map_mul, dA.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
          e.apply_symm_apply, e.apply_symm_apply, smul_eq_mul, smul_eq_mul] }
  have hD_apply : ∀ p : MvPolynomial (Fin 3) k, D p = e (dA (e.symm p)) := fun _ ↦ rfl
  have hD_iter : ∀ (n : ℕ) (p : MvPolynomial (Fin 3) k),
      (⇑D)^[n] p = e ((⇑dA)^[n] (e.symm p)) := by
    intro n
    induction n with
    | zero => exact fun p ↦ (e.apply_symm_apply p).symm
    | succ n ih =>
      intro p
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hD_apply,
        e.symm_apply_apply]
  have hD_slice : D (e Polynomial.X) = 1 := by
    rw [hD_apply, e.symm_apply_apply, hdA_X, map_one]
  have hD_ne : D ≠ 0 := fun h0 ↦ by
    have h1 := DFunLike.congr_fun h0 (e Polynomial.X)
    rw [hD_slice, zero_apply] at h1
    exact one_ne_zero h1
  have hD_lnp : D.IsLocallyNilpotent := fun p ↦ by
    obtain ⟨n, hn⟩ := hdA_lnp (e.symm p)
    exact ⟨n, by rw [hD_iter, hn, map_zero]⟩
  have hdA_C : ∀ a : A, dA (Polynomial.C a) = 0 := fun a ↦ Polynomial.derivative_C
  let eKer : A ≃ₐ[k] D.kerSubalgebra :=
    { toFun := fun a ↦ ⟨e (Polynomial.C a), by
        rw [Derivation.mem_kerSubalgebra_iff, hD_apply, e.symm_apply_apply, hdA_C, map_zero]⟩
      invFun := fun y ↦ (e.symm y.1).coeff 0
      left_inv := fun a ↦ by simp
      right_inv := fun y ↦ by
        have hy : e.symm y.1 ∈ dA.kerSubalgebra := by
          rw [Derivation.mem_kerSubalgebra_iff]
          apply e.injective
          rw [map_zero, ← hD_apply]
          exact (D.mem_kerSubalgebra_iff y.1).mp y.2
        rcases (hker_dA (e.symm y.1)).mp hy with ⟨a, ha⟩
        apply Subtype.ext
        change e (Polynomial.C ((e.symm y.1).coeff 0)) = y.1
        have hc : (e.symm y.1).coeff 0 = a := by rw [← ha, Polynomial.coeff_C_zero]
        rw [hc, ha, e.apply_symm_apply]
      map_mul' := fun a b ↦ Subtype.ext (by simp)
      map_add' := fun a b ↦ Subtype.ext (by simp)
      commutes' := fun r ↦ Subtype.ext (by
        change e (Polynomial.C (algebraMap k A r)) = algebraMap k (MvPolynomial (Fin 3) k) r
        rw [show Polynomial.C (algebraMap k A r) = algebraMap k (Polynomial A) r from rfl,
          e.commutes]) }
  exact ⟨D, hD_ne, hD_lnp, ⟨e Polynomial.X, hD_slice⟩, ⟨eKer⟩⟩

end PaperLib.Algebra

/-! ### 5. Four-way characterization of slices and rank-one irreducible derivations -/

section

open Derivation

namespace PaperLib.Derivation

section SliceRankOneTFAE
variable {k : Type u} [Field k] [CharZero k]

private noncomputable def slicePolyRestrictScalarsAlgEquiv
    {D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)}
    (hD : D.IsLocallyNilpotent) {s : MvPolynomial (Fin 3) k} (hs : D s = 1) :
    Polynomial D.kerSubalgebra ≃ₐ[k] MvPolynomial (Fin 3) k :=
  (slicePolyAlgEquiv hD hs).restrictScalars k

/-- Over any characteristic-zero field `k`, if a locally nilpotent `k`-derivation `D` on
`k[X_0, X_1, X_2]` admits a slice `D s = 1`, then `(D.kerSubalgebra)[T] ≃ₐ[k] k[X_0, X_1, X_2]`
unconditionally. -/
theorem exists_algEquiv_polynomial_kerSubalgebra_of_exists_apply_eq_one
    {D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)}
    (hD : D.IsLocallyNilpotent) (hs : ∃ s : MvPolynomial (Fin 3) k, D s = 1) :
    Nonempty (Polynomial D.kerSubalgebra ≃ₐ[k] MvPolynomial (Fin 3) k) := by
  rcases hs with ⟨_, hs⟩
  exact ⟨slicePolyRestrictScalarsAlgEquiv hD hs⟩

/-- **Four-Way Characterization of Slices and Rank-One Irreducible Derivations**: over a
characteristic-zero field `k`, for any locally nilpotent `k`-derivation `D` on `k[X_0, X_1, X_2]`
whose kernel is a bivariate polynomial algebra whenever `D` admits a slice, the following four
conditions are equivalent:
1. `D.plinthIdeal = ⊤`;
2. `D` admits a slice `s ∈ k[X_0, X_1, X_2]` with `D s = 1`;
3. `D.IsIrreducible ∧ D.rank = 1`;
4. `D.conjAlgEquiv σ = MvPolynomial.pderiv 0` for some `σ ∈ Aut_k(k[X_0, X_1, X_2])`. -/
theorem slice_rank_one_tfae
    {D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)}
    (hD : D.IsLocallyNilpotent)
    (hbiv : (∃ s : MvPolynomial (Fin 3) k, D s = 1) → HasBivariatePolynomialKernel D) :
    List.TFAE
      [D.plinthIdeal = ⊤,
       ∃ s : MvPolynomial (Fin 3) k, D s = 1,
       D.IsIrreducible ∧ D.rank = 1,
       ∃ σ : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k,
         D.conjAlgEquiv σ = MvPolynomial.pderiv 0] := by
  tfae_have 1 ↔ 2 := D.plinthIdeal_eq_top_iff
  tfae_have 2 → 4 := by
    intro hs
    obtain ⟨φ⟩ := hbiv hs
    rcases hs with ⟨s, hs⟩
    let τ : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k :=
      ((MvPolynomial.finSuccEquiv k 2).trans (Polynomial.mapAlgEquiv φ)).trans
        (slicePolyRestrictScalarsAlgEquiv hD hs)
    refine ⟨τ.symm, MvPolynomial.derivation_ext fun i ↦ ?_⟩
    rw [conjAlgEquiv_apply, AlgEquiv.symm_symm]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have hτ0 : τ (MvPolynomial.X 0) = s := by
        simp [τ, slicePolyRestrictScalarsAlgEquiv, MvPolynomial.finSuccEquiv_X_zero]
      rw [hτ0, hs, map_one, MvPolynomial.pderiv_X_self]
    · have hτj : τ (MvPolynomial.X j.succ) = (φ (MvPolynomial.X j) : MvPolynomial (Fin 3) k) := by
        simp [τ, slicePolyRestrictScalarsAlgEquiv, MvPolynomial.finSuccEquiv_X_succ]
      rw [hτj, (D.mem_kerSubalgebra_iff _).mp (φ (MvPolynomial.X j)).2, map_zero,
        MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero j)]
  tfae_have 4 → 3 := by
    rintro ⟨σ, hσ⟩
    refine ⟨(D.isIrreducible_conjAlgEquiv_iff σ).mp ?_, ?_⟩
    · rw [hσ]
      exact isIrreducible_of_exists_apply_eq_one ⟨MvPolynomial.X 0, MvPolynomial.pderiv_X_self 0⟩
    · rw [← D.rank_conjAlgEquiv σ, hσ]
      exact rank_pderiv_eq_one 0
  tfae_have 3 → 2 := fun ⟨hirr, hr⟩ ↦ exists_apply_eq_one_of_rank_eq_one hD hirr hr
  tfae_finish

end SliceRankOneTFAE

end PaperLib.Derivation

end

/-! ### 6. Canonical megatheorems and corollaries -/

namespace PaperLib.Algebra

/-- **Fujita–Miyanishi–Sugie–Russell–Kambayashi Affine Plane Cancellation Theorem** (Fujita 1979,
*Proc. Japan Acad. Ser. A* 55, 106–110; Miyanishi–Sugie 1980, *J. Math. Kyoto Univ.* 20, 11–42;
Russell 1981, *Math. Ann.* 255, 287–302; Kambayashi 1975, *J. Algebra* 35, 449–456): over any
perfect field `k`, if a commutative `k`-algebra `A` satisfies
`A[T_0, ..., T_{m-1}] ≃ₐ[k] k[X_0, ..., X_{m+1}]` for some `m : ℕ`, then
`A ≃ₐ[k] k[X_0, X_1]`. -/
megatheorem nonempty_algEquiv_mvPolynomial_fin_two_of_mvPolynomial
    {k : Type u} [Field k] [PerfectField k] {A : Type v} [CommRing A] [Algebra k A]
    (m : ℕ) (h : Nonempty (MvPolynomial (Fin m) A ≃ₐ[k] MvPolynomial (Fin (m + 2)) k)) :
    Nonempty (A ≃ₐ[k] MvPolynomial (Fin 2) k)

/-- Univariate affine plane cancellation over any perfect field `k`: if
`A[T] ≃ₐ[k] k[X_0, X_1, X_2]`, then `A ≃ₐ[k] k[X_0, X_1]`. -/
@[megatheorem_corollary]
theorem nonempty_algEquiv_mvPolynomial_fin_two_of_polynomial
    {k : Type u} [Field k] [PerfectField k] {A : Type v} [CommRing A] [Algebra k A]
    (h : Nonempty (Polynomial A ≃ₐ[k] MvPolynomial (Fin 3) k)) :
    Nonempty (A ≃ₐ[k] MvPolynomial (Fin 2) k) := by
  rcases h with ⟨e⟩
  exact nonempty_algEquiv_mvPolynomial_fin_two_of_mvPolynomial 1
    ⟨((MvPolynomial.uniqueAlgEquiv A (Fin 1)).restrictScalars k).trans e⟩

end PaperLib.Algebra

namespace PaperLib.AffineSurfaceFibration

/-- **Bonnet–Miyanishi–Kambayashi Quotient Surjectivity Theorem** (P. Bonnet, *Surjectivity of
quotient maps for algebraic $(\mathbb{C}, +)$-actions and polynomial maps with contractible
fibers*, Transformation Groups 7 (2002), no. 1, 3–14, Theorem 1.2, DOI: `10.1007/BF01253462`,
MR1888473, Zbl 1013.14017; M. Miyanishi, *Normal affine subalgebras of a polynomial ring*, in
*Algebraic and Topological Theories*, Kinokuniya, Tokyo, 1985, 37–51, MR1102251, Zbl 0614.13012;
T. Kambayashi, *On the absence of nontrivial separable forms of the affine plane*, J. Algebra 35
(1975), 449–456, DOI: `10.1016/0021-8693(75)90058-7`, MR0379504, Zbl 0311.14015; G. Freudenburg,
*Algebraic Theory of Locally Nilpotent Derivations*, 2nd ed., Springer, 2017, Section 5.2,
DOI: `10.1007/978-3-662-55350-3`): over any characteristic-zero field `k`, every nonzero locally
nilpotent `k`-derivation `D` on `k[X_0, X_1, X_2]` admits a `k`-algebra isomorphism
`φ : k[Y_0, Y_1] ≃ₐ[k] D.kerSubalgebra` such that the induced morphism on prime spectra
`Spec(k[X_0, X_1, X_2]) → Spec(k[Y_0, Y_1])` is surjective. -/
megatheorem exists_algEquiv_kerSubalgebra_and_surjective_comap
    {k : Type u} [Field k] [CharZero k]
    {D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)}
    (hD_ne : D ≠ 0) (hD : D.IsLocallyNilpotent) :
    ∃ φ : MvPolynomial (Fin 2) k ≃ₐ[k] D.kerSubalgebra,
      Function.Surjective
        (PrimeSpectrum.comap (D.kerSubalgebra.val.comp φ.toAlgHom).toRingHom)

/-- Unconditional base-case witness for `exists_algEquiv_kerSubalgebra_and_surjective_comap`:
over any characteristic-zero field `k`, `pderiv 0` on `k[X_0, X_1, X_2]` has kernel isomorphic
to `k[Y_0, Y_1]` with surjective quotient map on prime spectra (proved under standard Lean
axioms). -/
theorem exists_algEquiv_kerSubalgebra_and_surjective_comap_pderiv_zero
    {k : Type u} [Field k] [CharZero k] :
    ∃ φ : MvPolynomial (Fin 2) k ≃ₐ[k]
        (MvPolynomial.pderiv (R := k) (0 : Fin 3)).kerSubalgebra,
      Function.Surjective
        (PrimeSpectrum.comap
          ((MvPolynomial.pderiv (R := k) (0 : Fin 3)).kerSubalgebra.val.comp
            φ.toAlgHom).toRingHom) := by
  let D := MvPolynomial.pderiv (R := k) (0 : Fin 3)
  let f : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 3) k :=
    MvPolynomial.aeval ![MvPolynomial.X (1 : Fin 3), MvPolynomial.X (2 : Fin 3)]
  let π : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 2) k :=
    MvPolynomial.aeval ![0, MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2)]
  have hπf : π.comp f = AlgHom.id k (MvPolynomial (Fin 2) k) := by
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i <;> simp [f, π]
  have hf_inj : Function.Injective f := by
    intro p q hpq
    have := congr_arg π hpq
    simpa [← AlgHom.comp_apply, hπf] using this
  have hf_range : ∀ p : MvPolynomial (Fin 2) k, f p ∈ D.kerSubalgebra := by
    intro p
    rw [Derivation.mem_kerSubalgebra_iff]
    induction p using MvPolynomial.induction_on with
    | C c => simp [f]
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | mul_X a i ha =>
        rw [map_mul, Derivation.leibniz, ha, smul_zero, add_zero]
        fin_cases i
        · simp [D, f, MvPolynomial.pderiv_X]
        · simp [D, f, MvPolynomial.pderiv_X]
  let fKer : MvPolynomial (Fin 2) k →ₐ[k] D.kerSubalgebra :=
    f.codRestrict D.kerSubalgebra hf_range
  have hfKer_bij : Function.Bijective fKer := by
    refine ⟨fun p q h ↦ hf_inj (congr_arg Subtype.val h), fun ⟨q, hq⟩ ↦ ?_⟩
    refine ⟨π q, Subtype.ext ?_⟩
    change f (π q) = q
    have hD0 : D q = 0 := (Derivation.mem_kerSubalgebra_iff D q).mp hq
    have hcoeff0 : ∀ d : Fin 3 →₀ ℕ, d 0 ≠ 0 → q.coeff d = 0 := by
      intro d hd
      let d' : Fin 3 →₀ ℕ := d - Finsupp.single 0 1
      have hdd' : d' + Finsupp.single 0 1 = d := by
        ext i
        by_cases hi : i = 0
        · subst hi; simp [d']; omega
        · simp [d', Finsupp.single_eq_of_ne hi]
      have hsub : (D q).coeff d' = q.coeff d * (d 0 : k) := by
        have h1 := MvPolynomial.coeff_pderiv (i := (0 : Fin 3)) q d'
        have h2 : d' 0 + 1 = d 0 := by
          have := congr_fun (congr_arg DFunLike.coe hdd') 0
          simpa using this
        have h2k : (d' 0 : k) + 1 = (d 0 : k) := by exact_mod_cast h2
        simpa [D, hdd', h2k] using h1
      have h0 : q.coeff d * (d 0 : k) = 0 := by
        rw [← hsub, hD0]
        simp
      exact (mul_eq_zero.mp h0).resolve_right (Nat.cast_ne_zero.mpr hd)
    have hq_eq : q = ∑ d ∈ q.support, MvPolynomial.monomial d (q.coeff d) := q.as_sum
    conv_rhs => rw [hq_eq]
    conv_lhs => rw [hq_eq]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd0 : d 0 = 0 := by
      by_contra hne
      exact (MvPolynomial.mem_support_iff.mp hd) (hcoeff0 d hne)
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.aeval_C, AlgHom.commutes]
    change MvPolynomial.C (q.coeff d) * _ = MvPolynomial.C (q.coeff d) * _
    congr 1
    rw [Finsupp.prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [map_pow, map_pow]
    fin_cases i
    · have : d 0 ≠ 0 := Finsupp.mem_support_iff.mp hi
      exact absurd hd0 this
    · simp [f, π]
    · simp [f, π]
  let φ : MvPolynomial (Fin 2) k ≃ₐ[k] D.kerSubalgebra := AlgEquiv.ofBijective fKer hfKer_bij
  refine ⟨φ, fun p ↦ ⟨PrimeSpectrum.comap π.toRingHom p, ?_⟩⟩
  have hcomp : D.kerSubalgebra.val.comp φ.toAlgHom = f := by
    apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> rfl
  rw [hcomp, ← PrimeSpectrum.comap_comp_apply]
  have hring : π.toRingHom.comp f.toRingHom = RingHom.id _ := congr_arg AlgHom.toRingHom hπf
  rw [hring, PrimeSpectrum.comap_id]

/-- Sharpness witness for quotient surjectivity (under standard Lean axioms): over any field `k`,
the bivariate subalgebra inclusion `k[Y_0, Y_1] → k[X_0, X_1, X_2]` sending
`(Y_0, Y_1) ↦ (X_0, X_0 * X_1 - 1)` is injective, yet `PrimeSpectrum.comap` fails to be
surjective (missing `(Y_0, Y_1)`). Thus surjectivity in
`exists_algEquiv_kerSubalgebra_and_surjective_comap` genuinely relies on the locally nilpotent
derivation kernel hypothesis. -/
theorem exists_injective_mvPolynomial_fin_two_not_surjective_comap
    (k : Type u) [Field k] :
    ∃ ψ : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 3) k,
      Function.Injective ψ ∧ ¬ Function.Surjective (PrimeSpectrum.comap ψ.toRingHom) := by
  let ψ : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 3) k :=
    MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 3),
      MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (1 : Fin 3) - 1]
  refine ⟨ψ, ?_, ?_⟩
  · let K := FractionRing (MvPolynomial (Fin 2) k)
    let ι : MvPolynomial (Fin 2) k →ₐ[k] K :=
      (IsScalarTower.toAlgHom k (MvPolynomial (Fin 2) k) K)
    let x0K : K := ι (MvPolynomial.X 0)
    let x1K : K := ι (MvPolynomial.X 1)
    have hx0K_ne : x0K ≠ 0 := by
      intro h0
      have hX0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) = 0 :=
        IsFractionRing.injective (MvPolynomial (Fin 2) k) K (by simp [x0K, ι] at h0)
      exact MvPolynomial.X_ne_zero 0 hX0
    let ρ : MvPolynomial (Fin 3) k →ₐ[k] K :=
      MvPolynomial.aeval ![x0K, (x1K + 1) / x0K, 0]
    have hcomp : ρ.comp ψ = ι := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i
      · simp [ρ, ψ, x0K]
      · simp [ρ, ψ, x0K, x1K, mul_div_cancel₀ _ hx0K_ne]
    intro p q hpq
    have hK : ι p = ι q := by
      have := congr_arg ρ hpq
      simpa [← AlgHom.comp_apply, hcomp] using this
    exact IsFractionRing.injective (MvPolynomial (Fin 2) k) K hK
  · intro hsurj
    let ev : MvPolynomial (Fin 2) k →+* k := (MvPolynomial.aeval ![0, 0]).toRingHom
    let p₀ : PrimeSpectrum (MvPolynomial (Fin 2) k) :=
      ⟨RingHom.ker ev, RingHom.ker_isPrime ev⟩
    obtain ⟨Q, hQ⟩ := hsurj p₀
    have hX0 : MvPolynomial.X (0 : Fin 3) ∈ Q.asIdeal := by
      have hmem : MvPolynomial.X (0 : Fin 2) ∈ Q.asIdeal.comap ψ.toRingHom := by
        change MvPolynomial.X (0 : Fin 2) ∈ (PrimeSpectrum.comap ψ.toRingHom Q).asIdeal
        rw [hQ]
        simp [p₀, ev]
      simpa [ψ] using hmem
    have hX1 : MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (1 : Fin 3) - 1 ∈ Q.asIdeal := by
      have hmem : MvPolynomial.X (1 : Fin 2) ∈ Q.asIdeal.comap ψ.toRingHom := by
        change MvPolynomial.X (1 : Fin 2) ∈ (PrimeSpectrum.comap ψ.toRingHom Q).asIdeal
        rw [hQ]
        simp [p₀, ev]
      simpa [ψ] using hmem
    have h1 : (1 : MvPolynomial (Fin 3) k) ∈ Q.asIdeal := by
      have hsub := Q.asIdeal.sub_mem (Q.asIdeal.mul_mem_right (MvPolynomial.X 1) hX0) hX1
      simpa using hsub
    exact Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem Q.asIdeal h1 isUnit_one)

end PaperLib.AffineSurfaceFibration

section

open Derivation

namespace PaperLib.Derivation

/-- **Miyanishi's Threefold Kernel Theorem** (Miyanishi 1985, *Algebraic and Topological Theories*,
Kinokuniya, 37–51; Kambayashi 1975, *J. Algebra* 35, 449–456): over any characteristic-zero field
`k`, every nonzero locally nilpotent `k`-derivation `D` on `k[X_0, X_1, X_2]` has a bivariate
polynomial kernel `k[X_0, X_1] ≃ₐ[k] D.kerSubalgebra`. -/
@[megatheorem_corollary]
theorem hasBivariatePolynomialKernel_of_isLocallyNilpotent
    {k : Type u} [Field k] [CharZero k]
    {D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)}
    (hD_ne : D ≠ 0) (hD : D.IsLocallyNilpotent) :
    HasBivariatePolynomialKernel D := by
  obtain ⟨φ, _⟩ :=
    PaperLib.AffineSurfaceFibration.exists_algEquiv_kerSubalgebra_and_surjective_comap hD_ne hD
  exact ⟨φ⟩

/-- Over any characteristic-zero field `k`, the kernel subalgebra of every nonzero locally nilpotent
`k`-derivation `D` on `k[X_0, X_1, X_2]` is generated by two algebraically independent polynomials
`f, g ∈ k[X_0, X_1, X_2]`. -/
@[megatheorem_corollary]
theorem exists_algebraicIndependent_kerSubalgebra_eq_adjoin
    {k : Type u} [Field k] [CharZero k]
    {D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)}
    (hD_ne : D ≠ 0) (hD : D.IsLocallyNilpotent) :
    ∃ f g : MvPolynomial (Fin 3) k,
      AlgebraicIndependent k ![f, g] ∧ D.kerSubalgebra = Algebra.adjoin k {f, g} :=
  (hasBivariatePolynomialKernel_iff_exists_algebraicIndependent D).mp
    (hasBivariatePolynomialKernel_of_isLocallyNilpotent hD_ne hD)

/-- Over any characteristic-zero field `k`, every locally nilpotent `k`-derivation `D` on
`k[X_0, X_1, X_2]` admitting a slice `D s = 1` has a bivariate polynomial kernel. -/
@[megatheorem_corollary]
theorem hasBivariatePolynomialKernel_of_exists_apply_eq_one
    {k : Type u} [Field k] [CharZero k]
    {D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)}
    (hD : D.IsLocallyNilpotent) (hs : ∃ s : MvPolynomial (Fin 3) k, D s = 1) :
    HasBivariatePolynomialKernel D := by
  rcases hs with ⟨s, hs⟩
  have hne : D ≠ 0 := fun h0 ↦ one_ne_zero (hs.symm.trans (DFunLike.congr_fun h0 s))
  exact hasBivariatePolynomialKernel_of_isLocallyNilpotent hne hD

/-- Four-way characterization of slices and rank-one irreducible locally nilpotent derivations on
`k[X_0, X_1, X_2]` over any characteristic-zero field `k`. -/
@[megatheorem_corollary]
theorem slice_rank_one_tfae_of_isLocallyNilpotent
    {k : Type u} [Field k] [CharZero k]
    {D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)}
    (hD : D.IsLocallyNilpotent) :
    List.TFAE
      [D.plinthIdeal = ⊤,
       ∃ s : MvPolynomial (Fin 3) k, D s = 1,
       D.IsIrreducible ∧ D.rank = 1,
       ∃ σ : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k,
         D.conjAlgEquiv σ = MvPolynomial.pderiv 0] :=
  slice_rank_one_tfae hD (hasBivariatePolynomialKernel_of_exists_apply_eq_one hD)

/-- Over any characteristic-zero field `k`, every irreducible locally nilpotent `k`-derivation `D`
on `k[X_0, X_1, X_2]` with `D.plinthIdeal ≠ ⊤` has coordinate rank at least `2`. -/
@[megatheorem_corollary]
theorem two_le_rank_of_plinthIdeal_ne_top
    {k : Type u} [Field k] [CharZero k]
    {D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)}
    (hD : D.IsLocallyNilpotent) (hirr : D.IsIrreducible) (hpl : D.plinthIdeal ≠ ⊤) :
    2 ≤ D.rank := by
  have hD_ne : D ≠ 0 := fun h0 ↦ by
    have hu : IsUnit (0 : MvPolynomial (Fin 3) k) := hirr 0 fun x ↦ by rw [h0, zero_apply]
    exact not_isUnit_zero hu
  have hr_ne0 : D.rank ≠ 0 := mt (D.rank_eq_zero_iff).mp hD_ne
  have htfae : (D.IsIrreducible ∧ D.rank = 1) ↔ D.plinthIdeal = ⊤ :=
    (slice_rank_one_tfae_of_isLocallyNilpotent hD).out 3 1
  have hr_ne1 : D.rank ≠ 1 := fun hr1 ↦ hpl (htfae.mp ⟨hirr, hr1⟩)
  omega

end PaperLib.Derivation

end
