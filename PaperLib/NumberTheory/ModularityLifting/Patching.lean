module

public import PaperLib.RepresentationTheory.GaloisDeformation.MazurTangent
public import PaperLib.RingTheory.PowerSeries.Armendariz
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.Regular.RegularSequence

import Mathlib.RingTheory.Artinian.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Taylor–Wiles–Kisin Patching, Power-Series Complete Intersections, and Cotangent Rigidity

This module establishes the commutative-algebraic core of Taylor–Wiles–Kisin patching and
infinitesimal rigidity:

1. **Power-series augmentation ideals and finite flat relative complete intersections**
   (`MvPowerSeries.augAlgHom`, `MvPowerSeries.augIdeal`,
   `Algebra.IsPowerSeriesCompleteIntersection`): the constant-coefficient augmentation
   $\epsilon_r : \mathcal{O}\llbracket y_1, \dots, y_r \rrbracket \to \mathcal{O}$ and its kernel
   $\mathfrak{a}_r$, the canonical quotient isomorphism
   $\mathcal{O}\llbracket y_1, \dots, y_r \rrbracket / \mathfrak{a}_r \simeq_{\mathcal{O}}
   \mathcal{O}$, reducedness of $\MvPowerSeries\,\sigma\,R$ over any reduced commutative ring $R$
   (re-exported via `PaperLib.RingTheory.PowerSeries.Armendariz`),
   and finite flat relative complete intersection presentations over $\mathcal{O}\llbracket x_1,
   \dots, x_g \rrbracket$, together with explicit presentations of $\mathcal{O}$ ($g = 0$) and
   $\mathcal{O}[\varepsilon] \simeq_{\mathcal{O}} \mathcal{O}\llbracket X_0 \rrbracket / (X_0^2)$
   ($g = 1$) and the non-flat counterexample $\mathbb{Z}/2\mathbb{Z}$ over $\mathbb{Z}$.
2. **Cayley–Hamilton annihilator descent and the patching $R^{\mathrm{red}} \simeq_{\mathcal{O}}
   \mathbb{T}$ theorem** (`Module.exists_mem_annihilator_and_sub_pow_mem`,
   `Module.mem_nilradical_of_smul_mem_smul_top`, `AlgHom.patching_ker_eq_nilradical`,
   `AlgHom.patchingReducedAlgEquiv`): the inductive determinant-free Cayley–Hamilton trick producing
   $z \in \mathrm{ann}_R(M)$ with $z - x^k \in I$ whenever $x M \subseteq I M$, the coinvariant
   nilradical criterion along a quotient homomorphism $\pi : R_\infty \to R$, and the canonical
   patching isomorphism $R / \sqrt{0}_R \xrightarrow{\sim} \mathbb{T}$ for a reduced Hecke algebra
   $\mathbb{T}$ acting via $\varphi : R \twoheadrightarrow \mathbb{T}$ on a patched module
   coinvariant quotient $M_\infty / \mathfrak{a} M_\infty \hookrightarrow M$.
3. **Generic-fiber reducedness, étale cotangent vanishing, and infinitesimal lift rigidity**
   (`IsFractionRing.isReduced_tensorProduct`,
   `AlgHom.ker_eq_ker_sq_of_finiteDimensional_of_isReduced`,
   `AlgHom.dualNumberLiftReducedTangent`,
   `AlgHom.eq_inlAlgHom_comp_of_fstHom_comp_eq`): preservation of reducedness under base change to
   a fraction ring $E \otimes_{\mathcal{O}} R$, idempotence $\mathfrak{p} = \mathfrak{p}^2$ and
   vanishing of `Ideal.Cotangent` and `Ideal.ReducedTangent` on reduced finite-dimensional
   $E$-algebras, the reduced-tangent differential of an $E[\varepsilon]$-lift, and uniqueness of
   infinitesimal lifts forcing Selmer tangent modules to vanish.

## Main declarations

- `MvPowerSeries.augAlgHom`, `MvPowerSeries.augIdeal`, `MvPowerSeries.quotientAugIdealAlgEquiv`,
  `MvPowerSeries.finZeroAlgEquiv`,
  `MvPowerSeries.finOneToDualNumberAlgHom`, `MvPowerSeries.quotientSpanXSqDualNumberAlgEquiv`,
  `MvPowerSeries.isRegular_X_zero_sq`
- `Algebra.IsPowerSeriesCompleteIntersection`, `Algebra.isPowerSeriesCompleteIntersection_iff`,
  `Algebra.IsPowerSeriesCompleteIntersection.of_algEquiv`,
  `Algebra.IsPowerSeriesCompleteIntersection.self`,
  `Algebra.IsPowerSeriesCompleteIntersection.dualNumber`,
  `Algebra.not_isPowerSeriesCompleteIntersection_int_zmod_two`
- `Module.exists_mem_annihilator_and_sub_pow_mem`, `Module.mem_nilradical_of_smul_mem_smul_top`,
  `AlgHom.patching_ker_eq_nilradical`, `AlgHom.patching_smul_eq_zero_iff_mem_nilradical`,
  `AlgHom.patchingReducedAlgEquiv`
- `IsFractionRing.isReduced_tensorProduct`, `Ideal.eq_sq_of_isArtinianRing_of_isReduced`,
  `Ideal.eq_sq_of_finiteDimensional_of_isReduced`,
  `AlgHom.ker_eq_ker_sq_of_finiteDimensional_of_isReduced`,
  `AlgHom.subsingleton_ker_cotangent_of_finiteDimensional_of_isReduced`,
  `AlgHom.subsingleton_ker_reducedTangent_of_finiteDimensional_of_isReduced`
- `AlgHom.snd_eq_zero_of_mem_ker_sq`, `AlgHom.dualNumberLiftCotangentLinearMap`,
  `AlgHom.dualNumberLiftReducedTangent`, `AlgHom.dualNumberLiftReducedTangent_eq_iff`,
  `AlgHom.eq_inlAlgHom_comp_of_fstHom_comp_eq`,
  `AlgHom.subsingleton_of_injective_dualNumber_lift`,
  `AlgHom.subsingleton_of_injective_reducedTangent`
-/

@[expose] public section

open scoped TensorProduct Pointwise nonZeroDivisors
open RingTheory.Sequence

/-! ### 1. Power-series augmentation ideals, reducedness, and complete intersections -/

namespace MvPowerSeries

section Augmentation

variable (O : Type*) [CommRing O] (r : ℕ)

/-- The power-series augmentation homomorphism
$\epsilon_r : \mathcal{O}\llbracket y_1, \dots, y_r \rrbracket \to \mathcal{O}$ extracting the
constant coefficient as an $\mathcal{O}$-algebra homomorphism. -/
noncomputable def augAlgHom : MvPowerSeries (Fin r) O →ₐ[O] O where
  toRingHom := constantCoeff
  commutes' := constantCoeff_C

variable {O r}

/-- Evaluation of `MvPowerSeries.augAlgHom` as `MvPowerSeries.constantCoeff`. -/
@[simp, grind =]
theorem augAlgHom_apply (φ : MvPowerSeries (Fin r) O) :
    augAlgHom O r φ = constantCoeff φ := rfl

/-- The augmentation homomorphism `MvPowerSeries.augAlgHom` sends constant series $C(a)$ to $a$. -/
@[simp]
theorem augAlgHom_C (a : O) : augAlgHom O r (C a) = a := rfl

/-- Every power-series variable $X_i$ has zero constant term under `MvPowerSeries.augAlgHom`. -/
theorem augAlgHom_X (i : Fin r) : augAlgHom O r (X i) = 0 := constantCoeff_X i

variable (O r) in
/-- The power-series augmentation homomorphism `MvPowerSeries.augAlgHom` is surjective, with
section `MvPowerSeries.C`. -/
theorem augAlgHom_surjective : Function.Surjective (augAlgHom O r) := fun a ↦ ⟨C a, rfl⟩

variable (O r) in
/-- The augmentation ideal $\mathfrak{a}_r = \ker(\epsilon_r) \triangleleft
\mathcal{O}\llbracket y_1, \dots, y_r \rrbracket$ of power series with zero constant term. -/
noncomputable def augIdeal : Ideal (MvPowerSeries (Fin r) O) :=
  RingHom.ker (augAlgHom O r).toRingHom

variable (O r) in
/-- Definitional unfolding of `MvPowerSeries.augIdeal` as the kernel of
`MvPowerSeries.augAlgHom`. -/
theorem augIdeal_def : augIdeal O r = RingHom.ker (augAlgHom O r).toRingHom := rfl

/-- Membership in `MvPowerSeries.augIdeal` means vanishing constant coefficient. -/
@[simp, grind =]
theorem mem_augIdeal_iff {φ : MvPowerSeries (Fin r) O} :
    φ ∈ augIdeal O r ↔ constantCoeff φ = 0 := Iff.rfl

/-- Every power-series variable $X_i$ ($i \in \mathrm{Fin}\,r$) belongs to the augmentation ideal
`MvPowerSeries.augIdeal O r`. -/
theorem X_mem_augIdeal (i : Fin r) : X i ∈ augIdeal O r := constantCoeff_X i

/-- For every power series $\varphi$, subtracting its constant term $C(\epsilon_r(\varphi))$ yields
an element of `MvPowerSeries.augIdeal O r`. -/
theorem sub_C_constantCoeff_mem_augIdeal (φ : MvPowerSeries (Fin r) O) :
    φ - C (constantCoeff φ) ∈ augIdeal O r := by
  rw [mem_augIdeal_iff, map_sub, constantCoeff_C, sub_self]

variable (O r) in
/-- The canonical $\mathcal{O}$-algebra isomorphism
$\mathcal{O}\llbracket y_1, \dots, y_r \rrbracket / \mathfrak{a}_r \xrightarrow{\sim} \mathcal{O}$
induced by `MvPowerSeries.augAlgHom` with inverse `MvPowerSeries.C`. -/
noncomputable def quotientAugIdealAlgEquiv :
    (MvPowerSeries (Fin r) O ⧸ augIdeal O r) ≃ₐ[O] O where
  toFun := Ideal.Quotient.liftₐ (augIdeal O r) (augAlgHom O r) fun _ h ↦ h
  invFun a := Ideal.Quotient.mk (augIdeal O r) (C a)
  left_inv q := by
    obtain ⟨φ, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hsub := (augIdeal O r).neg_mem (sub_C_constantCoeff_mem_augIdeal φ)
    rw [neg_sub] at hsub
    exact Ideal.Quotient.eq.mpr hsub
  right_inv _ := rfl
  map_mul' := map_mul _
  map_add' := map_add _
  commutes' _ := rfl

variable (O r) in
/-- Forward underlying $\mathcal{O}$-algebra homomorphism of
`MvPowerSeries.quotientAugIdealAlgEquiv`. -/
theorem quotientAugIdealAlgEquiv_def :
    (quotientAugIdealAlgEquiv O r).toAlgHom =
      Ideal.Quotient.liftₐ (augIdeal O r) (augAlgHom O r) fun _ h ↦ h := rfl

/-- Action of `MvPowerSeries.quotientAugIdealAlgEquiv` on quotient classes. -/
@[simp, grind =]
theorem quotientAugIdealAlgEquiv_mk (φ : MvPowerSeries (Fin r) O) :
    quotientAugIdealAlgEquiv O r (Ideal.Quotient.mk (augIdeal O r) φ) = constantCoeff φ := rfl

/-- Inverse of `MvPowerSeries.quotientAugIdealAlgEquiv` embeds scalars via `MvPowerSeries.C`. -/
@[simp, grind =]
theorem quotientAugIdealAlgEquiv_symm_apply (a : O) :
    (quotientAugIdealAlgEquiv O r).symm a = Ideal.Quotient.mk (augIdeal O r) (C a) := rfl

variable (O) in
/-- The canonical $\mathcal{O}$-algebra isomorphism
$\mathcal{O}\llbracket \mathrm{Fin}\,0 \rrbracket \xrightarrow{\sim} \mathcal{O}$ in $r = 0$
variables. -/
noncomputable def finZeroAlgEquiv : MvPowerSeries (Fin 0) O ≃ₐ[O] O := isEmptyEquiv (Fin 0) O

variable (O) in
/-- Definitional unfolding of `MvPowerSeries.finZeroAlgEquiv`. -/
theorem finZeroAlgEquiv_def : finZeroAlgEquiv O = isEmptyEquiv (Fin 0) O := rfl

/-- Evaluation of `MvPowerSeries.finZeroAlgEquiv` as `MvPowerSeries.constantCoeff`. -/
@[simp, grind =]
theorem finZeroAlgEquiv_apply (φ : MvPowerSeries (Fin 0) O) :
    finZeroAlgEquiv O φ = constantCoeff φ := rfl

/-- Inverse of `MvPowerSeries.finZeroAlgEquiv` embeds scalars via `MvPowerSeries.C`. -/
@[simp, grind =]
theorem finZeroAlgEquiv_symm_apply (a : O) :
    (finZeroAlgEquiv O).symm a = C a := rfl

/-- In $r = 0$ variables, the augmentation ideal `MvPowerSeries.augIdeal O 0` is the zero ideal. -/
@[simp]
theorem augIdeal_zero : augIdeal O 0 = ⊥ := by
  ext φ
  rw [mem_augIdeal_iff, Ideal.mem_bot, ← finZeroAlgEquiv_apply,
    map_eq_zero_iff _ (finZeroAlgEquiv O).injective]

end Augmentation

section DualNumberPresentation

variable (O : Type*) [CommRing O]

private lemma finOne_antidiagonal_single_one (p : (Fin 1 →₀ ℕ) × (Fin 1 →₀ ℕ)) :
    p ∈ Finset.antidiagonal (Finsupp.single (0 : Fin 1) 1) ↔
      p = (0, Finsupp.single 0 1) ∨ p = (Finsupp.single 0 1, 0) := by
  rw [Finset.mem_antidiagonal]
  refine ⟨fun hp ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  have h0 : p.1 0 + p.2 0 = 1 := by simpa using DFunLike.congr_fun hp 0
  have hp1 : p.1 = Finsupp.single 0 (p.1 0) := Finsupp.unique_single p.1
  have hp2 : p.2 = Finsupp.single 0 (p.2 0) := Finsupp.unique_single p.2
  rcases Nat.add_eq_one_iff.mp h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (Prod.ext (by rw [hp1, h1, Finsupp.single_zero]) (by rw [hp2, h2]))
  · exact Or.inr (Prod.ext (by rw [hp1, h1]) (by rw [hp2, h2, Finsupp.single_zero]))

/-- The $\mathcal{O}$-algebra homomorphism
$\mathcal{O}\llbracket X_0 \rrbracket \to \mathcal{O}[\varepsilon]$ sending $\varphi$ to
$\varphi(0) + \varepsilon\,\mathrm{coeff}_1(\varphi)$. -/
noncomputable def finOneToDualNumberAlgHom : MvPowerSeries (Fin 1) O →ₐ[O] DualNumber O where
  toFun φ := ⟨constantCoeff φ, coeff (Finsupp.single 0 1) φ⟩
  map_one' := TrivSqZeroExt.ext constantCoeff_one
    (coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr one_ne_zero) 1)
  map_mul' φ ψ := by
    refine TrivSqZeroExt.ext (map_mul constantCoeff φ ψ) ?_
    change coeff (Finsupp.single 0 1) (φ * ψ) =
      constantCoeff φ * coeff (Finsupp.single 0 1) ψ +
        coeff (Finsupp.single 0 1) φ * constantCoeff ψ
    rw [coeff_mul]
    have hne : ((0 : Fin 1 →₀ ℕ), Finsupp.single (0 : Fin 1) 1) ≠ (Finsupp.single 0 1, 0) :=
      fun h ↦ Finsupp.single_ne_zero.mpr one_ne_zero (Prod.mk.inj h).1.symm
    have hset : Finset.antidiagonal (Finsupp.single (0 : Fin 1) 1) =
        {(0, Finsupp.single 0 1), (Finsupp.single 0 1, 0)} := by
      ext p; rw [Finset.mem_insert, Finset.mem_singleton, finOne_antidiagonal_single_one]
    rw [hset, Finset.sum_pair hne]; rfl
  map_zero' := by ext <;> simp
  map_add' φ ψ := TrivSqZeroExt.ext (map_add _ φ ψ) (map_add _ φ ψ)
  commutes' r := TrivSqZeroExt.ext rfl
    (coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr one_ne_zero) r)

/-- Definitional unfolding of `MvPowerSeries.finOneToDualNumberAlgHom`. -/
theorem finOneToDualNumberAlgHom_def (φ : MvPowerSeries (Fin 1) O) :
    finOneToDualNumberAlgHom O φ = ⟨constantCoeff φ, coeff (Finsupp.single 0 1) φ⟩ := rfl

variable {O}

/-- The constant part of `finOneToDualNumberAlgHom O φ` is `MvPowerSeries.constantCoeff φ`. -/
@[simp, grind =]
theorem fst_finOneToDualNumberAlgHom (φ : MvPowerSeries (Fin 1) O) :
    (finOneToDualNumberAlgHom O φ).fst = constantCoeff φ := rfl

/-- The dual part of `finOneToDualNumberAlgHom O φ` is the linear coefficient in $X_0$. -/
@[simp, grind =]
theorem snd_finOneToDualNumberAlgHom (φ : MvPowerSeries (Fin 1) O) :
    (finOneToDualNumberAlgHom O φ).snd = coeff (Finsupp.single 0 1) φ := rfl

/-- `finOneToDualNumberAlgHom O` maps constant series $C(a)$ to `TrivSqZeroExt.inl a`. -/
@[simp]
theorem finOneToDualNumberAlgHom_C (a : O) :
    finOneToDualNumberAlgHom O (C a) = TrivSqZeroExt.inl a :=
  TrivSqZeroExt.ext rfl (coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr one_ne_zero) a)

/-- `finOneToDualNumberAlgHom O` maps the indeterminate $X_0$ to the dual unit $\varepsilon$. -/
@[simp]
theorem finOneToDualNumberAlgHom_X :
    finOneToDualNumberAlgHom O (X (0 : Fin 1)) = DualNumber.eps :=
  TrivSqZeroExt.ext (constantCoeff_X 0) (coeff_index_single_self_X 0)

variable (O) in
/-- `MvPowerSeries.finOneToDualNumberAlgHom` is surjective, sending $C(a) + C(b) X_0$ to
$a + \varepsilon b$. -/
theorem finOneToDualNumberAlgHom_surjective :
    Function.Surjective (finOneToDualNumberAlgHom O) := fun z ↦
  ⟨C z.fst + C z.snd * X 0, by ext <;> simp⟩

variable (O) in
/-- The kernel of `MvPowerSeries.finOneToDualNumberAlgHom` is the principal ideal
$(X_0^2) \triangleleft \mathcal{O}\llbracket X_0 \rrbracket$. -/
theorem ker_finOneToDualNumberAlgHom :
    RingHom.ker (finOneToDualNumberAlgHom O).toRingHom =
      Ideal.span {(X (0 : Fin 1) : MvPowerSeries (Fin 1) O) ^ 2} := by
  ext φ
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, X_pow_dvd_iff, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, TrivSqZeroExt.ext_iff, fst_finOneToDualNumberAlgHom,
    snd_finOneToDualNumberAlgHom, TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero,
    ← coeff_zero_eq_constantCoeff_apply]
  refine ⟨fun ⟨h0, h1⟩ m hm ↦ ?_, fun h ↦ ⟨h 0 (by simp), h (Finsupp.single 0 1) (by simp)⟩⟩
  have hm_eq : m = Finsupp.single 0 (m 0) := Finsupp.unique_single m
  have hm_cases : m 0 = 0 ∨ m 0 = 1 := by omega
  rcases hm_cases with hm0 | hm1
  · rw [hm_eq, hm0, Finsupp.single_zero, h0]
  · rw [hm_eq, hm1, h1]

variable (O) in
/-- Explicit $\mathcal{O}$-algebra isomorphism
$\mathcal{O}\llbracket X_0 \rrbracket / (X_0^2) \xrightarrow{\sim} \mathcal{O}[\varepsilon]$
with inverse $a + \varepsilon b \mapsto \overline{C(a) + C(b) X_0}$. -/
noncomputable def quotientSpanXSqDualNumberAlgEquiv :
    (MvPowerSeries (Fin 1) O ⧸
        Ideal.span {(X (0 : Fin 1) : MvPowerSeries (Fin 1) O) ^ 2}) ≃ₐ[O]
      DualNumber O where
  toFun := Ideal.Quotient.liftₐ
    (Ideal.span {(X (0 : Fin 1) : MvPowerSeries (Fin 1) O) ^ 2}) (finOneToDualNumberAlgHom O)
    fun _ hφ ↦ RingHom.mem_ker.mp ((ker_finOneToDualNumberAlgHom O).symm ▸ hφ)
  invFun z := Ideal.Quotient.mk
    (Ideal.span {(X (0 : Fin 1) : MvPowerSeries (Fin 1) O) ^ 2}) (C z.fst + C z.snd * X 0)
  left_inv q := by
    obtain ⟨φ, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk _ (C (finOneToDualNumberAlgHom O φ).fst +
      C (finOneToDualNumberAlgHom O φ).snd * X 0) = Ideal.Quotient.mk _ φ
    apply Ideal.Quotient.eq.mpr
    rw [← ker_finOneToDualNumberAlgHom, RingHom.mem_ker]
    change finOneToDualNumberAlgHom O _ = 0
    ext <;> simp
  right_inv z := by
    change finOneToDualNumberAlgHom O (C z.fst + C z.snd * X 0) = z
    ext <;> simp
  map_mul' := map_mul _
  map_add' := map_add _
  commutes' := finOneToDualNumberAlgHom_C

variable (O) in
/-- Forward underlying $\mathcal{O}$-algebra homomorphism of
`MvPowerSeries.quotientSpanXSqDualNumberAlgEquiv`. -/
theorem quotientSpanXSqDualNumberAlgEquiv_def :
    (quotientSpanXSqDualNumberAlgEquiv O).toAlgHom =
      Ideal.Quotient.liftₐ (Ideal.span {(X (0 : Fin 1) : MvPowerSeries (Fin 1) O) ^ 2})
        (finOneToDualNumberAlgHom O)
        fun _ hφ ↦ RingHom.mem_ker.mp ((ker_finOneToDualNumberAlgHom O).symm ▸ hφ) := rfl

/-- Evaluation of `quotientSpanXSqDualNumberAlgEquiv O` on a quotient class `[φ]`. -/
@[simp, grind =]
theorem quotientSpanXSqDualNumberAlgEquiv_mk (φ : MvPowerSeries (Fin 1) O) :
    quotientSpanXSqDualNumberAlgEquiv O
        (Ideal.Quotient.mk (Ideal.span {(X (0 : Fin 1) : MvPowerSeries (Fin 1) O) ^ 2}) φ) =
      finOneToDualNumberAlgHom O φ := rfl

/-- Evaluation of the inverse of `quotientSpanXSqDualNumberAlgEquiv O` on a dual number `z`. -/
@[simp, grind =]
theorem quotientSpanXSqDualNumberAlgEquiv_symm_apply (z : DualNumber O) :
    (quotientSpanXSqDualNumberAlgEquiv O).symm z =
      Ideal.Quotient.mk (Ideal.span {(X (0 : Fin 1) : MvPowerSeries (Fin 1) O) ^ 2})
        (C z.fst + C z.snd * X 0) := rfl

variable (O) in
/-- Over any nontrivial commutative ring $\mathcal{O}$, the single element $[X_0^2]$ forms a
regular sequence of length $1$ in $\mathcal{O}\llbracket X_0 \rrbracket$. -/
theorem isRegular_X_zero_sq [Nontrivial O] :
    RingTheory.Sequence.IsRegular (MvPowerSeries (Fin 1) O)
      [(X (0 : Fin 1) : MvPowerSeries (Fin 1) O) ^ 2] := by
  have hmem : (X (0 : Fin 1) : MvPowerSeries (Fin 1) O) ^ 2 ∈ (MvPowerSeries (Fin 1) O)⁰ :=
    Submonoid.pow_mem (MvPowerSeries (Fin 1) O)⁰ X_mem_nonZeroDivisors 2
  have hsmul : IsSMulRegular (MvPowerSeries (Fin 1) O)
      ((X (0 : Fin 1) : MvPowerSeries (Fin 1) O) ^ 2) := fun φ ψ hφψ ↦
    ((mem_nonZeroDivisors_iff.mp hmem).2 (ψ - φ) (by
      calc (ψ - φ) * X (0 : Fin 1) ^ 2 = X (0 : Fin 1) ^ 2 * ψ - X (0 : Fin 1) ^ 2 * φ := by ring
        _ = 0 := sub_eq_zero.mpr (by simpa [smul_eq_mul] using hφψ.symm)) |> sub_eq_zero.mp).symm
  refine ⟨(isWeaklyRegular_singleton_iff (MvPowerSeries (Fin 1) O) _).mpr hsmul, fun htop ↦ ?_⟩
  have h1 : (1 : MvPowerSeries (Fin 1) O) ∈
      Ideal.span {(X (0 : Fin 1) : MvPowerSeries (Fin 1) O) ^ 2} := by
    have hmem_top : (1 : MvPowerSeries (Fin 1) O) ∈
        (Ideal.ofList [(X (0 : Fin 1) : MvPowerSeries (Fin 1) O) ^ 2] • ⊤ :
          Submodule _ (MvPowerSeries (Fin 1) O)) := htop ▸ Submodule.mem_top
    rwa [Ideal.ofList_singleton, Ideal.smul_eq_mul, Ideal.mul_top] at hmem_top
  rw [← ker_finOneToDualNumberAlgHom, RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

end DualNumberPresentation

end MvPowerSeries

namespace Algebra

universe u v w

variable (O : Type u) (R : Type v) [CommRing O] [CommRing R] [Algebra O R]

/-- A commutative $\mathcal{O}$-algebra $R$ is a **finite flat relative complete intersection**
over formal power series (`Algebra.IsPowerSeriesCompleteIntersection`) if $R$ is finitely
generated and flat as an $\mathcal{O}$-module and admits a presentation
$\mathcal{O}\llbracket x_1, \dots, x_g \rrbracket / (f_1, \dots, f_g) \simeq_{\mathcal{O}} R$
where $(f_1, \dots, f_g)$ is a regular sequence of length $g$ in
$\mathcal{O}\llbracket x_1, \dots, x_g \rrbracket$. -/
class IsPowerSeriesCompleteIntersection : Prop where
  /-- $R$ is a finitely generated $\mathcal{O}$-module. -/
  finite : Module.Finite O R := by infer_instance
  /-- $R$ is a flat $\mathcal{O}$-module. -/
  flat : Module.Flat O R := by infer_instance
  /-- Existence of a regular sequence of length $g$ in $\mathcal{O}\llbracket \mathrm{Fin}\,g
  \rrbracket$ presenting $R$ as an $\mathcal{O}$-algebra. -/
  exists_presentation :
    ∃ (g : ℕ) (f : Fin g → MvPowerSeries (Fin g) O),
      RingTheory.Sequence.IsRegular (MvPowerSeries (Fin g) O) (List.ofFn f) ∧
      Nonempty ((MvPowerSeries (Fin g) O ⧸ Ideal.span (Set.range f)) ≃ₐ[O] R)

/-- Unpacked characterization of `Algebra.IsPowerSeriesCompleteIntersection`. -/
@[simp, grind =]
theorem isPowerSeriesCompleteIntersection_iff :
    IsPowerSeriesCompleteIntersection O R ↔
      Module.Finite O R ∧ Module.Flat O R ∧
      ∃ (g : ℕ) (f : Fin g → MvPowerSeries (Fin g) O),
        RingTheory.Sequence.IsRegular (MvPowerSeries (Fin g) O) (List.ofFn f) ∧
        Nonempty ((MvPowerSeries (Fin g) O ⧸ Ideal.span (Set.range f)) ≃ₐ[O] R) :=
  ⟨fun h ↦ ⟨h.finite, h.flat, h.exists_presentation⟩,
    fun ⟨hfin, hflat, hpres⟩ ↦ ⟨hfin, hflat, hpres⟩⟩

namespace IsPowerSeriesCompleteIntersection

variable {O R}

/-- `Algebra.IsPowerSeriesCompleteIntersection` transfers across $\mathcal{O}$-algebra
isomorphisms. -/
theorem of_algEquiv {R' : Type w} [CommRing R'] [Algebra O R']
    [h : IsPowerSeriesCompleteIntersection O R] (e : R ≃ₐ[O] R') :
    IsPowerSeriesCompleteIntersection O R' where
  finite := @Module.Finite.equiv O R R' _ _ _ _ _ h.finite e.toLinearEquiv
  flat := @Module.Flat.of_linearEquiv O R R' _ _ _ _ _ h.flat e.symm.toLinearEquiv
  exists_presentation := by
    obtain ⟨g, f, hreg, ⟨e₀⟩⟩ := h.exists_presentation
    exact ⟨g, f, hreg, ⟨e₀.trans e⟩⟩

variable (O) in
/-- Over any nontrivial commutative ring $\mathcal{O}$, $\mathcal{O}$ itself is a finite flat
relative power-series complete intersection ($g = 0$). -/
instance self [Nontrivial O] : IsPowerSeriesCompleteIntersection O O where
  finite := inferInstance
  flat := inferInstance
  exists_presentation := by
    refine ⟨0, Fin.elim0, ?_, ?_⟩
    · rw [List.ofFn_zero]
      exact RingTheory.Sequence.IsRegular.nil (MvPowerSeries (Fin 0) O) (MvPowerSeries (Fin 0) O)
    · have hspan : Ideal.span (Set.range (Fin.elim0 : Fin 0 → MvPowerSeries (Fin 0) O)) =
          MvPowerSeries.augIdeal O 0 := by
        rw [Set.range_eq_empty, Ideal.span_empty, MvPowerSeries.augIdeal_zero]
      exact ⟨(Ideal.quotientEquivAlgOfEq O hspan).trans
        (MvPowerSeries.quotientAugIdealAlgEquiv O 0)⟩

variable (O) in
/-- Over any nontrivial commutative ring $\mathcal{O}$, the dual-number algebra
$\mathcal{O}[\varepsilon]$ (`DualNumber O`) is a finite flat relative power-series complete
intersection ($g = 1$, presented by $\mathcal{O}\llbracket X_0 \rrbracket / (X_0^2)$). -/
instance dualNumber [Nontrivial O] : IsPowerSeriesCompleteIntersection O (DualNumber O) where
  finite := inferInstance
  flat := Module.Flat.of_linearEquiv (TauCeti.dualNumberBasis O).equivFun
  exists_presentation := by
    refine ⟨1, fun _ ↦ (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) O) ^ 2, ?_, ?_⟩
    · rw [List.ofFn_succ, List.ofFn_zero]
      exact MvPowerSeries.isRegular_X_zero_sq O
    · have hrange :
          Set.range (fun _ : Fin 1 ↦
            (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) O) ^ 2) =
          {(MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) O) ^ 2} := by ext x; simp
      exact ⟨(Ideal.quotientEquivAlgOfEq O (congrArg Ideal.span hrange)).trans
        (MvPowerSeries.quotientSpanXSqDualNumberAlgEquiv O)⟩

end IsPowerSeriesCompleteIntersection

variable {O R}

/-- `Algebra.IsPowerSeriesCompleteIntersection` is invariant under $\mathcal{O}$-algebra
equivalence. -/
theorem isPowerSeriesCompleteIntersection_congr {R' : Type w} [CommRing R'] [Algebra O R']
    (e : R ≃ₐ[O] R') :
    IsPowerSeriesCompleteIntersection O R ↔ IsPowerSeriesCompleteIntersection O R' :=
  ⟨fun h ↦ by have := h; exact IsPowerSeriesCompleteIntersection.of_algEquiv e,
    fun h ↦ by have := h; exact IsPowerSeriesCompleteIntersection.of_algEquiv e.symm⟩

variable (O) in
/-- Over any nontrivial commutative ring $\mathcal{O}$, $\mathcal{O}[\varepsilon]$ is a finite flat
relative power-series complete intersection over $\mathcal{O}$, yet is not reduced (showing in
particular that a finite flat relative complete intersection over a reduced ring need not be
reduced). -/
theorem isPowerSeriesCompleteIntersection_dualNumber_and_not_isReduced [Nontrivial O] :
    IsPowerSeriesCompleteIntersection O (DualNumber O) ∧ ¬ IsReduced (DualNumber O) :=
  ⟨inferInstance, DualNumber.not_isReduced⟩

/-- $\mathbb{Z}/2\mathbb{Z}$ (`ZMod 2`) is not a finite flat relative power-series complete
intersection over $\mathbb{Z}$ because it has nonzero $2$-torsion and therefore fails to be flat
over $\mathbb{Z}$. -/
theorem not_isPowerSeriesCompleteIntersection_int_zmod_two :
    ¬ IsPowerSeriesCompleteIntersection ℤ (ZMod 2) := by
  intro hci
  have : Module.Flat ℤ (ZMod 2) := hci.flat
  have : Module.IsTorsionFree ℤ (ZMod 2) := inferInstance
  have hreg : IsSMulRegular (ZMod 2) (2 : ℤ) := IsSMulRegular.of_ne_zero (by decide)
  have hsmul : (2 : ℤ) • (1 : ZMod 2) = (2 : ℤ) • (0 : ZMod 2) := by decide
  exact one_ne_zero (hreg hsmul)

end Algebra

/-! ### 2. Cayley–Hamilton annihilator descent and the patching isomorphism -/

namespace Ideal

/-- A ring homomorphism $\pi : R_\infty \to R$ maps any ideal contained in the nilradical of
$R_\infty$ into the nilradical of $R$. -/
theorem map_le_nilradical_of_le_nilradical {R_inf R : Type*} [CommRing R_inf] [CommRing R]
    (π : R_inf →+* R) {J : Ideal R_inf} (hJ : J ≤ nilradical R_inf) :
    J.map π ≤ nilradical R :=
  Ideal.map_le_iff_le_comap.mpr fun _ hx ↦ mem_nilradical.mpr ((mem_nilradical.mp (hJ hx)).map π)

end Ideal

namespace Module

/-- **Inductive Cayley–Hamilton determinant trick**: if $M$ is a finitely generated $R$-module,
$I \triangleleft R$ is an ideal, and $x \in R$ satisfies $x M \subseteq I M$, then there exist
$k \in \mathbb{N}$ and $z \in \mathrm{ann}_R(M)$ such that $z - x^k \in I$. -/
theorem exists_mem_annihilator_and_sub_pow_mem {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] (I : Ideal R) {x : R}
    (hx : ∀ m : M, x • m ∈ I • (⊤ : Submodule R M)) :
    ∃ (k : ℕ) (z : R), z ∈ Module.annihilator R M ∧ z - x ^ k ∈ I := by
  classical
  obtain ⟨s, hs⟩ := Module.finite_def.mp ‹Module.Finite R M›
  have hinit : ∃ (k : ℕ) (z : R),
      z - x ^ k ∈ I ∧ ∀ m : M, z • m ∈ I • Submodule.span R (s : Set M) :=
    ⟨1, x, by simp, fun m ↦ by simpa [hs] using hx m⟩
  clear hx hs
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨k, z, hzx, hzm⟩ := hinit
    refine ⟨k, z, Module.mem_annihilator.mpr fun m ↦ ?_, hzx⟩
    have hm := hzm m
    rwa [Finset.coe_empty, Submodule.span_empty, Submodule.smul_bot, Submodule.mem_bot] at hm
  | insert m₀ s hm₀ ih =>
    obtain ⟨k, z, hzx, hzm⟩ := hinit
    have hspan_ins :
        I • Submodule.span R (↑(insert m₀ s) : Set M) =
          I • Submodule.span R {m₀} ⊔ I • Submodule.span R (s : Set M) := by
      rw [Finset.coe_insert, ← Set.singleton_union, Submodule.span_union, Submodule.smul_sup]
    obtain ⟨y₀, hy₀, w₀, hw₀, hyw₀⟩ := Submodule.mem_sup.mp (hspan_ins ▸ hzm m₀)
    obtain ⟨c, hcI, rfl⟩ := Submodule.mem_smul_span_singleton.mp hy₀
    have hm₀_sub : (z - c) • m₀ ∈ I • Submodule.span R (s : Set M) := by
      have heq : (z - c) • m₀ = w₀ := by rw [sub_smul, ← hyw₀, add_sub_cancel_left]
      exact heq ▸ hw₀
    refine ih ⟨k + k, (z - c) * z, ?_, fun m ↦ ?_⟩
    · have h : (z - c) * z - x ^ (k + k) =
          (z - x ^ k - c) * z + x ^ k * (z - x ^ k) := by rw [pow_add]; ring
      rw [h]
      exact I.add_mem (I.mul_mem_right z (I.sub_mem hzx hcI)) (I.mul_mem_left (x ^ k) hzx)
    · obtain ⟨y, hy, w, hw, hyw⟩ := Submodule.mem_sup.mp (hspan_ins ▸ hzm m)
      obtain ⟨d, -, rfl⟩ := Submodule.mem_smul_span_singleton.mp hy
      have hmul : ((z - c) * z) • m = d • ((z - c) • m₀) + (z - c) • w := by
        rw [mul_smul, ← hyw, smul_add, smul_comm (z - c) d]
      rw [hmul]
      exact Submodule.add_mem _ (Submodule.smul_mem _ d hm₀_sub)
        (Submodule.smul_mem _ (z - c) hw)

/-- Whenever $\mathrm{ann}_{R_\infty}(M_\infty) \subseteq \sqrt{0}_{R_\infty}$, its image under any
ring homomorphism $\pi : R_\infty \to R$ lies in $\sqrt{0}_R$. -/
theorem map_annihilator_le_nilradical_of_le_nilradical {R_inf R M_inf : Type*}
    [CommRing R_inf] [CommRing R] [AddCommGroup M_inf] [Module R_inf M_inf]
    (π : R_inf →+* R) (hann : Module.annihilator R_inf M_inf ≤ nilradical R_inf) :
    (Module.annihilator R_inf M_inf).map π ≤ nilradical R :=
  Ideal.map_le_nilradical_of_le_nilradical π hann

/-- **Coinvariant nilradical criterion**: if $\pi : R_\infty \to R$ vanishes on $I \triangleleft
R_\infty$, $M_\infty$ is a finitely generated $R_\infty$-module with
$\pi(\mathrm{ann}_{R_\infty}(M_\infty)) \subseteq \sqrt{0}_R$, and $x \in R_\infty$ satisfies
$x M_\infty \subseteq I M_\infty$, then $\pi(x) \in \sqrt{0}_R$. -/
theorem mem_nilradical_of_smul_mem_smul_top {R_inf R M_inf : Type*}
    [CommRing R_inf] [CommRing R] (π : R_inf →+* R) {I : Ideal R_inf} (hI : I ≤ RingHom.ker π)
    [AddCommGroup M_inf] [Module R_inf M_inf] [Module.Finite R_inf M_inf]
    (hann : (Module.annihilator R_inf M_inf).map π ≤ nilradical R) {x : R_inf}
    (hx : ∀ m : M_inf, x • m ∈ I • (⊤ : Submodule R_inf M_inf)) :
    π x ∈ nilradical R := by
  obtain ⟨k, z, hz_ann, hzx⟩ := exists_mem_annihilator_and_sub_pow_mem I hx
  have hπ_eq : π x ^ k = π z := by
    have hzero : π (z - x ^ k) = 0 := hI hzx
    rw [map_sub, map_pow, sub_eq_zero] at hzero
    exact hzero.symm
  obtain ⟨n, hn⟩ := mem_nilradical.mp (hann (Ideal.mem_map_of_mem π hz_ann))
  exact mem_nilradical.mpr ⟨k * n, by rw [pow_mul, hπ_eq, hn]⟩

end Module

namespace AlgHom

section Patching

variable {O R_inf R T M_inf M : Type*} [CommRing O] [CommRing R_inf] [CommRing R] [CommRing T]
variable [IsReduced T] [Algebra O R_inf] [Algebra O R] [Algebra O T]
variable [AddCommGroup M_inf] [Module R_inf M_inf] [Module.Finite R_inf M_inf]
variable [AddCommGroup M] [Module T M]

/-- **Patching kernel equality**: if $\pi : R_\infty \twoheadrightarrow R$ is a surjective
$\mathcal{O}$-algebra homomorphism with $\pi(\mathrm{ann}_{R_\infty}(M_\infty)) \subseteq
\sqrt{0}_R$, $\varphi : R \to \mathbb{T}$ is an $\mathcal{O}$-algebra homomorphism into a reduced
$\mathcal{O}$-algebra $\mathbb{T}$, and $\iota : M_\infty / \ker(\pi) M_\infty \hookrightarrow M$
is an injective additive map satisfying $\iota(\overline{x \cdot m}) = \varphi(\pi(x)) \cdot
\iota(\overline{m})$, then $\ker(\varphi) = \sqrt{0}_R$. -/
theorem patching_ker_eq_nilradical (π : R_inf →ₐ[O] R) (hπ : Function.Surjective π)
    (φ : R →ₐ[O] T) (hann : (Module.annihilator R_inf M_inf).map π.toRingHom ≤ nilradical R)
    (ι : (M_inf ⧸ (RingHom.ker π.toRingHom • (⊤ : Submodule R_inf M_inf))) →+ M)
    (hι : Function.Injective ι) (hintertwine : ∀ (x : R_inf) (m : M_inf),
      ι (Submodule.Quotient.mk (x • m)) = φ (π x) • ι (Submodule.Quotient.mk m)) :
    RingHom.ker φ.toRingHom = nilradical R := by
  refine le_antisymm (fun r hr ↦ ?_) fun r hr ↦
    RingHom.mem_ker.mpr ((mem_nilradical.mp hr).map φ.toRingHom).eq_zero
  obtain ⟨x, rfl⟩ := hπ r
  refine Module.mem_nilradical_of_smul_mem_smul_top π.toRingHom le_rfl hann fun m ↦ ?_
  rw [← Submodule.Quotient.mk_eq_zero]
  have hr0 : φ (π x) = 0 := hr
  exact hι (by rw [hintertwine x m, hr0, zero_smul, map_zero])

/-- When $M$ is moreover a faithful $\mathbb{T}$-module (`[FaithfulSMul T M]`), an element
$r \in R$ acts trivially via $\varphi(r)$ on $M$ if and only if $r \in \sqrt{0}_R$. -/
theorem patching_smul_eq_zero_iff_mem_nilradical [FaithfulSMul T M]
    (π : R_inf →ₐ[O] R) (hπ : Function.Surjective π) (φ : R →ₐ[O] T)
    (hann : (Module.annihilator R_inf M_inf).map π.toRingHom ≤ nilradical R)
    (ι : (M_inf ⧸ (RingHom.ker π.toRingHom • (⊤ : Submodule R_inf M_inf))) →+ M)
    (hι : Function.Injective ι) (hintertwine : ∀ (x : R_inf) (m : M_inf),
      ι (Submodule.Quotient.mk (x • m)) = φ (π x) • ι (Submodule.Quotient.mk m)) (r : R) :
    (∀ m : M, φ r • m = 0) ↔ r ∈ nilradical R := by
  rw [← patching_ker_eq_nilradical π hπ φ hann ι hι hintertwine, RingHom.mem_ker,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  exact ⟨fun h ↦ eq_of_smul_eq_smul fun m : M ↦ by rw [h m, zero_smul],
    fun h m ↦ by rw [h, zero_smul]⟩

/-- **The Taylor–Wiles–Kisin patching $R^{\mathrm{red}} \simeq_{\mathcal{O}} \mathbb{T}$
isomorphism**: under the hypotheses of `AlgHom.patching_ker_eq_nilradical`, a surjective
$\mathcal{O}$-algebra homomorphism $\varphi : R \twoheadrightarrow \mathbb{T}$ onto a reduced
$\mathcal{O}$-algebra $\mathbb{T}$ descends to a canonical $\mathcal{O}$-algebra isomorphism
$R / \sqrt{0}_R \xrightarrow{\sim} \mathbb{T}$. -/
noncomputable def patchingReducedAlgEquiv (π : R_inf →ₐ[O] R) (hπ : Function.Surjective π)
    (φ : R →ₐ[O] T) (hφ : Function.Surjective φ)
    (hann : (Module.annihilator R_inf M_inf).map π.toRingHom ≤ nilradical R)
    (ι : (M_inf ⧸ (RingHom.ker π.toRingHom • (⊤ : Submodule R_inf M_inf))) →+ M)
    (hι : Function.Injective ι) (hintertwine : ∀ (x : R_inf) (m : M_inf),
      ι (Submodule.Quotient.mk (x • m)) = φ (π x) • ι (Submodule.Quotient.mk m)) :
    (R ⧸ nilradical R) ≃ₐ[O] T :=
  (Ideal.quotientEquivAlgOfEq O
    (patching_ker_eq_nilradical π hπ φ hann ι hι hintertwine).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hφ)

/-- Definitional unfolding of `AlgHom.patchingReducedAlgEquiv`. -/
theorem patchingReducedAlgEquiv_def (π : R_inf →ₐ[O] R) (hπ : Function.Surjective π)
    (φ : R →ₐ[O] T) (hφ : Function.Surjective φ)
    (hann : (Module.annihilator R_inf M_inf).map π.toRingHom ≤ nilradical R)
    (ι : (M_inf ⧸ (RingHom.ker π.toRingHom • (⊤ : Submodule R_inf M_inf))) →+ M)
    (hι : Function.Injective ι) (hintertwine : ∀ (x : R_inf) (m : M_inf),
      ι (Submodule.Quotient.mk (x • m)) = φ (π x) • ι (Submodule.Quotient.mk m)) :
    patchingReducedAlgEquiv π hπ φ hφ hann ι hι hintertwine =
      (Ideal.quotientEquivAlgOfEq O
        (patching_ker_eq_nilradical π hπ φ hann ι hι hintertwine).symm).trans
        (Ideal.quotientKerAlgEquivOfSurjective hφ) := rfl

/-- Action of `AlgHom.patchingReducedAlgEquiv` on nilradical quotient classes. -/
@[simp, grind =]
theorem patchingReducedAlgEquiv_mk (π : R_inf →ₐ[O] R) (hπ : Function.Surjective π)
    (φ : R →ₐ[O] T) (hφ : Function.Surjective φ)
    (hann : (Module.annihilator R_inf M_inf).map π.toRingHom ≤ nilradical R)
    (ι : (M_inf ⧸ (RingHom.ker π.toRingHom • (⊤ : Submodule R_inf M_inf))) →+ M)
    (hι : Function.Injective ι) (hintertwine : ∀ (x : R_inf) (m : M_inf),
      ι (Submodule.Quotient.mk (x • m)) = φ (π x) • ι (Submodule.Quotient.mk m)) (r : R) :
    patchingReducedAlgEquiv π hπ φ hφ hann ι hι hintertwine
        (Ideal.Quotient.mk (nilradical R) r) = φ r := rfl

/-- Action of `(AlgHom.patchingReducedAlgEquiv ...).symm` on images of $\varphi$. -/
@[simp, grind =]
theorem patchingReducedAlgEquiv_symm_apply (π : R_inf →ₐ[O] R) (hπ : Function.Surjective π)
    (φ : R →ₐ[O] T) (hφ : Function.Surjective φ)
    (hann : (Module.annihilator R_inf M_inf).map π.toRingHom ≤ nilradical R)
    (ι : (M_inf ⧸ (RingHom.ker π.toRingHom • (⊤ : Submodule R_inf M_inf))) →+ M)
    (hι : Function.Injective ι) (hintertwine : ∀ (x : R_inf) (m : M_inf),
      ι (Submodule.Quotient.mk (x • m)) = φ (π x) • ι (Submodule.Quotient.mk m)) (r : R) :
    (patchingReducedAlgEquiv π hπ φ hφ hann ι hι hintertwine).symm (φ r) =
      Ideal.Quotient.mk (nilradical R) r :=
  (patchingReducedAlgEquiv π hπ φ hφ hann ι hι hintertwine).symm_apply_eq.mpr rfl

end Patching

end AlgHom

/-! ### 3. Generic-fiber reducedness, étale cotangent vanishing, and lift rigidity -/

namespace IsFractionRing

/-- **Base-change reducedness over fraction rings**: if $E$ is a fraction ring of a commutative
ring $\mathcal{O}$ (in particular, the fraction field of an integral domain $\mathcal{O}$) and $R$
is a reduced commutative $\mathcal{O}$-algebra, then $E \otimes_{\mathcal{O}} R$ is reduced. -/
instance isReduced_tensorProduct (O E R : Type*) [CommRing O] [CommRing E] [Algebra O E]
    [IsFractionRing O E] [CommRing R] [Algebra O R] [IsReduced R] :
    IsReduced (E ⊗[O] R) := by
  have : IsReduced (O ⊗[O] R) :=
    isReduced_of_injective (Algebra.TensorProduct.lid O R)
      (Algebra.TensorProduct.lid O R).injective
  exact TauCeti.isReduced_tensorProduct_of_isLocalization (nonZeroDivisors O) E R

end IsFractionRing

namespace Ideal

/-- Every ideal $I$ of a reduced Artinian commutative ring $A$ is idempotent ($I^2 = I$). -/
theorem isIdempotentElem_of_isArtinianRing_of_isReduced {A : Type*} [CommRing A]
    [IsArtinianRing A] [IsReduced A] (I : Ideal A) :
    IsIdempotentElem I := by
  rw [IsIdempotentElem, ← sq]
  refine le_antisymm (Ideal.pow_le_self two_ne_zero) fun r hr ↦ ?_
  obtain ⟨n, a, ha⟩ := IsArtinian.exists_pow_succ_smul_dvd r (1 : A)
  have hzero : (r * (1 - r * a)) ^ (n + 1) = 0 := by
    have ha' : r ^ n * (1 - r * a) = 0 := by
      have hsmul : r ^ (n + 1) * a = r ^ n := by simpa [smul_eq_mul] using ha
      calc r ^ n * (1 - r * a) = r ^ n - r ^ (n + 1) * a := by rw [pow_succ]; ring
        _ = 0 := sub_eq_zero.mpr hsmul.symm
    calc (r * (1 - r * a)) ^ (n + 1)
        = r * (r ^ n * (1 - r * a)) * (1 - r * a) ^ n := by rw [mul_pow, pow_succ']; ring
      _ = 0 := by rw [ha', mul_zero, zero_mul]
  have hra : r = r * (r * a) :=
    sub_eq_zero.mp (by simpa [mul_sub, mul_one] using IsNilpotent.eq_zero ⟨n + 1, hzero⟩)
  rw [hra, sq]
  exact Ideal.mul_mem_mul hr (I.mul_mem_right a hr)

/-- Every ideal $I$ of a reduced Artinian commutative ring $A$ satisfies $I = I^2$. -/
theorem eq_sq_of_isArtinianRing_of_isReduced {A : Type*} [CommRing A]
    [IsArtinianRing A] [IsReduced A] (I : Ideal A) :
    I = I ^ 2 := by rw [sq, (isIdempotentElem_of_isArtinianRing_of_isReduced I).eq]

/-- Over a field $E$, every ideal $I$ of a reduced finite-dimensional commutative $E$-algebra $A$
satisfies $I = I^2$. -/
theorem eq_sq_of_finiteDimensional_of_isReduced (E : Type*) [Field E] {A : Type*} [CommRing A]
    [Algebra E A] [FiniteDimensional E A] [IsReduced A] (I : Ideal A) :
    I = I ^ 2 := by
  have : IsArtinianRing A := isArtinian_of_tower E inferInstance
  exact eq_sq_of_isArtinianRing_of_isReduced I

/-- Over a field $E$, the cotangent module $I / I^2$ (`Ideal.Cotangent`) of any ideal $I$ in a
reduced finite-dimensional commutative $E$-algebra $A$ is trivial (`Subsingleton`). -/
theorem subsingleton_cotangent_of_finiteDimensional_of_isReduced (E : Type*) [Field E]
    {A : Type*} [CommRing A] [Algebra E A] [FiniteDimensional E A] [IsReduced A] (I : Ideal A) :
    Subsingleton I.Cotangent := by
  have : IsArtinianRing A := isArtinian_of_tower E inferInstance
  exact I.cotangent_subsingleton_iff.mpr (isIdempotentElem_of_isArtinianRing_of_isReduced I)

/-- Over a field $E$, Mazur's reduced tangent space $\mathrm{Hom}_E(I / I^2, E)$
(`Ideal.ReducedTangent E`) of any ideal $I$ in a reduced finite-dimensional commutative
$E$-algebra $A$ is trivial (`Subsingleton`). -/
theorem subsingleton_reducedTangent_of_finiteDimensional_of_isReduced (E : Type*) [Field E]
    {A : Type*} [CommRing A] [Algebra E A] [FiniteDimensional E A] [IsReduced A] (I : Ideal A) :
    Subsingleton (I.ReducedTangent E) := by
  have := subsingleton_cotangent_of_finiteDimensional_of_isReduced E I
  infer_instance

end Ideal

namespace AlgHom

section InfinitesimalLift

variable {E A : Type*} [CommRing E] [CommRing A] [Algebra E A]

private theorem fst_apply_of_fstHom_comp_eq {x : A →ₐ[E] E} {xTilde : A →ₐ[E] DualNumber E}
    (hxTilde : (TrivSqZeroExt.fstHom E E E).comp xTilde = x) (a : A) :
    (xTilde a).fst = x a := DFunLike.congr_fun hxTilde a

private theorem fst_eq_zero_of_mem_ker {x : A →ₐ[E] E} {xTilde : A →ₐ[E] DualNumber E}
    (hxTilde : (TrivSqZeroExt.fstHom E E E).comp xTilde = x) {u : A}
    (hu : u ∈ RingHom.ker x.toRingHom) :
    (xTilde u).fst = 0 := (fst_apply_of_fstHom_comp_eq hxTilde u).trans hu

/-- **Square-kernel vanishing of infinitesimal lifts**: if $\tilde{x} : A \to_E E[\varepsilon]$
lifts $x : A \to_E E$ along $\mathrm{fst} : E[\varepsilon] \to_E E$, then the $\varepsilon$-part
$(\tilde{x}(z)).\mathrm{snd}$ vanishes for every $z \in \ker(x)^2$. -/
theorem snd_eq_zero_of_mem_ker_sq {x : A →ₐ[E] E} {xTilde : A →ₐ[E] DualNumber E}
    (hxTilde : (TrivSqZeroExt.fstHom E E E).comp xTilde = x) {z : A}
    (hz : z ∈ RingHom.ker x.toRingHom ^ 2) :
    (xTilde z).snd = 0 := by
  rw [sq] at hz
  refine Submodule.mul_induction_on hz (fun u hu v hv ↦ ?_) (fun y w hy hw ↦ ?_)
  · rw [map_mul, TrivSqZeroExt.snd_mul, fst_eq_zero_of_mem_ker hxTilde hu,
      fst_eq_zero_of_mem_ker hxTilde hv]; simp
  · rw [map_add, TrivSqZeroExt.snd_add, hy, hw, add_zero]

/-- $E$-linear map $\mathfrak{p} \to_E E$ sending $u \in \ker(x)$ to the $\varepsilon$-coordinate
$(\tilde{x}(u)).\mathrm{snd}$ of an $E[\varepsilon]$-lift $\tilde{x}$ of $x : A \to_E E$. -/
def dualNumberLiftCotangentLinearMap (x : A →ₐ[E] E) (xTilde : A →ₐ[E] DualNumber E) :
    (RingHom.ker (RingHomClass.toRingHom x)).restrictScalars E →ₗ[E] E :=
  (TrivSqZeroExt.sndHom E E).comp
    (xTilde.toLinearMap.comp ((RingHom.ker (RingHomClass.toRingHom x)).restrictScalars E).subtype)

/-- Definitional unfolding of `AlgHom.dualNumberLiftCotangentLinearMap`. -/
theorem dualNumberLiftCotangentLinearMap_def (x : A →ₐ[E] E) (xTilde : A →ₐ[E] DualNumber E) :
    dualNumberLiftCotangentLinearMap x xTilde =
      (TrivSqZeroExt.sndHom E E).comp (xTilde.toLinearMap.comp
        ((RingHom.ker (RingHomClass.toRingHom x)).restrictScalars E).subtype) := rfl

/-- Evaluation of `AlgHom.dualNumberLiftCotangentLinearMap` on elements of $\ker(x)$. -/
@[grind =]
theorem dualNumberLiftCotangentLinearMap_apply (x : A →ₐ[E] E) (xTilde : A →ₐ[E] DualNumber E)
    (u : (RingHom.ker (RingHomClass.toRingHom x)).restrictScalars E) :
    dualNumberLiftCotangentLinearMap x xTilde u = (xTilde u.1).snd := rfl

/-- **Reduced-tangent differential of an $E[\varepsilon]$-lift**: over any commutative ring $E$ and
commutative $E$-algebra $A$, an $E$-algebra lift $\tilde{x} : A \to_E E[\varepsilon]$ of
$x : A \to_E E$ along $\mathrm{fst}$ induces an $E$-linear functional
$\partial\tilde{x} \in \mathrm{Hom}_E(\mathfrak{p}/\mathfrak{p}^2, E)$
(`(RingHom.ker x.toRingHom).ReducedTangent E`) sending $\bar{u}$ to
$(\tilde{x}(u)).\mathrm{snd}$. -/
def dualNumberLiftReducedTangent (x : A →ₐ[E] E) (xTilde : A →ₐ[E] DualNumber E)
    (hxTilde : (TrivSqZeroExt.fstHom E E E).comp xTilde = x) :
    (RingHom.ker (RingHomClass.toRingHom x)).ReducedTangent E :=
  ((RingHom.ker (RingHomClass.toRingHom x) • ⊤ :
      Submodule A (RingHom.ker (RingHomClass.toRingHom x))).restrictScalars E).liftQ
    (dualNumberLiftCotangentLinearMap x xTilde) fun u hu ↦
      snd_eq_zero_of_mem_ker_sq hxTilde
        (((RingHom.ker (RingHomClass.toRingHom x)).toCotangent_eq_zero u).mp
          ((Submodule.Quotient.mk_eq_zero _).mpr hu))

/-- Definitional unfolding of `AlgHom.dualNumberLiftReducedTangent` via `Submodule.liftQ`. -/
theorem dualNumberLiftReducedTangent_def (x : A →ₐ[E] E) (xTilde : A →ₐ[E] DualNumber E)
    (hxTilde : (TrivSqZeroExt.fstHom E E E).comp xTilde = x) :
    dualNumberLiftReducedTangent x xTilde hxTilde =
      ((RingHom.ker (RingHomClass.toRingHom x) • ⊤ :
          Submodule A (RingHom.ker (RingHomClass.toRingHom x))).restrictScalars E).liftQ
        (dualNumberLiftCotangentLinearMap x xTilde)
        (fun u hu ↦ snd_eq_zero_of_mem_ker_sq hxTilde
          (((RingHom.ker (RingHomClass.toRingHom x)).toCotangent_eq_zero u).mp
            ((Submodule.Quotient.mk_eq_zero _).mpr hu))) := rfl

/-- Evaluation of `AlgHom.dualNumberLiftReducedTangent` on cotangent classes. -/
@[simp, grind =]
theorem dualNumberLiftReducedTangent_toCotangent (x : A →ₐ[E] E)
    (xTilde : A →ₐ[E] DualNumber E)
    (hxTilde : (TrivSqZeroExt.fstHom E E E).comp xTilde = x)
    (u : RingHom.ker (RingHomClass.toRingHom x)) :
    dualNumberLiftReducedTangent x xTilde hxTilde
        ((RingHom.ker (RingHomClass.toRingHom x)).toCotangent u) =
      (xTilde u.1).snd := rfl

/-- The constant scalar lift $\mathrm{inl} \circ x : A \to_E E[\varepsilon]$ has zero
reduced-tangent differential. -/
@[simp]
theorem dualNumberLiftReducedTangent_inlAlgHom_comp (x : A →ₐ[E] E)
    (h : (TrivSqZeroExt.fstHom E E E).comp ((TrivSqZeroExt.inlAlgHom E E E).comp x) = x := by
      ext; rfl) :
    dualNumberLiftReducedTangent x ((TrivSqZeroExt.inlAlgHom E E E).comp x) h = 0 := by
  ext q
  obtain ⟨u, rfl⟩ := (RingHom.ker x.toRingHom).toCotangent_surjective q
  exact TrivSqZeroExt.snd_inl E (x u.1)

/-- Two $E$-algebra lifts $\tilde{x}_1, \tilde{x}_2 : A \to_E E[\varepsilon]$ of $x : A \to_E E$
have equal reduced-tangent differentials if and only if $\tilde{x}_1 = \tilde{x}_2$. -/
@[simp]
theorem dualNumberLiftReducedTangent_eq_iff (x : A →ₐ[E] E)
    {xTilde₁ xTilde₂ : A →ₐ[E] DualNumber E}
    (h₁ : (TrivSqZeroExt.fstHom E E E).comp xTilde₁ = x)
    (h₂ : (TrivSqZeroExt.fstHom E E E).comp xTilde₂ = x) :
    dualNumberLiftReducedTangent x xTilde₁ h₁ =
        dualNumberLiftReducedTangent x xTilde₂ h₂ ↔
      xTilde₁ = xTilde₂ := by
  refine ⟨fun hdiff ↦ ?_, fun h ↦ by subst h; rfl⟩
  ext a
  · exact (fst_apply_of_fstHom_comp_eq h₁ a).trans (fst_apply_of_fstHom_comp_eq h₂ a).symm
  · have hu : a - algebraMap E A (x a) ∈ RingHom.ker x.toRingHom := by
      rw [RingHom.mem_ker, map_sub, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    have heval : (xTilde₁ (a - algebraMap E A (x a))).snd =
        (xTilde₂ (a - algebraMap E A (x a))).snd :=
      DFunLike.congr_fun hdiff ((RingHom.ker x.toRingHom).toCotangent ⟨_, hu⟩)
    rw [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes] at heval
    simpa [TrivSqZeroExt.algebraMap_eq_inl] using heval

end InfinitesimalLift

section CotangentRigidity

variable {E A : Type*} [Field E] [CommRing A] [Algebra E A] [FiniteDimensional E A] [IsReduced A]

/-- Over a field $E$, for any $E$-algebra homomorphism $x : A \to_E E$ from a reduced
finite-dimensional commutative $E$-algebra $A$, the kernel $\mathfrak{p} = \ker(x)$ satisfies
$\mathfrak{p} = \mathfrak{p}^2$. -/
theorem ker_eq_ker_sq_of_finiteDimensional_of_isReduced (x : A →ₐ[E] E) :
    RingHom.ker x.toRingHom = RingHom.ker x.toRingHom ^ 2 :=
  Ideal.eq_sq_of_finiteDimensional_of_isReduced E (RingHom.ker x.toRingHom)

/-- Over a field $E$, the cotangent space $\mathfrak{p}/\mathfrak{p}^2$ of $\mathfrak{p} = \ker(x)$
for $x : A \to_E E$ on a reduced finite-dimensional commutative $E$-algebra $A$ vanishes. -/
theorem subsingleton_ker_cotangent_of_finiteDimensional_of_isReduced (x : A →ₐ[E] E) :
    Subsingleton (RingHom.ker x.toRingHom).Cotangent :=
  Ideal.subsingleton_cotangent_of_finiteDimensional_of_isReduced E (RingHom.ker x.toRingHom)

/-- Over a field $E$, the reduced tangent space $\mathrm{Hom}_E(\mathfrak{p}/\mathfrak{p}^2, E)$ of
$\mathfrak{p} = \ker(x)$ for $x : A \to_E E$ on a reduced finite-dimensional commutative
$E$-algebra $A$ vanishes. -/
theorem subsingleton_ker_reducedTangent_of_finiteDimensional_of_isReduced (x : A →ₐ[E] E) :
    Subsingleton ((RingHom.ker x.toRingHom).ReducedTangent E) :=
  Ideal.subsingleton_reducedTangent_of_finiteDimensional_of_isReduced E (RingHom.ker x.toRingHom)

/-- **Infinitesimal $E[\varepsilon]$-lift uniqueness**: when $E$ is a field and $A$ is a reduced
finite-dimensional commutative $E$-algebra, every $E$-algebra homomorphism
$\tilde{x} : A \to_E E[\varepsilon]$ lifting $x : A \to_E E$ along $\mathrm{fst}$ equals the
constant scalar lift $\mathrm{inl} \circ x$. -/
theorem eq_inlAlgHom_comp_of_fstHom_comp_eq (x : A →ₐ[E] E) {xTilde : A →ₐ[E] DualNumber E}
    (hxTilde : (TrivSqZeroExt.fstHom E E E).comp xTilde = x) :
    xTilde = (TrivSqZeroExt.inlAlgHom E E E).comp x := by
  have : Subsingleton ((RingHom.ker (RingHomClass.toRingHom x)).ReducedTangent E) :=
    Ideal.subsingleton_reducedTangent_of_finiteDimensional_of_isReduced E _
  exact (dualNumberLiftReducedTangent_eq_iff x hxTilde (by ext; rfl)).mp (Subsingleton.elim _ _)

/-- The subtype of $E$-algebra lifts of $x : A \to_E E$ to $E[\varepsilon]$ is a `Subsingleton`
when $E$ is a field and $A$ is reduced and finite-dimensional over $E$. -/
instance subsingleton_subtype_dualNumber_lift (x : A →ₐ[E] E) :
    Subsingleton {xTilde : A →ₐ[E] DualNumber E //
      (TrivSqZeroExt.fstHom E E E).comp xTilde = x} :=
  ⟨fun ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ Subtype.ext
    ((eq_inlAlgHom_comp_of_fstHom_comp_eq x h₁).trans
      (eq_inlAlgHom_comp_of_fstHom_comp_eq x h₂).symm)⟩

/-- **Selmer tangent vanishing (lift-set form)**: if $E$ is a field, $A$ is a reduced
finite-dimensional commutative $E$-algebra, $x : A \to_E E$ is an $E$-algebra homomorphism, and
$S$ admits an injective map into the set of $E$-algebra lifts of $x$ to $E[\varepsilon]$, then $S$
is a `Subsingleton`. -/
theorem subsingleton_of_injective_dualNumber_lift (x : A →ₐ[E] E) {S : Type*}
    (f : S → {xTilde : A →ₐ[E] DualNumber E // (TrivSqZeroExt.fstHom E E E).comp xTilde = x})
    (hf : Function.Injective f) : Subsingleton S := hf.subsingleton

/-- **Selmer tangent vanishing (reduced-tangent form)**: if $E$ is a field, $A$ is a reduced
finite-dimensional commutative $E$-algebra, $x : A \to_E E$ is an $E$-algebra homomorphism, and an
$E$-module $S$ admits an injective $E$-linear map into
$\mathrm{Hom}_E(\mathfrak{p}/\mathfrak{p}^2, E)$ (`(RingHom.ker x.toRingHom).ReducedTangent E`),
then $S$ is trivial (`Subsingleton S`). -/
theorem subsingleton_of_injective_reducedTangent (x : A →ₐ[E] E) {S : Type*}
    [AddCommMonoid S] [Module E S] (f : S →ₗ[E] (RingHom.ker x.toRingHom).ReducedTangent E)
    (hf : Function.Injective f) : Subsingleton S := by
  have : Subsingleton ((RingHom.ker x.toRingHom).ReducedTangent E) :=
    subsingleton_ker_reducedTangent_of_finiteDimensional_of_isReduced x
  exact hf.subsingleton

end CotangentRigidity

end AlgHom
