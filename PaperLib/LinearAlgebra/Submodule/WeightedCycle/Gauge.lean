module

public import TauCeti.LinearAlgebra.FixedSubmodule
public import TauCeti.LinearAlgebra.WeightedCycle.Basic

/-!
# Coboundary Gauge Equivalence and Monodromy Classification of Weighted Cycles

This module develops the coboundary gauge action of coordinatewise unit scalings on weighted cyclic
shift operators `TauCeti.WeightedCycle.linearMap` and proves the complete monodromy classification
of unit-weighted cycles over commutative semirings:
1. **Diagonal unit scaling and coboundary gauge action**: coordinatewise scaling `diagonalEquiv` by
   `g : Fin (n + 1) → Aˣ`, the coboundary gauge action `gaugeTransform g a` sending `i` to
   `↑(g (finRotate (n + 1) i) * (g i)⁻¹) * a i`, the resulting gauge equivalence relation
   `IsGaugeEquivalent` and setoid `gaugeSetoid`, and the concentrated weight tuple
   `concentratedWeights μ` supported on the closing edge `Fin.last n`.
2. **Monodromy invariance and operator intertwining**: invariance of the cycle monodromy `∏ i, a i`
   under `gaugeTransform` for arbitrary (not necessarily invertible) weights, intertwining of
   `linearMap a` and `linearMap (gaugeTransform g a)` by `diagonalEquiv g`, the induced linear
   equivalence `fixedGaugeEquiv` on fixed submodules, and compatibility with
   `fixedEquivOfProdEqOne` and `fixedEquivTorsion`.
3. **Monodromy classification and coboundary trivialization**: the inverse prefix-product gauge
   `prefixGauge a` concentrating any unit-weighted tuple onto its closing edge, classification of
   gauge equivalence classes of unit-weighted cycles by their monodromy `∏ i, a i`, and explicit
   conjugation of `linearMap (fun i ↦ (a i : A))` to the unweighted cyclic shift `linearMap 1`
   whenever `∏ i, a i = 1`.
4. **Non-vacuity and sharpness witnesses**: concrete positive and negative unit-weight witnesses on
   `Fin 2 → ℤ`, together with a non-unit sharpness counterexample exhibiting two weight tuples on
   `Fin 2 → ℤ` with equal monodromy `0` that are neither gauge-equivalent nor intertwined by any
   `ℤ`-linear automorphism of `Fin 2 → ℤ`.

## Main declarations

- `PaperLib.WeightedCycle.diagonalEquiv`: coordinatewise unit scaling `(Fin (n + 1) → M) ≃ₗ[A]
  (Fin (n + 1) → M)`.
- `PaperLib.WeightedCycle.gaugeTransform`: coboundary gauge action of `Fin (n + 1) → Aˣ` on cycle
  weights `Fin (n + 1) → A`.
- `PaperLib.WeightedCycle.IsGaugeEquivalent`, `PaperLib.WeightedCycle.gaugeSetoid`: coboundary gauge
  equivalence relation and setoid on `Fin (n + 1) → A`.
- `PaperLib.WeightedCycle.concentratedWeights`: cycle weights equal to `1` away from `Fin.last n`
  and `μ` at `Fin.last n`.
- `PaperLib.WeightedCycle.prod_gaugeTransform`, `PaperLib.WeightedCycle.IsGaugeEquivalent.prod_eq`:
  invariance of cycle monodromy under coboundary gauge transformations.
- `PaperLib.WeightedCycle.diagonalEquiv_comp_linearMap`,
  `PaperLib.WeightedCycle.fixedGaugeEquiv`,
  `PaperLib.WeightedCycle.fixedEquivTorsion_fixedGaugeEquiv`: operator intertwining and induced
  fixed-submodule equivalence under `diagonalEquiv`.
- `PaperLib.WeightedCycle.prefixGauge`, `PaperLib.WeightedCycle.gaugeTransform_prefixGauge`,
  `PaperLib.WeightedCycle.isGaugeEquivalent_concentratedWeights`: concentration of unit weights onto
  `Fin.last n` via inverse prefix products.
- `PaperLib.WeightedCycle.isGaugeEquivalent_coe_units_iff_prod_coe_eq`,
  `PaperLib.WeightedCycle.isGaugeEquivalent_coe_units_iff_prod_eq`,
  `PaperLib.WeightedCycle.isGaugeEquivalent_one_iff_prod_eq_one`,
  `PaperLib.WeightedCycle.diagonalEquiv_prefixGauge_comp_linearMap_of_prod_eq_one`,
  `PaperLib.WeightedCycle.diagonalEquiv_prefixGauge_conj_linearMap_of_prod_eq_one`: monodromy
  classification and coboundary trivialization of unit-weighted cycles.
- `PaperLib.WeightedCycle.isGaugeEquivalent_neg_one_fin_two`,
  `PaperLib.WeightedCycle.not_isGaugeEquivalent_single_neg_one_fin_two`,
  `PaperLib.WeightedCycle.prod_eq_and_not_isGaugeEquivalent_and_not_conj_fin_two`: positive,
  negative, and non-unit sharpness witnesses on `Fin 2 → ℤ`.

## References

* [J. Oxley, *Matroid Theory*][oxley2011] (2011), Oxford University Press,
  doi:10.1093/acprof:oso/9780198566946.001.0001.
* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin,
  ISBN 3-540-64243-9.
* [T. Zaslavsky, *Biased graphs. I. Bias, balance, and gains*][zaslavsky1989] (1989),
  Journal of Combinatorial Theory, Series B, doi:10.1016/0095-8956(89)90063-4.
-/

public section

namespace PaperLib.WeightedCycle

open TauCeti.WeightedCycle

/-! ### Diagonal unit scaling and coboundary gauge action -/

section DiagonalEquiv

variable {A M : Type*} {n : ℕ} [CommSemiring A] [AddCommMonoid M] [Module A M]

/-- Coordinatewise diagonal scaling on `Fin (n + 1) → M` by a tuple of units
`g : Fin (n + 1) → Aˣ`, with explicit inverse given by coordinatewise scaling by `g⁻¹`. -/
def diagonalEquiv (g : Fin (n + 1) → Aˣ) :
    (Fin (n + 1) → M) ≃ₗ[A] (Fin (n + 1) → M) where
  toFun v i := g i • v i
  invFun v i := (g i)⁻¹ • v i
  left_inv v := funext fun i ↦ inv_smul_smul (g i) (v i)
  right_inv v := funext fun i ↦ smul_inv_smul (g i) (v i)
  map_add' v w := funext fun i ↦ smul_add (g i) (v i) (w i)
  map_smul' r v := funext fun i ↦ smul_comm (g i) r (v i)

/-- Explicit function-level formula for `diagonalEquiv`. -/
theorem diagonalEquiv_def (g : Fin (n + 1) → Aˣ) (v : Fin (n + 1) → M) :
    diagonalEquiv g v = fun i ↦ g i • v i := by
  rfl

/-- Pointwise evaluation of `diagonalEquiv g` scales coordinate `i` by `g i`. -/
@[simp, grind =]
theorem diagonalEquiv_apply (g : Fin (n + 1) → Aˣ) (v : Fin (n + 1) → M) (i : Fin (n + 1)) :
    diagonalEquiv g v i = g i • v i := by
  rfl

/-- Pointwise evaluation of `(diagonalEquiv g).symm` scales coordinate `i` by `(g i)⁻¹`. -/
@[simp, grind =]
theorem diagonalEquiv_symm_apply (g : Fin (n + 1) → Aˣ) (v : Fin (n + 1) → M)
    (i : Fin (n + 1)) :
    (diagonalEquiv g).symm v i = (g i)⁻¹ • v i := by
  rfl

/-- Inverting `diagonalEquiv g` agrees with diagonal scaling by `g⁻¹`. -/
theorem diagonalEquiv_symm (g : Fin (n + 1) → Aˣ) :
    (diagonalEquiv g : (Fin (n + 1) → M) ≃ₗ[A] (Fin (n + 1) → M)).symm =
      diagonalEquiv g⁻¹ := by
  rfl

/-- Diagonal scaling by the trivial unit tuple `1` is the identity linear equivalence. -/
@[simp]
theorem diagonalEquiv_one :
    diagonalEquiv (1 : Fin (n + 1) → Aˣ) = LinearEquiv.refl A (Fin (n + 1) → M) := by
  ext v i
  simp

/-- Diagonal scaling by a pointwise product `g * h` applies `diagonalEquiv h` followed by
`diagonalEquiv g`. -/
theorem diagonalEquiv_mul (g h : Fin (n + 1) → Aˣ) :
    diagonalEquiv (g * h) =
      (diagonalEquiv h).trans
        (diagonalEquiv g : (Fin (n + 1) → M) ≃ₗ[A] (Fin (n + 1) → M)) := by
  ext v i
  simp [mul_smul]

/-- As linear endomorphisms, `diagonalEquiv (g * h)` is the composition of `diagonalEquiv g` and
`diagonalEquiv h`. -/
theorem diagonalEquiv_mul_toLinearMap (g h : Fin (n + 1) → Aˣ) :
    (diagonalEquiv (g * h) : (Fin (n + 1) → M) ≃ₗ[A] (Fin (n + 1) → M)).toLinearMap =
      (diagonalEquiv g).toLinearMap ∘ₗ (diagonalEquiv h).toLinearMap := by
  ext v i
  simp [mul_smul]

end DiagonalEquiv

section GaugeDefs

variable {A : Type*} {n : ℕ} [CommSemiring A]

/-- The coboundary gauge action of a unit tuple `g : Fin (n + 1) → Aˣ` on cycle weights
`a : Fin (n + 1) → A`, multiplying weight `a i` by the cyclic ratio
`↑(g (finRotate (n + 1) i) * (g i)⁻¹)`. -/
def gaugeTransform (g : Fin (n + 1) → Aˣ) (a : Fin (n + 1) → A) : Fin (n + 1) → A :=
  fun i ↦ ↑(g (finRotate (n + 1) i) * (g i)⁻¹) * a i

/-- Explicit function-level formula for `gaugeTransform`. -/
theorem gaugeTransform_def (g : Fin (n + 1) → Aˣ) (a : Fin (n + 1) → A) :
    gaugeTransform g a = fun i ↦ ↑(g (finRotate (n + 1) i) * (g i)⁻¹) * a i := by
  rfl

/-- Pointwise evaluation of `gaugeTransform g a` at vertex `i`. -/
@[simp, grind =]
theorem gaugeTransform_apply (g : Fin (n + 1) → Aˣ) (a : Fin (n + 1) → A) (i : Fin (n + 1)) :
    gaugeTransform g a i = ↑(g (finRotate (n + 1) i) * (g i)⁻¹) * a i := by
  rfl

/-- The trivial unit gauge `1` acts as the identity on cycle weights. -/
@[simp]
theorem gaugeTransform_one (a : Fin (n + 1) → A) : gaugeTransform 1 a = a := by
  ext i
  simp

/-- The coboundary gauge action satisfies the left multiplicative action law
`gaugeTransform (g * h) a = gaugeTransform g (gaugeTransform h a)`. -/
theorem gaugeTransform_mul (g h : Fin (n + 1) → Aˣ) (a : Fin (n + 1) → A) :
    gaugeTransform (g * h) a = gaugeTransform g (gaugeTransform h a) := by
  ext i
  simp only [gaugeTransform_apply, Pi.mul_apply, mul_inv, Units.val_mul]
  ring

/-- Applying `gaugeTransform g⁻¹` cancels a preceding `gaugeTransform g`. -/
@[simp]
theorem gaugeTransform_inv_cancel_left (g : Fin (n + 1) → Aˣ) (a : Fin (n + 1) → A) :
    gaugeTransform g⁻¹ (gaugeTransform g a) = a := by
  rw [← gaugeTransform_mul, inv_mul_cancel, gaugeTransform_one]

/-- Applying `gaugeTransform g` cancels a preceding `gaugeTransform g⁻¹`. -/
@[simp]
theorem gaugeTransform_inv_cancel_right (g : Fin (n + 1) → Aˣ) (a : Fin (n + 1) → A) :
    gaugeTransform g (gaugeTransform g⁻¹ a) = a := by
  rw [← gaugeTransform_mul, mul_inv_cancel, gaugeTransform_one]

/-- Every coboundary gauge transformation fixes the zero weight tuple. -/
@[simp]
theorem gaugeTransform_zero (g : Fin (n + 1) → Aˣ) :
    gaugeTransform g (0 : Fin (n + 1) → A) = 0 := by
  ext i
  simp

/-- Because each coboundary factor belongs to `Aˣ`, a gauge-transformed weight vanishes at `i` if
and only if the original weight vanishes at `i`. -/
theorem gaugeTransform_apply_eq_zero_iff (g : Fin (n + 1) → Aˣ) (a : Fin (n + 1) → A)
    (i : Fin (n + 1)) :
    gaugeTransform g a i = 0 ↔ a i = 0 := by
  rw [gaugeTransform_apply]
  exact Units.mul_right_eq_zero (g (finRotate (n + 1) i) * (g i)⁻¹)

/-- Two weight tuples `a, b : Fin (n + 1) → A` are coboundary gauge-equivalent if some unit tuple
`g : Fin (n + 1) → Aˣ` carries `a` to `b` under `gaugeTransform`. -/
def IsGaugeEquivalent (a b : Fin (n + 1) → A) : Prop :=
  ∃ g : Fin (n + 1) → Aˣ, gaugeTransform g a = b

/-- Explicit existential characterization of `IsGaugeEquivalent`. -/
theorem isGaugeEquivalent_iff (a b : Fin (n + 1) → A) :
    IsGaugeEquivalent a b ↔ ∃ g : Fin (n + 1) → Aˣ, gaugeTransform g a = b := by
  rfl

/-- Coboundary gauge equivalence is reflexive. -/
theorem IsGaugeEquivalent.refl (a : Fin (n + 1) → A) : IsGaugeEquivalent a a :=
  ⟨1, gaugeTransform_one a⟩

/-- Coboundary gauge equivalence is symmetric. -/
theorem IsGaugeEquivalent.symm {a b : Fin (n + 1) → A} (h : IsGaugeEquivalent a b) :
    IsGaugeEquivalent b a := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨g⁻¹, gaugeTransform_inv_cancel_left g a⟩

/-- Coboundary gauge equivalence is transitive. -/
theorem IsGaugeEquivalent.trans {a b c : Fin (n + 1) → A}
    (hab : IsGaugeEquivalent a b) (hbc : IsGaugeEquivalent b c) :
    IsGaugeEquivalent a c := by
  obtain ⟨g₁, rfl⟩ := hab
  obtain ⟨g₂, rfl⟩ := hbc
  exact ⟨g₂ * g₁, gaugeTransform_mul g₂ g₁ a⟩

end GaugeDefs

/-- `IsGaugeEquivalent` is an equivalence relation on `Fin (n + 1) → A`. -/
theorem isGaugeEquivalent_equivalence (A : Type*) [CommSemiring A] (n : ℕ) :
    Equivalence (IsGaugeEquivalent (A := A) (n := n)) :=
  ⟨IsGaugeEquivalent.refl, IsGaugeEquivalent.symm, IsGaugeEquivalent.trans⟩

/-- The coboundary gauge setoid on cycle weight tuples `Fin (n + 1) → A`. -/
def gaugeSetoid (A : Type*) [CommSemiring A] (n : ℕ) : Setoid (Fin (n + 1) → A) where
  r := IsGaugeEquivalent
  iseqv := isGaugeEquivalent_equivalence A n

/-- Explicit structure-level formula for `gaugeSetoid`. -/
theorem gaugeSetoid_def (A : Type*) [CommSemiring A] (n : ℕ) :
    gaugeSetoid A n =
      { r := IsGaugeEquivalent, iseqv := isGaugeEquivalent_equivalence A n } := by
  rfl

section ConcentratedWeights

variable {A : Type*} {n : ℕ} [CommSemiring A]

/-- Two weight tuples are related by `gaugeSetoid A n` if and only if they satisfy
`IsGaugeEquivalent`. -/
theorem gaugeSetoid_rel_iff (a b : Fin (n + 1) → A) :
    (gaugeSetoid A n).r a b ↔ IsGaugeEquivalent a b := by
  rfl

/-- The standard concentrated weight tuple on `Fin (n + 1)` placing `μ` on the closing edge
`Fin.last n` and `1` on all preceding edges. -/
def concentratedWeights (μ : A) : Fin (n + 1) → A :=
  fun i ↦ if i = Fin.last n then μ else 1

/-- Explicit function-level formula for `concentratedWeights`. -/
theorem concentratedWeights_def (μ : A) :
    concentratedWeights (n := n) μ = fun i ↦ if i = Fin.last n then μ else 1 := by
  rfl

/-- Pointwise evaluation formula for `concentratedWeights`. -/
theorem concentratedWeights_apply (μ : A) (i : Fin (n + 1)) :
    concentratedWeights μ i = if i = Fin.last n then μ else 1 := by
  rfl

/-- At the closing edge `Fin.last n`, `concentratedWeights μ` evaluates to `μ`. -/
@[simp, grind =]
theorem concentratedWeights_last (μ : A) :
    concentratedWeights μ (Fin.last n) = μ := by
  simp [concentratedWeights_apply]

/-- Away from the closing edge `Fin.last n`, `concentratedWeights μ` evaluates to `1`. -/
theorem concentratedWeights_of_ne_last (μ : A) {i : Fin (n + 1)} (hi : i ≠ Fin.last n) :
    concentratedWeights μ i = 1 := by
  simp [concentratedWeights_apply, hi]

/-- At every non-closing edge `i.castSucc`, `concentratedWeights μ` evaluates to `1`. -/
@[simp]
theorem concentratedWeights_castSucc (μ : A) (i : Fin n) :
    concentratedWeights μ i.castSucc = 1 :=
  concentratedWeights_of_ne_last μ (Fin.castSucc_ne_last i)

/-- Concentrating monodromy `1` produces the constant unit weight tuple `1`. -/
@[simp]
theorem concentratedWeights_one :
    concentratedWeights (1 : A) = (1 : Fin (n + 1) → A) := by
  ext i
  simp [concentratedWeights_apply]

/-! ### Monodromy invariance and operator intertwining -/

/-- Any coboundary gauge transformation preserves the cycle monodromy `∏ i, a i`, even when the
weights `a i` are not units. -/
theorem prod_gaugeTransform (g : Fin (n + 1) → Aˣ) (a : Fin (n + 1) → A) :
    ∏ i, gaugeTransform g a i = ∏ i, a i := by
  simp only [gaugeTransform_apply]
  rw [Finset.prod_mul_distrib, ← Units.coe_prod]
  have hcob : ∏ i : Fin (n + 1), (g (finRotate (n + 1) i) * (g i)⁻¹) = 1 := by
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Equiv.prod_comp (finRotate (n + 1)) g,
      mul_inv_cancel]
  rw [hcob, Units.val_one, one_mul]

/-- Gauge-equivalent weight tuples have equal cycle monodromies. -/
theorem IsGaugeEquivalent.prod_eq {a b : Fin (n + 1) → A} (h : IsGaugeEquivalent a b) :
    ∏ i, a i = ∏ i, b i := by
  obtain ⟨g, rfl⟩ := h
  exact (prod_gaugeTransform g a).symm

/-- The monodromy of `concentratedWeights μ` is `μ`. -/
@[simp]
theorem prod_concentratedWeights (μ : A) :
    ∏ i : Fin (n + 1), concentratedWeights μ i = μ := by
  rw [Fin.prod_univ_castSucc]
  simp

end ConcentratedWeights

section Intertwining

variable {A M : Type*} {n : ℕ}

section CommSemiring

variable [CommSemiring A] [AddCommMonoid M] [Module A M]

/-- Coordinatewise scaling by `g : Fin (n + 1) → Aˣ` intertwines the weighted cyclic shift
`linearMap a` with the gauge-transformed cyclic shift `linearMap (gaugeTransform g a)`. -/
theorem diagonalEquiv_comp_linearMap (g : Fin (n + 1) → Aˣ) (a : Fin (n + 1) → A) :
    (diagonalEquiv g (M := M)).toLinearMap ∘ₗ linearMap a =
      linearMap (gaugeTransform g a) ∘ₗ (diagonalEquiv g (M := M)).toLinearMap := by
  apply LinearMap.ext
  intro v
  funext j
  obtain ⟨i, rfl⟩ := (finRotate (n + 1)).surjective j
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, diagonalEquiv_apply,
    linearMap_apply_rotate, gaugeTransform_apply, Units.smul_def, smul_smul, Units.val_mul]
  congr 1
  calc
    ↑(g (finRotate (n + 1) i)) * a i
      = ↑(g (finRotate (n + 1) i)) * (↑(g i)⁻¹ * ↑(g i)) * a i := by
        rw [Units.inv_mul, mul_one]
    _ = ↑(g (finRotate (n + 1) i)) * ↑(g i)⁻¹ * a i * ↑(g i) := by
        ring

/-- Pointwise evaluation form of `diagonalEquiv_comp_linearMap`. -/
theorem diagonalEquiv_linearMap (g : Fin (n + 1) → Aˣ) (a : Fin (n + 1) → A)
    (v : Fin (n + 1) → M) :
    diagonalEquiv g (linearMap a v) = linearMap (gaugeTransform g a) (diagonalEquiv g v) :=
  LinearMap.congr_fun (diagonalEquiv_comp_linearMap g a) v

/-- Conjugating `linearMap a` by `diagonalEquiv g` produces `linearMap (gaugeTransform g a)`. -/
theorem diagonalEquiv_conj_linearMap (g : Fin (n + 1) → Aˣ) (a : Fin (n + 1) → A) :
    (diagonalEquiv g (M := M)).conj (linearMap a) = linearMap (gaugeTransform g a) := by
  apply LinearMap.ext
  intro v
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    diagonalEquiv_linearMap, LinearEquiv.apply_symm_apply]

/-- Restricting `diagonalEquiv g` along `diagonalEquiv_comp_linearMap` yields a linear equivalence
between the fixed submodules of `linearMap a` and `linearMap (gaugeTransform g a)`. -/
def fixedGaugeEquiv (g : Fin (n + 1) → Aˣ) (a : Fin (n + 1) → A) :
    (linearMap a (M := M)).fixedSubmodule ≃ₗ[A]
      (linearMap (gaugeTransform g a) (M := M)).fixedSubmodule :=
  (diagonalEquiv g).fixedSubmoduleCongr (diagonalEquiv_comp_linearMap g a)

/-- Coordinatewise evaluation of `fixedGaugeEquiv g a` scales `v.val i` by `g i`. -/
@[simp]
theorem fixedGaugeEquiv_apply (g : Fin (n + 1) → Aˣ) (a : Fin (n + 1) → A)
    (v : (linearMap a (M := M)).fixedSubmodule) (i : Fin (n + 1)) :
    (fixedGaugeEquiv g a v).val i = g i • v.val i := by
  simp [fixedGaugeEquiv]

/-- Coordinatewise evaluation of `(fixedGaugeEquiv g a).symm` scales `v.val i` by `(g i)⁻¹`. -/
@[simp]
theorem fixedGaugeEquiv_symm_apply (g : Fin (n + 1) → Aˣ) (a : Fin (n + 1) → A)
    (v : (linearMap (gaugeTransform g a) (M := M)).fixedSubmodule) (i : Fin (n + 1)) :
    ((fixedGaugeEquiv g a).symm v).val i = (g i)⁻¹ • v.val i := by
  simp [fixedGaugeEquiv]

/-- On cycles of monodromy `1`, `fixedGaugeEquiv g a` scales the initial-vertex parameter of
`fixedEquivOfProdEqOne` by `g 0`. -/
theorem fixedEquivOfProdEqOne_fixedGaugeEquiv (g : Fin (n + 1) → Aˣ) (a : Fin (n + 1) → A)
    (h : ∏ i, a i = 1) (v : (linearMap a (M := M)).fixedSubmodule) :
    fixedEquivOfProdEqOne (gaugeTransform g a) ((prod_gaugeTransform g a).trans h)
        (fixedGaugeEquiv g a v) =
      g 0 • fixedEquivOfProdEqOne a h v := by
  simp

end CommSemiring

section CommRing

variable [CommRing A] [AddCommGroup M] [Module A M]

/-- Under `fixedEquivTorsion`, the gauge equivalence `fixedGaugeEquiv g a` on fixed tuples acts on
the ambient monodromy-torsion parameter in `M` by scaling by `g 0`. -/
theorem fixedEquivTorsion_fixedGaugeEquiv (g : Fin (n + 1) → Aˣ) (a : Fin (n + 1) → A)
    (v : (linearMap a (M := M)).fixedSubmodule) :
    (fixedEquivTorsion (gaugeTransform g a) (fixedGaugeEquiv g a v) : M) =
      g 0 • (fixedEquivTorsion a v : M) := by
  simp

/-- Transporting a torsion element `t ∈ Submodule.torsionBy A M ((∏ i, a i) - 1)` across
`fixedGaugeEquiv g a` scales `t` by `g 0` inside the identical torsion submodule determined by
`prod_gaugeTransform g a`. -/
theorem fixedEquivTorsion_fixedGaugeEquiv_symm (g : Fin (n + 1) → Aˣ) (a : Fin (n + 1) → A)
    (t : Submodule.torsionBy A M ((∏ i, a i) - 1)) :
    fixedEquivTorsion (gaugeTransform g a)
        (fixedGaugeEquiv g a ((fixedEquivTorsion a).symm t)) =
      ⟨g 0 • t.val, by
        have ht : ((∏ i, a i) - 1) • t.val = 0 := by
          simpa only [Submodule.mem_torsionBy_iff] using t.property
        rw [Submodule.mem_torsionBy_iff, prod_gaugeTransform g a, smul_comm, ht, smul_zero]⟩ := by
  ext
  simp

end CommRing

end Intertwining

/-! ### Monodromy classification of unit-weighted cycles and coboundary trivialization -/

section Classification

variable {A M : Type*} {n : ℕ} [CommSemiring A]

/-- The inverse prefix-product gauge `i ↦ (Fin.partialProd (Fin.init a) i)⁻¹` associated to a
tuple of unit weights `a : Fin (n + 1) → Aˣ`. -/
def prefixGauge (a : Fin (n + 1) → Aˣ) : Fin (n + 1) → Aˣ :=
  fun i ↦ (Fin.partialProd (Fin.init a) i)⁻¹

/-- Explicit function-level formula for `prefixGauge`. -/
theorem prefixGauge_def (a : Fin (n + 1) → Aˣ) :
    prefixGauge a = fun i ↦ (Fin.partialProd (Fin.init a) i)⁻¹ := by
  rfl

/-- Pointwise evaluation of `prefixGauge a` at vertex `i`. -/
@[simp, grind =]
theorem prefixGauge_apply (a : Fin (n + 1) → Aˣ) (i : Fin (n + 1)) :
    prefixGauge a i = (Fin.partialProd (Fin.init a) i)⁻¹ := by
  rfl

/-- At the initial vertex `0`, `prefixGauge a` evaluates to `1`. -/
theorem prefixGauge_zero (a : Fin (n + 1) → Aˣ) : prefixGauge a 0 = 1 := by
  simp

/-- Applying `gaugeTransform (prefixGauge a)` to a unit-weighted tuple concentrates all weights onto
the closing edge `Fin.last n`, where the entry equals the cycle monodromy `∏ i, (a i : A)`. -/
theorem gaugeTransform_prefixGauge (a : Fin (n + 1) → Aˣ) :
    gaugeTransform (prefixGauge a) (fun i ↦ (a i : A)) =
      concentratedWeights (∏ i, (a i : A)) := by
  ext i
  rw [gaugeTransform_apply, ← Units.val_mul]
  induction i using Fin.lastCases with
  | last =>
    rw [finRotate_last, prefixGauge_zero, concentratedWeights_last, prefixGauge_apply, inv_inv,
      one_mul, mul_comm, Fin.last_mul_partialProd, Units.coe_prod]
  | cast j =>
    rw [Fin.finRotate_castSucc, concentratedWeights_castSucc, prefixGauge_apply, prefixGauge_apply,
      inv_inv, Fin.partialProd_succ, Fin.init_def, mul_assoc, inv_mul_cancel, Units.val_one]

/-- Every unit-weighted cycle `(fun i ↦ (a i : A))` is coboundary gauge-equivalent to the
concentrated weight tuple `concentratedWeights (∏ i, (a i : A))`. -/
theorem isGaugeEquivalent_concentratedWeights (a : Fin (n + 1) → Aˣ) :
    IsGaugeEquivalent (fun i ↦ (a i : A)) (concentratedWeights (∏ i, (a i : A))) :=
  ⟨prefixGauge a, gaugeTransform_prefixGauge a⟩

/-- Explicit gauge transformation carrying one unit-weighted cycle to another whenever their
monodromies in `A` coincide. -/
theorem gaugeTransform_inv_prefixGauge_mul_prefixGauge {a b : Fin (n + 1) → Aˣ}
    (h : ∏ i, (a i : A) = ∏ i, (b i : A)) :
    gaugeTransform ((prefixGauge b)⁻¹ * prefixGauge a) (fun i ↦ (a i : A)) =
      fun i ↦ (b i : A) := by
  rw [gaugeTransform_mul, gaugeTransform_prefixGauge, h, ← gaugeTransform_prefixGauge b,
    gaugeTransform_inv_cancel_left]

/-- **Monodromy classification of unit-weighted cycles (ambient scalar form).** Two unit-weighted
tuples on `Fin (n + 1)` are coboundary gauge-equivalent if and only if their monodromies in `A` are
equal. -/
theorem isGaugeEquivalent_coe_units_iff_prod_coe_eq (a b : Fin (n + 1) → Aˣ) :
    IsGaugeEquivalent (fun i ↦ (a i : A)) (fun i ↦ (b i : A)) ↔
      ∏ i, (a i : A) = ∏ i, (b i : A) := by
  refine ⟨IsGaugeEquivalent.prod_eq, fun h ↦ ?_⟩
  exact ⟨(prefixGauge b)⁻¹ * prefixGauge a, gaugeTransform_inv_prefixGauge_mul_prefixGauge h⟩

/-- **Monodromy classification of unit-weighted cycles (`Aˣ` form).** Two unit-weighted tuples on
`Fin (n + 1)` are coboundary gauge-equivalent if and only if their monodromies in `Aˣ` are
equal. -/
theorem isGaugeEquivalent_coe_units_iff_prod_eq (a b : Fin (n + 1) → Aˣ) :
    IsGaugeEquivalent (fun i ↦ (a i : A)) (fun i ↦ (b i : A)) ↔ ∏ i, a i = ∏ i, b i := by
  rw [isGaugeEquivalent_coe_units_iff_prod_coe_eq, ← Units.coe_prod, ← Units.coe_prod,
    Units.ext_iff]

/-- When a unit-weighted tuple has unit monodromy `∏ i, a i = 1`, `prefixGauge a` trivializes its
weights to `1`. -/
theorem gaugeTransform_prefixGauge_of_prod_eq_one {a : Fin (n + 1) → Aˣ} (h : ∏ i, a i = 1) :
    gaugeTransform (prefixGauge a) (fun i ↦ (a i : A)) = 1 := by
  rw [gaugeTransform_prefixGauge, ← Units.coe_prod, h, Units.val_one, concentratedWeights_one]

/-- **Coboundary trivialization criterion.** A unit-weighted tuple `(fun i ↦ (a i : A))` is
coboundary gauge-equivalent to the trivial weight tuple `1` if and only if its monodromy in `Aˣ`
equals `1`. -/
theorem isGaugeEquivalent_one_iff_prod_eq_one (a : Fin (n + 1) → Aˣ) :
    IsGaugeEquivalent (fun i ↦ (a i : A)) 1 ↔ ∏ i, a i = 1 := by
  have h1 : (fun _ : Fin (n + 1) ↦ ((1 : Aˣ) : A)) = 1 := rfl
  simpa only [Pi.one_apply, h1, Finset.prod_const_one] using
    isGaugeEquivalent_coe_units_iff_prod_eq a 1

section TrivializationOperator

variable [AddCommMonoid M] [Module A M]

/-- Diagonal scaling by `prefixGauge a` intertwines `linearMap (fun i ↦ (a i : A))` with the
concentrated monodromy shift `linearMap (concentratedWeights (∏ i, (a i : A)))`. -/
theorem diagonalEquiv_prefixGauge_comp_linearMap (a : Fin (n + 1) → Aˣ) :
    (diagonalEquiv (prefixGauge a) (M := M)).toLinearMap ∘ₗ linearMap (fun i ↦ (a i : A)) =
      linearMap (concentratedWeights (∏ i, (a i : A))) ∘ₗ
        (diagonalEquiv (prefixGauge a) (M := M)).toLinearMap := by
  rw [diagonalEquiv_comp_linearMap, gaugeTransform_prefixGauge]

/-- Conjugating `linearMap (fun i ↦ (a i : A))` by `diagonalEquiv (prefixGauge a)` yields the
concentrated monodromy shift `linearMap (concentratedWeights (∏ i, (a i : A)))`. -/
theorem diagonalEquiv_prefixGauge_conj_linearMap (a : Fin (n + 1) → Aˣ) :
    (diagonalEquiv (prefixGauge a) (M := M)).conj (linearMap (fun i ↦ (a i : A))) =
      linearMap (concentratedWeights (∏ i, (a i : A))) := by
  rw [diagonalEquiv_conj_linearMap, gaugeTransform_prefixGauge]

/-- When `∏ i, a i = 1`, diagonal scaling by `prefixGauge a` intertwines the weighted cyclic shift
`linearMap (fun i ↦ (a i : A))` with the unweighted cyclic shift `linearMap 1`. -/
theorem diagonalEquiv_prefixGauge_comp_linearMap_of_prod_eq_one {a : Fin (n + 1) → Aˣ}
    (h : ∏ i, a i = 1) :
    (diagonalEquiv (prefixGauge a) (M := M)).toLinearMap ∘ₗ linearMap (fun i ↦ (a i : A)) =
      linearMap 1 ∘ₗ (diagonalEquiv (prefixGauge a) (M := M)).toLinearMap := by
  rw [diagonalEquiv_comp_linearMap, gaugeTransform_prefixGauge_of_prod_eq_one h]

/-- When `∏ i, a i = 1`, conjugating `linearMap (fun i ↦ (a i : A))` by the diagonal scaling
`diagonalEquiv (prefixGauge a)` yields the unweighted cyclic shift `linearMap 1`. -/
theorem diagonalEquiv_prefixGauge_conj_linearMap_of_prod_eq_one {a : Fin (n + 1) → Aˣ}
    (h : ∏ i, a i = 1) :
    (diagonalEquiv (prefixGauge a) (M := M)).conj (linearMap (fun i ↦ (a i : A))) =
      linearMap 1 := by
  rw [diagonalEquiv_conj_linearMap, gaugeTransform_prefixGauge_of_prod_eq_one h]

end TrivializationOperator

end Classification

/-! ### Non-vacuity and sharpness witnesses on `Fin 2 → ℤ` -/

section Witnesses

/-- Positive witness on `Fin 2 → ℤ`: the constant `-1` weight tuple has monodromy
`(-1) * (-1) = 1` and is coboundary gauge-equivalent to `1`. -/
theorem isGaugeEquivalent_neg_one_fin_two :
    IsGaugeEquivalent (fun _ : Fin 2 ↦ (-1 : ℤ)) 1 := by
  have h := (isGaugeEquivalent_one_iff_prod_eq_one (fun _ : Fin 2 ↦ (-1 : ℤˣ))).mpr
    (by rw [Fin.prod_univ_two]; decide)
  exact h

/-- Negative unit-weight witness on `Fin 2 → ℤ`: flipping a single edge sign produces monodromy
`-1`, which is not coboundary gauge-equivalent to `1`. -/
theorem not_isGaugeEquivalent_single_neg_one_fin_two :
    ¬ IsGaugeEquivalent (fun i : Fin 2 ↦ if i = 0 then (-1 : ℤ) else 1) 1 := by
  intro h
  have hprod := h.prod_eq
  rw [Fin.prod_univ_two] at hprod
  norm_num at hprod

/-- Non-unit sharpness witness (gauge non-equivalence): on `Fin 2 → ℤ`, the weight tuple
`i ↦ if i = 0 then 0 else 1` and the zero tuple `0` both have monodromy `0`, yet are not
coboundary gauge-equivalent because gauge transformations preserve zero coordinates. -/
theorem not_isGaugeEquivalent_single_zero_fin_two :
    ¬ IsGaugeEquivalent
        (fun i : Fin 2 ↦ if i = 0 then (0 : ℤ) else 1) (0 : Fin 2 → ℤ) := by
  rintro ⟨g, hg⟩
  have h1 : gaugeTransform g (fun i : Fin 2 ↦ if i = 0 then (0 : ℤ) else 1) 1 = 0 :=
    congrFun hg 1
  rw [gaugeTransform_apply_eq_zero_iff] at h1
  norm_num at h1

/-- Non-unit sharpness witness (operator non-conjugacy): on `Fin 2 → ℤ`, no `ℤ`-linear
automorphism intertwines `linearMap (fun i ↦ if i = 0 then 0 else 1)` with `linearMap 0`, because
the former is nonzero while the latter is identically zero. -/
theorem not_exists_linearEquiv_comp_linearMap_single_zero_fin_two :
    ¬ ∃ e : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ),
      e.toLinearMap ∘ₗ linearMap (fun i : Fin 2 ↦ if i = 0 then (0 : ℤ) else 1) =
        linearMap (0 : Fin 2 → ℤ) ∘ₗ e.toLinearMap := by
  rintro ⟨e, he⟩
  have heval := LinearMap.congr_fun he (fun _ : Fin 2 ↦ (1 : ℤ))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at heval
  have hzero : linearMap (0 : Fin 2 → ℤ) (e fun _ : Fin 2 ↦ (1 : ℤ)) = 0 := by
    ext j
    simp [linearMap_apply]
  rw [hzero, map_eq_zero_iff e e.injective] at heval
  have h1 := congrFun heval (finRotate 2 1)
  rw [linearMap_apply_rotate] at h1
  norm_num at h1

/-- Combined sharpness theorem for non-unit cycle weights on `Fin 2 → ℤ`: equality of
monodromies does not imply coboundary gauge equivalence or `ℤ`-linear operator conjugacy once unit
hypotheses are dropped. -/
theorem prod_eq_and_not_isGaugeEquivalent_and_not_conj_fin_two :
    let a : Fin 2 → ℤ := fun i ↦ if i = 0 then 0 else 1
    let b : Fin 2 → ℤ := 0
    (∏ i, a i = ∏ i, b i) ∧
      ¬ IsGaugeEquivalent a b ∧
      linearMap a (M := ℤ) ≠ 0 ∧
      linearMap b (M := ℤ) = 0 ∧
      ¬ ∃ e : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ),
        e.toLinearMap ∘ₗ linearMap a = linearMap b ∘ₗ e.toLinearMap := by
  refine ⟨?_, not_isGaugeEquivalent_single_zero_fin_two, ?_, ?_,
    not_exists_linearEquiv_comp_linearMap_single_zero_fin_two⟩
  · rw [Fin.prod_univ_two, Fin.prod_univ_two]
    norm_num
  · intro ha0
    have h1 := congrFun (LinearMap.congr_fun ha0 (fun _ : Fin 2 ↦ (1 : ℤ))) (finRotate 2 1)
    rw [linearMap_apply_rotate] at h1
    norm_num at h1
  · ext v j
    simp [linearMap_apply]

end Witnesses

end PaperLib.WeightedCycle
