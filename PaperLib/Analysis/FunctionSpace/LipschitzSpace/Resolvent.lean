module

public import PaperLib.Analysis.FunctionSpace.LipschitzSpace.VectorValued
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Contracting

import PaperLib.Topology.MetricSpace.LipschitzDistortion

/-!
# Composition Monoid, Contraction Perturbations, and Real Spectrum on $\mathrm{Lip}_0(E)$

On a normed additive group $E$, composition endows the pointed Lipschitz Banach space
`PaperLib.PointedLipschitzMap E E` with a submultiplicative `MonoidWithZero` structure (`1 = id`,
`(f * g) x = f (g x)`) whose two-sided units correspond bijectively to pointed bi-Lipschitz
equivalences `PaperLib.PointedLipschitzEquiv E E`. Right distributivity over addition and left
scalar compatibility hold identically, whereas left distributivity `f * (g + h) = f * g + f * h`
fails on every nontrivial real normed space.

When $E$ is complete, the Banach contraction mapping theorem (`ContractingWith`) applied to
`x ↦ y - (T x - x)` shows that every pointed Lipschitz perturbation `T` satisfying `‖T - 1‖ < 1`
upgrades to a `PaperLib.PointedLipschitzEquiv E E` (hence is invertible in
`PaperLib.PointedLipschitzMap E E`) with inverse norm bound `‖T⁻¹‖ ≤ (1 - ‖T - 1‖)⁻¹`. Combining
this with right distributivity yields openness of the unit group of
`PaperLib.PointedLipschitzMap E E`, openness of the real Lipschitz resolvent set
`PaperLib.PointedLipschitzMap.resolventSetReal`, and compactness of the real Lipschitz spectrum
`PaperLib.PointedLipschitzMap.spectrumReal ⊆ Set.Icc (-‖T‖) ‖T‖`, illustrated on `1` and on the
planar quarter-turn rotation of `EuclideanSpace ℝ (Fin 2)`.

## Main definitions

* `PaperLib.PointedLipschitzMap.instOne`, `PaperLib.PointedLipschitzMap.instMul`,
  `PaperLib.PointedLipschitzMap.instMonoidWithZero`: submultiplicative composition monoid with
  zero on `PaperLib.PointedLipschitzMap E E`.
* `PaperLib.PointedLipschitzEquiv.toUnit`, `PaperLib.PointedLipschitzMap.ofUnit`: equivalence
  between `PaperLib.PointedLipschitzEquiv E E` and `(PaperLib.PointedLipschitzMap E E)ˣ`.
* `PaperLib.PointedLipschitzEquiv.ofNormSubOneLt`: Banach-contraction inverse of a pointed
  Lipschitz perturbation `T` with `‖T - 1‖ < 1`.
* `PaperLib.PointedLipschitzMap.resolventSetReal`, `PaperLib.PointedLipschitzMap.spectrumReal`,
  `PaperLib.PointedLipschitzMap.unitSMulOne`: real Lipschitz resolvent set, real Lipschitz
  spectrum, and scalar-multiple units.
* `PaperLib.PointedLipschitzMap.planarQuarterTurn`: planar quarter-turn rotation on
  `EuclideanSpace ℝ (Fin 2)`.

## Main results

* `PaperLib.PointedLipschitzMap.norm_one_le`, `PaperLib.PointedLipschitzMap.norm_one`,
  `PaperLib.PointedLipschitzMap.norm_mul_le`: norm bounds for identity and composition in
  `PaperLib.PointedLipschitzMap E E`.
* `PaperLib.PointedLipschitzMap.add_mul`, `PaperLib.PointedLipschitzMap.sub_mul`,
  `PaperLib.PointedLipschitzMap.neg_mul`, `PaperLib.PointedLipschitzMap.smul_mul`,
  `PaperLib.PointedLipschitzMap.exists_mul_add_ne`: right distributivity, left scalar
  compatibility, and nontrivial failure of left distributivity.
* `PaperLib.PointedLipschitzMap.isUnit_iff`: characterization of two-sided units in
  `PaperLib.PointedLipschitzMap E E`.
* `PaperLib.PointedLipschitzEquiv.norm_symm_ofNormSubOneLt_le`,
  `PaperLib.PointedLipschitzMap.isUnit_of_norm_sub_one_lt`,
  `PaperLib.PointedLipschitzMap.isUnit_of_norm_sub_mul_lt`,
  `PaperLib.PointedLipschitzMap.isOpen_isUnit`: Banach-contraction invertibility and openness of
  units.
* `PaperLib.PointedLipschitzMap.mem_resolventSetReal_of_norm_lt`,
  `PaperLib.PointedLipschitzMap.spectrumReal_subset_Icc`,
  `PaperLib.PointedLipschitzMap.isOpen_resolventSetReal`,
  `PaperLib.PointedLipschitzMap.isClosed_spectrumReal`,
  `PaperLib.PointedLipschitzMap.isCompact_spectrumReal`: real Lipschitz resolvent and compact
  real Lipschitz spectrum on Banach spaces.
* `PaperLib.PointedLipschitzMap.spectrumReal_one`,
  `PaperLib.PointedLipschitzMap.spectrumReal_planarQuarterTurn`: concrete spectral evaluations.

## References

* D. Sherbert, *Banach algebras of Lipschitz functions*, Pacific Journal of Mathematics 13 (1963),
  no. 4, 1387–1399, doi:10.2140/pjm.1963.13.1387.
* J. A. Johnson, *Banach spaces of Lipschitz functions and vector-valued Lipschitz functions*,
  Transactions of the American Mathematical Society 148 (1970), no. 1, 147,
  doi:10.1090/s0002-9947-1970-0415289-8.
* J. B. Conway, *A Course in Functional Analysis*, Springer New York, 1985,
  doi:10.1007/978-1-4757-3828-5.
* W. G. Bade, P. C. Curtis, and H. G. Dales, *Amenability and Weak Amenability for Beurling and
  Lipschitz Algebras*, Proceedings of the London Mathematical Society s3-55 (1987), no. 2,
  359–377, doi:10.1093/plms/s3-55_2.359.
* Ş. Cobzaş, R. Miculescu, and A. Nicolae, *Lipschitz Functions*, Springer International
  Publishing, 2019, doi:10.1007/978-3-030-16489-8.
-/

public section

open Function Set
open scoped NNReal Topology

namespace PaperLib

/-! ### Composition Monoid Structure and Non-Distributivity on `PointedLipschitzMap E E` -/

namespace PointedLipschitzMap

section MonoidWithZero

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Multiplicative identity `1 = PointedLipschitzMap.id` on `PointedLipschitzMap E E`. -/
instance instOne : One (PointedLipschitzMap E E) where
  one := PointedLipschitzMap.id

/-- Composition multiplication `(f * g) x = f (g x)` on `PointedLipschitzMap E E`. -/
instance instMul : Mul (PointedLipschitzMap E E) where
  mul f g := f.comp g

theorem one_def : (1 : PointedLipschitzMap E E) = PointedLipschitzMap.id := rfl

theorem mul_def (f g : PointedLipschitzMap E E) : f * g = f.comp g := rfl

@[simp, grind =]
theorem one_apply (x : E) : (1 : PointedLipschitzMap E E) x = x := rfl

@[simp, grind =]
theorem mul_apply (f g : PointedLipschitzMap E E) (x : E) : (f * g) x = f (g x) := rfl

/-- Composition makes `PointedLipschitzMap E E` into a `MonoidWithZero` (since `f 0 = 0` yields
`f * 0 = 0`). -/
instance instMonoidWithZero : MonoidWithZero (PointedLipschitzMap E E) where
  mul_assoc _ _ _ := by ext x; rfl
  one_mul _ := by ext x; rfl
  mul_one _ := by ext x; rfl
  zero_mul _ := by ext x; rfl
  mul_zero f := by ext x; simp

/-- The multiplicative identity on `PointedLipschitzMap E E` has Lipschitz norm at most `1`. -/
theorem norm_one_le : ‖(1 : PointedLipschitzMap E E)‖ ≤ 1 :=
  Metric.lipschitzSeminorm_id_le_one

/-- Submultiplicativity of the Lipschitz norm under composition on `PointedLipschitzMap E E`. -/
theorem norm_mul_le (f g : PointedLipschitzMap E E) : ‖f * g‖ ≤ ‖f‖ * ‖g‖ :=
  Metric.lipschitzSeminorm_comp_le f.isLipschitz g.isLipschitz

/-- Right distributivity of composition over addition in `PointedLipschitzMap E E`. -/
theorem add_mul (f g h : PointedLipschitzMap E E) : (f + g) * h = f * h + g * h := by
  ext x; rfl

/-- Right distributivity of composition over subtraction in `PointedLipschitzMap E E`. -/
theorem sub_mul (f g h : PointedLipschitzMap E E) : (f - g) * h = f * h - g * h := by
  ext x; rfl

/-- Compatibility of composition on the right with negation in `PointedLipschitzMap E E`. -/
theorem neg_mul (f g : PointedLipschitzMap E E) : (-f) * g = -(f * g) := by
  ext x; rfl

end MonoidWithZero

section SMulMul

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Compatibility of composition on the right with scalar multiplication on the left. -/
theorem smul_mul (c : 𝕜) (f g : PointedLipschitzMap E E) : (c • f) * g = c • (f * g) := by
  ext x; rfl

end SMulMul

section NormedGroup

variable {E : Type*} [NormedAddCommGroup E]

/-- On a nontrivial normed additive group, `‖(1 : PointedLipschitzMap E E)‖ = 1`. -/
theorem norm_one [Nontrivial E] : ‖(1 : PointedLipschitzMap E E)‖ = 1 :=
  Metric.lipschitzSeminorm_id_eq_one

/-- `NormOneClass` instance on `PointedLipschitzMap E E` for nontrivial `E`. -/
instance instNormOneClass [Nontrivial E] : NormOneClass (PointedLipschitzMap E E) :=
  ⟨norm_one⟩

/-- `PointedLipschitzMap E E` is nontrivial whenever `E` is nontrivial. -/
instance instNontrivial [Nontrivial E] : Nontrivial (PointedLipschitzMap E E) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  exact ⟨1, 0, fun h ↦ hx₀ (DFunLike.congr_fun h x₀)⟩

/-- Failure of left distributivity in `PointedLipschitzMap E E`: on every nontrivial real normed
space `E`, there exist `f, g, h : PointedLipschitzMap E E` with `f * (g + h) ≠ f * g + f * h`. -/
theorem exists_mul_add_ne [NormedSpace ℝ E] [Nontrivial E] :
    ∃ f g h : PointedLipschitzMap E E, f * (g + h) ≠ f * g + f * h := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  have hf_lip : Metric.IsLipschitz (fun x : E ↦ ‖x‖ • x₀) := by
    refine Metric.isLipschitz_iff_exists_real.mpr ⟨‖x₀‖, norm_nonneg x₀, fun x y ↦ ?_⟩
    calc dist (‖x‖ • x₀) (‖y‖ • x₀)
      _ = ‖(‖x‖ - ‖y‖) • x₀‖ := by rw [dist_eq_norm, sub_smul]
      _ = |‖x‖ - ‖y‖| * ‖x₀‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖x - y‖ * ‖x₀‖ :=
          mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le x y) (norm_nonneg x₀)
      _ = ‖x₀‖ * dist x y := by rw [mul_comm, dist_eq_norm]
  let f : PointedLipschitzMap E E := ⟨fun x ↦ ‖x‖ • x₀, hf_lip, by simp⟩
  refine ⟨f, 1, -1, fun heq ↦ ?_⟩
  have hval := DFunLike.congr_fun heq x₀
  simp only [add_neg_cancel, mul_zero, zero_apply, add_apply, mul_apply, one_apply,
    neg_apply, f, mk_apply, norm_neg] at hval
  rw [← two_smul ℝ (‖x₀‖ • x₀), smul_smul] at hval
  have h2 : (2 : ℝ) * ‖x₀‖ ≠ 0 := mul_ne_zero two_ne_zero (norm_ne_zero_iff.mpr hx₀)
  exact smul_ne_zero h2 hx₀ hval.symm

end NormedGroup

end PointedLipschitzMap

/-! ### Units of `PointedLipschitzMap E E` and `PointedLipschitzEquiv E E` -/

section UnitsBridge

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Convert a pointed bi-Lipschitz self-equivalence `e : PointedLipschitzEquiv E E` into a unit of
the composition monoid `(PointedLipschitzMap E E)ˣ`. -/
@[expose] def PointedLipschitzEquiv.toUnit (e : PointedLipschitzEquiv E E) :
    (PointedLipschitzMap E E)ˣ where
  val := e.toPointedLipschitzMap
  inv := e.symm.toPointedLipschitzMap
  val_inv := by ext x; simp
  inv_val := by ext x; simp

theorem PointedLipschitzEquiv.toUnit_def (e : PointedLipschitzEquiv E E) :
    e.toUnit = ⟨e.toPointedLipschitzMap, e.symm.toPointedLipschitzMap,
      by ext x; simp, by ext x; simp⟩ := rfl

@[simp, grind =]
theorem PointedLipschitzEquiv.val_toUnit (e : PointedLipschitzEquiv E E) :
    (e.toUnit : PointedLipschitzMap E E) = e.toPointedLipschitzMap := rfl

@[simp, grind =]
theorem PointedLipschitzEquiv.val_inv_toUnit (e : PointedLipschitzEquiv E E) :
    (↑e.toUnit⁻¹ : PointedLipschitzMap E E) = e.symm.toPointedLipschitzMap := rfl

/-- Convert a unit `u : (PointedLipschitzMap E E)ˣ` into a pointed bi-Lipschitz self-equivalence
`PointedLipschitzEquiv E E`. -/
@[expose] def PointedLipschitzMap.ofUnit (u : (PointedLipschitzMap E E)ˣ) :
    PointedLipschitzEquiv E E where
  toFun := (u : PointedLipschitzMap E E)
  invFun := (↑u⁻¹ : PointedLipschitzMap E E)
  left_inv x := DFunLike.congr_fun u.inv_mul x
  right_inv x := DFunLike.congr_fun u.mul_inv x
  isLipschitz_toFun := (u : PointedLipschitzMap E E).isLipschitz
  isLipschitz_invFun := (↑u⁻¹ : PointedLipschitzMap E E).isLipschitz
  map_zero' := (u : PointedLipschitzMap E E).map_zero

theorem PointedLipschitzMap.ofUnit_def (u : (PointedLipschitzMap E E)ˣ) :
    ofUnit u =
      { toFun := (u : PointedLipschitzMap E E)
        invFun := (↑u⁻¹ : PointedLipschitzMap E E)
        left_inv := fun x ↦ DFunLike.congr_fun u.inv_mul x
        right_inv := fun x ↦ DFunLike.congr_fun u.mul_inv x
        isLipschitz_toFun := (u : PointedLipschitzMap E E).isLipschitz
        isLipschitz_invFun := (↑u⁻¹ : PointedLipschitzMap E E).isLipschitz
        map_zero' := (u : PointedLipschitzMap E E).map_zero } := rfl

@[simp, grind =]
theorem PointedLipschitzMap.ofUnit_apply (u : (PointedLipschitzMap E E)ˣ) (x : E) :
    ofUnit u x = (u : PointedLipschitzMap E E) x := rfl

@[simp]
theorem PointedLipschitzMap.ofUnit_symm (u : (PointedLipschitzMap E E)ˣ) :
    (ofUnit u).symm = ofUnit u⁻¹ := rfl

@[simp]
theorem PointedLipschitzMap.toPointedLipschitzMap_ofUnit (u : (PointedLipschitzMap E E)ˣ) :
    (ofUnit u).toPointedLipschitzMap = u := rfl

@[simp]
theorem PointedLipschitzMap.toUnit_ofUnit (u : (PointedLipschitzMap E E)ˣ) :
    (ofUnit u).toUnit = u := by
  ext x; rfl

@[simp]
theorem PointedLipschitzEquiv.ofUnit_toUnit (e : PointedLipschitzEquiv E E) :
    PointedLipschitzMap.ofUnit e.toUnit = e := by
  ext x; rfl

/-- An element `T : PointedLipschitzMap E E` is a unit in `PointedLipschitzMap E E` if and only if
it arises from a `PointedLipschitzEquiv E E`. -/
theorem PointedLipschitzMap.isUnit_iff {T : PointedLipschitzMap E E} :
    IsUnit T ↔ ∃ e : PointedLipschitzEquiv E E, e.toPointedLipschitzMap = T := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨ofUnit u, rfl⟩
  · rintro ⟨e, rfl⟩
    exact ⟨e.toUnit, rfl⟩

end UnitsBridge

/-! ### Banach-Contraction Invertibility of Lipschitz Perturbations -/

section BanachContraction

variable {E : Type*} [NormedAddCommGroup E]

/-- For `‖T - 1‖ < 1` and any target `y : E`, the fixed-point map `x ↦ y - (T - 1) x` is
`ContractingWith` constant `‖T - 1‖`. -/
theorem PointedLipschitzMap.contractingWith_perturbation {T : PointedLipschitzMap E E}
    (hT : ‖T - 1‖ < 1) (y : E) :
    ContractingWith ⟨‖T - 1‖, norm_nonneg (T - 1)⟩ (fun x : E ↦ y - (T - 1) x) := by
  refine ⟨by exact_mod_cast hT, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
  calc dist (y - (T - 1) x₁) (y - (T - 1) x₂)
    _ = ‖(T - 1) x₂ - (T - 1) x₁‖ := by
        rw [dist_eq_norm]
        exact congrArg norm (by abel)
    _ = dist ((T - 1) x₁) ((T - 1) x₂) := by rw [dist_comm, dist_eq_norm]
    _ ≤ ‖T - 1‖ * dist x₁ x₂ := (T - 1).dist_apply_le x₁ x₂

variable [CompleteSpace E]

private lemma inv_perturbation_dist_le {T : PointedLipschitzMap E E} (hT : ‖T - 1‖ < 1)
    (y₁ y₂ : E) :
    dist (ContractingWith.fixedPoint (fun x ↦ y₁ - (T - 1) x)
        (PointedLipschitzMap.contractingWith_perturbation hT y₁))
      (ContractingWith.fixedPoint (fun x ↦ y₂ - (T - 1) x)
        (PointedLipschitzMap.contractingWith_perturbation hT y₂)) ≤
      (1 - ‖T - 1‖)⁻¹ * dist y₁ y₂ := by
  have hlip := (PointedLipschitzMap.contractingWith_perturbation hT y₁).fixedPoint_lipschitz_in_map
    (PointedLipschitzMap.contractingWith_perturbation hT y₂) (C := dist y₁ y₂) fun z ↦ by
      have heq : dist (y₁ - (T - 1) z) (y₂ - (T - 1) z) = dist y₁ y₂ := by
        rw [dist_eq_norm, dist_eq_norm]
        exact congrArg norm (by abel)
      exact heq.le
  change _ ≤ dist y₁ y₂ / (1 - ‖T - 1‖) at hlip
  rwa [div_eq_inv_mul] at hlip

/-- **Banach contraction invertibility**: on a complete normed additive group `E`, every pointed
Lipschitz mapping `T : PointedLipschitzMap E E` satisfying `‖T - 1‖ < 1` upgrades to a pointed
bi-Lipschitz equivalence `PointedLipschitzEquiv E E` whose inverse maps `y` to the unique fixed
point of `x ↦ y - (T x - x)`. -/
@[expose] noncomputable def PointedLipschitzEquiv.ofNormSubOneLt {T : PointedLipschitzMap E E}
    (hT : ‖T - 1‖ < 1) : PointedLipschitzEquiv E E where
  toFun := T
  invFun y :=
    ContractingWith.fixedPoint (fun x ↦ y - (T - 1) x)
      (PointedLipschitzMap.contractingWith_perturbation hT y)
  left_inv x := by
    symm
    refine (PointedLipschitzMap.contractingWith_perturbation hT (T x)).fixedPoint_unique ?_
    change T x - (T x - x) = x
    abel
  right_inv y := by
    have hfp : y - (T - 1)
        (ContractingWith.fixedPoint (fun x ↦ y - (T - 1) x)
          (PointedLipschitzMap.contractingWith_perturbation hT y)) =
        ContractingWith.fixedPoint (fun x ↦ y - (T - 1) x)
          (PointedLipschitzMap.contractingWith_perturbation hT y) :=
      (PointedLipschitzMap.contractingWith_perturbation hT y).fixedPoint_isFixedPt
    set g := ContractingWith.fixedPoint (fun x ↦ y - (T - 1) x)
      (PointedLipschitzMap.contractingWith_perturbation hT y)
    have hsub : y - (T g - g) = g := hfp
    calc T g = y - (y - (T g - g) - g) := by abel
      _ = y - (g - g) := by rw [hsub]
      _ = y := by abel
  isLipschitz_toFun := T.isLipschitz
  isLipschitz_invFun := by
    exact Metric.isLipschitz_iff_exists_real.mpr
      ⟨(1 - ‖T - 1‖)⁻¹, inv_nonneg.mpr (sub_nonneg.mpr hT.le), inv_perturbation_dist_le hT⟩
  map_zero' := T.map_zero

@[simp, grind =]
theorem PointedLipschitzEquiv.ofNormSubOneLt_apply {T : PointedLipschitzMap E E}
    (hT : ‖T - 1‖ < 1) (x : E) :
    PointedLipschitzEquiv.ofNormSubOneLt hT x = T x := rfl

@[simp]
theorem PointedLipschitzEquiv.toPointedLipschitzMap_ofNormSubOneLt {T : PointedLipschitzMap E E}
    (hT : ‖T - 1‖ < 1) :
    (PointedLipschitzEquiv.ofNormSubOneLt hT).toPointedLipschitzMap = T := rfl

/-- Quantitative inverse Lipschitz norm bound
`‖(PointedLipschitzEquiv.ofNormSubOneLt hT).symm.toPointedLipschitzMap‖ ≤ (1 - ‖T - 1‖)⁻¹`. -/
theorem PointedLipschitzEquiv.norm_symm_ofNormSubOneLt_le {T : PointedLipschitzMap E E}
    (hT : ‖T - 1‖ < 1) :
    ‖(PointedLipschitzEquiv.ofNormSubOneLt hT).symm.toPointedLipschitzMap‖ ≤ (1 - ‖T - 1‖)⁻¹ :=
  ((PointedLipschitzEquiv.ofNormSubOneLt hT).symm.toPointedLipschitzMap.norm_le_iff
    (inv_nonneg.mpr (sub_nonneg.mpr hT.le))).mpr (inv_perturbation_dist_le hT)

/-- On a complete normed additive group `E`, every `T : PointedLipschitzMap E E` satisfying
`‖T - 1‖ < 1` is a unit in `PointedLipschitzMap E E`. -/
theorem PointedLipschitzMap.isUnit_of_norm_sub_one_lt {T : PointedLipschitzMap E E}
    (hT : ‖T - 1‖ < 1) : IsUnit T :=
  ⟨(PointedLipschitzEquiv.ofNormSubOneLt hT).toUnit, rfl⟩

/-- Perturbation around an arbitrary unit `u : (PointedLipschitzMap E E)ˣ`: if
`‖S - ↑u‖ * ‖(↑u⁻¹ : PointedLipschitzMap E E)‖ < 1`, then `S` is a unit in
`PointedLipschitzMap E E`. -/
theorem PointedLipschitzMap.isUnit_of_norm_sub_mul_lt {u : (PointedLipschitzMap E E)ˣ}
    {S : PointedLipschitzMap E E}
    (h : ‖S - ↑u‖ * ‖(↑u⁻¹ : PointedLipschitzMap E E)‖ < 1) : IsUnit S := by
  let u₀ : PointedLipschitzMap E E := u
  let v : PointedLipschitzMap E E := ↑u⁻¹
  have huv : u₀ * v = 1 := u.mul_inv
  have hvu : v * u₀ = 1 := u.inv_mul
  have hsub : S * v - 1 = (S - u₀) * v := by
    rw [PointedLipschitzMap.sub_mul, huv]
  have hlt : ‖S * v - 1‖ < 1 := by
    rw [hsub]
    exact lt_of_le_of_lt (PointedLipschitzMap.norm_mul_le (S - u₀) v) h
  have hu' : IsUnit (S * v) := PointedLipschitzMap.isUnit_of_norm_sub_one_lt hlt
  have heq : (S * v) * u₀ = S := by rw [mul_assoc, hvu, mul_one]
  rw [← heq]
  exact hu'.mul u.isUnit

/-- On a complete normed additive group `E`, the group of units in `PointedLipschitzMap E E` is an
open subset of `PointedLipschitzMap E E`. -/
theorem PointedLipschitzMap.isOpen_isUnit :
    IsOpen {T : PointedLipschitzMap E E | IsUnit T} := by
  rw [Metric.isOpen_iff]
  intro T hT
  let u : (PointedLipschitzMap E E)ˣ := hT.unit
  have hu_eq : (u : PointedLipschitzMap E E) = T := IsUnit.unit_spec hT
  let M : ℝ := ‖(↑u⁻¹ : PointedLipschitzMap E E)‖
  have hM1_pos : 0 < M + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  refine ⟨(M + 1)⁻¹, inv_pos.mpr hM1_pos, fun S hS ↦ ?_⟩
  have hdist : ‖S - ↑u‖ < (M + 1)⁻¹ := by
    simpa only [Metric.mem_ball, dist_eq_norm, hu_eq] using hS
  refine PointedLipschitzMap.isUnit_of_norm_sub_mul_lt (u := u) ?_
  calc ‖S - ↑u‖ * M
    _ ≤ ‖S - ↑u‖ * (M + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    _ < (M + 1)⁻¹ * (M + 1) := mul_lt_mul_of_pos_right hdist hM1_pos
    _ = 1 := inv_mul_cancel₀ hM1_pos.ne'

end BanachContraction

/-! ### Real Lipschitz Resolvent and Real Lipschitz Spectrum -/

namespace PointedLipschitzMap

section RealSpectrumDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The real Lipschitz resolvent set $\rho_{\mathbb{R}}(T)$ of `T : PointedLipschitzMap E E`,
consisting of all scalars `α : ℝ` for which `T - α • 1` is invertible in
`PointedLipschitzMap E E`. -/
@[expose] def resolventSetReal (T : PointedLipschitzMap E E) : Set ℝ :=
  {α : ℝ | IsUnit (T - α • 1)}

theorem resolventSetReal_def (T : PointedLipschitzMap E E) :
    T.resolventSetReal = {α : ℝ | IsUnit (T - α • 1)} := rfl

/-- The real Lipschitz spectrum $\sigma_{\mathbb{R}}(T) = \mathbb{R} \setminus \rho_{\mathbb{R}}(T)$
of `T : PointedLipschitzMap E E`. -/
@[expose] def spectrumReal (T : PointedLipschitzMap E E) : Set ℝ :=
  (T.resolventSetReal)ᶜ

theorem spectrumReal_def (T : PointedLipschitzMap E E) :
    T.spectrumReal = (T.resolventSetReal)ᶜ := rfl

@[simp, grind =]
theorem mem_resolventSetReal_iff {T : PointedLipschitzMap E E} {α : ℝ} :
    α ∈ T.resolventSetReal ↔ IsUnit (T - α • 1) := Iff.rfl

@[simp, grind =]
theorem mem_spectrumReal_iff {T : PointedLipschitzMap E E} {α : ℝ} :
    α ∈ T.spectrumReal ↔ ¬ IsUnit (T - α • 1) := Iff.rfl

@[simp, grind =]
theorem compl_resolventSetReal (T : PointedLipschitzMap E E) :
    (T.resolventSetReal)ᶜ = T.spectrumReal := rfl

@[simp, grind =]
theorem compl_spectrumReal (T : PointedLipschitzMap E E) :
    (T.spectrumReal)ᶜ = T.resolventSetReal :=
  compl_compl T.resolventSetReal

/-- Any nonzero real scalar multiple `c • 1` of the identity is a unit in
`PointedLipschitzMap E E` with inverse `c⁻¹ • 1`. -/
@[expose] noncomputable def unitSMulOne {c : ℝ} (hc : c ≠ 0) : (PointedLipschitzMap E E)ˣ where
  val := c • 1
  inv := c⁻¹ • 1
  val_inv := by ext x; simp [smul_smul, mul_inv_cancel₀ hc]
  inv_val := by ext x; simp [smul_smul, inv_mul_cancel₀ hc]

@[simp, grind =]
theorem val_unitSMulOne {c : ℝ} (hc : c ≠ 0) :
    (unitSMulOne (E := E) hc : PointedLipschitzMap E E) = c • 1 := rfl

@[simp, grind =]
theorem val_inv_unitSMulOne {c : ℝ} (hc : c ≠ 0) :
    (↑(unitSMulOne (E := E) hc)⁻¹ : PointedLipschitzMap E E) = c⁻¹ • 1 := rfl

/-- On any nontrivial real normed space `E`, the real spectrum of `1 : PointedLipschitzMap E E`
equals `{1}`. -/
@[simp]
theorem spectrumReal_one [Nontrivial E] :
    (1 : PointedLipschitzMap E E).spectrumReal = {1} := by
  ext α
  simp only [mem_spectrumReal_iff, mem_singleton_iff]
  constructor
  · intro hnot
    by_contra hne
    have hc : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have heq : (1 : PointedLipschitzMap E E) - α • 1 = (1 - α) • 1 := by
      rw [sub_smul, one_smul]
    rw [heq] at hnot
    exact hnot (unitSMulOne hc).isUnit
  · rintro rfl
    rw [one_smul, sub_self]
    exact not_isUnit_zero

/-- On any nontrivial real normed space `E`,
`(1 : PointedLipschitzMap E E).resolventSetReal = {1}ᶜ`. -/
theorem resolventSetReal_one [Nontrivial E] :
    (1 : PointedLipschitzMap E E).resolventSetReal = ({1} : Set ℝ)ᶜ := by
  rw [← compl_spectrumReal, spectrumReal_one]

end RealSpectrumDefs

section CompleteRealSpectrum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Exterior resolvent containment: every `α : ℝ` with `‖T‖ < |α|` belongs to
`T.resolventSetReal`. -/
theorem mem_resolventSetReal_of_norm_lt {T : PointedLipschitzMap E E} {α : ℝ}
    (hα : ‖T‖ < |α|) : α ∈ T.resolventSetReal := by
  have hα_pos : 0 < |α| := (norm_nonneg T).trans_lt hα
  have hα_ne : α ≠ 0 := abs_pos.mp hα_pos
  let u : (PointedLipschitzMap E E)ˣ := unitSMulOne (neg_ne_zero.mpr hα_ne)
  have hdiff : T - α • (1 : PointedLipschitzMap E E) - ↑u = T := by
    ext x
    simp [u]
  have hinv_le : ‖(↑u⁻¹ : PointedLipschitzMap E E)‖ ≤ |α|⁻¹ := by
    calc ‖(↑u⁻¹ : PointedLipschitzMap E E)‖
      _ = ‖(-α)⁻¹ • (1 : PointedLipschitzMap E E)‖ := rfl
      _ = |(-α)⁻¹| * ‖(1 : PointedLipschitzMap E E)‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = |α|⁻¹ * ‖(1 : PointedLipschitzMap E E)‖ := by rw [abs_inv, abs_neg]
      _ ≤ |α|⁻¹ * 1 := mul_le_mul_of_nonneg_left norm_one_le (inv_nonneg.mpr hα_pos.le)
      _ = |α|⁻¹ := mul_one _
  refine isUnit_of_norm_sub_mul_lt (u := u) ?_
  rw [hdiff]
  calc ‖T‖ * ‖(↑u⁻¹ : PointedLipschitzMap E E)‖
    _ ≤ ‖T‖ * |α|⁻¹ := mul_le_mul_of_nonneg_left hinv_le (norm_nonneg T)
    _ < |α| * |α|⁻¹ := mul_lt_mul_of_pos_right hα (inv_pos.mpr hα_pos)
    _ = 1 := mul_inv_cancel₀ hα_pos.ne'

/-- The real Lipschitz spectrum of `T` lies inside `Set.Icc (-‖T‖) ‖T‖`. -/
theorem spectrumReal_subset_Icc (T : PointedLipschitzMap E E) :
    T.spectrumReal ⊆ Set.Icc (-‖T‖) ‖T‖ := by
  intro α hα
  refine abs_le.mp (le_of_not_gt fun hlt ↦ ?_)
  exact hα (mem_resolventSetReal_of_norm_lt hlt)

/-- On a real Banach space `E`, `T.resolventSetReal` is an open subset of `ℝ`. -/
theorem isOpen_resolventSetReal (T : PointedLipschitzMap E E) :
    IsOpen T.resolventSetReal := by
  have hcont : Continuous (fun α : ℝ ↦ T - α • (1 : PointedLipschitzMap E E)) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  exact isOpen_isUnit.preimage hcont

/-- On a real Banach space `E`, `T.spectrumReal` is a closed subset of `ℝ`. -/
theorem isClosed_spectrumReal (T : PointedLipschitzMap E E) :
    IsClosed T.spectrumReal :=
  T.isOpen_resolventSetReal.isClosed_compl

/-- On a real Banach space `E`, `T.spectrumReal` is a compact subset of `ℝ`. -/
theorem isCompact_spectrumReal (T : PointedLipschitzMap E E) :
    IsCompact T.spectrumReal :=
  isCompact_Icc.of_isClosed_subset T.isClosed_spectrumReal T.spectrumReal_subset_Icc

end CompleteRealSpectrum

/-! ### Planar Quarter-Turn Rotation Witness (`spectrumReal = ∅`) -/

section PlanarQuarterTurn

private lemma isometry_planarQuarterTurnFun :
    Isometry (fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then -(x 1) else x 0) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [↓reduceIte, Fin.isValue, one_ne_zero, Real.dist_eq, sq_abs]
  ring

/-- The planar quarter-turn rotation `(x₀, x₁) ↦ (-x₁, x₀)` on `EuclideanSpace ℝ (Fin 2)` as a
pointed Lipschitz mapping. -/
@[expose] noncomputable def planarQuarterTurn :
    PointedLipschitzMap (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  toFun x := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then -(x 1) else x 0
  isLipschitz' := by exact isometry_planarQuarterTurnFun.lipschitzWith.isLipschitz
  map_zero' := by
    ext i
    fin_cases i <;> simp

theorem planarQuarterTurn_def :
    planarQuarterTurn =
      { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then -(x 1) else x 0
        isLipschitz' := by exact isometry_planarQuarterTurnFun.lipschitzWith.isLipschitz
        map_zero' := by ext i; fin_cases i <;> simp } := rfl

@[simp, grind =]
theorem planarQuarterTurn_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarQuarterTurn x 0 = -(x 1) := rfl

@[simp, grind =]
theorem planarQuarterTurn_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    planarQuarterTurn x 1 = x 0 := rfl

/-- `PointedLipschitzMap.planarQuarterTurn` is a metric isometry of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isometry_planarQuarterTurn : Isometry planarQuarterTurn :=
  isometry_planarQuarterTurnFun

/-- The planar quarter-turn rotation has pointed Lipschitz norm equal to `1`. -/
@[simp]
theorem norm_planarQuarterTurn : ‖planarQuarterTurn‖ = 1 :=
  Metric.lipschitzSeminorm_isometry isometry_planarQuarterTurn

/-- Composing `planarQuarterTurn` with itself yields `-1`. -/
@[simp]
theorem planarQuarterTurn_mul_self : planarQuarterTurn * planarQuarterTurn = -1 := by
  ext x i
  fin_cases i <;> simp

/-- Every real scalar belongs to the real Lipschitz resolvent set of `planarQuarterTurn`. -/
@[simp]
theorem resolventSetReal_planarQuarterTurn :
    planarQuarterTurn.resolventSetReal = Set.univ := by
  ext α
  simp only [mem_resolventSetReal_iff, mem_univ, iff_true]
  have hden : 1 + α ^ 2 ≠ 0 := by positivity
  let invMap : PointedLipschitzMap (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
    (-(1 + α ^ 2)⁻¹) • (planarQuarterTurn + α • 1)
  refine ⟨⟨planarQuarterTurn - α • 1, invMap, ?_, ?_⟩, rfl⟩
  · ext x i
    fin_cases i <;>
      simp [invMap, Fin.isValue] <;>
      field_simp [hden] <;>
      ring
  · ext x i
    fin_cases i <;>
      simp [invMap, Fin.isValue] <;>
      field_simp [hden] <;>
      ring

/-- Concrete real-Banach witness: `planarQuarterTurn` on `EuclideanSpace ℝ (Fin 2)` has empty real
Lipschitz spectrum `spectrumReal = ∅`. -/
@[simp]
theorem spectrumReal_planarQuarterTurn :
    planarQuarterTurn.spectrumReal = ∅ := by
  rw [← compl_resolventSetReal, resolventSetReal_planarQuarterTurn, compl_univ]

end PlanarQuarterTurn

end PointedLipschitzMap

end PaperLib
