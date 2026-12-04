module

public import PaperLib.Analysis.Normed.BanachLattice.ConeSpan
public import Mathlib.Analysis.Complex.Basic

/-!
# Complex Banach Lattices, Real Parts, and Positive Decompositions

This module defines the `PaperLib.OrderedComplexBanachLattice` typeclass for complex normed spaces
equipped with a translation-invariant, real-cone-invariant, order-closed partial order, a lattice
modulus `latticeModulus`, and continuous `ℝ`-linear real- and imaginary-part projections `rePart`
and `imPart` (following Schaefer, *Banach Lattices and Positive Operators*, Ch. II §11, and
Meyer-Nieberg, *Banach Lattices*, §2.2), together with its core calculus, $1$-Lipschitz
continuity, four-part norm-controlled positive decomposition, and canonical `ℂ` instance.

## Main declarations

- `PaperLib.OrderedComplexBanachLattice`: typeclass equipping an ordered complex normed space with
  `latticeModulus`, `rePart`, and `imPart`.
- `PaperLib.OrderedComplexBanachLattice.realPart`,
  `PaperLib.OrderedComplexBanachLattice.realPart_def`,
  `PaperLib.OrderedComplexBanachLattice.mem_realPart_iff`,
  `PaperLib.OrderedComplexBanachLattice.realPart_eq_coneSpanSubmodule`,
  `PaperLib.OrderedComplexBanachLattice.rePart_eq_self_iff`,
  `PaperLib.OrderedComplexBanachLattice.isClosed_realPart`,
  `PaperLib.OrderedComplexBanachLattice.instCompleteSpaceRealPart`: identification of `ker imPart`
  with `coneSpanSubmodule E`, closedness, and completeness when `[CompleteSpace E]`.
- `PaperLib.OrderedComplexBanachLattice.rePart_I_smul`,
  `PaperLib.OrderedComplexBanachLattice.imPart_I_smul`,
  `PaperLib.OrderedComplexBanachLattice.rePart_smul_complex`,
  `PaperLib.OrderedComplexBanachLattice.imPart_smul_complex`,
  `PaperLib.OrderedComplexBanachLattice.imPart_le_latticeModulus`,
  `PaperLib.OrderedComplexBanachLattice.latticeModulus_zero`,
  `PaperLib.OrderedComplexBanachLattice.latticeModulus_neg`,
  `PaperLib.OrderedComplexBanachLattice.latticeModulus_of_nonneg`,
  `PaperLib.OrderedComplexBanachLattice.latticeModulus_latticeModulus`,
  `PaperLib.OrderedComplexBanachLattice.latticeModulus_eq_zero_iff`,
  `PaperLib.OrderedComplexBanachLattice.latticeModulus_le_iff_of_mem_realPart`,
  `PaperLib.OrderedComplexBanachLattice.norm_le_norm_of_latticeModulus_le`,
  `PaperLib.OrderedComplexBanachLattice.latticeModulus_rePart_le`,
  `PaperLib.OrderedComplexBanachLattice.latticeModulus_imPart_le`: algebraic, order, and norm
  calculus.
- `PaperLib.OrderedComplexBanachLattice.lipschitzWith_latticeModulus`,
  `PaperLib.OrderedComplexBanachLattice.continuous_latticeModulus`,
  `PaperLib.OrderedComplexBanachLattice.exists_four_nonneg_decomp`: $1$-Lipschitz continuity of
  `latticeModulus` and four-part norm-controlled positive decomposition.
- `PaperLib.OrderedComplexBanachLattice.instComplex`,
  `PaperLib.OrderedComplexBanachLattice.complex_latticeModulus`,
  `PaperLib.OrderedComplexBanachLattice.complex_rePart`,
  `PaperLib.OrderedComplexBanachLattice.complex_imPart`,
  `PaperLib.OrderedComplexBanachLattice.exists_latticeModulus_ne_zero`,
  `PaperLib.OrderedComplexBanachLattice.complex_I_notMem_realPart`,
  `PaperLib.OrderedComplexBanachLattice.complex_latticeModulus_I`,
  `PaperLib.OrderedComplexBanachLattice.complex_not_zero_le_I`: canonical `ℂ` instance and
  separation witnesses.
-/

public section

open Filter Metric Set Topology

namespace PaperLib

/-- Typeclass equipping an ordered complex normed vector space `E` (with translation-invariant
partial order, nonnegative real scalar monotonicity, and order-closed topology) with a lattice
modulus `latticeModulus` and continuous `ℝ`-linear real- and imaginary-part projections `rePart`
and `imPart`. -/
class OrderedComplexBanachLattice (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [PartialOrder E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [OrderClosedTopology E] where
  /-- The lattice modulus `|h|` of a vector `h : E`. -/
  latticeModulus : E → E
  /-- The continuous `ℝ`-linear real-part projection on `E`. -/
  rePart : E →L[ℝ] E
  /-- The continuous `ℝ`-linear imaginary-part projection on `E`. -/
  imPart : E →L[ℝ] E
  /-- The lattice modulus is always nonnegative. -/
  latticeModulus_nonneg : ∀ h : E, 0 ≤ latticeModulus h
  /-- Complex scalar homogeneity of the lattice modulus: `|c • h| = ‖c‖ • |h|`. -/
  latticeModulus_smul : ∀ (c : ℂ) (h : E), latticeModulus (c • h) = ‖c‖ • latticeModulus h
  /-- Triangle inequality for the lattice modulus. -/
  latticeModulus_add_le :
    ∀ h₁ h₂ : E, latticeModulus (h₁ + h₂) ≤ latticeModulus h₁ + latticeModulus h₂
  /-- Real and imaginary decomposition `rePart h + I • imPart h = h`. -/
  rePart_add_I_smul_imPart : ∀ h : E, rePart h + Complex.I • imPart h = h
  /-- The real part fixes nonnegative vectors. -/
  rePart_of_nonneg : ∀ ⦃f : E⦄, 0 ≤ f → rePart f = f
  /-- The imaginary part vanishes on nonnegative vectors. -/
  imPart_of_nonneg : ∀ ⦃f : E⦄, 0 ≤ f → imPart f = 0
  /-- The real part vanishes on `I • f` for nonnegative `f`. -/
  rePart_I_smul_of_nonneg : ∀ ⦃f : E⦄, 0 ≤ f → rePart (Complex.I • f) = 0
  /-- Every real part belongs to the real cone span `E_+ - E_+`. -/
  rePart_mem_coneSpan : ∀ h : E, rePart h ∈ coneSpanSubmodule E
  /-- Every imaginary part belongs to the real cone span `E_+ - E_+`. -/
  imPart_mem_coneSpan : ∀ h : E, imPart h ∈ coneSpanSubmodule E
  /-- Any element with vanishing imaginary part satisfies `x ≤ |x|`. -/
  le_latticeModulus_of_imPart_eq_zero : ∀ ⦃x : E⦄, imPart x = 0 → x ≤ latticeModulus x
  /-- Any nonnegative upper bound on `x` and `-x` (when `imPart x = 0`) bounds `|x|`. -/
  latticeModulus_le_of_imPart_eq_zero :
    ∀ ⦃x u : E⦄, imPart x = 0 → 0 ≤ u → x ≤ u → -x ≤ u → latticeModulus x ≤ u
  /-- The real part is bounded above by the lattice modulus. -/
  rePart_le_latticeModulus : ∀ h : E, rePart h ≤ latticeModulus h
  /-- The lattice modulus is norm-preserving: `‖|h|‖ = ‖h‖`. -/
  norm_latticeModulus : ∀ h : E, ‖latticeModulus h‖ = ‖h‖
  /-- The norm is monotone on the positive cone. -/
  norm_mono_of_nonneg : ∀ ⦃u v : E⦄, 0 ≤ u → u ≤ v → ‖u‖ ≤ ‖v‖

attribute [simp] OrderedComplexBanachLattice.latticeModulus_smul
attribute [simp] OrderedComplexBanachLattice.rePart_add_I_smul_imPart
attribute [simp] OrderedComplexBanachLattice.rePart_of_nonneg
attribute [simp] OrderedComplexBanachLattice.imPart_of_nonneg
attribute [simp] OrderedComplexBanachLattice.norm_latticeModulus

namespace OrderedComplexBanachLattice

section CoreAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [PartialOrder E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [OrderClosedTopology E] [OrderedComplexBanachLattice E]

variable (E) in
/-- The real-part subspace `ker imPart` of a complex Banach lattice `E`. -/
@[expose] noncomputable def realPart : Submodule ℝ E :=
  LinearMap.ker (imPart (E := E)).toLinearMap

variable (E) in
theorem realPart_def : realPart E = LinearMap.ker (imPart (E := E)).toLinearMap := rfl

@[simp, grind =]
theorem mem_realPart_iff {x : E} : x ∈ realPart E ↔ imPart x = 0 := Iff.rfl

variable (E) in
/-- The real-part subspace `realPart E` coincides with the real cone span `coneSpanSubmodule E`. -/
theorem realPart_eq_coneSpanSubmodule : realPart E = coneSpanSubmodule E := by
  ext x
  constructor
  · intro hx
    have him : imPart x = 0 := mem_realPart_iff.mp hx
    have hre : rePart x = x := by
      simpa [him] using rePart_add_I_smul_imPart x
    rw [← hre]
    exact rePart_mem_coneSpan x
  · intro hx
    rw [mem_coneSpanSubmodule_iff] at hx
    obtain ⟨y, z, hy, hz, rfl⟩ := hx
    rw [mem_realPart_iff, map_sub, imPart_of_nonneg hy, imPart_of_nonneg hz, sub_zero]

/-- An element `x : E` satisfies `rePart x = x` if and only if `x ∈ realPart E`. -/
@[simp]
theorem rePart_eq_self_iff {x : E} : rePart x = x ↔ x ∈ realPart E := by
  constructor
  · intro h
    have hmem : rePart x ∈ coneSpanSubmodule E := rePart_mem_coneSpan x
    rw [← realPart_eq_coneSpanSubmodule E] at hmem
    rwa [h] at hmem
  · intro hx
    simpa [mem_realPart_iff.mp hx] using rePart_add_I_smul_imPart x

theorem rePart_eq_self_of_mem_realPart {x : E} (hx : x ∈ realPart E) : rePart x = x :=
  rePart_eq_self_iff.mpr hx

theorem imPart_eq_zero_of_mem_realPart {x : E} (hx : x ∈ realPart E) : imPart x = 0 :=
  mem_realPart_iff.mp hx

@[simp]
theorem rePart_rePart (h : E) : rePart (rePart h) = rePart h := by
  rw [rePart_eq_self_iff, realPart_eq_coneSpanSubmodule]
  exact rePart_mem_coneSpan h

@[simp]
theorem imPart_rePart (h : E) : imPart (rePart h) = 0 := by
  rw [← mem_realPart_iff, realPart_eq_coneSpanSubmodule]
  exact rePart_mem_coneSpan h

@[simp]
theorem rePart_imPart (h : E) : rePart (imPart h) = imPart h := by
  rw [rePart_eq_self_iff, realPart_eq_coneSpanSubmodule]
  exact imPart_mem_coneSpan h

@[simp]
theorem imPart_imPart (h : E) : imPart (imPart h) = 0 := by
  rw [← mem_realPart_iff, realPart_eq_coneSpanSubmodule]
  exact imPart_mem_coneSpan h

variable (E) in
/-- The real-part subspace `realPart E` is closed in `E`. -/
theorem isClosed_realPart : IsClosed (realPart E : Set E) := by
  have heq : (realPart E : Set E) = imPart ⁻¹' {0} := by
    ext x
    simp
  rw [heq]
  exact isClosed_singleton.preimage imPart.continuous

/-- When `E` is complete, `realPart E` is a real Banach space. -/
instance instCompleteSpaceRealPart [CompleteSpace E] : CompleteSpace (realPart E) :=
  (isClosed_realPart E).completeSpace_coe

private lemma rePart_I_smul_of_mem_realPart {x : E} (hx : x ∈ realPart E) :
    rePart (Complex.I • x) = 0 := by
  rw [realPart_eq_coneSpanSubmodule, mem_coneSpanSubmodule_iff] at hx
  obtain ⟨y, z, hy, hz, rfl⟩ := hx
  rw [smul_sub, map_sub, rePart_I_smul_of_nonneg hy, rePart_I_smul_of_nonneg hz, sub_zero]

private lemma imPart_I_smul_of_mem_realPart {x : E} (hx : x ∈ realPart E) :
    imPart (Complex.I • x) = x := by
  have hdec := rePart_add_I_smul_imPart (Complex.I • x)
  rw [rePart_I_smul_of_mem_realPart hx, zero_add] at hdec
  have hmul := congrArg ((-Complex.I) • ·) hdec
  simpa [smul_smul] using hmul

@[simp]
theorem rePart_I_smul (h : E) : rePart (Complex.I • h) = -imPart h := by
  have hdec : h = rePart h + Complex.I • imPart h := (rePart_add_I_smul_imPart h).symm
  have hre : rePart h ∈ realPart E := mem_realPart_iff.mpr (imPart_rePart h)
  have him : imPart h ∈ realPart E := mem_realPart_iff.mpr (imPart_imPart h)
  calc
    rePart (Complex.I • h)
        = rePart (Complex.I • rePart h + (Complex.I * Complex.I) • imPart h) := by
          nth_rw 1 [hdec]
          rw [smul_add, smul_smul]
    _ = rePart (Complex.I • rePart h) + rePart (-imPart h) := by
          rw [Complex.I_mul_I, neg_one_smul, map_add]
    _ = -imPart h := by
          rw [rePart_I_smul_of_mem_realPart hre, zero_add, map_neg,
            rePart_eq_self_of_mem_realPart him]

@[simp]
theorem imPart_I_smul (h : E) : imPart (Complex.I • h) = rePart h := by
  have hdec : h = rePart h + Complex.I • imPart h := (rePart_add_I_smul_imPart h).symm
  have hre : rePart h ∈ realPart E := mem_realPart_iff.mpr (imPart_rePart h)
  calc
    imPart (Complex.I • h)
        = imPart (Complex.I • rePart h + (Complex.I * Complex.I) • imPart h) := by
          nth_rw 1 [hdec]
          rw [smul_add, smul_smul]
    _ = imPart (Complex.I • rePart h) + imPart (-imPart h) := by
          rw [Complex.I_mul_I, neg_one_smul, map_add]
    _ = rePart h := by
          rw [imPart_I_smul_of_mem_realPart hre, map_neg, imPart_imPart, neg_zero, add_zero]

/-- Real part of a complex scalar multiple `c • h`. -/
theorem rePart_smul_complex (c : ℂ) (h : E) :
    rePart (c • h) = c.re • rePart h - c.im • imPart h := by
  have hc : c • h = c.re • h + c.im • (Complex.I • h) := by
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, Complex.coe_smul, mul_smul, Complex.coe_smul]
  rw [hc, map_add, map_smul, map_smul, rePart_I_smul, smul_neg, sub_eq_add_neg]

/-- Imaginary part of a complex scalar multiple `c • h`. -/
theorem imPart_smul_complex (c : ℂ) (h : E) :
    imPart (c • h) = c.re • imPart h + c.im • rePart h := by
  have hc : c • h = c.re • h + c.im • (Complex.I • h) := by
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, Complex.coe_smul, mul_smul, Complex.coe_smul]
  rw [hc, map_add, map_smul, map_smul, imPart_I_smul]

theorem latticeModulus_zero : latticeModulus (0 : E) = 0 := by
  have h := latticeModulus_smul (0 : ℂ) (0 : E)
  simpa using h

@[simp]
theorem latticeModulus_neg (h : E) : latticeModulus (-h) = latticeModulus h := by
  have h' := latticeModulus_smul (-1 : ℂ) h
  simpa using h'

@[simp]
theorem latticeModulus_of_nonneg {f : E} (hf : 0 ≤ f) : latticeModulus f = f := by
  refine le_antisymm ?_ (le_latticeModulus_of_imPart_eq_zero (imPart_of_nonneg hf))
  exact latticeModulus_le_of_imPart_eq_zero (imPart_of_nonneg hf) hf le_rfl
    ((neg_nonpos.mpr hf).trans hf)

@[simp]
theorem latticeModulus_latticeModulus (h : E) :
    latticeModulus (latticeModulus h) = latticeModulus h :=
  latticeModulus_of_nonneg (latticeModulus_nonneg h)

@[simp]
theorem latticeModulus_eq_zero_iff {h : E} : latticeModulus h = 0 ↔ h = 0 := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ by rw [hz, latticeModulus_zero]⟩
  rw [← norm_eq_zero, ← norm_latticeModulus, hz, norm_zero]

/-- Characterization of upper bounds on the lattice modulus for vectors in `realPart E`. -/
theorem latticeModulus_le_iff_of_mem_realPart {x u : E} (hx : x ∈ realPart E) (hu : 0 ≤ u) :
    latticeModulus x ≤ u ↔ -u ≤ x ∧ x ≤ u := by
  have him : imPart x = 0 := mem_realPart_iff.mp hx
  constructor
  · intro hle
    have h1 : x ≤ u := (le_latticeModulus_of_imPart_eq_zero him).trans hle
    have him_neg : imPart (-x) = 0 := by simp [him]
    have h2 : -x ≤ u := by
      calc
        -x ≤ latticeModulus (-x) := le_latticeModulus_of_imPart_eq_zero him_neg
        _ = latticeModulus x := latticeModulus_neg x
        _ ≤ u := hle
    exact ⟨neg_le.mp h2, h1⟩
  · rintro ⟨h1, h2⟩
    exact latticeModulus_le_of_imPart_eq_zero him hu h2 (neg_le.mp h1)

/-- Monotonicity of the norm under lattice-modulus domination. -/
theorem norm_le_norm_of_latticeModulus_le {x y : E}
    (h : latticeModulus x ≤ latticeModulus y) : ‖x‖ ≤ ‖y‖ := by
  rw [← norm_latticeModulus x, ← norm_latticeModulus y]
  exact norm_mono_of_nonneg (latticeModulus_nonneg x) h

theorem neg_rePart_le_latticeModulus (h : E) : -rePart h ≤ latticeModulus h := by
  simpa [map_neg, latticeModulus_neg] using rePart_le_latticeModulus (-h)

theorem imPart_le_latticeModulus (h : E) : imPart h ≤ latticeModulus h := by
  have h1 := rePart_le_latticeModulus ((-Complex.I) • h)
  have hre : rePart ((-Complex.I) • h) = imPart h := by
    rw [neg_smul, map_neg, rePart_I_smul, neg_neg]
  have hmod : latticeModulus ((-Complex.I) • h) = latticeModulus h := by
    rw [latticeModulus_smul, norm_neg, Complex.norm_I, one_smul]
  rwa [hre, hmod] at h1

theorem neg_imPart_le_latticeModulus (h : E) : -imPart h ≤ latticeModulus h := by
  simpa [map_neg, latticeModulus_neg] using imPart_le_latticeModulus (-h)

theorem latticeModulus_rePart_le (h : E) : latticeModulus (rePart h) ≤ latticeModulus h :=
  latticeModulus_le_of_imPart_eq_zero (imPart_rePart h) (latticeModulus_nonneg h)
    (rePart_le_latticeModulus h) (neg_rePart_le_latticeModulus h)

theorem latticeModulus_imPart_le (h : E) : latticeModulus (imPart h) ≤ latticeModulus h :=
  latticeModulus_le_of_imPart_eq_zero (imPart_imPart h) (latticeModulus_nonneg h)
    (imPart_le_latticeModulus h) (neg_imPart_le_latticeModulus h)

/-- The lattice modulus is `1`-Lipschitz on `E`. -/
theorem lipschitzWith_latticeModulus : LipschitzWith 1 (latticeModulus (E := E)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have h1 : latticeModulus x - latticeModulus y ≤ latticeModulus (x - y) := by
    refine sub_le_iff_le_add.mpr ?_
    simpa [sub_add_cancel] using latticeModulus_add_le (x - y) y
  have h2 : -(latticeModulus x - latticeModulus y) ≤ latticeModulus (x - y) := by
    rw [neg_sub]
    refine sub_le_iff_le_add.mpr ?_
    have hadd := latticeModulus_add_le (y - x) x
    rw [sub_add_cancel, ← neg_sub x y, latticeModulus_neg] at hadd
    exact hadd
  have him : imPart (latticeModulus x - latticeModulus y) = 0 := by
    rw [map_sub, imPart_of_nonneg (latticeModulus_nonneg x),
      imPart_of_nonneg (latticeModulus_nonneg y), sub_zero]
  have hmod : latticeModulus (latticeModulus x - latticeModulus y) ≤ latticeModulus (x - y) :=
    latticeModulus_le_of_imPart_eq_zero him (latticeModulus_nonneg (x - y)) h1 h2
  rw [← norm_latticeModulus (latticeModulus x - latticeModulus y), ← norm_latticeModulus (x - y)]
  exact norm_mono_of_nonneg (latticeModulus_nonneg _) hmod

/-- The lattice modulus is continuous on `E`. -/
@[continuity, fun_prop]
theorem continuous_latticeModulus : Continuous (latticeModulus (E := E)) :=
  lipschitzWith_latticeModulus.continuous

/-- Every element `h : E` decomposes as `(u₁ - u₂) + I • (v₁ - v₂)` with four nonnegative
components each having norm at most `‖h‖`. -/
theorem exists_four_nonneg_decomp (h : E) :
    ∃ u₁ u₂ v₁ v₂ : E, 0 ≤ u₁ ∧ 0 ≤ u₂ ∧ 0 ≤ v₁ ∧ 0 ≤ v₂ ∧
      ‖u₁‖ ≤ ‖h‖ ∧ ‖u₂‖ ≤ ‖h‖ ∧ ‖v₁‖ ≤ ‖h‖ ∧ ‖v₂‖ ≤ ‖h‖ ∧
      h = (u₁ - u₂) + Complex.I • (v₁ - v₂) := by
  let u₁ : E := (2⁻¹ : ℝ) • (latticeModulus (rePart h) + rePart h)
  let u₂ : E := (2⁻¹ : ℝ) • (latticeModulus (rePart h) - rePart h)
  let v₁ : E := (2⁻¹ : ℝ) • (latticeModulus (imPart h) + imPart h)
  let v₂ : E := (2⁻¹ : ℝ) • (latticeModulus (imPart h) - imPart h)
  have hhalf : (0 : ℝ) ≤ 2⁻¹ := by norm_num
  have hre_le : rePart h ≤ latticeModulus (rePart h) :=
    le_latticeModulus_of_imPart_eq_zero (imPart_rePart h)
  have hre_neg_le : -rePart h ≤ latticeModulus (rePart h) := by
    simpa [map_neg, latticeModulus_neg] using
      le_latticeModulus_of_imPart_eq_zero (x := -rePart h) (by simp)
  have him_le : imPart h ≤ latticeModulus (imPart h) :=
    le_latticeModulus_of_imPart_eq_zero (imPart_imPart h)
  have him_neg_le : -imPart h ≤ latticeModulus (imPart h) := by
    simpa [map_neg, latticeModulus_neg] using
      le_latticeModulus_of_imPart_eq_zero (x := -imPart h) (by simp)
  have hu₁0 : 0 ≤ u₁ := smul_nonneg hhalf (neg_le_iff_add_nonneg.mp hre_neg_le)
  have hu₂0 : 0 ≤ u₂ := smul_nonneg hhalf (sub_nonneg.mpr hre_le)
  have hv₁0 : 0 ≤ v₁ := smul_nonneg hhalf (neg_le_iff_add_nonneg.mp him_neg_le)
  have hv₂0 : 0 ≤ v₂ := smul_nonneg hhalf (sub_nonneg.mpr him_le)
  have hhalf_add : ∀ z : E, (2⁻¹ : ℝ) • (z + z) = z := fun z ↦ by
    rw [smul_add, ← add_smul]
    norm_num
  have hu₁_le : u₁ ≤ latticeModulus h := by
    refine le_trans ?_ (latticeModulus_rePart_le h)
    calc
      u₁ ≤ (2⁻¹ : ℝ) • (latticeModulus (rePart h) + latticeModulus (rePart h)) :=
            smul_le_smul_of_nonneg_left (add_le_add_right hre_le _) hhalf
      _ = latticeModulus (rePart h) := hhalf_add _
  have hu₂_le : u₂ ≤ latticeModulus h := by
    refine le_trans ?_ (latticeModulus_rePart_le h)
    calc
      u₂ ≤ (2⁻¹ : ℝ) • (latticeModulus (rePart h) + latticeModulus (rePart h)) := by
            refine smul_le_smul_of_nonneg_left ?_ hhalf
            rw [sub_eq_add_neg]
            exact add_le_add_right hre_neg_le _
      _ = latticeModulus (rePart h) := hhalf_add _
  have hv₁_le : v₁ ≤ latticeModulus h := by
    refine le_trans ?_ (latticeModulus_imPart_le h)
    calc
      v₁ ≤ (2⁻¹ : ℝ) • (latticeModulus (imPart h) + latticeModulus (imPart h)) :=
            smul_le_smul_of_nonneg_left (add_le_add_right him_le _) hhalf
      _ = latticeModulus (imPart h) := hhalf_add _
  have hv₂_le : v₂ ≤ latticeModulus h := by
    refine le_trans ?_ (latticeModulus_imPart_le h)
    calc
      v₂ ≤ (2⁻¹ : ℝ) • (latticeModulus (imPart h) + latticeModulus (imPart h)) := by
            refine smul_le_smul_of_nonneg_left ?_ hhalf
            rw [sub_eq_add_neg]
            exact add_le_add_right him_neg_le _
      _ = latticeModulus (imPart h) := hhalf_add _
  have hnorm_bound : ∀ {w : E}, 0 ≤ w → w ≤ latticeModulus h → ‖w‖ ≤ ‖h‖ := fun hw0 hwl ↦
    (norm_mono_of_nonneg hw0 hwl).trans_eq (norm_latticeModulus h)
  have hu_sub : u₁ - u₂ = rePart h := by
    dsimp [u₁, u₂]
    rw [← smul_sub, add_sub_sub_cancel, ← two_smul ℝ, smul_smul]
    norm_num
  have hv_sub : v₁ - v₂ = imPart h := by
    dsimp [v₁, v₂]
    rw [← smul_sub, add_sub_sub_cancel, ← two_smul ℝ, smul_smul]
    norm_num
  refine ⟨u₁, u₂, v₁, v₂, hu₁0, hu₂0, hv₁0, hv₂0, hnorm_bound hu₁0 hu₁_le,
    hnorm_bound hu₂0 hu₂_le, hnorm_bound hv₁0 hv₁_le, hnorm_bound hv₂0 hv₂_le, ?_⟩
  rw [hu_sub, hv_sub, rePart_add_I_smul_imPart]

end CoreAPI

/-! ### Canonical `ℂ` Instance and Separation Witnesses -/

section ComplexInstance

open scoped ComplexOrder

/-- The complex numbers `ℂ` form a canonical complex Banach lattice under `ComplexOrder`, with
`latticeModulus z = (‖z‖ : ℂ)`, `rePart z = (z.re : ℂ)`, and `imPart z = (z.im : ℂ)`. -/
noncomputable instance instComplex : OrderedComplexBanachLattice ℂ where
  latticeModulus z := (‖z‖ : ℂ)
  rePart := Complex.ofRealCLM.comp Complex.reCLM
  imPart := Complex.ofRealCLM.comp Complex.imCLM
  latticeModulus_nonneg z := Complex.zero_le_real.mpr (norm_nonneg z)
  latticeModulus_smul c z := by
    simp only [smul_eq_mul, norm_mul, Complex.real_smul, Complex.ofReal_mul]
  latticeModulus_add_le z₁ z₂ := by
    simpa only [← Complex.ofReal_add, Complex.real_le_real] using norm_add_le z₁ z₂
  rePart_add_I_smul_imPart z := by
    simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.ofRealCLM_apply,
      Complex.imCLM_apply, smul_eq_mul]
    simp [mul_comm Complex.I]
  rePart_of_nonneg f hf := by
    rw [Complex.nonneg_iff] at hf
    simp [Complex.ext_iff, hf.2]
  imPart_of_nonneg f hf := by
    rw [Complex.nonneg_iff] at hf
    simp [← hf.2]
  rePart_I_smul_of_nonneg f hf := by
    rw [Complex.nonneg_iff] at hf
    simp [← hf.2]
  rePart_mem_coneSpan z := by
    rw [mem_coneSpanSubmodule_iff]
    refine ⟨((max z.re 0 : ℝ) : ℂ), ((max (-z.re) 0 : ℝ) : ℂ),
      Complex.zero_le_real.mpr (le_max_right _ _),
      Complex.zero_le_real.mpr (le_max_right _ _), ?_⟩
    simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.ofRealCLM_apply]
    norm_cast
    cases le_total z.re 0 <;> simp [*]
  imPart_mem_coneSpan z := by
    rw [mem_coneSpanSubmodule_iff]
    refine ⟨((max z.im 0 : ℝ) : ℂ), ((max (-z.im) 0 : ℝ) : ℂ),
      Complex.zero_le_real.mpr (le_max_right _ _),
      Complex.zero_le_real.mpr (le_max_right _ _), ?_⟩
    simp only [ContinuousLinearMap.comp_apply, Complex.imCLM_apply, Complex.ofRealCLM_apply]
    norm_cast
    cases le_total z.im 0 <;> simp [*]
  le_latticeModulus_of_imPart_eq_zero x hx := by
    simp only [ContinuousLinearMap.comp_apply, Complex.imCLM_apply, Complex.ofRealCLM_apply,
      Complex.ofReal_eq_zero] at hx
    rw [Complex.le_def]
    exact ⟨(Complex.re_le_norm x).trans_eq (Complex.ofReal_re ‖x‖).symm,
      hx.trans (Complex.ofReal_im ‖x‖).symm⟩
  latticeModulus_le_of_imPart_eq_zero x u hx hu hxu hnxu := by
    simp only [ContinuousLinearMap.comp_apply, Complex.imCLM_apply, Complex.ofRealCLM_apply,
      Complex.ofReal_eq_zero] at hx
    rw [Complex.nonneg_iff] at hu
    rw [Complex.le_def] at hxu hnxu ⊢
    have habs : |x.re| ≤ u.re := abs_le.mpr ⟨neg_le.mp hnxu.1, hxu.1⟩
    have hnorm : ‖x‖ = |x.re| := by rw [← Complex.abs_re_eq_norm.mpr hx]
    exact ⟨by simpa [hnorm] using habs, (Complex.ofReal_im ‖x‖).trans hu.2⟩
  rePart_le_latticeModulus h := by
    simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.ofRealCLM_apply,
      Complex.real_le_real]
    exact Complex.re_le_norm h
  norm_latticeModulus h := by
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg h)]
  norm_mono_of_nonneg u v hu huv := by
    rw [Complex.nonneg_iff] at hu
    rw [Complex.le_def] at huv
    have hu_norm : ‖u‖ = u.re := (Complex.re_eq_norm.mpr (Complex.nonneg_iff.mpr hu)).symm
    have hv_norm : ‖v‖ = v.re :=
      (Complex.re_eq_norm.mpr (Complex.nonneg_iff.mpr ⟨hu.1.trans huv.1, hu.2.trans huv.2⟩)).symm
    rw [hu_norm, hv_norm]
    exact huv.1

@[simp]
theorem complex_latticeModulus (z : ℂ) : latticeModulus z = (‖z‖ : ℂ) := rfl

@[simp]
theorem complex_rePart (z : ℂ) : rePart z = (z.re : ℂ) := rfl

@[simp]
theorem complex_imPart (z : ℂ) : imPart z = (z.im : ℂ) := rfl

/-- Every nontrivial complex Banach lattice contains an element with nonzero lattice modulus. -/
theorem exists_latticeModulus_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [PartialOrder E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [OrderClosedTopology E]
    [OrderedComplexBanachLattice E] [Nontrivial E] :
    ∃ h : E, latticeModulus h ≠ 0 := by
  obtain ⟨h, hh⟩ := exists_ne (0 : E)
  exact ⟨h, mt latticeModulus_eq_zero_iff.mp hh⟩

/-- The imaginary unit `Complex.I` does not belong to `realPart ℂ`. -/
theorem complex_I_notMem_realPart : Complex.I ∉ realPart ℂ := by
  simp

/-- The lattice modulus of `Complex.I` in `ℂ` is `1`. -/
theorem complex_latticeModulus_I : latticeModulus Complex.I = (1 : ℂ) := by
  simp

/-- `Complex.I` is not nonnegative in `ℂ` (`ComplexOrder`). -/
theorem complex_not_zero_le_I : ¬ (0 : ℂ) ≤ Complex.I := by
  rw [Complex.nonneg_iff]
  simp

end ComplexInstance

end OrderedComplexBanachLattice

end PaperLib

end
