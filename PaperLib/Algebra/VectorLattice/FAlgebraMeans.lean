module

public import PaperLib.Algebra.VectorLattice.FAlgebra
public import PaperLib.Algebra.VectorLattice.Means

/-!
# Geometric Means and Order Continuity in Archimedean $f$-Algebras

This bridge module connects the $f$-algebra infrastructure in
`PaperLib.Algebra.VectorLattice.FAlgebra` with the vector-lattice geometric mean and
existence-guarded infimum/supremum API in `PaperLib.Algebra.VectorLattice.Means` and
`PaperLib.Algebra.VectorLattice.Archimedean`:

1. **Order continuity on `latticeInf` and `latticeSup`**: multiplication on the left or right by
   `w ≥ 0` in an Archimedean $f$-algebra commutes with `latticeInf` and `latticeSup` whenever the
   underlying infimum or supremum exists (`IsFAlgebra.isGLB_mul_left_latticeInf`,
   `IsFAlgebra.mul_latticeInf_eq`, `IsFAlgebra.latticeInf_mul_eq`, `IsFAlgebra.isLUB_mul_left`,
   `IsFAlgebra.mul_latticeSup_eq`, `IsFAlgebra.latticeSup_mul_eq`).
2. **Geometric means and squaring in Archimedean $f$-algebras**: in any geometric-mean-closed
   Archimedean $f$-algebra, `geomMean a b * geomMean a b = a * b` for `a, b ≥ 0`
   (`IsFAlgebra.mul_self_geomMean_eq_mul`, with unital `^ 2` corollary
   `IsFAlgebra.sq_geomMean_eq_mul`).
3. **Semiprime and square-root-closed $f$-algebras**: in a semiprime Archimedean $f$-algebra,
   `c ≥ 0` satisfies `c * c = a * b` if and only if `IsGLB (geomMeanSet a b) ((2 : ℝ) • c)`
   (`IsSemiprimeFAlgebra.mul_self_eq_mul_iff_isGLB_geomMeanSet`), every square-root-closed
   Archimedean $f$-algebra is geometric mean closed (`IsSqrtClosedFAlgebra.isGeomMeanClosed`) with
   `geomMean a b = posSqrt (a * b)` (`IsSqrtClosedFAlgebra.geomMean_eq_posSqrt_mul`), and in any
   geometric-mean-closed Archimedean semiprime $f$-algebra the geometric mean satisfies
   `posSqrt (a * b) = geomMean a b`, `geomMean a b * geomMean c d = geomMean (a * c) (b * d)`,
   and `geomMean a u * geomMean b u = geomMean a b * u`.

## Main declarations

- `VectorLattice.IsFAlgebra.isGLB_mul_left_latticeInf`,
  `VectorLattice.IsFAlgebra.mul_latticeInf_eq`, `VectorLattice.IsFAlgebra.latticeInf_mul_eq`,
  `VectorLattice.IsFAlgebra.isLUB_mul_left`, `VectorLattice.IsFAlgebra.isLUB_mul_right`,
  `VectorLattice.IsFAlgebra.mul_latticeSup_eq`, `VectorLattice.IsFAlgebra.latticeSup_mul_eq`
- `VectorLattice.IsFAlgebra.mul_self_geomMean_eq_mul`, `VectorLattice.IsFAlgebra.sq_geomMean_eq_mul`
- `VectorLattice.IsSemiprimeFAlgebra.mul_self_eq_mul_iff_isGLB_geomMeanSet`,
  `VectorLattice.IsSemiprimeFAlgebra.posSqrt_mul_eq_geomMean`,
  `VectorLattice.IsSemiprimeFAlgebra.geomMean_mul_geomMean`,
  `VectorLattice.IsSemiprimeFAlgebra.geomMean_mul_geomMean_same_right`
- `VectorLattice.IsSqrtClosedFAlgebra.isGeomMeanClosed`,
  `VectorLattice.IsSqrtClosedFAlgebra.geomMean_eq_posSqrt_mul`
-/

@[expose] public section

namespace VectorLattice

section OrderContinuityLattice

variable {F : Type*} [NonUnitalRing F] [Lattice F] [IsOrderedAddMonoid F]
  [IsArchimedeanLatticeGroup F] [IsFAlgebra F] [Module ℝ F] [PosSMulMono ℝ F]

/-- Left multiplication by `w ≥ 0` maps `s` to a set with GLB `w * latticeInf s` whenever `s`
admits a GLB. -/
theorem IsFAlgebra.isGLB_mul_left_latticeInf [SMulCommClass ℝ F F] {s : Set F} {w : F}
    (hs : ∃ a : F, IsGLB s a) (hw : 0 ≤ w) : IsGLB ((w * ·) '' s) (w * latticeInf s) :=
  IsFAlgebra.isGLB_mul_left (isGLB_latticeInf hs) hw

/-- Left multiplication by `w ≥ 0` commutes with `latticeInf` whenever `s` admits a GLB. -/
theorem IsFAlgebra.mul_latticeInf_eq [SMulCommClass ℝ F F] {s : Set F} {w : F}
    (hs : ∃ a : F, IsGLB s a) (hw : 0 ≤ w) : latticeInf ((w * ·) '' s) = w * latticeInf s :=
  latticeInf_eq_of_isGLB (IsFAlgebra.isGLB_mul_left_latticeInf hs hw)

/-- Right multiplication by `w ≥ 0` commutes with `latticeInf` whenever `s` admits a GLB. -/
theorem IsFAlgebra.latticeInf_mul_eq [IsScalarTower ℝ F F] {s : Set F} {w : F}
    (hs : ∃ a : F, IsGLB s a) (hw : 0 ≤ w) : latticeInf ((· * w) '' s) = latticeInf s * w :=
  latticeInf_eq_of_isGLB (IsFAlgebra.isGLB_mul_right (isGLB_latticeInf hs) hw)

/-- Order continuity of left multiplication for least upper bounds: `w * ·` (`w ≥ 0`) preserves
LUBs. -/
theorem IsFAlgebra.isLUB_mul_left [SMulCommClass ℝ F F] {s : Set F} {a w : F} (hs : IsLUB s a)
    (hw : 0 ≤ w) : IsLUB ((w * ·) '' s) (w * a) := by
  have hneg : (- ·) '' ((w * ·) '' s) = (w * ·) '' ((- ·) '' s) := by
    simp only [Set.image_image, mul_neg]
  rw [← isGLB_neg_iff_isLUB, hneg, ← mul_neg]
  exact IsFAlgebra.isGLB_mul_left
    (isLUB_neg_iff_isGLB.mp (by rw [Set.image_image]; simpa using hs)) hw

/-- Order continuity of right multiplication for least upper bounds: `· * w` (`w ≥ 0`) preserves
LUBs. -/
theorem IsFAlgebra.isLUB_mul_right [IsScalarTower ℝ F F] {s : Set F} {a w : F} (hs : IsLUB s a)
    (hw : 0 ≤ w) : IsLUB ((· * w) '' s) (a * w) := by
  have hneg : (- ·) '' ((· * w) '' s) = (· * w) '' ((- ·) '' s) := by
    simp only [Set.image_image, neg_mul]
  rw [← isGLB_neg_iff_isLUB, hneg, ← neg_mul]
  exact IsFAlgebra.isGLB_mul_right
    (isLUB_neg_iff_isGLB.mp (by rw [Set.image_image]; simpa using hs)) hw

/-- Left multiplication by `w ≥ 0` commutes with `latticeSup` whenever `s` admits a LUB. -/
theorem IsFAlgebra.mul_latticeSup_eq [SMulCommClass ℝ F F] {s : Set F} {w : F}
    (hs : ∃ a : F, IsLUB s a) (hw : 0 ≤ w) : latticeSup ((w * ·) '' s) = w * latticeSup s :=
  latticeSup_eq_of_isLUB (IsFAlgebra.isLUB_mul_left (isLUB_latticeSup hs) hw)

/-- Right multiplication by `w ≥ 0` commutes with `latticeSup` whenever `s` admits a LUB. -/
theorem IsFAlgebra.latticeSup_mul_eq [IsScalarTower ℝ F F] {s : Set F} {w : F}
    (hs : ∃ a : F, IsLUB s a) (hw : 0 ≤ w) : latticeSup ((· * w) '' s) = latticeSup s * w :=
  latticeSup_eq_of_isLUB (IsFAlgebra.isLUB_mul_right (isLUB_latticeSup hs) hw)

end OrderContinuityLattice

private lemma mul_mul_mul_comm_falgebra {F : Type*} [NonUnitalRing F] [Lattice F]
    [IsOrderedAddMonoid F] [IsArchimedeanLatticeGroup F] [IsFAlgebra F] (x y z w : F) :
    (x * y) * (z * w) = (x * z) * (y * w) := by
  rw [mul_assoc, ← mul_assoc y z w, IsFAlgebra.mul_comm y z, mul_assoc, ← mul_assoc]

section GeomMeanFAlgebra

variable {F : Type*} [NonUnitalRing F] [Lattice F] [IsOrderedAddMonoid F]
  [IsArchimedeanLatticeGroup F] [Module ℝ F] [PosSMulMono ℝ F]
  [SMulCommClass ℝ F F] [IsScalarTower ℝ F F]

/-- In a geometric-mean-closed Archimedean $f$-algebra, `geomMean a b * geomMean a b = a * b` for
all `a, b ≥ 0`. -/
theorem IsFAlgebra.mul_self_geomMean_eq_mul [IsFAlgebra F] [IsGeomMeanClosed F] {a b : F}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : geomMean a b * geomMean a b = a * b :=
  IsFAlgebra.mul_self_eq_mul_of_isGLB_geomMeanSet ha hb
    (isGLB_geomMeanSet_two_smul_geomMean ha hb)

/-- Unital `^ 2` specialization of `IsFAlgebra.mul_self_geomMean_eq_mul`:
`(geomMean a b) ^ 2 = a * b` for all `a, b ≥ 0`. -/
theorem IsFAlgebra.sq_geomMean_eq_mul {R : Type*} [Ring R] [Lattice R] [IsOrderedAddMonoid R]
    [IsArchimedeanLatticeGroup R] [IsFAlgebra R] [Module ℝ R] [PosSMulMono ℝ R]
    [SMulCommClass ℝ R R] [IsScalarTower ℝ R R] [IsGeomMeanClosed R] {a b : R} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : geomMean a b ^ 2 = a * b := by
  rw [sq, IsFAlgebra.mul_self_geomMean_eq_mul ha hb]

/-- **Buskes–Schwanke geometric-mean characterization**: in a semiprime Archimedean $f$-algebra,
for `a, b, c ≥ 0`, `c * c = a * b` iff `(2 : ℝ) • c` is the GLB of `geomMeanSet a b`. -/
theorem IsSemiprimeFAlgebra.mul_self_eq_mul_iff_isGLB_geomMeanSet [IsSemiprimeFAlgebra F]
    {a b c : F} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    c * c = a * b ↔ IsGLB (geomMeanSet a b) ((2 : ℝ) • c) := by
  refine ⟨fun hcc ↦ ⟨?_, fun y hy ↦ ?_⟩,
    IsFAlgebra.mul_self_eq_mul_of_isGLB_geomMeanSet ha hb⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    have h2c : 0 ≤ (2 : ℝ) • c := smul_nonneg (by norm_num) hc
    have hθab : 0 ≤ θ • a + θ⁻¹ • b :=
      add_nonneg (smul_nonneg hθ.le ha) (smul_nonneg (inv_nonneg.mpr hθ.le) hb)
    refine (le_iff_mul_self_le h2c hθab).mpr ?_
    have hdiff :
        (θ • a + θ⁻¹ • b) * (θ • a + θ⁻¹ • b) - ((2 : ℝ) • c) * ((2 : ℝ) • c) =
          (θ • a - θ⁻¹ • b) * (θ • a - θ⁻¹ • b) := by
      rw [add_mul, mul_add, mul_add, sub_mul, mul_sub, mul_sub]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, IsFAlgebra.mul_comm b a, hcc,
        mul_inv_cancel₀ hθ.ne', inv_mul_cancel₀ hθ.ne', one_smul]
      module
    exact sub_nonneg.mp (hdiff ▸ mul_self_nonneg _)
  · set g : F := ((2 : ℝ)⁻¹) • y⁺
    have hg0 : 0 ≤ g := smul_nonneg (by norm_num) (posPart_nonneg y)
    have h2g : (2 : ℝ) • g = y⁺ := by
      rw [smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
    refine (le_posPart y).trans (h2g ▸ smul_le_smul_of_nonneg_left
      ((le_iff_mul_self_le hg0 hc).mpr (hcc.symm ▸
        IsFAlgebra.mul_self_le_mul_of_isLowerBound_geomMeanSet ha hb hg0 fun θ hθ ↦
          h2g.symm ▸ sup_le (hy ⟨θ, hθ, rfl⟩)
            (add_nonneg (smul_nonneg hθ.le ha) (smul_nonneg (inv_nonneg.mpr hθ.le) hb))))
      (by norm_num))

/-- Every square-root-closed Archimedean $f$-algebra is geometric mean closed. -/
theorem IsSqrtClosedFAlgebra.isGeomMeanClosed [IsSqrtClosedFAlgebra F] : IsGeomMeanClosed F where
  exists_isGLB _ _ hu hv :=
    ⟨_, IsSqrtClosedFAlgebra.isGLB_geomMeanSet_two_smul_posSqrt_mul hu hv⟩

/-- In a square-root-closed Archimedean $f$-algebra, `geomMean a b = posSqrt (a * b)` for all
`a, b ≥ 0`. -/
theorem IsSqrtClosedFAlgebra.geomMean_eq_posSqrt_mul [IsSqrtClosedFAlgebra F] {a b : F}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : geomMean a b = posSqrt (a * b) := by
  rw [geomMean_eq_of_isGLB (IsSqrtClosedFAlgebra.isGLB_geomMeanSet_two_smul_posSqrt_mul ha hb),
    smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- In a geometric-mean-closed Archimedean semiprime $f$-algebra, `posSqrt (a * b) = geomMean a b`
for all `a, b ≥ 0`. -/
theorem IsSemiprimeFAlgebra.posSqrt_mul_eq_geomMean [IsSemiprimeFAlgebra F] [IsGeomMeanClosed F]
    {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : posSqrt (a * b) = geomMean a b :=
  posSqrt_eq_of_mul_self (geomMean_nonneg ha hb) (IsFAlgebra.mul_self_geomMean_eq_mul ha hb)

/-- Multiplicativity of the geometric mean in a geometric-mean-closed Archimedean semiprime
$f$-algebra: `geomMean a b * geomMean c d = geomMean (a * c) (b * d)` for `a, b, c, d ≥ 0`. -/
theorem IsSemiprimeFAlgebra.geomMean_mul_geomMean [IsSemiprimeFAlgebra F] [IsGeomMeanClosed F]
    {a b c d : F} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    geomMean a b * geomMean c d = geomMean (a * c) (b * d) := by
  have h1 : 0 ≤ geomMean a b * geomMean c d :=
    IsFAlgebra.mul_nonneg (geomMean_nonneg ha hb) (geomMean_nonneg hc hd)
  have h2 : 0 ≤ geomMean (a * c) (b * d) :=
    geomMean_nonneg (IsFAlgebra.mul_nonneg ha hc) (IsFAlgebra.mul_nonneg hb hd)
  refine (eq_iff_mul_self_eq h1 h2).mpr ?_
  rw [mul_mul_mul_comm_falgebra, IsFAlgebra.mul_self_geomMean_eq_mul ha hb,
    IsFAlgebra.mul_self_geomMean_eq_mul hc hd,
    IsFAlgebra.mul_self_geomMean_eq_mul (IsFAlgebra.mul_nonneg ha hc) (IsFAlgebra.mul_nonneg hb hd),
    mul_mul_mul_comm_falgebra a b c d]

/-- Common-factor extraction for the geometric mean in a geometric-mean-closed Archimedean
semiprime $f$-algebra: `geomMean a u * geomMean b u = geomMean a b * u` for `a, b, u ≥ 0`. -/
theorem IsSemiprimeFAlgebra.geomMean_mul_geomMean_same_right [IsSemiprimeFAlgebra F]
    [IsGeomMeanClosed F] {a b u : F} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) :
    geomMean a u * geomMean b u = geomMean a b * u := by
  have h1 : 0 ≤ geomMean a u * geomMean b u :=
    IsFAlgebra.mul_nonneg (geomMean_nonneg ha hu) (geomMean_nonneg hb hu)
  have h2 : 0 ≤ geomMean a b * u := IsFAlgebra.mul_nonneg (geomMean_nonneg ha hb) hu
  refine (eq_iff_mul_self_eq h1 h2).mpr ?_
  rw [mul_mul_mul_comm_falgebra (geomMean a u) (geomMean b u),
    mul_mul_mul_comm_falgebra (geomMean a b) u,
    IsFAlgebra.mul_self_geomMean_eq_mul ha hu, IsFAlgebra.mul_self_geomMean_eq_mul hb hu,
    IsFAlgebra.mul_self_geomMean_eq_mul ha hb, mul_mul_mul_comm_falgebra a u b u]

end GeomMeanFAlgebra

end VectorLattice
