module

public import Mathlib.Algebra.MvPolynomial.Basic
public import TauCeti.Geometry.Toric.Algebraic.AffineScheme

import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.PiLex
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Weighted Blow-ups, Cyclic Quotient Charts, and Polynomial Re-embeddings

Toric weighted blow-ups of cyclic quotient singularities, their star-subdivision affine charts,
iterated two-step charts, interchangeability of weight vectors, monomial weight valuations and
semi-invariants on multivariate polynomial rings, algebraic and schematic re-embeddings of
codimension-increasing presentations, and threefold exceptional intersection and discrepancy
formulas.

## Main declarations

- **Cyclic quotient overlattices & schemes** (`PaperLib.AlgebraicGeometry.Toric`):
  `stdBasisRat`, `ratToReal`, `cyclicOverlattice`, `cyclicOverlatticeIncl`,
  `isIntegralLattice_cyclicOverlattice`, `positiveOrthantCone`, `cyclicQuotientScheme`.
- **Weighted blow-up star subdivisions & chart isomorphisms**
  (`PaperLib.AlgebraicGeometry.Toric`):
  `subdividedConeGen`, `subdividedCone`, `weightedBlowupChart`, `coneDecompVec`,
  `InSubdividedCone`, `InSubdividedConeInterior`, `subdividedConeLinearEquiv`,
  `overlatticeEquivOfGen`, `weightedBlowupChartIsoCyclicQuotient`,
  `twoStepConeGen`, `twoStepCone`, `twoStepChartIsoReversedChart`,
  `AreInterchangeable`, `AreWeaklyInterchangeable`,
  `areWeaklyInterchangeable_of_pos`, `areInterchangeable_of_cross_ne`.
- **Polynomial weight valuations, semi-invariants & re-embedding** (`PaperLib.MvPolynomial`):
  `monomialWeight`, `weightVal`, `weightVal_mul`, `IsSemiInvariant`,
  `reembedQuotientAlgEquiv`, `reembedSpecIso`.
- **Weighted blow-up intersection & discrepancy formulas**
  (`PaperLib.AlgebraicGeometry.Toric`):
  `quotientExceptionalCube`, `hypersurfaceExceptionalCube`, `codimTwoExceptionalCube`,
  `hypersurfaceDiscrepancy`, `codimTwoDiscrepancy`.

## References

- D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*, Graduate Studies in Mathematics 124,
  American Mathematical Society, 2011.
- W. Fulton, *Introduction to Toric Varieties*, Annals of Mathematics Studies 131, Princeton
  University Press, 1993.
- M. Reid, *Young person's guide to canonical singularities*, in Algebraic Geometry, Bowdoin 1985,
  Proc. Sympos. Pure Math. 46, Part 1, American Mathematical Society, 1987, pp. 345--414.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace PaperLib.AlgebraicGeometry.Toric

open TauCeti.Toric

/-! ### Cyclic Quotient Overlattices and Affine Quotient Charts -/

section CyclicQuotient

variable {d : ℕ}

/-- The `i`-th standard rational basis vector `e_i ∈ ℚ^d`. -/
def stdBasisRat (i : Fin d) : Fin d → ℚ := Pi.single i 1

/-- Definitional unfolding of `stdBasisRat`. -/
theorem stdBasisRat_def (i : Fin d) : stdBasisRat i = Pi.single i 1 := by rfl

/-- Coordinate evaluation of `stdBasisRat`. -/
@[simp, grind =]
theorem stdBasisRat_apply (i j : Fin d) : stdBasisRat i j = if j = i then 1 else 0 := by
  simp [stdBasisRat, Pi.single_apply]

/-- Coordinatewise inclusion `ℚ^d → ℝ^d`. -/
def ratToReal (w : Fin d → ℚ) : Fin d → ℝ := fun j ↦ (w j : ℝ)

/-- Definitional unfolding of `ratToReal`. -/
theorem ratToReal_def (w : Fin d → ℚ) : ratToReal w = fun j ↦ (w j : ℝ) := by rfl

/-- Coordinate evaluation of `ratToReal`. -/
@[simp, grind =]
theorem ratToReal_apply (w : Fin d → ℚ) (j : Fin d) : ratToReal w j = (w j : ℝ) := by rfl

/-- `ratToReal` maps `0` to `0`. -/
@[simp]
theorem ratToReal_zero : ratToReal (0 : Fin d → ℚ) = 0 := by ext j; simp

/-- `ratToReal` preserves addition. -/
@[simp]
theorem ratToReal_add (w₁ w₂ : Fin d → ℚ) :
    ratToReal (w₁ + w₂) = ratToReal w₁ + ratToReal w₂ := by ext j; simp

/-- `ratToReal` preserves negation. -/
@[simp]
theorem ratToReal_neg (w : Fin d → ℚ) : ratToReal (-w) = -ratToReal w := by ext j; simp

/-- `ratToReal` preserves subtraction. -/
@[simp]
theorem ratToReal_sub (w₁ w₂ : Fin d → ℚ) :
    ratToReal (w₁ - w₂) = ratToReal w₁ - ratToReal w₂ := by ext j; simp

/-- `ratToReal` preserves rational scalar multiplication. -/
@[simp]
theorem ratToReal_smul (q : ℚ) (w : Fin d → ℚ) :
    ratToReal (q • w) = (q : ℝ) • ratToReal w := by ext j; simp

/-- `ratToReal` preserves integer scalar multiplication. -/
theorem ratToReal_zsmul (z : ℤ) (w : Fin d → ℚ) :
    ratToReal (z • w) = z • ratToReal w := by ext j; simp

/-- `ratToReal` preserves finite sums. -/
theorem ratToReal_sum {ι : Type*} (s : Finset ι) (f : ι → Fin d → ℚ) :
    ratToReal (∑ k ∈ s, f k) = ∑ k ∈ s, ratToReal (f k) := by ext j; simp

/-- `ratToReal` is injective. -/
theorem ratToReal_injective : Function.Injective (ratToReal (d := d)) := fun _ _ h ↦
  funext fun j ↦ Rat.cast_injective (congrFun h j)

/-- `ratToReal` sends `stdBasisRat i` to the `i`-th real standard basis vector `Pi.single i 1`. -/
@[simp]
theorem ratToReal_stdBasisRat (i : Fin d) :
    ratToReal (stdBasisRat i) = Pi.single i (1 : ℝ) := by
  ext j; by_cases hj : j = i <;> simp [hj]

/-- The cyclic quotient overlattice `N_v = ℤ^d + ℤv ⊂ ℚ^d` generated by the standard basis vectors
and a rational weight vector `v`. -/
def cyclicOverlattice (v : Fin d → ℚ) : Submodule ℤ (Fin d → ℚ) :=
  Submodule.span ℤ (Set.range (stdBasisRat (d := d)) ∪ {v})

/-- Definitional unfolding of `cyclicOverlattice`. -/
theorem cyclicOverlattice_def (v : Fin d → ℚ) :
    cyclicOverlattice v = Submodule.span ℤ (Set.range (stdBasisRat (d := d)) ∪ {v}) := by rfl

/-- Every standard basis vector `stdBasisRat i` lies in `cyclicOverlattice v`. -/
theorem stdBasisRat_mem_cyclicOverlattice (v : Fin d → ℚ) (i : Fin d) :
    stdBasisRat i ∈ cyclicOverlattice v :=
  Submodule.subset_span (Or.inl ⟨i, rfl⟩)

/-- The generating weight vector `v` lies in `cyclicOverlattice v`. -/
theorem self_mem_cyclicOverlattice (v : Fin d → ℚ) : v ∈ cyclicOverlattice v :=
  Submodule.subset_span (Or.inr rfl)

/-- Every integer vector lies in `cyclicOverlattice v`. -/
theorem intVec_mem_cyclicOverlattice (v : Fin d → ℚ) (u : Fin d → ℤ) :
    (fun i ↦ (u i : ℚ)) ∈ cyclicOverlattice v := by
  have hsum : (fun i ↦ (u i : ℚ)) = ∑ i : Fin d, u i • stdBasisRat i := by
    ext j; simp [Finset.sum_apply, zsmul_eq_mul]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (stdBasisRat_mem_cyclicOverlattice v i)

/-- Membership in `cyclicOverlattice v` holds iff a vector decomposes as `u + k • v` with
`u : Fin d → ℤ` and `k : ℤ`. -/
theorem mem_cyclicOverlattice_iff (v w : Fin d → ℚ) :
    w ∈ cyclicOverlattice v ↔ ∃ (u : Fin d → ℤ) (k : ℤ), w = (fun i ↦ (u i : ℚ)) + k • v := by
  constructor
  · intro hw
    refine Submodule.span_induction (p := fun x _ ↦
        ∃ (u : Fin d → ℤ) (k : ℤ), x = (fun i ↦ (u i : ℚ)) + k • v) ?_ ?_ ?_ ?_ hw
    · rintro x (⟨i, rfl⟩ | rfl)
      · exact ⟨Pi.single i 1, 0, by ext j; by_cases hj : j = i <;> simp [hj]⟩
      · exact ⟨0, 1, by ext j; simp⟩
    · exact ⟨0, 0, by ext j; simp⟩
    · rintro x y _ _ ⟨u₁, k₁, rfl⟩ ⟨u₂, k₂, rfl⟩
      exact ⟨u₁ + u₂, k₁ + k₂, by ext j; simp [add_smul]; ring⟩
    · rintro a x _ ⟨u, k, rfl⟩
      exact ⟨a • u, a * k, by ext j; simp [zsmul_eq_mul]; ring⟩
  · rintro ⟨u, k, rfl⟩
    exact Submodule.add_mem _ (intVec_mem_cyclicOverlattice v u)
      (Submodule.smul_mem _ k (self_mem_cyclicOverlattice v))

/-- The canonical additive embedding of `cyclicOverlattice v` into `Fin d → ℝ`. -/
def cyclicOverlatticeIncl (v : Fin d → ℚ) : cyclicOverlattice v →+ (Fin d → ℝ) where
  toFun x := ratToReal x.1
  map_zero' := ratToReal_zero
  map_add' x y := ratToReal_add x.1 y.1

/-- Definitional unfolding of `cyclicOverlatticeIncl`. -/
theorem cyclicOverlatticeIncl_def (v : Fin d → ℚ) :
    cyclicOverlatticeIncl v =
      { toFun := fun x ↦ ratToReal x.1
        map_zero' := ratToReal_zero
        map_add' := fun x y ↦ ratToReal_add x.1 y.1 } := by rfl

/-- Evaluation of `cyclicOverlatticeIncl`. -/
@[simp, grind =]
theorem cyclicOverlatticeIncl_apply (v : Fin d → ℚ) (x : cyclicOverlattice v) :
    cyclicOverlatticeIncl v x = ratToReal x.1 := by rfl

private def ratToRealIntLinearMap (d : ℕ) : (Fin d → ℚ) →ₗ[ℤ] (Fin d → ℝ) where
  toFun := ratToReal
  map_add' := ratToReal_add
  map_smul' := ratToReal_zsmul

private lemma exists_int_mul_commonDen_of_mem_cyclicOverlattice (v : Fin d → ℚ)
    {w : Fin d → ℚ} (hw : w ∈ cyclicOverlattice v) (j : Fin d) :
    ∃ z : ℤ, ((∏ i : Fin d, (v i).den : ℕ) : ℝ) * ratToReal w j = (z : ℝ) := by
  obtain ⟨u, k, rfl⟩ := (mem_cyclicOverlattice_iff v w).mp hw
  obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun i ↦ (v i).den) (Finset.mem_univ j)
  refine ⟨(∏ i : Fin d, (v i).den : ℕ) * u j + k * ((q : ℤ) * (v j).num), ?_⟩
  have hvj : ((∏ i : Fin d, (v i).den : ℕ) : ℚ) * v j = ((q : ℤ) * (v j).num : ℤ) := by
    have hmul : (v j) * ((v j).den : ℚ) = ((v j).num : ℚ) := Rat.mul_den_eq_num (v j)
    calc
      ((∏ i : Fin d, (v i).den : ℕ) : ℚ) * v j
          = (q : ℚ) * (v j * ((v j).den : ℚ)) := by rw [hq, Nat.cast_mul]; ring
      _ = ((q : ℤ) * (v j).num : ℤ) := by rw [hmul]; push_cast; rfl
  have hrat : ((∏ i : Fin d, (v i).den : ℕ) : ℚ) * ((u j : ℚ) + (k : ℚ) * v j) =
      (((∏ i : Fin d, (v i).den : ℕ) * u j + k * ((q : ℤ) * (v j).num) : ℤ) : ℚ) := by
    calc
      ((∏ i : Fin d, (v i).den : ℕ) : ℚ) * ((u j : ℚ) + (k : ℚ) * v j)
          = ((∏ i : Fin d, (v i).den : ℕ) : ℚ) * (u j : ℚ) +
              (k : ℚ) * (((∏ i : Fin d, (v i).den : ℕ) : ℚ) * v j) := by ring
      _ = (((∏ i : Fin d, (v i).den : ℕ) * u j + k * ((q : ℤ) * (v j).num) : ℤ) : ℚ) := by
            rw [hvj]; push_cast; ring
  simpa [ratToReal_apply, zsmul_eq_mul] using congrArg (Rat.cast (K := ℝ)) hrat

/-- The cyclic quotient overlattice `cyclicOverlattice v` embeds as an integral lattice in `ℝ^d`. -/
theorem isIntegralLattice_cyclicOverlattice (v : Fin d → ℚ) :
    IsIntegralLattice (cyclicOverlatticeIncl v) := by
  let L : Submodule ℤ (Fin d → ℝ) := (cyclicOverlattice v).map (ratToRealIntLinearMap d)
  let m : ℕ := ∏ i : Fin d, (v i).den
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Finset.prod_pos fun i _ ↦ (v i).pos)
  have hdisc : DiscreteTopology L := by
    rw [discreteTopology_iff_forall_isOpen]
    intro S
    rw [Metric.isOpen_iff]
    intro a ha
    refine ⟨(m : ℝ)⁻¹, inv_pos.mpr hm_pos, fun b hb ↦ ?_⟩
    have hba : b = a := by
      apply Subtype.ext; funext j
      obtain ⟨w, hw, hweq⟩ := L.sub_mem b.2 a.2
      obtain ⟨z, hz⟩ := exists_int_mul_commonDen_of_mem_cyclicOverlattice v hw j
      have hweqj : ratToReal w j = b.1 j - a.1 j := congrFun hweq j
      have hdist_j : |b.1 j - a.1 j| < (m : ℝ)⁻¹ := by
        have hlt : dist b.1 a.1 < (m : ℝ)⁻¹ := by
          rw [← Subtype.dist_eq]; exact Metric.mem_ball.mp hb
        exact lt_of_le_of_lt (by simpa [Real.dist_eq] using dist_le_pi_dist b.1 a.1 j) hlt
      have hmul_lt : |(z : ℝ)| < 1 := by
        rw [← hz, hweqj, abs_mul, abs_of_pos hm_pos]
        exact (mul_lt_mul_of_pos_left hdist_j hm_pos).trans_eq (mul_inv_cancel₀ hm_pos.ne')
      have hz0 : z = 0 := by
        rw [← Int.cast_abs, ← Int.cast_one] at hmul_lt
        have hlt1 : |z| < 1 := Int.cast_lt.mp hmul_lt
        have hge := le_abs_self z
        have hneg := neg_le_abs z
        omega
      have hprod0 : (m : ℝ) * (b.1 j - a.1 j) = 0 := by rw [← hweqj, hz, hz0, Int.cast_zero]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_left hm_pos.ne')
    exact hba ▸ ha
  have hspan : Submodule.span ℝ (L : Set (Fin d → ℝ)) = ⊤ := by
    refine top_unique ?_
    rw [← (Pi.basisFun ℝ (Fin d)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨stdBasisRat i, stdBasisRat_mem_cyclicOverlattice v i,
      by simp [ratToRealIntLinearMap, Pi.basisFun_apply]⟩
  have _ : DiscreteTopology L := hdisc
  have _ : IsZLattice ℝ L := ⟨hspan⟩
  have hL : IsIntegralLattice L.subtype.toAddMonoidHom := isIntegralLattice_subtype_of_isZLattice L
  let f : cyclicOverlattice v →+ L :=
    { toFun := fun x ↦ ⟨ratToReal x.1, ⟨x.1, x.2, rfl⟩⟩
      map_zero' := Subtype.ext ratToReal_zero
      map_add' := fun x y ↦ Subtype.ext (ratToReal_add x.1 y.1) }
  let e : cyclicOverlattice v ≃+ L :=
    AddEquiv.ofBijective f
      ⟨fun _ _ h ↦ Subtype.ext (ratToReal_injective (congrArg Subtype.val h)),
       fun y ↦ let ⟨w, hw, hweq⟩ := y.2; ⟨⟨w, hw⟩, Subtype.ext hweq⟩⟩
  exact (isIntegralLattice_congr e (LinearEquiv.refl ℝ (Fin d → ℝ)) (fun _ ↦ rfl)).mpr hL

/-- The positive orthant cone `ℝ≥0^d ⊂ ℝ^d` generated by the standard basis vectors. -/
def positiveOrthantCone (d : ℕ) : PointedCone ℝ (Fin d → ℝ) :=
  PointedCone.hull ℝ (Set.range (fun i : Fin d ↦ Pi.single i (1 : ℝ)))

/-- Definitional unfolding of `positiveOrthantCone`. -/
theorem positiveOrthantCone_def (d : ℕ) :
    positiveOrthantCone d =
      PointedCone.hull ℝ (Set.range (fun i : Fin d ↦ Pi.single i (1 : ℝ))) := by rfl

/-- A vector lies in `positiveOrthantCone d` iff all of its coordinates are nonnegative. -/
theorem mem_positiveOrthantCone_iff {x : Fin d → ℝ} :
    x ∈ positiveOrthantCone d ↔ ∀ i, 0 ≤ x i := by
  constructor
  · intro hx
    refine Submodule.span_induction (p := fun y _ ↦ ∀ i, 0 ≤ y i) ?_ (fun _ ↦ by simp)
      (fun _ _ _ _ hy hz i ↦ add_nonneg (hy i) (hz i))
      (fun c _ _ hy i ↦ mul_nonneg c.2 (hy i)) hx
    rintro _ ⟨j, rfl⟩ i
    by_cases h : i = j <;> simp [h]
  · intro hx
    have hsum : x = ∑ i : Fin d, (⟨x i, hx i⟩ : Nonneg ℝ) • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (PointedCone.subset_hull ⟨i, rfl⟩)

/-- The affine cyclic quotient toric scheme `ℂ^d / v` associated with `cyclicOverlattice v` and
`positiveOrthantCone d`. -/
noncomputable def cyclicQuotientScheme (v : Fin d → ℚ) : Scheme :=
  affineToricScheme (isIntegralLattice_cyclicOverlattice v) (positiveOrthantCone d)

/-- Definitional unfolding of `cyclicQuotientScheme`. -/
theorem cyclicQuotientScheme_def (v : Fin d → ℚ) :
    cyclicQuotientScheme v =
      affineToricScheme (isIntegralLattice_cyclicOverlattice v) (positiveOrthantCone d) := (rfl)

end CyclicQuotient

/-! ### Weighted Blow-up Star Subdivision Cones, Charts, and Two-Step Decompositions -/

section WeightedBlowupCones

variable {d : ℕ}

/-- The `j`-th generator of the `i`-th star-subdivision cone `σ_i = ⟨e_1, …, v₁, …, e_d⟩`,
replacing the `i`-th standard basis vector with `v₁`. -/
def subdividedConeGen (v₁ : Fin d → ℚ) (i j : Fin d) : Fin d → ℚ :=
  if j = i then v₁ else Pi.single j 1

/-- Definitional unfolding of `subdividedConeGen`. -/
theorem subdividedConeGen_def (v₁ : Fin d → ℚ) (i j : Fin d) :
    subdividedConeGen v₁ i j = if j = i then v₁ else Pi.single j 1 := by rfl

/-- At `j = i`, `subdividedConeGen v₁ i i = v₁`. -/
@[simp, grind =]
theorem subdividedConeGen_self (v₁ : Fin d → ℚ) (i : Fin d) :
    subdividedConeGen v₁ i i = v₁ := by simp [subdividedConeGen]

/-- At `j ≠ i`, `subdividedConeGen v₁ i j = Pi.single j 1`. -/
@[simp, grind =]
theorem subdividedConeGen_ne (v₁ : Fin d → ℚ) {i j : Fin d} (h : j ≠ i) :
    subdividedConeGen v₁ i j = Pi.single j 1 := by simp [subdividedConeGen, h]

/-- The `i`-th star-subdivision cone `σ_i = Cone(e_1, …, v₁, …, e_d) ⊂ ℝ^d`. -/
def subdividedCone (v₁ : Fin d → ℚ) (i : Fin d) : PointedCone ℝ (Fin d → ℝ) :=
  PointedCone.hull ℝ (Set.range (fun j ↦ ratToReal (subdividedConeGen v₁ i j)))

/-- Definitional unfolding of `subdividedCone`. -/
theorem subdividedCone_def (v₁ : Fin d → ℚ) (i : Fin d) :
    subdividedCone v₁ i =
      PointedCone.hull ℝ (Set.range (fun j ↦ ratToReal (subdividedConeGen v₁ i j))) := by rfl

/-- Every generator `ratToReal (subdividedConeGen v₁ i j)` lies in `subdividedCone v₁ i`. -/
theorem subdividedConeGen_mem_subdividedCone (v₁ : Fin d → ℚ) (i j : Fin d) :
    ratToReal (subdividedConeGen v₁ i j) ∈ subdividedCone v₁ i :=
  PointedCone.subset_hull ⟨j, rfl⟩

/-- The `i`-th affine chart `U_i` of the weighted blow-up of `ℂ^d / v` with weight vector `v₁`. -/
noncomputable def weightedBlowupChart (v v₁ : Fin d → ℚ) (i : Fin d) : Scheme :=
  affineToricScheme (isIntegralLattice_cyclicOverlattice v) (subdividedCone v₁ i)

/-- Definitional unfolding of `weightedBlowupChart`. -/
theorem weightedBlowupChart_def (v v₁ : Fin d → ℚ) (i : Fin d) :
    weightedBlowupChart v v₁ i =
      affineToricScheme (isIntegralLattice_cyclicOverlattice v) (subdividedCone v₁ i) := (rfl)

/-- The linear combination `w i • v₁ + ∑_{j ≠ i} w j • e_j` expressing a vector in the basis
of generators of the `i`-th star-subdivision cone. -/
def coneDecompVec (v₁ w : Fin d → ℚ) (i : Fin d) : Fin d → ℚ :=
  w i • v₁ + Function.update w i 0

/-- Definitional unfolding of `coneDecompVec`. -/
theorem coneDecompVec_def (v₁ w : Fin d → ℚ) (i : Fin d) :
    coneDecompVec v₁ w i = w i • v₁ + Function.update w i 0 := by rfl

/-- Evaluation of `coneDecompVec v₁ w i` at the distinguished coordinate `i`. -/
@[simp, grind =]
theorem coneDecompVec_apply_self (v₁ w : Fin d → ℚ) (i : Fin d) :
    coneDecompVec v₁ w i i = w i * v₁ i := by simp [coneDecompVec]

/-- Evaluation of `coneDecompVec v₁ w i` at any coordinate `j ≠ i`. -/
@[simp, grind =]
theorem coneDecompVec_apply_ne (v₁ w : Fin d → ℚ) {i j : Fin d} (h : j ≠ i) :
    coneDecompVec v₁ w i j = w i * v₁ j + w j := by simp [coneDecompVec, h]

/-- `coneDecompVec v₁ w i` equals the sum `∑ j, w j • subdividedConeGen v₁ i j`. -/
theorem coneDecompVec_eq_sum (v₁ w : Fin d → ℚ) (i : Fin d) :
    coneDecompVec v₁ w i = ∑ j : Fin d, w j • subdividedConeGen v₁ i j := by
  ext k; rw [Finset.sum_apply]
  by_cases hki : k = i
  · subst hki; rw [coneDecompVec_apply_self, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [subdividedConeGen, hjk, Ne.symm hjk]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  · rw [coneDecompVec_apply_ne _ _ hki, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i, (w j • subdividedConeGen v₁ i j) k =
        (w k • subdividedConeGen v₁ i k) k := by
      refine Finset.sum_eq_single k (fun j hj hjk ↦ ?_) (fun hk ↦
        (hk (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)).elim)
      simp [subdividedConeGen, (Finset.mem_erase.mp hj).1, Ne.symm hjk]
    rw [hrest]; simp [subdividedConeGen, hki]

/-- Inversion characterization of `coneDecompVec v₁ w i = v₂` when `v₁ i ≠ 0`. -/
theorem coneDecompVec_eq_iff {v₁ w v₂ : Fin d → ℚ} {i : Fin d} (hv₁ : v₁ i ≠ 0) :
    coneDecompVec v₁ w i = v₂ ↔
      w i = v₂ i / v₁ i ∧ ∀ j, j ≠ i → w j = v₂ j - (v₂ i / v₁ i) * v₁ j := by
  constructor
  · intro h
    have hi : w i = v₂ i / v₁ i :=
      eq_div_of_mul_eq hv₁ (by simpa [coneDecompVec_apply_self] using congrFun h i)
    refine ⟨hi, fun j hj ↦ ?_⟩
    have hcj := congrFun h j; rw [coneDecompVec_apply_ne _ _ hj, hi] at hcj; linarith
  · rintro ⟨hi, hj⟩; ext k
    by_cases hki : k = i
    · subst hki; rw [coneDecompVec_apply_self, hi, div_mul_cancel₀ _ hv₁]
    · rw [coneDecompVec_apply_ne _ _ hki, hi, hj k hki]; ring

/-- Predicate asserting that `v₂` lies in the closed `i`-th star-subdivision cone `σ_i` of `v₁`. -/
def InSubdividedCone (v₁ : Fin d → ℚ) (i : Fin d) (v₂ : Fin d → ℚ) : Prop :=
  ∃ w : Fin d → ℚ, (∀ j, 0 ≤ w j) ∧ v₂ = coneDecompVec v₁ w i

/-- Definitional unfolding of `InSubdividedCone`. -/
theorem inSubdividedCone_iff (v₁ : Fin d → ℚ) (i : Fin d) (v₂ : Fin d → ℚ) :
    InSubdividedCone v₁ i v₂ ↔ ∃ w : Fin d → ℚ, (∀ j, 0 ≤ w j) ∧ v₂ = coneDecompVec v₁ w i :=
  Iff.rfl

/-- Cross-multiplication criterion for `InSubdividedCone v₁ i v₂` when `0 < v₁ i` and `0 ≤ v₂ i`. -/
theorem inSubdividedCone_iff_cross_le {v₁ v₂ : Fin d → ℚ} {i : Fin d}
    (hv₁ : 0 < v₁ i) (hv₂ : 0 ≤ v₂ i) :
    InSubdividedCone v₁ i v₂ ↔ ∀ j, j ≠ i → v₂ i * v₁ j ≤ v₁ i * v₂ j := by
  constructor
  · rintro ⟨w, hw, rfl⟩ j hj
    rw [coneDecompVec_apply_self, coneDecompVec_apply_ne _ _ hj]
    have hnonneg : 0 ≤ v₁ i * w j := mul_nonneg hv₁.le (hw j)
    linarith
  · intro hcross
    let w : Fin d → ℚ := fun j ↦ if j = i then v₂ i / v₁ i else v₂ j - (v₂ i / v₁ i) * v₁ j
    refine ⟨w, fun j ↦ ?_, ?_⟩
    · by_cases hj : j = i
      · simp only [w, hj, ↓reduceIte]; exact div_nonneg hv₂ hv₁.le
      · simp only [w, hj, ↓reduceIte, sub_nonneg]
        rw [div_mul_eq_mul_div, div_le_iff₀ hv₁]; linarith [hcross j hj]
    · exact ((coneDecompVec_eq_iff hv₁.ne').mpr ⟨by simp [w], fun j hj ↦ by simp [w, hj]⟩).symm

/-- Predicate asserting that `v₂` lies in the open interior of the `i`-th star-subdivision cone
`σ_i` of `v₁`. -/
def InSubdividedConeInterior (v₁ : Fin d → ℚ) (i : Fin d) (v₂ : Fin d → ℚ) : Prop :=
  ∃ w : Fin d → ℚ, (∀ j, 0 < w j) ∧ v₂ = coneDecompVec v₁ w i

/-- Definitional unfolding of `InSubdividedConeInterior`. -/
theorem inSubdividedConeInterior_iff (v₁ : Fin d → ℚ) (i : Fin d) (v₂ : Fin d → ℚ) :
    InSubdividedConeInterior v₁ i v₂ ↔
      ∃ w : Fin d → ℚ, (∀ j, 0 < w j) ∧ v₂ = coneDecompVec v₁ w i := Iff.rfl

/-- Membership in the interior of `σ_i` implies membership in `σ_i`. -/
theorem InSubdividedConeInterior.inSubdividedCone {v₁ v₂ : Fin d → ℚ} {i : Fin d}
    (h : InSubdividedConeInterior v₁ i v₂) : InSubdividedCone v₁ i v₂ :=
  let ⟨w, hw, heq⟩ := h; ⟨w, fun j ↦ (hw j).le, heq⟩

/-- Strict cross-multiplication criterion for `InSubdividedConeInterior v₁ i v₂` when `0 < v₁ i`
and `0 < v₂ i`. -/
theorem inSubdividedConeInterior_iff_cross_lt {v₁ v₂ : Fin d → ℚ} {i : Fin d}
    (hv₁ : 0 < v₁ i) (hv₂ : 0 < v₂ i) :
    InSubdividedConeInterior v₁ i v₂ ↔ ∀ j, j ≠ i → v₂ i * v₁ j < v₁ i * v₂ j := by
  constructor
  · rintro ⟨w, hw, rfl⟩ j hj
    rw [coneDecompVec_apply_self, coneDecompVec_apply_ne _ _ hj]
    have hpos : 0 < v₁ i * w j := mul_pos hv₁ (hw j)
    linarith
  · intro hcross
    let w : Fin d → ℚ := fun j ↦ if j = i then v₂ i / v₁ i else v₂ j - (v₂ i / v₁ i) * v₁ j
    refine ⟨w, fun j ↦ ?_, ?_⟩
    · by_cases hj : j = i
      · simp only [w, hj, ↓reduceIte]; exact div_pos hv₂ hv₁
      · simp only [w, hj, ↓reduceIte, sub_pos]
        rw [div_mul_eq_mul_div, div_lt_iff₀ hv₁]; linarith [hcross j hj]
    · exact ((coneDecompVec_eq_iff hv₁.ne').mpr ⟨by simp [w], fun j hj ↦ by simp [w, hj]⟩).symm

/-- If `InSubdividedCone v₁ i v₂`, then `ratToReal v₂` lies in `subdividedCone v₁ i`. -/
theorem ratToReal_mem_subdividedCone_of_inSubdividedCone {v₁ v₂ : Fin d → ℚ} {i : Fin d}
    (h : InSubdividedCone v₁ i v₂) : ratToReal v₂ ∈ subdividedCone v₁ i := by
  obtain ⟨w, hw, rfl⟩ := h
  rw [coneDecompVec_eq_sum, ratToReal_sum]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  have hmem : ratToReal (w j • subdividedConeGen v₁ i j) =
      (⟨(w j : ℝ), by exact_mod_cast hw j⟩ : Nonneg ℝ) • ratToReal (subdividedConeGen v₁ i j) := by
    ext k; simp
  rw [hmem]
  exact Submodule.smul_mem _ _ (subdividedConeGen_mem_subdividedCone v₁ i j)

/-- If `InSubdividedConeInterior v₁ i v₂`, then `ratToReal v₂` lies in `subdividedCone v₁ i`. -/
theorem ratToReal_mem_subdividedCone_of_inSubdividedConeInterior {v₁ v₂ : Fin d → ℚ} {i : Fin d}
    (h : InSubdividedConeInterior v₁ i v₂) : ratToReal v₂ ∈ subdividedCone v₁ i :=
  ratToReal_mem_subdividedCone_of_inSubdividedCone h.inSubdividedCone

/-- The `ℝ`-linear equivalence on `ℝ^d` mapping `Pi.single j 1` to
`ratToReal (subdividedConeGen v₁ i j)` whenever `v₁ i ≠ 0`. -/
noncomputable def subdividedConeLinearEquiv (v₁ : Fin d → ℚ) (i : Fin d) (hi : v₁ i ≠ 0) :
    (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) where
  toFun x := x i • ratToReal v₁ + Function.update x i 0
  map_add' x y := by
    ext k; by_cases hk : k = i
    · subst hk; simp [add_mul]
    · simp [hk, add_mul]; ring
  map_smul' c x := by
    ext k; by_cases hk : k = i
    · subst hk; simp [mul_assoc]
    · simp [hk, mul_add, mul_assoc]
  invFun y j := if j = i then y i / (v₁ i : ℝ) else y j - (y i / (v₁ i : ℝ)) * (v₁ j : ℝ)
  left_inv x := by
    have hne : (v₁ i : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hi
    ext j; by_cases hj : j = i
    · subst hj; simp [mul_div_cancel_right₀ _ hne]
    · simp [hj, mul_div_cancel_right₀ _ hne]
  right_inv y := by
    have hne : (v₁ i : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hi
    ext j; by_cases hj : j = i
    · subst hj; simp [div_mul_cancel₀ _ hne]
    · simp [hj]

/-- `subdividedConeLinearEquiv` maps `Pi.single j 1` to `ratToReal (subdividedConeGen v₁ i j)`. -/
@[simp]
theorem subdividedConeLinearEquiv_single (v₁ : Fin d → ℚ) (i : Fin d) (hi : v₁ i ≠ 0) (j : Fin d) :
    subdividedConeLinearEquiv v₁ i hi (Pi.single j 1) = ratToReal (subdividedConeGen v₁ i j) := by
  ext k
  by_cases hji : j = i
  · subst hji; by_cases hkj : k = j <;> simp [subdividedConeLinearEquiv, hkj]
  · by_cases hki : k = i
    · subst hki; simp [subdividedConeLinearEquiv, hji, Ne.symm hji]
    · by_cases hkj : k = j <;> simp [subdividedConeLinearEquiv, hji, hki, hkj]

/-- `subdividedConeLinearEquiv` intertwines `ratToReal` with `coneDecompVec`. -/
@[simp]
theorem subdividedConeLinearEquiv_ratToReal (v₁ : Fin d → ℚ) (i : Fin d) (hi : v₁ i ≠ 0)
    (w : Fin d → ℚ) :
    subdividedConeLinearEquiv v₁ i hi (ratToReal w) = ratToReal (coneDecompVec v₁ w i) := by
  ext k; by_cases hki : k = i
  · subst hki; simp [subdividedConeLinearEquiv]
  · simp [subdividedConeLinearEquiv, hki]

/-- `subdividedConeLinearEquiv` maps `positiveOrthantCone d` onto `subdividedCone v₁ i`. -/
@[simp]
theorem map_positiveOrthantCone_subdividedConeLinearEquiv (v₁ : Fin d → ℚ) (i : Fin d)
    (hi : v₁ i ≠ 0) :
    (positiveOrthantCone d).map
        (subdividedConeLinearEquiv v₁ i hi : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) =
      subdividedCone v₁ i := by
  rw [positiveOrthantCone_def, subdividedCone_def, PointedCone.map, PointedCone.hull,
    PointedCone.hull, Submodule.map_span]
  congr 1; ext y
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  exact exists_congr fun j ↦ by
    change subdividedConeLinearEquiv v₁ i hi (Pi.single j 1) = y ↔ _
    rw [subdividedConeLinearEquiv_single]

/-- The `ℤ`-linear equivalence on `ℚ^d` given by `coneDecompVec v₁ · i` when `v₁ i ≠ 0`. -/
def coneDecompRatEquiv (v₁ : Fin d → ℚ) (i : Fin d) (hi : v₁ i ≠ 0) :
    (Fin d → ℚ) ≃ₗ[ℤ] (Fin d → ℚ) where
  toFun w := coneDecompVec v₁ w i
  map_add' w₁ w₂ := by
    ext k; by_cases hk : k = i
    · subst hk; simp [add_mul]
    · simp [hk, add_mul]; ring
  map_smul' z w := by
    ext k; by_cases hk : k = i
    · subst hk; simp [zsmul_eq_mul, mul_assoc]
    · simp [hk, zsmul_eq_mul, mul_assoc]
  invFun y j := if j = i then y i / v₁ i else y j - (y i / v₁ i) * v₁ j
  left_inv w := by
    ext j; by_cases hj : j = i
    · subst hj; simp [mul_div_cancel_right₀ _ hi]
    · simp [hj, mul_div_cancel_right₀ _ hi]
  right_inv y := by
    ext j; by_cases hj : j = i
    · subst hj; simp [div_mul_cancel₀ _ hi]
    · simp [hj]

/-- `coneDecompRatEquiv` sends `stdBasisRat j` to `subdividedConeGen v₁ i j`. -/
@[simp]
theorem coneDecompRatEquiv_stdBasisRat (v₁ : Fin d → ℚ) (i : Fin d) (hi : v₁ i ≠ 0) (j : Fin d) :
    coneDecompRatEquiv v₁ i hi (stdBasisRat j) = subdividedConeGen v₁ i j := by
  ext k
  by_cases hji : j = i
  · subst hji; by_cases hkj : k = j <;> simp [coneDecompRatEquiv, hkj]
  · by_cases hki : k = i
    · subst hki; simp [coneDecompRatEquiv, hji, Ne.symm hji]
    · by_cases hkj : k = j <;> simp [coneDecompRatEquiv, hji, hki, hkj, Ne.symm hji]

/-- Under the overlattice generation condition `span_ℤ(σ_i_gens ∪ {v₂}) = cyclicOverlattice v`
(where `v₂ = coneDecompVec v₁ w₂ i`), `coneDecompVec` induces an additive equivalence
`cyclicOverlattice w₂ ≃+ cyclicOverlattice v`. -/
def overlatticeEquivOfGen {v v₁ w₂ : Fin d → ℚ} {i : Fin d} (hi : v₁ i ≠ 0)
    (hgen : Submodule.span ℤ (Set.range (subdividedConeGen v₁ i) ∪ {coneDecompVec v₁ w₂ i}) =
      cyclicOverlattice v) :
    cyclicOverlattice w₂ ≃+ cyclicOverlattice v :=
  have hmap : (cyclicOverlattice w₂).map (coneDecompRatEquiv v₁ i hi).toLinearMap =
      cyclicOverlattice v := by
    rw [cyclicOverlattice_def, Submodule.map_span, ← hgen]
    congr 1; ext y
    simp only [Set.mem_image, Set.mem_union, Set.mem_range, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨x, ⟨j, rfl⟩ | rfl, rfl⟩
              · exact Or.inl ⟨j, (coneDecompRatEquiv_stdBasisRat v₁ i hi j).symm⟩
              · exact Or.inr rfl,
           by rintro (⟨j, rfl⟩ | rfl)
              · exact ⟨stdBasisRat j, Or.inl ⟨j, rfl⟩, coneDecompRatEquiv_stdBasisRat v₁ i hi j⟩
              · exact ⟨w₂, Or.inr rfl, rfl⟩⟩
  { toFun := fun x ↦ ⟨coneDecompVec v₁ x.1 i, hmap ▸ ⟨x.1, x.2, rfl⟩⟩
    invFun := fun y ↦ ⟨(coneDecompRatEquiv v₁ i hi).symm y.1, by
      have hy : y.1 ∈ (cyclicOverlattice w₂).map (coneDecompRatEquiv v₁ i hi).toLinearMap :=
        hmap.symm ▸ y.2
      obtain ⟨x, hx, hxy⟩ := hy
      have hxeq : (coneDecompRatEquiv v₁ i hi).symm y.1 = x := by
        rw [← hxy]; exact (coneDecompRatEquiv v₁ i hi).symm_apply_apply x
      exact hxeq ▸ hx⟩
    left_inv := fun x ↦ Subtype.ext ((coneDecompRatEquiv v₁ i hi).left_inv x.1)
    right_inv := fun y ↦ Subtype.ext ((coneDecompRatEquiv v₁ i hi).right_inv y.1)
    map_add' := fun x y ↦ Subtype.ext ((coneDecompRatEquiv v₁ i hi).map_add x.1 y.1) }

/-- Underlying vector of `overlatticeEquivOfGen`. -/
@[simp]
theorem coe_overlatticeEquivOfGen {v v₁ w₂ : Fin d → ℚ} {i : Fin d} (hi : v₁ i ≠ 0)
    (hgen : Submodule.span ℤ (Set.range (subdividedConeGen v₁ i) ∪ {coneDecompVec v₁ w₂ i}) =
      cyclicOverlattice v)
    (x : cyclicOverlattice w₂) :
    (overlatticeEquivOfGen hi hgen x : Fin d → ℚ) = coneDecompVec v₁ x.1 i := by rfl

/-- Compatibility of `overlatticeEquivOfGen` with `subdividedConeLinearEquiv`. -/
theorem subdividedConeLinearEquiv_cyclicOverlatticeIncl {v v₁ w₂ : Fin d → ℚ} {i : Fin d}
    (hi : v₁ i ≠ 0)
    (hgen : Submodule.span ℤ (Set.range (subdividedConeGen v₁ i) ∪ {coneDecompVec v₁ w₂ i}) =
      cyclicOverlattice v)
    (x : cyclicOverlattice w₂) :
    subdividedConeLinearEquiv v₁ i hi (cyclicOverlatticeIncl w₂ x) =
      cyclicOverlatticeIncl v (overlatticeEquivOfGen hi hgen x) := by
  simp [cyclicOverlatticeIncl_apply, subdividedConeLinearEquiv_ratToReal]

/-- **Cyclic quotient chart isomorphism**: under the overlattice generation condition, the `i`-th
weighted blow-up chart `U_i` is isomorphic as a scheme to the cyclic quotient `ℂ^d / w₂`. -/
noncomputable def weightedBlowupChartIsoCyclicQuotient {v v₁ w₂ : Fin d → ℚ} {i : Fin d}
    (hi : v₁ i ≠ 0)
    (hgen : Submodule.span ℤ (Set.range (subdividedConeGen v₁ i) ∪ {coneDecompVec v₁ w₂ i}) =
      cyclicOverlattice v) :
    cyclicQuotientScheme w₂ ≅ weightedBlowupChart v v₁ i := by
  let e := subdividedConeLinearEquiv v₁ i hi
  let f := overlatticeEquivOfGen hi hgen
  have hcomp : ∀ n, e.toLinearMap (cyclicOverlatticeIncl w₂ n) =
      cyclicOverlatticeIncl v (f.toAddMonoidHom n) :=
    subdividedConeLinearEquiv_cyclicOverlatticeIncl hi hgen
  have hcomp_symm : ∀ n, e.symm.toLinearMap (cyclicOverlatticeIncl v n) =
      cyclicOverlatticeIncl w₂ (f.symm.toAddMonoidHom n) := fun n ↦
    e.injective (by simpa using (hcomp (f.symm n)).symm)
  have hmap : (positiveOrthantCone d).map e.toLinearMap = subdividedCone v₁ i :=
    map_positiveOrthantCone_subdividedConeLinearEquiv v₁ i hi
  have hfwd : Set.MapsTo e.toLinearMap (positiveOrthantCone d) (subdividedCone v₁ i) :=
    fun x hx ↦ hmap ▸ Submodule.mem_map_of_mem hx
  have hbwd : Set.MapsTo e.symm.toLinearMap (subdividedCone v₁ i) (positiveOrthantCone d) := by
    intro y hy
    rw [← hmap, SetLike.mem_coe, PointedCone.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    simpa [e] using hx
  refine
    { hom := affineToricSchemeMap (isIntegralLattice_cyclicOverlattice w₂)
        (isIntegralLattice_cyclicOverlattice v) f.toAddMonoidHom e.toLinearMap hcomp hfwd
      inv := affineToricSchemeMap (isIntegralLattice_cyclicOverlattice v)
        (isIntegralLattice_cyclicOverlattice w₂) f.symm.toAddMonoidHom e.symm.toLinearMap
        hcomp_symm hbwd
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · dsimp only [cyclicQuotientScheme, weightedBlowupChart]
    rw [affineToricSchemeMap_comp]
    have he : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by ext x; simp
    simp [he]
  · dsimp only [cyclicQuotientScheme, weightedBlowupChart]
    rw [affineToricSchemeMap_comp]
    have he : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by ext x; simp
    simp [he]

/-- The `k`-th generator of the two-step iterated star-subdivision cone obtained by replacing the
`j`-th generator of `subdividedConeGen v₁ i` with `v₂`. -/
def twoStepConeGen (v₁ v₂ : Fin d → ℚ) (i j k : Fin d) : Fin d → ℚ :=
  if k = j then v₂ else subdividedConeGen v₁ i k

/-- Definitional unfolding of `twoStepConeGen`. -/
theorem twoStepConeGen_def (v₁ v₂ : Fin d → ℚ) (i j k : Fin d) :
    twoStepConeGen v₁ v₂ i j k = if k = j then v₂ else subdividedConeGen v₁ i k := by rfl

/-- At `k = j`, `twoStepConeGen v₁ v₂ i j j = v₂`. -/
@[simp, grind =]
theorem twoStepConeGen_self_index (v₁ v₂ : Fin d → ℚ) (i j : Fin d) :
    twoStepConeGen v₁ v₂ i j j = v₂ := by simp [twoStepConeGen]

/-- At `k ≠ j`, `twoStepConeGen v₁ v₂ i j k = subdividedConeGen v₁ i k`. -/
@[simp, grind =]
theorem twoStepConeGen_ne_index (v₁ v₂ : Fin d → ℚ) {i j k : Fin d} (h : k ≠ j) :
    twoStepConeGen v₁ v₂ i j k = subdividedConeGen v₁ i k := by simp [twoStepConeGen, h]

/-- On the diagonal `j = i`, replacing `v₁` with `v₂` recovers `subdividedConeGen v₂ i`. -/
@[simp, grind =]
theorem twoStepConeGen_diag (v₁ v₂ : Fin d → ℚ) (i k : Fin d) :
    twoStepConeGen v₁ v₂ i i k = subdividedConeGen v₂ i k := by
  by_cases hki : k = i <;> simp [twoStepConeGen, subdividedConeGen, hki]

/-- The `(i, j)`-th two-step star-subdivision cone generated by `twoStepConeGen v₁ v₂ i j`. -/
def twoStepCone (v₁ v₂ : Fin d → ℚ) (i j : Fin d) : PointedCone ℝ (Fin d → ℝ) :=
  PointedCone.hull ℝ (Set.range (fun k ↦ ratToReal (twoStepConeGen v₁ v₂ i j k)))

/-- Definitional unfolding of `twoStepCone`. -/
theorem twoStepCone_def (v₁ v₂ : Fin d → ℚ) (i j : Fin d) :
    twoStepCone v₁ v₂ i j =
      PointedCone.hull ℝ (Set.range (fun k ↦ ratToReal (twoStepConeGen v₁ v₂ i j k))) := by rfl

/-- On the diagonal `j = i`, the two-step cone coincides with `subdividedCone v₂ i`. -/
@[simp]
theorem twoStepCone_self_eq (v₁ v₂ : Fin d → ℚ) (i : Fin d) :
    twoStepCone v₁ v₂ i i = subdividedCone v₂ i := by
  simp [twoStepCone_def, subdividedCone_def]

/-- **Two-step iterated chart isomorphism**: the diagonal two-step chart `V_i` is canonically
isomorphic as a scheme to the reversed-order weighted blow-up chart `U'_i`. -/
noncomputable def twoStepChartIsoReversedChart (v v₁ v₂ : Fin d → ℚ) (i : Fin d) :
    affineToricScheme (isIntegralLattice_cyclicOverlattice v) (twoStepCone v₁ v₂ i i) ≅
      weightedBlowupChart v v₂ i := by
  have hfwd : Set.MapsTo (LinearMap.id : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
      (twoStepCone v₁ v₂ i i) (subdividedCone v₂ i) :=
    fun _ hx ↦ by simpa [twoStepCone_self_eq] using hx
  have hbwd : Set.MapsTo (LinearMap.id : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
      (subdividedCone v₂ i) (twoStepCone v₁ v₂ i i) :=
    fun _ hx ↦ by simpa [twoStepCone_self_eq] using hx
  refine
    { hom := affineToricSchemeMap (isIntegralLattice_cyclicOverlattice v)
        (isIntegralLattice_cyclicOverlattice v) (AddMonoidHom.id _) LinearMap.id (fun _ ↦ rfl) hfwd
      inv := affineToricSchemeMap (isIntegralLattice_cyclicOverlattice v)
        (isIntegralLattice_cyclicOverlattice v) (AddMonoidHom.id _) LinearMap.id (fun _ ↦ rfl) hbwd
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · dsimp only [weightedBlowupChart]
    rw [affineToricSchemeMap_comp]
    simp
  · dsimp only [weightedBlowupChart]
    rw [affineToricSchemeMap_comp]
    simp

/-- Two weight vectors `v₁, v₂` are interchangeable if each lies in the interior of some
star-subdivision cone of the other. -/
def AreInterchangeable (v₁ v₂ : Fin d → ℚ) : Prop :=
  (∃ i, InSubdividedConeInterior v₁ i v₂) ∧ (∃ j, InSubdividedConeInterior v₂ j v₁)

/-- Definitional unfolding of `AreInterchangeable`. -/
theorem areInterchangeable_iff (v₁ v₂ : Fin d → ℚ) :
    AreInterchangeable v₁ v₂ ↔
      (∃ i, InSubdividedConeInterior v₁ i v₂) ∧ (∃ j, InSubdividedConeInterior v₂ j v₁) := Iff.rfl

/-- Two weight vectors `v₁, v₂` are weakly interchangeable if each lies in some closed
star-subdivision cone of the other. -/
def AreWeaklyInterchangeable (v₁ v₂ : Fin d → ℚ) : Prop :=
  (∃ i, InSubdividedCone v₁ i v₂) ∧ (∃ j, InSubdividedCone v₂ j v₁)

/-- Definitional unfolding of `AreWeaklyInterchangeable`. -/
theorem areWeaklyInterchangeable_iff (v₁ v₂ : Fin d → ℚ) :
    AreWeaklyInterchangeable v₁ v₂ ↔
      (∃ i, InSubdividedCone v₁ i v₂) ∧ (∃ j, InSubdividedCone v₂ j v₁) := Iff.rfl

/-- `AreInterchangeable` is symmetric. -/
theorem AreInterchangeable.symm {v₁ v₂ : Fin d → ℚ} (h : AreInterchangeable v₁ v₂) :
    AreInterchangeable v₂ v₁ := ⟨h.2, h.1⟩

/-- `AreWeaklyInterchangeable` is symmetric. -/
theorem AreWeaklyInterchangeable.symm {v₁ v₂ : Fin d → ℚ} (h : AreWeaklyInterchangeable v₁ v₂) :
    AreWeaklyInterchangeable v₂ v₁ := ⟨h.2, h.1⟩

/-- Strict interchangeability implies weak interchangeability. -/
theorem AreInterchangeable.weak {v₁ v₂ : Fin d → ℚ} (h : AreInterchangeable v₁ v₂) :
    AreWeaklyInterchangeable v₁ v₂ :=
  ⟨let ⟨i, hi⟩ := h.1; ⟨i, hi.inSubdividedCone⟩, let ⟨j, hj⟩ := h.2; ⟨j, hj.inSubdividedCone⟩⟩

private lemma exists_inSubdividedCone_of_pos (hd : 0 < d) {v₁ v₂ : Fin d → ℚ}
    (hv₁ : ∀ j, 0 < v₁ j) (hv₂ : ∀ j, 0 < v₂ j) : ∃ i, InSubdividedCone v₁ i v₂ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin d))
    (fun k ↦ v₂ k / v₁ k) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  refine ⟨i, (inSubdividedCone_iff_cross_le (hv₁ i) (hv₂ i).le).mpr fun j _ ↦ ?_⟩
  have hle := hi j (Finset.mem_univ j)
  rw [div_le_div_iff₀ (hv₁ i) (hv₁ j)] at hle; linarith

/-- Any two strictly positive weight vectors in positive dimension are weakly interchangeable. -/
theorem areWeaklyInterchangeable_of_pos (hd : 0 < d) {v₁ v₂ : Fin d → ℚ}
    (hv₁ : ∀ j, 0 < v₁ j) (hv₂ : ∀ j, 0 < v₂ j) : AreWeaklyInterchangeable v₁ v₂ :=
  ⟨exists_inSubdividedCone_of_pos hd hv₁ hv₂, exists_inSubdividedCone_of_pos hd hv₂ hv₁⟩

private lemma exists_inSubdividedConeInterior_of_cross_ne (hd : 0 < d) {v₁ v₂ : Fin d → ℚ}
    (hv₁ : ∀ j, 0 < v₁ j) (hv₂ : ∀ j, 0 < v₂ j)
    (hne : ∀ k l, k ≠ l → v₂ k * v₁ l ≠ v₁ k * v₂ l) :
    ∃ i, InSubdividedConeInterior v₁ i v₂ := by
  obtain ⟨i, hi⟩ := exists_inSubdividedCone_of_pos hd hv₁ hv₂
  exact ⟨i, (inSubdividedConeInterior_iff_cross_lt (hv₁ i) (hv₂ i)).mpr fun j hj ↦
    lt_of_le_of_ne ((inSubdividedCone_iff_cross_le (hv₁ i) (hv₂ i).le).mp hi j hj)
      (hne i j hj.symm)⟩

/-- Strictly positive weight vectors with pairwise distinct coordinate ratios are
interchangeable. -/
theorem areInterchangeable_of_cross_ne (hd : 0 < d) {v₁ v₂ : Fin d → ℚ}
    (hv₁ : ∀ j, 0 < v₁ j) (hv₂ : ∀ j, 0 < v₂ j)
    (hne : ∀ k l, k ≠ l → v₂ k * v₁ l ≠ v₁ k * v₂ l) : AreInterchangeable v₁ v₂ :=
  ⟨exists_inSubdividedConeInterior_of_cross_ne hd hv₁ hv₂ hne,
   exists_inSubdividedConeInterior_of_cross_ne hd hv₂ hv₁ fun k l hkl heq ↦
     hne k l hkl (by linarith)⟩

end WeightedBlowupCones

end PaperLib.AlgebraicGeometry.Toric

/-! ### Polynomial Weight Valuations, Semi-Invariants, and Re-embedding -/

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

section Weights

variable {d : ℕ}

/-- The weighted degree `∑ i, m i * v i` of a monomial exponent `m : Fin d →₀ ℕ` with respect to
a rational weight vector `v : Fin d → ℚ`. -/
def monomialWeight (v : Fin d → ℚ) (m : Fin d →₀ ℕ) : ℚ :=
  m.sum fun i k ↦ (k : ℚ) * v i

/-- Definitional unfolding of `monomialWeight`. -/
theorem monomialWeight_def (v : Fin d → ℚ) (m : Fin d →₀ ℕ) :
    monomialWeight v m = m.sum fun i k ↦ (k : ℚ) * v i := by rfl

/-- `monomialWeight` as a finite sum over `Fin d`. -/
theorem monomialWeight_eq_sum (v : Fin d → ℚ) (m : Fin d →₀ ℕ) :
    monomialWeight v m = ∑ i : Fin d, (m i : ℚ) * v i := by
  rw [monomialWeight_def, Finsupp.sum_fintype]; intro i; simp

/-- The zero exponent has weight `0`. -/
@[simp]
theorem monomialWeight_zero (v : Fin d → ℚ) : monomialWeight v 0 = 0 := by simp [monomialWeight]

/-- The weight of a single-variable exponent `Finsupp.single i k` is `k * v i`. -/
@[simp]
theorem monomialWeight_single (v : Fin d → ℚ) (i : Fin d) (k : ℕ) :
    monomialWeight v (Finsupp.single i k) = (k : ℚ) * v i := by
  rw [monomialWeight_def, Finsupp.sum_single_index]; simp

/-- `monomialWeight` is additive in the exponent. -/
@[simp]
theorem monomialWeight_add (v : Fin d → ℚ) (m₁ m₂ : Fin d →₀ ℕ) :
    monomialWeight v (m₁ + m₂) = monomialWeight v m₁ + monomialWeight v m₂ := by
  simp [monomialWeight_eq_sum, add_mul, Finset.sum_add_distrib]

/-- The minimum monomial weight `v(φ) = min_{m ∈ supp(φ)} ⟨m, v⟩` of a nonzero multivariate
polynomial `φ`. -/
noncomputable def weightVal (v : Fin d → ℚ) {R : Type*} [CommSemiring R]
    (φ : MvPolynomial (Fin d) R) (hφ : φ ≠ 0) : ℚ :=
  φ.support.inf' (MvPolynomial.support_nonempty.mpr hφ) (monomialWeight v)

/-- Definitional unfolding of `weightVal`. -/
theorem weightVal_def (v : Fin d → ℚ) {R : Type*} [CommSemiring R]
    (φ : MvPolynomial (Fin d) R) (hφ : φ ≠ 0) :
    weightVal v φ hφ =
      φ.support.inf' (MvPolynomial.support_nonempty.mpr hφ) (monomialWeight v) := (rfl)

/-- Every monomial in `φ.support` has weight at least `weightVal v φ hφ`. -/
theorem weightVal_le_of_mem_support (v : Fin d → ℚ) {R : Type*} [CommSemiring R]
    {φ : MvPolynomial (Fin d) R} (hφ : φ ≠ 0) {m : Fin d →₀ ℕ} (hm : m ∈ φ.support) :
    weightVal v φ hφ ≤ monomialWeight v m := Finset.inf'_le (monomialWeight v) hm

/-- Lower-bound characterization of `weightVal`. -/
theorem le_weightVal_iff (v : Fin d → ℚ) {R : Type*} [CommSemiring R]
    {φ : MvPolynomial (Fin d) R} (hφ : φ ≠ 0) {q : ℚ} :
    q ≤ weightVal v φ hφ ↔ ∀ m ∈ φ.support, q ≤ monomialWeight v m := Finset.le_inf'_iff _ _

/-- The minimum weight `weightVal v φ hφ` is attained by some monomial in `φ.support`. -/
theorem exists_mem_support_weightVal_eq (v : Fin d → ℚ) {R : Type*} [CommSemiring R]
    {φ : MvPolynomial (Fin d) R} (hφ : φ ≠ 0) :
    ∃ m ∈ φ.support, monomialWeight v m = weightVal v φ hφ :=
  let ⟨m, hm, heq⟩ := Finset.exists_mem_eq_inf' (MvPolynomial.support_nonempty.mpr hφ)
    (monomialWeight v)
  ⟨m, hm, heq.symm⟩

/-- The weight valuation of a nonzero monomial `monomial m r` is `monomialWeight v m`. -/
@[simp]
theorem weightVal_monomial (v : Fin d → ℚ) {R : Type*} [CommSemiring R] (m : Fin d →₀ ℕ) {r : R}
    (h : monomial m r ≠ 0) : weightVal v (monomial m r) h = monomialWeight v m := by
  classical
  have hr : r ≠ 0 := fun hr0 ↦ h (by simp [hr0])
  have hsupp : (monomial m r).support = {m} := by
    rw [MvPolynomial.support_monomial, ite_eq_right hr]
  apply le_antisymm
  · exact weightVal_le_of_mem_support v h (hsupp ▸ Finset.mem_singleton_self m)
  · rw [le_weightVal_iff]; intro m' hm'
    have hm'eq : m' = m := Finset.mem_singleton.mp (hsupp ▸ hm')
    rw [hm'eq]

/-- The weight valuation of a nonzero variable `X i` is `v i`. -/
@[simp]
theorem weightVal_X (v : Fin d → ℚ) {R : Type*} [CommSemiring R] (i : Fin d)
    (h : (X i : MvPolynomial (Fin d) R) ≠ 0) :
    weightVal v (X i : MvPolynomial (Fin d) R) h = v i := by
  have h1 : (monomial (Finsupp.single i 1) (1 : R)) ≠ 0 := h
  rw [show weightVal v (X i : MvPolynomial (Fin d) R) h =
      weightVal v (monomial (Finsupp.single i 1) (1 : R)) h1 from rfl,
    weightVal_monomial, monomialWeight_single]
  simp

/-- Ultrametric inequality for `weightVal` on a nonzero sum. -/
theorem weightVal_add_ge (v : Fin d → ℚ) {R : Type*} [CommSemiring R]
    {φ ψ : MvPolynomial (Fin d) R} (hφ : φ ≠ 0) (hψ : ψ ≠ 0) (hadd : φ + ψ ≠ 0) :
    min (weightVal v φ hφ) (weightVal v ψ hψ) ≤ weightVal v (φ + ψ) hadd := by
  rw [le_weightVal_iff]
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hmφ | hmψ
  · exact le_trans (min_le_left _ _) (weightVal_le_of_mem_support v hφ hmφ)
  · exact le_trans (min_le_right _ _) (weightVal_le_of_mem_support v hψ hmψ)

/-- Additivity of `weightVal` on products over a commutative domain. -/
theorem weightVal_mul (v : Fin d → ℚ) {R : Type*} [CommSemiring R] [IsDomain R]
    {φ ψ : MvPolynomial (Fin d) R} (hφ : φ ≠ 0) (hψ : ψ ≠ 0) :
    weightVal v (φ * ψ) (mul_ne_zero hφ hψ) = weightVal v φ hφ + weightVal v ψ hψ := by
  classical
  apply le_antisymm
  · let S₁ := φ.support.filter fun m ↦ monomialWeight v m = weightVal v φ hφ
    let S₂ := ψ.support.filter fun m ↦ monomialWeight v m = weightVal v ψ hψ
    have hS₁ : S₁.Nonempty :=
      let ⟨m, hm, hwm⟩ := exists_mem_support_weightVal_eq v hφ; ⟨m, Finset.mem_filter.mpr ⟨hm, hwm⟩⟩
    have hS₂ : S₂.Nonempty :=
      let ⟨m, hm, hwm⟩ := exists_mem_support_weightVal_eq v hψ; ⟨m, Finset.mem_filter.mpr ⟨hm, hwm⟩⟩
    let toLexFun : (Fin d →₀ ℕ) → Lex (Fin d → ℕ) := fun m ↦ toLex (m : Fin d → ℕ)
    obtain ⟨m₁, hm₁S, hm₁min⟩ := Finset.exists_min_image S₁ toLexFun hS₁
    obtain ⟨m₂, hm₂S, hm₂min⟩ := Finset.exists_min_image S₂ toLexFun hS₂
    obtain ⟨hm₁, hwm₁⟩ := Finset.mem_filter.mp hm₁S
    obtain ⟨hm₂, hwm₂⟩ := Finset.mem_filter.mp hm₂S
    have hmem_prod : m₁ + m₂ ∈ (φ * ψ).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul, Finset.sum_eq_single (m₁, m₂)]
      · exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm₁)
          (MvPolynomial.mem_support_iff.mp hm₂)
      · rintro ⟨a, b⟩ hab hne
        by_cases ha : φ.coeff a = 0
        · simp [ha]
        by_cases hb : ψ.coeff b = 0
        · simp [hb]
        exfalso
        have hasupp : a ∈ φ.support := MvPolynomial.mem_support_iff.mpr ha
        have hbsupp : b ∈ ψ.support := MvPolynomial.mem_support_iff.mpr hb
        have hsum : a + b = m₁ + m₂ := Finset.mem_antidiagonal.mp hab
        have hwa := weightVal_le_of_mem_support v hφ hasupp
        have hwb := weightVal_le_of_mem_support v hψ hbsupp
        have hwsum : monomialWeight v a + monomialWeight v b =
            weightVal v φ hφ + weightVal v ψ hψ := by
          rw [← monomialWeight_add, hsum, monomialWeight_add, hwm₁, hwm₂]
        have hlea : toLexFun m₁ ≤ toLexFun a :=
          hm₁min a (Finset.mem_filter.mpr ⟨hasupp, by linarith⟩)
        have hleb : toLexFun m₂ ≤ toLexFun b :=
          hm₂min b (Finset.mem_filter.mpr ⟨hbsupp, by linarith⟩)
        have hadd_lex : toLexFun a + toLexFun b = toLexFun m₁ + toLexFun m₂ := by
          change toLex ((a : Fin d → ℕ) + (b : Fin d → ℕ)) =
            toLex ((m₁ : Fin d → ℕ) + (m₂ : Fin d → ℕ))
          exact congrArg toLex (funext fun i ↦ by
            simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) i)
        have ha_eq : a = m₁ := by
          by_contra hane
          have hlta : toLexFun m₁ < toLexFun a :=
            lt_of_le_of_ne hlea fun heq ↦
              hane (Finsupp.ext fun i ↦ congrFun (toLex.injective heq.symm) i)
          exact (add_lt_add_of_lt_of_le hlta hleb).ne hadd_lex.symm
        exact hne (Prod.ext ha_eq (add_left_cancel (ha_eq ▸ hsum)))
      · intro hnot; exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim
    exact (weightVal_le_of_mem_support v (mul_ne_zero hφ hψ) hmem_prod).trans_eq
      (by rw [monomialWeight_add, hwm₁, hwm₂])
  · rw [le_weightVal_iff]; intro m hm
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul φ ψ hm)
    rw [monomialWeight_add]
    exact add_le_add (weightVal_le_of_mem_support v hφ hm₁) (weightVal_le_of_mem_support v hψ hm₂)

/-- A polynomial `φ` is semi-invariant with respect to a rational weight vector `v` if every two
monomials in its support have weights differing by an integer. -/
def IsSemiInvariant (v : Fin d → ℚ) {R : Type*} [CommSemiring R]
    (φ : MvPolynomial (Fin d) R) : Prop :=
  ∀ m ∈ φ.support, ∀ m' ∈ φ.support, ∃ z : ℤ, monomialWeight v m - monomialWeight v m' = z

/-- Definitional unfolding of `IsSemiInvariant`. -/
theorem isSemiInvariant_def (v : Fin d → ℚ) {R : Type*} [CommSemiring R]
    (φ : MvPolynomial (Fin d) R) :
    IsSemiInvariant v φ ↔
      ∀ m ∈ φ.support, ∀ m' ∈ φ.support, ∃ z : ℤ, monomialWeight v m - monomialWeight v m' = z :=
  Iff.rfl

/-- `φ` is semi-invariant iff all monomials in its support have the same weight modulo `ℤ`. -/
theorem isSemiInvariant_iff_exists_mod_int (v : Fin d → ℚ) {R : Type*} [CommSemiring R]
    (φ : MvPolynomial (Fin d) R) :
    IsSemiInvariant v φ ↔ ∃ c : ℚ, ∀ m ∈ φ.support, ∃ z : ℤ, monomialWeight v m - c = z := by
  constructor
  · intro h
    by_cases hφ : φ = 0
    · exact ⟨0, fun m hm ↦ by simp [hφ] at hm⟩
    · obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hφ
      exact ⟨monomialWeight v m₀, fun m hm ↦ h m hm m₀ hm₀⟩
  · rintro ⟨c, hc⟩ m hm m' hm'
    obtain ⟨z, hz⟩ := hc m hm
    obtain ⟨z', hz'⟩ := hc m' hm'
    exact ⟨z - z', by push_cast; linarith⟩

/-- Criterion to refute semi-invariance using two monomials in `φ.support` whose weights do not
differ by an integer. -/
theorem not_isSemiInvariant_of_mem_support {v : Fin d → ℚ} {R : Type*} [CommSemiring R]
    {φ : MvPolynomial (Fin d) R} {m m' : Fin d →₀ ℕ}
    (hm : m ∈ φ.support) (hm' : m' ∈ φ.support)
    (h : ∀ z : ℤ, monomialWeight v m - monomialWeight v m' ≠ z) :
    ¬ IsSemiInvariant v φ := fun hsi ↦ let ⟨z, hz⟩ := hsi m hm m' hm'; h z hz

/-- The zero polynomial is semi-invariant for every weight vector. -/
@[simp]
theorem isSemiInvariant_zero (v : Fin d → ℚ) {R : Type*} [CommSemiring R] :
    IsSemiInvariant v (0 : MvPolynomial (Fin d) R) := fun _ hm ↦ by simp at hm

/-- Every monomial is semi-invariant for every weight vector. -/
theorem isSemiInvariant_monomial (v : Fin d → ℚ) {R : Type*} [CommSemiring R]
    (m : Fin d →₀ ℕ) (r : R) : IsSemiInvariant v (monomial m r) := fun _ hm₁ _ hm₂ ↦
  ⟨0, by
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm₁),
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm₂)]
    simp⟩

/-- A sum of polynomials whose supports all lie in a common residue class of `monomialWeight v`
modulo `ℤ` is semi-invariant. -/
theorem isSemiInvariant_add_of_mod_int {v : Fin d → ℚ} {R : Type*} [CommSemiring R]
    {φ ψ : MvPolynomial (Fin d) R} (c : ℚ)
    (hφ : ∀ m ∈ φ.support, ∃ z : ℤ, monomialWeight v m - c = z)
    (hψ : ∀ m ∈ ψ.support, ∃ z : ℤ, monomialWeight v m - c = z) :
    IsSemiInvariant v (φ + ψ) :=
  (isSemiInvariant_iff_exists_mod_int v _).mpr ⟨c, fun m hm ↦
    (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (hφ m) (hψ m)⟩

/-- The product of two semi-invariant polynomials is semi-invariant. -/
theorem isSemiInvariant_mul {v : Fin d → ℚ} {R : Type*} [CommSemiring R]
    {φ ψ : MvPolynomial (Fin d) R}
    (hφ : IsSemiInvariant v φ) (hψ : IsSemiInvariant v ψ) :
    IsSemiInvariant v (φ * ψ) := by
  obtain ⟨c₁, hc₁⟩ := (isSemiInvariant_iff_exists_mod_int v φ).mp hφ
  obtain ⟨c₂, hc₂⟩ := (isSemiInvariant_iff_exists_mod_int v ψ).mp hψ
  refine (isSemiInvariant_iff_exists_mod_int v _).mpr ⟨c₁ + c₂, fun m hm ↦ ?_⟩
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul φ ψ hm)
  obtain ⟨z₁, hz₁⟩ := hc₁ m₁ hm₁
  obtain ⟨z₂, hz₂⟩ := hc₂ m₂ hm₂
  exact ⟨z₁ + z₂, by rw [monomialWeight_add]; push_cast; linarith⟩

end Weights

/-! ### Algebraic and Schematic Re-embedding -/

section Reembedding

universe u

variable {d : ℕ} {R : Type u} [CommRing R]

/-- **Algebraic re-embedding isomorphism**: introducing a new variable `y = X (Fin.last d)`
subject to `y - f₁ = 0` and rewriting `f₀ + f₁ * f₂ = 0` as `f₀ + y * f₂ = 0` produces an
isomorphic quotient `R`-algebra. -/
noncomputable def reembedQuotientAlgEquiv (S : Set (MvPolynomial (Fin d) R))
    (f₀ f₁ f₂ : MvPolynomial (Fin d) R) :
    (MvPolynomial (Fin (d + 1)) R ⧸
      Ideal.span ((rename Fin.castSucc '' S) ∪
        {rename Fin.castSucc f₀ + X (Fin.last d) * rename Fin.castSucc f₂,
          X (Fin.last d) - rename Fin.castSucc f₁})) ≃ₐ[R]
    (MvPolynomial (Fin d) R ⧸ Ideal.span (S ∪ {f₀ + f₁ * f₂})) := by
  let I : Ideal (MvPolynomial (Fin d) R) := Ideal.span (S ∪ {f₀ + f₁ * f₂})
  let I' : Ideal (MvPolynomial (Fin (d + 1)) R) :=
    Ideal.span ((rename Fin.castSucc '' S) ∪
      {rename Fin.castSucc f₀ + X (Fin.last d) * rename Fin.castSucc f₂,
        X (Fin.last d) - rename Fin.castSucc f₁})
  let elim : MvPolynomial (Fin (d + 1)) R →ₐ[R] MvPolynomial (Fin d) R :=
    aeval (Fin.snoc (fun j : Fin d ↦ (X j : MvPolynomial (Fin d) R)) f₁)
  have helim_rename : ∀ p : MvPolynomial (Fin d) R, elim (rename Fin.castSucc p) = p := fun p ↦
    AlgHom.congr_fun (by ext j; simp [elim] : elim.comp (rename Fin.castSucc) = AlgHom.id R _) p
  have hI'_le : I' ≤ RingHom.ker (((Ideal.Quotient.mkₐ R I).comp elim).toRingHom) := by
    rw [Ideal.span_le]
    rintro p (⟨g, hg, rfl⟩ | hp)
    · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        AlgHom.comp_apply, helim_rename, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Or.inl hg)
    · rcases Set.mem_insert_iff.mp hp with rfl | hp2
      · have hlast : elim (X (Fin.last d)) = f₁ := by simp [elim]
        change Ideal.Quotient.mk I (elim (rename Fin.castSucc f₀ +
            X (Fin.last d) * rename Fin.castSucc f₂)) = 0
        rw [map_add, map_mul, helim_rename, helim_rename, hlast, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (Set.mem_union_right S (Set.mem_singleton _))
      · rw [Set.mem_singleton_iff.mp hp2]
        simp [elim, helim_rename]
  have hI_le :
      I ≤ RingHom.ker (((Ideal.Quotient.mkₐ R I').comp (rename Fin.castSucc)).toRingHom) := by
    rw [Ideal.span_le]
    rintro p (hp | rfl)
    · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Or.inl ⟨p, hp, rfl⟩)
    · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      have h1 : rename Fin.castSucc f₀ + X (Fin.last d) * rename Fin.castSucc f₂ ∈ I' :=
        Ideal.subset_span (Or.inr (Set.mem_insert _ _))
      have h2 : X (Fin.last d) - rename Fin.castSucc f₁ ∈ I' :=
        Ideal.subset_span (Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have heq : rename Fin.castSucc (f₀ + f₁ * f₂) =
          (rename Fin.castSucc f₀ + X (Fin.last d) * rename Fin.castSucc f₂) -
            (X (Fin.last d) - rename Fin.castSucc f₁) * rename Fin.castSucc f₂ := by
        simp only [map_add, map_mul]; ring
      rw [heq]; exact I'.sub_mem h1 (I'.mul_mem_right _ h2)
  let fwd := Ideal.Quotient.liftₐ I' ((Ideal.Quotient.mkₐ R I).comp elim)
    fun _ ha ↦ RingHom.mem_ker.mp (hI'_le ha)
  let bwd := Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ R I').comp (rename Fin.castSucc))
    fun _ ha ↦ RingHom.mem_ker.mp (hI_le ha)
  have hfwd_mk : ∀ p, fwd (Ideal.Quotient.mk I' p) = Ideal.Quotient.mk I (elim p) := fun _ ↦ rfl
  have hbwd_mk : ∀ p, bwd (Ideal.Quotient.mk I p) = Ideal.Quotient.mk I' (rename Fin.castSucc p) :=
    fun _ ↦ rfl
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply Ideal.Quotient.algHom_ext; ext j
    change fwd (bwd (Ideal.Quotient.mk I (X j))) = Ideal.Quotient.mk I (X j)
    rw [hbwd_mk, hfwd_mk, helim_rename]
  · apply Ideal.Quotient.algHom_ext; ext k
    refine Fin.lastCases ?_ ?_ k
    · change bwd (fwd (Ideal.Quotient.mk I' (X (Fin.last d)))) =
        Ideal.Quotient.mk I' (X (Fin.last d))
      rw [hfwd_mk, hbwd_mk, show elim (X (Fin.last d)) = f₁ by simp [elim], Ideal.Quotient.eq]
      have hmem : X (Fin.last d) - rename Fin.castSucc f₁ ∈ I' :=
        Ideal.subset_span (Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      rw [show rename Fin.castSucc f₁ - X (Fin.last d) =
          -(X (Fin.last d) - rename Fin.castSucc f₁) by ring]
      exact I'.neg_mem hmem
    · intro j
      change bwd (fwd (Ideal.Quotient.mk I' (X (Fin.castSucc j)))) =
        Ideal.Quotient.mk I' (X (Fin.castSucc j))
      rw [hfwd_mk, hbwd_mk]
      simp [elim]

/-- `reembedQuotientAlgEquiv` sends the class of `rename Fin.castSucc p` to the class of `p`. -/
@[simp]
theorem reembedQuotientAlgEquiv_mk_rename (S : Set (MvPolynomial (Fin d) R))
    (f₀ f₁ f₂ p : MvPolynomial (Fin d) R) :
    reembedQuotientAlgEquiv S f₀ f₁ f₂
        (Ideal.Quotient.mk (Ideal.span ((rename Fin.castSucc '' S) ∪
          {rename Fin.castSucc f₀ + X (Fin.last d) * rename Fin.castSucc f₂,
            X (Fin.last d) - rename Fin.castSucc f₁})) (rename Fin.castSucc p)) =
      Ideal.Quotient.mk (Ideal.span (S ∪ {f₀ + f₁ * f₂})) p := by
  change Ideal.Quotient.mk _
      (aeval (Fin.snoc (fun j : Fin d ↦ (X j : MvPolynomial (Fin d) R)) f₁)
        (rename Fin.castSucc p)) = _
  have hid : (aeval (Fin.snoc (fun j : Fin d ↦ (X j : MvPolynomial (Fin d) R)) f₁)).comp
      (rename Fin.castSucc) = AlgHom.id R (MvPolynomial (Fin d) R) := by ext j; simp
  rw [show aeval (Fin.snoc (fun j : Fin d ↦ (X j : MvPolynomial (Fin d) R)) f₁)
      (rename Fin.castSucc p) = p from AlgHom.congr_fun hid p]

/-- `reembedQuotientAlgEquiv` sends the class of `X (Fin.last d)` to the class of `f₁`. -/
@[simp]
theorem reembedQuotientAlgEquiv_mk_X_last (S : Set (MvPolynomial (Fin d) R))
    (f₀ f₁ f₂ : MvPolynomial (Fin d) R) :
    reembedQuotientAlgEquiv S f₀ f₁ f₂
        (Ideal.Quotient.mk (Ideal.span ((rename Fin.castSucc '' S) ∪
          {rename Fin.castSucc f₀ + X (Fin.last d) * rename Fin.castSucc f₂,
            X (Fin.last d) - rename Fin.castSucc f₁})) (X (Fin.last d))) =
      Ideal.Quotient.mk (Ideal.span (S ∪ {f₀ + f₁ * f₂})) f₁ := by
  change Ideal.Quotient.mk _
      (aeval (Fin.snoc (fun j : Fin d ↦ (X j : MvPolynomial (Fin d) R)) f₁) (X (Fin.last d))) = _
  simp

/-- The inverse of `reembedQuotientAlgEquiv` sends the class of `p` to the class of
`rename Fin.castSucc p`. -/
@[simp]
theorem reembedQuotientAlgEquiv_symm_mk (S : Set (MvPolynomial (Fin d) R))
    (f₀ f₁ f₂ p : MvPolynomial (Fin d) R) :
    (reembedQuotientAlgEquiv S f₀ f₁ f₂).symm
        (Ideal.Quotient.mk (Ideal.span (S ∪ {f₀ + f₁ * f₂})) p) =
      Ideal.Quotient.mk (Ideal.span ((rename Fin.castSucc '' S) ∪
        {rename Fin.castSucc f₀ + X (Fin.last d) * rename Fin.castSucc f₂,
          X (Fin.last d) - rename Fin.castSucc f₁})) (rename Fin.castSucc p) := by rfl

/-- **Schematic re-embedding isomorphism**: `Spec` of the quotient ring before and after
introducing the auxiliary variable `X (Fin.last d) = f₁` are isomorphic schemes. -/
noncomputable def reembedSpecIso (S : Set (MvPolynomial (Fin d) R))
    (f₀ f₁ f₂ : MvPolynomial (Fin d) R) :
    Spec (.of (MvPolynomial (Fin d) R ⧸ Ideal.span (S ∪ {f₀ + f₁ * f₂}))) ≅
      Spec (.of (MvPolynomial (Fin (d + 1)) R ⧸
        Ideal.span ((rename Fin.castSucc '' S) ∪
          {rename Fin.castSucc f₀ + X (Fin.last d) * rename Fin.castSucc f₂,
            X (Fin.last d) - rename Fin.castSucc f₁}))) where
  hom := Spec.map (CommRingCat.ofHom (reembedQuotientAlgEquiv S f₀ f₁ f₂).toRingHom)
  inv := Spec.map (CommRingCat.ofHom (reembedQuotientAlgEquiv S f₀ f₁ f₂).symm.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h : (reembedQuotientAlgEquiv S f₀ f₁ f₂).toRingHom.comp
        (reembedQuotientAlgEquiv S f₀ f₁ f₂).symm.toRingHom = RingHom.id _ :=
      RingHom.ext fun x ↦ (reembedQuotientAlgEquiv S f₀ f₁ f₂).apply_symm_apply x
    rw [h]; exact Spec.map_id _
  inv_hom_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h : (reembedQuotientAlgEquiv S f₀ f₁ f₂).symm.toRingHom.comp
        (reembedQuotientAlgEquiv S f₀ f₁ f₂).toRingHom = RingHom.id _ :=
      RingHom.ext fun x ↦ (reembedQuotientAlgEquiv S f₀ f₁ f₂).symm_apply_apply x
    rw [h]; exact Spec.map_id _

/-- The forward morphism of `reembedSpecIso` is `Spec.map` of `reembedQuotientAlgEquiv`. -/
theorem reembedSpecIso_hom (S : Set (MvPolynomial (Fin d) R))
    (f₀ f₁ f₂ : MvPolynomial (Fin d) R) :
    (reembedSpecIso S f₀ f₁ f₂).hom =
      Spec.map (CommRingCat.ofHom (reembedQuotientAlgEquiv S f₀ f₁ f₂).toRingHom) := by rfl

/-- The inverse morphism of `reembedSpecIso` is `Spec.map` of `(reembedQuotientAlgEquiv).symm`. -/
theorem reembedSpecIso_inv (S : Set (MvPolynomial (Fin d) R))
    (f₀ f₁ f₂ : MvPolynomial (Fin d) R) :
    (reembedSpecIso S f₀ f₁ f₂).inv =
      Spec.map (CommRingCat.ofHom (reembedQuotientAlgEquiv S f₀ f₁ f₂).symm.toRingHom) := by rfl

/-- Extending a weight vector `v` by `Fin.snoc v q` preserves the monomial weight of any exponent
mapped along `Fin.castSucc`. -/
@[simp]
theorem monomialWeight_snoc_mapDomain_castSucc (v : Fin d → ℚ) (q : ℚ) (m : Fin d →₀ ℕ) :
    monomialWeight (Fin.snoc v q) (Finsupp.mapDomain Fin.castSucc m) = monomialWeight v m := by
  rw [monomialWeight_def, Finsupp.sum_mapDomain_index (fun _ ↦ by simp)
    (fun _ _ _ ↦ by simp [add_mul])]
  simp [monomialWeight_def]

/-- Under `Fin.snoc v (weightVal v f₁ hf₁)`, the auxiliary variable `X (Fin.last d)` has weight
valuation equal to `weightVal v f₁ hf₁`. -/
theorem weightVal_snoc_X_last (v : Fin d → ℚ) {S : Type*} [CommSemiring S]
    {f₁ : MvPolynomial (Fin d) S} (hf₁ : f₁ ≠ 0)
    (hX : (X (Fin.last d) : MvPolynomial (Fin (d + 1)) S) ≠ 0) :
    weightVal (Fin.snoc v (weightVal v f₁ hf₁))
        (X (Fin.last d) : MvPolynomial (Fin (d + 1)) S) hX =
      weightVal v f₁ hf₁ := by
  rw [weightVal_X, Fin.snoc_last]

/-- Extending a weight vector `v` by `Fin.snoc v q` preserves the weight valuation of any nonzero
polynomial renamed along `Fin.castSucc`. -/
theorem weightVal_snoc_rename_castSucc (v : Fin d → ℚ) (q : ℚ) {S : Type*} [CommSemiring S]
    {φ : MvPolynomial (Fin d) S} (hφ : φ ≠ 0) (hφ' : rename Fin.castSucc φ ≠ 0) :
    weightVal (Fin.snoc v q) (rename Fin.castSucc φ) hφ' = weightVal v φ hφ := by
  have hsupp : (rename Fin.castSucc φ).support = φ.support.image (Finsupp.mapDomain Fin.castSucc) :=
    MvPolynomial.support_rename_of_injective (Fin.castSucc_injective d)
  apply le_antisymm
  · obtain ⟨m, hm, hwm⟩ := exists_mem_support_weightVal_eq v hφ
    have hm' : Finsupp.mapDomain Fin.castSucc m ∈ (rename Fin.castSucc φ).support :=
      hsupp ▸ Finset.mem_image_of_mem _ hm
    exact (weightVal_le_of_mem_support _ hφ' hm').trans_eq
      (by rw [monomialWeight_snoc_mapDomain_castSucc, hwm])
  · rw [le_weightVal_iff]
    intro m' hm'
    rw [hsupp, Finset.mem_image] at hm'
    obtain ⟨m, hm, rfl⟩ := hm'
    rw [monomialWeight_snoc_mapDomain_castSucc]
    exact weightVal_le_of_mem_support v hφ hm

end Reembedding

end PaperLib.MvPolynomial

/-! ### Standard Weighted Blow-up Numerical Formulas and Concrete Witnesses -/

namespace PaperLib.AlgebraicGeometry.Toric

section NumericalFormulas

/-- Self-intersection cube `E³ = r² / (a b c)` of the exceptional divisor of a weighted blow-up
of a threefold cyclic quotient singularity `1/r(a, b, c)`. -/
def quotientExceptionalCube (r a b c : ℚ) : ℚ := r ^ 2 / (a * b * c)

/-- Definitional unfolding of `quotientExceptionalCube`. -/
theorem quotientExceptionalCube_def (r a b c : ℚ) :
    quotientExceptionalCube r a b c = r ^ 2 / (a * b * c) := by rfl

/-- Positivity of `quotientExceptionalCube` when `r ≠ 0` and `a, b, c > 0`. -/
theorem quotientExceptionalCube_pos {r a b c : ℚ} (hr : r ≠ 0)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 0 < quotientExceptionalCube r a b c :=
  div_pos (sq_pos_of_ne_zero hr) (mul_pos (mul_pos ha hb) hc)

/-- Self-intersection cube `E³ = r² d / (w₀ w₁ w₂ w₃)` of the exceptional divisor of a weighted
blow-up of a weighted hypersurface of degree `d` inside a cyclic quotient of index `r`. -/
def hypersurfaceExceptionalCube (r d : ℚ) (w : Fin 4 → ℚ) : ℚ :=
  r ^ 2 * d / (w 0 * w 1 * w 2 * w 3)

/-- Definitional unfolding of `hypersurfaceExceptionalCube`. -/
theorem hypersurfaceExceptionalCube_def (r d : ℚ) (w : Fin 4 → ℚ) :
    hypersurfaceExceptionalCube r d w = r ^ 2 * d / (w 0 * w 1 * w 2 * w 3) := by rfl

/-- Positivity of `hypersurfaceExceptionalCube` when `r ≠ 0`, `0 < d`, and `∀ i, 0 < w i`. -/
theorem hypersurfaceExceptionalCube_pos {r d : ℚ} {w : Fin 4 → ℚ}
    (hr : r ≠ 0) (hd : 0 < d) (hw : ∀ i, 0 < w i) : 0 < hypersurfaceExceptionalCube r d w :=
  div_pos (mul_pos (sq_pos_of_ne_zero hr) hd)
    (mul_pos (mul_pos (mul_pos (hw 0) (hw 1)) (hw 2)) (hw 3))

/-- Self-intersection cube `E³ = r² d₁ d₂ / (w₀ w₁ w₂ w₃ w₄)` of the exceptional divisor of a
weighted blow-up of a codimension-2 complete intersection of degrees `d₁, d₂`. -/
def codimTwoExceptionalCube (r d₁ d₂ : ℚ) (w : Fin 5 → ℚ) : ℚ :=
  r ^ 2 * d₁ * d₂ / (w 0 * w 1 * w 2 * w 3 * w 4)

/-- Definitional unfolding of `codimTwoExceptionalCube`. -/
theorem codimTwoExceptionalCube_def (r d₁ d₂ : ℚ) (w : Fin 5 → ℚ) :
    codimTwoExceptionalCube r d₁ d₂ w =
      r ^ 2 * d₁ * d₂ / (w 0 * w 1 * w 2 * w 3 * w 4) := by rfl

/-- Positivity of `codimTwoExceptionalCube` when `r ≠ 0`, `0 < d₁`, `0 < d₂`, and
`∀ i, 0 < w i`. -/
theorem codimTwoExceptionalCube_pos {r d₁ d₂ : ℚ} {w : Fin 5 → ℚ}
    (hr : r ≠ 0) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hw : ∀ i, 0 < w i) :
    0 < codimTwoExceptionalCube r d₁ d₂ w :=
  div_pos (mul_pos (mul_pos (sq_pos_of_ne_zero hr) hd₁) hd₂)
    (mul_pos (mul_pos (mul_pos (mul_pos (hw 0) (hw 1)) (hw 2)) (hw 3)) (hw 4))

/-- Discrepancy `a(E) = (∑ i, w i) - d - 1` for a weighted blow-up of a hypersurface of weight `d`
in 4 ambient coordinates. -/
def hypersurfaceDiscrepancy (w : Fin 4 → ℚ) (d : ℚ) : ℚ := (∑ i, w i) - d - 1

/-- Definitional unfolding of `hypersurfaceDiscrepancy`. -/
theorem hypersurfaceDiscrepancy_def (w : Fin 4 → ℚ) (d : ℚ) :
    hypersurfaceDiscrepancy w d = (∑ i, w i) - d - 1 := by rfl

/-- Expanded coordinate formula for `hypersurfaceDiscrepancy`. -/
theorem hypersurfaceDiscrepancy_eq (w : Fin 4 → ℚ) (d : ℚ) :
    hypersurfaceDiscrepancy w d = w 0 + w 1 + w 2 + w 3 - d - 1 := by
  simp [hypersurfaceDiscrepancy, Fin.sum_univ_four]

/-- Discrepancy `a(E) = (∑ i, w i) - d₁ - d₂ - 1` for a weighted blow-up of a codimension-2
complete intersection of weights `d₁, d₂` in 5 ambient coordinates. -/
def codimTwoDiscrepancy (w : Fin 5 → ℚ) (d₁ d₂ : ℚ) : ℚ := (∑ i, w i) - d₁ - d₂ - 1

/-- Definitional unfolding of `codimTwoDiscrepancy`. -/
theorem codimTwoDiscrepancy_def (w : Fin 5 → ℚ) (d₁ d₂ : ℚ) :
    codimTwoDiscrepancy w d₁ d₂ = (∑ i, w i) - d₁ - d₂ - 1 := by rfl

/-- Expanded coordinate formula for `codimTwoDiscrepancy`. -/
theorem codimTwoDiscrepancy_eq (w : Fin 5 → ℚ) (d₁ d₂ : ℚ) :
    codimTwoDiscrepancy w d₁ d₂ = w 0 + w 1 + w 2 + w 3 + w 4 - d₁ - d₂ - 1 := by
  simp [codimTwoDiscrepancy, Fin.sum_univ_five]

end NumericalFormulas

section Witnesses

/-- Concrete positive witness for `InSubdividedConeInterior`: `![1, 3, 5]` lies in the interior
of the `0`-th subdivided cone of `![1, 2, 3]`. -/
private theorem inSubdividedConeInterior_witness :
    InSubdividedConeInterior (![1, 2, 3] : Fin 3 → ℚ) 0 ![1, 3, 5] := by
  rw [inSubdividedConeInterior_iff_cross_lt (by norm_num) (by norm_num)]
  intro j hj; fin_cases j
  · exact (hj rfl).elim
  · norm_num
  · norm_num

/-- Concrete negative witness for `InSubdividedConeInterior`: `![1, 3, 5]` does not lie in the
interior of the `1`-st subdivided cone of `![1, 2, 3]`. -/
private theorem not_inSubdividedConeInterior_witness :
    ¬ InSubdividedConeInterior (![1, 2, 3] : Fin 3 → ℚ) 1 ![1, 3, 5] := by
  rw [inSubdividedConeInterior_iff_cross_lt (by norm_num) (by norm_num)]
  intro h; have h0 := h 0 (by decide); norm_num at h0

/-- Concrete positive witness for `AreInterchangeable`: `![1, 2, 3]` and `![3, 2, 1]` are
interchangeable. -/
private theorem areInterchangeable_witness :
    AreInterchangeable (![1, 2, 3] : Fin 3 → ℚ) ![3, 2, 1] := by
  refine areInterchangeable_of_cross_ne (by omega)
    (fun j ↦ by fin_cases j <;> norm_num) (fun j ↦ by fin_cases j <;> norm_num)
    (fun k l hkl ↦ by fin_cases k <;> fin_cases l <;> simp_all <;> norm_num)

/-- Concrete negative witness for `AreInterchangeable`: proportional vectors `![1, 1]` and
`![2, 2]` are not interchangeable. -/
private theorem not_areInterchangeable_witness :
    ¬ AreInterchangeable (![1, 1] : Fin 2 → ℚ) ![2, 2] := by
  rintro ⟨⟨i, hi⟩, -⟩
  have hlt := (inSubdividedConeInterior_iff_cross_lt (by fin_cases i <;> norm_num)
    (by fin_cases i <;> norm_num)).mp hi
  fin_cases i
  · have h1 := hlt 1 (by decide); norm_num at h1
  · have h0 := hlt 0 (by decide); norm_num at h0

/-- Concrete witness for `weightedBlowupChartIsoCyclicQuotient`: in dimension 2, the `0`-th
weighted blow-up chart for `v₁ = ![1, 2]` on `ℂ² / ![1/2, 3/2]` is isomorphic to
`ℂ² / ![1/2, 1/2]`. -/
private theorem nonempty_weightedBlowupChartIsoCyclicQuotient_witness :
    Nonempty (cyclicQuotientScheme (![1 / 2, 1 / 2] : Fin 2 → ℚ) ≅
      weightedBlowupChart (![1 / 2, 3 / 2] : Fin 2 → ℚ) (![1, 2] : Fin 2 → ℚ) 0) := by
  have hgen : Submodule.span ℤ
      (Set.range (subdividedConeGen (![1, 2] : Fin 2 → ℚ) 0) ∪
        {coneDecompVec (![1, 2] : Fin 2 → ℚ) (![1 / 2, 1 / 2] : Fin 2 → ℚ) 0}) =
      cyclicOverlattice (![1 / 2, 3 / 2] : Fin 2 → ℚ) := by
    have hv₂ : coneDecompVec (![1, 2] : Fin 2 → ℚ) (![1 / 2, 1 / 2] : Fin 2 → ℚ) 0 =
        ![1 / 2, 3 / 2] := by ext j; fin_cases j <;> norm_num [coneDecompVec]
    rw [hv₂, cyclicOverlattice_def]
    apply le_antisymm
    · rw [Submodule.span_le]; rintro x (⟨j, rfl⟩ | rfl)
      · fin_cases j
        · have h0 : subdividedConeGen (![1, 2] : Fin 2 → ℚ) 0 0 =
              stdBasisRat 0 + (2 : ℤ) • stdBasisRat 1 := by
            ext k; fin_cases k <;> simp [stdBasisRat]
          change subdividedConeGen (![1, 2] : Fin 2 → ℚ) 0 0 ∈ _
          rw [h0]
          exact Submodule.add_mem _ (stdBasisRat_mem_cyclicOverlattice _ 0)
            (Submodule.smul_mem _ 2 (stdBasisRat_mem_cyclicOverlattice _ 1))
        · exact stdBasisRat_mem_cyclicOverlattice _ 1
      · exact self_mem_cyclicOverlattice _
    · rw [Submodule.span_le]; rintro x (⟨j, rfl⟩ | rfl)
      · fin_cases j
        · have h0 : stdBasisRat (d := 2) 0 =
              subdividedConeGen (![1, 2] : Fin 2 → ℚ) 0 0 -
                (2 : ℤ) • subdividedConeGen (![1, 2] : Fin 2 → ℚ) 0 1 := by
            ext k; fin_cases k <;> simp [stdBasisRat]
          change stdBasisRat (d := 2) 0 ∈ _
          rw [h0]
          exact Submodule.sub_mem _ (Submodule.subset_span (Or.inl ⟨0, rfl⟩))
            (Submodule.smul_mem _ 2 (Submodule.subset_span (Or.inl ⟨1, rfl⟩)))
        · exact Submodule.subset_span (Or.inl ⟨1, rfl⟩)
      · exact Submodule.subset_span (Or.inr rfl)
  exact ⟨weightedBlowupChartIsoCyclicQuotient (by norm_num) hgen⟩

/-- Concrete witness for `PaperLib.MvPolynomial.reembedQuotientAlgEquiv` over `ℚ` in
2 variables. -/
private theorem nonempty_reembedQuotientAlgEquiv_witness :
    Nonempty ((MvPolynomial (Fin 3) ℚ ⧸
      Ideal.span ((MvPolynomial.rename Fin.castSucc '' (∅ : Set (MvPolynomial (Fin 2) ℚ))) ∪
        {MvPolynomial.rename Fin.castSucc (MvPolynomial.X 0) +
            MvPolynomial.X (Fin.last 2) * MvPolynomial.rename Fin.castSucc (MvPolynomial.X 1),
          MvPolynomial.X (Fin.last 2) -
            MvPolynomial.rename Fin.castSucc (MvPolynomial.X 0 + MvPolynomial.X 1)})) ≃ₐ[ℚ]
      (MvPolynomial (Fin 2) ℚ ⧸
        Ideal.span ((∅ : Set (MvPolynomial (Fin 2) ℚ)) ∪
          {MvPolynomial.X 0 + (MvPolynomial.X 0 + MvPolynomial.X 1) * MvPolynomial.X 1}))) :=
  ⟨PaperLib.MvPolynomial.reembedQuotientAlgEquiv ∅ (MvPolynomial.X 0)
    (MvPolynomial.X 0 + MvPolynomial.X 1) (MvPolynomial.X 1)⟩

/-- Concrete positive witness for `PaperLib.MvPolynomial.IsSemiInvariant`: `X 0 ^ 2 + X 1 ^ 2` is
semi-invariant under `![1/2, 1/2]`. -/
private theorem isSemiInvariant_witness :
    PaperLib.MvPolynomial.IsSemiInvariant (![1 / 2, 1 / 2] : Fin 2 → ℚ)
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 + MvPolynomial.X 1 ^ 2) := by
  refine PaperLib.MvPolynomial.isSemiInvariant_add_of_mod_int 1 ?_ ?_
  · intro m hm
    rw [MvPolynomial.X_pow_eq_monomial] at hm
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm),
      PaperLib.MvPolynomial.monomialWeight_single]
    exact ⟨0, by norm_num⟩
  · intro m hm
    rw [MvPolynomial.X_pow_eq_monomial] at hm
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm),
      PaperLib.MvPolynomial.monomialWeight_single]
    exact ⟨0, by norm_num⟩

/-- Concrete negative witness for `PaperLib.MvPolynomial.IsSemiInvariant`: `X 0 + X 1` is not
semi-invariant under `![1/2, 1/3]`. -/
private theorem not_isSemiInvariant_witness :
    ¬ PaperLib.MvPolynomial.IsSemiInvariant (![1 / 2, 1 / 3] : Fin 2 → ℚ)
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) + MvPolynomial.X 1) := by
  have hne01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := fun h ↦ by
    have h0 := congrFun (congrArg DFunLike.coe h) 0; simp at h0
  have hm0 : Finsupp.single (0 : Fin 2) 1 ∈
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) + MvPolynomial.X 1).support := by
    rw [MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_X, MvPolynomial.coeff_X]
    simp [hne01.symm]
  have hm1 : Finsupp.single (1 : Fin 2) 1 ∈
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) + MvPolynomial.X 1).support := by
    rw [MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_X, MvPolynomial.coeff_X]
    simp [hne01]
  refine PaperLib.MvPolynomial.not_isSemiInvariant_of_mem_support hm0 hm1 fun z hz ↦ ?_
  rw [PaperLib.MvPolynomial.monomialWeight_single,
    PaperLib.MvPolynomial.monomialWeight_single] at hz
  simp only [Nat.cast_one, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hz
  have hq : ((6 * z : ℤ) : ℚ) = 1 := by push_cast; linarith
  have h1 : (6 * z : ℤ) = 1 := by exact_mod_cast hq
  omega

end Witnesses

end PaperLib.AlgebraicGeometry.Toric
