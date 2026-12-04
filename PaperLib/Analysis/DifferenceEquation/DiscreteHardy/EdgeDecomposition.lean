module

public import PaperLib.Analysis.DifferenceEquation.DiscreteHardy.Basic

/-!
# Reciprocal Edge Decompositions, Finite Gluing, and Affine Minorants

Reciprocal-edge completion-of-squares identities, vertex-weight criteria, finite core gluing,
and affine minorant principles for discrete Hardy inequalities on `ℤ^d` (`Fin d → ℤ`), proved
under standard Lean axioms:

1. **Two-point identity**: `PaperLib.Lattice.norm_sub_sq_eq_reciprocal_decomp`, rewriting
   `‖z - w‖ ^ 2` for any `a > 0` as
   `(1 - a) * ‖z‖ ^ 2 + (1 - a⁻¹) * ‖w‖ ^ 2 + ‖√a z - (√a)⁻¹ w‖ ^ 2`.
2. **Vertex weights**: the full-lattice weight `PaperLib.Lattice.fullLatticeWeight` and punctured
   origin-excluding weight `PaperLib.Lattice.puncturedLatticeWeight`, with neighbor-sum
   representations.
3. **Full-lattice and punctured decompositions**: exact decompositions of
   `dirichletEnergy u - ∑ x, W(x) ‖u(x)‖^2` for reciprocal weights `a` on full `ℤ^d` and on
   `ℤ^d \ {0}` for origin-vanishing `u`, together with nonnegativity and strict positivity
   criteria against `κ * hardyMass u`.
4. **Finite gluing**: `PaperLib.Lattice.coreDiagonal`, `PaperLib.Lattice.coreOperator`, and
   `PaperLib.Lattice.gluedReciprocalField`, proving
   `PaperLib.Lattice.exists_glued_reciprocal_field` and
   `PaperLib.Lattice.exists_glued_reciprocal_field_strict` for modifying a reciprocal field on a
   finite core `S ⊆ ℤ^d \ {0}`.
5. **Affine minorant principle**: `PaperLib.Lattice.sum_ge_of_affine_minorant_general`,
   `PaperLib.Lattice.sum_ge_of_affine_minorant`, and
   `PaperLib.Lattice.sum_gt_of_affine_minorant_strict` for summing pointwise affine lower bounds
   on `[0, n]`.

## Main definitions

* `PaperLib.Lattice.fullLatticeWeight`, `PaperLib.Lattice.puncturedLatticeWeight`.
* `PaperLib.Lattice.coreDiagonal`, `PaperLib.Lattice.coreOperator`,
  `PaperLib.Lattice.gluedReciprocalField`.

## Main results

* `PaperLib.Lattice.norm_sub_sq_eq_reciprocal_decomp`.
* `PaperLib.Lattice.fullLatticeWeight_def`, `PaperLib.Lattice.fullLatticeWeight_eq_sum_sub`,
  `PaperLib.Lattice.fullLatticeWeight_eq_sum_neighbors`, `PaperLib.Lattice.fullLatticeWeight_zero`,
  `PaperLib.Lattice.fullLatticeWeight_one`.
* `PaperLib.Lattice.puncturedLatticeWeight_def`,
  `PaperLib.Lattice.puncturedLatticeWeight_eq_sum_neighbors`,
  `PaperLib.Lattice.puncturedLatticeWeight_eq_fullLatticeWeight_of_not_adj`,
  `PaperLib.Lattice.puncturedLatticeWeight_zero`.
* `PaperLib.Lattice.dirichletEnergy_sub_fullLatticeWeight`,
  `PaperLib.Lattice.dirichletEnergy_sub_mul_hardyMass_ge_sum_of_fullLatticeWeight`,
  `PaperLib.Lattice.mul_hardyMass_le_dirichletEnergy_of_fullLatticeWeight`,
  `PaperLib.Lattice.mul_hardyMass_lt_dirichletEnergy_of_fullLatticeWeight`.
* `PaperLib.Lattice.dirichletEnergy_sub_puncturedLatticeWeight`,
  `PaperLib.Lattice.dirichletEnergy_sub_mul_hardyMass_ge_sum_of_puncturedLatticeWeight`,
  `PaperLib.Lattice.mul_hardyMass_le_dirichletEnergy_of_puncturedLatticeWeight`,
  `PaperLib.Lattice.mul_hardyMass_lt_dirichletEnergy_of_puncturedLatticeWeight`.
* `PaperLib.Lattice.coreDiagonal_def`, `PaperLib.Lattice.coreOperator_def`,
  `PaperLib.Lattice.gluedReciprocalField_def`, `PaperLib.Lattice.gluedReciprocalField_mem`,
  `PaperLib.Lattice.gluedReciprocalField_not_mem`, `PaperLib.Lattice.gluedReciprocalField_pos`,
  `PaperLib.Lattice.gluedReciprocalField_recip`,
  `PaperLib.Lattice.puncturedLatticeWeight_gluedReciprocalField_outside`,
  `PaperLib.Lattice.puncturedLatticeWeight_gluedReciprocalField_inside`,
  `PaperLib.Lattice.exists_glued_reciprocal_field`,
  `PaperLib.Lattice.exists_glued_reciprocal_field_strict`.
* `PaperLib.Lattice.sum_ge_of_affine_minorant_general`,
  `PaperLib.Lattice.sum_ge_of_affine_minorant`,
  `PaperLib.Lattice.sum_gt_of_affine_minorant_strict`.

## References

* E. F. Beckenbach and R. Bellman, *Inequalities*, Springer, 1961,
  DOI `10.1007/978-3-642-64971-4`.
* A. A. Balinsky, W. D. Evans, and R. T. Lewis, *The Analysis and Geometry of Hardy's Inequality*,
  Springer, 2015, DOI `10.1007/978-3-319-22870-9`.
* L. Kapitanski and A. Laptev, *On continuous and discrete Hardy inequalities*,
  J. Spectr. Theory **6** (2016), no. 4, 837–858, DOI `10.4171/jst/144`.
* M. Keller, Y. Pinchover, and F. Pogorzelski, *An improved discrete Hardy inequality*,
  Amer. Math. Monthly **125** (2018), 347–350, DOI `10.1080/00029890.2018.1420995`.
* S. Gupta, *Hardy and Rellich inequality on lattices*,
  Calc. Var. Partial Differential Equations **62** (2023), no. 3,
  DOI `10.1007/s00526-022-02407-0`.
-/

public section

open scoped BigOperators

namespace PaperLib.Lattice

/-! ### 1. Two-point reciprocal completion of squares -/

section TwoPoint

/-- Two-point completion-of-squares identity for a positive reciprocal parameter `a > 0`. -/
theorem norm_sub_sq_eq_reciprocal_decomp {a : ℝ} (ha : 0 < a) (z w : ℂ) :
    ‖z - w‖ ^ 2 = (1 - a) * ‖z‖ ^ 2 + (1 - a⁻¹) * ‖w‖ ^ 2 +
      ‖(Real.sqrt a : ℂ) * z - ((Real.sqrt a)⁻¹ : ℂ) * w‖ ^ 2 := by
  have hs_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hs_sq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hs_inv_sq : (Real.sqrt a)⁻¹ ^ 2 = a⁻¹ := by rw [inv_pow, hs_sq]
  have hs_mul_inv : Real.sqrt a * (Real.sqrt a)⁻¹ = 1 := mul_inv_cancel₀ hs_pos.ne'
  rw [← Complex.ofReal_inv, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  linear_combination -(z.re ^ 2 + z.im ^ 2) * hs_sq - (w.re ^ 2 + w.im ^ 2) * hs_inv_sq +
    2 * (z.re * w.re + z.im * w.im) * hs_mul_inv

end TwoPoint

/-! ### 2. Full-lattice and punctured vertex weights -/

section Weights

/-- Full-lattice vertex weight `2 d - ∑_{j} (a x (x + e_j) + a x (x - e_j))`. -/
def fullLatticeWeight (d : ℕ) (a : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ℝ :=
  2 * (d : ℝ) - ∑ j : Fin d, (a x (x + Pi.single j 1) + a x (x - Pi.single j 1))

/-- Unfolding formula for `fullLatticeWeight`. -/
theorem fullLatticeWeight_def (d : ℕ) (a : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    fullLatticeWeight d a x =
      2 * (d : ℝ) - ∑ j : Fin d, (a x (x + Pi.single j 1) + a x (x - Pi.single j 1)) := by rfl

/-- Paired-difference expansion of `fullLatticeWeight`. -/
theorem fullLatticeWeight_eq_sum_sub (d : ℕ) (a : (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
    (x : Fin d → ℤ) :
    fullLatticeWeight d a x =
      ∑ j : Fin d, ((1 - a x (x + Pi.single j 1)) + (1 - a x (x - Pi.single j 1))) := by
  rw [fullLatticeWeight_def]
  simp only [sub_add_sub_comm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Nearest-neighbor sum expansion of `fullLatticeWeight`. -/
theorem fullLatticeWeight_eq_sum_neighbors (d : ℕ) (a : (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
    (x : Fin d → ℤ) :
    fullLatticeWeight d a x = ∑ y ∈ latticeNeighbors x, (1 - a x y) := by
  rw [sum_latticeNeighbors, fullLatticeWeight_eq_sum_sub]

@[simp]
theorem fullLatticeWeight_zero (d : ℕ) (x : Fin d → ℤ) :
    fullLatticeWeight d 0 x = 2 * (d : ℝ) := by
  simp [fullLatticeWeight_def]

@[simp]
theorem fullLatticeWeight_one (d : ℕ) (x : Fin d → ℤ) :
    fullLatticeWeight d (fun _ _ ↦ 1) x = 0 := by
  rw [fullLatticeWeight_eq_sum_sub]
  simp

/-- Punctured vertex weight excluding edges incident to `0`. -/
def puncturedLatticeWeight (d : ℕ) (a : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ℝ :=
  2 * (d : ℝ) - ∑ j : Fin d,
    ((if x + Pi.single j 1 = 0 then 0 else a x (x + Pi.single j 1)) +
      (if x - Pi.single j 1 = 0 then 0 else a x (x - Pi.single j 1)))

/-- Unfolding formula for `puncturedLatticeWeight`. -/
theorem puncturedLatticeWeight_def (d : ℕ) (a : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    puncturedLatticeWeight d a x =
      2 * (d : ℝ) - ∑ j : Fin d,
        ((if x + Pi.single j 1 = 0 then 0 else a x (x + Pi.single j 1)) +
          (if x - Pi.single j 1 = 0 then 0 else a x (x - Pi.single j 1))) := by rfl

/-- Neighbor-sum formula for `puncturedLatticeWeight` over `(latticeNeighbors x).erase 0`. -/
theorem puncturedLatticeWeight_eq_sum_neighbors (d : ℕ) (a : (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
    (x : Fin d → ℤ) :
    puncturedLatticeWeight d a x =
      2 * (d : ℝ) - ∑ y ∈ (latticeNeighbors x).erase 0, a x y := by
  rw [puncturedLatticeWeight_def]
  congr 1
  have hsum :
      ∑ y ∈ (latticeNeighbors x).erase 0, a x y =
        ∑ y ∈ latticeNeighbors x, (if y = 0 then 0 else a x y) := by
    by_cases h0 : (0 : Fin d → ℤ) ∈ latticeNeighbors x
    · rw [← Finset.add_sum_erase (latticeNeighbors x) (fun y ↦ if y = 0 then 0 else a x y) h0]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      simp [Finset.ne_of_mem_erase hy]
    · rw [Finset.erase_eq_of_notMem h0]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hy0 : y ≠ 0 := fun h ↦ h0 (h ▸ hy)
      simp [hy0]
  rw [hsum, sum_latticeNeighbors]

/-- Away from neighbors of `0`, `puncturedLatticeWeight` agrees with `fullLatticeWeight`. -/
theorem puncturedLatticeWeight_eq_fullLatticeWeight_of_not_adj {d : ℕ}
    (a : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) {x : Fin d → ℤ} (h : ¬ LatticeAdj x 0) :
    puncturedLatticeWeight d a x = fullLatticeWeight d a x := by
  have h0 : (0 : Fin d → ℤ) ∉ latticeNeighbors x := by
    rwa [mem_latticeNeighbors_iff]
  rw [puncturedLatticeWeight_eq_sum_neighbors, Finset.erase_eq_of_notMem h0,
    sum_latticeNeighbors, fullLatticeWeight_def]

@[simp]
theorem puncturedLatticeWeight_zero (d : ℕ) (x : Fin d → ℤ) :
    puncturedLatticeWeight d 0 x = 2 * (d : ℝ) := by
  simp [puncturedLatticeWeight_def]

end Weights

/-! ### 3. Full-lattice and punctured edge decompositions -/

section Decompositions

private lemma sum_shift_single_eq {d : ℕ} (u : (Fin d → ℤ) →₀ ℂ)
    {S : Finset (Fin d → ℤ)} (hS : edgeSupport u ⊆ S) (w : (Fin d → ℤ) → ℝ) (j : Fin d) :
    ∑ x ∈ S, w (x + Pi.single j 1) * ‖u (x + Pi.single j 1)‖ ^ 2 =
      ∑ y ∈ S, w y * ‖u y‖ ^ 2 := by
  let T : Finset (Fin d → ℤ) := u.support.image (fun y ↦ y - Pi.single j 1)
  have hT : T ⊆ S := fun x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hS (sub_single_mem_edgeSupport hy j)
  have hLHS :
      ∑ x ∈ S, w (x + Pi.single j 1) * ‖u (x + Pi.single j 1)‖ ^ 2 =
        ∑ x ∈ T, w (x + Pi.single j 1) * ‖u (x + Pi.single j 1)‖ ^ 2 := by
    symm
    refine Finset.sum_subset hT fun x _ hx ↦ ?_
    have hns : x + Pi.single j 1 ∉ u.support := fun hmem ↦
      hx (Finset.mem_image.mpr ⟨x + Pi.single j 1, hmem, by simp⟩)
    rw [Finsupp.notMem_support_iff.mp hns, norm_zero, zero_pow two_ne_zero, mul_zero]
  have hmid :
      ∑ x ∈ T, w (x + Pi.single j 1) * ‖u (x + Pi.single j 1)‖ ^ 2 =
        ∑ y ∈ u.support, w y * ‖u y‖ ^ 2 := by
    dsimp only [T]
    rw [Finset.sum_image (fun y₁ _ y₂ _ h ↦ by simpa using sub_left_inj.mp h)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp
  have hRHS : ∑ y ∈ u.support, w y * ‖u y‖ ^ 2 = ∑ y ∈ S, w y * ‖u y‖ ^ 2 := by
    refine Finset.sum_subset ((subset_edgeSupport u).trans hS) fun y _ hy ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hy, norm_zero, zero_pow two_ne_zero, mul_zero]
  rw [hLHS, hmid, hRHS]

private lemma sum_sub_mul_hardyMass_eq {d : ℕ} (u : (Fin d → ℤ) →₀ ℂ)
    (W : (Fin d → ℤ) → ℝ) (κ : ℝ) {S : Finset (Fin d → ℤ)}
    (hS : u.support.erase 0 ⊆ S) (h0 : 0 ∉ S) :
    ∑ x ∈ S, W x * ‖u x‖ ^ 2 - κ * hardyMass u =
      ∑ x ∈ u.support.erase 0, (W x - κ / (latticeNormSq x : ℝ)) * ‖u x‖ ^ 2 := by
  rw [hardyMass_eq_sum_of_subset u hS h0, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ x : Fin d → ℤ,
      W x * ‖u x‖ ^ 2 - κ * (‖u x‖ ^ 2 / (latticeNormSq x : ℝ)) =
        (W x - κ / (latticeNormSq x : ℝ)) * ‖u x‖ ^ 2 := fun x ↦ by ring
  simp_rw [hterm]
  symm
  refine Finset.sum_subset hS fun x hxS hx ↦ ?_
  have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hxS)
  have hns : x ∉ u.support := fun h ↦ hx (Finset.mem_erase.mpr ⟨hx0, h⟩)
  rw [Finsupp.notMem_support_iff.mp hns, norm_zero, zero_pow two_ne_zero, mul_zero]

/-- **Full-lattice reciprocal edge decomposition**: for any positive reciprocal edge field `a`
and `edgeSupport u ⊆ S`, `dirichletEnergy u - ∑ x ∈ S, fullLatticeWeight d a x * ‖u x‖ ^ 2`
equals the sum of squared reciprocal differences over `S × Fin d`. -/
theorem dirichletEnergy_sub_fullLatticeWeight {d : ℕ}
    {a : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (ha_pos : ∀ x j, 0 < a x (x + Pi.single j 1))
    (ha_recip : ∀ x j, a (x + Pi.single j 1) x = (a x (x + Pi.single j 1))⁻¹)
    (u : (Fin d → ℤ) →₀ ℂ) {S : Finset (Fin d → ℤ)} (hS : edgeSupport u ⊆ S) :
    dirichletEnergy u - ∑ x ∈ S, fullLatticeWeight d a x * ‖u x‖ ^ 2 =
      ∑ x ∈ S, ∑ j : Fin d,
        ‖(Real.sqrt (a x (x + Pi.single j 1)) : ℂ) * u x -
          ((Real.sqrt (a x (x + Pi.single j 1)))⁻¹ : ℂ) * u (x + Pi.single j 1)‖ ^ 2 := by
  rw [dirichletEnergy_eq_sum_of_subset u hS]
  have hpt : ∀ (x : Fin d → ℤ) (j : Fin d),
      ‖u (x + Pi.single j 1) - u x‖ ^ 2 =
        (1 - a x (x + Pi.single j 1)) * ‖u x‖ ^ 2 +
          (1 - a (x + Pi.single j 1) x) * ‖u (x + Pi.single j 1)‖ ^ 2 +
          ‖(Real.sqrt (a x (x + Pi.single j 1)) : ℂ) * u x -
            ((Real.sqrt (a x (x + Pi.single j 1)))⁻¹ : ℂ) * u (x + Pi.single j 1)‖ ^ 2 := by
    intro x j
    rw [norm_sub_rev, ha_recip x j]
    exact norm_sub_sq_eq_reciprocal_decomp (ha_pos x j) (u x) (u (x + Pi.single j 1))
  simp_rw [hpt, Finset.sum_add_distrib]
  have hshift :
      ∑ x ∈ S, ∑ j : Fin d, (1 - a (x + Pi.single j 1) x) * ‖u (x + Pi.single j 1)‖ ^ 2 =
        ∑ y ∈ S, ∑ j : Fin d, (1 - a y (y - Pi.single j 1)) * ‖u y‖ ^ 2 := by
    rw [Finset.sum_comm]
    calc ∑ j : Fin d, ∑ x ∈ S, (1 - a (x + Pi.single j 1) x) * ‖u (x + Pi.single j 1)‖ ^ 2
        = ∑ j : Fin d, ∑ x ∈ S,
            (1 - a (x + Pi.single j 1) ((x + Pi.single j 1) - Pi.single j 1)) *
              ‖u (x + Pi.single j 1)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
          rw [add_sub_cancel_right]
      _ = ∑ j : Fin d, ∑ y ∈ S, (1 - a y (y - Pi.single j 1)) * ‖u y‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          exact sum_shift_single_eq u hS (fun y ↦ 1 - a y (y - Pi.single j 1)) j
      _ = ∑ y ∈ S, ∑ j : Fin d, (1 - a y (y - Pi.single j 1)) * ‖u y‖ ^ 2 := Finset.sum_comm
  have hweight :
      (∑ x ∈ S, ∑ j : Fin d, (1 - a x (x + Pi.single j 1)) * ‖u x‖ ^ 2) +
        (∑ x ∈ S, ∑ j : Fin d, (1 - a (x + Pi.single j 1) x) * ‖u (x + Pi.single j 1)‖ ^ 2) =
          ∑ x ∈ S, fullLatticeWeight d a x * ‖u x‖ ^ 2 := by
    rw [hshift, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    have hsum :
        ∑ j : Fin d, ((1 - a x (x + Pi.single j 1)) * ‖u x‖ ^ 2 +
            (1 - a x (x - Pi.single j 1)) * ‖u x‖ ^ 2) =
          (∑ j : Fin d, ((1 - a x (x + Pi.single j 1)) +
            (1 - a x (x - Pi.single j 1)))) * ‖u x‖ ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum, ← fullLatticeWeight_eq_sum_sub]
  linarith

/-- Pointwise remainder lower bound from `fullLatticeWeight` against `κ * hardyMass u`. -/
theorem dirichletEnergy_sub_mul_hardyMass_ge_sum_of_fullLatticeWeight {d : ℕ}
    {a : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (ha_pos : ∀ x j, 0 < a x (x + Pi.single j 1))
    (ha_recip : ∀ x j, a (x + Pi.single j 1) x = (a x (x + Pi.single j 1))⁻¹)
    (κ : ℝ) (u : (Fin d → ℤ) →₀ ℂ) :
    fullLatticeWeight d a 0 * ‖u 0‖ ^ 2 +
        ∑ x ∈ u.support.erase 0,
          (fullLatticeWeight d a x - κ / (latticeNormSq x : ℝ)) * ‖u x‖ ^ 2 ≤
      dirichletEnergy u - κ * hardyMass u := by
  let S : Finset (Fin d → ℤ) := insert 0 (edgeSupport u)
  have hdec := dirichletEnergy_sub_fullLatticeWeight ha_pos ha_recip u (Finset.subset_insert 0 _)
  have hsq_nn : 0 ≤ ∑ x ∈ S, ∑ j : Fin d,
      ‖(Real.sqrt (a x (x + Pi.single j 1)) : ℂ) * u x -
        ((Real.sqrt (a x (x + Pi.single j 1)))⁻¹ : ℂ) * u (x + Pi.single j 1)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsplit :
      ∑ x ∈ S, fullLatticeWeight d a x * ‖u x‖ ^ 2 =
        fullLatticeWeight d a 0 * ‖u 0‖ ^ 2 +
          ∑ x ∈ S.erase 0, fullLatticeWeight d a x * ‖u x‖ ^ 2 :=
    (Finset.add_sum_erase S (fun x ↦ fullLatticeWeight d a x * ‖u x‖ ^ 2)
      (Finset.mem_insert_self 0 _)).symm
  have hsub : u.support.erase 0 ⊆ S.erase 0 :=
    Finset.erase_subset_erase 0 ((subset_edgeSupport u).trans (Finset.subset_insert 0 _))
  have hrem := sum_sub_mul_hardyMass_eq u (fullLatticeWeight d a) κ hsub (Finset.notMem_erase 0 _)
  linarith

/-- Nonnegativity criterion `κ * hardyMass u ≤ dirichletEnergy u` from `fullLatticeWeight`. -/
theorem mul_hardyMass_le_dirichletEnergy_of_fullLatticeWeight {d : ℕ}
    {a : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (ha_pos : ∀ x j, 0 < a x (x + Pi.single j 1))
    (ha_recip : ∀ x j, a (x + Pi.single j 1) x = (a x (x + Pi.single j 1))⁻¹)
    {κ : ℝ} (h0 : 0 ≤ fullLatticeWeight d a 0)
    (hx : ∀ x : Fin d → ℤ, x ≠ 0 → κ / (latticeNormSq x : ℝ) ≤ fullLatticeWeight d a x)
    (u : (Fin d → ℤ) →₀ ℂ) :
    κ * hardyMass u ≤ dirichletEnergy u := by
  have hge := dirichletEnergy_sub_mul_hardyMass_ge_sum_of_fullLatticeWeight ha_pos ha_recip κ u
  have h0_nn : 0 ≤ fullLatticeWeight d a 0 * ‖u 0‖ ^ 2 := mul_nonneg h0 (sq_nonneg _)
  have hsum_nn : 0 ≤ ∑ x ∈ u.support.erase 0,
      (fullLatticeWeight d a x - κ / (latticeNormSq x : ℝ)) * ‖u x‖ ^ 2 :=
    Finset.sum_nonneg fun x hmem ↦
      mul_nonneg (sub_nonneg.mpr (hx x (Finset.mem_erase.mp hmem).1)) (sq_nonneg _)
  linarith

/-- Strict Hardy inequality `κ * hardyMass u < dirichletEnergy u` for nonzero `u` from strict
`fullLatticeWeight` lower bounds. -/
theorem mul_hardyMass_lt_dirichletEnergy_of_fullLatticeWeight {d : ℕ}
    {a : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (ha_pos : ∀ x j, 0 < a x (x + Pi.single j 1))
    (ha_recip : ∀ x j, a (x + Pi.single j 1) x = (a x (x + Pi.single j 1))⁻¹)
    {κ : ℝ} (h0 : 0 < fullLatticeWeight d a 0)
    (hx : ∀ x : Fin d → ℤ, x ≠ 0 → κ / (latticeNormSq x : ℝ) < fullLatticeWeight d a x)
    {u : (Fin d → ℤ) →₀ ℂ} (hu : u ≠ 0) :
    κ * hardyMass u < dirichletEnergy u := by
  have hge := dirichletEnergy_sub_mul_hardyMass_ge_sum_of_fullLatticeWeight ha_pos ha_recip κ u
  have h0_nn : 0 ≤ fullLatticeWeight d a 0 * ‖u 0‖ ^ 2 := mul_nonneg h0.le (sq_nonneg _)
  have hsum_nn : 0 ≤ ∑ x ∈ u.support.erase 0,
      (fullLatticeWeight d a x - κ / (latticeNormSq x : ℝ)) * ‖u x‖ ^ 2 :=
    Finset.sum_nonneg fun x hmem ↦
      mul_nonneg (sub_nonneg.mpr (hx x (Finset.mem_erase.mp hmem).1).le) (sq_nonneg _)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin d → ℤ, u x₀ ≠ 0 := by
    by_contra h; push Not at h; exact hu (Finsupp.ext h)
  rcases eq_or_ne x₀ 0 with rfl | hx₀0
  · have hpos : 0 < fullLatticeWeight d a 0 * ‖u 0‖ ^ 2 :=
      mul_pos h0 (sq_pos_of_pos (norm_pos_iff.mpr hx₀))
    linarith
  · have hterm_pos : 0 < (fullLatticeWeight d a x₀ - κ / (latticeNormSq x₀ : ℝ)) * ‖u x₀‖ ^ 2 :=
      mul_pos (sub_pos.mpr (hx x₀ hx₀0)) (sq_pos_of_pos (norm_pos_iff.mpr hx₀))
    have hsum_pos : 0 < ∑ x ∈ u.support.erase 0,
        (fullLatticeWeight d a x - κ / (latticeNormSq x : ℝ)) * ‖u x‖ ^ 2 :=
      Finset.sum_pos'
        (fun x hmem ↦ mul_nonneg (sub_nonneg.mpr (hx x (Finset.mem_erase.mp hmem).1).le)
          (sq_nonneg _))
        ⟨x₀, Finset.mem_erase.mpr ⟨hx₀0, Finsupp.mem_support_iff.mpr hx₀⟩, hterm_pos⟩
    linarith

/-- **Punctured Dirichlet decomposition**: for origin-vanishing `u` (`u 0 = 0`) and a positive
reciprocal edge field `a` on nonzero edges, `dirichletEnergy u - ∑ x ∈ S.erase 0,
puncturedLatticeWeight d a x * ‖u x‖ ^ 2` equals the sum of squared reciprocal differences over
edges with both endpoints nonzero. -/
theorem dirichletEnergy_sub_puncturedLatticeWeight {d : ℕ}
    {a : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (ha_pos : ∀ x j, x ≠ 0 → x + Pi.single j 1 ≠ 0 → 0 < a x (x + Pi.single j 1))
    (ha_recip : ∀ x j, x ≠ 0 → x + Pi.single j 1 ≠ 0 →
      a (x + Pi.single j 1) x = (a x (x + Pi.single j 1))⁻¹)
    {u : (Fin d → ℤ) →₀ ℂ} (hu0 : u 0 = 0)
    {S : Finset (Fin d → ℤ)} (hS : edgeSupport u ⊆ S) :
    dirichletEnergy u - ∑ x ∈ S.erase 0, puncturedLatticeWeight d a x * ‖u x‖ ^ 2 =
      ∑ x ∈ S, ∑ j : Fin d,
        if x = 0 ∨ x + Pi.single j 1 = 0 then 0 else
          ‖(Real.sqrt (a x (x + Pi.single j 1)) : ℂ) * u x -
            ((Real.sqrt (a x (x + Pi.single j 1)))⁻¹ : ℂ) * u (x + Pi.single j 1)‖ ^ 2 := by
  rw [dirichletEnergy_eq_sum_of_subset u hS]
  have hpt : ∀ (x : Fin d → ℤ) (j : Fin d),
      ‖u (x + Pi.single j 1) - u x‖ ^ 2 =
        (1 - if x + Pi.single j 1 = 0 then 0 else a x (x + Pi.single j 1)) * ‖u x‖ ^ 2 +
          (1 - if x = 0 then 0 else a (x + Pi.single j 1) x) * ‖u (x + Pi.single j 1)‖ ^ 2 +
          if x = 0 ∨ x + Pi.single j 1 = 0 then 0 else
            ‖(Real.sqrt (a x (x + Pi.single j 1)) : ℂ) * u x -
              ((Real.sqrt (a x (x + Pi.single j 1)))⁻¹ : ℂ) * u (x + Pi.single j 1)‖ ^ 2 := by
    intro x j
    by_cases hx : x = 0
    · subst hx; simp [hu0]
    · by_cases hxe : x + Pi.single j 1 = 0
      · simp [hx, hxe, hu0]
      · simp only [hx, hxe, or_self, ↓reduceIte]
        rw [norm_sub_rev, ha_recip x j hx hxe]
        exact norm_sub_sq_eq_reciprocal_decomp (ha_pos x j hx hxe) (u x) (u (x + Pi.single j 1))
  simp_rw [hpt, Finset.sum_add_distrib]
  have hleft :
      ∑ x ∈ S, ∑ j : Fin d,
          (1 - if x + Pi.single j 1 = 0 then 0 else a x (x + Pi.single j 1)) * ‖u x‖ ^ 2 =
        ∑ x ∈ S.erase 0, ∑ j : Fin d,
          (1 - if x + Pi.single j 1 = 0 then 0 else a x (x + Pi.single j 1)) * ‖u x‖ ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.erase_subset 0 S) fun x hxS hx ↦ ?_
    by_cases hx0 : x = 0
    · simp [hx0, hu0]
    · exact False.elim (hx (Finset.mem_erase.mpr ⟨hx0, hxS⟩))
  have hshift :
      ∑ x ∈ S, ∑ j : Fin d, (1 - if x = 0 then 0 else a (x + Pi.single j 1) x) *
          ‖u (x + Pi.single j 1)‖ ^ 2 =
        ∑ y ∈ S.erase 0, ∑ j : Fin d,
          (1 - if y - Pi.single j 1 = 0 then 0 else a y (y - Pi.single j 1)) * ‖u y‖ ^ 2 := by
    rw [Finset.sum_comm]
    have heq :
        ∑ j : Fin d, ∑ x ∈ S, (1 - if x = 0 then 0 else a (x + Pi.single j 1) x) *
            ‖u (x + Pi.single j 1)‖ ^ 2 =
          ∑ j : Fin d, ∑ y ∈ S,
            (1 - if y - Pi.single j 1 = 0 then 0 else a y (y - Pi.single j 1)) * ‖u y‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc ∑ x ∈ S, (1 - if x = 0 then 0 else a (x + Pi.single j 1) x) *
              ‖u (x + Pi.single j 1)‖ ^ 2
          = ∑ x ∈ S, (1 - if (x + Pi.single j 1) - Pi.single j 1 = 0 then 0 else
                a (x + Pi.single j 1) ((x + Pi.single j 1) - Pi.single j 1)) *
              ‖u (x + Pi.single j 1)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [add_sub_cancel_right]
        _ = ∑ y ∈ S,
              (1 - if y - Pi.single j 1 = 0 then 0 else a y (y - Pi.single j 1)) * ‖u y‖ ^ 2 :=
            sum_shift_single_eq u hS
              (fun y ↦ 1 - if y - Pi.single j 1 = 0 then 0 else a y (y - Pi.single j 1)) j
    rw [heq, Finset.sum_comm]
    symm
    refine Finset.sum_subset (Finset.erase_subset 0 S) fun y hyS hy ↦ ?_
    by_cases hy0 : y = 0
    · simp [hy0, hu0]
    · exact False.elim (hy (Finset.mem_erase.mpr ⟨hy0, hyS⟩))
  have hweight :
      (∑ x ∈ S, ∑ j : Fin d,
          (1 - if x + Pi.single j 1 = 0 then 0 else a x (x + Pi.single j 1)) * ‖u x‖ ^ 2) +
        (∑ x ∈ S, ∑ j : Fin d, (1 - if x = 0 then 0 else a (x + Pi.single j 1) x) *
          ‖u (x + Pi.single j 1)‖ ^ 2) =
        ∑ x ∈ S.erase 0, puncturedLatticeWeight d a x * ‖u x‖ ^ 2 := by
    rw [hleft, hshift, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib, puncturedLatticeWeight_def]
    have hsum :
        ∑ j : Fin d,
          ((1 - if x + Pi.single j 1 = 0 then 0 else a x (x + Pi.single j 1)) * ‖u x‖ ^ 2 +
            (1 - if x - Pi.single j 1 = 0 then 0 else a x (x - Pi.single j 1)) * ‖u x‖ ^ 2) =
          (∑ j : Fin d,
            ((1 - if x + Pi.single j 1 = 0 then 0 else a x (x + Pi.single j 1)) +
              (1 - if x - Pi.single j 1 = 0 then 0 else a x (x - Pi.single j 1)))) * ‖u x‖ ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum2 :
        ∑ j : Fin d,
          ((1 - if x + Pi.single j 1 = 0 then 0 else a x (x + Pi.single j 1)) +
            (1 - if x - Pi.single j 1 = 0 then 0 else a x (x - Pi.single j 1))) =
          2 * (d : ℝ) - ∑ j : Fin d,
            ((if x + Pi.single j 1 = 0 then 0 else a x (x + Pi.single j 1)) +
              (if x - Pi.single j 1 = 0 then 0 else a x (x - Pi.single j 1))) := by
      simp only [sub_add_sub_comm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hsum, hsum2]
  linarith

/-- Pointwise remainder lower bound from `puncturedLatticeWeight` for origin-vanishing `u`. -/
theorem dirichletEnergy_sub_mul_hardyMass_ge_sum_of_puncturedLatticeWeight {d : ℕ}
    {a : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (ha_pos : ∀ x j, x ≠ 0 → x + Pi.single j 1 ≠ 0 → 0 < a x (x + Pi.single j 1))
    (ha_recip : ∀ x j, x ≠ 0 → x + Pi.single j 1 ≠ 0 →
      a (x + Pi.single j 1) x = (a x (x + Pi.single j 1))⁻¹)
    (κ : ℝ) {u : (Fin d → ℤ) →₀ ℂ} (hu0 : u 0 = 0) :
    ∑ x ∈ u.support.erase 0,
        (puncturedLatticeWeight d a x - κ / (latticeNormSq x : ℝ)) * ‖u x‖ ^ 2 ≤
      dirichletEnergy u - κ * hardyMass u := by
  let S : Finset (Fin d → ℤ) := edgeSupport u
  have hdec := dirichletEnergy_sub_puncturedLatticeWeight ha_pos ha_recip hu0 Finset.Subset.rfl
  have hsq_nn : 0 ≤ ∑ x ∈ S, ∑ j : Fin d,
      if x = 0 ∨ x + Pi.single j 1 = 0 then 0 else
        ‖(Real.sqrt (a x (x + Pi.single j 1)) : ℂ) * u x -
          ((Real.sqrt (a x (x + Pi.single j 1)))⁻¹ : ℂ) * u (x + Pi.single j 1)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hsub : u.support.erase 0 ⊆ S.erase 0 := Finset.erase_subset_erase 0 (subset_edgeSupport u)
  have hrem := sum_sub_mul_hardyMass_eq u (puncturedLatticeWeight d a) κ hsub
    (Finset.notMem_erase 0 _)
  linarith

/-- Nonnegativity criterion `κ * hardyMass u ≤ dirichletEnergy u` from `puncturedLatticeWeight`
for `u 0 = 0`. -/
theorem mul_hardyMass_le_dirichletEnergy_of_puncturedLatticeWeight {d : ℕ}
    {a : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (ha_pos : ∀ x j, x ≠ 0 → x + Pi.single j 1 ≠ 0 → 0 < a x (x + Pi.single j 1))
    (ha_recip : ∀ x j, x ≠ 0 → x + Pi.single j 1 ≠ 0 →
      a (x + Pi.single j 1) x = (a x (x + Pi.single j 1))⁻¹)
    {κ : ℝ} (hx : ∀ x : Fin d → ℤ, x ≠ 0 → κ / (latticeNormSq x : ℝ) ≤ puncturedLatticeWeight d a x)
    {u : (Fin d → ℤ) →₀ ℂ} (hu0 : u 0 = 0) :
    κ * hardyMass u ≤ dirichletEnergy u := by
  have hge :=
    dirichletEnergy_sub_mul_hardyMass_ge_sum_of_puncturedLatticeWeight ha_pos ha_recip κ hu0
  have hsum_nn : 0 ≤ ∑ x ∈ u.support.erase 0,
      (puncturedLatticeWeight d a x - κ / (latticeNormSq x : ℝ)) * ‖u x‖ ^ 2 :=
    Finset.sum_nonneg fun x hmem ↦
      mul_nonneg (sub_nonneg.mpr (hx x (Finset.mem_erase.mp hmem).1)) (sq_nonneg _)
  linarith

/-- Strict Hardy inequality `κ * hardyMass u < dirichletEnergy u` for nonzero `u` with `u 0 = 0`
from strict `puncturedLatticeWeight` lower bounds. -/
theorem mul_hardyMass_lt_dirichletEnergy_of_puncturedLatticeWeight {d : ℕ}
    {a : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (ha_pos : ∀ x j, x ≠ 0 → x + Pi.single j 1 ≠ 0 → 0 < a x (x + Pi.single j 1))
    (ha_recip : ∀ x j, x ≠ 0 → x + Pi.single j 1 ≠ 0 →
      a (x + Pi.single j 1) x = (a x (x + Pi.single j 1))⁻¹)
    {κ : ℝ} (hx : ∀ x : Fin d → ℤ, x ≠ 0 → κ / (latticeNormSq x : ℝ) < puncturedLatticeWeight d a x)
    {u : (Fin d → ℤ) →₀ ℂ} (hu0 : u 0 = 0) (hne : u ≠ 0) :
    κ * hardyMass u < dirichletEnergy u := by
  have hge :=
    dirichletEnergy_sub_mul_hardyMass_ge_sum_of_puncturedLatticeWeight ha_pos ha_recip κ hu0
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin d → ℤ, u x₀ ≠ 0 := by
    by_contra h; push Not at h; exact hne (Finsupp.ext h)
  have hx₀0 : x₀ ≠ 0 := fun h ↦ hx₀ (h ▸ hu0)
  have hterm_pos :
      0 < (puncturedLatticeWeight d a x₀ - κ / (latticeNormSq x₀ : ℝ)) * ‖u x₀‖ ^ 2 :=
    mul_pos (sub_pos.mpr (hx x₀ hx₀0)) (sq_pos_of_pos (norm_pos_iff.mpr hx₀))
  have hsum_pos : 0 < ∑ x ∈ u.support.erase 0,
      (puncturedLatticeWeight d a x - κ / (latticeNormSq x : ℝ)) * ‖u x‖ ^ 2 :=
    Finset.sum_pos'
      (fun x hmem ↦ mul_nonneg (sub_nonneg.mpr (hx x (Finset.mem_erase.mp hmem).1).le)
        (sq_nonneg _))
      ⟨x₀, Finset.mem_erase.mpr ⟨hx₀0, Finsupp.mem_support_iff.mpr hx₀⟩, hterm_pos⟩
  linarith

end Decompositions

/-! ### 4. Finite gluing of reciprocal fields -/

section Gluing

/-- Core diagonal coefficient `2 d - κ / |x|^2 - ∑_{y ∼ x, y ≠ 0, y ∉ S} a₀(x, y)`. -/
noncomputable def coreDiagonal {d : ℕ} (S : Finset (Fin d → ℤ))
    (a₀ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (κ : ℝ) (x : Fin d → ℤ) : ℝ := by
  classical
  exact 2 * (d : ℝ) - κ / (latticeNormSq x : ℝ) -
    ∑ y ∈ (latticeNeighbors x).filter (fun y ↦ y ≠ 0 ∧ y ∉ S), a₀ x y

/-- Unfolding formula for `coreDiagonal`. -/
theorem coreDiagonal_def {d : ℕ} (S : Finset (Fin d → ℤ)) (a₀ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
    (κ : ℝ) (x : Fin d → ℤ) :
    coreDiagonal S a₀ κ x = 2 * (d : ℝ) - κ / (latticeNormSq x : ℝ) -
      ∑ y ∈ (latticeNeighbors x).filter (fun y ↦ y ≠ 0 ∧ y ∉ S), a₀ x y := by rfl

/-- Core operator `(M h)(x) = coreDiagonal S a₀ κ x * h x - ∑_{y ∼ x, y ∈ S} h y`. -/
noncomputable def coreOperator {d : ℕ} (S : Finset (Fin d → ℤ))
    (a₀ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (κ : ℝ) (h : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ℝ := by
  classical
  exact coreDiagonal S a₀ κ x * h x - ∑ y ∈ (latticeNeighbors x).filter (fun y ↦ y ∈ S), h y

/-- Unfolding formula for `coreOperator`. -/
theorem coreOperator_def {d : ℕ} (S : Finset (Fin d → ℤ)) (a₀ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
    (κ : ℝ) (h : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    coreOperator S a₀ κ h x =
      coreDiagonal S a₀ κ x * h x - ∑ y ∈ (latticeNeighbors x).filter (fun y ↦ y ∈ S), h y := by rfl

/-- Glued reciprocal field equal to `h y / h x` inside `S × S` and `a₀ x y` outside. -/
noncomputable def gluedReciprocalField {d : ℕ} (S : Finset (Fin d → ℤ))
    (a₀ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (h : (Fin d → ℤ) → ℝ) (x y : Fin d → ℤ) : ℝ := by
  classical
  exact if x ∈ S ∧ y ∈ S then h y / h x else a₀ x y

/-- Unfolding formula for `gluedReciprocalField`. -/
theorem gluedReciprocalField_def {d : ℕ} (S : Finset (Fin d → ℤ))
    (a₀ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (h : (Fin d → ℤ) → ℝ) (x y : Fin d → ℤ) :
    gluedReciprocalField S a₀ h x y = if x ∈ S ∧ y ∈ S then h y / h x else a₀ x y := by
  classical
  by_cases hxy : x ∈ S ∧ y ∈ S <;> simp [gluedReciprocalField, hxy]

@[simp]
theorem gluedReciprocalField_mem {d : ℕ} (S : Finset (Fin d → ℤ))
    (a₀ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (h : (Fin d → ℤ) → ℝ) {x y : Fin d → ℤ}
    (hx : x ∈ S) (hy : y ∈ S) :
    gluedReciprocalField S a₀ h x y = h y / h x := by
  simp [gluedReciprocalField_def, hx, hy]

@[simp]
theorem gluedReciprocalField_not_mem {d : ℕ} (S : Finset (Fin d → ℤ))
    (a₀ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (h : (Fin d → ℤ) → ℝ) {x y : Fin d → ℤ}
    (hxy : ¬ (x ∈ S ∧ y ∈ S)) :
    gluedReciprocalField S a₀ h x y = a₀ x y := by
  simp [gluedReciprocalField_def, hxy]

/-- Positivity of `gluedReciprocalField` on nonzero edges. -/
theorem gluedReciprocalField_pos {d : ℕ} {S : Finset (Fin d → ℤ)}
    {a₀ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} {h : (Fin d → ℤ) → ℝ}
    (hh_pos : ∀ x ∈ S, 0 < h x)
    (ha₀Pos : ∀ x y, x ≠ 0 → y ≠ 0 → LatticeAdj x y → 0 < a₀ x y)
    {x y : Fin d → ℤ} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hadj : LatticeAdj x y) :
    0 < gluedReciprocalField S a₀ h x y := by
  by_cases hmem : x ∈ S ∧ y ∈ S
  · rw [gluedReciprocalField_mem S a₀ h hmem.1 hmem.2]
    exact div_pos (hh_pos y hmem.2) (hh_pos x hmem.1)
  · rw [gluedReciprocalField_not_mem S a₀ h hmem]
    exact ha₀Pos x y hx0 hy0 hadj

/-- Reciprocity of `gluedReciprocalField` on nonzero edges. -/
theorem gluedReciprocalField_recip {d : ℕ} {S : Finset (Fin d → ℤ)}
    {a₀ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} {h : (Fin d → ℤ) → ℝ}
    (ha₀Recip : ∀ x y, x ≠ 0 → y ≠ 0 → LatticeAdj x y → a₀ y x = (a₀ x y)⁻¹)
    {x y : Fin d → ℤ} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hadj : LatticeAdj x y) :
    gluedReciprocalField S a₀ h y x = (gluedReciprocalField S a₀ h x y)⁻¹ := by
  by_cases hmem : x ∈ S ∧ y ∈ S
  · rw [gluedReciprocalField_mem S a₀ h hmem.2 hmem.1,
      gluedReciprocalField_mem S a₀ h hmem.1 hmem.2, inv_div]
  · have hmem' : ¬ (y ∈ S ∧ x ∈ S) := fun h' ↦ hmem ⟨h'.2, h'.1⟩
    rw [gluedReciprocalField_not_mem S a₀ h hmem', gluedReciprocalField_not_mem S a₀ h hmem]
    exact ha₀Recip x y hx0 hy0 hadj

/-- Outside the finite core `S`, `puncturedLatticeWeight` of `gluedReciprocalField` equals
`puncturedLatticeWeight d a₀ x`. -/
theorem puncturedLatticeWeight_gluedReciprocalField_outside {d : ℕ}
    (S : Finset (Fin d → ℤ)) (a₀ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (h : (Fin d → ℤ) → ℝ)
    {x : Fin d → ℤ} (hx : x ∉ S) :
    puncturedLatticeWeight d (gluedReciprocalField S a₀ h) x = puncturedLatticeWeight d a₀ x := by
  rw [puncturedLatticeWeight_eq_sum_neighbors, puncturedLatticeWeight_eq_sum_neighbors]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  exact gluedReciprocalField_not_mem S a₀ h (fun hmem ↦ hx hmem.1)

/-- Inside the finite core `S` (avoiding `0`), `puncturedLatticeWeight` minus `κ / |x|^2` equals
`coreOperator S a₀ κ h x / h x`. -/
theorem puncturedLatticeWeight_gluedReciprocalField_inside {d : ℕ}
    {S : Finset (Fin d → ℤ)} (h0S : 0 ∉ S)
    (a₀ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (κ : ℝ) {h : (Fin d → ℤ) → ℝ}
    {x : Fin d → ℤ} (hx : x ∈ S) (hhx : h x ≠ 0) :
    puncturedLatticeWeight d (gluedReciprocalField S a₀ h) x - κ / (latticeNormSq x : ℝ) =
      coreOperator S a₀ κ h x / h x := by
  rw [puncturedLatticeWeight_eq_sum_neighbors]
  have hpart := Finset.sum_filter_add_sum_filter_not ((latticeNeighbors x).erase 0)
    (fun y ↦ y ∈ S) (fun y ↦ gluedReciprocalField S a₀ h x y)
  have hin_set : ((latticeNeighbors x).erase 0).filter (fun y ↦ y ∈ S) =
      (latticeNeighbors x).filter (fun y ↦ y ∈ S) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hy⟩, hyS⟩ ↦ ⟨hy, hyS⟩, fun ⟨hy, hyS⟩ ↦ ⟨⟨fun h0 ↦ h0S (h0 ▸ hyS), hy⟩, hyS⟩⟩
  have hout_set : ((latticeNeighbors x).erase 0).filter (fun y ↦ y ∉ S) =
      (latticeNeighbors x).filter (fun y ↦ y ≠ 0 ∧ y ∉ S) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  have hin_sum :
      ∑ y ∈ ((latticeNeighbors x).erase 0).filter (fun y ↦ y ∈ S),
          gluedReciprocalField S a₀ h x y =
        (∑ y ∈ (latticeNeighbors x).filter (fun y ↦ y ∈ S), h y) / h x := by
    rw [hin_set]
    simp_rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [gluedReciprocalField_mem S a₀ h hx (Finset.mem_filter.mp hy).2, div_eq_mul_inv]
  have hout_sum :
      ∑ y ∈ ((latticeNeighbors x).erase 0).filter (fun y ↦ y ∉ S),
          gluedReciprocalField S a₀ h x y =
        ∑ y ∈ (latticeNeighbors x).filter (fun y ↦ y ≠ 0 ∧ y ∉ S), a₀ x y := by
    rw [hout_set]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    exact gluedReciprocalField_not_mem S a₀ h (fun hmem ↦ (Finset.mem_filter.mp hy).2.2 hmem.2)
  rw [← hpart, hin_sum, hout_sum, coreOperator_def, coreDiagonal_def]
  field_simp
  ring

/-- **Finite gluing lemma**: extending a punctured reciprocal field `a₀` (with weight `≥ κ / |x|^2`
outside `S`) via a positive `h` on `S` with `coreOperator S a₀ κ h ≥ 0` yields a positive
punctured reciprocal field with weight `≥ κ / |x|^2` everywhere on `ℤ^d \ {0}`. -/
theorem exists_glued_reciprocal_field {d : ℕ}
    {S : Finset (Fin d → ℤ)} (h0S : 0 ∉ S)
    {a₀ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} {κ : ℝ}
    (ha₀Pos : ∀ x y, x ≠ 0 → y ≠ 0 → LatticeAdj x y → 0 < a₀ x y)
    (ha₀Recip : ∀ x y, x ≠ 0 → y ≠ 0 → LatticeAdj x y → a₀ y x = (a₀ x y)⁻¹)
    (hout : ∀ x, x ≠ 0 → x ∉ S → κ / (latticeNormSq x : ℝ) ≤ puncturedLatticeWeight d a₀ x)
    {h : (Fin d → ℤ) → ℝ} (hh_pos : ∀ x ∈ S, 0 < h x)
    (hh_op : ∀ x ∈ S, 0 ≤ coreOperator S a₀ κ h x) :
    ∃ a : (Fin d → ℤ) → (Fin d → ℤ) → ℝ,
      (∀ x y, x ≠ 0 → y ≠ 0 → LatticeAdj x y → 0 < a x y) ∧
      (∀ x y, x ≠ 0 → y ≠ 0 → LatticeAdj x y → a y x = (a x y)⁻¹) ∧
      (∀ x, x ≠ 0 → κ / (latticeNormSq x : ℝ) ≤ puncturedLatticeWeight d a x) := by
  refine ⟨gluedReciprocalField S a₀ h,
    fun x y hx0 hy0 hadj ↦ gluedReciprocalField_pos hh_pos ha₀Pos hx0 hy0 hadj,
    fun x y hx0 hy0 hadj ↦ gluedReciprocalField_recip ha₀Recip hx0 hy0 hadj,
    fun x hx0 ↦ ?_⟩
  by_cases hxS : x ∈ S
  · have hsub := puncturedLatticeWeight_gluedReciprocalField_inside h0S a₀ κ hxS (hh_pos x hxS).ne'
    have hnonneg : 0 ≤ coreOperator S a₀ κ h x / h x := div_nonneg (hh_op x hxS) (hh_pos x hxS).le
    linarith
  · rw [puncturedLatticeWeight_gluedReciprocalField_outside S a₀ h hxS]
    exact hout x hx0 hxS

/-- **Strict finite gluing lemma**: strict version of `exists_glued_reciprocal_field` yielding
strict weight lower bounds `κ / |x|^2 < puncturedLatticeWeight d a x` everywhere on `ℤ^d \ {0}`. -/
theorem exists_glued_reciprocal_field_strict {d : ℕ}
    {S : Finset (Fin d → ℤ)} (h0S : 0 ∉ S)
    {a₀ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} {κ : ℝ}
    (ha₀Pos : ∀ x y, x ≠ 0 → y ≠ 0 → LatticeAdj x y → 0 < a₀ x y)
    (ha₀Recip : ∀ x y, x ≠ 0 → y ≠ 0 → LatticeAdj x y → a₀ y x = (a₀ x y)⁻¹)
    (hout : ∀ x, x ≠ 0 → x ∉ S → κ / (latticeNormSq x : ℝ) < puncturedLatticeWeight d a₀ x)
    {h : (Fin d → ℤ) → ℝ} (hh_pos : ∀ x ∈ S, 0 < h x)
    (hh_op : ∀ x ∈ S, 0 < coreOperator S a₀ κ h x) :
    ∃ a : (Fin d → ℤ) → (Fin d → ℤ) → ℝ,
      (∀ x y, x ≠ 0 → y ≠ 0 → LatticeAdj x y → 0 < a x y) ∧
      (∀ x y, x ≠ 0 → y ≠ 0 → LatticeAdj x y → a y x = (a x y)⁻¹) ∧
      (∀ x, x ≠ 0 → κ / (latticeNormSq x : ℝ) < puncturedLatticeWeight d a x) := by
  refine ⟨gluedReciprocalField S a₀ h,
    fun x y hx0 hy0 hadj ↦ gluedReciprocalField_pos hh_pos ha₀Pos hx0 hy0 hadj,
    fun x y hx0 hy0 hadj ↦ gluedReciprocalField_recip ha₀Recip hx0 hy0 hadj,
    fun x hx0 ↦ ?_⟩
  by_cases hxS : x ∈ S
  · have hsub := puncturedLatticeWeight_gluedReciprocalField_inside h0S a₀ κ hxS (hh_pos x hxS).ne'
    have hpos : 0 < coreOperator S a₀ κ h x / h x := div_pos (hh_op x hxS) (hh_pos x hxS)
    linarith
  · rw [puncturedLatticeWeight_gluedReciprocalField_outside S a₀ h hxS]
    exact hout x hx0 hxS

end Gluing

/-! ### 5. Affine minorant principle -/

section AffineMinorant

/-- **General affine minorant principle**: if `f(t) ≥ α + β * t` for all `t ∈ [0, n]` and
`d * α + n * β ≥ κ / n`, then `∑ j, f (s j) ≥ κ / n` whenever `s j ≥ 0` and
`∑ j, s j = n`. -/
theorem sum_ge_of_affine_minorant_general {d : ℕ} {n α β κ : ℝ} {f : ℝ → ℝ} {s : Fin d → ℝ}
    (hf : ∀ t, 0 ≤ t → t ≤ n → α + β * t ≤ f t)
    (hlin : κ / n ≤ (d : ℝ) * α + n * β)
    (hs_nn : ∀ j : Fin d, 0 ≤ s j) (hs_sum : ∑ j : Fin d, s j = n) :
    κ / n ≤ ∑ j : Fin d, f (s j) := by
  have hsum : ∑ j : Fin d, (α + β * s j) = (d : ℝ) * α + n * β := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hs_sum]
    ring
  refine hlin.trans (hsum ▸ Finset.sum_le_sum fun j _ ↦ ?_)
  have hle : s j ≤ n := hs_sum ▸ Finset.single_le_sum (fun i _ ↦ hs_nn i) (Finset.mem_univ j)
  exact hf (s j) (hs_nn j) hle

/-- **Affine minorant principle** (endpoint specialization): for `n > 0`, if
`f(t) ≥ f(0) + (t / n) (κ / n - d f(0))` for all `t ∈ (0, n]`, then `∑ j, f (s j) ≥ κ / n`
whenever `s j ≥ 0` and `∑ j, s j = n`. -/
theorem sum_ge_of_affine_minorant {d : ℕ} {n κ : ℝ} {f : ℝ → ℝ} {s : Fin d → ℝ}
    (hn : 0 < n)
    (hf : ∀ t, 0 < t → t ≤ n → f 0 + (t / n) * (κ / n - (d : ℝ) * f 0) ≤ f t)
    (hs_nn : ∀ j : Fin d, 0 ≤ s j) (hs_sum : ∑ j : Fin d, s j = n) :
    κ / n ≤ ∑ j : Fin d, f (s j) := by
  refine sum_ge_of_affine_minorant_general (α := f 0) (β := (κ / n - (d : ℝ) * f 0) / n)
    (fun t ht0 htn ↦ ?_) ?_ hs_nn hs_sum
  · rcases eq_or_lt_of_le ht0 with rfl | hpos
    · simp
    · calc
        f 0 + (κ / n - (d : ℝ) * f 0) / n * t = f 0 + (t / n) * (κ / n - (d : ℝ) * f 0) := by
          ring
        _ ≤ f t := hf t hpos htn
  · have hmul : n * ((κ / n - (d : ℝ) * f 0) / n) = κ / n - (d : ℝ) * f 0 :=
      mul_div_cancel₀ _ hn.ne'
    linarith

/-- **Strict affine minorant principle**: for `n > 0` and `d ≥ 1`, if
`f(t) > f(0) + (t / n) (κ / n - d f(0))` for all `t ∈ (0, n]`, then `∑ j, f (s j) > κ / n`
whenever `s j ≥ 0` and `∑ j, s j = n`. -/
theorem sum_gt_of_affine_minorant_strict {d : ℕ} {n κ : ℝ} {f : ℝ → ℝ} {s : Fin d → ℝ}
    (hn : 0 < n) (hd : 1 ≤ d)
    (hf : ∀ t, 0 < t → t ≤ n → f 0 + (t / n) * (κ / n - (d : ℝ) * f 0) < f t)
    (hs_nn : ∀ j : Fin d, 0 ≤ s j) (hs_sum : ∑ j : Fin d, s j = n) :
    κ / n < ∑ j : Fin d, f (s j) := by
  obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ s ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hj₀ : 0 < s j₀ := by
    have hsum_le : n ≤ (d : ℝ) * s j₀ := by
      calc n = ∑ j : Fin d, s j := hs_sum.symm
        _ ≤ ∑ _ : Fin d, s j₀ := Finset.sum_le_sum fun j _ ↦ hj₀_max j (Finset.mem_univ j)
        _ = (d : ℝ) * s j₀ := by simp
    nlinarith [Nat.cast_pos (α := ℝ).mpr hd]
  have hlhs : ∑ j : Fin d, (f 0 + (s j / n) * (κ / n - (d : ℝ) * f 0)) = κ / n := by
    have hdiv : ∑ j : Fin d, s j / n = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, hs_sum, mul_inv_cancel₀ hn.ne']
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_mul, hdiv, one_mul]
    ring
  rw [← hlhs]
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · rcases eq_or_lt_of_le (hs_nn j) with h0 | hpos
    · rw [← h0]; simp
    · have hle : s j ≤ n := hs_sum ▸ Finset.single_le_sum (fun i _ ↦ hs_nn i) (Finset.mem_univ j)
      exact (hf (s j) hpos hle).le
  · have hle : s j₀ ≤ n := hs_sum ▸ Finset.single_le_sum (fun i _ ↦ hs_nn i) (Finset.mem_univ j₀)
    exact hf (s j₀) hj₀ hle

end AffineMinorant

end PaperLib.Lattice
