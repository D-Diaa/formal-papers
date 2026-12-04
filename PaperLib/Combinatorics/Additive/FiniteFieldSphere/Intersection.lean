module

public import PaperLib.Combinatorics.Additive.FiniteFieldSphere.Basic

import PaperLib.Combinatorics.Additive.FiniteFieldSphere.Classification

/-!
# Pairwise Non-Concentric Sphere Intersections over Finite Fields

Exact algebraic evaluation of pairwise intersection cardinalities `|s₁.points ∩ s₂.points|` for
non-concentric affine `Q`-spheres (`s₁.center ≠ s₂.center`) over finite fields of odd
characteristic in every dimension `d ≥ 1`, using hyperbolic splitting, Witt transitivity, and
quadratic Jacobi sums.

## Main definitions

* `PaperLib.FiniteFieldSphere.interDiscriminant`: the intersection discriminant
  `D(t, r₁, r₂) = t ^ 2 + r₁ ^ 2 + r₂ ^ 2 - 2 * (t * r₁ + t * r₂ + r₁ * r₂)` governing
  non-concentric sphere intersections with center norm `t` and radii `r₁, r₂`.

## Main results

* `PaperLib.FiniteFieldSphere.interDiscriminant_eq_sub_sq`,
  `PaperLib.FiniteFieldSphere.interDiscriminant_comm_radii`,
  `PaperLib.FiniteFieldSphere.interDiscriminant_symm_left`,
  `PaperLib.FiniteFieldSphere.interDiscriminant_symm_right`,
  `PaperLib.FiniteFieldSphere.interDiscriminant_zero_radii`, and
  `PaperLib.FiniteFieldSphere.interDiscriminant_self_radii`: algebraic identities, symmetries, and
  specializations of the intersection discriminant.
* `PaperLib.FiniteFieldSphere.quadraticChar_eq_of_interDiscriminant_eq_zero`,
  `PaperLib.FiniteFieldSphere.sum_quadraticChar_sq_sub`, and
  `PaperLib.FiniteFieldSphere.sum_quadraticChar_sq_sub_zero`: quadratic-character equality at
  vanishing discriminant and the quadratic Jacobi sum `∑ z : F, η(z ^ 2 - D)`.
* `PaperLib.FiniteFieldSphere.AffineSphere.card_inter_points_even_of_center_sub_eq_zero`,
  `PaperLib.FiniteFieldSphere.AffineSphere.card_inter_points_even_of_center_sub_ne_zero`, and
  `PaperLib.FiniteFieldSphere.AffineSphere.card_inter_points_even`: exact pairwise intersection
  formulas in all even dimensions `d = 2 * m + 2` (`m ≥ 0`).
* `PaperLib.FiniteFieldSphere.one_le_half_of_center_sub_eq_zero`,
  `PaperLib.FiniteFieldSphere.AffineSphere.card_inter_points_odd_of_center_sub_eq_zero`,
  `PaperLib.FiniteFieldSphere.AffineSphere.card_inter_points_odd_of_center_sub_ne_zero`,
  `PaperLib.FiniteFieldSphere.AffineSphere.card_inter_points_odd`, and
  `PaperLib.FiniteFieldSphere.AffineSphere.card_inter_points_odd_real`: exact pairwise intersection
  formulas in all odd dimensions `d = 2 * m + 1` (`m ≥ 0`), in both `ℤ`-valued and uniform
  `ℝ`-valued `zpow` forms.

## References

* R. Calderbank and W. M. Kantor, *The Geometry of Two-Weight Codes*, Bull. London Math. Soc. 18
  (1986), 97–122.
* D. Hart, A. Iosevich, D. Koh, and M. Rudnev, *Averages over hyperplanes, sum-product theory in
  vector spaces over finite fields and the Erdős–Falconer distance conjecture*, Trans. Amer. Math.
  Soc. 363 (2011), 3255–3275 (published electronically 2010).
* A. Thomason, *Pseudo-Random Graphs*, in *Random Graphs '85*, North-Holland, Amsterdam, 1987,
  pp. 307–331.
* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Graduate Studies in Mathematics 67,
  American Mathematical Society, Providence, RI, 2004.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press, 1996.
* J. W. P. Hirschfeld, *Projective Geometries over Finite Fields*, 2nd ed., Oxford University Press,
  Oxford, 1998.
-/

public section

namespace PaperLib.FiniteFieldSphere

open Finset Matrix

private theorem ringChar_ne_two_of_invertible {R : Type*} [Ring R] [Nontrivial R]
    [Invertible (2 : R)] : ringChar R ≠ 2 := by
  intro h
  have h2 : ((2 : ℕ) : R) = 0 := (ringChar.spec R 2).2 (h ▸ dvd_rfl)
  rw [Nat.cast_ofNat] at h2
  exact (isUnit_of_invertible (2 : R)).ne_zero h2

/-! ### 1. Intersection discriminant -/

section InterDiscriminant

variable {R : Type*} [CommRing R]

/-- Intersection discriminant
`D(t, r₁, r₂) = t ^ 2 + r₁ ^ 2 + r₂ ^ 2 - 2 * (t * r₁ + t * r₂ + r₁ * r₂)`
governing non-concentric sphere intersections with center norm `t` and radii `r₁, r₂`. -/
def interDiscriminant (t r₁ r₂ : R) : R :=
  t ^ 2 + r₁ ^ 2 + r₂ ^ 2 - 2 * (t * r₁ + t * r₂ + r₁ * r₂)

theorem interDiscriminant_def (t r₁ r₂ : R) :
    interDiscriminant t r₁ r₂ =
      t ^ 2 + r₁ ^ 2 + r₂ ^ 2 - 2 * (t * r₁ + t * r₂ + r₁ * r₂) := by rfl

/-- Completed-square expression `D(t, r₁, r₂) = (r₁ - r₂ + t) ^ 2 - 4 * r₁ * t`. -/
theorem interDiscriminant_eq_sub_sq (t r₁ r₂ : R) :
    interDiscriminant t r₁ r₂ = (r₁ - r₂ + t) ^ 2 - 4 * r₁ * t := by
  rw [interDiscriminant_def]; ring

/-- Symmetry of `interDiscriminant` in the two radii `r₁` and `r₂`. -/
theorem interDiscriminant_comm_radii (t r₁ r₂ : R) :
    interDiscriminant t r₁ r₂ = interDiscriminant t r₂ r₁ := by
  simp only [interDiscriminant_def]; ring

/-- Symmetry of `interDiscriminant` in `t` and `r₁`. -/
theorem interDiscriminant_symm_left (t r₁ r₂ : R) :
    interDiscriminant t r₁ r₂ = interDiscriminant r₁ t r₂ := by
  simp only [interDiscriminant_def]; ring

/-- Symmetry of `interDiscriminant` in `t` and `r₂`. -/
theorem interDiscriminant_symm_right (t r₁ r₂ : R) :
    interDiscriminant t r₁ r₂ = interDiscriminant r₂ r₁ t := by
  simp only [interDiscriminant_def]; ring

@[grind =] theorem interDiscriminant_zero_radii (t : R) :
    interDiscriminant t 0 0 = t ^ 2 := by
  simp [interDiscriminant_def]

@[simp, grind =] theorem interDiscriminant_self_radii (t r : R) :
    interDiscriminant t r r = t * (t - 4 * r) := by
  simp only [interDiscriminant_def]; ring

end InterDiscriminant

/-! ### 2. Discriminant character and quadratic Jacobi sum -/

section DiscriminantChar

/-- If `t, r₁, r₂` are nonzero elements of a finite field `F` with `interDiscriminant t r₁ r₂ = 0`,
then `quadraticChar F t = quadraticChar F r₁ ∧ quadraticChar F t = quadraticChar F r₂`. -/
theorem quadraticChar_eq_of_interDiscriminant_eq_zero {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {t r₁ r₂ : F} (ht : t ≠ 0) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (hD : interDiscriminant t r₁ r₂ = 0) :
    quadraticChar F t = quadraticChar F r₁ ∧ quadraticChar F t = quadraticChar F r₂ := by
  by_cases h2 : ringChar F = 2
  · simp [quadraticChar_eq_one_of_char_two h2 ht, quadraticChar_eq_one_of_char_two h2 hr₁,
      quadraticChar_eq_one_of_char_two h2 hr₂]
  have h2ne : (2 : F) ≠ 0 := Ring.two_ne_zero h2
  have eq_of_zero {u v w : F} (hu : u ≠ 0) (hv : v ≠ 0) (h : interDiscriminant u v w = 0) :
      quadraticChar F u = quadraticChar F v := by
    have hsq : ((v - w + u) * (2 : F)⁻¹) ^ 2 = v * u := by
      rw [interDiscriminant_eq_sub_sq, sub_eq_zero] at h
      rw [mul_pow, h]
      field_simp [h2ne]
      ring
    have h1 : quadraticChar F (v * u) = 1 :=
      (quadraticChar_one_iff_isSquare (mul_ne_zero hv hu)).mpr
        ⟨(v - w + u) * (2 : F)⁻¹, by rw [← pow_two, hsq]⟩
    rw [map_mul] at h1
    rcases quadraticChar_dichotomy hu with hu1 | hu1 <;>
      rcases quadraticChar_dichotomy hv with hv1 | hv1 <;>
      simp_all
  refine ⟨eq_of_zero ht hr₁ hD, eq_of_zero (w := r₁) ht hr₂ ?_⟩
  rwa [interDiscriminant_comm_radii] at hD

/-- Quadratic Jacobi sum: over a finite field of odd characteristic, for `D ≠ 0`,
`∑ z : F, quadraticChar F (z ^ 2 - D) = -1`. -/
theorem sum_quadraticChar_sq_sub {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {D : F} (hD : D ≠ 0) :
    ∑ z : F, quadraticChar F (z ^ 2 - D) = -1 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hpt (z : F) :
      1 + quadraticChar F (z ^ 2 - D) = (#{y : F | y ^ 2 = z ^ 2 - D}.toFinset : ℤ) := by
    rw [quadraticChar_card_sqrts hF, add_comm]
  have hsum :
      (Fintype.card F : ℤ) + ∑ z : F, quadraticChar F (z ^ 2 - D) =
        ∑ z : F, (#{y : F | y ^ 2 = z ^ 2 - D}.toFinset : ℤ) := by
    simp_rw [← hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
  have hset :
      (∑ z : F, #{y : F | y ^ 2 = z ^ 2 - D}.toFinset) =
        (#{p : F × F | (p.1 - p.2) * (p.1 + p.2) = D} : ℕ) := by
    have hfib :
        #{p : F × F | (p.1 - p.2) * (p.1 + p.2) = D} =
          ∑ z : F, (#{y : F | (z - y) * (z + y) = D} : ℕ) := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [← Finset.card_filter]
    rw [hfib]
    refine Finset.sum_congr rfl fun z _ ↦ congrArg Finset.card ?_
    ext y
    simp only [Set.toFinset_ofPred, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
  have hbij : #{p : F × F | (p.1 - p.2) * (p.1 + p.2) = D} = Fintype.card Fˣ := by
    refine Finset.card_bij (fun p hp ↦ Units.mk0 (p.1 - p.2) fun h0 ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, h0, zero_mul] at hp
        exact hD hp.symm) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Units.val heq
      have hne : p₂.1 - p₂.2 ≠ 0 := by
        intro h0
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, h0, zero_mul] at hp₂
        exact hD hp₂.symm
      have hp1_eq := (Finset.mem_filter.mp hp₁).2
      have hp2_eq := (Finset.mem_filter.mp hp₂).2
      have h2eq : p₁.1 + p₁.2 = p₂.1 + p₂.2 := by
        apply mul_left_cancel₀ hne
        rw [← h1, hp1_eq, h1, hp2_eq]
      have hf : p₁.1 = p₂.1 := by
        apply mul_left_cancel₀ h2
        linear_combination h1 + h2eq
      have hs : p₁.2 = p₂.2 := by
        apply mul_left_cancel₀ h2
        linear_combination h2eq - h1
      exact Prod.ext hf hs
    · intro u _
      refine ⟨(((u : F) + D * (u : F)⁻¹) * (2 : F)⁻¹, (D * (u : F)⁻¹ - (u : F)) * (2 : F)⁻¹),
        ?_, Units.ext ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hu : (u : F) ≠ 0 := u.ne_zero
        field_simp [h2, hu]
        ring
      · simp only [Units.val_mk0]
        field_simp [h2]
        ring
  have hcard_units : (Fintype.card Fˣ : ℤ) = (Fintype.card F : ℤ) - 1 := by
    rw [Fintype.card_units]; exact Nat.cast_sub Fintype.card_pos
  have :
      (Fintype.card F : ℤ) + ∑ z : F, quadraticChar F (z ^ 2 - D) = (Fintype.card F : ℤ) - 1 := by
    rw [hsum, ← Nat.cast_sum, hset, hbij, hcard_units]
  linarith

/-- At `D = 0`, `∑ z : F, quadraticChar F (z ^ 2 - 0) = |F| - 1`. -/
theorem sum_quadraticChar_sq_sub_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    ∑ z : F, quadraticChar F (z ^ 2 - 0) = (Fintype.card F : ℤ) - 1 := by
  have hpt (z : F) : quadraticChar F (z ^ 2 - 0) = if z = 0 then 0 else 1 := by
    rw [sub_zero]
    by_cases hz : z = 0
    · subst hz; simp
    · simp [hz, quadraticChar_sq_one' hz]
  simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  have hcard : (Finset.univ.filter (fun z : F ↦ ¬z = 0)).card = Fintype.card F - 1 := by
    have h := (Finset.univ : Finset F).card_filter_add_card_filter_not (fun z : F ↦ z = 0)
    have heq : (Finset.univ.filter (fun z : F ↦ z = 0)).card = 1 := by
      rw [Finset.filter_eq', ite_eq_left (Finset.mem_univ 0), Finset.card_singleton]
    rw [heq, Finset.card_univ] at h; omega
  rw [hcard, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

end DiscriminantChar

/-! ### 3. General hyperbolic-splitting intersection reduction (`d ≥ 3`) -/

section HyperbolicReduction

private theorem card_inter_points_prod_hyperbolic {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (Q' : _root_.QuadraticForm F (Fin n → F)) (r₁ r₂ t : F) :
    let Qfull := (stdHyperbolicForm F).prod Q'
    let s₁ : AffineSphere Qfull := ⟨0, r₁⟩
    let s₂ : AffineSphere Qfull := ⟨(![1, t], 0), r₂⟩
    (s₁.points ∩ s₂.points).card =
      ∑ x : F, #{y : Fin n → F | Q' y = t * x ^ 2 - (r₁ - r₂ + t) * x + r₁} := by
  intro Qfull s₁ s₂
  have hlin (x : (Fin 2 → F) × (Fin n → F)) :
      (x ∈ s₁.points ∩ s₂.points) ↔
        x.1 1 = r₁ - r₂ + t - t * x.1 0 ∧
          Q' x.2 = t * x.1 0 ^ 2 - (r₁ - r₂ + t) * x.1 0 + r₁ := by
    simp only [Finset.mem_inter, AffineSphere.mem_points_iff, AffineSphere.mem_iff, s₁, s₂, Qfull,
      QuadraticMap.prod_apply, sub_zero, Prod.fst_sub, Prod.snd_sub, stdHyperbolicForm_apply,
      Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · intro ⟨h1, h2⟩
      have hx1 : x.1 1 = r₁ - r₂ + t - t * x.1 0 := by linear_combination h1 - h2
      have hq : Q' x.2 = t * x.1 0 ^ 2 - (r₁ - r₂ + t) * x.1 0 + r₁ := by
        rw [hx1] at h1; linear_combination h1
      exact ⟨hx1, hq⟩
    · intro ⟨hx1, hq⟩
      exact ⟨by rw [hx1, hq]; ring, by rw [hx1, hq]; ring⟩
  have hsigma : (s₁.points ∩ s₂.points).card =
      (Finset.univ.sigma fun x₀ : F ↦
        Finset.univ.filter fun y : Fin n → F ↦
          Q' y = t * x₀ ^ 2 - (r₁ - r₂ + t) * x₀ + r₁).card := by
    refine Finset.card_bij (fun x _ ↦ ⟨x.1 0, x.2⟩) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ((hlin x).mp hx).2
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := ((hlin x₁).mp hx₁).1
      have h2 := ((hlin x₂).mp hx₂).1
      have hf0 : x₁.1 0 = x₂.1 0 := congrArg Sigma.fst heq
      have hsnd : x₁.2 = x₂.2 := by simpa [hf0] using (Sigma.ext_iff.mp heq).2
      have h11 : x₁.1 1 = x₂.1 1 := by rw [h1, h2, hf0]
      refine Prod.ext ?_ hsnd
      ext i; fin_cases i
      · exact hf0
      · exact h11
    · rintro ⟨x₀, y⟩ hy
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hy
      exact ⟨(![x₀, r₁ - r₂ + t - t * x₀], y), (hlin _).mpr ⟨rfl, hy⟩, rfl⟩
  rw [hsigma, Finset.card_sigma]

private theorem card_inter_points_of_d_ge_three {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Invertible (2 : F)] {d : ℕ} (hd : 3 ≤ d)
    {Q : _root_.QuadraticForm F (Fin d → F)} (hQ : Q.Nondegenerate)
    {s₁ s₂ : AffineSphere Q} (hs : s₁.center ≠ s₂.center) :
    ∃ Q' : _root_.QuadraticForm F (Fin (d - 2) → F),
      Q'.Nondegenerate ∧
        quadraticChar F Q'.discr' = quadraticChar F (-Q.discr') ∧
        (s₁.points ∩ s₂.points).card =
          ∑ x : F, #{y : Fin (d - 2) → F |
            Q' y = Q (s₂.center - s₁.center) * x ^ 2 -
              (s₁.radius - s₂.radius + Q (s₂.center - s₁.center)) * x + s₁.radius} := by
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_invertible
  obtain ⟨Q', hQ', ⟨e⟩, hdiscr⟩ := exists_equivalent_stdHyperbolicForm_prod hd hQ
  refine ⟨Q', hQ', hdiscr, ?_⟩
  let Qfull := (stdHyperbolicForm F).prod Q'
  have hQfull : Qfull.Nondegenerate := nondegenerate_stdHyperbolicForm.prod hQ'
  set t : F := Q (s₂.center - s₁.center)
  let s₁' : AffineSphere Qfull := s₁.mapIsometry e
  let s₂' : AffineSphere Qfull := s₂.mapIsometry e
  have hs' : s₁'.center ≠ s₂'.center := fun h ↦ by
    simp only [s₁', s₂', AffineSphere.mapIsometry_center] at h
    exact hs (e.injective h)
  have ht' : Qfull (s₂'.center - s₁'.center) = t := by
    simp only [s₁', s₂', AffineSphere.mapIsometry_center]
    rw [← map_sub e, e.map_app]
  let p₁ : AffineSphere Qfull := ⟨0, s₁.radius⟩
  let p₂ : AffineSphere Qfull := ⟨(![1, t], 0), s₂.radius⟩
  have hp_ne : p₁.center ≠ p₂.center := fun h ↦ by
    have h0 := congrFun (congrArg Prod.fst h) 0
    simp only [p₁, p₂, Prod.fst_zero, Pi.zero_apply, Matrix.cons_val_zero] at h0
    exact zero_ne_one h0
  have hpt : Qfull (p₂.center - p₁.center) = t := by
    simp [Qfull, p₁, p₂, QuadraticMap.prod_apply, stdHyperbolicForm_apply]
  have heq1 : (s₁.points ∩ s₂.points).card = (s₁'.points ∩ s₂'.points).card :=
    (AffineSphere.card_inter_points_mapIsometry e s₁ s₂).symm
  have heq2 : (s₁'.points ∩ s₂'.points).card = (p₁.points ∩ p₂.points).card :=
    AffineSphere.card_inter_points_eq_of_center_sub_ne_zero hF hQfull hs' hp_ne
      (AffineSphere.mapIsometry_radius e s₁) (AffineSphere.mapIsometry_radius e s₂)
      (ht'.trans hpt.symm)
  rw [heq1, heq2]
  exact card_inter_points_prod_hyperbolic Q' s₁.radius s₂.radius t

end HyperbolicReduction

/-! ### 4. Even-dimensional non-concentric sphere intersections -/

section EvenIntersections

private theorem sum_card_filter_affine_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (Q' : _root_.QuadraticForm F (Fin n → F)) {a : F} (ha : a ≠ 0) (r : F) :
    (∑ x : F, (#{y : Fin n → F | Q' y = a * x + r} : ℤ)) = (Fintype.card F : ℤ) ^ n := by
  have hlin_bij : Function.Bijective (fun x : F ↦ a * x + r) :=
    ⟨fun x₁ x₂ h ↦ mul_left_cancel₀ ha (add_right_cancel h),
      fun c ↦ ⟨a⁻¹ * (c - r), by
        dsimp only; rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, sub_add_cancel]⟩⟩
  have hsum_f :
      (∑ x : F, (#{y : Fin n → F | Q' y = a * x + r} : ℤ)) =
        ∑ c : F, (#{y : Fin n → F | Q' y = c} : ℤ) :=
    Fintype.sum_bijective (fun x : F ↦ a * x + r) hlin_bij _ _ fun _ ↦ rfl
  have hfib : (∑ c : F, #{y : Fin n → F | Q' y = c}) = Fintype.card (Fin n → F) := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun y : Fin n → F ↦ Q' y)
      (s := Finset.univ) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _,
      Finset.card_univ]
  rw [hsum_f, ← Nat.cast_sum, hfib, Fintype.card_fun, Fintype.card_fin]
  push_cast; rfl

private theorem card_inter_points_two_of_center_sub_eq_zero {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Invertible (2 : F)] {Q : _root_.QuadraticForm F (Fin 2 → F)}
    (hQ : Q.Nondegenerate) {s₁ s₂ : AffineSphere Q} (hs : s₁.center ≠ s₂.center)
    (ht : Q (s₂.center - s₁.center) = 0) :
    ((s₁.points ∩ s₂.points).card : ℤ) =
      1 + if s₁.radius = s₂.radius then
        quadraticChar F (-Q.discr') *
          if s₁.radius = 0 then (Fintype.card F : ℤ) - 1 else -1
      else 0 := by
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_invertible
  have hiso : ¬Q.Anisotropic := fun ha ↦
    sub_ne_zero.mpr hs.symm (ha _ ht)
  have hdiscr : quadraticChar F (-Q.discr') = 1 :=
    quadraticChar_neg_discr'_eq_one_of_not_anisotropic hQ hiso
  obtain ⟨e⟩ := equivalent_stdHyperbolicForm_of_not_anisotropic hF hQ hiso
  let s₁' : AffineSphere (stdHyperbolicForm F) := s₁.mapIsometry e
  let s₂' : AffineSphere (stdHyperbolicForm F) := s₂.mapIsometry e
  have hs' : s₁'.center ≠ s₂'.center := fun h ↦ by
    simp only [s₁', s₂', AffineSphere.mapIsometry_center] at h
    exact hs (e.injective h)
  have ht' : stdHyperbolicForm F (s₂'.center - s₁'.center) = 0 := by
    simp only [s₁', s₂', AffineSphere.mapIsometry_center]
    rw [← map_sub e, e.map_app]; exact ht
  let p₁ : AffineSphere (stdHyperbolicForm F) := ⟨0, s₁.radius⟩
  let p₂ : AffineSphere (stdHyperbolicForm F) := ⟨![1, 0], s₂.radius⟩
  have hp_ne : p₁.center ≠ p₂.center := fun h ↦ by
    have h0 := congrFun h 0
    simp only [p₁, p₂, Pi.zero_apply, Matrix.cons_val_zero] at h0
    exact zero_ne_one h0
  have hpt : stdHyperbolicForm F (p₂.center - p₁.center) = 0 := by
    simp [p₁, p₂, stdHyperbolicForm_apply]
  have heq1 : (s₁.points ∩ s₂.points).card = (s₁'.points ∩ s₂'.points).card :=
    (AffineSphere.card_inter_points_mapIsometry e s₁ s₂).symm
  have heq2 : (s₁'.points ∩ s₂'.points).card = (p₁.points ∩ p₂.points).card :=
    AffineSphere.card_inter_points_eq_of_center_sub_ne_zero hF nondegenerate_stdHyperbolicForm
      hs' hp_ne (AffineSphere.mapIsometry_radius e s₁) (AffineSphere.mapIsometry_radius e s₂)
      (ht'.trans hpt.symm)
  rw [heq1, heq2, hdiscr, one_mul]
  have hmem (x : Fin 2 → F) :
      x ∈ p₁.points ∩ p₂.points ↔ x 1 = s₁.radius - s₂.radius ∧ x 0 * (s₁.radius - s₂.radius) =
        s₁.radius := by
    simp only [Finset.mem_inter, AffineSphere.mem_points_iff, AffineSphere.mem_iff, p₁, p₂,
      sub_zero, stdHyperbolicForm_apply, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · intro ⟨h1, h2⟩
      have hx1 : x 1 = s₁.radius - s₂.radius := by linear_combination h1 - h2
      refine ⟨hx1, ?_⟩
      rw [← hx1]; exact h1
    · intro ⟨hx1, hx0⟩
      exact ⟨by rw [hx1]; exact hx0, by rw [hx1]; linear_combination hx0⟩
  by_cases hr : s₁.radius = s₂.radius
  · simp only [hr, ↓reduceIte]
    by_cases hr0 : s₂.radius = 0
    · simp only [hr0, ↓reduceIte]
      have hcard : (p₁.points ∩ p₂.points).card = Fintype.card F := by
        refine Finset.card_bij (fun x _ ↦ x 0) (fun _ _ ↦ Finset.mem_univ _)
          (fun x₁ hx₁ x₂ hx₂ hx ↦ ?_) (fun a _ ↦ ⟨![a, 0], ?_, rfl⟩)
        · have h1 := (hmem x₁).mp hx₁
          have h2 := (hmem x₂).mp hx₂
          rw [hr, hr0, sub_self] at h1 h2
          ext i; fin_cases i <;> [exact hx; exact h1.1.trans h2.1.symm]
        · rw [hmem]; simp [hr, hr0]
      rw [hcard]; ring
    · simp only [hr0, ↓reduceIte]
      have hemp : p₁.points ∩ p₂.points = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have h := (hmem x).mp hx
        rw [hr, sub_self, mul_zero] at h
        exact hr0 h.2.symm
      rw [hemp, Finset.card_empty]; norm_num
  · simp only [hr, ↓reduceIte, add_zero]
    have hsub_ne : s₁.radius - s₂.radius ≠ 0 := sub_ne_zero.mpr hr
    have hcard : (p₁.points ∩ p₂.points).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨![s₁.radius / (s₁.radius - s₂.radius), s₁.radius - s₂.radius], ?_⟩
      ext x
      simp only [Finset.mem_singleton]
      rw [hmem x]
      constructor
      · intro ⟨hx1, hx0⟩
        ext i; fin_cases i
        · exact (eq_div_iff hsub_ne).mpr hx0
        · exact hx1
      · intro h; subst h
        simp [div_mul_cancel₀ _ hsub_ne]
    rw [hcard]; norm_num

private theorem card_inter_points_two_of_center_sub_ne_zero {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Invertible (2 : F)] {Q : _root_.QuadraticForm F (Fin 2 → F)}
    (hQ : Q.Nondegenerate) {s₁ s₂ : AffineSphere Q}
    (ht : Q (s₂.center - s₁.center) ≠ 0) :
    ((s₁.points ∩ s₂.points).card : ℤ) =
      1 + quadraticChar F (-Q.discr') *
        quadraticChar F (interDiscriminant (Q (s₂.center - s₁.center)) s₁.radius s₂.radius) := by
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_invertible
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  set y : Fin 2 → F := s₂.center - s₁.center
  set t : F := Q y
  have ht0 : t ≠ 0 := ht
  have hy0 : y ≠ 0 := fun h0 ↦ ht0 (by simp [t, h0])
  obtain ⟨z, hz⟩ : ∃ z : Fin 2 → F, ¬ ∃ a : F, z = a • y := by
    by_contra hnot
    push Not at hnot
    have hle : (⊤ : Submodule F (Fin 2 → F)) ≤ Submodule.span F {y} := fun v _ ↦ by
      obtain ⟨a, ha⟩ := hnot v
      exact ha ▸ Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton y))
    have hrank := Submodule.finrank_mono hle
    rw [finrank_top, Module.finrank_fin_fun] at hrank
    have hspan : Module.finrank F (Submodule.span F {y}) ≤ 1 := finrank_span_singleton hy0 |>.le
    omega
  let w : Fin 2 → F := z - (QuadraticMap.polar Q y z / (2 * t)) • y
  have hpol_yw : QuadraticMap.polar Q y w = 0 := by
    rw [QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right, smul_eq_mul,
      QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat]
    change QuadraticMap.polar Q y z - QuadraticMap.polar Q y z / (2 * t) * (2 * t) = 0
    field_simp [h2, ht0]
    ring
  let f : (Fin 2 → F) →ₗ[F] (Fin 2 → F) :=
    { toFun := fun u ↦ u 0 • y + u 1 • w
      map_add' := fun u₁ u₂ ↦ by simp only [Pi.add_apply]; module
      map_smul' := fun c u ↦ by simp only [Pi.smul_apply, RingHom.id_apply]; module }
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hu_app : u 0 • y + u 1 • w = 0 := hu
    have hu0' : u 1 = 0 := by
      by_contra hu1
      have hz_eq : z = ((QuadraticMap.polar Q y z / (2 * t)) - u 0 / u 1) • y := by
        have h1 : u 1 • z = (u 1 * (QuadraticMap.polar Q y z / (2 * t)) - u 0) • y := by
          calc u 1 • z
              = (u 0 • y + u 1 • w) - u 0 • y +
                  (u 1 * (QuadraticMap.polar Q y z / (2 * t))) • y := by
                dsimp only [w]; module
            _ = (u 1 * (QuadraticMap.polar Q y z / (2 * t)) - u 0) • y := by
                rw [hu_app]; module
        calc z = (u 1)⁻¹ • (u 1 • z) := by rw [smul_smul, inv_mul_cancel₀ hu1, one_smul]
          _ = ((u 1)⁻¹ * (u 1 * (QuadraticMap.polar Q y z / (2 * t)) - u 0)) • y := by
                rw [h1, smul_smul]
          _ = ((QuadraticMap.polar Q y z / (2 * t)) - u 0 / u 1) • y := by
                congr 1; field_simp [hu1]
      exact hz ⟨_, hz_eq⟩
    have hu0 : u 0 = 0 := by
      rw [hu0', zero_smul, add_zero] at hu_app
      exact (smul_eq_zero.mp hu_app).resolve_right hy0
    ext i; fin_cases i <;> [exact hu0; exact hu0']
  have hf_bij : Function.Bijective f :=
    ⟨hf_inj, LinearMap.surjective_of_injective hf_inj⟩
  let eL : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F) := LinearEquiv.ofBijective f hf_bij
  let b : F := Q w
  have hb0 : b ≠ 0 := by
    intro hbw
    have hrad : w ∈ Q.radical := by
      have hQw : Q w = 0 := hbw
      rw [QuadraticMap.mem_radical_iff']
      refine ⟨hQw, fun v ↦ ?_⟩
      obtain ⟨u, rfl⟩ := hf_bij.2 v
      change Q (w + (u 0 • y + u 1 • w)) = Q (u 0 • y + u 1 • w)
      rw [QuadraticMap.map_add Q, hQw, zero_add, QuadraticMap.polar_add_right,
        QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_right, QuadraticMap.polar_self,
        QuadraticMap.polar_comm Q w y, hpol_yw, smul_eq_mul, smul_eq_mul, hQw]
      ring
    rw [hQ.radical_eq_bot, Submodule.mem_bot] at hrad
    have hw_eq : z = (QuadraticMap.polar Q y z / (2 * t)) • y := sub_eq_zero.mp hrad
    exact hz ⟨_, hw_eq⟩
  have hQ_comp : Q.comp eL.toLinearMap = QuadraticMap.weightedSumSquares F ![t, b] := by
    ext u
    rw [QuadraticMap.comp_apply, QuadraticMap.weightedSumSquares_fin_two_apply]
    change Q (u 0 • y + u 1 • w) = t * (u 0 * u 0) + b * (u 1 * u 1)
    rw [QuadraticMap.map_add Q, Q.map_smul, Q.map_smul, QuadraticMap.polar_smul_left,
      QuadraticMap.polar_smul_right, hpol_yw]
    simp only [t, b, smul_eq_mul]; ring
  have hdiscr_eq : quadraticChar F Q.discr' = quadraticChar F (t * b) := by
    have hdet : eL.toLinearMap.toMatrix'.det ≠ 0 := by
      rw [LinearMap.det_toMatrix', ← LinearEquiv.coe_det]
      exact (LinearEquiv.det eL).ne_zero
    have hd := congrArg _root_.QuadraticForm.discr' hQ_comp
    rw [_root_.QuadraticForm.discr'_comp, _root_.QuadraticForm.discr'_weightedSumSquares,
      ← _root_.sq] at hd
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hd
    rw [← hd, map_mul, quadraticChar_sq_one' hdet, one_mul]
  have hbij : (s₁.points ∩ s₂.points).card =
      #{u : Fin 2 → F | t * u 0 ^ 2 + b * u 1 ^ 2 = s₁.radius ∧
        t * (u 0 - 1) ^ 2 + b * u 1 ^ 2 = s₂.radius} := by
    have hshift : (s₁.points ∩ s₂.points).card =
        #{v : Fin 2 → F | Q v = s₁.radius ∧ Q (v - y) = s₂.radius} := by
      refine Finset.card_equiv (Equiv.subRight s₁.center) fun x ↦ ?_
      simp only [Finset.mem_inter, AffineSphere.mem_points_iff, AffineSphere.mem_iff,
        Finset.mem_filter, Finset.mem_univ, true_and, Equiv.subRight_apply,
        show x - s₂.center = x - s₁.center - y by simp only [y]; abel]
    rw [hshift]
    refine (Finset.card_equiv eL.toEquiv fun u ↦ ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearEquiv.coe_toEquiv]
    have hQu : Q (eL u) = t * u 0 ^ 2 + b * u 1 ^ 2 := by
      have h := congrArg (fun q : _root_.QuadraticForm F (Fin 2 → F) ↦ q u) hQ_comp
      rw [QuadraticMap.comp_apply, QuadraticMap.weightedSumSquares_fin_two_apply] at h
      linear_combination h
    have hy_eq : eL ![1, 0] = y := by
      change (1 : F) • y + (0 : F) • w = y; simp
    have hQu1 : Q (eL u - y) = t * (u 0 - 1) ^ 2 + b * u 1 ^ 2 := by
      rw [← hy_eq, ← map_sub eL]
      have h := congrArg (fun q : _root_.QuadraticForm F (Fin 2 → F) ↦ q (u - ![1, 0])) hQ_comp
      rw [QuadraticMap.comp_apply, QuadraticMap.weightedSumSquares_fin_two_apply] at h
      simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
      linear_combination h
    rw [hQu, hQu1]
  have hu0_val : #{u : Fin 2 → F | t * u 0 ^ 2 + b * u 1 ^ 2 = s₁.radius ∧
        t * (u 0 - 1) ^ 2 + b * u 1 ^ 2 = s₂.radius} =
      #{v : F | (2 * t * b * v) ^ 2 = -(t * b) * interDiscriminant t s₁.radius s₂.radius} := by
    let u₀ : F := (s₁.radius - s₂.radius + t) * (2 * t)⁻¹
    have h2tu₀ : 2 * t * u₀ = s₁.radius - s₂.radius + t := by
      dsimp only [u₀]; field_simp [h2, ht0]
    have hquad_id (v : F) :
        4 * t ^ 2 * b * (t * u₀ ^ 2 + b * v ^ 2 - s₁.radius) =
          (2 * t * b * v) ^ 2 + t * b * interDiscriminant t s₁.radius s₂.radius := by
      rw [interDiscriminant_eq_sub_sq, ← h2tu₀]; ring
    have hquad_id2 (v : F) :
        4 * t ^ 2 * b * (t * (u₀ - 1) ^ 2 + b * v ^ 2 - s₂.radius) =
          (2 * t * b * v) ^ 2 + t * b * interDiscriminant t s₁.radius s₂.radius := by
      have h1 : 4 * t ^ 2 * b * (t * (u₀ - 1) ^ 2 + b * v ^ 2 - s₂.radius) =
          (2 * t * b * v) ^ 2 + t * b * ((2 * t * u₀ - 2 * t) ^ 2 - 4 * s₂.radius * t) := by
        ring
      rw [h1, h2tu₀, interDiscriminant_eq_sub_sq]
      ring
    have h4tb : 4 * t ^ 2 * b ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2)
        (pow_ne_zero 2 ht0)) hb0
    refine Finset.card_bij (fun u _ ↦ u 1) (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ hv ↦ ?_)
      (fun v hv ↦ ⟨![u₀, v], ?_, rfl⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have hu0 : u 0 = u₀ := by
        apply mul_left_cancel₀ (mul_ne_zero h2 ht0)
        rw [h2tu₀]; linear_combination hu.1 - hu.2
      have hsub0 : t * u₀ ^ 2 + b * u 1 ^ 2 - s₁.radius = 0 := by
        rw [← hu0]; linear_combination hu.1
      have hid := hquad_id (u 1)
      rw [hsub0, mul_zero] at hid
      linear_combination -hid
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
      have hu01 : u₁ 0 = u₀ := by
        apply mul_left_cancel₀ (mul_ne_zero h2 ht0)
        rw [h2tu₀]; linear_combination hu₁.1 - hu₁.2
      have hu02 : u₂ 0 = u₀ := by
        apply mul_left_cancel₀ (mul_ne_zero h2 ht0)
        rw [h2tu₀]; linear_combination hu₂.1 - hu₂.2
      ext i; fin_cases i <;> [exact hu01.trans hu02.symm; exact hv]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      constructor
      · apply sub_eq_zero.mp
        apply mul_left_cancel₀ h4tb
        rw [mul_zero]
        change 4 * t ^ 2 * b * (t * u₀ ^ 2 + b * v ^ 2 - s₁.radius) = 0
        rw [hquad_id v]; linear_combination hv
      · apply sub_eq_zero.mp
        apply mul_left_cancel₀ h4tb
        rw [mul_zero]
        change 4 * t ^ 2 * b * (t * (u₀ - 1) ^ 2 + b * v ^ 2 - s₂.radius) = 0
        rw [hquad_id2 v]; linear_combination hv
  have hcard_sq :
      (#{v : F | (2 * t * b * v) ^ 2 = -(t * b) * interDiscriminant t s₁.radius s₂.radius} : ℤ) =
        1 + quadraticChar F (-(t * b) * interDiscriminant t s₁.radius s₂.radius) := by
    have hne : 2 * t * b ≠ 0 := mul_ne_zero (mul_ne_zero h2 ht0) hb0
    have heq : #{v : F | (2 * t * b * v) ^ 2 = -(t * b) * interDiscriminant t s₁.radius s₂.radius} =
        #{z : F | z ^ 2 = -(t * b) * interDiscriminant t s₁.radius s₂.radius}.toFinset := by
      refine Finset.card_bij (fun v _ ↦ 2 * t * b * v) (fun v hv ↦ ?_)
        (fun _ _ _ _ h ↦ mul_left_cancel₀ hne h) (fun z hz ↦ ⟨(2 * t * b)⁻¹ * z, ?_, ?_⟩)
      · simpa using (Finset.mem_filter.mp hv).2
      · simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        calc (2 * t * b * ((2 * t * b)⁻¹ * z)) ^ 2 = z ^ 2 := by
              rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
          _ = -(t * b) * interDiscriminant t s₁.radius s₂.radius := hz
      · rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    rw [heq, quadraticChar_card_sqrts hF, add_comm]
  rw [hbij, hu0_val, hcard_sq, map_mul, show -(t * b) = -1 * (t * b) by ring, map_mul, ← hdiscr_eq,
    ← map_mul, neg_one_mul]

/-- **Even-dimensional non-concentric sphere intersection (`t = 0`)**: in even dimension
`d = 2 * m + 2`, for `s₁.center ≠ s₂.center` with `Q (s₂.center - s₁.center) = 0`,
`|s₁ ∩ s₂| = q ^ (2 * m)` when `r₁ ≠ r₂`, and
`q ^ (2 * m) + η((-1) ^ (m + 1) * det Q) * q ^ m * ν(r₁)` when `r₁ = r₂`. -/
theorem AffineSphere.card_inter_points_even_of_center_sub_eq_zero {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Invertible (2 : F)] {d m : ℕ}
    {Q : _root_.QuadraticForm F (Fin d → F)} (hQ : Q.Nondegenerate) (hd : d = 2 * m + 2)
    {s₁ s₂ : AffineSphere Q} (hs : s₁.center ≠ s₂.center)
    (ht : Q (s₂.center - s₁.center) = 0) :
    ((s₁.points ∩ s₂.points).card : ℤ) =
      (Fintype.card F : ℤ) ^ (2 * m) +
        if s₁.radius = s₂.radius then
          quadraticChar F ((-1) ^ (m + 1) * Q.discr') * (Fintype.card F : ℤ) ^ m *
            if s₁.radius = 0 then (Fintype.card F : ℤ) - 1 else -1
        else 0 := by
  cases m with
  | zero =>
    subst hd
    rw [show (-1 : F) ^ (0 + 1) * Q.discr' = -Q.discr' by ring]
    simpa only [mul_zero, pow_zero, mul_one] using
      card_inter_points_two_of_center_sub_eq_zero hQ hs ht
  | succ m' =>
    have hd3 : 3 ≤ d := by omega
    obtain ⟨Q', hQ', hdiscr', hcard⟩ := card_inter_points_of_d_ge_three hd3 hQ hs
    have hd' : d - 2 = 2 * m' + 2 := by omega
    rw [hcard, ht]
    simp only [zero_mul, add_zero, zero_sub]
    by_cases hr : s₁.radius = s₂.radius
    · simp only [hr, sub_self, zero_mul, neg_zero, zero_add, ↓reduceIte]
      have hconst :
          (#{y : Fin (d - 2) → F | Q' y = s₂.radius} : ℤ) =
            (Fintype.card F : ℤ) ^ (2 * m' + 1) +
              quadraticChar F ((-1) ^ (m' + 1) * Q'.discr') * (Fintype.card F : ℤ) ^ m' *
                if s₂.radius = 0 then (Fintype.card F : ℤ) - 1 else -1 :=
        card_filter_eq_of_even Q' hQ' hd' s₂.radius
      rw [Nat.cast_sum]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hchar : quadraticChar F ((-1) ^ (m' + 1) * Q'.discr') =
          quadraticChar F ((-1) ^ (m' + 1 + 1) * Q.discr') := by
        rw [map_mul, hdiscr', ← map_mul]
        congr 1; ring
      rw [hchar, show 2 * (m' + 1) = 2 * m' + 1 + 1 by ring, pow_succ (Fintype.card F : ℤ),
        pow_succ (Fintype.card F : ℤ) m']
      ring
    · simp only [hr, ↓reduceIte, add_zero]
      simp_rw [← neg_mul]
      rw [Nat.cast_sum, sum_card_filter_affine_eq Q' (neg_ne_zero.mpr (sub_ne_zero.mpr hr))
        s₁.radius, hd']
      ring

/-- **Even-dimensional non-concentric sphere intersection (`t ≠ 0`)**: in even dimension
`d = 2 * m + 2`, for `s₁.center ≠ s₂.center` with `t = Q (s₂.center - s₁.center) ≠ 0`,
`|s₁ ∩ s₂| = q ^ (2 * m) + η((-1) ^ (m + 1) * det Q) * η(D(t, r₁, r₂)) * q ^ m`. -/
theorem AffineSphere.card_inter_points_even_of_center_sub_ne_zero {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Invertible (2 : F)] {d m : ℕ}
    {Q : _root_.QuadraticForm F (Fin d → F)} (hQ : Q.Nondegenerate) (hd : d = 2 * m + 2)
    {s₁ s₂ : AffineSphere Q} (hs : s₁.center ≠ s₂.center)
    (ht : Q (s₂.center - s₁.center) ≠ 0) :
    ((s₁.points ∩ s₂.points).card : ℤ) =
      (Fintype.card F : ℤ) ^ (2 * m) +
        quadraticChar F ((-1) ^ (m + 1) * Q.discr') *
          quadraticChar F (interDiscriminant (Q (s₂.center - s₁.center)) s₁.radius s₂.radius) *
          (Fintype.card F : ℤ) ^ m := by
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_invertible
  cases m with
  | zero =>
    subst hd
    rw [show (-1 : F) ^ (0 + 1) * Q.discr' = -Q.discr' by ring]
    simpa only [mul_zero, pow_zero, mul_one, zero_add, pow_one] using
      card_inter_points_two_of_center_sub_ne_zero hQ ht
  | succ m' =>
    have hd3 : 3 ≤ d := by omega
    obtain ⟨Q', hQ', hdiscr', hcard⟩ := card_inter_points_of_d_ge_three hd3 hQ hs
    have hd' : d - 2 = 2 * m' + 2 := by omega
    set t : F := Q (s₂.center - s₁.center)
    set r₁ : F := s₁.radius
    set r₂ : F := s₂.radius
    set D : F := interDiscriminant t r₁ r₂
    have hquad (x : F) :
        (#{y : Fin (d - 2) → F | Q' y = t * x ^ 2 - (r₁ - r₂ + t) * x + r₁} : ℤ) =
          (Fintype.card F : ℤ) ^ (2 * m' + 1) +
            quadraticChar F ((-1) ^ (m' + 1) * Q'.discr') * (Fintype.card F : ℤ) ^ m' *
              if t * x ^ 2 - (r₁ - r₂ + t) * x + r₁ = 0 then (Fintype.card F : ℤ) - 1 else -1 :=
      card_filter_eq_of_even Q' hQ' hd' _
    rw [hcard, Nat.cast_sum]
    simp_rw [hquad, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    have h2ne : (2 : F) ≠ 0 := Ring.two_ne_zero hF
    have h4t : 4 * t ≠ 0 :=
      mul_ne_zero (by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2ne h2ne) ht
    have hroot_card :
        (∑ x : F, if t * x ^ 2 - (r₁ - r₂ + t) * x + r₁ = 0 then (Fintype.card F : ℤ) - 1 else -1) =
          (Fintype.card F : ℤ) * quadraticChar F D := by
      have hite (x : F) :
          (if t * x ^ 2 - (r₁ - r₂ + t) * x + r₁ = 0 then (Fintype.card F : ℤ) - 1 else -1) =
            (Fintype.card F : ℤ) *
              (if t * x ^ 2 - (r₁ - r₂ + t) * x + r₁ = 0 then 1 else 0) - 1 := by
        split_ifs <;> ring
      simp_rw [hite, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
      have hroots :
          (∑ x : F, if t * x ^ 2 - (r₁ - r₂ + t) * x + r₁ = 0 then (1 : ℤ) else 0) =
            1 + quadraticChar F D := by
        have hsum1 :
            (∑ x : F, if t * x ^ 2 - (r₁ - r₂ + t) * x + r₁ = 0 then (1 : ℤ) else 0) =
              (#{x : F | t * x ^ 2 - (r₁ - r₂ + t) * x + r₁ = 0} : ℤ) := by
          rw [Finset.card_filter, Nat.cast_sum]; simp
        have hbij : #{x : F | t * x ^ 2 - (r₁ - r₂ + t) * x + r₁ = 0} =
            #{z : F | z ^ 2 = D}.toFinset := by
          refine Finset.card_bij (fun x _ ↦ 2 * t * x - (r₁ - r₂ + t)) (fun x hx ↦ ?_)
            (fun x₁ _ x₂ _ h ↦ mul_left_cancel₀ (mul_ne_zero h2ne ht) (sub_left_inj.mp h))
            (fun z hz ↦ ⟨(z + (r₁ - r₂ + t)) * (2 * t)⁻¹, ?_, ?_⟩)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            simp only [Set.mem_toFinset, Set.mem_ofPred_eq]
            dsimp only [D]; rw [interDiscriminant_eq_sub_sq]
            linear_combination 4 * t * hx
          · simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hz
            dsimp only [D] at hz; rw [interDiscriminant_eq_sub_sq] at hz
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            let x : F := (z + (r₁ - r₂ + t)) * (2 * t)⁻¹
            change t * x ^ 2 - (r₁ - r₂ + t) * x + r₁ = 0
            apply mul_left_cancel₀ h4t
            have hmul : 2 * t * x = z + (r₁ - r₂ + t) := by
              dsimp only [x]; field_simp [h2ne, ht]
            have hid : 4 * t * (t * x ^ 2 - (r₁ - r₂ + t) * x + r₁) =
                (2 * t * x - (r₁ - r₂ + t)) ^ 2 - ((r₁ - r₂ + t) ^ 2 - 4 * r₁ * t) := by ring
            rw [mul_zero, hid, hmul, add_sub_cancel_right]
            exact sub_eq_zero.mpr hz
          · field_simp [h2ne, ht]; ring
        rw [hsum1, hbij, quadraticChar_card_sqrts hF, add_comm]
      rw [hroots]; ring
    rw [hroot_card]
    have hchar : quadraticChar F ((-1) ^ (m' + 1) * Q'.discr') =
        quadraticChar F ((-1) ^ (m' + 1 + 1) * Q.discr') := by
      rw [map_mul, hdiscr', ← map_mul]; congr 1; ring
    rw [hchar, show 2 * (m' + 1) = 2 * m' + 1 + 1 by ring, pow_succ (Fintype.card F : ℤ),
      pow_succ (Fintype.card F : ℤ) m']
    ring

/-- **Even-dimensional non-concentric sphere intersection (unified statement)**: exact formula for
`|(s₁.points ∩ s₂.points).card|` when `d = 2 * m + 2` and `s₁.center ≠ s₂.center`. -/
theorem AffineSphere.card_inter_points_even {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Invertible (2 : F)] {d m : ℕ} {Q : _root_.QuadraticForm F (Fin d → F)}
    (hQ : Q.Nondegenerate) (hd : d = 2 * m + 2) {s₁ s₂ : AffineSphere Q}
    (hs : s₁.center ≠ s₂.center) :
    ((s₁.points ∩ s₂.points).card : ℤ) =
      (Fintype.card F : ℤ) ^ (2 * m) +
        quadraticChar F ((-1) ^ (m + 1) * Q.discr') * (Fintype.card F : ℤ) ^ m *
          if Q (s₂.center - s₁.center) = 0 then
            if s₁.radius = s₂.radius then
              if s₁.radius = 0 then (Fintype.card F : ℤ) - 1 else -1
            else 0
          else
            quadraticChar F
              (interDiscriminant (Q (s₂.center - s₁.center)) s₁.radius s₂.radius) := by
  by_cases ht : Q (s₂.center - s₁.center) = 0
  · rw [ite_eq_left ht, card_inter_points_even_of_center_sub_eq_zero hQ hd hs ht]
    split_ifs <;> ring
  · rw [ite_eq_right ht, card_inter_points_even_of_center_sub_ne_zero hQ hd hs ht]
    ring

end EvenIntersections

/-! ### 5. Odd-dimensional non-concentric sphere intersections -/

section OddIntersections

/-- In dimension `1`, distinct sphere centers cannot have zero `Q`-difference for a
nondegenerate `Q`. -/
theorem one_le_half_of_center_sub_eq_zero {F : Type*} [Field F]
    {d m : ℕ} {Q : _root_.QuadraticForm F (Fin d → F)} (hQ : Q.Nondegenerate) (hd : d = 2 * m + 1)
    {s₁ s₂ : AffineSphere Q} (hs : s₁.center ≠ s₂.center) (ht : Q (s₂.center - s₁.center) = 0) :
    1 ≤ m := by
  by_contra hm0
  have hd1 : d = 1 := by omega
  subst hd1
  have ha0 : Q ![1] ≠ 0 := by
    intro h0
    have hrad : (![1] : Fin 1 → F) ∈ Q.radical := by
      rw [QuadraticMap.mem_radical_iff']
      refine ⟨h0, fun v ↦ ?_⟩
      have hv : (![1] : Fin 1 → F) + v = (1 + v 0) • ![1] := by
        ext i; fin_cases i; simp
      have hv' : v = v 0 • ![1] := by ext i; fin_cases i; simp
      rw [hv, Q.map_smul, h0, smul_zero]
      conv_rhs => rw [hv', Q.map_smul, h0, smul_zero]
    rw [hQ.radical_eq_bot, Submodule.mem_bot] at hrad
    exact one_ne_zero (congrFun hrad 0)
  let v := s₂.center - s₁.center
  have hv_eq : v = v 0 • ![1] := by ext i; fin_cases i; simp
  have hv0 : v 0 ≠ 0 := fun h0 ↦
    sub_ne_zero.mpr hs.symm (by change v = 0; rw [hv_eq, h0, zero_smul])
  change Q v = 0 at ht
  rw [hv_eq, Q.map_smul, smul_eq_mul, mul_eq_zero] at ht
  rcases ht with h | h
  · exact hv0 (mul_self_eq_zero.mp h)
  · exact ha0 h

/-- **Odd-dimensional non-concentric sphere intersection (`t = 0`)**: in odd dimension
`d = 2 * m + 1`, for `s₁.center ≠ s₂.center` with `Q (s₂.center - s₁.center) = 0` (which forces
`1 ≤ m`), `|s₁ ∩ s₂| = q ^ (2 * m - 1)` when `r₁ ≠ r₂`, and
`q ^ (2 * m - 1) + η((-1) ^ (m + 1) * det Q) * η(-r₁) * q ^ m` when `r₁ = r₂`. -/
theorem AffineSphere.card_inter_points_odd_of_center_sub_eq_zero {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Invertible (2 : F)] {d m : ℕ}
    {Q : _root_.QuadraticForm F (Fin d → F)} (hQ : Q.Nondegenerate) (hd : d = 2 * m + 1)
    {s₁ s₂ : AffineSphere Q} (hs : s₁.center ≠ s₂.center)
    (ht : Q (s₂.center - s₁.center) = 0) :
    ((s₁.points ∩ s₂.points).card : ℤ) =
      (Fintype.card F : ℤ) ^ (2 * m - 1) +
        if s₁.radius = s₂.radius then
          quadraticChar F ((-1) ^ (m + 1) * Q.discr') * quadraticChar F (-s₁.radius) *
            (Fintype.card F : ℤ) ^ m
        else 0 := by
  have hm1 : 1 ≤ m := one_le_half_of_center_sub_eq_zero hQ hd hs ht
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hd3 : 3 ≤ d := by omega
  obtain ⟨Q', hQ', hdiscr', hcard⟩ := card_inter_points_of_d_ge_three hd3 hQ hs
  have hd' : d - 2 = 2 * m' + 1 := by omega
  rw [hcard, ht]
  simp only [zero_mul, add_zero, zero_sub]
  by_cases hr : s₁.radius = s₂.radius
  · simp only [hr, sub_self, zero_mul, neg_zero, zero_add, ↓reduceIte]
    have hconst :
        (#{y : Fin (d - 2) → F | Q' y = s₂.radius} : ℤ) =
          (Fintype.card F : ℤ) ^ (2 * m') +
            quadraticChar F ((-1) ^ m' * Q'.discr' * s₂.radius) * (Fintype.card F : ℤ) ^ m' :=
      card_filter_eq_of_odd Q' hQ' hd' s₂.radius
    rw [Nat.cast_sum]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hchar : quadraticChar F ((-1) ^ m' * Q'.discr' * s₂.radius) =
        quadraticChar F ((-1) ^ (m' + 1 + 1) * Q.discr') * quadraticChar F (-s₂.radius) := by
      rw [map_mul, map_mul, hdiscr', ← map_mul,
        show (-1 : F) ^ m' * (-Q.discr') = (-1) ^ (m' + 1 + 1) * Q.discr' * (-1) by ring,
        map_mul, mul_assoc, ← map_mul (quadraticChar F) (-1) s₂.radius, neg_one_mul]
    rw [hchar, show 2 * (m' + 1) - 1 = 2 * m' + 1 by omega, pow_succ (Fintype.card F : ℤ),
      pow_succ (Fintype.card F : ℤ) m']
    ring
  · simp only [hr, ↓reduceIte, add_zero]
    simp_rw [← neg_mul]
    rw [Nat.cast_sum, sum_card_filter_affine_eq Q' (neg_ne_zero.mpr (sub_ne_zero.mpr hr))
      s₁.radius, hd', show 2 * (m' + 1) - 1 = 2 * m' + 1 by omega]

private theorem card_inter_points_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Invertible (2 : F)] {Q : _root_.QuadraticForm F (Fin 1 → F)} (hQ : Q.Nondegenerate)
    {s₁ s₂ : AffineSphere Q} (hs : s₁.center ≠ s₂.center) :
    Q (s₂.center - s₁.center) ≠ 0 ∧
      quadraticChar F (-Q.discr') * quadraticChar F (-Q (s₂.center - s₁.center)) = 1 ∧
      ((s₁.points ∩ s₂.points).card : ℤ) =
        1 + quadraticChar F (-Q.discr') * quadraticChar F (-Q (s₂.center - s₁.center)) *
          if interDiscriminant (Q (s₂.center - s₁.center)) s₁.radius s₂.radius = 0 then
            0 else -1 := by
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_invertible
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  set a : F := Q ![1]
  have hQa (x : Fin 1 → F) : Q x = a * x 0 ^ 2 := by
    have hx : x = x 0 • ![1] := by ext i; fin_cases i; simp
    conv_lhs => rw [hx, Q.map_smul, smul_eq_mul, mul_comm, ← pow_two]
  have ha0 : a ≠ 0 := by
    intro h0
    have h1 : (![1] : Fin 1 → F) ∈ Q.radical := by
      rw [QuadraticMap.mem_radical_iff']
      refine ⟨h0, fun v ↦ ?_⟩
      rw [hQa, hQa, h0]; ring
    rw [hQ.radical_eq_bot, Submodule.mem_bot] at h1
    exact one_ne_zero (congrFun h1 0)
  have hdiscr : Q.discr' = a := by
    have hq : Q = QuadraticMap.weightedSumSquares F ![a] := by
      ext x; simp [hQa x, QuadraticMap.weightedSumSquares_apply, _root_.sq]
    rw [hq, _root_.QuadraticForm.discr'_weightedSumSquares, Fin.prod_univ_one]; rfl
  set δ : F := s₂.center 0 - s₁.center 0
  have hδ : δ ≠ 0 := fun h0 ↦ hs (by ext i; fin_cases i; exact (sub_eq_zero.mp h0).symm)
  set t : F := Q (s₂.center - s₁.center)
  have ht_eq : t = a * δ ^ 2 := by simp [t, hQa, δ]
  have ht0 : t ≠ 0 := by rw [ht_eq]; exact mul_ne_zero ha0 (pow_ne_zero 2 hδ)
  have hchar : quadraticChar F (-Q.discr') * quadraticChar F (-t) = 1 := by
    rw [hdiscr, ht_eq, show -(a * δ ^ 2) = (-a) * δ ^ 2 by ring, map_mul,
      quadraticChar_sq_one' hδ, mul_one, ← pow_two,
      quadraticChar_sq_one (neg_ne_zero.mpr ha0)]
  refine ⟨ht0, hchar, ?_⟩
  rw [hchar, one_mul]
  let x₀ : F := s₁.center 0 + (s₁.radius - s₂.radius + t) * (2 * a * δ)⁻¹
  have hmem (x : Fin 1 → F) :
      x ∈ s₁.points ∩ s₂.points ↔
        x 0 = x₀ ∧ interDiscriminant t s₁.radius s₂.radius = 0 := by
    simp only [Finset.mem_inter, AffineSphere.mem_points_iff, AffineSphere.mem_iff, hQa,
      Pi.sub_apply, Fin.isValue]
    have hdiff_sq : (x 0 - s₂.center 0) ^ 2 = (x 0 - s₁.center 0 - δ) ^ 2 := by
      simp only [δ]; ring_nf
    rw [hdiff_sq]
    have h2ad : 2 * a * δ ≠ 0 := mul_ne_zero (mul_ne_zero h2 ha0) hδ
    have hx₀_diff : 2 * a * δ * (x₀ - s₁.center 0) = s₁.radius - s₂.radius + t := by
      dsimp only [x₀]; rw [add_sub_cancel_left]; field_simp [h2, ha0, hδ]
    have h4t : 4 * t ≠ 0 :=
      mul_ne_zero (by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2) ht0
    have hid : 4 * t * (a * (x₀ - s₁.center 0) ^ 2 - s₁.radius) =
        interDiscriminant t s₁.radius s₂.radius := by
      rw [interDiscriminant_eq_sub_sq, ht_eq]
      have hsq : 4 * (a * δ ^ 2) * (a * (x₀ - s₁.center 0) ^ 2 - s₁.radius) =
          (2 * a * δ * (x₀ - s₁.center 0)) ^ 2 - 4 * s₁.radius * (a * δ ^ 2) := by ring
      rw [hsq, hx₀_diff, ht_eq]
    have hid2 : 4 * t * (a * (x₀ - s₁.center 0 - δ) ^ 2 - s₂.radius) =
        interDiscriminant t s₁.radius s₂.radius := by
      rw [interDiscriminant_eq_sub_sq, ht_eq]
      have hsq : 4 * (a * δ ^ 2) * (a * (x₀ - s₁.center 0 - δ) ^ 2 - s₂.radius) =
          (2 * a * δ * (x₀ - s₁.center 0) - 2 * (a * δ ^ 2)) ^ 2 -
            4 * s₂.radius * (a * δ ^ 2) := by ring
      rw [hsq, hx₀_diff, ht_eq]
      ring
    constructor
    · intro ⟨h1, h2'⟩
      have hx0 : x 0 = x₀ := by
        apply mul_left_cancel₀ h2ad
        have hlin : 2 * a * δ * (x 0 - s₁.center 0) = 2 * a * δ * (x₀ - s₁.center 0) := by
          rw [hx₀_diff, ht_eq]
          linear_combination h1 - h2'
        linear_combination hlin
      rw [hx0] at h1
      have hD : interDiscriminant t s₁.radius s₂.radius = 0 := by
        have h1' : a * (x₀ - s₁.center 0) ^ 2 - s₁.radius = 0 := sub_eq_zero.mpr h1
        have h := hid
        rw [h1', mul_zero] at h
        exact h.symm
      exact ⟨hx0, hD⟩
    · intro ⟨hx0, hD⟩
      rw [hx0]
      constructor
      · apply sub_eq_zero.mp; apply mul_left_cancel₀ h4t
        rw [hid, hD, mul_zero]
      · apply sub_eq_zero.mp; apply mul_left_cancel₀ h4t
        rw [hid2, hD, mul_zero]
  by_cases hD : interDiscriminant t s₁.radius s₂.radius = 0
  · simp only [hD, ↓reduceIte, add_zero]
    have hcard : (s₁.points ∩ s₂.points).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨fun _ ↦ x₀, ?_⟩
      ext x
      simp only [Finset.mem_singleton, hmem x, hD, and_true]
      exact ⟨fun hx ↦ funext fun i ↦ by fin_cases i; exact hx, fun h ↦ by rw [h]⟩
    rw [hcard]; norm_num
  · simp only [hD, ↓reduceIte]
    have hemp : s₁.points ∩ s₂.points = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      exact hD ((hmem x).mp hx).2
    rw [hemp, Finset.card_empty]; norm_num

/-- **Odd-dimensional non-concentric sphere intersection (`t ≠ 0`, integer form)**: in odd
dimension `d = 2 * m + 1`, for `s₁.center ≠ s₂.center` with `t = Q (s₂.center - s₁.center) ≠ 0`,
`|s₁ ∩ s₂| = q ^ (2 * m - 1) + η((-1) ^ (m + 1) * det Q) * η(-t) * (q ^ m - q ^ (m - 1))`
if `D(t, r₁, r₂) = 0`, and `q ^ (2 * m - 1) - η((-1) ^ (m + 1) * det Q) * η(-t) * q ^ (m - 1)`
if `D(t, r₁, r₂) ≠ 0` (also valid at `m = 0` via truncated subtraction). -/
theorem AffineSphere.card_inter_points_odd_of_center_sub_ne_zero {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Invertible (2 : F)] {d m : ℕ}
    {Q : _root_.QuadraticForm F (Fin d → F)} (hQ : Q.Nondegenerate) (hd : d = 2 * m + 1)
    {s₁ s₂ : AffineSphere Q} (hs : s₁.center ≠ s₂.center)
    (ht : Q (s₂.center - s₁.center) ≠ 0) :
    ((s₁.points ∩ s₂.points).card : ℤ) =
      (Fintype.card F : ℤ) ^ (2 * m - 1) +
        quadraticChar F ((-1) ^ (m + 1) * Q.discr') *
          quadraticChar F (-Q (s₂.center - s₁.center)) *
          if interDiscriminant (Q (s₂.center - s₁.center)) s₁.radius s₂.radius = 0 then
            (Fintype.card F : ℤ) ^ m - (Fintype.card F : ℤ) ^ (m - 1)
          else -((Fintype.card F : ℤ) ^ (m - 1)) := by
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_invertible
  cases m with
  | zero =>
    subst hd
    rw [show (-1 : F) ^ (0 + 1) * Q.discr' = -Q.discr' by ring]
    simpa only [mul_zero, Nat.zero_sub, pow_zero, zero_add, pow_one, sub_self] using
      (card_inter_points_one hQ hs).2.2
  | succ m' =>
    have hd3 : 3 ≤ d := by omega
    obtain ⟨Q', hQ', hdiscr', hcard⟩ := card_inter_points_of_d_ge_three hd3 hQ hs
    have hd' : d - 2 = 2 * m' + 1 := by omega
    set t : F := Q (s₂.center - s₁.center)
    set r₁ : F := s₁.radius
    set r₂ : F := s₂.radius
    set D : F := interDiscriminant t r₁ r₂
    have hquad (x : F) :
        (#{y : Fin (d - 2) → F | Q' y = t * x ^ 2 - (r₁ - r₂ + t) * x + r₁} : ℤ) =
          (Fintype.card F : ℤ) ^ (2 * m') +
            quadraticChar F ((-1) ^ m' * Q'.discr' * (t * x ^ 2 - (r₁ - r₂ + t) * x + r₁)) *
              (Fintype.card F : ℤ) ^ m' :=
      card_filter_eq_of_odd Q' hQ' hd' _
    rw [hcard, Nat.cast_sum]
    simp_rw [hquad, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.sum_mul]
    have h2ne : (2 : F) ≠ 0 := Ring.two_ne_zero hF
    have hbij_z :
        (∑ x : F, quadraticChar F ((-1) ^ m' * Q'.discr' * (t * x ^ 2 - (r₁ - r₂ + t) * x + r₁))) =
          quadraticChar F ((-1) ^ m' * Q'.discr' * t) * ∑ z : F, quadraticChar F (z ^ 2 - D) := by
      have heq (x : F) :
          quadraticChar F ((-1) ^ m' * Q'.discr' * (t * x ^ 2 - (r₁ - r₂ + t) * x + r₁)) =
            quadraticChar F ((-1) ^ m' * Q'.discr' * t) *
              quadraticChar F ((2 * t * x - (r₁ - r₂ + t)) ^ 2 - D) := by
        have hid : 4 * t ^ 2 * (t * x ^ 2 - (r₁ - r₂ + t) * x + r₁) =
            t * ((2 * t * x - (r₁ - r₂ + t)) ^ 2 - D) := by
          dsimp only [D]; rw [interDiscriminant_eq_sub_sq]; ring
        have h4 : (4 : F) * t ^ 2 = (2 * t) ^ 2 := by ring
        have hsq : quadraticChar F (4 * t ^ 2) = 1 := by
          rw [h4]; exact quadraticChar_sq_one' (mul_ne_zero h2ne ht)
        calc quadraticChar F ((-1) ^ m' * Q'.discr' * (t * x ^ 2 - (r₁ - r₂ + t) * x + r₁))
            = quadraticChar F ((-1) ^ m' * Q'.discr' * (t * x ^ 2 - (r₁ - r₂ + t) * x + r₁)) *
                quadraticChar F (4 * t ^ 2) := by rw [hsq, mul_one]
          _ = quadraticChar F ((-1) ^ m' * Q'.discr' * t *
                ((2 * t * x - (r₁ - r₂ + t)) ^ 2 - D)) := by
              rw [← map_mul]; congr 1
              calc ((-1) ^ m' * Q'.discr' * (t * x ^ 2 - (r₁ - r₂ + t) * x + r₁)) * (4 * t ^ 2)
                  = (-1) ^ m' * Q'.discr' * (4 * t ^ 2 * (t * x ^ 2 - (r₁ - r₂ + t) * x + r₁)) := by
                      ring
                _ = (-1) ^ m' * Q'.discr' * t * ((2 * t * x - (r₁ - r₂ + t)) ^ 2 - D) := by
                      rw [hid]; ring
          _ = quadraticChar F ((-1) ^ m' * Q'.discr' * t) *
                quadraticChar F ((2 * t * x - (r₁ - r₂ + t)) ^ 2 - D) := map_mul ..
      simp_rw [heq, ← Finset.mul_sum]
      congr 1
      exact Fintype.sum_bijective (fun x : F ↦ 2 * t * x - (r₁ - r₂ + t))
        ⟨fun a b h ↦ mul_left_cancel₀ (mul_ne_zero h2ne ht) (sub_left_inj.mp h),
          fun z ↦ ⟨(z + (r₁ - r₂ + t)) * (2 * t)⁻¹, by field_simp [h2ne, ht]; ring⟩⟩
        _ _ fun _ ↦ rfl
    have hchar : quadraticChar F ((-1) ^ m' * Q'.discr' * t) =
        quadraticChar F ((-1) ^ (m' + 1 + 1) * Q.discr') * quadraticChar F (-t) := by
      rw [map_mul, map_mul, hdiscr', ← map_mul,
        show (-1 : F) ^ m' * (-Q.discr') = (-1) ^ (m' + 1 + 1) * Q.discr' * (-1) by ring,
        map_mul, mul_assoc, ← map_mul (quadraticChar F) (-1) t, neg_one_mul]
    rw [hbij_z, hchar, show 2 * (m' + 1) - 1 = 2 * m' + 1 by omega,
      show m' + 1 - 1 = m' by omega, pow_succ (Fintype.card F : ℤ),
      pow_succ (Fintype.card F : ℤ) m']
    by_cases hD : D = 0
    · simp only [hD, ↓reduceIte, sum_quadraticChar_sq_sub_zero]
      ring
    · simp only [hD, ↓reduceIte, sum_quadraticChar_sq_sub hF hD]
      ring

/-- **Odd-dimensional non-concentric sphere intersection (unified integer form)**: exact formula
for `|(s₁.points ∩ s₂.points).card|` when `d = 2 * m + 1` and `s₁.center ≠ s₂.center`. -/
theorem AffineSphere.card_inter_points_odd {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Invertible (2 : F)] {d m : ℕ} {Q : _root_.QuadraticForm F (Fin d → F)}
    (hQ : Q.Nondegenerate) (hd : d = 2 * m + 1) {s₁ s₂ : AffineSphere Q}
    (hs : s₁.center ≠ s₂.center) :
    ((s₁.points ∩ s₂.points).card : ℤ) =
      (Fintype.card F : ℤ) ^ (2 * m - 1) +
        if Q (s₂.center - s₁.center) = 0 then
          if s₁.radius = s₂.radius then
            quadraticChar F ((-1) ^ (m + 1) * Q.discr') * quadraticChar F (-s₁.radius) *
              (Fintype.card F : ℤ) ^ m
          else 0
        else
          quadraticChar F ((-1) ^ (m + 1) * Q.discr') *
            quadraticChar F (-Q (s₂.center - s₁.center)) *
            if interDiscriminant (Q (s₂.center - s₁.center)) s₁.radius s₂.radius = 0 then
              (Fintype.card F : ℤ) ^ m - (Fintype.card F : ℤ) ^ (m - 1)
            else -((Fintype.card F : ℤ) ^ (m - 1)) := by
  by_cases ht : Q (s₂.center - s₁.center) = 0
  · rw [ite_eq_left ht]
    exact card_inter_points_odd_of_center_sub_eq_zero hQ hd hs ht
  · rw [ite_eq_right ht, card_inter_points_odd_of_center_sub_ne_zero hQ hd hs ht]

/-- **Odd-dimensional non-concentric sphere intersection (real `zpow` form)**: valid uniformly
for all `m : ℕ` including `m = 0` (`d = 1`), using `q ^ (2 * (m : ℤ) - 1)` and
`q ^ ((m : ℤ) - 1)` over `ℝ`. -/
theorem AffineSphere.card_inter_points_odd_real {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Invertible (2 : F)] {d m : ℕ} {Q : _root_.QuadraticForm F (Fin d → F)}
    (hQ : Q.Nondegenerate) (hd : d = 2 * m + 1) {s₁ s₂ : AffineSphere Q}
    (hs : s₁.center ≠ s₂.center) :
    ((s₁.points ∩ s₂.points).card : ℝ) =
      (Fintype.card F : ℝ) ^ (2 * (m : ℤ) - 1) +
        if Q (s₂.center - s₁.center) = 0 then
          if s₁.radius = s₂.radius then
            ((quadraticChar F ((-1) ^ (m + 1) * Q.discr') *
                quadraticChar F (-s₁.radius) : ℤ) : ℝ) *
              (Fintype.card F : ℝ) ^ (m : ℤ)
          else 0
        else
          ((quadraticChar F ((-1) ^ (m + 1) * Q.discr') *
              quadraticChar F (-Q (s₂.center - s₁.center)) : ℤ) : ℝ) *
            if interDiscriminant (Q (s₂.center - s₁.center)) s₁.radius s₂.radius = 0 then
              (Fintype.card F : ℝ) ^ (m : ℤ) - (Fintype.card F : ℝ) ^ ((m : ℤ) - 1)
            else -((Fintype.card F : ℝ) ^ ((m : ℤ) - 1)) := by
  cases m with
  | zero =>
    have hd1 : d = 1 := by omega
    subst hd1
    obtain ⟨ht, hchar, hcard⟩ := card_inter_points_one hQ hs
    have hcardR := congrArg (Int.cast (R := ℝ)) hcard
    rw [ite_eq_right ht]
    simp only [Nat.cast_zero, mul_zero, zero_sub, zero_add, pow_one, zpow_zero] at hcardR ⊢
    rw [show (-1 : F) * Q.discr' = -Q.discr' by ring]
    rw [hchar] at hcardR ⊢
    simp only [Int.cast_one, one_mul, zpow_neg_one] at hcardR ⊢
    split_ifs with hD
    · rw [ite_eq_left hD] at hcardR; push_cast at hcardR; linarith
    · rw [ite_eq_right hD] at hcardR; push_cast at hcardR; linarith
  | succ m' =>
    have hcard := congrArg (Int.cast (R := ℝ)) (card_inter_points_odd hQ hd hs)
    push_cast at hcard
    rw [hcard]
    have h2m : (2 * ((m' + 1 : ℕ) : ℤ) - 1) = (((2 * (m' + 1) - 1 : ℕ) : ℤ)) := by omega
    have hm1 : (((m' + 1 : ℕ) : ℤ) - 1) = (((m' + 1 - 1 : ℕ) : ℤ)) := by omega
    simp only [h2m, hm1, zpow_natCast]
    push_cast
    rfl

end OddIntersections

/-! ### 6. Concrete pairwise intersection branch witnesses -/

section Witnesses

private theorem zmod_weighted_nondegenerate {p d : ℕ} [Fact (Nat.Prime p)] (hp : p ≠ 2)
    {w : Fin d → ZMod p} (hw : ∀ i, w i ≠ 0) :
    (_root_.QuadraticMap.weightedSumSquares (ZMod p) w).Nondegenerate := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  let _ : Invertible (2 : ZMod p) := invertibleOfNonzero (Ring.two_ne_zero hF)
  exact QuadraticMap.nondegenerate_weightedSumSquares fun i ↦ isRegular_iff_ne_zero.mpr (hw i)

private theorem witness_zmod5_pairwise_intersections_even :
    let Q2 := QuadraticMap.weightedSumSquares (ZMod 5) (![1, 1] : Fin 2 → ZMod 5)
    ((AffineSphere.mk (Q := Q2) 0 0).points ∩
        (AffineSphere.mk (Q := Q2) ![1, 2] 0).points).card = 5 ∧
      ((AffineSphere.mk (Q := Q2) 0 1).points ∩
        (AffineSphere.mk (Q := Q2) ![1, 2] 2).points).card = 1 ∧
      ((AffineSphere.mk (Q := Q2) 0 1).points ∩
        (AffineSphere.mk (Q := Q2) ![1, 1] 1).points).card = 2 ∧
      ((AffineSphere.mk (Q := Q2) 0 1).points ∩
        (AffineSphere.mk (Q := Q2) ![1, 0] 1).points).card = 0 ∧
      ((AffineSphere.mk (Q := Q2) 0 1).points ∩
        (AffineSphere.mk (Q := Q2) ![2, 0] 1).points).card = 1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5 : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  let _ : Invertible (2 : ZMod 5) := invertibleOfNonzero (Ring.two_ne_zero h5)
  set Q2 : _root_.QuadraticForm (ZMod 5) (Fin 2 → ZMod 5) :=
    QuadraticMap.weightedSumSquares (ZMod 5) (![1, 1] : Fin 2 → ZMod 5)
  have hQ2 : Q2.Nondegenerate := zmod_weighted_nondegenerate (by decide) (by decide)
  have hdiscr : Q2.discr' = 1 := by simp [Q2]
  have hχd : quadraticChar (ZMod 5) ((-1 : ZMod 5) ^ (0 + 1) * 1) = 1 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := AffineSphere.card_inter_points_even_of_center_sub_eq_zero hQ2 (m := 0) rfl
      (s₁ := ⟨0, 0⟩) (s₂ := ⟨![1, 2], 0⟩) (by decide) (by decide)
    rw [hdiscr, hχd, ZMod.card] at h
    conv at h => rhs; norm_num
    exact_mod_cast h
  · have h := AffineSphere.card_inter_points_even_of_center_sub_eq_zero hQ2 (m := 0) rfl
      (s₁ := ⟨0, 1⟩) (s₂ := ⟨![1, 2], 2⟩) (by decide) (by decide)
    have hr : (1 : ZMod 5) ≠ 2 := by decide
    rw [ite_eq_right hr] at h
    conv at h => rhs; norm_num
    exact_mod_cast h
  · have h := AffineSphere.card_inter_points_even_of_center_sub_ne_zero hQ2 (m := 0) rfl
      (s₁ := ⟨0, 1⟩) (s₂ := ⟨![1, 1], 1⟩) (by decide) (by decide)
    have ht : Q2 (![1, 1] - 0) = 2 := by decide
    have hχ2 : quadraticChar (ZMod 5) (interDiscriminant (2 : ZMod 5) 1 1) = 1 := by decide
    rw [hdiscr, ht, hχd, hχ2] at h
    conv at h => rhs; norm_num
    exact_mod_cast h
  · have h := AffineSphere.card_inter_points_even_of_center_sub_ne_zero hQ2 (m := 0) rfl
      (s₁ := ⟨0, 1⟩) (s₂ := ⟨![1, 0], 1⟩) (by decide) (by decide)
    have ht : Q2 (![1, 0] - 0) = 1 := by decide
    have hχ2 : quadraticChar (ZMod 5) (interDiscriminant (1 : ZMod 5) 1 1) = -1 := by decide
    rw [hdiscr, ht, hχd, hχ2] at h
    conv at h => rhs; norm_num
    exact_mod_cast h
  · have h := AffineSphere.card_inter_points_even_of_center_sub_ne_zero hQ2 (m := 0) rfl
      (s₁ := ⟨0, 1⟩) (s₂ := ⟨![2, 0], 1⟩) (by decide) (by decide)
    have ht : Q2 (![2, 0] - 0) = 4 := by decide
    have hχ2 : quadraticChar (ZMod 5) (interDiscriminant (4 : ZMod 5) 1 1) = 0 := by decide
    rw [hdiscr, ht, hχd, hχ2] at h
    conv at h => rhs; norm_num
    exact_mod_cast h

private theorem witness_zmod3_pairwise_intersections_odd :
    let Q3 := QuadraticMap.weightedSumSquares (ZMod 3) (![1, 1, 1] : Fin 3 → ZMod 3)
    ((AffineSphere.mk (Q := Q3) 0 0).points ∩
        (AffineSphere.mk (Q := Q3) ![1, 1, 1] 0).points).card = 3 ∧
      ((AffineSphere.mk (Q := Q3) 0 2).points ∩
        (AffineSphere.mk (Q := Q3) ![1, 1, 1] 2).points).card = 6 ∧
      ((AffineSphere.mk (Q := Q3) 0 1).points ∩
        (AffineSphere.mk (Q := Q3) ![1, 1, 0] 1).points).card = 2 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3 : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  let _ : Invertible (2 : ZMod 3) := invertibleOfNonzero (Ring.two_ne_zero h3)
  set Q3 : _root_.QuadraticForm (ZMod 3) (Fin 3 → ZMod 3) :=
    QuadraticMap.weightedSumSquares (ZMod 3) (![1, 1, 1] : Fin 3 → ZMod 3)
  have hQ3 : Q3.Nondegenerate := zmod_weighted_nondegenerate (by decide) (by decide)
  have hdiscr : Q3.discr' = 1 := by simp [Q3, Fin.prod_univ_three]
  have hχ1 : quadraticChar (ZMod 3) ((-1 : ZMod 3) ^ (1 + 1) * 1) = 1 := by decide
  have hχ2 : quadraticChar (ZMod 3) (-2 : ZMod 3) = 1 := by decide
  refine ⟨?_, ?_, ?_⟩
  · have h := AffineSphere.card_inter_points_odd_of_center_sub_eq_zero hQ3 (m := 1) rfl
      (s₁ := ⟨0, 0⟩) (s₂ := ⟨![1, 1, 1], 0⟩) (by decide) (by decide)
    rw [ZMod.card] at h
    conv at h => rhs; norm_num
    exact_mod_cast h
  · have h := AffineSphere.card_inter_points_odd_of_center_sub_eq_zero hQ3 (m := 1) rfl
      (s₁ := ⟨0, 2⟩) (s₂ := ⟨![1, 1, 1], 2⟩) (by decide) (by decide)
    rw [hdiscr, hχ1, hχ2, ZMod.card] at h
    conv at h => rhs; norm_num
    exact_mod_cast h
  · have h := AffineSphere.card_inter_points_odd_of_center_sub_ne_zero hQ3 (m := 1) rfl
      (s₁ := ⟨0, 1⟩) (s₂ := ⟨![1, 1, 0], 1⟩) (by decide) (by decide)
    have ht : Q3 (![1, 1, 0] - 0) = 2 := by decide
    have hD : interDiscriminant (2 : ZMod 3) 1 1 ≠ 0 := by decide
    rw [hdiscr, ht, hχ1, hχ2, ite_eq_right hD, ZMod.card] at h
    conv at h => rhs; norm_num
    exact_mod_cast h

private theorem witness_zmod3_pairwise_intersections_one :
    let Q1 := QuadraticMap.weightedSumSquares (ZMod 3) (![1] : Fin 1 → ZMod 3)
    ((AffineSphere.mk (Q := Q1) 0 1).points ∩
        (AffineSphere.mk (Q := Q1) ![2] 1).points).card = 1 ∧
      ((AffineSphere.mk (Q := Q1) 0 1).points ∩
        (AffineSphere.mk (Q := Q1) ![1] 2).points).card = 0 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3 : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  let _ : Invertible (2 : ZMod 3) := invertibleOfNonzero (Ring.two_ne_zero h3)
  set Q1 : _root_.QuadraticForm (ZMod 3) (Fin 1 → ZMod 3) :=
    QuadraticMap.weightedSumSquares (ZMod 3) (![1] : Fin 1 → ZMod 3)
  have hQ1 : Q1.Nondegenerate := zmod_weighted_nondegenerate (by decide) (by decide)
  have hdiscr : Q1.discr' = 1 := by simp [Q1]
  have hχ1 : quadraticChar (ZMod 3) ((-1 : ZMod 3) ^ (0 + 1) * 1) = -1 := by decide
  have hχ2 : quadraticChar (ZMod 3) (-1 : ZMod 3) = -1 := by decide
  have h1ne : (1 : ZMod 3) ≠ 0 := by decide
  refine ⟨?_, ?_⟩
  · have h := AffineSphere.card_inter_points_odd_real hQ1 (m := 0) rfl
      (s₁ := ⟨0, 1⟩) (s₂ := ⟨![2], 1⟩) (by decide)
    have ht : Q1 (![2] - 0) = 1 := by decide
    have hD : interDiscriminant (1 : ZMod 3) 1 1 = 0 := by decide
    rw [ht, hdiscr, hχ1, hχ2, ite_eq_right h1ne, ite_eq_left hD, ZMod.card] at h
    conv at h => rhs; norm_num
    exact_mod_cast h
  · have h := AffineSphere.card_inter_points_odd_real hQ1 (m := 0) rfl
      (s₁ := ⟨0, 1⟩) (s₂ := ⟨![1], 2⟩) (by decide)
    have ht : Q1 (![1] - 0) = 1 := by decide
    have hD : interDiscriminant (1 : ZMod 3) 1 2 ≠ 0 := by decide
    rw [ht, hdiscr, hχ1, hχ2, ite_eq_right h1ne, ite_eq_right hD, ZMod.card] at h
    conv at h => rhs; norm_num
    exact_mod_cast h

/- Pairwise intersection witnesses on `ZMod 5` in dimension `2` (`d = 2`, sum of squares) and
`ZMod 3` in dimension `1` and `3` (`Q(x) = x₀² + x₁² + x₂²` and `x₀²`) realizing equal-radius
isotropic (`t = 0, r₁ = r₂`), distinct-radius isotropic (`t = 0, r₁ ≠ r₂`), tangent
(`t ≠ 0, D = 0`), and transverse (`t ≠ 0, D ≠ 0`) branches. -/
example :
    let Q2 := QuadraticMap.weightedSumSquares (ZMod 5) (![1, 1] : Fin 2 → ZMod 5)
    let Q3 := QuadraticMap.weightedSumSquares (ZMod 3) (![1, 1, 1] : Fin 3 → ZMod 3)
    let Q1 := QuadraticMap.weightedSumSquares (ZMod 3) (![1] : Fin 1 → ZMod 3)
    ((AffineSphere.mk (Q := Q2) 0 0).points ∩
        (AffineSphere.mk (Q := Q2) ![1, 2] 0).points).card = 5 ∧
      ((AffineSphere.mk (Q := Q2) 0 1).points ∩
        (AffineSphere.mk (Q := Q2) ![1, 2] 2).points).card = 1 ∧
      ((AffineSphere.mk (Q := Q2) 0 1).points ∩
        (AffineSphere.mk (Q := Q2) ![1, 1] 1).points).card = 2 ∧
      ((AffineSphere.mk (Q := Q2) 0 1).points ∩
        (AffineSphere.mk (Q := Q2) ![1, 0] 1).points).card = 0 ∧
      ((AffineSphere.mk (Q := Q2) 0 1).points ∩
        (AffineSphere.mk (Q := Q2) ![2, 0] 1).points).card = 1 ∧
      ((AffineSphere.mk (Q := Q3) 0 0).points ∩
        (AffineSphere.mk (Q := Q3) ![1, 1, 1] 0).points).card = 3 ∧
      ((AffineSphere.mk (Q := Q3) 0 2).points ∩
        (AffineSphere.mk (Q := Q3) ![1, 1, 1] 2).points).card = 6 ∧
      ((AffineSphere.mk (Q := Q3) 0 1).points ∩
        (AffineSphere.mk (Q := Q3) ![1, 1, 0] 1).points).card = 2 ∧
      ((AffineSphere.mk (Q := Q1) 0 1).points ∩
        (AffineSphere.mk (Q := Q1) ![2] 1).points).card = 1 ∧
      ((AffineSphere.mk (Q := Q1) 0 1).points ∩
        (AffineSphere.mk (Q := Q1) ![1] 2).points).card = 0 :=
  let ⟨h1, h2, h3, h4, h5⟩ := witness_zmod5_pairwise_intersections_even
  let ⟨h6, h7, h8⟩ := witness_zmod3_pairwise_intersections_odd
  let ⟨h9, h10⟩ := witness_zmod3_pairwise_intersections_one
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

end Witnesses

end PaperLib.FiniteFieldSphere
