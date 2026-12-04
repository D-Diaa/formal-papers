module

public import PaperLib.NumberTheory.GeometryOfNumbers.LatticeTrigonometry
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Topology

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Planar Directional Width, Longest Chords, and Sharp Width Transference

Planar convex-lattice geometry on `Fin 2 → ℝ` and `Fin 2 → ℤ`:

- **Planar directional width (`ZLattice.planarWidth`)**: `w_P(f) = sup_{x ∈ P} (f ⬝ᵥ x) -
  inf_{x ∈ P} (f ⬝ᵥ x)`, nonnegativity, symmetry, homogeneity, subadditivity, translation
  invariance, monotonicity, difference-body identity `w_P(f) = sup_{x ∈ P - P} (f ⬝ᵥ x)`,
  convex-hull invariance, positivity for bodies with nonempty interior, and extreme-point
  attainment.
- **Bárány–Füredi longest-chord vertex lemma (`ZLattice.exists_extremePoint_longest_chord`)**:
  every nonempty compact convex planar set attains its maximum chord length in any nonzero
  direction at a chord with an extreme endpoint, yielding finite-polytope, lattice-convex chord,
  and extreme-vertex deletion corollaries.
- **Ambro–Ito planar width transference (`ZLattice.exists_unimodular_width_lt_three_halves`)**:
  a compact convex body `P ⊆ ℝ²` with nonempty interior and `(s • (ℤ² \ {0})) ∩ (P - P) = ∅`
  (`s > 0`) admits unimodular integer forms `f₁, f₂` (`|vecDet f₁ f₂| = 1`) with
  `planarWidth P (fun i ↦ (fᵢ i : ℝ)) < (3 / 2) * s`.
- **Lattice-box containment (`ZLattice.exists_lattice_box_of_no_multiple_chord`)**: a
  full-dimensional lattice-convex polygon injective modulo `s ℤ²` lies in a unimodular box
  `z₀ + [0, m₁] e₁ + [0, m₂] e₂` with `m₁, m₂ ≤ (3 * s - 1) / 2`.
- **Sharpness and `[Nontrivial]` witnesses**: unit simplex witness and asymptotic sharpness of
  `3 / 2` via sheared parallelograms.

## Main declarations

- `ZLattice.planarWidth`, `ZLattice.planarWidth_def`,
  `ZLattice.planarWidth_nonneg`, `ZLattice.planarWidth_neg`, `ZLattice.planarWidth_smul`,
  `ZLattice.planarWidth_add_le`, `ZLattice.planarWidth_vadd`, `ZLattice.planarWidth_mono`,
  `ZLattice.planarWidth_eq_sSup_sub`, `ZLattice.planarWidth_convexHull`,
  `ZLattice.planarWidth_pos_of_interior_nonempty`,
  `ZLattice.exists_mem_extremePoints_planarWidth_eq`, `ZLattice.exists_mem_finset_planarWidth_eq`.
- `ZLattice.exists_extremePoint_longest_chord`, `ZLattice.exists_mem_finset_longest_chord`,
  `ZLattice.exists_vertex_chord_of_smul_mem_sub`, `ZLattice.exists_vertex_chord_of_sub_mem`,
  `ZLattice.exists_vertex_primitive_chord_of_sub_mem`, `ZLattice.erase_extremePoint_latticeConvex`.
- `ZLattice.exists_unimodular_width_lt_three_halves`,
  `ZLattice.smul_notMem_sub_of_no_multiple_chord`,
  `ZLattice.exists_lattice_box_of_no_multiple_chord`.
- `ZLattice.planarWidth_unitSimplex_witness`, `ZLattice.exists_sharpness_three_halves_planarWidth`.
-/

@[expose] public section

open Set
open scoped Pointwise Topology

namespace ZLattice

/-! ### 1. Planar Directional Width -/

private lemma intCastVec_injective {ι : Type*} :
    Function.Injective (fun (z : ι → ℤ) i ↦ (z i : ℝ)) :=
  fun _ _ h ↦ funext fun i ↦ Int.cast_injective (congrFun h i)

private lemma intCastVec_ne_zero {z : Fin 2 → ℤ} (hz : z ≠ 0) :
    (fun i ↦ (z i : ℝ)) ≠ 0 :=
  fun h ↦ hz (funext fun i ↦ by simpa using congrFun h i)

private lemma dotProduct_fin2 (f x : Fin 2 → ℝ) : f ⬝ᵥ x = f 0 * x 0 + f 1 * x 1 := by
  simp [dotProduct, Fin.sum_univ_two]

private lemma intCastVec_dotProduct (f x : Fin 2 → ℤ) :
    (fun i ↦ (f i : ℝ)) ⬝ᵥ (fun i ↦ (x i : ℝ)) = ((f ⬝ᵥ x : ℤ) : ℝ) := by
  simp [dotProduct, Fin.sum_univ_two]

private lemma continuous_dotProduct_left (f : Fin 2 → ℝ) :
    Continuous (fun x : Fin 2 → ℝ ↦ f ⬝ᵥ x) := by
  rw [show (fun x : Fin 2 → ℝ ↦ f ⬝ᵥ x) = fun x ↦ f 0 * x 0 + f 1 * x 1 from
    funext (dotProduct_fin2 f)]; fun_prop

private lemma isCompact_sub_self {P : Set (Fin 2 → ℝ)} (hP : IsCompact P) : IsCompact (P - P) := by
  rw [show P - P = (fun ab : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ ab.1 - ab.2) '' (P ×ˢ P) by
    ext x; simp [mem_sub]]
  exact (hP.prod hP).image (continuous_fst.sub continuous_snd)

private lemma bddAbove_dot {P : Set (Fin 2 → ℝ)} (hP : IsCompact P) (f : Fin 2 → ℝ) :
    BddAbove ((fun x ↦ f ⬝ᵥ x) '' P) := (hP.image (continuous_dotProduct_left f)).bddAbove

private lemma bddBelow_dot {P : Set (Fin 2 → ℝ)} (hP : IsCompact P) (f : Fin 2 → ℝ) :
    BddBelow ((fun x ↦ f ⬝ᵥ x) '' P) := (hP.image (continuous_dotProduct_left f)).bddBelow

private lemma exists_sSup_dot {P : Set (Fin 2 → ℝ)} (hP : IsCompact P) (hne : P.Nonempty)
    (f : Fin 2 → ℝ) : ∃ x ∈ P, f ⬝ᵥ x = sSup ((fun y ↦ f ⬝ᵥ y) '' P) := by
  obtain ⟨x, hx, hmax⟩ := hP.exists_isMaxOn hne (continuous_dotProduct_left f).continuousOn
  exact ⟨x, hx, le_antisymm (le_csSup (bddAbove_dot hP f) ⟨x, hx, rfl⟩)
    (csSup_le (hne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hmax hy))⟩

private lemma exists_sInf_dot {P : Set (Fin 2 → ℝ)} (hP : IsCompact P) (hne : P.Nonempty)
    (f : Fin 2 → ℝ) : ∃ x ∈ P, f ⬝ᵥ x = sInf ((fun y ↦ f ⬝ᵥ y) '' P) := by
  obtain ⟨x, hx, hmin⟩ := hP.exists_isMinOn hne (continuous_dotProduct_left f).continuousOn
  exact ⟨x, hx, le_antisymm (le_csInf (hne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hmin hy))
    (csInf_le (bddBelow_dot hP f) ⟨x, hx, rfl⟩)⟩

private lemma convex_comb_eq_of_le {a b x y z : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hx : x ≤ z) (hy : y ≤ z) (h : a * x + b * y = z) : x = z ∧ y = z := by
  have h1 : a * (z - x) + b * (z - y) = 0 := by linear_combination z * hab - h
  exact ⟨by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hx), mul_nonneg hb.le (sub_nonneg.mpr hy)],
    by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hx), mul_nonneg hb.le (sub_nonneg.mpr hy)]⟩

private lemma convex_comb_eq_of_ge {a b x y z : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hx : z ≤ x) (hy : z ≤ y) (h : a * x + b * y = z) : x = z ∧ y = z := by
  have := convex_comb_eq_of_le ha hb hab (neg_le_neg hx) (neg_le_neg hy) (by linarith)
  exact ⟨by linarith, by linarith⟩

private lemma dot_self_pos {u : Fin 2 → ℝ} (hu : u ≠ 0) : 0 < u ⬝ᵥ u := by
  rw [dotProduct_fin2]; by_contra! h
  have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  exact hu (by ext i; fin_cases i <;> assumption)

private lemma eq_smul_of_perp_zero {u v : Fin 2 → ℝ} (hu : u ≠ 0)
    (hp : u 0 * v 1 - u 1 * v 0 = 0) : v = ((u ⬝ᵥ v) / (u ⬝ᵥ u)) • u := by
  have hdecomp : (u ⬝ᵥ u) • v = (u ⬝ᵥ v) • u := by
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, smul_eq_mul,
      dotProduct_fin2] <;> [linear_combination -u 1 * hp; linear_combination u 0 * hp]
  rw [div_eq_inv_mul, mul_smul, ← hdecomp, smul_smul, inv_mul_cancel₀ (dot_self_pos hu).ne',
    one_smul]

private lemma eq_zero_of_perp_dot_zero {u v : Fin 2 → ℝ} (hu : u ≠ 0)
    (hp : u 0 * v 1 - u 1 * v 0 = 0) (hq : u ⬝ᵥ v = 0) : v = 0 := by
  rw [eq_smul_of_perp_zero hu hp, hq, zero_div, zero_smul]

private lemma exists_dual_basis {f₁ f₂ : Fin 2 → ℤ} (hdet : (vecDet f₁ f₂).natAbs = 1) :
    ∃ e₁ e₂ : Fin 2 → ℤ, (vecDet e₁ e₂).natAbs = 1 ∧
      f₁ ⬝ᵥ e₁ = 1 ∧ f₁ ⬝ᵥ e₂ = 0 ∧ f₂ ⬝ᵥ e₁ = 0 ∧ f₂ ⬝ᵥ e₂ = 1 ∧
      (∀ x : Fin 2 → ℝ, x = ((fun i ↦ (f₁ i : ℝ)) ⬝ᵥ x) • (fun i ↦ (e₁ i : ℝ)) +
        ((fun i ↦ (f₂ i : ℝ)) ⬝ᵥ x) • (fun i ↦ (e₂ i : ℝ))) ∧
      (∀ p : Fin 2 → ℤ, p = (f₁ ⬝ᵥ p) • e₁ + (f₂ ⬝ᵥ p) • e₂) := by
  set Δ : ℤ := vecDet f₁ f₂
  have hΔ : Δ = f₁ 0 * f₂ 1 - f₁ 1 * f₂ 0 := rfl
  have hΔsq : Δ * Δ = 1 := by
    have h1 : |Δ| = 1 := by rw [← Int.natCast_natAbs, hdet]; norm_num
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h1 with h | h <;> simp [h]
  set e₁ : Fin 2 → ℤ := Δ • ![f₂ 1, -f₂ 0]; set e₂ : Fin 2 → ℤ := Δ • ![-f₁ 1, f₁ 0]
  have hdet_e : vecDet e₁ e₂ = Δ := by
    simp only [e₁, e₂, vecDet_def, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; linear_combination Δ * hΔsq - (Δ * Δ) * hΔ
  refine ⟨e₁, e₂, hdet_e.symm ▸ hdet, ?_, ?_, ?_, ?_, fun x ↦ ?_, fun p ↦ ?_⟩
  · simp only [e₁, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; linear_combination hΔsq - Δ * hΔ
  · simp [e₂, dotProduct, Fin.sum_univ_two]; ring
  · simp [e₁, dotProduct, Fin.sum_univ_two]; ring
  · simp only [e₂, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; linear_combination hΔsq - Δ * hΔ
  · have hΔsqR : (Δ : ℝ) * (Δ : ℝ) = 1 := by exact_mod_cast hΔsq
    have hΔR : (Δ : ℝ) = (f₁ 0 : ℝ) * (f₂ 1 : ℝ) - (f₁ 1 : ℝ) * (f₂ 0 : ℝ) := by exact_mod_cast hΔ
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        e₁, e₂, dotProduct_fin2, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Int.cast_mul, Int.cast_neg] <;>
      [linear_combination x 0 * (-hΔsqR + (Δ : ℝ) * hΔR);
       linear_combination x 1 * (-hΔsqR + (Δ : ℝ) * hΔR)]
  · ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e₁, e₂,
        dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] <;>
      [linear_combination p 0 * (-hΔsq + Δ * hΔ); linear_combination p 1 * (-hΔsq + Δ * hΔ)]

section PlanarWidth

/-- The directional width of a planar subset `P ⊆ ℝ²` along a linear form `f : Fin 2 → ℝ`,
defined as `sup_{x ∈ P} (f ⬝ᵥ x) - inf_{x ∈ P} (f ⬝ᵥ x)`. -/
noncomputable def planarWidth (P : Set (Fin 2 → ℝ)) (f : Fin 2 → ℝ) : ℝ :=
  sSup ((fun x ↦ f ⬝ᵥ x) '' P) - sInf ((fun x ↦ f ⬝ᵥ x) '' P)

/-- Defining formula for `ZLattice.planarWidth`. -/
theorem planarWidth_def (P : Set (Fin 2 → ℝ)) (f : Fin 2 → ℝ) :
    planarWidth P f = sSup ((fun x ↦ f ⬝ᵥ x) '' P) - sInf ((fun x ↦ f ⬝ᵥ x) '' P) := rfl

@[simp, grind =] theorem planarWidth_empty (f : Fin 2 → ℝ) : planarWidth ∅ f = 0 := by
  simp [planarWidth]

@[simp, grind =] theorem planarWidth_zero_right (P : Set (Fin 2 → ℝ)) : planarWidth P 0 = 0 := by
  by_cases hne : P.Nonempty
  · have himg : ((fun x : Fin 2 → ℝ ↦ (0 : Fin 2 → ℝ) ⬝ᵥ x) '' P) = {0} := by
      ext y; simp only [zero_dotProduct, mem_image, mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ let ⟨x, hx⟩ := hne; ⟨x, hx, h.symm⟩⟩
    rw [planarWidth_def, himg, csSup_singleton, csInf_singleton, sub_self]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, planarWidth_empty]

@[simp, grind =] theorem planarWidth_singleton (x f : Fin 2 → ℝ) : planarWidth {x} f = 0 := by
  simp [planarWidth]

/-- The directional width of any compact planar subset is nonnegative. -/
theorem planarWidth_nonneg {P : Set (Fin 2 → ℝ)} (hP : IsCompact P) (f : Fin 2 → ℝ) :
    0 ≤ planarWidth P f := by
  by_cases hne : P.Nonempty
  · obtain ⟨x, hx⟩ := hne
    rw [planarWidth_def, sub_nonneg]
    exact (csInf_le (bddBelow_dot hP f) ⟨x, hx, rfl⟩).trans
      (le_csSup (bddAbove_dot hP f) ⟨x, hx, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, planarWidth_empty]

private lemma neg_dot_image (P : Set (Fin 2 → ℝ)) (f : Fin 2 → ℝ) :
    ((fun x ↦ (-f) ⬝ᵥ x) '' P) = -((fun x ↦ f ⬝ᵥ x) '' P) := by
  ext y; simp only [neg_dotProduct, mem_image, mem_neg]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by linarith⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by linarith⟩⟩

/-- Negating the linear form leaves `planarWidth` unchanged. -/
@[simp, grind =] theorem planarWidth_neg (P : Set (Fin 2 → ℝ)) (f : Fin 2 → ℝ) :
    planarWidth P (-f) = planarWidth P f := by
  rw [planarWidth_def, planarWidth_def, neg_dot_image, Real.sSup_neg, Real.sInf_neg]; ring

/-- For a nonempty compact planar set `P`, `planarWidth P f` equals the support function of the
difference body `P - P` in direction `f`. -/
theorem planarWidth_eq_sSup_sub {P : Set (Fin 2 → ℝ)} (hP : IsCompact P) (hne : P.Nonempty)
    (f : Fin 2 → ℝ) : planarWidth P f = sSup ((fun x ↦ f ⬝ᵥ x) '' (P - P)) := by
  obtain ⟨x_max, hx_max, hmax⟩ := exists_sSup_dot hP hne f
  obtain ⟨x_min, hx_min, hmin⟩ := exists_sInf_dot hP hne f
  rw [planarWidth_def]
  refine le_antisymm (by
    rw [← hmax, ← hmin, ← dotProduct_sub]
    exact le_csSup (bddAbove_dot (isCompact_sub_self hP) f)
      ⟨x_max - x_min, sub_mem_sub hx_max hx_min, rfl⟩) (csSup_le ((hne.sub hne).image _) (by
    rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩; change f ⬝ᵥ (a - b) ≤ _; rw [dotProduct_sub]
    exact sub_le_sub (le_csSup (bddAbove_dot hP f) ⟨a, ha, rfl⟩)
      (csInf_le (bddBelow_dot hP f) ⟨b, hb, rfl⟩)))

private lemma planarWidth_smul_of_nonneg {P : Set (Fin 2 → ℝ)} (hP : IsCompact P)
    {c : ℝ} (hc : 0 ≤ c) (f : Fin 2 → ℝ) : planarWidth P (c • f) = c * planarWidth P f := by
  by_cases hne : P.Nonempty
  · have hsub := isCompact_sub_self hP
    obtain ⟨d, hd, hd_eq⟩ := exists_sSup_dot hsub (hne.sub hne) f
    rw [planarWidth_eq_sSup_sub hP hne, planarWidth_eq_sSup_sub hP hne]
    exact le_antisymm (csSup_le ((hne.sub hne).image _) (by
      rintro _ ⟨x, hx, rfl⟩; change (c • f) ⬝ᵥ x ≤ _; rw [smul_dotProduct, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (le_csSup (bddAbove_dot hsub f) ⟨x, hx, rfl⟩) hc))
      (by rw [← hd_eq, ← smul_eq_mul, ← smul_dotProduct]
          exact le_csSup (bddAbove_dot hsub (c • f)) ⟨d, hd, rfl⟩)
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

/-- Scaling the linear form scales `planarWidth` by `|c|` for any compact planar subset. -/
theorem planarWidth_smul {P : Set (Fin 2 → ℝ)} (hP : IsCompact P) (c : ℝ) (f : Fin 2 → ℝ) :
    planarWidth P (c • f) = |c| * planarWidth P f := by
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc, planarWidth_smul_of_nonneg hP hc f]
  · rw [show c • f = -((-c) • f) by rw [neg_smul, neg_neg], planarWidth_neg,
      planarWidth_smul_of_nonneg hP (neg_nonneg.mpr hc) f, abs_of_nonpos hc]

/-- Subadditivity of `planarWidth` in the linear form on compact planar subsets. -/
theorem planarWidth_add_le {P : Set (Fin 2 → ℝ)} (hP : IsCompact P) (f g : Fin 2 → ℝ) :
    planarWidth P (f + g) ≤ planarWidth P f + planarWidth P g := by
  by_cases hne : P.Nonempty
  · have hsub := isCompact_sub_self hP
    rw [planarWidth_eq_sSup_sub hP hne, planarWidth_eq_sSup_sub hP hne,
      planarWidth_eq_sSup_sub hP hne]
    exact csSup_le ((hne.sub hne).image _) (by
      rintro _ ⟨x, hx, rfl⟩; change (f + g) ⬝ᵥ x ≤ _; rw [add_dotProduct]
      exact add_le_add (le_csSup (bddAbove_dot hsub f) ⟨x, hx, rfl⟩)
        (le_csSup (bddAbove_dot hsub g) ⟨x, hx, rfl⟩))
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

/-- Translation invariance of `planarWidth` on compact planar subsets. -/
theorem planarWidth_vadd {P : Set (Fin 2 → ℝ)} (hP : IsCompact P) (v f : Fin 2 → ℝ) :
    planarWidth (v +ᵥ P) f = planarWidth P f := by
  by_cases hne : P.Nonempty
  · have hPv : IsCompact (v +ᵥ P) := hP.image (continuous_const_add v)
    rw [planarWidth_eq_sSup_sub hPv hne.vadd_set, planarWidth_eq_sSup_sub hP hne]
    congr 2; ext x; simp only [mem_sub, mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h⟩ ↦
        ⟨a, ha, b, hb, by rwa [add_sub_add_left_eq_sub] at h⟩,
      fun ⟨a, ha, b, hb, h⟩ ↦ ⟨v + a, ⟨a, ha, rfl⟩, v + b, ⟨b, hb, rfl⟩,
        by rwa [add_sub_add_left_eq_sub]⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, vadd_set_empty, planarWidth_empty]

/-- Inclusion monotonicity of `planarWidth` for a nonempty subset of a compact planar set. -/
theorem planarWidth_mono {P Q : Set (Fin 2 → ℝ)} (hPQ : P ⊆ Q) (hP_ne : P.Nonempty)
    (hQ : IsCompact Q) (f : Fin 2 → ℝ) : planarWidth P f ≤ planarWidth Q f := by
  have hsup := csSup_le_csSup (bddAbove_dot hQ f) (hP_ne.image _) (image_mono hPQ)
  have hinf := csInf_le_csInf (bddBelow_dot hQ f) (hP_ne.image _) (image_mono hPQ)
  rw [planarWidth_def, planarWidth_def]; linarith

/-- Taking the convex hull of a nonempty compact planar set preserves `planarWidth`. -/
theorem planarWidth_convexHull {S : Set (Fin 2 → ℝ)} (hS : IsCompact S) (hne : S.Nonempty)
    (f : Fin 2 → ℝ) : planarWidth (convexHull ℝ S) f = planarWidth S f := by
  set M := sSup ((fun x ↦ f ⬝ᵥ x) '' S); set m := sInf ((fun x ↦ f ⬝ᵥ x) '' S)
  have hch_sub : convexHull ℝ S ⊆ {x : Fin 2 → ℝ | m ≤ f ⬝ᵥ x ∧ f ⬝ᵥ x ≤ M} :=
    convexHull_min (fun x hx ↦ ⟨csInf_le (bddBelow_dot hS f) ⟨x, hx, rfl⟩,
      le_csSup (bddAbove_dot hS f) ⟨x, hx, rfl⟩⟩) fun x hx y hy a b ha hb hab ↦ by
      rw [Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul]
      exact ⟨by linarith [mul_le_mul_of_nonneg_left hx.1 ha, mul_le_mul_of_nonneg_left hy.1 hb,
        show a * m + b * m = m by linear_combination m * hab],
        by linarith [mul_le_mul_of_nonneg_left hx.2 ha, mul_le_mul_of_nonneg_left hy.2 hb,
          show a * M + b * M = M by linear_combination M * hab]⟩
  have hch_ne : (convexHull ℝ S).Nonempty := hne.mono (subset_convexHull ℝ S)
  have hsup : sSup ((fun x ↦ f ⬝ᵥ x) '' convexHull ℝ S) = M := le_antisymm
    (csSup_le (hch_ne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact (hch_sub hx).2))
    (csSup_le_csSup ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact (hch_sub hx).2⟩
      (hne.image _) (image_mono (subset_convexHull ℝ S)))
  have hinf : sInf ((fun x ↦ f ⬝ᵥ x) '' convexHull ℝ S) = m := le_antisymm
    (csInf_le_csInf ⟨m, by rintro _ ⟨x, hx, rfl⟩; exact (hch_sub hx).1⟩
      (hne.image _) (image_mono (subset_convexHull ℝ S)))
    (le_csInf (hch_ne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact (hch_sub hx).1))
  rw [planarWidth_def, planarWidth_def, hsup, hinf]

private lemma mul_abs_le_planarWidth {P : Set (Fin 2 → ℝ)} (hP : IsCompact P) {ε : ℝ}
    (hε : 0 < ε) (hball : Metric.closedBall (0 : Fin 2 → ℝ) ε ⊆ P - P) (f : Fin 2 → ℝ)
    (i : Fin 2) : ε * |f i| ≤ planarWidth P f := by
  obtain ⟨a, ha, _, _, _⟩ := mem_sub.mp (hball (Metric.mem_closedBall_self hε.le))
  rw [planarWidth_eq_sSup_sub hP ⟨a, ha⟩]
  let x : Fin 2 → ℝ := fun j ↦ if j = i then (if 0 ≤ f i then ε else -ε) else 0
  have hx_ball : x ∈ Metric.closedBall (0 : Fin 2 → ℝ) ε := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hε.le]; intro j
    by_cases hji : j = i
    · subst hji; simp only [x, ↓reduceIte, Real.norm_eq_abs]; split_ifs <;> simp [abs_of_pos hε]
    · simp [x, hji, hε.le]
  have hdot : f ⬝ᵥ x = ε * |f i| := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, dotProduct_fin2, x, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide, mul_zero, add_zero,
      zero_add] <;> split_ifs with h0 <;>
      [rw [abs_of_nonneg h0]; rw [abs_of_neg (not_le.mp h0)];
       rw [abs_of_nonneg h0]; rw [abs_of_neg (not_le.mp h0)]] <;> ring
  exact hdot ▸ le_csSup (bddAbove_dot (isCompact_sub_self hP) f) ⟨x, hball hx_ball, rfl⟩

private lemma exists_closedBall_subset_sub {P : Set (Fin 2 → ℝ)} (hP_int : (interior P).Nonempty) :
    ∃ ε > 0, Metric.closedBall (0 : Fin 2 → ℝ) ε ⊆ P - P := by
  obtain ⟨p, hp⟩ := hP_int
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  refine ⟨δ / 2, half_pos hδ,
    fun x hx ↦ ⟨p + x, hball ?_, p, interior_subset hp, add_sub_cancel_left p x⟩⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
  linarith [show ‖x‖ ≤ δ / 2 by simpa [Metric.mem_closedBall, dist_zero_right] using hx]

/-- Every compact planar set with nonempty interior has strictly positive directional width along
every nonzero linear form `f ≠ 0`. -/
theorem planarWidth_pos_of_interior_nonempty {P : Set (Fin 2 → ℝ)} (hP : IsCompact P)
    (hP_int : (interior P).Nonempty) {f : Fin 2 → ℝ} (hf : f ≠ 0) : 0 < planarWidth P f := by
  obtain ⟨ε, hε, hball⟩ := exists_closedBall_subset_sub hP_int
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, f i ≠ 0 := by by_contra! h; exact hf (funext h)
  exact lt_of_lt_of_le (mul_pos hε (abs_pos.mpr hi)) (mul_abs_le_planarWidth hP hε hball f i)

private lemma exists_extremePoint_max_dot {P : Set (Fin 2 → ℝ)} (hP_cpt : IsCompact P)
    (hne : P.Nonempty) (f : Fin 2 → ℝ) (hf : f ≠ 0) :
    ∃ z ∈ P.extremePoints ℝ, f ⬝ᵥ z = sSup ((fun x ↦ f ⬝ᵥ x) '' P) := by
  set M := sSup ((fun x ↦ f ⬝ᵥ x) '' P)
  obtain ⟨x₀, hx₀, hx₀M⟩ := exists_sSup_dot hP_cpt hne f
  let g : Fin 2 → ℝ := ![-f 1, f 0]
  obtain ⟨z, ⟨hzP, hzM⟩, hz_max⟩ := (hP_cpt.inter_right
    (isClosed_eq (continuous_dotProduct_left f) continuous_const)).exists_isMaxOn
    ⟨x₀, hx₀, hx₀M⟩ (continuous_dotProduct_left g).continuousOn
  refine ⟨z, ⟨hzP, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩, hzM⟩
  obtain ⟨hf1, hf2⟩ := convex_comb_eq_of_le ha hb hab
    (le_csSup (bddAbove_dot hP_cpt f) ⟨x₁, hx₁, rfl⟩)
    (le_csSup (bddAbove_dot hP_cpt f) ⟨x₂, hx₂, rfl⟩) (by
      rw [← hzM, ← hcomb, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul])
  dsimp only at hf1 hf2
  have hg_eq : a * (g ⬝ᵥ x₁) + b * (g ⬝ᵥ x₂) = g ⬝ᵥ z := by
    rw [← hcomb, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  obtain ⟨hgz1, _⟩ := convex_comb_eq_of_le ha hb hab (hz_max ⟨hx₁, hf1⟩) (hz_max ⟨hx₂, hf2⟩) hg_eq
  dsimp only at hgz1
  have hsub_perp : f 0 * (x₁ - z) 1 - f 1 * (x₁ - z) 0 = 0 := by
    have h0 : g ⬝ᵥ (x₁ - z) = 0 := by rw [dotProduct_sub, hgz1, sub_self]
    simp only [g, dotProduct_fin2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h0; linarith
  exact sub_eq_zero.mp (eq_zero_of_perp_dot_zero hf hsub_perp
    (by rw [dotProduct_sub, hf1, hzM, sub_self]))

/-- For any nonempty compact planar set `P` and linear form `f`, the minimum, maximum, and
`planarWidth P f` are attained at extreme points of `P`. -/
theorem exists_mem_extremePoints_planarWidth_eq {P : Set (Fin 2 → ℝ)} (hP : IsCompact P)
    (hne : P.Nonempty) (f : Fin 2 → ℝ) :
    ∃ a ∈ P.extremePoints ℝ, ∃ b ∈ P.extremePoints ℝ,
      f ⬝ᵥ a = sInf ((fun x ↦ f ⬝ᵥ x) '' P) ∧ f ⬝ᵥ b = sSup ((fun x ↦ f ⬝ᵥ x) '' P) ∧
      planarWidth P f = f ⬝ᵥ b - f ⬝ᵥ a := by
  by_cases hf : f = 0
  · subst hf
    obtain ⟨z, hz, _⟩ := exists_extremePoint_max_dot hP hne ![1, 0]
      (fun h ↦ by have := congrFun h 0; norm_num at this)
    have himg : ((fun x : Fin 2 → ℝ ↦ (0 : Fin 2 → ℝ) ⬝ᵥ x) '' P) = {0} := by
      ext y; simp only [zero_dotProduct, mem_image, mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ let ⟨x, hx⟩ := hne; ⟨x, hx, h.symm⟩⟩
    exact ⟨z, hz, z, hz, by rw [himg, csInf_singleton, zero_dotProduct],
      by rw [himg, csSup_singleton, zero_dotProduct], by simp⟩
  · obtain ⟨b, hb, hb_eq⟩ := exists_extremePoint_max_dot hP hne f hf
    obtain ⟨a, ha, ha_eq⟩ := exists_extremePoint_max_dot hP hne (-f) (neg_ne_zero.mpr hf)
    have ha_min : f ⬝ᵥ a = sInf ((fun x ↦ f ⬝ᵥ x) '' P) := by
      rw [neg_dot_image, Real.sSup_neg, neg_dotProduct] at ha_eq; linarith
    exact ⟨a, ha, b, hb, ha_min, hb_eq, by rw [planarWidth_def, hb_eq, ha_min]⟩

/-- For a nonempty finite set `S : Finset (Fin 2 → ℝ)`, the extrema and `planarWidth` on
`convexHull ℝ ↑S` are attained at points of `S` that are extreme points of `convexHull ℝ ↑S`. -/
theorem exists_mem_finset_planarWidth_eq {S : Finset (Fin 2 → ℝ)} (hS : S.Nonempty)
    (f : Fin 2 → ℝ) :
    ∃ a ∈ S, ∃ b ∈ S,
      a ∈ (convexHull ℝ (S : Set (Fin 2 → ℝ))).extremePoints ℝ ∧
      b ∈ (convexHull ℝ (S : Set (Fin 2 → ℝ))).extremePoints ℝ ∧
      f ⬝ᵥ a = sInf ((fun x ↦ f ⬝ᵥ x) '' convexHull ℝ (S : Set (Fin 2 → ℝ))) ∧
      f ⬝ᵥ b = sSup ((fun x ↦ f ⬝ᵥ x) '' convexHull ℝ (S : Set (Fin 2 → ℝ))) ∧
      planarWidth (convexHull ℝ (S : Set (Fin 2 → ℝ))) f = f ⬝ᵥ b - f ⬝ᵥ a := by
  obtain ⟨a, ha_ext, b, hb_ext, ha_eq, hb_eq, hw⟩ := exists_mem_extremePoints_planarWidth_eq
    (S.finite_toSet.isCompact_convexHull ℝ)
    ((Finset.coe_nonempty.mpr hS).mono (subset_convexHull ℝ _)) f
  exact ⟨a, Finset.mem_coe.mp (extremePoints_convexHull_subset ha_ext),
    b, Finset.mem_coe.mp (extremePoints_convexHull_subset hb_ext),
    ha_ext, hb_ext, ha_eq, hb_eq, hw⟩

end PlanarWidth

/-! ### 2. Bárány–Füredi Longest-Chord Vertex Lemma and Vertex Deletion -/

section LongestChord

private lemma exists_longest_chord_attained {P : Set (Fin 2 → ℝ)} (hP_cpt : IsCompact P)
    (hP_ne : P.Nonempty) {u : Fin 2 → ℝ} (hu : u ≠ 0) :
    let L := sSup {t : ℝ | 0 ≤ t ∧ ∃ x ∈ P, x + t • u ∈ P}
    0 ≤ L ∧ (∀ t : ℝ, 0 ≤ t → (∃ x ∈ P, x + t • u ∈ P) → t ≤ L) ∧ ∃ a ∈ P, a + L • u ∈ P := by
  intro L
  set p : (Fin 2 → ℝ) → ℝ := fun x ↦ u 0 * x 1 - u 1 * x 0
  have hu2_pos : 0 < u ⬝ᵥ u := dot_self_pos hu
  have hp_cont : Continuous p := by
    change Continuous (fun x : Fin 2 → ℝ ↦ u 0 * x 1 - u 1 * x 0); fun_prop
  set D : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
    {ab ∈ P ×ˢ P | p (ab.2 - ab.1) = 0 ∧ 0 ≤ u ⬝ᵥ (ab.2 - ab.1)}
  have hD_cpt : IsCompact D := (hP_cpt.prod hP_cpt).inter_right
    ((isClosed_eq (hp_cont.comp (continuous_snd.sub continuous_fst)) continuous_const).inter
      (isClosed_le continuous_const
        ((continuous_dotProduct_left u).comp (continuous_snd.sub continuous_fst))))
  obtain ⟨x₀, hx₀⟩ := hP_ne
  let lenFn : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun ab ↦ (u ⬝ᵥ (ab.2 - ab.1)) / (u ⬝ᵥ u)
  obtain ⟨ab_max, hab_mem, hab_max⟩ := hD_cpt.exists_isMaxOn
    ⟨(x₀, x₀), ⟨hx₀, hx₀⟩, by simp [p], by simp⟩
    (((continuous_dotProduct_left u).comp
      (continuous_snd.sub continuous_fst)).div_const _).continuousOn
  set L₀ := lenFn ab_max
  have hL₀_att : ab_max.1 + L₀ • u ∈ P := by
    rw [show ab_max.1 + L₀ • u = ab_max.2 by
      rw [← eq_smul_of_perp_zero hu hab_mem.2.1, add_sub_cancel]]
    exact hab_mem.1.2
  have hL₀_mem : L₀ ∈ {t : ℝ | 0 ≤ t ∧ ∃ x ∈ P, x + t • u ∈ P} :=
    ⟨div_nonneg hab_mem.2.2 hu2_pos.le, ab_max.1, hab_mem.1.1, hL₀_att⟩
  have hL₀_ub : ∀ t ∈ {t : ℝ | 0 ≤ t ∧ ∃ x ∈ P, x + t • u ∈ P}, t ≤ L₀ := by
    rintro t ⟨ht, x, hx, hxt⟩
    have hval : lenFn (x, x + t • u) = t := by
      simp only [lenFn, add_sub_cancel_left, dotProduct_smul, smul_eq_mul]
      exact mul_div_cancel_right₀ t hu2_pos.ne'
    exact hval ▸ hab_max ⟨⟨hx, hxt⟩,
      by rw [add_sub_cancel_left]; simp only [p, Pi.smul_apply, smul_eq_mul]; ring,
      by rw [add_sub_cancel_left, dotProduct_smul, smul_eq_mul]; exact mul_nonneg ht hu2_pos.le⟩
  have hL_eq : L = L₀ := le_antisymm (csSup_le ⟨L₀, hL₀_mem⟩ hL₀_ub) (le_csSup ⟨L₀, hL₀_ub⟩ hL₀_mem)
  exact ⟨hL_eq ▸ div_nonneg hab_mem.2.2 hu2_pos.le, fun t ht hex ↦ hL_eq ▸ hL₀_ub t ⟨ht, hex⟩,
    ab_max.1, hab_mem.1.1, hL_eq ▸ hL₀_att⟩

private lemma exists_transverse_openSegment {P : Set (Fin 2 → ℝ)} {u c : Fin 2 → ℝ} (hu : u ≠ 0)
    (hcP : c ∈ P) (hnot : c ∉ P.extremePoints ℝ)
    (hq_ext : (∀ x ∈ P, u 0 * x 1 - u 1 * x 0 = u 0 * c 1 - u 1 * c 0 → u ⬝ᵥ c ≤ u ⬝ᵥ x) ∨
      (∀ x ∈ P, u 0 * x 1 - u 1 * x 0 = u 0 * c 1 - u 1 * c 0 → u ⬝ᵥ x ≤ u ⬝ᵥ c)) :
    ∃ w₁ ∈ P, ∃ w₂ ∈ P, ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      u 0 * w₁ 1 - u 1 * w₁ 0 < u 0 * c 1 - u 1 * c 0 ∧
      u 0 * c 1 - u 1 * c 0 < u 0 * w₂ 1 - u 1 * w₂ 0 ∧ c = (1 - α) • w₁ + α • w₂ := by
  set p : (Fin 2 → ℝ) → ℝ := fun x ↦ u 0 * x 1 - u 1 * x 0
  rw [mem_extremePoints_iff_left] at hnot; push Not at hnot
  obtain ⟨w₁, hw₁, w₂, hw₂, ⟨a, b, ha, hb, hab, hcomb⟩, hw₁_ne⟩ := hnot hcP
  have hpc_eq : a * p w₁ + b * p w₂ = p c := by
    rw [← hcomb]; simp only [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hpw₁_ne : p w₁ ≠ p c := fun hp1 ↦ by
    have hp2 : p w₂ = p c := sub_eq_zero.mp ((mul_eq_zero.mp (show b * (p w₂ - p c) = 0 by
      linear_combination hpc_eq - a * hp1 - p c * hab)).resolve_left hb.ne')
    have hqc_eq : a * (u ⬝ᵥ w₁) + b * (u ⬝ᵥ w₂) = u ⬝ᵥ c := by
      rw [← hcomb, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hq1 : u ⬝ᵥ w₁ = u ⬝ᵥ c := by
      rcases hq_ext with hmin | hmax
      · exact (convex_comb_eq_of_ge ha hb hab (hmin w₁ hw₁ hp1) (hmin w₂ hw₂ hp2) hqc_eq).1
      · exact (convex_comb_eq_of_le ha hb hab (hmax w₁ hw₁ hp1) (hmax w₂ hw₂ hp2) hqc_eq).1
    have hdiff_p : u 0 * (w₁ - c) 1 - u 1 * (w₁ - c) 0 = 0 := by
      change p (w₁ - c) = 0; have : p (w₁ - c) = p w₁ - p c := by simp [p]; ring
      linarith
    exact hw₁_ne (sub_eq_zero.mp (eq_zero_of_perp_dot_zero hu hdiff_p
      (by rw [dotProduct_sub, hq1, sub_self])))
  rcases lt_or_gt_of_ne hpw₁_ne with hlt | hgt
  · have hgt2 : p c < p w₂ := by
      have : b * (p w₂ - p c) = a * (p c - p w₁) := by linear_combination hpc_eq - p c * hab
      nlinarith [mul_pos ha (sub_pos.mpr hlt)]
    exact ⟨w₁, hw₁, w₂, hw₂, b, hb, by linarith, hlt, hgt2,
      by rw [← hcomb, show 1 - b = a by linarith]⟩
  · have hlt2 : p w₂ < p c := by
      have : b * (p c - p w₂) = a * (p w₁ - p c) := by linear_combination -hpc_eq + p c * hab
      nlinarith [mul_pos ha (sub_pos.mpr hgt)]
    exact ⟨w₂, hw₂, w₁, hw₁, a, ha, by linarith, hlt2, hgt,
      by rw [← hcomb, show 1 - a = b by linarith, add_comm]⟩

/-- **Bárány–Füredi Longest-Chord Vertex Lemma**: for any nonempty compact convex planar set
`P ⊆ ℝ²` and nonzero direction `u ≠ 0`, the maximum chord length
`L = sSup {t : ℝ | 0 ≤ t ∧ ∃ x ∈ P, x + t • u ∈ P}` is nonnegative, attained as a global maximum,
and realized by a chord with an extreme point of `P` as one endpoint. -/
theorem exists_extremePoint_longest_chord {P : Set (Fin 2 → ℝ)} (hP_cpt : IsCompact P)
    (hP_conv : Convex ℝ P) (hP_ne : P.Nonempty) {u : Fin 2 → ℝ} (hu : u ≠ 0) :
    let L := sSup {t : ℝ | 0 ≤ t ∧ ∃ x ∈ P, x + t • u ∈ P}
    0 ≤ L ∧ (∀ t : ℝ, 0 ≤ t → (∃ x ∈ P, x + t • u ∈ P) → t ≤ L) ∧
    ∃ z ∈ P.extremePoints ℝ, z + L • u ∈ P ∨ z - L • u ∈ P := by
  intro L
  obtain ⟨hL_nonneg, hL_ub, a_init, ha_init, hb_init⟩ :=
    exists_longest_chord_attained hP_cpt hP_ne hu
  refine ⟨hL_nonneg, hL_ub, ?_⟩
  by_cases hL0 : L = 0
  · obtain ⟨z, hz, _⟩ := exists_extremePoint_max_dot hP_cpt hP_ne u hu
    exact ⟨z, hz, Or.inl (by rw [hL0, zero_smul, add_zero]; exact hz.1)⟩
  have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL0)
  set p : (Fin 2 → ℝ) → ℝ := fun x ↦ u 0 * x 1 - u 1 * x 0
  have hu2_pos : 0 < u ⬝ᵥ u := dot_self_pos hu
  have hp_cont : Continuous p := by
    change Continuous (fun x : Fin 2 → ℝ ↦ u 0 * x 1 - u 1 * x 0); fun_prop
  have hp_sub : ∀ x y, p (x - y) = p x - p y := fun x y ↦ by simp [p]; ring
  set M : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := {ab ∈ P ×ˢ P | ab.2 - ab.1 = L • u}
  have hM_cpt : IsCompact M := (hP_cpt.prod hP_cpt).inter_right
    (isClosed_eq (continuous_snd.sub continuous_fst) continuous_const)
  obtain ⟨⟨a₀, b₀⟩, ⟨⟨ha₀P, hb₀P⟩, hba₀⟩, hM_max⟩ := hM_cpt.exists_isMaxOn
    ⟨(a_init, a_init + L • u), ⟨ha_init, hb_init⟩, add_sub_cancel_left _ _⟩
    (hp_cont.comp continuous_fst).continuousOn
  have ha₀P' : a₀ ∈ P := ha₀P; have hb₀P' : b₀ ∈ P := hb₀P; have hba₀' : b₀ - a₀ = L • u := hba₀
  have hpb₀ : p b₀ = p a₀ := by
    have : p (b₀ - a₀) = 0 := by rw [hba₀']; simp only [p, Pi.smul_apply, smul_eq_mul]; ring
    rw [hp_sub] at this; linarith
  have hq_ba₀ : u ⬝ᵥ (b₀ - a₀) = L * (u ⬝ᵥ u) := by rw [hba₀', dotProduct_smul, smul_eq_mul]
  have h_slice_le : ∀ x ∈ P, ∀ y ∈ P, p x = p y → u ⬝ᵥ (y - x) ≤ L * (u ⬝ᵥ u) :=
    fun x hx y hy hpxy ↦ by
      by_contra! hgt
      have hdiff_p : u 0 * (y - x) 1 - u 1 * (y - x) 0 = 0 := by
        change p (y - x) = 0; rw [hp_sub, hpxy, sub_self]
      have ht_gt : L < (u ⬝ᵥ (y - x)) / (u ⬝ᵥ u) := (lt_div_iff₀ hu2_pos).mpr hgt
      have hxt : x + ((u ⬝ᵥ (y - x)) / (u ⬝ᵥ u)) • u ∈ P := by
        rw [show x + ((u ⬝ᵥ (y - x)) / (u ⬝ᵥ u)) • u = y by
          rw [← eq_smul_of_perp_zero hu hdiff_p, add_sub_cancel]]; exact hy
      linarith [hL_ub _ (by linarith) ⟨x, hx, hxt⟩]
  have ha₀_min : ∀ x ∈ P, p x = p a₀ → u ⬝ᵥ a₀ ≤ u ⬝ᵥ x := fun x hx hpx ↦ by
    have hle := h_slice_le x hx b₀ hb₀P' (hpx.trans hpb₀.symm)
    rw [dotProduct_sub] at hle hq_ba₀; linarith
  have hb₀_max : ∀ x ∈ P, p x = p b₀ → u ⬝ᵥ x ≤ u ⬝ᵥ b₀ := fun x hx hpx ↦ by
    have hle := h_slice_le a₀ ha₀P' x hx (hpb₀.symm.trans hpx.symm)
    rw [dotProduct_sub] at hle hq_ba₀; linarith
  by_cases ha_ext : a₀ ∈ P.extremePoints ℝ
  · exact ⟨a₀, ha_ext, Or.inl (by rwa [show a₀ + L • u = b₀ by rw [← hba₀', add_sub_cancel]])⟩
  by_cases hb_ext : b₀ ∈ P.extremePoints ℝ
  · exact ⟨b₀, hb_ext, Or.inr (by rwa [show b₀ - L • u = a₀ by rw [← hba₀', sub_sub_cancel]])⟩
  exfalso
  obtain ⟨x₁, hx₁, x₂, hx₂, α, hα0, hα1, hpx₁, hpx₂, ha₀_eq⟩ :=
    exists_transverse_openSegment hu ha₀P' ha_ext (Or.inl ha₀_min)
  obtain ⟨y₁, hy₁, y₂, hy₂, β, hβ0, hβ1, hpy₁, hpy₂, hb₀_eq⟩ :=
    exists_transverse_openSegment hu hb₀P' hb_ext (Or.inr hb₀_max)
  set dx : ℝ := p x₂ - p x₁; set dy : ℝ := p y₂ - p y₁
  have hdx_pos : 0 < dx := sub_pos.mpr (hpx₁.trans hpx₂)
  have hdy_pos : 0 < dy := sub_pos.mpr (hpy₁.trans hpy₂)
  set w : Fin 2 → ℝ := (1 / dy) • (y₂ - y₁) - (1 / dx) • (x₂ - x₁)
  have hpw : u 0 * w 1 - u 1 * w 0 = 0 := by
    change p w = 0
    rw [show p w = (1 / dy) * dy - (1 / dx) * dx by
      simp only [w, p, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dy, dx]; ring,
      one_div_mul_cancel hdy_pos.ne', one_div_mul_cancel hdx_pos.ne', sub_self]
  set c : ℝ := (u ⬝ᵥ w) / (u ⬝ᵥ u)
  have hw_eq : w = c • u := eq_smul_of_perp_zero hu hpw
  set δ : ℝ := min (dx * min α (1 - α)) (min (dy * min β (1 - β)) (L / (|c| + 1)))
  have hδ_pos : 0 < δ := lt_min (mul_pos hdx_pos (lt_min hα0 (sub_pos.mpr hα1)))
    (lt_min (mul_pos hdy_pos (lt_min hβ0 (sub_pos.mpr hβ1))) (div_pos hL_pos (by positivity)))
  have hδ_x : δ / dx ≤ min α (1 - α) := (div_le_iff₀' hdx_pos).mpr (min_le_left _ _)
  have hδ_y : δ / dy ≤ min β (1 - β) := (div_le_iff₀' hdy_pos).mpr
    ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_c : δ * |c| ≤ L := by
    have h4 : δ * (|c| + 1) ≤ L := (le_div_iff₀ (by positivity : (0 : ℝ) < |c| + 1)).mp
      ((min_le_right _ _).trans (min_le_right _ _))
    nlinarith [hδ_pos]
  have hseg_shift : ∀ {z₁ z₂ z₀ : Fin 2 → ℝ} {γ s : ℝ}, z₁ ∈ P → z₂ ∈ P →
      z₀ = (1 - γ) • z₁ + γ • z₂ → |s| ≤ min γ (1 - γ) → z₀ + s • (z₂ - z₁) ∈ P :=
    fun {z₁ z₂ z₀ γ s} hz₁ hz₂ hz₀ hs ↦ by
      obtain ⟨hs1, _⟩ := abs_le.mp (hs.trans (min_le_left _ _))
      obtain ⟨_, hs4⟩ := abs_le.mp (hs.trans (min_le_right _ _))
      rw [show z₀ + s • (z₂ - z₁) = (1 - (γ + s)) • z₁ + (γ + s) • z₂ by rw [hz₀]; module]
      exact hP_conv hz₁ hz₂ (by linarith) (by linarith) (by ring)
  set a_pos : Fin 2 → ℝ := a₀ + (δ / dx) • (x₂ - x₁)
  set a_neg : Fin 2 → ℝ := a₀ + (-(δ / dx)) • (x₂ - x₁)
  set b_pos : Fin 2 → ℝ := b₀ + (δ / dy) • (y₂ - y₁)
  set b_neg : Fin 2 → ℝ := b₀ + (-(δ / dy)) • (y₂ - y₁)
  have ha_pos_P : a_pos ∈ P := hseg_shift hx₁ hx₂ ha₀_eq
    (by rwa [abs_of_pos (div_pos hδ_pos hdx_pos)])
  have ha_neg_P : a_neg ∈ P := hseg_shift hx₁ hx₂ ha₀_eq
    (by rwa [abs_neg, abs_of_pos (div_pos hδ_pos hdx_pos)])
  have hb_pos_P : b_pos ∈ P := hseg_shift hy₁ hy₂ hb₀_eq
    (by rwa [abs_of_pos (div_pos hδ_pos hdy_pos)])
  have hb_neg_P : b_neg ∈ P := hseg_shift hy₁ hy₂ hb₀_eq
    (by rwa [abs_neg, abs_of_pos (div_pos hδ_pos hdy_pos)])
  have hdiff_pos : b_pos - a_pos = (L + δ * c) • u := by
    rw [show b_pos - a_pos = (b₀ - a₀) + δ • w by
      simp only [b_pos, a_pos, w, div_eq_mul_inv, one_mul, smul_sub, smul_smul]; module,
      hba₀', hw_eq, smul_smul, ← add_smul]
  have hdiff_neg : b_neg - a_neg = (L - δ * c) • u := by
    rw [show b_neg - a_neg = (b₀ - a₀) - δ • w by
      simp only [b_neg, a_neg, w, neg_smul, div_eq_mul_inv, one_mul, smul_sub, smul_smul]; module,
      hba₀', hw_eq, smul_smul, ← sub_smul]
  have hpos_le : L + δ * c ≤ L := hL_ub _ (by nlinarith [neg_abs_le c, hδ_pos, hδ_c])
    ⟨a_pos, ha_pos_P, by rw [← hdiff_pos, add_sub_cancel]; exact hb_pos_P⟩
  have hneg_le : L - δ * c ≤ L := hL_ub _ (by nlinarith [le_abs_self c, hδ_pos, hδ_c])
    ⟨a_neg, ha_neg_P, by rw [← hdiff_neg, add_sub_cancel]; exact hb_neg_P⟩
  have hab_pos_M : (a_pos, b_pos) ∈ M :=
    ⟨⟨ha_pos_P, hb_pos_P⟩, by rw [hdiff_pos, show δ * c = 0 by linarith, add_zero]⟩
  have hp_apos : p a_pos = p a₀ + δ := by
    rw [show p a_pos = p a₀ + (δ / dx) * dx by
      simp only [a_pos, p, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dx]; ring,
      div_mul_cancel₀ δ hdx_pos.ne']
  linarith [show p a_pos ≤ p a₀ from hM_max hab_pos_M]

/-- Finite-polytope specialization of the Bárány–Füredi longest-chord vertex lemma. -/
theorem exists_mem_finset_longest_chord {S : Finset (Fin 2 → ℝ)} (hS : S.Nonempty)
    {u : Fin 2 → ℝ} (hu : u ≠ 0) :
    let P := convexHull ℝ (S : Set (Fin 2 → ℝ))
    let L := sSup {t : ℝ | 0 ≤ t ∧ ∃ x ∈ P, x + t • u ∈ P}
    0 ≤ L ∧ (∀ t : ℝ, 0 ≤ t → (∃ x ∈ P, x + t • u ∈ P) → t ≤ L) ∧
    ∃ z ∈ S, z ∈ P.extremePoints ℝ ∧ (z + L • u ∈ P ∨ z - L • u ∈ P) := by
  intro P L
  obtain ⟨hL0, hLub, z, hz_ext, hz_chord⟩ := exists_extremePoint_longest_chord
    (S.finite_toSet.isCompact_convexHull ℝ) (convex_convexHull ℝ _)
    ((Finset.coe_nonempty.mpr hS).mono (subset_convexHull ℝ _)) hu
  exact ⟨hL0, hLub, z, Finset.mem_coe.mp (extremePoints_convexHull_subset hz_ext), hz_ext, hz_chord⟩

/-- If `A : Finset (Fin 2 → ℤ)` is lattice-convex, `v ≠ 0`, `s : ℕ`, and
`(s : ℝ) • (fun i ↦ (v i : ℝ)) ∈ P - P` (`P = convexHull ℝ ((fun z i ↦ (z i : ℝ)) '' ↑A)`),
then some extreme vertex `z ∈ A` satisfies `z + s • v ∈ A` or `z - s • v ∈ A`. -/
theorem exists_vertex_chord_of_smul_mem_sub {A : Finset (Fin 2 → ℤ)}
    (hA_conv :
      convexHull ℝ ((fun z : Fin 2 → ℤ ↦ fun i ↦ (z i : ℝ)) '' (A : Set (Fin 2 → ℤ))) ∩
        Set.range (fun z : Fin 2 → ℤ ↦ fun i ↦ (z i : ℝ)) =
      (fun z : Fin 2 → ℤ ↦ fun i ↦ (z i : ℝ)) '' (A : Set (Fin 2 → ℤ)))
    {v : Fin 2 → ℤ} (hv : v ≠ 0) (s : ℕ)
    (hmem : (s : ℝ) • (fun i ↦ (v i : ℝ)) ∈
      convexHull ℝ ((fun z : Fin 2 → ℤ ↦ fun i ↦ (z i : ℝ)) '' (A : Set (Fin 2 → ℤ))) -
      convexHull ℝ ((fun z : Fin 2 → ℤ ↦ fun i ↦ (z i : ℝ)) '' (A : Set (Fin 2 → ℤ)))) :
    ∃ z ∈ A, (fun i ↦ (z i : ℝ)) ∈
        (convexHull ℝ ((fun z : Fin 2 → ℤ ↦ fun i ↦ (z i : ℝ)) ''
          (A : Set (Fin 2 → ℤ)))).extremePoints ℝ ∧
      (z + (s : ℤ) • v ∈ A ∨ z - (s : ℤ) • v ∈ A) := by
  set cast : (Fin 2 → ℤ) → (Fin 2 → ℝ) := fun z i ↦ (z i : ℝ)
  set P := convexHull ℝ (cast '' (A : Set (Fin 2 → ℤ)))
  obtain ⟨y, hyP, x, hxP, hxy⟩ := mem_sub.mp hmem
  have hP_conv : Convex ℝ P := convex_convexHull ℝ _
  obtain ⟨_, hLub, w, hw_ext, hw_chord⟩ := exists_extremePoint_longest_chord
    ((A.finite_toSet.image cast).isCompact_convexHull ℝ) hP_conv ⟨x, hxP⟩
    (intCastVec_ne_zero hv)
  set L := sSup {t : ℝ | 0 ≤ t ∧ ∃ a ∈ P, a + t • cast v ∈ P}
  obtain ⟨z, hzA, rfl⟩ := extremePoints_convexHull_subset hw_ext
  have hzA' : z ∈ A := Finset.mem_coe.mp hzA
  have hs_le_L : (s : ℝ) ≤ L := hLub (s : ℝ) (Nat.cast_nonneg s)
    ⟨x, hxP, by rw [show x + (s : ℝ) • cast v = y by rw [← hxy, add_sub_cancel]]; exact hyP⟩
  refine ⟨z, hzA', hw_ext, ?_⟩
  by_cases hs0 : s = 0
  · subst hs0; exact Or.inl (by simpa using hzA')
  have hL_pos : 0 < L := lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs0)) hs_le_L
  set t : ℝ := (s : ℝ) / L
  have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg s) hL_pos.le
  have ht1 : t ≤ 1 := (div_le_one hL_pos).mpr hs_le_L
  have pull_step : ∀ σ : ℤ, cast z + (σ : ℝ) • (L • cast v) ∈ P →
      z + σ • ((s : ℤ) • v) ∈ A := fun σ hend ↦ by
    have hmemP : cast (z + σ • ((s : ℤ) • v)) ∈ P := by
      have hcomb : cast (z + σ • ((s : ℤ) • v)) =
          (1 - t) • cast z + t • (cast z + (σ : ℝ) • (L • cast v)) := by
        ext i
        simp only [cast, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
          Int.cast_natCast]
        have htL : t * L = (s : ℝ) := div_mul_cancel₀ _ hL_pos.ne'
        linear_combination -(σ : ℝ) * (v i : ℝ) * htL
      exact hcomb ▸ hP_conv hw_ext.1 hend (by linarith) ht0 (by ring)
    obtain ⟨u, hu, heq⟩ : cast (z + σ • ((s : ℤ) • v)) ∈
        cast '' (A : Set (Fin 2 → ℤ)) := by rw [← hA_conv]; exact ⟨hmemP, _, rfl⟩
    exact (intCastVec_injective heq) ▸ Finset.mem_coe.mp hu
  rcases hw_chord with hplus | hminus
  · exact Or.inl (by simpa using pull_step 1 (by simpa using hplus))
  · exact Or.inr (by
      simpa [sub_eq_add_neg] using pull_step (-1) (by simpa [sub_eq_add_neg] using hminus))

/-- **Discrete lattice-chord vertex lemma**: if `A : Finset (Fin 2 → ℤ)` is lattice-convex,
`v ≠ 0`, and `x, y ∈ A` satisfy `y - x = k • v` with `s ≤ k.natAbs`, then some extreme vertex
`z ∈ A` satisfies `z + s • v ∈ A` or `z - s • v ∈ A`. -/
theorem exists_vertex_chord_of_sub_mem {A : Finset (Fin 2 → ℤ)}
    (hA_conv :
      convexHull ℝ ((fun z : Fin 2 → ℤ ↦ fun i ↦ (z i : ℝ)) '' (A : Set (Fin 2 → ℤ))) ∩
        Set.range (fun z : Fin 2 → ℤ ↦ fun i ↦ (z i : ℝ)) =
      (fun z : Fin 2 → ℤ ↦ fun i ↦ (z i : ℝ)) '' (A : Set (Fin 2 → ℤ)))
    {v : Fin 2 → ℤ} (hv : v ≠ 0) {s : ℕ} {x y : Fin 2 → ℤ} (hx : x ∈ A) (hy : y ∈ A)
    {k : ℤ} (hk : s ≤ k.natAbs) (hsub : y - x = k • v) :
    ∃ z ∈ A, (fun i ↦ (z i : ℝ)) ∈
        (convexHull ℝ ((fun z : Fin 2 → ℤ ↦ fun i ↦ (z i : ℝ)) ''
          (A : Set (Fin 2 → ℤ)))).extremePoints ℝ ∧
      (z + (s : ℤ) • v ∈ A ∨ z - (s : ℤ) • v ∈ A) := by
  set cast : (Fin 2 → ℤ) → (Fin 2 → ℝ) := fun z i ↦ (z i : ℝ)
  set P := convexHull ℝ (cast '' (A : Set (Fin 2 → ℤ)))
  have hxP : cast x ∈ P := subset_convexHull ℝ _ ⟨x, Finset.mem_coe.mpr hx, rfl⟩
  have hyP : cast y ∈ P := subset_convexHull ℝ _ ⟨y, Finset.mem_coe.mpr hy, rfl⟩
  have hP_conv : Convex ℝ P := convex_convexHull ℝ _
  have h0_sub : (0 : Fin 2 → ℝ) ∈ P - P := ⟨cast x, hxP, cast x, hxP, sub_self _⟩
  refine exists_vertex_chord_of_smul_mem_sub hA_conv hv s ?_
  by_cases hs0 : s = 0
  · subst hs0; rw [Nat.cast_zero, zero_smul]; exact h0_sub
  have hk_pos : (0 : ℝ) < (k.natAbs : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.pos_of_ne_zero hs0) hk)
  set t : ℝ := (s : ℝ) / (k.natAbs : ℝ)
  have hnat_mem : ((k.natAbs : ℝ) • cast v) ∈ P - P := by
    rcases le_total 0 k with hk0 | hk0
    · have hcast : (k.natAbs : ℝ) = (k : ℝ) := by
        simpa using congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg hk0)
      exact ⟨cast y, hyP, cast x, hxP, by
        ext i
        have hi := congrFun hsub i
        simp only [cast, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
        rw [hcast]; exact_mod_cast hi⟩
    · have hcast : (k.natAbs : ℝ) = -(k : ℝ) := by
        simpa using congrArg (Int.cast (R := ℝ)) (Int.ofNat_natAbs_of_nonpos hk0)
      exact ⟨cast x, hxP, cast y, hyP, by
        ext i
        have hi := congrFun hsub i
        simp only [cast, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
        have hiR : (y i : ℝ) - (x i : ℝ) = (k : ℝ) * (v i : ℝ) := by exact_mod_cast hi
        rw [hcast]; linarith⟩
  have hcomb : (s : ℝ) • cast v =
      (1 - t) • (0 : Fin 2 → ℝ) + t • ((k.natAbs : ℝ) • cast v) := by
    rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ hk_pos.ne']
  exact hcomb ▸ (hP_conv.sub hP_conv) h0_sub hnat_mem
    (by linarith [(div_le_one hk_pos).mpr (Nat.cast_le.mpr hk)])
    (div_nonneg (Nat.cast_nonneg s) hk_pos.le) (by ring)

/-- Primitive-direction lattice-chord vertex lemma: if `A : Finset (Fin 2 → ℤ)` is lattice-convex
and `x, y ∈ A` satisfy `y - x = (s : ℤ) • u` with `u ≠ 0`, then some extreme vertex `z ∈ A`
satisfies `z + s • primitiveDir u ∈ A` or `z - s • primitiveDir u ∈ A`. -/
theorem exists_vertex_primitive_chord_of_sub_mem {A : Finset (Fin 2 → ℤ)}
    (hA_conv :
      convexHull ℝ ((fun z : Fin 2 → ℤ ↦ fun i ↦ (z i : ℝ)) '' (A : Set (Fin 2 → ℤ))) ∩
        Set.range (fun z : Fin 2 → ℤ ↦ fun i ↦ (z i : ℝ)) =
      (fun z : Fin 2 → ℤ ↦ fun i ↦ (z i : ℝ)) '' (A : Set (Fin 2 → ℤ)))
    {u : Fin 2 → ℤ} (hu : u ≠ 0) {s : ℕ} {x y : Fin 2 → ℤ} (hx : x ∈ A) (hy : y ∈ A)
    (hsub : y - x = (s : ℤ) • u) :
    ∃ z ∈ A, (fun i ↦ (z i : ℝ)) ∈
        (convexHull ℝ ((fun z : Fin 2 → ℤ ↦ fun i ↦ (z i : ℝ)) ''
          (A : Set (Fin 2 → ℤ)))).extremePoints ℝ ∧
      (z + (s : ℤ) • primitiveDir u ∈ A ∨ z - (s : ℤ) • primitiveDir u ∈ A) := by
  have hd_pos : 0 < Int.gcd (u 0) (u 1) := by
    have := intLength_pos_of_ne (Ne.symm hu); rwa [intLength_sub_zero] at this
  have hsub' : y - x = ((s : ℤ) * (Int.gcd (u 0) (u 1) : ℤ)) • primitiveDir u := by
    rw [hsub, mul_smul, intLength_smul_primitiveDir]
  have hk : s ≤ ((s : ℤ) * (Int.gcd (u 0) (u 1) : ℤ)).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_right s hd_pos
  exact exists_vertex_chord_of_sub_mem hA_conv (isPrimitiveVec_primitiveDir hu).ne_zero
    hx hy hk hsub'

/-- Deleting an extreme vertex from a lattice-convex finite planar set preserves lattice
convexity. -/
theorem erase_extremePoint_latticeConvex {A : Finset (Fin 2 → ℤ)}
    (hA_conv :
      convexHull ℝ ((fun z : Fin 2 → ℤ ↦ fun i ↦ (z i : ℝ)) '' (A : Set (Fin 2 → ℤ))) ∩
        Set.range (fun z : Fin 2 → ℤ ↦ fun i ↦ (z i : ℝ)) =
      (fun z : Fin 2 → ℤ ↦ fun i ↦ (z i : ℝ)) '' (A : Set (Fin 2 → ℤ)))
    {z : Fin 2 → ℤ}
    (hz : (fun i ↦ (z i : ℝ)) ∈
      (convexHull ℝ ((fun z : Fin 2 → ℤ ↦ fun i ↦ (z i : ℝ)) ''
        (A : Set (Fin 2 → ℤ)))).extremePoints ℝ) :
    convexHull ℝ ((fun z : Fin 2 → ℤ ↦ fun i ↦ (z i : ℝ)) ''
        ((A.erase z : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ))) ∩
      Set.range (fun z : Fin 2 → ℤ ↦ fun i ↦ (z i : ℝ)) =
      (fun z : Fin 2 → ℤ ↦ fun i ↦ (z i : ℝ)) ''
        ((A.erase z : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)) := by
  classical
  set cast : (Fin 2 → ℤ) → (Fin 2 → ℝ) := fun z i ↦ (z i : ℝ)
  set P := convexHull ℝ (cast '' (A : Set (Fin 2 → ℤ)))
  have hch_sub :
      convexHull ℝ (cast '' ((A.erase z : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ))) ⊆
      P \ {cast z} :=
    convexHull_min (by
      rintro _ ⟨w, hw, rfl⟩
      have hw' := Finset.mem_erase.mp (Finset.mem_coe.mp hw)
      exact ⟨subset_convexHull ℝ _ ⟨w, Finset.mem_coe.mpr hw'.2, rfl⟩,
        fun heq ↦ hw'.1 (intCastVec_injective heq)⟩)
      ((convex_convexHull ℝ _).mem_extremePoints_iff_convex_sdiff.mp hz).2
  apply Set.Subset.antisymm
  · rintro _ ⟨hx_ch, ⟨w, rfl⟩⟩
    have hx_sdiff := hch_sub hx_ch
    obtain ⟨w', hw', hweq⟩ : cast w ∈ cast '' (A : Set (Fin 2 → ℤ)) := by
      rw [← hA_conv]; exact ⟨hx_sdiff.1, w, rfl⟩
    have hwA : w ∈ A := (intCastVec_injective hweq) ▸ Finset.mem_coe.mp hw'
    exact ⟨w, Finset.mem_coe.mpr (Finset.mem_erase.mpr
      ⟨fun h ↦ hx_sdiff.2 (by rw [h]; rfl), hwA⟩), rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨subset_convexHull ℝ _ ⟨w, hw, rfl⟩, w, rfl⟩

end LongestChord

/-! ### 3. Ambro–Ito Sharp Planar Width Transference and Lattice-Box Containment -/

section PlanarTransference

private lemma two_thirds_algebraic_core {a u r₁ : ℝ}
    (hr0 : 0 ≤ r₁) (hr1 : r₁ ≤ 1) (ha1 : a ≤ 1) (hu1 : u ≤ 1) (hau : 1 ≤ a + u)
    (har_pos : 0 < a + r₁) :
    (2 / 3 : ℝ) ≤ (a + r₁ * u) / (a + r₁) ∨
    (2 / 3 : ℝ) ≤ (a + r₁ * u) / (1 + u) ∨
    (2 / 3 : ℝ) ≤ (a + r₁ * u) / (a + u + 1 - r₁) := by
  have hu0 : 0 ≤ u := by linarith
  set D₁ : ℝ := 3 * (a + r₁ * u) - 2 * (a + r₁)
  set D₂ : ℝ := 3 * (a + r₁ * u) - 2 * (1 + u)
  set D₃ : ℝ := 3 * (a + r₁ * u) - 2 * (a + u + 1 - r₁)
  have h_core : 0 ≤ D₁ ∨ 0 ≤ D₂ ∨ 0 ≤ D₃ := by
    by_cases hr_half : r₁ ≤ 1 / 2
    · exact Or.inl (by
        rw [show D₁ = (a + u - 1) + (1 - 2 * r₁) * (1 - u) + r₁ * u by simp only [D₁]; ring]
        nlinarith)
    · push Not at hr_half
      by_cases h1 : 0 ≤ D₁
      · exact Or.inl h1
      · by_cases hr_twothirds : r₁ ≤ 2 / 3
        · have hid : (5 - 3 * r₁) * D₁ + (3 * r₁ - 1) * D₂ =
              (6 * r₁ + 2) * (a + u - 1) + 2 * (2 - 3 * r₁) * (1 - r₁) := by
            simp only [D₁, D₂]; ring
          exact Or.inr (Or.inl (by nlinarith))
        · have hid : D₁ + D₃ = 2 * (a + u - 1) + (6 * r₁ - 4) * u := by simp only [D₁, D₃]; ring
          exact Or.inr (Or.inr (by nlinarith))
  rcases h_core with h1 | h2 | h3
  · left; rw [div_le_div_iff₀ (by norm_num) har_pos]; simp only [D₁] at h1; linarith
  · right; left; rw [div_le_div_iff₀ (by norm_num) (by linarith : (0 : ℝ) < 1 + u)]
    simp only [D₂] at h2; linarith
  · right; right; rw [div_le_div_iff₀ (by norm_num) (by linarith : (0 : ℝ) < a + u + 1 - r₁)]
    simp only [D₃] at h3; linarith

private lemma finite_int_planarWidth_le {P : Set (Fin 2 → ℝ)} (hP_cpt : IsCompact P)
    (hP_int : (interior P).Nonempty) (B : ℝ) :
    {f : Fin 2 → ℤ | planarWidth P (fun i ↦ (f i : ℝ)) ≤ B}.Finite := by
  obtain ⟨ε, hε, hball⟩ := exists_closedBall_subset_sub hP_int
  set M : ℤ := ⌈max (B / ε) 0⌉
  refine (Set.Finite.pi fun _ : Fin 2 ↦ Set.finite_Icc (-M) M).subset fun f hf i _ ↦ ?_
  have hle : ε * |(f i : ℝ)| ≤ B :=
    by simpa using (mul_abs_le_planarWidth hP_cpt hε hball (fun i ↦ (f i : ℝ)) i).trans hf
  have habs := abs_le.mp
    (((le_div_iff₀' hε).mpr hle).trans ((le_max_left _ 0).trans (Int.le_ceil _)))
  have h1 : ((-M : ℤ) : ℝ) ≤ (f i : ℝ) := by simpa only [M, Int.cast_neg] using habs.1
  have h2 : (f i : ℝ) ≤ (M : ℝ) := habs.2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private lemma exists_unimodular_min_width_pair {P : Set (Fin 2 → ℝ)} (hP_cpt : IsCompact P)
    (hP_int : (interior P).Nonempty) :
    ∃ f₁ f₂ : Fin 2 → ℤ, (vecDet f₁ f₂).natAbs = 1 ∧
      planarWidth P (fun i ↦ (f₁ i : ℝ)) ≤ planarWidth P (fun i ↦ (f₂ i : ℝ)) ∧
      ∀ f : Fin 2 → ℤ, vecDet f₁ f ≠ 0 →
        planarWidth P (fun i ↦ (f₂ i : ℝ)) ≤ planarWidth P (fun i ↦ (f i : ℝ)) := by
  classical
  set w : (Fin 2 → ℤ) → ℝ := fun f ↦ planarWidth P (fun i ↦ (f i : ℝ))
  have hw_pos : ∀ f : Fin 2 → ℤ, f ≠ 0 → 0 < w f := fun f hf ↦
    planarWidth_pos_of_interior_nonempty hP_cpt hP_int (intCastVec_ne_zero hf)
  have hex_min : ∀ (q : (Fin 2 → ℤ) → Prop) (f₀ : Fin 2 → ℤ), q f₀ →
      ∃ f_min, q f_min ∧ ∀ f, q f → w f_min ≤ w f := fun q f₀ hf₀ ↦ by
    have hfin : {f | q f ∧ w f ≤ w f₀}.Finite :=
      (finite_int_planarWidth_le hP_cpt hP_int (w f₀)).subset fun _ hf ↦ hf.2
    have hf₀_mem : f₀ ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hf₀, le_rfl⟩
    obtain ⟨f_min, hf_mem, hf_le⟩ := hfin.toFinset.exists_min_image w ⟨f₀, hf₀_mem⟩
    refine ⟨f_min, (hfin.mem_toFinset.mp hf_mem).1, fun f hf ↦ ?_⟩
    by_cases hle : w f ≤ w f₀
    · exact hf_le f (hfin.mem_toFinset.mpr ⟨hf, hle⟩)
    · exact (hf_le f₀ hf₀_mem).trans (le_of_not_ge hle)
  obtain ⟨f₁, hf₁_ne, hf₁_min⟩ := hex_min (· ≠ 0) ![1, 0]
    (fun h ↦ by have := congrFun h 0; norm_num at this)
  have hf₁_prim : IsPrimitiveVec f₁ := by
    rw [isPrimitiveVec_iff]
    set d := Int.gcd (f₁ 0) (f₁ 1)
    have hd_pos : 0 < d := by
      have := intLength_pos_of_ne (Ne.symm hf₁_ne); rwa [intLength_sub_zero] at this
    have hg_ne : primitiveDir f₁ ≠ 0 := (isPrimitiveVec_primitiveDir hf₁_ne).ne_zero
    have hfact : (fun i ↦ (f₁ i : ℝ)) = (d : ℝ) • (fun i ↦ ((primitiveDir f₁) i : ℝ)) := by
      ext i; have hi := congrFun (intLength_smul_primitiveDir f₁) i
      simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢; exact_mod_cast hi.symm
    have hwf₁ : w f₁ = (d : ℝ) * w (primitiveDir f₁) := by
      simp only [w, hfact, planarWidth_smul hP_cpt, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
    have : d ≤ 1 := by
      exact_mod_cast (show (d : ℝ) ≤ 1 by
        nlinarith [hf₁_min (primitiveDir f₁) hg_ne, hw_pos (primitiveDir f₁) hg_ne])
    omega
  obtain ⟨g₀, hg₀⟩ := hf₁_prim.exists_bezout
  obtain ⟨f₂₀, hf₂₀_det, hμ₂_min⟩ := hex_min (fun f ↦ vecDet f₁ f ≠ 0) g₀ (by rw [hg₀]; decide)
  set μ₂ : ℝ := w f₂₀
  have hS₂'_fin : {f : Fin 2 → ℤ | vecDet f₁ f ≠ 0 ∧ w f = μ₂}.Finite :=
    (finite_int_planarWidth_le hP_cpt hP_int μ₂).subset fun _ hf ↦ le_of_eq hf.2
  obtain ⟨f₂, hf₂_mem, hf₂_min_det⟩ := hS₂'_fin.toFinset.exists_min_image
    (fun f ↦ (vecDet f₁ f).natAbs) ⟨f₂₀, hS₂'_fin.mem_toFinset.mpr ⟨hf₂₀_det, rfl⟩⟩
  obtain ⟨hf₂_det, hf₂_w⟩ := hS₂'_fin.mem_toFinset.mp hf₂_mem
  have hμ₁_le_μ₂ : w f₁ ≤ μ₂ := hf₂_w ▸ hf₁_min f₂ (fun h ↦ hf₂_det (by rw [h, vecDet_zero_right]))
  have hdet_one : (vecDet f₁ f₂).natAbs = 1 := by
    set d : ℕ := (vecDet f₁ f₂).natAbs
    have hd_pos : 0 < d := Int.natAbs_pos.mpr hf₂_det
    by_contra hd_ne
    have hd_ge2 : 2 ≤ d := by omega
    let g₁ : Fin 2 → ℤ := if 0 < vecDet f₁ f₂ then g₀ else -g₀
    have hdet_g₁ : vecDet f₁ g₁ = if 0 < vecDet f₁ f₂ then 1 else -1 := by
      dsimp only [g₁]; split_ifs <;> simp [hg₀]
    have hdet_f₂_eq : vecDet f₁ f₂ = (d : ℤ) * vecDet f₁ g₁ := by
      rw [hdet_g₁]; split_ifs with hpos
      · rw [mul_one]; exact (Int.natAbs_of_nonneg hpos.le).symm
      · have : (d : ℤ) = -vecDet f₁ f₂ := Int.ofNat_natAbs_of_nonpos (not_lt.mp hpos); linarith
    set k : ℤ := vecDet (f₂ - (d : ℤ) • g₁) g₀
    have hdiff_eq : f₂ - (d : ℤ) • g₁ = k • f₁ := by
      have hcr := vecDet_smul_eq f₁ g₀ (f₂ - (d : ℤ) • g₁)
      rw [hg₀, one_smul, vecDet_sub_right, vecDet_smul_right, hdet_f₂_eq, sub_self, zero_smul,
        add_zero] at hcr
      exact hcr
    set q : ℤ := k / (d : ℤ); set r : ℤ := k % (d : ℤ)
    set m : ℤ := if 2 * r ≤ (d : ℤ) then q else q + 1
    have hmk_le : 2 * |m * (d : ℤ) - k| ≤ (d : ℤ) := by
      have hd_zpos : (0 : ℤ) < (d : ℤ) := by positivity
      have hdiv := Int.mul_ediv_add_emod k (d : ℤ)
      have hr0 := Int.emod_nonneg k hd_zpos.ne'; have hrd := Int.emod_lt_of_pos k hd_zpos
      dsimp only [m]; split_ifs with h2r
      · rw [show q * (d : ℤ) - k = -r by linarith, abs_neg, abs_of_nonneg hr0]; exact h2r
      · rw [show (q + 1) * (d : ℤ) - k = (d : ℤ) - r by linarith, abs_of_nonneg (by linarith)]
        linarith
    set g : Fin 2 → ℤ := g₁ + m • f₁
    have hdet_g : vecDet f₁ g = vecDet f₁ g₁ := by
      rw [vecDet_add_right, vecDet_smul_right, vecDet_self, mul_zero, add_zero]
    have hdet_g_ne : vecDet f₁ g ≠ 0 := by rw [hdet_g, hdet_g₁]; split_ifs <;> decide
    have hdet_g_abs : (vecDet f₁ g).natAbs = 1 := by rw [hdet_g, hdet_g₁]; split_ifs <;> decide
    have hdg : (d : ℤ) • g = (m * (d : ℤ) - k) • f₁ + f₂ := by
      simp only [g, eq_add_of_sub_eq' hdiff_eq, smul_add, smul_smul, sub_smul]; module
    have hcast_g : (fun i ↦ (g i : ℝ)) =
        (((m * (d : ℤ) - k : ℤ) : ℝ) / (d : ℝ)) • (fun i ↦ (f₁ i : ℝ)) +
        (1 / (d : ℝ)) • (fun i ↦ (f₂ i : ℝ)) := by
      have hdR_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      ext i; have hi := congrFun hdg i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi ⊢
      have hiR : (d : ℝ) * (g i : ℝ) =
          ((m * (d : ℤ) - k : ℤ) : ℝ) * (f₁ i : ℝ) + (f₂ i : ℝ) := by exact_mod_cast hi
      field_simp [hdR_ne]; linarith
    have hwg_le : w g ≤ μ₂ := by
      have hdR_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      have hdR_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge2
      have hcoef1 : |(((m * (d : ℤ) - k : ℤ) : ℝ) / (d : ℝ))| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hdR_pos, div_le_div_iff₀ hdR_pos (by norm_num)]
        have : (2 : ℝ) * |((m * (d : ℤ) - k : ℤ) : ℝ)| ≤ (d : ℝ) := by exact_mod_cast hmk_le
        linarith
      have hcoef2 : |(1 / (d : ℝ))| ≤ 1 / 2 := by
        rw [abs_of_pos (div_pos one_pos hdR_pos), div_le_div_iff₀ hdR_pos (by norm_num)]; linarith
      have hle := planarWidth_add_le hP_cpt
        ((((m * (d : ℤ) - k : ℤ) : ℝ) / (d : ℝ)) • (fun i ↦ (f₁ i : ℝ)))
        ((1 / (d : ℝ)) • (fun i ↦ (f₂ i : ℝ)))
      rw [planarWidth_smul hP_cpt, planarWidth_smul hP_cpt] at hle
      have hle' : w g ≤
          |(((m * (d : ℤ) - k : ℤ) : ℝ) / (d : ℝ))| * w f₁ + |(1 / (d : ℝ))| * μ₂ := by
        simpa only [w, hcast_g, hf₂_w] using hle
      nlinarith [planarWidth_nonneg hP_cpt (fun i ↦ (f₁ i : ℝ))]
    have := hf₂_min_det g
      (hS₂'_fin.mem_toFinset.mpr ⟨hdet_g_ne, le_antisymm hwg_le (hμ₂_min g hdet_g_ne)⟩)
    omega
  exact ⟨f₁, f₂, hdet_one, by simpa only [w, hf₂_w] using hμ₁_le_μ₂,
    fun f hf ↦ by simpa only [w, hf₂_w] using hμ₂_min f hf⟩

private lemma exists_two_thirds_lattice_mem_sub {P : Set (Fin 2 → ℝ)} (hP_cpt : IsCompact P)
    (hP_conv : Convex ℝ P) (hP_int : (interior P).Nonempty) {f₁ f₂ : Fin 2 → ℤ}
    (hdet : (vecDet f₁ f₂).natAbs = 1)
    (hμ₁_le : planarWidth P (fun i ↦ (f₁ i : ℝ)) ≤ planarWidth P (fun i ↦ (f₂ i : ℝ)))
    (hmin : ∀ f : Fin 2 → ℤ, vecDet f₁ f ≠ 0 →
      planarWidth P (fun i ↦ (f₂ i : ℝ)) ≤ planarWidth P (fun i ↦ (f i : ℝ))) :
    ∃ z : Fin 2 → ℤ, z ≠ 0 ∧
      ((2 / 3 : ℝ) * planarWidth P (fun i ↦ (f₂ i : ℝ))) • (fun i ↦ (z i : ℝ)) ∈ P - P := by
  set cast : (Fin 2 → ℤ) → (Fin 2 → ℝ) := fun z i ↦ (z i : ℝ)
  set K : Set (Fin 2 → ℝ) := P - P
  have hP_ne : P.Nonempty := hP_int.mono interior_subset
  have hK_cpt : IsCompact K := isCompact_sub_self hP_cpt
  have hK_conv : Convex ℝ K := hP_conv.sub hP_conv
  have hK_ne : K.Nonempty := hP_ne.sub hP_ne
  have hK_zero : (0 : Fin 2 → ℝ) ∈ K := let ⟨p, hp⟩ := hP_ne; ⟨p, hp, p, hp, sub_self p⟩
  have hK_symm : ∀ x ∈ K, -x ∈ K := by
    rintro _ ⟨a, ha, b, hb, rfl⟩; exact ⟨b, hb, a, ha, (neg_sub a b).symm⟩
  set μ₂ : ℝ := planarWidth P (cast f₂)
  have hf₂_det : vecDet f₁ f₂ ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hμ₂_pos : 0 < μ₂ := planarWidth_pos_of_interior_nonempty hP_cpt hP_int
    (intCastVec_ne_zero fun h ↦ hf₂_det (by rw [h, vecDet_zero_right]))
  have hK_sup : ∀ f : Fin 2 → ℤ,
      sSup ((fun x ↦ cast f ⬝ᵥ x) '' K) = planarWidth P (cast f) :=
    fun f ↦ (planarWidth_eq_sSup_sub hP_cpt hP_ne (cast f)).symm
  obtain ⟨x_r, hx_rK, hxr_dot⟩ := exists_sSup_dot hK_cpt hK_ne (cast f₂)
  rw [hK_sup f₂] at hxr_dot
  set σ : ℤ := if 0 ≤ cast f₁ ⬝ᵥ x_r then 1 else -1
  set g₁ : Fin 2 → ℤ := σ • f₁
  have hdet_g₁f₂ : (vecDet g₁ f₂).natAbs = 1 := by
    rw [show vecDet g₁ f₂ = σ * vecDet f₁ f₂ from vecDet_smul_left σ f₁ f₂,
      Int.natAbs_mul, hdet, mul_one]; dsimp only [σ]; split_ifs <;> decide
  have hg₁_eq : cast g₁ = (σ : ℝ) • cast f₁ := by ext i; simp [cast, g₁]
  have hwg₁ : planarWidth P (cast g₁) = planarWidth P (cast f₁) := by
    rw [hg₁_eq, planarWidth_smul hP_cpt,
      show |(σ : ℝ)| = 1 by dsimp only [σ]; split_ifs <;> norm_num, one_mul]
  have hwg₁_sub_f₂ : μ₂ ≤ planarWidth P (cast (g₁ - f₂)) := hmin (g₁ - f₂) (by
    rw [vecDet_sub_right, vecDet_smul_right, vecDet_self, mul_zero, zero_sub]
    exact neg_ne_zero.mpr hf₂_det)
  obtain ⟨x_p, hx_pK, hxp_dot⟩ := exists_sSup_dot hK_cpt hK_ne (cast (g₁ - f₂))
  rw [hK_sup (g₁ - f₂)] at hxp_dot
  set r₁ : ℝ := μ₂⁻¹ * (cast g₁ ⬝ᵥ x_r)
  set a : ℝ := μ₂⁻¹ * (cast g₁ ⬝ᵥ x_p)
  set u : ℝ := -(μ₂⁻¹ * (cast f₂ ⬝ᵥ x_p))
  have hr0 : 0 ≤ r₁ := mul_nonneg (inv_nonneg.mpr hμ₂_pos.le) (by
    rw [hg₁_eq, smul_dotProduct, smul_eq_mul]; dsimp only [σ]; split_ifs with h
    · simpa using h
    · rw [Int.cast_neg, Int.cast_one]; linarith)
  have hle_g₁ : ∀ x ∈ K, cast g₁ ⬝ᵥ x ≤ μ₂ := fun x hx ↦
    (le_csSup (bddAbove_dot hK_cpt _) ⟨x, hx, rfl⟩).trans (by rw [hK_sup, hwg₁]; exact hμ₁_le)
  have hr1 : r₁ ≤ 1 := by
    simpa [r₁, inv_mul_eq_div] using (div_le_one hμ₂_pos).mpr (hle_g₁ x_r hx_rK)
  have ha1 : a ≤ 1 := by
    simpa [a, inv_mul_eq_div] using (div_le_one hμ₂_pos).mpr (hle_g₁ x_p hx_pK)
  have hu1 : u ≤ 1 := by
    have hle : -(cast f₂ ⬝ᵥ x_p) ≤ μ₂ := by
      rw [← dotProduct_neg]
      exact (le_csSup (bddAbove_dot hK_cpt _) ⟨-x_p, hK_symm x_p hx_pK, rfl⟩).trans (by rw [hK_sup])
    rw [show u = (-(cast f₂ ⬝ᵥ x_p)) / μ₂ by simp only [u]; ring]
    exact (div_le_one hμ₂_pos).mpr hle
  have hau : 1 ≤ a + u := by
    have hdiff : μ₂ ≤ cast g₁ ⬝ᵥ x_p - cast f₂ ⬝ᵥ x_p := by
      rw [← sub_dotProduct, show cast g₁ - cast f₂ = cast (g₁ - f₂) by ext i; simp [cast],
        hxp_dot]
      exact hwg₁_sub_f₂
    rw [show a + u = (cast g₁ ⬝ᵥ x_p - cast f₂ ⬝ᵥ x_p) / μ₂ by simp only [a, u]; ring]
    exact (one_le_div hμ₂_pos).mpr hdiff
  obtain ⟨e₁, e₂, _, hge11, hge12, hf21, hge22, hdecomp, _⟩ := exists_dual_basis hdet_g₁f₂
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by simp [h] at hge11
  have he₂_ne : e₂ ≠ 0 := fun h ↦ by simp [h] at hge22
  have he12_ne : e₁ + e₂ ≠ 0 := fun h ↦ by
    have : g₁ ⬝ᵥ (e₁ + e₂) = 1 := by rw [dotProduct_add, hge11, hge12, add_zero]
    rw [h, dotProduct_zero] at this; norm_num at this
  have scale_ray : ∀ (q : Fin 2 → ℝ) (z : Fin 2 → ℤ) (lam : ℝ),
      q ∈ K → q = (μ₂ * lam) • cast z → (2 / 3 : ℝ) ≤ lam →
      ((2 / 3 : ℝ) * μ₂) • cast z ∈ K := fun q z lam hqK hq_eq hlam ↦ by
    have hlam_pos : 0 < lam := by linarith
    set t : ℝ := (2 / 3 : ℝ) / lam
    have hcomb : ((2 / 3 : ℝ) * μ₂) • cast z = (1 - t) • (0 : Fin 2 → ℝ) + t • q := by
      rw [smul_zero, zero_add, hq_eq, smul_smul]; congr 1; simp only [t]; field_simp [hlam_pos.ne']
    exact hcomb ▸ hK_conv hK_zero hqK (by linarith [(div_le_one hlam_pos).mpr hlam])
      (by positivity) (by ring)
  have hdot_g₁_xr : cast g₁ ⬝ᵥ x_r = μ₂ * r₁ := by simp only [r₁]; field_simp [hμ₂_pos.ne']
  have hdot_g₁_xp : cast g₁ ⬝ᵥ x_p = μ₂ * a := by simp only [a]; field_simp [hμ₂_pos.ne']
  have hdot_f₂_xp : cast f₂ ⬝ᵥ x_p = -(μ₂ * u) := by simp only [u]; field_simp [hμ₂_pos.ne']
  have ray_comb : ∀ (c₁ c₂ : ℝ) (y : Fin 2 → ℝ) (z : Fin 2 → ℤ) (lam : ℝ),
      y ∈ K → 0 ≤ c₁ → 0 ≤ c₂ → 0 < c₁ + c₂ →
      c₁ * (μ₂ * r₁) + c₂ * (cast g₁ ⬝ᵥ y) = (c₁ + c₂) * (μ₂ * lam) * ((g₁ ⬝ᵥ z : ℤ) : ℝ) →
      c₁ * μ₂ + c₂ * (cast f₂ ⬝ᵥ y) = (c₁ + c₂) * (μ₂ * lam) * ((f₂ ⬝ᵥ z : ℤ) : ℝ) →
      (2 / 3 : ℝ) ≤ lam → ((2 / 3 : ℝ) * μ₂) • cast z ∈ K :=
    fun c₁ c₂ y z lam hyK hc₁ hc₂ hsum hcg hcf hlam ↦ by
      set q : Fin 2 → ℝ := (c₁ / (c₁ + c₂)) • x_r + (c₂ / (c₁ + c₂)) • y
      refine scale_ray q z lam (hK_conv hx_rK hyK (div_nonneg hc₁ hsum.le)
        (div_nonneg hc₂ hsum.le) (by rw [← add_div, div_self hsum.ne'])) ?_ hlam
      have hqg : cast g₁ ⬝ᵥ q = (μ₂ * lam) * ((g₁ ⬝ᵥ z : ℤ) : ℝ) := by
        simp only [q, dotProduct_add, dotProduct_smul, smul_eq_mul, hdot_g₁_xr]
        field_simp [hsum.ne']; linear_combination hcg
      have hqf : cast f₂ ⬝ᵥ q = (μ₂ * lam) * ((f₂ ⬝ᵥ z : ℤ) : ℝ) := by
        simp only [q, dotProduct_add, dotProduct_smul, smul_eq_mul, hxr_dot]
        change c₁ / (c₁ + c₂) * μ₂ + c₂ / (c₁ + c₂) * (cast f₂ ⬝ᵥ y) = _
        field_simp [hsum.ne']; linear_combination hcf
      have hz_decomp : cast z =
          ((g₁ ⬝ᵥ z : ℤ) : ℝ) • cast e₁ + ((f₂ ⬝ᵥ z : ℤ) : ℝ) • cast e₂ := by
        simpa only [← intCastVec_dotProduct] using hdecomp (cast z)
      rw [hdecomp q, hqg, hqf, hz_decomp, smul_add, smul_smul, smul_smul]
  by_cases har0 : a + r₁ = 0
  · exact ⟨e₂, he₂_ne, scale_ray x_r e₂ 1 hx_rK (by
      rw [hdecomp x_r, hdot_g₁_xr, show r₁ = 0 by linarith, mul_zero, zero_smul, zero_add,
        hxr_dot, mul_one]) (by norm_num)⟩
  · have har_pos : 0 < a + r₁ := lt_of_le_of_ne (by linarith) (Ne.symm har0)
    rcases two_thirds_algebraic_core hr0 hr1 ha1 hu1 hau har_pos with h1 | h2 | h3
    · exact ⟨e₂, he₂_ne, ray_comb a r₁ (-x_p) e₂ _ (hK_symm x_p hx_pK) (by linarith) hr0 har_pos
        (by rw [dotProduct_neg, hdot_g₁_xp, hge12]; ring)
        (by rw [dotProduct_neg, hdot_f₂_xp, hge22]; field_simp [har_pos.ne']; ring) h1⟩
    · have hden_pos : 0 < 1 + u := by linarith
      exact ⟨e₁, he₁_ne, ray_comb u 1 x_p e₁ _ hx_pK (by linarith) zero_le_one (by linarith)
        (by rw [hdot_g₁_xp, hge11]; field_simp [hden_pos.ne']; ring)
        (by rw [hdot_f₂_xp, hf21]; ring) h2⟩
    · have hD_pos : 0 < (a + u) + (1 - r₁) := by linarith
      have hd_eq : (a + u) + (1 - r₁) = a + u + 1 - r₁ := by ring
      exact ⟨e₁ + e₂, he12_ne, ray_comb (a + u) (1 - r₁) x_p (e₁ + e₂) _ hx_pK
        (by linarith) (by linarith) hD_pos
        (by rw [hdot_g₁_xp, dotProduct_add, hge11, hge12, hd_eq]
            field_simp [(hd_eq ▸ hD_pos).ne']; ring)
        (by rw [hdot_f₂_xp, dotProduct_add, hf21, hge22, hd_eq]
            field_simp [(hd_eq ▸ hD_pos).ne']; ring) h3⟩

/-- **Ambro–Ito Sharp Planar Width Transference Theorem**: let `P ⊆ ℝ²` be a compact convex body
with nonempty interior and `s > 0`. If `P - P` contains no nonzero vector of `s • ℤ²`, then there
exist unimodular integer linear forms `f₁, f₂ : Fin 2 → ℤ` (`|vecDet f₁ f₂| = 1`) satisfying
`planarWidth P (fun i ↦ (f₁ i : ℝ)) < (3 / 2) * s` and
`planarWidth P (fun i ↦ (f₂ i : ℝ)) < (3 / 2) * s`. -/
theorem exists_unimodular_width_lt_three_halves
    {P : Set (Fin 2 → ℝ)} (hP_cpt : IsCompact P) (hP_conv : Convex ℝ P)
    (hP_int : (interior P).Nonempty) {s : ℝ} (hs : 0 < s)
    (hno : ∀ z : Fin 2 → ℤ, z ≠ 0 → s • (fun i ↦ (z i : ℝ)) ∉ P - P) :
    ∃ f₁ f₂ : Fin 2 → ℤ, (vecDet f₁ f₂).natAbs = 1 ∧
      planarWidth P (fun i ↦ (f₁ i : ℝ)) < (3 / 2 : ℝ) * s ∧
      planarWidth P (fun i ↦ (f₂ i : ℝ)) < (3 / 2 : ℝ) * s := by
  obtain ⟨f₁, f₂, hdet, hμ₁_le, hmin⟩ := exists_unimodular_min_width_pair hP_cpt hP_int
  obtain ⟨z, hz_ne, hz_K⟩ :=
    exists_two_thirds_lattice_mem_sub hP_cpt hP_conv hP_int hdet hμ₁_le hmin
  have hK_zero : (0 : Fin 2 → ℝ) ∈ P - P :=
    let ⟨p, hp⟩ := hP_int.mono interior_subset; ⟨p, hp, p, hp, sub_self p⟩
  have hμ₂_lt : planarWidth P (fun i ↦ (f₂ i : ℝ)) < (3 / 2 : ℝ) * s := by
    by_contra! hge
    have h23_pos : 0 < (2 / 3 : ℝ) * planarWidth P (fun i ↦ (f₂ i : ℝ)) := by linarith
    set t : ℝ := s / ((2 / 3 : ℝ) * planarWidth P (fun i ↦ (f₂ i : ℝ)))
    have hcomb : s • (fun i ↦ (z i : ℝ)) = (1 - t) • (0 : Fin 2 → ℝ) +
        t • (((2 / 3 : ℝ) * planarWidth P (fun i ↦ (f₂ i : ℝ))) • (fun i ↦ (z i : ℝ))) := by
      rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ h23_pos.ne']
    exact hno z hz_ne (hcomb ▸ (hP_conv.sub hP_conv) hK_zero hz_K
      (by linarith [(div_le_one h23_pos).mpr (by linarith : s ≤ _)]) (by positivity) (by ring))
  exact ⟨f₁, f₂, hdet, lt_of_le_of_lt hμ₁_le hμ₂_lt, hμ₂_lt⟩

/-- For a lattice-convex finite planar set `A` injective modulo `s ℤ²` (`s > 0`), the difference
body `P - P` of `P = convexHull ℝ ((fun z i ↦ (z i : ℝ)) '' ↑A)` contains no nonzero vector of
`s • ℤ²`. -/
theorem smul_notMem_sub_of_no_multiple_chord {A : Finset (Fin 2 → ℤ)}
    (hA_conv :
      convexHull ℝ ((fun z : Fin 2 → ℤ ↦ fun i ↦ (z i : ℝ)) '' (A : Set (Fin 2 → ℤ))) ∩
        Set.range (fun z : Fin 2 → ℤ ↦ fun i ↦ (z i : ℝ)) =
      (fun z : Fin 2 → ℤ ↦ fun i ↦ (z i : ℝ)) '' (A : Set (Fin 2 → ℤ)))
    {s : ℕ} (hs : 0 < s)
    (hinj : ∀ a ∈ A, ∀ b ∈ A, b ≠ a → ¬ ((s : ℤ) ∣ (b 0 - a 0) ∧ (s : ℤ) ∣ (b 1 - a 1)))
    {z : Fin 2 → ℤ} (hz : z ≠ 0) :
    (s : ℝ) • (fun i ↦ (z i : ℝ)) ∉
      convexHull ℝ ((fun z : Fin 2 → ℤ ↦ fun i ↦ (z i : ℝ)) '' (A : Set (Fin 2 → ℤ))) -
      convexHull ℝ ((fun z : Fin 2 → ℤ ↦ fun i ↦ (z i : ℝ)) '' (A : Set (Fin 2 → ℤ))) := by
  intro hmem
  obtain ⟨w, hwA, _, hchord⟩ := exists_vertex_chord_of_smul_mem_sub hA_conv hz s hmem
  have hsz_ne : (s : ℤ) • z ≠ 0 := fun h0 ↦ hz (by
    ext i; have hi := congrFun h0 i
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_eq_zero] at hi
    exact hi.resolve_left (Int.natCast_ne_zero.mpr hs.ne'))
  rcases hchord with hplus | hminus
  · exact hinj w hwA (w + (s : ℤ) • z) hplus (fun h ↦ hsz_ne (by simpa using congrArg (· - w) h))
      ⟨⟨z 0, by simp⟩, ⟨z 1, by simp⟩⟩
  · exact hinj w hwA (w - (s : ℤ) • z) hminus (fun h ↦ hsz_ne (sub_eq_self.mp h))
      ⟨⟨-z 0, by simp⟩, ⟨-z 1, by simp⟩⟩

/-- **Lattice-Box Containment Theorem**: if `A : Finset (Fin 2 → ℤ)` is lattice-convex,
`P = convexHull ℝ ((fun z i ↦ (z i : ℝ)) '' ↑A)` has nonempty interior, `s > 0`, and `A` is
injective modulo `s ℤ²`, then there exist `z₀ ∈ ℤ²`, a unimodular basis `e₁, e₂ ∈ ℤ²`
(`|vecDet e₁ e₂| = 1`), and nonnegative integers `m₁, m₂ ≤ (3 * s - 1) / 2` such that
`P ⊆ z₀ + [0, m₁] e₁ + [0, m₂] e₂` and every `p ∈ A` has integer coordinates `k₁ ≤ m₁`, `k₂ ≤ m₂`
in this box. -/
theorem exists_lattice_box_of_no_multiple_chord {A : Finset (Fin 2 → ℤ)}
    (hP_int : (interior (convexHull ℝ
      ((fun z : Fin 2 → ℤ ↦ fun i ↦ (z i : ℝ)) '' (A : Set (Fin 2 → ℤ))))).Nonempty)
    (hA_conv :
      convexHull ℝ ((fun z : Fin 2 → ℤ ↦ fun i ↦ (z i : ℝ)) '' (A : Set (Fin 2 → ℤ))) ∩
        Set.range (fun z : Fin 2 → ℤ ↦ fun i ↦ (z i : ℝ)) =
      (fun z : Fin 2 → ℤ ↦ fun i ↦ (z i : ℝ)) '' (A : Set (Fin 2 → ℤ)))
    {s : ℕ} (hs : 0 < s)
    (hinj : ∀ a ∈ A, ∀ b ∈ A, b ≠ a → ¬ ((s : ℤ) ∣ (b 0 - a 0) ∧ (s : ℤ) ∣ (b 1 - a 1))) :
    ∃ z₀ e₁ e₂ : Fin 2 → ℤ, ∃ m₁ m₂ : ℕ,
      (vecDet e₁ e₂).natAbs = 1 ∧ m₁ ≤ (3 * s - 1) / 2 ∧ m₂ ≤ (3 * s - 1) / 2 ∧
      (∀ x ∈ convexHull ℝ ((fun z : Fin 2 → ℤ ↦ fun i ↦ (z i : ℝ)) '' (A : Set (Fin 2 → ℤ))),
        ∃ t₁ ∈ Set.Icc (0 : ℝ) (m₁ : ℝ), ∃ t₂ ∈ Set.Icc (0 : ℝ) (m₂ : ℝ),
          x = (fun i ↦ (z₀ i : ℝ)) + t₁ • (fun i ↦ (e₁ i : ℝ)) + t₂ • (fun i ↦ (e₂ i : ℝ))) ∧
      (∀ p ∈ A, ∃ k₁ ≤ m₁, ∃ k₂ ≤ m₂, p = z₀ + (k₁ : ℤ) • e₁ + (k₂ : ℤ) • e₂) := by
  classical
  set cast : (Fin 2 → ℤ) → (Fin 2 → ℝ) := fun z i ↦ (z i : ℝ)
  set P := convexHull ℝ (cast '' (A : Set (Fin 2 → ℤ)))
  have hP_cpt : IsCompact P := (A.finite_toSet.image cast).isCompact_convexHull ℝ
  have hA_ne : A.Nonempty := by
    rcases Finset.eq_empty_or_nonempty A with rfl | hne
    · exfalso; have := hP_int.mono interior_subset; simp [P] at this
    · exact hne
  obtain ⟨f₁, f₂, hdet_f, hw₁, hw₂⟩ := exists_unimodular_width_lt_three_halves
    hP_cpt (convex_convexHull ℝ _) hP_int (Nat.cast_pos.mpr hs)
    (fun z hz ↦ smul_notMem_sub_of_no_multiple_chord hA_conv hs hinj hz)
  have hextrema : ∀ f : Fin 2 → ℤ, planarWidth P (cast f) < (3 / 2 : ℝ) * s →
      ∃ a : ℤ, ∃ m ≤ (3 * s - 1) / 2,
      ∀ x ∈ P, (a : ℝ) ≤ cast f ⬝ᵥ x ∧ cast f ⬝ᵥ x ≤ (a : ℝ) + (m : ℝ) :=
    fun f hwf ↦ by
      have hP_eq : convexHull ℝ ((A.image cast : Finset (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) = P :=
        by simp [P, Finset.coe_image]
      obtain ⟨pa, hpa, pb, hpb, _, _, hmin, hmax, hwidth⟩ :=
        exists_mem_finset_planarWidth_eq (hA_ne.image cast) (cast f)
      rw [hP_eq] at hmin hmax hwidth
      obtain ⟨za, _, rfl⟩ := Finset.mem_image.mp hpa
      obtain ⟨zb, _, rfl⟩ := Finset.mem_image.mp hpb
      set a : ℤ := f ⬝ᵥ za; set b : ℤ := f ⬝ᵥ zb
      have hab : a ≤ b := by
        have h0 := planarWidth_nonneg hP_cpt (cast f)
        rw [hwidth, intCastVec_dotProduct, intCastVec_dotProduct] at h0
        exact_mod_cast sub_nonneg.mp h0
      set m : ℕ := (b - a).toNat
      have hm_eq : (m : ℤ) = b - a := Int.toNat_of_nonneg (sub_nonneg.mpr hab)
      have hwm : (m : ℝ) = planarWidth P (cast f) := by
        rw [hwidth, intCastVec_dotProduct, intCastVec_dotProduct]; exact_mod_cast hm_eq
      have hm_le : m ≤ (3 * s - 1) / 2 := by
        have : 2 * m < 3 * s := by exact_mod_cast (by linarith : 2 * (m : ℝ) < 3 * (s : ℝ))
        omega
      refine ⟨a, m, hm_le, fun x hx ↦ ?_⟩
      have hx_min := csInf_le (bddBelow_dot hP_cpt (cast f)) ⟨x, hx, rfl⟩
      have hx_max := le_csSup (bddAbove_dot hP_cpt (cast f)) ⟨x, hx, rfl⟩
      rw [← hmin, intCastVec_dotProduct] at hx_min; rw [← hmax, intCastVec_dotProduct] at hx_max
      have hb_eq : (b : ℝ) = (a : ℝ) + (m : ℝ) := by exact_mod_cast (by linarith : b = a + (m : ℤ))
      exact ⟨hx_min, hb_eq ▸ hx_max⟩
  obtain ⟨a₁, m₁, hm₁_le, hm₁_bounds⟩ := hextrema f₁ hw₁
  obtain ⟨a₂, m₂, hm₂_le, hm₂_bounds⟩ := hextrema f₂ hw₂
  obtain ⟨e₁, e₂, hdet_e, _, _, _, _, hdecompR, hdecompZ⟩ := exists_dual_basis hdet_f
  set z₀ : Fin 2 → ℤ := a₁ • e₁ + a₂ • e₂
  refine ⟨z₀, e₁, e₂, m₁, m₂, hdet_e, hm₁_le, hm₂_le, fun x hx ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨h1l, h1u⟩ := hm₁_bounds x hx; obtain ⟨h2l, h2u⟩ := hm₂_bounds x hx
    refine ⟨cast f₁ ⬝ᵥ x - (a₁ : ℝ), ⟨by linarith, by linarith⟩,
      cast f₂ ⬝ᵥ x - (a₂ : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
    conv_lhs => rw [hdecompR x]
    ext i
    simp only [cast, z₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul]
    ring
  · have hpP : cast p ∈ P := subset_convexHull ℝ _ ⟨p, Finset.mem_coe.mpr hp, rfl⟩
    obtain ⟨h1l, h1u⟩ := hm₁_bounds (cast p) hpP
    obtain ⟨h2l, h2u⟩ := hm₂_bounds (cast p) hpP
    rw [intCastVec_dotProduct] at h1l h1u h2l h2u
    have h1lZ : a₁ ≤ f₁ ⬝ᵥ p := by exact_mod_cast h1l
    have h1uZ : f₁ ⬝ᵥ p ≤ a₁ + (m₁ : ℤ) := by exact_mod_cast h1u
    have h2lZ : a₂ ≤ f₂ ⬝ᵥ p := by exact_mod_cast h2l
    have h2uZ : f₂ ⬝ᵥ p ≤ a₂ + (m₂ : ℤ) := by exact_mod_cast h2u
    refine ⟨(f₁ ⬝ᵥ p - a₁).toNat, by omega, (f₂ ⬝ᵥ p - a₂).toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr h1lZ), Int.toNat_of_nonneg (sub_nonneg.mpr h2lZ)]
    conv_lhs => rw [hdecompZ p]
    simp only [z₀]; module

end PlanarTransference

/-! ### 4. Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witness on the standard unit simplex
`T = convexHull ℝ {![0, 0], ![1, 0], ![0, 1]}`: `planarWidth T ![1, 0] = 1`,
`planarWidth T ![0, 1] = 1`, and the longest chord in direction `![1, 0]` has length `1` starting
at the extreme vertex `![0, 0]`. -/
theorem planarWidth_unitSimplex_witness :
    let S : Finset (Fin 2 → ℝ) := {![0, 0], ![1, 0], ![0, 1]}
    let T := convexHull ℝ (S : Set (Fin 2 → ℝ))
    planarWidth T ![1, 0] = 1 ∧ planarWidth T ![0, 1] = 1 ∧
    sSup {t : ℝ | 0 ≤ t ∧ ∃ x ∈ T, x + t • ![1, 0] ∈ T} = 1 ∧
    (![0, 0] : Fin 2 → ℝ) ∈ T.extremePoints ℝ ∧
    (![0, 0] : Fin 2 → ℝ) + (1 : ℝ) • ![1, 0] ∈ T := by
  intro S T
  have hS_ne : (S : Set (Fin 2 → ℝ)).Nonempty := ⟨![0, 0], by simp [S]⟩
  have hS_cpt : IsCompact (S : Set (Fin 2 → ℝ)) := S.finite_toSet.isCompact
  have hw_gen : ∀ (f v : Fin 2 → ℝ), v ∈ (S : Set (Fin 2 → ℝ)) → f ⬝ᵥ v = 1 →
      (∀ x ∈ (S : Set (Fin 2 → ℝ)), f ⬝ᵥ x = 0 ∨ f ⬝ᵥ x = 1) → planarWidth T f = 1 :=
    fun f v hv hfv hall ↦ by
      rw [planarWidth_convexHull hS_cpt hS_ne, planarWidth_def,
        show ((fun x : Fin 2 → ℝ ↦ f ⬝ᵥ x) '' (S : Set (Fin 2 → ℝ))) = {0, 1} by
          ext y; simp only [mem_image, mem_insert_iff, mem_singleton_iff]
          exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hall x hx,
            by rintro (rfl | rfl); exacts [⟨![0, 0], by simp [S], by simp⟩, ⟨v, hv, hfv⟩]⟩,
        csSup_pair, csInf_pair]; norm_num
  have hw1 : planarWidth T ![1, 0] = 1 := hw_gen ![1, 0] ![1, 0] (by simp [S]) (by simp)
    (by rintro x hx; simp only [S, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
          mem_singleton_iff] at hx; rcases hx with rfl | rfl | rfl <;> simp)
  have hw2 : planarWidth T ![0, 1] = 1 := hw_gen ![0, 1] ![0, 1] (by simp [S]) (by simp)
    (by rintro x hx; simp only [S, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
          mem_singleton_iff] at hx; rcases hx with rfl | rfl | rfl <;> simp)
  have h0T : (![0, 0] : Fin 2 → ℝ) ∈ T := subset_convexHull ℝ _ (by simp [S])
  have hadd : (![0, 0] : Fin 2 → ℝ) + (1 : ℝ) • ![1, 0] ∈ T := by
    simpa [one_smul, zero_add] using subset_convexHull ℝ (S : Set (Fin 2 → ℝ)) (by simp [S])
  have hL : sSup {t : ℝ | 0 ≤ t ∧ ∃ x ∈ T, x + t • ![1, 0] ∈ T} = 1 := by
    have hmem1 : (1 : ℝ) ∈ {t : ℝ | 0 ≤ t ∧ ∃ x ∈ T, x + t • ![1, 0] ∈ T} :=
      ⟨by norm_num, ![0, 0], h0T, hadd⟩
    have hub : ∀ t ∈ {t : ℝ | 0 ≤ t ∧ ∃ x ∈ T, x + t • ![1, 0] ∈ T}, t ≤ 1 := by
      rintro t ⟨_, x, hx, hxt⟩
      have hT_cpt : IsCompact T := S.finite_toSet.isCompact_convexHull ℝ
      have hle := (sub_le_sub (le_csSup (bddAbove_dot hT_cpt ![1, 0]) ⟨_, hxt, rfl⟩)
        (csInf_le (bddBelow_dot hT_cpt ![1, 0]) ⟨x, hx, rfl⟩)).trans (le_of_eq hw1)
      dsimp only at hle
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul,
        show (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![1, 0] = 1 by simp] at hle; linarith
    exact le_antisymm (csSup_le ⟨1, hmem1⟩ hub) (le_csSup ⟨1, hub⟩ hmem1)
  have h0_ext : (![0, 0] : Fin 2 → ℝ) ∈ T.extremePoints ℝ := by
    have hnonneg : T ⊆ {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1} := convexHull_min
      (by rintro x hx; simp only [S, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
            mem_singleton_iff] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
      (fun x hx y hy a b ha hb _ ↦
        ⟨by simp; nlinarith [hx.1, hy.1], by simp; nlinarith [hx.2, hy.2]⟩)
    refine ⟨h0T, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, _, hcomb⟩ ↦ ?_⟩
    obtain ⟨h10, h11⟩ := hnonneg hx₁; obtain ⟨h20, h21⟩ := hnonneg hx₂
    have hc0 : a * x₁ 0 + b * x₂ 0 = 0 := by simpa using congrFun hcomb 0
    have hc1 : a * x₁ 1 + b * x₂ 1 = 0 := by simpa using congrFun hcomb 1
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> nlinarith
  exact ⟨hw1, hw2, hL, h0_ext, hadd⟩

/-- **Asymptotic Sharpness of the `3 / 2` Constant in Ambro–Ito's Planar Width Transference**:
for every `s > 0` and every `ε ∈ (0, 1)`, the sheared parallelogram
`P = {x : Fin 2 → ℝ | |x 0| ≤ (1 - ε) * s / 2 ∧ |x 1 - x 0 / 2| ≤ (1 - ε) * s / 2}`
is compact and convex with nonempty interior, satisfies `(s • (ℤ² \ {0})) ∩ (P - P) = ∅`, and
forces every linearly independent pair `f₁, f₂ : Fin 2 → ℤ` (`vecDet f₁ f₂ ≠ 0`) to satisfy
`(3 / 2) * (1 - ε) * s ≤ max (planarWidth P (fun i ↦ (f₁ i : ℝ)))
(planarWidth P (fun i ↦ (f₂ i : ℝ)))`. -/
theorem exists_sharpness_three_halves_planarWidth {s ε : ℝ} (hs : 0 < s) (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    ∃ P : Set (Fin 2 → ℝ), IsCompact P ∧ Convex ℝ P ∧ (interior P).Nonempty ∧
      (∀ z : Fin 2 → ℤ, z ≠ 0 → s • (fun i ↦ (z i : ℝ)) ∉ P - P) ∧
      ∀ f₁ f₂ : Fin 2 → ℤ, vecDet f₁ f₂ ≠ 0 →
        (3 / 2 : ℝ) * (1 - ε) * s ≤
          max (planarWidth P (fun i ↦ (f₁ i : ℝ))) (planarWidth P (fun i ↦ (f₂ i : ℝ))) := by
  set r : ℝ := (1 - ε) * s / 2
  have hr_pos : 0 < r := by positivity
  set P : Set (Fin 2 → ℝ) := {x | |x 0| ≤ r ∧ |x 1 - x 0 / 2| ≤ r}
  let Φ : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun w ↦ ![w 0, w 1 + w 0 / 2]
      invFun := fun x ↦ ![x 0, x 1 - x 0 / 2]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> [simp; (simp; ring)]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> [simp; (simp; ring)]
      left_inv := fun w ↦ by ext i; fin_cases i <;> simp
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp
      continuous_toFun := continuous_pi fun i ↦ by
        fin_cases i <;> [change Continuous (fun w : Fin 2 → ℝ ↦ w 0);
          change Continuous (fun w : Fin 2 → ℝ ↦ w 1 + w 0 / 2)] <;> fun_prop
      continuous_invFun := continuous_pi fun i ↦ by
        fin_cases i <;> [change Continuous (fun x : Fin 2 → ℝ ↦ x 0);
          change Continuous (fun x : Fin 2 → ℝ ↦ x 1 - x 0 / 2)] <;> fun_prop }
  set Q : Set (Fin 2 → ℝ) := Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (-r) r)
  have hP_eq : P = Φ '' Q := by
    ext x; refine ⟨fun ⟨h0, h1⟩ ↦ ⟨Φ.symm x, fun i _ ↦ ?_, Φ.apply_symm_apply x⟩,
      fun ⟨w, hw, hwx⟩ ↦ ?_⟩
    · fin_cases i <;> [exact abs_le.mp h0; exact abs_le.mp h1]
    · subst hwx
      exact ⟨abs_le.mpr (hw 0 (mem_univ 0)), by
        rw [show (Φ w) 1 - (Φ w) 0 / 2 = w 1 by change (w 1 + w 0 / 2) - w 0 / 2 = w 1; ring]
        exact abs_le.mpr (hw 1 (mem_univ 1))⟩
  have hP_cpt : IsCompact P := hP_eq ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).image Φ.continuous
  have hP_conv : Convex ℝ P :=
    hP_eq ▸ (convex_pi fun _ _ ↦ convex_Icc (-r) r).linear_image Φ.toLinearMap
  have hP_int : (interior P).Nonempty := by
    have h0_int_Q : (0 : Fin 2 → ℝ) ∈ interior Q := by
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      refine ⟨r, hr_pos, fun w hw i _ ↦ abs_le.mp ?_⟩
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr_pos] at hw
      exact (show |w i| < r by simpa [Real.norm_eq_abs] using hw i).le
    refine ⟨Φ 0, ?_⟩
    rw [hP_eq]; change Φ 0 ∈ interior (Φ.toHomeomorph '' Q)
    rw [← Φ.toHomeomorph.image_interior]; exact ⟨0, h0_int_Q, rfl⟩
  have hno : ∀ z : Fin 2 → ℤ, z ≠ 0 → s • (fun i ↦ (z i : ℝ)) ∉ P - P :=
    fun z hz ⟨a, ha, b, hb, hab⟩ ↦ by
      have h0e : s * (z 0 : ℝ) = a 0 - b 0 := by simpa using (congrFun hab 0).symm
      have h1e : s * (z 1 : ℝ) = a 1 - b 1 := by simpa using (congrFun hab 1).symm
      have h2r_lt : 2 * r < s := by simp only [r]; nlinarith
      have hzero_of_le : ∀ k : ℤ, |s * (k : ℝ)| ≤ 2 * r → k = 0 := fun k hk ↦ by
        rw [abs_mul, abs_of_pos hs] at hk
        have := abs_lt.mp (show |k| < 1 by exact_mod_cast (by nlinarith : |(k : ℝ)| < 1)); omega
      have hz0 : z 0 = 0 := hzero_of_le (z 0)
        (h0e ▸ (abs_sub _ _).trans (by linarith [ha.1, hb.1]))
      have hz1 : z 1 = 0 := hzero_of_le (z 1) (by
        rw [show s * (z 1 : ℝ) = (a 1 - a 0 / 2) - (b 1 - b 0 / 2) by
          rw [hz0, Int.cast_zero, mul_zero] at h0e; linarith]
        exact (abs_sub _ _).trans (by linarith [ha.2, hb.2]))
      exact hz (by ext i; fin_cases i <;> assumption)
  have hwidth_ge : ∀ f : Fin 2 → ℤ, f 1 ≠ 0 →
      (3 / 2 : ℝ) * (1 - ε) * s ≤ planarWidth P (fun i ↦ (f i : ℝ)) := fun f hf1 ↦ by
    set a_coef : ℝ := (f 0 : ℝ) + (f 1 : ℝ) / 2; set b_coef : ℝ := (f 1 : ℝ)
    let w_plus : Fin 2 → ℝ := ![if 0 ≤ a_coef then r else -r, if 0 ≤ b_coef then r else -r]
    have hw_plus_Q : w_plus ∈ Q := fun i _ ↦ by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, w_plus, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mem_Icc] <;> split_ifs <;>
        exact ⟨by linarith, by linarith⟩
    have hw_neg_Q : -w_plus ∈ Q := fun i _ ↦ by
      have hi := hw_plus_Q i (mem_univ i); simp only [Pi.neg_apply, mem_Icc] at hi ⊢
      exact ⟨by linarith, by linarith⟩
    have hdot_plus : (fun i ↦ (f i : ℝ)) ⬝ᵥ Φ w_plus = r * (|a_coef| + |b_coef|) := by
      rw [show (fun i ↦ (f i : ℝ)) ⬝ᵥ Φ w_plus = a_coef * w_plus 0 + b_coef * w_plus 1 by
        rw [dotProduct_fin2]
        change (f 0 : ℝ) * w_plus 0 + (f 1 : ℝ) * (w_plus 1 + w_plus 0 / 2) = _
        simp only [a_coef, b_coef]; ring]
      have hsign : ∀ c : ℝ, c * (if 0 ≤ c then r else -r) = r * |c| := fun c ↦ by
        split_ifs with h <;> [rw [abs_of_nonneg h]; rw [abs_of_neg (not_le.mp h)]] <;> ring
      simp only [w_plus, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        hsign]; ring
    have hw_lower : 2 * r * (|a_coef| + |b_coef|) ≤ planarWidth P (fun i ↦ (f i : ℝ)) := by
      rw [planarWidth_def]
      have hsup := le_csSup (bddAbove_dot hP_cpt (fun i ↦ (f i : ℝ)))
        ⟨Φ w_plus, hP_eq ▸ ⟨w_plus, hw_plus_Q, rfl⟩, rfl⟩
      have hinf := csInf_le (bddBelow_dot hP_cpt (fun i ↦ (f i : ℝ)))
        ⟨Φ (-w_plus), hP_eq ▸ ⟨-w_plus, hw_neg_Q, rfl⟩, rfl⟩
      dsimp only at hsup hinf
      rw [hdot_plus] at hsup; rw [map_neg, dotProduct_neg, hdot_plus] at hinf; linarith
    have hsum_ge : (3 / 2 : ℝ) ≤ |a_coef| + |b_coef| := by
      by_cases hbig : 2 ≤ |f 1|
      · have : (2 : ℝ) ≤ |b_coef| := by simp only [b_coef]; exact_mod_cast hbig
        linarith [abs_nonneg a_coef]
      · have hf1_abs : |f 1| = 1 := by rcases abs_cases (f 1) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega
        have hodd : 2 * f 0 + f 1 ≠ 0 := by rcases abs_cases (f 1) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega
        have hR : (1 : ℝ) ≤ |((2 * f 0 + f 1 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hodd
        rw [show ((2 * f 0 + f 1 : ℤ) : ℝ) = 2 * a_coef by
          simp only [a_coef, Int.cast_add, Int.cast_mul, Int.cast_ofNat]; ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hR
        have hb_eq : |b_coef| = 1 := by simp only [b_coef]; exact_mod_cast hf1_abs
        linarith
    calc (3 / 2 : ℝ) * (1 - ε) * s = (2 * r) * (3 / 2 : ℝ) := by simp only [r]; ring
      _ ≤ (2 * r) * (|a_coef| + |b_coef|) := mul_le_mul_of_nonneg_left hsum_ge (by positivity)
      _ ≤ planarWidth P (fun i ↦ (f i : ℝ)) := hw_lower
  refine ⟨P, hP_cpt, hP_conv, hP_int, hno, fun f₁ f₂ hdet ↦ ?_⟩
  rcases (by by_contra! h; exact hdet (by simp [vecDet_def, h.1, h.2]) : f₁ 1 ≠ 0 ∨ f₂ 1 ≠ 0) with
    h1 | h2
  · exact (hwidth_ge f₁ h1).trans (le_max_left _ _)
  · exact (hwidth_ge f₂ h2).trans (le_max_right _ _)

end Witnesses

end ZLattice
