module

public import PaperLib.Geometry.Hyperbolic.HyperbolicPrism.Triangulation
public import PaperLib.Geometry.Hyperbolic.Simplex.Schlafli

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Generalized Schläfli Differential Formula for Hyperbolic Quadrilateral Prisms

This module establishes the generalized Schläfli differential volume formula for compact
three-dimensional hyperbolic quadrilateral prisms (`differentiableAt_prismMu`,
`hasDerivAt_prismVolume`, `hasDerivAt_prismVolume_deriv`, `deriv_prismVolume`).

For any differentiable 1-parameter family of compact hyperbolic quadrilateral prisms
`s ↦ (θ₁ s, θ₂ s, θ₃ s, θ₅ s, θ₆ s, ℓ s)` passing through an admissible prism at `s₀`, the
altitude dihedral angle `μ(s) = prismMu ...` is differentiable at `s₀` and
$$
  \frac{d}{ds}\Big|_{s = s_0} \mathrm{prismVolume}
  = -\frac{1}{2}\bigl(\ell_1 \theta_1' + \ell_2 \theta_2' + \ell_3 \theta_3'
    + \ell_5 \theta_5' + \ell_6 \theta_6' + \ell \mu'\bigr).
$$
The proof sums the three-dimensional hyperbolic simplex Schläfli formula
(`hasDerivAt_projSimplexVolume_deriv`) over the six canonical tetrahedra `prismSimplex h k`
(`k : Fin 6`). Every face diagonal's two dihedral angles sum identically to `π`, the main
interior diagonal `(V₀, V₇)` has six dihedral angles summing identically to `2π`, every
right-angled truncation edge's dihedral angles sum to `π / 2`, and the six essential prism
edges carry total dihedral angles `θ₁, θ₂, θ₃, θ₅, θ₆, μ`.

## Main declarations

* `lorentzForm_neg_left`, `lorentzForm_add_left`, `lorentzForm_smul_left`:
  left-linearity API for `lorentzForm`, alongside `isSpacelikeUnit_neg`.
* `arccos_split_of_pos_comb`, `arccos_sum_three_eq_two_pi`,
  `exists_linear_comb_of_orthogonal_two_hyperboloid`, `arccos_split_of_witness`,
  `abs_lorentzForm_lt_one_of_orthogonal_hyperboloid`, `faceNormal_eq_inv_sqrt_smul`:
  general Lorentzian dihedral wedge-splitting, `2π`-cone, and face-normal lemmas.
* `prismSimplex_boundary_faceNormals`: outward boundary face normals of the six canonical
  simplices coincide with `prismNormal` and `prismTruncNormal`.
* `prismSimplex_cone_faceNormals_neg`: outward face normals across the six shared interior cone
  facets are exact negatives of one another.
* `prismSimplex_dihedralAngle_identities`: exact dihedral-angle sum identities on all nineteen
  edges of the six-simplex triangulation.
* `differentiableAt_prismMu`: differentiability of `prismMu` along differentiable curves through
  an admissible compact hyperbolic quadrilateral prism.
* `hasDerivAt_prismVolume`, `hasDerivAt_prismVolume_deriv`, `deriv_prismVolume`: the generalized
  Schläfli differential volume formula for compact hyperbolic quadrilateral prisms.
-/

public section

open Filter MeasureTheory Set Matrix
open scoped BigOperators InnerProductSpace Topology

namespace TauCeti.Hyperboloid

/-! ### 1. Pure Lorentzian Wedge-Splitting and Positive-Cone `2π` Identities -/

section WedgeSplitting

/-- Negation preserves unit spacelike vectors. -/
lemma isSpacelikeUnit_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : ℝ × E} (hu : IsSpacelikeUnit u) : IsSpacelikeUnit (-u) := by
  rw [isSpacelikeUnit_iff, lorentzForm_apply]
  have h := isSpacelikeUnit_iff.mp hu; rw [lorentzForm_apply] at h
  simp only [Prod.fst_neg, Prod.snd_neg, inner_neg_left, inner_neg_right, neg_neg]
  linarith

/-- Left negation for the Lorentzian bilinear form. -/
lemma lorentzForm_neg_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : ℝ × E) : lorentzForm (-u) v = -lorentzForm u v := by
  rw [lorentzForm_comm, map_neg, lorentzForm_comm]

/-- Left additivity for the Lorentzian bilinear form. -/
lemma lorentzForm_add_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u₁ u₂ v : ℝ × E) : lorentzForm (u₁ + u₂) v = lorentzForm u₁ v + lorentzForm u₂ v := by
  rw [lorentzForm_comm, map_add, lorentzForm_comm u₁ v, lorentzForm_comm u₂ v]

/-- Left homogeneity for the Lorentzian bilinear form. -/
lemma lorentzForm_smul_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ℝ) (u v : ℝ × E) : lorentzForm (c • u) v = c * lorentzForm u v := by
  rw [lorentzForm_comm, map_smul, smul_eq_mul, lorentzForm_comm]

/-- Pure algebraic dihedral angle splitting: if `u, v, w` are unit spacelike vectors with
`w = -a • u + b • v` (`a, b > 0`) and `|⟨u, v⟩| < 1`, then
`arccos (-⟨u, w⟩) + arccos (-⟨v, -w⟩) = arccos (-⟨u, v⟩)`. -/
lemma arccos_split_of_pos_comb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v w : ℝ × E} (hu : IsSpacelikeUnit u) (hv : IsSpacelikeUnit v) (hw : IsSpacelikeUnit w)
    (huv : |lorentzForm u v| < 1) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hw_eq : w = (-a) • u + b • v) :
    Real.arccos (-lorentzForm u w) + Real.arccos (-lorentzForm v (-w)) =
      Real.arccos (-lorentzForm u v) := by
  have hu1 := isSpacelikeUnit_iff.mp hu
  have hv1 := isSpacelikeUnit_iff.mp hv
  have hw1 := isSpacelikeUnit_iff.mp hw
  set c : ℝ := -lorentzForm u v with hc_def
  have hc_eq : lorentzForm u v = -c := by rw [hc_def, neg_neg]
  have hc_mem : c ∈ Set.Ioo (-1 : ℝ) 1 := by
    have := abs_lt.mp huv; exact ⟨by linarith, by linarith⟩
  clear_value c
  set θ : ℝ := Real.arccos c with hθ_def
  have hcosθ : Real.cos θ = c := Real.cos_arccos hc_mem.1.le hc_mem.2.le
  have hθ_pos : 0 < θ := Real.arccos_pos.mpr hc_mem.2
  have hθ_lt : θ < Real.pi := Real.arccos_lt_pi.mpr hc_mem.1
  have hsinθ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hsin_sq : Real.sin θ ^ 2 = 1 - c ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq θ; rw [hcosθ] at hsc; linarith
  clear_value θ
  have huw : -lorentzForm u w = a + b * c := by
    rw [hw_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hu1, hc_eq]; ring
  have hvw : -lorentzForm v (-w) = b + a * c := by
    rw [map_neg, neg_neg, hw_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      lorentzForm_comm v u, hv1, hc_eq]; ring
  have hnorm : a ^ 2 + b ^ 2 + 2 * a * b * c = 1 := by
    rw [hw_eq, lorentzForm_add_left, lorentzForm_smul_left, lorentzForm_smul_left,
      map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hu1, hv1, lorentzForm_comm v u, hc_eq] at hw1
    linarith
  have hbs_pos : 0 < b * Real.sin θ := mul_pos hb hsinθ_pos
  have has_pos : 0 < a * Real.sin θ := mul_pos ha hsinθ_pos
  have hsq1 : 1 - (a + b * c) ^ 2 = (b * Real.sin θ) ^ 2 := by
    linear_combination -hnorm - b ^ 2 * hsin_sq
  have hsq2 : 1 - (b + a * c) ^ 2 = (a * Real.sin θ) ^ 2 := by
    linear_combination -hnorm - a ^ 2 * hsin_sq
  have hb1 : -1 < a + b * c ∧ a + b * c < 1 := by
    have : (a + b * c) ^ 2 < 1 := by nlinarith [sq_pos_of_pos hbs_pos]
    exact ⟨by nlinarith, by nlinarith⟩
  have hb2 : -1 < b + a * c ∧ b + a * c < 1 := by
    have : (b + a * c) ^ 2 < 1 := by nlinarith [sq_pos_of_pos has_pos]
    exact ⟨by nlinarith, by nlinarith⟩
  set φ₁ : ℝ := Real.arccos (a + b * c) with hφ1_def
  set φ₂ : ℝ := Real.arccos (b + a * c) with hφ2_def
  have hcos1 : Real.cos φ₁ = a + b * c := Real.cos_arccos hb1.1.le hb1.2.le
  have hcos2 : Real.cos φ₂ = b + a * c := Real.cos_arccos hb2.1.le hb2.2.le
  have hsin1 : Real.sin φ₁ = b * Real.sin θ := by
    rw [hφ1_def, Real.sin_arccos, hsq1, Real.sqrt_sq hbs_pos.le]
  have hsin2 : Real.sin φ₂ = a * Real.sin θ := by
    rw [hφ2_def, Real.sin_arccos, hsq2, Real.sqrt_sq has_pos.le]
  have hφ1_pos : 0 < φ₁ := Real.arccos_pos.mpr hb1.2
  have hφ2_pos : 0 < φ₂ := Real.arccos_pos.mpr hb2.2
  have hφ1_lt : φ₁ < Real.pi := Real.arccos_lt_pi.mpr hb1.1
  have hφ2_lt : φ₂ < Real.pi := Real.arccos_lt_pi.mpr hb2.1
  clear_value φ₁ φ₂
  have hcos_sum : Real.cos (φ₁ + φ₂) = Real.cos θ := by
    rw [Real.cos_add, hcos1, hcos2, hsin1, hsin2, hcosθ]
    linear_combination (a * b) * (-hsin_sq) + c * hnorm
  have hsin_sum : Real.sin (φ₁ + φ₂) = Real.sin θ := by
    rw [Real.sin_add, hsin1, hsin2, hcos1, hcos2]
    linear_combination Real.sin θ * hnorm
  have hsum_lt_pi : φ₁ + φ₂ < Real.pi := by
    by_contra hge
    have hle : Real.pi ≤ φ₁ + φ₂ := not_lt.mp hge
    have hnn : 0 ≤ Real.sin (φ₁ + φ₂ - Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have heq : Real.sin (φ₁ + φ₂) = -Real.sin (φ₁ + φ₂ - Real.pi) := by
      rw [Real.sin_sub_pi]; ring
    linarith
  rw [huw, hvw, ← hφ1_def, ← hφ2_def]
  exact Real.injOn_cos ⟨by linarith, hsum_lt_pi.le⟩ ⟨hθ_pos.le, hθ_lt.le⟩ hcos_sum

/-- Three unit spacelike vectors in positive linear dependence `c₀ u₀ + c₁ u₁ + c₂ u₂ = 0`
(`c₀, c₁, c₂ > 0`) with `|⟨u₀, u₁⟩| < 1` satisfy
`arccos ⟨u₀, u₁⟩ + arccos ⟨u₁, u₂⟩ + arccos ⟨u₂, u₀⟩ = 2π`. -/
lemma arccos_sum_three_eq_two_pi {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u₀ u₁ u₂ : ℝ × E} (h0 : IsSpacelikeUnit u₀) (h1 : IsSpacelikeUnit u₁)
    (h2 : IsSpacelikeUnit u₂) (h01 : |lorentzForm u₀ u₁| < 1)
    {c₀ c₁ c₂ : ℝ} (hc0 : 0 < c₀) (hc1 : 0 < c₁) (hc2 : 0 < c₂)
    (hdep : c₀ • u₀ + c₁ • u₁ + c₂ • u₂ = 0) :
    Real.arccos (lorentzForm u₀ u₁) + Real.arccos (lorentzForm u₁ u₂) +
      Real.arccos (lorentzForm u₂ u₀) = 2 * Real.pi := by
  have hneg_u2 : (-u₂) = (-(c₀ / c₂)) • (-u₀) + (c₁ / c₂) • u₁ := by
    have h := congrArg (c₂⁻¹ • ·) hdep
    simp only [smul_add, smul_smul, smul_zero, inv_mul_cancel₀ hc2.ne', one_smul] at h
    have h1 := eq_neg_of_add_eq_zero_right h
    rw [h1, neg_neg, smul_neg, neg_smul, neg_neg]
    congr 1 <;> congr 1 <;> ring
  have h01' : |lorentzForm (-u₀) u₁| < 1 := by
    rw [lorentzForm_neg_left, abs_neg]; exact h01
  have hsplit := arccos_split_of_pos_comb (isSpacelikeUnit_neg h0) h1 (isSpacelikeUnit_neg h2)
    h01' (div_pos hc0 hc2) (div_pos hc1 hc2) hneg_u2
  rw [lorentzForm_neg_left, map_neg, neg_neg, neg_neg, lorentzForm_comm u₀ u₂] at hsplit
  rw [lorentzForm_neg_left, neg_neg] at hsplit
  have ha1 : Real.arccos (-lorentzForm u₁ u₂) + Real.arccos (lorentzForm u₁ u₂) = Real.pi := by
    rw [Real.arccos_neg]; ring
  have ha2 : Real.arccos (-lorentzForm u₂ u₀) + Real.arccos (lorentzForm u₂ u₀) = Real.pi := by
    rw [Real.arccos_neg]; ring
  linarith

/-- If `u, v` are unit spacelike vectors orthogonal to two linearly independent hyperboloid points
`p, q` with `|⟨u, v⟩| < 1`, then any vector `w ∈ ℝ × EuclideanSpace ℝ (Fin 3)` orthogonal to
`p` and `q` is a linear combination `α • u + β • v`. -/
lemma exists_linear_comb_of_orthogonal_two_hyperboloid
    {p q : hyperboloid (EuclideanSpace ℝ (Fin 3))} (hpq : p ≠ q)
    {u v w : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsSpacelikeUnit u) (hv : IsSpacelikeUnit v) (huv : |lorentzForm u v| < 1)
    (hup : lorentzForm u (p : ℝ × EuclideanSpace ℝ (Fin 3)) = 0)
    (huq : lorentzForm u (q : ℝ × EuclideanSpace ℝ (Fin 3)) = 0)
    (hvp : lorentzForm v (p : ℝ × EuclideanSpace ℝ (Fin 3)) = 0)
    (hvq : lorentzForm v (q : ℝ × EuclideanSpace ℝ (Fin 3)) = 0)
    (hwp : lorentzForm w (p : ℝ × EuclideanSpace ℝ (Fin 3)) = 0)
    (hwq : lorentzForm w (q : ℝ × EuclideanSpace ℝ (Fin 3)) = 0) :
    ∃ α β : ℝ, w = α • u + β • v := by
  have h1 := isSpacelikeUnit_iff.mp hu
  have h2 := isSpacelikeUnit_iff.mp hv
  set c := lorentzForm u v with hc_def
  have hden : 1 - c ^ 2 ≠ 0 := by have := abs_lt.mp huv; nlinarith
  let α := (lorentzForm w u - c * lorentzForm w v) / (1 - c ^ 2)
  let β := (lorentzForm w v - c * lorentzForm w u) / (1 - c ^ 2)
  refine ⟨α, β, sub_eq_zero.mp ?_⟩
  let r := w - (α • u + β • v)
  have hr_lin : ∀ z, lorentzForm r z =
      lorentzForm w z - α * lorentzForm u z - β * lorentzForm v z := fun z ↦ by
    dsimp only [r]; rw [sub_eq_add_neg, lorentzForm_add_left, lorentzForm_neg_left,
      lorentzForm_add_left, lorentzForm_smul_left, lorentzForm_smul_left]; ring
  have hrp : lorentzForm r (p : ℝ × EuclideanSpace ℝ (Fin 3)) = 0 := by
    rw [hr_lin, hwp, hup, hvp]; ring
  have hrq : lorentzForm r (q : ℝ × EuclideanSpace ℝ (Fin 3)) = 0 := by
    rw [hr_lin, hwq, huq, hvq]; ring
  have hru : lorentzForm r u = 0 := by
    rw [hr_lin, h1, lorentzForm_comm v u, ← hc_def]; dsimp only [α, β]; field_simp [hden]; ring
  have hrv : lorentzForm r v = 0 := by
    rw [hr_lin, h2, ← hc_def]; dsimp only [α, β]; field_simp [hden]; ring
  have hmem : ∀ x, lorentzForm x (p : ℝ × EuclideanSpace ℝ (Fin 3)) = 0 → x ∈ tangent p :=
    fun x hx ↦ by rw [lorentzForm_comm, lorentzForm_apply] at hx; rw [mem_tangent]; linarith
  have hmem_p := hmem r hrp; have hmem_u := hmem u hup; have hmem_v := hmem v hvp
  let qp : tangent p := tangentProjection p (q : ℝ × EuclideanSpace ℝ (Fin 3))
  have hqp_val := coe_tangentProjection p (q : ℝ × EuclideanSpace ℝ (Fin 3))
  have hqp_ne : qp ≠ 0 := by
    intro h0
    have hval : (q : ℝ × EuclideanSpace ℝ (Fin 3)) +
        lorentzForm (p : ℝ × EuclideanSpace ℝ (Fin 3)) (q : ℝ × EuclideanSpace ℝ (Fin 3)) •
          (p : ℝ × EuclideanSpace ℝ (Fin 3)) = 0 := by rw [← hqp_val]; exact congrArg Subtype.val h0
    set s := -lorentzForm (p : ℝ × EuclideanSpace ℝ (Fin 3)) (q : ℝ × EuclideanSpace ℝ (Fin 3))
    have hq_eq : (q : ℝ × EuclideanSpace ℝ (Fin 3)) = s • (p : ℝ × EuclideanSpace ℝ (Fin 3)) := by
      have := eq_neg_of_add_eq_zero_left hval; rwa [← neg_smul] at this
    have hsq : lorentzForm (q : ℝ × EuclideanSpace ℝ (Fin 3)) (q : ℝ × EuclideanSpace ℝ (Fin 3)) =
        s ^ 2 * lorentzForm (p : ℝ × EuclideanSpace ℝ (Fin 3))
          (p : ℝ × EuclideanSpace ℝ (Fin 3)) := by
      conv_lhs => rw [hq_eq]
      rw [lorentzForm_smul_left, map_smul, smul_eq_mul]; ring
    rw [lorentzForm_self_eq_neg_one, lorentzForm_self_eq_neg_one] at hsq
    have hfst := congrArg Prod.fst hq_eq
    simp only [Prod.smul_fst, smul_eq_mul] at hfst
    have hs1 : s = 1 := by nlinarith [time_pos p, time_pos q]
    rw [hs1, one_smul] at hq_eq; exact hpq (Subtype.ext hq_eq.symm)
  have hli : LinearIndependent ℝ ![qp, (⟨u, hmem_u⟩ : tangent p), ⟨v, hmem_v⟩] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hval : g 0 • (qp : ℝ × EuclideanSpace ℝ (Fin 3)) + g 1 • u + g 2 • v = 0 := by
      have := congrArg Subtype.val hg; rw [Fin.sum_univ_three] at this; simpa [add_assoc] using this
    have h0_qp : lorentzForm (qp : ℝ × EuclideanSpace ℝ (Fin 3)) u = 0 := by
      rw [hqp_val, lorentzForm_add_left, lorentzForm_smul_left,
        lorentzForm_comm _ u, lorentzForm_comm _ u, hup, huq]; ring
    have h0_qpv : lorentzForm (qp : ℝ × EuclideanSpace ℝ (Fin 3)) v = 0 := by
      rw [hqp_val, lorentzForm_add_left, lorentzForm_smul_left,
        lorentzForm_comm _ v, lorentzForm_comm _ v, hvp, hvq]; ring
    have hpair_qp : g 0 * lorentzForm (qp : ℝ × EuclideanSpace ℝ (Fin 3)) qp = 0 := by
      have hpair := congrArg (fun x ↦ lorentzForm x (qp : ℝ × EuclideanSpace ℝ (Fin 3))) hval
      rw [lorentzForm_add_left, lorentzForm_add_left, lorentzForm_smul_left,
        lorentzForm_smul_left, lorentzForm_smul_left, lorentzForm_comm 0 _, map_zero,
        lorentzForm_comm u qp, lorentzForm_comm v qp, h0_qp, h0_qpv] at hpair
      linarith
    have hg0 : g 0 = 0 := (mul_eq_zero.mp hpair_qp).resolve_right
      (lorentzForm_self_pos p qp hqp_ne).ne'
    rw [hg0, zero_smul, zero_add] at hval
    have hpair_u : g 1 + g 2 * c = 0 := by
      have hpair := congrArg (fun x ↦ lorentzForm x u) hval
      rw [lorentzForm_add_left, lorentzForm_smul_left, lorentzForm_smul_left,
        lorentzForm_comm 0 u, map_zero, h1, lorentzForm_comm v u, ← hc_def] at hpair; linarith
    have hpair_v : g 1 * c + g 2 = 0 := by
      have hpair := congrArg (fun x ↦ lorentzForm x v) hval
      rw [lorentzForm_add_left, lorentzForm_smul_left, lorentzForm_smul_left,
        lorentzForm_comm 0 v, map_zero, h2, ← hc_def] at hpair; linarith
    have hg1 : g 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination hpair_u - c * hpair_v)).resolve_right hden
    have hg2 : g 2 = 0 := by rw [hg1, zero_mul, zero_add] at hpair_v; exact hpair_v
    intro i; fin_cases i <;> assumption
  have hspan : Submodule.span ℝ (Set.range ![qp, (⟨u, hmem_u⟩ : tangent p), ⟨v, hmem_v⟩]) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by
      rw [Fintype.card_fin, (tangentEquiv p).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin])
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (show (⟨r, hmem_p⟩ : tangent p) ∈ _ by rw [hspan]; trivial)
  have hcval : d 0 • (qp : ℝ × EuclideanSpace ℝ (Fin 3)) + d 1 • u + d 2 • v = r := by
    have := congrArg Subtype.val hd; rw [Fin.sum_univ_three] at this; simpa [add_assoc] using this
  have hrr : lorentzForm r r = 0 := by
    have hrqp : lorentzForm r qp = 0 := by
      rw [hqp_val, map_add, map_smul, smul_eq_mul, hrp, hrq]; ring
    rw [show lorentzForm r r =
        lorentzForm (d 0 • (qp : ℝ × EuclideanSpace ℝ (Fin 3)) + d 1 • u + d 2 • v) r by
      rw [hcval], lorentzForm_add_left, lorentzForm_add_left, lorentzForm_smul_left,
      lorentzForm_smul_left, lorentzForm_smul_left,
      lorentzForm_comm (qp : ℝ × EuclideanSpace ℝ (Fin 3)) r, lorentzForm_comm u r,
      lorentzForm_comm v r, hrqp, hru, hrv]; ring
  by_contra hr_ne
  exact (lorentzForm_self_pos p ⟨r, hmem_p⟩ fun h ↦ hr_ne (congrArg Subtype.val h)).ne' hrr

/-- Geometric dihedral wedge splitting: if `u, v, w` are unit spacelike vectors orthogonal to two
distinct hyperboloid points `p, q` with `|⟨u, v⟩| < 1`, `z` lies on `w^⊥` with `⟨u, z⟩ < 0` and
`⟨v, z⟩ < 0`, and `x_u` lies on `u^⊥` with `⟨v, x_u⟩ < 0` and `⟨w, x_u⟩ < 0`, then
`arccos (-⟨u, w⟩) + arccos (-⟨v, -w⟩) = arccos (-⟨u, v⟩)`. -/
private lemma arccos_split_of_witness
    {p q : hyperboloid (EuclideanSpace ℝ (Fin 3))} (hpq : p ≠ q)
    {u v w z xu : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsSpacelikeUnit u) (hv : IsSpacelikeUnit v) (hw : IsSpacelikeUnit w)
    (huv : |lorentzForm u v| < 1)
    (hup : lorentzForm u (p : ℝ × EuclideanSpace ℝ (Fin 3)) = 0)
    (huq : lorentzForm u (q : ℝ × EuclideanSpace ℝ (Fin 3)) = 0)
    (hvp : lorentzForm v (p : ℝ × EuclideanSpace ℝ (Fin 3)) = 0)
    (hvq : lorentzForm v (q : ℝ × EuclideanSpace ℝ (Fin 3)) = 0)
    (hwp : lorentzForm w (p : ℝ × EuclideanSpace ℝ (Fin 3)) = 0)
    (hwq : lorentzForm w (q : ℝ × EuclideanSpace ℝ (Fin 3)) = 0)
    (hwz : lorentzForm w z = 0) (huz : lorentzForm u z < 0) (hvz : lorentzForm v z < 0)
    (huxu : lorentzForm u xu = 0) (hvxu : lorentzForm v xu < 0) (hwxu : lorentzForm w xu < 0) :
    Real.arccos (-lorentzForm u w) + Real.arccos (-lorentzForm v (-w)) =
      Real.arccos (-lorentzForm u v) := by
  obtain ⟨α, β, hw_eq⟩ := exists_linear_comb_of_orthogonal_two_hyperboloid hpq hu hv huv
    hup huq hvp hvq hwp hwq
  have h1 : β * lorentzForm v xu < 0 := by
    rw [hw_eq, lorentzForm_add_left, lorentzForm_smul_left, lorentzForm_smul_left,
      huxu, mul_zero, zero_add] at hwxu
    exact hwxu
  have hβ : 0 < β := by nlinarith
  have h2 : α * lorentzForm u z + β * lorentzForm v z = 0 := by
    rw [hw_eq, lorentzForm_add_left, lorentzForm_smul_left, lorentzForm_smul_left] at hwz
    exact hwz
  have hα : α < 0 := by nlinarith
  exact arccos_split_of_pos_comb hu hv hw huv (neg_pos.mpr hα) hβ (by rw [neg_neg]; exact hw_eq)

end WedgeSplitting

/-! ### 2. Dihedral Angle Identities for the Six-Simplex Triangulation -/

section TriangulationAngles

/-- Lifting `lorentzForm (1, kleinCoord v) w` to `lorentzForm v w` via `time_pos v`. -/
private lemma lorentzForm_hyperboloid_eq_time_mul
    (v : hyperboloid (EuclideanSpace ℝ (Fin 3))) (w : ℝ × EuclideanSpace ℝ (Fin 3)) :
    lorentzForm (v : ℝ × EuclideanSpace ℝ (Fin 3)) w =
      (v : ℝ × EuclideanSpace ℝ (Fin 3)).1 * lorentzForm (1, kleinCoord v) w := by
  have hv1 : (v : ℝ × EuclideanSpace ℝ (Fin 3)).1 ≠ 0 := (time_pos v).ne'
  rw [lorentzForm_apply, lorentzForm_apply, kleinCoord_def, inner_smul_left]
  simp only [starRingEnd_apply, star_trivial]
  field_simp [hv1]

private lemma lorentzForm_vertex_eq_zero_of_klein {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) {k : Fin 8}
    {w : ℝ × EuclideanSpace ℝ (Fin 3)}
    (h0 : lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ k) w = 0) :
    lorentzForm w (prismVertex h k : ℝ × EuclideanSpace ℝ (Fin 3)) = 0 := by
  rw [lorentzForm_comm, lorentzForm_hyperboloid_eq_time_mul, kleinCoord_prismVertex, h0, mul_zero]

private lemma lorentzForm_vertex_neg_of_klein {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) {k : Fin 8}
    {w : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hneg : lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ k) w < 0) :
    lorentzForm w (prismVertex h k : ℝ × EuclideanSpace ℝ (Fin 3)) < 0 := by
  rw [lorentzForm_comm, lorentzForm_hyperboloid_eq_time_mul, kleinCoord_prismVertex]
  exact mul_neg_of_pos_of_neg (time_pos (prismVertex h k)) hneg

/-- Outward face normals opposite vertices `0` and `3` of every canonical prism simplex `S_k`
coincide with the corresponding prism boundary face normals `prismNormal` and `prismTruncNormal`. -/
theorem prismSimplex_boundary_faceNormals {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    let n := prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
    let u := prismTruncNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
    (faceNormal (prismSimplex h 0) 0 = n 0 ∧ faceNormal (prismSimplex h 0) 3 = n 2) ∧
    (faceNormal (prismSimplex h 1) 0 = n 0 ∧ faceNormal (prismSimplex h 1) 3 = u 1) ∧
    (faceNormal (prismSimplex h 2) 0 = n 1 ∧ faceNormal (prismSimplex h 2) 3 = n 2) ∧
    (faceNormal (prismSimplex h 3) 0 = n 1 ∧ faceNormal (prismSimplex h 3) 3 = u 0) ∧
    (faceNormal (prismSimplex h 4) 0 = n 3 ∧ faceNormal (prismSimplex h 4) 3 = u 1) ∧
    (faceNormal (prismSimplex h 5) 0 = n 3 ∧ faceNormal (prismSimplex h 5) 3 = u 0) := by
  have hi := prismKleinVertex_incidence h
  have hn := isSpacelikeUnit_prismNormal h
  have hu := isSpacelikeUnit_prismTruncNormal h
  have hnd := isNondegenerateSimplex_prismSimplex h
  let P : Fin 8 → ℝ × EuclideanSpace ℝ (Fin 3) → Prop :=
    fun m w ↦ lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ m) w = 0
  let Q : Fin 8 → ℝ × EuclideanSpace ℝ (Fin 3) → Prop :=
    fun m w ↦ lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ m) w < 0
  have hmk0 : ∀ {k : Fin 6} {m0 m1 m2 m3 : Fin 8} {w : ℝ × EuclideanSpace ℝ (Fin 3)},
      prismSimplexIndices k = ![m0, m1, m2, m3] → IsSpacelikeUnit w →
      P m1 w → P m2 w → P m3 w → Q m0 w → faceNormal (prismSimplex h k) 0 = w :=
    fun {k _ _ _ _ w} hk hw h1 h2 h3 h0 ↦
      (faceNormal_eq_of_isSpacelikeUnit_orthogonal (by decide : 1 ≤ 3) (hnd k) hw
        (fun j hj ↦ by
          rw [prismSimplex_def, hk]; fin_cases j
          · exact absurd rfl hj
          · exact lorentzForm_vertex_eq_zero_of_klein h h1
          · exact lorentzForm_vertex_eq_zero_of_klein h h2
          · exact lorentzForm_vertex_eq_zero_of_klein h h3)
        (by rw [prismSimplex_def, hk]; exact lorentzForm_vertex_neg_of_klein h h0)).symm
  have hmk3 : ∀ {k : Fin 6} {m0 m1 m2 m3 : Fin 8} {w : ℝ × EuclideanSpace ℝ (Fin 3)},
      prismSimplexIndices k = ![m0, m1, m2, m3] → IsSpacelikeUnit w →
      P m0 w → P m1 w → P m2 w → Q m3 w → faceNormal (prismSimplex h k) 3 = w :=
    fun {k _ _ _ _ w} hk hw h0 h1 h2 h3 ↦
      (faceNormal_eq_of_isSpacelikeUnit_orthogonal (by decide : 1 ≤ 3) (hnd k) hw
        (fun j hj ↦ by
          rw [prismSimplex_def, hk]; fin_cases j
          · exact lorentzForm_vertex_eq_zero_of_klein h h0
          · exact lorentzForm_vertex_eq_zero_of_klein h h1
          · exact lorentzForm_vertex_eq_zero_of_klein h h2
          · exact absurd rfl hj)
        (by rw [prismSimplex_def, hk]; exact lorentzForm_vertex_neg_of_klein h h3)).symm
  exact ⟨
    ⟨hmk0 prismSimplexIndices_zero (hn 0) hi.1.2.2.1 hi.1.2.2.2.2.2.2.1 hi.1.2.2.2.2.2.2.2 hi.1.1,
     hmk3 prismSimplexIndices_zero (hn 2) hi.2.2.1.1 hi.2.2.1.2.2.1 hi.2.2.1.2.2.2.2.2.2.1
       hi.2.2.1.2.2.2.2.2.2.2⟩,
    ⟨hmk0 prismSimplexIndices_one (hn 0) hi.1.2.2.1 hi.1.2.2.2.1 hi.1.2.2.2.2.2.2.2 hi.1.1,
     hmk3 prismSimplexIndices_one (hu 1) hi.2.2.2.2.2.1 hi.2.2.2.2.2.2.2.1 hi.2.2.2.2.2.2.2.2.1
       hi.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨hmk0 prismSimplexIndices_two (hn 1) hi.2.1.2.2.2.2.1 hi.2.1.2.2.2.2.2.2.1 hi.2.1.2.2.2.2.2.2.2
       hi.2.1.1,
     hmk3 prismSimplexIndices_two (hn 2) hi.2.2.1.1 hi.2.2.1.2.2.2.2.1 hi.2.2.1.2.2.2.2.2.2.1
       hi.2.2.1.2.2.2.2.2.2.2⟩,
    ⟨hmk0 prismSimplexIndices_three (hn 1) hi.2.1.2.2.2.2.1 hi.2.1.2.2.2.2.2.1 hi.2.1.2.2.2.2.2.2.2
       hi.2.1.1,
     hmk3 prismSimplexIndices_three (hu 0) hi.2.2.2.2.1.1 hi.2.2.2.2.1.2.2.2.2.1
       hi.2.2.2.2.1.2.2.2.2.2.1 hi.2.2.2.2.1.2.2.2.2.2.2.2⟩,
    ⟨hmk0 prismSimplexIndices_four (hn 3) hi.2.2.2.1.2.1 hi.2.2.2.1.2.2.2.1
       hi.2.2.2.1.2.2.2.2.2.2.2 hi.2.2.2.1.1,
     hmk3 prismSimplexIndices_four (hu 1) hi.2.2.2.2.2.1 hi.2.2.2.2.2.2.1 hi.2.2.2.2.2.2.2.2.1
       hi.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨hmk0 prismSimplexIndices_five (hn 3) hi.2.2.2.1.2.1 hi.2.2.2.1.2.2.2.2.2.1
       hi.2.2.2.1.2.2.2.2.2.2.2 hi.2.2.2.1.1,
     hmk3 prismSimplexIndices_five (hu 0) hi.2.2.2.2.1.1 hi.2.2.2.2.1.2.1 hi.2.2.2.2.1.2.2.2.2.2.1
       hi.2.2.2.2.1.2.2.2.2.2.2.2⟩⟩

/-- Two unit spacelike vectors orthogonal to a common hyperboloid point `p` that are not collinear
(witnessed by `⟨u, z⟩ = 0` and `⟨v, z⟩ ≠ 0`) satisfy `|⟨u, v⟩| < 1`. -/
private lemma abs_lorentzForm_lt_one_of_orthogonal_hyperboloid
    {p : hyperboloid (EuclideanSpace ℝ (Fin 3))} {u v z : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsSpacelikeUnit u) (hv : IsSpacelikeUnit v)
    (hup : lorentzForm u (p : ℝ × EuclideanSpace ℝ (Fin 3)) = 0)
    (hvp : lorentzForm v (p : ℝ × EuclideanSpace ℝ (Fin 3)) = 0)
    (huz : lorentzForm u z = 0) (hvz : lorentzForm v z ≠ 0) :
    |lorentzForm u v| < 1 := by
  set c := lorentzForm u v
  let r := u - c • v
  have hrp : r ∈ tangent p := by
    rw [mem_tangent]
    have h := lorentzForm_apply (p : ℝ × EuclideanSpace ℝ (Fin 3)) r
    have h0 : lorentzForm (p : ℝ × EuclideanSpace ℝ (Fin 3)) r = 0 := by
      dsimp only [r]
      rw [map_sub, map_smul, smul_eq_mul, lorentzForm_comm _ u, lorentzForm_comm _ v, hup, hvp]
      ring
    linarith
  have hr_ne : (⟨r, hrp⟩ : tangent p) ≠ 0 := by
    intro h0
    have hr0 : r = 0 := congrArg Subtype.val h0
    have hrz : lorentzForm r z = 0 := by rw [hr0, lorentzForm_comm, map_zero]
    dsimp only [r] at hrz
    rw [sub_eq_add_neg, lorentzForm_add_left, lorentzForm_neg_left, lorentzForm_smul_left,
      huz, zero_add, neg_eq_zero] at hrz
    have hc0 : c = 0 := (mul_eq_zero.mp hrz).resolve_right hvz
    have hu0 : u = 0 := by dsimp only [r] at hr0; rw [hc0, zero_smul, sub_zero] at hr0; exact hr0
    have h1 := isSpacelikeUnit_iff.mp hu
    rw [hu0, map_zero] at h1; norm_num at h1
  have hpos := lorentzForm_self_pos p ⟨r, hrp⟩ hr_ne
  have hrr : lorentzForm r r = 1 - c ^ 2 := by
    dsimp only [r]
    rw [sub_eq_add_neg, lorentzForm_add_left, lorentzForm_neg_left, lorentzForm_smul_left,
      map_add, map_neg, map_smul, map_add, map_neg, map_smul, smul_eq_mul, smul_eq_mul,
      isSpacelikeUnit_iff.mp hu, isSpacelikeUnit_iff.mp hv, lorentzForm_comm v u]
    ring
  have hsq : c ^ 2 < 1 := by linarith
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

/-- If `q` is Lorentz-orthogonal to three vertices of a nondegenerate 3-simplex `v` and strictly
negative on the fourth vertex `v i`, then `0 < lorentzForm q q` and
`faceNormal v i = (Real.sqrt (lorentzForm q q))⁻¹ • q`. -/
private lemma faceNormal_eq_inv_sqrt_smul {v : Fin 4 → hyperboloid (EuclideanSpace ℝ (Fin 3))}
    (hv : IsNondegenerateSimplex v) {i : Fin 4} {q : ℝ × EuclideanSpace ℝ (Fin 3)}
    (h0 : ∀ j : Fin 4, j ≠ i → lorentzForm q (v j : ℝ × EuclideanSpace ℝ (Fin 3)) = 0)
    (hneg : lorentzForm q (v i : ℝ × EuclideanSpace ℝ (Fin 3)) < 0) :
    0 < lorentzForm q q ∧ faceNormal v i = (Real.sqrt (lorentzForm q q))⁻¹ • q := by
  set c := -lorentzForm q (v i : ℝ × EuclideanSpace ℝ (Fin 3))
  have hc : 0 < c := neg_pos.mpr hneg
  have hdual : c⁻¹ • q = dualVec v i := by
    refine dualVec_eq_of_lorentzForm hv fun j ↦ ?_
    rw [lorentzForm_smul_left]
    by_cases hj : i = j
    · subst hj; simp only [↓reduceIte, c]; rw [inv_neg, neg_mul, inv_mul_cancel₀ hneg.ne]
    · simp only [hj, ↓reduceIte, h0 j (Ne.symm hj), mul_zero, neg_zero]
  have hdd := lorentzForm_dualVec_self_pos (by decide : 1 ≤ 3) hv i
  have hqq : 0 < lorentzForm q q := by
    rw [← hdual, lorentzForm_smul_left, map_smul, smul_eq_mul] at hdd
    nlinarith [sq_pos_of_pos (inv_pos.mpr hc)]
  refine ⟨hqq, ?_⟩
  have hunit : IsSpacelikeUnit ((Real.sqrt (lorentzForm q q))⁻¹ • q) := by
    rw [isSpacelikeUnit_iff, lorentzForm_smul_left, map_smul, smul_eq_mul]
    have hmul : (Real.sqrt (lorentzForm q q))⁻¹ * ((Real.sqrt (lorentzForm q q))⁻¹ *
        lorentzForm q q) = lorentzForm q q / Real.sqrt (lorentzForm q q) ^ 2 := by ring
    rw [hmul, Real.sq_sqrt hqq.le, div_self hqq.ne']
  exact (faceNormal_eq_of_isSpacelikeUnit_orthogonal (by decide : 1 ≤ 3) hv hunit
    (fun j hj ↦ by rw [lorentzForm_smul_left, h0 j hj, mul_zero])
    (by rw [lorentzForm_smul_left]
        exact mul_neg_of_pos_of_neg (inv_pos.mpr (Real.sqrt_pos.mpr hqq)) hneg)).symm

/-- Shared-facet sign reversal and explicit positive rescaling from a single separating Lorentz
vector `q`. -/
private lemma faceNormal_pair_of_vector {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ)
    {k₁ k₂ : Fin 6} {i₁ i₂ : Fin 4} {q : ℝ × EuclideanSpace ℝ (Fin 3)}
    (h0_1 : ∀ j : Fin 4, j ≠ i₁ →
      lorentzForm q (prismSimplex h k₁ j : ℝ × EuclideanSpace ℝ (Fin 3)) = 0)
    (hneg_1 : lorentzForm q (prismSimplex h k₁ i₁ : ℝ × EuclideanSpace ℝ (Fin 3)) < 0)
    (h0_2 : ∀ j : Fin 4, j ≠ i₂ →
      lorentzForm q (prismSimplex h k₂ j : ℝ × EuclideanSpace ℝ (Fin 3)) = 0)
    (hpos_2 : 0 < lorentzForm q (prismSimplex h k₂ i₂ : ℝ × EuclideanSpace ℝ (Fin 3))) :
    0 < lorentzForm q q ∧
    faceNormal (prismSimplex h k₁) i₁ = (Real.sqrt (lorentzForm q q))⁻¹ • q ∧
    faceNormal (prismSimplex h k₂) i₂ = -faceNormal (prismSimplex h k₁) i₁ := by
  obtain ⟨hqq, hf1⟩ := faceNormal_eq_inv_sqrt_smul (isNondegenerateSimplex_prismSimplex h k₁)
    h0_1 hneg_1
  obtain ⟨_, hf2⟩ := faceNormal_eq_inv_sqrt_smul (isNondegenerateSimplex_prismSimplex h k₂)
    (q := -q) (fun j hj ↦ by rw [lorentzForm_neg_left, h0_2 j hj, neg_zero])
    (by rw [lorentzForm_neg_left]; exact neg_neg_of_pos hpos_2)
  refine ⟨hqq, hf1, ?_⟩
  rw [hf2, hf1, lorentzForm_neg_left, map_neg, neg_neg, smul_neg]

private lemma faceNormal_pair_of_diff {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ)
    {k₁ k₂ : Fin 6} {i : Fin 4} {r v₁ v₂ p₁ p₂ : Fin 8} {a b : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hs₁ : ∀ j : Fin 4, j ≠ i →
      prismSimplexIndices k₁ j = r ∨ prismSimplexIndices k₁ j = p₁ ∨ prismSimplexIndices k₁ j = p₂)
    (hv₁ : prismSimplexIndices k₁ i = v₁)
    (hs₂ : ∀ j : Fin 4, j ≠ i →
      prismSimplexIndices k₂ j = r ∨ prismSimplexIndices k₂ j = p₁ ∨ prismSimplexIndices k₂ j = p₂)
    (hv₂ : prismSimplexIndices k₂ i = v₂)
    (har : lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r) a < 0)
    (hbr : lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r) b < 0)
    (hap1 : lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ p₁) a = 0)
    (hbp1 : lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ p₁) b = 0)
    (hap2 : lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ p₂) a = 0)
    (hbp2 : lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ p₂) b = 0)
    (ha1 : lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ v₁) a < 0)
    (hb1 : lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ v₁) b = 0)
    (ha2 : lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ v₂) a = 0)
    (hb2 : lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ v₂) b < 0) :
    let q := (-lorentzForm a (prismVertex h r : ℝ × EuclideanSpace ℝ (Fin 3)))⁻¹ • a -
      (-lorentzForm b (prismVertex h r : ℝ × EuclideanSpace ℝ (Fin 3)))⁻¹ • b
    0 < lorentzForm q q ∧
    faceNormal (prismSimplex h k₁) i = (Real.sqrt (lorentzForm q q))⁻¹ • q ∧
    faceNormal (prismSimplex h k₂) i = -faceNormal (prismSimplex h k₁) i := by
  have ca_pos := neg_pos.mpr (lorentzForm_vertex_neg_of_klein h har)
  have cb_pos := neg_pos.mpr (lorentzForm_vertex_neg_of_klein h hbr)
  have hq : ∀ x, lorentzForm ((-lorentzForm a (prismVertex h r : ℝ × EuclideanSpace ℝ (Fin 3)))⁻¹ •
        a - (-lorentzForm b (prismVertex h r : ℝ × EuclideanSpace ℝ (Fin 3)))⁻¹ • b) x =
      (-lorentzForm a (prismVertex h r : ℝ × EuclideanSpace ℝ (Fin 3)))⁻¹ * lorentzForm a x -
      (-lorentzForm b (prismVertex h r : ℝ × EuclideanSpace ℝ (Fin 3)))⁻¹ * lorentzForm b x :=
    fun x ↦ by
      rw [sub_eq_add_neg, lorentzForm_add_left, lorentzForm_neg_left,
        lorentzForm_smul_left, lorentzForm_smul_left, sub_eq_add_neg]
  have hzero : ∀ {m : Fin 8}, (m = r ∨ m = p₁ ∨ m = p₂) →
      lorentzForm ((-lorentzForm a (prismVertex h r : ℝ × EuclideanSpace ℝ (Fin 3)))⁻¹ • a -
        (-lorentzForm b (prismVertex h r : ℝ × EuclideanSpace ℝ (Fin 3)))⁻¹ • b)
        (prismVertex h m : ℝ × EuclideanSpace ℝ (Fin 3)) = 0 := by
    intro m hm; rw [hq]
    rcases hm with rfl | rfl | rfl
    · have ha_ne : lorentzForm a (prismVertex h m : ℝ × EuclideanSpace ℝ (Fin 3)) ≠ 0 := by linarith
      have hb_ne : lorentzForm b (prismVertex h m : ℝ × EuclideanSpace ℝ (Fin 3)) ≠ 0 := by linarith
      field_simp [ha_ne, hb_ne]; ring
    · rw [lorentzForm_vertex_eq_zero_of_klein h hap1, lorentzForm_vertex_eq_zero_of_klein h hbp1]
      ring
    · rw [lorentzForm_vertex_eq_zero_of_klein h hap2, lorentzForm_vertex_eq_zero_of_klein h hbp2]
      ring
  refine faceNormal_pair_of_vector h
    (fun j hj ↦ by rw [prismSimplex_def]; exact hzero (hs₁ j hj))
    (by
      rw [prismSimplex_def, hv₁, hq, lorentzForm_vertex_eq_zero_of_klein h hb1, mul_zero, sub_zero]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr ca_pos) (lorentzForm_vertex_neg_of_klein h ha1))
    (fun j hj ↦ by rw [prismSimplex_def]; exact hzero (hs₂ j hj))
    (by
      rw [prismSimplex_def, hv₂, hq, lorentzForm_vertex_eq_zero_of_klein h ha2, mul_zero, zero_sub]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg (inv_pos.mpr cb_pos)
        (lorentzForm_vertex_neg_of_klein h hb2)))

private lemma prism_cone_vectors {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    let V : Fin 8 → ℝ × EuclideanSpace ℝ (Fin 3) := fun m ↦ prismVertex h m
    let W0 := faceNormal (prismSimplex h 0) 1
    let W1 := faceNormal (prismSimplex h 0) 2
    let W2 := faceNormal (prismSimplex h 1) 1
    let W3 := faceNormal (prismSimplex h 4) 2
    let W4 := faceNormal (prismSimplex h 3) 1
    let W5 := faceNormal (prismSimplex h 2) 2
    (faceNormal (prismSimplex h 2) 1 = -W0 ∧
     faceNormal (prismSimplex h 1) 2 = -W1 ∧
     faceNormal (prismSimplex h 4) 1 = -W2 ∧
     faceNormal (prismSimplex h 5) 2 = -W3 ∧
     faceNormal (prismSimplex h 5) 1 = -W4 ∧
     faceNormal (prismSimplex h 3) 2 = -W5) ∧
    (lorentzForm W2 (V 6) < 0 ∧ lorentzForm (-W2) (V 1) < 0 ∧
     lorentzForm (-W4) (V 1) < 0 ∧ lorentzForm (-W4) (V 3) < 0 ∧
     lorentzForm (-W0) (V 5) < 0) ∧
    (∃ c0 c2 c4 : ℝ, 0 < c0 ∧ 0 < c2 ∧ 0 < c4 ∧
      c0 • W0 + c2 • (-W2) + c4 • W4 = 0) := by
  have hi := prismKleinVertex_incidence h
  let n := prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
  let u := prismTruncNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
  let V : Fin 8 → ℝ × EuclideanSpace ℝ (Fin 3) := fun m ↦ prismVertex h m
  have h1 : ∀ {k : Fin 6} {m0 m1 m2 m3 : Fin 8}, prismSimplexIndices k = ![m0, m1, m2, m3] →
      (∀ j : Fin 4, j ≠ 1 → prismSimplexIndices k j = m0 ∨ prismSimplexIndices k j = m2 ∨
        prismSimplexIndices k j = m3) ∧ prismSimplexIndices k 1 = m1 := fun hk ↦
    ⟨fun j hj ↦ by rw [hk]; fin_cases j <;> simp_all, by rw [hk]; rfl⟩
  have h2 : ∀ {k : Fin 6} {m0 m1 m2 m3 : Fin 8}, prismSimplexIndices k = ![m0, m1, m2, m3] →
      (∀ j : Fin 4, j ≠ 2 → prismSimplexIndices k j = m3 ∨ prismSimplexIndices k j = m0 ∨
        prismSimplexIndices k j = m1) ∧ prismSimplexIndices k 2 = m2 := fun hk ↦
    ⟨fun j hj ↦ by rw [hk]; fin_cases j <;> simp_all, by rw [hk]; rfl⟩
  obtain ⟨hq0, hW0_eq, hneg0⟩ := faceNormal_pair_of_diff h
    (h1 prismSimplexIndices_zero).1 (h1 prismSimplexIndices_zero).2
    (h1 prismSimplexIndices_two).1 (h1 prismSimplexIndices_two).2 (a := n 1) (b := n 0)
    hi.2.1.1 hi.1.1 hi.2.1.2.2.2.2.2.2.1 hi.1.2.2.2.2.2.2.1 hi.2.1.2.2.2.2.2.2.2 hi.1.2.2.2.2.2.2.2
    hi.2.1.2.2.1 hi.1.2.2.1 hi.2.1.2.2.2.2.1 hi.1.2.2.2.2.1
  obtain ⟨hq2, hW2_eq, hneg2⟩ := faceNormal_pair_of_diff h
    (h1 prismSimplexIndices_one).1 (h1 prismSimplexIndices_one).2
    (h1 prismSimplexIndices_four).1 (h1 prismSimplexIndices_four).2 (a := n 3) (b := n 0)
    hi.2.2.2.1.1 hi.1.1 hi.2.2.2.1.2.2.2.1 hi.1.2.2.2.1 hi.2.2.2.1.2.2.2.2.2.2.2 hi.1.2.2.2.2.2.2.2
    hi.2.2.2.1.2.2.1 hi.1.2.2.1 hi.2.2.2.1.2.1 hi.1.2.1
  obtain ⟨hq4, hW4_eq, hneg4⟩ := faceNormal_pair_of_diff h
    (h1 prismSimplexIndices_three).1 (h1 prismSimplexIndices_three).2
    (h1 prismSimplexIndices_five).1 (h1 prismSimplexIndices_five).2 (a := n 3) (b := n 1)
    hi.2.2.2.1.1 hi.2.1.1 hi.2.2.2.1.2.2.2.2.2.1 hi.2.1.2.2.2.2.2.1 hi.2.2.2.1.2.2.2.2.2.2.2
    hi.2.1.2.2.2.2.2.2.2 hi.2.2.2.1.2.2.2.2.1 hi.2.1.2.2.2.2.1 hi.2.2.2.1.2.1 hi.2.1.2.1
  obtain ⟨_, _, hneg1⟩ := faceNormal_pair_of_diff h
    (h2 prismSimplexIndices_zero).1 (h2 prismSimplexIndices_zero).2
    (h2 prismSimplexIndices_one).1 (h2 prismSimplexIndices_one).2 (a := u 1) (b := n 2)
    hi.2.2.2.2.2.2.2.2.2.2.2.2 hi.2.2.1.2.2.2.2.2.2.2 hi.2.2.2.2.2.1 hi.2.2.1.1
    hi.2.2.2.2.2.2.2.1 hi.2.2.1.2.2.1 hi.2.2.2.2.2.2.2.2.2.2.2.1 hi.2.2.1.2.2.2.2.2.2.1
    hi.2.2.2.2.2.2.2.2.1 hi.2.2.1.2.2.2.1
  obtain ⟨_, _, hneg3⟩ := faceNormal_pair_of_diff h
    (h2 prismSimplexIndices_four).1 (h2 prismSimplexIndices_four).2
    (h2 prismSimplexIndices_five).1 (h2 prismSimplexIndices_five).2 (a := u 0) (b := u 1)
    hi.2.2.2.2.1.2.2.2.2.2.2.2 hi.2.2.2.2.2.2.2.2.2.2.2.2 hi.2.2.2.2.1.1 hi.2.2.2.2.2.1
    hi.2.2.2.2.1.2.1 hi.2.2.2.2.2.2.1 hi.2.2.2.2.1.2.2.2.1 hi.2.2.2.2.2.2.2.2.1
    hi.2.2.2.2.1.2.2.2.2.2.1 hi.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, hneg5⟩ := faceNormal_pair_of_diff h
    (h2 prismSimplexIndices_two).1 (h2 prismSimplexIndices_two).2
    (h2 prismSimplexIndices_three).1 (h2 prismSimplexIndices_three).2 (a := u 0) (b := n 2)
    hi.2.2.2.2.1.2.2.2.2.2.2.2 hi.2.2.1.2.2.2.2.2.2.2 hi.2.2.2.2.1.1 hi.2.2.1.1
    hi.2.2.2.2.1.2.2.2.2.1 hi.2.2.1.2.2.2.2.1 hi.2.2.2.2.1.2.2.2.2.2.2.1 hi.2.2.1.2.2.2.2.2.2.1
    hi.2.2.2.2.1.2.2.2.2.2.1 hi.2.2.1.2.2.2.2.2.1
  have hdiff_neg : ∀ {a b : ℝ × EuclideanSpace ℝ (Fin 3)} {m : Fin 8},
      lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 0) a < 0 →
      lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ m) a < 0 →
      lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ m) b = 0 →
      lorentzForm ((-lorentzForm a (V 0))⁻¹ • a - (-lorentzForm b (V 0))⁻¹ • b) (V m) < 0 := by
    intro a b m ha0 ham hbm
    rw [sub_eq_add_neg, lorentzForm_add_left, lorentzForm_neg_left, lorentzForm_smul_left,
      lorentzForm_smul_left, lorentzForm_vertex_eq_zero_of_klein h hbm,
      mul_zero, neg_zero, add_zero]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (neg_pos.mpr (lorentzForm_vertex_neg_of_klein h ha0)))
      (lorentzForm_vertex_neg_of_klein h ham)
  have hdiff_pos : ∀ {a b : ℝ × EuclideanSpace ℝ (Fin 3)} {m : Fin 8},
      lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 0) b < 0 →
      lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ m) a = 0 →
      lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ m) b < 0 →
      0 < lorentzForm ((-lorentzForm a (V 0))⁻¹ • a - (-lorentzForm b (V 0))⁻¹ • b) (V m) := by
    intro a b m hb0 ham hbm
    rw [sub_eq_add_neg, lorentzForm_add_left, lorentzForm_neg_left, lorentzForm_smul_left,
      lorentzForm_smul_left, lorentzForm_vertex_eq_zero_of_klein h ham, mul_zero, zero_add]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg
      (inv_pos.mpr (neg_pos.mpr (lorentzForm_vertex_neg_of_klein h hb0)))
      (lorentzForm_vertex_neg_of_klein h hbm))
  refine ⟨⟨hneg0, hneg1, hneg2, hneg3, hneg4, hneg5⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hW2_eq, lorentzForm_smul_left]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (Real.sqrt_pos.mpr hq2))
      (hdiff_neg hi.2.2.2.1.1 hi.2.2.2.1.2.2.2.2.2.2.1 hi.1.2.2.2.2.2.2.1)
  · rw [lorentzForm_neg_left, hW2_eq, lorentzForm_smul_left, neg_lt_zero]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hq2))
      (hdiff_pos hi.1.1 hi.2.2.2.1.2.1 hi.1.2.1)
  · rw [lorentzForm_neg_left, hW4_eq, lorentzForm_smul_left, neg_lt_zero]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hq4))
      (hdiff_pos hi.2.1.1 hi.2.2.2.1.2.1 hi.2.1.2.1)
  · rw [lorentzForm_neg_left, hW4_eq, lorentzForm_smul_left, neg_lt_zero]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hq4))
      (hdiff_pos hi.2.1.1 hi.2.2.2.1.2.2.2.1 hi.2.1.2.2.2.1)
  · rw [lorentzForm_neg_left, hW0_eq, lorentzForm_smul_left, neg_lt_zero]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hq0))
      (hdiff_pos hi.1.1 hi.2.1.2.2.2.2.2.1 hi.1.2.2.2.2.2.1)
  · refine ⟨_, _, _, Real.sqrt_pos.mpr hq0, Real.sqrt_pos.mpr hq2, Real.sqrt_pos.mpr hq4, ?_⟩
    rw [hW0_eq, hW2_eq, hW4_eq, smul_neg, smul_smul, smul_smul, smul_smul,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hq0).ne',
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hq2).ne',
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hq4).ne', one_smul, one_smul, one_smul]
    abel

/-- Opposite outward face normals across the six shared interior cone facets `[0, X, 7]`. -/
theorem prismSimplex_cone_faceNormals_neg {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    faceNormal (prismSimplex h 2) 1 = -faceNormal (prismSimplex h 0) 1 ∧
    faceNormal (prismSimplex h 1) 2 = -faceNormal (prismSimplex h 0) 2 ∧
    faceNormal (prismSimplex h 4) 1 = -faceNormal (prismSimplex h 1) 1 ∧
    faceNormal (prismSimplex h 5) 2 = -faceNormal (prismSimplex h 4) 2 ∧
    faceNormal (prismSimplex h 5) 1 = -faceNormal (prismSimplex h 3) 1 ∧
    faceNormal (prismSimplex h 3) 2 = -faceNormal (prismSimplex h 2) 2 :=
  (prism_cone_vectors h).1

/-- Helper: `matrixFaceAngle (edgeMatrix v) i j = dihedralAngle v i j` for any nondegenerate
3-simplex `v`. -/
private lemma matrixFaceAngle_edgeMatrix_eq_dihedralAngle
    {v : Fin 4 → hyperboloid (EuclideanSpace ℝ (Fin 3))}
    (hv : IsNondegenerateSimplex v) (i j : Fin 4) :
    matrixFaceAngle (edgeMatrix v) i j = dihedralAngle v i j := by
  rw [matrixFaceAngle_def, dihedralAngle_def, faceGramMatrix_eq_cofactor_div_three hv i j, neg_div]

private lemma arccos_neg_lorentzForm_neg_pair
    {u w : ℝ × EuclideanSpace ℝ (Fin 3)} :
    Real.arccos (-lorentzForm u w) + Real.arccos (-lorentzForm u (-w)) = Real.pi := by
  rw [map_neg, neg_neg, Real.arccos_neg]; ring

/-- Complete set of 19 dihedral-angle sum identities for the six-simplex triangulation of a
compact hyperbolic quadrilateral prism:
- 6 essential prism edges sum to `θ₁, θ₂, θ₃, θ₅, θ₆, μ`;
- 6 right-angled truncation edges sum to `π / 2`;
- 6 face diagonals sum to `π`;
- the main interior diagonal `(V₀, V₇)` sums to `2π`. -/
theorem prismSimplex_dihedralAngle_identities {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    let d : Fin 6 → Fin 4 → Fin 4 → ℝ := fun k i j ↦ dihedralAngle (prismSimplex h k) i j
    -- 6 essential edges
    (d 0 0 1 + d 2 0 1 = θ₁ ∧ d 0 0 3 = θ₂ ∧ d 2 0 3 = θ₃ ∧
     d 3 0 1 + d 5 0 1 = θ₅ ∧ d 1 0 1 + d 4 0 1 = θ₆ ∧
     d 4 2 3 + d 5 2 3 = prismMu θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) ∧
    -- 6 right-angled truncation edges
    (d 0 2 3 + d 1 2 3 = Real.pi / 2 ∧ d 2 2 3 + d 3 2 3 = Real.pi / 2 ∧
     d 1 0 3 = Real.pi / 2 ∧ d 3 0 3 = Real.pi / 2 ∧
     d 4 0 3 = Real.pi / 2 ∧ d 5 0 3 = Real.pi / 2) ∧
    -- 6 face diagonals
    (d 0 1 3 + d 2 1 3 = Real.pi ∧ d 0 0 2 + d 1 0 2 = Real.pi ∧
     d 2 0 2 + d 3 0 2 = Real.pi ∧ d 4 0 2 + d 5 0 2 = Real.pi ∧
     d 1 1 3 + d 4 1 3 = Real.pi ∧ d 3 1 3 + d 5 1 3 = Real.pi) ∧
    -- main interior diagonal (V₀, V₇)
    (d 0 1 2 + d 1 1 2 + d 2 1 2 + d 3 1 2 + d 4 1 2 + d 5 1 2 = 2 * Real.pi) := by
  have hb := prismSimplex_boundary_faceNormals h
  obtain ⟨hc, hsigns, ⟨c0, c2, c4, hc0, hc2, hc4, hdep⟩⟩ := prism_cone_vectors h
  have hi := prismKleinVertex_incidence h
  have hG := normalGramMatrix_prismNormal h
  have htr := lorentzForm_prismTruncNormal_prismNormal h
  have htr01 := lorentzForm_prismTruncNormal_01 h
  have hn := isSpacelikeUnit_prismNormal h
  have hu := isSpacelikeUnit_prismTruncNormal h
  have hnd := isNondegenerateSimplex_prismSimplex h
  have hd_eq : ∀ (k : Fin 6) (i j : Fin 4),
      dihedralAngle (prismSimplex h k) i j =
        Real.arccos (-lorentzForm (faceNormal (prismSimplex h k) i)
          (faceNormal (prismSimplex h k) j)) := fun k i j ↦ by
    rw [dihedralAngle_def, faceGramMatrix_apply]
  have hGn : ∀ i j : Fin 4,
      lorentzForm (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ i) (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ j) =
        prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ i j := fun i j ↦ by
    rw [← normalGramMatrix_apply, hG]
  have hZ := fun {w : ℝ × EuclideanSpace ℝ (Fin 3)} {m : Fin 8} h0 ↦
    lorentzForm_vertex_eq_zero_of_klein h (w := w) (k := m) h0
  have hN := fun {w : ℝ × EuclideanSpace ℝ (Fin 3)} {m : Fin 8} hlt ↦
    lorentzForm_vertex_neg_of_klein h (w := w) (k := m) hlt
  have hW_orth : ∀ {k : Fin 6} {i j : Fin 4} {m : Fin 8}, j ≠ i →
      prismSimplexIndices k j = m →
      lorentzForm (faceNormal (prismSimplex h k) i)
        (prismVertex h m : ℝ × EuclideanSpace ℝ (Fin 3)) = 0 := fun {k i j _} hj hm ↦ by
    rw [← hm]; simpa only [prismSimplex_def] using lorentzForm_faceNormal_vertex_eq_zero (hnd k) hj
  have hW_neg : ∀ {k : Fin 6} {i : Fin 4} {m : Fin 8}, prismSimplexIndices k i = m →
      lorentzForm (faceNormal (prismSimplex h k) i)
        (prismVertex h m : ℝ × EuclideanSpace ℝ (Fin 3)) < 0 := fun {k i _} hm ↦ by
    rw [← hm]
    simpa only [prismSimplex_def] using
      lorentzForm_faceNormal_vertex_neg (by decide : 1 ≤ 3) (hnd k) i
  have hW_unit : ∀ (k : Fin 6) (i : Fin 4), IsSpacelikeUnit (faceNormal (prismSimplex h k) i) :=
    fun k i ↦ isSpacelikeUnit_faceNormal (by decide : 1 ≤ 3) (hnd k) i
  have hne : ∀ {k : Fin 6} {a b : Fin 4} {ma mb : Fin 8}, a ≠ b →
      prismSimplexIndices k a = ma → prismSimplexIndices k b = mb →
      prismVertex h ma ≠ prismVertex h mb := fun {k _ _ _ _} hab ha hb ↦ by
    rw [← ha, ← hb]; simpa only [prismSimplex_def] using (hnd k).injective.ne hab
  have habs_cos : ∀ {θ : ℝ}, θ ∈ Set.Ioo 0 Real.pi → |-Real.cos θ| < 1 := fun {θ} hθ ↦ by
    rw [abs_neg, abs_lt]
    exact ⟨by linarith [Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1.le le_rfl hθ.2, Real.cos_pi],
           by linarith [Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.2.le hθ.1, Real.cos_zero]⟩
  have harccos_cos : ∀ {θ : ℝ}, θ ∈ Set.Ioo 0 Real.pi → Real.arccos (Real.cos θ) = θ :=
    fun hθ ↦ Real.arccos_cos hθ.1.le hθ.2.le
  have hsp1 : ∀ {k : Fin 6} {m0 m1 m2 m3 : Fin 8} {u v : ℝ × EuclideanSpace ℝ (Fin 3)},
      prismSimplexIndices k = ![m0, m1, m2, m3] → IsSpacelikeUnit u → IsSpacelikeUnit v →
      |lorentzForm u v| < 1 →
      lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ m2) u = 0 →
      lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ m3) u = 0 →
      lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ m2) v = 0 →
      lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ m3) v = 0 →
      lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ m0) u < 0 →
      lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ m0) v < 0 →
      lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ m1) u = 0 →
      lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ m1) v < 0 →
      Real.arccos (-lorentzForm u (faceNormal (prismSimplex h k) 1)) +
        Real.arccos (-lorentzForm v (-faceNormal (prismSimplex h k) 1)) =
        Real.arccos (-lorentzForm u v) :=
    fun {k _ _ _ _ _ _} hk hu' hv' huv hu2 hu3 hv2 hv3 hu0 hv0 hu1 hv1 ↦
      arccos_split_of_witness (hne (k := k) (a := 2) (b := 3) (by decide) (by rw [hk]; rfl)
          (by rw [hk]; rfl))
        hu' hv' (hW_unit k 1) huv (hZ hu2) (hZ hu3) (hZ hv2) (hZ hv3)
        (hW_orth (k := k) (i := 1) (j := 2) (by decide) (by rw [hk]; rfl))
        (hW_orth (k := k) (i := 1) (j := 3) (by decide) (by rw [hk]; rfl))
        (hW_orth (k := k) (i := 1) (j := 0) (by decide) (by rw [hk]; rfl))
        (hN hu0) (hN hv0) (hZ hu1) (hN hv1) (hW_neg (k := k) (i := 1) (by rw [hk]; rfl))
  have hsp2 : ∀ {k : Fin 6} {m0 m1 m2 m3 : Fin 8} {u v : ℝ × EuclideanSpace ℝ (Fin 3)},
      prismSimplexIndices k = ![m0, m1, m2, m3] → IsSpacelikeUnit u → IsSpacelikeUnit v →
      |lorentzForm u v| < 1 →
      lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ m0) u = 0 →
      lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ m1) u = 0 →
      lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ m0) v = 0 →
      lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ m1) v = 0 →
      lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ m3) u < 0 →
      lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ m3) v < 0 →
      lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ m2) u = 0 →
      lorentzForm (1, prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ m2) v < 0 →
      Real.arccos (-lorentzForm u (faceNormal (prismSimplex h k) 2)) +
        Real.arccos (-lorentzForm v (-faceNormal (prismSimplex h k) 2)) =
        Real.arccos (-lorentzForm u v) :=
    fun {k _ _ _ _ _ _} hk hu' hv' huv hu0 hu1 hv0 hv1 hu3 hv3 hu2 hv2 ↦
      arccos_split_of_witness (hne (k := k) (a := 0) (b := 1) (by decide) (by rw [hk]; rfl)
          (by rw [hk]; rfl))
        hu' hv' (hW_unit k 2) huv (hZ hu0) (hZ hu1) (hZ hv0) (hZ hv1)
        (hW_orth (k := k) (i := 2) (j := 0) (by decide) (by rw [hk]; rfl))
        (hW_orth (k := k) (i := 2) (j := 1) (by decide) (by rw [hk]; rfl))
        (hW_orth (k := k) (i := 2) (j := 3) (by decide) (by rw [hk]; rfl))
        (hN hu3) (hN hv3) (hZ hu2) (hN hv2) (hW_neg (k := k) (i := 2) (by rw [hk]; rfl))
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- θ₁: S₀(0,1) + S₂(0,1)
    dsimp only; rw [hd_eq, hd_eq, hb.1.1, hb.2.2.1.1, hc.1,
      hsp1 prismSimplexIndices_zero (hn 0) (hn 1) (by rw [hGn 0 1]; exact habs_cos h.1)
        hi.1.2.2.2.2.2.2.1 hi.1.2.2.2.2.2.2.2 hi.2.1.2.2.2.2.2.2.1 hi.2.1.2.2.2.2.2.2.2
        hi.1.1 hi.2.1.1 hi.1.2.2.1 hi.2.1.2.2.1, hGn 0 1]
    change Real.arccos (-(-Real.cos θ₁)) = θ₁; rw [neg_neg]; exact harccos_cos h.1
  · -- θ₂: S₀(0,3)
    dsimp only; rw [hd_eq, hb.1.1, hb.1.2, hGn 0 2]
    change Real.arccos (-(-Real.cos θ₂)) = θ₂; rw [neg_neg]; exact harccos_cos h.2.1
  · -- θ₃: S₂(0,3)
    dsimp only; rw [hd_eq, hb.2.2.1.1, hb.2.2.1.2, hGn 1 2]
    change Real.arccos (-(-Real.cos θ₃)) = θ₃; rw [neg_neg]; exact harccos_cos h.2.2.1
  · -- θ₅: S₃(0,1) + S₅(0,1)
    dsimp only; rw [hd_eq, hd_eq, hb.2.2.2.1.1, hb.2.2.2.2.2.1, hc.2.2.2.2.1,
      hsp1 prismSimplexIndices_three (hn 1) (hn 3) (by rw [hGn 1 3]; exact habs_cos h.2.2.2.1)
        hi.2.1.2.2.2.2.2.1 hi.2.1.2.2.2.2.2.2.2 hi.2.2.2.1.2.2.2.2.2.1 hi.2.2.2.1.2.2.2.2.2.2.2
        hi.2.1.1 hi.2.2.2.1.1 hi.2.1.2.2.2.2.1 hi.2.2.2.1.2.2.2.2.1, hGn 1 3]
    change Real.arccos (-(-Real.cos θ₅)) = θ₅; rw [neg_neg]; exact harccos_cos h.2.2.2.1
  · -- θ₆: S₁(0,1) + S₄(0,1)
    dsimp only; rw [hd_eq, hd_eq, hb.2.1.1, hb.2.2.2.2.1.1, hc.2.2.1,
      hsp1 prismSimplexIndices_one (hn 0) (hn 3) (by rw [hGn 0 3]; exact habs_cos h.2.2.2.2.1)
        hi.1.2.2.2.1 hi.1.2.2.2.2.2.2.2 hi.2.2.2.1.2.2.2.1 hi.2.2.2.1.2.2.2.2.2.2.2
        hi.1.1 hi.2.2.2.1.1 hi.1.2.2.1 hi.2.2.2.1.2.2.1, hGn 0 3]
    change Real.arccos (-(-Real.cos θ₆)) = θ₆; rw [neg_neg]; exact harccos_cos h.2.2.2.2.1
  · -- μ: S₄(2,3) + S₅(2,3)
    dsimp only; rw [hd_eq, hd_eq, hb.2.2.2.2.1.2, hb.2.2.2.2.2.2, hc.2.2.2.1,
      lorentzForm_comm (faceNormal (prismSimplex h 4) 2),
      lorentzForm_comm (-faceNormal (prismSimplex h 4) 2),
      hsp2 prismSimplexIndices_four (hu 1) (hu 0)
        (by rw [lorentzForm_comm, htr01]; exact habs_cos (prismMu_mem_Ioo h))
        hi.2.2.2.2.2.1 hi.2.2.2.2.2.2.1 hi.2.2.2.2.1.1 hi.2.2.2.2.1.2.1
        hi.2.2.2.2.2.2.2.2.2.2.2.2 hi.2.2.2.2.1.2.2.2.2.2.2.2
        hi.2.2.2.2.2.2.2.2.1 hi.2.2.2.2.1.2.2.2.1, lorentzForm_comm, htr01, neg_neg]
    exact harccos_cos (prismMu_mem_Ioo h)
  · -- Right angle (V₀, V₂): S₀(2,3) + S₁(2,3)
    dsimp only; rw [hd_eq, hd_eq, hb.1.2, hb.2.1.2, hc.2.1,
      lorentzForm_comm (faceNormal (prismSimplex h 0) 2),
      lorentzForm_comm (-faceNormal (prismSimplex h 0) 2),
      hsp2 prismSimplexIndices_zero (hn 2) (hu 1)
        (by rw [lorentzForm_comm, htr.2.2.2.2.1, abs_zero]; norm_num)
        hi.2.2.1.1 hi.2.2.1.2.2.1 hi.2.2.2.2.2.1 hi.2.2.2.2.2.2.2.1
        hi.2.2.1.2.2.2.2.2.2.2 hi.2.2.2.2.2.2.2.2.2.2.2.2
        hi.2.2.1.2.2.2.2.2.2.1 hi.2.2.2.2.2.2.2.2.2.2.2.1,
      lorentzForm_comm, htr.2.2.2.2.1, neg_zero, Real.arccos_zero]
  · -- Right angle (V₀, V₄): S₂(2,3) + S₃(2,3)
    dsimp only; rw [hd_eq, hd_eq, hb.2.2.1.2, hb.2.2.2.1.2, hc.2.2.2.2.2,
      lorentzForm_comm (faceNormal (prismSimplex h 2) 2),
      lorentzForm_comm (-faceNormal (prismSimplex h 2) 2),
      hsp2 prismSimplexIndices_two (hn 2) (hu 0)
        (by rw [lorentzForm_comm, htr.2.1, abs_zero]; norm_num)
        hi.2.2.1.1 hi.2.2.1.2.2.2.2.1 hi.2.2.2.2.1.1 hi.2.2.2.2.1.2.2.2.2.1
        hi.2.2.1.2.2.2.2.2.2.2 hi.2.2.2.2.1.2.2.2.2.2.2.2
        hi.2.2.1.2.2.2.2.2.2.1 hi.2.2.2.2.1.2.2.2.2.2.2.1,
      lorentzForm_comm, htr.2.1, neg_zero, Real.arccos_zero]
  · dsimp only; rw [hd_eq, hb.2.1.1, hb.2.1.2, lorentzForm_comm, htr.2.2.2.1, neg_zero,
      Real.arccos_zero]
  · dsimp only; rw [hd_eq, hb.2.2.2.1.1, hb.2.2.2.1.2, lorentzForm_comm, htr.1, neg_zero,
      Real.arccos_zero]
  · dsimp only; rw [hd_eq, hb.2.2.2.2.1.1, hb.2.2.2.2.1.2, lorentzForm_comm, htr.2.2.2.2.2,
      neg_zero, Real.arccos_zero]
  · dsimp only; rw [hd_eq, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2, lorentzForm_comm, htr.2.2.1, neg_zero,
      Real.arccos_zero]
  · dsimp only; rw [hd_eq, hd_eq, hb.1.2, hb.2.2.1.2, hc.1,
      lorentzForm_comm (faceNormal (prismSimplex h 0) 1),
      lorentzForm_comm (-faceNormal (prismSimplex h 0) 1)]; exact arccos_neg_lorentzForm_neg_pair
  · dsimp only; rw [hd_eq, hd_eq, hb.1.1, hb.2.1.1, hc.2.1]; exact arccos_neg_lorentzForm_neg_pair
  · dsimp only; rw [hd_eq, hd_eq, hb.2.2.1.1, hb.2.2.2.1.1, hc.2.2.2.2.2]
    exact arccos_neg_lorentzForm_neg_pair
  · dsimp only; rw [hd_eq, hd_eq, hb.2.2.2.2.1.1, hb.2.2.2.2.2.1, hc.2.2.2.1]
    exact arccos_neg_lorentzForm_neg_pair
  · dsimp only; rw [hd_eq, hd_eq, hb.2.1.2, hb.2.2.2.2.1.2, hc.2.2.1,
      lorentzForm_comm (faceNormal (prismSimplex h 1) 1),
      lorentzForm_comm (-faceNormal (prismSimplex h 1) 1)]; exact arccos_neg_lorentzForm_neg_pair
  · dsimp only; rw [hd_eq, hd_eq, hb.2.2.2.1.2, hb.2.2.2.2.2.2, hc.2.2.2.2.1,
      lorentzForm_comm (faceNormal (prismSimplex h 3) 1),
      lorentzForm_comm (-faceNormal (prismSimplex h 3) 1)]; exact arccos_neg_lorentzForm_neg_pair
  · -- Main interior diagonal (V₀, V₇): sum of all 6 simplices = 2π
    dsimp only
    rw [hd_eq 0, hd_eq 1, hd_eq 2, hd_eq 3, hd_eq 4, hd_eq 5,
      hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
    have h07 : prismVertex h 0 ≠ prismVertex h 7 :=
      hne (k := 0) (a := 0) (b := 3) (by decide)
        (by rw [prismSimplexIndices_zero]; rfl) (by rw [prismSimplexIndices_zero]; rfl)
    have h01_0 := hW_orth (k := 0) (i := 1) (j := 0) (m := 0) (by decide)
      (by rw [prismSimplexIndices_zero]; rfl)
    have h01_3 := hW_orth (k := 0) (i := 1) (j := 3) (m := 7) (by decide)
      (by rw [prismSimplexIndices_zero]; rfl)
    have h01_2 := hW_orth (k := 0) (i := 1) (j := 2) (m := 6) (by decide)
      (by rw [prismSimplexIndices_zero]; rfl)
    have h11_0 := hW_orth (k := 1) (i := 1) (j := 0) (m := 0) (by decide)
      (by rw [prismSimplexIndices_one]; rfl)
    have h11_3 := hW_orth (k := 1) (i := 1) (j := 3) (m := 7) (by decide)
      (by rw [prismSimplexIndices_one]; rfl)
    have h11_2 := hW_orth (k := 1) (i := 1) (j := 2) (m := 3) (by decide)
      (by rw [prismSimplexIndices_one]; rfl)
    have h31_0 := hW_orth (k := 3) (i := 1) (j := 0) (m := 0) (by decide)
      (by rw [prismSimplexIndices_three]; rfl)
    have h31_3 := hW_orth (k := 3) (i := 1) (j := 3) (m := 7) (by decide)
      (by rw [prismSimplexIndices_three]; rfl)
    have h31_2 := hW_orth (k := 3) (i := 1) (j := 2) (m := 5) (by decide)
      (by rw [prismSimplexIndices_three]; rfl)
    have habs02 : |lorentzForm (faceNormal (prismSimplex h 0) 1)
        (faceNormal (prismSimplex h 1) 1)| < 1 :=
      abs_lorentzForm_lt_one_of_orthogonal_hyperboloid (hW_unit 0 1) (hW_unit 1 1)
        h01_0 h11_0 h01_2 hsigns.1.ne
    have hpair1 := arccos_split_of_witness h07 (hW_unit 0 1) (hW_unit 1 1) (hW_unit 0 2) habs02
      h01_0 h01_3 h11_0 h11_3
      (hW_orth (k := 0) (i := 2) (j := 0) (m := 0) (by decide)
        (by rw [prismSimplexIndices_zero]; rfl))
      (hW_orth (k := 0) (i := 2) (j := 3) (m := 7) (by decide)
        (by rw [prismSimplexIndices_zero]; rfl))
      (hW_orth (k := 0) (i := 2) (j := 1) (m := 2) (by decide)
        (by rw [prismSimplexIndices_zero]; rfl))
      (hW_neg (k := 0) (i := 1) (m := 2) (by rw [prismSimplexIndices_zero]; rfl))
      (hW_neg (k := 1) (i := 1) (m := 2) (by rw [prismSimplexIndices_one]; rfl))
      h01_2 hsigns.1 (hW_neg (k := 0) (i := 2) (m := 6) (by rw [prismSimplexIndices_zero]; rfl))
    have habs24 : |lorentzForm (-faceNormal (prismSimplex h 1) 1)
        (-faceNormal (prismSimplex h 3) 1)| < 1 :=
      abs_lorentzForm_lt_one_of_orthogonal_hyperboloid
        (isSpacelikeUnit_neg (hW_unit 1 1)) (isSpacelikeUnit_neg (hW_unit 3 1))
        (by rw [lorentzForm_neg_left, h11_0, neg_zero])
        (by rw [lorentzForm_neg_left, h31_0, neg_zero])
        (by rw [lorentzForm_neg_left, h11_2, neg_zero]) hsigns.2.2.2.1.ne
    have hpair2 := arccos_split_of_witness h07
      (isSpacelikeUnit_neg (hW_unit 1 1)) (isSpacelikeUnit_neg (hW_unit 3 1)) (hW_unit 4 2) habs24
      (by rw [lorentzForm_neg_left, h11_0, neg_zero])
      (by rw [lorentzForm_neg_left, h11_3, neg_zero])
      (by rw [lorentzForm_neg_left, h31_0, neg_zero])
      (by rw [lorentzForm_neg_left, h31_3, neg_zero])
      (hW_orth (k := 4) (i := 2) (j := 0) (m := 0) (by decide)
        (by rw [prismSimplexIndices_four]; rfl))
      (hW_orth (k := 4) (i := 2) (j := 3) (m := 7) (by decide)
        (by rw [prismSimplexIndices_four]; rfl))
      (hW_orth (k := 4) (i := 2) (j := 1) (m := 1) (by decide)
        (by rw [prismSimplexIndices_four]; rfl))
      hsigns.2.1 hsigns.2.2.1 (by rw [lorentzForm_neg_left, h11_2, neg_zero])
      hsigns.2.2.2.1 (hW_neg (k := 4) (i := 2) (m := 3) (by rw [prismSimplexIndices_four]; rfl))
    conv_rhs at hpair2 => rw [lorentzForm_neg_left, map_neg, neg_neg]
    have habs40 : |lorentzForm (faceNormal (prismSimplex h 3) 1)
        (-faceNormal (prismSimplex h 0) 1)| < 1 :=
      abs_lorentzForm_lt_one_of_orthogonal_hyperboloid
        (hW_unit 3 1) (isSpacelikeUnit_neg (hW_unit 0 1)) h31_0
        (by rw [lorentzForm_neg_left, h01_0, neg_zero]) h31_2 hsigns.2.2.2.2.ne
    have hpair3 := arccos_split_of_witness h07
      (hW_unit 3 1) (isSpacelikeUnit_neg (hW_unit 0 1)) (isSpacelikeUnit_neg (hW_unit 2 2)) habs40
      h31_0 h31_3
      (by rw [lorentzForm_neg_left, h01_0, neg_zero])
      (by rw [lorentzForm_neg_left, h01_3, neg_zero])
      (by rw [lorentzForm_neg_left,
        hW_orth (k := 2) (i := 2) (j := 0) (m := 0) (by decide)
          (by rw [prismSimplexIndices_two]; rfl), neg_zero])
      (by rw [lorentzForm_neg_left,
        hW_orth (k := 2) (i := 2) (j := 3) (m := 7) (by decide)
          (by rw [prismSimplexIndices_two]; rfl), neg_zero])
      (by rw [lorentzForm_neg_left,
        hW_orth (k := 2) (i := 2) (j := 1) (m := 4) (by decide)
          (by rw [prismSimplexIndices_two]; rfl), neg_zero])
      (hW_neg (k := 3) (i := 1) (m := 4) (by rw [prismSimplexIndices_three]; rfl))
      (by rw [← hc.1]
          exact hW_neg (k := 2) (i := 1) (m := 4) (by rw [prismSimplexIndices_two]; rfl))
      h31_2 hsigns.2.2.2.2
      (by rw [← hc.2.2.2.2.2]
          exact hW_neg (k := 3) (i := 2) (m := 5) (by rw [prismSimplexIndices_three]; rfl))
    conv_lhs at hpair3 => rw [neg_neg]
    conv_rhs at hpair3 => rw [map_neg, neg_neg]
    have h2pi := arccos_sum_three_eq_two_pi (hW_unit 0 1)
      (isSpacelikeUnit_neg (hW_unit 1 1)) (hW_unit 3 1)
      (by rw [map_neg, abs_neg]; exact habs02) hc0 hc2 hc4 hdep
    rw [map_neg, lorentzForm_neg_left] at h2pi
    linarith

end TriangulationAngles

/-! ### 3. Differentiability of `prismMu` and the Six-Simplex Edge Matrices -/

section PrismCalculus

private lemma differentiableAt_prismGram_invariants {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ → ℝ} {s₀ : ℝ}
    (h1 : DifferentiableAt ℝ θ₁ s₀) (h2 : DifferentiableAt ℝ θ₂ s₀)
    (h3 : DifferentiableAt ℝ θ₃ s₀) (h5 : DifferentiableAt ℝ θ₅ s₀)
    (h6 : DifferentiableAt ℝ θ₆ s₀) (hℓ : DifferentiableAt ℝ ℓ s₀) :
    let G := fun s ↦ prismGramMatrix (θ₁ s) (θ₂ s) (θ₃ s) (θ₅ s) (θ₆ s) (ℓ s)
    DifferentiableAt ℝ (fun s ↦ (G s).det) s₀ ∧
    DifferentiableAt ℝ (fun s ↦ (G s).cofactor 0 0) s₀ ∧
    DifferentiableAt ℝ (fun s ↦ (G s).cofactor 1 1) s₀ ∧
    DifferentiableAt ℝ (fun s ↦ (G s).cofactor 0 1) s₀ ∧
    DifferentiableAt ℝ (fun s ↦ (G s).cofactor 0 2) s₀ ∧
    DifferentiableAt ℝ (fun s ↦ (G s).cofactor 0 3) s₀ ∧
    DifferentiableAt ℝ (fun s ↦ (G s).cofactor 1 2) s₀ ∧
    DifferentiableAt ℝ (fun s ↦ (G s).cofactor 1 3) s₀ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [prismGramMatrix_def, Matrix.det_unitDiagSymm4]; fun_prop
  · simp only [prismGramMatrix_def, Matrix.cofactor_unitDiagSymm4_zero_zero]; fun_prop
  · simp only [prismGramMatrix_def, Matrix.cofactor_unitDiagSymm4_one_one]; fun_prop
  · simp only [prismGramMatrix_def, Matrix.cofactor_unitDiagSymm4_zero_one]; fun_prop
  · simp only [prismGramMatrix_def, Matrix.cofactor_unitDiagSymm4_zero_two]; fun_prop
  · simp only [prismGramMatrix_def, Matrix.cofactor_unitDiagSymm4_zero_three]; fun_prop
  · simp only [prismGramMatrix_def, Matrix.cofactor_unitDiagSymm4_one_two]; fun_prop
  · simp only [prismGramMatrix_def, Matrix.cofactor_unitDiagSymm4_one_three]; fun_prop

/-- Differentiability of the altitude dihedral angle `prismMu` along any differentiable 1-parameter
family passing through an algebraic prism point with `ℓ > 0`, `det G < 0`, `c₀₀ < 0`, `c₁₁ < 0`. -/
theorem differentiableAt_prismMu_of_det_neg {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ → ℝ} {s₀ : ℝ}
    (h1 : DifferentiableAt ℝ θ₁ s₀) (h2 : DifferentiableAt ℝ θ₂ s₀)
    (h3 : DifferentiableAt ℝ θ₃ s₀) (h5 : DifferentiableAt ℝ θ₅ s₀)
    (h6 : DifferentiableAt ℝ θ₆ s₀) (hℓ : DifferentiableAt ℝ ℓ s₀) (hℓ0 : 0 < ℓ s₀)
    (hdet : (prismGramMatrix (θ₁ s₀) (θ₂ s₀) (θ₃ s₀) (θ₅ s₀) (θ₆ s₀) (ℓ s₀)).det < 0)
    (hc00_neg : (prismGramMatrix (θ₁ s₀) (θ₂ s₀) (θ₃ s₀) (θ₅ s₀) (θ₆ s₀) (ℓ s₀)).cofactor 0 0 < 0)
    (hc11_neg : (prismGramMatrix (θ₁ s₀) (θ₂ s₀) (θ₃ s₀) (θ₅ s₀) (θ₆ s₀) (ℓ s₀)).cofactor 1 1 < 0) :
    DifferentiableAt ℝ (fun s ↦ prismMu (θ₁ s) (θ₂ s) (θ₃ s) (θ₅ s) (θ₆ s) (ℓ s)) s₀ := by
  obtain ⟨_, hc00, hc11, hc01, _, _, _, _⟩ :=
    differentiableAt_prismGram_invariants h1 h2 h3 h5 h6 hℓ
  have hprod_pos := mul_pos_of_neg_of_neg hc00_neg hc11_neg
  have hquot := hc01.div ((hc00.mul hc11).sqrt hprod_pos.ne') (Real.sqrt_pos.mpr hprod_pos).ne'
  set G := prismGramMatrix (θ₁ s₀) (θ₂ s₀) (θ₃ s₀) (θ₅ s₀) (θ₆ s₀) (ℓ s₀)
  have hjac : G.cofactor 0 0 * G.cofactor 1 1 - G.cofactor 0 1 ^ 2 =
      -G.det * Real.sinh (ℓ s₀) ^ 2 := by
    have h0 : G.cofactor 0 0 * G.cofactor 1 1 - G.cofactor 0 1 ^ 2 =
        G.det * (1 - Real.cosh (ℓ s₀) ^ 2) := by
      rw [show G = prismGramMatrix (θ₁ s₀) (θ₂ s₀) (θ₃ s₀) (θ₅ s₀) (θ₆ s₀) (ℓ s₀) from rfl,
        prismGramMatrix_def, Matrix.cofactor_unitDiagSymm4_zero_zero,
        Matrix.cofactor_unitDiagSymm4_one_one, Matrix.cofactor_unitDiagSymm4_zero_one,
        Matrix.det_unitDiagSymm4]; ring
    rw [h0]; linear_combination -G.det * Real.cosh_sq_sub_sinh_sq (ℓ s₀)
  have hsq_lt : (G.cofactor 0 1 / Real.sqrt (G.cofactor 0 0 * G.cofactor 1 1)) ^ 2 < 1 := by
    rw [div_pow, Real.sq_sqrt hprod_pos.le, div_lt_one hprod_pos]
    nlinarith [sq_pos_of_pos (Real.sinh_pos_iff.mpr hℓ0)]
  have habs : |G.cofactor 0 1 / Real.sqrt (G.cofactor 0 0 * G.cofactor 1 1)| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]; exact hsq_lt
  simp only [prismMu_def]
  exact ((Real.hasDerivAt_arccos (abs_lt.mp habs).1.ne'
    (abs_lt.mp habs).2.ne).comp s₀ hquot.hasDerivAt).differentiableAt

/-- Differentiability of the altitude dihedral angle `prismMu` along any differentiable 1-parameter
family passing through a compact hyperbolic quadrilateral prism. -/
theorem differentiableAt_prismMu {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ → ℝ} {s₀ : ℝ}
    (h1 : DifferentiableAt ℝ θ₁ s₀) (h2 : DifferentiableAt ℝ θ₂ s₀)
    (h3 : DifferentiableAt ℝ θ₃ s₀) (h5 : DifferentiableAt ℝ θ₅ s₀)
    (h6 : DifferentiableAt ℝ θ₆ s₀) (hℓ : DifferentiableAt ℝ ℓ s₀)
    (h0 : IsCompactHyperbolicPrism (θ₁ s₀) (θ₂ s₀) (θ₃ s₀) (θ₅ s₀) (θ₆ s₀) (ℓ s₀)) :
    DifferentiableAt ℝ (fun s ↦ prismMu (θ₁ s) (θ₂ s) (θ₃ s) (θ₅ s) (θ₆ s) (ℓ s)) s₀ :=
  differentiableAt_prismMu_of_det_neg h1 h2 h3 h5 h6 hℓ h0.2.2.2.2.2.1
    h0.det_neg h0.c00_neg h0.c11_neg

/-- Unconditional Cayley–Klein edge-matrix entry `(1 - ⟨V_p, V_q⟩) / √((1 - ‖V_p‖²)(1 - ‖V_q‖²))`
between two canonical prism vertices `p, q : Fin 8`. -/
private noncomputable def prismKleinEdgeEntry (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) (p q : Fin 8) : ℝ :=
  let V := prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
  (1 - @inner ℝ _ _ (V p) (V q)) / Real.sqrt ((1 - ‖V p‖ ^ 2) * (1 - ‖V q‖ ^ 2))

private lemma prismKleinEdgeEntry_eq_edgeMatrix {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) (k : Fin 6) (i j : Fin 4) :
    prismKleinEdgeEntry θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (prismSimplexIndices k i) (prismSimplexIndices k j) =
      edgeMatrix (prismSimplex h k) i j := by
  rw [edgeMatrix_apply, prismSimplex_def, prismSimplex_def,
    cosh_hyperboloidDist_eq_klein, kleinCoord_prismVertex, kleinCoord_prismVertex,
    prismKleinEdgeEntry]

private lemma differentiableAt_prismKleinVertex_coord {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ → ℝ} {s₀ : ℝ}
    (h1 : DifferentiableAt ℝ θ₁ s₀) (h2 : DifferentiableAt ℝ θ₂ s₀)
    (h3 : DifferentiableAt ℝ θ₃ s₀) (h5 : DifferentiableAt ℝ θ₅ s₀)
    (h6 : DifferentiableAt ℝ θ₆ s₀) (hℓ : DifferentiableAt ℝ ℓ s₀)
    (h0 : IsCompactHyperbolicPrism (θ₁ s₀) (θ₂ s₀) (θ₃ s₀) (θ₅ s₀) (θ₆ s₀) (ℓ s₀))
    (m : Fin 8) (a : Fin 3) :
    DifferentiableAt ℝ (fun s ↦ prismKleinVertex (θ₁ s) (θ₂ s) (θ₃ s) (θ₅ s) (θ₆ s) (ℓ s) m a)
      s₀ := by
  obtain ⟨hdet, hc00, hc11, hc01, hc02, hc03, hc12, hc13⟩ :=
    differentiableAt_prismGram_invariants h1 h2 h3 h5 h6 hℓ
  have hc00_pos := neg_pos.mpr h0.c00_neg
  have hc11_pos := neg_pos.mpr h0.c11_neg
  have hdet_pos := neg_pos.mpr h0.det_neg
  have hprod_pos := mul_pos_of_neg_of_neg h0.c00_neg h0.c11_neg
  have hs0 := hc00.neg.sqrt hc00_pos.ne'
  have hs1 := hc11.neg.sqrt hc11_pos.ne'
  have hsd := hdet.neg.sqrt hdet_pos.ne'
  have hden := (hc00.mul hc11).sqrt hprod_pos.ne'
  have hcl := hℓ.cosh; have hsl := hℓ.sinh
  have hcl_ne : Real.cosh (ℓ s₀) ≠ 0 := (Real.cosh_pos _).ne'
  have hs0_ne := (Real.sqrt_pos.mpr hc00_pos).ne'
  have hs1_ne := (Real.sqrt_pos.mpr hc11_pos).ne'
  have hden_ne := (Real.sqrt_pos.mpr hprod_pos).ne'
  have hdet_ne := hdet_pos.ne'
  have hcoord :
      DifferentiableAt ℝ
        (fun s ↦ (prismVertexCoords (θ₁ s) (θ₂ s) (θ₃ s) (θ₅ s) (θ₆ s) (ℓ s) m).1) s₀ ∧
      DifferentiableAt ℝ
        (fun s ↦ (prismVertexCoords (θ₁ s) (θ₂ s) (θ₃ s) (θ₅ s) (θ₆ s) (ℓ s) m).2.1) s₀ ∧
      DifferentiableAt ℝ
        (fun s ↦ (prismVertexCoords (θ₁ s) (θ₂ s) (θ₃ s) (θ₅ s) (θ₆ s) (ℓ s) m).2.2) s₀ := by
    fin_cases m
    · exact ⟨differentiableAt_const _, differentiableAt_const _, differentiableAt_const _⟩
    · exact ⟨differentiableAt_const _, differentiableAt_const _, differentiableAt_const _⟩
    · exact ⟨((h2.cos.mul hcl).add h6.cos).div hs1 hs1_ne,
        differentiableAt_const _, differentiableAt_const _⟩
    · exact ⟨(h2.cos.add (h6.cos.mul hcl)).div (hcl.mul hs1) (mul_ne_zero hcl_ne hs1_ne),
        differentiableAt_const _, differentiableAt_const _⟩
    · exact ⟨differentiableAt_const _,
        ((h3.cos.mul hcl).add h5.cos).div hs0 hs0_ne, differentiableAt_const _⟩
    · exact ⟨differentiableAt_const _,
        (h3.cos.add (h5.cos.mul hcl)).div (hcl.mul hs0) (mul_ne_zero hcl_ne hs0_ne),
        differentiableAt_const _⟩
    · exact ⟨(hc03.mul hs1).div hdet.neg hdet_ne, (hc13.mul hs0).div hdet.neg hdet_ne,
        differentiableAt_const _⟩
    · exact ⟨(hc02.mul hs1).div (hcl.mul hdet.neg) (mul_ne_zero hcl_ne hdet_ne),
        (hc12.mul hs0).div (hcl.mul hdet.neg) (mul_ne_zero hcl_ne hdet_ne),
        differentiableAt_const _⟩
  simp only [prismKleinVertex_def, prismBasis_def]
  fin_cases a
  · simp only [Fin.zero_eta, vec3_apply_zero]
    exact hcoord.1.add (hcoord.2.1.mul (hc01.div hden hden_ne))
  · simp only [Fin.mk_one, vec3_apply_one]
    exact hcoord.2.1.mul ((hsl.mul hsd).div hden hden_ne)
  · simp only [Fin.reduceFinMk, vec3_apply_two]
    exact hcoord.2.2.mul (hsl.div hcl hcl_ne)

private lemma differentiableAt_prismKleinEdgeEntry {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ → ℝ} {s₀ : ℝ}
    (h1 : DifferentiableAt ℝ θ₁ s₀) (h2 : DifferentiableAt ℝ θ₂ s₀)
    (h3 : DifferentiableAt ℝ θ₃ s₀) (h5 : DifferentiableAt ℝ θ₅ s₀)
    (h6 : DifferentiableAt ℝ θ₆ s₀) (hℓ : DifferentiableAt ℝ ℓ s₀)
    (h0 : IsCompactHyperbolicPrism (θ₁ s₀) (θ₂ s₀) (θ₃ s₀) (θ₅ s₀) (θ₆ s₀) (ℓ s₀))
    (p q : Fin 8) :
    DifferentiableAt ℝ
      (fun s ↦ prismKleinEdgeEntry (θ₁ s) (θ₂ s) (θ₃ s) (θ₅ s) (θ₆ s) (ℓ s) p q) s₀ := by
  have hv := differentiableAt_prismKleinVertex_coord h1 h2 h3 h5 h6 hℓ h0
  have hinner : ∀ a b : Fin 8, DifferentiableAt ℝ (fun s ↦ @inner ℝ _ _
      (prismKleinVertex (θ₁ s) (θ₂ s) (θ₃ s) (θ₅ s) (θ₆ s) (ℓ s) a)
      (prismKleinVertex (θ₁ s) (θ₂ s) (θ₃ s) (θ₅ s) (θ₆ s) (ℓ s) b)) s₀ := fun a b ↦ by
    have heq : (fun s ↦ @inner ℝ _ _
        (prismKleinVertex (θ₁ s) (θ₂ s) (θ₃ s) (θ₅ s) (θ₆ s) (ℓ s) a)
        (prismKleinVertex (θ₁ s) (θ₂ s) (θ₃ s) (θ₅ s) (θ₆ s) (ℓ s) b)) =
        fun s ↦ ∑ i : Fin 3,
          prismKleinVertex (θ₁ s) (θ₂ s) (θ₃ s) (θ₅ s) (θ₆ s) (ℓ s) a i *
          prismKleinVertex (θ₁ s) (θ₂ s) (θ₃ s) (θ₅ s) (θ₆ s) (ℓ s) b i := funext fun s ↦ by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mul_comm]
    rw [heq]; exact DifferentiableAt.fun_sum fun i _ ↦ (hv a i).mul (hv b i)
  have hnorm : ∀ a : Fin 8, DifferentiableAt ℝ (fun s ↦ 1 -
      ‖prismKleinVertex (θ₁ s) (θ₂ s) (θ₃ s) (θ₅ s) (θ₆ s) (ℓ s) a‖ ^ 2) s₀ := fun a ↦ by
    have heq : (fun s ↦ 1 - ‖prismKleinVertex (θ₁ s) (θ₂ s) (θ₃ s) (θ₅ s) (θ₆ s) (ℓ s) a‖ ^ 2) =
        fun s ↦ 1 - @inner ℝ _ _
          (prismKleinVertex (θ₁ s) (θ₂ s) (θ₃ s) (θ₅ s) (θ₆ s) (ℓ s) a)
          (prismKleinVertex (θ₁ s) (θ₂ s) (θ₃ s) (θ₅ s) (θ₆ s) (ℓ s) a) :=
      funext fun s ↦ by rw [real_inner_self_eq_norm_sq]
    rw [heq]; exact (differentiableAt_const 1).sub (hinner a a)
  have hpos_prod := mul_pos (one_sub_norm_sq_prismKleinVertex h0 p)
    (one_sub_norm_sq_prismKleinVertex h0 q)
  simp only [prismKleinEdgeEntry]
  exact ((differentiableAt_const 1).sub (hinner p q)).div
    (((hnorm p).mul (hnorm q)).sqrt hpos_prod.ne') (Real.sqrt_pos.mpr hpos_prod).ne'

/-- **Generalized Schläfli Differential Formula for Compact Hyperbolic Quadrilateral Prisms**
(`HasDerivAt` form with explicit derivatives): along any differentiable 1-parameter family passing
through an admissible compact hyperbolic quadrilateral prism at `s₀`,
`d/ds prismVolume = -(1 / 2) * (ℓ₁ θ₁' + ℓ₂ θ₂' + ℓ₃ θ₃' + ℓ₅ θ₅' + ℓ₆ θ₆' + ℓ μ')`. -/
theorem hasDerivAt_prismVolume {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ → ℝ}
    {dθ₁ dθ₂ dθ₃ dθ₅ dθ₆ dℓ dμ : ℝ} {s₀ : ℝ}
    (h1 : HasDerivAt θ₁ dθ₁ s₀) (h2 : HasDerivAt θ₂ dθ₂ s₀) (h3 : HasDerivAt θ₃ dθ₃ s₀)
    (h5 : HasDerivAt θ₅ dθ₅ s₀) (h6 : HasDerivAt θ₆ dθ₆ s₀) (hℓ : HasDerivAt ℓ dℓ s₀)
    (hμ : HasDerivAt (fun s ↦ prismMu (θ₁ s) (θ₂ s) (θ₃ s) (θ₅ s) (θ₆ s) (ℓ s)) dμ s₀)
    (h0 : IsCompactHyperbolicPrism (θ₁ s₀) (θ₂ s₀) (θ₃ s₀) (θ₅ s₀) (θ₆ s₀) (ℓ s₀)) :
    HasDerivAt (fun s ↦ prismVolume (θ₁ s) (θ₂ s) (θ₃ s) (θ₅ s) (θ₆ s) (ℓ s))
      (-(1 / 2 : ℝ) * (
        prismEdge1 (θ₁ s₀) (θ₂ s₀) (θ₃ s₀) (θ₅ s₀) (θ₆ s₀) (ℓ s₀) * dθ₁ +
        prismEdge2 (θ₁ s₀) (θ₂ s₀) (θ₃ s₀) (θ₅ s₀) (θ₆ s₀) (ℓ s₀) * dθ₂ +
        prismEdge3 (θ₁ s₀) (θ₂ s₀) (θ₃ s₀) (θ₅ s₀) (θ₆ s₀) (ℓ s₀) * dθ₃ +
        prismEdge5 (θ₁ s₀) (θ₂ s₀) (θ₃ s₀) (θ₅ s₀) (θ₆ s₀) (ℓ s₀) * dθ₅ +
        prismEdge6 (θ₁ s₀) (θ₂ s₀) (θ₃ s₀) (θ₅ s₀) (θ₆ s₀) (ℓ s₀) * dθ₆ +
        ℓ s₀ * dμ)) s₀ := by
  let E : Fin 6 → ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun k s i j ↦
    prismKleinEdgeEntry (θ₁ s) (θ₂ s) (θ₃ s) (θ₅ s) (θ₆ s) (ℓ s)
      (prismSimplexIndices k i) (prismSimplexIndices k j)
  have hE_symm : ∀ (k : Fin 6) (s : ℝ), (E k s).IsSymm := fun k s ↦ by
    ext i j; rw [Matrix.transpose_apply]; dsimp only [E, prismKleinEdgeEntry]
    rw [real_inner_comm, mul_comm (1 - ‖_‖ ^ 2)]
  have hE_eq : ∀ {s : ℝ} (hs : IsCompactHyperbolicPrism (θ₁ s) (θ₂ s) (θ₃ s) (θ₅ s) (θ₆ s) (ℓ s))
      (k : Fin 6), E k s = edgeMatrix (prismSimplex hs k) := fun hs k ↦ by
    ext i j; exact prismKleinEdgeEntry_eq_edgeMatrix hs k i j
  have hE_diff : ∀ (k : Fin 6) (i j : Fin 4), DifferentiableAt ℝ (fun s ↦ E k s i j) s₀ :=
    fun k i j ↦ differentiableAt_prismKleinEdgeEntry h1.differentiableAt h2.differentiableAt
      h3.differentiableAt h5.differentiableAt h6.differentiableAt hℓ.differentiableAt h0 _ _
  have hdE_symm : ∀ k : Fin 6, (Matrix.of fun i j ↦ deriv (fun s ↦ E k s i j) s₀).IsSymm :=
    fun k ↦ by
      ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
      congr 1; funext s; exact (hE_symm k s).apply i j
  have hSch : ∀ k : Fin 6, HasDerivAt (fun s ↦ projSimplexVolume (E k s))
      (-(1 / 2 : ℝ) * (
        Real.arcosh (E k s₀ 2 3) * deriv (fun s ↦ matrixFaceAngle (E k s) 0 1) s₀ +
        Real.arcosh (E k s₀ 1 3) * deriv (fun s ↦ matrixFaceAngle (E k s) 0 2) s₀ +
        Real.arcosh (E k s₀ 1 2) * deriv (fun s ↦ matrixFaceAngle (E k s) 0 3) s₀ +
        Real.arcosh (E k s₀ 0 3) * deriv (fun s ↦ matrixFaceAngle (E k s) 1 2) s₀ +
        Real.arcosh (E k s₀ 0 2) * deriv (fun s ↦ matrixFaceAngle (E k s) 1 3) s₀ +
        Real.arcosh (E k s₀ 0 1) * deriv (fun s ↦ matrixFaceAngle (E k s) 2 3) s₀)) s₀ := by
    intro k
    have hnd := isNondegenerateSimplex_prismSimplex h0 k
    refine hasDerivAt_projSimplexVolume_deriv (E := E k)
      (dE := Matrix.of fun i j ↦ deriv (fun s ↦ E k s i j) s₀)
      (hE_symm k s₀) (hdE_symm k)
      (fun i ↦ by rw [hE_eq h0 k, edgeMatrix_diag])
      (fun i j ↦ (hE_diff k i j).hasDerivAt)
      (by rw [hE_eq h0 k]; exact det_edgeMatrix_neg_iff.mp hnd)
      (fun i ↦ by rw [hE_eq h0 k]; exact cofactor_edgeMatrix_diag_pos_three hnd i)
      (fun i j hij ↦ by rw [hE_eq h0 k]; exact one_lt_edgeMatrix_of_ne hnd hij)
  have hφ_diff : ∀ (k : Fin 6) (i j : Fin 4), i < j →
      DifferentiableAt ℝ (fun s ↦ matrixFaceAngle (E k s) i j) s₀ := by
    intro k i j hij
    have hnd := isNondegenerateSimplex_prismSimplex h0 k
    obtain ⟨a, b, hab, hai, haj, hbi, hbj⟩ :=
      show ∃ a b : Fin 4, a ≠ b ∧ a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j by
        fin_cases i <;> fin_cases j <;>
          first | exact absurd hij (by decide) | exact ⟨2, 3, by decide⟩ | exact ⟨1, 3, by decide⟩
                | exact ⟨1, 2, by decide⟩ | exact ⟨0, 3, by decide⟩ | exact ⟨0, 2, by decide⟩
                | exact ⟨0, 1, by decide⟩
    exact (hasDerivAt_matrixFaceAngle (E := E k)
      (dE := Matrix.of fun r c ↦ deriv (fun s ↦ E k s r c) s₀)
      (hE_symm k s₀) (hdE_symm k)
      (fun r ↦ by rw [hE_eq h0 k, edgeMatrix_diag])
      (fun r c ↦ (hE_diff k r c).hasDerivAt)
      (by rw [hE_eq h0 k]; exact det_edgeMatrix_neg_iff.mp hnd)
      (fun r ↦ by rw [hE_eq h0 k]; exact cofactor_edgeMatrix_diag_pos_three hnd r)
      hij.ne hab hai haj hbi hbj
      (by rw [hE_eq h0 k]; exact one_lt_edgeMatrix_of_ne hnd hab)).differentiableAt
  have hev := eventually_isCompactHyperbolicPrism h0 h1.continuousAt h2.continuousAt h3.continuousAt
    h5.continuousAt h6.continuousAt hℓ.continuousAt
  have hvol_ev : (fun s ↦ prismVolume (θ₁ s) (θ₂ s) (θ₃ s) (θ₅ s) (θ₆ s) (ℓ s)) =ᶠ[𝓝 s₀]
      fun s ↦ ∑ k : Fin 6, projSimplexVolume (E k s) := by
    filter_upwards [hev] with s hs
    rw [prismVolume_eq_sum_projSimplexVolume hs]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hE_eq hs k]
  let φ : Fin 6 → Fin 4 → Fin 4 → ℝ → ℝ := fun k i j s ↦ matrixFaceAngle (E k s) i j
  let dφ : Fin 6 → Fin 4 → Fin 4 → ℝ := fun k i j ↦ deriv (φ k i j) s₀
  have hφ_ev : ∀ (k : Fin 6) (i j : Fin 4) {s : ℝ}
      (hs : IsCompactHyperbolicPrism (θ₁ s) (θ₂ s) (θ₃ s) (θ₅ s) (θ₆ s) (ℓ s)),
      φ k i j s = dihedralAngle (prismSimplex hs k) i j := fun k i j _ hs ↦ by
    dsimp only [φ]; rw [hE_eq hs k]
    exact matrixFaceAngle_edgeMatrix_eq_dihedralAngle (isNondegenerateSimplex_prismSimplex hs k) i j
  have hderiv_const_1 : ∀ {k : Fin 6} {i j : Fin 4} {c : ℝ},
      (∀ {s} (hs : IsCompactHyperbolicPrism (θ₁ s) (θ₂ s) (θ₃ s) (θ₅ s) (θ₆ s) (ℓ s)),
        dihedralAngle (prismSimplex hs k) i j = c) → dφ k i j = 0 := fun {k i j c} hrel ↦ by
    have he : φ k i j =ᶠ[𝓝 s₀] fun _ ↦ c := by
      filter_upwards [hev] with s hs; rw [hφ_ev k i j hs]; exact hrel hs
    exact he.deriv_eq.trans (deriv_const s₀ c)
  have hderiv_const_2 : ∀ {k₁ k₂ : Fin 6} {i₁ j₁ i₂ j₂ : Fin 4} {c : ℝ}, i₁ < j₁ → i₂ < j₂ →
      (∀ {s} (hs : IsCompactHyperbolicPrism (θ₁ s) (θ₂ s) (θ₃ s) (θ₅ s) (θ₆ s) (ℓ s)),
        dihedralAngle (prismSimplex hs k₁) i₁ j₁ + dihedralAngle (prismSimplex hs k₂) i₂ j₂ = c) →
      dφ k₁ i₁ j₁ + dφ k₂ i₂ j₂ = 0 := fun {k₁ k₂ i₁ j₁ i₂ j₂ c} h1lt h2lt hrel ↦ by
    have he : (fun s ↦ φ k₁ i₁ j₁ s + φ k₂ i₂ j₂ s) =ᶠ[𝓝 s₀] fun _ ↦ c := by
      filter_upwards [hev] with s hs
      rw [hφ_ev k₁ i₁ j₁ hs, hφ_ev k₂ i₂ j₂ hs]; exact hrel hs
    exact ((hφ_diff k₁ i₁ j₁ h1lt).hasDerivAt.add (hφ_diff k₂ i₂ j₂ h2lt).hasDerivAt).unique
      ((hasDerivAt_const s₀ c).congr_of_eventuallyEq he)
  have hderiv_eq_1 : ∀ {k : Fin 6} {i j : Fin 4} {f : ℝ → ℝ} {df : ℝ}, HasDerivAt f df s₀ →
      (∀ {s} (hs : IsCompactHyperbolicPrism (θ₁ s) (θ₂ s) (θ₃ s) (θ₅ s) (θ₆ s) (ℓ s)),
        dihedralAngle (prismSimplex hs k) i j = f s) → dφ k i j = df := fun {k i j f _} hf hrel ↦ by
    have he : φ k i j =ᶠ[𝓝 s₀] f := by
      filter_upwards [hev] with s hs; rw [hφ_ev k i j hs]; exact hrel hs
    exact (hf.congr_of_eventuallyEq he).deriv
  have hderiv_eq_2 : ∀ {k₁ k₂ : Fin 6} {i₁ j₁ i₂ j₂ : Fin 4} {f : ℝ → ℝ} {df : ℝ},
      i₁ < j₁ → i₂ < j₂ → HasDerivAt f df s₀ →
      (∀ {s} (hs : IsCompactHyperbolicPrism (θ₁ s) (θ₂ s) (θ₃ s) (θ₅ s) (θ₆ s) (ℓ s)),
        dihedralAngle (prismSimplex hs k₁) i₁ j₁ + dihedralAngle (prismSimplex hs k₂) i₂ j₂ = f s) →
      dφ k₁ i₁ j₁ + dφ k₂ i₂ j₂ = df := fun {k₁ k₂ i₁ j₁ i₂ j₂ f _} h1lt h2lt hf hrel ↦ by
    have he : (fun s ↦ φ k₁ i₁ j₁ s + φ k₂ i₂ j₂ s) =ᶠ[𝓝 s₀] f := by
      filter_upwards [hev] with s hs
      rw [hφ_ev k₁ i₁ j₁ hs, hφ_ev k₂ i₂ j₂ hs]; exact hrel hs
    exact ((hφ_diff k₁ i₁ j₁ h1lt).hasDerivAt.add (hφ_diff k₂ i₂ j₂ h2lt).hasDerivAt).unique
      (hf.congr_of_eventuallyEq he)
  have hθ1_d := hderiv_eq_2 (by decide) (by decide) h1 fun hs ↦
    (prismSimplex_dihedralAngle_identities hs).1.1
  have hθ2_d := hderiv_eq_1 h2 fun hs ↦ (prismSimplex_dihedralAngle_identities hs).1.2.1
  have hθ3_d := hderiv_eq_1 h3 fun hs ↦ (prismSimplex_dihedralAngle_identities hs).1.2.2.1
  have hθ5_d := hderiv_eq_2 (by decide) (by decide) h5 fun hs ↦
    (prismSimplex_dihedralAngle_identities hs).1.2.2.2.1
  have hθ6_d := hderiv_eq_2 (by decide) (by decide) h6 fun hs ↦
    (prismSimplex_dihedralAngle_identities hs).1.2.2.2.2.1
  have hμ_d := hderiv_eq_2 (by decide) (by decide) hμ fun hs ↦
    (prismSimplex_dihedralAngle_identities hs).1.2.2.2.2.2
  have hr1_d := hderiv_const_2 (by decide) (by decide) fun hs ↦
    (prismSimplex_dihedralAngle_identities hs).2.1.1
  have hr2_d := hderiv_const_2 (by decide) (by decide) fun hs ↦
    (prismSimplex_dihedralAngle_identities hs).2.1.2.1
  have hr3_d := hderiv_const_1 fun hs ↦ (prismSimplex_dihedralAngle_identities hs).2.1.2.2.1
  have hr4_d := hderiv_const_1 fun hs ↦ (prismSimplex_dihedralAngle_identities hs).2.1.2.2.2.1
  have hr5_d := hderiv_const_1 fun hs ↦ (prismSimplex_dihedralAngle_identities hs).2.1.2.2.2.2.1
  have hr6_d := hderiv_const_1 fun hs ↦ (prismSimplex_dihedralAngle_identities hs).2.1.2.2.2.2.2
  have hf1_d := hderiv_const_2 (by decide) (by decide) fun hs ↦
    (prismSimplex_dihedralAngle_identities hs).2.2.1.1
  have hf2_d := hderiv_const_2 (by decide) (by decide) fun hs ↦
    (prismSimplex_dihedralAngle_identities hs).2.2.1.2.1
  have hf3_d := hderiv_const_2 (by decide) (by decide) fun hs ↦
    (prismSimplex_dihedralAngle_identities hs).2.2.1.2.2.1
  have hf4_d := hderiv_const_2 (by decide) (by decide) fun hs ↦
    (prismSimplex_dihedralAngle_identities hs).2.2.1.2.2.2.1
  have hf5_d := hderiv_const_2 (by decide) (by decide) fun hs ↦
    (prismSimplex_dihedralAngle_identities hs).2.2.1.2.2.2.2.1
  have hf6_d := hderiv_const_2 (by decide) (by decide) fun hs ↦
    (prismSimplex_dihedralAngle_identities hs).2.2.1.2.2.2.2.2
  have hdiag_d : dφ 0 1 2 + dφ 1 1 2 + dφ 2 1 2 + dφ 3 1 2 + dφ 4 1 2 + dφ 5 1 2 = 0 := by
    have he :
        (fun s ↦ φ 0 1 2 s + φ 1 1 2 s + φ 2 1 2 s + φ 3 1 2 s + φ 4 1 2 s + φ 5 1 2 s) =ᶠ[𝓝 s₀]
        fun _ ↦ 2 * Real.pi := by
      filter_upwards [hev] with s hs
      rw [hφ_ev 0 1 2 hs, hφ_ev 1 1 2 hs, hφ_ev 2 1 2 hs, hφ_ev 3 1 2 hs, hφ_ev 4 1 2 hs,
        hφ_ev 5 1 2 hs]
      exact (prismSimplex_dihedralAngle_identities hs).2.2.2
    have hd := (((((hφ_diff 0 1 2 (by decide)).hasDerivAt.add
      (hφ_diff 1 1 2 (by decide)).hasDerivAt).add
      (hφ_diff 2 1 2 (by decide)).hasDerivAt).add
      (hφ_diff 3 1 2 (by decide)).hasDerivAt).add
      (hφ_diff 4 1 2 (by decide)).hasDerivAt).add
      (hφ_diff 5 1 2 (by decide)).hasDerivAt
    exact hd.unique ((hasDerivAt_const s₀ (2 * Real.pi)).congr_of_eventuallyEq he)
  have hlen : ∀ (k : Fin 6) (a b : Fin 4), Real.arcosh (E k s₀ a b) =
      hyperboloidDist (prismVertex h0 (prismSimplexIndices k a))
        (prismVertex h0 (prismSimplexIndices k b)) := fun k a b ↦ by
    rw [hE_eq h0 k, edgeMatrix_apply, prismSimplex_def, prismSimplex_def,
      Real.arcosh_cosh (hyperboloidDist_nonneg _ _)]
  have hel := prismVertex_essential_edgeLengths h0
  refine ((HasDerivAt.fun_sum fun k _ ↦ hSch k).congr_of_eventuallyEq hvol_ev).congr_deriv ?_
  rw [Fin.sum_univ_six]
  simp only [hlen, prismSimplexIndices_zero, prismSimplexIndices_one, prismSimplexIndices_two,
    prismSimplexIndices_three, prismSimplexIndices_four, prismSimplexIndices_five,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, hel.1, hel.2.1, hel.2.2.1, hel.2.2.2.1, hel.2.2.2.2.1,
    hel.2.2.2.2.2]
  change -(1 / 2 : ℝ) * (_ * dφ 0 0 1 + _ * dφ 0 0 2 + _ * dφ 0 0 3 + _ * dφ 0 1 2 +
      _ * dφ 0 1 3 + _ * dφ 0 2 3) +
    -(1 / 2 : ℝ) * (_ * dφ 1 0 1 + _ * dφ 1 0 2 + _ * dφ 1 0 3 + _ * dφ 1 1 2 +
      _ * dφ 1 1 3 + _ * dφ 1 2 3) +
    -(1 / 2 : ℝ) * (_ * dφ 2 0 1 + _ * dφ 2 0 2 + _ * dφ 2 0 3 + _ * dφ 2 1 2 +
      _ * dφ 2 1 3 + _ * dφ 2 2 3) +
    -(1 / 2 : ℝ) * (_ * dφ 3 0 1 + _ * dφ 3 0 2 + _ * dφ 3 0 3 + _ * dφ 3 1 2 +
      _ * dφ 3 1 3 + _ * dφ 3 2 3) +
    -(1 / 2 : ℝ) * (_ * dφ 4 0 1 + _ * dφ 4 0 2 + _ * dφ 4 0 3 + _ * dφ 4 1 2 +
      _ * dφ 4 1 3 + _ * dφ 4 2 3) +
    -(1 / 2 : ℝ) * (_ * dφ 5 0 1 + _ * dφ 5 0 2 + _ * dφ 5 0 3 + _ * dφ 5 1 2 +
      _ * dφ 5 1 3 + _ * dφ 5 2 3) = _
  linear_combination
    -(1 / 2 : ℝ) * prismEdge1 (θ₁ s₀) (θ₂ s₀) (θ₃ s₀) (θ₅ s₀) (θ₆ s₀) (ℓ s₀) * hθ1_d -
    (1 / 2 : ℝ) * prismEdge2 (θ₁ s₀) (θ₂ s₀) (θ₃ s₀) (θ₅ s₀) (θ₆ s₀) (ℓ s₀) * hθ2_d -
    (1 / 2 : ℝ) * prismEdge3 (θ₁ s₀) (θ₂ s₀) (θ₃ s₀) (θ₅ s₀) (θ₆ s₀) (ℓ s₀) * hθ3_d -
    (1 / 2 : ℝ) * prismEdge5 (θ₁ s₀) (θ₂ s₀) (θ₃ s₀) (θ₅ s₀) (θ₆ s₀) (ℓ s₀) * hθ5_d -
    (1 / 2 : ℝ) * prismEdge6 (θ₁ s₀) (θ₂ s₀) (θ₃ s₀) (θ₅ s₀) (θ₆ s₀) (ℓ s₀) * hθ6_d -
    (1 / 2 : ℝ) * ℓ s₀ * hμ_d -
    (1 / 2 : ℝ) * hyperboloidDist (prismVertex h0 0) (prismVertex h0 2) * hr1_d -
    (1 / 2 : ℝ) * hyperboloidDist (prismVertex h0 0) (prismVertex h0 4) * hr2_d -
    (1 / 2 : ℝ) * hyperboloidDist (prismVertex h0 2) (prismVertex h0 3) * hr3_d -
    (1 / 2 : ℝ) * hyperboloidDist (prismVertex h0 4) (prismVertex h0 5) * hr4_d -
    (1 / 2 : ℝ) * hyperboloidDist (prismVertex h0 1) (prismVertex h0 3) * hr5_d -
    (1 / 2 : ℝ) * hyperboloidDist (prismVertex h0 1) (prismVertex h0 5) * hr6_d -
    (1 / 2 : ℝ) * hyperboloidDist (prismVertex h0 0) (prismVertex h0 6) * hf1_d -
    (1 / 2 : ℝ) * hyperboloidDist (prismVertex h0 2) (prismVertex h0 7) * hf2_d -
    (1 / 2 : ℝ) * hyperboloidDist (prismVertex h0 4) (prismVertex h0 7) * hf3_d -
    (1 / 2 : ℝ) * hyperboloidDist (prismVertex h0 1) (prismVertex h0 7) * hf4_d -
    (1 / 2 : ℝ) * hyperboloidDist (prismVertex h0 0) (prismVertex h0 3) * hf5_d -
    (1 / 2 : ℝ) * hyperboloidDist (prismVertex h0 0) (prismVertex h0 5) * hf6_d -
    (1 / 2 : ℝ) * hyperboloidDist (prismVertex h0 0) (prismVertex h0 7) * hdiag_d

/-- **Generalized Schläfli Differential Formula** (`HasDerivAt` form using `deriv` of `prismMu`,
requiring no separate `dμ` argument). -/
theorem hasDerivAt_prismVolume_deriv {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ → ℝ}
    {dθ₁ dθ₂ dθ₃ dθ₅ dθ₆ dℓ : ℝ} {s₀ : ℝ}
    (h1 : HasDerivAt θ₁ dθ₁ s₀) (h2 : HasDerivAt θ₂ dθ₂ s₀) (h3 : HasDerivAt θ₃ dθ₃ s₀)
    (h5 : HasDerivAt θ₅ dθ₅ s₀) (h6 : HasDerivAt θ₆ dθ₆ s₀) (hℓ : HasDerivAt ℓ dℓ s₀)
    (h0 : IsCompactHyperbolicPrism (θ₁ s₀) (θ₂ s₀) (θ₃ s₀) (θ₅ s₀) (θ₆ s₀) (ℓ s₀)) :
    HasDerivAt (fun s ↦ prismVolume (θ₁ s) (θ₂ s) (θ₃ s) (θ₅ s) (θ₆ s) (ℓ s))
      (-(1 / 2 : ℝ) * (
        prismEdge1 (θ₁ s₀) (θ₂ s₀) (θ₃ s₀) (θ₅ s₀) (θ₆ s₀) (ℓ s₀) * dθ₁ +
        prismEdge2 (θ₁ s₀) (θ₂ s₀) (θ₃ s₀) (θ₅ s₀) (θ₆ s₀) (ℓ s₀) * dθ₂ +
        prismEdge3 (θ₁ s₀) (θ₂ s₀) (θ₃ s₀) (θ₅ s₀) (θ₆ s₀) (ℓ s₀) * dθ₃ +
        prismEdge5 (θ₁ s₀) (θ₂ s₀) (θ₃ s₀) (θ₅ s₀) (θ₆ s₀) (ℓ s₀) * dθ₅ +
        prismEdge6 (θ₁ s₀) (θ₂ s₀) (θ₃ s₀) (θ₅ s₀) (θ₆ s₀) (ℓ s₀) * dθ₆ +
        ℓ s₀ * deriv (fun s ↦ prismMu (θ₁ s) (θ₂ s) (θ₃ s) (θ₅ s) (θ₆ s) (ℓ s)) s₀)) s₀ :=
  hasDerivAt_prismVolume h1 h2 h3 h5 h6 hℓ
    (differentiableAt_prismMu h1.differentiableAt h2.differentiableAt h3.differentiableAt
      h5.differentiableAt h6.differentiableAt hℓ.differentiableAt h0).hasDerivAt h0

/-- Equality form (`deriv`) of the generalized Schläfli differential volume formula for compact
hyperbolic quadrilateral prisms. -/
theorem deriv_prismVolume {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ → ℝ} {s₀ : ℝ}
    (h1 : DifferentiableAt ℝ θ₁ s₀) (h2 : DifferentiableAt ℝ θ₂ s₀)
    (h3 : DifferentiableAt ℝ θ₃ s₀) (h5 : DifferentiableAt ℝ θ₅ s₀)
    (h6 : DifferentiableAt ℝ θ₆ s₀) (hℓ : DifferentiableAt ℝ ℓ s₀)
    (h0 : IsCompactHyperbolicPrism (θ₁ s₀) (θ₂ s₀) (θ₃ s₀) (θ₅ s₀) (θ₆ s₀) (ℓ s₀)) :
    deriv (fun s ↦ prismVolume (θ₁ s) (θ₂ s) (θ₃ s) (θ₅ s) (θ₆ s) (ℓ s)) s₀ =
      -(1 / 2 : ℝ) * (
        prismEdge1 (θ₁ s₀) (θ₂ s₀) (θ₃ s₀) (θ₅ s₀) (θ₆ s₀) (ℓ s₀) * deriv θ₁ s₀ +
        prismEdge2 (θ₁ s₀) (θ₂ s₀) (θ₃ s₀) (θ₅ s₀) (θ₆ s₀) (ℓ s₀) * deriv θ₂ s₀ +
        prismEdge3 (θ₁ s₀) (θ₂ s₀) (θ₃ s₀) (θ₅ s₀) (θ₆ s₀) (ℓ s₀) * deriv θ₃ s₀ +
        prismEdge5 (θ₁ s₀) (θ₂ s₀) (θ₃ s₀) (θ₅ s₀) (θ₆ s₀) (ℓ s₀) * deriv θ₅ s₀ +
        prismEdge6 (θ₁ s₀) (θ₂ s₀) (θ₃ s₀) (θ₅ s₀) (θ₆ s₀) (ℓ s₀) * deriv θ₆ s₀ +
        ℓ s₀ * deriv (fun s ↦ prismMu (θ₁ s) (θ₂ s) (θ₃ s) (θ₅ s) (θ₆ s) (ℓ s)) s₀) :=
  (hasDerivAt_prismVolume_deriv h1.hasDerivAt h2.hasDerivAt h3.hasDerivAt h5.hasDerivAt
    h6.hasDerivAt hℓ.hasDerivAt h0).deriv

end PrismCalculus

end TauCeti.Hyperboloid
