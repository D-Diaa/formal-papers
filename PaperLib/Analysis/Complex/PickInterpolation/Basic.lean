module

public import PaperLib.Geometry.Complex.CaratheodoryMetric
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Analysis.SeveralComplexVariablesDbar.RangeNormalFamily
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Carathéodory Hyperbolicity, Pick Bodies, and Kernel Pick Bodies

Foundational infrastructure for Pick interpolation on Carathéodory hyperbolic domains in complex
normed spaces and finite-dimensional reproducing kernel spaces:
1. Carathéodory hyperbolicity `PaperLib.Complex.IsCaratheodoryHyperbolic` (`caratheodoryDistOn`
   separates distinct points on a nonempty connected open set), separation-of-points
   characterization, strict `< 1` Carathéodory bound on connected open sets, bounded domains and
   unit balls, non-hyperbolicity of `Set.univ` for nontrivial spaces, and biholomorphic invariance.
2. The generalized Carathéodory extremal function `PaperLib.Complex.genCaratheodoryOn` vanishing on
   a prescribed set `zs`, specialization to `Complex.caratheodoryDistOn`, and empty-set evaluation.
3. The maximum-modulus dichotomy `PaperLib.Complex.mapsTo_ball_or_eqOn_const_of_mapsTo_closedBall`
   for holomorphic maps into the closed unit disc.
4. The Pick interpolation body `PaperLib.Complex.pickBody`, its convexity, balancedness, projection
   under sub-tuples, closedness via multivariable Montel diagonal extraction, and compactness.
5. The kernel Pick body `PaperLib.Complex.kernelPickBody` for Hermitian/positive definite matrices
   `K`, diagonal congruence invariance, submatrix restriction, diagonal and `2 × 2` pair
   characterizations, the Hilbert-space carrier `PaperLib.Complex.KernelSpace` and multiplier
   operator `PaperLib.Complex.kernelOperator` equipped with the `K`-inner product, and convex-body
   / interior / frontier characterizations.

## Main definitions

* `PaperLib.Complex.IsCaratheodoryHyperbolic`: Carathéodory hyperbolicity of a domain `Ω ⊆ E`.
* `PaperLib.Complex.genCaratheodoryOn`: generalized Carathéodory extremal function vanishing on
  `zs`.
* `PaperLib.Complex.pickBody`: the Pick interpolation body `𝒟_Ω(z)`.
* `PaperLib.Complex.kernelPickBody`: the kernel Pick body `𝒟_K` associated with a matrix `K`.
* `PaperLib.Complex.KernelSpace`: finite-dimensional Hilbert space structure on `ι → ℂ` induced by
  a positive definite kernel matrix `K`.
* `PaperLib.Complex.kernelOperator`: diagonal-adjoint multiplier operator on
  `PaperLib.Complex.KernelSpace`.

## Main results

* `PaperLib.Complex.isCaratheodoryHyperbolic_iff_separatesPoints`,
  `PaperLib.Complex.caratheodoryDistOn_lt_one_of_isOpen_isPreconnected`,
  `PaperLib.Complex.isCaratheodoryHyperbolic_ball`,
  `PaperLib.Complex.isCaratheodoryHyperbolic_of_isBounded`,
  `PaperLib.Complex.not_isCaratheodoryHyperbolic_univ`,
  `PaperLib.Complex.IsCaratheodoryHyperbolic.of_isBiholomorphicOn`.
* `PaperLib.Complex.genCaratheodoryOn_singleton_eq_caratheodoryDistOn`,
  `PaperLib.Complex.genCaratheodoryOn_empty`.
* `PaperLib.Complex.mapsTo_ball_or_eqOn_const_of_mapsTo_closedBall`.
* `PaperLib.Complex.convex_pickBody`, `PaperLib.Complex.balanced_pickBody`,
  `PaperLib.Complex.image_comp_pickBody_eq`, `PaperLib.Complex.isClosed_pickBody`,
  `PaperLib.Complex.isCompact_pickBody`.
* `PaperLib.Complex.kernelPickBody_diag_congr`, `PaperLib.Complex.kernelPickBody_diagonal`,
  `PaperLib.Complex.kernelPickBody_pair_iff`,
  `PaperLib.Complex.mem_kernelPickBody_iff_opNorm_le_one`,
  `PaperLib.Complex.mem_interior_kernelPickBody_iff_opNorm_lt_one`,
  `PaperLib.Complex.mem_frontier_kernelPickBody_iff_opNorm_eq_one`,
  `PaperLib.Complex.convex_kernelPickBody`, `PaperLib.Complex.isClosed_kernelPickBody`,
  `PaperLib.Complex.isBounded_kernelPickBody`, `PaperLib.Complex.isCompact_kernelPickBody`,
  `PaperLib.Complex.zero_mem_interior_kernelPickBody`,
  `PaperLib.Complex.mem_frontier_kernelPickBody_iff_not_lt_one`.

## References

* M. Jarnicki and P. Pflug, *Invariant Distances and Metrics in Complex Analysis*, 2nd ed.,
  De Gruyter, 2013, DOI: 10.1515/9783110253863.
* S. Kobayashi, *Hyperbolic Complex Spaces*, Springer, 1998, DOI: 10.1007/978-3-662-03582-5.
* J. Agler and J. E. McCarthy, *Pick Interpolation and Hilbert Function Spaces*, Graduate Studies
  in Mathematics 44, AMS, 2002, DOI: 10.1090/gsm/044.
* C. Carathéodory, *Über das Schwarzsche Lemma bei analytischen Funktionen von zwei komplexen
  Veränderlichen*, Math. Ann. 97 (1927), 76–98, DOI: 10.1007/bf01447861.
* N. Aronszajn, *Theory of reproducing kernels*, Trans. Amer. Math. Soc. 68 (1950), 337–404,
  DOI: 10.1090/s0002-9947-1950-0051437-7.
* L. Lempert, *La métrique de Kobayashi et la représentation des domaines sur la boule*,
  Bull. Soc. Math. France 109 (1981), 427–474, DOI: 10.24033/bsmf.1948.
-/

public section

open Complex Filter Function Matrix Metric Set Topology
open scoped ComplexConjugate ComplexOrder Kronecker

namespace PaperLib.Complex

/-! ### 1. Carathéodory hyperbolicity -/

section CaratheodoryHyperbolic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A subset `Ω ⊆ E` of a complex normed space is **Carathéodory hyperbolic** if it is open,
preconnected, nonempty, and its Carathéodory pseudo-distance `caratheodoryDistOn Ω` separates
distinct points of `Ω`. -/
def IsCaratheodoryHyperbolic (Ω : Set E) : Prop :=
  IsOpen Ω ∧ IsPreconnected Ω ∧ Ω.Nonempty ∧
    ∀ ⦃x y : E⦄, x ∈ Ω → y ∈ Ω → x ≠ y → 0 < caratheodoryDistOn Ω x y

/-- Definitional unfolding of `PaperLib.Complex.IsCaratheodoryHyperbolic`. -/
lemma isCaratheodoryHyperbolic_def (Ω : Set E) :
    IsCaratheodoryHyperbolic Ω =
      (IsOpen Ω ∧ IsPreconnected Ω ∧ Ω.Nonempty ∧
        ∀ ⦃x y : E⦄, x ∈ Ω → y ∈ Ω → x ≠ y → 0 < caratheodoryDistOn Ω x y) := by rfl

/-- Equivalence characterization of `PaperLib.Complex.IsCaratheodoryHyperbolic`. -/
@[grind =]
lemma isCaratheodoryHyperbolic_iff {Ω : Set E} :
    IsCaratheodoryHyperbolic Ω ↔
      IsOpen Ω ∧ IsPreconnected Ω ∧ Ω.Nonempty ∧
        ∀ ⦃x y : E⦄, x ∈ Ω → y ∈ Ω → x ≠ y → 0 < caratheodoryDistOn Ω x y := by rfl

/-- A Carathéodory hyperbolic set is open. -/
theorem IsCaratheodoryHyperbolic.isOpen {Ω : Set E} (hΩ : IsCaratheodoryHyperbolic Ω) :
    IsOpen Ω := hΩ.1

/-- A Carathéodory hyperbolic set is preconnected. -/
theorem IsCaratheodoryHyperbolic.isPreconnected {Ω : Set E} (hΩ : IsCaratheodoryHyperbolic Ω) :
    IsPreconnected Ω := hΩ.2.1

/-- A Carathéodory hyperbolic set is nonempty. -/
theorem IsCaratheodoryHyperbolic.nonempty {Ω : Set E} (hΩ : IsCaratheodoryHyperbolic Ω) :
    Ω.Nonempty := hΩ.2.2.1

/-- On a Carathéodory hyperbolic set, distinct points have strictly positive Carathéodory
distance. -/
theorem IsCaratheodoryHyperbolic.caratheodoryDistOn_pos {Ω : Set E}
    (hΩ : IsCaratheodoryHyperbolic Ω) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) (hxy : x ≠ y) :
    0 < caratheodoryDistOn Ω x y := hΩ.2.2.2 hx hy hxy

/-- A nonempty preconnected open set `Ω ⊆ E` is Carathéodory hyperbolic if and only if
holomorphic maps `Ω → Metric.ball (0 : ℂ) 1` separate points of `Ω`. -/
theorem isCaratheodoryHyperbolic_iff_separatesPoints {Ω : Set E} :
    IsCaratheodoryHyperbolic Ω ↔
      IsOpen Ω ∧ IsPreconnected Ω ∧ Ω.Nonempty ∧
        ∀ ⦃x y : E⦄, x ∈ Ω → y ∈ Ω → x ≠ y →
          ∃ f : E → ℂ, DifferentiableOn ℂ f Ω ∧
            MapsTo f Ω (Metric.ball (0 : ℂ) 1) ∧ f x ≠ f y := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h x y hx hy hxy ↦ ?_, fun h x y hx hy hxy ↦ ?_⟩
  · have hpos := h hx hy hxy
    rw [caratheodoryDistOn_def] at hpos
    have hne : {r : ℝ | ∃ f : E → ℂ, DifferentiableOn ℂ f Ω ∧
        MapsTo f Ω (Metric.ball (0 : ℂ) 1) ∧
        r = TauCeti.pseudoHyperbolicExpr (f x) (f y)}.Nonempty :=
      ⟨0, fun _ ↦ 0, differentiableOn_const 0, fun _ _ ↦ mem_ball_self zero_lt_one, by simp⟩
    obtain ⟨r, ⟨f, hf, hmaps, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne hpos
    refine ⟨f, hf, hmaps, fun heq ↦ ?_⟩
    rw [heq, TauCeti.pseudoHyperbolicExpr_self] at hr
    exact lt_irrefl 0 hr
  · obtain ⟨f, hf, hmaps, hfxy⟩ := h hx hy hxy
    have hne0 : TauCeti.pseudoHyperbolicExpr (f x) (f y) ≠ 0 := fun h0 ↦
      hfxy ((TauCeti.pseudoHyperbolicExpr_eq_zero_iff_of_mem_ball (hmaps hx) (hmaps hy)).mp h0)
    have hpos : 0 < TauCeti.pseudoHyperbolicExpr (f x) (f y) :=
      lt_of_le_of_ne (TauCeti.pseudoHyperbolicExpr_nonneg _ _) hne0.symm
    exact hpos.trans_le (le_caratheodoryDistOn hx hy hf hmaps)

private lemma caratheodoryDistOn_le_dist_div_of_ball_subset {Ω : Set E} {c z : E} {r : ℝ}
    (hball : Metric.ball c r ⊆ Ω) (hz : z ∈ Metric.ball c r) :
    caratheodoryDistOn Ω c z ≤ dist z c / r := by
  have hr : 0 < r := nonempty_ball.mp ⟨z, hz⟩
  refine caratheodoryDistOn_le fun f hf hmaps ↦ ?_
  have hfc : ‖f c‖ < 1 := mem_ball_zero_iff.mp (hmaps (hball (mem_ball_self hr)))
  let M : ℂ → ℂ := fun w ↦ (w - f c) / (1 - starRingEnd ℂ (f c) * w)
  have hM_diff : DifferentiableOn ℂ (M ∘ f) (Metric.ball c r) :=
    (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hfc).comp
      (hf.mono hball) (hmaps.mono_left hball)
  have hM_maps : MapsTo (M ∘ f) (Metric.ball c r) (Metric.closedBall ((M ∘ f) c) 1) := by
    intro w hw
    have hMc : (M ∘ f) c = 0 := by simp [M]
    rw [hMc]
    exact ball_subset_closedBall
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hfc (hmaps (hball hw)))
  have hschwarz := Complex.dist_le_div_mul_dist_of_mapsTo_ball hM_diff hM_maps hz
  have hMc : (M ∘ f) c = 0 := by simp [M]
  rw [hMc, dist_zero_right, Function.comp_apply] at hschwarz
  have hnorm : ‖M (f z)‖ = TauCeti.pseudoHyperbolicExpr (f c) (f z) := by
    rw [TauCeti.pseudoHyperbolicExpr_comm, TauCeti.pseudoHyperbolicExpr_def]
  rw [← hnorm]
  exact hschwarz.trans_eq (by ring)

private lemma mobius_add_mono_and_lt_one {p q a b : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hpa : p ≤ a) (hqb : q ≤ b) (ha1 : a < 1) (hb1 : b < 1) :
    (p + q) / (1 + p * q) ≤ (a + b) / (1 + a * b) ∧ (a + b) / (1 + a * b) < 1 := by
  have ha0 : 0 ≤ a := hp0.trans hpa
  have hb0 : 0 ≤ b := hq0.trans hqb
  have hden1 : 0 < 1 + p * q := by positivity
  have hden2 : 0 < 1 + a * b := by positivity
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ hden1 hden2]
    have h1 : 0 ≤ (a - p) * (1 - q * b) :=
      mul_nonneg (sub_nonneg.mpr hpa) (sub_nonneg.mpr (by nlinarith))
    have h2 : 0 ≤ (b - q) * (1 - p * a) :=
      mul_nonneg (sub_nonneg.mpr hqb) (sub_nonneg.mpr (by nlinarith))
    linarith
  · rw [div_lt_one hden2]
    nlinarith [mul_pos (sub_pos.mpr ha1) (sub_pos.mpr hb1)]

private lemma caratheodoryDistOn_strong_triangle_lt_one {Ω : Set E} {x y z : E}
    (hx : x ∈ Ω) (hy : y ∈ Ω) (hz : z ∈ Ω)
    (hxy : caratheodoryDistOn Ω x y < 1) (hyz : caratheodoryDistOn Ω y z < 1) :
    caratheodoryDistOn Ω x z < 1 := by
  let a := caratheodoryDistOn Ω x y
  let b := caratheodoryDistOn Ω y z
  have ha1 : a < 1 := hxy
  have hb1 : b < 1 := hyz
  have hbound : caratheodoryDistOn Ω x z ≤ (a + b) / (1 + a * b) := by
    refine caratheodoryDistOn_le fun f hf hmaps ↦ ?_
    have hpx := mem_ball_zero_iff.mp (hmaps hx)
    have hpy := mem_ball_zero_iff.mp (hmaps hy)
    have hpz := mem_ball_zero_iff.mp (hmaps hz)
    have htri := TauCeti.pseudoHyperbolicExpr_le_add_div_one_add_mul hpx hpz hpy
    have h1 := le_caratheodoryDistOn hx hy hf hmaps
    have h2 := le_caratheodoryDistOn hy hz hf hmaps
    exact htri.trans (mobius_add_mono_and_lt_one (TauCeti.pseudoHyperbolicExpr_nonneg _ _)
      (TauCeti.pseudoHyperbolicExpr_nonneg _ _) h1 h2 ha1 hb1).1
  have hlt : (a + b) / (1 + a * b) < 1 :=
    (mobius_add_mono_and_lt_one (caratheodoryDistOn_nonneg hx hy)
      (caratheodoryDistOn_nonneg hy hz) le_rfl le_rfl ha1 hb1).2
  exact hbound.trans_lt hlt

/-- On any preconnected open subset `Ω ⊆ E`, the Carathéodory pseudo-distance is strictly less
than `1`. -/
theorem caratheodoryDistOn_lt_one_of_isOpen_isPreconnected {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    caratheodoryDistOn Ω x y < 1 := by
  let U : Set E := Ω ∩ {z : E | caratheodoryDistOn Ω x z < 1}
  let V : Set E := Ω ∩ {z : E | ¬ caratheodoryDistOn Ω x z < 1}
  have hU_open : IsOpen U := isOpen_iff_mem_nhds.mpr fun z ⟨hzΩ, hz_lt⟩ ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ_open z hzΩ
    refine Filter.mem_of_superset (Metric.ball_mem_nhds z hr) fun w hw ↦ ⟨hball hw, ?_⟩
    have hzw : caratheodoryDistOn Ω z w < 1 :=
      (caratheodoryDistOn_le_dist_div_of_ball_subset hball hw).trans_lt
        ((div_lt_one hr).mpr (mem_ball.mp hw))
    exact caratheodoryDistOn_strong_triangle_lt_one hx hzΩ (hball hw) hz_lt hzw
  have hV_open : IsOpen V := isOpen_iff_mem_nhds.mpr fun z ⟨hzΩ, hz_ge⟩ ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ_open z hzΩ
    refine Filter.mem_of_superset (Metric.ball_mem_nhds z hr) fun w hw ↦ ⟨hball hw, fun hw_lt ↦ ?_⟩
    have hwz : caratheodoryDistOn Ω w z < 1 := by
      rw [caratheodoryDistOn_comm]
      exact (caratheodoryDistOn_le_dist_div_of_ball_subset hball hw).trans_lt
        ((div_lt_one hr).mpr (mem_ball.mp hw))
    exact hz_ge (caratheodoryDistOn_strong_triangle_lt_one hx (hball hw) hzΩ hw_lt hwz)
  have hdisj : Disjoint U V := disjoint_left.mpr fun _ hxU hxV ↦ hxV.2 hxU.2
  have hcov : Ω ⊆ U ∪ V := fun z hz ↦ by
    by_cases h : caratheodoryDistOn Ω x z < 1
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, h⟩
  have hxU : (Ω ∩ U).Nonempty := ⟨x, hx, hx, by simp⟩
  have hsub := hΩ_conn.subset_left_of_subset_union hU_open hV_open hdisj hcov hxU
  exact (hsub hy).2

/-- On any Carathéodory hyperbolic set, the Carathéodory distance is strictly less than `1`. -/
theorem IsCaratheodoryHyperbolic.caratheodoryDistOn_lt_one {Ω : Set E}
    (hΩ : IsCaratheodoryHyperbolic Ω) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    caratheodoryDistOn Ω x y < 1 :=
  caratheodoryDistOn_lt_one_of_isOpen_isPreconnected hΩ.isOpen hΩ.isPreconnected hx hy

/-- Any bounded nonempty connected open subset `Ω ⊆ E` of a complex normed space is
Carathéodory hyperbolic. -/
theorem isCaratheodoryHyperbolic_of_isBounded {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω) (hΩ_ne : Ω.Nonempty)
    (hΩ_bdd : Bornology.IsBounded Ω) : IsCaratheodoryHyperbolic Ω := by
  rw [isCaratheodoryHyperbolic_iff_separatesPoints]
  refine ⟨hΩ_open, hΩ_conn, hΩ_ne, fun x y hx hy hxy ↦ ?_⟩
  obtain ⟨r, hr_ball⟩ := hΩ_bdd.subset_ball (0 : E)
  let R : ℝ := max r 1
  have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_right r 1)
  have hΩ_sub : Ω ⊆ Metric.ball (0 : E) R := hr_ball.trans (ball_subset_ball (le_max_left r 1))
  obtain ⟨g, hg_norm, hg_val⟩ := exists_dual_vector ℂ (x - y) (norm_sub_eq_zero_iff.not.mpr hxy)
  let f : E → ℂ := fun z ↦ ((R : ℂ)⁻¹) * g z
  refine ⟨f, (g.differentiable.const_mul _).differentiableOn, fun z hz ↦ ?_, fun heq ↦ ?_⟩
  · rw [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
    have hgz : ‖g z‖ ≤ ‖z‖ := (g.le_opNorm z).trans_eq (by rw [hg_norm, one_mul])
    have hzR : ‖z‖ < R := mem_ball_zero_iff.mp (hΩ_sub hz)
    calc R⁻¹ * ‖g z‖ ≤ R⁻¹ * ‖z‖ := mul_le_mul_of_nonneg_left hgz (inv_nonneg.mpr hR_pos.le)
      _ < R⁻¹ * R := mul_lt_mul_of_pos_left hzR (inv_pos.mpr hR_pos)
      _ = 1 := inv_mul_cancel₀ hR_pos.ne'
  · have hdiff : g (x - y) = 0 := by
      rw [map_sub, sub_eq_zero]
      have h1 : (R : ℂ)⁻¹ * g x = (R : ℂ)⁻¹ * g y := heq
      exact mul_left_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.mpr hR_pos.ne')) h1
    rw [hg_val] at hdiff
    exact hxy (norm_sub_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp hdiff))

variable (E) in
/-- The open unit ball `Metric.ball (0 : E) 1` in any complex normed space is Carathéodory
hyperbolic. -/
theorem isCaratheodoryHyperbolic_ball :
    IsCaratheodoryHyperbolic (Metric.ball (0 : E) 1) :=
  isCaratheodoryHyperbolic_of_isBounded isOpen_ball (convex_ball (0 : E) 1).isPreconnected
    ⟨0, mem_ball_self zero_lt_one⟩ isBounded_ball

/-- On any nontrivial complex normed space `E`, `Set.univ` is not Carathéodory hyperbolic. -/
theorem not_isCaratheodoryHyperbolic_univ [Nontrivial E] :
    ¬ IsCaratheodoryHyperbolic (Set.univ : Set E) := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hpos := h.caratheodoryDistOn_pos (mem_univ v) (mem_univ (0 : E)) hv
  have hzero : caratheodoryDistOn (Set.univ : Set E) v 0 = 0 := by
    refine le_antisymm (caratheodoryDistOn_le fun f hf hmaps ↦ ?_)
      (caratheodoryDistOn_nonneg (mem_univ v) (mem_univ (0 : E)))
    let g : ℂ → ℂ := fun ζ ↦ f (ζ • v)
    have hg_diff : Differentiable ℂ g :=
      (differentiableOn_univ.mp hf).comp (differentiable_id.smul_const v)
    have hg_bdd : Bornology.IsBounded (Set.range g) :=
      isBounded_ball.subset (Set.range_subset_iff.mpr fun ζ ↦ hmaps (mem_univ _))
    have hfv : f v = f 0 := by
      simpa [g] using hg_diff.apply_eq_apply_of_bounded hg_bdd 1 0
    rw [hfv, TauCeti.pseudoHyperbolicExpr_self]
  linarith

/-- **Biholomorphic invariance** of `PaperLib.Complex.IsCaratheodoryHyperbolic`: the biholomorphic
image of a Carathéodory hyperbolic domain onto an open set `Ω'` is Carathéodory hyperbolic. -/
theorem IsCaratheodoryHyperbolic.of_isBiholomorphicOn {Ω : Set E} {Ω' : Set F} {Φ : E → F}
    (hΩ : IsCaratheodoryHyperbolic Ω) (hΩ'_open : IsOpen Ω')
    (hΦ : IsBiholomorphicOn Φ Ω Ω') : IsCaratheodoryHyperbolic Ω' := by
  rw [isCaratheodoryHyperbolic_iff]
  obtain ⟨hΦ_diff, hΦ_bij, Ψ, -, hleft, hright⟩ := isBiholomorphicOn_iff.mp hΦ
  have hconn : IsPreconnected Ω' := by
    rw [← hΦ_bij.image_eq]
    exact hΩ.isPreconnected.image Φ hΦ_diff.continuousOn
  have hne : Ω'.Nonempty := by
    obtain ⟨x, hx⟩ := hΩ.nonempty
    exact ⟨Φ x, hΦ_bij.mapsTo hx⟩
  refine ⟨hΩ'_open, hconn, hne, fun x' y' hx' hy' hxy' ↦ ?_⟩
  have hx : Ψ x' ∈ Ω := by
    obtain ⟨x, hx, rfl⟩ := hΦ_bij.surjOn hx'
    simpa only [hleft hx] using hx
  have hy : Ψ y' ∈ Ω := by
    obtain ⟨y, hy, rfl⟩ := hΦ_bij.surjOn hy'
    simpa only [hleft hy] using hy
  have hxy : Ψ x' ≠ Ψ y' := fun heq ↦ hxy' (by
    have := congrArg Φ heq
    rwa [hright hx', hright hy'] at this)
  have hdist := caratheodoryDistOn_of_isBiholomorphicOn hΦ hx hy
  rw [hright hx', hright hy'] at hdist
  rw [hdist]
  exact hΩ.caratheodoryDistOn_pos hx hy hxy

end CaratheodoryHyperbolic

/-! ### 2. Generalized Carathéodory function -/

section GenCaratheodory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Generalized Carathéodory extremal function `c_Ω*(z₀; zs)` measuring the supremum of `‖f z₀‖`
over holomorphic maps `f : Ω → Metric.ball (0 : ℂ) 1` vanishing on `zs`. -/
noncomputable def genCaratheodoryOn (Ω : Set E) (z₀ : E) (zs : Set E) : ℝ :=
  sSup {r : ℝ | ∃ f : E → ℂ, DifferentiableOn ℂ f Ω ∧
    MapsTo f Ω (Metric.ball (0 : ℂ) 1) ∧ (∀ z ∈ zs, f z = 0) ∧ r = ‖f z₀‖}

/-- Definitional unfolding of `PaperLib.Complex.genCaratheodoryOn`. -/
lemma genCaratheodoryOn_def (Ω : Set E) (z₀ : E) (zs : Set E) :
    genCaratheodoryOn Ω z₀ zs = sSup {r : ℝ | ∃ f : E → ℂ, DifferentiableOn ℂ f Ω ∧
      MapsTo f Ω (Metric.ball (0 : ℂ) 1) ∧ (∀ z ∈ zs, f z = 0) ∧ r = ‖f z₀‖} := by rfl

private lemma genCaratheodoryOn_bddAbove {Ω : Set E} {z₀ : E} (hz₀ : z₀ ∈ Ω) (zs : Set E) :
    BddAbove {r : ℝ | ∃ f : E → ℂ, DifferentiableOn ℂ f Ω ∧
      MapsTo f Ω (Metric.ball (0 : ℂ) 1) ∧ (∀ z ∈ zs, f z = 0) ∧ r = ‖f z₀‖} :=
  ⟨1, by rintro _ ⟨f, -, hmaps, -, rfl⟩; exact (mem_ball_zero_iff.mp (hmaps hz₀)).le⟩

/-- Lower bound for `PaperLib.Complex.genCaratheodoryOn` from an admissible vanishing holomorphic
map. -/
theorem le_genCaratheodoryOn {Ω : Set E} {z₀ : E} (hz₀ : z₀ ∈ Ω) {zs : Set E} {f : E → ℂ}
    (hf : DifferentiableOn ℂ f Ω) (hmaps : MapsTo f Ω (Metric.ball (0 : ℂ) 1))
    (hfz : ∀ z ∈ zs, f z = 0) :
    ‖f z₀‖ ≤ genCaratheodoryOn Ω z₀ zs :=
  le_csSup (genCaratheodoryOn_bddAbove hz₀ zs) ⟨f, hf, hmaps, hfz, rfl⟩

/-- Upper-bound characterization of `PaperLib.Complex.genCaratheodoryOn`. -/
theorem genCaratheodoryOn_le {Ω : Set E} {z₀ : E} {zs : Set E} {M : ℝ}
    (hM : ∀ f : E → ℂ, DifferentiableOn ℂ f Ω → MapsTo f Ω (Metric.ball (0 : ℂ) 1) →
      (∀ z ∈ zs, f z = 0) → ‖f z₀‖ ≤ M) :
    genCaratheodoryOn Ω z₀ zs ≤ M := by
  refine csSup_le ⟨0, fun _ ↦ 0, differentiableOn_const 0,
    fun _ _ ↦ mem_ball_self zero_lt_one, fun _ _ ↦ rfl, by simp⟩ ?_
  rintro _ ⟨f, hf, hm, hfz, rfl⟩
  exact hM f hf hm hfz

/-- Nonnegativity of `PaperLib.Complex.genCaratheodoryOn`. -/
theorem genCaratheodoryOn_nonneg (Ω : Set E) (z₀ : E) (zs : Set E) :
    0 ≤ genCaratheodoryOn Ω z₀ zs := by
  rw [genCaratheodoryOn_def]
  exact Real.sSup_nonneg (by rintro _ ⟨f, -, -, -, rfl⟩; exact norm_nonneg _)

/-- Upper bound `PaperLib.Complex.genCaratheodoryOn Ω z₀ zs ≤ 1` when `z₀ ∈ Ω`. -/
theorem genCaratheodoryOn_le_one {Ω : Set E} {z₀ : E} (hz₀ : z₀ ∈ Ω) (zs : Set E) :
    genCaratheodoryOn Ω z₀ zs ≤ 1 :=
  genCaratheodoryOn_le fun _ _ hmaps _ ↦ (mem_ball_zero_iff.mp (hmaps hz₀)).le

/-- Antitonicity of `PaperLib.Complex.genCaratheodoryOn` in the vanishing locus `zs`. -/
theorem genCaratheodoryOn_antitone {Ω : Set E} {z₀ : E} (hz₀ : z₀ ∈ Ω) {zs₁ zs₂ : Set E}
    (hsub : zs₁ ⊆ zs₂) :
    genCaratheodoryOn Ω z₀ zs₂ ≤ genCaratheodoryOn Ω z₀ zs₁ :=
  genCaratheodoryOn_le fun _ hf hm hfz ↦
    le_genCaratheodoryOn hz₀ hf hm fun z hz ↦ hfz z (hsub hz)

/-- Vanishing of `PaperLib.Complex.genCaratheodoryOn` when `z₀ ∈ zs`. -/
@[simp]
theorem genCaratheodoryOn_eq_zero_of_mem {Ω : Set E} {z₀ : E} {zs : Set E} (hz₀ : z₀ ∈ zs) :
    genCaratheodoryOn Ω z₀ zs = 0 :=
  le_antisymm (genCaratheodoryOn_le fun f _ _ hfz ↦ by simp [hfz z₀ hz₀])
    (genCaratheodoryOn_nonneg Ω z₀ zs)

/-- On a singleton vanishing set `{z₁}` with `z₁ ∈ Ω`, `PaperLib.Complex.genCaratheodoryOn` agrees
with `Complex.caratheodoryDistOn`. -/
theorem genCaratheodoryOn_singleton_eq_caratheodoryDistOn {Ω : Set E} (z₀ : E) {z₁ : E}
    (hz₁ : z₁ ∈ Ω) :
    genCaratheodoryOn Ω z₀ {z₁} = caratheodoryDistOn Ω z₀ z₁ := by
  rw [genCaratheodoryOn_def, caratheodoryDistOn_eq_sSup_zero z₀ hz₁]
  congr 1; ext r; simp [Set.mem_ofPred_eq]

/-- On the empty vanishing set, `PaperLib.Complex.genCaratheodoryOn Ω z₀ ∅ = 1` whenever
`z₀ ∈ Ω`. -/
theorem genCaratheodoryOn_empty {Ω : Set E} {z₀ : E} (hz₀ : z₀ ∈ Ω) :
    genCaratheodoryOn Ω z₀ ∅ = 1 := by
  refine le_antisymm (genCaratheodoryOn_le_one hz₀ ∅) (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
  let r : ℝ := max (1 - ε / 2) 0
  have hr_nn : 0 ≤ r := le_max_right _ _
  have hr_lt : r < 1 := max_lt (by linarith) zero_lt_one
  have h1 : 1 < r + ε := by have : 1 - ε / 2 ≤ r := le_max_left _ _; linarith
  have hnorm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr_nn]
  have hmaps : MapsTo (fun _ : E ↦ (r : ℂ)) Ω (Metric.ball (0 : ℂ) 1) := fun _ _ ↦ by
    rw [mem_ball_zero_iff, hnorm]; exact hr_lt
  have hle : r ≤ genCaratheodoryOn Ω z₀ ∅ := by
    rw [← hnorm]
    exact le_genCaratheodoryOn hz₀ (differentiableOn_const (r : ℂ)) hmaps
      (fun _ h ↦ False.elim (Set.notMem_empty _ h))
  linarith

end GenCaratheodory

/-! ### 3. Maximum modulus dichotomy for closed-disc holomorphic maps -/

section ClosedBallDichotomy

/-- **Maximum-modulus dichotomy**: a holomorphic map `f : Ω → Metric.closedBall (0 : ℂ) 1` on a
connected open domain `Ω ⊆ E` either maps `Ω` into the open unit disc `Metric.ball (0 : ℂ) 1` or
is constant of modulus `1` on `Ω`. -/
theorem mapsTo_ball_or_eqOn_const_of_mapsTo_closedBall {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω) {f : E → ℂ}
    (hf : DifferentiableOn ℂ f Ω)
    (hmaps : MapsTo f Ω (Metric.closedBall (0 : ℂ) 1)) :
    MapsTo f Ω (Metric.ball (0 : ℂ) 1) ∨
      ∃ c : ℂ, ‖c‖ = 1 ∧ Set.EqOn f (Function.const E c) Ω := by
  by_cases hball : MapsTo f Ω (Metric.ball (0 : ℂ) 1)
  · exact Or.inl hball
  · refine Or.inr ?_
    simp only [MapsTo, mem_ball_zero_iff, not_forall, not_lt] at hball
    obtain ⟨z₀, hz₀, hge⟩ := hball
    have hnorm : ‖f z₀‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp (hmaps hz₀)) hge
    have hmax : IsMaxOn (norm ∘ f) Ω z₀ := fun z hz ↦
      (mem_closedBall_zero_iff.mp (hmaps hz)).trans_eq hnorm.symm
    exact ⟨f z₀, hnorm, Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hΩ_conn hΩ_open hf hz₀ hmax⟩

end ClosedBallDichotomy

/-! ### 4. Pick interpolation bodies -/

section PickBody

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The **Pick interpolation body** `𝒟_Ω(z)` of tuples `(f (z i))_i` realized by holomorphic maps
`f : Ω → Metric.closedBall (0 : ℂ) 1`. -/
def pickBody (Ω : Set E) (z : ι → E) : Set (ι → ℂ) :=
  {w : ι → ℂ | ∃ f : E → ℂ, DifferentiableOn ℂ f Ω ∧
    MapsTo f Ω (Metric.closedBall (0 : ℂ) 1) ∧ ∀ i, f (z i) = w i}

/-- Definitional unfolding of `PaperLib.Complex.pickBody`. -/
lemma pickBody_def (Ω : Set E) (z : ι → E) :
    pickBody Ω z = {w : ι → ℂ | ∃ f : E → ℂ, DifferentiableOn ℂ f Ω ∧
      MapsTo f Ω (Metric.closedBall (0 : ℂ) 1) ∧ ∀ i, f (z i) = w i} := by rfl

/-- Membership characterization for `PaperLib.Complex.pickBody`. -/
@[grind =]
lemma mem_pickBody_iff {Ω : Set E} {z : ι → E} {w : ι → ℂ} :
    w ∈ pickBody Ω z ↔ ∃ f : E → ℂ, DifferentiableOn ℂ f Ω ∧
      MapsTo f Ω (Metric.closedBall (0 : ℂ) 1) ∧ ∀ i, f (z i) = w i := by rfl

/-- The zero tuple lies in `PaperLib.Complex.pickBody Ω z`. -/
theorem zero_mem_pickBody (Ω : Set E) (z : ι → E) : (0 : ι → ℂ) ∈ pickBody Ω z :=
  ⟨fun _ ↦ 0, differentiableOn_const 0, fun _ _ ↦ mem_closedBall_self zero_le_one, fun _ ↦ rfl⟩

/-- Any constant unimodular tuple lies in `PaperLib.Complex.pickBody Ω z`. -/
theorem const_circle_mem_pickBody (Ω : Set E) (z : ι → E) {c : ℂ} (hc : ‖c‖ = 1) :
    (fun _ : ι ↦ c) ∈ pickBody Ω z :=
  ⟨fun _ ↦ c, differentiableOn_const c,
    fun _ _ ↦ by rw [mem_closedBall_zero_iff, hc], fun _ ↦ rfl⟩

/-- Every tuple in `PaperLib.Complex.pickBody Ω z` has coordinates in
`Metric.closedBall (0 : ℂ) 1` when `∀ i, z i ∈ Ω`. -/
theorem norm_le_one_of_mem_pickBody {Ω : Set E} {z : ι → E} (hz : ∀ i, z i ∈ Ω)
    {w : ι → ℂ} (hw : w ∈ pickBody Ω z) (i : ι) : ‖w i‖ ≤ 1 := by
  obtain ⟨f, -, hmaps, hfz⟩ := hw
  simpa only [hfz i, mem_closedBall_zero_iff] using hmaps (hz i)

/-- `PaperLib.Complex.pickBody Ω z` is convex over `ℝ`. -/
theorem convex_pickBody (Ω : Set E) (z : ι → E) : Convex ℝ (pickBody Ω z) := by
  rintro w₁ hw₁ w₂ hw₂ a b ha hb hab
  obtain ⟨f₁, hf₁, hm₁, hfz₁⟩ := hw₁
  obtain ⟨f₂, hf₂, hm₂, hfz₂⟩ := hw₂
  refine ⟨fun x ↦ (a : ℂ) * f₁ x + (b : ℂ) * f₂ x,
    (hf₁.const_mul (a : ℂ)).add (hf₂.const_mul (b : ℂ)), fun x hx ↦ ?_, fun i ↦ ?_⟩
  · rw [mem_closedBall_zero_iff]
    calc ‖(a : ℂ) * f₁ x + (b : ℂ) * f₂ x‖
        ≤ ‖(a : ℂ) * f₁ x‖ + ‖(b : ℂ) * f₂ x‖ := norm_add_le _ _
      _ = a * ‖f₁ x‖ + b * ‖f₂ x‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add
          (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hm₁ hx)) ha)
          (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hm₂ hx)) hb)
      _ = 1 := by linarith
  · simp [hfz₁ i, hfz₂ i, Algebra.smul_def]

/-- `PaperLib.Complex.pickBody Ω z` is balanced over `ℂ`. -/
theorem balanced_pickBody (Ω : Set E) (z : ι → E) : Balanced ℂ (pickBody Ω z) := by
  rintro c hc _ ⟨w, hw, rfl⟩
  obtain ⟨f, hf, hm, hfz⟩ := hw
  refine ⟨fun x ↦ c * f x, hf.const_mul c, fun x hx ↦ ?_, fun i ↦ ?_⟩
  · rw [mem_closedBall_zero_iff, norm_mul]
    have hfx := mem_closedBall_zero_iff.mp (hm hx)
    nlinarith [norm_nonneg c, norm_nonneg (f x)]
  · simp [hfz i]

/-- Restriction of a point in `PaperLib.Complex.pickBody Ω z` along `I : κ → ι` belongs to
`PaperLib.Complex.pickBody Ω (z ∘ I)`. -/
theorem comp_mem_pickBody {κ : Type*} {Ω : Set E} {z : ι → E} (I : κ → ι)
    {w : ι → ℂ} (hw : w ∈ pickBody Ω z) : w ∘ I ∈ pickBody Ω (z ∘ I) := by
  obtain ⟨f, hf, hm, hfz⟩ := hw
  exact ⟨f, hf, hm, fun j ↦ hfz (I j)⟩

/-- Image of `PaperLib.Complex.pickBody Ω z` under the projection `w ↦ w ∘ I` equals
`PaperLib.Complex.pickBody Ω (z ∘ I)`. -/
theorem image_comp_pickBody_eq {κ : Type*} (Ω : Set E) (z : ι → E) (I : κ → ι) :
    (fun w : ι → ℂ ↦ w ∘ I) '' pickBody Ω z = pickBody Ω (z ∘ I) := by
  ext w'
  refine ⟨fun ⟨_, hw, heq⟩ ↦ heq ▸ comp_mem_pickBody I hw, fun hw' ↦ ?_⟩
  obtain ⟨f, hf, hm, hfz⟩ := hw'
  exact ⟨fun i ↦ f (z i), ⟨f, hf, hm, fun _ ↦ rfl⟩, funext hfz⟩

private lemma exists_open_exhaustion_pick {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {U : Set V} (hU : IsOpen U) :
    ∃ D : ℕ → Set V, (∀ k, IsOpen (D k)) ∧ (∀ k, IsCompact (closure (D k))) ∧
      (∀ k, closure (D k) ⊆ U) ∧ (⋃ k, D k) = U := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  by_cases hUc : Uᶜ.Nonempty
  · let D : ℕ → Set V := fun k ↦
      U ∩ {z : V | ‖z‖ < (k : ℝ) + 1} ∩ {z : V | ((k : ℝ) + 1)⁻¹ < Metric.infDist z Uᶜ}
    refine ⟨D, fun k ↦ (hU.inter (isOpen_lt continuous_norm continuous_const)).inter
      (isOpen_lt continuous_const (Metric.continuous_infDist_pt Uᶜ)),
      fun k ↦ (isBounded_ball (x := (0 : V)) (r := (k : ℝ) + 1) |>.subset
        fun _ (hz : _ ∈ D k) ↦ mem_ball_zero_iff.mpr hz.1.2).isCompact_closure,
      fun k z hz ↦ ?_, ?_⟩
    · have hsub : closure (D k) ⊆ {z : V | ((k : ℝ) + 1)⁻¹ ≤ Metric.infDist z Uᶜ} :=
        closure_minimal (fun _ hw ↦ (show ((k : ℝ) + 1)⁻¹ ≤ Metric.infDist _ Uᶜ from
          LT.lt.le hw.2)) (isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ))
      exact not_not.mp ((hU.isClosed_compl.notMem_iff_infDist_pos hUc).mpr
        (lt_of_lt_of_le (by positivity) (hsub hz)))
    · ext z
      simp only [mem_iUnion, D, mem_inter_iff, mem_ofPred_eq]
      refine ⟨fun ⟨_, ⟨hzU, _⟩, _⟩ ↦ hzU, fun hzU ↦ ?_⟩
      have hpos := (hU.isClosed_compl.notMem_iff_infDist_pos hUc).mp (not_not.mpr hzU)
      obtain ⟨k₁, hk₁⟩ := exists_nat_gt ‖z‖
      obtain ⟨k₂, hk₂⟩ := exists_nat_gt (Metric.infDist z Uᶜ)⁻¹
      let k := max k₁ k₂
      have hk2 : (Metric.infDist z Uᶜ)⁻¹ < (k : ℝ) + 1 :=
        hk₂.trans_le (by exact_mod_cast (le_max_right k₁ k₂).trans (Nat.le_succ k))
      exact ⟨k, ⟨hzU, hk₁.trans_le (by exact_mod_cast (le_max_left k₁ k₂).trans (Nat.le_succ k))⟩,
        (inv_lt_comm₀ hpos (by positivity)).mp hk2⟩
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hUc; subst hUc
    refine ⟨fun k ↦ Metric.ball (0 : V) ((k : ℝ) + 1), fun _ ↦ isOpen_ball,
      fun _ ↦ isBounded_ball.isCompact_closure, fun _ ↦ subset_univ _, ?_⟩
    ext z; simp only [mem_iUnion, mem_ball_zero_iff, mem_univ, iff_true]
    obtain ⟨k, hk⟩ := exists_nat_gt ‖z‖; exact ⟨k, hk.trans (by linarith)⟩

private lemma exists_holomorphic_subseq_limit [FiniteDimensional ℂ E] {Ω : Set E}
    (hΩ : IsOpen Ω) {h : ℕ → E → ℂ} (hh_holo : ∀ n, DifferentiableOn ℂ (h n) Ω)
    (hh_maps : ∀ n, MapsTo (h n) Ω (Metric.closedBall (0 : ℂ) 1)) :
    ∃ (δ : ℕ → ℕ) (f : E → ℂ), StrictMono δ ∧ DifferentiableOn ℂ f Ω ∧
      MapsTo f Ω (Metric.closedBall (0 : ℂ) 1) ∧
      ∀ z ∈ Ω, Tendsto (fun k ↦ h (δ k) z) atTop (𝓝 (f z)) := by
  obtain ⟨D, hD_open, hD_cpt, hD_sub, hD_union⟩ := exists_open_exhaustion_pick hΩ
  have hstep (j : ℕ) (α : ℕ → ℕ) :=
    exists_subseq_tendstoUniformlyOn_of_bounded_holomorphic (hD_open j) hΩ (hD_cpt j)
      (hD_sub j) (fun r ↦ hh_holo (α r))
      (fun r z hz ↦ mem_closedBall_zero_iff.mp (hh_maps (α r) hz))
  let stepθ (j : ℕ) (α : ℕ → ℕ) := Classical.choose (hstep j α)
  have hspec (j : ℕ) (α : ℕ → ℕ) := Classical.choose_spec (Classical.choose_spec (hstep j α))
  let seq : ℕ → { α : ℕ → ℕ // StrictMono α } := Nat.rec ⟨stepθ 0 id, (hspec 0 id).1⟩
    fun j prev ↦ ⟨prev.1 ∘ stepθ (j + 1) prev.1, prev.2.comp (hspec (j + 1) prev.1).1⟩
  let g : ℕ → E → ℂ := fun j ↦ Nat.casesOn j (Classical.choose (Classical.choose_spec (hstep 0 id)))
    fun m ↦ Classical.choose (Classical.choose_spec (hstep (m + 1) (seq m).1))
  have hg_holo (j : ℕ) : DifferentiableOn ℂ (g j) (D j) := by cases j <;> exact (hspec _ _).2.1
  have hg_unif (j : ℕ) : TendstoUniformlyOn (fun r ↦ h ((seq j).1 r)) (g j) atTop (D j) := by
    cases j <;> exact (hspec _ _).2.2
  have hφ_subseq (j m : ℕ) (hjm : j ≤ m) :
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (seq m).1 = (seq j).1 ∘ ψ := by
    induction hjm with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step m _ ih =>
      obtain ⟨ψ₁, hψ₁, h1⟩ := ih
      exact ⟨ψ₁ ∘ stepθ (m + 1) (seq m).1, hψ₁.comp (hspec (m + 1) (seq m).1).1,
        by change (seq m).1 ∘ stepθ (m + 1) (seq m).1 = _; rw [h1]; rfl⟩
  let δ : ℕ → ℕ := fun k ↦ (seq k).1 k
  have hδ_strict : StrictMono δ := fun a b hab ↦
    let ⟨ψ, hψ, heq⟩ := hφ_subseq a b hab.le
    ((seq a).2 hab).trans_le (((seq a).2.monotone (hψ.id_le b)).trans_eq (congrFun heq b).symm)
  have hδ_tendsto (j : ℕ) (z : E) (hz : z ∈ D j) :
      Tendsto (fun k ↦ h (δ k) z) atTop (𝓝 (g j z)) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ((hg_unif j).tendsto_at hz) ε hε
    refine ⟨max j N, fun k hk ↦ ?_⟩
    obtain ⟨ψ, hψ, heq⟩ := hφ_subseq j k (le_of_max_le_left hk)
    exact (congrArg (fun n ↦ dist (h n z) (g j z)) (congrFun heq k)).trans_lt
      (hN (ψ k) ((le_of_max_le_right hk).trans (hψ.id_le k)))
  let f : E → ℂ := fun z ↦ limUnder atTop (fun k ↦ h (δ k) z)
  have hf_eq (j : ℕ) : Set.EqOn f (g j) (D j) := fun z hz ↦ (hδ_tendsto j z hz).limUnder_eq
  have hf_tendsto (z : E) (hz : z ∈ Ω) : Tendsto (fun k ↦ h (δ k) z) atTop (𝓝 (f z)) := by
    obtain ⟨j, hzj⟩ := mem_iUnion.mp (hD_union ▸ hz)
    simpa [hf_eq j hzj] using hδ_tendsto j z hzj
  have hf_holo : DifferentiableOn ℂ f Ω := fun z hz ↦ by
    obtain ⟨j, hzj⟩ := mem_iUnion.mp (hD_union ▸ hz)
    exact (((hg_holo j).differentiableAt ((hD_open j).mem_nhds hzj)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem ((hD_open j).mem_nhds hzj) fun w hw ↦ hf_eq j hw)
      ).differentiableWithinAt
  have hf_maps : MapsTo f Ω (Metric.closedBall (0 : ℂ) 1) := fun z hz ↦ by
    rw [mem_closedBall_zero_iff]
    exact le_of_tendsto (hf_tendsto z hz).norm
      (Eventually.of_forall fun k ↦ mem_closedBall_zero_iff.mp (hh_maps (δ k) hz))
  exact ⟨δ, f, hδ_strict, hf_holo, hf_maps, hf_tendsto⟩

/-- On an open domain `Ω` in a finite-dimensional complex normed space `E`, for any finite node
family `z : ι → E` in `Ω`, `PaperLib.Complex.pickBody Ω z` is closed in `ι → ℂ`. -/
theorem isClosed_pickBody [FiniteDimensional ℂ E] [Finite ι] {Ω : Set E} (hΩ : IsOpen Ω)
    {z : ι → E} (hz : ∀ i, z i ∈ Ω) : IsClosed (pickBody Ω z) := by
  have : Fintype ι := Fintype.ofFinite ι
  refine isClosed_of_closure_subset fun w hw ↦ ?_
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hw
  choose h hh_holo hh_maps hh_val using hu
  obtain ⟨δ, f, hδ_strict, hf_holo, hf_maps, hf_tendsto⟩ :=
    exists_holomorphic_subseq_limit hΩ hh_holo hh_maps
  refine ⟨f, hf_holo, hf_maps, fun i ↦ ?_⟩
  have h1 : Tendsto (fun k ↦ h (δ k) (z i)) atTop (𝓝 (f (z i))) := hf_tendsto (z i) (hz i)
  have h2 : Tendsto (fun k ↦ h (δ k) (z i)) atTop (𝓝 (w i)) := by
    have hpi := (tendsto_pi_nhds.mp hlim i).comp hδ_strict.tendsto_atTop
    simpa [Function.comp_def, hh_val] using hpi
  exact tendsto_nhds_unique h1 h2

/-- On an open domain `Ω` in a finite-dimensional complex normed space `E`, for any finite node
family `z : ι → E` in `Ω`, `PaperLib.Complex.pickBody Ω z` is compact in `ι → ℂ`. -/
theorem isCompact_pickBody [FiniteDimensional ℂ E] [Finite ι] {Ω : Set E} (hΩ : IsOpen Ω)
    {z : ι → E} (hz : ∀ i, z i ∈ Ω) : IsCompact (pickBody Ω z) :=
  IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 1)
    (isClosed_pickBody hΩ hz)
    fun _ hw i _ ↦ mem_closedBall_zero_iff.mpr (norm_le_one_of_mem_pickBody hz hw i)

end PickBody

/-! ### 5. Kernel Pick bodies and Hilbert-space operator norm -/

section KernelPickBody

/-- The **kernel Pick body** `𝒟_K` associated with an `ι × ι` complex matrix `K`, consisting of
tuples `w : ι → ℂ` for which the Pick matrix `((1 - w i * conj (w j)) * K i j)` is positive
semidefinite. -/
def kernelPickBody {ι : Type*} (K : Matrix ι ι ℂ) : Set (ι → ℂ) :=
  {w : ι → ℂ | (Matrix.of fun i j ↦ (1 - w i * starRingEnd ℂ (w j)) * K i j).PosSemidef}

/-- Definitional unfolding of `PaperLib.Complex.kernelPickBody`. -/
lemma kernelPickBody_def {ι : Type*} (K : Matrix ι ι ℂ) :
    kernelPickBody K =
      {w : ι → ℂ | (Matrix.of fun i j ↦ (1 - w i * starRingEnd ℂ (w j)) * K i j).PosSemidef} := by
  rfl

/-- Membership characterization for `PaperLib.Complex.kernelPickBody`. -/
@[simp, grind =]
lemma mem_kernelPickBody_iff {ι : Type*} {K : Matrix ι ι ℂ} {w : ι → ℂ} :
    w ∈ kernelPickBody K ↔
      (Matrix.of fun i j ↦ (1 - w i * starRingEnd ℂ (w j)) * K i j).PosSemidef := by
  rfl

/-- If `K` is positive semidefinite, then `0 ∈ PaperLib.Complex.kernelPickBody K`. -/
theorem zero_mem_kernelPickBody {ι : Type*} {K : Matrix ι ι ℂ} (hK : K.PosSemidef) :
    (0 : ι → ℂ) ∈ kernelPickBody K := by
  rw [mem_kernelPickBody_iff]
  convert hK using 1
  ext i j; simp

/-- Every coordinate of `w ∈ PaperLib.Complex.kernelPickBody K` has modulus at most `1` whenever
every diagonal entry of `K` has positive real part. -/
theorem norm_le_one_of_mem_kernelPickBody {ι : Type*} {K : Matrix ι ι ℂ}
    (hK : ∀ i, 0 < (K i i).re) {w : ι → ℂ} (hw : w ∈ kernelPickBody K) (i : ι) :
    ‖w i‖ ≤ 1 := by
  have hdiag := hw.diag_nonneg (i := i)
  have hre : 0 ≤ ((1 - w i * starRingEnd ℂ (w i)) * K i i).re := (Complex.nonneg_iff.mp hdiag).1
  have hid : (1 - w i * starRingEnd ℂ (w i)) * K i i =
      ((1 - ‖w i‖ ^ 2 : ℝ) : ℂ) * K i i := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [hid, Complex.re_ofReal_mul] at hre
  have h1 : 0 ≤ 1 - ‖w i‖ ^ 2 := nonneg_of_mul_nonneg_left hre (hK i)
  nlinarith [norm_nonneg (w i)]

/-- Diagonal congruence scaling `K i j ↦ star (c i) * c j * K i j` with nonvanishing `c` leaves
`PaperLib.Complex.kernelPickBody K` unchanged. -/
theorem kernelPickBody_diag_congr {ι : Type*} [Finite ι] (K : Matrix ι ι ℂ)
    {c : ι → ℂ} (hc : ∀ i, c i ≠ 0) :
    kernelPickBody (Matrix.of fun i j ↦ star (c i) * c j * K i j) = kernelPickBody K := by
  classical
  have := Fintype.ofFinite ι
  let D : Matrix ι ι ℂ := Matrix.diagonal c
  let Dinv : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ (c i)⁻¹
  have hDL : D * Dinv = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D, Dinv, mul_inv_cancel₀ (hc i)]
    · simp [D, Dinv, hij]
  have hDR : Dinv * D = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D, Dinv, inv_mul_cancel₀ (hc i)]
    · simp [D, Dinv, hij]
  have hD : IsUnit D := ⟨⟨D, Dinv, hDL, hDR⟩, rfl⟩
  ext w
  rw [mem_kernelPickBody_iff, mem_kernelPickBody_iff]
  have hstarD : star D = Matrix.diagonal (star c) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij, Ne.symm hij]
  have heq : Matrix.of (fun i j ↦ (1 - w i * starRingEnd ℂ (w j)) *
        Matrix.of (fun i j ↦ star (c i) * c j * K i j) i j) =
      star D * Matrix.of (fun i j ↦ (1 - w i * starRingEnd ℂ (w j)) * K i j) * D := by
    rw [hstarD]
    ext i j
    simp only [Matrix.of_apply, D, Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.star_apply,
      RCLike.star_def]
    ring
  rw [heq, hD.posSemidef_star_left_conjugate_iff]

/-- Submatrix restriction preserves membership in `PaperLib.Complex.kernelPickBody`. -/
theorem submatrix_mem_kernelPickBody {ι κ : Type*}
    {K : Matrix ι ι ℂ} (I : κ → ι) {w : ι → ℂ} (hw : w ∈ kernelPickBody K) :
    w ∘ I ∈ kernelPickBody (K.submatrix I I) := by
  rw [mem_kernelPickBody_iff] at hw ⊢
  convert hw.submatrix I using 1
  ext i j; rfl

/-- For a diagonal matrix with positive real diagonal entries, `PaperLib.Complex.kernelPickBody`
is the closed unit polydisc `Metric.closedBall (0 : ι → ℂ) 1`. -/
theorem kernelPickBody_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℂ}
    (hd : ∀ i, 0 < (d i).re ∧ (d i).im = 0) :
    kernelPickBody (Matrix.diagonal d) = Metric.closedBall (0 : ι → ℂ) 1 := by
  ext w
  have heq : Matrix.of (fun i j ↦ (1 - w i * starRingEnd ℂ (w j)) * Matrix.diagonal d i j) =
      Matrix.diagonal fun i ↦ ((1 - ‖w i‖ ^ 2 : ℝ) : ℂ) * d i := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · simp [hij]
  rw [mem_kernelPickBody_iff, heq, Matrix.posSemidef_diagonal_iff,
    mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  refine forall_congr' fun i ↦ ?_
  rw [Complex.nonneg_iff, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, (hd i).2,
    Complex.re_ofReal_mul]
  simp only [mul_zero, zero_mul, add_zero, and_true]
  exact ⟨fun h ↦ by have := nonneg_of_mul_nonneg_left h (hd i).1; nlinarith [norm_nonneg (w i)],
    fun h ↦ mul_nonneg (by nlinarith [norm_nonneg (w i)]) (hd i).1.le⟩

private lemma posSemidef_fin2_iff {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) :
    M.PosSemidef ↔ 0 ≤ (M 0 0).re ∧ 0 ≤ (M 1 1).re ∧ 0 ≤ (M.det).re := by
  refine ⟨fun h ↦ ⟨(Complex.nonneg_iff.mp (h.diag_nonneg (i := 0))).1,
      (Complex.nonneg_iff.mp (h.diag_nonneg (i := 1))).1,
      (Complex.nonneg_iff.mp h.det_nonneg).1⟩, fun ⟨h00, h11, hdet⟩ ↦ ?_⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM fun x ↦ ?_
  have him0 : (M 0 0).im = 0 :=
    Complex.conj_eq_iff_im.mp (by simpa using congr_fun (congr_fun hM 0) 0)
  have him1 : (M 1 1).im = 0 :=
    Complex.conj_eq_iff_im.mp (by simpa using congr_fun (congr_fun hM 1) 1)
  have hM10 : M 1 0 = starRingEnd ℂ (M 0 1) := by
    simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hM 1) 0).symm
  have hM00 : M 0 0 = ((M 0 0).re : ℂ) := Complex.ext rfl him0
  have hM11 : M 1 1 = ((M 1 1).re : ℂ) := Complex.ext rfl him1
  have hdet_eq : (M.det).re = (M 0 0).re * (M 1 1).re - ‖M 0 1‖ ^ 2 := by
    rw [Matrix.det_fin_two, hM10, Complex.mul_conj, Complex.normSq_eq_norm_sq, hM00, hM11]
    norm_cast
  have hle_norm : ‖M 0 1‖ ≤ Real.sqrt ((M 0 0).re * (M 1 1).re) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hdot : star x ⬝ᵥ (M *ᵥ x) =
      (((M 0 0).re * ‖x 0‖ ^ 2 + (M 1 1).re * ‖x 1‖ ^ 2 +
        2 * (starRingEnd ℂ (x 0) * M 0 1 * x 1).re : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def]
    rw [hM10, hM00, hM11]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.add_im, Complex.mul_im]
      ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.mul_re]
      ring
  rw [hdot, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  have hcs : -(‖x 0‖ * ‖M 0 1‖ * ‖x 1‖) ≤ (starRingEnd ℂ (x 0) * M 0 1 * x 1).re := by
    have habs := Complex.abs_re_le_norm (starRingEnd ℂ (x 0) * M 0 1 * x 1)
    rw [norm_mul, norm_mul, Complex.norm_conj] at habs
    linarith [(abs_le.mp habs).1]
  have hsqrt : Real.sqrt ((M 0 0).re * (M 1 1).re) =
      Real.sqrt (M 0 0).re * Real.sqrt (M 1 1).re := Real.sqrt_mul h00 _
  have hmul : ‖x 0‖ * ‖M 0 1‖ * ‖x 1‖ ≤
      (Real.sqrt (M 0 0).re * ‖x 0‖) * (Real.sqrt (M 1 1).re * ‖x 1‖) := by
    calc ‖x 0‖ * ‖M 0 1‖ * ‖x 1‖
        = ‖M 0 1‖ * (‖x 0‖ * ‖x 1‖) := by ring
      _ ≤ (Real.sqrt (M 0 0).re * Real.sqrt (M 1 1).re) * (‖x 0‖ * ‖x 1‖) := by
          rw [← hsqrt]
          exact mul_le_mul_of_nonneg_right hle_norm (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (Real.sqrt (M 0 0).re * ‖x 0‖) * (Real.sqrt (M 1 1).re * ‖x 1‖) := by ring
  nlinarith [sq_nonneg (Real.sqrt (M 0 0).re * ‖x 0‖ - Real.sqrt (M 1 1).re * ‖x 1‖),
    Real.mul_self_sqrt h00, Real.mul_self_sqrt h11]

private lemma isHermitian_pickMatrix {ι : Type*} {K : Matrix ι ι ℂ}
    (hK : K.IsHermitian) (w : ι → ℂ) :
    (Matrix.of fun i j ↦ (1 - w i * starRingEnd ℂ (w j)) * K i j).IsHermitian := by
  ext i j
  have hKji : starRingEnd ℂ (K j i) = K i j := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hK i) j
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, starRingEnd_apply]
  rw [star_mul, star_sub, star_one, star_mul, star_star]
  change starRingEnd ℂ (K j i) * (1 - w i * starRingEnd ℂ (w j)) =
    (1 - w i * starRingEnd ℂ (w j)) * K i j
  rw [hKji, mul_comm]

/-- Exact `2 × 2` characterization of `PaperLib.Complex.kernelPickBody` for a normalized positive
definite kernel with `K 0 0 = 1`, `K 1 1 = 1`, and `K 0 1 ≠ 0`. -/
theorem kernelPickBody_pair_iff {K : Matrix (Fin 2) (Fin 2) ℂ} (hK : K.PosDef)
    (hK00 : K 0 0 = 1) (hK11 : K 1 1 = 1) (hK01 : K 0 1 ≠ 0) (w : Fin 2 → ℂ) :
    w ∈ kernelPickBody K ↔
      (‖w 0‖ = 1 ∧ w 1 = w 0) ∨
        (w 0 ∈ Metric.ball (0 : ℂ) 1 ∧ w 1 ∈ Metric.ball (0 : ℂ) 1 ∧
          ‖K 0 1‖ ≤ Real.sqrt (1 - TauCeti.pseudoHyperbolicExpr (w 0) (w 1) ^ 2)) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ (1 - w i * starRingEnd ℂ (w j)) * K i j
  have hM_herm : M.IsHermitian := isHermitian_pickMatrix hK.isHermitian w
  have h00c : M 0 0 = ((1 - ‖w 0‖ ^ 2 : ℝ) : ℂ) := by
    simp only [M, Matrix.of_apply, hK00, mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  have h11c : M 1 1 = ((1 - ‖w 1‖ ^ 2 : ℝ) : ℂ) := by
    simp only [M, Matrix.of_apply, hK11, mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  have hM00 : (M 0 0).re = 1 - ‖w 0‖ ^ 2 := by rw [h00c, Complex.ofReal_re]
  have hM11 : (M 1 1).re = 1 - ‖w 1‖ ^ 2 := by rw [h11c, Complex.ofReal_re]
  have hM10 : M 1 0 = starRingEnd ℂ (M 0 1) := by
    simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hM_herm 1) 0).symm
  have hMdet : (M.det).re = (1 - ‖w 0‖ ^ 2) * (1 - ‖w 1‖ ^ 2) -
      ‖1 - starRingEnd ℂ (w 1) * w 0‖ ^ 2 * ‖K 0 1‖ ^ 2 := by
    rw [Matrix.det_fin_two, hM10, Complex.mul_conj, Complex.normSq_eq_norm_sq, h00c, h11c]
    simp only [M, Matrix.of_apply, Complex.sub_re, ← Complex.ofReal_mul,
      Complex.ofReal_re, norm_mul, mul_pow, mul_comm (w 0)]
  rw [mem_kernelPickBody_iff]
  change M.PosSemidef ↔ _
  rw [posSemidef_fin2_iff hM_herm, hM00, hM11, hMdet]
  have hK_pos : 0 < ‖K 0 1‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hK01)
  constructor
  · rintro ⟨h0, h1, hdet⟩
    have hw0_le : ‖w 0‖ ≤ 1 := by nlinarith [norm_nonneg (w 0)]
    have hw1_le : ‖w 1‖ ≤ 1 := by nlinarith [norm_nonneg (w 1)]
    rcases hw0_le.eq_or_lt with hw0_eq | hw0_lt <;> rcases hw1_le.eq_or_lt with hw1_eq | hw1_lt
    · have hzero : ‖1 - starRingEnd ℂ (w 1) * w 0‖ ^ 2 * ‖K 0 1‖ ^ 2 ≤ 0 := by
        nlinarith [hw0_eq, hw1_eq]
      have hden0 : 1 - starRingEnd ℂ (w 1) * w 0 = 0 := by
        rw [← norm_eq_zero, ← sq_eq_zero_iff]
        exact le_antisymm (nonpos_of_mul_nonpos_left hzero hK_pos) (sq_nonneg _)
      have hdiff : ‖w 0 - w 1‖ ^ 2 = 0 := by
        have := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub (w 0) (w 1)
        rw [hden0, norm_zero, zero_pow two_ne_zero, hw0_eq, hw1_eq] at this
        linarith [sq_nonneg ‖w 0 - w 1‖]
      exact Or.inl ⟨hw0_eq, (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))).symm⟩
    · have hzero : ‖1 - starRingEnd ℂ (w 1) * w 0‖ ^ 2 * ‖K 0 1‖ ^ 2 ≤ 0 := by nlinarith [hw0_eq]
      have hden0 : 1 - starRingEnd ℂ (w 1) * w 0 = 0 := by
        rw [← norm_eq_zero, ← sq_eq_zero_iff]
        exact le_antisymm (nonpos_of_mul_nonpos_left hzero hK_pos) (sq_nonneg _)
      exact (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        hw0_le hw1_lt hden0).elim
    · have hzero : ‖1 - starRingEnd ℂ (w 1) * w 0‖ ^ 2 * ‖K 0 1‖ ^ 2 ≤ 0 := by nlinarith [hw1_eq]
      have hden0 : 1 - starRingEnd ℂ (w 1) * w 0 = 0 := by
        rw [← norm_eq_zero, ← sq_eq_zero_iff]
        exact le_antisymm (nonpos_of_mul_nonpos_left hzero hK_pos) (sq_nonneg _)
      have hden0' : 1 - starRingEnd ℂ (w 0) * w 1 = 0 := by
        simpa [mul_comm] using congrArg (starRingEnd ℂ) hden0
      exact (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        hw1_le hw0_lt hden0').elim
    · refine Or.inr ⟨mem_ball_zero_iff.mpr hw0_lt, mem_ball_zero_iff.mpr hw1_lt, ?_⟩
      have hden_pos : 0 < ‖1 - starRingEnd ℂ (w 1) * w 0‖ ^ 2 :=
        sq_pos_of_pos (TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
          hw0_lt.le hw1_lt)
      refine Real.le_sqrt_of_sq_le ?_
      rw [one_sub_pseudoHyperbolicExpr_sq (mem_ball_zero_iff.mpr hw1_lt)
        (mem_ball_zero_iff.mpr hw0_lt), le_div_iff₀ hden_pos]
      linarith
  · rintro (⟨hw0_eq, hw1_eq⟩ | ⟨hw0, hw1, hle⟩)
    · rw [hw1_eq]
      have hden0 : 1 - starRingEnd ℂ (w 0) * w 0 = 0 := by rw [Complex.conj_mul', hw0_eq]; norm_num
      simp [hw0_eq, hden0]
    · have hw0_lt : ‖w 0‖ < 1 := mem_ball_zero_iff.mp hw0
      have hw1_lt : ‖w 1‖ < 1 := mem_ball_zero_iff.mp hw1
      have hden_pos : 0 < ‖1 - starRingEnd ℂ (w 1) * w 0‖ ^ 2 :=
        sq_pos_of_pos (TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
          hw0_lt.le hw1_lt)
      have hnonneg_ph : 0 ≤ 1 - TauCeti.pseudoHyperbolicExpr (w 0) (w 1) ^ 2 := by
        have hlt := TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hw0 hw1
        nlinarith [TauCeti.pseudoHyperbolicExpr_nonneg (w 0) (w 1)]
      have hsq : ‖K 0 1‖ ^ 2 ≤ 1 - TauCeti.pseudoHyperbolicExpr (w 0) (w 1) ^ 2 := by
        have := mul_self_le_mul_self (norm_nonneg _) hle
        rwa [← sq, Real.mul_self_sqrt hnonneg_ph] at this
      rw [one_sub_pseudoHyperbolicExpr_sq hw1 hw0, le_div_iff₀ hden_pos] at hsq
      exact ⟨by nlinarith [norm_nonneg (w 0)], by nlinarith [norm_nonneg (w 1)], by linarith⟩

/-- Type synonym for `ι → ℂ` equipped with the finite-dimensional Hilbert space structure induced
by a positive definite matrix `K` (`⟪x, y⟫ = xᴴ K y`), preventing instance collision with the
product sup-norm `Pi.normedAddCommGroup`. -/
@[expose] def KernelSpace {ι : Type*} {K : Matrix ι ι ℂ} (_hK : K.PosDef) : Type _ :=
  ι → ℂ

/-- Normed additive commutative group structure on `PaperLib.Complex.KernelSpace hK` induced by
`K`. -/
noncomputable instance instNormedAddCommGroupKernelSpace {ι : Type*} [Fintype ι]
    {K : Matrix ι ι ℂ} (hK : K.PosDef) : NormedAddCommGroup (KernelSpace hK) :=
  K.toNormedAddCommGroup hK

/-- Complex Hilbert space inner product structure on `PaperLib.Complex.KernelSpace hK` induced by
`K`. -/
noncomputable instance instInnerProductSpaceKernelSpace {ι : Type*} [Fintype ι]
    {K : Matrix ι ι ℂ} (hK : K.PosDef) : InnerProductSpace ℂ (KernelSpace hK) :=
  K.toInnerProductSpace hK.posSemidef

/-- Finite dimensionality of `PaperLib.Complex.KernelSpace hK` over `ℂ`. -/
instance instFiniteDimensionalKernelSpace {ι : Type*} [Fintype ι]
    {K : Matrix ι ι ℂ} (hK : K.PosDef) : FiniteDimensional ℂ (KernelSpace hK) := by
  change FiniteDimensional ℂ (ι → ℂ); infer_instance

/-- Extensionality for `PaperLib.Complex.KernelSpace hK`. -/
@[ext]
lemma KernelSpace.ext {ι : Type*} {K : Matrix ι ι ℂ} {hK : K.PosDef}
    {x y : KernelSpace hK} (h : ∀ i, x i = y i) : x = y := funext h

/-- The Hilbert-space multiplier operator `T_w : KernelSpace hK →L[ℂ] KernelSpace hK` given by
`x ↦ (fun i ↦ conj (w i) * x i)` on `(ι → ℂ)` equipped with the positive definite inner product
induced by `K`. -/
noncomputable def kernelOperator {ι : Type*} [Fintype ι] {K : Matrix ι ι ℂ} (hK : K.PosDef)
    (w : ι → ℂ) : KernelSpace hK →L[ℂ] KernelSpace hK :=
  let L : KernelSpace hK →ₗ[ℂ] KernelSpace hK :=
    { toFun := fun x i ↦ starRingEnd ℂ (w i) * x i
      map_add' := fun x y ↦ funext fun i ↦ mul_add _ _ _
      map_smul' := fun c x ↦ funext fun i ↦ by
        change starRingEnd ℂ (w i) * (c * x i) = c * (starRingEnd ℂ (w i) * x i); ring }
  ⟨L, L.continuous_of_finiteDimensional⟩

/-- Pointwise evaluation of `PaperLib.Complex.kernelOperator`. -/
@[simp, grind =]
lemma kernelOperator_apply {ι : Type*} [Fintype ι] {K : Matrix ι ι ℂ} (hK : K.PosDef)
    (w : ι → ℂ) (x : KernelSpace hK) (i : ι) :
    kernelOperator hK w x i = starRingEnd ℂ (w i) * x i := by rfl

/-- `PaperLib.Complex.kernelOperator hK 0` is the zero operator. -/
@[simp]
lemma kernelOperator_zero {ι : Type*} [Fintype ι] {K : Matrix ι ι ℂ} (hK : K.PosDef) :
    kernelOperator hK 0 = 0 := by
  ext x i
  change starRingEnd ℂ (0 : ℂ) * x i = 0
  simp

/-- Additivity of `PaperLib.Complex.kernelOperator hK` in the multiplier tuple `w`. -/
lemma kernelOperator_add {ι : Type*} [Fintype ι] {K : Matrix ι ι ℂ} (hK : K.PosDef)
    (w₁ w₂ : ι → ℂ) :
    kernelOperator hK (w₁ + w₂) = kernelOperator hK w₁ + kernelOperator hK w₂ := by
  ext x i
  change starRingEnd ℂ (w₁ i + w₂ i) * x i =
    starRingEnd ℂ (w₁ i) * x i + starRingEnd ℂ (w₂ i) * x i
  rw [map_add, add_mul]

/-- Real scalar homogeneity of `PaperLib.Complex.kernelOperator hK` in the multiplier tuple `w`. -/
lemma kernelOperator_smul_real {ι : Type*} [Fintype ι] {K : Matrix ι ι ℂ} (hK : K.PosDef)
    (r : ℝ) (w : ι → ℂ) :
    kernelOperator hK (r • w) = r • kernelOperator hK w := by
  ext x i
  change starRingEnd ℂ ((r : ℂ) * w i) * x i = (r : ℂ) * (starRingEnd ℂ (w i) * x i)
  rw [map_mul, Complex.conj_ofReal, mul_assoc]

/-- The squared `KernelSpace hK`-norm equals `(star x ⬝ᵥ K *ᵥ x).re`. -/
theorem norm_sq_kernelSpace {ι : Type*} [Fintype ι] {K : Matrix ι ι ℂ} (hK : K.PosDef)
    (x : KernelSpace hK) : ‖x‖ ^ 2 = (star (x : ι → ℂ) ⬝ᵥ (K *ᵥ x)).re := by
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) x
  have hinner : (inner ℂ x x : ℂ) = star (x : ι → ℂ) ⬝ᵥ (K *ᵥ x) :=
    dotProduct_comm (K *ᵥ x) (star x)
  rw [hinner] at h; exact h.symm

/-- `PaperLib.Complex.kernelOperator hK w = 0` if and only if `w = 0`. -/
lemma kernelOperator_eq_zero_iff {ι : Type*} [Fintype ι] {K : Matrix ι ι ℂ} (hK : K.PosDef)
    (w : ι → ℂ) : kernelOperator hK w = 0 ↔ w = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun hw ↦ by subst hw; simp⟩
  let e : KernelSpace hK := fun _ ↦ 1
  have hi : kernelOperator hK w e i = (0 : KernelSpace hK →L[ℂ] KernelSpace hK) e i :=
    congr_fun (DFunLike.congr_fun h e) i
  have hi' : starRingEnd ℂ (w i) * 1 = 0 := hi
  rw [mul_one, map_eq_zero] at hi'
  exact hi'

/-- Membership in `PaperLib.Complex.kernelPickBody K` is equivalent to
`PaperLib.Complex.kernelOperator hK w` being a contraction in the `K`-Hilbert space operator
norm. -/
theorem mem_kernelPickBody_iff_opNorm_le_one {ι : Type*} [Fintype ι] {K : Matrix ι ι ℂ}
    (hK : K.PosDef) (w : ι → ℂ) :
    w ∈ kernelPickBody K ↔ ‖kernelOperator hK w‖ ≤ 1 := by
  let M : Matrix ι ι ℂ := Matrix.of fun i j ↦ (1 - w i * starRingEnd ℂ (w j)) * K i j
  have hM_herm : M.IsHermitian := isHermitian_pickMatrix hK.isHermitian w
  have hquad (x : KernelSpace hK) :
      star (x : ι → ℂ) ⬝ᵥ (M *ᵥ x) =
        star (x : ι → ℂ) ⬝ᵥ (K *ᵥ x) -
          star (kernelOperator hK w x : ι → ℂ) ⬝ᵥ (K *ᵥ kernelOperator hK w x) := by
    let xv : ι → ℂ := x
    let Txv : ι → ℂ := kernelOperator hK w x
    have hTxv (i : ι) : Txv i = starRingEnd ℂ (w i) * xv i := rfl
    have hterm (i j : ι) :
        starRingEnd ℂ (xv i) * ((1 - w i * starRingEnd ℂ (w j)) * K i j * xv j) =
          starRingEnd ℂ (xv i) * (K i j * xv j) -
            starRingEnd ℂ (Txv i) * (K i j * Txv j) := by
      rw [hTxv i, hTxv j, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
    change star xv ⬝ᵥ (M *ᵥ xv) = star xv ⬝ᵥ (K *ᵥ xv) - star Txv ⬝ᵥ (K *ᵥ Txv)
    simp only [dotProduct, Matrix.mulVec, M, Matrix.of_apply, Pi.star_apply, RCLike.star_def]
    simp_rw [Finset.mul_sum, hterm, Finset.sum_sub_distrib]
  have him_zero (x : KernelSpace hK) : (star (x : ι → ℂ) ⬝ᵥ (M *ᵥ x)).im = 0 :=
    Complex.conj_eq_iff_im.mp (hM_herm.star_dotProduct_mulVec_comm x x)
  rw [mem_kernelPickBody_iff]
  change M.PosSemidef ↔ ‖kernelOperator hK w‖ ≤ 1
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, ContinuousLinearMap.opNorm_le_iff zero_le_one]
  simp only [hM_herm, true_and]
  refine forall_congr' fun x ↦ ?_
  rw [Complex.nonneg_iff, him_zero x, hquad x, Complex.sub_re, one_mul,
    ← norm_sq_kernelSpace hK x, ← norm_sq_kernelSpace hK (kernelOperator hK w x)]
  simp only [and_true, sub_nonneg]
  exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)

/-- Continuity of the map `w ↦ ‖PaperLib.Complex.kernelOperator hK w‖` on `ι → ℂ`. -/
theorem continuous_opNorm_kernelOperator {ι : Type*} [Fintype ι] {K : Matrix ι ι ℂ}
    (hK : K.PosDef) : Continuous (fun w : ι → ℂ ↦ ‖kernelOperator hK w‖) := by
  let Φ : (ι → ℂ) →ₗ[ℝ] (KernelSpace hK →L[ℂ] KernelSpace hK) :=
    { toFun := kernelOperator hK
      map_add' := kernelOperator_add hK
      map_smul' := kernelOperator_smul_real hK }
  exact continuous_norm.comp Φ.continuous_of_finiteDimensional

/-- `PaperLib.Complex.kernelPickBody K` is convex over `ℝ` whenever `K` is positive semidefinite.
-/
theorem convex_kernelPickBody {ι : Type*} {K : Matrix ι ι ℂ} (hK : K.PosSemidef) :
    Convex ℝ (kernelPickBody K) := by
  rintro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [mem_kernelPickBody_iff] at hw₁ hw₂ ⊢
  let M₁ : Matrix ι ι ℂ := Matrix.of fun i j ↦ (1 - w₁ i * starRingEnd ℂ (w₁ j)) * K i j
  let M₂ : Matrix ι ι ℂ := Matrix.of fun i j ↦ (1 - w₂ i * starRingEnd ℂ (w₂ j)) * K i j
  let M₃ : Matrix ι ι ℂ := Matrix.vecMulVec (w₁ - w₂) (star (w₁ - w₂)) ⊙ K
  have hM₃ : M₃.PosSemidef := (Matrix.posSemidef_vecMulVec_self_star (w₁ - w₂)).hadamard hK
  have hsum : Matrix.of (fun i j ↦
        (1 - (a • w₁ + b • w₂) i * starRingEnd ℂ ((a • w₁ + b • w₂) j)) * K i j) =
      a • M₁ + b • M₂ + (a * b) • M₃ := by
    ext i j
    simp only [M₁, M₂, M₃, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.hadamard_apply, Matrix.vecMulVec_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Pi.star_apply, RCLike.star_def, Complex.real_smul, map_add, map_mul, Complex.conj_ofReal,
      map_sub]
    have hab_c : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    have ha_eq : (a : ℂ) = 1 - (b : ℂ) := eq_sub_of_add_eq hab_c
    push_cast; rw [ha_eq]; ring
  rw [hsum]
  exact ((hw₁.smul ha).add (hw₂.smul hb)).add (hM₃.smul (mul_nonneg ha hb))

/-- `PaperLib.Complex.kernelPickBody K` is balanced over `ℂ` whenever `K` is positive
semidefinite. -/
theorem balanced_kernelPickBody {ι : Type*} {K : Matrix ι ι ℂ} (hK : K.PosSemidef) :
    Balanced ℂ (kernelPickBody K) := by
  rintro c hc _ ⟨w, hw, rfl⟩
  rw [mem_kernelPickBody_iff] at hw ⊢
  let M : Matrix ι ι ℂ := Matrix.of fun i j ↦ (1 - w i * starRingEnd ℂ (w j)) * K i j
  have hsum : Matrix.of (fun i j ↦
        (1 - (c • w) i * starRingEnd ℂ ((c • w) j)) * K i j) =
      (1 - ‖c‖ ^ 2) • K + (‖c‖ ^ 2) • M := by
    ext i j
    simp only [M, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul, Complex.real_smul, map_mul]
    have hcc : c * starRingEnd ℂ c = (‖c‖ : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    push_cast
    linear_combination -w i * starRingEnd ℂ (w j) * K i j * hcc
  rw [hsum]
  have h1c : 0 ≤ 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  exact (hK.smul h1c).add (hw.smul (sq_nonneg ‖c‖))

/-- `PaperLib.Complex.kernelPickBody K` is closed for every matrix `K`. -/
theorem isClosed_kernelPickBody {ι : Type*} (K : Matrix ι ι ℂ) :
    IsClosed (kernelPickBody K) := by
  have hcont : Continuous fun w : ι → ℂ ↦
      Matrix.of fun i j ↦ (1 - w i * starRingEnd ℂ (w j)) * K i j :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_const.sub ((continuous_apply i).mul
        (Complex.continuous_conj.comp (continuous_apply j)))).mul continuous_const
  exact isClosed_setOfPred_posSemidef.preimage hcont

/-- `PaperLib.Complex.kernelPickBody K` is bounded whenever every diagonal entry of `K` has
positive real part. -/
theorem isBounded_kernelPickBody {ι : Type*} [Finite ι] {K : Matrix ι ι ℂ}
    (hK : ∀ i, 0 < (K i i).re) : Bornology.IsBounded (kernelPickBody K) := by
  have := Fintype.ofFinite ι
  exact isBounded_closedBall.subset fun _ hw ↦
    mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg zero_le_one).mpr
      (norm_le_one_of_mem_kernelPickBody hK hw))

/-- `PaperLib.Complex.kernelPickBody K` is compact whenever every diagonal entry of `K` has
positive real part. -/
theorem isCompact_kernelPickBody {ι : Type*} [Finite ι] {K : Matrix ι ι ℂ}
    (hK : ∀ i, 0 < (K i i).re) : IsCompact (kernelPickBody K) := by
  have := Fintype.ofFinite ι
  exact isCompact_iff_isClosed_bounded.mpr ⟨isClosed_kernelPickBody K, isBounded_kernelPickBody hK⟩

/-- Interior characterization of `PaperLib.Complex.kernelPickBody K` via strict contraction of
`PaperLib.Complex.kernelOperator`. -/
theorem mem_interior_kernelPickBody_iff_opNorm_lt_one {ι : Type*} [Fintype ι]
    {K : Matrix ι ι ℂ} (hK : K.PosDef) (w : ι → ℂ) :
    w ∈ interior (kernelPickBody K) ↔ ‖kernelOperator hK w‖ < 1 := by
  constructor
  · intro hw
    by_cases h0 : ‖kernelOperator hK w‖ = 0
    · linarith
    · have hpos : 0 < ‖kernelOperator hK w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hnhds : kernelPickBody K ∈ 𝓝 w := mem_interior_iff_mem_nhds.mp hw
      have hcont : Continuous (fun r : ℝ ↦ r • w) := continuous_id.smul continuous_const
      have h1w : (1 : ℝ) • w = w := one_smul ℝ w
      have hev : ∀ᶠ r : ℝ in 𝓝 1, r • w ∈ kernelPickBody K :=
        (hcont.tendsto 1).eventually (h1w.symm ▸ hnhds)
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
      let r : ℝ := 1 + δ / 2
      have hr_gt : 1 < r := by dsimp only [r]; linarith
      have hr_pos : 0 ≤ r := by linarith
      have hr_mem : r • w ∈ kernelPickBody K := hball (by
        rw [Real.dist_eq, show r - 1 = δ / 2 by ring, abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ)
      have hle : ‖kernelOperator hK (r • w)‖ ≤ 1 :=
        (mem_kernelPickBody_iff_opNorm_le_one hK (r • w)).mp hr_mem
      rw [kernelOperator_smul_real, norm_smul, Real.norm_of_nonneg hr_pos] at hle
      nlinarith
  · intro hlt
    have hopen : IsOpen {u : ι → ℂ | ‖kernelOperator hK u‖ < 1} :=
      isOpen_lt (continuous_opNorm_kernelOperator hK) continuous_const
    exact interior_maximal
      (fun u hu ↦ (mem_kernelPickBody_iff_opNorm_le_one hK u).mpr (LT.lt.le hu)) hopen hlt

/-- For positive definite `K`, the origin lies in the interior of
`PaperLib.Complex.kernelPickBody K`. -/
theorem zero_mem_interior_kernelPickBody {ι : Type*} [Finite ι]
    {K : Matrix ι ι ℂ} (hK : K.PosDef) :
    (0 : ι → ℂ) ∈ interior (kernelPickBody K) := by
  have := Fintype.ofFinite ι
  rw [mem_interior_kernelPickBody_iff_opNorm_lt_one hK, kernelOperator_zero, norm_zero]
  exact zero_lt_one

/-- Frontier characterization of `PaperLib.Complex.kernelPickBody K` via unit operator norm of
`PaperLib.Complex.kernelOperator`. -/
theorem mem_frontier_kernelPickBody_iff_opNorm_eq_one {ι : Type*} [Fintype ι]
    {K : Matrix ι ι ℂ} (hK : K.PosDef) (w : ι → ℂ) :
    w ∈ frontier (kernelPickBody K) ↔ ‖kernelOperator hK w‖ = 1 := by
  rw [frontier, (isClosed_kernelPickBody K).closure_eq, Set.mem_sdiff,
    mem_kernelPickBody_iff_opNorm_le_one hK, mem_interior_kernelPickBody_iff_opNorm_lt_one hK,
    not_lt]
  exact le_antisymm_iff.symm

/-- Radial characterization of the frontier of `PaperLib.Complex.kernelPickBody K`: for positive
definite `K`, a point `w` lies in `frontier (kernelPickBody K)` if and only if
`w ∈ kernelPickBody K` and no radial dilation `r • w` with `r > 1` remains in
`kernelPickBody K`. -/
theorem mem_frontier_kernelPickBody_iff_not_lt_one {ι : Type*} [Finite ι]
    {K : Matrix ι ι ℂ} (hK : K.PosDef) (w : ι → ℂ) :
    w ∈ frontier (kernelPickBody K) ↔
      w ∈ kernelPickBody K ∧ ¬ ∃ r : ℝ, 1 < r ∧ r • w ∈ kernelPickBody K := by
  have := Fintype.ofFinite ι
  rw [mem_frontier_kernelPickBody_iff_opNorm_eq_one hK, mem_kernelPickBody_iff_opNorm_le_one hK]
  constructor
  · intro heq
    refine ⟨heq.le, fun ⟨r, hr, hr_mem⟩ ↦ ?_⟩
    have hle : ‖kernelOperator hK (r • w)‖ ≤ 1 :=
      (mem_kernelPickBody_iff_opNorm_le_one hK (r • w)).mp hr_mem
    rw [kernelOperator_smul_real, norm_smul, Real.norm_of_nonneg (zero_le_one.trans hr.le),
      heq, mul_one] at hle
    linarith
  · rintro ⟨hle, hno⟩
    rcases hle.eq_or_lt with heq | hlt
    · exact heq
    · exfalso
      by_cases h0 : ‖kernelOperator hK w‖ = 0
      · refine hno ⟨2, one_lt_two, (mem_kernelPickBody_iff_opNorm_le_one hK _).mpr ?_⟩
        rw [kernelOperator_smul_real, norm_smul, h0, mul_zero]; exact zero_le_one
      · have hpos : 0 < ‖kernelOperator hK w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        refine hno ⟨‖kernelOperator hK w‖⁻¹, one_lt_inv₀ hpos |>.mpr hlt,
          (mem_kernelPickBody_iff_opNorm_le_one hK _).mpr ?_⟩
        rw [kernelOperator_smul_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne']

end KernelPickBody

end PaperLib.Complex
