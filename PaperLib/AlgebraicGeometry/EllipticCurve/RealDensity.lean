module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Topology
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Discriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.NagellLutz
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.TopologicalAddGroup
import TauCeti.AlgebraicGeometry.EllipticCurve.RealPeriod.OneRealRoot

/-!
# Hurwitz's Density Theorem for Real Elliptic Curves with One Real Root

For a real Weierstrass curve $W / \mathbb{R}$ with one real $2$-torsion root and a nonreal
conjugate pair,
$$
  \Psi_{2}^2(x) = 4 (x - e)\bigl((x - a)^2 + b^2\bigr) \qquad (b \ne 0),
$$
its real projective locus $W(\mathbb{R})$ is connected and homeomorphic to the unit circle
$\mathbb{R}/\mathbb{Z}$, and Hurwitz's theorem states that every point $P \in W(\mathbb{R})$ of
infinite order generates a dense cyclic subgroup. Equivalently, the abscissas of the positive
multiples $n P$ ($n \ge 1$) are dense in $(e, \infty)$.

The argument separates into two cleanly modular components:

1. **Topological density in groups homeomorphic to $\mathbb{R}/\mathbb{Z}$**
   (`PaperLib.AddCircle.exists_pos_nsmul_mem_image_Ioo_of_homeomorph`,
   `PaperLib.AddCircle.denseRange_pos_nsmul_of_homeomorph_unitAddCircle`,
   `PaperLib.AddCircle.denseRange_zsmul_of_homeomorph_unitAddCircle`): using compactness of
   $\mathbb{R}/\mathbb{Z}$ alone (without requiring additivity of the homeomorphism), differences of
   a convergent subsequence of $\{n P\}$ yield arbitrarily small positive multiples $T = d P \ne 0$,
   whose translation on $\mathbb{R}/\mathbb{Z}$ lifts continuously to a nowhere-vanishing
   $1$-periodic displacement $\delta : \mathbb{R} \to \mathbb{R}$ of constant sign and uniform
   magnitude bounds $0 < \eta \le |\delta(t)| < \min((b - a)/2, 1/4)$. Iterating
   $t_{k+1} = t_k + \delta(t_k)$ enters every non-empty open interval $(a, b) \pmod{1}$.
2. **Explicit real circle parameterization of $W(\mathbb{R})$**
   (`PaperLib.WeierstrassCurve.realParamVec`,
   `PaperLib.WeierstrassCurve.Projective.Point.oneRealRootHomeomorphUnitAddCircle`): setting
   $c = \sin(\pi t)$ and $\sigma = \cos(\pi t)$, the homogeneous triple
   $$
     [X(t) : Y(t) : Z(t)] =
       \bigl[c(e c^2 + \sigma^2) :
         \sigma\sqrt{((e - a)c^2 + \sigma^2)^2 + b^2 c^4} - \tfrac{1}{2}(a_1 X + a_3 Z) :
         c^3\bigr]
   $$
   is nonsingular, satisfies $v(t + 1) = -v(t)$, and descends to a continuous bijection from
   `UnitAddCircle` onto the compact Hausdorff projective point group $W(\mathbb{R})$, hence a
   homeomorphism.

Combining these two parts yields Hurwitz's density theorem on affine abscissas
(`PaperLib.WeierstrassCurve.Affine.exists_pos_nsmul_xCoord_mem_Ioo_of_one_real_root`,
`PaperLib.WeierstrassCurve.Affine.exists_zsmul_xCoord_mem_Ioo_of_one_real_root`), base-change
non-torsion transfer for curves over $\mathbb{Q}$
(`PaperLib.WeierstrassCurve.Affine.Point.not_isOfFinAddOrder_map`,
`PaperLib.WeierstrassCurve.Affine.exists_pos_nsmul_xCoord_mem_Ioo_of_rat_one_real_root`), and
concrete unconditional witnesses: a torsion sharpness counterexample on $y^2 = x^3 + x$ and
positive-rank abscissa density for $(13, 46)$ on $y^2 = x^3 - 81$.

## Main declarations

* `PaperLib.AddCircle.exists_pos_nsmul_mem_image_Ioo_of_homeomorph`: positive-multiple density in
  open arc intervals for any topological abelian group homeomorphic to `UnitAddCircle`.
* `PaperLib.AddCircle.denseRange_pos_nsmul_of_homeomorph_unitAddCircle`: density of
  `{n • P | n > 0}`.
* `PaperLib.AddCircle.denseRange_zsmul_of_homeomorph_unitAddCircle`: density of
  `{n • P | n ∈ ℤ}`.
* `PaperLib.WeierstrassCurve.realParamVec`: the explicit homogeneous curve parameterization on
  $\mathbb{R}$.
* `PaperLib.WeierstrassCurve.realParamVec_add_one`,
  `PaperLib.WeierstrassCurve.realParamVec_nonsingular`: antiperiodicity and nonsingularity of
  `PaperLib.WeierstrassCurve.realParamVec`.
* `PaperLib.WeierstrassCurve.Projective.Point.oneRealRootHomeomorphUnitAddCircle`: the
  homeomorphism `UnitAddCircle ≃ₜ W.toProjective.Point` in the one-real-root case.
* `PaperLib.WeierstrassCurve.Projective.Point.denseRange_pos_nsmul_of_one_real_root`,
  `PaperLib.WeierstrassCurve.Projective.Point.denseRange_zsmul_of_one_real_root`: topological
  density of `{n • P | n > 0}` and `{n • P | n ∈ ℤ}` in `W.toProjective.Point`.
* `PaperLib.WeierstrassCurve.Affine.exists_pos_nsmul_xCoord_mem_Ioo_of_one_real_root`: Hurwitz's
  density theorem for positive multiples on one-real-root curves over $\mathbb{R}$.
* `PaperLib.WeierstrassCurve.Affine.exists_zsmul_xCoord_mem_Ioo_of_one_real_root`:
  integer-multiple variant.
* `PaperLib.WeierstrassCurve.Affine.Point.not_isOfFinAddOrder_map`,
  `PaperLib.WeierstrassCurve.Affine.Point.not_isOfFinAddOrder_map_rat_real`,
  `PaperLib.WeierstrassCurve.Affine.exists_pos_nsmul_xCoord_mem_Ioo_of_rat_one_real_root`: transfer
  of infinite order and abscissa density from $\mathbb{Q}$ to $\mathbb{R}$.
* `PaperLib.WeierstrassCurve.Affine.shortCurve_one_zero_torsion_not_dense`: torsion sharpness
  witness on $y^2 = x^3 + x$.
* `PaperLib.WeierstrassCurve.Affine.shortCurve_zero_neg81_Ψ₂Sq_eval`,
  `PaperLib.WeierstrassCurve.Affine.exists_pos_nsmul_xCoord_mem_Ioo_curveX3Sub81`: explicit
  one-real-root factorization and rational-point density witness on $y^2 = x^3 - 81$.
-/

public section

open Filter Set Topology

namespace PaperLib.AddCircle

private theorem norm_neg_half_unitAddCircle :
    ‖((-1 / 2 : ℝ) : UnitAddCircle)‖ = 1 / 2 := by
  have hle : |(-1 / 2 : ℝ)| ≤ |(1 : ℝ)| / 2 := by norm_num
  rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr hle]
  norm_num

private theorem abs_coe_equivIco_eq_norm (u : UnitAddCircle) :
    |(AddCircle.equivIco (1 : ℝ) (-1 / 2) u : ℝ)| = ‖u‖ := by
  have hmem := (AddCircle.equivIco (1 : ℝ) (-1 / 2) u).2
  have habs : |(AddCircle.equivIco (1 : ℝ) (-1 / 2) u : ℝ)| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_of_pos zero_lt_one, abs_le]
    constructor <;> linarith [hmem.1, hmem.2]
  rw [← (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr habs, AddCircle.coe_equivIco]

private theorem exists_small_translate_of_homeomorph
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    (h : UnitAddCircle ≃ₜ G) {P : G} (hP : ¬ IsOfFinAddOrder P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, 0 < d ∧ d • P ≠ 0 ∧
      ∀ Q : G, dist (h.symm (Q + d • P)) (h.symm Q) < ε := by
  have : CompactSpace G := h.compactSpace
  let x : ℕ → UnitAddCircle := fun n ↦ h.symm (n • P)
  obtain ⟨L, -, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_univ.tendsto_subseq (fun n ↦ mem_univ (x n))
  have hlimG : Tendsto (fun k ↦ (φ k) • P) atTop (𝓝 (h L)) := by
    have hcomp : (fun k ↦ (φ k) • P) = h ∘ x ∘ φ := by
      ext k
      simp [x]
    rw [hcomp]
    exact (h.continuous.tendsto L).comp hφ_lim
  have hlim_succ : Tendsto (fun k ↦ (φ (k + 1)) • P) atTop (𝓝 (h L)) :=
    hlimG.comp (tendsto_add_atTop_nat 1)
  have hT_lim : Tendsto (fun k ↦ (φ (k + 1) - φ k) • P) atTop (𝓝 0) := by
    have heq : (fun k ↦ (φ (k + 1) - φ k) • P) =
        fun k ↦ (φ (k + 1)) • P - (φ k) • P := by
      ext k
      have hle : φ k ≤ φ (k + 1) := (hφ_mono (Nat.lt_succ_self k)).le
      conv_rhs => rw [← Nat.sub_add_cancel hle, add_nsmul, add_sub_cancel_right]
    rw [heq, ← sub_self (h L)]
    exact hlim_succ.sub hlimG
  have hF_cont : Continuous fun p : G × G ↦ dist (h.symm (p.1 + p.2)) (h.symm p.1) :=
    continuous_dist.comp
      ((h.symm.continuous.comp continuous_add).prodMk (h.symm.continuous.comp continuous_fst))
  have hQ_nhds : ∀ Q : G, ∃ U V : Set G, IsOpen U ∧ Q ∈ U ∧ IsOpen V ∧ (0 : G) ∈ V ∧
      ∀ q ∈ U, ∀ t ∈ V, dist (h.symm (q + t)) (h.symm q) < ε := by
    intro Q
    have hAt : ContinuousAt (fun p : G × G ↦ dist (h.symm (p.1 + p.2)) (h.symm p.1)) (Q, 0) :=
      hF_cont.continuousAt
    have hmem : (fun p : G × G ↦ dist (h.symm (p.1 + p.2)) (h.symm p.1)) ⁻¹' Iio ε ∈
        𝓝 (Q, (0 : G)) :=
      hAt.preimage_mem_nhds (Iio_mem_nhds (by simpa using hε))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    obtain ⟨U₀, hU₀, V₀, hV₀, hUV₀⟩ := hmem
    obtain ⟨U, hU_sub, hU_open, hQU⟩ := mem_nhds_iff.mp hU₀
    obtain ⟨V, hV_sub, hV_open, h0V⟩ := mem_nhds_iff.mp hV₀
    refine ⟨U, V, hU_open, hQU, hV_open, h0V, fun q hq t ht ↦ ?_⟩
    have hmem_pt : (q, t) ∈ (fun p : G × G ↦ dist (h.symm (p.1 + p.2)) (h.symm p.1)) ⁻¹' Iio ε :=
      hUV₀ (Set.mk_mem_prod (hU_sub hq) (hV_sub ht))
    simpa only [Set.mem_preimage, Set.mem_Iio] using hmem_pt
  choose U V hU_open hQU hV_open h0V hUV using hQ_nhds
  obtain ⟨s, hs⟩ :=
    isCompact_univ.elim_finite_subcover U hU_open (fun Q _ ↦ mem_iUnion.mpr ⟨Q, hQU Q⟩)
  let V₀ : Set G := ⋂ Q ∈ s, V Q
  have hV₀_nhds : V₀ ∈ 𝓝 (0 : G) :=
    (biInter_finset_mem s).mpr fun Q _ ↦ (hV_open Q).mem_nhds (h0V Q)
  obtain ⟨k, hk⟩ := (hT_lim.eventually_mem hV₀_nhds).exists
  refine ⟨φ (k + 1) - φ k, Nat.sub_pos_of_lt (hφ_mono (Nat.lt_succ_self k)), ?_, fun Q ↦ ?_⟩
  · intro hd0
    exact hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨φ (k + 1) - φ k, Nat.sub_pos_of_lt (hφ_mono (Nat.lt_succ_self k)), hd0⟩)
  · obtain ⟨Q₀, hQ₀s, hQQ₀⟩ := mem_iUnion₂.mp (hs (mem_univ Q))
    exact hUV Q₀ Q hQQ₀ _ (mem_iInter₂.mp hk Q₀ hQ₀s)

private theorem continuous_and_bounds_of_shift
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    (h : UnitAddCircle ≃ₜ G) {T : G} (hT : T ≠ 0) {ε : ℝ}
    (hε_le : ε ≤ 1 / 4) (hdist : ∀ Q : G, dist (h.symm (Q + T)) (h.symm Q) < ε) :
    let δ₀ : UnitAddCircle → ℝ :=
      fun u ↦ (AddCircle.equivIco (1 : ℝ) (-1 / 2) (h.symm (h u + T) - u) : ℝ)
    Continuous δ₀ ∧ (∀ u, (δ₀ u : UnitAddCircle) = h.symm (h u + T) - u) ∧
      (∀ u, |δ₀ u| < ε) ∧ (∀ u, δ₀ u ≠ 0) := by
  let Δ : UnitAddCircle → UnitAddCircle := fun u ↦ h.symm (h u + T) - u
  have hΔ_cont : Continuous Δ :=
    (h.symm.continuous.comp (h.continuous.add continuous_const)).sub continuous_id
  have hΔ_norm : ∀ u, ‖Δ u‖ < ε := fun u ↦ by
    simpa only [Δ, dist_eq_norm, h.symm_apply_apply] using hdist (h u)
  have hΔ_ne_zero : ∀ u, Δ u ≠ 0 := fun u hu ↦ by
    have h1 : h.symm (h u + T) = u := sub_eq_zero.mp hu
    have h2 : h u + T = h u := by
      have := congrArg h h1
      simpa only [h.apply_symm_apply] using this
    exact hT (add_eq_left.mp h2)
  have hΔ_ne_half : ∀ u, Δ u ≠ ((-1 / 2 : ℝ) : UnitAddCircle) := fun u hu ↦ by
    have hnorm := hΔ_norm u
    rw [hu, norm_neg_half_unitAddCircle] at hnorm
    linarith
  let δ₀ : UnitAddCircle → ℝ := fun u ↦ (AddCircle.equivIco (1 : ℝ) (-1 / 2) (Δ u) : ℝ)
  have hδ₀_cont : Continuous δ₀ := by
    rw [continuous_iff_continuousAt]
    intro u
    exact continuousAt_subtype_val.comp
      ((AddCircle.continuousAt_equivIco (1 : ℝ) (-1 / 2) (hΔ_ne_half u)).comp hΔ_cont.continuousAt)
  have hδ₀_coe : ∀ u, (δ₀ u : UnitAddCircle) = Δ u :=
    fun u ↦ AddCircle.coe_equivIco
  have hδ₀_abs : ∀ u, |δ₀ u| < ε := fun u ↦ by
    rw [abs_coe_equivIco_eq_norm (Δ u)]
    exact hΔ_norm u
  have hδ₀_ne : ∀ u, δ₀ u ≠ 0 := fun u h0 ↦
    hΔ_ne_zero u (by rw [← hδ₀_coe u, h0, AddCircle.coe_zero])
  exact ⟨hδ₀_cont, hδ₀_coe, hδ₀_abs, hδ₀_ne⟩

private noncomputable def stepSeq (δ : ℝ → ℝ) (t₀ : ℝ) : ℕ → ℝ
  | 0 => t₀
  | k + 1 => stepSeq δ t₀ k + δ (stepSeq δ t₀ k)

private theorem iterate_hit_interval_pos {δ : ℝ → ℝ} {t₀ η M a b : ℝ}
    (hη : 0 < η) (hstep : ∀ t, η ≤ δ t ∧ δ t < M) (hM : M < b - a) :
    ∃ k : ℕ, 0 < k ∧ ∃ n : ℤ,
      stepSeq δ t₀ k ∈ Set.Ioo (a + n) (b + n) := by
  have hgrow : ∀ k : ℕ, stepSeq δ t₀ 0 + (k : ℝ) * η ≤ stepSeq δ t₀ k := by
    intro k
    induction k with
    | zero => simp [stepSeq]
    | succ k ih =>
      change stepSeq δ t₀ 0 + ((k + 1 : ℕ) : ℝ) * η ≤
        stepSeq δ t₀ k + δ (stepSeq δ t₀ k)
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith [(hstep (stepSeq δ t₀ k)).1]
  obtain ⟨n, hn⟩ := exists_int_gt (stepSeq δ t₀ 1 - a)
  have hseq1 : stepSeq δ t₀ 1 < a + n := by linarith
  have hseq0 : stepSeq δ t₀ 0 < a + n := by
    have h01 : stepSeq δ t₀ 0 < stepSeq δ t₀ 1 := by
      change stepSeq δ t₀ 0 < stepSeq δ t₀ 0 + δ (stepSeq δ t₀ 0)
      linarith [(hstep (stepSeq δ t₀ 0)).1]
    linarith
  have hex : ∃ k : ℕ, a + n < stepSeq δ t₀ k := by
    obtain ⟨K, hK⟩ := exists_nat_gt ((a + n - stepSeq δ t₀ 0) / η)
    refine ⟨K, ?_⟩
    have hmul : a + n - stepSeq δ t₀ 0 < (K : ℝ) * η := (div_lt_iff₀ hη).mp hK
    linarith [hgrow K]
  classical
  let k := Nat.find hex
  have hk_spec : a + n < stepSeq δ t₀ k := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := Nat.eq_zero_of_not_pos hk0
    rw [hk_eq] at hk_spec
    linarith
  have hk_ge_one : 1 ≤ k := hk_pos
  have hk_pred : stepSeq δ t₀ (k - 1) ≤ a + n := by
    by_contra hgt
    push Not at hgt
    exact Nat.find_min hex (Nat.sub_lt hk_pos Nat.zero_lt_one) hgt
  refine ⟨k, hk_pos, n, hk_spec, ?_⟩
  have hrec : stepSeq δ t₀ k = stepSeq δ t₀ (k - 1) + δ (stepSeq δ t₀ (k - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk_ge_one]
    rfl
  rw [hrec]
  linarith [(hstep (stepSeq δ t₀ (k - 1))).2]

private theorem iterate_hit_interval_neg {δ : ℝ → ℝ} {t₀ η M a b : ℝ}
    (hη : 0 < η) (hstep : ∀ t, -M < δ t ∧ δ t ≤ -η) (hM : M < b - a) :
    ∃ k : ℕ, 0 < k ∧ ∃ n : ℤ,
      stepSeq δ t₀ k ∈ Set.Ioo (a + n) (b + n) := by
  let δ' : ℝ → ℝ := fun t ↦ -δ (-t)
  have hstep' : ∀ t, η ≤ δ' t ∧ δ' t < M := fun t ↦ by
    have h := hstep (-t)
    exact ⟨by dsimp only [δ']; linarith, by dsimp only [δ']; linarith⟩
  obtain ⟨k, hk, m, hm⟩ :=
    iterate_hit_interval_pos (δ := δ') (t₀ := -t₀) (a := -b) (b := -a) hη hstep' (by linarith)
  have heq : ∀ j : ℕ, stepSeq δ' (-t₀) j = -stepSeq δ t₀ j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      change stepSeq δ' (-t₀) j + δ' (stepSeq δ' (-t₀) j) =
        -(stepSeq δ t₀ j + δ (stepSeq δ t₀ j))
      rw [ih]
      simp only [δ', neg_neg]
      ring
  rw [heq k] at hm
  refine ⟨k, hk, -m, ?_⟩
  simp only [Set.mem_Ioo, Int.cast_neg] at hm ⊢
  exact ⟨by linarith [hm.2], by linarith [hm.1]⟩

/-- **Hurwitz-style cyclic density in topological groups homeomorphic to `UnitAddCircle`.**
Given any topological abelian group `G` admitting a homeomorphism `h : UnitAddCircle ≃ₜ G`,
an element `P : G` of infinite additive order, and real numbers `a < b`, some positive natural
multiple `m • P` lies in `h '' ((↑) '' Set.Ioo a b)`. -/
theorem exists_pos_nsmul_mem_image_Ioo_of_homeomorph
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    (h : UnitAddCircle ≃ₜ G) {P : G} (hP : ¬ IsOfFinAddOrder P)
    {a b : ℝ} (hab : a < b) :
    ∃ m : ℕ, 0 < m ∧ ∃ t ∈ Set.Ioo a b, h (t : UnitAddCircle) = m • P := by
  let ε : ℝ := min ((b - a) / 2) (1 / 4)
  have hε_pos : 0 < ε := lt_min (half_pos (sub_pos.mpr hab)) (by norm_num)
  have hε_le_quarter : ε ≤ 1 / 4 := min_le_right _ _
  have hε_lt_ba : ε < b - a := (min_le_left _ _).trans_lt (half_lt_self (sub_pos.mpr hab))
  obtain ⟨d, hd_pos, hT_ne, hdist⟩ := exists_small_translate_of_homeomorph h hP hε_pos
  let T : G := d • P
  obtain ⟨hδ₀_cont, hδ₀_coe, hδ₀_abs, hδ₀_ne⟩ :=
    continuous_and_bounds_of_shift h hT_ne hε_le_quarter hdist
  let δ₀ : UnitAddCircle → ℝ :=
    fun u ↦ (AddCircle.equivIco (1 : ℝ) (-1 / 2) (h.symm (h u + T) - u) : ℝ)
  let δ : ℝ → ℝ := fun t ↦ δ₀ (t : UnitAddCircle)
  have hδ_cont : Continuous δ := hδ₀_cont.comp (AddCircle.continuous_mk' (1 : ℝ))
  have hδ_sign : (∀ t, 0 < δ t) ∨ (∀ t, δ t < 0) := by
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩ := hnot
    have ht₁' : δ t₁ < 0 := lt_of_le_of_ne ht₁ (hδ₀_ne _)
    have ht₂' : 0 < δ t₂ := lt_of_le_of_ne ht₂ (Ne.symm (hδ₀_ne _))
    have hmem : (0 : ℝ) ∈ Set.range δ :=
      intermediate_value_univ t₁ t₂ hδ_cont ⟨ht₁'.le, ht₂'.le⟩
    obtain ⟨t₀, ht₀⟩ := hmem
    exact hδ₀_ne (t₀ : UnitAddCircle) ht₀
  obtain ⟨u_min, -, hu_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_abs.comp hδ₀_cont).continuousOn
  let η : ℝ := |δ₀ u_min|
  have hη_pos : 0 < η := abs_pos.mpr (hδ₀_ne u_min)
  have hη_le : ∀ t : ℝ, η ≤ |δ t| := fun t ↦ hu_min (mem_univ (t : UnitAddCircle))
  have hδ_lt : ∀ t : ℝ, |δ t| < ε := fun t ↦ hδ₀_abs (t : UnitAddCircle)
  obtain ⟨t₀, ht₀_coe⟩ := QuotientAddGroup.mk_surjective (h.symm 0)
  have ht₀ : h (t₀ : UnitAddCircle) = 0 := by
    rw [ht₀_coe, h.apply_symm_apply]
  have hseq_eval : ∀ k : ℕ, h ((stepSeq δ t₀ k : ℝ) : UnitAddCircle) = (k * d) • P := by
    intro k
    induction k with
    | zero => simpa [stepSeq] using ht₀
    | succ k ih =>
      have hrec : stepSeq δ t₀ (k + 1) = stepSeq δ t₀ k + δ (stepSeq δ t₀ k) := rfl
      rw [hrec, AddCircle.coe_add]
      have hcoe : (δ (stepSeq δ t₀ k) : UnitAddCircle) =
          h.symm (h (stepSeq δ t₀ k : UnitAddCircle) + T) - (stepSeq δ t₀ k : UnitAddCircle) :=
        hδ₀_coe (stepSeq δ t₀ k : UnitAddCircle)
      rw [hcoe, add_sub_cancel, h.apply_symm_apply, ih, add_mul, one_mul, add_nsmul]
  rcases hδ_sign with hpos | hneg
  · have hstep : ∀ t, η ≤ δ t ∧ δ t < ε := fun t ↦ by
      have ht := hpos t
      exact ⟨(abs_of_pos ht).symm ▸ hη_le t, (abs_of_pos ht).symm ▸ hδ_lt t⟩
    obtain ⟨k, hk_pos, n, hmem⟩ := iterate_hit_interval_pos (t₀ := t₀) hη_pos hstep hε_lt_ba
    refine ⟨k * d, Nat.mul_pos hk_pos hd_pos, stepSeq δ t₀ k - n, ?_, ?_⟩
    · simp only [Set.mem_Ioo] at hmem ⊢
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    · have hsub : ((stepSeq δ t₀ k - (n : ℝ) : ℝ) : UnitAddCircle) =
          (stepSeq δ t₀ k : UnitAddCircle) := by
        rw [AddCircle.coe_sub, ← mul_one (n : ℝ), ← zsmul_eq_mul, AddCircle.coe_zsmul,
          AddCircle.coe_period, smul_zero, sub_zero]
      rw [hsub, hseq_eval k]
  · have hstep : ∀ t, -ε < δ t ∧ δ t ≤ -η := fun t ↦ by
      have ht := hneg t
      have ha : |δ t| = -δ t := abs_of_neg ht
      exact ⟨by linarith [hδ_lt t, ha], by linarith [hη_le t, ha]⟩
    obtain ⟨k, hk_pos, n, hmem⟩ := iterate_hit_interval_neg (t₀ := t₀) hη_pos hstep hε_lt_ba
    refine ⟨k * d, Nat.mul_pos hk_pos hd_pos, stepSeq δ t₀ k - n, ?_, ?_⟩
    · simp only [Set.mem_Ioo] at hmem ⊢
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    · have hsub : ((stepSeq δ t₀ k - (n : ℝ) : ℝ) : UnitAddCircle) =
          (stepSeq δ t₀ k : UnitAddCircle) := by
        rw [AddCircle.coe_sub, ← mul_one (n : ℝ), ← zsmul_eq_mul, AddCircle.coe_zsmul,
          AddCircle.coe_period, smul_zero, sub_zero]
      rw [hsub, hseq_eval k]

/-- **Positive-multiple density in a topological abelian group homeomorphic to `UnitAddCircle`.**
If `P : G` has infinite additive order, the set `{m • P | 0 < m}` is dense in `G`. -/
theorem denseRange_pos_nsmul_of_homeomorph_unitAddCircle
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    (h : UnitAddCircle ≃ₜ G) {P : G} (hP : ¬ IsOfFinAddOrder P) :
    DenseRange fun m : {m : ℕ // 0 < m} ↦ (m : ℕ) • P := by
  rw [DenseRange, dense_iff_inter_open]
  intro V hV_open hV_ne
  let pre : Set ℝ := (fun t : ℝ ↦ (t : UnitAddCircle)) ⁻¹' (h ⁻¹' V)
  have hpre_open : IsOpen pre :=
    (hV_open.preimage h.continuous).preimage (AddCircle.continuous_mk' (1 : ℝ))
  obtain ⟨Q₀, hQ₀⟩ := hV_ne
  obtain ⟨x₀, hx₀⟩ := QuotientAddGroup.mk_surjective (h.symm Q₀)
  have hx₀_mem : x₀ ∈ pre := by
    change h (QuotientAddGroup.mk x₀) ∈ V
    simpa only [hx₀, h.apply_symm_apply] using hQ₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hpre_open x₀ hx₀_mem
  have hIoo_sub : Set.Ioo (x₀ - r) (x₀ + r) ⊆ pre := by
    intro t ht
    apply hr_sub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨m, hm_pos, t, ht_mem, ht_eq⟩ :=
    exists_pos_nsmul_mem_image_Ioo_of_homeomorph h hP (by linarith : x₀ - r < x₀ + r)
  refine ⟨m • P, ?_, ⟨⟨m, hm_pos⟩, rfl⟩⟩
  rw [← ht_eq]
  exact hIoo_sub ht_mem

/-- **Integer-multiple density in a topological abelian group homeomorphic to `UnitAddCircle`.**
If `P : G` has infinite additive order, the cyclic subgroup generated by `P` is dense in `G`. -/
theorem denseRange_zsmul_of_homeomorph_unitAddCircle
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    (h : UnitAddCircle ≃ₜ G) {P : G} (hP : ¬ IsOfFinAddOrder P) :
    DenseRange fun m : ℤ ↦ m • P := by
  refine (denseRange_pos_nsmul_of_homeomorph_unitAddCircle h hP).mono ?_
  rintro _ ⟨⟨m, -⟩, rfl⟩
  exact ⟨(m : ℤ), natCast_zsmul P m⟩

end PaperLib.AddCircle

namespace PaperLib.WeierstrassCurve

open _root_.WeierstrassCurve

/-- The explicit real homogeneous parameterization of a one-real-root Weierstrass curve
$\Psi_2^2(x) = 4(x - e)\bigl((x - a)^2 + b^2\bigr)$ by $t \in \mathbb{R}$, sending $t$ to
$[X(t) : Y(t) : Z(t)]$ with $c = \sin(\pi t)$, $\sigma = \cos(\pi t)$, $Z = c^3$,
$X = c(ec^2 + \sigma^2)$, and
$Y = \sigma\sqrt{((e - a)c^2 + \sigma^2)^2 + b^2 c^4} - \tfrac{1}{2}(a_1 X + a_3 Z)$. -/
@[expose]
noncomputable def realParamVec (W : _root_.WeierstrassCurve ℝ) (e a b t : ℝ) : Fin 3 → ℝ :=
  let c := Real.sin (Real.pi * t)
  let σ := Real.cos (Real.pi * t)
  let Z := c ^ 3
  let X := c * (e * c ^ 2 + σ ^ 2)
  let Ytilde := σ * Real.sqrt (((e - a) * c ^ 2 + σ ^ 2) ^ 2 + b ^ 2 * c ^ 4)
  let Y := Ytilde - (W.a₁ * X + W.a₃ * Z) / 2
  ![X, Y, Z]

/-- Unfolding lemma for `PaperLib.WeierstrassCurve.realParamVec`. -/
theorem realParamVec_def (W : _root_.WeierstrassCurve ℝ) (e a b t : ℝ) :
    realParamVec W e a b t =
      let c := Real.sin (Real.pi * t)
      let σ := Real.cos (Real.pi * t)
      let Z := c ^ 3
      let X := c * (e * c ^ 2 + σ ^ 2)
      let Ytilde := σ * Real.sqrt (((e - a) * c ^ 2 + σ ^ 2) ^ 2 + b ^ 2 * c ^ 4)
      ![X, Ytilde - (W.a₁ * X + W.a₃ * Z) / 2, Z] :=
  rfl

@[simp]
theorem realParamVec_zero (W : _root_.WeierstrassCurve ℝ) (e a b t : ℝ) :
    realParamVec W e a b t 0 =
      Real.sin (Real.pi * t) * (e * Real.sin (Real.pi * t) ^ 2 + Real.cos (Real.pi * t) ^ 2) :=
  rfl

@[simp]
theorem realParamVec_one (W : _root_.WeierstrassCurve ℝ) (e a b t : ℝ) :
    realParamVec W e a b t 1 =
      Real.cos (Real.pi * t) *
          Real.sqrt (((e - a) * Real.sin (Real.pi * t) ^ 2 + Real.cos (Real.pi * t) ^ 2) ^ 2 +
            b ^ 2 * Real.sin (Real.pi * t) ^ 4) -
        (W.a₁ * realParamVec W e a b t 0 + W.a₃ * realParamVec W e a b t 2) / 2 :=
  rfl

@[simp]
theorem realParamVec_two (W : _root_.WeierstrassCurve ℝ) (e a b t : ℝ) :
    realParamVec W e a b t 2 = Real.sin (Real.pi * t) ^ 3 :=
  rfl

@[simp]
theorem realParamVec_at_zero (W : _root_.WeierstrassCurve ℝ) (e a b : ℝ) :
    realParamVec W e a b 0 = ![0, 1, 0] := by
  ext i
  fin_cases i <;> simp

/-- `PaperLib.WeierstrassCurve.realParamVec W e a b` is continuous in `t : ℝ`. -/
@[fun_prop]
theorem continuous_realParamVec (W : _root_.WeierstrassCurve ℝ) (e a b : ℝ) :
    Continuous (realParamVec W e a b) := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · change Continuous (fun t ↦ realParamVec W e a b t 0)
    simp only [realParamVec_zero]; fun_prop
  · change Continuous (fun t ↦ realParamVec W e a b t 1)
    simp only [realParamVec_one, realParamVec_zero, realParamVec_two]; fun_prop
  · change Continuous (fun t ↦ realParamVec W e a b t 2)
    simp only [realParamVec_two]; fun_prop

/-- Shifting the parameter $t$ by $1$ negates all three homogeneous coordinates of
`PaperLib.WeierstrassCurve.realParamVec`, hence preserves its projective point class. -/
theorem realParamVec_add_one (W : _root_.WeierstrassCurve ℝ) (e a b t : ℝ) :
    realParamVec W e a b (t + 1) = -realParamVec W e a b t := by
  ext i
  have hsin : Real.sin (Real.pi * (t + 1)) = -Real.sin (Real.pi * t) := by
    rw [mul_add, mul_one, Real.sin_add_pi]
  have hcos : Real.cos (Real.pi * (t + 1)) = -Real.cos (Real.pi * t) := by
    rw [mul_add, mul_one, Real.cos_add_pi]
  fin_cases i
  · change realParamVec W e a b (t + 1) 0 = -realParamVec W e a b t 0
    rw [realParamVec_zero, realParamVec_zero, hsin, hcos, neg_sq]
    ring
  · change realParamVec W e a b (t + 1) 1 = -realParamVec W e a b t 1
    simp only [realParamVec_one, realParamVec_zero, realParamVec_two, hsin, hcos, neg_sq]
    have h4 : (-Real.sin (Real.pi * t)) ^ 4 = Real.sin (Real.pi * t) ^ 4 := by ring
    rw [h4]
    ring
  · change realParamVec W e a b (t + 1) 2 = -realParamVec W e a b t 2
    rw [realParamVec_two, realParamVec_two, hsin]
    ring

private theorem realParamVec_add_int (W : _root_.WeierstrassCurve ℝ) (e a b t : ℝ) (n : ℤ) :
    ∃ u : ℝˣ, realParamVec W e a b (t + n) = u • realParamVec W e a b t := by
  induction n using Int.induction_on with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨-u, ?_⟩
    rw [show t + ((k + 1 : ℤ) : ℝ) = (t + (k : ℤ)) + 1 by push_cast; ring,
      realParamVec_add_one, hu, Units.neg_smul]
  | pred k ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨-u, ?_⟩
    have hstep := realParamVec_add_one W e a b (t + ((-k - 1 : ℤ) : ℝ))
    have hidx : t + ((-k - 1 : ℤ) : ℝ) + 1 = t + ((-k : ℤ) : ℝ) := by push_cast; ring
    rw [hidx, hu] at hstep
    exact (neg_eq_iff_eq_neg.mp hstep.symm).trans (Units.neg_smul u _).symm

/-- `PaperLib.WeierstrassCurve.realParamVec` never vanishes on `ℝ`, so every parameter `t` defines
a projective triple in `ℝ³ \ {0}`. -/
theorem realParamVec_ne_zero (W : _root_.WeierstrassCurve ℝ) (e a b t : ℝ) :
    realParamVec W e a b t ≠ 0 := by
  intro h0
  by_cases hc : Real.sin (Real.pi * t) = 0
  · have hcos_sq : Real.cos (Real.pi * t) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (Real.pi * t)
      rw [hc] at this
      linarith
    have hy := congrFun h0 1
    simp only [realParamVec_one, realParamVec_zero, realParamVec_two, hc, hcos_sq,
      Pi.zero_apply] at hy
    norm_num at hy
    rw [hy, zero_pow two_ne_zero] at hcos_sq
    norm_num at hcos_sq
  · have hz := congrFun h0 2
    simp only [realParamVec_two, Pi.zero_apply] at hz
    exact hc (eq_zero_of_pow_eq_zero hz)

/-- For a one-real-root Weierstrass curve $\Psi_2^2(x) = 4(x - e)\bigl((x - a)^2 + b^2\bigr)$,
every point `realParamVec W e a b t` satisfies the projective Weierstrass equation of `W`. -/
theorem realParamVec_equation (W : _root_.WeierstrassCurve ℝ) {e a b : ℝ}
    (hW : ∀ x, W.Ψ₂Sq.eval x = 4 * (x - e) * ((x - a) ^ 2 + b ^ 2)) (t : ℝ) :
    W.toProjective.Equation (realParamVec W e a b t) := by
  by_cases hc : Real.sin (Real.pi * t) = 0
  · rw [Projective.equation_of_Z_eq_zero (by simp [hc])]
    simp [hc]
  · have hz : realParamVec W e a b t 2 ≠ 0 := by simp [hc]
    rw [Projective.equation_of_Z_ne_zero hz]
    change W.toAffine.Equation (realParamVec W e a b t 0 / realParamVec W e a b t 2)
      (realParamVec W e a b t 1 / realParamVec W e a b t 2)
    rw [← W.evalEval_ψ₂_sq_eq_iff two_ne_zero]
    set c := Real.sin (Real.pi * t)
    set σ := Real.cos (Real.pi * t)
    set Z := realParamVec W e a b t 2
    set X := realParamVec W e a b t 0
    set Y := realParamVec W e a b t 1
    set R := Real.sqrt (((e - a) * c ^ 2 + σ ^ 2) ^ 2 + b ^ 2 * c ^ 4)
    have hZ : Z = c ^ 3 := rfl
    have hX : X = c * (e * c ^ 2 + σ ^ 2) := rfl
    have hY : Y = σ * R - (W.a₁ * X + W.a₃ * Z) / 2 := rfl
    have hψ₂ : W.ψ₂.evalEval (X / Z) (Y / Z) = 2 * σ * R / Z := by
      rw [_root_.WeierstrassCurve.ψ₂, Affine.evalEval_polynomialY, hY]
      field_simp [hz]
      ring
    have hR_sq : R ^ 2 = ((e - a) * c ^ 2 + σ ^ 2) ^ 2 + b ^ 2 * c ^ 4 :=
      Real.sq_sqrt (by positivity)
    have hXZ_e : X / Z - e = σ ^ 2 / c ^ 2 := by
      rw [hX, hZ]
      field_simp [hc]
      ring
    have hXZ_a : (X / Z - a) ^ 2 + b ^ 2 =
        (((e - a) * c ^ 2 + σ ^ 2) ^ 2 + b ^ 2 * c ^ 4) / c ^ 4 := by
      rw [hX, hZ]
      field_simp [hc]
      ring
    rw [hψ₂, hW (X / Z), hXZ_e, hXZ_a, ← hR_sq, hZ]
    field_simp [hc]
    ring

/-- Every point on the image of `PaperLib.WeierstrassCurve.realParamVec` is nonsingular when
$b \ne 0$. -/
theorem realParamVec_nonsingular (W : _root_.WeierstrassCurve ℝ) {e a b : ℝ} (hb : b ≠ 0)
    (hW : ∀ x, W.Ψ₂Sq.eval x = 4 * (x - e) * ((x - a) ^ 2 + b ^ 2)) (t : ℝ) :
    W.toProjective.Nonsingular (realParamVec W e a b t) := by
  have := W.isElliptic_of_one_real_root hb hW
  exact (Projective.equation_iff_nonsingular_of_ne_zero (realParamVec_ne_zero W e a b t)).mp
    (realParamVec_equation W hW t)

end PaperLib.WeierstrassCurve

namespace PaperLib.WeierstrassCurve.Projective.Point

open _root_.WeierstrassCurve _root_.WeierstrassCurve.Projective
  _root_.WeierstrassCurve.Projective.Point

private noncomputable def oneRealRootMap (W : _root_.WeierstrassCurve ℝ) {e a b : ℝ} (hb : b ≠ 0)
    (hW : ∀ x, W.Ψ₂Sq.eval x = 4 * (x - e) * ((x - a) ^ 2 + b ^ 2)) :
    UnitAddCircle → W.toProjective.Point :=
  Quotient.lift
    (fun t : ℝ ↦ _root_.WeierstrassCurve.Projective.Point.mk
      ((_root_.WeierstrassCurve.Projective.nonsingularLift_iff _).mpr
        (realParamVec_nonsingular W hb hW t)))
    (fun t₁ t₂ hrel ↦ by
      have hsub : t₂ - t₁ ∈ AddSubgroup.zmultiples (1 : ℝ) := by
        simpa [sub_eq_neg_add] using QuotientAddGroup.leftRel_apply.mp hrel
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hsub
      have ht₂ : t₂ = t₁ + n := by
        rw [zsmul_eq_mul, mul_one] at hn
        linarith
      obtain ⟨u, hu⟩ := realParamVec_add_int W e a b t₁ n
      rw [_root_.WeierstrassCurve.Projective.Point.ext_iff, mk_point, mk_point, ht₂, hu,
        Units.smul_def, _root_.WeierstrassCurve.Projective.smul_eq _ u.isUnit])

private theorem oneRealRootMap_coe (W : _root_.WeierstrassCurve ℝ) {e a b : ℝ} (hb : b ≠ 0)
    (hW : ∀ x, W.Ψ₂Sq.eval x = 4 * (x - e) * ((x - a) ^ 2 + b ^ 2)) (t : ℝ) :
    oneRealRootMap W hb hW (t : UnitAddCircle) =
      _root_.WeierstrassCurve.Projective.Point.mk
        ((_root_.WeierstrassCurve.Projective.nonsingularLift_iff _).mpr
          (realParamVec_nonsingular W hb hW t)) :=
  rfl

private theorem continuous_oneRealRootMap (W : _root_.WeierstrassCurve ℝ) {e a b : ℝ} (hb : b ≠ 0)
    (hW : ∀ x, W.Ψ₂Sq.eval x = 4 * (x - e) * ((x - a) ^ 2 + b ^ 2)) :
    Continuous (oneRealRootMap W hb hW) := by
  rw [(QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff]
  exact continuous_mk (continuous_realParamVec W e a b) (realParamVec_nonsingular W hb hW)

private theorem injective_oneRealRootMap (W : _root_.WeierstrassCurve ℝ) {e a b : ℝ} (hb : b ≠ 0)
    (hW : ∀ x, W.Ψ₂Sq.eval x = 4 * (x - e) * ((x - a) ^ 2 + b ^ 2)) :
    Function.Injective (oneRealRootMap W hb hW) := by
  intro u₁ u₂ hu
  obtain ⟨t₁, ht₁, rfl⟩ := _root_.AddCircle.eq_coe_Ico u₁
  obtain ⟨t₂, ht₂, rfl⟩ := _root_.AddCircle.eq_coe_Ico u₂
  rw [oneRealRootMap_coe, oneRealRootMap_coe, _root_.WeierstrassCurve.Projective.Point.ext_iff,
    mk_point, mk_point, Quotient.eq] at hu
  obtain ⟨lam, hlam⟩ := hu
  have ht1_mem : Real.pi * t₁ ∈ Set.Ico 0 Real.pi :=
    ⟨mul_nonneg Real.pi_pos.le ht₁.1, by nlinarith [Real.pi_pos, ht₁.2]⟩
  have ht2_mem : Real.pi * t₂ ∈ Set.Ico 0 Real.pi :=
    ⟨mul_nonneg Real.pi_pos.le ht₂.1, by nlinarith [Real.pi_pos, ht₂.2]⟩
  have hsin_eq_zero_iff : ∀ t ∈ Set.Ico (0 : ℝ) 1, Real.sin (Real.pi * t) = 0 ↔ t = 0 := by
    intro t ht
    refine ⟨fun hsin ↦ ?_, fun h0 ↦ by simp [h0]⟩
    have hmem : Real.pi * t ∈ Set.Ico 0 Real.pi :=
      ⟨mul_nonneg Real.pi_pos.le ht.1, by nlinarith [Real.pi_pos, ht.2]⟩
    by_contra ht0
    have hpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have hmem' : Real.pi * t ∈ Set.Ioo 0 Real.pi := ⟨mul_pos Real.pi_pos hpos, hmem.2⟩
    exact (Real.sin_pos_of_mem_Ioo hmem').ne' hsin
  have h2 := congrFun hlam 2
  simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, realParamVec_two] at h2
  by_cases hc₁ : Real.sin (Real.pi * t₁) = 0
  · obtain rfl : t₁ = 0 := (hsin_eq_zero_iff t₁ ht₁).mp hc₁
    simp only [mul_zero, Real.sin_zero, zero_pow (by norm_num : 3 ≠ 0)] at h2
    have hc2_pow : Real.sin (Real.pi * t₂) ^ 3 = 0 :=
      (mul_eq_zero.mp h2).resolve_left (Units.ne_zero lam)
    have hc₂ : Real.sin (Real.pi * t₂) = 0 := eq_zero_of_pow_eq_zero hc2_pow
    obtain rfl : t₂ = 0 := (hsin_eq_zero_iff t₂ ht₂).mp hc₂
    rfl
  · by_cases hc₂ : Real.sin (Real.pi * t₂) = 0
    · obtain rfl : t₂ = 0 := (hsin_eq_zero_iff t₂ ht₂).mp hc₂
      simp only [mul_zero, Real.sin_zero, zero_pow (by norm_num : 3 ≠ 0), mul_zero] at h2
      have hc1_pow : Real.sin (Real.pi * t₁) ^ 3 = 0 := h2.symm
      exact absurd (eq_zero_of_pow_eq_zero hc1_pow) hc₁
    · have hc1_pos : 0 < Real.sin (Real.pi * t₁) :=
        lt_of_le_of_ne (Real.sin_nonneg_of_mem_Icc (Set.Ico_subset_Icc_self ht1_mem)) (Ne.symm hc₁)
      have hc2_pos : 0 < Real.sin (Real.pi * t₂) :=
        lt_of_le_of_ne (Real.sin_nonneg_of_mem_Icc (Set.Ico_subset_Icc_self ht2_mem)) (Ne.symm hc₂)
      have hlam_pos : 0 < (lam : ℝ) := by
        have hz1 : 0 < Real.sin (Real.pi * t₁) ^ 3 := pow_pos hc1_pos 3
        have hz2 : 0 < Real.sin (Real.pi * t₂) ^ 3 := pow_pos hc2_pos 3
        nlinarith
      have h0 := congrFun hlam 0
      have h1 := congrFun hlam 1
      simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul] at h0 h1
      set c₁ := Real.sin (Real.pi * t₁)
      set c₂ := Real.sin (Real.pi * t₂)
      set σ₁ := Real.cos (Real.pi * t₁)
      set σ₂ := Real.cos (Real.pi * t₂)
      have hx_div : (realParamVec W e a b t₁ 0) / (realParamVec W e a b t₁ 2) =
          (realParamVec W e a b t₂ 0) / (realParamVec W e a b t₂ 2) := by
        rw [← h0, realParamVec_two, realParamVec_two]
        change (lam : ℝ) * realParamVec W e a b t₂ 0 / c₁ ^ 3 =
          realParamVec W e a b t₂ 0 / c₂ ^ 3
        rw [← h2]
        field_simp [hc2_pos.ne', Units.ne_zero lam]
      simp only [realParamVec_zero, realParamVec_two] at hx_div
      have hcot_sq : (σ₁ / c₁) ^ 2 = (σ₂ / c₂) ^ 2 := by
        have hx1 : c₁ * (e * c₁ ^ 2 + σ₁ ^ 2) / c₁ ^ 3 = e + (σ₁ / c₁) ^ 2 := by
          field_simp [hc1_pos.ne']
        have hx2 : c₂ * (e * c₂ ^ 2 + σ₂ ^ 2) / c₂ ^ 3 = e + (σ₂ / c₂) ^ 2 := by
          field_simp [hc2_pos.ne']
        linarith
      set R₁ := Real.sqrt (((e - a) * c₁ ^ 2 + σ₁ ^ 2) ^ 2 + b ^ 2 * c₁ ^ 4)
      set R₂ := Real.sqrt (((e - a) * c₂ ^ 2 + σ₂ ^ 2) ^ 2 + b ^ 2 * c₂ ^ 4)
      have hR1_pos : 0 < R₁ := Real.sqrt_pos.mpr (by positivity)
      have hR2_pos : 0 < R₂ := Real.sqrt_pos.mpr (by positivity)
      have hytilde : σ₁ * R₁ = (lam : ℝ) * (σ₂ * R₂) := by
        rw [realParamVec_one, realParamVec_one, realParamVec_two, realParamVec_two] at h1
        change (lam : ℝ) * (σ₂ * R₂ - (W.a₁ * realParamVec W e a b t₂ 0 +
            W.a₃ * c₂ ^ 3) / 2) =
          σ₁ * R₁ - (W.a₁ * realParamVec W e a b t₁ 0 +
            W.a₃ * c₁ ^ 3) / 2 at h1
        linear_combination -h1 - W.a₁ / 2 * h0 - W.a₃ / 2 * h2
      have hsign_prod : 0 ≤ (σ₁ / c₁) * (σ₂ / c₂) := by
        have hmul : (σ₁ / c₁) * (σ₂ / c₂) = ((lam : ℝ) * R₂ / (R₁ * c₁ * c₂)) * σ₂ ^ 2 := by
          field_simp [hR1_pos.ne', hc1_pos.ne', hc2_pos.ne']
          linear_combination hytilde * σ₂
        rw [hmul]
        positivity
      have hcot_eq : σ₁ / c₁ = σ₂ / c₂ := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcot_sq with hpos | hneg
        · exact hpos
        · have hsq0 : (σ₂ / c₂) ^ 2 ≤ 0 := by
            rw [hneg] at hsign_prod
            linarith [show -(σ₂ / c₂) * (σ₂ / c₂) = -(σ₂ / c₂) ^ 2 by ring]
          have h0' : σ₂ / c₂ = 0 := eq_zero_of_pow_eq_zero (le_antisymm hsq0 (sq_nonneg _))
          rw [h0', neg_zero] at hneg
          rw [h0', hneg]
      have hsin_sub : Real.sin (Real.pi * t₂ - Real.pi * t₁) = 0 := by
        rw [Real.sin_sub]
        have hcross : σ₁ * c₂ = σ₂ * c₁ := (div_eq_div_iff hc1_pos.ne' hc2_pos.ne').mp hcot_eq
        linear_combination hcross
      have hdiff_lt : Real.pi * t₂ - Real.pi * t₁ < Real.pi := by
        nlinarith [Real.pi_pos, ht₁.1, ht₂.2]
      have hneg_lt : -Real.pi < Real.pi * t₂ - Real.pi * t₁ := by
        nlinarith [Real.pi_pos, ht₁.2, ht₂.1]
      have hzero : Real.pi * t₂ - Real.pi * t₁ = 0 := by
        rcases lt_trichotomy (Real.pi * t₂ - Real.pi * t₁) 0 with hlt | heq | hgt
        · exfalso
          have hsin_neg : Real.sin (Real.pi * t₂ - Real.pi * t₁) < 0 := by
            have hlt_pi : -(Real.pi * t₂ - Real.pi * t₁) < Real.pi := by linarith
            have hmem_neg : -(Real.pi * t₂ - Real.pi * t₁) ∈ Set.Ioo 0 Real.pi :=
              ⟨by linarith, hlt_pi⟩
            have hsp := Real.sin_pos_of_mem_Ioo hmem_neg
            rw [Real.sin_neg] at hsp
            linarith
          exact hsin_neg.ne hsin_sub
        · exact heq
        · exfalso
          exact (Real.sin_pos_of_mem_Ioo ⟨hgt, hdiff_lt⟩).ne' hsin_sub
      have ht_eq : t₁ = t₂ := by
        have hpi_diff : Real.pi * (t₂ - t₁) = 0 := by linarith
        rcases mul_eq_zero.mp hpi_diff with hpi | hdiff
        · exact absurd hpi Real.pi_ne_zero
        · linarith
      rw [ht_eq]

private theorem surjective_oneRealRootMap (W : _root_.WeierstrassCurve ℝ) {e a b : ℝ} (hb : b ≠ 0)
    (hW : ∀ x, W.Ψ₂Sq.eval x = 4 * (x - e) * ((x - a) ^ 2 + b ^ 2)) :
    Function.Surjective (oneRealRootMap W hb hW) := by
  intro P
  classical
  rcases hP : (toAffineAddEquiv W) P with _ | ⟨x, y, hns⟩
  · refine ⟨(0 : ℝ), ?_⟩
    apply (toAffineAddEquiv W).injective
    rw [oneRealRootMap_coe, toAffineAddEquiv_apply, toAffineLift_eq, realParamVec_at_zero,
      toAffine_zero, hP, _root_.WeierstrassCurve.Affine.Point.zero_def]
  · have hns_P : P = fromAffine (.some x y hns) := by
      apply (toAffineAddEquiv W).injective
      rw [hP, toAffineAddEquiv_apply, fromAffine_some, toAffineLift_some]
    have hψ₂_sq := W.evalEval_ψ₂_sq hns.1
    have hq_pos : 0 < (x - a) ^ 2 + b ^ 2 := by positivity
    have hsqrt_pos : 0 < Real.sqrt ((x - a) ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hq_pos
    let s : ℝ := (2 * y + W.a₁ * x + W.a₃) / (2 * Real.sqrt ((x - a) ^ 2 + b ^ 2))
    have hs_sq : s ^ 2 = x - e := by
      have hψ := hψ₂_sq
      rw [_root_.WeierstrassCurve.ψ₂, Affine.evalEval_polynomialY, hW x] at hψ
      change (2 * y + W.a₁ * x + W.a₃) ^ 2 = 4 * (x - e) * ((x - a) ^ 2 + b ^ 2) at hψ
      have hs_sq' : s ^ 2 = (2 * y + W.a₁ * x + W.a₃) ^ 2 / (4 * ((x - a) ^ 2 + b ^ 2)) := by
        simp only [s, div_pow, mul_pow, Real.sq_sqrt hq_pos.le]
        ring
      rw [hs_sq', hψ]
      field_simp [hq_pos.ne']
    have hy_s : 2 * y + W.a₁ * x + W.a₃ = 2 * s * Real.sqrt ((x - a) ^ 2 + b ^ 2) := by
      simp only [s]
      field_simp [hsqrt_pos.ne']
    let t : ℝ := 1 / 2 - Real.arctan s / Real.pi
    refine ⟨(t : UnitAddCircle), ?_⟩
    rw [oneRealRootMap_coe, hns_P, fromAffine_some,
      _root_.WeierstrassCurve.Projective.Point.ext_iff, mk_point, Quotient.eq]
    have hpt : Real.pi * t = Real.pi / 2 - Real.arctan s := by
      simp only [t]
      field_simp [Real.pi_ne_zero]
    have hsin_t : Real.sin (Real.pi * t) = 1 / Real.sqrt (1 + s ^ 2) := by
      rw [hpt, Real.sin_pi_div_two_sub, Real.cos_arctan]
    have hcos_t : Real.cos (Real.pi * t) = s / Real.sqrt (1 + s ^ 2) := by
      rw [hpt, Real.cos_pi_div_two_sub, Real.sin_arctan]
    set c := Real.sin (Real.pi * t)
    have hc_pos : 0 < c := by
      rw [hsin_t]
      positivity
    have hc_ne : c ≠ 0 := hc_pos.ne'
    have hZ_ne : c ^ 3 ≠ 0 := pow_ne_zero 3 hc_ne
    refine ⟨Units.mk0 (c ^ 3) hZ_ne, ?_⟩
    have hcos_c : Real.cos (Real.pi * t) = s * c := by
      rw [hcos_t, hsin_t]
      ring
    have hxs : x = e + s ^ 2 := by linarith [hs_sq]
    have hcs_sq : e * c ^ 2 + (Real.cos (Real.pi * t)) ^ 2 = x * c ^ 2 := by
      rw [hcos_c]
      calc e * c ^ 2 + (s * c) ^ 2 = (e + s ^ 2) * c ^ 2 := by ring
        _ = x * c ^ 2 := by rw [← hxs]
    have hrad : ((e - a) * c ^ 2 + (Real.cos (Real.pi * t)) ^ 2) ^ 2 + b ^ 2 * c ^ 4 =
        c ^ 4 * ((x - a) ^ 2 + b ^ 2) := by
      rw [hcos_c]
      calc ((e - a) * c ^ 2 + (s * c) ^ 2) ^ 2 + b ^ 2 * c ^ 4
          = c ^ 4 * ((e + s ^ 2 - a) ^ 2 + b ^ 2) := by ring
        _ = c ^ 4 * ((x - a) ^ 2 + b ^ 2) := by rw [← hxs]
    have hsqrt_rad : Real.sqrt (((e - a) * c ^ 2 + (Real.cos (Real.pi * t)) ^ 2) ^ 2 +
        b ^ 2 * c ^ 4) = c ^ 2 * Real.sqrt ((x - a) ^ 2 + b ^ 2) := by
      rw [hrad, Real.sqrt_mul (by positivity), show c ^ 4 = (c ^ 2) ^ 2 by ring,
        Real.sqrt_sq (sq_nonneg c)]
    ext i
    fin_cases i
    · change c ^ 3 * (![x, y, 1] 0) = realParamVec W e a b t 0
      rw [Matrix.cons_val_zero, realParamVec_zero]
      change c ^ 3 * x = c * (e * c ^ 2 + Real.cos (Real.pi * t) ^ 2)
      rw [hcs_sq]
      ring
    · change c ^ 3 * (![x, y, 1] 1) = realParamVec W e a b t 1
      simp only [Fin.isValue, Matrix.cons_val_one]
      rw [realParamVec_one, realParamVec_zero, realParamVec_two]
      change c ^ 3 * y = Real.cos (Real.pi * t) *
          Real.sqrt (((e - a) * c ^ 2 + Real.cos (Real.pi * t) ^ 2) ^ 2 + b ^ 2 * c ^ 4) -
          (W.a₁ * (c * (e * c ^ 2 + Real.cos (Real.pi * t) ^ 2)) + W.a₃ * c ^ 3) / 2
      rw [hsqrt_rad, hcs_sq, hcos_c]
      calc c ^ 3 * y = c ^ 3 * ((2 * y + W.a₁ * x + W.a₃) - (W.a₁ * x + W.a₃)) / 2 := by ring
        _ = c ^ 3 * (2 * s * Real.sqrt ((x - a) ^ 2 + b ^ 2) - (W.a₁ * x + W.a₃)) / 2 := by
            rw [hy_s]
        _ = s * c * (c ^ 2 * Real.sqrt ((x - a) ^ 2 + b ^ 2)) -
              (W.a₁ * (c * (x * c ^ 2)) + W.a₃ * c ^ 3) / 2 := by ring
    · change c ^ 3 * (![x, y, 1] 2) = realParamVec W e a b t 2
      simp only [Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        realParamVec_two, mul_one]
      rfl

/-- **Homeomorphism between `UnitAddCircle` and the projective real locus of a one-real-root
elliptic curve.** When $\Psi_2^2(x) = 4(x - e)\bigl((x - a)^2 + b^2\bigr)$ with $b \ne 0$,
`PaperLib.WeierstrassCurve.realParamVec` descends to a homeomorphism
`UnitAddCircle ≃ₜ W.toProjective.Point`. -/
noncomputable def oneRealRootHomeomorphUnitAddCircle (W : _root_.WeierstrassCurve ℝ) {e a b : ℝ}
    (hb : b ≠ 0) (hW : ∀ x, W.Ψ₂Sq.eval x = 4 * (x - e) * ((x - a) ^ 2 + b ^ 2)) :
    UnitAddCircle ≃ₜ W.toProjective.Point :=
  (continuous_oneRealRootMap W hb hW).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (oneRealRootMap W hb hW)
      ⟨injective_oneRealRootMap W hb hW, surjective_oneRealRootMap W hb hW⟩)

@[simp]
theorem oneRealRootHomeomorphUnitAddCircle_coe (W : _root_.WeierstrassCurve ℝ) {e a b : ℝ}
    (hb : b ≠ 0) (hW : ∀ x, W.Ψ₂Sq.eval x = 4 * (x - e) * ((x - a) ^ 2 + b ^ 2)) (t : ℝ) :
    oneRealRootHomeomorphUnitAddCircle W hb hW (t : UnitAddCircle) =
      _root_.WeierstrassCurve.Projective.Point.mk
        ((_root_.WeierstrassCurve.Projective.nonsingularLift_iff _).mpr
          (realParamVec_nonsingular W hb hW t)) := by
  have hfn : ⇑(oneRealRootHomeomorphUnitAddCircle W hb hW) = oneRealRootMap W hb hW := by
    funext u
    exact congrArg (fun q : UnitAddCircle ≃ W.toProjective.Point ↦ q u)
      (Continuous.toEquiv_homeoOfEquivCompactToT2 (f := Equiv.ofBijective (oneRealRootMap W hb hW)
        ⟨injective_oneRealRootMap W hb hW, surjective_oneRealRootMap W hb hW⟩)
        (continuous_oneRealRootMap W hb hW))
  rw [hfn, oneRealRootMap_coe]

@[simp]
theorem oneRealRootHomeomorphUnitAddCircle_zero (W : _root_.WeierstrassCurve ℝ) {e a b : ℝ}
    (hb : b ≠ 0) (hW : ∀ x, W.Ψ₂Sq.eval x = 4 * (x - e) * ((x - a) ^ 2 + b ^ 2)) :
    oneRealRootHomeomorphUnitAddCircle W hb hW 0 = 0 := by
  rw [← _root_.AddCircle.coe_zero (1 : ℝ), oneRealRootHomeomorphUnitAddCircle_coe,
    _root_.WeierstrassCurve.Projective.Point.ext_iff, mk_point, zero_point, realParamVec_at_zero]

/-- When $\sin(\pi t) \ne 0$, the circle homeomorphism maps $[t]$ to a finite affine point on
`W` with abscissa $e + (\cos(\pi t) / \sin(\pi t))^2$. -/
theorem toAffineAddEquiv_oneRealRootHomeomorphUnitAddCircle_of_sin_ne_zero
    (W : _root_.WeierstrassCurve ℝ) {e a b : ℝ} (hb : b ≠ 0)
    (hW : ∀ x, W.Ψ₂Sq.eval x = 4 * (x - e) * ((x - a) ^ 2 + b ^ 2))
    {t : ℝ} (ht : Real.sin (Real.pi * t) ≠ 0) :
    toAffineAddEquiv W (oneRealRootHomeomorphUnitAddCircle W hb hW (t : UnitAddCircle)) ≠ 0 ∧
      ((toAffineAddEquiv W
        (oneRealRootHomeomorphUnitAddCircle W hb hW (t : UnitAddCircle))).xCoord =
          e + (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) ^ 2) := by
  have hz : realParamVec W e a b t 2 ≠ 0 := by simp [ht]
  rw [oneRealRootHomeomorphUnitAddCircle_coe, toAffineAddEquiv_apply, toAffineLift_of_Z_ne_zero hz]
  refine ⟨_root_.WeierstrassCurve.Affine.Point.some_ne_zero _, ?_⟩
  rw [_root_.WeierstrassCurve.Affine.Point.xCoord_some]
  simp only [realParamVec_zero, realParamVec_two]
  field_simp [ht]

/-- **Projective Hurwitz density (positive multiples)**: if $W / \mathbb{R}$ has one real root
and $P \in W(\mathbb{R})$ has infinite order, then $\{m \cdot P \mid m > 0\}$ is dense in the
projective point group $W(\mathbb{R})$. -/
theorem denseRange_pos_nsmul_of_one_real_root {W : _root_.WeierstrassCurve ℝ} {e a b : ℝ}
    (hb : b ≠ 0) (hW : ∀ x, W.Ψ₂Sq.eval x = 4 * (x - e) * ((x - a) ^ 2 + b ^ 2))
    {P : W.toProjective.Point} (hP : ¬ IsOfFinAddOrder P) :
    DenseRange fun m : {m : ℕ // 0 < m} ↦ (m : ℕ) • P :=
  PaperLib.AddCircle.denseRange_pos_nsmul_of_homeomorph_unitAddCircle
    (oneRealRootHomeomorphUnitAddCircle W hb hW) hP

/-- **Projective Hurwitz density (integer multiples)**: if $W / \mathbb{R}$ has one real root
and $P \in W(\mathbb{R})$ has infinite order, then the cyclic subgroup $\mathbb{Z} \cdot P$ is
dense in the projective point group $W(\mathbb{R})$. -/
theorem denseRange_zsmul_of_one_real_root {W : _root_.WeierstrassCurve ℝ} {e a b : ℝ}
    (hb : b ≠ 0) (hW : ∀ x, W.Ψ₂Sq.eval x = 4 * (x - e) * ((x - a) ^ 2 + b ^ 2))
    {P : W.toProjective.Point} (hP : ¬ IsOfFinAddOrder P) :
    DenseRange fun m : ℤ ↦ m • P :=
  PaperLib.AddCircle.denseRange_zsmul_of_homeomorph_unitAddCircle
    (oneRealRootHomeomorphUnitAddCircle W hb hW) hP

end PaperLib.WeierstrassCurve.Projective.Point

namespace PaperLib.WeierstrassCurve.Affine

open _root_.WeierstrassCurve _root_.WeierstrassCurve.Affine

/-- **Hurwitz's density theorem for real elliptic curves with one real root.**
If $\Psi_2^2(x) = 4(x - e)\bigl((x - a)^2 + b^2\bigr)$ with $b \ne 0$ and $P \in W(\mathbb{R})$
is a point of infinite order, then for every open interval $(x_1, x_2) \subseteq (e, \infty)$ there
exists $n \in \mathbb{N}$ with $n > 0$ such that $n \cdot P \ne 0$ and the abscissa of $n \cdot P$
lies in $(x_1, x_2)$. -/
theorem exists_pos_nsmul_xCoord_mem_Ioo_of_one_real_root
    {W : _root_.WeierstrassCurve ℝ} {e a b : ℝ} (hb : b ≠ 0)
    (hW : ∀ x, W.Ψ₂Sq.eval x = 4 * (x - e) * ((x - a) ^ 2 + b ^ 2))
    {P : W.toAffine.Point} (hP : ¬ IsOfFinAddOrder P)
    {x₁ x₂ : ℝ} (he : e < x₁) (hx : x₁ < x₂) :
    ∃ n : ℕ, 0 < n ∧ n • P ≠ 0 ∧ (n • P).xCoord ∈ Set.Ioo x₁ x₂ := by
  classical
  let eAff := _root_.WeierstrassCurve.Projective.Point.toAffineAddEquiv W
  let Pproj : W.toProjective.Point := eAff.symm P
  have hPproj : ¬ IsOfFinAddOrder Pproj := by
    intro hfin
    apply hP
    obtain ⟨n, hn_pos, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn_pos, ?_⟩
    rw [← eAff.apply_symm_apply P, ← map_nsmul]
    change eAff (n • Pproj) = 0
    rw [hn0, map_zero]
  let s₁ : ℝ := Real.sqrt (x₁ - e)
  let s₂ : ℝ := Real.sqrt (x₂ - e)
  have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr (sub_pos.mpr he)
  have hs₁_lt_s₂ : s₁ < s₂ := Real.sqrt_lt_sqrt (sub_pos.mpr he).le (sub_lt_sub_right hx e)
  let t₂ : ℝ := 1 / 2 - Real.arctan s₂ / Real.pi
  let t₁ : ℝ := 1 / 2 - Real.arctan s₁ / Real.pi
  have ht₂_lt_t₁ : t₂ < t₁ := by
    have harctan : Real.arctan s₁ < Real.arctan s₂ := Real.arctan_strictMono hs₁_lt_s₂
    exact sub_lt_sub_left (div_lt_div_of_pos_right harctan Real.pi_pos) (1 / 2)
  let h := Projective.Point.oneRealRootHomeomorphUnitAddCircle W hb hW
  obtain ⟨n, hn_pos, t, ht_mem, ht_eq⟩ :=
    PaperLib.AddCircle.exists_pos_nsmul_mem_image_Ioo_of_homeomorph h hPproj ht₂_lt_t₁
  have ht_pos : 0 < t := by
    have hlt : Real.arctan s₂ < Real.pi / 2 := Real.arctan_lt_pi_div_two s₂
    have ht2_pos : 0 < t₂ := by
      simp only [t₂]
      rw [sub_pos, div_lt_iff₀ Real.pi_pos]
      linarith
    exact ht2_pos.trans ht_mem.1
  have ht_lt_half : t < 1 / 2 := by
    have harctan_pos : 0 < Real.arctan s₁ := Real.arctan_pos.mpr hs₁_pos
    have ht1_lt : t₁ < 1 / 2 := by
      simp only [t₁]
      linarith [div_pos harctan_pos Real.pi_pos]
    exact ht_mem.2.trans ht1_lt
  have hpi_t_mem : Real.pi * t ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨mul_pos Real.pi_pos ht_pos, by nlinarith [Real.pi_pos, ht_lt_half]⟩
  have hsin_pos : 0 < Real.sin (Real.pi * t) :=
    Real.sin_pos_of_mem_Ioo ⟨hpi_t_mem.1, hpi_t_mem.2.trans (half_lt_self Real.pi_pos)⟩
  have hcos_pos : 0 < Real.cos (Real.pi * t) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hpi_t_mem.1], hpi_t_mem.2⟩
  obtain ⟨haff_ne, haff_x⟩ :=
    Projective.Point.toAffineAddEquiv_oneRealRootHomeomorphUnitAddCircle_of_sin_ne_zero W hb hW
      hsin_pos.ne'
  have heAff_eq : eAff (h (t : UnitAddCircle)) = n • P := by
    rw [ht_eq, map_nsmul, AddEquiv.apply_symm_apply]
  rw [heAff_eq] at haff_ne haff_x
  refine ⟨n, hn_pos, haff_ne, ?_⟩
  have harg : Real.pi / 2 - Real.pi * t ∈ Set.Ioo (Real.arctan s₁) (Real.arctan s₂) := by
    have h1 : Real.arctan s₁ = Real.pi / 2 - Real.pi * t₁ := by
      simp only [t₁]
      field_simp [Real.pi_ne_zero]
      ring
    have h2 : Real.arctan s₂ = Real.pi / 2 - Real.pi * t₂ := by
      simp only [t₂]
      field_simp [Real.pi_ne_zero]
      ring
    rw [h1, h2]
    exact ⟨by nlinarith [Real.pi_pos, ht_mem.2], by nlinarith [Real.pi_pos, ht_mem.1]⟩
  have harg_Ioo : Real.pi / 2 - Real.pi * t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨(Real.neg_pi_div_two_lt_arctan s₁).trans harg.1,
      harg.2.trans (Real.arctan_lt_pi_div_two s₂)⟩
  have htan_eq : Real.tan (Real.pi / 2 - Real.pi * t) =
      Real.cos (Real.pi * t) / Real.sin (Real.pi * t) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  have hs₁_lt_cot : s₁ < Real.cos (Real.pi * t) / Real.sin (Real.pi * t) := by
    rw [← htan_eq, ← Real.tan_arctan s₁]
    exact Real.strictMonoOn_tan (Real.arctan_mem_Ioo s₁) harg_Ioo harg.1
  have hcot_lt_s₂ : Real.cos (Real.pi * t) / Real.sin (Real.pi * t) < s₂ := by
    rw [← htan_eq, ← Real.tan_arctan s₂]
    exact Real.strictMonoOn_tan harg_Ioo (Real.arctan_mem_Ioo s₂) harg.2
  rw [haff_x]
  have hs1_sq : s₁ ^ 2 = x₁ - e := Real.sq_sqrt (sub_pos.mpr he).le
  have hs2_sq : s₂ ^ 2 = x₂ - e := Real.sq_sqrt ((sub_pos.mpr he).trans (sub_lt_sub_right hx e)).le
  have hsq1 : s₁ ^ 2 < (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) ^ 2 := by
    nlinarith [hs₁_pos, hs₁_lt_cot]
  have hsq2 : (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) ^ 2 < s₂ ^ 2 := by
    have hcot_pos : 0 < Real.cos (Real.pi * t) / Real.sin (Real.pi * t) := div_pos hcos_pos hsin_pos
    nlinarith [hcot_pos, hcot_lt_s₂]
  exact ⟨by linarith, by linarith⟩

/-- **Integer-multiple Hurwitz density theorem** for one-real-root real elliptic curves. -/
theorem exists_zsmul_xCoord_mem_Ioo_of_one_real_root
    {W : _root_.WeierstrassCurve ℝ} {e a b : ℝ} (hb : b ≠ 0)
    (hW : ∀ x, W.Ψ₂Sq.eval x = 4 * (x - e) * ((x - a) ^ 2 + b ^ 2))
    {P : W.toAffine.Point} (hP : ¬ IsOfFinAddOrder P)
    {x₁ x₂ : ℝ} (he : e < x₁) (hx : x₁ < x₂) :
    ∃ n : ℤ, 0 < n ∧ n • P ≠ 0 ∧ (n • P).xCoord ∈ Set.Ioo x₁ x₂ := by
  obtain ⟨n, hn_pos, hne, hmem⟩ := exists_pos_nsmul_xCoord_mem_Ioo_of_one_real_root hb hW hP he hx
  exact ⟨(n : ℤ), Int.natCast_pos.mpr hn_pos,
    by simpa only [natCast_zsmul] using hne,
    by simpa only [natCast_zsmul] using hmem⟩

/-- An injective algebra map preserves infinite additive order on affine Weierstrass points. -/
theorem Point.not_isOfFinAddOrder_map
    {R S F K : Type*} [CommRing R] [CommRing S] [Field F] [Field K]
    [Algebra R S] [Algebra R F] [Algebra S F] [IsScalarTower R S F]
    [Algebra R K] [Algebra S K] [IsScalarTower R S K] [DecidableEq F] [DecidableEq K]
    {W' : _root_.WeierstrassCurve R} (f : F →ₐ[S] K) {P : (W'⁄F).toAffine.Point}
    (hP : ¬ IsOfFinAddOrder P) :
    ¬ IsOfFinAddOrder (_root_.WeierstrassCurve.Affine.Point.map f P) := by
  intro hfin
  apply hP
  obtain ⟨n, hn_pos, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨n, hn_pos, _root_.WeierstrassCurve.Affine.Point.map_injective f ?_⟩
  rw [map_nsmul, hn0, _root_.WeierstrassCurve.Affine.Point.map_zero]

/-- Base change from `ℚ` to `ℝ` via `WeierstrassCurve.Affine.Point.map (Algebra.ofId ℚ ℝ)` (whose
underlying ring map is `algebraMap ℚ ℝ`) preserves infinite additive order on affine Weierstrass
points. -/
theorem Point.not_isOfFinAddOrder_map_rat_real {W₀ : _root_.WeierstrassCurve ℚ}
    {P₀ : (W₀⁄ℚ).toAffine.Point} (hP₀ : ¬ IsOfFinAddOrder P₀) :
    ¬ IsOfFinAddOrder (_root_.WeierstrassCurve.Affine.Point.map (Algebra.ofId ℚ ℝ) P₀) := by
  classical
  exact Point.not_isOfFinAddOrder_map (Algebra.ofId ℚ ℝ) hP₀

/-- **Hurwitz's density theorem for rational elliptic curves with one real root.**
If $W_0 / \mathbb{Q}$ has one-real-root base change $W_0 \times_{\mathbb{Q}} \mathbb{R}$ and
$P_0 \in W_0(\mathbb{Q})$ has infinite order, then the real embeddings of the abscissas of
positive multiples $n P_0$ ($n > 0$) are dense in $(e, \infty)$. -/
theorem exists_pos_nsmul_xCoord_mem_Ioo_of_rat_one_real_root
    {W₀ : _root_.WeierstrassCurve ℚ} {e a b : ℝ} (hb : b ≠ 0)
    (hW : ∀ x, (W₀⁄ℝ).Ψ₂Sq.eval x = 4 * (x - e) * ((x - a) ^ 2 + b ^ 2))
    {P₀ : (W₀⁄ℚ).toAffine.Point} (hP₀ : ¬ IsOfFinAddOrder P₀)
    {x₁ x₂ : ℝ} (he : e < x₁) (hx : x₁ < x₂) :
    ∃ n : ℕ, 0 < n ∧ n • P₀ ≠ 0 ∧
      ((n • P₀).xCoord : ℝ) ∈ Set.Ioo x₁ x₂ := by
  classical
  let f := Algebra.ofId ℚ ℝ
  have hP_real : ¬ IsOfFinAddOrder (_root_.WeierstrassCurve.Affine.Point.map f P₀) :=
    Point.not_isOfFinAddOrder_map f hP₀
  obtain ⟨n, hn_pos, hne, hmem⟩ :=
    exists_pos_nsmul_xCoord_mem_Ioo_of_one_real_root hb hW hP_real he hx
  refine ⟨n, hn_pos, ?_, ?_⟩
  · intro hn0
    apply hne
    rw [← map_nsmul, hn0, _root_.WeierstrassCurve.Affine.Point.map_zero]
  · rwa [← map_nsmul, _root_.WeierstrassCurve.Affine.Point.xCoord_map] at hmem

/-! ### Unconditional sharpness and positive-rank witnesses -/

/-- The curve `y² = x³ + x` over `ℝ` has the one-real-root factorization
`Ψ₂Sq(x) = 4(x - 0)((x - 0)² + 1²)`. -/
theorem shortCurve_one_zero_Ψ₂Sq_eval (x : ℝ) :
    (shortCurve (1 : ℝ) 0).Ψ₂Sq.eval x = 4 * (x - 0) * ((x - 0) ^ 2 + 1 ^ 2) := by
  simp only [Ψ₂Sq, b₂, b₄, b₆, shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄,
    shortCurve_a₆, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-- **Sharpness witness**: on `y² = x³ + x`, the `2`-torsion point `(0, 0)` fails density in
`(1, 2)`, showing that the infinite-order hypothesis cannot be dropped. -/
theorem shortCurve_one_zero_torsion_not_dense :
    let W := shortCurve (1 : ℝ) 0
    ∃ P : W.toAffine.Point, P ≠ 0 ∧ 2 • P = 0 ∧
      ¬ ∃ n : ℕ, 0 < n ∧ n • P ≠ 0 ∧ (n • P).xCoord ∈ Set.Ioo (1 : ℝ) 2 := by
  intro W
  have hns : W.toAffine.Nonsingular 0 0 :=
    (_root_.WeierstrassCurve.Affine.nonsingular_zero).mpr ⟨by simp [W], Or.inr (by simp [W])⟩
  let P : W.toAffine.Point := _root_.WeierstrassCurve.Affine.Point.some 0 0 hns
  have h2P : 2 • P = 0 := by
    rw [two_nsmul]
    exact _root_.WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
      (by simp [_root_.WeierstrassCurve.Affine.negY, W])
  refine ⟨P, _root_.WeierstrassCurve.Affine.Point.some_ne_zero hns, h2P, ?_⟩
  rintro ⟨n, -, hne, hx⟩
  have hmod : n • P = (n % 2) • P := by
    have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
    have hmul : (2 * (n / 2)) • P = 0 := by
      rw [mul_nsmul, h2P, smul_zero]
    conv_lhs => rw [hdiv, add_nsmul, hmul, zero_add]
  rcases Nat.mod_two_eq_zero_or_one n with hm | hm
  · rw [hmod, hm, zero_nsmul] at hne
    exact hne rfl
  · rw [hmod, hm, one_nsmul] at hx
    simp only [P, _root_.WeierstrassCurve.Affine.Point.xCoord_some, Set.mem_Ioo] at hx
    linarith [hx.1]

/-- The curve `y² = x³ - 81` over `ℝ` has the one-real-root factorization with
$e = 81^{1/3}$, $a = -e/2$, and $b = (\sqrt{3}/2)e \ne 0$. -/
theorem shortCurve_zero_neg81_Ψ₂Sq_eval (x : ℝ) :
    let e : ℝ := (81 : ℝ) ^ ((1 : ℝ) / 3)
    (shortCurve (0 : ℝ) (-81)).Ψ₂Sq.eval x =
      4 * (x - e) * ((x + e / 2) ^ 2 + (Real.sqrt 3 / 2 * e) ^ 2) := by
  intro e
  have he3 : e ^ 3 = 81 := by
    have h1 : e ^ 3 = ((81 : ℝ) ^ ((1 : ℝ) / 3)) ^ ((3 : ℕ) : ℝ) := by norm_cast
    rw [h1, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hΨ : (shortCurve (0 : ℝ) (-81)).Ψ₂Sq.eval x = 4 * (x ^ 3 - e ^ 3) := by
    simp only [Ψ₂Sq, b₂, b₄, b₆, shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄,
      shortCurve_a₆, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    linear_combination 4 * he3
  rw [hΨ]
  have hsq : (Real.sqrt 3 / 2 * e) ^ 2 = 3 / 4 * e ^ 2 := by
    rw [mul_pow, div_pow, hs3]
    ring
  rw [hsq]
  ring

/-- **Positive-rank density witness**: on the rational elliptic curve `y² = x³ - 81`, the
point `P₀ = (13, 46)` has infinite order by Nagell–Lutz, so the real embeddings of the
abscissas of its positive multiples are dense in `(81^{1/3}, ∞)`. -/
theorem exists_pos_nsmul_xCoord_mem_Ioo_curveX3Sub81 :
    let W₀ℤ : _root_.WeierstrassCurve ℤ := shortCurve 0 (-81)
    let W₀ : _root_.WeierstrassCurve ℚ := W₀ℤ⁄ℚ
    ∃ P₀ : W₀.toAffine.Point, ¬ IsOfFinAddOrder P₀ ∧
      ∀ {x₁ x₂ : ℝ}, (81 : ℝ) ^ ((1 : ℝ) / 3) < x₁ → x₁ < x₂ →
        ∃ n : ℕ, 0 < n ∧ n • P₀ ≠ 0 ∧ ((n • P₀).xCoord : ℝ) ∈ Set.Ioo x₁ x₂ := by
  intro W₀ℤ W₀
  have hW₀_eq : W₀ = shortCurve (0 : ℚ) (-81) := by simp [W₀, W₀ℤ]
  have : W₀.IsElliptic := by
    rw [hW₀_eq, isElliptic_iff, Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]
    norm_num
  have heq : W₀.toAffine.Equation 13 46 := by
    rw [hW₀_eq, shortCurve_equation_iff]
    norm_num
  have hns : W₀.toAffine.Nonsingular 13 46 :=
    _root_.WeierstrassCurve.Affine.equation_iff_nonsingular.mp heq
  let P₀ : W₀.toAffine.Point := _root_.WeierstrassCurve.Affine.Point.some 13 46 hns
  have hns2 : W₀.toAffine.Nonsingular (36985 / 8464)
      (-((36985 / 8464 : ℚ) * (507 / 92) + 46 - 13 * (507 / 92))) := by
    rw [← _root_.WeierstrassCurve.Affine.equation_iff_nonsingular, hW₀_eq, shortCurve_equation_iff]
    norm_num
  have h2P₀ : 2 • P₀ = _root_.WeierstrassCurve.Affine.Point.some (36985 / 8464)
      (-((36985 / 8464 : ℚ) * (507 / 92) + 46 - 13 * (507 / 92))) hns2 := by
    have hy : (46 : ℚ) ≠ W₀.toAffine.negY 13 46 := by
      simp [_root_.WeierstrassCurve.Affine.negY, hW₀_eq]
      norm_num
    rw [two_nsmul, _root_.WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy,
      _root_.WeierstrassCurve.Affine.Point.some.injEq]
    have hsl : W₀.toAffine.slope 13 13 46 46 = 507 / 92 := by
      rw [_root_.WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
      simp [hW₀_eq, _root_.WeierstrassCurve.Affine.negY]
      norm_num
    rw [_root_.WeierstrassCurve.Affine.addX, _root_.WeierstrassCurve.Affine.addY,
      _root_.WeierstrassCurve.Affine.negAddY, hsl]
    constructor
    · simp only [hW₀_eq, shortCurve_a₁, shortCurve_a₂]
      norm_num
    · simp only [hW₀_eq, _root_.WeierstrassCurve.Affine.negY, shortCurve_a₁, shortCurve_a₃]
      norm_num
  have hnot_tor : ¬ IsOfFinAddOrder P₀ := by
    intro htor
    have h2tor : IsOfFinAddOrder (2 • P₀) := htor.nsmul
    rw [h2P₀] at h2tor
    have hint := isInteger_or_order_two_of_torsion_rat (W := W₀ℤ) hns2 h2tor
    have h4int : IsLocalization.IsInteger ℤ (4 * (36985 / 8464 : ℚ)) := by
      rcases hint with ⟨⟨k, hk⟩, -⟩ | ⟨-, ⟨k, hk⟩, -⟩
      · simp only [algebraMap_int_eq, eq_intCast] at hk
        refine ⟨4 * k, ?_⟩
        simp only [algebraMap_int_eq, eq_intCast]
        push_cast
        linarith
      · exact ⟨k, hk⟩
    obtain ⟨k, hk⟩ := h4int
    simp only [algebraMap_int_eq, eq_intCast] at hk
    have hint_eq : 2116 * k = 36985 := by
      exact_mod_cast (by linarith : (2116 : ℚ) * k = 36985)
    omega
  refine ⟨P₀, hnot_tor, fun {x₁ x₂} he hx ↦ ?_⟩
  have hW_real : ∀ x : ℝ, (W₀⁄ℝ).Ψ₂Sq.eval x =
      4 * (x - (81 : ℝ) ^ ((1 : ℝ) / 3)) *
        ((x - -((81 : ℝ) ^ ((1 : ℝ) / 3) / 2)) ^ 2 +
          (Real.sqrt 3 / 2 * (81 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2) := by
    intro x
    have hbase : W₀⁄ℝ = shortCurve (0 : ℝ) (-81) := by
      simp [W₀, W₀ℤ]
    rw [hbase, shortCurve_zero_neg81_Ψ₂Sq_eval x]
    ring
  have hb_ne : Real.sqrt 3 / 2 * (81 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := by positivity
  exact exists_pos_nsmul_xCoord_mem_Ioo_of_rat_one_real_root hb_ne hW_real hnot_tor he hx

end PaperLib.WeierstrassCurve.Affine
