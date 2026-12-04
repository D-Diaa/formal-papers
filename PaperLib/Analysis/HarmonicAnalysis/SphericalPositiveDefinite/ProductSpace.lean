module

public import PaperLib.Analysis.HarmonicAnalysis.SphericalPositiveDefinite.SchoenbergRadial
public import PaperLib.Analysis.HarmonicAnalysis.SphericalPositiveDefinite.SchoenbergSphere

/-!
# Berg–Porcu Characterization of Positive-Definite Functions on $\mathbb{S}^d \times \mathbb{R}^k$

Establishes the **Berg–Porcu theorem (2016, Theorem 3.3)** characterizing continuous geodesically
and radially isotropic positive-definite functions on product spaces
$\mathbb{S}^d \times \mathbb{R}^k$ ($d, k \ge 1$), together with closure under product-space
operations, restriction marginals, and concrete intended-domain witnesses, proved under standard
Lean axioms:

1. **Product-space positive definiteness**
   `PaperLib.InnerProductSpace.IsSphereRadialPositiveDefinite d k φ`: continuity of
   `Function.uncurry φ` on `[-1, 1] × [0, ∞)` together with real positive semidefiniteness of the
   isotropic product kernel `((x, y), (x', y')) ↦ φ ⟪x, x'⟫ ‖y - y'‖` on `S^d × ℝ^k`.
2. **Marginal restrictions and closure properties**: restriction to `x ↦ φ x 0` lies in
   $\mathcal{P}(\mathbb{S}^d)$, restriction to `t ↦ φ 1 t` lies in $\mathcal{P}(\mathbb{R}^k)$,
   uniform bound `|φ x t| ≤ φ 1 0`, dimension monotonicity in both `d` and `k`, and closure under
   nonnegative scaling, addition, Schur products, and uniformly summable series.
3. **Berg–Porcu characterization (2016, Theorem 3.3)**
   (`PaperLib.InnerProductSpace`
     `.isSphereRadialPositiveDefinite_iff_existsUnique_tsum_renormGegenbauer`):
   for `1 ≤ d` and `1 ≤ k`, `φ ∈ P(S^d × ℝ^k)` holds if and only if there exists a unique sequence
   of `d`-Schoenberg functions `f : ℕ → ℝ → ℝ` with each
   `f n ∈ PaperLib.Real.IsRadialPositiveDefinite k`,
   `Summable (fun n ↦ f n 0 * C_n^{(d-1)/2}(1))`, and
   `φ x t = ∑' n, f n t * C_n^{(d-1)/2}(x)` uniformly on `[-1, 1] × [0, ∞)`. Proved directly under
   standard Lean axioms from `SchoenbergSphere` (`sphereRenormGegenbauerCoeff`) by testing the
   product kernel on symmetric two-point slices `(u, 0) ± (u, y)` and applying the Schur product
   theorem and Weierstrass M-test.

## Main declarations

* `PaperLib.InnerProductSpace.IsSphereRadialPositiveDefinite`,
  `PaperLib.InnerProductSpace.isSphereRadialPositiveDefinite_def`,
  `PaperLib.InnerProductSpace.isSphereRadialPositiveDefinite_iff_forall`,
  `PaperLib.InnerProductSpace.IsSphereRadialPositiveDefinite.sphere_zero`,
  `PaperLib.InnerProductSpace.IsSphereRadialPositiveDefinite.radial_one`,
  `PaperLib.InnerProductSpace.IsSphereRadialPositiveDefinite.nonneg_eval_one_zero`,
  `PaperLib.InnerProductSpace.IsSphereRadialPositiveDefinite.abs_le_eval_one_zero`,
  `PaperLib.InnerProductSpace.IsSphereRadialPositiveDefinite.of_le`,
  `PaperLib.InnerProductSpace.IsSphereRadialPositiveDefinite.const_mul`,
  `PaperLib.InnerProductSpace.IsSphereRadialPositiveDefinite.add`,
  `PaperLib.InnerProductSpace.IsSphereRadialPositiveDefinite.mul`,
  `PaperLib.InnerProductSpace.IsSphereRadialPositiveDefinite.tsum`,
  `PaperLib.InnerProductSpace.IsSphereRadialPositiveDefinite.of_mul`.
* `PaperLib.InnerProductSpace.sphereRadialSchoenbergFun`,
  `PaperLib.InnerProductSpace.sphereRadialSchoenbergFun_def`,
  `PaperLib.InnerProductSpace.continuousOn_sphereRadialSchoenbergFun`,
  `PaperLib.InnerProductSpace.IsSphereRadialPositiveDefinite`
    `.isRadialPositiveDefinite_schoenbergFun`,
  `PaperLib.InnerProductSpace.IsSphereRadialPositiveDefinite.summable_schoenbergFun_eval_zero`,
  `PaperLib.InnerProductSpace.IsSphereRadialPositiveDefinite.hasSum_schoenbergFun`,
  `PaperLib.InnerProductSpace.IsSphereRadialPositiveDefinite.tsum_schoenbergFun_eq`,
  `PaperLib.InnerProductSpace.sphereRadialSchoenbergFun_tsum`,
  `PaperLib.InnerProductSpace.isSphereRadialPositiveDefinite_tsum_renormGegenbauerPoly`,
  `PaperLib.InnerProductSpace`
    `.isSphereRadialPositiveDefinite_iff_existsUnique_tsum_renormGegenbauer`.

## References

* Christian Berg and Emilio Porcu, *From Schoenberg Coefficients to Schoenberg Functions*,
  Constructive Approximation (2016), `doi:10.1007/s00365-016-9323-9`.
* J. C. Guella, V. A. Menegatto, and A. P. Peron, *An extension of a theorem of Schoenberg to
  products of spheres*, Banach Journal of Mathematical Analysis (2016),
  `doi:10.1215/17358787-3649260`.
* Helmut Groemer, *Geometric Applications of Fourier Series and Spherical Harmonics*, Cambridge
  University Press, 1996, `doi:10.1017/cbo9780511530005`.
* Kendall Atkinson and Weimin Han, *Spherical Harmonics and Approximations on the Unit Sphere: An
  Introduction*, Springer, 2012, `doi:10.1007/978-3-642-25983-8`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Polynomial PaperLib.Real Polynomial Set
open TauCeti.Probability
open scoped Matrix Nat RealInnerProductSpace Topology

namespace PaperLib.InnerProductSpace

open _root_.InnerProductSpace

/-! ### Definition, marginals, and closure properties of `IsSphereRadialPositiveDefinite` -/

/-- The class $\mathcal{P}(\mathbb{S}^d \times \mathbb{R}^k)$ of continuous isotropic
positive-definite functions on product spaces: `Function.uncurry Φ` is continuous on
`[-1, 1] × [0, ∞)` and `((x, y), (x', y')) ↦ Φ ⟪x, x'⟫ ‖y - y'‖` is real positive semidefinite
on `S^d × ℝ^k`. -/
@[expose] def IsSphereRadialPositiveDefinite (d k : ℕ) (Φ : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry Φ) (Icc (-1 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∧
    Matrix.PosSemidef fun p q :
        sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 × EuclideanSpace ℝ (Fin k) ↦
      Φ ⟪p.1.1, q.1.1⟫ ‖p.2 - q.2‖

/-- Unfolding formula for `PaperLib.InnerProductSpace.IsSphereRadialPositiveDefinite`. -/
theorem isSphereRadialPositiveDefinite_def (d k : ℕ) (Φ : ℝ → ℝ → ℝ) :
    IsSphereRadialPositiveDefinite d k Φ ↔
      ContinuousOn (Function.uncurry Φ) (Icc (-1 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∧
        Matrix.PosSemidef fun p q :
            sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 × EuclideanSpace ℝ (Fin k) ↦
          Φ ⟪p.1.1, q.1.1⟫ ‖p.2 - q.2‖ :=
  Iff.rfl

/-- Finite-quadratic-form characterization of
`PaperLib.InnerProductSpace.IsSphereRadialPositiveDefinite`. -/
theorem isSphereRadialPositiveDefinite_iff_forall (d k : ℕ) (Φ : ℝ → ℝ → ℝ) :
    IsSphereRadialPositiveDefinite d k Φ ↔
      ContinuousOn (Function.uncurry Φ) (Icc (-1 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∧
        ∀ {ι : Type*} [Fintype ι] (c : ι → ℝ)
            (x : ι → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
            (y : ι → EuclideanSpace ℝ (Fin k)),
          0 ≤ ∑ i, ∑ j, c i * c j * Φ ⟪(x i).1, (x j).1⟫ ‖y i - y j‖ := by
  rw [isSphereRadialPositiveDefinite_def, TauCeti.posSemidef_iff_finite_sum]
  constructor
  · rintro ⟨hc, -, hpos⟩
    refine ⟨hc, fun c x y ↦ (hpos (fun i ↦ (x i, y i)) c).trans_eq ?_⟩
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_trivial]; ring
  · rintro ⟨hc, hpos⟩
    refine ⟨hc, fun a b ↦ by simp [real_inner_comm, norm_sub_rev], fun v c ↦
      (hpos c (fun i ↦ (v i).1) (fun i ↦ (v i).2)).trans_eq ?_⟩
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_trivial]; ring

private lemma prod_inner_sphere_mem_Icc {d : ℕ}
    (x y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ⟪x.1, y.1⟫ ∈ Icc (-1 : ℝ) 1 := by
  have hcs := abs_real_inner_le_norm x.1 y.1
  rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one] at hcs
  exact abs_le.mp hcs

/-- Spherical marginal at `t = 0`: if `Φ ∈ P(S^d × ℝ^k)`, then `x ↦ Φ x 0` lies in
`IsSpherePositiveDefinite d`. -/
theorem IsSphereRadialPositiveDefinite.sphere_zero {d k : ℕ} {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsSphereRadialPositiveDefinite d k Φ) :
    IsSpherePositiveDefinite d fun x ↦ Φ x 0 := by
  have hcont : ContinuousOn (fun x : ℝ ↦ Φ x 0) (Icc (-1 : ℝ) 1) :=
    hΦ.1.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
      mk_mem_prod hx self_mem_Ici
  refine ⟨hcont, ?_⟩
  let ι : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 × EuclideanSpace ℝ (Fin k) := fun u ↦ (u, 0)
  have heq : (fun u v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ Φ ⟪u.1, v.1⟫ 0) =
      Matrix.submatrix (fun p q : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ×
          EuclideanSpace ℝ (Fin k) ↦ Φ ⟪p.1.1, q.1.1⟫ ‖p.2 - q.2‖) ι ι := by
    ext u v
    dsimp only [Matrix.submatrix, ι]
    simp
  rw [heq]
  exact hΦ.2.submatrix ι

/-- Euclidean radial marginal at `x = 1`: if `Φ ∈ P(S^d × ℝ^k)`, then `t ↦ Φ 1 t` lies in
`IsRadialPositiveDefinite k`. -/
theorem IsSphereRadialPositiveDefinite.radial_one {d k : ℕ} {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsSphereRadialPositiveDefinite d k Φ) :
    IsRadialPositiveDefinite k fun t ↦ Φ 1 t := by
  have hcont : ContinuousOn (fun t : ℝ ↦ Φ 1 t) (Ici (0 : ℝ)) :=
    hΦ.1.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦
      mk_mem_prod (by norm_num) ht
  refine ⟨hcont, ?_⟩
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let ι : EuclideanSpace ℝ (Fin k) →
      sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 × EuclideanSpace ℝ (Fin k) := fun y ↦ (e₀, y)
  have heq : (fun y₁ y₂ : EuclideanSpace ℝ (Fin k) ↦ Φ 1 ‖y₁ - y₂‖) =
      Matrix.submatrix (fun p q : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ×
          EuclideanSpace ℝ (Fin k) ↦ Φ ⟪p.1.1, q.1.1⟫ ‖p.2 - q.2‖) ι ι := by
    ext y₁ y₂
    have hself : ⟪e₀.1, e₀.1⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere e₀, one_pow]
    dsimp only [Matrix.submatrix, ι]
    rw [hself]
    rfl
  rw [heq]
  exact hΦ.2.submatrix ι

/-- Nonnegativity at `(1, 0)` for `IsSphereRadialPositiveDefinite d k Φ`. -/
theorem IsSphereRadialPositiveDefinite.nonneg_eval_one_zero {d k : ℕ} {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsSphereRadialPositiveDefinite d k Φ) : 0 ≤ Φ 1 0 :=
  hΦ.sphere_zero.nonneg_eval_one

private lemma exists_norm_eq_euclid {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    ∃ y : EuclideanSpace ℝ (Fin k), ‖y‖ = t := by
  refine ⟨EuclideanSpace.single ⟨0, hk⟩ t, ?_⟩
  simp [EuclideanSpace.single, PiLp.norm_single, abs_of_nonneg ht]

private lemma exists_sphere_inner_eq_prod {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ∃ u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ⟪u.1, (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (d + 1)))⟫ = x := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let e₀ : E := EuclideanSpace.single 0 1
  let i₁ : Fin (d + 1) := ⟨1, by omega⟩
  let e₁ : E := EuclideanSpace.single i₁ 1
  have hne : (0 : Fin (d + 1)) ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    simp [i₁] at this
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀, E]
  have he1_norm : ‖e₁‖ = 1 := by simp [e₁, E]
  have horth : ⟪e₀, e₁⟫ = 0 := by
    rw [EuclideanSpace.inner_single_left]
    simp [e₁, hne]
  let u₀ : E := x • e₀ + _root_.Real.sqrt (1 - x ^ 2) • e₁
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hnorm_sq : ‖u₀‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      horth, mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul, _root_.Real.norm_eq_abs,
      _root_.Real.norm_eq_abs, he0_norm, he1_norm, mul_one, mul_one, sq_abs, sq_abs,
      _root_.Real.sq_sqrt h1x]
    ring
  have hnorm : ‖u₀‖ = 1 := by nlinarith [norm_nonneg u₀]
  refine ⟨⟨u₀, mem_sphere_zero_iff_norm.mpr hnorm⟩, ?_⟩
  rw [inner_add_left, inner_smul_left, inner_smul_left, starRingEnd_apply, star_trivial,
    starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, he0_norm, one_pow, mul_one,
    real_inner_comm, horth, mul_zero, add_zero]

/-- Uniform bound `|Φ x t| ≤ Φ 1 0` on `[-1, 1] × [0, ∞)` when `1 ≤ d` and `1 ≤ k`. -/
theorem IsSphereRadialPositiveDefinite.abs_le_eval_one_zero {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {Φ : ℝ → ℝ → ℝ} (hΦ : IsSphereRadialPositiveDefinite d k Φ) {x t : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) (ht : 0 ≤ t) : |Φ x t| ≤ Φ 1 0 := by
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨u, hu⟩ := exists_sphere_inner_eq_prod hd hx
  obtain ⟨y, hy⟩ := exists_norm_eq_euclid hk ht
  have hcs := hΦ.2.normSq_le (u, y) (e₀, 0)
  have hu' : ⟪u.1, e₀.1⟫ = x := hu
  simp only [sub_zero, hy, hu', real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u,
    norm_eq_of_mem_sphere e₀, one_pow, sub_self, norm_zero, RCLike.re_to_real,
    RCLike.normSq_to_real, ← sq] at hcs
  have hsq : |Φ x t| ^ 2 ≤ (Φ 1 0) ^ 2 := by rwa [sq_abs]
  exact le_of_sq_le_sq hsq hΦ.nonneg_eval_one_zero

/-- Dimension monotonicity `P(S^{d₂} × ℝ^{k₂}) ⊆ P(S^{d₁} × ℝ^{k₁})` for `d₁ ≤ d₂` and `k₁ ≤ k₂`.
-/
theorem IsSphereRadialPositiveDefinite.of_le {d₁ d₂ k₁ k₂ : ℕ} (hd : d₁ ≤ d₂) (hk : k₁ ≤ k₂)
    {Φ : ℝ → ℝ → ℝ} (hΦ : IsSphereRadialPositiveDefinite d₂ k₂ Φ) :
    IsSphereRadialPositiveDefinite d₁ k₁ Φ := by
  let ιs₀ : EuclideanSpace ℝ (Fin (d₁ + 1)) → EuclideanSpace ℝ (Fin (d₂ + 1)) := fun x ↦
    (WithLp.equiv 2 (Fin (d₂ + 1) → ℝ)).symm fun j ↦
      if h : (j : ℕ) < d₁ + 1 then x ⟨j, h⟩ else 0
  have hinner (x y : EuclideanSpace ℝ (Fin (d₁ + 1))) : ⟪ιs₀ x, ιs₀ y⟫ = ⟪x, y⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    have hL : (∑ j : Fin (d₂ + 1), (ιs₀ y) j * (ιs₀ x) j) =
        ∑ n ∈ Finset.range (d₂ + 1), if h : n < d₁ + 1 then y ⟨n, h⟩ * x ⟨n, h⟩ else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [ιs₀]
      split_ifs <;> simp
    have hR : (∑ i : Fin (d₁ + 1), y i * x i) =
        ∑ n ∈ Finset.range (d₁ + 1), if h : n < d₁ + 1 then y ⟨n, h⟩ * x ⟨n, h⟩ else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [i.isLt]
    rw [hL, hR, show d₂ + 1 = (d₁ + 1) + (d₂ - d₁) by omega, Finset.sum_range_add]
    have hzero : ∑ n ∈ Finset.range (d₂ - d₁),
        (if h : (d₁ + 1) + n < d₁ + 1 then y ⟨(d₁ + 1) + n, h⟩ * x ⟨(d₁ + 1) + n, h⟩ else 0) =
          0 := Finset.sum_eq_zero fun n _ ↦ dite_eq_right (by omega)
    rw [hzero, add_zero]
  let ιs : sphere (0 : EuclideanSpace ℝ (Fin (d₁ + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 := fun u ↦
    ⟨ιs₀ u.1, mem_sphere_zero_iff_norm.mpr <| by
      have hsq : ‖ιs₀ u.1‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, hinner, real_inner_self_eq_norm_sq,
          norm_eq_of_mem_sphere u, one_pow]
      nlinarith [norm_nonneg (ιs₀ u.1)]⟩
  let ιr : EuclideanSpace ℝ (Fin k₁) → EuclideanSpace ℝ (Fin k₂) := fun x ↦
    (WithLp.equiv 2 (Fin k₂ → ℝ)).symm fun j ↦
      if h : (j : ℕ) < k₁ then x ⟨j, h⟩ else 0
  have hnorm (x y : EuclideanSpace ℝ (Fin k₁)) : ‖ιr x - ιr y‖ = ‖x - y‖ := by
    have hsq : ‖ιr x - ιr y‖ ^ 2 = ‖x - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hsub (j : Fin k₂) :
          ((ιr x - ιr y) j) ^ 2 = if h : (j : ℕ) < k₁ then ((x - y) ⟨j, h⟩) ^ 2 else 0 := by
        dsimp [ιr]; split_ifs <;> simp
      simp_rw [_root_.Real.norm_eq_abs, sq_abs, hsub]
      have hL : (∑ j : Fin k₂, if h : (j : ℕ) < k₁ then ((x - y) ⟨j, h⟩) ^ 2 else 0) =
          ∑ n ∈ Finset.range k₂, if h : n < k₁ then ((x - y) ⟨n, h⟩) ^ 2 else 0 :=
        Fin.sum_univ_eq_sum_range (fun n ↦ if h : n < k₁ then ((x - y) ⟨n, h⟩) ^ 2 else 0) k₂
      have hR : (∑ i : Fin k₁, ((x - y) i) ^ 2) =
          ∑ n ∈ Finset.range k₁, if h : n < k₁ then ((x - y) ⟨n, h⟩) ^ 2 else 0 := by
        rw [← Fin.sum_univ_eq_sum_range (fun n ↦ if h : n < k₁ then ((x - y) ⟨n, h⟩) ^ 2 else 0) k₁]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
      rw [hL, hR, show k₂ = k₁ + (k₂ - k₁) by omega, Finset.sum_range_add]
      have hzero : ∑ n ∈ Finset.range (k₂ - k₁),
          (if h : k₁ + n < k₁ then ((x - y) ⟨k₁ + n, h⟩) ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun n _ ↦ dite_eq_right (by omega)
      rw [hzero, add_zero]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  let ι : sphere (0 : EuclideanSpace ℝ (Fin (d₁ + 1))) 1 × EuclideanSpace ℝ (Fin k₁) →
      sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 × EuclideanSpace ℝ (Fin k₂) :=
    Prod.map ιs ιr
  refine ⟨hΦ.1, ?_⟩
  have heq : (fun p q : sphere (0 : EuclideanSpace ℝ (Fin (d₁ + 1))) 1 × EuclideanSpace ℝ (Fin k₁) ↦
      Φ ⟪p.1.1, q.1.1⟫ ‖p.2 - q.2‖) =
      Matrix.submatrix (fun p q : sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 ×
          EuclideanSpace ℝ (Fin k₂) ↦ Φ ⟪p.1.1, q.1.1⟫ ‖p.2 - q.2‖) ι ι := by
    ext p q
    change Φ ⟪p.1.1, q.1.1⟫ ‖p.2 - q.2‖ = Φ ⟪ιs₀ p.1.1, ιs₀ q.1.1⟫ ‖ιr p.2 - ιr q.2‖
    rw [hinner, hnorm]
  rw [heq]
  exact hΦ.2.submatrix ι

/-- Nonnegative scalar multiplication preserves `IsSphereRadialPositiveDefinite`. -/
theorem IsSphereRadialPositiveDefinite.const_mul {d k : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {Φ : ℝ → ℝ → ℝ} (hΦ : IsSphereRadialPositiveDefinite d k Φ) :
    IsSphereRadialPositiveDefinite d k fun x t ↦ c * Φ x t := by
  refine (isSphereRadialPositiveDefinite_iff_forall.{0} d k _).mpr
    ⟨continuousOn_const.mul hΦ.1, fun v x y ↦ ?_⟩
  have hpos := ((isSphereRadialPositiveDefinite_iff_forall.{0} d k Φ).mp hΦ).2 v x y
  have h := mul_nonneg hc hpos
  simp only [Finset.mul_sum] at h
  exact h.trans_eq <| Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Addition preserves `IsSphereRadialPositiveDefinite`. -/
theorem IsSphereRadialPositiveDefinite.add {d k : ℕ} {Φ₁ Φ₂ : ℝ → ℝ → ℝ}
    (hΦ₁ : IsSphereRadialPositiveDefinite d k Φ₁)
    (hΦ₂ : IsSphereRadialPositiveDefinite d k Φ₂) :
    IsSphereRadialPositiveDefinite d k fun x t ↦ Φ₁ x t + Φ₂ x t := by
  refine ⟨hΦ₁.1.add hΦ₂.1, ?_⟩
  have heq : (fun p q : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 × EuclideanSpace ℝ (Fin k) ↦
        Φ₁ ⟪p.1.1, q.1.1⟫ ‖p.2 - q.2‖ + Φ₂ ⟪p.1.1, q.1.1⟫ ‖p.2 - q.2‖) =
      (fun p q ↦ Φ₁ ⟪p.1.1, q.1.1⟫ ‖p.2 - q.2‖) +
        (fun p q ↦ Φ₂ ⟪p.1.1, q.1.1⟫ ‖p.2 - q.2‖) := rfl
  rw [heq]
  exact hΦ₁.2.add hΦ₂.2

/-- Pointwise (Schur/Hadamard) product preserves `IsSphereRadialPositiveDefinite`. -/
theorem IsSphereRadialPositiveDefinite.mul {d k : ℕ} {Φ₁ Φ₂ : ℝ → ℝ → ℝ}
    (hΦ₁ : IsSphereRadialPositiveDefinite d k Φ₁)
    (hΦ₂ : IsSphereRadialPositiveDefinite d k Φ₂) :
    IsSphereRadialPositiveDefinite d k fun x t ↦ Φ₁ x t * Φ₂ x t :=
  ⟨hΦ₁.1.mul hΦ₂.1, hΦ₁.2.hadamard hΦ₂.2⟩

/-- Separable product `Φ x t = ψ x * f t` belongs to `IsSphereRadialPositiveDefinite d k`
whenever `ψ ∈ IsSpherePositiveDefinite d` and `f ∈ IsRadialPositiveDefinite k`. -/
theorem IsSphereRadialPositiveDefinite.of_mul {d k : ℕ} {ψ f : ℝ → ℝ}
    (hψ : IsSpherePositiveDefinite d ψ) (hf : IsRadialPositiveDefinite k f) :
    IsSphereRadialPositiveDefinite d k fun x t ↦ ψ x * f t := by
  have h1 : IsSphereRadialPositiveDefinite d k fun x _ ↦ ψ x :=
    ⟨hψ.1.comp continuousOn_fst (fun _ hp ↦ hp.1), hψ.2.submatrix Prod.fst⟩
  have h2 : IsSphereRadialPositiveDefinite d k fun _ t ↦ f t :=
    ⟨hf.1.comp continuousOn_snd (fun _ hp ↦ hp.2), hf.2.submatrix Prod.snd⟩
  exact h1.mul h2

/-- Uniformly convergent series of `IsSphereRadialPositiveDefinite d k` functions remains in
`IsSphereRadialPositiveDefinite d k`. -/
theorem IsSphereRadialPositiveDefinite.tsum {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {Φ : ℕ → ℝ → ℝ → ℝ} (hΦ : ∀ n, IsSphereRadialPositiveDefinite d k (Φ n))
    (hsum : Summable fun n : ℕ ↦ Φ n 1 0) :
    IsSphereRadialPositiveDefinite d k fun x t ↦ ∑' n : ℕ, Φ n x t := by
  have hunif : TendstoUniformlyOn (fun N p ↦ ∑ n ∈ Finset.range N, Φ n p.1 p.2)
      (fun p : ℝ × ℝ ↦ ∑' n : ℕ, Φ n p.1 p.2) atTop (Icc (-1 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
    tendstoUniformlyOn_tsum_nat hsum fun n p hp ↦ by
      rw [_root_.Real.norm_eq_abs]
      exact (hΦ n).abs_le_eval_one_zero hd hk hp.1 hp.2
  have hcont : ContinuousOn (Function.uncurry fun x t ↦ ∑' n : ℕ, Φ n x t)
      (Icc (-1 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
    hunif.continuousOn (Frequently.of_forall fun N ↦
      continuousOn_finsetSum (Finset.range N) fun n _ ↦ (hΦ n).1)
  refine (isSphereRadialPositiveDefinite_iff_forall.{0} d k _).mpr ⟨hcont, fun c x y ↦ ?_⟩
  have hfin (N : ℕ) :
      0 ≤ ∑ i, ∑ j, c i * c j * ∑ n ∈ Finset.range N, Φ n ⟪(x i).1, (x j).1⟫ ‖y i - y j‖ := by
    have hsum_n :
        0 ≤ ∑ n ∈ Finset.range N, ∑ i, ∑ j, c i * c j * Φ n ⟪(x i).1, (x j).1⟫ ‖y i - y j‖ :=
      Finset.sum_nonneg fun n _ ↦
        ((isSphereRadialPositiveDefinite_iff_forall.{0} d k _).mp (hΦ n)).2 c x y
    refine hsum_n.trans_eq ?_
    simp_rw [Finset.mul_sum, Finset.sum_comm (s := Finset.range N)]
  have hterm (i j : _) :
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, Φ n ⟪(x i).1, (x j).1⟫ ‖y i - y j‖)
        atTop (𝓝 (∑' n : ℕ, Φ n ⟪(x i).1, (x j).1⟫ ‖y i - y j‖)) := by
    have hs : Summable fun n : ℕ ↦ Φ n ⟪(x i).1, (x j).1⟫ ‖y i - y j‖ :=
      Summable.of_norm_bounded hsum fun n ↦ by
        rw [_root_.Real.norm_eq_abs]
        exact (hΦ n).abs_le_eval_one_zero hd hk (prod_inner_sphere_mem_Icc (x i) (x j))
          (norm_nonneg _)
    exact hs.hasSum.tendsto_sum_nat
  exact ge_of_tendsto (tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
    tendsto_const_nhds.mul (hterm i j)) (Eventually.of_forall hfin)

/-! ### `d`-Schoenberg coefficient functions and Berg–Porcu characterization theorem -/

/-- The `n`-th Szegő `d`-Schoenberg coefficient function associated with `Φ : ℝ → ℝ → ℝ`,
given for `t ≥ 0` by `f_n^d(t) = sphereRenormGegenbauerCoeff d (Φ · t) n`. -/
@[expose] def sphereRadialSchoenbergFun (d : ℕ) (Φ : ℝ → ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  sphereRenormGegenbauerCoeff d (fun x ↦ Φ x t) n

/-- Unfolding formula for `PaperLib.InnerProductSpace.sphereRadialSchoenbergFun`. -/
theorem sphereRadialSchoenbergFun_def (d : ℕ) (Φ : ℝ → ℝ → ℝ) (n : ℕ) (t : ℝ) :
    sphereRadialSchoenbergFun d Φ n t = sphereRenormGegenbauerCoeff d (fun x ↦ Φ x t) n :=
  rfl

private lemma continuousOn_schoenbergCoeff_aux {d : ℕ} (hd : 1 ≤ d) {Φ : ℝ → ℝ → ℝ}
    (hΦc : ContinuousOn (Function.uncurry Φ) (Icc (-1 : ℝ) 1 ×ˢ Ici (0 : ℝ))) (n : ℕ) :
    ContinuousOn (sphereRadialSchoenbergFun d Φ n) (Ici (0 : ℝ)) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let S := sphere (0 : E) 1
  let σ : Measure S := uniformSphereMeasure E
  let e₀ : S := ⟨EuclideanSpace.single 0 1, by simp [S, E]⟩
  have hfn_eq (t : ℝ) : sphereRadialSchoenbergFun d Φ n t =
      (((renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval 1)⁻¹ *
        (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ)) *
        ∫ u : S, Φ ⟪u.1, e₀.1⟫ t * (sphericalGegenbauerPoly ℝ (d + 1) n).eval ⟪u.1, e₀.1⟫ ∂σ := by
    rw [sphereRadialSchoenbergFun_def, sphereRenormGegenbauerCoeff_def, sphereGegenbauerCoeff_def]
    ring
  rw [show sphereRadialSchoenbergFun d Φ n = fun t ↦
      (((renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval 1)⁻¹ *
        (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ)) *
        ∫ u : S, Φ ⟪u.1, e₀.1⟫ t * (sphericalGegenbauerPoly ℝ (d + 1) n).eval ⟪u.1, e₀.1⟫ ∂σ
      from funext hfn_eq]
  refine continuousOn_const.mul ?_
  intro t₀ ht₀
  let K : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) (t₀ + 1)
  have hK_sub : K ⊆ Icc (-1 : ℝ) 1 ×ˢ Ici (0 : ℝ) :=
    Set.prod_mono Subset.rfl fun t ht ↦ ht.1
  have hK_cpt : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hK_cpt.exists_bound_of_continuousOn (hΦc.mono hK_sub)
  set M : ℝ := max M₀ 0
  let I : Set ℝ := Icc (0 : ℝ) (t₀ + 1)
  have hI_mem : I ∈ 𝓝[Ici (0 : ℝ)] t₀ :=
    mem_nhdsWithin.mpr ⟨Iio (t₀ + 1), isOpen_Iio, lt_add_one t₀, fun t ⟨ht1, ht2⟩ ↦ ⟨ht2, ht1.le⟩⟩
  have hcont_I : ContinuousOn (fun t : ℝ ↦
      ∫ u : S, Φ ⟪u.1, e₀.1⟫ t * (sphericalGegenbauerPoly ℝ (d + 1) n).eval ⟪u.1, e₀.1⟫ ∂σ) I := by
    refine continuousOn_of_dominated (bound := fun _ ↦ M) ?_ ?_ (integrable_const M) ?_
    · intro t ht
      have h1 : Continuous fun u : S ↦ Φ ⟪u.1, e₀.1⟫ t :=
        (hΦc.mono hK_sub).comp_continuous
          ((continuous_subtype_val.inner continuous_const).prodMk continuous_const)
          fun u ↦ ⟨prod_inner_sphere_mem_Icc u e₀, ht⟩
      exact (h1.mul (by fun_prop)).aestronglyMeasurable
    · intro t ht
      refine ae_of_all _ fun u ↦ ?_
      rw [_root_.Real.norm_eq_abs, abs_mul]
      have hbd_Φ : |Φ ⟪u.1, e₀.1⟫ t| ≤ M := by
        have hb := hM₀ (⟪u.1, e₀.1⟫, t) ⟨prod_inner_sphere_mem_Icc u e₀, ht⟩
        rw [Function.uncurry_apply_pair, _root_.Real.norm_eq_abs] at hb
        exact hb.trans (le_max_left _ _)
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (abs_sphericalGegenbauerPoly_eval_le hd n (prod_inner_sphere_mem_Icc u e₀))).trans hbd_Φ
    · refine ae_of_all _ fun u ↦ ?_
      have h1 : ContinuousOn (fun t : ℝ ↦ Φ ⟪u.1, e₀.1⟫ t) I :=
        (hΦc.mono hK_sub).comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦
          ⟨prod_inner_sphere_mem_Icc u e₀, ht⟩
      exact h1.mul continuousOn_const
  exact (hcont_I t₀ ⟨ht₀, by linarith [show (0 : ℝ) ≤ t₀ from ht₀]⟩).mono_left
    (nhdsWithin_le_of_mem hI_mem)

/-- Continuity of `sphereRadialSchoenbergFun d Φ n` on `[0, ∞)` when `Φ` is continuous on
`[-1, 1] × [0, ∞)` and `1 ≤ d`. -/
theorem continuousOn_sphereRadialSchoenbergFun {d : ℕ} (hd : 1 ≤ d)
    {Φ : ℝ → ℝ → ℝ}
    (hΦc : ContinuousOn (Function.uncurry Φ) (Icc (-1 : ℝ) 1 ×ˢ Ici (0 : ℝ))) (n : ℕ) :
    ContinuousOn (sphereRadialSchoenbergFun d Φ n) (Ici (0 : ℝ)) :=
  continuousOn_schoenbergCoeff_aux hd hΦc n

private lemma sphereRenormGegenbauerCoeff_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    {g : ι → ℝ → ℝ} (hg : ∀ i ∈ s, ContinuousOn (g i) (Icc (-1 : ℝ) 1)) (n : ℕ) :
    sphereRenormGegenbauerCoeff d (fun x ↦ ∑ i ∈ s, g i x) n =
      ∑ i ∈ s, sphereRenormGegenbauerCoeff d (g i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_c : ContinuousOn (g a) (Icc (-1 : ℝ) 1) := hg a (Finset.mem_insert_self a s)
    have hs_c : ContinuousOn (fun x ↦ ∑ i ∈ s, g i x) (Icc (-1 : ℝ) 1) :=
      continuousOn_finsetSum s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [sphereRenormGegenbauerCoeff_add ha_c hs_c n,
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- Each `d`-Schoenberg coefficient function `sphereRadialSchoenbergFun d Φ n` belongs to
`IsRadialPositiveDefinite k` when `Φ ∈ IsSphereRadialPositiveDefinite d k` (`1 ≤ d`). -/
theorem IsSphereRadialPositiveDefinite.isRadialPositiveDefinite_schoenbergFun {d k : ℕ}
    (hd : 1 ≤ d) {Φ : ℝ → ℝ → ℝ} (hΦ : IsSphereRadialPositiveDefinite d k Φ) (n : ℕ) :
    IsRadialPositiveDefinite k (sphereRadialSchoenbergFun d Φ n) := by
  refine (isRadialPositiveDefinite_iff_forall.{0} k _).mpr
    ⟨continuousOn_sphereRadialSchoenbergFun hd hΦ.1 n, fun c y ↦ ?_⟩
  let ψ : ℝ → ℝ := fun x ↦ ∑ i, ∑ j, c i * c j * Φ x ‖y i - y j‖
  have hψ_cont : ContinuousOn ψ (Icc (-1 : ℝ) 1) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦
      continuousOn_finsetSum Finset.univ fun j _ ↦
        continuousOn_const.mul (hΦ.1.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
          mk_mem_prod hx (norm_nonneg _))
  have hψ_pd : IsSpherePositiveDefinite d ψ := by
    refine (isSpherePositiveDefinite_iff_forall.{0} d ψ).mpr ⟨hψ_cont, fun α u ↦ ?_⟩
    have hquad := ((isSphereRadialPositiveDefinite_iff_forall.{0} d k Φ).mp hΦ).2
      (fun p : _ × _ ↦ α p.1 * c p.2) (fun p ↦ u p.1) (fun p ↦ y p.2)
    refine hquad.trans_eq ?_
    simp only [ψ, Finset.mul_sum]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_sub_rev (y j) (y q)]
    ring
  have hnonneg : 0 ≤ sphereRenormGegenbauerCoeff d ψ n :=
    sphereRenormGegenbauerCoeff_nonneg hd hψ_pd n
  have hlin : sphereRenormGegenbauerCoeff d ψ n =
      ∑ i, ∑ j, c i * c j * sphereRadialSchoenbergFun d Φ n ‖y i - y j‖ := by
    have hij_cont (i j : _) : ContinuousOn (fun x ↦ c i * c j * Φ x ‖y i - y j‖) (Icc (-1 : ℝ) 1) :=
      continuousOn_const.mul (hΦ.1.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
        mk_mem_prod hx (norm_nonneg _))
    have hi_cont (i : _) :
        ContinuousOn (fun x ↦ ∑ j, c i * c j * Φ x ‖y i - y j‖) (Icc (-1 : ℝ) 1) :=
      continuousOn_finsetSum Finset.univ fun j _ ↦ hij_cont i j
    change sphereRenormGegenbauerCoeff d (fun x ↦ ∑ i, ∑ j, c i * c j * Φ x ‖y i - y j‖) n = _
    rw [sphereRenormGegenbauerCoeff_finset_sum Finset.univ (fun i _ ↦ hi_cont i) n]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sphereRenormGegenbauerCoeff_finset_sum Finset.univ (fun j _ ↦ hij_cont i j) n]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sphereRenormGegenbauerCoeff_const_mul, sphereRadialSchoenbergFun_def]
  rwa [hlin] at hnonneg

/-- Trace summability `Summable (fun n ↦ sphereRadialSchoenbergFun d Φ n 0 * C_n^{(d-1)/2}(1))`
for `Φ ∈ IsSphereRadialPositiveDefinite d k` (`1 ≤ d`). -/
theorem IsSphereRadialPositiveDefinite.summable_schoenbergFun_eval_zero {d k : ℕ} (hd : 1 ≤ d)
    {Φ : ℝ → ℝ → ℝ} (hΦ : IsSphereRadialPositiveDefinite d k Φ) :
    Summable fun n : ℕ ↦
      sphereRadialSchoenbergFun d Φ n 0 *
        (renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval 1 :=
  summable_sphereRenormGegenbauerCoeff hd hΦ.sphere_zero

/-- Pointwise convergence of the `d`-Schoenberg Gegenbauer expansion of `Φ ∈ P(S^d × ℝ^k)`
for all `1 ≤ d`, `1 ≤ k`, `x ∈ [-1, 1]`, and `0 ≤ t`. -/
theorem IsSphereRadialPositiveDefinite.hasSum_schoenbergFun {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {Φ : ℝ → ℝ → ℝ} (hΦ : IsSphereRadialPositiveDefinite d k Φ) {x t : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) (ht : 0 ≤ t) :
    HasSum (fun n : ℕ ↦
      sphereRadialSchoenbergFun d Φ n t *
        (renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval x) (Φ x t) := by
  have hlam : 0 ≤ ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have h0 : HasSum (fun n : ℕ ↦
      sphereRadialSchoenbergFun d Φ n 0 *
        (renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval x) (Φ x 0) :=
    hasSum_sphereRenormGegenbauerCoeff hd hΦ.sphere_zero hx
  have ht_cont : ContinuousOn (fun u : ℝ ↦ Φ u t) (Icc (-1 : ℝ) 1) :=
    hΦ.1.comp (continuousOn_id.prodMk continuousOn_const) fun u hu ↦ mk_mem_prod hu ht
  have hcoeff_eq (n : ℕ) : sphereRenormGegenbauerCoeff d (fun u ↦ Φ u 0 + Φ u t) n =
      sphereRadialSchoenbergFun d Φ n 0 + sphereRadialSchoenbergFun d Φ n t := by
    rw [sphereRenormGegenbauerCoeff_add hΦ.sphere_zero.1 ht_cont n,
      sphereRadialSchoenbergFun_def, sphereRadialSchoenbergFun_def]
  have hg_cont : ContinuousOn (fun u : ℝ ↦ Φ u 0 + Φ u t) (Icc (-1 : ℝ) 1) :=
    hΦ.sphere_zero.1.add ht_cont
  have hg_nn : ∀ n : ℕ, 0 ≤ sphereGegenbauerCoeff d (fun u : ℝ ↦ Φ u 0 + Φ u t) n := by
    intro n
    have habs : |sphereRadialSchoenbergFun d Φ n t| ≤ sphereRadialSchoenbergFun d Φ n 0 :=
      (hΦ.isRadialPositiveDefinite_schoenbergFun hd n).abs_le_eval_zero hk ht
    have hrenorm_nn : 0 ≤ sphereRenormGegenbauerCoeff d (fun u : ℝ ↦ Φ u 0 + Φ u t) n := by
      rw [hcoeff_eq]
      linarith [(abs_le.mp habs).1]
    have hc_pos := eval_one_renormGegenbauerPoly_pos hlam n
    rw [sphereRenormGegenbauerCoeff_def] at hrenorm_nn
    have hmul := mul_nonneg hc_pos.le hrenorm_nn
    rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hmul
  have hg_has := (hasSum_sphereGegenbauerCoeff_of_nonneg hd hg_cont hg_nn).2 x hx
  have hg_has' : HasSum (fun n : ℕ ↦
      (sphereRadialSchoenbergFun d Φ n 0 + sphereRadialSchoenbergFun d Φ n t) *
        (renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval x) (Φ x 0 + Φ x t) := by
    refine hg_has.congr_fun fun n ↦ ?_
    have hc_pos := eval_one_renormGegenbauerPoly_pos hlam n
    have hr := congrArg (eval x) (renormGegenbauerPoly_eq_C_mul_sphericalGegenbauerPoly hd n)
    simp only [eval_mul, eval_C] at hr
    rw [← hcoeff_eq n, sphereRenormGegenbauerCoeff_def, hr]
    field_simp [hc_pos.ne']
  have hsub := hg_has'.sub h0
  simp only [add_mul, add_sub_cancel_left] at hsub
  exact hsub

/-- `tsum` form of `IsSphereRadialPositiveDefinite.hasSum_schoenbergFun`. -/
theorem IsSphereRadialPositiveDefinite.tsum_schoenbergFun_eq {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {Φ : ℝ → ℝ → ℝ} (hΦ : IsSphereRadialPositiveDefinite d k Φ) {x t : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) (ht : 0 ≤ t) :
    (∑' n : ℕ,
      sphereRadialSchoenbergFun d Φ n t *
        (renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval x) = Φ x t :=
  (hΦ.hasSum_schoenbergFun hd hk hx ht).tsum_eq

/-- Uniqueness of the `d`-Schoenberg sequence: any sequence `f : ℕ → ℝ → ℝ` in
`IsRadialPositiveDefinite k` with `∑' n, f n 0 * C_n^{(d-1)/2}(1) < ∞` whose Gegenbauer series
equals `Φ` on `[-1, 1] × [0, ∞)` satisfies `f n t = sphereRadialSchoenbergFun d Φ n t` for all
`n` and `0 ≤ t`. -/
theorem sphereRadialSchoenbergFun_tsum {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {f : ℕ → ℝ → ℝ} (hf : ∀ n, IsRadialPositiveDefinite k (f n))
    (hsum : Summable fun n : ℕ ↦ f n 0 * (renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval 1)
    {Φ : ℝ → ℝ → ℝ}
    (hΦ : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ),
      Φ x t = ∑' n : ℕ, f n t * (renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval x)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    sphereRadialSchoenbergFun d Φ n t = f n t := by
  have hlam : 0 ≤ ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hsum_t : Summable fun m : ℕ ↦
      |f m t| * (renormGegenbauerPoly (((d : ℝ) - 1) / 2) m).eval 1 := by
    refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (abs_nonneg _)
      (eval_one_renormGegenbauerPoly_pos hlam m).le) (fun m ↦ ?_) hsum
    exact mul_le_mul_of_nonneg_right ((hf m).abs_le_eval_zero hk ht)
      (eval_one_renormGegenbauerPoly_pos hlam m).le
  have hhas_t : ∀ x ∈ Icc (-1 : ℝ) 1,
      HasSum (fun m : ℕ ↦ f m t * (renormGegenbauerPoly (((d : ℝ) - 1) / 2) m).eval x)
        (Φ x t) := by
    intro x hx
    have hsumm : Summable fun m : ℕ ↦
        f m t * (renormGegenbauerPoly (((d : ℝ) - 1) / 2) m).eval x := by
      refine Summable.of_norm_bounded hsum_t fun m ↦ ?_
      rw [_root_.Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_renormGegenbauerPoly_eval_le hlam m hx) (abs_nonneg _)
    rw [hΦ x hx t ht]
    exact hsumm.hasSum
  rw [sphereRadialSchoenbergFun_def]
  exact sphereRenormGegenbauerCoeff_tsum hd hsum_t hhas_t n

/-- Sufficient direction of the Berg–Porcu theorem: a trace-summable Gegenbauer series with
`IsRadialPositiveDefinite k` coefficients belongs to `IsSphereRadialPositiveDefinite d k`. -/
theorem isSphereRadialPositiveDefinite_tsum_renormGegenbauerPoly {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {f : ℕ → ℝ → ℝ} (hf : ∀ n, IsRadialPositiveDefinite k (f n))
    (hsum : Summable fun n : ℕ ↦ f n 0 * (renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval 1) :
    IsSphereRadialPositiveDefinite d k fun x t ↦
      ∑' n : ℕ, f n t * (renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval x := by
  have hterm : ∀ n : ℕ, IsSphereRadialPositiveDefinite d k fun x t ↦
      (renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval x * f n t := fun n ↦
    IsSphereRadialPositiveDefinite.of_mul
      (isSpherePositiveDefinite_renormGegenbauerPoly hd n) (hf n)
  have hsum1 : Summable fun n : ℕ ↦
      (renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval 1 * f n 0 := by
    simpa only [mul_comm] using hsum
  have htsum := IsSphereRadialPositiveDefinite.tsum hd hk hterm hsum1
  have heq : (fun x t : ℝ ↦
      ∑' n : ℕ, (renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval x * f n t) =
      fun x t ↦ ∑' n : ℕ, f n t * (renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval x := by
    ext x t
    refine tsum_congr fun n ↦ mul_comm _ _
  rwa [heq] at htsum

/-- **Berg–Porcu characterization theorem (2017, Theorem 3.3)**: for `1 ≤ d` and `1 ≤ k`,
`Φ ∈ IsSphereRadialPositiveDefinite d k` if and only if there exists a unique sequence
`f : ℕ → ℝ → ℝ` with each `f n ∈ IsRadialPositiveDefinite k`,
`Summable (fun n ↦ f n 0 * C_n^{(d-1)/2}(1))`, and
`Φ x t = ∑' n, f n t * C_n^{(d-1)/2}(x)` on `[-1, 1] × [0, ∞)`. -/
theorem isSphereRadialPositiveDefinite_iff_existsUnique_tsum_renormGegenbauer {d k : ℕ}
    (hd : 1 ≤ d) (hk : 1 ≤ k) (Φ : ℝ → ℝ → ℝ) :
    IsSphereRadialPositiveDefinite d k Φ ↔
      ∃ f : ℕ → ℝ → ℝ,
        (∀ n, IsRadialPositiveDefinite k (f n)) ∧
        (Summable fun n : ℕ ↦ f n 0 * (renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval 1) ∧
        (∀ x ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ),
          Φ x t = ∑' n : ℕ, f n t * (renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval x) ∧
        (∀ g : ℕ → ℝ → ℝ,
          (∀ n, IsRadialPositiveDefinite k (g n)) →
          (Summable fun n : ℕ ↦ g n 0 * (renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval 1) →
          (∀ x ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ),
            Φ x t = ∑' n : ℕ, g n t * (renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval x) →
          ∀ n : ℕ, ∀ t ∈ Ici (0 : ℝ), g n t = f n t) := by
  constructor
  · intro hΦ
    refine ⟨sphereRadialSchoenbergFun d Φ,
      fun n ↦ hΦ.isRadialPositiveDefinite_schoenbergFun hd n,
      hΦ.summable_schoenbergFun_eval_zero hd,
      fun x hx t ht ↦ (hΦ.tsum_schoenbergFun_eq hd hk hx ht).symm,
      fun g hg hsum_g hΦ_g n t ht ↦ (sphereRadialSchoenbergFun_tsum hd hk hg hsum_g hΦ_g n ht).symm⟩
  · rintro ⟨f, hf, hsum, hΦ_eq, -⟩
    have hpd := isSphereRadialPositiveDefinite_tsum_renormGegenbauerPoly hd hk hf hsum
    have hcont : ContinuousOn (Function.uncurry Φ) (Icc (-1 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
      hpd.1.congr fun p hp ↦ hΦ_eq p.1 hp.1 p.2 hp.2
    refine ⟨hcont, ?_⟩
    have hmat : (fun p q : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ×
          EuclideanSpace ℝ (Fin k) ↦ Φ ⟪p.1.1, q.1.1⟫ ‖p.2 - q.2‖) =
        fun p q ↦ ∑' n : ℕ, f n ‖p.2 - q.2‖ *
          (renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval ⟪p.1.1, q.1.1⟫ := by
      ext p q
      exact hΦ_eq ⟪p.1.1, q.1.1⟫ (prod_inner_sphere_mem_Icc p.1 q.1) ‖p.2 - q.2‖ (norm_nonneg _)
    rw [hmat]
    exact hpd.2

end PaperLib.InnerProductSpace

end
