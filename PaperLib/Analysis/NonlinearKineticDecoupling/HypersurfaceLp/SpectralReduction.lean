module

public import PaperLib.Analysis.NonlinearKineticDecoupling.HypersurfaceLp.PerturbedDecoupling
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Spectral Reduction from Curved $C^3$ Hypersurfaces to Perturbed Model Grids

Establishes the final bridge from arbitrary nondegenerate $C^3([-1, 1]^m)$ hypersurface phases
`φ` (with bounded $C^3$ norm `M` and Gaussian curvature `|det D²φ(x)| ≥ K⁻¹`) to the normalized
Pramanik–Seeger grid decoupling theorem `pramanikSeeger_grid_decoupling`.

## Main declarations

* `MeasureTheory.inner_matMulLp_hypersurfaceHessianMatrix`: bilinear form identity relating
  `hypersurfaceHessianMatrix` to `iteratedFDerivWithin ℝ 2`.
* `MeasureTheory.norm_matMulLp_hypersurfaceHessianMatrix_le`: operator norm bound
  `‖matMulLp (hypersurfaceHessianMatrix φ x) u‖ ≤ M * ‖u‖` on `unitFreqCube m`.
* `MeasureTheory.hypersurfaceHessianMatrix_inner_lip`: `M`-Lipschitz bilinear continuity of the
  Hessian on `unitFreqCube m`.
* `MeasureTheory.hypersurface_cubic_taylor`: quantitative cubic Taylor remainder bound on
  `unitFreqCube m`.
* `MeasureTheory.tiling_overlap_card_le`: volume-packing cardinality bound for near-center
  subsets of a cube tiling.
* `MeasureTheory.bourgainDemeter_nondegenerate_hypersurface_lp_aux`: complete proof in Lean with
  standard axioms of
  Bourgain–Demeter nondegenerate $C^3$ curved-hypersurface $\ell^p(L^p)$ decoupling.
-/

open scoped ENNReal NNReal RealInnerProductSpace FourierTransform Pointwise SchwartzMap ContDiff

@[expose] public section

namespace MeasureTheory

open PaperLib.MeasureTheory

section C3TaylorBounds

/-- Bilinear form identity relating `hypersurfaceHessianMatrix φ x` to the second within-domain
Fréchet derivative `iteratedFDerivWithin ℝ 2 φ (unitFreqCube m) x` evaluated on `![u, v]`. -/
lemma inner_matMulLp_hypersurfaceHessianMatrix {m : ℕ}
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) (x u v : EuclideanSpace ℝ (Fin m)) :
    ⟪u, matMulLp (hypersurfaceHessianMatrix φ x) v⟫ =
      iteratedFDerivWithin ℝ 2 φ (unitFreqCube m) x ![u, v] := by
  let B := iteratedFDerivWithin ℝ 2 φ (unitFreqCube m) x
  have hbasis : ∀ w : EuclideanSpace ℝ (Fin m),
      w = ∑ i : Fin m, w i • EuclideanSpace.single i (1 : ℝ) := fun w ↦ by
    ext j; simp [EuclideanSpace.single, Pi.single_apply]
  have hupd0 : ∀ (a : EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin m)),
      Function.update (![0, b] : Fin 2 → EuclideanSpace ℝ (Fin m)) 0 a = ![a, b] := by
    intro a b; ext k; fin_cases k <;> simp
  have hupd1 : ∀ (a : EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin m)),
      Function.update (![a, 0] : Fin 2 → EuclideanSpace ℝ (Fin m)) 1 b = ![a, b] := by
    intro a b; ext k; fin_cases k <;> simp
  have hB_exp : B ![u, v] = ∑ i : Fin m, ∑ j : Fin m,
      u i * v j * B ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
    change B.toMultilinearMap ![u, v] = _
    conv_lhs => rw [hbasis u, ← hupd0 _ v]
    rw [B.toMultilinearMap.map_update_sum Finset.univ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [B.toMultilinearMap.map_update_smul, hupd0]
    conv_lhs => rw [hbasis v, ← hupd1 _ _]
    rw [B.toMultilinearMap.map_update_sum Finset.univ, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [B.toMultilinearMap.map_update_smul, hupd1]
    simp only [smul_eq_mul, ← mul_assoc]; rfl
  rw [show iteratedFDerivWithin ℝ 2 φ (unitFreqCube m) x ![u, v] = B ![u, v] from rfl, hB_exp,
    real_inner_matMulLp_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hypersurfaceHessianMatrix_apply]
  change B ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] * v j * u i = _
  ring

/-- Operator norm bound `‖matMulLp (hypersurfaceHessianMatrix φ x) u‖ ≤ M * ‖u‖` at any point
`x ∈ unitFreqCube m` for a phase satisfying `HasBoundedC3NormOnUnitCube m φ M`. -/
lemma norm_matMulLp_hypersurfaceHessianMatrix_le {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} {M : ℝ} (hφ : HasBoundedC3NormOnUnitCube m φ M)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ unitFreqCube m)
    (u : EuclideanSpace ℝ (Fin m)) :
    ‖matMulLp (hypersurfaceHessianMatrix φ x) u‖ ≤ M * ‖u‖ := by
  set w := matMulLp (hypersurfaceHessianMatrix φ x) u
  have hsq : ‖w‖ ^ 2 ≤ ‖w‖ * (M * ‖u‖) := by
    calc ‖w‖ ^ 2 = ⟪w, matMulLp (hypersurfaceHessianMatrix φ x) u⟫ :=
          (real_inner_self_eq_norm_sq w).symm
      _ = iteratedFDerivWithin ℝ 2 φ (unitFreqCube m) x ![w, u] :=
          inner_matMulLp_hypersurfaceHessianMatrix φ x w u
      _ ≤ |iteratedFDerivWithin ℝ 2 φ (unitFreqCube m) x ![w, u]| := le_abs_self _
      _ = ‖iteratedFDerivWithin ℝ 2 φ (unitFreqCube m) x ![w, u]‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖iteratedFDerivWithin ℝ 2 φ (unitFreqCube m) x‖ *
            ∏ k : Fin 2, ‖(![w, u] : Fin 2 → EuclideanSpace ℝ (Fin m)) k‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDerivWithin ℝ 2 φ (unitFreqCube m) x‖ * (‖w‖ * ‖u‖) := by
          rw [Fin.prod_univ_two]; rfl
      _ ≤ M * (‖w‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_right (hφ.2.2 x hx).2.2.1 (by positivity)
      _ = ‖w‖ * (M * ‖u‖) := by ring
  by_cases hw : ‖w‖ = 0
  · rw [hw]; exact mul_nonneg hφ.1 (norm_nonneg u)
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    nlinarith

/-- Quantitative `M`-Lipschitz continuity of the Hessian bilinear form on `unitFreqCube m`:
under `HasBoundedC3NormOnUnitCube m φ M`, for all `x₀, x ∈ unitFreqCube m` and `u, v`,
`|⟪u, H(x) v⟫ - ⟪u, H(x₀) v⟫| ≤ M * ‖x - x₀‖ * ‖u‖ * ‖v‖`. -/
lemma hypersurfaceHessianMatrix_inner_lip {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} {M : ℝ} (hφ : HasBoundedC3NormOnUnitCube m φ M)
    {x₀ x : EuclideanSpace ℝ (Fin m)} (hx₀ : x₀ ∈ unitFreqCube m) (hx : x ∈ unitFreqCube m)
    (u v : EuclideanSpace ℝ (Fin m)) :
    |⟪u, matMulLp (hypersurfaceHessianMatrix φ x) v⟫ -
      ⟪u, matMulLp (hypersurfaceHessianMatrix φ x₀) v⟫| ≤ M * ‖x - x₀‖ * ‖u‖ * ‖v‖ := by
  have hdiff : DifferentiableOn ℝ (iteratedFDerivWithin ℝ 2 φ (unitFreqCube m))
      (unitFreqCube m) :=
    hφ.2.1.differentiableOn_iteratedFDerivWithin (by norm_num) (uniqueDiffOn_unitFreqCube m)
  have hbd : ∀ y ∈ unitFreqCube m,
      ‖fderivWithin ℝ (iteratedFDerivWithin ℝ 2 φ (unitFreqCube m)) (unitFreqCube m) y‖ ≤ M :=
    fun y hy ↦ by
      rw [norm_fderivWithin_iteratedFDerivWithin]
      exact (hφ.2.2 y hy).2.2.2
  have hlip := (convex_unitFreqCube m).norm_image_sub_le_of_norm_fderivWithin_le hdiff hbd hx₀ hx
  rw [inner_matMulLp_hypersurfaceHessianMatrix, inner_matMulLp_hypersurfaceHessianMatrix]
  have hsub : iteratedFDerivWithin ℝ 2 φ (unitFreqCube m) x ![u, v] -
        iteratedFDerivWithin ℝ 2 φ (unitFreqCube m) x₀ ![u, v] =
      (iteratedFDerivWithin ℝ 2 φ (unitFreqCube m) x -
        iteratedFDerivWithin ℝ 2 φ (unitFreqCube m) x₀) ![u, v] := rfl
  rw [hsub, ← Real.norm_eq_abs]
  calc ‖(iteratedFDerivWithin ℝ 2 φ (unitFreqCube m) x -
          iteratedFDerivWithin ℝ 2 φ (unitFreqCube m) x₀) ![u, v]‖
      ≤ ‖iteratedFDerivWithin ℝ 2 φ (unitFreqCube m) x -
          iteratedFDerivWithin ℝ 2 φ (unitFreqCube m) x₀‖ *
        ∏ k : Fin 2, ‖(![u, v] : Fin 2 → EuclideanSpace ℝ (Fin m)) k‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDerivWithin ℝ 2 φ (unitFreqCube m) x -
          iteratedFDerivWithin ℝ 2 φ (unitFreqCube m) x₀‖ * (‖u‖ * ‖v‖) := by
        rw [Fin.prod_univ_two]; rfl
    _ ≤ (M * ‖x - x₀‖) * (‖u‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_right hlip (by positivity)
    _ = M * ‖x - x₀‖ * ‖u‖ * ‖v‖ := by ring

/-- Quantitative second-order Taylor remainder bound on `unitFreqCube m`: under
`HasBoundedC3NormOnUnitCube m φ M`, for all `x₀, x ∈ unitFreqCube m`, the difference between
`φ x` and its quadratic Taylor expansion at `x₀` is at most `M * ‖x - x₀‖ ^ 3`. -/
lemma hypersurface_cubic_taylor {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} {M : ℝ} (hφ : HasBoundedC3NormOnUnitCube m φ M)
    {x₀ x : EuclideanSpace ℝ (Fin m)} (hx₀ : x₀ ∈ unitFreqCube m) (hx : x ∈ unitFreqCube m) :
    |φ x - φ x₀ - fderivWithin ℝ φ (unitFreqCube m) x₀ (x - x₀) -
      (1 / 2 : ℝ) * ⟪x - x₀, matMulLp (hypersurfaceHessianMatrix φ x₀) (x - x₀)⟫| ≤
      M * ‖x - x₀‖ ^ 3 := by
  let v : EuclideanSpace ℝ (Fin m) := x - x₀
  let γ : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ x₀ + t • v
  let G := fderivWithin ℝ φ (unitFreqCube m)
  let q₀ : ℝ := ⟪v, matMulLp (hypersurfaceHessianMatrix φ x₀) v⟫
  let g : ℝ → ℝ := fun t ↦ φ (γ t) - φ x₀ - t * G x₀ v - (1 / 2 : ℝ) * t ^ 2 * q₀
  let g' : ℝ → ℝ := fun t ↦ G (γ t) v - G x₀ v - t * q₀
  let g'' : ℝ → ℝ := fun t ↦ ⟪v, matMulLp (hypersurfaceHessianMatrix φ (γ t)) v⟫ - q₀
  have hγ_maps : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (unitFreqCube m) := by
    intro t ht
    have hcomb : γ t = (1 - t) • x₀ + t • x := by
      ext i; simp [γ, v]; ring
    rw [hcomb]
    exact convex_unitFreqCube m hx₀ hx (by linarith [ht.2]) ht.1 (by ring)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add x₀
  have hdiff_φ : DifferentiableOn ℝ φ (unitFreqCube m) :=
    hφ.2.1.differentiableOn (by norm_num)
  have hdiff_G : DifferentiableOn ℝ G (unitFreqCube m) :=
    (hφ.2.1.fderivWithin (uniqueDiffOn_unitFreqCube m) (m := 1) (by norm_num)).differentiableOn
      (by norm_num)
  have hg_d : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Set.Icc 0 1) t := by
    intro t ht
    have h1 : HasDerivWithinAt (fun s ↦ φ (γ s)) (G (γ t) v) (Set.Icc 0 1) t :=
      (hdiff_φ (γ t) (hγ_maps ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t
        (hγ_deriv t).hasDerivWithinAt hγ_maps
    have h2 : HasDerivWithinAt (fun _ : ℝ ↦ φ x₀) 0 (Set.Icc 0 1) t := hasDerivWithinAt_const _ _ _
    have h3 : HasDerivWithinAt (fun s : ℝ ↦ s * G x₀ v) (1 * G x₀ v) (Set.Icc 0 1) t :=
      ((hasDerivAt_id t).mul_const (G x₀ v)).hasDerivWithinAt
    have h4 : HasDerivWithinAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2 * q₀)
        ((1 / 2 : ℝ) * ((2 : ℕ) * t ^ (2 - 1)) * q₀) (Set.Icc 0 1) t :=
      (((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).mul_const q₀).hasDerivWithinAt
    have hcomb := ((h1.sub h2).sub h3).sub h4
    convert hcomb using 1
    dsimp [g']; ring
  have hg'_d : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g' (g'' t) (Set.Icc 0 1) t := by
    intro t ht
    have hG_at : HasFDerivWithinAt (fun y ↦ G y v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderivWithin ℝ G (unitFreqCube m) (γ t)))
        (unitFreqCube m) (γ t) :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasFDerivWithinAt (γ t)
        (hdiff_G (γ t) (hγ_maps ht)).hasFDerivWithinAt
    have h1 : HasDerivWithinAt (fun s ↦ G (γ s) v)
        (⟪v, matMulLp (hypersurfaceHessianMatrix φ (γ t)) v⟫) (Set.Icc 0 1) t := by
      have hraw := hG_at.comp_hasDerivWithinAt t (hγ_deriv t).hasDerivWithinAt hγ_maps
      have heval : ((ContinuousLinearMap.apply ℝ ℝ v).comp
            (fderivWithin ℝ G (unitFreqCube m) (γ t))) v =
          ⟪v, matMulLp (hypersurfaceHessianMatrix φ (γ t)) v⟫ := by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
        rw [inner_matMulLp_hypersurfaceHessianMatrix,
          iteratedFDerivWithin_two_apply' φ (uniqueDiffOn_unitFreqCube m) (hγ_maps ht)]
      rwa [heval] at hraw
    have h2 : HasDerivWithinAt (fun _ : ℝ ↦ G x₀ v) 0 (Set.Icc 0 1) t :=
      hasDerivWithinAt_const _ _ _
    have h3 : HasDerivWithinAt (fun s : ℝ ↦ s * q₀) (1 * q₀) (Set.Icc 0 1) t :=
      ((hasDerivAt_id t).mul_const q₀).hasDerivWithinAt
    have hcomb := (h1.sub h2).sub h3
    convert hcomb using 1
    dsimp [g'']; ring
  have hg''_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g'' t‖ ≤ M * ‖v‖ ^ 3 := by
    intro t ht
    rw [Real.norm_eq_abs]
    have hsub : γ t - x₀ = t • v := by dsimp [γ]; abel
    calc |⟪v, matMulLp (hypersurfaceHessianMatrix φ (γ t)) v⟫ - q₀|
        ≤ M * ‖γ t - x₀‖ * ‖v‖ * ‖v‖ :=
          hypersurfaceHessianMatrix_inner_lip hφ hx₀ (hγ_maps ht) v v
      _ = M * (t * ‖v‖) * ‖v‖ * ‖v‖ := by
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      _ ≤ M * (1 * ‖v‖) * ‖v‖ * ‖v‖ := by
          have h1 : t * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)
          have h2 := mul_le_mul_of_nonneg_left h1 hφ.1
          have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg v)
          exact mul_le_mul_of_nonneg_right h3 (norm_nonneg v)
      _ = M * ‖v‖ ^ 3 := by ring
  have hg'_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g' t‖ ≤ M * ‖v‖ ^ 3 := by
    intro t ht
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hg'_d hg''_bd ⟨le_rfl, zero_le_one⟩ ht
    have hg'0 : g' 0 = 0 := by simp [g', γ]
    rw [hg'0, sub_zero, sub_zero, Real.norm_eq_abs t, abs_of_nonneg ht.1] at hmvt
    exact hmvt.trans (mul_le_of_le_one_right (mul_nonneg hφ.1 (by positivity)) ht.2)
  have hmvt2 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hg_d hg'_bd ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hg0 : g 0 = 0 := by simp [g, γ]
  have hg1 : g 1 = φ x - φ x₀ - G x₀ v - (1 / 2 : ℝ) * q₀ := by
    have hγ1 : γ 1 = x := by simp [γ, v]
    simp [g, hγ1]
  rw [hg0, hg1, sub_zero, sub_zero, norm_one, mul_one, Real.norm_eq_abs] at hmvt2
  exact hmvt2

end C3TaylorBounds

section CurvedHypersurfaceDecoupling

/-- Volume-packing overlap bound: for any `R ≥ 0` and any subset `S` of a cube tiling `𝓣`
satisfying `IsHypersurfaceCubeTiling m r 𝓣` whose centers all lie within $\ell^\infty$-distance
`R * r` of a point `c₀`, `(S.card : ℝ) ≤ (2 * R + 1) ^ m`. -/
lemma tiling_overlap_card_le {m : ℕ} {r R : ℝ} {𝓣 S : Finset (EuclideanSpace ℝ (Fin m))}
    (h𝓣 : IsHypersurfaceCubeTiling m r 𝓣) (hS : S ⊆ 𝓣) (hR : 0 ≤ R)
    (c₀ : EuclideanSpace ℝ (Fin m)) (hnear : ∀ c ∈ S, ∀ i : Fin m, |c i - c₀ i| ≤ R * r) :
    (S.card : ℝ) ≤ (2 * R + 1) ^ m := by
  have hr : 0 < r := h𝓣.1
  have hrm : 0 < r ^ m := pow_pos hr m
  have hsub : (⋃ c ∈ S, interior (hypersurfaceCube c r)) ⊆
      hypersurfaceCube c₀ ((2 * R + 1) * r) := by
    refine Set.iUnion₂_subset fun c hc x hx i ↦ ?_
    have hxc : |x i - c i| ≤ r / 2 := (interior_subset hx) i
    have hcc : |c i - c₀ i| ≤ R * r := hnear c hc i
    have htri : |x i - c₀ i| ≤ |x i - c i| + |c i - c₀ i| := by
      have : x i - c₀ i = (x i - c i) + (c i - c₀ i) := by ring
      rw [this]; exact abs_add_le _ _
    linarith
  have hdisj : Set.PairwiseDisjoint (S : Set (EuclideanSpace ℝ (Fin m)))
      (fun c ↦ interior (hypersurfaceCube c r)) :=
    fun c₁ hc₁ c₂ hc₂ hne ↦
      h𝓣.2.2.2 c₁ (hS (Finset.mem_coe.mp hc₁)) c₂ (hS (Finset.mem_coe.mp hc₂)) hne
  have hvol : (S.card : ℝ≥0∞) * ENNReal.ofReal (r ^ m) ≤
      ENNReal.ofReal (((2 * R + 1) * r) ^ m) := by
    calc (S.card : ℝ≥0∞) * ENNReal.ofReal (r ^ m)
        = ∑ c ∈ S, volume (interior (hypersurfaceCube c r)) := by
            simp [volume_interior_hypersurfaceCube _ hr.le]
      _ = volume (⋃ c ∈ S, interior (hypersurfaceCube c r)) :=
            (measure_biUnion_finset hdisj fun _ _ ↦ isOpen_interior.measurableSet).symm
      _ ≤ volume (hypersurfaceCube c₀ ((2 * R + 1) * r)) := measure_mono hsub
      _ = ENNReal.ofReal (((2 * R + 1) * r) ^ m) :=
            volume_hypersurfaceCube c₀ (by positivity)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_pow] at hvol
  exact le_of_mul_le_mul_right ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol) hrm

/-- Single cover-cell spectral reduction: given a level-`N_cov` cell `τ`, diagonalizes the Hessian
`H(x₀)` at `x₀ = gridCenter m N_cov τ`, rescales the active tiles in bucket `τ` onto a normalized
`C³` phase with defect `≤ η₀`, re-bins onto the level-`M_grid` grid with overlap
`≤ (7 * m * A * C_T * C_Ts) ^ m`, and invokes `pramanikSeeger_grid_decoupling`. -/
private lemma spectralReduction_cover_bucket {m N_cov : ℕ} (hm : 1 ≤ m) (hN_pos : 0 < N_cov)
    {ε p M A K δ η₀ C_ps : ℝ} (hp : 2 ≤ p) (hA : 1 ≤ A) (hK : 1 ≤ K) (hδ0 : 0 < δ)
    (hCps_pos : 0 < C_ps)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : HasBoundedC3NormOnUnitCube m φ M)
    (hcurv : HasNonzeroGaussianCurvatureOnUnitCube m φ K)
    {𝓣 : Finset (EuclideanSpace ℝ (Fin m))} (h𝓣 : IsHypersurfaceCubeTiling m (Real.sqrt δ) 𝓣)
    {f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)}
    (hf : IsHypersurfaceDecouplingSupported φ δ A 𝓣 f)
    (hps : ∀ s ≤ m,
      ∀ (U : Set (EuclideanSpace ℝ (Fin m))) (φ' : EuclideanSpace ℝ (Fin m) → ℝ)
        (G' : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
        (H' : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ),
        IsNormalizedC3Phase m s η₀ U φ' G' H' →
        ∀ (M_g : ℕ), 0 < M_g →
          ∀ g : (Fin m → Fin (2 * M_g)) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ),
            (∀ b : Fin m → Fin (2 * M_g),
              tsupport (𝓕 (g b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆
                hypersurfaceVerticalNbhd φ' (4 * ((M_g : ℝ)⁻¹) ^ 2)
                  (U ∩ unitFreqCube m ∩
                    hypersurfaceCube (gridCenter m M_g b) (4 * (M_g : ℝ)⁻¹))) →
            (∫⁻ x, ‖∑ b : Fin m → Fin (2 * M_g),
                (g b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
              ENNReal.ofReal (C_ps * (M_g : ℝ) ^ ε *
                  (M_g : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p))) *
                (∑ b : Fin m → Fin (2 * M_g),
                  ∫⁻ x, ‖(g b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p))
    (hN_scale : (Real.sqrt (K * (max 1 M) ^ (m - 1))) ^ 3 *
      (Real.sqrt (max 1 M) * Real.sqrt (m : ℝ) * (N_cov : ℝ)⁻¹) * max 1 M ≤ η₀)
    (hsmall : A * Real.sqrt δ < (2 * (N_cov : ℝ))⁻¹)
    (τ : Fin m → Fin (2 * N_cov))
    (bucket : Finset (EuclideanSpace ℝ (Fin m)))
    (hbucket_𝓣 : ∀ c ∈ bucket, c ∈ 𝓣)
    (hbucket_ne : ∀ c ∈ bucket,
      (unitFreqCube m ∩ hypersurfaceCube c (A * Real.sqrt δ)).Nonempty)
    (hbucket_idx : ∀ c ∈ bucket,
      gridIdx m N_cov hN_pos (cubeAnchor m (A * Real.sqrt δ) c) = τ) :
    ∫⁻ x, ‖∑ c ∈ bucket, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p ≤
      ENNReal.ofReal ((7 * (m : ℝ) * A * Real.sqrt (K * (max 1 M) ^ (m - 1)) *
          Real.sqrt (max 1 M)) ^ m *
        (C_ps * (⌊(A * (N_cov : ℝ) * Real.sqrt δ)⁻¹⌋₊ : ℝ) ^ ε *
          (⌊(A * (N_cov : ℝ) * Real.sqrt δ)⁻¹⌋₊ : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p)))) ^ p *
        ∑ c ∈ bucket, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := by
  classical
  set M_H : ℝ := max 1 M
  set C_T : ℝ := Real.sqrt (K * M_H ^ (m - 1))
  set C_Ts : ℝ := Real.sqrt M_H
  set M_grid : ℕ := ⌊(A * (N_cov : ℝ) * Real.sqrt δ)⁻¹⌋₊
  set B_fib : ℝ := (7 * (m : ℝ) * A * C_T * C_Ts) ^ m
  set D_grid : ℝ := C_ps * (M_grid : ℝ) ^ ε * (M_grid : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p))
  have hp_pos : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hMH_ge1 : 1 ≤ M_H := le_max_left 1 M
  have hMH_geM : M ≤ M_H := le_max_right 1 M
  have hCT_ge1 : 1 ≤ C_T := Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hK
    (one_le_pow₀ hMH_ge1))
  have hCTs_ge1 : 1 ≤ C_Ts := Real.one_le_sqrt.mpr hMH_ge1
  have hsm_ge1 : 1 ≤ Real.sqrt (m : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hm)
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := by linarith
  have hNr_pos : (0 : ℝ) < (N_cov : ℝ) := Nat.cast_pos.mpr hN_pos
  have hsδ_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hAδ_pos : 0 < A * (N_cov : ℝ) * Real.sqrt δ := by positivity
  have hAδ_lt_half : A * (N_cov : ℝ) * Real.sqrt δ < 1 / 2 := by
    have hmul := mul_lt_mul_of_pos_right hsmall hNr_pos
    have hrhs : (2 * (N_cov : ℝ))⁻¹ * (N_cov : ℝ) = 1 / 2 := by field_simp [hNr_pos.ne']
    linarith
  have hq_gt2 : 2 < (A * (N_cov : ℝ) * Real.sqrt δ)⁻¹ := by
    rw [lt_inv_comm₀ (by positivity) hAδ_pos]; linarith
  have hMg_ge2 : 2 ≤ M_grid := Nat.le_floor (by linarith)
  have hMg_pos : 0 < M_grid := by omega
  have hMgr_pos : (0 : ℝ) < (M_grid : ℝ) := Nat.cast_pos.mpr hMg_pos
  have hAδ_le_invMg : A * (N_cov : ℝ) * Real.sqrt δ ≤ (M_grid : ℝ)⁻¹ := by
    have hfl : (M_grid : ℝ) ≤ (A * (N_cov : ℝ) * Real.sqrt δ)⁻¹ := Nat.floor_le (by positivity)
    exact (le_inv_comm₀ hAδ_pos hMgr_pos).mpr hfl
  have hinvMg_lt : (M_grid : ℝ)⁻¹ < 2 * A * (N_cov : ℝ) * Real.sqrt δ := by
    have hlt1 : (A * (N_cov : ℝ) * Real.sqrt δ)⁻¹ < (M_grid : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle2 : (M_grid : ℝ) + 1 ≤ 2 * (M_grid : ℝ) := by
      have : (1 : ℝ) ≤ (M_grid : ℝ) := by exact_mod_cast (by omega : 1 ≤ M_grid)
      linarith
    have hinv := inv_lt_inv₀ (by positivity : (0 : ℝ) < 2 * (M_grid : ℝ))
      (by positivity : (0 : ℝ) < (A * (N_cov : ℝ) * Real.sqrt δ)⁻¹) |>.mpr (hlt1.trans_le hle2)
    rw [inv_inv, mul_inv] at hinv
    linarith
  have hBfib_ge1 : 1 ≤ B_fib := by
    dsimp [B_fib]
    have hbase : 1 ≤ 7 * (m : ℝ) * A * C_T * C_Ts := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h1 : 1 ≤ (m : ℝ) * A := one_le_mul_of_one_le_of_one_le hm1 hA
      have h2 : 1 ≤ (m : ℝ) * A * C_T := one_le_mul_of_one_le_of_one_le h1 hCT_ge1
      have h3 : 1 ≤ (m : ℝ) * A * C_T * C_Ts := one_le_mul_of_one_le_of_one_le h2 hCTs_ge1
      linarith
    exact one_le_pow₀ hbase
  have hDgrid_pos : 0 < D_grid := by dsimp [D_grid]; positivity
  -- Setup cover center `x₀`, rescaling `ρ`, and spectral diagonalization of `H(x₀)`.
  let x₀ : EuclideanSpace ℝ (Fin m) := gridCenter m N_cov τ
  have hx₀ : x₀ ∈ unitFreqCube m := gridCenter_mem_unitFreqCube hN_pos τ
  let r_cov : ℝ := (N_cov : ℝ)⁻¹
  let ρ : ℝ := C_Ts * Real.sqrt (m : ℝ) * r_cov
  have hr_cov_pos : 0 < r_cov := inv_pos.mpr hNr_pos
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hρ_inv_le : ρ⁻¹ ≤ (N_cov : ℝ) := by
    have h1 : r_cov ≤ ρ := by
      dsimp [ρ]
      have hge1 : 1 ≤ C_Ts * Real.sqrt (m : ℝ) := one_le_mul_of_one_le_of_one_le hCTs_ge1 hsm_ge1
      nlinarith
    calc ρ⁻¹ ≤ r_cov⁻¹ := inv_anti₀ hr_cov_pos h1
      _ = (N_cov : ℝ) := inv_inv _
  have hsymm_all : ∀ x ∈ unitFreqCube m, (hypersurfaceHessianMatrix φ x).IsSymm := fun x hx ↦
    isSymm_hypersurfaceHessianMatrix_of_contDiffOn (hφ.2.1.of_le (by norm_num)) hx
  have hbound_H : ∀ u, ‖matMulLp (hypersurfaceHessianMatrix φ x₀) u‖ ≤ M_H * ‖u‖ := fun u ↦
    (norm_matMulLp_hypersurfaceHessianMatrix_le hφ hx₀ u).trans
      (mul_le_mul_of_nonneg_right hMH_geM (norm_nonneg u))
  obtain ⟨s, hs_le, T, hT_form, hT_le, hTs_le⟩ := symmetric_diagonalize_of_det_bound hm
    (hsymm_all x₀ hx₀) hK hMH_ge1 hbound_H (hcurv.2 x₀ hx₀)
  -- Rescale `φ` around `x₀` to obtain a normalized `C³` phase `φ'` of defect `≤ η₀`.
  let G := fderivWithin ℝ φ (unitFreqCube m)
  let H := hypersurfaceHessianMatrix φ
  obtain ⟨G', H', hφ'⟩ := isNormalizedC3Phase_rescale (U := unitFreqCube m) (φ := φ)
    (G := G) (H := H) hx₀ T hρ_pos (by positivity) (by positivity) hN_scale hT_form hT_le
    hsymm_all
    (fun y₁ hy₁ y₂ hy₂ ↦ (hypersurface_cubic_taylor hφ hy₁ hy₂).trans
      (mul_le_mul_of_nonneg_right hMH_geM (by positivity)))
    (fun y₁ hy₁ y₂ hy₂ u v ↦ (hypersurfaceHessianMatrix_inner_lip hφ hy₁ hy₂ u v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hMH_geM (norm_nonneg _)) (norm_nonneg u)) (norm_nonneg v)))
  set U' : Set (EuclideanSpace ℝ (Fin m)) := {y | x₀ + ρ • T y ∈ unitFreqCube m}
  set φ' : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun y ↦ ρ⁻¹ ^ 2 * (φ (x₀ + ρ • T y) - φ x₀ - G x₀ (ρ • T y))
  -- Define frequency-pulled-back pieces `h c` and mapped anchors `y_c c`.
  let A_cle := affinePhaseCLE T (G x₀) hρ_pos
  let b₀ := liftHoriz x₀ (φ x₀)
  let h : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
    fun c ↦ schwartzFreqAffine A_cle.symm (-A_cle.symm b₀) (f c)
  let anchor : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun c ↦ cubeAnchor m (A * Real.sqrt δ) c
  let y_c : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun c ↦ ρ⁻¹ • T.symm (anchor c - x₀)
  have hanchor_x₀ : ∀ c ∈ bucket, ∀ i : Fin m, |anchor c i - x₀ i| ≤ r_cov / 2 := fun c hc i ↦ by
    have hmem := mem_gridCube_gridIdx hN_pos (cubeAnchor_mem_unitFreqCube m (A * Real.sqrt δ) c)
    simpa [hbucket_idx c hc, x₀, r_cov, anchor] using hmem i
  have hy_c_cube : ∀ c ∈ bucket, y_c c ∈ unitFreqCube m := fun c hc ↦ by
    rw [mem_unitFreqCube_iff_abs_le]
    intro i
    have hnorm_sub : ‖anchor c - x₀‖ ≤ Real.sqrt (m : ℝ) * r_cov :=
      hpNorm_le_sqrt_mul_ofAbsLe hr_cov_pos.le fun j ↦ by
        simp only [PiLp.sub_apply]
        exact (hanchor_x₀ c hc j).trans (by linarith)
    have hnorm_y : ‖y_c c‖ ≤ 1 := by
      dsimp [y_c]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ_pos)]
      calc ρ⁻¹ * ‖T.symm (anchor c - x₀)‖
          ≤ ρ⁻¹ * (C_Ts * ‖anchor c - x₀‖) :=
            mul_le_mul_of_nonneg_left (hTs_le _) (inv_nonneg.mpr hρ_pos.le)
        _ ≤ ρ⁻¹ * (C_Ts * (Real.sqrt (m : ℝ) * r_cov)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_sub (by positivity))
              (inv_nonneg.mpr hρ_pos.le)
        _ = ρ⁻¹ * ρ := by dsimp [ρ]; ring
        _ = 1 := inv_mul_cancel₀ hρ_pos.ne'
    exact (PiLp.norm_apply_le (y_c c) i).trans hnorm_y
  -- Re-bin `bucket` onto level-`M_grid` grid cells `b : Fin m → Fin (2 * M_grid)`.
  let fiber : (Fin m → Fin (2 * M_grid)) → Finset (EuclideanSpace ℝ (Fin m)) :=
    fun b ↦ bucket.filter fun c ↦ gridIdx m M_grid hMg_pos (y_c c) = b
  let g : (Fin m → Fin (2 * M_grid)) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
    fun b ↦ ∑ c ∈ fiber b, h c
  -- Verify Fourier support of `g b` for `hps`.
  have hg_supp : ∀ b : Fin m → Fin (2 * M_grid),
      tsupport (𝓕 (g b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆
        hypersurfaceVerticalNbhd φ' (4 * ((M_grid : ℝ)⁻¹) ^ 2)
          (U' ∩ unitFreqCube m ∩
            hypersurfaceCube (gridCenter m M_grid b) (4 * (M_grid : ℝ)⁻¹)) := by
    intro b
    have hsub_u : tsupport (𝓕 (g b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆
        ⋃ c ∈ fiber b, tsupport (𝓕 (h c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) :=
      tsupport_fourier_sum_subset_biUnion (fiber b) h
    refine hsub_u.trans (Set.iUnion₂_subset fun c hc ↦ ?_)
    have hc_b : c ∈ bucket := (Finset.mem_filter.mp hc).1
    have hc_idx : gridIdx m M_grid hMg_pos (y_c c) = b := (Finset.mem_filter.mp hc).2
    have hh_supp := tsupport_fourier_affinePhase_pullback (G x₀) x₀ T hρ_pos
      (hf c (hbucket_𝓣 c hc_b))
    refine hh_supp.trans (hypersurfaceVerticalNbhd_mono ?_ ?_)
    · -- Vertical thickness `ρ⁻¹^2 * (A * δ) ≤ 4 * (M_grid⁻¹)^2`.
      calc ρ⁻¹ ^ 2 * (A * δ)
          ≤ (N_cov : ℝ) ^ 2 * (A * δ) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (inv_nonneg.mpr hρ_pos.le) hρ_inv_le 2) (by positivity)
        _ ≤ (N_cov : ℝ) ^ 2 * (A ^ 2 * δ) := by
            have hAA : A ≤ A ^ 2 := by nlinarith
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAA hδ0.le) (by positivity)
        _ = (A * (N_cov : ℝ) * Real.sqrt δ) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hδ0.le]; ring
        _ ≤ ((M_grid : ℝ)⁻¹) ^ 2 :=
            pow_le_pow_left₀ hAδ_pos.le hAδ_le_invMg 2
        _ ≤ 4 * ((M_grid : ℝ)⁻¹) ^ 2 := by nlinarith [sq_nonneg (M_grid : ℝ)⁻¹]
    · -- Horizontal containment in `U' ∩ [-1,1]^m ∩ Q(gridCenter m M_grid b, 4 / M_grid)`.
      intro y hy
      set x : EuclideanSpace ℝ (Fin m) := x₀ + ρ • T y
      have hx_cube : x ∈ unitFreqCube m := hy.1
      have hx_c : x ∈ hypersurfaceCube c (A * Real.sqrt δ) := hy.2
      have hanch_c : anchor c ∈ hypersurfaceCube c (A * Real.sqrt δ) :=
        cubeAnchor_mem_cube (hbucket_ne c hc_b)
      have hx_anch : ∀ i : Fin m, |x i - anchor c i| ≤ A * Real.sqrt δ := fun i ↦ by
        have h1 : |x i - c i| ≤ A * Real.sqrt δ / 2 := hx_c i
        have h2 : |anchor c i - c i| ≤ A * Real.sqrt δ / 2 := hanch_c i
        have heq : x i - anchor c i = (x i - c i) - (anchor c i - c i) := by ring
        rw [heq]; exact (abs_sub _ _).trans (by linarith)
      have hy_id : y = ρ⁻¹ • T.symm (x - x₀) := by
        have hsub : x - x₀ = ρ • T y := by dsimp [x]; abel
        rw [hsub, map_smul, ContinuousLinearEquiv.symm_apply_apply, smul_smul,
          inv_mul_cancel₀ hρ_pos.ne', one_smul]
      have hy_in_unit : y ∈ unitFreqCube m := by
        rw [mem_unitFreqCube_iff_abs_le]
        intro i
        have hx_x₀ : ∀ j : Fin m, |(x - x₀) j| ≤ r_cov := fun j ↦ by
          simp only [PiLp.sub_apply]
          have h1 := hx_anch j
          have h2 := hanchor_x₀ c hc_b j
          have hsmall' : A * Real.sqrt δ < r_cov / 2 := by
            have : (2 * (N_cov : ℝ))⁻¹ = r_cov / 2 := by dsimp [r_cov]; field_simp [hNr_pos.ne']
            linarith
          have heq : x j - x₀ j = (x j - anchor c j) + (anchor c j - x₀ j) := by ring
          rw [heq]; exact (abs_add_le _ _).trans (by linarith)
        have hnorm_x : ‖x - x₀‖ ≤ Real.sqrt (m : ℝ) * r_cov :=
          hpNorm_le_sqrt_mul_ofAbsLe hr_cov_pos.le hx_x₀
        have hnorm_y : ‖y‖ ≤ 1 := by
          rw [hy_id, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ_pos)]
          calc ρ⁻¹ * ‖T.symm (x - x₀)‖
              ≤ ρ⁻¹ * (C_Ts * ‖x - x₀‖) :=
                mul_le_mul_of_nonneg_left (hTs_le _) (inv_nonneg.mpr hρ_pos.le)
            _ ≤ ρ⁻¹ * (C_Ts * (Real.sqrt (m : ℝ) * r_cov)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_x (by positivity))
                  (inv_nonneg.mpr hρ_pos.le)
            _ = ρ⁻¹ * ρ := by dsimp [ρ]; ring
            _ = 1 := inv_mul_cancel₀ hρ_pos.ne'
        exact (PiLp.norm_apply_le y i).trans hnorm_y
      refine ⟨⟨hx_cube, hy_in_unit⟩, ?_⟩
      intro i
      have hy_sub : y - y_c c = ρ⁻¹ • T.symm (x - anchor c) := by
        rw [hy_id]; dsimp [y_c]
        rw [← smul_sub, ← map_sub]
        congr 2; abel
      have hnorm_xa : ‖x - anchor c‖ ≤ Real.sqrt (m : ℝ) * (A * Real.sqrt δ) :=
        hpNorm_le_sqrt_mul_ofAbsLe (by positivity) fun j ↦ by
          simpa [PiLp.sub_apply] using hx_anch j
      have hdist_yyc : ‖y - y_c c‖ ≤ (M_grid : ℝ)⁻¹ := by
        rw [hy_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ_pos)]
        calc ρ⁻¹ * ‖T.symm (x - anchor c)‖
            ≤ ρ⁻¹ * (C_Ts * ‖x - anchor c‖) :=
              mul_le_mul_of_nonneg_left (hTs_le _) (inv_nonneg.mpr hρ_pos.le)
          _ ≤ ρ⁻¹ * (C_Ts * (Real.sqrt (m : ℝ) * (A * Real.sqrt δ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_xa (by positivity))
                (inv_nonneg.mpr hρ_pos.le)
          _ = A * (N_cov : ℝ) * Real.sqrt δ := by
              dsimp [ρ, r_cov]
              field_simp [show C_Ts ≠ 0 by linarith, hsm_pos.ne', hNr_pos.ne']
          _ ≤ (M_grid : ℝ)⁻¹ := hAδ_le_invMg
      have hyc_b : |y_c c i - gridCenter m M_grid b i| ≤ (M_grid : ℝ)⁻¹ / 2 := by
        have hmem := mem_gridCube_gridIdx hMg_pos (hy_c_cube c hc_b)
        simpa [hc_idx] using hmem i
      have htri : |y i - gridCenter m M_grid b i| ≤
          |y i - y_c c i| + |y_c c i - gridCenter m M_grid b i| := by
        have : y i - gridCenter m M_grid b i =
            (y i - y_c c i) + (y_c c i - gridCenter m M_grid b i) := by ring
        rw [this]; exact abs_add_le _ _
      have hy_diff : |y i - y_c c i| ≤ (M_grid : ℝ)⁻¹ := by
        have : |(y - y_c c) i| ≤ ‖y - y_c c‖ := PiLp.norm_apply_le (y - y_c c) i
        simpa [PiLp.sub_apply] using this.trans hdist_yyc
      linarith
  -- Fiber cardinality bound `((fiber b).card : ℝ) ≤ B_fib`.
  have hfiber_card : ∀ b : Fin m → Fin (2 * M_grid), ((fiber b).card : ℝ) ≤ B_fib := by
    intro b
    rcases (fiber b).eq_empty_or_nonempty with hemp | ⟨c₁, hc₁⟩
    · rw [hemp, Finset.card_empty, Nat.cast_zero]; linarith
    · have hsub_𝓣 : fiber b ⊆ 𝓣 := fun c hc ↦ hbucket_𝓣 c (Finset.mem_filter.mp hc).1
      have hc₁_b : c₁ ∈ bucket := (Finset.mem_filter.mp hc₁).1
      have hc₁_idx : gridIdx m M_grid hMg_pos (y_c c₁) = b := (Finset.mem_filter.mp hc₁).2
      have hnear : ∀ c ∈ fiber b, ∀ i : Fin m,
          |c i - c₁ i| ≤ (2 * (m : ℝ) * A * C_T * C_Ts + A) * Real.sqrt δ := by
        intro c hc i
        have hc_b : c ∈ bucket := (Finset.mem_filter.mp hc).1
        have hc_idx : gridIdx m M_grid hMg_pos (y_c c) = b := (Finset.mem_filter.mp hc).2
        have hy_diff : ∀ j : Fin m, |(y_c c - y_c c₁) j| ≤ (M_grid : ℝ)⁻¹ := fun j ↦ by
          have h1 : |y_c c j - gridCenter m M_grid b j| ≤ (M_grid : ℝ)⁻¹ / 2 := by
            simpa [hc_idx] using (mem_gridCube_gridIdx hMg_pos (hy_c_cube c hc_b)) j
          have h2 : |y_c c₁ j - gridCenter m M_grid b j| ≤ (M_grid : ℝ)⁻¹ / 2 := by
            simpa [hc₁_idx] using (mem_gridCube_gridIdx hMg_pos (hy_c_cube c₁ hc₁_b)) j
          have heq : (y_c c - y_c c₁) j =
              (y_c c j - gridCenter m M_grid b j) - (y_c c₁ j - gridCenter m M_grid b j) := by
            simp only [PiLp.sub_apply]; ring
          rw [heq]; exact (abs_sub _ _).trans (by linarith)
        have hnorm_y : ‖y_c c - y_c c₁‖ ≤ Real.sqrt (m : ℝ) * (M_grid : ℝ)⁻¹ :=
          hpNorm_le_sqrt_mul_ofAbsLe (inv_nonneg.mpr hMgr_pos.le) hy_diff
        have hanch_eq : anchor c - anchor c₁ = ρ • T (y_c c - y_c c₁) := by
          dsimp [y_c]
          rw [← smul_sub, ← map_sub, map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_smul,
            mul_inv_cancel₀ hρ_pos.ne', one_smul]
          abel
        have hnorm_a : ‖anchor c - anchor c₁‖ ≤
            (2 * (m : ℝ) * A * C_T * C_Ts) * Real.sqrt δ := by
          rw [hanch_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
          calc ρ * ‖T (y_c c - y_c c₁)‖
              ≤ ρ * (C_T * ‖y_c c - y_c c₁‖) :=
                mul_le_mul_of_nonneg_left (hT_le _) hρ_pos.le
            _ ≤ ρ * (C_T * (Real.sqrt (m : ℝ) * (M_grid : ℝ)⁻¹)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_y (by positivity))
                  hρ_pos.le
            _ ≤ ρ * (C_T * (Real.sqrt (m : ℝ) * (2 * A * (N_cov : ℝ) * Real.sqrt δ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hinvMg_lt.le hsm_pos.le) (by positivity)) hρ_pos.le
            _ = (2 * (Real.sqrt (m : ℝ)) ^ 2 * A * C_T * C_Ts) * Real.sqrt δ := by
                dsimp [ρ, r_cov]
                field_simp [hNr_pos.ne']
            _ = (2 * (m : ℝ) * A * C_T * C_Ts) * Real.sqrt δ := by
                rw [Real.sq_sqrt (Nat.cast_nonneg m)]
        have ha_i : |anchor c i - anchor c₁ i| ≤
            (2 * (m : ℝ) * A * C_T * C_Ts) * Real.sqrt δ := by
          have : |(anchor c - anchor c₁) i| ≤ ‖anchor c - anchor c₁‖ :=
            PiLp.norm_apply_le (anchor c - anchor c₁) i
          simpa [PiLp.sub_apply] using this.trans hnorm_a
        have hc_a : |anchor c i - c i| ≤ A * Real.sqrt δ / 2 :=
          cubeAnchor_mem_cube (hbucket_ne c hc_b) i
        have hc₁_a : |anchor c₁ i - c₁ i| ≤ A * Real.sqrt δ / 2 :=
          cubeAnchor_mem_cube (hbucket_ne c₁ hc₁_b) i
        have heq : c i - c₁ i =
            (anchor c i - anchor c₁ i) - (anchor c i - c i) + (anchor c₁ i - c₁ i) := by ring
        rw [heq]
        have htri1 := abs_add_le ((anchor c i - anchor c₁ i) - (anchor c i - c i))
          (anchor c₁ i - c₁ i)
        have htri2 := abs_sub (anchor c i - anchor c₁ i) (anchor c i - c i)
        linarith
      have hcard := tiling_overlap_card_le h𝓣 hsub_𝓣 (by positivity) c₁ hnear
      refine hcard.trans (pow_le_pow_left₀ (by positivity) ?_ m)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hprod_ge1 : 1 ≤ (m : ℝ) * C_T * C_Ts :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hm1 hCT_ge1) hCTs_ge1
      have hA_le : A ≤ (m : ℝ) * A * C_T * C_Ts := by nlinarith
      have h1_le : 1 ≤ (m : ℝ) * A * C_T * C_Ts := hA.trans hA_le
      linarith
  -- Invoke `hps` on `g`, expand each `g b`, and pull back via `decoupling_schwartzFreqAffine`.
  have hdec := hps s hs_le U' φ' G' H' hφ' M_grid hMg_pos g hg_supp
  have hgb_pow : ∀ b : Fin m → Fin (2 * M_grid),
      ∫⁻ x, ‖(g b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p ≤
        ENNReal.ofReal B_fib ^ p *
          ∑ c ∈ fiber b, ∫⁻ x, ‖(h c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := by
    intro b
    calc ∫⁻ x, ‖(g b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p
        ≤ ∫⁻ x, (((fiber b).card : ℝ≥0∞) ^ (p - 1) *
            ∑ c ∈ fiber b, ‖(h c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) := by
          refine lintegral_mono fun x ↦ ?_
          have hgx : (g b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x =
              ∑ c ∈ fiber b, (h c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x := by
            simp [g]
          rw [hgx]
          exact (ENNReal.rpow_le_rpow (eNorm_sum_le (fiber b)
            fun c ↦ (h c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x) hp_pos.le).trans
            (ennreal_sum_rpow_le_card_mul_sum_rpow (fiber b) hp1
              fun c ↦ ‖(h c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ)
      _ = ((fiber b).card : ℝ≥0∞) ^ (p - 1) *
            ∑ c ∈ fiber b, ∫⁻ x, ‖(h c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
            (ENNReal.natCast_ne_top _))]
          congr 1
          exact lintegral_finsetSum _ fun c _ ↦ (h c).continuous.eNorm.measurable.pow_const p
      _ ≤ ENNReal.ofReal B_fib ^ p *
            ∑ c ∈ fiber b, ∫⁻ x, ‖(h c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := by
          refine mul_le_mul_left ?_ _
          rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _)
            (by linarith), ENNReal.ofReal_rpow_of_nonneg (by linarith) hp_pos.le]
          refine ENNReal.ofReal_le_ofReal ?_
          calc ((fiber b).card : ℝ) ^ (p - 1)
              ≤ B_fib ^ (p - 1) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) (hfiber_card b) (by linarith)
            _ ≤ B_fib ^ p := Real.rpow_le_rpow_of_exponent_le hBfib_ge1 (by linarith)
  have hsum_h : ∀ x, ∑ c ∈ bucket, (h c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x =
      ∑ b : Fin m → Fin (2 * M_grid), (g b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x := fun x ↦ by
    simp only [g, sum_apply]
    exact (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
  have hsum_int : ∑ b : Fin m → Fin (2 * M_grid),
        ∑ c ∈ fiber b, ∫⁻ x, ‖(h c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p =
      ∑ c ∈ bucket, ∫⁻ x, ‖(h c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  have hcomb_h : (∫⁻ x, ‖∑ c ∈ bucket,
        (h c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
      ENNReal.ofReal (B_fib * D_grid) *
        (∑ c ∈ bucket, ∫⁻ x, ‖(h c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
    have hlhs : ∫⁻ x, ‖∑ c ∈ bucket, (h c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p =
        ∫⁻ x, ‖∑ b : Fin m → Fin (2 * M_grid),
          (g b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p :=
      lintegral_congr fun x ↦ by rw [hsum_h x]
    have hrhs_sum : ∑ b : Fin m → Fin (2 * M_grid),
          ∫⁻ x, ‖(g b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p ≤
        ENNReal.ofReal B_fib ^ p *
          ∑ c ∈ bucket, ∫⁻ x, ‖(h c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := by
      calc _ ≤ ∑ b : Fin m → Fin (2 * M_grid), (ENNReal.ofReal B_fib ^ p *
              ∑ c ∈ fiber b, ∫⁻ x, ‖(h c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) :=
            Finset.sum_le_sum fun b _ ↦ hgb_pow b
        _ = _ := by rw [← Finset.mul_sum, hsum_int]
    have hrhs_r := ENNReal.rpow_le_rpow hrhs_sum (by positivity : (0 : ℝ) ≤ 1 / p)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at hrhs_r
    rw [hlhs]
    calc (∫⁻ x, ‖∑ b : Fin m → Fin (2 * M_grid),
            (g b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p)
        ≤ ENNReal.ofReal D_grid *
            (ENNReal.ofReal B_fib *
              (∑ c ∈ bucket,
                ∫⁻ x, ‖(h c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p)) :=
          hdec.trans (mul_le_mul_right hrhs_r _)
      _ = ENNReal.ofReal (B_fib * D_grid) *
            (∑ c ∈ bucket,
              ∫⁻ x, ‖(h c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hDgrid_pos.le, mul_comm D_grid B_fib]
  have hcomb_f := (decoupling_schwartzFreqAffine_lintegral_iff A_cle.symm (-A_cle.symm b₀)
    hp_pos (ENNReal.ofReal (B_fib * D_grid)) bucket f).mp hcomb_h
  have hpow_f := ENNReal.rpow_le_rpow hcomb_f hp_pos.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one, ENNReal.rpow_one] at hpow_f
  exact hpow_f

/-- Bourgain–Demeter $\ell^p(L^p)$ decoupling for nondegenerate $C^3$ curved hypersurfaces: for
`m ≥ 1`, there exists a dimensional curvature exponent `C_dim > 0` such that for all `ε > 0`,
`2 ≤ p ≤ 2 * (m + 2) / m`, `M ≥ 0`, and `A ≥ 1`, there exists `C_dec > 0` such that for every
`K ≥ 1`, `0 < δ < 1`, phase `φ` satisfying `HasBoundedC3NormOnUnitCube m φ M` and
`HasNonzeroGaussianCurvatureOnUnitCube m φ K`, cube tiling `𝓣` at scale `Real.sqrt δ`, and
family `f` satisfying `IsHypersurfaceDecouplingSupported φ δ A 𝓣 f`, the $L^p$ norm of
`∑ c ∈ 𝓣, f c` is bounded by `C_dec * K ^ C_dim * δ ^ (-ε) * (𝓣.card : ℝ) ^ (1 / 2 - 1 / p)`
times the $\ell^p(L^p)$ norm of `f`. -/
theorem bourgainDemeter_nondegenerate_hypersurface_lp_aux {m : ℕ} (hm : 1 ≤ m) :
    ∃ C_dim : ℝ, 0 < C_dim ∧ ∀ (ε p M A : ℝ),
      0 < ε → 2 ≤ p → p ≤ 2 * ((m : ℝ) + 2) / (m : ℝ) → 0 ≤ M → 1 ≤ A →
      ∃ C_dec : ℝ, 0 < C_dec ∧ ∀ (K δ : ℝ), 1 ≤ K → 0 < δ → δ < 1 →
        ∀ φ, HasBoundedC3NormOnUnitCube m φ M → HasNonzeroGaussianCurvatureOnUnitCube m φ K →
          ∀ 𝓣, IsHypersurfaceCubeTiling m (Real.sqrt δ) 𝓣 → ∀ f,
            IsHypersurfaceDecouplingSupported φ δ A 𝓣 f →
              eLpNorm (∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ))
                  (ENNReal.ofReal p) volume ≤
                ENNReal.ofReal (C_dec * K ^ C_dim * δ ^ (-ε) *
                    (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)) *
                  (∑ c ∈ 𝓣, eLpNorm (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
                    (ENNReal.ofReal p) volume ^ p) ^ (1 / p) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsm_pos : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  refine ⟨4 * (m : ℝ), by positivity, fun ε p M A hε hp hp_hi _hM hA ↦ ?_⟩
  have hp_pos : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have h12p_nn : 0 ≤ (1 : ℝ) / 2 - 1 / p := by
    have : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp
    linarith
  obtain ⟨η₀, C_ps, hη₀_pos, hCps_pos, hps⟩ := pramanikSeeger_grid_decoupling hm hε hp hp_hi
  let M_H : ℝ := max 1 M
  have hMH_ge1 : 1 ≤ M_H := le_max_left 1 M
  let C_N : ℝ := 1 + M_H ^ (3 * m + 2) * Real.sqrt (m : ℝ) / η₀
  have hCN_ge1 : 1 ≤ C_N := by
    dsimp [C_N]; linarith [show 0 ≤ M_H ^ (3 * m + 2) * Real.sqrt (m : ℝ) / η₀ by positivity]
  let C_large : ℝ := (8 * A * C_N) ^ m
  let C_small : ℝ := (2 * C_N) ^ m * (7 * (m : ℝ) * A * M_H ^ (m + 1)) ^ m * C_ps
  let C_dec : ℝ := max C_large C_small
  have hCdec_pos : 0 < C_dec := lt_of_lt_of_le (by dsimp [C_large]; positivity) (le_max_left _ _)
  refine ⟨C_dec, hCdec_pos, fun K δ hK hδ0 hδ1 φ hφ hcurv 𝓣 h𝓣 f hf ↦ ?_⟩
  have hsδ_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hK_rpow : K ^ (4 * (m : ℝ)) = K ^ (4 * m) := by
    rw [← Real.rpow_natCast]; congr 1; push_cast; ring
  have hδ_neg_ge1 : 1 ≤ δ ^ (-ε) := by
    rw [Real.rpow_neg hδ0.le]
    exact one_le_inv_iff₀.mpr ⟨Real.rpow_pos_of_pos hδ0 _, Real.rpow_le_one hδ0.le hδ1.le hε.le⟩
  -- Convert `eLpNorm` target to the equivalent `lintegral`-power inequality.
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsum_eq : (∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) =
      ((∑ c ∈ 𝓣, f c : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
        EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by
    ext x; simp
  have hsum_cont : Continuous (∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) :=
    hsum_eq ▸ (∑ c ∈ 𝓣, f c).continuous
  have hlhs_eq : eLpNorm (∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ))
      (ENNReal.ofReal p) volume =
      (∫⁻ x, ‖∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hsum_cont.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp_pos.le]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    rw [Finset.sum_apply]
  have hrhs_eq : (∑ c ∈ 𝓣, eLpNorm (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
        (ENNReal.ofReal p) volume ^ p) ^ (1 / p) =
      (∑ c ∈ 𝓣, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop (f c).continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne',
      ENNReal.rpow_one]
  rw [hlhs_eq, hrhs_eq]
  -- Choose the cover scale `N_cov` depending on `K` and `M_H` (independent of `δ`).
  let C_T : ℝ := Real.sqrt (K * M_H ^ (m - 1))
  let C_Ts : ℝ := Real.sqrt M_H
  have hCT_le : C_T ≤ K * M_H ^ m := by
    have hsq : K * M_H ^ (m - 1) ≤ (K * M_H ^ m) ^ 2 := by
      have hK_sq : K ≤ K ^ 2 := by nlinarith
      have hMH_pow : M_H ^ (m - 1) ≤ M_H ^ (2 * m) := pow_le_pow_right₀ hMH_ge1 (by omega)
      calc K * M_H ^ (m - 1) ≤ K ^ 2 * M_H ^ (2 * m) :=
            mul_le_mul hK_sq hMH_pow (by positivity) (by positivity)
        _ = (K * M_H ^ m) ^ 2 := by rw [mul_pow, ← pow_mul]; ring_nf
    calc C_T = Real.sqrt (K * M_H ^ (m - 1)) := rfl
      _ ≤ Real.sqrt ((K * M_H ^ m) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = K * M_H ^ m := Real.sqrt_sq (by positivity)
  have hCTs_le : C_Ts ≤ M_H := by
    calc C_Ts = Real.sqrt M_H := rfl
      _ ≤ Real.sqrt (M_H ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = M_H := Real.sqrt_sq (by positivity)
  let X_cov : ℝ := C_T ^ 3 * C_Ts * Real.sqrt (m : ℝ) * M_H / η₀
  let N_cov : ℕ := max 1 ⌈X_cov⌉₊
  have hN_pos : 0 < N_cov := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hNr_pos : (0 : ℝ) < (N_cov : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_scale : C_T ^ 3 * (C_Ts * Real.sqrt (m : ℝ) * (N_cov : ℝ)⁻¹) * M_H ≤ η₀ := by
    have hX_le : X_cov ≤ (N_cov : ℝ) :=
      (Nat.le_ceil X_cov).trans (by exact_mod_cast le_max_right 1 ⌈X_cov⌉₊)
    have hmul : X_cov * (η₀ * (N_cov : ℝ)⁻¹) ≤ (N_cov : ℝ) * (η₀ * (N_cov : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_right hX_le (by positivity)
    have hlhs : X_cov * (η₀ * (N_cov : ℝ)⁻¹) =
        C_T ^ 3 * (C_Ts * Real.sqrt (m : ℝ) * (N_cov : ℝ)⁻¹) * M_H := by
      dsimp [X_cov]; field_simp [hη₀_pos.ne', hNr_pos.ne']
    have hrhs : (N_cov : ℝ) * (η₀ * (N_cov : ℝ)⁻¹) = η₀ := by field_simp [hNr_pos.ne']
    linarith
  have hN_le : (N_cov : ℝ) ≤ K ^ 3 * C_N := by
    have hK3_ge1 : 1 ≤ K ^ 3 := one_le_pow₀ hK
    have hX_le : X_cov ≤ K ^ 3 * (M_H ^ (3 * m + 2) * Real.sqrt (m : ℝ) / η₀) := by
      have h1 : C_T ^ 3 * C_Ts * M_H ≤ K ^ 3 * M_H ^ (3 * m + 2) := by
        have hCT3 : C_T ^ 3 ≤ (K * M_H ^ m) ^ 3 := pow_le_pow_left₀ (by positivity) hCT_le 3
        calc C_T ^ 3 * C_Ts * M_H
            ≤ (K * M_H ^ m) ^ 3 * M_H * M_H := by
              have ha := mul_le_mul hCT3 hCTs_le (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_right ha (by positivity)
          _ = K ^ 3 * M_H ^ (3 * m + 2) := by
              rw [mul_pow, ← pow_mul]; ring_nf
      dsimp [X_cov]
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hη₀_pos]
      calc C_T ^ 3 * C_Ts * Real.sqrt (m : ℝ) * M_H
          = (C_T ^ 3 * C_Ts * M_H) * Real.sqrt (m : ℝ) := by ring
        _ ≤ (K ^ 3 * M_H ^ (3 * m + 2)) * Real.sqrt (m : ℝ) :=
            mul_le_mul_of_nonneg_right h1 hsm_pos.le
        _ = K ^ 3 * (M_H ^ (3 * m + 2) * Real.sqrt (m : ℝ)) := by ring
    rcases le_max_iff.mp (le_refl N_cov) with h1 | h1
    · have hN1 : N_cov = 1 := le_antisymm h1 (le_max_left 1 _)
      rw [hN1, Nat.cast_one]
      exact one_le_mul_of_one_le_of_one_le hK3_ge1 hCN_ge1
    · have hN2 : (N_cov : ℝ) ≤ (⌈X_cov⌉₊ : ℝ) := by exact_mod_cast h1
      have hceil : (⌈X_cov⌉₊ : ℝ) ≤ X_cov + 1 :=
        (Nat.ceil_lt_add_one (by dsimp [X_cov]; positivity)).le
      dsimp [C_N]
      nlinarith
  -- Split into large-`δ` (trivial Hölder) vs small-`δ` (cover + spectral reduction).
  by_cases hsmall : A * Real.sqrt δ < (2 * (N_cov : ℝ))⁻¹
  · -- Small-`δ` main case: filter to active tiles, partition by `τ`, apply bucket reduction.
    set 𝓣_act := 𝓣.filter fun c ↦ (unitFreqCube m ∩ hypersurfaceCube c (A * Real.sqrt δ)).Nonempty
    have hzero : ∀ c ∈ 𝓣, c ∉ 𝓣_act → f c = 0 := fun c hc hnot ↦ by
      have hempty : ¬ (unitFreqCube m ∩ hypersurfaceCube c (A * Real.sqrt δ)).Nonempty :=
        fun hne ↦ hnot (Finset.mem_filter.mpr ⟨hc, hne⟩)
      have hFc0 : 𝓕 (f c) = 0 := by
        ext ξ
        rw [SchwartzMap.fourier_coe]
        refine image_eq_zero_of_notMem_tsupport fun hξ ↦ ?_
        exact hempty ⟨hypersurfaceHorizProj ξ, (hf c hc hξ).1⟩
      have hinv := congrArg 𝓕⁻ hFc0
      simpa [FourierTransform.fourierInv_fourier_eq] using hinv
    have hsum_act : ∀ x, ∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x =
        ∑ c ∈ 𝓣_act, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x := fun x ↦
      (Finset.sum_subset (Finset.filter_subset _ _) fun c hc hnot ↦ by
        simp [hzero c hc hnot]).symm
    let M_grid : ℕ := ⌊(A * (N_cov : ℝ) * Real.sqrt δ)⁻¹⌋₊
    let B_fib : ℝ := (7 * (m : ℝ) * A * C_T * C_Ts) ^ m
    let D_grid : ℝ := C_ps * (M_grid : ℝ) ^ ε * (M_grid : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p))
    let bucket : (Fin m → Fin (2 * N_cov)) → Finset (EuclideanSpace ℝ (Fin m)) :=
      fun τ ↦ 𝓣_act.filter fun c ↦ gridIdx m N_cov hN_pos (cubeAnchor m (A * Real.sqrt δ) c) = τ
    have hbucket_bd : ∀ τ : Fin m → Fin (2 * N_cov),
        ∫⁻ x, ‖∑ c ∈ bucket τ, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p ≤
          ENNReal.ofReal (B_fib * D_grid) ^ p *
            ∑ c ∈ bucket τ, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p :=
      fun τ ↦ spectralReduction_cover_bucket hm hN_pos hp hA hK hδ0 hCps_pos
        hφ hcurv h𝓣 hf hps hN_scale hsmall τ (bucket τ)
        (fun c hc ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1)
        (fun c hc ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2)
        (fun c hc ↦ (Finset.mem_filter.mp hc).2)
    have hsum_part : ∀ x, ∑ c ∈ 𝓣_act, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x =
        ∑ τ : Fin m → Fin (2 * N_cov),
          ∑ c ∈ bucket τ, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x := fun x ↦
      (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
    have hsum_int : ∑ τ : Fin m → Fin (2 * N_cov),
          ∑ c ∈ bucket τ, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p =
        ∑ c ∈ 𝓣_act, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    have hcard_cov : (Finset.univ : Finset (Fin m → Fin (2 * N_cov))).card = (2 * N_cov) ^ m := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hpow_tot : ∫⁻ x, ‖∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p ≤
        ((((2 * N_cov) ^ m : ℕ) : ℝ≥0∞) ^ (p - 1) * ENNReal.ofReal (B_fib * D_grid) ^ p) *
          ∑ c ∈ 𝓣, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := by
      calc ∫⁻ x, ‖∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p
          = ∫⁻ x, ‖∑ τ : Fin m → Fin (2 * N_cov),
              ∑ c ∈ bucket τ, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p :=
            lintegral_congr fun x ↦ by rw [hsum_act x, hsum_part x]
        _ ≤ ∫⁻ x, ((((2 * N_cov) ^ m : ℕ) : ℝ≥0∞) ^ (p - 1) *
              ∑ τ : Fin m → Fin (2 * N_cov),
                ‖∑ c ∈ bucket τ, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) := by
            refine lintegral_mono fun x ↦ ?_
            have h1 := ENNReal.rpow_le_rpow (eNorm_sum_le Finset.univ
              fun τ ↦ ∑ c ∈ bucket τ, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x) hp_pos.le
            have h2 := ennreal_sum_rpow_le_card_mul_sum_rpow Finset.univ hp1
              fun τ ↦ ‖∑ c ∈ bucket τ, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ
            rw [hcard_cov] at h2; exact h1.trans h2
        _ = ((((2 * N_cov) ^ m : ℕ) : ℝ≥0∞) ^ (p - 1)) *
              ∑ τ : Fin m → Fin (2 * N_cov),
                ∫⁻ x, ‖∑ c ∈ bucket τ, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := by
            rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
              (ENNReal.natCast_ne_top _))]
            congr 1
            refine lintegral_finsetSum _ fun τ _ ↦ ?_
            have heq : (fun x ↦ ∑ c ∈ bucket τ,
                  (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x) =
                ((∑ c ∈ bucket τ, f c : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
                  EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by
              ext x; simp
            have hcont : Continuous (fun x ↦ ∑ c ∈ bucket τ,
                (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x) :=
              heq ▸ (∑ c ∈ bucket τ, f c).continuous
            exact hcont.eNorm.measurable.pow_const p
        _ ≤ ((((2 * N_cov) ^ m : ℕ) : ℝ≥0∞) ^ (p - 1)) *
              ∑ τ : Fin m → Fin (2 * N_cov), (ENNReal.ofReal (B_fib * D_grid) ^ p *
                ∑ c ∈ bucket τ, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) :=
            mul_le_mul_right (Finset.sum_le_sum fun τ _ ↦ hbucket_bd τ) _
        _ = ((((2 * N_cov) ^ m : ℕ) : ℝ≥0∞) ^ (p - 1) * ENNReal.ofReal (B_fib * D_grid) ^ p) *
              ∑ c ∈ 𝓣_act, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := by
            rw [← Finset.mul_sum, hsum_int, mul_assoc]
        _ ≤ _ := mul_le_mul_right (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) _
    have hr := ENNReal.rpow_le_rpow hpow_tot (by positivity : (0 : ℝ) ≤ 1 / p)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at hr
    refine hr.trans (mul_le_mul_left ?_ _)
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _)
      (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hMg_le_inv : (M_grid : ℝ) ≤ (Real.sqrt δ)⁻¹ := by
      have hfl : (M_grid : ℝ) ≤ (A * (N_cov : ℝ) * Real.sqrt δ)⁻¹ := Nat.floor_le (by positivity)
      have hAN_ge1 : 1 ≤ A * (N_cov : ℝ) :=
        one_le_mul_of_one_le_of_one_le hA (by exact_mod_cast hN_pos)
      calc (M_grid : ℝ) ≤ (A * (N_cov : ℝ) * Real.sqrt δ)⁻¹ := hfl
        _ ≤ (1 * Real.sqrt δ)⁻¹ := inv_anti₀ (by positivity)
            (mul_le_mul_of_nonneg_right hAN_ge1 hsδ_pos.le)
        _ = (Real.sqrt δ)⁻¹ := by rw [one_mul]
    have hMg_eps : (M_grid : ℝ) ^ ε ≤ δ ^ (-ε) := by
      have hinv_le : (Real.sqrt δ)⁻¹ ≤ δ⁻¹ := by
        have hδ_le_sδ : δ ≤ Real.sqrt δ := by
          have : δ ^ 2 ≤ (Real.sqrt δ) ^ 2 := by rw [Real.sq_sqrt hδ0.le]; nlinarith
          nlinarith
        exact inv_anti₀ hδ0 hδ_le_sδ
      rw [Real.rpow_neg hδ0.le, ← Real.inv_rpow hδ0.le]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (hMg_le_inv.trans hinv_le) hε.le
    have hMg_card : (M_grid : ℝ) ^ ((m : ℝ) * ((1 : ℝ) / 2 - 1 / p)) ≤
        (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) := by
      have hpow_le : (M_grid : ℝ) ^ m ≤ (𝓣.card : ℝ) := by
        have h1 : (M_grid : ℝ) ≤ 2 / Real.sqrt δ := by
          calc (M_grid : ℝ) ≤ (Real.sqrt δ)⁻¹ := hMg_le_inv
            _ = 1 / Real.sqrt δ := (one_div _).symm
            _ ≤ 2 / Real.sqrt δ := div_le_div_of_nonneg_right (by norm_num) hsδ_pos.le
        exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 m).trans h𝓣.two_div_pow_le_card
      rw [Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast]
      exact Real.rpow_le_rpow (by positivity) hpow_le h12p_nn
    have hD_le : D_grid ≤ C_ps * δ ^ (-ε) * (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) := by
      dsimp [D_grid]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hMg_eps hCps_pos.le) hMg_card
        (by positivity) (by positivity)
    have hB_le : B_fib ≤ K ^ m * (7 * (m : ℝ) * A * M_H ^ (m + 1)) ^ m := by
      dsimp [B_fib]
      have hbase : 7 * (m : ℝ) * A * C_T * C_Ts ≤ K * (7 * (m : ℝ) * A * M_H ^ (m + 1)) := by
        have hprod : C_T * C_Ts ≤ K * M_H ^ (m + 1) := by
          calc C_T * C_Ts ≤ (K * M_H ^ m) * M_H :=
                mul_le_mul hCT_le hCTs_le (by positivity) (by positivity)
            _ = K * M_H ^ (m + 1) := by rw [pow_succ]; ring
        calc 7 * (m : ℝ) * A * C_T * C_Ts
            = (7 * (m : ℝ) * A) * (C_T * C_Ts) := by ring
          _ ≤ (7 * (m : ℝ) * A) * (K * M_H ^ (m + 1)) :=
              mul_le_mul_of_nonneg_left hprod (by positivity)
          _ = K * (7 * (m : ℝ) * A * M_H ^ (m + 1)) := by ring
      calc (7 * (m : ℝ) * A * C_T * C_Ts) ^ m
          ≤ (K * (7 * (m : ℝ) * A * M_H ^ (m + 1))) ^ m :=
            pow_le_pow_left₀ (by positivity) hbase m
        _ = K ^ m * (7 * (m : ℝ) * A * M_H ^ (m + 1)) ^ m := mul_pow _ _ _
    have hcov_le : (((2 * N_cov) ^ m : ℕ) : ℝ) ^ ((p - 1) * (1 / p)) ≤
        K ^ (3 * m) * (2 * C_N) ^ m := by
      have hge1 : (1 : ℝ) ≤ (((2 * N_cov) ^ m : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_pow m (2 * N_cov) (by omega)
      have hexp : (p - 1) * (1 / p) ≤ 1 := by rw [mul_one_div, div_le_one hp_pos]; linarith
      calc (((2 * N_cov) ^ m : ℕ) : ℝ) ^ ((p - 1) * (1 / p))
          ≤ (((2 * N_cov) ^ m : ℕ) : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hge1 hexp
        _ = (2 * (N_cov : ℝ)) ^ m := by rw [Real.rpow_one]; push_cast; rfl
        _ ≤ (2 * (K ^ 3 * C_N)) ^ m :=
            pow_le_pow_left₀ (by positivity) (by linarith) m
        _ = K ^ (3 * m) * (2 * C_N) ^ m := by
            rw [show 2 * (K ^ 3 * C_N) = K ^ 3 * (2 * C_N) by ring, mul_pow, ← pow_mul]
    calc (((2 * N_cov) ^ m : ℕ) : ℝ) ^ ((p - 1) * (1 / p)) * (B_fib * D_grid)
        ≤ (K ^ (3 * m) * (2 * C_N) ^ m) *
            ((K ^ m * (7 * (m : ℝ) * A * M_H ^ (m + 1)) ^ m) *
              (C_ps * δ ^ (-ε) * (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p))) :=
          mul_le_mul hcov_le (mul_le_mul hB_le hD_le (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = C_small * (K ^ (3 * m) * K ^ m) * δ ^ (-ε) *
            (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) := by dsimp [C_small]; ring
      _ = C_small * K ^ (4 * (m : ℝ)) * δ ^ (-ε) *
            (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) := by
          rw [hK_rpow, ← pow_add, show 3 * m + m = 4 * m by omega]
      _ ≤ C_dec * K ^ (4 * (m : ℝ)) * δ ^ (-ε) *
            (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) := by
          have hcs : C_small ≤ C_dec := le_max_right _ _
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcs (by positivity)) (by positivity)) (by positivity)
  · -- Large-`δ` base case `(2 * N_cov)⁻¹ ≤ A * √δ`: trivial Hölder over `𝓣`.
    have hlarge : (2 * (N_cov : ℝ))⁻¹ ≤ A * Real.sqrt δ := not_lt.mp hsmall
    have hpow_triv : ∫⁻ x, ‖∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p ≤
        (𝓣.card : ℝ≥0∞) ^ (p - 1) *
          ∑ c ∈ 𝓣, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := by
      calc ∫⁻ x, ‖∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p
          ≤ ∫⁻ x, ((𝓣.card : ℝ≥0∞) ^ (p - 1) *
              ∑ c ∈ 𝓣, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) := by
            refine lintegral_mono fun x ↦ ?_
            exact (ENNReal.rpow_le_rpow (eNorm_sum_le 𝓣
              fun c ↦ (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x) hp_pos.le).trans
              (ennreal_sum_rpow_le_card_mul_sum_rpow 𝓣 hp1
                fun c ↦ ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ)
        _ = _ := by
            rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
              (ENNReal.natCast_ne_top _))]
            congr 1
            exact lintegral_finsetSum _ fun c _ ↦ (f c).continuous.eNorm.measurable.pow_const p
    have hr := ENNReal.rpow_le_rpow hpow_triv (by positivity : (0 : ℝ) ≤ 1 / p)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul] at hr
    refine hr.trans (mul_le_mul_left ?_ _)
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _)
      (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard_ge1 : (1 : ℝ) ≤ (𝓣.card : ℝ) := by exact_mod_cast h𝓣.nonempty.card_pos
    have hdiv_le : 4 / Real.sqrt δ ≤ K ^ 3 * (8 * A * C_N) := by
      have h1 : 4 / Real.sqrt δ ≤ 8 * A * (N_cov : ℝ) := by
        rw [div_le_iff₀ hsδ_pos]
        have hmul := mul_le_mul_of_nonneg_left hlarge (by positivity : (0 : ℝ) ≤ 8 * (N_cov : ℝ))
        have hlhs : 8 * (N_cov : ℝ) * (2 * (N_cov : ℝ))⁻¹ = 4 := by field_simp [hNr_pos.ne']; ring
        linarith
      calc 4 / Real.sqrt δ ≤ 8 * A * (N_cov : ℝ) := h1
        _ ≤ 8 * A * (K ^ 3 * C_N) := mul_le_mul_of_nonneg_left hN_le (by positivity)
        _ = K ^ 3 * (8 * A * C_N) := by ring
    have hcard_le : (𝓣.card : ℝ) ≤ C_dec * K ^ (4 * (m : ℝ)) * δ ^ (-ε) := by
      calc (𝓣.card : ℝ) ≤ (4 / Real.sqrt δ) ^ m := h𝓣.card_le_four_div_pow
        _ ≤ (K ^ 3 * (8 * A * C_N)) ^ m := pow_le_pow_left₀ (by positivity) hdiv_le m
        _ = C_large * K ^ (3 * m) := by rw [mul_pow, ← pow_mul]; dsimp [C_large]; ring
        _ ≤ C_dec * K ^ (4 * m) :=
            mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ hK (by omega))
              (by positivity) (by positivity)
        _ = C_dec * K ^ (4 * (m : ℝ)) * 1 := by rw [hK_rpow, mul_one]
        _ ≤ C_dec * K ^ (4 * (m : ℝ)) * δ ^ (-ε) :=
            mul_le_mul_of_nonneg_left hδ_neg_ge1 (by positivity)
    have hexp_le : (p - 1) * (1 / p) ≤ 1 + ((1 : ℝ) / 2 - 1 / p) := by
      have : (p - 1) * (1 / p) = 1 - 1 / p := by field_simp [hp_pos.ne']
      linarith
    calc (𝓣.card : ℝ) ^ ((p - 1) * (1 / p))
        ≤ (𝓣.card : ℝ) ^ (1 + ((1 : ℝ) / 2 - 1 / p)) :=
          Real.rpow_le_rpow_of_exponent_le hcard_ge1 hexp_le
      _ = (𝓣.card : ℝ) * (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) := by
          rw [Real.rpow_add (by linarith), Real.rpow_one]
      _ ≤ (C_dec * K ^ (4 * (m : ℝ)) * δ ^ (-ε)) * (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)

end CurvedHypersurfaceDecoupling

end MeasureTheory
