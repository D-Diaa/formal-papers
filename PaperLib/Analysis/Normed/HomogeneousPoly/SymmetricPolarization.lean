module

public import PaperLib.Algebra.Group.SymmetricMultilinear
public import PaperLib.Analysis.Normed.HomogeneousPoly.Derivative
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Banach's Symmetric Polarization Theorem and Homogeneous Polynomial Derivative Bounds

Banach's 1938 symmetric polarization theorem on real inner product spaces and its consequences for
the polarization norm, polynomial Fréchet derivatives, and first-order Markov-type derivative bounds
of continuous homogeneous polynomials under standard Lean axioms:

1. **Symmetric continuous multilinear maps** (`PaperLib.ContinuousMultilinearMap.IsSymmetric`):
   coordinate-permutation invariance lifting `MultilinearMap.IsSymmetric`, preservation under index
   equivalences and left composition with continuous linear maps, and symmetry of the Mazur--Orlicz
   polarization `PaperLib.ContinuousHomogeneousPoly.polarize` over `ℝ` or `ℂ`.
2. **Banach's symmetric polarization theorem** (Banach 1938, *Studia Math.* 7, 36--44):
   for any real inner product space `E`, real normed space `F`, finite index type `ι`, and symmetric
   `A : ContinuousMultilinearMap ℝ (fun _ : ι ↦ E) F`, diagonal bounds on the closed unit ball of
   `E` control `A` on all tuples (`abs_le_of_isSymmetric_fin`, `abs_le_of_isSymmetric`,
   `norm_apply_le_of_isSymmetric`, `opNorm_le_of_isSymmetric`), yielding the exact operator-norm
   formulas `norm_eq_sSup_closedBall_of_isSymmetric`, `norm_eq_sSup_sphere_of_isSymmetric`, and
   `sSup_sphere_eq_sSup_diag_sphere_of_isSymmetric`.
3. **Isometric polarization and Fréchet derivative bounds**
   (`namespace PaperLib.InnerProductSpace`):
   `‖polarize P‖ = ‖P‖` (`PaperLib.InnerProductSpace.norm_polarize_eq`) and sharp falling-factorial
   norm bounds for `iteratedFDeriv`, `polyDeriv`, and `fderiv`
   (`norm_iteratedFDeriv_homogeneousPoly_le`, `norm_polyDeriv_le`,
   `norm_fderiv_homogeneousPoly_le`, `sSup_sphere_norm_fderiv_homogeneousPoly_le`).
4. **Sharpness witnesses**:
   explicit bilinear forms on `EuclideanSpace ℝ (Fin 2)` and `PiLp 1 (fun _ : Fin 2 ↦ ℝ)` showing
   that neither symmetry nor the inner-product structure on `E` can be omitted.

## Main declarations

* `PaperLib.ContinuousMultilinearMap.IsSymmetric`,
  `PaperLib.ContinuousMultilinearMap.isSymmetric_def`,
  `PaperLib.ContinuousMultilinearMap.isSymmetric_iff`,
  `PaperLib.ContinuousMultilinearMap.IsSymmetric.apply_comp`,
  `PaperLib.ContinuousMultilinearMap.IsSymmetric.domDomCongr`,
  `PaperLib.ContinuousMultilinearMap.IsSymmetric.compContinuousLinearMap_left`,
  `PaperLib.ContinuousMultilinearMap.isSymmetric_polarize`.
* `PaperLib.ContinuousMultilinearMap.abs_le_of_isSymmetric_fin`,
  `PaperLib.ContinuousMultilinearMap.abs_le_of_isSymmetric`,
  `PaperLib.ContinuousMultilinearMap.norm_apply_le_of_isSymmetric`,
  `PaperLib.ContinuousMultilinearMap.opNorm_le_of_isSymmetric`,
  `PaperLib.ContinuousMultilinearMap.norm_eq_sSup_closedBall_of_isSymmetric`,
  `PaperLib.ContinuousMultilinearMap.norm_eq_sSup_sphere_of_isSymmetric`,
  `PaperLib.ContinuousMultilinearMap.sSup_sphere_eq_sSup_diag_sphere_of_isSymmetric`.
* `PaperLib.InnerProductSpace.norm_polarize_eq`,
  `PaperLib.InnerProductSpace.norm_iteratedFDeriv_homogeneousPoly_le`,
  `PaperLib.InnerProductSpace.norm_polyDeriv_le`,
  `PaperLib.InnerProductSpace.norm_fderiv_homogeneousPoly_le`,
  `PaperLib.InnerProductSpace.sSup_sphere_norm_fderiv_homogeneousPoly_le`.
* `PaperLib.ContinuousMultilinearMap.exists_not_isSymmetric_sSup_sphere_lt_norm`,
  `PaperLib.ContinuousMultilinearMap.exists_isSymmetric_lpOne_sSup_closedBall_lt_norm`.
-/

public section
noncomputable section

namespace PaperLib

open Finset Metric Set
open scoped BigOperators RealInnerProductSpace

/-! ### Part 1: Symmetric continuous multilinear maps -/

namespace ContinuousMultilinearMap

open _root_.ContinuousMultilinearMap

section IsSymmetricBasic

variable {R ι E F : Type*} [Semiring R] [AddCommMonoid E] [Module R E] [TopologicalSpace E]
  [AddCommMonoid F] [Module R F] [TopologicalSpace F]

/-- A continuous multilinear map `A : E^ι → F` is symmetric if its underlying multilinear map is
invariant under every coordinate permutation `σ : Equiv.Perm ι`. -/
def IsSymmetric (A : ContinuousMultilinearMap R (fun _ : ι ↦ E) F) : Prop :=
  A.toMultilinearMap.IsSymmetric

/-- Explicit definition of `PaperLib.ContinuousMultilinearMap.IsSymmetric`. -/
theorem isSymmetric_def (A : ContinuousMultilinearMap R (fun _ : ι ↦ E) F) :
    IsSymmetric A = A.toMultilinearMap.IsSymmetric := by
  rfl

/-- Pointwise permutation-invariance characterization of
`PaperLib.ContinuousMultilinearMap.IsSymmetric`. -/
@[grind =]
theorem isSymmetric_iff {A : ContinuousMultilinearMap R (fun _ : ι ↦ E) F} :
    IsSymmetric A ↔ ∀ (σ : Equiv.Perm ι) (v : ι → E), A (v ∘ σ) = A v := by
  exact MultilinearMap.isSymmetric_iff

/-- Applying a symmetric continuous multilinear map to a permuted tuple `v ∘ σ` returns `A v`. -/
theorem IsSymmetric.apply_comp {A : ContinuousMultilinearMap R (fun _ : ι ↦ E) F}
    (hA : IsSymmetric A) (σ : Equiv.Perm ι) (v : ι → E) :
    A (v ∘ σ) = A v :=
  isSymmetric_iff.mp hA σ v

/-- Symmetry of a continuous multilinear map is preserved under index equivalences. -/
theorem IsSymmetric.domDomCongr {ι' : Type*} {A : ContinuousMultilinearMap R (fun _ : ι ↦ E) F}
    (hA : IsSymmetric A) (e : ι ≃ ι') :
    IsSymmetric (A.domDomCongr e) := by
  rw [isSymmetric_iff]
  intro σ v
  simp only [domDomCongr_apply]
  simpa [Function.comp_def] using hA.apply_comp (e.trans (σ.trans e.symm)) (v ∘ e)

/-- Post-composing a symmetric continuous multilinear map with a continuous linear map preserves
symmetry. -/
theorem IsSymmetric.compContinuousLinearMap_left {G : Type*} [AddCommMonoid G] [Module R G]
    [TopologicalSpace G] {A : ContinuousMultilinearMap R (fun _ : ι ↦ E) F}
    (hA : IsSymmetric A) (L : F →L[R] G) :
    IsSymmetric (L.compContinuousMultilinearMap A) := by
  rw [isSymmetric_iff]
  intro σ v
  simp [hA.apply_comp σ v]

end IsSymmetricBasic

/-- Over `ℝ` or `ℂ`, the Mazur--Orlicz polarization `polarize P` of any continuous `m`-homogeneous
polynomial `P` is symmetric. -/
theorem isSymmetric_polarize {𝕜 E F : Type*} {m : ℕ} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (P : PaperLib.ContinuousHomogeneousPoly 𝕜 m E F) :
    IsSymmetric (PaperLib.ContinuousHomogeneousPoly.polarize P) := by
  rw [isSymmetric_iff]
  intro σ v
  exact DFunLike.congr_fun (PaperLib.ContinuousHomogeneousPoly.polarize_domDomCongr P σ) v

/-! ### Part 2: Banach's symmetric polarization theorem on real inner product spaces -/

private lemma update_update_comp_swap {α : Type*} {r : ℕ} (u : Fin r → α) {i j : Fin r}
    (hij : i ≠ j) (x y : α) :
    Function.update (Function.update u i x) j y ∘ Equiv.swap i j =
      Function.update (Function.update u i y) j x := by
  ext k
  simp only [Function.comp_apply]
  by_cases hki : k = i
  · subst hki
    simp [Equiv.swap_apply_left, Function.update_of_ne hij]
  · by_cases hkj : k = j
    · subst hkj
      simp [Equiv.swap_apply_right, Function.update_of_ne hij]
    · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, Function.update_of_ne hki,
        Function.update_of_ne hkj]

private lemma sum_update_update_eq {M : Type*} [AddCommMonoid M] {r : ℕ} (u : Fin r → M)
    {i j : Fin r} (hij : i ≠ j) (x y : M) :
    (∑ k : Fin r, Function.update (Function.update u i x) j y k) =
      (∑ k ∈ (Finset.univ.erase j).erase i, u k) + (x + y) := by
  have hj : j ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ j
  have hi : i ∈ (Finset.univ : Finset (Fin r)).erase j :=
    Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  rw [← Finset.add_sum_erase _ _ hj, ← Finset.add_sum_erase _ _ hi]
  have hrest :
      (∑ k ∈ (Finset.univ.erase j).erase i, Function.update (Function.update u i x) j y k) =
        ∑ k ∈ (Finset.univ.erase j).erase i, u k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [Function.update_of_ne hkj, Function.update_of_ne hki]
  rw [hrest]
  simp only [Function.update_self, Function.update_of_ne hij]
  abel

private lemma exists_unit_vector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : ∃ u : E, ‖u‖ = 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  refine ⟨‖x‖⁻¹ • x, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hxn]

private lemma exists_diag_unit_max_fin {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [Nontrivial W] {r : ℕ} (hr : 1 ≤ r)
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ W) ℝ) (hB : IsSymmetric B) :
    ∃ z : W, ‖z‖ = 1 ∧ ∀ u : Fin r → W, (∀ i, ‖u i‖ = 1) → |B u| ≤ |B (fun _ ↦ z)| := by
  obtain ⟨z₀, hz₀⟩ := exists_unit_vector (E := W)
  let K : Set (Fin r → W) := Set.pi Set.univ fun _ : Fin r ↦ Metric.sphere (0 : W) 1
  have hK_iff (u : Fin r → W) : u ∈ K ↔ ∀ i, ‖u i‖ = 1 := by simp [K]
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_sphere (0 : W) 1
  have hK_ne : K.Nonempty := ⟨fun _ ↦ z₀, (hK_iff _).mpr fun _ ↦ hz₀⟩
  obtain ⟨u₀, hu₀K, hu₀_max⟩ := hK_comp.exists_isMaxOn hK_ne B.cont.abs.continuousOn
  set L : ℝ := |B u₀|
  by_cases hL : L ≤ 0
  · refine ⟨z₀, hz₀, fun u hu ↦ ?_⟩
    have hle : |B u| ≤ L := isMaxOn_iff.mp hu₀_max u ((hK_iff u).mpr hu)
    exact (hle.trans hL).trans (abs_nonneg _)
  · push Not at hL
    let Mset : Set (Fin r → W) := K ∩ {u | |B u| = L}
    have hM_comp : IsCompact Mset :=
      hK_comp.inter_right (isClosed_eq B.cont.abs continuous_const)
    have hM_ne : Mset.Nonempty := ⟨u₀, hu₀K, rfl⟩
    let Φ : (Fin r → W) → ℝ := fun u ↦ ‖∑ k : Fin r, u k‖ ^ 2
    have hΦ_cont : Continuous Φ := by fun_prop
    obtain ⟨u, ⟨huK, huL⟩, hu_max⟩ := hM_comp.exists_isMaxOn hM_ne hΦ_cont.continuousOn
    have hu_unit : ∀ k, ‖u k‖ = 1 := (hK_iff u).mp huK
    have hu_const : ∀ i j : Fin r, u i = u j := by
      by_contra hnot
      push Not at hnot
      obtain ⟨i, j, hab⟩ := hnot
      have hij : i ≠ j := fun h ↦ hab (congrArg u h)
      let upd (x y : W) : Fin r → W := Function.update (Function.update u i x) j y
      let q (x y : W) : ℝ := B (upd x y)
      have hq_add_r (x y₁ y₂ : W) : q x (y₁ + y₂) = q x y₁ + q x y₂ :=
        B.map_update_add (Function.update u i x) j y₁ y₂
      have hq_smul_r (x : W) (c : ℝ) (y : W) : q x (c • y) = c * q x y :=
        B.map_update_smul (Function.update u i x) j c y
      have hq_symm (x y : W) : q x y = q y x := by
        dsimp only [q, upd]
        rw [← update_update_comp_swap u hij y x, hB.apply_comp]
      have hq_add_l (x₁ x₂ y : W) : q (x₁ + x₂) y = q x₁ y + q x₂ y := by
        rw [hq_symm, hq_add_r, hq_symm y x₁, hq_symm y x₂]
      have hq_smul_l (c : ℝ) (x y : W) : q (c • x) y = c * q x y := by
        rw [hq_symm, hq_smul_r, hq_symm]
      have hq_diag_smul (c : ℝ) (z : W) : q (c • z) (c • z) = c ^ 2 * q z z := by
        rw [hq_smul_l, hq_smul_r]; ring
      have hupd_K {w : W} (hw : ‖w‖ = 1) : upd w w ∈ K := by
        refine (hK_iff _).mpr fun k ↦ ?_
        by_cases hkj : k = j
        · subst hkj; simp [upd, hw]
        · by_cases hki : k = i
          · subst hki; simp [upd, hkj, hw]
          · simp [upd, hkj, hki, hu_unit k]
      have hq_diag_le (z : W) : |q z z| ≤ L * ‖z‖ ^ 2 := by
        by_cases hz0 : z = 0
        · subst hz0
          have hzB : q 0 0 = 0 := B.map_coord_zero j (by simp [upd])
          simp [hzB]
        · have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
          let w : W := ‖z‖⁻¹ • z
          have hw : ‖w‖ = 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hzn]
          have hqw : |q w w| ≤ L := isMaxOn_iff.mp hu₀_max _ (hupd_K hw)
          have hz_eq : z = ‖z‖ • w := (smul_inv_smul₀ hzn z).symm
          conv_lhs => rw [hz_eq]
          rw [hq_diag_smul, abs_mul, abs_pow, abs_norm, mul_comm L]
          exact mul_le_mul_of_nonneg_left hqw (sq_nonneg ‖z‖)
      have hq_polar :
          q (u i + u j) (u i + u j) - q (u i - u j) (u i - u j) = 4 * q (u i) (u j) := by
        have hsub : u i - u j = u i + (-1 : ℝ) • u j := by rw [neg_one_smul, sub_eq_add_neg]
        simp only [hsub, hq_add_l, hq_add_r, hq_smul_l, hq_smul_r, hq_symm (u j) (u i)]
        ring
      have hupd_self : upd (u i) (u j) = u := by simp [upd]
      have hq_ab : |q (u i) (u j)| = L := by
        rw [show q (u i) (u j) = B u from congrArg B hupd_self, huL]
      have hpar : ‖u i + u j‖ ^ 2 + ‖u i - u j‖ ^ 2 = 4 := by
        have h := parallelogram_law_with_norm ℝ (u i) (u j)
        nlinarith [hu_unit i, hu_unit j]
      have htri : 4 * L ≤ |q (u i + u j) (u i + u j)| + |q (u i - u j) (u i - u j)| := by
        calc 4 * L = |4 * q (u i) (u j)| := by rw [abs_mul, hq_ab]; norm_num
          _ = |q (u i + u j) (u i + u j) - q (u i - u j) (u i - u j)| := by rw [hq_polar]
          _ ≤ |q (u i + u j) (u i + u j)| + |q (u i - u j) (u i - u j)| := abs_sub _ _
      have heq_add : |q (u i + u j) (u i + u j)| = L * ‖u i + u j‖ ^ 2 := by
        nlinarith [hq_diag_le (u i + u j), hq_diag_le (u i - u j)]
      have heq_sub : |q (u i - u j) (u i - u j)| = L * ‖u i - u j‖ ^ 2 := by
        nlinarith [hq_diag_le (u i + u j), hq_diag_le (u i - u j)]
      set d : W := u i + u j
      set t : ℝ := ‖d‖
      have ht_nn : 0 ≤ t := norm_nonneg d
      have ht_lt : t ^ 2 < 4 := by
        have hsub_ne : u i - u j ≠ 0 := sub_ne_zero.mpr hab
        have hsub_pos : 0 < ‖u i - u j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hsub_ne)
        linarith
      obtain ⟨w, hw_unit, hqw, hd_eq⟩ :
          ∃ w : W, ‖w‖ = 1 ∧ |q w w| = L ∧ d = t • w := by
        by_cases hd0 : d = 0
        · refine ⟨u i, hu_unit i, ?_, by simp [t, hd0]⟩
          have hbj : u j = -u i := eq_neg_of_add_eq_zero_right hd0
          have h2u : u i - u j = (2 : ℝ) • u i := by rw [hbj, sub_neg_eq_add, two_smul]
          rw [h2u, hq_diag_smul, norm_smul, Real.norm_eq_abs, hu_unit i] at heq_sub
          norm_num [abs_mul] at heq_sub
          linarith
        · have htn : t ≠ 0 := norm_ne_zero_iff.mpr hd0
          let w : W := t⁻¹ • d
          have hw : ‖w‖ = 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg ht_nn, inv_mul_cancel₀ htn]
          have hd_eq : d = t • w := (smul_inv_smul₀ htn d).symm
          refine ⟨w, hw, ?_, hd_eq⟩
          have hqd : |q d d| = t ^ 2 * |q w w| := by
            conv_lhs => rw [hd_eq]
            rw [hq_diag_smul, abs_mul, abs_of_nonneg (sq_nonneg t)]
          have ht2_pos : 0 < t ^ 2 := sq_pos_of_ne_zero htn
          nlinarith [heq_add, hqd]
      have hup_mem : upd w w ∈ Mset := ⟨hupd_K hw_unit, hqw⟩
      have hum_mem : upd (-w) (-w) ∈ Mset := by
        refine ⟨hupd_K (by simp [hw_unit]), ?_⟩
        change |q (-w) (-w)| = L
        have hneg : (-w : W) = (-1 : ℝ) • w := (neg_one_smul ℝ w).symm
        rw [hneg, hq_diag_smul]; norm_num [hqw]
      have hΦ_p : Φ (upd w w) ≤ Φ u := isMaxOn_iff.mp hu_max _ hup_mem
      have hΦ_m : Φ (upd (-w) (-w)) ≤ Φ u := isMaxOn_iff.mp hu_max _ hum_mem
      set S_rest : W := ∑ k ∈ (Finset.univ.erase j).erase i, u k
      have hsum_u : (∑ k : Fin r, u k) = S_rest + t • w := by
        have hd_def : u i + u j = d := rfl
        rw [← hupd_self, sum_update_update_eq u hij, hd_def, hd_eq]
      have hsum_p : (∑ k : Fin r, upd w w k) = S_rest + (2 : ℝ) • w := by
        rw [sum_update_update_eq u hij, two_smul]
      have hsum_m : (∑ k : Fin r, upd (-w) (-w) k) = S_rest - (2 : ℝ) • w := by
        rw [sum_update_update_eq u hij, sub_eq_add_neg, two_smul, neg_add]
      have hnorm_tw : ‖t • w‖ ^ 2 = t ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nn, hw_unit, mul_one]
      have hnorm_2w : ‖(2 : ℝ) • w‖ ^ 2 = 4 := by
        rw [norm_smul, Real.norm_eq_abs, hw_unit]; norm_num
      have h_exp_u : Φ u = ‖S_rest‖ ^ 2 + 2 * t * ⟪S_rest, w⟫ + t ^ 2 := by
        dsimp only [Φ]
        rw [hsum_u, norm_add_sq_real, inner_smul_right, hnorm_tw]; ring
      have h_exp_p : Φ (upd w w) = ‖S_rest‖ ^ 2 + 4 * ⟪S_rest, w⟫ + 4 := by
        dsimp only [Φ]
        rw [hsum_p, norm_add_sq_real, inner_smul_right, hnorm_2w]; ring
      have h_exp_m : Φ (upd (-w) (-w)) = ‖S_rest‖ ^ 2 - 4 * ⟪S_rest, w⟫ + 4 := by
        dsimp only [Φ]
        rw [hsum_m, norm_sub_sq_real, inner_smul_right, hnorm_2w]; ring
      have : t < 2 := by nlinarith
      nlinarith
    let i₀ : Fin r := ⟨0, hr⟩
    have hu_eq : u = fun _ ↦ u i₀ := funext fun k ↦ hu_const k i₀
    refine ⟨u i₀, hu_unit i₀, fun v hv ↦ ?_⟩
    rw [← hu_eq, huL]
    exact isMaxOn_iff.mp hu₀_max v ((hK_iff v).mpr hv)

/-- **Banach's symmetric polarization theorem (scalar `Fin r` form)** (Banach 1938): on a real inner
product space `E`, if a symmetric continuous `r`-multilinear form `A : E^r → ℝ` is bounded by
`M ≥ 0` on the diagonal of the closed unit ball, then `|A v| ≤ M * ∏ i, ‖v i‖` for all `v`. -/
theorem abs_le_of_isSymmetric_fin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℕ} {A : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ E) ℝ} (hA : IsSymmetric A)
    {M : ℝ} (hM0 : 0 ≤ M) (hdiag : ∀ u : E, ‖u‖ ≤ 1 → |A (fun _ ↦ u)| ≤ M)
    (v : Fin r → E) :
    |A v| ≤ M * ∏ i : Fin r, ‖v i‖ := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hv : v = fun _ ↦ (0 : E) := funext fun i ↦ Fin.elim0 i
    rw [hv]
    simpa using hdiag 0 (by simp)
  · by_cases hzero : ∃ i : Fin r, v i = 0
    · obtain ⟨i, hi⟩ := hzero
      rw [A.map_coord_zero i hi, abs_zero]
      exact mul_nonneg hM0 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    · push Not at hzero
      let W : Submodule ℝ E := Submodule.span ℝ (Set.range v)
      have hW_fd : FiniteDimensional ℝ W :=
        FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
      let vW : Fin r → W := fun i ↦ ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
      have hvW_ne0 : vW ⟨0, hr⟩ ≠ 0 := fun h0 ↦
        hzero ⟨0, hr⟩ (congrArg Subtype.val h0)
      have hW_nt : Nontrivial W := ⟨⟨vW ⟨0, hr⟩, 0, hvW_ne0⟩⟩
      let B : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ W) ℝ :=
        A.compContinuousLinearMap fun _ ↦ W.subtypeL
      have hB : IsSymmetric B := by
        rw [isSymmetric_iff]
        intro σ u
        exact hA.apply_comp σ fun i ↦ (u i : E)
      obtain ⟨z, hz_norm, hz_max⟩ := exists_diag_unit_max_fin hr B hB
      let uW : Fin r → W := fun i ↦ ‖v i‖⁻¹ • vW i
      have huW_unit (i : Fin r) : ‖uW i‖ = 1 := by
        have hvn : ‖v i‖ ≠ 0 := norm_ne_zero_iff.mpr (hzero i)
        change ‖‖v i‖⁻¹ • (v i : E)‖ = 1
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hvn]
      have hBuW : |B uW| ≤ M := by
        refine (hz_max uW huW_unit).trans ?_
        have hzE : ‖(z : E)‖ ≤ 1 := by rw [Submodule.norm_coe, hz_norm]
        exact hdiag (z : E) hzE
      have hv_eq : v = fun i ↦ ‖v i‖ • (uW i : E) := funext fun i ↦ by
        have hvn : ‖v i‖ ≠ 0 := norm_ne_zero_iff.mpr (hzero i)
        exact (smul_inv_smul₀ hvn (v i)).symm
      have hAv : A v = (∏ i : Fin r, ‖v i‖) * B uW := by
        conv_lhs => rw [hv_eq]
        simpa [B] using A.map_smul_univ (fun i : Fin r ↦ ‖v i‖) fun i ↦ (uW i : E)
      have hprod_nn : 0 ≤ ∏ i : Fin r, ‖v i‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
      rw [hAv, abs_mul, abs_of_nonneg hprod_nn, mul_comm]
      exact mul_le_mul_of_nonneg_right hBuW hprod_nn

/-- **Banach's symmetric polarization theorem (scalar `[Fintype ι]` form)**: on a real inner product
space `E`, if a symmetric continuous multilinear form `A : E^ι → ℝ` over a finite index type `ι` is
bounded by `M ≥ 0` on the diagonal of the closed unit ball, then `|A v| ≤ M * ∏ i, ‖v i‖` for all
`v : ι → E`. -/
theorem abs_le_of_isSymmetric {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A : ContinuousMultilinearMap ℝ (fun _ : ι ↦ E) ℝ}
    (hA : IsSymmetric A) {M : ℝ} (hM0 : 0 ≤ M)
    (hdiag : ∀ u : E, ‖u‖ ≤ 1 → |A (fun _ ↦ u)| ≤ M) (v : ι → E) :
    |A v| ≤ M * ∏ i : ι, ‖v i‖ := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hbound := abs_le_of_isSymmetric_fin (hA.domDomCongr e) hM0
    (fun u hu ↦ by simpa using hdiag u hu) (v ∘ e.symm)
  have happ : (A.domDomCongr e) (v ∘ e.symm) = A v := by
    rw [domDomCongr_apply]
    congr 1; ext i; simp [Function.comp_apply]
  have hprod : (∏ j : Fin (Fintype.card ι), ‖(v ∘ e.symm) j‖) = ∏ i : ι, ‖v i‖ :=
    Equiv.prod_comp e.symm fun i ↦ ‖v i‖
  rwa [happ, hprod] at hbound

/-- **Banach's symmetric polarization theorem (vector-valued tuple bound)**: for any real inner
product space `E`, real normed space `F`, finite index type `ι`, and symmetric
`A : ContinuousMultilinearMap ℝ (fun _ : ι ↦ E) F`, if `‖A (fun _ ↦ u)‖ ≤ M` (`M ≥ 0`) for all
`‖u‖ ≤ 1`, then `‖A v‖ ≤ M * ∏ i, ‖v i‖` for every `v : ι → E`. -/
theorem norm_apply_le_of_isSymmetric {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ContinuousMultilinearMap ℝ (fun _ : ι ↦ E) F} (hA : IsSymmetric A)
    {M : ℝ} (hM0 : 0 ≤ M) (hdiag : ∀ u : E, ‖u‖ ≤ 1 → ‖A (fun _ ↦ u)‖ ≤ M)
    (v : ι → E) :
    ‖A v‖ ≤ M * ∏ i : ι, ‖v i‖ := by
  have hC0 : 0 ≤ M * ∏ i : ι, ‖v i‖ :=
    mul_nonneg hM0 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  refine NormedSpace.norm_le_dual_bound (𝕜 := ℝ) (A v) hC0 fun φ ↦ ?_
  have hφA : IsSymmetric (φ.compContinuousMultilinearMap A) :=
    hA.compContinuousLinearMap_left φ
  have hφM0 : 0 ≤ M * ‖φ‖ := mul_nonneg hM0 (norm_nonneg φ)
  have hφ_diag (u : E) (hu : ‖u‖ ≤ 1) :
      |(φ.compContinuousMultilinearMap A) (fun _ ↦ u)| ≤ M * ‖φ‖ := by
    change |φ (A (fun _ ↦ u))| ≤ M * ‖φ‖
    rw [← Real.norm_eq_abs]
    exact (φ.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hdiag u hu) (norm_nonneg φ)).trans_eq
      (mul_comm _ _))
  have hval := abs_le_of_isSymmetric hφA hφM0 hφ_diag v
  simpa [Real.norm_eq_abs, mul_assoc, mul_left_comm, mul_comm] using hval

/-- **Banach's symmetric polarization theorem (operator-norm bound)**: for a symmetric continuous
multilinear map `A : E^ι → F` from a real inner product space `E` into a real normed space `F`,
`‖A (fun _ ↦ u)‖ ≤ M` (`M ≥ 0`) on `‖u‖ ≤ 1` implies `‖A‖ ≤ M`. -/
theorem opNorm_le_of_isSymmetric {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ContinuousMultilinearMap ℝ (fun _ : ι ↦ E) F} (hA : IsSymmetric A)
    {M : ℝ} (hM0 : 0 ≤ M) (hdiag : ∀ u : E, ‖u‖ ≤ 1 → ‖A (fun _ ↦ u)‖ ≤ M) :
    ‖A‖ ≤ M :=
  A.opNorm_le_bound hM0 (norm_apply_le_of_isSymmetric hA hM0 hdiag)

/-- On a real inner product space `E`, the operator norm of a symmetric continuous multilinear map
`A : E^ι → F` equals its diagonal supremum over the closed unit ball of `E`. -/
theorem norm_eq_sSup_closedBall_of_isSymmetric {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ContinuousMultilinearMap ℝ (fun _ : ι ↦ E) F} (hA : IsSymmetric A) :
    ‖A‖ = sSup { ‖A (fun _ ↦ u)‖ | (u : E) (_ : ‖u‖ ≤ 1) } := by
  set S : Set ℝ := { ‖A (fun _ ↦ u)‖ | (u : E) (_ : ‖u‖ ≤ 1) }
  have h0_mem : ‖A (fun _ ↦ (0 : E))‖ ∈ S := ⟨0, by simp, rfl⟩
  have h_ub : ∀ r ∈ S, r ≤ ‖A‖ := by
    rintro _ ⟨u, hu, rfl⟩
    refine (A.le_opNorm (fun _ ↦ u)).trans ?_
    rw [Finset.prod_const, Finset.card_univ]
    exact mul_le_of_le_one_right (norm_nonneg A) (pow_le_one₀ (norm_nonneg u) hu)
  have hbdd : BddAbove S := ⟨‖A‖, h_ub⟩
  refine le_antisymm ?_ (csSup_le ⟨_, h0_mem⟩ h_ub)
  have hS0 : 0 ≤ sSup S := (norm_nonneg _).trans (le_csSup hbdd h0_mem)
  exact opNorm_le_of_isSymmetric hA hS0 fun u hu ↦ le_csSup hbdd ⟨u, hu, rfl⟩

/-- On a nontrivial real inner product space `E`, the operator norm of a symmetric continuous
multilinear map `A : E^ι → F` equals its diagonal supremum over the unit sphere of `E`. -/
theorem norm_eq_sSup_sphere_of_isSymmetric {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ContinuousMultilinearMap ℝ (fun _ : ι ↦ E) F} (hA : IsSymmetric A) :
    ‖A‖ = sSup { ‖A (fun _ ↦ u)‖ | (u : E) (_ : ‖u‖ = 1) } := by
  set S : Set ℝ := { ‖A (fun _ ↦ u)‖ | (u : E) (_ : ‖u‖ = 1) }
  obtain ⟨u₀, hu₀⟩ := exists_unit_vector (E := E)
  have hu₀_mem : ‖A (fun _ ↦ u₀)‖ ∈ S := ⟨u₀, hu₀, rfl⟩
  have h_ub : ∀ r ∈ S, r ≤ ‖A‖ := by
    rintro _ ⟨u, hu, rfl⟩
    simpa [hu] using A.le_opNorm (fun _ ↦ u)
  have hbdd : BddAbove S := ⟨‖A‖, h_ub⟩
  have hS0 : 0 ≤ sSup S := (norm_nonneg _).trans (le_csSup hbdd hu₀_mem)
  refine le_antisymm ?_ (csSup_le ⟨_, hu₀_mem⟩ h_ub)
  refine opNorm_le_of_isSymmetric hA hS0 fun u hu ↦ ?_
  rcases isEmpty_or_nonempty ι with hι | hne
  · have heq : (fun _ : ι ↦ u) = fun _ ↦ u₀ := funext fun i ↦ IsEmpty.elim hι i
    rw [heq]
    exact le_csSup hbdd hu₀_mem
  · obtain ⟨i₀⟩ := hne
    by_cases hu0 : u = 0
    · subst hu0
      rw [A.map_coord_zero i₀ rfl, norm_zero]
      exact hS0
    · have hun : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
      let w : E := ‖u‖⁻¹ • u
      have hw : ‖w‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hun]
      have hu_eq : (fun _ : ι ↦ u) = fun _ ↦ ‖u‖ • w :=
        funext fun _ ↦ (smul_inv_smul₀ hun u).symm
      rw [hu_eq, A.map_smul_univ, Finset.prod_const, Finset.card_univ, norm_smul,
        Real.norm_eq_abs, abs_pow, abs_norm]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg u) hu)).trans (le_csSup hbdd ⟨w, hw, rfl⟩)

/-- On a nontrivial real inner product space `E`, the supremum of `|T u|` over tuples of unit
vectors coincides with the supremum of `|T (fun _ ↦ u)|` over unit vectors `u : E` for any
symmetric continuous multilinear form `T : E^ι → ℝ` over a finite index type `ι`. -/
theorem sSup_sphere_eq_sSup_diag_sphere_of_isSymmetric {ι E : Type*} [Finite ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    {T : ContinuousMultilinearMap ℝ (fun _ : ι ↦ E) ℝ} (hT : IsSymmetric T) :
    sSup { |T u| | (u : ι → E) (_ : ∀ i, ‖u i‖ = 1) } =
      sSup { |T (fun _ ↦ u)| | (u : E) (_ : ‖u‖ = 1) } := by
  cases nonempty_fintype ι
  have hrhs : ‖T‖ = sSup { |T (fun _ ↦ u)| | (u : E) (_ : ‖u‖ = 1) } := by
    simpa [Real.norm_eq_abs] using norm_eq_sSup_sphere_of_isSymmetric hT
  rw [← hrhs]
  set S : Set ℝ := { |T u| | (u : ι → E) (_ : ∀ i, ‖u i‖ = 1) }
  obtain ⟨u₀, hu₀⟩ := exists_unit_vector (E := E)
  have hu₀_mem : |T (fun _ ↦ u₀)| ∈ S := ⟨fun _ ↦ u₀, fun _ ↦ hu₀, rfl⟩
  have h_ub : ∀ r ∈ S, r ≤ ‖T‖ := by
    rintro _ ⟨u, hu, rfl⟩
    simpa [Real.norm_eq_abs, hu] using T.le_opNorm u
  have hbdd : BddAbove S := ⟨‖T‖, h_ub⟩
  have hS0 : 0 ≤ sSup S := (abs_nonneg _).trans (le_csSup hbdd hu₀_mem)
  refine le_antisymm (csSup_le ⟨_, hu₀_mem⟩ h_ub) ?_
  refine T.opNorm_le_bound hS0 fun v ↦ ?_
  by_cases hzero : ∃ i : ι, v i = 0
  · obtain ⟨i, hi⟩ := hzero
    rw [T.map_coord_zero i hi, norm_zero]
    exact mul_nonneg hS0 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  · push Not at hzero
    let w : ι → E := fun i ↦ ‖v i‖⁻¹ • v i
    have hw (i : ι) : ‖w i‖ = 1 := by
      have hvn : ‖v i‖ ≠ 0 := norm_ne_zero_iff.mpr (hzero i)
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hvn]
    have hv_eq : v = fun i ↦ ‖v i‖ • w i :=
      funext fun i ↦ (smul_inv_smul₀ (norm_ne_zero_iff.mpr (hzero i)) (v i)).symm
    have hprod_nn : 0 ≤ ∏ i : ι, ‖v i‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    conv_lhs => rw [hv_eq]
    rw [T.map_smul_univ, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hprod_nn, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_csSup hbdd ⟨w, hw, rfl⟩) hprod_nn

end ContinuousMultilinearMap

/-! ### Part 3: Isometric polarization and Fréchet derivative bounds on inner product spaces -/

namespace InnerProductSpace

open _root_.InnerProductSpace

section HomogeneousPolyBounds

variable {E F : Type*} {k m : ℕ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a real inner product space `E`, the symmetric polarization `polarize P` of any continuous
`m`-homogeneous polynomial `P : E → F` has operator norm equal to the polynomial norm `‖P‖`. -/
theorem norm_polarize_eq (P : PaperLib.ContinuousHomogeneousPoly ℝ m E F) :
    ‖PaperLib.ContinuousHomogeneousPoly.polarize P‖ = ‖P‖ := by
  refine le_antisymm ?_ (PaperLib.ContinuousHomogeneousPoly.norm_le_norm_polarize P)
  refine PaperLib.ContinuousMultilinearMap.opNorm_le_of_isSymmetric
    (PaperLib.ContinuousMultilinearMap.isSymmetric_polarize P) (norm_nonneg P) fun u hu ↦ ?_
  rw [P.polarize_diag u]
  exact (P.le_norm_mul_pow u).trans
    (mul_le_of_le_one_right (norm_nonneg P) (pow_le_one₀ (norm_nonneg u) hu))

/-- Sharp falling-factorial operator-norm bound for the `k`-th iterated Fréchet derivative of a
continuous `m`-homogeneous polynomial `P : E → F` (`k ≤ m`) on a real inner product space `E`. -/
theorem norm_iteratedFDeriv_homogeneousPoly_le (hkm : k ≤ m)
    (P : PaperLib.ContinuousHomogeneousPoly ℝ m E F) (x : E) :
    ‖iteratedFDeriv ℝ k P x‖ ≤ (Nat.descFactorial m k : ℝ) * ‖P‖ * ‖x‖ ^ (m - k) := by
  rw [PaperLib.ContinuousHomogeneousPoly.iteratedFDeriv_eq_descFactorial_smul_polarize hkm P x,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc,
    ← norm_polarize_eq P]
  exact mul_le_mul_of_nonneg_left
    (PaperLib.ContinuousMultilinearMap.norm_curryConstLeft_le hkm
      (PaperLib.ContinuousHomogeneousPoly.polarize P) x)
    (Nat.cast_nonneg _)

/-- Sharp falling-factorial polynomial-norm bound for the `k`-th polynomial Fréchet derivative
`PaperLib.ContinuousHomogeneousPoly.polyDeriv k P x` (`k ≤ m`) on a real inner product space
`E`. -/
theorem norm_polyDeriv_le (hkm : k ≤ m)
    (P : PaperLib.ContinuousHomogeneousPoly ℝ m E F) (x : E) :
    ‖PaperLib.ContinuousHomogeneousPoly.polyDeriv k P x‖ ≤
      (Nat.descFactorial m k : ℝ) * ‖P‖ * ‖x‖ ^ (m - k) := by
  simpa only [norm_polarize_eq P] using
    PaperLib.ContinuousHomogeneousPoly.norm_polyDeriv_le hkm P x

/-- Sharp first-order Fréchet derivative bound `‖fderiv ℝ P x‖ ≤ m * ‖P‖ * ‖x‖ ^ (m - 1)` (`1 ≤ m`)
for a continuous `m`-homogeneous polynomial `P : E → F` on a real inner product space `E`. -/
theorem norm_fderiv_homogeneousPoly_le (hm : 1 ≤ m)
    (P : PaperLib.ContinuousHomogeneousPoly ℝ m E F) (x : E) :
    ‖fderiv ℝ P x‖ ≤ (m : ℝ) * ‖P‖ * ‖x‖ ^ (m - 1) := by
  have hle : ‖fderiv ℝ P x‖ ≤ ‖iteratedFDeriv ℝ 1 P x‖ := by
    refine (fderiv ℝ P x).opNorm_le_bound (norm_nonneg _) fun y ↦ ?_
    have hy : (fderiv ℝ P x) y = iteratedFDeriv ℝ 1 P x (fun _ : Fin 1 ↦ y) :=
      (iteratedFDeriv_one_apply (𝕜 := ℝ) (f := P) (x := x) (fun _ : Fin 1 ↦ y)).symm
    rw [hy]
    simpa using (iteratedFDeriv ℝ 1 P x).le_opNorm (fun _ : Fin 1 ↦ y)
  exact hle.trans (by simpa [Nat.descFactorial_one] using
    norm_iteratedFDeriv_homogeneousPoly_le hm P x)

/-- Markov-type unit-sphere inequality on a nontrivial real inner product space `E`: for `1 ≤ m`,
the supremum of `‖fderiv ℝ P x‖` over the unit sphere is at most `m` times the supremum of `‖P x‖`
over the unit sphere. -/
theorem sSup_sphere_norm_fderiv_homogeneousPoly_le [Nontrivial E] (hm : 1 ≤ m)
    (P : PaperLib.ContinuousHomogeneousPoly ℝ m E F) :
    sSup { ‖fderiv ℝ P x‖ | (x : E) (_ : ‖x‖ = 1) } ≤
      (m : ℝ) * sSup { ‖P x‖ | (x : E) (_ : ‖x‖ = 1) } := by
  have hP_eq : ‖P‖ = sSup { ‖P x‖ | (x : E) (_ : ‖x‖ = 1) } := by
    rw [← norm_polarize_eq P,
      PaperLib.ContinuousMultilinearMap.norm_eq_sSup_sphere_of_isSymmetric
        (PaperLib.ContinuousMultilinearMap.isSymmetric_polarize P)]
    simp_rw [P.polarize_diag]
  rw [← hP_eq]
  obtain ⟨x₀, hx₀⟩ := PaperLib.ContinuousMultilinearMap.exists_unit_vector (E := E)
  refine csSup_le ⟨‖fderiv ℝ P x₀‖, x₀, hx₀, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  simpa [hx] using norm_fderiv_homogeneousPoly_le hm P x

end HomogeneousPolyBounds

end InnerProductSpace

/-! ### Part 4: Sharpness witnesses -/

namespace ContinuousMultilinearMap

open _root_.ContinuousMultilinearMap

/-- **Sharpness of `IsSymmetric`**: on `EuclideanSpace ℝ (Fin 2)`, the continuous bilinear form
`T(u, v) = u 0 * v 1` is not symmetric and has `‖T‖ = 1`, whereas its diagonal supremum over the
unit sphere equals `1 / 2`. -/
theorem exists_not_isSymmetric_sSup_sphere_lt_norm :
    ∃ T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ℝ,
      (∀ v, T v = v 0 0 * v 1 1) ∧
      ¬ IsSymmetric T ∧
      ‖T‖ = 1 ∧
      sSup { |T (fun _ ↦ u)| | (u : EuclideanSpace ℝ (Fin 2)) (_ : ‖u‖ = 1) } = 1 / 2 := by
  let proj (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 ↦ ℝ).toContinuousLinearMap
  let T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ℝ :=
    (_root_.ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compContinuousLinearMap
      ![proj 0, proj 1]
  have hT_apply (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) : T v = v 0 0 * v 1 1 := by
    simp [T, proj, Fin.prod_univ_two]
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have hnot_symm : ¬ IsSymmetric T := by
    intro hsym
    have hval := hsym.apply_comp (Equiv.swap (0 : Fin 2) 1) ![e₀, e₁]
    simp [hT_apply, e₀, e₁] at hval
  have hT_norm : ‖T‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine T.opNorm_le_bound zero_le_one fun v ↦ ?_
      rw [hT_apply, Real.norm_eq_abs, abs_mul, one_mul, Fin.prod_univ_two]
      exact mul_le_mul (PiLp.norm_apply_le (v 0) 0) (PiLp.norm_apply_le (v 1) 1)
        (abs_nonneg _) (norm_nonneg _)
    · have h1 := T.le_opNorm ![e₀, e₁]
      simpa [hT_apply, Fin.prod_univ_two, he₀_norm, he₁_norm, e₀, e₁] using h1
  have hsSup :
      sSup { |T (fun _ ↦ u)| | (u : EuclideanSpace ℝ (Fin 2)) (_ : ‖u‖ = 1) } = 1 / 2 := by
    set S : Set ℝ := { |T (fun _ ↦ u)| | (u : EuclideanSpace ℝ (Fin 2)) (_ : ‖u‖ = 1) }
    let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
    have hsq2 : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hu₀_norm : ‖u₀‖ = 1 := by
      have hsq : ‖u₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have hc0 : u₀ 0 = 1 / Real.sqrt 2 := rfl
        have hc1 : u₀ 1 = 1 / Real.sqrt 2 := rfl
        rw [hc0, hc1, Real.norm_eq_abs, sq_abs, hsq2]
        norm_num
      nlinarith [norm_nonneg u₀]
    have hu₀_val : |T (fun _ ↦ u₀)| = 1 / 2 := by
      rw [hT_apply]
      have hc0 : u₀ 0 = 1 / Real.sqrt 2 := rfl
      have hc1 : u₀ 1 = 1 / Real.sqrt 2 := rfl
      have hmul : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
        linear_combination hsq2
      rw [hc0, hc1, hmul]
      norm_num
    have hu₀_mem : (1 / 2 : ℝ) ∈ S := ⟨u₀, hu₀_norm, hu₀_val⟩
    have h_ub : ∀ r ∈ S, r ≤ 1 / 2 := by
      rintro _ ⟨u, hu, rfl⟩
      have hsq : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq u
        rw [hu, one_pow, Fin.sum_univ_two] at h
        simpa [Real.norm_eq_abs, sq_abs] using h.symm
      rw [hT_apply, abs_mul]
      have h_amgm : 2 * (|u 0| * |u 1|) ≤ |u 0| ^ 2 + |u 1| ^ 2 := by
        nlinarith [sq_nonneg (|u 0| - |u 1|)]
      rw [sq_abs, sq_abs, hsq] at h_amgm
      linarith
    exact le_antisymm (csSup_le ⟨_, hu₀_mem⟩ h_ub) (le_csSup ⟨1 / 2, h_ub⟩ hu₀_mem)
  exact ⟨T, hT_apply, hnot_symm, hT_norm, hsSup⟩

/-- **Sharpness of `InnerProductSpace`**: on `PiLp 1 (fun _ : Fin 2 ↦ ℝ)` (`ℓ¹_2`), the continuous
bilinear form `T(u, v) = u 0 * v 1 + u 1 * v 0` is symmetric and has `‖T‖ = 1`, whereas its
diagonal supremum over the closed unit ball equals `1 / 2`. -/
theorem exists_isSymmetric_lpOne_sSup_closedBall_lt_norm :
    ∃ T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ PiLp 1 (fun _ : Fin 2 ↦ ℝ)) ℝ,
      (∀ v, T v = v 0 0 * v 1 1 + v 1 0 * v 0 1) ∧
      IsSymmetric T ∧
      ‖T‖ = 1 ∧
      sSup { |T (fun _ ↦ u)| | (u : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) (_ : ‖u‖ ≤ 1) } = 1 / 2 := by
  let E₁ := PiLp 1 fun _ : Fin 2 ↦ ℝ
  let proj (i : Fin 2) : E₁ →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp
      (PiLp.continuousLinearEquiv 1 ℝ fun _ : Fin 2 ↦ ℝ).toContinuousLinearMap
  let T₀ : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E₁) ℝ :=
    (_root_.ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compContinuousLinearMap
      ![proj 0, proj 1]
  let T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E₁) ℝ :=
    T₀ + T₀.domDomCongr (Equiv.swap 0 1)
  have hproj (i : Fin 2) (u : E₁) : proj i u = u i := rfl
  have hT_apply (v : Fin 2 → E₁) : T v = v 0 0 * v 1 1 + v 1 0 * v 0 1 := by
    simp [T, T₀, Fin.prod_univ_two, hproj]
  have hnorm_E₁ (u : E₁) : ‖u‖ = |u 0| + |u 1| := by
    rw [PiLp.norm_eq_sum (p := 1) one_pos]
    simp [Fin.sum_univ_two, Real.norm_eq_abs]
  have hsym : IsSymmetric T := by
    rw [isSymmetric_iff]
    intro σ v
    rw [hT_apply, hT_apply]
    have h01 : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
    have fin2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases fin2 (σ 0) with h0 | h0 <;> rcases fin2 (σ 1) with h1 | h1
    · exact False.elim (h01 (h1.trans h0.symm))
    · simp only [Function.comp_apply, h0, h1]
    · simp only [Function.comp_apply, h0, h1]; ring
    · exact False.elim (h01 (h1.trans h0.symm))
  let e₀ : E₁ := WithLp.toLp 1 ![1, 0]
  let e₁ : E₁ := WithLp.toLp 1 ![0, 1]
  have he₀_norm : ‖e₀‖ = 1 := by simp [hnorm_E₁, e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [hnorm_E₁, e₁]
  have hT_norm : ‖T‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine T.opNorm_le_bound zero_le_one fun v ↦ ?_
      rw [hT_apply, Real.norm_eq_abs, one_mul, Fin.prod_univ_two, hnorm_E₁ (v 0), hnorm_E₁ (v 1)]
      have htri : |v 0 0 * v 1 1 + v 1 0 * v 0 1| ≤ |v 0 0| * |v 1 1| + |v 1 0| * |v 0 1| := by
        simpa only [abs_mul] using abs_add_le (v 0 0 * v 1 1) (v 1 0 * v 0 1)
      nlinarith [abs_nonneg (v 0 0), abs_nonneg (v 0 1), abs_nonneg (v 1 0), abs_nonneg (v 1 1)]
    · have h1 := T.le_opNorm ![e₀, e₁]
      simpa [hT_apply, Fin.prod_univ_two, he₀_norm, he₁_norm, e₀, e₁] using h1
  have hsSup : sSup { |T (fun _ ↦ u)| | (u : E₁) (_ : ‖u‖ ≤ 1) } = 1 / 2 := by
    set S : Set ℝ := { |T (fun _ ↦ u)| | (u : E₁) (_ : ‖u‖ ≤ 1) }
    let u₀ : E₁ := WithLp.toLp 1 ![1 / 2, 1 / 2]
    have hu₀_norm : ‖u₀‖ ≤ 1 := by rw [hnorm_E₁]; norm_num [u₀]
    have hu₀_val : |T (fun _ ↦ u₀)| = 1 / 2 := by rw [hT_apply]; norm_num [u₀]
    have hu₀_mem : (1 / 2 : ℝ) ∈ S := ⟨u₀, hu₀_norm, hu₀_val⟩
    have h_ub : ∀ r ∈ S, r ≤ 1 / 2 := by
      rintro _ ⟨u, hu, rfl⟩
      rw [hnorm_E₁] at hu
      have hdiag : |T (fun _ ↦ u)| = 2 * (|u 0| * |u 1|) := by
        rw [hT_apply, ← two_mul, abs_mul, abs_mul]; norm_num
      rw [hdiag]
      nlinarith [sq_nonneg (|u 0| - |u 1|), abs_nonneg (u 0), abs_nonneg (u 1)]
    exact le_antisymm (csSup_le ⟨_, hu₀_mem⟩ h_ub) (le_csSup ⟨1 / 2, h_ub⟩ hu₀_mem)
  exact ⟨T, hT_apply, hsym, hT_norm, hsSup⟩

end ContinuousMultilinearMap

end PaperLib

end
