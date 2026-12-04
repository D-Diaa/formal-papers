module

public import PaperLib.Geometry.PlanarCurve.NConvexTiling
public import PaperLib.Geometry.Sphere.LambertProjection.CapLength

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Piecewise `7`-Convex Covers of Lambert Spherical Cap Boundary Preimages

This module proves that for every unit normal `w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` and
height `t ∈ Ioo (-1 : ℝ) 1`, the Lambert preimage
`lambertSquare ∩ lambertMap ⁻¹' sphericalCapBoundary w t` is covered—up to at most one isolated
meridian-tangency point `F`—by at most `3` pairwise interior-disjoint `7`-convex curves whose
images under any invertible `2 × 2` linear transformation `Matrix.toEuclideanLin Q⁻¹` have total
curve length at most the `1`-dimensional Hausdorff measure of the transformed preimage.

## Main declarations

- `Geometry.Sphere.sum_curveLength_linearEquiv_le_hausdorffMeasure`: curve-length sum over
  open-interior-disjoint curves is bounded above by the `1`-dimensional Hausdorff measure under any
  linear equivalence of `EuclideanSpace ℝ (Fin 2)`.
- `Geometry.Sphere.exists_isNConvexCurve_cover_preimage_sphericalCapBoundary`: existence of at most
  `3` pairwise interior-disjoint `7`-convex curves covering
  `lambertSquare ∩ lambertMap ⁻¹' sphericalCapBoundary w t` up to a finite set `F` with
  `F.ncard ≤ 1`, preserving the sharp `Q⁻¹`-transformed length bound.
- `Geometry.Sphere.lambertNorthPole_zero_convexCover_witness`,
  `Geometry.Sphere.east_zero_convexCover_witness`: concrete `7`-convex cover witnesses.
-/

@[expose] public section

noncomputable section

open MeasureTheory Measure Metric Set Real
open scoped ENNReal RealInnerProductSpace

namespace Geometry.Sphere

/-! ### 1. Linear Equivalence Length Sum and Curve Helpers -/

private noncomputable def linearEquivOfDetNeZero {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q.det ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { Matrix.toEuclideanLin Q⁻¹ with
    invFun := Matrix.toEuclideanLin Q
    left_inv := fun x ↦ PiLp.ext fun i ↦ by
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q (Ne.isUnit hQ)]
    right_inv := fun x ↦ PiLp.ext fun i ↦ by
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q (Ne.isUnit hQ)] }

private lemma ext_fin2 {p q : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = q 0) (h1 : p 1 = q 1) :
    p = q :=
  PiLp.ext fun i ↦ by fin_cases i; exacts [h0, h1]

private lemma forall_fin1 {P : Fin 1 → Prop} (h0 : P 0) : ∀ j, P j :=
  fun j ↦ by fin_cases j; exact h0

private lemma forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ j, P j :=
  fun j ↦ by fin_cases j; exacts [h0, h1]

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ j, P j :=
  fun j ↦ by fin_cases j; exacts [h0, h1, h2]

private lemma measurableSet_image_Ioo_of_continuousOn {a b : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContinuousOn γ (Icc a b)) :
    MeasurableSet (γ '' Ioo a b) := by
  rcases lt_or_ge a b with hab | hba
  · let δ : ℕ → ℝ := fun n ↦ (b - a) / (2 * ((n : ℝ) + 2))
    have hδ : ∀ n, 0 < δ n := fun n ↦ div_pos (sub_pos.mpr hab) (by positivity)
    have hIoo : Ioo a b = ⋃ n : ℕ, Icc (a + δ n) (b - δ n) := by
      ext x; simp only [mem_Ioo, mem_iUnion, mem_Icc]
      refine ⟨fun ⟨hax, hxb⟩ ↦ ?_, fun ⟨n, h1, h2⟩ ↦ ⟨by linarith [hδ n], by linarith [hδ n]⟩⟩
      have hm : 0 < min (x - a) (b - x) := lt_min (sub_pos.mpr hax) (sub_pos.mpr hxb)
      obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / (2 * min (x - a) (b - x)))
      have hstep : δ n < min (x - a) (b - x) := by
        rw [div_lt_iff₀ (by positivity : 0 < 2 * ((n : ℝ) + 2))]
        nlinarith [(div_lt_iff₀ (by positivity : 0 < 2 * min (x - a) (b - x))).mp hn, hm]
      exact ⟨n, by linarith [hstep.trans_le (min_le_left _ _)],
        by linarith [hstep.trans_le (min_le_right _ _)]⟩
    rw [hIoo, Set.image_iUnion]
    exact MeasurableSet.iUnion fun n ↦ (isCompact_Icc.image_of_continuousOn
      (hγ.mono (Icc_subset_Icc (by linarith [hδ n]) (by linarith [hδ n])))).measurableSet
  · rw [Ioo_eq_empty (not_lt.mpr hba), Set.image_empty]; exact MeasurableSet.empty

/-- Total curve length of finitely many continuous curves that are injective on their open
intervals, map those open intervals disjointly into `S`, and are postcomposed with any linear
equivalence `e`, is at most the `1`-dimensional Hausdorff measure of `e '' S`. -/
theorem sum_curveLength_linearEquiv_le_hausdorffMeasure {k : ℕ}
    {a b : Fin k → ℝ} {β : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hcont : ∀ j : Fin k, ContinuousOn (β j) (Icc (a j) (b j)))
    (hinj : ∀ j : Fin k, InjOn (β j) (Ioo (a j) (b j)))
    (hsub : ∀ j : Fin k, β j '' Ioo (a j) (b j) ⊆ S)
    (hdisj : Pairwise fun i j ↦ Disjoint (β i '' Ioo (a i) (b i)) (β j '' Ioo (a j) (b j)))
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ∑ j : Fin k, curveLength ((Icc (a j) (b j)).domRestrict (fun s ↦ e (β j s))) ≤
      (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) (e '' S) := by
  let γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 2) := fun j s ↦ e (β j s)
  have hγ_cont : ∀ j : Fin k, ContinuousOn (γ j) (Icc (a j) (b j)) := fun j ↦
    e.toContinuousLinearEquiv.continuous.comp_continuousOn (hcont j)
  have hγ_inj : ∀ j : Fin k, InjOn (γ j) (Ioo (a j) (b j)) := fun j _ hx _ hy hxy ↦
    hinj j hx hy (e.injective hxy)
  have hsing : ∀ x : EuclideanSpace ℝ (Fin 2), μH[1] ({x} : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
    (Measure.nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin 2)) zero_lt_one).measure_singleton
  have hterm : ∀ j : Fin k,
      curveLength ((Icc (a j) (b j)).domRestrict (γ j)) ≤ μH[1] (γ j '' Ioo (a j) (b j)) := by
    intro j
    rw [curveLength_restrict_Icc_eq_hausdorffMeasure (hγ_cont j) (hγ_inj j)]
    rcases lt_trichotomy (a j) (b j) with hab | heq | hba
    · have hcov : γ j '' Icc (a j) (b j) ⊆ γ j '' Ioo (a j) (b j) ∪ {γ j (a j), γ j (b j)} := by
        rintro _ ⟨s, hs, rfl⟩
        rcases eq_or_lt_of_le hs.1 with rfl | has
        · exact Or.inr (mem_insert _ _)
        · rcases eq_or_lt_of_le hs.2 with rfl | hsb
          · exact Or.inr (mem_insert_of_mem _ (mem_singleton _))
          · exact Or.inl ⟨s, ⟨has, hsb⟩, rfl⟩
      have hnull : μH[1] ({γ j (a j), γ j (b j)} : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
        rw [← Set.singleton_union]
        exact le_zero_iff.mp ((measure_union_le _ _).trans (by rw [hsing, hsing, add_zero]))
      exact (measure_mono hcov).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
    · rw [heq, Icc_self, Ioo_eq_empty (lt_irrefl _), Set.image_singleton, Set.image_empty, hsing]
      simp
    · rw [Icc_eq_empty (not_le.mpr hba), Set.image_empty, measure_empty]; exact zero_le
  have hdisj_γ : Pairwise fun i j ↦
      Disjoint (γ i '' Ioo (a i) (b i)) (γ j '' Ioo (a j) (b j)) := fun i j hij ↦ by
    dsimp only
    rw [show γ i '' Ioo (a i) (b i) = e '' (β i '' Ioo (a i) (b i)) from
        (Set.image_image _ _ _).symm,
      show γ j '' Ioo (a j) (b j) = e '' (β j '' Ioo (a j) (b j)) from
        (Set.image_image _ _ _).symm]
    exact Set.disjoint_image_of_injective e.injective (hdisj hij)
  have hsub_γ : (⋃ j : Fin k, γ j '' Ioo (a j) (b j)) ⊆ e '' S := iUnion_subset fun j ↦ by
    rw [show γ j '' Ioo (a j) (b j) = e '' (β j '' Ioo (a j) (b j)) from
      (Set.image_image _ _ _).symm]
    exact Set.image_mono (hsub j)
  calc ∑ j : Fin k, curveLength ((Icc (a j) (b j)).domRestrict (γ j))
      ≤ ∑ j : Fin k, μH[1] (γ j '' Ioo (a j) (b j)) := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = ∑' j : Fin k, μH[1] (γ j '' Ioo (a j) (b j)) := (tsum_fintype _).symm
    _ = μH[1] (⋃ j : Fin k, γ j '' Ioo (a j) (b j)) :=
        (measure_iUnion hdisj_γ fun j ↦ measurableSet_image_Ioo_of_continuousOn (hγ_cont j)).symm
    _ ≤ μH[1] (e '' S) := measure_mono hsub_γ
    _ = (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) (e '' S) := by
        rw [Measure.euclideanHausdorffMeasure_one]

private abbrev CapCoverProp (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ) : Prop :=
  ∃ (k : ℕ), k ≤ 3 ∧ ∃ (a b : Fin k → ℝ)
    (β : Fin k → ℝ → EuclideanSpace ℝ (Fin 2))
    (F : Set (EuclideanSpace ℝ (Fin 2))),
    F.Finite ∧ F.ncard ≤ 1 ∧
    (∀ j : Fin k, Geometry.IsNConvexCurve 7 (a j) (b j) (β j)) ∧
    (∀ j : Fin k, InjOn (β j) (Ioo (a j) (b j))) ∧
    (∀ j : Fin k, β j '' Ioo (a j) (b j) ⊆
      lambertSquare ∩ lambertMap ⁻¹' sphericalCapBoundary w t) ∧
    (Pairwise fun i j ↦ Disjoint (β i '' Ioo (a i) (b i)) (β j '' Ioo (a j) (b j))) ∧
    lambertSquare ∩ lambertMap ⁻¹' sphericalCapBoundary w t ⊆
      (⋃ j : Fin k, β j '' Icc (a j) (b j)) ∪ F ∧
    (∀ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.det ≠ 0 →
      ∑ j : Fin k, curveLength ((Icc (a j) (b j)).domRestrict
        (fun s ↦ Matrix.toEuclideanLin Q⁻¹ (β j s))) ≤
        (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2)))
          (Matrix.toEuclideanLin Q⁻¹ ''
            (lambertSquare ∩ lambertMap ⁻¹' sphericalCapBoundary w t)))

private lemma exists_cover_finish {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {t : ℝ}
    (k : ℕ) (hk : k ≤ 3) (a b : Fin k → ℝ) (β : Fin k → ℝ → EuclideanSpace ℝ (Fin 2))
    (F : Set (EuclideanSpace ℝ (Fin 2))) (hF_fin : F.Finite) (hF_card : F.ncard ≤ 1)
    (hconv : ∀ j : Fin k, Geometry.IsNConvexCurve 7 (a j) (b j) (β j))
    (hinj : ∀ j : Fin k, InjOn (β j) (Ioo (a j) (b j)))
    (hsub : ∀ j : Fin k, β j '' Ioo (a j) (b j) ⊆
      lambertSquare ∩ lambertMap ⁻¹' sphericalCapBoundary w t)
    (hdisj : Pairwise fun i j ↦ Disjoint (β i '' Ioo (a i) (b i)) (β j '' Ioo (a j) (b j)))
    (hcov : lambertSquare ∩ lambertMap ⁻¹' sphericalCapBoundary w t ⊆
      (⋃ j : Fin k, β j '' Icc (a j) (b j)) ∪ F) : CapCoverProp w t :=
  ⟨k, hk, a, b, β, F, hF_fin, hF_card, hconv, hinj, hsub, hdisj, hcov, fun _ hQ ↦
    sum_curveLength_linearEquiv_le_hausdorffMeasure (fun j ↦ (hconv j).continuousOn)
      hinj hsub hdisj (linearEquivOfDetNeZero hQ)⟩

private lemma isNConvexCurve_congr {n : ℕ} {a b : ℝ} {β₁ β₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : Geometry.IsNConvexCurve n a b β₁) (heq : Set.EqOn β₁ β₂ (Icc a b)) :
    Geometry.IsNConvexCurve n a b β₂ := by
  rcases h with ⟨hab, hcont, t, ht_mono, ht0, htn, harc⟩
  refine ⟨hab, hcont.congr fun x hx ↦ (heq hx).symm, t, ht_mono, ht0, htn, fun j ↦ ?_⟩
  rw [← (heq.mono (Icc_subset_Icc (ht0 ▸ ht_mono.monotone (Fin.zero_le _))
    (htn ▸ ht_mono.monotone (Fin.le_last _)))).image_eq]
  exact harc j

private lemma isNConvexCurve_const_sub {n : ℕ} {a b : ℝ} (c : ℝ)
    {β : ℝ → EuclideanSpace ℝ (Fin 2)} (h : Geometry.IsNConvexCurve n a b β) :
    Geometry.IsNConvexCurve n (c - b) (c - a) (fun s ↦ β (c - s)) := by
  rcases h with ⟨hab, hcont, t, ht_mono, ht0, htn, harc⟩
  let t' : Fin (n + 1) → ℝ := fun i ↦ c - t ⟨n - i.1, by omega⟩
  have ht'_mono : StrictMono t' := fun i j hij ↦ by
    have hiL := i.isLt; have hjL := j.isLt
    have hlt : t ⟨n - j.1, by omega⟩ < t ⟨n - i.1, by omega⟩ :=
      ht_mono (Fin.mk_lt_mk.mpr (by omega))
    dsimp only [t']; linarith
  refine ⟨by linarith, hcont.comp (continuous_const.sub continuous_id).continuousOn
      (fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩), t', ht'_mono,
    by dsimp only [t']; simp only [Fin.val_zero, tsub_zero]; exact congrArg (c - ·) htn,
    by dsimp only [t']; simp only [Fin.val_last, tsub_self]; exact congrArg (c - ·) ht0,
    fun j ↦ ?_⟩
  have hjL := j.isLt
  let j' : Fin n := ⟨n - 1 - j.1, by omega⟩
  have hc : t' j.castSucc = c - t j'.succ := by
    dsimp only [t']; congr 2; exact Fin.ext (by simp [j']; omega)
  have hs : t' j.succ = c - t j'.castSucc := by
    dsimp only [t']; congr 2; exact Fin.ext (by simp [j']; omega)
  have himg : (fun s ↦ β (c - s)) '' Icc (t' j.castSucc) (t' j.succ) =
      β '' Icc (t j'.castSucc) (t j'.succ) := by
    rw [hc, hs]; ext y
    exact ⟨fun ⟨s, hs1, h⟩ ↦ ⟨c - s, ⟨by linarith [hs1.2], by linarith [hs1.1]⟩, h⟩,
      fun ⟨z, hz, h⟩ ↦ ⟨c - z, ⟨by linarith [hz.2], by linarith [hz.1]⟩,
        by dsimp only; rw [show c - (c - z) = z by ring, h]⟩⟩
  rw [himg]; exact harc j'

private lemma isNConvexCurve_one_horizontal (a b y₀ : ℝ) (hab : a < b) :
    Geometry.IsNConvexCurve 1 a b (fun s ↦ WithLp.toLp 2 ![s, y₀]) :=
  Geometry.isNConvexCurve_one_of_convexOn hab continuousOn_const
    (convexOn_const y₀ (convex_Icc a b))

private noncomputable def affineScale2 (c₀ c₁ σ τ : ℝ) (hσ : σ ≠ 0) (hτ : τ ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toFun := fun p ↦ WithLp.toLp 2 ![c₀ + σ * p 0, c₁ + τ * p 1]
    invFun := fun p ↦ WithLp.toLp 2 ![(p 0 - c₀) / σ, (p 1 - c₁) / τ]
    left_inv := fun p ↦ PiLp.ext fun i ↦ by fin_cases i <;> dsimp <;> field_simp [hσ, hτ] <;> ring
    right_inv := fun p ↦ PiLp.ext fun i ↦ by fin_cases i <;> dsimp <;> field_simp [hσ, hτ] <;> ring
    linear :=
      { toFun := fun p ↦ WithLp.toLp 2 ![σ * p 0, τ * p 1]
        map_add' := fun p q ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp [mul_add]
        map_smul' := fun r p ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp [mul_left_comm]
        invFun := fun p ↦ WithLp.toLp 2 ![p 0 / σ, p 1 / τ]
        left_inv := fun p ↦ PiLp.ext fun i ↦ by fin_cases i <;> dsimp <;> field_simp [hσ, hτ]
        right_inv := fun p ↦ PiLp.ext fun i ↦ by fin_cases i <;> dsimp <;> field_simp [hσ, hτ] }
    map_vadd' := fun p v ↦ PiLp.ext fun i ↦ by
      fin_cases i <;> simp [vadd_eq_add, mul_add] <;> ring }

private lemma isNConvexCurve_one_vertical (a b x₀ c τ : ℝ) (hab : a < b) (hτ : τ ≠ 0) :
    Geometry.IsNConvexCurve 1 a b (fun s ↦ WithLp.toLp 2 ![x₀, c + τ * s]) := by
  let E := affineScale2 0 c 1 τ one_ne_zero hτ
  have h1 := Geometry.isNConvexCurve_one_swap_of_convexOn hab (f := fun _ ↦ x₀)
    continuousOn_const (convexOn_const x₀ (convex_Icc a b))
  rw [Geometry.isNConvexCurve_one_iff] at h1 ⊢
  refine ⟨hab, (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp_continuousOn
    (continuousOn_pi.mpr fun i ↦ by
      fin_cases i
      · exact continuousOn_const
      · exact continuousOn_const.add (continuousOn_const.mul continuousOn_id)), ?_⟩
  have himg : (fun s ↦ WithLp.toLp 2 ![x₀, c + τ * s]) '' Icc a b =
      E '' ((fun s ↦ !₂[x₀, s]) '' Icc a b) := by
    rw [Set.image_image]
    exact Set.image_congr fun s _ ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp [E, affineScale2]
  rw [himg]; exact h1.2.2.comp_affineEquiv E

/-! ### 2. Second-Derivative Convexity Engine on Subintervals -/

private lemma lambertCapSecondDerivPoly_ne_zero {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {t : ℝ} (hnt : t ≠ 0 ∨ w.1 2 ≠ 0) :
    lambertCapSecondDerivPoly w.1 t ≠ 0 := by
  by_cases ht0 : t = 0
  · have hw2 : w.1 2 ≠ 0 := hnt.resolve_left (not_not.mpr ht0)
    intro h0
    have hev := congrArg (Polynomial.eval (1 : ℝ)) h0
    rw [Polynomial.eval_zero, lambertCapSecondDerivPoly_eval, ht0] at hev
    exact hw2 (eq_zero_of_pow_eq_zero (by linarith : w.1 2 ^ 3 = 0))
  · intro h0
    have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff 4) h0
    rw [lambertCapSecondDerivPoly_coeff_four, Polynomial.coeff_zero] at hc
    exact ht0 (by linarith)

private lemma poly_eval_const_sign_of_no_roots {p : Polynomial ℝ} {a b : ℝ} (hab : a < b)
    (hno : ∀ z ∈ Ioo a b, ¬ p.IsRoot z) :
    (∀ z ∈ Ioo a b, 0 ≤ p.eval z) ∨ (∀ z ∈ Ioo a b, p.eval z ≤ 0) := by
  have hno_opp : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, p.eval x < 0 → 0 < p.eval y → False := by
    intro x hx y hy hxn hyp
    rcases lt_or_gt_of_ne (show x ≠ y from fun h ↦ by linarith [h ▸ hyp]) with hxy | hyx
    · obtain ⟨r, hr, hrt⟩ := intermediate_value_Icc hxy.le p.continuous.continuousOn
        ⟨hxn.le, hyp.le⟩
      exact hno r ⟨hx.1.trans_le hr.1, hr.2.trans_lt hy.2⟩ hrt
    · obtain ⟨r, hr, hrt⟩ := intermediate_value_Icc' hyx.le p.continuous.continuousOn
        ⟨hxn.le, hyp.le⟩
      exact hno r ⟨hy.1.trans_le hr.1, hr.2.trans_lt hx.2⟩ hrt
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  rcases lt_or_gt_of_ne (hno _ hm) with hneg | hpos
  · exact Or.inr fun z hz ↦ le_of_not_gt fun hgt ↦ hno_opp _ hm z hz hneg hgt
  · exact Or.inl fun z hz ↦ le_of_not_gt fun hlt ↦ hno_opp z hz _ hm hlt hpos

private lemma capAngle_denom_factors_pos {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {t u v z : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (hu : lambertZMin w.1 t ≤ u) (hv : v ≤ lambertZMax w.1 t) (hz : z ∈ Ioo u v) :
    0 < 1 - z ^ 2 ∧ 0 < lambertCapQuad w.1 t z := by
  have hz_in : z ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t) :=
    ⟨hu.trans_lt hz.1, hz.2.trans_le hv⟩
  have hz1 : z ∈ Ioo (-1 : ℝ) 1 :=
    ⟨(neg_one_le_lambertZMin w ht).trans_lt hz_in.1,
      hz_in.2.trans_le (lambertZMax_le_one w ht)⟩
  exact ⟨by nlinarith [hz1.1, hz1.2], lambertCapQuad_pos_of_mem_Ioo ht hz_in⟩

private lemma isConvexCurveArc_capAffineBranch_no_roots
    {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hr : 0 < lambertCapRadius w.1)
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) {u v : ℝ} (huv : u < v)
    (hu : lambertZMin w.1 t ≤ u) (hv : v ≤ lambertZMax w.1 t)
    (hno : ∀ z ∈ Ioo u v, ¬ (lambertCapSecondDerivPoly w.1 t).IsRoot z)
    (c₀ c₁ σ τ : ℝ) (hσ : σ ≠ 0) (hτ : τ ≠ 0) :
    Geometry.IsConvexCurveArc
      ((fun z ↦ WithLp.toLp 2 ![c₀ + σ * lambertCapAngle w.1 t z, c₁ + τ * z]) '' Icc u v) := by
  have hcont : ContinuousOn (lambertCapAngle w.1 t) (Icc u v) :=
    (continuousOn_lambertCapAngle hr ht).mono (Icc_subset_Icc hu hv)
  have ht' : t ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self ht
  have hderiv1 : ∀ z ∈ interior (Icc u v), HasDerivWithinAt (lambertCapAngle w.1 t)
      (lambertCapAngleDeriv w.1 t z) (interior (Icc u v)) z := fun z hz ↦ by
    rw [interior_Icc] at hz
    exact (hasDerivAt_lambertCapAngle hr ht' ⟨hu.trans_lt hz.1, hz.2.trans_le hv⟩).hasDerivWithinAt
  let f2 : ℝ → ℝ := fun z ↦ (lambertCapSecondDerivPoly w.1 t).eval z /
    (2 * Real.pi * (1 - z ^ 2) ^ 2 * lambertCapQuad w.1 t z * Real.sqrt (lambertCapQuad w.1 t z))
  have hderiv2 : ∀ z ∈ interior (Icc u v), HasDerivWithinAt (lambertCapAngleDeriv w.1 t)
      (f2 z) (interior (Icc u v)) z := fun z hz ↦ by
    rw [interior_Icc] at hz
    exact (hasDerivAt_lambertCapAngleDeriv ht'
      ⟨hu.trans_lt hz.1, hz.2.trans_le hv⟩).hasDerivWithinAt
  have hden_pos : ∀ z ∈ Ioo u v, 0 < 2 * Real.pi * (1 - z ^ 2) ^ 2 * lambertCapQuad w.1 t z *
      Real.sqrt (lambertCapQuad w.1 t z) := fun z hz ↦ by
    obtain ⟨h1z, hQ⟩ := capAngle_denom_factors_pos ht' hu hv hz
    positivity
  have harc : Geometry.IsConvexCurveArc
      ((fun z ↦ !₂[lambertCapAngle w.1 t z, z]) '' Icc u v) := by
    rcases poly_eval_const_sign_of_no_roots huv hno with hpos | hneg
    · exact Geometry.isConvexCurveArc_swapGraph_of_convexOn <|
        convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc u v) hcont hderiv1 hderiv2 fun z hz ↦ by
          rw [interior_Icc] at hz; exact div_nonneg (hpos z hz) (hden_pos z hz).le
    · exact Geometry.isConvexCurveArc_swapGraph_of_concaveOn <|
        concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc u v) hcont hderiv1 hderiv2 fun z hz ↦ by
          rw [interior_Icc] at hz
          exact div_nonpos_of_nonpos_of_nonneg (hneg z hz) (hden_pos z hz).le
  let E := affineScale2 c₀ c₁ σ τ hσ hτ
  have himg : (fun z ↦ WithLp.toLp 2 ![c₀ + σ * lambertCapAngle w.1 t z, c₁ + τ * z]) '' Icc u v =
      E '' ((fun z ↦ !₂[lambertCapAngle w.1 t z, z]) '' Icc u v) := by
    rw [Set.image_image]
    exact Set.image_congr fun z _ ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp [E, affineScale2]
  rw [himg]
  exact harc.comp_affineEquiv E

private lemma isNConvexCurve_capAffineBranch
    {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hr : 0 < lambertCapRadius w.1)
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (hnt : t ≠ 0 ∨ w.1 2 ≠ 0)
    {u v : ℝ} (huv : u < v) (hu : lambertZMin w.1 t ≤ u) (hv : v ≤ lambertZMax w.1 t)
    {m : ℕ} (hroots : {z ∈ Ioo u v | (lambertCapSecondDerivPoly w.1 t).IsRoot z}.ncard ≤ m)
    (c₀ c₁ σ τ : ℝ) (hσ : σ ≠ 0) (hτ : τ ≠ 0) :
    Geometry.IsNConvexCurve (m + 1) u v
      (fun z ↦ WithLp.toLp 2 ![c₀ + σ * lambertCapAngle w.1 t z, c₁ + τ * z]) := by
  classical
  have hp_ne := lambertCapSecondDerivPoly_ne_zero hnt
  let R : Finset ℝ := (lambertCapSecondDerivPoly w.1 t).roots.toFinset.filter (· ∈ Ioo u v)
  have hR_set : (R : Set ℝ) = {z ∈ Ioo u v | (lambertCapSecondDerivPoly w.1 t).IsRoot z} := by
    ext z; simp only [R, Finset.mem_coe, Finset.mem_filter, Multiset.mem_toFinset,
      Polynomial.mem_roots hp_ne, mem_ofPred_eq, and_comm]
  have hR_card : R.card ≤ m := by
    rwa [← Set.ncard_coe_finset, hR_set]
  let S : Finset ℝ := insert u (insert v R)
  have huR : u ∉ R := fun h ↦ by
    have h' := (Finset.mem_filter.mp h).2; exact h'.1.ne rfl
  have hvR : v ∉ R := fun h ↦ by
    have h' := (Finset.mem_filter.mp h).2; exact h'.2.ne rfl
  have hS_card : S.card = R.card + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [huv.ne, huR]), Finset.card_insert_of_notMem hvR]
  let n : ℕ := R.card + 1
  have hn_eq : S.card = n + 1 := by omega
  let p : Fin (n + 1) → ℝ := fun k ↦ S.orderEmbOfFin hn_eq k
  have hp_mono : StrictMono p := (S.orderEmbOfFin hn_eq).strictMono
  have hp_mem : ∀ k, p k ∈ S := fun k ↦ S.orderEmbOfFin_mem hn_eq k
  have hp_range : Set.range p = (S : Set ℝ) := S.range_orderEmbOfFin hn_eq
  have hS_sub : ∀ x ∈ S, x ∈ Icc u v := fun x hx ↦ by
    simp only [S, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hxR
    · exact left_mem_Icc.mpr huv.le
    · exact right_mem_Icc.mpr huv.le
    · exact Ioo_subset_Icc_self (Finset.mem_filter.mp hxR).2
  have hp0 : p 0 = u := by
    obtain ⟨k, hk⟩ : u ∈ Set.range p := hp_range.symm ▸ Finset.mem_coe.mpr (by simp [S])
    exact le_antisymm (hk ▸ hp_mono.monotone (Fin.zero_le k)) (hS_sub _ (hp_mem 0)).1
  have hpn : p (Fin.last n) = v := by
    obtain ⟨k, hk⟩ : v ∈ Set.range p := hp_range.symm ▸ Finset.mem_coe.mpr (by simp [S])
    exact le_antisymm (hS_sub _ (hp_mem (Fin.last n))).2 (hk ▸ hp_mono.monotone (Fin.le_last k))
  let β : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ WithLp.toLp 2 ![c₀ + σ * lambertCapAngle w.1 t z, c₁ + τ * z]
  have hcont : ContinuousOn β (Icc u v) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp_continuousOn ?_
    rw [continuousOn_pi]; intro i; fin_cases i
    · exact continuousOn_const.add
        (continuousOn_const.mul ((continuousOn_lambertCapAngle hr ht).mono (Icc_subset_Icc hu hv)))
    · exact continuousOn_const.add (continuousOn_const.mul continuousOn_id)
  have hconv_n : Geometry.IsNConvexCurve n u v β := by
    refine ⟨huv, hcont, p, hp_mono, hp0, hpn, fun j ↦ ?_⟩
    have hj_lt : p j.castSucc < p j.succ := hp_mono j.castSucc_lt_succ
    have hju : u ≤ p j.castSucc := (hS_sub _ (hp_mem j.castSucc)).1
    have hjv : p j.succ ≤ v := (hS_sub _ (hp_mem j.succ)).2
    have hno : ∀ z ∈ Ioo (p j.castSucc) (p j.succ), ¬ (lambertCapSecondDerivPoly w.1 t).IsRoot z :=
      fun z hz hrt ↦ by
        have hzR : z ∈ R := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots hp_ne).mpr hrt), ⟨hju.trans_lt hz.1, hz.2.trans_le hjv⟩⟩
        obtain ⟨k, rfl⟩ : z ∈ Set.range p := hp_range.symm ▸ Finset.mem_coe.mpr (by simp [S, hzR])
        have hk1 : j.1 < k.1 := hp_mono.lt_iff_lt.mp hz.1
        have hk2 : k.1 < j.1 + 1 := hp_mono.lt_iff_lt.mp hz.2
        omega
    exact isConvexCurveArc_capAffineBranch_no_roots hr ht hj_lt (hu.trans hju) (hjv.trans hv)
      hno c₀ c₁ σ τ hσ hτ
  exact hconv_n.mono_nat (by omega)

private lemma isNConvexCurve_capAffineBranch_reflect
    {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hr : 0 < lambertCapRadius w.1)
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (hnt : t ≠ 0 ∨ w.1 2 ≠ 0)
    {u' v' z₀ : ℝ} (huv' : u' < v')
    (hu : lambertZMin w.1 t ≤ 2 * z₀ - v') (hv : 2 * z₀ - u' ≤ lambertZMax w.1 t)
    {m : ℕ} (hroots : {z ∈ Ioo (2 * z₀ - v') (2 * z₀ - u') |
      (lambertCapSecondDerivPoly w.1 t).IsRoot z}.ncard ≤ m)
    (c₀ σ : ℝ) (hσ : σ ≠ 0) :
    Geometry.IsNConvexCurve (m + 1) u' v'
      (fun s ↦ WithLp.toLp 2 ![c₀ + σ * lambertCapAngle w.1 t (2 * z₀ - s),
        (1 - (2 * z₀ - s)) / 2]) := by
  have h1 := isNConvexCurve_capAffineBranch hr ht hnt (show 2 * z₀ - v' < 2 * z₀ - u' by linarith)
    hu hv hroots c₀ (1 / 2) σ (-1 / 2) hσ (by norm_num)
  have h2 := isNConvexCurve_const_sub (2 * z₀) h1
  rw [show 2 * z₀ - (2 * z₀ - u') = u' by ring, show 2 * z₀ - (2 * z₀ - v') = v' by ring] at h2
  refine isNConvexCurve_congr h2 fun s _ ↦ PiLp.ext fun i ↦ ?_
  fin_cases i
  · rfl
  · simp; ring

/-! ### 3. Endpoint, Monotonicity, and Subcase Covers (`Cases 1–3`) -/

private noncomputable def capBranchFn (c σ : ℝ) (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (t z : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![c + σ * lambertCapAngle w.1 t z, (1 - z) / 2]

private lemma capBranchFn_apply_zero (c σ : ℝ) (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (t z : ℝ) :
    capBranchFn c σ w t z 0 = c + σ * lambertCapAngle w.1 t z := rfl

private lemma capBranchFn_apply_one (c σ : ℝ) (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (t z : ℝ) :
    capBranchFn c σ w t z 1 = (1 - z) / 2 := rfl

private lemma capBranchFn_injOn (c σ : ℝ) (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (t : ℝ) (s : Set ℝ) :
    InjOn (capBranchFn c σ w t) s := fun z₁ _ z₂ _ h ↦ by
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
  simp only [capBranchFn_apply_one] at h1
  linarith

private lemma capBranchFn_isNConvex {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : 0 < lambertCapRadius w.1) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hnt : t ≠ 0 ∨ w.1 2 ≠ 0) {u v : ℝ} (huv : u < v)
    (hu : lambertZMin w.1 t ≤ u) (hv : v ≤ lambertZMax w.1 t)
    {m : ℕ} (hroots : {z ∈ Ioo u v | (lambertCapSecondDerivPoly w.1 t).IsRoot z}.ncard ≤ m)
    (c σ : ℝ) (hσ : σ ≠ 0) :
    Geometry.IsNConvexCurve (m + 1) u v (capBranchFn c σ w t) := by
  have h1 := isNConvexCurve_capAffineBranch hr ht hnt huv hu hv hroots c (1 / 2) σ (-1 / 2)
    hσ (by norm_num)
  refine isNConvexCurve_congr h1 fun z _ ↦ PiLp.ext fun i ↦ ?_
  fin_cases i
  · rfl
  · simp [capBranchFn_apply_one]; ring

private lemma capBranchFn_mem_preimage {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : 0 < lambertCapRadius w.1) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    {c σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℤ) (hc : c = lambertAzimuth w + k)
    {z : ℝ} (hz : z ∈ Icc (lambertZMin w.1 t) (lambertZMax w.1 t))
    (hz1 : z ∈ Ioo (-1 : ℝ) 1) (hx : c + σ * lambertCapAngle w.1 t z ∈ Ico (0 : ℝ) 1) :
    capBranchFn c σ w t z ∈ lambertSquare ∩ lambertMap ⁻¹' sphericalCapBoundary w t := by
  rw [mem_preimage_sphericalCapBoundary_iff_of_radius_pos hr ht]
  have hz_eq : 1 - 2 * capBranchFn c σ w t z 1 = z := by simp only [capBranchFn_apply_one]; ring
  refine ⟨hx, ⟨by linarith [hz1.2], by linarith [hz1.1]⟩, by rwa [hz_eq], ?_⟩
  rw [hz_eq]
  rcases hσ with rfl | rfl
  · exact Or.inl (Int.fract_eq_iff.mpr ⟨hx.1, hx.2, -k, by rw [hc]; push_cast; ring⟩).symm
  · exact Or.inr (Int.fract_eq_iff.mpr ⟨hx.1, hx.2, -k, by rw [hc]; push_cast; ring⟩).symm

private lemma capBranchFn_mem_preimage_of_Ioo {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : 0 < lambertCapRadius w.1) {t u v : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hu : lambertZMin w.1 t ≤ u) (hv : v ≤ lambertZMax w.1 t)
    {c σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℤ) (hc : c = lambertAzimuth w + k)
    (hin : ∀ z ∈ Ioo u v, c + σ * lambertCapAngle w.1 t z ∈ Ico (0 : ℝ) 1) :
    capBranchFn c σ w t '' Ioo u v ⊆ lambertSquare ∩ lambertMap ⁻¹' sphericalCapBoundary w t := by
  rintro _ ⟨z, hz, rfl⟩
  have ht' : t ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self ht
  have hz_in : z ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t) :=
    ⟨hu.trans_lt hz.1, hz.2.trans_le hv⟩
  have hz1 : z ∈ Ioo (-1 : ℝ) 1 :=
    ⟨(neg_one_le_lambertZMin w ht').trans_lt hz_in.1, hz_in.2.trans_le (lambertZMax_le_one w ht')⟩
  exact capBranchFn_mem_preimage hr ht hσ k hc (Ioo_subset_Icc_self hz_in) hz1 (hin z hz)

private lemma sphericalCapBoundary_neg_neg (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ) :
    sphericalCapBoundary (-w) (-t) = sphericalCapBoundary w t := by
  ext x; simp only [mem_sphericalCapBoundary_iff]
  change ⟪(x : EuclideanSpace ℝ (Fin 3)), -w.1⟫ = -t ↔ ⟪(x : EuclideanSpace ℝ (Fin 3)), w.1⟫ = t
  rw [inner_neg_right, neg_inj]

private lemma capAngle_endpoint_eq_zero {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : 0 < lambertCapRadius w.1) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) {s : ℝ}
    (hs : s = 1 ∨ s = -1)
    (hpos : 0 < t * lambertCapRadius w.1 - s * w.1 2 * Real.sqrt (1 - t ^ 2)) :
    lambertCapAngle w.1 t (t * w.1 2 + s * lambertCapRadius w.1 * Real.sqrt (1 - t ^ 2)) = 0 := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h1t : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith [ht.1, ht.2])
  have hr2 := lambertCapRadius_sq w
  set z := t * w.1 2 + s * lambertCapRadius w.1 * Real.sqrt (1 - t ^ 2)
  set d := t * lambertCapRadius w.1 - s * w.1 2 * Real.sqrt (1 - t ^ 2)
  have hcirc : z ^ 2 + d ^ 2 = 1 := by
    linear_combination (w.1 2 ^ 2 + lambertCapRadius w.1 ^ 2) * s ^ 2 * h1t +
      (w.1 2 ^ 2 + lambertCapRadius w.1 ^ 2) * (1 - t ^ 2) * hs2 + hr2
  have hsqrt : Real.sqrt (1 - z ^ 2) = d := by
    rw [show 1 - z ^ 2 = d ^ 2 by linarith, Real.sqrt_sq hpos.le]
  have hnum : t - w.1 2 * z = lambertCapRadius w.1 * d := by linear_combination -t * hr2
  rw [lambertCapAngle_def, lambertCapCos_def, hsqrt, hnum, mul_comm (lambertCapRadius w.1),
    div_self (mul_pos hpos hr).ne', Real.arccos_one, mul_zero]

private lemma capAngle_zMin_eq_zero {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : 0 < lambertCapRadius w.1) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hpos : 0 < t * lambertCapRadius w.1 + w.1 2 * Real.sqrt (1 - t ^ 2)) :
    lambertCapAngle w.1 t (lambertZMin w.1 t) = 0 := by
  rw [lambertZMin_def, show t * w.1 2 - lambertCapRadius w.1 * Real.sqrt (1 - t ^ 2) =
    t * w.1 2 + (-1) * lambertCapRadius w.1 * Real.sqrt (1 - t ^ 2) by ring]
  exact capAngle_endpoint_eq_zero hr ht (Or.inr rfl) (by linarith)

private lemma capAngle_zMax_eq_zero {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : 0 < lambertCapRadius w.1) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hpos : 0 < t * lambertCapRadius w.1 - w.1 2 * Real.sqrt (1 - t ^ 2)) :
    lambertCapAngle w.1 t (lambertZMax w.1 t) = 0 := by
  rw [lambertZMax_def, show t * w.1 2 + lambertCapRadius w.1 * Real.sqrt (1 - t ^ 2) =
    t * w.1 2 + 1 * lambertCapRadius w.1 * Real.sqrt (1 - t ^ 2) by ring]
  exact capAngle_endpoint_eq_zero hr ht (Or.inl rfl) (by linarith)

private lemma strictMonoOn_capAngle_of_pos {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : 0 < lambertCapRadius w.1) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    {u v : ℝ} (hu : lambertZMin w.1 t ≤ u) (hv : v ≤ lambertZMax w.1 t)
    (hpos : ∀ z ∈ Ioo u v, 0 < -(t * z - w.1 2)) :
    StrictMonoOn (lambertCapAngle w.1 t) (Icc u v) := by
  have ht' : t ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self ht
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := lambertCapAngleDeriv w.1 t) (convex_Icc u v)
    ((continuousOn_lambertCapAngle hr ht).mono (Icc_subset_Icc hu hv)) (fun z hz ↦ ?_)
    (fun z hz ↦ ?_)
  · rw [interior_Icc] at hz
    exact (hasDerivAt_lambertCapAngle hr ht' ⟨hu.trans_lt hz.1, hz.2.trans_le hv⟩).hasDerivWithinAt
  · rw [interior_Icc] at hz; obtain ⟨h1z, hQ⟩ := capAngle_denom_factors_pos ht' hu hv hz
    rw [lambertCapAngleDeriv_def]; exact div_pos (hpos z hz) (by positivity)

private lemma strictAntiOn_capAngle_of_neg {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : 0 < lambertCapRadius w.1) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    {u v : ℝ} (hu : lambertZMin w.1 t ≤ u) (hv : v ≤ lambertZMax w.1 t)
    (hneg : ∀ z ∈ Ioo u v, -(t * z - w.1 2) < 0) :
    StrictAntiOn (lambertCapAngle w.1 t) (Icc u v) := by
  have ht' : t ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self ht
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := lambertCapAngleDeriv w.1 t) (convex_Icc u v)
    ((continuousOn_lambertCapAngle hr ht).mono (Icc_subset_Icc hu hv)) (fun z hz ↦ ?_)
    (fun z hz ↦ ?_)
  · rw [interior_Icc] at hz
    exact (hasDerivAt_lambertCapAngle hr ht' ⟨hu.trans_lt hz.1, hz.2.trans_le hv⟩).hasDerivWithinAt
  · rw [interior_Icc] at hz; obtain ⟨h1z, hQ⟩ := capAngle_denom_factors_pos ht' hu hv hz
    rw [lambertCapAngleDeriv_def]; exact div_neg_of_neg_of_pos (hneg z hz) (by positivity)

private lemma capBranchFn_eq_of_fract_eq {c σ : ℝ} {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {t : ℝ} {p : EuclideanSpace ℝ (Fin 2)} {x : ℝ}
    (hp : p 0 = Int.fract x) (h0 : 0 ≤ c + σ * lambertCapAngle w.1 t (1 - 2 * p 1))
    (h1 : c + σ * lambertCapAngle w.1 t (1 - 2 * p 1) < 1)
    (k : ℤ) (hk : x - (c + σ * lambertCapAngle w.1 t (1 - 2 * p 1)) = k) :
    capBranchFn c σ w t (1 - 2 * p 1) = p :=
  ext_fin2 (by rw [capBranchFn_apply_zero, hp]; exact (Int.fract_eq_iff.mpr ⟨h0, h1, k, hk⟩).symm)
    (by rw [capBranchFn_apply_one]; ring)

private lemma exists_cover_radius_zero {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : lambertCapRadius w.1 = 0) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : CapCoverProp w t := by
  let γ := lambertHorizontalBranch w.1 t
  refine exists_cover_finish 1 (by norm_num) ![0] ![1] ![γ] ∅ finite_empty (by simp)
    (forall_fin1 ?_) (forall_fin1 ?_) (forall_fin1 ?_)
    (fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd rfl hij) ?_
  · rw [show γ = fun s ↦ WithLp.toLp 2 ![s, (1 - t / w.1 2) / 2] from
      funext (lambertHorizontalBranch_def w.1 t)]
    exact (isNConvexCurve_one_horizontal 0 1 _ (by norm_num)).mono_nat (by norm_num)
  · intro s₁ _ s₂ _ h
    simpa only [Matrix.cons_val_zero, γ, lambertHorizontalBranch_apply_zero] using
      congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
  · simp only [Matrix.cons_val_zero]
    rw [preimage_sphericalCapBoundary_of_radius_zero hr ht]
    exact Set.image_mono Ioo_subset_Ico_self
  · rw [preimage_sphericalCapBoundary_of_radius_zero hr ht, union_empty]
    exact (Set.image_mono Ico_subset_Icc_self).trans (subset_iUnion_of_subset 0 Subset.rfl)

private lemma exists_cover_zero_zero {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : 0 < lambertCapRadius w.1) (hw2 : w.1 2 = 0) : CapCoverProp w 0 := by
  let x₀ : ℝ := Int.fract (lambertAzimuth w + 1 / 4)
  let x₁ : ℝ := Int.fract (lambertAzimuth w - 1 / 4)
  let β (x : ℝ) : ℝ → EuclideanSpace ℝ (Fin 2) := fun z ↦ WithLp.toLp 2 ![x, (1 - z) / 2]
  have hr1 : lambertCapRadius w.1 = 1 := by
    have hsq := lambertCapRadius_sq w; rw [hw2, zero_pow two_ne_zero, sub_zero] at hsq
    nlinarith [hr]
  have hzmin : lambertZMin w.1 0 = -1 := by simp [lambertZMin_def, hr1]
  have hzmax : lambertZMax w.1 0 = 1 := by simp [lambertZMax_def, hr1]
  have hne : x₀ ≠ x₁ := fun heq ↦ by
    obtain ⟨m, hm⟩ := Int.fract_eq_fract.mp heq
    have hm2 : (2 * m : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * m : ℝ) = 1)
    omega
  have hconv (x : ℝ) : Geometry.IsNConvexCurve 7 (-1) 1 (β x) := by
    refine Geometry.IsNConvexCurve.mono_nat (by norm_num)
      (isNConvexCurve_congr (isNConvexCurve_one_vertical (-1) 1 x (1 / 2) (-1 / 2)
        (by norm_num) (by norm_num)) fun z _ ↦ ext_fin2 rfl ?_)
    change 1 / 2 + -1 / 2 * z = (1 - z) / 2; ring
  have hinj (x : ℝ) : InjOn (β x) (Ioo (-1) 1) := fun z₁ _ z₂ _ h ↦ by
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h; dsimp [β] at h1; linarith
  have hψ := (lambertCapAngle_zero_zero hw2).2
  have hsub (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1)
      (hbranch : ∀ z ∈ Ioo (-1 : ℝ) 1, x = Int.fract (lambertAzimuth w + lambertCapAngle w.1 0 z) ∨
        x = Int.fract (lambertAzimuth w - lambertCapAngle w.1 0 z)) :
      β x '' Ioo (-1) 1 ⊆ lambertSquare ∩ lambertMap ⁻¹' sphericalCapBoundary w 0 := by
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_preimage_sphericalCapBoundary_iff_of_radius_pos hr (by norm_num)]
    have hz_eq : 1 - 2 * β x z 1 = z := by dsimp [β]; ring
    exact ⟨hx, ⟨by dsimp [β]; linarith [hz.2], by dsimp [β]; linarith [hz.1]⟩,
      by rw [hz_eq, hzmin, hzmax]; exact Ioo_subset_Icc_self hz, by rw [hz_eq]; exact hbranch z hz⟩
  refine exists_cover_finish 2 (by norm_num) ![(-1), (-1)] ![1, 1] ![β x₀, β x₁] ∅
    finite_empty (by simp) (forall_fin2 (hconv x₀) (hconv x₁)) (forall_fin2 (hinj x₀) (hinj x₁))
    (forall_fin2
      (hsub x₀ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ fun z hz ↦ Or.inl (by rw [hψ z hz]))
      (hsub x₁ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ fun z hz ↦ Or.inr (by rw [hψ z hz])))
    (fun i j hij ↦ ?_) fun p hp ↦ ?_
  · have h01 : Disjoint (β x₀ '' Ioo (-1) 1) (β x₁ '' Ioo (-1) 1) := by
      rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩
      exact hne (congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h).symm
    fin_cases i <;> fin_cases j; exacts [absurd rfl hij, h01, h01.symm, absurd rfl hij]
  · rw [mem_preimage_sphericalCapBoundary_iff_of_radius_pos hr (by norm_num)] at hp
    rcases hp with ⟨_, hp1, _, hp0 | hp0⟩
    · refine Or.inl (mem_iUnion.mpr ⟨0, 1 - 2 * p 1,
        ⟨by simp; linarith [hp1.2], by simp; linarith [hp1.1]⟩,
        ext_fin2 ?_ (by change (1 - (1 - 2 * p 1)) / 2 = p 1; ring)⟩)
      change x₀ = p 0; rw [hp0, hψ _ ⟨by linarith [hp1.2], by linarith [hp1.1]⟩]
    · refine Or.inl (mem_iUnion.mpr ⟨1, 1 - 2 * p 1,
        ⟨by simp; linarith [hp1.2], by simp; linarith [hp1.1]⟩,
        ext_fin2 ?_ (by change (1 - (1 - 2 * p 1)) / 2 = p 1; ring)⟩)
      change x₁ = p 0; rw [hp0, hψ _ ⟨by linarith [hp1.2], by linarith [hp1.1]⟩]

private lemma capSecondDeriv_ncard_mono {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {t : ℝ} (hnt : t ≠ 0 ∨ w.1 2 ≠ 0) {u v u' v' : ℝ} (hu : u' ≤ u) (hv : v ≤ v')
    {m : ℕ} (hroots : {z ∈ Ioo u' v' | (lambertCapSecondDerivPoly w.1 t).IsRoot z}.ncard ≤ m) :
    {z ∈ Ioo u v | (lambertCapSecondDerivPoly w.1 t).IsRoot z}.ncard ≤ m := by
  have hsub : {z ∈ Ioo u v | (lambertCapSecondDerivPoly w.1 t).IsRoot z} ⊆
      {z ∈ Ioo u' v' | (lambertCapSecondDerivPoly w.1 t).IsRoot z} := fun z hz ↦
    ⟨⟨hu.trans_lt hz.1.1, hz.1.2.trans_le hv⟩, hz.2⟩
  refine le_trans (Set.ncard_le_ncard hsub ?_) hroots
  have hp_ne := lambertCapSecondDerivPoly_ne_zero hnt
  let R : Finset ℝ := (lambertCapSecondDerivPoly w.1 t).roots.toFinset.filter (· ∈ Ioo u' v')
  have hR : (R : Set ℝ) = {z ∈ Ioo u' v' | (lambertCapSecondDerivPoly w.1 t).IsRoot z} := by
    ext z; simp only [R, Finset.mem_coe, Finset.mem_filter, Multiset.mem_toFinset,
      Polynomial.mem_roots hp_ne, mem_ofPred_eq, and_comm]
  rw [← hR]; exact R.finite_toSet

private lemma capBranchFn_disjoint_of_ne {c₁ σ₁ c₂ σ₂ : ℝ}
    {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {t : ℝ} {s₁ s₂ : Set ℝ}
    (hne : ∀ z ∈ s₁, z ∈ s₂ →
      c₁ + σ₁ * lambertCapAngle w.1 t z ≠ c₂ + σ₂ * lambertCapAngle w.1 t z) :
    Disjoint (capBranchFn c₁ σ₁ w t '' s₁) (capBranchFn c₂ σ₂ w t '' s₂) := by
  rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
  have hy := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) heq
  have hx := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
  simp only [capBranchFn_apply_one, capBranchFn_apply_zero] at hy hx
  have hzeq : z₁ = z₂ := by linarith
  subst hzeq; exact hne z₁ hz₁ hz₂ hx.symm

private lemma capBranchFn_disjoint_of_disjoint {c₁ σ₁ c₂ σ₂ : ℝ}
    {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {t : ℝ} {s₁ s₂ : Set ℝ}
    (hdisj : Disjoint s₁ s₂) :
    Disjoint (capBranchFn c₁ σ₁ w t '' s₁) (capBranchFn c₂ σ₂ w t '' s₂) :=
  capBranchFn_disjoint_of_ne fun _ hz₁ hz₂ _ ↦ Set.disjoint_left.mp hdisj hz₁ hz₂

private lemma exists_cover_two_branches {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : 0 < lambertCapRadius w.1) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hnt : t ≠ 0 ∨ w.1 2 ≠ 0)
    (hroots : {z ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t) |
      (lambertCapSecondDerivPoly w.1 t).IsRoot z}.ncard ≤ 6)
    {σ₀ σ₁ : ℝ} (hσ₀ : σ₀ = 1 ∨ σ₀ = -1) (hσ₁ : σ₁ = 1 ∨ σ₁ = -1)
    (k₀ k₁ : ℤ) (c₀ c₁ : ℝ) (hc₀ : c₀ = lambertAzimuth w + k₀) (hc₁ : c₁ = lambertAzimuth w + k₁)
    (F : Set (EuclideanSpace ℝ (Fin 2))) (hF_fin : F.Finite) (hF_card : F.ncard ≤ 1)
    (h0_in : ∀ z ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t),
      c₀ + σ₀ * lambertCapAngle w.1 t z ∈ Ico (0 : ℝ) 1)
    (h1_in : ∀ z ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t),
      c₁ + σ₁ * lambertCapAngle w.1 t z ∈ Ico (0 : ℝ) 1)
    (hdisj_x : ∀ z ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t),
      c₀ + σ₀ * lambertCapAngle w.1 t z ≠ c₁ + σ₁ * lambertCapAngle w.1 t z)
    (hcov_pt : ∀ p ∈ lambertSquare ∩ lambertMap ⁻¹' sphericalCapBoundary w t,
      (∃ z ∈ Icc (lambertZMin w.1 t) (lambertZMax w.1 t), capBranchFn c₀ σ₀ w t z = p) ∨
      (∃ z ∈ Icc (lambertZMin w.1 t) (lambertZMax w.1 t), capBranchFn c₁ σ₁ w t z = p) ∨
      p ∈ F) :
    CapCoverProp w t := by
  let zMin := lambertZMin w.1 t; let zMax := lambertZMax w.1 t
  let β₀ := capBranchFn c₀ σ₀ w t; let β₁ := capBranchFn c₁ σ₁ w t
  have hzlt := lambertZMin_lt_lambertZMax hr ht
  have hne₀ : σ₀ ≠ 0 := by rcases hσ₀ with rfl | rfl <;> norm_num
  have hne₁ : σ₁ ≠ 0 := by rcases hσ₁ with rfl | rfl <;> norm_num
  refine exists_cover_finish 2 (by norm_num) ![zMin, zMin] ![zMax, zMax] ![β₀, β₁]
    F hF_fin hF_card
    (forall_fin2
      ((capBranchFn_isNConvex hr ht hnt hzlt le_rfl le_rfl hroots c₀ σ₀ hne₀).mono_nat
        (by norm_num))
      ((capBranchFn_isNConvex hr ht hnt hzlt le_rfl le_rfl hroots c₁ σ₁ hne₁).mono_nat
        (by norm_num)))
    (forall_fin2 (capBranchFn_injOn _ _ _ _ _) (capBranchFn_injOn _ _ _ _ _))
    (forall_fin2
      (capBranchFn_mem_preimage_of_Ioo hr ht le_rfl le_rfl hσ₀ k₀ hc₀ h0_in)
      (capBranchFn_mem_preimage_of_Ioo hr ht le_rfl le_rfl hσ₁ k₁ hc₁ h1_in))
    (fun i j hij ↦ ?_) fun p hp ↦ ?_
  · have h01 : Disjoint (β₀ '' Ioo zMin zMax) (β₁ '' Ioo zMin zMax) :=
      capBranchFn_disjoint_of_ne fun z hz _ ↦ hdisj_x z hz
    fin_cases i <;> fin_cases j; exacts [absurd rfl hij, h01, h01.symm, absurd rfl hij]
  · rcases hcov_pt p hp with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ | hpF
    · exact Or.inl (mem_iUnion.mpr ⟨0, z, hz, rfl⟩)
    · exact Or.inl (mem_iUnion.mpr ⟨1, z, hz, rfl⟩)
    · exact Or.inr hpF

private lemma exists_cover_alpha_zero {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : 0 < lambertCapRadius w.1) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hnt : t ≠ 0 ∨ w.1 2 ≠ 0)
    (hroots : {z ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t) |
      (lambertCapSecondDerivPoly w.1 t).IsRoot z}.ncard ≤ 6)
    (hψ_Ioo : ∀ z ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t),
      0 < lambertCapAngle w.1 t z ∧ lambertCapAngle w.1 t z < 1 / 2)
    (hα0 : lambertAzimuth w = 0) : CapCoverProp w t := by
  refine exists_cover_two_branches hr ht hnt hroots (Or.inl rfl) (Or.inr rfl) 0 1 0 1
    (by push_cast; linarith) (by push_cast; linarith) ∅ finite_empty (by simp)
    (fun z hz ↦ ⟨by linarith [(hψ_Ioo z hz).1], by linarith [(hψ_Ioo z hz).2]⟩)
    (fun z hz ↦ ⟨by linarith [(hψ_Ioo z hz).2], by linarith [(hψ_Ioo z hz).1]⟩)
    (fun z hz ↦ by linarith [(hψ_Ioo z hz).2]) fun p hp ↦ ?_
  rw [mem_preimage_sphericalCapBoundary_iff_of_radius_pos hr ht] at hp
  rcases hp with ⟨_, _, hz_mem, hp0 | hp0⟩
  · have hψ1 := lambertCapAngle_mem_Icc w.1 t (1 - 2 * p 1)
    exact Or.inl ⟨1 - 2 * p 1, hz_mem, capBranchFn_eq_of_fract_eq hp0
      (by linarith [hψ1.1]) (by linarith [hψ1.2]) 0 (by push_cast; linarith [hα0])⟩
  · have hψ1 := lambertCapAngle_mem_Icc w.1 t (1 - 2 * p 1)
    rcases eq_or_lt_of_le hψ1.1 with hψ_z | hψ_pos
    · exact Or.inl ⟨1 - 2 * p 1, hz_mem, capBranchFn_eq_of_fract_eq hp0
        (by linarith) (by linarith) 0 (by push_cast; linarith [hα0])⟩
    · exact Or.inr (Or.inl ⟨1 - 2 * p 1, hz_mem, capBranchFn_eq_of_fract_eq hp0
        (by linarith [hψ1.2]) (by linarith) (-1) (by push_cast; linarith [hα0])⟩)

private lemma exists_cover_no_wrap {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : 0 < lambertCapRadius w.1) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hnt : t ≠ 0 ∨ w.1 2 ≠ 0)
    (hroots : {z ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t) |
      (lambertCapSecondDerivPoly w.1 t).IsRoot z}.ncard ≤ 6)
    (hψ_Ioo : ∀ z ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t),
      0 < lambertCapAngle w.1 t z ∧ lambertCapAngle w.1 t z < 1 / 2)
    (hlow : ∀ z ∈ Icc (lambertZMin w.1 t) (lambertZMax w.1 t),
      lambertCapAngle w.1 t z ≤ lambertAzimuth w)
    (hhigh : ∀ z ∈ Icc (lambertZMin w.1 t) (lambertZMax w.1 t),
      lambertAzimuth w + lambertCapAngle w.1 t z < 1) : CapCoverProp w t := by
  have hα_mem := lambertAzimuth_mem_Ico w
  refine exists_cover_two_branches hr ht hnt hroots (Or.inl rfl) (Or.inr rfl) 0 0
    (lambertAzimuth w) (lambertAzimuth w) (by push_cast; ring) (by push_cast; ring)
    ∅ finite_empty (by simp)
    (fun z hz ↦ ⟨by linarith [hα_mem.1, (hψ_Ioo z hz).1],
      by linarith [hhigh z (Ioo_subset_Icc_self hz)]⟩)
    (fun z hz ↦ ⟨by linarith [hlow z (Ioo_subset_Icc_self hz)],
      by linarith [hα_mem.2, (hψ_Ioo z hz).1]⟩)
    (fun z hz ↦ by linarith [(hψ_Ioo z hz).1]) fun p hp ↦ ?_
  rw [mem_preimage_sphericalCapBoundary_iff_of_radius_pos hr ht] at hp
  rcases hp with ⟨_, _, hz_mem, hp0 | hp0⟩
  · have hψ1 := lambertCapAngle_mem_Icc w.1 t (1 - 2 * p 1)
    exact Or.inl ⟨1 - 2 * p 1, hz_mem, capBranchFn_eq_of_fract_eq hp0
      (by linarith [hα_mem.1, hψ1.1]) (by linarith [hhigh _ hz_mem]) 0 (by push_cast; ring)⟩
  · have hψ1 := lambertCapAngle_mem_Icc w.1 t (1 - 2 * p 1)
    exact Or.inr (Or.inl ⟨1 - 2 * p 1, hz_mem, capBranchFn_eq_of_fract_eq hp0
      (by linarith [hlow _ hz_mem]) (by linarith [hα_mem.2, hψ1.1]) 0 (by push_cast; ring)⟩)

private lemma exists_cover_three_branches {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : 0 < lambertCapRadius w.1) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hnt : t ≠ 0 ∨ w.1 2 ≠ 0)
    (hroots : {z ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t) |
      (lambertCapSecondDerivPoly w.1 t).IsRoot z}.ncard ≤ 6)
    {σ₀ σ₁ : ℝ} (hσ₀ : σ₀ = 1 ∨ σ₀ = -1) (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) (hσ_ne : σ₀ ≠ σ₁)
    (k₂ : ℤ) (c₂ : ℝ) (hc₂ : c₂ = lambertAzimuth w + k₂) (hk₂ : |k₂| ≤ 1)
    (hψ_Ioo : ∀ z ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t),
      0 < lambertCapAngle w.1 t z ∧ lambertCapAngle w.1 t z < 1 / 2)
    {u₁ v₁ u₂ v₂ : ℝ} (h1_lt : u₁ < v₁) (h2_lt : u₂ < v₂)
    (hdisj_int : Disjoint (Ioo u₁ v₁) (Ioo u₂ v₂))
    (hsub₁ : Icc u₁ v₁ ⊆ Icc (lambertZMin w.1 t) (lambertZMax w.1 t))
    (hsub₂ : Icc u₂ v₂ ⊆ Icc (lambertZMin w.1 t) (lambertZMax w.1 t))
    (F : Set (EuclideanSpace ℝ (Fin 2))) (hF_fin : F.Finite) (hF_card : F.ncard ≤ 1)
    (h0_in : ∀ z ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t),
      lambertAzimuth w + σ₀ * lambertCapAngle w.1 t z ∈ Ico (0 : ℝ) 1)
    (h1_in : ∀ z ∈ Ioo u₁ v₁,
      lambertAzimuth w + σ₁ * lambertCapAngle w.1 t z ∈ Ico (0 : ℝ) 1)
    (h2_in : ∀ z ∈ Ioo u₂ v₂,
      c₂ + σ₁ * lambertCapAngle w.1 t z ∈ Ico (0 : ℝ) 1)
    (hcov_pt : ∀ p ∈ lambertSquare ∩ lambertMap ⁻¹' sphericalCapBoundary w t,
      (∃ z ∈ Icc (lambertZMin w.1 t) (lambertZMax w.1 t),
        capBranchFn (lambertAzimuth w) σ₀ w t z = p) ∨
      (∃ z ∈ Icc u₁ v₁, capBranchFn (lambertAzimuth w) σ₁ w t z = p) ∨
      (∃ z ∈ Icc u₂ v₂, capBranchFn c₂ σ₁ w t z = p) ∨
      p ∈ F) : CapCoverProp w t := by
  let zMin := lambertZMin w.1 t; let zMax := lambertZMax w.1 t; let α := lambertAzimuth w
  have hzlt := lambertZMin_lt_lambertZMax hr ht
  have hne₀ : σ₀ ≠ 0 := by rcases hσ₀ with rfl | rfl <;> norm_num
  have hne₁ : σ₁ ≠ 0 := by rcases hσ₁ with rfl | rfl <;> norm_num
  let β₀ := capBranchFn α σ₀ w t; let β₁ := capBranchFn α σ₁ w t; let β₂ := capBranchFn c₂ σ₁ w t
  have h1a := hsub₁ (left_mem_Icc.mpr h1_lt.le); have h1b := hsub₁ (right_mem_Icc.mpr h1_lt.le)
  have h2a := hsub₂ (left_mem_Icc.mpr h2_lt.le); have h2b := hsub₂ (right_mem_Icc.mpr h2_lt.le)
  refine exists_cover_finish 3 le_rfl ![zMin, u₁, u₂] ![zMax, v₁, v₂] ![β₀, β₁, β₂]
    F hF_fin hF_card
    (forall_fin3
      ((capBranchFn_isNConvex hr ht hnt hzlt le_rfl le_rfl hroots α σ₀ hne₀).mono_nat (by norm_num))
      ((capBranchFn_isNConvex hr ht hnt h1_lt h1a.1 h1b.2
        (capSecondDeriv_ncard_mono hnt h1a.1 h1b.2 hroots) α σ₁ hne₁).mono_nat (by norm_num))
      ((capBranchFn_isNConvex hr ht hnt h2_lt h2a.1 h2b.2
        (capSecondDeriv_ncard_mono hnt h2a.1 h2b.2 hroots) c₂ σ₁ hne₁).mono_nat (by norm_num)))
    (forall_fin3 (capBranchFn_injOn _ _ _ _ _) (capBranchFn_injOn _ _ _ _ _)
      (capBranchFn_injOn _ _ _ _ _))
    (forall_fin3
      (capBranchFn_mem_preimage_of_Ioo hr ht le_rfl le_rfl hσ₀ 0 (by push_cast; ring) h0_in)
      (capBranchFn_mem_preimage_of_Ioo hr ht h1a.1 h1b.2 hσ₁ 0 (by push_cast; ring) h1_in)
      (capBranchFn_mem_preimage_of_Ioo hr ht h2a.1 h2b.2 hσ₁ k₂ hc₂ h2_in))
    (fun i j hij ↦ ?_) fun p hp ↦ ?_
  · have h01 : Disjoint (β₀ '' Ioo zMin zMax) (β₁ '' Ioo u₁ v₁) :=
      capBranchFn_disjoint_of_ne fun z hz _ h ↦ by
        rcases hσ₀ with rfl | rfl <;> rcases hσ₁ with rfl | rfl <;>
          first | exact hσ_ne rfl | linarith [(hψ_Ioo z hz).1]
    have h02 : Disjoint (β₀ '' Ioo zMin zMax) (β₂ '' Ioo u₂ v₂) :=
      capBranchFn_disjoint_of_ne fun z hz _ h ↦ by
        have hk : k₂ = -1 ∨ k₂ = 0 ∨ k₂ = 1 := by have := abs_le.mp hk₂; omega
        rcases hσ₀ with rfl | rfl <;> rcases hσ₁ with rfl | rfl
        · exact hσ_ne rfl
        · rcases hk with rfl | rfl | rfl <;> push_cast at hc₂ <;>
            linarith [(hψ_Ioo z hz).1, (hψ_Ioo z hz).2]
        · rcases hk with rfl | rfl | rfl <;> push_cast at hc₂ <;>
            linarith [(hψ_Ioo z hz).1, (hψ_Ioo z hz).2]
        · exact hσ_ne rfl
    have h12 : Disjoint (β₁ '' Ioo u₁ v₁) (β₂ '' Ioo u₂ v₂) :=
      capBranchFn_disjoint_of_disjoint hdisj_int
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, h01, h02, h01.symm, absurd rfl hij, h12, h02.symm, h12.symm,
      absurd rfl hij]
  · rcases hcov_pt p hp with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ | hpF
    · exact Or.inl (mem_iUnion.mpr ⟨0, z, hz, rfl⟩)
    · exact Or.inl (mem_iUnion.mpr ⟨1, z, hz, rfl⟩)
    · exact Or.inl (mem_iUnion.mpr ⟨2, z, hz, rfl⟩)
    · exact Or.inr hpF

private lemma exists_cover_case3 {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : 0 < lambertCapRadius w.1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hw : t ≤ |w.1 2|)
    (hnt : t ≠ 0 ∨ w.1 2 ≠ 0) : CapCoverProp w t := by
  let zMin := lambertZMin w.1 t; let zMax := lambertZMax w.1 t
  let α := lambertAzimuth w; let ψ := lambertCapAngle w.1 t
  have ht : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, ht1⟩
  have ht' : t ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self ht
  have hzlt := lambertZMin_lt_lambertZMax hr ht
  have hw2_ne : w.1 2 ≠ 0 := fun h0 ↦
    hnt.elim (fun h ↦ h (le_antisymm (by simpa [h0] using hw) ht0)) (· h0)
  have hroots : {z ∈ Ioo zMin zMax | (lambertCapSecondDerivPoly w.1 t).IsRoot z}.ncard ≤ 6 :=
    (lambertCapSecondDerivPoly_ncard_roots_Ioo_le_one hr ht
      (by rwa [abs_of_nonneg ht0]) hnt).trans (by norm_num)
  have h1mt : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hdir : (StrictMonoOn ψ (Icc zMin zMax) ∧ ψ zMin = 0) ∨
      (StrictAntiOn ψ (Icc zMin zMax) ∧ ψ zMax = 0) := by
    rcases lt_or_gt_of_ne hw2_ne with hw2_neg | hw2_pos
    · refine Or.inr ⟨strictAntiOn_capAngle_of_neg hr ht le_rfl le_rfl fun z hz ↦ ?_,
        capAngle_zMax_eq_zero hr ht
          (by nlinarith [mul_nonneg ht0 hr.le, mul_neg_of_neg_of_pos hw2_neg h1mt])⟩
      have hz1 : -1 < z := (neg_one_le_lambertZMin w ht').trans_lt hz.1
      have hwt : t ≤ -w.1 2 := by rwa [abs_of_neg hw2_neg] at hw
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos <;> nlinarith
    · refine Or.inl ⟨strictMonoOn_capAngle_of_pos hr ht le_rfl le_rfl fun z hz ↦ ?_,
        capAngle_zMin_eq_zero hr ht
          (by nlinarith [mul_nonneg ht0 hr.le, mul_pos hw2_pos h1mt])⟩
      have hz1 : z < 1 := hz.2.trans_le (lambertZMax_le_one w ht')
      have hwt : t ≤ w.1 2 := by rwa [abs_of_pos hw2_pos] at hw
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos <;> nlinarith
  have hψ_Ioo : ∀ z ∈ Ioo zMin zMax, 0 < ψ z ∧ ψ z < 1 / 2 := fun z hz ↦ by
    have hzm := Ioo_subset_Icc_self hz
    rcases hdir with ⟨hm, _⟩ | ⟨ha, _⟩
    · exact ⟨lt_of_le_of_lt (lambertCapAngle_mem_Icc w.1 t zMin).1
        (hm (left_mem_Icc.mpr hzlt.le) hzm hz.1),
        lt_of_lt_of_le (hm hzm (right_mem_Icc.mpr hzlt.le) hz.2)
          (lambertCapAngle_mem_Icc w.1 t zMax).2⟩
    · exact ⟨lt_of_le_of_lt (lambertCapAngle_mem_Icc w.1 t zMax).1
        (ha hzm (right_mem_Icc.mpr hzlt.le) hz.2),
        lt_of_lt_of_le (ha (left_mem_Icc.mpr hzlt.le) hzm hz.1)
          (lambertCapAngle_mem_Icc w.1 t zMin).2⟩
  have hα_mem := lambertAzimuth_mem_Ico w
  have hcont := continuousOn_lambertCapAngle hr ht
  have hsplit : ∀ {c : ℝ}, 0 < c → (∃ z ∈ Icc zMin zMax, c < ψ z) →
      ∃ u₁ v₁ u₂ v₂ : ℝ, u₁ < v₁ ∧ u₂ < v₂ ∧ Disjoint (Ioo u₁ v₁) (Ioo u₂ v₂) ∧
        Icc u₁ v₁ ⊆ Icc zMin zMax ∧ Icc u₂ v₂ ⊆ Icc zMin zMax ∧
        Icc zMin zMax ⊆ Icc u₁ v₁ ∪ Icc u₂ v₂ ∧
        (∀ z ∈ Icc u₁ v₁, ψ z ≤ c) ∧ (∀ z ∈ Ioo u₁ v₁, ψ z < c) ∧
        (∀ z ∈ Icc u₂ v₂, c ≤ ψ z) ∧ (∀ z ∈ Ioo u₂ v₂, c < ψ z) ∧
        (∀ z ∈ Icc zMin zMax, ψ z = c → z ∈ Icc u₁ v₁ ∧ z ∈ Icc u₂ v₂) := by
    intro c hc ⟨z_hi, hz_hi, hc_lt⟩
    rcases hdir with ⟨hm, hz0_min⟩ | ⟨ha, hz0_max⟩
    · obtain ⟨z₀, hz₀_m, hψz₀⟩ := intermediate_value_Icc hz_hi.1
        (hcont.mono (Icc_subset_Icc le_rfl hz_hi.2))
        (show c ∈ Icc (ψ zMin) (ψ z_hi) from ⟨by linarith [hz0_min], hc_lt.le⟩)
      have hψz₀' : ψ z₀ = c := hψz₀
      have hz₀ : z₀ ∈ Ioo zMin zMax :=
        ⟨lt_of_le_of_ne hz₀_m.1 (fun h ↦ by linarith [h ▸ hz0_min, hψz₀']),
          lt_of_lt_of_le (lt_of_le_of_ne hz₀_m.2 (fun h ↦ by linarith [h ▸ hψz₀'])) hz_hi.2⟩
      have hz₀_mem := Ioo_subset_Icc_self hz₀
      refine ⟨zMin, z₀, z₀, zMax, hz₀.1, hz₀.2,
        Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1],
        Icc_subset_Icc_right hz₀.2.le, Icc_subset_Icc_left hz₀.1.le,
        fun z hz ↦ (le_total z z₀).imp (fun h ↦ ⟨hz.1, h⟩) (fun h ↦ ⟨h, hz.2⟩),
        fun z hz ↦ hψz₀' ▸ hm.monotoneOn ⟨hz.1, hz.2.trans hz₀.2.le⟩ hz₀_mem hz.2,
        fun z hz ↦ hψz₀' ▸ hm ⟨hz.1.le, hz.2.le.trans hz₀.2.le⟩ hz₀_mem hz.2,
        fun z hz ↦ hψz₀' ▸ hm.monotoneOn hz₀_mem ⟨hz₀.1.le.trans hz.1, hz.2⟩ hz.1,
        fun z hz ↦ hψz₀' ▸ hm hz₀_mem ⟨hz₀.1.le.trans hz.1.le, hz.2.le⟩ hz.1,
        fun z hz heq ↦ by
          have hzeq := hm.injOn hz hz₀_mem (heq.trans hψz₀'.symm); subst hzeq
          exact ⟨⟨hz₀.1.le, le_rfl⟩, ⟨le_rfl, hz₀.2.le⟩⟩⟩
    · obtain ⟨z₀, hz₀_m, hψz₀⟩ := intermediate_value_Icc' hz_hi.2
        (hcont.mono (Icc_subset_Icc hz_hi.1 le_rfl))
        (show c ∈ Icc (ψ zMax) (ψ z_hi) from ⟨by linarith [hz0_max], hc_lt.le⟩)
      have hψz₀' : ψ z₀ = c := hψz₀
      have hz₀ : z₀ ∈ Ioo zMin zMax :=
        ⟨lt_of_le_of_lt hz_hi.1 (lt_of_le_of_ne hz₀_m.1 (fun h ↦ by linarith [h ▸ hψz₀'])),
          lt_of_le_of_ne hz₀_m.2 (fun h ↦ by linarith [h ▸ hψz₀', hz0_max])⟩
      have hz₀_mem := Ioo_subset_Icc_self hz₀
      refine ⟨z₀, zMax, zMin, z₀, hz₀.2, hz₀.1,
        Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.1, h2.2],
        Icc_subset_Icc_left hz₀.1.le, Icc_subset_Icc_right hz₀.2.le,
        fun z hz ↦ (le_total z₀ z).imp (fun h ↦ ⟨h, hz.2⟩) (fun h ↦ ⟨hz.1, h⟩),
        fun z hz ↦ hψz₀' ▸ ha.antitoneOn hz₀_mem ⟨hz₀.1.le.trans hz.1, hz.2⟩ hz.1,
        fun z hz ↦ hψz₀' ▸ ha hz₀_mem ⟨hz₀.1.le.trans hz.1.le, hz.2.le⟩ hz.1,
        fun z hz ↦ hψz₀' ▸ ha.antitoneOn ⟨hz.1, hz.2.trans hz₀.2.le⟩ hz₀_mem hz.2,
        fun z hz ↦ hψz₀' ▸ ha ⟨hz.1.le, hz.2.le.trans hz₀.2.le⟩ hz₀_mem hz.2,
        fun z hz heq ↦ by
          have hzeq := ha.injOn hz hz₀_mem (heq.trans hψz₀'.symm); subst hzeq
          exact ⟨⟨le_rfl, hz₀.2.le⟩, ⟨hz₀.1.le, le_rfl⟩⟩⟩
  by_cases hα_half : α < 1 / 2
  · by_cases hα0 : α = 0
    · exact exists_cover_alpha_zero hr ht hnt hroots hψ_Ioo hα0
    · have hα_pos : 0 < α := lt_of_le_of_ne hα_mem.1 (Ne.symm hα0)
      by_cases hle_all : ∀ z ∈ Icc zMin zMax, ψ z ≤ α
      · exact exists_cover_no_wrap hr ht hnt hroots hψ_Ioo hle_all fun z _ ↦
          by linarith [hα_half, (lambertCapAngle_mem_Icc w.1 t z).2]
      · push Not at hle_all
        obtain ⟨u₁, v₁, u₂, v₂, h1_lt, h2_lt, hdisj, hsub₁, hsub₂, hcov_z, hle, _, hge, hgt,
          heq_mem⟩ := hsplit hα_pos hle_all
        have h1a := hsub₁ (left_mem_Icc.mpr h1_lt.le)
        have h1b := hsub₁ (right_mem_Icc.mpr h1_lt.le)
        have h2a := hsub₂ (left_mem_Icc.mpr h2_lt.le)
        have h2b := hsub₂ (right_mem_Icc.mpr h2_lt.le)
        refine exists_cover_three_branches hr ht hnt hroots (Or.inl rfl) (Or.inr rfl) (by norm_num)
          1 (α + 1) (by push_cast; ring) (by norm_num) hψ_Ioo h1_lt h2_lt hdisj hsub₁ hsub₂
          ∅ finite_empty (by simp)
          (fun z hz ↦ ⟨by linarith [hα_mem.1, (hψ_Ioo z hz).1],
            by linarith [hα_half, (hψ_Ioo z hz).2]⟩)
          (fun z hz ↦ ⟨by linarith [hle z (Ioo_subset_Icc_self hz)],
            by linarith [hα_half, (hψ_Ioo z ⟨h1a.1.trans_lt hz.1, hz.2.trans_le h1b.2⟩).1]⟩)
          (fun z hz ↦ ⟨by linarith [hα_mem.1, (hψ_Ioo z ⟨h2a.1.trans_lt hz.1,
              hz.2.trans_le h2b.2⟩).2], by linarith [hgt z hz]⟩) fun p hp ↦ ?_
        rw [mem_preimage_sphericalCapBoundary_iff_of_radius_pos hr ht] at hp
        rcases hp with ⟨_, _, hz_mem, hp_eq | hp_eq⟩
        · have hψ1 := lambertCapAngle_mem_Icc w.1 t (1 - 2 * p 1)
          exact Or.inl ⟨1 - 2 * p 1, hz_mem, capBranchFn_eq_of_fract_eq hp_eq
            (by linarith [hα_mem.1, hψ1.1]) (by linarith [hα_half, hψ1.2]) 0 (by push_cast; ring)⟩
        · have hψ1 := lambertCapAngle_mem_Icc w.1 t (1 - 2 * p 1)
          rcases hcov_z hz_mem with h1 | h2
          · exact Or.inr (Or.inl ⟨1 - 2 * p 1, h1, capBranchFn_eq_of_fract_eq hp_eq
              (by linarith [hle _ h1]) (by linarith [hα_half, hψ1.1]) 0 (by push_cast; ring)⟩)
          · rcases eq_or_lt_of_le (hge _ h2) with h_eq | h_lt
            · exact Or.inr (Or.inl ⟨1 - 2 * p 1, (heq_mem _ hz_mem h_eq.symm).1,
                capBranchFn_eq_of_fract_eq hp_eq (by linarith) (by linarith [hα_half, hψ1.1])
                  0 (by push_cast; ring)⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨1 - 2 * p 1, h2, capBranchFn_eq_of_fract_eq hp_eq
                (by linarith [hα_mem.1, hψ1.2]) (by linarith) (-1)
                (by push_cast; dsimp [α]; ring)⟩))
  · push Not at hα_half
    by_cases hle_all : ∀ z ∈ Icc zMin zMax, α + ψ z ≤ 1
    · have hex_end : ∃ z_end ∈ Icc zMin zMax, (∀ z ∈ Ioo zMin zMax, α + ψ z < 1) ∧
          (∀ z ∈ Icc zMin zMax, α + ψ z = 1 → z = z_end) := by
        rcases hdir with ⟨hm, _⟩ | ⟨ha, _⟩
        · refine ⟨zMax, right_mem_Icc.mpr hzlt.le, fun z hz ↦ ?_, fun z hz heq ↦
            le_antisymm hz.2 (le_of_not_gt fun hlt ↦ by
              linarith [hm hz (right_mem_Icc.mpr hzlt.le) hlt,
                hle_all zMax (right_mem_Icc.mpr hzlt.le)])⟩
          linarith [hm (Ioo_subset_Icc_self hz) (right_mem_Icc.mpr hzlt.le) hz.2,
            hle_all zMax (right_mem_Icc.mpr hzlt.le)]
        · refine ⟨zMin, left_mem_Icc.mpr hzlt.le, fun z hz ↦ ?_, fun z hz heq ↦
            le_antisymm (le_of_not_gt fun hlt ↦ by
              linarith [ha (left_mem_Icc.mpr hzlt.le) hz hlt,
                hle_all zMin (left_mem_Icc.mpr hzlt.le)]) hz.1⟩
          linarith [ha (left_mem_Icc.mpr hzlt.le) (Ioo_subset_Icc_self hz) hz.1,
            hle_all zMin (left_mem_Icc.mpr hzlt.le)]
      obtain ⟨z_end, _, hlt_Ioo, heq_end⟩ := hex_end
      let q_end : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, (1 - z_end) / 2]
      refine exists_cover_two_branches hr ht hnt hroots (Or.inl rfl) (Or.inr rfl) 0 0 α α
        (by push_cast; ring) (by push_cast; ring) {q_end} (finite_singleton _) (by simp)
        (fun z hz ↦ ⟨by linarith [hα_mem.1, (hψ_Ioo z hz).1], by linarith [hlt_Ioo z hz]⟩)
        (fun z hz ↦ ⟨by linarith [(hψ_Ioo z hz).2], by linarith [hα_mem.2, (hψ_Ioo z hz).1]⟩)
        (fun z hz ↦ by linarith [(hψ_Ioo z hz).1]) fun p hp ↦ ?_
      rw [mem_preimage_sphericalCapBoundary_iff_of_radius_pos hr ht] at hp
      rcases hp with ⟨_, _, hz_mem, hp0 | hp0⟩
      · rcases eq_or_lt_of_le (hle_all _ hz_mem) with heq1 | hlt1
        · refine Or.inr (Or.inr (mem_singleton_iff.mpr (ext_fin2 ?_ ?_)))
          · change p 0 = 0
            rw [hp0, show lambertAzimuth w + ψ (1 - 2 * p 1) = 1 from heq1, Int.fract_one]
          · change p 1 = (1 - z_end) / 2; linarith [heq_end _ hz_mem heq1]
        · have hψ1 := lambertCapAngle_mem_Icc w.1 t (1 - 2 * p 1)
          exact Or.inl ⟨1 - 2 * p 1, hz_mem, capBranchFn_eq_of_fract_eq hp0
            (by linarith [hα_mem.1, hψ1.1]) (by linarith) 0 (by push_cast; ring)⟩
      · have hψ1 := lambertCapAngle_mem_Icc w.1 t (1 - 2 * p 1)
        exact Or.inr (Or.inl ⟨1 - 2 * p 1, hz_mem, capBranchFn_eq_of_fract_eq hp0
          (by linarith [hψ1.2]) (by linarith [hα_mem.2, hψ1.1]) 0 (by push_cast; ring)⟩)
    · push Not at hle_all
      obtain ⟨z_hi, hz_hi, hgt1⟩ := hle_all
      obtain ⟨u₁, v₁, u₂, v₂, h1_lt, h2_lt, hdisj, hsub₁, hsub₂, hcov_z, hle, hlt, hge, _,
        heq_mem⟩ := hsplit (show 0 < 1 - α by linarith [hα_mem.2]) ⟨z_hi, hz_hi, by linarith⟩
      have h1a := hsub₁ (left_mem_Icc.mpr h1_lt.le)
      have h1b := hsub₁ (right_mem_Icc.mpr h1_lt.le)
      have h2a := hsub₂ (left_mem_Icc.mpr h2_lt.le)
      have h2b := hsub₂ (right_mem_Icc.mpr h2_lt.le)
      refine exists_cover_three_branches hr ht hnt hroots (Or.inr rfl) (Or.inl rfl) (by norm_num)
        (-1) (α - 1) (by push_cast; ring) (by norm_num) hψ_Ioo h1_lt h2_lt hdisj hsub₁ hsub₂
        ∅ finite_empty (by simp)
        (fun z hz ↦ ⟨by linarith [(hψ_Ioo z hz).2], by linarith [hα_mem.2, (hψ_Ioo z hz).1]⟩)
        (fun z hz ↦ ⟨by linarith [hα_mem.1,
            (hψ_Ioo z ⟨h1a.1.trans_lt hz.1, hz.2.trans_le h1b.2⟩).1], by linarith [hlt z hz]⟩)
        (fun z hz ↦ ⟨by linarith [hge z (Ioo_subset_Icc_self hz)],
          by linarith [hα_mem.2, (hψ_Ioo z ⟨h2a.1.trans_lt hz.1, hz.2.trans_le h2b.2⟩).2]⟩)
        fun p hp ↦ ?_
      rw [mem_preimage_sphericalCapBoundary_iff_of_radius_pos hr ht] at hp
      rcases hp with ⟨_, _, hz_mem, hp_eq | hp_eq⟩
      · have hψ1 := lambertCapAngle_mem_Icc w.1 t (1 - 2 * p 1)
        rcases hcov_z hz_mem with h1 | h2
        · rcases eq_or_lt_of_le (hle _ h1) with h_eq | h_lt
          · exact Or.inr (Or.inr (Or.inl ⟨1 - 2 * p 1, (heq_mem _ hz_mem h_eq).2,
              capBranchFn_eq_of_fract_eq hp_eq (by linarith) (by linarith [hα_mem.2, hψ1.2])
                1 (by push_cast; dsimp [α]; ring)⟩))
          · exact Or.inr (Or.inl ⟨1 - 2 * p 1, h1, capBranchFn_eq_of_fract_eq hp_eq
              (by linarith [hα_mem.1, hψ1.1]) (by linarith) 0 (by push_cast; ring)⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨1 - 2 * p 1, h2, capBranchFn_eq_of_fract_eq hp_eq
            (by linarith [hge _ h2]) (by linarith [hα_mem.2, hψ1.2]) 1
            (by push_cast; dsimp [α]; ring)⟩))
      · have hψ1 := lambertCapAngle_mem_Icc w.1 t (1 - 2 * p 1)
        exact Or.inl ⟨1 - 2 * p 1, hz_mem, capBranchFn_eq_of_fract_eq hp_eq
          (by linarith [hψ1.2]) (by linarith [hα_mem.2, hψ1.1]) 0 (by push_cast; ring)⟩

/-! ### 4. Interior-Maximum Case (`0 < t < 1, |w₂| < t`), Main Theorem, and Witnesses -/

private noncomputable def gluedCapBranchFn (z₀ c σ : ℝ)
    (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if s ≤ z₀ then capBranchFn c (-σ) w t (2 * z₀ - s) else capBranchFn c σ w t s

private lemma gluedCapBranchFn_of_le {z₀ c σ : ℝ} {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {t s : ℝ} (hs : s ≤ z₀) :
    gluedCapBranchFn z₀ c σ w t s = capBranchFn c (-σ) w t (2 * z₀ - s) := by
  simp only [gluedCapBranchFn, ite_eq_left_iff]; exact fun h ↦ absurd hs h

private lemma gluedCapBranchFn_of_ge {z₀ c σ : ℝ} {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {t s : ℝ} (hψ0 : lambertCapAngle w.1 t z₀ = 0) (hs : z₀ ≤ s) :
    gluedCapBranchFn z₀ c σ w t s = capBranchFn c σ w t s := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · rw [gluedCapBranchFn_of_le le_rfl]
    exact ext_fin2 (by simp only [capBranchFn_apply_zero, show 2 * z₀ - z₀ = z₀ by ring, hψ0]; ring)
      (by simp only [capBranchFn_apply_one]; ring)
  · simp only [gluedCapBranchFn, ite_eq_right_iff]; exact fun h ↦ absurd h (not_le.mpr hlt)

private lemma exists_cover_case4_glued {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : 0 < lambertCapRadius w.1) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hw : |w.1 2| < t) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℤ) (hk : k = 1 ∨ k = -1)
    (hψ_Ioo : ∀ z ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t),
      0 < lambertCapAngle w.1 t z ∧ lambertCapAngle w.1 t z < 1 / 2)
    (hψ_min : lambertCapAngle w.1 t (lambertZMin w.1 t) = 0)
    (hroots : {z ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t) |
      (lambertCapSecondDerivPoly w.1 t).IsRoot z}.ncard ≤ 2)
    {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t))
    (hz₂ : z₂ ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t)) (hz₁₂ : z₁ < z₂)
    (hlow_in : ∀ z ∈ Ioo (lambertZMin w.1 t) z₁,
      lambertAzimuth w + (-σ) * lambertCapAngle w.1 t z ∈ Ico (0 : ℝ) 1)
    (hhi_in : ∀ z ∈ Ioo z₂ (lambertZMax w.1 t),
      lambertAzimuth w + (-σ) * lambertCapAngle w.1 t z ∈ Ico (0 : ℝ) 1)
    (hmid_in : ∀ z ∈ Ioo z₁ z₂,
      (lambertAzimuth w + k) + (-σ) * lambertCapAngle w.1 t z ∈ Ico (0 : ℝ) 1)
    (hpos_in : ∀ z ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t),
      lambertAzimuth w + σ * lambertCapAngle w.1 t z ∈ Ico (0 : ℝ) 1)
    (hcov_wrap : ∀ p ∈ lambertSquare ∩ lambertMap ⁻¹' sphericalCapBoundary w t,
      (∃ z ∈ Icc (lambertZMin w.1 t) z₁, capBranchFn (lambertAzimuth w) (-σ) w t z = p) ∨
      (∃ z ∈ Icc z₁ z₂, capBranchFn (lambertAzimuth w + k) (-σ) w t z = p) ∨
      (∃ z ∈ Icc z₂ (lambertZMax w.1 t), capBranchFn (lambertAzimuth w) (-σ) w t z = p) ∨
      (∃ z ∈ Icc (lambertZMin w.1 t) (lambertZMax w.1 t),
        capBranchFn (lambertAzimuth w) σ w t z = p)) :
    CapCoverProp w t := by
  let zMin := lambertZMin w.1 t; let zMax := lambertZMax w.1 t; let α := lambertAzimuth w
  have ht : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, ht1⟩
  have ht' : t ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self ht
  have hnt : t ≠ 0 ∨ w.1 2 ≠ 0 := Or.inl ht0.ne'
  have hzlt := lambertZMin_lt_lambertZMax hr ht
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hnσ : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
  let β₀ := gluedCapBranchFn zMin α σ w t
  let β₁ := capBranchFn (α + k) (-σ) w t
  let β₂ := capBranchFn α (-σ) w t
  have hconv0 : Geometry.IsNConvexCurve 7 (2 * zMin - z₁) zMax β₀ := by
    have hL' : Geometry.IsNConvexCurve 3 (2 * zMin - z₁) zMin β₀ :=
      isNConvexCurve_congr (isNConvexCurve_capAffineBranch_reflect hr ht hnt (z₀ := zMin)
        (show 2 * zMin - z₁ < zMin by linarith [hz₁.1]) (by linarith) (by linarith [hz₁.2])
        (capSecondDeriv_ncard_mono hnt (by linarith) (by linarith [hz₁.2]) hroots)
        α (-σ) (neg_ne_zero.mpr hσ_ne)) fun s hs ↦ (gluedCapBranchFn_of_le hs.2).symm
    have hR : Geometry.IsNConvexCurve 3 zMin zMax β₀ :=
      isNConvexCurve_congr (capBranchFn_isNConvex hr ht hnt hzlt le_rfl le_rfl hroots α σ hσ_ne)
        fun s hs ↦ (gluedCapBranchFn_of_ge hψ_min hs.1).symm
    exact (hL'.append hR).mono_nat (by norm_num)
  have hconv1 : Geometry.IsNConvexCurve 7 z₁ z₂ β₁ :=
    (capBranchFn_isNConvex hr ht hnt hz₁₂ hz₁.1.le hz₂.2.le
      (capSecondDeriv_ncard_mono hnt hz₁.1.le hz₂.2.le hroots)
      (α + k) (-σ) (neg_ne_zero.mpr hσ_ne)).mono_nat (by norm_num)
  have hconv2 : Geometry.IsNConvexCurve 7 z₂ zMax β₂ :=
    (capBranchFn_isNConvex hr ht hnt hz₂.2 hz₂.1.le le_rfl
      (capSecondDeriv_ncard_mono hnt hz₂.1.le le_rfl hroots)
      α (-σ) (neg_ne_zero.mpr hσ_ne)).mono_nat (by norm_num)
  have hinj0 : InjOn β₀ (Ioo (2 * zMin - z₁) zMax) := fun s₁ hs₁ s₂ hs₂ heq ↦ by
    have hy : β₀ s₁ 1 = β₀ s₂ 1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) heq
    have hx : β₀ s₁ 0 = β₀ s₂ 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
    dsimp only [β₀] at hy hx
    rcases le_or_gt s₁ zMin with h1 | h1 <;> rcases le_or_gt s₂ zMin with h2 | h2
    · rw [gluedCapBranchFn_of_le h1, gluedCapBranchFn_of_le h2, capBranchFn_apply_one,
        capBranchFn_apply_one] at hy; linarith
    · rw [gluedCapBranchFn_of_le h1, gluedCapBranchFn_of_ge hψ_min h2.le] at hx hy
      simp only [capBranchFn_apply_one, capBranchFn_apply_zero] at hy hx
      have hzeq : 2 * zMin - s₁ = s₂ := by linarith
      rw [hzeq] at hx; rcases hσ with rfl | rfl <;> linarith [(hψ_Ioo s₂ ⟨h2, hs₂.2⟩).1]
    · rw [gluedCapBranchFn_of_ge hψ_min h1.le, gluedCapBranchFn_of_le h2] at hx hy
      simp only [capBranchFn_apply_one, capBranchFn_apply_zero] at hy hx
      have hzeq : s₁ = 2 * zMin - s₂ := by linarith
      rw [← hzeq] at hx; rcases hσ with rfl | rfl <;> linarith [(hψ_Ioo s₁ ⟨h1, hs₁.2⟩).1]
    · rw [gluedCapBranchFn_of_ge hψ_min h1.le, gluedCapBranchFn_of_ge hψ_min h2.le,
        capBranchFn_apply_one, capBranchFn_apply_one] at hy; linarith
  have hsub0 : β₀ '' Ioo (2 * zMin - z₁) zMax ⊆
      lambertSquare ∩ lambertMap ⁻¹' sphericalCapBoundary w t := by
    rintro _ ⟨s, hs, rfl⟩; dsimp only [β₀]
    rcases lt_trichotomy s zMin with hlt | rfl | hgt
    · rw [gluedCapBranchFn_of_le hlt.le]
      have hz : 2 * zMin - s ∈ Ioo zMin z₁ := ⟨by linarith, by linarith [hs.1]⟩
      exact capBranchFn_mem_preimage_of_Ioo hr ht le_rfl hz₁.2.le hnσ 0 (by push_cast; ring)
        hlow_in ⟨2 * zMin - s, hz, rfl⟩
    · rw [gluedCapBranchFn_of_ge hψ_min le_rfl]
      have hz1 : zMin ∈ Ioo (-1 : ℝ) 1 :=
        ⟨(neg_one_lt_lambertZMin_iff ht).mpr (fun heq ↦ by have := abs_lt.mp hw; linarith),
          hzlt.trans_le (lambertZMax_le_one w ht')⟩
      exact capBranchFn_mem_preimage hr ht hσ 0 (by push_cast; ring) (left_mem_Icc.mpr hzlt.le)
        hz1 (by rw [hψ_min, mul_zero, add_zero]; exact lambertAzimuth_mem_Ico w)
    · rw [gluedCapBranchFn_of_ge hψ_min hgt.le]
      exact capBranchFn_mem_preimage_of_Ioo hr ht le_rfl le_rfl hσ 0 (by push_cast; ring)
        hpos_in ⟨s, ⟨hgt, hs.2⟩, rfl⟩
  have hdisj_glued {c u v : ℝ} (hu : z₁ ≤ u)
      (hxne : ∀ s ∈ Ioo zMin zMax, α + σ * lambertCapAngle w.1 t s ≠
        c + (-σ) * lambertCapAngle w.1 t s) :
      Disjoint (β₀ '' Ioo (2 * zMin - z₁) zMax) (capBranchFn c (-σ) w t '' Ioo u v) := by
    rw [Set.disjoint_left]; rintro _ ⟨s, hs, rfl⟩ ⟨z, hz, heq⟩
    have hy : β₀ s 1 = capBranchFn c (-σ) w t z 1 :=
      congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) heq.symm
    have hx : β₀ s 0 = capBranchFn c (-σ) w t z 0 :=
      congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq.symm
    dsimp only [β₀] at hy hx
    rcases le_or_gt s zMin with hle | hgt
    · rw [gluedCapBranchFn_of_le hle, capBranchFn_apply_one, capBranchFn_apply_one] at hy
      linarith [hs.1, hz.1, hu]
    · rw [gluedCapBranchFn_of_ge hψ_min hgt.le] at hy hx
      simp only [capBranchFn_apply_one, capBranchFn_apply_zero] at hy hx
      have hsz : s = z := by linarith
      subst hsz; exact hxne s ⟨hgt, hs.2⟩ hx
  have hdisj01 := hdisj_glued le_rfl (c := α + k) (v := z₂) fun s hs h ↦ by
    have hψz := hψ_Ioo s hs
    rcases hσ with rfl | rfl <;> rcases hk with rfl | rfl <;> push_cast at h <;> linarith
  have hdisj02 := hdisj_glued hz₁₂.le (c := α) (v := zMax) fun s hs h ↦ by
    rcases hσ with rfl | rfl <;> linarith [(hψ_Ioo s hs).1]
  have hdisj12 : Disjoint (β₁ '' Ioo z₁ z₂) (β₂ '' Ioo z₂ zMax) :=
    capBranchFn_disjoint_of_disjoint (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1])
  refine exists_cover_finish 3 le_rfl ![2 * zMin - z₁, z₁, z₂] ![zMax, z₂, zMax] ![β₀, β₁, β₂]
    ∅ finite_empty (by simp) (forall_fin3 hconv0 hconv1 hconv2)
    (forall_fin3 hinj0 (capBranchFn_injOn _ _ _ _ _) (capBranchFn_injOn _ _ _ _ _))
    (forall_fin3 hsub0
      (capBranchFn_mem_preimage_of_Ioo hr ht hz₁.1.le hz₂.2.le hnσ k rfl hmid_in)
      (capBranchFn_mem_preimage_of_Ioo hr ht hz₂.1.le le_rfl hnσ 0 (by push_cast; ring) hhi_in))
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      exacts [absurd rfl hij, hdisj01, hdisj02, hdisj01.symm, absurd rfl hij, hdisj12,
        hdisj02.symm, hdisj12.symm, absurd rfl hij]) fun p hp ↦ ?_
  rcases hcov_wrap p hp with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
  · refine Or.inl (mem_iUnion.mpr ⟨0, 2 * zMin - z,
      ⟨by simp; linarith [hz.2], by simp; linarith [hz.1, hzlt]⟩, ?_⟩)
    dsimp only [Matrix.cons_val_zero, β₀]
    rw [gluedCapBranchFn_of_le (by linarith [hz.1]), show 2 * zMin - (2 * zMin - z) = z by ring]
  · exact Or.inl (mem_iUnion.mpr ⟨1, z, hz, rfl⟩)
  · exact Or.inl (mem_iUnion.mpr ⟨2, z, hz, rfl⟩)
  · exact Or.inl (mem_iUnion.mpr ⟨0, z, ⟨by simp; linarith [hz.1, hz₁.1], hz.2⟩,
      gluedCapBranchFn_of_ge hψ_min hz.1⟩)

private lemma exists_cover_case4 {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : 0 < lambertCapRadius w.1) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hw : |w.1 2| < t) :
    CapCoverProp w t := by
  let zMin := lambertZMin w.1 t; let zMax := lambertZMax w.1 t
  let z_c : ℝ := w.1 2 / t; let α := lambertAzimuth w; let ψ := lambertCapAngle w.1 t
  have ht : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, ht1⟩
  have hnt : t ≠ 0 ∨ w.1 2 ≠ 0 := Or.inl ht0.ne'
  have hroots2 : {z ∈ Ioo zMin zMax | (lambertCapSecondDerivPoly w.1 t).IsRoot z}.ncard ≤ 2 :=
    lambertCapSecondDerivPoly_ncard_roots_Ioo_le_two hr ht (by rwa [abs_of_pos ht0])
  have hroots6 : {z ∈ Ioo zMin zMax | (lambertCapSecondDerivPoly w.1 t).IsRoot z}.ncard ≤ 6 :=
    hroots2.trans (by norm_num)
  have hzc : z_c ∈ Ioo zMin zMax := (criticalPoint_mem_Ioo_iff ht ht0.ne').mpr (by
    rwa [abs_of_pos ht0])
  have h1mt : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hrad_gt : |w.1 2| * Real.sqrt (1 - t ^ 2) < t * lambertCapRadius w.1 := by
    have hsq : (|w.1 2| * Real.sqrt (1 - t ^ 2)) ^ 2 < (t * lambertCapRadius w.1) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by nlinarith), lambertCapRadius_sq w]
      have : w.1 2 ^ 2 < t ^ 2 := by nlinarith [sq_abs (w.1 2), abs_nonneg (w.1 2)]
      nlinarith
    nlinarith [mul_nonneg (abs_nonneg (w.1 2)) h1mt.le, mul_pos ht0 hr]
  have hψ_min : ψ zMin = 0 := capAngle_zMin_eq_zero hr ht
    (by nlinarith [neg_abs_le (w.1 2), h1mt, hrad_gt])
  have hψ_max : ψ zMax = 0 := capAngle_zMax_eq_zero hr ht
    (by nlinarith [le_abs_self (w.1 2), h1mt, hrad_gt])
  have hmono : StrictMonoOn ψ (Icc zMin z_c) :=
    strictMonoOn_capAngle_of_pos hr ht le_rfl hzc.2.le fun z hz ↦ by
      linarith [(lt_div_iff₀ ht0).mp hz.2]
  have hanti : StrictAntiOn ψ (Icc z_c zMax) :=
    strictAntiOn_capAngle_of_neg hr ht hzc.1.le le_rfl fun z hz ↦ by
      linarith [(div_lt_iff₀ ht0).mp hz.1]
  have hψ_le_c : ∀ z ∈ Icc zMin zMax, ψ z ≤ ψ z_c := fun z hz ↦ (le_total z z_c).elim
    (fun hle ↦ hmono.monotoneOn ⟨hz.1, hle⟩ ⟨hzc.1.le, le_rfl⟩ hle)
    (fun hge ↦ hanti.antitoneOn ⟨le_rfl, hzc.2.le⟩ ⟨hge, hz.2⟩ hge)
  have hψ_lt_c : ∀ z ∈ Icc zMin zMax, z ≠ z_c → ψ z < ψ z_c := fun z hz hne ↦
    (lt_or_gt_of_ne hne).elim
      (fun hlt ↦ hmono ⟨hz.1, hlt.le⟩ ⟨hzc.1.le, le_rfl⟩ hlt)
      (fun hgt ↦ hanti ⟨le_rfl, hzc.2.le⟩ ⟨hgt.le, hz.2⟩ hgt)
  have hψc_le : ψ z_c ≤ 1 / 4 := lambertCapAngle_criticalPoint_le_quarter ht hw
  have hψ_Ioo : ∀ z ∈ Ioo zMin zMax, 0 < ψ z ∧ ψ z < 1 / 2 := fun z hz ↦
    ⟨(le_total z z_c).elim
      (fun hle ↦ hψ_min ▸ hmono (left_mem_Icc.mpr hzc.1.le) ⟨hz.1.le, hle⟩ hz.1)
      (fun hge ↦ hψ_max ▸ hanti ⟨hge, hz.2.le⟩ (right_mem_Icc.mpr hzc.2.le) hz.2),
      lt_of_le_of_lt (hψ_le_c z (Ioo_subset_Icc_self hz)) (by linarith)⟩
  have hα_mem := lambertAzimuth_mem_Ico w
  have hcont := continuousOn_lambertCapAngle hr ht
  have hroots_two (c : ℝ) (hc0 : 0 < c) (hc_lt : c < ψ z_c) :
      ∃ z₁ z₂, z₁ ∈ Ioo zMin z_c ∧ z₂ ∈ Ioo z_c zMax ∧ ψ z₁ = c ∧ ψ z₂ = c := by
    obtain ⟨z₁, hz₁_m, hψ₁⟩ := intermediate_value_Icc hzc.1.le
      (hcont.mono (Icc_subset_Icc le_rfl hzc.2.le))
      (show c ∈ Icc (ψ zMin) (ψ z_c) from ⟨by linarith [hψ_min], hc_lt.le⟩)
    obtain ⟨z₂, hz₂_m, hψ₂⟩ := intermediate_value_Icc' hzc.2.le
      (hcont.mono (Icc_subset_Icc hzc.1.le le_rfl))
      (show c ∈ Icc (ψ zMax) (ψ z_c) from ⟨by linarith [hψ_max], hc_lt.le⟩)
    have hψ₁' : ψ z₁ = c := hψ₁; have hψ₂' : ψ z₂ = c := hψ₂
    exact ⟨z₁, z₂,
      ⟨lt_of_le_of_ne hz₁_m.1 (fun h ↦ by linarith [h ▸ hψ_min, hψ₁']),
       lt_of_le_of_ne hz₁_m.2 (fun h ↦ by linarith [h ▸ hψ₁'])⟩,
      ⟨lt_of_le_of_ne hz₂_m.1 (fun h ↦ by linarith [h ▸ hψ₂']),
       lt_of_le_of_ne hz₂_m.2 (fun h ↦ by linarith [h ▸ hψ_max, hψ₂'])⟩, hψ₁', hψ₂'⟩
  by_cases hα0 : α = 0
  · exact exists_cover_alpha_zero hr ht hnt hroots6 hψ_Ioo hα0
  · have hα_pos : 0 < α := lt_of_le_of_ne hα_mem.1 (Ne.symm hα0)
    by_cases hα_lt : α < ψ z_c
    · obtain ⟨z₁, z₂, hz₁, hz₂, hψ₁, hψ₂⟩ := hroots_two α hα_pos hα_lt
      have hz₁_m := Ioo_subset_Icc_self hz₁; have hz₂_m := Ioo_subset_Icc_self hz₂
      have hlo : ∀ z ∈ Icc zMin z₁, ψ z ≤ α := fun z hz ↦
        hψ₁ ▸ hmono.monotoneOn ⟨hz.1, hz.2.trans hz₁.2.le⟩ hz₁_m hz.2
      have hhi : ∀ z ∈ Icc z₂ zMax, ψ z ≤ α := fun z hz ↦
        hψ₂ ▸ hanti.antitoneOn hz₂_m ⟨hz₂.1.le.trans hz.1, hz.2⟩ hz.1
      have hmid_gt : ∀ z ∈ Ioo z₁ z₂, α < ψ z := fun z hz ↦ by
        rcases lt_trichotomy z z_c with hlt | rfl | hgt
        · exact hψ₁ ▸ hmono hz₁_m ⟨hz₁.1.le.trans hz.1.le, hlt.le⟩ hz.1
        · exact hα_lt
        · exact hψ₂ ▸ hanti ⟨hgt.le, hz.2.le.trans hz₂.2.le⟩ hz₂_m hz.2
      refine exists_cover_case4_glued hr ht0 ht1 hw (Or.inl rfl) 1 (Or.inl rfl) hψ_Ioo hψ_min
        hroots2 ⟨hz₁.1, hz₁.2.trans hzc.2⟩ ⟨hzc.1.trans hz₂.1, hz₂.2⟩ (hz₁.2.trans hz₂.1)
        (fun z hz ↦ ⟨by linarith [hlo z (Ioo_subset_Icc_self hz)],
          by linarith [hα_lt, hψc_le, (hψ_Ioo z ⟨hz.1, hz.2.trans (hz₁.2.trans hzc.2)⟩).1]⟩)
        (fun z hz ↦ ⟨by linarith [hhi z (Ioo_subset_Icc_self hz)],
          by linarith [hα_lt, hψc_le, (hψ_Ioo z ⟨(hzc.1.trans hz₂.1).trans hz.1, hz.2⟩).1]⟩)
        (fun z hz ↦ ⟨by push_cast; linarith [hα_mem.1, hψ_le_c z ⟨hz₁.1.le.trans hz.1.le,
            hz.2.le.trans hz₂.2.le⟩, hψc_le], by push_cast; linarith [hmid_gt z hz]⟩)
        (fun z hz ↦ ⟨by linarith [hα_mem.1, (hψ_Ioo z hz).1],
          by linarith [hα_lt, hψc_le, hψ_le_c z (Ioo_subset_Icc_self hz)]⟩) fun p hp ↦ ?_
      rw [mem_preimage_sphericalCapBoundary_iff_of_radius_pos hr ht] at hp
      rcases hp with ⟨_, _, hz_mem, hp0 | hp0⟩
      · have hψ1 := lambertCapAngle_mem_Icc w.1 t (1 - 2 * p 1)
        exact Or.inr (Or.inr (Or.inr ⟨1 - 2 * p 1, hz_mem, capBranchFn_eq_of_fract_eq hp0
          (by linarith [hα_mem.1, hψ1.1]) (by linarith [hα_lt, hψc_le, hψ_le_c _ hz_mem])
          0 (by push_cast; ring)⟩))
      · have hψ1 := lambertCapAngle_mem_Icc w.1 t (1 - 2 * p 1)
        by_cases h1 : 1 - 2 * p 1 ≤ z₁
        · exact Or.inl ⟨1 - 2 * p 1, ⟨hz_mem.1, h1⟩, capBranchFn_eq_of_fract_eq hp0
            (by linarith [hlo _ ⟨hz_mem.1, h1⟩]) (by linarith [hα_lt, hψc_le, hψ1.1])
            0 (by push_cast; ring)⟩
        · by_cases h2 : z₂ ≤ 1 - 2 * p 1
          · exact Or.inr (Or.inr (Or.inl ⟨1 - 2 * p 1, ⟨h2, hz_mem.2⟩,
              capBranchFn_eq_of_fract_eq hp0 (by linarith [hhi _ ⟨h2, hz_mem.2⟩])
                (by linarith [hα_lt, hψc_le, hψ1.1]) 0 (by push_cast; ring)⟩))
          · push Not at h1 h2
            exact Or.inr (Or.inl ⟨1 - 2 * p 1, ⟨h1.le, h2.le⟩, capBranchFn_eq_of_fract_eq hp0
              (by push_cast; linarith [hα_mem.1, hψ1.2])
              (by push_cast; linarith [hmid_gt _ ⟨h1, h2⟩]) (-1) (by push_cast; ring)⟩)
    · push Not at hα_lt
      by_cases hsum_lt : α + ψ z_c < 1
      · exact exists_cover_no_wrap hr ht hnt hroots6 hψ_Ioo
          (fun z hz ↦ (hψ_le_c z hz).trans hα_lt)
          (fun z hz ↦ by linarith [hψ_le_c z hz, hsum_lt])
      · push Not at hsum_lt
        rcases eq_or_lt_of_le hsum_lt with hsum_eq | hsum_gt
        · let q_c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, (1 - z_c) / 2]
          refine exists_cover_three_branches hr ht hnt hroots6 (Or.inr rfl) (Or.inl rfl)
            (by norm_num) 0 α (by push_cast; ring) (by norm_num) hψ_Ioo hzc.1 hzc.2
            (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1])
            (Icc_subset_Icc_right hzc.2.le) (Icc_subset_Icc_left hzc.1.le)
            {q_c} (finite_singleton _) (by simp)
            (fun z hz ↦ ⟨by linarith [hψ_le_c z (Ioo_subset_Icc_self hz), hα_lt],
              by linarith [hα_mem.2, (hψ_Ioo z hz).1]⟩)
            (fun z hz ↦ ⟨by linarith [hα_mem.1, (hψ_Ioo z ⟨hz.1, hz.2.trans hzc.2⟩).1],
              by linarith [hψ_lt_c z ⟨hz.1.le, hz.2.le.trans hzc.2.le⟩ hz.2.ne, hsum_eq]⟩)
            (fun z hz ↦ ⟨by linarith [hα_mem.1, (hψ_Ioo z ⟨hzc.1.trans hz.1, hz.2⟩).1],
              by linarith [hψ_lt_c z ⟨hzc.1.le.trans hz.1.le, hz.2.le⟩ hz.1.ne', hsum_eq]⟩)
            fun p hp ↦ ?_
          rw [mem_preimage_sphericalCapBoundary_iff_of_radius_pos hr ht] at hp
          rcases hp with ⟨_, _, hz_mem, hp0 | hp0⟩
          · rcases eq_or_ne (1 - 2 * p 1) z_c with heq | hne
            · refine Or.inr (Or.inr (Or.inr (mem_singleton_iff.mpr (ext_fin2 ?_ ?_))))
              · change p 0 = 0
                rw [hp0, heq, show lambertAzimuth w + ψ z_c = 1 from hsum_eq.symm, Int.fract_one]
              · change p 1 = (1 - z_c) / 2; linarith
            · have hlt1 : α + ψ (1 - 2 * p 1) < 1 := by linarith [hψ_lt_c _ hz_mem hne, hsum_eq]
              have hψ1 := lambertCapAngle_mem_Icc w.1 t (1 - 2 * p 1)
              rcases le_total (1 - 2 * p 1) z_c with hle | hge
              · exact Or.inr (Or.inl ⟨1 - 2 * p 1, ⟨hz_mem.1, hle⟩,
                  capBranchFn_eq_of_fract_eq hp0 (by linarith [hα_mem.1, hψ1.1])
                    (by linarith) 0 (by push_cast; ring)⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨1 - 2 * p 1, ⟨hge, hz_mem.2⟩,
                  capBranchFn_eq_of_fract_eq hp0 (by linarith [hα_mem.1, hψ1.1])
                    (by linarith) 0 (by push_cast; ring)⟩))
          · have hψ1 := lambertCapAngle_mem_Icc w.1 t (1 - 2 * p 1)
            exact Or.inl ⟨1 - 2 * p 1, hz_mem, capBranchFn_eq_of_fract_eq hp0
              (by linarith [hψ_le_c _ hz_mem, hα_lt]) (by linarith [hα_mem.2, hψ1.1])
              0 (by push_cast; ring)⟩
        · obtain ⟨z₁, z₂, hz₁, hz₂, hψ₁, hψ₂⟩ :=
            hroots_two (1 - α) (by linarith [hα_mem.2]) (by linarith)
          have hz₁_m := Ioo_subset_Icc_self hz₁; have hz₂_m := Ioo_subset_Icc_self hz₂
          have hlo : ∀ z ∈ Ioo zMin z₁, ψ z < 1 - α := fun z hz ↦
            hψ₁ ▸ hmono ⟨hz.1.le, hz.2.le.trans hz₁.2.le⟩ hz₁_m hz.2
          have hhi : ∀ z ∈ Ioo z₂ zMax, ψ z < 1 - α := fun z hz ↦
            hψ₂ ▸ hanti hz₂_m ⟨hz₂.1.le.trans hz.1.le, hz.2.le⟩ hz.1
          have hmid_ge : ∀ z ∈ Icc z₁ z₂, 1 - α ≤ ψ z := fun z hz ↦ (le_total z z_c).elim
            (fun hle ↦ hψ₁ ▸ hmono.monotoneOn hz₁_m ⟨hz₁.1.le.trans hz.1, hle⟩ hz.1)
            (fun hge ↦ hψ₂ ▸ hanti.antitoneOn ⟨hge, hz.2.trans hz₂.2.le⟩ hz₂_m hz.2)
          refine exists_cover_case4_glued hr ht0 ht1 hw (Or.inr rfl) (-1) (Or.inr rfl) hψ_Ioo
            hψ_min hroots2 ⟨hz₁.1, hz₁.2.trans hzc.2⟩ ⟨hzc.1.trans hz₂.1, hz₂.2⟩ (hz₁.2.trans hz₂.1)
            (fun z hz ↦ ⟨by linarith [hα_mem.1,
                (hψ_Ioo z ⟨hz.1, hz.2.trans (hz₁.2.trans hzc.2)⟩).1], by linarith [hlo z hz]⟩)
            (fun z hz ↦ ⟨by linarith [hα_mem.1,
                (hψ_Ioo z ⟨(hzc.1.trans hz₂.1).trans hz.1, hz.2⟩).1], by linarith [hhi z hz]⟩)
            (fun z hz ↦ ⟨by push_cast; linarith [hmid_ge z (Ioo_subset_Icc_self hz)],
              by push_cast; linarith [hα_mem.2, hψ_le_c z ⟨hz₁.1.le.trans hz.1.le,
                hz.2.le.trans hz₂.2.le⟩, hψc_le]⟩)
            (fun z hz ↦ ⟨by linarith [hψ_le_c z (Ioo_subset_Icc_self hz), hα_lt],
              by linarith [hα_mem.2, (hψ_Ioo z hz).1]⟩) fun p hp ↦ ?_
          rw [mem_preimage_sphericalCapBoundary_iff_of_radius_pos hr ht] at hp
          rcases hp with ⟨_, _, hz_mem, hp0 | hp0⟩
          · have hψ1 := lambertCapAngle_mem_Icc w.1 t (1 - 2 * p 1)
            by_cases h1 : 1 - 2 * p 1 < z₁
            · have hlt1 : ψ (1 - 2 * p 1) < 1 - α :=
                hψ₁ ▸ hmono ⟨hz_mem.1, h1.le.trans hz₁.2.le⟩ hz₁_m h1
              exact Or.inl ⟨1 - 2 * p 1, ⟨hz_mem.1, h1.le⟩, capBranchFn_eq_of_fract_eq hp0
                (by linarith [hα_mem.1, hψ1.1]) (by linarith) 0 (by push_cast; ring)⟩
            · by_cases h2 : z₂ < 1 - 2 * p 1
              · have hlt1 : ψ (1 - 2 * p 1) < 1 - α :=
                  hψ₂ ▸ hanti hz₂_m ⟨hz₂.1.le.trans h2.le, hz_mem.2⟩ h2
                exact Or.inr (Or.inr (Or.inl ⟨1 - 2 * p 1, ⟨h2.le, hz_mem.2⟩,
                  capBranchFn_eq_of_fract_eq hp0 (by linarith [hα_mem.1, hψ1.1])
                    (by linarith) 0 (by push_cast; ring)⟩))
              · push Not at h1 h2
                exact Or.inr (Or.inl ⟨1 - 2 * p 1, ⟨h1, h2⟩, capBranchFn_eq_of_fract_eq hp0
                  (by push_cast; linarith [hmid_ge _ ⟨h1, h2⟩])
                  (by push_cast; linarith [hα_mem.2, hψ1.2]) 1 (by push_cast; ring)⟩)
          · have hψ1 := lambertCapAngle_mem_Icc w.1 t (1 - 2 * p 1)
            exact Or.inr (Or.inr (Or.inr ⟨1 - 2 * p 1, hz_mem, capBranchFn_eq_of_fract_eq hp0
              (by linarith [hψ_le_c _ hz_mem, hα_lt]) (by linarith [hα_mem.2, hψ1.1])
              0 (by push_cast; ring)⟩))

private lemma exists_cover_nonneg {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : CapCoverProp w t := by
  have ht : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, ht1⟩
  rcases eq_or_lt_of_le (lambertCapRadius_nonneg w.1) with hr0 | hr
  · exact exists_cover_radius_zero hr0.symm ht
  · by_cases hboth : t = 0 ∧ w.1 2 = 0
    · exact hboth.1 ▸ exists_cover_zero_zero hr hboth.2
    · have hnt : t ≠ 0 ∨ w.1 2 ≠ 0 := by tauto
      rcases le_or_gt t |w.1 2| with hw | hw
      · exact exists_cover_case3 hr ht0 ht1 hw hnt
      · exact exists_cover_case4 hr (lt_of_le_of_lt (abs_nonneg _) hw) ht1 hw

/-- For every unit vector `w ∈ S²` and threshold `t ∈ (-1, 1)`, the Lambert preimage of the
spherical cap boundary `∂C(w, t)` is covered—up to at most one isolated meridian-tangency point—by
at most `3` pairwise interior-disjoint `7`-convex curves whose total `Q⁻¹`-transformed curve length
is bounded by the `1`-dimensional Hausdorff measure of the `Q⁻¹`-transformed preimage for every
invertible `2 × 2` matrix `Q`. -/
theorem exists_isNConvexCurve_cover_preimage_sphericalCapBoundary
    (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    ∃ (k : ℕ), k ≤ 3 ∧ ∃ (a b : Fin k → ℝ)
      (β : Fin k → ℝ → EuclideanSpace ℝ (Fin 2))
      (F : Set (EuclideanSpace ℝ (Fin 2))),
      F.Finite ∧ F.ncard ≤ 1 ∧
      (∀ j : Fin k, Geometry.IsNConvexCurve 7 (a j) (b j) (β j)) ∧
      (∀ j : Fin k, InjOn (β j) (Ioo (a j) (b j))) ∧
      (∀ j : Fin k, β j '' Ioo (a j) (b j) ⊆
        lambertSquare ∩ lambertMap ⁻¹' sphericalCapBoundary w t) ∧
      (Pairwise fun i j ↦ Disjoint (β i '' Ioo (a i) (b i)) (β j '' Ioo (a j) (b j))) ∧
      lambertSquare ∩ lambertMap ⁻¹' sphericalCapBoundary w t ⊆
        (⋃ j : Fin k, β j '' Icc (a j) (b j)) ∪ F ∧
      (∀ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.det ≠ 0 →
        ∑ j : Fin k, curveLength ((Icc (a j) (b j)).domRestrict
          (fun s ↦ Matrix.toEuclideanLin Q⁻¹ (β j s))) ≤
          (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2)))
            (Matrix.toEuclideanLin Q⁻¹ ''
              (lambertSquare ∩ lambertMap ⁻¹' sphericalCapBoundary w t))) := by
  rcases le_or_gt 0 t with ht0 | ht0
  · exact exists_cover_nonneg ht0 ht.2
  · have hneg : CapCoverProp (-w) (-t) := exists_cover_nonneg (by linarith) (by linarith [ht.1])
    simpa only [CapCoverProp, sphericalCapBoundary_neg_neg] using hneg

/-- Concrete `7`-convex cover witness for the equator `∂C(northPole, 0)`: a single horizontal
`1`-convex (hence `7`-convex) segment covers the Lambert preimage with `F = ∅` and identity-matrix
length bound `≤ 1`. -/
theorem lambertNorthPole_zero_convexCover_witness :
    ∃ (a b : Fin 1 → ℝ) (β : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ j : Fin 1, Geometry.IsNConvexCurve 7 (a j) (b j) (β j)) ∧
      (∀ j : Fin 1, InjOn (β j) (Ioo (a j) (b j))) ∧
      lambertSquare ∩ lambertMap ⁻¹' sphericalCapBoundary lambertNorthPole 0 ⊆
        ⋃ j : Fin 1, β j '' Icc (a j) (b j) ∧
      ∑ j : Fin 1, curveLength ((Icc (a j) (b j)).domRestrict (β j)) = 1 := by
  let γ := lambertHorizontalBranch lambertNorthPole.1 0
  have hr : lambertCapRadius lambertNorthPole.1 = 0 := by
    simp [lambertCapRadius_def, lambertNorthPole_def]
  refine ⟨![0], ![1], ![γ], forall_fin1 ?_, forall_fin1 ?_, ?_, ?_⟩
  · rw [show γ = fun s ↦ WithLp.toLp 2 ![s, (1 - 0 / lambertNorthPole.1 2) / 2] from
      funext (lambertHorizontalBranch_def lambertNorthPole.1 0)]
    exact (isNConvexCurve_one_horizontal 0 1 _ (by norm_num)).mono_nat (by norm_num)
  · intro s₁ _ s₂ _ h
    simpa only [Matrix.cons_val_zero, γ, lambertHorizontalBranch_apply_zero] using
      congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
  · rw [preimage_sphericalCapBoundary_of_radius_zero hr (by norm_num)]
    exact (Set.image_mono Ico_subset_Icc_self).trans (subset_iUnion_of_subset 0 Subset.rfl)
  · rw [Fin.sum_univ_one]; exact curveLength_lambertHorizontalBranch lambertNorthPole.1 0

/-- Concrete `7`-convex cover witness for the meridian great circle `∂C((1, 0, 0), 0)`: the
existential `7`-convex cover theorem holds non-vacuously with `k ≤ 3` and total identity-matrix
length bounded by `3`. -/
theorem east_zero_convexCover_witness :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨WithLp.toLp 2 ![1, 0, 0], by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]⟩
    ∃ (k : ℕ), k ≤ 3 ∧ ∃ (a b : Fin k → ℝ)
      (β : Fin k → ℝ → EuclideanSpace ℝ (Fin 2))
      (F : Set (EuclideanSpace ℝ (Fin 2))),
      F.Finite ∧ F.ncard ≤ 1 ∧
      (∀ j : Fin k, Geometry.IsNConvexCurve 7 (a j) (b j) (β j)) ∧
      lambertSquare ∩ lambertMap ⁻¹' sphericalCapBoundary e₀ 0 ⊆
        (⋃ j : Fin k, β j '' Icc (a j) (b j)) ∪ F ∧
      ∑ j : Fin k, curveLength ((Icc (a j) (b j)).domRestrict (β j)) ≤ ENNReal.ofReal 3 := by
  intro e₀
  obtain ⟨k, hk, a, b, β, F, hF_fin, hF_card, hconv, _, _, _, hcov, hlen⟩ :=
    exists_isNConvexCurve_cover_preimage_sphericalCapBoundary e₀
      (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1)
  refine ⟨k, hk, a, b, β, F, hF_fin, hF_card, hconv, hcov, ?_⟩
  have h1 := hlen (1 : Matrix (Fin 2) (Fin 2) ℝ) (by simp)
  have hinv1 : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 := by
    simpa only [one_mul] using Matrix.mul_nonsing_inv (1 : Matrix (Fin 2) (Fin 2) ℝ) (by simp)
  have hlin : ∀ p : EuclideanSpace ℝ (Fin 2),
      Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ p = p := fun p ↦ by
    rw [hinv1]; ext i; simp
  simp only [hlin, Set.image_id'] at h1
  exact h1.trans (euclideanHausdorffMeasure_preimage_sphericalCapBoundary_le_three e₀ 0)

end Geometry.Sphere
