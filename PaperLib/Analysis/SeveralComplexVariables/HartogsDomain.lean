module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.FiniteTypeDomain
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Convex.Integral
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Forelli–Rudin Hartogs Domains and Fiber Geometry

Polymorphic (`WithLp 2 (E × F)`) and Euclidean (`EuclideanSpace ℂ (Fin (n + k))`) geometry of
Forelli–Rudin Hartogs domains $\Omega_r = \{(z, w) : r(z) + \|w\|^2 < 0\}$: lift maps, isometric
splitting and fiber rotations, exact Fréchet derivative norm identity, frontier characterization,
boundary-distance comparability, permanence of convexity, plurisubharmonicity, pseudoconvexity,
and real-analytic boundary, holomorphic circular fiber invariance, and sharpness counterexamples.
-/

@[expose] public section

open Bornology Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace Complex

/-! ### Polymorphic `WithLp 2 (E × F)` Hartogs Lift -/

section PolymorphicLift
variable {E F : Type*} [SeminormedAddCommGroup F]

/-- The **Forelli–Rudin Hartogs lift** `(z, w) ↦ r z + ‖w‖ ^ 2` on `WithLp 2 (E × F)`. -/
def hartogsLiftFun (r : E → ℝ) (zw : WithLp 2 (E × F)) : ℝ := r zw.fst + ‖zw.snd‖ ^ 2
theorem hartogsLiftFun_def (r : E → ℝ) (zw : WithLp 2 (E × F)) :
    hartogsLiftFun r zw = r zw.fst + ‖zw.snd‖ ^ 2 := rfl
@[simp, grind =] theorem hartogsLiftFun_apply (r : E → ℝ) (zw : WithLp 2 (E × F)) :
    hartogsLiftFun r zw = r zw.fst + ‖zw.snd‖ ^ 2 := rfl
theorem hartogsLiftFun_toLp (r : E → ℝ) (z : E) (w : F) :
    hartogsLiftFun r (WithLp.toLp 2 (z, w)) = r z + ‖w‖ ^ 2 := rfl

variable (F)

/-- The **Forelli–Rudin Hartogs domain** `{zw | r zw.fst + ‖zw.snd‖ ^ 2 < 0}` on
`WithLp 2 (E × F)`. -/
def hartogsDomain (r : E → ℝ) : Set (WithLp 2 (E × F)) := {zw | hartogsLiftFun r zw < 0}
theorem hartogsDomain_def (r : E → ℝ) : hartogsDomain F r = {zw | hartogsLiftFun r zw < 0} := rfl
@[simp, grind =] theorem mem_hartogsDomain_iff {r : E → ℝ} {zw : WithLp 2 (E × F)} :
    zw ∈ hartogsDomain F r ↔ hartogsLiftFun r zw < 0 := Iff.rfl

end PolymorphicLift

section PolymorphicMaps
variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The canonical `ℂ`-linear isometric zero-section embedding `z ↦ (z, 0)`. -/
noncomputable def hartogsZeroSlice : E →ₗᵢ[ℂ] WithLp 2 (E × F) where
  toFun z := WithLp.toLp 2 (z, (0 : F))
  map_add' _ _ := WithLp.ofLp_injective 2 (Prod.ext rfl (add_zero 0).symm)
  map_smul' _ _ := WithLp.ofLp_injective 2 (Prod.ext rfl (smul_zero _).symm)
  norm_map' z := WithLp.norm_toLp_fst 2 E F z

theorem hartogsZeroSlice_def (z : E) : hartogsZeroSlice E F z = WithLp.toLp 2 (z, (0 : F)) := rfl
@[simp, grind =] theorem hartogsZeroSlice_fst (z : E) : (hartogsZeroSlice E F z).fst = z := rfl
@[simp, grind =] theorem hartogsZeroSlice_snd (z : E) : (hartogsZeroSlice E F z).snd = 0 := rfl
theorem hartogsLiftFun_hartogsZeroSlice (r : E → ℝ) (z : E) :
    hartogsLiftFun r (hartogsZeroSlice E F z) = r z := by simp
theorem hartogsZeroSlice_mem_hartogsDomain_iff (r : E → ℝ) (z : E) :
    hartogsZeroSlice E F z ∈ hartogsDomain F r ↔ r z < 0 := by simp

/-- The canonical continuous `ℂ`-linear base projection `(z, w) ↦ z` on `WithLp 2 (E × F)`. -/
noncomputable def hartogsBaseProj : WithLp 2 (E × F) →L[ℂ] E := WithLp.fstL 2 ℂ E F
@[simp, grind =] theorem hartogsBaseProj_apply (zw : WithLp 2 (E × F)) :
    hartogsBaseProj E F zw = zw.fst := rfl
theorem hartogsBaseProj_hartogsZeroSlice (z : E) :
    hartogsBaseProj E F (hartogsZeroSlice E F z) = z := rfl

/-- The image of `Complex.hartogsDomain F r` under `Complex.hartogsBaseProj` is `{z | r z < 0}`. -/
theorem image_hartogsBaseProj_hartogsDomain (r : E → ℝ) :
    hartogsBaseProj E F '' hartogsDomain F r = {z | r z < 0} := by
  ext z
  refine ⟨fun ⟨zw, hzw, h⟩ ↦ ?_,
    fun hz ↦ ⟨hartogsZeroSlice E F z, (hartogsZeroSlice_mem_hartogsDomain_iff E F r z).mpr hz, rfl⟩⟩
  rw [← h]; exact lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg ‖zw.snd‖)) hzw

/-- The `ℂ`-linear isometric fiber rotation `(z, w) ↦ (z, exp (θ * I) • w)`. -/
noncomputable def hartogsFiberRot (θ : ℝ) : WithLp 2 (E × F) ≃ₗᵢ[ℂ] WithLp 2 (E × F) where
  toFun zw := WithLp.toLp 2 (zw.fst, Complex.exp ((θ : ℂ) * Complex.I) • zw.snd)
  invFun zw := WithLp.toLp 2 (zw.fst, Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) • zw.snd)
  left_inv zw := WithLp.ofLp_injective 2 <| Prod.ext rfl <| by
    dsimp only [WithLp.toLp_snd]; rw [smul_smul, ← Complex.exp_add]; simp
  right_inv zw := WithLp.ofLp_injective 2 <| Prod.ext rfl <| by
    dsimp only [WithLp.toLp_snd]; rw [smul_smul, ← Complex.exp_add]; simp
  map_add' _ _ := WithLp.ofLp_injective 2 (Prod.ext rfl (smul_add _ _ _))
  map_smul' _ _ := WithLp.ofLp_injective 2 (Prod.ext rfl (smul_comm _ _ _))
  norm_map' zw := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]; simp [norm_smul, Complex.norm_exp_ofReal_mul_I]

theorem hartogsFiberRot_def (θ : ℝ) (zw : WithLp 2 (E × F)) :
    hartogsFiberRot E F θ zw =
      WithLp.toLp 2 (zw.fst, Complex.exp ((θ : ℂ) * Complex.I) • zw.snd) := rfl
@[simp, grind =] theorem hartogsFiberRot_fst (θ : ℝ) (zw : WithLp 2 (E × F)) :
    (hartogsFiberRot E F θ zw).fst = zw.fst := rfl
@[simp, grind =] theorem hartogsFiberRot_snd (θ : ℝ) (zw : WithLp 2 (E × F)) :
    (hartogsFiberRot E F θ zw).snd = Complex.exp ((θ : ℂ) * Complex.I) • zw.snd := rfl
@[simp] theorem hartogsFiberRot_zero :
    hartogsFiberRot E F 0 = LinearIsometryEquiv.refl ℂ (WithLp 2 (E × F)) :=
  LinearIsometryEquiv.ext fun _ ↦ WithLp.ofLp_injective 2 (Prod.ext rfl (by simp [hartogsFiberRot]))
@[simp] theorem hartogsFiberRot_symm (θ : ℝ) :
    (hartogsFiberRot E F θ).symm = hartogsFiberRot E F (-θ) :=
  LinearIsometryEquiv.ext fun _ ↦ WithLp.ofLp_injective 2 (Prod.ext rfl rfl)
@[simp] theorem hartogsFiberRot_hartogsZeroSlice (θ : ℝ) (z : E) :
    hartogsFiberRot E F θ (hartogsZeroSlice E F z) = hartogsZeroSlice E F z :=
  WithLp.ofLp_injective 2 (Prod.ext rfl (smul_zero _))
theorem hartogsLiftFun_hartogsFiberRot (r : E → ℝ) (θ : ℝ) (zw : WithLp 2 (E × F)) :
    hartogsLiftFun r (hartogsFiberRot E F θ zw) = hartogsLiftFun r zw := by
  simp [norm_smul, Complex.norm_exp_ofReal_mul_I]
theorem hartogsFiberRot_mem_hartogsDomain_iff (r : E → ℝ) (θ : ℝ) (zw : WithLp 2 (E × F)) :
    hartogsFiberRot E F θ zw ∈ hartogsDomain F r ↔ zw ∈ hartogsDomain F r := by
  simp [norm_smul, Complex.norm_exp_ofReal_mul_I]
@[simp] theorem hartogsFiberRot_image_hartogsDomain (r : E → ℝ) (θ : ℝ) :
    hartogsFiberRot E F θ '' hartogsDomain F r = hartogsDomain F r := by
  ext zw; refine ⟨fun ⟨p, hp, h⟩ ↦ h ▸ (hartogsFiberRot_mem_hartogsDomain_iff E F r θ p).mpr hp,
    fun hzw ↦ ⟨hartogsFiberRot E F (-θ) zw,
      (hartogsFiberRot_mem_hartogsDomain_iff E F r (-θ) zw).mpr hzw,
      by simpa [hartogsFiberRot_symm] using (hartogsFiberRot E F θ).apply_symm_apply zw⟩⟩

end PolymorphicMaps

section PolymorphicMeasure

private noncomputable def linearIsometryEquivRestrictReal {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]
    (e : V ≃ₗᵢ[ℂ] W) : V ≃ₗᵢ[ℝ] W where
  __ := e.toLinearEquiv.restrictScalars ℝ
  norm_map' := e.norm_map

/-- Every fiber rotation `Complex.hartogsFiberRot E F θ` preserves Lebesgue volume on
finite-dimensional real inner product spaces with compatible complex structures. -/
theorem measurePreserving_hartogsFiberRot (E F : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (θ : ℝ) :
    MeasurePreserving (hartogsFiberRot E F θ) volume volume :=
  (linearIsometryEquivRestrictReal (hartogsFiberRot E F θ)).measurePreserving

end PolymorphicMeasure

/-! ### Euclidean Coordinate Splitting and Euclidean Hartogs Lift -/

section EuclideanLift

/-- The canonical `ℂ`-linear isometric coordinate splitting of `EuclideanSpace ℂ (Fin (n + k))`. -/
noncomputable def euclideanSplitCLE (n k : ℕ) :
    EuclideanSpace ℂ (Fin (n + k)) ≃ₗᵢ[ℂ]
      WithLp 2 (EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin k)) where
  toFun x := WithLp.toLp 2
    (WithLp.toLp 2 (fun i : Fin n ↦ x.ofLp (Fin.castAdd k i)),
     WithLp.toLp 2 (fun j : Fin k ↦ x.ofLp (Fin.natAdd n j)))
  invFun zw := WithLp.toLp 2 (Fin.addCases (fun i ↦ zw.fst.ofLp i) (fun j ↦ zw.snd.ofLp j))
  left_inv x := by ext t; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) t <;> simp
  right_inv zw := WithLp.ofLp_injective 2 (Prod.ext (by ext i; simp) (by ext j; simp))
  map_add' _ _ := WithLp.ofLp_injective 2 (Prod.ext (by ext i; rfl) (by ext j; rfl))
  map_smul' _ _ := WithLp.ofLp_injective 2 (Prod.ext (by ext i; rfl) (by ext j; rfl))
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_add]; rfl

theorem euclideanSplitCLE_def (n k : ℕ) (x : EuclideanSpace ℂ (Fin (n + k))) :
    euclideanSplitCLE n k x = WithLp.toLp 2
      (WithLp.toLp 2 (fun i : Fin n ↦ x.ofLp (Fin.castAdd k i)),
       WithLp.toLp 2 (fun j : Fin k ↦ x.ofLp (Fin.natAdd n j))) := rfl
@[simp, grind =] theorem euclideanSplitCLE_fst_apply (n k : ℕ)
    (x : EuclideanSpace ℂ (Fin (n + k))) (i : Fin n) :
    (euclideanSplitCLE n k x).fst.ofLp i = x.ofLp (Fin.castAdd k i) := rfl
@[simp, grind =] theorem euclideanSplitCLE_snd_apply (n k : ℕ)
    (x : EuclideanSpace ℂ (Fin (n + k))) (j : Fin k) :
    (euclideanSplitCLE n k x).snd.ofLp j = x.ofLp (Fin.natAdd n j) := rfl
@[simp, grind =] theorem euclideanSplitCLE_symm_castAdd (n k : ℕ)
    (zw : WithLp 2 (EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin k))) (i : Fin n) :
    ((euclideanSplitCLE n k).symm zw).ofLp (Fin.castAdd k i) = zw.fst.ofLp i :=
  Fin.addCases_left (motive := fun _ ↦ ℂ) i
@[simp, grind =] theorem euclideanSplitCLE_symm_natAdd (n k : ℕ)
    (zw : WithLp 2 (EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin k))) (j : Fin k) :
    ((euclideanSplitCLE n k).symm zw).ofLp (Fin.natAdd n j) = zw.snd.ofLp j :=
  Fin.addCases_right (motive := fun _ ↦ ℂ) j

/-- `Complex.euclideanSplitCLE` preserves Lebesgue volume. -/
theorem measurePreserving_euclideanSplitCLE (n k : ℕ) :
    MeasurePreserving (euclideanSplitCLE n k) volume volume :=
  (linearIsometryEquivRestrictReal (euclideanSplitCLE n k)).measurePreserving

/-- The **Euclidean Forelli–Rudin Hartogs lift** `hartogsLiftFun r ∘ euclideanSplitCLE n k`. -/
noncomputable def euclideanHartogsLiftFun (k : ℕ) {n : ℕ} (r : EuclideanSpace ℂ (Fin n) → ℝ) :
    EuclideanSpace ℂ (Fin (n + k)) → ℝ := hartogsLiftFun r ∘ euclideanSplitCLE n k
theorem euclideanHartogsLiftFun_def (k : ℕ) {n : ℕ} (r : EuclideanSpace ℂ (Fin n) → ℝ) :
    euclideanHartogsLiftFun k r = hartogsLiftFun r ∘ euclideanSplitCLE n k := rfl
@[simp, grind =] theorem euclideanHartogsLiftFun_apply (k : ℕ) {n : ℕ}
    (r : EuclideanSpace ℂ (Fin n) → ℝ) (zw : EuclideanSpace ℂ (Fin (n + k))) :
    euclideanHartogsLiftFun k r zw =
      r (euclideanSplitCLE n k zw).fst + ‖(euclideanSplitCLE n k zw).snd‖ ^ 2 := rfl

/-- The **Euclidean Forelli–Rudin Hartogs domain** `{zw | euclideanHartogsLiftFun k r zw < 0}`. -/
def euclideanHartogsDomain (k : ℕ) {n : ℕ} (r : EuclideanSpace ℂ (Fin n) → ℝ) :
    Set (EuclideanSpace ℂ (Fin (n + k))) := {zw | euclideanHartogsLiftFun k r zw < 0}
theorem euclideanHartogsDomain_def (k : ℕ) {n : ℕ} (r : EuclideanSpace ℂ (Fin n) → ℝ) :
    euclideanHartogsDomain k r = {zw | euclideanHartogsLiftFun k r zw < 0} := rfl
@[simp, grind =] theorem mem_euclideanHartogsDomain_iff {k n : ℕ}
    {r : EuclideanSpace ℂ (Fin n) → ℝ} {zw : EuclideanSpace ℂ (Fin (n + k))} :
    zw ∈ euclideanHartogsDomain k r ↔ euclideanHartogsLiftFun k r zw < 0 := Iff.rfl

/-- `Complex.euclideanSplitCLE n k` identifies `Complex.euclideanHartogsDomain k r` with
`Complex.hartogsDomain (EuclideanSpace ℂ (Fin k)) r`. -/
theorem image_euclideanSplitCLE_euclideanHartogsDomain (k : ℕ) {n : ℕ}
    (r : EuclideanSpace ℂ (Fin n) → ℝ) :
    euclideanSplitCLE n k '' euclideanHartogsDomain k r =
      hartogsDomain (EuclideanSpace ℂ (Fin k)) r := by
  ext zw; refine ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx, fun hzw ↦ ⟨(euclideanSplitCLE n k).symm zw,
    by simpa [mem_euclideanHartogsDomain_iff, euclideanHartogsLiftFun_def] using hzw,
    (euclideanSplitCLE n k).apply_symm_apply zw⟩⟩

/-- The canonical `ℂ`-linear isometric zero-slice embedding into `ℂ^{n+k}`. -/
noncomputable def euclideanZeroSlice (n k : ℕ) :
    EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + k)) :=
  (euclideanSplitCLE n k).symm.toLinearIsometry.comp (hartogsZeroSlice _ _)
theorem euclideanZeroSlice_def (n k : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    euclideanZeroSlice n k z = (euclideanSplitCLE n k).symm
      (hartogsZeroSlice (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin k)) z) := rfl
@[simp, grind =] theorem euclideanZeroSlice_castAdd (n k : ℕ) (z : EuclideanSpace ℂ (Fin n))
    (i : Fin n) : (euclideanZeroSlice n k z).ofLp (Fin.castAdd k i) = z.ofLp i := by
  simp [euclideanZeroSlice_def]
@[simp, grind =] theorem euclideanZeroSlice_natAdd (n k : ℕ) (z : EuclideanSpace ℂ (Fin n))
    (j : Fin k) : (euclideanZeroSlice n k z).ofLp (Fin.natAdd n j) = 0 := by
  simp [euclideanZeroSlice_def]
@[simp] theorem euclideanSplitCLE_euclideanZeroSlice (n k : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    euclideanSplitCLE n k (euclideanZeroSlice n k z) =
      hartogsZeroSlice (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin k)) z := by
  simp [euclideanZeroSlice_def]
theorem euclideanHartogsLiftFun_euclideanZeroSlice (n k : ℕ) (r : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) :
    euclideanHartogsLiftFun k r (euclideanZeroSlice n k z) = r z := by simp
theorem euclideanZeroSlice_mem_euclideanHartogsDomain_iff (n k : ℕ)
    (r : EuclideanSpace ℂ (Fin n) → ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    euclideanZeroSlice n k z ∈ euclideanHartogsDomain k r ↔ r z < 0 := by simp

/-- The canonical continuous `ℂ`-linear base projection `ℂ^{n+k} →L[ℂ] ℂⁿ`. -/
noncomputable def euclideanBaseProj (n k : ℕ) :
    EuclideanSpace ℂ (Fin (n + k)) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  (hartogsBaseProj _ _).comp (euclideanSplitCLE n k).toContinuousLinearEquiv.toContinuousLinearMap
@[simp, grind =] theorem euclideanBaseProj_apply (n k : ℕ) (zw : EuclideanSpace ℂ (Fin (n + k))) :
    euclideanBaseProj n k zw = (euclideanSplitCLE n k zw).fst := rfl
theorem euclideanBaseProj_euclideanZeroSlice (n k : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    euclideanBaseProj n k (euclideanZeroSlice n k z) = z := by simp
/-- The image of `Complex.euclideanHartogsDomain k r` under `Complex.euclideanBaseProj n k` is
`{z | r z < 0}`. -/
theorem image_euclideanBaseProj_euclideanHartogsDomain (n k : ℕ)
    (r : EuclideanSpace ℂ (Fin n) → ℝ) :
    euclideanBaseProj n k '' euclideanHartogsDomain k r = {z | r z < 0} := by
  rw [show euclideanBaseProj n k '' euclideanHartogsDomain k r =
    (hartogsBaseProj (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin k))) ''
      (euclideanSplitCLE n k '' euclideanHartogsDomain k r) by rw [← image_comp]; rfl,
    image_euclideanSplitCLE_euclideanHartogsDomain, image_hartogsBaseProj_hartogsDomain]

/-- The `ℂ`-linear isometric fiber rotation on `ℂ^{n+k}` rotating the last `k` coordinates. -/
noncomputable def euclideanFiberRot (n k : ℕ) (θ : ℝ) :
    EuclideanSpace ℂ (Fin (n + k)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + k)) :=
  (euclideanSplitCLE n k).trans ((hartogsFiberRot _ _ θ).trans (euclideanSplitCLE n k).symm)
theorem euclideanFiberRot_def (n k : ℕ) (θ : ℝ) (zw : EuclideanSpace ℂ (Fin (n + k))) :
    euclideanFiberRot n k θ zw = (euclideanSplitCLE n k).symm
      (hartogsFiberRot (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin k)) θ
        (euclideanSplitCLE n k zw)) := rfl
@[simp, grind =] theorem euclideanFiberRot_castAdd (n k : ℕ) (θ : ℝ)
    (zw : EuclideanSpace ℂ (Fin (n + k))) (i : Fin n) :
    (euclideanFiberRot n k θ zw).ofLp (Fin.castAdd k i) = zw.ofLp (Fin.castAdd k i) := by
  simp [euclideanFiberRot_def]
@[simp, grind =] theorem euclideanFiberRot_natAdd (n k : ℕ) (θ : ℝ)
    (zw : EuclideanSpace ℂ (Fin (n + k))) (j : Fin k) :
    (euclideanFiberRot n k θ zw).ofLp (Fin.natAdd n j) =
      Complex.exp ((θ : ℂ) * Complex.I) * zw.ofLp (Fin.natAdd n j) := by
  simp [euclideanFiberRot_def]
@[simp] theorem euclideanSplitCLE_euclideanFiberRot (n k : ℕ) (θ : ℝ)
    (zw : EuclideanSpace ℂ (Fin (n + k))) :
    euclideanSplitCLE n k (euclideanFiberRot n k θ zw) =
      hartogsFiberRot (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin k)) θ
        (euclideanSplitCLE n k zw) := by simp [euclideanFiberRot_def]
@[simp] theorem euclideanFiberRot_zero (n k : ℕ) :
    euclideanFiberRot n k 0 = LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin (n + k))) := by
  ext zw t; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) t <;> simp
@[simp] theorem euclideanFiberRot_symm (n k : ℕ) (θ : ℝ) :
    (euclideanFiberRot n k θ).symm = euclideanFiberRot n k (-θ) := by
  refine LinearIsometryEquiv.ext fun zw ↦ (euclideanSplitCLE n k).injective ?_
  rw [euclideanSplitCLE_euclideanFiberRot, ← hartogsFiberRot_symm]
  apply (hartogsFiberRot _ _ θ).injective
  simp only [LinearIsometryEquiv.apply_symm_apply, ← euclideanSplitCLE_euclideanFiberRot]
@[simp] theorem euclideanFiberRot_euclideanZeroSlice (n k : ℕ) (θ : ℝ)
    (z : EuclideanSpace ℂ (Fin n)) :
    euclideanFiberRot n k θ (euclideanZeroSlice n k z) = euclideanZeroSlice n k z := by
  simp [euclideanFiberRot_def, euclideanZeroSlice_def]
theorem euclideanHartogsLiftFun_euclideanFiberRot (n k : ℕ) (r : EuclideanSpace ℂ (Fin n) → ℝ)
    (θ : ℝ) (zw : EuclideanSpace ℂ (Fin (n + k))) :
    euclideanHartogsLiftFun k r (euclideanFiberRot n k θ zw) =
      euclideanHartogsLiftFun k r zw := by simp [norm_smul, Complex.norm_exp_ofReal_mul_I]
theorem euclideanFiberRot_mem_euclideanHartogsDomain_iff (n k : ℕ)
    (r : EuclideanSpace ℂ (Fin n) → ℝ) (θ : ℝ) (zw : EuclideanSpace ℂ (Fin (n + k))) :
    euclideanFiberRot n k θ zw ∈ euclideanHartogsDomain k r ↔
      zw ∈ euclideanHartogsDomain k r := by simp [norm_smul, Complex.norm_exp_ofReal_mul_I]
@[simp] theorem euclideanFiberRot_image_euclideanHartogsDomain (n k : ℕ)
    (r : EuclideanSpace ℂ (Fin n) → ℝ) (θ : ℝ) :
    euclideanFiberRot n k θ '' euclideanHartogsDomain k r = euclideanHartogsDomain k r := by
  ext zw
  refine ⟨fun ⟨p, hp, h⟩ ↦ h ▸ (euclideanFiberRot_mem_euclideanHartogsDomain_iff n k r θ p).mpr hp,
    fun hzw ↦ ⟨euclideanFiberRot n k (-θ) zw,
      (euclideanFiberRot_mem_euclideanHartogsDomain_iff n k r (-θ) zw).mpr hzw,
      by simpa [euclideanFiberRot_symm] using (euclideanFiberRot n k θ).apply_symm_apply zw⟩⟩
/-- Every Euclidean fiber rotation `Complex.euclideanFiberRot n k θ` preserves Lebesgue volume. -/
theorem measurePreserving_euclideanFiberRot (n k : ℕ) (θ : ℝ) :
    MeasurePreserving (euclideanFiberRot n k θ) volume volume :=
  (linearIsometryEquivRestrictReal (euclideanFiberRot n k θ)).measurePreserving

end EuclideanLift

/-! ### Openness, Boundedness, Smoothness, Fréchet Derivative, and Frontier -/

section RegularityAndFrontier

private lemma properSpace_withLpProd {E F : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [NormedAddCommGroup F] [ProperSpace F] : ProperSpace (WithLp 2 (E × F)) where
  isCompact_closedBall x r := by
    have hK : IsCompact ((WithLp.toLp 2) '' (closedBall x.fst r ×ˢ closedBall x.snd r)) :=
      ((isCompact_closedBall x.fst r).prod (isCompact_closedBall x.snd r)).image
        (WithLp.prod_continuous_toLp 2 E F)
    refine hK.of_isClosed_subset isClosed_closedBall fun y hy ↦ ?_
    rw [mem_closedBall, dist_eq_norm] at hy
    refine ⟨WithLp.ofLp y, ⟨?_, ?_⟩, rfl⟩ <;> rw [mem_closedBall, dist_eq_norm] <;>
      refine (le_of_sq_le_sq ?_ (norm_nonneg _)).trans hy <;>
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd]
    · change ‖y.fst - x.fst‖ ^ 2 ≤ _; linarith [sq_nonneg ‖y.snd - x.snd‖]
    · change ‖y.snd - x.snd‖ ^ 2 ≤ _; linarith [sq_nonneg ‖y.fst - x.fst‖]

/-- If `r : E → ℝ` is continuous, then `Complex.hartogsLiftFun r` is continuous. -/
theorem continuous_hartogsLiftFun {E F : Type*} [TopologicalSpace E] [SeminormedAddCommGroup F]
    {r : E → ℝ} (hr : Continuous r) : Continuous (hartogsLiftFun (F := F) r) :=
  (hr.comp (WithLp.continuous_fst 2 E F)).add (((WithLp.continuous_snd 2 E F).norm).pow 2)
/-- If `r : E → ℝ` is continuous, then `Complex.hartogsDomain F r` is open. -/
theorem isOpen_hartogsDomain {E F : Type*} [TopologicalSpace E] [SeminormedAddCommGroup F]
    {r : E → ℝ} (hr : Continuous r) : IsOpen (hartogsDomain F r) :=
  isOpen_Iio.preimage (continuous_hartogsLiftFun hr)
/-- If `r : EuclideanSpace ℂ (Fin n) → ℝ` is continuous, then `Complex.euclideanHartogsDomain k r`
is open. -/
theorem isOpen_euclideanHartogsDomain {n k : ℕ} {r : EuclideanSpace ℂ (Fin n) → ℝ}
    (hr : Continuous r) : IsOpen (euclideanHartogsDomain k r) :=
  (isOpen_hartogsDomain hr).preimage (euclideanSplitCLE n k).continuous

/-- If `{z | r z < 0}` is bounded and `r` is bounded below on `{z | r z < 0}`, then
`Complex.hartogsDomain F r` is bounded. -/
theorem isBounded_hartogsDomain_of_bddBelow {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {r : E → ℝ} (hb : IsBounded {z | r z < 0})
    (hlo : BddBelow (r '' {z | r z < 0})) : IsBounded (hartogsDomain F r) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hb; obtain ⟨m, hm⟩ := hlo
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (max R 0 ^ 2 + max (-m) 0), fun zw hzw ↦ ?_⟩
  simp only [mem_hartogsDomain_iff, hartogsLiftFun_apply] at hzw
  have hz : r zw.fst < 0 := lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg ‖zw.snd‖)) hzw
  have hfst : ‖zw.fst‖ ≤ max R 0 := (hR zw.fst hz).trans (le_max_left R 0)
  have hmz : m ≤ r zw.fst := hm ⟨zw.fst, hz, rfl⟩
  have hsnd : ‖zw.snd‖ ^ 2 ≤ max (-m) 0 := (by linarith : ‖zw.snd‖ ^ 2 ≤ -m).trans (le_max_left _ 0)
  refine Real.le_sqrt_of_sq_le ?_; rw [WithLp.prod_norm_sq_eq_of_L2]
  nlinarith [sq_le_sq' (by linarith [norm_nonneg zw.fst, le_max_right R 0]) hfst]
/-- On a proper normed space `E`, if `r : E → ℝ` is continuous and `{z | r z < 0}` is bounded, then
`Complex.hartogsDomain F r` is bounded. -/
theorem isBounded_hartogsDomain {E F : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [SeminormedAddCommGroup F] {r : E → ℝ} (hr : Continuous r) (hb : IsBounded {z | r z < 0}) :
    IsBounded (hartogsDomain F r) :=
  isBounded_hartogsDomain_of_bddBelow hb
    ((hb.isCompact_closure.image hr).bddBelow.mono (image_mono subset_closure))
/-- If `r : EuclideanSpace ℂ (Fin n) → ℝ` is continuous and `{z | r z < 0}` is bounded, then
`Complex.euclideanHartogsDomain k r` is bounded. -/
theorem isBounded_euclideanHartogsDomain {n k : ℕ} {r : EuclideanSpace ℂ (Fin n) → ℝ}
    (hr : Continuous r) (hb : IsBounded {z | r z < 0}) :
    IsBounded (euclideanHartogsDomain k r) := by
  have himg : IsBounded (euclideanSplitCLE n k '' euclideanHartogsDomain k r) :=
    image_euclideanSplitCLE_euclideanHartogsDomain k r ▸ isBounded_hartogsDomain hr hb
  rw [show euclideanHartogsDomain k r = (euclideanSplitCLE n k).symm ''
    (euclideanSplitCLE n k '' euclideanHartogsDomain k r) by ext x; simp]
  exact (euclideanSplitCLE n k).symm.lipschitzWith.isBounded_image himg

private lemma hasFDerivAt_norm_sq_complex {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (w : F) :
    HasFDerivAt (fun u : F ↦ ‖u‖ ^ 2)
      ((2 : ℝ) • ((Complex.reCLM.comp ((innerSL ℂ w).restrictScalars ℝ)))) w := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hident (h : F) : ‖w + h‖ ^ 2 - ‖w‖ ^ 2 -
      ((2 : ℝ) • (Complex.reCLM.comp ((innerSL ℂ w).restrictScalars ℝ))) h = ‖h‖ ^ 2 := by
    have hsq : ‖w + h‖ ^ 2 = ‖w‖ ^ 2 + 2 * (inner ℂ w h).re + ‖h‖ ^ 2 := by
      simpa [RCLike.re_to_complex] using norm_add_sq (𝕜 := ℂ) w h
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply, Complex.reCLM_apply,
      smul_eq_mul]; linarith
  simp_rw [hident]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦
    Metric.eventually_nhds_iff.mpr ⟨c, hc, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh; rw [Real.norm_of_nonneg (sq_nonneg ‖h‖), sq]
  exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)

section Differentiability
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- If `r : E → ℝ` is `C^m` over `ℝ`, then `Complex.hartogsLiftFun r` is `C^m` over `ℝ`. -/
theorem contDiff_hartogsLiftFun {m : WithTop ℕ∞} {r : E → ℝ} (hr : ContDiff ℝ m r) :
    ContDiff ℝ m (hartogsLiftFun (F := F) r) :=
  (hr.comp (WithLp.fstL 2 ℝ E F).contDiff).add
    ((contDiff_norm_sq ℂ).comp (WithLp.sndL 2 ℝ E F).contDiff)

private lemma hasFDerivAt_hartogsLiftFun {r : E → ℝ} {zw : WithLp 2 (E × F)}
    (hr : DifferentiableAt ℝ r zw.fst) :
    HasFDerivAt (hartogsLiftFun (F := F) r)
      ((fderiv ℝ r zw.fst).comp (WithLp.fstL 2 ℝ E F) +
        ((2 : ℝ) • (Complex.reCLM.comp ((innerSL ℂ zw.snd).restrictScalars ℝ))).comp
          (WithLp.sndL 2 ℝ E F)) zw :=
  (hr.hasFDerivAt.comp zw (WithLp.fstL 2 ℝ E F).hasFDerivAt).add
    ((hasFDerivAt_norm_sq_complex zw.snd).comp zw (WithLp.sndL 2 ℝ E F).hasFDerivAt)

/-- **Exact Fréchet derivative operator-norm identity** for `Complex.hartogsLiftFun`:
`‖fderiv ℝ (hartogsLiftFun r) zw‖ ^ 2 = ‖fderiv ℝ r zw.fst‖ ^ 2 + 4 * ‖zw.snd‖ ^ 2`. -/
theorem norm_fderiv_hartogsLiftFun_sq {r : E → ℝ} {zw : WithLp 2 (E × F)}
    (hr : DifferentiableAt ℝ r zw.fst) :
    ‖fderiv ℝ (hartogsLiftFun r) zw‖ ^ 2 = ‖fderiv ℝ r zw.fst‖ ^ 2 + 4 * ‖zw.snd‖ ^ 2 := by
  set L := fderiv ℝ (hartogsLiftFun r) zw; set L₁ := fderiv ℝ r zw.fst
  have hL (v : WithLp 2 (E × F)) : L v = L₁ v.fst + 2 * (inner ℂ zw.snd v.snd).re := by
    simpa [L, L₁, smul_eq_mul] using DFunLike.congr_fun (hasFDerivAt_hartogsLiftFun hr).fderiv v
  apply le_antisymm
  · have hbd : ‖L‖ ≤ Real.sqrt (‖L₁‖ ^ 2 + 4 * ‖zw.snd‖ ^ 2) :=
      ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ by
        have habs : |L v| ≤ ‖L₁‖ * ‖v.fst‖ + (2 * ‖zw.snd‖) * ‖v.snd‖ := by
          rw [hL]; refine (abs_add_le _ _).trans (add_le_add
            (by simpa [Real.norm_eq_abs] using L₁.le_opNorm v.fst) ?_)
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          linarith [(Complex.abs_re_le_norm _).trans (norm_inner_le_norm zw.snd v.snd)]
        have hsq : |L v| ^ 2 ≤ (‖L₁‖ ^ 2 + 4 * ‖zw.snd‖ ^ 2) * ‖v‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          exact (sq_le_sq' (by linarith [abs_nonneg (L v)]) habs).trans
            (by nlinarith [sq_nonneg (‖L₁‖ * ‖v.snd‖ - (2 * ‖zw.snd‖) * ‖v.fst‖)])
        rw [Real.norm_eq_abs]; exact (Real.le_sqrt_of_sq_le hsq).trans_eq
          (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg v)])
    exact (sq_le_sq' (by linarith [norm_nonneg L, Real.sqrt_nonneg (‖L₁‖ ^ 2 + 4 * ‖zw.snd‖ ^ 2)])
      hbd).trans_eq (Real.sq_sqrt (by positivity))
  · have hpair (u : E) (hu : ‖u‖ ≤ 1) : (L₁ u) ^ 2 + 4 * ‖zw.snd‖ ^ 2 ≤ ‖L‖ ^ 2 := by
      let t := L₁ u; let v : WithLp 2 (E × F) := WithLp.toLp 2 (t • u, (2 : ℂ) • zw.snd)
      have hre : (inner ℂ zw.snd ((2 : ℂ) • zw.snd)).re = 2 * ‖zw.snd‖ ^ 2 := by
        rw [inner_smul_right, inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
      have hLv : L v = t ^ 2 + 4 * ‖zw.snd‖ ^ 2 := by
        rw [hL]; simp only [v, WithLp.toLp_fst, WithLp.toLp_snd, map_smul, smul_eq_mul, hre]
        dsimp only [t]; ring
      have hv_sq : ‖v‖ ^ 2 ≤ t ^ 2 + 4 * ‖zw.snd‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp only [v, WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, Real.norm_eq_abs,
          Complex.norm_ofNat, mul_pow, sq_abs]
        have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
        nlinarith [mul_le_mul_of_nonneg_left hu2 (sq_nonneg t)]
      have h2 : (t ^ 2 + 4 * ‖zw.snd‖ ^ 2) ^ 2 ≤ ‖L‖ ^ 2 * (t ^ 2 + 4 * ‖zw.snd‖ ^ 2) := by
        have h := (sq_le_sq₀ (abs_nonneg (L v)) (mul_nonneg (norm_nonneg L) (norm_nonneg v))).mpr
          (by simpa [Real.norm_eq_abs] using L.le_opNorm v)
        rw [hLv, abs_of_nonneg (by positivity), mul_pow] at h
        exact h.trans (mul_le_mul_of_nonneg_left hv_sq (sq_nonneg ‖L‖))
      by_cases hpos : 0 < t ^ 2 + 4 * ‖zw.snd‖ ^ 2
      · exact le_of_mul_le_mul_right (by simpa [sq] using h2) hpos
      · rw [le_antisymm (not_lt.mp hpos) (by positivity)]; exact sq_nonneg ‖L‖
    have h4le : 4 * ‖zw.snd‖ ^ 2 ≤ ‖L‖ ^ 2 := by simpa using hpair 0 (by simp)
    have hL₁_le : ‖L₁‖ ≤ Real.sqrt (‖L‖ ^ 2 - 4 * ‖zw.snd‖ ^ 2) :=
      ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ by
        by_cases hx : x = 0
        · subst hx; simp
        · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
          have hsq := hpair (‖x‖⁻¹ • x) (by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le),
              inv_mul_cancel₀ hxpos.ne'])
          rw [map_smul, smul_eq_mul, mul_pow, inv_pow] at hsq
          have hxsq : (L₁ x) ^ 2 ≤ (‖L‖ ^ 2 - 4 * ‖zw.snd‖ ^ 2) * ‖x‖ ^ 2 := by
            have h2 := mul_le_mul_of_nonneg_right (by linarith :
              (‖x‖ ^ 2)⁻¹ * (L₁ x) ^ 2 ≤ ‖L‖ ^ 2 - 4 * ‖zw.snd‖ ^ 2) (sq_nonneg ‖x‖)
            rwa [mul_comm _ ((L₁ x) ^ 2), mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hxpos.ne'),
              mul_one] at h2
          rw [Real.norm_eq_abs]
          exact (Real.le_sqrt_of_sq_le (by simpa [sq_abs] using hxsq)).trans_eq
            (by rw [Real.sqrt_mul (sub_nonneg.mpr h4le), Real.sqrt_sq hxpos.le])
    have := (sq_le_sq' (by linarith [norm_nonneg L₁, Real.sqrt_nonneg (‖L‖ ^ 2 - 4 * ‖zw.snd‖ ^ 2)])
      hL₁_le).trans_eq (Real.sq_sqrt (sub_nonneg.mpr h4le))
    linarith

/-- On any level set `hartogsLiftFun r zw = t`,
`‖fderiv ℝ (hartogsLiftFun r) zw‖ ^ 2 = ‖fderiv ℝ r zw.fst‖ ^ 2 + 4 * (t - r zw.fst)`. -/
theorem norm_fderiv_hartogsLiftFun_sq_of_eq {r : E → ℝ} {zw : WithLp 2 (E × F)} {t : ℝ}
    (hr : DifferentiableAt ℝ r zw.fst) (ht : hartogsLiftFun r zw = t) :
    ‖fderiv ℝ (hartogsLiftFun r) zw‖ ^ 2 = ‖fderiv ℝ r zw.fst‖ ^ 2 + 4 * (t - r zw.fst) := by
  rw [norm_fderiv_hartogsLiftFun_sq hr]; simp only [hartogsLiftFun_apply] at ht; linarith

/-- Nonvanishing Fréchet derivative on `{hartogsLiftFun r = 0}` whenever `fderiv ℝ r` does not
vanish on `{r = 0}`. -/
theorem fderiv_hartogsLiftFun_ne_zero {r : E → ℝ} {zw : WithLp 2 (E × F)}
    (hr : DifferentiableAt ℝ r zw.fst) (hzero : hartogsLiftFun r zw = 0)
    (hfd : r zw.fst = 0 → fderiv ℝ r zw.fst ≠ 0) : fderiv ℝ (hartogsLiftFun r) zw ≠ 0 := by
  intro h0; have hsq := norm_fderiv_hartogsLiftFun_sq hr
  simp only [h0, norm_zero, zero_pow two_ne_zero] at hsq
  have h1 : ‖fderiv ℝ r zw.fst‖ = 0 := by
    nlinarith [sq_nonneg ‖fderiv ℝ r zw.fst‖, sq_nonneg ‖zw.snd‖]
  have h2 : ‖zw.snd‖ = 0 := by nlinarith [sq_nonneg ‖fderiv ℝ r zw.fst‖, sq_nonneg ‖zw.snd‖]
  exact hfd (by simpa [hartogsLiftFun_apply, h2] using hzero) (norm_eq_zero.mp h1)

end Differentiability

/-- If `r : EuclideanSpace ℂ (Fin n) → ℝ` is `C^m` over `ℝ`, then
`Complex.euclideanHartogsLiftFun k r` is `C^m` over `ℝ`. -/
theorem contDiff_euclideanHartogsLiftFun {n k : ℕ} {m : WithTop ℕ∞}
    {r : EuclideanSpace ℂ (Fin n) → ℝ} (hr : ContDiff ℝ m r) :
    ContDiff ℝ m (euclideanHartogsLiftFun k r) :=
  (contDiff_hartogsLiftFun hr).comp
    ((linearIsometryEquivRestrictReal (euclideanSplitCLE n k)).toContinuousLinearEquiv.contDiff)

private lemma norm_fderiv_comp_linearIsometryEquiv {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : V ≃ₗᵢ[ℝ] W) {f : W → ℝ} {x : V} (hf : DifferentiableAt ℝ f (e x)) :
    ‖fderiv ℝ (f ∘ e) x‖ = ‖fderiv ℝ f (e x)‖ := by
  rw [(hf.hasFDerivAt.comp x e.toContinuousLinearEquiv.hasFDerivAt).fderiv]
  exact le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
      simpa [e.norm_map] using (fderiv ℝ f (e x)).le_opNorm (e v))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ by
      simpa [e.symm.norm_map] using ((fderiv ℝ f (e x)).comp
        e.toContinuousLinearEquiv.toContinuousLinearMap).le_opNorm (e.symm w))

/-- **Exact Fréchet derivative operator-norm identity** for `Complex.euclideanHartogsLiftFun`. -/
theorem norm_fderiv_euclideanHartogsLiftFun_sq {n k : ℕ} {r : EuclideanSpace ℂ (Fin n) → ℝ}
    {zw : EuclideanSpace ℂ (Fin (n + k))}
    (hr : DifferentiableAt ℝ r (euclideanSplitCLE n k zw).fst) :
    ‖fderiv ℝ (euclideanHartogsLiftFun k r) zw‖ ^ 2 =
      ‖fderiv ℝ r (euclideanSplitCLE n k zw).fst‖ ^ 2 +
        4 * ‖(euclideanSplitCLE n k zw).snd‖ ^ 2 := by
  have h := norm_fderiv_comp_linearIsometryEquiv
    (linearIsometryEquivRestrictReal (euclideanSplitCLE n k))
    (hasFDerivAt_hartogsLiftFun (F := EuclideanSpace ℂ (Fin k)) hr).differentiableAt
  change ‖fderiv ℝ (euclideanHartogsLiftFun k r) zw‖ = _ at h
  rw [h]; exact norm_fderiv_hartogsLiftFun_sq hr

/-- On any level set `euclideanHartogsLiftFun k r zw = t`,
`‖fderiv ℝ (euclideanHartogsLiftFun k r) zw‖ ^ 2 = ‖fderiv ℝ r z‖ ^ 2 + 4 * (t - r z)`. -/
theorem norm_fderiv_euclideanHartogsLiftFun_sq_of_eq {n k : ℕ}
    {r : EuclideanSpace ℂ (Fin n) → ℝ} {zw : EuclideanSpace ℂ (Fin (n + k))} {t : ℝ}
    (hr : DifferentiableAt ℝ r (euclideanSplitCLE n k zw).fst)
    (ht : euclideanHartogsLiftFun k r zw = t) :
    ‖fderiv ℝ (euclideanHartogsLiftFun k r) zw‖ ^ 2 =
      ‖fderiv ℝ r (euclideanSplitCLE n k zw).fst‖ ^ 2 +
        4 * (t - r (euclideanSplitCLE n k zw).fst) := by
  rw [norm_fderiv_euclideanHartogsLiftFun_sq hr]
  simp only [euclideanHartogsLiftFun_apply] at ht; linarith

/-- Nonvanishing Fréchet derivative on `{euclideanHartogsLiftFun k r = 0}` whenever `fderiv ℝ r`
does not vanish on `{r = 0}`. -/
theorem fderiv_euclideanHartogsLiftFun_ne_zero {n k : ℕ} {r : EuclideanSpace ℂ (Fin n) → ℝ}
    {zw : EuclideanSpace ℂ (Fin (n + k))}
    (hr : DifferentiableAt ℝ r (euclideanSplitCLE n k zw).fst)
    (hzero : euclideanHartogsLiftFun k r zw = 0)
    (hfd : r (euclideanSplitCLE n k zw).fst = 0 →
      fderiv ℝ r (euclideanSplitCLE n k zw).fst ≠ 0) :
    fderiv ℝ (euclideanHartogsLiftFun k r) zw ≠ 0 := by
  intro h0
  have h := norm_fderiv_comp_linearIsometryEquiv
    (linearIsometryEquivRestrictReal (euclideanSplitCLE n k))
    (hasFDerivAt_hartogsLiftFun (F := EuclideanSpace ℂ (Fin k)) hr).differentiableAt
  change ‖fderiv ℝ (euclideanHartogsLiftFun k r) zw‖ = _ at h; rw [h0, norm_zero] at h
  exact fderiv_hartogsLiftFun_ne_zero (F := EuclideanSpace ℂ (Fin k)) hr hzero hfd
    (norm_eq_zero.mp h.symm)

/-- Frontier characterization for `Complex.hartogsDomain`. -/
theorem frontier_hartogsDomain_eq {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {r : E → ℝ} (hr : Continuous r)
    (hfr : frontier {z | r z < 0} = {z | r z = 0}) :
    frontier (hartogsDomain F r) = {zw | hartogsLiftFun r zw = 0} := by
  ext zw; constructor
  · intro hzw; exact le_antisymm (((isClosed_Iic.preimage
      (continuous_hartogsLiftFun hr)).closure_subset_iff.mpr fun _ hp ↦ le_of_lt hp) hzw.1)
      (not_lt.mp (by simpa [(isOpen_hartogsDomain hr).interior_eq] using hzw.2))
  · intro hzero; change hartogsLiftFun r zw = 0 at hzero
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, by
      rw [(isOpen_hartogsDomain hr).interior_eq, mem_hartogsDomain_iff, hzero]; exact lt_irrefl 0⟩
    by_cases hw : zw.snd = 0
    · have hrz : r zw.fst = 0 := by simpa [hartogsLiftFun_apply, hw] using hzero
      have hmem_fr : zw.fst ∈ frontier {z | r z < 0} := by rwa [hfr]
      obtain ⟨z', hz', hdist⟩ := Metric.mem_closure_iff.mp hmem_fr.1 ε hε
      refine ⟨WithLp.toLp 2 (z', (0 : F)),
        by simpa [mem_hartogsDomain_iff, hartogsLiftFun_apply] using hz', ?_⟩
      rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le, WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd, hw,
        sub_zero, norm_zero, zero_pow two_ne_zero, add_zero]
      rw [dist_eq_norm] at hdist; exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mpr hdist
    · have hw_pos : 0 < ‖zw.snd‖ := norm_pos_iff.mpr hw
      let δ := min (1 / 2) (ε / (2 * ‖zw.snd‖))
      have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
      have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
      refine ⟨WithLp.toLp 2 (zw.fst, (1 - δ) • zw.snd), ?_, ?_⟩
      · simp only [mem_hartogsDomain_iff, hartogsLiftFun_apply, WithLp.toLp_fst, WithLp.toLp_snd,
          norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - δ), mul_pow]
        simp only [hartogsLiftFun_apply] at hzero
        nlinarith [sq_pos_of_pos hw_pos, show (1 - δ) ^ 2 < 1 by nlinarith]
      · rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le, WithLp.prod_norm_sq_eq_of_L2]
        simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd, sub_self,
          norm_zero, zero_pow two_ne_zero, zero_add]
        rw [show zw.snd - (1 - δ) • zw.snd = δ • zw.snd by rw [sub_smul, one_smul]; abel,
          norm_smul, Real.norm_of_nonneg hδ0.le]
        exact (sq_lt_sq₀ (mul_nonneg hδ0.le hw_pos.le) hε.le).mpr <|
          (mul_le_mul_of_nonneg_right (min_le_right _ _) hw_pos.le).trans_lt <| by
            rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hw_pos.ne']; exact half_lt_self hε

/-- Frontier characterization for `Complex.euclideanHartogsDomain`. -/
theorem frontier_euclideanHartogsDomain_eq {n k : ℕ} {r : EuclideanSpace ℂ (Fin n) → ℝ}
    (hr : Continuous r) (hfr : frontier {z | r z < 0} = {z | r z = 0}) :
    frontier (euclideanHartogsDomain k r) = {zw | euclideanHartogsLiftFun k r zw = 0} := by
  let e := (euclideanSplitCLE n k).toHomeomorph
  have hpre : euclideanHartogsDomain k r = e ⁻¹' hartogsDomain (EuclideanSpace ℂ (Fin k)) r := rfl
  rw [hpre, ← e.preimage_frontier, frontier_hartogsDomain_eq hr hfr]; rfl

/-- Uniform positive two-sided bounds for `z ↦ Real.sqrt (‖fderiv ℝ r z‖ ^ 2 - 4 * r z)` on
`closure {z | r z < 0}` under `C¹` smooth bounded defining hypotheses. -/
theorem exists_bounds_sqrt_norm_fderiv_sq_sub_four_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {r : E → ℝ} (hr : ContDiff ℝ 1 r)
    (hb : IsBounded {z | r z < 0}) (hfr : frontier {z | r z < 0} = {z | r z = 0})
    (hfd : ∀ z ∈ frontier {z | r z < 0}, fderiv ℝ r z ≠ 0) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ z ∈ closure {z | r z < 0},
      c₁ ≤ Real.sqrt (‖fderiv ℝ r z‖ ^ 2 - 4 * r z) ∧
        Real.sqrt (‖fderiv ℝ r z‖ ^ 2 - 4 * r z) ≤ c₂ := by
  rcases (closure {z | r z < 0}).eq_empty_or_nonempty with hKe | hKne
  · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun z hz ↦
      (Set.eq_empty_iff_forall_notMem.mp hKe z hz).elim⟩
  · let g (z : E) := Real.sqrt (‖fderiv ℝ r z‖ ^ 2 - 4 * r z)
    have hgc : Continuous g := (((hr.continuous_fderiv one_ne_zero).norm.pow 2).sub
      (continuous_const.mul hr.continuous)).sqrt
    have hgp (z : E) (hz : z ∈ closure {z | r z < 0}) : 0 < g z := by
      have hle : r z ≤ 0 :=
        ((isClosed_Iic.preimage hr.continuous).closure_subset_iff.mpr fun _ hw ↦ le_of_lt hw) hz
      refine Real.sqrt_pos.mpr ?_
      rcases lt_or_eq_of_le hle with _ | heq
      · linarith [sq_nonneg ‖fderiv ℝ r z‖]
      · linarith [sq_pos_of_pos (norm_pos_iff.mpr (hfd z (hfr.symm ▸ heq)))]
    obtain ⟨z₁, hz₁, hmin⟩ := hb.isCompact_closure.exists_isMinOn hKne hgc.continuousOn
    obtain ⟨z₂, hz₂, hmax⟩ := hb.isCompact_closure.exists_isMaxOn hKne hgc.continuousOn
    exact ⟨g z₁, g z₂, hgp z₁ hz₁, hgp z₂ hz₂, fun z hz ↦ ⟨hmin hz, hmax hz⟩⟩

end RegularityAndFrontier

/-! ### Boundary-Distance Comparability -/

section BoundaryDistanceComparability

private lemma neg_definingFun_le_mul_infDist {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V] {ρ : V → ℝ} (hρ : ContDiff ℝ 1 ρ) (hb : IsBounded {x | ρ x < 0})
    (hfr : frontier {x | ρ x < 0} = {x | ρ x = 0}) (hcompl_ne : {x | ρ x < 0}ᶜ.Nonempty) :
    ∃ c₂ > 0, ∀ x ∈ {x | ρ x < 0}, -ρ x ≤ c₂ * infDist x {x | ρ x < 0}ᶜ := by
  let D : Set V := {x | ρ x < 0}; have hDo : IsOpen D := isOpen_Iio.preimage hρ.continuous
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hb.closure; let R := max R₀ 1
  have hclB : closure D ⊆ closedBall (0 : V) R := fun x hx ↦
    mem_closedBall_zero_iff.mpr ((hR₀ x hx).trans (le_max_left R₀ 1))
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : V) R).exists_bound_of_continuousOn
    (hρ.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max M₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1), fun x hx ↦ ?_⟩
  obtain ⟨p, hpc, hdeq⟩ := hDo.isClosed_compl.exists_infDist_eq_dist hcompl_ne x
  have hpcl : p ∈ closure D := Metric.mem_closure_iff.mpr fun ε hε ↦ by
    have hxp : 0 < dist x p := dist_pos.mpr fun hEq ↦ hpc (hEq ▸ hx)
    let t := min (1 / 2) (ε / (2 * dist x p))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    refine ⟨p + t • (x - p), by_contra fun hyc ↦ ?_, ?_⟩
    · have hle := infDist_le_dist_of_mem (x := x) (mem_compl hyc)
      rw [hdeq, dist_eq_norm, dist_eq_norm, show x - (p + t • (x - p)) = (1 - t) • (x - p) by
        rw [sub_smul, one_smul]; abel, norm_smul, Real.norm_of_nonneg (by linarith),
        ← dist_eq_norm] at hle; nlinarith
    · rw [dist_eq_norm, show p - (p + t • (x - p)) = -(t • (x - p)) by abel, norm_neg, norm_smul,
        Real.norm_of_nonneg ht0.le, ← dist_eq_norm]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hxp.le).trans_lt <| by
        rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hxp.ne']; exact half_lt_self hε
  have hpfr : p ∈ frontier D := ⟨hpcl, hDo.interior_eq.symm ▸ hpc⟩
  have hρp : ρ p = 0 := by rwa [hfr] at hpfr
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ hρ.differentiable one_ne_zero y) (fun y hy ↦ (hM₀ y hy).trans (le_max_left M₀ 1))
    (convex_closedBall (0 : V) R) (hclB (subset_closure hx)) (hclB hpcl)
  have hx' : ρ x < 0 := hx
  rw [hρp, zero_sub, norm_neg, Real.norm_eq_abs, abs_of_neg hx', ← dist_eq_norm, dist_comm,
    ← hdeq] at hmvt; exact hmvt

private lemma exists_pos_mul_infDist_le_neg_definingFun_local {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {ρ : V → ℝ} (hρ : ContDiff ℝ 1 ρ)
    {q : V} (hq : q ∈ frontier {x | ρ x < 0}) (hfd : fderiv ℝ ρ q ≠ 0) :
    ∃ δ > 0, ∃ a > 0, ∀ x ∈ {x | ρ x < 0} ∩ ball q δ,
      a * infDist x {x | ρ x < 0}ᶜ ≤ -ρ x := by
  let D : Set V := {x | ρ x < 0}; have hDo : IsOpen D := isOpen_Iio.preimage hρ.continuous
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, fderiv ℝ ρ q v₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hfd (ContinuousLinearMap.ext hall)
  have hv₀ne : v₀ ≠ 0 := fun h0 ↦ hv₀ (by rw [h0, map_zero])
  let v := if 0 < fderiv ℝ ρ q v₀ then ‖v₀‖⁻¹ • v₀ else -(‖v₀‖⁻¹ • v₀)
  have hvn : ‖v‖ = 1 := by
    dsimp only [v]; split_ifs <;> simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀ne)]
  have hvpos : 0 < fderiv ℝ ρ q v := by
    dsimp only [v]; split_ifs with hlt
    · rw [map_smul, smul_eq_mul]; exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hv₀ne)) hlt
    · rw [map_neg, map_smul, smul_eq_mul]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr hv₀ne))
        (lt_of_le_of_ne (not_lt.mp hlt) hv₀))
  let a := fderiv ℝ ρ q v / 2; have ha0 : 0 < a := half_pos hvpos
  obtain ⟨ε, hε0, hεge⟩ := Metric.continuousAt_iff.mp
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
      (hρ.continuous_fderiv one_ne_zero)).continuousAt a ha0
  refine ⟨ε / 2, half_pos hε0, a, ha0, fun x ⟨hxD, hxb⟩ ↦ ?_⟩
  by_cases hcase : a * (ε / 2) ≤ -ρ x
  · have hqc : q ∈ Dᶜ := by change q ∉ D; rw [← hDo.interior_eq]; exact hq.2
    exact (mul_le_mul_of_nonneg_left
      ((infDist_le_dist_of_mem hqc).trans (mem_ball.mp hxb).le) ha0.le).trans hcase
  · push Not at hcase; let t := (-ρ x) / a
    have ht0 : 0 < t := div_pos (neg_pos.mpr hxD) ha0
    have htle : t ≤ ε / 2 := (div_le_iff₀ ha0).mpr (by linarith)
    let g (s : ℝ) := ρ (x + s • v)
    have hgd (s : ℝ) : HasDerivAt g (fderiv ℝ ρ (x + s • v) v) s :=
      (hρ.differentiable one_ne_zero (x + s • v)).hasFDerivAt.comp_hasDerivAt s
        (by simpa using ((hasDerivAt_id s).smul_const v).const_add x)
    obtain ⟨c, hc, hmvt⟩ := exists_hasDerivAt_eq_slope g (fun s ↦ fderiv ℝ ρ (x + s • v) v) ht0
      (fun s _ ↦ (hgd s).continuousAt.continuousWithinAt) (fun s _ ↦ hgd s)
    have hcge : a ≤ fderiv ℝ ρ (x + c • v) v := by
      have hdq : dist (x + c • v) q < ε := by
        calc dist (x + c • v) q ≤ dist (x + c • v) x + dist x q := dist_triangle _ _ _
          _ = c + dist x q := by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc.1.le,
                hvn, mul_one]
          _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (hc.2.le.trans htle) (mem_ball.mp hxb)
          _ = ε := add_halves ε
      have hd := hεge hdq
      simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, Real.dist_eq, abs_lt] at hd
      dsimp only [a] at hd ⊢; linarith
    have hgt0 : 0 ≤ g t := by
      have hmul := mul_le_mul_of_nonneg_right (hcge.trans_eq hmvt) ht0.le
      rw [sub_zero, div_mul_cancel₀ _ ht0.ne'] at hmul
      have : a * t = -ρ x := mul_div_cancel₀ (-ρ x) ha0.ne'
      have : g 0 = ρ x := by simp [g]
      linarith
    have hdist : infDist x Dᶜ ≤ t :=
      (infDist_le_dist_of_mem (not_lt.mpr hgt0 : x + t • v ∈ Dᶜ)).trans_eq (by
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht0.le,
          hvn, mul_one])
    exact (mul_le_mul_of_nonneg_left hdist ha0.le).trans_eq (mul_div_cancel₀ (-ρ x) ha0.ne')

private lemma isComparableOn_neg_definingFun_infDist {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [ProperSpace V] [Nontrivial V] {ρ : V → ℝ} (hρ : ContDiff ℝ 1 ρ)
    (hb : IsBounded {x | ρ x < 0}) (hfr : frontier {x | ρ x < 0} = {x | ρ x = 0})
    (hfd : ∀ x ∈ frontier {x | ρ x < 0}, fderiv ℝ ρ x ≠ 0) :
    IsComparableOn {x | ρ x < 0} (fun x ↦ -ρ x) (fun x ↦ infDist x {x | ρ x < 0}ᶜ) := by
  let D : Set V := {x | ρ x < 0}; have hDo : IsOpen D := isOpen_Iio.preimage hρ.continuous
  rcases D.eq_empty_or_nonempty with hDe | hDne
  · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun x hx ↦
      (Set.eq_empty_iff_forall_notMem.mp hDe x hx).elim⟩
  have hcne : Dᶜ.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at h
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (h ▸ hb : IsBounded (univ : Set V))
    obtain ⟨u, hu⟩ := exists_ne (0 : V); have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hle := hR (((max R 0 + 1) / ‖u‖) • u) (mem_univ _)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by positivity) hu0.le),
      div_mul_cancel₀ _ hu0.ne'] at hle; linarith [le_max_left R 0]
  obtain ⟨c₂, hc₂0, hupper⟩ := neg_definingFun_le_mul_infDist hρ hb hfr hcne
  choose δ hδ0 a ha0 hloc using fun q : frontier D ↦
    exists_pos_mul_infDist_le_neg_definingFun_local hρ q.2 (hfd q.1 q.2)
  obtain ⟨s, hs⟩ := (hb.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure).elim_finite_subcover (fun q : frontier D ↦ ball q.1 (δ q))
    (fun _ ↦ isOpen_ball) (fun q hq ↦ mem_iUnion.mpr ⟨⟨q, hq⟩, mem_ball_self (hδ0 ⟨q, hq⟩)⟩)
  let U : Set V := ⋃ q ∈ s, ball q.1 (δ q); let K : Set V := closure D \ U
  have hKD : K ⊆ D := fun x ⟨hxcl, hxU⟩ ↦ by
    rw [← hDo.interior_eq]; exact by_contra fun hnot ↦ hxU (hs ⟨hxcl, hnot⟩)
  have hsne : s.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have hfre : frontier D = ∅ := subset_empty_iff.mp (hs.trans (by simp [h]))
    have hcl : closure D = D := Subset.antisymm (fun x hx ↦ by
      rw [← hDo.interior_eq]
      exact by_contra fun hnot ↦ (Set.eq_empty_iff_forall_notMem.mp hfre x) ⟨hx, hnot⟩)
      subset_closure
    rcases isClopen_iff.mp ⟨hcl ▸ isClosed_closure, hDo⟩ with h0 | h1
    · exact hDne.ne_empty h0
    · exact hcne.ne_empty (by simp [h1])
  let c₁ := s.inf' hsne a; have hc₁0 : 0 < c₁ := (Finset.lt_inf'_iff hsne).mpr fun q _ ↦ ha0 q
  have hfar_c : ∃ c_f > 0, ∀ x ∈ K, c_f * infDist x Dᶜ ≤ -ρ x := by
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · exact ⟨1, zero_lt_one, fun x hx ↦ (Set.eq_empty_iff_forall_notMem.mp hKe x hx).elim⟩
    · have hKc : IsCompact K := hb.isCompact_closure.diff (isOpen_biUnion fun _ _ ↦ isOpen_ball)
      obtain ⟨x₁, hx₁, hmin⟩ := hKc.exists_isMinOn hKne hρ.continuous.neg.continuousOn
      obtain ⟨x₂, _, hmax⟩ := hKc.exists_isMaxOn hKne (continuous_infDist_pt Dᶜ).continuousOn
      have hm0 : 0 < -ρ x₁ := neg_pos.mpr (hKD hx₁); let M := max (infDist x₂ Dᶜ) 1
      have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
      refine ⟨(-ρ x₁) / M, div_pos hm0 hM0, fun x hx ↦ ?_⟩
      exact ((mul_le_mul_of_nonneg_left ((hmax hx).trans (le_max_left _ 1))
        (div_pos hm0 hM0).le).trans_eq (div_mul_cancel₀ _ hM0.ne')).trans (hmin hx)
  obtain ⟨c_f, hcf0, hfar⟩ := hfar_c
  refine ⟨min c₁ c_f, c₂, lt_min hc₁0 hcf0, hc₂0, fun x hx ↦ ⟨?_, hupper x hx⟩⟩
  by_cases hxU : x ∈ U
  · obtain ⟨q, hqs, hxq⟩ := mem_iUnion₂.mp hxU
    exact (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (Finset.inf'_le a hqs))
      infDist_nonneg).trans (hloc q x ⟨hx, hxq⟩)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) infDist_nonneg).trans
      (hfar x ⟨subset_closure hx, hxU⟩)

/-- **Two-sided boundary-distance comparability for `Complex.hartogsDomain`**: under `C¹` bounded
defining hypotheses on `r`, `-hartogsLiftFun r` is comparable to
`Metric.infDist · (hartogsDomain F r)ᶜ` on `hartogsDomain F r`. -/
theorem isComparableOn_neg_hartogsLiftFun_infDist {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [ProperSpace F] [Nontrivial F] {r : E → ℝ} (hr : ContDiff ℝ 1 r)
    (hb : IsBounded {z | r z < 0}) (hfr : frontier {z | r z < 0} = {z | r z = 0})
    (hfd : ∀ z ∈ frontier {z | r z < 0}, fderiv ℝ r z ≠ 0) :
    IsComparableOn (hartogsDomain F r) (fun zw ↦ -hartogsLiftFun r zw)
      (fun zw ↦ infDist zw (hartogsDomain F r)ᶜ) := by
  have : ProperSpace (WithLp 2 (E × F)) := properSpace_withLpProd
  have : Nontrivial (WithLp 2 (E × F)) := by
    obtain ⟨w, hw⟩ := exists_ne (0 : F)
    exact ⟨WithLp.toLp 2 (0, w), WithLp.toLp 2 (0, 0), fun h ↦ hw (congrArg WithLp.snd h)⟩
  have hfrH := frontier_hartogsDomain_eq (F := F) hr.continuous hfr
  exact isComparableOn_neg_definingFun_infDist (contDiff_hartogsLiftFun hr)
    (isBounded_hartogsDomain hr.continuous hb) hfrH fun zw hzw ↦
      fderiv_hartogsLiftFun_ne_zero (hr.differentiable one_ne_zero zw.fst)
        (by change zw ∈ frontier (hartogsDomain F r) at hzw; rwa [hfrH] at hzw)
        fun hrz ↦ hfd zw.fst (hfr.symm ▸ hrz)

/-- **Two-sided boundary-distance comparability for `Complex.euclideanHartogsDomain`** (`1 ≤ k`). -/
theorem isComparableOn_neg_euclideanHartogsLiftFun_infDist {n k : ℕ} (hk : 1 ≤ k)
    {r : EuclideanSpace ℂ (Fin n) → ℝ} (hr : ContDiff ℝ 1 r)
    (hb : IsBounded {z | r z < 0}) (hfr : frontier {z | r z < 0} = {z | r z = 0})
    (hfd : ∀ z ∈ frontier {z | r z < 0}, fderiv ℝ r z ≠ 0) :
    IsComparableOn (euclideanHartogsDomain k r) (fun zw ↦ -euclideanHartogsLiftFun k r zw)
      (fun zw ↦ infDist zw (euclideanHartogsDomain k r)ᶜ) := by
  have : Nontrivial (EuclideanSpace ℂ (Fin (n + k))) :=
    ⟨EuclideanSpace.single ⟨n, by omega⟩ 1, 0, fun h ↦ by
      simpa using congrArg (fun x : EuclideanSpace ℂ (Fin (n + k)) ↦ x.ofLp ⟨n, by omega⟩) h⟩
  have hfrH := frontier_euclideanHartogsDomain_eq (k := k) hr.continuous hfr
  exact isComparableOn_neg_definingFun_infDist (contDiff_euclideanHartogsLiftFun hr)
    (isBounded_euclideanHartogsDomain hr.continuous hb) hfrH fun zw hzw ↦
      fderiv_euclideanHartogsLiftFun_ne_zero
        (hr.differentiable one_ne_zero (euclideanSplitCLE n k zw).fst)
        (by change zw ∈ frontier (euclideanHartogsDomain k r) at hzw; rwa [hfrH] at hzw)
        fun hrz ↦ hfd _ (hfr.symm ▸ hrz)

end BoundaryDistanceComparability

/-! ### Convexity, Plurisubharmonicity, Pseudoconvexity, Real-Analytic Boundary, and Unit Ball -/

section PermanenceProperties

/-- If `r : E → ℝ` is convex on `s ⊆ E`, then `Complex.hartogsLiftFun r` is convex on
`(WithLp.fstL 2 ℝ E F) ⁻¹' s`. -/
theorem convexOn_hartogsLiftFun {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} {r : E → ℝ} (hr : ConvexOn ℝ s r) :
    ConvexOn ℝ ((WithLp.fstL 2 ℝ E F) ⁻¹' s) (hartogsLiftFun (F := F) r) :=
  (hr.comp_linearMap (WithLp.fstL 2 ℝ E F).toLinearMap).add
    (((convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2).comp_linearMap
      (WithLp.sndL 2 ℝ E F).toLinearMap).subset (subset_univ _)
      (hr.comp_linearMap (WithLp.fstL 2 ℝ E F).toLinearMap).1)
/-- If `r : E → ℝ` is convex on `Set.univ`, then `Complex.hartogsDomain F r` is `ℝ`-convex. -/
theorem convex_hartogsDomain {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : E → ℝ} (hr : ConvexOn ℝ univ r) :
    Convex ℝ (hartogsDomain F r) := by
  simpa [hartogsDomain_def] using (convexOn_hartogsLiftFun (F := F) hr).convex_lt 0
/-- If `r : EuclideanSpace ℂ (Fin n) → ℝ` is convex on `Set.univ`, then
`Complex.euclideanHartogsDomain k r` is `ℝ`-convex. -/
theorem convex_euclideanHartogsDomain {n k : ℕ} {r : EuclideanSpace ℂ (Fin n) → ℝ}
    (hr : ConvexOn ℝ univ r) : Convex ℝ (euclideanHartogsDomain k r) :=
  show Convex ℝ ((linearIsometryEquivRestrictReal (euclideanSplitCLE n k)).toLinearMap ⁻¹'
      hartogsDomain (EuclideanSpace ℂ (Fin k)) r) from (convex_hartogsDomain hr).linear_preimage _

private lemma isPlurisubharmonicOn_norm_sq_univ {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] : IsPlurisubharmonicOn (fun w : F ↦ ((‖w‖ ^ 2 : ℝ) : EReal)) univ :=
  (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ
    (contDiff_norm_sq ℂ).contDiffOn).2 fun _ _ _ ↦ by
    rw [TauCeti.leviForm_norm_sq]; simp [← Complex.ofReal_pow]
/-- If `z ↦ (r z : EReal)` is plurisubharmonic on `U ⊆ E`, then `Complex.hartogsLiftFun r` is
plurisubharmonic on `hartogsBaseProj E F ⁻¹' U`. -/
theorem isPlurisubharmonicOn_hartogsLiftFun {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] {U : Set E} {r : E → ℝ}
    (hr : IsPlurisubharmonicOn (fun z ↦ (r z : EReal)) U) :
    IsPlurisubharmonicOn (fun zw : WithLp 2 (E × F) ↦ (hartogsLiftFun r zw : EReal))
      (hartogsBaseProj E F ⁻¹' U) :=
  ((hr.comp_continuousLinearMap (hartogsBaseProj E F)).add
    (((isPlurisubharmonicOn_norm_sq_univ (F := F)).comp_continuousLinearMap
      (WithLp.sndL 2 ℂ E F)).mono (subset_univ _))).congr fun _ _ ↦ by
    simp [hartogsLiftFun_apply, EReal.coe_add]
/-- If `z ↦ (r z : EReal)` is plurisubharmonic on `U ⊆ EuclideanSpace ℂ (Fin n)`, then
`Complex.euclideanHartogsLiftFun k r` is plurisubharmonic on `euclideanBaseProj n k ⁻¹' U`. -/
theorem isPlurisubharmonicOn_euclideanHartogsLiftFun {n k : ℕ}
    {U : Set (EuclideanSpace ℂ (Fin n))} {r : EuclideanSpace ℂ (Fin n) → ℝ}
    (hr : IsPlurisubharmonicOn (fun z ↦ (r z : EReal)) U) :
    IsPlurisubharmonicOn
      (fun zw : EuclideanSpace ℂ (Fin (n + k)) ↦ (euclideanHartogsLiftFun k r zw : EReal))
      (euclideanBaseProj n k ⁻¹' U) :=
  (isPlurisubharmonicOn_hartogsLiftFun (F := EuclideanSpace ℂ (Fin k)) hr).comp_continuousLinearMap
    (euclideanSplitCLE n k).toContinuousLinearEquiv.toContinuousLinearMap

/-- **Levi form diagonal formula for `Complex.hartogsLiftFun`**. -/
theorem re_leviForm_hartogsLiftFun {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {r : E → ℝ} {zw : WithLp 2 (E × F)}
    (hr : ContDiffAt ℝ 2 r zw.fst) (v : WithLp 2 (E × F)) :
    (TauCeti.leviForm (hartogsLiftFun r) zw v v).re =
      (TauCeti.leviForm r zw.fst v.fst v.fst).re + ‖v.snd‖ ^ 2 := by
  let f₁ : WithLp 2 (E × F) → ℝ := r ∘ hartogsBaseProj E F
  let f₂ : WithLp 2 (E × F) → ℝ := (fun w : F ↦ ‖w‖ ^ 2) ∘ WithLp.sndL 2 ℂ E F
  have hf₁ : ContDiffAt ℝ 2 f₁ zw :=
    hr.comp zw (((hartogsBaseProj E F).contDiff (n := 2)).restrict_scalars ℝ).contDiffAt
  have hf₂ : ContDiffAt ℝ 2 f₂ zw :=
    (contDiff_norm_sq ℂ).contDiffAt.comp zw
      (((WithLp.sndL 2 ℂ E F).contDiff (n := 2)).restrict_scalars ℝ).contDiffAt
  change (TauCeti.leviForm (f₁ + f₂) zw v v).re = _
  rw [TauCeti.leviForm_add hf₁ hf₂]; simp only [LinearMap.add_apply, Complex.add_re]
  have h1 := TauCeti.leviForm_comp_apply (g := (hartogsBaseProj E F : WithLp 2 (E × F) → E))
    (b := zw) hr ((hartogsBaseProj E F).contDiff (n := 2)).contDiffAt v v
  have h2 := TauCeti.leviForm_comp_apply (g := (WithLp.sndL 2 ℂ E F : WithLp 2 (E × F) → F))
    (b := zw) (contDiff_norm_sq ℂ).contDiffAt
    ((WithLp.sndL 2 ℂ E F).contDiff (n := 2)).contDiffAt v v
  rw [show f₁ = r ∘ (hartogsBaseProj E F : WithLp 2 (E × F) → E) from rfl, h1,
    show f₂ = (fun w : F ↦ ‖w‖ ^ 2) ∘ WithLp.sndL 2 ℂ E F from rfl, h2,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv, TauCeti.leviForm_norm_sq]
  simp [← Complex.ofReal_pow]
/-- **Levi form diagonal formula for `Complex.euclideanHartogsLiftFun`**. -/
theorem re_leviForm_euclideanHartogsLiftFun {n k : ℕ} {r : EuclideanSpace ℂ (Fin n) → ℝ}
    {zw : EuclideanSpace ℂ (Fin (n + k))}
    (hr : ContDiffAt ℝ 2 r (euclideanSplitCLE n k zw).fst)
    (v : EuclideanSpace ℂ (Fin (n + k))) :
    (TauCeti.leviForm (euclideanHartogsLiftFun k r) zw v v).re =
      (TauCeti.leviForm r (euclideanSplitCLE n k zw).fst (euclideanSplitCLE n k v).fst
        (euclideanSplitCLE n k v).fst).re + ‖(euclideanSplitCLE n k v).snd‖ ^ 2 := by
  let e1 := WithLp.fstL 2 ℝ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin k))
  let e2 := WithLp.sndL 2 ℝ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin k))
  have hl : ContDiffAt ℝ 2 (hartogsLiftFun (F := EuclideanSpace ℂ (Fin k)) r)
      (euclideanSplitCLE n k zw) :=
    (hr.comp _ (e1.contDiff (n := 2)).contDiffAt).add
      ((contDiff_norm_sq ℂ).contDiffAt.comp _ (e2.contDiff (n := 2)).contDiffAt)
  rw [euclideanHartogsLiftFun_def, TauCeti.leviForm_comp_apply hl
    ((euclideanSplitCLE n k).toContinuousLinearEquiv.contDiff (n := 2)).contDiffAt v v,
    show fderiv ℂ (euclideanSplitCLE n k) zw =
      (euclideanSplitCLE n k).toContinuousLinearEquiv.toContinuousLinearMap from
      (euclideanSplitCLE n k).toContinuousLinearEquiv.fderiv]
  exact re_leviForm_hartogsLiftFun hr (euclideanSplitCLE n k v)
/-- Strict plurisubharmonicity lifts under `Complex.hartogsLiftFun`. -/
theorem isStrictlyPlurisubharmonicAt_hartogsLiftFun {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] {r : E → ℝ}
    {zw : WithLp 2 (E × F)} (hr : ContDiffAt ℝ 2 r zw.fst)
    (hstrict : TauCeti.IsStrictlyPlurisubharmonicAt r zw.fst) :
    TauCeti.IsStrictlyPlurisubharmonicAt (hartogsLiftFun r) zw :=
  TauCeti.isStrictlyPlurisubharmonicAt_iff.mpr fun v hv ↦ by
    rw [re_leviForm_hartogsLiftFun hr v]
    by_cases hfst : v.fst = 0
    · simp only [hfst, map_zero, Complex.zero_re, zero_add]
      exact sq_pos_of_pos (norm_pos_iff.mpr
        fun h0 ↦ hv (WithLp.ofLp_injective 2 (Prod.ext hfst h0)))
    · exact add_pos_of_pos_of_nonneg
        (TauCeti.isStrictlyPlurisubharmonicAt_iff.mp hstrict v.fst hfst) (sq_nonneg _)
/-- Strict plurisubharmonicity lifts under `Complex.euclideanHartogsLiftFun`. -/
theorem isStrictlyPlurisubharmonicAt_euclideanHartogsLiftFun {n k : ℕ}
    {r : EuclideanSpace ℂ (Fin n) → ℝ} {zw : EuclideanSpace ℂ (Fin (n + k))}
    (hr : ContDiffAt ℝ 2 r (euclideanSplitCLE n k zw).fst)
    (hstrict : TauCeti.IsStrictlyPlurisubharmonicAt r (euclideanSplitCLE n k zw).fst) :
    TauCeti.IsStrictlyPlurisubharmonicAt (euclideanHartogsLiftFun k r) zw :=
  TauCeti.isStrictlyPlurisubharmonicAt_iff.mpr fun v hv ↦ by
    rw [re_leviForm_euclideanHartogsLiftFun hr v, ← re_leviForm_hartogsLiftFun hr]
    exact TauCeti.isStrictlyPlurisubharmonicAt_iff.mp
      (isStrictlyPlurisubharmonicAt_hartogsLiftFun hr hstrict) _
      ((map_ne_zero_iff _ (euclideanSplitCLE n k).injective).mpr hv)

private lemma convexOn_neg_inv_Iio : ConvexOn ℝ (Iio (0 : ℝ)) (fun t : ℝ ↦ (-t)⁻¹) := by
  refine ⟨convex_Iio 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [mem_Iio] at hx hy; simp only [smul_eq_mul]; set u := -x; set v := -y
  have hu : 0 < u := neg_pos.mpr hx; have hv : 0 < v := neg_pos.mpr hy
  have huv : 0 < a * u + b * v := by rcases lt_or_eq_of_le ha with _ | rfl <;> nlinarith
  rw [show -(a * x + b * y) = a * u + b * v by dsimp only [u, v]; ring,
    inv_le_iff_one_le_mul₀ huv, mul_comm]
  have h1 : a ^ 2 + b ^ 2 = 1 - 2 * a * b := by
    nlinarith [show (a + b) ^ 2 = 1 by rw [hab, one_pow]]
  have hcomb : (a * u + b * v) * (a * u⁻¹ + b * v⁻¹) = 1 + a * b * (u - v) ^ 2 / (u * v) := by
    field_simp [hu.ne', hv.ne']; linear_combination (u * v) * h1
  rw [hcomb]; linarith [show 0 ≤ a * b * (u - v) ^ 2 / (u * v) by positivity]

private lemma isPlurisubharmonicOn_neg_inv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {u : V → ℝ} {Ω : Set V} (hu_cont : ContinuousOn u Ω)
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω) (hu_neg : ∀ z ∈ Ω, u z < 0) :
    IsPlurisubharmonicOn (fun z ↦ (((-u z)⁻¹ : ℝ) : EReal)) Ω := by
  have hψc : ContinuousOn (fun z ↦ (-u z)⁻¹) Ω :=
    hu_cont.neg.inv₀ fun z hz ↦ (neg_pos.mpr (hu_neg z hz)).ne'
  refine (isPlurisubharmonicOn_coe_iff hψc).2 fun z hz v hD ↦ ?_
  have hγm (θ : ℝ) : z + circleMap 0 1 θ • v ∈ Ω :=
    hD ⟨circleMap 0 1 θ, sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ), rfl⟩
  have hγc : Continuous fun θ : ℝ ↦ u (z + circleMap 0 1 θ • v) :=
    hu_cont.comp_continuous (by fun_prop) hγm
  obtain ⟨θ₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr Real.two_pi_pos.le) hγc.continuousOn
  let M := u (z + circleMap 0 1 θ₀ • v); have hM : M < 0 := hu_neg _ (hγm θ₀)
  have hleM : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), u (z + circleMap 0 1 θ • v) ≤ M :=
    fun _ hθ ↦ hmax (Ioc_subset_Icc_self hθ)
  let μ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  have : IsFiniteMeasure μ := ⟨by
    simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    exact ENNReal.ofReal_lt_top⟩
  have : NeZero μ := ⟨fun h0 ↦ by
    have hv : μ univ = 0 := by rw [h0]; rfl
    simp [μ, Real.volume_Ioc] at hv; linarith [Real.two_pi_pos]⟩
  have hjensen := (convexOn_neg_inv_Iio.subset (fun t ht ↦ lt_of_le_of_lt ht hM)
    (convex_Iic M)).map_average_le (μ := μ)
    (continuousOn_neg.inv₀ fun t ht ↦ (neg_pos.mpr (lt_of_le_of_lt ht hM)).ne') isClosed_Iic
    (ae_restrict_of_forall_mem measurableSet_Ioc hleM) (hγc.intervalIntegrable 0 (2 * Real.pi)).1
    ((hψc.comp_continuous (by fun_prop) hγm).intervalIntegrable 0 (2 * Real.pi)).1
  have havg (f : V → ℝ) :
      ⨍ θ, f (z + circleMap 0 1 θ • v) ∂μ = Real.circleAverage (fun ζ ↦ f (z + ζ • v)) 0 1 := by
    rw [Real.circleAverage_def, average_eq,
      show μ.real univ = 2 * Real.pi by simp [μ, Measure.real, Real.volume_Ioc, Real.pi_pos.le],
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [havg u, havg (fun w ↦ (-u w)⁻¹)] at hjensen
  have havgM : Real.circleAverage (fun ζ ↦ u (z + ζ • v)) 0 1 ≤ M := by
    rw [← Real.circleAverage_const M (0 : ℂ) 1, Real.circleAverage_def, Real.circleAverage_def,
      smul_eq_mul, smul_eq_mul, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_on (hγc.intervalIntegrable 0 (2 * Real.pi)).1
      (continuous_const.intervalIntegrable 0 (2 * Real.pi)).1 measurableSet_Ioc hleM)
      (inv_nonneg.mpr Real.two_pi_pos.le)
  exact (inv_anti₀ (neg_pos.mpr (lt_of_le_of_lt havgM hM))
    (neg_le_neg (hu_psh.le_circleAverage hu_cont hz hD))).trans hjensen

/-- **Pseudoconvexity preservation for `Complex.hartogsDomain`**. -/
theorem isPseudoconvex_hartogsDomain {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ProperSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [ProperSpace F]
    {r : E → ℝ} (hr : Continuous r) (hb : IsBounded {z | r z < 0})
    (hpsh : IsPlurisubharmonicOn (fun z ↦ (r z : EReal)) {z | r z < 0}) :
    IsPseudoconvex (hartogsDomain F r) := by
  have : ProperSpace (WithLp 2 (E × F)) := properSpace_withLpProd
  let Ω : Set (WithLp 2 (E × F)) := hartogsDomain F r
  have huc := continuous_hartogsLiftFun (F := F) hr
  have hup : IsPlurisubharmonicOn (fun zw ↦ (hartogsLiftFun r zw : EReal)) Ω :=
    (isPlurisubharmonicOn_hartogsLiftFun hpsh).mono fun zw hzw ↦
      lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg ‖zw.snd‖)) hzw
  refine ⟨isOpen_hartogsDomain hr, fun zw ↦ (-hartogsLiftFun r zw)⁻¹,
    huc.continuousOn.neg.inv₀ fun _ hzw ↦ (neg_pos.mpr hzw).ne',
    isPlurisubharmonicOn_neg_inv huc.continuousOn hup fun _ hzw ↦ hzw, fun c ↦ ?_⟩
  by_cases hc : c ≤ 0
  · rw [show {zw ∈ Ω | (-hartogsLiftFun r zw)⁻¹ ≤ c} = ∅ from eq_empty_of_forall_notMem
      fun _ ⟨hzw, hle⟩ ↦ (inv_pos.mpr (neg_pos.mpr hzw)).not_ge (hle.trans hc)]
    exact isCompact_empty
  · push Not at hc
    have heq : {zw ∈ Ω | (-hartogsLiftFun r zw)⁻¹ ≤ c} =
        {zw : WithLp 2 (E × F) | hartogsLiftFun r zw ≤ -(c⁻¹)} := by
      ext zw; refine ⟨fun ⟨hzw, hle⟩ ↦ ?_, fun hle ↦ ?_⟩
      · have := (inv_le_comm₀ (neg_pos.mpr hzw) hc).mp hle
        change hartogsLiftFun r zw ≤ -c⁻¹; linarith
      · have hle' : hartogsLiftFun r zw ≤ -c⁻¹ := hle
        have hneg : hartogsLiftFun r zw < 0 :=
          lt_of_le_of_lt hle' (neg_lt_zero.mpr (inv_pos.mpr hc))
        exact ⟨hneg, (inv_le_comm₀ hc (neg_pos.mpr hneg)).mp (by linarith)⟩
    rw [heq]; exact Metric.isCompact_of_isClosed_isBounded (isClosed_Iic.preimage huc)
      ((isBounded_hartogsDomain hr hb).subset fun _ hzw ↦
        lt_of_le_of_lt hzw (neg_lt_zero.mpr (inv_pos.mpr hc)))

/-- **Pseudoconvexity preservation for `Complex.euclideanHartogsDomain`**. -/
theorem isPseudoconvex_euclideanHartogsDomain {n k : ℕ} {r : EuclideanSpace ℂ (Fin n) → ℝ}
    (hr : Continuous r) (hb : IsBounded {z | r z < 0})
    (hpsh : IsPlurisubharmonicOn (fun z ↦ (r z : EReal)) {z | r z < 0}) :
    IsPseudoconvex (euclideanHartogsDomain k r) := by
  rw [← isPseudoconvex_image_continuousLinearEquiv (euclideanSplitCLE n k).toContinuousLinearEquiv]
  change IsPseudoconvex (euclideanSplitCLE n k '' euclideanHartogsDomain k r)
  rw [image_euclideanSplitCLE_euclideanHartogsDomain]; exact isPseudoconvex_hartogsDomain hr hb hpsh

private lemma analyticOnNhd_snd_norm_sq (n k : ℕ) :
    AnalyticOnNhd ℝ
      (fun zw : EuclideanSpace ℂ (Fin (n + k)) ↦ ‖(euclideanSplitCLE n k zw).snd‖ ^ 2) univ := by
  have heq : (fun zw : EuclideanSpace ℂ (Fin (n + k)) ↦ ‖(euclideanSplitCLE n k zw).snd‖ ^ 2) =
      fun zw ↦ ∑ j : Fin k,
        (((Complex.reCLM.comp
          ((EuclideanSpace.proj (𝕜 := ℂ) (Fin.natAdd n j)).restrictScalars ℝ)) zw) ^ 2 +
         ((Complex.imCLM.comp
          ((EuclideanSpace.proj (𝕜 := ℂ) (Fin.natAdd n j)).restrictScalars ℝ)) zw) ^ 2) := by
    ext zw; rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simpa [sq, Complex.normSq_apply] using
      (Complex.normSq_eq_norm_sq (zw.ofLp (Fin.natAdd n j))).symm
  rw [heq]; refine Finset.analyticOnNhd_fun_sum Finset.univ fun j _ ↦ ?_
  let p := (EuclideanSpace.proj (𝕜 := ℂ) (Fin.natAdd n j)).restrictScalars ℝ
  exact (((Complex.reCLM.comp p).analyticOnNhd univ).pow 2).add
    (((Complex.imCLM.comp p).analyticOnNhd univ).pow 2)

/-- **Real-analytic boundary preservation** for `Complex.euclideanHartogsDomain`. -/
theorem hasRealAnalyticBoundary_euclideanHartogsDomain {n k : ℕ}
    {r : EuclideanSpace ℂ (Fin n) → ℝ} (hr : AnalyticOnNhd ℝ r univ)
    (hfr : frontier {z | r z < 0} = {z | r z = 0})
    (hfd : ∀ z, r z = 0 → fderiv ℝ r z ≠ 0) :
    HasRealAnalyticBoundary (euclideanHartogsDomain k r) := by
  have hrc : Continuous r := continuousOn_univ.mp hr.continuousOn
  have han : AnalyticOnNhd ℝ (euclideanHartogsLiftFun k r) univ :=
    (hr.comp (((euclideanBaseProj n k).restrictScalars ℝ).analyticOnNhd univ)
      (mapsTo_univ _ _)).add (analyticOnNhd_snd_norm_sq n k)
  refine ⟨isOpen_euclideanHartogsDomain hrc, fun p hp ↦ ?_⟩
  have hp0 : euclideanHartogsLiftFun k r p = 0 := by
    rwa [frontier_euclideanHartogsDomain_eq (k := k) hrc hfr] at hp
  exact ⟨univ, euclideanHartogsLiftFun k r, isOpen_univ, mem_univ p, han,
    fderiv_euclideanHartogsLiftFun_ne_zero (hr _ (mem_univ _)).differentiableAt hp0 (hfd _),
    by ext zw; simp⟩

/-- **Ball lift (polymorphic)**: lifting `z ↦ ‖z‖ ^ 2 - R ^ 2` (`0 ≤ R`) produces
`Metric.ball (0 : WithLp 2 (E × F)) R`. -/
theorem hartogsDomain_norm_sq_sub_sq {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {R : ℝ} (hR : 0 ≤ R) :
    hartogsDomain F (fun z : E ↦ ‖z‖ ^ 2 - R ^ 2) = Metric.ball (0 : WithLp 2 (E × F)) R := by
  ext zw; simp only [mem_hartogsDomain_iff, hartogsLiftFun_apply, mem_ball_zero_iff]
  rw [show ‖zw.fst‖ ^ 2 - R ^ 2 + ‖zw.snd‖ ^ 2 = ‖zw‖ ^ 2 - R ^ 2 by
    rw [WithLp.prod_norm_sq_eq_of_L2]; ring, sub_lt_zero, sq_lt_sq₀ (norm_nonneg zw) hR]

/-- **Ball lift (Euclidean)**: lifting `z ↦ ‖z‖ ^ 2 - R ^ 2` (`0 ≤ R`) produces
`Metric.ball (0 : EuclideanSpace ℂ (Fin (n + k))) R`. -/
theorem euclideanHartogsDomain_norm_sq_sub_sq (n k : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    euclideanHartogsDomain k (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z‖ ^ 2 - R ^ 2) =
      Metric.ball (0 : EuclideanSpace ℂ (Fin (n + k))) R := by
  ext zw
  have h : euclideanSplitCLE n k zw ∈ hartogsDomain (EuclideanSpace ℂ (Fin k))
      (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z‖ ^ 2 - R ^ 2) ↔
      zw ∈ euclideanHartogsDomain k (fun z ↦ ‖z‖ ^ 2 - R ^ 2) := Iff.rfl
  rw [← h, hartogsDomain_norm_sq_sub_sq hR, mem_ball_zero_iff, mem_ball_zero_iff,
    (euclideanSplitCLE n k).norm_map]

/-- **Holomorphic circular fiber invariance (polymorphic)**: any holomorphic map `G` on
`Complex.hartogsDomain F r` invariant under all `Complex.hartogsFiberRot E F θ` satisfies
`G zw = G (hartogsZeroSlice E F zw.fst)`. -/
theorem eq_comp_hartogsZeroSlice_of_fiberRot_invariant {E F W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    {r : E → ℝ} {G : WithLp 2 (E × F) → W} (hG : DifferentiableOn ℂ G (hartogsDomain F r))
    (hrot : ∀ θ : ℝ, ∀ zw ∈ hartogsDomain F r, G (hartogsFiberRot E F θ zw) = G zw)
    {zw : WithLp 2 (E × F)} (hzw : zw ∈ hartogsDomain F r) :
    G zw = G (hartogsZeroSlice E F zw.fst) := by
  let γ (ζ : ℂ) : WithLp 2 (E × F) := WithLp.toLp 2 (zw.fst, ζ • zw.snd)
  have hγd : Differentiable ℂ γ :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ E F).symm.differentiable.comp
      ((differentiable_const zw.fst).prodMk (differentiable_id.smul_const zw.snd))
  let δ := (-hartogsLiftFun r zw) / (2 * (‖zw.snd‖ ^ 2 + 1))
  have hδ0 : 0 < δ := div_pos (neg_pos.mpr hzw) (by positivity)
  let R := 1 + min 1 (δ / 3)
  have hR1 : 1 < R := by linarith [lt_min zero_lt_one (div_pos hδ0 three_pos)]
  have hγm : MapsTo γ (ball (0 : ℂ) R) (hartogsDomain F r) := fun ζ hζ ↦ by
    rw [mem_ball_zero_iff] at hζ
    have hR2 : R ^ 2 ≤ 1 + δ := by
      have := min_le_left (1 : ℝ) (δ / 3); have := min_le_right (1 : ℝ) (δ / 3)
      have := le_min zero_le_one (div_nonneg hδ0.le (by norm_num : (0 : ℝ) ≤ 3))
      dsimp only [R]; nlinarith
    have hζ2 : ‖ζ‖ ^ 2 ≤ 1 + δ := ((sq_le_sq₀ (norm_nonneg ζ) (by linarith)).mpr hζ.le).trans hR2
    simp only [mem_hartogsDomain_iff, hartogsLiftFun_apply, γ, WithLp.toLp_fst, WithLp.toLp_snd,
      norm_smul, mul_pow]
    have hmul : δ * ‖zw.snd‖ ^ 2 < -hartogsLiftFun r zw := by
      have := mul_lt_mul_of_pos_left
        (by linarith [sq_nonneg ‖zw.snd‖] : ‖zw.snd‖ ^ 2 < 2 * (‖zw.snd‖ ^ 2 + 1)) hδ0
      have : δ * (2 * (‖zw.snd‖ ^ 2 + 1)) = -hartogsLiftFun r zw :=
        div_mul_cancel₀ _ (by positivity)
      linarith
    simp only [hartogsLiftFun_apply] at hmul; nlinarith [sq_nonneg ‖zw.snd‖]
  have hcd : DifferentiableOn ℂ (G ∘ γ) (ball (0 : ℂ) R) := hG.comp hγd.differentiableOn hγm
  have hdc : DiffContOnCl ℂ (G ∘ γ) (ball (0 : ℂ) |(1 : ℝ)|) := by
    rw [abs_one]; have hcb := closedBall_subset_ball (x := (0 : ℂ)) hR1
    exact ⟨hcd.mono (ball_subset_closedBall.trans hcb),
      (closure_ball (0 : ℂ) one_ne_zero).symm ▸ (hcd.mono hcb).continuousOn⟩
  have hconst : Real.circleAverage (G ∘ γ) 0 1 = G zw := by
    have hpt (θ : ℝ) : (G ∘ γ) (circleMap 0 1 θ) = G zw := by
      change G (WithLp.toLp 2 (zw.fst, circleMap 0 1 θ • zw.snd)) = G zw
      rw [show circleMap 0 1 θ = Complex.exp ((θ : ℂ) * Complex.I) by simp [circleMap]]
      exact hrot θ zw hzw
    rw [Real.circleAverage_def]; simp_rw [hpt]
    rw [intervalIntegral.integral_const, sub_zero, smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne',
      one_smul]
  exact hconst.symm.trans (by simpa [γ, hartogsZeroSlice_def] using hdc.circleAverage)

/-- **Holomorphic circular fiber invariance (Euclidean)**. -/
theorem eq_comp_euclideanZeroSlice_of_fiberRot_invariant {n k : ℕ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    {r : EuclideanSpace ℂ (Fin n) → ℝ} {G : EuclideanSpace ℂ (Fin (n + k)) → W}
    (hG : DifferentiableOn ℂ G (euclideanHartogsDomain k r))
    (hrot : ∀ θ : ℝ, ∀ zw ∈ euclideanHartogsDomain k r, G (euclideanFiberRot n k θ zw) = G zw)
    {zw : EuclideanSpace ℂ (Fin (n + k))} (hzw : zw ∈ euclideanHartogsDomain k r) :
    G zw = G (euclideanZeroSlice n k (euclideanBaseProj n k zw)) := by
  let e := euclideanSplitCLE n k
  have hG' : DifferentiableOn ℂ (G ∘ e.symm) (hartogsDomain (EuclideanSpace ℂ (Fin k)) r) :=
    hG.comp e.symm.toContinuousLinearEquiv.differentiable.differentiableOn fun _ hp ↦ by
      simpa [mem_euclideanHartogsDomain_iff, euclideanHartogsLiftFun_def, e] using hp
  have hrot' (θ : ℝ) (p : WithLp 2 (EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin k)))
      (hp : p ∈ hartogsDomain (EuclideanSpace ℂ (Fin k)) r) :
      (G ∘ e.symm) (hartogsFiberRot _ _ θ p) = (G ∘ e.symm) p := by
    dsimp only [Function.comp_apply]
    rw [show e.symm (hartogsFiberRot _ _ θ p) = euclideanFiberRot n k θ (e.symm p) by
      simp [euclideanFiberRot_def, e]]
    exact hrot θ (e.symm p)
      (by simpa [mem_euclideanHartogsDomain_iff, euclideanHartogsLiftFun_def, e] using hp)
  simpa [e, euclideanZeroSlice_def, euclideanBaseProj_apply] using
    eq_comp_hartogsZeroSlice_of_fiberRot_invariant hG' hrot' (zw := e zw) hzw

end PermanenceProperties

/-! ### Sharpness Counterexamples (under standard Lean axioms) on `ℂ¹ → ℂ²` -/

section SharpnessCounterexamples

private lemma inner_self_re_eq_one {z : EuclideanSpace ℂ (Fin 1)} (hz : ‖z‖ = 1) :
    (inner ℂ z z).re = 1 := by rw [inner_self_eq_norm_sq_to_K, hz]; simp

/-- Smooth defining function `z ↦ (‖z‖ ^ 2 - 1) * (1 + 2 * ‖z‖ ^ 2)` of the open unit disc
`Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1` that is strictly concave at `0`. -/
noncomputable def concaveBallDefiningFun (z : EuclideanSpace ℂ (Fin 1)) : ℝ :=
  (‖z‖ ^ 2 - 1) * (1 + 2 * ‖z‖ ^ 2)
@[simp, grind =] theorem concaveBallDefiningFun_def (z : EuclideanSpace ℂ (Fin 1)) :
    concaveBallDefiningFun z = (‖z‖ ^ 2 - 1) * (1 + 2 * ‖z‖ ^ 2) := rfl
/-- `Complex.concaveBallDefiningFun` is smooth (`C^∞` over `ℝ`). -/
theorem contDiff_concaveBallDefiningFun : ContDiff ℝ ∞ concaveBallDefiningFun :=
  ((contDiff_norm_sq ℂ).sub contDiff_const).mul
    (contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℂ)))
/-- The strict sublevel set `{z | concaveBallDefiningFun z < 0}` is `Metric.ball 0 1`. -/
theorem sublevel_concaveBallDefiningFun_eq_ball :
    {z : EuclideanSpace ℂ (Fin 1) | concaveBallDefiningFun z < 0} =
      Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1 := by
  ext z; simp only [mem_ofPred_eq, concaveBallDefiningFun_def, mem_ball_zero_iff]
  have : 0 < 1 + 2 * ‖z‖ ^ 2 := by positivity
  exact ⟨fun h ↦ by nlinarith [norm_nonneg z, show ‖z‖ ^ 2 < 1 by nlinarith],
    fun h ↦ by nlinarith [norm_nonneg z, show ‖z‖ ^ 2 < 1 by nlinarith [norm_nonneg z]]⟩
/-- The zero locus of `Complex.concaveBallDefiningFun` coincides with
`frontier (Metric.ball 0 1)`. -/
theorem frontier_sublevel_concaveBallDefiningFun :
    frontier {z : EuclideanSpace ℂ (Fin 1) | concaveBallDefiningFun z < 0} =
      {z | concaveBallDefiningFun z = 0} := by
  rw [sublevel_concaveBallDefiningFun_eq_ball,
    frontier_ball (0 : EuclideanSpace ℂ (Fin 1)) one_ne_zero]
  ext z; simp only [mem_sphere_zero_iff_norm, mem_ofPred_eq, concaveBallDefiningFun_def]
  have : 0 < 1 + 2 * ‖z‖ ^ 2 := by positivity
  exact ⟨fun h ↦ by rw [h]; norm_num, fun h ↦ by
    have : ‖z‖ ^ 2 = 1 := by nlinarith
    nlinarith [norm_nonneg z]⟩
/-- The real Fréchet derivative of `Complex.concaveBallDefiningFun` does not vanish on
`frontier (Metric.ball 0 1)`. -/
theorem fderiv_concaveBallDefiningFun_ne_zero {z : EuclideanSpace ℂ (Fin 1)}
    (hz : z ∈ frontier (Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1)) :
    fderiv ℝ concaveBallDefiningFun z ≠ 0 := by
  have hz_norm : ‖z‖ = 1 := by
    rwa [frontier_ball (0 : EuclideanSpace ℂ (Fin 1)) one_ne_zero, mem_sphere_zero_iff_norm] at hz
  have hfd := ((hasFDerivAt_norm_sq_complex z).sub_const 1).mul
    (((hasFDerivAt_norm_sq_complex z).const_mul 2).const_add 1)
  intro h0; have hval := DFunLike.congr_fun (hfd.fderiv.symm.trans h0) z
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply, Complex.reCLM_apply,
    smul_eq_mul, zero_apply, hz_norm, inner_self_re_eq_one hz_norm] at hval; norm_num at hval

/-- **Sharpness Counterexample 1 (Levi negativity at a boundary point)**: at
`p₀ = EuclideanSpace.single 1 1 ∈ frontier (euclideanHartogsDomain 1 concaveBallDefiningFun)`,
`v₀ = euclideanZeroSlice 1 1 (EuclideanSpace.single 0 1)` is complex-tangential yet has Levi
diagonal `-1 < 0`. -/
theorem re_leviForm_euclideanHartogsLiftFun_concaveBallDefiningFun_neg :
    let p₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    let v₀ : EuclideanSpace ℂ (Fin 2) := euclideanZeroSlice 1 1 (EuclideanSpace.single 0 1)
    p₀ ∈ frontier (euclideanHartogsDomain 1 concaveBallDefiningFun) ∧
      (∀ c : ℂ, fderiv ℝ (euclideanHartogsLiftFun 1 concaveBallDefiningFun) p₀ (c • v₀) = 0) ∧
      (TauCeti.leviForm (euclideanHartogsLiftFun 1 concaveBallDefiningFun) p₀ v₀ v₀).re = -1 := by
  intro p₀ v₀
  have hp₀_fst : (euclideanSplitCLE 1 1 p₀).fst = 0 := by
    ext i; fin_cases i
    change (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)).ofLp (Fin.castAdd 1 (0 : Fin 1)) = 0; simp
  have hp₀_snd : (euclideanSplitCLE 1 1 p₀).snd = EuclideanSpace.single 0 1 := by
    ext j; fin_cases j
    change (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)).ofLp (Fin.natAdd 1 (0 : Fin 1)) = 1; simp
  have hp₀_fr : p₀ ∈ frontier (euclideanHartogsDomain 1 concaveBallDefiningFun) := by
    rw [frontier_euclideanHartogsDomain_eq contDiff_concaveBallDefiningFun.continuous
      frontier_sublevel_concaveBallDefiningFun]
    simp [euclideanHartogsLiftFun_apply, hp₀_fst, hp₀_snd]
  have hnsq0 : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin 1) ↦ ‖w‖ ^ 2)
      (0 : EuclideanSpace ℂ (Fin 1) →L[ℝ] ℝ) 0 := by
    simpa using hasFDerivAt_norm_sq_complex (0 : EuclideanSpace ℂ (Fin 1))
  have hfd_r0 : fderiv ℝ concaveBallDefiningFun 0 = 0 := by
    have h := ((hnsq0.sub_const 1).mul ((hnsq0.const_mul 2).const_add 1)).fderiv
    simpa [show ((fun x : EuclideanSpace ℂ (Fin 1) ↦ ‖x‖ ^ 2 - 1) * fun x ↦ 1 + 2 * ‖x‖ ^ 2) =
      concaveBallDefiningFun from funext fun _ ↦ rfl] using h
  have htan (c : ℂ) :
      fderiv ℝ (euclideanHartogsLiftFun 1 concaveBallDefiningFun) p₀ (c • v₀) = 0 := by
    have hdiff := hasFDerivAt_hartogsLiftFun (F := EuclideanSpace ℂ (Fin 1))
      (contDiff_concaveBallDefiningFun.differentiable (by simp) (euclideanSplitCLE 1 1 p₀).fst)
    have hcomp_fd := (hdiff.comp p₀ (linearIsometryEquivRestrictReal
      (euclideanSplitCLE 1 1)).toContinuousLinearEquiv.hasFDerivAt).fderiv
    have hev : (linearIsometryEquivRestrictReal (euclideanSplitCLE 1 1) (c • v₀)).snd = 0 := by
      change (euclideanSplitCLE 1 1 (c • v₀)).snd = 0
      rw [map_smul, WithLp.smul_snd, show v₀ = euclideanZeroSlice 1 1 (EuclideanSpace.single 0 1)
        from rfl, euclideanSplitCLE_euclideanZeroSlice, hartogsZeroSlice_snd, smul_zero]
    change fderiv ℝ (hartogsLiftFun concaveBallDefiningFun ∘ euclideanSplitCLE 1 1) p₀ (c • v₀) = 0
    rw [DFunLike.congr_fun hcomp_fd (c • v₀)]; simp [hp₀_fst, hfd_r0, hev]
  have hlevi_r0 (u : EuclideanSpace ℂ (Fin 1)) :
      (TauCeti.leviForm concaveBallDefiningFun 0 u u).re = -‖u‖ ^ 2 := by
    let φ (t : ℝ) := 2 * t ^ 2 - t - 1
    have hφ_eq : concaveBallDefiningFun = φ ∘ fun w : EuclideanSpace ℂ (Fin 1) ↦ ‖w‖ ^ 2 := by
      ext w; dsimp only [Function.comp_apply, φ, concaveBallDefiningFun]; ring
    have hφ_cd : ContDiffAt ℝ 2 φ 0 :=
      (((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_id).sub contDiff_const).contDiffAt
    have hφ_d : deriv φ 0 = -1 :=
      (((((hasDerivAt_pow 2 (0 : ℝ)).const_mul 2).sub (hasDerivAt_id 0)).sub_const 1).congr_deriv
        (by norm_num)).deriv
    have hc := TauCeti.leviForm_scalar_comp_apply (f := fun w : EuclideanSpace ℂ (Fin 1) ↦ ‖w‖ ^ 2)
      (x := 0) (by simpa using hφ_cd) (contDiff_norm_sq ℂ).contDiffAt u u
    rw [← hφ_eq, norm_zero, zero_pow two_ne_zero, hφ_d, hnsq0.fderiv,
      TauCeti.leviForm_norm_sq] at hc
    rw [show StrongDual.extendRCLike (𝕜 := ℂ) (0 : EuclideanSpace ℂ (Fin 1) →L[ℝ] ℝ) u = 0 by
      simp [StrongDual.extendRCLike_apply]] at hc
    simpa [← Complex.ofReal_pow] using congrArg Complex.re hc
  refine ⟨hp₀_fr, htan, ?_⟩
  rw [re_leviForm_euclideanHartogsLiftFun (n := 1) (k := 1)
    (contDiff_concaveBallDefiningFun.of_le (by simp)).contDiffAt v₀, hp₀_fst, hlevi_r0,
    show euclideanSplitCLE 1 1 v₀ =
      hartogsZeroSlice (EuclideanSpace ℂ (Fin 1)) (EuclideanSpace ℂ (Fin 1))
        (EuclideanSpace.single 0 1) from euclideanSplitCLE_euclideanZeroSlice 1 1 _,
    hartogsZeroSlice_fst, hartogsZeroSlice_snd]; simp [PiLp.norm_single]

/-- **Sharpness Counterexample 1 (failure of plurisubharmonicity on every neighborhood)**. -/
theorem not_isPlurisubharmonicOn_euclideanHartogsLiftFun_concaveBallDefiningFun
    {U : Set (EuclideanSpace ℂ (Fin 2))} (hU : IsOpen U)
    (hp₀ : (EuclideanSpace.single 1 1 : EuclideanSpace ℂ (Fin 2)) ∈ U) :
    ¬ IsPlurisubharmonicOn
        (fun zw ↦ (euclideanHartogsLiftFun 1 concaveBallDefiningFun zw : EReal)) U := by
  intro hpsh
  have hge := (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hU
    ((contDiff_euclideanHartogsLiftFun contDiff_concaveBallDefiningFun).of_le (by simp)).contDiffOn
    ).mp hpsh (EuclideanSpace.single 1 1) hp₀ (euclideanZeroSlice 1 1 (EuclideanSpace.single 0 1))
  linarith [re_leviForm_euclideanHartogsLiftFun_concaveBallDefiningFun_neg.2.2]

/-- Smooth defining function of `Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1` built via
`Real.smoothTransition` that is constant (`= -1 / 2`) on `Metric.ball 0 (1 / 2)` and equals
`‖z‖ ^ 2 - 1` on `{z | 1 / 2 ≤ ‖z‖ ^ 2}`. -/
noncomputable def flatBallDefiningFun (z : EuclideanSpace ℂ (Fin 1)) : ℝ :=
  (1 - Real.smoothTransition (4 * ‖z‖ ^ 2 - 1)) * (-1 / 2) +
    Real.smoothTransition (4 * ‖z‖ ^ 2 - 1) * (‖z‖ ^ 2 - 1)
@[simp, grind =] theorem flatBallDefiningFun_def (z : EuclideanSpace ℂ (Fin 1)) :
    flatBallDefiningFun z =
      (1 - Real.smoothTransition (4 * ‖z‖ ^ 2 - 1)) * (-1 / 2) +
        Real.smoothTransition (4 * ‖z‖ ^ 2 - 1) * (‖z‖ ^ 2 - 1) := rfl
/-- `Complex.flatBallDefiningFun` is smooth (`C^∞` over `ℝ`). -/
theorem contDiff_flatBallDefiningFun : ContDiff ℝ ∞ flatBallDefiningFun := by
  have hχ : ContDiff ℝ ∞ (fun z : EuclideanSpace ℂ (Fin 1) ↦
      Real.smoothTransition (4 * ‖z‖ ^ 2 - 1)) :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_norm_sq ℂ)).sub contDiff_const)
  exact ((contDiff_const.sub hχ).mul contDiff_const).add
    (hχ.mul ((contDiff_norm_sq ℂ).sub contDiff_const))
/-- On `Metric.ball 0 (1 / 2)`, `Complex.flatBallDefiningFun` equals `-1 / 2`. -/
theorem flatBallDefiningFun_eq_neg_half_of_mem_ball {z : EuclideanSpace ℂ (Fin 1)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) (1 / 2)) :
    flatBallDefiningFun z = -1 / 2 := by
  rw [mem_ball_zero_iff] at hz
  simp [flatBallDefiningFun_def,
    Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg z] : 4 * ‖z‖ ^ 2 - 1 ≤ 0)]
/-- For `1 / 2 ≤ ‖z‖ ^ 2`, `Complex.flatBallDefiningFun z = ‖z‖ ^ 2 - 1`. -/
theorem flatBallDefiningFun_eq_norm_sq_sub_one {z : EuclideanSpace ℂ (Fin 1)}
    (hz : 1 / 2 ≤ ‖z‖ ^ 2) : flatBallDefiningFun z = ‖z‖ ^ 2 - 1 := by
  simp [flatBallDefiningFun_def,
    Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 4 * ‖z‖ ^ 2 - 1)]
/-- The strict sublevel set `{z | flatBallDefiningFun z < 0}` is `Metric.ball 0 1`. -/
theorem sublevel_flatBallDefiningFun_eq_ball :
    {z : EuclideanSpace ℂ (Fin 1) | flatBallDefiningFun z < 0} =
      Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1 := by
  ext z; simp only [mem_ofPred_eq, mem_ball_zero_iff]; constructor
  · intro hlt; by_contra hge; push Not at hge
    rw [flatBallDefiningFun_eq_norm_sq_sub_one (by nlinarith [norm_nonneg z])] at hlt
    nlinarith [norm_nonneg z]
  · intro hlt; have : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    have := Real.smoothTransition.nonneg (4 * ‖z‖ ^ 2 - 1)
    have := Real.smoothTransition.le_one (4 * ‖z‖ ^ 2 - 1)
    rw [flatBallDefiningFun_def]; nlinarith
/-- The zero locus of `Complex.flatBallDefiningFun` coincides with `frontier (Metric.ball 0 1)`. -/
theorem frontier_sublevel_flatBallDefiningFun :
    frontier {z : EuclideanSpace ℂ (Fin 1) | flatBallDefiningFun z < 0} =
      {z | flatBallDefiningFun z = 0} := by
  rw [sublevel_flatBallDefiningFun_eq_ball,
    frontier_ball (0 : EuclideanSpace ℂ (Fin 1)) one_ne_zero]
  ext z; simp only [mem_sphere_zero_iff_norm, mem_ofPred_eq]; constructor
  · intro h; rw [flatBallDefiningFun_eq_norm_sq_sub_one (by rw [h]; norm_num), h]; norm_num
  · intro h0; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (ne_of_lt (by rwa [← mem_ball_zero_iff, ← sublevel_flatBallDefiningFun_eq_ball] at hlt :
        flatBallDefiningFun z < 0)) h0
    · rw [flatBallDefiningFun_eq_norm_sq_sub_one (by nlinarith [norm_nonneg z])] at h0
      nlinarith [norm_nonneg z]
/-- The real Fréchet derivative of `Complex.flatBallDefiningFun` does not vanish on
`frontier (Metric.ball 0 1)`. -/
theorem fderiv_flatBallDefiningFun_ne_zero {z : EuclideanSpace ℂ (Fin 1)}
    (hz : z ∈ frontier (Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1)) :
    fderiv ℝ flatBallDefiningFun z ≠ 0 := by
  have hz_norm : ‖z‖ = 1 := by
    rwa [frontier_ball (0 : EuclideanSpace ℂ (Fin 1)) one_ne_zero, mem_sphere_zero_iff_norm] at hz
  have hev : flatBallDefiningFun =ᶠ[𝓝 z] fun w : EuclideanSpace ℂ (Fin 1) ↦ ‖w‖ ^ 2 - 1 := by
    filter_upwards [(isOpen_Ioi.preimage (continuous_norm.pow 2)).mem_nhds
      (by rw [hz_norm]; norm_num : (1 / 2 : ℝ) < ‖z‖ ^ 2)] with w hw
    exact flatBallDefiningFun_eq_norm_sq_sub_one hw.le
  rw [hev.fderiv_eq]; intro h0
  have hval := DFunLike.congr_fun
    (((hasFDerivAt_norm_sq_complex z).sub_const 1).fderiv.symm.trans h0) z
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    innerSL_apply_apply, Complex.reCLM_apply, smul_eq_mul, zero_apply,
    inner_self_re_eq_one hz_norm] at hval; norm_num at hval

/-- **Sharpness Counterexample 2 (embedded open complex disc in the frontier)**. -/
theorem disc_subset_frontier_euclideanHartogsDomain_flatBallDefiningFun :
    let p₀ : EuclideanSpace ℂ (Fin 2) :=
      ((Real.sqrt (1 / 2) : ℝ) : ℂ) • EuclideanSpace.single 1 1
    let γ : ℂ → EuclideanSpace ℂ (Fin 2) := fun ζ ↦ p₀ + ζ • EuclideanSpace.single 0 1
    γ '' Metric.ball (0 : ℂ) (1 / 2) ⊆
      frontier (euclideanHartogsDomain 1 flatBallDefiningFun) := by
  intro p₀ γ; rintro _ ⟨ζ, hζ, rfl⟩
  rw [frontier_euclideanHartogsDomain_eq contDiff_flatBallDefiningFun.continuous
    frontier_sublevel_flatBallDefiningFun]
  have hfst : (euclideanSplitCLE 1 1 (γ ζ)).fst = ζ • EuclideanSpace.single 0 1 := by
    ext i; fin_cases i
    change (p₀ + ζ • EuclideanSpace.single (0 : Fin 2) (1 : ℂ)).ofLp (Fin.castAdd 1 (0 : Fin 1)) = _
    simp [p₀]
  have hsnd : (euclideanSplitCLE 1 1 (γ ζ)).snd =
      ((Real.sqrt (1 / 2) : ℝ) : ℂ) • EuclideanSpace.single 0 1 := by
    ext j; fin_cases j
    change (p₀ + ζ • EuclideanSpace.single (0 : Fin 2) (1 : ℂ)).ofLp (Fin.natAdd 1 (0 : Fin 1)) = _
    simp [p₀]
  have hfb : (euclideanSplitCLE 1 1 (γ ζ)).fst ∈
      Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) (1 / 2) := by
    rw [mem_ball_zero_iff, hfst, norm_smul, PiLp.norm_single, norm_one, mul_one]
    exact mem_ball_zero_iff.mp hζ
  have hsq : ‖(euclideanSplitCLE 1 1 (γ ζ)).snd‖ ^ 2 = 1 / 2 := by
    rw [hsnd, norm_smul, PiLp.norm_single, norm_one, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
  simp only [mem_ofPred_eq, euclideanHartogsLiftFun_apply,
    flatBallDefiningFun_eq_neg_half_of_mem_ball hfb, hsq]; ring

/-- **Sharpness Counterexample 2 (failure of finite D'Angelo `1`-type for every `M : ℝ`)**. -/
theorem not_hasDAngeloOneTypeAtMost_euclideanHartogsDomain_flatBallDefiningFun (M : ℝ) :
    ¬ HasDAngeloOneTypeAtMost (euclideanHartogsDomain 1 flatBallDefiningFun)
        (((Real.sqrt (1 / 2) : ℝ) : ℂ) • EuclideanSpace.single 1 1) M := by
  let p₀ : EuclideanSpace ℂ (Fin 2) := ((Real.sqrt (1 / 2) : ℝ) : ℂ) • EuclideanSpace.single 1 1
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let γ (ζ : ℂ) : EuclideanSpace ℂ (Fin 2) := p₀ + ζ • e₀
  rintro ⟨U, ρ, hdef, hbound⟩
  have he₀ : e₀ ≠ 0 := fun h0 ↦ by
    simpa [e₀] using congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x.ofLp 0) h0
  have hγa : AnalyticAt ℂ γ 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hγ0 : γ 0 = p₀ := by simp [γ]
  have hord : analyticOrderAt (fun ζ ↦ γ ζ - p₀) 0 = (1 : ℕ∞) :=
    (hγa.sub analyticAt_const).analyticOrderAt_eq_natCast.mpr
      ⟨fun _ ↦ e₀, analyticAt_const, he₀, Filter.Eventually.of_forall fun ζ ↦ by
        change p₀ + ζ • e₀ - p₀ = (ζ - 0) ^ 1 • e₀; rw [add_sub_cancel_left, sub_zero, pow_one]⟩
  have hργ : (ρ ∘ γ) =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards
      [hγa.continuousAt.eventually (by rw [hγ0]; exact hdef.isOpen.mem_nhds hdef.mem_nhd),
       isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))] with ζ hζU hζb
    exact (hdef.mem_frontier_iff hζU).mp
      (disc_subset_frontier_euclideanHartogsDomain_flatBallDefiningFun ⟨ζ, hζb, rfl⟩)
  obtain ⟨k, hk⟩ := exists_nat_gt M
  have hle := hbound γ hγa hγ0 (by rw [hord]; exact ENat.natCast_ne_top 1) k
    ((Asymptotics.isBigO_zero (fun ζ : ℂ ↦ ‖ζ‖ ^ k) (𝓝 (0 : ℂ))).congr' hργ.symm EventuallyEq.rfl)
  rw [show analyticOrderNatAt (fun ζ ↦ γ ζ - p₀) 0 = 1 by rw [analyticOrderNatAt, hord]; rfl] at hle
  simp only [Nat.cast_one, mul_one] at hle; linarith

end SharpnessCounterexamples

end Complex
