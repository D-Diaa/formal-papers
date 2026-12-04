module

public import PaperLib.Optimization.ScaledRelativeGraph.Arc
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# SRG Minkowski Arithmetic, Completions, and Restricted-Domain Calculus

Extended-complex Minkowski arithmetic (`OnePoint.extAdd`, `OnePoint.extMul`, `OnePoint.addSet`,
`OnePoint.mulSet`), extended metric and SRG radius (`OnePoint.extDist`, `OnePoint.setDist`,
`OnePoint.srgRadius`), complex chords and arc/chord completions (`Complex.chordSeg`,
`Complex.chordCompletion`, `Complex.rightArcCompletion`, `Complex.leftArcCompletion`,
`Complex.improvedSum`, `Complex.improvedProd`, `OnePoint.chordCompletionSet`,
`OnePoint.rightArcCompletionSet`, `OnePoint.leftArcCompletionSet`, `OnePoint.improvedSumSet`,
`OnePoint.improvedProdSet`), restricted-domain operator calculus (`MonotoneOperator.srgOn`,
`MonotoneOperator.sgOn`) including the Ryu–Hannah–Yin sum and composition rules, incremental and
non-incremental gain-radius identities, and sharpness witnesses on `EuclideanSpace`.
-/

public section

open ComplexConjugate Set
open scoped InnerProductSpace NNReal Real ENNReal

/-! ### Extended Complex Minkowski Arithmetic and Distance -/

namespace OnePoint
/-- Extended complex addition on `OnePoint ℂ`, sending `(a, b)` to `a + b` and `∞` inputs to
`∞`. -/
noncomputable def extAdd (z w : OnePoint ℂ) : OnePoint ℂ :=
  OnePoint.rec infty (fun a : ℂ ↦ OnePoint.rec infty (fun b : ℂ ↦ ((a + b : ℂ) : OnePoint ℂ)) w) z
theorem extAdd_def (z w : OnePoint ℂ) : extAdd z w = OnePoint.rec infty
    (fun a : ℂ ↦ OnePoint.rec infty (fun b : ℂ ↦ ((a + b : ℂ) : OnePoint ℂ)) w) z := by rfl
@[simp, grind =] theorem extAdd_coe (a b : ℂ) :
    extAdd (a : OnePoint ℂ) (b : OnePoint ℂ) = ((a + b : ℂ) : OnePoint ℂ) := by rfl
@[simp, grind =] theorem extAdd_infty_left (w : OnePoint ℂ) : extAdd infty w = infty := by rfl
@[simp, grind =] theorem extAdd_infty_right (z : OnePoint ℂ) : extAdd z infty = infty := by
  induction z using OnePoint.rec <;> rfl
theorem extAdd_comm (z w : OnePoint ℂ) : extAdd z w = extAdd w z := by
  induction z using OnePoint.rec <;> induction w using OnePoint.rec <;> simp [add_comm]
theorem extAdd_assoc (x y z : OnePoint ℂ) : extAdd (extAdd x y) z = extAdd x (extAdd y z) := by
  induction x using OnePoint.rec <;> induction y using OnePoint.rec <;>
    induction z using OnePoint.rec <;> simp [add_assoc]
@[simp] theorem extAdd_eq_infty_iff {z w : OnePoint ℂ} :
    extAdd z w = infty ↔ z = infty ∨ w = infty := by
  induction z using OnePoint.rec <;> induction w using OnePoint.rec <;> simp
/-- Extended complex multiplication on `OnePoint ℂ`, sending `(a, b)` to `a * b` and `∞` inputs to
`∞` (so `0 * ∞ = ∞` and `∞ * ∞ = ∞`). -/
noncomputable def extMul (z w : OnePoint ℂ) : OnePoint ℂ :=
  OnePoint.rec infty (fun a : ℂ ↦ OnePoint.rec infty (fun b : ℂ ↦ ((a * b : ℂ) : OnePoint ℂ)) w) z
theorem extMul_def (z w : OnePoint ℂ) : extMul z w = OnePoint.rec infty
    (fun a : ℂ ↦ OnePoint.rec infty (fun b : ℂ ↦ ((a * b : ℂ) : OnePoint ℂ)) w) z := by rfl
@[simp, grind =] theorem extMul_coe (a b : ℂ) :
    extMul (a : OnePoint ℂ) (b : OnePoint ℂ) = ((a * b : ℂ) : OnePoint ℂ) := by rfl
@[simp, grind =] theorem extMul_infty_left (w : OnePoint ℂ) : extMul infty w = infty := by rfl
@[simp, grind =] theorem extMul_infty_right (z : OnePoint ℂ) : extMul z infty = infty := by
  induction z using OnePoint.rec <;> rfl
theorem extMul_comm (z w : OnePoint ℂ) : extMul z w = extMul w z := by
  induction z using OnePoint.rec <;> induction w using OnePoint.rec <;> simp [mul_comm]
theorem extMul_assoc (x y z : OnePoint ℂ) : extMul (extMul x y) z = extMul x (extMul y z) := by
  induction x using OnePoint.rec <;> induction y using OnePoint.rec <;>
    induction z using OnePoint.rec <;> simp [mul_assoc]
@[simp] theorem extMul_eq_infty_iff {z w : OnePoint ℂ} :
    extMul z w = infty ↔ z = infty ∨ w = infty := by
  induction z using OnePoint.rec <;> induction w using OnePoint.rec <;> simp
/-- Extended inversion distributes over `extMul` away from the indeterminate `{0, ∞}` pairs. -/
theorem extInv_extMul {z w : OnePoint ℂ}
    (hzw : ¬ (z = ((0 : ℂ) : OnePoint ℂ) ∧ w = infty))
    (hwz : ¬ (z = infty ∧ w = ((0 : ℂ) : OnePoint ℂ))) :
    extInv (extMul z w) = extMul (extInv z) (extInv w) := by
  induction z using OnePoint.rec <;> induction w using OnePoint.rec
  · simp
  · rename_i b; simp [extInv_coe_of_ne_zero (fun (h : b = 0) ↦ hwz ⟨rfl, by simp [h]⟩)]
  · rename_i a; simp [extInv_coe_of_ne_zero (fun (h : a = 0) ↦ hzw ⟨by simp [h], rfl⟩)]
  · rename_i a b; rcases eq_or_ne a 0 with rfl | ha <;> rcases eq_or_ne b 0 with rfl | hb <;>
      simp [extInv_coe_of_ne_zero, *, mul_comm]
theorem extInv_extMul_zero_infty_ne :
    extInv (extMul ((0 : ℂ) : OnePoint ℂ) infty) ≠
      extMul (extInv ((0 : ℂ) : OnePoint ℂ)) (extInv infty) := by simp
private lemma infty_mem_image2_ext {f : OnePoint ℂ → OnePoint ℂ → OnePoint ℂ}
    (hiff : ∀ z w, f z w = infty ↔ z = infty ∨ w = infty)
    {A B : Set (OnePoint ℂ)} (hA : A.Nonempty) (hB : B.Nonempty) :
    infty ∈ Set.image2 f A B ↔ infty ∈ A ∨ infty ∈ B := by
  simp only [Set.mem_image2, hiff]
  exact ⟨fun ⟨_, ha, _, hb, h⟩ ↦ h.elim (fun hx ↦ Or.inl (hx ▸ ha)) (fun hy ↦ Or.inr (hy ▸ hb)),
    fun h ↦ h.elim (fun hA' ↦ let ⟨b, hb⟩ := hB; ⟨_, hA', b, hb, Or.inl rfl⟩)
      (fun hB' ↦ let ⟨a, ha⟩ := hA; ⟨a, ha, _, hB', Or.inr rfl⟩)⟩
private lemma coe_mem_image2_ext {f : OnePoint ℂ → OnePoint ℂ → OnePoint ℂ} {g : ℂ → ℂ → ℂ}
    (hcoe : ∀ a b : ℂ, f (a : OnePoint ℂ) (b : OnePoint ℂ) = ((g a b : ℂ) : OnePoint ℂ))
    (hinfL : ∀ w, f infty w = infty) (hinfR : ∀ z, f z infty = infty)
    {A B : Set (OnePoint ℂ)} {w : ℂ} : (w : OnePoint ℂ) ∈ Set.image2 f A B ↔
      ∃ a ∈ finitePart A, ∃ b ∈ finitePart B, g a b = w := by
  simp only [Set.mem_image2, mem_finitePart_iff]
  refine ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ ?_, fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, ha, b, hb, by simp [hcoe, h]⟩⟩
  induction x using OnePoint.rec <;> [simp [hinfL] at hxy;
    (induction y using OnePoint.rec <;> [simp [hinfR] at hxy;
      exact ⟨_, hx, _, hy, coe_eq_coe.mp ((hcoe _ _).symm.trans hxy)⟩])]
/-- Minkowski sum `A + B = {extAdd a b | a ∈ A, b ∈ B}` of subsets of `OnePoint ℂ`. -/
noncomputable def addSet (A B : Set (OnePoint ℂ)) : Set (OnePoint ℂ) := Set.image2 extAdd A B
theorem addSet_def (A B : Set (OnePoint ℂ)) : addSet A B = Set.image2 extAdd A B := by rfl
@[simp, grind =] theorem mem_addSet_iff {A B : Set (OnePoint ℂ)} {z : OnePoint ℂ} :
    z ∈ addSet A B ↔ ∃ a ∈ A, ∃ b ∈ B, extAdd a b = z := by exact Iff.rfl
@[simp] theorem addSet_empty_right (A : Set (OnePoint ℂ)) : addSet A ∅ = ∅ := by ext; simp
theorem infty_mem_addSet_iff {A B : Set (OnePoint ℂ)} (hA : A.Nonempty) (hB : B.Nonempty) :
    infty ∈ addSet A B ↔ infty ∈ A ∨ infty ∈ B :=
  infty_mem_image2_ext (fun _ _ ↦ extAdd_eq_infty_iff) hA hB
theorem coe_mem_addSet_iff {A B : Set (OnePoint ℂ)} {w : ℂ} :
    (w : OnePoint ℂ) ∈ addSet A B ↔ ∃ a ∈ finitePart A, ∃ b ∈ finitePart B, a + b = w :=
  coe_mem_image2_ext extAdd_coe extAdd_infty_left extAdd_infty_right
/-- Minkowski product `A * B = {extMul a b | a ∈ A, b ∈ B}` of subsets of `OnePoint ℂ`. -/
noncomputable def mulSet (A B : Set (OnePoint ℂ)) : Set (OnePoint ℂ) := Set.image2 extMul A B
theorem mulSet_def (A B : Set (OnePoint ℂ)) : mulSet A B = Set.image2 extMul A B := by rfl
@[simp, grind =] theorem mem_mulSet_iff {A B : Set (OnePoint ℂ)} {z : OnePoint ℂ} :
    z ∈ mulSet A B ↔ ∃ a ∈ A, ∃ b ∈ B, extMul a b = z := by exact Iff.rfl
theorem infty_mem_mulSet_iff {A B : Set (OnePoint ℂ)} (hA : A.Nonempty) (hB : B.Nonempty) :
    infty ∈ mulSet A B ↔ infty ∈ A ∨ infty ∈ B :=
  infty_mem_image2_ext (fun _ _ ↦ extMul_eq_infty_iff) hA hB
theorem coe_mem_mulSet_iff {A B : Set (OnePoint ℂ)} {w : ℂ} :
    (w : OnePoint ℂ) ∈ mulSet A B ↔ ∃ a ∈ finitePart A, ∃ b ∈ finitePart B, a * b = w :=
  coe_mem_image2_ext extMul_coe extMul_infty_left extMul_infty_right
/-- Extended distance on `OnePoint ℂ`: `0` on `(∞, ∞)`, `ENNReal.ofReal ‖a - b‖` on finite
points, and `⊤` between a finite point and `∞`. -/
noncomputable def extDist (z w : OnePoint ℂ) : ℝ≥0∞ :=
  OnePoint.rec (OnePoint.rec 0 (fun _ : ℂ ↦ ⊤) w)
    (fun a : ℂ ↦ OnePoint.rec ⊤ (fun b : ℂ ↦ ENNReal.ofReal ‖a - b‖) w) z
theorem extDist_def (z w : OnePoint ℂ) : extDist z w = OnePoint.rec
    (OnePoint.rec 0 (fun _ : ℂ ↦ ⊤) w)
    (fun a : ℂ ↦ OnePoint.rec ⊤ (fun b : ℂ ↦ ENNReal.ofReal ‖a - b‖) w) z := by rfl
@[simp, grind =] theorem extDist_infty_infty : extDist infty infty = 0 := by rfl
@[simp, grind =] theorem extDist_infty_coe (b : ℂ) : extDist infty (b : OnePoint ℂ) = ⊤ := by rfl
@[simp, grind =] theorem extDist_coe_infty (a : ℂ) : extDist (a : OnePoint ℂ) infty = ⊤ := by rfl
@[simp, grind =] theorem extDist_coe_coe (a b : ℂ) :
    extDist (a : OnePoint ℂ) (b : OnePoint ℂ) = ENNReal.ofReal ‖a - b‖ := by rfl
theorem extDist_comm (z w : OnePoint ℂ) : extDist z w = extDist w z := by
  induction z using OnePoint.rec <;> induction w using OnePoint.rec <;> simp [norm_sub_rev]
theorem extDist_triangle (x y z : OnePoint ℂ) : extDist x z ≤ extDist x y + extDist y z := by
  induction x using OnePoint.rec <;> induction y using OnePoint.rec <;>
    induction z using OnePoint.rec <;> simp only [extDist_infty_infty, extDist_infty_coe,
      extDist_coe_infty, extDist_coe_coe, add_zero, le_refl, le_top, top_add, add_top]
  rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_sub_le_norm_sub_add_norm_sub _ _ _)
/-- Extended distance between two subsets `A, B ⊆ OnePoint ℂ`. -/
noncomputable def setDist (A B : Set (OnePoint ℂ)) : ℝ≥0∞ := ⨅ a ∈ A, ⨅ b ∈ B, extDist a b
theorem setDist_def (A B : Set (OnePoint ℂ)) :
    setDist A B = ⨅ a ∈ A, ⨅ b ∈ B, extDist a b := by rfl
theorem le_setDist_iff {A B : Set (OnePoint ℂ)} {r : ℝ≥0∞} :
    r ≤ setDist A B ↔ ∀ a ∈ A, ∀ b ∈ B, r ≤ extDist a b := by simp only [setDist_def, le_iInf_iff]
theorem setDist_le_extDist {A B : Set (OnePoint ℂ)} {a b : OnePoint ℂ} (ha : a ∈ A) (hb : b ∈ B) :
    setDist A B ≤ extDist a b := le_setDist_iff.mp le_rfl a ha b hb
/-- SRG radius `r_min(S) = ⨆ z ∈ S, extDist z 0` of a subset `S ⊆ OnePoint ℂ`. -/
noncomputable def srgRadius (S : Set (OnePoint ℂ)) : ℝ≥0∞ :=
  ⨆ z ∈ S, extDist z ((0 : ℂ) : OnePoint ℂ)
theorem srgRadius_def (S : Set (OnePoint ℂ)) :
    srgRadius S = ⨆ z ∈ S, extDist z ((0 : ℂ) : OnePoint ℂ) := by rfl
theorem srgRadius_le_iff {S : Set (OnePoint ℂ)} {r : ℝ≥0∞} :
    srgRadius S ≤ r ↔ ∀ z ∈ S, extDist z ((0 : ℂ) : OnePoint ℂ) ≤ r := by
  simp only [srgRadius_def, iSup_le_iff]
theorem extDist_zero_le_srgRadius {S : Set (OnePoint ℂ)} {z : OnePoint ℂ} (hz : z ∈ S) :
    extDist z ((0 : ℂ) : OnePoint ℂ) ≤ srgRadius S := srgRadius_le_iff.mp le_rfl z hz
/-- If `S` lies in the closed disk of radius `R` around `0`, then
`srgRadius S ≤ ENNReal.ofReal R`. -/
theorem srgRadius_le_of_subset_closedBall {S : Set (OnePoint ℂ)} {R : ℝ}
    (hS : S ⊆ ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (0 : ℂ) R) :
    srgRadius S ≤ ENNReal.ofReal R := srgRadius_le_iff.mpr fun _ hz ↦ by
  obtain ⟨_, hw, rfl⟩ := hS hz; rw [Metric.mem_closedBall, dist_zero_right] at hw
  simpa [extDist_coe_coe, sub_zero] using ENNReal.ofReal_le_ofReal hw
/-- An SRG set has finite radius iff it excludes `∞` and its finite part is norm-bounded. -/
theorem srgRadius_lt_top_iff {S : Set (OnePoint ℂ)} :
    srgRadius S < ⊤ ↔ infty ∉ S ∧ ∃ R : ℝ, finitePart S ⊆ Metric.closedBall (0 : ℂ) R :=
  ⟨fun hlt ↦ ⟨fun h ↦ hlt.not_ge (by simpa using extDist_zero_le_srgRadius h),
      (srgRadius S).toReal, fun w hw ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, ← ENNReal.ofReal_le_ofReal_iff
          ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hlt.ne]
        simpa [extDist_coe_coe, sub_zero] using extDist_zero_le_srgRadius (S := S) hw⟩,
   fun ⟨hinf, R, hR⟩ ↦ (srgRadius_le_of_subset_closedBall (R := R) fun z hz ↦ by
      induction z using OnePoint.rec <;> [exact absurd hz hinf; exact ⟨_, hR hz, rfl⟩]).trans_lt
      ENNReal.ofReal_lt_top⟩
/-- Feedback-gain separation bound: if `r > 0` and `ENNReal.ofReal r ≤ setDist S₁⁻¹ (-S₂)`, then
`srgRadius ((S₁⁻¹ + S₂)⁻¹) ≤ ENNReal.ofReal r⁻¹`. -/
theorem srgRadius_invSet_addSet_le_of_setDist_ge {S₁ S₂ : Set (OnePoint ℂ)} {r : ℝ} (hr : 0 < r)
    (hdist : ENNReal.ofReal r ≤ setDist (invSet S₁) (smulRealSet (-1) S₂)) :
    srgRadius (invSet (addSet (invSet S₁) S₂)) ≤ ENNReal.ofReal r⁻¹ := by
  refine srgRadius_le_iff.mpr fun z hz ↦ ?_
  obtain ⟨a, ha, b, hb, hab⟩ := mem_addSet_iff.mp (mem_invSet_iff.mp hz)
  induction a using OnePoint.rec <;> induction b using OnePoint.rec
  case coe.coe a₀ b₀ =>
    have hbn : ((-b₀ : ℂ) : OnePoint ℂ) ∈ smulRealSet (-1) S₂ :=
      (coe_mem_smulRealSet_iff (by norm_num : (-1 : ℝ) ≠ 0)).mpr (by simpa using hb)
    have hrle : r ≤ ‖a₀ + b₀‖ := (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp <| by
      simpa [extDist_coe_coe, sub_neg_eq_add] using hdist.trans (setDist_le_extDist ha hbn)
    have h1 := congrArg extInv hab
    rw [extInv_extInv, extAdd_coe,
      extInv_coe_of_ne_zero fun h0 ↦ hr.not_ge (by simpa [h0] using hrle)] at h1
    simpa [← h1, extDist_coe_coe, sub_zero, norm_inv] using
      ENNReal.ofReal_le_ofReal (inv_anti₀ hr hrle)
  all_goals simp [extInv_eq_infty_iff.mp (by simpa using hab.symm : extInv z = infty)]
end OnePoint

/-! ### Complex Chords, Completions, and Improved Sum/Product Bounds -/

namespace Complex
/-- Line segment `[z, conj z] = {t • z + (1 - t) • conj z | t ∈ [0, 1]}` between `z` and `conj z`.
-/
noncomputable def chordSeg (z : ℂ) : Set ℂ :=
  {w | ∃ t ∈ Set.Icc (0 : ℝ) 1, w = t • z + (1 - t) • conj z}
theorem chordSeg_def (z : ℂ) :
    chordSeg z = {w | ∃ t ∈ Set.Icc (0 : ℝ) 1, w = t • z + (1 - t) • conj z} := by rfl
@[simp, grind =] theorem mem_chordSeg_iff {z w : ℂ} :
    w ∈ chordSeg z ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, w = t • z + (1 - t) • conj z := Iff.rfl
/-- Characterization of `chordSeg z` as `{w | w.re = z.re ∧ |w.im| ≤ |z.im|}`. -/
theorem mem_chordSeg_iff_re_eq_and_abs_im_le {z w : ℂ} :
    w ∈ chordSeg z ↔ w.re = z.re ∧ |w.im| ≤ |z.im| := by
  rw [mem_chordSeg_iff]; refine ⟨fun ⟨t, ⟨ht0, ht1⟩, hw⟩ ↦ ?_, fun ⟨hre, him⟩ ↦ ?_⟩
  · subst hw; refine ⟨by simp [Complex.real_smul]; ring, ?_⟩
    rw [show (t • z + (1 - t) • conj z).im = (2 * t - 1) * z.im by simp [Complex.real_smul]; ring,
      abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
  · rcases eq_or_ne z.im 0 with hz0 | hzne
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, Complex.ext (by simp [hre]) (by simpa [hz0] using him)⟩
    · have hb := abs_le.mp (abs_div w.im z.im ▸ (div_le_one (abs_pos.mpr hzne)).mpr him)
      refine ⟨(1 + w.im / z.im) / 2, ⟨by linarith, by linarith⟩, Complex.ext
        (by simp [Complex.real_smul, hre]; ring) (by simp [Complex.real_smul]; field_simp; ring)⟩
theorem self_mem_chordSeg (z : ℂ) : z ∈ chordSeg z := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
theorem conj_mem_chordSeg (z : ℂ) : conj z ∈ chordSeg z := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
theorem re_mem_chordSeg (z : ℂ) : ((z.re : ℝ) : ℂ) ∈ chordSeg z :=
  mem_chordSeg_iff_re_eq_and_abs_im_le.mpr ⟨by simp, by simp⟩
/-- Every closed disk centered on the real axis is closed under `Complex.chordSeg`. -/
theorem chordSeg_subset_closedBall {z : ℂ} {c R : ℝ} (hz : z ∈ Metric.closedBall (c : ℂ) R) :
    chordSeg z ⊆ Metric.closedBall (c : ℂ) R := fun w hw ↦ by
  obtain ⟨hre, him⟩ := mem_chordSeg_iff_re_eq_and_abs_im_le.mp hw
  rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
  refine (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hz)).mp ?_
  have hzsq : Complex.normSq (z - c) ≤ R ^ 2 := by
    simpa [Complex.normSq_eq_norm_sq] using pow_le_pow_left₀ (norm_nonneg _) hz 2
  have himsq := mul_self_le_mul_self (abs_nonneg w.im) him
  simp only [abs_mul_abs_self] at himsq; rw [← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
    Complex.ofReal_im, sub_zero, hre] at hzsq ⊢; linarith
/-- A subset `C ⊆ ℂ` satisfies the chord property if `chordSeg z ⊆ C` for all `z ∈ C`. -/
def HasChordProperty (C : Set ℂ) : Prop := ∀ z ∈ C, chordSeg z ⊆ C
theorem hasChordProperty_def (C : Set ℂ) :
    HasChordProperty C = ∀ z ∈ C, chordSeg z ⊆ C := by rfl
@[simp, grind =] theorem hasChordProperty_iff {C : Set ℂ} :
    HasChordProperty C ↔ ∀ z ∈ C, chordSeg z ⊆ C := Iff.rfl
/-- Chord completion `⋃ z ∈ C, chordSeg z` of a subset `C ⊆ ℂ`. -/
noncomputable def chordCompletion (C : Set ℂ) : Set ℂ := ⋃ z ∈ C, chordSeg z
theorem chordCompletion_def (C : Set ℂ) : chordCompletion C = ⋃ z ∈ C, chordSeg z := by rfl
theorem mem_chordCompletion_iff {C : Set ℂ} {w : ℂ} :
    w ∈ chordCompletion C ↔ ∃ z ∈ C, w ∈ chordSeg z := by simp [chordCompletion_def]
theorem subset_chordCompletion (C : Set ℂ) : C ⊆ chordCompletion C :=
  fun z hz ↦ mem_chordCompletion_iff.mpr ⟨z, hz, self_mem_chordSeg z⟩
theorem hasChordProperty_chordCompletion (C : Set ℂ) : HasChordProperty (chordCompletion C) :=
  fun _ hw _ hq ↦ let ⟨z, hz, hwz⟩ := mem_chordCompletion_iff.mp hw
  let h₁ := mem_chordSeg_iff_re_eq_and_abs_im_le.mp hwz
  let h₂ := mem_chordSeg_iff_re_eq_and_abs_im_le.mp hq
  mem_chordCompletion_iff.mpr ⟨z, hz,
    mem_chordSeg_iff_re_eq_and_abs_im_le.mpr ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩⟩
@[simp] theorem conjSet_chordCompletion (C : Set ℂ) :
    conjSet (chordCompletion C) = chordCompletion C := by
  ext; simp only [mem_conjSet_iff, mem_chordCompletion_iff, mem_chordSeg_iff_re_eq_and_abs_im_le]
  simp
/-- Right-arc completion `⋃ z ∈ C, rightArc z` of a subset `C ⊆ ℂ`. -/
noncomputable def rightArcCompletion (C : Set ℂ) : Set ℂ := ⋃ z ∈ C, rightArc z
theorem rightArcCompletion_def (C : Set ℂ) : rightArcCompletion C = ⋃ z ∈ C, rightArc z := by rfl
theorem mem_rightArcCompletion_iff {C : Set ℂ} {w : ℂ} :
    w ∈ rightArcCompletion C ↔ ∃ z ∈ C, w ∈ rightArc z := by simp [rightArcCompletion_def]
theorem subset_rightArcCompletion (C : Set ℂ) : C ⊆ rightArcCompletion C :=
  fun z hz ↦ mem_rightArcCompletion_iff.mpr ⟨z, hz, self_mem_rightArc z⟩
/-- Right-arc completion is closed under `Complex.rightArc`. -/
theorem rightArc_subset_rightArcCompletion {C : Set ℂ} {w : ℂ} (hw : w ∈ rightArcCompletion C) :
    rightArc w ⊆ rightArcCompletion C := fun _ hq ↦ by
  obtain ⟨z, hz, hwz⟩ := mem_rightArcCompletion_iff.mp hw
  obtain ⟨s, hs, rfl⟩ := mem_rightArc_iff_abs_arg.mp hq
  have hnw := norm_eq_of_mem_rightArc hwz; have hre := re_le_of_mem_rightArc hwz
  have harg : |Complex.arg w| ≤ |Complex.arg z| := by
    rcases eq_or_ne ‖z‖ 0 with hn0 | hn_ne
    · simp [norm_eq_zero.mp hn0, norm_eq_zero.mp (hnw.trans hn0)]
    · rw [← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_cos_arg w, hnw] at hre
      have hcos : Real.cos |Complex.arg z| ≤ Real.cos |Complex.arg w| := by
        simpa [Real.cos_abs] using
          le_of_mul_le_mul_left hre (lt_of_le_of_ne (norm_nonneg z) (Ne.symm hn_ne))
      by_contra! hgt; exact hcos.not_gt (Real.strictAntiOn_cos
        ⟨abs_nonneg _, Complex.abs_arg_le_pi z⟩ ⟨abs_nonneg _, Complex.abs_arg_le_pi w⟩ hgt)
  exact mem_rightArcCompletion_iff.mpr ⟨z, hz, mem_rightArc_iff_abs_arg.mpr
    ⟨s, ⟨by linarith [hs.1, harg], by linarith [hs.2, harg]⟩, by rw [hnw]⟩⟩
/-- Left-arc completion `⋃ z ∈ C, leftArc z` of a subset `C ⊆ ℂ`. -/
noncomputable def leftArcCompletion (C : Set ℂ) : Set ℂ := ⋃ z ∈ C, leftArc z
theorem leftArcCompletion_def (C : Set ℂ) : leftArcCompletion C = ⋃ z ∈ C, leftArc z := by rfl
theorem mem_leftArcCompletion_iff {C : Set ℂ} {w : ℂ} :
    w ∈ leftArcCompletion C ↔ ∃ z ∈ C, w ∈ leftArc z := by simp [leftArcCompletion_def]
theorem subset_leftArcCompletion (C : Set ℂ) : C ⊆ leftArcCompletion C :=
  fun z hz ↦ mem_leftArcCompletion_iff.mpr ⟨z, hz, self_mem_leftArc z⟩
theorem leftArc_subset_leftArcCompletion {C : Set ℂ} {w : ℂ} (hw : w ∈ leftArcCompletion C) :
    leftArc w ⊆ leftArcCompletion C := fun _ hq ↦ by
  obtain ⟨z, hz, hwz⟩ := mem_leftArcCompletion_iff.mp hw
  obtain ⟨_, ⟨z', hz', hzz'⟩, hqu⟩ := mem_rightArcCompletion_iff.mp
    (rightArc_subset_rightArcCompletion (C := Neg.neg '' C) (mem_rightArcCompletion_iff.mpr
      ⟨-z, ⟨z, hz, rfl⟩, mem_leftArc_iff.mp hwz⟩) (mem_leftArc_iff.mp hq))
  exact mem_leftArcCompletion_iff.mpr ⟨z', hz', mem_leftArc_iff.mpr (by simpa [← hzz'] using hqu)⟩
/-- Improved chord-completed Minkowski sum `(C₁^c + C₂) ∩ (C₁ + C₂^c)` on `Set ℂ`. -/
noncomputable def improvedSum (C₁ C₂ : Set ℂ) : Set ℂ :=
  Set.image2 (· + ·) (chordCompletion C₁) C₂ ∩ Set.image2 (· + ·) C₁ (chordCompletion C₂)
theorem improvedSum_def (C₁ C₂ : Set ℂ) : improvedSum C₁ C₂ = Set.image2 (· + ·)
    (chordCompletion C₁) C₂ ∩ Set.image2 (· + ·) C₁ (chordCompletion C₂) := by rfl
@[simp, grind =] theorem mem_improvedSum_iff {C₁ C₂ : Set ℂ} {z : ℂ} : z ∈ improvedSum C₁ C₂ ↔
    (∃ a ∈ chordCompletion C₁, ∃ b ∈ C₂, a + b = z) ∧
      (∃ a ∈ C₁, ∃ b ∈ chordCompletion C₂, a + b = z) := Iff.rfl
/-- Improved arc-completed Minkowski product `(C₁⁺ C₂) ∩ (C₁ C₂⁺) ∩ (C₁⁻ C₂) ∩ (C₁ C₂⁻)` on
`Set ℂ`. -/
noncomputable def improvedProd (C₁ C₂ : Set ℂ) : Set ℂ :=
  Set.image2 (· * ·) (rightArcCompletion C₁) C₂ ∩ Set.image2 (· * ·) C₁ (rightArcCompletion C₂) ∩
    Set.image2 (· * ·) (leftArcCompletion C₁) C₂ ∩ Set.image2 (· * ·) C₁ (leftArcCompletion C₂)
theorem improvedProd_def (C₁ C₂ : Set ℂ) : improvedProd C₁ C₂ = Set.image2 (· * ·)
    (rightArcCompletion C₁) C₂ ∩ Set.image2 (· * ·) C₁ (rightArcCompletion C₂) ∩
    Set.image2 (· * ·) (leftArcCompletion C₁) C₂ ∩
    Set.image2 (· * ·) C₁ (leftArcCompletion C₂) := by rfl
@[simp, grind =] theorem mem_improvedProd_iff {C₁ C₂ : Set ℂ} {z : ℂ} : z ∈ improvedProd C₁ C₂ ↔
    (((∃ a ∈ rightArcCompletion C₁, ∃ b ∈ C₂, a * b = z) ∧
      (∃ a ∈ C₁, ∃ b ∈ rightArcCompletion C₂, a * b = z)) ∧
      (∃ a ∈ leftArcCompletion C₁, ∃ b ∈ C₂, a * b = z)) ∧
      (∃ a ∈ C₁, ∃ b ∈ leftArcCompletion C₂, a * b = z) := Iff.rfl
/-- Extended distance between two subsets `A, B ⊆ ℂ`. -/
noncomputable def setDist (A B : Set ℂ) : ℝ≥0∞ := ⨅ a ∈ A, ⨅ b ∈ B, ENNReal.ofReal ‖a - b‖
theorem setDist_def (A B : Set ℂ) :
    setDist A B = ⨅ a ∈ A, ⨅ b ∈ B, ENNReal.ofReal ‖a - b‖ := by rfl
theorem le_setDist_iff {A B : Set ℂ} {r : ℝ≥0∞} :
    r ≤ setDist A B ↔ ∀ a ∈ A, ∀ b ∈ B, r ≤ ENNReal.ofReal ‖a - b‖ := by
  simp only [setDist_def, le_iInf_iff]
theorem setDist_le_ofReal_norm_sub {A B : Set ℂ} {a b : ℂ} (ha : a ∈ A) (hb : b ∈ B) :
    setDist A B ≤ ENNReal.ofReal ‖a - b‖ := le_setDist_iff.mp le_rfl a ha b hb
end Complex

namespace OnePoint
theorem setDist_image_coe (A B : Set ℂ) :
    setDist (((↑) : ℂ → OnePoint ℂ) '' A) (((↑) : ℂ → OnePoint ℂ) '' B) = Complex.setDist A B :=
  le_antisymm (Complex.le_setDist_iff.mpr fun a ha b hb ↦
      (setDist_le_extDist (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb)).trans_eq
        (extDist_coe_coe a b))
    (le_setDist_iff.mpr fun _ ⟨_, ha, h⟩ _ ⟨_, hb, h'⟩ ↦
      h ▸ h' ▸ Complex.setDist_le_ofReal_norm_sub ha hb)
/-- Finite-set version of `srgRadius_invSet_addSet_le_of_setDist_ge` for `A, B : Set ℂ`. -/
theorem srgRadius_invSet_addSet_coe_le_of_setDist_ge {A B : Set ℂ} {r : ℝ} (hr : 0 < r)
    (hdist : ENNReal.ofReal r ≤ Complex.setDist A (Neg.neg '' B)) :
    srgRadius (invSet (addSet (((↑) : ℂ → OnePoint ℂ) '' A) (((↑) : ℂ → OnePoint ℂ) '' B))) ≤
      ENNReal.ofReal r⁻¹ := by
  rw [← invSet_invSet (((↑) : ℂ → OnePoint ℂ) '' A)]
  refine srgRadius_invSet_addSet_le_of_setDist_ge hr ?_; rw [invSet_invSet]
  have hsmul : smulRealSet (-1) (((↑) : ℂ → OnePoint ℂ) '' B) =
      ((↑) : ℂ → OnePoint ℂ) '' (Neg.neg '' B) := by
    ext z; induction z using OnePoint.rec <;>
      simp [coe_mem_smulRealSet_iff (by norm_num : (-1 : ℝ) ≠ 0)]
  rwa [← setDist_image_coe, ← hsmul] at hdist
private def liftSet (F : ℂ → Set ℂ) (S : Set (OnePoint ℂ)) : Set (OnePoint ℂ) :=
  {z | (z = infty ∧ infty ∈ S) ∨ ∃ a ∈ finitePart S, ∃ w ∈ F a, z = (w : OnePoint ℂ)}
private lemma infty_mem_liftSet {F : ℂ → Set ℂ} {S : Set (OnePoint ℂ)} :
    infty ∈ liftSet F S ↔ infty ∈ S := by simp [liftSet]
private lemma coe_mem_liftSet {F : ℂ → Set ℂ} {S : Set (OnePoint ℂ)} {w : ℂ} :
    (w : OnePoint ℂ) ∈ liftSet F S ↔ ∃ a ∈ finitePart S, w ∈ F a := by simp [liftSet]
private lemma finitePart_liftSet (F : ℂ → Set ℂ) (S : Set (OnePoint ℂ)) :
    finitePart (liftSet F S) = ⋃ z ∈ finitePart S, F z := by
  ext; simp [mem_finitePart_iff, coe_mem_liftSet]
private lemma subset_liftSet {F : ℂ → Set ℂ} (hself : ∀ z, z ∈ F z) (S : Set (OnePoint ℂ)) :
    S ⊆ liftSet F S := fun z hz ↦ by
  induction z using OnePoint.rec <;>
    [exact infty_mem_liftSet.mpr hz; exact coe_mem_liftSet.mpr ⟨_, hz, hself _⟩]
/-- Chord completion of `S ⊆ OnePoint ℂ`, preserving `∞` if present. -/
noncomputable def chordCompletionSet (S : Set (OnePoint ℂ)) : Set (OnePoint ℂ) :=
  liftSet Complex.chordSeg S
theorem chordCompletionSet_def (S : Set (OnePoint ℂ)) : chordCompletionSet S =
    {z | (z = infty ∧ infty ∈ S) ∨
      ∃ a ∈ finitePart S, ∃ w ∈ Complex.chordSeg a, z = (w : OnePoint ℂ)} := by rfl
@[simp, grind =] theorem infty_mem_chordCompletionSet_iff {S : Set (OnePoint ℂ)} :
    infty ∈ chordCompletionSet S ↔ infty ∈ S := infty_mem_liftSet
theorem coe_mem_chordCompletionSet_iff {S : Set (OnePoint ℂ)} {w : ℂ} :
    (w : OnePoint ℂ) ∈ chordCompletionSet S ↔ w ∈ Complex.chordCompletion (finitePart S) :=
  coe_mem_liftSet.trans Complex.mem_chordCompletion_iff.symm
@[simp] theorem finitePart_chordCompletionSet (S : Set (OnePoint ℂ)) :
    finitePart (chordCompletionSet S) = Complex.chordCompletion (finitePart S) :=
  finitePart_liftSet _ _
theorem subset_chordCompletionSet (S : Set (OnePoint ℂ)) : S ⊆ chordCompletionSet S :=
  subset_liftSet Complex.self_mem_chordSeg S
/-- Right-arc completion of `S ⊆ OnePoint ℂ`. -/
noncomputable def rightArcCompletionSet (S : Set (OnePoint ℂ)) : Set (OnePoint ℂ) :=
  liftSet Complex.rightArc S
theorem rightArcCompletionSet_def (S : Set (OnePoint ℂ)) : rightArcCompletionSet S =
    {z | (z = infty ∧ infty ∈ S) ∨
      ∃ a ∈ finitePart S, ∃ w ∈ Complex.rightArc a, z = (w : OnePoint ℂ)} := by rfl
@[simp, grind =] theorem infty_mem_rightArcCompletionSet_iff {S : Set (OnePoint ℂ)} :
    infty ∈ rightArcCompletionSet S ↔ infty ∈ S := infty_mem_liftSet
theorem coe_mem_rightArcCompletionSet_iff {S : Set (OnePoint ℂ)} {w : ℂ} :
    (w : OnePoint ℂ) ∈ rightArcCompletionSet S ↔ w ∈ Complex.rightArcCompletion (finitePart S) :=
  coe_mem_liftSet.trans Complex.mem_rightArcCompletion_iff.symm
@[simp] theorem finitePart_rightArcCompletionSet (S : Set (OnePoint ℂ)) :
    finitePart (rightArcCompletionSet S) = Complex.rightArcCompletion (finitePart S) :=
  finitePart_liftSet _ _
theorem subset_rightArcCompletionSet (S : Set (OnePoint ℂ)) : S ⊆ rightArcCompletionSet S :=
  subset_liftSet Complex.self_mem_rightArc S
/-- Left-arc completion of `S ⊆ OnePoint ℂ`. -/
noncomputable def leftArcCompletionSet (S : Set (OnePoint ℂ)) : Set (OnePoint ℂ) :=
  liftSet Complex.leftArc S
theorem leftArcCompletionSet_def (S : Set (OnePoint ℂ)) : leftArcCompletionSet S =
    {z | (z = infty ∧ infty ∈ S) ∨
      ∃ a ∈ finitePart S, ∃ w ∈ Complex.leftArc a, z = (w : OnePoint ℂ)} := by rfl
@[simp, grind =] theorem infty_mem_leftArcCompletionSet_iff {S : Set (OnePoint ℂ)} :
    infty ∈ leftArcCompletionSet S ↔ infty ∈ S := infty_mem_liftSet
theorem coe_mem_leftArcCompletionSet_iff {S : Set (OnePoint ℂ)} {w : ℂ} :
    (w : OnePoint ℂ) ∈ leftArcCompletionSet S ↔ w ∈ Complex.leftArcCompletion (finitePart S) :=
  coe_mem_liftSet.trans Complex.mem_leftArcCompletion_iff.symm
@[simp] theorem finitePart_leftArcCompletionSet (S : Set (OnePoint ℂ)) :
    finitePart (leftArcCompletionSet S) = Complex.leftArcCompletion (finitePart S) :=
  finitePart_liftSet _ _
theorem subset_leftArcCompletionSet (S : Set (OnePoint ℂ)) : S ⊆ leftArcCompletionSet S :=
  subset_liftSet Complex.self_mem_leftArc S
/-- A subset `S ⊆ OnePoint ℂ` satisfies the chord property iff `finitePart S` does. -/
def HasChordPropertySet (S : Set (OnePoint ℂ)) : Prop := Complex.HasChordProperty (finitePart S)
theorem hasChordPropertySet_def (S : Set (OnePoint ℂ)) :
    HasChordPropertySet S = Complex.HasChordProperty (finitePart S) := by rfl
@[simp, grind =] theorem hasChordPropertySet_iff {S : Set (OnePoint ℂ)} :
    HasChordPropertySet S ↔ ∀ z ∈ finitePart S, Complex.chordSeg z ⊆ finitePart S := Iff.rfl
theorem hasChordPropertySet_chordCompletionSet (S : Set (OnePoint ℂ)) :
    HasChordPropertySet (chordCompletionSet S) :=
  (hasChordPropertySet_def _).symm ▸
    (finitePart_chordCompletionSet S).symm ▸ Complex.hasChordProperty_chordCompletion _
/-- A subset `S ⊆ OnePoint ℂ` satisfies the right-arc property iff `rightArc z ⊆ finitePart S` for
all `z ∈ finitePart S`. -/
def HasRightArcPropertySet (S : Set (OnePoint ℂ)) : Prop :=
  ∀ z ∈ finitePart S, Complex.rightArc z ⊆ finitePart S
theorem hasRightArcPropertySet_def (S : Set (OnePoint ℂ)) :
    HasRightArcPropertySet S = ∀ z ∈ finitePart S, Complex.rightArc z ⊆ finitePart S := by rfl
@[simp, grind =] theorem hasRightArcPropertySet_iff {S : Set (OnePoint ℂ)} :
    HasRightArcPropertySet S ↔ ∀ z ∈ finitePart S, Complex.rightArc z ⊆ finitePart S := Iff.rfl
theorem hasRightArcPropertySet_rightArcCompletionSet (S : Set (OnePoint ℂ)) :
    HasRightArcPropertySet (rightArcCompletionSet S) := fun _ hz _ hw ↦
  (finitePart_rightArcCompletionSet S).symm ▸ Complex.rightArc_subset_rightArcCompletion
    (finitePart_rightArcCompletionSet S ▸ hz) hw
/-- A subset `S ⊆ OnePoint ℂ` satisfies the left-arc property iff `leftArc z ⊆ finitePart S` for
all `z ∈ finitePart S`. -/
def HasLeftArcPropertySet (S : Set (OnePoint ℂ)) : Prop :=
  ∀ z ∈ finitePart S, Complex.leftArc z ⊆ finitePart S
theorem hasLeftArcPropertySet_def (S : Set (OnePoint ℂ)) :
    HasLeftArcPropertySet S = ∀ z ∈ finitePart S, Complex.leftArc z ⊆ finitePart S := by rfl
@[simp, grind =] theorem hasLeftArcPropertySet_iff {S : Set (OnePoint ℂ)} :
    HasLeftArcPropertySet S ↔ ∀ z ∈ finitePart S, Complex.leftArc z ⊆ finitePart S := Iff.rfl
theorem hasLeftArcPropertySet_leftArcCompletionSet (S : Set (OnePoint ℂ)) :
    HasLeftArcPropertySet (leftArcCompletionSet S) := fun _ hz _ hw ↦
  (finitePart_leftArcCompletionSet S).symm ▸ Complex.leftArc_subset_leftArcCompletion
    (finitePart_leftArcCompletionSet S ▸ hz) hw
/-- A subset `S ⊆ OnePoint ℂ` satisfies an arc property iff it satisfies the right- or left-arc
property. -/
def HasArcPropertySet (S : Set (OnePoint ℂ)) : Prop :=
  HasRightArcPropertySet S ∨ HasLeftArcPropertySet S
theorem hasArcPropertySet_def (S : Set (OnePoint ℂ)) :
    HasArcPropertySet S = (HasRightArcPropertySet S ∨ HasLeftArcPropertySet S) := by rfl
@[simp, grind =] theorem hasArcPropertySet_iff {S : Set (OnePoint ℂ)} :
    HasArcPropertySet S ↔ HasRightArcPropertySet S ∨ HasLeftArcPropertySet S := Iff.rfl
/-- Improved chord-completed Minkowski sum on `Set (OnePoint ℂ)`. -/
noncomputable def improvedSumSet (S₁ S₂ : Set (OnePoint ℂ)) : Set (OnePoint ℂ) :=
  addSet (chordCompletionSet S₁) S₂ ∩ addSet S₁ (chordCompletionSet S₂)
theorem improvedSumSet_def (S₁ S₂ : Set (OnePoint ℂ)) : improvedSumSet S₁ S₂ =
    addSet (chordCompletionSet S₁) S₂ ∩ addSet S₁ (chordCompletionSet S₂) := by rfl
@[simp, grind =] theorem mem_improvedSumSet_iff {S₁ S₂ : Set (OnePoint ℂ)} {z : OnePoint ℂ} :
    z ∈ improvedSumSet S₁ S₂ ↔
      (∃ a ∈ chordCompletionSet S₁, ∃ b ∈ S₂, extAdd a b = z) ∧
        (∃ a ∈ S₁, ∃ b ∈ chordCompletionSet S₂, extAdd a b = z) := Iff.rfl
/-- Improved arc-completed Minkowski product on `Set (OnePoint ℂ)`. -/
noncomputable def improvedProdSet (S₁ S₂ : Set (OnePoint ℂ)) : Set (OnePoint ℂ) :=
  mulSet (rightArcCompletionSet S₁) S₂ ∩ mulSet S₁ (rightArcCompletionSet S₂) ∩
    mulSet (leftArcCompletionSet S₁) S₂ ∩ mulSet S₁ (leftArcCompletionSet S₂)
theorem improvedProdSet_def (S₁ S₂ : Set (OnePoint ℂ)) : improvedProdSet S₁ S₂ =
    mulSet (rightArcCompletionSet S₁) S₂ ∩ mulSet S₁ (rightArcCompletionSet S₂) ∩
      mulSet (leftArcCompletionSet S₁) S₂ ∩ mulSet S₁ (leftArcCompletionSet S₂) := by rfl
@[simp, grind =] theorem mem_improvedProdSet_iff {S₁ S₂ : Set (OnePoint ℂ)} {z : OnePoint ℂ} :
    z ∈ improvedProdSet S₁ S₂ ↔
      (((∃ a ∈ rightArcCompletionSet S₁, ∃ b ∈ S₂, extMul a b = z) ∧
        (∃ a ∈ S₁, ∃ b ∈ rightArcCompletionSet S₂, extMul a b = z)) ∧
        (∃ a ∈ leftArcCompletionSet S₁, ∃ b ∈ S₂, extMul a b = z)) ∧
        (∃ a ∈ S₁, ∃ b ∈ leftArcCompletionSet S₂, extMul a b = z) := Iff.rfl
end OnePoint

/-! ### Restricted-Domain SRG, SG, and Calculus -/

namespace MonotoneOperator

theorem HasRightArcProperty.hasRightArcPropertySet_classSRG {𝒜 : Set HilbertOperator.{_}}
    (h𝒜 : HasRightArcProperty 𝒜) : OnePoint.HasRightArcPropertySet (classSRG 𝒜) := h𝒜.2
theorem HasLeftArcProperty.hasLeftArcPropertySet_classSRG {𝒜 : Set HilbertOperator.{_}}
    (h𝒜 : HasLeftArcProperty 𝒜) : OnePoint.HasLeftArcPropertySet (classSRG 𝒜) := h𝒜.2
theorem HasArcProperty.hasArcPropertySet_classSRG {𝒜 : Set HilbertOperator.{_}}
    (h𝒜 : HasArcProperty 𝒜) : OnePoint.HasArcPropertySet (classSRG 𝒜) :=
  h𝒜.elim (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr h.2)
/-- Domain restriction of a set-valued operator `R : α → Set β` to `U : Set α`. -/
noncomputable def restrictDomain {α β : Type*} (R : α → Set β) (U : Set α) (x : α) : Set β := by
  classical exact if x ∈ U then R x else ∅
theorem restrictDomain_def {α β : Type*} (R : α → Set β) (U : Set α) (x : α) :
    restrictDomain R U x = by classical exact if x ∈ U then R x else ∅ := by rfl
@[simp, grind =] theorem mem_restrictDomain_iff {α β : Type*} {R : α → Set β} {U : Set α}
    {x : α} {y : β} : y ∈ restrictDomain R U x ↔ x ∈ U ∧ y ∈ R x := by
  classical dsimp only [restrictDomain]; split_ifs with hx <;> simp [hx]
@[simp] theorem restrictDomain_univ {α β : Type*} (R : α → Set β) :
    restrictDomain R Set.univ = R := by funext x; ext y; simp
private lemma opAdd_multiVal_of_multiVal {α β : Type*} [Add β] {R S : α → Set β} {U : Set α}
    (h : ¬ IsAtMostSingleValued (restrictDomain (opAdd R S) U)) :
    ¬ IsAtMostSingleValued (restrictDomain R U) ∨
      ¬ IsAtMostSingleValued (restrictDomain S U) := by
  rw [isAtMostSingleValued_iff] at h; push Not at h
  obtain ⟨x, _, hw₁, _, hw₂, hne⟩ := h; rw [mem_restrictDomain_iff, mem_opAdd_iff] at hw₁ hw₂
  obtain ⟨hx, u₁, hu₁, v₁, hv₁, rfl⟩ := hw₁; obtain ⟨_, u₂, hu₂, v₂, hv₂, rfl⟩ := hw₂
  by_contra! hb; exact hne <| congrArg₂ (· + ·)
    (isAtMostSingleValued_iff.mp hb.1 x (mem_restrictDomain_iff.mpr ⟨hx, hu₁⟩)
      (mem_restrictDomain_iff.mpr ⟨hx, hu₂⟩))
    (isAtMostSingleValued_iff.mp hb.2 x (mem_restrictDomain_iff.mpr ⟨hx, hv₁⟩)
      (mem_restrictDomain_iff.mpr ⟨hx, hv₂⟩))
private lemma opComp_multiVal_of_multiVal {α β γ : Type*} {R : α → Set β} {T : β → Set γ}
    {U : Set α} {Y : Set β} (hsub : ∀ x ∈ U, R x ⊆ Y)
    (h : ¬ IsAtMostSingleValued (restrictDomain (opComp T R) U)) :
    ¬ IsAtMostSingleValued (restrictDomain T Y) ∨
      ¬ IsAtMostSingleValued (restrictDomain R U) := by
  rw [isAtMostSingleValued_iff] at h; push Not at h
  obtain ⟨x, _, hw₁, _, hw₂, hne⟩ := h; rw [mem_restrictDomain_iff, mem_opComp_iff] at hw₁ hw₂
  obtain ⟨hx, u₁, hu₁, hwu₁⟩ := hw₁; obtain ⟨_, u₂, hu₂, hwu₂⟩ := hw₂
  by_contra! hb; obtain rfl : u₁ = u₂ := isAtMostSingleValued_iff.mp hb.2 x
    (mem_restrictDomain_iff.mpr ⟨hx, hu₁⟩) (mem_restrictDomain_iff.mpr ⟨hx, hu₂⟩)
  exact hne <| isAtMostSingleValued_iff.mp hb.1 u₁
    (mem_restrictDomain_iff.mpr ⟨hsub x hx hu₁, hwu₁⟩)
    (mem_restrictDomain_iff.mpr ⟨hsub x hx hu₂, hwu₂⟩)
private lemma isAtMostSingleValued_restrictDomain_mono {α β : Type*} {R : α → Set β}
    {A B : Set α} (h : A ⊆ B) (hsv : IsAtMostSingleValued (restrictDomain R B)) :
    IsAtMostSingleValued (restrictDomain R A) := isAtMostSingleValued_iff.mpr fun x _ hu _ hv ↦ by
  rw [mem_restrictDomain_iff] at hu hv; exact isAtMostSingleValued_iff.mp hsv x
    (mem_restrictDomain_iff.mpr ⟨h hu.1, hu.2⟩) (mem_restrictDomain_iff.mpr ⟨h hv.1, hv.2⟩)

section RestrictedGraphs
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Scaled Relative Graph `srgOn R U` of `R : H → Set H` restricted to `U : Set H`. -/
noncomputable def srgOn (R : H → Set H) (U : Set H) : Set (OnePoint ℂ) := srg (restrictDomain R U)
theorem srgOn_def (R : H → Set H) (U : Set H) : srgOn R U = srg (restrictDomain R U) := by rfl
@[simp] theorem srgOn_univ (R : H → Set H) : srgOn R Set.univ = srg R := by
  rw [srgOn_def, restrictDomain_univ]
@[simp, grind =] theorem infty_mem_srgOn_iff {R : H → Set H} {U : Set H} :
    OnePoint.infty ∈ srgOn R U ↔ ¬ IsAtMostSingleValued (restrictDomain R U) := by
  rw [srgOn_def, infty_mem_srg_iff]
@[simp, grind =] theorem coe_mem_srgOn_iff {R : H → Set H} {U : Set H} {w : ℂ} :
    (w : OnePoint ℂ) ∈ srgOn R U ↔ ∃ (x y u v : H) (sgn : Bool),
      x ∈ U ∧ y ∈ U ∧ u ∈ R x ∧ v ∈ R y ∧ x ≠ y ∧ w = srgPoint u v x y sgn := by
  rw [srgOn_def, coe_mem_srg_iff]; simp only [mem_restrictDomain_iff]
  exact ⟨fun ⟨x, y, u, v, s, ⟨hx, hu⟩, ⟨hy, hv⟩, h⟩ ↦ ⟨x, y, u, v, s, hx, hy, hu, hv, h⟩,
    fun ⟨x, y, u, v, s, hx, hy, hu, hv, h⟩ ↦ ⟨x, y, u, v, s, ⟨hx, hu⟩, ⟨hy, hv⟩, h⟩⟩
theorem mem_finitePart_srgOn_iff {R : H → Set H} {U : Set H} {w : ℂ} :
    w ∈ OnePoint.finitePart (srgOn R U) ↔ ∃ (x y u v : H) (sgn : Bool),
      x ∈ U ∧ y ∈ U ∧ u ∈ R x ∧ v ∈ R y ∧ x ≠ y ∧ w = srgPoint u v x y sgn := by
  rw [OnePoint.mem_finitePart_iff, coe_mem_srgOn_iff]
theorem conj_mem_finitePart_srgOn_iff {R : H → Set H} {U : Set H} {w : ℂ} :
    conj w ∈ OnePoint.finitePart (srgOn R U) ↔ w ∈ OnePoint.finitePart (srgOn R U) :=
  conj_mem_finiteSRG_iff
theorem srgOn_mono {R : H → Set H} {U₁ U₂ : Set H} (h : U₁ ⊆ U₂) : srgOn R U₁ ⊆ srgOn R U₂ :=
  srg_mono fun ⟨_, _⟩ hxu ↦ let ⟨hx, hy⟩ := mem_restrictDomain_iff.mp (mem_graph_iff.mp hxu)
  mem_graph_iff.mpr (mem_restrictDomain_iff.mpr ⟨h hx, hy⟩)
/-- Scaled Graph `sgOn R U uStar` fixing one endpoint at `uStar` and varying the other over `U`.
-/
noncomputable def sgOn (R : H → Set H) (U : Set H) (uStar : H) : Set (OnePoint ℂ) :=
  {z | (z = OnePoint.infty ∧ ¬ IsAtMostSingleValued (restrictDomain R (insert uStar U))) ∨
    ∃ (u y yStar : H) (sgn : Bool), u ∈ U ∧ y ∈ R u ∧ yStar ∈ R uStar ∧ u ≠ uStar ∧
      z = ((srgPoint y yStar u uStar sgn : ℂ) : OnePoint ℂ)}
theorem sgOn_def (R : H → Set H) (U : Set H) (uStar : H) : sgOn R U uStar =
    {z | (z = OnePoint.infty ∧ ¬ IsAtMostSingleValued (restrictDomain R (insert uStar U))) ∨
      ∃ (u y yStar : H) (sgn : Bool), u ∈ U ∧ y ∈ R u ∧ yStar ∈ R uStar ∧ u ≠ uStar ∧
        z = ((srgPoint y yStar u uStar sgn : ℂ) : OnePoint ℂ)} := by rfl
@[simp, grind =] theorem infty_mem_sgOn_iff {R : H → Set H} {U : Set H} {uStar : H} :
    OnePoint.infty ∈ sgOn R U uStar ↔
      ¬ IsAtMostSingleValued (restrictDomain R (insert uStar U)) := by simp [sgOn_def]
@[simp, grind =] theorem coe_mem_sgOn_iff {R : H → Set H} {U : Set H} {uStar : H} {w : ℂ} :
    (w : OnePoint ℂ) ∈ sgOn R U uStar ↔ ∃ (u y yStar : H) (sgn : Bool),
      u ∈ U ∧ y ∈ R u ∧ yStar ∈ R uStar ∧ u ≠ uStar ∧ w = srgPoint y yStar u uStar sgn := by
  simp [sgOn_def]
theorem mem_finitePart_sgOn_iff {R : H → Set H} {U : Set H} {uStar : H} {w : ℂ} :
    w ∈ OnePoint.finitePart (sgOn R U uStar) ↔ ∃ (u y yStar : H) (sgn : Bool),
      u ∈ U ∧ y ∈ R u ∧ yStar ∈ R uStar ∧ u ≠ uStar ∧ w = srgPoint y yStar u uStar sgn := by
  rw [OnePoint.mem_finitePart_iff, coe_mem_sgOn_iff]
theorem conj_mem_finitePart_sgOn_iff {R : H → Set H} {U : Set H} {uStar : H} {w : ℂ} :
    conj w ∈ OnePoint.finitePart (sgOn R U uStar) ↔ w ∈ OnePoint.finitePart (sgOn R U uStar) :=
  ⟨fun h ↦ let ⟨u, y, ys, s, hu, hy, hys, hn, eq⟩ := mem_finitePart_sgOn_iff.mp h
    mem_finitePart_sgOn_iff.mpr ⟨u, y, ys, !s, hu, hy, hys, hn, by
      simpa [conj_srgPoint] using congrArg conj eq⟩,
   fun h ↦ let ⟨u, y, ys, s, hu, hy, hys, hn, eq⟩ := mem_finitePart_sgOn_iff.mp h
    mem_finitePart_sgOn_iff.mpr
      ⟨u, y, ys, !s, hu, hy, hys, hn, eq ▸ conj_srgPoint y ys u uStar s⟩⟩
theorem sgOn_subset_srgOn_insert (R : H → Set H) (U : Set H) (uStar : H) :
    sgOn R U uStar ⊆ srgOn R (insert uStar U) := fun z hz ↦ by
  induction z using OnePoint.rec
  · exact infty_mem_srgOn_iff.mpr (infty_mem_sgOn_iff.mp hz)
  · obtain ⟨u, y, ys, s, hu, hy, hys, hn, rfl⟩ := coe_mem_sgOn_iff.mp hz
    exact coe_mem_srgOn_iff.mpr
      ⟨u, uStar, y, ys, s, Set.mem_insert_of_mem _ hu, Set.mem_insert _ _, hy, hys, hn, rfl⟩
theorem sgOn_mono {R : H → Set H} {U₁ U₂ : Set H} (h : U₁ ⊆ U₂) (uStar : H) :
    sgOn R U₁ uStar ⊆ sgOn R U₂ uStar := fun z hz ↦ by
  induction z using OnePoint.rec
  · exact infty_mem_sgOn_iff.mpr fun hsv ↦ infty_mem_sgOn_iff.mp hz
      (isAtMostSingleValued_restrictDomain_mono (Set.insert_subset_insert h) hsv)
  · obtain ⟨u, y, ys, s, hu, hy, hys, hn, rfl⟩ := coe_mem_sgOn_iff.mp hz
    exact coe_mem_sgOn_iff.mpr ⟨u, y, ys, s, h hu, hy, hys, hn, rfl⟩

/-! #### Scaling, Shift, and Inversion Rules for `srgOn` and `sgOn` -/

private lemma restrictDomain_opSmul (α : ℝ) (R : H → Set H) (U : Set H) :
    restrictDomain (opSmul α R) U = opSmul α (restrictDomain R U) := by
  funext x; ext y; simp only [mem_restrictDomain_iff, mem_opSmul_iff]
  exact ⟨fun ⟨hx, w, hw, h⟩ ↦ ⟨w, ⟨hx, hw⟩, h⟩, fun ⟨w, ⟨hx, hw⟩, h⟩ ↦ ⟨hx, w, hw, h⟩⟩
private lemma restrictDomain_compSmulOp {α : ℝ} (hα : α ≠ 0) (R : H → Set H) (U : Set H) :
    restrictDomain (compSmulOp α R) ((α⁻¹ • ·) '' U) = compSmulOp α (restrictDomain R U) := by
  funext x; ext y; simp only [mem_restrictDomain_iff, mem_compSmulOp_iff, Set.mem_image]
  exact ⟨fun ⟨⟨u, hu, hux⟩, h⟩ ↦ ⟨by rwa [← hux, smul_inv_smul₀ hα], h⟩,
    fun ⟨hx, h⟩ ↦ ⟨⟨α • x, hx, inv_smul_smul₀ hα x⟩, h⟩⟩
private lemma isAtMostSingleValued_compSmulOp_iff {α : ℝ} (hα : α ≠ 0) (A : H → Set H) :
    IsAtMostSingleValued (compSmulOp α A) ↔ IsAtMostSingleValued A :=
  ⟨fun h x u hu v hv ↦ h (α⁻¹ • x) (by simpa [mem_compSmulOp_iff, smul_inv_smul₀ hα] using hu)
      (by simpa [mem_compSmulOp_iff, smul_inv_smul₀ hα] using hv),
   fun h x _ hu _ hv ↦ h (α • x) hu hv⟩
private lemma srg_compSmulOp {α : ℝ} (hα : α ≠ 0) (A : H → Set H) :
    srg (compSmulOp α A) = OnePoint.smulRealSet α (srg A) := by
  have h2 := congrArg OnePoint.invSet (congrArg srg (opInv_compSmulOp hα A))
  rw [srg_opInv, srg_opSmul (inv_ne_zero hα), srg_opInv, OnePoint.invSet_invSet] at h2
  refine h2.trans ?_; ext z; induction z using OnePoint.rec
  · simp [OnePoint.coe_mem_smulRealSet_iff (inv_ne_zero hα)]
  · rename_i w; rw [OnePoint.mem_invSet_iff, OnePoint.coe_mem_smulRealSet_iff hα]
    rcases eq_or_ne w 0 with rfl | hw; · simp
    · have hne : (α • w⁻¹ : ℂ) ≠ 0 := by simpa [Complex.real_smul] using ⟨hα, hw⟩
      rw [OnePoint.extInv_coe_of_ne_zero hw, OnePoint.coe_mem_smulRealSet_iff (inv_ne_zero hα),
        OnePoint.mem_invSet_iff, inv_inv, OnePoint.extInv_coe_of_ne_zero hne]
      simp [Complex.real_smul, mul_comm]
private lemma isAtMostSingleValued_restrictDomain_opAdd_smul_id_iff (c : ℝ) (R : H → Set H)
    (U : Set H) : IsAtMostSingleValued (restrictDomain (opAdd R (opSmul c (ofFun id))) U) ↔
      IsAtMostSingleValued (restrictDomain R U) := by
  simp only [isAtMostSingleValued_iff, Set.Subsingleton, mem_restrictDomain_iff, mem_opAdd_iff,
    mem_opSmul_iff, mem_ofFun_iff, id_eq]
  exact ⟨fun h x u₁ ⟨hx, hu₁⟩ u₂ ⟨_, hu₂⟩ ↦ add_right_cancel (b := c • x)
      (h x ⟨hx, u₁, hu₁, c • x, ⟨x, rfl, rfl⟩, rfl⟩ ⟨hx, u₂, hu₂, c • x, ⟨x, rfl, rfl⟩, rfl⟩),
    fun h x _ ⟨hx, u₁, hu₁, _, ⟨x₁, hx₁, hv₁⟩, hy₁⟩ _ ⟨_, u₂, hu₂, _, ⟨x₂, hx₂, hv₂⟩, hy₂⟩ ↦ by
      rw [← hy₁, ← hy₂, ← hv₁, ← hv₂, hx₁, hx₂, h x ⟨hx, hu₁⟩ ⟨hx, hu₂⟩]⟩
private lemma smul_image_submodule {α : ℝ} (hα : α ≠ 0) (U : Submodule ℝ H) :
    (α⁻¹ • ·) '' (U : Set H) = (U : Set H) := by
  ext x; simp only [Set.mem_image, SetLike.mem_coe]
  exact ⟨fun ⟨_, hu, h⟩ ↦ h ▸ U.smul_mem α⁻¹ hu,
    fun h ↦ ⟨α • x, U.smul_mem α h, inv_smul_smul₀ hα x⟩⟩
private lemma mem_srg_twoPointOp_iff {x y u v : H} (hxy : x ≠ y) {w : ℂ} :
    (w : OnePoint ℂ) ∈ srg (twoPointOp x y u v) ↔ ∃ b : Bool, w = srgPoint u v x y b := by
  simp [srg_twoPointOp hxy, Bool.exists_bool, or_comm]
private lemma exists_srgPoint_smul_left_iff {α : ℝ} (hα : α ≠ 0) {x y u v : H} (hxy : x ≠ y)
    {w : ℂ} : (∃ b : Bool, w = srgPoint (α • u) (α • v) x y b) ↔
      ∃ b : Bool, α⁻¹ • w = srgPoint u v x y b := by
  have hop : opSmul α (twoPointOp x y u v) = twoPointOp x y (α • u) (α • v) := by
    funext z; ext q; simp only [mem_opSmul_iff, mem_twoPointOp_iff]
    exact ⟨by rintro ⟨a, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl⟩ <;> simp, by rintro (⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩) <;> [exact ⟨u, Or.inl ⟨rfl, rfl⟩, rfl⟩; exact ⟨v, Or.inr ⟨rfl, rfl⟩, rfl⟩]⟩
  simpa [srg_opSmul hα, OnePoint.coe_mem_smulRealSet_iff hα, mem_srg_twoPointOp_iff hxy,
    iff_comm] using Set.ext_iff.mp (congrArg srg hop) (w : OnePoint ℂ)
private lemma exists_srgPoint_smul_right_iff {α : ℝ} (hα : α ≠ 0) {x y u v : H} (hxy : x ≠ y)
    {w : ℂ} : (∃ b : Bool, w = srgPoint u v (α⁻¹ • x) (α⁻¹ • y) b) ↔
      ∃ b : Bool, α⁻¹ • w = srgPoint u v x y b := by
  have hne : α⁻¹ • x ≠ α⁻¹ • y := fun h ↦ hxy (smul_right_injective H (inv_ne_zero hα) h)
  have hmul (z a : H) : α • z = a ↔ z = α⁻¹ • a :=
    ⟨fun h ↦ by rw [← h, inv_smul_smul₀ hα], fun h ↦ by rw [h, smul_inv_smul₀ hα]⟩
  have hop : compSmulOp α (twoPointOp x y u v) = twoPointOp (α⁻¹ • x) (α⁻¹ • y) u v := by
    funext z; ext q; simp only [mem_compSmulOp_iff, mem_twoPointOp_iff, hmul]
  simpa [srg_compSmulOp hα, OnePoint.coe_mem_smulRealSet_iff hα, mem_srg_twoPointOp_iff hxy,
    mem_srg_twoPointOp_iff hne, iff_comm] using Set.ext_iff.mp (congrArg srg hop) (w : OnePoint ℂ)
private lemma exists_srgPoint_add_smul_id_iff (c : ℝ) {x y u v : H} (hxy : x ≠ y) {w : ℂ} :
    (∃ b : Bool, w = srgPoint u v x y b) ↔
      ∃ b : Bool, (c : ℂ) + w = srgPoint (u + c • x) (v + c • y) x y b := by
  have hop : opAdd (twoPointOp x y u v) (opSmul c (ofFun id)) =
      twoPointOp x y (u + c • x) (v + c • y) := by
    funext z; ext q; simp only [mem_opAdd_iff, mem_opSmul_iff, mem_ofFun_iff, id_eq,
      mem_twoPointOp_iff]
    exact ⟨by rintro ⟨a, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _, ⟨_, rfl, rfl⟩, rfl⟩ <;> simp,
      by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact ⟨u, Or.inl ⟨rfl, rfl⟩, c • z, ⟨z, rfl, rfl⟩,
        rfl⟩; exact ⟨v, Or.inr ⟨rfl, rfl⟩, c • z, ⟨z, rfl, rfl⟩, rfl⟩]⟩
  have h := Set.ext_iff.mp (congrArg srg hop) (((c : ℂ) + w : ℂ) : OnePoint ℂ)
  rw [srg_opAdd_smul_id, OnePoint.coe_mem_addComplexSet_iff, add_sub_cancel_left,
    mem_srg_twoPointOp_iff hxy, mem_srg_twoPointOp_iff hxy] at h; exact h
private lemma srgPoint_inv_symm (x y u v : H) (sgn : Bool) :
    (srgPoint x y u v sgn)⁻¹ = srgPoint u v x y (!sgn) := by
  rw [srgPoint_def, srgPoint_def, zeroedAngle_comm (x - y) (u - v), mul_inv_rev,
    ← Complex.exp_neg, ← Complex.ofReal_inv, inv_div, mul_comm]; congr 2; cases sgn <;> simp
private lemma eq_of_srgPoint_eq_zero {a b c d : H} {sgn : Bool} (hcd : c ≠ d)
    (h : srgPoint a b c d sgn = 0) : a = b := sub_eq_zero.mp <| norm_eq_zero.mp <|
  (div_eq_zero_iff.mp (by simpa [norm_srgPoint] using congrArg norm h)).resolve_right
    (norm_sub_pos_iff.mpr hcd).ne'
private lemma eq_smulRealSet_of_parts {α : ℝ} (hα : α ≠ 0) {A B : Set (OnePoint ℂ)}
    (hinf : OnePoint.infty ∈ A ↔ OnePoint.infty ∈ B)
    (hcoe : ∀ w : ℂ, (w : OnePoint ℂ) ∈ A ↔ ((α⁻¹ • w : ℂ) : OnePoint ℂ) ∈ B) :
    A = OnePoint.smulRealSet α B := by
  ext z; induction z using OnePoint.rec
  · simpa [OnePoint.infty_mem_smulRealSet_iff] using hinf
  · simpa [OnePoint.coe_mem_smulRealSet_iff hα] using hcoe _
/-- Post-scaling `R` by nonzero `α : ℝ` scales `srgOn R U` by `α`. -/
theorem srgOn_opSmul {α : ℝ} (hα : α ≠ 0) (R : H → Set H) (U : Set H) :
    srgOn (opSmul α R) U = OnePoint.smulRealSet α (srgOn R U) := by
  rw [srgOn_def, restrictDomain_opSmul, srg_opSmul hα, srgOn_def]
/-- Pre-scaling `R` by nonzero `α : ℝ` on `(α⁻¹ • ·) '' U` scales `srgOn R U` by `α`. -/
theorem srgOn_compSmulOp_image {α : ℝ} (hα : α ≠ 0) (R : H → Set H) (U : Set H) :
    srgOn (compSmulOp α R) ((α⁻¹ • ·) '' U) = OnePoint.smulRealSet α (srgOn R U) := by
  rw [srgOn_def, restrictDomain_compSmulOp hα, srg_compSmulOp hα, srgOn_def]
/-- On a linear subspace `U : Submodule ℝ H`, pre-scaling `compSmulOp α R` (`α ≠ 0`) scales
`srgOn R U` by `α`. -/
theorem srgOn_compSmulOp_submodule {α : ℝ} (hα : α ≠ 0) (R : H → Set H) (U : Submodule ℝ H) :
    srgOn (compSmulOp α R) (U : Set H) = OnePoint.smulRealSet α (srgOn R (U : Set H)) := by
  conv_lhs => rw [← smul_image_submodule hα U]; exact srgOn_compSmulOp_image hα R (U : Set H)
/-- Adding `c • Id` translates `srgOn R U` by `c`. -/
theorem srgOn_opAdd_smul_id (c : ℝ) (R : H → Set H) (U : Set H) :
    srgOn (opAdd R (opSmul c (ofFun id))) U = OnePoint.addComplexSet c (srgOn R U) := by
  have hr : restrictDomain (opAdd R (opSmul c (ofFun id))) U =
      opAdd (restrictDomain R U) (opSmul c (ofFun id)) := by
    funext x; ext y; simp only [mem_restrictDomain_iff, mem_opAdd_iff, mem_opSmul_iff,
      mem_ofFun_iff, id_eq]
    exact ⟨fun ⟨hx, u, hu, v, hv⟩ ↦ ⟨u, ⟨hx, hu⟩, v, hv⟩,
      fun ⟨u, ⟨hx, hu⟩, v, hv⟩ ↦ ⟨hx, u, hu, v, hv⟩⟩
  rw [srgOn_def, hr, srg_opAdd_smul_id, srgOn_def]
/-- Adding the identity operator translates `srgOn R U` by `1`. -/
theorem srgOn_id_opAdd (R : H → Set H) (U : Set H) :
    srgOn (opAdd (ofFun id) R) U = OnePoint.addComplexSet 1 (srgOn R U) := by
  have h := srgOn_opAdd_smul_id (1 : ℝ) R U; rwa [opSmul_one, opAdd_comm, Complex.ofReal_one] at h
/-- Relational inversion inverts `srgOn R U` onto the restricted range. -/
theorem srgOn_opInv (R : H → Set H) (U : Set H) :
    srgOn (opInv (restrictDomain R U)) (operatorRange (restrictDomain R U)) =
      OnePoint.invSet (srgOn R U) := by
  have hr : restrictDomain (opInv (restrictDomain R U)) (operatorRange (restrictDomain R U)) =
      opInv (restrictDomain R U) := by
    funext y; ext x; simp only [mem_restrictDomain_iff, mem_opInv_iff, mem_operatorRange_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨x, h⟩, h⟩⟩
  rw [srgOn_def, hr, srg_opInv, srgOn_def]
/-- Post-scaling `R` by nonzero `α : ℝ` scales `sgOn R U uStar` by `α`. -/
theorem sgOn_opSmul {α : ℝ} (hα : α ≠ 0) (R : H → Set H) (U : Set H) (uStar : H) :
    sgOn (opSmul α R) U uStar = OnePoint.smulRealSet α (sgOn R U uStar) :=
  eq_smulRealSet_of_parts hα (by rw [infty_mem_sgOn_iff, infty_mem_sgOn_iff,
      restrictDomain_opSmul, isAtMostSingleValued_opSmul_iff hα]) fun w ↦ by
    simp only [coe_mem_sgOn_iff, mem_opSmul_iff]
    refine ⟨fun ⟨u, _, _, s, hu, ⟨y, hy, rfl⟩, ⟨ys, hys, rfl⟩, hn, he⟩ ↦
        let ⟨b, hb⟩ := (exists_srgPoint_smul_left_iff hα hn).mp ⟨s, he⟩
        ⟨u, y, ys, b, hu, hy, hys, hn, hb⟩, fun ⟨u, y, ys, s, hu, hy, hys, hn, he⟩ ↦
        let ⟨b, hb⟩ := (exists_srgPoint_smul_left_iff hα hn).mpr ⟨s, he⟩
        ⟨u, α • y, α • ys, b, hu, ⟨y, hy, rfl⟩, ⟨ys, hys, rfl⟩, hn, hb⟩⟩
/-- Pre-scaling `R` by nonzero `α : ℝ` on `(α⁻¹ • ·) '' U` and `α⁻¹ • uStar` scales `sgOn`. -/
theorem sgOn_compSmulOp_image {α : ℝ} (hα : α ≠ 0) (R : H → Set H) (U : Set H) (uStar : H) :
    sgOn (compSmulOp α R) ((α⁻¹ • ·) '' U) (α⁻¹ • uStar) =
      OnePoint.smulRealSet α (sgOn R U uStar) :=
  eq_smulRealSet_of_parts hα (by rw [infty_mem_sgOn_iff, infty_mem_sgOn_iff,
      ← Set.image_insert_eq, restrictDomain_compSmulOp hα, isAtMostSingleValued_compSmulOp_iff hα])
    fun w ↦ by
      simp only [coe_mem_sgOn_iff, Set.mem_image, mem_compSmulOp_iff]
      refine ⟨fun ⟨_, y, ys, s, ⟨u, hu, rfl⟩, hy, hys, hn, he⟩ ↦ ?_,
        fun ⟨u, y, ys, s, hu, hy, hys, hn, he⟩ ↦ ?_⟩
      · have hn' : u ≠ uStar := fun h ↦ hn (by rw [h])
        obtain ⟨b, hb⟩ := (exists_srgPoint_smul_right_iff hα hn').mp ⟨s, he⟩
        exact ⟨u, y, ys, b, hu, by rwa [smul_inv_smul₀ hα] at hy,
          by rwa [smul_inv_smul₀ hα] at hys, hn', hb⟩
      · obtain ⟨b, hb⟩ := (exists_srgPoint_smul_right_iff hα hn).mpr ⟨s, he⟩
        exact ⟨_, y, ys, b, ⟨u, hu, rfl⟩, by rwa [smul_inv_smul₀ hα], by rwa [smul_inv_smul₀ hα],
          fun h ↦ hn (smul_right_injective H (inv_ne_zero hα) h), hb⟩
/-- On a linear subspace `U : Submodule ℝ H` anchored at `0`, pre-scaling `compSmulOp α R`
(`α ≠ 0`) scales `sgOn R U 0` by `α`. -/
theorem sgOn_compSmulOp_zero {α : ℝ} (hα : α ≠ 0) (R : H → Set H) (U : Submodule ℝ H) :
    sgOn (compSmulOp α R) (U : Set H) 0 = OnePoint.smulRealSet α (sgOn R (U : Set H) 0) := by
  simpa [smul_image_submodule hα U] using sgOn_compSmulOp_image hα R (U : Set H) 0
/-- Adding `c • Id` translates `sgOn R U uStar` by `c`. -/
theorem sgOn_opAdd_smul_id (c : ℝ) (R : H → Set H) (U : Set H) (uStar : H) :
    sgOn (opAdd R (opSmul c (ofFun id))) U uStar = OnePoint.addComplexSet c (sgOn R U uStar) := by
  have hm {x w : H} : w ∈ opAdd R (opSmul c (ofFun id)) x ↔ w - c • x ∈ R x := by
    simp only [mem_opAdd_iff, mem_opSmul_iff, mem_ofFun_iff, id_eq]
    exact ⟨fun ⟨u, hu, _, ⟨x', hx', hv⟩, h⟩ ↦ by subst hx'; rwa [← h, ← hv, add_sub_cancel_right],
      fun h ↦ ⟨w - c • x, h, c • x, ⟨x, rfl, rfl⟩, sub_add_cancel w (c • x)⟩⟩
  ext z; induction z using OnePoint.rec
  · rw [infty_mem_sgOn_iff, OnePoint.infty_mem_addComplexSet_iff, infty_mem_sgOn_iff,
      isAtMostSingleValued_restrictDomain_opAdd_smul_id_iff]
  · rw [OnePoint.coe_mem_addComplexSet_iff, coe_mem_sgOn_iff, coe_mem_sgOn_iff]
    refine ⟨fun ⟨u, y, ys, s, hu, hy, hys, hn, he⟩ ↦ ?_,
      fun ⟨u, y, ys, s, hu, hy, hys, hn, he⟩ ↦ ?_⟩
    · rw [hm] at hy hys; obtain ⟨b, hb⟩ := (exists_srgPoint_add_smul_id_iff (-c) hn).mp ⟨s, he⟩
      exact ⟨u, y - c • u, ys - c • uStar, b, hu, hy, hys, hn,
        by simpa [sub_eq_add_neg, ← neg_smul, add_comm] using hb⟩
    · obtain ⟨b, hb⟩ := (exists_srgPoint_add_smul_id_iff c hn).mp ⟨s, he⟩
      exact ⟨u, y + c • u, ys + c • uStar, b, hu, hm.mpr (by simpa using hy),
        hm.mpr (by simpa using hys), hn, by simpa [add_sub_cancel] using hb⟩
/-- Adding the identity operator translates `sgOn R U uStar` by `1`. -/
theorem sgOn_id_opAdd (R : H → Set H) (U : Set H) (uStar : H) :
    sgOn (opAdd (ofFun id) R) U uStar = OnePoint.addComplexSet 1 (sgOn R U uStar) := by
  simpa [-id_eq, opSmul_one, opAdd_comm] using sgOn_opAdd_smul_id (1 : ℝ) R U uStar
/-- Inclusion `invSet (sgOn R U uStar) ⊆ sgOn R⁻¹ (R(U)) yStar` whenever `R` is single-valued on
`U ∪ {uStar}` with `R uStar = {yStar}`. -/
theorem invSet_sgOn_subset_sgOn_opInv {R : H → Set H} {U : Set H} {uStar yStar : H}
    (hRu : R uStar = {yStar}) (hU : ∀ u ∈ U, (R u).Subsingleton) :
    OnePoint.invSet (sgOn R U uStar) ⊆ sgOn (opInv (restrictDomain R (insert uStar U)))
      (operatorRange (restrictDomain R U)) yStar := fun z hz ↦ by
  rw [OnePoint.mem_invSet_iff] at hz; induction z using OnePoint.rec
  · obtain ⟨u, y, y₀, _, hu, hy, hy₀, hne, h0⟩ := coe_mem_sgOn_iff.mp (by simpa using hz)
    have hy0 : y₀ = yStar := by simpa [hRu] using hy₀
    have hyy : y = yStar := (eq_of_srgPoint_eq_zero hne h0.symm).trans hy0
    rw [hyy] at hy; rw [hy0] at hy₀; rw [infty_mem_sgOn_iff, isAtMostSingleValued_iff]; push Not
    refine ⟨yStar, u, ?_, uStar, ?_, hne⟩ <;>
      simp [mem_restrictDomain_iff, mem_opInv_iff, hu, hy, hy₀]
  · rename_i w; rcases eq_or_ne w 0 with rfl | hw
    · refine absurd ((isAtMostSingleValued_iff (A := restrictDomain R (insert uStar U))).mpr
        fun x u hu v hv ↦ ?_) (infty_mem_sgOn_iff.mp (by simpa using hz))
      rw [mem_restrictDomain_iff, Set.mem_insert_iff] at hu hv
      rcases hu.1 with rfl | hx <;> [simp_all; exact hU x hx hu.2 hv.2]
    · obtain ⟨u, y, y₀, sgn, hu, hy, hy₀, hne, hweq⟩ :=
        coe_mem_sgOn_iff.mp (by rwa [OnePoint.extInv_coe_of_ne_zero hw] at hz)
      obtain rfl : y₀ = yStar := by simpa [hRu] using hy₀
      refine coe_mem_sgOn_iff.mpr ⟨y, u, uStar, !sgn, ⟨u, mem_restrictDomain_iff.mpr ⟨hu, hy⟩⟩, ?_,
        ?_, fun h ↦ inv_ne_zero hw (by simpa [h, srgPoint_same_val] using hweq),
        inv_injective (by rw [srgPoint_inv_symm, Bool.not_not, hweq])⟩ <;>
        simp [mem_opInv_iff, mem_restrictDomain_iff, hu, hy, hy₀]
/-- Exact inversion law for `sgOn` when `R` is single-valued and injective on `U ∪ {uStar}` with
`R uStar = {yStar}`. -/
theorem sgOn_opInv_of_singleValued_of_inj {R : H → Set H} {U : Set H} {uStar yStar : H}
    (hRu : R uStar = {yStar}) (hU : ∀ u ∈ U, (R u).Subsingleton)
    (hinj : IsAtMostSingleValued (opInv (restrictDomain R (insert uStar U)))) :
    sgOn (opInv (restrictDomain R (insert uStar U))) (operatorRange (restrictDomain R U)) yStar =
      OnePoint.invSet (sgOn R U uStar) := by
  refine Set.Subset.antisymm ?_ (invSet_sgOn_subset_sgOn_opInv hRu hU)
  intro z hz; rw [OnePoint.mem_invSet_iff]; induction z using OnePoint.rec
  · rw [infty_mem_sgOn_iff, isAtMostSingleValued_iff] at hz; push Not at hz
    obtain ⟨y, _, hx₁, _, hx₂, hxne⟩ := hz; exact absurd (isAtMostSingleValued_iff.mp hinj y
      (mem_restrictDomain_iff.mp hx₁).2 (mem_restrictDomain_iff.mp hx₂).2) hxne
  · obtain ⟨y, x, x₀, sgn, _, hx, hx₀, hyne, rfl⟩ := coe_mem_sgOn_iff.mp hz
    rw [mem_opInv_iff, mem_restrictDomain_iff] at hx hx₀
    obtain rfl : x₀ = uStar := isAtMostSingleValued_iff.mp hinj yStar
      (mem_opInv_iff.mpr (mem_restrictDomain_iff.mpr hx₀))
      (mem_opInv_iff.mpr (mem_restrictDomain_iff.mpr ⟨Set.mem_insert _ _, by simp [hRu]⟩))
    have hxne : x ≠ x₀ := fun h ↦ hyne (by simpa [h, hRu] using hx.2)
    rw [OnePoint.extInv_coe_of_ne_zero fun h0 ↦ hxne (eq_of_srgPoint_eq_zero hyne h0),
      coe_mem_sgOn_iff]
    exact ⟨x, y, yStar, !sgn, hx.1.resolve_left hxne, hx.2, by simp [hRu], hxne,
      srgPoint_inv_symm x x₀ y yStar sgn⟩

/-! #### Ryu–Hannah–Yin Sum Rule (`srgOn` and `sgOn`) -/

private noncomputable def perpVec (dx v : H) : H := v - (⟪v, dx⟫_ℝ / ‖dx‖ ^ 2) • dx
private lemma srgPoint_true_im_eq_norm_perpVec (v dx : H) (hdx : dx ≠ 0) :
    (srgPoint v 0 dx 0 true).im = ‖perpVec dx v‖ / ‖dx‖ := by
  have hp := norm_pos_iff.mpr hdx
  have hin : ⟪perpVec dx v, dx⟫_ℝ = 0 := by
    simp [perpVec, inner_sub_left, real_inner_smul_left, (sq_pos_of_pos hp).ne']
  have hid := congrArg (‖·‖ ^ 2)
    (show v = perpVec dx v + (⟪v, dx⟫_ℝ / ‖dx‖ ^ 2) • dx by simp only [perpVec]; abel)
  rw [norm_add_sq_real, real_inner_smul_right, hin, mul_zero, mul_zero, add_zero, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs] at hid; rw [srgPoint_im_true, sub_zero, sub_zero]
  refine (sq_eq_sq₀ (mul_nonneg (div_nonneg (norm_nonneg _) hp.le) (sin_zeroedAngle_nonneg _ _))
    (div_nonneg (norm_nonneg _) hp.le)).mp ?_
  rw [mul_pow, div_pow, show ‖v‖ ^ 2 / ‖dx‖ ^ 2 * Real.sin (zeroedAngle v dx) ^ 2 =
      ‖v‖ ^ 2 * ‖dx‖ ^ 2 * Real.sin (zeroedAngle v dx) ^ 2 / ‖dx‖ ^ 4 by field_simp [hp.ne'],
    sq_sin_zeroedAngle, hid]; field_simp [hp.ne']; ring
private lemma srgPoint_add_mem_chord_sum_right {dx du dv : H} (hdx : dx ≠ 0) :
    ∃ z₁ ∈ Complex.chordSeg (srgPoint du 0 dx 0 true),
      z₁ + srgPoint dv 0 dx 0 true = srgPoint (du + dv) 0 dx 0 true := by
  have hp := norm_pos_iff.mpr hdx
  have hadd : perpVec dx (du + dv) = perpVec dx du + perpVec dx dv := by
    simp only [perpVec, inner_add_left, add_div, add_smul]; abel
  refine ⟨⟨(srgPoint du 0 dx 0 true).re, (srgPoint (du + dv) 0 dx 0 true).im -
      (srgPoint dv 0 dx 0 true).im⟩, Complex.mem_chordSeg_iff_re_eq_and_abs_im_le.mpr ⟨rfl, ?_⟩,
    Complex.ext (by simp [srgPoint_re _ 0 hdx true, inner_add_left, add_div]) (by simp)⟩
  have h1 := hadd ▸ norm_add_le (perpVec dx du) (perpVec dx dv)
  have h2 : ‖perpVec dx dv‖ ≤ ‖perpVec dx (du + dv)‖ + ‖perpVec dx du‖ := by
    simpa [hadd] using norm_sub_le (perpVec dx (du + dv)) (perpVec dx du)
  simp only [srgPoint_true_im_eq_norm_perpVec _ dx hdx,
    abs_of_nonneg (div_nonneg (norm_nonneg _) hp.le)]
  rw [abs_sub_le_iff, ← sub_div, ← sub_div]
  exact ⟨div_le_div_of_nonneg_right (by linarith) hp.le,
    div_le_div_of_nonneg_right (by linarith) hp.le⟩
private lemma image2_conj_of (f : ℂ → ℂ → ℂ) {S₁ S₂ : Set ℂ} {z : ℂ}
    (hf : ∀ a b, conj (f a b) = f (conj a) (conj b)) (hc₁ : ∀ w, conj w ∈ S₁ ↔ w ∈ S₁)
    (hc₂ : ∀ w, conj w ∈ S₂ ↔ w ∈ S₂) (hz : z ∈ Set.image2 f S₁ S₂) :
    conj z ∈ Set.image2 f S₁ S₂ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hz; exact ⟨_, (hc₁ a).mpr ha, _, (hc₂ b).mpr hb, (hf a b).symm⟩
private lemma srgPoint_add_mem_finite_sum {x y u₁ u₂ v₁ v₂ : H} (hxy : x ≠ y) {S₁ S₂ : Set ℂ}
    (hc₁ : ∀ z, conj z ∈ S₁ ↔ z ∈ S₁) (hc₂ : ∀ z, conj z ∈ S₂ ↔ z ∈ S₂)
    (hu : srgPoint u₁ u₂ x y true ∈ S₁) (hv : srgPoint v₁ v₂ x y true ∈ S₂)
    (hchord : Complex.HasChordProperty S₁ ∨ Complex.HasChordProperty S₂) (sgn : Bool) :
    srgPoint (u₁ + v₁) (u₂ + v₂) x y sgn ∈ Set.image2 (· + ·) S₁ S₂ := by
  have hs (a b : H) : srgPoint (a - b) 0 (x - y) 0 true = srgPoint a b x y true := by
    simp [srgPoint_def]
  have hdw : (u₁ - u₂) + (v₁ - v₂) = (u₁ + v₁) - (u₂ + v₂) := by abel
  have htrue : srgPoint (u₁ + v₁) (u₂ + v₂) x y true ∈ Set.image2 (· + ·) S₁ S₂ := by
    rcases hchord with h₁ | h₂
    · obtain ⟨z₁, hz₁, heq⟩ :=
        srgPoint_add_mem_chord_sum_right (sub_ne_zero.mpr hxy) (du := u₁ - u₂) (dv := v₁ - v₂)
      exact ⟨z₁, h₁ _ hu (hs u₁ u₂ ▸ hz₁), _, hv, by rwa [hs v₁ v₂, hdw, hs] at heq⟩
    · obtain ⟨z₂, hz₂, heq⟩ :=
        srgPoint_add_mem_chord_sum_right (sub_ne_zero.mpr hxy) (du := v₁ - v₂) (dv := u₁ - u₂)
      exact ⟨_, hu, z₂, h₂ _ hv (hs v₁ v₂ ▸ hz₂),
        by rwa [add_comm, hs u₁ u₂, add_comm (v₁ - v₂), hdw, hs] at heq⟩
  cases sgn
  · simpa [conj_srgPoint] using image2_conj_of (· + ·) (map_add conj) hc₁ hc₂ htrue
  · exact htrue
private lemma srgOn_opAdd_coe_witness {R S : H → Set H} {U : Set H} {w : ℂ}
    (hw : (w : OnePoint ℂ) ∈ srgOn (opAdd R S) U) :
    ∃ x y sgn, x ≠ y ∧ ∃ u₁ ∈ R x, ∃ u₂ ∈ R y, ∃ v₁ ∈ S x, ∃ v₂ ∈ S y,
      w = srgPoint (u₁ + v₁) (u₂ + v₂) x y sgn ∧
      ((srgPoint u₁ u₂ x y true : ℂ) : OnePoint ℂ) ∈ srgOn R U ∧
      ((srgPoint v₁ v₂ x y true : ℂ) : OnePoint ℂ) ∈ srgOn S U := by
  obtain ⟨x, y, _, _, s, hx, hy, ⟨u₁, hu₁, v₁, hv₁, rfl⟩, ⟨u₂, hu₂, v₂, hv₂, rfl⟩, hxy, rfl⟩ :=
    coe_mem_srgOn_iff.mp hw
  exact ⟨x, y, s, hxy, u₁, hu₁, u₂, hu₂, v₁, hv₁, v₂, hv₂, rfl,
    coe_mem_srgOn_iff.mpr ⟨x, y, u₁, u₂, true, hx, hy, hu₁, hu₂, hxy, rfl⟩,
    coe_mem_srgOn_iff.mpr ⟨x, y, v₁, v₂, true, hx, hy, hv₁, hv₂, hxy, rfl⟩⟩
private lemma opAdd_calculus_of {R S : H → Set H} {U' : Set H}
    (G : (H → Set H) → Set (OnePoint ℂ))
    (hinf : ∀ A, OnePoint.infty ∈ G A ↔ ¬ IsAtMostSingleValued (restrictDomain A U'))
    (hcoe : ∀ w : ℂ, (w : OnePoint ℂ) ∈ G (opAdd R S) →
      ∃ x y sgn, x ≠ y ∧ ∃ u₁ ∈ R x, ∃ u₂ ∈ R y, ∃ v₁ ∈ S x, ∃ v₂ ∈ S y,
        w = srgPoint (u₁ + v₁) (u₂ + v₂) x y sgn ∧
        ((srgPoint u₁ u₂ x y true : ℂ) : OnePoint ℂ) ∈ G R ∧
        ((srgPoint v₁ v₂ x y true : ℂ) : OnePoint ℂ) ∈ G S)
    (hc₁ : ∀ z, conj z ∈ OnePoint.finitePart (G R) ↔ z ∈ OnePoint.finitePart (G R))
    (hc₂ : ∀ z, conj z ∈ OnePoint.finitePart (G S) ↔ z ∈ OnePoint.finitePart (G S))
    (hRn : (G R).Nonempty) (hSn : (G S).Nonempty) :
    (OnePoint.HasChordPropertySet (G R) ∨ OnePoint.HasChordPropertySet (G S) →
        G (opAdd R S) ⊆ OnePoint.addSet (G R) (G S)) ∧
      G (opAdd R S) ⊆ OnePoint.improvedSumSet (G R) (G S) := by
  have hsup {S₁ S₂ : Set (OnePoint ℂ)} (h₁ : G R ⊆ S₁) (h₂ : G S ⊆ S₂)
      (hc₁' : ∀ z, conj z ∈ OnePoint.finitePart S₁ ↔ z ∈ OnePoint.finitePart S₁)
      (hc₂' : ∀ z, conj z ∈ OnePoint.finitePart S₂ ↔ z ∈ OnePoint.finitePart S₂)
      (hs₁ : S₁.Nonempty) (hs₂ : S₂.Nonempty)
      (hch : OnePoint.HasChordPropertySet S₁ ∨ OnePoint.HasChordPropertySet S₂) :
      G (opAdd R S) ⊆ OnePoint.addSet S₁ S₂ := fun z hz ↦ by
    induction z using OnePoint.rec
    · rw [OnePoint.infty_mem_addSet_iff hs₁ hs₂]; exact (opAdd_multiVal_of_multiVal
        ((hinf _).mp hz)).imp (fun h ↦ h₁ ((hinf _).mpr h)) (fun h ↦ h₂ ((hinf _).mpr h))
    · obtain ⟨_, _, sgn, hne, _, _, _, _, _, _, _, _, rfl, hR, hS⟩ := hcoe _ hz
      exact OnePoint.coe_mem_addSet_iff.mpr
        (srgPoint_add_mem_finite_sum hne hc₁' hc₂' (h₁ hR) (h₂ hS) hch sgn)
  have hcC (S : Set (OnePoint ℂ)) (z : ℂ) : conj z ∈ OnePoint.finitePart
      (OnePoint.chordCompletionSet S) ↔ z ∈ OnePoint.finitePart
      (OnePoint.chordCompletionSet S) := by simp [← Complex.mem_conjSet_iff]
  have hs := OnePoint.subset_chordCompletionSet
  have hh := OnePoint.hasChordPropertySet_chordCompletionSet
  exact ⟨hsup Subset.rfl Subset.rfl hc₁ hc₂ hRn hSn, fun _ hz ↦
    ⟨hsup (hs _) Subset.rfl (hcC _) hc₂ (hRn.mono (hs _)) hSn (Or.inl (hh _)) hz,
     hsup Subset.rfl (hs _) hc₁ (hcC _) hRn (hSn.mono (hs _)) (Or.inr (hh _)) hz⟩⟩
private lemma srgOn_opAdd_calculus {R S : H → Set H} {U : Set H}
    (hRn : (srgOn R U).Nonempty) (hSn : (srgOn S U).Nonempty) :
    (OnePoint.HasChordPropertySet (srgOn R U) ∨ OnePoint.HasChordPropertySet (srgOn S U) →
        srgOn (opAdd R S) U ⊆ OnePoint.addSet (srgOn R U) (srgOn S U)) ∧
      srgOn (opAdd R S) U ⊆ OnePoint.improvedSumSet (srgOn R U) (srgOn S U) :=
  opAdd_calculus_of (fun A ↦ srgOn A U) (fun _ ↦ infty_mem_srgOn_iff)
    (fun _ ↦ srgOn_opAdd_coe_witness) (fun _ ↦ conj_mem_finitePart_srgOn_iff)
    (fun _ ↦ conj_mem_finitePart_srgOn_iff) hRn hSn
/-- **Ryu–Hannah–Yin Sum Rule** for `srgOn`: if at least one of `srgOn R U`, `srgOn S U` satisfies
the chord property and both SRGs are nonempty, then `srgOn (R + S) U ⊆ srgOn R U + srgOn S U`. -/
theorem srgOn_opAdd_subset_of_chord (R S : H → Set H) (U : Set H)
    (hRne : (srgOn R U).Nonempty) (hSne : (srgOn S U).Nonempty)
    (hchord : OnePoint.HasChordPropertySet (srgOn R U) ∨
      OnePoint.HasChordPropertySet (srgOn S U)) :
    srgOn (opAdd R S) U ⊆ OnePoint.addSet (srgOn R U) (srgOn S U) :=
  (srgOn_opAdd_calculus hRne hSne).1 hchord
/-- Single-valued `srgOn` sum rule without nonemptiness hypotheses. -/
theorem srgOn_opAdd_subset_of_chord_of_subsingleton (R S : H → Set H) (U : Set H)
    (hsub : ∀ x ∈ U, (R x).Subsingleton ∧ (S x).Subsingleton)
    (hchord : OnePoint.HasChordPropertySet (srgOn R U) ∨
      OnePoint.HasChordPropertySet (srgOn S U)) :
    srgOn (opAdd R S) U ⊆ OnePoint.addSet (srgOn R U) (srgOn S U) := fun z hz ↦ by
  induction z using OnePoint.rec
  · rcases opAdd_multiVal_of_multiVal (infty_mem_srgOn_iff.mp hz) with h | h <;>
      exact absurd (isAtMostSingleValued_iff.mpr fun x _ ha _ hb ↦ by
        rw [mem_restrictDomain_iff] at ha hb
        first | exact (hsub x ha.1).1 ha.2 hb.2 | exact (hsub x ha.1).2 ha.2 hb.2) h
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hR, hS⟩ := srgOn_opAdd_coe_witness hz
    exact srgOn_opAdd_subset_of_chord R S U ⟨_, hR⟩ ⟨_, hS⟩ hchord hz
/-- **Improved Sum Rule** for `srgOn` without chord assumptions. -/
theorem srgOn_opAdd_subset_improvedSumSet (R S : H → Set H) (U : Set H)
    (hRne : (srgOn R U).Nonempty) (hSne : (srgOn S U).Nonempty) :
    srgOn (opAdd R S) U ⊆ OnePoint.improvedSumSet (srgOn R U) (srgOn S U) :=
  (srgOn_opAdd_calculus hRne hSne).2
/-- Unconditional finite-part improved sum rule for `srgOn`. -/
theorem finitePart_srgOn_opAdd_subset_improvedSum (R S : H → Set H) (U : Set H) :
    OnePoint.finitePart (srgOn (opAdd R S) U) ⊆ Complex.improvedSum
      (OnePoint.finitePart (srgOn R U)) (OnePoint.finitePart (srgOn S U)) := fun _ hw ↦ by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hR, hS⟩ := srgOn_opAdd_coe_witness hw
  have h := srgOn_opAdd_subset_improvedSumSet R S U ⟨_, hR⟩ ⟨_, hS⟩ hw
  rwa [OnePoint.improvedSumSet_def, Set.mem_inter_iff, OnePoint.coe_mem_addSet_iff,
    OnePoint.coe_mem_addSet_iff, OnePoint.finitePart_chordCompletionSet,
    OnePoint.finitePart_chordCompletionSet] at h
private lemma sgOn_opAdd_calculus {R S : H → Set H} {U : Set H} {uStar : H}
    (hRn : (sgOn R U uStar).Nonempty) (hSn : (sgOn S U uStar).Nonempty) :
    (OnePoint.HasChordPropertySet (sgOn R U uStar) ∨
        OnePoint.HasChordPropertySet (sgOn S U uStar) →
        sgOn (opAdd R S) U uStar ⊆ OnePoint.addSet (sgOn R U uStar) (sgOn S U uStar)) ∧
      sgOn (opAdd R S) U uStar ⊆ OnePoint.improvedSumSet (sgOn R U uStar) (sgOn S U uStar) :=
  opAdd_calculus_of (fun A ↦ sgOn A U uStar) (fun _ ↦ infty_mem_sgOn_iff) (fun _ hw ↦ by
      obtain ⟨u, _, _, s, hu, ⟨u₁, hu₁, v₁, hv₁, rfl⟩, ⟨u₂, hu₂, v₂, hv₂, rfl⟩, hn, rfl⟩ :=
        coe_mem_sgOn_iff.mp hw
      exact ⟨u, uStar, s, hn, u₁, hu₁, u₂, hu₂, v₁, hv₁, v₂, hv₂, rfl,
        coe_mem_sgOn_iff.mpr ⟨u, u₁, u₂, true, hu, hu₁, hu₂, hn, rfl⟩,
        coe_mem_sgOn_iff.mpr ⟨u, v₁, v₂, true, hu, hv₁, hv₂, hn, rfl⟩⟩)
    (fun _ ↦ conj_mem_finitePart_sgOn_iff) (fun _ ↦ conj_mem_finitePart_sgOn_iff) hRn hSn
/-- **Scaled Graph Sum Rule**: if at least one of `sgOn R U uStar`, `sgOn S U uStar` satisfies
the chord property and both are nonempty, then
`sgOn (R + S) U uStar ⊆ sgOn R U uStar + sgOn S U uStar`. -/
theorem sgOn_opAdd_subset_of_chord (R S : H → Set H) (U : Set H) (uStar : H)
    (hRne : (sgOn R U uStar).Nonempty) (hSne : (sgOn S U uStar).Nonempty)
    (hchord : OnePoint.HasChordPropertySet (sgOn R U uStar) ∨
      OnePoint.HasChordPropertySet (sgOn S U uStar)) :
    sgOn (opAdd R S) U uStar ⊆ OnePoint.addSet (sgOn R U uStar) (sgOn S U uStar) :=
  (sgOn_opAdd_calculus hRne hSne).1 hchord
/-- **Improved Scaled Graph Sum Rule** without chord assumptions. -/
theorem sgOn_opAdd_subset_improvedSumSet (R S : H → Set H) (U : Set H) (uStar : H)
    (hRne : (sgOn R U uStar).Nonempty) (hSne : (sgOn S U uStar).Nonempty) :
    sgOn (opAdd R S) U uStar ⊆ OnePoint.improvedSumSet (sgOn R U uStar) (sgOn S U uStar) :=
  (sgOn_opAdd_calculus hRne hSne).2

/-! #### Ryu–Hannah–Yin Composition Rule (`srgOn` and `sgOn`) -/

private noncomputable def polarPt (r α : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)
private lemma conj_polarPt (r α : ℝ) : conj (polarPt r α) = polarPt r (-α) := by
  rw [polarPt, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; simp [polarPt]
private lemma zeroedAngle_sum_le_two_pi {a b c : H} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    zeroedAngle a c + zeroedAngle a b + zeroedAngle b c ≤ 2 * π := by
  have ht := zeroedAngle_le_add (neg_ne_zero.mpr hb) (x := a) (u := c)
  rw [zeroedAngle_of_ne_zero ha (neg_ne_zero.mpr hb), InnerProductGeometry.angle_neg_right,
    ← zeroedAngle_of_ne_zero ha hb, zeroedAngle_of_ne_zero (neg_ne_zero.mpr hb) hc,
    InnerProductGeometry.angle_neg_left, ← zeroedAngle_of_ne_zero hb hc] at ht; linarith
private lemma mem_rightArc_of_exp_angle {r θ s : ℝ} (hr : 0 < r) (hθ0 : 0 ≤ θ) (hθpi : θ ≤ π)
    (hs : |s| ≤ θ) : polarPt r s ∈ Complex.rightArc (polarPt r θ) := by
  rw [polarPt, polarPt, Complex.mem_rightArc_iff_abs_arg, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.arg_real_mul _ hr,
    Complex.arg_exp_mul_I θ, (toIocMod_eq_self Real.two_pi_pos).mpr
      ⟨by linarith [Real.pi_pos], by linarith⟩, abs_of_nonneg hθ0]
  exact ⟨s, abs_le.mp hs, rfl⟩
private lemma mem_leftArc_of_exp_angle {r θ ψ : ℝ} (hr : 0 < r) (hθ0 : 0 ≤ θ) (hθpi : θ ≤ π)
    (hlo : θ ≤ ψ) (hhi : ψ ≤ 2 * π - θ) : polarPt r ψ ∈ Complex.leftArc (polarPt r θ) := by
  have hn (α : ℝ) : -polarPt r α = polarPt r (α - π) := by
    rw [polarPt, polarPt, Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
    ring
  rw [Complex.mem_leftArc_iff, hn ψ, hn θ, Complex.mem_rightArc_iff_abs_arg, polarPt, polarPt,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I,
    mul_one, Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I]
  refine ⟨ψ - π, ?_, rfl⟩
  rcases eq_or_lt_of_le hθ0 with rfl | _
  · rw [← toIocMod_add_zsmul Real.two_pi_pos (-π) (0 - π) 1,
      show (0 - π : ℝ) + (1 : ℤ) • (2 * π) = π by ring, (toIocMod_eq_self Real.two_pi_pos).mpr
        ⟨by linarith [Real.pi_pos], by linarith⟩, abs_of_nonneg Real.pi_nonneg]
    exact ⟨by linarith, by linarith⟩
  · rw [(toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith, by linarith⟩,
      abs_of_nonpos (by linarith), neg_sub]; exact ⟨by linarith, by linarith⟩
private lemma mul_polar_eq (r₁ r₂ α β θ : ℝ) (h : α + β = θ) :
    polarPt r₁ α * polarPt r₂ β = polarPt (r₁ * r₂) θ := by
  rw [polarPt, polarPt, polarPt, mul_mul_mul_comm, ← Complex.ofReal_mul, ← Complex.exp_add]
  congr 2; rw [← h]; push_cast; ring
private lemma srgPoint_comp_mem_finite_prod {x₁ x₂ u₁ u₂ w₁ w₂ : H}
    (hx : x₁ ≠ x₂) (hu : u₁ ≠ u₂) {S₁ S₂ : Set ℂ}
    (hconj₁ : ∀ z, conj z ∈ S₁ ↔ z ∈ S₁) (hconj₂ : ∀ z, conj z ∈ S₂ ↔ z ∈ S₂)
    (hT : srgPoint w₁ w₂ u₁ u₂ true ∈ S₁) (hR : srgPoint u₁ u₂ x₁ x₂ true ∈ S₂)
    (hArc : (∀ z ∈ S₁, Complex.rightArc z ⊆ S₁) ∨ (∀ z ∈ S₁, Complex.leftArc z ⊆ S₁) ∨
      (∀ z ∈ S₂, Complex.rightArc z ⊆ S₂) ∨ (∀ z ∈ S₂, Complex.leftArc z ⊆ S₂)) (sgn : Bool) :
    srgPoint w₁ w₂ x₁ x₂ sgn ∈ Set.image2 (· * ·) S₁ S₂ := by
  have htrue : srgPoint w₁ w₂ x₁ x₂ true ∈ Set.image2 (· * ·) S₁ S₂ := by
    rcases eq_or_ne w₁ w₂ with rfl | hw
    · exact ⟨0, by simpa [srgPoint_same_val] using hT, _, hR, by simp⟩
    · have hdx := sub_ne_zero.mpr hx; have hdu := sub_ne_zero.mpr hu
      have hdw := sub_ne_zero.mpr hw
      let r₁ := ‖w₁ - w₂‖ / ‖u₁ - u₂‖; let r₂ := ‖u₁ - u₂‖ / ‖x₁ - x₂‖
      let θ₁ := zeroedAngle (w₁ - w₂) (u₁ - u₂); let θ₂ := zeroedAngle (u₁ - u₂) (x₁ - x₂)
      let θ := zeroedAngle (w₁ - w₂) (x₁ - x₂)
      have hr₁ : 0 < r₁ := div_pos (norm_pos_iff.mpr hdw) (norm_pos_iff.mpr hdu)
      have hr₂ : 0 < r₂ := div_pos (norm_pos_iff.mpr hdu) (norm_pos_iff.mpr hdx)
      have htri : θ ≤ θ₁ + θ₂ := zeroedAngle_le_add hdu
      have htri₁ : θ₁ ≤ θ + θ₂ := by
        simpa [zeroedAngle_comm (x₁ - x₂) (u₁ - u₂)] using
          zeroedAngle_le_add hdx (x := w₁ - w₂) (u := u₁ - u₂)
      have htri₂ : θ₂ ≤ θ + θ₁ := by
        simpa [zeroedAngle_comm (u₁ - u₂) (w₁ - w₂), add_comm] using
          zeroedAngle_le_add hdw (x := u₁ - u₂) (u := x₁ - x₂)
      have hper : θ + θ₁ + θ₂ ≤ 2 * π := zeroedAngle_sum_le_two_pi hdw hdu hdx
      have hp (a b c d : H) : srgPoint a b c d true =
          polarPt (‖a - b‖ / ‖c - d‖) (zeroedAngle (a - b) (c - d)) := by
        simp [srgPoint_def, polarPt]
      have hz' : srgPoint w₁ w₂ x₁ x₂ true = polarPt (r₁ * r₂) θ := by
        simp [srgPoint_def, polarPt, θ, r₁, r₂, div_mul_div_cancel₀ (norm_pos_iff.mpr hdu).ne']
      rcases hArc with hR₁ | hL₁ | hR₂ | hL₂
      · exact ⟨_, hR₁ _ hT (hp w₁ w₂ u₁ u₂ ▸ mem_rightArc_of_exp_angle hr₁
            (zeroedAngle_nonneg _ _) (zeroedAngle_le_pi _ _) (s := θ - θ₂)
            (abs_le.mpr ⟨by linarith, by linarith⟩)),
          _, hR, by rw [hp u₁ u₂ x₁ x₂, hz']; exact mul_polar_eq _ _ _ _ _ (by ring)⟩
      · exact ⟨_, hL₁ _ hT (hp w₁ w₂ u₁ u₂ ▸ mem_leftArc_of_exp_angle hr₁ (zeroedAngle_nonneg _ _)
            (zeroedAngle_le_pi _ _) htri₁ (by linarith)), _, (hconj₂ _).mpr hR,
          by rw [hp u₁ u₂ x₁ x₂, conj_polarPt, hz']; exact mul_polar_eq _ _ _ _ _ (by ring)⟩
      · exact ⟨_, hT, _, hR₂ _ hR (hp u₁ u₂ x₁ x₂ ▸ mem_rightArc_of_exp_angle hr₂
            (zeroedAngle_nonneg _ _) (zeroedAngle_le_pi _ _) (s := θ - θ₁)
            (abs_le.mpr ⟨by linarith, by linarith⟩)),
          by rw [hp w₁ w₂ u₁ u₂, hz']; exact mul_polar_eq _ _ _ _ _ (by ring)⟩
      · exact ⟨_, (hconj₁ _).mpr hT, _, hL₂ _ hR (hp u₁ u₂ x₁ x₂ ▸ mem_leftArc_of_exp_angle hr₂
            (zeroedAngle_nonneg _ _) (zeroedAngle_le_pi _ _) htri₂ (by linarith)),
          by rw [hp w₁ w₂ u₁ u₂, conj_polarPt, hz']; exact mul_polar_eq _ _ _ _ _ (by ring)⟩
  cases sgn
  · simpa [conj_srgPoint] using image2_conj_of (· * ·) (map_mul conj) hconj₁ hconj₂ htrue
  · exact htrue
private lemma opComp_calculus_of {T : H → Set H} {Y' : Set H}
    {G_comp G_T G_R : Set (OnePoint ℂ)}
    (hinf : OnePoint.infty ∈ G_comp → OnePoint.infty ∈ G_T ∨ OnePoint.infty ∈ G_R)
    (hT_sv : OnePoint.infty ∉ G_T → IsAtMostSingleValued (restrictDomain T Y'))
    (hcoe : ∀ w : ℂ, (w : OnePoint ℂ) ∈ G_comp →
      ∃ x₁ x₂ u₁ u₂ w₁ w₂ sgn, x₁ ≠ x₂ ∧ w₁ ∈ T u₁ ∧ w₂ ∈ T u₂ ∧ u₁ ∈ Y' ∧ u₂ ∈ Y' ∧
        ((srgPoint u₁ u₂ x₁ x₂ true : ℂ) : OnePoint ℂ) ∈ G_R ∧
        (u₁ ≠ u₂ → ((srgPoint w₁ w₂ u₁ u₂ true : ℂ) : OnePoint ℂ) ∈ G_T) ∧
        w = srgPoint w₁ w₂ x₁ x₂ sgn)
    (hcT : ∀ z, conj z ∈ OnePoint.finitePart G_T ↔ z ∈ OnePoint.finitePart G_T)
    (hcR : ∀ z, conj z ∈ OnePoint.finitePart G_R ↔ z ∈ OnePoint.finitePart G_R)
    (hRne : G_R.Nonempty) (hTne : G_T.Nonempty)
    (h0inf : ¬ (((0 : ℂ) : OnePoint ℂ) ∈ G_R ∧ OnePoint.infty ∈ G_T)) :
    (OnePoint.HasArcPropertySet G_R ∨ OnePoint.HasArcPropertySet G_T →
        G_comp ⊆ OnePoint.mulSet G_T G_R) ∧
      G_comp ⊆ OnePoint.improvedProdSet G_T G_R := by
  have hsup {S_T S_R : Set (OnePoint ℂ)} (hsubT : G_T ⊆ S_T) (hsubR : G_R ⊆ S_R)
      (hcsT : ∀ z, conj z ∈ OnePoint.finitePart S_T ↔ z ∈ OnePoint.finitePart S_T)
      (hcsR : ∀ z, conj z ∈ OnePoint.finitePart S_R ↔ z ∈ OnePoint.finitePart S_R)
      (hRn : S_R.Nonempty) (hTn : S_T.Nonempty) (hTi : OnePoint.infty ∈ S_T ↔ OnePoint.infty ∈ G_T)
      (hArc : OnePoint.HasArcPropertySet S_R ∨ OnePoint.HasArcPropertySet S_T) :
      G_comp ⊆ OnePoint.mulSet S_T S_R := fun z hz ↦ by
    induction z using OnePoint.rec
    · rw [OnePoint.infty_mem_mulSet_iff hTn hRn]; exact (hinf hz).imp (hsubT ·) (hsubR ·)
    · obtain ⟨x₁, x₂, u₁, u₂, w₁, w₂, sgn, hne, hwu₁, hwu₂, hu₁Y, hu₂Y, hR, hT, rfl⟩ := hcoe _ hz
      rw [OnePoint.coe_mem_mulSet_iff]; rcases eq_or_ne u₁ u₂ with rfl | hune
      · have h0 : ((0 : ℂ) : OnePoint ℂ) ∈ G_R := by simpa [srgPoint_same_val] using hR
        have hni : OnePoint.infty ∉ S_T := fun hi ↦ h0inf ⟨h0, hTi.mp hi⟩
        have hw := isAtMostSingleValued_iff.mp (hT_sv (mt hTi.mpr hni)) u₁
          (mem_restrictDomain_iff.mpr ⟨hu₁Y, hwu₁⟩) (mem_restrictDomain_iff.mpr ⟨hu₂Y, hwu₂⟩)
        obtain ⟨c, hc⟩ := hTn; induction c using OnePoint.rec <;>
          [exact absurd hc hni; exact ⟨_, hc, 0, hsubR h0, by simp [hw]⟩]
      · exact srgPoint_comp_mem_finite_prod hne hune hcsT hcsR (hsubT (hT hune)) (hsubR hR)
          (hArc.elim (fun h ↦ Or.inr (Or.inr h)) (·.elim Or.inl (Or.inr ∘ Or.inl))) sgn
  have harc (C : Set (OnePoint ℂ) → Set (OnePoint ℂ)) (hs : ∀ S, S ⊆ C S)
      (hc : ∀ S z, conj z ∈ OnePoint.finitePart (C S) ↔ z ∈ OnePoint.finitePart (C S))
      (hi : ∀ S, OnePoint.infty ∈ C S ↔ OnePoint.infty ∈ S)
      (ha : ∀ S, OnePoint.HasArcPropertySet (C S)) :
      G_comp ⊆ OnePoint.mulSet (C G_T) G_R ∧ G_comp ⊆ OnePoint.mulSet G_T (C G_R) :=
    ⟨hsup (hs _) Subset.rfl (hc _) hcR hRne (hTne.mono (hs _)) (hi _) (Or.inr (ha _)),
     hsup Subset.rfl (hs _) hcT (hc _) (hRne.mono (hs _)) hTne Iff.rfl (Or.inl (ha _))⟩
  have hR := harc OnePoint.rightArcCompletionSet OnePoint.subset_rightArcCompletionSet
    (fun _ _ ↦ by simp only [OnePoint.finitePart_rightArcCompletionSet,
      Complex.mem_rightArcCompletion_iff, Complex.conj_mem_rightArc_iff])
    (fun _ ↦ by simp) (fun _ ↦ Or.inl (OnePoint.hasRightArcPropertySet_rightArcCompletionSet _))
  have hL := harc OnePoint.leftArcCompletionSet OnePoint.subset_leftArcCompletionSet
    (fun _ _ ↦ by simp only [OnePoint.finitePart_leftArcCompletionSet,
      Complex.mem_leftArcCompletion_iff, Complex.conj_mem_leftArc_iff])
    (fun _ ↦ by simp) (fun _ ↦ Or.inr (OnePoint.hasLeftArcPropertySet_leftArcCompletionSet _))
  exact ⟨hsup Subset.rfl Subset.rfl hcT hcR hRne hTne Iff.rfl,
    fun _ hz ↦ ⟨⟨⟨hR.1 hz, hR.2 hz⟩, hL.1 hz⟩, hL.2 hz⟩⟩
private lemma srgOn_opComp_calculus {R T : H → Set H} {U Y : Set H}
    (hsub : ∀ u ∈ U, R u ⊆ Y) (hRne : (srgOn R U).Nonempty) (hTne : (srgOn T Y).Nonempty)
    (h0inf : ¬ (((0 : ℂ) : OnePoint ℂ) ∈ srgOn R U ∧ OnePoint.infty ∈ srgOn T Y)) :
    (OnePoint.HasArcPropertySet (srgOn R U) ∨ OnePoint.HasArcPropertySet (srgOn T Y) →
        srgOn (opComp T R) U ⊆ OnePoint.mulSet (srgOn T Y) (srgOn R U)) ∧
      srgOn (opComp T R) U ⊆ OnePoint.improvedProdSet (srgOn T Y) (srgOn R U) :=
  opComp_calculus_of (fun hz ↦ (opComp_multiVal_of_multiVal hsub
      (infty_mem_srgOn_iff.mp hz)).imp infty_mem_srgOn_iff.mpr infty_mem_srgOn_iff.mpr)
    (fun h ↦ not_not.mp (infty_mem_srgOn_iff.not.mp h)) (fun _ hz ↦ by
      obtain ⟨x₁, x₂, w₁, w₂, s, hx₁, hx₂, ⟨u₁, hu₁, hwu₁⟩, ⟨u₂, hu₂, hwu₂⟩, hn, rfl⟩ :=
        coe_mem_srgOn_iff.mp hz
      exact ⟨x₁, x₂, u₁, u₂, w₁, w₂, s, hn, hwu₁, hwu₂, hsub x₁ hx₁ hu₁, hsub x₂ hx₂ hu₂,
        coe_mem_srgOn_iff.mpr ⟨x₁, x₂, u₁, u₂, true, hx₁, hx₂, hu₁, hu₂, hn, rfl⟩,
        fun hu ↦ coe_mem_srgOn_iff.mpr ⟨u₁, u₂, w₁, w₂, true, hsub x₁ hx₁ hu₁,
          hsub x₂ hx₂ hu₂, hwu₁, hwu₂, hu, rfl⟩, rfl⟩)
    (fun _ ↦ conj_mem_finitePart_srgOn_iff)
    (fun _ ↦ conj_mem_finitePart_srgOn_iff) hRne hTne h0inf
/-- **Ryu–Hannah–Yin Composition Rule** for `srgOn`: when `R(U) ⊆ Y`, both SRGs are nonempty,
`¬ (0 ∈ srgOn R U ∧ ∞ ∈ srgOn T Y)`, and at least one of `srgOn R U`, `srgOn T Y` satisfies an arc
property, we have `srgOn (T ∘ R) U ⊆ srgOn T Y * srgOn R U`. -/
theorem srgOn_opComp_subset_of_arc (R T : H → Set H) (U Y : Set H)
    (hsub : ∀ u ∈ U, R u ⊆ Y) (hRne : (srgOn R U).Nonempty) (hTne : (srgOn T Y).Nonempty)
    (h0inf : ¬ (((0 : ℂ) : OnePoint ℂ) ∈ srgOn R U ∧ OnePoint.infty ∈ srgOn T Y))
    (hArc : OnePoint.HasArcPropertySet (srgOn R U) ∨ OnePoint.HasArcPropertySet (srgOn T Y)) :
    srgOn (opComp T R) U ⊆ OnePoint.mulSet (srgOn T Y) (srgOn R U) :=
  (srgOn_opComp_calculus hsub hRne hTne h0inf).1 hArc
/-- **Improved Composition Rule** for `srgOn` without arc hypotheses. -/
theorem srgOn_opComp_subset_improvedProdSet (R T : H → Set H) (U Y : Set H)
    (hsub : ∀ u ∈ U, R u ⊆ Y) (hRne : (srgOn R U).Nonempty) (hTne : (srgOn T Y).Nonempty)
    (h0inf : ¬ (((0 : ℂ) : OnePoint ℂ) ∈ srgOn R U ∧ OnePoint.infty ∈ srgOn T Y)) :
    srgOn (opComp T R) U ⊆ OnePoint.improvedProdSet (srgOn T Y) (srgOn R U) :=
  (srgOn_opComp_calculus hsub hRne hTne h0inf).2
private lemma sgOn_opComp_calculus {R T : H → Set H} {U Y : Set H} {uStar yStar : H}
    (hRu : R uStar = {yStar}) (hsub : ∀ u ∈ U, R u ⊆ Y)
    (hRne : (sgOn R U uStar).Nonempty) (hTne : (sgOn T Y yStar).Nonempty)
    (h0inf : ¬ (((0 : ℂ) : OnePoint ℂ) ∈ sgOn R U uStar ∧ OnePoint.infty ∈ sgOn T Y yStar)) :
    (OnePoint.HasArcPropertySet (sgOn R U uStar) ∨ OnePoint.HasArcPropertySet (sgOn T Y yStar) →
        sgOn (opComp T R) U uStar ⊆ OnePoint.mulSet (sgOn T Y yStar) (sgOn R U uStar)) ∧
      sgOn (opComp T R) U uStar ⊆ OnePoint.improvedProdSet (sgOn T Y yStar) (sgOn R U uStar) :=
  opComp_calculus_of (fun hz ↦ by
      have hsub' : ∀ x ∈ insert uStar U, R x ⊆ insert yStar Y := by
        rintro x (rfl | hx) y hy
        · exact Set.mem_insert_iff.mpr (Or.inl (by simpa [hRu] using hy))
        · exact Set.mem_insert_of_mem _ (hsub x hx hy)
      exact (opComp_multiVal_of_multiVal hsub' (infty_mem_sgOn_iff.mp hz)).imp
        infty_mem_sgOn_iff.mpr infty_mem_sgOn_iff.mpr)
    (fun h ↦ not_not.mp (infty_mem_sgOn_iff.not.mp h)) (fun _ hz ↦ by
      obtain ⟨u, w₁, w₂, s, hu, ⟨u₁, hu₁, hwu₁⟩, ⟨u₂, hu₂, hwu₂⟩, hn, rfl⟩ :=
        coe_mem_sgOn_iff.mp hz
      obtain rfl : u₂ = yStar := by simpa [hRu] using hu₂
      exact ⟨u, uStar, u₁, u₂, w₁, w₂, s, hn, hwu₁, hwu₂,
        Set.mem_insert_of_mem _ (hsub u hu hu₁), Set.mem_insert _ _,
        coe_mem_sgOn_iff.mpr ⟨u, u₁, u₂, true, hu, hu₁, hu₂, hn, rfl⟩,
        fun h1 ↦ coe_mem_sgOn_iff.mpr ⟨u₁, w₁, w₂, true, hsub u hu hu₁, hwu₁, hwu₂, h1, rfl⟩,
        rfl⟩)
    (fun _ ↦ conj_mem_finitePart_sgOn_iff) (fun _ ↦ conj_mem_finitePart_sgOn_iff) hRne hTne h0inf
/-- **Scaled Graph Composition Rule**: if `R uStar = {yStar}`, `R(U) ⊆ Y`, both SGs are
nonempty, `¬ (0 ∈ sgOn R U uStar ∧ ∞ ∈ sgOn T Y yStar)`, and at least one SG satisfies an arc
property, then `sgOn (T ∘ R) U uStar ⊆ sgOn T Y yStar * sgOn R U uStar`. -/
theorem sgOn_opComp_subset_of_arc (R T : H → Set H) (U Y : Set H) (uStar yStar : H)
    (hRu : R uStar = {yStar}) (hsub : ∀ u ∈ U, R u ⊆ Y)
    (hRne : (sgOn R U uStar).Nonempty) (hTne : (sgOn T Y yStar).Nonempty)
    (h0inf : ¬ (((0 : ℂ) : OnePoint ℂ) ∈ sgOn R U uStar ∧ OnePoint.infty ∈ sgOn T Y yStar))
    (hArc : OnePoint.HasArcPropertySet (sgOn R U uStar) ∨
      OnePoint.HasArcPropertySet (sgOn T Y yStar)) :
    sgOn (opComp T R) U uStar ⊆ OnePoint.mulSet (sgOn T Y yStar) (sgOn R U uStar) :=
  (sgOn_opComp_calculus hRu hsub hRne hTne h0inf).1 hArc
/-- **Improved Scaled Graph Composition Rule** without arc hypotheses. -/
theorem sgOn_opComp_subset_improvedProdSet (R T : H → Set H) (U Y : Set H) (uStar yStar : H)
    (hRu : R uStar = {yStar}) (hsub : ∀ u ∈ U, R u ⊆ Y)
    (hRne : (sgOn R U uStar).Nonempty) (hTne : (sgOn T Y yStar).Nonempty)
    (h0inf : ¬ (((0 : ℂ) : OnePoint ℂ) ∈ sgOn R U uStar ∧ OnePoint.infty ∈ sgOn T Y yStar)) :
    sgOn (opComp T R) U uStar ⊆ OnePoint.improvedProdSet (sgOn T Y yStar) (sgOn R U uStar) :=
  (sgOn_opComp_calculus hRu hsub hRne hTne h0inf).2
end RestrictedGraphs

/-! #### Incremental and Non-Incremental Gain-Radius Identities -/

section Gains
variable {H : Type*} [NormedAddCommGroup H]
/-- Incremental induced gain of `R : H → Set H` on `U : Set H`, or `⊤` if multi-valued on `U`. -/
noncomputable def incGainOn (R : H → Set H) (U : Set H) : ℝ≥0∞ := by
  classical exact if IsAtMostSingleValued (restrictDomain R U) then
    ⨆ (x ∈ U) (y ∈ U) (_ : x ≠ y) (u ∈ R x) (v ∈ R y), ENNReal.ofReal (‖u - v‖ / ‖x - y‖)
  else ⊤
theorem incGainOn_def (R : H → Set H) (U : Set H) : incGainOn R U = by
    classical exact if IsAtMostSingleValued (restrictDomain R U) then
      ⨆ (x ∈ U) (y ∈ U) (_ : x ≠ y) (u ∈ R x) (v ∈ R y), ENNReal.ofReal (‖u - v‖ / ‖x - y‖)
    else ⊤ := by rfl
/-- Global incremental induced gain `incGain A = incGainOn A Set.univ` of `A : H → Set H`. -/
noncomputable def incGain (A : H → Set H) : ℝ≥0∞ := incGainOn A Set.univ
theorem incGain_def (A : H → Set H) : incGain A = incGainOn A Set.univ := by rfl
/-- Non-incremental induced gain of `R : H → Set H` on `U` around `0`, or `⊤` if multi-valued on
`U ∪ {0}`. -/
noncomputable def nonIncGainOn (R : H → Set H) (U : Set H) : ℝ≥0∞ := by
  classical exact if IsAtMostSingleValued (restrictDomain R (insert 0 U)) then
    ⨆ (u ∈ U) (_ : u ≠ 0) (y ∈ R u), ENNReal.ofReal (‖y‖ / ‖u‖) else ⊤
theorem nonIncGainOn_def (R : H → Set H) (U : Set H) : nonIncGainOn R U = by
    classical exact if IsAtMostSingleValued (restrictDomain R (insert 0 U)) then
      ⨆ (u ∈ U) (_ : u ≠ 0) (y ∈ R u), ENNReal.ofReal (‖y‖ / ‖u‖) else ⊤ := by rfl
/-- Global non-incremental induced gain `nonIncGain R = nonIncGainOn R Set.univ`. -/
noncomputable def nonIncGain (R : H → Set H) : ℝ≥0∞ := nonIncGainOn R Set.univ
theorem nonIncGain_def (R : H → Set H) : nonIncGain R = nonIncGainOn R Set.univ := by rfl
/-- Bridge between finite incremental gain bound and `IsSetLipschitz`. -/
theorem incGain_le_ofReal_iff {A : H → Set H} {L : ℝ} (hL : 0 ≤ L) :
    incGain A ≤ ENNReal.ofReal L ↔ IsSetLipschitz L A := by
  classical rw [incGain_def, incGainOn_def, restrictDomain_univ, isSetLipschitz_iff]
  by_cases hsv : IsAtMostSingleValued A
  · simp only [hsv, ↓reduceIte, iSup_le_iff, Set.mem_univ, true_implies]
    refine ⟨fun h x y u v hu hv ↦ ?_, fun h x y hne u hu v hv ↦
      ENNReal.ofReal_le_ofReal ((div_le_iff₀ (norm_sub_pos_iff.mpr hne)).mpr (h hu hv))⟩
    rcases eq_or_ne x y with rfl | hne
    · rw [isAtMostSingleValued_iff.mp hsv x hu hv, sub_self, norm_zero]; positivity
    · exact (div_le_iff₀ (norm_sub_pos_iff.mpr hne)).mp
        ((ENNReal.ofReal_le_ofReal_iff hL).mp (h x y hne u hu v hv))
  · simp only [hsv, ↓reduceIte, top_le_iff, ENNReal.ofReal_ne_top, false_iff]
    exact fun h ↦ hsv (IsSetLipschitz.isAtMostSingleValued h)
end Gains

section GainRadius
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
private lemma srgRadius_ite_eq {S : Set (OnePoint ℂ)} (hsv : Prop) (d : Decidable hsv)
    (hinf : OnePoint.infty ∈ S ↔ ¬ hsv) {r : ℝ≥0∞}
    (h1 : hsv → ∀ w : ℂ, (w : OnePoint ℂ) ∈ S → ENNReal.ofReal ‖w‖ ≤ r)
    (h2 : hsv → r ≤ OnePoint.srgRadius S) : OnePoint.srgRadius S = @ite ℝ≥0∞ hsv d r ⊤ := by
  by_cases h : hsv <;> simp only [h, ↓reduceIte]
  · refine le_antisymm (OnePoint.srgRadius_le_iff.mpr fun z hz ↦ ?_) (h2 h)
    induction z using OnePoint.rec <;> [exact absurd hz (hinf.not.mpr (not_not.mpr h));
      simpa [OnePoint.extDist_coe_coe, sub_zero] using h1 h _ hz]
  · exact top_le_iff.mp (by simpa using OnePoint.extDist_zero_le_srgRadius (hinf.mpr h))
/-- Restricted SRG radius equals the incremental gain: `srgRadius (srgOn R U) = incGainOn R U`. -/
theorem srgRadius_srgOn_eq_incGainOn (R : H → Set H) (U : Set H) :
    OnePoint.srgRadius (srgOn R U) = incGainOn R U := by
  rw [incGainOn_def]; refine srgRadius_ite_eq _ _ infty_mem_srgOn_iff (fun _ w hw ↦ ?_)
    (fun _ ↦ iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ iSup_le fun hne ↦ iSup₂_le fun u hu ↦
    iSup₂_le fun v hv ↦ by
      simpa [OnePoint.extDist_coe_coe, norm_srgPoint] using OnePoint.extDist_zero_le_srgRadius
        (coe_mem_srgOn_iff.mpr ⟨x, y, u, v, true, hx, hy, hu, hv, hne, rfl⟩))
  obtain ⟨x, y, u, v, _, hx, hy, hu, hv, hne, rfl⟩ := coe_mem_srgOn_iff.mp hw; rw [norm_srgPoint]
  exact le_iSup₂_of_le x hx <| le_iSup₂_of_le y hy <| le_iSup_of_le hne <|
    le_iSup₂_of_le u hu <| le_iSup₂_of_le v hv le_rfl
/-- Global SRG radius equals incremental gain: `srgRadius (srg A) = incGain A`. -/
theorem srgRadius_srg_eq_incGain (A : H → Set H) : OnePoint.srgRadius (srg A) = incGain A := by
  simpa [srgOn_univ, incGain_def] using srgRadius_srgOn_eq_incGainOn A Set.univ
/-- Restricted SG radius at `0` equals non-incremental gain when `R 0 = {0}`. -/
theorem srgRadius_sgOn_zero_eq_nonIncGainOn {R : H → Set H} (U : Set H) (h0 : R 0 = {0}) :
    OnePoint.srgRadius (sgOn R U 0) = nonIncGainOn R U := by
  rw [nonIncGainOn_def]; refine srgRadius_ite_eq _ _ infty_mem_sgOn_iff (fun _ w hw ↦ ?_)
    (fun _ ↦ iSup₂_le fun u hu ↦ iSup_le fun hne ↦ iSup₂_le fun y hy ↦ by
      simpa [OnePoint.extDist_coe_coe, norm_srgPoint] using OnePoint.extDist_zero_le_srgRadius
        (coe_mem_sgOn_iff.mpr ⟨u, y, 0, true, hu, hy, by simp [h0], hne, rfl⟩))
  obtain ⟨u, y, y₀, _, hu, hy, hy₀, hne, rfl⟩ := coe_mem_sgOn_iff.mp hw
  obtain rfl : y₀ = 0 := by simpa [h0] using hy₀
  rw [norm_srgPoint, sub_zero, sub_zero]
  exact le_iSup₂_of_le u hu <| le_iSup_of_le hne <| le_iSup₂_of_le y hy le_rfl
/-- Global SG radius at `0` equals non-incremental gain when `R 0 = {0}`. -/
theorem srgRadius_sg_zero_eq_nonIncGain {R : H → Set H} (h0 : R 0 = {0}) :
    OnePoint.srgRadius (sgOn R Set.univ 0) = nonIncGain R :=
  srgRadius_sgOn_zero_eq_nonIncGainOn Set.univ h0
end GainRadius

/-! ### Non-Vacuity and Sharpness Witnesses on `EuclideanSpace` -/

section Witnesses
private noncomputable def bVec {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j ↦ if j = i then (1 : ℝ) else 0)
private lemma bVec_ne_zero {n : ℕ} (i : Fin n) : bVec i ≠ 0 := fun h ↦ by
  simpa [bVec] using congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) h
private lemma inner_bVec3 (i j : Fin 3) : ⟪bVec i, bVec j⟫_ℝ = if i = j then 1 else 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp [bVec]
private lemma srgPoint_bVec3_re_im {u x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) (sgn : Bool) :
    (srgPoint 0 u 0 x sgn).re = ⟪u, x⟫_ℝ / ⟪x, x⟫_ℝ ∧
      (srgPoint 0 u 0 x sgn).im ^ 2 = ⟪u, u⟫_ℝ / ⟪x, x⟫_ℝ - (⟪u, x⟫_ℝ / ⟪x, x⟫_ℝ) ^ 2 := by
  have hnsq := (Complex.normSq_eq_norm_sq (srgPoint 0 u 0 x sgn)).symm
  rw [Complex.normSq_apply, ← sq, ← sq, norm_srgPoint, zero_sub, zero_sub, norm_neg, norm_neg,
    div_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at hnsq
  have hre : (srgPoint 0 u 0 x sgn).re = ⟪u, x⟫_ℝ / ⟪x, x⟫_ℝ := by
    rw [srgPoint_re _ _ (Ne.symm hx), zero_sub, zero_sub, inner_neg_neg, norm_neg,
      ← real_inner_self_eq_norm_sq]
  exact ⟨hre, by rw [hnsq, hre]; ring⟩
private noncomputable def twoValAtZero :
    EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
  fun x ↦ if x = 0 then {0, bVec 0} else ∅
private lemma srg_twoValAtZero : srg twoValAtZero = {OnePoint.infty} := by
  ext z; induction z using OnePoint.rec
  · simpa [infty_mem_srg_iff, isAtMostSingleValued_iff, twoValAtZero] using
      ⟨0, 0, by simp, bVec 0, by simp, (bVec_ne_zero (0 : Fin 2)).symm⟩
  · simp only [coe_mem_srg_iff, Set.mem_singleton_iff, OnePoint.coe_ne_infty, iff_false]
    rintro ⟨x, y, _, _, _, hx, hy, _⟩
    dsimp [twoValAtZero] at hx hy; split_ifs at hx hy <;> simp_all
/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness exhibiting restricted-domain `srgOn`, `sgOn`,
and gain-radius identities for scaling on a 1-dimensional subspace. -/
theorem exists_euclidean2_srgOn_sgOn_gain_witness :
    ∃ (R : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (U : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      R 0 = {0} ∧ srgOn R (U : Set (EuclideanSpace ℝ (Fin 2))) = {((3 : ℂ) : OnePoint ℂ)} ∧
      sgOn R (U : Set (EuclideanSpace ℝ (Fin 2))) 0 = {((3 : ℂ) : OnePoint ℂ)} ∧
      OnePoint.srgRadius (srgOn R (U : Set (EuclideanSpace ℝ (Fin 2)))) = ENNReal.ofReal 3 ∧
      OnePoint.srgRadius (sgOn R (U : Set (EuclideanSpace ℝ (Fin 2))) 0) = ENNReal.ofReal 3 := by
  let U := Submodule.span ℝ {bVec (0 : Fin 2)}
  let idE : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) := ofFun id
  have h1 : ((1 : ℂ) : OnePoint ℂ) ∈ sgOn idE (U : Set _) 0 := coe_mem_sgOn_iff.mpr
    ⟨bVec 0, bVec 0, 0, true, Submodule.subset_span rfl, rfl, rfl, bVec_ne_zero 0,
      by simp [srgPoint_def, div_self (norm_ne_zero_iff.mpr (bVec_ne_zero 0))]⟩
  have hsrg : srgOn idE (U : Set _) = {((1 : ℂ) : OnePoint ℂ)} := Set.Subset.antisymm
    ((srgOn_mono (Set.subset_univ _)).trans_eq (by rw [srgOn_univ, srg_ofFun_id]))
    (Set.singleton_subset_iff.mpr <|
      by simpa [Set.insert_eq_of_mem U.zero_mem] using sgOn_subset_srgOn_insert _ _ _ h1)
  have hsg : sgOn idE (U : Set _) 0 = {((1 : ℂ) : OnePoint ℂ)} := Set.Subset.antisymm
    ((sgOn_subset_srgOn_insert _ _ _).trans_eq (by rw [Set.insert_eq_of_mem U.zero_mem, hsrg]))
    (Set.singleton_subset_iff.mpr h1)
  have h3 : OnePoint.smulRealSet 3 {((1 : ℂ) : OnePoint ℂ)} = {((3 : ℂ) : OnePoint ℂ)} := by
    ext z; induction z using OnePoint.rec <;>
      simp [OnePoint.mem_smulRealSet_iff, Complex.real_smul, eq_comm]
  refine ⟨opSmul (3 : ℝ) idE, U, by ext; simp [idE], ?_, ?_, ?_, ?_⟩ <;>
    simp [srgOn_opSmul (by norm_num : (3 : ℝ) ≠ 0), sgOn_opSmul (by norm_num : (3 : ℝ) ≠ 0),
      hsrg, hsg, h3, OnePoint.srgRadius_def]
/-- Sharpness of the `0`/`∞` guard in `srgOn_opComp_subset_of_arc` on `EuclideanSpace ℝ (Fin 2)`.
-/
theorem exists_euclidean2_opComp_zero_infty_failure :
    ∃ R T : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)),
      (srg R).Nonempty ∧ (srg T).Nonempty ∧ OnePoint.HasArcPropertySet (srg R) ∧
      OnePoint.HasArcPropertySet (srg T) ∧ ((0 : ℂ) : OnePoint ℂ) ∈ srg R ∧
      OnePoint.infty ∈ srg T ∧ ¬ (srg (opComp T R) ⊆ OnePoint.mulSet (srg T) (srg R)) := by
  refine ⟨ofFun 0, twoValAtZero, ⟨((0 : ℂ) : OnePoint ℂ), by simp⟩,
    ⟨OnePoint.infty, by simp [srg_twoValAtZero]⟩, Or.inl fun z hz ↦ by
      rw [OnePoint.mem_finitePart_iff, srg_ofFun_zero, Set.mem_singleton_iff,
        OnePoint.coe_eq_coe] at hz; rw [hz, Complex.rightArc_zero]
      exact Set.singleton_subset_iff.mpr
        (by rw [OnePoint.mem_finitePart_iff, srg_ofFun_zero]; rfl),
    Or.inl fun z hz ↦ by simp [srg_twoValAtZero, OnePoint.mem_finitePart_iff] at hz,
    by simp, by simp [srg_twoValAtZero], fun hsub ↦ ?_⟩
  obtain ⟨_, ha, _⟩ := OnePoint.coe_mem_mulSet_iff.mp (hsub <| (coe_mem_srg_iff (w := 1)).mpr
    ⟨bVec 0, 0, bVec 0, 0, true, ⟨0, rfl, by simp [twoValAtZero]⟩,
      ⟨0, rfl, by simp [twoValAtZero]⟩, bVec_ne_zero 0,
      by simp [srgPoint_def, div_self (norm_ne_zero_iff.mpr (bVec_ne_zero 0))]⟩)
  simp [srg_twoValAtZero, OnePoint.mem_finitePart_iff] at ha
/-- Sharpness of the nonemptiness guard in `srgOn_opAdd_subset_of_chord` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_euclidean2_opAdd_empty_infty_failure :
    ∃ R S : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)),
      OnePoint.HasChordPropertySet (srg R) ∧ OnePoint.HasChordPropertySet (srg S) ∧
      ¬ (srg (opAdd R S) ⊆ OnePoint.addSet (srg R) (srg S)) := by
  let S : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun x ↦ if x = 0 then {0} else ∅
  have hSsrg : srg S = ∅ := srg_eq_empty_iff.mpr ⟨isAtMostSingleValued_iff.mpr fun _ _ hu _ hv ↦
      by dsimp [S] at hu hv; split_ifs at hu hv <;> simp_all, fun _ hx _ hy ↦ by
      simp only [mem_effectiveDomain_iff, S] at hx hy; split_ifs at hx hy <;> simp_all⟩
  refine ⟨twoValAtZero, S,
    fun z hz ↦ by simp [srg_twoValAtZero, OnePoint.mem_finitePart_iff] at hz,
    fun z hz ↦ by simp [hSsrg, OnePoint.mem_finitePart_iff] at hz, fun hsub ↦ ?_⟩
  have hm := hsub (infty_mem_srg_iff.mpr <| by
    rw [isAtMostSingleValued_iff]; push Not
    exact ⟨0, 0, ⟨0, by simp [twoValAtZero], 0, by simp [S], by simp⟩, bVec 0,
      ⟨bVec 0, by simp [twoValAtZero], 0, by simp [S], by simp⟩, (bVec_ne_zero (0 : Fin 2)).symm⟩)
  rwa [hSsrg, OnePoint.addSet_empty_right] at hm
/-- Sharpness of the chord hypothesis in `srgOn_opAdd_subset_of_chord` on `EuclideanSpace ℝ
(Fin 3)`: two single-valued two-point operators violate `srg (R + S) ⊆ srg R + srg S`. -/
theorem exists_euclidean3_opAdd_not_subset_of_no_chord :
    ∃ R S : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3)),
      (∀ x, (R x).Subsingleton) ∧ (∀ x, (S x).Subsingleton) ∧ (srg R).Nonempty ∧
      (srg S).Nonempty ∧ ¬ (srg (opAdd R S) ⊆ OnePoint.addSet (srg R) (srg S)) := by
  let e0 : EuclideanSpace ℝ (Fin 3) := bVec 0
  let R := twoPointOp 0 e0 0 (bVec 1); let S := twoPointOp 0 e0 0 (bVec 2)
  have hne : (0 : EuclideanSpace ℝ (Fin 3)) ≠ e0 := (bVec_ne_zero 0).symm
  have hRs := srg_twoPointOp hne 0 (bVec 1); have hSs := srg_twoPointOp hne 0 (bVec 2)
  have hpt {i : Fin 3} (hi : i ≠ 0) (s : Bool) : (srgPoint 0 (bVec i) 0 e0 s).im ^ 2 = 1 := by
    have h := (srgPoint_bVec3_re_im (u := bVec i) (bVec_ne_zero 0) s).2
    simp only [inner_bVec3, ite_eq_right_iff.mpr fun h ↦ absurd h hi, ↓reduceIte] at h
    rw [h]; norm_num
  refine ⟨R, S, isAtMostSingleValued_iff.mp (isAtMostSingleValued_twoPointOp hne 0 (bVec 1)),
    isAtMostSingleValued_iff.mp (isAtMostSingleValued_twoPointOp hne 0 (bVec 2)),
    ⟨_, hRs ▸ Set.mem_insert _ _⟩, ⟨_, hSs ▸ Set.mem_insert _ _⟩, fun hsub ↦ ?_⟩
  obtain ⟨a, ha, b, hb, hab⟩ := OnePoint.coe_mem_addSet_iff.mp (hsub <| coe_mem_srg_iff.mpr
    ⟨0, e0, 0, bVec 1 + bVec 2, true, ⟨0, by simp [R, mem_twoPointOp_iff], 0,
      by simp [S, mem_twoPointOp_iff], add_zero 0⟩, ⟨bVec 1, by simp [R, mem_twoPointOp_iff],
      bVec 2, by simp [S, mem_twoPointOp_iff], rfl⟩, hne, rfl⟩)
  dsimp only [R, S] at ha hb; simp only [OnePoint.mem_finitePart_iff, hRs, hSs,
    Set.mem_insert_iff, Set.mem_singleton_iff, OnePoint.coe_eq_coe] at ha hb
  have hz : (a.im + b.im) ^ 2 = 2 := by
    have h := (srgPoint_bVec3_re_im (u := bVec 1 + bVec 2) (bVec_ne_zero 0) true).2
    simp only [inner_add_left, inner_add_right, inner_bVec3] at h
    rw [show a.im + b.im = (srgPoint 0 (bVec 1 + bVec 2) 0 e0 true).im by
      simpa using congrArg Complex.im hab, h]; norm_num
  have ha_im : a.im ^ 2 = 1 := by rcases ha with rfl | rfl <;> exact hpt (by decide) _
  have hb_im : b.im ^ 2 = 1 := by rcases hb with rfl | rfl <;> exact hpt (by decide) _
  nlinarith [ha_im, hb_im, show a.im * b.im = 0 by linarith]
/-- Sharpness of the arc hypothesis in `srgOn_opComp_subset_of_arc` on `EuclideanSpace ℝ (Fin 3)`:
two single-valued two-point operators satisfy `¬ (0 ∈ srg R ∧ ∞ ∈ srg T)`, yet violate
`srg (T ∘ R) ⊆ srg T * srg R`. -/
theorem exists_euclidean3_opComp_not_subset_of_no_arc :
    ∃ R T : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3)),
      (∀ x, (R x).Subsingleton) ∧ (∀ x, (T x).Subsingleton) ∧ (srg R).Nonempty ∧
      (srg T).Nonempty ∧ ¬ (((0 : ℂ) : OnePoint ℂ) ∈ srg R ∧ OnePoint.infty ∈ srg T) ∧
      ¬ (srg (opComp T R) ⊆ OnePoint.mulSet (srg T) (srg R)) := by
  let e0 : EuclideanSpace ℝ (Fin 3) := bVec 0; let u₁ := e0 + bVec 1; let w₁ := e0 + bVec 2
  have hne0 : (0 : EuclideanSpace ℝ (Fin 3)) ≠ e0 := (bVec_ne_zero 0).symm
  have hu1 : u₁ ≠ 0 := fun h ↦ by
    simpa [u₁, e0, bVec] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 0) h
  let R := twoPointOp 0 e0 0 u₁; let T := twoPointOp 0 u₁ 0 w₁
  have hT_sv := isAtMostSingleValued_twoPointOp hu1.symm 0 w₁
  have hRs := srg_twoPointOp hne0 0 u₁; have hTs := srg_twoPointOp hu1.symm 0 w₁
  refine ⟨R, T, isAtMostSingleValued_iff.mp (isAtMostSingleValued_twoPointOp hne0 0 u₁),
    isAtMostSingleValued_iff.mp hT_sv, ⟨_, hRs ▸ Set.mem_insert _ _⟩,
    ⟨_, hTs ▸ Set.mem_insert _ _⟩, fun h ↦ (infty_mem_srg_iff.mp h.2) hT_sv, fun hsub ↦ ?_⟩
  obtain ⟨b, hb, a, ha, hba⟩ := OnePoint.coe_mem_mulSet_iff.mp (hsub <| coe_mem_srg_iff.mpr
    ⟨0, e0, 0, w₁, true, ⟨0, by simp [R, mem_twoPointOp_iff], by simp [T, mem_twoPointOp_iff]⟩,
      ⟨u₁, by simp [R, mem_twoPointOp_iff], by simp [T, mem_twoPointOp_iff]⟩, hne0, rfl⟩)
  dsimp only [R, T] at ha hb; simp only [OnePoint.mem_finitePart_iff, hRs, hTs,
    Set.mem_insert_iff, Set.mem_singleton_iff, OnePoint.coe_eq_coe] at ha hb
  have hz : (srgPoint 0 w₁ 0 e0 true).re = 1 := by
    have h := (srgPoint_bVec3_re_im (u := w₁) (bVec_ne_zero 0) true).1
    simp only [e0, w₁, inner_add_left, inner_bVec3] at h; rw [h]; norm_num
  have hap : a.re = 1 ∧ a.im ^ 2 = 1 := by
    have hp (s : Bool) := srgPoint_bVec3_re_im (u := u₁) (bVec_ne_zero 0) s
    simp only [e0, u₁, inner_add_left, inner_add_right, inner_bVec3] at hp
    rcases ha with rfl | rfl <;> exact ⟨by rw [(hp _).1]; norm_num, by rw [(hp _).2]; norm_num⟩
  have hbp : b.re = 1 / 2 ∧ b.im ^ 2 = 3 / 4 := by
    have hp (s : Bool) := srgPoint_bVec3_re_im (u := w₁) hu1 s
    simp only [w₁, u₁, e0, inner_add_left, inner_add_right, inner_bVec3] at hp
    rcases hb with rfl | rfl <;> exact ⟨by rw [(hp _).1]; norm_num, by rw [(hp _).2]; norm_num⟩
  have hre : b.im * a.im = -1 / 2 := by
    have h := congrArg Complex.re hba; simp only [Complex.mul_re, hz, hbp.1, hap.1] at h; linarith
  have hsq := congrArg (· ^ 2) hre; rw [mul_pow, hbp.2, hap.2] at hsq; norm_num at hsq
end Witnesses

end MonotoneOperator
