module

public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.CurveChainSurgery

/-!
# Opposite-Sign Surgery Collars

Constructs the two embedded open collars `glueCollarOfArcs (P1A cb η) (P1B cb η)` and
`glueCollarOfArcs (P2A cb η) (P2B cb η)` along the two non-`α` boundary components of the
opposite-sign pair of pants built from `cb : CrossingBoxes hg F α β` when
`cb.sgn cb.j₀ ≠ cb.sgn cb.j₁`, and proves their continuity and injectivity.

Used by `CurveOppSurgery.lean` to prove
`TopologicalSpace.exists_nonSeparatingRel_inter_oppSign` and
`TopologicalSpace.exists_nonSeparatingRel_inter_lt`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set TauCeti TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real unitInterval

namespace TopologicalSpace

namespace OppSignCollar

variable {g : ℕ} {hg : 2 ≤ g}
  {F : Finset (EssentialCurveClass (HyperbolicSurface g hg))}
  {α β : EssentialCurveClass (HyperbolicSurface g hg)}
  {cb : CrossingBoxes hg F α β}

/-- When the first two crossings `j₀` and `j₁` have opposite signs, `cb.σ₁ = cb.σ₀`. -/
lemma σ₁_eq_of_opp (cb : CrossingBoxes hg F α β) (hopp : cb.sgn cb.j₀ ≠ cb.sgn cb.j₁) :
    cb.σ₁ = cb.σ₀ := by
  rw [cb.σ₁_def, cb.σ₀_def]
  cases h0 : cb.sgn cb.j₀ <;> cases h1 : cb.sgn cb.j₁
  · exact absurd (h0.trans h1.symm) hopp
  · simp
  · simp
  · exact absurd (h0.trans h1.symm) hopp

/-- When the first two crossings `j₀` and `j₁` have opposite signs, `cb.τ₁ = cb.τ₀`. -/
lemma τ₁_eq_of_opp (cb : CrossingBoxes hg F α β) (hopp : cb.sgn cb.j₀ ≠ cb.sgn cb.j₁) :
    cb.τ₁ = cb.τ₀ := by
  rw [cb.τ₁_def, cb.τ₀_def]
  cases h0 : cb.sgn cb.j₀ <;> cases h1 : cb.sgn cb.j₁
  · exact absurd (h0.trans h1.symm) hopp
  · simp
  · simp
  · exact absurd (h0.trans h1.symm) hopp

/-- Transverse coordinate in the `A`-collar along the outer boundary of the strip `S_A`. -/
def rU (cb : CrossingBoxes hg F α β) (u : ℝ) : ℝ := cb.σ₀ * (cb.ε + u)

/-- Positive transverse coordinate in the `B`-collar along boundary component `C₁`. -/
def ρPos (cb : CrossingBoxes hg F α β) (u : ℝ) : ℝ := cb.τ₀ * (cb.δ + u)

/-- Negative transverse coordinate in the `B`-collar along boundary component `C₂`. -/
def ρNeg (cb : CrossingBoxes hg F α β) (u : ℝ) : ℝ := -(cb.τ₀ * (cb.δ + u))

@[simp] lemma rU_zero (cb : CrossingBoxes hg F α β) : rU cb 0 = cb.σ₀ * cb.ε := by simp [rU]

@[simp] lemma ρPos_zero (cb : CrossingBoxes hg F α β) : ρPos cb 0 = cb.τ₀ * cb.δ := by simp [ρPos]

@[simp] lemma ρNeg_zero (cb : CrossingBoxes hg F α β) :
    ρNeg cb 0 = -(cb.τ₀ * cb.δ) := by simp [ρNeg]

/-- Bound `|rU cb u| < 2 * cb.ε` for collar parameters `|u| < min (cb.ε / 4) (cb.δ / 4)`. -/
lemma abs_rU_lt {u : ℝ} (hu : |u| < min (cb.ε / 4) (cb.δ / 4)) :
    |rU cb u| < 2 * cb.ε := by
  have h1 : |u| < cb.ε / 4 := lt_of_lt_of_le hu (min_le_left _ _)
  have hpos : 0 < cb.ε + u := by linarith [(abs_lt.mp h1).1, cb.hε_pos]
  rw [rU, abs_mul, cb.abs_σ₀, one_mul, abs_of_pos hpos]
  linarith [(abs_lt.mp h1).2, cb.hε_pos]

/-- Bound `|ρPos cb u| < 2 * cb.δ` for collar parameters `|u| < min (cb.ε / 4) (cb.δ / 4)`. -/
lemma abs_ρPos_lt {u : ℝ} (hu : |u| < min (cb.ε / 4) (cb.δ / 4)) :
    |ρPos cb u| < 2 * cb.δ := by
  have h1 : |u| < cb.δ / 4 := lt_of_lt_of_le hu (min_le_right _ _)
  have hpos : 0 < cb.δ + u := by linarith [(abs_lt.mp h1).1, cb.hδ_pos]
  rw [ρPos, abs_mul, cb.abs_τ₀, one_mul, abs_of_pos hpos]
  linarith [(abs_lt.mp h1).2, cb.hδ_pos]

/-- Bound `|ρNeg cb u| < 2 * cb.δ` for collar parameters `|u| < min (cb.ε / 4) (cb.δ / 4)`. -/
lemma abs_ρNeg_lt {u : ℝ} (hu : |u| < min (cb.ε / 4) (cb.δ / 4)) :
    |ρNeg cb u| < 2 * cb.δ := by
  rw [ρNeg, abs_neg]; exact abs_ρPos_lt hu

/-- Two `B`-coordinates near `cb.tB cb.j₀` and `cb.tB cb.j₁` stay strictly ordered and less than
`cb.ℓB` apart. -/
lemma sB_gap_lt {s0 s1 : ℝ}
    (h0 : |s0 - cb.tB cb.j₀| < cb.dB) (h1 : |s1 - cb.tB cb.j₁| < cb.dB) :
    s0 < s1 ∧ s1 - s0 < cb.ℓB := by
  have hgap0 : 4 * cb.dB < cb.tB cb.j₁ - cb.tB cb.j₀ := by
    have h := cb.hdB_gap cb.j₁ cb.j₀ cb.j₀_ne_j₁.symm 0
    rw [Int.cast_zero, zero_mul, add_zero, abs_of_pos (sub_pos.mpr cb.tB_j₀_lt_j₁)] at h
    exact h
  have hgap1 : 4 * cb.dB < cb.ℓB - (cb.tB cb.j₁ - cb.tB cb.j₀) := by
    have h := cb.hdB_gap cb.j₁ cb.j₀ cb.j₀_ne_j₁.symm (-1)
    have hneg : cb.tB cb.j₁ - cb.tB cb.j₀ + ((-1 : ℤ) : ℝ) * cb.ℓB < 0 := by
      push_cast; linarith [(cb.htB_Ico cb.j₀).1, (cb.htB_Ico cb.j₁).2]
    rw [abs_of_neg hneg] at h; push_cast at h; linarith
  exact ⟨by linarith [(abs_lt.mp h0).2, (abs_lt.mp h1).1, cb.hdB_pos],
    by linarith [(abs_lt.mp h0).1, (abs_lt.mp h1).2, cb.hdB_pos]⟩

/-- Starting `A`-coordinate of the `C₁`-collar arc at parameter `u`. -/
def a10 (cb : CrossingBoxes hg F α β) (u : ℝ) : ℝ :=
  cb.sABox cb.j₀ (rU cb u) (ρPos cb u)

/-- Unshifted ending `A`-coordinate of the `C₁`-collar arc at parameter `u`. -/
def a11Raw (cb : CrossingBoxes hg F α β) (u : ℝ) : ℝ :=
  cb.sABox cb.j₁ (rU cb u) (ρPos cb u)

/-- Shifted ending `A`-coordinate of the `C₁`-collar arc so `a10 cb u < a11 cb u`. -/
def a11 (cb : CrossingBoxes hg F α β) (u : ℝ) : ℝ :=
  if cb.sA cb.j₀ < cb.sA cb.j₁ then a11Raw cb u else a11Raw cb u + cb.ℓA

/-- Starting `B`-coordinate of the `C₁`-collar arc at parameter `u`. -/
def b10 (cb : CrossingBoxes hg F α β) (u : ℝ) : ℝ :=
  cb.sBBox cb.j₀ (rU cb u) (ρPos cb u)

/-- Ending `B`-coordinate of the `C₁`-collar arc at parameter `u`. -/
def b11 (cb : CrossingBoxes hg F α β) (u : ℝ) : ℝ :=
  cb.sBBox cb.j₁ (rU cb u) (ρPos cb u)

/-- The `A`-collar half of the `C₁`-collar embedding. -/
def P1A (cb : CrossingBoxes hg F α β) (η : ℝ) :
    ℝ × Set.Ioo (-η) η → HyperbolicSurface g hg :=
  fun q ↦ cb.cA (a10 cb q.2.1 + q.1 * (a11 cb q.2.1 - a10 cb q.2.1)) (rU cb q.2.1)

/-- The `B`-collar half of the `C₁`-collar embedding. -/
def P1B (cb : CrossingBoxes hg F α β) (η : ℝ) :
    ℝ × Set.Ioo (-η) η → HyperbolicSurface g hg :=
  fun q ↦ cb.cB (b10 cb q.2.1 + q.1 * (b11 cb q.2.1 - b10 cb q.2.1)) (ρPos cb q.2.1)

/-- Starting `A`-coordinate of the `C₂`-collar arc at parameter `u`. -/
def a20 (cb : CrossingBoxes hg F α β) (u : ℝ) : ℝ :=
  cb.sABox cb.j₁ (rU cb u) (ρNeg cb u)

/-- Unshifted ending `A`-coordinate of the `C₂`-collar arc at parameter `u`. -/
def a21Raw (cb : CrossingBoxes hg F α β) (u : ℝ) : ℝ :=
  cb.sABox cb.j₀ (rU cb u) (ρNeg cb u)

/-- Shifted ending `A`-coordinate of the `C₂`-collar arc so `a20 cb u < a21 cb u`. -/
def a21 (cb : CrossingBoxes hg F α β) (u : ℝ) : ℝ :=
  if cb.sA cb.j₁ < cb.sA cb.j₀ then a21Raw cb u else a21Raw cb u + cb.ℓA

/-- Ending `B`-coordinate (at box `j₀`) of the `C₂`-collar arc at parameter `u`. -/
def b20 (cb : CrossingBoxes hg F α β) (u : ℝ) : ℝ :=
  cb.sBBox cb.j₀ (rU cb u) (ρNeg cb u)

/-- Starting `B`-coordinate (at box `j₁`) of the `C₂`-collar arc at parameter `u`. -/
def b21 (cb : CrossingBoxes hg F α β) (u : ℝ) : ℝ :=
  cb.sBBox cb.j₁ (rU cb u) (ρNeg cb u)

/-- The `A`-collar half of the `C₂`-collar embedding. -/
def P2A (cb : CrossingBoxes hg F α β) (η : ℝ) :
    ℝ × Set.Ioo (-η) η → HyperbolicSurface g hg :=
  fun q ↦ cb.cA (a20 cb q.2.1 + q.1 * (a21 cb q.2.1 - a20 cb q.2.1)) (rU cb q.2.1)

/-- The `B`-collar half of the `C₂`-collar embedding. -/
def P2B (cb : CrossingBoxes hg F α β) (η : ℝ) :
    ℝ × Set.Ioo (-η) η → HyperbolicSurface g hg :=
  fun q ↦ cb.cB (b21 cb q.2.1 - q.1 * (b21 cb q.2.1 - b20 cb q.2.1)) (ρNeg cb q.2.1)

/-- The two halves `P1A` and `P1B` agree at the endpoints `t = 0` and `t = 1`. -/
lemma P1_endpoints (cb : CrossingBoxes hg F α β) (η : ℝ) (u : Set.Ioo (-η) η) :
    P1A cb η (0, u) = P1B cb η (0, u) ∧ P1A cb η (1, u) = P1B cb η (1, u) := by
  constructor
  · simp only [P1A, P1B, zero_mul, add_zero, a10, b10]
    rw [← cb.proj_Phi_eq_cA, cb.proj_Phi_eq_cB]
  · simp only [P1A, P1B, one_mul, add_sub_cancel, b11]
    rw [← cb.proj_Phi_eq_cB, cb.proj_Phi_eq_cA]
    dsimp only [a11, a11Raw]
    split_ifs
    · rfl
    · simpa using cb.cA_add_int (cb.sABox cb.j₁ (rU cb u.1) (ρPos cb u.1)) (rU cb u.1) 1

/-- The two halves `P2A` and `P2B` agree at the endpoints `t = 0` and `t = 1`. -/
lemma P2_endpoints (cb : CrossingBoxes hg F α β) (η : ℝ) (u : Set.Ioo (-η) η) :
    P2A cb η (0, u) = P2B cb η (0, u) ∧ P2A cb η (1, u) = P2B cb η (1, u) := by
  constructor
  · simp only [P2A, P2B, zero_mul, add_zero, sub_zero, a20, b21]
    rw [← cb.proj_Phi_eq_cA, cb.proj_Phi_eq_cB]
  · simp only [P2A, P2B, one_mul, add_sub_cancel, sub_sub_cancel, b20]
    rw [← cb.proj_Phi_eq_cB, cb.proj_Phi_eq_cA]
    dsimp only [a21, a21Raw]
    split_ifs
    · rfl
    · simpa using cb.cA_add_int (cb.sABox cb.j₀ (rU cb u.1) (ρNeg cb u.1)) (rU cb u.1) 1

/-- Both halves `P1A` and `P1B` of the `C₁`-collar are continuous. -/
lemma continuous_P1 (cb : CrossingBoxes hg F α β) (η : ℝ) :
    Continuous (P1A cb η) ∧ Continuous (P1B cb η) := by
  have hr : Continuous (fun u : Set.Ioo (-η) η ↦ rU cb u.1) :=
    continuous_const.mul (continuous_const.add continuous_subtype_val)
  have hρ : Continuous (fun u : Set.Ioo (-η) η ↦ ρPos cb u.1) :=
    continuous_const.mul (continuous_const.add continuous_subtype_val)
  have ha10 : Continuous (fun u : Set.Ioo (-η) η ↦ a10 cb u.1) :=
    (cb.continuous_sABox cb.j₀).comp (hr.prodMk hρ)
  have ha11 : Continuous (fun u : Set.Ioo (-η) η ↦ a11 cb u.1) := by
    have hraw : Continuous (fun u : Set.Ioo (-η) η ↦ a11Raw cb u.1) :=
      (cb.continuous_sABox cb.j₁).comp (hr.prodMk hρ)
    dsimp only [a11]; split_ifs
    · exact hraw
    · exact hraw.add continuous_const
  have hb10 : Continuous (fun u : Set.Ioo (-η) η ↦ b10 cb u.1) :=
    (cb.continuous_sBBox cb.j₀).comp (hr.prodMk hρ)
  have hb11 : Continuous (fun u : Set.Ioo (-η) η ↦ b11 cb u.1) :=
    (cb.continuous_sBBox cb.j₁).comp (hr.prodMk hρ)
  refine ⟨cb.continuous_cA.comp (((ha10.comp continuous_snd).add
    (continuous_fst.mul ((ha11.comp continuous_snd).sub (ha10.comp continuous_snd)))).prodMk
    (hr.comp continuous_snd)), cb.continuous_cB.comp (((hb10.comp continuous_snd).add
    (continuous_fst.mul ((hb11.comp continuous_snd).sub (hb10.comp continuous_snd)))).prodMk
    (hρ.comp continuous_snd))⟩

/-- Both halves `P2A` and `P2B` of the `C₂`-collar are continuous. -/
lemma continuous_P2 (cb : CrossingBoxes hg F α β) (η : ℝ) :
    Continuous (P2A cb η) ∧ Continuous (P2B cb η) := by
  have hr : Continuous (fun u : Set.Ioo (-η) η ↦ rU cb u.1) :=
    continuous_const.mul (continuous_const.add continuous_subtype_val)
  have hρ : Continuous (fun u : Set.Ioo (-η) η ↦ ρNeg cb u.1) :=
    (continuous_const.mul (continuous_const.add continuous_subtype_val)).neg
  have ha20 : Continuous (fun u : Set.Ioo (-η) η ↦ a20 cb u.1) :=
    (cb.continuous_sABox cb.j₁).comp (hr.prodMk hρ)
  have ha21 : Continuous (fun u : Set.Ioo (-η) η ↦ a21 cb u.1) := by
    have hraw : Continuous (fun u : Set.Ioo (-η) η ↦ a21Raw cb u.1) :=
      (cb.continuous_sABox cb.j₀).comp (hr.prodMk hρ)
    dsimp only [a21]; split_ifs
    · exact hraw
    · exact hraw.add continuous_const
  have hb20 : Continuous (fun u : Set.Ioo (-η) η ↦ b20 cb u.1) :=
    (cb.continuous_sBBox cb.j₀).comp (hr.prodMk hρ)
  have hb21 : Continuous (fun u : Set.Ioo (-η) η ↦ b21 cb u.1) :=
    (cb.continuous_sBBox cb.j₁).comp (hr.prodMk hρ)
  refine ⟨cb.continuous_cA.comp (((ha20.comp continuous_snd).add
    (continuous_fst.mul ((ha21.comp continuous_snd).sub (ha20.comp continuous_snd)))).prodMk
    (hr.comp continuous_snd)), cb.continuous_cB.comp (((hb21.comp continuous_snd).sub
    (continuous_fst.mul ((hb21.comp continuous_snd).sub (hb20.comp continuous_snd)))).prodMk
    (hρ.comp continuous_snd))⟩

/-- Injectivity of the first opposite-sign boundary collar `glueCollarOfArcs (P1A cb η) (P1B cb η)`
at radius `η = min (cb.ε / 4) (cb.δ / 4)`. -/
lemma inj_e1 (cb : CrossingBoxes hg F α β) (hopp : cb.sgn cb.j₀ ≠ cb.sgn cb.j₁) :
    let η := min (cb.ε / 4) (cb.δ / 4)
    Function.Injective (glueCollarOfArcs (P1A cb η) (P1B cb η)) := by
  intro η q₁ q₂ hEq
  have hσ₁ : cb.σ₁ = cb.σ₀ := σ₁_eq_of_opp cb hopp
  have hτ₁ : cb.τ₁ = cb.τ₀ := τ₁_eq_of_opp cb hopp
  set t₁ := circleHalfParam q₁.1
  set t₂ := circleHalfParam q₂.1
  have ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1 := circleHalfParam_mem_Icc q₁.1
  have ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1 := circleHalfParam_mem_Icc q₂.1
  have hAA : ∀ {a b : ℝ} {u v : Set.Ioo (-η) η},
      a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      P1A cb η (a, u) = P1A cb η (b, v) → a = b ∧ u = v := by
    intro a b u v ha hb h
    have hr1 := abs_rU_lt (cb := cb) (abs_lt.mpr u.2)
    have hr2 := abs_rU_lt (cb := cb) (abs_lt.mpr v.2)
    obtain ⟨hr_eq, m, hm⟩ := (cb.cA_eq_iff hr1 hr2).mp h
    have huv : u = v := Subtype.ext (by
      have hmul := congrArg (cb.σ₀ * ·) hr_eq
      dsimp only [rU] at hmul
      rw [← mul_assoc, ← mul_assoc, cb.σ₀_sq, one_mul, one_mul] at hmul; linarith)
    subst huv
    have hρ1 := abs_ρPos_lt (cb := cb) (abs_lt.mpr u.2)
    have hosc0 : |a10 cb u.1 - cb.sA cb.j₀| < cb.dA := (cb.hosc cb.j₀ _ hr1.le hρ1.le).1
    have hosc1 : |a11Raw cb u.1 - cb.sA cb.j₁| < cb.dA := (cb.hosc cb.j₁ _ hr1.le hρ1.le).1
    obtain ⟨hgt, hlt, -, -⟩ := cb.sA_arc_bounds cb.j₀_ne_j₁ hosc0 hosc1
    have hpos : 0 < a11 cb u.1 - a10 cb u.1 := by
      dsimp only [a11]; linarith [cb.hdA_pos]
    have hlen : a11 cb u.1 - a10 cb u.1 < cb.ℓA := by
      dsimp only [a11]; linarith [cb.hdA_pos]
    have hmul : (a - b) * (a11 cb u.1 - a10 cb u.1) = (m : ℝ) * cb.ℓA := by linarith
    have hm0 : m = 0 := by
      by_contra hne
      have hge : cb.ℓA ≤ |(m : ℝ) * cb.ℓA| := by
        rw [abs_mul, abs_of_pos cb.ℓA_pos]
        have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        exact le_mul_of_one_le_left cb.ℓA_pos.le this
      have hab : |a - b| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
      have hlt' : |(a - b) * (a11 cb u.1 - a10 cb u.1)| < cb.ℓA := by
        rw [abs_mul, abs_of_pos hpos]
        exact (mul_le_of_le_one_left hpos.le hab).trans_lt hlen
      linarith [hmul ▸ hlt']
    rw [hm0, Int.cast_zero, zero_mul] at hmul
    exact ⟨by linarith [(mul_eq_zero.mp hmul).resolve_right hpos.ne'], rfl⟩
  have hBB : ∀ {a b : ℝ} {u v : Set.Ioo (-η) η},
      a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      P1B cb η (a, u) = P1B cb η (b, v) → a = b ∧ u = v := by
    intro a b u v ha hb h
    have hρ1 := abs_ρPos_lt (cb := cb) (abs_lt.mpr u.2)
    have hρ2 := abs_ρPos_lt (cb := cb) (abs_lt.mpr v.2)
    obtain ⟨hρ_eq, m, hm⟩ := (cb.cB_eq_iff hρ1 hρ2).mp h
    have huv : u = v := Subtype.ext (by
      have hmul := congrArg (cb.τ₀ * ·) hρ_eq
      dsimp only [ρPos] at hmul
      rw [← mul_assoc, ← mul_assoc, cb.τ₀_sq, one_mul, one_mul] at hmul; linarith)
    subst huv
    have hr1 := abs_rU_lt (cb := cb) (abs_lt.mpr u.2)
    have hosc0 : |b10 cb u.1 - cb.tB cb.j₀| < cb.dB := (cb.hosc cb.j₀ _ hr1.le hρ1.le).2
    have hosc1 : |b11 cb u.1 - cb.tB cb.j₁| < cb.dB := (cb.hosc cb.j₁ _ hr1.le hρ1.le).2
    obtain ⟨hpos_lt, hlen⟩ := sB_gap_lt hosc0 hosc1
    have hpos : 0 < b11 cb u.1 - b10 cb u.1 := sub_pos.mpr hpos_lt
    have hmul : (a - b) * (b11 cb u.1 - b10 cb u.1) = (m : ℝ) * cb.ℓB := by linarith
    have hm0 : m = 0 := by
      by_contra hne
      have hge : cb.ℓB ≤ |(m : ℝ) * cb.ℓB| := by
        rw [abs_mul, abs_of_pos cb.ℓB_pos]
        have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        exact le_mul_of_one_le_left cb.ℓB_pos.le this
      have hab : |a - b| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
      have hlt' : |(a - b) * (b11 cb u.1 - b10 cb u.1)| < cb.ℓB := by
        rw [abs_mul, abs_of_pos hpos]
        exact (mul_le_of_le_one_left hpos.le hab).trans_lt hlen
      linarith [hmul ▸ hlt']
    rw [hm0, Int.cast_zero, zero_mul] at hmul
    exact ⟨by linarith [(mul_eq_zero.mp hmul).resolve_right hpos.ne'], rfl⟩
  have hAB : ∀ {a b : ℝ} {u v : Set.Ioo (-η) η},
      a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      P1A cb η (a, u) = P1B cb η (b, v) →
      (a = 0 ∧ b = 0 ∧ u = v) ∨ (a = 1 ∧ b = 1 ∧ u = v) := by
    intro a b u v ha hb h
    have hr_u := abs_rU_lt (cb := cb) (abs_lt.mpr u.2)
    have hρ_u := abs_ρPos_lt (cb := cb) (abs_lt.mpr u.2)
    have hr_v := abs_rU_lt (cb := cb) (abs_lt.mpr v.2)
    have hρ_v := abs_ρPos_lt (cb := cb) (abs_lt.mpr v.2)
    obtain ⟨i, ⟨m, hm⟩, ⟨n, hn⟩, -⟩ := cb.cA_eq_cB_box hr_u hρ_v h
    have hoscB0 : |b10 cb v.1 - cb.tB cb.j₀| < cb.dB := (cb.hosc cb.j₀ _ hr_v.le hρ_v.le).2
    have hoscB1 : |b11 cb v.1 - cb.tB cb.j₁| < cb.dB := (cb.hosc cb.j₁ _ hr_v.le hρ_v.le).2
    obtain ⟨hb_lt, -⟩ := sB_gap_lt hoscB0 hoscB1
    have hb_pos : 0 < b11 cb v.1 - b10 cb v.1 := sub_pos.mpr hb_lt
    have hs_lo : cb.tB cb.j₀ - 2 * cb.dB < b10 cb v.1 + b * (b11 cb v.1 - b10 cb v.1) := by
      have : 0 ≤ b * (b11 cb v.1 - b10 cb v.1) := mul_nonneg hb.1 hb_pos.le
      linarith [(abs_lt.mp hoscB0).1, cb.hdB_pos]
    have hs_hi : b10 cb v.1 + b * (b11 cb v.1 - b10 cb v.1) < cb.tB cb.j₁ + 2 * cb.dB := by
      have : b * (b11 cb v.1 - b10 cb v.1) ≤ b11 cb v.1 - b10 cb v.1 :=
        mul_le_of_le_one_left hb_pos.le hb.2
      linarith [(abs_lt.mp hoscB1).2, cb.hdB_pos]
    obtain ⟨hi, hn0⟩ := cb.sBBox_in_window_imp_j0_or_j1 hr_u.le hρ_v.le hs_lo hs_hi hn
    rw [hn0, Int.cast_zero, zero_mul] at hn
    have hoscA0 : |a10 cb u.1 - cb.sA cb.j₀| < cb.dA := (cb.hosc cb.j₀ _ hr_u.le hρ_u.le).1
    have hoscA1 : |a11Raw cb u.1 - cb.sA cb.j₁| < cb.dA := (cb.hosc cb.j₁ _ hr_u.le hρ_u.le).1
    obtain ⟨ha_gt, -, hmiss0, hmiss1⟩ := cb.sA_arc_bounds cb.j₀_ne_j₁ hoscA0 hoscA1
    have ha_pos : 0 < a11 cb u.1 - a10 cb u.1 := by
      dsimp only [a11]; linarith [cb.hdA_pos]
    have hmemA : cb.sABox i (rU cb u.1) (ρPos cb v.1) + (m : ℝ) * cb.ℓA ∈
        Set.Icc (a10 cb u.1) (a11 cb u.1) := by
      have heq : cb.sABox i (rU cb u.1) (ρPos cb v.1) + (m : ℝ) * cb.ℓA =
          a10 cb u.1 + a * (a11 cb u.1 - a10 cb u.1) := by linarith
      rw [heq]
      exact ⟨by linarith [mul_nonneg ha.1 ha_pos.le],
        by linarith [mul_le_of_le_one_left ha_pos.le ha.2]⟩
    rcases hi with rfl | rfl
    · have hge : b10 cb v.1 ≤ cb.sBBox cb.j₀ (rU cb u.1) (ρPos cb v.1) := by
        linarith [mul_nonneg hb.1 hb_pos.le]
      have hvu : v.1 ≤ u.1 := by
        by_contra hlt; push Not at hlt
        have := cb.strictMono_sB_j₀ (ρPos cb v.1) (by linarith : cb.ε + u.1 < cb.ε + v.1)
        exact not_lt_of_ge hge this
      have huv_le : u.1 ≤ v.1 := by
        by_contra hlt; push Not at hlt
        have hltA := cb.strictMono_sA_j₀ (rU cb u.1) (by linarith : cb.δ + v.1 < cb.δ + u.1)
        exact hmiss0 _ (cb.hosc cb.j₀ _ hr_u.le hρ_v.le).1 hltA m hmemA
      have huv : u = v := Subtype.ext (le_antisymm huv_le hvu)
      subst huv
      have hb0 : b = 0 := by
        have hmul0 : b * (b11 cb u.1 - b10 cb u.1) = 0 := by
          change b10 cb u.1 + b * (b11 cb u.1 - b10 cb u.1) - b10 cb u.1 = 0 at hn
          linarith
        exact (mul_eq_zero.mp hmul0).resolve_right hb_pos.ne'
      subst hb0
      have ha0 : a = 0 := (hAA ha ⟨le_rfl, zero_le_one⟩ (h.trans (P1_endpoints cb η u).1.symm)).1
      exact Or.inl ⟨ha0, rfl, rfl⟩
    · have hle : cb.sBBox cb.j₁ (rU cb u.1) (ρPos cb v.1) ≤ b11 cb v.1 := by
        linarith [mul_le_of_le_one_left hb_pos.le hb.2]
      have hvu : v.1 ≤ u.1 := by
        by_contra hlt; push Not at hlt
        have h1 := cb.strictAnti_sB_j₁ (ρPos cb v.1) (by linarith : cb.ε + u.1 < cb.ε + v.1)
        rw [hσ₁] at h1
        exact not_lt_of_ge hle h1
      have huv_le : u.1 ≤ v.1 := by
        by_contra hlt; push Not at hlt
        have h1 := cb.strictAnti_sA_j₁ (rU cb u.1) (by linarith : cb.δ + v.1 < cb.δ + u.1)
        rw [hτ₁] at h1
        exact hmiss1 _ (cb.hosc cb.j₁ _ hr_u.le hρ_v.le).1 h1 m hmemA
      have huv : u = v := Subtype.ext (le_antisymm huv_le hvu)
      subst huv
      have hb1 : b = 1 := by
        have hmul0 : (1 - b) * (b11 cb u.1 - b10 cb u.1) = 0 := by
          change b10 cb u.1 + b * (b11 cb u.1 - b10 cb u.1) - b11 cb u.1 = 0 at hn
          linarith
        linarith [(mul_eq_zero.mp hmul0).resolve_right hb_pos.ne']
      subst hb1
      have ha1 : a = 1 := (hAA ha ⟨zero_le_one, le_rfl⟩ (h.trans (P1_endpoints cb η u).2.symm)).1
      exact Or.inr ⟨ha1, rfl, rfl⟩
  by_cases h1 : 0 ≤ (q₁.1 : ℂ).im <;> by_cases h2 : 0 ≤ (q₂.1 : ℂ).im
  · rw [glueCollarOfArcs_of_im_nonneg _ _ h1, glueCollarOfArcs_of_im_nonneg _ _ h2] at hEq
    obtain ⟨ht, hu⟩ := hAA ht₁ ht₂ hEq
    exact Prod.ext (circle_eq_of_circleHalfParam_eq ht (Or.inl ⟨h1, h2⟩)) hu
  · rw [glueCollarOfArcs_of_im_nonneg _ _ h1,
      glueCollarOfArcs_of_im_neg _ _ (not_le.mp h2)] at hEq
    rcases hAB ht₁ ht₂ hEq with ⟨h0a, h0b, hu⟩ | ⟨h1a, h1b, hu⟩
    · exact Prod.ext (((circleHalfParam_eq_zero_iff _).mp h0a).trans
        ((circleHalfParam_eq_zero_iff _).mp h0b).symm) hu
    · exact Prod.ext (((circleHalfParam_eq_one_iff _).mp h1a).trans
        ((circleHalfParam_eq_one_iff _).mp h1b).symm) hu
  · rw [glueCollarOfArcs_of_im_neg _ _ (not_le.mp h1),
      glueCollarOfArcs_of_im_nonneg _ _ h2] at hEq
    rcases hAB ht₂ ht₁ hEq.symm with ⟨h0a, h0b, hu⟩ | ⟨h1a, h1b, hu⟩
    · exact Prod.ext (((circleHalfParam_eq_zero_iff _).mp h0b).trans
        ((circleHalfParam_eq_zero_iff _).mp h0a).symm) hu.symm
    · exact Prod.ext (((circleHalfParam_eq_one_iff _).mp h1b).trans
        ((circleHalfParam_eq_one_iff _).mp h1a).symm) hu.symm
  · rw [glueCollarOfArcs_of_im_neg _ _ (not_le.mp h1),
      glueCollarOfArcs_of_im_neg _ _ (not_le.mp h2)] at hEq
    obtain ⟨ht, hu⟩ := hBB ht₁ ht₂ hEq
    exact Prod.ext
      (circle_eq_of_circleHalfParam_eq ht (Or.inr ⟨(not_le.mp h1).le, (not_le.mp h2).le⟩)) hu

/-- Injectivity of the second opposite-sign boundary collar `glueCollarOfArcs (P2A cb η) (P2B cb η)`
at radius `η = min (cb.ε / 4) (cb.δ / 4)`. -/
lemma inj_e2 (cb : CrossingBoxes hg F α β) (hopp : cb.sgn cb.j₀ ≠ cb.sgn cb.j₁) :
    let η := min (cb.ε / 4) (cb.δ / 4)
    Function.Injective (glueCollarOfArcs (P2A cb η) (P2B cb η)) := by
  intro η q₁ q₂ hEq
  have hσ₁ : cb.σ₁ = cb.σ₀ := σ₁_eq_of_opp cb hopp
  have hτ₁ : cb.τ₁ = cb.τ₀ := τ₁_eq_of_opp cb hopp
  set t₁ := circleHalfParam q₁.1
  set t₂ := circleHalfParam q₂.1
  have ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1 := circleHalfParam_mem_Icc q₁.1
  have ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1 := circleHalfParam_mem_Icc q₂.1
  have hAA : ∀ {a b : ℝ} {u v : Set.Ioo (-η) η},
      a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      P2A cb η (a, u) = P2A cb η (b, v) → a = b ∧ u = v := by
    intro a b u v ha hb h
    have hr1 := abs_rU_lt (cb := cb) (abs_lt.mpr u.2)
    have hr2 := abs_rU_lt (cb := cb) (abs_lt.mpr v.2)
    obtain ⟨hr_eq, m, hm⟩ := (cb.cA_eq_iff hr1 hr2).mp h
    have huv : u = v := Subtype.ext (by
      have hmul := congrArg (cb.σ₀ * ·) hr_eq
      dsimp only [rU] at hmul
      rw [← mul_assoc, ← mul_assoc, cb.σ₀_sq, one_mul, one_mul] at hmul; linarith)
    subst huv
    have hρ1 := abs_ρNeg_lt (cb := cb) (abs_lt.mpr u.2)
    have hosc0 : |a20 cb u.1 - cb.sA cb.j₁| < cb.dA := (cb.hosc cb.j₁ _ hr1.le hρ1.le).1
    have hosc1 : |a21Raw cb u.1 - cb.sA cb.j₀| < cb.dA := (cb.hosc cb.j₀ _ hr1.le hρ1.le).1
    obtain ⟨hgt, hlt, -, -⟩ := cb.sA_arc_bounds cb.j₀_ne_j₁.symm hosc0 hosc1
    have hpos : 0 < a21 cb u.1 - a20 cb u.1 := by
      dsimp only [a21]; linarith [cb.hdA_pos]
    have hlen : a21 cb u.1 - a20 cb u.1 < cb.ℓA := by
      dsimp only [a21]; linarith [cb.hdA_pos]
    have hmul : (a - b) * (a21 cb u.1 - a20 cb u.1) = (m : ℝ) * cb.ℓA := by linarith
    have hm0 : m = 0 := by
      by_contra hne
      have hge : cb.ℓA ≤ |(m : ℝ) * cb.ℓA| := by
        rw [abs_mul, abs_of_pos cb.ℓA_pos]
        have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        exact le_mul_of_one_le_left cb.ℓA_pos.le this
      have hab : |a - b| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
      have hlt' : |(a - b) * (a21 cb u.1 - a20 cb u.1)| < cb.ℓA := by
        rw [abs_mul, abs_of_pos hpos]
        exact (mul_le_of_le_one_left hpos.le hab).trans_lt hlen
      linarith [hmul ▸ hlt']
    rw [hm0, Int.cast_zero, zero_mul] at hmul
    exact ⟨by linarith [(mul_eq_zero.mp hmul).resolve_right hpos.ne'], rfl⟩
  have hBB : ∀ {a b : ℝ} {u v : Set.Ioo (-η) η},
      a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      P2B cb η (a, u) = P2B cb η (b, v) → a = b ∧ u = v := by
    intro a b u v ha hb h
    have hρ1 := abs_ρNeg_lt (cb := cb) (abs_lt.mpr u.2)
    have hρ2 := abs_ρNeg_lt (cb := cb) (abs_lt.mpr v.2)
    obtain ⟨hρ_eq, m, hm⟩ := (cb.cB_eq_iff hρ1 hρ2).mp h
    have huv : u = v := Subtype.ext (by
      have hmul := congrArg (cb.τ₀ * ·) hρ_eq
      dsimp only [ρNeg] at hmul
      have h1 : cb.τ₀ * -(cb.τ₀ * (cb.δ + u.1)) = -(cb.δ + u.1) := by
        calc _ = -(cb.τ₀ * cb.τ₀) * (cb.δ + u.1) := by ring
          _ = -(cb.δ + u.1) := by rw [cb.τ₀_sq]; ring
      have h2 : cb.τ₀ * -(cb.τ₀ * (cb.δ + v.1)) = -(cb.δ + v.1) := by
        calc _ = -(cb.τ₀ * cb.τ₀) * (cb.δ + v.1) := by ring
          _ = -(cb.δ + v.1) := by rw [cb.τ₀_sq]; ring
      rw [h1, h2] at hmul; linarith)
    subst huv
    have hr1 := abs_rU_lt (cb := cb) (abs_lt.mpr u.2)
    have hosc0 : |b20 cb u.1 - cb.tB cb.j₀| < cb.dB := (cb.hosc cb.j₀ _ hr1.le hρ1.le).2
    have hosc1 : |b21 cb u.1 - cb.tB cb.j₁| < cb.dB := (cb.hosc cb.j₁ _ hr1.le hρ1.le).2
    obtain ⟨hpos_lt, hlen⟩ := sB_gap_lt hosc0 hosc1
    have hpos : 0 < b21 cb u.1 - b20 cb u.1 := sub_pos.mpr hpos_lt
    have hmul : (b - a) * (b21 cb u.1 - b20 cb u.1) = (m : ℝ) * cb.ℓB := by linarith
    have hm0 : m = 0 := by
      by_contra hne
      have hge : cb.ℓB ≤ |(m : ℝ) * cb.ℓB| := by
        rw [abs_mul, abs_of_pos cb.ℓB_pos]
        have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        exact le_mul_of_one_le_left cb.ℓB_pos.le this
      have hab : |b - a| ≤ 1 := abs_le.mpr ⟨by linarith [hb.1, ha.2], by linarith [hb.2, ha.1]⟩
      have hlt' : |(b - a) * (b21 cb u.1 - b20 cb u.1)| < cb.ℓB := by
        rw [abs_mul, abs_of_pos hpos]
        exact (mul_le_of_le_one_left hpos.le hab).trans_lt hlen
      linarith [hmul ▸ hlt']
    rw [hm0, Int.cast_zero, zero_mul] at hmul
    exact ⟨by linarith [(mul_eq_zero.mp hmul).resolve_right hpos.ne'], rfl⟩
  have hAB : ∀ {a b : ℝ} {u v : Set.Ioo (-η) η},
      a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      P2A cb η (a, u) = P2B cb η (b, v) →
      (a = 0 ∧ b = 0 ∧ u = v) ∨ (a = 1 ∧ b = 1 ∧ u = v) := by
    intro a b u v ha hb h
    have hr_u := abs_rU_lt (cb := cb) (abs_lt.mpr u.2)
    have hρ_u := abs_ρNeg_lt (cb := cb) (abs_lt.mpr u.2)
    have hr_v := abs_rU_lt (cb := cb) (abs_lt.mpr v.2)
    have hρ_v := abs_ρNeg_lt (cb := cb) (abs_lt.mpr v.2)
    obtain ⟨i, ⟨m, hm⟩, ⟨n, hn⟩, -⟩ := cb.cA_eq_cB_box hr_u hρ_v h
    have hoscB0 : |b20 cb v.1 - cb.tB cb.j₀| < cb.dB := (cb.hosc cb.j₀ _ hr_v.le hρ_v.le).2
    have hoscB1 : |b21 cb v.1 - cb.tB cb.j₁| < cb.dB := (cb.hosc cb.j₁ _ hr_v.le hρ_v.le).2
    obtain ⟨hb_lt, -⟩ := sB_gap_lt hoscB0 hoscB1
    have hb_pos : 0 < b21 cb v.1 - b20 cb v.1 := sub_pos.mpr hb_lt
    have hs_lo : cb.tB cb.j₀ - 2 * cb.dB < b21 cb v.1 - b * (b21 cb v.1 - b20 cb v.1) := by
      have : b * (b21 cb v.1 - b20 cb v.1) ≤ b21 cb v.1 - b20 cb v.1 :=
        mul_le_of_le_one_left hb_pos.le hb.2
      linarith [(abs_lt.mp hoscB0).1, cb.hdB_pos]
    have hs_hi : b21 cb v.1 - b * (b21 cb v.1 - b20 cb v.1) < cb.tB cb.j₁ + 2 * cb.dB := by
      have : 0 ≤ b * (b21 cb v.1 - b20 cb v.1) := mul_nonneg hb.1 hb_pos.le
      linarith [(abs_lt.mp hoscB1).2, cb.hdB_pos]
    obtain ⟨hi, hn0⟩ := cb.sBBox_in_window_imp_j0_or_j1 hr_u.le hρ_v.le hs_lo hs_hi hn
    rw [hn0, Int.cast_zero, zero_mul] at hn
    have hoscA0 : |a20 cb u.1 - cb.sA cb.j₁| < cb.dA := (cb.hosc cb.j₁ _ hr_u.le hρ_u.le).1
    have hoscA1 : |a21Raw cb u.1 - cb.sA cb.j₀| < cb.dA := (cb.hosc cb.j₀ _ hr_u.le hρ_u.le).1
    obtain ⟨ha_gt, -, hmiss1, hmiss0⟩ := cb.sA_arc_bounds cb.j₀_ne_j₁.symm hoscA0 hoscA1
    have ha_pos : 0 < a21 cb u.1 - a20 cb u.1 := by
      dsimp only [a21]; linarith [cb.hdA_pos]
    have hmemA : cb.sABox i (rU cb u.1) (ρNeg cb v.1) + (m : ℝ) * cb.ℓA ∈
        Set.Icc (a20 cb u.1) (a21 cb u.1) := by
      have heq : cb.sABox i (rU cb u.1) (ρNeg cb v.1) + (m : ℝ) * cb.ℓA =
          a20 cb u.1 + a * (a21 cb u.1 - a20 cb u.1) := by linarith
      rw [heq]
      exact ⟨by linarith [mul_nonneg ha.1 ha_pos.le],
        by linarith [mul_le_of_le_one_left ha_pos.le ha.2]⟩
    rcases hi with rfl | rfl
    · have hge : b20 cb v.1 ≤ cb.sBBox cb.j₀ (rU cb u.1) (ρNeg cb v.1) := by
        linarith [mul_le_of_le_one_left hb_pos.le hb.2]
      have hvu : v.1 ≤ u.1 := by
        by_contra hlt; push Not at hlt
        have := cb.strictMono_sB_j₀ (ρNeg cb v.1) (by linarith : cb.ε + u.1 < cb.ε + v.1)
        exact not_lt_of_ge hge this
      have huv_le : u.1 ≤ v.1 := by
        by_contra hlt; push Not at hlt
        have hltA := cb.strictMono_sA_j₀ (rU cb u.1)
          (by linarith : -(cb.δ + u.1) < -(cb.δ + v.1))
        dsimp only at hltA
        have h1 : cb.τ₀ * -(cb.δ + u.1) = ρNeg cb u.1 := by dsimp only [ρNeg]; ring
        have h2 : cb.τ₀ * -(cb.δ + v.1) = ρNeg cb v.1 := by dsimp only [ρNeg]; ring
        rw [h1, h2] at hltA
        exact hmiss0 _ (cb.hosc cb.j₀ _ hr_u.le hρ_v.le).1 hltA m hmemA
      have huv : u = v := Subtype.ext (le_antisymm huv_le hvu)
      subst huv
      have hb1 : b = 1 := by
        have hmul0 : (1 - b) * (b21 cb u.1 - b20 cb u.1) = 0 := by
          change b21 cb u.1 - b * (b21 cb u.1 - b20 cb u.1) - b20 cb u.1 = 0 at hn
          linarith
        linarith [(mul_eq_zero.mp hmul0).resolve_right hb_pos.ne']
      subst hb1
      have ha1 : a = 1 := (hAA ha ⟨zero_le_one, le_rfl⟩ (h.trans (P2_endpoints cb η u).2.symm)).1
      exact Or.inr ⟨ha1, rfl, rfl⟩
    · have hle : cb.sBBox cb.j₁ (rU cb u.1) (ρNeg cb v.1) ≤ b21 cb v.1 := by
        linarith [mul_nonneg hb.1 hb_pos.le]
      have hvu : v.1 ≤ u.1 := by
        by_contra hlt; push Not at hlt
        have h1 := cb.strictAnti_sB_j₁ (ρNeg cb v.1)
          (by linarith : cb.ε + u.1 < cb.ε + v.1)
        rw [hσ₁] at h1
        exact not_lt_of_ge hle h1
      have huv_le : u.1 ≤ v.1 := by
        by_contra hlt; push Not at hlt
        have h1 := cb.strictAnti_sA_j₁ (rU cb u.1)
          (by linarith : -(cb.δ + u.1) < -(cb.δ + v.1))
        dsimp only at h1
        rw [hτ₁] at h1
        have h2 : cb.τ₀ * -(cb.δ + u.1) = ρNeg cb u.1 := by dsimp only [ρNeg]; ring
        have h3 : cb.τ₀ * -(cb.δ + v.1) = ρNeg cb v.1 := by dsimp only [ρNeg]; ring
        rw [h2, h3] at h1
        exact hmiss1 _ (cb.hosc cb.j₁ _ hr_u.le hρ_v.le).1 h1 m hmemA
      have huv : u = v := Subtype.ext (le_antisymm huv_le hvu)
      subst huv
      have hb0 : b = 0 := by
        have hmul0 : b * (b21 cb u.1 - b20 cb u.1) = 0 := by
          change b21 cb u.1 - b * (b21 cb u.1 - b20 cb u.1) - b21 cb u.1 = 0 at hn
          linarith
        exact (mul_eq_zero.mp hmul0).resolve_right hb_pos.ne'
      subst hb0
      have ha0 : a = 0 := (hAA ha ⟨le_rfl, zero_le_one⟩ (h.trans (P2_endpoints cb η u).1.symm)).1
      exact Or.inl ⟨ha0, rfl, rfl⟩
  by_cases h1 : 0 ≤ (q₁.1 : ℂ).im <;> by_cases h2 : 0 ≤ (q₂.1 : ℂ).im
  · rw [glueCollarOfArcs_of_im_nonneg _ _ h1, glueCollarOfArcs_of_im_nonneg _ _ h2] at hEq
    obtain ⟨ht, hu⟩ := hAA ht₁ ht₂ hEq
    exact Prod.ext (circle_eq_of_circleHalfParam_eq ht (Or.inl ⟨h1, h2⟩)) hu
  · rw [glueCollarOfArcs_of_im_nonneg _ _ h1,
      glueCollarOfArcs_of_im_neg _ _ (not_le.mp h2)] at hEq
    rcases hAB ht₁ ht₂ hEq with ⟨h0a, h0b, hu⟩ | ⟨h1a, h1b, hu⟩
    · exact Prod.ext (((circleHalfParam_eq_zero_iff _).mp h0a).trans
        ((circleHalfParam_eq_zero_iff _).mp h0b).symm) hu
    · exact Prod.ext (((circleHalfParam_eq_one_iff _).mp h1a).trans
        ((circleHalfParam_eq_one_iff _).mp h1b).symm) hu
  · rw [glueCollarOfArcs_of_im_neg _ _ (not_le.mp h1),
      glueCollarOfArcs_of_im_nonneg _ _ h2] at hEq
    rcases hAB ht₂ ht₁ hEq.symm with ⟨h0a, h0b, hu⟩ | ⟨h1a, h1b, hu⟩
    · exact Prod.ext (((circleHalfParam_eq_zero_iff _).mp h0b).trans
        ((circleHalfParam_eq_zero_iff _).mp h0a).symm) hu.symm
    · exact Prod.ext (((circleHalfParam_eq_one_iff _).mp h1b).trans
        ((circleHalfParam_eq_one_iff _).mp h1a).symm) hu.symm
  · rw [glueCollarOfArcs_of_im_neg _ _ (not_le.mp h1),
      glueCollarOfArcs_of_im_neg _ _ (not_le.mp h2)] at hEq
    obtain ⟨ht, hu⟩ := hBB ht₁ ht₂ hEq
    exact Prod.ext
      (circle_eq_of_circleHalfParam_eq ht (Or.inr ⟨(not_le.mp h1).le, (not_le.mp h2).le⟩)) hu

end OppSignCollar

end TopologicalSpace
