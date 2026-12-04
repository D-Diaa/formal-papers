module

public import PaperLib.Probability.StochasticGeometry.RandomGeometricGraph

import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Planar Corridor Geometry and Greedy Box-Stepping Combinatorics

Oriented planar rectangles with exact Lebesgue volume, segment-interior corridor clearance inside
centered squares $[-L/2, L/2]^2$, almost-sure injectivity of finite uniform square samples, and
combinatorial greedy box-stepping shortfall bounds with prefix-sum tuple counting.

## Main declarations

- `ProbabilityTheory.orientedRect`, `ProbabilityTheory.orientedRect_def`,
  `ProbabilityTheory.mem_orientedRect_iff`, `ProbabilityTheory.measurableSet_orientedRect`,
  `ProbabilityTheory.orientedRect_disjoint_of_disjoint_Ico`,
  `ProbabilityTheory.volume_orientedRect`, `ProbabilityTheory.squareCorridorSign`,
  `ProbabilityTheory.squareCorridorSign_def`,
  `ProbabilityTheory.squareCorridorSign_eq_one_or_neg_one`,
  `ProbabilityTheory.orientedRect_subset_square_of_squareCorridorSign`,
  `ProbabilityTheory.exists_sign_orientedRect_subset_square`,
  `ProbabilityTheory.measurable_mem_orientedRect`,
  `ProbabilityTheory.measurable_squareCorridorSign`.
- `ProbabilityTheory.greedyStepStart`, `ProbabilityTheory.greedyStepStart_def`,
  `ProbabilityTheory.card_tuples_sum_eq_le`, `ProbabilityTheory.card_disjoint_empty_boxes`,
  `ProbabilityTheory.exists_greedy_chain_of_no_gap_no_sum`.
- `ProbabilityTheory.ae_injective_uniformSquareMeasure`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Oriented planar rectangles and square corridor clearance -/

section OrientedRect

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def rot90 (e : Plane) : Plane :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-e 1, e 0]

private lemma rot90_apply_zero (e : Plane) : rot90 e 0 = -e 1 := rfl

private lemma rot90_apply_one (e : Plane) : rot90 e 1 = e 0 := rfl

private lemma plane_inner_eq (p q : Plane) : ⟪p, q⟫ = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma plane_norm_sq_eq (p : Plane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- An **oriented planar rectangle** anchored at `p` along direction `e` and signed orthogonal
direction `σ • (-e₁, e₀)`, half-open `[s₁, s₂)` longitudinally and closed `[t₁, t₂]` transversely.
-/
def orientedRect (p e : EuclideanSpace ℝ (Fin 2)) (σ s₁ s₂ t₁ t₂ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | ⟪q - p, e⟫ ∈ Set.Ico s₁ s₂ ∧ σ * ⟪q - p, rot90 e⟫ ∈ Set.Icc t₁ t₂}

/-- Definitional unfolding of `ProbabilityTheory.orientedRect`. -/
theorem orientedRect_def (p e : EuclideanSpace ℝ (Fin 2)) (σ s₁ s₂ t₁ t₂ : ℝ) :
    orientedRect p e σ s₁ s₂ t₁ t₂ =
      {q | ⟪q - p, e⟫ ∈ Set.Ico s₁ s₂ ∧
        σ * ⟪q - p, (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-e 1, e 0]⟫ ∈ Set.Icc t₁ t₂} := by
  rfl

@[simp, grind =]
theorem mem_orientedRect_iff (p e : EuclideanSpace ℝ (Fin 2)) (σ s₁ s₂ t₁ t₂ : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ orientedRect p e σ s₁ s₂ t₁ t₂ ↔
      ⟪q - p, e⟫ ∈ Set.Ico s₁ s₂ ∧
        σ * ⟪q - p, (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-e 1, e 0]⟫ ∈ Set.Icc t₁ t₂ := by
  rfl

/-- Every oriented planar rectangle is Borel measurable. -/
theorem measurableSet_orientedRect (p e : EuclideanSpace ℝ (Fin 2)) (σ s₁ s₂ t₁ t₂ : ℝ) :
    MeasurableSet (orientedRect p e σ s₁ s₂ t₁ t₂) := by
  have h1 : Measurable fun q : Plane ↦ ⟪q - p, e⟫ := by
    have : (fun q : Plane ↦ ⟪q - p, e⟫) = fun q ↦ (q 0 - p 0) * e 0 + (q 1 - p 1) * e 1 := by
      funext q; rw [plane_inner_eq]; rfl
    rw [this]; fun_prop
  have h2 : Measurable fun q : Plane ↦ σ * ⟪q - p, rot90 e⟫ := by
    have : (fun q : Plane ↦ σ * ⟪q - p, rot90 e⟫) =
        fun q ↦ σ * ((q 0 - p 0) * (-e 1) + (q 1 - p 1) * e 0) := by
      funext q; rw [plane_inner_eq]; rfl
    rw [this]; fun_prop
  exact (measurableSet_Ico.preimage h1).inter (measurableSet_Icc.preimage h2)

/-- Oriented rectangles with disjoint longitudinal intervals along the same anchor and direction are
disjoint, regardless of their transverse signs or widths. -/
theorem orientedRect_disjoint_of_disjoint_Ico (p e : EuclideanSpace ℝ (Fin 2))
    {σ₁ σ₂ s₁ s₂ s₁' s₂' t₁ t₂ t₁' t₂' : ℝ}
    (hdisj : Disjoint (Set.Ico s₁ s₂) (Set.Ico s₁' s₂')) :
    Disjoint (orientedRect p e σ₁ s₁ s₂ t₁ t₂) (orientedRect p e σ₂ s₁' s₂' t₁' t₂') :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp hdisj h1.1 h2.1

/-- Joint measurability of membership in a measurably parameterized oriented planar rectangle. -/
theorem measurable_mem_orientedRect {α : Type*} [MeasurableSpace α]
    {p e q : α → EuclideanSpace ℝ (Fin 2)} {σ s₁ s₂ t₁ t₂ : α → ℝ}
    (hp : Measurable p) (he : Measurable e) (hq : Measurable q)
    (hσ : Measurable σ) (hs₁ : Measurable s₁) (hs₂ : Measurable s₂)
    (ht₁ : Measurable t₁) (ht₂ : Measurable t₂) :
    MeasurableSet {a : α | q a ∈ orientedRect (p a) (e a) (σ a) (s₁ a) (s₂ a) (t₁ a) (t₂ a)} := by
  have hp0 : Measurable fun a ↦ p a 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.comp hp
  have hp1 : Measurable fun a ↦ p a 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable.comp hp
  have he0 : Measurable fun a ↦ e a 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.comp he
  have he1 : Measurable fun a ↦ e a 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable.comp he
  have hq0 : Measurable fun a ↦ q a 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.comp hq
  have hq1 : Measurable fun a ↦ q a 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable.comp hq
  have hf1 : Measurable fun a ↦ ⟪q a - p a, e a⟫ := by
    have : (fun a ↦ ⟪q a - p a, e a⟫) =
        fun a ↦ (q a 0 - p a 0) * e a 0 + (q a 1 - p a 1) * e a 1 := by
      funext a; rw [plane_inner_eq]; rfl
    rw [this]; fun_prop
  have hf2 : Measurable fun a ↦ σ a * ⟪q a - p a, rot90 (e a)⟫ := by
    have : (fun a ↦ σ a * ⟪q a - p a, rot90 (e a)⟫) =
        fun a ↦ σ a * ((q a 0 - p a 0) * (-e a 1) + (q a 1 - p a 1) * e a 0) := by
      funext a; rw [plane_inner_eq]; rfl
    rw [this]; fun_prop
  have hset : {a : α | q a ∈ orientedRect (p a) (e a) (σ a) (s₁ a) (s₂ a) (t₁ a) (t₂ a)} =
      ({a | s₁ a ≤ ⟪q a - p a, e a⟫} ∩ {a | ⟪q a - p a, e a⟫ < s₂ a}) ∩
      ({a | t₁ a ≤ σ a * ⟪q a - p a, rot90 (e a)⟫} ∩
        {a | σ a * ⟪q a - p a, rot90 (e a)⟫ ≤ t₂ a}) := by
    ext a; simp [orientedRect, Set.mem_Ico, Set.mem_Icc]
  rw [hset]
  exact ((measurableSet_le hs₁ hf1).inter (measurableSet_lt hf1 hs₂)).inter
    ((measurableSet_le ht₁ hf2).inter (measurableSet_le hf2 ht₂))

private def orthoFrameEquiv {e : Plane} (he : ‖e‖ = 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Plane ≃ₗᵢ[ℝ] Plane := by
  have he2 : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have h := plane_norm_sq_eq e; rw [he, one_pow] at h; exact h.symm
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine
    { toFun := fun v ↦ v 0 • e + (σ * v 1) • rot90 e
      invFun := fun q ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![⟪q, e⟫, σ * ⟪q, rot90 e⟫]
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp [rot90_apply_zero, rot90_apply_one] <;> ring
      map_smul' := fun c v ↦ by
        ext i; fin_cases i <;> simp [rot90_apply_zero, rot90_apply_one] <;> ring
      left_inv := fun v ↦ by
        ext i; fin_cases i
        · change ⟪v 0 • e + (σ * v 1) • rot90 e, e⟫ = v 0
          rw [plane_inner_eq]
          change (v 0 * e 0 + σ * v 1 * (-e 1)) * e 0 + (v 0 * e 1 + σ * v 1 * e 0) * e 1 = v 0
          linear_combination v 0 * he2
        · change σ * ⟪v 0 • e + (σ * v 1) • rot90 e, rot90 e⟫ = v 1
          rw [plane_inner_eq]
          change σ * ((v 0 * e 0 + σ * v 1 * (-e 1)) * (-e 1) +
            (v 0 * e 1 + σ * v 1 * e 0) * e 0) = v 1
          linear_combination σ ^ 2 * v 1 * he2 + v 1 * hσ2
      right_inv := fun q ↦ by
        ext i; fin_cases i
        · change ⟪q, e⟫ * e 0 + σ * (σ * ⟪q, rot90 e⟫) * (-e 1) = q 0
          rw [plane_inner_eq, plane_inner_eq, rot90_apply_zero, rot90_apply_one]
          linear_combination q 0 * he2 + (-e 1) * (q 0 * (-e 1) + q 1 * e 0) * hσ2
        · change ⟪q, e⟫ * e 1 + σ * (σ * ⟪q, rot90 e⟫) * e 0 = q 1
          rw [plane_inner_eq, plane_inner_eq, rot90_apply_zero, rot90_apply_one]
          linear_combination q 1 * he2 + e 0 * (q 0 * (-e 1) + q 1 * e 0) * hσ2
      norm_map' := fun v ↦ by
        change ‖v 0 • e + (σ * v 1) • rot90 e‖ = ‖v‖
        have hsq : ‖v 0 • e + (σ * v 1) • rot90 e‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [plane_norm_sq_eq, plane_norm_sq_eq]
          change (v 0 * e 0 + σ * v 1 * (-e 1)) ^ 2 + (v 0 * e 1 + σ * v 1 * e 0) ^ 2 =
            v 0 ^ 2 + v 1 ^ 2
          linear_combination (v 0 ^ 2 + σ ^ 2 * v 1 ^ 2) * he2 + v 1 ^ 2 * hσ2
        nlinarith [norm_nonneg (v 0 • e + (σ * v 1) • rot90 e), norm_nonneg v] }

/-- Exact planar Lebesgue volume of an oriented rectangle along a unit vector `e` and sign
`σ ∈ {1, -1}`. -/
theorem volume_orientedRect (p : EuclideanSpace ℝ (Fin 2)) {e : EuclideanSpace ℝ (Fin 2)}
    (he : ‖e‖ = 1) {σ s₁ s₂ t₁ t₂ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hs : s₁ ≤ s₂) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) (orientedRect p e σ s₁ s₂ t₁ t₂) =
      ENNReal.ofReal ((s₂ - s₁) * (t₂ - t₁)) := by
  let U := orthoFrameEquiv he hσ
  let Φ : Plane → Plane := fun q ↦ U.symm (q - p)
  have hmp : MeasurePreserving Φ volume volume :=
    U.symm.measurePreserving.comp (measurePreserving_sub_right volume p)
  let box0 : Set Plane := {v | v 0 ∈ Set.Ico s₁ s₂ ∧ v 1 ∈ Set.Icc t₁ t₂}
  have hbox0_meas : MeasurableSet box0 :=
    (measurableSet_Ico.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
      (measurableSet_Icc.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable)
  have hpre : Φ ⁻¹' box0 = orientedRect p e σ s₁ s₂ t₁ t₂ := by
    ext q
    simp only [Set.mem_preimage, box0, Set.mem_ofPred_eq, Φ, U, orientedRect]
    rfl
  rw [← hpre, hmp.measure_preimage hbox0_meas.nullMeasurableSet]
  have hmp2 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  let box : Set (Fin 2 → ℝ) := Set.univ.pi ![Set.Ico s₁ s₂, Set.Icc t₁ t₂]
  have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun i ↦ by
    fin_cases i
    · exact measurableSet_Ico
    · exact measurableSet_Icc
  have hpre2 : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' box = box0 := by
    ext v; simp only [Set.mem_preimage, box, Set.mem_univ_pi, box0, Set.mem_ofPred_eq,
      Fin.forall_fin_two]; rfl
  rw [← hpre2, hmp2.measure_preimage hbox_meas.nullMeasurableSet]
  change (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) box = _
  rw [Measure.pi_pi, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.volume_Ico, Real.volume_Icc, ENNReal.ofReal_mul (sub_nonneg.mpr hs)]

/-- Deterministic inward transverse sign $\sigma \in \{1, -1\}$ keeping an oriented rectangle
centered at $x + s_{\mathrm{mid}} e$ inside $[-L/2, L/2]^2$. -/
def squareCorridorSign (x e : EuclideanSpace ℝ (Fin 2)) (sMid : ℝ) : ℝ :=
  let m := x + sMid • e
  if 1 / Real.sqrt 2 ≤ |e 0| then
    if m 1 * rot90 e 1 ≤ 0 then 1 else -1
  else
    if m 0 * rot90 e 0 ≤ 0 then 1 else -1

/-- Definitional unfolding of `ProbabilityTheory.squareCorridorSign`. -/
theorem squareCorridorSign_def (x e : EuclideanSpace ℝ (Fin 2)) (sMid : ℝ) :
    squareCorridorSign x e sMid =
      let m := x + sMid • e
      if 1 / Real.sqrt 2 ≤ |e 0| then
        if m 1 * e 0 ≤ 0 then 1 else -1
      else
        if m 0 * (-e 1) ≤ 0 then 1 else -1 := by
  rfl

/-- `squareCorridorSign` always takes values in `{1, -1}`. -/
theorem squareCorridorSign_eq_one_or_neg_one (x e : EuclideanSpace ℝ (Fin 2)) (sMid : ℝ) :
    squareCorridorSign x e sMid = 1 ∨ squareCorridorSign x e sMid = -1 := by
  unfold squareCorridorSign
  by_cases h1 : 1 / Real.sqrt 2 ≤ |e 0|
  · rw [ite_eq_left h1]; split_ifs <;> simp
  · rw [ite_eq_right h1]; split_ifs <;> simp

/-- Measurability of `squareCorridorSign` under measurable parameters. -/
theorem measurable_squareCorridorSign {α : Type*} [MeasurableSpace α]
    {x e : α → EuclideanSpace ℝ (Fin 2)} {sMid : α → ℝ}
    (hx : Measurable x) (he : Measurable e) (hs : Measurable sMid) :
    Measurable fun a ↦ squareCorridorSign (x a) (e a) (sMid a) := by
  have hx0 : Measurable fun a ↦ x a 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.comp hx
  have hx1 : Measurable fun a ↦ x a 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable.comp hx
  have he0 : Measurable fun a ↦ e a 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.comp he
  have he1 : Measurable fun a ↦ e a 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable.comp he
  have h1 : MeasurableSet {a | 1 / Real.sqrt 2 ≤ |e a 0|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp he0)
  have h2 : MeasurableSet {a | (x a 1 + sMid a * e a 1) * e a 0 ≤ 0} :=
    measurableSet_le (by fun_prop) measurable_const
  have h3 : MeasurableSet {a | (x a 0 + sMid a * e a 0) * (-e a 1) ≤ 0} :=
    measurableSet_le (by fun_prop) measurable_const
  exact Measurable.ite h1
    (Measurable.ite h2 measurable_const measurable_const)
    (Measurable.ite h3 measurable_const measurable_const)

private lemma mem_Icc_of_mid_sign {m a b A W H : ℝ}
    (hma : -H ≤ m + a ∧ m + a ≤ H) (ha : |a| ≤ A) (hb : |b| ≤ W)
    (hAW : A + W ≤ H) (hmb : m * b ≤ 0) :
    m + a + b ∈ Set.Icc (-H) H := by
  rw [abs_le] at ha hb
  rw [Set.mem_Icc]
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · have hb0 : 0 ≤ b := by nlinarith
    constructor <;> linarith
  · constructor <;> linarith
  · have hb0 : b ≤ 0 := by nlinarith
    constructor <;> linarith

/-- **Explicit segment interior clearance in a centered square**: using `squareCorridorSign`, the
oriented rectangle over `[s₁, s₂] ⊆ [a, d - a]` of width `w ≤ a / √2` with `(s₂ - s₁)/2 + w ≤ L/2`
lies inside `[-L/2, L/2]^2`. -/
theorem orientedRect_subset_square_of_squareCorridorSign {L : ℝ} {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 ∈ Set.Icc (-(L / 2)) (L / 2) ∧ x 1 ∈ Set.Icc (-(L / 2)) (L / 2))
    (hy : y 0 ∈ Set.Icc (-(L / 2)) (L / 2) ∧ y 1 ∈ Set.Icc (-(L / 2)) (L / 2))
    (hd : 0 < dist x y) {a s₁ s₂ w : ℝ} (hs₁ : a ≤ s₁) (hs₂ : s₂ ≤ dist x y - a)
    (hw0 : 0 ≤ w) (hwa : w ≤ a / Real.sqrt 2) (hwL : (s₂ - s₁) / 2 + w ≤ L / 2) :
    orientedRect x ((dist x y)⁻¹ • (y - x))
        (squareCorridorSign x ((dist x y)⁻¹ • (y - x)) ((s₁ + s₂) / 2)) s₁ s₂ 0 w ⊆
      {p : EuclideanSpace ℝ (Fin 2) |
        p 0 ∈ Set.Icc (-(L / 2)) (L / 2) ∧ p 1 ∈ Set.Icc (-(L / 2)) (L / 2)} := by
  set d := dist x y
  set e : Plane := d⁻¹ • (y - x)
  set sMid := (s₁ + s₂) / 2
  set σ := squareCorridorSign x e sMid
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), ← dist_eq_norm,
      dist_comm, inv_mul_cancel₀ hd.ne']
  have he2 : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have h := plane_norm_sq_eq e; rw [he_norm, one_pow] at h; exact h.symm
  have he0_le : |e 0| ≤ 1 := by nlinarith [sq_abs (e 0), sq_nonneg (e 1)]
  have he1_le : |e 1| ≤ 1 := by nlinarith [sq_abs (e 1), sq_nonneg (e 0)]
  have hσ : σ = 1 ∨ σ = -1 := squareCorridorSign_eq_one_or_neg_one x e sMid
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hwa' : w * Real.sqrt 2 ≤ a := (le_div_iff₀ hsqrt2_pos).mp hwa
  have hinv_le : a / Real.sqrt 2 = a * (1 / Real.sqrt 2) := by ring
  have hseg_coord : ∀ i : Fin 2, ∀ s : ℝ, s₁ ≤ s → s ≤ s₂ →
      x i + s * e i ∈ Set.Icc (-(L / 2)) (L / 2) := fun i s hs1' hs2' ↦ by
    have hlam0 : 0 ≤ s / d := div_nonneg (by linarith [mul_nonneg hw0 hsqrt2_pos.le]) hd.le
    have hlam1 : s / d ≤ 1 := (div_le_one hd).mpr (by linarith [mul_nonneg hw0 hsqrt2_pos.le])
    have heq : x i + s * e i = (1 - s / d) * x i + (s / d) * y i := by
      have hei : e i = d⁻¹ * (y i - x i) := rfl
      rw [hei]; field_simp [hd.ne']; ring
    rw [heq]
    have hxi : -(L / 2) ≤ x i ∧ x i ≤ L / 2 := by fin_cases i <;> [exact hx.1; exact hx.2]
    have hyi : -(L / 2) ≤ y i ∧ y i ≤ L / 2 := by fin_cases i <;> [exact hy.1; exact hy.2]
    constructor <;> nlinarith
  have hclear_coord : ∀ i : Fin 2, 1 / Real.sqrt 2 ≤ |e i| → ∀ s : ℝ, s₁ ≤ s → s ≤ s₂ →
      |x i + s * e i| ≤ L / 2 - a / Real.sqrt 2 := fun i hei s hs1' hs2' ↦ by
    have hxi : -(L / 2) ≤ x i ∧ x i ≤ L / 2 := by fin_cases i <;> [exact hx.1; exact hx.2]
    have hyi : -(L / 2) ≤ y i ∧ y i ≤ L / 2 := by fin_cases i <;> [exact hy.1; exact hy.2]
    have hdiff : y i - x i = d * e i := by
      have hei' : e i = d⁻¹ * (y i - x i) := rfl
      rw [hei']; field_simp [hd.ne']
    have hle1 : a / Real.sqrt 2 ≤ s * |e i| := by
      rw [hinv_le]
      calc a * (1 / Real.sqrt 2) ≤ s * (1 / Real.sqrt 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ s * |e i| := mul_le_mul_of_nonneg_left hei (by linarith [mul_nonneg hw0 hsqrt2_pos.le])
    have hle2 : a / Real.sqrt 2 ≤ (d - s) * |e i| := by
      rw [hinv_le]
      calc a * (1 / Real.sqrt 2) ≤ (d - s) * (1 / Real.sqrt 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ (d - s) * |e i| :=
            mul_le_mul_of_nonneg_left hei (by linarith [mul_nonneg hw0 hsqrt2_pos.le])
    rw [abs_le]
    rcases le_or_gt 0 (e i) with hpos | hneg
    · rw [abs_of_nonneg hpos] at hle1 hle2
      have h1 : x i + s * e i = y i - (d - s) * e i := by linarith
      constructor <;> linarith
    · rw [abs_of_neg hneg] at hle1 hle2
      have h1 : x i + s * e i = y i - (d - s) * e i := by linarith
      constructor <;> linarith
  intro q hq
  rcases hq with ⟨hs_mem, ht_mem⟩
  set s := ⟪q - x, e⟫
  set t := σ * ⟪q - x, rot90 e⟫
  have hq_decomp : q = x + s • e + (σ * t) • rot90 e := by
    have hinv := (orthoFrameEquiv he_norm hσ).right_inv (q - x)
    have hq' : q - x = s • e + (σ * t) • rot90 e := by
      simpa [orthoFrameEquiv, s, t] using hinv.symm
    have := congrArg (x + ·) hq'
    simpa [add_assoc] using this
  have hq0 : q 0 = x 0 + s * e 0 + σ * t * (-e 1) := by rw [hq_decomp]; rfl
  have hq1 : q 1 = x 1 + s * e 1 + σ * t * e 0 := by rw [hq_decomp]; rfl
  have hs1' : s₁ ≤ s := hs_mem.1
  have hs2' : s ≤ s₂ := hs_mem.2.le
  have ht0 : 0 ≤ t := ht_mem.1
  have htw : t ≤ w := ht_mem.2
  have hsMid_eq : sMid = (s₁ + s₂) / 2 := rfl
  have hsMid_diff : |s - sMid| ≤ (s₂ - s₁) / 2 := by rw [abs_le]; constructor <;> linarith
  have hσ_abs : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> simp
  have habs_shift0 : |σ * t * (-e 1)| ≤ w := by
    rw [abs_mul, abs_mul, abs_neg, hσ_abs, one_mul, abs_of_nonneg ht0]
    exact (mul_le_of_le_one_right ht0 he1_le).trans htw
  have habs_shift1 : |σ * t * e 0| ≤ w := by
    rw [abs_mul, abs_mul, hσ_abs, one_mul, abs_of_nonneg ht0]
    exact (mul_le_of_le_one_right ht0 he0_le).trans htw
  by_cases hcase : 1 / Real.sqrt 2 ≤ |e 0|
  · have hmem0 : q 0 ∈ Set.Icc (-(L / 2)) (L / 2) := by
      rw [Set.mem_Icc, ← abs_le, hq0]
      linarith [abs_add_le (x 0 + s * e 0) (σ * t * (-e 1)), hclear_coord 0 hcase s hs1' hs2']
    have hmem1 : q 1 ∈ Set.Icc (-(L / 2)) (L / 2) := by
      have hseg1 := hseg_coord 1 s hs1' hs2'
      have hseg1' : -(L / 2) ≤ (x 1 + sMid * e 1) + (s - sMid) * e 1 ∧
          (x 1 + sMid * e 1) + (s - sMid) * e 1 ≤ L / 2 := by
        simpa [show (x 1 + sMid * e 1) + (s - sMid) * e 1 = x 1 + s * e 1 by ring] using hseg1
      rw [show q 1 = (x 1 + sMid * e 1) + (s - sMid) * e 1 + σ * t * e 0 by rw [hq1]; ring]
      have hσ_sign : σ = if (x 1 + sMid * e 1) * e 0 ≤ 0 then 1 else -1 := by
        change squareCorridorSign x e sMid = _; unfold squareCorridorSign
        rw [ite_eq_left hcase]; rfl
      have hprod_le : (x 1 + sMid * e 1) * (σ * t * e 0) ≤ 0 := by
        have hp : (x 1 + sMid * e 1) * (σ * e 0) ≤ 0 := by
          rw [hσ_sign]; split_ifs with h
          · simpa using h
          · have hgt : 0 < (x 1 + sMid * e 1) * e 0 := lt_of_not_ge h
            calc (x 1 + sMid * e 1) * (-1 * e 0) = -((x 1 + sMid * e 1) * e 0) := by ring
              _ ≤ 0 := by linarith
        calc (x 1 + sMid * e 1) * (σ * t * e 0)
            = ((x 1 + sMid * e 1) * (σ * e 0)) * t := by ring
          _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hp ht0
      refine mem_Icc_of_mid_sign hseg1' ?_ habs_shift1 hwL hprod_le
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) he1_le).trans hsMid_diff
    exact ⟨hmem0, hmem1⟩
  · have hcase1 : 1 / Real.sqrt 2 ≤ |e 1| := by
      have hlt : |e 0| < 1 / Real.sqrt 2 := not_le.mp hcase
      have hsq0 : e 0 ^ 2 < 1 / 2 := by
        have h1 : |e 0| ^ 2 < (1 / Real.sqrt 2) ^ 2 :=
          sq_lt_sq' (by linarith [abs_nonneg (e 0)]) hlt
        rw [sq_abs, one_div, inv_pow, Real.sq_sqrt (by norm_num)] at h1
        simpa [one_div] using h1
      have hsq1 : 1 / 2 ≤ e 1 ^ 2 := by linarith
      have h2 : (1 / Real.sqrt 2) ^ 2 ≤ |e 1| ^ 2 := by
        rw [sq_abs, one_div, inv_pow, Real.sq_sqrt (by norm_num)]
        simpa [one_div] using hsq1
      nlinarith [abs_nonneg (e 1)]
    have hmem1 : q 1 ∈ Set.Icc (-(L / 2)) (L / 2) := by
      rw [Set.mem_Icc, ← abs_le, hq1]
      linarith [abs_add_le (x 1 + s * e 1) (σ * t * e 0), hclear_coord 1 hcase1 s hs1' hs2']
    have hmem0 : q 0 ∈ Set.Icc (-(L / 2)) (L / 2) := by
      have hseg0 := hseg_coord 0 s hs1' hs2'
      have hseg0' : -(L / 2) ≤ (x 0 + sMid * e 0) + (s - sMid) * e 0 ∧
          (x 0 + sMid * e 0) + (s - sMid) * e 0 ≤ L / 2 := by
        simpa [show (x 0 + sMid * e 0) + (s - sMid) * e 0 = x 0 + s * e 0 by ring] using hseg0
      rw [show q 0 = (x 0 + sMid * e 0) + (s - sMid) * e 0 + σ * t * (-e 1) by rw [hq0]; ring]
      have hσ_sign : σ = if (x 0 + sMid * e 0) * (-e 1) ≤ 0 then 1 else -1 := by
        change squareCorridorSign x e sMid = _; unfold squareCorridorSign
        rw [ite_eq_right hcase]; rfl
      have hprod_le : (x 0 + sMid * e 0) * (σ * t * (-e 1)) ≤ 0 := by
        have hp : (x 0 + sMid * e 0) * (σ * (-e 1)) ≤ 0 := by
          rw [hσ_sign]; split_ifs with h
          · simpa using h
          · have hgt : 0 < (x 0 + sMid * e 0) * (-e 1) := lt_of_not_ge h
            calc (x 0 + sMid * e 0) * (-1 * (-e 1)) = -((x 0 + sMid * e 0) * (-e 1)) := by ring
              _ ≤ 0 := by linarith
        calc (x 0 + sMid * e 0) * (σ * t * (-e 1))
            = ((x 0 + sMid * e 0) * (σ * (-e 1))) * t := by ring
          _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hp ht0
      refine mem_Icc_of_mid_sign hseg0' ?_ habs_shift0 hwL hprod_le
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) he0_le).trans hsMid_diff
    exact ⟨hmem0, hmem1⟩

/-- **Segment interior clearance in a centered square**: for any two distinct points
$x, y \in [-L/2, L/2]^2$ and any longitudinal subinterval $[s_1, s_2] \subseteq [a, d - a]$,
one transverse side of width $w \le a / \sqrt{2}$ with $(s_2 - s_1)/2 + w \le L/2$ lies wholly
inside $[-L/2, L/2]^2$. -/
theorem exists_sign_orientedRect_subset_square {L : ℝ} {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 ∈ Set.Icc (-(L / 2)) (L / 2) ∧ x 1 ∈ Set.Icc (-(L / 2)) (L / 2))
    (hy : y 0 ∈ Set.Icc (-(L / 2)) (L / 2) ∧ y 1 ∈ Set.Icc (-(L / 2)) (L / 2))
    (hd : 0 < dist x y) {a s₁ s₂ w : ℝ} (hs₁ : a ≤ s₁) (hs₂ : s₂ ≤ dist x y - a)
    (hw0 : 0 ≤ w) (hwa : w ≤ a / Real.sqrt 2) (hwL : (s₂ - s₁) / 2 + w ≤ L / 2) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      orientedRect x ((dist x y)⁻¹ • (y - x)) σ s₁ s₂ 0 w ⊆
        {p : EuclideanSpace ℝ (Fin 2) |
          p 0 ∈ Set.Icc (-(L / 2)) (L / 2) ∧ p 1 ∈ Set.Icc (-(L / 2)) (L / 2)} :=
  ⟨squareCorridorSign x ((dist x y)⁻¹ • (y - x)) ((s₁ + s₂) / 2),
    squareCorridorSign_eq_one_or_neg_one _ _ _,
    orientedRect_subset_square_of_squareCorridorSign hx hy hd hs₁ hs₂ hw0 hwa hwL⟩

/-- Almost every finite planar sample drawn from `uniformSquareMeasure L` (`0 < L`) is
injective. -/
theorem ae_injective_uniformSquareMeasure {ι : Type*} [Fintype ι] {L : ℝ} (hL : 0 < L) :
    ∀ᵐ Ψ ∂uniformSampleMeasure ι (uniformSquareMeasure L), Function.Injective Ψ := by
  classical
  have : IsProbabilityMeasure (uniformSquareMeasure L) :=
    isProbabilityMeasure_uniformSquareMeasure hL
  have hall : ∀ᵐ Ψ ∂uniformSampleMeasure ι (uniformSquareMeasure L),
      ∀ u v : ι, u ≠ v → Ψ u ≠ Ψ v := by
    simp_rw [ae_all_iff]
    intro u v hne
    have hsplit := TauCeti.measurePreserving_piSplitAt
      (fun _ : ι ↦ uniformSquareMeasure L) u
    let bad : Set (Plane × ({i : ι // i ≠ u} → Plane)) := {p | p.1 = p.2 ⟨v, hne.symm⟩}
    have hbad_meas : MeasurableSet bad := measurableSet_eq_fun measurable_fst (by fun_prop)
    have hpre : (Equiv.piSplitAt u fun _ : ι ↦ Plane) ⁻¹' bad = {Ψ : ι → Plane | Ψ u = Ψ v} := by
      ext Ψ; simp [bad, Equiv.piSplitAt_apply]
    rw [ae_iff]
    change uniformSampleMeasure ι (uniformSquareMeasure L) {Ψ | ¬ Ψ u ≠ Ψ v} = 0
    simp only [not_not, uniformSampleMeasure_def, ← hpre]
    rw [hsplit.measure_preimage hbad_meas.nullMeasurableSet, Measure.prod_apply_symm hbad_meas]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hbad_meas)).2
      (ae_of_all _ fun y ↦ ?_)
    have hslice : (Prod.mk · y) ⁻¹' bad = {y ⟨v, hne.symm⟩} := by ext x; simp [bad]
    dsimp only; rw [hslice]
    exact uniformSquareMeasure_absolutelyContinuous_volume L (measure_singleton _)
  filter_upwards [hall] with Ψ hΨ u v huv
  by_contra hne
  exact hΨ u v hne huv

end OrientedRect

/-! ### 2. Combinatorial greedy stepping and tuple counting -/

section GreedyCombinatorics

/-- Starting box index at step `j` of a greedy corridor walk with nominal step `Lstep` and
shortfalls `k : Fin m → ℕ`. -/
def greedyStepStart {m : ℕ} (Lstep : ℕ) (k : Fin m → ℕ) (j : Fin m) : ℕ :=
  j.1 * Lstep - ∑ i ∈ Finset.univ.filter (· < j), k i

/-- Definitional unfolding of `ProbabilityTheory.greedyStepStart`. -/
theorem greedyStepStart_def {m : ℕ} (Lstep : ℕ) (k : Fin m → ℕ) (j : Fin m) :
    greedyStepStart Lstep k j = j.1 * Lstep - ∑ i ∈ Finset.univ.filter (· < j), k i := by rfl

private lemma strictMono_eq_of_image_eq {m N : ℕ} {f₁ f₂ : Fin m → Fin N}
    (hf₁ : StrictMono f₁) (hf₂ : StrictMono f₂)
    (himg : Finset.univ.image f₁ = Finset.univ.image f₂) : f₁ = f₂ := by
  have hcnt : ∀ (f : Fin m → Fin N), StrictMono f → ∀ j : Fin m,
      #((Finset.univ.image f).filter (· < f j)) = j.1 := fun f hf j ↦ by
    have hcard : #(Finset.Iio j) = j.1 := Fin.card_Iio j
    rw [← hcard]
    refine (Finset.card_bij (fun i _ ↦ f i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ hf.injective h)
      (fun a ha ↦ ?_)).symm
    · rw [Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨i, Finset.mem_univ i, rfl⟩, hf (Finset.mem_Iio.mp hi)⟩
    · rw [Finset.mem_filter, Finset.mem_image] at ha
      obtain ⟨⟨i, _, rfl⟩, hlt⟩ := ha
      exact ⟨i, Finset.mem_Iio.mpr (hf.lt_iff_lt.mp hlt), rfl⟩
  funext j
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : (Finset.univ.image f₁).filter (· < f₁ j) ⊂
        (Finset.univ.image f₂).filter (· < f₂ j) := by
      rw [← himg, Finset.ssubset_iff_of_subset]
      · exact ⟨f₁ j, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f₁ (Finset.mem_univ j), hlt⟩,
          fun h ↦ lt_irrefl _ (Finset.mem_filter.mp h).2⟩
      · intro a ha; rw [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.trans hlt⟩
    have := Finset.card_lt_card hsub
    rw [hcnt f₁ hf₁ j, hcnt f₂ hf₂ j] at this
    exact lt_irrefl _ this
  · have hsub : (Finset.univ.image f₂).filter (· < f₂ j) ⊂
        (Finset.univ.image f₁).filter (· < f₁ j) := by
      rw [himg, Finset.ssubset_iff_of_subset]
      · exact ⟨f₂ j, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f₂ (Finset.mem_univ j), hgt⟩,
          fun h ↦ lt_irrefl _ (Finset.mem_filter.mp h).2⟩
      · intro a ha; rw [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.trans hgt⟩
    have := Finset.card_lt_card hsub
    rw [hcnt f₁ hf₁ j, hcnt f₂ hf₂ j] at this
    exact lt_irrefl _ this

/-- Prefix-sum encoding bound: there are at most $2^{S + m}$ tuples in $\{0, \dots, S\}^m$ whose
entries sum to $S$. -/
theorem card_tuples_sum_eq_le (m S : ℕ) :
    #((Finset.univ : Finset (Fin m → Fin (S + 1))).filter
      fun k ↦ ∑ j : Fin m, (k j).1 = S) ≤ 2 ^ (S + m) := by
  let dom := (Finset.univ : Finset (Fin m → Fin (S + 1))).filter fun k ↦ ∑ j, (k j).1 = S
  let prefixPos (k : Fin m → Fin (S + 1)) (j : Fin m) : ℕ :=
    (∑ i ∈ Finset.Iio j, (k i).1) + j.1
  have hprefix_lt : ∀ k ∈ dom, ∀ j : Fin m, prefixPos k j < S + m := fun k hk j ↦ by
    have hsum : ∑ i : Fin m, (k i).1 = S := (Finset.mem_filter.mp hk).2
    have hle : ∑ i ∈ Finset.Iio j, (k i).1 ≤ ∑ i : Fin m, (k i).1 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    dsimp [prefixPos]; omega
  have hprefix_mono : ∀ k : Fin m → Fin (S + 1), StrictMono (prefixPos k) := fun k j₁ j₂ hlt ↦ by
    have hsub : Finset.Iio j₁ ⊆ Finset.Iio j₂ := fun i hi ↦
      Finset.mem_Iio.mpr ((Finset.mem_Iio.mp hi).trans hlt)
    have hle : ∑ i ∈ Finset.Iio j₁, (k i).1 ≤ ∑ i ∈ Finset.Iio j₂, (k i).1 :=
      Finset.sum_le_sum_of_subset hsub
    have hj : j₁.1 < j₂.1 := hlt
    dsimp [prefixPos]; omega
  let encode : (Fin m → Fin (S + 1)) → Finset (Fin (S + m)) := fun k ↦
    if hk : k ∈ dom then
      Finset.univ.image fun j : Fin m ↦ ⟨prefixPos k j, hprefix_lt k hk j⟩
    else ∅
  have hinj : Set.InjOn encode (dom : Set (Fin m → Fin (S + 1))) := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hk₁' : k₁ ∈ dom := hk₁
    have hk₂' : k₂ ∈ dom := hk₂
    simp only [encode, dite_eq_left hk₁', dite_eq_left hk₂'] at heq
    have hf_eq := strictMono_eq_of_image_eq
      (f₁ := fun j : Fin m ↦ (⟨prefixPos k₁ j, hprefix_lt k₁ hk₁' j⟩ : Fin (S + m)))
      (f₂ := fun j : Fin m ↦ (⟨prefixPos k₂ j, hprefix_lt k₂ hk₂' j⟩ : Fin (S + m)))
      (fun _ _ h ↦ hprefix_mono k₁ h) (fun _ _ h ↦ hprefix_mono k₂ h) heq
    have hp_eq : ∀ j : Fin m, prefixPos k₁ j = prefixPos k₂ j := fun j ↦
      congrArg Fin.val (congrFun hf_eq j)
    have hsum_Iio_eq : ∀ j : Fin m,
        ∑ i ∈ Finset.Iio j, (k₁ i).1 = ∑ i ∈ Finset.Iio j, (k₂ i).1 := fun j ↦ by
      have := hp_eq j; dsimp [prefixPos] at this; omega
    funext j; apply Fin.ext
    by_cases hlt : j.1 + 1 < m
    · let j' : Fin m := ⟨j.1 + 1, hlt⟩
      have hIio : Finset.Iio j' = insert j (Finset.Iio j) := by
        ext i; simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, j']; omega
      have hnot : j ∉ Finset.Iio j := by simp
      have h1 := hsum_Iio_eq j'
      rw [hIio, Finset.sum_insert hnot, Finset.sum_insert hnot, hsum_Iio_eq j] at h1; omega
    · have hcov : (Finset.univ : Finset (Fin m)) = insert j (Finset.Iio j) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_Iio, Fin.ext_iff,
          Fin.lt_def, true_iff]; omega
      have hnot : j ∉ Finset.Iio j := by simp
      have hs1 : ∑ i : Fin m, (k₁ i).1 = S := (Finset.mem_filter.mp hk₁').2
      have hs2 : ∑ i : Fin m, (k₂ i).1 = S := (Finset.mem_filter.mp hk₂').2
      rw [hcov, Finset.sum_insert hnot] at hs1 hs2
      rw [hsum_Iio_eq j] at hs1; omega
  calc #dom = #(dom.image encode) := (Finset.card_image_of_injOn hinj).symm
    _ ≤ #(Finset.univ : Finset (Finset (Fin (S + m)))) := Finset.card_le_univ _
    _ = 2 ^ (S + m) := by simp [Fintype.card_fin]

/-- When each step shortfall satisfies `k j < H` with `2 * H ≤ Lstep`, the empty-box intervals
skipped across the `m` steps are pairwise disjoint and contain exactly `∑ j, k j` box indices, all
within `[H, Tmax]`. -/
theorem card_disjoint_empty_boxes {m Lstep H Tmax S0 : ℕ}
    (hH : 2 * H ≤ Lstep) (k : Fin m → ℕ) (hkH : ∀ j, k j + 1 ≤ H)
    (hsum : ∑ j : Fin m, k j = S0) (hbound : ∀ j, greedyStepStart Lstep k j + Lstep ≤ Tmax) :
    let idxSet : Finset ℕ :=
      Finset.univ.biUnion fun j : Fin m ↦
        Finset.Ioc (greedyStepStart Lstep k j + Lstep - k j) (greedyStepStart Lstep k j + Lstep)
    idxSet.card = S0 ∧ ∀ t ∈ idxSet, H ≤ t ∧ t ≤ Tmax := by
  intro idxSet
  have hpref_le : ∀ j : Fin m, ∑ i ∈ Finset.univ.filter (· < j), k i ≤ j.1 * Lstep := fun j ↦ by
    calc ∑ i ∈ Finset.univ.filter (· < j), k i
        ≤ ∑ _i ∈ Finset.univ.filter (· < j), Lstep :=
          Finset.sum_le_sum fun i _ ↦ by have := hkH i; omega
      _ = #(Finset.univ.filter (· < j)) * Lstep := by simp
      _ = j.1 * Lstep := by
          rw [show Finset.univ.filter (· < j) = Finset.Iio j by ext; simp, Fin.card_Iio]
  have hdisj_lt : ∀ j₁ j₂ : Fin m, j₁ < j₂ →
      Disjoint
        (Finset.Ioc (greedyStepStart Lstep k j₁ + Lstep - k j₁)
          (greedyStepStart Lstep k j₁ + Lstep))
        (Finset.Ioc (greedyStepStart Lstep k j₂ + Lstep - k j₂)
          (greedyStepStart Lstep k j₂ + Lstep)) := by
    intro j₁ j₂ hlt
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rw [Finset.mem_Ioc] at ht1 ht2
    have hsub : Finset.univ.filter (· < j₁) ⊆ Finset.univ.filter (· < j₂) := fun i hi ↦ by
      rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ i, hi.2.trans hlt⟩
    have hdiff_set : (Finset.univ.filter (· < j₂)) \ (Finset.univ.filter (· < j₁)) =
        Finset.Ico j₁ j₂ := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Ico, not_lt]; exact and_comm
    have hsum_split : ∑ i ∈ Finset.univ.filter (· < j₂), k i =
        (∑ i ∈ Finset.univ.filter (· < j₁), k i) + ∑ i ∈ Finset.Ico j₁ j₂, k i := by
      rw [← hdiff_set, add_comm, Finset.sum_sdiff hsub]
    have hIco_card : #(Finset.Ico j₁ j₂) = j₂.1 - j₁.1 := by
      have : Finset.Ico j₁ j₂ = Finset.univ.filter fun i : Fin m ↦ j₁.1 ≤ i.1 ∧ i.1 < j₂.1 := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.le_def, Fin.lt_def]
      rw [this]
      have hbij : #(Finset.Ico j₁.1 j₂.1) = j₂.1 - j₁.1 := Nat.card_Ico _ _
      rw [← hbij]
      refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun n hn ↦ ?_)
      · rw [Finset.mem_filter] at hi; exact Finset.mem_Ico.mpr hi.2
      · rw [Finset.mem_Ico] at hn
        exact ⟨⟨n, hn.2.trans j₂.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩
    have hIco_sum : ∑ i ∈ Finset.Ico j₁ j₂, k i + k j₂ ≤ (j₂.1 - j₁.1 + 1) * (H - 1) := by
      have h1 : ∑ i ∈ Finset.Ico j₁ j₂, k i ≤ (j₂.1 - j₁.1) * (H - 1) := by
        calc ∑ i ∈ Finset.Ico j₁ j₂, k i
            ≤ ∑ _i ∈ Finset.Ico j₁ j₂, (H - 1) :=
              Finset.sum_le_sum fun i _ ↦ by have := hkH i; omega
          _ = (j₂.1 - j₁.1) * (H - 1) := by rw [Finset.sum_const, smul_eq_mul, hIco_card]
      have h2 := hkH j₂
      calc ∑ i ∈ Finset.Ico j₁ j₂, k i + k j₂
          ≤ (j₂.1 - j₁.1) * (H - 1) + (H - 1) := by omega
        _ = (j₂.1 - j₁.1 + 1) * (H - 1) := by ring
    have hq : 1 ≤ j₂.1 - j₁.1 := by have : j₁.1 < j₂.1 := hlt; omega
    have h2q : (j₂.1 - j₁.1 + 1) * H ≤ (j₂.1 - j₁.1) * Lstep := by
      have : j₂.1 - j₁.1 + 1 ≤ 2 * (j₂.1 - j₁.1) := by omega
      calc (j₂.1 - j₁.1 + 1) * H ≤ 2 * (j₂.1 - j₁.1) * H := Nat.mul_le_mul_right H this
        _ = (j₂.1 - j₁.1) * (2 * H) := by ring
        _ ≤ (j₂.1 - j₁.1) * Lstep := Nat.mul_le_mul_left _ hH
    have hstep_gap :
        greedyStepStart Lstep k j₁ + Lstep ≤ greedyStepStart Lstep k j₂ + Lstep - k j₂ := by
      have hp1 := hpref_le j₁; have hp2 := hpref_le j₂
      have hkj2 := hkH j₂
      have hmul_sub : j₂.1 * Lstep = j₁.1 * Lstep + (j₂.1 - j₁.1) * Lstep := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' (Nat.le_of_lt hlt)]
      have hH_le : (j₂.1 - j₁.1 + 1) * (H - 1) ≤ (j₂.1 - j₁.1 + 1) * H :=
        Nat.mul_le_mul_left _ (Nat.sub_le H 1)
      dsimp [greedyStepStart]; omega
    omega
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) fun j ↦
      Finset.Ioc (greedyStepStart Lstep k j + Lstep - k j) (greedyStepStart Lstep k j + Lstep) :=
    fun j₁ _ j₂ _ hne ↦ by
      rcases lt_or_gt_of_ne hne with h | h
      · exact hdisj_lt j₁ j₂ h
      · exact (hdisj_lt j₂ j₁ h).symm
  refine ⟨?_, ?_⟩
  · rw [Finset.card_biUnion hdisj]
    calc ∑ j : Fin m, #(Finset.Ioc (greedyStepStart Lstep k j + Lstep - k j)
            (greedyStepStart Lstep k j + Lstep))
        = ∑ j : Fin m, k j := Finset.sum_congr rfl fun j _ ↦ by
          rw [Nat.card_Ioc]; have := hkH j; omega
      _ = S0 := hsum
  · intro t ht
    rw [Finset.mem_biUnion] at ht
    obtain ⟨j, _, ht⟩ := ht
    rw [Finset.mem_Ioc] at ht
    have hkj := hkH j; have hbj := hbound j; omega

/-- **Deterministic greedy corridor stepping**: if no `Lstep / 2` consecutive boxes are empty and
no valid shortfall tuple summing to `S0` has all its skipped boxes empty, then the greedy chain
reaches within `Lstep` of `Tmax` with total shortfall strictly less than `S0`. -/
theorem exists_greedy_chain_of_no_gap_no_sum {Lstep Tmax S0 : ℕ}
    (hLstep : 4 ≤ Lstep) (hLT : Lstep ≤ Tmax) (hS0 : 1 ≤ S0)
    (hMbound : Tmax + S0 < (2 * S0 - 1) * Lstep)
    (occ : ℕ → Prop)
    (hNoGap : ∀ i : ℕ, Lstep / 2 ≤ i → i + Lstep / 2 ≤ Tmax + 1 →
      ∃ t, i ≤ t ∧ t < i + Lstep / 2 ∧ occ t)
    (hNoSum : ¬ ∃ (m' : ℕ) (k' : Fin m' → ℕ),
      1 ≤ m' ∧ m' ≤ 2 * S0 ∧
      (∀ j : Fin m', k' j + 1 ≤ Lstep / 2) ∧
      (∑ j : Fin m', k' j = S0) ∧
      (∀ j : Fin m', greedyStepStart Lstep k' j + Lstep ≤ Tmax) ∧
      (∀ j : Fin m', ∀ t : ℕ,
        greedyStepStart Lstep k' j + Lstep - k' j < t →
        t ≤ greedyStepStart Lstep k' j + Lstep → ¬ occ t)) :
    ∃ (m : ℕ) (seq : Fin (m + 1) → ℕ),
      1 ≤ m ∧ seq 0 = 0 ∧
      (∀ j : Fin m, occ (seq j.succ)) ∧
      (∀ j : Fin m, seq j.castSucc + 1 ≤ seq j.succ ∧ seq j.succ ≤ seq j.castSucc + Lstep) ∧
      Tmax < seq (Fin.last m) + Lstep ∧
      seq (Fin.last m) ≤ Tmax ∧
      m * Lstep < seq (Fin.last m) + S0 := by
  classical
  set H := Lstep / 2
  have hH2 : 2 ≤ H := by omega
  have h2H : 2 * H ≤ Lstep := by omega
  have hnext : ∀ pos : ℕ, pos + Lstep ≤ Tmax →
      ∃ t : ℕ, pos + Lstep - H + 1 ≤ t ∧ t ≤ pos + Lstep ∧ occ t ∧
        ∀ s : ℕ, t < s → s ≤ pos + Lstep → ¬ occ s := fun pos hpos ↦ by
    let i := pos + Lstep - H + 1
    obtain ⟨t0, ht0_lo, ht0_hi, ht0_occ⟩ := hNoGap i (by omega) (by omega)
    let S := (Finset.Icc i (pos + Lstep)).filter occ
    have hne : S.Nonempty := ⟨t0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht0_lo, by omega⟩,
      ht0_occ⟩⟩
    let t := S.max' hne
    have ht_mem : t ∈ S := Finset.max'_mem S hne
    rw [Finset.mem_filter, Finset.mem_Icc] at ht_mem
    refine ⟨t, ht_mem.1.1, ht_mem.1.2, ht_mem.2, fun s hts hs_le hs_occ ↦ ?_⟩
    have hs_mem : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hs_le⟩, hs_occ⟩
    exact absurd (Finset.le_max' S s hs_mem) (not_le.mpr hts)
  have hchain : ∀ (rem pos : ℕ), Tmax - pos ≤ rem → pos ≤ Tmax →
      ∃ (m : ℕ) (seq : Fin (m + 1) → ℕ) (ks : Fin m → ℕ),
        seq 0 = pos ∧
        (∀ j : Fin m, occ (seq j.succ)) ∧
        (∀ j : Fin m, ks j + 1 ≤ H) ∧
        (∀ j : Fin m, seq j.castSucc + Lstep ≤ Tmax) ∧
        (∀ j : Fin m, seq j.succ = seq j.castSucc + Lstep - ks j) ∧
        (∀ j : Fin m, ∀ t : ℕ, seq j.succ < t → t ≤ seq j.castSucc + Lstep → ¬ occ t) ∧
        Tmax < seq (Fin.last m) + Lstep ∧
        seq (Fin.last m) ≤ Tmax := by
    intro rem
    induction rem with
    | zero =>
      intro pos hrem hpos
      refine ⟨0, fun _ ↦ pos, fun j ↦ Fin.elim0 j, rfl, fun j ↦ Fin.elim0 j,
        fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
        fun j ↦ Fin.elim0 j, ?_, hpos⟩
      change Tmax < pos + Lstep; omega
    | succ rem ih =>
      intro pos hrem hpos
      by_cases hstop : Tmax < pos + Lstep
      · refine ⟨0, fun _ ↦ pos, fun j ↦ Fin.elim0 j, rfl, fun j ↦ Fin.elim0 j,
          fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
          fun j ↦ Fin.elim0 j, hstop, hpos⟩
      · push Not at hstop
        obtain ⟨t, ht_lo, ht_hi, ht_occ, ht_max⟩ := hnext pos hstop
        have hlt_pos : pos < t := by omega
        obtain ⟨m', seq', ks', h0', hocc', hks', hbd', hrec', hmax', hstop', hle'⟩ :=
          ih t (by omega) (by omega)
        refine ⟨m' + 1, Fin.cons pos seq', Fin.cons (pos + Lstep - t) ks', rfl, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_⟩
        · intro j; refine Fin.cases (by simpa [h0'] using ht_occ) (fun j' ↦ hocc' j') j
        · intro j; refine Fin.cases (by change pos + Lstep - t + 1 ≤ H; omega)
            (fun j' ↦ hks' j') j
        · intro j; refine Fin.cases hstop (fun j' ↦ hbd' j') j
        · intro j; refine Fin.cases
            (by change seq' 0 = pos + Lstep - (pos + Lstep - t); rw [h0']; omega)
            (fun j' ↦ hrec' j') j
        · intro j; refine Fin.cases ?_ (fun j' ↦ hmax' j') j
          intro s hs1 hs2; change seq' 0 < s at hs1; rw [h0'] at hs1; exact ht_max s hs1 hs2
        · simpa using hstop'
        · simpa using hle'
  obtain ⟨m, seq, ks, h0, hocc, hks, hbd, hrec, hmax, hstop, hle⟩ :=
    hchain Tmax 0 (Nat.sub_le Tmax 0) (Nat.zero_le Tmax)
  have hm_pos : 1 ≤ m := by
    by_contra hm0; have hm_eq : m = 0 := by omega
    subst hm_eq; have : seq (Fin.last 0) = 0 := h0; omega
  have hseq_eq : ∀ (r : ℕ) (hr : r ≤ m),
      seq ⟨r, Nat.lt_succ_of_le hr⟩ + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < r), ks i =
        r * Lstep := by
    intro r
    induction r with
    | zero => intro _; simp [h0]
    | succ r ih =>
      intro hr
      have hr' : r < m := by omega
      have hstep := hrec ⟨r, hr'⟩
      have hks_le : ks ⟨r, hr'⟩ ≤ Lstep := by have := hks ⟨r, hr'⟩; omega
      have hfil : Finset.univ.filter (fun i : Fin m ↦ i.1 < r + 1) =
          insert ⟨r, hr'⟩ (Finset.univ.filter (fun i : Fin m ↦ i.1 < r)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : (⟨r, hr'⟩ : Fin m) ∉ Finset.univ.filter (fun i : Fin m ↦ i.1 < r) := by simp
      rw [hfil, Finset.sum_insert hnot]
      have hih := ih (Nat.le_of_lt hr')
      change seq ⟨r + 1, Nat.lt_succ_of_le hr⟩ = seq ⟨r, Nat.lt_succ_of_le (Nat.le_of_lt hr')⟩ +
        Lstep - ks ⟨r, hr'⟩ at hstep
      have hmul : (r + 1) * Lstep = r * Lstep + Lstep := by ring
      omega
  have hsum_lt : ∑ j : Fin m, ks j < S0 := by
    by_contra hge; push Not at hge
    let P : ℕ → Prop := fun r ↦ ∃ hr : r ≤ m, S0 ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < r), ks i
    have hex : ∃ r, P r := ⟨m, le_rfl, by simpa using hge⟩
    set m' := Nat.find hex
    obtain ⟨hm'_le, hm'_ge⟩ := Nat.find_spec hex
    have hm'_ge' : S0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < m'), ks i := hm'_ge
    have hm'_pos : 1 ≤ m' := by
      by_contra h0'; have hm'0 : m' = 0 := by omega
      rw [hm'0] at hm'_ge'; simp at hm'_ge'; omega
    have hprev_lt : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < m' - 1), ks i < S0 := by
      by_contra hge'; push Not at hge'
      exact Nat.find_min hex (by omega : m' - 1 < m') ⟨by omega, hge'⟩
    have hm'_le_2S0 : m' ≤ 2 * S0 := by
      have hse := hseq_eq (m' - 1) (by omega)
      have hseq_le : seq ⟨m' - 1, by omega⟩ ≤ Tmax := by
        have hbd' := hbd ⟨m' - 1, by omega⟩
        change seq ⟨m' - 1, by omega⟩ + Lstep ≤ Tmax at hbd'; omega
      have : (m' - 1) * Lstep < Tmax + S0 := by omega
      have : m' - 1 < 2 * S0 - 1 := Nat.lt_of_mul_lt_mul_right (lt_trans this hMbound)
      omega
    let k' : Fin m' → ℕ := fun j ↦
      if hj : j.1 + 1 < m' then ks ⟨j.1, by omega⟩
      else S0 - ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < m' - 1), ks i
    have hk'_le_ks : ∀ j : Fin m', k' j ≤ ks ⟨j.1, by omega⟩ := fun j ↦ by
      dsimp [k']; split_ifs with hj
      · exact le_rfl
      · have hj_eq : j.1 = m' - 1 := by omega
        have hfil : Finset.univ.filter (fun i : Fin m ↦ i.1 < m') =
            insert ⟨m' - 1, by omega⟩
              (Finset.univ.filter (fun i : Fin m ↦ i.1 < m' - 1)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        have hnot : (⟨m' - 1, by omega⟩ : Fin m) ∉
            Finset.univ.filter (fun i : Fin m ↦ i.1 < m' - 1) := by simp
        rw [hfil, Finset.sum_insert hnot] at hm'_ge'
        have hcast : (⟨j.1, by omega⟩ : Fin m) = ⟨m' - 1, by omega⟩ := Fin.ext hj_eq
        rw [hcast]; omega
    have hk'_pref : ∀ j : Fin m',
        ∑ i ∈ Finset.univ.filter (· < j), k' i =
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < j.1), ks i := fun j ↦ by
      refine Finset.sum_bij (fun i _ ↦ (⟨i.1, by omega⟩ : Fin m)) (fun i hi ↦ ?_)
        (fun i₁ _ i₂ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
      · rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩
      · rw [Finset.mem_filter] at hi
        exact ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩, rfl⟩
      · rw [Finset.mem_filter] at hi
        have hlt : i.1 + 1 < m' := by have : i.1 < j.1 := hi.2; omega
        simp [k', hlt]
    have hstart_eq : ∀ j : Fin m', greedyStepStart Lstep k' j = seq ⟨j.1, by omega⟩ := fun j ↦ by
      dsimp [greedyStepStart]; rw [hk'_pref j]; have hse := hseq_eq j.1 (by omega); omega
    have hk'_sum : ∑ j : Fin m', k' j = S0 := by
      let jLast : Fin m' := ⟨m' - 1, by omega⟩
      have hsplit : Finset.univ = insert jLast (Finset.univ.filter (· < jLast)) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
          true_iff, Fin.ext_iff, Fin.lt_def, jLast]; omega
      have hnot : jLast ∉ Finset.univ.filter (· < jLast) := by simp
      rw [hsplit, Finset.sum_insert hnot, hk'_pref jLast]
      have hnotlt : ¬ (m' - 1 + 1 < m') := by omega
      have hlast_val : k' jLast =
          S0 - ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < m' - 1), ks i := by
        simp [k', jLast, hnotlt]
      rw [hlast_val]; dsimp [jLast]; omega
    refine hNoSum ⟨m', k', hm'_pos, hm'_le_2S0, ?_, hk'_sum, ?_, ?_⟩
    · intro j; exact Nat.le_trans (Nat.add_le_add_right (hk'_le_ks j) 1) (hks ⟨j.1, by omega⟩)
    · intro j; rw [hstart_eq j]; exact hbd ⟨j.1, by omega⟩
    · intro j t ht1 ht2
      rw [hstart_eq j] at ht1 ht2
      have hrec_j : seq (⟨j.1, by omega⟩ : Fin m).succ =
          seq ⟨j.1, by omega⟩ + Lstep - ks ⟨j.1, by omega⟩ := hrec ⟨j.1, by omega⟩
      have hle_j := hk'_le_ks j
      have ht1' : seq (⟨j.1, by omega⟩ : Fin m).succ < t := by omega
      exact hmax ⟨j.1, by omega⟩ t ht1' ht2
  refine ⟨m, seq, hm_pos, h0, hocc, ?_, hstop, hle, ?_⟩
  · intro j; have hrec_j := hrec j; have hks_j := hks j; omega
  · have hlast := hseq_eq m le_rfl
    have hfil : Finset.univ.filter (fun i : Fin m ↦ i.1 < m) = Finset.univ := by ext i; simp
    rw [hfil] at hlast
    change seq (Fin.last m) + ∑ i : Fin m, ks i = m * Lstep at hlast; omega

end GreedyCombinatorics

end ProbabilityTheory
