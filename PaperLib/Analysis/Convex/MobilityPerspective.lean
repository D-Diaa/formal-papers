module

public import PaperLib.Algebra.VectorLattice.Means
public import PaperLib.Analysis.Convex.BenamouBrenier
public import PaperLib.Analysis.Real.LogarithmicMean
public import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Convex.EffectiveDomain

/-! # Mobility-Weighted Perspective Functionals, Concave Means, and Quadratic Resolvent Duality
Convex analysis (`vectorPerspective`, `mobilityPerspective`, `strongConvexOn_add_mul_norm_sub_sq`,
`strongConvexOn_add_norm_sub_sq_div`, `eq_of_isMinOn_of_strictConvexOn`, proximal duality, means)
under standard Lean axioms.
-/

public section
noncomputable section
open scoped NNReal RealInnerProductSpace
namespace Convex
open TauCeti Filter Set Topology
private lemma lsc_of_isClosed_epi {X : Type*} [TopologicalSpace X] {φ : X → EReal}
    (hbot : ∀ x, φ x ≠ ⊥) (hc : IsClosed {q : X × ℝ | φ q.1 ≤ q.2}) : LowerSemicontinuous φ :=
  lowerSemicontinuous_iff_isClosed_preimage.2 fun y ↦ by induction y with
  | top => simp | bot => rw [show φ ⁻¹' Iic ⊥ = ∅ by ext x; simp [hbot x]]; exact isClosed_empty
  | coe r => exact hc.preimage (continuous_id.prodMk continuous_const)
/-! ### 1. Vector quadratic-over-scalar perspective -/
section VectorPerspectiveGroup
variable {E : Type*} [NormedAddCommGroup E]
/-- Vector quadratic-over-scalar perspective `‖v‖ ^ 2 / t` (`0 < t`), `0` at `(0, 0)`, else `⊤`. -/
def vectorPerspective (v : E) (t : ℝ) : EReal := by classical
  exact if 0 < t then ((‖v‖ ^ 2 / t : ℝ) : EReal) else if v = 0 ∧ t = 0 then (0 : EReal) else ⊤

theorem vectorPerspective_def (v : E) (t : ℝ) : vectorPerspective v t = by classical exact
    if 0 < t then ((‖v‖ ^ 2 / t : ℝ) : EReal) else if v = 0 ∧ t = 0 then (0 : EReal) else ⊤ := (rfl)

@[simp, grind =] theorem vectorPerspective_of_pos (v : E) {t : ℝ} (ht : 0 < t) :
    vectorPerspective v t = ((‖v‖ ^ 2 / t : ℝ) : EReal) := by rw [vectorPerspective_def]; simp [ht]

@[grind =] theorem vectorPerspective_zero_zero : vectorPerspective (0 : E) 0 = 0 := by
  rw [vectorPerspective_def]; simp

@[simp, grind =] theorem vectorPerspective_of_neg (v : E) {t : ℝ} (ht : t < 0) :
    vectorPerspective v t = ⊤ := by rw [vectorPerspective_def]; simp [not_lt.2 ht.le, ht.ne]

@[simp, grind =] theorem vectorPerspective_of_ne_zero_zero {v : E} (hv : v ≠ 0) :
    vectorPerspective v 0 = ⊤ := by rw [vectorPerspective_def]; simp [hv]

@[simp, grind =] theorem vectorPerspective_zero_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    vectorPerspective (0 : E) t = 0 := by
  rcases eq_or_lt_of_le ht with rfl | h; exacts [vectorPerspective_zero_zero, by simp [h]]

theorem vectorPerspective_one (v : E) : vectorPerspective v 1 = ((‖v‖ ^ 2 : ℝ) : EReal) := by
  rw [vectorPerspective_of_pos v zero_lt_one, div_one]

theorem vectorPerspective_toReal_of_pos (v : E) {t : ℝ} (ht : 0 < t) :
    (vectorPerspective v t).toReal = ‖v‖ ^ 2 / t := by rw [vectorPerspective_of_pos v ht]; rfl

theorem vectorPerspective_neg_fst (v : E) (t : ℝ) :
    vectorPerspective (-v) t = vectorPerspective v t := by
  rw [vectorPerspective_def, vectorPerspective_def]; split_ifs <;> simp_all [norm_neg]

@[simp] theorem vectorPerspective_ne_bot (v : E) (t : ℝ) : vectorPerspective v t ≠ ⊥ := by
  rw [vectorPerspective_def]; split_ifs <;> simp

@[simp] theorem vectorPerspective_ne_top_iff (v : E) (t : ℝ) : vectorPerspective v t ≠ ⊤ ↔
    0 < t ∨ (v = 0 ∧ t = 0) := by rw [vectorPerspective_def]; split_ifs <;> simp [*]

theorem vectorPerspective_eq_top_iff (v : E) (t : ℝ) : vectorPerspective v t = ⊤ ↔ t < 0 ∨
    (v ≠ 0 ∧ t = 0) := by rw [← not_iff_not, ← ne_eq, vectorPerspective_ne_top_iff]; grind

theorem isProper_vectorPerspective : IsProper (fun p : E × ℝ ↦ vectorPerspective p.1 p.2) :=
  isProper_iff.2 ⟨fun p ↦ vectorPerspective_ne_bot p.1 p.2, (0, 0), by simp⟩

theorem isProper_vectorPerspective_fst {t : ℝ} (ht : 0 ≤ t) : IsProper (fun v : E ↦
    vectorPerspective v t) := isProper_iff.2 ⟨fun v ↦ vectorPerspective_ne_bot v t, 0, by simp [ht]⟩

theorem vectorPerspective_nonneg (v : E) (t : ℝ) : 0 ≤ vectorPerspective v t := by
  rw [vectorPerspective_def]; split_ifs with h; exacts [by simp [div_nonneg, h.le], le_rfl, le_top]

theorem vectorPerspective_antitone_snd (v : E) : Antitone (fun t : ℝ ↦ vectorPerspective v t) := by
  intro t₁ t₂ ht; dsimp only; rcases lt_trichotomy t₁ 0 with ht₁ | rfl | ht₁; · simp [ht₁]
  · by_cases hv : v = 0 <;> simp [hv, ht]
  · simpa [ht₁, ht₁.trans_le ht] using div_le_div_of_nonneg_left (sq_nonneg _) ht₁ ht

theorem vectorPerspective_add_le (v₁ v₂ : E) (t₁ t₂ : ℝ) : vectorPerspective (v₁ + v₂) (t₁ + t₂) ≤
    vectorPerspective v₁ t₁ + vectorPerspective v₂ t₂ := by
  by_cases h₁ : vectorPerspective v₁ t₁ = ⊤; · simp [h₁, EReal.top_add_of_ne_bot]
  by_cases h₂ : vectorPerspective v₂ t₂ = ⊤; · simp [h₂, EReal.add_top_of_ne_bot]
  rcases (vectorPerspective_ne_top_iff v₁ t₁).1 h₁ with ht₁ | ⟨rfl, rfl⟩ <;>
    rcases (vectorPerspective_ne_top_iff v₂ t₂).1 h₂ with ht₂ | ⟨rfl, rfl⟩ <;> try simp
  rw [vectorPerspective_of_pos _ (add_pos ht₁ ht₂), vectorPerspective_of_pos _ ht₁,
    vectorPerspective_of_pos _ ht₂, ← EReal.coe_add, EReal.coe_le_coe_iff,
    div_add_div _ _ ht₁.ne' ht₂.ne', div_le_div_iff₀ (add_pos ht₁ ht₂) (mul_pos ht₁ ht₂)]
  have hsq : ‖v₁ + v₂‖ ^ 2 ≤ (‖v₁‖ + ‖v₂‖) ^ 2 := by gcongr; exact norm_add_le v₁ v₂
  nlinarith [sq_nonneg (‖v₁‖ * t₂ - ‖v₂‖ * t₁), mul_pos ht₁ ht₂]

theorem vectorPerspective_le_coe_iff {v : E} {t s : ℝ} : vectorPerspective v t ≤ (s : EReal) ↔
    0 ≤ t ∧ 0 ≤ s ∧ ‖v‖ ^ 2 ≤ t * s := by
  refine ⟨fun hle ↦ ?_, fun ⟨ht, hs, hc⟩ ↦ ?_⟩
  · rcases (vectorPerspective_ne_top_iff v t).1 (ne_top_of_le_ne_top (EReal.coe_ne_top s) hle)
      with ht | ⟨rfl, rfl⟩; swap; · simpa using hle
    rw [vectorPerspective_of_pos v ht, EReal.coe_le_coe_iff, div_le_iff₀ ht] at hle
    exact ⟨ht.le, by nlinarith [sq_nonneg ‖v‖], by linarith⟩
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simpa [norm_eq_zero.1 (by nlinarith [hc, norm_nonneg v])] using hs
    · rw [vectorPerspective_of_pos v ht_pos, EReal.coe_le_coe_iff, div_le_iff₀ ht_pos]; linarith

theorem mem_epigraph_vectorPerspective_iff {v : E} {t s : ℝ} : ((v, t), s) ∈ {q : (E × ℝ) × ℝ |
    vectorPerspective q.1.1 q.1.2 ≤ q.2} ↔ 0 ≤ t ∧ 0 ≤ s ∧ ‖v‖ ^ 2 ≤ t * s :=
  vectorPerspective_le_coe_iff

theorem isClosed_epigraph_vectorPerspective : IsClosed {q : (E × ℝ) × ℝ |
    vectorPerspective q.1.1 q.1.2 ≤ q.2} := by
  convert (((isClosed_Ici (a := (0 : ℝ))).preimage (continuous_snd.comp (continuous_fst
    (X := E × ℝ) (Y := ℝ)))).inter ((isClosed_Ici (a := (0 : ℝ))).preimage
    continuous_snd)).inter (isClosed_le ((continuous_norm.comp (continuous_fst.comp
    continuous_fst)).pow 2) ((continuous_snd.comp continuous_fst).mul continuous_snd)) using 1
  ext ⟨⟨v, t⟩, s⟩; simpa [and_assoc] using vectorPerspective_le_coe_iff (v := v) (t := t) (s := s)

theorem lowerSemicontinuous_vectorPerspective : LowerSemicontinuous (fun p : E × ℝ ↦
    vectorPerspective p.1 p.2) :=
  lsc_of_isClosed_epi (fun _ ↦ vectorPerspective_ne_bot _ _) isClosed_epigraph_vectorPerspective

theorem lowerSemicontinuous_vectorPerspective_fst (t : ℝ) : LowerSemicontinuous (fun v : E ↦
    vectorPerspective v t) :=
  lowerSemicontinuous_vectorPerspective.comp (continuous_id.prodMk continuous_const)

theorem vectorPerspective_smul [NormedSpace ℝ E] {c : ℝ} (hc : 0 < c) (v : E) (t : ℝ) :
    vectorPerspective (c • v) (c * t) = (c : EReal) * vectorPerspective v t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp [mul_neg_of_pos_of_neg hc ht, ht, EReal.coe_mul_top_of_pos hc]
  · by_cases hv : v = 0 <;> simp [hv, smul_ne_zero hc.ne', EReal.coe_mul_top_of_pos hc]
  · rw [vectorPerspective_of_pos _ (mul_pos hc ht), vectorPerspective_of_pos _ ht, ← EReal.coe_mul]
    congr 1; rw [norm_smul, Real.norm_of_nonneg hc.le, mul_pow]; field_simp [hc.ne', ht.ne']

theorem convex_epigraph_vectorPerspective [NormedSpace ℝ E] : Convex ℝ {q : (E × ℝ) × ℝ |
    vectorPerspective q.1.1 q.1.2 ≤ q.2} := by
  rintro ⟨⟨v₁, t₁⟩, s₁⟩ h₁ ⟨⟨v₂, t₂⟩, s₂⟩ h₂ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos; · rw [zero_add] at hab; simpa [hab] using h₂
  rcases eq_or_lt_of_le hb with rfl | hb_pos; · rw [add_zero] at hab; simpa [hab] using h₁
  refine (vectorPerspective_add_le (a • v₁) (b • v₂) (a * t₁) (b * t₂)).trans ?_
  simpa only [vectorPerspective_smul ha_pos, vectorPerspective_smul hb_pos, mem_ofPred_eq,
    Prod.snd_add, Prod.smul_snd, smul_eq_mul, ← EReal.coe_mul, ← EReal.coe_add] using
    add_le_add (mul_le_mul_of_nonneg_left h₁ (EReal.coe_nonneg.2 ha))
      (mul_le_mul_of_nonneg_left h₂ (EReal.coe_nonneg.2 hb))

theorem convex_epigraph_vectorPerspective_fst [NormedSpace ℝ E] (t : ℝ) : Convex ℝ {q : E × ℝ |
    vectorPerspective q.1 t ≤ q.2} := fun ⟨v₁, s₁⟩ h₁ ⟨v₂, s₂⟩ h₂ a b ha hb hab ↦ by
  simpa [show a * t + b * t = t by linear_combination t * hab] using
    convex_epigraph_vectorPerspective (x := ((v₁, t), s₁)) h₁ (y := ((v₂, t), s₂)) h₂ ha hb hab
end VectorPerspectiveGroup
theorem vectorPerspective_real_eq_benamouBrenierPerspective (y t : ℝ) : vectorPerspective y t =
    benamouBrenierPerspective 0 1 (t, |y|) := by
  rcases lt_trichotomy t 0 with ht | rfl | ht; exacts [by simp [ht],
    by by_cases hy : y = 0 <;> simp [hy, abs_pos.2], by simp [ht, Real.norm_eq_abs, sq_abs]]
/-! ### 2. Concave mobility composition, shifted resolvent energy, and proximal uniqueness -/
section MobilityComposition
variable {E F : Type*} [NormedAddCommGroup E]
/-- Extended mobility perspective `(v, ρ) ↦ if ρ ∈ C then vectorPerspective v (V ρ) else ⊤`. -/
def mobilityPerspective (C : Set F) (V : F → ℝ) (v : E) (ρ : F) : EReal := by
  classical exact if ρ ∈ C then vectorPerspective v (V ρ) else ⊤

theorem mobilityPerspective_def (C : Set F) [DecidablePred (· ∈ C)] (V : F → ℝ) (v : E) (ρ : F) :
    mobilityPerspective C V v ρ = if ρ ∈ C then vectorPerspective v (V ρ) else ⊤ := by
  dsimp [mobilityPerspective]; split_ifs <;> simp

@[simp, grind =] theorem mobilityPerspective_of_mem {C : Set F} (V : F → ℝ) (v : E) {ρ : F}
    (hρ : ρ ∈ C) : mobilityPerspective C V v ρ = vectorPerspective v (V ρ) := by
  classical rw [mobilityPerspective_def, ite_eq_left hρ]

@[simp, grind =] theorem mobilityPerspective_of_notMem {C : Set F} (V : F → ℝ) (v : E) {ρ : F}
    (hρ : ρ ∉ C) : mobilityPerspective C V v ρ = ⊤ := by
  classical rw [mobilityPerspective_def, ite_eq_right hρ]

@[simp] theorem mobilityPerspective_ne_bot (C : Set F) (V : F → ℝ) (v : E) (ρ : F) :
    mobilityPerspective C V v ρ ≠ ⊥ := by by_cases hρ : ρ ∈ C <;> simp [hρ]

theorem isProper_mobilityPerspective {C : Set F} {V : F → ℝ} (hC : C.Nonempty)
    (hVnn : ∀ ρ ∈ C, 0 ≤ V ρ) : IsProper (fun p : E × F ↦ mobilityPerspective C V p.1 p.2) :=
  let ⟨ρ₀, hρ₀⟩ := hC; isProper_iff.2 ⟨fun p ↦ mobilityPerspective_ne_bot C V p.1 p.2,
    (0, ρ₀), by simp [hρ₀, hVnn ρ₀ hρ₀]⟩

theorem isClosed_epigraph_mobilityPerspective [TopologicalSpace F] {C : Set F} {V : F → ℝ}
    (hC : IsClosed C) (hV : ContinuousOn V C) : IsClosed {q : (E × F) × ℝ |
    mobilityPerspective C V q.1.1 q.1.2 ≤ q.2} := by
  have hg : ContinuousOn (fun q : (E × F) × ℝ ↦ ((q.1.1, V q.1.2), q.2))
      ((fun q : (E × F) × ℝ ↦ q.1.2) ⁻¹' C) := by fun_prop (disch := exact fun _ h ↦ h)
  convert hg.preimage_isClosed_of_isClosed (hC.preimage (by fun_prop))
    isClosed_epigraph_vectorPerspective using 1; ext ⟨⟨v, ρ⟩, s⟩
  by_cases hρ : ρ ∈ C <;> simp [hρ]

theorem lowerSemicontinuous_mobilityPerspective [TopologicalSpace F] {C : Set F} {V : F → ℝ}
    (hC : IsClosed C) (hV : ContinuousOn V C) : LowerSemicontinuous (fun p : E × F ↦
    mobilityPerspective C V p.1 p.2) := lsc_of_isClosed_epi
  (fun p ↦ mobilityPerspective_ne_bot C V p.1 p.2) (isClosed_epigraph_mobilityPerspective hC hV)
section
variable [NormedSpace ℝ E] [AddCommMonoid F] [Module ℝ F]
theorem convex_epigraph_mobilityPerspective {C : Set F} {V : F → ℝ} (hV : ConcaveOn ℝ C V) :
    Convex ℝ {q : (E × F) × ℝ | mobilityPerspective C V q.1.1 q.1.2 ≤ q.2} := by
  rintro ⟨⟨v₁, ρ₁⟩, s₁⟩ h₁ ⟨⟨v₂, ρ₂⟩, s₂⟩ h₂ a b ha hb hab; simp only [mem_ofPred_eq] at h₁ h₂ ⊢
  have hρ₁ : ρ₁ ∈ C := by_contra fun h ↦ by simp [h] at h₁
  have hρ₂ : ρ₂ ∈ C := by_contra fun h ↦ by simp [h] at h₂
  simp only [mobilityPerspective_of_mem V _ hρ₁, mobilityPerspective_of_mem V _ hρ₂,
    Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h₁ h₂ ⊢
  rw [mobilityPerspective_of_mem V _ (hV.1 hρ₁ hρ₂ ha hb hab)]
  refine (vectorPerspective_antitone_snd _ (hV.2 hρ₁ hρ₂ ha hb hab)).trans ?_
  simpa [smul_eq_mul] using convex_epigraph_vectorPerspective (x := ((v₁, V ρ₁), s₁)) h₁
    (y := ((v₂, V ρ₂), s₂)) h₂ ha hb hab

theorem convex_epigraph_ite_vectorPerspective {C : Set F} [DecidablePred (· ∈ C)] {V : F → ℝ}
    (hV : ConcaveOn ℝ C V) : Convex ℝ {q : (E × F) × ℝ | (if q.1.2 ∈ C then
    vectorPerspective q.1.1 (V q.1.2) else ⊤) ≤ q.2} := by
  convert convex_epigraph_mobilityPerspective (E := E) hV using 3 with q
  rw [← mobilityPerspective_def]

theorem convexOn_norm_sq_div {C : Set F} {V : F → ℝ} (hV : ConcaveOn ℝ C V)
    (hVpos : ∀ ρ ∈ C, 0 < V ρ) : ConvexOn ℝ (univ ×ˢ C) (fun p : E × F ↦ ‖p.1‖ ^ 2 / V p.2) :=
  ⟨convex_univ.prod hV.1, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ by
    simpa [hV.1 hp₁.2 hp₂.2 ha hb hab, hVpos _ (hV.1 hp₁.2 hp₂.2 ha hb hab), smul_eq_mul,
      ← EReal.coe_mul, ← EReal.coe_add] using convex_epigraph_mobilityPerspective hV
      (x := (p₁, ‖p₁.1‖ ^ 2 / V p₁.2)) (by simp [hp₁.2, hVpos p₁.2 hp₁.2])
      (y := (p₂, ‖p₂.1‖ ^ 2 / V p₂.2)) (by simp [hp₂.2, hVpos p₂.2 hp₂.2]) ha hb hab⟩

theorem convexOn_norm_sq_div_add {C : Set F} {V : F → ℝ} {r : ℝ} (hr : 0 < r)
    (hV : ConcaveOn ℝ C V) (hVnn : ∀ ρ ∈ C, 0 ≤ V ρ) : ConvexOn ℝ (univ ×ˢ C) (fun p : E × F ↦
    ‖p.1‖ ^ 2 / (r + V p.2)) := convexOn_norm_sq_div ((concaveOn_const r hV.1).add hV) fun ρ hρ ↦
  add_pos_of_pos_of_nonneg hr (hVnn ρ hρ)
end
theorem convexOn_shiftedMobilityEnergy [AddCommMonoid F] [Module ℝ F] {C : Set F} {V : F → ℝ}
    {r : ℝ} (hr : 0 < r) (hV : ConcaveOn ℝ C V) (hVnn : ∀ ρ ∈ C, 0 ≤ V ρ) (v : E) :
    ConvexOn ℝ C (fun ρ ↦ r ^ 2 * ‖v‖ ^ 2 / (r + V ρ)) :=
  ⟨hV.1, fun ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab ↦ by
    simpa [show a * (r * ‖v‖) + b * (r * ‖v‖) = r * ‖v‖ by linear_combination (r * ‖v‖) * hab,
      Real.norm_eq_abs, sq_abs, mul_pow, smul_eq_mul] using (convexOn_norm_sq_div_add (E := ℝ)
      hr hV hVnn).2 (x := (r * ‖v‖, ρ₁)) ⟨mem_univ _, hρ₁⟩ (y := (r * ‖v‖, ρ₂)) ⟨mem_univ _, hρ₂⟩
      ha hb hab⟩
end MobilityComposition
section StrongConvexityAndProx
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
theorem strongConvexOn_add_mul_norm_sub_sq {C : Set F} {f : F → ℝ} (hf : ConvexOn ℝ C f)
    (c : ℝ) (ρBar : F) : StrongConvexOn C (2 * c) (fun ρ ↦ f ρ + c * ‖ρ - ρBar‖ ^ 2) :=
  have haff : ConvexOn ℝ C (fun ρ : F ↦ -2 * c * ⟪ρ, ρBar⟫ + c * ‖ρBar‖ ^ 2) := ⟨hf.1, fun _ _ _
    _ _ _ _ _ hab ↦ le_of_eq <| by
      simp only [smul_eq_mul, inner_add_left, real_inner_smul_left]
      linear_combination -(c * ‖ρBar‖ ^ 2) * hab⟩
  strongConvexOn_iff_convex.2 <| (hf.add haff).congr fun ρ _ ↦ by
    dsimp only [Pi.add_apply]; rw [norm_sub_sq_real]; ring

theorem strongConvexOn_add_norm_sub_sq_div {C : Set F} {f : F → ℝ} (hf : ConvexOn ℝ C f)
    (r : ℝ) (ρBar : F) : StrongConvexOn C (2 / r) (fun ρ ↦ f ρ + ‖ρ - ρBar‖ ^ 2 / r) := by
  simpa only [div_eq_mul_inv, mul_comm _ r⁻¹] using strongConvexOn_add_mul_norm_sub_sq hf r⁻¹ ρBar

theorem strictConvexOn_add_norm_sub_sq_div {C : Set F} {f : F → ℝ} (hf : ConvexOn ℝ C f)
    {r : ℝ} (hr : 0 < r) (ρBar : F) : StrictConvexOn ℝ C (fun ρ ↦ f ρ + ‖ρ - ρBar‖ ^ 2 / r) :=
  (strongConvexOn_add_norm_sub_sq_div hf r ρBar).strictConvexOn (div_pos zero_lt_two hr)
end StrongConvexityAndProx
theorem eq_of_isMinOn_of_strictConvexOn {F : Type*} [AddCommMonoid F] [Module ℝ F] {C : Set F}
    {g : F → ℝ} (hg : StrictConvexOn ℝ C g) {x y : F} (hx : x ∈ C) (hy : y ∈ C)
    (hminx : IsMinOn g C x) (hminy : IsMinOn g C y) : x = y := by
  by_contra hxy; have h2 : (0 : ℝ) < 2⁻¹ := by norm_num
  have hlt := hg.2 hx hy hxy h2 h2 (by norm_num); simp only [smul_eq_mul] at hlt
  linarith [isMinOn_iff.1 hminx _ (hg.1 hx hy h2.le h2.le (by norm_num)), isMinOn_iff.1 hminy _ hx]

theorem eq_of_isMinOn_of_strongConvexOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : Set F} {m : ℝ} {g : F → ℝ} (hm : 0 < m) (hg : StrongConvexOn C m g) {x y : F}
    (hx : x ∈ C) (hy : y ∈ C) (hminx : IsMinOn g C x) (hminy : IsMinOn g C y) : x = y :=
  eq_of_isMinOn_of_strictConvexOn (hg.strictConvexOn hm) hx hy hminx hminy

theorem existsUnique_isMinOn_Ici_add_sq_div {f : ℝ → ℝ} (hf_conv : ConvexOn ℝ (Ici (0 : ℝ)) f)
    (hf_cont : ContinuousOn f (Ici (0 : ℝ))) {r : ℝ} (hr : 0 < r) (b : ℝ) : ∃! ρStar : ℝ,
    ρStar ∈ Ici (0 : ℝ) ∧ IsMinOn (fun ρ ↦ f ρ + (ρ - b) ^ 2 / r) (Ici (0 : ℝ)) ρStar := by
  let g : ℝ → ℝ := fun ρ ↦ f ρ + (ρ - b) ^ 2 / r; let R := max 1 (2 * b - r * (f 1 - f 0))
  have hR1 : 1 ≤ R := le_max_left _ _
  obtain ⟨ρStar, hρIcc, hρmin⟩ := isCompact_Icc.exists_isMinOn (f := g)
    (nonempty_Icc.2 (zero_le_one.trans hR1)) ((hf_cont.mono Icc_subset_Ici_self).add
      (((continuous_id.sub continuous_const).pow 2).div_const r).continuousOn)
  have hmin : IsMinOn g (Ici (0 : ℝ)) ρStar := fun ρ hρ ↦ by
    rcases le_or_gt ρ R with hle | hgt; · exact hρmin ⟨hρ, hle⟩
    have hc := hf_conv.secant_mono_aux1 (mem_Ici.2 le_rfl) hρ zero_lt_one (hR1.trans_lt hgt)
    have hrg : 0 ≤ r * (g ρ - g 0) := by
      nlinarith [mem_Ici.1 hρ, le_max_right (1 : ℝ) (2 * b - r * (f 1 - f 0)),
        show r * (g ρ - g 0) = r * (f ρ - f 0 - ρ * (f 1 - f 0)) +
          ρ * (ρ + r * (f 1 - f 0) - 2 * b) by simp only [g]; field_simp [hr.ne']; ring]
    exact (hρmin ⟨le_rfl, zero_le_one.trans hR1⟩).trans
      (by linarith [nonneg_of_mul_nonneg_right hrg hr])
  exact ⟨ρStar, ⟨hρIcc.1, hmin⟩, fun ρ ⟨hρ, hρ_min⟩ ↦ eq_of_isMinOn_of_strongConvexOn
    (div_pos zero_lt_two hr) (by simpa [g, Real.norm_eq_abs, sq_abs] using
      strongConvexOn_add_norm_sub_sq_div hf_conv r b) hρ hρIcc.1 hρ_min hmin⟩
/-! ### 3. Legendre–Fenchel conjugate and exact proximal minimization identity -/
section ConjugateAndProximal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "hVP " t:arg => (fun m : E ↦ ((2⁻¹ : ℝ) : EReal) * vectorPerspective m t)
private lemma half_vp_facts {t : ℝ} (ht : 0 ≤ t) :
    IsProper (hVP t) ∧ Convex ℝ {q : E × ℝ | (hVP t) q.1 ≤ q.2} ∧ LowerSemicontinuous (hVP t) := by
  have heq : hVP t = fun m ↦ vectorPerspective ((2⁻¹ : ℝ) • m) (2⁻¹ * t) :=
    funext fun m ↦ (vectorPerspective_smul (inv_pos.2 zero_lt_two) m t).symm
  exact ⟨heq ▸ isProper_iff.2 ⟨fun _ ↦ vectorPerspective_ne_bot _ _, 0, by simp [show 0 ≤ 2⁻¹ * t
    by positivity]⟩, (convex_epigraph_coe_mul_iff (inv_pos.2 zero_lt_two)
    (fun m : E ↦ vectorPerspective m t)).2 (convex_epigraph_vectorPerspective_fst t), heq ▸
    lowerSemicontinuous_vectorPerspective.comp
    ((continuous_const.smul continuous_id).prodMk continuous_const)⟩

theorem fenchelConjugate_half_vectorPerspective {t : ℝ} (ht : 0 ≤ t) (mStar : E) :
    fenchelConjugate (innerₗ E) (hVP t) mStar = (((t / 2) * ‖mStar‖ ^ 2 : ℝ) : EReal) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [zero_div, zero_mul, EReal.coe_zero]; refine le_antisymm
      (fenchelConjugate_le (innerₗ E) fun m ↦ by
        by_cases hm : m = 0 <;> simp [hm, EReal.coe_mul_top_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)])
      (by simpa using sub_le_fenchelConjugate (innerₗ E) (hVP 0) 0 mStar)
  · refine le_antisymm (fenchelConjugate_le (innerₗ E) fun m ↦ ?_) ?_
    · rw [vectorPerspective_of_pos m ht_pos, ← EReal.coe_mul, ← EReal.coe_sub,
        EReal.coe_le_coe_iff, innerₗ_apply_apply]
      linarith [real_inner_le_norm m mStar, show 0 ≤ (‖m‖ - t * ‖mStar‖) ^ 2 / (2 * t) by
        positivity, show (t / 2) * ‖mStar‖ ^ 2 - (‖m‖ * ‖mStar‖ - 2⁻¹ * (‖m‖ ^ 2 / t)) =
        (‖m‖ - t * ‖mStar‖) ^ 2 / (2 * t) by field_simp [ht_pos.ne']; ring]
    · simpa [vectorPerspective_of_pos _ ht_pos, ← EReal.coe_mul, ← EReal.coe_sub,
        innerₗ_apply_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg ht_pos.le, mul_pow, show t * ‖mStar‖ ^ 2 - 2⁻¹ * (t ^ 2 *
        ‖mStar‖ ^ 2 / t) = (t / 2) * ‖mStar‖ ^ 2 by field_simp [ht_pos.ne']; ring] using
        sub_le_fenchelConjugate (innerₗ E) (hVP t) (t • mStar) mStar

theorem half_vectorPerspective_add_proximal_identity {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (mBar m : E) : ‖m‖ ^ 2 / (2 * t) + (2 * r)⁻¹ * ‖m - r • mBar‖ ^ 2 = (r ^ 2 / (2 * (r + t))) *
    ‖mBar‖ ^ 2 + ((r + t) / (2 * r * t)) * ‖m - (r * t / (r + t)) • mBar‖ ^ 2 := by
  have hrt := add_pos hr ht; simp only [norm_sub_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (by positivity : 0 ≤ r * t / (r + t)),
    mul_pow]; field_simp [hr.ne', ht.ne', hrt.ne']; ring

theorem sub_inv_smul_opt_eq {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (mBar : E) :
    mBar - r⁻¹ • ((r * t / (r + t)) • mBar) = (r / (r + t)) • mBar := by
  have hrt := add_pos_of_pos_of_nonneg hr ht; rw [smul_smul]; nth_rw 1 [← one_smul ℝ mBar]
  rw [← sub_smul]; congr 1; field_simp [hr.ne', hrt.ne']; ring

theorem half_vectorPerspective_add_proximal_eq_at_opt {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    (mBar : E) : ((2⁻¹ : ℝ) : EReal) * vectorPerspective ((r * t / (r + t)) • mBar) t +
      (((2 * r)⁻¹ * ‖(r * t / (r + t)) • mBar - r • mBar‖ ^ 2 : ℝ) : EReal) =
      (((r ^ 2 / (2 * (r + t))) * ‖mBar‖ ^ 2 : ℝ) : EReal) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [norm_smul, Real.norm_of_nonneg hr.le, mul_pow]; norm_cast; ring
  · rw [vectorPerspective_of_pos _ ht_pos, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff,
      ← sub_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs]
    have hrt := add_pos hr ht_pos; field_simp [hr.ne', ht_pos.ne', hrt.ne']; ring

theorem half_vectorPerspective_add_proximal_lt {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (mBar : E)
    {m : E} (hm : m ≠ (r * t / (r + t)) • mBar) : ((2⁻¹ : ℝ) : EReal) *
      vectorPerspective ((r * t / (r + t)) • mBar) t + (((2 * r)⁻¹ * ‖(r * t / (r + t)) • mBar -
      r • mBar‖ ^ 2 : ℝ) : EReal) < ((2⁻¹ : ℝ) : EReal) * vectorPerspective m t +
      (((2 * r)⁻¹ * ‖m - r • mBar‖ ^ 2 : ℝ) : EReal) := by
  rw [half_vectorPerspective_add_proximal_eq_at_opt hr ht mBar]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [vectorPerspective_of_ne_zero_zero (by simpa using hm), EReal.coe_mul_top_of_pos
      (inv_pos.2 zero_lt_two), EReal.top_add_coe, EReal.coe_lt_top]
  · rw [vectorPerspective_of_pos m ht_pos, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    have hpos : 0 < ((r + t) / (2 * r * t)) * ‖m - (r * t / (r + t)) • mBar‖ ^ 2 := mul_pos
      (by positivity) (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hm)))
    linarith [half_vectorPerspective_add_proximal_identity hr ht_pos mBar m,
      show (2⁻¹ : ℝ) * (‖m‖ ^ 2 / t) = ‖m‖ ^ 2 / (2 * t) by ring]

theorem half_vectorPerspective_add_proximal_le {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (mBar m : E) :
    ((2⁻¹ : ℝ) : EReal) * vectorPerspective ((r * t / (r + t)) • mBar) t + (((2 * r)⁻¹ *
      ‖(r * t / (r + t)) • mBar - r • mBar‖ ^ 2 : ℝ) : EReal) ≤ ((2⁻¹ : ℝ) : EReal) *
      vectorPerspective m t + (((2 * r)⁻¹ * ‖m - r • mBar‖ ^ 2 : ℝ) : EReal) := by
  by_cases hm : m = (r * t / (r + t)) • mBar
  exacts [by rw [hm], (half_vectorPerspective_add_proximal_lt hr ht mBar hm).le]

theorem proximalMap_half_vectorPerspective [CompleteSpace E] {r : ℝ≥0} (hr : 0 < r)
    {t : ℝ} (ht : 0 ≤ t) (mBar : E) :
    proximalMap (hVP t) r ((r : ℝ) • mBar) = ((r : ℝ) * t / ((r : ℝ) + t)) • mBar := by
  rcases half_vp_facts (E := E) ht with ⟨hp, hc, hl⟩
  refine ((eq_proximalMap_iff_mem_moreauYosidaResolvent hp hc hl hr).2 ?_).symm
  rw [mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]; intro m
  simpa only [coe_edist_sq_div_eq_coe_dist_sq_div hr, dist_eq_norm, norm_sub_rev ((r : ℝ) • mBar),
    ← div_eq_inv_mul] using half_vectorPerspective_add_proximal_le (NNReal.coe_pos.2 hr) ht mBar m

theorem moreauEnvelope_half_vectorPerspective [CompleteSpace E] {r : ℝ≥0} (hr : 0 < r) {t : ℝ}
    (ht : 0 ≤ t) (mBar : E) : moreauEnvelope (hVP t) r ((r : ℝ) • mBar) =
    ((r : ℝ) ^ 2 / (2 * ((r : ℝ) + t))) * ‖mBar‖ ^ 2 := by
  rcases half_vp_facts (E := E) ht with ⟨hp, hc, hl⟩
  have hopt := half_vectorPerspective_add_proximal_eq_at_opt (NNReal.coe_pos.2 hr) ht mBar
  have hfin : ((2⁻¹ : ℝ) : EReal) * vectorPerspective (((r : ℝ) * t / ((r : ℝ) + t)) • mBar) t ≠
      ⊤ := fun htop ↦ by rw [htop, EReal.top_add_coe] at hopt; exact EReal.top_ne_coe _ hopt
  rw [← EReal.coe_toReal hfin (hp.ne_bot _), ← EReal.coe_add, EReal.coe_eq_coe_iff] at hopt
  rw [moreauEnvelope_eq_toReal_add_div hp hc hl hr _, proximalMap_half_vectorPerspective hr ht mBar,
    norm_sub_rev ((r : ℝ) • mBar)]; simpa only [← div_eq_inv_mul] using hopt

theorem proximalMap_fenchelConjugate_half_vectorPerspective [CompleteSpace E] {r : ℝ≥0}
    (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) (mBar : E) : proximalMap (fenchelConjugate (innerₗ E)
    (hVP t)) r⁻¹ mBar = ((r : ℝ) / ((r : ℝ) + t)) • mBar := by
  have hr' : (0 : ℝ) < r := NNReal.coe_pos.2 hr; rcases half_vp_facts (E := E) ht with ⟨hp, hc, hl⟩
  have hdecomp := eq_proximalMap_add_smul_proximalMap_fenchelConjugate hp hc hl hr ((r : ℝ) • mBar)
  rw [proximalMap_half_vectorPerspective hr ht mBar, inv_smul_smul₀ hr'.ne'] at hdecomp
  refine smul_right_injective E hr'.ne' ?_; rw [← sub_inv_smul_opt_eq hr' ht mBar]
  simpa [smul_sub, smul_inv_smul₀ hr'.ne'] using eq_sub_of_add_eq' hdecomp.symm
end ConjugateAndProximal
/-! ### 4. Concave symmetric binary means -/
/-- Half-harmonic mean `a * b / (a + b)` on `0 ≤ a ∧ 0 ≤ b ∧ 0 < a + b`, extended by `0`. -/
def harmonicHalfMean (a b : ℝ) : ℝ := if 0 ≤ a ∧ 0 ≤ b ∧ 0 < a + b then a * b / (a + b) else 0

theorem harmonicHalfMean_def (a b : ℝ) : harmonicHalfMean a b =
    if 0 ≤ a ∧ 0 ≤ b ∧ 0 < a + b then a * b / (a + b) else 0 := (rfl)

@[simp, grind =] theorem harmonicHalfMean_of_nonneg_of_add_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) : harmonicHalfMean a b = a * b / (a + b) := by
  rw [harmonicHalfMean_def, ite_eq_left ⟨ha, hb, hab⟩]

@[simp, grind =] theorem harmonicHalfMean_of_neg_left {a : ℝ} (ha : a < 0) (b : ℝ) :
    harmonicHalfMean a b = 0 := by rw [harmonicHalfMean_def, ite_eq_right fun h ↦ not_le.2 ha h.1]

@[simp, grind =] theorem harmonicHalfMean_of_neg_right (a : ℝ) {b : ℝ} (hb : b < 0) :
    harmonicHalfMean a b = 0 := by rw [harmonicHalfMean_def, ite_eq_right fun h ↦ not_le.2 hb h.2.1]

@[simp, grind =] theorem harmonicHalfMean_zero_left (b : ℝ) : harmonicHalfMean 0 b = 0 := by
  rw [harmonicHalfMean_def]; split_ifs <;> simp

@[simp, grind =] theorem harmonicHalfMean_zero_right (a : ℝ) : harmonicHalfMean a 0 = 0 := by
  rw [harmonicHalfMean_def]; split_ifs <;> simp

theorem harmonicHalfMean_comm (a b : ℝ) : harmonicHalfMean a b = harmonicHalfMean b a := by
  simp only [harmonicHalfMean_def, add_comm a b, mul_comm a b, and_left_comm (a := 0 ≤ a)]

theorem harmonicHalfMean_nonneg (a b : ℝ) : 0 ≤ harmonicHalfMean a b := by
  rw [harmonicHalfMean_def]; split_ifs with h
  exacts [div_nonneg (mul_nonneg h.1 h.2.1) h.2.2.le, le_rfl]

theorem harmonicHalfMean_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < harmonicHalfMean a b := by
  rw [harmonicHalfMean_of_nonneg_of_add_pos ha.le hb.le (add_pos ha hb)]; positivity

theorem harmonicHalfMean_self {a : ℝ} (ha : 0 ≤ a) : harmonicHalfMean a a = a / 2 := by
  rcases eq_or_lt_of_le ha with rfl | hp; · simp
  rw [harmonicHalfMean_of_nonneg_of_add_pos ha ha (add_pos hp hp)]; field_simp [hp.ne']; ring

theorem harmonicHalfMean_smul {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) :
    harmonicHalfMean (c * a) (c * b) = c * harmonicHalfMean a b := by
  rcases eq_or_lt_of_le hc with rfl | hcp; · simp
  simp only [harmonicHalfMean_def, mul_nonneg_iff_of_pos_left hcp, ← mul_add,
    mul_pos_iff_of_pos_left hcp]; split_ifs with h <;> [field_simp [hcp.ne', h.2.2.ne']; simp]

theorem harmonicHalfMean_sub_eq_vectorPerspective {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a + b - 4 * harmonicHalfMean a b : ℝ) : EReal) = vectorPerspective (a - b) (a + b) := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | hab_pos
  · rw [show a = 0 by linarith, show b = 0 by linarith]; simp
  · rw [harmonicHalfMean_of_nonneg_of_add_pos ha hb hab_pos, vectorPerspective_of_pos (a - b)
      hab_pos, Real.norm_eq_abs, sq_abs, EReal.coe_eq_coe_iff]; field_simp [hab_pos.ne']; ring

theorem concaveOn_harmonicHalfMean : ConcaveOn ℝ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))
    (fun p : ℝ × ℝ ↦ harmonicHalfMean p.1 p.2) := ⟨(convex_Ici 0).prod (convex_Ici 0), by
  rintro ⟨a₁, b₁⟩ ⟨h1, h2⟩ ⟨a₂, b₂⟩ ⟨h3, h4⟩ s t hs ht hst; simp only [mem_Ici] at h1 h2 h3 h4
  have hepi := convex_epigraph_vectorPerspective (E := ℝ) (x := ((a₁ - b₁, a₁ + b₁), _))
    (harmonicHalfMean_sub_eq_vectorPerspective h1 h2).symm.le (y := ((a₂ - b₂, a₂ + b₂), _))
    (harmonicHalfMean_sub_eq_vectorPerspective h3 h4).symm.le hs ht hst
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hepi ⊢
  rw [show s * (a₁ - b₁) + t * (a₂ - b₂) = (s * a₁ + t * a₂) - (s * b₁ + t * b₂) by ring,
    show s * (a₁ + b₁) + t * (a₂ + b₂) = (s * a₁ + t * a₂) + (s * b₁ + t * b₂) by ring,
    ← harmonicHalfMean_sub_eq_vectorPerspective (by positivity) (by positivity),
    EReal.coe_le_coe_iff] at hepi; linarith⟩

theorem concaveOn_geomMean : ConcaveOn ℝ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))
    (fun p : ℝ × ℝ ↦ VectorLattice.geomMean p.1 p.2) := ⟨(convex_Ici 0).prod (convex_Ici 0), by
  rintro ⟨a₁, b₁⟩ ⟨h1, h2⟩ ⟨a₂, b₂⟩ ⟨h3, h4⟩ s t hs ht -; simp only [mem_Ici] at h1 h2 h3 h4
  simp only [smul_eq_mul, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd]
  rw [VectorLattice.geomMean_real h1 h2, VectorLattice.geomMean_real h3 h4,
    VectorLattice.geomMean_real (by positivity) (by positivity)]; refine Real.le_sqrt_of_sq_le ?_
  have hmul : √(a₁ * b₁) * √(a₂ * b₂) = √(a₁ * b₂) * √(a₂ * b₁) := by
    rw [← Real.sqrt_mul (mul_nonneg h1 h2), ← Real.sqrt_mul (mul_nonneg h1 h4)]; congr 1; ring
  have hcross : 2 * √(a₁ * b₁) * √(a₂ * b₂) ≤ a₁ * b₂ + a₂ * b₁ := by
    rw [mul_assoc, hmul]; nlinarith [sq_nonneg (√(a₁ * b₂) - √(a₂ * b₁)),
      Real.mul_self_sqrt (mul_nonneg h1 h4), Real.mul_self_sqrt (mul_nonneg h3 h2)]
  rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg h1 h2),
    Real.sq_sqrt (mul_nonneg h3 h4)]; nlinarith [mul_nonneg hs ht]⟩

theorem geomMean_le_add_div_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : VectorLattice.geomMean a b ≤
    (a + b) / 2 := by simpa [smul_eq_mul, div_eq_inv_mul] using VectorLattice.geomMean_le_avg ha hb

theorem two_mul_harmonicHalfMean_le_geomMean {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * harmonicHalfMean a b ≤ VectorLattice.geomMean a b := by
  rw [VectorLattice.geomMean_real ha hb]; rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | habp
  · rw [show a = 0 by linarith]; simp [hb]
  · rw [harmonicHalfMean_of_nonneg_of_add_pos ha hb habp, mul_div_assoc', div_le_iff₀ habp]
    have ham : 2 * √(a * b) ≤ a + b := by
      linarith [VectorLattice.geomMean_real ha hb, geomMean_le_add_div_two ha hb]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (a * b)) (sub_nonneg.2 ham),
      Real.mul_self_sqrt (mul_nonneg ha hb)]

theorem concaveOn_logarithmicMean_one : ConcaveOn ℝ (Ici (0 : ℝ))
    (fun x : ℝ ↦ Real.logarithmicMean x 1) := ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ by
  simpa [hab, Function.uncurry_apply_pair, smul_eq_mul] using Real.concaveOn_logarithmicMean.2
    (x := (x, 1)) ⟨hx, zero_le_one⟩ (y := (y, 1)) ⟨hy, zero_le_one⟩ ha hb hab⟩

theorem logarithmicMean_one_of_pos_ne {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    Real.logarithmicMean x 1 = (x - 1) / Real.log x := by
  rw [Real.logarithmicMean_of_pos_ne hx zero_lt_one hx1, Real.log_one, sub_zero]

/-! ### 5. Non-vacuity and sharpness witnesses -/

theorem exists_nontrivial_vectorPerspective_proximal_witness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] : ∃ v : E, v ≠ 0 ∧ vectorPerspective v 0 = ⊤ ∧
    0 < vectorPerspective v 1 ∧ 0 < fenchelConjugate (innerₗ E) (fun m ↦ ((2⁻¹ : ℝ) : EReal) *
    vectorPerspective m 1) v ∧ ((2⁻¹ : ℝ) : EReal) * vectorPerspective ((2⁻¹ : ℝ) • v) 1 +
    (((2 : ℝ)⁻¹ * ‖(2⁻¹ : ℝ) • v - v‖ ^ 2 : ℝ) : EReal) < ((2⁻¹ : ℝ) : EReal) *
    vectorPerspective (0 : E) 1 + (((2 : ℝ)⁻¹ * ‖(0 : E) - v‖ ^ 2 : ℝ) : EReal) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E); have hv_norm : 0 < ‖v‖ := norm_pos_iff.2 hv
  refine ⟨v, hv, vectorPerspective_of_ne_zero_zero hv, ?_, ?_, ?_⟩
  · rw [vectorPerspective_one, EReal.coe_pos]; positivity
  · rw [fenchelConjugate_half_vectorPerspective (E := E) zero_le_one v, EReal.coe_pos]; positivity
  · simpa [one_add_one_eq_two] using half_vectorPerspective_add_proximal_lt (r := (1 : ℝ))
      (t := (1 : ℝ)) zero_lt_one zero_le_one v (m := 0)
      (by simpa [one_add_one_eq_two] using (smul_ne_zero (by norm_num) hv).symm)

theorem harmonic_geom_log_arith_separation_witness : 2 * harmonicHalfMean 1 4 <
    VectorLattice.geomMean 1 4 ∧ VectorLattice.geomMean 1 4 < Real.logarithmicMean 1 4 ∧
    Real.logarithmicMean 1 4 < (1 + 4) / 2 ∧ (2⁻¹ : ℝ) * harmonicHalfMean 1 4 + (2⁻¹ : ℝ) *
    harmonicHalfMean 4 1 < harmonicHalfMean ((2⁻¹ : ℝ) * 1 + (2⁻¹ : ℝ) * 4) ((2⁻¹ : ℝ) * 4 +
    (2⁻¹ : ℝ) * 1) := by
  have hh1 : harmonicHalfMean 1 4 = 4 / 5 := by rw [harmonicHalfMean_def]; norm_num
  have hg : VectorLattice.geomMean (1 : ℝ) 4 = 2 := by rw [VectorLattice.geomMean_real zero_le_one
    (by norm_num), show (1 : ℝ) * 4 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hl : Real.logarithmicMean 1 4 = 3 / (2 * Real.log 2) := by
    rw [Real.logarithmicMean_of_pos_ne zero_lt_one (by norm_num) (by norm_num), Real.log_one,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  refine ⟨by rw [hh1, hg]; norm_num, ?_, ?_, ?_⟩
  · rw [hg, hl, lt_div_iff₀ (by linarith [Real.log_two_gt_d9])]; linarith [Real.log_two_lt_d9]
  · rw [hl, div_lt_iff₀ (by linarith [Real.log_two_gt_d9])]; linarith [Real.log_two_gt_d9]
  · rw [harmonicHalfMean_comm 4 1, hh1, harmonicHalfMean_def]; norm_num
end Convex
end
end
