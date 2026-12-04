module

public import PaperLib.Probability.RandomMatrixUniversality.WignerEntryTruncation
public import PaperLib.Probability.RandomMatrixUniversality.InterpCumulantEngine

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic

/-!
# Bridge from Normalized Truncated Wigner Ensembles to `IsInterpolatedWigner`

Under standard Lean axioms, bridge constructing `IsInterpolatedWigner` on the product space
`Ω × (Fin N × Fin N → ℝ)` from `IsNormalizedTruncWigner A P c₂ τ` together with uniform
`√N`-scaled real-coordinate moment bounds, plus a convenience wrapper producing interpolated
Wigner--GUE data directly from `IsStandardWignerMatrix` + `IsComplexHermitianEnsemble` +
`HasUniformMoments`.
-/

public section
noncomputable section

open Complex Finset Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Matrix NNReal

namespace ProbabilityTheory

section CoordIndexBridge

variable {N : ℕ}

private def reCoordIdx (a k : Fin N) : Fin N × Fin N :=
  if a ≤ k then (a, k) else (k, a)

private def imCoordIdx (a k : Fin N) : Fin N × Fin N :=
  if a < k then (k, a) else (a, k)

private lemma re_eq_wignerRealCoord {Y : Matrix (Fin N) (Fin N) ℂ} (hY : Y.IsHermitian)
    (a k : Fin N) :
    (Y a k).re = wignerRealCoord Y (reCoordIdx a k) := by
  dsimp only [reCoordIdx]
  rcases lt_trichotomy a k with h | rfl | h
  · simp [h.le, wignerRealCoord_of_lt Y h]
  · simp [wignerRealCoord_diag]
  · simp only [h.not_ge, ↓reduceIte, wignerRealCoord_of_lt Y h]
    have hconj : Y a k = star (Y k a) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hY.eq a) k).symm
    rw [hconj, Complex.star_def, Complex.conj_re]

private lemma im_eq_sign_mul_wignerRealCoord {Y : Matrix (Fin N) (Fin N) ℂ} (hY : Y.IsHermitian)
    {a k : Fin N} (hak : a ≠ k) :
    (Y a k).im = (if a < k then (1 : ℝ) else -1) * wignerRealCoord Y (imCoordIdx a k) := by
  dsimp only [imCoordIdx]
  rcases lt_or_gt_of_ne hak with h | h
  · simp [h, wignerRealCoord_of_gt Y h]
  · simp only [h.not_gt, ↓reduceIte, neg_one_mul, wignerRealCoord_of_gt Y h]
    have hconj : Y a k = star (Y k a) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hY.eq a) k).symm
    rw [hconj, Complex.star_def, Complex.conj_im]

private lemma im_diag_eq_zero {Y : Matrix (Fin N) (Fin N) ℂ} (hY : Y.IsHermitian) (a : Fin N) :
    (Y a a).im = 0 := by
  have h := congrArg Complex.im (congrFun (congrFun hY.eq a) a)
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
  linarith

private lemma sub_re_symmElementary_eq_hermitianOfRealCoord
    {Y : Matrix (Fin N) (Fin N) ℂ} (hY : Y.IsHermitian) (a k : Fin N) :
    Y - (Y a k).re • Matrix.symmElementary a k =
      hermitianOfRealCoord (Function.update (wignerRealCoord Y) (reCoordIdx a k) 0) := by
  have hL : (Y - (Y a k).re • Matrix.symmElementary a k).IsHermitian :=
    hY.sub ((Matrix.isHermitian_symmElementary a k).smul (by simp [IsSelfAdjoint]))
  rw [← hermitianOfRealCoord_wignerRealCoord hL]
  congr 1; funext p
  rw [wignerRealCoord_sub]
  have hsmul : wignerRealCoord ((Y a k).re • Matrix.symmElementary a k) p =
      (Y a k).re * wignerRealCoord (Matrix.symmElementary a k) p := by
    change wignerRealCoord (((Y a k).re : ℂ) • Matrix.symmElementary a k) p = _
    exact wignerRealCoord_real_smul _ _ _
  rw [hsmul]
  have hS : wignerRealCoord (Matrix.symmElementary a k) p =
      if p = reCoordIdx a k then 1 else 0 := by
    rcases p with ⟨i, j⟩
    dsimp only [reCoordIdx]
    rcases lt_trichotomy a k with hak | rfl | hka
    · simp only [hak.le, ↓reduceIte, Matrix.symmElementary_of_ne hak.ne]
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp only [wignerRealCoord_of_lt _ hij, Matrix.add_apply, Matrix.single_apply,
          Complex.add_re, Prod.mk.injEq]
        by_cases h1 : a = i ∧ k = j
        · rcases h1 with ⟨rfl, rfl⟩; simp [hak.ne, hak.ne']
        · have h2 : ¬(k = i ∧ a = j) := fun ⟨hi, hj⟩ ↦ by omega
          have h3 : ¬(i = a ∧ j = k) := fun ⟨hi, hj⟩ ↦ h1 ⟨hi.symm, hj.symm⟩
          simp [h1, h2, h3]
      · simp only [wignerRealCoord_diag, Matrix.add_apply, Matrix.single_apply, Complex.add_re,
          Prod.mk.injEq]
        have h1 : ¬(a = i ∧ k = i) := fun ⟨h1, h2⟩ ↦ hak.ne (h1.trans h2.symm)
        have h2 : ¬(k = i ∧ a = i) := fun ⟨h1, h2⟩ ↦ hak.ne' (h1.trans h2.symm)
        have h3 : ¬(i = a ∧ i = k) := fun ⟨h1, h2⟩ ↦ hak.ne (h1.symm.trans h2)
        simp [h1, h2, h3]
      · simp only [wignerRealCoord_of_gt _ hji, Matrix.add_apply, Matrix.single_apply,
          Complex.add_im, Prod.mk.injEq]
        have h3 : ¬(i = a ∧ j = k) := fun ⟨hi, hj⟩ ↦ by omega
        simp [h3]; split_ifs <;> simp
    · simp only [le_refl, ↓reduceIte, Matrix.symmElementary_self]
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp only [wignerRealCoord_of_lt _ hij, Matrix.single_apply, Prod.mk.injEq]
        have h1 : ¬(a = i ∧ a = j) := fun ⟨h1, h2⟩ ↦ hij.ne (h1.symm.trans h2)
        have h2 : ¬(i = a ∧ j = a) := fun ⟨h1, h2⟩ ↦ hij.ne (h1.trans h2.symm)
        simp [h1, h2]
      · simp only [wignerRealCoord_diag, Matrix.single_apply, Prod.mk.injEq, and_self]
        by_cases hia : i = a
        · subst hia; simp
        · simp [hia, Ne.symm hia]
      · simp only [wignerRealCoord_of_gt _ hji, Matrix.single_apply, Prod.mk.injEq]
        have h2 : ¬(i = a ∧ j = a) := fun ⟨h1, h2⟩ ↦ hji.ne' (h1.trans h2.symm)
        simp [h2]; split_ifs <;> simp
    · simp only [hka.not_ge, ↓reduceIte, Matrix.symmElementary_of_ne hka.ne']
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp only [wignerRealCoord_of_lt _ hij, Matrix.add_apply, Matrix.single_apply,
          Complex.add_re, Prod.mk.injEq]
        by_cases h2 : k = i ∧ a = j
        · rcases h2 with ⟨rfl, rfl⟩; simp [hka.ne, hka.ne']
        · have h1 : ¬(a = i ∧ k = j) := fun ⟨hi, hj⟩ ↦ by omega
          have h3 : ¬(i = k ∧ j = a) := fun ⟨hi, hj⟩ ↦ h2 ⟨hi.symm, hj.symm⟩
          simp [h1, h2, h3]
      · simp only [wignerRealCoord_diag, Matrix.add_apply, Matrix.single_apply, Complex.add_re,
          Prod.mk.injEq]
        have h1 : ¬(a = i ∧ k = i) := fun ⟨h1, h2⟩ ↦ hka.ne' (h1.trans h2.symm)
        have h2 : ¬(k = i ∧ a = i) := fun ⟨h1, h2⟩ ↦ hka.ne (h1.trans h2.symm)
        have h3 : ¬(i = k ∧ i = a) := fun ⟨h1, h2⟩ ↦ hka.ne (h1.symm.trans h2)
        simp [h1, h2, h3]
      · simp only [wignerRealCoord_of_gt _ hji, Matrix.add_apply, Matrix.single_apply,
          Complex.add_im, Prod.mk.injEq]
        have h3 : ¬(i = k ∧ j = a) := fun ⟨hi, hj⟩ ↦ by omega
        simp [h3]; split_ifs <;> simp
  rw [hS]
  by_cases hp : p = reCoordIdx a k
  · subst hp; simp [re_eq_wignerRealCoord hY]
  · simp [hp]

private lemma sub_im_skewHermitianElementary_eq_hermitianOfRealCoord
    {Y : Matrix (Fin N) (Fin N) ℂ} (hY : Y.IsHermitian) {a k : Fin N} (hak : a ≠ k) :
    Y - (Y a k).im • Matrix.skewHermitianElementary a k =
      hermitianOfRealCoord (Function.update (wignerRealCoord Y) (imCoordIdx a k) 0) := by
  have hL : (Y - (Y a k).im • Matrix.skewHermitianElementary a k).IsHermitian :=
    hY.sub ((Matrix.isHermitian_skewHermitianElementary a k).smul (by simp [IsSelfAdjoint]))
  rw [← hermitianOfRealCoord_wignerRealCoord hL]
  congr 1; funext p
  rw [wignerRealCoord_sub]
  have hsmul : wignerRealCoord ((Y a k).im • Matrix.skewHermitianElementary a k) p =
      (Y a k).im * wignerRealCoord (Matrix.skewHermitianElementary a k) p := by
    change wignerRealCoord (((Y a k).im : ℂ) • Matrix.skewHermitianElementary a k) p = _
    exact wignerRealCoord_real_smul _ _ _
  rw [hsmul]
  have hSk : wignerRealCoord (Matrix.skewHermitianElementary a k) p =
      if p = imCoordIdx a k then (if a < k then (1 : ℝ) else -1) else 0 := by
    rcases p with ⟨i, j⟩
    dsimp only [imCoordIdx]
    rcases lt_or_gt_of_ne hak with hlt | hgt
    · simp only [hlt, ↓reduceIte, Matrix.skewHermitianElementary_of_ne hlt.ne]
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp only [wignerRealCoord_of_lt _ hij, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.single_apply, smul_eq_mul, Complex.I_mul, Complex.sub_re, Complex.sub_im,
          Prod.mk.injEq]
        have h3 : ¬(i = k ∧ j = a) := fun ⟨hi, hj⟩ ↦ by omega
        simp [h3]; split_ifs <;> simp
      · simp only [wignerRealCoord_diag, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.single_apply, smul_eq_mul, Complex.I_mul, Complex.sub_re, Complex.sub_im,
          Prod.mk.injEq]
        have h3 : ¬(i = k ∧ i = a) := fun ⟨h1, h2⟩ ↦ hlt.ne (h2.symm.trans h1)
        simp [h3]; split_ifs <;> simp
      · simp only [wignerRealCoord_of_gt _ hji, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.single_apply, smul_eq_mul, Complex.I_mul, Complex.sub_re, Complex.sub_im,
          Prod.mk.injEq]
        by_cases h1 : a = j ∧ k = i
        · rcases h1 with ⟨rfl, rfl⟩; simp [hlt.ne, hlt.ne']
        · have h2 : ¬(k = j ∧ a = i) := fun ⟨hj, hi⟩ ↦ by omega
          have h3 : ¬(i = k ∧ j = a) := fun ⟨hi, hj⟩ ↦ h1 ⟨hj.symm, hi.symm⟩
          simp [h1, h2, h3]
    · simp only [hgt.not_gt, ↓reduceIte, Matrix.skewHermitianElementary_of_ne hgt.ne']
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp only [wignerRealCoord_of_lt _ hij, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.single_apply, smul_eq_mul, Complex.I_mul, Complex.sub_re, Complex.sub_im,
          Prod.mk.injEq]
        have h3 : ¬(i = a ∧ j = k) := fun ⟨hi, hj⟩ ↦ by omega
        simp [h3]; split_ifs <;> simp
      · simp only [wignerRealCoord_diag, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.single_apply, smul_eq_mul, Complex.I_mul, Complex.sub_re, Complex.sub_im,
          Prod.mk.injEq]
        have h3 : ¬(i = a ∧ i = k) := fun ⟨h1, h2⟩ ↦ hgt.ne' (h1.symm.trans h2)
        simp [h3]; split_ifs <;> simp
      · simp only [wignerRealCoord_of_gt _ hji, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.single_apply, smul_eq_mul, Complex.I_mul, Complex.sub_re, Complex.sub_im,
          Prod.mk.injEq]
        by_cases h2 : k = j ∧ a = i
        · rcases h2 with ⟨rfl, rfl⟩; simp [hgt.ne, hgt.ne']
        · have h1 : ¬(a = j ∧ k = i) := fun ⟨hj, hi⟩ ↦ by omega
          have h3 : ¬(i = a ∧ j = k) := fun ⟨hi, hj⟩ ↦ h2 ⟨hj.symm, hi.symm⟩
          simp [h1, h2, h3]
  rw [hSk]
  by_cases hp : p = imCoordIdx a k
  · subst hp
    simp only [Function.update_self, ↓reduceIte, im_eq_sign_mul_wignerRealCoord hY hak]
    split_ifs <;> ring
  · simp [hp]

end CoordIndexBridge

section IndepHelpers

private lemma indepFun_fst_prod_of_indepFun
    {Ω₁ Ω₂ α β : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω₁} [IsProbabilityMeasure P] {Q : Measure Ω₂} [IsProbabilityMeasure Q]
    {f : Ω₁ → α} {g : Ω₁ → β} (hf : Measurable f) (hg : Measurable g) (hfg : IndepFun f g P) :
    IndepFun (fun p : Ω₁ × Ω₂ ↦ f p.1) (fun p : Ω₁ × Ω₂ ↦ (g p.1, p.2)) (P.prod Q) := by
  refine (indepFun_iff_map_prod_eq_prod_map_map (hf.comp measurable_fst).aemeasurable
    ((hg.comp measurable_fst).prodMk measurable_snd).aemeasurable).mpr ?_
  have h1 : (P.prod Q).map (fun p : Ω₁ × Ω₂ ↦ f p.1) = P.map f := by
    rw [show (fun p : Ω₁ × Ω₂ ↦ f p.1) = f ∘ Prod.fst from rfl,
      ← Measure.map_map hf measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have h2 : (P.prod Q).map (fun p : Ω₁ × Ω₂ ↦ (g p.1, p.2)) = (P.map g).prod Q := by
    have heq : (fun p : Ω₁ × Ω₂ ↦ (g p.1, p.2)) = Prod.map g id := rfl
    rw [heq, ← Measure.map_prod_map P Q hg measurable_id, Measure.map_id]
  have h3 : (P.prod Q).map (fun p : Ω₁ × Ω₂ ↦ (f p.1, (g p.1, p.2))) =
      (P.map f).prod ((P.map g).prod Q) := by
    let e := MeasurableEquiv.prodAssoc (α := α) (β := β) (γ := Ω₂)
    have heq : (fun p : Ω₁ × Ω₂ ↦ (f p.1, (g p.1, p.2))) =
        e ∘ Prod.map (fun ω ↦ (f ω, g ω)) id := rfl
    rw [heq, ← Measure.map_map e.measurable ((hf.prodMk hg).prodMap measurable_id),
      ← Measure.map_prod_map P Q (hf.prodMk hg) measurable_id, Measure.map_id,
      (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mp hfg]
    exact (MeasureTheory.measurePreserving_prodAssoc (P.map f) (P.map g) Q).map_eq
  change (P.prod Q).map (fun p : Ω₁ × Ω₂ ↦ (f p.1, (g p.1, p.2))) =
    ((P.prod Q).map (fun p ↦ f p.1)).prod ((P.prod Q).map (fun p ↦ (g p.1, p.2)))
  rw [h1, h2, h3]

private lemma indepFun_snd_prod_of_indepFun
    {Ω₁ Ω₂ α β : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω₁} [IsProbabilityMeasure P] {Q : Measure Ω₂} [IsProbabilityMeasure Q]
    {f : Ω₂ → α} {g : Ω₂ → β} (hf : Measurable f) (hg : Measurable g) (hfg : IndepFun f g Q) :
    IndepFun (fun p : Ω₁ × Ω₂ ↦ f p.2) (fun p : Ω₁ × Ω₂ ↦ (p.1, g p.2)) (P.prod Q) := by
  refine (indepFun_iff_map_prod_eq_prod_map_map (hf.comp measurable_snd).aemeasurable
    (measurable_fst.prodMk (hg.comp measurable_snd)).aemeasurable).mpr ?_
  have h1 : (P.prod Q).map (fun p : Ω₁ × Ω₂ ↦ f p.2) = Q.map f := by
    rw [show (fun p : Ω₁ × Ω₂ ↦ f p.2) = f ∘ Prod.snd from rfl,
      ← Measure.map_map hf measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  have h2 : (P.prod Q).map (fun p : Ω₁ × Ω₂ ↦ (p.1, g p.2)) = P.prod (Q.map g) := by
    have heq : (fun p : Ω₁ × Ω₂ ↦ (p.1, g p.2)) = Prod.map id g := rfl
    rw [heq, ← Measure.map_prod_map P Q measurable_id hg, Measure.map_id]
  have h3 : (P.prod Q).map (fun p : Ω₁ × Ω₂ ↦ (f p.2, (p.1, g p.2))) =
      (Q.map f).prod (P.prod (Q.map g)) := by
    let e₁ := MeasurableEquiv.prodComm (α := Ω₁) (β := α × β)
    let e₂ := MeasurableEquiv.prodAssoc (α := α) (β := β) (γ := Ω₁)
    let e₃ := MeasurableEquiv.prodCongr (MeasurableEquiv.refl α)
      (MeasurableEquiv.prodComm (α := β) (β := Ω₁))
    let e := (e₁.trans e₂).trans e₃
    have heq : (fun p : Ω₁ × Ω₂ ↦ (f p.2, (p.1, g p.2))) =
        e ∘ Prod.map id (fun ω ↦ (f ω, g ω)) := rfl
    have hmp : MeasurePreserving e (P.prod ((Q.map f).prod (Q.map g)))
        ((Q.map f).prod (P.prod (Q.map g))) :=
      (((Measure.measurePreserving_swap (μ := P) (ν := (Q.map f).prod (Q.map g))).trans
        (MeasureTheory.measurePreserving_prodAssoc (Q.map f) (Q.map g) P)).trans
        ((MeasurePreserving.id (Q.map f)).prod
          (Measure.measurePreserving_swap (μ := Q.map g) (ν := P))))
    rw [heq, ← Measure.map_map e.measurable (measurable_id.prodMap (hf.prodMk hg)),
      ← Measure.map_prod_map P Q measurable_id (hf.prodMk hg), Measure.map_id,
      (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mp hfg]
    exact hmp.map_eq
  change (P.prod Q).map (fun p : Ω₁ × Ω₂ ↦ (f p.2, (p.1, g p.2))) =
    ((P.prod Q).map (fun p ↦ f p.2)).prod ((P.prod Q).map (fun p ↦ (p.1, g p.2)))
  rw [h1, h2, h3]

private lemma indepFun_coord_update_zero {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω}
    {X : Fin N × Fin N → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_ind : iIndepFun X P) (i₀ : Fin N × Fin N) :
    IndepFun (X i₀) (fun ω ↦ Function.update (fun i ↦ X i ω) i₀ 0) P := by
  let S : Finset (Fin N × Fin N) := {i₀}
  let T : Finset (Fin N × Fin N) := Finset.univ.erase i₀
  have hind := hX_ind.indepFun_finset S T
    (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i₀ _)) hX_meas
  let φ₁ : (S → ℝ) → ℝ := fun u ↦ u ⟨i₀, Finset.mem_singleton_self i₀⟩
  let φ₂ : (T → ℝ) → (Fin N × Fin N → ℝ) := fun v i ↦
    if h : i = i₀ then 0 else v ⟨i, Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩⟩
  have hφ₁ : Measurable φ₁ := measurable_pi_apply _
  have hφ₂ : Measurable φ₂ := measurable_pi_iff.mpr fun i ↦ by
    by_cases h : i = i₀
    · simp only [φ₂, dite_eq_left h]; exact measurable_const
    · simp only [φ₂, dite_eq_right h]; exact measurable_pi_apply _
  have hc := hind.comp hφ₁ hφ₂
  refine hc.congr (.of_forall fun _ ↦ rfl) (.of_forall fun ω ↦ ?_)
  funext i
  by_cases h : i = i₀
  · subst h; simp [φ₂]
  · simp [φ₂, h]

private lemma measurable_gaussianEnsemble_two_apply (N : ℕ) (i j : Fin N) :
    Measurable fun g : Fin N × Fin N → ℝ ↦ gaussianEnsemble 2 N g i j := by
  have h2 : (2 : ℕ) ≠ 1 := by decide
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp_rw [gaussianEnsemble_apply_of_lt_of_ne_one _ h2 hij]; fun_prop
  · simp_rw [gaussianEnsemble_apply_self_of_ne_one _ h2 i]; fun_prop
  · simp_rw [gaussianEnsemble_apply_of_gt_of_ne_one _ h2 hji]; fun_prop

private lemma map_const_mul_eval_gaussianMatrixMeasure {N : ℕ} (q : Fin N × Fin N) (c : ℝ) :
    (gaussianMatrixMeasure N).map (fun g : Fin N × Fin N → ℝ ↦ c * g q) =
      gaussianReal 0 ⟨c ^ 2, sq_nonneg c⟩ := by
  have hlaw : (gaussianMatrixMeasure N).map (fun g : Fin N × Fin N → ℝ ↦ g q) =
      gaussianReal 0 1 := (hasLaw_eval_gaussianMatrixMeasure N q).map_eq
  have hcm : Measurable (fun x : ℝ ↦ c * x) := measurable_id.const_mul c
  rw [show (fun g : Fin N × Fin N → ℝ ↦ c * g q) = (fun x : ℝ ↦ c * x) ∘ (fun g ↦ g q) from rfl,
    ← Measure.map_map hcm (measurable_pi_apply q), hlaw,
    gaussianReal_map_const_mul c, mul_zero, mul_one]
  rfl

end IndepHelpers

section MainBridge

/-- Build `IsInterpolatedWigner` on the product probability space `Ω × (Fin N × Fin N → ℝ)` from
a normalized truncated Wigner ensemble `IsNormalizedTruncWigner A P c₂ τ` together with uniform
`√N`-scaled real-coordinate moment bounds `μ`. -/
theorem IsNormalizedTruncWigner.isInterpolatedWigner
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 1 ≤ N)
    {A : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₂ τ : ℝ} (hA : IsNormalizedTruncWigner A P c₂ τ)
    {μ : ℕ → ℝ} (hμ : ∀ r, 0 ≤ μ r)
    (hmom : ∀ r (q : Fin N × Fin N),
      ∫ ω, |Real.sqrt N * wignerRealCoord (A ω) q| ^ r ∂P ≤ μ r)
    (θ : ℝ) :
    IsInterpolatedWigner (P.prod (gaussianMatrixMeasure N))
      (fun p ↦ A p.1) (fun p ↦ gaussianEnsemble 2 N p.2)
      θ c₂ (2 * (N : ℝ) ^ (-(1 / 2 : ℝ) + τ)) μ := by
  set P_prod := P.prod (gaussianMatrixMeasure N)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc₂_nn : 0 ≤ c₂ := by
    have h0 := hA.integral_sq_diag_le ⟨0, hN⟩
    have hnn : 0 ≤ ∫ ω, wignerRealCoord (A ω) (⟨0, hN⟩, ⟨0, hN⟩) ^ 2 ∂P :=
      integral_nonneg fun ω ↦ sq_nonneg _
    have hdiv : 0 ≤ c₂ / (N : ℝ) := hnn.trans h0
    exact (div_nonneg_iff.mp hdiv).elim (fun h ↦ h.1) (fun h ↦ by linarith)
  have hA_cmeas : ∀ q : Fin N × Fin N, Measurable (fun ω ↦ wignerRealCoord (A ω) q) :=
    fun q ↦ measurable_wignerRealCoord_apply hA.measurable_apply q
  have hA_ind_q (q₀ : Fin N × Fin N) :
      IndepFun (fun p : Ω × (Fin N × Fin N → ℝ) ↦ wignerRealCoord (A p.1) q₀)
        (fun p : Ω × (Fin N × Fin N → ℝ) ↦
          Real.cos θ • hermitianOfRealCoord
            (Function.update (wignerRealCoord (A p.1)) q₀ 0) +
          Real.sin θ • gaussianEnsemble 2 N p.2) P_prod := by
    have h1 := indepFun_coord_update_zero hA_cmeas hA.iIndepFun_coord q₀
    have hupd_m : Measurable (fun ω ↦ Function.update (fun q ↦ wignerRealCoord (A ω) q) q₀ 0) := by
      refine measurable_pi_iff.mpr fun q ↦ ?_
      by_cases hq : q = q₀
      · subst hq; simp only [Function.update_self]; exact measurable_const
      · simp only [Function.update_of_ne hq]; exact hA_cmeas q
    have h2 := indepFun_fst_prod_of_indepFun (Q := gaussianMatrixMeasure N)
      (hA_cmeas q₀) hupd_m h1
    let ψ : ((Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ)) → Matrix (Fin N) (Fin N) ℂ :=
      fun u ↦ Real.cos θ • hermitianOfRealCoord u.1 + Real.sin θ • gaussianEnsemble 2 N u.2
    have hψ_m : Measurable ψ := by
      refine Matrix.measurable_iff.mpr fun i j ↦ ?_
      have h1m : Measurable fun u : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
          hermitianOfRealCoord u.1 i j :=
        measurable_hermitianOfRealCoord_apply
          (fun q ↦ (measurable_pi_apply q).comp measurable_fst) i j
      have h2m : Measurable fun u : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
          gaussianEnsemble 2 N u.2 i j :=
        (measurable_gaussianEnsemble_two_apply N i j).comp measurable_snd
      exact (h1m.const_smul (Real.cos θ)).add (h2m.const_smul (Real.sin θ))
    exact h2.comp measurable_id hψ_m
  have hG_ind_q (q₀ : Fin N × Fin N) :
      IndepFun (fun p : Ω × (Fin N × Fin N → ℝ) ↦ p.2 q₀)
        (fun p : Ω × (Fin N × Fin N → ℝ) ↦
          Real.cos θ • A p.1 +
          Real.sin θ • hermitianOfRealCoord
            (Function.update (wignerRealCoord (gaussianEnsemble 2 N p.2)) q₀ 0)) P_prod := by
    have h1 := indepFun_coord_update_zero (fun q ↦ measurable_pi_apply q)
      (iIndepFun_eval_gaussianMatrixMeasure N) q₀
    have hupd_m : Measurable (fun g : Fin N × Fin N → ℝ ↦ Function.update g q₀ 0) := by
      refine measurable_pi_iff.mpr fun q ↦ ?_
      by_cases hq : q = q₀
      · subst hq; simp only [Function.update_self]; exact measurable_const
      · simp only [Function.update_of_ne hq]; exact measurable_pi_apply q
    have h2 := indepFun_snd_prod_of_indepFun (P := P) (measurable_pi_apply q₀) hupd_m h1
    let σ : Fin N × Fin N → ℝ := fun q ↦
      if q.1 = q.2 then (Real.sqrt N)⁻¹ else (Real.sqrt (2 * (N : ℝ)))⁻¹
    let ψ : Ω × (Fin N × Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ :=
      fun u ↦ Real.cos θ • A u.1 + Real.sin θ • hermitianOfRealCoord (fun q ↦ σ q * u.2 q)
    have hψ_m : Measurable ψ := by
      refine Matrix.measurable_iff.mpr fun i j ↦ ?_
      have h1m : Measurable fun u : Ω × (Fin N × Fin N → ℝ) ↦ A u.1 i j :=
        (hA.measurable_apply i j).comp measurable_fst
      have h2m : Measurable fun u : Ω × (Fin N × Fin N → ℝ) ↦
          hermitianOfRealCoord (fun q ↦ σ q * u.2 q) i j :=
        measurable_hermitianOfRealCoord_apply
          (fun q ↦ ((measurable_pi_apply q).comp measurable_snd).const_mul (σ q)) i j
      exact (h1m.const_smul (Real.cos θ)).add (h2m.const_smul (Real.sin θ))
    refine (h2.comp measurable_id hψ_m).congr (.of_forall fun _ ↦ rfl) (.of_forall fun p ↦ ?_)
    dsimp only [Function.comp_def, ψ]
    congr 2; congr 1; funext q
    by_cases hq : q = q₀
    · subst hq; simp [σ]
    · simp [hq, σ, wignerRealCoord_gaussianEnsemble_two]
  have hA_smul_sub (a k : Fin N) (p : Ω × (Fin N × Fin N → ℝ)) :
      (Real.cos θ • A p.1 + Real.sin θ • gaussianEnsemble 2 N p.2) -
        (Real.cos θ * (A p.1 a k).re) • Matrix.symmElementary a k =
      Real.cos θ • hermitianOfRealCoord
        (Function.update (wignerRealCoord (A p.1)) (reCoordIdx a k) 0) +
      Real.sin θ • gaussianEnsemble 2 N p.2 := by
    rw [← sub_re_symmElementary_eq_hermitianOfRealCoord (hA.isHermitian p.1) a k,
      smul_sub, mul_smul]
    abel
  have hA_im_sub (a k : Fin N) (hak : a ≠ k) (p : Ω × (Fin N × Fin N → ℝ)) :
      (Real.cos θ • A p.1 + Real.sin θ • gaussianEnsemble 2 N p.2) -
        (Real.cos θ * (A p.1 a k).im) • Matrix.skewHermitianElementary a k =
      Real.cos θ • hermitianOfRealCoord
        (Function.update (wignerRealCoord (A p.1)) (imCoordIdx a k) 0) +
      Real.sin θ • gaussianEnsemble 2 N p.2 := by
    rw [← sub_im_skewHermitianElementary_eq_hermitianOfRealCoord (hA.isHermitian p.1) hak,
      smul_sub, mul_smul]
    abel
  have hG_smul_sub (a k : Fin N) (p : Ω × (Fin N × Fin N → ℝ)) :
      (Real.cos θ • A p.1 + Real.sin θ • gaussianEnsemble 2 N p.2) -
        (Real.sin θ * (gaussianEnsemble 2 N p.2 a k).re) • Matrix.symmElementary a k =
      Real.cos θ • A p.1 +
      Real.sin θ • hermitianOfRealCoord
        (Function.update (wignerRealCoord (gaussianEnsemble 2 N p.2)) (reCoordIdx a k) 0) := by
    rw [← sub_re_symmElementary_eq_hermitianOfRealCoord (isHermitian_gaussianEnsemble 2 N p.2) a k,
      smul_sub, mul_smul]
    abel
  have hG_im_sub (a k : Fin N) (hak : a ≠ k) (p : Ω × (Fin N × Fin N → ℝ)) :
      (Real.cos θ • A p.1 + Real.sin θ • gaussianEnsemble 2 N p.2) -
        (Real.sin θ * (gaussianEnsemble 2 N p.2 a k).im) • Matrix.skewHermitianElementary a k =
      Real.cos θ • A p.1 +
      Real.sin θ • hermitianOfRealCoord
        (Function.update (wignerRealCoord (gaussianEnsemble 2 N p.2)) (imCoordIdx a k) 0) := by
    rw [← sub_im_skewHermitianElementary_eq_hermitianOfRealCoord
      (isHermitian_gaussianEnsemble 2 N p.2) hak, smul_sub, mul_smul]
    abel
  have hG_re_eq (a k : Fin N) (g : Fin N × Fin N → ℝ) :
      (gaussianEnsemble 2 N g a k).re =
        (if a = k then (Real.sqrt N)⁻¹ else (Real.sqrt (2 * (N : ℝ)))⁻¹) *
          g (reCoordIdx a k) := by
    rw [re_eq_wignerRealCoord (isHermitian_gaussianEnsemble 2 N g) a k,
      wignerRealCoord_gaussianEnsemble_two]
    dsimp only [reCoordIdx]
    rcases lt_trichotomy a k with h | rfl | h
    · simp [h.le, h.ne]
    · simp
    · simp [h.ne, h.ne', h.not_ge]
  have hG_im_eq (a k : Fin N) (hak : a ≠ k) (g : Fin N × Fin N → ℝ) :
      (gaussianEnsemble 2 N g a k).im =
        ((if a < k then (1 : ℝ) else -1) * (Real.sqrt (2 * (N : ℝ)))⁻¹) *
          g (imCoordIdx a k) := by
    rw [im_eq_sign_mul_wignerRealCoord (isHermitian_gaussianEnsemble 2 N g) hak,
      wignerRealCoord_gaussianEnsemble_two]
    dsimp only [imCoordIdx]
    rcases lt_or_gt_of_ne hak with h | h
    · simp [h, h.ne', mul_assoc]
    · simp [h.not_gt, h.ne', mul_assoc]
  refine
    { hA_herm := fun p ↦ hA.isHermitian p.1
      hG_herm := fun p ↦ isHermitian_gaussianEnsemble 2 N p.2
      hA_meas := fun i j ↦ (hA.measurable_apply i j).comp measurable_fst
      hG_meas := fun i j ↦ (measurable_gaussianEnsemble_two_apply N i j).comp measurable_snd
      hR_nonneg := by positivity
      hc₂_nonneg := hc₂_nn
      hμ_nonneg := hμ
      hA_re_indep := fun a k ↦ (hA_ind_q (reCoordIdx a k)).congr
        (.of_forall fun p ↦ (re_eq_wignerRealCoord (hA.isHermitian p.1) a k).symm)
        (.of_forall fun p ↦ (hA_smul_sub a k p).symm)
      hA_im_indep := fun a k hak ↦
        ((hA_ind_q (imCoordIdx a k)).comp
          (measurable_id.const_mul _) measurable_id).congr
        (.of_forall fun p ↦ (im_eq_sign_mul_wignerRealCoord (hA.isHermitian p.1) hak).symm)
        (.of_forall fun p ↦ (hA_im_sub a k hak p).symm)
      hG_re_indep := fun a k ↦
        ((hG_ind_q (reCoordIdx a k)).comp
          (measurable_id.const_mul _) measurable_id).congr
        (.of_forall fun p ↦ (hG_re_eq a k p.2).symm)
        (.of_forall fun p ↦ (hG_smul_sub a k p).symm)
      hG_im_indep := fun a k hak ↦
        ((hG_ind_q (imCoordIdx a k)).comp
          (measurable_id.const_mul _) measurable_id).congr
        (.of_forall fun p ↦ (hG_im_eq a k hak p.2).symm)
        (.of_forall fun p ↦ (hG_im_sub a k hak p).symm)
      hA_re_mean := fun a k ↦ by
        simp_rw [fun p : Ω × (Fin N × Fin N → ℝ) ↦ re_eq_wignerRealCoord (hA.isHermitian p.1) a k]
        rw [integral_fun_fst (fun ω ↦ wignerRealCoord (A ω) (reCoordIdx a k)), probReal_univ,
          one_smul]
        exact hA.integral_coord (reCoordIdx a k)
      hA_im_mean := fun a k ↦ by
        by_cases hak : a = k
        · subst hak
          simp [fun p : Ω × (Fin N × Fin N → ℝ) ↦ im_diag_eq_zero (hA.isHermitian p.1) a]
        · simp_rw [fun p : Ω × (Fin N × Fin N → ℝ) ↦
            im_eq_sign_mul_wignerRealCoord (hA.isHermitian p.1) hak]
          rw [integral_const_mul,
            integral_fun_fst (fun ω ↦ wignerRealCoord (A ω) (imCoordIdx a k)), probReal_univ,
            one_smul, hA.integral_coord (imCoordIdx a k), mul_zero]
      hA_re_var_off := fun a k hak ↦ by
        simp_rw [fun p : Ω × (Fin N × Fin N → ℝ) ↦ re_eq_wignerRealCoord (hA.isHermitian p.1) a k]
        rw [integral_fun_fst (fun ω ↦ wignerRealCoord (A ω) (reCoordIdx a k) ^ 2), probReal_univ,
          one_smul]
        refine hA.integral_sq_offDiag (reCoordIdx a k) ?_
        dsimp only [reCoordIdx]; split_ifs <;> [exact hak; exact hak.symm]
      hA_im_var_off := fun a k hak ↦ by
        simp_rw [fun p : Ω × (Fin N × Fin N → ℝ) ↦
          im_eq_sign_mul_wignerRealCoord (hA.isHermitian p.1) hak, mul_pow]
        have hsq : (if a < k then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
        simp_rw [hsq, one_mul]
        rw [integral_fun_fst (fun ω ↦ wignerRealCoord (A ω) (imCoordIdx a k) ^ 2), probReal_univ,
          one_smul]
        refine hA.integral_sq_offDiag (imCoordIdx a k) ?_
        dsimp only [imCoordIdx]; split_ifs <;> [exact hak.symm; exact hak]
      hA_re_var_diag := fun a ↦ by
        simp_rw [fun p : Ω × (Fin N × Fin N → ℝ) ↦ re_eq_wignerRealCoord (hA.isHermitian p.1) a a]
        rw [integral_fun_fst (fun ω ↦ wignerRealCoord (A ω) (reCoordIdx a a) ^ 2), probReal_univ,
          one_smul]
        simpa [reCoordIdx] using hA.integral_sq_diag_le a
      hA_re_bound := fun p a k ↦ by
        rw [re_eq_wignerRealCoord (hA.isHermitian p.1) a k]
        exact hA.abs_coord_le p.1 (reCoordIdx a k)
      hA_im_bound := fun p a k ↦ by
        by_cases hak : a = k
        · subst hak; rw [im_diag_eq_zero (hA.isHermitian p.1) a, abs_zero]; positivity
        · rw [im_eq_sign_mul_wignerRealCoord (hA.isHermitian p.1) hak, abs_mul]
          have h1 : |if a < k then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
          rw [h1, one_mul]
          exact hA.abs_coord_le p.1 (imCoordIdx a k)
      hA_re_mom := fun r a k ↦ by
        simp_rw [fun p : Ω × (Fin N × Fin N → ℝ) ↦ re_eq_wignerRealCoord (hA.isHermitian p.1) a k]
        rw [integral_fun_fst (fun ω ↦ |Real.sqrt N * wignerRealCoord (A ω) (reCoordIdx a k)| ^ r),
          probReal_univ, one_smul]
        exact hmom r (reCoordIdx a k)
      hA_im_mom := fun r a k ↦ by
        by_cases hak : a = k
        · subst hak
          simp_rw [fun p : Ω × (Fin N × Fin N → ℝ) ↦ im_diag_eq_zero (hA.isHermitian p.1) a,
            mul_zero, abs_zero]
          cases r with
          | zero =>
            have h0 := hmom 0 (a, a)
            simpa only [pow_zero, integral_const, probReal_univ, one_smul] using h0
          | succ m =>
            simp only [zero_pow (Nat.succ_ne_zero m), integral_zero]
            exact hμ (m + 1)
        · simp_rw [fun p : Ω × (Fin N × Fin N → ℝ) ↦
            im_eq_sign_mul_wignerRealCoord (hA.isHermitian p.1) hak]
          have habs (ω : Ω) :
              |Real.sqrt N * ((if a < k then (1 : ℝ) else -1) *
                wignerRealCoord (A ω) (imCoordIdx a k))| =
              |Real.sqrt N * wignerRealCoord (A ω) (imCoordIdx a k)| := by
            rw [← mul_assoc, mul_comm (Real.sqrt N), mul_assoc, abs_mul]
            have h1 : |if a < k then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
            rw [h1, one_mul]
          simp_rw [habs]
          rw [integral_fun_fst (fun ω ↦
            |Real.sqrt N * wignerRealCoord (A ω) (imCoordIdx a k)| ^ r), probReal_univ, one_smul]
          exact hmom r (imCoordIdx a k)
      hG_re_law_diag := fun a ↦ by
        have hfn : (fun p : Ω × (Fin N × Fin N → ℝ) ↦ (gaussianEnsemble 2 N p.2 a a).re) =
            (fun g : Fin N × Fin N → ℝ ↦ (Real.sqrt N)⁻¹ * g (reCoordIdx a a)) ∘ Prod.snd := by
          funext p; simpa using hG_re_eq a a p.2
        rw [hfn, ← Measure.map_map ((measurable_pi_apply _).const_mul _) measurable_snd,
          Measure.map_snd_prod, measure_univ, one_smul,
          map_const_mul_eval_gaussianMatrixMeasure]
        congr 1; apply NNReal.eq; simp [inv_pow, Real.sq_sqrt hNpos.le]
      hG_re_law_off := fun a k hak ↦ by
        have hfn : (fun p : Ω × (Fin N × Fin N → ℝ) ↦ (gaussianEnsemble 2 N p.2 a k).re) =
            (fun g : Fin N × Fin N → ℝ ↦ (Real.sqrt (2 * (N : ℝ)))⁻¹ *
              g (reCoordIdx a k)) ∘ Prod.snd := by
          funext p; simpa [hak] using hG_re_eq a k p.2
        rw [hfn, ← Measure.map_map ((measurable_pi_apply _).const_mul _) measurable_snd,
          Measure.map_snd_prod, measure_univ, one_smul,
          map_const_mul_eval_gaussianMatrixMeasure]
        congr 1; apply NNReal.eq
        change ((Real.sqrt (2 * (N : ℝ)))⁻¹) ^ 2 = (2 * (N : ℝ))⁻¹
        rw [inv_pow, Real.sq_sqrt (by positivity)]
      hG_im_law_off := fun a k hak ↦ by
        have hfn : (fun p : Ω × (Fin N × Fin N → ℝ) ↦ (gaussianEnsemble 2 N p.2 a k).im) =
            (fun g : Fin N × Fin N → ℝ ↦
              ((if a < k then (1 : ℝ) else -1) * (Real.sqrt (2 * (N : ℝ)))⁻¹) *
                g (imCoordIdx a k)) ∘ Prod.snd := by
          funext p; exact hG_im_eq a k hak p.2
        rw [hfn, ← Measure.map_map ((measurable_pi_apply _).const_mul _) measurable_snd,
          Measure.map_snd_prod, measure_univ, one_smul,
          map_const_mul_eval_gaussianMatrixMeasure]
        congr 1; apply NNReal.eq
        change ((if a < k then (1 : ℝ) else -1) * (Real.sqrt (2 * (N : ℝ)))⁻¹) ^ 2 =
          (2 * (N : ℝ))⁻¹
        have hs : (if a < k then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
        rw [mul_pow, hs, one_mul, inv_pow, Real.sq_sqrt (by positivity)] }

/-- Moment sequence bounding all `r ≥ 0` real-coordinate moments of `truncWignerMatrix`. -/
def truncMomentSeq (μ : ℕ → ℝ) (r : ℕ) : ℝ :=
  if r = 0 then 1 else (8 / 3 : ℝ) ^ r * (μ r + (μ 1) ^ r)

@[simp]
theorem truncMomentSeq_zero (μ : ℕ → ℝ) : truncMomentSeq μ 0 = 1 := by
  simp [truncMomentSeq]

@[simp]
theorem truncMomentSeq_succ (μ : ℕ → ℝ) (m : ℕ) :
    truncMomentSeq μ (m + 1) = (8 / 3 : ℝ) ^ (m + 1) * (μ (m + 1) + (μ 1) ^ (m + 1)) := by
  simp [truncMomentSeq]

/-- Convenience wrapper: for any complex Hermitian standard Wigner ensemble with uniform moments
and any `τ > 0`, for all sufficiently large `N ≥ N₀`, the truncated matrix `A_N = truncWignerMatrix`
satisfies both `IsNormalizedTruncWigner` and `IsInterpolatedWigner` (uniformly in `θ : ℝ`). -/
theorem exists_interpolatedWigner_of_standard_wigner
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₂ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H N) (P N) c₂)
    (hsym : ∀ N, 1 ≤ N → IsComplexHermitianEnsemble (H N) (P N))
    (hmom : HasUniformMoments H P μ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      (∀ r, 0 ≤ truncMomentSeq μ r) ∧
      (∀ N, N₀ ≤ N →
        IsNormalizedTruncWigner (truncWignerMatrix (H N) (P N) τ) (P N) c₂ τ) ∧
      (∀ N, N₀ ≤ N → ∀ θ : ℝ,
        IsInterpolatedWigner ((P N).prod (gaussianMatrixMeasure N))
          (fun p ↦ truncWignerMatrix (H N) (P N) τ p.1)
          (fun p ↦ gaussianEnsemble 2 N p.2)
          θ c₂ (2 * (N : ℝ) ^ (-(1 / 2 : ℝ) + τ)) (truncMomentSeq μ)) := by
  obtain ⟨N₀, hN₀1, hnorm, hcm, _⟩ := exists_isNormalizedTruncWigner hW hsym hmom hτ
  have hμ1 : 0 < μ 1 := ((hasUniformMoments_def H P μ).mp hmom 1 le_rfl).1
  have hμ_nn : ∀ r, 0 ≤ truncMomentSeq μ r := by
    intro r; cases r with
    | zero => simp
    | succ m =>
      rw [truncMomentSeq_succ]
      have hm := ((hasUniformMoments_def H P μ).mp hmom (m + 1) (Nat.succ_pos m)).1
      positivity
  refine ⟨N₀, hN₀1, hμ_nn, hnorm, fun N hN θ ↦ ?_⟩
  refine (hnorm N hN).isInterpolatedWigner (hN₀1.trans hN) hμ_nn (fun r q ↦ ?_) θ
  cases r with
  | zero => simp [probReal_univ]
  | succ m =>
    rw [truncMomentSeq_succ]
    exact hcm (m + 1) (Nat.succ_pos m) N hN q

end MainBridge

end ProbabilityTheory
