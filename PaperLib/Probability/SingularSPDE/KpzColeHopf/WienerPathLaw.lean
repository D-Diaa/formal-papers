module

public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.FunctionalLimit.PathConvergence
import Mathlib.Probability.Independence.Integration

/-!
# Path-Space Distribution and Block Independence for `gluedWienerProcess`

This module lifts the finite-dimensional distributional invariance and weak Markov property of
`gluedWienerProcess` under `stdWienerInfinitePi` to Borel path-space identities on
`C(ℝ≥0, ℝ)`.

## Main definitions and results

* `ProbabilityTheory.KpzColeHopf.gluedWienerPath`: canonical continuous path map
  $\omega \mapsto (t \mapsto B_t(\omega)) \in C(\mathbb{R}_{\ge 0}, \mathbb{R})$.
* `ProbabilityTheory.KpzColeHopf.shiftPath`, `truncPath`, `negPath`, `scalePath`:
  measurable path-space transformations on $C(\mathbb{R}_{\ge 0}, \mathbb{R})$.
* `ProbabilityTheory.KpzColeHopf.map_negPath_gluedWienerPath`,
  `map_scalePath_gluedWienerPath`, `map_shiftPath_gluedWienerPath`: exact path-space
  distributional invariance under reflection, Brownian scaling, and time shifts.
* `ProbabilityTheory.KpzColeHopf.indepFun_shiftPath_truncPath`: independence of post-$t_0$
  increments from the path truncated at $t_0$.
* `ProbabilityTheory.KpzColeHopf.integral_prod_disjoint_blocks`: factorization of expectations
  for products of functionals of Brownian increments over disjoint time blocks.
-/

open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory.KpzColeHopf

section PathMaps

/-- Canonical continuous Brownian path $t \mapsto B_t(\omega)$ in
$C(\mathbb{R}_{\ge 0}, \mathbb{R})$ associated with `gluedWienerProcess`. -/
public noncomputable def gluedWienerPath (om : ℕ → C(unitInterval, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun t ↦ gluedWienerProcess t om, continuous_gluedWienerProcess om⟩

@[simp] public lemma gluedWienerPath_apply (om : ℕ → C(unitInterval, ℝ)) (t : ℝ≥0) :
    gluedWienerPath om t = gluedWienerProcess t om := by rfl

/-- Time-shifted increment path $t \mapsto \gamma(t_0 + t) - \gamma(t_0)$ on
$C(\mathbb{R}_{\ge 0}, \mathbb{R})$. -/
public def shiftPath (t₀ : ℝ≥0) (γ : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun t ↦ γ (t₀ + t) - γ t₀, (γ.continuous.comp (continuous_const.add continuous_id)).sub
    continuous_const⟩

@[simp] public lemma shiftPath_apply (t₀ : ℝ≥0) (γ : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    shiftPath t₀ γ t = γ (t₀ + t) - γ t₀ := by rfl

/-- Truncation of a path $\gamma \in C(\mathbb{R}_{\ge 0}, \mathbb{R})$ at horizon $L$:
$t \mapsto \gamma(\min(t, L))$. -/
public def truncPath (L : ℝ≥0) (γ : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun t ↦ γ (min t L), γ.continuous.comp (continuous_id.min continuous_const)⟩

@[simp] public lemma truncPath_apply (L : ℝ≥0) (γ : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    truncPath L γ t = γ (min t L) := by rfl

/-- Path reflection $\gamma \mapsto -\gamma$ on $C(\mathbb{R}_{\ge 0}, \mathbb{R})$. -/
public def negPath (γ : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) := -γ

@[simp] public lemma negPath_apply (γ : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    negPath γ t = -γ t := by rfl

/-- Brownian scaling transformation $t \mapsto c^{-1/2} \gamma(c t)$ on
$C(\mathbb{R}_{\ge 0}, \mathbb{R})$. -/
public noncomputable def scalePath (c : ℝ≥0) (γ : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun t ↦ (Real.sqrt c)⁻¹ * γ (c * t),
    continuous_const.mul (γ.continuous.comp (continuous_const.mul continuous_id))⟩

@[simp] public lemma scalePath_apply (c : ℝ≥0) (γ : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    scalePath c γ t = (Real.sqrt c)⁻¹ * γ (c * t) := by rfl

public lemma measurable_gluedWienerPath : Measurable gluedWienerPath := by
  rw [ContinuousMap.measurable_iff_eval_of_dense dense_univ]
  intro t _; exact measurable_gluedWienerProcess t

public lemma measurable_shiftPath (t₀ : ℝ≥0) : Measurable (shiftPath t₀) := by
  rw [ContinuousMap.measurable_iff_eval_of_dense dense_univ]
  intro t _
  exact (ContinuousMap.measurable_eval (t₀ + t)).sub (ContinuousMap.measurable_eval t₀)

public lemma measurable_truncPath (L : ℝ≥0) : Measurable (truncPath L) := by
  rw [ContinuousMap.measurable_iff_eval_of_dense dense_univ]
  intro t _
  exact ContinuousMap.measurable_eval (min t L)

public lemma measurable_negPath : Measurable negPath := by
  rw [ContinuousMap.measurable_iff_eval_of_dense dense_univ]
  intro t _
  exact (ContinuousMap.measurable_eval t).neg

public lemma measurable_scalePath (c : ℝ≥0) : Measurable (scalePath c) := by
  rw [ContinuousMap.measurable_iff_eval_of_dense dense_univ]
  intro t _
  exact measurable_const.mul (ContinuousMap.measurable_eval (c * t))

public lemma truncPath_shiftPath_truncPath {a b t₀ : ℝ≥0} (hab : a ≤ b) (hbt : b ≤ t₀)
    (γ : C(ℝ≥0, ℝ)) :
    truncPath (b - a) (shiftPath a (truncPath t₀ γ)) = truncPath (b - a) (shiftPath a γ) := by
  ext t
  simp only [truncPath_apply, shiftPath_apply]
  have h1 : a + min t (b - a) ≤ t₀ := by
    have hle : a + min t (b - a) ≤ a + (b - a) := add_le_add_right (min_le_right _ _) a
    rw [add_tsub_cancel_of_le hab] at hle
    exact hle.trans hbt
  rw [min_eq_left h1, min_eq_left (hab.trans hbt)]

end PathMaps

section PathLaws

/-- Any measurable continuous pre-Brownian motion induces the same Borel probability law on
$C(\mathbb{R}_{\ge 0}, \mathbb{R})$ as `gluedWienerPath` under `stdWienerInfinitePi`. -/
public theorem map_preBrownianPath_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P) (hmeas : ∀ t, Measurable (X t))
    (hcont : ∀ ω, Continuous (X · ω)) :
    P.map (fun ω ↦ (⟨fun t ↦ X t ω, hcont ω⟩ : C(ℝ≥0, ℝ))) =
      stdWienerInfinitePi.map gluedWienerPath := by
  have : IsProbabilityMeasure P := (hX.hasLaw_eval 0).isProbabilityMeasure
  let Φ : Ω → C(ℝ≥0, ℝ) := fun ω ↦ ⟨fun t ↦ X t ω, hcont ω⟩
  have hΦ_m : Measurable Φ := by
    rw [ContinuousMap.measurable_iff_eval_of_dense dense_univ]
    intro t _; exact hmeas t
  have : IsFiniteMeasure (P.map Φ) := by
    refine ⟨?_⟩
    rw [Measure.map_apply hΦ_m MeasurableSet.univ, preimage_univ]
    exact measure_lt_top P univ
  rw [Measure.eq_iff_forall_finset_map_evalFinset_eq]
  intro I
  rw [Measure.map_map (ContinuousMap.measurable_evalFinset I) hΦ_m,
    Measure.map_map (ContinuousMap.measurable_evalFinset I) measurable_gluedWienerPath]
  have h1 : (ContinuousMap.evalFinset I ∘ Φ) = fun ω ↦ I.restrict (X · ω) := by
    ext ω i; exact ContinuousMap.evalFinset_apply I (Φ ω) i
  have h2 : (ContinuousMap.evalFinset I ∘ gluedWienerPath) =
      fun om ↦ I.restrict (gluedWienerProcess · om) := by
    ext om i; exact ContinuousMap.evalFinset_apply I (gluedWienerPath om) i
  rw [h1, h2, (hX.hasLaw I).map_eq, (isPreBrownianReal_gluedWienerProcess.hasLaw I).map_eq]

public theorem map_negPath_gluedWienerPath :
    stdWienerInfinitePi.map (fun om ↦ negPath (gluedWienerPath om)) =
      stdWienerInfinitePi.map gluedWienerPath :=
  map_preBrownianPath_eq isPreBrownianReal_gluedWienerProcess.neg
    (fun t ↦ (measurable_gluedWienerProcess t).neg)
    (fun om ↦ (continuous_gluedWienerProcess om).neg)

public theorem map_scalePath_gluedWienerPath {c : ℝ≥0} (hc : c ≠ 0) :
    stdWienerInfinitePi.map (fun om ↦ scalePath c (gluedWienerPath om)) =
      stdWienerInfinitePi.map gluedWienerPath :=
  map_preBrownianPath_eq (isPreBrownianReal_gluedWienerProcess.smul hc)
    (fun t ↦ measurable_const.mul (measurable_gluedWienerProcess (c * t)))
    (fun om ↦ continuous_const.mul
      ((continuous_gluedWienerProcess om).comp (continuous_const.mul continuous_id)))

public theorem map_shiftPath_gluedWienerPath (t₀ : ℝ≥0) :
    stdWienerInfinitePi.map (fun om ↦ shiftPath t₀ (gluedWienerPath om)) =
      stdWienerInfinitePi.map gluedWienerPath :=
  map_preBrownianPath_eq (isPreBrownianReal_gluedWienerProcess.shift t₀)
    (fun t ↦ (measurable_gluedWienerProcess (t₀ + t)).sub (measurable_gluedWienerProcess t₀))
    (fun om ↦ ((continuous_gluedWienerProcess om).comp (continuous_const.add continuous_id)).sub
      continuous_const)

public theorem integral_gluedWienerPath_neg {F : C(ℝ≥0, ℝ) → ℝ} (hF : Measurable F) :
    ∫ om, F (negPath (gluedWienerPath om)) ∂stdWienerInfinitePi =
      ∫ om, F (gluedWienerPath om) ∂stdWienerInfinitePi := by
  have hm1 : Measurable fun om ↦ negPath (gluedWienerPath om) :=
    measurable_negPath.comp measurable_gluedWienerPath
  rw [← integral_map hm1.aemeasurable hF.aestronglyMeasurable, map_negPath_gluedWienerPath,
    integral_map measurable_gluedWienerPath.aemeasurable hF.aestronglyMeasurable]

public theorem integral_gluedWienerPath_scale {c : ℝ≥0} (hc : c ≠ 0)
    {F : C(ℝ≥0, ℝ) → ℝ} (hF : Measurable F) :
    ∫ om, F (scalePath c (gluedWienerPath om)) ∂stdWienerInfinitePi =
      ∫ om, F (gluedWienerPath om) ∂stdWienerInfinitePi := by
  have hm1 : Measurable fun om ↦ scalePath c (gluedWienerPath om) :=
    (measurable_scalePath c).comp measurable_gluedWienerPath
  rw [← integral_map hm1.aemeasurable hF.aestronglyMeasurable, map_scalePath_gluedWienerPath hc,
    integral_map measurable_gluedWienerPath.aemeasurable hF.aestronglyMeasurable]

public theorem integral_gluedWienerPath_shift (t₀ : ℝ≥0)
    {F : C(ℝ≥0, ℝ) → ℝ} (hF : Measurable F) :
    ∫ om, F (shiftPath t₀ (gluedWienerPath om)) ∂stdWienerInfinitePi =
      ∫ om, F (gluedWienerPath om) ∂stdWienerInfinitePi := by
  have hm1 : Measurable fun om ↦ shiftPath t₀ (gluedWienerPath om) :=
    (measurable_shiftPath t₀).comp measurable_gluedWienerPath
  rw [← integral_map hm1.aemeasurable hF.aestronglyMeasurable, map_shiftPath_gluedWienerPath t₀,
    integral_map measurable_gluedWienerPath.aemeasurable hF.aestronglyMeasurable]

public theorem integrable_gluedWienerPath_shift (t₀ : ℝ≥0)
    {F : C(ℝ≥0, ℝ) → ℝ} (hF : Measurable F)
    (hF_int : Integrable (fun om ↦ F (gluedWienerPath om)) stdWienerInfinitePi) :
    Integrable (fun om ↦ F (shiftPath t₀ (gluedWienerPath om))) stdWienerInfinitePi := by
  have hm1 : Measurable fun om ↦ shiftPath t₀ (gluedWienerPath om) :=
    (measurable_shiftPath t₀).comp measurable_gluedWienerPath
  have hmap : Integrable F (stdWienerInfinitePi.map gluedWienerPath) :=
    (integrable_map_measure hF.aestronglyMeasurable measurable_gluedWienerPath.aemeasurable).mpr
      hF_int
  rw [← map_shiftPath_gluedWienerPath t₀] at hmap
  exact (integrable_map_measure hF.aestronglyMeasurable hm1.aemeasurable).mp hmap

/-- **Path-space weak Markov independence**: for any $t_0 \ge 0$, the shifted increment path
`shiftPath t₀ (gluedWienerPath om)` is independent of the truncated past path
`truncPath t₀ (gluedWienerPath om)` in $C(\mathbb{R}_{\ge 0}, \mathbb{R})$. -/
public theorem indepFun_shiftPath_truncPath (t₀ : ℝ≥0) :
    IndepFun (fun om ↦ shiftPath t₀ (gluedWienerPath om))
      (fun om ↦ truncPath t₀ (gluedWienerPath om)) stdWienerInfinitePi := by
  rw [IndepFun_iff_Indep,
    ContinuousMap.measurableSpace_eq_comap_domRestrict_of_dense (T := ℝ≥0) (E := ℝ) dense_univ,
    MeasurableSpace.comap_comp, MeasurableSpace.comap_comp, ← IndepFun_iff_Indep]
  have hind := isPreBrownianReal_gluedWienerProcess.indepFun_shift t₀
  let e₁ : (ℝ≥0 → ℝ) → (↥(univ : Set ℝ≥0) → ℝ) := fun f t ↦ f t.1
  let e₂ : (Iic t₀ → ℝ) → (↥(univ : Set ℝ≥0) → ℝ) := fun f t ↦ f ⟨min t.1 t₀, min_le_right _ _⟩
  have he₁ : Measurable e₁ := Measurable.of_eval fun t ↦ measurable_pi_apply t.1
  have he₂ : Measurable e₂ :=
    Measurable.of_eval fun t ↦ measurable_pi_apply (⟨min t.1 t₀, min_le_right _ _⟩ : Iic t₀)
  exact hind.comp he₁ he₂

/-- **Path-space Markov Fubini identity**: integrating a joint measurable function of the truncated
pre-$t_0$ path and post-$t_0$ increment path factors as an iterated integral over two independent
copies of `stdWienerInfinitePi`. -/
public theorem integral_truncPath_shiftPath (t₀ : ℝ≥0)
    {H : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → ℝ} (hH : Measurable H)
    (hH_int : Integrable (fun p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
      H (truncPath t₀ (gluedWienerPath p.1), gluedWienerPath p.2))
      (stdWienerInfinitePi.prod stdWienerInfinitePi)) :
    ∫ om, H (truncPath t₀ (gluedWienerPath om), shiftPath t₀ (gluedWienerPath om))
        ∂stdWienerInfinitePi =
      ∫ om₁, (∫ om₂, H (truncPath t₀ (gluedWienerPath om₁), gluedWienerPath om₂)
        ∂stdWienerInfinitePi) ∂stdWienerInfinitePi := by
  let X := fun om ↦ truncPath t₀ (gluedWienerPath om)
  let Y := fun om ↦ shiftPath t₀ (gluedWienerPath om)
  have hX_m : Measurable X := (measurable_truncPath t₀).comp measurable_gluedWienerPath
  have hY_m : Measurable Y := (measurable_shiftPath t₀).comp measurable_gluedWienerPath
  have hind : IndepFun X Y stdWienerInfinitePi := (indepFun_shiftPath_truncPath t₀).symm
  have hlaw : stdWienerInfinitePi.map (fun om ↦ (X om, Y om)) =
      (stdWienerInfinitePi.map X).prod (stdWienerInfinitePi.map gluedWienerPath) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX_m.aemeasurable hY_m.aemeasurable).mp hind,
      map_shiftPath_gluedWienerPath t₀]
  have hmap_prod : (stdWienerInfinitePi.prod stdWienerInfinitePi).map
      (Prod.map X gluedWienerPath) =
      (stdWienerInfinitePi.map X).prod (stdWienerInfinitePi.map gluedWienerPath) :=
    (Measure.map_prod_map stdWienerInfinitePi stdWienerInfinitePi hX_m
      measurable_gluedWienerPath).symm
  rw [← integral_map (hX_m.prodMk hY_m).aemeasurable hH.aestronglyMeasurable, hlaw, ← hmap_prod,
    integral_map (hX_m.prodMap measurable_gluedWienerPath).aemeasurable hH.aestronglyMeasurable]
  exact integral_prod _ hH_int

end PathLaws

section DisjointBlocks

/-- Integrability of a product of functionals of Brownian increments over disjoint time blocks
$[a_j, b_j]$. -/
public theorem integrable_prod_disjoint_blocks :
    ∀ {k : ℕ} {a b : Fin k → ℝ≥0}, (∀ j, a j ≤ b j) →
      (∀ i j : Fin k, i < j → b i ≤ a j) →
      ∀ {F : Fin k → C(ℝ≥0, ℝ) → ℝ}, (∀ j, Measurable (F j)) →
      (∀ j, Integrable (fun om ↦ F j (truncPath (b j - a j) (gluedWienerPath om)))
        stdWienerInfinitePi) →
      Integrable (fun om ↦ ∏ j : Fin k,
        F j (truncPath (b j - a j) (shiftPath (a j) (gluedWienerPath om))))
        stdWienerInfinitePi
  | 0, _, _, _, _, _, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact integrable_const 1
  | k + 1, a, b, hab, hsep, F, hF_meas, hF_int => by
      have hih := integrable_prod_disjoint_blocks
        (a := fun j : Fin k ↦ a j.castSucc) (b := fun j : Fin k ↦ b j.castSucc)
        (fun j ↦ hab j.castSucc) (fun i j hij ↦ hsep _ _ (Fin.castSucc_lt_castSucc_iff.mpr hij))
        (F := fun j : Fin k ↦ F j.castSucc) (fun j ↦ hF_meas j.castSucc)
        (fun j ↦ hF_int j.castSucc)
      have hlast_int : Integrable (fun om ↦
          F (Fin.last k) (truncPath (b (Fin.last k) - a (Fin.last k))
            (shiftPath (a (Fin.last k)) (gluedWienerPath om)))) stdWienerInfinitePi :=
        integrable_gluedWienerPath_shift (a (Fin.last k))
          ((hF_meas (Fin.last k)).comp (measurable_truncPath _)) (hF_int (Fin.last k))
      let gPast : C(ℝ≥0, ℝ) → ℝ := fun γ ↦
        ∏ j : Fin k, F j.castSucc (truncPath (b j.castSucc - a j.castSucc)
          (shiftPath (a j.castSucc) γ))
      have hgPast_m : Measurable gPast :=
        Finset.measurable_prod _ fun j _ ↦
          (hF_meas j.castSucc).comp ((measurable_truncPath _).comp (measurable_shiftPath _))
      let gFut : C(ℝ≥0, ℝ) → ℝ := fun γ ↦
        F (Fin.last k) (truncPath (b (Fin.last k) - a (Fin.last k)) γ)
      have hgFut_m : Measurable gFut := (hF_meas (Fin.last k)).comp (measurable_truncPath _)
      have hind : IndepFun (fun om ↦ gPast (truncPath (a (Fin.last k)) (gluedWienerPath om)))
          (fun om ↦ gFut (shiftPath (a (Fin.last k)) (gluedWienerPath om)))
          stdWienerInfinitePi :=
        ((indepFun_shiftPath_truncPath (a (Fin.last k))).symm).comp hgPast_m hgFut_m
      have heq_past : (fun om ↦ gPast (truncPath (a (Fin.last k)) (gluedWienerPath om))) =
          fun om ↦ ∏ j : Fin k, F j.castSucc
            (truncPath (b j.castSucc - a j.castSucc)
              (shiftPath (a j.castSucc) (gluedWienerPath om))) := funext fun om ↦
        Finset.prod_congr rfl fun j _ ↦ congrArg (F j.castSucc)
          (truncPath_shiftPath_truncPath (hab j.castSucc)
            (hsep j.castSucc (Fin.last k) j.castSucc_lt_last) (gluedWienerPath om))
      have hmul := hind.integrable_mul (by rwa [heq_past]) hlast_int
      refine hmul.congr (.of_forall fun om ↦ ?_)
      dsimp only [Pi.mul_apply, gFut]
      rw [congr_fun heq_past om, Fin.prod_univ_castSucc]

/-- **Multi-block expectation factorization**: for any finite family of disjoint time blocks
$a_0 \le b_0 \le a_1 \le b_1 \le \cdots \le a_{k-1} \le b_{k-1}$ and measurable functionals
$F_j : C(\mathbb{R}_{\ge 0}, \mathbb{R}) \to \mathbb{R}$, the expectation of the product of block
increment functionals equals the product of their expectations. -/
public theorem integral_prod_disjoint_blocks :
    ∀ {k : ℕ} {a b : Fin k → ℝ≥0}, (∀ j, a j ≤ b j) →
      (∀ i j : Fin k, i < j → b i ≤ a j) →
      ∀ {F : Fin k → C(ℝ≥0, ℝ) → ℝ}, (∀ j, Measurable (F j)) →
      (∀ j, Integrable (fun om ↦ F j (truncPath (b j - a j) (gluedWienerPath om)))
        stdWienerInfinitePi) →
      ∫ om, (∏ j : Fin k,
          F j (truncPath (b j - a j) (shiftPath (a j) (gluedWienerPath om))))
          ∂stdWienerInfinitePi =
        ∏ j : Fin k, ∫ om, F j (truncPath (b j - a j) (gluedWienerPath om))
          ∂stdWienerInfinitePi
  | 0, _, _, _, _, _, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, integral_const, probReal_univ, one_smul]
  | k + 1, a, b, hab, hsep, F, hF_meas, hF_int => by
      have hih := integral_prod_disjoint_blocks
        (a := fun j : Fin k ↦ a j.castSucc) (b := fun j : Fin k ↦ b j.castSucc)
        (fun j ↦ hab j.castSucc) (fun i j hij ↦ hsep _ _ (Fin.castSucc_lt_castSucc_iff.mpr hij))
        (F := fun j : Fin k ↦ F j.castSucc) (fun j ↦ hF_meas j.castSucc)
        (fun j ↦ hF_int j.castSucc)
      let gPast : C(ℝ≥0, ℝ) → ℝ := fun γ ↦
        ∏ j : Fin k, F j.castSucc (truncPath (b j.castSucc - a j.castSucc)
          (shiftPath (a j.castSucc) γ))
      have hgPast_m : Measurable gPast :=
        Finset.measurable_prod _ fun j _ ↦
          (hF_meas j.castSucc).comp ((measurable_truncPath _).comp (measurable_shiftPath _))
      let gFut : C(ℝ≥0, ℝ) → ℝ := fun γ ↦
        F (Fin.last k) (truncPath (b (Fin.last k) - a (Fin.last k)) γ)
      have hgFut_m : Measurable gFut := (hF_meas (Fin.last k)).comp (measurable_truncPath _)
      have hind : IndepFun (fun om ↦ gPast (truncPath (a (Fin.last k)) (gluedWienerPath om)))
          (fun om ↦ gFut (shiftPath (a (Fin.last k)) (gluedWienerPath om)))
          stdWienerInfinitePi :=
        ((indepFun_shiftPath_truncPath (a (Fin.last k))).symm).comp hgPast_m hgFut_m
      have heq_past : (fun om ↦ gPast (truncPath (a (Fin.last k)) (gluedWienerPath om))) =
          fun om ↦ ∏ j : Fin k, F j.castSucc
            (truncPath (b j.castSucc - a j.castSucc)
              (shiftPath (a j.castSucc) (gluedWienerPath om))) := funext fun om ↦
        Finset.prod_congr rfl fun j _ ↦ congrArg (F j.castSucc)
          (truncPath_shiftPath_truncPath (hab j.castSucc)
            (hsep j.castSucc (Fin.last k) j.castSucc_lt_last) (gluedWienerPath om))
      have hprod_eq : (fun om ↦ ∏ j : Fin (k + 1),
            F j (truncPath (b j - a j) (shiftPath (a j) (gluedWienerPath om)))) =
          fun om ↦ gPast (truncPath (a (Fin.last k)) (gluedWienerPath om)) *
            gFut (shiftPath (a (Fin.last k)) (gluedWienerPath om)) := funext fun om ↦ by
        rw [Fin.prod_univ_castSucc, congr_fun heq_past om]
      have hma : AEStronglyMeasurable
          (fun om ↦ gPast (truncPath (a (Fin.last k)) (gluedWienerPath om)))
          stdWienerInfinitePi :=
        (hgPast_m.comp ((measurable_truncPath _).comp measurable_gluedWienerPath))
          |>.aestronglyMeasurable
      have hmb : AEStronglyMeasurable
          (fun om ↦ gFut (shiftPath (a (Fin.last k)) (gluedWienerPath om)))
          stdWienerInfinitePi :=
        (hgFut_m.comp ((measurable_shiftPath _).comp measurable_gluedWienerPath))
          |>.aestronglyMeasurable
      rw [hprod_eq, hind.integral_fun_mul_eq_mul_integral hma hmb,
        heq_past, hih, integral_gluedWienerPath_shift (a (Fin.last k)) hgFut_m,
        Fin.prod_univ_castSucc]

end DisjointBlocks

end ProbabilityTheory.KpzColeHopf
