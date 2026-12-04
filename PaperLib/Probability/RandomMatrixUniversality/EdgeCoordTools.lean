module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeObsBounds

/-!
# Edge Coordinate Isolation, Taylor Remainders, and Good Resolvent Events

Establishes single-coordinate Fubini isolation on product measures, Banach-space 1D Taylor
remainder bounds, entry moment/tail bounds, bad-event integral truncation helpers, and the bridge
from the strong local semicircle law (`JointLocalLaw`) to `IsGoodEdgeResolvent`:

* `ProbabilityTheory.integral_pi_isolate_coord` and
  `ProbabilityTheory.integral_prod_pi_isolate_coord`: Fubini coordinate isolation on `Measure.pi ν`
  and `(Measure.pi ν₁).prod (Measure.pi ν₂)`.
* `ProbabilityTheory.norm_sub_taylor_sum_le`: Banach-space (`ℝ` and `ℂ`) 1D Taylor remainder bound
  for `C^∞` functions on `Set.uIcc 0 x`.
* `ProbabilityTheory.norm_integral_le_of_good_event` and
  `ProbabilityTheory.norm_integral_le_of_good_event_weight`: good/bad event integral truncation.
* `ProbabilityTheory.exists_goodEdgeResolvent_event`: lifts
  `strong_local_semicircle_law_real_wigner` to uniform `IsGoodEdgeResolvent` (`Ψ = 4 N^{-31/100}`)
  across the edge window and all rank-2 entry perturbations of size `≤ 4 N^{-48/100}`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped BigOperators ContDiff Matrix Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### Section 1: Product-Measure Isolation, Taylor Remainders, and Entry Moment Bounds -/

section IsolationAndTaylor

private def coordSingletonEquiv {ι : Type*} (p : ι) : ({q : ι // q = p} → ℝ) ≃ᵐ ℝ :=
  { toFun := fun y₁ ↦ y₁ ⟨p, rfl⟩
    invFun := fun s _ ↦ s
    left_inv := fun y₁ ↦ by funext ⟨q, hq⟩; subst hq; rfl
    right_inv := fun _ ↦ rfl
    measurable_toFun := measurable_pi_apply (⟨p, rfl⟩ : {q : ι // q = p})
    measurable_invFun := Measurable.of_eval fun _ ↦ measurable_id }

private def coordIsoEquiv {ι : Type*} [DecidableEq ι] (p : ι) :
    (ι → ℝ) ≃ᵐ ℝ × ({q : ι // q ≠ p} → ℝ) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (fun q ↦ q = p)).trans
    ((coordSingletonEquiv p).prodCongr (MeasurableEquiv.refl _))

private lemma measurePreserving_coordIsoEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : ι → Measure ℝ) [∀ q, IsProbabilityMeasure (ν q)] (p : ι) :
    MeasurePreserving (coordIsoEquiv p) (Measure.pi ν)
      ((ν p).prod (Measure.pi fun q : {q : ι // q ≠ p} ↦ ν q.1)) := by
  let P : ι → Prop := fun q ↦ q = p
  let ν₁ : {q : ι // P q} → Measure ℝ := fun q ↦ ν q.1
  let ν₂ : {q : ι // ¬ P q} → Measure ℝ := fun q ↦ ν q.1
  have hmp0 := measurePreserving_piEquivPiSubtypeProd ν P
  have hmeas_eq : ((@Measure.pi _ _ (Subtype.fintype P) _ fun i ↦ ν i.1).prod
        (Measure.pi fun i ↦ ν i.1)) = (Measure.pi ν₁).prod (Measure.pi ν₂) := by congr!
  have hmp : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) P)
      (Measure.pi ν) ((Measure.pi ν₁).prod (Measure.pi ν₂)) :=
    hmeas_eq ▸ hmp0
  have hmp1 : MeasurePreserving (coordSingletonEquiv p) (Measure.pi ν₁) (ν p) := by
    refine ⟨(coordSingletonEquiv p).measurable, ?_⟩
    symm
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply (coordSingletonEquiv p).measurable hs]
    have hpre : (coordSingletonEquiv p) ⁻¹' s = Set.univ.pi (fun _ : {q : ι // P q} ↦ s) := by
      ext y₁
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
        coordSingletonEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      exact ⟨fun h q ↦ by rw [show q = ⟨p, rfl⟩ from Subtype.ext q.2]; exact h,
        fun h ↦ h ⟨p, rfl⟩⟩
    rw [hpre, Measure.pi_pi]
    have huniq : (Finset.univ : Finset {q : ι // P q}) = {⟨p, rfl⟩} := by
      ext ⟨q, hq⟩
      simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      exact hq
    rw [huniq, Finset.prod_singleton]
  exact (hmp1.prod (MeasurePreserving.id (Measure.pi ν₂))).comp hmp

private lemma coordIsoEquiv_symm_update {ι : Type*} [DecidableEq ι] (p : ι)
    (x : ι → ℝ) (s : ℝ) :
    Function.update x p s = (coordIsoEquiv p).symm (s, (coordIsoEquiv p x).2) := by
  funext q
  by_cases hq : q = p
  · subst hq
    simp only [Function.update_self, coordIsoEquiv, coordSingletonEquiv,
      MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
      MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, ↓reduceDIte]
    rfl
  · simp only [Function.update_of_ne hq, coordIsoEquiv, coordSingletonEquiv,
      MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
      MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hq, ↓reduceDIte]
    rfl

/-- Fubini single-coordinate isolation on a finite product probability space `Measure.pi ν`:
integrating `f x` equals integrating `x ↦ ∫ s, f (Function.update x p s) ∂(ν p)`. -/
theorem integral_pi_isolate_coord {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ν : ι → Measure ℝ} [∀ q, IsProbabilityMeasure (ν q)]
    (p : ι) {f : (ι → ℝ) → E} (hf : Integrable f (Measure.pi ν)) :
    ∫ x, f x ∂Measure.pi ν =
      ∫ x, (∫ s, f (Function.update x p s) ∂(ν p)) ∂Measure.pi ν := by
  let eAll := coordIsoEquiv p
  let ν₂ : {q : ι // q ≠ p} → Measure ℝ := fun q ↦ ν q.1
  have hmp : MeasurePreserving eAll (Measure.pi ν) ((ν p).prod (Measure.pi ν₂)) :=
    measurePreserving_coordIsoEquiv ν p
  let F : ℝ × ({q : ι // q ≠ p} → ℝ) → E := fun z ↦ f (eAll.symm z)
  have hF_int : Integrable F ((ν p).prod (Measure.pi ν₂)) := by
    have hcomp : Integrable (F ∘ eAll) (Measure.pi ν) := by
      have : F ∘ eAll = f := funext fun x ↦ by simp [F]
      rwa [this]
    exact (hmp.integrable_comp_emb eAll.measurableEmbedding).mp hcomp
  have hlhs : ∫ x, f x ∂Measure.pi ν = ∫ y₂, (∫ s, F (s, y₂) ∂(ν p)) ∂Measure.pi ν₂ := by
    have hcomp : ∫ x, f x ∂Measure.pi ν = ∫ x, F (eAll x) ∂Measure.pi ν :=
      integral_congr_ae (ae_of_all _ fun x ↦ by simp [F])
    rw [hcomp, hmp.integral_comp' (g := F)]
    exact integral_prod_symm F hF_int
  let G : ℝ × ({q : ι // q ≠ p} → ℝ) → E := fun z ↦ ∫ s, F (s, z.2) ∂(ν p)
  have hG_eq : ∀ x : ι → ℝ, (∫ s, f (Function.update x p s) ∂(ν p)) = G (eAll x) := fun x ↦
    integral_congr_ae (ae_of_all _ fun s ↦ by dsimp only [G, F]; rw [coordIsoEquiv_symm_update])
  have hrhs : ∫ x, (∫ s, f (Function.update x p s) ∂(ν p)) ∂Measure.pi ν =
      ∫ y₂, (∫ s, F (s, y₂) ∂(ν p)) ∂Measure.pi ν₂ := by
    simp_rw [hG_eq]
    rw [hmp.integral_comp' (g := G)]
    have hG_int : Integrable G ((ν p).prod (Measure.pi ν₂)) :=
      (hF_int.integral_prod_right).comp_snd (ν p)
    rw [integral_prod_symm G hG_int]
    refine integral_congr_ae (ae_of_all _ fun y₂ ↦ ?_)
    simp only [G, integral_const, probReal_univ, one_smul]
  rw [hlhs, hrhs]

private lemma measurePreserving_prodAssoc_symm {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (τ : Measure γ) [SFinite μ] [SFinite ν] [SFinite τ] :
    MeasurePreserving MeasurableEquiv.prodAssoc.symm (μ.prod (ν.prod τ)) ((μ.prod ν).prod τ) := by
  refine ⟨MeasurableEquiv.prodAssoc.symm.measurable, ?_⟩
  rw [← Measure.prodAssoc_prod, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
    MeasurableEquiv.prodAssoc.measurable]
  have hid : (MeasurableEquiv.prodAssoc.symm ∘ MeasurableEquiv.prodAssoc :
      (α × β) × γ → (α × β) × γ) = id := funext fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  rw [hid, Measure.map_id]

private def prodMiddleSwap (α β γ δ : Type*)
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] :
    (α × β) × (γ × δ) ≃ᵐ (α × γ) × (β × δ) :=
  ((MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.refl α).prodCongr MeasurableEquiv.prodAssoc.symm)).trans
    ((MeasurableEquiv.refl α).prodCongr
      (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl δ)))).trans
    (((MeasurableEquiv.refl α).prodCongr MeasurableEquiv.prodAssoc).trans
      MeasurableEquiv.prodAssoc.symm)

private lemma measurePreserving_prodMiddleSwap {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ) (μ₄ : Measure δ)
    [SFinite μ₁] [SFinite μ₂] [SFinite μ₃] [SFinite μ₄] :
    MeasurePreserving (prodMiddleSwap α β γ δ)
      ((μ₁.prod μ₂).prod (μ₃.prod μ₄)) ((μ₁.prod μ₃).prod (μ₂.prod μ₄)) := by
  have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := α) (β := β) (γ := γ × δ))
      ((μ₁.prod μ₂).prod (μ₃.prod μ₄)) (μ₁.prod (μ₂.prod (μ₃.prod μ₄))) :=
    ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
  have h2 : MeasurePreserving
      ((MeasurableEquiv.refl α).prodCongr
        (MeasurableEquiv.prodAssoc (α := β) (β := γ) (γ := δ)).symm)
      (μ₁.prod (μ₂.prod (μ₃.prod μ₄))) (μ₁.prod ((μ₂.prod μ₃).prod μ₄)) :=
    (MeasurePreserving.id μ₁).prod (measurePreserving_prodAssoc_symm μ₂ μ₃ μ₄)
  have hswap : MeasurePreserving (MeasurableEquiv.prodComm (α := β) (β := γ))
      (μ₂.prod μ₃) (μ₃.prod μ₂) := Measure.measurePreserving_swap
  have h3 : MeasurePreserving
      ((MeasurableEquiv.refl α).prodCongr
        (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl δ)))
      (μ₁.prod ((μ₂.prod μ₃).prod μ₄)) (μ₁.prod ((μ₃.prod μ₂).prod μ₄)) :=
    (MeasurePreserving.id μ₁).prod (hswap.prod (MeasurePreserving.id μ₄))
  have h4 : MeasurePreserving
      ((MeasurableEquiv.refl α).prodCongr
        (MeasurableEquiv.prodAssoc (α := γ) (β := β) (γ := δ)))
      (μ₁.prod ((μ₃.prod μ₂).prod μ₄)) (μ₁.prod (μ₃.prod (μ₂.prod μ₄))) :=
    (MeasurePreserving.id μ₁).prod ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
  have h5 : MeasurePreserving
      (MeasurableEquiv.prodAssoc (α := α) (β := γ) (γ := β × δ)).symm
      (μ₁.prod (μ₃.prod (μ₂.prod μ₄))) ((μ₁.prod μ₃).prod (μ₂.prod μ₄)) :=
    measurePreserving_prodAssoc_symm μ₁ μ₃ (μ₂.prod μ₄)
  exact (h5.comp h4).comp (h3.comp (h2.comp h1))

/-- Paired Fubini single-coordinate isolation on `(Measure.pi ν₁).prod (Measure.pi ν₂)`. -/
theorem integral_prod_pi_isolate_coord {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ν₁ ν₂ : ι → Measure ℝ} [∀ q, IsProbabilityMeasure (ν₁ q)]
    [∀ q, IsProbabilityMeasure (ν₂ q)] (p : ι)
    {f : (ι → ℝ) × (ι → ℝ) → E} (hf : Integrable f ((Measure.pi ν₁).prod (Measure.pi ν₂))) :
    ∫ xy, f xy ∂((Measure.pi ν₁).prod (Measure.pi ν₂)) =
      ∫ xy, (∫ uv, f (Function.update xy.1 p uv.1, Function.update xy.2 p uv.2)
        ∂((ν₁ p).prod (ν₂ p))) ∂((Measure.pi ν₁).prod (Measure.pi ν₂)) := by
  let Y := {q : ι // q ≠ p} → ℝ
  let e1 := coordIsoEquiv p
  let ePair : ((ι → ℝ) × (ι → ℝ)) ≃ᵐ (ℝ × ℝ) × (Y × Y) :=
    (e1.prodCongr e1).trans (prodMiddleSwap ℝ Y ℝ Y)
  let ρ₁ : Measure Y := Measure.pi fun q : {q : ι // q ≠ p} ↦ ν₁ q.1
  let ρ₂ : Measure Y := Measure.pi fun q : {q : ι // q ≠ p} ↦ ν₂ q.1
  have hmp : MeasurePreserving ePair ((Measure.pi ν₁).prod (Measure.pi ν₂))
      (((ν₁ p).prod (ν₂ p)).prod (ρ₁.prod ρ₂)) :=
    (measurePreserving_prodMiddleSwap (ν₁ p) ρ₁ (ν₂ p) ρ₂).comp
      ((measurePreserving_coordIsoEquiv ν₁ p).prod (measurePreserving_coordIsoEquiv ν₂ p))
  have hupd_pair : ∀ (xy : (ι → ℝ) × (ι → ℝ)) (uv : ℝ × ℝ),
      (Function.update xy.1 p uv.1, Function.update xy.2 p uv.2) =
        ePair.symm (uv, (ePair xy).2) := by
    intro ⟨x, y⟩ ⟨u, v⟩
    apply Prod.ext
    · exact (coordIsoEquiv_symm_update p x u).trans rfl
    · exact (coordIsoEquiv_symm_update p y v).trans rfl
  let F : (ℝ × ℝ) × (Y × Y) → E := fun z ↦ f (ePair.symm z)
  have hF_int : Integrable F (((ν₁ p).prod (ν₂ p)).prod (ρ₁.prod ρ₂)) := by
    have hcomp : Integrable (F ∘ ePair) ((Measure.pi ν₁).prod (Measure.pi ν₂)) := by
      have : F ∘ ePair = f := funext fun xy ↦ by simp [F]
      rwa [this]
    exact (hmp.integrable_comp_emb ePair.measurableEmbedding).mp hcomp
  have hlhs : ∫ xy, f xy ∂((Measure.pi ν₁).prod (Measure.pi ν₂)) =
      ∫ y, (∫ uv, F (uv, y) ∂((ν₁ p).prod (ν₂ p))) ∂(ρ₁.prod ρ₂) := by
    have hcomp : ∫ xy, f xy ∂((Measure.pi ν₁).prod (Measure.pi ν₂)) =
        ∫ xy, F (ePair xy) ∂((Measure.pi ν₁).prod (Measure.pi ν₂)) :=
      integral_congr_ae (ae_of_all _ fun xy ↦ by simp [F])
    rw [hcomp, hmp.integral_comp' (g := F)]
    exact integral_prod_symm F hF_int
  let G : (ℝ × ℝ) × (Y × Y) → E := fun z ↦ ∫ uv, F (uv, z.2) ∂((ν₁ p).prod (ν₂ p))
  have hG_eq : ∀ xy : (ι → ℝ) × (ι → ℝ),
      (∫ uv, f (Function.update xy.1 p uv.1, Function.update xy.2 p uv.2)
        ∂((ν₁ p).prod (ν₂ p))) = G (ePair xy) := fun xy ↦
    integral_congr_ae (ae_of_all _ fun uv ↦ by dsimp only [G, F]; rw [hupd_pair])
  have hrhs : ∫ xy, (∫ uv, f (Function.update xy.1 p uv.1, Function.update xy.2 p uv.2)
        ∂((ν₁ p).prod (ν₂ p))) ∂((Measure.pi ν₁).prod (Measure.pi ν₂)) =
      ∫ y, (∫ uv, F (uv, y) ∂((ν₁ p).prod (ν₂ p))) ∂(ρ₁.prod ρ₂) := by
    simp_rw [hG_eq]
    rw [hmp.integral_comp' (g := G)]
    have hG_int : Integrable G (((ν₁ p).prod (ν₂ p)).prod (ρ₁.prod ρ₂)) :=
      (hF_int.integral_prod_right).comp_snd ((ν₁ p).prod (ν₂ p))
    rw [integral_prod_symm G hG_int]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [G, integral_const, probReal_univ, one_smul]
  rw [hlhs, hrhs]

/-- Factorizing an expectation of `g (x p) • h x` when `h` does not depend on coordinate `p`. -/
theorem integral_pi_smul_indep_coord {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ν : ι → Measure ℝ} [∀ q, IsProbabilityMeasure (ν q)] (p : ι)
    {g : ℝ → ℝ} {h : (ι → ℝ) → E}
    (hh_indep : ∀ x s, h (Function.update x p s) = h x)
    (hgh : Integrable (fun x ↦ g (x p) • h x) (Measure.pi ν)) :
    ∫ x, g (x p) • h x ∂Measure.pi ν = (∫ s, g s ∂(ν p)) • ∫ x, h x ∂Measure.pi ν := by
  rw [integral_pi_isolate_coord p hgh]
  have hinner : ∀ x : ι → ℝ,
      ∫ s, g (Function.update x p s p) • h (Function.update x p s) ∂(ν p) =
        (∫ s, g s ∂(ν p)) • h x := fun x ↦ by
    simp_rw [Function.update_self, hh_indep x]
    exact integral_smul_const g (h x)
  simp_rw [hinner]
  exact integral_smul (∫ s, g s ∂(ν p)) h

/-- Paired factorization of `E[g (x p, y p) * h (x, y)]` when `h` is independent of `(x p, y p)`. -/
theorem integral_prod_pi_mul_indep_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν₁ ν₂ : ι → Measure ℝ} [∀ q, IsProbabilityMeasure (ν₁ q)]
    [∀ q, IsProbabilityMeasure (ν₂ q)] (p : ι)
    {g : ℝ × ℝ → ℝ} {h : (ι → ℝ) × (ι → ℝ) → ℝ}
    (hh_indep : ∀ xy u v, h (Function.update xy.1 p u, Function.update xy.2 p v) = h xy)
    (hgh : Integrable (fun xy ↦ g (xy.1 p, xy.2 p) * h xy)
      ((Measure.pi ν₁).prod (Measure.pi ν₂))) :
    ∫ xy, g (xy.1 p, xy.2 p) * h xy ∂((Measure.pi ν₁).prod (Measure.pi ν₂)) =
      (∫ uv, g uv ∂((ν₁ p).prod (ν₂ p))) *
        ∫ xy, h xy ∂((Measure.pi ν₁).prod (Measure.pi ν₂)) := by
  rw [integral_prod_pi_isolate_coord p hgh]
  have hinner : ∀ xy : (ι → ℝ) × (ι → ℝ),
      ∫ uv, g (Function.update xy.1 p uv.1 p, Function.update xy.2 p uv.2 p) *
          h (Function.update xy.1 p uv.1, Function.update xy.2 p uv.2) ∂((ν₁ p).prod (ν₂ p)) =
        (∫ uv, g uv ∂((ν₁ p).prod (ν₂ p))) * h xy := fun xy ↦ by
    simp_rw [Function.update_self, hh_indep xy]
    exact integral_mul_const (h xy) g
  simp_rw [hinner]
  exact integral_const_mul (∫ uv, g uv ∂((ν₁ p).prod (ν₂ p))) h

/-- Banach-space 1D Taylor remainder bound of any order `m : ℕ` for a `C^∞` function `f : ℝ → E`,
holding uniformly over all `x : ℝ` using only a uniform bound on `‖iteratedDeriv m f‖` on
`Set.uIcc 0 x`. -/
theorem norm_sub_taylor_sum_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : ContDiff ℝ ∞ f) {x M : ℝ} (m : ℕ)
    (hM : ∀ s ∈ Set.uIcc (0 : ℝ) x, ‖iteratedDeriv m f s‖ ≤ M) :
    ‖f x - ∑ j ∈ Finset.range m, ((j.factorial : ℝ)⁻¹ * x ^ j) • iteratedDeriv j f 0‖ ≤
      M * |x| ^ m / (m.factorial : ℝ) := by
  induction m generalizing f x with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one,
      Nat.factorial_zero, Nat.cast_one, div_one]
    simpa only [iteratedDeriv_zero] using hM x Set.right_mem_uIcc
  | succ m ih =>
    let R : ℝ → E := fun t ↦
      f t - ∑ j ∈ Finset.range (m + 1), ((j.factorial : ℝ)⁻¹ * t ^ j) • iteratedDeriv j f 0
    let R1 : ℝ → E := fun t ↦
      deriv f t - ∑ j ∈ Finset.range m, ((j.factorial : ℝ)⁻¹ * t ^ j) • iteratedDeriv j (deriv f) 0
    have hR0 : R 0 = 0 := by
      dsimp only [R]
      rw [Finset.sum_range_succ']
      simp [iteratedDeriv_zero]
    have hderiv_R : ∀ t : ℝ, HasDerivAt R (R1 t) t := fun t ↦ by
      have hf_d : HasDerivAt f (deriv f t) t :=
        ((hf.differentiable (by simp)).differentiableAt).hasDerivAt
      have hsum_d : HasDerivAt
          (fun u : ℝ ↦ ∑ j ∈ Finset.range (m + 1),
            ((j.factorial : ℝ)⁻¹ * u ^ j) • iteratedDeriv j f 0)
          (∑ j ∈ Finset.range m,
            ((j.factorial : ℝ)⁻¹ * t ^ j) • iteratedDeriv j (deriv f) 0) t := by
        have hrew : (fun u : ℝ ↦ ∑ j ∈ Finset.range (m + 1),
            ((j.factorial : ℝ)⁻¹ * u ^ j) • iteratedDeriv j f 0) =
            fun u ↦ f 0 + ∑ j ∈ Finset.range m,
              (((j + 1).factorial : ℝ)⁻¹ * u ^ (j + 1)) • iteratedDeriv (j + 1) f 0 := by
          funext u
          rw [Finset.sum_range_succ', add_comm]
          simp [iteratedDeriv_zero]
        rw [hrew]
        have h0 : HasDerivAt (fun _ : ℝ ↦ f 0) 0 t := hasDerivAt_const t (f 0)
        have hterm : ∀ j ∈ Finset.range m, HasDerivAt
            (fun u : ℝ ↦ (((j + 1).factorial : ℝ)⁻¹ * u ^ (j + 1)) • iteratedDeriv (j + 1) f 0)
            (((j.factorial : ℝ)⁻¹ * t ^ j) • iteratedDeriv j (deriv f) 0) t := fun j _ ↦ by
          have hpow : HasDerivAt (fun u : ℝ ↦ ((j + 1).factorial : ℝ)⁻¹ * u ^ (j + 1))
              ((j.factorial : ℝ)⁻¹ * t ^ j) t := by
            have hp := (hasDerivAt_pow (j + 1) t).const_mul ((j + 1).factorial : ℝ)⁻¹
            convert hp using 1
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
            have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
            field_simp [hne]
          rw [iteratedDeriv_succ']
          exact hpow.smul_const (iteratedDeriv j (deriv f) 0)
        simpa only [zero_add] using h0.fun_add (HasDerivAt.fun_sum hterm)
      exact hf_d.sub hsum_d
    have hcd1 : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
    have hR1_cont : Continuous R1 := by
      have hsum_cont : Continuous (fun t : ℝ ↦ ∑ j ∈ Finset.range m,
          ((j.factorial : ℝ)⁻¹ * t ^ j) • iteratedDeriv j (deriv f) 0) := by
        fun_prop
      exact hcd1.continuous.sub hsum_cont
    have hftc : ∫ t in (0 : ℝ)..x, R1 t = R x := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hderiv_R t) (hR1_cont.intervalIntegrable 0 x)
      rwa [hR0, sub_zero] at h
    have hR1_bd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
        ‖R1 t‖ ≤ M * |t| ^ m / (m.factorial : ℝ) := fun t ht ↦ by
      refine ih hcd1 (fun s hs ↦ ?_)
      rw [← iteratedDeriv_succ']
      exact hM s (Set.uIcc_subset_uIcc Set.left_mem_uIcc ht hs)
    have hbd_cont : Continuous (fun t : ℝ ↦ M * |t| ^ m / (m.factorial : ℝ)) := by fun_prop
    change ‖R x‖ ≤ M * |x| ^ (m + 1) / ((m + 1).factorial : ℝ)
    rw [← hftc]
    rcases le_total 0 x with hx | hx
    · have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hx
        (ae_of_all _ fun t ht ↦ hR1_bd t (Set.uIcc_of_le hx ▸ Set.Ioc_subset_Icc_self ht))
        (hbd_cont.intervalIntegrable 0 x)
      have habs_eq : Set.EqOn (fun t ↦ M * |t| ^ m / (m.factorial : ℝ))
          (fun t ↦ (M / (m.factorial : ℝ)) * t ^ m) (Set.uIcc (0 : ℝ) x) := fun t ht ↦ by
        rw [Set.uIcc_of_le hx] at ht
        dsimp only []
        rw [abs_of_nonneg ht.1]; ring
      rw [intervalIntegral.integral_congr habs_eq, intervalIntegral.integral_const_mul,
        integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero] at hle
      refine hle.trans (le_of_eq ?_)
      rw [abs_of_nonneg hx, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    · rw [intervalIntegral.integral_symm, norm_neg]
      have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hx
        (ae_of_all _ fun t ht ↦ hR1_bd t (Set.uIcc_of_ge hx ▸ Set.Ioc_subset_Icc_self ht))
        (hbd_cont.intervalIntegrable x 0)
      have habs_eq : Set.EqOn (fun t ↦ M * |t| ^ m / (m.factorial : ℝ))
          (fun t ↦ (M / (m.factorial : ℝ)) * (-t) ^ m) (Set.uIcc x (0 : ℝ)) := fun t ht ↦ by
        rw [Set.uIcc_of_le hx] at ht
        dsimp only []
        rw [abs_of_nonpos ht.2]; ring
      rw [intervalIntegral.integral_congr habs_eq, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_neg (fun u : ℝ ↦ u ^ m), neg_zero, integral_pow,
        zero_pow (Nat.succ_ne_zero m), sub_zero] at hle
      refine hle.trans (le_of_eq ?_)
      rw [abs_of_nonpos hx, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp

/-- Entry `m`-th absolute moment bound from `IsStandardRealWignerFamily`. -/
theorem integral_abs_pow_le_of_wignerFamily {N : ℕ} (hN : 1 ≤ N)
    {ν : UpperTri N → Measure ℝ} {c₂ : ℝ} {μ : ℕ → ℝ}
    (hfam : IsStandardRealWignerFamily N ν c₂ μ) (p : UpperTri N) {m : ℕ} (hm : 1 ≤ m) :
    Integrable (fun t : ℝ ↦ |t| ^ m) (ν p) ∧
      ∫ t, |t| ^ m ∂(ν p) ≤ μ m * (N : ℝ) ^ (-(m : ℝ) / 2) := by
  rcases (isStandardRealWignerFamily_def N ν c₂ μ).mp hfam with ⟨hprob, _, _, _, hmom⟩
  obtain ⟨_, hmem, hbd⟩ := (hmom m hm).1, (hmom m hm).2 p
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hint : Integrable (fun t : ℝ ↦ |t| ^ m) (ν p) := by
    have hm_ne : (m : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnorm := hmem.integrable_norm_rpow hm_ne (by simp)
    simpa only [id_eq, Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast] using hnorm
  have hscale : ∀ t : ℝ, |Real.sqrt (N : ℝ) * t| ^ m = (Real.sqrt (N : ℝ)) ^ m * |t| ^ m :=
    fun t ↦ by rw [abs_mul, abs_of_pos hsq_pos, mul_pow]
  have hbd' : (Real.sqrt (N : ℝ)) ^ m * ∫ t, |t| ^ m ∂(ν p) ≤ μ m := by
    rw [← integral_const_mul]
    simpa only [hscale] using hbd
  refine ⟨hint, ?_⟩
  have hrpow : ((Real.sqrt (N : ℝ)) ^ m)⁻¹ = (N : ℝ) ^ (-(m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le,
      ← Real.rpow_neg hNpos.le]
    congr 1; ring
  calc ∫ t, |t| ^ m ∂(ν p)
      = ((Real.sqrt (N : ℝ)) ^ m)⁻¹ * ((Real.sqrt (N : ℝ)) ^ m * ∫ t, |t| ^ m ∂(ν p)) := by
        field_simp [hsq_pos.ne']
    _ ≤ ((Real.sqrt (N : ℝ)) ^ m)⁻¹ * μ m :=
        mul_le_mul_of_nonneg_left hbd' (by positivity)
    _ = μ m * (N : ℝ) ^ (-(m : ℝ) / 2) := by rw [hrpow, mul_comm]

/-- Uniform second-moment bound `∫ t^2 ∂(ν p) ≤ μ 2 / N` independent of `c₂`, valid for all
coordinates `p : UpperTri N`. -/
theorem integral_sq_le_of_wignerFamily {N : ℕ} (hN : 1 ≤ N)
    {ν : UpperTri N → Measure ℝ} {c₂ : ℝ} {μ : ℕ → ℝ}
    (hfam : IsStandardRealWignerFamily N ν c₂ μ) (p : UpperTri N) :
    ∫ t, t ^ 2 ∂(ν p) ≤ μ 2 / (N : ℝ) := by
  have h2 := (integral_abs_pow_le_of_wignerFamily hN hfam p (m := 2) (by omega)).2
  have heq : (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ |t| ^ 2 := funext fun t ↦ (sq_abs t).symm
  rw [heq]
  refine h2.trans (le_of_eq ?_)
  have hr : (N : ℝ) ^ (-((2 : ℕ) : ℝ) / 2) = (N : ℝ)⁻¹ := by
    norm_num [Real.rpow_neg_one]
  rw [hr, div_eq_mul_inv]

/-- Polynomial Markov tail bound on a single entry law `ν p`. -/
theorem measureReal_abs_gt_le_of_wignerFamily {N : ℕ} (hN : 1 ≤ N)
    {ν : UpperTri N → Measure ℝ} {c₂ : ℝ} {μ : ℕ → ℝ}
    (hfam : IsStandardRealWignerFamily N ν c₂ μ) (p : UpperTri N)
    {r : ℝ} (hr : 0 < r) {m : ℕ} (hm : 1 ≤ m) :
    (ν p).real {t : ℝ | r < |t|} ≤ μ m * (N : ℝ) ^ (-(m : ℝ) / 2) / r ^ m := by
  have : IsProbabilityMeasure (ν p) := ((isStandardRealWignerFamily_def N ν c₂ μ).mp hfam).1 p
  obtain ⟨hint, hmom⟩ := integral_abs_pow_le_of_wignerFamily hN hfam p hm
  have hsub : {t : ℝ | r < |t|} ⊆ {t : ℝ | r ^ m ≤ |t| ^ m} := fun t ht ↦
    pow_le_pow_left₀ hr.le (le_of_lt ht) m
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun t ↦ pow_nonneg (abs_nonneg t) m) hint (r ^ m)
  have hreal : r ^ m * (ν p).real {t : ℝ | r < |t|} ≤ ∫ t, |t| ^ m ∂(ν p) := by
    have h1 : (ν p).real {t : ℝ | r < |t|} ≤ (ν p).real {t : ℝ | r ^ m ≤ |t| ^ m} :=
      measureReal_mono hsub
    have h2 : r ^ m * (ν p).real {t : ℝ | r ^ m ≤ |t| ^ m} ≤ ∫ t, |t| ^ m ∂(ν p) := by
      simpa only [Measure.real, mul_comm] using hmarkov
    exact (mul_le_mul_of_nonneg_left h1 (pow_nonneg hr.le m)).trans h2
  rw [le_div_iff₀ (pow_pos hr m)]
  linarith

/-- Uniform entrywise sup-norm tail event: `P(∃ p, |x p| > N^{-48/100}) ≤ μ 1000 / N^{18}`. -/
theorem measureReal_exists_abs_gt_le_of_wignerFamily {N : ℕ} (hN : 1 ≤ N)
    {ν : UpperTri N → Measure ℝ} {c₂ : ℝ} {μ : ℕ → ℝ}
    (hfam : IsStandardRealWignerFamily N ν c₂ μ) :
    (Measure.pi ν).real {x : UpperTri N → ℝ |
      ∃ p : UpperTri N, (N : ℝ) ^ (-(48 : ℝ) / 100) < |x p|} ≤ μ 1000 / (N : ℝ) ^ 18 := by
  rcases (isStandardRealWignerFamily_def N ν c₂ μ).mp hfam with ⟨hprob, _, _, _, hmom⟩
  have : ∀ p, IsProbabilityMeasure (ν p) := hprob
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set r : ℝ := (N : ℝ) ^ (-(48 : ℝ) / 100)
  have hr : 0 < r := Real.rpow_pos_of_pos hNpos _
  have hunion : {x : UpperTri N → ℝ | ∃ p : UpperTri N, r < |x p|} =
      ⋃ p : UpperTri N, {x : UpperTri N → ℝ | r < |x p|} := by ext x; simp
  rw [hunion]
  have hsub := measureReal_iUnion_fintype_le (μ := Measure.pi ν)
    (fun p : UpperTri N ↦ {x : UpperTri N → ℝ | r < |x p|})
  have hcoord : ∀ p : UpperTri N,
      (Measure.pi ν).real {x : UpperTri N → ℝ | r < |x p|} ≤ μ 1000 / (N : ℝ) ^ 20 := fun p ↦ by
    have hmp := measurePreserving_eval ν p
    have hpre : {x : UpperTri N → ℝ | r < |x p|} =
        (fun x : UpperTri N → ℝ ↦ x p) ⁻¹' {t : ℝ | r < |t|} := rfl
    have hmeas_s : MeasurableSet {t : ℝ | r < |t|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    rw [hpre, Measure.real, hmp.measure_preimage hmeas_s.nullMeasurableSet]
    have htail := measureReal_abs_gt_le_of_wignerFamily hN hfam p hr (m := 1000) (by omega)
    refine htail.trans (le_of_eq ?_)
    have hrpow : r ^ (1000 : ℕ) = (N : ℝ) ^ (-(480 : ℝ)) := by
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      congr 1; norm_num
    rw [hrpow, show (-((1000 : ℕ) : ℝ) / 2 : ℝ) = -(500 : ℝ) by norm_num, mul_div_assoc,
      ← Real.rpow_sub hNpos]
    rw [show -(500 : ℝ) - -(480 : ℝ) = -(20 : ℝ) by norm_num, Real.rpow_neg hNpos.le,
      show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]
  have hcard : (Fintype.card (UpperTri N) : ℝ) ≤ (N : ℝ) ^ 2 := by
    have hle : Fintype.card (UpperTri N) ≤ N * N := by
      have hsub_le := Fintype.card_subtype_le (p := fun q : Fin N × Fin N ↦ q.1 ≤ q.2)
      simpa only [Fintype.card_prod, Fintype.card_fin] using hsub_le
    have hleR : (Fintype.card (UpperTri N) : ℝ) ≤ (N : ℝ) * (N : ℝ) := by exact_mod_cast hle
    linarith [sq (N : ℝ)]
  have hμ0 : 0 ≤ μ 1000 := (hmom 1000 (by omega)).1.le
  calc (Measure.pi ν).real (⋃ p : UpperTri N, {x : UpperTri N → ℝ | r < |x p|})
      ≤ ∑ p : UpperTri N, (Measure.pi ν).real {x : UpperTri N → ℝ | r < |x p|} := hsub
    _ ≤ ∑ _p : UpperTri N, (μ 1000 / (N : ℝ) ^ 20) := Finset.sum_le_sum fun p _ ↦ hcoord p
    _ = (Fintype.card (UpperTri N) : ℝ) * (μ 1000 / (N : ℝ) ^ 20) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (N : ℝ) ^ 2 * (μ 1000 / (N : ℝ) ^ 20) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = μ 1000 / (N : ℝ) ^ 18 := by field_simp [hNpos.ne']

end IsolationAndTaylor

/-! ### Section 2: Good Edge Resolvent Event and Bad-Event Tail Helpers -/

section GoodEdgeEvent

/-- Canonical edge resolvent error scale `Ψ(N) = 4 N^{-31/100}`. -/
def jEdgPsi (N : ℕ) : ℝ := 4 * (N : ℝ) ^ (-(31 : ℝ) / 100)

/-- Definitional expansion of `jEdgPsi`. -/
theorem jEdgPsi_def (N : ℕ) : jEdgPsi N = 4 * (N : ℝ) ^ (-(31 : ℝ) / 100) := by rfl

/-- At `N = 0`, `jEdgPsi 0 = 0`. -/
@[simp] theorem edgePsi_zero : jEdgPsi 0 = 0 := by
  simp [jEdgPsi_def]

/-- Lower bound `1 ≤ ‖z + m_sc(z)‖` for all `z` in the upper half-plane, deduced from
`(z + m_sc(z)) * m_sc(z) = -1` and `‖m_sc(z)‖ ≤ 1`. -/
theorem je_one_le_norm_add_resTrans_semi {z : ℂ} (hz : 0 < z.im) :
    1 ≤ ‖z + resolventTransform (semicircleReal 0 1) z‖ := by
  set m : ℂ := resolventTransform (semicircleReal 0 1) z
  have hnot : ∀ x : ℝ, -2 ≤ x → x ≤ 2 → (x : ℂ) ≠ z := fun x _ _ h ↦ by
    have him := congrArg Complex.im h
    simp at him
    linarith
  have hq : m ^ 2 + z * m + 1 = 0 := by
    have h0 := resolventTransform_semicircleReal_quadratic_eq_zero (a := 0) (v := 1) (z := z)
    simpa [m, sq] using h0 (by simpa using hnot)
  have hprod : (z + m) * m = -1 := by linear_combination hq
  have hnorm : ‖z + m‖ * ‖m‖ = 1 := by
    rw [← norm_mul, hprod, norm_neg, norm_one]
  have hm1 : ‖m‖ ≤ 1 := norm_resolventTransform_semicircleReal_zero_one_le_one hz
  nlinarith [norm_nonneg (z + m)]

/-- Bounding `‖∫ f ∂P‖` by splitting into a measurable good event `Ω` (bound `A`) and its
complement (deterministic bound `B`). -/
theorem norm_integral_le_of_good_event {α E : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : α → E} (hf : Integrable f P) {Ω : Set α} (hΩ : MeasurableSet Ω) {A B : ℝ}
    (hA : 0 ≤ A) (hgood : ∀ x ∈ Ω, ‖f x‖ ≤ A) (hdet : ∀ x, ‖f x‖ ≤ B) :
    ‖∫ x, f x ∂P‖ ≤ A + B * P.real Ωᶜ := by
  have hpt : ∀ x, ‖f x‖ ≤ A + B * Ωᶜ.indicator (1 : α → ℝ) x := fun x ↦ by
    by_cases hx : x ∈ Ω
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx), mul_zero, add_zero]
      exact hgood x hx
    · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      linarith [hdet x]
  have hind : Integrable (fun x ↦ B * Ωᶜ.indicator (1 : α → ℝ) x) P :=
    ((integrable_const (1 : ℝ)).indicator hΩ.compl).const_mul B
  calc ‖∫ x, f x ∂P‖
      ≤ ∫ x, ‖f x‖ ∂P := norm_integral_le_integral_norm f
    _ ≤ ∫ x, (A + B * Ωᶜ.indicator (1 : α → ℝ) x) ∂P :=
        integral_mono hf.norm ((integrable_const A).add hind) hpt
    _ = (∫ _x, A ∂P) + B * ∫ x, Ωᶜ.indicator (1 : α → ℝ) x ∂P := by
        rw [integral_add (integrable_const A) hind, integral_const_mul]
    _ = A + B * P.real Ωᶜ := by
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul, integral_indicator_one hΩ.compl]

/-- Weighted good/bad event integral bound via Young's inequality `|w| ≤ λ⁻¹ w^2 + λ` (`λ > 0`),
avoiding `L²` Cauchy-Schwarz boilerplate. -/
theorem norm_integral_le_of_good_event_weight {α E : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : α → E} (hf : Integrable f P) {w : α → ℝ} (hw1 : Integrable (fun x ↦ |w x|) P)
    (hw2 : Integrable (fun x ↦ (w x) ^ 2) P) {Ω : Set α} (hΩ : MeasurableSet Ω)
    {A B lam : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hlam : 0 < lam)
    (hgood : ∀ x ∈ Ω, ‖f x‖ ≤ A * |w x|) (hdet : ∀ x, ‖f x‖ ≤ B * |w x|) :
    ‖∫ x, f x ∂P‖ ≤ A * (∫ x, |w x| ∂P) +
      B * (lam⁻¹ * (∫ x, (w x) ^ 2 ∂P) + lam * P.real Ωᶜ) := by
  have hyoung : ∀ t : ℝ, 0 ≤ t → t ≤ lam⁻¹ * t ^ 2 + lam := fun t ht ↦ by
    have hmul : lam * t ≤ t ^ 2 + lam ^ 2 := by nlinarith [sq_nonneg (t - lam)]
    have hdiv := mul_le_mul_of_nonneg_left hmul (inv_pos.mpr hlam).le
    have h1 : lam⁻¹ * (lam * t) = t := by field_simp [hlam.ne']
    have h2 : lam⁻¹ * (t ^ 2 + lam ^ 2) = lam⁻¹ * t ^ 2 + lam := by field_simp [hlam.ne']
    linarith
  have hpt : ∀ x, ‖f x‖ ≤ A * |w x| +
      B * (lam⁻¹ * (w x) ^ 2 + lam * Ωᶜ.indicator (1 : α → ℝ) x) := fun x ↦ by
    by_cases hx : x ∈ Ω
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx), mul_zero, add_zero]
      have hnn : 0 ≤ B * (lam⁻¹ * (w x) ^ 2) := by positivity
      linarith [hgood x hx]
    · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      have h1 := hyoung |w x| (abs_nonneg _)
      rw [sq_abs] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hB
      have h3 : 0 ≤ A * |w x| := mul_nonneg hA (abs_nonneg _)
      linarith [hdet x]
  have hind : Integrable (fun x ↦ Ωᶜ.indicator (1 : α → ℝ) x) P :=
    (integrable_const (1 : ℝ)).indicator hΩ.compl
  have hmid : Integrable (fun x ↦ lam⁻¹ * (w x) ^ 2 + lam * Ωᶜ.indicator (1 : α → ℝ) x) P :=
    (hw2.const_mul lam⁻¹).add (hind.const_mul lam)
  have hrhs_int : Integrable (fun x ↦ A * |w x| +
      B * (lam⁻¹ * (w x) ^ 2 + lam * Ωᶜ.indicator (1 : α → ℝ) x)) P :=
    (hw1.const_mul A).add (hmid.const_mul B)
  have h1 : ∫ x, (A * |w x| + B * (lam⁻¹ * (w x) ^ 2 + lam * Ωᶜ.indicator (1 : α → ℝ) x)) ∂P =
      A * (∫ x, |w x| ∂P) +
        B * ∫ x, (lam⁻¹ * (w x) ^ 2 + lam * Ωᶜ.indicator (1 : α → ℝ) x) ∂P := by
    rw [integral_add (hw1.const_mul A) (hmid.const_mul B), integral_const_mul, integral_const_mul]
  have h2 : ∫ x, (lam⁻¹ * (w x) ^ 2 + lam * Ωᶜ.indicator (1 : α → ℝ) x) ∂P =
      lam⁻¹ * (∫ x, (w x) ^ 2 ∂P) + lam * P.real Ωᶜ := by
    rw [integral_add (hw2.const_mul lam⁻¹) (hind.const_mul lam), integral_const_mul,
      integral_const_mul, integral_indicator_one hΩ.compl]
  calc ‖∫ x, f x ∂P‖
      ≤ ∫ x, ‖f x‖ ∂P := norm_integral_le_integral_norm f
    _ ≤ ∫ x, (A * |w x| + B * (lam⁻¹ * (w x) ^ 2 + lam * Ωᶜ.indicator (1 : α → ℝ) x)) ∂P :=
        integral_mono hf.norm hrhs_int hpt
    _ = A * (∫ x, |w x| ∂P) + B * (lam⁻¹ * (∫ x, (w x) ^ 2 ∂P) + lam * P.real Ωᶜ) := by
        rw [h1, h2]

/-- **Good Edge Resolvent Event**: lifts `strong_local_semicircle_law_real_wigner` (`ε = 1/300`,
`D = 20`) and the entrywise sup-norm tail event to a single measurable event `Ω` (independent of
`ν, c₂`) of complement probability `≤ C_prob / N^{18}` on which every matrix `symmMatrixOfUpper N x`
and every rank-2 coordinate perturbation `|t - x p| ≤ 4 N^{-48/100}` satisfies
`IsGoodEdgeResolvent` at scale `jEdgPsi N = 4 N^{-31/100}` across the entire upper-edge window
`|z.re - 2| ≤ 4 N^{-2/3 + edgeEps0}`, `z.im = edgeEta N`. -/
theorem exists_goodEdgeResolvent_event (μ : ℕ → ℝ) :
    ∃ (N₀ : ℕ) (C_prob : ℝ), 1024 ≤ N₀ ∧ 0 ≤ C_prob ∧
      ∀ (N : ℕ), N₀ ≤ N →
        0 < jEdgPsi N ∧ jEdgPsi N ≤ 1 / 16 ∧
        4 * (N : ℝ) ^ (-(48 : ℝ) / 100) ≤ jEdgPsi N / 16 ∧
        0 < edgeEta N ∧ edgeEta N ≤ 1 ∧
        ∃ Ω : Set (UpperTri N → ℝ), MeasurableSet Ω ∧
          (∀ x ∈ Ω, ∀ p : UpperTri N, |x p| ≤ (N : ℝ) ^ (-(48 : ℝ) / 100)) ∧
          (∀ x ∈ Ω, ∀ z : ℂ,
            |z.re - 2| ≤ 4 * (N : ℝ) ^ (-(2 : ℝ) / 3 + edgeEps0) →
            z.im = edgeEta N →
            ‖((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace -
              resolventTransform (semicircleReal 0 1) z‖ ≤ jEdgPsi N ∧
            ∀ (p : UpperTri N) (t : ℝ), |t - x p| ≤ 4 * (N : ℝ) ^ (-(48 : ℝ) / 100) →
              IsGoodEdgeResolvent
                ((symmMatrixOfUpper N (Function.update x p t) - z • 1)⁻¹) (jEdgPsi N)) ∧
          (∀ (ν : UpperTri N → Measure ℝ) (c₂ : ℝ), IsStandardRealWignerFamily N ν c₂ μ →
            (Measure.pi ν).real Ωᶜ ≤ C_prob / (N : ℝ) ^ 18) := by
  obtain ⟨N_s, C_s, hNs_1024, hCs_nn, hstrong⟩ :=
    strong_local_semicircle_law_real_wigner μ (ε := (1 : ℝ) / 300) (by norm_num) 20
  obtain ⟨N_p1, _, hNp1⟩ := exists_nat_ge_mul_rpow_neg_le
    (C := 64) (α := (31 : ℝ) / 100) (ε := 1) (by norm_num) (by norm_num)
  obtain ⟨N_p2, _, hNp2⟩ := exists_nat_ge_mul_rpow_neg_le
    (C := 16) (α := (17 : ℝ) / 100) (ε := 1) (by norm_num) (by norm_num)
  refine ⟨max N_s (max N_p1 N_p2), C_s + max (μ 1000) 0,
    hNs_1024.trans (le_max_left _ _), by positivity, fun N hN ↦ ?_⟩
  have hN_s : N_s ≤ N := (le_max_left _ _).trans hN
  have hN1024 : 1024 ≤ N := hNs_1024.trans hN_s
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hPsi_pos : 0 < jEdgPsi N := by
    rw [jEdgPsi_def]; exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hNpos _)
  have hPsi_hi : jEdgPsi N ≤ 1 / 16 := by
    have h1 := hNp1 N ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
    rw [jEdgPsi_def]; linarith
  have hpert_hi : 4 * (N : ℝ) ^ (-(48 : ℝ) / 100) ≤ jEdgPsi N / 16 := by
    have h1 := hNp2 N ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
    rw [jEdgPsi_def]
    have hsplit : (N : ℝ) ^ (-(48 : ℝ) / 100) =
        (N : ℝ) ^ (-(17 : ℝ) / 100) * (N : ℝ) ^ (-(31 : ℝ) / 100) := by
      rw [← Real.rpow_add hNpos]; congr 1; norm_num
    rw [hsplit]
    have hpos31 : 0 < (N : ℝ) ^ (-(31 : ℝ) / 100) := Real.rpow_pos_of_pos hNpos _
    have hmul := mul_le_mul_of_nonneg_right h1 hpos31.le
    linarith
  have hEta_pos : 0 < edgeEta N := by rw [edgeEta_def]; exact Real.rpow_pos_of_pos hNpos _
  have hEta_le1 : edgeEta N ≤ 1 := by
    rw [edgeEta_def, edgeEtaExp_def]
    exact Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by norm_num)
  obtain ⟨Ω_law, hΩ_law_meas, hΩ_law_good, hΩ_law_prob⟩ := hstrong N hN_s
  set Ω_sup : Set (UpperTri N → ℝ) :=
    {x : UpperTri N → ℝ | ∀ p : UpperTri N, |x p| ≤ (N : ℝ) ^ (-(48 : ℝ) / 100)}
  have hΩ_sup_meas : MeasurableSet Ω_sup := by
    have heq : Ω_sup = ⋂ p : UpperTri N,
        {x : UpperTri N → ℝ | |x p| ≤ (N : ℝ) ^ (-(48 : ℝ) / 100)} := by ext x; simp [Ω_sup]
    rw [heq]
    exact MeasurableSet.iInter fun p ↦
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply p)) measurable_const
  refine ⟨hPsi_pos, hPsi_hi, hpert_hi, hEta_pos, hEta_le1,
    Ω_law ∩ Ω_sup, hΩ_law_meas.inter hΩ_sup_meas, fun x hx ↦ hx.2, fun x hx z hre him ↦ ?_,
    fun ν c₂ hfam ↦ ?_⟩
  · have hE_le : |z.re| ≤ (N : ℝ) := by
      have h1 : (N : ℝ) ^ (-(2 : ℝ) / 3 + edgeEps0) ≤ 1 := by
        rw [edgeEps0_def]
        exact Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by norm_num)
      have htri : |z.re| ≤ |z.re - 2| + 2 := by
        have := abs_add_le (z.re - 2) 2
        simpa using this
      have hN6 : (6 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 6 ≤ N by omega)
      linarith
    have hη_lo : (N : ℝ) ^ (-(4 : ℝ) / 5) ≤ z.im := by
      rw [him, edgeEta_def, edgeEtaExp_def]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    have hη_hi : z.im ≤ 10 := by linarith [him, hEta_le1]
    obtain ⟨htr, hdiag0, hoff0⟩ := hΩ_law_good x hx.1 z hE_le hη_lo hη_hi
    set m := resolventTransform (semicircleReal 0 1) z
    have hz_pos : 0 < z.im := him ▸ hEta_pos
    have hNeta : (N : ℝ) * z.im = (N : ℝ) ^ ((47 : ℝ) / 150) := by
      rw [him, edgeEta_def, edgeEtaExp_def, ← Real.rpow_one_add' hNpos.le (by norm_num)]
      congr 1; norm_num
    have htr_bd : ‖((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace - m‖ ≤ jEdgPsi N := by
      refine htr.trans ?_
      rw [hNeta, ← Real.rpow_sub hNpos, jEdgPsi_def]
      have hexp : (1 : ℝ) / 300 - 47 / 150 = -(31 : ℝ) / 100 := by norm_num
      rw [hexp]
      linarith [Real.rpow_pos_of_pos hNpos (-(31 : ℝ) / 100)]
    have hzm : |z.re - 2| + z.im ≤ 5 * (N : ℝ) ^ (-(199 : ℝ) / 300) := by
      have h1 : |z.re - 2| ≤ 4 * (N : ℝ) ^ (-(199 : ℝ) / 300) := by
        simpa only [edgeEps0_def, show -(2 : ℝ) / 3 + 1 / 300 = -(199 : ℝ) / 300 by norm_num]
          using hre
      have h2 : z.im ≤ (N : ℝ) ^ (-(199 : ℝ) / 300) := by
        rw [him, edgeEta_def, edgeEtaExp_def]
        exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
      linarith
    have hm_add1 : ‖m + 1‖ ≤ jEdgPsi N := by
      have h1 := (norm_resolventTransform_semicircleReal_add_one_le hz_pos).trans
        (Real.sqrt_le_sqrt hzm)
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5),
        Real.sqrt_eq_rpow ((N : ℝ) ^ (-(199 : ℝ) / 300)), ← Real.rpow_mul hNpos.le] at h1
      have hsq5 : Real.sqrt 5 ≤ 4 := by rw [Real.sqrt_le_iff]; norm_num
      have hexp : (N : ℝ) ^ (-(199 : ℝ) / 300 * (1 / 2)) ≤ (N : ℝ) ^ (-(31 : ℝ) / 100) :=
        Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
      rw [jEdgPsi_def]
      exact h1.trans (mul_le_mul hsq5 hexp (by positivity) (by norm_num))
    have hm_im : m.im ≤ Real.sqrt 5 * (N : ℝ) ^ (-(199 : ℝ) / 600) := by
      have h1 := (je_im_resTrans_semi_le_sqrt hz_pos).trans (Real.sqrt_le_sqrt hzm)
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5),
        Real.sqrt_eq_rpow ((N : ℝ) ^ (-(199 : ℝ) / 300)), ← Real.rpow_mul hNpos.le] at h1
      simpa only [show -(199 : ℝ) / 300 * (1 / 2) = -(199 : ℝ) / 600 by norm_num] using h1
    have hrad : (N : ℝ) ^ ((1 : ℝ) / 300) * (Real.sqrt (m.im / ((N : ℝ) * z.im)) +
        1 / ((N : ℝ) * z.im) + 1 / Real.sqrt (N : ℝ)) ≤ jEdgPsi N := by
      have hterm1 : (N : ℝ) ^ ((1 : ℝ) / 300) * Real.sqrt (m.im / ((N : ℝ) * z.im)) ≤
          2 * (N : ℝ) ^ (-(31 : ℝ) / 100) := by
        have hquot : m.im / ((N : ℝ) * z.im) ≤ 4 * (N : ℝ) ^ (-(387 : ℝ) / 600) := by
          rw [hNeta]
          have hsq5_4 : Real.sqrt 5 ≤ 4 := by rw [Real.sqrt_le_iff]; norm_num
          have hnum : m.im ≤ 4 * (N : ℝ) ^ (-(199 : ℝ) / 600) :=
            hm_im.trans (mul_le_mul_of_nonneg_right hsq5_4 (by positivity))
          calc m.im / (N : ℝ) ^ ((47 : ℝ) / 150)
              ≤ (4 * (N : ℝ) ^ (-(199 : ℝ) / 600)) / (N : ℝ) ^ ((47 : ℝ) / 150) :=
                div_le_div_of_nonneg_right hnum (by positivity)
            _ = 4 * (N : ℝ) ^ (-(387 : ℝ) / 600) := by
                rw [mul_div_assoc, ← Real.rpow_sub hNpos]; congr 2; norm_num
        have hsq := Real.sqrt_le_sqrt hquot
        have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4,
          Real.sqrt_eq_rpow ((N : ℝ) ^ (-(387 : ℝ) / 600)), ← Real.rpow_mul hNpos.le] at hsq
        calc (N : ℝ) ^ ((1 : ℝ) / 300) * Real.sqrt (m.im / ((N : ℝ) * z.im))
            ≤ (N : ℝ) ^ ((1 : ℝ) / 300) * (2 * (N : ℝ) ^ (-(387 : ℝ) / 600 * (1 / 2))) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = 2 * (N : ℝ) ^ (-(383 : ℝ) / 1200) := by
              rw [← mul_assoc, mul_comm ((N : ℝ) ^ ((1 : ℝ) / 300)) 2, mul_assoc,
                ← Real.rpow_add hNpos]
              congr 2; norm_num
          _ ≤ 2 * (N : ℝ) ^ (-(31 : ℝ) / 100) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num))
                (by norm_num)
      have hterm2 : (N : ℝ) ^ ((1 : ℝ) / 300) * (1 / ((N : ℝ) * z.im)) =
          (N : ℝ) ^ (-(31 : ℝ) / 100) := by
        rw [hNeta, one_div ((N : ℝ) ^ ((47 : ℝ) / 150)), ← Real.rpow_neg hNpos.le,
          ← Real.rpow_add hNpos]
        congr 1; norm_num
      have hterm3 : (N : ℝ) ^ ((1 : ℝ) / 300) * (1 / Real.sqrt (N : ℝ)) ≤
          (N : ℝ) ^ (-(31 : ℝ) / 100) := by
        rw [Real.sqrt_eq_rpow (N : ℝ), one_div ((N : ℝ) ^ ((1 : ℝ) / 2)),
          ← Real.rpow_neg hNpos.le, ← Real.rpow_add hNpos]
        exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
      rw [jEdgPsi_def, mul_add, mul_add]
      linarith
    have hdiag_base : ∀ a : Fin N,
        ‖(symmMatrixOfUpper N x - z • 1)⁻¹ a a + 1‖ ≤ 2 * jEdgPsi N := fun a ↦ by
      have heq : (symmMatrixOfUpper N x - z • 1)⁻¹ a a + 1 =
          ((symmMatrixOfUpper N x - z • 1)⁻¹ a a - m) + (m + 1) := by ring
      have htri : ‖(symmMatrixOfUpper N x - z • 1)⁻¹ a a + 1‖ ≤
          ‖(symmMatrixOfUpper N x - z • 1)⁻¹ a a - m‖ + ‖m + 1‖ := by
        rw [heq]; exact norm_add_le _ _
      linarith [(hdiag0 a).trans hrad]
    have hoff_base : ∀ a b : Fin N, a ≠ b →
        ‖(symmMatrixOfUpper N x - z • 1)⁻¹ a b‖ ≤ jEdgPsi N := fun a b hab ↦
      (hoff0 a b hab).trans hrad
    refine ⟨htr_bd, fun p t ht ↦ ?_⟩
    have hupd_eq : symmMatrixOfUpper N (Function.update x p t) =
        symmMatrixOfUpper N x + (t - x p) • Matrix.symmElementary p.1.1 p.1.2 := by
      have h1 := symmMatrixOfUpper_update_eq N x p t
      have h2 := symmMatrixOfUpper_update_eq N x p (x p)
      rw [Function.update_eq_self] at h2
      rw [h1, h2, sub_smul]
      abel
    rw [hupd_eq]
    have hstab := rank2_resolvent_stability (isHermitian_symmMatrixOfUpper N x)
      (transpose_symmMatrixOfUpper N x) hz_pos.ne' p.1.1 p.1.2 hPsi_pos hPsi_hi
      (ht.trans hpert_hi) hdiag_base hoff_base
    exact (isGoodEdgeResolvent_def _ (jEdgPsi N)).mpr hstab
  · have : ∀ p, IsProbabilityMeasure (ν p) :=
      ((isStandardRealWignerFamily_def N ν c₂ μ).mp hfam).1
    have hcompl : (Ω_law ∩ Ω_sup)ᶜ = Ω_lawᶜ ∪ Ω_supᶜ := Set.compl_inter Ω_law Ω_sup
    have hsup_compl : Ω_supᶜ = {x : UpperTri N → ℝ |
        ∃ p : UpperTri N, (N : ℝ) ^ (-(48 : ℝ) / 100) < |x p|} := by
      ext x; simp [Ω_sup]
    have h1 := (measureReal_union_le (μ := Measure.pi ν) Ω_lawᶜ Ω_supᶜ)
    rw [hcompl]
    have h2 : (Measure.pi ν).real Ω_lawᶜ ≤ C_s / (N : ℝ) ^ 18 := by
      have h20 := hΩ_law_prob ν c₂ hfam
      have hpow : (N : ℝ) ^ 18 ≤ (N : ℝ) ^ 20 := pow_le_pow_right₀ hN_ge1 (by omega)
      exact h20.trans (div_le_div_of_nonneg_left hCs_nn (by positivity) hpow)
    have h3 : (Measure.pi ν).real Ω_supᶜ ≤ max (μ 1000) 0 / (N : ℝ) ^ 18 := by
      rw [hsup_compl]
      exact (measureReal_exists_abs_gt_le_of_wignerFamily hN1 hfam).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    calc (Measure.pi ν).real (Ω_lawᶜ ∪ Ω_supᶜ)
        ≤ (Measure.pi ν).real Ω_lawᶜ + (Measure.pi ν).real Ω_supᶜ := h1
      _ ≤ C_s / (N : ℝ) ^ 18 + max (μ 1000) 0 / (N : ℝ) ^ 18 := add_le_add h2 h3
      _ = (C_s + max (μ 1000) 0) / (N : ℝ) ^ 18 := (add_div _ _ _).symm

end GoodEdgeEvent

/-- Coordinate `m`-th absolute moment bound on the product space `Measure.pi ν`. -/
theorem integrable_eval_abs_pow_of_wignerFamily {N : ℕ} (hN : 1 ≤ N)
    {ν : UpperTri N → Measure ℝ} {c₂ : ℝ} {μ : ℕ → ℝ}
    (hfam : IsStandardRealWignerFamily N ν c₂ μ) (p : UpperTri N) {m : ℕ} (hm : 1 ≤ m) :
    Integrable (fun x : UpperTri N → ℝ ↦ |x p| ^ m) (Measure.pi ν) ∧
      ∫ x, |x p| ^ m ∂Measure.pi ν ≤ μ m * (N : ℝ) ^ (-(m : ℝ) / 2) := by
  have : ∀ q, IsProbabilityMeasure (ν q) := ((isStandardRealWignerFamily_def N ν c₂ μ).mp hfam).1
  obtain ⟨hint, hbd⟩ := integral_abs_pow_le_of_wignerFamily hN hfam p hm
  have hmp := measurePreserving_eval ν p
  refine ⟨hmp.integrable_comp_of_integrable hint, ?_⟩
  have hae : AEStronglyMeasurable (fun t : ℝ ↦ |t| ^ m)
      (Measure.map (Function.eval p) (Measure.pi ν)) := by
    rw [hmp.map_eq]; exact hint.aestronglyMeasurable
  have heq : ∫ x, |x p| ^ m ∂Measure.pi ν = ∫ t, |t| ^ m ∂(ν p) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hae]
  rw [heq]
  exact hbd

/-- Continuity of the resolvent entry `x ↦ (symmMatrixOfUpper N x - z • 1)⁻¹ a b` when
`z.im ≠ 0`. -/
theorem continuous_inv_sub_smul_one_symmMatrixOfUpper {N : ℕ} {z : ℂ} (hz : z.im ≠ 0)
    (a b : Fin N) :
    Continuous (fun x : UpperTri N → ℝ ↦ (symmMatrixOfUpper N x - z • 1)⁻¹ a b) := by
  let M : (UpperTri N → ℝ) → Matrix (Fin N) (Fin N) ℂ := fun x ↦ symmMatrixOfUpper N x - z • 1
  have hM_cont : Continuous M := (continuous_symmMatrixOfUpper N).sub continuous_const
  have hdet_ne : ∀ x : UpperTri N → ℝ, (M x).det ≠ 0 := fun x ↦
    (Matrix.isUnit_iff_isUnit_det (M x)).mp
      ((isHermitian_symmMatrixOfUpper N x).isUnit_sub_smul_one_of_im_ne_zero hz) |>.ne_zero
  have heq : (fun x : UpperTri N → ℝ ↦ (M x)⁻¹ a b) =
      fun x ↦ ((M x).det)⁻¹ * (M x).adjugate a b := funext fun x ↦ by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [heq]
  exact ((hM_cont.matrix_det).inv₀ hdet_ne).mul
    ((continuous_apply b).comp ((continuous_apply a).comp hM_cont.matrix_adjugate))

/-- Continuity of the coordinate-zeroing map `x ↦ Function.update x p 0`. -/
theorem continuous_update_zero {ι : Type*} [DecidableEq ι] (p : ι) :
    Continuous (fun x : ι → ℝ ↦ Function.update x p 0) :=
  continuous_pi fun q ↦ by
    by_cases hq : q = p
    · subst hq; simpa only [Function.update_self] using continuous_const
    · simpa only [Function.update_of_ne hq] using continuous_apply q

/-- Coarse upper bound `(edgeEta N)⁻¹ ≤ N` for `1 ≤ N`. -/
theorem edgeEta_inv_le {N : ℕ} (hN : 1 ≤ N) : (edgeEta N)⁻¹ ≤ (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [edgeEta_def, edgeEtaExp_def, ← Real.rpow_neg hNpos.le]
  calc (N : ℝ) ^ (-(-(2 : ℝ) / 3 - 1 / 50))
      ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    _ = (N : ℝ) := Real.rpow_one _

/-- Exact square identity `(jEdgPsi N) ^ 2 = 16 * N ^ (-62/100)` for `1 ≤ N`. -/
theorem edgePsi_sq_eq {N : ℕ} (hN : 1 ≤ N) :
    (jEdgPsi N) ^ 2 = 16 * (N : ℝ) ^ (-(62 : ℝ) / 100) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [jEdgPsi_def, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (-(31 : ℝ) / 100)) 2,
    ← Real.rpow_mul hNpos.le]
  norm_num

/-- Good/bad event bound for a `|x p|^d`-weighted integral under `Measure.pi ν` (`λ = N^9`),
reusable across skewness cancellation (`ℂ`) and Green-function comparison (`ℝ`). -/
theorem wigner_weight_good_bad_bound {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hN : 1 ≤ N) {ν : UpperTri N → Measure ℝ} {c₂ : ℝ} {μ : ℕ → ℝ}
    (hfam : IsStandardRealWignerFamily N ν c₂ μ) (p : UpperTri N)
    {d : ℕ} (hd : 1 ≤ d) {f : (UpperTri N → ℝ) → E} (hf : Integrable f (Measure.pi ν))
    {Ω : Set (UpperTri N → ℝ)} (hΩ : MeasurableSet Ω)
    {A B C_prob M : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hM1 : μ d ≤ M) (hM2 : μ (2 * d) ≤ M)
    (hprob : (Measure.pi ν).real Ωᶜ ≤ C_prob / (N : ℝ) ^ 18)
    (hgood : ∀ x ∈ Ω, ‖f x‖ ≤ A * |x p| ^ d)
    (hdet : ∀ x, ‖f x‖ ≤ B * |x p| ^ d) :
    ‖∫ x, f x ∂Measure.pi ν‖ ≤
      A * M * (N : ℝ) ^ (-(d : ℝ) / 2) + B * (M + C_prob) * (N : ℝ) ^ (-(9 : ℝ)) := by
  rcases (isStandardRealWignerFamily_def N ν c₂ μ).mp hfam with ⟨hprob_m, _, _, _, hmom⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hμ2_nn : 0 ≤ μ (2 * d) := (hmom (2 * d) (by omega)).1.le
  obtain ⟨hw1, h1_bd⟩ := integrable_eval_abs_pow_of_wignerFamily hN hfam p hd
  obtain ⟨hw2, h2_bd⟩ := integrable_eval_abs_pow_of_wignerFamily hN hfam p (by omega : 1 ≤ 2 * d)
  let w : (UpperTri N → ℝ) → ℝ := fun x ↦ |x p| ^ d
  have hw_abs_pt : ∀ x, |w x| = |x p| ^ d := fun x ↦ abs_of_nonneg (by positivity)
  have hw_abs : (fun x ↦ |w x|) = fun x ↦ |x p| ^ d := funext hw_abs_pt
  have hw_sq : (fun x ↦ (w x) ^ 2) = fun x ↦ |x p| ^ (2 * d) := funext fun x ↦ by
    dsimp only [w]; rw [← pow_mul, mul_comm]
  have hlam : (0 : ℝ) < (N : ℝ) ^ 9 := pow_pos hNpos 9
  have hbase := norm_integral_le_of_good_event_weight hf (hw_abs ▸ hw1) (hw_sq ▸ hw2) hΩ hA hB hlam
    (fun x hx ↦ by rw [hw_abs_pt]; exact hgood x hx)
    (fun x ↦ by rw [hw_abs_pt]; exact hdet x)
  rw [hw_abs, hw_sq] at hbase
  have h1_le : ∫ x, |x p| ^ d ∂Measure.pi ν ≤ M * (N : ℝ) ^ (-(d : ℝ) / 2) :=
    h1_bd.trans (mul_le_mul_of_nonneg_right hM1 (by positivity))
  have h2_le : ∫ x, |x p| ^ (2 * d) ∂Measure.pi ν ≤ M := by
    have hrpow : (N : ℝ) ^ (-((2 * d : ℕ) : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN_ge1
        (by linarith [Nat.cast_nonneg (α := ℝ) (2 * d)])
    calc ∫ x, |x p| ^ (2 * d) ∂Measure.pi ν
        ≤ μ (2 * d) * (N : ℝ) ^ (-((2 * d : ℕ) : ℝ) / 2) := h2_bd
      _ ≤ μ (2 * d) * 1 := mul_le_mul_of_nonneg_left hrpow hμ2_nn
      _ ≤ M := by linarith
  have hinv9 : ((N : ℝ) ^ 9)⁻¹ = (N : ℝ) ^ (-(9 : ℝ)) := by
    rw [← Real.rpow_natCast (N : ℝ) 9, ← Real.rpow_neg hNpos.le]; norm_num
  have h9_18 : (N : ℝ) ^ 9 * (C_prob / (N : ℝ) ^ 18) = C_prob * (N : ℝ) ^ (-(9 : ℝ)) := by
    rw [← hinv9]; field_simp [hNpos.ne']
  have hbad : ((N : ℝ) ^ 9)⁻¹ * (∫ x, |x p| ^ (2 * d) ∂Measure.pi ν) +
      (N : ℝ) ^ 9 * (Measure.pi ν).real Ωᶜ ≤ (M + C_prob) * (N : ℝ) ^ (-(9 : ℝ)) := by
    have ha : ((N : ℝ) ^ 9)⁻¹ * (∫ x, |x p| ^ (2 * d) ∂Measure.pi ν) ≤
        M * (N : ℝ) ^ (-(9 : ℝ)) := by
      rw [hinv9, mul_comm]; exact mul_le_mul_of_nonneg_right h2_le (by positivity)
    have hb : (N : ℝ) ^ 9 * (Measure.pi ν).real Ωᶜ ≤ C_prob * (N : ℝ) ^ (-(9 : ℝ)) := by
      rw [← h9_18]; exact mul_le_mul_of_nonneg_left hprob hlam.le
    linarith
  have hAterm : A * (∫ x, |x p| ^ d ∂Measure.pi ν) ≤ A * M * (N : ℝ) ^ (-(d : ℝ) / 2) := by
    calc A * (∫ x, |x p| ^ d ∂Measure.pi ν)
        ≤ A * (M * (N : ℝ) ^ (-(d : ℝ) / 2)) := mul_le_mul_of_nonneg_left h1_le hA
      _ = A * M * (N : ℝ) ^ (-(d : ℝ) / 2) := by ring
  have hBterm := mul_le_mul_of_nonneg_left hbad hB
  linarith

/-- `symmElementary` at `upperTriIdx i l` equals `symmElementary i l`. -/
theorem symmElementary_upperTriIdx {N : ℕ} (i l : Fin N) :
    Matrix.symmElementary (upperTriIdx i l).1.1 (upperTriIdx i l).1.2 =
      Matrix.symmElementary i l := by
  have hcomm : ∀ u v : Fin N, Matrix.symmElementary u v = Matrix.symmElementary v u := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; rfl
    · rw [Matrix.symmElementary_of_ne huv, Matrix.symmElementary_of_ne (Ne.symm huv), add_comm]
  by_cases hil : i ≤ l
  · simp [upperTriIdx_def, hil]
  · simp [upperTriIdx_def, hil, hcomm]

/-- Distinct indices map to an off-diagonal `UpperTri` coordinate. -/
theorem upperTriIdx_ne_of_ne {N : ℕ} {i l : Fin N} (hil : i ≠ l) :
    (upperTriIdx i l).1.1 ≠ (upperTriIdx i l).1.2 := by
  by_cases h : i ≤ l
  · simpa [upperTriIdx_def, h] using hil
  · simpa [upperTriIdx_def, h] using hil.symm

/-- Off-diagonal resolvent identity `z · G_{ij} = ∑_l A_{il} G_{lj}` (`i ≠ j`). -/
theorem resolvent_entry_eq_sum {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) {i j : Fin N} (hij : i ≠ j) :
    z * (A - z • 1)⁻¹ i j = ∑ l : Fin N, A i l * (A - z • 1)⁻¹ l j := by
  have hdet : IsUnit (A - z • 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hA.isUnit_sub_smul_one_of_im_ne_zero hz)
  have hmul : (A - z • 1) * (A - z • 1)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hent := congrFun (congrFun hmul i) j
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply_ne hij, sub_eq_zero, Matrix.mul_apply] at hent
  exact hent.symm

/-- Product rule for `(f : ℝ → ℝ)` cast into `ℂ` multiplied by `(g : ℝ → ℂ)`. -/
theorem deriv_ofReal_mul {f : ℝ → ℝ} {g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    deriv (fun s ↦ (f s : ℂ) * g s) t =
      ((deriv f t : ℝ) : ℂ) * g t + (f t : ℂ) * deriv g t := by
  have hfd : HasDerivAt f (deriv f t) t :=
    ((hf.differentiable (by simp)).differentiableAt).hasDerivAt
  have hgd : HasDerivAt g (deriv g t) t :=
    ((hg.differentiable (by simp)).differentiableAt).hasDerivAt
  have hfc : HasDerivAt (fun s ↦ (f s : ℂ)) ((deriv f t : ℝ) : ℂ) t := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.real_smul, Complex.ofReal_one,
      mul_one] using (Complex.ofRealCLM.hasDerivAt (x := f t)).scomp t hfd
  exact (hfc.mul hgd).deriv

/-- Second derivative product rule for `(f : ℝ → ℝ)` cast into `ℂ` times `(g : ℝ → ℂ)`. -/
theorem iteratedDeriv_two_ofReal_mul {f : ℝ → ℝ} {g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    iteratedDeriv 2 (fun s ↦ (f s : ℂ) * g s) t =
      ((iteratedDeriv 2 f t : ℝ) : ℂ) * g t +
      2 * ((iteratedDeriv 1 f t : ℝ) : ℂ) * iteratedDeriv 1 g t +
      (f t : ℂ) * iteratedDeriv 2 g t := by
  have hcd_f1 : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hcd_g1 : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  have hfun : deriv (fun s ↦ (f s : ℂ) * g s) =
      fun s ↦ ((deriv f s : ℝ) : ℂ) * g s + (f s : ℂ) * deriv g s :=
    funext fun s ↦ deriv_ofReal_mul hf hg s
  rw [iteratedDeriv_succ, iteratedDeriv_one, hfun]
  have hd1 : HasDerivAt (fun s ↦ ((deriv f s : ℝ) : ℂ) * g s)
      (((deriv (deriv f) t : ℝ) : ℂ) * g t + ((deriv f t : ℝ) : ℂ) * deriv g t) t := by
    have h1 := ((hcd_f1.differentiable (by simp)).differentiableAt (x := t)).hasDerivAt
    have h1c : HasDerivAt (fun s ↦ ((deriv f s : ℝ) : ℂ)) ((deriv (deriv f) t : ℝ) : ℂ) t := by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.real_smul, Complex.ofReal_one,
        mul_one] using (Complex.ofRealCLM.hasDerivAt (x := deriv f t)).scomp t h1
    have h2 := ((hg.differentiable (by simp)).differentiableAt (x := t)).hasDerivAt
    exact h1c.mul h2
  have hd2 : HasDerivAt (fun s ↦ (f s : ℂ) * deriv g s)
      (((deriv f t : ℝ) : ℂ) * deriv g t + (f t : ℂ) * deriv (deriv g) t) t := by
    have h1 := ((hf.differentiable (by simp)).differentiableAt (x := t)).hasDerivAt
    have h1c : HasDerivAt (fun s ↦ (f s : ℂ)) ((deriv f t : ℝ) : ℂ) t := by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.real_smul, Complex.ofReal_one,
        mul_one] using (Complex.ofRealCLM.hasDerivAt (x := f t)).scomp t h1
    have h2 := ((hcd_g1.differentiable (by simp)).differentiableAt (x := t)).hasDerivAt
    exact h1c.mul h2
  rw [(hd1.fun_add hd2).deriv]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  ring

end ProbabilityTheory
