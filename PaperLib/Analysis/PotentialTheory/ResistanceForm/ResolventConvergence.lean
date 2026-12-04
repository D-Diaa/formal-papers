module

public import PaperLib.Geometry.Metric.GromovHausdorff.AmbientGlue
public import PaperLib.Analysis.PotentialTheory.ResistanceForm.CompactForm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Resolvent.Basic

import PaperLib.Analysis.PotentialTheory.ResistanceForm.CompactResolvent
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.DenseEmbedding

/-!
# Uniform Ambient Resolvent Convergence for Compact Kigami Resistance Spaces

This module proves:

1. **Finite-subset harmonic extension**
   (`PaperLib.Analysis.exists_harmonicExtension_of_kigamiTrace`):
   on any compact nonempty Kigami resistance space `(K, w)`, any prescribed values `u₀ : A₀ → ℝ`
   on a nonempty finite subset `A₀ ⊆ K` extend to `h : C(K, ℝ)` with
   `traceSupEnergy w h = ENNReal.ofReal (networkEnergy (w A₀ hA₀) u₀)`.
2. **Quadratic variational characterization**
   (`PaperLib.Analysis.variational_le_of_kigamiWeakPairing`):
   the Kigami `α`-resolvent weak Euler–Lagrange pairing implies the strong quadratic variational
   minimization inequality with `L²(μ)` coercivity remainder `α ∫ (v - u)² dμ`.
3. **Uniform ambient resolvent convergence**
   (`PaperLib.Analysis.kigami_resolvent_tendsto_of_ambient` and
   `PaperLib.Analysis.kigami_semigroup_resolvent_tendsto_of_ambient`): given compact Kigami
   resistance spaces
   `(Kn n, wn n, μn n)` and `(K, w, μ)` isometrically embedded into a compact metric space `Z` with
   two-sided Hausdorff proximity and weak measure convergence on `C(Z, ℝ)`, the Kigami
   `α`-resolvents converge uniformly on nearby points in `Z`.

All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory PaperLib.ProbabilityTheory Set Topology
open scoped ENNReal NNReal Matrix

namespace PaperLib.Analysis

/-! ### Elementary Analytic and Matrix Helpers -/

private lemma integrable_of_continuous_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable ‖(⟨f, hf⟩ : C(X, ℝ))‖
    (Filter.Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm ⟨f, hf⟩ x)

private lemma integral_sub_le_of_pointwise_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f₁ f₂ : X → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) {C : ℝ}
    (hle : ∀ x, f₁ x - f₂ x ≤ C) :
    ∫ x, f₁ x ∂μ - ∫ x, f₂ x ∂μ ≤ C * μ.real Set.univ := by
  rw [← integral_sub (integrable_of_continuous_compact hf₁) (integrable_of_continuous_compact hf₂)]
  simpa [integral_const, smul_eq_mul, mul_comm] using
    integral_mono (integrable_of_continuous_compact (hf₁.sub hf₂)) (integrable_const C) hle

private lemma measure_real_univ_pos_of_openPos {X : Type*} [TopologicalSpace X] [Nonempty X]
    [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    0 < μ.real Set.univ :=
  ENNReal.toReal_pos (isOpen_univ.measure_pos μ Set.univ_nonempty).ne' (measure_ne_top μ Set.univ)

private lemma eq_zero_of_integral_sq_eq_zero_compact {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (f : C(X, ℝ)) (h : ∫ x, (f x) ^ 2 ∂μ = 0) : f = 0 := by
  ext x; by_contra hfx
  have hpos := (integral_pos_iff_support_of_nonneg (fun y ↦ sq_nonneg (f y))
    (integrable_of_continuous_compact (μ := μ) (f.continuous.pow 2))).mpr
    ((isOpen_ne_fun (f.continuous.pow 2) continuous_const).measure_pos μ ⟨x, pow_ne_zero 2 hfx⟩)
  linarith

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
  (Real.sqrt_le_sqrt (by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)])).trans_eq
    (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)))

private def equivFinImage {X : Type*} [DecidableEq X] {m : ℕ} (f : Fin m → X)
    (hf : Function.Injective f) : Fin m ≃ (Finset.univ.image f) :=
  Equiv.ofBijective (fun i ↦ ⟨f i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h ↦ hf (Subtype.mk.inj h), fun z ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp z.2; exact ⟨i, Subtype.ext hi⟩⟩

private lemma tendsto_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∏ i ∈ s, f i n) atTop (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma matrix_tendsto_det {I : Type*} [Fintype I] [DecidableEq I]
    {M : ℕ → Matrix I I ℝ} {M₀ : Matrix I I ℝ}
    (hM : ∀ p q : I, Tendsto (fun k ↦ M k p q) atTop (𝓝 (M₀ p q))) :
    Tendsto (fun k ↦ (M k).det) atTop (𝓝 M₀.det) := by
  simp_rw [Matrix.det_apply]
  exact tendsto_finset_sum _ fun σ _ ↦
    Tendsto.const_smul (tendsto_finset_prod _ fun i _ ↦ hM (σ i) i) _

private lemma matrix_tendsto_inv {I : Type*} [Fintype I] [DecidableEq I]
    {M : ℕ → Matrix I I ℝ} {M₀ : Matrix I I ℝ}
    (hM : ∀ p q : I, Tendsto (fun k ↦ M k p q) atTop (𝓝 (M₀ p q)))
    (hdet : M₀.det ≠ 0) (p q : I) :
    Tendsto (fun k ↦ (M k)⁻¹ p q) atTop (𝓝 (M₀⁻¹ p q)) := by
  have hadj : Tendsto (fun k ↦ (M k).adjugate p q) atTop (𝓝 (M₀.adjugate p q)) := by
    simp_rw [Matrix.adjugate_apply]
    refine matrix_tendsto_det fun r s ↦ ?_
    by_cases hrq : r = q
    · subst hrq; simp [Matrix.updateRow_self]
    · simpa [Matrix.updateRow_ne hrq] using hM r s
  simp_rw [show ∀ A : Matrix I I ℝ, A⁻¹ p q = A.det⁻¹ * A.adjugate p q
    from fun A ↦ by rw [Matrix.inv_def]; simp [Ring.inverse_eq_inv']]
  exact ((matrix_tendsto_det hM).inv₀ hdet).mul hadj

private lemma networkEnergy_comp_equiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ V₂) (c : V₂ → V₂ → ℝ≥0) (f : V₂ → ℝ) :
    networkEnergy (fun x y ↦ c (e x) (e y)) (f ∘ e) = networkEnergy c f := by
  rw [networkEnergy_eq_half_sum_sq, networkEnergy_eq_half_sum_sq]; congr 1
  exact Fintype.sum_equiv e _ _ fun _ ↦ Fintype.sum_equiv e _ _ fun _ ↦ rfl

private lemma effectiveConductance_comp_equiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ V₂) (c : V₂ → V₂ → ℝ≥0) (S T : Set V₁) :
    effectiveConductance (fun x y ↦ c (e x) (e y)) S T =
      effectiveConductance c (e '' S) (e '' T) := by
  rw [effectiveConductance_def, effectiveConductance_def]; congr 1; ext r; constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨g ∘ e.symm, mem_voltageSet_iff.mpr
      ⟨by rintro _ ⟨x, hx, rfl⟩; simp [(mem_voltageSet_iff.mp hg).1 x hx],
       by rintro _ ⟨x, hx, rfl⟩; simp [(mem_voltageSet_iff.mp hg).2 x hx]⟩, ?_⟩
    rw [← networkEnergy_comp_equiv e c (g ∘ e.symm)]
    exact congrArg (networkEnergy _) (funext fun _ ↦ by simp)
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f ∘ e, mem_voltageSet_iff.mpr
      ⟨fun x hx ↦ (mem_voltageSet_iff.mp hf).1 (e x) ⟨x, hx, rfl⟩,
       fun x hx ↦ (mem_voltageSet_iff.mp hf).2 (e x) ⟨x, hx, rfl⟩⟩, networkEnergy_comp_equiv e c f⟩

private lemma restrictedLaplacianMatrix_row_sum' {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → V → ℝ≥0} (hdiag : ∀ v, c v v = 0) (o : V) (x : {v : V // v ≠ o}) :
    ∑ y : {v : V // v ≠ o}, restrictedLaplacianMatrix c o x y = (c x.1 o : ℝ) := by
  have hsum : ∑ y : {v : V // v ≠ o},
      (if x = y then vertexConductance c x.1 else -(c x.1 y.1 : ℝ)) =
      vertexConductance c x.1 - ∑ y ∈ Finset.univ.erase x, (c x.1 y.1 : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun y hy ↦ by simp [(Finset.mem_erase.mp hy).1.symm]
  simp only [restrictedLaplacianMatrix_apply, hsum]
  rw [vertexConductance_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ o)]
  have hbij : ∑ y ∈ Finset.univ.erase x, (c x.1 y.1 : ℝ) =
      ∑ v ∈ Finset.univ.erase o, (c x.1 v : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ x.1⟩),
      hdiag x.1, NNReal.coe_zero, zero_add]
    exact Finset.sum_bij (fun (y : {v : V // v ≠ o}) _ ↦ y.1)
      (fun y hy ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hy).1 (Subtype.ext h),
        Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ y.1⟩⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1⟩,
        Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hv).1 (congrArg Subtype.val h),
          Finset.mem_univ _⟩, rfl⟩) (fun _ _ ↦ rfl)
  rw [hbij]; ring

private lemma pullback_greenMatrix_props {K : Type*} [MetricSpace K] {m : ℕ}
    {w : ∀ A : Finset K, A.Nonempty → A → A → ℝ≥0}
    (hw_net : ∀ (A : Finset K) (hA : A.Nonempty), IsConductanceNetwork (w A hA))
    (hw_diag : ∀ (A : Finset K) (hA : A.Nonempty) (a : A), w A hA a a = 0)
    (hw_eff : ∀ (A : Finset K) (hA : A.Nonempty) (a b : A), a ≠ b →
      0 < effectiveConductance (w A hA) {a} {b} ∧ dist a.1 b.1 = effectiveResistance (w A hA) a b)
    {B : Finset K} (hB : B.Nonempty) (e : Fin m ≃ B) (o : Fin m)
    {c : Fin m → Fin m → ℝ≥0} (hc : ∀ i j, c i j = w B hB (e i) (e j)) :
    IsConductanceNetwork c ∧ (∀ i, c i i = 0) ∧
      IsUnit (restrictedLaplacianMatrix c o).det ∧
      ∀ p q : {i : Fin m // i ≠ o}, (restrictedLaplacianMatrix c o)⁻¹ p q =
        (1 / 2 : ℝ) * (dist (e p.1).1 (e o).1 + dist (e q.1).1 (e o).1 -
          dist (e p.1).1 (e q.1).1) := by
  have hc_eq : c = fun i j ↦ w B hB (e i) (e j) := funext fun i ↦ funext fun j ↦ hc i j
  subst hc_eq
  have hc_net : IsConductanceNetwork (fun i j ↦ w B hB (e i) (e j)) :=
    isConductanceNetwork_iff.mpr fun i j ↦ (hw_net B hB).symm (e i) (e j)
  have hc_diag : ∀ i, w B hB (e i) (e i) = 0 := fun i ↦ hw_diag B hB (e i)
  have hc_eff : ∀ i j : Fin m, i ≠ j →
      0 < effectiveConductance (fun x y ↦ w B hB (e x) (e y)) {i} {j} ∧
      dist (e i).1 (e j).1 = effectiveResistance (fun x y ↦ w B hB (e x) (e y)) i j :=
    fun i j hij ↦ by
      have hEC : effectiveConductance (fun x y ↦ w B hB (e x) (e y)) {i} {j} =
          effectiveConductance (w B hB) {e i} {e j} := by
        rw [effectiveConductance_comp_equiv e (w B hB), Set.image_singleton, Set.image_singleton]
      rw [hEC, effectiveResistance_def, hEC, ← effectiveResistance_def]
      exact hw_eff B hB (e i) (e j) (fun h ↦ hij (e.injective h))
  refine ⟨hc_net, hc_diag, (Matrix.isUnit_iff_isUnit_det _).mp
    (restrictedLaplacianMatrix_isUnit hc_net hc_diag (fun i j hij ↦ (hc_eff i j hij).1) o),
    fun p q ↦ ?_⟩
  rw [greenMatrix_apply_eq hc_net hc_diag (fun i j hij ↦ (hc_eff i j hij).1) o p q,
    ← (hc_eff p.1 o p.2).2, ← (hc_eff q.1 o q.2).2]
  by_cases hpq : p = q
  · subst hpq; rw [effectiveResistance_self, dist_self]
  · rw [← (hc_eff p.1 q.1 (fun h ↦ hpq (Subtype.ext h))).2]

/-! ### Finite-Network Energy Convergence from Pairwise Distance Convergence -/

section ConductanceLimit

universe u₁ u₂

private lemma tendsto_networkEnergy_of_dist_tendsto
    {Xk : ℕ → Type u₁} [∀ k, MetricSpace (Xk k)] [∀ k, DecidableEq (Xk k)]
    {wk : ∀ k (A : Finset (Xk k)), A.Nonempty → A → A → ℝ≥0}
    (hwk_net : ∀ k (A : Finset (Xk k)) (hA : A.Nonempty), IsConductanceNetwork (wk k A hA))
    (hwk_diag : ∀ k (A : Finset (Xk k)) (hA : A.Nonempty) (a : A), wk k A hA a a = 0)
    (hwk_eff : ∀ k (A : Finset (Xk k)) (hA : A.Nonempty) (a b : A), a ≠ b →
      0 < effectiveConductance (wk k A hA) {a} {b} ∧
        dist a.1 b.1 = effectiveResistance (wk k A hA) a b)
    {K : Type u₂} [MetricSpace K]
    {w : ∀ (A : Finset K), A.Nonempty → A → A → ℝ≥0}
    (hw_net : ∀ (A : Finset K) (hA : A.Nonempty), IsConductanceNetwork (w A hA))
    (hw_diag : ∀ (A : Finset K) (hA : A.Nonempty) (a : A), w A hA a a = 0)
    (hw_eff : ∀ (A : Finset K) (hA : A.Nonempty) (a b : A), a ≠ b →
      0 < effectiveConductance (w A hA) {a} {b} ∧ dist a.1 b.1 = effectiveResistance (w A hA) a b)
    {A : Finset K} (hA : A.Nonempty) {m : ℕ} (hm : 1 ≤ m) (eA : Fin m ≃ A)
    (b : ∀ k, Fin m → Xk k)
    (hdist : ∀ i j : Fin m,
      Tendsto (fun k ↦ dist (b k i) (b k j)) atTop (𝓝 (dist (eA i).1 (eA j).1)))
    (fk : ℕ → Fin m → ℝ) (f : A → ℝ)
    (hf : ∀ i : Fin m, Tendsto (fun k ↦ fk k i) atTop (𝓝 (f (eA i)))) :
    let Bk : ∀ k, Finset (Xk k) := fun k ↦ Finset.univ.image (b k)
    let hBk : ∀ k, (Bk k).Nonempty :=
      fun k ↦ ⟨b k ⟨0, by omega⟩, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
    let ck : ℕ → Fin m → Fin m → ℝ≥0 := fun k i j ↦
      wk k (Bk k) (hBk k) ⟨b k i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
        ⟨b k j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
    (∀ᶠ k in atTop, Function.Injective (b k)) ∧
    Tendsto (fun k ↦ networkEnergy (ck k) (fk k)) atTop (𝓝 (networkEnergy (w A hA) f)) := by
  intro Bk hBk ck
  let o : Fin m := ⟨0, by omega⟩; let c : Fin m → Fin m → ℝ≥0 := fun i j ↦ w A hA (eA i) (eA j)
  have hinj_ev : ∀ᶠ k in atTop, Function.Injective (b k) := by
    have hall : ∀ᶠ k in atTop, ∀ p : Fin m × Fin m, p.1 ≠ p.2 → b k p.1 ≠ b k p.2 :=
      Filter.eventually_all.mpr fun p ↦ by
        by_cases hp : p.1 = p.2
        · exact Filter.Eventually.of_forall fun _ h ↦ absurd hp h
        · filter_upwards [(hdist p.1 p.2).eventually (Ioi_mem_nhds
            (dist_pos.mpr fun h ↦ hp (eA.injective (Subtype.ext h))))] with k hk _
          exact dist_pos.mp hk
    filter_upwards [hall] with k hk i j hij; by_contra hne; exact hk (i, j) hne hij
  have hck_lim : ∀ i j : Fin m, Tendsto (fun k ↦ (ck k i j : ℝ)) atTop (𝓝 (c i j : ℝ)) := by
    by_cases hm1 : m = 1
    · intro i j; have hij : i = j := by omega
      subst hij; simp [ck, c, hwk_diag, hw_diag]
    · obtain ⟨hc_net, hc_diag, hL_det, hG_eq⟩ :=
        pullback_greenMatrix_props hw_net hw_diag hw_eff hA eA o (c := c) (fun _ _ ↦ rfl)
      let L := restrictedLaplacianMatrix c o
      have hG_det : L⁻¹.det ≠ 0 := fun h0 ↦ by
        have hmul : L.det * L⁻¹.det = 1 := by
          rw [← Matrix.det_mul, Matrix.mul_nonsing_inv L hL_det, Matrix.det_one]
        rw [h0, mul_zero] at hmul; norm_num at hmul
      let Gk : ℕ → Matrix {i : Fin m // i ≠ o} {i : Fin m // i ≠ o} ℝ := fun k p q ↦
        (1 / 2 : ℝ) * (dist (b k p.1) (b k o) + dist (b k q.1) (b k o) - dist (b k p.1) (b k q.1))
      have hGk_inv_lim : ∀ p q : {i : Fin m // i ≠ o},
          Tendsto (fun k ↦ (Gk k)⁻¹ p q) atTop (𝓝 (L p q)) := fun p q ↦ by
        rw [← Matrix.nonsing_inv_nonsing_inv L hL_det]
        refine matrix_tendsto_inv (fun p' q' ↦ ?_) hG_det p q
        rw [hG_eq p' q']
        exact Tendsto.const_mul _ (((hdist p'.1 o).add (hdist q'.1 o)).sub (hdist p'.1 q'.1))
      have hLk_eq_ev : ∀ᶠ k in atTop, restrictedLaplacianMatrix (ck k) o = (Gk k)⁻¹ ∧
          IsConductanceNetwork (ck k) ∧ (∀ i, ck k i i = 0) := by
        filter_upwards [hinj_ev] with k hk
        obtain ⟨hck_net, hck_diag, hLk_det, hGk_pt⟩ :=
          pullback_greenMatrix_props (hwk_net k) (hwk_diag k) (hwk_eff k) (hBk k)
            (equivFinImage (b k) hk) o (c := ck k) (fun _ _ ↦ rfl)
        have hGk_eq : (restrictedLaplacianMatrix (ck k) o)⁻¹ = Gk k := by ext p q; exact hGk_pt p q
        exact ⟨by rw [← hGk_eq, Matrix.nonsing_inv_nonsing_inv _ hLk_det], hck_net, hck_diag⟩
      have hrow : ∀ (r : Fin m) (hr : r ≠ o),
          Tendsto (fun k ↦ (ck k r o : ℝ)) atTop (𝓝 (c r o : ℝ)) := fun r hr ↦ by
        have hsum := tendsto_finset_sum Finset.univ fun q _ ↦ hGk_inv_lim ⟨r, hr⟩ q
        rw [restrictedLaplacianMatrix_row_sum' hc_diag o ⟨r, hr⟩] at hsum
        exact hsum.congr' (hLk_eq_ev.mono fun k hk ↦ by
          rw [← hk.1, restrictedLaplacianMatrix_row_sum' hk.2.2 o ⟨r, hr⟩])
      intro i j
      by_cases hij : i = j
      · subst hij; exact tendsto_const_nhds.congr'
          (hLk_eq_ev.mono fun k hk ↦ by dsimp only; rw [hk.2.2 i, hc_diag i])
      · by_cases hi : i = o
        · subst hi; rw [show c o j = c j o from hc_net.symm o j]
          exact (hrow j (Ne.symm hij)).congr' (hLk_eq_ev.mono fun k hk ↦ by
            dsimp only; rw [hk.2.1.symm j o])
        · by_cases hj : j = o
          · subst hj; exact hrow i hi
          · have hneg := (hGk_inv_lim ⟨i, hi⟩ ⟨j, hj⟩).neg
            rw [show -(L ⟨i, hi⟩ ⟨j, hj⟩) = (c i j : ℝ) by
              simp [L, restrictedLaplacianMatrix_apply, Subtype.ext_iff, hij]] at hneg
            exact hneg.congr' (hLk_eq_ev.mono fun k hk ↦ by
              rw [← hk.1]; simp [restrictedLaplacianMatrix_apply, Subtype.ext_iff, hij])
  refine ⟨hinj_ev, ?_⟩
  rw [← networkEnergy_comp_equiv eA (w A hA) f]; simp_rw [networkEnergy_eq_half_sum_sq]
  exact Tendsto.const_mul _ (tendsto_finset_sum _ fun i _ ↦ tendsto_finset_sum _ fun j _ ↦
    (hck_lim i j).mul (((hf i).sub (hf j)).pow 2))

end ConductanceLimit

/-! ### General Finite-Subset Harmonic Extension -/

private lemma eq_of_networkEnergy_eq_trace {K : Type*} [MetricSpace K]
    {w : ∀ A : Finset K, A.Nonempty → A → A → ℝ≥0}
    (hw_net : ∀ (A : Finset K) (hA : A.Nonempty), IsConductanceNetwork (w A hA))
    (hw_diag : ∀ (A : Finset K) (hA : A.Nonempty) (a : A), w A hA a a = 0)
    (hw_eff : ∀ (A : Finset K) (hA : A.Nonempty) (a b : A), a ≠ b →
      0 < effectiveConductance (w A hA) {a} {b} ∧ dist a.1 b.1 = effectiveResistance (w A hA) a b)
    {A₀ B : Finset K} (hAB : A₀ ⊆ B) (hA₀ : A₀.Nonempty) (hB : B.Nonempty)
    {u₀ : A₀ → ℝ} {f₁ f₂ : B → ℝ}
    (hf₁ : ∀ a : A₀, f₁ ⟨a.1, hAB a.2⟩ = u₀ a) (hf₂ : ∀ a : A₀, f₂ ⟨a.1, hAB a.2⟩ = u₀ a)
    (hE₁ : networkEnergy (w B hB) f₁ = networkEnergy (w A₀ hA₀) u₀)
    (hE₂ : networkEnergy (w B hB) f₂ = networkEnergy (w A₀ hA₀) u₀) : f₁ = f₂ := by
  classical
  let m : B → ℝ := (1 / 2 : ℝ) • (f₁ + f₂); let d : B → ℝ := (1 / 2 : ℝ) • (f₁ - f₂)
  let mExt : K → ℝ := fun z ↦ if hz : z ∈ B then m ⟨z, hz⟩ else 0
  have hm_ge : networkEnergy (w A₀ hA₀) u₀ ≤ networkEnergy (w B hB) m := by
    have hmono := networkEnergy_mono_of_kigamiTrace hw_net hw_diag hw_eff hAB hA₀ hB mExt
    have hL : (fun a : A₀ ↦ mExt a.1) = u₀ := funext fun a ↦ by
      simp only [mExt, hAB a.2, ↓reduceDIte, m, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        hf₁ a, hf₂ a]; ring
    have hR : (fun b : B ↦ mExt b.1) = m := funext fun b ↦ by simp [mExt, b.2]
    rwa [hL, hR] at hmono
  have hpar : networkEnergy (w B hB) (f₁ + f₂) + networkEnergy (w B hB) (f₁ - f₂) =
      2 * networkEnergy (w B hB) f₁ + 2 * networkEnergy (w B hB) f₂ := by
    rw [networkEnergy_def, networkEnergy_def, networkEnergy_def, networkEnergy_def,
      networkDirichlet_add_left, networkDirichlet_add_right, networkDirichlet_add_right,
      networkDirichlet_sub_left, networkDirichlet_sub_right, networkDirichlet_sub_right]; ring
  have hhalf : ∀ g : B → ℝ, networkEnergy (w B hB) ((1 / 2 : ℝ) • g) =
      (1 / 4 : ℝ) * networkEnergy (w B hB) g := fun g ↦ by
    rw [networkEnergy_eq_half_sum_sq, networkEnergy_eq_half_sum_sq]
    simp_rw [Pi.smul_apply, smul_eq_mul, show ∀ x y : B,
      (w B hB x y : ℝ) * ((1 / 2 : ℝ) * g x - (1 / 2 : ℝ) * g y) ^ 2 =
        (1 / 4 : ℝ) * ((w B hB x y : ℝ) * (g x - g y) ^ 2) from fun _ _ ↦ by ring,
      ← Finset.mul_sum]; ring
  have hconst := (networkEnergy_eq_zero_iff_const (hw_net B hB)
    (fun a b hab ↦ (hw_eff B hB a b hab).1) d).mp
    (le_antisymm (by linarith [hhalf (f₁ + f₂), hhalf (f₁ - f₂)]) (networkEnergy_nonneg _ _))
  obtain ⟨a₀, ha₀⟩ := hA₀
  funext z; have hz := hconst z ⟨a₀, hAB ha₀⟩
  simp only [d, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hf₁ ⟨a₀, ha₀⟩, hf₂ ⟨a₀, ha₀⟩,
    sub_self, mul_zero] at hz
  linarith

/-- General finite-subset harmonic extension on a compact Kigami resistance metric space:
any prescribed values `u₀ : A₀ → ℝ` on a nonempty finite subset `A₀ ⊆ K` extend to a continuous
function `h : C(K, ℝ)` whose trace-supremum energy equals `networkEnergy (w A₀ hA₀) u₀`. -/
theorem exists_harmonicExtension_of_kigamiTrace {K : Type*} [MetricSpace K] [CompactSpace K]
    [Nonempty K] {w : ∀ A : Finset K, A.Nonempty → A → A → ℝ≥0}
    (hw_net : ∀ (A : Finset K) (hA : A.Nonempty), IsConductanceNetwork (w A hA))
    (hw_diag : ∀ (A : Finset K) (hA : A.Nonempty) (a : A), w A hA a a = 0)
    (hw_eff : ∀ (A : Finset K) (hA : A.Nonempty) (a b : A), a ≠ b →
      0 < effectiveConductance (w A hA) {a} {b} ∧ dist a.1 b.1 = effectiveResistance (w A hA) a b)
    (A₀ : Finset K) (hA₀ : A₀.Nonempty) (u₀ : A₀ → ℝ) :
    ∃ h : C(K, ℝ), (∀ a : A₀, h a.1 = u₀ a) ∧
      traceSupEnergy w h = ENNReal.ofReal (networkEnergy (w A₀ hA₀) u₀) := by
  classical
  obtain ⟨d₀, hd₀⟩ := TopologicalSpace.exists_dense_seq K
  let A : ℕ → Finset K := fun n ↦ A₀ ∪ (Finset.range n).image d₀
  have hA₀_sub : ∀ n, A₀ ⊆ A n := fun _ ↦ Finset.subset_union_left
  have hAne : ∀ n, (A n).Nonempty := fun n ↦ hA₀.mono (hA₀_sub n)
  have hAmono : ∀ {m n : ℕ}, m ≤ n → A m ⊆ A n := fun hmn ↦
    Finset.union_subset_union_right (Finset.image_subset_image (Finset.range_mono hmn))
  let Dset : Set K := (A₀ : Set K) ∪ Set.range d₀
  have hD_dense : Dense Dset := hd₀.mono Set.subset_union_right
  let E₀ : ℝ := networkEnergy (w A₀ hA₀) u₀; have hE₀_nn : 0 ≤ E₀ := networkEnergy_nonneg _ _
  choose fn hfn_eq hfn_E using fun n ↦ exists_extension_eq_networkEnergy_of_kigamiTrace
    hw_net hw_diag hw_eff (hA₀_sub n) hA₀ (hAne n) u₀
  have hcompat : ∀ {m n : ℕ} (hmn : m ≤ n) (a : A m), fn n ⟨a.1, hAmono hmn a.2⟩ = fn m a :=
    fun {m n} hmn ↦ by
      let g : A m → ℝ := fun a ↦ fn n ⟨a.1, hAmono hmn a.2⟩
      let gExt : K → ℝ := fun z ↦ if hz : z ∈ A n then fn n ⟨z, hz⟩ else 0
      have hR : (fun a : A m ↦ gExt a.1) = g := funext fun a ↦ by simp [gExt, g, hAmono hmn a.2]
      have hgle : networkEnergy (w (A m) (hAne m)) g ≤ E₀ := by
        have hm := networkEnergy_mono_of_kigamiTrace hw_net hw_diag hw_eff (hAmono hmn)
          (hAne m) (hAne n) gExt
        rw [hR, show (fun a : A n ↦ gExt a.1) = fn n from funext fun a ↦ by simp [gExt, a.2],
          hfn_E n] at hm; exact hm
      have hgge : E₀ ≤ networkEnergy (w (A m) (hAne m)) g := by
        have hm := networkEnergy_mono_of_kigamiTrace hw_net hw_diag hw_eff (hA₀_sub m) hA₀
          (hAne m) gExt
        rwa [show (fun a : A₀ ↦ gExt a.1) = u₀ from funext fun a ↦ by
          simp [gExt, hA₀_sub n a.2, hfn_eq n a], hR] at hm
      exact fun a ↦ congrFun (eq_of_networkEnergy_eq_trace hw_net hw_diag hw_eff (hA₀_sub m) hA₀
        (hAne m) (fun b ↦ hfn_eq n b) (fun b ↦ hfn_eq m b) (le_antisymm hgle hgge) (hfn_E m)) a
  have hex_idx : ∀ z : Dset, ∃ n : ℕ, z.1 ∈ A n := fun z ↦ by
    rcases z.2 with hz0 | ⟨k, hk⟩
    · exact ⟨0, hA₀_sub 0 hz0⟩
    · exact ⟨k + 1, Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), hk⟩)⟩
  let h₀ : Dset → ℝ := fun z ↦ fn (hex_idx z).choose ⟨z.1, (hex_idx z).choose_spec⟩
  have hh₀_eq : ∀ (n : ℕ) (z : Dset) (hz : z.1 ∈ A n), h₀ z = fn n ⟨z.1, hz⟩ := fun n z hz ↦
    (hcompat (le_max_left _ n) ⟨z.1, (hex_idx z).choose_spec⟩).symm.trans
      (hcompat (le_max_right _ n) ⟨z.1, hz⟩)
  have hh₀_uc : UniformContinuous h₀ := Metric.uniformContinuous_iff.mpr fun ε hε ↦ by
    refine ⟨ε ^ 2 / (E₀ + 1), div_pos (sq_pos_of_pos hε) (by linarith), fun z₁ z₂ hlt ↦ ?_⟩
    let N := max (hex_idx z₁).choose (hex_idx z₂).choose
    have hsq : (h₀ z₁ - h₀ z₂) ^ 2 ≤ dist z₁.1 z₂.1 * E₀ := by
      dsimp only [E₀]; rw [hh₀_eq N z₁ (hAmono (le_max_left _ _) (hex_idx z₁).choose_spec),
        hh₀_eq N z₂ (hAmono (le_max_right _ _) (hex_idx z₂).choose_spec), ← hfn_E N]
      exact sq_sub_le_dist_mul_networkEnergy hw_eff (hAne N) (fn N)
    have hlt2 : (h₀ z₁ - h₀ z₂) ^ 2 < ε ^ 2 :=
      hsq.trans_lt ((mul_le_mul_of_nonneg_left (by linarith) dist_nonneg).trans_lt
        ((mul_lt_mul_of_pos_right hlt (by linarith)).trans_eq (div_mul_cancel₀ _ (by linarith))))
    rw [Real.dist_eq]; nlinarith [abs_nonneg (h₀ z₁ - h₀ z₂), sq_abs (h₀ z₁ - h₀ z₂)]
  have hex_lim : ∀ a : K, ∃ b : ℝ, Tendsto h₀ (comap Subtype.val (𝓝 a)) (𝓝 b) := fun a ↦
    CompleteSpace.complete ((Metric.cauchy_iff.mpr
      ⟨Filter.comap_neBot_iff.mpr fun t ht ↦ by
          obtain ⟨z, hzt, hzD⟩ :=
            (mem_closure_iff_nhds.mp (hD_dense a)) t ht; exact ⟨⟨z, hzD⟩, hzt⟩,
       fun ε hε ↦ ⟨Subtype.val ⁻¹' Metric.ball a (ε / 2),
        Filter.preimage_mem_comap (Metric.ball_mem_nhds a (half_pos hε)), fun u hu v hv ↦ by
          have hd1 : dist u.1 a < ε / 2 := hu; have hd2 : dist v.1 a < ε / 2 := hv
          have := dist_triangle u.1 a v.1; rw [dist_comm a v.1] at this; change dist u.1 v.1 < ε
          linarith⟩⟩).map hh₀_uc)
  let hC : C(K, ℝ) := ⟨hD_dense.extend h₀, hD_dense.continuous_extend hex_lim⟩
  have hh_eq_D : ∀ z : Dset, hC z.1 = h₀ z := fun z ↦ hD_dense.extend_eq hh₀_uc.continuous z
  have hh_eq_A₀ : ∀ a : A₀, hC a.1 = u₀ a := fun a ↦ by
    rw [hh_eq_D ⟨a.1, Or.inl a.2⟩, hh₀_eq 0 ⟨a.1, Or.inl a.2⟩ (hA₀_sub 0 a.2), hfn_eq 0 a]
  have hE_D : ∀ (F : Finset K) (hF : F.Nonempty), (∀ z ∈ F, z ∈ Dset) →
      networkEnergy (w F hF) (fun z : F ↦ hC z.1) ≤ E₀ := fun F hF hFD ↦ by
    let idx : K → ℕ := fun z ↦ if hz : z ∈ Dset then (hex_idx ⟨z, hz⟩).choose else 0
    let N : ℕ := F.sup idx
    have hFA : F ⊆ A N := fun z hz ↦
      hAmono (by simpa [idx, hFD z hz] using Finset.le_sup (f := idx) hz)
        (hex_idx ⟨z, hFD z hz⟩).choose_spec
    have hEq_AN : (fun a : A N ↦ hC a.1) = fn N := funext fun a ↦ by
      have haD : a.1 ∈ Dset := by
        rcases Finset.mem_union.mp a.2 with ha0 | ha_im
        · exact Or.inl ha0
        · obtain ⟨k, _, hka⟩ := Finset.mem_image.mp ha_im; exact Or.inr ⟨k, hka⟩
      rw [hh_eq_D ⟨a.1, haD⟩, hh₀_eq N ⟨a.1, haD⟩ a.2]
    exact (networkEnergy_mono_of_kigamiTrace hw_net hw_diag hw_eff hFA hF (hAne N) hC).trans_eq
      (by rw [hEq_AN, hfn_E N])
  refine ⟨hC, hh_eq_A₀, le_antisymm ?_ ?_⟩
  · rw [traceSupEnergy_def]; refine iSup₂_le fun B hB ↦ ENNReal.ofReal_le_ofReal ?_
    set m := B.card; have hm : 1 ≤ m := Finset.card_pos.mpr hB
    let eB : Fin m ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
    have happrox : ∀ i : Fin m, ∃ s : ℕ → K, (∀ k, s k ∈ Dset) ∧ Tendsto s atTop (𝓝 (eB i).1) :=
      fun i ↦ by
        have hex : ∀ k : ℕ, ∃ z : K, z ∈ Dset ∧ dist z (eB i).1 < (1 : ℝ) / (k + 1) := fun k ↦ by
          obtain ⟨z, hzB, hzD⟩ := (mem_closure_iff_nhds.mp (hD_dense (eB i).1))
            (Metric.ball (eB i).1 ((1 : ℝ) / (k + 1))) (Metric.ball_mem_nhds _ (by positivity))
          exact ⟨z, hzD, hzB⟩
        choose s hsD hs_dist using hex
        refine ⟨s, hsD, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        exact ⟨N, fun k hk ↦ (hs_dist k).trans_le ((one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hk 1)).trans hN.le)⟩
    choose b hbD hb_lim using happrox
    obtain ⟨hinj_ev, hEk_tendsto⟩ := tendsto_networkEnergy_of_dist_tendsto
      (Xk := fun _ ↦ K) (wk := fun _ ↦ w) (fun _ ↦ hw_net) (fun _ ↦ hw_diag) (fun _ ↦ hw_eff)
      hw_net hw_diag hw_eff hB hm eB (fun k i ↦ b i k) (fun i j ↦ (hb_lim i).dist (hb_lim j))
      (fun k i ↦ hC (b i k)) (fun z : B ↦ hC z.1)
      (fun i ↦ (hC.continuous.tendsto (eB i).1).comp (hb_lim i))
    refine le_of_tendsto hEk_tendsto (hinj_ev.mono fun k hk ↦ ?_)
    let Bk : Finset K := Finset.univ.image (fun i : Fin m ↦ b i k)
    have hBk_ne : Bk.Nonempty :=
      ⟨b ⟨0, by omega⟩ k, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
    let ek : Fin m ≃ Bk := equivFinImage (fun i : Fin m ↦ b i k) hk
    change networkEnergy (fun i j ↦ w Bk hBk_ne (ek i) (ek j)) ((fun z : Bk ↦ hC z.1) ∘ ek) ≤ E₀
    rw [networkEnergy_comp_equiv ek (w Bk hBk_ne) (fun z : Bk ↦ hC z.1)]
    exact hE_D Bk hBk_ne fun z hz ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact hbD i k
  · rw [traceSupEnergy_def]
    exact le_iSup₂_of_le A₀ hA₀ (by rw [show (fun a : A₀ ↦ hC a.1) = u₀ from funext hh_eq_A₀])

/-! ### Quadratic Variational Inequality and McShane `1/2`-Hölder Extension -/

/-- The Kigami `α`-resolvent weak Euler–Lagrange pairing implies the strong quadratic variational
minimization inequality with `L²(μ)` coercivity remainder `α ∫ (v - u)² dμ`. -/
theorem variational_le_of_kigamiWeakPairing {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {w : ∀ A : Finset K, A.Nonempty → A → A → ℝ≥0}
    (hw_net : ∀ (A : Finset K) (hA : A.Nonempty), IsConductanceNetwork (w A hA))
    (hw_diag : ∀ (A : Finset K) (hA : A.Nonempty) (a : A), w A hA a a = 0)
    (hw_eff : ∀ (A : Finset K) (hA : A.Nonempty) (a b : A), a ≠ b →
      0 < effectiveConductance (w A hA) {a} {b} ∧ dist a.1 b.1 = effectiveResistance (w A hA) a b)
    {μ : Measure K} [IsFiniteMeasure μ] {α : ℝ} {f u v : C(K, ℝ)}
    (hu : traceSupEnergy w u < ⊤) (hv : traceSupEnergy w v < ⊤)
    (hpair : ∀ h : C(K, ℝ), traceSupEnergy w h < ⊤ →
      tracePolarizedEnergy w u h + α * ∫ x, u x * h x ∂μ = ∫ x, f x * h x ∂μ) :
    (traceSupEnergy w u).toReal + α * ∫ x, (u x) ^ 2 ∂μ - 2 * ∫ x, f x * u x ∂μ +
        α * ∫ x, (v x - u x) ^ 2 ∂μ ≤
      (traceSupEnergy w v).toReal + α * ∫ x, (v x) ^ 2 ∂μ - 2 * ∫ x, f x * v x ∂μ := by
  let d : C(K, ℝ) := v - u
  have hd : traceSupEnergy w d < ⊤ := traceSupEnergy_sub_lt_top hw_net hw_diag hw_eff hv hu
  have hvu : (⇑v : K → ℝ) = ⇑u + ⇑d := funext fun x ↦ by simp [d]
  have hE_expand : (traceSupEnergy w v).toReal =
      (traceSupEnergy w u).toReal + 2 * tracePolarizedEnergy w u d +
        (traceSupEnergy w d).toReal := by
    rw [← tracePolarizedEnergy_self w v, hvu,
      tracePolarizedEnergy_add_left hw_net hw_diag hw_eff hu hd (hvu ▸ hv),
      tracePolarizedEnergy_symm w u (⇑u + ⇑d),
      tracePolarizedEnergy_add_left hw_net hw_diag hw_eff hu hd hu,
      tracePolarizedEnergy_symm w d (⇑u + ⇑d),
      tracePolarizedEnergy_add_left hw_net hw_diag hw_eff hu hd hd,
      tracePolarizedEnergy_self w u, tracePolarizedEnergy_self w d,
      tracePolarizedEnergy_symm w d u]; ring
  have hint_sq : ∫ x, (v x) ^ 2 ∂μ =
      (∫ x, (u x) ^ 2 ∂μ) + 2 * (∫ x, u x * d x ∂μ) + ∫ x, (v x - u x) ^ 2 ∂μ := by
    have h1 : Integrable (fun x : K ↦ (u x) ^ 2) μ :=
      integrable_of_continuous_compact (μ := μ) (u.continuous.pow 2)
    have h2 : Integrable (fun x : K ↦ 2 * (u x * d x)) μ :=
      integrable_of_continuous_compact (μ := μ)
        (continuous_const.mul (u.continuous.mul d.continuous))
    have h3 : Integrable (fun x : K ↦ (v x - u x) ^ 2) μ :=
      integrable_of_continuous_compact (μ := μ) ((v.continuous.sub u.continuous).pow 2)
    have h12 : Integrable (fun x : K ↦ (u x) ^ 2 + 2 * (u x * d x)) μ := h1.add h2
    rw [show (fun x ↦ (v x) ^ 2) = fun x ↦ ((u x) ^ 2 + 2 * (u x * d x)) + (v x - u x) ^ 2 from
      funext fun x ↦ by simp only [d, ContinuousMap.coe_sub, Pi.sub_apply]; ring,
      integral_add h12 h3, integral_add h1 h2, integral_const_mul]
  have hint_f : ∫ x, f x * d x ∂μ = (∫ x, f x * v x ∂μ) - ∫ x, f x * u x ∂μ := by
    simpa [d, mul_sub] using integral_sub
      (integrable_of_continuous_compact (f.continuous.mul v.continuous))
      (integrable_of_continuous_compact (f.continuous.mul u.continuous))
  have hmul_sq : α * ∫ x, (v x) ^ 2 ∂μ =
      α * ∫ x, (u x) ^ 2 ∂μ + 2 * (α * ∫ x, u x * d x ∂μ) + α * ∫ x, (v x - u x) ^ 2 ∂μ := by
    rw [hint_sq]; ring
  linarith [hpair d hd, ENNReal.toReal_nonneg (a := traceSupEnergy w d)]

private lemma exists_holderHalf_extension {X : Type*} {Z : Type*} [Nonempty X]
    [MetricSpace X] [MetricSpace Z] [CompactSpace Z] {ι : X → Z} (hι : Isometry ι)
    (f : X → ℝ) {C B : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ x, |f x| ≤ B) (hhol : ∀ x₁ x₂, (f x₁ - f x₂) ^ 2 ≤ dist x₁ x₂ * C) :
    ∃ fhat : BoundedContinuousFunction Z ℝ,
      (∀ x, fhat (ι x) = f x) ∧
      (∀ z₁ z₂ : Z, |fhat z₁ - fhat z₂| ≤ Real.sqrt (C * dist z₁ z₂)) ∧
      (∀ z : Z, fhat z ∈ Set.Icc (-B) (B + Real.sqrt (C * Metric.diam (Set.univ : Set Z)))) := by
  let g : Z → ℝ := fun z ↦ ⨅ x : X, (f x + Real.sqrt (C * dist z (ι x)))
  have hbddBelow : ∀ z : Z, BddBelow (range fun x : X ↦ f x + Real.sqrt (C * dist z (ι x))) :=
    fun z ↦ ⟨-B, by
      rintro _ ⟨x, rfl⟩; linarith [neg_le_of_abs_le (hbdd x), Real.sqrt_nonneg (C * dist z (ι x))]⟩
  have hagree : ∀ x₀ : X, g (ι x₀) = f x₀ := fun x₀ ↦ le_antisymm
    (by simpa only [dist_self, mul_zero, Real.sqrt_zero,
      add_zero] using ciInf_le (hbddBelow (ι x₀)) x₀)
    (le_ciInf fun x ↦ by
      have h1 := Real.sqrt_le_sqrt (by linarith [hhol x₀ x] : (f x₀ - f x) ^ 2 ≤ C * dist x₀ x)
      rw [Real.sqrt_sq_eq_abs] at h1
      have h2 := (le_abs_self _).trans h1; rw [hι.dist_eq]; linarith)
  have hmod : ∀ z₁ z₂ : Z, |g z₁ - g z₂| ≤ Real.sqrt (C * dist z₁ z₂) := by
    have hone : ∀ z₁ z₂ : Z, g z₁ - g z₂ ≤ Real.sqrt (C * dist z₁ z₂) := fun z₁ z₂ ↦ by
      have hle : g z₁ - Real.sqrt (C * dist z₁ z₂) ≤ g z₂ := le_ciInf fun x ↦ by
        have htri : C * dist z₁ (ι x) ≤ C * dist z₁ z₂ + C * dist z₂ (ι x) := by
          have := mul_le_mul_of_nonneg_left (dist_triangle z₁ z₂ (ι x)) hC; linarith
        have hsq := (Real.sqrt_le_sqrt htri).trans
          (sqrt_add_le_sqrt_add_sqrt (mul_nonneg hC dist_nonneg) (mul_nonneg hC dist_nonneg))
        linarith [ciInf_le (hbddBelow z₁) x]
      linarith
    intro z₁ z₂; rw [abs_le]
    exact ⟨by have := hone z₂ z₁; rw [dist_comm] at this; linarith, hone z₁ z₂⟩
  have hcont : Continuous g := Metric.continuous_iff.mpr fun z ε hε ↦
    ⟨ε ^ 2 / (C + 1), div_pos (sq_pos_of_pos hε) (by linarith), fun z' hz' ↦ by
      have hlt : C * dist z' z < ε ^ 2 :=
        (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg).trans_lt
          ((mul_lt_mul_of_pos_left hz' (by linarith)).trans_eq (mul_div_cancel₀ _ (by linarith)))
      rw [Real.dist_eq]; exact (hmod z' z).trans_lt
        (by rw [← Real.sqrt_sq hε.le]; exact Real.sqrt_lt_sqrt (mul_nonneg hC dist_nonneg) hlt)⟩
  have hrange : ∀ z : Z, g z ∈ Set.Icc (-B) (B +
    Real.sqrt (C * Metric.diam (Set.univ : Set Z))) := fun z ↦
    ⟨le_ciInf fun x ↦ by linarith [neg_le_of_abs_le (hbdd x), Real.sqrt_nonneg (C * dist z (ι x))],
     by
      obtain ⟨x₀⟩ := ‹Nonempty X›
      have hsq : Real.sqrt (C * dist z (ι x₀)) ≤ Real.sqrt (C * Metric.diam (Set.univ : Set Z)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
          (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ z) (mem_univ (ι x₀))) hC)
      linarith [ciInf_le (hbddBelow z) x₀, (le_abs_self _).trans (hbdd x₀)]⟩
  exact ⟨BoundedContinuousFunction.mkOfCompact ⟨g, hcont⟩, hagree, hmod, hrange⟩

/-! ### Uniform Ambient Resolvent Convergence -/

section AmbientResolventConvergence

universe u₁ u₂ u₃

private lemma exists_approx_seq_of_hausdorff {Kn : ℕ → Type u₁} [∀ n, MetricSpace (Kn n)]
    [∀ n, CompactSpace (Kn n)] [∀ n, Nonempty (Kn n)]
    {K : Type u₂} {Z : Type u₃} [MetricSpace Z] {ιn : ∀ n, Kn n → Z} (hιn : ∀ n, Isometry (ιn n))
    {ι : K → Z} (hH₂ : ∀ ε > 0, ∀ᶠ n in atTop, ∀ y : K, ∃ x : Kn n, dist (ιn n x) (ι y) < ε)
    {nk : ℕ → ℕ} (hnk : Tendsto nk atTop atTop) (y : K) :
    ∃ s : ∀ k, Kn (nk k), Tendsto (fun k ↦ dist (ιn (nk k) (s k)) (ι y)) atTop (𝓝 0) := by
  choose s _ hs_min using fun k : ℕ ↦ isCompact_univ.exists_isMinOn Set.univ_nonempty
    (((hιn (nk k)).continuous.dist continuous_const).continuousOn :
      ContinuousOn (fun x : Kn (nk k) ↦ dist (ιn (nk k) x) (ι y)) Set.univ)
  refine ⟨s, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hnk.eventually (hH₂ ε hε))
  refine ⟨K₀, fun k hk ↦ ?_⟩
  obtain ⟨x, hx⟩ := hK₀ k hk y
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  exact (hs_min k (mem_univ x)).trans_lt hx

private lemma tendsto_integral_uniform_approx {Kn : ℕ → Type u₁}
    [∀ n, MetricSpace (Kn n)] [∀ n, CompactSpace (Kn n)]
    [∀ n, MeasurableSpace (Kn n)] [∀ n, BorelSpace (Kn n)]
    {K : Type u₂} [MeasurableSpace K]
    {Z : Type u₃} [MetricSpace Z]
    {μn : ∀ n, Measure (Kn n)} [∀ n, IsFiniteMeasure (μn n)]
    {μ : Measure K}
    {ιn : ∀ n, Kn n → Z} (hιn : ∀ n, Isometry (ιn n)) {ι : K → Z}
    (hweak : ∀ g : C(Z, ℝ), Tendsto (fun n ↦ ∫ x, g (ιn n x) ∂(μn n)) atTop (𝓝 (∫ y, g (ι y) ∂μ)))
    {nk : ℕ → ℕ} (hnk : Tendsto nk atTop atTop)
    {Mμ : ℝ} (hMμ_pos : 0 < Mμ) (hMμ : ∀ k, (μn (nk k)).real Set.univ ≤ Mμ)
    {hk : ℕ → BoundedContinuousFunction Z ℝ} {h : BoundedContinuousFunction Z ℝ}
    (hh_lim : Tendsto hk atTop (𝓝 h)) :
    Tendsto (fun k ↦ ∫ x, hk k (ιn (nk k) x) ∂(μn (nk k))) atTop (𝓝 (∫ y, h (ι y) ∂μ)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp ((hweak h.toContinuousMap).comp hnk) (ε / 2)
    (half_pos hε)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hh_lim (ε / (2 * Mμ)) (div_pos hε (by positivity))
  refine ⟨max K₁ K₂, fun k hk_ge ↦ ?_⟩
  have h1 := hK₁ k (le_of_max_le_left hk_ge); have h2 := hK₂ k (le_of_max_le_right hk_ge)
  dsimp only [Function.comp_apply, BoundedContinuousFunction.coe_toContinuousMap] at h1
  have hbound : |∫ x, (hk k (ιn (nk k) x) - h (ιn (nk k) x)) ∂(μn (nk k))| ≤
      dist (hk k) h * Mμ := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (μ := μn (nk k)) (C := dist (hk k) h)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        exact BoundedContinuousFunction.dist_coe_le_dist (ιn (nk k) x))).trans
      (mul_le_mul_of_nonneg_left (hMμ k) dist_nonneg)
  have hmul_lt : dist (hk k) h * Mμ < ε / 2 :=
    (mul_lt_mul_of_pos_right h2 hMμ_pos).trans_eq (by field_simp [ne_of_gt hMμ_pos])
  rw [Real.dist_eq] at h1 ⊢
  have hsub : ∫ x, (hk k (ιn (nk k) x) - h (ιn (nk k) x)) ∂(μn (nk k)) =
      (∫ x, hk k (ιn (nk k) x) ∂(μn (nk k))) - ∫ x, h (ιn (nk k) x) ∂(μn (nk k)) :=
    integral_sub
      (integrable_of_continuous_compact (μ := μn (nk k))
        (show Continuous fun x ↦ hk k (ιn (nk k) x) from
          (hk k).continuous.comp (hιn (nk k)).continuous))
      (integrable_of_continuous_compact (μ := μn (nk k))
        (show Continuous fun x ↦ h (ιn (nk k) x) from
          h.continuous.comp (hιn (nk k)).continuous))
  have htri : |(∫ x, hk k (ιn (nk k) x) ∂(μn (nk k))) - ∫ y, h (ι y) ∂μ| ≤
      |∫ x, (hk k (ιn (nk k) x) - h (ιn (nk k) x)) ∂(μn (nk k))| +
      |(∫ x, h (ιn (nk k) x) ∂(μn (nk k))) - ∫ y, h (ι y) ∂μ| := by
    rw [hsub]; exact abs_sub_le _ _ _
  linarith

section SharedAmbient

variable {Kn : ℕ → Type u₁} [∀ n, MetricSpace (Kn n)] [∀ n, CompactSpace (Kn n)]
  [∀ n, Nonempty (Kn n)] [∀ n, MeasurableSpace (Kn n)] [∀ n, BorelSpace (Kn n)]
  {K : Type u₂} [MetricSpace K] [CompactSpace K] [Nonempty K]
  [MeasurableSpace K] [BorelSpace K] {Z : Type u₃} [MetricSpace Z] [CompactSpace Z]
  (wn : ∀ n (A : Finset (Kn n)), A.Nonempty → A → A → ℝ≥0)
  (hwn_net : ∀ n (A : Finset (Kn n)) (hA : A.Nonempty), IsConductanceNetwork (wn n A hA))
  (hwn_diag : ∀ n (A : Finset (Kn n)) (hA : A.Nonempty) (a : A), wn n A hA a a = 0)
  (hwn_eff : ∀ n (A : Finset (Kn n)) (hA : A.Nonempty) (a b : A), a ≠ b →
    0 < effectiveConductance (wn n A hA) {a} {b} ∧
      dist a.1 b.1 = effectiveResistance (wn n A hA) a b)
  (w : ∀ (A : Finset K), A.Nonempty → A → A → ℝ≥0)
  (hw_net : ∀ (A : Finset K) (hA : A.Nonempty), IsConductanceNetwork (w A hA))
  (hw_diag : ∀ (A : Finset K) (hA : A.Nonempty) (a : A), w A hA a a = 0)
  (hw_eff : ∀ (A : Finset K) (hA : A.Nonempty) (a b : A), a ≠ b →
    0 < effectiveConductance (w A hA) {a} {b} ∧ dist a.1 b.1 = effectiveResistance (w A hA) a b)
  (μn : ∀ n, Measure (Kn n)) [∀ n, IsFiniteMeasure (μn n)]
  (μ : Measure K) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
  (ιn : ∀ n, Kn n → Z) (hιn : ∀ n, Isometry (ιn n)) (ι : K → Z) (hι : Isometry ι)
  (hH₁ : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : Kn n, ∃ y : K, dist (ιn n x) (ι y) < ε)
  (hH₂ : ∀ ε > 0, ∀ᶠ n in atTop, ∀ y : K, ∃ x : Kn n, dist (ιn n x) (ι y) < ε)
  (hweak : ∀ g : C(Z, ℝ), Tendsto (fun n ↦ ∫ x, g (ιn n x) ∂(μn n)) atTop (𝓝 (∫ y, g (ι y) ∂μ)))

private lemma tendsto_eval_uniform {Z : Type u₃} [MetricSpace Z]
    {fk : ℕ → BoundedContinuousFunction Z ℝ} {f : BoundedContinuousFunction Z ℝ}
    {zk : ℕ → Z} {z₀ : Z} (hf : Tendsto fk atTop (𝓝 f)) (hz : Tendsto zk atTop (𝓝 z₀)) :
    Tendsto (fun k ↦ fk k (zk k)) atTop (𝓝 (f z₀)) := by
  have hpt := (f.continuous.tendsto z₀).comp hz
  rw [Metric.tendsto_atTop] at hf hpt ⊢; intro ε hε
  obtain ⟨K₁, hK₁⟩ := hf (ε / 2) (half_pos hε); obtain ⟨K₂, hK₂⟩ := hpt (ε / 2) (half_pos hε)
  refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
  have h1 := (BoundedContinuousFunction.dist_coe_le_dist (zk k)).trans_lt
    (hK₁ k (le_of_max_le_left hk))
  have h2 : dist (f (zk k)) (f z₀) < ε / 2 := hK₂ k (le_of_max_le_right hk)
  exact (dist_triangle (fk k (zk k)) (f (zk k)) (f z₀)).trans_lt (by linarith)

omit [∀ n, MeasurableSpace (Kn n)] [∀ n, BorelSpace (Kn n)] [CompactSpace K] [Nonempty K]
  [MeasurableSpace K] [BorelSpace K] [CompactSpace Z] in
include hwn_net hwn_diag hwn_eff hw_net hw_diag hw_eff hιn hι hH₂ in
private lemma liminf_finite_networkEnergy_of_subseq
    {nk : ℕ → ℕ} (hnk : Tendsto nk atTop atTop)
    {uk : ∀ k, C(Kn (nk k), ℝ)} (huk_lt : ∀ k, traceSupEnergy (wn (nk k)) (uk k) < ⊤)
    {uhat : ℕ → BoundedContinuousFunction Z ℝ}
    (huhat_eq : ∀ k (x : Kn (nk k)), uhat k (ιn (nk k) x) = uk k x)
    {w₀ : BoundedContinuousFunction Z ℝ} (hw₀_lim : Tendsto uhat atTop (𝓝 w₀))
    (A : Finset K) (hA : A.Nonempty) :
    ∃ Ek : ℕ → ℝ, Tendsto Ek atTop (𝓝 (networkEnergy (w A hA) (fun a : A ↦ w₀ (ι a.1)))) ∧
      ∀ᶠ k in atTop, Ek k ≤ (traceSupEnergy (wn (nk k)) (uk k)).toReal := by
  classical
  set m := A.card; have hm : 1 ≤ m := Finset.card_pos.mpr hA
  let eA : Fin m ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  choose s hs_lim using fun i : Fin m ↦ exists_approx_seq_of_hausdorff hιn hH₂ hnk (eA i).1
  have hdist_lim : ∀ i j : Fin m,
      Tendsto (fun k ↦ dist (s i k) (s j k)) atTop (𝓝 (dist (eA i).1 (eA j).1)) := fun i j ↦ by
    simpa only [(hιn (nk _)).dist_eq, hι.dist_eq] using
      (tendsto_iff_dist_tendsto_zero.mpr (hs_lim i)).dist
        (tendsto_iff_dist_tendsto_zero.mpr (hs_lim j))
  have hval_lim : ∀ i : Fin m, Tendsto (fun k ↦ uk k (s i k)) atTop (𝓝 (w₀ (ι (eA i).1))) :=
    fun i ↦ (tendsto_eval_uniform hw₀_lim (tendsto_iff_dist_tendsto_zero.mpr (hs_lim i))).congr
      fun k ↦ huhat_eq k (s i k)
  obtain ⟨hinj_ev, hEk_lim⟩ := tendsto_networkEnergy_of_dist_tendsto
    (Xk := fun k ↦ Kn (nk k)) (wk := fun k ↦ wn (nk k))
    (fun k ↦ hwn_net (nk k)) (fun k ↦ hwn_diag (nk k)) (fun k ↦ hwn_eff (nk k))
    hw_net hw_diag hw_eff hA hm eA (fun k i ↦ s i k) hdist_lim (fun k i ↦ uk k (s i k))
    (fun a : A ↦ w₀ (ι a.1)) hval_lim
  refine ⟨_, hEk_lim, hinj_ev.mono fun k hk ↦ ?_⟩
  let Bk : Finset (Kn (nk k)) := Finset.univ.image (fun i : Fin m ↦ s i k)
  have hBk_ne : Bk.Nonempty :=
    ⟨s ⟨0, by omega⟩ k, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
  let ek : Fin m ≃ Bk := equivFinImage (fun i : Fin m ↦ s i k) hk
  change networkEnergy (fun i j ↦ wn (nk k) Bk hBk_ne (ek i) (ek j))
      ((fun z : Bk ↦ uk k z.1) ∘ ek) ≤ (traceSupEnergy (wn (nk k)) (uk k)).toReal
  rw [networkEnergy_comp_equiv ek (wn (nk k) Bk hBk_ne) (fun z : Bk ↦ uk k z.1)]
  simpa [ENNReal.toReal_ofReal (networkEnergy_nonneg _ _)] using
    ENNReal.toReal_mono (huk_lt k).ne
      (show ENNReal.ofReal (networkEnergy (wn (nk k) Bk hBk_ne) (fun z : Bk ↦ uk k z.1)) ≤
          traceSupEnergy (wn (nk k)) (uk k) by
        rw [traceSupEnergy_def]; exact le_iSup₂_of_le Bk hBk_ne le_rfl)

omit [BorelSpace K] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] in
include hwn_net hwn_diag hwn_eff hw_net hw_diag hw_eff hιn hι hH₁ hH₂ hweak in
private lemma recovery_energy_step_of_subseq
    {α : ℝ} (hα : 0 < α) (g : C(Z, ℝ)) {nk : ℕ → ℕ} (hnk : Tendsto nk atTop atTop)
    {Mμ : ℝ} (hMμ_pos : 0 < Mμ) (hMμ : ∀ k, (μn (nk k)).real Set.univ ≤ Mμ)
    {uk : ∀ k, C(Kn (nk k), ℝ)}
    (huk_var : ∀ k (v : C(Kn (nk k), ℝ)), traceSupEnergy (wn (nk k)) v < ⊤ →
      (traceSupEnergy (wn (nk k)) (uk k)).toReal + α * ∫ x, (uk k x) ^ 2 ∂(μn (nk k)) -
          2 * ∫ x, g (ιn (nk k) x) * uk k x ∂(μn (nk k)) ≤
        (traceSupEnergy (wn (nk k)) v).toReal + α * ∫ x, (v x) ^ 2 ∂(μn (nk k)) -
          2 * ∫ x, g (ιn (nk k) x) * v x ∂(μn (nk k)))
    {wK u₀ : C(K, ℝ)} (hu₀_E : traceSupEnergy w u₀ < ⊤)
    (hsq_lim : Tendsto (fun k ↦ ∫ x, (uk k x) ^ 2 ∂(μn (nk k))) atTop (𝓝 (∫ y, (wK y) ^ 2 ∂μ)))
    (hprod_lim : Tendsto (fun k ↦ ∫ x, g (ιn (nk k) x) * uk k x ∂(μn (nk k))) atTop
      (𝓝 (∫ y, g (ι y) * wK y ∂μ)))
    {A : Finset K} (hA : A.Nonempty) {Ek : ℕ → ℝ}
    (hEk_lim : Tendsto Ek atTop (𝓝 (networkEnergy (w A hA) (fun a : A ↦ wK a.1))))
    (hEk_le : ∀ᶠ k in atTop, Ek k ≤ (traceSupEnergy (wn (nk k)) (uk k)).toReal)
    {ε : ℝ} (hε : 0 < ε) :
    networkEnergy (w A hA) (fun a : A ↦ wK a.1) + α * ∫ y, (wK y) ^ 2 ∂μ -
        2 * ∫ y, g (ι y) * wK y ∂μ ≤
      (traceSupEnergy w u₀).toReal + α * ∫ y, (u₀ y) ^ 2 ∂μ - 2 * ∫ y, g (ι y) * u₀ y ∂μ + ε := by
  classical
  let gb : BoundedContinuousFunction Z ℝ := BoundedContinuousFunction.mkOfCompact g
  set Ev : ℝ := (traceSupEnergy w u₀).toReal; have hEv_nn : 0 ≤ Ev := ENNReal.toReal_nonneg
  obtain ⟨vhat, hvhat_eq, hvhat_hol, _⟩ := exists_holderHalf_extension hι (⇑u₀) hEv_nn
    (fun y ↦ by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm u₀ y)
    (fun y₁ y₂ ↦ sq_sub_le_dist_mul_traceSupEnergy hw_eff hu₀_E y₁ y₂)
  set Kconst : ℝ := (α * (2 * ‖vhat‖ + 1) + 2 * ‖gb‖) * Mμ + 1
  have hKc_pos : 0 < Kconst := by positivity
  set δ₀ : ℝ := min 1 (ε / (4 * Kconst))
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hδ₀_le1 : δ₀ ≤ 1 := min_le_left _ _
  set η : ℝ := δ₀ ^ 2 / (12 * (Ev + 1)); have hη_pos : 0 < η := by positivity
  obtain ⟨Sset, _, hS_fin, hS_cov⟩ := isCompact_univ.elim_finite_subcover_image
    (fun y _ ↦ Metric.isOpen_ball) (show (Set.univ : Set K) ⊆ ⋃ y ∈ Set.univ, Metric.ball y η
      from fun y _ ↦ Set.mem_biUnion (mem_univ y) (Metric.mem_ball_self hη_pos))
  let S : Finset K := hS_fin.toFinset
  have hS_ne : S.Nonempty := by
    obtain ⟨y₀⟩ := ‹Nonempty K›; obtain ⟨s, hs, _⟩ := Set.mem_iUnion₂.mp (hS_cov (mem_univ y₀))
    exact ⟨s, hS_fin.mem_toFinset.mpr hs⟩
  set mS := S.card; have hmS : 1 ≤ mS := Finset.card_pos.mpr hS_ne
  let eS : Fin mS ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  choose t ht_lim using fun i : Fin mS ↦ exists_approx_seq_of_hausdorff hιn hH₂ hnk (eS i).1
  have hdist_S : ∀ i j : Fin mS,
      Tendsto (fun k ↦ dist (t i k) (t j k)) atTop (𝓝 (dist (eS i).1 (eS j).1)) := fun i j ↦ by
    simpa only [(hιn (nk _)).dist_eq, hι.dist_eq] using
      (tendsto_iff_dist_tendsto_zero.mpr (ht_lim i)).dist
        (tendsto_iff_dist_tendsto_zero.mpr (ht_lim j))
  obtain ⟨hinjS_ev, hES_lim⟩ := tendsto_networkEnergy_of_dist_tendsto
    (Xk := fun k ↦ Kn (nk k)) (wk := fun k ↦ wn (nk k))
    (fun k ↦ hwn_net (nk k)) (fun k ↦ hwn_diag (nk k)) (fun k ↦ hwn_eff (nk k))
    hw_net hw_diag hw_eff hS_ne hmS eS (fun k i ↦ t i k) hdist_S (fun _ i ↦ u₀ (eS i).1)
    (fun s : S ↦ u₀ s.1) (fun _ ↦ tendsto_const_nhds)
  have hES_le_Ev : networkEnergy (w S hS_ne) (fun s : S ↦ u₀ s.1) ≤ Ev := by
    simpa [Ev, ENNReal.toReal_ofReal (networkEnergy_nonneg _ _)] using
      ENNReal.toReal_mono hu₀_E.ne
        (show ENNReal.ofReal (networkEnergy (w S hS_ne) (fun s : S ↦ u₀ s.1)) ≤
            traceSupEnergy w u₀ by
          rw [traceSupEnergy_def]; exact le_iSup₂_of_le S hS_ne le_rfl)
  have hv_sq_lim : Tendsto (fun k ↦ ∫ x, (vhat (ιn (nk k) x)) ^ 2 ∂(μn (nk k))) atTop
      (𝓝 (∫ y, (u₀ y) ^ 2 ∂μ)) := by
    have h1 := (hweak (vhat.toContinuousMap ^ 2)).comp hnk
    rw [integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      change (vhat (ι y)) ^ 2 = (u₀ y) ^ 2; rw [hvhat_eq y])] at h1
    exact h1.congr fun _ ↦ integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hv_g_lim : Tendsto (fun k ↦ ∫ x, g (ιn (nk k) x) * vhat (ιn (nk k) x) ∂(μn (nk k)))
      atTop (𝓝 (∫ y, g (ι y) * u₀ y ∂μ)) := by
    have h1 := (hweak (g * vhat.toContinuousMap)).comp hnk
    rw [integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      change g (ι y) * vhat (ι y) = g (ι y) * u₀ y; rw [hvhat_eq y])] at h1
    exact h1.congr fun _ ↦ integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hH₁_ev := hnk.eventually (hH₁ η hη_pos)
  have ht_near_ev : ∀ᶠ k in atTop, ∀ i : Fin mS, dist (ιn (nk k) (t i k)) (ι (eS i).1) < η :=
    Filter.eventually_all.mpr fun i ↦ (ht_lim i).eventually (Iio_mem_nhds hη_pos)
  have hLHS_ev := ((hEk_lim.add (hsq_lim.const_mul α)).sub (hprod_lim.const_mul 2)).eventually
    (Ioi_mem_nhds (by linarith :
      networkEnergy (w A hA) (fun a : A ↦ wK a.1) + α * ∫ y, (wK y) ^ 2 ∂μ -
        2 * ∫ y, g (ι y) * wK y ∂μ - ε / 4 < _))
  have hRHS_ev := ((hES_lim.add (hv_sq_lim.const_mul α)).sub (hv_g_lim.const_mul 2)).eventually
    (Iio_mem_nhds (by linarith :
      networkEnergy (w S hS_ne) (fun s : S ↦ u₀ s.1) + α * ∫ y, (u₀ y) ^ 2 ∂μ -
        2 * ∫ y, g (ι y) * u₀ y ∂μ <
      Ev + α * ∫ y, (u₀ y) ^ 2 ∂μ - 2 * ∫ y, g (ι y) * u₀ y ∂μ + ε / 4))
  have hES_bd_ev := hES_lim.eventually (Iio_mem_nhds (by linarith :
    networkEnergy (w S hS_ne) (fun s : S ↦ u₀ s.1) < Ev + 1))
  obtain ⟨k, hkinj, hkEk, hkH₁, hkt, hkLHS, hkRHS, hkES⟩ :=
    (hinjS_ev.and (hEk_le.and (hH₁_ev.and (ht_near_ev.and
      (hLHS_ev.and (hRHS_ev.and hES_bd_ev)))))).exists
  let Sk : Finset (Kn (nk k)) := Finset.univ.image (fun i : Fin mS ↦ t i k)
  have hSk_ne : Sk.Nonempty :=
    ⟨t ⟨0, by omega⟩ k, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
  let ek : Fin mS ≃ Sk := equivFinImage (fun i : Fin mS ↦ t i k) hkinj
  let uSk : Sk → ℝ := fun z ↦ u₀ (eS (ek.symm z)).1
  obtain ⟨vk, hvk_eq, hvk_E⟩ := exists_harmonicExtension_of_kigamiTrace
    (hwn_net (nk k)) (hwn_diag (nk k)) (hwn_eff (nk k)) Sk hSk_ne uSk
  have hvk_lt : traceSupEnergy (wn (nk k)) vk < ⊤ := hvk_E ▸ ENNReal.ofReal_lt_top
  have hvk_E_eq : (traceSupEnergy (wn (nk k)) vk).toReal =
      networkEnergy (fun i j ↦ wn (nk k) Sk hSk_ne (ek i) (ek j)) (fun i ↦ u₀ (eS i).1) := by
    rw [hvk_E, ENNReal.toReal_ofReal (networkEnergy_nonneg _ _),
      ← networkEnergy_comp_equiv ek (wn (nk k) Sk hSk_ne) uSk]
    congr 1; funext i; simp [uSk]
  have hvk_diff : ∀ x : Kn (nk k), |vk x - vhat (ιn (nk k) x)| ≤ δ₀ := fun x ↦ by
    obtain ⟨y, hxy⟩ := hkH₁ x; obtain ⟨s, hsS, hys⟩ := Set.mem_iUnion₂.mp (hS_cov (mem_univ y))
    let i : Fin mS := eS.symm ⟨s, hS_fin.mem_toFinset.mpr hsS⟩
    have heSi : (eS i).1 = s := by simp [i]
    have ht_i : dist (ιn (nk k) (t i k)) (ι s) < η := heSi ▸ hkt i
    have hys' : dist y s < η := hys
    have hx_t : dist x (t i k) < 3 * η := by
      rw [← (hιn (nk k)).dist_eq]
      have h1 := dist_triangle (ιn (nk k) x) (ι y) (ιn (nk k) (t i k))
      have h2 := dist_triangle (ι y) (ι s) (ιn (nk k) (t i k))
      rw [hι.dist_eq, dist_comm (ι s)] at h2; linarith
    have hx_s : dist (ιn (nk k) x) (ι s) < 2 * η := by
      have := dist_triangle (ιn (nk k) x) (ι y) (ι s); rw [hι.dist_eq] at this; linarith
    have hvk_ti : vk (t i k) = u₀ s := by
      have h := hvk_eq (ek i); change vk (t i k) = uSk (ek i) at h; simpa [uSk, heSi] using h
    have h1 : |vk x - u₀ s| ≤ Real.sqrt ((Ev + 1) * (3 * η)) := by
      rw [← hvk_ti]
      have hsq := sq_sub_le_dist_mul_traceSupEnergy (hwn_eff (nk k)) hvk_lt x (t i k)
      rw [hvk_E_eq] at hsq
      simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt
        (hsq.trans ((mul_le_mul hx_t.le hkES.le (networkEnergy_nonneg _ _) (by positivity)).trans_eq
          (mul_comm _ _)))
    have h2 : |vhat (ιn (nk k) x) - u₀ s| ≤ Real.sqrt ((Ev + 1) * (3 * η)) := by
      rw [← hvhat_eq s]
      exact (hvhat_hol (ιn (nk k) x) (ι s)).trans (Real.sqrt_le_sqrt
        ((mul_le_mul (show Ev ≤ Ev + 1 by linarith) hx_s.le dist_nonneg (by positivity)).trans
          (by nlinarith)))
    have hrt_eq : Real.sqrt ((Ev + 1) * (3 * η)) = δ₀ / 2 := by
      rw [show (Ev + 1) * (3 * η) = (δ₀ / 2) ^ 2 by
        dsimp only [η]; field_simp [show (Ev + 1 : ℝ) ≠ 0 by positivity]; ring,
        Real.sqrt_sq (by positivity)]
    have htri := abs_sub_le (vk x) (u₀ s) (vhat (ιn (nk k) x))
    rw [abs_sub_comm (u₀ s)] at htri; linarith
  have hint_sq_diff : ∫ x, (vk x) ^ 2 ∂(μn (nk k)) -
      ∫ x, (vhat (ιn (nk k) x)) ^ 2 ∂(μn (nk k)) ≤ δ₀ * (2 * ‖vhat‖ + 1) * Mμ :=
    (integral_sub_le_of_pointwise_le (vk.continuous.pow 2)
      ((vhat.continuous.comp (hιn (nk k)).continuous).pow 2) fun x ↦ by
        have hvn : |vhat (ιn (nk k) x)| ≤ ‖vhat‖ := by
          simpa [Real.norm_eq_abs] using
            BoundedContinuousFunction.norm_coe_le_norm vhat (ιn (nk k) x)
        have hsum_le : |vk x + vhat (ιn (nk k) x)| ≤ 2 * ‖vhat‖ + 1 := by
          have := abs_sub_abs_le_abs_sub (vk x) (vhat (ιn (nk k) x))
          exact (abs_add_le _ _).trans (by linarith [hvk_diff x])
        exact (le_abs_self _).trans (by
          change |(vk x) ^ 2 - (vhat (ιn (nk k) x)) ^ 2| ≤ _
          rw [show (vk x) ^ 2 - (vhat (ιn (nk k) x)) ^ 2 =
            (vk x - vhat (ιn (nk k) x)) * (vk x + vhat (ιn (nk k) x)) by ring, abs_mul]
          exact mul_le_mul (hvk_diff x) hsum_le (abs_nonneg _) hδ₀_pos.le)).trans
      (mul_le_mul_of_nonneg_left (hMμ k) (by positivity))
  have hint_g_diff : ∫ x, g (ιn (nk k) x) * vhat (ιn (nk k) x) ∂(μn (nk k)) -
      ∫ x, g (ιn (nk k) x) * vk x ∂(μn (nk k)) ≤ δ₀ * ‖gb‖ * Mμ :=
    (integral_sub_le_of_pointwise_le
      ((g.continuous.comp (hιn (nk k)).continuous).mul
        (vhat.continuous.comp (hιn (nk k)).continuous))
      ((g.continuous.comp (hιn (nk k)).continuous).mul vk.continuous) fun x ↦ by
        have hgn : |g (ιn (nk k) x)| ≤ ‖gb‖ := by
          simpa [Real.norm_eq_abs, gb] using
            BoundedContinuousFunction.norm_coe_le_norm gb (ιn (nk k) x)
        exact (le_abs_self _).trans (by
          change |g (ιn (nk k) x) * vhat (ιn (nk k) x) - g (ιn (nk k) x) * vk x| ≤ _
          rw [show g (ιn (nk k) x) * vhat (ιn (nk k) x) - g (ιn (nk k) x) * vk x =
            g (ιn (nk k) x) * (vhat (ιn (nk k) x) - vk x) by ring, abs_mul, abs_sub_comm,
            mul_comm]
          exact mul_le_mul (hvk_diff x) hgn (abs_nonneg _) hδ₀_pos.le)).trans
      (mul_le_mul_of_nonneg_left (hMμ k) (by positivity))
  have hvar_k := huk_var k vk hvk_lt; rw [hvk_E_eq] at hvar_k
  have hvar_k' : (traceSupEnergy (wn (nk k)) (uk k)).toReal +
      α * ∫ x, (uk k x) ^ 2 ∂(μn (nk k)) - 2 * ∫ x, g (ιn (nk k) x) * uk k x ∂(μn (nk k)) ≤
      networkEnergy (fun i j ↦ wn (nk k) (Finset.image (fun i ↦ t i k) Finset.univ)
        hSk_ne ⟨t i k, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        ⟨t j k, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩) (fun i ↦ u₀ (eS i).1) +
      α * ∫ x, (vk x) ^ 2 ∂(μn (nk k)) - 2 * ∫ x, g (ιn (nk k) x) * vk x ∂(μn (nk k)) := hvar_k
  have hδK : δ₀ * Kconst ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_right (min_le_right 1 _) hKc_pos.le).trans_eq
      (by field_simp [ne_of_gt hKc_pos])
  have hcomb : α * (δ₀ * (2 * ‖vhat‖ + 1) * Mμ) + 2 * (δ₀ * ‖gb‖ * Mμ) ≤ δ₀ * Kconst := by
    dsimp only [Kconst]; nlinarith [hδ₀_pos.le]
  have hα_sq : α * (∫ x, (vk x) ^ 2 ∂(μn (nk k)) - ∫ x, (vhat (ιn (nk k) x)) ^ 2 ∂(μn (nk k))) ≤
      α * (δ₀ * (2 * ‖vhat‖ + 1) * Mμ) := mul_le_mul_of_nonneg_left hint_sq_diff hα.le
  linarith

include hwn_net hwn_diag hwn_eff hw_net hw_diag hw_eff hιn hι hH₁ hH₂ hweak in
private lemma variational_limit_of_subseq
    {α : ℝ} (hα : 0 < α) (g : C(Z, ℝ)) {nk : ℕ → ℕ} (hnk : Tendsto nk atTop atTop)
    {Mμ : ℝ} (hMμ_pos : 0 < Mμ) (hMμ : ∀ k, (μn (nk k)).real Set.univ ≤ Mμ)
    {C : ℝ} {uk : ∀ k, C(Kn (nk k), ℝ)}
    (huk_E : ∀ k, traceSupEnergy (wn (nk k)) (uk k) < ⊤ ∧
      (traceSupEnergy (wn (nk k)) (uk k)).toReal ≤ C)
    (huk_var : ∀ k (v : C(Kn (nk k), ℝ)), traceSupEnergy (wn (nk k)) v < ⊤ →
      (traceSupEnergy (wn (nk k)) (uk k)).toReal + α * ∫ x, (uk k x) ^ 2 ∂(μn (nk k)) -
          2 * ∫ x, g (ιn (nk k) x) * uk k x ∂(μn (nk k)) ≤
        (traceSupEnergy (wn (nk k)) v).toReal + α * ∫ x, (v x) ^ 2 ∂(μn (nk k)) -
          2 * ∫ x, g (ιn (nk k) x) * v x ∂(μn (nk k)))
    {uhat : ℕ → BoundedContinuousFunction Z ℝ}
    (huhat_eq : ∀ k (x : Kn (nk k)), uhat k (ιn (nk k) x) = uk k x)
    {w₀ : BoundedContinuousFunction Z ℝ} (hw₀_lim : Tendsto uhat atTop (𝓝 w₀))
    {u₀ : C(K, ℝ)} (hu₀_E : traceSupEnergy w u₀ < ⊤)
    (hu₀_var : ∀ v : C(K, ℝ), traceSupEnergy w v < ⊤ →
      (traceSupEnergy w u₀).toReal + α * ∫ y, (u₀ y) ^ 2 ∂μ -
          2 * ∫ y, g (ι y) * u₀ y ∂μ + α * ∫ y, (v y - u₀ y) ^ 2 ∂μ ≤
        (traceSupEnergy w v).toReal + α * ∫ y, (v y) ^ 2 ∂μ - 2 * ∫ y, g (ι y) * v y ∂μ) :
    w₀.toContinuousMap.comp ⟨ι, hι.continuous⟩ = u₀ := by
  let wK : C(K, ℝ) := w₀.toContinuousMap.comp ⟨ι, hι.continuous⟩
  let gb : BoundedContinuousFunction Z ℝ := BoundedContinuousFunction.mkOfCompact g
  have hsq_lim : Tendsto (fun k ↦ ∫ x, (uk k x) ^ 2 ∂(μn (nk k))) atTop (𝓝 (∫ y, (wK y) ^ 2 ∂μ)) :=
    (tendsto_integral_uniform_approx hιn hweak hnk hMμ_pos hMμ (hw₀_lim.pow 2)).congr fun k ↦
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        change (uhat k (ιn (nk k) x)) ^ 2 = (uk k x) ^ 2; rw [huhat_eq k x])
  have hprod_lim : Tendsto (fun k ↦ ∫ x, g (ιn (nk k) x) * uk k x ∂(μn (nk k))) atTop
      (𝓝 (∫ y, g (ι y) * wK y ∂μ)) :=
    (tendsto_integral_uniform_approx hιn hweak hnk hMμ_pos hMμ
      (tendsto_const_nhds.mul hw₀_lim : Tendsto (fun k ↦ gb * uhat k) atTop (𝓝 (gb * w₀)))).congr
      fun k ↦ integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        change g (ιn (nk k) x) * uhat k (ιn (nk k) x) = g (ιn (nk k) x) * uk k x
        rw [huhat_eq k x])
  have hfin := fun A hA ↦ liminf_finite_networkEnergy_of_subseq wn hwn_net hwn_diag hwn_eff
    w hw_net hw_diag hw_eff ιn hιn ι hι hH₂ hnk (fun k ↦ (huk_E k).1) huhat_eq hw₀_lim A hA
  have hwK_E_lt : traceSupEnergy w wK < ⊤ := lt_of_le_of_lt
    (by rw [traceSupEnergy_def]; exact iSup₂_le fun A hA ↦ ENNReal.ofReal_le_ofReal <| by
          obtain ⟨Ek, hEk_lim, hEk_le⟩ := hfin A hA
          exact le_of_tendsto hEk_lim (hEk_le.mono fun k hk ↦ hk.trans (huk_E k).2))
    (ENNReal.ofReal_lt_top (r := C))
  set R := (traceSupEnergy w u₀).toReal + α * ∫ y, (u₀ y) ^ 2 ∂μ - 2 * ∫ y, g (ι y) * u₀ y ∂μ -
    (α * ∫ y, (wK y) ^ 2 ∂μ - 2 * ∫ y, g (ι y) * wK y ∂μ)
  have hsup_le : ∀ (A : Finset K) (hA : A.Nonempty),
      networkEnergy (w A hA) (fun a : A ↦ wK a.1) ≤ R := fun A hA ↦ by
    obtain ⟨Ek, hEk_lim, hEk_le⟩ := hfin A hA
    exact le_of_forall_pos_le_add fun ε hε ↦ by
      linarith [recovery_energy_step_of_subseq wn hwn_net hwn_diag hwn_eff w hw_net hw_diag
        hw_eff μn μ ιn hιn ι hι hH₁ hH₂ hweak hα g hnk hMμ_pos hMμ huk_var hu₀_E hsq_lim
        hprod_lim hA hEk_lim hEk_le hε]
  have hR_nn : 0 ≤ R := by
    obtain ⟨y₀⟩ := ‹Nonempty K›
    exact (networkEnergy_nonneg _ _).trans (hsup_le {y₀} (Finset.singleton_nonempty y₀))
  have hE_le : (traceSupEnergy w wK).toReal ≤ R := by
    simpa [ENNReal.toReal_ofReal hR_nn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (show traceSupEnergy w wK ≤ ENNReal.ofReal R by
        rw [traceSupEnergy_def]; exact iSup₂_le fun A hA ↦ ENNReal.ofReal_le_ofReal (hsup_le A hA))
  have hsq0 : ∫ y, ((wK - u₀) y) ^ 2 ∂μ = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right
      (by change α * ∫ y, (wK y - u₀ y) ^ 2 ∂μ ≤ 0; linarith [hu₀_var wK hwK_E_lt]) hα)
    (integral_nonneg fun _ ↦ sq_nonneg _)
  exact sub_eq_zero.mp (eq_zero_of_integral_sq_eq_zero_compact (wK - u₀) hsq0)

omit [∀ n, Nonempty (Kn n)] [CompactSpace K] [BorelSpace K] in
include hwn_eff hιn hweak in
private lemma resolvent_uniform_bounds_of_weak
    {α : ℝ} (hα : 0 < α) (g : C(Z, ℝ)) {un_g : ∀ n, C(Kn n, ℝ)}
    (hun_g : ∀ n, traceSupEnergy (wn n) (un_g n) < ⊤ ∧
      tracePolarizedEnergy (wn n) (un_g n) (un_g n) +
        α * ∫ x, un_g n x * un_g n x ∂(μn n) = ∫ x, g (ιn n x) * un_g n x ∂(μn n)) :
    ∃ (N₀ : ℕ) (Mμ C B : ℝ), 0 < Mμ ∧ 0 ≤ C ∧
      ∀ n ≥ N₀, (μn n).real Set.univ ≤ Mμ ∧
        (traceSupEnergy (wn n) (un_g n)).toReal ≤ C ∧ ∀ x : Kn n, |un_g n x| ≤ B := by
  have hmass_lim : Tendsto (fun n ↦ (μn n).real Set.univ) atTop (𝓝 (μ.real Set.univ)) := by
    simpa [integral_const, smul_eq_mul] using hweak 1
  set m₀ := μ.real Set.univ; have hm₀ : 0 < m₀ := measure_real_univ_pos_of_openPos
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hmass_lim (m₀ / 2) (half_pos hm₀)
  set Mμ := 2 * m₀; set C := (2 * α)⁻¹ * ‖g‖ ^ 2 * Mμ; set diamZ := Metric.diam (Set.univ : Set Z)
  set B := Real.sqrt ((4 / m₀) * ((2 / α) * C) + 2 * diamZ * C) + 1
  refine ⟨N₀, Mμ, C, B, by positivity, by positivity, fun n hn ↦ ?_⟩
  have hmn_bd := hN₀ n hn; rw [Real.dist_eq, abs_lt] at hmn_bd
  have hmass_lo : m₀ / 2 ≤ (μn n).real Set.univ := by linarith
  have hmass_hi : (μn n).real Set.univ ≤ Mμ := by linarith
  have hpair := (hun_g n).2
  rw [tracePolarizedEnergy_self,
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ (sq _).symm)] at hpair
  have hcs : ∫ x, g (ιn n x) * un_g n x ∂(μn n) ≤
      (α / 2) * ∫ x, (un_g n x) ^ 2 ∂(μn n) + (2 * α)⁻¹ * ‖g‖ ^ 2 * (μn n).real Set.univ := by
    have h1 : Integrable (fun x : Kn n ↦ (α / 2) * (un_g n x) ^ 2) (μn n) :=
      integrable_of_continuous_compact (μ := μn n)
        (continuous_const.mul ((un_g n).continuous.pow 2))
    have hint := integral_mono (integrable_of_continuous_compact (μ := μn n)
      (show Continuous fun x : Kn n ↦ g (ιn n x) * un_g n x from
        (g.continuous.comp (hιn n).continuous).mul (un_g n).continuous))
      (h1.add (integrable_const ((2 * α)⁻¹ * ‖g‖ ^ 2))) fun x ↦ by
        change g (ιn n x) * un_g n x ≤ (α / 2) * (un_g n x) ^ 2 + (2 * α)⁻¹ * ‖g‖ ^ 2
        have hg := ContinuousMap.norm_coe_le_norm g (ιn n x); rw [Real.norm_eq_abs] at hg
        have hgn_le : (g (ιn n x)) ^ 2 ≤ ‖g‖ ^ 2 := by
          nlinarith [sq_abs (g (ιn n x)), abs_nonneg (g (ιn n x))]
        have hdiv := (le_div_iff₀ (by positivity : 0 < 2 * α)).mpr (by
          nlinarith [sq_nonneg (α * un_g n x - g (ιn n x))] :
          g (ιn n x) * un_g n x * (2 * α) ≤ α ^ 2 * (un_g n x) ^ 2 + ‖g‖ ^ 2)
        have heq : (α ^ 2 * (un_g n x) ^ 2 + ‖g‖ ^ 2) / (2 * α) =
            (α / 2) * (un_g n x) ^ 2 + (2 * α)⁻¹ * ‖g‖ ^ 2 := by field_simp [ne_of_gt hα]
        linarith
    have hint' : ∫ x, g (ιn n x) * un_g n x ∂(μn n) ≤
        ∫ x, ((α / 2) * (un_g n x) ^ 2 + (2 * α)⁻¹ * ‖g‖ ^ 2) ∂(μn n) := hint
    rwa [integral_add h1 (integrable_const _), integral_const_mul, integral_const, smul_eq_mul,
      mul_comm ((μn n).real Set.univ)] at hint'
  have hE_nn : 0 ≤ (traceSupEnergy (wn n) (un_g n)).toReal := ENNReal.toReal_nonneg
  have hI_nn : 0 ≤ ∫ x, (un_g n x) ^ 2 ∂(μn n) := integral_nonneg fun _ ↦ sq_nonneg _
  have hM_le : (2 * α)⁻¹ * ‖g‖ ^ 2 * (μn n).real Set.univ ≤ C :=
    mul_le_mul_of_nonneg_left hmass_hi (by positivity)
  have hE_le : (traceSupEnergy (wn n) (un_g n)).toReal ≤ C := by
    linarith [mul_nonneg (half_pos hα).le hI_nn]
  have hI_le : ∫ x, (un_g n x) ^ 2 ∂(μn n) ≤ (2 / α) * C := by
    have := mul_le_mul_of_nonneg_left (show (α / 2) * ∫ x, (un_g n x) ^ 2 ∂(μn n) ≤ C by linarith)
      (by positivity : 0 ≤ 2 / α)
    have hcancel : 2 / α * (α / 2 * ∫ x, (un_g n x) ^ 2 ∂(μn n)) = ∫ x, (un_g n x) ^ 2 ∂(μn n) := by
      field_simp [ne_of_gt hα]
    linarith
  refine ⟨hmass_hi, hE_le, fun x ↦ ?_⟩
  have h2int : Integrable (fun y : Kn n ↦ 2 * (un_g n y) ^ 2) (μn n) :=
    integrable_of_continuous_compact (μ := μn n) (continuous_const.mul ((un_g n).continuous.pow 2))
  have hint := integral_mono (integrable_const ((un_g n x) ^ 2))
    (h2int.add (integrable_const (2 * diamZ * C))) fun y ↦ by
      change (un_g n x) ^ 2 ≤ 2 * (un_g n y) ^ 2 + 2 * diamZ * C
      have hd : dist x y ≤ diamZ := by
        rw [← (hιn n).dist_eq]
        exact Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
      have hhol := sq_sub_le_dist_mul_traceSupEnergy (hwn_eff n) (hun_g n).1 x y
      have hprod := mul_le_mul hd hE_le ENNReal.toReal_nonneg Metric.diam_nonneg
      nlinarith [sq_nonneg (un_g n x - 2 * un_g n y)]
  have hint' : ∫ _ : Kn n, (un_g n x) ^ 2 ∂(μn n) ≤
      ∫ y, (2 * (un_g n y) ^ 2 + 2 * diamZ * C) ∂(μn n) := hint
  rw [integral_add h2int (integrable_const _), integral_const_mul, integral_const, integral_const,
    smul_eq_mul, smul_eq_mul] at hint'
  have hmn_pos : 0 < (μn n).real Set.univ := lt_of_lt_of_le (half_pos hm₀) hmass_lo
  have hsq_le : (un_g n x) ^ 2 ≤ (4 / m₀) * ((2 / α) * C) + 2 * diamZ * C := by
    have hdiv := (le_div_iff₀ hmn_pos).mpr (by linarith :
      (un_g n x) ^ 2 * (μn n).real Set.univ ≤
        2 * ∫ y, (un_g n y) ^ 2 ∂(μn n) + (μn n).real Set.univ * (2 * diamZ * C))
    have hsplit : (2 * ∫ y, (un_g n y) ^ 2 ∂(μn n) + (μn n).real Set.univ * (2 * diamZ * C)) /
        (μn n).real Set.univ =
        (2 / (μn n).real Set.univ) * (∫ y, (un_g n y) ^ 2 ∂(μn n)) + 2 * diamZ * C := by
      field_simp [ne_of_gt hmn_pos]
    have h2m : 2 / (μn n).real Set.univ ≤ 4 / m₀ := by rw [div_le_div_iff₀ hmn_pos hm₀]; linarith
    linarith [mul_le_mul h2m hI_le hI_nn (by positivity)]
  have hrt := Real.sqrt_le_sqrt hsq_le; rw [Real.sqrt_sq_eq_abs] at hrt; linarith

include hwn_net hwn_diag hwn_eff hw_net hw_diag hw_eff hιn hι hH₁ hH₂ hweak in
/-- **Uniform ambient resolvent convergence for compact Kigami resistance spaces**:
given compact nonempty Kigami resistance spaces `(Kn n, wn n, μn n)` and `(K, w, μ)` isometrically
embedded into a compact metric space `Z` with two-sided Hausdorff proximity and weak measure
convergence on `C(Z, ℝ)`, any `α`-resolvent families `un` and `u` satisfying the Kigami weak
Euler–Lagrange pairing converge uniformly on nearby points in `Z`. -/
theorem kigami_resolvent_tendsto_of_ambient
    (un : ∀ n (α : ℝ), 0 < α → C(Kn n, ℝ) → C(Kn n, ℝ))
    (u : ∀ (α : ℝ), 0 < α → C(K, ℝ) → C(K, ℝ))
    (hun : ∀ n (α : ℝ) (hα : 0 < α) (f : C(Kn n, ℝ)),
      traceSupEnergy (wn n) (un n α hα f) < ⊤ ∧
      ∀ v : C(Kn n, ℝ), traceSupEnergy (wn n) v < ⊤ →
        tracePolarizedEnergy (wn n) (un n α hα f) v +
          α * ∫ x, un n α hα f x * v x ∂(μn n) = ∫ x, f x * v x ∂(μn n))
    (hu : ∀ (α : ℝ) (hα : 0 < α) (f : C(K, ℝ)),
      traceSupEnergy w (u α hα f) < ⊤ ∧
      ∀ v : C(K, ℝ), traceSupEnergy w v < ⊤ →
        tracePolarizedEnergy w (u α hα f) v +
          α * ∫ y, u α hα f y * v y ∂μ = ∫ y, f y * v y ∂μ) :
    ∀ (α : ℝ) (hα : 0 < α) (g : C(Z, ℝ)) (ε : ℝ), 0 < ε →
      ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (x : Kn n) (y : K),
        dist (ιn n x) (ι y) < δ →
          |un n α hα (g.comp ⟨ιn n, (hιn n).continuous⟩) x -
            u α hα (g.comp ⟨ι, hι.continuous⟩) y| < ε := by
  intro α hα g ε hε
  let gn : ∀ n, C(Kn n, ℝ) := fun n ↦ g.comp ⟨ιn n, (hιn n).continuous⟩
  let g₀ : C(K, ℝ) := g.comp ⟨ι, hι.continuous⟩
  let un_g : ∀ n, C(Kn n, ℝ) := fun n ↦ un n α hα (gn n); let u_g : C(K, ℝ) := u α hα g₀
  obtain ⟨N₀, Mμ, C, B, hMμ_pos, hC_nn, hbd⟩ := resolvent_uniform_bounds_of_weak wn hwn_eff μn μ
    ιn hιn ι hweak hα g (fun n ↦ ⟨(hun n α hα (gn n)).1,
      (hun n α hα (gn n)).2 _ (hun n α hα (gn n)).1⟩)
  by_contra hnot; push Not at hnot
  choose nraw hnraw_ge xraw yraw hraw_dist hraw_bad using fun k : ℕ ↦
    hnot (1 / (k + 1 : ℝ)) (by positivity) (max N₀ k)
  have hnraw_tendsto : Tendsto nraw atTop atTop :=
    tendsto_atTop_mono (fun k ↦ le_of_max_le_right (hnraw_ge k)) tendsto_id
  choose uhat huhat_eq huhat_hol huhat_range using fun k : ℕ ↦
    exists_holderHalf_extension (hιn (nraw k)) (⇑(un_g (nraw k))) hC_nn
      (hbd (nraw k) (le_of_max_le_left (hnraw_ge k))).2.2
      (fun x₁ x₂ ↦ (sq_sub_le_dist_mul_traceSupEnergy (hwn_eff (nraw k))
        (hun (nraw k) α hα (gn (nraw k))).1 x₁ x₂).trans
        (mul_le_mul_of_nonneg_left (hbd (nraw k) (le_of_max_le_left (hnraw_ge k))).2.1 dist_nonneg))
  let Aset : Set (BoundedContinuousFunction Z ℝ) := Set.range uhat
  have hcomp_cl : IsCompact (closure Aset) :=
    BoundedContinuousFunction.arzela_ascoli
      (Set.Icc (-B) (B + Real.sqrt (C * Metric.diam (Set.univ : Set Z)))) isCompact_Icc Aset
      (by rintro _ z ⟨k, rfl⟩; exact huhat_range k z) fun z ↦
        Metric.equicontinuousAt_iff.mpr fun η hη ↦
          ⟨η ^ 2 / (C + 1), div_pos (sq_pos_of_pos hη) (by linarith), fun z' hz' ⟨_, k, rfl⟩ ↦ by
            have hlt : C * dist z z' < η ^ 2 := by
              rw [dist_comm z z']
              exact (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg).trans_lt
                ((mul_lt_mul_of_pos_left hz' (by linarith)).trans_eq
                  (mul_div_cancel₀ _ (by linarith)))
            change dist (uhat k z) (uhat k z') < η; rw [Real.dist_eq]
            exact (huhat_hol k z z').trans_lt (by
              rw [← Real.sqrt_sq hη.le]
              exact Real.sqrt_lt_sqrt (mul_nonneg hC_nn dist_nonneg) hlt)⟩
  obtain ⟨w₀, _, φ, hφ_mono, hw₀_lim⟩ := hcomp_cl.isSeqCompact (fun k ↦ subset_closure ⟨k, rfl⟩)
  have hwK_eq : w₀.toContinuousMap.comp ⟨ι, hι.continuous⟩ = u_g :=
    variational_limit_of_subseq wn hwn_net hwn_diag hwn_eff w hw_net hw_diag hw_eff μn μ
      ιn hιn ι hι hH₁ hH₂ hweak hα g (hnraw_tendsto.comp hφ_mono.tendsto_atTop) hMμ_pos
      (fun j ↦ (hbd (nraw (φ j)) (le_of_max_le_left (hnraw_ge (φ j)))).1)
      (uk := fun j ↦ un_g (nraw (φ j)))
      (fun j ↦ ⟨(hun (nraw (φ j)) α hα (gn (nraw (φ j)))).1,
        (hbd (nraw (φ j)) (le_of_max_le_left (hnraw_ge (φ j)))).2.1⟩)
      (fun j v hv ↦ by
        have hvar := variational_le_of_kigamiWeakPairing (hwn_net (nraw (φ j)))
          (hwn_diag (nraw (φ j))) (hwn_eff (nraw (φ j)))
          (hun (nraw (φ j)) α hα (gn (nraw (φ j)))).1 hv (hun (nraw (φ j)) α hα (gn (nraw (φ j)))).2
        simp only [Function.comp_apply, gn, un_g, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk] at hvar ⊢
        linarith [mul_nonneg hα.le
          (integral_nonneg fun x ↦ sq_nonneg (v x - un (nraw (φ j)) α hα (gn (nraw (φ j))) x) :
            0 ≤ ∫ x, (v x - un (nraw (φ j)) α hα (gn (nraw (φ j))) x) ^ 2 ∂(μn (nraw (φ j))))])
      (fun j x ↦ huhat_eq (φ j) x) hw₀_lim (hu α hα g₀).1
      (fun v hv ↦ variational_le_of_kigamiWeakPairing hw_net hw_diag hw_eff
        (hu α hα g₀).1 hv (hu α hα g₀).2)
  obtain ⟨yStar, _, ψ, hψ_mono, hy_lim⟩ :=
    isCompact_univ.isSeqCompact (fun j ↦ mem_univ (yraw (φ j)))
  let idx : ℕ → ℕ := fun m ↦ φ (ψ m)
  have hx_lim : Tendsto (fun m ↦ ιn (nraw (idx m)) (xraw (idx m))) atTop (𝓝 (ι yStar)) := by
    rw [Metric.tendsto_atTop]; intro r hr
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp ((tendsto_one_div_add_atTop_nhds_zero_nat
      (𝕜 := ℝ)).comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)) (r / 2) (half_pos hr)
    obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp hy_lim (r / 2) (half_pos hr)
    refine ⟨max M₁ M₂, fun m hm ↦ ?_⟩
    have hlt2 := hM₁ m (le_of_max_le_left hm); dsimp only [Function.comp_apply] at hlt2
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hlt2
    have h2 : dist (ι (yraw (idx m))) (ι yStar) < r / 2 := by
      rw [hι.dist_eq]; exact hM₂ m (le_of_max_le_right hm)
    exact (dist_triangle (ιn (nraw (idx m)) (xraw (idx m))) (ι (yraw (idx m))) (ι yStar)).trans_lt
      (by linarith [hraw_dist (idx m)])
  have hu_n_lim : Tendsto (fun m ↦ un_g (nraw (idx m)) (xraw (idx m))) atTop (𝓝 (u_g yStar)) := by
    have h := (tendsto_eval_uniform (hw₀_lim.comp hψ_mono.tendsto_atTop) hx_lim).congr
      fun m ↦ huhat_eq (idx m) (xraw (idx m))
    rwa [show w₀ (ι yStar) = u_g yStar from congrFun (congrArg DFunLike.coe hwK_eq) yStar] at h
  have hdiff_lim : Tendsto (fun m ↦ |un_g (nraw (idx m)) (xraw (idx m)) - u_g (yraw (idx m))|)
      atTop (𝓝 0) := by
    simpa [sub_self] using (hu_n_lim.sub ((u_g.continuous.tendsto yStar).comp hy_lim)).abs
  linarith [ge_of_tendsto hdiff_lim (Filter.Eventually.of_forall fun m ↦ hraw_bad (idx m))]

include hwn_net hwn_diag hwn_eff hw_net hw_diag hw_eff hιn hι hH₁ hH₂ hweak in
/-- Corollary of `kigami_resolvent_tendsto_of_ambient` stated directly for contraction semigroups
`Sn n : ContractionSemigroup C(Kn n, ℝ)` and `S : ContractionSemigroup C(K, ℝ)` whose Laplace
resolvents solve the Kigami weak Euler–Lagrange pairing. -/
theorem kigami_semigroup_resolvent_tendsto_of_ambient
    (Sn : ∀ n, TauCeti.Semigroups.ContractionSemigroup C(Kn n, ℝ))
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
    (hSn : ∀ n (α : ℝ) (hα : 0 < α) (f : C(Kn n, ℝ)),
      traceSupEnergy (wn n) ((Sn n).resolvent α hα f) < ⊤ ∧
      ∀ v : C(Kn n, ℝ), traceSupEnergy (wn n) v < ⊤ →
        tracePolarizedEnergy (wn n) ((Sn n).resolvent α hα f) v +
          α * ∫ x, (Sn n).resolvent α hα f x * v x ∂(μn n) = ∫ x, f x * v x ∂(μn n))
    (hS : ∀ (α : ℝ) (hα : 0 < α) (f : C(K, ℝ)),
      traceSupEnergy w (S.resolvent α hα f) < ⊤ ∧
      ∀ v : C(K, ℝ), traceSupEnergy w v < ⊤ →
        tracePolarizedEnergy w (S.resolvent α hα f) v +
          α * ∫ y, S.resolvent α hα f y * v y ∂μ = ∫ y, f y * v y ∂μ) :
    ∀ (α : ℝ) (hα : 0 < α) (g : C(Z, ℝ)) (ε : ℝ), 0 < ε →
      ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (x : Kn n) (y : K),
        dist (ιn n x) (ι y) < δ →
          |(Sn n).resolvent α hα (g.comp ⟨ιn n, (hιn n).continuous⟩) x -
            S.resolvent α hα (g.comp ⟨ι, hι.continuous⟩) y| < ε :=
  kigami_resolvent_tendsto_of_ambient wn hwn_net hwn_diag hwn_eff w hw_net hw_diag hw_eff
    μn μ ιn hιn ι hι hH₁ hH₂ hweak (fun n α hα f ↦ (Sn n).resolvent α hα f)
    (fun α hα f ↦ S.resolvent α hα f) hSn hS

end SharedAmbient

end AmbientResolventConvergence

/-! ### Non-Degenerate Two-Point Witness -/

/-- Non-degenerate end-to-end witness combining `exists_compact_ambientGlue_of_rghpf`,
`exists_conservative_semigroup_of_kigamiTrace`, and `kigami_semigroup_resolvent_tendsto_of_ambient`
on the two-point unit-conductance Kigami space `Fin 2`. -/
private theorem kigami_resolvent_tendsto_of_ambient_witness :
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompactSpace Z)
      (ιn : ℕ → Fin 2 → Z) (ι : Fin 2 → Z)
      (Sn : ℕ → TauCeti.Semigroups.ContractionSemigroup C(Fin 2, ℝ))
      (S : TauCeti.Semigroups.ContractionSemigroup C(Fin 2, ℝ)),
      (∀ n, Continuous (ιn n)) ∧ Continuous ι ∧
      dist (ι 0) (ι 1) = 1 ∧
      ∀ (α : ℝ) (hα : 0 < α) (g : C(Z, ℝ)) (ε : ℝ), 0 < ε →
        ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (x y : Fin 2),
          dist (ιn n x) (ι y) < δ →
            |(Sn n).resolvent α hα (g.comp ⟨ιn n, by fun_prop⟩) x -
              S.resolvent α hα (g.comp ⟨ι, by fun_prop⟩) y| < ε := by
  let _ : MetricSpace (Fin 2) :=
    MetricSpace.ofDistTopology (fun x y : Fin 2 ↦ if x = y then 0 else 1)
    (fun _ ↦ by simp) (fun x y ↦ by by_cases h : x = y <;> simp [h, eq_comm])
    (fun x y z ↦ by
      by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;> simp_all)
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1, zero_lt_one, fun y hy ↦ by
      by_cases h : x = y; · exact h ▸ hx
      · simp [h] at hy⟩, fun _ ↦ isOpen_discrete s⟩)
    (fun {x y} h ↦ by by_contra hne; simp [hne] at h)
  have _ : BorelSpace (Fin 2) := ⟨le_antisymm
    (fun s _ ↦ MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s))
    (MeasurableSpace.generateFrom_le fun _ _ ↦ trivial)⟩
  have _ : (Measure.count : Measure (Fin 2)).IsOpenPosMeasure :=
    ⟨fun _ _ ⟨_, hx⟩ ↦ ne_of_gt (lt_of_lt_of_le (by simp)
      (measure_mono (Set.singleton_subset_iff.mpr hx)))⟩
  let w : ∀ A : Finset (Fin 2), A.Nonempty → A → A → ℝ≥0 := fun _ _ a b ↦ if a = b then 0 else 1
  have hw_net : ∀ (A : Finset (Fin 2)) (hA : A.Nonempty), IsConductanceNetwork (w A hA) :=
    fun _ _ ↦ isConductanceNetwork_iff.mpr fun a b ↦ by by_cases h : a = b <;> simp [w, h, eq_comm]
  have hw_diag : ∀ (A : Finset (Fin 2)) (hA : A.Nonempty) (a : A), w A hA a a = 0 :=
    fun _ _ _ ↦ by simp [w]
  have hw_eff : ∀ (A : Finset (Fin 2)) (hA : A.Nonempty) (a b : A), a ≠ b →
      0 < effectiveConductance (w A hA) {a} {b} ∧
        dist a.1 b.1 = effectiveResistance (w A hA) a b := fun A hA a b hab ↦ by
    have hEC1 : effectiveConductance (w A hA) {a} {b} = 1 := by
      have hu : ∀ f : A → ℝ, f ∈ voltageSet {a} {b} → networkEnergy (w A hA) f = 1 := fun f hf ↦ by
        rw [mem_voltageSet_iff] at hf
        have hpair : (Finset.univ : Finset A) = {a, b} := by
          ext z; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          have hab' : a.1.val ≠ b.1.val := fun h ↦ hab (Subtype.ext (Fin.ext h))
          exact (by omega : z.1.val = a.1.val ∨ z.1.val = b.1.val).imp
            (fun h ↦ Subtype.ext (Fin.ext h)) (fun h ↦ Subtype.ext (Fin.ext h))
        rw [networkEnergy_eq_half_sum_sq, hpair, Finset.sum_pair hab]
        simp_rw [Finset.sum_pair hab]; simp [w, hab, hab.symm, hf.1 a rfl, hf.2 b rfl]; norm_num
      rw [effectiveConductance_def, show networkEnergy (w A hA) '' voltageSet {a} {b} = {1} from by
        ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
        exact ⟨fun ⟨f, hf, hfr⟩ ↦ hfr ▸ hu f hf, fun hr ↦ hr ▸ by
          obtain ⟨f, hf⟩ := voltageSet_nonempty (Set.disjoint_singleton.mpr hab)
          exact ⟨f, hf, hu f hf⟩⟩, csInf_singleton]
    refine ⟨by rw [hEC1]; norm_num, ?_⟩
    rw [effectiveResistance_def, hEC1, inv_one]
    change (if a.1 = b.1 then (0 : ℝ) else 1) = 1
    simp [show a.1 ≠ b.1 from fun h ↦ hab (Subtype.ext h)]
  have hconv : Tendsto
      (fun _ : ℕ ↦ GromovHausdorff.rghpfDist (Measure.count : Measure (Fin 2)) id (0 : Fin 2)
        Measure.count id 0) atTop (𝓝 0) := by simp [GromovHausdorff.rghpfDist_self]
  obtain ⟨Z, hMZ, hCZ, _, _, ιn, ι, _, hιn, hι, _, _, _, _, hH₁, hH₂, hweak⟩ :=
    exists_compact_ambientGlue_of_rghpf (Kn := fun _ ↦ Fin 2) (K := Fin 2) (Y := Fin 2)
      (fun _ ↦ Measure.count) Measure.count (fun _ ↦ continuous_id) continuous_id
      (fun _ ↦ (0 : Fin 2)) 0 hconv
  obtain ⟨S, _, _, hS⟩ :=
    exists_conservative_semigroup_of_kigamiTrace w hw_net hw_diag hw_eff Measure.count
  have hres := kigami_semigroup_resolvent_tendsto_of_ambient
    (fun _ ↦ w) (fun _ ↦ hw_net) (fun _ ↦ hw_diag) (fun _ ↦ hw_eff)
    w hw_net hw_diag hw_eff (fun _ ↦ Measure.count) Measure.count
    ιn hιn ι hι hH₁ hH₂ hweak (fun _ ↦ S) S
    (fun _ α hα f ↦ ⟨(hS α hα f).1, fun v hv ↦ ((hS α hα f).2 v hv).1⟩)
    (fun α hα f ↦ ⟨(hS α hα f).1, fun v hv ↦ ((hS α hα f).2 v hv).1⟩)
  refine ⟨Z, hMZ, hCZ, ιn, ι, fun _ ↦ S, S, fun n ↦ (hιn n).continuous, hι.continuous, ?_,
    fun α hα g ε hε ↦ hres α hα g ε hε⟩
  rw [hι.dist_eq]; change (if (0 : Fin 2) = 1 then (0 : ℝ) else 1) = 1; simp

end PaperLib.Analysis

end
