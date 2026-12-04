module

public import PaperLib.Analysis.PotentialTheory.ResistanceForm.FiniteNetworkTrace
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.DenseEmbedding

/-!
# Compact Kigami Resistance Forms and Stone–Weierstrass Density

This module constructs the trace-supremum Kigami resistance form on a resistance metric space
`(K, d)`, establishes trace monotonicity, energy-preserving harmonic extension, `1/2`-Hölder
regularity, the quadratic parallelogram and bilinear polarization identities, Markovian
contraction, pointwise multiplication closure, harmonic point separation, and Stone–Weierstrass
density of the finite-energy subalgebra in `C(K, ℝ)` for compact `(K, d)`, all under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open ProbabilityTheory PaperLib.ProbabilityTheory Filter

namespace PaperLib.Analysis

open scoped NNReal ENNReal Matrix Topology

/-! ### Trace-Supremum Energy and Polarized Form -/

/-- The Kigami trace-supremum Dirichlet energy of `f : K → ℝ`. -/
noncomputable def traceSupEnergy {K : Type*}
    (w : ∀ A : Finset K, A.Nonempty → A → A → ℝ≥0) (f : K → ℝ) : ℝ≥0∞ :=
  ⨆ (A : Finset K) (hA : A.Nonempty),
    ENNReal.ofReal (ProbabilityTheory.networkEnergy (w A hA) (fun a : A ↦ f a.1))

/-- Unfolded formula for `traceSupEnergy`. -/
theorem traceSupEnergy_def {K : Type*}
    (w : ∀ A : Finset K, A.Nonempty → A → A → ℝ≥0) (f : K → ℝ) :
    traceSupEnergy w f = ⨆ (A : Finset K) (hA : A.Nonempty),
      ENNReal.ofReal (ProbabilityTheory.networkEnergy (w A hA) (fun a : A ↦ f a.1)) := by
  rfl

/-- The polarized Kigami resistance bilinear form defined from `traceSupEnergy`. -/
noncomputable def tracePolarizedEnergy {K : Type*}
    (w : ∀ A : Finset K, A.Nonempty → A → A → ℝ≥0) (f g : K → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ((traceSupEnergy w (f + g)).toReal - (traceSupEnergy w (f - g)).toReal)

/-- Unfolded formula for `tracePolarizedEnergy`. -/
theorem tracePolarizedEnergy_def {K : Type*}
    (w : ∀ A : Finset K, A.Nonempty → A → A → ℝ≥0) (f g : K → ℝ) :
    tracePolarizedEnergy w f g =
      (1 / 4 : ℝ) * ((traceSupEnergy w (f + g)).toReal - (traceSupEnergy w (f - g)).toReal) := by
  rfl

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

private lemma networkEnergy_scale_sub {V : Type*} [Fintype V] (c : V → V → ℝ≥0)
    (f : V → ℝ) (a b : ℝ) :
    networkEnergy c (fun z ↦ (f z - b) / a) = a⁻¹ ^ 2 * networkEnergy c f := by
  rw [networkEnergy_eq_half_sum_sq, networkEnergy_eq_half_sum_sq]
  simp_rw [show ∀ x y : V, (c x y : ℝ) * ((f x - b) / a - (f y - b) / a) ^ 2 =
    a⁻¹ ^ 2 * ((c x y : ℝ) * (f x - f y) ^ 2) from fun _ _ ↦ by ring, ← Finset.mul_sum]; ring

private lemma tendsto_sum_finset {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_prod_finset {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Trace Monotonicity, Harmonic Extension, and 1/2-Hölder Regularity -/

section ResistanceMetric

variable {K : Type*} [MetricSpace K] {w : ∀ A : Finset K, A.Nonempty → A → A → ℝ≥0}
  (hw_net : ∀ (A : Finset K) (hA : A.Nonempty), IsConductanceNetwork (w A hA))
  (hw_diag : ∀ (A : Finset K) (hA : A.Nonempty) (a : A), w A hA a a = 0)
  (hw_eff : ∀ (A : Finset K) (hA : A.Nonempty) (a b : A), a ≠ b →
    0 < effectiveConductance (w A hA) {a} {b} ∧ dist a.1 b.1 = effectiveResistance (w A hA) a b)

include hw_net hw_diag hw_eff in
private lemma kigamiTrace_trace_eq {A B : Finset K} (hAB : A ⊆ B) (hA : A.Nonempty)
    (hB : B.Nonempty) :
    (∀ f : B → ℝ, networkEnergy (w A hA) (fun a : A ↦ f ⟨a.1, hAB a.2⟩) ≤
      networkEnergy (w B hB) f) ∧
    (∀ u : A → ℝ, ∃ f : B → ℝ, (∀ a : A, f ⟨a.1, hAB a.2⟩ = u a) ∧
      networkEnergy (w B hB) f = networkEnergy (w A hA) u) := by
  classical
  have : Nonempty B := ⟨⟨hB.choose, hB.choose_spec⟩⟩
  let A' : Finset B := Finset.univ.filter (fun b : B ↦ b.1 ∈ A)
  have hA' : A'.Nonempty :=
    ⟨⟨hA.choose, hAB hA.choose_spec⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA.choose_spec⟩⟩
  obtain ⟨w', hw'_net, hw'_diag, hw'_ec, hw'_le, hw'_ext⟩ :=
    exists_traceConductance_of_effectiveConductance_pos (hw_net B hB) (hw_diag B hB)
      (fun x y hxy ↦ (hw_eff B hB x y hxy).1) A' hA'
  let e : A ≃ A' :=
    ⟨fun a ↦ ⟨⟨a.1, hAB a.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩⟩,
      fun a' ↦ ⟨a'.1.1, (Finset.mem_filter.mp a'.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let w'' : A → A → ℝ≥0 := fun a b ↦ w' (e a) (e b)
  have hw''_ec : ∀ a b : A, a ≠ b → effectiveConductance w'' {a} {b} =
      effectiveConductance (w B hB) {⟨a.1, hAB a.2⟩} {⟨b.1, hAB b.2⟩} := fun a b hab ↦ by
    rw [effectiveConductance_comp_equiv e w', Set.image_singleton, Set.image_singleton,
      hw'_ec (e a) (e b) (fun h ↦ hab (e.injective h))]; rfl
  have hw''_eq : w'' = w A hA := by
    refine eq_of_effectiveResistance_eq
      (isConductanceNetwork_iff.mpr fun a b ↦ hw'_net.symm (e a) (e b)) (fun a ↦ hw'_diag (e a))
      (fun a b hab ↦ by
        rw [hw''_ec a b hab]
        exact (hw_eff B hB ⟨a.1, hAB a.2⟩ ⟨b.1, hAB b.2⟩
          (fun h ↦ hab (Subtype.ext (Subtype.mk.inj h)))).1)
      (hw_net A hA) (hw_diag A hA) (fun a b hab ↦ (hw_eff A hA a b hab).1) fun a b hab ↦ ?_
    have hne : (⟨a.1, hAB a.2⟩ : B) ≠ ⟨b.1, hAB b.2⟩ := fun h ↦ hab (Subtype.ext (Subtype.mk.inj h))
    rw [effectiveResistance_def, hw''_ec a b hab, ← effectiveResistance_def,
      ← (hw_eff B hB ⟨a.1, hAB a.2⟩ ⟨b.1, hAB b.2⟩ hne).2, (hw_eff A hA a b hab).2]
  refine ⟨fun f ↦ ?_, fun u ↦ ?_⟩
  · have hcomp : networkEnergy w'' (fun a : A ↦ f ⟨a.1, hAB a.2⟩) =
        networkEnergy w' (fun a' : A' ↦ f a'.1) :=
      networkEnergy_comp_equiv e w' (fun a' : A' ↦ f a'.1)
    rw [← hw''_eq, hcomp]; exact hw'_le f
  · obtain ⟨f, hf_eq, hf_E⟩ := hw'_ext (u ∘ e.symm)
    refine ⟨f, fun a ↦ by simpa [e] using hf_eq (e a), ?_⟩
    rw [hf_E, ← hw''_eq, ← networkEnergy_comp_equiv e w' (u ∘ e.symm)]
    exact congrArg (networkEnergy w'') (funext fun a ↦ by simp)

include hw_net hw_diag hw_eff in
/-- Trace monotonicity for a resistance-compatible family of finite conductance networks. -/
theorem networkEnergy_mono_of_kigamiTrace {A B : Finset K} (hAB : A ⊆ B) (hA : A.Nonempty)
    (hB : B.Nonempty) (f : K → ℝ) :
    networkEnergy (w A hA) (fun a : A ↦ f a.1) ≤ networkEnergy (w B hB) (fun b : B ↦ f b.1) :=
  (kigamiTrace_trace_eq hw_net hw_diag hw_eff hAB hA hB).1 (fun b : B ↦ f b.1)

include hw_net hw_diag hw_eff in
/-- Existence of an energy-preserving harmonic extension from `A ⊆ B` to `B`. -/
theorem exists_extension_eq_networkEnergy_of_kigamiTrace {A B : Finset K} (hAB : A ⊆ B)
    (hA : A.Nonempty) (hB : B.Nonempty) (u : A → ℝ) :
    ∃ f : B → ℝ, (∀ a : A, f ⟨a.1, hAB a.2⟩ = u a) ∧
      networkEnergy (w B hB) f = networkEnergy (w A hA) u :=
  (kigamiTrace_trace_eq hw_net hw_diag hw_eff hAB hA hB).2 u

include hw_eff in
/-- Finite-network `1/2`-Hölder resistance estimate on any finite set containing `x` and `y`. -/
theorem sq_sub_le_dist_mul_networkEnergy {A : Finset K} (hA : A.Nonempty) {x y : A} (f : A → ℝ) :
    (f x - f y) ^ 2 ≤ dist x.1 y.1 * networkEnergy (w A hA) f := by
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases hfx : f x = f y
    · rw [hfx, sub_self, sq, mul_zero]; exact mul_nonneg dist_nonneg (networkEnergy_nonneg _ _)
    · obtain ⟨hpos, hdist⟩ := hw_eff A hA x y hxy
      have hg : (fun z : A ↦ (f z - f y) / (f x - f y)) ∈ voltageSet {x} {y} :=
        mem_voltageSet_iff.mpr
          ⟨fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz]; exact div_self (sub_ne_zero.mpr hfx),
           fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz]; simp⟩
      have hle := effectiveConductance_le_networkEnergy (w A hA) hg
      rw [networkEnergy_scale_sub] at hle
      have hdp : 0 < dist x.1 y.1 := by rw [hdist, effectiveResistance_def]; exact inv_pos.mpr hpos
      have hmul := mul_le_mul_of_nonneg_right hle (mul_nonneg hdp.le (sq_nonneg (f x - f y)))
      have hL : effectiveConductance (w A hA) {x} {y} * (dist x.1 y.1 * (f x - f y) ^ 2) =
          (f x - f y) ^ 2 := by rw [hdist, effectiveResistance_def]; field_simp [ne_of_gt hpos]
      have hR : (f x - f y)⁻¹ ^ 2 * networkEnergy (w A hA) f * (dist x.1 y.1 * (f x - f y) ^ 2) =
          dist x.1 y.1 * networkEnergy (w A hA) f := by field_simp [sub_ne_zero.mpr hfx]
      linarith

include hw_eff in
/-- Global `1/2`-Hölder resistance estimate on finite-energy functions. -/
theorem sq_sub_le_dist_mul_traceSupEnergy {f : K → ℝ} (hf : traceSupEnergy w f < ⊤) (x y : K) :
    (f x - f y) ^ 2 ≤ dist x y * (traceSupEnergy w f).toReal := by
  classical
  let A : Finset K := {x, y}; have hA : A.Nonempty := ⟨x, by simp [A]⟩
  have hsup : ENNReal.ofReal (networkEnergy (w A hA) (fun a : A ↦ f a.1)) ≤ traceSupEnergy w f := by
    rw [traceSupEnergy_def]; exact le_iSup₂_of_le A hA le_rfl
  have hle : networkEnergy (w A hA) (fun a : A ↦ f a.1) ≤ (traceSupEnergy w f).toReal := by
    simpa [ENNReal.toReal_ofReal (networkEnergy_nonneg _ _)] using ENNReal.toReal_mono hf.ne hsup
  exact (sq_sub_le_dist_mul_networkEnergy hw_eff hA
    (x := ⟨x, by simp [A]⟩) (y := ⟨y, by simp [A]⟩) (fun a : A ↦ f a.1)).trans
    (mul_le_mul_of_nonneg_left hle dist_nonneg)

include hw_eff in
/-- Every function with finite trace-supremum energy is continuous on `(K, d)`. -/
theorem continuous_of_traceSupEnergy_lt_top {f : K → ℝ} (hf : traceSupEnergy w f < ⊤) :
    Continuous f := by
  rw [Metric.continuous_iff]; intro x ε hε
  set E := (traceSupEnergy w f).toReal; have hE : 0 ≤ E := ENNReal.toReal_nonneg
  refine ⟨ε ^ 2 / (E + 1), div_pos (sq_pos_of_pos hε) (by linarith), fun y hy ↦ ?_⟩
  have hlt : (f y - f x) ^ 2 < ε ^ 2 := by
    calc (f y - f x) ^ 2 ≤ dist y x * E := sq_sub_le_dist_mul_traceSupEnergy hw_eff hf y x
      _ ≤ dist y x * (E + 1) := mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
      _ < (ε ^ 2 / (E + 1)) * (E + 1) := mul_lt_mul_of_pos_right hy (by linarith)
      _ = ε ^ 2 := div_mul_cancel₀ _ (by linarith)
  rw [Real.dist_eq]; nlinarith [abs_nonneg (f y - f x), sq_abs (f y - f x)]

end ResistanceMetric

/-! ### Quadratic Form Structure, Markovian Contraction, and Subalgebra Closure -/

private lemma traceSupEnergy_eq_iSup_subtype {K : Type*}
    (w : ∀ A : Finset K, A.Nonempty → A → A → ℝ≥0) (f : K → ℝ) :
    traceSupEnergy w f = ⨆ A : {A : Finset K // A.Nonempty},
      ENNReal.ofReal (networkEnergy (w A.1 A.2) (fun a : A.1 ↦ f a.1)) := by
  rw [traceSupEnergy_def, iSup_subtype']

private lemma traceSupEnergy_eq_zero_of_isEmpty {K : Type*} [IsEmpty K]
    (w : ∀ A : Finset K, A.Nonempty → A → A → ℝ≥0) (f : K → ℝ) : traceSupEnergy w f = 0 := by
  rw [traceSupEnergy_def]
  exact le_antisymm (iSup₂_le fun _ hA ↦ (IsEmpty.false hA.choose).elim) bot_le

/-- Constant functions have zero trace-supremum energy. -/
theorem traceSupEnergy_const {K : Type*}
    (w : ∀ A : Finset K, A.Nonempty → A → A → ℝ≥0) (c : ℝ) : traceSupEnergy w (fun _ ↦ c) = 0 := by
  rw [traceSupEnergy_def]
  exact le_antisymm (iSup₂_le fun A hA ↦ by
    rw [networkEnergy_def, networkDirichlet_const_left, ENNReal.ofReal_zero]) bot_le

/-- Adding a constant leaves `traceSupEnergy` unchanged. -/
theorem traceSupEnergy_add_const {K : Type*}
    (w : ∀ A : Finset K, A.Nonempty → A → A → ℝ≥0) (f : K → ℝ) (c : ℝ) :
    traceSupEnergy w (fun x ↦ f x + c) = traceSupEnergy w f := by
  rw [traceSupEnergy_def, traceSupEnergy_def]
  refine iSup_congr fun A ↦ iSup_congr fun hA ↦ ?_
  rw [networkEnergy_def, networkEnergy_def, networkDirichlet_add_const_left,
    networkDirichlet_add_const_right]

/-- Quadratic scaling of `traceSupEnergy`. -/
theorem traceSupEnergy_smul {K : Type*}
    (w : ∀ A : Finset K, A.Nonempty → A → A → ℝ≥0) (c : ℝ) (f : K → ℝ) :
    traceSupEnergy w (c • f) = ENNReal.ofReal (c ^ 2) * traceSupEnergy w f := by
  rw [traceSupEnergy_def, traceSupEnergy_def, ENNReal.mul_iSup]
  refine iSup_congr fun A ↦ ?_; rw [ENNReal.mul_iSup]; refine iSup_congr fun hA ↦ ?_
  have hsc : networkEnergy (w A hA) (fun a : A ↦ (c • f) a.1) =
      c ^ 2 * networkEnergy (w A hA) (fun a : A ↦ f a.1) := by
    rw [networkEnergy_eq_half_sum_sq, networkEnergy_eq_half_sum_sq]
    simp_rw [Pi.smul_apply, smul_eq_mul, show ∀ x y : A,
      (w A hA x y : ℝ) * (c * f x.1 - c * f y.1) ^ 2 =
        c ^ 2 * ((w A hA x y : ℝ) * (f x.1 - f y.1) ^ 2) from fun _ _ ↦ by ring,
      ← Finset.mul_sum]; ring
  rw [hsc, ENNReal.ofReal_mul (sq_nonneg c)]

/-- Finite-energy functions are closed under scalar multiplication. -/
theorem traceSupEnergy_smul_lt_top {K : Type*}
    {w : ∀ A : Finset K, A.Nonempty → A → A → ℝ≥0} (c : ℝ) {f : K → ℝ}
    (hf : traceSupEnergy w f < ⊤) : traceSupEnergy w (c • f) < ⊤ := by
  rw [traceSupEnergy_smul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf

private lemma networkEnergy_parallelogram {V : Type*} [Fintype V] (c : V → V → ℝ≥0)
    (f g : V → ℝ) :
    networkEnergy c (f + g) + networkEnergy c (f - g) =
      2 * networkEnergy c f + 2 * networkEnergy c g := by
  rw [networkEnergy_def, networkEnergy_def, networkEnergy_def, networkEnergy_def,
    networkDirichlet_add_left, networkDirichlet_add_right, networkDirichlet_add_right,
    networkDirichlet_sub_left, networkDirichlet_sub_right, networkDirichlet_sub_right]; ring

private lemma networkDirichlet_eq_polar {V : Type*} [Fintype V] (c : V → V → ℝ≥0)
    (f g : V → ℝ) :
    networkDirichlet c f g = (1 / 4 : ℝ) * (networkEnergy c (f + g) - networkEnergy c (f - g)) := by
  rw [networkEnergy_def, networkEnergy_def, networkDirichlet_add_left, networkDirichlet_add_right,
    networkDirichlet_add_right, networkDirichlet_sub_left, networkDirichlet_sub_right,
    networkDirichlet_sub_right, networkDirichlet_symm c g f]; ring

/-- Markovian positive-part contraction for `traceSupEnergy`. -/
theorem traceSupEnergy_max_zero_le {K : Type*}
    (w : ∀ A : Finset K, A.Nonempty → A → A → ℝ≥0) (f : K → ℝ) :
    traceSupEnergy w (fun x ↦ max 0 (f x)) ≤ traceSupEnergy w f := by
  rw [traceSupEnergy_def, traceSupEnergy_def]
  refine iSup₂_le fun A hA ↦ le_iSup₂_of_le A hA (ENNReal.ofReal_le_ofReal ?_)
  rw [networkEnergy_eq_half_sum_sq, networkEnergy_eq_half_sum_sq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
    mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)) (by norm_num)
  have habs : |max (0 : ℝ) (f x.1) - max 0 (f y.1)| ≤ |f x.1 - f y.1| := by
    simpa only [max_comm (0 : ℝ)] using abs_max_sub_max_le_abs (f x.1) (f y.1) (0 : ℝ)
  nlinarith [sq_abs (max (0 : ℝ) (f x.1) - max 0 (f y.1)), sq_abs (f x.1 - f y.1),
    abs_nonneg (max (0 : ℝ) (f x.1) - max 0 (f y.1)), abs_nonneg (f x.1 - f y.1)]

/-- Bounded finite-energy functions are closed under pointwise multiplication. -/
theorem traceSupEnergy_mul_lt_top {K : Type*}
    (w : ∀ A : Finset K, A.Nonempty → A → A → ℝ≥0)
    {f g : K → ℝ} {Mf Mg : ℝ} (hMf : ∀ x, |f x| ≤ Mf) (hMg : ∀ x, |g x| ≤ Mg)
    (hf : traceSupEnergy w f < ⊤) (hg : traceSupEnergy w g < ⊤) :
    traceSupEnergy w (f * g) < ⊤ := by
  have hle : traceSupEnergy w (f * g) ≤
      ENNReal.ofReal (2 * Mf ^ 2) * traceSupEnergy w g +
        ENNReal.ofReal (2 * Mg ^ 2) * traceSupEnergy w f := by
    rw [traceSupEnergy_def w (f * g)]; refine iSup₂_le fun A hA ↦ ?_
    have hE : networkEnergy (w A hA) (fun a : A ↦ (f * g) a.1) ≤
        2 * Mf ^ 2 * networkEnergy (w A hA) (fun a : A ↦ g a.1) +
        2 * Mg ^ 2 * networkEnergy (w A hA) (fun a : A ↦ f a.1) := by
      rw [networkEnergy_eq_half_sum_sq, networkEnergy_eq_half_sum_sq, networkEnergy_eq_half_sum_sq]
      have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦
        Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦ show
            (w A hA x y : ℝ) * ((f * g) x.1 - (f * g) y.1) ^ 2 ≤
              2 * Mf ^ 2 * ((w A hA x y : ℝ) * (g x.1 - g y.1) ^ 2) +
              2 * Mg ^ 2 * ((w A hA x y : ℝ) * (f x.1 - f y.1) ^ 2) by
          simp only [Pi.mul_apply]
          have hfx : (f x.1) ^ 2 ≤ Mf ^ 2 := by
            nlinarith [sq_abs (f x.1), hMf x.1, abs_nonneg (f x.1)]
          have hgy : (g y.1) ^ 2 ≤ Mg ^ 2 := by
            nlinarith [sq_abs (g y.1), hMg y.1, abs_nonneg (g y.1)]
          have hsq : (f x.1 * g x.1 - f y.1 * g y.1) ^ 2 ≤
              2 * Mf ^ 2 * (g x.1 - g y.1) ^ 2 + 2 * Mg ^ 2 * (f x.1 - f y.1) ^ 2 := by
            nlinarith [sq_nonneg (f x.1 * (g x.1 - g y.1) - g y.1 * (f x.1 - f y.1)),
              sq_nonneg (g x.1 - g y.1), sq_nonneg (f x.1 - f y.1)]
          linarith [mul_le_mul_of_nonneg_left hsq (NNReal.coe_nonneg (w A hA x y))]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum; linarith
    have hg' : ENNReal.ofReal (networkEnergy (w A hA) (fun a : A ↦ g a.1)) ≤
      traceSupEnergy w g := by
      rw [traceSupEnergy_def]; exact le_iSup₂_of_le A hA le_rfl
    have hf' : ENNReal.ofReal (networkEnergy (w A hA) (fun a : A ↦ f a.1)) ≤
      traceSupEnergy w f := by
      rw [traceSupEnergy_def]; exact le_iSup₂_of_le A hA le_rfl
    exact (ENNReal.ofReal_le_ofReal hE).trans (by
      rw [ENNReal.ofReal_add (mul_nonneg (by positivity) (networkEnergy_nonneg _ _))
          (mul_nonneg (by positivity) (networkEnergy_nonneg _ _)),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Mf ^ 2),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Mg ^ 2)]
      exact add_le_add (mul_le_mul_of_nonneg_left hg' bot_le)
        (mul_le_mul_of_nonneg_left hf' bot_le))
  exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf⟩)

/-- The polarized form on the diagonal recovers `(traceSupEnergy w f).toReal`. -/
theorem tracePolarizedEnergy_self {K : Type*}
    (w : ∀ A : Finset K, A.Nonempty → A → A → ℝ≥0) (f : K → ℝ) :
    tracePolarizedEnergy w f f = (traceSupEnergy w f).toReal := by
  rw [tracePolarizedEnergy_def, show f + f = (2 : ℝ) • f from funext fun _ ↦ by simp [two_mul],
    show f - f = fun _ ↦ (0 : ℝ) from funext fun _ ↦ by simp, traceSupEnergy_smul,
    traceSupEnergy_const, ENNReal.toReal_zero, sub_zero, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num)]; ring

/-- Symmetry of `tracePolarizedEnergy`. -/
theorem tracePolarizedEnergy_symm {K : Type*}
    (w : ∀ A : Finset K, A.Nonempty → A → A → ℝ≥0) (f g : K → ℝ) :
    tracePolarizedEnergy w f g = tracePolarizedEnergy w g f := by
  rw [tracePolarizedEnergy_def, tracePolarizedEnergy_def, add_comm f g,
    show f - g = (-1 : ℝ) • (g - f) from funext fun _ ↦ by simp, traceSupEnergy_smul]; norm_num

/-- Constant functions pair to zero under `tracePolarizedEnergy`. -/
theorem tracePolarizedEnergy_const_left {K : Type*}
    (w : ∀ A : Finset K, A.Nonempty → A → A → ℝ≥0) (c : ℝ) (g : K → ℝ) :
    tracePolarizedEnergy w (fun _ ↦ c) g = 0 := by
  rw [tracePolarizedEnergy_def,
    show (fun _ ↦ c) + g = fun x ↦ g x + c from funext fun x ↦ add_comm c (g x),
    show (fun _ ↦ c) - g = fun x ↦ ((-1 : ℝ) • g) x + c from funext fun _ ↦ by simp; ring,
    traceSupEnergy_add_const, traceSupEnergy_add_const, traceSupEnergy_smul]; norm_num

section QuadraticForm

variable {K : Type*} [MetricSpace K] {w : ∀ A : Finset K, A.Nonempty → A → A → ℝ≥0}
  (hw_net : ∀ (A : Finset K) (hA : A.Nonempty), IsConductanceNetwork (w A hA))
  (hw_diag : ∀ (A : Finset K) (hA : A.Nonempty) (a : A), w A hA a a = 0)
  (hw_eff : ∀ (A : Finset K) (hA : A.Nonempty) (a b : A), a ≠ b →
    0 < effectiveConductance (w A hA) {a} {b} ∧ dist a.1 b.1 = effectiveResistance (w A hA) a b)

include hw_net hw_diag hw_eff

/-- Parallelogram identity for `traceSupEnergy` in `ℝ≥0∞`. -/
theorem traceSupEnergy_parallelogram (f g : K → ℝ) :
    traceSupEnergy w (f + g) + traceSupEnergy w (f - g) =
      2 * traceSupEnergy w f + 2 * traceSupEnergy w g := by
  classical
  by_cases hK : Nonempty K
  · have : Nonempty {A : Finset K // A.Nonempty} :=
      ⟨⟨{Classical.arbitrary K}, Finset.singleton_nonempty _⟩⟩
    have hle_sup : ∀ (h : K → ℝ) (A : Finset K) (hA : A.Nonempty),
        ENNReal.ofReal (networkEnergy (w A hA) (fun a : A ↦ h a.1)) ≤ traceSupEnergy w h :=
      fun h A hA ↦ by rw [traceSupEnergy_def]; exact le_iSup₂_of_le A hA le_rfl
    have hpar_en : ∀ (C : Finset K) (hC : C.Nonempty),
        ENNReal.ofReal (networkEnergy (w C hC) (fun c : C ↦ (f + g) c.1)) +
          ENNReal.ofReal (networkEnergy (w C hC) (fun c : C ↦ (f - g) c.1)) =
        2 * ENNReal.ofReal (networkEnergy (w C hC) (fun c : C ↦ f c.1)) +
          2 * ENNReal.ofReal (networkEnergy (w C hC) (fun c : C ↦ g c.1)) := fun C hC ↦ by
      rw [← ENNReal.ofReal_add (networkEnergy_nonneg _ _) (networkEnergy_nonneg _ _),
        show (fun c : C ↦ (f + g) c.1) = (fun c : C ↦ f c.1) + (fun c : C ↦ g c.1) from rfl,
        show (fun c : C ↦ (f - g) c.1) = (fun c : C ↦ f c.1) - (fun c : C ↦ g c.1) from rfl,
        networkEnergy_parallelogram,
        ENNReal.ofReal_add (mul_nonneg (by norm_num) (networkEnergy_nonneg _ _))
          (mul_nonneg (by norm_num) (networkEnergy_nonneg _ _)),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    apply le_antisymm
    · rw [traceSupEnergy_eq_iSup_subtype w (f + g), traceSupEnergy_eq_iSup_subtype w (f - g),
        ENNReal.iSup_add]
      refine iSup_le fun A ↦ by
        rw [ENNReal.add_iSup]; refine iSup_le fun B ↦ ?_
        let C := A.1 ∪ B.1; have hC : C.Nonempty := A.2.mono Finset.subset_union_left
        exact (add_le_add (ENNReal.ofReal_le_ofReal (networkEnergy_mono_of_kigamiTrace
            hw_net hw_diag hw_eff Finset.subset_union_left A.2 hC (f + g)))
            (ENNReal.ofReal_le_ofReal (networkEnergy_mono_of_kigamiTrace
            hw_net hw_diag hw_eff Finset.subset_union_right B.2 hC (f - g)))).trans
          ((hpar_en C hC).le.trans (add_le_add (mul_le_mul_of_nonneg_left (hle_sup f C hC) bot_le)
            (mul_le_mul_of_nonneg_left (hle_sup g C hC) bot_le)))
    · rw [traceSupEnergy_eq_iSup_subtype w f, traceSupEnergy_eq_iSup_subtype w g,
        ENNReal.mul_iSup, ENNReal.mul_iSup, ENNReal.iSup_add]
      refine iSup_le fun A ↦ by
        rw [ENNReal.add_iSup]; refine iSup_le fun B ↦ ?_
        let C := A.1 ∪ B.1; have hC : C.Nonempty := A.2.mono Finset.subset_union_left
        exact (add_le_add (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
            (networkEnergy_mono_of_kigamiTrace hw_net hw_diag hw_eff
              Finset.subset_union_left A.2 hC f)) bot_le)
            (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
            (networkEnergy_mono_of_kigamiTrace hw_net hw_diag hw_eff
              Finset.subset_union_right B.2 hC g)) bot_le)).trans
          ((hpar_en C hC).symm.le.trans (add_le_add (hle_sup (f + g) C hC) (hle_sup (f - g) C hC)))
  · have : IsEmpty K := not_nonempty_iff.mp hK; simp [traceSupEnergy_eq_zero_of_isEmpty]

/-- Finite-energy functions are closed under addition. -/
theorem traceSupEnergy_add_lt_top {f g : K → ℝ} (hf : traceSupEnergy w f < ⊤)
    (hg : traceSupEnergy w g < ⊤) : traceSupEnergy w (f + g) < ⊤ :=
  lt_of_le_of_lt
    (by rw [← traceSupEnergy_parallelogram hw_net hw_diag hw_eff f g]; exact le_self_add)
    (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by norm_num) hf, ENNReal.mul_lt_top (by norm_num) hg⟩)

/-- Finite-energy functions are closed under subtraction. -/
theorem traceSupEnergy_sub_lt_top {f g : K → ℝ} (hf : traceSupEnergy w f < ⊤)
    (hg : traceSupEnergy w g < ⊤) : traceSupEnergy w (f - g) < ⊤ :=
  lt_of_le_of_lt
    (by rw [← traceSupEnergy_parallelogram hw_net hw_diag hw_eff f g]; exact le_add_self)
    (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by norm_num) hf, ENNReal.mul_lt_top (by norm_num) hg⟩)

private lemma exists_finset_networkEnergy_near [Nonempty K]
    {f : K → ℝ} (hf : traceSupEnergy w f < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ A₀ : Finset K, A₀.Nonempty ∧ ∀ (A : Finset K) (hA : A.Nonempty), A₀ ⊆ A →
      |(networkEnergy (w A hA) (fun a : A ↦ f a.1)) - (traceSupEnergy w f).toReal| < ε := by
  by_cases hzero : traceSupEnergy w f = 0
  · refine ⟨{Classical.arbitrary K}, Finset.singleton_nonempty _, fun A hA _ ↦ ?_⟩
    have hE0 : networkEnergy (w A hA) (fun a : A ↦ f a.1) = 0 :=
      le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm
        (by rw [← hzero, traceSupEnergy_def]; exact le_iSup₂_of_le A hA le_rfl) bot_le))
        (networkEnergy_nonneg _ _)
    simpa [hzero, hE0] using hε
  · have hlt : ENNReal.ofReal ((traceSupEnergy w f).toReal - ε) < traceSupEnergy w f := by
      conv_rhs => rw [← ENNReal.ofReal_toReal hf.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hzero hf.ne)).mpr (by linarith)
    rw [traceSupEnergy_def] at hlt
    obtain ⟨A₀, hA₀_lt⟩ := lt_iSup_iff.mp hlt; obtain ⟨hA₀, hlt'⟩ := lt_iSup_iff.mp hA₀_lt
    refine ⟨A₀, hA₀, fun A hA hsub ↦ ?_⟩
    have hle : ENNReal.ofReal (networkEnergy (w A hA) (fun a : A ↦ f a.1)) ≤
      traceSupEnergy w f := by
      rw [traceSupEnergy_def]; exact le_iSup₂_of_le A hA le_rfl
    have hupper : networkEnergy (w A hA) (fun a : A ↦ f a.1) ≤ (traceSupEnergy w f).toReal := by
      simpa [ENNReal.toReal_ofReal (networkEnergy_nonneg _ _)] using ENNReal.toReal_mono hf.ne hle
    have hlower0 : (traceSupEnergy w f).toReal - ε <
        networkEnergy (w A₀ hA₀) (fun a : A₀ ↦ f a.1) := by
      by_contra h; push Not at h; exact not_lt_of_ge (ENNReal.ofReal_le_ofReal h) hlt'
    have hmono := networkEnergy_mono_of_kigamiTrace hw_net hw_diag hw_eff hsub hA₀ hA f
    rw [abs_lt]; constructor <;> linarith

private lemma exists_finset_networkDirichlet_near [Nonempty K]
    {f g : K → ℝ} (hf : traceSupEnergy w f < ⊤) (hg : traceSupEnergy w g < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A₀ : Finset K, A₀.Nonempty ∧ ∀ (A : Finset K) (hA : A.Nonempty), A₀ ⊆ A →
      |networkDirichlet (w A hA) (fun a : A ↦ f a.1) (fun a : A ↦ g a.1) -
        tracePolarizedEnergy w f g| < ε := by
  classical
  obtain ⟨A₁, hA₁, h1⟩ := exists_finset_networkEnergy_near hw_net hw_diag hw_eff
    (traceSupEnergy_add_lt_top hw_net hw_diag hw_eff hf hg) (by linarith : 0 < 2 * ε)
  obtain ⟨A₂, _, h2⟩ := exists_finset_networkEnergy_near hw_net hw_diag hw_eff
    (traceSupEnergy_sub_lt_top hw_net hw_diag hw_eff hf hg) (by linarith : 0 < 2 * ε)
  refine ⟨A₁ ∪ A₂, hA₁.mono Finset.subset_union_left, fun A hA hsub ↦ ?_⟩
  have h1A := h1 A hA (Finset.subset_union_left.trans hsub)
  have h2A := h2 A hA (Finset.subset_union_right.trans hsub)
  rw [networkDirichlet_eq_polar, tracePolarizedEnergy_def,
    show ((fun a : A ↦ f a.1) + fun a : A ↦ g a.1) = fun a : A ↦ (f + g) a.1 from rfl,
    show ((fun a : A ↦ f a.1) - fun a : A ↦ g a.1) = fun a : A ↦ (f - g) a.1 from rfl]
  rw [abs_lt] at h1A h2A ⊢; constructor <;> linarith

/-- Left additivity of `tracePolarizedEnergy` on finite-energy functions. -/
theorem tracePolarizedEnergy_add_left {f₁ f₂ g : K → ℝ}
    (hf₁ : traceSupEnergy w f₁ < ⊤) (hf₂ : traceSupEnergy w f₂ < ⊤)
    (hg : traceSupEnergy w g < ⊤) :
    tracePolarizedEnergy w (f₁ + f₂) g =
      tracePolarizedEnergy w f₁ g + tracePolarizedEnergy w f₂ g := by
  classical
  by_cases hK : Nonempty K
  · apply eq_of_abs_sub_le_all; intro ε hε
    obtain ⟨A₀, hA₀, h0⟩ := exists_finset_networkDirichlet_near hw_net hw_diag hw_eff
      (traceSupEnergy_add_lt_top hw_net hw_diag hw_eff hf₁ hf₂) hg (by linarith : 0 < ε / 3)
    obtain ⟨A₁, _, h1⟩ := exists_finset_networkDirichlet_near hw_net hw_diag hw_eff
      hf₁ hg (by linarith : 0 < ε / 3)
    obtain ⟨A₂, _, h2⟩ := exists_finset_networkDirichlet_near hw_net hw_diag hw_eff
      hf₂ hg (by linarith : 0 < ε / 3)
    let A := A₀ ∪ A₁ ∪ A₂
    have hA : A.Nonempty := (hA₀.mono Finset.subset_union_left).mono Finset.subset_union_left
    have h0A := h0 A hA (Finset.subset_union_left.trans Finset.subset_union_left)
    have h1A := h1 A hA (Finset.subset_union_right.trans Finset.subset_union_left)
    have h2A := h2 A hA Finset.subset_union_right
    have hadd : networkDirichlet (w A hA) (fun a : A ↦ (f₁ + f₂) a.1) (fun a : A ↦ g a.1) =
        networkDirichlet (w A hA) (fun a : A ↦ f₁ a.1) (fun a : A ↦ g a.1) +
        networkDirichlet (w A hA) (fun a : A ↦ f₂ a.1) (fun a : A ↦ g a.1) :=
      networkDirichlet_add_left _ _ _ _
    rw [abs_lt] at h0A h1A h2A; rw [abs_le]; constructor <;> linarith
  · have : IsEmpty K := not_nonempty_iff.mp hK
    simp [tracePolarizedEnergy_def, traceSupEnergy_eq_zero_of_isEmpty]

/-- Left homogeneity of `tracePolarizedEnergy` on finite-energy functions. -/
theorem tracePolarizedEnergy_smul_left (r : ℝ) {f g : K → ℝ}
    (hf : traceSupEnergy w f < ⊤) (hg : traceSupEnergy w g < ⊤) :
    tracePolarizedEnergy w (r • f) g = r * tracePolarizedEnergy w f g := by
  classical
  by_cases hK : Nonempty K
  · apply eq_of_abs_sub_le_all; intro ε hε
    obtain ⟨A₀, hA₀, h0⟩ := exists_finset_networkDirichlet_near hw_net hw_diag hw_eff
      (traceSupEnergy_smul_lt_top r hf) hg (by linarith : 0 < ε / 2)
    obtain ⟨A₁, _, h1⟩ := exists_finset_networkDirichlet_near hw_net hw_diag hw_eff
      hf hg (div_pos (by linarith : 0 < ε / 2) (by positivity : 0 < |r| + 1))
    let A := A₀ ∪ A₁; have hA : A.Nonempty := hA₀.mono Finset.subset_union_left
    have h0A := h0 A hA Finset.subset_union_left; have h1A := h1 A hA Finset.subset_union_right
    have hsmul : networkDirichlet (w A hA) (fun a : A ↦ (r • f) a.1) (fun a : A ↦ g a.1) =
        r * networkDirichlet (w A hA) (fun a : A ↦ f a.1) (fun a : A ↦ g a.1) :=
      networkDirichlet_smul_left _ _ _ _
    have hmul : |r * (networkDirichlet (w A hA) (fun a : A ↦ f a.1) (fun a : A ↦ g a.1) -
        tracePolarizedEnergy w f g)| < ε / 2 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)).trans_lt
        ((mul_lt_mul_of_pos_left h1A (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity)))
    rw [abs_lt] at h0A hmul; rw [abs_le]; constructor <;> linarith
  · have : IsEmpty K := not_nonempty_iff.mp hK
    simp [tracePolarizedEnergy_def, traceSupEnergy_eq_zero_of_isEmpty]

end QuadraticForm

/-! ### Harmonic Point Separation and Stone–Weierstrass Density -/

private lemma matrix_tendsto_det {I : Type*} [Fintype I] [DecidableEq I]
    {M : ℕ → Matrix I I ℝ} {M₀ : Matrix I I ℝ}
    (hM : ∀ p q : I, Tendsto (fun k ↦ M k p q) atTop (𝓝 (M₀ p q))) :
    Tendsto (fun k ↦ (M k).det) atTop (𝓝 M₀.det) := by
  simp_rw [Matrix.det_apply]
  exact tendsto_sum_finset _ fun σ _ ↦
    Tendsto.const_smul (tendsto_prod_finset _ fun i _ ↦ hM (σ i) i) _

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

private lemma restrictedLaplacianMatrix_row_sum' {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → V → ℝ≥0} (hdiag : ∀ v, c v v = 0) (o : V) (x : {v : V // v ≠ o}) :
    ∑ y : {v : V // v ≠ o}, restrictedLaplacianMatrix c o x y = (c x.1 o : ℝ) := by
  have hsum : ∑ y : {v : V // v ≠ o},
      (if x = y then vertexConductance c x.1 else -(c x.1 y.1 : ℝ)) =
      vertexConductance c x.1 - ∑ y ∈ Finset.univ.erase x, (c x.1 y.1 : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [show ∑ y ∈ Finset.univ.erase x,
        (if x = y then vertexConductance c x.1 else -(c x.1 y.1 : ℝ)) =
        -(∑ y ∈ Finset.univ.erase x, (c x.1 y.1 : ℝ)) by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun y hy ↦ by simp [(Finset.mem_erase.mp hy).1.symm]]; ring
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

private lemma eq_of_networkEnergy_eq_inv_dist {K : Type*} [MetricSpace K]
    {w : ∀ A : Finset K, A.Nonempty → A → A → ℝ≥0}
    (hw_net : ∀ (A : Finset K) (hA : A.Nonempty), IsConductanceNetwork (w A hA))
    (hw_eff : ∀ (A : Finset K) (hA : A.Nonempty) (a b : A), a ≠ b →
      0 < effectiveConductance (w A hA) {a} {b} ∧ dist a.1 b.1 = effectiveResistance (w A hA) a b)
    {A : Finset K} (hA : A.Nonempty) {x y : A} (hxy : x ≠ y) {f₁ f₂ : A → ℝ}
    (hf₁x : f₁ x = 1) (hf₁y : f₁ y = 0) (hf₂x : f₂ x = 1) (hf₂y : f₂ y = 0)
    (hE₁ : networkEnergy (w A hA) f₁ = (dist x.1 y.1)⁻¹)
    (hE₂ : networkEnergy (w A hA) f₂ = (dist x.1 y.1)⁻¹) : f₁ = f₂ := by
  let m : A → ℝ := (1 / 2 : ℝ) • (f₁ + f₂); let d : A → ℝ := (1 / 2 : ℝ) • (f₁ - f₂)
  have hm_ge : (dist x.1 y.1)⁻¹ ≤ networkEnergy (w A hA) m := by
    rw [(hw_eff A hA x y hxy).2, effectiveResistance_def, inv_inv]
    exact effectiveConductance_le_networkEnergy (w A hA) (mem_voltageSet_iff.mpr
      ⟨fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz]; simp [m, hf₁x, hf₂x]; norm_num,
       fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz]; simp [m, hf₁y, hf₂y]⟩)
  have hpar := networkEnergy_parallelogram (w A hA) f₁ f₂
  have hm_eq : networkEnergy (w A hA) m = (1 / 4 : ℝ) * networkEnergy (w A hA) (f₁ + f₂) := by
    rw [show m = fun z ↦ ((f₁ + f₂) z - 0) / 2 from funext fun _ ↦ by simp [m]; ring,
      networkEnergy_scale_sub]; norm_num
  have hd_eq : networkEnergy (w A hA) d = (1 / 4 : ℝ) * networkEnergy (w A hA) (f₁ - f₂) := by
    rw [show d = fun z ↦ ((f₁ - f₂) z - 0) / 2 from funext fun _ ↦ by simp [d]; ring,
      networkEnergy_scale_sub]; norm_num
  have hconst := (networkEnergy_eq_zero_iff_const (hw_net A hA)
    (fun a b hab ↦ (hw_eff A hA a b hab).1) d).mp
    (le_antisymm (by linarith) (networkEnergy_nonneg _ _))
  funext z; have hz := hconst z y
  simp only [d, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hf₁y, hf₂y, sub_self, mul_zero] at hz
  linarith

section CompactDensity

variable {K : Type*} [MetricSpace K] [CompactSpace K] [Nonempty K]

/-- Harmonic point separation on a compact resistance metric space. -/
theorem exists_finiteEnergy_separating_points
    {w : ∀ A : Finset K, A.Nonempty → A → A → ℝ≥0}
    (hw_net : ∀ (A : Finset K) (hA : A.Nonempty), IsConductanceNetwork (w A hA))
    (hw_diag : ∀ (A : Finset K) (hA : A.Nonempty) (a : A), w A hA a a = 0)
    (hw_eff : ∀ (A : Finset K) (hA : A.Nonempty) (a b : A), a ≠ b →
      0 < effectiveConductance (w A hA) {a} {b} ∧ dist a.1 b.1 = effectiveResistance (w A hA) a b)
    {x y : K} (hxy : x ≠ y) :
    ∃ h : C(K, ℝ), h x = 1 ∧ h y = 0 ∧
      traceSupEnergy w h ≤ ENNReal.ofReal ((dist x y)⁻¹) := by
  classical
  obtain ⟨d₀, hd₀⟩ := TopologicalSpace.exists_dense_seq K
  let seq : ℕ → K := fun n ↦ match n with | 0 => x | 1 => y | k + 2 => d₀ k
  have hD_dense : Dense (Set.range seq) :=
    hd₀.mono (Set.range_subset_iff.mpr fun k ↦ ⟨k + 2, rfl⟩)
  let A : ℕ → Finset K := fun n ↦ (Finset.range (n + 2)).image seq
  have hxA : ∀ n, x ∈ A n := fun n ↦ Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  have hyA : ∀ n, y ∈ A n := fun n ↦ Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
  have hAne : ∀ n, (A n).Nonempty := fun n ↦ ⟨x, hxA n⟩
  have hAmono : ∀ {m n : ℕ}, m ≤ n → A m ⊆ A n := fun hmn ↦
    Finset.image_subset_image (Finset.range_mono (by omega))
  let S : Finset K := {x, y}; have hSne : S.Nonempty := ⟨x, by simp [S]⟩
  have hSA : ∀ n, S ⊆ A n := fun n z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hxA n
    · rw [Finset.mem_singleton.mp hz']; exact hyA n
  let u₀ : S → ℝ := fun z ↦ if z.1 = x then 1 else 0
  have hu₀_E : networkEnergy (w S hSne) u₀ = (dist x y)⁻¹ := by
    let sx : S := ⟨x, by simp [S]⟩; let sy : S := ⟨y, by simp [S]⟩
    have hsxy : sx ≠ sy := fun h ↦ hxy (congrArg Subtype.val h)
    have hvolt : voltageSet {sx} {sy} = {u₀} := by
      ext g; simp only [mem_voltageSet_iff, Set.mem_singleton_iff]; constructor
      · rintro ⟨hgx, hgy⟩; funext z
        rcases Finset.mem_insert.mp z.2 with hz | hz'
        · have hz' : z = sx := Subtype.ext hz; rw [hz', hgx sx rfl]; simp [u₀, sx]
        · have hz'' : z = sy := Subtype.ext (Finset.mem_singleton.mp hz')
          rw [hz'', hgy sy rfl]; simp [u₀, sy, hxy.symm]
      · rintro rfl; exact ⟨fun z hz ↦ by subst hz; simp [u₀, sx],
          fun z hz ↦ by subst hz; simp [u₀, sy, hxy.symm]⟩
    have hEC : dist x y = (effectiveConductance (w S hSne) {sx} {sy})⁻¹ := by
      simpa [sx, sy, effectiveResistance_def] using (hw_eff S hSne sx sy hsxy).2
    rw [hEC, inv_inv, effectiveConductance_def, hvolt, Set.image_singleton, csInf_singleton]
  have hex : ∀ n, ∃ fn : A n → ℝ, fn ⟨x, hxA n⟩ = 1 ∧ fn ⟨y, hyA n⟩ = 0 ∧
      networkEnergy (w (A n) (hAne n)) fn = (dist x y)⁻¹ := fun n ↦ by
    obtain ⟨fn, hfn_eq, hfn_E⟩ := exists_extension_eq_networkEnergy_of_kigamiTrace
      hw_net hw_diag hw_eff (hSA n) hSne (hAne n) u₀
    exact ⟨fn, by simpa [u₀] using hfn_eq ⟨x, by simp [S]⟩,
      by simpa [u₀, hxy.symm] using hfn_eq ⟨y, by simp [S]⟩, hfn_E.trans hu₀_E⟩
  choose fn hfnx hfny hfnE using hex
  have hcompat : ∀ {m n : ℕ} (hmn : m ≤ n) (a : A m), fn n ⟨a.1, hAmono hmn a.2⟩ = fn m a :=
    fun {m n} hmn ↦ by
      let g : A m → ℝ := fun a ↦ fn n ⟨a.1, hAmono hmn a.2⟩
      have hxyA : (⟨x, hxA m⟩ : A m) ≠ ⟨y, hyA m⟩ := fun h ↦ hxy (Subtype.mk.inj h)
      have hgle : networkEnergy (w (A m) (hAne m)) g ≤ (dist x y)⁻¹ := by
        rw [← hfnE n]
        exact (kigamiTrace_trace_eq hw_net hw_diag hw_eff (hAmono hmn) (hAne m) (hAne n)).1 (fn n)
      have hgge : (dist x y)⁻¹ ≤ networkEnergy (w (A m) (hAne m)) g := by
        rw [(hw_eff (A m) (hAne m) ⟨x, hxA m⟩ ⟨y, hyA m⟩ hxyA).2, effectiveResistance_def, inv_inv]
        exact effectiveConductance_le_networkEnergy (w (A m) (hAne m)) (mem_voltageSet_iff.mpr
          ⟨fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz]; exact hfnx n,
           fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz]; exact hfny n⟩)
      exact fun a ↦ congrFun (eq_of_networkEnergy_eq_inv_dist hw_net hw_eff (hAne m) hxyA
        (hfnx n) (hfny n) (hfnx m) (hfny m) (le_antisymm hgle hgge) (hfnE m)) a
  let Dset : Set K := Set.range seq
  have hmemA : ∀ z : Dset, z.1 ∈ A z.2.choose := fun z ↦
    Finset.mem_image.mpr ⟨z.2.choose, Finset.mem_range.mpr (by omega), z.2.choose_spec⟩
  let h₀ : Dset → ℝ := fun z ↦ fn z.2.choose ⟨z.1, hmemA z⟩
  have hh₀_eq : ∀ (n : ℕ) (z : Dset) (hz : z.1 ∈ A n), h₀ z = fn n ⟨z.1, hz⟩ := fun n z hz ↦
    (hcompat (le_max_left z.2.choose n) ⟨z.1, hmemA z⟩).symm.trans
      (hcompat (le_max_right z.2.choose n) ⟨z.1, hz⟩)
  have hh₀_uc : UniformContinuous h₀ := Metric.uniformContinuous_iff.mpr fun ε hε ↦ by
    set R := (dist x y)⁻¹; have hR : 0 ≤ R := inv_nonneg.mpr dist_nonneg
    refine ⟨ε ^ 2 / (R + 1), div_pos (sq_pos_of_pos hε) (by linarith), fun z₁ z₂ hlt ↦ ?_⟩
    let N := max z₁.2.choose z₂.2.choose
    have hsq : (h₀ z₁ - h₀ z₂) ^ 2 ≤ dist z₁.1 z₂.1 * R := by
      rw [hh₀_eq N z₁ (hAmono (le_max_left _ _) (hmemA z₁)),
        hh₀_eq N z₂ (hAmono (le_max_right _ _) (hmemA z₂)), ← hfnE N]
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
  have hE_D : ∀ (F : Finset K) (hF : F.Nonempty), (∀ z ∈ F, z ∈ Dset) →
      networkEnergy (w F hF) (fun z : F ↦ hC z.1) ≤ (dist x y)⁻¹ := fun F hF hFD ↦ by
    let idx : K → ℕ := fun z ↦ if hz : z ∈ Dset then hz.choose else 0
    let N : ℕ := F.sup idx
    have hFA : F ⊆ A N := fun z hz ↦ by
      have hzD : z ∈ Dset := hFD z hz
      exact hAmono (by simpa [idx, hzD] using Finset.le_sup (f := idx) hz) (hmemA ⟨z, hzD⟩)
    have hEq_AN : (fun a : A N ↦ hC a.1) = fn N := funext fun a ↦ by
      obtain ⟨k, _, hka⟩ := Finset.mem_image.mp a.2
      rw [hh_eq_D ⟨a.1, ⟨k, hka⟩⟩, hh₀_eq N ⟨a.1, ⟨k, hka⟩⟩ a.2]
    exact (networkEnergy_mono_of_kigamiTrace hw_net hw_diag hw_eff hFA hF (hAne N) hC).trans_eq
      (by rw [hEq_AN, hfnE N])
  refine ⟨hC, by rw [hh_eq_D ⟨x, ⟨0, rfl⟩⟩, hh₀_eq 0 ⟨x, ⟨0, rfl⟩⟩ (hxA 0), hfnx 0],
    by rw [hh_eq_D ⟨y, ⟨1, rfl⟩⟩, hh₀_eq 0 ⟨y, ⟨1, rfl⟩⟩ (hyA 0), hfny 0], ?_⟩
  rw [traceSupEnergy_def]; refine iSup₂_le fun B hB ↦ ENNReal.ofReal_le_ofReal ?_
  by_cases hcard : B.card ≤ 1
  · have hsub : Subsingleton B := Fintype.card_le_one_iff_subsingleton.mp (by simpa using hcard)
    rw [networkEnergy_eq_half_sum_sq,
      Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
        rw [Subsingleton.elim a b, sub_self, sq, zero_mul, mul_zero], mul_zero]
    exact inv_nonneg.mpr dist_nonneg
  · push Not at hcard; set m := B.card
    let eB : Fin m ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
    have happrox : ∀ i : Fin m, ∃ s : ℕ → K, (∀ k, s k ∈ Dset) ∧ Tendsto s atTop (𝓝 (eB i).1) :=
      fun i ↦ by
        have hsub : ∀ k : ℕ, ∃ z ∈ Dset, dist z (eB i).1 < (1 : ℝ) / (k + 1) := fun k ↦ by
          obtain ⟨z, hzB, hzD⟩ := (mem_closure_iff_nhds.mp (hD_dense (eB i).1))
            (Metric.ball (eB i).1 ((1 : ℝ) / (k + 1))) (Metric.ball_mem_nhds _ (by positivity))
          exact ⟨z, hzD, hzB⟩
        choose s hsD hs_dist using hsub
        refine ⟨s, hsD, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        exact ⟨N, fun k hk ↦ (hs_dist k).trans_le ((one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hk 1)).trans hN.le)⟩
    choose b hbD hb_lim using happrox
    have hinj_ev : ∀ᶠ k in atTop, Function.Injective (fun i : Fin m ↦ b i k) := by
      have hall : ∀ᶠ k in atTop, ∀ p : Fin m × Fin m, p.1 ≠ p.2 → b p.1 k ≠ b p.2 k :=
        Filter.eventually_all.mpr fun p ↦ by
          by_cases hp : p.1 = p.2
          · exact Filter.Eventually.of_forall fun _ h ↦ absurd hp h
          · have hd_pos : 0 < dist (eB p.1).1 (eB p.2).1 :=
              dist_pos.mpr fun h ↦ hp (eB.injective (Subtype.ext h))
            filter_upwards [((hb_lim p.1).dist (hb_lim p.2)).eventually (Ioi_mem_nhds hd_pos)]
              with k hk _; exact dist_pos.mp hk
      filter_upwards [hall] with k hk i j hij; by_contra hne; exact hk (i, j) hne hij
    let o : Fin m := ⟨0, by omega⟩
    let c : Fin m → Fin m → ℝ≥0 := fun i j ↦ w B hB (eB i) (eB j)
    obtain ⟨hc_net, hc_diag, hL_det, hG_eq⟩ :=
      pullback_greenMatrix_props hw_net hw_diag hw_eff hB eB o (c := c) (fun _ _ ↦ rfl)
    let L := restrictedLaplacianMatrix c o
    have hG_det : L⁻¹.det ≠ 0 := fun h0 ↦ by
      have hmul : L.det * L⁻¹.det = 1 := by
        rw [← Matrix.det_mul, Matrix.mul_nonsing_inv L hL_det, Matrix.det_one]
      rw [h0, mul_zero] at hmul; norm_num at hmul
    let Bk : ℕ → Finset K := fun k ↦ Finset.univ.image (fun i : Fin m ↦ b i k)
    have hBk_ne : ∀ k, (Bk k).Nonempty :=
      fun k ↦ ⟨b o k, Finset.mem_image.mpr ⟨o, Finset.mem_univ _, rfl⟩⟩
    let ck : ℕ → Fin m → Fin m → ℝ≥0 := fun k i j ↦
      w (Bk k) (hBk_ne k) ⟨b i k, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
        ⟨b j k, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
    let Gk : ℕ → Matrix {i : Fin m // i ≠ o} {i : Fin m // i ≠ o} ℝ :=
      fun k p q ↦ (1 / 2 : ℝ) * (dist (b p.1 k) (b o k) + dist (b q.1 k) (b o k) -
        dist (b p.1 k) (b q.1 k))
    have hGk_inv_lim : ∀ p q : {i : Fin m // i ≠ o},
        Tendsto (fun k ↦ (Gk k)⁻¹ p q) atTop (𝓝 (L p q)) := fun p q ↦ by
      rw [← Matrix.nonsing_inv_nonsing_inv L hL_det]
      refine matrix_tendsto_inv (fun p' q' ↦ ?_) hG_det p q
      rw [hG_eq p' q']
      exact Tendsto.const_mul _ ((((hb_lim p'.1).dist (hb_lim o)).add
        ((hb_lim q'.1).dist (hb_lim o))).sub ((hb_lim p'.1).dist (hb_lim q'.1)))
    have hLk_eq_ev : ∀ᶠ k in atTop,
        restrictedLaplacianMatrix (ck k) o = (Gk k)⁻¹ ∧ IsConductanceNetwork (ck k) ∧
        (∀ i, ck k i i = 0) ∧ networkEnergy (ck k) (fun i ↦ hC (b i k)) ≤ (dist x y)⁻¹ := by
      filter_upwards [hinj_ev] with k hk
      let ek : Fin m ≃ Bk k := Equiv.ofBijective
        (fun i ↦ ⟨b i k, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
        ⟨fun _ _ h ↦ hk (Subtype.mk.inj h), fun z ↦ by
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp z.2; exact ⟨i, Subtype.ext hi⟩⟩
      obtain ⟨hck_net, hck_diag, hLk_det, hGk_pt⟩ :=
        pullback_greenMatrix_props hw_net hw_diag hw_eff (hBk_ne k) ek o (c := ck k) (fun _ _ ↦ rfl)
      have hGk_eq : (restrictedLaplacianMatrix (ck k) o)⁻¹ = Gk k := by
        ext p q; exact hGk_pt p q
      have hEk_le : networkEnergy (ck k) (fun i ↦ hC (b i k)) ≤ (dist x y)⁻¹ := by
        change networkEnergy (fun x y ↦ w (Bk k) (hBk_ne k) (ek x) (ek y))
            ((fun z : Bk k ↦ hC z.1) ∘ ek) ≤ _
        rw [networkEnergy_comp_equiv ek (w (Bk k) (hBk_ne k)) (fun z : Bk k ↦ hC z.1)]
        exact hE_D (Bk k) (hBk_ne k) fun z hz ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact hbD i k
      exact ⟨by rw [← hGk_eq, Matrix.nonsing_inv_nonsing_inv _ hLk_det], hck_net, hck_diag, hEk_le⟩
    have hck_lim : ∀ i j : Fin m, Tendsto (fun k ↦ (ck k i j : ℝ)) atTop (𝓝 (c i j : ℝ)) := by
      intro i j
      by_cases hij : i = j
      · subst hij
        exact tendsto_const_nhds.congr'
          (hLk_eq_ev.mono fun k hk ↦ by dsimp only; rw [hk.2.2.1 i, hc_diag i])
      · by_cases hi : i = o
        · subst hi; have hj : j ≠ o := Ne.symm hij
          have hsum := tendsto_sum_finset Finset.univ fun q _ ↦ hGk_inv_lim ⟨j, hj⟩ q
          rw [restrictedLaplacianMatrix_row_sum' hc_diag o ⟨j, hj⟩, hc_net.symm j o] at hsum
          exact hsum.congr' (hLk_eq_ev.mono fun k hk ↦ by
            rw [← hk.1, restrictedLaplacianMatrix_row_sum' hk.2.2.1 o ⟨j, hj⟩, hk.2.1.symm j o])
        · by_cases hj : j = o
          · subst hj
            have hsum := tendsto_sum_finset Finset.univ fun q _ ↦ hGk_inv_lim ⟨i, hi⟩ q
            rw [restrictedLaplacianMatrix_row_sum' hc_diag o ⟨i, hi⟩] at hsum
            exact hsum.congr' (hLk_eq_ev.mono fun k hk ↦ by
              rw [← hk.1, restrictedLaplacianMatrix_row_sum' hk.2.2.1 o ⟨i, hi⟩])
          · have hneg := (hGk_inv_lim ⟨i, hi⟩ ⟨j, hj⟩).neg
            rw [show -(L ⟨i, hi⟩ ⟨j, hj⟩) = (c i j : ℝ) by
              simp [L, restrictedLaplacianMatrix_apply, Subtype.ext_iff, hij]] at hneg
            exact hneg.congr' (hLk_eq_ev.mono fun k hk ↦ by
              rw [← hk.1]; simp [restrictedLaplacianMatrix_apply, Subtype.ext_iff, hij])
    have hEk_tendsto : Tendsto (fun k ↦ networkEnergy (ck k) (fun i ↦ hC (b i k))) atTop
        (𝓝 (networkEnergy (w B hB) (fun z : B ↦ hC z.1))) := by
      rw [← networkEnergy_comp_equiv eB (w B hB) (fun z : B ↦ hC z.1)]
      simp_rw [networkEnergy_eq_half_sum_sq]
      exact Tendsto.const_mul _ (tendsto_sum_finset _ fun i _ ↦ tendsto_sum_finset _ fun j _ ↦
        (hck_lim i j).mul ((((hC.continuous.tendsto _).comp (hb_lim i)).sub
          ((hC.continuous.tendsto _).comp (hb_lim j))).pow 2))
    exact le_of_tendsto hEk_tendsto (hLk_eq_ev.mono fun k hk ↦ hk.2.2.2)

/-- Stone–Weierstrass density of the finite-energy subalgebra in `C(K, ℝ)`. -/
theorem dense_finiteEnergy_continuousMap
    {w : ∀ A : Finset K, A.Nonempty → A → A → ℝ≥0}
    (hw_net : ∀ (A : Finset K) (hA : A.Nonempty), IsConductanceNetwork (w A hA))
    (hw_diag : ∀ (A : Finset K) (hA : A.Nonempty) (a : A), w A hA a a = 0)
    (hw_eff : ∀ (A : Finset K) (hA : A.Nonempty) (a b : A), a ≠ b →
      0 < effectiveConductance (w A hA) {a} {b} ∧ dist a.1 b.1 = effectiveResistance (w A hA) a b) :
    Dense {f : C(K, ℝ) | traceSupEnergy w f < ⊤} := by
  let A_alg : Subalgebra ℝ C(K, ℝ) :=
    { carrier := {f : C(K, ℝ) | traceSupEnergy w f < ⊤}
      mul_mem' := fun {f g} hf hg ↦ traceSupEnergy_mul_lt_top w
        (fun x ↦ by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f x)
        (fun x ↦ by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm g x) hf hg
      add_mem' := fun {f g} hf hg ↦ traceSupEnergy_add_lt_top hw_net hw_diag hw_eff hf hg
      algebraMap_mem' := fun c ↦ by
        change traceSupEnergy w (fun _ : K ↦ c) < ⊤
        rw [traceSupEnergy_const]; exact ENNReal.zero_lt_top }
  have hsep : A_alg.SeparatesPoints := fun {x y} hxy ↦ by
    obtain ⟨h, hhx, hhy, hhE⟩ := exists_finiteEnergy_separating_points hw_net hw_diag hw_eff hxy
    exact ⟨h, ⟨h, lt_of_le_of_lt hhE ENNReal.ofReal_lt_top, rfl⟩, by rw [hhx, hhy]; norm_num⟩
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A_alg hsep
  intro f; change f ∈ A_alg.topologicalClosure; rw [htop]; trivial

end CompactDensity

end PaperLib.Analysis

end
