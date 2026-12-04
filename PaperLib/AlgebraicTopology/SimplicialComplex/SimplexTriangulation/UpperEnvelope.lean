module

public import PaperLib.AlgebraicTopology.SimplicialComplex.SimplexTriangulation.General

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Regular Upper-Envelope Triangulations of $\Delta^d$

Regular upper-envelope triangulation criterion `Geometry.IsUpperEnvelopeData` and the induced
geometric simplicial complex `Geometry.upperEnvelopeComplex` realizing $\Delta^d$.

## Main declarations

- `Geometry.IsUpperEnvelopeData`, `Geometry.isUpperEnvelopeData_def`,
  `Geometry.isUpperEnvelopeData_iff`
- `Geometry.exists_isUpperEnvelopeData_one`, `Geometry.exists_not_isUpperEnvelopeData_one`
- `Geometry.upperEnvelopeComplex`, `Geometry.upperEnvelopeComplex_faces_def`,
  `Geometry.mem_upperEnvelopeComplex_iff`, `Geometry.finite_faces_upperEnvelopeComplex`,
  `Geometry.mem_faces_and_card_upperEnvelopeComplex_iff`, `Geometry.space_upperEnvelopeComplex`
-/

@[expose] public section

namespace Geometry

section Helpers

private lemma extend_sub_weights_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U : Finset E) (t : Finset ↥U) (w : ↥U → ℝ) (hw1 : t.sum w = 0)
    (hw2 : ∑ e ∈ t, w e • (e : E) = 0) :
    ∃ w₀ : E → ℝ, (∑ v ∈ U, w₀ v = 0) ∧ (∑ v ∈ U, w₀ v • v = 0) ∧ (∀ i ∈ t, w i = w₀ i.1) := by
  classical
  let w₀ : E → ℝ := fun v ↦ if hv : v ∈ U then if (⟨v, hv⟩ : ↥U) ∈ t then w ⟨v, hv⟩ else 0 else 0
  have heq : ∀ i ∈ t, w₀ i.1 = w i := fun i hi ↦ by simp [w₀, i.2, hi]
  refine ⟨w₀, ?_, ?_, fun i hi ↦ (heq i hi).symm⟩
  · rw [← Finset.sum_coe_sort U, ← Finset.sum_subset (Finset.subset_univ t)
      fun x _ hx ↦ by simp [w₀, x.2, hx]]; exact (Finset.sum_congr rfl heq).trans hw1
  · rw [← Finset.sum_coe_sort U (fun v ↦ w₀ v • v), ← Finset.sum_subset (Finset.subset_univ t)
      fun x _ hx ↦ by simp [w₀, x.2, hx]]
    exact (Finset.sum_congr rfl fun i hi ↦ by rw [heq i hi]).trans hw2

private lemma exists_weights_of_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Finset E} {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∃ w : E → ℝ, (∀ v, 0 ≤ w v) ∧ (∀ v, w v ≠ 0 → v ∈ s) ∧
      (∑ v ∈ s, w v = 1) ∧ (∑ v ∈ s, w v • v = x) := by
  classical
  rw [Finset.mem_convexHull] at hx; obtain ⟨w₀, hw0, hwsum, rfl⟩ := hx
  refine ⟨fun v ↦ if v ∈ s then w₀ v else 0,
    fun v ↦ by dsimp only; split_ifs with hv; exacts [hw0 v hv, le_refl 0],
    fun v hv ↦ by by_contra h; simp [h] at hv,
    (Finset.sum_congr rfl fun v hv ↦ by simp [hv]).trans hwsum, ?_⟩
  rw [Finset.centerMass_eq_of_sum_1 _ _ hwsum]
  exact Finset.sum_congr rfl fun v hv ↦ by simp [hv]

private lemma mem_convexHull_of_weights {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Finset E} {w : E → ℝ} {x : E} (hw0 : ∀ v ∈ s, 0 ≤ w v)
    (hw1 : ∑ v ∈ s, w v = 1) (hwc : ∑ v ∈ s, w v • v = x) : x ∈ convexHull ℝ (s : Set E) :=
  Finset.mem_convexHull.mpr
    ⟨w, hw0, hw1, by rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]; simp only [id_eq, hwc]⟩

private lemma sum_superset_of_support {E M : Type*} [AddCommMonoid M] {s σ : Finset E}
    (hsσ : s ⊆ σ) {f : E → M} (hf : ∀ v, v ∉ s → f v = 0) :
    ∑ v ∈ σ, f v = ∑ v ∈ s, f v := (Finset.sum_subset hsσ fun v _ hvs ↦ hf v hvs).symm

private lemma linearIndependent_of_affineIndependent_sum_eq_one {d : ℕ}
    {F : Finset (Fin (d + 1) → ℝ)} (hind : AffineIndependent ℝ ((↑) : F → Fin (d + 1) → ℝ))
    (hsum : ∀ v ∈ F, ∑ c : Fin (d + 1), v c = 1) :
    LinearIndependent ℝ ((↑) : F → Fin (d + 1) → ℝ) := by
  rw [Fintype.linearIndependent_iff]; intro w hw
  have hw_sum : ∑ v : F, w v = 0 := by
    have hs := congrArg (fun x : Fin (d + 1) → ℝ ↦ ∑ c, x c) hw
    simp only [Finset.sum_apply, Pi.zero_apply, Finset.sum_const_zero, Pi.smul_apply,
      smul_eq_mul] at hs; rw [Finset.sum_comm] at hs
    simpa [← Finset.mul_sum, hsum _ (Subtype.coe_prop _)] using hs
  exact fun i ↦ hind.eq_zero_of_sum_eq_zero hw_sum hw i (Finset.mem_univ i)

private lemma centroid_eq_sum_inv_card {E : Type*} [AddCommGroup E] [Module ℝ E]
    {τ : Finset E} (hτne : τ.Nonempty) : τ.centroid ℝ id = ∑ v ∈ τ, (τ.card : ℝ)⁻¹ • v := by
  rw [τ.centroid_eq_centerMass hτne id, Finset.centerMass_eq_of_sum_1 _ _
    (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ τ hτne)]
  simp [Finset.centroidWeights_apply]

private lemma filter_pos_weights {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Finset E} {w : E → ℝ} {x : E} (hw0 : ∀ v, 0 ≤ w v) (hsup : ∀ v, w v ≠ 0 → v ∈ s)
    (hsum : ∑ v ∈ s, w v = 1) (hcomb : ∑ v ∈ s, w v • v = x) :
    ∃ ω ⊆ s, (∀ v ∈ ω, 0 < w v) ∧ (∀ v, v ∉ ω → w v = 0) ∧
      (∑ v ∈ ω, w v = 1) ∧ (∑ v ∈ ω, w v • v = x) := by
  classical
  let ω := s.filter fun v ↦ 0 < w v
  have hout : ∀ v, v ∉ ω → w v = 0 := fun v hv ↦ by
    by_cases hvs : v ∈ s
    · exact le_antisymm (not_lt.mp fun h ↦ hv (Finset.mem_filter.mpr ⟨hvs, h⟩)) (hw0 v)
    · by_contra hne; exact hvs (hsup v hne)
  exact ⟨ω, Finset.filter_subset _ _, fun v hv ↦ (Finset.mem_filter.mp hv).2, hout,
    (sum_superset_of_support (Finset.filter_subset _ _) hout).symm.trans hsum,
    (sum_superset_of_support (Finset.filter_subset _ _)
      fun v hv ↦ by rw [hout v hv, zero_smul]).symm.trans hcomb⟩

private lemma eq_weights_of_affineIndep {E : Type*} [AddCommGroup E] [Module ℝ E]
    {σ s₁ s₂ : Finset E} {w₁ w₂ : E → ℝ} {x : E}
    (hind : AffineIndependent ℝ ((↑) : σ → E)) (h1 : s₁ ⊆ σ) (h2 : s₂ ⊆ σ)
    (ho1 : ∀ v, v ∉ s₁ → w₁ v = 0) (ho2 : ∀ v, v ∉ s₂ → w₂ v = 0)
    (hs1 : ∑ v ∈ s₁, w₁ v = 1) (hs2 : ∑ v ∈ s₂, w₂ v = 1)
    (hc1 : ∑ v ∈ s₁, w₁ v • v = x) (hc2 : ∑ v ∈ s₂, w₂ v • v = x) :
    ∀ v ∈ σ, w₁ v = w₂ v :=
  hind.eq_of_sum_eq_sum_subtype
    ((sum_superset_of_support h1 ho1).trans (hs1.trans (hs2.symm.trans
      (sum_superset_of_support h2 ho2).symm)))
    ((sum_superset_of_support h1 fun v hv ↦ by rw [ho1 v hv, zero_smul]).trans (hc1.trans
      (hc2.symm.trans (sum_superset_of_support h2 fun v hv ↦ by rw [ho2 v hv, zero_smul]).symm)))

end Helpers

section UpperEnvelope

/-- Regular upper-envelope triangulation criterion for `(V, h, ℱ)` on $\Delta^d$. -/
def IsUpperEnvelopeData (d : ℕ) (V : Finset (Fin (d + 1) → ℝ))
    (h : (Fin (d + 1) → ℝ) → ℝ) (ℱ : Finset (Finset (Fin (d + 1) → ℝ))) : Prop :=
  (∀ v ∈ V, v ∈ stdSimplex d) ∧
    (∀ c : Fin (d + 1), SimplexTriangulation.simplexVertex d c ∈ V) ∧ ℱ.Nonempty ∧
    (∀ F ∈ ℱ, F ⊆ V ∧ F.card = d + 1 ∧ AffineIndependent ℝ ((↑) : F → Fin (d + 1) → ℝ)) ∧
    (∀ F ∈ ℱ, ∃ L : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ,
      (∀ v ∈ F, L v = h v) ∧ (∀ v ∈ V, v ∉ F → h v < L v)) ∧
    (∀ F ∈ ℱ, ∀ R ⊆ F, R.card = d →
      (¬ ∃ c : Fin (d + 1), ∀ v ∈ R, v c = 0) → ∃ F' ∈ ℱ, F' ≠ F ∧ R ⊆ F')

/-- Definitional equation for `Geometry.IsUpperEnvelopeData`. -/
theorem isUpperEnvelopeData_def (d : ℕ) (V : Finset (Fin (d + 1) → ℝ))
    (h : (Fin (d + 1) → ℝ) → ℝ) (ℱ : Finset (Finset (Fin (d + 1) → ℝ))) :
    IsUpperEnvelopeData d V h ℱ ↔
      (∀ v ∈ V, v ∈ stdSimplex d) ∧
        (∀ c : Fin (d + 1), SimplexTriangulation.simplexVertex d c ∈ V) ∧ ℱ.Nonempty ∧
        (∀ F ∈ ℱ, F ⊆ V ∧ F.card = d + 1 ∧ AffineIndependent ℝ ((↑) : F → Fin (d + 1) → ℝ)) ∧
        (∀ F ∈ ℱ, ∃ L : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ,
          (∀ v ∈ F, L v = h v) ∧ (∀ v ∈ V, v ∉ F → h v < L v)) ∧
        (∀ F ∈ ℱ, ∀ R ⊆ F, R.card = d →
          (¬ ∃ c : Fin (d + 1), ∀ v ∈ R, v c = 0) → ∃ F' ∈ ℱ, F' ≠ F ∧ R ⊆ F') := Iff.rfl

/-- Characterization of `Geometry.IsUpperEnvelopeData`. -/
@[simp, grind =]
theorem isUpperEnvelopeData_iff {d : ℕ} {V : Finset (Fin (d + 1) → ℝ)}
    {h : (Fin (d + 1) → ℝ) → ℝ} {ℱ : Finset (Finset (Fin (d + 1) → ℝ))} :
    IsUpperEnvelopeData d V h ℱ ↔
      (∀ v ∈ V, v ∈ stdSimplex d) ∧
        (∀ c : Fin (d + 1), SimplexTriangulation.simplexVertex d c ∈ V) ∧ ℱ.Nonempty ∧
        (∀ F ∈ ℱ, F ⊆ V ∧ F.card = d + 1 ∧ AffineIndependent ℝ ((↑) : F → Fin (d + 1) → ℝ)) ∧
        (∀ F ∈ ℱ, ∃ L : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ,
          (∀ v ∈ F, L v = h v) ∧ (∀ v ∈ V, v ∉ F → h v < L v)) ∧
        (∀ F ∈ ℱ, ∀ R ⊆ F, R.card = d →
          (¬ ∃ c : Fin (d + 1), ∀ v ∈ R, v c = 0) → ∃ F' ∈ ℱ, F' ≠ F ∧ R ⊆ F') := Iff.rfl

/-- Positive witness for `Geometry.IsUpperEnvelopeData` in dimension $1$. -/
theorem exists_isUpperEnvelopeData_one :
    ∃ (V : Finset (Fin 2 → ℝ)) (h : (Fin 2 → ℝ) → ℝ) (ℱ : Finset (Finset (Fin 2 → ℝ))),
      IsUpperEnvelopeData 1 V h ℱ := by
  classical
  let e₀ := SimplexTriangulation.simplexVertex 1 0
  let e₁ := SimplexTriangulation.simplexVertex 1 1
  let m : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let h : (Fin 2 → ℝ) → ℝ := fun x ↦ if x = m then 1 else 0
  have he0m : e₀ ≠ m := fun h' ↦ by have := congrFun h' 0; simp [e₀, m] at this
  have he1m : e₁ ≠ m := fun h' ↦ by have := congrFun h' 1; simp [e₁, m] at this
  have he01 : e₀ ≠ e₁ := fun h' ↦ by have := congrFun h' 0; simp [e₀, e₁] at this
  have hm_std : m ∈ stdSimplex 1 := mem_stdSimplex_iff.mpr
    ⟨Fin.forall_fin_two.mpr ⟨by norm_num [m], by norm_num [m]⟩, by simp [m]; norm_num⟩
  have hind : ∀ {a : Fin 2 → ℝ}, a = e₀ ∨ a = e₁ →
      AffineIndependent ℝ ((↑) : ({a, m} : Finset (Fin 2 → ℝ)) → Fin 2 → ℝ) := fun ha0 ↦ by
    rw [affineIndependent_iff]; intro t w hw1 hw2 i hi
    obtain ⟨w₀, hw0_s, hw0_c, hw0_eq⟩ := extend_sub_weights_zero _ t w hw1 hw2
    rw [Finset.sum_pair (ha0.elim (· ▸ he0m) (· ▸ he1m))] at hw0_s hw0_c
    have hc : w₀ m = 0 := by
      rcases ha0 with rfl | rfl
      · have := congrFun hw0_c 1; simp [e₀, m] at this; linarith
      · have := congrFun hw0_c 0; simp [e₁, m] at this; linarith
    rw [hw0_eq i hi]; rcases Finset.mem_insert.mp i.2 with hia | him
    · rw [hia]; linarith
    · rw [Finset.mem_singleton.mp him]; exact hc
  refine ⟨{e₀, e₁, m}, h, {{e₀, m}, {e₁, m}}, isUpperEnvelopeData_iff.mpr
    ⟨fun v hv ↦ ?_, fun c ↦ by fin_cases c <;> simp [e₀, e₁], Finset.insert_nonempty _ _,
      fun F hF ↦ ?_, fun F hF ↦ ?_, fun F hF R hRF hR hn0 ↦ ?_⟩⟩
  · rcases Finset.mem_insert.mp hv with rfl | hv
    · exact SimplexTriangulation.simplexVertex_mem_stdSimplex 1 0
    · rcases Finset.mem_insert.mp hv with rfl | hv
      exacts [SimplexTriangulation.simplexVertex_mem_stdSimplex 1 1,
        (Finset.mem_singleton.mp hv) ▸ hm_std]
  · rcases Finset.mem_insert.mp hF with rfl | hF
    · exact ⟨by simp, Finset.card_pair he0m, hind (Or.inl rfl)⟩
    · rw [Finset.mem_singleton.mp hF]; exact ⟨by simp, Finset.card_pair he1m, hind (Or.inr rfl)⟩
  · rcases Finset.mem_insert.mp hF with rfl | hF
    · refine ⟨2 • LinearMap.proj 1, fun v hv ↦ ?_, fun v hv hvn ↦ ?_⟩
      · rcases Finset.mem_insert.mp hv with rfl | hv
        · simp [h, e₀, he0m]
        · rw [Finset.mem_singleton.mp hv]; simp [h, m]
      · rcases Finset.mem_insert.mp hv with rfl | hv
        · exact absurd (Finset.mem_insert_self _ _) hvn
        · rcases Finset.mem_insert.mp hv with rfl | hv
          · simp [h, e₁, he1m]
          · exact absurd (Finset.mem_insert_of_mem hv) hvn
    · rw [Finset.mem_singleton.mp hF]
      refine ⟨2 • LinearMap.proj 0, fun v hv ↦ ?_, fun v hv hvn ↦ ?_⟩
      · rcases Finset.mem_insert.mp hv with rfl | hv
        · simp [h, e₁, he1m]
        · rw [Finset.mem_singleton.mp hv]; simp [h, m]
      · rcases Finset.mem_insert.mp hv with rfl | hv
        · simp [h, e₀, he0m]
        · rcases Finset.mem_insert.mp hv with rfl | hv
          · exact absurd (Finset.mem_insert_self _ _) hvn
          · exact absurd (Finset.mem_insert_of_mem hv) hvn
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hR; have hvF := hRF (Finset.mem_singleton_self v)
    rcases Finset.mem_insert.mp hF with rfl | hF
    · rcases Finset.mem_insert.mp hvF with rfl | hvm
      · exact absurd ⟨1, fun u hu ↦ by rw [Finset.mem_singleton.mp hu]; simp [e₀]⟩ hn0
      · rw [Finset.mem_singleton.mp hvm]; refine ⟨{e₁, m}, Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _), fun heq ↦ ?_, by simp⟩
        have : e₁ ∈ ({e₀, m} : Finset _) := heq ▸ Finset.mem_insert_self _ _
        simp [he01.symm, he1m] at this
    · rw [Finset.mem_singleton.mp hF] at hvF ⊢
      rcases Finset.mem_insert.mp hvF with rfl | hvm
      · exact absurd ⟨0, fun u hu ↦ by rw [Finset.mem_singleton.mp hu]; simp [e₁]⟩ hn0
      · rw [Finset.mem_singleton.mp hvm]; refine ⟨{e₀, m}, Finset.mem_insert_self _ _,
          fun heq ↦ ?_, by simp⟩
        have : e₀ ∈ ({e₁, m} : Finset _) := heq ▸ Finset.mem_insert_self _ _
        simp [he01, he0m] at this

/-- Negative witness showing the ridge-closure hypothesis in `Geometry.IsUpperEnvelopeData` is
essential. -/
theorem exists_not_isUpperEnvelopeData_one :
    ∃ (V : Finset (Fin 2 → ℝ)) (h : (Fin 2 → ℝ) → ℝ) (ℱ : Finset (Finset (Fin 2 → ℝ))),
      ¬ IsUpperEnvelopeData 1 V h ℱ := by
  classical
  let e₀ := SimplexTriangulation.simplexVertex 1 0; let m : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  refine ⟨{e₀, SimplexTriangulation.simplexVertex 1 1, m}, fun _ ↦ 0, {{e₀, m}}, fun hdata ↦ ?_⟩
  obtain ⟨F', hF', hne, -⟩ := hdata.2.2.2.2.2 {e₀, m} (Finset.mem_singleton_self _) {m}
    (Finset.singleton_subset_iff.mpr (by simp)) rfl fun ⟨c, hc⟩ ↦ by
      have hm0 := hc m (Finset.mem_singleton_self m); fin_cases c <;> simp [m] at hm0
  exact hne (Finset.mem_singleton.mp hF')

/-- The geometric simplicial complex generated by the facets `ℱ` satisfying
`IsUpperEnvelopeData d V h ℱ`. -/
def upperEnvelopeComplex {d : ℕ} {V : Finset (Fin (d + 1) → ℝ)}
    {h : (Fin (d + 1) → ℝ) → ℝ} {ℱ : Finset (Finset (Fin (d + 1) → ℝ))}
    (hdata : IsUpperEnvelopeData d V h ℱ) :
    Geometry.SimplicialComplex ℝ (Fin (d + 1) → ℝ) where
  faces := {s : Finset (Fin (d + 1) → ℝ) | s.Nonempty ∧ ∃ F ∈ ℱ, s ⊆ F}
  indep := fun {s} ⟨_, F, hF, hsF⟩ ↦
    (hdata.2.2.2.1 F hF).2.2.mono fun v hv ↦ hsF (Finset.mem_coe.mp hv)
  isRelLowerSet_faces := fun {s} ⟨hsne, F, hF, hsF⟩ ↦
    ⟨hsne, fun _ hts htne ↦ ⟨htne, F, hF, hts.trans hsF⟩⟩
  inter_subset_convexHull := by
    classical
    rintro s₁ s₂ ⟨_, F₁, hF₁, hs₁⟩ ⟨_, F₂, hF₂, hs₂⟩ x ⟨hx1, hx2⟩
    obtain ⟨α, hα0, hα_sup, hα_sum, hα_comb⟩ := exists_weights_of_mem_convexHull hx1
    obtain ⟨β, hβ0, hβ_sup, hβ_sum, hβ_comb⟩ := exists_weights_of_mem_convexHull hx2
    obtain ⟨L₁, hL₁_eq, hL₁_gt⟩ := hdata.2.2.2.2.1 F₁ hF₁
    obtain ⟨L₂, hL₂_eq, hL₂_gt⟩ := hdata.2.2.2.2.1 F₂ hF₂
    have hV₁ := (hdata.2.2.2.1 F₁ hF₁).1; have hV₂ := (hdata.2.2.2.1 F₂ hF₂).1
    have hL₁_ge : ∀ v ∈ V, h v ≤ L₁ v := fun v hvV ↦
      if hvF : v ∈ F₁ then (hL₁_eq v hvF).ge else (hL₁_gt v hvV hvF).le
    have hL₂_ge : ∀ v ∈ V, h v ≤ L₂ v := fun v hvV ↦
      if hvF : v ∈ F₂ then (hL₂_eq v hvF).ge else (hL₂_gt v hvV hvF).le
    have hL₁_x_eq : ∑ v ∈ s₁, α v * h v = L₁ x := by
      rw [← hα_comb, map_sum]; exact Finset.sum_congr rfl fun v hv ↦ by simp [hL₁_eq v (hs₁ hv)]
    have hL₂_x_eq : ∑ v ∈ s₂, β v * h v = L₂ x := by
      rw [← hβ_comb, map_sum]; exact Finset.sum_congr rfl fun v hv ↦ by simp [hL₂_eq v (hs₂ hv)]
    have hL₁_x_le : ∑ v ∈ s₂, β v * h v ≤ L₁ x := by
      rw [← hβ_comb, map_sum]; simp_rw [map_smul, smul_eq_mul]
      exact Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (hL₁_ge v (hV₂ (hs₂ hv))) (hβ0 v)
    have hL₂_x_le : ∑ v ∈ s₁, α v * h v ≤ L₂ x := by
      rw [← hα_comb, map_sum]; simp_rw [map_smul, smul_eq_mul]
      exact Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (hL₂_ge v (hV₁ (hs₁ hv))) (hα0 v)
    have heq_sum : ∑ v ∈ s₁, α v * (L₂ v - h v) = 0 := by
      have hL2 : ∑ v ∈ s₁, α v * L₂ v = L₂ x := by
        rw [← hα_comb, map_sum]; simp_rw [map_smul, smul_eq_mul]
      simpa [Finset.sum_sub_distrib, mul_sub] using (by linarith only [hL₁_x_eq, hL₂_x_eq, hL₁_x_le,
        hL₂_x_le, hL2] : ∑ v ∈ s₁, α v * L₂ v - ∑ v ∈ s₁, α v * h v = 0)
    have hpos_F₂ : ∀ v ∈ s₁, 0 < α v → v ∈ F₂ := fun v hv hvpos ↦ by
      have ht0 := (Finset.sum_eq_zero_iff_of_nonneg fun u hu ↦ mul_nonneg (hα0 u)
        (sub_nonneg.mpr (hL₂_ge u (hV₁ (hs₁ hu))))).mp heq_sum v hv
      have hLv : L₂ v = h v := (mul_eq_zero.mp ht0).elim (fun h0 ↦ absurd h0 (ne_of_gt hvpos))
        sub_eq_zero.mp
      by_contra hvF₂; exact absurd hLv (ne_of_gt (hL₂_gt v (hV₁ (hs₁ hv)) hvF₂))
    obtain ⟨ω₁, hω₁_sub, hω₁_pos, hα_out, hω₁_sum, hω₁_comb⟩ :=
      filter_pos_weights hα0 hα_sup hα_sum hα_comb
    have hω₁_F₂ : ω₁ ⊆ F₂ := fun v hv ↦ hpos_F₂ v (hω₁_sub hv) (hω₁_pos v hv)
    have hα_eq := eq_weights_of_affineIndep (hdata.2.2.2.1 F₂ hF₂).2.2 hω₁_F₂ hs₂ hα_out
      (fun v hv ↦ by by_contra hne; exact hv (hβ_sup v hne)) hω₁_sum hβ_sum hω₁_comb hβ_comb
    rw [← Finset.coe_inter]
    exact convexHull_mono (Finset.coe_subset.mpr fun v hv ↦ Finset.mem_inter.mpr
      ⟨hω₁_sub hv, hβ_sup v (ne_of_gt (by rw [← hα_eq v (hω₁_F₂ hv)]; exact hω₁_pos v hv))⟩)
      (mem_convexHull_of_weights (fun v _ ↦ hα0 v) hω₁_sum hω₁_comb)

/-- Definitional equation for the face set of `Geometry.upperEnvelopeComplex`. -/
theorem upperEnvelopeComplex_faces_def {d : ℕ} {V : Finset (Fin (d + 1) → ℝ)}
    {h : (Fin (d + 1) → ℝ) → ℝ} {ℱ : Finset (Finset (Fin (d + 1) → ℝ))}
    (hdata : IsUpperEnvelopeData d V h ℱ) :
    (upperEnvelopeComplex hdata).faces =
      {s : Finset (Fin (d + 1) → ℝ) | s.Nonempty ∧ ∃ F ∈ ℱ, s ⊆ F} := rfl

/-- Membership characterization for `Geometry.upperEnvelopeComplex`. -/
@[simp, grind =]
theorem mem_upperEnvelopeComplex_iff {d : ℕ} {V : Finset (Fin (d + 1) → ℝ)}
    {h : (Fin (d + 1) → ℝ) → ℝ} {ℱ : Finset (Finset (Fin (d + 1) → ℝ))}
    {hdata : IsUpperEnvelopeData d V h ℱ} {s : Finset (Fin (d + 1) → ℝ)} :
    s ∈ (upperEnvelopeComplex hdata).faces ↔ s.Nonempty ∧ ∃ F ∈ ℱ, s ⊆ F := Iff.rfl

/-- `upperEnvelopeComplex hdata` has finitely many faces. -/
theorem finite_faces_upperEnvelopeComplex {d : ℕ} {V : Finset (Fin (d + 1) → ℝ)}
    {h : (Fin (d + 1) → ℝ) → ℝ} {ℱ : Finset (Finset (Fin (d + 1) → ℝ))}
    (hdata : IsUpperEnvelopeData d V h ℱ) : (upperEnvelopeComplex hdata).faces.Finite :=
  (ℱ.biUnion Finset.powerset).finite_toSet.subset fun _ hs ↦ by
    obtain ⟨-, F, hF, hsF⟩ := mem_upperEnvelopeComplex_iff.mp hs
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨F, hF, Finset.mem_powerset.mpr hsF⟩)

/-- Characterization of $(d + 1)$-element faces of `upperEnvelopeComplex hdata` as `ℱ`. -/
theorem mem_faces_and_card_upperEnvelopeComplex_iff {d : ℕ} {V : Finset (Fin (d + 1) → ℝ)}
    {h : (Fin (d + 1) → ℝ) → ℝ} {ℱ : Finset (Finset (Fin (d + 1) → ℝ))}
    (hdata : IsUpperEnvelopeData d V h ℱ) {s : Finset (Fin (d + 1) → ℝ)} :
    s ∈ (upperEnvelopeComplex hdata).faces ∧ s.card = d + 1 ↔ s ∈ ℱ := by
  refine ⟨fun ⟨hs, hcard⟩ ↦ ?_, fun hs ↦ ?_⟩
  · obtain ⟨-, F, hF, hsF⟩ := mem_upperEnvelopeComplex_iff.mp hs
    have hFcard := (hdata.2.2.2.1 F hF).2.1
    rwa [Finset.eq_of_subset_of_card_le hsF (by omega)]
  · have hscard := (hdata.2.2.2.1 s hs).2.1
    exact ⟨mem_upperEnvelopeComplex_iff.mpr
      ⟨Finset.card_pos.mp (by omega), s, hs, Finset.Subset.rfl⟩, hscard⟩

private lemma exists_ball_pos_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Finite ι] (φ : ι → E →ₗ[ℝ] ℝ)
    {p : E} (hpos : ∀ i, 0 < φ i p) : ∃ ε > 0, ∀ y ∈ Metric.ball p ε, ∀ i, 0 < φ i y := by
  have hopen : IsOpen (⋂ i : ι, {y : E | 0 < φ i y}) := isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const (φ i).continuous_of_finiteDimensional
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hopen p (Set.mem_iInter.mpr hpos)
  exact ⟨ε, hε, fun y hy i ↦ Set.mem_iInter.mp (hsub hy) i⟩

private lemma eventually_pos_on_seg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Finite ι] (φ : ι → E →ₗ[ℝ] ℝ)
    {p q : E} {t₀ : ℝ} (hpos : ∀ i, 0 < φ i ((1 - t₀) • p + t₀ • q)) :
    ∃ δ > 0, ∀ t, |t - t₀| < δ → ∀ i, 0 < φ i ((1 - t) • p + t • q) := by
  have hcont : Continuous fun t : ℝ ↦ (1 - t) • p + t • q :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hopen : IsOpen (⋂ i : ι, {y : E | 0 < φ i y}) := isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const (φ i).continuous_of_finiteDimensional
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp
    (hcont.continuousAt (x := t₀) |>.preimage_mem_nhds (hopen.mem_nhds (Set.mem_iInter.mpr hpos)))
  exact ⟨δ, hδ, fun t ht i ↦ Set.mem_iInter.mp (hsub (by simpa [Real.dist_eq] using ht)) i⟩

private lemma avoid_finite_affineSubspaces {d : ℕ}
    (ℒ : Finset (AffineSubspace ℝ (Fin (d + 1) → ℝ)))
    (hproper : ∀ S ∈ ℒ, ∃ y : Fin (d + 1) → ℝ, (∑ c, y c = 1) ∧ y ∉ S)
    {p : Fin (d + 1) → ℝ} (hp_sum : ∑ c, p c = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ p' ∈ Metric.ball p ε, (∑ c, p' c = 1) ∧ ∀ S ∈ ℒ, p' ∉ S := by
  classical
  induction ℒ using Finset.induction with
  | empty => exact ⟨p, Metric.mem_ball_self hε, hp_sum, fun _ h ↦ by simp at h⟩
  | @insert S ℒ _ ih =>
    obtain ⟨p₀, hp₀_ball, hp₀_sum, hp₀_av⟩ :=
      ih fun S' hS' ↦ hproper S' (Finset.mem_insert_of_mem hS')
    by_cases hp₀S : p₀ ∈ S
    · obtain ⟨y, hy_sum, hyS⟩ := hproper S (Finset.mem_insert_self _ _)
      let f : ℝ → Fin (d + 1) → ℝ := fun t ↦ (1 - t) • p₀ + t • y
      have hf_cont : Continuous f := ((continuous_const.sub continuous_id).smul
        continuous_const).add (continuous_id.smul continuous_const)
      obtain ⟨δ, hδpos, hδball⟩ := Metric.mem_nhds_iff.mp
        (hf_cont.continuousAt (x := 0) |>.preimage_mem_nhds
          (by simpa [f] using Metric.isOpen_ball.mem_nhds hp₀_ball))
      have hfin : {t ∈ Set.Ioo (0 : ℝ) (min δ 1) | ∃ S' ∈ insert S ℒ, f t ∈ S'}.Finite := by
        refine ((insert S ℒ).finite_toSet.biUnion (t := fun S' ↦
          {t ∈ Set.Ioo (0 : ℝ) (min δ 1) | f t ∈ S'}) fun S' hS' ↦ ?_).subset
          fun t ⟨ht, S', hS', hft⟩ ↦ Set.mem_biUnion hS' ⟨ht, hft⟩
        by_cases hS'eq : S' = S
        · subst hS'eq; refine Set.Finite.subset Set.finite_empty fun t ⟨⟨ht0, _⟩, hft⟩ ↦ ?_
          have h1 : f t -ᵥ p₀ = t • (y -ᵥ p₀) := by ext c; simp [f]; ring
          have hdir := S'.direction.smul_mem t⁻¹ (h1 ▸ AffineSubspace.vsub_mem_direction hft hp₀S)
          rw [smul_smul, inv_mul_cancel₀ (ne_of_gt ht0), one_smul] at hdir
          exact hyS (by simpa using S'.vadd_mem_of_mem_direction hdir hp₀S)
        · have hp₀_not : p₀ ∉ S' := hp₀_av S' ((Finset.mem_insert.mp hS').resolve_left hS'eq)
          refine Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ ↦ ?_; by_contra hne
          have h1 : f t₁ -ᵥ f t₂ = (t₁ - t₂) • (y -ᵥ p₀) := by ext c; simp [f]; ring
          have hdiff := S'.direction.smul_mem (t₁ - t₂)⁻¹
            (h1 ▸ AffineSubspace.vsub_mem_direction ht₁.2 ht₂.2)
          rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at hdiff
          have hlin : (-t₁) • (y -ᵥ p₀) +ᵥ f t₁ = p₀ := by ext c; simp [f]; ring
          exact hp₀_not (hlin ▸ S'.vadd_mem_of_mem_direction
            (S'.direction.smul_mem (-t₁) hdiff) ht₁.2)
      obtain ⟨t, ht_mem, ht_good⟩ :=
        ((Set.Ioo_infinite (lt_min hδpos zero_lt_one)).sdiff hfin).nonempty
      refine ⟨f t, hδball (by
          simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_mem.1]
          exact lt_of_lt_of_le ht_mem.2 (min_le_left _ _)),
        by simp [f, Finset.sum_add_distrib, ← Finset.mul_sum, hp₀_sum, hy_sum],
        fun S' hS' hft ↦ ht_good ⟨ht_mem, S', hS', hft⟩⟩
    · exact ⟨p₀, hp₀_ball, hp₀_sum, fun S' hS' ↦ (Finset.mem_insert.mp hS').elim
        (· ▸ hp₀S) (hp₀_av S')⟩

private noncomputable def ueBasis {n : ℕ} {V : Finset (Fin (n + 2) → ℝ)}
    {h : (Fin (n + 2) → ℝ) → ℝ} {ℱ : Finset (Finset (Fin (n + 2) → ℝ))}
    (hdata : IsUpperEnvelopeData (n + 1) V h ℱ) {F : Finset (Fin (n + 2) → ℝ)} (hF : F ∈ ℱ) :
    Module.Basis F ℝ (Fin (n + 2) → ℝ) :=
  finsetBasisOfLinearIndependentOfCardEqFinrank
    (Finset.card_pos.mp (by rw [(hdata.2.2.2.1 F hF).2.1]; omega))
    (linearIndependent_of_affineIndependent_sum_eq_one (hdata.2.2.2.1 F hF).2.2
      fun v hv ↦ (mem_stdSimplex_iff.mp (hdata.1 v ((hdata.2.2.2.1 F hF).1 hv))).2)
    (by rw [(hdata.2.2.2.1 F hF).2.1, Module.finrank_fin_fun])

private noncomputable def ueCoord {n : ℕ} {V : Finset (Fin (n + 2) → ℝ)}
    {h : (Fin (n + 2) → ℝ) → ℝ} {ℱ : Finset (Finset (Fin (n + 2) → ℝ))}
    (hdata : IsUpperEnvelopeData (n + 1) V h ℱ) {F : Finset (Fin (n + 2) → ℝ)} (hF : F ∈ ℱ)
    (u : Fin (n + 2) → ℝ) : (Fin (n + 2) → ℝ) →ₗ[ℝ] ℝ := by
  classical
  exact if hu : u ∈ F then (ueBasis hdata hF).coord ⟨u, hu⟩ else 0

private lemma ueBasis_coe {n : ℕ} {V : Finset (Fin (n + 2) → ℝ)} {h : (Fin (n + 2) → ℝ) → ℝ}
    {ℱ : Finset (Finset (Fin (n + 2) → ℝ))} (hdata : IsUpperEnvelopeData (n + 1) V h ℱ)
    {F : Finset (Fin (n + 2) → ℝ)} (hF : F ∈ ℱ) (i : F) : ueBasis hdata hF i = i.1 := by
  dsimp [ueBasis]; simp [coe_finsetBasisOfLinearIndependentOfCardEqFinrank]

private lemma ueCoord_repr {n : ℕ} {V : Finset (Fin (n + 2) → ℝ)} {h : (Fin (n + 2) → ℝ) → ℝ}
    {ℱ : Finset (Finset (Fin (n + 2) → ℝ))} (hdata : IsUpperEnvelopeData (n + 1) V h ℱ)
    {F : Finset (Fin (n + 2) → ℝ)} (hF : F ∈ ℱ) (y : Fin (n + 2) → ℝ) :
    ∑ u ∈ F, ueCoord hdata hF u y • u = y := by
  classical
  have hrep := (ueBasis hdata hF).sum_repr y
  rw [← Finset.sum_coe_sort F (fun u ↦ ueCoord hdata hF u y • u)]
  simpa [ueCoord, ueBasis_coe hdata hF, Module.Basis.coord_apply] using hrep

private lemma ueCoord_sum {n : ℕ} {V : Finset (Fin (n + 2) → ℝ)} {h : (Fin (n + 2) → ℝ) → ℝ}
    {ℱ : Finset (Finset (Fin (n + 2) → ℝ))} (hdata : IsUpperEnvelopeData (n + 1) V h ℱ)
    {F : Finset (Fin (n + 2) → ℝ)} (hF : F ∈ ℱ) {y : Fin (n + 2) → ℝ} (hy : ∑ c, y c = 1) :
    ∑ u ∈ F, ueCoord hdata hF u y = 1 := by
  have hs := congrArg (fun z : Fin (n + 2) → ℝ ↦ ∑ c, z c) (ueCoord_repr hdata hF y)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hs
  rw [Finset.sum_comm] at hs; simp_rw [← Finset.mul_sum] at hs
  have h1 : ∀ u ∈ F, ∑ c : Fin (n + 2), u c = 1 := fun u hu ↦
    (mem_stdSimplex_iff.mp (hdata.1 u ((hdata.2.2.2.1 F hF).1 hu))).2
  rw [Finset.sum_congr rfl fun u hu ↦ by rw [h1 u hu, mul_one]] at hs; exact hs.trans hy

private lemma ueCoord_nonneg_mem {n : ℕ} {V : Finset (Fin (n + 2) → ℝ)} {h : (Fin (n + 2) → ℝ) → ℝ}
    {ℱ : Finset (Finset (Fin (n + 2) → ℝ))} (hdata : IsUpperEnvelopeData (n + 1) V h ℱ)
    {F : Finset (Fin (n + 2) → ℝ)} (hF : F ∈ ℱ) (y : Fin (n + 2) → ℝ) (hys : ∑ c, y c = 1)
    (hpos : ∀ u ∈ F, 0 ≤ ueCoord hdata hF u y) : y ∈ convexHull ℝ (F : Set (Fin (n + 2) → ℝ)) :=
  mem_convexHull_of_weights hpos (ueCoord_sum hdata hF hys) (ueCoord_repr hdata hF y)

private lemma ueCoord_unique {n : ℕ} {V : Finset (Fin (n + 2) → ℝ)} {h : (Fin (n + 2) → ℝ) → ℝ}
    {ℱ : Finset (Finset (Fin (n + 2) → ℝ))} (hdata : IsUpperEnvelopeData (n + 1) V h ℱ)
    {F : Finset (Fin (n + 2) → ℝ)} (hF : F ∈ ℱ) (w : (Fin (n + 2) → ℝ) → ℝ)
    (y : Fin (n + 2) → ℝ) (hcomb : ∑ u ∈ F, w u • u = y) (u : Fin (n + 2) → ℝ) (hu : u ∈ F) :
    ueCoord hdata hF u y = w u := by
  have hzero : ∑ v : F, (ueCoord hdata hF v.1 y - w v.1) • (ueBasis hdata hF v) = 0 := by
    simp_rw [ueBasis_coe hdata hF, sub_smul, Finset.sum_sub_distrib]
    rw [Finset.sum_coe_sort F (fun v ↦ ueCoord hdata hF v y • v),
      Finset.sum_coe_sort F (fun v ↦ w v • v), ueCoord_repr hdata hF y, hcomb, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp (ueBasis hdata hF).linearIndependent _
    hzero ⟨u, hu⟩)

private lemma ueAvoidDir {n : ℕ} (q : Fin (n + 2) → ℝ) (hq_sum : ∑ c, q c = 1)
    (τ : Finset (Fin (n + 2) → ℝ)) (hτcard : τ.card ≤ n) :
    ∃ y : Fin (n + 2) → ℝ,
      (∑ c, y c = 1) ∧ y ∉ affineSpan ℝ (insert q (τ : Set (Fin (n + 2) → ℝ))) := by
  let sumLin : (Fin (n + 2) → ℝ) →ₗ[ℝ] ℝ := ∑ i : Fin (n + 2), LinearMap.proj i
  have hrange : LinearMap.range sumLin = ⊤ := eq_top_iff.mpr fun r _ ↦
    ⟨fun _ ↦ r / ((n : ℝ) + 2),
      by simp [sumLin, mul_div_cancel₀ r (by positivity : ((n : ℝ) + 2) ≠ 0)]⟩
  have hrank := LinearMap.finrank_range_add_finrank_ker sumLin
  rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_self] at hrank
  let W := Submodule.span ℝ ((τ.image (fun v ↦ v - q) : Finset _) : Set (Fin (n + 2) → ℝ))
  have hW_fin : Module.finrank ℝ W ≤ n :=
    (by simpa using finrank_span_le_card ((τ.image (fun v ↦ v - q) : Finset _) :
      Set (Fin (n + 2) → ℝ)) : Module.finrank ℝ W ≤ (τ.image fun v ↦ v - q).card).trans
      (Finset.card_image_le.trans hτcard)
  obtain ⟨v, hv_ker, hv_W⟩ := IsConcreteLE.not_le_iff_exists.mp
    (show ¬ LinearMap.ker sumLin ≤ W from fun hle ↦ by have := Submodule.finrank_mono hle; omega)
  refine ⟨q + v, ?_, fun hmem ↦ hv_W ?_⟩
  · have hv0 : ∑ c, v c = 0 := by simpa [sumLin] using hv_ker
    simp [Finset.sum_add_distrib, hq_sum, hv0]
  · have hdir : v ∈ (affineSpan ℝ (insert q (τ : Set (Fin (n + 2) → ℝ)))).direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hmem
        (subset_affineSpan ℝ _ (Set.mem_insert _ _))
    rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert q _)] at hdir
    exact (Submodule.span_le.mpr (by
      rintro _ ⟨z, rfl | hz, rfl⟩
      · dsimp only; rw [vsub_self]; exact W.zero_mem
      · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hz)))) hdir

private lemma ueFlipNeg {n : ℕ} {V : Finset (Fin (n + 2) → ℝ)} {h : (Fin (n + 2) → ℝ) → ℝ}
    {ℱ : Finset (Finset (Fin (n + 2) → ℝ))} (hdata : IsUpperEnvelopeData (n + 1) V h ℱ)
    {F F' R : Finset (Fin (n + 2) → ℝ)} (hF : F ∈ ℱ) (hF' : F' ∈ ℱ) (hF'ne : F' ≠ F)
    (hRF : R ⊆ F) (hRF' : R ⊆ F') (hR_ne : R.Nonempty) {w w' : Fin (n + 2) → ℝ}
    (hwF : w ∈ F) (hwR : w ∉ R) (hw'F' : w' ∈ F') (hw'R : w' ∉ R)
    (hF_er : F.erase w = R) (hF'_er : F'.erase w' = R) :
    (∀ u ∈ R, ueCoord hdata hF w u = 0) ∧ ueCoord hdata hF w w' < 0 := by
  classical
  have hF_ins : F = insert w R := by rw [← hF_er, Finset.insert_erase hwF]
  have hF'_ins : F' = insert w' R := by rw [← hF'_er, Finset.insert_erase hw'F']
  have hw_not_F' : w ∉ F' := fun hm ↦ by
    have hww' : w = w' := (Finset.mem_insert.mp (hF'_ins ▸ hm)).resolve_right hwR
    exact hF'ne (by rw [hF'_ins, hF_ins, hww'])
  have hφ_R : ∀ u ∈ R, ueCoord hdata hF w u = 0 := fun u huR ↦ by
    rw [ueCoord_unique hdata hF _ u
      (by simp [hRF huR] : ∑ v ∈ F, (if v = u then (1 : ℝ) else 0) • v = u) w hwF]
    simp [show w ≠ u from fun h' ↦ hwR (h' ▸ huR)]
  refine ⟨hφ_R, lt_of_le_of_ne (le_of_not_gt fun hpos ↦ ?_) fun h0 ↦ ?_⟩
  · let pR := R.centroid ℝ id
    have hcF_pR : ∀ u ∈ F, ueCoord hdata hF u pR = if u ∈ R then (R.card : ℝ)⁻¹ else 0 :=
      fun u hu ↦ ueCoord_unique hdata hF (fun v ↦ if v ∈ R then (R.card : ℝ)⁻¹ else 0) pR (by
        rw [← Finset.sum_subset hRF fun v _ hvR ↦ by simp [hvR]]
        have hsum_R : ∑ v ∈ R, (if v ∈ R then (R.card : ℝ)⁻¹ else 0) • v =
            ∑ v ∈ R, (R.card : ℝ)⁻¹ • v := Finset.sum_congr rfl fun v hvR ↦ by simp [hvR]
        rw [hsum_R, ← centroid_eq_sum_inv_card hR_ne]) u hu
    obtain ⟨δ, hδpos, hδ_R⟩ := eventually_pos_on_seg (fun u : R ↦ ueCoord hdata hF u.1) (p := pR)
      (q := w') (t₀ := 0) fun u ↦ by
      simp only [sub_zero, one_smul, zero_smul, add_zero, hcF_pR u.1 (hRF u.2), u.2, ↓reduceIte]
      exact inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hR_ne))
    let s := min (δ / 2) (1 / 2); have hs_pos : 0 < s := lt_min (half_pos hδpos) (by norm_num)
    let y := (1 - s) • pR + s • w'
    have hpR_std : pR ∈ stdSimplex (n + 1) := convexHull_min
      (fun v hv ↦ hdata.1 v ((hdata.2.2.2.1 F hF).1 (hRF hv)))
      (convex_stdSimplex _) (R.centroid_mem_convexHull hR_ne)
    have hy_sum : ∑ c, y c = 1 := by
      simp [y, Finset.sum_add_distrib, ← Finset.mul_sum, (mem_stdSimplex_iff.mp hpR_std).2,
        (mem_stdSimplex_iff.mp (hdata.1 w' ((hdata.2.2.2.1 F' hF').1 hw'F'))).2]
    have hy_F' : y ∈ convexHull ℝ (F' : Set (Fin (n + 2) → ℝ)) := (convex_convexHull ℝ _)
      (convexHull_mono (Finset.coe_subset.mpr hRF') (R.centroid_mem_convexHull hR_ne))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw'F'))
      (by linarith only [min_le_right (δ / 2) (1 / 2)]) (le_of_lt hs_pos) (by ring)
    have hy_R := hδ_R s (by
      rw [sub_zero, abs_of_pos hs_pos]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδpos))
    have hpR0 : ueCoord hdata hF w pR = 0 := by simp only [hcF_pR w hwF, hwR, ↓reduceIte]
    have hy_F : y ∈ convexHull ℝ (F : Set (Fin (n + 2) → ℝ)) :=
      ueCoord_nonneg_mem hdata hF y hy_sum fun u hu ↦ by
        rcases Finset.mem_insert.mp (hF_ins ▸ hu) with huw | huR
        · rw [huw]; simp only [y, map_add, LinearMap.map_smul_of_tower, smul_eq_mul, hpR0,
            mul_zero, zero_add]; exact mul_nonneg (le_of_lt hs_pos) (le_of_lt hpos)
        · exact le_of_lt (hy_R ⟨u, huR⟩)
    have hinter := (upperEnvelopeComplex hdata).inter_subset_convexHull
      (mem_upperEnvelopeComplex_iff.mpr ⟨Finset.card_pos.mp
        (by rw [(hdata.2.2.2.1 F hF).2.1]; omega), F, hF, Finset.Subset.rfl⟩)
      (mem_upperEnvelopeComplex_iff.mpr ⟨Finset.card_pos.mp
        (by rw [(hdata.2.2.2.1 F' hF').2.1]; omega), F', hF', Finset.Subset.rfl⟩) ⟨hy_F, hy_F'⟩
    rw [← Finset.coe_inter] at hinter
    have hFF' : F ∩ F' = R := by
      ext u; simp only [Finset.mem_inter, hF_ins]
      refine ⟨fun ⟨huF, hmem⟩ ↦ ?_, fun hu ↦ ⟨Finset.mem_insert_of_mem hu, hRF' hu⟩⟩
      rcases Finset.mem_insert.mp huF with rfl | huR
      exacts [absurd hmem hw_not_F', huR]
    have hφ_z : ueCoord hdata hF w y = 0 := by
      obtain ⟨α, -, -, -, hα_comb⟩ := exists_weights_of_mem_convexHull (hFF' ▸ hinter)
      rw [← hα_comb, map_sum]; exact Finset.sum_eq_zero fun u hu ↦ by
        rw [LinearMap.map_smul_of_tower, hφ_R u hu, smul_zero]
    have hφ_pos : 0 < ueCoord hdata hF w y := by
      simp only [y, map_add, LinearMap.map_smul_of_tower, smul_eq_mul, hpR0, mul_zero, zero_add]
      exact mul_pos hs_pos hpos
    linarith only [hφ_z, hφ_pos]
  · have hw'_eq : ∑ u ∈ R, ueCoord hdata hF u w' • u = w' := by
      have hr := ueCoord_repr hdata hF w'
      rw [← Finset.add_sum_erase F _ hwF, hF_er] at hr; simpa [h0] using hr
    let α₀ : (Fin (n + 2) → ℝ) → ℝ := fun u ↦ if u = w' then -1 else ueCoord hdata hF u w'
    have hsum_fin : ∑ u ∈ F', α₀ u • u = 0 := by
      have hsum_R : ∑ u ∈ R, α₀ u • u = ∑ u ∈ R, ueCoord hdata hF u w' • u :=
        Finset.sum_congr rfl fun u hu ↦ by simp [α₀, show u ≠ w' from fun h' ↦ hw'R (h' ▸ hu)]
      rw [← Finset.add_sum_erase F' _ hw'F', hF'_er, hsum_R, hw'_eq]; simp [α₀]
    have hzero_sub : ∑ u : F', α₀ u.1 • ueBasis hdata hF' u = 0 := by
      simp_rw [ueBasis_coe hdata hF']; rwa [Finset.sum_coe_sort F' (fun u ↦ α₀ u • u)]
    have hzero := Fintype.linearIndependent_iff.mp (ueBasis hdata hF').linearIndependent
      (fun u : F' ↦ α₀ u.1) hzero_sub ⟨w', hw'F'⟩
    simp [α₀] at hzero

/-- The geometric realization of `upperEnvelopeComplex hdata` equals `stdSimplex d`. -/
theorem space_upperEnvelopeComplex {d : ℕ} {V : Finset (Fin (d + 1) → ℝ)}
    {h : (Fin (d + 1) → ℝ) → ℝ} {ℱ : Finset (Finset (Fin (d + 1) → ℝ))}
    (hdata : IsUpperEnvelopeData d V h ℱ) : (upperEnvelopeComplex hdata).space = stdSimplex d := by
  classical
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun s hs ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨-, F, hF, hsF⟩ := mem_upperEnvelopeComplex_iff.mp hs
    exact convexHull_min (fun v hv ↦ hdata.1 v ((hdata.2.2.2.1 F hF).1 (hsF hv)))
      (convex_stdSimplex d)
  · cases d with
    | zero =>
      obtain ⟨F₀, hF₀⟩ := hdata.2.2.1; obtain ⟨hF₀V, hF₀card, -⟩ := hdata.2.2.2.1 F₀ hF₀
      have hF₀eq : F₀ = {SimplexTriangulation.simplexVertex 0 0} := by
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hF₀card
        rw [SimplexTriangulation.eq_simplexVertex_zero_of_mem_stdSimplex_zero
          (hdata.1 v (hF₀V (Finset.mem_singleton_self v)))]
      rw [Geometry.SimplicialComplex.mem_space_iff]
      refine ⟨F₀, mem_upperEnvelopeComplex_iff.mpr
        ⟨Finset.card_pos.mp (by omega), F₀, hF₀, Finset.Subset.rfl⟩, ?_⟩
      rw [hF₀eq, SimplexTriangulation.eq_simplexVertex_zero_of_mem_stdSimplex_zero hx]
      exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_singleton_self _))
    | succ n =>
      let U := (upperEnvelopeComplex hdata).space
      have hU_eq : U = ⋃ F ∈ ℱ, convexHull ℝ (F : Set (Fin (n + 2) → ℝ)) :=
        Set.Subset.antisymm (Set.iUnion₂_subset fun s hs ↦ by
          obtain ⟨-, F, hF, hsF⟩ := mem_upperEnvelopeComplex_iff.mp hs
          exact (convexHull_mono (Finset.coe_subset.mpr hsF)).trans
            fun _ hy ↦ Set.mem_biUnion hF hy)
          (Set.iUnion₂_subset fun F hF ↦ (upperEnvelopeComplex hdata).convexHull_subset_space
            (mem_upperEnvelopeComplex_iff.mpr ⟨Finset.card_pos.mp
              (by rw [(hdata.2.2.2.1 F hF).2.1]; omega), F, hF, Finset.Subset.rfl⟩))
      have hU_closed : IsClosed U := hU_eq ▸ ℱ.finite_toSet.isClosed_biUnion fun F _ ↦
        (F.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
      by_contra hxU; obtain ⟨F₀, hF₀⟩ := hdata.2.2.1
      have hF₀ne : F₀.Nonempty := Finset.card_pos.mp (by rw [(hdata.2.2.2.1 F₀ hF₀).2.1]; omega)
      let p := F₀.centroid ℝ id
      have hp_std : p ∈ stdSimplex (n + 1) := convexHull_min
        (fun v hv ↦ hdata.1 v ((hdata.2.2.2.1 F₀ hF₀).1 hv))
        (convex_stdSimplex _) (F₀.centroid_mem_convexHull hF₀ne)
      have hp_int : ∀ c : Fin (n + 2), 0 < p c := fun c ↦ by
        refine lt_of_le_of_ne ((mem_stdSimplex_iff.mp hp_std).1 c) fun h0 ↦ ?_
        have hc_sum : ∑ v ∈ F₀, (F₀.card : ℝ)⁻¹ * v c = 0 := by
          have := congrFun (centroid_eq_sum_inv_card hF₀ne) c
          simpa [p, Finset.sum_apply, smul_eq_mul] using this.symm.trans h0.symm
        have hpos_c : (0 : ℝ) < (F₀.card : ℝ)⁻¹ :=
          inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hF₀ne))
        have hall0 : ∀ v ∈ F₀, v c = 0 := fun v hv ↦
          (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun u hu ↦
            mul_nonneg (le_of_lt hpos_c) ((mem_stdSimplex_iff.mp
              (hdata.1 u ((hdata.2.2.2.1 F₀ hF₀).1 hu))).1 c)).mp hc_sum v hv)).resolve_left
            (ne_of_gt hpos_c)
        have h1 := congrFun
          ((ueBasis hdata hF₀).sum_repr (SimplexTriangulation.simplexVertex _ c)) c
        simp only [ueBasis_coe hdata hF₀, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          SimplexTriangulation.simplexVertex_apply, ↓reduceIte] at h1
        have h0' : ∑ u : F₀, ((ueBasis hdata hF₀).repr (SimplexTriangulation.simplexVertex _ c) u) *
            (u : Fin (n + 2) → ℝ) c = 0 :=
          Finset.sum_eq_zero fun u _ ↦ by rw [hall0 u.1 u.2, mul_zero]
        linarith only [h1, h0']
      have hp_coord : ∀ u : F₀, 0 < ueCoord hdata hF₀ u.1 p := fun u ↦ by
        rw [ueCoord_unique hdata hF₀ (fun _ ↦ (F₀.card : ℝ)⁻¹) p
          (centroid_eq_sum_inv_card hF₀ne).symm u.1 u.2]
        exact inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hF₀ne))
      obtain ⟨ε, hεpos, hε_open⟩ := exists_ball_pos_linear
        (Sum.elim (fun u : F₀ ↦ ueCoord hdata hF₀ u.1) LinearMap.proj)
        (fun | Sum.inl u => hp_coord u | Sum.inr c => hp_int c)
      have hq_ex : ∃ q ∈ stdSimplex (n + 1), (∀ c, 0 < q c) ∧ q ∉ U := by
        let g : ℝ → Fin (n + 2) → ℝ := fun t ↦ (1 - t) • x + t • p
        have hg_cont : Continuous g := ((continuous_const.sub continuous_id).smul
          continuous_const).add (continuous_id.smul continuous_const)
        obtain ⟨δ, hδpos, hδ_not⟩ := Metric.mem_nhds_iff.mp
          (hg_cont.continuousAt (x := 0) |>.preimage_mem_nhds
            (by simpa [g] using hU_closed.isOpen_compl.mem_nhds hxU))
        let t := min (δ / 2) (1 / 2)
        have ht0 : 0 < t := lt_min (half_pos hδpos) (by norm_num)
        have ht1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
        refine ⟨g t,
          (convex_stdSimplex _) hx hp_std (by linarith only [ht1]) (le_of_lt ht0) (by ring),
          fun c ↦ add_pos_of_nonneg_of_pos
            (mul_nonneg (by linarith only [ht1]) ((mem_stdSimplex_iff.mp hx).1 c))
            (mul_pos ht0 (hp_int c)),
          hδ_not (by simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
                     exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδpos))⟩
      obtain ⟨q, hq_std, hq_int, hqU⟩ := hq_ex
      let badFaces := (ℱ.biUnion Finset.powerset).filter fun τ ↦ τ.Nonempty ∧ τ.card ≤ n
      let ℒ := badFaces.image fun (τ : Finset (Fin (n + 2) → ℝ)) ↦
        affineSpan ℝ (insert q (τ : Set (Fin (n + 2) → ℝ)))
      obtain ⟨p', hp'_ball, hp'_sum, hp'_av⟩ := avoid_finite_affineSubspaces ℒ
        (fun S hS ↦ by
          obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hS
          exact ueAvoidDir q (mem_stdSimplex_iff.mp hq_std).2 τ (Finset.mem_filter.mp hτ).2.2)
        (mem_stdSimplex_iff.mp hp_std).2 hεpos
      have hp'_U : p' ∈ U := hU_eq ▸ Set.mem_biUnion hF₀
        (ueCoord_nonneg_mem hdata hF₀ p' hp'_sum fun u hu ↦
          le_of_lt (hε_open p' hp'_ball (Sum.inl ⟨u, hu⟩)))
      let seg : ℝ → Fin (n + 2) → ℝ := fun t ↦ (1 - t) • p' + t • q
      have hseg_cont : Continuous seg := ((continuous_const.sub continuous_id).smul
        continuous_const).add (continuous_id.smul continuous_const)
      have hseg_sum : ∀ t, ∑ c, seg t c = 1 := fun t ↦ by
        simp [seg, Finset.sum_add_distrib, ← Finset.mul_sum, hp'_sum,
          (mem_stdSimplex_iff.mp hq_std).2]
      let Tset : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | seg t ∈ U}
      have hT_closed : IsClosed Tset := isClosed_Icc.inter (hU_closed.preimage hseg_cont)
      have htStar_mem : sSup Tset ∈ Tset := hT_closed.csSup_mem
        ⟨0, Set.left_mem_Icc.mpr zero_le_one, by simpa [seg] using hp'_U⟩
        ⟨1, fun _ (ht : _ ∈ Tset) ↦ ht.1.2⟩
      let tStar := sSup Tset
      have htStar_lt : tStar < 1 := lt_of_le_of_ne htStar_mem.1.2 fun h1 ↦ by
        have h2 : seg tStar ∈ U := htStar_mem.2
        exact hqU (by simpa [seg, h1] using h2)
      let z := seg tStar
      have hz_int : ∀ c, 0 < z c := fun c ↦ add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr htStar_lt) (hε_open p' hp'_ball (Sum.inr c)))
        (mul_nonneg htStar_mem.1.1 (le_of_lt (hq_int c)))
      obtain ⟨F, hF, hzF⟩ := Set.mem_iUnion₂.mp (hU_eq ▸ htStar_mem.2)
      have hF_nn : ∀ u ∈ F, 0 ≤ ueCoord hdata hF u z := fun u hu ↦ by
        obtain ⟨α, hα0, -, -, hα_comb⟩ := exists_weights_of_mem_convexHull hzF
        rw [ueCoord_unique hdata hF α z hα_comb u hu]; exact hα0 u
      let R := F.filter fun v ↦ 0 < ueCoord hdata hF v z
      have hRF : R ⊆ F := Finset.filter_subset _ _
      have h_outR : ∀ v ∈ F, v ∉ R → ueCoord hdata hF v z = 0 := fun v hvF hvR ↦ le_antisymm
        (not_lt.mp fun hlt ↦ hvR (Finset.mem_filter.mpr ⟨hvF, hlt⟩)) (hF_nn v hvF)
      have hz_R_comb : ∑ v ∈ R, ueCoord hdata hF v z • v = z := by
        have hr := ueCoord_repr hdata hF z
        rwa [← Finset.sum_subset hRF fun v hvF hvR ↦ by rw [h_outR v hvF hvR, zero_smul]] at hr
      have hzR : z ∈ convexHull ℝ (R : Set (Fin (n + 2) → ℝ)) := by
        have hsum_R : ∑ v ∈ R, ueCoord hdata hF v z = 1 := by
          have hr := ueCoord_sum hdata hF (hseg_sum tStar)
          rwa [← Finset.sum_subset hRF fun v hvF hvR ↦ h_outR v hvF hvR] at hr
        exact mem_convexHull_of_weights (fun v hv ↦ le_of_lt (Finset.mem_filter.mp hv).2)
          hsum_R hz_R_comb
      have hR_ne : R.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        simp [hemp, convexHull_empty] at hzR
      have hR_not_lt : ¬ R.card ≤ n := fun hle ↦ by
        have hz_aff : z ∈ affineSpan ℝ (insert q (R : Set (Fin (n + 2) → ℝ))) :=
          (affineSpan_mono ℝ (Set.subset_insert _ _))
            (convexHull_subset_affineSpan (𝕜 := ℝ) (R : Set (Fin (n + 2) → ℝ)) hzR)
        have hq_aff :=
          subset_affineSpan ℝ (insert q (R : Set (Fin (n + 2) → ℝ))) (Set.mem_insert _ _)
        have h1t : (1 - tStar) ≠ 0 := sub_ne_zero.mpr (ne_of_gt htStar_lt)
        have hp'_eq : (1 - tStar)⁻¹ • (z -ᵥ q) +ᵥ q = p' := by
          simp only [z, seg, vsub_eq_sub, vadd_eq_add]; ext c; simp; field_simp [h1t]; ring
        exact hp'_av _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨F, hF, Finset.mem_powerset.mpr hRF⟩, hR_ne, hle⟩))
          (hp'_eq ▸ AffineSubspace.vadd_mem_of_mem_direction
            (Submodule.smul_mem _ (1 - tStar)⁻¹ (AffineSubspace.vsub_mem_direction hz_aff hq_aff))
            hq_aff)
      have hR_not_all : ¬ R.card = n + 2 := fun hcard ↦ by
        have hRF_eq := Finset.eq_of_subset_of_card_le hRF (by rw [(hdata.2.2.2.1 F hF).2.1, hcard])
        obtain ⟨δ, hδpos, hδU⟩ := eventually_pos_on_seg (fun u : F ↦ ueCoord hdata hF u.1)
          (p := p') (q := q) (t₀ := tStar) fun u ↦ by
            have huR : u.1 ∈ R := hRF_eq.symm ▸ u.2
            simpa [z, seg] using (Finset.mem_filter.mp huR).2
        let t' := min 1 (tStar + δ / 2)
        have ht'_gt : tStar < t' := lt_min htStar_lt (lt_add_of_pos_right _ (half_pos hδpos))
        exact absurd (le_csSup ⟨1, fun _ (ht : _ ∈ Tset) ↦ ht.1.2⟩
          ⟨⟨le_trans htStar_mem.1.1 (le_of_lt ht'_gt), min_le_left _ _⟩,
            hU_eq ▸ Set.mem_biUnion hF (ueCoord_nonneg_mem hdata hF _ (hseg_sum t') fun u hu ↦
              le_of_lt (hδU t' (by
                rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt ht'_gt))]
                linarith only [show t' ≤ tStar + δ / 2 from min_le_right _ _, hδpos])
                ⟨u, hu⟩))⟩)
          (not_le.mpr ht'_gt)
      have hR_card_le := Finset.card_le_card hRF; rw [(hdata.2.2.2.1 F hF).2.1] at hR_card_le
      have hR_card : R.card = n + 1 := by omega
      have hR_int : ¬ ∃ c : Fin (n + 2), ∀ v ∈ R, v c = 0 := fun ⟨c, hc⟩ ↦ by
        obtain ⟨α, -, -, -, hα_comb⟩ := exists_weights_of_mem_convexHull hzR
        have h0 : z c = 0 := by
          rw [← hα_comb, Finset.sum_apply]; exact Finset.sum_eq_zero fun v hv ↦ by simp [hc v hv]
        exact absurd h0 (ne_of_gt (hz_int c))
      obtain ⟨F', hF', hF'ne, hRF'⟩ := hdata.2.2.2.2.2 F hF R hRF hR_card hR_int
      obtain ⟨w, hwF, hwR⟩ : ∃ w ∈ F, w ∉ R := by
        by_contra hno; push Not at hno
        have := Finset.card_le_card hno; rw [(hdata.2.2.2.1 F hF).2.1, hR_card] at this; omega
      obtain ⟨w', hw'F', hw'R⟩ : ∃ w' ∈ F', w' ∉ R := by
        by_contra hno; push Not at hno
        have := Finset.card_le_card hno; rw [(hdata.2.2.2.1 F' hF').2.1, hR_card] at this; omega
      have hF_er : F.erase w = R := (Finset.eq_of_subset_of_card_le
        (fun u hu ↦ Finset.mem_erase.mpr ⟨fun h' ↦ by subst h'; exact hwR hu, hRF hu⟩)
        (by rw [Finset.card_erase_of_mem hwF, (hdata.2.2.2.1 F hF).2.1, hR_card]; omega)).symm
      have hF'_er : F'.erase w' = R := (Finset.eq_of_subset_of_card_le
        (fun u hu ↦ Finset.mem_erase.mpr ⟨fun h' ↦ by subst h'; exact hw'R hu, hRF' hu⟩)
        (by rw [Finset.card_erase_of_mem hw'F', (hdata.2.2.2.1 F' hF').2.1, hR_card]; omega)).symm
      obtain ⟨hφ_R, hφ_w'lt⟩ :=
        ueFlipNeg hdata hF hF' hF'ne hRF hRF' hR_ne hwF hwR hw'F' hw'R hF_er hF'_er
      have hF'_coord_pos : ∀ u : R, 0 < ueCoord hdata hF' u.1 z := fun u ↦ by
        have hrepr' : ∑ v ∈ F', (if v ∈ R then ueCoord hdata hF v z else 0) • v = z := by
          rw [← Finset.sum_subset hRF' fun v _ hvR ↦ by simp [hvR]]
          have hsum_R : ∑ v ∈ R, (if v ∈ R then ueCoord hdata hF v z else 0) • v =
              ∑ v ∈ R, ueCoord hdata hF v z • v :=
            Finset.sum_congr rfl fun v hvR ↦ by simp [hvR]
          exact hsum_R.trans hz_R_comb
        simp only [ueCoord_unique hdata hF' _ z hrepr' u.1 (hRF' u.2), u.2, ↓reduceIte]
        exact (Finset.mem_filter.mp u.2).2
      obtain ⟨δ, hδpos, hδ_open⟩ := eventually_pos_on_seg
        (Sum.elim (fun u : R ↦ ueCoord hdata hF u.1) (fun u : R ↦ ueCoord hdata hF' u.1))
        (p := p') (q := q) (t₀ := tStar)
        (fun | Sum.inl u => (Finset.mem_filter.mp u.2).2 | Sum.inr u => hF'_coord_pos u)
      let t' := min 1 (tStar + δ / 2)
      have ht'_gt : tStar < t' := lt_min htStar_lt (lt_add_of_pos_right _ (half_pos hδpos))
      have ht'_open := hδ_open t' (by
        rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt ht'_gt))]
        linarith only [show t' ≤ tStar + δ / 2 from min_le_right _ _, hδpos])
      let y := seg t'
      have hy_U : y ∈ U := by
        by_cases hφy : 0 ≤ ueCoord hdata hF w y
        · refine hU_eq ▸ Set.mem_biUnion hF
            (ueCoord_nonneg_mem hdata hF y (hseg_sum t') fun u hu ↦ ?_)
          rw [← Finset.insert_erase hwF, hF_er] at hu
          rcases Finset.mem_insert.mp hu with rfl | huR
          exacts [hφy, le_of_lt (ht'_open (Sum.inl ⟨u, huR⟩))]
        · have hφy_eq : ueCoord hdata hF w y = ueCoord hdata hF' w' y * ueCoord hdata hF w w' := by
            have hr := congrArg (ueCoord hdata hF w) (ueCoord_repr hdata hF' y)
            rw [← Finset.add_sum_erase F' _ hw'F', hF'_er, map_add, map_sum,
              Finset.sum_eq_zero fun u huR ↦ by
                rw [LinearMap.map_smul_of_tower, hφ_R u huR, smul_zero],
              add_zero, LinearMap.map_smul_of_tower, smul_eq_mul] at hr
            exact hr.symm
          have hw'_nonneg : 0 ≤ ueCoord hdata hF' w' y := nonneg_of_mul_nonpos_left
            (hφy_eq ▸ le_of_lt (lt_of_not_ge hφy)) hφ_w'lt
          refine hU_eq ▸ Set.mem_biUnion hF'
            (ueCoord_nonneg_mem hdata hF' y (hseg_sum t') fun u hu ↦ ?_)
          rw [← Finset.insert_erase hw'F', hF'_er] at hu
          rcases Finset.mem_insert.mp hu with rfl | huR
          exacts [hw'_nonneg, le_of_lt (ht'_open (Sum.inr ⟨u, huR⟩))]
      exact absurd (le_csSup ⟨1, fun _ (ht : _ ∈ Tset) ↦ ht.1.2⟩
        ⟨⟨le_trans htStar_mem.1.1 (le_of_lt ht'_gt), min_le_left _ _⟩, hy_U⟩) (not_le.mpr ht'_gt)

end UpperEnvelope

end Geometry
