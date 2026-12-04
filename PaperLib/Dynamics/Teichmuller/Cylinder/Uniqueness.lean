module

public import PaperLib.Dynamics.Teichmuller.Cylinder.TorusWitness

import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.FlatConeCharts

/-!
# Maximal Flat Cylinder Uniqueness and Flat Tori

Under standard Lean axioms, uniqueness of maximal flat cylinders in parallel directions on marked
translation
surfaces `Dynamics.TranslationStructure`, membership in cylinder decompositions, and complete
parabolicity and cylinder areas of genus-$1$ flat tori.

## Main declarations

- `Dynamics.FlatCylinder.eqOn_closed_of_isParallelAngle_inter`,
  `Dynamics.FlatCylinder.eq_of_isParallelAngle_inter_nonempty`,
  `Dynamics.FlatCylinder.exists_mem_isCylinderDecomposition`,
  `Dynamics.FlatCylinder.area_mem_range_of_isCylinderDecomposition`.
- `Dynamics.torusTranslationStructure_isLinearlyDeformedBy`,
  `Dynamics.exists_sl2Int_map_corePeriod_horizontal`,
  `Dynamics.isCompletelyParabolic_gaussianTorusTranslationStructure`,
  `Dynamics.cylinderAreas_gaussianTorusTranslationStructure`,
  `Dynamics.isVeechTranslation_torusTranslationStructure`,
  `Dynamics.isCompletelyParabolic_torusTranslationStructure`,
  `Dynamics.cylinderAreas_torusTranslationStructure`.
-/

@[expose] public section

noncomputable section

open Bundle Filter IsManifold MeasureTheory Set Topology
open scoped ContDiff Dynamics ENNReal Manifold Matrix MatrixGroups Pointwise

namespace Dynamics

/-! ### 1. Maximal flat cylinder uniqueness and decomposition membership -/

section FlatCylinderUniqueness

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
  {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

private lemma exists_sign_exp_eq_of_isParallelAngle {θ₁ θ₂ : ℝ} (h : IsParallelAngle θ₁ θ₂) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      Complex.exp ((θ₁ : ℂ) * Complex.I) = (ε : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I) := by
  obtain ⟨k, hk⟩ := h
  have hθ₁ : (θ₁ : ℂ) = (θ₂ : ℂ) + (k : ℂ) * Real.pi := by
    exact_mod_cast show θ₁ = θ₂ + k * Real.pi by linarith
  have hexp : Complex.exp ((θ₁ : ℂ) * Complex.I) =
      ((-1 : ℝ) ^ k : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I) := by
    rw [hθ₁, add_mul, Complex.exp_add, mul_comm (Complex.exp ((θ₂ : ℂ) * _))]
    congr 1; rw [mul_assoc, Complex.exp_int_mul, Complex.exp_pi_mul_I]; push_cast; rfl
  rcases Int.even_or_odd k with hk_even | hk_odd
  · exact ⟨1, Or.inl rfl, by simpa [hk_even.neg_one_zpow] using hexp⟩
  · exact ⟨-1, Or.inr rfl, by simpa [hk_odd.neg_one_zpow] using hexp⟩

private lemma exists_zsmul_eq_of_toFun_eq {α : TranslationStructure S₀ p₀ κ}
    (C : FlatCylinder α) {s u t : ℝ} (ht : t ∈ Set.Ioo 0 C.height)
    (heq : C.toFun (s, t) = C.toFun (u, t)) :
    ∃ k : ℤ, s - u = (k : ℝ) * C.circumference := by
  let ks : ℤ := ⌊s / C.circumference⌋; let ku : ℤ := ⌊u / C.circumference⌋
  let s' : ℝ := s - (ks : ℝ) * C.circumference; let u' : ℝ := u - (ku : ℝ) * C.circumference
  have hred (q : ℝ) : q - (⌊q / C.circumference⌋ : ℝ) * C.circumference ∈
      Set.Ico 0 C.circumference :=
    ⟨by have := (le_div_iff₀ C.circumference_pos).mp (Int.floor_le (q / C.circumference)); linarith,
     by have := (div_lt_iff₀ C.circumference_pos).mp (Int.lt_floor_add_one (q / C.circumference))
        linarith⟩
  have hper_s := C.periodic_zsmul ks s' ⟨ht.1.le, ht.2.le⟩
  have hper_u := C.periodic_zsmul ku u' ⟨ht.1.le, ht.2.le⟩
  rw [show s' + (ks : ℝ) * C.circumference = s by dsimp [s']; ring] at hper_s
  rw [show u' + (ku : ℝ) * C.circumference = u by dsimp [u']; ring] at hper_u
  have hs' := congrArg Prod.fst <|
    C.injOn_strip ⟨hred s, ht⟩ ⟨hred u, ht⟩ (hper_s.symm.trans (heq.trans hper_u))
  exact ⟨ks - ku, by dsimp only [s', u'] at hs'; push_cast; linarith⟩

private lemma fderiv_comp_flatChart_toFun {α : TranslationStructure S₀ p₀ κ}
    (C : FlatCylinder α) {Ψ : OpenPartialHomeomorph S₀ ℂ}
    (hΨ_cd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Ψ Ψ.source)
    (hΨ_deriv : ∀ x ∈ Ψ.source, ∀ v : TangentSpace 𝓘(ℝ, ℂ) x,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ x v = α.complexCovector x v)
    {q : ℝ × ℝ} (hq : q.2 ∈ Set.Ioo 0 C.height) (hΨq : C.toFun q ∈ Ψ.source) :
    DifferentiableAt ℝ (Ψ ∘ C.toFun) q ∧ ∀ v : ℝ × ℝ,
      fderiv ℝ (Ψ ∘ C.toFun) q v =
        Complex.exp ((C.angle : ℂ) * Complex.I) * ((v.1 : ℂ) + (v.2 : ℂ) * Complex.I) := by
  have hC_md : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) C.toFun q :=
    ((C.contMDiffOn q ⟨trivial, hq⟩).mdifferentiableWithinAt one_ne_zero).mdifferentiableAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hq⟩)
  have hΨ_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (C.toFun q) :=
    ((hΨ_cd (C.toFun q) hΨq).mdifferentiableWithinAt one_ne_zero).mdifferentiableAt
      (Ψ.open_source.mem_nhds hΨq)
  refine ⟨(hΨ_md.comp q hC_md).differentiableAt, fun v ↦ ?_⟩
  rw [show fderiv ℝ (Ψ ∘ C.toFun) q v = mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (Ψ ∘ C.toFun) q
      ((NormedSpace.fromTangentSpace q).symm v) by rw [mfderiv_eq_fderiv]; rfl,
    mfderiv_comp_apply q hΨ_md hC_md, hΨ_deriv (C.toFun q) hΨq]
  exact C.covector_eq q.1 q.2 hq v

/-- Overlap identity on closed strips for two intersecting maximal flat cylinders with parallel
core directions. -/
theorem FlatCylinder.eqOn_closed_of_isParallelAngle_inter {α : TranslationStructure S₀ p₀ κ}
    {C₁ C₂ : FlatCylinder α} {ε s₁ t₁ s₂ t₂ : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hexp : Complex.exp ((C₁.angle : ℂ) * Complex.I) =
      (ε : ℂ) * Complex.exp ((C₂.angle : ℂ) * Complex.I))
    (ht₁ : t₁ ∈ Set.Ioo 0 C₁.height) (ht₂ : t₂ ∈ Set.Ioo 0 C₂.height)
    (heq₀ : C₁.toFun (s₁, t₁) = C₂.toFun (s₂, t₂)) :
    let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (s₂ + ε * (p.1 - s₁), t₂ + ε * (p.2 - t₁))
    let a : ℝ := if ε = 1 then max 0 (t₁ - t₂) else max 0 (t₁ + t₂ - C₂.height)
    let b : ℝ := if ε = 1 then min C₁.height (C₂.height + t₁ - t₂) else min C₁.height (t₁ + t₂)
    t₁ ∈ Set.Ioo a b ∧
      ∀ p ∈ (Set.univ : Set ℝ) ×ˢ Set.Icc a b, C₁.toFun p = C₂.toFun (Φ p) := by
  intro Φ a b
  let _ : MeasurableSpace S₀ := borel S₀; have _ : BorelSpace S₀ := ⟨rfl⟩
  have ht₁_Ioo : t₁ ∈ Set.Ioo a b := by
    rcases hε with rfl | rfl <;> simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, a, b,
      Set.mem_Ioo, max_lt_iff, lt_min_iff]
    · exact ⟨⟨ht₁.1, by linarith [ht₂.1]⟩, ht₁.2, by linarith [ht₂.2]⟩
    · exact ⟨⟨ht₁.1, by linarith [ht₂.2]⟩, ht₁.2, by linarith [ht₂.1]⟩
  have hIoo_sub (t : ℝ) (ht : t ∈ Set.Ioo a b) :
      t ∈ Set.Ioo 0 C₁.height ∧ t₂ + ε * (t - t₁) ∈ Set.Ioo 0 C₂.height := by
    rcases hε with rfl | rfl <;> simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, a, b,
      Set.mem_Ioo, max_lt_iff, lt_min_iff] at ht
    · exact ⟨⟨ht.1.1, ht.2.1⟩, by linarith [ht.1.2], by linarith [ht.2.2]⟩
    · exact ⟨⟨ht.1.1, ht.2.1⟩, by linarith [ht.2.2], by linarith [ht.1.2]⟩
  have hIcc_sub (t : ℝ) (ht : t ∈ Set.Icc a b) :
      t ∈ Set.Icc 0 C₁.height ∧ t₂ + ε * (t - t₁) ∈ Set.Icc 0 C₂.height := by
    rcases hε with rfl | rfl <;> simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, a, b,
      Set.mem_Icc, max_le_iff, le_min_iff] at ht
    · exact ⟨⟨ht.1.1, ht.2.1⟩, by linarith [ht.1.2], by linarith [ht.2.2]⟩
    · exact ⟨⟨ht.1.1, ht.2.1⟩, by linarith [ht.2.2], by linarith [ht.1.2]⟩
  have hΦ_cont : Continuous Φ := by fun_prop
  have hΦ_fderiv (q : ℝ × ℝ) : HasFDerivAt Φ (ε • ContinuousLinearMap.id ℝ (ℝ × ℝ)) q := by
    have h1 := (hasFDerivAt_const (s₂ - ε * s₁, t₂ - ε * t₁) q).add
      ((hasFDerivAt_id (𝕜 := ℝ) q).const_smul ε)
    rw [zero_add] at h1
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ Prod.ext
      (by change s₂ + ε * (p.1 - s₁) = s₂ - ε * s₁ + ε * p.1; ring)
      (by change t₂ + ε * (p.2 - t₁) = t₂ - ε * t₁ + ε * p.2; ring))
  let U : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ Set.Ioo a b
  have hU_open : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hC₁_contU : ContinuousOn C₁.toFun U := C₁.continuousOn_closed.mono fun p hp ↦
    ⟨trivial, (hIoo_sub p.2 hp.2).1.1.le, (hIoo_sub p.2 hp.2).1.2.le⟩
  have hC₂_contU : ContinuousOn (C₂.toFun ∘ Φ) U :=
    C₂.continuousOn_closed.comp hΦ_cont.continuousOn fun p hp ↦
      ⟨trivial, (hIoo_sub p.2 hp.2).2.1.le, (hIoo_sub p.2 hp.2).2.2.le⟩
  let S : Set (ℝ × ℝ) := {p ∈ U | C₁.toFun p = C₂.toFun (Φ p)}
  let S' : Set (ℝ × ℝ) := {p ∈ U | C₁.toFun p ≠ C₂.toFun (Φ p)}
  have hS'_open : IsOpen S' := isOpen_iff_mem_nhds.mpr fun q hq ↦ by
    obtain ⟨V₁, V₂, hV₁, hV₂, hq₁, hq₂, hdisj⟩ := t2_separation hq.2
    exact Filter.mem_of_superset (Filter.inter_mem (hU_open.mem_nhds hq.1) (Filter.inter_mem
      ((hC₁_contU.continuousAt (hU_open.mem_nhds hq.1)).preimage_mem_nhds (hV₁.mem_nhds hq₁))
      ((hC₂_contU.continuousAt (hU_open.mem_nhds hq.1)).preimage_mem_nhds (hV₂.mem_nhds hq₂))))
      fun p ⟨hpU, hp₁, hp₂⟩ ↦ ⟨hpU, fun h ↦ Set.disjoint_left.mp hdisj hp₁ (h ▸ hp₂)⟩
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun q₀ hq₀ ↦ by
    obtain ⟨Ψ, _, _, hy₀Ψ, _, _, _, hΨ_cd, _, hΨ_deriv, _⟩ :=
      exists_flatChart α (C₁.mapsTo_compl_range q₀.1 q₀.2 (hIoo_sub q₀.2 hq₀.1.2).1)
    have hy₀Ψ₂ : (C₂.toFun ∘ Φ) q₀ ∈ Ψ.source := by
      change C₂.toFun (Φ q₀) ∈ Ψ.source; rw [← hq₀.2]; exact hy₀Ψ
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem
      (Filter.inter_mem (hU_open.mem_nhds hq₀.1)
        ((hC₁_contU.continuousAt (hU_open.mem_nhds hq₀.1)).preimage_mem_nhds
          (Ψ.open_source.mem_nhds hy₀Ψ)))
      ((hC₂_contU.continuousAt (hU_open.mem_nhds hq₀.1)).preimage_mem_nhds
        (Ψ.open_source.mem_nhds hy₀Ψ₂))
    refine Filter.mem_of_superset (Metric.ball_mem_nhds q₀ hδ) fun q hq ↦ ?_
    have hdiff_zero (p : ℝ × ℝ) (hp : p ∈ Metric.ball q₀ δ) :
        DifferentiableAt ℝ (fun x ↦ Ψ (C₁.toFun x) - Ψ (C₂.toFun (Φ x))) p ∧
          fderiv ℝ (fun x ↦ Ψ (C₁.toFun x) - Ψ (C₂.toFun (Φ x))) p = 0 := by
      have hpW := hball hp
      obtain ⟨hd₁, hf₁⟩ :=
        fderiv_comp_flatChart_toFun C₁ hΨ_cd hΨ_deriv (hIoo_sub p.2 hpW.1.1.2).1 hpW.1.2
      obtain ⟨hd₂, hf₂⟩ :=
        fderiv_comp_flatChart_toFun C₂ hΨ_cd hΨ_deriv (hIoo_sub p.2 hpW.1.1.2).2 hpW.2
      have hd₂Φ : DifferentiableAt ℝ ((Ψ ∘ C₂.toFun) ∘ Φ) p :=
        hd₂.comp p (hΦ_fderiv p).differentiableAt
      refine ⟨hd₁.sub hd₂Φ, ?_⟩
      change fderiv ℝ ((Ψ ∘ C₁.toFun) - ((Ψ ∘ C₂.toFun) ∘ Φ)) p = 0; rw [fderiv_sub hd₁ hd₂Φ]
      refine ContinuousLinearMap.ext fun v ↦ ?_
      change fderiv ℝ (Ψ ∘ C₁.toFun) p v - fderiv ℝ ((Ψ ∘ C₂.toFun) ∘ Φ) p v = 0
      rw [sub_eq_zero, hf₁ v, fderiv_comp p hd₂ (hΦ_fderiv p).differentiableAt,
        (hΦ_fderiv p).fderiv, ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, hf₂ (ε • v), hexp]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.ofReal_mul]; ring
    have hconst := (convex_ball q₀ δ).is_const_of_fderivWithin_eq_zero
      (f := fun x ↦ Ψ (C₁.toFun x) - Ψ (C₂.toFun (Φ x)))
      (fun p hp ↦ (hdiff_zero p hp).1.differentiableWithinAt)
      (fun p hp ↦ by rw [fderivWithin_of_isOpen Metric.isOpen_ball hp, (hdiff_zero p hp).2])
      hq (Metric.mem_ball_self hδ)
    exact ⟨(hball hq).1.1, Ψ.injOn (hball hq).1.2 (hball hq).2 <|
      sub_eq_zero.mp (hconst.trans (by rw [hq₀.2, sub_self]))⟩
  have hU_eq : Set.EqOn C₁.toFun (C₂.toFun ∘ Φ) U := fun q hq ↦ by
    by_contra hne
    obtain ⟨p, _, hpS, hpS'⟩ := (isPreconnected_univ.prod isPreconnected_Ioo) S S' hS_open hS'_open
      (fun p hp ↦ by by_cases h : C₁.toFun p = C₂.toFun (Φ p)
                     · exact Or.inl ⟨hp, h⟩
                     · exact Or.inr ⟨hp, h⟩)
      ⟨(s₁, t₁), ⟨trivial, ht₁_Ioo⟩, ⟨trivial, ht₁_Ioo⟩, by simpa [Φ] using heq₀⟩ ⟨q, hq, hq, hne⟩
    exact hpS'.2 hpS.2
  have hsub_clos : ((Set.univ : Set ℝ) ×ˢ Set.Icc a b) ⊆ closure U := by
    rw [closure_prod_eq, closure_univ, closure_Ioo (ht₁_Ioo.1.trans ht₁_Ioo.2).ne]
  exact ⟨ht₁_Ioo, hU_eq.of_subset_closure
    (C₁.continuousOn_closed.mono fun p hp ↦ ⟨trivial, (hIcc_sub p.2 hp.2).1⟩)
    (C₂.continuousOn_closed.comp hΦ_cont.continuousOn fun p hp ↦ ⟨trivial, (hIcc_sub p.2 hp.2).2⟩)
    (Set.prod_mono Subset.rfl Set.Ioo_subset_Icc_self) hsub_clos⟩

private lemma circumference_le_of_periodic_slice {α : TranslationStructure S₀ p₀ κ}
    (C : FlatCylinder α) {s t ε c' : ℝ} (ht : t ∈ Set.Ioo 0 C.height) (hε : ε = 1 ∨ ε = -1)
    (hc' : 0 < c') (hper : C.toFun (s + ε * c', t) = C.toFun (s, t)) :
    C.circumference ≤ c' := by
  obtain ⟨k, hk⟩ := exists_zsmul_eq_of_toFun_eq C ht hper
  rw [show s + ε * c' - s = ε * c' by ring] at hk
  have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hk_ne : k ≠ 0 := fun h0 ↦ by
    rw [h0, Int.cast_zero, zero_mul] at hk; exact mul_ne_zero hε_ne hc'.ne' hk
  have hk_ge : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
  have habs := congrArg abs hk
  rw [abs_mul, hε_abs, one_mul, abs_of_pos hc', abs_mul, abs_of_pos C.circumference_pos] at habs
  nlinarith [C.circumference_pos]

private lemma height_image_eq_of_eqOn_pos {α : TranslationStructure S₀ p₀ κ}
    {C₁ C₂ : FlatCylinder α} {s₁ t₁ s₂ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Ioo 0 C₁.height) (ht₂ : t₂ ∈ Set.Ioo 0 C₂.height)
    (hclos : ∀ p ∈ (Set.univ : Set ℝ) ×ˢ Set.Icc (max 0 (t₁ - t₂))
      (min C₁.height (C₂.height + t₁ - t₂)),
      C₁.toFun p = C₂.toFun (s₂ + (p.1 - s₁), t₂ + (p.2 - t₁))) :
    C₁.height = C₂.height ∧ C₁.image = C₂.image ∧
      ∀ s : ℝ, C₁.toFun (s, t₁) = C₂.toFun (s₂ + 1 * (s - s₁), t₂) := by
  have ht_eq : t₁ = t₂ := by
    rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
    · obtain ⟨u₀, hu₀⟩ := C₁.boundary_bottom
      have hb := hclos (u₀, 0) ⟨trivial, max_le le_rfl (by linarith),
        le_min C₁.height_pos.le (by linarith [ht₁.1, ht₂.2])⟩
      exact absurd (hb ▸ hu₀) (C₂.mapsTo_compl_range _ _ ⟨by linarith, by linarith [ht₁.1, ht₂.2]⟩)
    · exact heq
    · obtain ⟨u₀, hu₀⟩ := C₂.boundary_bottom
      have hb := hclos (s₁ + (u₀ - s₂), t₁ - t₂) ⟨trivial, max_le (by linarith) le_rfl,
        le_min (by linarith [ht₁.2, ht₂.1]) (by linarith [C₂.height_pos])⟩
      rw [show s₂ + (s₁ + (u₀ - s₂) - s₁) = u₀ by ring,
        show t₂ + (t₁ - t₂ - t₁) = 0 by ring] at hb
      exact absurd (hb.symm ▸ hu₀)
        (C₁.mapsTo_compl_range _ _ ⟨by linarith, by linarith [ht₁.2, ht₂.1]⟩)
  subst ht_eq; simp only [sub_self, max_self, add_sub_cancel_right] at hclos
  have hh : C₁.height = C₂.height := by
    rcases lt_trichotomy C₁.height C₂.height with hlt | heq | hgt
    · obtain ⟨u₁, hu₁⟩ := C₁.boundary_top
      have hb := hclos (u₁, C₁.height) ⟨trivial, C₁.height_pos.le, le_min le_rfl hlt.le⟩
      rw [show t₁ + (C₁.height - t₁) = C₁.height by ring] at hb
      exact absurd (hb ▸ hu₁) (C₂.mapsTo_compl_range _ _ ⟨C₁.height_pos, hlt⟩)
    · exact heq
    · obtain ⟨u₁, hu₁⟩ := C₂.boundary_top
      have hb := hclos (s₁ + (u₁ - s₂), C₂.height) ⟨trivial, C₂.height_pos.le, le_min hgt.le le_rfl⟩
      rw [show s₂ + (s₁ + (u₁ - s₂) - s₁) = u₁ by ring,
        show t₁ + (C₂.height - t₁) = C₂.height by ring] at hb
      exact absurd (hb.symm ▸ hu₁) (C₁.mapsTo_compl_range _ _ ⟨C₂.height_pos, hgt⟩)
  refine ⟨hh, Set.ext fun y ↦ ?_, fun s ↦ by
    simpa [one_mul] using hclos (s, t₁) ⟨trivial, ht₁.1.le, le_min ht₁.2.le ht₂.2.le⟩⟩
  simp only [FlatCylinder.mem_image_iff]
  refine ⟨fun ⟨s, t, ht, hy⟩ ↦ ⟨s₂ + (s - s₁), t, hh ▸ ht, ?_⟩,
    fun ⟨s, t, ht, hy⟩ ↦ ⟨s₁ + (s - s₂), t, hh.symm ▸ ht, ?_⟩⟩
  · have h := hclos (s, t) ⟨trivial, ht.1.le, le_min ht.2.le (hh ▸ ht.2.le)⟩
    rw [show t₁ + (t - t₁) = t by ring] at h; exact h.symm.trans hy
  · have h := hclos (s₁ + (s - s₂), t) ⟨trivial, ht.1.le, le_min (hh ▸ ht.2.le) ht.2.le⟩
    rw [show s₂ + (s₁ + (s - s₂) - s₁) = s by ring, show t₁ + (t - t₁) = t by ring] at h
    exact h.trans hy

private lemma height_image_eq_of_eqOn_neg {α : TranslationStructure S₀ p₀ κ}
    {C₁ C₂ : FlatCylinder α} {s₁ t₁ s₂ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Ioo 0 C₁.height) (ht₂ : t₂ ∈ Set.Ioo 0 C₂.height)
    (hclos : ∀ p ∈ (Set.univ : Set ℝ) ×ˢ Set.Icc (max 0 (t₁ + t₂ - C₂.height))
      (min C₁.height (t₁ + t₂)),
      C₁.toFun p = C₂.toFun (s₂ + (-1) * (p.1 - s₁), t₂ + (-1) * (p.2 - t₁))) :
    C₁.height = C₂.height ∧ C₁.image = C₂.image ∧
      ∀ s : ℝ, C₁.toFun (s, t₁) = C₂.toFun (s₂ + (-1) * (s - s₁), t₂) := by
  have ht_sum : t₁ + t₂ = C₂.height := by
    rcases lt_trichotomy (t₁ + t₂) C₂.height with hlt | heq | hgt
    · obtain ⟨u₀, hu₀⟩ := C₁.boundary_bottom
      have hb := hclos (u₀, 0) ⟨trivial, max_le le_rfl (by linarith),
        le_min C₁.height_pos.le (by linarith [ht₁.1, ht₂.1])⟩
      rw [show t₂ + (-1) * (0 - t₁) = t₁ + t₂ by ring] at hb
      exact absurd (hb ▸ hu₀) (C₂.mapsTo_compl_range _ _ ⟨by linarith [ht₁.1, ht₂.1], hlt⟩)
    · exact heq
    · obtain ⟨u₁, hu₁⟩ := C₂.boundary_top
      have hb := hclos (s₁ + (s₂ - u₁), t₁ + t₂ - C₂.height) ⟨trivial, max_le (by linarith) le_rfl,
        le_min (by linarith [ht₁.2, ht₂.2]) (by linarith [C₂.height_pos])⟩
      rw [show s₂ + (-1) * (s₁ + (s₂ - u₁) - s₁) = u₁ by ring,
        show t₂ + (-1) * (t₁ + t₂ - C₂.height - t₁) = C₂.height by ring] at hb
      exact absurd (hb.symm ▸ hu₁)
        (C₁.mapsTo_compl_range _ _ ⟨by linarith, by linarith [ht₁.2, ht₂.2]⟩)
  rw [ht_sum, sub_self, max_self] at hclos
  have hh : C₁.height = C₂.height := by
    rcases lt_trichotomy C₁.height C₂.height with hlt | heq | hgt
    · obtain ⟨u₁, hu₁⟩ := C₁.boundary_top
      have hb := hclos (u₁, C₁.height) ⟨trivial, C₁.height_pos.le, le_min le_rfl hlt.le⟩
      rw [show t₂ + (-1) * (C₁.height - t₁) = C₂.height - C₁.height by linarith] at hb
      exact absurd (hb ▸ hu₁)
        (C₂.mapsTo_compl_range _ _ ⟨by linarith, by linarith [C₁.height_pos]⟩)
    · exact heq
    · obtain ⟨u₀, hu₀⟩ := C₂.boundary_bottom
      have hb := hclos (s₁ + (s₂ - u₀), C₂.height) ⟨trivial, C₂.height_pos.le, le_min hgt.le le_rfl⟩
      rw [show s₂ + (-1) * (s₁ + (s₂ - u₀) - s₁) = u₀ by ring,
        show t₂ + (-1) * (C₂.height - t₁) = 0 by linarith] at hb
      exact absurd (hb.symm ▸ hu₀) (C₁.mapsTo_compl_range _ _ ⟨C₂.height_pos, hgt⟩)
  refine ⟨hh, Set.ext fun y ↦ ?_, fun s ↦ by
    simpa using hclos (s, t₁) ⟨trivial, ht₁.1.le, le_min ht₁.2.le (by linarith [ht₂.1])⟩⟩
  simp only [FlatCylinder.mem_image_iff]
  refine ⟨fun ⟨s, t, ht, hy⟩ ↦ ⟨s₂ - (s - s₁), C₂.height - t,
        ⟨by linarith [ht.2, hh], by linarith [ht.1]⟩, ?_⟩,
    fun ⟨s, t, ht, hy⟩ ↦ ⟨s₁ + (s₂ - s), C₂.height - t,
        ⟨by linarith [ht.2], by linarith [ht.1, hh]⟩, ?_⟩⟩
  · have h := hclos (s, t) ⟨trivial, ht.1.le, le_min ht.2.le (hh ▸ ht.2.le)⟩
    rw [show s₂ + (-1) * (s - s₁) = s₂ - (s - s₁) by ring,
      show t₂ + (-1) * (t - t₁) = C₂.height - t by linarith] at h
    exact h.symm.trans hy
  · have h := hclos (s₁ + (s₂ - s), C₂.height - t)
      ⟨trivial, by linarith [ht.2], le_min (by linarith [ht.1, hh]) (by linarith [ht.1])⟩
    rw [show s₂ + (-1) * (s₁ + (s₂ - s) - s₁) = s by ring,
      show t₂ + (-1) * (C₂.height - t - t₁) = t by linarith] at h
    exact h.trans hy

/-- **Maximal flat cylinder uniqueness.** Two maximal flat cylinders on `α` with parallel core
directions and intersecting open images have the same circumference, height, area, and open
image. -/
theorem FlatCylinder.eq_of_isParallelAngle_inter_nonempty
    {α : TranslationStructure S₀ p₀ κ} {C₁ C₂ : FlatCylinder α}
    (hpar : IsParallelAngle C₁.angle C₂.angle)
    (hinter : (C₁.image ∩ C₂.image).Nonempty) :
    C₁.circumference = C₂.circumference ∧ C₁.height = C₂.height ∧
      C₁.area = C₂.area ∧ C₁.image = C₂.image := by
  obtain ⟨ε, hε, hexp⟩ := exists_sign_exp_eq_of_isParallelAngle hpar
  obtain ⟨x, ⟨⟨s₁, t₁⟩, ⟨-, ht₁⟩, hx₁⟩, ⟨⟨s₂, t₂⟩, ⟨-, ht₂⟩, hx₂⟩⟩ := hinter
  change t₁ ∈ Set.Ioo 0 C₁.height at ht₁; change t₂ ∈ Set.Ioo 0 C₂.height at ht₂
  have heq₀ : C₁.toFun (s₁, t₁) = C₂.toFun (s₂, t₂) := hx₁.trans hx₂.symm
  obtain ⟨ht₁_Ioo, hclos⟩ :=
    FlatCylinder.eqOn_closed_of_isParallelAngle_inter hε hexp ht₁ ht₂ heq₀
  dsimp only at ht₁_Ioo hclos
  have ⟨hheight, himg, hline⟩ : C₁.height = C₂.height ∧ C₁.image = C₂.image ∧
      ∀ s : ℝ, C₁.toFun (s, t₁) = C₂.toFun (s₂ + ε * (s - s₁), t₂) := by
    rcases hε with rfl | rfl
    · simp only [↓reduceIte, one_mul] at hclos; exact height_image_eq_of_eqOn_pos ht₁ ht₂ hclos
    · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hclos
      exact height_image_eq_of_eqOn_neg ht₁ ht₂ hclos
  have hε_sq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hcirc_le₂ : C₂.circumference ≤ C₁.circumference :=
    circumference_le_of_periodic_slice C₂ ht₂ hε C₁.circumference_pos <| by
      have h1 := hline (s₁ + C₁.circumference)
      rw [show s₁ + C₁.circumference - s₁ = C₁.circumference by ring] at h1
      rw [← h1, C₁.periodic_closed s₁ t₁ ⟨ht₁.1.le, ht₁.2.le⟩, heq₀]
  have hcirc_le₁ : C₁.circumference ≤ C₂.circumference :=
    circumference_le_of_periodic_slice C₁ ht₁ hε C₂.circumference_pos <| by
      have h1 := hline (s₁ + ε * C₂.circumference)
      rw [show s₂ + ε * (s₁ + ε * C₂.circumference - s₁) = s₂ + (ε * ε) * C₂.circumference by ring,
        hε_sq, one_mul, C₂.periodic_closed s₂ t₂ ⟨ht₂.1.le, ht₂.2.le⟩, ← heq₀] at h1
      exact h1
  have hcirc : C₁.circumference = C₂.circumference := le_antisymm hcirc_le₁ hcirc_le₂
  exact ⟨hcirc, hheight,
    by rw [FlatCylinder.area_eq_mul, FlatCylinder.area_eq_mul, hcirc, hheight], himg⟩

/-- **Cylinder decomposition membership.** Every flat cylinder `C` parallel to a cylinder
decomposition `D` coincides geometrically with one of the cylinders `D i`. -/
theorem FlatCylinder.exists_mem_isCylinderDecomposition
    [MeasurableSpace S₀] [BorelSpace S₀] [SecondCountableTopology S₀]
    {α : TranslationStructure S₀ p₀ κ} {θ : ℝ} {n : ℕ} {D : Fin n → FlatCylinder α}
    (hD : IsCylinderDecomposition α θ D) (C : FlatCylinder α) (hpar : IsParallelAngle C.angle θ) :
    ∃ i : Fin n, C.circumference = (D i).circumference ∧ C.height = (D i).height ∧
      C.area = (D i).area ∧ C.image = (D i).image := by
  have ⟨i, hi⟩ : ∃ i : Fin n, (C.image ∩ (D i).image).Nonempty := by
    by_contra hno; push Not at hno
    have hsub : C.image ⊆ (⋃ i, (D i).image)ᶜ := fun x hx hmem ↦
      let ⟨i, hi⟩ := Set.mem_iUnion.mp hmem; Set.eq_empty_iff_forall_notMem.mp (hno i) x ⟨hx, hi⟩
    have hzero :=
      measure_mono_null hsub (areaMeasure_compl_iUnion_eq_zero_of_isCylinderDecomposition hD)
    rw [C.areaMeasure_image] at hzero; exact (ENNReal.ofReal_pos.mpr C.area_pos).ne' hzero
  exact ⟨i, FlatCylinder.eq_of_isParallelAngle_inter_nonempty (hpar.trans (hD.2.1 i).symm) hi⟩

/-- Every flat cylinder parallel to a cylinder decomposition `D` has area `(D i).area` for some
`i`. -/
theorem FlatCylinder.area_mem_range_of_isCylinderDecomposition
    [MeasurableSpace S₀] [BorelSpace S₀] [SecondCountableTopology S₀]
    {α : TranslationStructure S₀ p₀ κ} {θ : ℝ} {n : ℕ} {D : Fin n → FlatCylinder α}
    (hD : IsCylinderDecomposition α θ D) (C : FlatCylinder α) (hpar : IsParallelAngle C.angle θ) :
    ∃ i : Fin n, C.area = (D i).area :=
  let ⟨i, _, _, harea, _⟩ := C.exists_mem_isCylinderDecomposition hD hpar; ⟨i, harea⟩

end FlatCylinderUniqueness

/-! ### 2. Complete parabolicity and cylinder areas of flat tori -/

section FlatTori

/-- Every flat torus translation structure `Dynamics.torusTranslationStructure p` is obtained from
`Dynamics.gaussianTorusTranslationStructure` by linear deformation via `torusPeriodMatrix p`. -/
theorem torusTranslationStructure_isLinearlyDeformedBy (p : TorusPeriodCone) :
    gaussianTorusTranslationStructure.IsLinearlyDeformedBy (torusPeriodMatrix p)
      (torusTranslationStructure p) := fun x v ↦ by
  rw [torusTranslationStructure_realCovector, gaussianTorusTranslationStructure_realCovector]

/-- Every maximal flat cylinder on `Dynamics.gaussianTorusTranslationStructure` has core direction
mapped to `0` by an element of `translationVeechGroup gaussianTorusTranslationStructure`. -/
theorem exists_sl2Int_map_corePeriod_horizontal
    (C : FlatCylinder gaussianTorusTranslationStructure) :
    ∃ B : SL(2, ℝ), B ∈ translationVeechGroup gaussianTorusTranslationStructure ∧
      linearDeformAngle B.1 C.angle = 0 := by
  have hmem : C.corePeriod ∈ gaussianLattice := by
    have h := C.corePeriod_mem_relPeriodGroup
    rwa [relPeriodGroup_gaussianTorusTranslationStructure] at h
  obtain ⟨a, b, hab⟩ := mem_gaussianLattice_iff.mp hmem
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h0; push Not at h0
    have hnorm := C.norm_corePeriod_eq_circumference
    rw [show C.corePeriod = 0 by simp [hab, h0.1, h0.2], norm_zero] at hnorm
    linarith [C.circumference_pos]
  let d : ℕ := Int.gcd a b; have hd_pos : 0 < d := Int.gcd_pos_iff.mpr hab_ne
  let p : ℤ := a / (d : ℤ); let q : ℤ := b / (d : ℤ)
  have hdp : (d : ℤ) * p = a := Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)
  have hdq : (d : ℤ) * q = b := Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)
  have hgcd_pq : Int.gcd p q = 1 := Nat.eq_one_of_dvd_one <|
    (Nat.mul_dvd_mul_iff_left hd_pos).mp <| by
      have hdk_a : ((d * Int.gcd p q : ℕ) : ℤ) ∣ a := by
        rw [Nat.cast_mul, ← hdp]; exact mul_dvd_mul_left (d : ℤ) (Int.gcd_dvd_left p q)
      have hdk_b : ((d * Int.gcd p q : ℕ) : ℤ) ∣ b := by
        rw [Nat.cast_mul, ← hdq]; exact mul_dvd_mul_left (d : ℤ) (Int.gcd_dvd_right p q)
      have hdk_dvd : d * Int.gcd p q ∣ d := by exact_mod_cast Int.dvd_gcd hdk_a hdk_b
      simpa using hdk_dvd
  let s : ℤ := Int.gcdA p q; let r : ℤ := -Int.gcdB p q
  have hbez : p * s - q * r = 1 := by
    have h := Int.gcd_eq_gcd_ab p q; rw [hgcd_pq, Nat.cast_one] at h; dsimp only [s, r]; linarith
  let γMat : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
    match i, j with | 0, 0 => s | 0, 1 => -r | 1, 0 => -q | 1, 1 => p
  let γ : SL(2, ℤ) := ⟨γMat, by simp [γMat, Matrix.det_fin_two]; linarith⟩
  let B : SL(2, ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ
  refine ⟨B, ?_, ?_⟩
  · rw [translationVeechGroup_gaussianTorusTranslationStructure]
    exact (mem_specialLinearIntSubgroup_iff B).mpr ⟨γ, rfl⟩
  have hexp_eq : Complex.exp ((C.angle : ℂ) * Complex.I) =
      ((d : ℝ) / C.circumference : ℝ) • ((p : ℂ) + (q : ℂ) * Complex.I) := by
    have h1 : Complex.exp ((C.angle : ℂ) * Complex.I) * (C.circumference : ℂ) =
        ((d : ℂ) * ((p : ℂ) + (q : ℂ) * Complex.I)) := by
      rw [← FlatCylinder.corePeriod_eq_exp_mul, hab, ← hdp, ← hdq]; push_cast; ring
    have hc_ne : (C.circumference : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr C.circumference_pos.ne'
    rw [Complex.real_smul, Complex.ofReal_div]
    apply mul_right_cancel₀ hc_ne; rw [h1]; field_simp [hc_ne]; push_cast; ring
  have hB_entry : B.1 = Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => (s : ℝ) | 0, 1 => -(r : ℝ) | 1, 0 => -(q : ℝ) | 1, 1 => (p : ℝ) := by
    ext i j; change (γ.1.map (Int.castRingHom ℝ)) i j = _
    fin_cases i <;> fin_cases j <;> simp [γ, γMat]
  have hB_pq : matRealCLM B.1 ((p : ℂ) + (q : ℂ) * Complex.I) = 1 := by
    apply Complex.ext <;> [rw [matRealCLM_re, hB_entry]; rw [matRealCLM_im, hB_entry]]
    · simp only [Matrix.of_apply, Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re,
        Complex.intCast_im, Complex.I_im, Complex.add_im, Complex.mul_im, Complex.one_re, mul_zero,
        mul_one, sub_zero, add_zero, zero_add]
      have : ((p * s - q * r : ℤ) : ℝ) = 1 := by exact_mod_cast hbez
      push_cast at this; linarith
    · simp only [Matrix.of_apply, Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re,
        Complex.intCast_im, Complex.I_im, Complex.add_im, Complex.mul_im, Complex.one_im, mul_zero,
        mul_one, sub_zero, add_zero, zero_add]; ring
  rw [linearDeformAngle_eq_arg, hexp_eq, map_smul, hB_pq, Complex.real_smul, mul_one]
  exact Complex.arg_ofReal_of_nonneg (div_nonneg (Nat.cast_nonneg d) C.circumference_pos.le)

/-- **Complete parabolicity of the Gaussian torus.** -/
theorem isCompletelyParabolic_gaussianTorusTranslationStructure :
    IsCompletelyParabolic gaussianTorusTranslationStructure := by
  intro θ ⟨C, hpar⟩
  obtain ⟨B, hB_veech, hB_ang⟩ := exists_sl2Int_map_corePeriod_horizontal C
  let β := torusTranslationStructure (B • stdTorusConePt)
  have hdef : gaussianTorusTranslationStructure.IsLinearlyDeformedBy B.1 β := by
    have h := torusTranslationStructure_isLinearlyDeformedBy (B • stdTorusConePt)
    rwa [torusPeriodMatrix_sl2_smul, torusPeriodMatrix_stdTorusConePt, mul_one] at h
  obtain ⟨f, hfp, hfω⟩ := (mem_translationVeechGroup_iff).mp hB_veech
  have hequiv : β.IsMarkedDiffeoEquiv gaussianTorusTranslationStructure :=
    ⟨f, hfp, fun x v ↦ (hfω x v).trans (hdef x v).symm⟩
  have hB_det : 0 < B.1.det := by rw [B.2]; exact one_pos
  have hpar_zero : IsParallelAngle (linearDeformAngle B.1 θ) 0 :=
    hB_ang ▸ isParallelAngle_linearDeformAngle hB_det.ne' hpar.symm
  obtain ⟨n, D, hD, hmod⟩ := isParabolicDirection_gaussianTorus_zero
  exact (isParabolicDirection_of_linearDeform hB_det hdef θ).mpr <|
    (isParabolicDirection_iff_of_isMarkedDiffeoEquiv hequiv _).mpr
      ⟨n, D, ⟨hD.1, fun i ↦ (hD.2.1 i).trans hpar_zero.symm, hD.2.2.1, hD.2.2.2⟩, hmod⟩

/-- **Cylinder areas of the Gaussian torus.** -/
theorem cylinderAreas_gaussianTorusTranslationStructure :
    cylinderAreas gaussianTorusTranslationStructure = {1} := by
  ext a; simp only [mem_cylinderAreas_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨C, hCa⟩ ↦ ?_,
    fun ha ↦ ⟨gaussianTorusHorizontalCylinder, ha ▸ gaussianTorusHorizontalCylinder_area⟩⟩
  obtain ⟨B, hB_veech, hB_ang⟩ := exists_sl2Int_map_corePeriod_horizontal C
  obtain ⟨f, hfp, hfω⟩ := (mem_translationVeechGroup_iff).mp hB_veech
  have hB_det : 0 < B.1.det := by rw [B.2]; exact one_pos
  let C' : FlatCylinder gaussianTorusTranslationStructure := C.mapAffine hB_det f hfp hfω
  have hD : IsCylinderDecomposition gaussianTorusTranslationStructure 0
      (fun _ : Fin 1 ↦ gaussianTorusHorizontalCylinder) :=
    ⟨Nat.zero_lt_one, fun _ ↦ IsParallelAngle.refl 0,
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
      by simp [flatArea_gaussianTorusTranslationStructure]⟩
  have hC'_par : IsParallelAngle C'.angle 0 := by
    change IsParallelAngle (linearDeformAngle B.1 C.angle) 0
    rw [hB_ang]; exact IsParallelAngle.refl 0
  obtain ⟨_, harea⟩ := C'.area_mem_range_of_isCylinderDecomposition hD hC'_par
  have hC'_area : C'.area = C.area := by simp [C', FlatCylinder.mapAffine_area, B.2]
  rw [← hCa, ← hC'_area, harea, gaussianTorusHorizontalCylinder_area]

/-- Every genus-$1$ flat torus `Dynamics.torusTranslationStructure p` is a Veech translation
surface. -/
theorem isVeechTranslation_torusTranslationStructure (p : TorusPeriodCone) :
    IsVeechTranslation (torusTranslationStructure p) :=
  (isVeechTranslation_iff_of_linearDeform (by rw [torusPeriodMatrix_det]; exact p.2)
    (torusTranslationStructure_isLinearlyDeformedBy p)).mp
    isVeechTranslation_gaussianTorusTranslationStructure

/-- Every genus-$1$ flat torus `Dynamics.torusTranslationStructure p` is completely parabolic. -/
theorem isCompletelyParabolic_torusTranslationStructure (p : TorusPeriodCone) :
    IsCompletelyParabolic (torusTranslationStructure p) :=
  (isCompletelyParabolic_of_linearDeform (by rw [torusPeriodMatrix_det]; exact p.2)
    (torusTranslationStructure_isLinearlyDeformedBy p)).mp
    isCompletelyParabolic_gaussianTorusTranslationStructure

/-- Every maximal flat cylinder on `Dynamics.torusTranslationStructure p` has area
`Dynamics.torusConeArea p`. -/
theorem cylinderAreas_torusTranslationStructure (p : TorusPeriodCone) :
    cylinderAreas (torusTranslationStructure p) = {torusConeArea p} := by
  rw [cylinderAreas_of_linearDeform (by rw [torusPeriodMatrix_det]; exact p.2)
      (torusTranslationStructure_isLinearlyDeformedBy p),
    cylinderAreas_gaussianTorusTranslationStructure, torusPeriodMatrix_det]; simp

end FlatTori

end Dynamics
end
