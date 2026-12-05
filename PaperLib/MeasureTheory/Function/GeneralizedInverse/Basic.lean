module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Generalized Inverses of Extended-Real Monotone Functions

Order-theoretic and topological foundations of extended-real monotone functions `G : ℝ → EReal`:
left/right versions and `IsMonotoneVersion` equivalence classes; generalized inverses `leftGenInv` /
`rightGenInv`, Galois connections, involutions, and `IsGenInvPair`; open convex regular domain
`regularDomain`, `realRestrict`, and `realExtend`; open convex mass interval `massInterval`, closed
convex supporting interval `supportInterval`, off-support constancy, and boundary examples.

## Main definitions

* `PaperLib.MeasureTheory.leftVersion`, `PaperLib.MeasureTheory.rightVersion`,
  `PaperLib.MeasureTheory.IsMonotoneVersion`
* `PaperLib.MeasureTheory.leftGenInv`, `PaperLib.MeasureTheory.rightGenInv`,
  `PaperLib.MeasureTheory.IsGenInvPair`
* `PaperLib.MeasureTheory.regularDomain`, `PaperLib.MeasureTheory.realRestrict`,
  `PaperLib.MeasureTheory.realExtend`
* `PaperLib.MeasureTheory.massInterval`, `PaperLib.MeasureTheory.supportInterval`

## Main results

* `PaperLib.MeasureTheory.leftVersion_leftVersion`,
  `PaperLib.MeasureTheory.rightVersion_rightVersion`,
  `PaperLib.MeasureTheory.leftVersion_rightVersion`,
  `PaperLib.MeasureTheory.rightVersion_leftVersion`,
  `PaperLib.MeasureTheory.countable_leftVersion_lt_rightVersion`
* `PaperLib.MeasureTheory.leftVersion_le_iff_le_rightGenInv`,
  `PaperLib.MeasureTheory.leftGenInv_le_iff_le_rightVersion`,
  `PaperLib.MeasureTheory.rightGenInv_rightGenInv`,
  `PaperLib.MeasureTheory.leftGenInv_leftGenInv`
* `PaperLib.MeasureTheory.IsGenInvPair.galois_le`,
  `PaperLib.MeasureTheory.IsGenInvPair.galois_le'`
* `PaperLib.MeasureTheory.regularDomain_eq_of_isGenInvPair`,
  `PaperLib.MeasureTheory.massInterval_eq_of_isGenInvPair`,
  `PaperLib.MeasureTheory.supportInterval_eq_closure_interior_preimage_of_nonempty`,
  `PaperLib.MeasureTheory.supportInterval_eq_closure_massInterval_of_nonempty`,
  `PaperLib.MeasureTheory.eq_iInf_of_mem_regularDomain_lt`,
  `PaperLib.MeasureTheory.eq_iSup_of_mem_regularDomain_lt`,
  `PaperLib.MeasureTheory.eq_of_le_of_compl_supportInterval`,
  `PaperLib.MeasureTheory.realRestrict_eq_on_compl_supportInterval`

## References

* P. Embrechts and M. Hofert, *A note on generalized inverses*, Math. Methods Oper. Res. 77 (2013),
  423–432.
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer, 1999,
  Chapter 0, §4.
-/

public section
open Filter Set TopologicalSpace Topology MeasureTheory
namespace PaperLib.MeasureTheory
section Helpers

private lemma ereal_le_coe_iff_forall_lt {a : EReal} {x : ℝ} :
    a ≤ (x : EReal) ↔ ∀ y : ℝ, x < y → a < (y : EReal) :=
  ⟨fun h _ hy ↦ h.trans_lt (EReal.coe_lt_coe_iff.mpr hy), fun h ↦ by_contra fun hlt ↦
    let ⟨y, hxy, hya⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_of_not_ge hlt)
    (h y (EReal.coe_lt_coe_iff.mp hxy)).not_gt hya⟩

private lemma coe_le_ereal_iff_forall_lt {x : ℝ} {a : EReal} :
    (x : EReal) ≤ a ↔ ∀ y : ℝ, y < x → (y : EReal) < a :=
  ⟨fun h _ hy ↦ (EReal.coe_lt_coe_iff.mpr hy).trans_le h, fun h ↦ by_contra fun hlt ↦
    let ⟨y, hay, hyx⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_of_not_ge hlt)
    (h y (EReal.coe_lt_coe_iff.mp hyx)).not_gt hay⟩

private lemma ereal_eq_of_le_coe_iff {a b : EReal}
    (h : ∀ x : ℝ, a ≤ (x : EReal) ↔ b ≤ (x : EReal)) : a = b :=
  le_antisymm
    (le_of_not_gt fun hba ↦
      let ⟨x, hbx, hxa⟩ := EReal.lt_iff_exists_real_btwn.mp hba; hxa.not_ge ((h x).mpr hbx.le))
    (le_of_not_gt fun hab ↦
      let ⟨x, hax, hxb⟩ := EReal.lt_iff_exists_real_btwn.mp hab; hxb.not_ge ((h x).mp hax.le))

private lemma ereal_eq_of_coe_le_iff {a b : EReal}
    (h : ∀ x : ℝ, (x : EReal) ≤ a ↔ (x : EReal) ≤ b) : a = b :=
  le_antisymm
    (le_of_not_gt fun hba ↦
      let ⟨x, hbx, hxa⟩ := EReal.lt_iff_exists_real_btwn.mp hba; hbx.not_ge ((h x).mp hxa.le))
    (le_of_not_gt fun hab ↦
      let ⟨x, hax, hxb⟩ := EReal.lt_iff_exists_real_btwn.mp hab; hax.not_ge ((h x).mpr hxb.le))

private lemma exists_coe_eq_of_ne {a : EReal} (htop : a ≠ ⊤) (hbot : a ≠ ⊥) :
    ∃ r : ℝ, (r : EReal) = a := by lift a to ℝ using ⟨htop, hbot⟩ with r; exact ⟨r, rfl⟩

private lemma exists_coe_eq_of_le {a : EReal} {t₁ t₂ : ℝ} (h₁ : (t₁ : EReal) ≤ a)
    (h₂ : a ≤ (t₂ : EReal)) : ∃ r : ℝ, (r : EReal) = a ∧ t₁ ≤ r ∧ r ≤ t₂ := by
  lift a to ℝ using ⟨ne_of_lt (h₂.trans_lt (EReal.coe_lt_top t₂)),
    ne_of_gt ((EReal.bot_lt_coe t₁).trans_le h₁)⟩ with r
  exact ⟨r, rfl, EReal.coe_le_coe_iff.mp h₁, EReal.coe_le_coe_iff.mp h₂⟩

private lemma exists_lt_gt_mem_of_isOpen {s : Set ℝ} (hs : IsOpen s) {x : ℝ} (hx : x ∈ s) :
    ∃ u v : ℝ, u < x ∧ x < v ∧ u ∈ s ∧ v ∈ s := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hs x hx
  have hh : |ε| / 2 < ε := by rw [abs_of_pos hε]; linarith
  exact ⟨x - ε / 2, x + ε / 2, by linarith, by linarith,
    hb (by simp [Metric.mem_ball, hh]), hb (by simp [Metric.mem_ball, hh])⟩

private lemma closure_ereal_Ioo_eq_Icc {a b : EReal}
    (hne : {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b}.Nonempty) :
    closure {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b} =
      {x : ℝ | a ≤ (x : EReal) ∧ (x : EReal) ≤ b} := by
  refine Subset.antisymm (closure_minimal (fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩)
    (isClosed_Icc.preimage continuous_coe_real_ereal)) ?_
  obtain ⟨x₀, hx₀⟩ := hne; intro x hx; rw [Metric.mem_closure_iff]; intro ε hε
  rcases lt_trichotomy x x₀ with h | rfl | h
  · let δ := min ((x₀ - x) / 2) (ε / 2); have hδ : 0 < δ := by positivity
    refine ⟨x + δ, ⟨hx.1.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith)),
      (EReal.coe_lt_coe_iff.mpr (by linarith [min_le_left ((x₀ - x) / 2) (ε / 2)])).trans hx₀.2⟩,
      by rw [Real.dist_eq, abs_of_neg (by linarith)]
         linarith [min_le_right ((x₀ - x) / 2) (ε / 2)]⟩
  · exact ⟨x, hx₀, by simp [hε]⟩
  · let δ := min ((x - x₀) / 2) (ε / 2); have hδ : 0 < δ := by positivity
    refine ⟨x - δ, ⟨hx₀.1.trans (EReal.coe_lt_coe_iff.mpr
        (by linarith [min_le_left ((x - x₀) / 2) (ε / 2)])),
      (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le hx.2⟩, by
      rw [Real.dist_eq, show x - (x - δ) = δ by ring, abs_of_pos hδ]
      linarith [min_le_right ((x - x₀) / 2) (ε / 2)]⟩

end Helpers

/-! ### Left/right versions and equivalence classes (`IsMonotoneVersion`) -/

section Versions

/-- Left-continuous version `G_l(x) = sup_{y < x} G(y)` of `G : ℝ → EReal`. -/
noncomputable def leftVersion (G : ℝ → EReal) (x : ℝ) : EReal := sSup (G '' Set.Iio x)

/-- Right-continuous version `G_r(x) = inf_{y > x} G(y)` of `G : ℝ → EReal`. -/
noncomputable def rightVersion (G : ℝ → EReal) (x : ℝ) : EReal := sInf (G '' Set.Ioi x)

theorem leftVersion_def (G : ℝ → EReal) : leftVersion G = fun x ↦ sSup (G '' Set.Iio x) := (rfl)

theorem leftVersion_apply (G : ℝ → EReal) (x : ℝ) : leftVersion G x = sSup (G '' Set.Iio x) := (rfl)

theorem rightVersion_def (G : ℝ → EReal) : rightVersion G = fun x ↦ sInf (G '' Set.Ioi x) := (rfl)

theorem rightVersion_apply (G : ℝ → EReal) (x : ℝ) :
    rightVersion G x = sInf (G '' Set.Ioi x) := (rfl)

/-- For every `G : ℝ → EReal`, `PaperLib.MeasureTheory.leftVersion G` is monotone. -/
theorem monotone_leftVersion (G : ℝ → EReal) : Monotone (leftVersion G) := fun _ _ hxy ↦ by
  rw [leftVersion_apply, leftVersion_apply]; exact sSup_le_sSup (image_mono (Iio_subset_Iio hxy))

/-- For every `G : ℝ → EReal`, `PaperLib.MeasureTheory.rightVersion G` is monotone. -/
theorem monotone_rightVersion (G : ℝ → EReal) : Monotone (rightVersion G) := fun _ _ hxy ↦ by
  rw [rightVersion_apply, rightVersion_apply]; exact sInf_le_sInf (image_mono (Ioi_subset_Ioi hxy))

/-- Monotonicity of `leftVersion` as an operator on functions `ℝ → EReal`. -/
theorem leftVersion_mono {G F : ℝ → EReal} (h : G ≤ F) : leftVersion G ≤ leftVersion F := fun _ ↦ by
  rw [leftVersion_apply, leftVersion_apply]
  exact sSup_le fun _ ⟨y, hy, hyG⟩ ↦ hyG ▸ (h y).trans (le_sSup (mem_image_of_mem F hy))

/-- Monotonicity of `rightVersion` as an operator on functions `ℝ → EReal`. -/
theorem rightVersion_mono {G F : ℝ → EReal} (h : G ≤ F) :
    rightVersion G ≤ rightVersion F := fun _ ↦ by
  rw [rightVersion_apply, rightVersion_apply]
  exact le_sInf fun _ ⟨y, hy, hyF⟩ ↦ hyF ▸ (sInf_le (mem_image_of_mem G hy)).trans (h y)

/-- For any `G : ℝ → EReal` and `x < y`, `rightVersion G x ≤ leftVersion G y`. -/
theorem rightVersion_le_leftVersion_of_lt (G : ℝ → EReal) {x y : ℝ} (hxy : x < y) :
    rightVersion G x ≤ leftVersion G y := by
  obtain ⟨z, hxz, hzy⟩ := exists_between hxy; rw [rightVersion_apply, leftVersion_apply]
  exact (sInf_le (mem_image_of_mem G hxz)).trans (le_sSup (mem_image_of_mem G hzy))

/-- For a monotone function `G : ℝ → EReal`, `leftVersion G ≤ G`. -/
theorem leftVersion_le {G : ℝ → EReal} (hG : Monotone G) :
    leftVersion G ≤ G := fun _ ↦ by
  rw [leftVersion_apply]; exact sSup_le fun _ ⟨_, hy, hyG⟩ ↦ hyG ▸ hG (le_of_lt hy)

/-- For a monotone function `G : ℝ → EReal`, `G ≤ rightVersion G`. -/
theorem le_rightVersion {G : ℝ → EReal} (hG : Monotone G) :
    G ≤ rightVersion G := fun _ ↦ by
  rw [rightVersion_apply]; exact le_sInf fun _ ⟨_, hy, hyG⟩ ↦ hyG ▸ hG (le_of_lt hy)

/-- For any `G : ℝ → EReal` and `x < y`, `G x ≤ leftVersion G y`. -/
theorem le_leftVersion_of_lt {G : ℝ → EReal} {x y : ℝ}
    (hxy : x < y) : G x ≤ leftVersion G y := by rw [leftVersion_apply]; exact le_sSup ⟨x, hxy, rfl⟩

/-- For any `G : ℝ → EReal` and `x < y`, `rightVersion G x ≤ G y`. -/
theorem rightVersion_le_of_lt {G : ℝ → EReal} {x y : ℝ}
    (hxy : x < y) : rightVersion G x ≤ G y := by
  rw [rightVersion_apply]; exact sInf_le ⟨y, hxy, rfl⟩

/-- A monotone function `G : ℝ → EReal` approaches `leftVersion G x` from the left. -/
theorem tendsto_nhdsLT_leftVersion {G : ℝ → EReal} (hG : Monotone G) (x : ℝ) :
    Tendsto G (𝓝[<] x) (𝓝 (leftVersion G x)) := by rw [leftVersion_apply]; exact hG.tendsto_nhdsLT x

/-- A monotone function `G : ℝ → EReal` approaches `rightVersion G x` from the right. -/
theorem tendsto_nhdsGT_rightVersion {G : ℝ → EReal} (hG : Monotone G) (x : ℝ) :
    Tendsto G (𝓝[>] x) (𝓝 (rightVersion G x)) := by
  rw [rightVersion_apply]; exact hG.tendsto_nhdsGT x

/-- Idempotence of `PaperLib.MeasureTheory.leftVersion`. -/
@[simp, grind =] theorem leftVersion_leftVersion (G : ℝ → EReal) :
    leftVersion (leftVersion G) = leftVersion G := by
  ext x; rw [leftVersion_apply]
  refine le_antisymm (sSup_le fun _ ⟨_, hy, hyL⟩ ↦ hyL ▸ monotone_leftVersion G (le_of_lt hy))
    (sSup_le fun _ ⟨z, hz, hzG⟩ ↦ ?_)
  obtain ⟨y, hzy, hyx⟩ := exists_between hz
  exact hzG ▸ (le_sSup (mem_image_of_mem G hzy)).trans
    (le_sSup (mem_image_of_mem (leftVersion G) hyx))

/-- Idempotence of `PaperLib.MeasureTheory.rightVersion`. -/
@[simp, grind =] theorem rightVersion_rightVersion (G : ℝ → EReal) :
    rightVersion (rightVersion G) = rightVersion G := by
  ext x; rw [rightVersion_apply]
  refine le_antisymm (le_sInf fun _ ⟨z, hz, hzG⟩ ↦ ?_)
    (le_sInf fun _ ⟨_, hy, hyR⟩ ↦ hyR ▸ monotone_rightVersion G (le_of_lt hy))
  obtain ⟨y, hxy, hyz⟩ := exists_between hz
  exact hzG ▸ (sInf_le (mem_image_of_mem (rightVersion G) hxy)).trans
    (sInf_le (mem_image_of_mem G hyz))

/-- Left version of the right version recovers the left version for monotone `G`. -/
theorem leftVersion_rightVersion {G : ℝ → EReal} (hG : Monotone G) :
    leftVersion (rightVersion G) = leftVersion G :=
  le_antisymm (fun _ ↦ by rw [leftVersion_apply]; exact sSup_le fun _ ⟨_, hy, hyr⟩ ↦
    hyr ▸ rightVersion_le_leftVersion_of_lt G hy) (leftVersion_mono (le_rightVersion hG))

/-- Right version of the left version recovers the right version for monotone `G`. -/
theorem rightVersion_leftVersion {G : ℝ → EReal} (hG : Monotone G) :
    rightVersion (leftVersion G) = rightVersion G :=
  le_antisymm (rightVersion_mono (leftVersion_le hG)) (fun _ ↦ by
    rw [rightVersion_apply]
    exact le_sInf fun _ ⟨_, hy, hyl⟩ ↦ hyl ▸ rightVersion_le_leftVersion_of_lt G hy)

/-- A monotone function `G : ℝ → EReal` has at most countably many jump points. -/
theorem countable_leftVersion_lt_rightVersion {G : ℝ → EReal} (hG : Monotone G) :
    {x : ℝ | leftVersion G x < rightVersion G x}.Countable := by
  refine hG.countable_not_continuousAt.mono ?_; intro x hx hcont
  exact hx.ne ((tendsto_nhds_unique (tendsto_nhdsLT_leftVersion hG x)
    hcont.continuousWithinAt).trans
    (tendsto_nhds_unique (tendsto_nhdsGT_rightVersion hG x) hcont.continuousWithinAt).symm)

/-- For any `G : ℝ → EReal`, `leftVersion G` is left-continuous everywhere. -/
theorem continuousWithinAt_Iio_leftVersion (G : ℝ → EReal)
    (x : ℝ) : ContinuousWithinAt (leftVersion G) (Set.Iio x) x := by
  have h := tendsto_nhdsLT_leftVersion (monotone_leftVersion G) x
  rwa [leftVersion_leftVersion] at h

/-- For any `G : ℝ → EReal`, `rightVersion G` is right-continuous everywhere. -/
theorem continuousWithinAt_Ioi_rightVersion (G : ℝ → EReal)
    (x : ℝ) : ContinuousWithinAt (rightVersion G) (Set.Ioi x) x := by
  have h := tendsto_nhdsGT_rightVersion (monotone_rightVersion G) x
  rwa [rightVersion_rightVersion] at h

/-- Predicate asserting that `F : ℝ → EReal` is a monotone version of `G : ℝ → EReal`. -/
def IsMonotoneVersion (G F : ℝ → EReal) : Prop :=
  Monotone F ∧ leftVersion G ≤ F ∧ F ≤ rightVersion G

@[grind =] theorem isMonotoneVersion_iff (G F : ℝ → EReal) :
    IsMonotoneVersion G F ↔ Monotone F ∧ leftVersion G ≤ F ∧ F ≤ rightVersion G := by rfl

/-- Every monotone version `F` of `G` has the same `leftVersion` as `G`. -/
theorem leftVersion_eq_of_isMonotoneVersion {G F : ℝ → EReal} (h : IsMonotoneVersion G F) :
    leftVersion F = leftVersion G := by
  rw [isMonotoneVersion_iff] at h
  refine le_antisymm (fun _ ↦ by
    rw [leftVersion_apply]
    exact sSup_le fun _ ⟨_, hy, hyF⟩ ↦
      hyF ▸ (h.2.2 _).trans (rightVersion_le_leftVersion_of_lt G hy))
    (by simpa only [leftVersion_leftVersion] using leftVersion_mono h.2.1)

/-- Every monotone version `F` of `G` has the same `rightVersion` as `G`. -/
theorem rightVersion_eq_of_isMonotoneVersion {G F : ℝ → EReal} (h : IsMonotoneVersion G F) :
    rightVersion F = rightVersion G := by
  rw [isMonotoneVersion_iff] at h
  refine le_antisymm (by simpa only [rightVersion_rightVersion] using rightVersion_mono h.2.2)
    (fun _ ↦ by rw [rightVersion_apply]; exact le_sInf fun _ ⟨_, hy, hyF⟩ ↦
      hyF ▸ (rightVersion_le_leftVersion_of_lt G hy).trans (h.2.1 _))

/-- Reflexivity of `PaperLib.MeasureTheory.IsMonotoneVersion` on monotone functions. -/
theorem IsMonotoneVersion.refl {G : ℝ → EReal} (hG : Monotone G) : IsMonotoneVersion G G :=
  (isMonotoneVersion_iff G G).mpr ⟨hG, leftVersion_le hG, le_rightVersion hG⟩

/-- Symmetry of `PaperLib.MeasureTheory.IsMonotoneVersion` when the base function is monotone. -/
theorem IsMonotoneVersion.symm {G F : ℝ → EReal} (hG : Monotone G) (h : IsMonotoneVersion G F) :
    IsMonotoneVersion F G :=
  (isMonotoneVersion_iff F G).mpr ⟨hG, (leftVersion_eq_of_isMonotoneVersion h).symm ▸
    leftVersion_le hG, (rightVersion_eq_of_isMonotoneVersion h).symm ▸ le_rightVersion hG⟩

/-- Transitivity of `PaperLib.MeasureTheory.IsMonotoneVersion`. -/
theorem IsMonotoneVersion.trans {G F K : ℝ → EReal} (h₁ : IsMonotoneVersion G F)
    (h₂ : IsMonotoneVersion F K) : IsMonotoneVersion G K := by
  have hl := leftVersion_eq_of_isMonotoneVersion h₁
  have hr := rightVersion_eq_of_isMonotoneVersion h₁
  rw [isMonotoneVersion_iff] at h₂ ⊢; exact ⟨h₂.1, hl.symm.le.trans h₂.2.1, h₂.2.2.trans hr.le⟩

/-- For monotone `G`, `leftVersion G` is a monotone version of `G`. -/
theorem isMonotoneVersion_leftVersion {G : ℝ → EReal} (hG : Monotone G) :
    IsMonotoneVersion G (leftVersion G) :=
  (isMonotoneVersion_iff G _).mpr
    ⟨monotone_leftVersion G, le_rfl, (leftVersion_le hG).trans (le_rightVersion hG)⟩

/-- For monotone `G`, `rightVersion G` is a monotone version of `G`. -/
theorem isMonotoneVersion_rightVersion {G : ℝ → EReal} (hG : Monotone G) :
    IsMonotoneVersion G (rightVersion G) :=
  (isMonotoneVersion_iff G _).mpr
    ⟨monotone_rightVersion G, (leftVersion_le hG).trans (le_rightVersion hG), le_rfl⟩

/-- Any monotone version `F` of a monotone function `G` agrees with `G` Lebesgue-a.e. -/
theorem ae_eq_of_isMonotoneVersion {G F : ℝ → EReal} (hG : Monotone G)
    (h : IsMonotoneVersion G F) : F =ᵐ[volume] G := by
  rw [isMonotoneVersion_iff] at h
  filter_upwards [(countable_leftVersion_lt_rightVersion hG).ae_notMem volume] with x hx
  have hrl := not_lt.mp hx; exact le_antisymm ((h.2.2 x).trans (hrl.trans (leftVersion_le hG x)))
    ((le_rightVersion hG x).trans (hrl.trans (h.2.1 x)))

end Versions

/-! ### Generalized inverses, Galois connections, and `IsGenInvPair` -/

section GenInv

/-- Lower generalized inverse `G⁻(t) = inf {x ∈ ℝ | t ≤ G(x)}` in `EReal`. -/
noncomputable def leftGenInv (G : ℝ → EReal) (t : ℝ) : EReal :=
  sInf ((↑) '' {x : ℝ | (t : EReal) ≤ G x})

/-- Upper generalized inverse `G⁺(t) = sup {x ∈ ℝ | G(x) ≤ t}` in `EReal`. -/
noncomputable def rightGenInv (G : ℝ → EReal) (t : ℝ) : EReal :=
  sSup ((↑) '' {x : ℝ | G x ≤ (t : EReal)})

theorem leftGenInv_def (G : ℝ → EReal) :
    leftGenInv G = fun t : ℝ ↦ sInf ((↑) '' {x : ℝ | (t : EReal) ≤ G x}) := (rfl)

theorem leftGenInv_apply (G : ℝ → EReal) (t : ℝ) :
    leftGenInv G t = sInf ((↑) '' {x : ℝ | (t : EReal) ≤ G x}) := (rfl)

theorem rightGenInv_def (G : ℝ → EReal) :
    rightGenInv G = fun t : ℝ ↦ sSup ((↑) '' {x : ℝ | G x ≤ (t : EReal)}) := (rfl)

theorem rightGenInv_apply (G : ℝ → EReal) (t : ℝ) :
    rightGenInv G t = sSup ((↑) '' {x : ℝ | G x ≤ (t : EReal)}) := (rfl)

/-- For every `G : ℝ → EReal`, `PaperLib.MeasureTheory.leftGenInv G` is monotone. -/
theorem monotone_leftGenInv (G : ℝ → EReal) : Monotone (leftGenInv G) := fun _ _ hst ↦ by
  rw [leftGenInv_apply, leftGenInv_apply]
  exact sInf_le_sInf (image_mono fun _ hx ↦ (EReal.coe_le_coe_iff.mpr hst).trans hx)

/-- For every `G : ℝ → EReal`, `PaperLib.MeasureTheory.rightGenInv G` is monotone. -/
theorem monotone_rightGenInv (G : ℝ → EReal) : Monotone (rightGenInv G) := fun _ _ hst ↦ by
  rw [rightGenInv_apply, rightGenInv_apply]
  exact sSup_le_sSup (image_mono fun _ hx ↦ hx.trans (EReal.coe_le_coe_iff.mpr hst))

/-- For any `G : ℝ → EReal`, `leftGenInv G ≤ rightGenInv G`. -/
theorem leftGenInv_le_rightGenInv {G : ℝ → EReal} :
    leftGenInv G ≤ rightGenInv G := by
  intro t; rw [leftGenInv_apply, rightGenInv_apply]; refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨x, hrx, hxl⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  rcases le_total (G x) (t : EReal) with hx_le | hx_ge
  · exact hrx.not_ge (le_sSup (mem_image_of_mem ((↑) : ℝ → EReal) hx_le))
  · exact hxl.not_ge (sInf_le (mem_image_of_mem ((↑) : ℝ → EReal) hx_ge))

/-- Galois connection between `leftVersion G` and `rightGenInv G` for monotone `G`. -/
theorem leftVersion_le_iff_le_rightGenInv {G : ℝ → EReal} (hG : Monotone G)
    (x t : ℝ) : leftVersion G x ≤ (t : EReal) ↔ (x : EReal) ≤ rightGenInv G t := by
  rw [rightGenInv_apply]
  refine ⟨fun h ↦ le_of_not_gt fun hlt ↦ ?_, fun h ↦ by
    rw [leftVersion_apply]; refine sSup_le ?_; rintro _ ⟨y, hy, rfl⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, hyz⟩ := lt_sSup_iff.mp ((EReal.coe_lt_coe_iff.mpr hy).trans_le h)
    exact (hG (EReal.coe_lt_coe_iff.mp hyz).le).trans hz⟩
  obtain ⟨y, hry, hyx⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  exact hry.not_ge (le_sSup (mem_image_of_mem ((↑) : ℝ → EReal)
    ((le_leftVersion_of_lt (EReal.coe_lt_coe_iff.mp hyx)).trans h)))

/-- Strict Galois connection between `leftVersion G` and `rightGenInv G` for monotone `G`. -/
theorem lt_leftVersion_iff_rightGenInv_lt {G : ℝ → EReal} (hG : Monotone G)
    (x t : ℝ) : (t : EReal) < leftVersion G x ↔ rightGenInv G t < (x : EReal) := by
  simpa only [not_le] using (leftVersion_le_iff_le_rightGenInv hG x t).not

/-- Galois connection between `leftGenInv G` and `rightVersion G` for monotone `G`. -/
theorem leftGenInv_le_iff_le_rightVersion {G : ℝ → EReal} (hG : Monotone G)
    (t x : ℝ) : leftGenInv G t ≤ (x : EReal) ↔ (t : EReal) ≤ rightVersion G x := by
  rw [leftGenInv_apply]
  refine ⟨fun h ↦ by
    rw [rightVersion_apply]; refine le_sInf ?_; rintro _ ⟨y, hy, rfl⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, hzy⟩ := sInf_lt_iff.mp (h.trans_lt (EReal.coe_lt_coe_iff.mpr hy))
    exact hz.trans (hG (EReal.coe_lt_coe_iff.mp hzy).le),
    fun h ↦ le_of_not_gt fun hlt ↦ ?_⟩
  obtain ⟨y, hxy, hyl⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  exact hyl.not_ge (sInf_le (mem_image_of_mem ((↑) : ℝ → EReal)
    (h.trans (rightVersion_le_of_lt (EReal.coe_lt_coe_iff.mp hxy)))))

/-- Strict Galois connection between `leftGenInv G` and `rightVersion G` for monotone `G`. -/
theorem lt_leftGenInv_iff_rightVersion_lt {G : ℝ → EReal} (hG : Monotone G)
    (t x : ℝ) : (x : EReal) < leftGenInv G t ↔ rightVersion G x < (t : EReal) := by
  simpa only [not_le] using (leftGenInv_le_iff_le_rightVersion hG t x).not

/-- For monotone `G`, `leftGenInv G` is the left-continuous version of `rightGenInv G`. -/
theorem leftGenInv_eq_leftVersion_rightGenInv {G : ℝ → EReal} (hG : Monotone G) :
    leftGenInv G = leftVersion (rightGenInv G) := by
  ext t; refine ereal_eq_of_le_coe_iff fun x ↦ ?_
  rw [leftGenInv_le_iff_le_rightVersion hG, ← rightVersion_leftVersion hG, leftVersion_apply,
    sSup_le_iff, rightVersion_apply, le_sInf_iff]
  simp only [mem_image, mem_Iio, mem_Ioi, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨fun h s hs ↦ ereal_le_coe_iff_forall_lt.mpr fun y hy ↦
      (lt_leftVersion_iff_rightGenInv_lt hG y s).mp ((coe_le_ereal_iff_forall_lt.mp (h y hy)) s hs),
    fun h y hy ↦ coe_le_ereal_iff_forall_lt.mpr fun s hs ↦
      (lt_leftVersion_iff_rightGenInv_lt hG y s).mpr
        ((ereal_le_coe_iff_forall_lt.mp (h s hs)) y hy)⟩

/-- For monotone `G`, `rightGenInv G` is the right-continuous version of `leftGenInv G`. -/
theorem rightGenInv_eq_rightVersion_leftGenInv {G : ℝ → EReal} (hG : Monotone G) :
    rightGenInv G = rightVersion (leftGenInv G) := by
  ext t; refine ereal_eq_of_coe_le_iff fun x ↦ ?_
  rw [← leftVersion_le_iff_le_rightGenInv hG, ← leftVersion_rightVersion hG, rightVersion_apply,
    le_sInf_iff, leftVersion_apply, sSup_le_iff]
  simp only [mem_image, mem_Ioi, mem_Iio, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨fun h s hs ↦ coe_le_ereal_iff_forall_lt.mpr fun y hy ↦
      (lt_leftGenInv_iff_rightVersion_lt hG s y).mpr
        ((ereal_le_coe_iff_forall_lt.mp (h y hy)) s hs),
    fun h y hy ↦ ereal_le_coe_iff_forall_lt.mpr fun s hs ↦
      (lt_leftGenInv_iff_rightVersion_lt hG s y).mp
        ((coe_le_ereal_iff_forall_lt.mp (h s hs)) y hy)⟩

/-- Replacing a monotone function `G` by `rightVersion G` preserves `leftGenInv`. -/
theorem leftGenInv_rightVersion_eq {G : ℝ → EReal} (hG : Monotone G) :
    leftGenInv (rightVersion G) = leftGenInv G := by
  ext t; refine ereal_eq_of_le_coe_iff fun x ↦ ?_
  rw [leftGenInv_le_iff_le_rightVersion (monotone_rightVersion G), rightVersion_rightVersion,
    ← leftGenInv_le_iff_le_rightVersion hG]

/-- Replacing a monotone function `G` by `leftVersion G` preserves `rightGenInv`. -/
theorem rightGenInv_leftVersion_eq {G : ℝ → EReal} (hG : Monotone G) :
    rightGenInv (leftVersion G) = rightGenInv G := by
  ext t; refine ereal_eq_of_coe_le_iff fun x ↦ ?_
  rw [← leftVersion_le_iff_le_rightGenInv (monotone_leftVersion G), leftVersion_leftVersion,
    leftVersion_le_iff_le_rightGenInv hG]

/-- Involution law: `rightGenInv (rightGenInv G) = rightVersion G` for monotone `G`. -/
theorem rightGenInv_rightGenInv {G : ℝ → EReal} (hG : Monotone G) :
    rightGenInv (rightGenInv G) = rightVersion G := by
  ext x; refine ereal_eq_of_coe_le_iff fun t ↦ ?_
  rw [← leftVersion_le_iff_le_rightGenInv (monotone_rightGenInv G),
    ← leftGenInv_eq_leftVersion_rightGenInv hG, leftGenInv_le_iff_le_rightVersion hG]

/-- Involution law: `leftGenInv (leftGenInv G) = leftVersion G` for monotone `G`. -/
theorem leftGenInv_leftGenInv {G : ℝ → EReal} (hG : Monotone G) :
    leftGenInv (leftGenInv G) = leftVersion G := by
  ext x; refine ereal_eq_of_le_coe_iff fun t ↦ ?_
  rw [leftGenInv_le_iff_le_rightVersion (monotone_leftGenInv G),
    ← rightGenInv_eq_rightVersion_leftGenInv hG, ← leftVersion_le_iff_le_rightGenInv hG]

/-- Predicate asserting that `G, H : ℝ → EReal` form a generalized-inverse pair. -/
def IsGenInvPair (G H : ℝ → EReal) : Prop :=
  Monotone G ∧ Monotone H ∧ leftGenInv G ≤ H ∧ H ≤ rightGenInv G

@[grind =] theorem isGenInvPair_iff (G H : ℝ → EReal) :
    IsGenInvPair G H ↔ Monotone G ∧ Monotone H ∧ leftGenInv G ≤ H ∧ H ≤ rightGenInv G := by rfl

/-- In a generalized-inverse pair `(G, H)`, `leftVersion H = leftGenInv G`. -/
theorem IsGenInvPair.leftVersion_eq_leftGenInv {G H : ℝ → EReal} (h : IsGenInvPair G H) :
    leftVersion H = leftGenInv G := by
  rw [isGenInvPair_iff] at h
  refine le_antisymm (leftGenInv_eq_leftVersion_rightGenInv h.1 ▸ leftVersion_mono h.2.2.2) ?_
  simpa only [leftGenInv_eq_leftVersion_rightGenInv h.1, leftVersion_leftVersion] using
    leftVersion_mono h.2.2.1

/-- In a generalized-inverse pair `(G, H)`, `rightVersion H = rightGenInv G`. -/
theorem IsGenInvPair.rightVersion_eq_rightGenInv {G H : ℝ → EReal} (h : IsGenInvPair G H) :
    rightVersion H = rightGenInv G := by
  rw [isGenInvPair_iff] at h
  refine le_antisymm ?_ (rightGenInv_eq_rightVersion_leftGenInv h.1 ▸ rightVersion_mono h.2.2.1)
  simpa only [rightGenInv_eq_rightVersion_leftGenInv h.1, rightVersion_rightVersion] using
    rightVersion_mono h.2.2.2

/-- Symmetry of `PaperLib.MeasureTheory.IsGenInvPair`. -/
theorem IsGenInvPair.symm {G H : ℝ → EReal} (h : IsGenInvPair G H) : IsGenInvPair H G := by
  have hl := h.leftVersion_eq_leftGenInv; have hr := h.rightVersion_eq_rightGenInv
  rw [isGenInvPair_iff] at h ⊢; refine ⟨h.2.1, h.1, ?_, ?_⟩
  · rw [← leftGenInv_rightVersion_eq h.2.1, hr, rightGenInv_eq_rightVersion_leftGenInv h.1,
      leftGenInv_rightVersion_eq (monotone_leftGenInv G), leftGenInv_leftGenInv h.1]
    exact leftVersion_le h.1
  · rw [← rightGenInv_leftVersion_eq h.2.1, hl, leftGenInv_eq_leftVersion_rightGenInv h.1,
      rightGenInv_leftVersion_eq (monotone_rightGenInv G), rightGenInv_rightGenInv h.1]
    exact le_rightVersion h.1

/-- Replacing `G` and `H` by monotone versions preserves `PaperLib.MeasureTheory.IsGenInvPair`. -/
theorem IsGenInvPair.of_isMonotoneVersion {G G' H H' : ℝ → EReal}
    (hGH : IsGenInvPair G H) (hG : IsMonotoneVersion G G') (hH : IsMonotoneVersion H H') :
    IsGenInvPair G' H' := by
  have hGl := hGH.leftVersion_eq_leftGenInv; have hGr := hGH.rightVersion_eq_rightGenInv
  rw [isGenInvPair_iff] at hGH ⊢; rw [isMonotoneVersion_iff] at hG hH; refine ⟨hG.1, hH.1, ?_, ?_⟩
  · rw [← leftGenInv_rightVersion_eq hG.1, rightVersion_eq_of_isMonotoneVersion hG,
      leftGenInv_rightVersion_eq hGH.1, ← hGl, ← leftVersion_eq_of_isMonotoneVersion hH]
    exact leftVersion_le hH.1
  · rw [← rightGenInv_leftVersion_eq hG.1, leftVersion_eq_of_isMonotoneVersion hG,
      rightGenInv_leftVersion_eq hGH.1, ← hGr, ← rightVersion_eq_of_isMonotoneVersion hH]
    exact le_rightVersion hH.1

/-- Galois connection `G_l(x) ≤ t ↔ x ≤ H_r(t)` for `(G, H)`. -/
theorem IsGenInvPair.galois_le {G H : ℝ → EReal} (h : IsGenInvPair G H) (x t : ℝ) :
    leftVersion G x ≤ (t : EReal) ↔ (x : EReal) ≤ rightVersion H t := by
  rw [h.rightVersion_eq_rightGenInv]
  exact leftVersion_le_iff_le_rightGenInv ((isGenInvPair_iff G H).mp h).1 x t

/-- Strict Galois connection `t < G_l(x) ↔ H_r(t) < x` for `(G, H)`. -/
theorem IsGenInvPair.galois_lt {G H : ℝ → EReal} (h : IsGenInvPair G H) (x t : ℝ) :
    (t : EReal) < leftVersion G x ↔ rightVersion H t < (x : EReal) := by
  rw [h.rightVersion_eq_rightGenInv]
  exact lt_leftVersion_iff_rightGenInv_lt ((isGenInvPair_iff G H).mp h).1 x t

/-- Dual Galois connection `H_l(t) ≤ x ↔ t ≤ G_r(x)` for `(G, H)`. -/
theorem IsGenInvPair.galois_le' {G H : ℝ → EReal} (h : IsGenInvPair G H) (t x : ℝ) :
    leftVersion H t ≤ (x : EReal) ↔ (t : EReal) ≤ rightVersion G x := h.symm.galois_le t x

/-- Dual strict Galois connection `x < H_l(t) ↔ G_r(x) < t` for `(G, H)`. -/
theorem IsGenInvPair.galois_lt' {G H : ℝ → EReal} (h : IsGenInvPair G H) (t x : ℝ) :
    (x : EReal) < leftVersion H t ↔ rightVersion G x < (t : EReal) := h.symm.galois_lt t x

end GenInv

/-! ### Regular domain, real restriction, and real extension -/

section RegularDomain

/-- Open regular finiteness domain `I_G = interior (G ⁻¹' Set.range (↑))` of `G : ℝ → EReal`. -/
def regularDomain (G : ℝ → EReal) : TopologicalSpace.Opens ℝ :=
  TopologicalSpace.Opens.interior (G ⁻¹' Set.range ((↑) : ℝ → EReal))

theorem regularDomain_def (G : ℝ → EReal) :
    regularDomain G = TopologicalSpace.Opens.interior (G ⁻¹' Set.range ((↑) : ℝ → EReal)) := (rfl)

theorem coe_regularDomain (G : ℝ → EReal) :
    (regularDomain G : Set ℝ) = interior (G ⁻¹' Set.range ((↑) : ℝ → EReal)) := (rfl)

theorem mem_regularDomain_iff (G : ℝ → EReal) (x : ℝ) :
    x ∈ regularDomain G ↔ x ∈ interior (G ⁻¹' Set.range ((↑) : ℝ → EReal)) := by rfl

/-- Every point of `PaperLib.MeasureTheory.regularDomain G` has finite `G x` value. -/
theorem mem_range_coe_of_mem_regularDomain {G : ℝ → EReal} {x : ℝ} (hx : x ∈ regularDomain G) :
    G x ∈ Set.range ((↑) : ℝ → EReal) := by
  rw [mem_regularDomain_iff] at hx
  exact interior_subset (s := G ⁻¹' Set.range ((↑) : ℝ → EReal)) hx

/-- For monotone `G`, `x ∈ regularDomain G` iff `G u ≠ ⊥` and `G s ≠ ⊤` for some `u < x < s`. -/
theorem mem_regularDomain_iff_exists_finite {G : ℝ → EReal} (hG : Monotone G) {x : ℝ} :
    x ∈ regularDomain G ↔ ∃ u s : ℝ, u < x ∧ x < s ∧ G u ≠ ⊥ ∧ G s ≠ ⊤ := by
  constructor
  · intro hx; obtain ⟨u, s, hux, hxs, hu, hs⟩ :=
      exists_lt_gt_mem_of_isOpen (regularDomain G).isOpen hx
    rcases mem_range_coe_of_mem_regularDomain hu with ⟨ru, hru⟩
    rcases mem_range_coe_of_mem_regularDomain hs with ⟨rs, hrs⟩
    exact ⟨u, s, hux, hxs, hru ▸ EReal.coe_ne_bot ru, hrs ▸ EReal.coe_ne_top rs⟩
  · rintro ⟨u, s, hux, hxs, hu, hs⟩; rw [mem_regularDomain_iff]
    exact mem_interior.mpr ⟨Set.Ioo u s, fun y hy ↦ exists_coe_eq_of_ne
      (ne_of_lt ((hG hy.2.le).trans_lt (lt_top_iff_ne_top.mpr hs)))
      (ne_of_gt ((bot_lt_iff_ne_bot.mpr hu).trans_le (hG hy.1.le))), isOpen_Ioo, ⟨hux, hxs⟩⟩

/-- For monotone `G : ℝ → EReal`, `(regularDomain G : Set ℝ)` is convex. -/
theorem convex_regularDomain {G : ℝ → EReal} (hG : Monotone G) :
    Convex ℝ (regularDomain G : Set ℝ) := by
  refine OrdConnected.convex ⟨fun x hx y hy z hz ↦ ?_⟩
  obtain ⟨u, _, hux, _, hu, _⟩ := (mem_regularDomain_iff_exists_finite hG).mp hx
  obtain ⟨_, s, _, hys, _, hs⟩ := (mem_regularDomain_iff_exists_finite hG).mp hy
  exact (mem_regularDomain_iff_exists_finite hG).mpr
    ⟨u, s, hux.trans_le hz.1, hz.2.trans_lt hys, hu, hs⟩

private lemma regularDomain_le_of_isMonotoneVersion {G F : ℝ → EReal} (hG : Monotone G)
    (h : IsMonotoneVersion G F) : regularDomain G ≤ regularDomain F := by
  rw [isMonotoneVersion_iff] at h; intro x hx
  obtain ⟨u, s, hux, hxs, hu, hs⟩ := (mem_regularDomain_iff_exists_finite hG).mp hx
  obtain ⟨u', huu', hu'x⟩ := exists_between hux; obtain ⟨s', hxs', hs's⟩ := exists_between hxs
  exact (mem_regularDomain_iff_exists_finite h.1).mpr ⟨u', s', hu'x, hxs',
    ne_of_gt ((bot_lt_iff_ne_bot.mpr hu).trans_le
      ((le_leftVersion_of_lt huu').trans (h.2.1 u'))),
    ne_of_lt (((h.2.2 s').trans (rightVersion_le_of_lt hs's)).trans_lt
      (lt_top_iff_ne_top.mpr hs))⟩

/-- Any monotone version `F` of a monotone function `G` has the same `regularDomain` as `G`. -/
theorem regularDomain_eq_of_isMonotoneVersion {G F : ℝ → EReal} (hG : Monotone G)
    (h : IsMonotoneVersion G F) : regularDomain F = regularDomain G :=
  le_antisymm
    (regularDomain_le_of_isMonotoneVersion ((isMonotoneVersion_iff G F).mp h).1 (h.symm hG))
    (regularDomain_le_of_isMonotoneVersion hG h)

/-- Dual membership characterization of `regularDomain G` in terms of a generalized inverse `H`. -/
theorem mem_regularDomain_iff_of_isGenInvPair {G H : ℝ → EReal} (hGH : IsGenInvPair G H)
    {x : ℝ} : x ∈ regularDomain G ↔ ∃ t₁ t₂ : ℝ, H t₁ < (x : EReal) ∧ (x : EReal) < H t₂ := by
  have hG := ((isGenInvPair_iff G H).mp hGH).1; have hH := ((isGenInvPair_iff G H).mp hGH).2.1
  rw [mem_regularDomain_iff_exists_finite hG]; constructor
  · rintro ⟨u, s, hux, hxs, hu, hs⟩
    obtain ⟨u', huu', hu'x⟩ := exists_between hux; obtain ⟨s', hxs', hs's⟩ := exists_between hxs
    obtain ⟨t₁, _, ht₁⟩ := EReal.lt_iff_exists_real_btwn.mp (bot_lt_iff_ne_bot.mpr hu)
    obtain ⟨t₂, ht₂, _⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_top_iff_ne_top.mpr hs)
    exact ⟨t₁, t₂, (le_rightVersion hH t₁).trans_lt (((hGH.galois_lt u' t₁).mp
      (ht₁.trans_le (le_leftVersion_of_lt huu'))).trans (EReal.coe_lt_coe_iff.mpr hu'x)),
      ((EReal.coe_lt_coe_iff.mpr hxs').trans ((hGH.galois_lt' t₂ s').mpr
        ((rightVersion_le_of_lt hs's).trans_lt ht₂))).trans_le (leftVersion_le hH t₂)⟩
  · rintro ⟨t₁, t₂, ht₁, ht₂⟩
    obtain ⟨u, hu₁, hux⟩ := EReal.lt_iff_exists_real_btwn.mp ht₁
    obtain ⟨s, hxs, hs₂⟩ := EReal.lt_iff_exists_real_btwn.mp ht₂
    obtain ⟨u', huu', hu'x⟩ := exists_between (EReal.coe_lt_coe_iff.mp hux)
    obtain ⟨s', hxs', hs's⟩ := exists_between (EReal.coe_lt_coe_iff.mp hxs)
    exact ⟨u', s', hu'x, hxs',
      ne_of_gt ((EReal.bot_lt_coe t₁).trans_le (((hGH.galois_le' t₁ u).mp
        ((leftVersion_le hH t₁).trans hu₁.le)).trans (rightVersion_le_of_lt huu'))),
      ne_of_lt (((le_leftVersion_of_lt hs's).trans ((hGH.galois_le s t₂).mpr
        (hs₂.le.trans (le_rightVersion hH t₂)))).trans_lt (EReal.coe_lt_top t₂))⟩

/-- Representation of `(regularDomain G : Set ℝ)` as `(⨅ t, H t, ⨆ t, H t)` for `(G, H)`. -/
theorem regularDomain_eq_of_isGenInvPair {G H : ℝ → EReal} (hGH : IsGenInvPair G H) :
    (regularDomain G : Set ℝ) =
      {x : ℝ | (⨅ t : ℝ, H t) < (x : EReal) ∧ (x : EReal) < (⨆ t : ℝ, H t)} := by
  ext x; simp only [SetLike.mem_coe, mem_regularDomain_iff_of_isGenInvPair hGH, iInf_lt_iff,
    lt_iSup_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨t₁, t₂, h₁, h₂⟩ ↦ ⟨⟨t₁, h₁⟩, ⟨t₂, h₂⟩⟩, fun ⟨⟨t₁, h₁⟩, ⟨t₂, h₂⟩⟩ ↦ ⟨t₁, t₂, h₁, h₂⟩⟩

/-- Shifting `G : ℝ → EReal` by a finite real constant preserves
`PaperLib.MeasureTheory.regularDomain`. -/
@[simp] theorem regularDomain_add_const (G : ℝ → EReal) (c : ℝ) :
    regularDomain (fun x ↦ G x + (c : EReal)) = regularDomain G := by
  ext x
  suffices hpre : (fun x ↦ G x + (c : EReal)) ⁻¹' Set.range ((↑) : ℝ → EReal) =
      G ⁻¹' Set.range ((↑) : ℝ → EReal) by
    simp only [SetLike.mem_coe, mem_regularDomain_iff, hpre]
  ext y; simp only [Set.mem_preimage, Set.mem_range]
  exact ⟨fun ⟨r, hr⟩ ↦ exists_coe_eq_of_ne (fun h ↦ by simp [h] at hr) (fun h ↦ by simp [h] at hr),
    fun ⟨r, hr⟩ ↦ ⟨r + c, by rw [← hr, EReal.coe_add]⟩⟩

/-- Real-valued restriction `x ↦ (G x).toReal` of an extended-real function `G : ℝ → EReal`. -/
noncomputable def realRestrict (G : ℝ → EReal) (x : ℝ) : ℝ := (G x).toReal

theorem realRestrict_def (G : ℝ → EReal) : realRestrict G = fun x ↦ (G x).toReal := (rfl)

theorem realRestrict_apply (G : ℝ → EReal) (x : ℝ) : realRestrict G x = (G x).toReal := (rfl)

@[simp] theorem coe_realRestrict_of_mem_regularDomain {G : ℝ → EReal} {x : ℝ}
    (hx : x ∈ regularDomain G) : (realRestrict G x : EReal) = G x := by
  obtain ⟨r, hr⟩ := mem_range_coe_of_mem_regularDomain hx
  rw [realRestrict_apply, ← hr, EReal.toReal_coe]

/-- For monotone `G : ℝ → EReal`, `realRestrict G` is monotone on `regularDomain G`. -/
theorem monotoneOn_realRestrict {G : ℝ → EReal} (hG : Monotone G) :
    MonotoneOn (realRestrict G) (regularDomain G : Set ℝ) := fun _ hx _ hy hxy ↦ by
  rw [← EReal.coe_le_coe_iff, coe_realRestrict_of_mem_regularDomain hx,
    coe_realRestrict_of_mem_regularDomain hy]
  exact hG hxy

/-- On `regularDomain G`, `realRestrict G` tends from the left to
`realRestrict (leftVersion G) x`. -/
theorem tendsto_nhdsLT_realRestrict {G : ℝ → EReal} (hG : Monotone G) {x : ℝ}
    (hx : x ∈ regularDomain G) :
    Tendsto (realRestrict G) (𝓝[<] x) (𝓝 (realRestrict (leftVersion G) x)) := by
  refine EReal.tendsto_coe.mp ?_
  rw [coe_realRestrict_of_mem_regularDomain
    (regularDomain_eq_of_isMonotoneVersion hG (isMonotoneVersion_leftVersion hG) ▸ hx)]
  refine (tendsto_nhdsLT_leftVersion hG x).congr' ?_
  filter_upwards [nhdsWithin_le_nhds ((regularDomain G).isOpen.mem_nhds hx)] with y hy
  exact (coe_realRestrict_of_mem_regularDomain hy).symm

/-- On `regularDomain G`, `realRestrict G` tends from the right to
`realRestrict (rightVersion G) x`. -/
theorem tendsto_nhdsGT_realRestrict {G : ℝ → EReal} (hG : Monotone G) {x : ℝ}
    (hx : x ∈ regularDomain G) :
    Tendsto (realRestrict G) (𝓝[>] x) (𝓝 (realRestrict (rightVersion G) x)) := by
  refine EReal.tendsto_coe.mp ?_
  rw [coe_realRestrict_of_mem_regularDomain
    (regularDomain_eq_of_isMonotoneVersion hG (isMonotoneVersion_rightVersion hG) ▸ hx)]
  refine (tendsto_nhdsGT_rightVersion hG x).congr' ?_
  filter_upwards [nhdsWithin_le_nhds ((regularDomain G).isOpen.mem_nhds hx)] with y hy
  exact (coe_realRestrict_of_mem_regularDomain hy).symm

/-- On `regularDomain G`, `Function.leftLim (realRestrict G) x = realRestrict (leftVersion G) x`. -/
theorem leftVersion_realRestrict {G : ℝ → EReal} (hG : Monotone G) {x : ℝ}
    (hx : x ∈ regularDomain G) :
    Function.leftLim (realRestrict G) x = realRestrict (leftVersion G) x :=
  leftLim_eq_of_tendsto (tendsto_nhdsLT_realRestrict hG hx)

/-- On `regularDomain G`,
`Function.rightLim (realRestrict G) x = realRestrict (rightVersion G) x`. -/
theorem rightVersion_realRestrict {G : ℝ → EReal} (hG : Monotone G) {x : ℝ}
    (hx : x ∈ regularDomain G) :
    Function.rightLim (realRestrict G) x = realRestrict (rightVersion G) x :=
  rightLim_eq_of_tendsto (tendsto_nhdsGT_realRestrict hG hx)

/-- Canonical extended-real extension of `g : ℝ → ℝ` on `I ⊆ ℝ`. -/
noncomputable def realExtend (I : Set ℝ) (g : ℝ → ℝ) (x : ℝ) : EReal :=
  @ite EReal (x ∈ I) (Classical.propDecidable _) (g x : EReal)
    (@ite EReal (∀ y ∈ I, x ≤ y) (Classical.propDecidable _) ⊥ ⊤)

theorem realExtend_def (I : Set ℝ) (g : ℝ → ℝ) :
    realExtend I g = fun x ↦ @ite EReal (x ∈ I) (Classical.propDecidable _) (g x : EReal)
      (@ite EReal (∀ y ∈ I, x ≤ y) (Classical.propDecidable _) ⊥ ⊤) := (rfl)

theorem realExtend_apply (I : Set ℝ) (g : ℝ → ℝ) (x : ℝ) :
    realExtend I g x = @ite EReal (x ∈ I) (Classical.propDecidable _) (g x : EReal)
      (@ite EReal (∀ y ∈ I, x ≤ y) (Classical.propDecidable _) ⊥ ⊤) := (rfl)

@[simp] theorem realExtend_of_mem (I : Set ℝ) (g : ℝ → ℝ) {x : ℝ} (hx : x ∈ I) :
    realExtend I g x = (g x : EReal) := by
  classical
  rw [realExtend_apply, ite_eq_left_iff]; exact fun h ↦ (h hx).elim

/-- Strictly to the left of `I`, `realExtend I g x = ⊥`. -/
theorem realExtend_of_notMem_forall_le (I : Set ℝ) (g : ℝ → ℝ) {x : ℝ} (hx : x ∉ I)
    (hle : ∀ y ∈ I, x ≤ y) : realExtend I g x = ⊥ := by
  classical
  rw [realExtend_apply, ite_eq_right_iff.mpr (fun h ↦ (hx h).elim),
    ite_eq_left_iff.mpr (fun h ↦ (h hle).elim)]

/-- To the right of `I`, `realExtend I g x = ⊤`. -/
theorem realExtend_of_notMem_exists_lt (I : Set ℝ) (g : ℝ → ℝ) {x : ℝ} (hx : x ∉ I)
    (hlt : ∃ y ∈ I, y < x) : realExtend I g x = ⊤ := by
  classical
  rw [realExtend_apply, ite_eq_right_iff.mpr (fun h ↦ (hx h).elim),
    ite_eq_right_iff.mpr (fun h ↦ by obtain ⟨y, hy, hyx⟩ := hlt; exact (hyx.not_ge (h y hy)).elim)]

/-- Extending `g` monotone on a convex set `I ⊆ ℝ` via `realExtend` yields a monotone function. -/
theorem monotone_realExtend {I : Set ℝ} {g : ℝ → ℝ} (hI : Convex ℝ I)
    (hg : MonotoneOn g I) : Monotone (realExtend I g) := by
  intro x y hxy; by_cases hx : x ∈ I <;> by_cases hy : y ∈ I
  · simp only [realExtend_of_mem I g hx, realExtend_of_mem I g hy, EReal.coe_le_coe_iff]
    exact hg hx hy hxy
  · rw [realExtend_of_notMem_exists_lt I g hy ⟨x, hx, lt_of_le_of_ne hxy (fun h ↦ hy (h ▸ hx))⟩]
    exact le_top
  · rw [realExtend_of_notMem_forall_le I g hx fun z hz ↦ by
      by_contra hzx; exact hx (hI.ordConnected.out hz hy ⟨(lt_of_not_ge hzx).le, hxy⟩)]
    exact bot_le
  · by_cases hxall : ∀ z ∈ I, x ≤ z
    · rw [realExtend_of_notMem_forall_le I g hx hxall]; exact bot_le
    · push Not at hxall; obtain ⟨z, hz, hzx⟩ := hxall
      rw [realExtend_of_notMem_exists_lt I g hy ⟨z, hz, hzx.trans_le hxy⟩]; exact le_top

@[simp] theorem regularDomain_realExtend {I : Set ℝ} (hI : IsOpen I) (g : ℝ → ℝ) :
    (regularDomain (realExtend I g) : Set ℝ) = I := by
  have hpre : realExtend I g ⁻¹' Set.range ((↑) : ℝ → EReal) = I := by
    ext x; simp only [Set.mem_preimage, Set.mem_range]; by_cases hx : x ∈ I
    · simp [hx]
    · by_cases hb : ∀ y ∈ I, x ≤ y
      · simp [hx, realExtend_of_notMem_forall_le I g hx hb]
      · push Not at hb; simp [hx, realExtend_of_notMem_exists_lt I g hx hb]
  rw [coe_regularDomain, hpre, hI.interior_eq]

@[simp] theorem realRestrict_realExtend {I : Set ℝ} (g : ℝ → ℝ) {x : ℝ} (hx : x ∈ I) :
    realRestrict (realExtend I g) x = g x := by simp [realRestrict_apply, hx]

end RegularDomain

/-! ### Mass interval and supporting interval -/

section MassAndSupport

/-- Open mass interval `M_G = interior (G ⁻¹' ((↑) '' I_H))` associated with `G, H : ℝ → EReal`. -/
def massInterval (G H : ℝ → EReal) : TopologicalSpace.Opens ℝ :=
  TopologicalSpace.Opens.interior (G ⁻¹' (((↑) : ℝ → EReal) '' (regularDomain H : Set ℝ)))

theorem massInterval_def (G H : ℝ → EReal) :
    massInterval G H =
      TopologicalSpace.Opens.interior (G ⁻¹' (((↑) : ℝ → EReal) '' (regularDomain H : Set ℝ))) :=
  (rfl)

theorem coe_massInterval (G H : ℝ → EReal) :
    (massInterval G H : Set ℝ) =
      interior (G ⁻¹' (((↑) : ℝ → EReal) '' (regularDomain H : Set ℝ))) := (rfl)

theorem mem_massInterval_iff (G H : ℝ → EReal) (x : ℝ) :
    x ∈ massInterval G H ↔
      x ∈ interior (G ⁻¹' (((↑) : ℝ → EReal) '' (regularDomain H : Set ℝ))) := by rfl

/-- `PaperLib.MeasureTheory.massInterval G H` is contained in
`PaperLib.MeasureTheory.regularDomain G`. -/
theorem massInterval_le_regularDomain (G H : ℝ → EReal) : massInterval G H ≤ regularDomain G := by
  intro x hx; rw [mem_massInterval_iff] at hx; rw [mem_regularDomain_iff]
  refine interior_mono (preimage_mono ?_) hx; rintro _ ⟨t, _, rfl⟩; exact ⟨t, rfl⟩

/-- For monotone `G, H : ℝ → EReal`, `(massInterval G H : Set ℝ)` is convex. -/
theorem convex_massInterval {G H : ℝ → EReal} (hG : Monotone G) (hH : Monotone H) :
    Convex ℝ (massInterval G H : Set ℝ) := by
  rw [coe_massInterval]
  have hord_I := (convex_regularDomain hH).ordConnected
  have hord_img : (((↑) : ℝ → EReal) '' (regularDomain H : Set ℝ)).OrdConnected := ⟨by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z hz
    obtain ⟨r, hr, ha', hb'⟩ := exists_coe_eq_of_le hz.1 hz.2
    exact ⟨r, hord_I.out ha hb ⟨ha', hb'⟩, hr⟩⟩
  refine OrdConnected.convex ⟨fun x hx y hy z hz ↦ ?_⟩
  obtain ⟨u, _, hux, _, hu, _⟩ := exists_lt_gt_mem_of_isOpen isOpen_interior hx
  obtain ⟨_, s, _, hys, _, hs⟩ := exists_lt_gt_mem_of_isOpen isOpen_interior hy
  exact mem_interior.mpr ⟨Set.Ioo u s, fun w hw ↦
    (hord_img.preimage_mono hG).out (interior_subset hu) (interior_subset hs) ⟨hw.1.le, hw.2.le⟩,
    isOpen_Ioo, ⟨hux.trans_le hz.1, hz.2.trans_lt hys⟩⟩

private lemma interior_preimage_open_convex_eq {G H : ℝ → EReal} (hGH : IsGenInvPair G H)
    {U : TopologicalSpace.Opens ℝ} (hU_conv : Convex ℝ (U : Set ℝ)) :
    interior (G ⁻¹' (((↑) : ℝ → EReal) '' (U : Set ℝ))) =
      {x : ℝ | (⨅ y : (U : Set ℝ), H y) < (x : EReal) ∧
        (x : EReal) < (⨆ y : (U : Set ℝ), H y)} := by
  have hH := ((isGenInvPair_iff G H).mp hGH).2.1
  ext x; simp only [Set.mem_ofPred_eq, iInf_lt_iff, lt_iSup_iff, Subtype.exists]; constructor
  · intro hx; obtain ⟨u, s, hux, hxs, hu, hs⟩ := exists_lt_gt_mem_of_isOpen isOpen_interior hx
    rcases interior_subset hu with ⟨t₁, ht₁, hGt₁⟩; rcases interior_subset hs with ⟨t₂, ht₂, hGt₂⟩
    obtain ⟨t₁', _, ht₁'lt, _, ht₁', _⟩ := exists_lt_gt_mem_of_isOpen U.isOpen ht₁
    obtain ⟨_, t₂', _, ht₂'gt, _, ht₂'⟩ := exists_lt_gt_mem_of_isOpen U.isOpen ht₂
    obtain ⟨u', huu', hu'x⟩ := exists_between hux; obtain ⟨s', hxs', hs's⟩ := exists_between hxs
    exact ⟨⟨t₁', ht₁', (le_rightVersion hH t₁').trans_lt (((hGH.galois_lt u' t₁').mp
        ((EReal.coe_lt_coe_iff.mpr ht₁'lt).trans_le
          (hGt₁.symm ▸ le_leftVersion_of_lt huu'))).trans (EReal.coe_lt_coe_iff.mpr hu'x))⟩,
      ⟨t₂', ht₂', ((EReal.coe_lt_coe_iff.mpr hxs').trans ((hGH.galois_lt' t₂' s').mpr
        (((rightVersion_le_of_lt hs's).trans_eq hGt₂.symm).trans_lt
          (EReal.coe_lt_coe_iff.mpr ht₂'gt)))).trans_le (leftVersion_le hH t₂')⟩⟩
  · rintro ⟨⟨t₁, ht₁, h₁⟩, ⟨t₂, ht₂, h₂⟩⟩
    obtain ⟨u, hu₁, hux⟩ := EReal.lt_iff_exists_real_btwn.mp h₁
    obtain ⟨s, hxs, hs₂⟩ := EReal.lt_iff_exists_real_btwn.mp h₂
    refine mem_interior.mpr ⟨Set.Ioo u s, fun y hy ↦ ?_, isOpen_Ioo,
      ⟨EReal.coe_lt_coe_iff.mp hux, EReal.coe_lt_coe_iff.mp hxs⟩⟩
    obtain ⟨y', huy', hy'y⟩ := exists_between hy.1
    obtain ⟨y'', hyy'', hy''s⟩ := exists_between hy.2
    obtain ⟨r, hr, ht₁r, hrt₂⟩ := exists_coe_eq_of_le
      (((hGH.galois_le' t₁ y').mp ((leftVersion_le hH t₁).trans
        (hu₁.le.trans (EReal.coe_le_coe_iff.mpr huy'.le)))).trans (rightVersion_le_of_lt hy'y))
      ((le_leftVersion_of_lt hyy'').trans ((hGH.galois_le y'' t₂).mpr
        ((EReal.coe_le_coe_iff.mpr hy''s.le).trans (hs₂.le.trans (le_rightVersion hH t₂)))))
    exact ⟨r, hU_conv.ordConnected.out ht₁ ht₂ ⟨ht₁r, hrt₂⟩, hr⟩

/-- Representation of `(massInterval G H : Set ℝ)` as `(⨅ y ∈ I_H, H y, ⨆ y ∈ I_H, H y)`. -/
theorem massInterval_eq_of_isGenInvPair {G H : ℝ → EReal} (hGH : IsGenInvPair G H) :
    (massInterval G H : Set ℝ) =
      {x : ℝ | (⨅ y : (regularDomain H : Set ℝ), H y) < (x : EReal) ∧
        (x : EReal) < (⨆ y : (regularDomain H : Set ℝ), H y)} :=
  (coe_massInterval G H).symm ▸
    interior_preimage_open_convex_eq hGH (convex_regularDomain ((isGenInvPair_iff G H).mp hGH).2.1)

private lemma interior_preimage_le_of_isMonotoneVersion {G G' : ℝ → EReal} {I : Set ℝ}
    (hord : I.OrdConnected) (hGG' : IsMonotoneVersion G G') :
    interior (G ⁻¹' (((↑) : ℝ → EReal) '' I)) ⊆ interior (G' ⁻¹' (((↑) : ℝ → EReal) '' I)) := by
  rw [isMonotoneVersion_iff] at hGG'; intro x hx
  obtain ⟨u, s, hux, hxs, hu, hs⟩ := exists_lt_gt_mem_of_isOpen isOpen_interior hx
  rcases interior_subset hu with ⟨t₁, ht₁, hGu⟩; rcases interior_subset hs with ⟨t₂, ht₂, hGs⟩
  refine mem_interior.mpr ⟨Set.Ioo u s, fun y hy ↦ ?_, isOpen_Ioo, ⟨hux, hxs⟩⟩
  obtain ⟨r, hr, ht₁r, hrt₂⟩ := exists_coe_eq_of_le
    (hGu ▸ (le_leftVersion_of_lt hy.1).trans (hGG'.2.1 y))
    (hGs ▸ (hGG'.2.2 y).trans (rightVersion_le_of_lt hy.2))
  exact ⟨r, hord.out ht₁ ht₂ ⟨ht₁r, hrt₂⟩, hr⟩

/-- Replacing `G` and `H` by monotone versions preserves
`PaperLib.MeasureTheory.massInterval`. -/
theorem massInterval_eq_of_isMonotoneVersion {G G' H H' : ℝ → EReal} (hG : Monotone G)
    (hH : Monotone H) (hGG' : IsMonotoneVersion G G') (hHH' : IsMonotoneVersion H H') :
    massInterval G' H' = massInterval G H := by
  have hIH := regularDomain_eq_of_isMonotoneVersion hH hHH'
  have hord := (convex_regularDomain hH).ordConnected
  ext x; simp only [SetLike.mem_coe, mem_massInterval_iff, hIH]
  exact ⟨fun hx ↦ interior_preimage_le_of_isMonotoneVersion hord (hGG'.symm hG) hx,
    fun hx ↦ interior_preimage_le_of_isMonotoneVersion hord hGG' hx⟩

/-- Closed supporting interval `S_G = [inf_{M_H} H, sup_{M_H} H]` in `ℝ`. -/
def supportInterval (G H : ℝ → EReal) : Set ℝ :=
  {x : ℝ | (⨅ y : (massInterval H G : Set ℝ), H y) ≤ (x : EReal) ∧
    (x : EReal) ≤ (⨆ y : (massInterval H G : Set ℝ), H y)}

theorem supportInterval_def (G H : ℝ → EReal) :
    supportInterval G H = {x : ℝ | (⨅ y : (massInterval H G : Set ℝ), H y) ≤ (x : EReal) ∧
      (x : EReal) ≤ (⨆ y : (massInterval H G : Set ℝ), H y)} := (rfl)

theorem mem_supportInterval_iff (G H : ℝ → EReal) (x : ℝ) :
    x ∈ supportInterval G H ↔ (⨅ y : (massInterval H G : Set ℝ), H y) ≤ (x : EReal) ∧
      (x : EReal) ≤ (⨆ y : (massInterval H G : Set ℝ), H y) := by rfl

/-- `PaperLib.MeasureTheory.supportInterval G H` is closed in `ℝ`. -/
theorem isClosed_supportInterval (G H : ℝ → EReal) : IsClosed (supportInterval G H) := by
  rw [supportInterval_def]; exact isClosed_Icc.preimage continuous_coe_real_ereal

/-- `PaperLib.MeasureTheory.supportInterval G H` is convex in `ℝ`. -/
theorem convex_supportInterval (G H : ℝ → EReal) : Convex ℝ (supportInterval G H) := by
  rw [supportInterval_def]
  exact (ordConnected_Icc.preimage_mono EReal.coe_strictMono.monotone).convex

/-- When `interior (G ⁻¹' ((↑) '' (massInterval H G : Set ℝ)))` is nonempty, its closure equals
`supportInterval G H`. -/
theorem supportInterval_eq_closure_interior_preimage_of_nonempty {G H : ℝ → EReal}
    (hGH : IsGenInvPair G H)
    (hne : (interior (G ⁻¹' (((↑) : ℝ → EReal) '' (massInterval H G : Set ℝ)))).Nonempty) :
    supportInterval G H =
      closure (interior (G ⁻¹' (((↑) : ℝ → EReal) '' (massInterval H G : Set ℝ)))) := by
  have hint := interior_preimage_open_convex_eq hGH
    (convex_massInterval ((isGenInvPair_iff G H).mp hGH).2.1 ((isGenInvPair_iff G H).mp hGH).1)
  rw [hint] at hne ⊢; rw [supportInterval_def]; exact (closure_ereal_Ioo_eq_Icc hne).symm

/-- When `massInterval H G = regularDomain H` and `massInterval G H` is nonempty,
`supportInterval G H = closure (massInterval G H : Set ℝ)`. -/
theorem supportInterval_eq_closure_massInterval_of_nonempty {G H : ℝ → EReal}
    (hGH : IsGenInvPair G H) (hMH : massInterval H G = regularDomain H)
    (hne : (massInterval G H : Set ℝ).Nonempty) :
    supportInterval G H = closure (massInterval G H : Set ℝ) := by
  rw [coe_massInterval, ← hMH] at hne ⊢
  exact supportInterval_eq_closure_interior_preimage_of_nonempty hGH hne

/-- If `x ∈ regularDomain G` lies strictly below `⨅ y : massInterval H G, H y`, then `G x` equals
the infimum of `G` on `regularDomain G`. -/
theorem eq_iInf_of_mem_regularDomain_lt {G H : ℝ → EReal} (hGH : IsGenInvPair G H) {x : ℝ}
    (hx : x ∈ regularDomain G) (hlt : (x : EReal) < ⨅ y : (massInterval H G : Set ℝ), H y) :
    G x = ⨅ z : (regularDomain G : Set ℝ), G z := by
  refine le_antisymm (le_iInf fun ⟨z, hz⟩ ↦ by_contra fun hzx ↦ ?_)
    (iInf_le (fun z : (regularDomain G : Set ℝ) ↦ G z) ⟨x, hx⟩)
  have hGz := coe_realRestrict_of_mem_regularDomain hz
  have hGx := coe_realRestrict_of_mem_regularDomain hx
  obtain ⟨t, hzt, htx⟩ :=
    exists_between (EReal.coe_lt_coe_iff.mp (hGz.symm ▸ hGx.symm ▸ lt_of_not_ge hzx))
  obtain ⟨t', htt', ht'x⟩ := exists_between htx
  have ht_mem : t ∈ (massInterval H G : Set ℝ) := by
    rw [massInterval_eq_of_isGenInvPair hGH.symm]
    exact ⟨(iInf_le (fun w : (regularDomain G : Set ℝ) ↦ G w) ⟨z, hz⟩).trans_lt
      (hGz ▸ EReal.coe_lt_coe_iff.mpr hzt), (EReal.coe_lt_coe_iff.mpr htx).trans_le
        (hGx.symm ▸ le_iSup (fun w : (regularDomain G : Set ℝ) ↦ G w) ⟨x, hx⟩)⟩
  have hHl : leftVersion H t' ≤ (x : EReal) := by_contra fun hnot ↦
    ((EReal.coe_lt_coe_iff.mpr ht'x).trans_le
      (hGx.symm ▸ le_rightVersion ((isGenInvPair_iff G H).mp hGH).1 x)).not_ge
      ((hGH.galois_lt' t' x).mp (lt_of_not_ge hnot)).le
  exact hlt.not_ge ((iInf_le (fun y : (massInterval H G : Set ℝ) ↦ H y) ⟨t, ht_mem⟩).trans
    ((le_leftVersion_of_lt htt').trans hHl))

/-- If `x ∈ regularDomain G` lies strictly above `⨆ y : massInterval H G, H y`, then `G x` equals
the supremum of `G` on `regularDomain G`. -/
theorem eq_iSup_of_mem_regularDomain_lt {G H : ℝ → EReal} (hGH : IsGenInvPair G H) {x : ℝ}
    (hx : x ∈ regularDomain G) (hlt : (⨆ y : (massInterval H G : Set ℝ), H y) < (x : EReal)) :
    G x = ⨆ z : (regularDomain G : Set ℝ), G z := by
  refine le_antisymm (le_iSup (fun z : (regularDomain G : Set ℝ) ↦ G z) ⟨x, hx⟩)
    (iSup_le fun ⟨z, hz⟩ ↦ by_contra fun hxz ↦ ?_)
  have hGx := coe_realRestrict_of_mem_regularDomain hx
  have hGz := coe_realRestrict_of_mem_regularDomain hz
  obtain ⟨t, hxt, htz⟩ :=
    exists_between (EReal.coe_lt_coe_iff.mp (hGx.symm ▸ hGz.symm ▸ lt_of_not_ge hxz))
  obtain ⟨t', hxt', ht't⟩ := exists_between hxt
  have ht_mem : t ∈ (massInterval H G : Set ℝ) := by
    rw [massInterval_eq_of_isGenInvPair hGH.symm]
    exact ⟨(iInf_le (fun w : (regularDomain G : Set ℝ) ↦ G w) ⟨x, hx⟩).trans_lt
      (hGx ▸ EReal.coe_lt_coe_iff.mpr hxt), (EReal.coe_lt_coe_iff.mpr htz).trans_le
        (hGz.symm ▸ le_iSup (fun w : (regularDomain G : Set ℝ) ↦ G w) ⟨z, hz⟩)⟩
  have hHr : (x : EReal) ≤ rightVersion H t' := by_contra fun hnot ↦
    ((leftVersion_le ((isGenInvPair_iff G H).mp hGH).1 x).trans_lt
      (hGx ▸ EReal.coe_lt_coe_iff.mpr hxt')).not_ge
      ((hGH.galois_lt x t').mpr (lt_of_not_ge hnot)).le
  exact hlt.not_ge ((hHr.trans (rightVersion_le_of_lt ht't)).trans
    (le_iSup (fun y : (massInterval H G : Set ℝ) ↦ H y) ⟨t, ht_mem⟩))

/-- If `x₁ ≤ x₂` both lie in `regularDomain G` and either `x₂ < y` for all
`y ∈ supportInterval G H` or `y < x₁` for all `y ∈ supportInterval G H`, then
`G x₁ = G x₂`. -/
theorem eq_of_le_of_compl_supportInterval {G H : ℝ → EReal} (hGH : IsGenInvPair G H)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ regularDomain G) (hx₂ : x₂ ∈ regularDomain G) (hle : x₁ ≤ x₂)
    (hside : (∀ y ∈ supportInterval G H, x₂ < y) ∨
      (∀ y ∈ supportInterval G H, y < x₁)) : G x₁ = G x₂ := by
  by_cases hne : (massInterval H G : Set ℝ).Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    have hy₀_mem : realRestrict H y₀ ∈ supportInterval G H := by
      rw [mem_supportInterval_iff,
        coe_realRestrict_of_mem_regularDomain (massInterval_le_regularDomain H G hy₀)]
      exact ⟨iInf_le (fun y : (massInterval H G : Set ℝ) ↦ H y) ⟨y₀, hy₀⟩,
        le_iSup (fun y : (massInterval H G : Set ℝ) ↦ H y) ⟨y₀, hy₀⟩⟩
    rcases hside with hleft | hright
    · have hlt₂ : (x₂ : EReal) < ⨅ y : (massInterval H G : Set ℝ), H y := by_contra fun hnot ↦
        (hleft x₂ ((mem_supportInterval_iff G H x₂).mpr ⟨le_of_not_gt hnot,
          ((EReal.coe_lt_coe_iff.mpr (hleft _ hy₀_mem)).le).trans
            ((mem_supportInterval_iff G H _).mp hy₀_mem).2⟩)).false
      exact (eq_iInf_of_mem_regularDomain_lt hGH hx₁
        ((EReal.coe_le_coe_iff.mpr hle).trans_lt hlt₂)).trans
        (eq_iInf_of_mem_regularDomain_lt hGH hx₂ hlt₂).symm
    · have hlt₁ : (⨆ y : (massInterval H G : Set ℝ), H y) < (x₁ : EReal) := by_contra fun hnot ↦
        (hright x₁ ((mem_supportInterval_iff G H x₁).mpr
          ⟨((mem_supportInterval_iff G H _).mp hy₀_mem).1.trans
            (EReal.coe_lt_coe_iff.mpr (hright _ hy₀_mem)).le, le_of_not_gt hnot⟩)).false
      exact (eq_iSup_of_mem_regularDomain_lt hGH hx₁ hlt₁).trans
        (eq_iSup_of_mem_regularDomain_lt hGH hx₂
          (hlt₁.trans_le (EReal.coe_le_coe_iff.mpr hle))).symm
  · have htop : (⨅ y : (massInterval H G : Set ℝ), H y) = ⊤ := by
      rw [Set.not_nonempty_iff_eq_empty.mp hne, iInf_of_empty]
    exact (eq_iInf_of_mem_regularDomain_lt hGH hx₁ (htop ▸ EReal.coe_lt_top x₁)).trans
      (eq_iInf_of_mem_regularDomain_lt hGH hx₂ (htop ▸ EReal.coe_lt_top x₂)).symm

/-- On `regularDomain G \ supportInterval G H`, `realRestrict G` equals either the infimum or
the supremum of `G` on `regularDomain G`. -/
theorem realRestrict_eq_on_compl_supportInterval {G H : ℝ → EReal} (hGH : IsGenInvPair G H)
    {x : ℝ} (hx : x ∈ (regularDomain G : Set ℝ) \ supportInterval G H) :
    realRestrict G x = (⨅ z : (regularDomain G : Set ℝ), G z).toReal ∨
      realRestrict G x = (⨆ z : (regularDomain G : Set ℝ), G z).toReal := by
  have hx_not := hx.2; rw [mem_supportInterval_iff, not_and_or, not_le, not_le] at hx_not
  rcases hx_not with hlt | hlt
  · exact Or.inl (by rw [realRestrict_apply, eq_iInf_of_mem_regularDomain_lt hGH hx.1 hlt])
  · exact Or.inr (by rw [realRestrict_apply, eq_iSup_of_mem_regularDomain_lt hGH hx.1 hlt])

end MassAndSupport

/-! ### Non-vacuity and boundary examples -/

section Examples

-- Non-vacuity and boundary example on the `0`/`1` unit step function.
example :
    let G : ℝ → EReal := fun x ↦ if x < 0 then 0 else 1
    let H : ℝ → EReal := fun t ↦ if t ≤ 0 then ⊥ else if t ≤ 1 then 0 else ⊤
    IsGenInvPair G H ∧ leftVersion G 0 < rightVersion G 0 ∧
      (regularDomain G : Set ℝ) = Set.univ ∧ (regularDomain H : Set ℝ) = Set.Ioo 0 1 ∧
      (massInterval G H : Set ℝ) = ∅ ∧ (massInterval H G : Set ℝ) = Set.Ioo 0 1 ∧
      supportInterval G H = {0} := by
  intro G H
  have hGm : Monotone G := fun _ _ _ ↦ by
    dsimp [G]; split_ifs <;> first | exact le_rfl | exact zero_le_one | linarith
  have hHm : Monotone H := fun _ _ _ ↦ by
    dsimp [H]; split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | linarith
  have hGr : rightVersion G = G := by
    ext x; rw [rightVersion_apply]
    refine le_antisymm ?_ (le_sInf fun _ ⟨_, hy, hyG⟩ ↦ hyG ▸ hGm hy.le)
    by_cases hx : x < 0 <;> [exact sInf_le ⟨x / 2, (by linarith : x < x / 2),
      by simp [G, hx, show x / 2 < 0 by linarith]⟩; exact sInf_le ⟨x + 1, lt_add_one x,
      by simp [G, hx, show ¬ x + 1 < 0 by linarith]⟩]
  have hl_eq : leftGenInv G = H := by
    ext t; refine ereal_eq_of_le_coe_iff fun x ↦ ?_
    rw [leftGenInv_le_iff_le_rightVersion hGm, hGr]; dsimp [G, H]
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [ite_eq_left_iff.mpr fun h ↦ (h ht0).elim]; simp only [bot_le, iff_true]
      split_ifs <;> exact EReal.coe_le_coe_iff.mpr (by first | exact ht0 | linarith)
    · rcases le_or_gt t 1 with ht1 | ht1
      · simp only [ht0.not_ge, ht1, ↓reduceIte]; split_ifs with hx
        · exact ⟨fun h ↦ absurd (EReal.coe_le_coe_iff.mp h) (by linarith),
            fun h ↦ absurd (EReal.coe_nonneg.mp h) hx.not_ge⟩
        · exact ⟨fun _ ↦ EReal.coe_nonneg.mpr (not_lt.mp hx),
            fun _ ↦ EReal.coe_le_coe_iff.mpr ht1⟩
      · simp only [ht0.not_ge, ht1.not_ge, ↓reduceIte]; exact ⟨fun h ↦ by
          exfalso; split_ifs at h <;> exact absurd (EReal.coe_le_coe_iff.mp h) (by linarith),
          fun h ↦ by exfalso; rw [top_le_iff] at h; exact EReal.coe_ne_top x h⟩
  have hGH : IsGenInvPair G H := (isGenInvPair_iff G H).mpr
    ⟨hGm, hHm, hl_eq.le, hl_eq ▸ leftGenInv_le_rightGenInv⟩
  have hl0 : leftVersion G 0 = 0 := by
    rw [leftVersion_apply]; exact le_antisymm
      (sSup_le fun _ ⟨y, hy, hyG⟩ ↦ hyG ▸ by simp [G, show y < 0 from hy])
      (le_sSup ⟨-1, by norm_num, by simp [G]⟩)
  have hIG : (regularDomain G : Set ℝ) = Set.univ := by
    rw [coe_regularDomain, show G ⁻¹' Set.range ((↑) : ℝ → EReal) = Set.univ from eq_univ_of_forall
      fun x ↦ by simp only [Set.mem_preimage, Set.mem_range]; dsimp [G]
                 split_ifs <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩], interior_univ]
  have hIH : (regularDomain H : Set ℝ) = Set.Ioo 0 1 := by
    rw [coe_regularDomain, show H ⁻¹' Set.range ((↑) : ℝ → EReal) = Set.Ioc 0 1 from by
      ext t; simp only [Set.mem_preimage, Set.mem_range, Set.mem_Ioc, H]
      split_ifs with ht0 ht1 <;> simp_all [lt_of_not_ge], interior_Ioc]
  have hMG : (massInterval G H : Set ℝ) = ∅ := by
    rw [coe_massInterval, show G ⁻¹' (((↑) : ℝ → EReal) '' (regularDomain H : Set ℝ)) = ∅ from by
      rw [hIH]; refine eq_empty_of_forall_notMem fun x ⟨t, ht, hGt⟩ ↦ ?_
      dsimp [G] at hGt; split_ifs at hGt
      · linarith [EReal.coe_eq_zero.mp hGt, ht.1]
      · linarith [EReal.coe_eq_one.mp hGt, ht.2], interior_empty]
  have hMH : (massInterval H G : Set ℝ) = Set.Ioo 0 1 := by
    rw [coe_massInterval, hIG, Set.image_univ, ← coe_regularDomain, hIH]
  have hSG : supportInterval G H = {0} := by
    ext x; rw [mem_supportInterval_iff, hMH]
    have hv : ∀ y ∈ Set.Ioo (0 : ℝ) 1, H y = 0 := fun y hy ↦ by simp [H, not_le.mpr hy.1, hy.2.le]
    have hi : (⨅ y : Set.Ioo (0 : ℝ) 1, H y) = 0 := le_antisymm
      ((iInf_le (fun y : Set.Ioo (0 : ℝ) 1 ↦ H y) ⟨1 / 2, by norm_num, by norm_num⟩).trans
        (hv _ ⟨by norm_num, by norm_num⟩).le) (le_iInf fun y ↦ (hv y.1 y.2).ge)
    have hs : (⨆ y : Set.Ioo (0 : ℝ) 1, H y) = 0 := le_antisymm (iSup_le fun y ↦ (hv y.1 y.2).le)
      ((hv _ ⟨by norm_num, by norm_num⟩).symm.le.trans (le_iSup (fun y : Set.Ioo (0 : ℝ) 1 ↦ H y)
        ⟨1 / 2, by norm_num, by norm_num⟩))
    rw [hi, hs]; exact ⟨fun ⟨h1, h2⟩ ↦ EReal.coe_eq_coe_iff.mp (le_antisymm h2 h1),
      fun hx ↦ by rw [Set.mem_singleton_iff] at hx; subst hx; simp⟩
  exact ⟨hGH, by rw [hl0, hGr]; simp [G], hIG, hIH, hMG, hMH, hSG⟩

-- Non-vacuity example for `realExtend (Set.Ioo 0 1) id` and its generalized inverse.
example :
    let G : ℝ → EReal := realExtend (Set.Ioo (0 : ℝ) 1) id
    let H : ℝ → EReal := fun t ↦ ((min (max t 0) 1 : ℝ) : EReal)
    IsGenInvPair G H ∧ (regularDomain G : Set ℝ) = Set.Ioo 0 1 ∧
      (regularDomain H : Set ℝ) = Set.univ ∧ (massInterval G H : Set ℝ) = Set.Ioo 0 1 ∧
      (massInterval H G : Set ℝ) = Set.Ioo 0 1 ∧ supportInterval G H = Set.Icc 0 1 ∧
      supportInterval G H = closure (massInterval G H : Set ℝ) := by
  intro G H
  have hGm : Monotone G := monotone_realExtend (convex_Ioo 0 1) fun _ _ _ _ h ↦ h
  have hHm : Monotone H := fun _ _ hst ↦
    EReal.coe_le_coe_iff.mpr (min_le_min_right 1 (max_le_max_right 0 hst))
  have hl_eq : leftGenInv G = H := by
    ext t; refine le_antisymm ?_ ?_
    · refine ereal_le_coe_iff_forall_lt.mpr fun y hy ↦ ?_; obtain ⟨z, htz, hzy⟩ := exists_between hy
      have hz0 : 0 < z := (le_min (le_max_right t 0) zero_le_one).trans_lt htz
      have htGz : (t : EReal) ≤ G z := by
        by_cases hz1 : z < 1
        · have htz' : max t 0 < z := lt_of_not_ge fun h ↦ htz.not_ge (le_min h hz1.le)
          dsimp [G]; rw [realExtend_of_mem (Set.Ioo 0 1) id ⟨hz0, hz1⟩]
          exact EReal.coe_le_coe_iff.mpr ((le_max_left t 0).trans htz'.le)
        · dsimp [G]; rw [realExtend_of_notMem_exists_lt (Set.Ioo 0 1) id (fun h ↦ hz1 h.2)
            ⟨1 / 2, by norm_num, by linarith⟩]; exact le_top
      exact lt_of_le_of_lt (by rw [leftGenInv_apply]; exact sInf_le ⟨z, htGz, rfl⟩)
        (EReal.coe_lt_coe_iff.mpr hzy)
    · rw [leftGenInv_apply, le_sInf_iff]; rintro _ ⟨x, hx, rfl⟩; by_cases hx0 : x ≤ 0
      · exfalso; dsimp [G] at hx
        rw [realExtend_of_notMem_forall_le (Set.Ioo 0 1) id (fun h ↦ hx0.not_gt h.1)
          (fun w hw ↦ hx0.trans hw.1.le)] at hx; simp at hx
      · by_cases hx1 : x < 1
        · dsimp [G] at hx; rw [realExtend_of_mem (Set.Ioo 0 1) id ⟨lt_of_not_ge hx0, hx1⟩] at hx
          exact EReal.coe_le_coe_iff.mpr
            (min_le_of_left_le (max_le (EReal.coe_le_coe_iff.mp hx) (not_le.mp hx0).le))
        · exact EReal.coe_le_coe_iff.mpr ((min_le_right _ _).trans (not_lt.mp hx1))
  have hGH : IsGenInvPair G H := (isGenInvPair_iff G H).mpr
    ⟨hGm, hHm, hl_eq.le, hl_eq ▸ leftGenInv_le_rightGenInv⟩
  have hIG : (regularDomain G : Set ℝ) = Set.Ioo 0 1 := regularDomain_realExtend isOpen_Ioo id
  have hIH : (regularDomain H : Set ℝ) = Set.univ := by
    rw [coe_regularDomain, show H ⁻¹' Set.range ((↑) : ℝ → EReal) = Set.univ from
      eq_univ_of_forall fun t ↦ ⟨min (max t 0) 1, rfl⟩, interior_univ]
  have hMG : (massInterval G H : Set ℝ) = Set.Ioo 0 1 := by
    rw [coe_massInterval, hIH, Set.image_univ, ← coe_regularDomain, hIG]
  have hMH : (massInterval H G : Set ℝ) = Set.Ioo 0 1 := by
    rw [coe_massInterval, show H ⁻¹' (((↑) : ℝ → EReal) '' (regularDomain G : Set ℝ)) =
      Set.Ioo 0 1 from by
        ext t
        simp only [hIG, Set.mem_preimage, Set.mem_image, Set.mem_Ioo, H, EReal.coe_eq_coe_iff]
        refine ⟨fun ⟨r, hr, hrt⟩ ↦ ?_, fun ht ↦ ⟨t, ht, by simp [ht.1.le, ht.2.le]⟩⟩
        rcases hr with ⟨hr0, hr1⟩; rw [hrt] at hr0 hr1
        exact ⟨lt_of_not_ge fun h ↦ by simp [h] at hr0, lt_of_not_ge fun h ↦ by simp [h] at hr1⟩,
      isOpen_Ioo.interior_eq]
  have hpreMG :
      interior (G ⁻¹' (((↑) : ℝ → EReal) '' (massInterval H G : Set ℝ))) = Set.Ioo 0 1 := by
    rw [hMH, show G ⁻¹' (((↑) : ℝ → EReal) '' Set.Ioo 0 1) = Set.Ioo 0 1 from Subset.antisymm
      (fun x ⟨_, _, hGx⟩ ↦ by_contra fun hx ↦ by
        by_cases hb : ∀ z ∈ Set.Ioo (0 : ℝ) 1, x ≤ z
        · rw [show G x = ⊥ from realExtend_of_notMem_forall_le (Set.Ioo 0 1) id hx hb] at hGx
          simp at hGx
        · push Not at hb
          rw [show G x = ⊤ from realExtend_of_notMem_exists_lt (Set.Ioo 0 1) id hx hb] at hGx
          simp at hGx)
      (fun x hx ↦ ⟨x, hx, (realExtend_of_mem (Set.Ioo 0 1) id hx).symm⟩), isOpen_Ioo.interior_eq]
  have hSG_eq : supportInterval G H = closure (massInterval G H : Set ℝ) := by
    rw [hMG, ← hpreMG]; exact supportInterval_eq_closure_interior_preimage_of_nonempty hGH
      (hpreMG.symm ▸ ⟨1 / 2, by norm_num⟩)
  exact ⟨hGH, hIG, hIH, hMG, hMH, by rw [hSG_eq, hMG, closure_Ioo zero_ne_one], hSG_eq⟩
end Examples
end PaperLib.MeasureTheory
