module

public import PaperLib.Geometry.FractionalPerimeter.Stationary
import PaperLib.Geometry.FractionalPerimeter.HalfSpace
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Integral.DistRpow
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Linear-Isometric Invariance of Fractional Stationarity and Stationarity of Half-Spaces

This module proves under standard Lean axioms that local and global fractional `s`-stationarity
(`MeasureTheory.IsFractionalStationaryOn` and `MeasureTheory.IsFractionalStationary`) are
invariant under cross-space linear isometry equivalences `L : E ≃ₗᵢ[ℝ] F`, and that every open
half-space `{x : E | 0 < ⟪x, ν⟫_ℝ}`, `{x : E | c < ⟪x, ν⟫_ℝ}`, and `{x : E | ⟪x, ν⟫_ℝ < c}`
(`0 < s < 1`, `‖ν‖ = 1`) in a finite-dimensional real inner product space `E` is globally
`s`-stationary.
-/

public section
noncomputable section
namespace MeasureTheory
open Filter MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology
section LinearIsometryInvariance
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
private theorem nonlocalInteraction_preimage_lie (s : ℝ) (L : E ≃ₗᵢ[ℝ] F) (A B : Set F) :
    nonlocalInteraction s (L ⁻¹' A) (L ⁻¹' B) = nonlocalInteraction s A B := by
  have hemb := L.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [nonlocalInteraction_def, nonlocalInteraction_def, L.toLinearEquiv.finrank_eq,
    ← L.measurePreserving.setLIntegral_comp_preimage_emb hemb _ B]
  refine lintegral_congr fun y ↦ ?_
  rw [← L.measurePreserving.setLIntegral_comp_preimage_emb hemb _ A]
  exact lintegral_congr fun x ↦ by rw [← L.norm_map (x - y), map_sub]

private theorem fractionalPerimeter_preimage_lie (s : ℝ) (L : E ≃ₗᵢ[ℝ] F) (E₀ Ω : Set F) :
    fractionalPerimeter s (L ⁻¹' E₀) (L ⁻¹' Ω) = fractionalPerimeter s E₀ Ω := by
  simp only [fractionalPerimeter_def, ← preimage_inter, ← preimage_compl, ← preimage_sdiff,
    nonlocalInteraction_preimage_lie]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private def conjTestFunction (L : E ≃ₗᵢ[ℝ] F) {Ω : Opens F}
    (T : 𝓓(Opens.comap (L : C(E, F)) Ω, E)) : 𝓓(Ω, F) :=
  ⟨fun y ↦ L (T (L.symm y)), L.contDiff.comp (T.contDiff.comp L.symm.contDiff),
    (T.hasCompactSupport.comp_left (map_zero L)).comp_homeomorph L.symm.toHomeomorph,
    fun y hy ↦ by
      change y ∈ tsupport ((fun x ↦ L (T x)) ∘ L.symm.toHomeomorph) at hy
      rw [tsupport_comp_eq_preimage (g := fun x ↦ L (T x)) L.symm.toHomeomorph] at hy
      simpa using T.tsupport_subset (tsupport_comp_subset (map_zero L) T hy)⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
private theorem testFieldFlow_conj (L : E ≃ₗᵢ[ℝ] F) {Ω : Opens F}
    (T : 𝓓(Opens.comap (L : C(E, F)) Ω, E)) (x : E) (t : ℝ) :
    L (testFieldFlow T x t) = testFieldFlow (conjTestFunction L T) (L x) t := by
  let T' : 𝓓(Ω, F) := conjTestFunction L T
  have hγ (τ : ℝ) : HasDerivAt (fun τ ↦ L (testFieldFlow T x τ))
      (T' (L (testFieldFlow T x τ))) τ := by
    simpa [Function.comp_def, show T' (L (testFieldFlow T x τ)) = L (T (testFieldFlow T x τ)) by
      change L (T (L.symm (L _))) = _; rw [L.symm_apply_apply]] using
      L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_testFieldFlow T x τ)
  simpa [testFieldFlow_zero] using congrFun (eq_testFieldFlow T' hγ) t

/-- Local `s`-stationarity is invariant under preimage by a linear isometry equivalence
`L : E ≃ₗᵢ[ℝ] F`. -/
theorem IsFractionalStationaryOn.preimage_linearIsometryEquiv {s : ℝ} {Ω : Opens F} {E₀ : Set F}
    (L : E ≃ₗᵢ[ℝ] F) (h : IsFractionalStationaryOn s Ω E₀) :
    IsFractionalStationaryOn s (Opens.comap (L : C(E, F)) Ω) (L ⁻¹' E₀) := by
  rw [isFractionalStationaryOn_iff] at h ⊢; rcases h with ⟨hE₀, hPer, hstat⟩
  let V : Opens E := Opens.comap (L : C(E, F)) Ω; have hV : (V : Set E) = L ⁻¹' (Ω : Set F) := rfl
  refine ⟨hE₀.preimage L.measurePreserving.quasiMeasurePreserving,
    by rwa [hV, fractionalPerimeter_preimage_lie], fun T ↦ ?_⟩
  let T' : 𝓓(Ω, F) := conjTestFunction L T; rw [show (fun t : ℝ ↦
      (fractionalPerimeter s ((fun x ↦ testFieldFlow T x t) '' (L ⁻¹' E₀)) V).toReal) =
      fun t : ℝ ↦ (fractionalPerimeter s ((fun y ↦ testFieldFlow T' y t) '' E₀) Ω).toReal by
    ext t; congr 1; rw [show (fun x ↦ testFieldFlow T x t) '' (L ⁻¹' E₀) =
        L ⁻¹' ((fun y ↦ testFieldFlow T' y t) '' E₀) from by
      ext x; simp only [mem_image, mem_preimage]
      exact ⟨fun ⟨x₀, hx₀, hx⟩ ↦ ⟨L x₀, hx₀, hx ▸ (testFieldFlow_conj L T x₀ t).symm⟩,
        fun ⟨y₀, hy₀, hyx⟩ ↦ ⟨L.symm y₀, by simpa using hy₀,
          L.injective (by rw [testFieldFlow_conj L T (L.symm y₀) t, L.apply_symm_apply, hyx])⟩⟩,
      hV, fractionalPerimeter_preimage_lie]]; exact hstat T'

/-- Global `s`-stationarity is invariant under preimage by a linear isometry equivalence
`L : E ≃ₗᵢ[ℝ] F`. -/
theorem IsFractionalStationary.preimage_linearIsometryEquiv {s : ℝ} {E₀ : Set F}
    (L : E ≃ₗᵢ[ℝ] F) (h : IsFractionalStationary s E₀) : IsFractionalStationary s (L ⁻¹' E₀) := by
  rw [isFractionalStationary_iff] at h ⊢
  refine ⟨h.1.preimage L.measurePreserving.quasiMeasurePreserving, fun V hV ↦ ?_⟩
  let Ω : Opens F := Opens.comap (L.symm : C(F, E)) V
  have heq : (Ω : Set F) = L '' (V : Set E) := by
    ext y; simp only [Ω, Opens.coe_comap, mem_preimage, mem_image]
    exact ⟨fun hy ↦ ⟨L.symm y, hy, L.apply_symm_apply y⟩, by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
  have hstat := (h.2 Ω (heq ▸ L.lipschitzWith.isBounded_image hV)).preimage_linearIsometryEquiv L
  rwa [show Opens.comap (L : C(E, F)) Ω = V by ext x; simp [Ω]] at hstat
end LinearIsometryInvariance
private theorem strictMono_testFieldFlow_real {Ω : Opens ℝ} (T : 𝓓(Ω, ℝ)) (t : ℝ) :
    StrictMono (fun r : ℝ ↦ testFieldFlow T r t) := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_testFieldFlow T t
  obtain ⟨R, hR⟩ := T.hasCompactSupport.isBounded.subset_ball (0 : ℝ)
  let M : ℝ := max R 1; have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hfix (r : ℝ) (hr : M ≤ |r|) : testFieldFlow T r t = r :=
    testFieldFlow_eq_of_notMem T (fun hm ↦ (not_lt_of_ge ((le_max_left R 1).trans hr))
      (by simpa [Real.norm_eq_abs] using mem_ball_zero_iff.mp (hR hm))) t
  exact (hL.continuous.strictMono_of_inj (testFieldFlow_bijective T t).injective).resolve_right
    fun ha ↦ by
      have h1 : testFieldFlow T M t < testFieldFlow T (-M) t := ha (show -M < M by linarith)
      rw [hfix (-M) (by rw [abs_neg, abs_of_pos hM]), hfix M (by rw [abs_of_pos hM])] at h1
      linarith

private theorem isFractionalStationary_Ioi_zero {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    IsFractionalStationary s (Ioi (0 : ℝ)) := by
  have hH_eq : (Ioi (0 : ℝ)) = {r : ℝ | 0 < ⟪r, (1 : ℝ)⟫_ℝ} := by ext r; simp
  rw [isFractionalStationary_iff]; refine ⟨measurableSet_Ioi.nullMeasurableSet, fun Ω hΩ ↦ ?_⟩
  rw [isFractionalStationaryOn_iff]
  have hΩ_null : NullMeasurableSet (Ω : Set ℝ) volume := Ω.isOpen.measurableSet.nullMeasurableSet
  refine ⟨measurableSet_Ioi.nullMeasurableSet,
    hH_eq ▸ fractionalPerimeter_halfSpace_gt_lt_top hs0 hs1 norm_one hΩ, fun T ↦ ?_⟩
  have hconst (t : ℝ) : fractionalPerimeter s ((fun r : ℝ ↦ testFieldFlow T r t) '' Ioi 0) Ω =
      fractionalPerimeter s (Ioi (0 : ℝ)) Ω := by
    have hmono := strictMono_testFieldFlow_real T t; let c : ℝ := testFieldFlow T 0 t
    have him : (fun r : ℝ ↦ testFieldFlow T r t) '' Ioi 0 = {r : ℝ | ⟪r, (-1 : ℝ)⟫_ℝ < -c} := by
      ext y; simp only [mem_image, mem_Ioi, mem_ofPred_eq, Real.inner_apply, mul_neg, mul_one,
        neg_lt_neg_iff]
      exact ⟨fun ⟨r, hr, hy⟩ ↦ hy ▸ hmono hr, fun hy ↦
        let ⟨r, hr⟩ := (testFieldFlow_bijective T t).surjective y
        ⟨r, hmono.lt_iff_lt.mp (by dsimp only at hr; rwa [hr]), hr⟩⟩
    have hmin_H := (isFractionalMinimizerOn_iff _ _ _).mp
      (hH_eq ▸ isFractionalMinimizerOn_halfSpace_gt hs0 hs1 norm_one hΩ hΩ_null)
    have hmin_Ft := (isFractionalMinimizerOn_iff _ _ _).mp
      (him ▸ isFractionalMinimizerOn_halfSpace_lt_const hs0 hs1 (by simp) (-c) hΩ hΩ_null)
    have hagree := testFieldFlow_image_sdiff_eq T (Ioi (0 : ℝ)) t
    exact le_antisymm (hmin_Ft.2.2 (Ioi 0) measurableSet_Ioi.nullMeasurableSet hagree.symm)
      (hmin_H.2.2 _ hmin_Ft.1 hagree)
  simp_rw [hconst]; exact hasDerivAt_const 0 _

private theorem setLIntegral_add_right_eq {s t : Set ℝ} {c : ℝ}
    (hst : ∀ x, x + c ∈ s ↔ x ∈ t) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in s, g x = ∫⁻ x in t, g (x + c) := by
  let S : ℝ ≃ᵐ ℝ := (Homeomorph.addRight c).toMeasurableEquiv
  have hS : MeasurePreserving S volume volume := measurePreserving_add_right volume c
  rw [← hS.setLIntegral_comp_preimage_emb S.measurableEmbedding _ s,
    show S ⁻¹' s = t by ext x; simpa [S] using hst x]; rfl

private theorem lintegral_Ioi_add_right (a c : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi (a + c), g x = ∫⁻ x in Ioi a, g (x + c) :=
  setLIntegral_add_right_eq (by simp) g

private theorem lintegral_Ioo_sub_left (a b c : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioo (c - b) (c - a), g x = ∫⁻ x in Ioo a b, g (c - x) := by
  let R := (Homeomorph.neg ℝ).toMeasurableEquiv.trans (Homeomorph.addRight c).toMeasurableEquiv
  have hR : MeasurePreserving R volume volume :=
    (measurePreserving_add_right volume c).comp (Measure.measurePreserving_neg volume)
  rw [← hR.setLIntegral_comp_preimage_emb R.measurableEmbedding _ (Ioo (c - b) (c - a)),
    show R ⁻¹' Ioo (c - b) (c - a) = Ioo a b by
      ext x; change -x + c ∈ Ioo (c - b) (c - a) ↔ x ∈ Ioo a b; simp only [mem_Ioo]
      exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩]
  exact lintegral_congr fun x ↦ by simp [R, sub_eq_neg_add]

private theorem setLIntegral_Ioo_split {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioo a c, g x = (∫⁻ x in Ioo a b, g x) + ∫⁻ x in Ioo b c, g x := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← Ioc_union_Ioc_eq_Ioc hab hbc,
    lintegral_union measurableSet_Ioc
      (Set.disjoint_left.2 fun _ (h1 : _ ∈ Ioc a b) (h2 : _ ∈ Ioc b c) ↦ not_lt_of_ge h1.2 h2.1),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]

private theorem setLIntegral_Ioi_split {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi a, g x = (∫⁻ x in Ioo a b, g x) + ∫⁻ x in Ioi b, g x := by
  rw [← Ioc_union_Ioi_eq_Ioi hab, lintegral_union measurableSet_Ioi
    (Set.disjoint_left.2 fun _ (h1 : _ ∈ Ioc a b) (h2 : _ ∈ Ioi b) ↦ not_lt_of_ge h1.2 h2),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]

private theorem setLIntegral_Ioi_sub {f : ℝ → ℝ≥0∞} (heven : ∀ u, f (-u) = f u) (r c : ℝ) :
    ∫⁻ ρ in Ioi c, f (r - ρ) = ∫⁻ u in Ioi (c - r), f u := by
  rw [show Ioi c = Ioi ((c - r) + r) by rw [sub_add_cancel], lintegral_Ioi_add_right]
  exact lintegral_congr fun u ↦ by rw [show r - (u + r) = -u by ring, heven]

private theorem setLIntegral_Iic_zero_sub (f : ℝ → ℝ≥0∞) (r : ℝ) :
    ∫⁻ ρ in Iic 0, f (r - ρ) = ∫⁻ u in Ioi r, f u := by
  let T : ℝ ≃ᵐ ℝ := (Homeomorph.neg ℝ).toMeasurableEquiv
  have hT : MeasurePreserving T volume volume := Measure.measurePreserving_neg volume
  rw [← hT.setLIntegral_comp_preimage_emb T.measurableEmbedding _ (Iic 0),
    show T ⁻¹' Iic (0 : ℝ) = Ici 0 by ext v; simp [T],
    Measure.restrict_congr_set Ioi_ae_eq_Ici.symm, show Ioi r = Ioi (0 + r) by rw [zero_add],
    lintegral_Ioi_add_right]
  exact lintegral_congr fun v ↦ by dsimp [T]; rw [show r - -v = v + r by ring]

private theorem setLIntegral_Ioo_Ioi_symm_le {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (heven : ∀ u, f (-u) = f u) {C : ℝ≥0∞} (hC : ∀ u, f u ≤ C) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫⁻ r in Ioo 0 a, ∫⁻ ρ in Ioi b, f (r - ρ)) + (∫⁻ r in Ioo 0 b, ∫⁻ ρ in Ioi a, f (r - ρ)) ≤
      (∫⁻ r in Ioo 0 a, ∫⁻ ρ in Iic 0, f (r - ρ)) +
        (∫⁻ r in Ioo 0 b, ∫⁻ ρ in Iic 0, f (r - ρ)) + ENNReal.ofReal ((a - b) ^ 2) * C := by
  wlog hba : b ≤ a generalizing a b
  · have h := this hb ha (le_of_not_ge hba); rw [show (b - a) ^ 2 = (a - b) ^ 2 by ring] at h
    exact (add_comm _ _).trans_le (h.trans_eq (by ac_rfl))
  let d : ℝ := a - b; have hd : 0 ≤ d := sub_nonneg.mpr hba; have hda : d ≤ a := by linarith
  have hU1 : ∫⁻ r in Ioo 0 a, ∫⁻ ρ in Ioi b, f (r - ρ) =
      ∫⁻ τ in Ioo 0 a, ∫⁻ u in Ioi (τ - d), f u := by
    conv_lhs => rw [show Ioo (0 : ℝ) a = Ioo (a - a) (a - 0) by simp, lintegral_Ioo_sub_left]
    exact lintegral_congr fun τ ↦ by
      rw [setLIntegral_Ioi_sub heven, show b - (a - τ) = τ - d by dsimp [d]; ring]
  have hU2 : ∫⁻ r in Ioo 0 b, ∫⁻ ρ in Ioi a, f (r - ρ) = ∫⁻ τ in Ioo d a, ∫⁻ u in Ioi τ, f u := by
    conv_rhs => rw [show Ioo d a = Ioo (a - b) (a - 0) by simp [d], lintegral_Ioo_sub_left]
    exact lintegral_congr fun r ↦ setLIntegral_Ioi_sub heven r a
  have hLb : ∫⁻ r in Ioo 0 b, ∫⁻ ρ in Iic 0, f (r - ρ) =
      ∫⁻ τ in Ioo d a, ∫⁻ u in Ioi (τ - d), f u := by
    conv_rhs => rw [show Ioo d a = Ioo (0 + d) (b + d) by dsimp [d]; congr 1 <;> ring,
      setLIntegral_add_right_eq (t := Ioo 0 b) (c := d) (by simp)]
    exact lintegral_congr fun r ↦ by rw [setLIntegral_Iic_zero_sub f, add_sub_cancel_right]
  have hm_tail : Measurable fun τ : ℝ ↦ ∫⁻ u in Ioi τ, f u := by
    rw [show (fun τ : ℝ ↦ ∫⁻ u in Ioi τ, f u) = fun τ ↦ ∫⁻ v in Ioi 0, f (v + τ) from
      funext fun τ ↦ by simpa using lintegral_Ioi_add_right 0 τ f]
    exact (hf.comp (measurable_snd.add measurable_fst)).lintegral_prod_right'
  have herr : ∫⁻ τ in Ioo 0 d, ∫⁻ v in Ioo (-d) 0, f (v + τ) ≤ ENNReal.ofReal (d ^ 2) * C := by
    refine (lintegral_mono fun τ ↦ lintegral_mono fun v ↦ hC (v + τ)).trans_eq ?_
    simp only [setLIntegral_const, Real.volume_Ioo, sub_zero, sub_neg_eq_add, zero_add]
    rw [mul_assoc, ← ENNReal.ofReal_mul hd, ← sq, mul_comm]
  rw [hU1, setLIntegral_Ioo_split hd hda _,
    show (∫⁻ τ in Ioo 0 d, ∫⁻ u in Ioi (τ - d), f u) =
      (∫⁻ τ in Ioo 0 d, ∫⁻ v in Ioo (-d) 0, f (v + τ)) + ∫⁻ τ in Ioo 0 d, ∫⁻ u in Ioi τ, f u by
      simp_rw [fun τ ↦ (setLIntegral_Ioi_split (sub_le_self τ hd) f).trans (by
        rw [show Ioo (τ - d) τ = Ioo (-d + τ) (0 + τ) by congr 1 <;> ring,
          setLIntegral_add_right_eq (t := Ioo (-d) 0) (c := τ) (by simp)])]
      exact lintegral_add_right _ hm_tail,
    hU2, lintegral_congr (setLIntegral_Iic_zero_sub f), setLIntegral_Ioo_split hd hda _, hLb]
  exact (by ac_rfl : _ = ((∫⁻ τ in Ioo 0 d, ∫⁻ u in Ioi τ, f u) +
    ∫⁻ τ in Ioo d a, ∫⁻ u in Ioi τ, f u) + (∫⁻ τ in Ioo d a, ∫⁻ u in Ioi (τ - d), f u) +
    ∫⁻ τ in Ioo 0 d, ∫⁻ v in Ioo (-d) 0, f (v + τ)).trans_le (by gcongr)
section EpigraphBounds
local notation:max "W₂(" X ")" => WithLp 2 (X × ℝ)
local notation "ofLp₂" => @WithLp.ofLp 2 (_ × ℝ)
private lemma ker_rpow_le {a : ℝ} (ha : 0 ≤ a) (z : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    (ENNReal.ofReal √(a ^ 2 + z ^ 2))⁻¹ ^ α ≤ (ENNReal.ofReal a)⁻¹ ^ α :=
  ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal
    ((Real.sqrt_sq ha).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg z]))))) hα
variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
omit [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] in
private lemma abs_snd_le_norm (z : W₂(E')) : |z.snd| ≤ ‖z‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 z; rw [Real.norm_eq_abs, sq_abs] at h
  exact abs_le.mpr (abs_le_of_sq_le_sq' (by linarith [sq_nonneg ‖z.fst‖]) (norm_nonneg z))

omit [MeasurableSpace E'] [BorelSpace E'] in
private theorem finrank_withLp_prod_real : Module.finrank ℝ W₂(E') = Module.finrank ℝ E' + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (E' × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]

private theorem measure_graph_eq_zero {g : E' → ℝ} (hg : Continuous g) :
    (volume : Measure W₂(E')) {p : W₂(E') | p.snd = g p.fst} = 0 := by
  let G : Set (E' × ℝ) := {q | q.2 = g q.1}; change (volume : Measure W₂(E')) (ofLp₂ ⁻¹' G) = 0
  have hG : MeasurableSet G := measurableSet_eq_fun measurable_snd (by fun_prop)
  rw [(WithLp.volume_preserving_ofLp E' ℝ).measure_preimage hG.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply hG]
  simp [show ∀ x', Prod.mk x' ⁻¹' G = {g x'} from fun x' ↦ by ext r; simp [G]]

private theorem ae_ne_graph {g : E' → ℝ} (hg : Continuous g) :
    ∀ᵐ p : W₂(E') ∂volume, p.snd ≠ g p.fst := compl_mem_ae_iff.mpr (measure_graph_eq_zero hg)

private def fiberInteraction (s : ℝ) (A B : Set (E' × ℝ)) (x' y' : E') : ℝ≥0∞ :=
  ∫⁻ r in Prod.mk x' ⁻¹' A, ∫⁻ ρ in Prod.mk y' ⁻¹' B,
    (ENNReal.ofReal √(‖x' - y'‖ ^ 2 + (r - ρ) ^ 2))⁻¹ ^ ((Module.finrank ℝ W₂(E') : ℝ) + s)

private theorem nonlocalInteraction_withLp_eq (s : ℝ) {A B : Set (E' × ℝ)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    nonlocalInteraction s (ofLp₂ ⁻¹' A) (ofLp₂ ⁻¹' B) =
        (∫⁻ x' : E', ∫⁻ y' : E', fiberInteraction s A B x' y') ∧
      Measurable (Function.uncurry (fiberInteraction s A B)) := by
  let α : ℝ := (Module.finrank ℝ W₂(E') : ℝ) + s; let Φ := (MeasurableEquiv.toLp 2 (E' × ℝ)).symm
  have hΦ_coe : (Φ : W₂(E') → E' × ℝ) = ofLp₂ := rfl
  have hΦ : MeasurePreserving Φ volume volume := WithLp.volume_preserving_ofLp E' ℝ
  let K (p q : E' × ℝ) : ℝ≥0∞ := (ENNReal.ofReal √(‖p.1 - q.1‖ ^ 2 + (p.2 - q.2) ^ 2))⁻¹ ^ α
  have hK_m : Measurable (Function.uncurry K) :=
    (by fun_prop : Continuous fun pq : (E' × ℝ) × (E' × ℝ) ↦
      √(‖pq.1.1 - pq.2.1‖ ^ 2 + (pq.1.2 - pq.2.2) ^ 2)).measurable.ennreal_ofReal.inv.pow_const α
  let F (p q : E' × ℝ) : ℝ≥0∞ := (A ×ˢ B).indicator (Function.uncurry K) (p, q)
  have hF_m : Measurable (Function.uncurry F) := hK_m.indicator (hA.prod hB)
  have hJF (x' y' : E') : (∫⁻ r, ∫⁻ ρ, F (x', r) (y', ρ)) = fiberInteraction s A B x' y' := by
    rw [show (∫⁻ r : ℝ, ∫⁻ ρ : ℝ, F (x', r) (y', ρ)) = ∫⁻ r : ℝ, (Prod.mk x' ⁻¹' A).indicator
        (fun r ↦ ∫⁻ ρ : ℝ, (Prod.mk y' ⁻¹' B).indicator (fun ρ ↦ K (x', r) (y', ρ)) ρ) r from
      lintegral_congr fun r ↦ by
        by_cases hr : (x', r) ∈ A
        · have hr' : r ∈ Prod.mk x' ⁻¹' A := hr; rw [indicator_of_mem hr']
          exact lintegral_congr fun ρ ↦ by by_cases hρ : (y', ρ) ∈ B <;> simp [F, hr, hρ]
        · simp [F, hr], lintegral_indicator (hA.preimage (by fun_prop))]
    exact lintegral_congr fun r ↦ lintegral_indicator (hB.preimage (by fun_prop)) _
  refine ⟨?_, ?_⟩
  · rw [← hΦ_coe, nonlocalInteraction_comm, nonlocalInteraction_def]
    have hstep : (∫⁻ y in Φ ⁻¹' A, ∫⁻ x in Φ ⁻¹' B, (ENNReal.ofReal ‖x - y‖)⁻¹ ^ α) =
        ∫⁻ p in A, ∫⁻ q in B, K p q := by
      rw [← hΦ.setLIntegral_comp_preimage_emb Φ.measurableEmbedding (fun p ↦ ∫⁻ q in B, K p q) A]
      refine lintegral_congr fun y ↦ ?_
      rw [← hΦ.setLIntegral_comp_preimage_emb Φ.measurableEmbedding (K (Φ y)) B]
      exact lintegral_congr fun x ↦ by
        have hnorm : ‖x - y‖ = √(‖(Φ y).1 - (Φ x).1‖ ^ 2 + ((Φ y).2 - (Φ x).2) ^ 2) := by
          rw [norm_sub_rev, WithLp.prod_norm_eq_of_L2]; simp [Φ, Real.norm_eq_abs, sq_abs]
        simp only [K, hnorm]
    rw [hstep, ← lintegral_indicator hA]; simp_rw [← lintegral_indicator hB]
    rw [show (∫⁻ p : E' × ℝ, A.indicator (fun p ↦ ∫⁻ q : E' × ℝ, B.indicator (K p) q) p) =
        ∫⁻ p : E' × ℝ, ∫⁻ q : E' × ℝ, F p q from lintegral_congr fun p ↦ by
      by_cases hp : p ∈ A
      · rw [indicator_of_mem hp]
        exact lintegral_congr fun q ↦ by by_cases hq : q ∈ B <;> simp [F, hp, hq]
      · simp [F, hp]]
    let g1 (p : E' × ℝ) : ℝ≥0∞ := ∫⁻ q, F p q
    rw [show (∫⁻ p : E' × ℝ, ∫⁻ q : E' × ℝ, F p q) = ∫⁻ x' : E', ∫⁻ r : ℝ, g1 (x', r) by
      rw [Measure.volume_eq_prod]
      exact lintegral_prod g1 hF_m.lintegral_prod_right'.aemeasurable]
    refine lintegral_congr fun x' ↦ (lintegral_congr fun r ↦ show g1 (x', r) =
        ∫⁻ y' : E', ∫⁻ ρ : ℝ, F (x', r) (y', ρ) from by
      dsimp [g1]; rw [Measure.volume_eq_prod]
      exact lintegral_prod _ (hF_m.comp (measurable_const.prodMk measurable_id)).aemeasurable
      ).trans ?_
    have hm3' : Measurable (Function.uncurry fun r y' ↦ ∫⁻ ρ : ℝ, F (x', r) (y', ρ)) :=
      (hF_m.comp (by fun_prop : Measurable fun p : (ℝ × E') × ℝ ↦
        ((x', p.1.1), (p.1.2, p.2)))).lintegral_prod_right'
    rw [lintegral_lintegral_swap hm3'.aemeasurable]; exact lintegral_congr (hJF x')
  · rw [show Function.uncurry (fiberInteraction s A B) =
        fun xy : E' × E' ↦ ∫⁻ r : ℝ, ∫⁻ ρ : ℝ, F (xy.1, r) (xy.2, ρ) from
      funext fun ⟨x', y'⟩ ↦ (hJF x' y').symm]
    exact (hF_m.comp (by fun_prop : Measurable fun q : ((E' × E') × ℝ) × ℝ ↦
      ((q.1.1.1, q.1.2), (q.1.1.2, q.2)))).lintegral_prod_right'.lintegral_prod_right'

private def quadKernelError (s : ℝ) (u : E' → ℝ) : ℝ≥0∞ :=
  ∫⁻ x' : E', ∫⁻ y' : E', ENNReal.ofReal ((u x' - u y') ^ 2) *
    (ENNReal.ofReal ‖x' - y'‖)⁻¹ ^ ((Module.finrank ℝ W₂(E') : ℝ) + s)

private theorem slab_nonlocalInteraction_le {s : ℝ} (hs0 : 0 < s) {v : E' → ℝ}
    (hv : Continuous v) (hv_nonneg : ∀ x', 0 ≤ v x') :
    nonlocalInteraction s (ofLp₂ ⁻¹' {p : E' × ℝ | 0 < p.2 ∧ p.2 < v p.1})
        (ofLp₂ ⁻¹' {q : E' × ℝ | v q.1 < q.2}) ≤
      nonlocalInteraction s (ofLp₂ ⁻¹' {p : E' × ℝ | 0 < p.2 ∧ p.2 < v p.1})
          (ofLp₂ ⁻¹' {q : E' × ℝ | q.2 ≤ 0}) + 2⁻¹ * quadKernelError s v := by
  let α : ℝ := (Module.finrank ℝ W₂(E') : ℝ) + s; have hα : 0 ≤ α := by positivity
  let S : Set (E' × ℝ) := {p | 0 < p.2 ∧ p.2 < v p.1}; let U : Set (E' × ℝ) := {q | v q.1 < q.2}
  let L0 : Set (E' × ℝ) := {q | q.2 ≤ 0}
  have hS_m : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (by fun_prop))
  have hU_m : MeasurableSet U := measurableSet_lt (by fun_prop) measurable_snd
  have hL0_m : MeasurableSet L0 := measurableSet_le measurable_snd measurable_const
  obtain ⟨hIU_eq, hm_IU⟩ := nonlocalInteraction_withLp_eq s hS_m hU_m
  obtain ⟨hIL_eq, hm_IL⟩ := nonlocalInteraction_withLp_eq s hS_m hL0_m
  let I_U := fiberInteraction s S U; let I_L := fiberInteraction s S L0
  let I_Q (x' y' : E') := ENNReal.ofReal ((v x' - v y') ^ 2) * (ENNReal.ofReal ‖x' - y'‖)⁻¹ ^ α
  have hpt (x' y' : E') : I_U x' y' + I_U y' x' ≤ I_L x' y' + I_L y' x' + I_Q x' y' := by
    let f : ℝ → ℝ≥0∞ := fun u ↦ (ENNReal.ofReal √(‖x' - y'‖ ^ 2 + u ^ 2))⁻¹ ^ α
    have hf : Measurable f := (by fun_prop : Continuous fun u : ℝ ↦
      √(‖x' - y'‖ ^ 2 + u ^ 2)).measurable.ennreal_ofReal.inv.pow_const α
    rw [show I_U y' x' = ∫⁻ r in Ioo 0 (v y'), ∫⁻ ρ in Ioi (v x'), f (r - ρ) by
        dsimp [I_U, fiberInteraction, S, U, f]; simp_rw [norm_sub_rev y' x']; rfl,
      show I_L y' x' = ∫⁻ r in Ioo 0 (v y'), ∫⁻ ρ in Iic 0, f (r - ρ) by
        dsimp [I_L, fiberInteraction, S, L0, f]; simp_rw [norm_sub_rev y' x']; rfl]
    exact setLIntegral_Ioo_Ioi_symm_le hf (fun u ↦ by dsimp [f]; rw [neg_sq])
      (fun u ↦ ker_rpow_le (norm_nonneg _) u hα) (hv_nonneg x') (hv_nonneg y')
  have htwo (G : E' → E' → ℝ≥0∞) (hmG : Measurable (Function.uncurry G)) :
      2 * (∫⁻ x' : E', ∫⁻ y' : E', G x' y') = ∫⁻ x' : E', ∫⁻ y' : E', (G x' y' + G y' x') := by
    have hm_sw : Measurable (Function.uncurry fun x' y' ↦ G y' x') := hmG.comp measurable_swap
    rw [two_mul]; conv_lhs => rhs; rw [← lintegral_lintegral_swap hm_sw.aemeasurable]
    exact (lintegral_add_left hmG.lintegral_prod_right' _).symm.trans (lintegral_congr fun x' ↦
      (lintegral_add_left (hmG.comp (measurable_const.prodMk measurable_id)) _).symm)
  have hm_LL : Measurable fun p : E' × E' ↦ I_L p.1 p.2 + I_L p.2 p.1 :=
    hm_IL.add (hm_IL.comp measurable_swap)
  have hm_LL2 (x' : E') : Measurable fun y' : E' ↦ I_L x' y' + I_L y' x' :=
    hm_LL.comp (measurable_const.prodMk measurable_id)
  have hsum_R : (∫⁻ x' : E', ∫⁻ y' : E', (I_L x' y' + I_L y' x' + I_Q x' y')) =
      2 * (∫⁻ x' : E', ∫⁻ y' : E', I_L x' y') + quadKernelError s v := by
    rw [htwo I_L hm_IL]; simp_rw [lintegral_add_left (hm_LL2 _)]
    rw [lintegral_add_left hm_LL.lintegral_prod_right']; rfl
  have h2 : 2 * nonlocalInteraction s (ofLp₂ ⁻¹' S) (ofLp₂ ⁻¹' U) ≤
      2 * (nonlocalInteraction s (ofLp₂ ⁻¹' S) (ofLp₂ ⁻¹' L0) + 2⁻¹ * quadKernelError s v) := by
    rw [hIU_eq, hIL_eq, mul_add, ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul, htwo I_U hm_IU, ← hsum_R]
    exact lintegral_mono fun x' ↦ lintegral_mono fun y' ↦ hpt x' y'
  have h3 := mul_le_mul_right h2 2⁻¹
  rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
    one_mul, one_mul] at h3

private theorem quadKernelError_le {s R₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hR₀ : 0 < R₀) :
    ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ {u : E' → ℝ} {L B : ℝ}, Continuous u → 0 ≤ L → 0 ≤ B →
      (∀ x', |u x'| ≤ B) → (∀ x', x' ∉ ball (0 : E') R₀ → u x' = 0) →
      (∀ x' y', |u x' - u y'| ≤ L * ‖x' - y'‖) →
      quadKernelError s u ≤ ENNReal.ofReal (Cq * (L ^ 2 + B ^ 2)) := by
  let m' : ℝ := (Module.finrank ℝ E' : ℝ); let α : ℝ := (Module.finrank ℝ W₂(E') : ℝ) + s
  have hα_eq : α = m' + 1 + s := by dsimp [α, m']; rw [finrank_withLp_prod_real]; push_cast; ring
  let vol (r : ℝ) : ℝ := (volume : Measure E').real (ball (0 : E') r)
  have hvol (r : ℝ) : (volume : Measure E') (ball (0 : E') r) = ENNReal.ofReal (vol r) :=
    (ENNReal.ofReal_toReal measure_ball_ne_top).symm
  have hv_nn (r : ℝ) : 0 ≤ vol r := ENNReal.toReal_nonneg
  let Cn : ℝ := m' * vol 1 * ((2 * R₀) ^ (m' + (2 - α)) / (m' + (2 - α)))
  let Cf : ℝ := 4 * vol 1 * ((2 : ℝ) ^ m' / (1 - (2 : ℝ) ^ (m' - α)) * (2 * R₀) ^ (m' - α))
  have ⟨hm2α, hmα⟩ : 0 < m' + (2 - α) ∧ m' - α < 0 :=
    ⟨by rw [hα_eq]; linarith, by rw [hα_eq]; linarith⟩
  have h1_sub : (0 : ℝ) < 1 - (2 : ℝ) ^ (m' - α) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hmα)
  have ⟨hCn, hCf⟩ : 0 ≤ Cn ∧ 0 ≤ Cf :=
    ⟨by have := hv_nn 1; dsimp [Cn, m']; positivity, by have := hv_nn 1; dsimp [Cf]; positivity⟩
  let Cq : ℝ := 2 * vol R₀ * max Cn Cf
  refine ⟨Cq, by have := hv_nn R₀; dsimp [Cq]; positivity,
    fun {u L B} hu hL hB hu_bdd hu_supp hu_lip ↦ ?_⟩
  let I (x' y' : E') := ENNReal.ofReal ((u x' - u y') ^ 2) * (ENNReal.ofReal ‖x' - y'‖)⁻¹ ^ α
  have hI_m : Measurable (Function.uncurry I) :=
    (by fun_prop : Continuous fun pq : E' × E' ↦
        (u pq.1 - u pq.2) ^ 2).measurable.ennreal_ofReal.mul
      ((measurable_fst.sub measurable_snd).norm.ennreal_ofReal.inv.pow_const α)
  have hstep1 : quadKernelError s u ≤ 2 * ∫⁻ x' in ball (0 : E') R₀, ∫⁻ y' : E', I x' y' := by
    dsimp [quadKernelError]; rw [← lintegral_add_compl (fun x' ↦ ∫⁻ y' : E', I x' y')
      (measurableSet_ball (x := (0 : E')) (ε := R₀)), two_mul]
    refine add_le_add le_rfl ?_
    rw [setLIntegral_congr_fun measurableSet_ball.compl fun x' hx' ↦ by
      rw [← lintegral_add_compl (I x') (measurableSet_ball (x := (0 : E')) (ε := R₀)),
        setLIntegral_congr_fun (g := fun _ ↦ 0) measurableSet_ball.compl fun y' hy' ↦ by
          simp [I, hu_supp x' hx', hu_supp y' hy'], lintegral_zero, add_zero]]
    refine (setLIntegral_le_lintegral _ _).trans_eq
      ((lintegral_lintegral_swap hI_m.aemeasurable).trans ?_)
    exact lintegral_congr fun x' ↦ lintegral_congr fun y' ↦ by
      dsimp [I]; rw [show (u y' - u x') ^ 2 = (u x' - u y') ^ 2 by ring, norm_sub_rev]
  have hinner (x' : E') : (∫⁻ y' : E', I x' y') ≤ ENNReal.ofReal (L ^ 2 * Cn + B ^ 2 * Cf) := by
    rw [← lintegral_add_compl _ (measurableSet_closedBall (x := x') (ε := 2 * R₀))]
    have hnear : ∫⁻ y' in closedBall x' (2 * R₀), I x' y' ≤ ENNReal.ofReal (L ^ 2 * Cn) := by
      refine (lintegral_mono fun y' ↦ ?_).trans_eq (by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          TauCeti.setLIntegral_closedBall_enorm_sub_rpow (by linarith : -m' < 2 - α)
            (by positivity) x', ← ENNReal.ofReal_mul (sq_nonneg L)])
      by_cases hxy : x' = y'
      · subst hxy; simp [I]
      · have hpos : 0 < ‖x' - y'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        have hsq : (u x' - u y') ^ 2 ≤ L ^ 2 * ‖x' - y'‖ ^ 2 := (sq_abs _).symm.trans_le
          ((pow_le_pow_left₀ (abs_nonneg _) (hu_lip x' y') 2).trans_eq (mul_pow _ _ 2))
        refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal hsq) _).trans_eq ?_
        rw [ENNReal.ofReal_mul (sq_nonneg L), mul_assoc]; congr 1
        rw [← ofReal_norm, ← ENNReal.ofReal_inv_of_pos hpos,
          ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hpos), ENNReal.ofReal_rpow_of_pos hpos,
          ← ENNReal.ofReal_mul (sq_nonneg _), Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le,
          ← Real.rpow_natCast _ 2, ← Real.rpow_add hpos, Nat.cast_ofNat]; ring_nf
    have hfar : ∫⁻ y' in (closedBall x' (2 * R₀))ᶜ, I x' y' ≤ ENNReal.ofReal (B ^ 2 * Cf) := by
      rw [show (closedBall x' (2 * R₀))ᶜ = {y' : E' | 2 * R₀ < dist y' x'} by ext; simp [not_le]]
      have htail := TauCeti.setLIntegral_ofReal_dist_rpow_neg_le (μ := (volume : Measure E'))
        (y := x') (A := volume (ball (0 : E') 1)) (n := m') (s := α) (R := 2 * R₀)
        (fun ρ hρ ↦ by
          rw [Measure.addHaar_ball_of_pos volume x' ((mul_pos zero_lt_two hR₀).trans hρ),
            Real.rpow_natCast, mul_comm]) (by rw [hα_eq]; linarith) (by positivity)
      refine ((setLIntegral_mono' ((continuous_id.dist continuous_const).measurable
          measurableSet_Ioi) (g := fun y' ↦ ENNReal.ofReal ((2 * B) ^ 2) *
            ENNReal.ofReal (dist y' x' ^ (-α))) fun y' hy' ↦ ?_).trans_eq
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans
        ((mul_le_mul_right htail _).trans_eq ?_)
      · have hd_pos : 0 < dist y' x' := (mul_pos zero_lt_two hR₀).trans hy'
        dsimp [I]; rw [show ‖x' - y'‖ = dist y' x' by rw [dist_comm, dist_eq_norm],
          ← ENNReal.ofReal_inv_of_pos hd_pos, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hd_pos),
          Real.inv_rpow hd_pos.le, ← Real.rpow_neg hd_pos.le]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (by nlinarith [abs_le.mp (hu_bdd x'), abs_le.mp (hu_bdd y')])) _
      · rw [hvol 1, ← ENNReal.ofReal_mul (hv_nn 1), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp [Cf]; ring
    exact (add_le_add hnear hfar).trans_eq
      (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  refine (hstep1.trans (mul_le_mul_right (lintegral_mono hinner) 2)).trans ?_
  rw [setLIntegral_const, hvol R₀, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul zero_le_two]
  refine ENNReal.ofReal_le_ofReal ?_; have := hv_nn R₀; dsimp [Cq]
  have hm : L ^ 2 * Cn + B ^ 2 * Cf ≤ max Cn Cf * (L ^ 2 + B ^ 2) := by
    nlinarith [le_max_left Cn Cf, le_max_right Cn Cf, sq_nonneg L, sq_nonneg B]
  nlinarith

omit [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] in
private def reflectSndEquiv : W₂(E') ≃ₗᵢ[ℝ] W₂(E') where
  toFun p := WithLp.toLp 2 (p.fst, -p.snd)
  invFun p := WithLp.toLp 2 (p.fst, -p.snd)
  map_add' p q := (WithLp.equiv 2 _).injective (by ext <;> simp [add_comm])
  map_smul' c p := (WithLp.equiv 2 _).injective (by ext <;> simp)
  left_inv p := (WithLp.equiv 2 _).injective (by ext <;> simp)
  right_inv p := (WithLp.equiv 2 _).injective (by ext <;> simp)
  norm_map' p := by
    change ‖WithLp.toLp 2 (p.fst, -p.snd)‖ = ‖p‖; simp [WithLp.prod_norm_eq_of_L2]

private theorem upper_slab_interaction_le {s : ℝ} (hs0 : 0 < s) {u : E' → ℝ} (hu : Continuous u) :
    nonlocalInteraction s {p : W₂(E') | 0 < p.snd ∧ ¬ u p.fst < p.snd}
        ({p : W₂(E') | 0 < p.snd} \ {p : W₂(E') | 0 < p.snd ∧ ¬ u p.fst < p.snd}) ≤
      nonlocalInteraction s {p : W₂(E') | 0 < p.snd ∧ ¬ u p.fst < p.snd}
          {p : W₂(E') | 0 < p.snd}ᶜ + 2⁻¹ * quadKernelError s u := by
  let v : E' → ℝ := fun x' ↦ max (u x') 0; have hv_c : Continuous v := hu.max continuous_const
  have hQ : quadKernelError s v ≤ quadKernelError s u :=
    lintegral_mono fun x' ↦ lintegral_mono fun y' ↦ mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (by simp only [v, max_def]; split_ifs <;> nlinarith)) _
  have hAn_ae : {p : W₂(E') | 0 < p.snd ∧ ¬ u p.fst < p.snd} =ᵐ[volume]
      ofLp₂ ⁻¹' {p : E' × ℝ | 0 < p.2 ∧ p.2 < v p.1} := by
    filter_upwards [ae_ne_graph hv_c] with p hne
    exact ⟨fun ⟨h0, hle⟩ ↦
        ⟨h0, lt_of_le_of_ne ((not_lt.mp hle).trans (le_max_left _ _)) hne⟩,
      fun ⟨h0, hlt⟩ ↦ ⟨h0, not_lt.mpr
        ((lt_max_iff.mp hlt).elim le_of_lt fun h ↦ (lt_irrefl 0 (h0.trans h)).elim)⟩⟩
  rw [nonlocalInteraction_congr_ae s hAn_ae (by rw [show
        {p : W₂(E') | 0 < p.snd} \ {p : W₂(E') | 0 < p.snd ∧ ¬ u p.fst < p.snd} =
          ofLp₂ ⁻¹' {q : E' × ℝ | v q.1 < q.2} by
        ext p; change (0 < p.snd ∧ ¬ (0 < p.snd ∧ ¬ u p.fst < p.snd)) ↔ max (u p.fst) 0 < p.snd
        rw [max_lt_iff]; tauto]),
    nonlocalInteraction_congr_ae s hAn_ae (by rw [show ({p : W₂(E') | 0 < p.snd})ᶜ =
        ofLp₂ ⁻¹' {q : E' × ℝ | q.2 ≤ 0} by ext p; change ¬ 0 < p.snd ↔ p.snd ≤ 0; exact not_lt])]
  exact (slab_nonlocalInteraction_le hs0 hv_c fun _ ↦ le_max_right _ _).trans
    (add_le_add_right (mul_le_mul_right hQ _) _)

private theorem epigraph_fractionalPerimeter_le {s : ℝ} (hs0 : 0 < s) {Ω : Set W₂(E')}
    (hΩ : NullMeasurableSet Ω volume) {u : E' → ℝ} (hu : Continuous u)
    (hPerH : fractionalPerimeter s {p : W₂(E') | 0 < p.snd} Ω < ⊤)
    (hagree : {p : W₂(E') | u p.fst < p.snd} \ Ω = {p : W₂(E') | 0 < p.snd} \ Ω) :
    fractionalPerimeter s {p : W₂(E') | u p.fst < p.snd} Ω ≤
      fractionalPerimeter s {p : W₂(E') | 0 < p.snd} Ω + 3 * quadKernelError s u := by
  let H : Set W₂(E') := {p | 0 < p.snd}; let Fu : Set W₂(E') := {p | u p.fst < p.snd}
  have hH_null : NullMeasurableSet H volume :=
    (isOpen_lt continuous_const (WithLp.continuous_snd 2 E' ℝ)).measurableSet.nullMeasurableSet
  have hFu_null : NullMeasurableSet Fu volume :=
    (isOpen_lt (hu.comp (WithLp.continuous_fst 2 E' ℝ))
      (WithLp.continuous_snd 2 E' ℝ)).measurableSet.nullMeasurableSet
  let An : Set W₂(E') := H \ Fu; let Ap : Set W₂(E') := Fu \ H
  have hI1 : nonlocalInteraction s An (H \ An) ≤
      nonlocalInteraction s An Hᶜ + 2⁻¹ * quadKernelError s u := upper_slab_interaction_le hs0 hu
  have hI2 : nonlocalInteraction s Ap (Hᶜ \ Ap) ≤
      nonlocalInteraction s Ap H + 2⁻¹ * quadKernelError s u := by
    let S_n : Set W₂(E') := {p | 0 < p.snd ∧ ¬ (-u p.fst) < p.snd}
    have h0_ae := ae_ne_graph (continuous_const : Continuous fun _ : E' ↦ (0 : ℝ))
    have hAp_ae : reflectSndEquiv ⁻¹' Ap =ᵐ[volume] S_n := by
      filter_upwards [h0_ae, ae_ne_graph hu.neg] with p hp0 hpu
      change (u p.fst < -p.snd ∧ ¬ 0 < -p.snd) ↔ (0 < p.snd ∧ ¬ -u p.fst < p.snd)
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne (by linarith) hp0.symm, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨lt_neg.mpr (lt_of_le_of_ne (not_lt.mp h2) hpu), by linarith⟩⟩
    have hHc_ae : reflectSndEquiv ⁻¹' (Hᶜ \ Ap) =ᵐ[volume] H \ S_n := by
      filter_upwards [h0_ae, ae_ne_graph hu.neg] with p hp0 hpu
      change (¬ 0 < -p.snd ∧ ¬ (u p.fst < -p.snd ∧ ¬ 0 < -p.snd)) ↔
        (0 < p.snd ∧ ¬ (0 < p.snd ∧ ¬ -u p.fst < p.snd))
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne (by linarith) hp0.symm,
        fun ⟨_, hle⟩ ↦ h2 ⟨lt_neg.mpr (lt_of_le_of_ne (not_lt.mp hle) hpu), h1⟩⟩,
        fun ⟨h0, h⟩ ↦ ⟨by linarith, fun ⟨hu', _⟩ ↦ h ⟨h0, by linarith⟩⟩⟩
    have hH_ae : reflectSndEquiv ⁻¹' H =ᵐ[volume] Hᶜ := by
      filter_upwards [h0_ae] with p hp0; change (0 < -p.snd) ↔ (¬ 0 < p.snd)
      exact ⟨fun h ↦ by linarith, fun h ↦ neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hp0)⟩
    rw [← nonlocalInteraction_preimage_lie s reflectSndEquiv Ap (Hᶜ \ Ap),
      ← nonlocalInteraction_preimage_lie s reflectSndEquiv Ap H,
      nonlocalInteraction_congr_ae s hAp_ae hHc_ae, nonlocalInteraction_congr_ae s hAp_ae hH_ae,
      ← show quadKernelError s (fun x' ↦ -u x') = quadKernelError s u from
        lintegral_congr fun x' ↦ lintegral_congr fun y' ↦ by
          rw [show (-u x' - -u y') ^ 2 = (u x' - u y') ^ 2 by ring]]
    exact upper_slab_interaction_le hs0 hu.neg
  have hI3 : nonlocalInteraction s An Ap ≤ quadKernelError s u := by
    let α : ℝ := (Module.finrank ℝ W₂(E') : ℝ) + s; have hα : 0 ≤ α := by positivity
    let vp : E' → ℝ := fun x' ↦ max (u x') 0; let vn : E' → ℝ := fun x' ↦ max (-u x') 0
    let Bn : Set (E' × ℝ) := {p | 0 < p.2 ∧ p.2 ≤ vp p.1}
    let Bp : Set (E' × ℝ) := {q | -vn q.1 < q.2 ∧ q.2 ≤ 0}
    have hBn_m : MeasurableSet Bn := (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (by fun_prop))
    have hBp_m : MeasurableSet Bp := (measurableSet_lt (by fun_prop) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
    refine (nonlocalInteraction_mono (show An ⊆ ofLp₂ ⁻¹' Bn from fun p ⟨h0, hle⟩ ↦
        ⟨h0, (not_lt.mp hle).trans (le_max_left _ _)⟩)
      (show Ap ⊆ ofLp₂ ⁻¹' Bp from fun p ⟨hu', h0⟩ ↦ by
        change u p.fst < p.snd at hu'; change ¬ 0 < p.snd at h0
        exact ⟨by dsimp [vn]; linarith [le_max_left (-u p.fst) 0], not_lt.mp h0⟩)).trans ?_
    rw [(nonlocalInteraction_withLp_eq s hBn_m hBp_m).1]
    refine lintegral_mono fun x' ↦ lintegral_mono fun y' ↦ ?_; dsimp [fiberInteraction]
    rw [show Prod.mk x' ⁻¹' Bn = Ioc 0 (vp x') from rfl,
      show Prod.mk y' ⁻¹' Bp = Ioc (-vn y') 0 from rfl]
    refine (lintegral_mono fun r ↦ lintegral_mono fun ρ ↦
      ker_rpow_le (norm_nonneg _) (r - ρ) hα).trans ?_
    simp only [setLIntegral_const, Real.volume_Ioc, sub_zero, zero_sub, neg_neg]
    rw [mul_assoc, ← ENNReal.ofReal_mul (le_max_right _ _), mul_comm,
      show max (-u y') 0 * vp x' = vp x' * vn y' by dsimp [vn]; ring]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (by simp only [vp, vn, max_def]; split_ifs <;> nlinarith [sq_nonneg (u x' - u y')])) _
  have hAnΩ : An ⊆ Ω := fun p hp ↦ by_contra fun h ↦ hp.2 (hagree ▸ ⟨hp.1, h⟩ : p ∈ Fu \ Ω).1
  have hApΩ : Ap ⊆ Ω := fun p hp ↦ by_contra fun h ↦ hp.2 (hagree.symm ▸ ⟨hp.1, h⟩ : p ∈ H \ Ω).1
  have hAn_Hc_fin : nonlocalInteraction s An Hᶜ < ⊤ :=
    (nonlocalInteraction_mono (fun p (hp : p ∈ An) ↦ (⟨hp.1, hAnΩ hp⟩ : p ∈ H ∩ Ω))
      Subset.rfl).trans_lt
      (by rw [fractionalPerimeter_def] at hPerH; exact le_self_add.trans_lt hPerH)
  have hAp_H_fin : nonlocalInteraction s Ap H < ⊤ := by
    have h1 : nonlocalInteraction s Ap H ≤
        nonlocalInteraction s (H ∩ Ω) Ap + nonlocalInteraction s (H \ Ω) Ap := by
      rw [nonlocalInteraction_comm]; conv_lhs => rw [(inter_union_sdiff H Ω).symm]
      exact nonlocalInteraction_union_left s _ _ _
    refine (h1.trans ?_).trans_lt hPerH; rw [fractionalPerimeter_def]
    exact add_le_add (nonlocalInteraction_mono Subset.rfl fun _ hp ↦ hp.2)
      (nonlocalInteraction_mono Subset.rfl fun _ hp ↦ ⟨hp.2, hApΩ hp⟩)
  refine (ENNReal.add_le_add_iff_right hAn_Hc_fin.ne).mp
    ((ENNReal.add_le_add_iff_right hAp_H_fin.ne).mp ?_)
  rw [fractionalPerimeter_add_nonlocalInteraction_eq s hH_null hFu_null hΩ hagree]
  exact (by gcongr : _ ≤ fractionalPerimeter s H Ω +
    (nonlocalInteraction s An Hᶜ + 2⁻¹ * quadKernelError s u) +
    (nonlocalInteraction s Ap H + 2⁻¹ * quadKernelError s u) +
    2 * quadKernelError s u).trans_eq (by
    rw [← show 2⁻¹ * quadKernelError s u + 2⁻¹ * quadKernelError s u + 2 * quadKernelError s u =
        3 * quadKernelError s u by
      rw [← add_mul, ← add_mul, ENNReal.inv_two_add_inv_two]; norm_num]; ac_rfl)

omit [MeasurableSpace E'] [BorelSpace E'] in
private theorem exists_lipschitz_epigraph_testFieldFlow {Ω : Opens W₂(E')}
    (hΩ : Bornology.IsBounded (Ω : Set W₂(E'))) (T : 𝓓(Ω, W₂(E'))) :
    ∃ δ R₀ M L₀ : ℝ, 0 < δ ∧ 0 < R₀ ∧ 0 ≤ M ∧ 0 ≤ L₀ ∧ ∀ {t : ℝ}, |t| < δ →
      ∃ u : E' → ℝ, Continuous u ∧
        (fun x ↦ testFieldFlow T x t) '' {p | 0 < p.snd} = {p | u p.fst < p.snd} ∧
        (∀ x', |u x'| ≤ M * |t|) ∧ (∀ x', x' ∉ ball (0 : E') R₀ → u x' = 0) ∧
        (∀ x' y', |u x' - u y'| ≤ (L₀ * |t|) * ‖x' - y'‖) := by
  let T_bcf := TestFunction.toBoundedContinuousFunctionCLM ℝ T
  let M : ℝ := ‖T_bcf‖; have hM_nn : 0 ≤ M := norm_nonneg T_bcf
  obtain ⟨K, hK⟩ := T.contDiff.lipschitzWith_of_hasCompactSupport T.hasCompactSupport (by simp)
  obtain ⟨R₁, hR₁⟩ := hΩ.subset_ball (0 : W₂(E')); let R₀ : ℝ := max R₁ 1
  have hsupp : tsupport (T : W₂(E') → W₂(E')) ⊆ ball (0 : W₂(E')) R₀ :=
    T.tsupport_subset.trans (hR₁.trans (ball_subset_ball (le_max_left _ _)))
  let A : ℝ := (K : ℝ) * Real.exp (K : ℝ); have hA1_pos : 0 < A + 1 := by dsimp [A]; positivity
  refine ⟨min 1 (1 / (2 * (A + 1))), R₀, M, 2 * A, lt_min zero_lt_one (by positivity),
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), hM_nn, by dsimp [A]; positivity,
    fun {t} ht ↦ ?_⟩
  have ht1 : |t| ≤ 1 := ht.le.trans (min_le_left _ _)
  have hAt_half : A * |t| ≤ 1 / 2 := by
    have := hA1_pos.ne'
    have hmul := mul_le_mul_of_nonneg_left (ht.le.trans (min_le_right _ _)) hA1_pos.le
    rw [show (A + 1) * (1 / (2 * (A + 1))) = 1 / 2 by field_simp] at hmul
    nlinarith [abs_nonneg t]
  let w (y : W₂(E')) : W₂(E') := testFieldFlow T y (-t) - y
  have hw_bdd (y : W₂(E')) : ‖w y‖ ≤ M * |t| := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun τ ↦ testFieldFlow T y τ) (f' := fun τ ↦ T (testFieldFlow T y τ)) (s := univ)
      (fun τ _ ↦ (hasDerivAt_testFieldFlow T y τ).hasDerivWithinAt)
      (fun τ _ ↦ T_bcf.norm_coe_le_norm _) convex_univ (mem_univ 0) (mem_univ (-t))
    rwa [testFieldFlow_zero, sub_zero, norm_neg, Real.norm_eq_abs] at h
  have hw_supp {y : W₂(E')} (hy : R₀ ≤ ‖y‖) : w y = 0 :=
    sub_eq_zero.mpr (testFieldFlow_eq_of_notMem T
      (fun hm ↦ (not_lt_of_ge hy) (mem_ball_zero_iff.mp (hsupp hm))) (-t))
  have hw_lip (y₁ y₂ : W₂(E')) : ‖w y₁ - w y₂‖ ≤ (A * |t|) * ‖y₁ - y₂‖ := by
    let φ (τ : ℝ) : W₂(E') := (testFieldFlow T y₁ τ - y₁) - (testFieldFlow T y₂ τ - y₂)
    have hd : ∀ τ ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt φ
        (T (testFieldFlow T y₁ τ) - T (testFieldFlow T y₂ τ)) (Icc (-1) 1) τ := fun τ _ ↦
      (((hasDerivAt_testFieldFlow T y₁ τ).sub_const y₁).sub
        ((hasDerivAt_testFieldFlow T y₂ τ).sub_const y₂)).hasDerivWithinAt
    have hb : ∀ τ ∈ Icc (-1 : ℝ) 1,
        ‖T (testFieldFlow T y₁ τ) - T (testFieldFlow T y₂ τ)‖ ≤ A * ‖y₁ - y₂‖ := fun τ hτ ↦ by
      rw [← dist_eq_norm]; refine (hK.dist_le_mul _ _).trans ?_
      rw [testFieldFlow_eq_globalSolution T hK, testFieldFlow_eq_globalSolution T hK]
      refine (mul_le_mul_of_nonneg_left (ODE.dist_globalSolution_le _ hK y₁ y₂ τ)
        K.coe_nonneg).trans ?_
      rw [dist_eq_norm, show A * ‖y₁ - y₂‖ = (K : ℝ) * (‖y₁ - y₂‖ * Real.exp (K : ℝ)) by
        dsimp [A]; ring]; gcongr; exact mul_le_of_le_one_right K.coe_nonneg (abs_le.mpr hτ)
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ) (s := Icc (-1) 1)
      (x := (0 : ℝ)) (y := -t) hd hb (convex_Icc (-1) 1) ⟨by norm_num, by norm_num⟩
      ⟨by linarith [(abs_le.mp ht1).2], by linarith [(abs_le.mp ht1).1]⟩
    rw [show φ 0 = 0 by dsimp [φ]; rw [testFieldFlow_zero, sub_self, testFieldFlow_zero, sub_self,
        sub_self], sub_zero, sub_zero, norm_neg, Real.norm_eq_abs] at h
    exact h.trans_eq (mul_right_comm _ _ _)
  let ψ (x' : E') (r : ℝ) : ℝ := (testFieldFlow T (WithLp.toLp 2 (x', r)) (-t)).snd
  have hψ_eq (x' r) : ψ x' r = r + (w (WithLp.toLp 2 (x', r))).snd := by dsimp [ψ, w]; ring
  have hψ_co (x' : E') {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) : (1 / 2) * (r₂ - r₁) ≤ ψ x' r₂ - ψ x' r₁ := by
    have hdiff : |(w (WithLp.toLp 2 (x', r₂))).snd - (w (WithLp.toLp 2 (x', r₁))).snd| ≤
        (1 / 2) * (r₂ - r₁) :=
      (abs_snd_le_norm (w (WithLp.toLp 2 (x', r₂)) - w (WithLp.toLp 2 (x', r₁)))).trans
        ((hw_lip _ _).trans (by
          rw [show ‖WithLp.toLp 2 (x', r₂) - WithLp.toLp 2 (x', r₁)‖ = r₂ - r₁ by
            change ‖WithLp.toLp 2 (x' - x', r₂ - r₁)‖ = _
            rw [sub_self, WithLp.norm_toLp_snd, Real.norm_of_nonneg (sub_nonneg.mpr hr)]]
          exact mul_le_mul_of_nonneg_right hAt_half (sub_nonneg.mpr hr)))
    rw [hψ_eq, hψ_eq]; linarith [(abs_le.mp hdiff).1]
  have hψ_mono (x' : E') : StrictMono (ψ x') := fun _ _ hlt ↦ by linarith [hψ_co x' hlt.le]
  obtain ⟨_, hLf⟩ := exists_lipschitzWith_testFieldFlow T (-t)
  have hψ_cont (x' : E') : Continuous (ψ x') :=
    (WithLp.continuous_snd 2 E' ℝ).comp (hLf.continuous.comp (by fun_prop))
  have hw_snd (x' : E') (r : ℝ) : |(w (WithLp.toLp 2 (x', r))).snd| ≤ M * |t| :=
    (abs_snd_le_norm _).trans (hw_bdd _)
  have hroot (x' : E') : ∃ u ∈ Icc (-(M * |t|)) (M * |t|), ψ x' u = 0 :=
    intermediate_value_Icc (by nlinarith [hM_nn, abs_nonneg t]) (hψ_cont x').continuousOn
      ⟨by rw [hψ_eq]; linarith [(abs_le.mp (hw_snd x' (-(M * |t|)))).2],
        by rw [hψ_eq]; linarith [(abs_le.mp (hw_snd x' (M * |t|))).1]⟩
  let u (x') := (hroot x').choose; have hu0 (x') : ψ x' (u x') = 0 := (hroot x').choose_spec.2
  have hu_supp (x' : E') (hx' : x' ∉ ball (0 : E') R₀) : u x' = 0 := by
    have hnorm : R₀ ≤ ‖WithLp.toLp 2 (x', (0 : ℝ))‖ := by
      rw [WithLp.norm_toLp_fst]; exact not_lt.mp (by simpa [mem_ball_zero_iff] using hx')
    exact (hψ_mono x').injective ((hu0 x').trans
      (by rw [hψ_eq, hw_supp hnorm]; change 0 = 0 + (0 : ℝ); ring))
  have hu_lip (x' y' : E') : |u x' - u y'| ≤ (2 * A * |t|) * ‖x' - y'‖ := by
    have hd : ψ x' (u y') - ψ x' (u x') =
        (w (WithLp.toLp 2 (x', u y')) - w (WithLp.toLp 2 (y', u y'))).snd := by
      rw [WithLp.sub_snd, hu0 x', ← hu0 y', hψ_eq, hψ_eq]; ring
    have hc : |ψ x' (u y') - ψ x' (u x')| ≤ (A * |t|) * ‖x' - y'‖ := by
      rw [hd]; refine (abs_snd_le_norm _).trans ((hw_lip _ _).trans_eq ?_)
      change _ * ‖WithLp.toLp 2 (x' - y', u y' - u y')‖ = _; rw [sub_self, WithLp.norm_toLp_fst]
    rcases le_total (u x') (u y') with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]; linarith [hψ_co x' h, (abs_le.mp hc).2]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith [hψ_co x' h, (abs_le.mp hc).1]
  refine ⟨u, (LipschitzWith.of_dist_le_mul (K := ⟨2 * A * |t|, by dsimp [A]; positivity⟩)
      fun x' y' ↦ by rw [Real.dist_eq, dist_eq_norm]; exact hu_lip x' y').continuous, ?_,
    fun x' ↦ abs_le.mpr (hroot x').choose_spec.1, hu_supp, hu_lip⟩
  ext p; have hp_pair (z : W₂(E')) : WithLp.toLp 2 (z.fst, z.snd) = z :=
    (WithLp.equiv 2 (E' × ℝ)).injective (by ext <;> rfl)
  refine ⟨fun ⟨q, hq, hqp⟩ ↦ ?_, fun hp ↦ ⟨testFieldFlow T p (-t), ?_,
    by dsimp only; rw [← testFieldFlow_add, neg_add_cancel, testFieldFlow_zero]⟩⟩
  · subst hqp; dsimp only; refine (hψ_mono (testFieldFlow T q t).fst).lt_iff_lt.mp
      ((hu0 (testFieldFlow T q t).fst).trans_lt ?_)
    dsimp [ψ]; rwa [hp_pair, ← testFieldFlow_add, add_neg_cancel, testFieldFlow_zero]
  · have h := (hu0 p.fst).symm.trans_lt (hψ_mono _ hp); dsimp [ψ] at h; rwa [hp_pair] at h

private theorem isFractionalStationary_prod_snd_gt {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) : IsFractionalStationary s {p : W₂(E') | 0 < p.snd} := by
  let H : Set W₂(E') := {p | 0 < p.snd}; let ν₀ : W₂(E') := WithLp.toLp 2 (0, 1)
  have hν₀ : ‖ν₀‖ = 1 := by rw [WithLp.norm_toLp_snd, norm_one]
  have hH_eq : H = {p : W₂(E') | 0 < ⟪p, ν₀⟫_ℝ} := by
    ext p; change 0 < p.snd ↔ 0 < ⟪p.fst, (0 : E')⟫_ℝ + ⟪p.snd, (1 : ℝ)⟫_ℝ; simp
  have hH_null : NullMeasurableSet H volume :=
    (isOpen_lt continuous_const (WithLp.continuous_snd 2 E' ℝ)).measurableSet.nullMeasurableSet
  rw [isFractionalStationary_iff]
  refine ⟨hH_null, fun Ω hΩ ↦ (isFractionalStationaryOn_iff ..).mpr ?_⟩
  have hΩ_null : NullMeasurableSet (Ω : Set W₂(E')) volume :=
    Ω.isOpen.measurableSet.nullMeasurableSet
  have hPerH := hH_eq ▸ fractionalPerimeter_halfSpace_gt_lt_top hs0 hs1 hν₀ hΩ
  have hminH := hH_eq ▸ isFractionalMinimizerOn_halfSpace_gt hs0 hs1 hν₀ hΩ hΩ_null
  refine ⟨hH_null, hPerH, fun T ↦ ?_⟩
  let g (t : ℝ) : ℝ := (fractionalPerimeter s ((fun x ↦ testFieldFlow T x t) '' H) Ω).toReal
  have hg0 : g 0 = (fractionalPerimeter s H Ω).toReal := by dsimp [g]; congr 2; ext p; simp
  obtain ⟨δ, R₀, M, L₀, hδ, hR₀, hM, hL₀, hflow⟩ := exists_lipschitz_epigraph_testFieldFlow hΩ T
  obtain ⟨Cq, hCq, hQ_bound⟩ := quadKernelError_le (E' := E') hs0 hs1 hR₀
  let Ct : ℝ := 3 * Cq * (L₀ ^ 2 + M ^ 2); have hCt : 0 ≤ Ct := by dsimp [Ct]; positivity
  have hsq_bound {t : ℝ} (ht : |t| < δ) : |g t - g 0| ≤ Ct * t ^ 2 := by
    obtain ⟨u, hu_c, him, hu_bdd, hu_supp, hu_lip⟩ := hflow ht
    let Fu : Set W₂(E') := {p | u p.fst < p.snd}
    have hFu_eq : Fu = (fun x ↦ testFieldFlow T x t) '' H := him.symm
    have hagree : Fu \ (Ω : Set W₂(E')) = H \ Ω := hFu_eq ▸ testFieldFlow_image_sdiff_eq T H t
    have hFu_null := hFu_eq ▸ nullMeasurableSet_image_testFieldFlow T hH_null t
    have hle_min : fractionalPerimeter s H Ω ≤ fractionalPerimeter s Fu Ω :=
      (isFractionalMinimizerOn_iff s (Ω : Set W₂(E')) H |>.mp hminH).2.2 Fu hFu_null hagree
    have hQ := hQ_bound hu_c (mul_nonneg hL₀ (abs_nonneg t)) (mul_nonneg hM (abs_nonneg t))
      hu_bdd hu_supp hu_lip
    rw [show Cq * ((L₀ * |t|) ^ 2 + (M * |t|) ^ 2) = Cq * (L₀ ^ 2 + M ^ 2) * t ^ 2 by
      rw [mul_pow, mul_pow, sq_abs]; ring] at hQ
    have hupper : fractionalPerimeter s Fu Ω ≤
        fractionalPerimeter s H Ω + ENNReal.ofReal (Ct * t ^ 2) :=
      (epigraph_fractionalPerimeter_le hs0 hΩ_null hu_c hPerH hagree).trans (add_le_add_right (by
        rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num]
        exact (mul_le_mul_right hQ _).trans_eq (by
          rw [← ENNReal.ofReal_mul zero_le_three]; congr 1; dsimp [Ct]; ring)) _)
    have hFu_fin := hupper.trans_lt (ENNReal.add_lt_top.mpr ⟨hPerH, ENNReal.ofReal_lt_top⟩)
    rw [show g t = (fractionalPerimeter s Fu Ω).toReal by dsimp [g, H, Fu]; rw [him], hg0,
      abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono hFu_fin.ne hle_min))]
    have h1 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hPerH.ne, ENNReal.ofReal_ne_top⟩) hupper
    rw [ENNReal.toReal_add hPerH.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg hCt (sq_nonneg t))] at h1; linarith
  rw [hasDerivAt_iff_tendsto_slope_zero]; refine squeeze_zero_norm' ?_
    (tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using (continuous_abs.tendsto (0 : ℝ)).const_mul Ct))
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ),
    self_mem_nhdsWithin] with t ht_ball ht_ne
  change ‖t⁻¹ • (g (0 + t) - g 0)‖ ≤ Ct * |t|
  rw [zero_add, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
  refine (mul_le_mul_of_nonneg_left (hsq_bound (by simpa [Real.dist_eq] using ht_ball))
    (inv_nonneg.mpr (abs_nonneg t))).trans_eq ?_
  have hne : |t| ≠ 0 := abs_ne_zero.mpr ht_ne; rw [← sq_abs t]; field_simp [hne]
end EpigraphBounds
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private def orthoSplitEquiv {ν : E} (hν : ‖ν‖ = 1) : E ≃ₗᵢ[ℝ] WithLp 2 ((ℝ ∙ ν)ᗮ × ℝ) where
  toFun x := WithLp.toLp 2 (⟨x - ⟪x, ν⟫_ℝ • ν, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hν, one_pow, mul_one, sub_self]⟩, ⟪x, ν⟫_ℝ)
  map_add' x y := (WithLp.equiv 2 _).injective <| Prod.ext (Subtype.ext (by
    change (x + y) - ⟪x + y, ν⟫_ℝ • ν = (x - ⟪x, ν⟫_ℝ • ν) + (y - ⟪y, ν⟫_ℝ • ν)
    rw [inner_add_left, add_smul]; abel)) (inner_add_left x y ν)
  map_smul' c x := (WithLp.equiv 2 _).injective <| Prod.ext (Subtype.ext (by
    change c • x - ⟪c • x, ν⟫_ℝ • ν = c • (x - ⟪x, ν⟫_ℝ • ν)
    rw [real_inner_smul_left, mul_smul, smul_sub])) (real_inner_smul_left x ν c)
  invFun p := (p.fst : E) + p.snd • ν
  left_inv x := sub_add_cancel x (⟪x, ν⟫_ℝ • ν)
  right_inv p := by
    have h_in : ⟪(p.fst : E) + p.snd • ν, ν⟫_ℝ = p.snd := by
      rw [inner_add_left, Submodule.mem_orthogonal_singleton_iff_inner_left.mp p.fst.2, zero_add,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
    exact (WithLp.equiv 2 _).injective <| Prod.ext (Subtype.ext (by
      change (p.fst : E) + p.snd • ν - ⟪(p.fst : E) + p.snd • ν, ν⟫_ℝ • ν = p.fst
      rw [h_in, add_sub_cancel_right])) h_in
  norm_map' x := by
    have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_real
      (x := x - ⟪x, ν⟫_ℝ • ν) (y := ⟪x, ν⟫_ℝ • ν)
      (by rw [inner_sub_left, inner_smul_right, real_inner_smul_left, inner_smul_right,
            real_inner_self_eq_norm_sq, hν, one_pow, mul_one, sub_self])
    rw [sub_add_cancel, norm_smul, hν, mul_one] at hsq; rw [WithLp.prod_norm_eq_of_L2]
    change √(‖x - ⟪x, ν⟫_ℝ • ν‖ ^ 2 + ‖⟪x, ν⟫_ℝ‖ ^ 2) = ‖x‖
    rw [sq, sq, ← hsq, ← sq, Real.sqrt_sq (norm_nonneg x)]

/-- Every homogeneous open half-space `{x : E | 0 < ⟪x, ν⟫_ℝ}` (`0 < s < 1`, `‖ν‖ = 1`) in a
finite-dimensional real inner product space `E` is globally `s`-stationary. -/
theorem isFractionalStationary_halfSpace_gt {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {ν : E} (hν : ‖ν‖ = 1) : IsFractionalStationary s {x : E | 0 < ⟪x, ν⟫_ℝ} := by
  rcases eq_or_ne (Module.finrank ℝ E) 1 with hdim | _
  · have hν0 : ν ≠ 0 := fun h ↦ by simp [h] at hν
    have hspan : (ℝ ∙ ν) = ⊤ := eq_top_iff.mpr fun x _ ↦
      Submodule.mem_span_singleton.mpr (exists_smul_eq_of_finrank_eq_one hdim hν0 x)
    let f : ℝ ≃ₗᵢ[ℝ] E := (LinearIsometryEquiv.toSpanUnitSingleton ν hν).trans
      (LinearIsometryEquiv.ofTop E (ℝ ∙ ν) hspan)
    have hf_symm (x : E) : f.symm x = ⟪x, ν⟫_ℝ := f.injective (by
      rw [f.apply_symm_apply]
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ Submodule.mem_top : x ∈ _)
      simp [f, LinearIsometryEquiv.toSpanUnitSingleton, real_inner_smul_left, hν])
    rw [← show f.symm ⁻¹' Ioi (0 : ℝ) = {x : E | 0 < ⟪x, ν⟫_ℝ} by ext x; simp [hf_symm]]
    exact (isFractionalStationary_Ioi_zero hs0 hs1).preimage_linearIsometryEquiv f.symm
  · exact (isFractionalStationary_prod_snd_gt hs0 hs1).preimage_linearIsometryEquiv
      (orthoSplitEquiv hν)

/-- Every open half-space `{x : E | c < ⟪x, ν⟫_ℝ}` (`0 < s < 1`, `‖ν‖ = 1`) is globally
`s`-stationary. -/
theorem isFractionalStationary_halfSpace_gt_const {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {ν : E} (hν : ‖ν‖ = 1) (c : ℝ) : IsFractionalStationary s {x : E | c < ⟪x, ν⟫_ℝ} := by
  rw [show {x : E | c < ⟪x, ν⟫_ℝ} = (· + (-c) • ν) ⁻¹' {x : E | 0 < ⟪x, ν⟫_ℝ} by
    ext x; simp [inner_add_left, real_inner_smul_left, hν]]
  exact (isFractionalStationary_halfSpace_gt hs0 hs1 hν).preimage_addRight ((-c) • ν)

/-- Every open half-space `{x : E | ⟪x, ν⟫_ℝ < c}` (`0 < s < 1`, `‖ν‖ = 1`) is globally
`s`-stationary. -/
theorem isFractionalStationary_halfSpace_lt {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {ν : E} (hν : ‖ν‖ = 1) (c : ℝ) : IsFractionalStationary s {x : E | ⟪x, ν⟫_ℝ < c} := by
  rw [show {x : E | ⟪x, ν⟫_ℝ < c} = {x : E | -c < ⟪x, -ν⟫_ℝ} by ext x; simp]
  exact isFractionalStationary_halfSpace_gt_const hs0 hs1 (by simpa using hν) (-c)
end MeasureTheory
end
