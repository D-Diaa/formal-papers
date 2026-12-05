module

public import PaperLib.Topology.Baire.Pettis
import PaperLib.Topology.Baire.PolishGroupMetric
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.UniformSpace.Completion

/-!
# Polish Group Open Mapping Theorem and Splitting of Central Circle Extensions

This module develops two foundational structural results for Polish topological groups:

1. **Polish group open mapping theorem and compactness of extensions**: every continuous surjective
   homomorphism $f : G \to* K$ between Polish topological groups is an open map, proved via Pettis's
   theorem (`BaireMeasurableSet.div_self_mem_nhds_one`) and a successive-approximation scheme in a
   compatible complete metric on $G$. Via the generalized tube lemma, an extension of a compact
   group by a compact kernel along an open surjective continuous homomorphism is compact.
2. **Splitting of central `Circle`-extensions in compact abelian Polish groups**: if $G$ is a
   compact abelian Polish group, $p : G \to* \mathrm{Circle}$ is a continuous surjective
   homomorphism, and $\iota : \mathrm{Circle} \to* G$ is a continuous injective homomorphism with
   $\mathrm{range}(\iota) = \ker(p)$, then there exists a continuous homomorphism
   $s : \mathrm{Circle} \to* G$ with $p \circ s = \mathrm{id}$.
3. **Concrete witnesses on `Circle`**: non-degenerate instantiations on the central extension
   `MonoidHom.fst Circle Circle : Circle × Circle →* Circle`.

## Main declarations

- `TopologicalGroup.isOpenMap_of_continuous_surjective_hom`
- `TopologicalGroup.isCompact_of_isCompact_ker_of_surjective`
- `TopologicalGroup.exists_continuous_section_of_central_circle_extension`
- `TopologicalGroup.isOpenMap_fst_circle`, `TopologicalGroup.exists_continuous_section_prod_circle`
-/

@[expose] public section

open Set Filter Topology Pointwise

namespace TopologicalGroup

/-! ### Open Mapping Theorem and Compact Extensions for Polish Topological Groups -/

section PolishGroup

/-- **Polish group open mapping theorem**: every continuous surjective group homomorphism
between Polish topological groups is an open map. -/
theorem isOpenMap_of_continuous_surjective_hom
    {G K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [PolishSpace K]
    (f : G →* K) (hf_cont : Continuous f) (hf_surj : Function.Surjective f) : IsOpenMap f := by
  let := borel K; have : BorelSpace K := ⟨rfl⟩
  let mG := TopologicalSpace.upgradeIsCompletelyMetrizable G
  let : MetricSpace G := mG.toMetricSpace
  obtain ⟨N, d_L, d, hN_nonneg, _, hN_inv, hN_mul_le, hdL_def,
    hdL_nonneg, hdL_self, _, hdL_triangle, hd_def,
    _, hd_self, hd_symm, hd_triangle, hd_nhds_iff, hd_cauchy_tendsto⟩ :=
    exists_twoSidedMetric_of_polishGroup G
  obtain ⟨V_K, hV_K⟩ := Filter.exists_antitone_basis (𝓝 (1 : K))
  have hclos_div : ∀ W : Set G, closure (f '' W) * (closure (f '' W))⁻¹ ⊆
      closure (f '' (W * W⁻¹)) := by
    rintro W z ⟨a, ha, b, hb, hzab⟩; rw [Set.mem_inv] at hb
    have hab : (a, b⁻¹) ∈ closure ((f '' W) ×ˢ (f '' W)) :=
      (closure_prod_eq (s := f '' W) (t := f '' W)).symm ▸ mk_mem_prod ha hb
    refine closure_mono ?_ (image_closure_subset_closure_image
      (continuous_fst.mul continuous_snd.inv) ⟨(a, b⁻¹), hab, by simpa using hzab⟩)
    rintro _ ⟨⟨_, _⟩, ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, rfl⟩
    exact ⟨x * y⁻¹, ⟨x, hx, y⁻¹, by simpa using hy, rfl⟩, by simp [map_mul, map_inv]⟩
  have hnhds_one : ∀ U : Set G, U ∈ 𝓝 (1 : G) → f '' U ∈ 𝓝 (1 : K) := by
    intro U hU
    obtain ⟨r_cl, hr_cl_pos, hU_cl_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
    let U_cl : Set G := Metric.closedBall (1 : G) r_cl
    obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ :=
      (hd_nhds_iff 1 U_cl).mp (Metric.closedBall_mem_nhds 1 hr_cl_pos)
    let B_L (r : ℝ) : Set G := {x : G | d_L 1 x < r}
    have hBL_open : ∀ r : ℝ, IsOpen (B_L r) := fun r ↦ by
      rw [isOpen_iff_mem_nhds]; intro x hx; rw [hd_nhds_iff]
      refine ⟨r - d_L 1 x, sub_pos.mpr hx, fun y hy ↦ ?_⟩
      have h2 : d_L x y ≤ d x y := by rw [hd_def]; exact le_add_of_nonneg_right (hdL_nonneg _ _)
      dsimp [B_L]; linarith [hdL_triangle 1 x y]
    have hBL_one : ∀ r : ℝ, 0 < r → (1 : G) ∈ B_L r := fun r hr ↦ by
      dsimp [B_L]; rw [hdL_self]; exact hr
    have hsplit_nhds : ∀ (S : Set G) (n : ℕ), S ∈ 𝓝 (1 : G) →
        ∃ W : Set G, IsOpen W ∧ (1 : G) ∈ W ∧ W * W⁻¹ ⊆ S ∧ f '' (W * W⁻¹) ⊆ V_K n := by
      intro S n hS
      have h1_mem : S ∩ f ⁻¹' V_K n ∈ 𝓝 ((fun p : G × G ↦ p.1 * p.2⁻¹) (1, 1)) := by
        dsimp only; rw [inv_one, mul_one]; exact Filter.inter_mem hS
          (hf_cont.continuousAt.preimage_mem_nhds (by rw [map_one]; exact hV_K.mem n))
      have hpre := ((continuous_fst.mul continuous_snd.inv).continuousAt
        (x := ((1 : G), (1 : G)))).preimage_mem_nhds h1_mem
      rw [nhds_prod_eq, Filter.mem_prod_self_iff] at hpre; obtain ⟨A, hA_nhds, hA_sub⟩ := hpre
      obtain ⟨W, hW_sub, hW_open, h1W⟩ := mem_nhds_iff.mp hA_nhds; refine ⟨W, hW_open, h1W, ?_, ?_⟩
      · rintro _ ⟨a, ha, b, hb, rfl⟩; change a * b ∈ S
        exact inv_inv b ▸ (hA_sub (mk_mem_prod (hW_sub ha) (hW_sub (Set.mem_inv.mp hb)))).1
      · rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩; change f (a * b) ∈ V_K n
        exact inv_inv b ▸ (hA_sub (mk_mem_prod (hW_sub ha) (hW_sub (Set.mem_inv.mp hb)))).2
    have hdiv_nhds : ∀ W : Set G, IsOpen W → (1 : G) ∈ W →
        closure (f '' W) / closure (f '' W) ∈ 𝓝 (1 : K) := by
      intro W hW h1W
      refine isClosed_closure.measurableSet.baireMeasurableSet.div_self_mem_nhds_one fun hm ↦ ?_
      obtain ⟨t, htc, hcover⟩ := countable_cover_nhds (U := fun x : G ↦ (x * ·) '' W) fun x ↦
        ((Homeomorph.mulLeft x).isOpenMap W hW).mem_nhds ⟨1, h1W, mul_one x⟩
      have hK_cover : (univ : Set K) = ⋃ x ∈ t, (f x * ·) '' (f '' W) := by
        ext k; simp only [mem_univ, mem_iUnion, mem_image, true_iff, exists_prop]
        obtain ⟨g, rfl⟩ := hf_surj k; have hg : g ∈ ⋃ x ∈ t, (x * ·) '' W := by rw [hcover]; trivial
        simp only [mem_iUnion, mem_image, exists_prop] at hg; obtain ⟨x, hxt, w, hwW, rfl⟩ := hg
        exact ⟨x, hxt, f w, ⟨w, hwW, rfl⟩, (map_mul f x w).symm⟩
      exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty (hK_cover ▸
        isMeagre_biUnion htc fun x _ ↦ (hm.mono subset_closure).image_mul_left (f x))
    have hchoose_elem : ∀ (A W : Set G) (n : ℕ), IsOpen W → (1 : G) ∈ W →
        ∀ h ∈ closure (f '' A),
          ∃ g ∈ A, (f g)⁻¹ * h ∈ closure (f '' (W * W⁻¹)) ∧ (f g)⁻¹ * h ∈ V_K n := by
      intro A W n hW h1W h hh
      have hnhds1 : (fun y : K ↦ y⁻¹ * h) ⁻¹' (closure (f '' W) / closure (f '' W)) ∈ 𝓝 h :=
        (continuous_inv.mul_const h).continuousAt.preimage_mem_nhds
          (by simpa [inv_mul_cancel] using hdiv_nhds W hW h1W)
      have hnhds2 : (fun y : K ↦ y⁻¹ * h) ⁻¹' V_K n ∈ 𝓝 h :=
        (continuous_inv.mul_const h).continuousAt.preimage_mem_nhds
          (by simpa [inv_mul_cancel] using hV_K.mem n)
      obtain ⟨_, ⟨⟨u, hu, v, hv, huv⟩, hVK⟩, ⟨g, hgA, hfg⟩⟩ :=
        mem_closure_iff_nhds.mp hh _ (Filter.inter_mem hnhds1 hnhds2)
      refine ⟨g, hgA, ?_, hfg ▸ hVK⟩
      rw [show (f g)⁻¹ * h = u * v⁻¹ by rw [← div_eq_mul_inv, hfg]; exact huv.symm]
      exact hclos_div W ⟨u, hu, v⁻¹, by simpa using hv, rfl⟩
    have hchoose_elem_right : ∀ (A W : Set G), IsOpen W → (1 : G) ∈ W →
        ∀ h ∈ closure (f '' A), ∃ g ∈ A, h * (f g)⁻¹ ∈ closure (f '' (W⁻¹ * W)) := by
      intro A W hW h1W h hh
      obtain ⟨_, ⟨u, hu, v, hv, huv⟩, ⟨g, hgA, hfg⟩⟩ := mem_closure_iff_nhds.mp hh _
        (((continuous_const_mul h).comp continuous_inv).continuousAt.preimage_mem_nhds
          (by simpa [mul_inv_cancel] using hdiv_nhds W⁻¹ hW.inv (by simpa using h1W)))
      refine ⟨g, hgA, ?_⟩
      rw [show h * (f g)⁻¹ = u * v⁻¹ by
        simpa [Function.comp_def, div_eq_mul_inv, hfg] using huv.symm]
      simpa using hclos_div W⁻¹ ⟨u, hu, v⁻¹, by simpa using hv, rfl⟩
    let rad (n : ℕ) : ℝ := (1 / 4 : ℝ) ^ (n + 2) * δ₀
    have hrad_pos : ∀ n : ℕ, 0 < rad n := fun n ↦ by dsimp [rad]; positivity
    obtain ⟨W₀, hW₀_open, h1W₀, hW₀_BL, _⟩ :=
      hsplit_nhds (B_L (rad 0)) 0 ((hBL_open _).mem_nhds (hBL_one _ (hrad_pos 0)))
    refine Filter.mem_of_superset (hdiv_nhds W₀ hW₀_open h1W₀) ?_
    rintro _ ⟨u, hu, v, hv, rfl⟩; dsimp only; rw [div_eq_mul_inv]
    have hh_clos : u * v⁻¹ ∈ closure (f '' (W₀ * W₀⁻¹)) :=
      hclos_div W₀ ⟨u, hu, v⁻¹, by simpa using hv, rfl⟩
    let State (n : ℕ) := {t : G × Set G // IsOpen t.2 ∧ (1 : G) ∈ t.2 ∧
      if Even n then
        (f t.1)⁻¹ * (u * v⁻¹) ∈ closure (f '' (t.2 * t.2⁻¹)) ∧
        t.2 * t.2⁻¹ ⊆ B_L (3 * rad n) ∧
        (fun w : G ↦ t.1 * w * t.1⁻¹) '' (t.2 * t.2⁻¹) ⊆ B_L (rad n)
      else
        (u * v⁻¹) * (f t.1)⁻¹ ∈ closure (f '' (t.2⁻¹ * t.2)) ∧
        (f t.1)⁻¹ * (u * v⁻¹) ∈ V_K n ∧
        (fun w : G ↦ t.1⁻¹ * w * t.1) '' (t.2⁻¹ * t.2) ⊆ B_L (rad (n + 1))}
    let s₀ : State 0 := ⟨(1, W₀), hW₀_open, h1W₀, by
      simp only [Even.zero, ↓reduceIte]
      refine ⟨by simpa using hh_clos, fun x hx ↦ ?_, ?_⟩
      · have hx' := hW₀_BL hx; dsimp [B_L] at hx' ⊢; linarith [hrad_pos 0]
      · rintro _ ⟨w, hw, rfl⟩; simpa using hW₀_BL hw⟩
    have hstep_state : ∀ (n : ℕ) (s : State n), ∃ s' : State (n + 1),
        (Even n → d_L s.1.1 s'.1.1 < 3 * rad n ∧ d_L s.1.1⁻¹ s'.1.1⁻¹ < rad n ∧
          (fun w : G ↦ s.1.1 * (s'.1.1⁻¹ * w * s'.1.1) * s.1.1⁻¹) '' (s'.1.2⁻¹ * s'.1.2) ⊆
            B_L (rad (n + 1))) ∧
        (¬ Even n → d_L s.1.1 s'.1.1 < rad n ∧
          s.1.1⁻¹ * s'.1.1 ∈ (fun w : G ↦ s.1.1⁻¹ * w * s.1.1) '' (s.1.2⁻¹ * s.1.2)) := by
      intro n s; obtain ⟨hW_open, h1W, hcond⟩ := s.2
      rcases Nat.even_or_odd n with hev | hodd
      · simp only [hev, ↓reduceIte] at hcond; obtain ⟨hhp, hWB, hqWB⟩ := hcond
        let C_prev : Set G := {w : G | s.1.1 * w * s.1.1⁻¹ ∈ B_L (rad (n + 1))}
        have hC_nhds : C_prev ∈ 𝓝 (1 : G) :=
          (((continuous_const_mul s.1.1).mul_const s.1.1⁻¹).continuousAt).preimage_mem_nhds
            (by simpa [C_prev] using (hBL_open _).mem_nhds (hBL_one _ (hrad_pos (n + 1))))
        obtain ⟨V'₀, hV'₀_open, h1V'₀, hV'₀_sub, _⟩ :=
          hsplit_nhds (B_L (rad (n + 2)) ∩ C_prev) (n + 1)
            (Filter.inter_mem ((hBL_open _).mem_nhds (hBL_one _ (hrad_pos (n + 2)))) hC_nhds)
        let V' : Set G := V'₀ ∩ V'₀⁻¹
        have hV'_open : IsOpen V' := hV'₀_open.inter hV'₀_open.inv
        have h1V' : (1 : G) ∈ V' := ⟨h1V'₀, by simpa using h1V'₀⟩
        have hV'_inv : V'⁻¹ = V' := by ext x; simp [V', and_comm]
        have hV'_sub : V' * V'⁻¹ ⊆ B_L (rad (n + 2)) ∩ C_prev :=
          (Set.mul_subset_mul Set.inter_subset_left
            (Set.inv_subset_inv.mpr Set.inter_subset_left)).trans hV'₀_sub
        obtain ⟨g, hgW, hhg, hhg_VK⟩ := hchoose_elem (s.1.2 * s.1.2⁻¹) V' (n + 1) hV'_open h1V'
          ((f s.1.1)⁻¹ * (u * v⁻¹)) hhp
        let q' : G := s.1.1 * g
        let W'' : Set G := (fun x : G ↦ q'⁻¹ * x * q') ⁻¹' V'
        have hW''_open : IsOpen W'' := hV'_open.preimage ((continuous_const_mul q'⁻¹).mul_const q')
        have h1W'' : (1 : G) ∈ W'' := by simp [W'', h1V']
        have hW''_prod : W''⁻¹ * W'' = (fun w : G ↦ q' * w * q'⁻¹) '' (V' * V'⁻¹) := by
          ext x; simp only [Set.mem_mul, Set.mem_inv, Set.mem_preimage, Set.mem_image, W'']
          constructor
          · rintro ⟨a, ha, b, hb, rfl⟩
            refine ⟨(q'⁻¹ * a * q') * (q'⁻¹ * b * q'), ⟨q'⁻¹ * a * q', ?_, q'⁻¹ * b * q', ?_, rfl⟩,
              by group⟩
            · rw [show q'⁻¹ * a * q' = (q'⁻¹ * a⁻¹ * q')⁻¹ by group, ← hV'_inv]
              exact Set.inv_mem_inv.mpr ha
            · rw [← hV'_inv]; exact Set.inv_mem_inv.mpr hb
          · rintro ⟨_, ⟨v₁, hv₁, v₂, hv₂, rfl⟩, rfl⟩
            refine ⟨q' * v₁ * q'⁻¹, ?_, q' * v₂ * q'⁻¹, ?_, by group⟩
            · rw [show q'⁻¹ * (q' * v₁ * q'⁻¹)⁻¹ * q' = v₁⁻¹ by group, ← hV'_inv]
              exact Set.inv_mem_inv.mpr hv₁
            · rw [show q'⁻¹ * (q' * v₂ * q'⁻¹) * q' = v₂ by group, ← hV'_inv]; simpa using hv₂
        have hodd1 : ¬ Even (n + 1) := by rcases hev with ⟨k, rfl⟩; rintro ⟨m, hm⟩; omega
        refine ⟨⟨(q', W''), hW''_open, h1W'', ?_⟩, fun _ ↦ ⟨?_, ?_, ?_⟩, fun hne ↦ absurd hev hne⟩
        · simp only [hodd1, ↓reduceIte, hW''_prod]; refine ⟨?_, ?_, ?_⟩
          · have hmul_im : f '' ((fun w : G ↦ q' * w * q'⁻¹) '' (V' * V'⁻¹)) =
                (fun z : K ↦ f q' * z * (f q')⁻¹) '' (f '' (V' * V'⁻¹)) := by
              ext z; simp only [Set.mem_image, exists_exists_and_eq_and]
              exact exists_congr fun w ↦ and_congr_right fun _ ↦ by simp [map_mul, map_inv]
            rw [hmul_im, show (u * v⁻¹) * (f q')⁻¹ =
              f q' * ((f g)⁻¹ * ((f s.1.1)⁻¹ * (u * v⁻¹))) * (f q')⁻¹ by
                dsimp [q']; rw [map_mul]; group]
            exact image_closure_subset_closure_image
              ((continuous_const_mul (f q')).mul_const (f q')⁻¹) ⟨_, hhg, rfl⟩
          · rwa [show (f q')⁻¹ * (u * v⁻¹) = (f g)⁻¹ * ((f s.1.1)⁻¹ * (u * v⁻¹)) by
              dsimp [q']; rw [map_mul, mul_inv_rev, mul_assoc]]
          · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
            dsimp only; rw [show q'⁻¹ * (q' * w * q'⁻¹) * q' = w by group]; exact (hV'_sub hw).1
        · have h := hWB hgW; dsimp [B_L, q'] at h ⊢; rw [hdL_def] at h ⊢; simpa using h
        · obtain ⟨a, ha, b, hb, hab⟩ := hgW
          have hq1 := hqWB ⟨g⁻¹, ⟨b⁻¹, hb, a⁻¹, by simpa using ha, by rw [← hab, mul_inv_rev]⟩, rfl⟩
          dsimp [B_L, q'] at hq1 ⊢; rw [hdL_def] at hq1 ⊢; simpa [mul_assoc] using hq1
        · dsimp only; rw [hW''_prod]; rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          dsimp only
          rw [show s.1.1 * (q'⁻¹ * (q' * w * q'⁻¹) * q') * s.1.1⁻¹ = s.1.1 * w * s.1.1⁻¹ by group]
          exact (hV'_sub hw).2
      · have hnot_ev : ¬ Even n := by rcases hodd with ⟨k, rfl⟩; rintro ⟨m, hm⟩; omega
        simp only [hnot_ev, ↓reduceIte] at hcond; obtain ⟨hhp, _, hqWB⟩ := hcond
        let C_odd : Set G := {w : G | s.1.1⁻¹ * w * s.1.1 ∈ B_L (rad (n + 1))}
        have hC_odd_nhds : C_odd ∈ 𝓝 (1 : G) :=
          (((continuous_const_mul s.1.1⁻¹).mul_const s.1.1).continuousAt).preimage_mem_nhds
            (by simpa [C_odd] using (hBL_open _).mem_nhds (hBL_one _ (hrad_pos (n + 1))))
        obtain ⟨W'₀, hW'₀_open, h1W'₀, hW'₀_sub, _⟩ :=
          hsplit_nhds (B_L (rad (n + 1)) ∩ C_odd) (n + 1)
            (Filter.inter_mem ((hBL_open _).mem_nhds (hBL_one _ (hrad_pos (n + 1)))) hC_odd_nhds)
        let W' : Set G := W'₀ ∩ W'₀⁻¹
        have hW'_open : IsOpen W' := hW'₀_open.inter hW'₀_open.inv
        have h1W' : (1 : G) ∈ W' := ⟨h1W'₀, by simpa using h1W'₀⟩
        have hW'_inv : W'⁻¹ = W' := by ext x; simp [W', and_comm]
        have hW'_sub : W' * W'⁻¹ ⊆ B_L (rad (n + 1)) ∩ C_odd :=
          (Set.mul_subset_mul Set.inter_subset_left
            (Set.inv_subset_inv.mpr Set.inter_subset_left)).trans hW'₀_sub
        obtain ⟨g, hgW, hhg⟩ := hchoose_elem_right (s.1.2⁻¹ * s.1.2) W' hW'_open h1W'
          ((u * v⁻¹) * (f s.1.1)⁻¹) hhp
        let q' : G := g * s.1.1
        let W'' : Set G := (fun x : G ↦ q' * x * q'⁻¹) ⁻¹' W'
        have hW''_open : IsOpen W'' := hW'_open.preimage ((continuous_const_mul q').mul_const q'⁻¹)
        have h1W'' : (1 : G) ∈ W'' := by simp [W'', h1W']
        have hW''_prod : W'' * W''⁻¹ = (fun w : G ↦ q'⁻¹ * w * q') '' (W' * W'⁻¹) := by
          ext x; simp only [Set.mem_mul, Set.mem_inv, Set.mem_preimage, Set.mem_image, W'']
          constructor
          · rintro ⟨a, ha, b, hb, rfl⟩
            refine ⟨(q' * a * q'⁻¹) * (q' * b * q'⁻¹), ⟨q' * a * q'⁻¹, ha, q' * b * q'⁻¹, ?_, rfl⟩,
              by group⟩
            rw [show (q' * b * q'⁻¹)⁻¹ = q' * b⁻¹ * q'⁻¹ by group]; exact hb
          · rintro ⟨_, ⟨v₁, hv₁, v₂, hv₂, rfl⟩, rfl⟩
            refine ⟨q'⁻¹ * v₁ * q', by simpa [mul_assoc] using hv₁, q'⁻¹ * v₂ * q', ?_, by group⟩
            rw [show q' * (q'⁻¹ * v₂ * q')⁻¹ * q'⁻¹ = v₂⁻¹ by group]; exact hv₂
        have hev1 : Even (n + 1) := by rcases hodd with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
        refine ⟨⟨(q', W''), hW''_open, h1W'', ?_⟩, fun hev ↦ absurd hev hnot_ev, fun _ ↦ ⟨?_, ?_⟩⟩
        · simp only [hev1, ↓reduceIte, hW''_prod]; refine ⟨?_, ?_, ?_⟩
          · have hmul_im : f '' ((fun w : G ↦ q'⁻¹ * w * q') '' (W' * W'⁻¹)) =
                (fun z : K ↦ (f q')⁻¹ * z * f q') '' (f '' (W' * W'⁻¹)) := by
              ext z; simp only [Set.mem_image, exists_exists_and_eq_and]
              exact exists_congr fun w ↦ and_congr_right fun _ ↦ by simp [map_mul, map_inv]
            rw [hmul_im, show (f q')⁻¹ * (u * v⁻¹) =
              (f q')⁻¹ * (((u * v⁻¹) * (f s.1.1)⁻¹) * (f g)⁻¹) * f q' by
                dsimp [q']; rw [map_mul]; group]
            rw [hW'_inv] at hhg
            exact image_closure_subset_closure_image
              ((continuous_const_mul (f q')⁻¹).mul_const (f q')) ⟨_, by rwa [hW'_inv], rfl⟩
          · rintro _ ⟨w, hw, rfl⟩
            have hg1 : N (s.1.1⁻¹ * g * s.1.1) < rad (n + 1) := by
              have h := hqWB ⟨g, hgW, rfl⟩; dsimp [B_L] at h; rw [hdL_def] at h; simpa using h
            have hg1_inv : N (s.1.1⁻¹ * g⁻¹ * s.1.1) < rad (n + 1) := by
              rw [show s.1.1⁻¹ * g⁻¹ * s.1.1 = (s.1.1⁻¹ * g * s.1.1)⁻¹ by group, hN_inv]; exact hg1
            have hw1 : N (s.1.1⁻¹ * w * s.1.1) < rad (n + 1) := by
              have h := (hW'_sub hw).2; dsimp [B_L, C_odd] at h; rw [hdL_def] at h; simpa using h
            dsimp [B_L]; rw [hdL_def, inv_one, one_mul,
              show q'⁻¹ * w * q' = (s.1.1⁻¹ * g⁻¹ * s.1.1) * ((s.1.1⁻¹ * w * s.1.1) *
                (s.1.1⁻¹ * g * s.1.1)) by dsimp [q']; group]
            linarith [hN_mul_le (s.1.1⁻¹ * g⁻¹ * s.1.1)
              ((s.1.1⁻¹ * w * s.1.1) * (s.1.1⁻¹ * g * s.1.1)),
              hN_mul_le (s.1.1⁻¹ * w * s.1.1) (s.1.1⁻¹ * g * s.1.1)]
          · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
            dsimp only; rw [show q' * (q'⁻¹ * w * q') * q'⁻¹ = w by group]; exact (hW'_sub hw).1
        · have h := hqWB ⟨g, hgW, rfl⟩
          have hrad_le : rad (n + 1) ≤ rad n := mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hδ₀_pos.le
          dsimp [B_L, q'] at h ⊢; rw [hdL_def] at h ⊢
          have h1 : N (s.1.1⁻¹ * (g * s.1.1)) < rad (n + 1) := by simpa [mul_assoc] using h
          linarith
        · refine ⟨g, hgW, ?_⟩; dsimp [q']; group
    obtain ⟨seq, hseq0, hseq_spec⟩ :
        ∃ seq : (n : ℕ) → State n, seq 0 = s₀ ∧
          ∀ n : ℕ, (Even n → d_L (seq n).1.1 (seq (n + 1)).1.1 < 3 * rad n ∧
            d_L (seq n).1.1⁻¹ (seq (n + 1)).1.1⁻¹ < rad n ∧
            (fun w : G ↦ (seq n).1.1 * ((seq (n + 1)).1.1⁻¹ * w * (seq (n + 1)).1.1) *
              (seq n).1.1⁻¹) '' ((seq (n + 1)).1.2⁻¹ * (seq (n + 1)).1.2) ⊆ B_L (rad (n + 1))) ∧
            (¬ Even n → d_L (seq n).1.1 (seq (n + 1)).1.1 < rad n ∧
              (seq n).1.1⁻¹ * (seq (n + 1)).1.1 ∈
                (fun w : G ↦ (seq n).1.1⁻¹ * w * (seq n).1.1) '' ((seq n).1.2⁻¹ * (seq n).1.2)) :=
      ⟨Nat.rec s₀ fun n s ↦ (hstep_state n s).choose, rfl, fun n ↦ (hstep_state n _).choose_spec⟩
    have hodd_step : ∀ k : ℕ,
        d_L (seq (2 * k)).1.1 (seq (2 * k + 1)).1.1 < 3 * rad (2 * k) ∧
        d_L (seq (2 * k)).1.1⁻¹ (seq (2 * k + 1)).1.1⁻¹ < rad (2 * k) ∧
        d_L (seq (2 * k + 1)).1.1 (seq (2 * k + 2)).1.1 < rad (2 * k + 1) ∧
        d_L (seq (2 * k)).1.1⁻¹ (seq (2 * k + 2)).1.1⁻¹ < rad (2 * k) + rad (2 * k + 1) := by
      intro k; obtain ⟨hp_left, hp_right, hpWB1⟩ := (hseq_spec (2 * k)).1 ⟨k, by omega⟩
      obtain ⟨hq_left, w, hw, hw_eq⟩ := (hseq_spec (2 * k + 1)).2
        (by rintro ⟨m, hm⟩; omega : ¬ Even (2 * k + 1))
      refine ⟨hp_left, hp_right, hq_left, ?_⟩; dsimp only at hw_eq
      have hconj : (seq (2 * k)).1.1 * ((seq (2 * k + 1)).1.1⁻¹ * (seq (2 * k + 2)).1.1) *
          (seq (2 * k)).1.1⁻¹ ∈ B_L (rad (2 * k + 1)) := by
        have hmem := hpWB1 ⟨w, hw, rfl⟩; dsimp only at hmem; rwa [hw_eq] at hmem
      rw [hdL_def, show ((seq (2 * k)).1.1⁻¹)⁻¹ * (seq (2 * k + 2)).1.1⁻¹ =
        (((seq (2 * k)).1.1 * ((seq (2 * k + 1)).1.1⁻¹ * (seq (2 * k + 2)).1.1) *
          (seq (2 * k)).1.1⁻¹)⁻¹) * (((seq (2 * k)).1.1⁻¹)⁻¹ * (seq (2 * k + 1)).1.1⁻¹) by group]
      have h1 : N (((seq (2 * k)).1.1 * ((seq (2 * k + 1)).1.1⁻¹ * (seq (2 * k + 2)).1.1) *
          (seq (2 * k)).1.1⁻¹)⁻¹) < rad (2 * k + 1) := by
        rw [hN_inv]; dsimp [B_L] at hconj; rw [hdL_def] at hconj; simpa using hconj
      rw [hdL_def] at hp_right
      linarith [hN_mul_le (((seq (2 * k)).1.1 * ((seq (2 * k + 1)).1.1⁻¹ * (seq (2 * k + 2)).1.1) *
        (seq (2 * k)).1.1⁻¹)⁻¹) (((seq (2 * k)).1.1⁻¹)⁻¹ * (seq (2 * k + 1)).1.1⁻¹)]
    let p : ℕ → G := fun k ↦ (seq (2 * k)).1.1
    have hp_step : ∀ k : ℕ, d (p k) (p (k + 1)) < (1 / 2 : ℝ) ^ (k + 1) * δ₀ := by
      intro k; obtain ⟨h1, _, h3, h4⟩ := hodd_step k
      have h2k_idx : 2 * (k + 1) = 2 * k + 2 := by omega
      have hdL1 : d_L (p k) (p (k + 1)) < 3 * rad (2 * k) + rad (2 * k + 1) := by
        dsimp [p]; rw [h2k_idx]
        linarith [hdL_triangle (seq (2 * k)).1.1 (seq (2 * k + 1)).1.1 (seq (2 * k + 2)).1.1]
      have hd_lt : d (p k) (p (k + 1)) < 4 * (rad (2 * k) + rad (2 * k + 1)) := by
        rw [hd_def]; dsimp [p] at hdL1 h4 ⊢; rw [h2k_idx] at hdL1 ⊢; linarith [hrad_pos (2 * k + 1)]
      have hpow_le : 4 * (rad (2 * k) + rad (2 * k + 1)) ≤ (1 / 2 : ℝ) ^ (k + 1) * δ₀ := by
        dsimp [rad]
        have h1' : (1 / 4 : ℝ) ^ (2 * k + 2) ≤ (1 / 4 : ℝ) ^ (k + 2) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have h2' : (1 / 4 : ℝ) ^ (2 * k + 1 + 2) ≤ (1 / 4 : ℝ) ^ (k + 2) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have hq_half : (1 / 4 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ (k + 4) := by
          rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have hpow_k : (1 / 2 : ℝ) ^ (k + 1) = 8 * (1 / 2 : ℝ) ^ (k + 4) := by
          rw [show k + 4 = (k + 1) + 3 by omega, pow_add]; norm_num; ring
        rw [hpow_k]; nlinarith [h1', h2', hq_half]
      linarith
    have hp_chain : ∀ (t k : ℕ),
        d (p k) (p (k + t)) ≤ ((1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + t)) * δ₀ := by
      intro t; induction t with
      | zero => intro k; rw [add_zero, hd_self]; simp
      | succ t ih =>
        intro k; have h1 := ih k; have h2 := hp_step (k + t)
        have hpow_half : (1 / 2 : ℝ) ^ (k + t) - (1 / 2 : ℝ) ^ ((k + t) + 1) =
            (1 / 2 : ℝ) ^ ((k + t) + 1) := by rw [pow_succ']; ring
        have htri := hd_triangle (p k) (p (k + t)) (p ((k + t) + 1))
        rw [show k + (t + 1) = (k + t) + 1 by omega]; nlinarith [hδ₀_pos]
    have hp_cauchy : ∀ ε > 0, ∃ N₀ : ℕ, ∀ m ≥ N₀, ∀ k ≥ N₀, d (p m) (p k) < ε := by
      intro ε hε; obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one
        (div_pos (div_pos hε (by norm_num : (0 : ℝ) < 2)) hδ₀_pos) (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨N₀, fun m hm k hk ↦ ?_⟩
      obtain ⟨dm, rfl⟩ := Nat.exists_eq_add_of_le hm; obtain ⟨dk, rfl⟩ := Nat.exists_eq_add_of_le hk
      have h1 : d (p N₀) (p (N₀ + dm)) ≤ (1 / 2 : ℝ) ^ N₀ * δ₀ := by
        have := hp_chain dm N₀
        have : 0 ≤ (1 / 2 : ℝ) ^ (N₀ + dm) := by positivity
        nlinarith
      have h2 : d (p N₀) (p (N₀ + dk)) ≤ (1 / 2 : ℝ) ^ N₀ * δ₀ := by
        have := hp_chain dk N₀
        have : 0 ≤ (1 / 2 : ℝ) ^ (N₀ + dk) := by positivity
        nlinarith
      have hpow_eps : (1 / 2 : ℝ) ^ N₀ * δ₀ < ε / 2 := by rw [← lt_div_iff₀ hδ₀_pos]; exact hN₀
      linarith [hd_triangle (p (N₀ + dm)) (p N₀) (p (N₀ + dk)), hd_symm (p (N₀ + dm)) (p N₀)]
    obtain ⟨g, hg_lim⟩ := hd_cauchy_tendsto p hp_cauchy
    have hp_Ucl : ∀ k : ℕ, p k ∈ U_cl := fun k ↦ by
      refine hδ₀_sub (p k) ?_
      rw [← (by dsimp [p]; rw [hseq0] : p 0 = 1)]
      have h1 := hp_chain k 0; rw [pow_zero, zero_add] at h1
      have : 0 < (1 / 2 : ℝ) ^ k := by positivity
      nlinarith
    have hg_U : g ∈ U :=
      hU_cl_sub
        (Metric.isClosed_closedBall.mem_of_tendsto hg_lim (Filter.Eventually.of_forall hp_Ucl))
    have hodd_lim : Tendsto (fun k ↦ (seq (2 * k + 1)).1.1) atTop (𝓝 g) := by
      rw [tendsto_nhds]; intro S hS hgS
      obtain ⟨r, hr, hr_sub⟩ := (hd_nhds_iff g S).mp (hS.mem_nhds hgS)
      obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (hg_lim.eventually
        ((hd_nhds_iff g {y : G | d g y < r / 2}).mpr ⟨r / 2, by positivity, fun _ h ↦ h⟩))
      obtain ⟨K₂, hK₂⟩ := exists_pow_lt_of_lt_one (div_pos (div_pos hr (by norm_num : (0 : ℝ) < 2))
        (mul_pos (by norm_num : (0 : ℝ) < 2) hδ₀_pos)) (by norm_num : (1 / 2 : ℝ) < 1)
      rw [Filter.mem_atTop_sets]; refine ⟨max K₁ K₂, fun k hk ↦ hr_sub _ ?_⟩
      obtain ⟨h1, h2, _, _⟩ := hodd_step k
      have hd_odd : d (p k) (seq (2 * k + 1)).1.1 < 4 * rad (2 * k) := by
        rw [hd_def]; dsimp [p]; linarith
      have hrad_lt : 4 * rad (2 * k) < r / 2 := by
        dsimp [rad]
        have h4 : (1 / 4 : ℝ) ^ (2 * k + 2) ≤ (1 / 2 : ℝ) ^ (2 * k + 4) := by
          rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have h4_eq : 4 * ((1 / 2 : ℝ) ^ (2 * k + 4) * δ₀) = (1 / 2 : ℝ) ^ (2 * k + 2) * δ₀ := by
          rw [show 2 * k + 4 = (2 * k + 2) + 2 by omega, pow_add]; norm_num; ring
        have hpow_le : (1 / 2 : ℝ) ^ (2 * k + 2) ≤ (1 / 2 : ℝ) ^ K₂ :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have h2k : (1 / 2 : ℝ) ^ K₂ * (2 * δ₀) < r / 2 := by
          rw [← lt_div_iff₀ (by positivity)]; exact hK₂
        nlinarith [h4, h4_eq, hpow_le, h2k, hδ₀_pos]
      linarith [hd_triangle g (p k) (seq (2 * k + 1)).1.1, hK₁ k ((le_max_left K₁ K₂).trans hk)]
    have hrem_tendsto : Tendsto (fun k ↦ (f (seq (2 * k + 1)).1.1)⁻¹ * (u * v⁻¹)) atTop (𝓝 1) := by
      rw [hV_K.tendsto_right_iff]; intro m _
      rw [Filter.eventually_atTop]; refine ⟨m, fun k hk ↦ ?_⟩
      have hcond1 := (seq (2 * k + 1)).2.2.2
      have hodd : ¬ Even (2 * k + 1) := by rintro ⟨l, hl⟩; omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hodd h).elim] at hcond1
      exact hV_K.antitone (by omega : m ≤ 2 * k + 1) hcond1.2.1
    refine ⟨g, hg_U, ?_⟩
    have hfp_h : Tendsto (fun k ↦ f (seq (2 * k + 1)).1.1) atTop (𝓝 (u / v)) := by
      rw [div_eq_mul_inv, show (fun k ↦ f (seq (2 * k + 1)).1.1) =
        (fun k ↦ (u * v⁻¹) * ((f (seq (2 * k + 1)).1.1)⁻¹ * (u * v⁻¹))⁻¹) from
          funext fun k ↦ by group]
      simpa only [inv_one, mul_one] using tendsto_const_nhds.mul hrem_tendsto.inv
    rw [div_eq_mul_inv] at hfp_h
    exact tendsto_nhds_unique (hf_cont.continuousAt.tendsto.comp hodd_lim) hfp_h
  · intro O hO; rw [isOpen_iff_mem_nhds]; rintro _ ⟨g, hgO, rfl⟩
    have hpre : (g * ·) ⁻¹' O ∈ 𝓝 (1 : G) :=
      (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
        (by simpa [mul_one] using hO.mem_nhds hgO)
    have hsub : ((f g)⁻¹ * ·) ⁻¹' (f '' ((g * ·) ⁻¹' O)) ⊆ f '' O := by
      rintro y ⟨x, hx, hxy⟩; exact ⟨g * x, hx, by rw [map_mul, hxy, mul_inv_cancel_left]⟩
    exact Filter.mem_of_superset
      ((continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
      (by simpa [inv_mul_cancel] using hnhds_one _ hpre)) hsub

/-- An extension of a compact group by a compact normal subgroup via an open surjective
continuous homomorphism is compact. -/
theorem isCompact_of_isCompact_ker_of_surjective
    {G K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group K] [TopologicalSpace K] [CompactSpace K]
    (f : G →* K) (hf_open : IsOpenMap f) (hf_surj : Function.Surjective f)
    (hker : IsCompact (f.ker : Set G)) : CompactSpace G := by
  refine ⟨isCompact_iff_finite_subcover.mpr fun {ι} U hU_open hU_cover ↦ ?_⟩
  have hfiber : ∀ z : K, ∃ s : Finset ι, ∃ A : Set G, IsOpen A ∧
      z ∈ f '' A ∧ f ⁻¹' (f '' A) ⊆ ⋃ i ∈ s, U i := by
    intro z; obtain ⟨g, rfl⟩ := hf_surj z
    obtain ⟨s, hs_sub⟩ := (hker.image (continuous_const.mul continuous_id)).elim_finite_subcover
      U hU_open fun x _ ↦ hU_cover (mem_univ x)
    obtain ⟨A, B, hA_open, _, hgA, hkerB, hAB⟩ := generalized_tube_lemma isCompact_singleton hker
      ((isOpen_biUnion fun i _ ↦ hU_open i).preimage (continuous_fst.mul continuous_snd))
      (by rintro ⟨_, k⟩ ⟨rfl, hk⟩; change g * k ∈ ⋃ i ∈ s, U i; exact hs_sub ⟨k, hk, rfl⟩)
    refine ⟨s, A, hA_open, ⟨g, hgA (mem_singleton g), rfl⟩, ?_⟩; rintro x ⟨a, haA, hfa⟩
    have hker_mem : a⁻¹ * x ∈ (f.ker : Set G) := by
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hfa, inv_mul_cancel]
    rw [← mul_inv_cancel_left a x]; exact hAB (mk_mem_prod haA (hkerB hker_mem))
  choose s_z A_z hA_open hzA hA_sub using hfiber
  obtain ⟨F, hF_cover⟩ := isCompact_iff_finite_subcover.mp isCompact_univ
    (fun z ↦ f '' A_z z) (fun z ↦ hf_open _ (hA_open z)) (fun z _ ↦ mem_iUnion.mpr ⟨z, hzA z⟩)
  classical
  refine ⟨F.biUnion s_z, fun x _ ↦ ?_⟩
  obtain ⟨z, hzF, hxz⟩ := mem_iUnion₂.mp (hF_cover (mem_univ (f x)))
  obtain ⟨i, his, hxi⟩ := mem_iUnion₂.mp (hA_sub z hxz)
  exact mem_iUnion₂.mpr ⟨i, Finset.mem_biUnion.mpr ⟨z, hzF, his⟩, hxi⟩

end PolishGroup
/-! ### Splitting Central Circle Extensions -/
section CircleExtension
private noncomputable def dyadicRat (n : ℕ) (a : ℤ) : ℝ := (a : ℝ) / (2 : ℝ) ^ n

private def dyadicAddSubgroup : AddSubgroup ℝ where
  carrier := {x : ℝ | ∃ (n : ℕ) (a : ℤ), x = dyadicRat n a}
  zero_mem' := ⟨0, 0, by simp [dyadicRat]⟩
  add_mem' := by
    rintro _ _ ⟨n, a, rfl⟩ ⟨m, b, rfl⟩; refine ⟨n + m, a * (2 : ℤ) ^ m + b * (2 : ℤ) ^ n, ?_⟩
    simp only [dyadicRat, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, pow_add]
    field_simp
  neg_mem' := by rintro _ ⟨n, a, rfl⟩; exact ⟨n, -a, by simp [dyadicRat, neg_div]⟩

private lemma dense_dyadicAddSubgroup : Dense (dyadicAddSubgroup : Set ℝ) := by
  rw [Metric.dense_iff]; intro x ε hε
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (1 / 2 : ℝ) ^ n < ε := exists_pow_lt_of_lt_one hε (by norm_num)
  let a : ℤ := ⌊x * (2 : ℝ) ^ n⌋; refine ⟨dyadicRat n a, ?_, ⟨n, a, rfl⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_lt]
  have h1 : (a : ℝ) ≤ x * (2 : ℝ) ^ n := Int.floor_le _
  have h2 : x * (2 : ℝ) ^ n < (a : ℝ) + 1 := Int.lt_floor_add_one _
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hdiff1 : 0 ≤ x - dyadicRat n a := by
    rw [sub_nonneg, dyadicRat, div_le_iff₀ hpow_pos]; exact h1
  have hdiff2 : x - dyadicRat n a < (1 / 2 : ℝ) ^ n := by
    dsimp [dyadicRat]; rw [sub_lt_iff_lt_add]
    have hpow_inv : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    have hlt : x * (2 : ℝ) ^ n < ((1 / 2 : ℝ) ^ n + (a : ℝ) / (2 : ℝ) ^ n) * (2 : ℝ) ^ n := by
      rw [add_mul, div_mul_cancel₀ _ hpow_pos.ne', hpow_inv]; linarith
    exact lt_of_mul_lt_mul_right hlt hpow_pos.le
  exact ⟨by linarith, hdiff2.trans hn⟩

private lemma circle_exp_zpow (x : ℝ) (m : ℤ) : Circle.exp x ^ m = Circle.exp ((m : ℝ) * x) :=
  Subtype.ext (by simp [Circle.coe_exp, ← Complex.exp_int_mul])

private lemma circle_no_small_powers_nonneg {z : Circle}
    (hz : ∀ m : ℕ, (0 : ℝ) ≤ (z ^ (2 ^ m) : Circle).1.re) : z = 1 := by
  set θ : ℝ := Complex.arg (z : ℂ); have hz_exp : Circle.exp θ = z := Circle.exp_arg z
  have hcos : ∀ m : ℕ, (0 : ℝ) ≤ Real.cos ((2 : ℝ) ^ m * θ) := fun m ↦ by
    have hpow : (z ^ (2 ^ m) : Circle) = Circle.exp ((2 : ℝ) ^ m * θ) := by
      rw [← hz_exp]; induction m with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_mul, ih, pow_two, ← Circle.exp_add, pow_succ]; congr 1; ring
    have h := hz m; rwa [hpow, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h
  by_contra hne; have hθ_ne : θ ≠ 0 := fun h0 ↦ hne (by rw [← hz_exp, h0, Circle.exp_zero])
  have hθ_abs_pos : 0 < |θ| := abs_pos.mpr hθ_ne
  have hθ_abs_le : |θ| ≤ Real.pi := abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  have hex : ∃ m : ℕ, Real.pi / 2 < (2 : ℝ) ^ m * |θ| := by
    obtain ⟨m, hm⟩ := exists_nat_gt (Real.pi / (2 * |θ|))
    have h2m : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
    rw [div_lt_iff₀ (by positivity)] at hm; exact ⟨m, by nlinarith⟩
  let m₀ : ℕ := Nat.find hex; have hm₀ : Real.pi / 2 < (2 : ℝ) ^ m₀ * |θ| := Nat.find_spec hex
  have hle_pi : (2 : ℝ) ^ m₀ * |θ| ≤ Real.pi := by
    rcases hm₀_eq : m₀ with _ | k
    · simpa using hθ_abs_le
    · have hk := Nat.find_min hex (m := k) (by omega); push Not at hk; rw [pow_succ']; linarith
  have hcos_lt : Real.cos ((2 : ℝ) ^ m₀ * θ) < 0 := by
    rw [← Real.cos_abs, abs_mul, abs_of_pos (by positivity), ← Real.cos_pi_div_two]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hle_pi hm₀
  linarith [hcos m₀]

private lemma circle_sq_re_nonneg_cases {ζ : Circle} (h : (0 : ℝ) ≤ (ζ ^ 2 : Circle).1.re) :
    Real.cos (Real.pi / 4) ≤ (ζ : ℂ).re ∨ Real.cos (Real.pi / 4) ≤ ((-ζ : Circle) : ℂ).re := by
  set φ : ℝ := Complex.arg (ζ : ℂ); have hζ_exp : Circle.exp φ = ζ := Circle.exp_arg ζ
  have hφ_gt : -Real.pi < φ := Complex.neg_pi_lt_arg _
  have hcos2 : (0 : ℝ) ≤ Real.cos (2 * φ) := by
    have hpow : (ζ ^ 2 : Circle) = Circle.exp (2 * φ) := by
      rw [← hζ_exp, pow_two, ← Circle.exp_add, two_mul]
    rwa [hpow, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h
  have hre_ζ : (ζ : ℂ).re = Real.cos φ := by
    rw [← hζ_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have hangle_le : ∀ ψ : ℝ, |ψ| ≤ Real.pi / 2 → (0 : ℝ) ≤ Real.cos (2 * ψ) →
      Real.cos (Real.pi / 4) ≤ Real.cos ψ := by
    intro ψ hψ_le hcos2ψ
    have habs2 : |2 * ψ| ≤ Real.pi := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hle_pi2 : |2 * ψ| ≤ Real.pi / 2 := by
      by_contra hgt; push Not at hgt; have hlt : Real.cos (2 * ψ) < 0 := by
        rw [← Real.cos_abs, ← Real.cos_pi_div_two]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) habs2 hgt
      linarith
    have hψ4 : |ψ| ≤ Real.pi / 4 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hle_pi2; linarith
    rw [← Real.cos_abs ψ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg ψ) (by linarith [Real.pi_pos]) hψ4
  by_cases hmid : |φ| ≤ Real.pi / 2
  · exact Or.inl (hre_ζ ▸ hangle_le φ hmid hcos2)
  · right; push Not at hmid; rw [Circle.coe_neg, Complex.neg_re, hre_ζ]
    by_cases hnonpos : φ ≤ 0
    · have := abs_of_nonpos hnonpos
      rw [← Real.cos_add_pi]
      refine hangle_le (φ + Real.pi) (by rw [abs_of_pos (by linarith)]; linarith) ?_
      rw [show 2 * (φ + Real.pi) = 2 * φ + 2 * Real.pi by ring, Real.cos_add_two_pi]; exact hcos2
    · push Not at hnonpos; have := abs_of_pos hnonpos; have := Complex.arg_le_pi (ζ : ℂ)
      rw [← Real.cos_sub_pi]
      refine hangle_le (φ - Real.pi) (by rw [abs_of_nonpos (by linarith)]; linarith) ?_
      rw [show 2 * (φ - Real.pi) = 2 * φ - 2 * Real.pi by ring, Real.cos_sub_two_pi]; exact hcos2

/-- **Splitting of central `Circle`-extensions in compact abelian Polish groups**: if `G` is a
compact abelian Polish group admitting a continuous surjective homomorphism `p : G →* Circle`
whose kernel is the image of a continuous injective homomorphism `ι : Circle →* G`, then `p`
splits via a continuous group homomorphism `s : Circle →* G`. -/
theorem exists_continuous_section_of_central_circle_extension
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [PolishSpace G] (p : G →* Circle) (hp_cont : Continuous p)
    (hp_surj : Function.Surjective p) (ι : Circle →* G) (hι_cont : Continuous ι)
    (hι_inj : Function.Injective ι) (hker : Set.range ι = (p.ker : Set G)) :
    ∃ s : Circle →* G, Continuous s ∧ p.comp s = MonoidHom.id Circle := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable G
  have hp_open : IsOpenMap p := isOpenMap_of_continuous_surjective_hom p hp_cont hp_surj
  have hι_emb : IsClosedEmbedding ι := hι_cont.isClosedEmbedding hι_inj
  let A₀ : Set Circle := {z : Circle | (0 : ℝ) ≤ (z : ℂ).re}
  let B₀ : Set Circle := {z : Circle | (0 : ℝ) < (z : ℂ).re}
  let K_arc : Set Circle := {z : Circle | Real.cos (Real.pi / 4) ≤ (z : ℂ).re}
  have hA₀_closed : IsClosed A₀ :=
    isClosed_le continuous_const (Complex.continuous_re.comp continuous_subtype_val)
  have hB₀_open : IsOpen B₀ :=
    isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)
  have hA₀_nhds : A₀ ∈ 𝓝 (1 : Circle) := Filter.mem_of_superset
    (hB₀_open.mem_nhds (by simp [B₀])) (fun _ (h : (0 : ℝ) < _) ↦ le_of_lt h)
  have hK_arc_compact : IsCompact K_arc := by
    have hK_closed : IsClosed K_arc :=
      isClosed_le continuous_const (Complex.continuous_re.comp continuous_subtype_val)
    exact hK_closed.isCompact
  have hK_sub_B₀ : K_arc ⊆ B₀ := fun z hz ↦
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).trans_le hz
  let V₁ : Set G := (ι '' B₀ᶜ)ᶜ
  have hV₁_open : IsOpen V₁ := (hι_emb.isClosedMap _ hB₀_open.isClosed_compl).isOpen_compl
  have hK_sub_V₁ : ι '' K_arc ⊆ V₁ := by
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hzw⟩; exact hw (hι_inj hzw ▸ hK_sub_B₀ hz)
  have hV₁_sub : ι ⁻¹' V₁ ⊆ A₀ := fun z hz ↦ by
    by_contra hnot; change ¬ (0 : ℝ) ≤ (z : ℂ).re at hnot; push Not at hnot
    exact hz ⟨z, not_lt.mpr hnot.le, rfl⟩
  have hF₁_ex : ∃ F₁ : Set G, IsClosed F₁ ∧ F₁ ⊆ V₁ ∧ F₁ ∈ 𝓝ˢ (ι '' K_arc) := by
    have hex_r : ∀ x : G, ∃ r : ℝ, 0 < r ∧ (x ∈ ι '' K_arc → Metric.closedBall x r ⊆ V₁) := by
      intro x; by_cases hx : x ∈ ι '' K_arc
      · obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
          (hV₁_open.mem_nhds (hK_sub_V₁ hx)); exact ⟨r, hr, fun _ ↦ hsub⟩
      · exact ⟨1, zero_lt_one, fun h ↦ (hx h).elim⟩
    choose r_x hr_pos hr_sub using hex_r
    obtain ⟨t, ht_sub, ht_cov⟩ := (hK_arc_compact.image hι_cont).elim_nhds_subcover
      (fun x ↦ Metric.ball x (r_x x)) (fun x _ ↦ Metric.ball_mem_nhds x (hr_pos x))
    refine ⟨⋃ x ∈ t, Metric.closedBall x (r_x x),
      Set.Finite.isClosed_biUnion t.finite_toSet fun _ _ ↦ Metric.isClosed_closedBall,
      iUnion₂_subset fun x hx ↦ hr_sub x (ht_sub x hx), mem_nhdsSet_iff_forall.mpr fun y hy ↦ ?_⟩
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.mp (ht_cov hy)
    exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hyx)
      (Metric.ball_subset_closedBall.trans
        (subset_biUnion_of_mem (u := fun z ↦ Metric.closedBall z (r_x z)) hxt))
  obtain ⟨F₁, hF₁_closed, hF₁_sub, hF₁_nhdsSet⟩ := hF₁_ex
  have h1_K_arc : (1 : Circle) ∈ K_arc := by
    simp only [K_arc, Set.mem_ofPred_eq, Circle.coe_one, Complex.one_re]; exact Real.cos_le_one _
  let F_nss : Set G := F₁ ∩ p ⁻¹' A₀
  have hFnss_closed : IsClosed F_nss := hF₁_closed.inter (hA₀_closed.preimage hp_cont)
  have hFnss_nhds : F_nss ∈ 𝓝 (1 : G) := Filter.inter_mem
    (by simpa using mem_nhdsSet_iff_forall.mp hF₁_nhdsSet (ι 1) ⟨1, h1_K_arc, rfl⟩)
    (hp_cont.continuousAt.preimage_mem_nhds (by rw [map_one]; exact hA₀_nhds))
  have hFnss_trivial : ∀ x ∈ F_nss, (∀ m : ℕ, x ^ (2 ^ m) ∈ F_nss) → x = 1 := by
    intro x _ hm; have hx_ker : x ∈ (p.ker : Set G) :=
      circle_no_small_powers_nonneg fun m ↦ by rw [← map_pow]; exact (hm m).2
    rw [← hker] at hx_ker; obtain ⟨ζ, rfl⟩ := hx_ker
    have hζ1 : ζ = 1 := circle_no_small_powers_nonneg fun m ↦
      hV₁_sub (hF₁_sub (by rw [map_pow]; exact (hm m).1))
    rw [hζ1, map_one]
  let O_nss : Set G := interior F₁ ∩ p ⁻¹' B₀
  have hOnss_sub : O_nss ⊆ F_nss := fun _ hx ↦
    ⟨interior_subset hx.1, le_of_lt (show (0 : ℝ) < _ from hx.2)⟩
  have hK_sub_Onss : ι '' K_arc ⊆ O_nss := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨(subset_interior_iff_mem_nhdsSet.mpr hF₁_nhdsSet) ⟨z, hz, rfl⟩, ?_⟩
    have hpz : p (ι z) = 1 := by
      rw [← MonoidHom.mem_ker, ← SetLike.mem_coe, ← hker]; exact mem_range_self z
    simp [B₀, hpz]
  obtain ⟨U₀, hU₀_open, h1U₀, hU₀_symm, hU₀_mul⟩ :
      ∃ U₀ : Set G, IsOpen U₀ ∧ (1 : G) ∈ U₀ ∧ U₀⁻¹ = U₀ ∧ U₀ * U₀ ⊆ F_nss := by
    have hpre := (continuous_fst.mul continuous_snd).continuousAt (x := ((1 : G), (1 : G)))
      |>.preimage_mem_nhds (by simpa [mul_one] using hFnss_nhds)
    rw [nhds_prod_eq, Filter.mem_prod_self_iff] at hpre; obtain ⟨A, hA_nhds, hA_sub⟩ := hpre
    obtain ⟨B, hB_sub, hB_open, h1B⟩ := mem_nhds_iff.mp hA_nhds
    refine ⟨B ∩ B⁻¹, hB_open.inter hB_open.inv, ⟨h1B, by simpa using h1B⟩,
      by ext x; simp [and_comm], ?_⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩; exact hA_sub (mk_mem_prod (hB_sub ha.1) (hB_sub hb.1))
  have hU₀_sub_Fnss : U₀ ⊆ F_nss := fun x hx ↦ by simpa using hU₀_mul ⟨x, hx, 1, h1U₀, mul_one x⟩
  let K_set : ℕ → Set G := fun m ↦ ⋂ j ∈ Finset.range (m + 1), {x : G | x ^ (2 ^ j) ∈ F_nss}
  have hK_closed : ∀ m, IsClosed (K_set m) := fun m ↦
    isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ hFnss_closed.preimage (continuous_pow (2 ^ j))
  have hK_anti : Antitone K_set := fun m n hmn x hx ↦ mem_iInter₂.mpr fun j hj ↦
    mem_iInter₂.mp hx j (Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
  have hK_basis : ∀ V : Set G, IsOpen V → (1 : G) ∈ V → ∃ r : ℕ, K_set r ⊆ V := by
    intro V hV h1V; have hK_inter : (⋂ m : ℕ, K_set m \ V) = ∅ := by
      ext x; simp only [mem_iInter, Set.mem_sdiff, mem_empty_iff_false, iff_false]; intro hx
      have hx0 : x ∈ F_nss := by simpa [K_set] using (hx 0).1
      have hx_all : ∀ m : ℕ, x ^ (2 ^ m) ∈ F_nss := fun m ↦ by
        have hm := (hx m).1
        simp only [K_set, mem_iInter, Finset.mem_range, Set.mem_ofPred_eq] at hm
        exact hm m (Nat.lt_succ_self m)
      exact (hx 0).2 (hFnss_trivial x hx0 hx_all ▸ h1V)
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subfamily_closed (fun m ↦ K_set m \ V)
      (fun m ↦ (hK_closed m).sdiff hV) (by simpa [inter_univ] using hK_inter)
    refine ⟨s.sup id, fun x hx ↦ ?_⟩; by_contra hxV
    exact Set.disjoint_left.mp hs (mem_univ x) (mem_iInter₂.mpr fun m hm ↦
      ⟨hK_anti (Finset.le_sup (f := id) hm) hx, hxV⟩)
  let U : ℕ → Set G := fun m ↦ ⋂ j ∈ Finset.range (m + 1), {x : G | x ^ (2 ^ j) ∈ U₀}
  have hU_one : ∀ m, (1 : G) ∈ U m := fun m ↦ mem_iInter₂.mpr fun j _ ↦ by simpa using h1U₀
  have hU_symm : ∀ m, (U m)⁻¹ = U m := fun m ↦ by
    ext x; simp only [Set.mem_inv, U, mem_iInter, Set.mem_ofPred_eq, inv_pow]
    exact forall₂_congr fun j _ ↦ by rw [← Set.mem_inv, hU₀_symm]
  have hU_anti : Antitone U := fun m n hmn x hx ↦ mem_iInter₂.mpr fun j hj ↦
    mem_iInter₂.mp hx j (Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
  have hU_basis : ∀ V : Set G, V ∈ 𝓝 (1 : G) → ∃ r : ℕ, U r ⊆ V := by
    intro V hV; obtain ⟨V₀, hV₀_sub, hV₀_open, h1V₀⟩ := mem_nhds_iff.mp hV
    obtain ⟨r, hr⟩ := hK_basis V₀ hV₀_open h1V₀
    exact ⟨r, fun x hx ↦ hV₀_sub (hr (mem_iInter₂.mpr fun j hj ↦
      hU₀_sub_Fnss (mem_iInter₂.mp hx j hj)))⟩
  obtain ⟨r_star, hr_star⟩ := hK_basis U₀ hU₀_open h1U₀
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℕ, U r₁ * U r₁ ⊆ U₀ := by
    have hpre := (continuous_fst.mul continuous_snd).continuousAt (x := ((1 : G), (1 : G)))
      |>.preimage_mem_nhds (by simpa [mul_one] using hU₀_open.mem_nhds h1U₀)
    rw [nhds_prod_eq, Filter.mem_prod_self_iff] at hpre
    obtain ⟨A, hA_nhds, hA_sub⟩ := hpre; obtain ⟨r₁, hr₁⟩ := hU_basis A hA_nhds
    exact ⟨r₁, fun _ ⟨a, ha, b, hb, h⟩ ↦ h ▸ hA_sub (mk_mem_prod (hr₁ ha) (hr₁ hb))⟩
  let r₀ : ℕ := max r₁ 1; have hr₀_pos : 1 ≤ r₀ := le_max_right _ _
  have hr₀_mul : U r₀ * U r₀ ⊆ U₀ := fun _ ⟨a, ha, b, hb, h⟩ ↦
    h ▸ hr₁ ⟨a, hU_anti (le_max_left _ _) ha, b, hU_anti (le_max_left _ _) hb, rfl⟩
  let W : ℕ → Set G := fun d ↦ U (d * r₀)
  have hW_one : ∀ d, (1 : G) ∈ W d := fun d ↦ hU_one (d * r₀)
  have hW_symm : ∀ d, (W d)⁻¹ = W d := fun d ↦ hU_symm (d * r₀)
  have hW_anti : Antitone W := fun a b hab ↦ hU_anti (Nat.mul_le_mul_right r₀ hab)
  have hW_mul : ∀ d, W (d + 1) * W (d + 1) ⊆ W d := by
    have hpow_Ur₀ : ∀ d x, x ∈ W (d + 1) → ∀ j ≤ d * r₀, x ^ (2 ^ j) ∈ U r₀ := by
      intro d x hx j hj; dsimp [W] at hx; rw [mem_iInter₂] at hx
      refine mem_iInter₂.mpr fun i hi ↦ ?_
      have hi_le : i ≤ r₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hmul_eq : (d + 1) * r₀ = d * r₀ + r₀ := Nat.succ_mul d r₀
      change (x ^ (2 ^ j)) ^ (2 ^ i) ∈ U₀; rw [← pow_mul, ← pow_add]
      exact hx (j + i) (Finset.mem_range.mpr (by omega))
    rintro d _ ⟨a, ha, b, hb, rfl⟩; dsimp [W]; rw [mem_iInter₂]; intro j hj
    have hj_le : j ≤ d * r₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    change (a * b) ^ (2 ^ j) ∈ U₀; rw [mul_pow]
    exact hr₀_mul ⟨a ^ (2 ^ j), hpow_Ur₀ d a ha j hj_le, b ^ (2 ^ j), hpow_Ur₀ d b hb j hj_le, rfl⟩
  obtain ⟨U₂, hU₂_open, h1U₂, hU₂_symm, hU₂_mul_U₀, hU₂_mul_V₁, hU₂_arc⟩ :
      ∃ U₂ : Set G, IsOpen U₂ ∧ (1 : G) ∈ U₂ ∧ U₂⁻¹ = U₂ ∧ U₂ * U₂ ⊆ U₀ ∧
        F_nss * (U₂ * U₂) ⊆ V₁ ∧ U₂ * (ι '' K_arc) ⊆ O_nss := by
    obtain ⟨A₁, _, hA₁_open, _, h1A₁, hKB₁, hAB₁⟩ := generalized_tube_lemma
      isCompact_singleton (hK_arc_compact.image hι_cont)
      ((isOpen_interior.inter (hB₀_open.preimage hp_cont)).preimage
        (continuous_fst.mul continuous_snd))
      (by rintro ⟨_, b⟩ ⟨rfl, hb⟩; change (1 : G) * b ∈ O_nss; rw [one_mul]; exact hK_sub_Onss hb)
    obtain ⟨_, W_nss, _, hW_nss_open, hFnss_sub, h1W_nss, hFW⟩ := generalized_tube_lemma
      hFnss_closed.isCompact isCompact_singleton
      (hV₁_open.preimage (continuous_fst.mul continuous_snd))
      (by rintro ⟨x, _⟩ ⟨hx, rfl⟩; change x * (1 : G) ∈ V₁; rw [mul_one]; exact hF₁_sub hx.1)
    have hpre2 := ((continuous_fst.mul continuous_snd).continuousAt
      (x := ((1 : G), (1 : G)))).preimage_mem_nhds (by
        simp only [Pi.mul_apply, mul_one]
        exact (hU₀_open.inter hW_nss_open).mem_nhds ⟨h1U₀, h1W_nss (mem_singleton 1)⟩)
    rw [nhds_prod_eq, Filter.mem_prod_self_iff] at hpre2; obtain ⟨C, hC_nhds, hC_sub⟩ := hpre2
    obtain ⟨D, hD_sub, hD_open, h1D⟩ := mem_nhds_iff.mp hC_nhds
    let U₂ : Set G := (A₁ ∩ D) ∩ (A₁ ∩ D)⁻¹
    refine ⟨U₂, (hA₁_open.inter hD_open).inter (hA₁_open.inter hD_open).inv,
      ⟨⟨h1A₁ (mem_singleton 1), h1D⟩, by simpa using ⟨h1A₁ (mem_singleton 1), h1D⟩⟩,
      by ext x; simp [U₂, and_comm], ?_, ?_, ?_⟩
    · rintro _ ⟨a, ha, b, hb, rfl⟩; exact (hC_sub (mk_mem_prod (hD_sub ha.1.2) (hD_sub hb.1.2))).1
    · rintro _ ⟨x, hxF, _, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact hFW (mk_mem_prod (hFnss_sub hxF)
        (hC_sub (mk_mem_prod (hD_sub ha.1.2) (hD_sub hb.1.2))).2)
    · rintro _ ⟨a, ha, x, hx, rfl⟩; exact hAB₁ (mk_mem_prod ha.1.1 (hKB₁ hx))
  have hU₂_sub_U₀ : U₂ ⊆ U₀ := fun x hx ↦ by simpa using hU₂_mul_U₀ ⟨x, hx, 1, h1U₂, mul_one x⟩
  let ω : ℕ → Circle := fun n ↦ Circle.exp (2 * Real.pi / (2 : ℝ) ^ n)
  have hω_sq : ∀ n : ℕ, ω (n + 1) ^ 2 = ω n := fun n ↦ by
    dsimp [ω]; rw [pow_two, ← Circle.exp_add]; congr 1; rw [pow_succ']; ring
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n → ω n ∈ p '' U₂ := by
    have hangle : Tendsto (fun n : ℕ ↦ 2 * Real.pi / (2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    have hω_lim : Tendsto ω atTop (𝓝 1) := by
      rw [← Circle.exp_zero]; exact Circle.exp.continuous.continuousAt.tendsto.comp hangle
    exact Filter.eventually_atTop.mp
      (hω_lim.eventually ((hp_open U₂ hU₂_open).mem_nhds ⟨1, h1U₂, map_one p⟩))
  have hstep : ∀ (n : ℕ), N₁ ≤ n → ∀ x ∈ F_nss, p x = ω n →
      ∃ y ∈ F_nss, y ^ 2 = x ∧ p y = ω (n + 1) := by
    intro n hn x hxFnss hpx; obtain ⟨b, hbU₂, hpb⟩ := hN₁ (n + 1) (by omega)
    have hker_mem : x * (b ^ 2)⁻¹ ∈ (p.ker : Set G) := by
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, map_pow, hpx, hpb, hω_sq,
        mul_inv_cancel]
    rw [← hker] at hker_mem; obtain ⟨η, hη⟩ := hker_mem
    have hb2_inv : (b ^ 2)⁻¹ ∈ U₂ * U₂ := by
      rw [pow_two, mul_inv_rev, ← hU₂_symm]
      exact ⟨b⁻¹, Set.inv_mem_inv.mpr hbU₂, b⁻¹, Set.inv_mem_inv.mpr hbU₂, rfl⟩
    have hη_re : (0 : ℝ) ≤ (η : ℂ).re :=
      hV₁_sub (hU₂_mul_V₁ ⟨x, hxFnss, (b ^ 2)⁻¹, hb2_inv, hη.symm⟩)
    let ζ : Circle := Circle.exp (Complex.arg (η : ℂ) / 2)
    have hζ2 : ζ ^ 2 = η := by dsimp [ζ]; rw [pow_two, ← Circle.exp_add, add_halves, Circle.exp_arg]
    obtain ⟨ζ', hζ'K, hζ'2⟩ : ∃ ζ' : Circle, ζ' ∈ K_arc ∧ ζ' ^ 2 = η := by
      rcases circle_sq_re_nonneg_cases (hζ2.symm ▸ hη_re) with hpos | hneg
      · exact ⟨ζ, hpos, hζ2⟩
      · exact ⟨-ζ, hneg, by rw [neg_sq, hζ2]⟩
    refine ⟨b * ι ζ', hOnss_sub (hU₂_arc ⟨b, hbU₂, ι ζ', ⟨ζ', hζ'K, rfl⟩, rfl⟩), ?_, ?_⟩
    · rw [mul_pow, ← map_pow, hζ'2, hη, mul_comm (b ^ 2), inv_mul_cancel_right]
    · have hι_ker : p (ι ζ') = 1 := by
        rw [← MonoidHom.mem_ker, ← SetLike.mem_coe, ← hker]; exact mem_range_self ζ'
      rw [map_mul, hpb, hι_ker, mul_one]
  let tail : (k : ℕ) → {x : G // x ∈ F_nss ∧ p x = ω (N₁ + k)} :=
    Nat.rec ⟨(hN₁ N₁ le_rfl).choose, hU₀_sub_Fnss (hU₂_sub_U₀ (hN₁ N₁ le_rfl).choose_spec.1),
        by simpa using (hN₁ N₁ le_rfl).choose_spec.2⟩
      fun k s ↦ let hex := hstep (N₁ + k) (by omega) s.1 s.2.1 s.2.2
        ⟨hex.choose, hex.choose_spec.1, by simpa [Nat.add_assoc] using hex.choose_spec.2.2⟩
  let g : ℕ → G := fun n ↦ if hn : N₁ ≤ n then (tail (n - N₁)).1 else (tail 0).1 ^ (2 ^ (N₁ - n))
  have hg_ge : ∀ n : ℕ, N₁ ≤ n → g n = (tail (n - N₁)).1 := fun n hn ↦ by dsimp [g]; split_ifs; rfl
  have hg_lt : ∀ n < N₁, g n = (tail 0).1 ^ (2 ^ (N₁ - n)) := fun n hn ↦ by
    dsimp [g]; exact ite_eq_right fun h ↦ absurd h (by omega)
  have hg_sq : ∀ n : ℕ, g (n + 1) ^ 2 = g n := by
    intro n; by_cases hn : N₁ ≤ n
    · rw [hg_ge (n + 1) (by omega), hg_ge n hn, show n + 1 - N₁ = (n - N₁) + 1 by omega]
      exact (hstep (N₁ + (n - N₁)) (by omega) (tail (n - N₁)).1
        (tail (n - N₁)).2.1 (tail (n - N₁)).2.2).choose_spec.2.1
    · push Not at hn; by_cases hn1 : N₁ ≤ n + 1
      · rw [hg_ge (n + 1) hn1, hg_lt n hn, show n + 1 = N₁ by omega, Nat.sub_self,
          show N₁ - n = 1 by omega, pow_one]
      · rw [hg_lt (n + 1) (by omega), hg_lt n hn, ← pow_mul]
        congr 1; rw [← pow_succ]; congr 1; omega
  have hg_pow : ∀ (n k : ℕ), g (n + k) ^ (2 ^ k) = g n := fun n k ↦ by
    induction k with
    | zero => simp | succ k ih => rw [pow_succ', pow_mul, ← Nat.add_assoc, hg_sq, ih]
  have hω_pow : ∀ (m k : ℕ), ω (m + k) ^ (2 ^ k) = ω m := fun m k ↦ by
    induction k with
    | zero => simp | succ k ih => rw [pow_succ', pow_mul, ← Nat.add_assoc, hω_sq, ih]
  have hpg : ∀ n : ℕ, p (g n) = ω n := by
    intro n; by_cases hn : N₁ ≤ n
    · rw [hg_ge n hn, (tail (n - N₁)).2.2, Nat.add_sub_of_le hn]
    · push Not at hn; have heq : n + (N₁ - n) = N₁ := Nat.add_sub_of_le hn.le
      rw [← hg_pow n (N₁ - n), map_pow, hg_ge (n + (N₁ - n)) heq.ge, heq, Nat.sub_self,
        (tail 0).2.2, add_zero]; simpa [heq] using hω_pow n (N₁ - n)
  let N₀ : ℕ := N₁ + r_star
  have hg_U₀ : ∀ k : ℕ, g (N₀ + k) ∈ U₀ := fun k ↦ by
    refine hr_star (mem_iInter₂.mpr fun j hj ↦ ?_)
    have hj_le : j ≤ r_star + k := by have := Finset.mem_range.mp hj; omega
    have heq : N₁ + (r_star + k - j) + j = N₀ + k := by dsimp [N₀]; omega
    rw [← heq]; change (g (N₁ + (r_star + k - j) + j)) ^ (2 ^ j) ∈ F_nss; rw [hg_pow]
    rw [hg_ge _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact (tail _).2.1
  have hg_W : ∀ (A m : ℕ), N₀ + m * r₀ ≤ A → g A ∈ W m := fun A m hA ↦ by
    dsimp [W]; rw [mem_iInter₂]; intro s hs
    have hs_le : s ≤ m * r₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    change (g A) ^ (2 ^ s) ∈ U₀; rw [← Nat.sub_add_cancel (show s ≤ A by omega), hg_pow,
      ← Nat.add_sub_cancel' (show N₀ ≤ A - s by omega)]; exact hg_U₀ _
  let φ₀_fun : dyadicAddSubgroup → Additive G := fun x ↦
    Additive.ofMul (g x.2.choose ^ x.2.choose_spec.choose)
  have hφ₀_eq : ∀ (n : ℕ) (a : ℤ) {h : dyadicRat n a ∈ dyadicAddSubgroup},
      φ₀_fun ⟨dyadicRat n a, h⟩ = Additive.ofMul (g n ^ a) := fun n a h ↦ by
    change g h.choose ^ h.choose_spec.choose = g n ^ a
    set m := h.choose; set b := h.choose_spec.choose
    have hrat : dyadicRat m b = dyadicRat n a := h.choose_spec.choose_spec.symm
    have hreal : (b : ℝ) * (2 : ℝ) ^ n = (a : ℝ) * (2 : ℝ) ^ m := by
      dsimp [dyadicRat] at hrat; rwa [div_eq_div_iff (by positivity) (by positivity)] at hrat
    have hint : b * (2 : ℤ) ^ n = a * (2 : ℤ) ^ m := by exact_mod_cast hreal
    have h1 : g m ^ b = g (m + n) ^ ((2 : ℤ) ^ n * b) := by
      rw [← hg_pow m n, ← zpow_natCast, ← zpow_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h2 : g n ^ a = g (m + n) ^ ((2 : ℤ) ^ m * a) := by
      rw [add_comm m n, ← hg_pow n m, ← zpow_natCast, ← zpow_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [h1, h2]; congr 1; rw [mul_comm _ b, hint, mul_comm a]
  let φ₀ : dyadicAddSubgroup →+ Additive G :=
    { toFun := φ₀_fun
      map_zero' := by
        have h0 : dyadicRat 0 0 = 0 := by simp [dyadicRat]
        rw [show (0 : dyadicAddSubgroup) = ⟨dyadicRat 0 0, h0 ▸ zero_mem _⟩
          from Subtype.ext h0.symm, hφ₀_eq (h := ⟨0, 0, rfl⟩)]; simp
      map_add' := fun x y ↦ by
        obtain ⟨n, a, hxa⟩ := x.2; obtain ⟨m, b, hyb⟩ := y.2
        have hx : x = ⟨dyadicRat n a, ⟨n, a, rfl⟩⟩ := Subtype.ext hxa
        have hy : y = ⟨dyadicRat m b, ⟨m, b, rfl⟩⟩ := Subtype.ext hyb
        have hxy : x + y = ⟨dyadicRat (n + m) (a * (2 : ℤ) ^ m + b * (2 : ℤ) ^ n),
            ⟨n + m, a * (2 : ℤ) ^ m + b * (2 : ℤ) ^ n, rfl⟩⟩ := Subtype.ext (by
          change x.1 + y.1 = _; rw [hxa, hyb]
          simp only [dyadicRat, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, pow_add]
          field_simp)
        rw [show φ₀_fun x = Additive.ofMul (g n ^ a) by rw [hx, hφ₀_eq (h := ⟨n, a, rfl⟩)],
          show φ₀_fun y = Additive.ofMul (g m ^ b) by rw [hy, hφ₀_eq (h := ⟨m, b, rfl⟩)],
          show φ₀_fun (x + y) = Additive.ofMul (g (n + m) ^ (a * (2 : ℤ) ^ m + b * (2 : ℤ) ^ n)) by
            rw [hxy, hφ₀_eq (h := ⟨_, _, rfl⟩)]]
        change Additive.ofMul (g (n + m) ^ (a * (2 : ℤ) ^ m + b * (2 : ℤ) ^ n)) =
          Additive.ofMul (g n ^ a * g m ^ b)
        congr 1; rw [zpow_add, mul_comm a, zpow_mul, mul_comm b, zpow_mul]
        norm_cast; rw [hg_pow, add_comm n m, hg_pow] }
  have hφ₀_cont0 : ContinuousAt φ₀ 0 := by
    rw [continuousAt_def]; intro V hV; rw [map_zero] at hV
    obtain ⟨r, hr⟩ := hU_basis (Additive.toMul ⁻¹' V)
      ((continuous_id : Continuous (Additive.toMul : Additive G → G)).continuousAt.preimage_mem_nhds
        hV)
    have hWr_sub : W r ⊆ Additive.toMul ⁻¹' V := fun x hx ↦
      hr (hU_anti (Nat.le_mul_of_pos_right r hr₀_pos) hx)
    rw [Metric.mem_nhds_iff]; set K : ℕ := N₀ + (r + 2 * r₀) * r₀
    refine ⟨(1 / 2 : ℝ) ^ K, by positivity, fun x hx ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hx; obtain ⟨n, a, hxa⟩ := x.2
    let D : ℕ := max 1 n; let m : ℕ := N₀ + (r + D + 2 * r₀) * r₀
    have hnm : n ≤ m := by
      have : D ≤ (r + D + 2 * r₀) * r₀ :=
        (by omega : D ≤ r + D + 2 * r₀).trans (Nat.le_mul_of_pos_right _ hr₀_pos)
      have := le_max_right 1 n; omega
    let b : ℤ := a * (2 : ℤ) ^ (m - n)
    have hxb : dyadicRat m b = x.1 := by
      rw [hxa]; dsimp [dyadicRat, b]; rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      conv_lhs => rhs; rw [← Nat.sub_add_cancel hnm, pow_add]
      rw [mul_comm ((2 : ℝ) ^ (m - n)), mul_div_mul_right _ _ (by positivity)]
    rw [Set.mem_preimage, show x = ⟨dyadicRat m b, ⟨m, b, rfl⟩⟩ from Subtype.ext hxb.symm]
    dsimp [φ₀]; rw [hφ₀_eq (h := ⟨m, b, rfl⟩)]
    have hnorm_x : ‖x.1‖ = |(b : ℝ)| / (2 : ℝ) ^ m := by
      rw [← hxb, Real.norm_eq_abs]; dsimp [dyadicRat]
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
    rw [AddSubgroup.coe_norm, hnorm_x] at hx
    have hb_lt : b.natAbs < (2 ^ r₀) ^ D := by
      have h1 : |(b : ℝ)| < (2 : ℝ) ^ (m - K) := by
        have hm_sub : K + (m - K) = m := by
          have := Nat.mul_le_mul_right r₀ (show r + 2 * r₀ ≤ r + D + 2 * r₀ by omega); omega
        rw [div_lt_iff₀ (by positivity)] at hx
        have hpow_eq : (1 / 2 : ℝ) ^ K * (2 : ℝ) ^ m = (2 : ℝ) ^ (m - K) := by
          conv_lhs => rhs; rw [← hm_sub, pow_add]
          rw [one_div, inv_pow, inv_mul_cancel_left₀ (by positivity)]
        linarith
      have hb_abs_eq : |(b : ℝ)| = (b.natAbs : ℝ) := by
        rcases Int.natAbs_eq b with hb | hb <;> rw [hb] <;> simp
      have h2 : (b.natAbs : ℝ) < (((2 ^ r₀) ^ D : ℕ) : ℝ) := by
        rw [← hb_abs_eq]; refine h1.trans_le ?_
        rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
        refine pow_le_pow_right₀ (by norm_num) ?_
        have : m - K = D * r₀ := by
          dsimp [m, K]; rw [show (r + D + 2 * r₀) * r₀ = (r + 2 * r₀) * r₀ + D * r₀ by
            rw [← Nat.add_mul]; congr 1; omega, ← Nat.add_assoc, Nat.add_sub_cancel_left]
        rw [this, mul_comm r₀ D]
      exact_mod_cast h2
    have hpow_small : ∀ (R : ℕ) (x : G), x ∈ W (R + 1 + 2 * r₀) →
        ∀ j ≤ r₀, ∀ c < 2 ^ j, x ^ c ∈ W (R + 1 + 2 * (r₀ - j)) := by
      intro R x hx j; induction j with
      | zero =>
        intro _ c hc; simp only [pow_zero, Nat.lt_one_iff] at hc; subst hc; simpa using hW_one _
      | succ j ih =>
        intro hj c hc; rw [pow_succ'] at hc; set d : ℕ := R + 1 + 2 * (r₀ - (j + 1))
        have h1 : (x ^ (c / 2)) ^ 2 ∈ W (d + 1) := by
          have hih := ih (by omega) (c / 2) (Nat.div_lt_of_lt_mul hc)
          rw [show R + 1 + 2 * (r₀ - j) = d + 1 + 1 by dsimp [d]; omega] at hih
          rw [pow_two]; exact hW_mul (d + 1) ⟨_, hih, _, hih, rfl⟩
        have h2 : x ^ (c % 2) ∈ W (d + 1) := by
          have hsub : W (R + 1 + 2 * r₀) ⊆ W (d + 1) := hW_anti (by dsimp [d]; omega)
          rcases Nat.mod_two_eq_zero_or_one c with h0 | h1'
          · rw [h0, pow_zero]; exact hW_one _
          · rw [h1', pow_one]; exact hsub hx
        rw [← Nat.div_add_mod c 2, pow_add, mul_comm 2, pow_mul]; exact hW_mul d ⟨_, h1, _, h2, rfl⟩
    have hpow_block : ∀ (k R M c : ℕ), N₀ + (R + k + 2 * r₀) * r₀ ≤ M → c < (2 ^ r₀) ^ k →
        (g M) ^ c ∈ W R := by
      intro k; induction k with
      | zero =>
        intro R M c _ hc; simp only [pow_zero, Nat.lt_one_iff] at hc; subst hc; simpa using hW_one R
      | succ k ih =>
        intro R M c hM hc; rw [pow_succ] at hc
        have hkr₀_le : k * r₀ ≤ M := by
          have : k * r₀ ≤ (R + (k + 1) + 2 * r₀) * r₀ := Nat.mul_le_mul_right r₀ (by omega); omega
        rw [← Nat.div_add_mod c ((2 ^ r₀) ^ k), pow_add, ← pow_mul, mul_comm r₀ k,
          pow_mul (g M) (2 ^ (k * r₀)), ← Nat.sub_add_cancel hkr₀_le, hg_pow,
          Nat.sub_add_cancel hkr₀_le]
        have hhi : (g (M - k * r₀)) ^ (c / (2 ^ r₀) ^ k) ∈ W (R + 1) := by
          have hM' : g (M - k * r₀) ∈ W (R + 1 + 2 * r₀) := by
            refine hg_W (M - k * r₀) (R + 1 + 2 * r₀) ?_
            have : (R + 1 + 2 * r₀) * r₀ + k * r₀ = (R + (k + 1) + 2 * r₀) * r₀ := by ring
            omega
          simpa using hpow_small R (g (M - k * r₀)) hM' r₀ le_rfl (c / (2 ^ r₀) ^ k)
            (Nat.div_lt_of_lt_mul hc)
        have hlo : (g M) ^ (c % (2 ^ r₀) ^ k) ∈ W (R + 1) := by
          refine ih (R + 1) M (c % (2 ^ r₀) ^ k) ?_ (Nat.mod_lt _ (by positivity))
          have : (R + 1 + k + 2 * r₀) * r₀ = (R + (k + 1) + 2 * r₀) * r₀ := by ring
          omega
        rw [← (by rw [← pow_mul, mul_comm] : (2 ^ r₀) ^ k = 2 ^ (k * r₀))]
        exact hW_mul R ⟨_, hhi, _, hlo, rfl⟩
    have hpow_natAbs : (g m) ^ b.natAbs ∈ W r := hpow_block D r m b.natAbs le_rfl hb_lt
    have hpow_b : (g m) ^ b ∈ W r := by
      rcases Int.natAbs_eq b with hb | hb
      · rw [hb, zpow_natCast]; exact hpow_natAbs
      · rw [hb, zpow_neg, zpow_natCast, ← Set.mem_inv, hW_symm]; exact hpow_natAbs
    exact hWr_sub hpow_b
  have hφ₀_unif : UniformContinuous φ₀ := by
    rw [uniformContinuous_iff_eventually]; intro U hU; rw [uniformity_eq_comap_nhds_zero] at hU
    obtain ⟨W_add, hW_add, hW_sub⟩ := Filter.mem_comap.mp hU
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp
      (hφ₀_cont0.preimage_mem_nhds (by rw [map_zero]; exact hW_add))
    rw [Metric.uniformity_basis_dist.eventually_iff]; refine ⟨δ, hδ_pos, fun ⟨x, y⟩ hxy ↦ ?_⟩
    refine hW_sub (by
      change φ₀ y - φ₀ x ∈ W_add
      rw [← map_sub]
      refine hδ_ball ?_
      rw [Metric.mem_ball, dist_zero_right, AddSubgroup.coe_norm, AddSubgroup.coe_sub,
        Real.norm_eq_abs, abs_sub_comm]
      exact hxy)
  have : CompleteSpace G := completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
  let Φ_fun : ℝ → Additive G := dense_dyadicAddSubgroup.extend φ₀
  have hΦ_cont : Continuous Φ_fun :=
    (dense_dyadicAddSubgroup.uniformContinuous_extend hφ₀_unif).continuous
  have hΦ_coe : ∀ x : dyadicAddSubgroup, Φ_fun x = φ₀ x :=
    dense_dyadicAddSubgroup.extend_of_ind hφ₀_unif
  let Φ : ℝ →+ Additive G :=
    { toFun := Φ_fun, map_zero' := by simpa using hΦ_coe 0
      map_add' := fun t₁ t₂ ↦ by
        have hcl : IsClosed {q : ℝ × ℝ | Φ_fun (q.1 + q.2) = Φ_fun q.1 + Φ_fun q.2} := isClosed_eq
          (hΦ_cont.comp continuous_add)
          ((hΦ_cont.comp continuous_fst).add (hΦ_cont.comp continuous_snd))
        have hsub : (dyadicAddSubgroup : Set ℝ) ×ˢ (dyadicAddSubgroup : Set ℝ) ⊆
            {q : ℝ × ℝ | Φ_fun (q.1 + q.2) = Φ_fun q.1 + Φ_fun q.2} := by
          rintro ⟨x, y⟩ ⟨hx, hy⟩
          let x' : dyadicAddSubgroup := ⟨x, hx⟩; let y' : dyadicAddSubgroup := ⟨y, hy⟩
          change Φ_fun ((x' + y' : dyadicAddSubgroup) : ℝ) = Φ_fun (x' : ℝ) + Φ_fun (y' : ℝ)
          rw [hΦ_coe, hΦ_coe, hΦ_coe, map_add]
        exact (hcl.closure_subset_iff.mpr hsub)
          ((dense_dyadicAddSubgroup.prod dense_dyadicAddSubgroup).closure_eq ▸ mem_univ (t₁, t₂)) }
  have hpΦ : ∀ t : ℝ, p (Additive.toMul (Φ t)) = Circle.exp (2 * Real.pi * t) := fun t ↦ by
    have hcl : IsClosed {s : ℝ | p (Additive.toMul (Φ s)) = Circle.exp (2 * Real.pi * s)} :=
      isClosed_eq (hp_cont.comp hΦ_cont)
        (Circle.exp.continuous.comp (continuous_const.mul continuous_id))
    have hsub : (dyadicAddSubgroup : Set ℝ) ⊆
        {s : ℝ | p (Additive.toMul (Φ s)) = Circle.exp (2 * Real.pi * s)} := by
      rintro x hx; obtain ⟨n, a, rfl⟩ := hx
      change p (Additive.toMul (Φ_fun (⟨dyadicRat n a, ⟨n, a, rfl⟩⟩ : dyadicAddSubgroup))) = _
      rw [hΦ_coe]; dsimp [φ₀]; rw [hφ₀_eq (h := ⟨n, a, rfl⟩), toMul_ofMul, map_zpow, hpg]
      dsimp [ω, dyadicRat]; rw [circle_exp_zpow]; congr 1; ring
    exact (hcl.closure_subset_iff.mpr hsub) (dense_dyadicAddSubgroup.closure_eq ▸ mem_univ t)
  have hpΦ1 : Additive.toMul (Φ 1) ∈ (p.ker : Set G) := by
    rw [SetLike.mem_coe, MonoidHom.mem_ker, hpΦ, mul_one, Circle.exp_two_pi]
  rw [← hker] at hpΦ1; obtain ⟨η₁, hη₁⟩ := hpΦ1; let θ₁ : ℝ := Complex.arg (η₁ : ℂ)
  let Ψ : ℝ →+ Additive G :=
    { toFun := fun t ↦ Φ t - Additive.ofMul (ι (Circle.exp (t * θ₁))), map_zero' := by simp
      map_add' := fun t₁ t₂ ↦ by
        simp only [map_add, add_mul, Circle.exp_add]; rw [map_mul ι, ofMul_mul]; abel_nf }
  have hΨ_cont : Continuous Ψ :=
    hΦ_cont.sub (hι_cont.comp (Circle.exp.continuous.comp (continuous_id.mul continuous_const)))
  have hΨ_one : Ψ 1 = 0 := by
    dsimp [Ψ, θ₁]; rw [one_mul, Circle.exp_arg, hη₁, ofMul_toMul, sub_self]
  have hΨ_int : ∀ k : ℤ, Ψ (k : ℝ) = 0 := fun k ↦ by rw [← zsmul_one, map_zsmul, hΨ_one, smul_zero]
  have hpΨ : ∀ t : ℝ, p (Additive.toMul (Ψ t)) = Circle.exp (2 * Real.pi * t) := fun t ↦ by
    dsimp [Ψ]; change p (Additive.toMul (Φ t) / Additive.toMul (Additive.ofMul (ι _))) = _
    rw [toMul_ofMul, map_div, hpΦ,
      show p (ι (Circle.exp (t * θ₁))) = 1 by
        rw [← MonoidHom.mem_ker, ← SetLike.mem_coe, ← hker]; exact mem_range_self _,
      div_one]
  let e : ℝ →+ Additive Circle :=
    { toFun := fun t ↦ Additive.ofMul (Circle.exp (2 * Real.pi * t)), map_zero' := by simp
      map_add' := fun t₁ t₂ ↦ by simp [mul_add, Circle.exp_add] }
  have he_surj : Function.Surjective e := fun z ↦
    ⟨Complex.arg ((Additive.toMul z : Circle) : ℂ) / (2 * Real.pi), by
      dsimp [e]; rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg, ofMul_toMul]⟩
  let s_fun : Circle → G := fun z ↦ Additive.toMul (Ψ (Complex.arg (z : ℂ) / (2 * Real.pi)))
  have hs_comp : ∀ t : ℝ, s_fun (Circle.exp (2 * Real.pi * t)) = Additive.toMul (Ψ t) := fun t ↦ by
    dsimp [s_fun]; congr 1
    set t' : ℝ := (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)).arg / (2 * Real.pi)
    have hexp_eq : Circle.exp (2 * Real.pi * (t' - t)) = 1 := by
      rw [mul_sub, Circle.exp_sub, show 2 * Real.pi * t' =
        Complex.arg ((Circle.exp (2 * Real.pi * t) : Circle) : ℂ) by
          dsimp [t']; exact mul_div_cancel₀ _ (by positivity), Circle.exp_arg, div_self']
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.mp hexp_eq
    exact sub_eq_zero.mp (by rw [← map_sub, mul_right_cancel₀ (by positivity : (2 * Real.pi) ≠ 0)
      (by linarith : (t' - t) * (2 * Real.pi) = (k : ℝ) * (2 * Real.pi)), hΨ_int])
  have hs_cont : Continuous s_fun := by
    rw [continuous_iff_continuousAt]; intro z₀
    let σ : Circle → ℝ := fun z ↦ Complex.arg (z₀ : ℂ) / (2 * Real.pi) +
      Complex.arg ((z * z₀⁻¹ : Circle) : ℂ) / (2 * Real.pi)
    have hexp_σ : ∀ z, Circle.exp (2 * Real.pi * σ z) = z := fun z ↦ by
      have hw : Circle.exp (Complex.arg ((z : ℂ) * (z₀ : ℂ)⁻¹)) = z * z₀⁻¹ :=
        Circle.exp_arg (z * z₀⁻¹)
      dsimp [σ]; rw [mul_add, mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ (by positivity),
        Circle.exp_add, Circle.exp_arg z₀, hw, mul_left_comm, mul_inv_cancel, mul_one]
    have hσ_cont : ContinuousAt σ z₀ := by
      have harg_cont : ContinuousAt (fun z : Circle ↦ Complex.arg ((z * z₀⁻¹ : Circle) : ℂ)) z₀ :=
        (Complex.continuousAt_arg (by simp [Complex.mem_slitPlane_iff])).comp
          (continuous_subtype_val.comp (continuous_id.mul continuous_const)).continuousAt
      exact continuousAt_const.add (harg_cont.div_const _)
    have hs_eq : s_fun = fun z ↦ Additive.toMul (Ψ (σ z)) :=
      funext fun z ↦ by conv_lhs => rw [← hexp_σ z]; rw [hs_comp]
    rw [hs_eq]; exact hΨ_cont.continuousAt.comp hσ_cont
  let s : Circle →* G :=
    { toFun := s_fun
      map_one' := by
        rw [show (1 : Circle) = Circle.exp (2 * Real.pi * 0) by simp, hs_comp, map_zero, toMul_zero]
      map_mul' := fun z₁ z₂ ↦ by
        obtain ⟨t₁, ht₁⟩ := he_surj (Additive.ofMul z₁)
        obtain ⟨t₂, ht₂⟩ := he_surj (Additive.ofMul z₂)
        have hz₁ : z₁ = Circle.exp (2 * Real.pi * t₁) := by
          simpa [e] using (congrArg Additive.toMul ht₁).symm
        have hz₂ : z₂ = Circle.exp (2 * Real.pi * t₂) := by
          simpa [e] using (congrArg Additive.toMul ht₂).symm
        rw [hz₁, hz₂, ← Circle.exp_add, ← mul_add, hs_comp, hs_comp, hs_comp, map_add, toMul_add] }
  refine ⟨s, hs_cont, MonoidHom.ext fun z ↦ by
    obtain ⟨t, ht⟩ := he_surj (Additive.ofMul z)
    have hz : z = Circle.exp (2 * Real.pi * t) := by
      simpa [e] using (congrArg Additive.toMul ht).symm
    change p (s_fun z) = z; rw [hz, hs_comp, hpΨ]⟩

end CircleExtension

/-! ### Non-Degenerate Witnesses on `Circle` -/
section Witnesses
/-- The projection `MonoidHom.fst Circle Circle : Circle × Circle →* Circle` is an open map. -/
theorem isOpenMap_fst_circle : IsOpenMap (MonoidHom.fst Circle Circle) :=
  isOpenMap_of_continuous_surjective_hom _ continuous_fst Prod.fst_surjective

/-- The central extension `MonoidHom.fst Circle Circle : Circle × Circle →* Circle` splits. -/
theorem exists_continuous_section_prod_circle :
    ∃ s : Circle →* Circle × Circle,
      Continuous s ∧ (MonoidHom.fst Circle Circle).comp s = MonoidHom.id Circle := by
  refine exists_continuous_section_of_central_circle_extension _ continuous_fst Prod.fst_surjective
    (MonoidHom.inr Circle Circle) (continuous_const.prodMk continuous_id)
    (fun _ _ h ↦ (Prod.mk.inj h).2) (Set.ext fun ⟨z, w⟩ ↦ ?_)
  simp [MonoidHom.inr_apply, Subgroup.mem_prod, eq_comm]
end Witnesses
end TopologicalGroup
