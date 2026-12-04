module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.DiskFilling
public import PaperLib.Dynamics.TopologicalAnosovRigidity.GridCycle

/-!
# Impossibility of Positively Transverse Loops

Proves `not_exists_posTransverse_loop`: in a simply connected metric space carrying a globally
positively oriented `(1, u)` local product atlas with uniform local exponential contraction along
`W^u`, no continuous loop can be everywhere locally strictly increasing in `chartCoordS`.
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric Set Topology

/-! ### 3. Impossibility of a positively transverse loop -/

section NoPosTransverseLoop

private def minPt {N : ℕ} (p q : GridPt N) : GridPt N :=
  if p.1.1 < q.1.1 ∨ (p.1.1 = q.1.1 ∧ p.2.1 ≤ q.2.1) then p else q

private lemma minPt_symm {N : ℕ} (p q : GridPt N) : minPt p q = minPt q p := by
  rcases p with ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩
  rcases q with ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩
  simp only [minPt]
  by_cases h1 : p1 < q1 ∨ (p1 = q1 ∧ p2 ≤ q2)
  · by_cases h2 : q1 < p1 ∨ (q1 = p1 ∧ q2 ≤ p2)
    · have h1' : p1 = q1 := by omega
      have h2' : p2 = q2 := by omega
      subst h1' h2'
      rfl
    · simp only [h1, h2, ite_true, ite_false]
  · have h2 : q1 < p1 ∨ (q1 = p1 ∧ q2 ≤ p2) := by omega
    simp only [h1, h2, ite_true, ite_false]

private lemma exists_perturbed_grid_vertices {E : Type*} [MetricSpace E] {u : ℕ}
    {f : E ≃ₜ E} {ε r₀ ρ : ℝ} {N : ℕ} (hρ_pos : 0 < ρ) (hρ_small : ρ < r₀ / 8)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (hh : ∀ a : E, IsLocalProductChart 1 u f ε (hpos a) ∧ hpos a (0, 0) = a ∧
      Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4))
    (hinc : ∀ a b : E, ∀ (_ : IsLocalProductChart 1 u f ε (hpos a))
      (hb : IsLocalProductChart 1 u f ε (hpos b)),
      ∀ (y : EuclideanSpace ℝ (Fin u)) {t₁ t₂ : ℝ}, t₁ < t₂ →
        (∀ t ∈ Set.Icc t₁ t₂,
          hpos a (realEquivEuclideanOne t, y) ∈ Set.range (hpos b)) →
        chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₁, y)) <
          chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₂, y)))
    (D_pt : GridPt N → E) (c : GridTri N → E) (isBdy : GridPt N → Prop)
    (hD_c : ∀ (T : GridTri N) (k : Fin 3), dist (D_pt (triVert T k)) (c T) < ρ / 4 + r₀ / 8)
    (hbdy_distinct : ∀ (T : GridTri N) (k₁ k₂ : Fin 3), k₁ ≠ k₂ →
      isBdy (triVert T k₁) → isBdy (triVert T k₂) →
      chartCoordS (hpos (c T)) (hh (c T)).1.1 (D_pt (triVert T k₁)) ≠
        chartCoordS (hpos (c T)) (hh (c T)).1.1 (D_pt (triVert T k₂))) :
    ∃ x : GridPt N → E,
      (∀ p, isBdy p → x p = D_pt p) ∧
      (∀ p, dist (x p) (D_pt p) < ρ / 4) ∧
      (∀ (T : GridTri N) (k₁ k₂ : Fin 3), k₁ ≠ k₂ →
        chartCoordS (hpos (c T)) (hh (c T)).1.1 (x (triVert T k₁)) ≠
          chartCoordS (hpos (c T)) (hh (c T)).1.1 (x (triVert T k₂))) := by
  classical
  let K_pts : ℕ := Fintype.card (GridPt N)
  let ePt : Fin K_pts ≃ GridPt N := (Fintype.equivFin (GridPt N)).symm
  have hpert : ∀ m ≤ K_pts, ∃ x : GridPt N → E,
      (∀ p, isBdy p → x p = D_pt p) ∧
      (∀ p, dist (x p) (D_pt p) < ρ / 4) ∧
      (∀ (T : GridTri N) (k₁ k₂ : Fin 3), k₁ ≠ k₂ →
        (isBdy (triVert T k₁) ∨ (ePt.symm (triVert T k₁)).1 < m) →
        (isBdy (triVert T k₂) ∨ (ePt.symm (triVert T k₂)).1 < m) →
        chartCoordS (hpos (c T)) (hh (c T)).1.1 (x (triVert T k₁)) ≠
          chartCoordS (hpos (c T)) (hh (c T)).1.1 (x (triVert T k₂))) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨D_pt, fun _ _ ↦ rfl, fun p ↦ by simp only [dist_self]; positivity, ?_⟩
      intro T k₁ k₂ hne h1 h2
      exact hbdy_distinct T k₁ k₂ hne (h1.resolve_right (by omega)) (h2.resolve_right (by omega))
    | succ m ih =>
      obtain ⟨x, hx_bdy, hx_dist, hx_sep⟩ := ih (Nat.le_of_succ_le hm)
      let p₀ : GridPt N := ePt ⟨m, hm⟩
      have hePt_p₀ : (ePt.symm p₀).1 = m := by simp only [p₀, Equiv.symm_apply_apply]
      by_cases hp₀_bdy : isBdy p₀
      · refine ⟨x, hx_bdy, hx_dist, fun T k₁ k₂ hne h1 h2 ↦ hx_sep T k₁ k₂ hne ?_ ?_⟩
        · rcases h1 with hb | hlt
          · exact Or.inl hb
          · by_cases heq : (ePt.symm (triVert T k₁)).1 = m
            · left
              have hp : triVert T k₁ = p₀ :=
                ePt.symm.injective (Fin.ext (heq.trans hePt_p₀.symm))
              rwa [hp]
            · exact Or.inr (by omega)
        · rcases h2 with hb | hlt
          · exact Or.inl hb
          · by_cases heq : (ePt.symm (triVert T k₂)).1 = m
            · left
              have hp : triVert T k₂ = p₀ :=
                ePt.symm.injective (Fin.ext (heq.trans hePt_p₀.symm))
              rwa [hp]
            · exact Or.inr (by omega)
      · let σ (t : ℝ) : E := hpos (D_pt p₀) (realEquivEuclideanOne t, 0)
        have hσ_cont : Continuous σ :=
          (hh (D_pt p₀)).1.1.continuous.comp
            (realEquivEuclideanOne.continuous.prodMk continuous_const)
        have hσ0 : σ 0 = D_pt p₀ := by
          simp only [σ, realEquivEuclideanOne_zero]; exact (hh (D_pt p₀)).2.1
        obtain ⟨δ, hδ, hσ_ball⟩ := Metric.continuousAt_iff.mp hσ_cont.continuousAt (ρ / 4)
          (by positivity)
        have hσ_in_c : ∀ (T : GridTri N) (k : Fin 3), triVert T k = p₀ →
            ∀ t ∈ Set.Ioo (-δ) δ, σ t ∈ Set.range (hpos (c T)) := by
          intro T k htk t ht
          have htd : dist t 0 < δ := by rw [Real.dist_eq, sub_zero, abs_lt]; exact ht
          have h1 : dist (σ t) (D_pt p₀) < ρ / 4 := by simpa only [hσ0] using hσ_ball htd
          have h2 : dist (D_pt p₀) (c T) < ρ / 4 + r₀ / 8 := by rw [← htk]; exact hD_c T k
          apply (hh (c T)).2.2.1
          rw [Metric.mem_ball]
          calc dist (σ t) (c T)
              ≤ dist (σ t) (D_pt p₀) + dist (D_pt p₀) (c T) := dist_triangle _ _ _
            _ < ρ / 4 + (ρ / 4 + r₀ / 8) := add_lt_add h1 h2
            _ < r₀ := by linarith
        have hσ_inj : ∀ (T : GridTri N) (k : Fin 3), triVert T k = p₀ →
            Set.InjOn (fun t ↦ chartCoordS (hpos (c T)) (hh (c T)).1.1 (σ t))
              (Set.Ioo (-δ) δ) := by
          intro T k htk
          have hmono : StrictMonoOn
              (fun t ↦ chartCoordS (hpos (c T)) (hh (c T)).1.1 (σ t)) (Set.Ioo (-δ) δ) := by
            intro t₁ ht₁ t₂ ht₂ hlt
            exact hinc (D_pt p₀) (c T) (hh _).1 (hh _).1 0 hlt (fun t ht ↦
              hσ_in_c T k htk t ⟨lt_of_lt_of_le ht₁.1 ht.1, lt_of_le_of_lt ht.2 ht₂.2⟩)
          exact hmono.injOn
        let bad : Set ℝ :=
          ⋃ p : GridTri N × Fin 3 × Fin 3,
            if h : triVert p.1 p.2.1 = p₀ then
              {t ∈ Set.Ioo (-δ) δ |
                chartCoordS (hpos (c p.1)) (hh (c p.1)).1.1 (σ t) =
                  chartCoordS (hpos (c p.1)) (hh (c p.1)).1.1 (x (triVert p.1 p.2.2))}
            else ∅
        have hbad_fin : bad.Finite := by
          refine Set.finite_iUnion (fun p ↦ ?_)
          split_ifs with h
          · exact Set.Subsingleton.finite (fun t₁ ht₁ t₂ ht₂ ↦
              hσ_inj p.1 p.2.1 h ht₁.1 ht₂.1 (ht₁.2.trans ht₂.2.symm))
          · exact Set.finite_empty
        have hinf : (Set.Ioo (-δ) δ).Infinite := Set.Ioo_infinite (by linarith)
        obtain ⟨t₀, ht₀_mem, ht₀_nbad⟩ := (hinf.sdiff hbad_fin).nonempty
        let x' : GridPt N → E := Function.update x p₀ (σ t₀)
        refine ⟨x', ?_, ?_, ?_⟩
        · intro p hp
          have hne : p ≠ p₀ := fun heq ↦ hp₀_bdy (heq ▸ hp)
          simp only [x', Function.update_of_ne hne]
          exact hx_bdy p hp
        · intro p
          by_cases heq : p = p₀
          · subst heq
            simp only [x', Function.update_self]
            have htd : dist t₀ 0 < δ := by rw [Real.dist_eq, sub_zero, abs_lt]; exact ht₀_mem
            simpa only [hσ0] using hσ_ball htd
          · simp only [x', Function.update_of_ne heq]
            exact hx_dist p
        · intro T k₁ k₂ hne h1 h2
          by_cases hp1 : triVert T k₁ = p₀
          · have hp2 : triVert T k₂ ≠ p₀ := by
              intro h2eq
              have hveq : triVert T k₁ = triVert T k₂ := hp1.trans h2eq.symm
              exact hne (triVert_injective T hveq)
            simp only [x', hp1, Function.update_self, Function.update_of_ne hp2]
            intro heq
            apply ht₀_nbad
            refine Set.mem_iUnion.mpr ⟨(T, k₁, k₂), ?_⟩
            simp only [hp1, dite_true]
            exact ⟨ht₀_mem, heq⟩
          · by_cases hp2 : triVert T k₂ = p₀
            · simp only [x', hp2, Function.update_self, Function.update_of_ne hp1]
              intro heq
              apply ht₀_nbad
              refine Set.mem_iUnion.mpr ⟨(T, k₂, k₁), ?_⟩
              simp only [hp2, dite_true]
              exact ⟨ht₀_mem, heq.symm⟩
            · simp only [x', Function.update_of_ne hp1, Function.update_of_ne hp2]
              have h1' : isBdy (triVert T k₁) ∨ (ePt.symm (triVert T k₁)).1 < m := by
                rcases h1 with hb | hlt
                · exact Or.inl hb
                · right
                  have hne_m : (ePt.symm (triVert T k₁)).1 ≠ m := fun heq ↦
                    hp1 (ePt.symm.injective (Fin.ext (heq.trans hePt_p₀.symm)))
                  omega
              have h2' : isBdy (triVert T k₂) ∨ (ePt.symm (triVert T k₂)).1 < m := by
                rcases h2 with hb | hlt
                · exact Or.inl hb
                · right
                  have hne_m : (ePt.symm (triVert T k₂)).1 ≠ m := fun heq ↦
                    hp2 (ePt.symm.injective (Fin.ext (heq.trans hePt_p₀.symm)))
                  omega
              exact hx_sep T k₁ k₂ hne h1' h2'
  obtain ⟨x, hx_bdy, hx_dist, hx_sep_all⟩ := hpert K_pts le_rfl
  exact ⟨x, hx_bdy, hx_dist, fun T k₁ k₂ hne ↦
    hx_sep_all T k₁ k₂ hne (Or.inr (ePt.symm _).2) (Or.inr (ePt.symm _).2)⟩

private noncomputable def gridBdyArc {E : Type*} (N : ℕ) (γ : ℝ → E) (D : ℝ × ℝ → E)
    (T : GridTri N) (k : Fin 3) (t : ℝ) : E :=
  match T.2.2, k.1 with
  | false, 0 => γ (((T.1.1 : ℝ) + t) / (4 * (N : ℝ)))
  | false, 1 => γ (((N : ℝ) + (T.2.1.1 : ℝ) + t) / (4 * (N : ℝ)))
  | true, 1 => γ ((3 * (N : ℝ) - (T.1.1 : ℝ) - 1 + t) / (4 * (N : ℝ)))
  | true, 2 => γ ((4 * (N : ℝ) - (T.2.1.1 : ℝ) - 1 + t) / (4 * (N : ℝ)))
  | _, _ => D (((triVert T k).1.1 : ℝ) / (N : ℝ), ((triVert T k).2.1 : ℝ) / (N : ℝ))

private lemma gridBdyArc_spec {E : Type*} [TopologicalSpace E] {N : ℕ}
    (hN_pos : (0 : ℝ) < (N : ℝ)) {γ : ℝ → E}
    (hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1)) {D : ℝ × ℝ → E}
    (hD_bot : ∀ s ∈ Set.Icc (0 : ℝ) 1, D (s, 0) = γ (s / 4))
    (hD_right : ∀ s ∈ Set.Icc (0 : ℝ) 1, D (1, s) = γ ((1 + s) / 4))
    (hD_top : ∀ s ∈ Set.Icc (0 : ℝ) 1, D (s, 1) = γ ((3 - s) / 4))
    (hD_left : ∀ s ∈ Set.Icc (0 : ℝ) 1, D (0, s) = γ ((4 - s) / 4))
    (box : E → Set E) (c : GridTri N → E) (val : GridTri N → E → ℝ)
    (hball_box : ∀ (T : GridTri N) (u : ℝ × ℝ),
      (T.1.1 : ℝ) / (N : ℝ) ≤ u.1 → u.1 ≤ ((T.1.1 + 1 : ℕ) : ℝ) / (N : ℝ) →
      (T.2.1.1 : ℝ) / (N : ℝ) ≤ u.2 → u.2 ≤ ((T.2.1.1 + 1 : ℕ) : ℝ) / (N : ℝ) →
      D u ∈ box (c T))
    (hγ_arc_mono : ∀ (T : GridTri N) (θ₀ θ₁ : ℝ),
      0 ≤ θ₀ → θ₀ < θ₁ → θ₁ ≤ 1 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, γ ((1 - t) * θ₀ + t * θ₁) ∈ box (c T)) →
      StrictMonoOn (fun t ↦ val T (γ ((1 - t) * θ₀ + t * θ₁))) (Set.Icc (0 : ℝ) 1))
    (T : GridTri N) (k : Fin 3) (hnb : triNeighbor T k = none) :
    gridBdyArc N γ D T k 0 =
      D (((triVert T k).1.1 : ℝ) / (N : ℝ), ((triVert T k).2.1 : ℝ) / (N : ℝ)) ∧
    gridBdyArc N γ D T k 1 =
      D (((triVert T (k + 1)).1.1 : ℝ) / (N : ℝ), ((triVert T (k + 1)).2.1 : ℝ) / (N : ℝ)) ∧
    ContinuousOn (gridBdyArc N γ D T k) (Set.Icc (0 : ℝ) 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, gridBdyArc N γ D T k t ∈ box (c T)) ∧
    StrictMonoOn (fun t ↦ val T (gridBdyArc N γ D T k t)) (Set.Icc (0 : ℝ) 1) := by
  rcases T with ⟨⟨i, hi⟩, ⟨j, hj⟩, b⟩
  have hi_le : (i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hi
  have hj_le : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hj
  rw [triNeighbor_eq_none_iff] at hnb
  rcases hnb with ⟨rfl, rfl, hj0⟩ | ⟨rfl, rfl, hiN⟩ | ⟨rfl, rfl, hjN⟩ | ⟨rfl, rfl, hi0⟩
  · -- `(i, 0, false), k = 0` (bottom edge)
    dsimp only at hj0
    subst hj0
    let θ₀ : ℝ := (i : ℝ) / (4 * (N : ℝ))
    let θ₁ : ℝ := ((i : ℝ) + 1) / (4 * (N : ℝ))
    have heq : ∀ t : ℝ, gridBdyArc N γ D (⟨i, hi⟩, ⟨0, hj⟩, false) 0 t =
        γ ((1 - t) * θ₀ + t * θ₁) := fun t ↦ by
      change γ (((i : ℝ) + t) / (4 * (N : ℝ))) = γ ((1 - t) * θ₀ + t * θ₁)
      congr 1; simp only [θ₀, θ₁]; field_simp [hN_pos.ne']; ring
    have hin : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        γ ((1 - t) * θ₀ + t * θ₁) ∈ box (c (⟨i, hi⟩, ⟨0, hj⟩, false)) := fun t ht ↦ by
      have hx : ((i : ℝ) + t) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) i]) hN_pos.le,
          (div_le_one hN_pos).mpr (by linarith [ht.2])⟩
      have hD_eq : D (((i : ℝ) + t) / (N : ℝ), 0) = γ ((1 - t) * θ₀ + t * θ₁) := by
        rw [hD_bot _ hx]; congr 1; simp only [θ₀, θ₁]; field_simp [hN_pos.ne']; ring
      rw [← hD_eq]
      exact hball_box _ _ (div_le_div_of_nonneg_right (by linarith [ht.1]) hN_pos.le)
        (div_le_div_of_nonneg_right (by simp; linarith [ht.2]) hN_pos.le)
        (by simp) (div_nonneg (by positivity) hN_pos.le)
    refine ⟨?_, ?_, ?_, fun t ht ↦ ?_, fun u hu v hv huv ↦ ?_⟩
    · change γ (((i : ℝ) + 0) / (4 * (N : ℝ))) = D ((i : ℝ) / (N : ℝ), ((0 : ℕ) : ℝ) / (N : ℝ))
      rw [Nat.cast_zero, zero_div, add_zero, hD_bot _ ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le,
        (div_le_one hN_pos).mpr (by linarith)⟩]
      congr 1; ring
    · change γ (((i : ℝ) + 1) / (4 * (N : ℝ))) =
        D (((i + 1 : ℕ) : ℝ) / (N : ℝ), ((0 : ℕ) : ℝ) / (N : ℝ))
      rw [Nat.cast_zero, zero_div, Nat.cast_add, Nat.cast_one,
        hD_bot _ ⟨div_nonneg (by positivity) hN_pos.le, (div_le_one hN_pos).mpr hi_le⟩]
      congr 1; ring
    · have haff : Continuous (fun t : ℝ ↦ (1 - t) * θ₀ + t * θ₁) :=
        ((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)
      exact (hγ_cont.comp haff.continuousOn (fun t ht ↦ ⟨by
        have : 0 ≤ θ₀ := div_nonneg (Nat.cast_nonneg _) (by positivity)
        have : 0 ≤ θ₁ := div_nonneg (by positivity) (by positivity)
        nlinarith [ht.1, ht.2], by
        have : θ₀ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        have : θ₁ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        nlinarith [ht.1, ht.2]⟩)).congr (fun t _ ↦ heq t)
    · rw [heq t]; exact hin t ht
    · have hmono := hγ_arc_mono (⟨i, hi⟩, ⟨0, hj⟩, false) θ₀ θ₁
        (div_nonneg (Nat.cast_nonneg _) (by positivity))
        (div_lt_div_of_pos_right (by linarith) (by positivity))
        ((div_le_one (by positivity)).mpr (by linarith)) hin
      change val _ (gridBdyArc N γ D (⟨i, hi⟩, ⟨0, hj⟩, false) 0 u) <
        val _ (gridBdyArc N γ D (⟨i, hi⟩, ⟨0, hj⟩, false) 0 v)
      rw [heq u, heq v]; exact hmono hu hv huv
  · -- `(N - 1, j, false), k = 1` (right edge)
    dsimp only at hiN
    have hi_eq : (i : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hiN
    let θ₀ : ℝ := ((N : ℝ) + (j : ℝ)) / (4 * (N : ℝ))
    let θ₁ : ℝ := ((N : ℝ) + (j : ℝ) + 1) / (4 * (N : ℝ))
    have heq : ∀ t : ℝ, gridBdyArc N γ D (⟨i, hi⟩, ⟨j, hj⟩, false) 1 t =
        γ ((1 - t) * θ₀ + t * θ₁) := fun t ↦ by
      change γ (((N : ℝ) + (j : ℝ) + t) / (4 * (N : ℝ))) = γ ((1 - t) * θ₀ + t * θ₁)
      congr 1; simp only [θ₀, θ₁]; field_simp [hN_pos.ne']; ring
    have hin : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        γ ((1 - t) * θ₀ + t * θ₁) ∈ box (c (⟨i, hi⟩, ⟨j, hj⟩, false)) := fun t ht ↦ by
      have hy : ((j : ℝ) + t) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) j]) hN_pos.le,
          (div_le_one hN_pos).mpr (by linarith [ht.2])⟩
      have hD_eq : D (1, ((j : ℝ) + t) / (N : ℝ)) = γ ((1 - t) * θ₀ + t * θ₁) := by
        rw [hD_right _ hy]; congr 1; simp only [θ₀, θ₁]; field_simp [hN_pos.ne']; ring
      rw [← hD_eq]
      exact hball_box _ _ ((div_le_one hN_pos).mpr (by linarith))
        (by rw [Nat.cast_add, Nat.cast_one, hi_eq, div_self hN_pos.ne'])
        (div_le_div_of_nonneg_right (by linarith [ht.1]) hN_pos.le)
        (div_le_div_of_nonneg_right (by simp; linarith [ht.2]) hN_pos.le)
    refine ⟨?_, ?_, ?_, fun t ht ↦ ?_, fun u hu v hv huv ↦ ?_⟩
    · change γ (((N : ℝ) + (j : ℝ) + 0) / (4 * (N : ℝ))) =
        D (((i + 1 : ℕ) : ℝ) / (N : ℝ), (j : ℝ) / (N : ℝ))
      rw [Nat.cast_add, Nat.cast_one, hi_eq, div_self hN_pos.ne', add_zero,
        hD_right _ ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le,
          (div_le_one hN_pos).mpr (by linarith)⟩]
      congr 1; field_simp [hN_pos.ne']
    · change γ (((N : ℝ) + (j : ℝ) + 1) / (4 * (N : ℝ))) =
        D (((i + 1 : ℕ) : ℝ) / (N : ℝ), ((j + 1 : ℕ) : ℝ) / (N : ℝ))
      rw [Nat.cast_add, Nat.cast_one, hi_eq, div_self hN_pos.ne', Nat.cast_add, Nat.cast_one,
        hD_right _ ⟨div_nonneg (by positivity) hN_pos.le, (div_le_one hN_pos).mpr hj_le⟩]
      congr 1; field_simp [hN_pos.ne']; ring
    · have haff : Continuous (fun t : ℝ ↦ (1 - t) * θ₀ + t * θ₁) :=
        ((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)
      exact (hγ_cont.comp haff.continuousOn (fun t ht ↦ ⟨by
        have : 0 ≤ θ₀ := div_nonneg (by positivity) (by positivity)
        have : 0 ≤ θ₁ := div_nonneg (by positivity) (by positivity)
        nlinarith [ht.1, ht.2], by
        have : θ₀ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        have : θ₁ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        nlinarith [ht.1, ht.2]⟩)).congr (fun t _ ↦ heq t)
    · rw [heq t]; exact hin t ht
    · have hmono := hγ_arc_mono (⟨i, hi⟩, ⟨j, hj⟩, false) θ₀ θ₁
        (div_nonneg (by positivity) (by positivity))
        (div_lt_div_of_pos_right (by linarith) (by positivity))
        ((div_le_one (by positivity)).mpr (by linarith)) hin
      change val _ (gridBdyArc N γ D (⟨i, hi⟩, ⟨j, hj⟩, false) 1 u) <
        val _ (gridBdyArc N γ D (⟨i, hi⟩, ⟨j, hj⟩, false) 1 v)
      rw [heq u, heq v]; exact hmono hu hv huv
  · -- `(i, N - 1, true), k = 1` (top edge)
    dsimp only at hjN
    have hj_eq : (j : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hjN
    let θ₀ : ℝ := (3 * (N : ℝ) - (i : ℝ) - 1) / (4 * (N : ℝ))
    let θ₁ : ℝ := (3 * (N : ℝ) - (i : ℝ)) / (4 * (N : ℝ))
    have heq : ∀ t : ℝ, gridBdyArc N γ D (⟨i, hi⟩, ⟨j, hj⟩, true) 1 t =
        γ ((1 - t) * θ₀ + t * θ₁) := fun t ↦ by
      change γ ((3 * (N : ℝ) - (i : ℝ) - 1 + t) / (4 * (N : ℝ))) = γ ((1 - t) * θ₀ + t * θ₁)
      congr 1; simp only [θ₀, θ₁]; field_simp [hN_pos.ne']; ring
    have hin : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        γ ((1 - t) * θ₀ + t * θ₁) ∈ box (c (⟨i, hi⟩, ⟨j, hj⟩, true)) := fun t ht ↦ by
      have hx : ((i : ℝ) + 1 - t) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [ht.2, Nat.cast_nonneg (α := ℝ) i]) hN_pos.le,
          (div_le_one hN_pos).mpr (by linarith [ht.1])⟩
      have hD_eq : D (((i : ℝ) + 1 - t) / (N : ℝ), 1) = γ ((1 - t) * θ₀ + t * θ₁) := by
        rw [hD_top _ hx]; congr 1; simp only [θ₀, θ₁]; field_simp [hN_pos.ne']; ring
      rw [← hD_eq]
      exact hball_box _ _ (div_le_div_of_nonneg_right (by linarith [ht.2]) hN_pos.le)
        (div_le_div_of_nonneg_right (by simp; linarith [ht.1]) hN_pos.le)
        ((div_le_one hN_pos).mpr (by linarith))
        (by rw [Nat.cast_add, Nat.cast_one, hj_eq, div_self hN_pos.ne'])
    refine ⟨?_, ?_, ?_, fun t ht ↦ ?_, fun u hu v hv huv ↦ ?_⟩
    · change γ ((3 * (N : ℝ) - (i : ℝ) - 1 + 0) / (4 * (N : ℝ))) =
        D (((i + 1 : ℕ) : ℝ) / (N : ℝ), ((j + 1 : ℕ) : ℝ) / (N : ℝ))
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one, hj_eq, div_self hN_pos.ne',
        add_zero, hD_top _ ⟨div_nonneg (by positivity) hN_pos.le, (div_le_one hN_pos).mpr hi_le⟩]
      congr 1; field_simp [hN_pos.ne']; ring
    · change γ ((3 * (N : ℝ) - (i : ℝ) - 1 + 1) / (4 * (N : ℝ))) =
        D ((i : ℝ) / (N : ℝ), ((j + 1 : ℕ) : ℝ) / (N : ℝ))
      rw [Nat.cast_add, Nat.cast_one, hj_eq, div_self hN_pos.ne',
        hD_top _ ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le,
          (div_le_one hN_pos).mpr (by linarith)⟩]
      congr 1; field_simp [hN_pos.ne']; ring
    · have haff : Continuous (fun t : ℝ ↦ (1 - t) * θ₀ + t * θ₁) :=
        ((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)
      exact (hγ_cont.comp haff.continuousOn (fun t ht ↦ ⟨by
        have : 0 ≤ θ₀ := div_nonneg (by linarith) (by positivity)
        have : 0 ≤ θ₁ := div_nonneg (by linarith) (by positivity)
        nlinarith [ht.1, ht.2], by
        have : θ₀ ≤ 1 := (div_le_one (by positivity)).mpr
          (by linarith [Nat.cast_nonneg (α := ℝ) i])
        have : θ₁ ≤ 1 := (div_le_one (by positivity)).mpr
          (by linarith [Nat.cast_nonneg (α := ℝ) i])
        nlinarith [ht.1, ht.2]⟩)).congr (fun t _ ↦ heq t)
    · rw [heq t]; exact hin t ht
    · have hmono := hγ_arc_mono (⟨i, hi⟩, ⟨j, hj⟩, true) θ₀ θ₁
        (div_nonneg (by linarith) (by positivity))
        (div_lt_div_of_pos_right (by linarith) (by positivity))
        ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) i])) hin
      change val _ (gridBdyArc N γ D (⟨i, hi⟩, ⟨j, hj⟩, true) 1 u) <
        val _ (gridBdyArc N γ D (⟨i, hi⟩, ⟨j, hj⟩, true) 1 v)
      rw [heq u, heq v]; exact hmono hu hv huv
  · -- `(0, j, true), k = 2` (left edge)
    dsimp only at hi0
    subst hi0
    let θ₀ : ℝ := (4 * (N : ℝ) - (j : ℝ) - 1) / (4 * (N : ℝ))
    let θ₁ : ℝ := (4 * (N : ℝ) - (j : ℝ)) / (4 * (N : ℝ))
    have heq : ∀ t : ℝ, gridBdyArc N γ D (⟨0, hi⟩, ⟨j, hj⟩, true) 2 t =
        γ ((1 - t) * θ₀ + t * θ₁) := fun t ↦ by
      change γ ((4 * (N : ℝ) - (j : ℝ) - 1 + t) / (4 * (N : ℝ))) = γ ((1 - t) * θ₀ + t * θ₁)
      congr 1; simp only [θ₀, θ₁]; field_simp [hN_pos.ne']; ring
    have hin : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        γ ((1 - t) * θ₀ + t * θ₁) ∈ box (c (⟨0, hi⟩, ⟨j, hj⟩, true)) := fun t ht ↦ by
      have hy : ((j : ℝ) + 1 - t) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [ht.2, Nat.cast_nonneg (α := ℝ) j]) hN_pos.le,
          (div_le_one hN_pos).mpr (by linarith [ht.1])⟩
      have hD_eq : D (0, ((j : ℝ) + 1 - t) / (N : ℝ)) = γ ((1 - t) * θ₀ + t * θ₁) := by
        rw [hD_left _ hy]; congr 1; simp only [θ₀, θ₁]; field_simp [hN_pos.ne']; ring
      rw [← hD_eq]
      exact hball_box _ _ (by simp) (div_nonneg (by positivity) hN_pos.le)
        (div_le_div_of_nonneg_right (by linarith [ht.2]) hN_pos.le)
        (div_le_div_of_nonneg_right (by simp; linarith [ht.1]) hN_pos.le)
    refine ⟨?_, ?_, ?_, fun t ht ↦ ?_, fun u hu v hv huv ↦ ?_⟩
    · change γ ((4 * (N : ℝ) - (j : ℝ) - 1 + 0) / (4 * (N : ℝ))) =
        D (((0 : ℕ) : ℝ) / (N : ℝ), ((j + 1 : ℕ) : ℝ) / (N : ℝ))
      rw [Nat.cast_zero, zero_div, Nat.cast_add, Nat.cast_one, add_zero,
        hD_left _ ⟨div_nonneg (by positivity) hN_pos.le, (div_le_one hN_pos).mpr hj_le⟩]
      congr 1; field_simp [hN_pos.ne']; ring
    · change γ ((4 * (N : ℝ) - (j : ℝ) - 1 + 1) / (4 * (N : ℝ))) =
        D (((0 : ℕ) : ℝ) / (N : ℝ), (j : ℝ) / (N : ℝ))
      rw [Nat.cast_zero, zero_div, hD_left _ ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le,
        (div_le_one hN_pos).mpr (by linarith)⟩]
      congr 1; field_simp [hN_pos.ne']; ring
    · have haff : Continuous (fun t : ℝ ↦ (1 - t) * θ₀ + t * θ₁) :=
        ((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)
      exact (hγ_cont.comp haff.continuousOn (fun t ht ↦ ⟨by
        have : 0 ≤ θ₀ := div_nonneg (by linarith) (by positivity)
        have : 0 ≤ θ₁ := div_nonneg (by linarith) (by positivity)
        nlinarith [ht.1, ht.2], by
        have : θ₀ ≤ 1 := (div_le_one (by positivity)).mpr
          (by linarith [Nat.cast_nonneg (α := ℝ) j])
        have : θ₁ ≤ 1 := (div_le_one (by positivity)).mpr
          (by linarith [Nat.cast_nonneg (α := ℝ) j])
        nlinarith [ht.1, ht.2]⟩)).congr (fun t _ ↦ heq t)
    · rw [heq t]; exact hin t ht
    · have hmono := hγ_arc_mono (⟨0, hi⟩, ⟨j, hj⟩, true) θ₀ θ₁
        (div_nonneg (by linarith) (by positivity))
        (div_lt_div_of_pos_right (by linarith) (by positivity))
        ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])) hin
      change val _ (gridBdyArc N γ D (⟨0, hi⟩, ⟨j, hj⟩, true) 2 u) <
        val _ (gridBdyArc N γ D (⟨0, hi⟩, ⟨j, hj⟩, true) 2 v)
      rw [heq u, heq v]; exact hmono hu hv huv

/-- No continuous loop in a simply connected space `E` can be everywhere locally strictly
increasing in the `W^s`-coordinate `chartCoordS` of a globally positively oriented `(1, u)` local
product atlas. -/
theorem not_exists_posTransverse_loop {E : Type*} [MetricSpace E] [SimplyConnectedSpace E]
    {u : ℕ} {f : E ≃ₜ E} {lam ε r₀ : ℝ}
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hr₀ : 0 < r₀)
    (hcon_u : ∀ a b : E, b ∈ localUnstableSet f ε a →
      ∀ k : ℕ, dist ((f ^ (-(k : ℤ))) a) ((f ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (hh : ∀ a : E, IsLocalProductChart 1 u f ε (hpos a) ∧ hpos a (0, 0) = a ∧
      Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4))
    (hinc : ∀ a b : E, ∀ (_ : IsLocalProductChart 1 u f ε (hpos a))
      (hb : IsLocalProductChart 1 u f ε (hpos b)),
      ∀ (y : EuclideanSpace ℝ (Fin u)) {t₁ t₂ : ℝ}, t₁ < t₂ →
        (∀ t ∈ Set.Icc t₁ t₂, hpos a (realEquivEuclideanOne t, y) ∈ Set.range (hpos b)) →
        chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₁, y)) <
          chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₂, y)))
    (γ : ℝ → E) (hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1)) (hγ_closed : γ 0 = γ 1)
    (hγ_pos : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∃ δ > 0,
      ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
        |t₁ - θ| < δ → |t₂ - θ| < δ →
        γ t₁ ∈ Set.range (hpos (γ θ)) ∧ γ t₂ ∈ Set.range (hpos (γ θ)) ∧
        (t₁ < t₂ →
          chartCoordS (hpos (γ θ)) (hh (γ θ)).1.1 (γ t₁) <
            chartCoordS (hpos (γ θ)) (hh (γ θ)).1.1 (γ t₂))) :
    False := by
  classical
  -- Step 1: Fill `γ` by a continuous disk `D : [0, 1]² → E`.
  obtain ⟨D, hD_cont, hD_bot, hD_right, hD_top, hD_left⟩ :=
    exists_disk_filling_of_loop γ hγ_cont hγ_closed
  let sq : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hsq_comp : IsCompact sq := isCompact_Icc.prod isCompact_Icc
  let K : Set E := D '' sq
  have hK_comp : IsCompact K := hsq_comp.image_of_continuousOn hD_cont
  -- Step 2: Cover compact `K` by finitely many convex chart boxes `U_z`.
  have hbox_all : ∀ z : E, ∃ η > 0, ∃ ρ > 0, ρ < r₀ / 8 ∧
      Metric.ball z (2 * ρ) ⊆ hpos z '' (Metric.ball 0 η ×ˢ Metric.ball 0 η) ∧
      hpos z '' (Metric.ball 0 η ×ˢ Metric.ball 0 η) ⊆ Metric.ball z (r₀ / 4) :=
    fun z ↦ exists_convexBox_ball hr₀ hpos hh z
  choose η_of hη_pos ρ_of hρ_pos hρ_lt hball_sub hbox_sub using hbox_all
  let box (z : E) : Set E := hpos z '' (Metric.ball 0 (η_of z) ×ˢ Metric.ball 0 (η_of z))
  have hK_cov : K ⊆ ⋃ z ∈ K, Metric.ball z (ρ_of z) := fun w hw ↦
    Set.mem_biUnion hw (Metric.mem_ball_self (hρ_pos w))
  obtain ⟨F_set, -, hF_fin, hF_cov'⟩ := hK_comp.elim_finite_subcover_image
    (fun z _ ↦ Metric.isOpen_ball) hK_cov
  let F : Finset E := hF_fin.toFinset
  have hF_cov : K ⊆ ⋃ z ∈ F, Metric.ball z (ρ_of z) := by
    intro w hw
    obtain ⟨z, hz, hbw⟩ := Set.mem_iUnion₂.mp (hF_cov' hw)
    exact Set.mem_iUnion₂.mpr ⟨z, hF_fin.mem_toFinset.mpr hz, hbw⟩
  have hF_ne : F.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : D (0, 0) ∈ K := ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩
    have h1 := hF_cov h0
    simp [h] at h1
  let ρ : ℝ := F.inf' hF_ne ρ_of
  have hρ_min_pos : 0 < ρ := (Finset.lt_inf'_iff hF_ne).mpr (fun z _ ↦ hρ_pos z)
  have hρ_le : ∀ z ∈ F, ρ ≤ ρ_of z := fun z hz ↦ Finset.inf'_le ρ_of hz
  have hρ_small : ρ < r₀ / 8 := by
    obtain ⟨z, hz⟩ := hF_ne
    exact (hρ_le z hz).trans_lt (hρ_lt z)
  -- Step 3: Uniform continuity of `D` on `[0, 1]²` gives grid resolution `N ≥ 2`.
  have hD_unif : UniformContinuousOn D sq := hsq_comp.uniformContinuousOn_of_continuous hD_cont
  rw [Metric.uniformContinuousOn_iff] at hD_unif
  obtain ⟨δ_D, hδ_D, hD_osc⟩ := hD_unif (ρ / 4) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ_D)
  let N : ℕ := max 2 (N₀ + 1)
  have hN2 : 2 ≤ N := le_max_left 2 _
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_inv : (1 : ℝ) / (N : ℝ) < δ_D := by
    have h1 : (N₀ : ℝ) < (N : ℝ) := by
      have : N₀ < N := lt_of_lt_of_le (Nat.lt_succ_self N₀) (le_max_right 2 _)
      exact_mod_cast this
    have h2 : 1 / δ_D < (N : ℝ) := hN₀.trans h1
    rw [div_lt_iff₀ hN_pos]
    have h3 := (div_lt_iff₀ hδ_D).mp h2
    linarith
  -- Step 4: Grid points, base images `D_pt`, and box centers `z_pt`.
  let pt (p : GridPt N) : ℝ × ℝ := ((p.1.1 : ℝ) / (N : ℝ), (p.2.1 : ℝ) / (N : ℝ))
  have hpt_sq : ∀ p : GridPt N, pt p ∈ sq := fun p ↦ by
    have h1 : (p.1.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.lt_succ_iff.mp p.1.2)
    have h2 : (p.2.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.lt_succ_iff.mp p.2.2)
    exact ⟨⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le, (div_le_one hN_pos).mpr h1⟩,
      ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le, (div_le_one hN_pos).mpr h2⟩⟩
  let D_pt (p : GridPt N) : E := D (pt p)
  have hD_pt_cov : ∀ p : GridPt N, ∃ z ∈ F, dist (D_pt p) z < ρ_of z := fun p ↦ by
    obtain ⟨z, hz, hbd⟩ := Set.mem_iUnion₂.mp (hF_cov ⟨pt p, hpt_sq p, rfl⟩)
    exact ⟨z, hz, hbd⟩
  choose z_pt hz_pt_F hz_pt_dist using hD_pt_cov
  let cellBase (T : GridTri N) : GridPt N :=
    (⟨T.1.1, Nat.lt_succ_of_lt T.1.2⟩, ⟨T.2.1.1, Nat.lt_succ_of_lt T.2.1.2⟩)
  let c (T : GridTri N) : E := z_pt (cellBase T)
  have hD_cell : ∀ (T : GridTri N) (u : ℝ × ℝ),
      (T.1.1 : ℝ) / (N : ℝ) ≤ u.1 → u.1 ≤ ((T.1.1 + 1 : ℕ) : ℝ) / (N : ℝ) →
      (T.2.1.1 : ℝ) / (N : ℝ) ≤ u.2 → u.2 ≤ ((T.2.1.1 + 1 : ℕ) : ℝ) / (N : ℝ) →
      dist (D u) (D_pt (cellBase T)) < ρ / 4 := by
    intro T u hu1 hu2 hv1 hv2
    have hu_sq : u ∈ sq := by
      have h1 : ((T.1.1 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast T.1.2
      have h2 : ((T.2.1.1 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast T.2.1.2
      exact ⟨⟨le_trans (div_nonneg (Nat.cast_nonneg _) hN_pos.le) hu1,
          hu2.trans ((div_le_one hN_pos).mpr h1)⟩,
        ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hN_pos.le) hv1,
          hv2.trans ((div_le_one hN_pos).mpr h2)⟩⟩
    apply hD_osc u hu_sq (pt (cellBase T)) (hpt_sq _)
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hdx : |u.1 - (T.1.1 : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hu1)]
      have h2' : u.1 ≤ (T.1.1 : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
        rwa [Nat.cast_add, Nat.cast_one, add_div] at hu2
      linarith
    have hdy : |u.2 - (T.2.1.1 : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hv1)]
      have h2' : u.2 ≤ (T.2.1.1 : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
        rwa [Nat.cast_add, Nat.cast_one, add_div] at hv2
      linarith
    exact lt_of_le_of_lt (max_le hdx hdy) hN_inv
  have hD_vert : ∀ (T : GridTri N) (k : Fin 3),
      dist (D_pt (triVert T k)) (D_pt (cellBase T)) < ρ / 4 := fun T k ↦ by
    obtain ⟨hx1, hx2, hy1, hy2⟩ := triVert_coord_bounds T k
    apply hD_cell T (pt (triVert T k))
    · exact div_le_div_of_nonneg_right (by exact_mod_cast hx1) hN_pos.le
    · exact div_le_div_of_nonneg_right (by exact_mod_cast hx2) hN_pos.le
    · exact div_le_div_of_nonneg_right (by exact_mod_cast hy1) hN_pos.le
    · exact div_le_div_of_nonneg_right (by exact_mod_cast hy2) hN_pos.le
  have hD_adj : ∀ (T : GridTri N) (k₁ k₂ : Fin 3),
      dist (D_pt (triVert T k₁)) (D_pt (triVert T k₂)) < ρ / 4 := fun T k₁ k₂ ↦ by
    apply hD_osc (pt (triVert T k₁)) (hpt_sq _) (pt (triVert T k₂)) (hpt_sq _)
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hbound : ∀ (a b : ℕ), a ≤ b + 1 → b ≤ a + 1 →
        |(a : ℝ) / (N : ℝ) - (b : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := fun a b h1 h2 ↦ by
      rw [← sub_div, abs_div, abs_of_pos hN_pos]
      apply div_le_div_of_nonneg_right _ hN_pos.le
      rw [abs_le]
      have h1' : (a : ℝ) ≤ (b : ℝ) + 1 := by exact_mod_cast h1
      have h2' : (b : ℝ) ≤ (a : ℝ) + 1 := by exact_mod_cast h2
      exact ⟨by linarith, by linarith⟩
    obtain ⟨hx1l, hx1u, hy1l, hy1u⟩ := triVert_coord_bounds T k₁
    obtain ⟨hx2l, hx2u, hy2l, hy2u⟩ := triVert_coord_bounds T k₂
    have hxy : ((triVert T k₁).1.1 ≤ (triVert T k₂).1.1 + 1 ∧
        (triVert T k₂).1.1 ≤ (triVert T k₁).1.1 + 1) ∧
        ((triVert T k₁).2.1 ≤ (triVert T k₂).2.1 + 1 ∧
        (triVert T k₂).2.1 ≤ (triVert T k₁).2.1 + 1) := by omega
    exact lt_of_le_of_lt
      (max_le (hbound _ _ hxy.1.1 hxy.1.2) (hbound _ _ hxy.2.1 hxy.2.2)) hN_inv
  -- Step 5: Boundary arcs are strictly increasing in `chartCoordS (hpos (c T))`.
  have hγ_arc_mono : ∀ (T : GridTri N) (θ₀ θ₁ : ℝ),
      0 ≤ θ₀ → θ₀ < θ₁ → θ₁ ≤ 1 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        γ ((1 - t) * θ₀ + t * θ₁) ∈ box (c T)) →
      StrictMonoOn (fun t ↦ chartCoordS (hpos (c T)) (hh (c T)).1.1
        (γ ((1 - t) * θ₀ + t * θ₁))) (Set.Icc (0 : ℝ) 1) := by
    intro T θ₀ θ₁ hθ₀ hθlt hθ₁ harc_box
    have hbox_in_c : box (c T) ⊆ Set.range (hpos (c T)) := Set.image_subset_range _ _
    apply strictMonoOn_Icc_of_locally
    intro t ht
    let θ : ℝ := (1 - t) * θ₀ + t * θ₁
    have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    obtain ⟨δ, hδ, hloc⟩ := hγ_pos θ hθ_mem
    have hbox_in_γ : box (c T) ⊆ Set.range (hpos (γ θ)) := by
      intro w hw
      apply (hh (γ θ)).2.2.1
      rw [Metric.mem_ball]
      have hw1 : dist w (c T) < r₀ / 4 := hbox_sub (c T) hw
      have hw2 : dist (γ θ) (c T) < r₀ / 4 := hbox_sub (c T) (harc_box t ht)
      calc dist w (γ θ) ≤ dist w (c T) + dist (c T) (γ θ) := dist_triangle _ _ _
        _ = dist w (c T) + dist (γ θ) (c T) := by rw [dist_comm (c T) (γ θ)]
        _ < r₀ / 4 + r₀ / 4 := add_lt_add hw1 hw2
        _ < r₀ := by linarith
    refine ⟨δ / (θ₁ - θ₀), div_pos hδ (sub_pos.mpr hθlt), ?_⟩
    intro u hu v hv huδ hvδ huv
    let θu : ℝ := (1 - u) * θ₀ + u * θ₁
    let θv : ℝ := (1 - v) * θ₀ + v * θ₁
    have hθu_mem : θu ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
    have hθv_mem : θv ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [hv.1, hv.2], by nlinarith [hv.1, hv.2]⟩
    have hdu : |θu - θ| < δ := by
      have heq : θu - θ = (u - t) * (θ₁ - θ₀) := by ring
      rw [heq, abs_mul, abs_of_pos (sub_pos.mpr hθlt)]
      exact (lt_div_iff₀ (sub_pos.mpr hθlt)).mp huδ
    have hdv : |θv - θ| < δ := by
      have heq : θv - θ = (v - t) * (θ₁ - θ₀) := by ring
      rw [heq, abs_mul, abs_of_pos (sub_pos.mpr hθlt)]
      exact (lt_div_iff₀ (sub_pos.mpr hθlt)).mp hvδ
    have hθ_lt : θu < θv := by nlinarith [huv, hθlt]
    have hlt_γ := (hloc θu hθu_mem θv hθv_mem hdu hdv).2.2 hθ_lt
    exact (chartCoordS_lt_iff_of_convexBox hpos (fun a ↦ (hh a).1) hinc hbox_in_γ
      (harc_box u hu) (harc_box v hv)).mpr hlt_γ
  -- Boundary arc parameterization on `[0, 1]` for every boundary edge `(T, k)`.
  let bdyArc (T : GridTri N) (k : Fin 3) (t : ℝ) : E := gridBdyArc N γ D T k t
  have hball_box : ∀ (T : GridTri N) (u : ℝ × ℝ),
      (T.1.1 : ℝ) / (N : ℝ) ≤ u.1 → u.1 ≤ ((T.1.1 + 1 : ℕ) : ℝ) / (N : ℝ) →
      (T.2.1.1 : ℝ) / (N : ℝ) ≤ u.2 → u.2 ≤ ((T.2.1.1 + 1 : ℕ) : ℝ) / (N : ℝ) →
      D u ∈ box (c T) := fun T u h1 h2 h3 h4 ↦ by
    apply hball_sub (c T)
    rw [Metric.mem_ball]
    have hd1 := hD_cell T u h1 h2 h3 h4
    have hd2 := hz_pt_dist (cellBase T)
    have hle : ρ ≤ ρ_of (c T) := hρ_le (c T) (hz_pt_F (cellBase T))
    calc dist (D u) (c T)
        ≤ dist (D u) (D_pt (cellBase T)) + dist (D_pt (cellBase T)) (c T) :=
          dist_triangle _ _ _
      _ < ρ / 4 + ρ_of (c T) := add_lt_add hd1 hd2
      _ < 2 * ρ_of (c T) := by linarith
  have hbdyArc_spec : ∀ (T : GridTri N) (k : Fin 3), triNeighbor T k = none →
      bdyArc T k 0 = D_pt (triVert T k) ∧
      bdyArc T k 1 = D_pt (triVert T (k + 1)) ∧
      ContinuousOn (bdyArc T k) (Set.Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, bdyArc T k t ∈ box (c T)) ∧
      StrictMonoOn (fun t ↦ chartCoordS (hpos (c T)) (hh (c T)).1.1 (bdyArc T k t))
        (Set.Icc (0 : ℝ) 1) := fun T k hnb ↦
    gridBdyArc_spec hN_pos hγ_cont hD_bot hD_right hD_top hD_left box c
      (fun T' w ↦ chartCoordS (hpos (c T')) (hh (c T')).1.1 w)
      hball_box hγ_arc_mono T k hnb
  -- Step 6: Any two distinct boundary vertices of the same triangle have distinct `chartCoordS`.
  let isBdy (p : GridPt N) : Prop := p.1.1 = 0 ∨ p.1.1 = N ∨ p.2.1 = 0 ∨ p.2.1 = N
  have hbdy_lt : ∀ (T : GridTri N) (k : Fin 3), triNeighbor T k = none →
      chartCoordS (hpos (c T)) (hh (c T)).1.1 (D_pt (triVert T k)) <
        chartCoordS (hpos (c T)) (hh (c T)).1.1 (D_pt (triVert T (k + 1))) := fun T k hnb ↦ by
    obtain ⟨h0, h1, -, -, hmono⟩ := hbdyArc_spec T k hnb
    rw [← h0, ← h1]
    exact hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  have hbdy_distinct : ∀ (T : GridTri N) (k₁ k₂ : Fin 3), k₁ ≠ k₂ →
      isBdy (triVert T k₁) → isBdy (triVert T k₂) →
      chartCoordS (hpos (c T)) (hh (c T)).1.1 (D_pt (triVert T k₁)) ≠
        chartCoordS (hpos (c T)) (hh (c T)).1.1 (D_pt (triVert T k₂)) := by
    have hdiag : ∀ (i : Fin N) (j : Fin N),
        isBdy (⟨i.1, Nat.lt_succ_of_lt i.2⟩, ⟨j.1, Nat.lt_succ_of_lt j.2⟩) →
        isBdy (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) →
        chartCoordS (hpos (z_pt (⟨i.1, Nat.lt_succ_of_lt i.2⟩, ⟨j.1, Nat.lt_succ_of_lt j.2⟩)))
          (hh _).1.1 (D_pt (⟨i.1, Nat.lt_succ_of_lt i.2⟩, ⟨j.1, Nat.lt_succ_of_lt j.2⟩)) ≠
        chartCoordS (hpos (z_pt (⟨i.1, Nat.lt_succ_of_lt i.2⟩, ⟨j.1, Nat.lt_succ_of_lt j.2⟩)))
          (hh _).1.1 (D_pt (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) := by
      rintro ⟨i, hi⟩ ⟨j, hj⟩ hb1 hb2
      simp only [isBdy] at hb1 hb2
      rcases hb1 with hi0 | hiN | hj0 | hjN
      · -- `i = 0`
        have hjN' : j + 1 = N := by omega
        have hlt1 := hbdy_lt (⟨i, hi⟩, ⟨j, hj⟩, true) 1 (by simp [hjN'])
        have hlt2 := hbdy_lt (⟨i, hi⟩, ⟨j, hj⟩, true) 2 (by simp [hi0])
        exact (lt_trans hlt1 hlt2).ne'
      · omega
      · -- `j = 0`
        have hiN' : i + 1 = N := by omega
        have hlt1 := hbdy_lt (⟨i, hi⟩, ⟨j, hj⟩, false) 0 (by simp [hj0])
        have hlt2 := hbdy_lt (⟨i, hi⟩, ⟨j, hj⟩, false) 1 (by simp [hiN'])
        exact (lt_trans hlt1 hlt2).ne
      · omega
    intro T k₁ k₂ hne hb1 hb2
    rcases T with ⟨⟨i, hi⟩, ⟨j, hj⟩, b⟩
    cases b
    · fin_cases k₁ <;> fin_cases k₂
      · exact (hne rfl).elim
      · have hj0 : j = 0 := by simp [isBdy] at hb1 hb2; omega
        exact (hbdy_lt (⟨i, hi⟩, ⟨j, hj⟩, false) 0 (by simp [hj0])).ne
      · exact hdiag ⟨i, hi⟩ ⟨j, hj⟩ hb1 hb2
      · have hj0 : j = 0 := by simp [isBdy] at hb1 hb2; omega
        exact (hbdy_lt (⟨i, hi⟩, ⟨j, hj⟩, false) 0 (by simp [hj0])).ne'
      · exact (hne rfl).elim
      · have hiN : i + 1 = N := by simp [isBdy] at hb1 hb2; omega
        exact (hbdy_lt (⟨i, hi⟩, ⟨j, hj⟩, false) 1 (by simp [hiN])).ne
      · exact (hdiag ⟨i, hi⟩ ⟨j, hj⟩ hb2 hb1).symm
      · have hiN : i + 1 = N := by simp [isBdy] at hb1 hb2; omega
        exact (hbdy_lt (⟨i, hi⟩, ⟨j, hj⟩, false) 1 (by simp [hiN])).ne'
      · exact (hne rfl).elim
    · fin_cases k₁ <;> fin_cases k₂
      · exact (hne rfl).elim
      · exact hdiag ⟨i, hi⟩ ⟨j, hj⟩ hb1 hb2
      · have hi0 : i = 0 := by simp [isBdy] at hb1 hb2; omega
        exact (hbdy_lt (⟨i, hi⟩, ⟨j, hj⟩, true) 2 (by simp [hi0])).ne'
      · exact (hdiag ⟨i, hi⟩ ⟨j, hj⟩ hb2 hb1).symm
      · exact (hne rfl).elim
      · have hjN : j + 1 = N := by simp [isBdy] at hb1 hb2; omega
        exact (hbdy_lt (⟨i, hi⟩, ⟨j, hj⟩, true) 1 (by simp [hjN])).ne
      · have hi0 : i = 0 := by simp [isBdy] at hb1 hb2; omega
        exact (hbdy_lt (⟨i, hi⟩, ⟨j, hj⟩, true) 2 (by simp [hi0])).ne
      · have hjN : j + 1 = N := by simp [isBdy] at hb1 hb2; omega
        exact (hbdy_lt (⟨i, hi⟩, ⟨j, hj⟩, true) 1 (by simp [hjN])).ne'
      · exact (hne rfl).elim
  -- Step 7: Perturb interior vertices within `ball (D_pt p) (ρ / 4)` to separate all triples.
  have hD_c : ∀ (T : GridTri N) (k : Fin 3),
      dist (D_pt (triVert T k)) (c T) < ρ / 4 + r₀ / 8 := by
    intro T k
    calc dist (D_pt (triVert T k)) (c T)
        ≤ dist (D_pt (triVert T k)) (D_pt (cellBase T)) + dist (D_pt (cellBase T)) (c T) :=
          dist_triangle _ _ _
      _ < ρ / 4 + r₀ / 8 :=
          add_lt_add (hD_vert T k) ((hz_pt_dist (cellBase T)).trans (hρ_lt (c T)))
  obtain ⟨x, hx_bdy, hx_dist, hx_sep⟩ := exists_perturbed_grid_vertices hρ_min_pos hρ_small
    hpos hh hinc D_pt c isBdy hD_c hbdy_distinct
  -- Step 8: Define edge curves `γ_edge` (boundary arcs on `∂`, symmetric `segChart` inside).
  let zEdge (p q : GridPt N) : E := z_pt (minPt p q)
  have hzEdge_symm : ∀ p q : GridPt N, zEdge p q = zEdge q p := fun p q ↦
    congrArg z_pt (minPt_symm p q)
  have hx_in_edgeBox : ∀ (T : GridTri N) (k : Fin 3),
      x (triVert T k) ∈ box (zEdge (triVert T k) (triVert T (k + 1))) ∧
      x (triVert T (k + 1)) ∈ box (zEdge (triVert T k) (triVert T (k + 1))) := by
    intro T k
    let p := triVert T k
    let q := triVert T (k + 1)
    let m := minPt p q
    have hmp : dist (D_pt p) (D_pt m) < ρ / 4 := by
      simp only [m, minPt]
      split_ifs
      · simp only [dist_self]; positivity
      · exact hD_adj T k (k + 1)
    have hmq : dist (D_pt q) (D_pt m) < ρ / 4 := by
      simp only [m, minPt]
      split_ifs
      · exact hD_adj T (k + 1) k
      · simp only [dist_self]; positivity
    have hle : ρ ≤ ρ_of (z_pt m) := hρ_le (z_pt m) (hz_pt_F m)
    constructor
    · apply hball_sub (z_pt m)
      rw [Metric.mem_ball]
      calc dist (x p) (z_pt m)
          ≤ dist (x p) (D_pt p) + dist (D_pt p) (z_pt m) := dist_triangle _ _ _
        _ ≤ dist (x p) (D_pt p) + (dist (D_pt p) (D_pt m) + dist (D_pt m) (z_pt m)) := by
              gcongr; exact dist_triangle _ _ _
        _ < ρ / 4 + (ρ / 4 + ρ_of (z_pt m)) := by linarith [hx_dist p, hmp, hz_pt_dist m]
        _ < 2 * ρ_of (z_pt m) := by linarith
    · apply hball_sub (z_pt m)
      rw [Metric.mem_ball]
      calc dist (x q) (z_pt m)
          ≤ dist (x q) (D_pt q) + dist (D_pt q) (z_pt m) := dist_triangle _ _ _
        _ ≤ dist (x q) (D_pt q) + (dist (D_pt q) (D_pt m) + dist (D_pt m) (z_pt m)) := by
              gcongr; exact dist_triangle _ _ _
        _ < ρ / 4 + (ρ / 4 + ρ_of (z_pt m)) := by linarith [hx_dist q, hmq, hz_pt_dist m]
        _ < 2 * ρ_of (z_pt m) := by linarith
  have hedgeBox_sub_c : ∀ (T : GridTri N) (k : Fin 3),
      box (zEdge (triVert T k) (triVert T (k + 1))) ⊆ Set.range (hpos (c T)) := by
    intro T k w hw
    let m := minPt (triVert T k) (triVert T (k + 1))
    have hm_vert : dist (D_pt m) (D_pt (cellBase T)) < ρ / 4 := by
      simp only [m, minPt]
      split_ifs
      · exact hD_vert T k
      · exact hD_vert T (k + 1)
    apply (hh (c T)).2.2.1
    rw [Metric.mem_ball]
    have hw1 : dist w (z_pt m) < r₀ / 4 := hbox_sub (z_pt m) hw
    have hw2 : dist (z_pt m) (D_pt m) < r₀ / 8 := by
      rw [dist_comm]; exact (hz_pt_dist m).trans (hρ_lt (z_pt m))
    have hw3 : dist (D_pt (cellBase T)) (c T) < r₀ / 8 :=
      (hz_pt_dist (cellBase T)).trans (hρ_lt (c T))
    calc dist w (c T)
        ≤ dist w (z_pt m) + dist (z_pt m) (c T) := dist_triangle _ _ _
      _ ≤ dist w (z_pt m) + (dist (z_pt m) (D_pt m) + dist (D_pt m) (c T)) := by
            gcongr; exact dist_triangle _ _ _
      _ ≤ dist w (z_pt m) + (dist (z_pt m) (D_pt m) +
          (dist (D_pt m) (D_pt (cellBase T)) + dist (D_pt (cellBase T)) (c T))) := by
            gcongr; exact dist_triangle _ _ _
      _ < r₀ / 4 + (r₀ / 8 + (ρ / 4 + r₀ / 8)) := by linarith
      _ < r₀ := by linarith
  let γ_edge (T : GridTri N) (k : Fin 3) (t : ℝ) : E :=
    if triNeighbor T k = none then bdyArc T k t
    else segChart (hpos (zEdge (triVert T k) (triVert T (k + 1))))
      (hh _).1.1 (x (triVert T k)) (x (triVert T (k + 1))) t
  have hγ_edge_in : ∀ (T : GridTri N) (k : Fin 3) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      γ_edge T k t ∈ Set.range (hpos (c T)) := fun T k t ht ↦ by
    simp only [γ_edge]
    split_ifs with hnb
    · exact Set.image_subset_range _ _ ((hbdyArc_spec T k hnb).2.2.2.1 t ht)
    · exact hedgeBox_sub_c T k (segChart_mem_box (hh _).1.1
        (hx_in_edgeBox T k).1 (hx_in_edgeBox T k).2 ht)
  have hγ_edge_cont : ∀ (T : GridTri N) (k : Fin 3),
      ContinuousOn (γ_edge T k) (Set.Icc (0 : ℝ) 1) := fun T k ↦ by
    simp only [γ_edge]
    split_ifs with hnb
    · exact (hbdyArc_spec T k hnb).2.2.1
    · exact (continuous_segChart (hh _).1.1 _ _).continuousOn
  have hbdy_vert : ∀ (T : GridTri N) (k : Fin 3), triNeighbor T k = none →
      isBdy (triVert T k) ∧ isBdy (triVert T (k + 1)) := by
    intro T k hnb
    rcases T with ⟨⟨i, hi⟩, ⟨j, hj⟩, b⟩
    rw [triNeighbor_eq_none_iff] at hnb
    rcases hnb with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ <;>
      (dsimp only at h; exact ⟨by simp [isBdy]; omega, by simp [isBdy]; omega⟩)
  have hγ_edge_0 : ∀ (T : GridTri N) (k : Fin 3),
      γ_edge T k 0 = x (triVert T k) := fun T k ↦ by
    simp only [γ_edge]
    split_ifs with hnb
    · rw [(hbdyArc_spec T k hnb).1, hx_bdy _ (hbdy_vert T k hnb).1]
    · exact segChart_zero (hh _).1.1 (Set.image_subset_range _ _ (hx_in_edgeBox T k).1)
  have hγ_edge_1 : ∀ (T : GridTri N) (k : Fin 3),
      γ_edge T k 1 = x (triVert T (k + 1)) := fun T k ↦ by
    simp only [γ_edge]
    split_ifs with hnb
    · rw [(hbdyArc_spec T k hnb).2.1, hx_bdy _ (hbdy_vert T k hnb).2]
    · exact segChart_one (hh _).1.1 (Set.image_subset_range _ _ (hx_in_edgeBox T k).2)
  have hγ_edge_shared : ∀ {T T' : GridTri N} {k k' : Fin 3},
      triNeighbor T k = some (T', k') → ∀ t : ℝ, γ_edge T' k' (1 - t) = γ_edge T k t := by
    intro T T' k k' hnb t
    have hnb' : triNeighbor T' k' = some (T, k) := triNeighbor_symm hnb
    have h1 : triNeighbor T k ≠ none := by rw [hnb]; exact Option.some_ne_none _
    have h2 : triNeighbor T' k' ≠ none := by rw [hnb']; exact Option.some_ne_none _
    obtain ⟨hv0, hv1⟩ := triNeighbor_verts hnb
    simp only [γ_edge, h1, h2, ite_false]
    rw [hv0, hv1]
    have hseg_eq : ∀ {a b : E}, a = b → ∀ (p₁ p₂ : E) (s : ℝ),
        segChart (hpos a) (hh a).1.1 p₁ p₂ s = segChart (hpos b) (hh b).1.1 p₁ p₂ s := by
      rintro a _ rfl _ _ _; rfl
    rw [hseg_eq (hzEdge_symm _ _)]
    exact segChart_rev (hh (zEdge (triVert T k) (triVert T (k + 1)))).1.1
      (x (triVert T k)) (x (triVert T (k + 1))) t
  -- Step 9: Assemble `G : GridFoliation N`.
  let G : GridFoliation N :=
    { val := fun T k t ↦ chartCoordS (hpos (c T)) (hh (c T)).1.1 (γ_edge T k t)
      cont := fun T k ↦ (continuousOn_chartCoordS (hh (c T)).1.1).comp
        (hγ_edge_cont T k) (fun t ht ↦ hγ_edge_in T k t ht)
      strictMono_or_strictAnti := fun T k ↦ by
        simp only [γ_edge]
        split_ifs with hnb
        · exact Or.inl (hbdyArc_spec T k hnb).2.2.2.2
        · have hne : k ≠ k + 1 := by fin_cases k <;> decide
          exact segChart_strictMono_or_strictAnti hpos (fun a ↦ (hh a).1) hinc
            (hedgeBox_sub_c T k) (hx_in_edgeBox T k).1 (hx_in_edgeBox T k).2
            (hx_sep T k (k + 1) hne)
      vert_compat := fun T k ↦ by rw [hγ_edge_1, hγ_edge_0]
      vert_distinct := fun T k₁ k₂ hne ↦ by
        rw [hγ_edge_0, hγ_edge_0]; exact hx_sep T k₁ k₂ hne
      shared_compat := fun T k T' k' hnb ↦ by
        rw [hγ_edge_0, hγ_edge_1, hγ_edge_0, hγ_edge_1]
        obtain ⟨hv0, hv1⟩ := triNeighbor_verts hnb
        rw [hv0, hv1]
        rw [← chartCoordS_lt_iff_of_convexBox hpos (fun a ↦ (hh a).1) hinc
          (hedgeBox_sub_c T k) (hx_in_edgeBox T k).1 (hx_in_edgeBox T k).2]
        have hbox' : box (zEdge (triVert T k) (triVert T (k + 1))) ⊆ Set.range (hpos (c T')) := by
          have h := hedgeBox_sub_c T' k'
          rwa [hv0, hv1, hzEdge_symm] at h
        exact chartCoordS_lt_iff_of_convexBox hpos (fun a ↦ (hh a).1) hinc
          hbox' (hx_in_edgeBox T k).1 (hx_in_edgeBox T k).2
      bdy_inc := fun T k hnb ↦ by
        simp only [γ_edge, hnb, ite_true]
        exact (hbdyArc_spec T k hnb).2.2.2.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
          zero_lt_one }
  -- Step 10: Extract the limit holonomy cycle from `G` and apply trivial local `W^u`-holonomy!
  obtain ⟨L, hL, T, k_in, k_out, t_lim, t_seq, -, hnb, ht_lim, ht_closed, ht_seq,
    ht_ne, ht_tend, hval_seq, hval_lim⟩ := G.exists_limit_holonomy_cycle hN1
  let h_step (i : Fin L) := hpos (c (T i))
  have hh_step : ∀ i : Fin L, IsLocalProductChart 1 u f ε (h_step i) :=
    fun i ↦ (hh (c (T i))).1
  let T_at (i : Fin (L + 1)) : GridTri N :=
    if hi : i.1 < L then T ⟨i.1, hi⟩ else T ⟨0, hL⟩
  let kin_at (i : Fin (L + 1)) : Fin 3 :=
    if hi : i.1 < L then k_in ⟨i.1, hi⟩ else k_in ⟨0, hL⟩
  let q (i : Fin (L + 1)) : E := γ_edge (T_at i) (kin_at i) (t_lim i)
  let p (j : ℕ) (i : Fin (L + 1)) : E := γ_edge (T_at i) (kin_at i) (t_seq j i)
  have hnext_eq : ∀ (i : Fin L) (t : ℝ),
      γ_edge (T_at ⟨i.1 + 1, by omega⟩) (kin_at ⟨i.1 + 1, by omega⟩) t =
        γ_edge (T i) (k_out i) (1 - t) := fun i t ↦ by
    have hnb_i := hnb i
    have hsh := hγ_edge_shared hnb_i (1 - t)
    rw [sub_sub_cancel] at hsh
    by_cases hlt : i.1 + 1 < L
    · have hmod : (i.1 + 1) % L = i.1 + 1 := Nat.mod_eq_of_lt hlt
      have hidx : (⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨i.1 + 1, hlt⟩ := by
        ext; exact hmod
      simp only [T_at, kin_at, hlt, dite_true, ← hidx]
      exact hsh
    · have heqL : i.1 + 1 = L := by omega
      have hmod : (i.1 + 1) % L = 0 := by rw [heqL, Nat.mod_self]
      have hidx : (⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, hL⟩ := by
        ext; exact hmod
      simp only [T_at, kin_at, hlt, dite_false, ← hidx]
      exact hsh
  have hcur_eq : ∀ (i : Fin L) (t : ℝ),
      γ_edge (T_at ⟨i.1, by omega⟩) (kin_at ⟨i.1, by omega⟩) t =
        γ_edge (T i) (k_in i) t := fun i t ↦ by
    simp only [T_at, kin_at, i.2, dite_true]
  have hL0 : (0 : Fin (L + 1)).1 < L := hL
  have hq_closed : q 0 = q ⟨L, Nat.lt_succ_self L⟩ := by
    simp only [q, T_at, kin_at, hL0, Nat.lt_irrefl, dite_true, dite_false]
    change γ_edge (T ⟨0, hL⟩) (k_in ⟨0, hL⟩) (t_lim 0) =
      γ_edge (T ⟨0, hL⟩) (k_in ⟨0, hL⟩) (t_lim ⟨L, Nat.lt_succ_self L⟩)
    rw [ht_closed]
  have hq_in : ∀ i : Fin L,
      q ⟨i.1, by omega⟩ ∈ Set.range (h_step i) ∧
        q ⟨i.1 + 1, by omega⟩ ∈ Set.range (h_step i) := fun i ↦ by
    refine ⟨?_, ?_⟩
    · simp only [q, hcur_eq]; exact hγ_edge_in (T i) (k_in i) _ (ht_lim _)
    · simp only [q, hnext_eq]
      exact hγ_edge_in (T i) (k_out i) _
        ⟨by linarith [(ht_lim ⟨i.1 + 1, by omega⟩).2],
          by linarith [(ht_lim ⟨i.1 + 1, by omega⟩).1]⟩
  have hq_eq : ∀ i : Fin L,
      chartCoordS (h_step i) (hh_step i).1 (q ⟨i.1, by omega⟩) =
        chartCoordS (h_step i) (hh_step i).1 (q ⟨i.1 + 1, by omega⟩) := fun i ↦ by
    simp only [q, hcur_eq, hnext_eq]
    exact hval_lim i
  have hp_in : ∀ j : ℕ, ∀ i : Fin L,
      p j ⟨i.1, by omega⟩ ∈ Set.range (h_step i) ∧
        p j ⟨i.1 + 1, by omega⟩ ∈ Set.range (h_step i) := fun j i ↦ by
    refine ⟨?_, ?_⟩
    · simp only [p, hcur_eq]
      exact hγ_edge_in (T i) (k_in i) _ ⟨(ht_seq j _).1.le, (ht_seq j _).2.le⟩
    · simp only [p, hnext_eq]
      exact hγ_edge_in (T i) (k_out i) _
        ⟨by linarith [(ht_seq j ⟨i.1 + 1, by omega⟩).2],
          by linarith [(ht_seq j ⟨i.1 + 1, by omega⟩).1]⟩
  have hp_eq : ∀ j : ℕ, ∀ i : Fin L,
      chartCoordS (h_step i) (hh_step i).1 (p j ⟨i.1, by omega⟩) =
        chartCoordS (h_step i) (hh_step i).1 (p j ⟨i.1 + 1, by omega⟩) := fun j i ↦ by
    simp only [p, hcur_eq, hnext_eq]
    exact hval_seq j i
  have hp_lim : ∀ i : Fin (L + 1),
      Filter.Tendsto (fun j ↦ p j i) Filter.atTop (nhds (q i)) := fun i ↦ by
    have hcont := hγ_edge_cont (T_at i) (kin_at i) (t_lim i) (ht_lim i)
    exact hcont.tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (ht_tend i)
        (Filter.Eventually.of_forall fun j ↦ ⟨(ht_seq j i).1.le, (ht_seq j i).2.le⟩))
  have hp_ne : ∀ j : ℕ,
      chartCoordS (h_step ⟨0, hL⟩) (hh_step ⟨0, hL⟩).1 (p j 0) ≠
        chartCoordS (h_step ⟨0, hL⟩) (hh_step ⟨0, hL⟩).1
          (p j ⟨L, Nat.lt_succ_self L⟩) := fun j ↦ by
    simp only [p, T_at, kin_at, hL0, Nat.lt_irrefl, dite_true, dite_false]
    change G.val (T ⟨0, hL⟩) (k_in ⟨0, hL⟩) (t_seq j 0) ≠
      G.val (T ⟨0, hL⟩) (k_in ⟨0, hL⟩) (t_seq j ⟨L, Nat.lt_succ_self L⟩)
    have hinj : Set.InjOn (G.val (T ⟨0, hL⟩) (k_in ⟨0, hL⟩)) (Set.Icc (0 : ℝ) 1) := by
      rcases G.strictMono_or_strictAnti (T ⟨0, hL⟩) (k_in ⟨0, hL⟩) with hm | ha
      · exact hm.injOn
      · exact ha.injOn
    exact fun heq ↦ ht_ne j (hinj ⟨(ht_seq j 0).1.le, (ht_seq j 0).2.le⟩
      ⟨(ht_seq j ⟨L, Nat.lt_succ_self L⟩).1.le,
        (ht_seq j ⟨L, Nat.lt_succ_self L⟩).2.le⟩ heq)
  exact not_exists_nontrivial_local_unstable_holonomy hlam hε hr₀ hcon_u hpos hh hL
    h_step hh_step q hq_closed hq_in hq_eq p hp_lim hp_in hp_eq hp_ne

end NoPosTransverseLoop


end Dynamics
