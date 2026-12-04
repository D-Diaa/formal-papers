module

public import PaperLib.Topology.SurfaceMappingClass.SurfaceDiskCover
public import PaperLib.Topology.SurfaceMappingClass.PolygonDisk

import PaperLib.Topology.SurfaceMappingClass.SurfaceChartTools
import TauCeti.Topology.Circle.AddCircle

/-!
# Cell Boundary Polygon Parametrization and Vertex-Link Connectedness

This module supplies the local cell-boundary and vertex-link geometry needed to convert a
closed-surface `SurfaceDiskPatch` into a `MultiPolygonQuotient`:

- `Homeomorph.MappingClassGroup.subset_left_of_isConnected_disjoint_closed`: elementary
  connectedness separation lemma for two closed sets disjoint on a connected set `K`.
- `Homeomorph.MappingClassGroup.exists_cell_polygon_param`: reparametrizes each closed cell
  `C ∈ P.cells` via a homeomorphism `closedBall (0 : ℂ) 1 ≃ₜ C` that sends standard boundary
  arcs `polygonArc k r t` (`2 ≤ k`) onto the canonical edge parametrizations `γ (edgeOf r)` (with
  appropriate orientation `orientOf r : Bool`).
- `Homeomorph.MappingClassGroup.vertex_link_connected`: on a closed surface disk patch
  (`P.carrier = univ`), all cells incident to a vertex `v ∈ P.graph.verts` are connected by
  shared edges containing `v`.
-/

public section

open Function Metric Set Topology

namespace Homeomorph.MappingClassGroup

/-! ### 1. Connectedness and Circle-Lift Helpers -/

/-- If a connected set `K` is covered by closed sets `A` and `B` that are disjoint on `K`, and
`K` meets `A`, then `K ⊆ A`. -/
theorem subset_left_of_isConnected_disjoint_closed {X : Type*} [TopologicalSpace X]
    {K A B : Set X} (hK : IsConnected K) (hA : IsClosed A) (hB : IsClosed B)
    (hcov : K ⊆ A ∪ B) (hdisj : K ∩ A ∩ B = ∅) (hneA : (K ∩ A).Nonempty) :
    K ⊆ A := by
  have hdisj' : K ∩ (A ∩ B) = ∅ := by rwa [← Set.inter_assoc]
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hK.isPreconnected A B hA hB hcov
      hdisj' with h | h
  · exact h
  · exfalso
    obtain ⟨x, hxK, hxA⟩ := hneA
    have hxAB : x ∈ K ∩ (A ∩ B) := ⟨hxK, hxA, h hxK⟩
    rw [hdisj'] at hxAB
    exact hxAB

private lemma polygonCirclePt_eq_iff_sub_int {s₁ s₂ : ℝ} :
    polygonCirclePt s₁ = polygonCirclePt s₂ ↔ ∃ m : ℤ, s₂ - s₁ = m := by
  have hcircle : polygonCirclePt s₁ = polygonCirclePt s₂ ↔
      Circle.exp (2 * Real.pi * s₁) = Circle.exp (2 * Real.pi * s₂) := by
    constructor
    · intro h
      apply Circle.ext
      rw [Circle.coe_exp, Circle.coe_exp, ← polygonCirclePt_val, ← polygonCirclePt_val, h]
    · intro h
      apply Subtype.ext
      rw [polygonCirclePt_val, polygonCirclePt_val, ← Circle.coe_exp, ← Circle.coe_exp, h]
  rw [hcircle]
  have hAC : Circle.exp (2 * Real.pi * s₁) = Circle.exp (2 * Real.pi * s₂) ↔
      (s₁ : AddCircle (1 : ℝ)) = (s₂ : AddCircle (1 : ℝ)) := by
    have h1 : (AddCircle.homeomorphCircle one_ne_zero).symm (Circle.exp (2 * Real.pi * s₁)) =
        (s₁ : AddCircle (1 : ℝ)) := by
      simpa [div_one] using AddCircle.homeomorphCircle_symm_exp one_ne_zero s₁
    have h2 : (AddCircle.homeomorphCircle one_ne_zero).symm (Circle.exp (2 * Real.pi * s₂)) =
        (s₂ : AddCircle (1 : ℝ)) := by
      simpa [div_one] using AddCircle.homeomorphCircle_symm_exp one_ne_zero s₂
    rw [← h1, ← h2]
    exact ((AddCircle.homeomorphCircle one_ne_zero).symm.injective.eq_iff).symm
  rw [hAC, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul, mul_one]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, by linarith⟩, fun ⟨m, hm⟩ ↦ ⟨m, by linarith⟩⟩

private lemma polygonCirclePt_inj_of_abs_sub_lt_one {s₁ s₂ : ℝ} (h : |s₂ - s₁| < 1)
    (heq : polygonCirclePt s₁ = polygonCirclePt s₂) : s₁ = s₂ := by
  obtain ⟨m, hm⟩ := polygonCirclePt_eq_iff_sub_int.mp heq
  rw [hm] at h
  have hm0 : m = 0 := by
    have hlt : |(m : ℝ)| < 1 := h
    have h1 : (-1 : ℝ) < m := (abs_lt.mp hlt).1
    have h2 : (m : ℝ) < 1 := (abs_lt.mp hlt).2
    have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
    have h2' : m < (1 : ℤ) := by exact_mod_cast h2
    omega
  rw [hm0, Int.cast_zero] at hm; linarith

private lemma exists_unit_theta_of_sphere (z : closedBall (0 : ℂ) 1)
    (hz : (z : ℂ) ∈ sphere (0 : ℂ) 1) :
    ∃ θ : ℝ, θ ∈ Ico (0 : ℝ) 1 ∧ polygonCirclePt θ = z := by
  let u : Circle := ⟨(z : ℂ), by
    simpa only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk] using hz⟩
  let a : AddCircle (1 : ℝ) := (AddCircle.homeomorphCircle one_ne_zero).symm u
  let θ : ℝ := (AddCircle.equivIco (1 : ℝ) 0 a).1
  have hθ : θ ∈ Ico (0 : ℝ) 1 := by simpa using (AddCircle.equivIco (1 : ℝ) 0 a).2
  have ha : (θ : AddCircle (1 : ℝ)) = a := AddCircle.coe_equivIco
  have hexp : Circle.exp (2 * Real.pi * θ) = u := by
    have h1 : AddCircle.homeomorphCircle one_ne_zero (θ : AddCircle (1 : ℝ)) =
        Circle.exp (2 * Real.pi * θ) := by
      rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]; simp [div_one]
    rw [← h1, ha]; exact (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply u
  refine ⟨θ, hθ, Subtype.ext ?_⟩
  rw [polygonCirclePt_val, ← Circle.coe_exp, hexp]

/-! ### 2. Single-Cell Boundary Polygon Parametrization -/

/-- Reparametrizes a single closed cell `C ∈ P.cells` via a homeomorphism
`closedBall (0 : ℂ) 1 ≃ₜ C` sending each standard boundary arc `polygonArc k r t` (`2 ≤ k`) onto
a distinct boundary edge `edgeOf r ⊆ C` parametrized by `γ (edgeOf r)` (with orientation
`orientOf r`). -/
theorem exists_cell_polygon_param {S : Type*} [TopologicalSpace S] [T2Space S]
    (P : SurfaceDiskPatch S) (γ : Set S → Icc (0 : ℝ) 1 → S)
    (hγ_cont : ∀ e ∈ P.graph.edges, Continuous (γ e))
    (hγ_inj : ∀ e ∈ P.graph.edges, Injective (γ e))
    (hγ_range : ∀ e ∈ P.graph.edges, range (γ e) = e)
    (hγ_verts : ∀ e ∈ P.graph.edges, e ∩ (P.graph.verts : Set S) =
      {γ e ⟨0, le_rfl, zero_le_one⟩, γ e ⟨1, zero_le_one, le_rfl⟩})
    {C : Set S} (hC : C ∈ P.cells) :
    ∃ (k : ℕ) (_ : 2 ≤ k) (edgeOf : Fin k → Set S) (orientOf : Fin k → Bool)
      (eC : closedBall (0 : ℂ) 1 ≃ₜ C),
      (∀ r : Fin k, edgeOf r ∈ P.graph.edges) ∧
      Injective edgeOf ∧
      (∀ e ∈ P.graph.edges, e ⊆ C ↔ ∃ r : Fin k, edgeOf r = e) ∧
      (∀ (r : Fin k) (t : Icc (0 : ℝ) 1),
        (eC (polygonArc k r t) : S) =
          if orientOf r then γ (edgeOf r) t else γ (edgeOf r) (flipUnit t)) := by
  classical
  obtain ⟨e₀, -, he₀_fr, hfr_loc, hfr_dich, ⟨v₁, hv₁V, v₂, hv₂V, hv12, hv₁fr, hv₂fr⟩, _⟩ :=
    P.cell_disk C hC
  let f : ℝ → S := fun s ↦ (e₀ (polygonCirclePt s) : S)
  have hf_cont : Continuous f := by
    have hpt : Continuous polygonCirclePt := continuous_induced_rng.mpr
      ((continuous_subtype_val.comp
        (Circle.exp.continuous.comp
          ((continuous_const (y := 2 * Real.pi)).mul continuous_id))).congr
        fun s ↦ by
          change (Circle.exp (2 * Real.pi * s) : ℂ) = (polygonCirclePt s : ℂ)
          rw [Circle.coe_exp, polygonCirclePt_val])
    exact continuous_subtype_val.comp (e₀.continuous.comp hpt)
  have hf_per : ∀ s : ℝ, f (s + 1) = f s := fun s ↦ by
    dsimp only [f]; rw [polygonCirclePt_add_one]
  have hf_mem_fr : ∀ s : ℝ, f s ∈ frontier C := fun s ↦ by
    rw [← he₀_fr]
    exact ⟨polygonCirclePt s, by
      rw [mem_ofPred_eq, mem_sphere_zero_iff_norm, polygonCirclePt_val,
        Complex.norm_exp_ofReal_mul_I], rfl⟩
  have hf_inj_short : ∀ {s₁ s₂ : ℝ}, |s₂ - s₁| < 1 → f s₁ = f s₂ → s₁ = s₂ := fun hlt heq ↦
    polygonCirclePt_inj_of_abs_sub_lt_one hlt (e₀.injective (Subtype.ext heq))
  have hf_surj_Ico : ∀ {a : ℝ} {x : S}, x ∈ frontier C →
      ∃ s ∈ Ico a (a + 1), f s = x := fun {a x} hx ↦ by
    rw [← he₀_fr] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨θ, _, hpt⟩ := exists_unit_theta_of_sphere z hz
    let m : ℤ := ⌈a - θ⌉
    let s : ℝ := θ + m
    have hs1 : a ≤ s := by
      have := Int.le_ceil (a - θ); dsimp only [s, m]; linarith
    have hs2 : s < a + 1 := by
      have := Int.ceil_lt_add_one (a - θ); dsimp only [s, m]; linarith
    exact ⟨s, ⟨hs1, hs2⟩, by dsimp only [f]; rw [polygonCirclePt_add_int, hpt]⟩
  have hv_theta : ∀ v ∈ P.graph.verts.filter (· ∈ frontier C),
      ∃ θ : ℝ, θ ∈ Ico (0 : ℝ) 1 ∧ f θ = v := fun v hv ↦ by
    simpa [zero_add] using hf_surj_Ico (a := 0) (Finset.mem_filter.mp hv).2
  let Vfin : Finset S := P.graph.verts.filter (· ∈ frontier C)
  let V_C : Finset ℝ := Vfin.attach.image fun v ↦ (hv_theta v.1 v.2).choose
  have hVC_Ico : ∀ s ∈ V_C, s ∈ Ico (0 : ℝ) 1 := by
    intro s hs
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hs
    exact (hv_theta v.1 v.2).choose_spec.1
  have hVC_iff : ∀ s : ℝ, s ∈ Ico (0 : ℝ) 1 → (s ∈ V_C ↔ f s ∈ (P.graph.verts : Set S)) := by
    intro s hs; constructor
    · intro hmem
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hmem
      rw [(hv_theta v.1 v.2).choose_spec.2]
      exact (Finset.mem_filter.mp v.2).1
    · intro hfv
      have hv : f s ∈ Vfin := Finset.mem_filter.mpr ⟨hfv, hf_mem_fr s⟩
      have hspec := (hv_theta (f s) hv).choose_spec
      have heq : (hv_theta (f s) hv).choose = s :=
        hf_inj_short (abs_lt.mpr ⟨by linarith [hs.1, hspec.1.2], by linarith [hs.2, hspec.1.1]⟩)
          hspec.2
      exact Finset.mem_image.mpr ⟨⟨f s, hv⟩, Finset.mem_attach _ _, heq⟩
  let k : ℕ := V_C.card
  have hk2 : 2 ≤ k := by
    have hv1 : v₁ ∈ Vfin := Finset.mem_filter.mpr ⟨hv₁V, hv₁fr⟩
    have hv2 : v₂ ∈ Vfin := Finset.mem_filter.mpr ⟨hv₂V, hv₂fr⟩
    let s₁ := (hv_theta v₁ hv1).choose
    let s₂ := (hv_theta v₂ hv2).choose
    have hs1 : s₁ ∈ V_C := Finset.mem_image.mpr ⟨⟨v₁, hv1⟩, Finset.mem_attach _ _, rfl⟩
    have hs2 : s₂ ∈ V_C := Finset.mem_image.mpr ⟨⟨v₂, hv2⟩, Finset.mem_attach _ _, rfl⟩
    have hne : s₁ ≠ s₂ := fun h ↦ hv12
      ((hv_theta v₁ hv1).choose_spec.2.symm.trans (congrArg f h |>.trans
        (hv_theta v₂ hv2).choose_spec.2))
    exact Finset.one_lt_card.mpr ⟨s₁, hs1, s₂, hs2, hne⟩
  let θ : Fin k ↪o ℝ := V_C.orderEmbOfFin rfl
  let τ : Fin (k + 1) → ℝ := fun r ↦
    if h : r.1 < k then θ ⟨r.1, h⟩ else θ ⟨0, by omega⟩ + 1
  have hτ_lt : ∀ r : Fin k, τ ⟨r.1, by omega⟩ < τ ⟨r.1 + 1, by omega⟩ := fun r ↦ by
    dsimp only [τ]
    by_cases h1 : r.1 + 1 < k
    · simp only [r.2, h1, ↓reduceDIte]
      exact θ.strictMono (show (⟨r.1, r.2⟩ : Fin k) < ⟨r.1 + 1, h1⟩ from Nat.lt_succ_self _)
    · simp only [r.2, h1, ↓reduceDIte]
      have hmem1 := hVC_Ico _ (Finset.orderEmbOfFin_mem V_C rfl ⟨r.1, r.2⟩)
      have hmem0 := hVC_Ico _ (Finset.orderEmbOfFin_mem V_C rfl ⟨0, by omega⟩)
      linarith [hmem1.2, hmem0.1]
  have hτ_gap_lt1 : ∀ r : Fin k, τ ⟨r.1 + 1, by omega⟩ - τ ⟨r.1, by omega⟩ < 1 := fun r ↦ by
    dsimp only [τ]
    by_cases h1 : r.1 + 1 < k
    · simp only [r.2, h1, ↓reduceDIte]
      have h0 := hVC_Ico _ (Finset.orderEmbOfFin_mem V_C rfl ⟨r.1, r.2⟩)
      have h2 := hVC_Ico _ (Finset.orderEmbOfFin_mem V_C rfl ⟨r.1 + 1, h1⟩)
      linarith [h0.1, h2.2]
    · simp only [r.2, h1, ↓reduceDIte]
      have hpos : (⟨0, by omega⟩ : Fin k) < ⟨r.1, r.2⟩ := by change 0 < r.1; omega
      linarith [θ.strictMono hpos]
  have hτ_mono : Monotone τ := by
    intro a b hab
    have hstep : ∀ d : ℕ, ∀ i : ℕ, (hi : i + d < k + 1) →
        τ ⟨i, by omega⟩ ≤ τ ⟨i + d, hi⟩ := by
      intro d; induction d with
      | zero => intro i _; exact le_rfl
      | succ d ih =>
        intro i hi
        exact (ih i (by omega)).trans (hτ_lt ⟨i + d, by omega⟩).le
    have h := hstep (b.1 - a.1) a.1 (by have := b.2; omega)
    have hb_eq : (⟨a.1 + (b.1 - a.1), by have := b.2; omega⟩ : Fin (k + 1)) = b :=
      Fin.ext (by dsimp only; omega)
    rwa [hb_eq] at h
  have hτ_verts : ∀ r : Fin (k + 1), f (τ r) ∈ (P.graph.verts : Set S) := fun r ↦ by
    dsimp only [τ]; split_ifs with h
    · have hm := Finset.orderEmbOfFin_mem V_C rfl ⟨r.1, h⟩
      exact (hVC_iff _ (hVC_Ico _ hm)).mp hm
    · rw [hf_per]
      have hm := Finset.orderEmbOfFin_mem V_C rfl ⟨0, by omega⟩
      exact (hVC_iff _ (hVC_Ico _ hm)).mp hm
  have hτ_open_nv : ∀ (r : Fin k) {s : ℝ},
      s ∈ Ioo (τ ⟨r.1, by omega⟩) (τ ⟨r.1 + 1, by omega⟩) → f s ∉ (P.graph.verts : Set S) := by
    intro r s hs hfv
    have h0_mem := hVC_Ico _ (Finset.orderEmbOfFin_mem V_C rfl ⟨0, by omega⟩)
    have hlo : τ ⟨0, by omega⟩ < s := lt_of_le_of_lt (hτ_mono (Fin.zero_le _)) hs.1
    have hhi : s < τ ⟨k, by omega⟩ :=
      lt_of_lt_of_le hs.2 (hτ_mono (show (⟨r.1 + 1, by omega⟩ : Fin (k + 1)) ≤ ⟨k, by omega⟩ from
        r.2))
    have hτ0 : τ ⟨0, by omega⟩ = θ ⟨0, by omega⟩ := by simp [τ, show 0 < k by omega]
    have hτk : τ ⟨k, by omega⟩ = θ ⟨0, by omega⟩ + 1 := by simp [τ]
    have hs_pos : 0 ≤ s := by linarith [h0_mem.1, hlo, hτ0]
    by_cases hs1 : s < 1
    · have hsV : s ∈ V_C := (hVC_iff s ⟨hs_pos, hs1⟩).mpr hfv
      have hs_rng : s ∈ range θ := by rwa [Finset.range_orderEmbOfFin V_C rfl]
      obtain ⟨j, rfl⟩ := hs_rng
      have hgt : r.1 < j.1 := by
        by_contra hle; push Not at hle
        have := θ.monotone (show j ≤ ⟨r.1, r.2⟩ from hle)
        have hτr : τ ⟨r.1, by omega⟩ = θ ⟨r.1, r.2⟩ := by simp [τ, r.2]
        linarith [hs.1]
      by_cases h1 : r.1 + 1 < k
      · have := θ.monotone (show (⟨r.1 + 1, h1⟩ : Fin k) ≤ j from hgt)
        have hτr1 : τ ⟨r.1 + 1, by omega⟩ = θ ⟨r.1 + 1, h1⟩ := by simp [τ, h1]
        linarith [hs.2]
      · have := j.2; omega
    · push Not at hs1
      have hs' : s - 1 ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith [h0_mem.2, hhi, hτk]⟩
      have hfv' : f (s - 1) ∈ (P.graph.verts : Set S) := by
        rw [← hf_per, sub_add_cancel]; exact hfv
      have hsV : s - 1 ∈ V_C := (hVC_iff (s - 1) hs').mpr hfv'
      have hs_rng : s - 1 ∈ range θ := by rwa [Finset.range_orderEmbOfFin V_C rfl]
      obtain ⟨j, hj⟩ := hs_rng
      have hle := θ.monotone (show (⟨0, by omega⟩ : Fin k) ≤ j from Nat.zero_le _)
      linarith [hhi, hτk, hj]
  have hIcc_cov : ∀ {s : ℝ}, s ∈ Ico (τ ⟨0, by omega⟩) (τ ⟨k, by omega⟩) →
      ∃ r : Fin k, s ∈ Ico (τ ⟨r.1, by omega⟩) (τ ⟨r.1 + 1, by omega⟩) := by
    have haux : ∀ m : ℕ, (hm : m ≤ k) → ∀ s : ℝ,
        s ∈ Ico (τ ⟨0, by omega⟩) (τ ⟨m, by omega⟩) →
        ∃ r : Fin k, r.1 < m ∧ s ∈ Ico (τ ⟨r.1, by omega⟩) (τ ⟨r.1 + 1, by omega⟩) := by
      intro m; induction m with
      | zero => intro _ s hs; exfalso; linarith [hs.1, hs.2]
      | succ m ih =>
        intro hm s hs
        by_cases hlt : s < τ ⟨m, by omega⟩
        · obtain ⟨r, hr, hsr⟩ := ih (by omega) s ⟨hs.1, hlt⟩
          exact ⟨r, by omega, hsr⟩
        · push Not at hlt
          exact ⟨⟨m, by omega⟩, Nat.lt_succ_self m, ⟨hlt, hs.2⟩⟩
    intro s hs
    obtain ⟨r, -, hsr⟩ := haux k le_rfl s hs
    exact ⟨r, hsr⟩
  let A : Fin k → Set S := fun r ↦ f '' Ioo (τ ⟨r.1, by omega⟩) (τ ⟨r.1 + 1, by omega⟩)
  let B : Fin k → Set S := fun r ↦ f '' Icc (τ ⟨r.1, by omega⟩) (τ ⟨r.1 + 1, by omega⟩)
  have hB_closed : ∀ r : Fin k, IsClosed (B r) := fun r ↦
    (isCompact_Icc.image hf_cont).isClosed
  have hA_disj : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → Disjoint (A r₁) (A r₂) := fun r₁ r₂ hne ↦ by
    rw [disjoint_left]
    rintro _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, heq⟩
    have hlo1 : τ ⟨0, by omega⟩ < s₁ := lt_of_le_of_lt (hτ_mono (Fin.zero_le _)) hs₁.1
    have hhi1 : s₁ < τ ⟨k, by omega⟩ := lt_of_lt_of_le hs₁.2 (hτ_mono r₁.2)
    have hlo2 : τ ⟨0, by omega⟩ < s₂ := lt_of_le_of_lt (hτ_mono (Fin.zero_le _)) hs₂.1
    have hhi2 : s₂ < τ ⟨k, by omega⟩ := lt_of_lt_of_le hs₂.2 (hτ_mono r₂.2)
    have hτ0 : τ ⟨0, by omega⟩ = θ ⟨0, by omega⟩ := by simp [τ, show 0 < k by omega]
    have hτk : τ ⟨k, by omega⟩ = θ ⟨0, by omega⟩ + 1 := by simp [τ]
    have hs_eq : s₁ = s₂ := hf_inj_short (abs_lt.mpr ⟨by linarith, by linarith⟩) heq.symm
    subst hs_eq
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
    · have : τ ⟨r₁.1 + 1, by omega⟩ ≤ τ ⟨r₂.1, by omega⟩ := hτ_mono hlt
      linarith [hs₁.2, hs₂.1]
    · have : τ ⟨r₂.1 + 1, by omega⟩ ≤ τ ⟨r₁.1, by omega⟩ := hτ_mono hgt
      linarith [hs₂.2, hs₁.1]
  have hB_sdiff : ∀ r : Fin k, B r \ (P.graph.verts : Set S) = A r := fun r ↦ by
    ext x; constructor
    · rintro ⟨⟨s, hs, rfl⟩, hnv⟩
      refine ⟨s, ⟨lt_of_le_of_ne hs.1 fun h ↦ hnv (h ▸ hτ_verts _),
        lt_of_le_of_ne hs.2 fun h ↦ hnv (h ▸ hτ_verts _)⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, Ioo_subset_Icc_self hs, rfl⟩, hτ_open_nv r hs⟩
  have hfr_sdiff_cov : frontier C \ (P.graph.verts : Set S) = ⋃ r : Fin k, A r := by
    ext x; constructor
    · rintro ⟨hxfr, hnv⟩
      have hτk : τ ⟨k, by omega⟩ = τ ⟨0, by omega⟩ + 1 := by simp [τ, show 0 < k by omega]
      obtain ⟨s, hs, rfl⟩ := hf_surj_Ico (a := τ ⟨0, by omega⟩) hxfr
      obtain ⟨r, hsr⟩ := hIcc_cov (hτk.symm ▸ hs)
      refine mem_iUnion.mpr ⟨r, s,
        ⟨lt_of_le_of_ne hsr.1 fun h ↦ hnv (h ▸ hτ_verts _), hsr.2⟩, rfl⟩
    · intro hx; obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.mp hx
      exact ⟨hf_mem_fr s, hτ_open_nv r hs⟩
  have hmatch : ∀ r : Fin k, ∃ e ∈ P.graph.edges,
      e ⊆ frontier C ∧ e \ (P.graph.verts : Set S) = A r ∧ e = B r := by
    intro r
    have hAr_conn : IsConnected (A r) :=
      (isConnected_Ioo (hτ_lt r)).image f hf_cont.continuousOn
    obtain ⟨x₀, hx₀A⟩ := hAr_conn.nonempty
    have hx₀_fr : x₀ ∈ frontier C := by rcases hx₀A with ⟨s, _, rfl⟩; exact hf_mem_fr s
    have hx₀_nv : x₀ ∉ (P.graph.verts : Set S) := by
      rcases hx₀A with ⟨s, hs, rfl⟩; exact hτ_open_nv r hs
    obtain ⟨e, he, hx₀e⟩ := mem_iUnion₂.mp (P.graph.locus_def ▸ hfr_loc hx₀_fr)
    have he_fr : e ⊆ frontier C :=
      (hfr_dich e he).resolve_right fun hd ↦ disjoint_left.mp hd ⟨hx₀e, hx₀_nv⟩ hx₀_fr
    have hAr_sub : A r ⊆ e := by
      refine subset_left_of_isConnected_disjoint_closed (B := ⋃ e' ∈ P.graph.edges.erase e, e')
        hAr_conn (P.graph.isClosed_edge he)
        (isClosed_biUnion_finset fun e' he' ↦ P.graph.isClosed_edge (Finset.mem_erase.mp he').2)
        (fun x hxA ↦ ?_) ?_ ⟨x₀, hx₀A, hx₀e⟩
      · rcases hxA with ⟨s, _, rfl⟩
        obtain ⟨e', he', hxe'⟩ := mem_iUnion₂.mp (P.graph.locus_def ▸ hfr_loc (hf_mem_fr s))
        by_cases hEq : e' = e
        · exact Or.inl (hEq ▸ hxe')
        · exact Or.inr (mem_iUnion₂.mpr ⟨e', Finset.mem_erase.mpr ⟨hEq, he'⟩, hxe'⟩)
      · ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        rintro ⟨hxA, hxe⟩ hxrest
        obtain ⟨e', he', hxe'⟩ := mem_iUnion₂.mp hxrest
        obtain ⟨hne, he'G⟩ := Finset.mem_erase.mp he'
        rcases hxA with ⟨s, hs, rfl⟩
        exact hτ_open_nv r hs (P.graph.edge_disj e he e' he'G hne.symm ⟨hxe, hxe'⟩)
    have he_sub_Ar : e \ (P.graph.verts : Set S) ⊆ A r := by
      have hsub_Br : e \ (P.graph.verts : Set S) ⊆ B r := by
        refine subset_left_of_isConnected_disjoint_closed
          (B := ⋃ r' ∈ Finset.univ.erase r, B r')
          (P.graph.isConnected_edge_sdiff_verts he) (hB_closed r)
          (isClosed_biUnion_finset fun r' _ ↦ hB_closed r')
          (fun x hx ↦ ?_) ?_ ⟨x₀, ⟨hx₀e, hx₀_nv⟩, (hB_sdiff r ▸ hx₀A).1⟩
        · have hxU : x ∈ ⋃ r' : Fin k, A r' := hfr_sdiff_cov ▸ ⟨he_fr hx.1, hx.2⟩
          obtain ⟨r', hxr'⟩ := mem_iUnion.mp hxU
          by_cases hEq : r' = r
          · exact Or.inl (hEq ▸ (hB_sdiff r' ▸ hxr').1)
          · exact Or.inr (mem_iUnion₂.mpr ⟨r', Finset.mem_erase.mpr ⟨hEq, Finset.mem_univ r'⟩,
              (hB_sdiff r' ▸ hxr').1⟩)
        · ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
          rintro ⟨⟨_, hnv⟩, hxBr⟩ hxrest
          obtain ⟨r', hr', hxBr'⟩ := mem_iUnion₂.mp hxrest
          obtain ⟨hne, _⟩ := Finset.mem_erase.mp hr'
          exact disjoint_left.mp (hA_disj r r' hne.symm)
            ((hB_sdiff r).subset ⟨hxBr, hnv⟩) ((hB_sdiff r').subset ⟨hxBr', hnv⟩)
      intro x hx; exact hB_sdiff r ▸ ⟨hsub_Br hx, hx.2⟩
    have hsdiff_eq : e \ (P.graph.verts : Set S) = A r :=
      Subset.antisymm he_sub_Ar (fun x hxA ↦ ⟨hAr_sub hxA, by
        rcases hxA with ⟨s, hs, rfl⟩; exact hτ_open_nv r hs⟩)
    have hcl_A : closure (A r) = B r := by
      refine Subset.antisymm ((hB_closed r).closure_subset_iff.mpr fun x hx ↦ by
        rcases hx with ⟨s, hs, rfl⟩; exact ⟨s, Ioo_subset_Icc_self hs, rfl⟩) ?_
      have hcl_Ioo : closure (Ioo (τ ⟨r.1, by omega⟩) (τ ⟨r.1 + 1, by omega⟩)) =
          Icc (τ ⟨r.1, by omega⟩) (τ ⟨r.1 + 1, by omega⟩) := closure_Ioo (hτ_lt r).ne
      dsimp only [A, B]; rw [← hcl_Ioo]; exact image_closure_subset_closure_image hf_cont
    have he_eq_B : e = B r := by rw [← P.graph.closure_edge_sdiff_verts he, hsdiff_eq, hcl_A]
    exact ⟨e, he, he_fr, hsdiff_eq, he_eq_B⟩
  let edgeOf : Fin k → Set S := fun r ↦ (hmatch r).choose
  have hedge_mem : ∀ r : Fin k, edgeOf r ∈ P.graph.edges := fun r ↦ (hmatch r).choose_spec.1
  have hedge_fr : ∀ r : Fin k, edgeOf r ⊆ frontier C := fun r ↦ (hmatch r).choose_spec.2.1
  have hedge_sdiff : ∀ r : Fin k, edgeOf r \ (P.graph.verts : Set S) = A r := fun r ↦
    (hmatch r).choose_spec.2.2.1
  have hedge_eq_B : ∀ r : Fin k, edgeOf r = B r := fun r ↦ (hmatch r).choose_spec.2.2.2
  have hedge_inj : Injective edgeOf := fun r₁ r₂ hEq ↦ by
    by_contra hne
    obtain ⟨x, hx⟩ := P.graph.edge_sdiff_verts_nonempty (hedge_mem r₁)
    have h1 : x ∈ A r₁ := hedge_sdiff r₁ ▸ hx
    have h2 : x ∈ A r₂ := hedge_sdiff r₂ ▸ (hEq ▸ hx)
    exact disjoint_left.mp (hA_disj r₁ r₂ hne) h1 h2
  have hedge_iff : ∀ e ∈ P.graph.edges, e ⊆ C ↔ ∃ r : Fin k, edgeOf r = e := fun e he ↦ by
    constructor
    · intro heC
      have he_fr : e ⊆ frontier C := P.edge_subset_frontier_of_subset_cell he hC heC
      obtain ⟨x, hxe, hnv⟩ := P.graph.edge_sdiff_verts_nonempty he
      have hxU : x ∈ ⋃ r : Fin k, A r := hfr_sdiff_cov ▸ ⟨he_fr hxe, hnv⟩
      obtain ⟨r, hxr⟩ := mem_iUnion.mp hxU
      refine ⟨r, ?_⟩
      by_contra hne
      have hxr' : x ∈ edgeOf r := (hedge_sdiff r ▸ hxr).1
      exact hnv (P.graph.edge_disj (edgeOf r) (hedge_mem r) e he hne ⟨hxr', hxe⟩)
    · rintro ⟨r, rfl⟩
      exact (hedge_fr r).trans (P.isClosed_cell hC).frontier_subset
  let z0 : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let z1 : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let orientOf : Fin k → Bool := fun r ↦ decide (f (τ ⟨r.1, by omega⟩) = γ (edgeOf r) z0)
  have hends : ∀ r : Fin k,
      (if orientOf r then γ (edgeOf r) z0 else γ (edgeOf r) (flipUnit z0)) =
        f (τ ⟨r.1, by omega⟩) ∧
      (if orientOf r then γ (edgeOf r) z1 else γ (edgeOf r) (flipUnit z1)) =
        f (τ ⟨r.1 + 1, by omega⟩) := fun r ↦ by
    have hmem0 : f (τ ⟨r.1, by omega⟩) ∈ ({γ (edgeOf r) z0, γ (edgeOf r) z1} : Set S) := by
      rw [← hγ_verts (edgeOf r) (hedge_mem r), hedge_eq_B r]
      exact ⟨⟨τ ⟨r.1, by omega⟩, ⟨le_rfl, (hτ_lt r).le⟩, rfl⟩, hτ_verts _⟩
    have hmem1 : f (τ ⟨r.1 + 1, by omega⟩) ∈ ({γ (edgeOf r) z0, γ (edgeOf r) z1} : Set S) := by
      rw [← hγ_verts (edgeOf r) (hedge_mem r), hedge_eq_B r]
      exact ⟨⟨τ ⟨r.1 + 1, by omega⟩, ⟨(hτ_lt r).le, le_rfl⟩, rfl⟩, hτ_verts _⟩
    have hne : f (τ ⟨r.1, by omega⟩) ≠ f (τ ⟨r.1 + 1, by omega⟩) := fun h ↦
      (hτ_lt r).ne (hf_inj_short (by
        rw [abs_of_pos (sub_pos.mpr (hτ_lt r))]; exact hτ_gap_lt1 r) h)
    have hf0 : flipUnit z0 = z1 := Subtype.ext (by rw [flipUnit_val]; simp [z0, z1])
    have hf1 : flipUnit z1 = z0 := Subtype.ext (by rw [flipUnit_val]; simp [z0, z1])
    simp only [mem_insert_iff, mem_singleton_iff] at hmem0 hmem1
    by_cases h0 : f (τ ⟨r.1, by omega⟩) = γ (edgeOf r) z0
    · simp only [orientOf, h0, decide_true, ↓reduceIte]
      refine ⟨trivial, ?_⟩
      rcases hmem1 with h | h
      · exact (hne (h0.trans h.symm)).elim
      · exact h.symm
    · simp only [orientOf, h0, decide_false, Bool.false_eq_true, ↓reduceIte, hf0, hf1]
      have h0' : f (τ ⟨r.1, by omega⟩) = γ (edgeOf r) z1 := hmem0.resolve_left h0
      refine ⟨h0'.symm, ?_⟩
      rcases hmem1 with h | h
      · exact h.symm
      · exact (hne (h0'.trans h.symm)).elim
  let sideParam : Fin k → Icc (0 : ℝ) 1 → C := fun r t ↦
    ⟨if orientOf r then γ (edgeOf r) t else γ (edgeOf r) (flipUnit t), by
      have hsub : edgeOf r ⊆ C := (hedge_fr r).trans (P.isClosed_cell hC).frontier_subset
      have hrng := hγ_range (edgeOf r) (hedge_mem r)
      split_ifs <;> exact hsub (hrng.subset (mem_range_self _))⟩
  have hside_cont : ∀ r : Fin k, Continuous (sideParam r) := fun r ↦ by
    refine Continuous.subtype_mk ?_ _
    by_cases ho : orientOf r
    · simp only [ho, ↓reduceIte]; exact hγ_cont (edgeOf r) (hedge_mem r)
    · simp only [ho, Bool.false_eq_true, ↓reduceIte]
      have hflip : Continuous flipUnit := continuous_induced_rng.mpr
        ((continuous_const.sub continuous_subtype_val).congr fun t ↦ (flipUnit_val t).symm)
      exact (hγ_cont (edgeOf r) (hedge_mem r)).comp hflip
  have hside_inj : ∀ r : Fin k, Injective (sideParam r) := fun r t₁ t₂ h ↦ by
    have hv := congrArg Subtype.val h
    dsimp only [sideParam] at hv
    by_cases ho : orientOf r
    · simp only [ho, ↓reduceIte] at hv; exact hγ_inj (edgeOf r) (hedge_mem r) hv
    · simp only [ho, Bool.false_eq_true, ↓reduceIte] at hv
      have := hγ_inj (edgeOf r) (hedge_mem r) hv
      rw [← flipUnit_flipUnit t₁, ← flipUnit_flipUnit t₂, this]
  have hside_0 : ∀ r : Fin k, (sideParam r z0 : S) = f (τ ⟨r.1, by omega⟩) := fun r ↦ (hends r).1
  have hside_1 : ∀ r : Fin k, (sideParam r z1 : S) = f (τ ⟨r.1 + 1, by omega⟩) := fun r ↦
    (hends r).2
  let pieceFun : ℝ → C := fun x ↦
    if hx : x ≤ 0 then sideParam ⟨0, by omega⟩ z0
    else if h : ⌊x⌋₊ < k then
      sideParam ⟨⌊x⌋₊, h⟩ ⟨x - (⌊x⌋₊ : ℝ),
        sub_nonneg.mpr (Nat.floor_le (by linarith)),
        (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one x)).le⟩
    else sideParam ⟨k - 1, by omega⟩ z1
  have hpiece_eq : ∀ (r : Fin k) (t : Icc (0 : ℝ) 1),
      pieceFun ((r.1 : ℝ) + t.1) = sideParam r t := fun r t ↦ by
    dsimp only [pieceFun]
    by_cases hx0 : (r.1 : ℝ) + t.1 ≤ 0
    · have hr0 : r.1 = 0 := by
        have : (r.1 : ℝ) = 0 := le_antisymm (by linarith [t.2.1]) (Nat.cast_nonneg _)
        exact_mod_cast this
      have ht0 : t = z0 := Subtype.ext (by
        have hr0' : (r.1 : ℝ) = 0 := by exact_mod_cast hr0
        linarith [t.2.1])
      simp only [hx0, ↓reduceDIte]
      have hr_eq : (⟨0, by omega⟩ : Fin k) = r := Fin.ext hr0.symm
      rw [hr_eq, ht0]
    · simp only [hx0, ↓reduceDIte]
      by_cases ht1 : t.1 = 1
      · have hfl : ⌊(r.1 : ℝ) + t.1⌋₊ = r.1 + 1 := by
          rw [ht1]; exact_mod_cast Nat.floor_natCast (r.1 + 1)
        by_cases h1 : r.1 + 1 < k
        · have hfl_lt : ⌊(r.1 : ℝ) + t.1⌋₊ < k := by omega
          simp only [hfl_lt, ↓reduceDIte]
          apply Subtype.ext
          have hsub0 : (⟨(r.1 : ℝ) + t.1 - (⌊(r.1 : ℝ) + t.1⌋₊ : ℝ),
              sub_nonneg.mpr (Nat.floor_le (by linarith)),
              (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)).le⟩ : Icc (0 : ℝ) 1) = z0 :=
            Subtype.ext (by dsimp only [z0]; rw [hfl, ht1]; push_cast; ring)
          have hr1 : (⟨⌊(r.1 : ℝ) + t.1⌋₊, hfl_lt⟩ : Fin k) = ⟨r.1 + 1, h1⟩ := Fin.ext hfl
          rw [hr1, hsub0, hside_0, show t = z1 from Subtype.ext ht1, hside_1]
        · have hfl_ge : ¬ ⌊(r.1 : ℝ) + t.1⌋₊ < k := by omega
          simp only [hfl_ge, ↓reduceDIte]
          have hr_last : (⟨k - 1, by omega⟩ : Fin k) = r :=
            Fin.ext (by dsimp only; have := r.2; omega)
          rw [hr_last, show t = z1 from Subtype.ext ht1]
      · have ht_lt1 : t.1 < 1 := lt_of_le_of_ne t.2.2 ht1
        have hfl : ⌊(r.1 : ℝ) + t.1⌋₊ = r.1 :=
          Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) t.2.1) |>.mpr
            ⟨by linarith [t.2.1], by linarith⟩
        have hfl_lt : ⌊(r.1 : ℝ) + t.1⌋₊ < k := by have := r.2; omega
        simp only [hfl_lt, ↓reduceDIte]
        have hr_eq : (⟨⌊(r.1 : ℝ) + t.1⌋₊, hfl_lt⟩ : Fin k) = r := Fin.ext hfl
        have ht_eq : (⟨(r.1 : ℝ) + t.1 - (⌊(r.1 : ℝ) + t.1⌋₊ : ℝ),
            sub_nonneg.mpr (Nat.floor_le (by linarith)),
            (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)).le⟩ : Icc (0 : ℝ) 1) = t :=
          Subtype.ext (by dsimp only; rw [hfl]; ring)
        rw [hr_eq, ht_eq]
  have hpiece_cont : ContinuousOn pieceFun (Icc (0 : ℝ) (k : ℝ)) := by
    have hstep : ∀ r : Fin k, ContinuousOn pieceFun (Icc (r.1 : ℝ) ((r.1 : ℝ) + 1)) := fun r ↦ by
      let g : Icc (r.1 : ℝ) ((r.1 : ℝ) + 1) → Icc (0 : ℝ) 1 := fun x ↦
        ⟨x.1 - (r.1 : ℝ), sub_nonneg.mpr x.2.1, by linarith [x.2.2]⟩
      have hg : Continuous g :=
        Continuous.subtype_mk (continuous_subtype_val.sub continuous_const) _
      rw [continuousOn_iff_continuous_domRestrict]
      exact ((hside_cont r).comp hg).congr fun x ↦ by
        change sideParam r (g x) = pieceFun x.1
        have := hpiece_eq r (g x); simpa [g] using this.symm
    have hcov : ∀ m : ℕ, m ≤ k → ContinuousOn pieceFun (Icc (0 : ℝ) (m : ℝ)) := by
      intro m hm; induction m with
      | zero => simp only [Nat.cast_zero, Icc_self]; exact continuousOn_singleton _ _
      | succ m ih =>
        have h1 := ih (by omega)
        have h2 := hstep ⟨m, hm⟩
        have hunion : Icc (0 : ℝ) ((m + 1 : ℕ) : ℝ) =
            Icc (0 : ℝ) (m : ℝ) ∪ Icc (m : ℝ) ((m : ℝ) + 1) := by
          ext x; simp only [mem_Icc, mem_union, Nat.cast_add, Nat.cast_one]
          exact ⟨fun ⟨h0, hle⟩ ↦ (le_total x (m : ℝ)).imp (fun h ↦ ⟨h0, h⟩) (fun h ↦ ⟨h, hle⟩),
            fun h ↦ h.elim (fun ⟨h0, hx⟩ ↦ ⟨h0, hx.trans (by linarith)⟩)
              (fun ⟨hx, hle⟩ ↦ ⟨(Nat.cast_nonneg m).trans hx, hle⟩)⟩
        rw [hunion]; exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    exact hcov k le_rfl
  have hpiece_per : pieceFun (0 + (k : ℝ)) = pieceFun 0 := by
    rw [zero_add]
    have h1 := hpiece_eq ⟨k - 1, by omega⟩ z1
    have h2 := hpiece_eq ⟨0, by omega⟩ z0
    have hadd : ((k - 1 : ℕ) : ℝ) + z1.1 = (k : ℝ) := by
      have : (k - 1 : ℕ) + 1 = k := by omega
      dsimp only [z1]; exact_mod_cast this
    rw [hadd] at h1
    have hzero : ((0 : ℕ) : ℝ) + z0.1 = 0 := by simp [z0]
    rw [hzero] at h2
    rw [h1, h2]; apply Subtype.ext; rw [hside_1, hside_0]
    have hτk : τ ⟨k - 1 + 1, by omega⟩ = τ ⟨0, by omega⟩ + 1 := by
      have hk_eq : k - 1 + 1 = k := by omega
      simp [τ, hk_eq, show 0 < k by omega]
    rw [hτk, hf_per]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have : Fact ((0 : ℝ) < (k : ℝ)) := ⟨hk_pos⟩
  let β_add : AddCircle (k : ℝ) → C := AddCircle.liftIco (k : ℝ) 0 pieceFun
  have hβ_cont : Continuous β_add :=
    AddCircle.liftIco_continuous hpiece_per.symm (by simpa [zero_add] using hpiece_cont)
  let β : Circle → C := β_add ∘ (AddCircle.homeomorphCircle hk_pos.ne').symm
  have hβ_arc : ∀ (r : Fin k) (t : Icc (0 : ℝ) 1),
      β (AddCircle.homeomorphCircle hk_pos.ne' (((r.1 : ℝ) + t.1 : ℝ) : AddCircle (k : ℝ))) =
        sideParam r t := fun r t ↦ by
    dsimp only [β, β_add, Function.comp_apply]
    rw [Homeomorph.symm_apply_apply]
    by_cases hlast : (r.1 : ℝ) + t.1 = (k : ℝ)
    · have h0mem : (0 : ℝ) ∈ Ico (0 : ℝ) (0 + (k : ℝ)) := by simp [hk_pos]
      rw [hlast, AddCircle.coe_period,
        show (0 : AddCircle (k : ℝ)) = ((0 : ℝ) : AddCircle (k : ℝ)) from rfl,
        AddCircle.liftIco_coe_apply h0mem, ← hpiece_per, zero_add, ← hlast, hpiece_eq]
    · have hmem : (r.1 : ℝ) + t.1 ∈ Ico (0 : ℝ) (0 + (k : ℝ)) := by
        rw [zero_add]; refine ⟨add_nonneg (Nat.cast_nonneg _) t.2.1, lt_of_le_of_ne ?_ hlast⟩
        have : (r.1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast r.2
        linarith [t.2.2]
      rw [AddCircle.liftIco_coe_apply hmem, hpiece_eq]
  have hβ_mem_fr : ∀ u : Circle, (β u : S) ∈ frontier C := fun u ↦ by
    set a := (AddCircle.homeomorphCircle hk_pos.ne').symm u
    set x : ℝ := (AddCircle.equivIco (k : ℝ) 0 a).1
    have hx : x ∈ Ico (0 : ℝ) (0 + (k : ℝ)) := (AddCircle.equivIco (k : ℝ) 0 a).2
    have ha : (x : AddCircle (k : ℝ)) = a := AddCircle.coe_equivIco
    have hfl : ⌊x⌋₊ < k := by
      have : (⌊x⌋₊ : ℝ) < (k : ℝ) := lt_of_le_of_lt (Nat.floor_le hx.1) (by simpa using hx.2)
      exact_mod_cast this
    let r : Fin k := ⟨⌊x⌋₊, hfl⟩
    let t : Icc (0 : ℝ) 1 := ⟨x - (r.1 : ℝ), sub_nonneg.mpr (Nat.floor_le hx.1),
      (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one x)).le⟩
    have hval : β u = sideParam r t := by
      have hu : u = AddCircle.homeomorphCircle hk_pos.ne'
          (((r.1 : ℝ) + t.1 : ℝ) : AddCircle (k : ℝ)) := by
        rw [show (r.1 : ℝ) + t.1 = x by simp [t], ha]
        exact ((AddCircle.homeomorphCircle _).apply_symm_apply u).symm
      rw [hu, hβ_arc]
    rw [hval]
    have hmem : (sideParam r t : S) ∈ edgeOf r := by
      have hrng := hγ_range (edgeOf r) (hedge_mem r)
      dsimp only [sideParam]; split_ifs <;> exact hrng.subset (mem_range_self _)
    exact hedge_fr r hmem
  let ψFun : Circle → Circle := fun u ↦
    ⟨(e₀.symm (β u) : ℂ), by
      have hmem : (β u : S) ∈ frontier C := hβ_mem_fr u
      rw [← he₀_fr] at hmem
      obtain ⟨z, hz, hzeq⟩ := hmem
      have hz' : e₀.symm (β u) = z := e₀.symm_apply_eq.mpr (Subtype.ext hzeq.symm)
      rw [hz']
      have hz_sp : (z : ℂ) ∈ sphere (0 : ℂ) 1 := hz
      simpa only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk] using hz_sp⟩
  have hψ_cont : Continuous ψFun := Continuous.subtype_mk
    (continuous_subtype_val.comp (e₀.symm.continuous.comp
      (hβ_cont.comp (AddCircle.homeomorphCircle hk_pos.ne').symm.continuous))) _
  have hβ_inj : Injective β := by
    intro u₁ u₂ hu
    apply (AddCircle.homeomorphCircle hk_pos.ne').symm.injective
    set a₁ := (AddCircle.homeomorphCircle hk_pos.ne').symm u₁
    set a₂ := (AddCircle.homeomorphCircle hk_pos.ne').symm u₂
    set x₁ : ℝ := (AddCircle.equivIco (k : ℝ) 0 a₁).1
    set x₂ : ℝ := (AddCircle.equivIco (k : ℝ) 0 a₂).1
    have hx₁ : x₁ ∈ Ico (0 : ℝ) (0 + (k : ℝ)) := (AddCircle.equivIco (k : ℝ) 0 a₁).2
    have hx₂ : x₂ ∈ Ico (0 : ℝ) (0 + (k : ℝ)) := (AddCircle.equivIco (k : ℝ) 0 a₂).2
    have ha₁ : (x₁ : AddCircle (k : ℝ)) = a₁ := AddCircle.coe_equivIco
    have ha₂ : (x₂ : AddCircle (k : ℝ)) = a₂ := AddCircle.coe_equivIco
    have hfl₁ : ⌊x₁⌋₊ < k := by
      have : (⌊x₁⌋₊ : ℝ) < (k : ℝ) := lt_of_le_of_lt (Nat.floor_le hx₁.1) (by simpa using hx₁.2)
      exact_mod_cast this
    have hfl₂ : ⌊x₂⌋₊ < k := by
      have : (⌊x₂⌋₊ : ℝ) < (k : ℝ) := lt_of_le_of_lt (Nat.floor_le hx₂.1) (by simpa using hx₂.2)
      exact_mod_cast this
    let r₁ : Fin k := ⟨⌊x₁⌋₊, hfl₁⟩
    let r₂ : Fin k := ⟨⌊x₂⌋₊, hfl₂⟩
    let t₁ : Icc (0 : ℝ) 1 := ⟨x₁ - (r₁.1 : ℝ), sub_nonneg.mpr (Nat.floor_le hx₁.1),
      (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one x₁)).le⟩
    let t₂ : Icc (0 : ℝ) 1 := ⟨x₂ - (r₂.1 : ℝ), sub_nonneg.mpr (Nat.floor_le hx₂.1),
      (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one x₂)).le⟩
    have ht₁_lt1 : t₁.1 < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one x₁)
    have ht₂_lt1 : t₂.1 < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one x₂)
    have hval1 : β u₁ = sideParam r₁ t₁ := by
      change β_add a₁ = _; dsimp only [β_add]
      rw [← ha₁, AddCircle.liftIco_coe_apply hx₁, ← hpiece_eq r₁ t₁]; congr 1; simp [t₁]
    have hval2 : β u₂ = sideParam r₂ t₂ := by
      change β_add a₂ = _; dsimp only [β_add]
      rw [← ha₂, AddCircle.liftIco_coe_apply hx₂, ← hpiece_eq r₂ t₂]; congr 1; simp [t₂]
    rw [hval1, hval2] at hu
    have hside_mem_A : ∀ (r : Fin k) (t : Icc (0 : ℝ) 1), 0 < t.1 → t.1 < 1 →
        (sideParam r t : S) ∈ A r := fun r t ht0 ht1 ↦ by
      have hmem_e : (sideParam r t : S) ∈ edgeOf r := by
        have hrng := hγ_range (edgeOf r) (hedge_mem r)
        dsimp only [sideParam]; split_ifs <;> exact hrng.subset (mem_range_self _)
      rw [← hedge_sdiff r]
      refine ⟨hmem_e, fun hV ↦ ?_⟩
      have hmem : (sideParam r t : S) ∈ ({γ (edgeOf r) z0, γ (edgeOf r) z1} : Set S) := by
        rw [← hγ_verts (edgeOf r) (hedge_mem r)]; exact ⟨hmem_e, hV⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hmem
      dsimp only [sideParam] at hmem
      by_cases ho : orientOf r
      · simp only [ho, ↓reduceIte] at hmem
        rcases hmem with h | h
        · have := congrArg Subtype.val (hγ_inj (edgeOf r) (hedge_mem r) h)
          dsimp only [z0] at this; linarith
        · have := congrArg Subtype.val (hγ_inj (edgeOf r) (hedge_mem r) h)
          dsimp only [z1] at this; linarith
      · simp only [ho, Bool.false_eq_true, ↓reduceIte] at hmem
        rcases hmem with h | h
        · have := congrArg Subtype.val (hγ_inj (edgeOf r) (hedge_mem r) h)
          rw [flipUnit_val] at this; dsimp only [z0] at this; linarith
        · have := congrArg Subtype.val (hγ_inj (edgeOf r) (hedge_mem r) h)
          rw [flipUnit_val] at this; dsimp only [z1] at this; linarith
    have hr_eq : r₁ = r₂ := by
      by_cases ht10 : t₁.1 = 0
      · have h1 : (sideParam r₁ t₁ : S) = f (τ ⟨r₁.1, by omega⟩) := by
          rw [show t₁ = z0 from Subtype.ext ht10, hside_0]
        by_cases ht20 : t₂.1 = 0
        · have h2 : (sideParam r₂ t₂ : S) = f (τ ⟨r₂.1, by omega⟩) := by
            rw [show t₂ = z0 from Subtype.ext ht20, hside_0]
          have hfeq : f (τ ⟨r₁.1, by omega⟩) = f (τ ⟨r₂.1, by omega⟩) :=
            h1.symm.trans ((congrArg Subtype.val hu).trans h2)
          have hm1 := hVC_Ico _ (Finset.orderEmbOfFin_mem V_C rfl r₁)
          have hm2 := hVC_Ico _ (Finset.orderEmbOfFin_mem V_C rfl r₂)
          have hτ1 : τ ⟨r₁.1, by omega⟩ = θ r₁ := by simp [τ, r₁.2]
          have hτ2 : τ ⟨r₂.1, by omega⟩ = θ r₂ := by simp [τ, r₂.2]
          have hθeq : θ r₁ = θ r₂ := hf_inj_short
            (abs_lt.mpr ⟨by linarith [hm1.2, hm2.1], by linarith [hm1.1, hm2.2]⟩)
            (by rwa [← hτ1, ← hτ2])
          exact θ.injective hθeq
        · exfalso
          have hA2 := hside_mem_A r₂ t₂ (lt_of_le_of_ne t₂.2.1 (Ne.symm ht20)) ht₂_lt1
          rcases hA2 with ⟨s, hs, hseq⟩
          exact hτ_open_nv r₂ hs (hseq.symm ▸ (congrArg Subtype.val hu).symm ▸ h1 ▸ hτ_verts _)
      · by_cases ht20 : t₂.1 = 0
        · exfalso
          have h2 : (sideParam r₂ t₂ : S) = f (τ ⟨r₂.1, by omega⟩) := by
            rw [show t₂ = z0 from Subtype.ext ht20, hside_0]
          have hA1 := hside_mem_A r₁ t₁ (lt_of_le_of_ne t₁.2.1 (Ne.symm ht10)) ht₁_lt1
          rcases hA1 with ⟨s, hs, hseq⟩
          exact hτ_open_nv r₁ hs (hseq.symm ▸ (congrArg Subtype.val hu) ▸ h2 ▸ hτ_verts _)
        · by_contra hne
          have hA1 := hside_mem_A r₁ t₁ (lt_of_le_of_ne t₁.2.1 (Ne.symm ht10)) ht₁_lt1
          have hA2 := hside_mem_A r₂ t₂ (lt_of_le_of_ne t₂.2.1 (Ne.symm ht20)) ht₂_lt1
          exact disjoint_left.mp (hA_disj r₁ r₂ hne) hA1 (congrArg Subtype.val hu ▸ hA2)
    rw [hr_eq] at hu
    have ht_eq : t₁ = t₂ := hside_inj r₂ hu
    have hr_val : r₁.1 = r₂.1 := congrArg Fin.val hr_eq
    have hx_eq : x₁ = x₂ := by
      have := congrArg Subtype.val ht_eq; dsimp only [t₁, t₂] at this
      rw [hr_val] at this; linarith
    rw [← ha₁, ← ha₂, hx_eq]
  have hψ_inj : Injective ψFun := fun u₁ u₂ h ↦
    hβ_inj (e₀.symm.injective (Subtype.ext (congrArg (fun c : Circle ↦ (c : ℂ)) h)))
  have hψ_surj : Surjective ψFun := fun w ↦ by
    let z : closedBall (0 : ℂ) 1 := ⟨(w : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe w).le⟩
    have hxfr : (e₀ z : S) ∈ frontier C := by
      rw [← he₀_fr]
      exact ⟨z, mem_sphere_zero_iff_norm.mpr (Circle.norm_coe w), rfl⟩
    have hτk : τ ⟨k, by omega⟩ = τ ⟨0, by omega⟩ + 1 := by simp [τ, show 0 < k by omega]
    obtain ⟨s, hs, hfs⟩ := hf_surj_Ico (a := τ ⟨0, by omega⟩) hxfr
    obtain ⟨r, hsr⟩ := hIcc_cov (hτk.symm ▸ hs)
    have hmem_er : (e₀ z : S) ∈ edgeOf r := by
      rw [hedge_eq_B r]; exact ⟨s, ⟨hsr.1, hsr.2.le⟩, hfs⟩
    rw [← hγ_range (edgeOf r) (hedge_mem r)] at hmem_er
    obtain ⟨t₀, ht₀⟩ := hmem_er
    let t : Icc (0 : ℝ) 1 := if orientOf r then t₀ else flipUnit t₀
    have hside_eq : sideParam r t = e₀ z := by
      apply Subtype.ext; dsimp only [sideParam, t]
      cases ho : orientOf r <;> simp [ht₀]
    let u : Circle := AddCircle.homeomorphCircle hk_pos.ne'
      (((r.1 : ℝ) + t.1 : ℝ) : AddCircle (k : ℝ))
    refine ⟨u, Circle.ext ?_⟩
    dsimp only [ψFun]; rw [hβ_arc, hside_eq, e₀.symm_apply_apply]
  let ψ : Circle ≃ₜ Circle := hψ_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψFun
    ⟨hψ_inj, hψ_surj⟩)
  let eC : closedBall (0 : ℂ) 1 ≃ₜ C := (diskHomeomorphOfCircleHomeomorph ψ).trans e₀
  refine ⟨k, hk2, edgeOf, orientOf, eC, hedge_mem, hedge_inj, hedge_iff, fun r t ↦ ?_⟩
  let u : Circle := AddCircle.homeomorphCircle hk_pos.ne'
    (((r.1 : ℝ) + t.1 : ℝ) : AddCircle (k : ℝ))
  have hu_coe : (u : ℂ) = (polygonArc k r t : ℂ) := by
    rw [polygonArc_val]; dsimp only [u]
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, Circle.coe_exp]
    congr 1; push_cast; ring
  have harc_eq : polygonArc k r t =
      ⟨(u : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩ := Subtype.ext hu_coe.symm
  rw [harc_eq]
  change (e₀ (diskHomeomorphOfCircleHomeomorph ψ ⟨(u : ℂ), _⟩) : S) = _
  have hdisk : diskHomeomorphOfCircleHomeomorph ψ
      ⟨(u : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩ = e₀.symm (sideParam r t) := by
    apply Subtype.ext
    rw [diskHomeomorphOfCircleHomeomorph_of_mem_circle]
    change (ψFun u : ℂ) = _
    dsimp only [ψFun]; rw [hβ_arc]
  rw [hdisk, e₀.apply_symm_apply]

/-! ### 3. Vertex-Link Connectedness on a Closed Surface Disk Patch -/

/-- **Vertex-link connectedness**: on a closed surface `SurfaceDiskPatch` (`P.carrier = univ`),
any two cells containing a vertex `v ∈ P.graph.verts` are joined by a finite chain of cells
containing `v` such that consecutive cells share an edge incident to `v`. -/
theorem vertex_link_connected {S E : Type*} [TopologicalSpace S] [T2Space S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2) (P : SurfaceDiskPatch S) (hcov : P.carrier = univ)
    {v : S} (hv : v ∈ P.graph.verts) :
    let adjV : Set S → Set S → Prop := fun C₁ C₂ ↦
      C₁ ∈ P.cells ∧ C₂ ∈ P.cells ∧ ∃ e ∈ P.graph.edges, v ∈ e ∧ e ⊆ C₁ ∧ e ⊆ C₂
    ∀ C₁ ∈ P.cells, ∀ C₂ ∈ P.cells, v ∈ C₁ → v ∈ C₂ → Relation.ReflTransGen adjV C₁ C₂ := by
  classical
  intro adjV C₀ hC₀ C₁ hC₁ hv₀ hv₁
  let A : Finset (Set S) := P.cells.filter fun C ↦ v ∈ C ∧ Relation.ReflTransGen adjV C₀ C
  let B : Finset (Set S) := P.cells.filter fun C ↦ v ∈ C ∧ ¬ Relation.ReflTransGen adjV C₀ C
  by_contra hnot
  have hC₀A : C₀ ∈ A := Finset.mem_filter.mpr ⟨hC₀, hv₀, Relation.ReflTransGen.refl⟩
  have hC₁B : C₁ ∈ B := Finset.mem_filter.mpr ⟨hC₁, hv₁, hnot⟩
  let F_cells : Set S := ⋃ C ∈ P.cells.filter (v ∉ ·), C
  let F_edges : Set S := ⋃ e ∈ P.graph.edges.filter (v ∉ ·), e
  let F_verts : Set S := (P.graph.verts.erase v : Set S)
  let F : Set S := F_cells ∪ F_edges ∪ F_verts
  have hF_closed : IsClosed F :=
    ((isClosed_biUnion_finset fun C hC ↦ P.isClosed_cell (Finset.mem_filter.mp hC).1).union
      (isClosed_biUnion_finset fun e he ↦
        P.graph.isClosed_edge (Finset.mem_filter.mp he).1)).union (Finset.finite_toSet _).isClosed
  have hv_notF : v ∉ F := by
    rintro ((h1 | h2) | h3)
    · obtain ⟨C, hCf, hvC⟩ := mem_iUnion₂.mp h1; exact (Finset.mem_filter.mp hCf).2 hvC
    · obtain ⟨e, hef, hve⟩ := mem_iUnion₂.mp h2; exact (Finset.mem_filter.mp hef).2 hve
    · exact (Finset.mem_erase.mp (Finset.mem_coe.mp h3)).1 rfl
  obtain ⟨V, hV_open, hV_sub, hvV, φ, hφv⟩ :=
    exists_chart_ball_three hE hF_closed.isOpen_compl hv_notF
  have hVpunc_conn : IsConnected (V \ {v}) := by
    have himg : (fun z : ball (0 : ℂ) 3 ↦ (φ.symm z : S)) ''
        {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ ball (0 : ℂ) 3 \ {0}} = V \ {v} := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨(φ.symm z).2, fun hEq ↦ hz.2 ?_⟩
        have hz_eq : z = φ ⟨v, hvV⟩ := by
          have := congrArg φ (Subtype.ext hEq : φ.symm z = ⟨v, hvV⟩)
          simpa only [φ.apply_symm_apply] using this
        rw [hz_eq, hφv]; rfl
      · rintro ⟨hyV, hyv⟩
        refine ⟨φ ⟨y, hyV⟩, ⟨(φ ⟨y, hyV⟩).2, fun h0 ↦ hyv ?_⟩,
          congrArg Subtype.val (φ.symm_apply_apply ⟨y, hyV⟩)⟩
        exact congrArg Subtype.val
          (φ.injective (Subtype.ext (h0.trans (congrArg Subtype.val hφv).symm)))
    rw [← himg]
    have hsub_conn : IsConnected {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ ball (0 : ℂ) 3 \ {0}} := by
      have hpc := (isPathConnected_ball_sdiff_zero (r := 3) (by norm_num)).isConnected
      refine ⟨⟨⟨1, by rw [mem_ball_zero_iff, norm_one]; norm_num⟩,
        ⟨by rw [mem_ball_zero_iff, norm_one]; norm_num, one_ne_zero⟩⟩, ?_⟩
      apply (Topology.IsInducing.subtypeVal.isPreconnected_image (s :=
        {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ ball (0 : ℂ) 3 \ {0}})).mp
      have heq : (Subtype.val : ball (0 : ℂ) 3 → ℂ) ''
          {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ ball (0 : ℂ) 3 \ {0}} = ball (0 : ℂ) 3 \ {0} := by
        ext w; exact ⟨fun ⟨z, hz, h⟩ ↦ h ▸ hz, fun hw ↦ ⟨⟨w, hw.1⟩, hw, rfl⟩⟩
      rw [heq]; exact hpc.isPreconnected
    exact hsub_conn.image _ (continuous_subtype_val.comp φ.symm.continuous).continuousOn
  let U_A : Set S := ⋃ C ∈ A, C
  let U_B : Set S := ⋃ C ∈ B, C
  have hUA_cl : IsClosed U_A :=
    isClosed_biUnion_finset fun C hC ↦ P.isClosed_cell (Finset.mem_filter.mp hC).1
  have hUB_cl : IsClosed U_B :=
    isClosed_biUnion_finset fun C hC ↦ P.isClosed_cell (Finset.mem_filter.mp hC).1
  have hcov_AB : V \ {v} ⊆ U_A ∪ U_B := fun x ⟨hxV, _⟩ ↦ by
    have hxU : x ∈ P.carrier := hcov.symm ▸ mem_univ x
    obtain ⟨C, hCP, hxC⟩ := mem_iUnion₂.mp (P.carrier_def ▸ hxU)
    have hvC : v ∈ C := by_contra fun hnv ↦
      hV_sub hxV (Or.inl (Or.inl (mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr ⟨hCP, hnv⟩, hxC⟩)))
    by_cases hrel : Relation.ReflTransGen adjV C₀ C
    · exact Or.inl (mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr ⟨hCP, hvC, hrel⟩, hxC⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr ⟨hCP, hvC, hrel⟩, hxC⟩)
  have hdisj_AB : (V \ {v}) ∩ U_A ∩ U_B = ∅ := by
    ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    rintro ⟨⟨hxV, hxv⟩, hxA⟩ hxB
    obtain ⟨Ca, hCa, hxCa⟩ := mem_iUnion₂.mp hxA
    obtain ⟨Cb, hCb, hxCb⟩ := mem_iUnion₂.mp hxB
    obtain ⟨hCaP, _, hrelA⟩ := Finset.mem_filter.mp hCa
    obtain ⟨hCbP, _, hrelB⟩ := Finset.mem_filter.mp hCb
    have hne : Ca ≠ Cb := fun h ↦ hrelB (h ▸ hrelA)
    have hxloc : x ∈ P.graph.locus := P.cell_disj Ca hCaP Cb hCbP hne ⟨hxCa, hxCb⟩
    obtain ⟨e, heG, hxe⟩ := mem_iUnion₂.mp (P.graph.locus_def ▸ hxloc)
    have hve : v ∈ e := by_contra fun hnve ↦
      hV_sub hxV (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨e, Finset.mem_filter.mpr ⟨heG, hnve⟩, hxe⟩)))
    have hxnv : x ∉ (P.graph.verts : Set S) := fun hxVrt ↦
      hV_sub hxV (Or.inr (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxv, hxVrt⟩)))
    have heCa : e ⊆ Ca := by_contra fun hnot_sub ↦
      disjoint_left.mp (P.disjoint_edge_sdiff_verts_cell_of_not_subset heG hCaP hnot_sub)
        ⟨hxe, hxnv⟩ hxCa
    have heCb : e ⊆ Cb := by_contra fun hnot_sub ↦
      disjoint_left.mp (P.disjoint_edge_sdiff_verts_cell_of_not_subset heG hCbP hnot_sub)
        ⟨hxe, hxnv⟩ hxCb
    exact hrelB (hrelA.tail ⟨hCaP, hCbP, e, heG, hve, heCa, heCb⟩)
  have hne_side : ∀ {C : Set S}, C ∈ P.cells → v ∈ C → ((V \ {v}) ∩ C).Nonempty :=
    fun {C} hCP hvC ↦ by
      have hvcl : v ∈ closure (interior C) := (P.closure_interior_cell hCP).symm ▸ hvC
      obtain ⟨x, hxV, hxint⟩ := _root_.mem_closure_iff.mp hvcl V hV_open hvV
      obtain ⟨-, -, -, -, -, -, hdisj_int⟩ := P.cell_disk C hCP
      have hxv : x ≠ v := fun hEq ↦
        disjoint_left.mp hdisj_int hxint (hEq ▸ P.graph.verts_subset_locus hv)
      exact ⟨x, ⟨hxV, hxv⟩, interior_subset hxint⟩
  obtain ⟨xA, hxAV, hxAC⟩ := hne_side hC₀ hv₀
  obtain ⟨xB, hxBV, hxBC⟩ := hne_side hC₁ hv₁
  have hsubA : V \ {v} ⊆ U_A := subset_left_of_isConnected_disjoint_closed hVpunc_conn hUA_cl hUB_cl
    hcov_AB hdisj_AB ⟨xA, hxAV, mem_iUnion₂.mpr ⟨C₀, hC₀A, hxAC⟩⟩
  have hmem : xB ∈ (V \ {v}) ∩ U_A ∩ U_B :=
    ⟨⟨hxBV, hsubA hxBV⟩, mem_iUnion₂.mpr ⟨C₁, hC₁B, hxBC⟩⟩
  rw [hdisj_AB] at hmem; exact hmem

end Homeomorph.MappingClassGroup
