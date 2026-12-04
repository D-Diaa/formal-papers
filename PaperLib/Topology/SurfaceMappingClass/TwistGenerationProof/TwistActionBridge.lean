module

public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.TwistArcRemoval

import PaperLib.Topology.Path.Arc
import PaperLib.Topology.Path.ArcConnected
import PaperLib.Topology.Path.FirstHit
import PaperLib.Topology.SurfaceMappingClass.SurfaceChartShortcut

/-!
# Trimmed Radial Bridges and Collar-Component Helpers

Helper lemmas supporting the common dual curve construction in `TwistAction.lean`:

- `TopologicalSpace.exists_trimmed_radial_bridge`: builds an injective path between two disjoint
  open collar cores with purely radial initial/final segments and a compact middle subarc.
- `TopologicalSpace.isConnected_sdiff_bridge_in_open`: removing such a radial bridge from an open
  connected subset of `HyperbolicSurface g hg` leaves the complement connected.
- `TopologicalSpace.exists_side_mem_connectedComponentIn_of_collar`: every connected component of
  `U_big \ C` (where `C` is the core of an open collar in connected open `U_big`) meets at least
  one side of the collar.
-/

@[expose] public section

open Filter Topology UpperHalfPlane TauCeti.UpperHalfPlane
open scoped MatrixGroups Pointwise unitInterval OnePoint

namespace TopologicalSpace

/-- Given two disjoint open collar embeddings `e₁, e₂` and a path-connected open set `W` disjoint
from both core circles and containing radial segments on signed sides `s₁, s₂ ∈ {±1}`, construct
an injective bridge `P : Path (e₁ (1, 0)) (e₂ (1, 0))` whose open interior lies in `W`, whose
initial/final segments are purely radial inside `e₁, e₂`, and whose middle segment lies in a
compact subset of `W`. -/
theorem exists_trimmed_radial_bridge {X : Type*} [TopologicalSpace X] [T2Space X]
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    {e₁ : Circle × Set.Ioo (-δ₁) δ₁ → X} (he₁ : Topology.IsOpenEmbedding e₁)
    {e₂ : Circle × Set.Ioo (-δ₂) δ₂ → X} (he₂ : Topology.IsOpenEmbedding e₂)
    (hdisj_e : Disjoint (Set.range e₁) (Set.range e₂))
    {s₁ s₂ : ℝ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    {W : Set X} (hW_pc : IsPathConnected W)
    (hW_d1 : Disjoint W (e₁ '' (Set.univ ×ˢ {⟨(0 : ℝ), neg_lt_zero.mpr hδ₁, hδ₁⟩})))
    (hW_d2 : Disjoint W (e₂ '' (Set.univ ×ˢ {⟨(0 : ℝ), neg_lt_zero.mpr hδ₂, hδ₂⟩})))
    (hstub₁ : ∀ (r : ℝ) (hr : r ∈ Set.Ioc 0 (δ₁ / 2)),
      e₁ (1, ⟨s₁ * r, by rcases hs₁ with rfl | rfl <;> constructor <;>
        linarith [hr.1, hr.2]⟩) ∈ W)
    (hstub₂ : ∀ (r : ℝ) (hr : r ∈ Set.Ioc 0 (δ₂ / 2)),
      e₂ (1, ⟨s₂ * r, by rcases hs₂ with rfl | rfl <;> constructor <;>
        linarith [hr.1, hr.2]⟩) ∈ W) :
    ∃ (r₁ r₂ : ℝ) (hr₁ : r₁ ∈ Set.Ioc 0 (δ₁ / 2)) (hr₂ : r₂ ∈ Set.Ioc 0 (δ₂ / 2))
      (P : Path (e₁ (1, ⟨0, neg_lt_zero.mpr hδ₁, hδ₁⟩)) (e₂ (1, ⟨0, neg_lt_zero.mpr hδ₂, hδ₂⟩))),
      Function.Injective P ∧
      (∀ t ∈ Set.Ioo (0 : I) 1, P t ∈ W) ∧
      (∀ (t : I) (ht : (t : ℝ) ≤ 1 / 4),
        P t = e₁ (1, ⟨s₁ * (4 * (t : ℝ) * r₁), by
          rcases hs₁ with rfl | rfl <;> constructor <;>
            nlinarith [t.2.1, ht, hr₁.1, hr₁.2]⟩)) ∧
      (∀ (t : I) (ht : 1 / 2 ≤ (t : ℝ)),
        P t = e₂ (1, ⟨s₂ * (2 * (1 - (t : ℝ)) * r₂), by
          rcases hs₂ with rfl | rfl <;> constructor <;>
            nlinarith [t.2.2, ht, hr₂.1, hr₂.2]⟩)) ∧
      ∃ M : Set X, IsCompact M ∧ M ⊆ W ∧
        ∀ (t : I), 1 / 4 ≤ (t : ℝ) → (t : ℝ) ≤ 1 / 2 → P t ∈ M := by
  have hs₁_ne : s₁ ≠ 0 := by rcases hs₁ with rfl | rfl <;> norm_num
  have hs₂_ne : s₂ ≠ 0 := by rcases hs₂ with rfl | rfl <;> norm_num
  have hmem₁ : ∀ {r : ℝ}, r ∈ Set.Icc 0 (δ₁ / 2) → s₁ * r ∈ Set.Ioo (-δ₁) δ₁ := fun hr ↦ by
    rcases hs₁ with rfl | rfl <;> constructor <;> linarith [hr.1, hr.2]
  have hmem₂ : ∀ {r : ℝ}, r ∈ Set.Icc 0 (δ₂ / 2) → s₂ * r ∈ Set.Ioo (-δ₂) δ₂ := fun hr ↦ by
    rcases hs₂ with rfl | rfl <;> constructor <;> linarith [hr.1, hr.2]
  let p₁ : X := e₁ (1, ⟨s₁ * (δ₁ / 2), hmem₁ ⟨by linarith, le_rfl⟩⟩)
  let p₂ : X := e₂ (1, ⟨s₂ * (δ₂ / 2), hmem₂ ⟨by linarith, le_rfl⟩⟩)
  have hp₁_W : p₁ ∈ W := hstub₁ (δ₁ / 2) ⟨half_pos hδ₁, le_rfl⟩
  have hp₂_W : p₂ ∈ W := hstub₂ (δ₂ / 2) ⟨half_pos hδ₂, le_rfl⟩
  have hp₁₂_ne : p₁ ≠ p₂ := fun h ↦
    Set.disjoint_left.mp hdisj_e
      ⟨(1, ⟨s₁ * (δ₁ / 2), hmem₁ ⟨by linarith, le_rfl⟩⟩), rfl⟩
      ⟨(1, ⟨s₂ * (δ₂ / 2), hmem₂ ⟨by linarith, le_rfl⟩⟩), h.symm⟩
  obtain ⟨γ, hγ_inj, hγ_W⟩ := hW_pc.exists_injective_path hp₁_W hp₂_W hp₁₂_ne
  let fS₁ : Set.Icc (0 : ℝ) (δ₁ / 2) → X := fun r ↦ e₁ (1, ⟨s₁ * r.1, hmem₁ r.2⟩)
  let fS₂ : Set.Icc (0 : ℝ) (δ₂ / 2) → X := fun r ↦ e₂ (1, ⟨s₂ * r.1, hmem₂ r.2⟩)
  have hfS₁_cont : Continuous fS₁ := he₁.continuous.comp <| continuous_const.prodMk <|
    continuous_induced_rng.mpr (continuous_const.mul continuous_subtype_val)
  have hfS₂_cont : Continuous fS₂ := he₂.continuous.comp <| continuous_const.prodMk <|
    continuous_induced_rng.mpr (continuous_const.mul continuous_subtype_val)
  let S₁ : Set X := Set.range fS₁
  let S₂ : Set X := Set.range fS₂
  have hS₁_closed : IsClosed S₁ := (isCompact_range hfS₁_cont).isClosed
  have hS₂_closed : IsClosed S₂ := (isCompact_range hfS₂_cont).isClosed
  have hS₁₂_disj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ ⟨r, hr⟩ ⟨q, hq⟩ ↦
    Set.disjoint_left.mp hdisj_e ⟨_, hr⟩ ⟨_, hq⟩
  obtain ⟨a, b, hab, ha_fr, hb_fr, -, hmid_avoid⟩ :=
    γ.exists_subpath_between_disjoint_isClosed hS₁_closed hS₂_closed hS₁₂_disj
      ⟨⟨δ₁ / 2, by linarith, le_rfl⟩, rfl⟩ ⟨⟨δ₂ / 2, by linarith, le_rfl⟩, rfl⟩
  have ha_S₁ : γ a ∈ S₁ := hS₁_closed.frontier_subset ha_fr
  have hb_S₂ : γ b ∈ S₂ := hS₂_closed.frontier_subset hb_fr
  obtain ⟨⟨r₁, hr₁_Icc⟩, hr₁_eq⟩ := id ha_S₁
  obtain ⟨⟨r₂, hr₂_Icc⟩, hr₂_eq⟩ := id hb_S₂
  have hr₁_pos : 0 < r₁ := lt_of_le_of_ne hr₁_Icc.1 fun h0 ↦
    Set.disjoint_left.mp hW_d1 (hγ_W ⟨a, rfl⟩)
      ⟨(1, ⟨0, neg_lt_zero.mpr hδ₁, hδ₁⟩), ⟨trivial, rfl⟩, by
        rw [← hr₁_eq]; dsimp only [fS₁]; congr 2; ext; simp [← h0]⟩
  have hr₂_pos : 0 < r₂ := lt_of_le_of_ne hr₂_Icc.1 fun h0 ↦
    Set.disjoint_left.mp hW_d2 (hγ_W ⟨b, rfl⟩)
      ⟨(1, ⟨0, neg_lt_zero.mpr hδ₂, hδ₂⟩), ⟨trivial, rfl⟩, by
        rw [← hr₂_eq]; dsimp only [fS₂]; congr 2; ext; simp [← h0]⟩
  have hr₁ : r₁ ∈ Set.Ioc 0 (δ₁ / 2) := ⟨hr₁_pos, hr₁_Icc.2⟩
  have hr₂ : r₂ ∈ Set.Ioc 0 (δ₂ / 2) := ⟨hr₂_pos, hr₂_Icc.2⟩
  let seg₁ : Path (e₁ (1, ⟨0, neg_lt_zero.mpr hδ₁, hδ₁⟩)) (γ a) :=
    { toFun := fun t ↦ e₁ (1, ⟨s₁ * ((t : ℝ) * r₁),
        hmem₁ ⟨mul_nonneg t.2.1 hr₁_Icc.1, by nlinarith [t.2.2, hr₁_Icc.2]⟩⟩)
      continuous_toFun := he₁.continuous.comp <| continuous_const.prodMk <|
        continuous_induced_rng.mpr
          (continuous_const.mul (continuous_subtype_val.mul continuous_const))
      source' := by congr 2; ext; simp
      target' := by simpa [fS₁] using hr₁_eq }
  let mid : Path (γ a) (γ b) := γ.subpath a b
  let seg₂ : Path (γ b) (e₂ (1, ⟨0, neg_lt_zero.mpr hδ₂, hδ₂⟩)) :=
    { toFun := fun t ↦ e₂ (1, ⟨s₂ * ((1 - (t : ℝ)) * r₂),
        hmem₂ ⟨mul_nonneg (sub_nonneg.mpr t.2.2) hr₂_Icc.1, by nlinarith [t.2.1, hr₂_Icc.2]⟩⟩)
      continuous_toFun := he₂.continuous.comp <| continuous_const.prodMk <|
        continuous_induced_rng.mpr (continuous_const.mul
          ((continuous_const.sub continuous_subtype_val).mul continuous_const))
      source' := by simpa [fS₂] using hr₂_eq
      target' := by congr 2; ext; simp }
  have hseg₁_inj : Function.Injective seg₁ := fun t u h ↦ by
    have h1 := congrArg (fun p : Circle × Set.Ioo (-δ₁) δ₁ ↦ p.2.1) (he₁.injective h)
    exact Subtype.ext (mul_right_cancel₀ hr₁_pos.ne' (mul_left_cancel₀ hs₁_ne h1))
  have hmid_inj : Function.Injective mid := (Path.injective_subpath_iff hγ_inj a b).mpr hab.ne
  have hseg₂_inj : Function.Injective seg₂ := fun t u h ↦ by
    have h1 := congrArg (fun p : Circle × Set.Ioo (-δ₂) δ₂ ↦ p.2.1) (he₂.injective h)
    have h2 := mul_right_cancel₀ hr₂_pos.ne' (mul_left_cancel₀ hs₂_ne h1)
    exact Subtype.ext (by linarith)
  have hseg₁_sub_S₁ : Set.range seg₁ ⊆ S₁ := fun _ ⟨t, hEq⟩ ↦
    hEq ▸ ⟨⟨(t : ℝ) * r₁, mul_nonneg t.2.1 hr₁_Icc.1, by nlinarith [t.2.2, hr₁_Icc.2]⟩, rfl⟩
  have hseg₂_sub_S₂ : Set.range seg₂ ⊆ S₂ := fun _ ⟨t, hEq⟩ ↦
    hEq ▸ ⟨⟨(1 - (t : ℝ)) * r₂, mul_nonneg (sub_nonneg.mpr t.2.2) hr₂_Icc.1,
      by nlinarith [t.2.1, hr₂_Icc.2]⟩, rfl⟩
  have hmeet₁ : Set.range seg₁ ∩ Set.range mid = {γ a} := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz1, ⟨u, rfl⟩⟩
      by_cases hu0 : u = 0
      · rw [hu0]; exact mid.source
      · by_cases hu1 : u = 1
        · rw [hu1, mid.target] at hz1 ⊢
          exact False.elim (Set.disjoint_left.mp hS₁₂_disj (hseg₁_sub_S₁ hz1) hb_S₂)
        · have hu_Ioo : u ∈ Set.Ioo (0 : I) 1 :=
            ⟨lt_of_le_of_ne u.2.1 (fun h ↦ hu0 (Subtype.ext (congrArg Subtype.val h).symm)),
             lt_of_le_of_ne u.2.2 (fun h ↦ hu1 (Subtype.ext (congrArg Subtype.val h)))⟩
          exact False.elim (hmid_avoid u hu_Ioo (Or.inl (hseg₁_sub_S₁ hz1)))
    · rintro rfl; exact ⟨seg₁.target_mem_range, mid.source_mem_range⟩
  have hseg₁_mid_inj : Function.Injective (seg₁.trans mid) :=
    TauCeti.injective_path_trans_of_inter_singleton hseg₁_inj hmid_inj hmeet₁
  have hmeet₂ : Set.range (seg₁.trans mid) ∩ Set.range seg₂ = {γ b} := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨t, rfl⟩, hz2⟩
      rw [Path.trans_apply] at hz2 ⊢
      split_ifs at hz2 ⊢ with ht
      · exact False.elim (Set.disjoint_left.mp hS₁₂_disj
          (hseg₁_sub_S₁ ⟨_, rfl⟩) (hseg₂_sub_S₂ hz2))
      · set u : I := ⟨2 * (t : ℝ) - 1, ⟨by linarith, by linarith [t.2.2]⟩⟩
        by_cases hu0 : u = 0
        · rw [hu0, mid.source] at hz2
          exact False.elim (Set.disjoint_left.mp hS₁₂_disj ha_S₁ (hseg₂_sub_S₂ hz2))
        · by_cases hu1 : u = 1
          · rw [hu1]; exact mid.target
          · have hu_Ioo : u ∈ Set.Ioo (0 : I) 1 :=
              ⟨lt_of_le_of_ne u.2.1 (fun h ↦ hu0 (Subtype.ext (congrArg Subtype.val h).symm)),
               lt_of_le_of_ne u.2.2 (fun h ↦ hu1 (Subtype.ext (congrArg Subtype.val h)))⟩
            exact False.elim (hmid_avoid u hu_Ioo (Or.inr (hseg₂_sub_S₂ hz2)))
    · rintro rfl
      exact ⟨(seg₁.trans mid).target_mem_range, seg₂.source_mem_range⟩
  let P := (seg₁.trans mid).trans seg₂
  refine ⟨r₁, r₂, hr₁, hr₂, P,
    TauCeti.injective_path_trans_of_inter_singleton hseg₁_mid_inj hseg₂_inj hmeet₂,
    ?_, ?_, ?_, Set.range mid, isCompact_range mid.continuous, ?_, ?_⟩
  · intro t ht
    have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    dsimp only [P]; rw [Path.trans_apply]
    split_ifs with h1
    · rw [Path.trans_apply]
      split_ifs with h2
      · have heq : seg₁ ⟨2 * (2 * (t : ℝ)), by constructor <;> linarith⟩ =
            e₁ (1, ⟨s₁ * (4 * (t : ℝ) * r₁),
              hmem₁ ⟨by positivity, by nlinarith [hr₁.2]⟩⟩) := by
          change e₁ (1, _) = e₁ (1, _); congr 2; apply Subtype.ext; dsimp; ring
        rw [heq]
        exact hstub₁ (4 * (t : ℝ) * r₁) ⟨by nlinarith, by nlinarith [hr₁.2]⟩
      · exact hγ_W ⟨Set.Icc.convexComb a b _, rfl⟩
    · have heq : seg₂ ⟨2 * (t : ℝ) - 1, by constructor <;> linarith⟩ =
          e₂ (1, ⟨s₂ * (2 * (1 - (t : ℝ)) * r₂),
            hmem₂ ⟨by positivity, by nlinarith [hr₂.2]⟩⟩) := by
        change e₂ (1, _) = e₂ (1, _); congr 2; apply Subtype.ext; dsimp; ring
      rw [heq]
      exact hstub₂ (2 * (1 - (t : ℝ)) * r₂) ⟨by nlinarith, by nlinarith [hr₂.2]⟩
  · intro t ht
    dsimp only [P]
    rw [Path.trans_apply]
    split_ifs with h1
    · rw [Path.trans_apply]
      split_ifs with h2
      · change e₁ (1, _) = e₁ (1, _)
        congr 2; apply Subtype.ext; dsimp; ring
      · change ¬ (2 * (t : ℝ) ≤ 1 / 2) at h2; linarith
    · linarith
  · intro t ht
    dsimp only [P]
    rw [Path.trans_apply]
    split_ifs with h1
    · have ht_eq : (t : ℝ) = 1 / 2 := le_antisymm h1 ht
      rw [Path.trans_apply]
      split_ifs with h2
      · change 2 * (t : ℝ) ≤ 1 / 2 at h2; linarith
      · have hm : (⟨2 * (2 * (t : ℝ)) - 1, by constructor <;> linarith⟩ : I) = 1 :=
          Subtype.ext (by change 2 * (2 * (t : ℝ)) - 1 = 1; linarith)
        change mid ⟨2 * (2 * (t : ℝ)) - 1, _⟩ = _
        rw [hm, mid.target, ← hr₂_eq]
        change e₂ (1, _) = e₂ (1, _); congr 2; apply Subtype.ext; dsimp; rw [ht_eq]; ring
    · change e₂ (1, _) = e₂ (1, _); congr 2; apply Subtype.ext; dsimp; ring
  · rintro _ ⟨u, rfl⟩; exact hγ_W ⟨_, rfl⟩
  · intro t ht1 ht2
    dsimp only [P]
    rw [Path.trans_apply, dite_eq_left ht2, Path.trans_apply]
    split_ifs with h2
    · have h2le : 2 * (t : ℝ) ≤ 1 / 2 := h2
      have h1' : (⟨2 * (2 * (t : ℝ)), by constructor <;> linarith⟩ : I) = 1 :=
        Subtype.ext (by change 2 * (2 * (t : ℝ)) = 1; linarith)
      change seg₁ ⟨2 * (2 * (t : ℝ)), _⟩ ∈ Set.range mid
      rw [h1', seg₁.target]
      exact mid.source_mem_range
    · exact ⟨_, rfl⟩

/-- Removing an injective radial bridge `P₁` connecting two disjoint geodesic collars from an open
connected subset `U ⊆ HyperbolicSurface g hg` leaves `U \ Set.range P₁` connected, and yields
shrunk opposite-side half-collars disjoint from `Set.range P₁`. -/
theorem isConnected_sdiff_bridge_in_open {g : ℕ} (hg : 2 ≤ g)
    {U : Set (HyperbolicSurface g hg)} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    {δA δB rA₁ rB₁ : ℝ} (hδA : 0 < δA) (hδB : 0 < δB)
    (hrA₁ : rA₁ ∈ Set.Ioc 0 (δA / 2)) (hrB₁ : rB₁ ∈ Set.Ioc 0 (δB / 2))
    {eA : Circle × Set.Ioo (-δA) δA → HyperbolicSurface g hg} (heA : Topology.IsOpenEmbedding eA)
    {eB : Circle × Set.Ioo (-δB) δB → HyperbolicSurface g hg} (heB : Topology.IsOpenEmbedding eB)
    (hdisj_e : Disjoint (Set.range eA) (Set.range eB))
    (hHA_sub : ∀ (u : Circle) (r : Set.Ioo (-δA) δA), r.1 ≠ 0 → eA (u, r) ∈ U)
    (hHB_sub : ∀ (u : Circle) (r : Set.Ioo (-δB) δB), r.1 ≠ 0 → eB (u, r) ∈ U)
    (hU_dA : eA (1, ⟨0, neg_lt_zero.mpr hδA, hδA⟩) ∉ U)
    (hU_dB : eB (1, ⟨0, neg_lt_zero.mpr hδB, hδB⟩) ∉ U)
    {P₁ : Path (eA (1, ⟨0, neg_lt_zero.mpr hδA, hδA⟩)) (eB (1, ⟨0, neg_lt_zero.mpr hδB, hδB⟩))}
    (hP₁_inj : Function.Injective P₁)
    (hP₁_U : ∀ t ∈ Set.Ioo (0 : I) 1, P₁ t ∈ U)
    (hP₁_init : ∀ (t : I) (ht : (t : ℝ) ≤ 1 / 4),
      P₁ t = eA (1, ⟨4 * (t : ℝ) * rA₁, by constructor <;> nlinarith [t.2.1, ht, hrA₁.1, hrA₁.2]⟩))
    (hP₁_fin : ∀ (t : I) (ht : 1 / 2 ≤ (t : ℝ)),
      P₁ t = eB (1, ⟨-(2 * (1 - (t : ℝ)) * rB₁),
        by constructor <;> nlinarith [t.2.2, ht, hrB₁.1, hrB₁.2]⟩))
    {M : Set (HyperbolicSurface g hg)} (hM_comp : IsCompact M)
    (hM_dA : Disjoint M (eA '' (Set.univ ×ˢ {⟨(0 : ℝ), neg_lt_zero.mpr hδA, hδA⟩})))
    (hM_dB : Disjoint M (eB '' (Set.univ ×ˢ {⟨(0 : ℝ), neg_lt_zero.mpr hδB, hδB⟩})))
    (hP₁_mid : ∀ (t : I), 1 / 4 ≤ (t : ℝ) → (t : ℝ) ≤ 1 / 2 → P₁ t ∈ M) :
    IsConnected (U \ Set.range P₁) ∧
      ∃ (εA εB : ℝ) (_ : 0 < εA) (hεA_lt : εA < rA₁ / 2) (_ : 0 < εB) (hεB_lt : εB < rB₁ / 2),
        (∀ (r : ℝ) (hr : r ∈ Set.Ioc 0 εA),
          eA (1, ⟨-r, by constructor <;> linarith [hr.1, hr.2, hεA_lt, hrA₁.2]⟩) ∈
            U \ Set.range P₁) ∧
        (∀ (r : ℝ) (hr : r ∈ Set.Ioc 0 εB),
          eB (1, ⟨r, by constructor <;> linarith [hr.1, hr.2, hεB_lt, hrB₁.2]⟩) ∈
            U \ Set.range P₁) := by
  classical
  have hrA₁_pos : 0 < rA₁ := hrA₁.1
  have hrB₁_pos : 0 < rB₁ := hrB₁.1
  have hex_thick : ∀ {δ r₀ : ℝ} (hδ : 0 < δ) (hr₀ : 0 < r₀) (hr₀_le : r₀ ≤ δ / 2)
      {e : Circle × Set.Ioo (-δ) δ → HyperbolicSurface g hg} (he : Topology.IsOpenEmbedding e)
      (hd : Disjoint M (e '' (Set.univ ×ˢ {⟨(0 : ℝ), neg_lt_zero.mpr hδ, hδ⟩}))),
      ∃ ε : ℝ, 0 < ε ∧ ε < r₀ / 2 ∧
        ∀ (u : Circle) (r : Set.Ioo (-δ) δ), |r.1| < ε → e (u, r) ∉ M := by
    intro δ r₀ hδ hr₀ hr₀_le e he hd
    have hopen : IsOpen (e ⁻¹' Mᶜ) := hM_comp.isClosed.isOpen_compl.preimage he.continuous
    have hpt : ∀ u : Circle, ∃ (O : Set Circle) (ρ : ℝ),
        IsOpen O ∧ u ∈ O ∧ 0 < ρ ∧ ρ < r₀ / 2 ∧
        ∀ v ∈ O, ∀ (r : Set.Ioo (-δ) δ), |r.1| < ρ → e (v, r) ∉ M := fun u ↦ by
      have hmem : (u, ⟨(0 : ℝ), neg_lt_zero.mpr hδ, hδ⟩) ∈ e ⁻¹' Mᶜ := fun hM ↦
        Set.disjoint_left.mp hd hM ⟨(u, ⟨0, neg_lt_zero.mpr hδ, hδ⟩), ⟨trivial, rfl⟩, rfl⟩
      rw [isOpen_iff_mem_nhds] at hopen
      obtain ⟨O, hO, T, hT, hOT⟩ := mem_nhds_prod_iff.mp (hopen _ hmem)
      obtain ⟨O', hO'_sub, hO'_open, huO'⟩ := mem_nhds_iff.mp hO
      obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.mem_nhds_iff.mp hT
      refine ⟨O', min (ρ₀ / 2) (r₀ / 4), hO'_open, huO',
        lt_min (half_pos hρ₀_pos) (by linarith),
        (min_le_right _ _).trans_lt (by linarith), fun v hv r hr ↦ ?_⟩
      have hr_T : r ∈ T := hρ₀_sub <| by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero]
        exact hr.trans_le ((min_le_left _ _).trans (by linarith))
      exact hOT ⟨hO'_sub hv, hr_T⟩
    choose O ρ hO_open huO hρ_pos hρ_lt havoid using hpt
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover O hO_open
      (fun u _ ↦ Set.mem_iUnion.mpr ⟨u, huO u⟩)
    have hs_ne : s.Nonempty := by
      have h1 := hs (Set.mem_univ (1 : Circle))
      simp only [Set.mem_iUnion, exists_prop] at h1
      obtain ⟨u, hu, -⟩ := h1; exact ⟨u, hu⟩
    let ε : ℝ := s.inf' hs_ne ρ
    have hε_pos : 0 < ε := (Finset.lt_inf'_iff hs_ne).mpr fun u _ ↦ hρ_pos u
    have hε_lt : ε < r₀ / 2 := by
      obtain ⟨u₀, hu₀⟩ := hs_ne
      exact (Finset.inf'_le ρ hu₀).trans_lt (hρ_lt u₀)
    refine ⟨ε, hε_pos, hε_lt, fun u r hr ↦ ?_⟩
    have hu_cov := hs (Set.mem_univ u)
    simp only [Set.mem_iUnion, exists_prop] at hu_cov
    obtain ⟨v, hv, huv⟩ := hu_cov
    exact havoid v u huv r (hr.trans_le (Finset.inf'_le ρ hv))
  obtain ⟨εA, hεA_pos, hεA_lt, hεA_avoid⟩ := hex_thick hδA hrA₁.1 hrA₁.2 heA hM_dA
  obtain ⟨εB, hεB_pos, hεB_lt, hεB_avoid⟩ := hex_thick hδB hrB₁.1 hrB₁.2 heB hM_dB
  have heA_hit : ∀ (u : Circle) (r : Set.Ioo (-δA) δA), |r.1| < εA →
      eA (u, r) ∈ Set.range P₁ → u = 1 ∧ 0 ≤ r.1 := by
    intro u r hr ⟨t, ht⟩
    by_cases ht1 : (t : ℝ) ≤ 1 / 4
    · rw [hP₁_init t ht1] at ht
      have hEq := heA.injective ht
      exact ⟨(congrArg Prod.fst hEq).symm, by
        have h2 := congrArg (fun p : Circle × Set.Ioo (-δA) δA ↦ p.2.1) hEq
        dsimp only at h2; rw [← h2]; nlinarith [t.2.1, hrA₁.1]⟩
    · by_cases ht2 : 1 / 2 ≤ (t : ℝ)
      · rw [hP₁_fin t ht2] at ht
        exact False.elim (Set.disjoint_left.mp hdisj_e ⟨_, rfl⟩ ⟨_, ht⟩)
      · exact False.elim (hεA_avoid u r hr (ht ▸ hP₁_mid t (by linarith) (by linarith)))
  have heB_hit : ∀ (u : Circle) (r : Set.Ioo (-δB) δB), |r.1| < εB →
      eB (u, r) ∈ Set.range P₁ → u = 1 ∧ r.1 ≤ 0 := by
    intro u r hr ⟨t, ht⟩
    by_cases ht2 : 1 / 2 ≤ (t : ℝ)
    · rw [hP₁_fin t ht2] at ht
      have hEq := heB.injective ht
      exact ⟨(congrArg Prod.fst hEq).symm, by
        have h2 := congrArg (fun p : Circle × Set.Ioo (-δB) δB ↦ p.2.1) hEq
        dsimp only at h2; rw [← h2]; nlinarith [t.2.2, hrB₁.1]⟩
    · by_cases ht1 : (t : ℝ) ≤ 1 / 4
      · rw [hP₁_init t ht1] at ht
        exact False.elim (Set.disjoint_left.mp hdisj_e ⟨_, ht⟩ ⟨_, rfl⟩)
      · exact False.elim (hεB_avoid u r hr (ht ▸ hP₁_mid t (by linarith) (by linarith)))
  let a₀ : I := ⟨εA / (4 * rA₁), div_nonneg hεA_pos.le (by linarith), by
    rw [div_le_one (by linarith)]; linarith [hεA_lt]⟩
  let b₀ : I := ⟨1 - εB / (2 * rB₁), by
    have : εB / (2 * rB₁) < 1 / 4 := by
      rw [div_lt_iff₀ (by linarith)]; linarith [hεB_lt]
    linarith, by have : 0 < εB / (2 * rB₁) := div_pos hεB_pos (by linarith); linarith⟩
  have ha₀_lt : (a₀ : ℝ) < 1 / 8 := by
    change εA / (4 * rA₁) < 1 / 8; rw [div_lt_iff₀ (by linarith)]; linarith [hεA_lt]
  have hb₀_gt : 3 / 4 < (b₀ : ℝ) := by
    change 3 / 4 < 1 - εB / (2 * rB₁)
    have : εB / (2 * rB₁) < 1 / 4 := by
      rw [div_lt_iff₀ (by linarith)]; linarith [hεB_lt]
    linarith
  have ha₀b₀ : a₀ < b₀ := by rw [← Subtype.coe_lt_coe]; linarith
  let γ₀ := P₁.subpath a₀ b₀
  have hγ₀_inj : Function.Injective γ₀ := (Path.injective_subpath_iff hP₁_inj a₀ b₀).mpr ha₀b₀.ne
  have hγ₀_sub : Set.range γ₀ ⊆ U := by
    rintro _ ⟨s, rfl⟩
    refine hP₁_U (Set.Icc.convexComb a₀ b₀ s) ⟨?_, ?_⟩
    · rw [← Subtype.coe_lt_coe]; simp only [Set.Icc.coe_convexComb, Set.Icc.coe_zero]
      have ha_pos : (0 : ℝ) < a₀ := by
        change 0 < εA / (4 * rA₁); exact div_pos hεA_pos (by linarith)
      nlinarith [s.2.1, s.2.2, ha₀b₀]
    · rw [← Subtype.coe_lt_coe]; simp only [Set.Icc.coe_convexComb, Set.Icc.coe_one]
      have hb_lt : (b₀ : ℝ) < 1 := by
        change 1 - εB / (2 * rB₁) < 1
        have : 0 < εB / (2 * rB₁) := div_pos hεB_pos (by linarith); linarith
      nlinarith [s.2.1, s.2.2, ha₀b₀]
  have hV'_conn : IsConnected (U \ Set.range γ₀) :=
    isConnected_sdiff_range_injective_path hg hU_open hU_conn hγ₀_inj hγ₀_sub
  -- Open half-collars `H_A`, `H_B` whose complements of `range P₁` are connected and dense.
  let H_A : Set (HyperbolicSurface g hg) :=
    eA '' (Set.univ ×ˢ {r : Set.Ioo (-δA) δA | 0 < r.1 ∧ r.1 < εA})
  let H_B : Set (HyperbolicSurface g hg) :=
    eB '' (Set.univ ×ˢ {r : Set.Ioo (-δB) δB | -εB < r.1 ∧ r.1 < 0})
  have hHA_open : IsOpen H_A := heA.isOpenMap _ <| isOpen_univ.prod <|
    (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hHB_open : IsOpen H_B := heB.isOpenMap _ <| isOpen_univ.prod <|
    (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hHA_sub_U : H_A ⊆ U := by rintro _ ⟨⟨u, r⟩, ⟨-, hr1, -⟩, rfl⟩; exact hHA_sub u r hr1.ne'
  have hHB_sub_U : H_B ⊆ U := by rintro _ ⟨⟨u, r⟩, ⟨-, -, hr2⟩, rfl⟩; exact hHB_sub u r hr2.ne
  have hHA_sdiff_eq : H_A \ Set.range P₁ =
      eA '' (({(1 : Circle)} : Set Circle)ᶜ ×ˢ {r : Set.Ioo (-δA) δA | 0 < r.1 ∧ r.1 < εA}) := by
    ext x; constructor
    · rintro ⟨⟨⟨u, r⟩, ⟨-, hr1, hr2⟩, rfl⟩, hnot⟩
      refine ⟨(u, r), ⟨?_, hr1, hr2⟩, rfl⟩
      rintro rfl
      refine hnot ⟨⟨r.1 / (4 * rA₁), div_nonneg hr1.le (by linarith), by
        rw [div_le_one (by linarith)]; linarith [hr2, hεA_lt]⟩, ?_⟩
      have hle4 : r.1 / (4 * rA₁) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by linarith)]; linarith [hr2, hεA_lt]
      rw [hP₁_init _ hle4]
      congr 2; ext; dsimp only; field_simp [hrA₁_pos.ne']
    · rintro ⟨⟨u, r⟩, ⟨hu, hr1, hr2⟩, rfl⟩
      refine ⟨⟨(u, r), ⟨trivial, hr1, hr2⟩, rfl⟩, fun hP ↦ hu ?_⟩
      exact (heA_hit u r (by rw [abs_of_pos hr1]; exact hr2) hP).1
  have hHB_sdiff_eq : H_B \ Set.range P₁ =
      eB '' (({(1 : Circle)} : Set Circle)ᶜ ×ˢ {r : Set.Ioo (-δB) δB | -εB < r.1 ∧ r.1 < 0}) := by
    ext x; constructor
    · rintro ⟨⟨⟨u, r⟩, ⟨-, hr1, hr2⟩, rfl⟩, hnot⟩
      refine ⟨(u, r), ⟨?_, hr1, hr2⟩, rfl⟩
      rintro rfl
      have hdiv_gt : -(1 / 4 : ℝ) < r.1 / (2 * rB₁) := by
        have h1 : -εB / (2 * rB₁) < r.1 / (2 * rB₁) :=
          div_lt_div_of_pos_right hr1 (by linarith)
        have h2 : εB / (2 * rB₁) < 1 / 4 := by
          rw [div_lt_iff₀ (by linarith)]; linarith [hεB_lt]
        have h3 : -εB / (2 * rB₁) = -(εB / (2 * rB₁)) := by ring
        linarith
      have hdiv_neg : r.1 / (2 * rB₁) < 0 := div_neg_of_neg_of_pos hr2 (by linarith)
      refine hnot ⟨⟨1 + r.1 / (2 * rB₁), by linarith, by linarith⟩, ?_⟩
      rw [hP₁_fin _ (by change 1 / 2 ≤ 1 + r.1 / (2 * rB₁); linarith)]
      congr 2; ext; dsimp only; field_simp [hrB₁_pos.ne']; ring
    · rintro ⟨⟨u, r⟩, ⟨hu, hr1, hr2⟩, rfl⟩
      refine ⟨⟨(u, r), ⟨trivial, hr1, hr2⟩, rfl⟩, fun hP ↦ hu ?_⟩
      exact (heB_hit u r (by rw [abs_of_neg hr2]; linarith) hP).1
  have hIooA_conn : IsConnected {r : Set.Ioo (-δA) δA | 0 < r.1 ∧ r.1 < εA} := by
    refine ⟨⟨⟨εA / 2, by constructor <;> linarith [hεA_pos, hεA_lt, hrA₁.2]⟩,
      half_pos hεA_pos, half_lt_self hεA_pos⟩, ?_⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have himg : Subtype.val '' {r : Set.Ioo (-δA) δA | 0 < r.1 ∧ r.1 < εA} = Set.Ioo 0 εA := by
      ext y; exact ⟨fun ⟨_, hr, h⟩ ↦ h ▸ hr,
        fun ⟨h1, h2⟩ ↦ ⟨⟨y, by linarith, by linarith [hεA_lt, hrA₁.2]⟩, ⟨h1, h2⟩, rfl⟩⟩
    rw [himg]; exact isPreconnected_Ioo
  have hIooB_conn : IsConnected {r : Set.Ioo (-δB) δB | -εB < r.1 ∧ r.1 < 0} := by
    refine ⟨⟨⟨-(εB / 2), by constructor <;> linarith [hεB_pos, hεB_lt, hrB₁.2]⟩,
      by linarith [hεB_pos], neg_lt_zero.mpr (half_pos hεB_pos)⟩, ?_⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have himg : Subtype.val '' {r : Set.Ioo (-δB) δB | -εB < r.1 ∧ r.1 < 0} = Set.Ioo (-εB) 0 := by
      ext y; exact ⟨fun ⟨_, hr, h⟩ ↦ h ▸ hr,
        fun ⟨h1, h2⟩ ↦ ⟨⟨y, by linarith [hεB_lt, hrB₁.2], by linarith⟩, ⟨h1, h2⟩, rfl⟩⟩
    rw [himg]; exact isPreconnected_Ioo
  have hHA_sdiff_conn : IsConnected (H_A \ Set.range P₁) :=
    hHA_sdiff_eq ▸
      ((Homeomorph.MappingClassGroup.isConnected_circle_sdiff_singleton 1).prod hIooA_conn).image
        eA heA.continuous.continuousOn
  have hHB_sdiff_conn : IsConnected (H_B \ Set.range P₁) :=
    hHB_sdiff_eq ▸
      ((Homeomorph.MappingClassGroup.isConnected_circle_sdiff_singleton 1).prod hIooB_conn).image
        eB heB.continuous.continuousOn
  have h1_cl : (1 : Circle) ∈ closure (({(1 : Circle)} : Set Circle)ᶜ) := by
    refine mem_closure_of_tendsto (b := (atTop : Filter ℕ))
      (f := fun n : ℕ ↦ Circle.exp (1 / ((n : ℝ) + 1))) ?_ ?_
    · have htend0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have htend : Tendsto (fun n : ℕ ↦ Circle.exp (1 / ((n : ℝ) + 1))) atTop (𝓝 (Circle.exp 0)) :=
        (Circle.exp.continuous.tendsto 0).comp htend0
      rwa [Circle.exp_zero] at htend
    · refine Eventually.of_forall fun n h1 ↦ ?_
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hlt : 1 / ((n : ℝ) + 1) < 2 * Real.pi := by
        have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        linarith [Real.two_le_pi]
      rw [show (1 : Circle) = Circle.exp (2 * Real.pi * 0) by simp [Circle.exp_zero],
        show (1 / ((n : ℝ) + 1) : ℝ) = 2 * Real.pi * ((1 / ((n : ℝ) + 1)) / (2 * Real.pi)) by
          field_simp [Real.pi_ne_zero]] at h1
      obtain ⟨m, hm⟩ := circleExp2Pi_eq_iff.mp h1
      have hdiv_pos : (0 : ℝ) < (1 / ((n : ℝ) + 1)) / (2 * Real.pi) :=
        div_pos hpos (by positivity)
      have hdiv_lt : (1 / ((n : ℝ) + 1)) / (2 * Real.pi) < 1 :=
        (div_lt_one (by positivity)).mpr hlt
      have hm_eq : (m : ℝ) = (1 / ((n : ℝ) + 1)) / (2 * Real.pi) := by linarith
      have h0 : (0 : ℤ) < m := (Int.cast_lt (R := ℝ)).mp (by rw [hm_eq]; exact_mod_cast hdiv_pos)
      have h2 : m < (1 : ℤ) := (Int.cast_lt (R := ℝ)).mp (by rw [hm_eq]; exact_mod_cast hdiv_lt)
      omega
  have hHA_dense : H_A ⊆ closure (H_A \ Set.range P₁) := by
    rintro _ ⟨⟨u, r⟩, ⟨-, hr⟩, rfl⟩
    rw [hHA_sdiff_eq]
    have hcl : (u, r) ∈ closure (({(1 : Circle)} : Set Circle)ᶜ ×ˢ
        {r : Set.Ioo (-δA) δA | 0 < r.1 ∧ r.1 < εA}) := by
      rw [closure_prod_eq]
      exact ⟨if hu : u = 1 then hu ▸ h1_cl else subset_closure hu, subset_closure hr⟩
    exact image_closure_subset_closure_image heA.continuous ⟨(u, r), hcl, rfl⟩
  have hHB_dense : H_B ⊆ closure (H_B \ Set.range P₁) := by
    rintro _ ⟨⟨u, r⟩, ⟨-, hr⟩, rfl⟩
    rw [hHB_sdiff_eq]
    have hcl : (u, r) ∈ closure (({(1 : Circle)} : Set Circle)ᶜ ×ˢ
        {r : Set.Ioo (-δB) δB | -εB < r.1 ∧ r.1 < 0}) := by
      rw [closure_prod_eq]
      exact ⟨if hu : u = 1 then hu ▸ h1_cl else subset_closure hu, subset_closure hr⟩
    exact image_closure_subset_closure_image heB.continuous ⟨(u, r), hcl, rfl⟩
  have hV'_cov : U \ Set.range γ₀ ⊆ (U \ Set.range P₁) ∪ H_A ∪ H_B := by
    intro x ⟨hxU, hxγ⟩
    by_cases hxP : x ∈ Set.range P₁
    · obtain ⟨t, rfl⟩ := hxP
      have ht_not : t ∉ Set.Icc a₀ b₀ := fun ht_Icc ↦ hxγ <| by
        let s : I := ⟨((t : ℝ) - a₀) / ((b₀ : ℝ) - a₀),
          div_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr ht_Icc.1))
            (sub_nonneg.mpr (Subtype.coe_le_coe.mpr ha₀b₀.le)),
          (div_le_one (sub_pos.mpr (Subtype.coe_lt_coe.mpr ha₀b₀))).mpr
            (sub_le_sub_right (Subtype.coe_le_coe.mpr ht_Icc.2) _)⟩
        refine ⟨s, ?_⟩
        dsimp only [γ₀]
        rw [Path.coe_subpath, Function.comp_apply]
        congr 1; apply Subtype.ext
        change (1 - (s : ℝ)) * (a₀ : ℝ) + (s : ℝ) * (b₀ : ℝ) = (t : ℝ)
        have hba : (b₀ : ℝ) - a₀ ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr ha₀b₀.ne')
        dsimp only [s]; field_simp [hba]; ring
      have ht0 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun h0 ↦ by
        have ht0' : t = 0 := Subtype.ext h0.symm
        rw [ht0', P₁.source] at hxU; exact hU_dA hxU
      have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h1 ↦ by
        have ht1' : t = 1 := Subtype.ext h1
        rw [ht1', P₁.target] at hxU; exact hU_dB hxU
      simp only [Set.mem_Icc, not_and_or, not_le] at ht_not
      rcases ht_not with hlt | hgt
      · left; right
        have hle : (t : ℝ) ≤ 1 / 4 := by linarith [Subtype.coe_lt_coe.mpr hlt, ha₀_lt]
        rw [hP₁_init t hle]
        refine ⟨(1, ⟨4 * (t : ℝ) * rA₁, by constructor <;> nlinarith [t.2.1, hle, hrA₁.1, hrA₁.2]⟩),
          ⟨trivial, mul_pos (mul_pos (by norm_num) ht0) hrA₁.1, ?_⟩, rfl⟩
        have hlt' : (t : ℝ) < εA / (4 * rA₁) := hlt
        rwa [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * rA₁),
          show (t : ℝ) * (4 * rA₁) = 4 * (t : ℝ) * rA₁ by ring] at hlt'
      · right
        have hge : 1 / 2 ≤ (t : ℝ) := by linarith [Subtype.coe_lt_coe.mpr hgt, hb₀_gt]
        rw [hP₁_fin t hge]
        have hneg_r : -(2 * (1 - (t : ℝ)) * rB₁) < 0 :=
          neg_lt_zero.mpr (mul_pos (mul_pos (by norm_num) (by linarith)) hrB₁.1)
        refine ⟨(1, ⟨-(2 * (1 - (t : ℝ)) * rB₁),
          by constructor <;> nlinarith [t.2.2, hge, hrB₁.1, hrB₁.2]⟩),
          ⟨trivial, ?_, hneg_r⟩, rfl⟩
        have hgt' : 1 - εB / (2 * rB₁) < (t : ℝ) := hgt
        have hsub : 1 - (t : ℝ) < εB / (2 * rB₁) := by linarith
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * rB₁)] at hsub
        linarith
    · exact Or.inl (Or.inl ⟨hxU, hxP⟩)
  have hV_conn : IsConnected (U \ Set.range P₁) := by
    refine ⟨⟨hHA_sdiff_conn.nonempty.choose,
      ⟨hHA_sub_U hHA_sdiff_conn.nonempty.choose_spec.1,
       hHA_sdiff_conn.nonempty.choose_spec.2⟩⟩, ?_⟩
    intro O₁ O₂ hO₁ hO₂ hcov hne₁ hne₂
    by_contra hdisjV
    rw [Set.not_nonempty_iff_eq_empty] at hdisjV
    have hsub_side : ∀ {S : Set (HyperbolicSurface g hg)}, IsConnected S → S ⊆ U \ Set.range P₁ →
        S ⊆ O₁ ∨ S ⊆ O₂ := fun {S} hS hSV ↦ by
      by_cases h1 : (S ∩ O₁).Nonempty
      · left; intro z hz; by_contra hz1
        obtain ⟨w, hwS, hw1, hw2⟩ := hS.isPreconnected O₁ O₂ hO₁ hO₂ (hSV.trans hcov) h1
          ⟨z, hz, (hcov (hSV hz)).resolve_left hz1⟩
        have : w ∈ (U \ Set.range P₁) ∩ (O₁ ∩ O₂) := ⟨hSV hwS, hw1, hw2⟩
        rw [hdisjV] at this; exact this
      · right; intro z hz; exact (hcov (hSV hz)).resolve_left fun hz1 ↦ h1 ⟨z, hz, hz1⟩
    have hHA_subV : H_A \ Set.range P₁ ⊆ U \ Set.range P₁ := fun _ hz ↦ ⟨hHA_sub_U hz.1, hz.2⟩
    have hHB_subV : H_B \ Set.range P₁ ⊆ U \ Set.range P₁ := fun _ hz ↦ ⟨hHB_sub_U hz.1, hz.2⟩
    have hsideA := hsub_side hHA_sdiff_conn hHA_subV
    have hsideB := hsub_side hHB_sdiff_conn hHB_subV
    have hcl_disj : ∀ {H Oa Ob : Set (HyperbolicSurface g hg)},
        IsOpen Ob → H ⊆ closure (H \ Set.range P₁) → H \ Set.range P₁ ⊆ U \ Set.range P₁ →
        H \ Set.range P₁ ⊆ Oa → (U \ Set.range P₁) ∩ (Oa ∩ Ob) = ∅ →
        Disjoint H Ob := fun {H Oa Ob} hOb hd hHV hHOa hdisj' ↦
      Set.disjoint_left.mpr fun w hwH hwOb ↦ by
        obtain ⟨w', hw'Ob, hw's⟩ := mem_closure_iff.mp (hd hwH) Ob hOb hwOb
        have : w' ∈ (U \ Set.range P₁) ∩ (Oa ∩ Ob) := ⟨hHV hw's, hHOa hw's, hw'Ob⟩
        rw [hdisj'] at this; exact this
    have hdisjV' : (U \ Set.range P₁) ∩ (O₂ ∩ O₁) = ∅ := by rwa [Set.inter_comm O₂ O₁]
    have hH_disj : Disjoint H_A H_B := Set.disjoint_left.mpr fun _ ⟨_, _, ha⟩ ⟨_, _, hb⟩ ↦
      Set.disjoint_left.mp hdisj_e ⟨_, ha⟩ ⟨_, hb⟩
    let O₁' : Set (HyperbolicSurface g hg) :=
      O₁ ∪ (if H_A \ Set.range P₁ ⊆ O₁ then H_A else ∅) ∪
        (if H_B \ Set.range P₁ ⊆ O₁ then H_B else ∅)
    let O₂' : Set (HyperbolicSurface g hg) :=
      O₂ ∪ (if H_A \ Set.range P₁ ⊆ O₁ then ∅ else H_A) ∪
        (if H_B \ Set.range P₁ ⊆ O₁ then ∅ else H_B)
    have hO₁' : IsOpen O₁' :=
      (hO₁.union (by split_ifs <;> [exact hHA_open; exact isOpen_empty])).union
        (by split_ifs <;> [exact hHB_open; exact isOpen_empty])
    have hO₂' : IsOpen O₂' :=
      (hO₂.union (by split_ifs <;> [exact isOpen_empty; exact hHA_open])).union
        (by split_ifs <;> [exact isOpen_empty; exact hHB_open])
    have hcov' : U \ Set.range γ₀ ⊆ O₁' ∪ O₂' := fun z hz ↦ by
      rcases hV'_cov hz with (hzV | hzA) | hzB
      · rcases hcov hzV with h1 | h2
        · exact Or.inl (Or.inl (Or.inl h1))
        · exact Or.inr (Or.inl (Or.inl h2))
      · dsimp only [O₁', O₂']
        by_cases hA : H_A \ Set.range P₁ ⊆ O₁
        · exact Or.inl (Or.inl (Or.inr (by simp only [hA, ↓reduceIte]; exact hzA)))
        · exact Or.inr (Or.inl (Or.inr (by simp only [hA, ↓reduceIte]; exact hzA)))
      · dsimp only [O₁', O₂']
        by_cases hB : H_B \ Set.range P₁ ⊆ O₁
        · exact Or.inl (Or.inr (by simp only [hB, ↓reduceIte]; exact hzB))
        · exact Or.inr (Or.inr (by simp only [hB, ↓reduceIte]; exact hzB))
    have hV_sub_V' : U \ Set.range P₁ ⊆ U \ Set.range γ₀ := fun z ⟨hzU, hzP⟩ ↦
      ⟨hzU, fun hzγ ↦ by
        rw [show γ₀ = P₁.subpath a₀ b₀ from rfl, Path.range_subpath] at hzγ
        obtain ⟨u, -, hu⟩ := hzγ
        exact hzP ⟨u, hu⟩⟩
    obtain ⟨w, hwV', hw1', hw2'⟩ := hV'_conn.isPreconnected O₁' O₂' hO₁' hO₂' hcov'
      ⟨hne₁.choose, hV_sub_V' hne₁.choose_spec.1, Or.inl (Or.inl hne₁.choose_spec.2)⟩
      ⟨hne₂.choose, hV_sub_V' hne₂.choose_spec.1, Or.inl (Or.inl hne₂.choose_spec.2)⟩
    have hA_disj : ∀ h : H_A \ Set.range P₁ ⊆ O₁, Disjoint H_A O₂ :=
      fun h ↦ hcl_disj hO₂ hHA_dense hHA_subV h hdisjV
    have hA_disj' : ∀ h : ¬ H_A \ Set.range P₁ ⊆ O₁, Disjoint H_A O₁ :=
      fun h ↦ hcl_disj hO₁ hHA_dense hHA_subV (hsideA.resolve_left h) hdisjV'
    have hB_disj : ∀ h : H_B \ Set.range P₁ ⊆ O₁, Disjoint H_B O₂ :=
      fun h ↦ hcl_disj hO₂ hHB_dense hHB_subV h hdisjV
    have hB_disj' : ∀ h : ¬ H_B \ Set.range P₁ ⊆ O₁, Disjoint H_B O₁ :=
      fun h ↦ hcl_disj hO₁ hHB_dense hHB_subV (hsideB.resolve_left h) hdisjV'
    have hfin : w ∈ O₁ ∧ w ∈ O₂ → False := fun ⟨hw1, hw2⟩ ↦ by
      rcases hV'_cov hwV' with (hwV | hwA) | hwB
      · have : w ∈ (U \ Set.range P₁) ∩ (O₁ ∩ O₂) := ⟨hwV, hw1, hw2⟩
        rw [hdisjV] at this; exact this
      · by_cases hA1 : H_A \ Set.range P₁ ⊆ O₁
        · exact Set.disjoint_left.mp (hA_disj hA1) hwA hw2
        · exact Set.disjoint_left.mp (hA_disj' hA1) hwA hw1
      · by_cases hB1 : H_B \ Set.range P₁ ⊆ O₁
        · exact Set.disjoint_left.mp (hB_disj hB1) hwB hw2
        · exact Set.disjoint_left.mp (hB_disj' hB1) hwB hw1
    dsimp only [O₁', O₂'] at hw1' hw2'
    by_cases hA1 : H_A \ Set.range P₁ ⊆ O₁ <;> by_cases hB1 : H_B \ Set.range P₁ ⊆ O₁
    · simp only [hA1, hB1, ↓reduceIte, Set.union_empty] at hw1' hw2'
      rcases hw1' with (h1 | hA) | hB
      · exact hfin ⟨h1, hw2'⟩
      · exact Set.disjoint_left.mp (hA_disj hA1) hA hw2'
      · exact Set.disjoint_left.mp (hB_disj hB1) hB hw2'
    · simp only [hA1, hB1, ↓reduceIte, Set.union_empty] at hw1' hw2'
      rcases hw1' with h1 | hA <;> rcases hw2' with h2 | hB
      · exact hfin ⟨h1, h2⟩
      · exact Set.disjoint_left.mp (hB_disj' hB1) hB h1
      · exact Set.disjoint_left.mp (hA_disj hA1) hA h2
      · exact Set.disjoint_left.mp hH_disj hA hB
    · simp only [hA1, hB1, ↓reduceIte, Set.union_empty] at hw1' hw2'
      rcases hw1' with h1 | hB <;> rcases hw2' with h2 | hA
      · exact hfin ⟨h1, h2⟩
      · exact Set.disjoint_left.mp (hA_disj' hA1) hA h1
      · exact Set.disjoint_left.mp (hB_disj hB1) hB h2
      · exact Set.disjoint_left.mp hH_disj hA hB
    · simp only [hA1, hB1, ↓reduceIte, Set.union_empty] at hw1' hw2'
      rcases hw2' with (h2 | hA) | hB
      · exact hfin ⟨hw1', h2⟩
      · exact Set.disjoint_left.mp (hA_disj' hA1) hA hw1'
      · exact Set.disjoint_left.mp (hB_disj' hB1) hB hw1'
  refine ⟨hV_conn, εA / 2, εB / 2, half_pos hεA_pos, by linarith, half_pos hεB_pos, by linarith,
    ?_, ?_⟩
  · intro r hr
    refine ⟨hHA_sub 1 ⟨-r, by constructor <;> linarith [hr.1, hr.2, hεA_lt, hrA₁.2]⟩
      (by simp [hr.1.ne']), fun hP ↦ ?_⟩
    have hge := (heA_hit 1 ⟨-r, by constructor <;> linarith [hr.1, hr.2, hεA_lt, hrA₁.2]⟩
      (by simp only [abs_neg, abs_of_pos hr.1]; linarith [hr.2, hεA_pos]) hP).2
    linarith [hr.1]
  · intro r hr
    refine ⟨hHB_sub 1 ⟨r, by constructor <;> linarith [hr.1, hr.2, hεB_lt, hrB₁.2]⟩ hr.1.ne',
      fun hP ↦ ?_⟩
    have hle := (heB_hit 1 ⟨r, by constructor <;> linarith [hr.1, hr.2, hεB_lt, hrB₁.2]⟩
      (by simp only [abs_of_pos hr.1]; linarith [hr.2, hεB_pos]) hP).2
    linarith [hr.1]

/-- Every connected component of `U_big \ C` (where `U_big` is open and connected, and `C` is the
core circle of an open collar `e` inside `U_big`) meets at least one side `e (1, ±(δ / 2))`. -/
theorem exists_side_mem_connectedComponentIn_of_collar {g : ℕ} (hg : 2 ≤ g)
    {U_big C : Set (HyperbolicSurface g hg)} (hU_open : IsOpen U_big) (hU_conn : IsConnected U_big)
    (hC_closed : IsClosed C) {δ : ℝ} (hδ : 0 < δ)
    {e : Circle × Set.Ioo (-δ) δ → HyperbolicSurface g hg} (he : Topology.IsOpenEmbedding e)
    (he_sub : Set.range e ⊆ U_big)
    (he_core : e '' (Set.univ ×ˢ {⟨(0 : ℝ), neg_lt_zero.mpr hδ, hδ⟩}) = C)
    {x : HyperbolicSurface g hg} (hx : x ∈ U_big \ C) :
    e (1, ⟨δ / 2, by linarith, by linarith⟩) ∈ connectedComponentIn (U_big \ C) x ∨
    e (1, ⟨-(δ / 2), by linarith, by linarith⟩) ∈ connectedComponentIn (U_big \ C) x := by
  have : LocallyPathConnectedSpace (HyperbolicSurface g hg) :=
    locallyPathConnectedSpace_hyperbolicSurface hg
  have hUs_open : IsOpen (U_big \ C) := hU_open.sdiff hC_closed
  let W : Set (HyperbolicSurface g hg) := connectedComponentIn (U_big \ C) x
  have hW_sub : W ⊆ U_big \ C := connectedComponentIn_subset _ _
  have hW_open : IsOpen W := isOpen_connectedComponentIn_of_isOpen hUs_open hx
  have hRest_open : IsOpen ((U_big \ C) \ W) := isOpen_sdiff_connectedComponentIn_of_isOpen hUs_open
  by_contra hnone
  push Not at hnone
  let H_pos : Set (HyperbolicSurface g hg) := e '' (Set.univ ×ˢ {r : Set.Ioo (-δ) δ | 0 < r.1})
  let H_neg : Set (HyperbolicSurface g hg) := e '' (Set.univ ×ˢ {r : Set.Ioo (-δ) δ | r.1 < 0})
  have hH_sub : ∀ {s : Set (Set.Ioo (-δ) δ)}, (∀ r ∈ s, r.1 ≠ 0) →
      e '' (Set.univ ×ˢ s) ⊆ U_big \ C := by
    intro s hs _ hx
    obtain ⟨⟨u, r⟩, ⟨-, hr⟩, rfl⟩ := hx
    refine ⟨he_sub ⟨(u, r), rfl⟩, fun hC ↦ ?_⟩
    rw [← he_core] at hC
    obtain ⟨⟨u', r'⟩, ⟨-, hr'⟩, heq⟩ := hC
    have hrr := congrArg (fun p : Circle × Set.Ioo (-δ) δ ↦ p.2.1) (he.injective heq)
    exact hs r hr (by rw [← hrr, hr'])
  have hH_pos_sub : H_pos ⊆ U_big \ C := hH_sub fun _ hr ↦ hr.ne'
  have hH_neg_sub : H_neg ⊆ U_big \ C := hH_sub fun _ hr ↦ hr.ne
  have hH_pos_conn : IsPreconnected H_pos := by
    have hI : IsPreconnected {r : Set.Ioo (-δ) δ | 0 < r.1} := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
      have himg : Subtype.val '' {r : Set.Ioo (-δ) δ | 0 < r.1} = Set.Ioo 0 δ := by
        ext y; exact ⟨fun ⟨r, hr, h⟩ ↦ h ▸ ⟨hr, r.2.2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨y, by linarith, h2⟩, h1, rfl⟩⟩
      rw [himg]; exact isPreconnected_Ioo
    exact (isPreconnected_univ.prod hI).image e he.continuous.continuousOn
  have hH_neg_conn : IsPreconnected H_neg := by
    have hI : IsPreconnected {r : Set.Ioo (-δ) δ | r.1 < 0} := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
      have himg : Subtype.val '' {r : Set.Ioo (-δ) δ | r.1 < 0} = Set.Ioo (-δ) 0 := by
        ext y; exact ⟨fun ⟨r, hr, h⟩ ↦ h ▸ ⟨r.2.1, hr⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨y, h1, by linarith⟩, h2, rfl⟩⟩
      rw [himg]; exact isPreconnected_Ioo
    exact (isPreconnected_univ.prod hI).image e he.continuous.continuousOn
  have hH_pos_disj : Disjoint H_pos W := Set.disjoint_left.mpr fun z hzH hzW ↦
    hnone.1 <| (connectedComponentIn_eq hzW) ▸
      hH_pos_conn.subset_connectedComponentIn hzH hH_pos_sub
        ⟨(1, ⟨δ / 2, by linarith, by linarith⟩), ⟨trivial, half_pos hδ⟩, rfl⟩
  have hH_neg_disj : Disjoint H_neg W := Set.disjoint_left.mpr fun z hzH hzW ↦
    hnone.2 <| (connectedComponentIn_eq hzW) ▸
      hH_neg_conn.subset_connectedComponentIn hzH hH_neg_sub
        ⟨(1, ⟨-(δ / 2), by linarith, by linarith⟩), ⟨trivial, neg_lt_zero.mpr (half_pos hδ)⟩, rfl⟩
  have heq_open : ((U_big \ C) \ W) ∪ C = ((U_big \ C) \ W) ∪ Set.range e := by
    ext z; constructor
    · rintro (hz | hzC)
      · exact Or.inl hz
      · rw [← he_core] at hzC; obtain ⟨q, -, rfl⟩ := hzC; exact Or.inr ⟨q, rfl⟩
    · rintro (hz | ⟨⟨u, r⟩, rfl⟩)
      · exact Or.inl hz
      · rcases lt_trichotomy r.1 0 with hlt | h0 | hgt
        · exact Or.inl ⟨hH_neg_sub ⟨(u, r), ⟨trivial, hlt⟩, rfl⟩,
            Set.disjoint_left.mp hH_neg_disj ⟨(u, r), ⟨trivial, hlt⟩, rfl⟩⟩
        · exact Or.inr (he_core ▸ ⟨(u, r), ⟨trivial, Subtype.ext h0⟩, rfl⟩)
        · exact Or.inl ⟨hH_pos_sub ⟨(u, r), ⟨trivial, hgt⟩, rfl⟩,
            Set.disjoint_left.mp hH_pos_disj ⟨(u, r), ⟨trivial, hgt⟩, rfl⟩⟩
  have hcov : U_big ⊆ W ∪ (((U_big \ C) \ W) ∪ C) := fun z hz ↦ by
    by_cases hzC : z ∈ C
    · exact Or.inr (Or.inr hzC)
    · by_cases hzW : z ∈ W
      · exact Or.inl hzW
      · exact Or.inr (Or.inl ⟨⟨hz, hzC⟩, hzW⟩)
  obtain ⟨w, -, hwW, hw2⟩ := hU_conn.isPreconnected W (((U_big \ C) \ W) ∪ C)
    hW_open (heq_open ▸ hRest_open.union he.isOpen_range) hcov
    ⟨x, hx.1, mem_connectedComponentIn hx⟩
    ⟨e (1, ⟨0, neg_lt_zero.mpr hδ, hδ⟩), he_sub ⟨_, rfl⟩,
      Or.inr (he_core ▸ ⟨(1, ⟨0, neg_lt_zero.mpr hδ, hδ⟩), ⟨trivial, rfl⟩, rfl⟩)⟩
  rcases hw2 with hwR | hwC
  · exact hwR.2 hwW
  · exact (hW_sub hwW).2 hwC

end TopologicalSpace
