module

public import PaperLib.Topology.SurfaceMappingClass.PlanarVertexSpokes

import PaperLib.Topology.JordanCurve.ThetaCurve.Crosscut
import PaperLib.Topology.Path.Arc
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve

/-!
# Cyclic Sector Decomposition Around High-Degree Boundary Vertices

This module analyzes the cyclic sectors formed by the incident edges around any boundary vertex
`v ∈ D.graph.verts` of degree `> 2` in a `PlanarDomain D`. Using the shortcutting curve and radial
spokes from `PlanarVertexSpokes` together with theta-curve crosscut splittings, we show that the
sectors around `v` alternate between lying inside and outside `D.region`.

## Main results
- `Homeomorph.MappingClassGroup.PlanarDomain.exists_corner_sector`: proves `4 ≤ D.graph.degree v`
  for any boundary vertex `v` of degree `> 2` and extracts a corner sector Jordan curve `S_sec`
  bounded by initial segments of two adjacent incident edges and a short boundary arc, together
  with one-sided open neighborhoods of both bounding edge segments and `v ∈ closure (D.region \
  filledHull S_sec)`.
-/

open Bornology Function Metric Set Topology
open scoped unitInterval Real

namespace Homeomorph.MappingClassGroup

/-! ### 1. Periodic Circle Parametrization and Directed Subarcs -/

private noncomputable def vCircleParam {C : Set ℂ} (e : C ≃ₜ Circle) (s : ℝ) : ℂ :=
  (e.symm (Circle.exp (2 * π * s)) : ℂ)

private lemma continuous_vCircleParam {C : Set ℂ} (e : C ≃ₜ Circle) :
    Continuous (vCircleParam e) :=
  continuous_subtype_val.comp (e.symm.continuous.comp
    (Circle.exp.continuous.comp (continuous_const.mul continuous_id)))

private lemma vCircleParam_mem {C : Set ℂ} (e : C ≃ₜ Circle) (s : ℝ) :
    vCircleParam e s ∈ C := (e.symm _).2

private lemma vCircleParam_add_one {C : Set ℂ} (e : C ≃ₜ Circle) (s : ℝ) :
    vCircleParam e (s + 1) = vCircleParam e s := by
  simp only [vCircleParam, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]

private lemma vCircleParam_eq_iff {C : Set ℂ} (e : C ≃ₜ Circle) (s t : ℝ) :
    vCircleParam e s = vCircleParam e t ↔ ∃ n : ℤ, s - t = n := by
  simp only [vCircleParam, Subtype.val_inj, e.symm.injective.eq_iff, Circle.exp_eq_exp]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
    exact mul_left_cancel₀ h2pi (by linarith)
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    calc 2 * π * s = 2 * π * (t + n) := by congr 1; linarith
      _ = 2 * π * t + n * (2 * π) := by ring

private lemma vCircleParam_image_Ico {C : Set ℂ} (e : C ≃ₜ Circle) (a : ℝ) :
    vCircleParam e '' Ico a (a + 1) = C := by
  refine Subset.antisymm (by rintro _ ⟨s, -, rfl⟩; exact vCircleParam_mem e s) fun z hz ↦ ?_
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (e ⟨z, hz⟩)
  let t := θ / (2 * π)
  let n : ℤ := ⌊t - a⌋
  refine ⟨t - n, ⟨?_, ?_⟩, ?_⟩
  · have : (n : ℝ) ≤ t - a := Int.floor_le (t - a); linarith
  · have : t - a < (n : ℝ) + 1 := Int.lt_floor_add_one (t - a); linarith
  · have hEq : vCircleParam e (t - n) = vCircleParam e t :=
      (vCircleParam_eq_iff e (t - n) t).mpr ⟨-n, by push_cast; ring⟩
    rw [hEq]
    change (e.symm (Circle.exp (2 * π * (θ / (2 * π)))) : ℂ) = z
    rw [mul_div_cancel₀ _ (by positivity), hθ]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨z, hz⟩)

private noncomputable def vCircleArc {C : Set ℂ} (e : C ≃ₜ Circle) (a b : ℝ) :
    Path (vCircleParam e a) (vCircleParam e b) where
  toFun t := vCircleParam e (a + (t : ℝ) * (b - a))
  continuous_toFun := (continuous_vCircleParam e).comp
    (continuous_const.add (continuous_subtype_val.mul continuous_const))
  source' := by simp
  target' := by simp

private lemma injective_vCircleArc {C : Set ℂ} (e : C ≃ₜ Circle) {a b : ℝ}
    (hab : a < b) (hba : b < a + 1) : Injective (vCircleArc e a b) := fun s t hEq ↦ by
  obtain ⟨n, hn⟩ := (vCircleParam_eq_iff e _ _).mp hEq
  have hdiff : |(a + (s : ℝ) * (b - a)) - (a + (t : ℝ) * (b - a))| < 1 := by
    have h1 : (a + (s : ℝ) * (b - a)) - (a + (t : ℝ) * (b - a)) =
        ((s : ℝ) - (t : ℝ)) * (b - a) := by ring
    rw [h1, abs_mul, abs_of_pos (sub_pos.mpr hab)]
    have hst : |(s : ℝ) - (t : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [s.2.1, s.2.2, t.2.1, t.2.2]
    nlinarith [sub_pos.mpr hab]
  rw [hn] at hdiff
  have hn0 : n = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs (by exact_mod_cast hne)
    linarith
  rw [hn0, Int.cast_zero] at hn
  exact Subtype.ext (mul_right_cancel₀ (sub_pos.mpr hab).ne' (by linarith))

private lemma range_vCircleArc {C : Set ℂ} (e : C ≃ₜ Circle) {a b : ℝ} (hab : a < b) :
    range (vCircleArc e a b) = vCircleParam e '' Icc a b := by
  ext z; constructor
  · rintro ⟨t, rfl⟩
    exact ⟨a + (t : ℝ) * (b - a),
      ⟨by nlinarith [t.2.1, sub_pos.mpr hab], by nlinarith [t.2.2, sub_pos.mpr hab]⟩, rfl⟩
  · rintro ⟨s, ⟨hsa, hsb⟩, rfl⟩
    let tv : ℝ := (s - a) / (b - a)
    have htv : tv ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) (sub_pos.mpr hab).le,
        (div_le_one (sub_pos.mpr hab)).mpr (by linarith)⟩
    refine ⟨⟨tv, htv⟩, ?_⟩
    change vCircleParam e (a + tv * (b - a)) = vCircleParam e s
    congr 1; dsimp only [tv]; rw [div_mul_cancel₀ _ (sub_pos.mpr hab).ne']; ring

private lemma vCircleParam_Icc_union {C : Set ℂ} (e : C ≃ₜ Circle) {a b : ℝ} :
    vCircleParam e '' Icc a b ∪ vCircleParam e '' Icc b (a + 1) = C := by
  refine Subset.antisymm (union_subset
    (by rintro _ ⟨s, -, rfl⟩; exact vCircleParam_mem e s)
    (by rintro _ ⟨s, -, rfl⟩; exact vCircleParam_mem e s)) fun z hz ↦ ?_
  obtain ⟨s, ⟨hsa, hsb⟩, rfl⟩ := (vCircleParam_image_Ico e a).symm.subset hz
  by_cases h : s ≤ b
  · exact Or.inl ⟨s, ⟨hsa, h⟩, rfl⟩
  · exact Or.inr ⟨s, ⟨(not_le.mp h).le, hsb.le⟩, rfl⟩

private lemma vCircleParam_Icc_inter {C : Set ℂ} (e : C ≃ₜ Circle) {a b : ℝ}
    (hab : a < b) (hba : b < a + 1) :
    vCircleParam e '' Icc a b ∩ vCircleParam e '' Icc b (a + 1) =
      {vCircleParam e a, vCircleParam e b} := by
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨⟨s, ⟨hsa, hsb⟩, rfl⟩, ⟨t, ⟨htb, hta⟩, ht⟩⟩
    obtain ⟨n, hn⟩ := (vCircleParam_eq_iff e s t).mp ht.symm
    have hlt : -1 ≤ s - t ∧ s - t ≤ 0 := ⟨by linarith, by linarith⟩
    rw [hn] at hlt
    have hn_cases : n = 0 ∨ n = -1 := by
      have h1 : (-1 : ℤ) ≤ n := by exact_mod_cast hlt.1
      have h2 : n ≤ 0 := by exact_mod_cast hlt.2
      omega
    rcases hn_cases with rfl | rfl
    · have hst : s = b := by linarith [show (s : ℝ) - t = 0 by simpa using hn]
      exact Or.inr (hst ▸ rfl)
    · have hst : s = a := by linarith [show (s : ℝ) - t = -1 by simpa using hn]
      exact Or.inl (hst ▸ rfl)
  · rintro z (rfl | rfl)
    · exact ⟨⟨a, ⟨le_rfl, hab.le⟩, rfl⟩, ⟨a + 1, ⟨hba.le, le_rfl⟩, vCircleParam_add_one e a⟩⟩
    · exact ⟨⟨b, ⟨hab.le, le_rfl⟩, rfl⟩, ⟨b, ⟨le_rfl, hba.le⟩, rfl⟩⟩

private lemma vCircleParam_Icc_inter_adj {C : Set ℂ} (e : C ≃ₜ Circle) {a b c : ℝ}
    (hab : a < b) (hbc : b < c) (hca : c < a + 1) :
    vCircleParam e '' Icc a b ∩ vCircleParam e '' Icc b c = {vCircleParam e b} := by
  refine Subset.antisymm ?_
    (singleton_subset_iff.mpr ⟨⟨b, ⟨hab.le, le_rfl⟩, rfl⟩, ⟨b, ⟨le_rfl, hbc.le⟩, rfl⟩⟩)
  rintro z ⟨⟨s, ⟨hsa, hsb⟩, rfl⟩, ⟨t, ⟨htb, htc⟩, ht⟩⟩
  obtain ⟨n, hn⟩ := (vCircleParam_eq_iff e s t).mp ht.symm
  have h1 : -1 < s - t := by linarith
  have h2 : s - t ≤ 0 := by linarith
  rw [hn] at h1 h2
  have hn0 : n = 0 := by
    have hi1 : (-1 : ℤ) < n := by exact_mod_cast h1
    have hi2 : n ≤ 0 := by exact_mod_cast h2
    omega
  rw [hn0, Int.cast_zero] at hn
  have hsb' : s = b := by linarith
  exact hsb' ▸ mem_singleton_iff.mpr rfl

/-! ### 2. Finite Cyclic Order Helpers -/

private lemma exists_strictMono_perm {d : ℕ} {f : Fin d → ℝ} (hf : Injective f) :
    ∃ perm : Equiv.Perm (Fin d), StrictMono (f ∘ perm) := by
  classical
  let S : Finset ℝ := Finset.univ.image f
  have hcard : S.card = d := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  let iso : Fin d ≃o S := S.orderIsoOfFin hcard
  have hex : ∀ k : Fin d, ∃ i : Fin d, f i = (iso k).1 := fun k ↦ by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (iso k).2
    exact ⟨i, hi⟩
  choose g hg using hex
  have hg_inj : Injective g := fun a b hEq ↦
    iso.injective (Subtype.ext ((hg a).symm.trans ((congrArg f hEq).trans (hg b))))
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj), fun a b hab ↦ ?_⟩
  change f (g a) < f (g b)
  rw [hg a, hg b]; exact iso.strictMono hab

private def cStep (d : ℕ) (hd : 0 < d) (k : Fin d) : Fin d :=
  ⟨(k.1 + 1) % d, Nat.mod_lt _ hd⟩

private lemma cStep_ne_self {d : ℕ} (hd : 2 ≤ d) (k : Fin d) :
    cStep d (by omega) k ≠ k := by
  intro h; have := congrArg Fin.val h; dsimp only [cStep] at this
  by_cases hlt : k.1 + 1 < d
  · rw [Nat.mod_eq_of_lt hlt] at this; omega
  · have hEq : k.1 + 1 = d := by omega
    rw [hEq, Nat.mod_self] at this; omega

private lemma cStep_two_val {d : ℕ} (hd : 0 < d) (k : Fin d) :
    (cStep d hd (cStep d hd k)).1 = (k.1 + 2) % d := by
  simp only [cStep, Nat.mod_add_mod, add_assoc]

private lemma cStep_three_val {d : ℕ} (hd : 0 < d) (k : Fin d) :
    (cStep d hd (cStep d hd (cStep d hd k))).1 = (k.1 + 3) % d := by
  simp only [cStep, Nat.mod_add_mod, add_assoc]; rfl

private lemma mod_add_ne_self {d m : ℕ} (k : Fin d) (hm : 0 < m) (hmd : m < d) :
    (k.1 + m) % d ≠ k.1 := by
  have hk : k.1 < d := k.2
  by_cases hlt : k.1 + m < d
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · have hsub : k.1 + m - d < d := by omega
    have hEq : (k.1 + m) % d = k.1 + m - d := by
      have hsum : k.1 + m = (k.1 + m - d) + d := by omega
      conv_lhs => rw [hsum]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
    rw [hEq]; omega

private lemma even_of_alternating_fin {d : ℕ} (hd : 0 < d) (P : Fin d → Prop)
    (halt : ∀ k : Fin d, P (cStep d hd k) ↔ ¬ P k) : Even d := by
  have hstep : ∀ n : ℕ, (hn : n < d) →
      (P ⟨n, hn⟩ ↔ if Even n then P ⟨0, hd⟩ else ¬ P ⟨0, hd⟩) := by
    intro n; induction n with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm' : m < d := by omega
      have hcm : cStep d hd ⟨m, hm'⟩ = ⟨m + 1, hm⟩ := Fin.ext (Nat.mod_eq_of_lt hm)
      rw [← hcm, halt, ih hm']
      by_cases he : Even m <;> simp [he, Nat.even_add_one]
  by_contra hodd
  have hlast : cStep d hd ⟨d - 1, by omega⟩ = ⟨0, hd⟩ :=
    Fin.ext (by dsimp only [cStep]; rw [Nat.sub_add_cancel hd, Nat.mod_self])
  have h1 := halt ⟨d - 1, by omega⟩
  rw [hlast] at h1
  have h2 := hstep (d - 1) (by omega)
  have heven_pred : Even (d - 1) := by
    rcases Nat.not_even_iff_odd.mp hodd with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  simp only [heven_pred, ↓reduceIte] at h2
  tauto

private lemma subpath_zero_apply' {x y : ℂ} (γ : Path x y) (s t : I) :
    γ.subpath 0 s t = γ ⟨(t : ℝ) * (s : ℝ), mul_nonneg t.2.1 s.2.1,
      by nlinarith [t.2.1, t.2.2, s.2.1, s.2.2]⟩ := by
  have h : (γ.subpath 0 s) t = γ (Icc.convexComb (0 : I) s t) :=
    congrFun (Path.coe_subpath γ 0 s) t
  rw [h]; congr 1; apply Subtype.ext
  simp [Icc.coe_convexComb]

/-! ### 3. Corner Sector Extraction at Any Vertex of Degree > 2 -/

public section

/-- Around any boundary vertex `v ∈ D.graph.verts` of degree `> 2`, the degree is actually `≥ 4`,
and there exist two distinct incident edges `e₁, e₂` parameterized away from `v` as `γ₁, γ₂`,
cutoff parameters `0 < u₁, u₂ < 1`, and a boundary arc `arc` forming a sector Jordan curve `S_sec`
whose inside lies in `D.region`, with open neighborhoods `N₁, N₂` of the initial edge segments
meeting `D.region` only inside `jordanInside S_sec`, and with `v ∈ closure (D.region \ filledHull
S_sec)`. -/
theorem PlanarDomain.exists_corner_sector (D : PlanarDomain) {v : ℂ} (hv : v ∈ D.graph.verts)
    (hd : 2 < D.graph.degree v) :
    4 ≤ D.graph.degree v ∧
    ∃ (dst₁ dst₂ : ℂ) (γ₁ : Path v dst₁) (γ₂ : Path v dst₂) (u₁ u₂ : I)
      (arc : Path (γ₁ u₁) (γ₂ u₂)),
      Injective γ₁ ∧ Injective γ₂ ∧ Injective arc ∧
      range γ₁ ∈ D.graph.edges ∧ range γ₂ ∈ D.graph.edges ∧ range γ₁ ≠ range γ₂ ∧
      dst₁ ∈ D.graph.verts ∧ dst₂ ∈ D.graph.verts ∧ dst₁ ≠ v ∧ dst₂ ≠ v ∧
      range γ₁ ∩ (D.graph.verts : Set ℂ) = {v, dst₁} ∧
      range γ₂ ∩ (D.graph.verts : Set ℂ) = {v, dst₂} ∧
      (0 : I) < u₁ ∧ u₁ < 1 ∧ (0 : I) < u₂ ∧ u₂ < 1 ∧
      range (γ₁.subpath 0 u₁) ∩ range arc = {γ₁ u₁} ∧
      range (γ₂.subpath 0 u₂) ∩ range arc = {γ₂ u₂} ∧
      range (γ₁.subpath 0 u₁) ∩ range (γ₂.subpath 0 u₂) = {v} ∧
      let S_sec := range (γ₁.subpath 0 u₁) ∪ range arc ∪ range (γ₂.subpath 0 u₂)
      TauCeti.IsJordanCurve S_sec ∧
      TauCeti.jordanInside S_sec ⊆ D.region ∧
      v ∈ closure (D.region \ TauCeti.filledHull S_sec) ∧
      (∃ N₁, IsOpen N₁ ∧ (γ₁ '' Ioo (0 : I) u₁) ⊆ N₁ ∧
        N₁ ∩ D.region ⊆ TauCeti.jordanInside S_sec) ∧
      (∃ N₂, IsOpen N₂ ∧ (γ₂ '' Ioo (0 : I) u₂) ⊆ N₂ ∧
        N₂ ∩ D.region ⊆ TauCeti.jordanInside S_sec) := by
  classical
  set d := D.graph.degree v
  have hd3 : 3 ≤ d := hd
  have hd0 : 0 < d := by omega
  obtain ⟨dst, e, P', u, he_inj, he_edges, he_verts, he_ne, hP', hvP', hu_bounds,
      he_uP', hP'_in, hsp_disj, hsp_P', hjord_loc⟩ := D.exists_vertex_spokes hv
  -- Sort the `d` spoke tips `e i (u i) ∈ P'` in strictly increasing cyclic order on `P'`.
  obtain ⟨eP⟩ := TauCeti.isJordanCurve_iff.mp hP'
  have hθ_ex : ∀ i : Fin d, ∃ t ∈ Ico (0 : ℝ) 1, vCircleParam eP t = e i (u i) := fun i ↦ by
    simpa using (vCircleParam_image_Ico eP 0).symm.subset (he_uP' i)
  choose θ_raw hθ_raw_mem hθ_raw_eq using hθ_ex
  have hx_inj : Injective (fun i : Fin d ↦ e i (u i)) := fun i j hEq ↦ by
    dsimp only at hEq
    by_contra hij
    have hmem : e i (u i) ∈ range ((e i).subpath 0 (u i)) ∩ range ((e j).subpath 0 (u j)) := by
      refine ⟨?_, ?_⟩
      · rw [Path.range_subpath, Set.uIcc_of_le (show (0 : I) ≤ u i from (u i).2.1)]
        exact ⟨u i, ⟨(u i).2.1, le_rfl⟩, rfl⟩
      · rw [hEq, Path.range_subpath, Set.uIcc_of_le (show (0 : I) ≤ u j from (u j).2.1)]
        exact ⟨u j, ⟨(u j).2.1, le_rfl⟩, rfl⟩
    rw [hsp_disj hij, mem_singleton_iff] at hmem
    exact (TauCeti.mem_jordanInside_iff.mp hvP').2 (hmem ▸ he_uP' i)
  have hθ_raw_inj : Injective θ_raw := fun i j hEq ↦
    hx_inj ((hθ_raw_eq i).symm.trans ((congrArg (vCircleParam eP) hEq).trans (hθ_raw_eq j)))
  obtain ⟨perm, hθ_strict'⟩ := exists_strictMono_perm hθ_raw_inj
  let θ : Fin d → ℝ := θ_raw ∘ perm
  have hθ_strict : StrictMono θ := hθ_strict'
  have hθ_mem : ∀ k, θ k ∈ Ico (0 : ℝ) 1 := fun k ↦ hθ_raw_mem (perm k)
  let sp : ∀ k : Fin d, Path v (vCircleParam eP (θ k)) := fun k ↦
    ((e (perm k)).subpath 0 (u (perm k))).cast (e (perm k)).source.symm (hθ_raw_eq (perm k))
  have hsp_inj : ∀ k, Injective (sp k) := fun k ↦
    (Path.injective_subpath_iff (he_inj (perm k)) 0 (u (perm k))).mpr (hu_bounds (perm k)).1.ne
  have hsp_range : ∀ k, range (sp k) = range ((e (perm k)).subpath 0 (u (perm k))) := fun _ ↦ rfl
  have hsp_Ioo_eq : ∀ k, sp k '' Ioo (0 : I) 1 = e (perm k) '' Ioo (0 : I) (u (perm k)) := by
    intro k; ext z; constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      change (e (perm k)).subpath 0 (u (perm k)) t ∈ _
      rw [subpath_zero_apply']
      have hu_pos : (0 : ℝ) < (u (perm k) : ℝ) := (hu_bounds (perm k)).1
      exact ⟨_, ⟨Subtype.mk_lt_mk.mpr (mul_pos ht0 hu_pos),
        Subtype.mk_lt_mk.mpr (by nlinarith [ht1.le, show (t : ℝ) < 1 from ht1])⟩, rfl⟩
    · rintro ⟨t, ⟨ht0, htu⟩, rfl⟩
      have hu_pos : (0 : ℝ) < (u (perm k) : ℝ) := (hu_bounds (perm k)).1
      have htv : (t : ℝ) / (u (perm k) : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg t.2.1 hu_pos.le, (div_le_one hu_pos).mpr htu.le⟩
      refine ⟨⟨(t : ℝ) / (u (perm k) : ℝ), htv⟩,
        ⟨Subtype.mk_lt_mk.mpr (div_pos ht0 hu_pos),
         Subtype.mk_lt_mk.mpr ((div_lt_one hu_pos).mpr htu)⟩, ?_⟩
      change (e (perm k)).subpath 0 (u (perm k)) _ = _
      rw [subpath_zero_apply']; congr 1; apply Subtype.ext
      exact div_mul_cancel₀ _ hu_pos.ne'
  have hsp_Ioo_in : ∀ k, sp k '' Ioo (0 : I) 1 ⊆ TauCeti.jordanInside P' := fun k z hz ↦ by
    rw [hsp_Ioo_eq k] at hz
    rcases hz with ⟨t, ⟨ht0, htu⟩, rfl⟩
    exact hP'_in (perm k) ⟨t, ⟨ht0.le, htu⟩, rfl⟩
  have hsp_disj' : Pairwise fun k l ↦ range (sp k) ∩ range (sp l) = {v} := fun k l hkl ↦
    hsp_disj (perm.injective.ne hkl)
  have hsp_P'_eq : ∀ k, range (sp k) ∩ P' = {vCircleParam eP (θ k)} := fun k ↦ by
    rw [hsp_range k, hsp_P' (perm k)]
    exact congrArg singleton (hθ_raw_eq (perm k)).symm
  -- Directed boundary arc between any two distinct indices `a ≠ b`.
  let endAng (a b : Fin d) : ℝ := if a.1 < b.1 then θ b else θ b + 1
  have hendAng_gt : ∀ {a b : Fin d}, a ≠ b → θ a < endAng a b := fun {a b} hab ↦ by
    dsimp only [endAng]; split_ifs with h
    · exact hθ_strict h
    · linarith [(hθ_mem a).2, (hθ_mem b).1]
  have hendAng_lt : ∀ {a b : Fin d}, a ≠ b → endAng a b < θ a + 1 := fun {a b} hab ↦ by
    dsimp only [endAng]; split_ifs with h
    · linarith [(hθ_mem a).1, (hθ_mem b).2]
    · have hlt : b < a := lt_of_le_of_ne (not_lt.mp h) hab.symm
      linarith [hθ_strict hlt]
  have hvCircle_endAng : ∀ a b : Fin d,
      vCircleParam eP (endAng a b) = vCircleParam eP (θ b) := fun a b ↦ by
    dsimp only [endAng]; split_ifs with h
    · rfl
    · exact vCircleParam_add_one eP (θ b)
  let arcPair (a b : Fin d) : Path (vCircleParam eP (θ a)) (vCircleParam eP (θ b)) :=
    (vCircleArc eP (θ a) (endAng a b)).cast rfl (hvCircle_endAng a b).symm
  have harcPair_inj : ∀ {a b : Fin d}, a ≠ b → Injective (arcPair a b) := fun hab ↦
    injective_vCircleArc eP (hendAng_gt hab) (hendAng_lt hab)
  have harcPair_range : ∀ {a b : Fin d}, a ≠ b →
      range (arcPair a b) = vCircleParam eP '' Icc (θ a) (endAng a b) := fun hab ↦
    range_vCircleArc eP (hendAng_gt hab)
  have hIcc_shift : ∀ {r₁ r₂ : ℝ},
      vCircleParam eP '' Icc (r₁ + 1) (r₂ + 1) = vCircleParam eP '' Icc r₁ r₂ := by
    intro r₁ r₂; ext z; constructor
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
      exact ⟨t - 1, ⟨by linarith, by linarith⟩,
        by rw [← vCircleParam_add_one eP (t - 1), sub_add_cancel]⟩
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
      exact ⟨t + 1, ⟨by linarith, by linarith⟩, vCircleParam_add_one eP t⟩
  have harcPair_union : ∀ {a b : Fin d}, a ≠ b →
      range (arcPair a b) ∪ range (arcPair b a) = P' := fun {a b} hab ↦ by
    rw [harcPair_range hab, harcPair_range hab.symm]
    dsimp only [endAng]
    by_cases h : a.1 < b.1
    · have h' : ¬ b.1 < a.1 := not_lt.mpr h.le
      simp only [h, h', ↓reduceIte]
      exact vCircleParam_Icc_union eP
    · have h' : b.1 < a.1 := lt_of_le_of_ne (not_lt.mp h) (fun hEq ↦ hab (Fin.ext hEq.symm))
      simp only [h, h', ↓reduceIte]
      rw [union_comm]
      exact vCircleParam_Icc_union eP
  have harcPair_inter : ∀ {a b : Fin d}, a ≠ b →
      range (arcPair a b) ∩ range (arcPair b a) =
        {vCircleParam eP (θ a), vCircleParam eP (θ b)} := fun {a b} hab ↦ by
    rw [harcPair_range hab, harcPair_range hab.symm]
    dsimp only [endAng]
    by_cases h : a.1 < b.1
    · have h' : ¬ b.1 < a.1 := not_lt.mpr h.le
      simp only [h, h', ↓reduceIte]
      exact vCircleParam_Icc_inter eP (hθ_strict h) (by linarith [(hθ_mem a).1, (hθ_mem b).2])
    · have h' : b.1 < a.1 := lt_of_le_of_ne (not_lt.mp h) (fun hEq ↦ hab (Fin.ext hEq.symm))
      simp only [h, h', ↓reduceIte]
      rw [inter_comm, Set.pair_comm]
      exact vCircleParam_Icc_inter eP (hθ_strict h') (by linarith [(hθ_mem b).1, (hθ_mem a).2])
  -- Characterization of which spoke tips belong to `range (arcPair a b)`.
  have htip_mem_arcPair : ∀ {a b j : Fin d}, a ≠ b →
      (vCircleParam eP (θ j) ∈ range (arcPair a b) ↔
        if a.1 < b.1 then a.1 ≤ j.1 ∧ j.1 ≤ b.1 else a.1 ≤ j.1 ∨ j.1 ≤ b.1) := by
    intro a b j hab
    rw [harcPair_range hab]; dsimp only [endAng]
    split_ifs with h
    · constructor
      · rintro ⟨t, ⟨ht1, ht2⟩, ht⟩
        obtain ⟨n, hn⟩ := (vCircleParam_eq_iff eP (θ j) t).mp ht.symm
        have hlt1 : -1 < θ j - t := by linarith [(hθ_mem j).1, (hθ_mem b).2]
        have hlt2 : θ j - t < 1 := by linarith [(hθ_mem j).2, (hθ_mem a).1]
        rw [hn] at hlt1 hlt2
        have hn0 : n = 0 := by
          have i1 : (-1 : ℤ) < n := by exact_mod_cast hlt1
          have i2 : n < 1 := by exact_mod_cast hlt2
          omega
        rw [hn0, Int.cast_zero] at hn
        have hEq : θ j = t := by linarith
        exact ⟨hθ_strict.le_iff_le.mp (hEq ▸ ht1), hθ_strict.le_iff_le.mp (hEq ▸ ht2)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨θ j, ⟨hθ_strict.monotone h1, hθ_strict.monotone h2⟩, rfl⟩
    · constructor
      · rintro ⟨t, ⟨ht1, ht2⟩, ht⟩
        obtain ⟨n, hn⟩ := (vCircleParam_eq_iff eP (θ j) t).mp ht.symm
        have hlt1 : -2 < θ j - t := by linarith [(hθ_mem j).1, (hθ_mem b).2]
        have hlt2 : θ j - t < 1 := by linarith [(hθ_mem j).2, (hθ_mem a).1]
        rw [hn] at hlt1 hlt2
        have hn_cases : n = 0 ∨ n = -1 := by
          have i1 : (-2 : ℤ) < n := by exact_mod_cast hlt1
          have i2 : n < 1 := by exact_mod_cast hlt2
          omega
        rcases hn_cases with rfl | rfl
        · have hEq : θ j = t := by linarith [show θ j - t = 0 by simpa using hn]
          exact Or.inl (hθ_strict.le_iff_le.mp (hEq ▸ ht1))
        · have hEq : θ j + 1 = t := by linarith [show θ j - t = -1 by simpa using hn]
          exact Or.inr (hθ_strict.le_iff_le.mp (by linarith))
      · rintro (h1 | h2)
        · exact ⟨θ j, ⟨hθ_strict.monotone h1, by linarith [(hθ_mem j).2, (hθ_mem b).1]⟩, rfl⟩
        · exact ⟨θ j + 1, ⟨by linarith [(hθ_mem a).2, (hθ_mem j).1],
            by linarith [hθ_strict.monotone h2]⟩, vCircleParam_add_one eP (θ j)⟩
  -- For ANY distinct `a ≠ b`, the crosscut `(sp a).symm.trans (sp b)` splits `P'` into
  -- `secCurve a b` and `secCurve b a`.
  let secCurve (a b : Fin d) : Set ℂ :=
    range (arcPair a b) ∪ (range (sp a) ∪ range (sp b))
  have hsec_split : ∀ {a b : Fin d} (hab : a ≠ b),
      TauCeti.IsJordanCurve (secCurve a b) ∧
      TauCeti.IsJordanCurve (secCurve b a) ∧
      Disjoint (TauCeti.jordanInside (secCurve a b)) (TauCeti.jordanInside (secCurve b a)) ∧
      TauCeti.jordanInside P' \ (range (sp a) ∪ range (sp b)) =
        TauCeti.jordanInside (secCurve a b) ∪ TauCeti.jordanInside (secCurve b a) ∧
      TauCeti.filledHull (secCurve a b) ∩ TauCeti.filledHull (secCurve b a) =
        range (sp a) ∪ range (sp b) ∧
      TauCeti.filledHull (secCurve a b) ⊆ TauCeti.filledHull P' ∧
      TauCeti.jordanInside (secCurve a b) ⊆ TauCeti.jordanInside P' := by
    intro a b hab
    let cc : Path (vCircleParam eP (θ a)) (vCircleParam eP (θ b)) := (sp a).symm.trans (sp b)
    have hcc_range : range cc = range (sp a) ∪ range (sp b) := by
      simp only [cc, Path.trans_range, Path.symm_range]
    have hcc_inj : Injective cc :=
      injective_trans_of_inter_eq_singleton ((Path.injective_symm_iff _).mpr (hsp_inj a))
        (hsp_inj b) (by rw [Path.symm_range]; exact hsp_disj' hab)
    have hcc_P' : range cc ∩ P' = {vCircleParam eP (θ a), vCircleParam eP (θ b)} := by
      rw [hcc_range, union_inter_distrib_right, hsp_P'_eq a, hsp_P'_eq b]; rfl
    have hcc_int : cc '' Ioo (0 : I) 1 ⊆ TauCeti.jordanInside P' := by
      rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hne_a : cc t ≠ vCircleParam eP (θ a) :=
        fun h ↦ ht0.ne' (hcc_inj (h.trans cc.source.symm))
      have hne_b : cc t ≠ vCircleParam eP (θ b) := fun h ↦ ht1.ne (hcc_inj (h.trans cc.target.symm))
      have hmem : cc t ∈ range (sp a) ∪ range (sp b) := hcc_range ▸ mem_range_self t
      have hnotP' : cc t ∉ P' := fun hp ↦ by
        rcases hcc_P'.subset ⟨mem_range_self t, hp⟩ with hEq | hEq
        · exact hne_a hEq
        · exact hne_b hEq
      have hfill_sp : ∀ k, range (sp k) ⊆ TauCeti.filledHull P' := fun k ↦ by
        rintro _ ⟨s, rfl⟩
        by_cases hs1 : s = 1
        · subst hs1; rw [(sp k).target]; exact TauCeti.subset_filledHull (vCircleParam_mem eP (θ k))
        · have hs_lt : s < 1 := lt_of_le_of_ne s.2.2 hs1
          by_cases hs0 : s = 0
          · subst hs0; rw [(sp k).source]; exact TauCeti.jordanInside_subset_filledHull P' hvP'
          · exact TauCeti.jordanInside_subset_filledHull P'
              (hsp_Ioo_in k ⟨s, ⟨lt_of_le_of_ne s.2.1 (Ne.symm hs0), hs_lt⟩, rfl⟩)
      exact TauCeti.mem_jordanInside_iff.mpr
        ⟨hmem.elim (fun h ↦ hfill_sp a h) (fun h ↦ hfill_sp b h), hnotP'⟩
    have hcc_inter_arc : ∀ (α : Path (vCircleParam eP (θ a)) (vCircleParam eP (θ b))),
        range α ⊆ P' → range cc ∩ range α = {vCircleParam eP (θ a), vCircleParam eP (θ b)} := by
      intro α hα
      refine Subset.antisymm (fun z ⟨h1, h2⟩ ↦ hcc_P'.subset ⟨h1, hα h2⟩) ?_
      rintro z (rfl | rfl)
      · exact ⟨cc.source_mem_range, α.source_mem_range⟩
      · exact ⟨cc.target_mem_range, α.target_mem_range⟩
    have harc_sub : ∀ {x y : Fin d}, x ≠ y → range (arcPair x y) ⊆ P' := fun hxy z hz ↦ by
      rw [harcPair_range hxy] at hz; rcases hz with ⟨t, -, rfl⟩; exact vCircleParam_mem eP t
    have htriad : TauCeti.IsThetaTriad (arcPair a b) cc (arcPair b a).symm :=
      TauCeti.isThetaTriad_iff.mpr
        ⟨harcPair_inj hab, hcc_inj, (Path.injective_symm_iff _).mpr (harcPair_inj hab.symm),
        by rw [inter_comm]; exact hcc_inter_arc (arcPair a b) (harc_sub hab),
        hcc_inter_arc (arcPair b a).symm (by rw [Path.symm_range]; exact harc_sub hab.symm),
        by rw [Path.symm_range]; exact harcPair_inter hab⟩
    have hjord_eq : ∀ s : Set ℂ, TauCeti.jordanInside s = TauCeti.filledHull s \ s :=
      fun s ↦ by ext z; exact TauCeti.mem_jordanInside_iff
    have houter : range (arcPair a b) ∪ range (arcPair b a).symm = P' := by
      rw [Path.symm_range]; exact harcPair_union hab
    have hcross : cc '' Ioo (0 : I) 1 ⊆
        TauCeti.filledHull (range (arcPair a b) ∪ range (arcPair b a).symm) \
          (range (arcPair a b) ∪ range (arcPair b a).symm) := by
      rw [houter, ← hjord_eq]
      exact hcc_int
    have hsecba_eq : range (arcPair b a) ∪ (range (sp a) ∪ range (sp b)) = secCurve b a := by
      simp only [secCurve, union_comm (range (sp a)) (range (sp b))]
    have hJ1 : TauCeti.IsJordanCurve (secCurve a b) := by
      simpa [secCurve, hcc_range] using htriad.isJordanCurve_union_left
    have hJ2 : TauCeti.IsJordanCurve (secCurve b a) := by
      have h := htriad.symm₂₃.isJordanCurve_union_mid
      rw [Path.symm_range, hcc_range, hsecba_eq] at h
      exact h
    have hdisj := htriad.disjoint_inside_of_crosscut hcross
    have hsplit := htriad.inside_sdiff_range_eq_union_of_crosscut hcross
    have hunion_fill := htriad.filledHull_eq_union_of_crosscut hcross
    rw [houter] at hsplit hunion_fill
    rw [Path.symm_range, hcc_range, hsecba_eq] at hdisj hsplit hunion_fill
    simp only [← hjord_eq] at hdisj hsplit
    have hinter : TauCeti.filledHull (secCurve a b) ∩ TauCeti.filledHull (secCurve b a) =
        range (sp a) ∪ range (sp b) := by
      refine Subset.antisymm ?_ (subset_inter
        (fun z hz ↦ TauCeti.subset_filledHull (Or.inr hz))
        (fun z hz ↦ TauCeti.subset_filledHull (Or.inr (hz.elim Or.inr Or.inl))))
      rintro z ⟨hz1, hz2⟩
      by_contra hnot
      by_cases h1 : z ∈ secCurve a b
      · rcases h1 with harc1 | hsp
        · by_cases h2 : z ∈ secCurve b a
          · rcases h2 with harc2 | hsp'
            · rcases (harcPair_inter hab).subset ⟨harc1, harc2⟩ with rfl | rfl
              · exact hnot (Or.inl (sp a).target_mem_range)
              · exact hnot (Or.inr (sp b).target_mem_range)
            · exact hnot (hsp'.elim Or.inr Or.inl)
          · have hz2' : z ∈ TauCeti.jordanInside (secCurve b a) :=
              TauCeti.mem_jordanInside_iff.mpr ⟨hz2, h2⟩
            exact (TauCeti.mem_jordanInside_iff.mp
              (hsplit.symm.subset (Or.inr hz2')).1).2 (harc_sub hab harc1)
        · exact hnot hsp
      · by_cases h2 : z ∈ secCurve b a
        · rcases h2 with harc2 | hsp'
          · have hz1' : z ∈ TauCeti.jordanInside (secCurve a b) :=
              TauCeti.mem_jordanInside_iff.mpr ⟨hz1, h1⟩
            exact (TauCeti.mem_jordanInside_iff.mp
              (hsplit.symm.subset (Or.inl hz1')).1).2 (harc_sub hab.symm harc2)
          · exact hnot (hsp'.elim Or.inr Or.inl)
        · exact disjoint_left.mp hdisj
            (TauCeti.mem_jordanInside_iff.mpr ⟨hz1, h1⟩)
            (TauCeti.mem_jordanInside_iff.mpr ⟨hz2, h2⟩)
    exact ⟨hJ1, hJ2, hdisj, hsplit, hinter, hunion_fill ▸ subset_union_left,
      fun z hz ↦ (hsplit.symm.subset (Or.inl hz)).1⟩
  -- Placement of any spoke `sp j` (`j ≠ a, b`) inside `secCurve a b` or `secCurve b a`.
  have hspoke_side : ∀ {a b j : Fin d} (hab : a ≠ b), j ≠ a → j ≠ b →
      (vCircleParam eP (θ j) ∈ range (arcPair a b) →
        sp j '' Ioo (0 : I) 1 ⊆ TauCeti.jordanInside (secCurve a b)) ∧
      (vCircleParam eP (θ j) ∉ range (arcPair a b) →
        sp j '' Ioo (0 : I) 1 ⊆ TauCeti.jordanInside (secCurve b a)) := by
    intro a b j hab hja hjb
    obtain ⟨hJab, hJba, hdisj, hsplit, hinter, _, _⟩ := hsec_split hab
    have hspj_in : sp j '' Ioo (0 : I) 1 ⊆
        TauCeti.jordanInside (secCurve a b) ∪ TauCeti.jordanInside (secCurve b a) := by
      rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine hsplit.subset ⟨hsp_Ioo_in j ⟨t, ⟨ht0, ht1⟩, rfl⟩, ?_⟩
      rintro (ha | hb)
      · exact ht0.ne' (hsp_inj j ((hsp_disj' hja).subset ⟨mem_range_self t, ha⟩
          |>.trans (sp j).source.symm))
      · exact ht0.ne' (hsp_inj j ((hsp_disj' hjb).subset ⟨mem_range_self t, hb⟩
          |>.trans (sp j).source.symm))
    have hspj_conn : IsConnected (sp j '' Ioo (0 : I) 1) :=
      (isConnected_Ioo (zero_lt_one (α := I))).image (sp j) (sp j).continuous.continuousOn
    have hside_or : sp j '' Ioo (0 : I) 1 ⊆ TauCeti.jordanInside (secCurve a b) ∨
        sp j '' Ioo (0 : I) 1 ⊆ TauCeti.jordanInside (secCurve b a) := by
      by_contra hnot; push Not at hnot
      obtain ⟨z₁, hz₁, hz₁n⟩ := not_subset.mp hnot.1
      obtain ⟨z₂, hz₂, hz₂n⟩ := not_subset.mp hnot.2
      obtain ⟨w, _, hw1, hw2⟩ := hspj_conn.isPreconnected _ _
        hJab.isOpen_jordanInside hJba.isOpen_jordanInside hspj_in
        ⟨z₂, hz₂, (hspj_in hz₂).resolve_right hz₂n⟩
        ⟨z₁, hz₁, (hspj_in hz₁).resolve_left hz₁n⟩
      exact disjoint_left.mp hdisj hw1 hw2
    have htip_cl : vCircleParam eP (θ j) ∈ closure (sp j '' Ioo (0 : I) 1) := by
      refine image_closure_subset_closure_image (sp j).continuous ⟨1, ?_, (sp j).target⟩
      rw [_root_.mem_closure_iff]; intro V hV h1V
      obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hV 1 h1V
      let sv : ℝ := max (1 / 2) (1 - δ / 2)
      have hsv : sv ∈ Icc (0 : ℝ) 1 :=
        ⟨le_trans (by norm_num) (le_max_left _ _), max_le (by norm_num) (by linarith)⟩
      refine ⟨⟨sv, hsv⟩, hb ?_,
        show (0 : ℝ) < sv from lt_of_lt_of_le (by norm_num) (le_max_left _ _),
        show sv < 1 from max_lt (by norm_num) (by linarith)⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      simp only [Set.Icc.coe_one]
      have hsv_le : sv ≤ 1 := max_le (by norm_num) (by linarith)
      have hsv_ge : 1 - δ / 2 ≤ sv := le_max_right _ _
      constructor <;> linarith
    have htip_not_cc : vCircleParam eP (θ j) ∉ range (sp a) ∪ range (sp b) := by
      rintro (ha | hb)
      · have hEq : vCircleParam eP (θ j) = vCircleParam eP (θ a) :=
          (hsp_P'_eq a).subset ⟨ha, vCircleParam_mem eP (θ j)⟩
        exact hja (perm.injective (hx_inj ((hθ_raw_eq (perm j)).symm.trans
          (hEq.trans (hθ_raw_eq (perm a))))))
      · have hEq : vCircleParam eP (θ j) = vCircleParam eP (θ b) :=
          (hsp_P'_eq b).subset ⟨hb, vCircleParam_mem eP (θ j)⟩
        exact hjb (perm.injective (hx_inj ((hθ_raw_eq (perm j)).symm.trans
          (hEq.trans (hθ_raw_eq (perm b))))))
    constructor
    · intro hmem
      refine hside_or.resolve_right fun hsub ↦ htip_not_cc (hinter.subset ⟨?_, ?_⟩)
      · exact TauCeti.subset_filledHull (Or.inl hmem)
      · exact hJba.isCompact_filledHull.isClosed.closure_subset_iff.mpr
          (hsub.trans (TauCeti.jordanInside_subset_filledHull _)) htip_cl
    · intro hnot
      have hmem_ba : vCircleParam eP (θ j) ∈ range (arcPair b a) :=
        ((harcPair_union hab).symm.subset (vCircleParam_mem eP (θ j))).resolve_left hnot
      refine hside_or.resolve_left fun hsub ↦ htip_not_cc (hinter.subset ⟨?_, ?_⟩)
      · exact hJab.isCompact_filledHull.isClosed.closure_subset_iff.mpr
          (hsub.trans (TauCeti.jordanInside_subset_filledHull _)) htip_cl
      · exact TauCeti.subset_filledHull (Or.inl hmem_ba)
  -- Single sectors `S k := secCurve k (nxt k)` and double sectors `S₂ k := secCurve k (nxt² k)`.
  let nxt : Fin d → Fin d := cStep d hd0
  let S : Fin d → Set ℂ := fun k ↦ secCurve k (nxt k)
  let U : Fin d → Set ℂ := fun k ↦ TauCeti.jordanInside (S k)
  have hnxt_ne : ∀ k, k ≠ nxt k := fun k ↦ (cStep_ne_self (by omega) k).symm
  have hnxt2_ne : ∀ k, k ≠ nxt (nxt k) := fun k h ↦
    mod_add_ne_self k (by omega) (by omega) (cStep_two_val hd0 k ▸ (congrArg Fin.val h).symm)
  -- No tip `j ∉ {k, nxt k}` belongs to `range (arcPair k (nxt k))`.
  have hnot_mem_adj : ∀ k j : Fin d, j ≠ k → j ≠ nxt k →
      vCircleParam eP (θ j) ∉ range (arcPair k (nxt k)) := by
    intro k j hjk hjk1
    rw [htip_mem_arcPair (hnxt_ne k)]
    have hnk1 : (nxt k).1 = (k.1 + 1) % d := rfl
    rw [hnk1]
    by_cases h1 : k.1 + 1 < d
    · rw [Nat.mod_eq_of_lt h1]
      simp only [show k.1 < k.1 + 1 by omega, ↓reduceIte]
      rintro ⟨hge, hle⟩
      have n1 : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
      have n2 : j.1 ≠ k.1 + 1 := fun h ↦ hjk1 (Fin.ext (by rw [hnk1, Nat.mod_eq_of_lt h1]; exact h))
      omega
    · have hEq : k.1 + 1 = d := by omega
      rw [hEq, Nat.mod_self]
      simp only [show ¬ k.1 < 0 by omega, ↓reduceIte]
      rintro (hge | hle)
      · exact hjk (Fin.ext (by omega))
      · exact hjk1 (Fin.ext (by rw [hnk1, hEq, Nat.mod_self]; omega))
  -- No spoke `sp j` meets `U k`.
  have hU_disj_sp : ∀ k j : Fin d, Disjoint (U k) (range (sp j)) := by
    intro k j
    obtain ⟨_, _, hdisj, _, _, _, hUk_inP'⟩ := hsec_split (hnxt_ne k)
    by_cases hjk : j = k
    · subst hjk; rw [disjoint_left]; intro z hzU hzs
      exact (TauCeti.mem_jordanInside_iff.mp hzU).2 (Or.inr (Or.inl hzs))
    · by_cases hjk1 : j = nxt k
      · subst hjk1; rw [disjoint_left]; intro z hzU hzs
        exact (TauCeti.mem_jordanInside_iff.mp hzU).2 (Or.inr (Or.inr hzs))
      · have hsp_out := (hspoke_side (hnxt_ne k) hjk hjk1).2 (hnot_mem_adj k j hjk hjk1)
        rw [disjoint_left]; rintro z hzU ⟨t, rfl⟩
        by_cases ht0 : t = 0
        · subst ht0; rw [(sp j).source] at hzU
          exact (TauCeti.mem_jordanInside_iff.mp hzU).2 (Or.inr (Or.inl (sp k).source_mem_range))
        · by_cases ht1 : t = 1
          · subst ht1; rw [(sp j).target] at hzU
            exact (TauCeti.mem_jordanInside_iff.mp (hUk_inP' hzU)).2 (vCircleParam_mem eP (θ j))
          · exact disjoint_left.mp hdisj hzU
              (hsp_out ⟨t, ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0),
                lt_of_le_of_ne t.2.2 ht1⟩, rfl⟩)
  have hU_disj_loc : ∀ k, Disjoint (U k) D.graph.locus := fun k ↦ by
    obtain ⟨_, _, _, _, _, _, hUk_inP'⟩ := hsec_split (hnxt_ne k)
    rw [disjoint_left]; intro z hzU hzloc
    obtain ⟨i, hzi⟩ := mem_iUnion.mp (hjord_loc.subset ⟨hUk_inP' hzU, hzloc⟩)
    let j : Fin d := perm.symm i
    have hzj : z ∈ range (sp j) := by
      rw [hsp_range j, Path.range_subpath,
        Set.uIcc_of_le (show (0 : I) ≤ u (perm j) from (u (perm j)).2.1)]
      have hEq : perm j = i := perm.apply_symm_apply i
      rw [hEq]
      rcases hzi with ⟨t, ⟨ht0, htu⟩, rfl⟩
      exact ⟨t, ⟨ht0, htu.le⟩, rfl⟩
    exact disjoint_left.mp (hU_disj_sp k j) hzU hzj
  have hU_dich : ∀ k, U k ⊆ D.region ∨ Disjoint (U k) D.region := fun k ↦ by
    obtain ⟨hJk, _⟩ := hsec_split (hnxt_ne k)
    by_cases hmeet : (U k ∩ D.region).Nonempty
    · left; obtain ⟨a, haU, haD⟩ := hmeet
      intro b hbU; by_contra hbnotD
      have hcov : U k ⊆ D.region ∪ (closure D.region)ᶜ := fun z hz ↦ by
        by_cases hzD : z ∈ D.region
        · exact Or.inl hzD
        · exact Or.inr fun hcl ↦ disjoint_left.mp (hU_disj_loc k) hz
            (D.frontier_eq ▸ D.isOpen_region.frontier_eq.symm.subset ⟨hcl, hzD⟩)
      obtain ⟨w, _, hw1, hw2⟩ := hJk.isConnected_jordanInside.isPreconnected
        D.region (closure D.region)ᶜ D.isOpen_region isClosed_closure.isOpen_compl hcov
        ⟨a, haU, haD⟩ ⟨b, hbU, (hcov hbU).resolve_left hbnotD⟩
      exact hw2 (subset_closure hw1)
    · right; exact disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hmeet)
  -- Double sector `S₂ k := secCurve k (nxt (nxt k))` splits along `sp (nxt k)` into `S k` and
  -- `S (nxt k)`.
  let S₂ : Fin d → Set ℂ := fun k ↦ secCurve k (nxt (nxt k))
  have hS₂_split : ∀ k : Fin d,
      TauCeti.IsJordanCurve (S₂ k) ∧
      TauCeti.jordanInside (S₂ k) = U k ∪ (sp (nxt k) '' Ioo (0 : I) 1) ∪ U (nxt k) := by
    intro k
    have hne02 : k ≠ nxt (nxt k) := hnxt2_ne k
    have hne01 : k ≠ nxt k := hnxt_ne k
    have hne12 : nxt k ≠ nxt (nxt k) := hnxt_ne (nxt k)
    obtain ⟨hJ2, _, _, _, _, _, _⟩ := hsec_split hne02
    have hv1 : (nxt k).1 = (k.1 + 1) % d := rfl
    have hv2 : (nxt (nxt k)).1 = (k.1 + 2) % d := cStep_two_val hd0 k
    have h1_in_02 : vCircleParam eP (θ (nxt k)) ∈ range (arcPair k (nxt (nxt k))) := by
      rw [htip_mem_arcPair hne02, hv1, hv2]
      by_cases h1 : k.1 + 2 < d
      · rw [Nat.mod_eq_of_lt (by omega : k.1 + 1 < d), Nat.mod_eq_of_lt h1]
        simp only [show k.1 < k.1 + 2 by omega, ↓reduceIte]; omega
      · by_cases h2 : k.1 + 1 < d
        · have hEq : k.1 + 2 = d := by omega
          rw [Nat.mod_eq_of_lt h2, hEq, Nat.mod_self]
          simp only [show ¬ k.1 < 0 by omega, ↓reduceIte]; omega
        · have hEq : k.1 + 1 = d := by omega
          have hEq2 : (k.1 + 2) % d = 1 := by
            have : k.1 + 2 = 1 + d := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hEq, Nat.mod_self, hEq2]
          simp only [show ¬ k.1 < 1 by omega, ↓reduceIte]; omega
    have harc_cat : range (arcPair k (nxt k)) ∪ range (arcPair (nxt k) (nxt (nxt k))) =
        range (arcPair k (nxt (nxt k))) ∧
        range (arcPair k (nxt k)) ∩ range (arcPair (nxt k) (nxt (nxt k))) =
          {vCircleParam eP (θ (nxt k))} := by
      rw [harcPair_range hne01, harcPair_range hne12, harcPair_range hne02]
      dsimp only [endAng]
      by_cases h1 : k.1 + 2 < d
      · have m1 : (nxt k).1 = k.1 + 1 := hv1.trans (Nat.mod_eq_of_lt (by omega))
        have m2 : (nxt (nxt k)).1 = k.1 + 2 := hv2.trans (Nat.mod_eq_of_lt h1)
        have hlt01 : k.1 < (nxt k).1 := by omega
        have hlt12 : (nxt k).1 < (nxt (nxt k)).1 := by omega
        have hlt02 : k.1 < (nxt (nxt k)).1 := by omega
        simp only [hlt01, hlt12, hlt02, ↓reduceIte]
        have hab : θ k < θ (nxt k) := hθ_strict hlt01
        have hbc : θ (nxt k) < θ (nxt (nxt k)) := hθ_strict hlt12
        exact ⟨by rw [← image_union, Icc_union_Icc_eq_Icc hab.le hbc.le],
          vCircleParam_Icc_inter_adj eP hab hbc
            (by linarith [(hθ_mem k).1, (hθ_mem (nxt (nxt k))).2])⟩
      · by_cases h2 : k.1 + 1 < d
        · have hEq : k.1 + 2 = d := by omega
          have m1 : (nxt k).1 = k.1 + 1 := hv1.trans (Nat.mod_eq_of_lt h2)
          have m2 : (nxt (nxt k)).1 = 0 := hv2.trans (by rw [hEq, Nat.mod_self])
          have hlt01 : k.1 < (nxt k).1 := by omega
          have hnot12 : ¬ (nxt k).1 < (nxt (nxt k)).1 := by omega
          have hnot02 : ¬ k.1 < (nxt (nxt k)).1 := by omega
          simp only [hlt01, hnot12, hnot02, ↓reduceIte]
          have hab : θ k < θ (nxt k) := hθ_strict hlt01
          have hbc : θ (nxt k) < θ (nxt (nxt k)) + 1 :=
            by linarith [(hθ_mem (nxt k)).2, (hθ_mem (nxt (nxt k))).1]
          have hca : θ (nxt (nxt k)) + 1 < θ k + 1 := by
            have hlt20 : nxt (nxt k) < k := by change (nxt (nxt k)).1 < k.1; omega
            linarith [hθ_strict hlt20]
          exact ⟨by rw [← image_union, Icc_union_Icc_eq_Icc hab.le hbc.le],
            vCircleParam_Icc_inter_adj eP hab hbc hca⟩
        · have hEq : k.1 + 1 = d := by omega
          have m1 : (nxt k).1 = 0 := hv1.trans (by rw [hEq, Nat.mod_self])
          have m2 : (nxt (nxt k)).1 = 1 := hv2.trans (by
            have : k.1 + 2 = 1 + d := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
          have hnot01 : ¬ k.1 < (nxt k).1 := by omega
          have hlt12 : (nxt k).1 < (nxt (nxt k)).1 := by omega
          have hnot02 : ¬ k.1 < (nxt (nxt k)).1 := by omega
          simp only [hnot01, hlt12, hnot02, ↓reduceIte]
          have hab : θ k < θ (nxt k) + 1 := by linarith [(hθ_mem k).2, (hθ_mem (nxt k)).1]
          have hbc : θ (nxt k) + 1 < θ (nxt (nxt k)) + 1 := by linarith [hθ_strict hlt12]
          have hca : θ (nxt (nxt k)) + 1 < θ k + 1 := by
            have hlt20 : nxt (nxt k) < k := by change (nxt (nxt k)).1 < k.1; omega
            linarith [hθ_strict hlt20]
          rw [← hIcc_shift (r₁ := θ (nxt k)) (r₂ := θ (nxt (nxt k)))]
          refine ⟨by rw [← image_union, Icc_union_Icc_eq_Icc hab.le hbc.le], ?_⟩
          rw [← vCircleParam_add_one eP (θ (nxt k))]
          exact vCircleParam_Icc_inter_adj eP hab hbc hca
    -- Apply `IsThetaTriad` on `S₂ k` with crosscut `sp (nxt k)`.
    let αL : Path v (vCircleParam eP (θ (nxt k))) := (sp k).trans (arcPair k (nxt k))
    let αR : Path v (vCircleParam eP (θ (nxt k))) :=
      (sp (nxt (nxt k))).trans (arcPair (nxt k) (nxt (nxt k))).symm
    have hαL_inj : Injective αL := injective_trans_of_inter_eq_singleton (hsp_inj k)
      (harcPair_inj hne01) (by
        refine Subset.antisymm (fun z ⟨h1, h2⟩ ↦ (hsp_P'_eq k).subset ⟨h1, ?_⟩)
          (singleton_subset_iff.mpr ⟨(sp k).target_mem_range, (arcPair k (nxt k)).source_mem_range⟩)
        rw [harcPair_range hne01] at h2; rcases h2 with ⟨t, -, rfl⟩; exact vCircleParam_mem eP t)
    have hαR_inj : Injective αR := injective_trans_of_inter_eq_singleton (hsp_inj (nxt (nxt k)))
      ((Path.injective_symm_iff _).mpr (harcPair_inj hne12)) (by
        refine Subset.antisymm (fun z ⟨h1, h2⟩ ↦ (hsp_P'_eq (nxt (nxt k))).subset ⟨h1, ?_⟩)
          (singleton_subset_iff.mpr ⟨(sp (nxt (nxt k))).target_mem_range,
            (arcPair (nxt k) (nxt (nxt k))).symm.source_mem_range⟩)
        rw [Path.symm_range, harcPair_range hne12] at h2
        rcases h2 with ⟨t, -, rfl⟩; exact vCircleParam_mem eP t)
    have hαL_range : range αL = range (sp k) ∪ range (arcPair k (nxt k)) := Path.trans_range _ _
    have hαR_range : range αR =
        range (sp (nxt (nxt k))) ∪ range (arcPair (nxt k) (nxt (nxt k))) := by
      rw [Path.trans_range, Path.symm_range]
    have hsp1_inter_L : range (sp (nxt k)) ∩ range αL = {v, vCircleParam eP (θ (nxt k))} := by
      rw [hαL_range, inter_union_distrib_left, hsp_disj' hne01.symm]
      refine Subset.antisymm (union_subset (fun z hz ↦ Or.inl hz) (fun z ⟨h1, h2⟩ ↦ Or.inr ?_)) ?_
      · refine (hsp_P'_eq (nxt k)).subset ⟨h1, ?_⟩
        rw [harcPair_range hne01] at h2; rcases h2 with ⟨t, -, rfl⟩; exact vCircleParam_mem eP t
      · rintro z (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr ⟨(sp (nxt k)).target_mem_range, (arcPair k (nxt k)).target_mem_range⟩
    have hsp1_inter_R : range (sp (nxt k)) ∩ range αR = {v, vCircleParam eP (θ (nxt k))} := by
      rw [hαR_range, inter_union_distrib_left, hsp_disj' hne12]
      refine Subset.antisymm (union_subset (fun z hz ↦ Or.inl hz) (fun z ⟨h1, h2⟩ ↦ Or.inr ?_)) ?_
      · refine (hsp_P'_eq (nxt k)).subset ⟨h1, ?_⟩
        rw [harcPair_range hne12] at h2; rcases h2 with ⟨t, -, rfl⟩; exact vCircleParam_mem eP t
      · rintro z (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr ⟨(sp (nxt k)).target_mem_range,
            (arcPair (nxt k) (nxt (nxt k))).source_mem_range⟩
    have hLR_inter : range αL ∩ range αR = {v, vCircleParam eP (θ (nxt k))} := by
      rw [hαL_range, hαR_range]
      refine Subset.antisymm ?_ (by
        rintro z (rfl | rfl)
        · exact ⟨Or.inl (sp k).source_mem_range, Or.inl (sp (nxt (nxt k))).source_mem_range⟩
        · exact ⟨Or.inr (arcPair k (nxt k)).target_mem_range,
            Or.inr (arcPair (nxt k) (nxt (nxt k))).source_mem_range⟩)
      rintro z ⟨h1 | h1, h2 | h2⟩
      · exact Or.inl ((hsp_disj' hne02).subset ⟨h1, h2⟩)
      · exfalso
        have hEq := (hsp_P'_eq k).subset ⟨h1, by
          rw [harcPair_range hne12] at h2; rcases h2 with ⟨t, -, rfl⟩; exact vCircleParam_mem eP t⟩
        exact hnot_mem_adj (nxt k) k hne01 hne02 (hEq ▸ h2)
      · exfalso
        have hEq := (hsp_P'_eq (nxt (nxt k))).subset ⟨h2, by
          rw [harcPair_range hne01] at h1; rcases h1 with ⟨t, -, rfl⟩; exact vCircleParam_mem eP t⟩
        exact hnot_mem_adj k (nxt (nxt k)) hne02.symm hne12.symm (hEq ▸ h1)
      · exact Or.inr (harc_cat.2.subset ⟨h1, h2⟩)
    have htriad2 : TauCeti.IsThetaTriad αL (sp (nxt k)) αR :=
      TauCeti.isThetaTriad_iff.mpr
        ⟨hαL_inj, hsp_inj (nxt k), hαR_inj, by rw [inter_comm]; exact hsp1_inter_L,
          hsp1_inter_R, hLR_inter⟩
    have houter2 : range αL ∪ range αR = S₂ k := by
      rw [hαL_range, hαR_range]
      simp only [S₂, secCurve, ← harc_cat.1]; ext z; simp only [mem_union]; tauto
    have hsp1_in2 : sp (nxt k) '' Ioo (0 : I) 1 ⊆ TauCeti.jordanInside (S₂ k) :=
      (hspoke_side hne02 hne01.symm hne12).1 h1_in_02
    have hjord_eq : ∀ s : Set ℂ, TauCeti.jordanInside s = TauCeti.filledHull s \ s :=
      fun s ↦ by ext z; exact TauCeti.mem_jordanInside_iff
    have hcross2 : sp (nxt k) '' Ioo (0 : I) 1 ⊆
        TauCeti.filledHull (range αL ∪ range αR) \ (range αL ∪ range αR) := by
      rw [houter2, ← hjord_eq]
      exact hsp1_in2
    have hsplit2 := htriad2.inside_sdiff_range_eq_union_of_crosscut hcross2
    rw [houter2] at hsplit2
    have hL_eq : range αL ∪ range (sp (nxt k)) = S k := by
      rw [hαL_range]; simp only [S, secCurve]; ext z; simp only [mem_union]; tauto
    have hR_eq : range αR ∪ range (sp (nxt k)) = S (nxt k) := by
      rw [hαR_range]; simp only [S, secCurve]; ext z; simp only [mem_union]; tauto
    rw [hL_eq, hR_eq] at hsplit2
    simp only [← hjord_eq] at hsplit2
    refine ⟨hJ2, ?_⟩
    ext z; constructor
    · intro hz
      by_cases hzsp : z ∈ range (sp (nxt k))
      · rcases hzsp with ⟨t, rfl⟩
        by_cases ht0 : t = 0
        · subst ht0; rw [(sp (nxt k)).source] at hz
          exact ((TauCeti.mem_jordanInside_iff.mp hz).2
            (Or.inr (Or.inl (sp k).source_mem_range))).elim
        · by_cases ht1 : t = 1
          · subst ht1; rw [(sp (nxt k)).target] at hz
            exact ((TauCeti.mem_jordanInside_iff.mp hz).2 (Or.inl h1_in_02)).elim
          · exact Or.inl (Or.inr ⟨t, ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0),
              lt_of_le_of_ne t.2.2 ht1⟩, rfl⟩)
      · rcases hsplit2.subset ⟨hz, hzsp⟩ with h1 | h2
        · exact Or.inl (Or.inl h1)
        · exact Or.inr h2
    · rintro ((h1 | h2) | h3)
      · exact (hsplit2.symm.subset (Or.inl h1)).1
      · exact hsp1_in2 h2
      · exact (hsplit2.symm.subset (Or.inr h3)).1
  -- Alternating property: `U (nxt k) ⊆ D.region ↔ ¬(U k ⊆ D.region)` for every `k`.
  have halt : ∀ k : Fin d, U (nxt k) ⊆ D.region ↔ ¬(U k ⊆ D.region) := by
    intro k
    obtain ⟨hJ2, hS₂_eq⟩ := hS₂_split k
    let mid : I := ⟨(u (perm (nxt k)) : ℝ) / 2, by linarith [(u (perm (nxt k))).2.1],
      by linarith [(u (perm (nxt k))).2.2]⟩
    have hmid_pos : (0 : I) < mid := Subtype.mk_lt_mk.mpr (half_pos (hu_bounds (perm (nxt k))).1)
    have hmid_lt : mid < u (perm (nxt k)) :=
      Subtype.mk_lt_mk.mpr (half_lt_self (hu_bounds (perm (nxt k))).1)
    have hmid_in2 : e (perm (nxt k)) mid ∈ TauCeti.jordanInside (S₂ k) := by
      rw [hS₂_eq]; exact Or.inl (Or.inr ((hsp_Ioo_eq (nxt k)).symm.subset
        ⟨mid, ⟨hmid_pos, hmid_lt⟩, rfl⟩))
    constructor
    · intro hnext hcur
      have hsub : TauCeti.jordanInside (S₂ k) ⊆ D.region ∪ range (e (perm (nxt k))) := by
        rw [hS₂_eq]; rintro z ((h1 | h2) | h3)
        · exact Or.inl (hcur h1)
        · rw [hsp_Ioo_eq] at h2; rcases h2 with ⟨t, -, rfl⟩; exact Or.inr (mem_range_self t)
        · exact Or.inl (hnext h3)
      have hmid_notV : e (perm (nxt k)) mid ∉ (D.graph.verts : Set ℂ) := fun hv' ↦ by
        rcases (he_verts (perm (nxt k))).2.2.subset ⟨mem_range_self mid, hv'⟩ with hEq | hEq
        · exact hmid_pos.ne' (he_inj (perm (nxt k)) (hEq.trans (e (perm (nxt k))).source.symm))
        · exact (lt_trans hmid_lt (hu_bounds (perm (nxt k))).2).ne
            (he_inj (perm (nxt k)) (hEq.trans (e (perm (nxt k))).target.symm))
      exact D.one_sided _ (he_edges (perm (nxt k))) (e (perm (nxt k)) mid)
        ⟨mem_range_self mid, hmid_notV⟩
        (interior_maximal hsub hJ2.isOpen_jordanInside hmid_in2)
    · intro hnotcur
      have hdisj_cur : Disjoint (U k) D.region := (hU_dich k).resolve_left hnotcur
      refine (hU_dich (nxt k)).resolve_right fun hdisj_next ↦ ?_
      have hmid_cl : e (perm (nxt k)) mid ∈ closure D.region :=
        (D.frontier_eq.symm.subset (D.graph.locus_def.symm ▸
          mem_iUnion₂.mpr ⟨range (e (perm (nxt k))), he_edges (perm (nxt k)),
            mem_range_self mid⟩)).1
      obtain ⟨w, hw2, hwD⟩ := mem_closure_iff.mp hmid_cl _ hJ2.isOpen_jordanInside hmid_in2
      rw [hS₂_eq] at hw2
      rcases hw2 with (hw1 | hwsp) | hw3
      · exact disjoint_left.mp hdisj_cur hw1 hwD
      · rw [hsp_Ioo_eq] at hwsp; rcases hwsp with ⟨t, -, rfl⟩
        exact disjoint_left.mp D.disjoint_region_locus hwD
          (D.graph.locus_def.symm ▸
            mem_iUnion₂.mpr ⟨_, he_edges (perm (nxt k)), mem_range_self t⟩)
      · exact disjoint_left.mp hdisj_next hw3 hwD
  have hd_even : Even d := even_of_alternating_fin hd0 (fun k ↦ U k ⊆ D.region) halt
  have hd4 : 4 ≤ d := by rcases hd_even with ⟨m, hm⟩; omega
  -- Pick `k₀` with `U k₀ ⊆ D.region` and its predecessor `k_prev`.
  have hex_k₀ : ∃ k₀ : Fin d, U k₀ ⊆ D.region := by
    by_cases h0 : U ⟨0, hd0⟩ ⊆ D.region
    · exact ⟨⟨0, hd0⟩, h0⟩
    · exact ⟨nxt ⟨0, hd0⟩, (halt ⟨0, hd0⟩).mpr h0⟩
  obtain ⟨k₀, hk₀_in⟩ := hex_k₀
  let k_prev : Fin d := ⟨(k₀.1 + d - 1) % d, Nat.mod_lt _ hd0⟩
  have hkprev_nxt : nxt k_prev = k₀ := Fin.ext (by
    dsimp only [nxt, k_prev, cStep]
    rw [Nat.mod_add_mod]
    have : k₀.1 + d - 1 + 1 = k₀.1 + d := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k₀.2])
  have hprev_disj : Disjoint (U k_prev) D.region :=
    (hU_dich k_prev).resolve_left (fun h ↦ ((halt k_prev).mp (hkprev_nxt ▸ hk₀_in)) h)
  have hnext_disj : Disjoint (U (nxt k₀)) D.region :=
    (hU_dich (nxt k₀)).resolve_left ((halt k₀).not.mpr (not_not.mpr hk₀_in))
  -- Second `IN`-sector `k₂ := nxt (nxt k₀)` lies in `D.region \ filledHull (S k₀)`.
  let k₂ := nxt (nxt k₀)
  have hk₂_in : U k₂ ⊆ D.region := (halt (nxt k₀)).mpr (fun h ↦ (halt k₀).mp h hk₀_in)
  have hk₂_disj_fill : Disjoint (U k₂) (TauCeti.filledHull (S k₀)) := by
    obtain ⟨_, _, _, _, hinter, _, _⟩ := hsec_split (hnxt_ne k₀)
    have hk2_ne0 : k₂ ≠ k₀ := (hnxt2_ne k₀).symm
    have hk2_ne1 : k₂ ≠ nxt k₀ := (hnxt_ne (nxt k₀)).symm
    have hk3_ne0 : nxt k₂ ≠ k₀ := fun h ↦
      mod_add_ne_self k₀ (by omega) (by omega) (cStep_three_val hd0 k₀ ▸ congrArg Fin.val h)
    have hk3_ne1 : nxt k₂ ≠ nxt k₀ := (hnxt2_ne (nxt k₀)).symm
    have hsp_sub_R : ∀ j : Fin d, j ≠ k₀ → j ≠ nxt k₀ →
        range (sp j) ⊆ TauCeti.filledHull (secCurve (nxt k₀) k₀) := by
      intro j hj0 hj1
      have hnot_arc := hnot_mem_adj k₀ j hj0 hj1
      have hopen := (hspoke_side (hnxt_ne k₀) hj0 hj1).2 hnot_arc
      rintro _ ⟨t, rfl⟩
      by_cases ht0 : t = 0
      · subst ht0; rw [(sp j).source]
        exact TauCeti.subset_filledHull (Or.inr (Or.inr (sp k₀).source_mem_range))
      · by_cases ht1 : t = 1
        · subst ht1; rw [(sp j).target]
          exact TauCeti.subset_filledHull (Or.inl
            (((harcPair_union (hnxt_ne k₀)).symm.subset
              (vCircleParam_mem eP (θ j))).resolve_left hnot_arc))
        · exact TauCeti.jordanInside_subset_filledHull _
            (hopen ⟨t, ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0),
              lt_of_le_of_ne t.2.2 ht1⟩, rfl⟩)
    have harc_sub_R : range (arcPair k₂ (nxt k₂)) ⊆ range (arcPair (nxt k₀) k₀) := by
      rw [harcPair_range (hnxt_ne k₂), harcPair_range (hnxt_ne k₀).symm]
      dsimp only [endAng]
      have hv1 : (nxt k₀).1 = (k₀.1 + 1) % d := rfl
      have hv2 : k₂.1 = (k₀.1 + 2) % d := cStep_two_val hd0 k₀
      have hv3 : (nxt k₂).1 = (k₀.1 + 3) % d := cStep_three_val hd0 k₀
      rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
      by_cases c1 : k₀.1 + 3 < d
      · have m1 : (nxt k₀).1 = k₀.1 + 1 := hv1.trans (Nat.mod_eq_of_lt (by omega))
        have m2 : k₂.1 = k₀.1 + 2 := hv2.trans (Nat.mod_eq_of_lt (by omega))
        have m3 : (nxt k₂).1 = k₀.1 + 3 := hv3.trans (Nat.mod_eq_of_lt c1)
        have hlt23 : k₂.1 < (nxt k₂).1 := by omega
        have hnot10 : ¬ (nxt k₀).1 < k₀.1 := by omega
        simp only [hlt23, hnot10, ↓reduceIte] at ht1 ht2 ⊢
        exact ⟨t, ⟨le_trans (hθ_strict (show (nxt k₀).1 < k₂.1 by omega)).le ht1,
          le_trans ht2 (by linarith [(hθ_mem (nxt k₂)).2, (hθ_mem k₀).1])⟩, rfl⟩
      · by_cases c2 : k₀.1 + 2 < d
        · have hEq3 : k₀.1 + 3 = d := by omega
          have m1 : (nxt k₀).1 = k₀.1 + 1 := hv1.trans (Nat.mod_eq_of_lt (by omega))
          have m2 : k₂.1 = k₀.1 + 2 := hv2.trans (Nat.mod_eq_of_lt c2)
          have m3 : (nxt k₂).1 = 0 := hv3.trans (by rw [hEq3, Nat.mod_self])
          have hnot23 : ¬ k₂.1 < (nxt k₂).1 := by omega
          have hnot10 : ¬ (nxt k₀).1 < k₀.1 := by omega
          simp only [hnot23, hnot10, ↓reduceIte] at ht1 ht2 ⊢
          have hle30 : θ (nxt k₂) ≤ θ k₀ :=
            hθ_strict.monotone (show nxt k₂ ≤ k₀ from by change (nxt k₂).1 ≤ k₀.1; omega)
          exact ⟨t, ⟨le_trans (hθ_strict (show (nxt k₀).1 < k₂.1 by omega)).le ht1,
            le_trans ht2 (by linarith)⟩, rfl⟩
        · by_cases c3 : k₀.1 + 1 < d
          · have hEq2 : k₀.1 + 2 = d := by omega
            have m1 : (nxt k₀).1 = k₀.1 + 1 := hv1.trans (Nat.mod_eq_of_lt c3)
            have m2 : k₂.1 = 0 := hv2.trans (by rw [hEq2, Nat.mod_self])
            have m3 : (nxt k₂).1 = 1 := hv3.trans (by
              have : k₀.1 + 3 = 1 + d := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
            have hlt23 : k₂.1 < (nxt k₂).1 := by omega
            have hnot10 : ¬ (nxt k₀).1 < k₀.1 := by omega
            simp only [hlt23, hnot10, ↓reduceIte] at ht1 ht2 ⊢
            have hle30 : θ (nxt k₂) ≤ θ k₀ :=
              hθ_strict.monotone (show nxt k₂ ≤ k₀ from by change (nxt k₂).1 ≤ k₀.1; omega)
            exact ⟨t + 1, ⟨by linarith [(hθ_mem (nxt k₀)).2, (hθ_mem k₂).1], by linarith⟩,
              vCircleParam_add_one eP t⟩
          · have hEq1 : k₀.1 + 1 = d := by omega
            have m1 : (nxt k₀).1 = 0 := hv1.trans (by rw [hEq1, Nat.mod_self])
            have m2 : k₂.1 = 1 := hv2.trans (by
              have : k₀.1 + 2 = 1 + d := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
            have m3 : (nxt k₂).1 = 2 := hv3.trans (by
              have : k₀.1 + 3 = 2 + d := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
            have hlt23 : k₂.1 < (nxt k₂).1 := by omega
            have hlt10 : (nxt k₀).1 < k₀.1 := by omega
            simp only [hlt23, hlt10, ↓reduceIte] at ht1 ht2 ⊢
            have hle30 : θ (nxt k₂) ≤ θ k₀ :=
              hθ_strict.monotone (show nxt k₂ ≤ k₀ from by change (nxt k₂).1 ≤ k₀.1; omega)
            exact ⟨t, ⟨le_trans (hθ_strict (show (nxt k₀).1 < k₂.1 by omega)).le ht1,
              le_trans ht2 hle30⟩, rfl⟩
    have hSk₂_sub_R : S k₂ ⊆ TauCeti.filledHull (secCurve (nxt k₀) k₀) := by
      change range (arcPair k₂ (nxt k₂)) ∪ (range (sp k₂) ∪ range (sp (nxt k₂))) ⊆ _
      rintro z (harc | hsp0 | hsp1)
      · exact TauCeti.subset_filledHull (Or.inl (harc_sub_R harc))
      · exact hsp_sub_R k₂ hk2_ne0 hk2_ne1 hsp0
      · exact hsp_sub_R (nxt k₂) hk3_ne0 hk3_ne1 hsp1
    have hfill_sub_R : TauCeti.filledHull (S k₂) ⊆ TauCeti.filledHull (secCurve (nxt k₀) k₀) :=
      TauCeti.subset_filledHull_iff.mp hSk₂_sub_R
    rw [disjoint_left]; intro z hzU hzfill
    have hzcc : z ∈ range (sp k₀) ∪ range (sp (nxt k₀)) :=
      hinter.subset ⟨hzfill, hfill_sub_R (TauCeti.jordanInside_subset_filledHull _ hzU)⟩
    rcases hzcc with h1 | h2
    · exact disjoint_left.mp (hU_disj_sp k₂ k₀) hzU h1
    · exact disjoint_left.mp (hU_disj_sp k₂ (nxt k₀)) hzU h2
  -- Assemble the corner sector witness.
  let i₁ := perm k₀
  let i₂ := perm (nxt k₀)
  let arc₀ : Path (e i₁ (u i₁)) (e i₂ (u i₂)) :=
    (arcPair k₀ (nxt k₀)).cast (hθ_raw_eq i₁).symm (hθ_raw_eq i₂).symm
  have hS_eq :
      range ((e i₁).subpath 0 (u i₁)) ∪ range arc₀ ∪ range ((e i₂).subpath 0 (u i₂)) = S k₀ := by
    have ha : range arc₀ = range (arcPair k₀ (nxt k₀)) := rfl
    rw [ha]; simp only [S, secCurve]; ext z; simp only [mem_union]; tauto
  obtain ⟨hJk₀, _⟩ := hsec_split (hnxt_ne k₀)
  obtain ⟨hJk₂, _⟩ := hsec_split (hnxt_ne k₂)
  obtain ⟨hJ2_prev, hS₂_prev_eq⟩ := hS₂_split k_prev
  obtain ⟨hJ2_cur, hS₂_cur_eq⟩ := hS₂_split k₀
  have hv_cl_rem : v ∈ closure (D.region \ TauCeti.filledHull (S k₀)) := by
    have hv_cl : v ∈ closure (U k₂) :=
      (hJk₂.frontier_jordanInside.symm.subset (Or.inr (Or.inl (sp k₂).source_mem_range))).1
    have hsub : U k₂ ⊆ D.region \ TauCeti.filledHull (S k₀) := fun z hz ↦
      ⟨hk₂_in hz, fun hf ↦ disjoint_left.mp hk₂_disj_fill hz hf⟩
    exact closure_mono hsub hv_cl
  refine ⟨hd4, dst i₁, dst i₂, e i₁, e i₂, u i₁, u i₂, arc₀,
    he_inj i₁, he_inj i₂, harcPair_inj (hnxt_ne k₀),
    he_edges i₁, he_edges i₂, he_ne (perm.injective.ne (hnxt_ne k₀)),
    (he_verts i₁).1, (he_verts i₂).1, (he_verts i₁).2.1, (he_verts i₂).2.1,
    (he_verts i₁).2.2, (he_verts i₂).2.2,
    (hu_bounds i₁).1, (hu_bounds i₁).2, (hu_bounds i₂).1, (hu_bounds i₂).2,
    ?_, ?_, hsp_disj (perm.injective.ne (hnxt_ne k₀)), ?_, ?_, ?_, ?_, ?_⟩
  · refine Subset.antisymm (fun z ⟨h1, h2⟩ ↦ (hsp_P' i₁).subset ⟨h1, ?_⟩)
      (singleton_subset_iff.mpr ⟨by
        rw [Path.range_subpath, Set.uIcc_of_le (show (0 : I) ≤ u i₁ from (u i₁).2.1)]
        exact ⟨u i₁, ⟨(u i₁).2.1, le_rfl⟩, rfl⟩,
        arc₀.source_mem_range⟩)
    have h2' : z ∈ range (arcPair k₀ (nxt k₀)) := h2
    rw [harcPair_range (hnxt_ne k₀)] at h2'
    rcases h2' with ⟨t, -, rfl⟩; exact vCircleParam_mem eP t
  · refine Subset.antisymm (fun z ⟨h1, h2⟩ ↦ (hsp_P' i₂).subset ⟨h1, ?_⟩)
      (singleton_subset_iff.mpr ⟨by
        rw [Path.range_subpath, Set.uIcc_of_le (show (0 : I) ≤ u i₂ from (u i₂).2.1)]
        exact ⟨u i₂, ⟨(u i₂).2.1, le_rfl⟩, rfl⟩,
        arc₀.target_mem_range⟩)
    have h2' : z ∈ range (arcPair k₀ (nxt k₀)) := h2
    rw [harcPair_range (hnxt_ne k₀)] at h2'
    rcases h2' with ⟨t, -, rfl⟩; exact vCircleParam_mem eP t
  · rw [hS_eq]; exact hJk₀
  · rw [hS_eq]; exact hk₀_in
  · rw [hS_eq]; exact hv_cl_rem
  · rw [hS_eq]
    refine ⟨TauCeti.jordanInside (S₂ k_prev), hJ2_prev.isOpen_jordanInside, ?_, ?_⟩
    · intro z hz; rw [hS₂_prev_eq, hkprev_nxt]
      exact Or.inl (Or.inr ((hsp_Ioo_eq k₀).symm.subset hz))
    · rintro z ⟨hz2, hzD⟩; rw [hS₂_prev_eq, hkprev_nxt] at hz2
      rcases hz2 with (h1 | hsp) | h3
      · exact (disjoint_left.mp hprev_disj h1 hzD).elim
      · rw [hsp_Ioo_eq k₀] at hsp; rcases hsp with ⟨t, -, rfl⟩
        exact (disjoint_left.mp D.disjoint_region_locus hzD
          (D.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨_, he_edges i₁, mem_range_self t⟩)).elim
      · exact h3
  · rw [hS_eq]
    refine ⟨TauCeti.jordanInside (S₂ k₀), hJ2_cur.isOpen_jordanInside, ?_, ?_⟩
    · intro z hz; rw [hS₂_cur_eq]
      exact Or.inl (Or.inr ((hsp_Ioo_eq (nxt k₀)).symm.subset hz))
    · rintro z ⟨hz2, hzD⟩; rw [hS₂_cur_eq] at hz2
      rcases hz2 with (h1 | hsp) | h3
      · exact h1
      · rw [hsp_Ioo_eq (nxt k₀)] at hsp; rcases hsp with ⟨t, -, rfl⟩
        exact (disjoint_left.mp D.disjoint_region_locus hzD
          (D.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨_, he_edges i₂, mem_range_self t⟩)).elim
      · exact (disjoint_left.mp hnext_disj h3 hzD).elim

end

end Homeomorph.MappingClassGroup
