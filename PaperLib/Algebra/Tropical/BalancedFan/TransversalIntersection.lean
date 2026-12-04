module

public import PaperLib.Algebra.Tropical.BalancedFan.Balancing
public import PaperLib.Algebra.Tropical.StableIntersection
public import PaperLib.Geometry.Convex.PolyhedralFan.Basic

import Mathlib.Topology.MetricSpace.Basic
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Polyhedron.Boundary
import TauCeti.Geometry.Convex.Cone.Face.Exposed
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Transversal Shifts of Balanced Rational Fans and Local Constancy of Intersection Degree

This module develops shifted supports (`WeightedConeComplex.shiftedSupport`), transversal shift
predicates (`WeightedConeComplex.IsTransversalShift`), local intersection weights
(`WeightedConeComplex.transversalWeight`), and transversal intersection degrees
(`WeightedConeComplex.transversalInterDeg`) for weighted cone complexes in $\mathbb{R}^n$,
together with the relative-interior characterization and local constancy under perturbation for
complementary-dimensional balanced rational fans, plus $2$D witnesses on
`WeightedConeComplex.standardTropLineFan2D`.

## Main declarations

- `WeightedConeComplex.shiftedSupport`, `WeightedConeComplex.IsTransversalShift`,
  `WeightedConeComplex.inter_singleton_of_isTransversalShift`
- `WeightedConeComplex.transversalWeight`, `WeightedConeComplex.transversalWeight_eq_of_mem`,
  `WeightedConeComplex.transversalInterDeg`,
  `WeightedConeComplex.transversalInterDeg_eq_sum_pairs`
- `PointedCone.exists_codimOne_face_le_of_isFaceOf`,
  `PointedCone.IsStableConePair.coneSpan_inf_eq_bot`,
  `WeightedConeComplex.IsBalancedRationalFan.exists_mem_cones_ne_of_isFaceOf`
- `WeightedConeComplex.IsBalancedRationalFan.mem_intrinsicInterior_of_isTransversalShift`,
  `WeightedConeComplex.isTransversalShift_of_forall_mem_intrinsicInterior`,
  `WeightedConeComplex.exists_ball_isTransversalShift_of_isTransversalShift`
- `WeightedConeComplex.isTransversalShift_standardTropLineFan2D_witness`,
  `WeightedConeComplex.not_isTransversalShift_zero_witness`,
  `WeightedConeComplex.not_isTransversalShift_e0_witness`
-/

public section

namespace PointedCone

section StableConeAndFace

variable {n : ℕ}

/-- For a stable cone pair `(C₁, C₂)` with `C₁.coneDim + C₂.coneDim = n`, the linear spans
`C₁.coneSpan` and `C₂.coneSpan` meet trivially at `⊥`. -/
theorem IsStableConePair.coneSpan_inf_eq_bot {C₁ C₂ : PointedCone ℝ (Fin n → ℝ)}
    (h : PaperLib.PointedCone.IsStableConePair C₁ C₂) (hdim : C₁.coneDim + C₂.coneDim = n) :
    C₁.coneSpan ⊓ C₂.coneSpan = ⊥ := by
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq C₁.coneSpan C₂.coneSpan
  rw [h.1, ← coneDim_def, ← coneDim_def] at hgrass
  exact Submodule.finrank_eq_zero.mp (by omega)

/-- Two cones `C₁, C₂` with `C₁.coneDim + C₂.coneDim = n` and `C₁.coneSpan ⊓ C₂.coneSpan = ⊥`
form a stable cone pair. -/
theorem isStableConePair_of_coneSpan_inf_eq_bot {C₁ C₂ : PointedCone ℝ (Fin n → ℝ)}
    (hinf : C₁.coneSpan ⊓ C₂.coneSpan = ⊥) (hdim : C₁.coneDim + C₂.coneDim = n) :
    PaperLib.PointedCone.IsStableConePair C₁ C₂ := by
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq C₁.coneSpan C₂.coneSpan
  rw [hinf, finrank_bot, add_zero, ← coneDim_def, ← coneDim_def, hdim] at hgrass
  have hcone_inf : C₁ ⊓ C₂ = ⊥ := le_bot_iff.mp fun _ hx ↦
    (Submodule.mem_bot ℝ).mp (hinf ▸ ⟨C₁.subset_coneSpan hx.1, C₂.subset_coneSpan hx.2⟩)
  refine ⟨hgrass, ?_⟩
  rw [hcone_inf, coneDim_bot, zero_add, hdim]

private lemma map_comap_coneSpan_subtype {C F : PointedCone ℝ (Fin n → ℝ)} (hFC : F ≤ C) :
    (F.comap C.coneSpan.subtype).map C.coneSpan.subtype = F := by
  ext x; simp only [PointedCone.map, Submodule.mem_map]
  exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨⟨x, C.subset_coneSpan (hFC hx)⟩, hx, rfl⟩⟩

private lemma comap_coneSpan_fg_and_span {σ : PointedCone ℝ (Fin n → ℝ)} (hfg : σ.FG) :
    (σ.comap σ.coneSpan.subtype).FG ∧
      Submodule.span ℝ ((σ.comap σ.coneSpan.subtype : PointedCone ℝ σ.coneSpan) :
        Set σ.coneSpan) = ⊤ := by
  classical
  have hinj := Submodule.subtype_injective σ.coneSpan
  have hmap := map_comap_coneSpan_subtype (le_refl σ); obtain ⟨s, hs⟩ := hfg
  let sW : Finset σ.coneSpan :=
    s.attach.image fun v ↦ ⟨v.1, σ.subset_coneSpan (hs ▸ PointedCone.subset_hull v.2)⟩
  have hsW : PointedCone.hull ℝ (sW : Set σ.coneSpan) = σ.comap σ.coneSpan.subtype := by
    refine Submodule.map_injective_of_injective
      (f := (σ.coneSpan.subtype : σ.coneSpan →ₗ[Nonneg ℝ] (Fin n → ℝ))) hinj ?_
    change PointedCone.map σ.coneSpan.subtype (PointedCone.hull ℝ (sW : Set σ.coneSpan)) =
      PointedCone.map σ.coneSpan.subtype (σ.comap σ.coneSpan.subtype)
    rw [hmap, PointedCone.map, Submodule.map_span]
    rw [show (σ.coneSpan.subtype : σ.coneSpan →ₗ[Nonneg ℝ] (Fin n → ℝ)) '' (sW : Set σ.coneSpan) =
        (s : Set (Fin n → ℝ)) by
      ext y; refine ⟨fun ⟨_, hx, h⟩ ↦ ?_, fun hy ↦ ?_⟩
      · obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx); exact h ▸ hv ▸ v.2
      · exact ⟨⟨y, σ.subset_coneSpan (hs ▸ PointedCone.subset_hull hy)⟩,
          Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩), rfl⟩]
    exact hs
  refine ⟨⟨sW, hsW⟩, eq_top_iff.mpr fun x _ ↦ ?_⟩
  have hxm : σ.coneSpan.subtype x ∈ (Submodule.span ℝ
      ((σ.comap σ.coneSpan.subtype : PointedCone ℝ σ.coneSpan) : Set σ.coneSpan)).map
        σ.coneSpan.subtype := by
    rw [Submodule.map_span]; change (x : Fin n → ℝ) ∈ Submodule.span ℝ
      (((σ.comap σ.coneSpan.subtype).map σ.coneSpan.subtype : PointedCone ℝ _) : Set (Fin n → ℝ))
    rw [hmap, ← coneSpan_def]; exact x.2
  obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hxm; exact hinj hyx ▸ hy

/-- Every proper extremal face `τ` of a rational cone `σ` is contained in a codimension-one
extremal face `ρ` of `σ`. -/
theorem exists_codimOne_face_le_of_isFaceOf {σ τ : PointedCone ℝ (Fin n → ℝ)}
    (hσ : σ.IsRationalCone) (hτ : τ.IsFaceOf σ) (hne : τ ≠ σ) :
    ∃ ρ : PointedCone ℝ (Fin n → ℝ), τ ≤ ρ ∧ ρ.IsFaceOf σ ∧ ρ.coneDim + 1 = σ.coneDim := by
  classical
  let W := σ.coneSpan; let σ' : PointedCone ℝ W := σ.comap W.subtype
  let τ' : PointedCone ℝ W := τ.comap W.subtype
  obtain ⟨hσ'_fg, hσ'_span⟩ := comap_coneSpan_fg_and_span hσ.fg
  have hinj := Submodule.subtype_injective W
  have hmapσ := map_comap_coneSpan_subtype (le_refl σ)
  have hmapτ := map_comap_coneSpan_subtype hτ.le
  have hτ'_face : τ'.IsFaceOf σ' := (isFaceOf_map_iff hinj).mp (by rw [hmapτ, hmapσ]; exact hτ)
  have hτ'_ne : τ' ≠ σ' := fun h ↦ hne (by dsimp only [τ', σ'] at h; rw [← hmapτ, h, hmapσ])
  let p : Module.Dual ℝ W →ₗ[ℝ] Module.Dual ℝ W := LinearMap.id
  have hex : ∃ m : ℕ, ∃ S : Finset (Module.Dual ℝ W),
      S.card = m ∧ σ' = PointedCone.dual p (S : Set _) := by
    obtain ⟨S, hS⟩ := (PointedCone.fg_iff_dualFG (C := σ')).mp hσ'_fg
    exact ⟨S.card, S, rfl, hS.symm⟩
  obtain ⟨S, hSn, hσ'S⟩ := Nat.find_spec hex
  have hS_min : ∀ T : Finset (Module.Dual ℝ W), T.card < S.card →
      σ' ≠ PointedCone.dual p (T : Set _) :=
    fun T hc hEq ↦ Nat.find_min hex (hSn ▸ hc) ⟨T, rfl, hEq⟩
  have hS_nn : ∀ f ∈ S, ∀ x ∈ σ', 0 ≤ f x := fun f hf x hx ↦ (hσ'S ▸ hx) hf
  have hS_ne : ∀ f ∈ S, f ≠ 0 := fun f hf h0 ↦
    hS_min (S.erase f) (Finset.card_erase_lt_of_mem hf) <| by
      rw [hσ'S]; ext x
      simp only [SetLike.mem_coe, PointedCone.mem_dual, Finset.mem_erase, p, LinearMap.id_apply]
      exact ⟨fun h _ hg ↦ h hg.2, fun h g hg ↦
        (eq_or_ne g f).elim (fun hgf ↦ by subst hgf; simp [h0]) fun hne_gf ↦ h ⟨hne_gf, hg⟩⟩
  let gMap : S → (W →ᴬ[ℝ] ℝ) := fun f ↦ (-f.1.toContinuousLinearMap).toContinuousAffineMap
  have hgMap_app (h : S) (w : W) : gMap h w = -h.1 w := rfl
  have hpres : (σ' : Set W) = {x : W | ∀ f : S, gMap f x ≤ 0} := by
    ext x; simp only [SetLike.mem_coe, hσ'S, PointedCone.mem_dual, p, LinearMap.id_apply,
      Set.mem_ofPred_eq, hgMap_app, neg_nonpos, Subtype.forall]
  have hS_pos_wit : ∀ f ∈ S, ∃ q ∈ σ', 0 < f q := fun f hf ↦ by
    by_contra hno; push Not at hno; apply hS_ne f hf; ext w
    have hw : w ∈ Submodule.span ℝ (σ' : Set W) := hσ'_span ▸ trivial
    induction hw using Submodule.span_induction with
    | mem x hx => exact le_antisymm (hno x hx) (hS_nn f hf x hx)
    | zero => simp | add _ _ _ _ ha hb => simp [ha, hb] | smul _ _ _ ha => simp [ha]
  obtain ⟨f, hfS, hf_zero⟩ : ∃ f ∈ S, ∀ x ∈ τ', f x = 0 := by
    by_contra hnone; push Not at hnone
    have hwit : ∀ f ∈ S, ∃ x ∈ τ', 0 < f x := fun f hf ↦ by
      obtain ⟨x, hx, hfx⟩ := hnone f hf
      exact ⟨x, hx, lt_of_le_of_ne (hS_nn f hf x (hτ'_face.le hx)) hfx.symm⟩
    choose g_wit hg_mem hg_pos using hwit; let x₀ : W := S.attach.sum fun f ↦ g_wit f.1 f.2
    have hx₀_τ' : x₀ ∈ τ' := τ'.sum_mem fun f _ ↦ hg_mem f.1 f.2
    refine hτ'_ne (hτ'_face.eq_of_mem_intrinsicInterior ?_ hx₀_τ')
    rw [TauCeti.mem_intrinsicInterior_iff_forall_lt gMap hpres]
    refine ⟨hτ'_face.le hx₀_τ', fun f _ ↦ ?_⟩; rw [hgMap_app, neg_lt_zero, map_sum]
    exact lt_of_lt_of_le (hg_pos f.1 f.2) (Finset.single_le_sum
      (fun h _ ↦ hS_nn f.1 f.2 _ (hτ'_face.le (hg_mem h.1 h.2))) (Finset.mem_attach S f))
  obtain ⟨x₀, hx₀_int⟩ := (Set.nonempty_of_mem σ'.zero_mem).intrinsicInterior σ'.convex
  have hx₀_pos : ∀ g ∈ S, 0 < g x₀ := fun g hg ↦ by
    obtain ⟨q, hq, hfq⟩ := hS_pos_wit g hg
    have hlt := ((TauCeti.mem_intrinsicInterior_iff_forall_lt gMap hpres).mp hx₀_int).2
      ⟨g, hg⟩ ⟨q, hq, by rw [hgMap_app]; linarith⟩
    rw [hgMap_app] at hlt; linarith
  obtain ⟨y, hfy, hgy⟩ : ∃ y : W, f y < 0 ∧ ∀ g ∈ S, g ≠ f → 0 ≤ g y := by
    have hnot : ¬ PointedCone.dual p ((S.erase f : Finset (Module.Dual ℝ W)) : Set _) ≤ σ' :=
      fun h ↦ hS_min (S.erase f) (Finset.card_erase_lt_of_mem hfS) (le_antisymm
        (hσ'S ▸ PointedCone.dual_anti (Finset.coe_subset.mpr (Finset.erase_subset f S))) h)
    obtain ⟨y, hy_er, hy_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
    have hgy : ∀ g ∈ S, g ≠ f → 0 ≤ g y := fun g hg hne_gf ↦
      hy_er (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne_gf, hg⟩))
    refine ⟨y, by_contra fun hge ↦ ?_, hgy⟩; push Not at hge
    exact hy_not (hσ'S.symm ▸ fun g hg ↦ (eq_or_ne g f).elim (fun hgf ↦ hgf ▸ hge) (hgy g hg))
  let z : W := (-f y) • x₀ + (f x₀) • y
  have hfz : f z = 0 := by simp only [z, map_add, map_smul, smul_eq_mul]; ring
  have hgz : ∀ g ∈ S, g ≠ f → 0 < g z := fun g hg hne_gf ↦ by
    simp only [z, map_add, map_smul, smul_eq_mul]
    linarith [mul_pos (neg_pos.mpr hfy) (hx₀_pos g hg),
      mul_nonneg (hx₀_pos f hfS).le (hgy g hg hne_gf)]
  let ρ' : PointedCone ℝ W := σ' ⊓ PointedCone.ofSubmodule (LinearMap.ker f)
  have hz_mem : z ∈ ρ' := ⟨hσ'S.symm ▸ fun g hg ↦
    (eq_or_ne g f).elim (fun hgf ↦ hgf ▸ hfz.ge) fun hne_gf ↦ (hgz g hg hne_gf).le, hfz⟩
  have hρ'_span : Submodule.span ℝ (ρ' : Set W) = LinearMap.ker f := by
    refine le_antisymm (Submodule.span_le.mpr fun _ hx ↦ hx.2) fun u hu ↦ ?_
    let S' := S.erase f; let k : S' → ℝ := fun g ↦ max 0 (-g.1 u / g.1 z)
    let t : ℝ := 1 + ∑ g : S', k g
    have htz_mem : t • z + u ∈ ρ' := by
      refine ⟨hσ'S.symm ▸ fun g hg ↦ ?_, by simp [LinearMap.mem_ker.mp hu, hfz]⟩
      by_cases hgf : g = f
      · subst hgf; simp [p, hfz, LinearMap.mem_ker.mp hu]
      · have hk_le : -g u / g z ≤ ∑ g' : S', k g' := (le_max_right 0 _).trans
          (Finset.single_le_sum (f := k) (fun _ _ ↦ le_max_left 0 _)
            (Finset.mem_univ (⟨g, Finset.mem_erase.mpr ⟨hgf, hg⟩⟩ : S')))
        have hmul : -g u ≤ t * g z := (div_le_iff₀ (hgz g hg hgf)).mp (by linarith)
        simp only [p, LinearMap.id_apply, map_add, map_smul, smul_eq_mul]; linarith
    rw [show u = (t • z + u) - t • z by abel]
    exact Submodule.sub_mem _ (Submodule.subset_span htz_mem)
      (Submodule.smul_mem _ t (Submodule.subset_span hz_mem))
  have hker_dim : Module.finrank ℝ (LinearMap.ker f) + 1 = Module.finrank ℝ W := by
    obtain ⟨u, hu⟩ : ∃ u : W, f u ≠ 0 := by
      by_contra hno; push Not at hno; exact hS_ne f hfS (LinearMap.ext hno)
    have hrange : LinearMap.range f = ⊤ :=
      eq_top_iff.mpr fun r _ ↦ ⟨(r / f u) • u, by simp [div_mul_cancel₀ r hu]⟩
    have hrn := f.finrank_range_add_finrank_ker
    rw [hrange, finrank_top, Module.finrank_self] at hrn; omega
  let ρ : PointedCone ℝ (Fin n → ℝ) := ρ'.map W.subtype
  refine ⟨ρ, hmapτ ▸ Submodule.map_mono (le_inf hτ'_face.le fun x hx ↦ hf_zero x hx), ?_, ?_⟩
  · have h1 := (PointedCone.isFaceOf_inf_ker (hS_nn f hfS)).map W.subtype hinj; rwa [hmapσ] at h1
  · have hρ_span : ρ.coneSpan = (LinearMap.ker f).map W.subtype := by
      rw [coneSpan_def, ← hρ'_span, Submodule.map_span]; rfl
    rw [coneDim_def, hρ_span,
      (Submodule.equivMapOfInjective W.subtype hinj (LinearMap.ker f)).symm.finrank_eq,
      hker_dim, ← coneDim_def]

end StableConeAndFace

end PointedCone

namespace WeightedConeComplex

open Set Filter Topology
open scoped Pointwise

section TransversalDefs

variable {n : ℕ}

/-- Translate `(fun x ↦ v + x) '' F.support` of the support of a weighted cone complex `F` by
`v ∈ ℝⁿ`. -/
def shiftedSupport (F : WeightedConeComplex n) (v : Fin n → ℝ) : Set (Fin n → ℝ) :=
  (fun x ↦ v + x) '' F.support

/-- Definitional unfolding of `WeightedConeComplex.shiftedSupport`. -/
lemma shiftedSupport_def (F : WeightedConeComplex n) (v : Fin n → ℝ) :
    F.shiftedSupport v = (fun x ↦ v + x) '' F.support := by rfl

/-- Membership characterization for `WeightedConeComplex.shiftedSupport`. -/
@[simp, grind =]
lemma mem_shiftedSupport_iff {F : WeightedConeComplex n} {v x : Fin n → ℝ} :
    x ∈ F.shiftedSupport v ↔ x - v ∈ F.support := by
  simp only [shiftedSupport_def, Set.mem_image]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [← hyx, add_sub_cancel_left],
    fun hx ↦ ⟨x - v, hx, add_sub_cancel v x⟩⟩

/-- Translating by `0` leaves `F.support` unchanged. -/
@[simp, grind =]
lemma shiftedSupport_zero (F : WeightedConeComplex n) : F.shiftedSupport 0 = F.support := by
  ext x; simp

/-- If `σ ∈ F.cones` and `p - v ∈ σ`, then `p ∈ F.shiftedSupport v`. -/
lemma mem_shiftedSupport_of_mem {F : WeightedConeComplex n} {v : Fin n → ℝ}
    {σ : PointedCone ℝ (Fin n → ℝ)} (hσ : σ ∈ F.cones) {p : Fin n → ℝ} (hp : p - v ∈ σ) :
    p ∈ F.shiftedSupport v :=
  mem_shiftedSupport_iff.mpr (mem_support_iff.mpr ⟨σ, hσ, hp⟩)

/-- A shift `v : Fin n → ℝ` is a *transversal shift* of `(F₁, F₂)` if `(v + |F₁|) ∩ |F₂|` is
finite and every point `p ∈ (v + |F₁|) ∩ |F₂|` lies in `(v + σ₁) ∩ σ₂` for a unique facet pair
`(σ₁, σ₂) ∈ F₁.cones × F₂.cones`. -/
def IsTransversalShift (F₁ F₂ : WeightedConeComplex n) (v : Fin n → ℝ) : Prop :=
  (F₁.shiftedSupport v ∩ F₂.support).Finite ∧
    ∀ p ∈ F₁.shiftedSupport v ∩ F₂.support,
      ∃! pair : PointedCone ℝ (Fin n → ℝ) × PointedCone ℝ (Fin n → ℝ),
        pair.1 ∈ F₁.cones ∧ pair.2 ∈ F₂.cones ∧
          p ∈ (fun x ↦ v + x) '' (pair.1 : Set (Fin n → ℝ)) ∧ p ∈ pair.2

/-- Definitional unfolding of `WeightedConeComplex.IsTransversalShift`. -/
lemma isTransversalShift_def (F₁ F₂ : WeightedConeComplex n) (v : Fin n → ℝ) :
    F₁.IsTransversalShift F₂ v =
      ((F₁.shiftedSupport v ∩ F₂.support).Finite ∧
        ∀ p ∈ F₁.shiftedSupport v ∩ F₂.support,
          ∃! pair : PointedCone ℝ (Fin n → ℝ) × PointedCone ℝ (Fin n → ℝ),
            pair.1 ∈ F₁.cones ∧ pair.2 ∈ F₂.cones ∧
              p ∈ (fun x ↦ v + x) '' (pair.1 : Set (Fin n → ℝ)) ∧ p ∈ pair.2) := by rfl

/-- Equivalence unfolding `WeightedConeComplex.IsTransversalShift`. -/
@[grind =]
lemma isTransversalShift_iff {F₁ F₂ : WeightedConeComplex n} {v : Fin n → ℝ} :
    F₁.IsTransversalShift F₂ v ↔
      (F₁.shiftedSupport v ∩ F₂.support).Finite ∧
        ∀ p ∈ F₁.shiftedSupport v ∩ F₂.support,
          ∃! pair : PointedCone ℝ (Fin n → ℝ) × PointedCone ℝ (Fin n → ℝ),
            pair.1 ∈ F₁.cones ∧ pair.2 ∈ F₂.cones ∧
              p ∈ (fun x ↦ v + x) '' (pair.1 : Set (Fin n → ℝ)) ∧ p ∈ pair.2 := by
  exact Iff.rfl

/-- A transversal shift has finite support intersection `(v + |F₁|) ∩ |F₂|`. -/
lemma IsTransversalShift.finite_inter {F₁ F₂ : WeightedConeComplex n} {v : Fin n → ℝ}
    (h : F₁.IsTransversalShift F₂ v) : (F₁.shiftedSupport v ∩ F₂.support).Finite :=
  (isTransversalShift_iff.mp h).1

/-- Every point of `(v + |F₁|) ∩ |F₂|` under a transversal shift lies in a unique facet pair. -/
lemma IsTransversalShift.existsUnique_pair {F₁ F₂ : WeightedConeComplex n} {v : Fin n → ℝ}
    (h : F₁.IsTransversalShift F₂ v) {p : Fin n → ℝ}
    (hp : p ∈ F₁.shiftedSupport v ∩ F₂.support) :
    ∃! pair : PointedCone ℝ (Fin n → ℝ) × PointedCone ℝ (Fin n → ℝ),
      pair.1 ∈ F₁.cones ∧ pair.2 ∈ F₂.cones ∧
        p ∈ (fun x ↦ v + x) '' (pair.1 : Set (Fin n → ℝ)) ∧ p ∈ pair.2 :=
  (isTransversalShift_iff.mp h).2 p hp

private lemma mem_shifted_cone_iff {v p : Fin n → ℝ} {σ : PointedCone ℝ (Fin n → ℝ)} :
    p ∈ (fun x ↦ v + x) '' (σ : Set (Fin n → ℝ)) ↔ p - v ∈ σ :=
  ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [← hyx, add_sub_cancel_left],
    fun hp ↦ ⟨p - v, hp, add_sub_cancel v p⟩⟩

/-- Under a transversal shift `v`, whenever a facet pair `(σ₁, σ₂)` meets at `p`, their shifted
intersection `(v + σ₁) ∩ σ₂` is the singleton `{p}`. -/
theorem inter_singleton_of_isTransversalShift {F₁ F₂ : WeightedConeComplex n}
    {v p : Fin n → ℝ} (h : F₁.IsTransversalShift F₂ v) {σ₁ σ₂ : PointedCone ℝ (Fin n → ℝ)}
    (h₁ : σ₁ ∈ F₁.cones) (h₂ : σ₂ ∈ F₂.cones) (hp₁ : p - v ∈ σ₁) (hp₂ : p ∈ σ₂) :
    (fun x ↦ v + x) '' (σ₁ : Set (Fin n → ℝ)) ∩ (σ₂ : Set (Fin n → ℝ)) = {p} := by
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨mem_shifted_cone_iff.mpr hp₁, hp₂⟩, fun q hq ↦ ?_⟩
  by_contra hqp
  have hconv₁ : Convex ℝ ((fun x ↦ v + x) '' (σ₁ : Set (Fin n → ℝ))) := by
    convert σ₁.convex.vadd v using 1
  have hseg : segment ℝ p q ⊆ F₁.shiftedSupport v ∩ F₂.support :=
    ((hconv₁.inter σ₂.convex).segment_subset
      ⟨mem_shifted_cone_iff.mpr hp₁, hp₂⟩ hq).trans fun x ⟨hx₁, hx₂⟩ ↦
        ⟨mem_shiftedSupport_of_mem h₁ (mem_shifted_cone_iff.mp hx₁),
          mem_support_iff.mpr ⟨σ₂, h₂, hx₂⟩⟩
  have hinj : Function.Injective (fun t : Set.Icc (0 : ℝ) 1 ↦ (1 - t.1) • p + t.1 • q) := by
    intro s t hst; have hdiff := congrArg (· - p) hst
    have hsm : ∀ u : ℝ, (1 - u) • p + u • q - p = u • (q - p) := fun u ↦ by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [hsm s.1, hsm t.1] at hdiff
    rcases smul_eq_zero.mp (by rw [sub_smul, hdiff, sub_self] : (t.1 - s.1) • (q - p) = 0) with
      hts | h0
    · exact Subtype.ext (by linarith)
    · exact absurd (sub_eq_zero.mp h0) hqp
  have : Finite ↥(F₁.shiftedSupport v ∩ F₂.support) := h.finite_inter.to_subtype
  exact (Set.Icc_infinite (zero_lt_one : (0 : ℝ) < 1)) <| Set.finite_coe_iff.mp <|
    Finite.of_injective (fun t : Set.Icc (0 : ℝ) 1 ↦ (⟨(1 - t.1) • p + t.1 • q,
      hseg ⟨1 - t.1, t.1, sub_nonneg.mpr t.2.2, t.2.1, sub_add_cancel _ _, rfl⟩⟩ :
        ↥(F₁.shiftedSupport v ∩ F₂.support))) (fun _ _ he ↦ hinj (congrArg Subtype.val he))

/-- Local transversal intersection multiplicity at `p ∈ ℝⁿ`: if `p` lies in `(v + σ₁) ∩ σ₂` for
a unique facet pair `(σ₁, σ₂) ∈ F₁.cones × F₂.cones`, returns
`F₁.weight σ₁ * F₂.weight σ₂ * PaperLib.PointedCone.coneLatticeIndex σ₁ σ₂`; otherwise `0`. -/
noncomputable def transversalWeight (F₁ F₂ : WeightedConeComplex n) (v p : Fin n → ℝ) : ℕ := by
  classical
  exact if h : ∃! pair : PointedCone ℝ (Fin n → ℝ) × PointedCone ℝ (Fin n → ℝ),
      pair.1 ∈ F₁.cones ∧ pair.2 ∈ F₂.cones ∧
        p ∈ (fun x ↦ v + x) '' (pair.1 : Set (Fin n → ℝ)) ∧ p ∈ pair.2 then
    F₁.weight h.exists.choose.1 * F₂.weight h.exists.choose.2 *
      PaperLib.PointedCone.coneLatticeIndex h.exists.choose.1 h.exists.choose.2
  else 0

/-- Definitional unfolding of `WeightedConeComplex.transversalWeight`. -/
lemma transversalWeight_def (F₁ F₂ : WeightedConeComplex n) (v p : Fin n → ℝ) :
    F₁.transversalWeight F₂ v p =
      @dite ℕ (∃! pair : PointedCone ℝ (Fin n → ℝ) × PointedCone ℝ (Fin n → ℝ),
          pair.1 ∈ F₁.cones ∧ pair.2 ∈ F₂.cones ∧
            p ∈ (fun x ↦ v + x) '' (pair.1 : Set (Fin n → ℝ)) ∧ p ∈ pair.2)
        (Classical.propDecidable _)
        (fun h ↦ F₁.weight h.exists.choose.1 * F₂.weight h.exists.choose.2 *
          PaperLib.PointedCone.coneLatticeIndex h.exists.choose.1 h.exists.choose.2)
        (fun _ ↦ 0) := by rfl

/-- When `v` is a transversal shift and `(σ₁, σ₂) ∈ F₁.cones × F₂.cones` meets at `p`,
`F₁.transversalWeight F₂ v p` equals
`F₁.weight σ₁ * F₂.weight σ₂ * PaperLib.PointedCone.coneLatticeIndex σ₁ σ₂`. -/
theorem transversalWeight_eq_of_mem {F₁ F₂ : WeightedConeComplex n} {v p : Fin n → ℝ}
    {σ₁ σ₂ : PointedCone ℝ (Fin n → ℝ)} (hT : F₁.IsTransversalShift F₂ v)
    (h₁ : σ₁ ∈ F₁.cones) (h₂ : σ₂ ∈ F₂.cones) (hp₁ : p - v ∈ σ₁) (hp₂ : p ∈ σ₂) :
    F₁.transversalWeight F₂ v p =
      F₁.weight σ₁ * F₂.weight σ₂ * PaperLib.PointedCone.coneLatticeIndex σ₁ σ₂ := by
  classical
  rw [transversalWeight_def]; split_ifs with h
  · rw [(hT.existsUnique_pair ⟨mem_shiftedSupport_of_mem h₁ hp₁,
      mem_support_iff.mpr ⟨σ₂, h₂, hp₂⟩⟩).unique (y₂ := (σ₁, σ₂))
      h.exists.choose_spec ⟨h₁, h₂, mem_shifted_cone_iff.mpr hp₁, hp₂⟩]
  · exact absurd (hT.existsUnique_pair ⟨mem_shiftedSupport_of_mem h₁ hp₁,
      mem_support_iff.mpr ⟨σ₂, h₂, hp₂⟩⟩) h

/-- Outside `(v + |F₁|) ∩ |F₂|`, `WeightedConeComplex.transversalWeight` vanishes. -/
theorem transversalWeight_eq_zero_of_notMem {F₁ F₂ : WeightedConeComplex n} {v p : Fin n → ℝ}
    (hp : p ∉ F₁.shiftedSupport v ∩ F₂.support) : F₁.transversalWeight F₂ v p = 0 := by
  classical
  rw [transversalWeight_def]; split_ifs with h
  · obtain ⟨⟨_, σ₂⟩, ⟨h₁, h₂, hp₁, hp₂⟩, -⟩ := h
    exact absurd ⟨mem_shiftedSupport_of_mem h₁ (mem_shifted_cone_iff.mp hp₁),
      mem_support_iff.mpr ⟨σ₂, h₂, hp₂⟩⟩ hp
  · rfl

/-- Total transversal intersection degree of `(F₁, F₂)` at shift `v`: the finite sum of
`F₁.transversalWeight F₂ v p` over `p ∈ (v + |F₁|) ∩ |F₂|` when this intersection is finite, and
`0` otherwise. -/
noncomputable def transversalInterDeg (F₁ F₂ : WeightedConeComplex n) (v : Fin n → ℝ) : ℕ := by
  classical
  exact if h : (F₁.shiftedSupport v ∩ F₂.support).Finite then
    ∑ p ∈ h.toFinset, F₁.transversalWeight F₂ v p
  else 0

/-- Definitional unfolding of `WeightedConeComplex.transversalInterDeg`. -/
lemma transversalInterDeg_def (F₁ F₂ : WeightedConeComplex n) (v : Fin n → ℝ) :
    F₁.transversalInterDeg F₂ v =
      @dite ℕ (F₁.shiftedSupport v ∩ F₂.support).Finite (Classical.propDecidable _)
        (fun h ↦ ∑ p ∈ h.toFinset, F₁.transversalWeight F₂ v p) (fun _ ↦ 0) := by rfl

/-- Explicit finite-set sum formula for `transversalInterDeg` when `(v + |F₁|) ∩ |F₂|` is
finite. -/
theorem transversalInterDeg_eq_sum_toFinset {F₁ F₂ : WeightedConeComplex n} {v : Fin n → ℝ}
    (hfin : (F₁.shiftedSupport v ∩ F₂.support).Finite) :
    F₁.transversalInterDeg F₂ v = ∑ p ∈ hfin.toFinset, F₁.transversalWeight F₂ v p := by
  classical rw [transversalInterDeg_def]; split_ifs; congr 1

/-- Under a transversal shift `v`, `F₁.transversalInterDeg F₂ v` equals the sum of
`F₁.weight σ₁ * F₂.weight σ₂ * PaperLib.PointedCone.coneLatticeIndex σ₁ σ₂` over all facet pairs
`(σ₁, σ₂) ∈ F₁.cones ×ˢ F₂.cones` whose shifted intersection `(v + σ₁) ∩ σ₂` is nonempty. -/
theorem transversalInterDeg_eq_sum_pairs {F₁ F₂ : WeightedConeComplex n} {v : Fin n → ℝ}
    (hT : F₁.IsTransversalShift F₂ v) :
    F₁.transversalInterDeg F₂ v =
      ∑ pair ∈ @Finset.filter _ (fun pair ↦ ((fun x ↦ v + x) ''
          (pair.1 : Set (Fin n → ℝ)) ∩ (pair.2 : Set (Fin n → ℝ))).Nonempty)
          (Classical.decPred _) (F₁.cones ×ˢ F₂.cones),
        F₁.weight pair.1 * F₂.weight pair.2 *
          PaperLib.PointedCone.coneLatticeIndex pair.1 pair.2 := by
  classical
  let pick (p : Fin n → ℝ) (hp : p ∈ hT.finite_inter.toFinset) :=
    (hT.existsUnique_pair (hT.finite_inter.mem_toFinset.mp hp)).exists
  rw [transversalInterDeg_eq_sum_toFinset hT.finite_inter]
  refine Finset.sum_bij (fun p hp ↦ (pick p hp).choose) ?_ ?_ ?_ ?_
  · intro p hp; have hs := (pick p hp).choose_spec
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs.1, hs.2.1⟩, ⟨p, hs.2.2.1, hs.2.2.2⟩⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have h₁ := (pick p₁ hp₁).choose_spec; have h₂ := (pick p₂ hp₂).choose_spec; rw [heq] at h₁
    exact Set.mem_singleton_iff.mp ((inter_singleton_of_isTransversalShift hT h₂.1 h₂.2.1
      (mem_shifted_cone_iff.mp h₂.2.2.1) h₂.2.2.2) ▸ ⟨h₁.2.2.1, h₁.2.2.2⟩)
  · intro pair hpair
    rcases Finset.mem_filter.mp hpair with ⟨hprod, ⟨p, hp₁, hp₂⟩⟩
    rcases Finset.mem_product.mp hprod with ⟨h₁, h₂⟩
    have hpm : p ∈ F₁.shiftedSupport v ∩ F₂.support :=
      ⟨mem_shiftedSupport_of_mem h₁ (mem_shifted_cone_iff.mp hp₁),
        mem_support_iff.mpr ⟨pair.2, h₂, hp₂⟩⟩
    exact ⟨p, hT.finite_inter.mem_toFinset.mpr hpm, (hT.existsUnique_pair hpm).unique
      (pick p (hT.finite_inter.mem_toFinset.mpr hpm)).choose_spec ⟨h₁, h₂, hp₁, hp₂⟩⟩
  · intro p hp; have hs := (pick p hp).choose_spec
    exact transversalWeight_eq_of_mem hT hs.1 hs.2.1 (mem_shifted_cone_iff.mp hs.2.2.1) hs.2.2.2

end TransversalDefs

section BalancedFanTransversality

variable {n : ℕ}

/-- In a balanced rational fan `F`, every codimension-one extremal face `ρ` of a facet `σ ∈
F.cones` is also a face of another facet `σ' ≠ σ` in `F.cones`. -/
theorem IsBalancedRationalFan.exists_mem_cones_ne_of_isFaceOf {F : WeightedConeComplex n}
    (hF : F.IsBalancedRationalFan) {σ ρ : PointedCone ℝ (Fin n → ℝ)} (hσ : σ ∈ F.cones)
    (hρ : ρ.IsFaceOf σ) (hdim : ρ.coneDim + 1 = σ.coneDim) :
    ∃ σ' ∈ F.cones, σ' ≠ σ ∧ ρ.IsFaceOf σ' := by
  by_contra hnone; push Not at hnone
  have hinc : F.incidentRidgeFacets ρ = {σ} := by
    ext τ; rw [mem_incidentRidgeFacets_iff, Finset.mem_singleton]
    exact ⟨fun ⟨hτ, hτface, _⟩ ↦ by_contra fun hne ↦ hnone τ hτ hne hτface,
      by rintro rfl; exact ⟨hσ, hρ, hdim⟩⟩
  obtain ⟨v, hv⟩ := (hF.isRationalCone hσ).exists_isOutwardRidgeGenerator hρ hdim
  have hbal := hF.isBalancedAtRidge ⟨σ, hσ, hρ, hdim⟩ (fun _ ↦ v) fun τ hτ ↦ by
    rw [hinc, Finset.mem_singleton] at hτ; exact hτ ▸ hv
  rw [hinc, Finset.sum_singleton, ← Nat.cast_smul_eq_nsmul ℤ, intVecToReal_zsmul] at hbal
  have hv_mem := ρ.coneSpan.smul_mem ((F.weight σ : ℝ)⁻¹) hbal
  have heq : ((F.weight σ : ℝ)⁻¹ * ((F.weight σ : ℤ) : ℝ)) = 1 := by
    push_cast; exact inv_mul_cancel₀ (Nat.cast_pos.mpr (hF.weight_pos hσ)).ne'
  rw [smul_smul, heq, one_smul] at hv_mem
  exact hv.notMem_coneSpan hv_mem

private lemma direction_affineSpan_cone (σ : PointedCone ℝ (Fin n → ℝ)) :
    (affineSpan ℝ (σ : Set (Fin n → ℝ))).direction = σ.coneSpan := by
  rw [direction_affineSpan]; refine le_antisymm ?_ ?_
  · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
    exact σ.coneSpan.sub_mem (σ.subset_coneSpan hx) (σ.subset_coneSpan hy)
  · rw [PointedCone.coneSpan_def, Submodule.span_le]
    exact fun x hx ↦ by simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hx σ.zero_mem

private lemma coe_affineSpan_eq_coneSpan (σ : PointedCone ℝ (Fin n → ℝ)) :
    (affineSpan ℝ (σ : Set (Fin n → ℝ)) : Set (Fin n → ℝ)) = (σ.coneSpan : Set (Fin n → ℝ)) := by
  ext x; have h0 : (0 : Fin n → ℝ) ∈ affineSpan ℝ (σ : Set (Fin n → ℝ)) :=
    subset_affineSpan ℝ _ σ.zero_mem
  rw [← direction_affineSpan_cone σ]
  exact ⟨fun hx ↦ by simpa using AffineSubspace.vsub_mem_direction hx h0,
    fun hx ↦ by simpa using AffineSubspace.vadd_mem_of_mem_direction hx h0⟩

private lemma coneSpan_inf_eq_bot_of_inter_singleton {v p : Fin n → ℝ}
    {σ₁ σ₂ : PointedCone ℝ (Fin n → ℝ)}
    (hp₁ : p - v ∈ intrinsicInterior ℝ (σ₁ : Set (Fin n → ℝ)))
    (hp₂ : p ∈ intrinsicInterior ℝ (σ₂ : Set (Fin n → ℝ)))
    (hsing : (fun x ↦ v + x) '' (σ₁ : Set (Fin n → ℝ)) ∩ (σ₂ : Set (Fin n → ℝ)) = {p}) :
    σ₁.coneSpan ⊓ σ₂.coneSpan = ⊥ := by
  rw [eq_bot_iff]; intro w ⟨hw₁, hw₂⟩
  have hev₁ := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hp₁
    (by rwa [direction_affineSpan_cone])
  have hev₂ := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hp₂
    (by rwa [direction_affineSpan_cone])
  obtain ⟨ε, ⟨hε₁, hε₂⟩, hε_pos⟩ := (((hev₁.and hev₂).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hadd : p + ε • w = v + ((p - v) + ε • w) := by abel
  have hp_eq : p + ε • w = p :=
    Set.mem_singleton_iff.mp (hsing ▸ ⟨⟨(p - v) + ε • w, hε₁, hadd.symm⟩, hε₂⟩)
  exact (Submodule.mem_bot ℝ).mpr
    ((smul_eq_zero.mp (by simpa using congrArg (· - p) hp_eq)).resolve_left
      (Set.mem_Ioi.mp hε_pos).ne')

private lemma mem_intrinsicInterior_of_unique_cone {F : WeightedConeComplex n}
    (hF : F.IsBalancedRationalFan) {σ : PointedCone ℝ (Fin n → ℝ)} (hσ : σ ∈ F.cones)
    {x : Fin n → ℝ} (hx : x ∈ σ) (huniq : ∀ σ' ∈ F.cones, x ∈ σ' → σ' = σ) :
    x ∈ intrinsicInterior ℝ (σ : Set (Fin n → ℝ)) := by
  obtain ⟨τ, ⟨hτ_face, hxτ⟩, -⟩ :=
    PointedCone.FG.existsUnique_isFaceOf_mem_intrinsicInterior (hF.isRationalCone hσ).fg hx
  by_cases hτ_eq : τ = σ
  · exact hτ_eq ▸ hxτ
  · obtain ⟨ρ, hτρ, hρ_face, hρ_dim⟩ :=
      PointedCone.exists_codimOne_face_le_of_isFaceOf (hF.isRationalCone hσ) hτ_face hτ_eq
    obtain ⟨σ', hσ', hne, hρ_face'⟩ := hF.exists_mem_cones_ne_of_isFaceOf hσ hρ_face hρ_dim
    exact absurd (huniq σ' hσ' (hρ_face'.le (hτρ (intrinsicInterior_subset hxτ)))) hne

/-- If `F₁, F₂` are complementary-dimensional balanced rational fans and `v` is a transversal
shift, then every intersecting facet pair `(σ₁, σ₂)` at `p` meets at `p` strictly in the relative
interiors of `σ₁` and `σ₂`, forms a stable cone pair, and satisfies `(v + σ₁) ∩ σ₂ = {p}`. -/
theorem IsBalancedRationalFan.mem_intrinsicInterior_of_isTransversalShift
    {F₁ F₂ : WeightedConeComplex n} (hF₁ : F₁.IsBalancedRationalFan)
    (hF₂ : F₂.IsBalancedRationalFan) (hdim : F₁.complexDim + F₂.complexDim = n)
    {v p : Fin n → ℝ} (hT : F₁.IsTransversalShift F₂ v)
    {σ₁ σ₂ : PointedCone ℝ (Fin n → ℝ)} (h₁ : σ₁ ∈ F₁.cones) (h₂ : σ₂ ∈ F₂.cones)
    (hp₁ : p - v ∈ σ₁) (hp₂ : p ∈ σ₂) :
    p - v ∈ intrinsicInterior ℝ (σ₁ : Set (Fin n → ℝ)) ∧
      p ∈ intrinsicInterior ℝ (σ₂ : Set (Fin n → ℝ)) ∧
      PaperLib.PointedCone.IsStableConePair σ₁ σ₂ ∧
      (fun x ↦ v + x) '' (σ₁ : Set (Fin n → ℝ)) ∩ (σ₂ : Set (Fin n → ℝ)) = {p} := by
  have hp_mem : p ∈ F₁.shiftedSupport v ∩ F₂.support :=
    ⟨mem_shiftedSupport_of_mem h₁ hp₁, mem_support_iff.mpr ⟨σ₂, h₂, hp₂⟩⟩
  have hint₁ : p - v ∈ intrinsicInterior ℝ (σ₁ : Set (Fin n → ℝ)) :=
    mem_intrinsicInterior_of_unique_cone hF₁ h₁ hp₁ fun σ₁' h₁' hp₁' ↦ congrArg Prod.fst <|
      (hT.existsUnique_pair hp_mem).unique (y₁ := (σ₁', σ₂)) (y₂ := (σ₁, σ₂))
        ⟨h₁', h₂, mem_shifted_cone_iff.mpr hp₁', hp₂⟩
        ⟨h₁, h₂, mem_shifted_cone_iff.mpr hp₁, hp₂⟩
  have hint₂ : p ∈ intrinsicInterior ℝ (σ₂ : Set (Fin n → ℝ)) :=
    mem_intrinsicInterior_of_unique_cone hF₂ h₂ hp₂ fun σ₂' h₂' hp₂' ↦ congrArg Prod.snd <|
      (hT.existsUnique_pair hp_mem).unique (y₁ := (σ₁, σ₂')) (y₂ := (σ₁, σ₂))
        ⟨h₁, h₂', mem_shifted_cone_iff.mpr hp₁, hp₂'⟩
        ⟨h₁, h₂, mem_shifted_cone_iff.mpr hp₁, hp₂⟩
  have hsing := inter_singleton_of_isTransversalShift hT h₁ h₂ hp₁ hp₂
  exact ⟨hint₁, hint₂, PointedCone.isStableConePair_of_coneSpan_inf_eq_bot
    (coneSpan_inf_eq_bot_of_inter_singleton hint₁ hint₂ hsing)
    (by rw [hF₁.isPureComplex σ₁ h₁, hF₂.isPureComplex σ₂ h₂, hdim]), hsing⟩

/-- Converse criterion for transversality: if `F₁, F₂` are complementary-dimensional pure
polyhedral quasifans and every point `p ∈ (v + σ₁) ∩ σ₂` lies in the relative interiors of
`σ₁` and `σ₂` with `(σ₁, σ₂)` stable, then `v` is a transversal shift of `(F₁, F₂)`. -/
theorem isTransversalShift_of_forall_mem_intrinsicInterior {F₁ F₂ : WeightedConeComplex n}
    (hQ₁ : F₁.IsPolyhedralQuasifan) (hQ₂ : F₂.IsPolyhedralQuasifan)
    (hP₁ : F₁.IsPureComplex) (hP₂ : F₂.IsPureComplex)
    (hdim : F₁.complexDim + F₂.complexDim = n) {v : Fin n → ℝ}
    (hint : ∀ σ₁ ∈ F₁.cones, ∀ σ₂ ∈ F₂.cones, ∀ p : Fin n → ℝ,
      p - v ∈ σ₁ → p ∈ σ₂ →
        p - v ∈ intrinsicInterior ℝ (σ₁ : Set (Fin n → ℝ)) ∧
          p ∈ intrinsicInterior ℝ (σ₂ : Set (Fin n → ℝ)) ∧
          PaperLib.PointedCone.IsStableConePair σ₁ σ₂) :
    F₁.IsTransversalShift F₂ v := by
  have hsub : ∀ σ₁ ∈ F₁.cones, ∀ σ₂ ∈ F₂.cones,
      (((fun x ↦ v + x) '' (σ₁ : Set (Fin n → ℝ))) ∩ (σ₂ : Set (Fin n → ℝ))).Subsingleton := by
    intro σ₁ h₁ σ₂ h₂ p hp q hq
    have hinf := PointedCone.IsStableConePair.coneSpan_inf_eq_bot
      (hint σ₁ h₁ σ₂ h₂ p (mem_shifted_cone_iff.mp hp.1) hp.2).2.2
      (by rw [hP₁ σ₁ h₁, hP₂ σ₂ h₂, hdim])
    have hdiff₁ : p - q ∈ σ₁.coneSpan := by
      rw [show p - q = (p - v) - (q - v) by abel]
      exact σ₁.coneSpan.sub_mem (σ₁.subset_coneSpan (mem_shifted_cone_iff.mp hp.1))
        (σ₁.subset_coneSpan (mem_shifted_cone_iff.mp hq.1))
    exact sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp (hinf ▸
      ⟨hdiff₁, σ₂.coneSpan.sub_mem (σ₂.subset_coneSpan hp.2) (σ₂.subset_coneSpan hq.2)⟩))
  have hfin : (F₁.shiftedSupport v ∩ F₂.support).Finite := by
    have heq : F₁.shiftedSupport v ∩ F₂.support = ⋃ p ∈ F₁.cones ×ˢ F₂.cones,
        ((fun x ↦ v + x) '' (p.1 : Set (Fin n → ℝ)) ∩ (p.2 : Set (Fin n → ℝ))) := by
      ext x; simp only [Set.mem_inter_iff, mem_shiftedSupport_iff, mem_support_iff,
        Set.mem_iUnion, Finset.mem_product, exists_prop, Prod.exists]
      exact ⟨fun ⟨⟨σ₁, h₁, hx₁⟩, ⟨σ₂, h₂, hx₂⟩⟩ ↦
          ⟨σ₁, σ₂, ⟨h₁, h₂⟩, mem_shifted_cone_iff.mpr hx₁, hx₂⟩,
        fun ⟨σ₁, σ₂, ⟨h₁, h₂⟩, hx₁, hx₂⟩ ↦ ⟨⟨σ₁, h₁, mem_shifted_cone_iff.mp hx₁⟩, ⟨σ₂, h₂, hx₂⟩⟩⟩
    rw [heq]; exact (F₁.cones ×ˢ F₂.cones).finite_toSet.biUnion fun pair hpair ↦
      (hsub pair.1 (Finset.mem_product.mp hpair).1 pair.2 (Finset.mem_product.mp hpair).2).finite
  refine ⟨hfin, fun p hp ↦ ?_⟩
  obtain ⟨σ₁, h₁, hpσ₁⟩ := mem_support_iff.mp (mem_shiftedSupport_iff.mp hp.1)
  obtain ⟨σ₂, h₂, hpσ₂⟩ := mem_support_iff.mp hp.2
  refine ⟨(σ₁, σ₂), ⟨h₁, h₂, mem_shifted_cone_iff.mpr hpσ₁, hpσ₂⟩, ?_⟩
  rintro ⟨τ₁, τ₂⟩ ⟨hτ₁, hτ₂, hpτ₁, hpτ₂⟩
  have hpτ₁' := mem_shifted_cone_iff.mp hpτ₁
  have hq := fun {F : WeightedConeComplex n} (hQ : F.IsPolyhedralQuasifan)
      {σ τ : PointedCone ℝ (Fin n → ℝ)} (hσ : σ ∈ F.cones) (hτ : τ ∈ F.cones) {x : Fin n → ℝ}
      (hxσ : x ∈ intrinsicInterior ℝ (σ : Set (Fin n → ℝ)))
      (hxτ : x ∈ intrinsicInterior ℝ (τ : Set (Fin n → ℝ))) ↦
    ((hQ.inf_isFaceOf_right ⟨σ, hσ, PointedCone.IsFaceOf.refl σ⟩
        ⟨τ, hτ, PointedCone.IsFaceOf.refl τ⟩).eq_of_mem_intrinsicInterior hxτ
        ⟨intrinsicInterior_subset hxσ, intrinsicInterior_subset hxτ⟩).symm.trans
      ((hQ.2.2.2 σ ⟨σ, hσ, PointedCone.IsFaceOf.refl σ⟩ τ
        ⟨τ, hτ, PointedCone.IsFaceOf.refl τ⟩).eq_of_mem_intrinsicInterior hxσ
        ⟨intrinsicInterior_subset hxσ, intrinsicInterior_subset hxτ⟩)
  exact Prod.ext
    (hq hQ₁ h₁ hτ₁ (hint σ₁ h₁ σ₂ h₂ p hpσ₁ hpσ₂).1 (hint τ₁ hτ₁ τ₂ hτ₂ p hpτ₁' hpτ₂).1)
    (hq hQ₂ h₂ hτ₂ (hint σ₁ h₁ σ₂ h₂ p hpσ₁ hpσ₂).2.1 (hint τ₁ hτ₁ τ₂ hτ₂ p hpτ₁' hpτ₂).2.1)

private lemma exists_ball_disjoint_of_empty {σ₁ σ₂ : PointedCone ℝ (Fin n → ℝ)}
    (h₁ : σ₁.IsRationalCone) (h₂ : σ₂.IsRationalCone) {v : Fin n → ℝ}
    (hemp : ¬ ((fun x ↦ v + x) '' (σ₁ : Set (Fin n → ℝ)) ∩ (σ₂ : Set (Fin n → ℝ))).Nonempty) :
    ∃ δ > 0, ∀ v' ∈ Metric.ball v δ,
      ¬ ((fun x ↦ v' + x) '' (σ₁ : Set (Fin n → ℝ)) ∩ (σ₂ : Set (Fin n → ℝ))).Nonempty := by
  let K : PointedCone ℝ (Fin n → ℝ) := σ₂ ⊔ σ₁.map (-LinearMap.id : _ →ₗ[ℝ] _)
  have hK_closed : IsClosed (K : Set (Fin n → ℝ)) :=
    PointedCone.FG.isClosed (h₂.fg.sup (h₁.fg.map _))
  have hv_notMem : v ∉ (K : Set (Fin n → ℝ)) := fun hvK ↦ by
    rcases Submodule.mem_sup.mp hvK with ⟨x₂, hx₂, y, hy, hyx⟩
    rcases PointedCone.mem_map.mp hy with ⟨x₁, hx₁, rfl⟩
    have hsub : x₂ - v = x₁ := sub_eq_iff_eq_add.mpr <| by
      have : x₂ + -x₁ = v := by simpa using hyx
      rw [← this]; abel
    exact hemp ⟨x₂, mem_shifted_cone_iff.mpr (hsub ▸ hx₁), hx₂⟩
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hK_closed.isOpen_compl v hv_notMem
  refine ⟨δ, hδ_pos, fun v' hv' ⟨p, hp₁, hp₂⟩ ↦ hδ_ball hv' ?_⟩
  rw [show v' = p + (-(p - v')) by abel]
  exact Submodule.add_mem _ (Submodule.mem_sup_left hp₂)
    (Submodule.mem_sup_right (PointedCone.mem_map.mpr ⟨p - v', mem_shifted_cone_iff.mp hp₁, rfl⟩))

private noncomputable def stableSpanEquiv {σ₁ σ₂ : PointedCone ℝ (Fin n → ℝ)}
    (hsup : σ₁.coneSpan ⊔ σ₂.coneSpan = ⊤) (hinf : σ₁.coneSpan ⊓ σ₂.coneSpan = ⊥) :
    (↥σ₁.coneSpan × ↥σ₂.coneSpan) ≃ₗ[ℝ] (Fin n → ℝ) :=
  let φ : ↥σ₁.coneSpan × ↥σ₂.coneSpan →ₗ[ℝ] (Fin n → ℝ) :=
    σ₂.coneSpan.subtype.comp (LinearMap.snd ℝ ↥σ₁.coneSpan ↥σ₂.coneSpan) -
      σ₁.coneSpan.subtype.comp (LinearMap.fst ℝ ↥σ₁.coneSpan ↥σ₂.coneSpan)
  LinearEquiv.ofBijective φ
    ⟨LinearMap.ker_eq_bot.mp (by
      rw [eq_bot_iff]; rintro ⟨x₁, x₂⟩ hx
      have heq : (x₁ : Fin n → ℝ) = (x₂ : Fin n → ℝ) := (sub_eq_zero.mp hx).symm
      have h1 : (x₁ : Fin n → ℝ) ∈ σ₁.coneSpan ⊓ σ₂.coneSpan := ⟨x₁.2, heq ▸ x₂.2⟩
      have h2 : (x₂ : Fin n → ℝ) ∈ σ₁.coneSpan ⊓ σ₂.coneSpan := ⟨heq ▸ x₁.2, x₂.2⟩
      rw [hinf, Submodule.mem_bot] at h1 h2
      exact (Submodule.mem_bot ℝ).mpr (Prod.ext (Subtype.ext h1) (Subtype.ext h2))),
    fun u ↦ by
      rcases Submodule.mem_sup.mp (hsup ▸ trivial : u ∈ σ₁.coneSpan ⊔ σ₂.coneSpan) with
        ⟨y₁, hy₁, y₂, hy₂, rfl⟩
      exact ⟨(⟨-y₁, σ₁.coneSpan.neg_mem hy₁⟩, ⟨y₂, hy₂⟩), by change y₂ - (-y₁) = y₁ + y₂; abel⟩⟩

private lemma stableSpanEquiv_apply {σ₁ σ₂ : PointedCone ℝ (Fin n → ℝ)}
    (hsup : σ₁.coneSpan ⊔ σ₂.coneSpan = ⊤) (hinf : σ₁.coneSpan ⊓ σ₂.coneSpan = ⊥)
    (x : ↥σ₁.coneSpan × ↥σ₂.coneSpan) :
    stableSpanEquiv hsup hinf x = (x.2 : Fin n → ℝ) - (x.1 : Fin n → ℝ) := rfl

private lemma exists_ball_active_of_nonempty {F₁ F₂ : WeightedConeComplex n}
    (hF₁ : F₁.IsBalancedRationalFan) (hF₂ : F₂.IsBalancedRationalFan)
    (hdim : F₁.complexDim + F₂.complexDim = n) {v : Fin n → ℝ}
    (hT : F₁.IsTransversalShift F₂ v) {σ₁ σ₂ : PointedCone ℝ (Fin n → ℝ)}
    (h₁ : σ₁ ∈ F₁.cones) (h₂ : σ₂ ∈ F₂.cones)
    (hne : ((fun x ↦ v + x) '' (σ₁ : Set (Fin n → ℝ)) ∩ (σ₂ : Set (Fin n → ℝ))).Nonempty) :
    ∃ δ > 0, ∀ v' ∈ Metric.ball v δ,
      ((fun x ↦ v' + x) '' (σ₁ : Set (Fin n → ℝ)) ∩ (σ₂ : Set (Fin n → ℝ))).Nonempty ∧
      ∀ p : Fin n → ℝ, p - v' ∈ σ₁ → p ∈ σ₂ →
        p - v' ∈ intrinsicInterior ℝ (σ₁ : Set (Fin n → ℝ)) ∧
          p ∈ intrinsicInterior ℝ (σ₂ : Set (Fin n → ℝ)) ∧
          PaperLib.PointedCone.IsStableConePair σ₁ σ₂ := by
  rcases hne with ⟨p₀, hp₀₁, hp₀₂⟩
  obtain ⟨hint₁, hint₂, hst, -⟩ := hF₁.mem_intrinsicInterior_of_isTransversalShift
    hF₂ hdim hT h₁ h₂ (mem_shifted_cone_iff.mp hp₀₁) hp₀₂
  have hsup := hst.coneSpan_sup_eq_top
  have hinf := PointedCone.IsStableConePair.coneSpan_inf_eq_bot hst
    (by rw [hF₁.isPureComplex σ₁ h₁, hF₂.isPureComplex σ₂ h₂, hdim])
  let e := stableSpanEquiv hsup hinf
  let g₁ : (Fin n → ℝ) → ↥(affineSpan ℝ (σ₁ : Set (Fin n → ℝ))) := fun w ↦
    ⟨((e.symm w).1 : Fin n → ℝ), (coe_affineSpan_eq_coneSpan σ₁).ge (e.symm w).1.2⟩
  let g₂ : (Fin n → ℝ) → ↥(affineSpan ℝ (σ₂ : Set (Fin n → ℝ))) := fun w ↦
    ⟨((e.symm w).2 : Fin n → ℝ), (coe_affineSpan_eq_coneSpan σ₂).ge (e.symm w).2.2⟩
  have hg₁_cont : Continuous g₁ := ((σ₁.coneSpan.subtype.comp
    ((LinearMap.fst ℝ ↥σ₁.coneSpan ↥σ₂.coneSpan).comp e.symm.toLinearMap))
    |>.continuous_of_finiteDimensional).subtype_mk _
  have hg₂_cont : Continuous g₂ := ((σ₂.coneSpan.subtype.comp
    ((LinearMap.snd ℝ ↥σ₁.coneSpan ↥σ₂.coneSpan).comp e.symm.toLinearMap))
    |>.continuous_of_finiteDimensional).subtype_mk _
  have hesymm : e.symm v = (⟨p₀ - v, σ₁.subset_coneSpan (mem_shifted_cone_iff.mp hp₀₁)⟩,
      ⟨p₀, σ₂.subset_coneSpan hp₀₂⟩) := e.symm_apply_eq.mpr (by change v = p₀ - (p₀ - v); abel)
  obtain ⟨y₁, hy₁, hy₁_eq⟩ := mem_intrinsicInterior.mp hint₁
  obtain ⟨y₂, hy₂, hy₂_eq⟩ := mem_intrinsicInterior.mp hint₂
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage hg₁_cont) v
    ((Subtype.ext (by simp [g₁, hesymm, hy₁_eq]) : g₁ v = y₁) ▸ hy₁)
  obtain ⟨δ₂, hδ₂_pos, hδ₂_ball⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage hg₂_cont) v
    ((Subtype.ext (by simp [g₂, hesymm, hy₂_eq]) : g₂ v = y₂) ▸ hy₂)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun v' hv' ↦ ?_⟩
  have hm₁ : (g₁ v' : Fin n → ℝ) ∈ intrinsicInterior ℝ (σ₁ : Set (Fin n → ℝ)) :=
    ⟨g₁ v', hδ₁_ball (Metric.ball_subset_ball (min_le_left _ _) hv'), rfl⟩
  have hm₂ : (g₂ v' : Fin n → ℝ) ∈ intrinsicInterior ℝ (σ₂ : Set (Fin n → ℝ)) :=
    ⟨g₂ v', hδ₂_ball (Metric.ball_subset_ball (min_le_right _ _) hv'), rfl⟩
  have hdiff_eq : (g₂ v' : Fin n → ℝ) - (g₁ v' : Fin n → ℝ) = v' := by
    have heapp : stableSpanEquiv hsup hinf (e.symm v') = v' := e.apply_symm_apply v'
    rwa [stableSpanEquiv_apply] at heapp
  have hsub : (g₂ v' : Fin n → ℝ) - v' = (g₁ v' : Fin n → ℝ) := calc
    (g₂ v' : Fin n → ℝ) - v' =
        (g₂ v' : Fin n → ℝ) - ((g₂ v' : Fin n → ℝ) - (g₁ v' : Fin n → ℝ)) := by rw [hdiff_eq]
    _ = (g₁ v' : Fin n → ℝ) := by abel
  refine ⟨⟨(g₂ v' : Fin n → ℝ), mem_shifted_cone_iff.mpr (hsub ▸ intrinsicInterior_subset hm₁),
      intrinsicInterior_subset hm₂⟩, fun p hp₁ hp₂ ↦ ?_⟩
  have hpsymm : e.symm v' = (⟨p - v', σ₁.subset_coneSpan hp₁⟩, ⟨p, σ₂.subset_coneSpan hp₂⟩) :=
    e.symm_apply_eq.mpr (by change v' = p - (p - v'); abel)
  exact ⟨(by simpa [g₁] using (congrArg (fun z : ↥σ₁.coneSpan × ↥σ₂.coneSpan ↦
        (z.1 : Fin n → ℝ)) hpsymm).symm) ▸ hm₁,
    (by simpa [g₂] using (congrArg (fun z : ↥σ₁.coneSpan × ↥σ₂.coneSpan ↦
        (z.2 : Fin n → ℝ)) hpsymm).symm) ▸ hm₂, hst⟩

/-- **Openness and local constancy of transversal intersection degree**: if `F₁, F₂` are
complementary-dimensional balanced rational fans and `v` is a transversal shift, then there exists
`ε > 0` such that every `v' ∈ Metric.ball v ε` is also a transversal shift with the same
transversal intersection degree. -/
theorem exists_ball_isTransversalShift_of_isTransversalShift
    {F₁ F₂ : WeightedConeComplex n} (hF₁ : F₁.IsBalancedRationalFan)
    (hF₂ : F₂.IsBalancedRationalFan) (hdim : F₁.complexDim + F₂.complexDim = n)
    {v : Fin n → ℝ} (hT : F₁.IsTransversalShift F₂ v) :
    ∃ ε > 0, ∀ v' ∈ Metric.ball v ε, F₁.IsTransversalShift F₂ v' ∧
      F₁.transversalInterDeg F₂ v' = F₁.transversalInterDeg F₂ v := by
  classical
  let P := F₁.cones ×ˢ F₂.cones
  let Act (w : Fin n → ℝ) (q : PointedCone ℝ (Fin n → ℝ) × PointedCone ℝ (Fin n → ℝ)) :=
    ((fun x ↦ w + x) '' (q.1 : Set (Fin n → ℝ)) ∩ (q.2 : Set (Fin n → ℝ))).Nonempty
  have hex : ∀ q : PointedCone ℝ (Fin n → ℝ) × PointedCone ℝ (Fin n → ℝ), ∃ δ > 0, q ∈ P →
      ((Act v q → ∀ v' ∈ Metric.ball v δ, Act v' q ∧ ∀ p : Fin n → ℝ, p - v' ∈ q.1 → p ∈ q.2 →
          p - v' ∈ intrinsicInterior ℝ (q.1 : Set (Fin n → ℝ)) ∧
            p ∈ intrinsicInterior ℝ (q.2 : Set (Fin n → ℝ)) ∧
            PaperLib.PointedCone.IsStableConePair q.1 q.2) ∧
       (¬ Act v q → ∀ v' ∈ Metric.ball v δ, ¬ Act v' q)) := fun q ↦ by
    by_cases hq : q ∈ P
    · rcases Finset.mem_product.mp hq with ⟨h₁, h₂⟩
      by_cases hne : Act v q
      · obtain ⟨δ, hδ_pos, hδ⟩ := exists_ball_active_of_nonempty hF₁ hF₂ hdim hT h₁ h₂ hne
        exact ⟨δ, hδ_pos, fun _ ↦ ⟨fun _ ↦ hδ, fun hnot ↦ absurd hne hnot⟩⟩
      · obtain ⟨δ, hδ_pos, hδ⟩ :=
          exists_ball_disjoint_of_empty (hF₁.isRationalCone h₁) (hF₂.isRationalCone h₂) hne
        exact ⟨δ, hδ_pos, fun _ ↦ ⟨fun hpos ↦ absurd hpos hne, fun _ ↦ hδ⟩⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hq⟩
  choose δ hδ_pos hδ_prop using hex
  let ε : ℝ := if hne : P.Nonempty then P.inf' hne δ else 1
  have hε_pos : 0 < ε := by
    dsimp [ε]; split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun q _ ↦ hδ_pos q
    · exact zero_lt_one
  refine ⟨ε, hε_pos, fun v' hv' ↦ ?_⟩
  have hv'_ball : ∀ q ∈ P, v' ∈ Metric.ball v (δ q) := fun q hq ↦ Metric.ball_subset_ball (by
    dsimp [ε]; split_ifs with hne
    · exact Finset.inf'_le δ hq
    · exact absurd ⟨q, hq⟩ hne) hv'
  have hT' : F₁.IsTransversalShift F₂ v' := by
    refine isTransversalShift_of_forall_mem_intrinsicInterior hF₁.isPolyhedralQuasifan
      hF₂.isPolyhedralQuasifan hF₁.isPureComplex hF₂.isPureComplex hdim
      fun σ₁ h₁ σ₂ h₂ p hp₁ hp₂ ↦ ?_
    have hq : (σ₁, σ₂) ∈ P := Finset.mem_product.mpr ⟨h₁, h₂⟩
    have hne_v : Act v (σ₁, σ₂) := by_contra fun hnot ↦
      (hδ_prop (σ₁, σ₂) hq).2 hnot v' (hv'_ball (σ₁, σ₂) hq)
        ⟨p, mem_shifted_cone_iff.mpr hp₁, hp₂⟩
    exact ((hδ_prop (σ₁, σ₂) hq).1 hne_v v' (hv'_ball (σ₁, σ₂) hq)).2 p hp₁ hp₂
  refine ⟨hT', ?_⟩
  rw [transversalInterDeg_eq_sum_pairs hT', transversalInterDeg_eq_sum_pairs hT]
  congr 1; ext q; simp only [Finset.mem_filter]
  exact and_congr_right fun hq ↦
    ⟨fun hne' ↦ by_contra fun hnot ↦ (hδ_prop q hq).2 hnot v' (hv'_ball q hq) hne',
     fun hne_v ↦ ((hδ_prop q hq).1 hne_v v' (hv'_ball q hq)).1⟩

end BalancedFanTransversality

section PlanarWitnesses

private lemma mem_intRay_neg_e0_iff {x : Fin 2 → ℝ} :
    x ∈ PointedCone.intRay (![-1, 0] : Fin 2 → ℤ) ↔ x 0 ≤ 0 ∧ x 1 = 0 := by
  rw [PointedCone.intRay_def, PointedCone.mem_hull_singleton]
  exact ⟨fun ⟨c, hc, h⟩ ↦ by subst h; simp [hc],
    fun ⟨hx0, hx1⟩ ↦ ⟨-x 0, by linarith, by ext i; fin_cases i <;> simp [hx1]⟩⟩

private lemma mem_intRay_neg_e1_iff {x : Fin 2 → ℝ} :
    x ∈ PointedCone.intRay (![0, -1] : Fin 2 → ℤ) ↔ x 0 = 0 ∧ x 1 ≤ 0 := by
  rw [PointedCone.intRay_def, PointedCone.mem_hull_singleton]
  exact ⟨fun ⟨c, hc, h⟩ ↦ by subst h; simp [hc],
    fun ⟨hx0, hx1⟩ ↦ ⟨-x 1, by linarith, by ext i; fin_cases i <;> simp [hx0]⟩⟩

private lemma mem_intRay_diag_iff {x : Fin 2 → ℝ} :
    x ∈ PointedCone.intRay (![1, 1] : Fin 2 → ℤ) ↔ 0 ≤ x 0 ∧ x 0 = x 1 := by
  rw [PointedCone.intRay_def, PointedCone.mem_hull_singleton]
  exact ⟨fun ⟨c, hc, h⟩ ↦ by subst h; simp [hc],
    fun ⟨hx0, hx01⟩ ↦ ⟨x 0, hx0, by ext i; fin_cases i <;> simp [hx01]⟩⟩

private lemma intVecToReal_mem_intrinsicInterior_intRay {m : ℕ} {w : Fin m → ℤ} {i₀ : Fin m}
    (hw : w i₀ ≠ 0) :
    intVecToReal w ∈ intrinsicInterior ℝ (PointedCone.intRay w : Set (Fin m → ℝ)) := by
  rw [TauCeti.mem_intrinsicInterior_iff_eventually]
  refine ⟨subset_affineSpan ℝ _
    ((PointedCone.intRay_def w).symm ▸ PointedCone.subset_hull rfl), ?_⟩
  have hwi : (w i₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hw
  have hev : ∀ᶠ y in 𝓝 (intVecToReal w), 0 ≤ y i₀ / (w i₀ : ℝ) := by
    have h1 : intVecToReal w i₀ / (w i₀ : ℝ) = 1 := by simp [div_self hwi]
    exact (((continuous_apply i₀).div_const _).tendsto _).eventually
      (lt_mem_nhds (by linarith)) |>.mono fun _ hy ↦ hy.le
  refine hev.mono fun y hy hy_aff ↦ ?_
  have hy_span : y ∈ Submodule.span ℝ ({intVecToReal w} : Set (Fin m → ℝ)) := by
    have h1 : (PointedCone.intRay w).coneSpan =
        Submodule.span ℝ ({intVecToReal w} : Set (Fin m → ℝ)) := by
      rw [PointedCone.coneSpan_def, PointedCone.intRay_def]
      exact Submodule.span_span_of_tower (Nonneg ℝ) ℝ _
    rw [← h1, ← SetLike.mem_coe, ← coe_affineSpan_eq_coneSpan]; exact hy_aff
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy_span
  rw [PointedCone.intRay_def]
  exact PointedCone.mem_hull_singleton.mpr
    ⟨c, by simpa [Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hwi] using hy, rfl⟩

private lemma coneLatticeIndex_neg_e0_diag :
    PaperLib.PointedCone.coneLatticeIndex (PointedCone.intRay (![-1, 0] : Fin 2 → ℤ))
      (PointedCone.intRay (![1, 1] : Fin 2 → ℤ)) = 1 := by
  rw [PaperLib.PointedCone.coneLatticeIndex_def, AddSubgroup.index_eq_one, eq_top_iff]; intro u _
  have hm : ∀ (w : Fin 2 → ℤ), w ∈ (PointedCone.intRay w).coneLattice := fun w ↦ by
    rw [PointedCone.mem_coneLattice_iff]; apply PointedCone.subset_coneSpan
    rw [PointedCone.intRay_def]; exact PointedCone.subset_hull rfl
  rw [show u = (-u 0 + u 1) • (![-1, 0] : Fin 2 → ℤ) + u 1 • (![1, 1] : Fin 2 → ℤ) by
    ext i; fin_cases i <;> simp]
  exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (AddSubgroup.zsmul_mem _ (hm _) _))
    (AddSubgroup.mem_sup_right (AddSubgroup.zsmul_mem _ (hm _) _))

/-- Positive 2D transversal intersection witness: shifting `standardTropLineFan2D` by `(2, 1)`
yields a transversal intersection with `standardTropLineFan2D` of degree `1` (at `(1, 1)`). -/
theorem isTransversalShift_standardTropLineFan2D_witness :
    standardTropLineFan2D.IsTransversalShift standardTropLineFan2D ![2, 1] ∧
      standardTropLineFan2D.transversalInterDeg standardTropLineFan2D ![2, 1] = 1 := by
  classical
  let r0 := PointedCone.intRay (![-1, 0] : Fin 2 → ℤ)
  let r2 := PointedCone.intRay (![1, 1] : Fin 2 → ℤ)
  let v : Fin 2 → ℝ := ![2, 1]
  have hbal := isBalancedRationalFan_standardTropLineFan2D; have hpure := hbal.isPureComplex
  have hr0 : r0 ∈ standardTropLineFan2D.cones :=
    mem_cones_standardTropLineFan2D_iff.mpr (Or.inl rfl)
  have hr2 : r2 ∈ standardTropLineFan2D.cones :=
    mem_cones_standardTropLineFan2D_iff.mpr (Or.inr (Or.inr rfl))
  have hdim : standardTropLineFan2D.complexDim + standardTropLineFan2D.complexDim = 2 := by
    have hg := (PointedCone.isOutwardRidgeGenerator_bot_intRay (n := 2) (v := ![-1, 0])
      (i₀ := 0) (Or.inr rfl)).coneDim_add_one
    have hcd : standardTropLineFan2D.complexDim = 1 := by
      rw [← hpure r0 hr0]; simpa using hg.symm
    omega
  have hpair_only : ∀ σ₁ ∈ standardTropLineFan2D.cones, ∀ σ₂ ∈ standardTropLineFan2D.cones,
      ∀ p : Fin 2 → ℝ, p - v ∈ σ₁ → p ∈ σ₂ → σ₁ = r0 ∧ σ₂ = r2 ∧ p = ![1, 1] := by
    intro σ₁ h₁ σ₂ h₂ p hp₁ hp₂
    rcases mem_cones_standardTropLineFan2D_iff.mp h₁ with rfl | rfl | rfl <;>
      rcases mem_cones_standardTropLineFan2D_iff.mp h₂ with rfl | rfl | rfl <;>
      simp only [mem_intRay_neg_e0_iff, mem_intRay_neg_e1_iff, mem_intRay_diag_iff, v] at hp₁ hp₂
    all_goals try (simp at hp₁ hp₂; linarith)
    refine ⟨rfl, rfl, ?_⟩; simp at hp₁ hp₂; ext i; fin_cases i <;> simp <;> linarith
  have hst02 : PaperLib.PointedCone.IsStableConePair r0 r2 := by
    have hinf : r0.coneSpan ⊓ r2.coneSpan = ⊥ := by
      rw [eq_bot_iff]; intro w ⟨hw₁, hw₂⟩
      dsimp only [r0] at hw₁; dsimp only [r2] at hw₂
      rw [PointedCone.coneSpan_def, PointedCone.intRay_def, Submodule.span_span_of_tower]
        at hw₁ hw₂
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hw₂
      have hb0 := congrFun hb 0; have hb1 := congrFun hb 1; simp at hb0 hb1
      simp [(by linarith : a = 0)]
    exact PointedCone.isStableConePair_of_coneSpan_inf_eq_bot hinf
      (by rw [hpure r0 hr0, hpure r2 hr2]; exact hdim)
  have hT : standardTropLineFan2D.IsTransversalShift standardTropLineFan2D v := by
    refine isTransversalShift_of_forall_mem_intrinsicInterior
      hbal.isPolyhedralQuasifan hbal.isPolyhedralQuasifan hpure hpure hdim
      fun σ₁ h₁ σ₂ h₂ p hp₁ hp₂ ↦ ?_
    obtain ⟨rfl, rfl, rfl⟩ := hpair_only σ₁ h₁ σ₂ h₂ p hp₁ hp₂
    have hsub : (![1, 1] : Fin 2 → ℝ) - v = intVecToReal (![-1, 0] : Fin 2 → ℤ) := by
      ext i; fin_cases i <;> simp [v]; norm_num
    have hp2 : (![1, 1] : Fin 2 → ℝ) = intVecToReal (![1, 1] : Fin 2 → ℤ) := by
      ext i; fin_cases i <;> simp
    refine ⟨hsub ▸ intVecToReal_mem_intrinsicInterior_intRay (i₀ := 0) (by decide),
      hp2 ▸ intVecToReal_mem_intrinsicInterior_intRay (i₀ := 0) (by decide), hst02⟩
  refine ⟨hT, ?_⟩
  rw [transversalInterDeg_eq_sum_pairs hT]
  have hfilt : ((standardTropLineFan2D.cones ×ˢ standardTropLineFan2D.cones).filter
      (fun pair ↦ ((fun x ↦ v + x) '' (pair.1 : Set (Fin 2 → ℝ)) ∩
        (pair.2 : Set (Fin 2 → ℝ))).Nonempty)) = {(r0, r2)} := by
    ext ⟨σ₁, σ₂⟩; rw [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
    refine ⟨fun ⟨⟨h₁, h₂⟩, ⟨p, hp₁, hp₂⟩⟩ ↦ ?_, fun h_eq ↦ ?_⟩
    · obtain ⟨rfl, rfl, -⟩ := hpair_only σ₁ h₁ σ₂ h₂ p (mem_shifted_cone_iff.mp hp₁) hp₂; rfl
    · cases h_eq
      refine ⟨⟨hr0, hr2⟩, ⟨![1, 1], mem_shifted_cone_iff.mpr ?_, ?_⟩⟩
      · dsimp only [r0]; rw [mem_intRay_neg_e0_iff]; simp [v]
      · simp only [SetLike.mem_coe, r2, mem_intRay_diag_iff]; norm_num
  rw [hfilt, Finset.sum_singleton, weight_standardTropLineFan2D, weight_standardTropLineFan2D,
    coneLatticeIndex_neg_e0_diag]

private lemma not_isTransversalShift_of_neg_e0_ray {v : Fin 2 → ℝ}
    (hmem : ∀ k : ℕ, (![-(k : ℝ), 0] : Fin 2 → ℝ) ∈
      standardTropLineFan2D.shiftedSupport v ∩ standardTropLineFan2D.support) :
    ¬ standardTropLineFan2D.IsTransversalShift standardTropLineFan2D v := fun hT ↦ by
  have : Finite ↥(standardTropLineFan2D.shiftedSupport v ∩ standardTropLineFan2D.support) :=
    hT.finite_inter.to_subtype
  have hinj : Function.Injective (fun k : ℕ ↦ (![-(k : ℝ), 0] : Fin 2 → ℝ)) := fun _ _ hab ↦ by
    have h0 := congrFun hab 0; simpa using h0
  have : Finite ℕ := Finite.of_injective (fun k : ℕ ↦ (⟨![-(k : ℝ), 0], hmem k⟩ :
      ↥(standardTropLineFan2D.shiftedSupport v ∩ standardTropLineFan2D.support)))
    (fun _ _ h ↦ hinj (congrArg Subtype.val h))
  exact not_finite ℕ

/-- Negative 2D witness at `v = 0`: `standardTropLineFan2D` does not intersect itself
transversally at shift `0`. -/
theorem not_isTransversalShift_zero_witness :
    ¬ standardTropLineFan2D.IsTransversalShift standardTropLineFan2D 0 :=
  not_isTransversalShift_of_neg_e0_ray fun k ↦ by
    have hsup : (![-(k : ℝ), 0] : Fin 2 → ℝ) ∈ standardTropLineFan2D.support :=
      mem_support_iff.mpr ⟨PointedCone.intRay ![-1, 0],
        mem_cones_standardTropLineFan2D_iff.mpr (Or.inl rfl),
        mem_intRay_neg_e0_iff.mpr ⟨by simp, rfl⟩⟩
    exact ⟨by simpa using hsup, hsup⟩

/-- Negative 2D witness at `v = ![1, 0]`: shifting `standardTropLineFan2D` along `(1, 0)` still
overlaps `standardTropLineFan2D` along an infinite half-ray, so it is not transversal. -/
theorem not_isTransversalShift_e0_witness :
    ¬ standardTropLineFan2D.IsTransversalShift standardTropLineFan2D ![1, 0] :=
  not_isTransversalShift_of_neg_e0_ray fun k ↦
    ⟨mem_shiftedSupport_of_mem (mem_cones_standardTropLineFan2D_iff.mpr (Or.inl rfl))
        (mem_intRay_neg_e0_iff.mpr ⟨by simp; linarith, by simp⟩),
      mem_support_iff.mpr ⟨PointedCone.intRay ![-1, 0],
        mem_cones_standardTropLineFan2D_iff.mpr (Or.inl rfl),
        mem_intRay_neg_e0_iff.mpr ⟨by simp, rfl⟩⟩⟩

end PlanarWitnesses

end WeightedConeComplex
