module

public import PaperLib.Combinatorics.LatticePolytope.ConeOver

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Reflexive Lattice Polytopes via Cone Interiors, Affine Free Sums, and Separating Witnesses

This module develops intrinsic reflexivity (`IsReflexivePolytope`) via interior lattice points of
$\mathrm{cone}(P) \subseteq \mathbb{R}^{\mathrm{Option}\,\iota}$, positive-height interior slice
characterizations, uniqueness of the interior lattice point, unimodular affine invariance, affine
free sums (`affineFreeSum`), and benchmark lattice polytopes (`symmInterval1D`, `asymmInterval1D`,
`reevesSimplex`) separating reflexivity, IDP, and lattice polytopes under standard Lean axioms.

## Main declarations

- Reflexive polytopes via cone interiors:
  `LatticePolytope.IsReflexivePolytope`, `LatticePolytope.pos_none_of_mem_interior_coneOver`,
  `LatticePolytope.coneLift_mem_interior_coneOver_iff`,
  `LatticePolytope.mem_interior_coneOver_intCast_iff`,
  `LatticePolytope.IsReflexivePolytope.unique_interior_latticePoint`,
  `LatticePolytope.IsReflexivePolytope.existsUnique_interior_latticePoint`,
  `LatticePolytope.IsReflexivePolytope.image_affineEquiv`,
  `LatticePolytope.isReflexivePolytope_image_affineEquiv_iff`.
- Affine free sums and separating benchmark witnesses:
  `LatticePolytope.affineFreeSum`, `LatticePolytope.convexHull_affineFreeSum`,
  `LatticePolytope.isLatticePolytope_affineFreeSum`, `LatticePolytope.symmInterval1D`,
  `LatticePolytope.asymmInterval1D`, `LatticePolytope.reevesSimplex`,
  `LatticePolytope.isLatticePolytope_symmInterval1D`, `LatticePolytope.isIDP_symmInterval1D`,
  `LatticePolytope.isReflexivePolytope_symmInterval1D`,
  `LatticePolytope.isLatticePolytope_asymmInterval1D`, `LatticePolytope.isIDP_asymmInterval1D`,
  `LatticePolytope.not_isReflexivePolytope_asymmInterval1D`,
  `LatticePolytope.isLatticePolytope_reevesSimplex`, `LatticePolytope.not_isIDP_reevesSimplex`.
-/

public section

open scoped Pointwise

namespace LatticePolytope

/-! ### Reflexivity (`IsReflexivePolytope`) via interior of `coneOver P` -/

section Reflexive

/-- A subset $P \subseteq \mathbb{R}^\iota$ is a reflexive polytope if $P$ is a lattice polytope
and there exists an interior lattice point $c \in \mathbb{Z}^\iota$ ($\mathrm{inc}(c) \in
\mathrm{int}(P)$) such that translating `coneMonoid P` by `intConeLift 1 c` yields all interior
lattice points of `coneOver P`. -/
def IsReflexivePolytope {ι : Type*} (P : Set (ι → ℝ)) : Prop :=
  IsLatticePolytope P ∧
    ∃ c : ι → ℤ, intCast c ∈ interior P ∧
      (fun w ↦ intConeLift 1 c + w) '' (coneMonoid P : Set (Option ι → ℤ)) =
        {w : Option ι → ℤ | intCast w ∈ interior (coneOver P : Set (Option ι → ℝ))}

/-- Definitional characterization of `LatticePolytope.IsReflexivePolytope`. -/
theorem isReflexivePolytope_def {ι : Type*} (P : Set (ι → ℝ)) :
    IsReflexivePolytope P = (IsLatticePolytope P ∧ ∃ c : ι → ℤ, intCast c ∈ interior P ∧
      (fun w ↦ intConeLift 1 c + w) '' (coneMonoid P : Set (Option ι → ℤ)) =
        {w : Option ι → ℤ | intCast w ∈ interior (coneOver P : Set (Option ι → ℝ))}) := by rfl

/-- Unfolding equivalence for `LatticePolytope.IsReflexivePolytope`. -/
lemma isReflexivePolytope_iff {ι : Type*} {P : Set (ι → ℝ)} :
    IsReflexivePolytope P ↔ IsLatticePolytope P ∧ ∃ c : ι → ℤ, intCast c ∈ interior P ∧
      (fun w ↦ intConeLift 1 c + w) '' (coneMonoid P : Set (Option ι → ℤ)) =
        {w : Option ι → ℤ | intCast w ∈ interior (coneOver P : Set (Option ι → ℝ))} := by rfl

private lemma none_nonneg_of_mem_coneOver {ι : Type*} {P : Set (ι → ℝ)} {y : Option ι → ℝ}
    (hy : y ∈ coneOver P) : 0 ≤ y none := by
  rw [coneOver_def] at hy
  induction hy using Submodule.span_induction with
  | mem z hz => rcases hz with ⟨_, _, rfl⟩; simp
  | zero => simp
  | add _ _ _ _ hu hv => exact add_nonneg hu hv
  | smul c _ _ hu => exact mul_nonneg c.2 hu

private lemma eq_zero_of_mem_coneMonoid_of_none_eq_zero {ι : Type*} {P : Set (ι → ℝ)}
    (hconv : Convex ℝ P) {w : Option ι → ℤ} (hw : w ∈ coneMonoid P) (hw0 : w none = 0) : w = 0 :=
  intCast_injective <| by
    rw [intCast_zero]
    refine ((mem_coneOver_iff hconv).mp (mem_coneMonoid_iff.mp hw)).2.1 ?_
    rw [intCast_apply, hw0, Int.cast_zero]

/-- Every point in the topological interior of `coneOver P` has strictly positive height
coordinate. -/
theorem pos_none_of_mem_interior_coneOver {ι : Type*} {P : Set (ι → ℝ)}
    {y : Option ι → ℝ} (hy : y ∈ interior (coneOver P : Set (Option ι → ℝ))) : 0 < y none := by
  let f : ℝ → Option ι → ℝ := fun t ↦ coneLift t (fun i ↦ y (some i))
  have hf : Continuous f := by
    dsimp only [f]
    have hcont : Continuous (fun t : ℝ ↦ Option.elim' t (fun i ↦ y (some i))) :=
      continuous_pi fun
        | none => continuous_id
        | some _ => continuous_const
    simpa only [← coneLift_def] using hcont
  have hfy : f (y none) = y := by
    funext o; cases o <;> simp [f]
  have hy_nhds : (coneOver P : Set (Option ι → ℝ)) ∈ nhds (f (y none)) := by
    rw [hfy]; exact mem_interior_iff_mem_nhds.mp hy
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hf.continuousAt.preimage_mem_nhds hy_nhds)
  have hy'_ball : y none - ε / 2 ∈ Metric.ball (y none) ε := by
    rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs]
    rw [show y none - ε / 2 - y none = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
    linarith
  have hy'_mem : f (y none - ε / 2) ∈ (coneOver P : Set (Option ι → ℝ)) := by
    have hpre := hball hy'_ball
    rwa [Set.mem_preimage] at hpre
  have hnone : (f (y none - ε / 2)) none = y none - ε / 2 := by simp [f]
  linarith [none_nonneg_of_mem_coneOver hy'_mem, hnone]

/-- Positive-height interior slice equivalence: for any index type $\iota$, convex $P \subseteq
\mathbb{R}^\iota$, and $h > 0$, `coneLift h x` lies in the interior of `coneOver P` if and only if
$x$ lies in the interior of $h \cdot P$. -/
theorem coneLift_mem_interior_coneOver_iff {ι : Type*} {P : Set (ι → ℝ)}
    (hconv : Convex ℝ P) {h : ℝ} (hh : 0 < h) {x : ι → ℝ} :
    coneLift h x ∈ interior (coneOver P : Set (Option ι → ℝ)) ↔ x ∈ interior (h • P) := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · rw [show (coneOver (∅ : Set (ι → ℝ)) : Set (Option ι → ℝ)) = {0} by simp [coneOver_def],
      Set.smul_set_empty, interior_empty]
    refine ⟨fun hmem ↦ ?_, False.elim⟩
    have h0 := congrFun (interior_subset hmem) none
    simp only [coneLift_none, Pi.zero_apply] at h0; exact hh.ne' h0
  · let U : Set (Option ι → ℝ) := {y | 0 < y none}
    have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_apply none)
    let V : Set (ℝ × (ι → ℝ)) := {p | 0 < p.1}
    have hV_open : IsOpen V := isOpen_lt continuous_const continuous_fst
    let e : U ≃ₜ V :=
      { toFun := fun y ↦ ⟨(y.1 none, (y.1 none)⁻¹ • fun i ↦ y.1 (some i)), y.2⟩
        invFun := fun p ↦ ⟨coneLift p.1.1 (p.1.1 • p.1.2),
          by change 0 < (coneLift _ _) none; simpa using (show 0 < p.1.1 from p.2)⟩
        left_inv := fun y ↦ Subtype.ext <| funext fun
          | none => coneLift_none _ _
          | some i => (coneLift_some _ _ i).trans (mul_inv_cancel_left₀ (ne_of_gt y.2) _)
        right_inv := fun p ↦ Subtype.ext <| Prod.ext (coneLift_none _ _) <|
          funext fun i ↦ by
            simp only [coneLift_none, coneLift_some, Pi.smul_apply, smul_eq_mul]
            exact inv_mul_cancel_left₀ (ne_of_gt (show 0 < p.1.1 from p.2)) (p.1.2 i)
        continuous_toFun := Continuous.subtype_mk
          (Continuous.prodMk ((continuous_apply none).comp continuous_subtype_val)
            (Continuous.smul (Continuous.inv₀ ((continuous_apply none).comp continuous_subtype_val)
              fun y ↦ ne_of_gt y.2)
              (continuous_pi fun i ↦ (continuous_apply (some i)).comp continuous_subtype_val))) _
        continuous_invFun := Continuous.subtype_mk (by
          have hcont : Continuous (fun p : V ↦ Option.elim' p.1.1 (p.1.1 • p.1.2)) :=
            continuous_pi fun
              | none => continuous_fst.comp continuous_subtype_val
              | some i => Continuous.mul (continuous_fst.comp continuous_subtype_val)
                  ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))
          simpa only [← coneLift_def] using hcont) fun p ↦ by
            change 0 < (coneLift _ _) none; simpa using (show 0 < p.1.1 from p.2) }
    let S_U : Set U := Subtype.val ⁻¹' (coneOver P : Set (Option ι → ℝ))
    let S_V : Set V := Subtype.val ⁻¹' (Set.Ioi (0 : ℝ) ×ˢ P)
    have himg : e '' S_U = S_V := by
      ext p; rw [Set.mem_image]
      refine ⟨?_, fun ⟨hp1, hp2⟩ ↦ ⟨e.symm p, ?_, e.apply_symm_apply p⟩⟩
      · rintro ⟨y, hy, rfl⟩
        rcases ((mem_coneOver_iff hconv).mp hy).2.2 y.2 with ⟨q, hqP, hq_eq⟩
        refine ⟨y.2, ?_⟩
        change (y.1 none)⁻¹ • (fun i ↦ y.1 (some i)) ∈ P
        rwa [← hq_eq, inv_smul_smul₀ (ne_of_gt y.2)]
      · change coneLift p.1.1 (p.1.1 • p.1.2) ∈ coneOver P
        exact (coneLift_mem_coneOver_iff_of_pos hconv p.2).mpr ⟨p.1.2, hp2, rfl⟩
    let y₀ : U := ⟨coneLift h x, by change 0 < (coneLift h x) none; simpa using hh⟩
    have hy₀_int : coneLift h x ∈ interior (coneOver P : Set (Option ι → ℝ)) ↔ y₀ ∈ interior S_U :=
      Set.ext_iff.mp (hU_open.isOpenMap_subtype_val.preimage_interior_eq_interior_preimage
        continuous_subtype_val (coneOver P : Set (Option ι → ℝ))) y₀
    have he_int : y₀ ∈ interior S_U ↔ e y₀ ∈ interior S_V := by
      rw [← himg, ← e.image_interior]
      exact ⟨fun hmem ↦ ⟨y₀, hmem, rfl⟩, fun ⟨u, hu, heu⟩ ↦ e.injective heu ▸ hu⟩
    have hp_int : e y₀ ∈ interior S_V ↔ (h, h⁻¹ • x) ∈ interior (Set.Ioi (0 : ℝ) ×ˢ P) := by
      have hey₀ : (e y₀).1 = (h, h⁻¹ • x) := by ext <;> simp [e, y₀]
      simpa only [Set.mem_preimage, hey₀] using (Set.ext_iff.mp
        (hV_open.isOpenMap_subtype_val.preimage_interior_eq_interior_preimage
          continuous_subtype_val (Set.Ioi (0 : ℝ) ×ˢ P)) (e y₀)).symm
    let hsmul_homeo : (ι → ℝ) ≃ₜ (ι → ℝ) :=
      { toFun := fun u ↦ h • u, invFun := fun u ↦ h⁻¹ • u
        left_inv := inv_smul_smul₀ hh.ne', right_inv := smul_inv_smul₀ hh.ne'
        continuous_toFun := continuous_const_smul h
        continuous_invFun := continuous_const_smul h⁻¹ }
    have hsmul_int : h⁻¹ • x ∈ interior P ↔ x ∈ interior (h • P) := by
      have himgP : hsmul_homeo '' P = h • P := by ext u; simp [hsmul_homeo, Set.mem_smul_set]
      rw [← himgP, ← hsmul_homeo.image_interior]
      exact ⟨fun hmem ↦ ⟨h⁻¹ • x, hmem, smul_inv_smul₀ hh.ne' x⟩,
        fun ⟨u, hu, hu_eq⟩ ↦ (show u = h⁻¹ • x by
          simpa [hsmul_homeo, inv_smul_smul₀ hh.ne'] using congrArg (h⁻¹ • ·) hu_eq) ▸ hu⟩
    rw [hy₀_int, he_int, hp_int, interior_prod_eq, interior_Ioi]
    simp [hh, hsmul_int]

/-- Integer slice characterization of interior lattice points of `coneOver P` for convex
$P \subseteq \mathbb{R}^\iota$. -/
theorem mem_interior_coneOver_intCast_iff {ι : Type*} {P : Set (ι → ℝ)}
    (hconv : Convex ℝ P) {w : Option ι → ℤ} :
    intCast w ∈ interior (coneOver P : Set (Option ι → ℝ)) ↔
      0 < w none ∧ intCast (fun i ↦ w (some i)) ∈ interior (((w none : ℤ) : ℝ) • P) := by
  have hw_eq : intCast w = coneLift (w none : ℝ) (intCast fun i ↦ w (some i)) := by
    funext o; cases o <;> simp [intCast_apply]
  refine ⟨fun hw ↦ ?_, fun ⟨hpos, hint⟩ ↦ ?_⟩
  · have hposR : 0 < (intCast w) none := pos_none_of_mem_interior_coneOver hw
    exact ⟨by rw [intCast_apply] at hposR; exact_mod_cast hposR,
      (coneLift_mem_interior_coneOver_iff hconv hposR).mp (hw_eq ▸ hw)⟩
  · exact hw_eq.symm ▸ (coneLift_mem_interior_coneOver_iff hconv (Int.cast_pos.mpr hpos)).mpr hint

/-- **Uniqueness of the interior lattice point of a reflexive polytope**: if $c \in
\mathbb{Z}^\iota$ witnesses reflexivity of $P \subseteq \mathbb{R}^\iota$, then $c$ is the unique
integer lattice point in $\mathrm{int}(P)$. -/
theorem IsReflexivePolytope.unique_interior_latticePoint {ι : Type*} {P : Set (ι → ℝ)}
    {c : ι → ℤ} (hP : IsLatticePolytope P) (hc_int : intCast c ∈ interior P)
    (hcone : (fun w ↦ intConeLift 1 c + w) '' (coneMonoid P : Set (Option ι → ℤ)) =
      {w : Option ι → ℤ | intCast w ∈ interior (coneOver P : Set (Option ι → ℝ))}) :
    {z : ι → ℤ | intCast z ∈ interior P} = {c} := by
  ext z; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, fun h ↦ h ▸ hc_int⟩
  have hz_mem : intConeLift 1 z ∈ (fun w ↦ intConeLift 1 c + w) ''
      (coneMonoid P : Set (Option ι → ℤ)) := by
    rwa [hcone, Set.mem_ofPred_eq, intCast_intConeLift, Int.cast_one,
      coneLift_mem_interior_coneOver_iff hP.convex zero_lt_one, one_smul]
  rcases hz_mem with ⟨w, hwM, hw_eq⟩
  dsimp only at hw_eq
  have hw0 : w none = 0 := by have := congrFun hw_eq none; simp at this; omega
  rw [eq_zero_of_mem_coneMonoid_of_none_eq_zero hP.convex hwM hw0, add_zero] at hw_eq
  exact funext fun i ↦ by simpa using (congrFun hw_eq (some i)).symm

private noncomputable def coneRealLinearMap {ι κ : Type*} (f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)) :
    (Option ι → ℝ) →ₗ[ℝ] (Option κ → ℝ) where
  toFun y := coneLift (y none) (f.linear (fun i ↦ y (some i)) + y none • f 0)
  map_add' y₁ y₂ := by
    funext o; cases o with
    | none => simp
    | some j =>
      simp only [coneLift_some, Pi.add_apply]
      change (f.linear ((fun i ↦ y₁ (some i)) + (fun i ↦ y₂ (some i))) +
          (y₁ none + y₂ none) • f 0) j = _
      rw [map_add, add_smul]; simp [Pi.add_apply]; ring
  map_smul' r y := by
    funext o; cases o with
    | none => simp
    | some j =>
      simp only [coneLift_some, Pi.smul_apply, RingHom.id_apply]
      change (f.linear (r • fun i ↦ y (some i)) + (r * y none) • f 0) j = _
      rw [map_smul, mul_smul]; simp [Pi.smul_apply, mul_add]

private lemma coneRealLinearMap_coneLift_one {ι κ : Type*} (f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ))
    (x : ι → ℝ) : coneRealLinearMap f (coneLift 1 x) = coneLift 1 (f x) := by
  have hfx : f x = f.linear x + f 0 := by simpa only [vadd_eq_add, add_zero] using f.map_vadd 0 x
  funext o; cases o <;> simp [coneRealLinearMap, hfx]

private lemma coneRealLinearMap_comp_symm {ι κ : Type*} (f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ))
    (y : Option κ → ℝ) : coneRealLinearMap f (coneRealLinearMap f.symm y) = y := by
  have hf0 : f.linear (f.symm 0) + f 0 = 0 := by
    have h : f (f.symm 0) = f.linear (f.symm 0) + f 0 := by
      simpa only [vadd_eq_add, add_zero] using f.map_vadd 0 (f.symm 0)
    simpa using h.symm
  funext o; cases o with
  | none => simp [coneRealLinearMap]
  | some j =>
    simp only [coneRealLinearMap, LinearMap.coe_mk, AddHom.coe_mk, coneLift_none, coneLift_some]
    rw [map_add, map_smul, show f.linear (f.symm.linear (fun k ↦ y (some k))) =
      fun k ↦ y (some k) by simp, add_assoc, ← smul_add, hf0, smul_zero, add_zero]

private noncomputable def coneRealLinearEquiv {ι κ : Type*} (f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)) :
    (Option ι → ℝ) ≃ₗ[ℝ] (Option κ → ℝ) :=
  LinearEquiv.ofLinearMap (coneRealLinearMap f) (coneRealLinearMap f.symm)
    (LinearMap.ext (coneRealLinearMap_comp_symm f))
    (LinearMap.ext (coneRealLinearMap_comp_symm f.symm))

private lemma coneRealLinearEquiv_image_coneOver {ι κ : Type*} (f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ))
    (P : Set (ι → ℝ)) :
    (coneRealLinearEquiv f) '' (coneOver P : Set (Option ι → ℝ)) =
      (coneOver (f '' P) : Set (Option κ → ℝ)) := by
  change (PointedCone.map (coneRealLinearEquiv f).toLinearMap (coneOver P) : Set (Option κ → ℝ)) =
    (coneOver (f '' P) : Set (Option κ → ℝ))
  congr 1; rw [coneOver_def, coneOver_def]
  refine (Submodule.map_span
    ((coneRealLinearEquiv f).toLinearMap.restrictScalars {c : ℝ // 0 ≤ c}) _).trans ?_
  congr 1; ext y; simp only [Set.mem_image]
  constructor <;> rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  · exact ⟨f x, ⟨x, hx, rfl⟩, (coneRealLinearMap_coneLift_one f x).symm⟩
  · exact ⟨coneLift 1 x, ⟨x, hx, rfl⟩, coneRealLinearMap_coneLift_one f x⟩

private lemma isUnimodularAffineEquiv_symm {ι κ : Type*} {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)}
    (hf : IsUnimodularAffineEquiv f) : IsUnimodularAffineEquiv f.symm := by
  rw [isUnimodularAffineEquiv_iff] at hf ⊢; exact ⟨hf.2, hf.1⟩

private noncomputable def unimodularMapInt {ι κ : Type*} {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)}
    (hf : IsUnimodularAffineEquiv f) (z : ι → ℤ) : κ → ℤ :=
  ((isUnimodularAffineEquiv_iff.mp hf).1 z).choose

private lemma intCast_unimodularMapInt {ι κ : Type*} {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)}
    (hf : IsUnimodularAffineEquiv f) (z : ι → ℤ) :
    intCast (unimodularMapInt hf z) = f (intCast z) :=
  ((isUnimodularAffineEquiv_iff.mp hf).1 z).choose_spec.symm

private noncomputable def coneIntAddMap {ι κ : Type*} {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)}
    (hf : IsUnimodularAffineEquiv f) (w : Option ι → ℤ) : Option κ → ℤ :=
  intConeLift (w none)
    (unimodularMapInt hf (fun i ↦ w (some i)) - unimodularMapInt hf 0 +
      w none • unimodularMapInt hf 0)

private lemma intCast_coneIntAddMap {ι κ : Type*} {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)}
    (hf : IsUnimodularAffineEquiv f) (w : Option ι → ℤ) :
    intCast (coneIntAddMap hf w) = coneRealLinearEquiv f (intCast w) := by
  have hv₀ : intCast (unimodularMapInt hf 0) = f 0 := by
    simpa only [intCast_zero] using intCast_unimodularMapInt hf 0
  have hfw := intCast_unimodularMapInt hf (fun i ↦ w (some i))
  have hlin : f (intCast fun i ↦ w (some i)) = f.linear (intCast fun i ↦ w (some i)) + f 0 := by
    simpa only [vadd_eq_add, add_zero] using f.map_vadd 0 (intCast fun i ↦ w (some i))
  have hsome : intCast (unimodularMapInt hf (fun i ↦ w (some i)) - unimodularMapInt hf 0 +
      w none • unimodularMapInt hf 0) =
      f.linear (intCast fun i ↦ w (some i)) + (w none : ℝ) • f 0 := by
    rw [intCast_add, intCast_sub, intCast_zsmul, hfw, hv₀, hlin, add_sub_cancel_right]
  funext o; cases o with
  | none => simp [coneIntAddMap, coneRealLinearEquiv, coneRealLinearMap, intCast_apply]
  | some j =>
    have hcs : intCast (fun i ↦ w (some i)) = fun i ↦ (w (some i) : ℝ) := by
      ext; simp [intCast_apply]
    calc intCast (coneIntAddMap hf w) (some j)
        = intCast (unimodularMapInt hf (fun i ↦ w (some i)) - unimodularMapInt hf 0 +
            w none • unimodularMapInt hf 0) j := by simp [coneIntAddMap, intCast_apply]
      _ = (f.linear (intCast fun i ↦ w (some i)) + (w none : ℝ) • f 0) j := congrFun hsome j
      _ = coneRealLinearEquiv f (intCast w) (some j) := by
          change _ = coneRealLinearMap f (intCast w) (some j)
          simp [coneRealLinearMap, hcs]

private lemma coneIntAddMap_mem_coneMonoid {ι κ : Type*} {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)}
    (hf : IsUnimodularAffineEquiv f) {P : Set (ι → ℝ)} {w : Option ι → ℤ}
    (hw : w ∈ coneMonoid P) : coneIntAddMap hf w ∈ coneMonoid (f '' P) := by
  have hmem : coneRealLinearEquiv f (intCast w) ∈
      (coneRealLinearEquiv f) '' (coneOver P : Set (Option ι → ℝ)) :=
    ⟨intCast w, mem_coneMonoid_iff.mp hw, rfl⟩
  rw [coneRealLinearEquiv_image_coneOver] at hmem
  exact mem_coneMonoid_iff.mpr ((intCast_coneIntAddMap hf w).symm ▸ hmem)

/-- Unimodular affine equivalences over finite index types preserve
`LatticePolytope.IsReflexivePolytope`. -/
theorem IsReflexivePolytope.image_affineEquiv {ι κ : Type*} [Finite ι] [Finite κ]
    {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)} (hf : IsUnimodularAffineEquiv f) {P : Set (ι → ℝ)}
    (hP : IsReflexivePolytope P) : IsReflexivePolytope (f '' P) := by
  let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite κ
  rcases hP with ⟨hlat, c, hc_int, hcone⟩
  have hfs := isUnimodularAffineEquiv_symm hf
  let Ψ := coneIntAddMap hfs
  have hΦΨ : ∀ w' : Option κ → ℤ, coneIntAddMap hf (Ψ w') = w' := fun w' ↦ intCast_injective <| by
    rw [intCast_coneIntAddMap, intCast_coneIntAddMap]
    exact (coneRealLinearEquiv f).apply_symm_apply (intCast w')
  have hΦ_add : ∀ a b, coneIntAddMap hf (a + b) = coneIntAddMap hf a + coneIntAddMap hf b :=
    fun a b ↦ intCast_injective <| by
      rw [intCast_add, intCast_coneIntAddMap, intCast_coneIntAddMap, intCast_coneIntAddMap,
        intCast_add, map_add]
  let c' : κ → ℤ := unimodularMapInt hf c
  have hΦc : coneIntAddMap hf (intConeLift 1 c) = intConeLift 1 c' := intCast_injective <| by
    rw [intCast_coneIntAddMap, intCast_intConeLift, intCast_intConeLift, Int.cast_one,
      intCast_unimodularMapInt]
    exact coneRealLinearMap_coneLift_one f (intCast c)
  have hΨmem : ∀ {u : Option κ → ℤ}, u ∈ coneMonoid (f '' P) → Ψ u ∈ coneMonoid P := fun hu ↦ by
    simpa only [show f.symm '' (f '' P) = P by ext; simp] using coneIntAddMap_mem_coneMonoid hfs hu
  let fH : (ι → ℝ) ≃ₜ (κ → ℝ) := f.toContinuousAffineEquiv.toHomeomorph
  have hc'_int : intCast c' ∈ interior (f '' P) := by
    rw [show (f '' P) = fH '' P from rfl, ← fH.image_interior, intCast_unimodularMapInt]
    exact ⟨intCast c, hc_int, rfl⟩
  let ΨH : (Option ι → ℝ) ≃ₜ (Option κ → ℝ) :=
    (coneRealLinearEquiv f).toContinuousLinearEquiv.toHomeomorph
  have hΨ_int : ∀ y : Option ι → ℝ,
      coneRealLinearEquiv f y ∈ interior (coneOver (f '' P) : Set (Option κ → ℝ)) ↔
        y ∈ interior (coneOver P : Set (Option ι → ℝ)) := fun y ↦ by
    rw [← coneRealLinearEquiv_image_coneOver f P,
      show (coneRealLinearEquiv f : (Option ι → ℝ) → (Option κ → ℝ)) = ΨH from rfl,
      ← ΨH.image_interior]
    exact ⟨fun ⟨_, hu, heq⟩ ↦ ΨH.injective heq ▸ hu, fun hy ↦ ⟨y, hy, rfl⟩⟩
  refine ⟨hlat.image_affineEquiv hf, c', hc'_int, ?_⟩
  ext w'; constructor
  · rintro ⟨u', hu'M, rfl⟩
    have hmem : intConeLift 1 c + Ψ u' ∈
        (fun w ↦ intConeLift 1 c + w) '' (coneMonoid P : Set (Option ι → ℤ)) :=
      ⟨Ψ u', hΨmem hu'M, rfl⟩
    rw [hcone] at hmem
    change intCast (intConeLift 1 c' + u') ∈ interior (coneOver (f '' P) : Set (Option κ → ℝ))
    rw [show intConeLift 1 c' + u' = coneIntAddMap hf (intConeLift 1 c + Ψ u') by
      rw [hΦ_add, hΦc, hΦΨ], intCast_coneIntAddMap, hΨ_int]
    exact hmem
  · intro hw'_int
    have hz_int : Ψ w' ∈
        {w : Option ι → ℤ | intCast w ∈ interior (coneOver P : Set (Option ι → ℝ))} := by
      rw [Set.mem_ofPred_eq, ← hΨ_int, ← intCast_coneIntAddMap hf (Ψ w'), hΦΨ]
      exact hw'_int
    rw [← hcone] at hz_int
    rcases hz_int with ⟨u, huM, hzu⟩
    refine ⟨coneIntAddMap hf u, coneIntAddMap_mem_coneMonoid hf huM, ?_⟩
    dsimp only at hzu ⊢
    rw [← hΦc, ← hΦ_add, hzu, hΦΨ]

/-- `IsReflexivePolytope` is invariant under unimodular affine equivalences over finite index
types. -/
theorem isReflexivePolytope_image_affineEquiv_iff {ι κ : Type*} [Finite ι] [Finite κ]
    {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)} (hf : IsUnimodularAffineEquiv f) {P : Set (ι → ℝ)} :
    IsReflexivePolytope (f '' P) ↔ IsReflexivePolytope P :=
  ⟨fun h ↦ (show f.symm '' (f '' P) = P by ext; simp) ▸
      h.image_affineEquiv (isUnimodularAffineEquiv_symm hf),
    fun h ↦ h.image_affineEquiv hf⟩

end Reflexive

/-! ### Affine free sums (`affineFreeSum`) -/

section AffineFreeSum

/-- The affine free sum $P \oplus_v Q \subseteq \mathbb{R}^{\iota \oplus \kappa}$ of
$P \subseteq \mathbb{R}^\iota$ and $Q \subseteq \mathbb{R}^\kappa$ with shift $v \in
\mathbb{R}^\kappa$. -/
def affineFreeSum {ι κ : Type*} (P : Set (ι → ℝ)) (Q : Set (κ → ℝ)) (v : κ → ℝ) :
    Set (ι ⊕ κ → ℝ) :=
  convexHull ℝ ((fun x : ι → ℝ ↦ Sum.elim x (0 : κ → ℝ)) '' P ∪
    (fun y : κ → ℝ ↦ Sum.elim (0 : ι → ℝ) (y - v)) '' Q)

/-- Definitional characterization of `LatticePolytope.affineFreeSum`. -/
theorem affineFreeSum_def {ι κ : Type*} (P : Set (ι → ℝ)) (Q : Set (κ → ℝ)) (v : κ → ℝ) :
    affineFreeSum P Q v =
      convexHull ℝ ((fun x : ι → ℝ ↦ Sum.elim x (0 : κ → ℝ)) '' P ∪
        (fun y : κ → ℝ ↦ Sum.elim (0 : ι → ℝ) (y - v)) '' Q) := by rfl

/-- `affineFreeSum` commutes with `convexHull ℝ` on both summands. -/
theorem convexHull_affineFreeSum {ι κ : Type*} {P S : Set (ι → ℝ)} {Q T : Set (κ → ℝ)}
    (hP : P = convexHull ℝ S) (hQ : Q = convexHull ℝ T) (v : κ → ℝ) :
    affineFreeSum P Q v =
      convexHull ℝ ((fun x : ι → ℝ ↦ Sum.elim x (0 : κ → ℝ)) '' S ∪
        (fun y : κ → ℝ ↦ Sum.elim (0 : ι → ℝ) (y - v)) '' T) := by
  subst hP hQ
  let fL : (ι → ℝ) →ₗ[ℝ] (ι ⊕ κ → ℝ) :=
    { toFun := fun x ↦ Sum.elim x (0 : κ → ℝ)
      map_add' := fun _ _ ↦ by funext s; cases s <;> simp
      map_smul' := fun _ _ ↦ by funext s; cases s <;> simp }
  let gA : (κ → ℝ) →ᵃ[ℝ] (ι ⊕ κ → ℝ) :=
    { toFun := fun y ↦ Sum.elim (0 : ι → ℝ) (y - v)
      linear := { toFun := fun y ↦ Sum.elim (0 : ι → ℝ) y
                  map_add' := fun _ _ ↦ by funext s; cases s <;> simp
                  map_smul' := fun _ _ ↦ by funext s; cases s <;> simp }
      map_vadd' := fun _ _ ↦ by funext s; cases s <;> simp [vadd_eq_add, add_sub_assoc] }
  have hf_img : (fun x : ι → ℝ ↦ Sum.elim x (0 : κ → ℝ)) '' convexHull ℝ S =
      convexHull ℝ ((fun x : ι → ℝ ↦ Sum.elim x (0 : κ → ℝ)) '' S) := fL.image_convexHull S
  have hg_img : (fun y : κ → ℝ ↦ Sum.elim (0 : ι → ℝ) (y - v)) '' convexHull ℝ T =
      convexHull ℝ ((fun y : κ → ℝ ↦ Sum.elim (0 : ι → ℝ) (y - v)) '' T) := gA.image_convexHull T
  rw [affineFreeSum_def, hf_img, hg_img, convexHull_convexHull_union_left,
    convexHull_convexHull_union_right]

/-- The affine free sum of two lattice polytopes along an integer shift vector $v_0 \in
\mathbb{Z}^\kappa$ is a lattice polytope. -/
theorem isLatticePolytope_affineFreeSum {ι κ : Type*} {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    (hP : IsLatticePolytope P) (hQ : IsLatticePolytope Q) (v₀ : κ → ℤ) :
    IsLatticePolytope (affineFreeSum P Q (intCast v₀)) := by
  classical
  rcases hP with ⟨S, hPS⟩; rcases hQ with ⟨T, hQT⟩
  refine ⟨S.image (fun s : ι → ℤ ↦ Sum.elim s (0 : κ → ℤ)) ∪
    T.image (fun t : κ → ℤ ↦ Sum.elim (0 : ι → ℤ) (t - v₀)), ?_⟩
  rw [convexHull_affineFreeSum hPS hQT (intCast v₀)]
  congr 1; ext w
  simp only [Finset.coe_union, Finset.coe_image, Set.image_union, Set.mem_union, Set.mem_image,
    Finset.mem_coe]
  constructor <;> rintro (⟨_, ⟨s, hs, rfl⟩, rfl⟩ | ⟨_, ⟨t, ht, rfl⟩, rfl⟩)
  · exact Or.inl ⟨Sum.elim s 0, ⟨s, hs, rfl⟩, by funext x; cases x <;> simp [intCast_apply]⟩
  · exact Or.inr ⟨Sum.elim 0 (t - v₀), ⟨t, ht, rfl⟩, by funext x; cases x <;> simp [intCast_apply]⟩
  · exact Or.inl ⟨intCast s, ⟨s, hs, rfl⟩, by funext x; cases x <;> simp [intCast_apply]⟩
  · exact Or.inr ⟨intCast t, ⟨t, ht, rfl⟩, by funext x; cases x <;> simp [intCast_apply]⟩

end AffineFreeSum

/-! ### Benchmark witnesses separating reflexivity, IDP, and lattice polytopes -/

section Witnesses

/-- The symmetric interval $[-1, 1] \subseteq \mathbb{R}^{\mathrm{Fin}\,1}$. -/
def symmInterval1D : Set (Fin 1 → ℝ) := {x : Fin 1 → ℝ | -1 ≤ x 0 ∧ x 0 ≤ 1}

/-- Definitional characterization of `LatticePolytope.symmInterval1D`. -/
theorem symmInterval1D_def : symmInterval1D = {x : Fin 1 → ℝ | -1 ≤ x 0 ∧ x 0 ≤ 1} := by rfl

/-- Membership characterization for `LatticePolytope.symmInterval1D`. -/
@[simp, grind =]
lemma mem_symmInterval1D_iff {x : Fin 1 → ℝ} : x ∈ symmInterval1D ↔ -1 ≤ x 0 ∧ x 0 ≤ 1 := by rfl

/-- The asymmetric interval $[-2, 1] \subseteq \mathbb{R}^{\mathrm{Fin}\,1}$. -/
def asymmInterval1D : Set (Fin 1 → ℝ) := {x : Fin 1 → ℝ | -2 ≤ x 0 ∧ x 0 ≤ 1}

/-- Definitional characterization of `LatticePolytope.asymmInterval1D`. -/
theorem asymmInterval1D_def : asymmInterval1D = {x : Fin 1 → ℝ | -2 ≤ x 0 ∧ x 0 ≤ 1} := by rfl

/-- Membership characterization for `LatticePolytope.asymmInterval1D`. -/
@[simp, grind =]
lemma mem_asymmInterval1D_iff {x : Fin 1 → ℝ} : x ∈ asymmInterval1D ↔ -2 ≤ x 0 ∧ x 0 ≤ 1 := by rfl

/-- Reeves' empty $3$-simplex $\mathrm{conv}\{0, (1, 0, 0), (0, 1, 0), (1, 1, 2)\} \subseteq
\mathbb{R}^{\mathrm{Fin}\,3}$. -/
def reevesSimplex : Set (Fin 3 → ℝ) :=
  convexHull ℝ (intCast '' ({0, ![1, 0, 0], ![0, 1, 0], ![1, 1, 2]} : Set (Fin 3 → ℤ)))

/-- Definitional characterization of `LatticePolytope.reevesSimplex`. -/
theorem reevesSimplex_def : reevesSimplex =
    convexHull ℝ (intCast '' ({0, ![1, 0, 0], ![0, 1, 0], ![1, 1, 2]} : Set (Fin 3 → ℤ))) := by rfl

private lemma card_filter_lt_fin {m a : ℕ} (ha : a ≤ m) :
    (Finset.univ.filter (fun k : Fin m ↦ k.1 < a)).card = a := by
  let emb : Fin a ↪ Fin m :=
    ⟨fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 ha⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hset : Finset.univ.filter (fun k : Fin m ↦ k.1 < a) = Finset.univ.map emb := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hk ↦ ⟨⟨k.1, hk⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [hset, Finset.card_map, Finset.card_fin]

private lemma interval1D_eq_convexHull_pair (a b : ℤ) (hab : a ≤ b) :
    {x : Fin 1 → ℝ | (a : ℝ) ≤ x 0 ∧ x 0 ≤ (b : ℝ)} =
      convexHull ℝ (intCast '' ({fun _ ↦ a, fun _ ↦ b} : Finset (Fin 1 → ℤ))) := by
  let S : Set (Fin 1 → ℝ) := intCast '' (({fun _ ↦ a, fun _ ↦ b} : Finset (Fin 1 → ℤ)) : Set _)
  have hconv : Convex ℝ {x : Fin 1 → ℝ | (a : ℝ) ≤ x 0 ∧ x 0 ≤ (b : ℝ)} :=
    (convex_Icc (a : ℝ) b).linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)
  have haS : intCast (fun _ : Fin 1 ↦ a) ∈ S := Set.mem_image_of_mem intCast (by simp)
  have hbS : intCast (fun _ : Fin 1 ↦ b) ∈ S := Set.mem_image_of_mem intCast (by simp)
  refine Set.Subset.antisymm (fun x ⟨hxa, hxb⟩ ↦ ?_) (convexHull_min ?_ hconv)
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [show x = intCast (fun _ ↦ a) by funext i; rw [Fin.eq_zero i]; simp; linarith]
      exact subset_convexHull ℝ S haS
    · have hba : (0 : ℝ) < (b : ℝ) - (a : ℝ) := sub_pos.mpr (Int.cast_lt.mpr hlt)
      let t : ℝ := (x 0 - (a : ℝ)) / ((b : ℝ) - (a : ℝ))
      rw [show x = (1 - t) • intCast (fun _ ↦ a) + t • intCast (fun _ ↦ b) by
        funext i; rw [Fin.eq_zero i]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, intCast_apply, t]
        field_simp [hba.ne']; ring]
      exact convex_convexHull ℝ S (subset_convexHull ℝ S haS) (subset_convexHull ℝ S hbS)
        (by dsimp [t]; rw [sub_nonneg, div_le_one hba]; linarith)
        (div_nonneg (sub_nonneg.mpr hxa) hba.le) (by ring)
  · rintro _ ⟨z, hz, rfl⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> exact ⟨by simp [hab], by simp [hab]⟩

private lemma interior_interval1D (a b : ℝ) :
    interior {x : Fin 1 → ℝ | a ≤ x 0 ∧ x 0 ≤ b} = {x : Fin 1 → ℝ | a < x 0 ∧ x 0 < b} := by
  let e : (Fin 1 → ℝ) ≃ₜ ℝ := Homeomorph.funUnique (Fin 1) ℝ
  change interior (e ⁻¹' Set.Icc a b) = e ⁻¹' Set.Ioo a b
  rw [← e.preimage_interior, interior_Icc]

private lemma smul_symmInterval1D {r : ℝ} (hr : 0 < r) :
    r • symmInterval1D = {x : Fin 1 → ℝ | -r ≤ x 0 ∧ x 0 ≤ r} := by
  ext x; simp only [Set.mem_smul_set, symmInterval1D, Set.mem_ofPred_eq]
  refine ⟨fun ⟨y, ⟨hy1, hy2⟩, hxy⟩ ↦ ?_, fun ⟨hx1, hx2⟩ ↦ ⟨fun _ ↦ x 0 / r, ⟨?_, ?_⟩, ?_⟩⟩
  · have hx0 : r * y 0 = x 0 := congrFun hxy 0; exact ⟨by nlinarith, by nlinarith⟩
  · rw [le_div_iff₀ hr]; linarith
  · rw [div_le_iff₀ hr]; linarith
  · funext i; rw [Fin.eq_zero i]; simp [mul_div_cancel₀ _ hr.ne']

private lemma mem_latticeSet_interval1D {a b : ℤ} {m : ℕ} (hm : 0 < m) (z : Fin 1 → ℤ) :
    z ∈ latticeSet {x : Fin 1 → ℝ | (a : ℝ) ≤ x 0 ∧ x 0 ≤ (b : ℝ)} m ↔
      (m : ℤ) * a ≤ z 0 ∧ z 0 ≤ (m : ℤ) * b := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [mem_latticeSet]
  refine ⟨fun ⟨x, ⟨hxa, hxb⟩, hmx⟩ ↦ ?_,
    fun ⟨hza, hzb⟩ ↦ ⟨fun _ ↦ (z 0 : ℝ) / (m : ℝ), ⟨?_, ?_⟩, ?_⟩⟩
  · have hz0 : (z 0 : ℝ) = (m : ℝ) * x 0 := (congrFun hmx 0).symm
    exact ⟨by exact_mod_cast (hz0 ▸ mul_le_mul_of_nonneg_left hxa hmR.le),
      by exact_mod_cast (hz0 ▸ mul_le_mul_of_nonneg_left hxb hmR.le)⟩
  · rw [le_div_iff₀ hmR, mul_comm]; exact_mod_cast hza
  · rw [div_le_iff₀ hmR, mul_comm]; exact_mod_cast hzb
  · funext i; rw [Fin.eq_zero i]; simp [mul_div_cancel₀ _ hmR.ne']

/-- The symmetric interval $[-1, 1] \subseteq \mathbb{R}^{\mathrm{Fin}\,1}$ is a lattice
polytope. -/
theorem isLatticePolytope_symmInterval1D : IsLatticePolytope symmInterval1D :=
  ⟨{fun _ ↦ -1, fun _ ↦ 1}, by
    simpa [symmInterval1D_def] using interval1D_eq_convexHull_pair (-1) 1 (by omega)⟩

/-- The symmetric interval $[-1, 1] \subseteq \mathbb{R}^{\mathrm{Fin}\,1}$ satisfies `IsIDP`. -/
theorem isIDP_symmInterval1D : IsIDP symmInterval1D := by
  have hne : symmInterval1D.Nonempty := ⟨0, by simp⟩
  rw [isIDP_iff_latticeSet isLatticePolytope_symmInterval1D.convex hne]
  intro m hm z hz
  have hzm := (mem_latticeSet_interval1D (a := -1) (b := 1) hm z).mp
    (by simpa [symmInterval1D_def] using hz)
  let sgn : ℤ := if 0 ≤ z 0 then 1 else -1
  let n : ℕ := (z 0).natAbs
  have hnm : n ≤ m := by omega
  let x : Fin m → Fin 1 → ℤ := fun k _ ↦ if k.1 < n then sgn else 0
  refine ⟨x, fun k ↦ ?_, funext fun i ↦ ?_⟩
  · simpa [symmInterval1D_def] using
      (mem_latticeSet_interval1D (a := -1) (b := 1) zero_lt_one (x k)).mpr
        (by dsimp only [x, sgn]; split_ifs <;> omega)
  · rw [Fin.eq_zero i, Finset.sum_apply]
    have hx_eq : ∀ k : Fin m, x k 0 = (if k.1 < n then (1 : ℤ) else 0) * sgn := fun k ↦ by
      dsimp only [x]; split_ifs <;> simp
    simp_rw [hx_eq, ← Finset.sum_mul, Finset.sum_boole, card_filter_lt_fin hnm]
    dsimp only [sgn, n]; split_ifs <;> omega

/-- The symmetric interval $[-1, 1] \subseteq \mathbb{R}^{\mathrm{Fin}\,1}$ is a reflexive
polytope witnessed by $c = 0$. -/
theorem isReflexivePolytope_symmInterval1D : IsReflexivePolytope symmInterval1D := by
  have hne : symmInterval1D.Nonempty := ⟨0, by simp⟩
  refine ⟨isLatticePolytope_symmInterval1D, 0, ?_, ?_⟩
  · rw [symmInterval1D_def, interior_interval1D]; simp
  · ext w
    rw [Set.mem_image, Set.mem_ofPred_eq,
      mem_interior_coneOver_intCast_iff isLatticePolytope_symmInterval1D.convex]
    constructor
    · rintro ⟨u, huM, rfl⟩
      rw [SetLike.mem_coe, mem_coneMonoid_iff_latticeSet
        isLatticePolytope_symmInterval1D.convex hne] at huM
      rcases huM with ⟨hu0, hlat⟩
      have hpos : 0 < (intConeLift 1 (0 : Fin 1 → ℤ) + u) none := by
        simp only [Pi.add_apply, intConeLift_none]; omega
      refine ⟨hpos, ?_⟩
      rw [smul_symmInterval1D (Int.cast_pos.mpr hpos), interior_interval1D]
      have hub : -(u none) ≤ u (some 0) ∧ u (some 0) ≤ u none := by
        rcases eq_or_lt_of_le hu0 with h0 | hupos
        · rw [← h0, Int.toNat_zero, latticeSet_zero_of_nonempty hne,
            Set.mem_singleton_iff] at hlat
          have h00 : u (some 0) = 0 := congrFun hlat 0; omega
        · have h := (mem_latticeSet_interval1D (a := -1) (b := 1) (Int.pos_iff_toNat_pos.mp hupos)
            (fun i ↦ u (some i))).mp (by simpa [symmInterval1D_def] using hlat)
          omega
      simp only [Set.mem_ofPred_eq, intCast_apply, Pi.add_apply, intConeLift_none,
        intConeLift_some, Pi.zero_apply, zero_add]
      exact ⟨by exact_mod_cast (by omega : -(1 + u none) < u (some 0)),
        by exact_mod_cast (by omega : u (some 0) < 1 + u none)⟩
    · rintro ⟨hwpos, hw_int⟩
      rw [smul_symmInterval1D (Int.cast_pos.mpr hwpos), interior_interval1D] at hw_int
      simp only [Set.mem_ofPred_eq, intCast_apply] at hw_int
      have hlt1 : -(w none) < w (some 0) := by exact_mod_cast hw_int.1
      have hlt2 : w (some 0) < w none := by exact_mod_cast hw_int.2
      let u : Option (Fin 1) → ℤ := w - intConeLift 1 0
      refine ⟨u, ?_, by simp [u]⟩
      rw [SetLike.mem_coe, mem_coneMonoid_iff_latticeSet
        isLatticePolytope_symmInterval1D.convex hne]
      have hu0 : 0 ≤ u none := by simp only [u, Pi.sub_apply, intConeLift_none]; omega
      refine ⟨hu0, ?_⟩
      rcases eq_or_lt_of_le hu0 with h0 | hupos
      · rw [← h0, Int.toNat_zero, latticeSet_zero_of_nonempty hne, Set.mem_singleton_iff]
        funext i; rw [Fin.eq_zero i]
        have hun : u none = 0 := h0.symm
        simp only [u, Pi.sub_apply, intConeLift_none] at hun
        simp only [u, Pi.sub_apply, intConeLift_some, Pi.zero_apply, sub_zero]; omega
      · have hun : ((u none).toNat : ℤ) = w none - 1 :=
          (Int.toNat_of_nonneg hu0).trans (by simp [u])
        have hus : u (some 0) = w (some 0) := by simp [u]
        simpa [symmInterval1D_def] using (mem_latticeSet_interval1D (a := -1) (b := 1)
          (Int.pos_iff_toNat_pos.mp hupos) (fun i ↦ u (some i))).mpr ⟨by omega, by omega⟩

/-- The asymmetric interval $[-2, 1] \subseteq \mathbb{R}^{\mathrm{Fin}\,1}$ is a lattice
polytope. -/
theorem isLatticePolytope_asymmInterval1D : IsLatticePolytope asymmInterval1D :=
  ⟨{fun _ ↦ -2, fun _ ↦ 1}, by
    simpa [asymmInterval1D_def] using interval1D_eq_convexHull_pair (-2) 1 (by omega)⟩

/-- The asymmetric interval $[-2, 1] \subseteq \mathbb{R}^{\mathrm{Fin}\,1}$ satisfies `IsIDP`. -/
theorem isIDP_asymmInterval1D : IsIDP asymmInterval1D := by
  have hne : asymmInterval1D.Nonempty := ⟨0, by simp⟩
  rw [isIDP_iff_latticeSet isLatticePolytope_asymmInterval1D.convex hne]
  intro m hm z hz
  have hzm := (mem_latticeSet_interval1D (a := -2) (b := 1) hm z).mp
    (by simpa [asymmInterval1D_def] using hz)
  by_cases hz0 : 0 ≤ z 0
  · let n : ℕ := (z 0).toNat
    let x : Fin m → Fin 1 → ℤ := fun k _ ↦ if k.1 < n then 1 else 0
    refine ⟨x, fun k ↦ ?_, funext fun i ↦ ?_⟩
    · simpa [asymmInterval1D_def] using (mem_latticeSet_interval1D (a := -2) (b := 1)
        zero_lt_one (x k)).mpr (by dsimp only [x]; split_ifs <;> omega)
    · rw [Fin.eq_zero i, Finset.sum_apply]
      dsimp only [x]; rw [Finset.sum_boole, card_filter_lt_fin (by omega : n ≤ m)]; omega
  · let s : ℕ := (-z 0).toNat; let q : ℕ := s / 2; let r : ℕ := s % 2
    have hqr_sum : 2 * q + r = s := Nat.div_add_mod s 2
    let x : Fin m → Fin 1 → ℤ := fun k _ ↦
      if k.1 < q then -2 else if k.1 < q + r then -1 else 0
    refine ⟨x, fun k ↦ ?_, funext fun i ↦ ?_⟩
    · simpa [asymmInterval1D_def] using (mem_latticeSet_interval1D (a := -2) (b := 1)
        zero_lt_one (x k)).mpr (by dsimp only [x]; split_ifs <;> omega)
    · rw [Fin.eq_zero i, Finset.sum_apply]
      have hterm : ∀ k : Fin m, x k 0 =
          -(if k.1 < q then (1 : ℤ) else 0) - (if k.1 < q + r then (1 : ℤ) else 0) := fun k ↦ by
        dsimp only [x]
        by_cases h1 : k.1 < q
        · simp [h1, lt_of_lt_of_le h1 (Nat.le_add_right q r)]
        · by_cases h2 : k.1 < q + r <;> simp [h1, h2]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_boole,
        card_filter_lt_fin (by omega : q ≤ m), card_filter_lt_fin (by omega : q + r ≤ m)]
      omega

/-- The asymmetric interval $[-2, 1] \subseteq \mathbb{R}^{\mathrm{Fin}\,1}$ is not a reflexive
polytope because its interior contains two distinct integer lattice points ($-1$ and $0$). -/
theorem not_isReflexivePolytope_asymmInterval1D : ¬ IsReflexivePolytope asymmInterval1D := by
  rintro ⟨hlat, c, hc_int, hcone⟩
  have huniq := IsReflexivePolytope.unique_interior_latticePoint hlat hc_int hcone
  have h0 : (0 : Fin 1 → ℤ) ∈ {z : Fin 1 → ℤ | intCast z ∈ interior asymmInterval1D} := by
    rw [Set.mem_ofPred_eq, asymmInterval1D_def, interior_interval1D]; simp
  have hm1 : (fun _ : Fin 1 ↦ (-1 : ℤ)) ∈
      {z : Fin 1 → ℤ | intCast z ∈ interior asymmInterval1D} := by
    rw [Set.mem_ofPred_eq, asymmInterval1D_def, interior_interval1D]; simp
  rw [huniq, Set.mem_singleton_iff] at h0 hm1
  have hval : (0 : ℤ) = -1 := congrFun (h0.trans hm1.symm) 0; omega

/-- Reeves' $3$-simplex is a lattice polytope in $\mathbb{R}^{\mathrm{Fin}\,3}$. -/
theorem isLatticePolytope_reevesSimplex : IsLatticePolytope reevesSimplex :=
  ⟨{0, ![1, 0, 0], ![0, 1, 0], ![1, 1, 2]}, by simp [reevesSimplex_def]⟩

private lemma even_coord_two_of_mem_latticeSet_one_reevesSimplex {z : Fin 3 → ℤ}
    (hz : z ∈ latticeSet reevesSimplex 1) : Even (z 2) := by
  rw [mem_latticeSet, Nat.cast_one, one_smul, reevesSimplex_def] at hz
  obtain ⟨ι, _instFintype, w, p, hw0, hw_sum, hpV, hp_eq⟩ := mem_convexHull_iff_exists_fintype.mp hz
  have hlin : ∀ (a₀ a₁ a₂ c : ℝ),
      (∀ v ∈ ({0, ![1, 0, 0], ![0, 1, 0], ![1, 1, 2]} : Set (Fin 3 → ℤ)),
        a₀ * (v 0 : ℝ) + a₁ * (v 1 : ℝ) + a₂ * (v 2 : ℝ) ≤ c) →
      a₀ * (z 0 : ℝ) + a₁ * (z 1 : ℝ) + a₂ * (z 2 : ℝ) ≤ c := fun a₀ a₁ a₂ c hv ↦ by
    have hz_c : ∀ k : Fin 3, (z k : ℝ) = ∑ j, w j * p j k := fun k ↦ by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (congrFun hp_eq k).symm
    rw [hz_c 0, hz_c 1, hz_c 2]
    calc a₀ * ∑ j, w j * p j 0 + a₁ * ∑ j, w j * p j 1 + a₂ * ∑ j, w j * p j 2
        = ∑ j, w j * (a₀ * p j 0 + a₁ * p j 1 + a₂ * p j 2) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; congr 1; ext j; ring
      _ ≤ ∑ j, w j * c := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (by rcases hpV j with ⟨v, hmem, hpj⟩; rw [← hpj]; simpa [intCast_apply] using hv v hmem)
          (hw0 j)
      _ = c := by rw [← Finset.sum_mul, hw_sum, one_mul]
  have h1 : 0 ≤ z 2 := by exact_mod_cast (show (0 : ℝ) ≤ z 2 by
    linarith [hlin 0 0 (-1) 0 (by rintro _ (rfl | rfl | rfl | rfl) <;> norm_num)])
  have h2 : z 2 ≤ 2 := by exact_mod_cast (show (z 2 : ℝ) ≤ 2 by
    linarith [hlin 0 0 1 2 (by rintro _ (rfl | rfl | rfl | rfl) <;> norm_num)])
  have h3 : z 2 ≤ 2 * z 0 := by exact_mod_cast (show (z 2 : ℝ) ≤ 2 * z 0 by
    linarith [hlin (-2) 0 1 0 (by rintro _ (rfl | rfl | rfl | rfl) <;> norm_num)])
  have h4 : z 2 ≤ 2 * z 1 := by exact_mod_cast (show (z 2 : ℝ) ≤ 2 * z 1 by
    linarith [hlin 0 (-2) 1 0 (by rintro _ (rfl | rfl | rfl | rfl) <;> norm_num)])
  have h5 : 2 * (z 0 + z 1) ≤ 2 + z 2 := by exact_mod_cast (show 2 * ((z 0 : ℝ) + z 1) ≤ 2 + z 2 by
    linarith [hlin 2 2 (-1) 2 (by rintro _ (rfl | rfl | rfl | rfl) <;> norm_num)])
  rcases (show z 2 = 0 ∨ z 2 = 2 by omega) with h0 | h2 <;> [exact ⟨0, h0⟩; exact ⟨1, by omega⟩]

/-- Reeves' $3$-simplex is not `IsIDP`: $(1, 1, 1) \in L_2(\Delta_R)$, yet every lattice point in
$L_1(\Delta_R)$ has even third coordinate so no two elements of $L_1(\Delta_R)$ sum to
$(1, 1, 1)$. -/
theorem not_isIDP_reevesSimplex : ¬ IsIDP reevesSimplex := by
  have hne : reevesSimplex.Nonempty := by
    rw [reevesSimplex_def]; exact ⟨0, subset_convexHull ℝ _ ⟨0, by simp, intCast_zero⟩⟩
  rw [isIDP_iff_latticeSet isLatticePolytope_reevesSimplex.convex hne]
  intro hidp
  have hbary : (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℝ) ∈ reevesSimplex := by
    rw [reevesSimplex_def]
    let p : Fin 4 → Fin 3 → ℝ := ![intCast 0, intCast ![1, 0, 0], intCast ![0, 1, 0],
      intCast ![1, 1, 2]]
    have hmem := (convex_convexHull ℝ (intCast ''
      ({0, ![1, 0, 0], ![0, 1, 0], ![1, 1, 2]} : Set (Fin 3 → ℤ)))).sum_mem
      (t := Finset.univ) (w := fun _ : Fin 4 ↦ (1 / 4 : ℝ)) (z := p)
      (fun _ _ ↦ by norm_num) (by norm_num)
      (fun j _ ↦ subset_convexHull ℝ _ (by fin_cases j <;> simp [p]))
    rwa [show (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℝ) = ∑ i : Fin 4, (1 / 4 : ℝ) • p i by
      funext c; simp only [Fin.sum_univ_four, p, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fin_cases c <;> norm_num [intCast_apply]]
  have h111_mem : (![1, 1, 1] : Fin 3 → ℤ) ∈ latticeSet reevesSimplex 2 :=
    ⟨![1 / 2, 1 / 2, 1 / 2], hbary, by funext c; fin_cases c <;> norm_num⟩
  obtain ⟨x, hx, hsum⟩ := hidp 2 (by decide) ![1, 1, 1] h111_mem
  rcases even_coord_two_of_mem_latticeSet_one_reevesSimplex (hx 0) with ⟨k₀, hk₀⟩
  rcases even_coord_two_of_mem_latticeSet_one_reevesSimplex (hx 1) with ⟨k₁, hk₁⟩
  have hsum2 : (1 : ℤ) = x 0 2 + x 1 2 := by simpa [Fin.sum_univ_two] using congrFun hsum 2
  omega

end Witnesses

end LatticePolytope
