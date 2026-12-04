module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.LorentzModel
public import PaperLib.Geometry.Hyperbolic.TotallyGeodesic
public import PaperLib.Geometry.HyperbolicPolyhedra.Horosphere

import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.CayleyModel
import PaperLib.Geometry.Hyperbolic.Mobius.LorentzMobius

/-!
# Lorentzian Subgroup Four-Way Trichotomy

Under standard Lean axioms, four-way classification of subgroups
`G ≤ TauCeti.OrthochronousLorentz V` for any finite-dimensional real inner product space `V`
(`[FiniteDimensional ℝ V]`): every subgroup either fixes a point of `hyperboloid V`, fixes a point
of `Hyperboloid.positiveLightCone V`, scales a lightlike ray nontrivially, or acts irreducibly on
a timelike subspace of dimension `≥ 2`.

## Main declarations

- `PaperLib.Geometry.Mobius.IsIrreducibleInvariant`,
  `PaperLib.Geometry.Mobius.isIrreducibleInvariant_def`,
  `PaperLib.Geometry.Mobius.isIrreducibleInvariant_iff`
- `PaperLib.Geometry.Mobius.lorentz_subgroup_trichotomy`

## References

- P. Scott, *The Geometries of 3-Manifolds*, Bull. London Math. Soc. 15 (1983), 401–487,
  DOI: `10.1112/blms/15.5.401`.
- C. Wang, *Moebius geometry of submanifolds in Sn*, Manuscripta Math. 96 (1998), 517–534,
  DOI: `10.1007/s002290050080`.
- J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Springer, 2006,
  DOI: `10.1007/978-0-387-47322-2`.
- U. Hertrich-Jeromin, *Introduction to Möbius Differential Geometry*, Cambridge University
  Press, 2003, DOI: `10.1017/cbo9780511546693`.
-/

public section

noncomputable section

namespace PaperLib.Geometry.Mobius

open Metric Set TauCeti
open scoped InnerProductSpace

section Trichotomy

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A subspace `W ≤ ℝ × V` is **irreducibly `G`-invariant** if `W ≠ ⊥`, `W` is `G`-invariant, and
`W` has no proper nonzero `G`-invariant submodule. -/
def IsIrreducibleInvariant (G : Subgroup (OrthochronousLorentz V)) (W : Submodule ℝ (ℝ × V)) :
    Prop :=
  W ≠ ⊥ ∧ (∀ g ∈ G, ∀ w ∈ W, g w ∈ W) ∧
    ∀ U : Submodule ℝ (ℝ × V), U ≤ W → (∀ g ∈ G, ∀ u ∈ U, g u ∈ U) → U = ⊥ ∨ U = W

/-- Definitional unfolding of `IsIrreducibleInvariant`. -/
theorem isIrreducibleInvariant_def (G : Subgroup (OrthochronousLorentz V))
    (W : Submodule ℝ (ℝ × V)) : IsIrreducibleInvariant G W =
      (W ≠ ⊥ ∧ (∀ g ∈ G, ∀ w ∈ W, g w ∈ W) ∧
        ∀ U : Submodule ℝ (ℝ × V), U ≤ W → (∀ g ∈ G, ∀ u ∈ U, g u ∈ U) → U = ⊥ ∨ U = W) := by
  rfl

/-- Logical equivalence unfolding `IsIrreducibleInvariant`. -/
theorem isIrreducibleInvariant_iff (G : Subgroup (OrthochronousLorentz V))
    (W : Submodule ℝ (ℝ × V)) : IsIrreducibleInvariant G W ↔
      W ≠ ⊥ ∧ (∀ g ∈ G, ∀ w ∈ W, g w ∈ W) ∧
        ∀ U : Submodule ℝ (ℝ × V), U ≤ W → (∀ g ∈ G, ∀ u ∈ U, g u ∈ U) → U = ⊥ ∨ U = W :=
  Iff.rfl

private lemma normalize_positiveLightCone_of_null_ne_zero {r : ℝ × V} (hr : r ≠ 0)
    (hnull : lorentzForm r r = 0) :
    ∃ z ∈ Hyperboloid.positiveLightCone V, r ∈ Submodule.span ℝ {z} := by
  have hr1 : r.1 ≠ 0 := fun h0 ↦ hr (Prod.ext h0 (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    simpa [lorentzForm_apply, h0, real_inner_self_eq_norm_sq] using hnull))))
  have hmink : minkowskiNormSq r = 0 := by linarith [lorentzForm_self r]
  rcases lt_or_gt_of_ne hr1 with hneg | hpos
  · exact ⟨-r, Hyperboloid.mem_positiveLightCone.mpr ⟨neg_pos.mpr hneg, by
      rw [← neg_one_smul ℝ r, minkowskiNormSq_smul, hmink, mul_zero]⟩,
      Submodule.mem_span_singleton.mpr ⟨-1, by simp⟩⟩
  · exact ⟨r, Hyperboloid.mem_positiveLightCone.mpr ⟨hpos, hmink⟩,
      Submodule.subset_span (Set.mem_singleton r)⟩

private lemma fixed_hyperboloid_of_timelike_finrank_one {G : Subgroup (OrthochronousLorentz V)}
    {W : Submodule ℝ (ℝ × V)} (hW_tl : Hyperboloid.IsTimelikeSubspace W)
    (hW_inv : ∀ g ∈ G, ∀ w ∈ W, g w ∈ W) (hW_dim : Module.finrank ℝ W = 1)
    [FiniteDimensional ℝ V] : ∃ q : hyperboloid V, ∀ g ∈ G, g • q = q := by
  obtain ⟨w, hwW, hw_neg⟩ := Hyperboloid.isTimelikeSubspace_iff.mp hW_tl
  have hspan : Submodule.span ℝ {w} = W := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwW))
    (by rw [hW_dim, finrank_span_singleton (fun h ↦ by simp [h] at hw_neg)])
  have hw1 : w.1 ≠ 0 := fun h0 ↦ by
    rw [lorentzForm_apply, h0, zero_mul, sub_zero, real_inner_self_eq_norm_sq] at hw_neg
    linarith [sq_nonneg ‖w.2‖]
  let s := Real.sqrt (-lorentzForm w w); let ε : ℝ := if 0 < w.1 then 1 else -1
  let qv : ℝ × V := (ε * s⁻¹) • w
  have hεw : 0 < ε * w.1 := by
    dsimp [ε]; split_ifs with h
    · exact mul_pos one_pos h
    · linarith [lt_of_le_of_ne (not_lt.mp h) hw1]
  have hqv_pos : 0 < qv.1 := by
    rw [show qv.1 = (ε * w.1) * s⁻¹ by simp [qv]; ring]
    exact mul_pos hεw (inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hw_neg)))
  have hqv_mem : qv ∈ hyperboloid V := by
    have hε2 : ε ^ 2 = 1 := by dsimp [ε]; split_ifs <;> norm_num
    have hs2 : s ^ 2 = -lorentzForm w w := Real.sq_sqrt (neg_pos.mpr hw_neg).le
    have hq_sq : lorentzForm qv qv = -1 := by
      simp only [qv, map_smul, smul_apply, smul_eq_mul]
      rw [show ε * s⁻¹ * (ε * s⁻¹ * lorentzForm w w) = -(ε ^ 2 * (-lorentzForm w w) / s ^ 2) by
        ring, hε2, hs2, one_mul, div_self (neg_ne_zero.mpr hw_neg.ne)]
    exact mem_hyperboloid.mpr ⟨hqv_pos, by linarith [lorentzForm_self qv]⟩
  refine ⟨⟨qv, hqv_mem⟩, fun g hg ↦ Subtype.ext ?_⟩
  have hqW := W.smul_mem (ε * s⁻¹) hwW; have hgqW := hW_inv g hg _ hqW
  rw [← hspan, Submodule.mem_span_singleton] at hqW hgqW
  obtain ⟨a, ha⟩ := hqW; obtain ⟨b, hb⟩ := hgqW
  have ha0 : a ≠ 0 := fun h ↦ by
    have hp : 0 < qv.1 := hqv_pos; dsimp only [qv] at hp; rw [← ha, h, zero_smul] at hp; simp at hp
  have hc_eq : g qv = (b / a) • qv := by
    dsimp only [qv]; rw [← hb, ← ha, smul_smul, div_mul_cancel₀ _ ha0]
  have hc_sq : (b / a) ^ 2 = 1 := by
    have hm := g.minkowskiNormSq_map qv
    rwa [hc_eq, minkowskiNormSq_smul, (mem_hyperboloid.mp hqv_mem).2, mul_one] at hm
  have hc_pos : 0 < b / a := pos_of_mul_pos_left
    (by simpa [hc_eq] using (mem_hyperboloid.mp (g • (⟨qv, hqv_mem⟩ : hyperboloid V)).2).1)
    hqv_pos.le
  change g qv = qv; rw [hc_eq, show b / a = 1 by nlinarith [sq_eq_one_iff.mp hc_sq], one_smul]

/-- **Lorentzian subgroup 4-way trichotomy**: every subgroup `G` of `OrthochronousLorentz V`
(with `FiniteDimensional ℝ V`) either fixes a point of `hyperboloid V`, fixes a point of
`Hyperboloid.positiveLightCone V`, scales a lightlike ray nontrivially, or acts irreducibly on a
timelike subspace of dimension `≥ 2`. -/
theorem lorentz_subgroup_trichotomy [FiniteDimensional ℝ V]
    (G : Subgroup (OrthochronousLorentz V)) :
    (∃ q : hyperboloid V, ∀ g ∈ G, g • q = q) ∨
      (∃ z ∈ Hyperboloid.positiveLightCone V, ∀ g ∈ G, g z = z) ∨
      (∃ z ∈ Hyperboloid.positiveLightCone V,
        (∀ g ∈ G, ∃ c : ℝ, 0 < c ∧ g z = c • z) ∧ ∃ g ∈ G, g z ≠ z) ∨
      (∃ W : Submodule ℝ (ℝ × V), Hyperboloid.IsTimelikeSubspace W ∧
        2 ≤ Module.finrank ℝ W ∧ IsIrreducibleInvariant G W) := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ W : Submodule ℝ (ℝ × V),
    Hyperboloid.IsTimelikeSubspace W ∧ (∀ g ∈ G, ∀ w ∈ W, g w ∈ W) ∧ Module.finrank ℝ W = k
  have hex : ∃ k, P k := ⟨Module.finrank ℝ (ℝ × V), ⊤,
    Hyperboloid.isTimelikeSubspace_iff.mpr ⟨(1, 0), Submodule.mem_top, by simp [lorentzForm_apply]⟩,
    fun _ _ _ _ ↦ Submodule.mem_top, finrank_top ℝ (ℝ × V)⟩
  let k := Nat.find hex
  obtain ⟨W, hW_tl, hW_inv, hW_dim⟩ := Nat.find_spec hex; change Module.finrank ℝ W = k at hW_dim
  have hk_pos : 1 ≤ k := by
    by_contra hlt; have hk0 : k = 0 := by omega
    rw [hk0] at hW_dim; obtain ⟨w, hwW, hneg⟩ := Hyperboloid.isTimelikeSubspace_iff.mp hW_tl
    rw [Submodule.finrank_eq_zero.mp hW_dim, Submodule.mem_bot] at hwW; simp [hwW] at hneg
  rcases eq_or_lt_of_le hk_pos with hk1 | hk2
  · exact Or.inl (fixed_hyperboloid_of_timelike_finrank_one hW_tl hW_inv (hk1 ▸ hW_dim))
  · by_cases hirr : IsIrreducibleInvariant G W
    · exact Or.inr (Or.inr (Or.inr ⟨W, hW_tl, by omega, hirr⟩))
    · obtain ⟨U, hUW, hU_inv, hU_ne⟩ : ∃ U : Submodule ℝ (ℝ × V),
          U ≤ W ∧ (∀ g ∈ G, ∀ u ∈ U, g u ∈ U) ∧ U ≠ ⊥ ∧ U ≠ W := by
        rw [isIrreducibleInvariant_iff] at hirr; push Not at hirr
        exact hirr (fun hbot ↦ by
          obtain ⟨w, hwW, hneg⟩ := Hyperboloid.isTimelikeSubspace_iff.mp hW_tl
          rw [hbot, Submodule.mem_bot] at hwW; simp [hwW] at hneg) hW_inv
      have hU_nonneg : ∀ u ∈ U, 0 ≤ lorentzForm u u := fun u hu ↦ by
        by_contra hlt; push Not at hlt
        exact Nat.find_min hex (show Module.finrank ℝ U < k by
          rw [← hW_dim]; exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hUW hU_ne.2))
          ⟨U, Hyperboloid.isTimelikeSubspace_iff.mpr ⟨u, hu, hlt⟩, hU_inv, rfl⟩
      let Uperp : Submodule ℝ (ℝ × V) :=
        { carrier := {w ∈ W | ∀ u ∈ U, lorentzForm w u = 0}
          zero_mem' := ⟨W.zero_mem, fun _ _ ↦ by simp⟩
          add_mem' := fun ⟨hxW, hx⟩ ⟨hyW, hy⟩ ↦
            ⟨W.add_mem hxW hyW, fun u hu ↦ by simp [hx u hu, hy u hu]⟩
          smul_mem' := fun c _ ⟨hxW, hx⟩ ↦ ⟨W.smul_mem c hxW, fun u hu ↦ by simp [hx u hu]⟩ }
      have hUp_inv : ∀ g ∈ G, ∀ w ∈ Uperp, g w ∈ Uperp := fun g hg w ⟨hwW, hw⟩ ↦
        ⟨hW_inv g hg w hwW, fun u hu ↦ by
          have hmap := g.lorentzForm_map w (g⁻¹ u)
          rw [OrthochronousLorentz.apply_inv_apply] at hmap
          rw [hmap, hw (g⁻¹ u) (hU_inv g⁻¹ (G.inv_mem hg) u hu)]⟩
      let R : Submodule ℝ (ℝ × V) := U ⊓ Uperp
      have hR_inv : ∀ g ∈ G, ∀ r ∈ R, g r ∈ R := fun g hg r ⟨hrU, hrUp⟩ ↦
        ⟨hU_inv g hg r hrU, hUp_inv g hg r hrUp⟩
      by_cases hR : R = ⊥
      · exfalso
        let φ : W →ₗ[ℝ] (U →ₗ[ℝ] ℝ) :=
          { toFun := fun w ↦ { toFun := fun u ↦ lorentzForm w.1 u.1
                               map_add' := fun u₁ u₂ ↦ map_add (lorentzForm w.1) u₁.1 u₂.1
                               map_smul' := fun _ _ ↦ by simp [RingHom.id_apply] }
            map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
            map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [RingHom.id_apply] }
        have hker_dim : Module.finrank ℝ (LinearMap.ker φ) ≤ Module.finrank ℝ Uperp :=
          LinearMap.finrank_le_finrank_of_injective (f := (
            { toFun := fun ⟨w, hw⟩ ↦ ⟨w.1, w.2, fun u hu ↦
                congrArg (fun f : U →ₗ[ℝ] ℝ ↦ f ⟨u, hu⟩) hw⟩
              map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
              LinearMap.ker φ →ₗ[ℝ] Uperp))
            fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦
              Subtype.ext (Subtype.ext (congrArg (fun p : Uperp ↦ (p : ℝ × V)) h))
        have hsum_dim : Module.finrank ℝ W ≤ Module.finrank ℝ U + Module.finrank ℝ Uperp := by
          have hrk := LinearMap.finrank_range_add_finrank_ker φ
          have hrange : Module.finrank ℝ (LinearMap.range φ) ≤ Module.finrank ℝ (U →ₗ[ℝ] ℝ) :=
            Submodule.finrank_le _
          have hdual : Module.finrank ℝ (U →ₗ[ℝ] ℝ) = Module.finrank ℝ U := by
            rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
          omega
        have hsup_dim : Module.finrank ℝ ↥(U ⊔ Uperp) =
            Module.finrank ℝ U + Module.finrank ℝ Uperp := by
          have h := Submodule.finrank_sup_add_finrank_inf_eq U Uperp
          change Module.finrank ℝ ↥(U ⊔ Uperp) + Module.finrank ℝ ↥R =
            Module.finrank ℝ U + Module.finrank ℝ Uperp at h
          rw [hR, finrank_bot, add_zero] at h; exact h
        have hsup_le : U ⊔ Uperp ≤ W := sup_le hUW (fun _ hw ↦ hw.1)
        have hsup_eq : U ⊔ Uperp = W := Submodule.eq_of_le_of_finrank_eq hsup_le
          (le_antisymm (Submodule.finrank_mono hsup_le) (by linarith))
        have hUp_tl : Hyperboloid.IsTimelikeSubspace Uperp := by
          obtain ⟨w, hwW, hw_neg⟩ := Hyperboloid.isTimelikeSubspace_iff.mp hW_tl
          rw [← hsup_eq, Submodule.mem_sup] at hwW; obtain ⟨u, huU, v, hvUp, rfl⟩ := hwW
          have huv : lorentzForm u v = 0 := by rw [lorentzForm_comm]; exact hvUp.2 u huU
          have hexp : lorentzForm (u + v) (u + v) = lorentzForm u u + lorentzForm v v := by
            simp only [map_add, add_apply, huv, lorentzForm_comm v u]; ring
          rw [hexp] at hw_neg
          exact Hyperboloid.isTimelikeSubspace_iff.mpr ⟨v, hvUp, by linarith [hU_nonneg u huU]⟩
        have hU_pos : 0 < Module.finrank ℝ U :=
          Nat.pos_of_ne_zero (fun h0 ↦ hU_ne.1 (Submodule.finrank_eq_zero.mp h0))
        exact Nat.find_min hex (show Module.finrank ℝ Uperp < k by
          rw [← hW_dim, ← hsup_eq, hsup_dim]; omega) ⟨Uperp, hUp_tl, hUp_inv, rfl⟩
      · obtain ⟨r, hrR, hr_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hR
        have cone_in_R : ∀ x ∈ R, x ≠ 0 →
            ∃ z' ∈ Hyperboloid.positiveLightCone V, z' ∈ R ∧ x ∈ Submodule.span ℝ {z'} :=
          fun x hxR hx0 ↦ by
            obtain ⟨z', hz', hx_sp⟩ :=
              normalize_positiveLightCone_of_null_ne_zero hx0 (hxR.2.2 x hxR.1)
            obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx_sp
            have hc0 : c ≠ 0 := fun h ↦ hx0 (by simpa [h] using hc.symm)
            have hz'R : z' ∈ R := by
              rw [show z' = c⁻¹ • x by rw [← hc, inv_smul_smul₀ hc0]]
              exact R.smul_mem c⁻¹ hxR
            exact ⟨z', hz', hz'R, hx_sp⟩
        obtain ⟨z, hz_cone, hzR, _⟩ := cone_in_R r hrR hr_ne
        have hR_span : R = Submodule.span ℝ {z} := by
          refine le_antisymm (fun w hwR ↦ ?_)
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hzR))
          by_cases hw0 : w = 0; · rw [hw0]; exact Submodule.zero_mem _
          obtain ⟨z', hz'_cone, hz'R, hw_sp⟩ := cone_in_R w hwR hw0
          obtain ⟨c, _, rfl⟩ := (Hyperboloid.lorentzForm_eq_zero_iff_exists_pos_smul hz'_cone
            hz_cone).mp (hz'R.2.2 z hzR.1)
          obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hw_sp
          rw [← hd, smul_smul]; exact Submodule.mem_span_singleton.mpr ⟨d * c, rfl⟩
        have hscale : ∀ g ∈ G, ∃ c : ℝ, 0 < c ∧ g z = c • z := fun g hg ↦ by
          have hgzR := hR_inv g hg z hzR; rw [hR_span, Submodule.mem_span_singleton] at hgzR
          obtain ⟨c, hc⟩ := hgzR
          have hz_pos := Hyperboloid.time_pos_of_mem_positiveLightCone hz_cone
          have hgz_pos : 0 < (g z).1 := g.map_time_pos_of_norm_le hz_pos
            (Hyperboloid.norm_snd_eq_fst_of_mem_positiveLightCone hz_cone).le
          rw [← hc, Prod.smul_fst, smul_eq_mul] at hgz_pos
          exact ⟨c, pos_of_mul_pos_left hgz_pos hz_pos.le, hc.symm⟩
        by_cases hfix : ∀ g ∈ G, g z = z
        · exact Or.inr (Or.inl ⟨z, hz_cone, hfix⟩)
        · push Not at hfix; exact Or.inr (Or.inr (Or.inl ⟨z, hz_cone, hscale, hfix⟩))

end Trichotomy

section Witness

private def negEquivReal : ℝ ≃ₗᵢ[ℝ] ℝ :=
  { LinearEquiv.neg ℝ with norm_map' := norm_neg }

/-- Concrete boost and reflection witness verifying `lorentzOfLinearIsometryEquiv` and
`lorentz_subgroup_trichotomy`'s fourth branch on `ℝ × ℝ`. -/
private theorem exists_isIrreducibleInvariant_witness_and_counterexample :
    (Hyperboloid.IsTimelikeSubspace (⊤ : Submodule ℝ (ℝ × ℝ)) ∧
      2 ≤ Module.finrank ℝ (⊤ : Submodule ℝ (ℝ × ℝ)) ∧
      IsIrreducibleInvariant (⊤ : Subgroup (OrthochronousLorentz ℝ)) ⊤) ∧
    ¬ IsIrreducibleInvariant (⊥ : Subgroup (OrthochronousLorentz ℝ)) ⊤ := by
  refine ⟨⟨Hyperboloid.isTimelikeSubspace_iff.mpr ⟨(1, 0), Submodule.mem_top, by
    simp [lorentzForm_apply]⟩, by simp [finrank_top],
    ⟨top_ne_bot, fun _ _ _ _ ↦ Submodule.mem_top, fun U _ hU_inv ↦ ?_⟩⟩, fun h ↦ ?_⟩
  · by_cases hbot : U = ⊥; · exact Or.inl hbot
    right; obtain ⟨⟨t, x⟩, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    let R : OrthochronousLorentz ℝ := lorentzOfLinearIsometryEquiv negEquivReal
    let B : OrthochronousLorentz ℝ := lorentzBoost (1 : ℝ) (by norm_num) 1
    have hRu : (t, -x) ∈ U := hU_inv R (Subgroup.mem_top R) (t, x) huU
    have htU : (2 * t, (0 : ℝ)) ∈ U := by simpa [two_mul] using U.add_mem huU hRu
    have hxU : ((0 : ℝ), 2 * x) ∈ U := by simpa [two_mul] using U.sub_mem huU hRu
    have hboth : ((1 : ℝ), (0 : ℝ)) ∈ U ∧ ((0 : ℝ), (1 : ℝ)) ∈ U := by
      have _hsinh : Real.sinh 1 ≠ 0 := Real.sinh_ne_zero.mpr one_ne_zero
      by_cases ht : t = 0
      · have hx0 : x ≠ 0 := fun hx0 ↦ hu0 (Prod.ext ht hx0)
        have h01 : ((0 : ℝ), (1 : ℝ)) ∈ U := by
          convert U.smul_mem (2 * x)⁻¹ hxU using 1; ext <;> simp; field_simp [hx0]
        refine ⟨?_, h01⟩; convert U.smul_mem (Real.sinh 1)⁻¹ (U.sub_mem
          (hU_inv B (Subgroup.mem_top B) (0, 1) h01) (U.smul_mem (Real.cosh 1) h01)) using 1
        ext <;> simp [B]
      · have h10 : ((1 : ℝ), (0 : ℝ)) ∈ U := by
          convert U.smul_mem (2 * t)⁻¹ htU using 1; ext <;> simp; field_simp [ht]
        refine ⟨h10, ?_⟩; convert U.smul_mem (Real.sinh 1)⁻¹ (U.sub_mem
          (hU_inv B (Subgroup.mem_top B) (1, 0) h10) (U.smul_mem (Real.cosh 1) h10)) using 1
        ext <;> simp [B]
    rw [eq_top_iff]; rintro ⟨a, b⟩ _
    rw [show (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
    exact U.add_mem (U.smul_mem a hboth.1) (U.smul_mem b hboth.2)
  · rcases h.2.2 (Submodule.span ℝ {(1, 0)}) le_top (fun g hg u hu ↦ by
        rcases hg with rfl; simpa using hu) with hbot | htop
    · have hmem := hbot ▸ Submodule.subset_span (Set.mem_singleton ((1 : ℝ), (0 : ℝ))); simp at hmem
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
        (htop.symm ▸ Submodule.mem_top : ((0 : ℝ), (1 : ℝ)) ∈ _)
      have h1 := congrArg Prod.fst hc; have h2 := congrArg Prod.snd hc; simp at h1 h2

end Witness

end PaperLib.Geometry.Mobius
end
