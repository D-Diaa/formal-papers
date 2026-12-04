module

public import PaperLib.Geometry.Metric.CATZeroSplitting.Commensurator
public import Mathlib.GroupTheory.Nilpotent

import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Schreier
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Rigidity of Virtually Nilpotent and Virtually Abelian $\mathrm{CAT}(0)$ Groups

This module proves two fundamental rigidity theorems for discrete $\mathrm{CAT}(0)$ groups:

1. **Bridson–Haefliger Theorem II.7.8**: every finitely generated virtually nilpotent group acting
   metrically properly and semisimply by isometries on a complete $\mathrm{CAT}(0)$ space is
   virtually abelian (`Metric.isVirtuallyAbelian_of_isVirtuallyNilpotent_catZero`).
2. **Virtually Abelian Flat Rigidity**: if a discrete cocompact virtually abelian group of rank
   $n$ acts by isometries on a proper $\mathrm{CAT}(0)$ space with geodesic ray extension, then
   $X$ is isometric to `EuclideanSpace ℝ (Fin n)`
   (`Metric.exists_isometryEquiv_euclideanSpace_of_virtuallyAbelian`).

## Main declarations

- `Metric.isVirtuallyAbelian_of_isVirtuallyNilpotent_catZero`: Bridson–Haefliger II.7.8.
- `Metric.exists_isometryEquiv_euclideanSpace_of_virtuallyAbelian`: virtually abelian flat rigidity.
-/

public section

open Filter Set
open scoped Topology ENNReal NNReal BigOperators commutatorElement PaperLib.Metric PaperLib.WithLp

namespace Metric

/-! ### 1. Bridson–Haefliger II.7.8: Virtually Nilpotent $\mathrm{CAT}(0)$ Groups -/

section NilpotentRigidity

private lemma withLpProd_dist_sq_eq {Y E : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace E]
    (y₁ y₂ : Y) (u₁ u₂ : E) :
    dist (WithLp.toLp 2 (y₁, u₁)) (WithLp.toLp 2 (y₂, u₂)) ^ 2 =
      dist y₁ y₂ ^ 2 + dist u₁ u₂ ^ 2 := by
  rw [PaperLib.WithLp.prod_dist_sq_eq]; rfl

private lemma fg_subgroup_of_commGroup_fg {A : Type*} [CommGroup A] [Group.FG A]
    (H : Subgroup A) : H.FG := by
  have hadd : AddGroup.FG (Additive A) := GroupFG.iff_add_fg.1 ‹Group.FG A›
  have hfin : Module.Finite ℤ (Additive A) := Module.Finite.iff_addGroup_fg.2 hadd
  have hnoeth : IsNoetherian ℤ (Additive A) := isNoetherian_of_isNoetherianRing_of_finite ℤ _
  have hsub : H.toAddSubgroup.toIntSubmodule.FG := hnoeth.noetherian _
  rw [Subgroup.fg_iff_add_fg, ← AddSubgroup.toIntSubmodule_toAddSubgroup H.toAddSubgroup]
  exact (Submodule.fg_iff_addSubgroup_fg _).1 hsub

private lemma fg_of_extension {G : Type*} [Group G] {N K : Subgroup G} [N.Normal]
    (hKN : (K ⊓ N).FG) (hQ : (K.map (QuotientGroup.mk' N)).FG) : K.FG := by
  classical
  obtain ⟨S₁, hS₁, hS₁_fin⟩ := (Subgroup.fg_iff _).1 hKN
  obtain ⟨S₂, hS₂, hS₂_fin⟩ := (Subgroup.fg_iff _).1 hQ
  have hlift (q : S₂) : ∃ k : G, k ∈ K ∧ QuotientGroup.mk' N k = q.1 := by
    have hq : q.1 ∈ K.map (QuotientGroup.mk' N) := by
      rw [← hS₂]; exact Subgroup.subset_closure q.2
    exact hq
  choose f hfK hfQ using hlift
  let S₂' : Set G := Set.range f
  have hS₂'_fin : S₂'.Finite := by
    have : Finite S₂ := hS₂_fin.to_subtype
    exact Set.finite_range f
  refine (Subgroup.fg_iff _).2 ⟨S₁ ∪ S₂', le_antisymm ?_ ?_, hS₁_fin.union hS₂'_fin⟩
  · rw [Subgroup.closure_le]
    rintro x (hx | ⟨q, rfl⟩)
    · have : x ∈ K ⊓ N := by rw [← hS₁]; exact Subgroup.subset_closure hx
      exact this.1
    · exact hfK q
  · intro k hk
    have hmk : QuotientGroup.mk' N k ∈ Subgroup.closure S₂ := by
      rw [hS₂]; exact ⟨k, hk, rfl⟩
    have hex : ∀ q ∈ Subgroup.closure S₂,
        ∃ w ∈ Subgroup.closure S₂', QuotientGroup.mk' N w = q := by
      intro q hq
      induction hq using Subgroup.closure_induction with
      | mem q hq =>
        exact ⟨f ⟨q, hq⟩, Subgroup.subset_closure ⟨⟨q, hq⟩, rfl⟩, hfQ ⟨q, hq⟩⟩
      | one => exact ⟨1, Subgroup.one_mem _, map_one _⟩
      | mul _ _ _ _ ih₁ ih₂ =>
        obtain ⟨w₁, hw₁, heq₁⟩ := ih₁; obtain ⟨w₂, hw₂, heq₂⟩ := ih₂
        exact ⟨w₁ * w₂, Subgroup.mul_mem _ hw₁ hw₂, by rw [map_mul, heq₁, heq₂]⟩
      | inv _ _ ih =>
        obtain ⟨w, hw, heq⟩ := ih
        exact ⟨w⁻¹, Subgroup.inv_mem _ hw, by rw [map_inv, heq]⟩
    obtain ⟨w, hw, hwk⟩ := hex _ hmk
    have hwK : w ∈ K := (Subgroup.closure_le (K := K)).2 (by rintro _ ⟨q, rfl⟩; exact hfK q) hw
    have hdiff : k * w⁻¹ ∈ K ⊓ N := by
      refine ⟨K.mul_mem hk (K.inv_mem hwK), ?_⟩
      change k * w⁻¹ ∈ N
      rw [← QuotientGroup.eq_one_iff]
      change QuotientGroup.mk' N (k * w⁻¹) = 1
      rw [map_mul, map_inv, hwk, mul_inv_cancel]
    have hdiff_cl : k * w⁻¹ ∈ Subgroup.closure (S₁ ∪ S₂') := by
      rw [← hS₁] at hdiff
      exact Subgroup.closure_mono subset_union_left hdiff
    have hw_cl : w ∈ Subgroup.closure (S₁ ∪ S₂') :=
      Subgroup.closure_mono subset_union_right hw
    have hk_eq : k = (k * w⁻¹) * w := by simp
    rw [hk_eq]; exact Subgroup.mul_mem _ hdiff_cl hw_cl

private lemma lowerCentralSeries_normal {G : Type*} [Group G] (k : ℕ) :
    ((⊤ : Subgroup G).lowerCentralSeries k).Normal := by
  induction k with
  | zero => rw [Subgroup.lowerCentralSeries_zero]; infer_instance
  | succ k ih =>
    have : ((⊤ : Subgroup G).lowerCentralSeries k).Normal := ih
    change Subgroup.Normal ⁅(⊤ : Subgroup G).lowerCentralSeries k, ⊤⁆
    infer_instance

private lemma lowerCentralSeries_antitone {G : Type*} [Group G] (k : ℕ) :
    (⊤ : Subgroup G).lowerCentralSeries (k + 1) ≤ (⊤ : Subgroup G).lowerCentralSeries k := by
  have : ((⊤ : Subgroup G).lowerCentralSeries k).Normal := lowerCentralSeries_normal k
  change ⁅(⊤ : Subgroup G).lowerCentralSeries k, ⊤⁆ ≤ (⊤ : Subgroup G).lowerCentralSeries k
  exact Subgroup.commutator_le.2 fun x hx g _ ↦ by
    have h1 : g * x⁻¹ * g⁻¹ ∈ (⊤ : Subgroup G).lowerCentralSeries k :=
      this.conj_mem x⁻¹ ((Subgroup.inv_mem_iff _).2 hx) g
    have : ⁅x, g⁆ = x * (g * x⁻¹ * g⁻¹) := by simp [commutatorElement_def, mul_assoc]
    rw [this]; exact Subgroup.mul_mem _ hx h1

private lemma fg_subgroup_of_fg_nilpotent {G : Type*} [Group G] [Group.FG G] [Group.IsNilpotent G]
    (H : Subgroup G) : H.FG := by
  classical
  let L : ℕ → Subgroup G := (⊤ : Subgroup G).lowerCentralSeries
  have hL_norm (k : ℕ) : (L k).Normal := lowerCentralSeries_normal k
  have hL_anti (k : ℕ) : L (k + 1) ≤ L k := lowerCentralSeries_antitone k
  have hQ_fg (k : ℕ) : ((L k).map (QuotientGroup.mk' (L (k + 1)))).FG := by
    induction k with
    | zero =>
      have : (L 0).map (QuotientGroup.mk' (L 1)) = ⊤ := by
        rw [show L 0 = ⊤ from rfl,
          Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
      rw [this]
      have : Group.FG (G ⧸ L 1) := Group.fg_of_surjective (QuotientGroup.mk'_surjective (L 1))
      exact Group.fg_def.1 this
    | succ k ih =>
      obtain ⟨T₀, hT₀, hT₀_fin⟩ := (Subgroup.fg_iff _).1 ih
      obtain ⟨S, hS, hS_fin⟩ := Group.fg_iff.1 ‹Group.FG G›
      have hlift (q : T₀) : ∃ t : G, t ∈ L k ∧ QuotientGroup.mk' (L (k + 1)) t = q.1 := by
        have hq : q.1 ∈ (L k).map (QuotientGroup.mk' (L (k + 1))) := by
          rw [← hT₀]; exact Subgroup.subset_closure q.2
        exact hq
      choose liftT hliftT_mem hliftT_eq using hlift
      let T : Set G := Set.range liftT
      have hT_fin : T.Finite := by
        have : Finite T₀ := hT₀_fin.to_subtype
        exact Set.finite_range liftT
      let π := QuotientGroup.mk' (L (k + 2))
      let U : Set (G ⧸ L (k + 2)) := (fun p : G × G ↦ π ⁅p.1, p.2⁆) '' (T ×ˢ S)
      have hU_fin : U.Finite := (hT_fin.prod hS_fin).image _
      have hU_sub : U ⊆ (L (k + 1)).map π := by
        rintro _ ⟨⟨t, s⟩, ⟨⟨q₀, rfl⟩, _⟩, rfl⟩
        exact ⟨⁅liftT q₀, s⁆, Subgroup.commutator_mem_commutator (hliftT_mem q₀) trivial, rfl⟩
      have hconj_eq (a : G) (ha : a ∈ L (k + 1)) (b : G) : π (b * a * b⁻¹) = π a := by
        have hcomm : ⁅a, b⁆ ∈ L (k + 2) := Subgroup.commutator_mem_commutator ha trivial
        have hinv : ⁅a, b⁆⁻¹ ∈ L (k + 2) := (L (k + 2)).inv_mem hcomm
        have hconj_mem : (b * a * b⁻¹) * a⁻¹ ∈ L (k + 2) := by
          have : (b * a * b⁻¹) * a⁻¹ = ⁅a, b⁆⁻¹ := by
            simp [commutatorElement_def, mul_assoc]
          rwa [this]
        have h1 : π ((b * a * b⁻¹) * a⁻¹) = 1 := (QuotientGroup.eq_one_iff _).2 hconj_mem
        rw [map_mul, map_inv, mul_inv_eq_one] at h1; exact h1
      have hcomm_ab (a₁ a₂ : G) (ha₁ : a₁ ∈ L (k + 1)) (ha₂ : a₂ ∈ L (k + 1)) :
          π a₁ * π a₂ = π a₂ * π a₁ := by
        have h1 := hconj_eq a₂ ha₂ a₁
        rw [map_mul, map_mul, map_inv] at h1
        have := congrArg (· * π a₁) h1
        simpa [mul_assoc] using this
      have hhom_right (x : G) (hx : x ∈ L k) :
          ∃ φ : G →* (G ⧸ L (k + 2)), ∀ g : G, φ g = π ⁅x, g⁆ := by
        refine ⟨⟨⟨fun g ↦ π ⁅x, g⁆, by simp⟩, fun g₁ g₂ ↦ ?_⟩, fun _ ↦ rfl⟩
        change π ⁅x, g₁ * g₂⁆ = π ⁅x, g₁⁆ * π ⁅x, g₂⁆
        have hid : ⁅x, g₁ * g₂⁆ = ⁅x, g₁⁆ * (g₁ * ⁅x, g₂⁆ * g₁⁻¹) := by
          simp [commutatorElement_def, mul_assoc]
        rw [hid, map_mul, hconj_eq _ (Subgroup.commutator_mem_commutator hx trivial) g₁]
      have hhom_left (g : G) :
          ∃ ψ : L k →* (G ⧸ L (k + 2)), ∀ x : L k, ψ x = π ⁅x.1, g⁆ := by
        refine ⟨⟨⟨fun x ↦ π ⁅x.1, g⁆, by simp⟩, fun x₁ x₂ ↦ ?_⟩, fun _ ↦ rfl⟩
        have hid : ⁅x₁.1 * x₂.1, g⁆ = (x₁.1 * ⁅x₂.1, g⁆ * x₁.1⁻¹) * ⁅x₁.1, g⁆ := by
          simp [commutatorElement_def, mul_assoc]
        have h2 : ⁅x₂.1, g⁆ ∈ L (k + 1) := Subgroup.commutator_mem_commutator x₂.2 trivial
        have h1 : ⁅x₁.1, g⁆ ∈ L (k + 1) := Subgroup.commutator_mem_commutator x₁.2 trivial
        change π ⁅x₁.1 * x₂.1, g⁆ = π ⁅x₁.1, g⁆ * π ⁅x₂.1, g⁆
        rw [hid, map_mul, hconj_eq _ h2 x₁.1, hcomm_ab _ _ h2 h1]
      have hmem_T (t : G) (ht : t ∈ T) (g : G) : π ⁅t, g⁆ ∈ Subgroup.closure U := by
        obtain ⟨q₀, rfl⟩ := ht
        obtain ⟨φ, hφ⟩ := hhom_right (liftT q₀) (hliftT_mem q₀)
        rw [← hφ g]
        have hg : g ∈ Subgroup.closure S := by rw [hS]; trivial
        induction hg using Subgroup.closure_induction with
        | mem s hs =>
          rw [hφ s]
          exact Subgroup.subset_closure ⟨(liftT q₀, s), ⟨⟨q₀, rfl⟩, hs⟩, rfl⟩
        | one => rw [map_one]; exact Subgroup.one_mem _
        | mul _ _ _ _ ih₁ ih₂ => rw [map_mul]; exact Subgroup.mul_mem _ ih₁ ih₂
        | inv _ _ ih => rw [map_inv]; exact Subgroup.inv_mem _ ih
      have hmem_all (x : G) (hx : x ∈ L k) (g : G) : π ⁅x, g⁆ ∈ Subgroup.closure U := by
        obtain ⟨ψ, hψ⟩ := hhom_left g
        have hmk : QuotientGroup.mk' (L (k + 1)) x ∈ Subgroup.closure T₀ := by
          rw [hT₀]; exact ⟨x, hx, rfl⟩
        have hex : ∀ q ∈ Subgroup.closure T₀,
            ∃ w : L k, QuotientGroup.mk' (L (k + 1)) w.1 = q ∧ ψ w ∈ Subgroup.closure U := by
          intro q hq
          induction hq using Subgroup.closure_induction with
          | mem q hq =>
            refine ⟨⟨liftT ⟨q, hq⟩, hliftT_mem ⟨q, hq⟩⟩, hliftT_eq ⟨q, hq⟩, ?_⟩
            rw [hψ]; exact hmem_T _ ⟨⟨q, hq⟩, rfl⟩ g
          | one => exact ⟨1, map_one _, by rw [map_one]; exact Subgroup.one_mem _⟩
          | mul _ _ _ _ ih₁ ih₂ =>
            obtain ⟨w₁, hw₁, hcl₁⟩ := ih₁; obtain ⟨w₂, hw₂, hcl₂⟩ := ih₂
            exact ⟨w₁ * w₂, by change QuotientGroup.mk' _ (w₁.1 * w₂.1) = _; rw [map_mul, hw₁, hw₂],
              by rw [map_mul]; exact Subgroup.mul_mem _ hcl₁ hcl₂⟩
          | inv _ _ ih =>
            obtain ⟨w, hw, hcl⟩ := ih
            exact ⟨w⁻¹, by change QuotientGroup.mk' _ (w.1⁻¹) = _; rw [map_inv, hw],
              by rw [map_inv]; exact Subgroup.inv_mem _ hcl⟩
        obtain ⟨w, hwx, hwcl⟩ := hex _ hmk
        have hdiff : x * w.1⁻¹ ∈ L (k + 1) := by
          rw [← QuotientGroup.eq_one_iff]
          change QuotientGroup.mk' (L (k + 1)) (x * w.1⁻¹) = 1
          rw [map_mul, map_inv, hwx, mul_inv_cancel]
        have hψ_diff : ψ ⟨x * w.1⁻¹, hL_anti k hdiff⟩ = 1 := by
          rw [hψ]; exact (QuotientGroup.eq_one_iff _).2
            (Subgroup.commutator_mem_commutator hdiff trivial)
        have hxw : (⟨x, hx⟩ : L k) = ⟨x * w.1⁻¹, hL_anti k hdiff⟩ * w :=
          Subtype.ext (by simp)
        rw [← hψ ⟨x, hx⟩, hxw, map_mul, hψ_diff, one_mul]; exact hwcl
      refine (Subgroup.fg_iff _).2 ⟨U, le_antisymm ((Subgroup.closure_le (K := _)).2 hU_sub) ?_,
        hU_fin⟩
      have hcl : ∀ y ∈ Subgroup.closure
          {z : G | ∃ x ∈ L k, ∃ g ∈ (⊤ : Subgroup G), ⁅x, g⁆ = z}, π y ∈ Subgroup.closure U := by
        intro y hy
        induction hy using Subgroup.closure_induction with
        | mem z hz =>
          obtain ⟨x, hx, g, _, rfl⟩ := hz; exact hmem_all x hx g
        | one => rw [map_one]; exact Subgroup.one_mem _
        | mul _ _ _ _ ih₁ ih₂ => rw [map_mul]; exact Subgroup.mul_mem _ ih₁ ih₂
        | inv _ _ ih => rw [map_inv]; exact Subgroup.inv_mem _ ih
      rintro _ ⟨y, hy, rfl⟩
      exact hcl y hy
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.1 ‹Group.IsNilpotent G›
  have hdown : ∀ m : ℕ, m ≤ n → (H ⊓ L (n - m)).FG := by
    intro m; induction m with
    | zero =>
      intro _; simp only [Nat.sub_zero]
      have : H ⊓ L n = ⊥ := by rw [show L n = ⊥ from hn, inf_bot_eq]
      rw [this]; exact Subgroup.FG.bot
    | succ m ih =>
      intro hmn
      let k := n - (m + 1)
      have hk1 : k + 1 = n - m := by omega
      have hIH : (H ⊓ L (k + 1)).FG := hk1 ▸ ih (Nat.le_of_succ_le hmn)
      have hinf : (H ⊓ L k) ⊓ L (k + 1) = H ⊓ L (k + 1) := by
        rw [inf_assoc, inf_of_le_right (hL_anti k)]
      have hmap_le : (H ⊓ L k).map (QuotientGroup.mk' (L (k + 1))) ≤
          (L k).map (QuotientGroup.mk' (L (k + 1))) :=
        Subgroup.map_mono inf_le_right
      let Qk := (L k).map (QuotientGroup.mk' (L (k + 1)))
      have hQk_comm : ∀ a b : Qk, a * b = b * a := fun a b ↦ by
        obtain ⟨x, hx, hxa⟩ := a.2; obtain ⟨y, hy, hyb⟩ := b.2
        apply Subtype.ext; change a.1 * b.1 = b.1 * a.1
        rw [← hxa, ← hyb]
        have hcomm : ⁅x, y⁆ ∈ L (k + 1) := Subgroup.commutator_mem_commutator hx trivial
        have h1 : QuotientGroup.mk' (L (k + 1)) (x * y * x⁻¹ * y⁻¹) = 1 :=
          (QuotientGroup.eq_one_iff _).2 hcomm
        simp only [map_mul, map_inv] at h1
        have h2 := congrArg (· * QuotientGroup.mk' (L (k + 1)) y *
          QuotientGroup.mk' (L (k + 1)) x) h1
        simpa [mul_assoc] using h2
      let : CommGroup Qk := { (inferInstance : Group Qk) with mul_comm := hQk_comm }
      have : Group.FG Qk := (Group.fg_iff_subgroup_fg Qk).2 (hQ_fg k)
      have hsub_fg : (((H ⊓ L k).map (QuotientGroup.mk' (L (k + 1)))).subgroupOf Qk).FG :=
        fg_subgroup_of_commGroup_fg _
      have hQ_sub : ((H ⊓ L k).map (QuotientGroup.mk' (L (k + 1)))).FG := by
        obtain ⟨S, hS, hS_fin⟩ := (Subgroup.fg_iff _).1 hsub_fg
        refine (Subgroup.fg_iff _).2 ⟨Subtype.val '' S, ?_, hS_fin.image _⟩
        have hmap_eq : (((H ⊓ L k).map (QuotientGroup.mk' (L (k + 1)))).subgroupOf Qk).map
            Qk.subtype = (H ⊓ L k).map (QuotientGroup.mk' (L (k + 1))) :=
          Subgroup.map_subgroupOf_eq_of_le hmap_le
        rw [← hmap_eq, ← hS, MonoidHom.map_closure]; rfl
      exact fg_of_extension (N := L (k + 1)) (hinf.symm ▸ hIH) hQ_sub
  have h0 := hdown n le_rfl
  simpa [L] using h0

private lemma isVirtuallyAbelian_of_fg_commutator_finite {H : Type*} [Group H] [Group.FG H]
    {K : Subgroup H} [K.Normal] [Finite K] (hcomm : ∀ x y : H, ⁅x, y⁆ ∈ K) :
    ∃ A : Subgroup H, A.FiniteIndex ∧ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
  classical
  let conjAct : H →* Equiv.Perm K :=
    { toFun := fun h ↦
        { toFun := fun k ↦ ⟨h * k.1 * h⁻¹, ‹K.Normal›.conj_mem k.1 k.2 h⟩
          invFun := fun k ↦ ⟨h⁻¹ * k.1 * h, by
            simpa using ‹K.Normal›.conj_mem k.1 k.2 h⁻¹⟩
          left_inv := fun k ↦ Subtype.ext (by simp [mul_assoc])
          right_inv := fun k ↦ Subtype.ext (by simp [mul_assoc]) }
      map_one' := by ext k; simp
      map_mul' := fun h₁ h₂ ↦ by ext k; simp [mul_assoc] }
  let H₁ : Subgroup H := conjAct.ker
  have hH₁_fin : H₁.FiniteIndex := Subgroup.finiteIndex_ker conjAct
  have hH₁_fg : Group.FG H₁ := Subgroup.fg_of_index_ne_zero H₁
  have hK_cent (x : H₁) (k : K) : x.1 * k.1 = k.1 * x.1 := by
    have hx : conjAct x.1 = 1 := x.2
    have h1 := congrArg (fun p : Equiv.Perm K ↦ (p k).1) hx
    change x.1 * k.1 * x.1⁻¹ = k.1 at h1
    have h2 := congrArg (· * x.1) h1
    simpa [mul_assoc] using h2
  obtain ⟨S, hS, hS_fin⟩ := Group.fg_iff.1 hH₁_fg
  let Sf : Finset H₁ := hS_fin.toFinset
  have hhom_comm (s : H₁) : ∃ ψ : H₁ →* K, ∀ x : H₁, (ψ x).1 = ⁅s.1, x.1⁆ := by
    refine ⟨⟨⟨fun x ↦ ⟨⁅s.1, x.1⁆, hcomm s.1 x.1⟩, Subtype.ext (by simp)⟩, fun x y ↦ ?_⟩,
      fun _ ↦ rfl⟩
    apply Subtype.ext
    change ⁅s.1, x.1 * y.1⁆ = ⁅s.1, x.1⁆ * ⁅s.1, y.1⁆
    have h1 : ⁅s.1, x.1 * y.1⁆ = ⁅s.1, x.1⁆ * (x.1 * ⁅s.1, y.1⁆ * x.1⁻¹) := by
      simp [commutatorElement_def, mul_assoc]
    have h2 : x.1 * ⁅s.1, y.1⁆ * x.1⁻¹ = ⁅s.1, y.1⁆ := by
      rw [hK_cent x ⟨⁅s.1, y.1⁆, hcomm s.1 y.1⟩, mul_inv_cancel_right]
    rw [h1, h2]
  choose ψ hψ using hhom_comm
  let A₁ : Subgroup H₁ := ⨅ s ∈ Sf, (ψ s).ker
  have hA₁_fin : A₁.FiniteIndex :=
    Subgroup.finiteIndex_iInf' (f := fun s ↦ (ψ s).ker) (fun s _ ↦ Subgroup.finiteIndex_ker (ψ s))
  have hA₁_comm : ∀ a ∈ A₁, ∀ b ∈ A₁, a * b = b * a := by
    intro a ha b _
    have hcomm_S (s : H₁) (hs : s ∈ S) : s * a = a * s := by
      have hs' : s ∈ Sf := hS_fin.mem_toFinset.2 hs
      have ha_ker : a ∈ (ψ s).ker := (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 ha s)) hs'
      have h1 : ⁅s.1, a.1⁆ = 1 := by
        have := congrArg Subtype.val ha_ker; rwa [hψ s a] at this
      apply Subtype.ext
      have h2 := congrArg (· * a.1 * s.1) h1
      simpa [commutatorElement_def, mul_assoc] using h2
    have hcomm_all : ∀ x ∈ Subgroup.closure S, a * x = x * a := by
      intro x hx
      induction hx using Subgroup.closure_induction with
      | mem s hs => exact (hcomm_S s hs).symm
      | one => simp
      | mul x y _ _ ihx ihy => rw [← mul_assoc, ihx, mul_assoc, ihy, ← mul_assoc]
      | inv x _ ihx =>
        have := congrArg (fun z ↦ x⁻¹ * z * x⁻¹) ihx.symm
        simpa [mul_assoc] using this
    exact hcomm_all b (by rw [hS]; trivial)
  let A : Subgroup H := A₁.map H₁.subtype
  have hA_fin : A.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, A₁.index_map_of_injective H₁.subtype_injective,
      Subgroup.range_subtype]
    exact mul_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := A₁))
      (Subgroup.FiniteIndex.index_ne_zero (H := H₁))
  refine ⟨A, hA_fin, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  exact congrArg Subtype.val (hA₁_comm a ha b hb)

private lemma isTranslation_of_commute_fullRank_lattice {k : ℕ}
    {v : Fin k → EuclideanSpace ℝ (Fin k)} (hli : LinearIndependent ℝ v)
    (f : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))
    (hcomm : ∀ z : Fin k → ℤ, ∀ u : EuclideanSpace ℝ (Fin k),
      f (u + ∑ i, (z i : ℝ) • v i) = f u + ∑ i, (z i : ℝ) • v i) :
    ∀ u : EuclideanSpace ℝ (Fin k), f u = u + f 0 := by
  obtain ⟨C₀, -, hcov⟩ := linearIndependent_basis_cocompact hli
  have hbdd (u : EuclideanSpace ℝ (Fin k)) : ‖f u - u‖ ≤ C₀ + ‖f 0‖ + C₀ := by
    obtain ⟨z, hz⟩ := hcov u
    set w := ∑ i : Fin k, (z i : ℝ) • v i
    set r := u - w
    have hr : ‖r‖ ≤ C₀ := by simpa [r, w, dist_eq_norm, norm_sub_rev] using hz
    have hfu : f u = f r + w := by rw [show u = r + w by simp [r], hcomm z r]
    rw [hfu, show (f r + w) - u = (f r - f 0) + f 0 - r by simp [r]; abel]
    calc ‖(f r - f 0) + f 0 - r‖ ≤ ‖(f r - f 0) + f 0‖ + ‖r‖ := norm_sub_le _ _
      _ ≤ (‖f r - f 0‖ + ‖f 0‖) + ‖r‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = dist (f r) (f 0) + ‖f 0‖ + ‖r‖ := by rw [dist_eq_norm]
      _ = ‖r‖ + ‖f 0‖ + ‖r‖ := by rw [f.dist_eq, dist_zero_right]
      _ ≤ C₀ + ‖f 0‖ + C₀ := by linarith
  have hmid (a b : EuclideanSpace ℝ (Fin k)) :
      f ((1 / 2 : ℝ) • (a + b)) = (1 / 2 : ℝ) • (f a + f b) := by
    have hseg1 : TauCeti.IsGeodesicSegment (fun θ : ℝ ↦ f ((1 - θ) • a + θ • b)) (f a) (f b) := by
      refine ⟨by simp, by simp, fun s hs t ht ↦ ?_⟩
      rw [f.dist_eq, f.dist_eq, dist_eq_norm, dist_eq_norm]
      have hsub : ((1 - s) • a + s • b) - ((1 - t) • a + t • b) = (t - s) • (a - b) := by
        module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_sub_comm]
    have hseg2 : TauCeti.IsGeodesicSegment (fun θ : ℝ ↦ (1 - θ) • f a + θ • f b) (f a) (f b) := by
      refine ⟨by simp, by simp, fun s hs t ht ↦ ?_⟩
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : ((1 - s) • f a + s • f b) - ((1 - t) • f a + t • f b) =
          (t - s) • (f a - f b) := by module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_sub_comm]
    have hm := hseg1.eqOn hseg2 (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨by norm_num, by norm_num⟩)
    dsimp only at hm
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hm
    simpa only [smul_add] using hm
  have hpow (u : EuclideanSpace ℝ (Fin k)) (n : ℕ) :
      f ((2 : ℝ) ^ n • u) - f 0 = (2 : ℝ) ^ n • (f u - f 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hmid 0 ((2 : ℝ) ^ (n + 1) • u)
      have harg : (1 / 2 : ℝ) • ((0 : EuclideanSpace ℝ (Fin k)) + (2 : ℝ) ^ (n + 1) • u) =
          (2 : ℝ) ^ n • u := by rw [zero_add, smul_smul]; congr 1; ring
      rw [harg] at h1
      have h2 : (2 : ℝ) • f ((2 : ℝ) ^ n • u) = f 0 + f ((2 : ℝ) ^ (n + 1) • u) := by
        rw [h1, smul_smul]; norm_num
      have h3 : f ((2 : ℝ) ^ (n + 1) • u) - f 0 = (2 : ℝ) • (f ((2 : ℝ) ^ n • u) - f 0) := by
        rw [smul_sub, h2]; module
      rw [h3, ih, smul_smul]; congr 1; ring
  intro u
  have h0 : ‖(f u - f 0) - u‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖(f u - f 0) - u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    set M := C₀ + ‖f 0‖ + C₀ + ‖f 0‖
    obtain ⟨n, hn⟩ := exists_nat_gt (M / ‖(f u - f 0) - u‖)
    have h2n : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have hgt : M < (2 : ℝ) ^ n * ‖(f u - f 0) - u‖ := (div_lt_iff₀ hpos).1 (hn.trans h2n)
    have hle : (2 : ℝ) ^ n * ‖(f u - f 0) - u‖ ≤ M := by
      have h1 : (2 : ℝ) ^ n * ‖(f u - f 0) - u‖ = ‖(2 : ℝ) ^ n • ((f u - f 0) - u)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [h1, smul_sub, ← hpow u n,
        show f ((2 : ℝ) ^ n • u) - f 0 - (2 : ℝ) ^ n • u =
          (f ((2 : ℝ) ^ n • u) - (2 : ℝ) ^ n • u) - f 0 by abel]
      exact (norm_sub_le _ _).trans (add_le_add (hbdd ((2 : ℝ) ^ n • u)) le_rfl)
    linarith
  have heq : (f u - f 0) - u = 0 := norm_eq_zero.1 h0
  rw [sub_eq_zero] at heq
  exact eq_add_of_sub_eq heq

private lemma isVirtuallyAbelian_of_upperCentralSeries_eq_top :
    ∀ (c : ℕ) {X : Type*} [MetricSpace X] [CompleteSpace X] [TauCeti.IsCATZeroSpace X]
      [Nonempty X] {N : Subgroup (X ≃ᵢ X)} [Group.FG N],
      Subgroup.upperCentralSeries N c = ⊤ → IsMetricProperAction N → (∀ g ∈ N, IsSemisimple g) →
      ∃ A : Subgroup N, A.FiniteIndex ∧ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
  intro c
  induction c with
  | zero =>
    intro X _ _ _ _ N _ htop _ _
    refine ⟨⊤, inferInstance, fun a _ b _ ↦ ?_⟩
    have ha : a ∈ (⊥ : Subgroup N) := by
      rw [← Subgroup.upperCentralSeries_zero, htop]; trivial
    have hb : b ∈ (⊥ : Subgroup N) := by
      rw [← Subgroup.upperCentralSeries_zero, htop]; trivial
    rw [Subgroup.mem_bot.1 ha, Subgroup.mem_bot.1 hb]
  | succ c ih =>
    intro X _ _ _ _ N _ htop hprop hsemi
    classical
    have hN_nilp : Group.IsNilpotent N := ⟨⟨c + 1, htop⟩⟩
    let Z : Subgroup N := Subgroup.center N
    let : CommGroup Z :=
      { (inferInstance : Group Z) with
        mul_comm := fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.1 a.2 b.1).symm }
    have hZ_fg : Group.FG Z := (Group.fg_iff_subgroup_fg Z).2 (fg_subgroup_of_fg_nilpotent Z)
    obtain ⟨ι, j, _, _, p, _, eexp, ⟨eZ⟩⟩ :=
      CommGroup.equiv_free_prod_prod_multiplicative_zmod Z
    let k := Fintype.card j
    let ej : j ≃ Fin k := Fintype.equivFin j
    let freeEmb : Multiplicative (Fin k → ℤ) →* Z :=
      eZ.symm.toMonoidHom.comp
        { toFun := fun z ↦ (fun i ↦ Multiplicative.ofAdd (Multiplicative.toAdd z (ej i)), 1)
          map_one' := by ext i <;> simp
          map_mul' := fun z₁ z₂ ↦ by
            apply Prod.ext
            · ext i; simp [ofAdd_add]
            · simp }
    have hfree_inj : Function.Injective freeEmb := fun z₁ z₂ h12 ↦ by
      have h1 := congrArg (fun z ↦ (eZ z).1) h12
      simp only [freeEmb, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.apply_symm_apply] at h1
      apply Multiplicative.toAdd.injective; ext m
      have hm := congrFun h1 (ej.symm m)
      simpa using congrArg Multiplicative.toAdd hm
    let A₀Z : Subgroup Z := freeEmb.range
    have hA₀Z_fin : A₀Z.FiniteIndex := by
      let projT : Z →* ((i : ι) → Multiplicative (ZMod (p i ^ eexp i))) :=
        (MonoidHom.snd _ _).comp eZ.toMonoidHom
      have hker : projT.ker ≤ A₀Z := fun z hz ↦ by
        have h2 : (eZ z).2 = 1 := hz
        refine ⟨Multiplicative.ofAdd (fun m ↦ Multiplicative.toAdd ((eZ z).1 (ej.symm m))), ?_⟩
        apply eZ.injective
        simp only [freeEmb, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
          MulEquiv.apply_symm_apply]
        apply Prod.ext
        · ext i; simp
        · exact h2.symm
      have : Finite ((i : ι) → Multiplicative (ZMod (p i ^ eexp i))) := by
        have (i : ι) : NeZero (p i ^ eexp i) := ⟨pow_ne_zero _ (‹∀ i, Nat.Prime (p i)› i).ne_zero⟩
        infer_instance
      have : projT.ker.FiniteIndex := Subgroup.finiteIndex_ker projT
      exact Subgroup.finiteIndex_of_le hker
    let A₀ : Subgroup N := A₀Z.map Z.subtype
    let A₀X : Subgroup (X ≃ᵢ X) := A₀.map N.subtype
    let e1 : A₀X ≃* A₀ :=
      { toFun := fun a ↦ ⟨⟨a.1, by obtain ⟨n, _, hna⟩ := a.2; rw [← hna]; exact n.2⟩, by
          obtain ⟨n, hn, hna⟩ := a.2
          have heq : (⟨a.1, by rw [← hna]; exact n.2⟩ : N) = n := Subtype.ext hna.symm
          rw [heq]; exact hn⟩
        invFun := fun a ↦ ⟨a.1.1, ⟨a.1, a.2, rfl⟩⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        map_mul' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl) }
    let e2 : A₀ ≃* A₀Z :=
      { toFun := fun a ↦ ⟨⟨a.1, by obtain ⟨z, _, hza⟩ := a.2; rw [← hza]; exact z.2⟩, by
          obtain ⟨z, hz, hza⟩ := a.2
          have heq : (⟨a.1, by rw [← hza]; exact z.2⟩ : Z) = z := Subtype.ext hza.symm
          rw [heq]; exact hz⟩
        invFun := fun a ↦ ⟨a.1.1, ⟨a.1, a.2, rfl⟩⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        map_mul' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl) }
    let e3 : A₀Z ≃* Multiplicative (Fin k → ℤ) :=
      (MulEquiv.ofBijective freeEmb.rangeRestrict
        ⟨fun x y hxy ↦ hfree_inj (congrArg Subtype.val hxy), freeEmb.rangeRestrict_surjective⟩).symm
    let eA₀ : A₀X ≃* Multiplicative (Fin k → ℤ) := (e1.trans e2).trans e3
    have hA₀X_le : A₀X ≤ N := fun _ ⟨n, _, hn⟩ ↦ hn ▸ n.2
    obtain ⟨Y, -, hY_ne, hY_closed, hY_conv, Φ, w, hli, hact⟩ :=
      flatTorus_splitting eA₀ (hprop.mono hA₀X_le) (fun a ha ↦ hsemi a (hA₀X_le ha))
    have : Nonempty Y := hY_ne.to_subtype
    have : CompleteSpace Y := hY_closed.isComplete.completeSpace_coe
    have : TauCeti.IsCATZeroSpace Y :=
      PaperLib.Metric.IsCATZeroSpace.subtype_of_isGeodesicallyConvex hY_conv
    have hcomm_A₀ (g : N) (a : A₀X) : g.1 * a.1 = a.1 * g.1 := by
      obtain ⟨n, ⟨z, -, rfl⟩, hna⟩ := a.2
      have hcommN : g * z.1 = z.1 * g := Subgroup.mem_center_iff.1 z.2 g
      have := congrArg Subtype.val hcommN
      simpa [← hna] using this
    have hnorm_A₀ (g : N) :
        ∀ a ∈ A₀X, g.1 * a * g.1⁻¹ ∈ A₀X ∧ g.1⁻¹ * a * g.1 ∈ A₀X := fun a ha ↦ by
      have hc := hcomm_A₀ g ⟨a, ha⟩
      refine ⟨by rwa [hc, mul_inv_cancel_right], ?_⟩
      have hc' : g.1⁻¹ * a = a * g.1⁻¹ := by
        have := congrArg (fun f ↦ g.1⁻¹ * f * g.1⁻¹) hc.symm
        simpa [mul_assoc] using this
      simpa [hc', mul_assoc] using ha
    have hsplit_all (g : N) := flatTorus_normalizer_splitting eA₀ hY_ne hY_conv Φ w hli hact
      (hnorm_A₀ g)
    choose ρ_fun σ_fun hρσ using hsplit_all
    have hρσ_uniq {g : N} {fY : Y ≃ᵢ Y} {fE : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)}
        (h : ∀ y u, g.1 (Φ (WithLp.toLp 2 (y, u)) : X) = (Φ (WithLp.toLp 2 (fY y, fE u)) : X)) :
        fY = ρ_fun g ∧ fE = σ_fun g := by
      obtain ⟨y₀⟩ := ‹Nonempty Y›
      have h1 (y : Y) (u : EuclideanSpace ℝ (Fin k)) : fY y = ρ_fun g y ∧ fE u = σ_fun g u := by
        have hpair := Φ.injective (Subtype.ext ((h y u).symm.trans (hρσ g y u)))
        exact ⟨congrArg (fun p ↦ p.fst) hpair, congrArg (fun p ↦ p.snd) hpair⟩
      exact ⟨IsometryEquiv.ext fun y ↦ (h1 y 0).1, IsometryEquiv.ext fun u ↦ (h1 y₀ u).2⟩
    let ρ : N →* (Y ≃ᵢ Y) :=
      { toFun := ρ_fun
        map_one' := (hρσ_uniq (g := 1) (fY := 1) (fE := 1) (fun y u ↦ by simp)).1.symm
        map_mul' := fun g₁ g₂ ↦ (hρσ_uniq (g := g₁ * g₂) (fY := ρ_fun g₁ * ρ_fun g₂)
          (fE := σ_fun g₁ * σ_fun g₂) (fun y u ↦ by
            change g₁.1 (g₂.1 (Φ (WithLp.toLp 2 (y, u)) : X)) = _
            rw [hρσ g₂ y u, hρσ g₁]; rfl)).1.symm }
    let σ : N →* (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) :=
      { toFun := σ_fun
        map_one' := (hρσ_uniq (g := 1) (fY := 1) (fE := 1) (fun y u ↦ by simp)).2.symm
        map_mul' := fun g₁ g₂ ↦ (hρσ_uniq (g := g₁ * g₂) (fY := ρ_fun g₁ * ρ_fun g₂)
          (fE := σ_fun g₁ * σ_fun g₂) (fun y u ↦ by
            change g₁.1 (g₂.1 (Φ (WithLp.toLp 2 (y, u)) : X)) = _
            rw [hρσ g₂ y u, hρσ g₁]; rfl)).2.symm }
    have hσ_trans (g : N) (u : EuclideanSpace ℝ (Fin k)) : σ g u = u + σ g 0 := by
      refine isTranslation_of_commute_fullRank_lattice hli (σ g) (fun z u ↦ ?_) u
      let a : A₀X := eA₀.symm (Multiplicative.ofAdd z)
      have ha_eq : Multiplicative.toAdd (w a) = ∑ i : Fin k, (z i : ℝ) •
          Multiplicative.toAdd (w (eA₀.symm (Multiplicative.ofAdd (Pi.single i 1)))) :=
        hom_sum_eq_w eA₀ w z
      obtain ⟨y₀⟩ := ‹Nonempty Y›
      have hL : g.1 (a.1 (Φ (WithLp.toLp 2 (y₀, u)) : X)) =
          (Φ (WithLp.toLp 2 (ρ g y₀, σ g (u + Multiplicative.toAdd (w a)))) : X) := by
        rw [hact a y₀ u, hρσ g]; rfl
      have hR : a.1 (g.1 (Φ (WithLp.toLp 2 (y₀, u)) : X)) =
          (Φ (WithLp.toLp 2 (ρ g y₀, σ g u + Multiplicative.toAdd (w a))) : X) := by
        rw [hρσ g, hact a]; rfl
      have hcomm_pt : g.1 (a.1 (Φ (WithLp.toLp 2 (y₀, u)) : X)) =
          a.1 (g.1 (Φ (WithLp.toLp 2 (y₀, u)) : X)) := by
        have := congrArg (fun f : X ≃ᵢ X ↦ f (Φ (WithLp.toLp 2 (y₀, u)) : X)) (hcomm_A₀ g a)
        simpa using this
      have hpair := Φ.injective (Subtype.ext (hL.symm.trans (hcomm_pt.trans hR)))
      have hsnd := congrArg (fun p ↦ p.snd) hpair
      simpa [ha_eq] using hsnd
    have hσ_comm (g₁ g₂ : N) : σ g₁ * σ g₂ = σ g₂ * σ g₁ := by
      apply IsometryEquiv.ext; intro u
      change σ g₁ (σ g₂ u) = σ g₂ (σ g₁ u)
      rw [hσ_trans g₂ u, hσ_trans g₁ (u + σ g₂ 0), hσ_trans g₁ u, hσ_trans g₂ (u + σ g₁ 0)]; abel
    have hρ_A₀ (a : N) (ha : a ∈ A₀) : ρ a = 1 := by
      have haX : a.1 ∈ A₀X := ⟨a, ha, rfl⟩
      exact (hρσ_uniq (g := a) (fY := 1) (fE := IsometryEquiv.addRight
        (Multiplicative.toAdd (w ⟨a.1, haX⟩))) (fun y u ↦ hact ⟨a.1, haX⟩ y u)).1.symm
    have hσ_A₀ (a : N) (ha : a ∈ A₀) : σ a 0 = Multiplicative.toAdd (w ⟨a.1, ⟨a, ha, rfl⟩⟩) := by
      have haX : a.1 ∈ A₀X := ⟨a, ha, rfl⟩
      have h2 := (hρσ_uniq (g := a) (fY := 1) (fE := IsometryEquiv.addRight
        (Multiplicative.toAdd (w ⟨a.1, haX⟩))) (fun y u ↦ hact ⟨a.1, haX⟩ y u)).2
      change σ_fun a 0 = _
      simpa using (congrArg (fun f : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k) ↦ f 0)
        h2).symm
    let ρZ : Z →* (Y ≃ᵢ Y) := ρ.comp Z.subtype
    have hρZ_fin : (ρZ.range : Set (Y ≃ᵢ Y)).Finite := by
      have hle : A₀Z ≤ ρZ.ker := fun z hz ↦ hρ_A₀ z.1 ⟨z, hz, rfl⟩
      have : ρZ.ker.FiniteIndex := Subgroup.finiteIndex_of_le hle
      have : Finite (Z ⧸ ρZ.ker) := Subgroup.finite_quotient_of_finiteIndex
      have : Finite ρZ.range := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange ρZ).toEquiv
      exact Set.toFinite _
    let : MulAction ρZ.range Y :=
      { smul := fun g y ↦ g.1 y
        one_smul := fun _ ↦ rfl
        mul_smul := fun _ _ _ ↦ rfl }
    have : IsIsometricSMul ρZ.range Y := ⟨fun g ↦ g.1.isometry⟩
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    have horb_bdd : Bornology.IsBounded (MulAction.orbit ρZ.range y₀) := by
      have hfin : (MulAction.orbit ρZ.range y₀).Finite := by
        have : Finite ρZ.range := hρZ_fin.to_subtype
        exact Set.finite_range _
      exact hfin.isBounded
    obtain ⟨y_fix, hy_fix⟩ := TauCeti.IsCATZeroSpace.exists_fixedPoint_of_isBounded_orbit horb_bdd
    let Y' : Set Y := fixedPoints ρZ.range
    have hY'_ne : Y'.Nonempty := ⟨y_fix, mem_fixedPoints_iff.2 fun f hf ↦ hy_fix ⟨f, hf⟩⟩
    have hY'_closed : IsClosed Y' := isClosed_fixedPoints ρZ.range
    have hY'_conv : IsGeodesicallyConvex Y' := isGeodesicallyConvex_fixedPoints ρZ.range
    have : Nonempty Y' := hY'_ne.to_subtype
    have : CompleteSpace Y' := hY'_closed.isComplete.completeSpace_coe
    have : TauCeti.IsCATZeroSpace Y' :=
      PaperLib.Metric.IsCATZeroSpace.subtype_of_isGeodesicallyConvex hY'_conv
    have hρ_pres (g : N) (y : Y) (hy : y ∈ Y') : ρ g y ∈ Y' := by
      rw [mem_fixedPoints_iff]; rintro _ ⟨z, rfl⟩
      have hcommZ : g * z.1 = z.1 * g := Subgroup.mem_center_iff.1 z.2 g
      have hcommρ : ρ g * ρ z.1 = ρ z.1 * ρ g := by rw [← map_mul, hcommZ, map_mul]
      have hyz : ρ z.1 y = y := mem_fixedPoints_iff.1 hy (ρZ z) ⟨z, rfl⟩
      change (ρ z.1 * ρ g) y = ρ g y
      rw [← hcommρ]; exact congrArg (ρ g) hyz
    let ρ' : N →* (Y' ≃ᵢ Y') :=
      { toFun := fun g ↦
          { toFun := fun y ↦ ⟨ρ g y.1, hρ_pres g y.1 y.2⟩
            invFun := fun y ↦ ⟨(ρ g)⁻¹ y.1, by
              rw [← map_inv]; exact hρ_pres g⁻¹ y.1 y.2⟩
            left_inv := fun y ↦ Subtype.ext (by simp)
            right_inv := fun y ↦ Subtype.ext (by simp)
            isometry_toFun := Isometry.of_dist_eq fun y₁ y₂ ↦
              (Subtype.dist_eq _ _).trans ((ρ g).dist_eq y₁.1 y₂.1) }
        map_one' := by ext y; simp
        map_mul' := fun g₁ g₂ ↦ by ext y; simp }
    have hZ_ker : Z ≤ ρ'.ker := fun z hz ↦ by
      apply IsometryEquiv.ext; intro y; apply Subtype.ext
      exact mem_fixedPoints_iff.1 y.2 (ρZ ⟨z, hz⟩) ⟨⟨z, hz⟩, rfl⟩
    let Q : Subgroup (Y' ≃ᵢ Y') := ρ'.range
    have hQ_fg : Group.FG Q := Group.fg_of_surjective ρ'.rangeRestrict_surjective
    have hQ_uc : Subgroup.upperCentralSeries Q c = ⊤ := by
      let qN : N ⧸ Z →* Q := QuotientGroup.lift Z ρ'.rangeRestrict (fun z hz ↦
        Subtype.ext (hZ_ker hz))
      have hqN_surj : Function.Surjective qN := fun ⟨q, g, hg⟩ ↦
        ⟨QuotientGroup.mk g, Subtype.ext hg⟩
      have hNZ_uc : Subgroup.upperCentralSeries (N ⧸ Z) c = ⊤ := by
        have hcomap := Subgroup.comap_upperCentralSeries_quotient_center (G := N) c
        rw [htop] at hcomap
        rw [eq_top_iff]; intro q _
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z q
        have hg : g ∈ Subgroup.comap (QuotientGroup.mk' Z)
            (Subgroup.upperCentralSeries (N ⧸ Z) c) := by
          rw [hcomap]; trivial
        exact hg
      have hmap_le : ∀ n : ℕ,
          (Subgroup.upperCentralSeries (N ⧸ Z) n).map qN ≤ Subgroup.upperCentralSeries Q n := by
        intro n; induction n with
        | zero => simp [Subgroup.upperCentralSeries_zero]
        | succ n ih' =>
          rintro _ ⟨x, hx, rfl⟩
          rw [Subgroup.mem_upperCentralSeries_succ_iff]; intro y
          obtain ⟨g, rfl⟩ := hqN_surj y
          rw [← map_commutatorElement]
          exact ih' ⟨⁅x, g⁆, Subgroup.mem_upperCentralSeries_succ_iff.1 hx g, rfl⟩
      rw [eq_top_iff, ← Subgroup.map_top_of_surjective qN hqN_surj, ← hNZ_uc]
      exact hmap_le c
    have hQ_prop : IsMetricProperAction Q := isMetricProperAction_iff.2 fun y' r ↦ by
      obtain ⟨C₀, hC₀, hcov⟩ := linearIndependent_basis_cocompact hli
      set x₀ : X := (Φ (WithLp.toLp 2 (y'.1, 0)) : X)
      set R : ℝ := Real.sqrt (max 0 r ^ 2 + C₀ ^ 2)
      let S : Set (X ≃ᵢ X) := {g : X ≃ᵢ X | g ∈ N ∧ dist x₀ (g x₀) ≤ R}
      have hS_fin : S.Finite := isMetricProperAction_iff.1 hprop x₀ R
      have hsub : {q : Y' ≃ᵢ Y' | q ∈ Q ∧ dist y' (q y') ≤ r} ⊆
          (fun g : N ↦ ρ' g) '' {g : N | g.1 ∈ S} := by
        rintro q ⟨⟨g, rfl⟩, hdist⟩
        obtain ⟨z, hz⟩ := hcov (-(σ g 0))
        let aX : A₀X := eA₀.symm (Multiplicative.ofAdd z)
        have haN : aX.1 ∈ N := hA₀X_le aX.2
        have haA₀ : (⟨aX.1, haN⟩ : N) ∈ A₀ := by
          obtain ⟨n, hn, hna⟩ := aX.2
          have : (⟨aX.1, haN⟩ : N) = n := Subtype.ext hna.symm
          rwa [this]
        have haZ : (⟨aX.1, haN⟩ : N) ∈ Z := by obtain ⟨z', _, hz'⟩ := haA₀; exact hz' ▸ z'.2
        let g' : N := g * ⟨aX.1, haN⟩
        have hρ'g' : ρ' g' = ρ' g := by
          rw [map_mul, hZ_ker haZ, mul_one]
        have hσg' : ‖σ g' 0‖ ≤ C₀ := by
          have h1 : σ g' 0 = σ g (σ ⟨aX.1, haN⟩ 0) := by rw [map_mul]; rfl
          rw [h1, hσ_trans g, hσ_A₀ ⟨aX.1, haN⟩ haA₀]
          have hw : Multiplicative.toAdd (w ⟨aX.1, ⟨⟨aX.1, haN⟩, haA₀, rfl⟩⟩) =
              ∑ i : Fin k, (z i : ℝ) •
                Multiplicative.toAdd (w (eA₀.symm (Multiplicative.ofAdd (Pi.single i 1)))) :=
            hom_sum_eq_w eA₀ w z
          rw [hw]
          rw [dist_eq_norm, sub_neg_eq_add] at hz
          exact hz
        refine ⟨g', ⟨g'.2, ?_⟩, hρ'g'⟩
        have hsq : dist x₀ (g'.1 x₀) ^ 2 = dist y' (ρ' g y') ^ 2 + ‖σ g' 0‖ ^ 2 := by
          have hg'x₀ : g'.1 x₀ = (Φ (WithLp.toLp 2 (ρ_fun g' y'.1, σ_fun g' 0)) : X) :=
            hρσ g' y'.1 0
          rw [hg'x₀, show x₀ = (Φ (WithLp.toLp 2 (y'.1, 0)) : X) from rfl,
            ← Subtype.dist_eq, Φ.dist_eq, withLpProd_dist_sq_eq, dist_zero_left]
          have hρ_eq : ρ_fun g' y'.1 = (ρ' g y').1 := by
            have := congrArg (fun f : Y' ≃ᵢ Y' ↦ (f y').1) hρ'g'; exact this
          rw [hρ_eq, ← Subtype.dist_eq (x := y') (y := ρ' g y')]; rfl
        have hbd_sq : dist x₀ (g'.1 x₀) ^ 2 ≤ max 0 r ^ 2 + C₀ ^ 2 := by
          rw [hsq]
          have h1 : dist y' (ρ' g y') ^ 2 ≤ max 0 r ^ 2 := by
            have := hdist.trans (le_max_right 0 r)
            nlinarith [dist_nonneg (x := y') (y := ρ' g y'), le_max_left (0 : ℝ) r]
          have h2 : ‖σ g' 0‖ ^ 2 ≤ C₀ ^ 2 := by nlinarith [norm_nonneg (σ g' 0)]
          linarith
        exact Real.le_sqrt_of_sq_le hbd_sq
      have hpre_fin : ({g : N | g.1 ∈ S} : Set N).Finite :=
        hS_fin.preimage Subtype.val_injective.injOn
      exact (hpre_fin.image _).subset hsub
    have hQ_semi : ∀ q ∈ Q, IsSemisimple q := by
      rintro _ ⟨g, rfl⟩
      let C : Set X := (fun p : WithLp 2 (Y' × EuclideanSpace ℝ (Fin k)) ↦
        (Φ (WithLp.toLp 2 (p.fst.1, p.snd)) : X)) '' univ
      let mapC : WithLp 2 (Y' × EuclideanSpace ℝ (Fin k)) → X :=
        fun p ↦ (Φ (WithLp.toLp 2 (p.fst.1, p.snd)) : X)
      have hmapC_iso : Isometry mapC := Isometry.of_dist_eq fun p₁ p₂ ↦ by
        rw [← Subtype.dist_eq, Φ.dist_eq]
        have hsq : dist (WithLp.toLp 2 (p₁.fst.1, p₁.snd))
            (WithLp.toLp 2 (p₂.fst.1, p₂.snd)) ^ 2 = dist p₁ p₂ ^ 2 := by
          rw [withLpProd_dist_sq_eq, PaperLib.WithLp.prod_dist_sq_eq,
            Subtype.dist_eq (x := p₁.fst) (y := p₂.fst)]
        nlinarith [dist_nonneg (x := WithLp.toLp 2 (p₁.fst.1, p₁.snd))
          (y := WithLp.toLp 2 (p₂.fst.1, p₂.snd)), dist_nonneg (x := p₁) (y := p₂)]
      have hC_eq : C = range mapC := image_univ
      have hC_ne : C.Nonempty := by rw [hC_eq]; exact ⟨mapC (WithLp.toLp 2 (⟨y_fix,
        mem_fixedPoints_iff.2 fun f hf ↦ hy_fix ⟨f, hf⟩⟩, 0)), _, rfl⟩
      have hC_comp : IsComplete C := by
        rw [hC_eq]
        have : CompleteSpace (WithLp 2 (Y' × EuclideanSpace ℝ (Fin k))) :=
          Metric.complete_of_cauchySeq_tendsto fun s hs ↦ by
            have hfst : CauchySeq (fun n ↦ (s n).fst) := Metric.cauchySeq_iff.2 fun ε hε ↦ by
              obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 hs ε hε
              exact ⟨M, fun m hm n hn ↦ (WithLp.dist_fst_le (s m) (s n)).trans_lt (hM m hm n hn)⟩
            have hsnd : CauchySeq (fun n ↦ (s n).snd) := Metric.cauchySeq_iff.2 fun ε hε ↦ by
              obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 hs ε hε
              exact ⟨M, fun m hm n hn ↦ (WithLp.dist_snd_le (s m) (s n)).trans_lt (hM m hm n hn)⟩
            obtain ⟨yf, hyf⟩ := cauchySeq_tendsto_of_complete hfst
            obtain ⟨ys, hys⟩ := cauchySeq_tendsto_of_complete hsnd
            refine ⟨WithLp.toLp 2 (yf, ys), Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
            obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.1 hyf (ε / 2) (by positivity)
            obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.1 hys (ε / 2) (by positivity)
            refine ⟨max M₁ M₂, fun n hn ↦ ?_⟩
            have hd1 := hM₁ n (le_trans (le_max_left _ _) hn)
            have hd2 := hM₂ n (le_trans (le_max_right _ _) hn)
            have hsq : dist (s n) (WithLp.toLp 2 (yf, ys)) ^ 2 =
                dist (s n).fst yf ^ 2 + dist (s n).snd ys ^ 2 := PaperLib.WithLp.prod_dist_sq_eq _ _
            nlinarith [dist_nonneg (x := s n) (y := WithLp.toLp 2 (yf, ys)),
              dist_nonneg (x := (s n).fst) (y := yf), dist_nonneg (x := (s n).snd) (y := ys)]
        exact hmapC_iso.isUniformInducing.isComplete_range
      have hC_conv : IsGeodesicallyConvex C := by
        rw [hC_eq, isGeodesicallyConvex_iff]; rintro τ _ _ hτ ⟨p₁, rfl⟩ ⟨p₂, rfl⟩ θ hθ
        have hseg := (isGeodesicSegment_withLpProd p₁.fst p₂.fst p₁.snd p₂.snd).comp_isometry
          hmapC_iso
        have hp₁ : WithLp.toLp 2 (p₁.fst, p₁.snd) = p₁ := (WithLp.equiv 2 _).injective rfl
        have hp₂ : WithLp.toLp 2 (p₂.fst, p₂.snd) = p₂ := (WithLp.equiv 2 _).injective rfl
        rw [hp₁, hp₂] at hseg; rw [hτ.eqOn hseg hθ]; exact ⟨_, rfl⟩
      have hC_inv (h : N) : ∀ x ∈ C, h.1 x ∈ C := by
        rw [hC_eq]; rintro _ ⟨p, rfl⟩
        refine ⟨WithLp.toLp 2 (ρ' h p.fst, σ h p.snd), ?_⟩
        exact (hρσ h p.fst.1 p.snd).symm
      obtain ⟨_, hxC, hxmin⟩ := exists_mem_inter_minSet_of_isGeodesicallyConvex
        hC_ne hC_comp hC_conv (hsemi g.1 g.2) (hC_inv g) (hC_inv g⁻¹)
      rw [hC_eq] at hxC; obtain ⟨pm, rfl⟩ := hxC
      have hdist_sq (y : Y') : dist (mapC (WithLp.toLp 2 (y, 0)))
          (g.1 (mapC (WithLp.toLp 2 (y, 0)))) ^ 2 = dist y (ρ' g y) ^ 2 + ‖σ g 0‖ ^ 2 := by
        change dist (Φ (WithLp.toLp 2 (y.1, 0)) : X) (g.1 (Φ (WithLp.toLp 2 (y.1, 0)) : X)) ^ 2 = _
        rw [hρσ g, ← Subtype.dist_eq, Φ.dist_eq, withLpProd_dist_sq_eq, dist_zero_left,
          Subtype.dist_eq]; rfl
      have hdist_pm : dist (mapC pm) (g.1 (mapC pm)) ^ 2 =
          dist pm.fst (ρ' g pm.fst) ^ 2 + ‖σ g 0‖ ^ 2 := by
        change dist (Φ (WithLp.toLp 2 (pm.fst.1, pm.snd)) : X)
          (g.1 (Φ (WithLp.toLp 2 (pm.fst.1, pm.snd)) : X)) ^ 2 = _
        rw [hρσ g, ← Subtype.dist_eq, Φ.dist_eq, withLpProd_dist_sq_eq, Subtype.dist_eq]
        have hσpm : dist pm.snd (σ_fun g pm.snd) = ‖σ g 0‖ := by
          change dist pm.snd (σ g pm.snd) = ‖σ g 0‖
          rw [hσ_trans g pm.snd, dist_eq_norm, sub_add_cancel_left, norm_neg]
        rw [hσpm]; rfl
      have hmin_y : ∀ y : Y', dist pm.fst (ρ' g pm.fst) ≤ dist y (ρ' g y) := fun y ↦ by
        have h1 : dist (mapC pm) (g.1 (mapC pm)) ≤
            dist (mapC (WithLp.toLp 2 (y, 0))) (g.1 (mapC (WithLp.toLp 2 (y, 0)))) := by
          rw [mem_minSet_iff.1 hxmin]; exact translationLength_le_dist g.1 _
        have hsq_le : dist pm.fst (ρ' g pm.fst) ^ 2 ≤ dist y (ρ' g y) ^ 2 := by
          have := hdist_pm; have := hdist_sq y
          nlinarith [dist_nonneg (x := mapC pm) (y := g.1 (mapC pm)),
            dist_nonneg (x := mapC (WithLp.toLp 2 (y, 0)))
              (y := g.1 (mapC (WithLp.toLp 2 (y, 0))))]
        nlinarith [dist_nonneg (x := pm.fst) (y := ρ' g pm.fst),
          dist_nonneg (x := y) (y := ρ' g y)]
      exact isSemisimple_iff.2 ⟨pm.fst, mem_minSet_iff.2 (le_antisymm
        (translationLength_le_dist (ρ' g) pm.fst) (le_translationLength hmin_y)).symm⟩
    obtain ⟨B, hB_fin, hB_comm⟩ := ih hQ_uc hQ_prop hQ_semi
    let H : Subgroup N := B.comap ρ'.rangeRestrict
    have hH_fin : H.FiniteIndex := Subgroup.finiteIndex_iff.2 (by
      change (B.comap ρ'.rangeRestrict).index ≠ 0
      rw [B.index_comap_of_surjective ρ'.rangeRestrict_surjective]
      exact hB_fin.index_ne_zero)
    have hH_fg : Group.FG H := Subgroup.fg_of_index_ne_zero H
    let K : Subgroup H := (ρ'.ker ⊓ σ.ker).subgroupOf H
    have hK_norm : K.Normal := by
      refine ⟨fun k hk h ↦ ?_⟩
      change h.1 * k.1 * h.1⁻¹ ∈ ρ'.ker ⊓ σ.ker
      have hk1 : ρ' k.1 = 1 := hk.1
      have hk2 : σ k.1 = 1 := hk.2
      exact ⟨by simp [map_mul, map_inv, hk1], by simp [map_mul, map_inv, hk2]⟩
    have hK_fin : Finite K := by
      obtain ⟨y'⟩ := ‹Nonempty Y'›
      set x₀ : X := (Φ (WithLp.toLp 2 (y'.1, 0)) : X)
      let fK : K → X ≃ᵢ X := fun k₀ ↦ k₀.1.1.1
      have hsub : fK '' univ ⊆ {g : X ≃ᵢ X | g ∈ N ∧ dist x₀ (g x₀) ≤ 0} := by
        rintro _ ⟨k₀, -, rfl⟩
        refine ⟨k₀.1.1.2, ?_⟩
        have h1 : k₀.1.1.1 x₀ = x₀ := by
          change k₀.1.1.1 (Φ (WithLp.toLp 2 (y'.1, 0)) : X) = (Φ (WithLp.toLp 2 (y'.1, 0)) : X)
          rw [hρσ k₀.1.1]
          have hρk : ρ_fun k₀.1.1 y'.1 = y'.1 := by
            have := congrArg (fun f : Y' ≃ᵢ Y' ↦ (f y').1) k₀.2.1; exact this
          have hσk : σ_fun k₀.1.1 0 = 0 := by
            have := congrArg (fun f : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k) ↦ f 0)
              k₀.2.2
            exact this
          rw [hρk, hσk]
        rw [h1, dist_self]
      have hinj : Function.Injective fK :=
        Subtype.val_injective.comp (Subtype.val_injective.comp Subtype.val_injective)
      have hfin_img := (isMetricProperAction_iff.1 hprop x₀ 0).subset hsub
      exact Set.finite_univ_iff.1
        ((hfin_img.preimage hinj.injOn).subset (Set.subset_preimage_image fK univ))
    have hcomm_K (x y : H) : ⁅x, y⁆ ∈ K := by
      change ⁅x.1, y.1⁆ ∈ ρ'.ker ⊓ σ.ker
      refine ⟨?_, ?_⟩
      · change ρ' ⁅x.1, y.1⁆ = 1
        have h1 : ρ'.rangeRestrict x.1 * ρ'.rangeRestrict y.1 =
            ρ'.rangeRestrict y.1 * ρ'.rangeRestrict x.1 := hB_comm _ x.2 _ y.2
        have h2 := congrArg Subtype.val h1
        change ρ' x.1 * ρ' y.1 = ρ' y.1 * ρ' x.1 at h2
        rw [map_commutatorElement, commutatorElement_def, h2]; simp [mul_assoc]
      · change σ ⁅x.1, y.1⁆ = 1
        rw [map_commutatorElement, commutatorElement_def, hσ_comm x.1 y.1]; simp [mul_assoc]
    obtain ⟨A₁, hA₁_fin, hA₁_comm⟩ := isVirtuallyAbelian_of_fg_commutator_finite (K := K) hcomm_K
    let A : Subgroup N := A₁.map H.subtype
    have hA_fin : A.FiniteIndex := by
      rw [Subgroup.finiteIndex_iff, A₁.index_map_of_injective H.subtype_injective,
        Subgroup.range_subtype]
      exact mul_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := A₁))
        (Subgroup.FiniteIndex.index_ne_zero (H := H))
    refine ⟨A, hA_fin, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact congrArg Subtype.val (hA₁_comm a ha b hb)

/-- **Bridson–Haefliger Theorem II.7.8**: every finitely generated virtually nilpotent subgroup
$\Gamma \le \mathrm{Isom}(X)$ acting metrically properly and semisimply on a nonempty complete
$\mathrm{CAT}(0)$ space $X$ is virtually abelian (contains a finite-index abelian subgroup). -/
theorem isVirtuallyAbelian_of_isVirtuallyNilpotent_catZero {X : Type*} [MetricSpace X]
    [CompleteSpace X] [TauCeti.IsCATZeroSpace X] [Nonempty X] {Γ : Subgroup (X ≃ᵢ X)}
    (hfg : Γ.FG) (hvn : Group.IsVirtuallyNilpotent Γ) (hprop : IsMetricProperAction Γ)
    (hsemi : ∀ g ∈ Γ, IsSemisimple g) :
    ∃ A : Subgroup (X ≃ᵢ X), A ≤ Γ ∧ (A.subgroupOf Γ).FiniteIndex ∧
      ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
  obtain ⟨N₀, hN₀_nilp, hN₀_fin⟩ := hvn
  let N : Subgroup (X ≃ᵢ X) := N₀.map Γ.subtype
  have hN_le : N ≤ Γ := by rintro _ ⟨g, _, rfl⟩; exact g.2
  have : Group.FG Γ := (Group.fg_iff_subgroup_fg Γ).2 hfg
  have : Group.FG N₀ := Subgroup.fg_of_index_ne_zero N₀
  let eN : N₀ ≃* N :=
    { toFun := fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun x ↦ ⟨⟨x.1, hN_le x.2⟩, by
        obtain ⟨g, hg, hgx⟩ := x.2
        have : (⟨x.1, hN_le x.2⟩ : Γ) = g := Subtype.ext hgx.symm
        rwa [this]⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl }
  have : Group.FG N := Group.fg_of_surjective (f := eN.toMonoidHom) eN.surjective
  obtain ⟨c, hc⟩ := hN₀_nilp.nilpotent'
  have hcN : Subgroup.upperCentralSeries N c = ⊤ := by
    have hmap : ∀ n : ℕ, (Subgroup.upperCentralSeries N₀ n).map eN.toMonoidHom ≤
        Subgroup.upperCentralSeries N n := by
      intro n; induction n with
      | zero => simp [Subgroup.upperCentralSeries_zero]
      | succ n ih =>
        rintro _ ⟨x, hx, rfl⟩
        rw [Subgroup.mem_upperCentralSeries_succ_iff]; intro y
        obtain ⟨g, rfl⟩ := eN.surjective y
        change ⁅eN.toMonoidHom x, eN.toMonoidHom g⁆ ∈ Subgroup.upperCentralSeries N n
        rw [← map_commutatorElement]
        exact ih ⟨⁅x, g⁆, Subgroup.mem_upperCentralSeries_succ_iff.1 hx g, rfl⟩
    rw [eq_top_iff, ← Subgroup.map_top_of_surjective eN.toMonoidHom eN.surjective, ← hc]
    exact hmap c
  obtain ⟨AN, hAN_fin, hAN_comm⟩ := isVirtuallyAbelian_of_upperCentralSeries_eq_top c hcN
    (hprop.mono hN_le) (fun g hg ↦ hsemi g (hN_le hg))
  let A : Subgroup (X ≃ᵢ X) := AN.map N.subtype
  have hA_le : A ≤ Γ := fun _ ⟨n, _, hn⟩ ↦ hn ▸ hN_le n.2
  have hA_sub_fin : (A.subgroupOf Γ).FiniteIndex := by
    have hmap : (A.subgroupOf Γ) = (AN.map eN.symm.toMonoidHom).map N₀.subtype := by
      ext g; simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, A, eN]
      constructor
      · rintro ⟨n, hn, hng⟩
        have hgN : g.1 ∈ N := hng ▸ n.2
        have hgN₀ : g ∈ N₀ := by
          obtain ⟨g', hg', hgg'⟩ := hgN
          have : g = g' := Subtype.ext hgg'.symm
          rwa [this]
        refine ⟨⟨g, hgN₀⟩, ⟨n, hn, ?_⟩, rfl⟩
        exact Subtype.ext (Subtype.ext hng)
      · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩; exact ⟨n, hn, rfl⟩
    rw [hmap, Subgroup.finiteIndex_iff,
      (AN.map eN.symm.toMonoidHom).index_map_of_injective N₀.subtype_injective,
      Subgroup.range_subtype, Subgroup.index_map_of_bijective eN.symm.bijective]
    exact mul_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := AN))
      (Subgroup.FiniteIndex.index_ne_zero (H := N₀))
  refine ⟨A, hA_le, hA_sub_fin, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  exact congrArg Subtype.val (hAN_comm a ha b hb)

end NilpotentRigidity

/-! ### 2. Virtually Abelian Flat Rigidity -/

section FlatRigidity

/-- **Virtually Abelian Flat Rigidity**: if a discrete cocompact subgroup
$\Gamma \le \mathrm{Isom}(X)$ of a proper $\mathrm{CAT}(0)$ space $X$ with geodesic ray extension
contains a finite-index free abelian subgroup $A \cong \mathbb{Z}^n$, then $X$ is isometric to
`EuclideanSpace ℝ (Fin n)`. -/
theorem exists_isometryEquiv_euclideanSpace_of_virtuallyAbelian {X : Type*} [MetricSpace X]
    [ProperSpace X] [TauCeti.IsCATZeroSpace X] [Nonempty X] (hray : HasGeodesicRayExtension X)
    {Γ : Subgroup (X ≃ᵢ X)} (hprop : IsMetricProperAction Γ) (hco : IsCocompactAction Γ)
    {n : ℕ} {A : Subgroup (X ≃ᵢ X)} (hA : A ≤ Γ) [(A.subgroupOf Γ).FiniteIndex]
    (e : A ≃* Multiplicative (Fin n → ℤ)) :
    Nonempty (EuclideanSpace ℝ (Fin n) ≃ᵢ X) := by
  classical
  have hA_co : IsCocompactAction A := by
    obtain ⟨D, hD, hcov⟩ := isCocompactAction_iff.1 hco
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have : Finite (Γ ⧸ A.subgroupOf Γ) := Subgroup.finite_quotient_of_finiteIndex
    let : Fintype (Γ ⧸ A.subgroupOf Γ) := Fintype.ofFinite _
    let rep : (Γ ⧸ A.subgroupOf Γ) → Γ := Quotient.out
    let R : ℝ := ∑ q : Γ ⧸ A.subgroupOf Γ, dist ((rep q).1 x₀) x₀
    have hR_nonneg : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ dist_nonneg
    have hrep_le (q : Γ ⧸ A.subgroupOf Γ) : dist ((rep q).1 x₀) x₀ ≤ R :=
      Finset.single_le_sum (f := fun q ↦ dist ((rep q).1 x₀) x₀)
        (fun _ _ ↦ dist_nonneg) (Finset.mem_univ q)
    have hbase (y : X) : ∃ a ∈ A, dist (a x₀) y ≤ R + D := by
      obtain ⟨g, hg, hgy⟩ := hcov x₀ y
      let q : Γ ⧸ A.subgroupOf Γ := QuotientGroup.mk ⟨g⁻¹, Γ.inv_mem hg⟩
      have hrel : (rep q)⁻¹ * ⟨g⁻¹, Γ.inv_mem hg⟩ ∈ A.subgroupOf Γ := by
        rw [← QuotientGroup.eq]
        exact Quotient.out_eq q
      have ha : g * (rep q).1 ∈ A := by
        have hinv : ((rep q).1⁻¹ * g⁻¹)⁻¹ ∈ A := A.inv_mem hrel
        simpa [mul_assoc] using hinv
      refine ⟨g * (rep q).1, ha, ?_⟩
      have ht := dist_triangle (g ((rep q).1 x₀)) (g x₀) y
      rw [g.dist_eq] at ht
      exact ht.trans (add_le_add (hrep_le q) hgy)
    refine isCocompactAction_iff.2 ⟨2 * (R + D), by linarith, fun x y ↦ ?_⟩
    obtain ⟨a₁, ha₁, hx⟩ := hbase x
    obtain ⟨a₂, ha₂, hy⟩ := hbase y
    refine ⟨a₂ * a₁⁻¹, A.mul_mem ha₂ (A.inv_mem ha₁), ?_⟩
    have ht := dist_triangle (a₂ (a₁⁻¹ x)) (a₂ x₀) y
    rw [a₂.dist_eq, show dist (a₁⁻¹ x) x₀ = dist (a₁ x₀) x by
      rw [← a₁.dist_eq, dist_comm]; simp] at ht
    exact ht.trans (by linarith)
  have hA_semi : ∀ a ∈ A, IsSemisimple a := fun a ha ↦
    hco.isSemisimple_of_mem hprop (hA ha)
  obtain ⟨Y, -, ⟨y₀, hy₀⟩, -, hY_conv, Φ, w, -, hact⟩ :=
    flatTorus_splitting e (hprop.mono hA) hA_semi
  let F : EuclideanSpace ℝ (Fin n) → X := fun u ↦ (Φ (WithLp.toLp 2 (⟨y₀, hy₀⟩, u)) : X)
  have hF_iso : Isometry F := Isometry.of_dist_eq fun u₁ u₂ ↦ by
    rw [← Subtype.dist_eq, Φ.dist_eq]
    have hsq : dist (WithLp.toLp 2 ((⟨y₀, hy₀⟩ : Y), u₁))
        (WithLp.toLp 2 ((⟨y₀, hy₀⟩ : Y), u₂)) ^ 2 = dist u₁ u₂ ^ 2 := by
      rw [withLpProd_dist_sq_eq, dist_self, zero_pow two_ne_zero, zero_add]
    nlinarith [dist_nonneg (x := WithLp.toLp 2 ((⟨y₀, hy₀⟩ : Y), u₁))
      (y := WithLp.toLp 2 ((⟨y₀, hy₀⟩ : Y), u₂)), dist_nonneg (x := u₁) (y := u₂)]
  have hF_closed : IsClosed (range F) := hF_iso.isUniformInducing.isComplete_range.isClosed
  have hF_conv : IsGeodesicallyConvex (range F) := by
    have : TauCeti.IsCATZeroSpace Y :=
      PaperLib.Metric.IsCATZeroSpace.subtype_of_isGeodesicallyConvex hY_conv
    rw [isGeodesicallyConvex_iff]; rintro σ _ _ hσ ⟨u₁, rfl⟩ ⟨u₂, rfl⟩ θ hθ
    have hseg : TauCeti.IsGeodesicSegment (fun t ↦ F ((1 - t) • u₁ + t • u₂)) (F u₁) (F u₂) := by
      refine ⟨by simp, by simp, fun s hs t ht ↦ ?_⟩
      rw [hF_iso.dist_eq, hF_iso.dist_eq, dist_eq_norm, dist_eq_norm]
      have hsub : ((1 - s) • u₁ + s • u₂) - ((1 - t) • u₁ + t • u₂) = (t - s) • (u₁ - u₂) := by
        module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_sub_comm]
    rw [hσ.eqOn hseg hθ]; exact ⟨_, rfl⟩
  have hF_inv : ∀ a ∈ A, ∀ x ∈ range F, a x ∈ range F := by
    rintro a ha _ ⟨u, rfl⟩
    exact ⟨u + Multiplicative.toAdd (w ⟨a, ha⟩), (hact ⟨a, ha⟩ ⟨y₀, hy₀⟩ u).symm⟩
  have hF_univ : range F = univ :=
    eq_univ_of_isCocompactAction_of_isGeodesicallyConvex hray hA_co ⟨F 0, 0, rfl⟩
      hF_closed hF_conv hF_inv
  have hF_surj : Function.Surjective F := Set.range_eq_univ.1 hF_univ
  refine ⟨{ toFun := F
            invFun := Function.surjInv hF_surj
            left_inv := fun u ↦ hF_iso.injective (Function.surjInv_eq hF_surj (F u))
            right_inv := fun x ↦ Function.surjInv_eq hF_surj x
            isometry_toFun := hF_iso }⟩

end FlatRigidity

end Metric
