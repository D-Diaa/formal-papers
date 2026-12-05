module

public import PaperLib.Combinatorics.RibbonGraph.EdgeDeletion
public import PaperLib.Combinatorics.RibbonGraph.CleanMap.SimpleEmbedding
public import PaperLib.Combinatorics.RibbonGraph.Hypermap
public import Mathlib.Data.ZMod.Basic

/-!
# Planar 1-Cocycle Exactness, Medial Ribbon Graphs, and Heawood's Tait-Coloring Theorem

This module formalizes three connected results on finite ribbon graphs (`PaperLib.RibbonGraph`):
1. **Planar 1-cocycle exactness ($H^1(S^2) = 0$)**: every antisymmetric `1`-cocycle with zero
   face circulation on a planar ribbon graph is the coboundary of a vertex potential, unique up
   to an additive constant on each connected component.
2. **Medial ribbon graph (`M.medial`)**: the `4`-valent ribbon graph on `M.D × Bool` with canonical
   identifications `Vertex ≃ M.Edge`, `Edge ≃ M.D`, and `Face ≃ M.Face ⊕ M.Vertex`, preserving
   connectedness, Euler characteristic, genus, and planarity.
3. **Simple triangulation incidence and Heawood's theorem**: face/vertex incidence injectivity on
   simple triangulations, and the explicit `3`-to-`1` correspondence between Tait `3`-edge
   colorings (`taitColoringEquivHeawoodSpin`) and vertex-balanced `±1`-spins on faces, giving
   `taitCount = 3 * heawoodSpinCount`, witnessed on `triangleMap` and contrasted on `torusBouquet`.
-/

public section

open Equiv Equiv.Perm Finset

namespace PaperLib.RibbonGraph
open TauCeti

universe u

/-! ### 1. General Dart Helpers and Planar 1-Cocycle Exactness -/

section PlanarExactness

private theorem perm_apply_inv {α : Type*} (σ : Perm α) (x : α) : σ (σ⁻¹ x) = x :=
  σ.apply_symm_apply x

private theorem perm_inv_apply {α : Type*} (σ : Perm α) (x : α) : σ⁻¹ (σ x) = x :=
  σ.symm_apply_apply x

private theorem vertexOf_facePerm (M : RibbonGraph.{u}) (d : M.D) :
    M.vertexOf (M.facePerm d) = M.vertexOf (M.edgeRev d) := by
  rw [M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply]
  simpa using (M.vertexOf_rot (M.rot⁻¹ (M.edgeRev d))).symm

private theorem eq_of_monodromy_invariant {M : RibbonGraph.{u}} {β : Type*}
    (f : M.D → β) (hrot : ∀ d, f (M.rot d) = f d) (hrev : ∀ d, f (M.edgeRev d) = f d)
    (g : M.monodromyGroup) (d : M.D) : f ((g : Perm M.D) d) = f d := by
  let H : Subgroup (Perm M.D) :=
    { carrier := {τ | ∀ x, f (τ x) = f x}
      one_mem' := fun _ ↦ rfl, mul_mem' := fun h₁ h₂ x ↦ (h₁ _).trans (h₂ x)
      inv_mem' := fun {τ} h x ↦ (h (τ⁻¹ x)).symm.trans (by rw [perm_apply_inv]) }
  have hle : M.monodromyGroup ≤ H := by
    rw [M.monodromyGroup_def, Subgroup.closure_le]
    rintro τ (rfl | rfl) x
    · exact hrot x
    · exact hrev x
  exact hle g.2 d

private theorem faceOf_facePerm_inv (M : RibbonGraph.{u}) (d : M.D) :
    M.faceOf (M.facePerm⁻¹ d) = M.faceOf d := by
  have h := (M.faceOf_facePerm (M.facePerm⁻¹ d)).symm; rwa [perm_apply_inv] at h

private theorem lift_sameCycle {α β : Type*} (σ : Perm α) (f : α → β)
    (hf : ∀ x, f (σ x) = f x) {x y : α} (h : σ.SameCycle x y) : f x = f y := by
  obtain ⟨k, rfl⟩ := h
  induction k using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, hf]; exact ih
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm (-k : ℤ) (-1), zpow_add, zpow_neg_one, Perm.mul_apply]
    have hinv := hf (σ⁻¹ ((σ ^ (-k : ℤ)) x)); rw [perm_apply_inv] at hinv; exact ih.trans hinv

private theorem exists_nat_pow_eq_of_sameCycle {α : Type*} [Finite α] (σ : Perm α)
    {x y : α} (h : σ.SameCycle x y) : ∃ n : ℕ, (σ ^ n) x = y := by
  obtain ⟨n, -, hn⟩ := h.exists_pos_pow_eq_of_mem_periodicPts (σ.injective.mem_periodicPts x)
  exact ⟨n, by simpa [Perm.coe_pow] using hn⟩

private theorem sum_face_eq_sum_range {M : RibbonGraph.{u}} {B : Type*} [AddCommMonoid B]
    (g : M.D → B) (d₀ : M.D) :
    ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.faceOf d = M.faceOf d₀), g d =
      ∑ i ∈ Finset.range (M.faceDegree (M.faceOf d₀)), g ((M.facePerm ^ i) d₀) := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_bij (fun d hd ↦ (M.faceCycleEquiv d₀).symm ⟨d, (mem_filter.mp hd).2⟩)
    (fun _ _ ↦ mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val ((M.faceCycleEquiv d₀).symm.injective h))
    (fun i _ ↦ ⟨_, mem_filter.mpr ⟨mem_univ _, (M.faceCycleEquiv d₀ i).2⟩,
      (M.faceCycleEquiv d₀).symm_apply_apply i⟩)
    (fun d hd ↦ by
      have hv : (M.faceCycleEquiv d₀ ((M.faceCycleEquiv d₀).symm
          ⟨d, (mem_filter.mp hd).2⟩)).1 = d :=
        congrArg Subtype.val ((M.faceCycleEquiv d₀).apply_symm_apply _)
      rw [← M.faceCycleEquiv_apply_val d₀ ((M.faceCycleEquiv d₀).symm ⟨d, (mem_filter.mp hd).2⟩),
        hv])

private theorem sum_face_coboundary_eq_zero {M : RibbonGraph.{u}} {A : Type*} [AddCommGroup A]
    (Φ : M.Vertex → A) (f : M.Face) :
    ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.faceOf d = f),
      (Φ (M.vertexOf (M.edgeRev d)) - Φ (M.vertexOf d)) = 0 := by
  obtain ⟨d₀, rfl⟩ := M.faceOf_surjective f
  rw [sum_face_eq_sum_range (fun d ↦ Φ (M.vertexOf (M.edgeRev d)) - Φ (M.vertexOf d)) d₀]
  have hcongr :
      ∑ i ∈ Finset.range (M.faceDegree (M.faceOf d₀)),
        (Φ (M.vertexOf (M.edgeRev ((M.facePerm ^ i) d₀))) -
          Φ (M.vertexOf ((M.facePerm ^ i) d₀))) =
      ∑ i ∈ Finset.range (M.faceDegree (M.faceOf d₀)),
        (Φ (M.vertexOf ((M.facePerm ^ (i + 1)) d₀)) -
          Φ (M.vertexOf ((M.facePerm ^ i) d₀))) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ', Perm.mul_apply, vertexOf_facePerm]
  rw [hcongr, Finset.sum_range_sub (fun i ↦ Φ (M.vertexOf ((M.facePerm ^ i) d₀))),
    M.facePerm_pow_faceDegree d₀, pow_zero, Perm.one_apply, sub_self]

/-- Two vertex potentials on a connected ribbon graph with identical edge coboundaries differ by a
constant on differences of vertex values. -/
theorem IsConnected.potential_sub_eq_of_diff_eq {M : RibbonGraph.{u}} (hM : M.IsConnected)
    {A : Type*} [AddCommGroup A] {Φ₁ Φ₂ : M.Vertex → A}
    (hdiff : ∀ d : M.D,
      Φ₁ (M.vertexOf (M.edgeRev d)) - Φ₁ (M.vertexOf d) =
        Φ₂ (M.vertexOf (M.edgeRev d)) - Φ₂ (M.vertexOf d)) :
    ∀ u v : M.Vertex, Φ₁ u - Φ₁ v = Φ₂ u - Φ₂ v := by
  intro u v; obtain ⟨du, rfl⟩ := M.vertexOf_surjective u
  obtain ⟨dv, rfl⟩ := M.vertexOf_surjective v
  obtain ⟨g, hg⟩ := (M.isConnected_iff.mp hM).2.exists_smul_eq dv du
  have hinv := eq_of_monodromy_invariant (fun d ↦ Φ₁ (M.vertexOf d) - Φ₂ (M.vertexOf d))
    (fun d ↦ by rw [M.vertexOf_rot]) (fun d ↦ sub_eq_sub_iff_sub_eq_sub.mp (hdiff d)) g dv
  exact sub_eq_sub_iff_sub_eq_sub.mpr ((show (g : Perm M.D) dv = du from hg) ▸ hinv)

/-- Two vertex potentials on a connected ribbon graph with identical edge coboundaries differ by a
global additive constant. -/
theorem IsConnected.potential_sub_const_of_diff_eq {M : RibbonGraph.{u}} (hM : M.IsConnected)
    {A : Type*} [AddCommGroup A] {Φ₁ Φ₂ : M.Vertex → A}
    (hdiff : ∀ d : M.D,
      Φ₁ (M.vertexOf (M.edgeRev d)) - Φ₁ (M.vertexOf d) =
        Φ₂ (M.vertexOf (M.edgeRev d)) - Φ₂ (M.vertexOf d)) :
    ∃ c : A, ∀ v : M.Vertex, Φ₁ v = Φ₂ v + c := by
  obtain ⟨d₀⟩ := (M.isConnected_iff.mp hM).1
  refine ⟨Φ₁ (M.vertexOf d₀) - Φ₂ (M.vertexOf d₀), fun v ↦ ?_⟩
  have hsub := hM.potential_sub_eq_of_diff_eq hdiff v (M.vertexOf d₀)
  calc Φ₁ v = (Φ₁ v - Φ₁ (M.vertexOf d₀)) + Φ₁ (M.vertexOf d₀) := (sub_add_cancel _ _).symm
    _ = (Φ₂ v - Φ₂ (M.vertexOf d₀)) + Φ₁ (M.vertexOf d₀) := by rw [hsub]
    _ = Φ₂ v + (Φ₁ (M.vertexOf d₀) - Φ₂ (M.vertexOf d₀)) := by abel

/-- If two vertex potentials on a connected ribbon graph have identical edge coboundaries and agree
at a single vertex `v₀`, then they are equal. -/
theorem IsConnected.potential_eq_of_diff_eq_of_eq {M : RibbonGraph.{u}} (hM : M.IsConnected)
    {A : Type*} [AddCommGroup A] {Φ₁ Φ₂ : M.Vertex → A}
    (hdiff : ∀ d : M.D,
      Φ₁ (M.vertexOf (M.edgeRev d)) - Φ₁ (M.vertexOf d) =
        Φ₂ (M.vertexOf (M.edgeRev d)) - Φ₂ (M.vertexOf d))
    {v₀ : M.Vertex} (hv₀ : Φ₁ v₀ = Φ₂ v₀) : Φ₁ = Φ₂ := by
  funext v; have hsub := hM.potential_sub_eq_of_diff_eq hdiff v v₀
  rw [hv₀] at hsub; exact sub_left_inj.mp hsub

private theorem sameCycle_facePerm_swap_of_not_mem {M : RibbonGraph.{u}} {d₀ z : M.D}
    (hz1 : M.faceOf z ≠ M.faceOf d₀) (hz2 : M.faceOf z ≠ M.faceOf (M.edgeRev d₀)) (w : M.D) :
    (M.facePerm * Equiv.swap d₀ (M.edgeRev d₀)).SameCycle z w ↔ M.facePerm.SameCycle z w := by
  let φs := M.facePerm * Equiv.swap d₀ (M.edgeRev d₀)
  have hpow (n : ℕ) : (φs ^ n) z = (M.facePerm ^ n) z := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hfn : M.faceOf ((M.facePerm ^ n) z) = M.faceOf z :=
        (M.faceOf_eq_faceOf_iff.mpr ⟨(n : ℤ), by simp⟩).symm
      have hk1 : (M.facePerm ^ n) z ≠ d₀ := fun h ↦ hz1 (hfn ▸ congrArg M.faceOf h)
      have hk2 : (M.facePerm ^ n) z ≠ M.edgeRev d₀ := fun h ↦ hz2 (hfn ▸ congrArg M.faceOf h)
      rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
      change φs ((M.facePerm ^ n) z) = M.facePerm ((M.facePerm ^ n) z)
      simp only [φs, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hk1 hk2]
  refine ⟨fun hsc ↦ ?_, fun hsc ↦ ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_pow_eq_of_sameCycle φs hsc
    exact ⟨(n : ℤ), by simpa [hpow n] using hn⟩
  · obtain ⟨n, hn⟩ := exists_nat_pow_eq_of_sameCycle M.facePerm hsc
    exact ⟨(n : ℤ), by simpa [← hpow n] using hn⟩

private theorem sameCycle_facePerm_swap_of_mem {M : RibbonGraph.{u}} {d₀ : M.D}
    (hne : M.faceOf d₀ ≠ M.faceOf (M.edgeRev d₀)) {z w : M.D}
    (hz : M.faceOf z = M.faceOf d₀ ∨ M.faceOf z = M.faceOf (M.edgeRev d₀)) :
    (M.facePerm * Equiv.swap d₀ (M.edgeRev d₀)).SameCycle z w ↔
      M.faceOf w = M.faceOf d₀ ∨ M.faceOf w = M.faceOf (M.edgeRev d₀) := by
  let φs := M.facePerm * Equiv.swap d₀ (M.edgeRev d₀)
  have hinv (u : M.D) : (M.faceOf (φs u) = M.faceOf d₀ ∨
      M.faceOf (φs u) = M.faceOf (M.edgeRev d₀)) ↔
      (M.faceOf u = M.faceOf d₀ ∨ M.faceOf u = M.faceOf (M.edgeRev d₀)) := by
    by_cases hu1 : u = d₀
    · subst hu1; simp [φs, Perm.mul_apply]
    · by_cases hu2 : u = M.edgeRev d₀
      · subst hu2; simp [φs, Perm.mul_apply]
      · simp [φs, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hu1 hu2]
  have hreach (a b : M.D) (hsc : M.facePerm.SameCycle b a)
      (ha : ∀ u, M.faceOf u = M.faceOf a → u ≠ a → φs u = M.facePerm u) : φs.SameCycle b a := by
    classical
    obtain ⟨n, hn⟩ := exists_nat_pow_eq_of_sameCycle M.facePerm hsc
    have hex : ∃ n : ℕ, (M.facePerm ^ n) b = a := ⟨n, hn⟩
    let m := Nat.find hex
    have hpow : ∀ j ≤ m, (φs ^ j) b = (M.facePerm ^ j) b := fun j hj ↦ by
      induction j with
      | zero => simp
      | succ j ih =>
        have hlt : j < m := Nat.lt_of_succ_le hj
        have hfj : M.faceOf ((M.facePerm ^ j) b) = M.faceOf a :=
          (M.faceOf_eq_faceOf_iff.mpr ⟨(j : ℤ), rfl⟩).symm.trans (M.faceOf_eq_faceOf_iff.mpr hsc)
        rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, ih hlt.le]
        exact ha _ hfj (Nat.find_min hex hlt)
    exact ⟨(m : ℤ), by rw [zpow_natCast, hpow m le_rfl]; exact Nat.find_spec hex⟩
  have hto_d0 (u : M.D) (hu : M.faceOf u = M.faceOf d₀ ∨ M.faceOf u = M.faceOf (M.edgeRev d₀)) :
      φs.SameCycle u d₀ := by
    have hf1 (x : M.D) (hx : M.faceOf x = M.faceOf d₀) : φs.SameCycle x d₀ :=
      hreach d₀ x (M.faceOf_eq_faceOf_iff.mp hx) fun y hy hyne ↦ by
        have hy2 : y ≠ M.edgeRev d₀ := fun h ↦ hne (hy.symm.trans (congrArg M.faceOf h))
        simp [φs, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hyne hy2]
    rcases hu with hu | hu
    · exact hf1 u hu
    · have h2 : φs.SameCycle u (M.edgeRev d₀) :=
        hreach (M.edgeRev d₀) u (M.faceOf_eq_faceOf_iff.mp hu) fun y hy hyne ↦ by
          have hy1 : y ≠ d₀ := fun h ↦ hne ((congrArg M.faceOf h).symm.trans hy)
          simp [φs, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hy1 hyne]
      have h3 : φs.SameCycle (M.edgeRev d₀) (M.facePerm d₀) := ⟨1, by simp [φs, Perm.mul_apply]⟩
      exact h2.trans (h3.trans (hf1 _ (M.faceOf_facePerm d₀)))
  exact ⟨fun hsc ↦ (lift_sameCycle φs
      (fun u ↦ M.faceOf u = M.faceOf d₀ ∨ M.faceOf u = M.faceOf (M.edgeRev d₀))
      (fun u ↦ propext (hinv u)) hsc).to_iff.mp hz,
    fun hw ↦ (hto_d0 z hz).trans (hto_d0 w hw).symm⟩

private theorem face_sum_deleteEdge_eq_zero {M : RibbonGraph.{u}} {d₀ : M.D}
    (hne : M.faceOf d₀ ≠ M.faceOf (M.edgeRev d₀)) {A : Type*} [AddCommGroup A] {η : M.D → A}
    (hanti : ∀ d : M.D, η (M.edgeRev d) = -η d)
    (hface : ∀ f : M.Face, ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.faceOf d = f), η d = 0)
    (f' : (M.deleteEdge d₀).Face) :
    ∑ x ∈ Finset.univ.filter (fun x : (M.deleteEdge d₀).D ↦ (M.deleteEdge d₀).faceOf x = f'),
      η x.1 = 0 := by
  classical
  let φs := M.facePerm * Equiv.swap d₀ (M.edgeRev d₀)
  obtain ⟨x₀, rfl⟩ := (M.deleteEdge d₀).faceOf_surjective f'
  have hmem (x : (M.deleteEdge d₀).D) :
      (M.deleteEdge d₀).faceOf x = (M.deleteEdge d₀).faceOf x₀ ↔ φs.SameCycle x₀.1 x.1 := by
    rw [eq_comm, (M.deleteEdge d₀).faceOf_eq_faceOf_iff, M.facePerm_deleteEdge d₀]
    exact sameCycle_skipPerm_iff φs d₀ (M.edgeRev d₀) x₀ x
  by_cases h12 : M.faceOf x₀.1 = M.faceOf d₀ ∨ M.faceOf x₀.1 = M.faceOf (M.edgeRev d₀)
  · have hfilt : Finset.univ.filter (fun x : (M.deleteEdge d₀).D ↦
          (M.deleteEdge d₀).faceOf x = (M.deleteEdge d₀).faceOf x₀) =
        Finset.univ.filter (fun x : (M.deleteEdge d₀).D ↦ M.faceOf x.1 = M.faceOf d₀) ∪
          Finset.univ.filter (fun x : (M.deleteEdge d₀).D ↦
            M.faceOf x.1 = M.faceOf (M.edgeRev d₀)) := by
      ext x; simp only [mem_filter, mem_union, mem_univ, true_and, hmem x]
      exact sameCycle_facePerm_swap_of_mem hne h12
    have hdisj : Disjoint
        (Finset.univ.filter (fun x : (M.deleteEdge d₀).D ↦ M.faceOf x.1 = M.faceOf d₀))
        (Finset.univ.filter (fun x : (M.deleteEdge d₀).D ↦
          M.faceOf x.1 = M.faceOf (M.edgeRev d₀))) :=
      Finset.disjoint_filter.mpr fun x _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
    have hsub (e : M.D) (he : e = d₀ ∨ e = M.edgeRev d₀) :
        ∑ x ∈ Finset.univ.filter (fun x : (M.deleteEdge d₀).D ↦ M.faceOf x.1 = M.faceOf e),
          η x.1 =
        (∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.faceOf d = M.faceOf e), η d) - η e := by
      refine Eq.trans ?_ (Finset.sum_erase_eq_sub (mem_filter.mpr ⟨mem_univ _, rfl⟩))
      refine Finset.sum_bij (fun x _ ↦ x.1)
        (fun x hx ↦ mem_erase.mpr ⟨by rcases he with rfl | rfl <;> simp [x.2.1, x.2.2],
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun d hd ↦ ?_) (fun _ _ ↦ rfl)
      obtain ⟨hd1, hd2⟩ := mem_erase.mp hd
      have hd2' : M.faceOf d = M.faceOf e := (mem_filter.mp hd2).2
      refine ⟨⟨d, ?_⟩, mem_filter.mpr ⟨mem_univ _, hd2'⟩, rfl⟩
      rcases he with rfl | rfl
      · exact ⟨hd1, fun h ↦ hne (hd2'.symm.trans (congrArg M.faceOf h))⟩
      · exact ⟨fun h ↦ hne ((congrArg M.faceOf h).symm.trans hd2'), hd1⟩
    rw [hfilt, Finset.sum_union hdisj, hsub d₀ (.inl rfl), hsub (M.edgeRev d₀) (.inr rfl),
      hface (M.faceOf d₀), hface (M.faceOf (M.edgeRev d₀)), hanti d₀]; abel
  · push Not at h12
    rw [← hface (M.faceOf x₀.1)]
    refine Finset.sum_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun d hd ↦ ?_) (fun _ _ ↦ rfl)
    · have hsc := (hmem x).mp (mem_filter.mp hx).2
      rw [sameCycle_facePerm_swap_of_not_mem h12.1 h12.2 x.1, ← M.faceOf_eq_faceOf_iff] at hsc
      exact mem_filter.mpr ⟨mem_univ _, hsc.symm⟩
    · have hdf : M.faceOf d = M.faceOf x₀.1 := (mem_filter.mp hd).2
      have hd1 : d ≠ d₀ := fun h ↦ h12.1 (hdf ▸ congrArg M.faceOf h)
      have hd2 : d ≠ M.edgeRev d₀ := fun h ↦ h12.2 (hdf ▸ congrArg M.faceOf h)
      exact ⟨⟨d, hd1, hd2⟩, mem_filter.mpr ⟨mem_univ _, (hmem ⟨d, hd1, hd2⟩).mpr
        ((sameCycle_facePerm_swap_of_not_mem h12.1 h12.2 d).mpr
          (M.faceOf_eq_faceOf_iff.mp hdf.symm))⟩, rfl⟩

private noncomputable def deleteEdgeVertexEquiv {M : RibbonGraph.{u}} (hconn : M.IsConnected)
    {d₀ : M.D} (hE : 2 ≤ M.edgeCount) (hne : M.faceOf d₀ ≠ M.faceOf (M.edgeRev d₀)) :
    (M.deleteEdge d₀).Vertex ≃ M.Vertex := by
  let f : (M.deleteEdge d₀).Vertex → M.Vertex := Quotient.lift (fun x ↦ M.vertexOf x.1)
    fun x y hxy ↦ M.vertexOf_eq_vertexOf_iff.mpr
      ((sameCycle_skipPerm_iff M.rot d₀ (M.edgeRev d₀) x y).mp hxy)
  have hinj : Function.Injective f := fun v₁ v₂ h ↦ by
    obtain ⟨x, rfl⟩ := (M.deleteEdge d₀).vertexOf_surjective v₁
    obtain ⟨y, rfl⟩ := (M.deleteEdge d₀).vertexOf_surjective v₂
    exact (M.deleteEdge d₀).vertexOf_eq_vertexOf_iff.mpr
      ((sameCycle_skipPerm_iff M.rot d₀ (M.edgeRev d₀) x y).mpr (M.vertexOf_eq_vertexOf_iff.mp h))
  have hcard : Fintype.card (M.deleteEdge d₀).Vertex = Fintype.card M.Vertex := by
    have hV := M.vertexCount_deleteEdge_add_dropped d₀
    rw [hconn.droppedCycles_eq_zero_of_faceOf_ne hE hne] at hV
    rw [← (M.deleteEdge d₀).vertexCount_def, ← M.vertexCount_def]; omega
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

private theorem exists_potential_of_sum_face_eq_zero_aux :
    ∀ (n : ℕ) (M : RibbonGraph.{u}), M.edgeCount = n → M.IsPlanar →
      ∀ {A : Type*} [AddCommGroup A] {η : M.D → A},
        (∀ d : M.D, η (M.edgeRev d) = -η d) →
        (∀ f : M.Face, ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.faceOf d = f), η d = 0) →
        ∃ Φ : M.Vertex → A,
          ∀ d : M.D, η d = Φ (M.vertexOf (M.edgeRev d)) - Φ (M.vertexOf d) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro M hnE hM A _ η hanti hface
    have hconn : M.IsConnected := (M.isPlanar_iff.mp hM).1
    have hχ2 : M.eulerChar = 2 := (M.isPlanar_iff_eulerChar_eq_two.mp hM).2
    obtain ⟨d_any⟩ := (M.isConnected_iff.mp hconn).1
    have hEpos : 1 ≤ M.edgeCount := by
      have h1 := M.two_mul_edgeCount
      have hpos : 0 < Fintype.card M.D := Fintype.card_pos_iff.mpr ⟨d_any⟩; omega
    rcases Nat.eq_or_lt_of_le hEpos with hE1 | hE2
    · have hcard2 : Fintype.card M.D = 2 := by have := M.two_mul_edgeCount; omega
      have hpair (d : M.D) : d = d_any ∨ d = M.edgeRev d_any := by
        by_contra hnot; push Not at hnot
        have hsub := Finset.card_le_univ ({d_any, M.edgeRev d_any, d} : Finset M.D)
        rw [Finset.card_insert_of_notMem (by simp [(M.edgeRev_ne d_any).symm, hnot.1.symm]),
          Finset.card_pair (fun h ↦ hnot.2 h.symm)] at hsub; omega
      by_cases hrot : M.rot d_any = d_any
      · have hrot_rev : M.rot (M.edgeRev d_any) = M.edgeRev d_any :=
          (hpair (M.rot (M.edgeRev d_any))).resolve_left fun h ↦
            M.edgeRev_ne d_any (M.rot.injective (h.trans hrot.symm))
        have hvne : M.vertexOf (M.edgeRev d_any) ≠ M.vertexOf d_any := fun h ↦
          M.edgeRev_ne d_any ((M.vertexOf_eq_vertexOf_iff.mp h).eq_of_left hrot_rev)
        classical
        refine ⟨fun v ↦ if v = M.vertexOf d_any then 0 else η d_any, fun d ↦ ?_⟩
        rcases hpair d with hd | hd <;> simp [hd, hvne, M.edgeRev_apply_apply, hanti d_any]
      · have hfp_fix : M.facePerm d_any = d_any := by
          have hrot_val : M.rot d_any = M.edgeRev d_any := (hpair (M.rot d_any)).resolve_left hrot
          rw [M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, ← hrot_val, perm_inv_apply]
        have hfilt : Finset.univ.filter (fun d : M.D ↦ M.faceOf d = M.faceOf d_any) = {d_any} := by
          ext d; simp only [mem_filter, mem_univ, true_and, mem_singleton, M.faceOf_eq_faceOf_iff]
          exact ⟨fun h ↦ h.eq_of_right hfp_fix, fun h ↦ h ▸ SameCycle.refl _ _⟩
        have hη0 : η d_any = 0 := by simpa [hfilt] using hface (M.faceOf d_any)
        refine ⟨fun _ ↦ 0, fun d ↦ ?_⟩
        rcases hpair d with hd | hd <;> simp [hd, hanti d_any, hη0]
    · by_cases hex : ∃ d₀ : M.D, M.faceOf d₀ ≠ M.faceOf (M.edgeRev d₀)
      · obtain ⟨d₀, hne⟩ := hex
        have hM' : (M.deleteEdge d₀).IsPlanar :=
          (hconn.isPlanar_deleteEdge_iff_of_faceOf_ne hE2 hne).mpr hM
        have hEd' : (M.deleteEdge d₀).edgeCount < n := by
          have := M.edgeCount_deleteEdge_add_one d₀; omega
        obtain ⟨Φ', hΦ'⟩ := ih (M.deleteEdge d₀).edgeCount hEd' (M.deleteEdge d₀) rfl hM'
          (η := fun x ↦ η x.1) (fun x ↦ hanti x.1) (face_sum_deleteEdge_eq_zero hne hanti hface)
        let eV := deleteEdgeVertexEquiv hconn hE2 hne
        let Φ : M.Vertex → A := fun v ↦ Φ' (eV.symm v)
        have hother (d : M.D) (hd1 : d ≠ d₀) (hd2 : d ≠ M.edgeRev d₀) :
            η d = Φ (M.vertexOf (M.edgeRev d)) - Φ (M.vertexOf d) := by
          let x : (M.deleteEdge d₀).D := ⟨d, hd1, hd2⟩
          have hx1 : eV ((M.deleteEdge d₀).vertexOf x) = M.vertexOf d := rfl
          have hx2 : eV ((M.deleteEdge d₀).vertexOf ((M.deleteEdge d₀).edgeRev x)) =
              M.vertexOf (M.edgeRev d) := rfl
          dsimp only [Φ]; rw [← hx1, ← hx2, eV.symm_apply_apply, eV.symm_apply_apply]; exact hΦ' x
        have hd0_eq : η d₀ = Φ (M.vertexOf (M.edgeRev d₀)) - Φ (M.vertexOf d₀) := by
          let k := M.faceDegree (M.faceOf d₀); have hkpos : 1 ≤ k := M.faceDegree_pos (M.faceOf d₀)
          have h0 : η d₀ + ∑ i ∈ Finset.Ico 1 k, η ((M.facePerm ^ i) d₀) = 0 := by
            have hs := (sum_face_eq_sum_range η d₀).symm.trans (hface (M.faceOf d₀))
            rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hkpos] at hs; simpa using hs
          have htele : ∑ i ∈ Finset.Ico 1 k, η ((M.facePerm ^ i) d₀) =
              Φ (M.vertexOf d₀) - Φ (M.vertexOf (M.edgeRev d₀)) := by
            have hcongr : ∑ i ∈ Finset.Ico 1 k, η ((M.facePerm ^ i) d₀) =
                ∑ i ∈ Finset.Ico 1 k, (Φ (M.vertexOf ((M.facePerm ^ (i + 1)) d₀)) -
                  Φ (M.vertexOf ((M.facePerm ^ i) d₀))) := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [Finset.mem_Ico] at hi
              have hi1 : (M.facePerm ^ i) d₀ ≠ d₀ := fun heq ↦ by
                have h0i : i = 0 := Function.iterate_injOn_Iio_minimalPeriod
                  (by rw [← M.faceDegree_faceOf_eq_minimalPeriod d₀]; exact hi.2)
                  (by rw [← M.faceDegree_faceOf_eq_minimalPeriod d₀]; exact hkpos)
                  (by simpa [Perm.coe_pow] using heq)
                omega
              have hi2 : (M.facePerm ^ i) d₀ ≠ M.edgeRev d₀ := fun heq ↦
                hne ((M.faceOf_eq_faceOf_iff.mpr
                  (SameCycle.symm ⟨(i : ℤ), by simp⟩)).symm.trans (congrArg M.faceOf heq))
              rw [hother _ hi1 hi2, pow_succ', Perm.mul_apply, vertexOf_facePerm]
            rw [hcongr, Finset.sum_Ico_sub (fun i ↦ Φ (M.vertexOf ((M.facePerm ^ i) d₀))) hkpos,
              pow_one, M.facePerm_pow_faceDegree d₀, vertexOf_facePerm]
          rw [htele] at h0; exact eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left h0 |>.symm ▸ by abel)
        refine ⟨Φ, fun d ↦ ?_⟩
        by_cases hd1 : d = d₀
        · subst hd1; exact hd0_eq
        · by_cases hd2 : d = M.edgeRev d₀
          · subst hd2; rw [hanti d₀, hd0_eq, M.edgeRev_apply_apply]; abel
          · exact hother d hd1 hd2
      · push Not at hex
        have hface_const (d₁ d₂ : M.D) : M.faceOf d₁ = M.faceOf d₂ := by
          have hrot_eq : M.rot = M.edgeRev * M.facePerm⁻¹ := by
            rw [M.facePerm_eq_rot_inv_mul_edgeRev, mul_inv_rev, inv_inv, M.edgeRev_inv,
              ← mul_assoc, M.edgeRev_mul_self, one_mul]
          obtain ⟨g, hg⟩ := (M.isConnected_iff.mp hconn).2.exists_smul_eq d₁ d₂
          exact ((show (g : Perm M.D) d₁ = d₂ from hg) ▸ eq_of_monodromy_invariant M.faceOf
            (fun d ↦ by rw [hrot_eq, Perm.mul_apply, ← hex (M.facePerm⁻¹ d), faceOf_facePerm_inv])
            (fun d ↦ (hex d).symm) g d₁).symm
        have hsubF : Subsingleton M.Face := ⟨fun f₁ f₂ ↦ by
          obtain ⟨d₁, rfl⟩ := M.faceOf_surjective f₁; obtain ⟨d₂, rfl⟩ := M.faceOf_surjective f₂
          exact hface_const d₁ d₂⟩
        have hF1 : M.faceCount = 1 := by
          rw [M.faceCount_def, ← Nat.card_eq_fintype_card, Nat.card_eq_one_iff_unique]
          exact ⟨hsubF, ⟨M.faceOf d_any⟩⟩
        have hVeq : M.vertexCount = M.edgeCount + 1 := by rw [M.eulerChar_def, hF1] at hχ2; omega
        have hex_leaf : ∃ d₀ : M.D, M.rot d₀ = d₀ := by
          by_contra hno_leaf; push Not at hno_leaf
          have hsum_ge : 2 * M.vertexCount ≤ ∑ v : M.Vertex, M.vertexDegree v := by
            have hdeg2 (v : M.Vertex) : 2 ≤ M.vertexDegree v := by
              obtain ⟨d, rfl⟩ := M.vertexOf_surjective v
              have hpos := M.vertexDegree_pos (M.vertexOf d)
              have hne1 : M.vertexDegree (M.vertexOf d) ≠ 1 := fun h1 ↦ by
                rw [M.vertexDegree_vertexOf_eq_minimalPeriod,
                  Function.minimalPeriod_eq_one_iff_isFixedPt] at h1; exact hno_leaf d h1
              omega
            calc 2 * M.vertexCount = ∑ _v : M.Vertex, 2 := by
                  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
                    ← M.vertexCount_def, mul_comm]
              _ ≤ ∑ v : M.Vertex, M.vertexDegree v := Finset.sum_le_sum fun v _ ↦ hdeg2 v
          rw [M.sum_vertexDegree_eq_two_mul_edgeCount] at hsum_ge; omega
        obtain ⟨d₀, hd₀⟩ := hex_leaf
        have hM' : (M.deleteEdge d₀).IsPlanar := hM.isPlanar_deleteEdge_of_rot_eq hE2 hd₀
        have hM'χ : (M.deleteEdge d₀).eulerChar = 2 :=
          ((M.deleteEdge d₀).isPlanar_iff_eulerChar_eq_two.mp hM').2
        have hdrop_eq : droppedCycles M.rot d₀ (M.edgeRev d₀) = 1 := by
          have hstep := M.eulerChar_deleteEdge_add_of_faceOf_eq (hex d₀)
          rw [hM'χ, hχ2] at hstep; omega
        have hF1' : (M.deleteEdge d₀).faceCount = 1 := by
          have hV := M.vertexCount_deleteEdge_add_dropped d₀
          have hE := M.edgeCount_deleteEdge_add_one d₀
          rw [hdrop_eq] at hV; rw [(M.deleteEdge d₀).eulerChar_def] at hM'χ; omega
        have hsubF' : Subsingleton (M.deleteEdge d₀).Face :=
          Fintype.card_le_one_iff_subsingleton.mp (by rw [← (M.deleteEdge d₀).faceCount_def, hF1'])
        have hface' (f' : (M.deleteEdge d₀).Face) :
            ∑ x ∈ Finset.univ.filter (fun x : (M.deleteEdge d₀).D ↦
              (M.deleteEdge d₀).faceOf x = f'), η x.1 = 0 := by
          have hfilt' : Finset.univ.filter (fun x : (M.deleteEdge d₀).D ↦
              (M.deleteEdge d₀).faceOf x = f') = Finset.univ := by
            ext x; simp [Subsingleton.elim ((M.deleteEdge d₀).faceOf x) f']
          have hfilt : Finset.univ.filter (fun d : M.D ↦ M.faceOf d = M.faceOf d₀) =
              Finset.univ := by ext d; simp [Subsingleton.elim (M.faceOf d) (M.faceOf d₀)]
          have hsum_all : ∑ d : M.D, η d = 0 := by simpa [hfilt] using hface (M.faceOf d₀)
          have hsdiff := Finset.sum_sdiff
            (Finset.subset_univ ({d₀, M.edgeRev d₀} : Finset M.D)) (f := η)
          rw [Finset.sum_pair (M.edgeRev_ne d₀).symm, hanti d₀, add_neg_cancel, hsum_all,
            add_zero] at hsdiff
          have hbi : ∑ x : (M.deleteEdge d₀).D, η x.1 =
              ∑ d ∈ Finset.univ \ ({d₀, M.edgeRev d₀} : Finset M.D), η d :=
            Finset.sum_bij (fun x _ ↦ x.1)
              (fun x _ ↦ mem_sdiff.mpr ⟨mem_univ _, by simp [x.2.1, x.2.2]⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun d hd ↦ ⟨⟨d, by simpa using (mem_sdiff.mp hd).2⟩, mem_univ _, rfl⟩)
              (fun _ _ ↦ rfl)
          rw [hfilt', hbi, hsdiff]
        have hEd' : (M.deleteEdge d₀).edgeCount < n := by
          have := M.edgeCount_deleteEdge_add_one d₀; omega
        obtain ⟨Φ', hΦ'⟩ := ih (M.deleteEdge d₀).edgeCount hEd' (M.deleteEdge d₀) rfl hM'
          (η := fun x ↦ η x.1) (fun x ↦ hanti x.1) hface'
        classical
        let Φ₀ : M.Vertex → A := fun v ↦
          if h : ∃ x : (M.deleteEdge d₀).D, M.vertexOf x.1 = v then
            Φ' ((M.deleteEdge d₀).vertexOf h.choose)
          else 0
        have hΦ₀_eq (x : (M.deleteEdge d₀).D) :
            Φ₀ (M.vertexOf x.1) = Φ' ((M.deleteEdge d₀).vertexOf x) := by
          have hx : ∃ y : (M.deleteEdge d₀).D, M.vertexOf y.1 = M.vertexOf x.1 := ⟨x, rfl⟩
          dsimp only [Φ₀]; split_ifs
          exact congrArg Φ' ((M.deleteEdge d₀).vertexOf_eq_vertexOf_iff.mpr
            ((sameCycle_skipPerm_iff M.rot d₀ (M.edgeRev d₀) hx.choose x).mpr
              (M.vertexOf_eq_vertexOf_iff.mp hx.choose_spec)))
        let Φ : M.Vertex → A := fun v ↦
          if v = M.vertexOf d₀ then Φ₀ (M.vertexOf (M.edgeRev d₀)) - η d₀ else Φ₀ v
        have hv_ne (x : (M.deleteEdge d₀).D) : M.vertexOf x.1 ≠ M.vertexOf d₀ := fun h ↦
          x.2.1 ((M.vertexOf_eq_vertexOf_iff.mp h).eq_of_right hd₀)
        have hrev_ne : M.vertexOf (M.edgeRev d₀) ≠ M.vertexOf d₀ := fun h ↦
          M.edgeRev_ne d₀ ((M.vertexOf_eq_vertexOf_iff.mp h).eq_of_right hd₀)
        have hΦ_self : Φ (M.vertexOf d₀) = Φ₀ (M.vertexOf (M.edgeRev d₀)) - η d₀ := by
          simp only [Φ, ↓reduceIte]
        have hΦ_rev : Φ (M.vertexOf (M.edgeRev d₀)) = Φ₀ (M.vertexOf (M.edgeRev d₀)) := by
          simp only [Φ, hrev_ne, ↓reduceIte]
        have hΦ_x (y : (M.deleteEdge d₀).D) :
            Φ (M.vertexOf y.1) = Φ' ((M.deleteEdge d₀).vertexOf y) := by
          simp only [Φ, hv_ne y, ↓reduceIte, hΦ₀_eq y]
        refine ⟨Φ, fun d ↦ ?_⟩
        by_cases hd1 : d = d₀
        · subst hd1; rw [hΦ_rev, hΦ_self]; abel
        · by_cases hd2 : d = M.edgeRev d₀
          · subst hd2; rw [M.edgeRev_apply_apply, hΦ_self, hΦ_rev, hanti d₀]; abel
          · let x : (M.deleteEdge d₀).D := ⟨d, hd1, hd2⟩
            rw [← M.deleteEdge_edgeRev_apply d₀ x, hΦ_x ((M.deleteEdge d₀).edgeRev x), hΦ_x x]
            exact hΦ' x

/-- **Planar 1-cocycle exactness ($H^1(S^2) = 0$).** Every antisymmetric `1`-cocycle `η : M.D → A`
on a planar ribbon graph whose sum around every face vanishes is the coboundary of a vertex
potential `Φ : M.Vertex → A`. -/
theorem IsPlanar.exists_potential_of_sum_face_eq_zero {M : RibbonGraph.{u}} (hM : M.IsPlanar)
    {A : Type*} [AddCommGroup A] {η : M.D → A}
    (hanti : ∀ d : M.D, η (M.edgeRev d) = -η d)
    (hface : ∀ f : M.Face, ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.faceOf d = f), η d = 0) :
    ∃ Φ : M.Vertex → A, ∀ d : M.D, η d = Φ (M.vertexOf (M.edgeRev d)) - Φ (M.vertexOf d) :=
  exists_potential_of_sum_face_eq_zero_aux M.edgeCount M rfl hM hanti hface

end PlanarExactness

/-! ### 2. The Medial Ribbon Graph -/

section Medial

variable (M : RibbonGraph.{u})

/-- The **medial ribbon graph** `M.medial` on `M.D × Bool` (`Vertex ≃ M.Edge`, `Edge ≃ M.D`,
`Face ≃ M.Face ⊕ M.Vertex`). -/
@[expose] def medial : RibbonGraph.{u} where
  D := M.D × Bool
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot :=
    { toFun := fun p ↦
        if p.2 then (M.facePerm⁻¹ (M.edgeRev p.1), false) else (M.facePerm p.1, true)
      invFun := fun p ↦
        if p.2 then (M.facePerm⁻¹ p.1, false) else (M.edgeRev (M.facePerm p.1), true)
      left_inv := fun ⟨d, b⟩ ↦ by cases b <;> simp
      right_inv := fun ⟨d, b⟩ ↦ by cases b <;> simp }
  edgeRev :=
    { toFun := fun p ↦ (p.1, !p.2), invFun := fun p ↦ (p.1, !p.2)
      left_inv := fun ⟨d, b⟩ ↦ by simp, right_inv := fun ⟨d, b⟩ ↦ by simp }
  isPerfectMatching_edgeRev := by
    rw [isPerfectMatching_iff]
    refine ⟨fun ⟨d, b⟩ ↦ by simp, fun ⟨d, b⟩ h ↦ ?_⟩
    dsimp at h; cases b <;> cases h

/-- Action of `M.medial.edgeRev` on `(d, b)`. -/
@[simp, grind =]
theorem medial_edgeRev (d : M.D) (b : Bool) : M.medial.edgeRev (d, b) = (d, !b) := (rfl)

/-- Action of `M.medial.rot` on `(d, true)`. -/
@[simp, grind =]
theorem medial_rot_true (d : M.D) :
    M.medial.rot (d, true) = (M.facePerm⁻¹ (M.edgeRev d), false) := (rfl)

/-- Action of `M.medial.rot` on `(d, false)`. -/
@[simp, grind =]
theorem medial_rot_false (d : M.D) : M.medial.rot (d, false) = (M.facePerm d, true) := (rfl)

/-- Action of `M.medial.rot⁻¹` on `(d, true)`. -/
@[simp]
theorem medial_rot_inv_true (d : M.D) : M.medial.rot⁻¹ (d, true) = (M.facePerm⁻¹ d, false) := (rfl)

/-- Action of `M.medial.rot⁻¹` on `(d, false)`. -/
@[simp]
theorem medial_rot_inv_false (d : M.D) :
    M.medial.rot⁻¹ (d, false) = (M.edgeRev (M.facePerm d), true) := (rfl)

/-- Action of `M.medial.facePerm` on `(d, true)`. -/
@[simp, grind =]
theorem medial_facePerm_true (d : M.D) :
    M.medial.facePerm (d, true) = (M.edgeRev (M.facePerm d), true) :=
  (DFunLike.congr_fun M.medial.facePerm_eq_rot_inv_mul_edgeRev (d, true)).trans rfl

/-- Action of `M.medial.facePerm` on `(d, false)`. -/
@[simp, grind =]
theorem medial_facePerm_false (d : M.D) :
    M.medial.facePerm (d, false) = (M.facePerm⁻¹ d, false) :=
  (DFunLike.congr_fun M.medial.facePerm_eq_rot_inv_mul_edgeRev (d, false)).trans rfl

/-- Canonical equivalence `M.medial.Vertex ≃ M.Edge`. -/
def medialVertexEquivEdge : M.medial.Vertex ≃ M.Edge where
  toFun := Quotient.lift
    (fun p : M.D × Bool ↦ if p.2 then M.edgeOf p.1 else M.edgeOf (M.facePerm p.1))
    fun p q hpq ↦ lift_sameCycle M.medial.rot
      (fun p : M.D × Bool ↦ if p.2 then M.edgeOf p.1 else M.edgeOf (M.facePerm p.1))
      (fun ⟨d, b⟩ ↦ by cases b <;> simp) hpq
  invFun := Quotient.lift (fun d : M.D ↦ M.medial.vertexOf (d, true)) fun d₁ d₂ h ↦ by
    rcases (M.involutive_edgeRev.sameCycle_iff d₁ d₂).mp h with rfl | rfl
    · rfl
    · have hstep : (M.medial.rot ^ (2 : ℤ)) (d₂, true) = (M.edgeRev d₂, true) := by
        change M.medial.rot (M.medial.rot (d₂, true)) = (M.edgeRev d₂, true)
        rw [medial_rot_true, medial_rot_false, perm_apply_inv]
      exact (M.medial.vertexOf_eq_vertexOf_iff.mpr ⟨2, hstep⟩).symm
  left_inv v := by
    obtain ⟨⟨d, b⟩, rfl⟩ := M.medial.vertexOf_surjective v
    cases b
    · exact M.medial.vertexOf_rot (d, false)
    · rfl
  right_inv e := by obtain ⟨d, rfl⟩ := M.edgeOf_surjective e; rfl

/-- Evaluation of `medialVertexEquivEdge` at `vertexOf (d, true)`. -/
@[simp, grind =]
theorem medialVertexEquivEdge_vertexOf_true (d : M.D) :
    M.medialVertexEquivEdge (M.medial.vertexOf (d, true)) = M.edgeOf d := (rfl)

/-- Evaluation of `medialVertexEquivEdge` at `vertexOf (d, false)`. -/
@[simp, grind =]
theorem medialVertexEquivEdge_vertexOf_false (d : M.D) :
    M.medialVertexEquivEdge (M.medial.vertexOf (d, false)) = M.edgeOf (M.facePerm d) := (rfl)

/-- Evaluation of `medialVertexEquivEdge.symm` at `edgeOf d`. -/
@[simp, grind =]
theorem medialVertexEquivEdge_symm_edgeOf (d : M.D) :
    M.medialVertexEquivEdge.symm (M.edgeOf d) = M.medial.vertexOf (d, true) := (rfl)

/-- Canonical equivalence `M.medial.Edge ≃ M.D` sending `edgeOf (d, b)` to `d`. -/
def medialEdgeEquivDart : M.medial.Edge ≃ M.D where
  toFun := Quotient.lift Prod.fst fun p₁ p₂ h ↦ by
    rcases (M.medial.involutive_edgeRev.sameCycle_iff p₁ p₂).mp h with rfl | rfl <;> rfl
  invFun d := M.medial.edgeOf (d, true)
  left_inv e := by
    obtain ⟨⟨d, b⟩, rfl⟩ := M.medial.edgeOf_surjective e
    cases b
    · exact (M.medial.edgeOf_edgeRev (d, true)).symm
    · rfl
  right_inv _ := rfl

/-- Evaluation of `medialEdgeEquivDart` at `edgeOf (d, b)`. -/
@[simp, grind =]
theorem medialEdgeEquivDart_edgeOf (d : M.D) (b : Bool) :
    M.medialEdgeEquivDart (M.medial.edgeOf (d, b)) = d := (rfl)

/-- Evaluation of `medialEdgeEquivDart.symm` at `d`. -/
@[simp]
theorem medialEdgeEquivDart_symm (d : M.D) :
    M.medialEdgeEquivDart.symm d = M.medial.edgeOf (d, true) := (rfl)

/-- Canonical equivalence `M.medial.Face ≃ M.Face ⊕ M.Vertex`. -/
def medialFaceEquivFaceSumVertex : M.medial.Face ≃ M.Face ⊕ M.Vertex where
  toFun := Quotient.lift
    (fun p : M.D × Bool ↦
      if p.2 then Sum.inr (M.vertexOf (M.edgeRev p.1)) else Sum.inl (M.faceOf p.1))
    fun p q hpq ↦ lift_sameCycle M.medial.facePerm
      (fun p : M.D × Bool ↦
        if p.2 then Sum.inr (M.vertexOf (M.edgeRev p.1)) else Sum.inl (M.faceOf p.1))
      (fun ⟨d, b⟩ ↦ by
        cases b
        · dsimp only; rw [medial_facePerm_false]; exact congrArg Sum.inl (faceOf_facePerm_inv M d)
        · simp [medial_facePerm_true, M.edgeRev_apply_apply, vertexOf_facePerm])
      hpq
  invFun := Sum.elim
    (Quotient.lift (fun d : M.D ↦ M.medial.faceOf (d, false)) fun _ _ h ↦
      lift_sameCycle M.facePerm (fun d ↦ M.medial.faceOf (d, false))
        (fun d ↦ by
          have hs := M.medial.faceOf_facePerm ((M.facePerm d, false) : M.medial.D)
          have heq : ((M.facePerm⁻¹ (M.facePerm d), false) : M.medial.D) = (d, false) :=
            Prod.ext (perm_inv_apply M.facePerm d) rfl
          rw [medial_facePerm_false, heq] at hs; exact hs.symm) h)
    (Quotient.lift (fun d : M.D ↦ M.medial.faceOf (M.edgeRev d, true)) fun _ _ h ↦
      lift_sameCycle M.rot (fun d ↦ M.medial.faceOf (M.edgeRev d, true))
        (fun d ↦ by
          have hs := M.medial.faceOf_facePerm ((M.edgeRev (M.rot d), true) : M.medial.D)
          have heq : ((M.edgeRev (M.facePerm (M.edgeRev (M.rot d))), true) : M.medial.D) =
              (M.edgeRev d, true) := Prod.ext (by
            rw [M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, M.edgeRev_apply_apply,
              perm_inv_apply]) rfl
          rw [medial_facePerm_true, heq] at hs; exact hs.symm) h)
  left_inv f := by
    obtain ⟨⟨d, b⟩, rfl⟩ := M.medial.faceOf_surjective f
    cases b
    · rfl
    · exact congrArg M.medial.faceOf (Prod.ext (M.edgeRev_apply_apply d) rfl)
  right_inv x := by
    rcases x with f | v
    · obtain ⟨d, rfl⟩ := M.faceOf_surjective f; rfl
    · obtain ⟨d, rfl⟩ := M.vertexOf_surjective v
      exact congrArg (Sum.inr ∘ M.vertexOf) (M.edgeRev_apply_apply d)

/-- Evaluation of `medialFaceEquivFaceSumVertex` at `faceOf (d, false)`. -/
@[simp, grind =]
theorem medialFaceEquivFaceSumVertex_faceOf_false (d : M.D) :
    M.medialFaceEquivFaceSumVertex (M.medial.faceOf (d, false)) = Sum.inl (M.faceOf d) := (rfl)

/-- Evaluation of `medialFaceEquivFaceSumVertex` at `faceOf (d, true)`. -/
@[simp, grind =]
theorem medialFaceEquivFaceSumVertex_faceOf_true (d : M.D) :
    M.medialFaceEquivFaceSumVertex (M.medial.faceOf (d, true)) =
      Sum.inr (M.vertexOf (M.edgeRev d)) := (rfl)

/-- Evaluation of `medialFaceEquivFaceSumVertex.symm` at `Sum.inl (faceOf d)`. -/
@[simp]
theorem medialFaceEquivFaceSumVertex_symm_inl_faceOf (d : M.D) :
    M.medialFaceEquivFaceSumVertex.symm (Sum.inl (M.faceOf d)) =
      M.medial.faceOf (d, false) := (rfl)

/-- Evaluation of `medialFaceEquivFaceSumVertex.symm` at `Sum.inr (vertexOf d)`. -/
@[simp]
theorem medialFaceEquivFaceSumVertex_symm_inr_vertexOf (d : M.D) :
    M.medialFaceEquivFaceSumVertex.symm (Sum.inr (M.vertexOf d)) =
      M.medial.faceOf (M.edgeRev d, true) := (rfl)

/-- The vertex count of `M.medial` equals `M.edgeCount`. -/
@[simp]
theorem vertexCount_medial : M.medial.vertexCount = M.edgeCount := by
  rw [M.medial.vertexCount_def, M.edgeCount_def]; exact Fintype.card_congr M.medialVertexEquivEdge

/-- The edge count of `M.medial` equals `2 * M.edgeCount`. -/
@[simp]
theorem edgeCount_medial : M.medial.edgeCount = 2 * M.edgeCount := by
  rw [M.medial.edgeCount_def, M.two_mul_edgeCount]; exact Fintype.card_congr M.medialEdgeEquivDart

/-- The face count of `M.medial` equals `M.faceCount + M.vertexCount`. -/
@[simp]
theorem faceCount_medial : M.medial.faceCount = M.faceCount + M.vertexCount := by
  rw [M.medial.faceCount_def, M.faceCount_def, M.vertexCount_def, ← Fintype.card_sum]
  exact Fintype.card_congr M.medialFaceEquivFaceSumVertex

/-- `M.medial` is connected if and only if `M` is connected. -/
theorem isConnected_medial_iff : M.medial.IsConnected ↔ M.IsConnected := by
  constructor
  · intro hmed
    obtain ⟨⟨d₀, _⟩⟩ := (M.medial.isConnected_iff.mp hmed).1
    rw [M.isConnected_iff]; refine ⟨⟨d₀⟩, ⟨fun d₁ d₂ ↦ ?_⟩⟩
    obtain ⟨g, hg⟩ := (M.medial.isConnected_iff.mp hmed).2.exists_smul_eq (d₁, false) (d₂, false)
    have hinv := eq_of_monodromy_invariant (M := M.medial) (fun p ↦ M.componentOf p.1)
      (fun ⟨d, b⟩ ↦ by
        cases b
        · simp [medial_rot_false, M.componentOf_facePerm]
        · simp only [medial_rot_true]
          have hfp := M.componentOf_facePerm (M.facePerm⁻¹ (M.edgeRev d))
          rw [perm_apply_inv] at hfp; exact hfp.symm.trans (M.componentOf_edgeRev d))
      (fun ⟨d, b⟩ ↦ by cases b <;> simp [medial_edgeRev]) g (d₁, false)
    have hcomp : M.componentOf d₂ = M.componentOf d₁ := by
      rwa [show (g : Perm M.medial.D) (d₁, false) = (d₂, false) from hg] at hinv
    exact M.componentOf_eq_componentOf_iff.mp hcomp
  · intro hM
    obtain ⟨d₀⟩ := (M.isConnected_iff.mp hM).1
    let G := M.medial.monodromyGroup
    let H : Subgroup (Perm M.D) :=
      { carrier := {τ | ∃ σ ∈ G, ∀ d : M.D, σ ((d, false) : M.medial.D) = (τ d, false)}
        one_mem' := ⟨1, G.one_mem, fun _ ↦ rfl⟩
        mul_mem' := fun ⟨σ₁, hσ₁, h1⟩ ⟨σ₂, hσ₂, h2⟩ ↦ ⟨σ₁ * σ₂, G.mul_mem hσ₁ hσ₂, fun d ↦ by
          change σ₁ (σ₂ ((d, false) : M.medial.D)) = _; rw [h2, h1]; rfl⟩
        inv_mem' := fun {τ} ⟨σ, hσ, h1⟩ ↦ ⟨σ⁻¹, G.inv_mem hσ, fun d ↦ σ.injective <| by
          have hinv : σ (σ⁻¹ ((d, false) : M.medial.D)) = (d, false) := perm_apply_inv σ _
          have hτ : ((τ (τ⁻¹ d), false) : M.medial.D) = (d, false) :=
            Prod.ext (perm_apply_inv τ d) rfl
          exact hinv.trans (hτ.symm.trans (h1 (τ⁻¹ d)).symm)⟩ }
    let E_med : Perm M.medial.D := M.medial.edgeRev * M.medial.rot * M.medial.rot * M.medial.edgeRev
    let F_med : Perm M.medial.D := M.medial.edgeRev * M.medial.rot
    have hE_mem : E_med ∈ G := G.mul_mem (G.mul_mem
      (G.mul_mem M.medial.edgeRev_mem_monodromyGroup M.medial.rot_mem_monodromyGroup)
      M.medial.rot_mem_monodromyGroup) M.medial.edgeRev_mem_monodromyGroup
    have hF_mem : F_med ∈ G :=
      G.mul_mem M.medial.edgeRev_mem_monodromyGroup M.medial.rot_mem_monodromyGroup
    have hE_apply (d : M.D) : E_med ((d, false) : M.medial.D) = (M.edgeRev d, false) := by
      change M.medial.edgeRev (M.medial.rot (M.medial.rot (M.medial.edgeRev (d, false)))) = _
      rw [medial_edgeRev, Bool.not_false, medial_rot_true, medial_rot_false, perm_apply_inv,
        medial_edgeRev, Bool.not_true]
    have hF_apply (d : M.D) : F_med ((d, false) : M.medial.D) = (M.facePerm d, false) := by
      change M.medial.edgeRev (M.medial.rot (d, false)) = _
      rw [medial_rot_false, medial_edgeRev, Bool.not_true]
    have hrot_eq : M.rot = M.edgeRev * M.facePerm⁻¹ := by
      rw [M.facePerm_eq_rot_inv_mul_edgeRev, mul_inv_rev, inv_inv, M.edgeRev_inv, ← mul_assoc,
        M.edgeRev_mul_self, one_mul]
    have hle : M.monodromyGroup ≤ H := by
      rw [M.monodromyGroup_def, Subgroup.closure_le]
      rintro τ (rfl | rfl)
      · exact hrot_eq ▸ H.mul_mem ⟨E_med, hE_mem, hE_apply⟩ (H.inv_mem ⟨F_med, hF_mem, hF_apply⟩)
      · exact ⟨E_med, hE_mem, hE_apply⟩
    rw [M.medial.isConnected_iff]; refine ⟨⟨(d₀, false)⟩, ⟨fun ⟨d₁, b₁⟩ ⟨d₂, b₂⟩ ↦ ?_⟩⟩
    obtain ⟨g, hg⟩ := (M.isConnected_iff.mp hM).2.exists_smul_eq d₁ d₂
    obtain ⟨σ, hσ, hσ_apply⟩ := hle g.2
    have hfalse (d : M.D) (b : Bool) : ∃ s ∈ G, s ((d, b) : M.medial.D) = (d, false) := by
      cases b
      · exact ⟨1, G.one_mem, rfl⟩
      · exact ⟨M.medial.edgeRev, M.medial.edgeRev_mem_monodromyGroup, medial_edgeRev M d true⟩
    obtain ⟨s₁, hs₁, h1⟩ := hfalse d₁ b₁; obtain ⟨s₂, hs₂, h2⟩ := hfalse d₂ b₂
    refine ⟨⟨s₂⁻¹ * σ * s₁, G.mul_mem (G.mul_mem (G.inv_mem hs₂) hσ) hs₁⟩, ?_⟩
    change s₂⁻¹ (σ (s₁ ((d₁, b₁) : M.medial.D))) = (d₂, b₂)
    rw [h1, hσ_apply, show (g : Perm M.D) d₁ = d₂ from hg, ← h2]
    exact perm_inv_apply s₂ ((d₂, b₂) : M.medial.D)

/-- The medial ribbon graph preserves Euler characteristic: `M.medial.eulerChar = M.eulerChar`. -/
@[simp]
theorem eulerChar_medial : M.medial.eulerChar = M.eulerChar := by
  rw [M.medial.eulerChar_def, M.eulerChar_def, vertexCount_medial, edgeCount_medial,
    faceCount_medial]; omega

/-- The medial ribbon graph preserves combinatorial genus: `M.medial.genus = M.genus`. -/
@[simp]
theorem genus_medial : M.medial.genus = M.genus := by
  rw [M.medial.genus_def, M.genus_def, eulerChar_medial]

/-- `M.medial` is planar if and only if `M` is planar. -/
theorem isPlanar_medial_iff : M.medial.IsPlanar ↔ M.IsPlanar := by
  rw [M.medial.isPlanar_iff_eulerChar_eq_two, M.isPlanar_iff_eulerChar_eq_two,
    isConnected_medial_iff, eulerChar_medial]

end Medial

/-! ### 3. Simple Triangulation Face/Vertex Incidence API -/

section SimpleTriangulation

namespace IsSimple

private theorem isTriangulation_faceOf_eq_cases {M : RibbonGraph.{u}} (htri : M.IsTriangulation)
    {a b : M.D} (h : M.faceOf a = M.faceOf b) : a = b ∨ M.facePerm a = b ∨ M.facePerm b = a := by
  obtain ⟨i, hi⟩ := (M.faceCycleEquiv a).surjective ⟨b, h.symm⟩
  have hval : (M.facePerm ^ i.val) a = b := by
    simpa [M.faceCycleEquiv_apply_val] using congrArg Subtype.val hi
  have hdeg3 : M.faceDegree (M.faceOf a) = 3 := (M.isTriangulation_iff.mp htri) (M.faceOf a)
  have hi_lt : i.val < 3 := hdeg3 ▸ i.isLt
  rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2) with h0 | h1 | h2
  · left; simpa [h0] using hval
  · right; left; simpa [h1] using hval
  · right; right
    have hy3 : (M.facePerm ^ 3) a = a := by
      have hpow := M.facePerm_pow_faceDegree a; rwa [hdeg3] at hpow
    rw [← hval, h2, ← Perm.mul_apply, ← pow_succ', hy3]

private theorem facePerm_ne_edgeRev_of_isTriangulation {M : RibbonGraph.{u}}
    (hsimp : M.IsSimple) (htri : M.IsTriangulation) (x : M.D) :
    M.facePerm x ≠ M.edgeRev x := fun h ↦ by
  let y := M.facePerm (M.edgeRev x)
  have hy3 : (M.facePerm ^ 3) x = x := by
    have hpow := M.facePerm_pow_faceDegree x
    rwa [(M.isTriangulation_iff.mp htri) (M.faceOf x)] at hpow
  have hyfp : M.facePerm y = x := by
    dsimp only [y]; rw [← h, ← Perm.mul_apply, ← Perm.mul_apply, ← pow_two, ← pow_succ]; exact hy3
  have hv1 : M.vertexOf y = M.vertexOf x := by
    dsimp only [y]; rw [vertexOf_facePerm, M.edgeRev_apply_apply]
  have hv2 : M.vertexOf (M.edgeRev y) = M.vertexOf x := by rw [← vertexOf_facePerm, hyfp]
  exact (M.isSimple_iff.mp hsimp).1 y (hv1.trans hv2.symm)

/-- In a simple triangulation, the two darts of every edge lie on distinct faces. -/
theorem isTriangulation_faceOf_ne_edgeRev {M : RibbonGraph.{u}}
    (hsimp : M.IsSimple) (htri : M.IsTriangulation) (d : M.D) :
    M.faceOf d ≠ M.faceOf (M.edgeRev d) := fun h ↦ by
  rcases isTriangulation_faceOf_eq_cases htri h with h0 | h1 | h2
  · exact M.edgeRev_ne d h0.symm
  · exact hsimp.facePerm_ne_edgeRev_of_isTriangulation htri d h1
  · exact hsimp.facePerm_ne_edgeRev_of_isTriangulation htri (M.edgeRev d)
      (h2.trans (M.edgeRev_apply_apply d).symm)

/-- In a simple triangulation, the three darts around each face `f` have pairwise distinct
vertices (`Set.InjOn M.vertexOf {d | M.faceOf d = f}`). -/
theorem isTriangulation_vertexOf_injOn_face {M : RibbonGraph.{u}}
    (hsimp : M.IsSimple) (htri : M.IsTriangulation) (f : M.Face) :
    Set.InjOn M.vertexOf {d : M.D | M.faceOf d = f} := fun d₁ hd₁ d₂ hd₂ hveq ↦ by
  rcases isTriangulation_faceOf_eq_cases htri (hd₁.trans hd₂.symm) with rfl | h1 | h2
  · rfl
  · exact ((M.isSimple_iff.mp hsimp).1 d₁ (hveq.trans (by rw [← h1, vertexOf_facePerm]))).elim
  · exact ((M.isSimple_iff.mp hsimp).1 d₂
      (hveq.symm.trans (by rw [← h2, vertexOf_facePerm]))).elim

/-- Any connected simple triangulation has at least `3` vertices. -/
theorem isTriangulation_three_le_vertexCount {M : RibbonGraph.{u}}
    (hconn : M.IsConnected) (hsimp : M.IsSimple) (htri : M.IsTriangulation) :
    3 ≤ M.vertexCount := by
  obtain ⟨d₀⟩ := (M.isConnected_iff.mp hconn).1
  let s : Finset M.D := Finset.univ.filter fun d : M.D ↦ M.faceOf d = M.faceOf d₀
  have hcard : s.card = 3 := by
    rw [← M.faceDegree_def, (M.isTriangulation_iff.mp htri) (M.faceOf d₀)]
  have hinj : Set.InjOn M.vertexOf (s : Set M.D) := fun d₁ hd₁ d₂ hd₂ hveq ↦
    hsimp.isTriangulation_vertexOf_injOn_face htri (M.faceOf d₀)
      (mem_filter.mp (Finset.mem_coe.mp hd₁)).2
      (mem_filter.mp (Finset.mem_coe.mp hd₂)).2 hveq
  calc 3 = s.card := hcard.symm
    _ = (s.image M.vertexOf).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Finset.univ.card := Finset.card_le_univ _
    _ = M.vertexCount := M.vertexCount_def.symm

/-- In a simple triangulation, the faces incident to the darts around any vertex `v` are pairwise
distinct (`Set.InjOn M.faceOf {d : M.D | M.vertexOf d = v}`). -/
theorem isTriangulation_injOn_faceOf_vertexOf {M : RibbonGraph.{u}}
    (hsimp : M.IsSimple) (htri : M.IsTriangulation) (v : M.Vertex) :
    Set.InjOn M.faceOf {d : M.D | M.vertexOf d = v} := fun d₁ hd₁ _d₂ hd₂ hf ↦
  hsimp.isTriangulation_vertexOf_injOn_face htri (M.faceOf d₁) rfl hf.symm (hd₁.trans hd₂.symm)

end IsSimple

/-- The finset of faces incident to a vertex `v` (via darts based at `v`). -/
def incidentFaces (M : RibbonGraph.{u}) (v : M.Vertex) : Finset M.Face :=
  (Finset.univ.filter fun d : M.D ↦ M.vertexOf d = v).image M.faceOf

/-- Membership characterization of `RibbonGraph.incidentFaces`. -/
@[simp, grind =]
theorem mem_incidentFaces (M : RibbonGraph.{u}) (v : M.Vertex) (f : M.Face) :
    f ∈ M.incidentFaces v ↔ ∃ d : M.D, M.vertexOf d = v ∧ M.faceOf d = f := by
  simp [incidentFaces]

namespace IsSimple

/-- In a simple triangulation, `v` is incident to `M.vertexDegree v` distinct faces. -/
theorem card_incidentFaces {M : RibbonGraph.{u}}
    (hsimp : M.IsSimple) (htri : M.IsTriangulation) (v : M.Vertex) :
    (M.incidentFaces v).card = M.vertexDegree v := by
  rw [incidentFaces, Finset.card_image_of_injOn, M.vertexDegree_def]
  intro d₁ hd₁ d₂ hd₂
  exact hsimp.isTriangulation_injOn_faceOf_vertexOf htri v
    (mem_filter.mp (Finset.mem_coe.mp hd₁)).2 (mem_filter.mp (Finset.mem_coe.mp hd₂)).2

/-- In a simple triangulation, summing `g` over `M.incidentFaces v` equals summing `g (M.faceOf d)`
over all darts `d` based at `v`. -/
theorem sum_incidentFaces_eq_sum_vertexOf {M : RibbonGraph.{u}}
    (hsimp : M.IsSimple) (htri : M.IsTriangulation) {B : Type*} [AddCommMonoid B]
    (g : M.Face → B) (v : M.Vertex) :
    ∑ f ∈ M.incidentFaces v, g f =
      ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.vertexOf d = v), g (M.faceOf d) := by
  rw [incidentFaces, Finset.sum_image]
  intro d₁ hd₁ d₂ hd₂
  exact hsimp.isTriangulation_injOn_faceOf_vertexOf htri v
    (mem_filter.mp (Finset.mem_coe.mp hd₁)).2 (mem_filter.mp (Finset.mem_coe.mp hd₂)).2

end IsSimple

end SimpleTriangulation

/-! ### 4. Tait Colorings and Heawood's Theorem -/

section Heawood

variable (M : RibbonGraph.{u})

/-- A **Tait coloring** (`3`-edge coloring) assigns distinct colors to distinct edges on the same
face. -/
def IsTaitColoring (c : M.Edge → ZMod 3) : Prop :=
  ∀ f : M.Face, ∀ d₁ d₂ : M.D,
    M.faceOf d₁ = f → M.faceOf d₂ = f → M.edgeOf d₁ ≠ M.edgeOf d₂ →
      c (M.edgeOf d₁) ≠ c (M.edgeOf d₂)

/-- Definitional characterization of `RibbonGraph.IsTaitColoring`. -/
@[grind =]
theorem isTaitColoring_iff (c : M.Edge → ZMod 3) :
    M.IsTaitColoring c ↔
      ∀ f : M.Face, ∀ d₁ d₂ : M.D,
        M.faceOf d₁ = f → M.faceOf d₂ = f → M.edgeOf d₁ ≠ M.edgeOf d₂ →
          c (M.edgeOf d₁) ≠ c (M.edgeOf d₂) :=
  Iff.rfl

/-- Number of Tait `3`-edge colorings of `M`. -/
noncomputable def taitCount : ℕ :=
  Nat.card {c : M.Edge → ZMod 3 // M.IsTaitColoring c}

/-- Definitional characterization of `RibbonGraph.taitCount`. -/
theorem taitCount_def :
    M.taitCount = Nat.card {c : M.Edge → ZMod 3 // M.IsTaitColoring c} := (rfl)

/-- A **Heawood spin** assigns signs `±1` in `ZMod 3` to faces with zero sum around every
vertex. -/
def IsHeawoodSpin (σ : M.Face → (ZMod 3)ˣ) : Prop :=
  ∀ v : M.Vertex, ∑ f ∈ M.incidentFaces v, (σ f : ZMod 3) = 0

/-- Definitional characterization of `RibbonGraph.IsHeawoodSpin`. -/
@[grind =]
theorem isHeawoodSpin_iff (σ : M.Face → (ZMod 3)ˣ) :
    M.IsHeawoodSpin σ ↔ ∀ v : M.Vertex, ∑ f ∈ M.incidentFaces v, (σ f : ZMod 3) = 0 :=
  Iff.rfl

/-- Number of Heawood spins on `M`. -/
noncomputable def heawoodSpinCount : ℕ :=
  Nat.card {σ : M.Face → (ZMod 3)ˣ // M.IsHeawoodSpin σ}

/-- Definitional characterization of `RibbonGraph.heawoodSpinCount`. -/
theorem heawoodSpinCount_def :
    M.heawoodSpinCount = Nat.card {σ : M.Face → (ZMod 3)ˣ // M.IsHeawoodSpin σ} := (rfl)

namespace IsSimple

/-- On a simple triangulation, `c` is a Tait coloring iff `c (e(facePerm d)) ≠ c (e(d))` for all
`d`. -/
theorem isTaitColoring_iff_forall_facePerm {M : RibbonGraph.{u}}
    (hsimp : M.IsSimple) (htri : M.IsTriangulation) (c : M.Edge → ZMod 3) :
    M.IsTaitColoring c ↔ ∀ d : M.D, c (M.edgeOf (M.facePerm d)) ≠ c (M.edgeOf d) := by
  constructor
  · intro hc d
    refine hc (M.faceOf d) (M.facePerm d) d (M.faceOf_facePerm d) rfl fun hEq ↦ ?_
    rw [M.edgeOf_eq_edgeOf_iff] at hEq
    rcases hEq with h1 | h2
    · exact (M.isSimple_iff.mp hsimp).1 d (by rw [← vertexOf_facePerm, h1])
    · exact hsimp.isTriangulation_faceOf_ne_edgeRev htri d
        ((M.faceOf_facePerm d).symm.trans (congrArg M.faceOf h2))
  · intro hstep f d₁ d₂ hd₁ hd₂ hne
    rcases isTriangulation_faceOf_eq_cases htri (hd₁.trans hd₂.symm) with rfl | h1 | h2
    · exact (hne rfl).elim
    · rw [← h1]; exact (hstep d₁).symm
    · rw [← h2]; exact hstep d₂

end IsSimple

private def zmod3ToUnit (x : ZMod 3) : (ZMod 3)ˣ :=
  if x = 1 then 1 else -1

private theorem zmod3ToUnit_coe_of_ne_zero {x : ZMod 3} (hx : x ≠ 0) :
    ((zmod3ToUnit x : (ZMod 3)ˣ) : ZMod 3) = x := by
  rcases (by decide : ∀ y : ZMod 3, y = 0 ∨ y = 1 ∨ y = 2) x with rfl | rfl | rfl
  · exact absurd rfl hx
  · simp [zmod3ToUnit]
  · have h21 : (2 : ZMod 3) ≠ 1 := by decide
    simp only [zmod3ToUnit, h21, ↓reduceIte]; decide

private theorem zmod3_tri_diff_eq {a₀ a₁ a₂ : ZMod 3}
    (h10 : a₁ ≠ a₀) (h21 : a₂ ≠ a₁) (h02 : a₀ ≠ a₂) :
    a₂ - a₁ = a₁ - a₀ := by
  fin_cases a₀ <;> fin_cases a₁ <;> fin_cases a₂ <;>
    first | exact absurd rfl h10 | exact absurd rfl h21 | exact absurd rfl h02 | decide

private theorem zmod3_unit_eq_one_or_neg_one (u : (ZMod 3)ˣ) : u = 1 ∨ u = -1 := by
  have hne : (u : ZMod 3) ≠ 0 := Units.ne_zero u
  rcases (by decide : ∀ y : ZMod 3, y = 0 ∨ y = 1 ∨ y = 2) (u : ZMod 3) with h | h | h
  · exact absurd h hne
  · exact Or.inl (Units.ext h)
  · exact Or.inr (Units.ext (by rw [h]; decide))

private theorem sum_vertexOf_edgeRev_eq_sum_incidentFaces {M : RibbonGraph.{u}}
    (hsimp : M.IsSimple) (htri : M.IsTriangulation) {B : Type*} [AddCommMonoid B]
    (g : M.Face → B) (v : M.Vertex) :
    ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.vertexOf (M.edgeRev d) = v), g (M.faceOf d) =
      ∑ f ∈ M.incidentFaces v, g f := by
  rw [hsimp.sum_incidentFaces_eq_sum_vertexOf htri g v]
  refine Finset.sum_bij (fun d _ ↦ M.facePerm d)
    (fun d hd ↦ mem_filter.mpr ⟨mem_univ _, (vertexOf_facePerm M d).trans (mem_filter.mp hd).2⟩)
    (fun _ _ _ _ h ↦ M.facePerm.injective h)
    (fun d' hd' ↦ ⟨M.facePerm⁻¹ d', mem_filter.mpr ⟨mem_univ _, by
      rw [← vertexOf_facePerm M (M.facePerm⁻¹ d'), perm_apply_inv]
      exact (mem_filter.mp hd').2⟩, perm_apply_inv _ _⟩)
    (fun d _ ↦ by rw [M.faceOf_facePerm])

private theorem sum_medial_face_filter {M : RibbonGraph.{u}} {B : Type*} [AddCommMonoid B]
    (b₀ : Bool) (y : M.Face ⊕ M.Vertex) (p : M.D → Prop) [DecidablePred p]
    (hp_iff : ∀ d : M.D, M.medialFaceEquivFaceSumVertex (M.medial.faceOf (d, b₀)) = y ↔ p d)
    (hne : ∀ d : M.D, M.medialFaceEquivFaceSumVertex (M.medial.faceOf (d, !b₀)) ≠ y)
    (g : M.D → B) :
    ∑ x ∈ Finset.univ.filter (fun x : M.medial.D ↦
        M.medial.faceOf x = M.medialFaceEquivFaceSumVertex.symm y),
      (if x.2 = b₀ then g x.1 else 0) =
      ∑ d ∈ Finset.univ.filter p, g d := by
  have hchar (d : M.D) (b : Bool)
      (h : M.medial.faceOf (d, b) = M.medialFaceEquivFaceSumVertex.symm y) : b = b₀ ∧ p d := by
    have heq : M.medialFaceEquivFaceSumVertex (M.medial.faceOf (d, b)) = y := by
      rw [h, M.medialFaceEquivFaceSumVertex.apply_symm_apply]
    by_cases hb : b = b₀
    · exact ⟨hb, (hp_iff d).mp (hb ▸ heq)⟩
    · have hnot : b = !b₀ := by cases b <;> cases b₀ <;> simp_all
      exact absurd (hnot ▸ heq) (hne d)
  refine Finset.sum_bij (fun x _ ↦ x.1)
    (fun ⟨d, b⟩ hx ↦ mem_filter.mpr ⟨mem_univ _, (hchar d b (mem_filter.mp hx).2).2⟩)
    (fun ⟨d₁, b₁⟩ h₁ ⟨d₂, b₂⟩ h₂ hEq ↦ by
      obtain rfl := hEq
      rw [(hchar d₁ b₁ (mem_filter.mp h₁).2).1, (hchar d₁ b₂ (mem_filter.mp h₂).2).1])
    (fun d hd ↦ ⟨(d, b₀), mem_filter.mpr ⟨mem_univ _, M.medialFaceEquivFaceSumVertex.injective <| by
      rw [M.medialFaceEquivFaceSumVertex.apply_symm_apply, (hp_iff d).mpr (mem_filter.mp hd).2]⟩,
      rfl⟩)
    (fun ⟨d, b⟩ hx ↦ by simp [(hchar d b (mem_filter.mp hx).2).1])

private theorem sum_medial_vertex_face_eq {M : RibbonGraph.{u}}
    {B : Type*} [AddCommMonoid B] (g : M.D → B) (v : M.Vertex) :
    ∑ p ∈ Finset.univ.filter (fun p : M.medial.D ↦
        M.medial.faceOf p = M.medialFaceEquivFaceSumVertex.symm (Sum.inr v)),
      (if p.2 then g p.1 else 0) =
      ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.vertexOf (M.edgeRev d) = v), g d :=
  sum_medial_face_filter true (Sum.inr v) (fun d ↦ M.vertexOf (M.edgeRev d) = v)
    (fun d ↦ by simp) (fun d ↦ by simp) g

private theorem sum_medial_face_eq {M : RibbonGraph.{u}}
    {B : Type*} [AddCommMonoid B] (g : M.D → B) (f : M.Face) :
    ∑ p ∈ Finset.univ.filter (fun p : M.medial.D ↦
        M.medial.faceOf p = M.medialFaceEquivFaceSumVertex.symm (Sum.inl f)),
      (if p.2 then 0 else g p.1) =
      ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.faceOf d = f), g d :=
  Eq.trans (Finset.sum_congr rfl fun ⟨_, b⟩ _ ↦ by cases b <;> rfl)
    (sum_medial_face_filter false (Sum.inl f) (fun d ↦ M.faceOf d = f)
      (fun d ↦ by simp) (fun d ↦ by simp) g)

/-- **Heawood's theorem (bijective form).** On a planar simple triangulation `M`, there is an
explicit bijection between Tait `3`-edge colorings and pairs `(σ, z₀)` of a Heawood spin and a
base edge color `z₀ : ZMod 3`. -/
noncomputable def IsPlanar.taitColoringEquivHeawoodSpin {M : RibbonGraph.{u}}
    (hplan : M.IsPlanar) (hsimp : M.IsSimple) (htri : M.IsTriangulation) :
    {c : M.Edge → ZMod 3 // M.IsTaitColoring c} ≃
      {σ : M.Face → (ZMod 3)ˣ // M.IsHeawoodSpin σ} × ZMod 3 := by
  have hconn : M.IsConnected := (M.isPlanar_iff.mp hplan).1
  have hmed_conn : M.medial.IsConnected :=
    (M.medial.isPlanar_iff.mp (M.isPlanar_medial_iff.mpr hplan)).1
  let e₀ : M.Edge := M.edgeOf (Classical.choice (M.isConnected_iff.mp hconn).1)
  let spinOf (c : M.Edge → ZMod 3) (hc : M.IsTaitColoring c) : M.Face → (ZMod 3)ˣ :=
    Quotient.lift (fun d : M.D ↦ zmod3ToUnit (c (M.edgeOf (M.facePerm d)) - c (M.edgeOf d)))
      fun _ _ h ↦ lift_sameCycle M.facePerm
        (fun d : M.D ↦ zmod3ToUnit (c (M.edgeOf (M.facePerm d)) - c (M.edgeOf d)))
        (fun d ↦ by
          have hstep := (hsimp.isTaitColoring_iff_forall_facePerm htri c).mp hc
          have h3 : (M.facePerm ^ 3) d = d := by
            have hpow := M.facePerm_pow_faceDegree d
            rwa [(M.isTriangulation_iff.mp htri) (M.faceOf d)] at hpow
          have h02 : c (M.edgeOf d) ≠ c (M.edgeOf (M.facePerm (M.facePerm d))) := by
            have hs := hstep (M.facePerm (M.facePerm d))
            rw [pow_succ, pow_two, Perm.mul_apply, Perm.mul_apply] at h3; rwa [h3] at hs
          rw [zmod3_tri_diff_eq (hstep d) (hstep (M.facePerm d)) h02]) h
  have hspinOf_apply (c : M.Edge → ZMod 3) (hc : M.IsTaitColoring c) (d : M.D) :
      ((spinOf c hc (M.faceOf d) : (ZMod 3)ˣ) : ZMod 3) =
        c (M.edgeOf (M.facePerm d)) - c (M.edgeOf d) :=
    zmod3ToUnit_coe_of_ne_zero (sub_ne_zero.mpr
      ((hsimp.isTaitColoring_iff_forall_facePerm htri c).mp hc d))
  have hisSpin (c : M.Edge → ZMod 3) (hc : M.IsTaitColoring c) :
      M.IsHeawoodSpin (spinOf c hc) := fun v ↦ by
    let Φ : M.medial.Vertex → ZMod 3 := fun mv ↦ c (M.medialVertexEquivEdge mv)
    have hzero := sum_face_coboundary_eq_zero Φ (M.medialFaceEquivFaceSumVertex.symm (Sum.inr v))
    have hsum : ∀ p ∈ Finset.univ.filter (fun p : M.medial.D ↦
          M.medial.faceOf p = M.medialFaceEquivFaceSumVertex.symm (Sum.inr v)),
        Φ (M.medial.vertexOf (M.medial.edgeRev p)) - Φ (M.medial.vertexOf p) =
          if p.2 then (spinOf c hc (M.faceOf p.1) : ZMod 3) else 0 := fun ⟨d, b⟩ hp ↦ by
      have himg : M.medialFaceEquivFaceSumVertex (M.medial.faceOf (d, b)) = Sum.inr v := by
        rw [(mem_filter.mp hp).2, M.medialFaceEquivFaceSumVertex.apply_symm_apply]
      cases b
      · simp at himg
      · dsimp only [Φ]; rw [medial_edgeRev, Bool.not_true,
          medialVertexEquivEdge_vertexOf_false, medialVertexEquivEdge_vertexOf_true,
          hspinOf_apply c hc d]; simp
    rwa [Finset.sum_congr rfl hsum,
      sum_medial_vertex_face_eq (fun d ↦ (spinOf c hc (M.faceOf d) : ZMod 3)) v,
      sum_vertexOf_edgeRev_eq_sum_incidentFaces hsimp htri
        (fun f ↦ (spinOf c hc f : ZMod 3)) v] at hzero
  let colorOf (σ : M.Face → (ZMod 3)ˣ) (hσ : M.IsHeawoodSpin σ) (z₀ : ZMod 3) :
      {c : M.Edge → ZMod 3 // M.IsTaitColoring c ∧ c e₀ = z₀ ∧
        ∀ d : M.D, c (M.edgeOf (M.facePerm d)) - c (M.edgeOf d) = (σ (M.faceOf d) : ZMod 3)} := by
    let η : M.medial.D → ZMod 3 := fun p ↦
      if p.2 then (σ (M.faceOf p.1) : ZMod 3) else -(σ (M.faceOf p.1) : ZMod 3)
    have hanti : ∀ p : M.medial.D, η (M.medial.edgeRev p) = -η p := fun ⟨d, b⟩ ↦ by
      cases b <;> simp [η]
    have hface (F : M.medial.Face) :
        ∑ p ∈ Finset.univ.filter (fun p : M.medial.D ↦ M.medial.faceOf p = F), η p = 0 := by
      obtain ⟨x, hx⟩ := M.medialFaceEquivFaceSumVertex.symm.surjective F
      rw [← hx]; rcases x with f | v
      · have hfilt : ∀ p ∈ Finset.univ.filter (fun p : M.medial.D ↦
            M.medial.faceOf p = M.medialFaceEquivFaceSumVertex.symm (Sum.inl f)),
            η p = if p.2 then 0 else -(σ (M.faceOf p.1) : ZMod 3) := fun ⟨d, b⟩ hp ↦ by
          have himg : M.medialFaceEquivFaceSumVertex (M.medial.faceOf (d, b)) = Sum.inl f := by
            rw [(mem_filter.mp hp).2, M.medialFaceEquivFaceSumVertex.apply_symm_apply]
          cases b <;> simp_all [η]
        rw [Finset.sum_congr rfl hfilt,
          sum_medial_face_eq (fun d ↦ -(σ (M.faceOf d) : ZMod 3)) f,
          Finset.sum_congr rfl fun d hd ↦ by rw [(mem_filter.mp hd).2], Finset.sum_const,
          ← M.faceDegree_def, (M.isTriangulation_iff.mp htri) f, nsmul_eq_mul,
          ZMod.natCast_self, zero_mul]
      · have hfilt : ∀ p ∈ Finset.univ.filter (fun p : M.medial.D ↦
            M.medial.faceOf p = M.medialFaceEquivFaceSumVertex.symm (Sum.inr v)),
            η p = if p.2 then (σ (M.faceOf p.1) : ZMod 3) else 0 := fun ⟨d, b⟩ hp ↦ by
          have himg : M.medialFaceEquivFaceSumVertex (M.medial.faceOf (d, b)) = Sum.inr v := by
            rw [(mem_filter.mp hp).2, M.medialFaceEquivFaceSumVertex.apply_symm_apply]
          cases b <;> simp_all [η]
        rw [Finset.sum_congr rfl hfilt,
          sum_medial_vertex_face_eq (fun d ↦ (σ (M.faceOf d) : ZMod 3)) v,
          sum_vertexOf_edgeRev_eq_sum_incidentFaces hsimp htri (fun f ↦ (σ f : ZMod 3)) v]
        exact hσ v
    have hex := (M.isPlanar_medial_iff.mpr hplan).exists_potential_of_sum_face_eq_zero hanti hface
    let Φ := Classical.choose hex
    let c : M.Edge → ZMod 3 := fun e ↦
      Φ (M.medialVertexEquivEdge.symm e) + (z₀ - Φ (M.medialVertexEquivEdge.symm e₀))
    have hdiff (d : M.D) :
        c (M.edgeOf (M.facePerm d)) - c (M.edgeOf d) = (σ (M.faceOf d) : ZMod 3) := by
      have hd_true := Classical.choose_spec hex ((d, true) : M.medial.D)
      rw [show η ((d, true) : M.medial.D) = (σ (M.faceOf d) : ZMod 3) from rfl,
        medial_edgeRev, Bool.not_true] at hd_true
      dsimp only [c]
      rw [← M.medialVertexEquivEdge_vertexOf_false d, ← M.medialVertexEquivEdge_vertexOf_true d,
        M.medialVertexEquivEdge.symm_apply_apply, M.medialVertexEquivEdge.symm_apply_apply,
        add_sub_add_right_eq_sub, ← hd_true]
    exact ⟨c, (hsimp.isTaitColoring_iff_forall_facePerm htri c).mpr fun d ↦
      sub_ne_zero.mp (hdiff d ▸ Units.ne_zero (σ (M.faceOf d))), by dsimp only [c]; abel, hdiff⟩
  refine
    { toFun := fun ⟨c, hc⟩ ↦ (⟨spinOf c hc, hisSpin c hc⟩, c e₀)
      invFun := fun ⟨⟨σ, hσ⟩, z₀⟩ ↦ ⟨(colorOf σ hσ z₀).1, (colorOf σ hσ z₀).2.1⟩
      left_inv := fun ⟨c, hc⟩ ↦ Subtype.ext <| by
        let res := colorOf (spinOf c hc) (hisSpin c hc) (c e₀)
        let Φ₁ : M.medial.Vertex → ZMod 3 := fun mv ↦ res.1 (M.medialVertexEquivEdge mv)
        let Φ₂ : M.medial.Vertex → ZMod 3 := fun mv ↦ c (M.medialVertexEquivEdge mv)
        have hdiff : ∀ p : M.medial.D,
            Φ₁ (M.medial.vertexOf (M.medial.edgeRev p)) - Φ₁ (M.medial.vertexOf p) =
              Φ₂ (M.medial.vertexOf (M.medial.edgeRev p)) - Φ₂ (M.medial.vertexOf p) := by
          rintro ⟨d, b⟩
          have htrue := (res.2.2.2 d).trans (hspinOf_apply c hc d)
          cases b <;> dsimp only [Φ₁, Φ₂]
          · rw [medial_edgeRev, Bool.not_false, medialVertexEquivEdge_vertexOf_true,
              medialVertexEquivEdge_vertexOf_false]
            simpa only [neg_sub] using congrArg Neg.neg htrue
          · rw [medial_edgeRev, Bool.not_true, medialVertexEquivEdge_vertexOf_false,
              medialVertexEquivEdge_vertexOf_true]; exact htrue
        have hv₀ : Φ₁ (M.medialVertexEquivEdge.symm e₀) =
            Φ₂ (M.medialVertexEquivEdge.symm e₀) := by
          dsimp only [Φ₁, Φ₂]; rw [M.medialVertexEquivEdge.apply_symm_apply, res.2.2.1]
        funext e; have h := congrFun (hmed_conn.potential_eq_of_diff_eq_of_eq hdiff hv₀)
          (M.medialVertexEquivEdge.symm e)
        dsimp only [Φ₁, Φ₂] at h; rwa [M.medialVertexEquivEdge.apply_symm_apply] at h
      right_inv := fun ⟨⟨σ, hσ⟩, z₀⟩ ↦ Prod.ext (Subtype.ext <| funext fun f ↦ by
        obtain ⟨d, rfl⟩ := M.faceOf_surjective f; apply Units.ext
        rw [hspinOf_apply _ (colorOf σ hσ z₀).2.1, (colorOf σ hσ z₀).2.2.2 d])
        (colorOf σ hσ z₀).2.2.1 }

/-- **Heawood's theorem (exact count).** For any planar simple triangulation `M`,
`M.taitCount = 3 * M.heawoodSpinCount`. -/
theorem IsPlanar.taitCount_eq_three_mul_heawoodSpinCount {M : RibbonGraph.{u}}
    (hplan : M.IsPlanar) (hsimp : M.IsSimple) (htri : M.IsTriangulation) :
    M.taitCount = 3 * M.heawoodSpinCount := by
  rw [M.taitCount_def, M.heawoodSpinCount_def,
    Nat.card_congr (hplan.taitColoringEquivHeawoodSpin hsimp htri), Nat.card_prod,
    Nat.card_eq_fintype_card (α := ZMod 3), ZMod.card 3, mul_comm]

/-- For any planar simple triangulation `M`, `3 ∣ M.taitCount`. -/
theorem IsPlanar.three_dvd_taitCount {M : RibbonGraph.{u}}
    (hplan : M.IsPlanar) (hsimp : M.IsSimple) (htri : M.IsTriangulation) :
    3 ∣ M.taitCount :=
  ⟨M.heawoodSpinCount, hplan.taitCount_eq_three_mul_heawoodSpinCount hsimp htri⟩

/-- For any planar simple triangulation `M`, `M.taitCount / 3 = M.heawoodSpinCount`. -/
theorem IsPlanar.taitCount_div_three_eq_heawoodSpinCount {M : RibbonGraph.{u}}
    (hplan : M.IsPlanar) (hsimp : M.IsSimple) (htri : M.IsTriangulation) :
    M.taitCount / 3 = M.heawoodSpinCount := by
  rw [hplan.taitCount_eq_three_mul_heawoodSpinCount hsimp htri, Nat.mul_div_right _ (by decide)]

end Heawood

/-! ### 5. Concrete Witnesses: `triangleMap` and `torusBouquet` -/

section Witnesses

private def triCast : triangleMap.D ≃ Fin 6 :=
  ⟨fun x ↦ x, fun x ↦ x, fun _ ↦ rfl, fun _ ↦ rfl⟩

private abbrev triRot : Perm (Fin 6) := Equiv.swap 0 5 * Equiv.swap 1 2 * Equiv.swap 3 4

private abbrev triEdgeRev : Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5

private abbrev triFacePerm : Perm (Fin 6) := triRot⁻¹ * triEdgeRev

private theorem triCast_rot (d : triangleMap.D) :
    triCast (triangleMap.rot d) = triRot (triCast d) := rfl

private theorem triCast_edgeRev (d : triangleMap.D) :
    triCast (triangleMap.edgeRev d) = triEdgeRev (triCast d) := rfl

private theorem triCast_facePerm (d : triangleMap.D) :
    triCast (triangleMap.facePerm d) = triFacePerm (triCast d) := by
  rw [triangleMap.facePerm_eq_rot_inv_mul_edgeRev]; rfl

private theorem triCast_facePerm_pow (n : ℕ) (d : triangleMap.D) :
    triCast ((triangleMap.facePerm ^ n) d) = (triFacePerm ^ n) (triCast d) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Perm.mul_apply, triCast_facePerm, ih, ← Perm.mul_apply, ← pow_succ']

private theorem triangleMap_rot_sq : triangleMap.rot ^ 2 = 1 := by
  have h2 : triRot ^ 2 = 1 := by ext x; fin_cases x <;> decide
  ext d; apply triCast.injective
  rw [pow_two, Perm.mul_apply, triCast_rot, triCast_rot, ← Perm.mul_apply, ← pow_two, h2,
    Perm.one_apply, Perm.one_apply]

private theorem triangleMap_facePerm_cubed : triangleMap.facePerm ^ 3 = 1 := by
  have h3 : triFacePerm ^ 3 = 1 := by ext x; fin_cases x <;> decide
  ext d; apply triCast.injective
  rw [triCast_facePerm_pow, h3, Perm.one_apply, Perm.one_apply]

private theorem triangleMap_rot_sameCycle (a b : triangleMap.D) :
    triangleMap.rot.SameCycle a b ↔ a = b ∨ triangleMap.rot a = b := by
  constructor
  · rintro ⟨k, hk⟩
    have hsq : triangleMap.rot ^ (2 : ℤ) = 1 := by simpa only [zpow_ofNat] using triangleMap_rot_sq
    have hk2 : k = 2 * (k / 2) + k % 2 := (Int.mul_ediv_add_emod k 2).symm
    have hrem : (triangleMap.rot ^ (k % 2)) a = b := by
      calc (triangleMap.rot ^ (k % 2)) a
          = ((triangleMap.rot ^ (2 : ℤ)) ^ (k / 2) * triangleMap.rot ^ (k % 2)) a := by
            rw [hsq, one_zpow, one_mul]
        _ = (triangleMap.rot ^ k) a := by rw [← zpow_mul, ← zpow_add, ← hk2]
        _ = b := hk
    rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h0 | h1
    · rw [h0, zpow_zero, Perm.one_apply] at hrem; exact Or.inl hrem
    · rw [h1, zpow_one] at hrem; exact Or.inr hrem
  · rintro (rfl | rfl)
    · exact SameCycle.refl _ _
    · exact ⟨1, by simp⟩

/-- `triangleMap` is a simple ribbon graph (`3` vertices, `3` edges, no loops or parallel
edges). -/
theorem isSimple_triangleMap : triangleMap.IsSimple := by
  rw [triangleMap.isSimple_iff]; refine ⟨fun d hd ↦ ?_, fun d₁ d₂ h1 h2 ↦ ?_⟩
  · have hsc := (triangleMap_rot_sameCycle d (triangleMap.edgeRev d)).mp
      (triangleMap.vertexOf_eq_vertexOf_iff.mp hd)
    have hcast : triCast d = triEdgeRev (triCast d) ∨
        triRot (triCast d) = triEdgeRev (triCast d) := by
      rcases hsc with h | h
      · exact Or.inl ((congrArg triCast h).trans (triCast_edgeRev d))
      · exact Or.inr (((triCast_rot d).symm.trans (congrArg triCast h)).trans (triCast_edgeRev d))
    exact (by decide : ∀ x : Fin 6, x ≠ triEdgeRev x ∧ triRot x ≠ triEdgeRev x) (triCast d)
      |>.elim (fun h1 h2 ↦ hcast.elim h1 h2)
  · have hsc1 := (triangleMap_rot_sameCycle d₁ d₂).mp (triangleMap.vertexOf_eq_vertexOf_iff.mp h1)
    have hsc2 := (triangleMap_rot_sameCycle (triangleMap.edgeRev d₁) (triangleMap.edgeRev d₂)).mp
      (triangleMap.vertexOf_eq_vertexOf_iff.mp h2)
    have hc1 : triCast d₁ = triCast d₂ ∨ triRot (triCast d₁) = triCast d₂ := by
      rcases hsc1 with h | h
      · exact Or.inl (congrArg triCast h)
      · exact Or.inr ((triCast_rot d₁).symm.trans (congrArg triCast h))
    have hc2 : triEdgeRev (triCast d₁) = triEdgeRev (triCast d₂) ∨
        triRot (triEdgeRev (triCast d₁)) = triEdgeRev (triCast d₂) := by
      rcases hsc2 with h | h
      · exact Or.inl ((triCast_edgeRev d₁).symm.trans
          ((congrArg triCast h).trans (triCast_edgeRev d₂)))
      · exact Or.inr (((congrArg triRot (triCast_edgeRev d₁)).symm.trans
          ((triCast_rot _).symm.trans (congrArg triCast h))).trans (triCast_edgeRev d₂))
    exact triCast.injective ((by decide : ∀ a b : Fin 6, (a = b ∨ triRot a = b) →
      (triEdgeRev a = triEdgeRev b ∨ triRot (triEdgeRev a) = triEdgeRev b) → a = b)
      (triCast d₁) (triCast d₂) hc1 hc2)

/-- `triangleMap` is a triangulation (both faces have degree `3`). -/
theorem isTriangulation_triangleMap : triangleMap.IsTriangulation := by
  rw [triangleMap.isTriangulation_iff]; intro f; obtain ⟨d, rfl⟩ := triangleMap.faceOf_surjective f
  rw [triangleMap.faceDegree_faceOf_eq_minimalPeriod]
  have hdvd : Function.minimalPeriod triangleMap.facePerm d ∣ 3 :=
    Function.IsPeriodicPt.minimalPeriod_dvd <| by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow, triangleMap_facePerm_cubed,
        Perm.one_apply]
  have hne1 : Function.minimalPeriod triangleMap.facePerm d ≠ 1 := fun h1 ↦ by
    rw [Function.minimalPeriod_eq_one_iff_isFixedPt] at h1
    exact (by decide : ∀ x : Fin 6, triFacePerm x ≠ x) (triCast d)
      ((triCast_facePerm d).symm.trans (congrArg triCast h1))
  exact ((Nat.dvd_prime Nat.prime_three).mp hdvd).resolve_left hne1

private theorem triangleMap_faceCount : triangleMap.faceCount = 2 := by
  have hsum := triangleMap.sum_faceDegree
  have hdeg3 : ∀ f : triangleMap.Face, triangleMap.faceDegree f = 3 :=
    triangleMap.isTriangulation_iff.mp isTriangulation_triangleMap
  simp_rw [hdeg3, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← triangleMap.faceCount_def,
    card_D_triangleMap] at hsum; omega

/-- `triangleMap` is planar (`3` vertices, `3` edges, `2` faces, Euler characteristic `2`). -/
theorem isPlanar_triangleMap : triangleMap.IsPlanar := by
  rw [triangleMap.isPlanar_iff_eulerChar_eq_two]; refine ⟨isConnected_triangleMap, ?_⟩
  have hE : triangleMap.edgeCount = 3 := by
    have h := triangleMap.two_mul_edgeCount; rw [card_D_triangleMap] at h; omega
  have hV : triangleMap.vertexCount = 3 := by
    have hsum := triangleMap.sum_vertexDegree
    have hdeg2 (v : triangleMap.Vertex) : triangleMap.vertexDegree v = 2 := by
      obtain ⟨d, rfl⟩ := triangleMap.vertexOf_surjective v
      rw [triangleMap.vertexDegree_vertexOf_eq_minimalPeriod]
      have hdvd : Function.minimalPeriod triangleMap.rot d ∣ 2 :=
        Function.IsPeriodicPt.minimalPeriod_dvd <| by
          rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow, triangleMap_rot_sq,
            Perm.one_apply]
      have hne1 : Function.minimalPeriod triangleMap.rot d ≠ 1 := fun h1 ↦ by
        rw [Function.minimalPeriod_eq_one_iff_isFixedPt] at h1
        exact (by decide : ∀ x : Fin 6, triRot x ≠ x) (triCast d)
          ((triCast_rot d).symm.trans (congrArg triCast h1))
      exact ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left hne1
    simp_rw [hdeg2, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← triangleMap.vertexCount_def,
      card_D_triangleMap] at hsum; omega
  rw [triangleMap.eulerChar_def, hV, hE, triangleMap_faceCount]; rfl

/-- `triangleMap` has `heawoodSpinCount = 2`. -/
theorem heawoodSpinCount_triangleMap : triangleMap.heawoodSpinCount = 2 := by
  let f₀ := triangleMap.faceOf (triCast.symm 0); let f₁ := triangleMap.faceOf (triCast.symm 1)
  have hpow_face (n : ℕ) (d : triangleMap.D) :
      triangleMap.faceOf ((triangleMap.facePerm ^ n) d) = triangleMap.faceOf d :=
    (triangleMap.faceOf_eq_faceOf_iff.mpr ⟨(n : ℤ), by simp⟩).symm
  have hf_cases (f : triangleMap.Face) : f = f₀ ∨ f = f₁ := by
    obtain ⟨d, rfl⟩ := triangleMap.faceOf_surjective f
    obtain ⟨i, hi⟩ := (by decide : ∀ x : Fin 6,
      ∃ i : Fin 3, (triFacePerm ^ i.val) 0 = x ∨ (triFacePerm ^ i.val) 1 = x) (triCast d)
    rcases hi with h0 | h1
    · have hd : (triangleMap.facePerm ^ i.val) (triCast.symm 0) = d :=
        triCast.injective (by rw [triCast_facePerm_pow, triCast.apply_symm_apply, h0])
      exact Or.inl (by rw [← hd, hpow_face])
    · have hd : (triangleMap.facePerm ^ i.val) (triCast.symm 1) = d :=
        triCast.injective (by rw [triCast_facePerm_pow, triCast.apply_symm_apply, h1])
      exact Or.inr (by rw [← hd, hpow_face])
  have hf_ne : f₀ ≠ f₁ := fun h ↦ by
    have hsub : Subsingleton triangleMap.Face := ⟨fun a b ↦ by
      rcases hf_cases a with rfl | rfl <;> rcases hf_cases b with rfl | rfl <;> simp [h]⟩
    have hle1 : triangleMap.faceCount ≤ 1 := by
      rw [triangleMap.faceCount_def]; exact Fintype.card_le_one_iff_subsingleton.mpr hsub
    have hfc := triangleMap_faceCount; omega
  have hinc_all (v : triangleMap.Vertex) : triangleMap.incidentFaces v = {f₀, f₁} := by
    obtain ⟨d, rfl⟩ := triangleMap.vertexOf_surjective v
    obtain ⟨i, j, h0, h1⟩ := (by decide : ∀ x : Fin 6, ∃ i j : Fin 3,
      ((triFacePerm ^ i.val) 0 = x ∨ triRot x = (triFacePerm ^ i.val) 0) ∧
      ((triFacePerm ^ j.val) 1 = x ∨ triRot x = (triFacePerm ^ j.val) 1)) (triCast d)
    have hmem (k : ℕ) (a : Fin 6)
        (hk : (triFacePerm ^ k) a = triCast d ∨ triRot (triCast d) = (triFacePerm ^ k) a) :
        ∃ d' : triangleMap.D, triangleMap.vertexOf d' = triangleMap.vertexOf d ∧
          triangleMap.faceOf d' = triangleMap.faceOf (triCast.symm a) := by
      let d' := (triangleMap.facePerm ^ k) (triCast.symm a)
      refine ⟨d', ?_, hpow_face k (triCast.symm a)⟩
      rcases hk with h | h
      · have heq : d' = d :=
          triCast.injective (by rw [triCast_facePerm_pow, triCast.apply_symm_apply, h])
        rw [heq]
      · have heq : triangleMap.rot d = d' := triCast.injective (by
          rw [triCast_rot, triCast_facePerm_pow, triCast.apply_symm_apply, h])
        rw [← heq, triangleMap.vertexOf_rot]
    obtain ⟨d₀, hv0, hf0⟩ := hmem i.val 0 h0; obtain ⟨d₁, hv1, hf1⟩ := hmem j.val 1 h1
    ext f; simp only [mem_incidentFaces, mem_insert, mem_singleton]
    refine ⟨fun ⟨_, _, hf⟩ ↦ hf ▸ hf_cases _, fun h ↦ ?_⟩
    rcases h with rfl | rfl <;> [exact ⟨d₀, hv0, hf0⟩; exact ⟨d₁, hv1, hf1⟩]
  have hspin_iff (σ : triangleMap.Face → (ZMod 3)ˣ) :
      triangleMap.IsHeawoodSpin σ ↔ σ f₁ = -σ f₀ := by
    rw [triangleMap.isHeawoodSpin_iff]
    refine ⟨fun h ↦ Units.ext ?_, fun h v ↦ by
        rw [hinc_all, Finset.sum_pair hf_ne, h, Units.val_neg, add_neg_cancel]⟩
    have hv := h (triangleMap.vertexOf (triCast.symm 0))
    rw [hinc_all, Finset.sum_pair hf_ne] at hv; rw [Units.val_neg]
    exact eq_neg_of_add_eq_zero_right hv
  let eSpin : {σ : triangleMap.Face → (ZMod 3)ˣ // triangleMap.IsHeawoodSpin σ} ≃ (ZMod 3)ˣ :=
    { toFun := fun ⟨σ, _⟩ ↦ σ f₀
      invFun := fun u ↦ ⟨fun f ↦ if f = f₀ then u else -u,
        (hspin_iff _).mpr (by simp [hf_ne.symm])⟩
      left_inv := fun ⟨σ, hσ⟩ ↦ Subtype.ext <| funext fun f ↦ by
        rcases hf_cases f with rfl | rfl <;> simp [hf_ne.symm, (hspin_iff σ).mp hσ]
      right_inv := fun _ ↦ by simp }
  let eUnit : (ZMod 3)ˣ ≃ Bool :=
    { toFun := fun u ↦ decide (u = 1), invFun := fun b ↦ if b then 1 else -1
      left_inv := fun u ↦ by
        rcases zmod3_unit_eq_one_or_neg_one u with rfl | rfl <;>
          simp [show (-1 : (ZMod 3)ˣ) ≠ 1 by decide]
      right_inv := fun b ↦ by cases b <;> simp [show (-1 : (ZMod 3)ˣ) ≠ 1 by decide] }
  rw [triangleMap.heawoodSpinCount_def, Nat.card_congr eSpin, Nat.card_congr eUnit,
    Nat.card_eq_fintype_card, Fintype.card_bool]

/-- `triangleMap` has `taitCount = 6`, matching Heawood's `3 * 2 = 6` formula. -/
theorem taitCount_triangleMap : triangleMap.taitCount = 6 := by
  rw [isPlanar_triangleMap.taitCount_eq_three_mul_heawoodSpinCount isSimple_triangleMap
    isTriangulation_triangleMap, heawoodSpinCount_triangleMap]

/-- Sharpness witness for planar `1`-cocycle exactness: on `torusBouquet`, there exists an
antisymmetric `1`-cocycle with zero face circulation that is not a vertex coboundary. -/
theorem exists_cocycle_torusBouquet_not_exact :
    ∃ η : torusBouquet.D → ℤ, (∀ d : torusBouquet.D, η (torusBouquet.edgeRev d) = -η d) ∧
      (∀ f : torusBouquet.Face, ∑ d ∈ Finset.univ.filter
        (fun d : torusBouquet.D ↦ torusBouquet.faceOf d = f), η d = 0) ∧
      ¬ ∃ Φ : torusBouquet.Vertex → ℤ, ∀ d : torusBouquet.D,
        η d = Φ (torusBouquet.vertexOf (torusBouquet.edgeRev d)) - Φ (torusBouquet.vertexOf d) := by
  let e : torusBouquet.D ≃ Fin 4 := ⟨fun x ↦ x, fun x ↦ x, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let ε : Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  let η₀ : Fin 4 → ℤ := fun x ↦ if x = 0 then 1 else if x = 2 then -1 else 0
  let η : torusBouquet.D → ℤ := fun d ↦ η₀ (e d)
  have hsubF : Subsingleton torusBouquet.Face := Fintype.card_le_one_iff_subsingleton.mp
    (by rw [← torusBouquet.faceCount_def, faceCount_torusBouquet])
  have hsubV : Subsingleton torusBouquet.Vertex := Fintype.card_le_one_iff_subsingleton.mp
    (by rw [← torusBouquet.vertexCount_def, vertexCount_torusBouquet])
  refine ⟨η, fun d ↦ (by rfl : e (torusBouquet.edgeRev d) = ε (e d)) ▸
      (by decide : ∀ x : Fin 4, η₀ (ε x) = -η₀ x) (e d), fun f ↦ ?_, ?_⟩
  · have hfilt : Finset.univ.filter (fun d : torusBouquet.D ↦ torusBouquet.faceOf d = f) =
        Finset.univ := by ext d; simp [Subsingleton.elim (torusBouquet.faceOf d) f]
    rw [hfilt, Fintype.sum_equiv e _ _ (fun _ ↦ rfl)]; decide
  · rintro ⟨Φ, hΦ⟩
    have h0 := hΦ (e.symm 0)
    rw [Subsingleton.elim (torusBouquet.vertexOf (torusBouquet.edgeRev (e.symm 0)))
      (torusBouquet.vertexOf (e.symm 0)), sub_self] at h0
    have hη0 : η (e.symm 0) = 1 := by simp [η, η₀]
    omega

end Witnesses

end PaperLib.RibbonGraph
