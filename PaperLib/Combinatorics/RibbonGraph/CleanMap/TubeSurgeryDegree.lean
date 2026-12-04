module

public import PaperLib.Combinatorics.RibbonGraph.CleanMap.TubeSurgery

import PaperLib.Combinatorics.RibbonGraph.CleanMap.Subdivision
import Mathlib.Tactic.FinCases

/-!
# Tube Surgery Vertex-Degree Formula, Wall Faces, and Outside-Face Preservation

Extends the prism-handle (`PaperLib.RibbonGraph.tubeSurgery`) API with a general vertex-degree
formula valid even when the boundary vertices of the two cut triangles coincide, together with
explicit triangle and vertex-incidence specifications for the six newly created prism wall faces and
preservation of outside triangular faces.

## Main declarations

* `PaperLib.RibbonGraph.mem_faceTri_iff_exists`: characterizes membership in a triangular face
  `M.faceOf a₀` by `∃ i : Fin 3, x = (M.facePerm ^ i.1) a₀`.
* `PaperLib.RibbonGraph.tubeSurgery_degree_formula`: proves vertex-count preservation, base-dart
  surjectivity and injectivity on vertices, and the general `+2`-per-incidence vertex-degree formula
  on `M.tubeSurgery a₀ b₀ hne ha hb` without requiring boundary vertices to be pairwise distinct.
* `PaperLib.RibbonGraph.tubeSurgery_wall`: establishes face disjointness, triangularity, and exact
  boundary vertices for the `k`-th upper and lower wall faces `Sum.inl ((M.facePerm ^ k.1) a₀)`
  and `Sum.inl ((M.facePerm ^ k.1) b₀)` of `M.tubeSurgery a₀ b₀ hne ha hb`.
* `PaperLib.RibbonGraph.tubeSurgery_outside_face`: proves that any third triangular face
  `M.faceOf c₀` distinct from `M.faceOf a₀` and `M.faceOf b₀` remains a triangular face in
  `M.tubeSurgery a₀ b₀ hne ha hb`, with unchanged `facePerm` powers and preserved face distinctness.
-/

public section

universe u

namespace PaperLib.RibbonGraph
open TauCeti

section TubeDegreeAndWall

private theorem sameCycle_iff_exists_nat_pow {α : Type*} [Finite α]
    (σ : Equiv.Perm α) (x y : α) : σ.SameCycle x y ↔ ∃ k : ℕ, (σ ^ k) x = y := by
  have _ := Fintype.ofFinite α
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨k, hk⟩⟩
  have hpos : 0 < orderOf σ := orderOf_pos σ
  refine ⟨(n % (orderOf σ : ℤ)).toNat, ?_⟩
  rw [← hn, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg n (by positivity))]
  conv_rhs => rw [← Int.emod_add_mul_ediv n (orderOf σ : ℤ), zpow_add, zpow_mul,
    zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]

private theorem perm_sameCycle_invariant {α β : Type*} [Finite α] (σ : Equiv.Perm α)
    (f : α → β) (hstep : ∀ x, f (σ x) = f x) {x y : α} (hsc : σ.SameCycle x y) : f x = f y := by
  obtain ⟨k, rfl⟩ := (sameCycle_iff_exists_nat_pow σ x y).mp hsc
  clear hsc
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]

private noncomputable def vertexEquivOf (N : RibbonGraph.{u}) {β : Type*} (f : N.D → β)
    (hstep : ∀ d, f (N.rot d) = f d) (hinj : ∀ d₁ d₂, f d₁ = f d₂ → N.rot.SameCycle d₁ d₂)
    (hsurj : Function.Surjective f) : N.Vertex ≃ β :=
  Equiv.ofBijective (Quotient.lift f fun _ _ ↦ perm_sameCycle_invariant N.rot f hstep)
    ⟨fun q₁ q₂ hEq ↦ by
      obtain ⟨d₁, rfl⟩ := N.vertexOf_surjective q₁
      obtain ⟨d₂, rfl⟩ := N.vertexOf_surjective q₂
      exact N.vertexOf_eq_vertexOf_iff.mpr (hinj d₁ d₂ hEq),
     fun b ↦ by obtain ⟨d, rfl⟩ := hsurj b; exact ⟨N.vertexOf d, rfl⟩⟩

private theorem minimalPeriod_eq_three_of_cycle {N : RibbonGraph.{u}} {x y z : N.D}
    (hxy : x ≠ y) (hxz : x ≠ z) (h1 : N.facePerm x = y) (h2 : N.facePerm y = z)
    (h3 : N.facePerm z = x) : N.faceDegree (N.faceOf x) = 3 := by
  rw [N.faceDegree_faceOf_eq_minimalPeriod]
  have hle := (show Function.IsPeriodicPt N.facePerm 3 x by
    simp [Function.IsPeriodicPt, Function.IsFixedPt, h1, h2, h3]).minimalPeriod_le (by omega)
  have hpos := (N.faceDegree_faceOf_eq_minimalPeriod x) ▸ N.faceDegree_pos (N.faceOf x)
  have hit := Function.iterate_minimalPeriod (f := N.facePerm) (x := x)
  by_contra hne
  have hm : Function.minimalPeriod N.facePerm x = 1 ∨
      Function.minimalPeriod N.facePerm x = 2 := by omega
  rcases hm with h | h <;> rw [h] at hit
  · exact hxy (h1.symm.trans hit).symm
  · exact hxz (by simp [h1, h2] at hit; exact hit.symm)

private theorem card_filter_sum {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (f : α ⊕ β → γ) (t : γ) :
    (Finset.univ.filter fun d : α ⊕ β ↦ f d = t).card =
      (Finset.univ.filter fun x : α ↦ f (Sum.inl x) = t).card +
        (Finset.univ.filter fun y : β ↦ f (Sum.inr y) = t).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_sum]
  exact Fintype.card_congr
    { toFun := fun | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x, hx⟩ | ⟨Sum.inr y, hy⟩ => Sum.inr ⟨y, hy⟩
      invFun := fun | Sum.inl ⟨x, hx⟩ => ⟨Sum.inl x, hx⟩ | Sum.inr ⟨y, hy⟩ => ⟨Sum.inr y, hy⟩
      left_inv := fun ⟨d, _⟩ ↦ by cases d <;> rfl
      right_inv := fun s ↦ by rcases s with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }

/-- Membership in a triangular face `M.faceOf a₀` is equivalent to being one of the three face
iterates `(M.facePerm ^ i.1) a₀` for `i : Fin 3`. -/
theorem mem_faceTri_iff_exists {M : RibbonGraph.{u}} {a₀ : M.D}
    (ha : M.faceDegree (M.faceOf a₀) = 3) (x : M.D) :
    M.faceOf x = M.faceOf a₀ ↔ ∃ i : Fin 3, x = (M.facePerm ^ i.1) a₀ := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ (M.faceOf_eq_faceOf_iff.mpr ⟨i.1, rfl⟩).symm⟩
  obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow M.facePerm a₀ x).mp
    (M.faceOf_eq_faceOf_iff.mp h.symm)
  have h3 : (M.facePerm ^ 3) a₀ = a₀ := by
    have hp := Function.iterate_minimalPeriod (f := M.facePerm) (x := a₀)
    rwa [← M.faceDegree_faceOf_eq_minimalPeriod, ha] at hp
  have hdiv (q : ℕ) : (M.facePerm ^ (3 * q)) a₀ = a₀ := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, h3, ih]
  refine ⟨⟨k % 3, Nat.mod_lt k (by omega)⟩, ?_⟩
  dsimp only
  rw [← hk]
  conv_lhs => rw [← Nat.mod_add_div k 3, pow_add, Equiv.Perm.mul_apply, hdiv (k / 3)]

/-- General vertex-count preservation, base-dart vertex identification, and exact vertex-degree
formula for `M.tubeSurgery a₀ b₀ hne ha hb`, without requiring the six vertices of `M.faceOf a₀`
and `M.faceOf b₀` to be distinct: each incidence of `M.vertexOf d` among the three corners of
`a₀` and the three corners of `b₀` increases the degree of `N.vertexOf (Sum.inl d)` by `2`. -/
theorem tubeSurgery_degree_formula {M : RibbonGraph.{u}} {a₀ b₀ : M.D}
    (hne : M.faceOf a₀ ≠ M.faceOf b₀) (ha : M.faceDegree (M.faceOf a₀) = 3)
    (hb : M.faceDegree (M.faceOf b₀) = 3) :
    let N := M.tubeSurgery a₀ b₀ hne ha hb
    N.vertexCount = M.vertexCount ∧
      (∀ v : N.Vertex, ∃ d : M.D, v = N.vertexOf (Sum.inl d)) ∧
      (∀ x y : M.D, N.vertexOf (Sum.inl x) = N.vertexOf (Sum.inl y) ↔
        M.vertexOf x = M.vertexOf y) ∧
      (∀ d : M.D, N.vertexDegree (N.vertexOf (Sum.inl d)) = M.vertexDegree (M.vertexOf d) +
        2 * (Finset.univ.filter fun i : Fin 3 ↦
          M.vertexOf ((M.facePerm ^ i.1) a₀) = M.vertexOf d).card +
        2 * (Finset.univ.filter fun j : Fin 3 ↦
          M.vertexOf ((M.facePerm ^ j.1) b₀) = M.vertexOf d).card) := by
  dsimp only
  let N := M.tubeSurgery a₀ b₀ hne ha hb
  let inlN (d : M.D) : N.D := Sum.inl d
  let toV : N.D → M.Vertex
    | Sum.inl d => M.vertexOf d
    | Sum.inr (0, k) => M.vertexOf ((M.facePerm ^ (k + 1).1) a₀)
    | Sum.inr (1, k) => M.vertexOf ((M.facePerm ^ (-k).1) b₀)
    | Sum.inr (2, k) => M.vertexOf ((M.facePerm ^ (k + 1).1) b₀)
    | Sum.inr (3, k) => M.vertexOf ((M.facePerm ^ (-k).1) a₀)
  have htoV_rot : ∀ x : N.D, toV (N.rot x) = toV x := by
    rintro (d | ⟨t, k⟩)
    · by_cases ha' : M.faceOf d = M.faceOf a₀
      · obtain ⟨i, rfl⟩ := (mem_faceTri_iff_exists ha d).mp ha'
        dsimp only [N]; rw [M.rot_tubeSurgery_a]; simp [toV]
      by_cases hb' : M.faceOf d = M.faceOf b₀
      · obtain ⟨j, rfl⟩ := (mem_faceTri_iff_exists hb d).mp hb'
        dsimp only [N]; rw [M.rot_tubeSurgery_b]; simp [toV]
      dsimp only [N]; rw [M.rot_tubeSurgery_inl_ne ha' hb']; exact M.vertexOf_rot d
    · fin_cases t <;> (dsimp only [N]; rw [M.rot_tubeSurgery_inr]) <;> simp [toV, M.vertexOf_rot]
  have hsc_inl (d₁ d₂ : M.D) (hsc : M.rot.SameCycle d₁ d₂) :
      N.rot.SameCycle (inlN d₁) (inlN d₂) := by
    obtain ⟨k, rfl⟩ := (sameCycle_iff_exists_nat_pow M.rot d₁ d₂).mp hsc
    clear hsc; induction k with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      obtain ⟨m, hm⟩ := M.exists_pow_rot_tubeSurgery_inl (hne := hne) (ha := ha) (hb := hb)
        ((M.rot ^ k) d₁)
      exact ih.trans ⟨m, by rw [zpow_natCast]; exact hm⟩
  have hred : ∀ x : N.D, ∃ d : M.D, N.rot.SameCycle x (inlN d) ∧ toV x = M.vertexOf d := by
    rintro (d | ⟨t, k⟩)
    · exact ⟨d, Equiv.Perm.SameCycle.refl _ _, rfl⟩
    · fin_cases t
      · exact ⟨_, ⟨1, by rw [zpow_one]; dsimp only [N]; exact M.rot_tubeSurgery_inr 0 k⟩,
          by dsimp only [toV]; rw [M.vertexOf_rot]⟩
      · have hrb : N.rot (inlN ((M.facePerm ^ (-k).1) b₀)) = Sum.inr (1, k) := by
          dsimp only [N, inlN]
          simpa using M.rot_tubeSurgery_b (hne := hne) (ha := ha) (hb := hb) (-k)
        exact ⟨_, Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one]; simpa using hrb⟩, rfl⟩
      · exact ⟨_, ⟨1, by rw [zpow_one]; dsimp only [N]; exact M.rot_tubeSurgery_inr 2 k⟩,
          by dsimp only [toV]; rw [M.vertexOf_rot]⟩
      · have hra : N.rot (inlN ((M.facePerm ^ (-k).1) a₀)) = Sum.inr (3, k) := by
          dsimp only [N, inlN]
          simpa using M.rot_tubeSurgery_a (hne := hne) (ha := ha) (hb := hb) (-k)
        exact ⟨_, Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one]; simpa using hra⟩, rfl⟩
  let e : N.Vertex ≃ M.Vertex := vertexEquivOf N toV htoV_rot
    (fun x₁ x₂ hEq ↦ by
      obtain ⟨d₁, h1, hv1⟩ := hred x₁; obtain ⟨d₂, h2, hv2⟩ := hred x₂
      exact (h1.trans (hsc_inl d₁ d₂ (M.vertexOf_eq_vertexOf_iff.mp
        (hv1.symm.trans (hEq.trans hv2))))).trans h2.symm)
    (fun v ↦ by obtain ⟨d, rfl⟩ := M.vertexOf_surjective v; exact ⟨inlN d, rfl⟩)
  have he_inl (d : M.D) : e (N.vertexOf (inlN d)) = M.vertexOf d := rfl
  have hV : N.vertexCount = M.vertexCount := by
    rw [N.vertexCount_def, M.vertexCount_def, Fintype.card_congr e]
  have hsurj (v : N.Vertex) : ∃ d : M.D, v = N.vertexOf (inlN d) := by
    obtain ⟨d, hd⟩ := M.vertexOf_surjective (e v)
    exact ⟨d, e.injective hd.symm⟩
  have hinj_inl (x y : M.D) : N.vertexOf (inlN x) = N.vertexOf (inlN y) ↔
      M.vertexOf x = M.vertexOf y :=
    ⟨fun h ↦ by simpa [he_inl] using congrArg e h, fun h ↦ e.injective h⟩
  refine ⟨hV, hsurj, hinj_inl, fun d ↦ ?_⟩
  have hfilt : (Finset.univ.filter fun x : N.D ↦ N.vertexOf x = N.vertexOf (inlN d)) =
      Finset.univ.filter fun x : N.D ↦ toV x = M.vertexOf d := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ by change e (N.vertexOf x) = e (N.vertexOf (inlN d)); rw [h],
      fun h ↦ e.injective h⟩
  have hsum := card_filter_sum (fun x : M.D ⊕ Fin 4 × Fin 3 ↦ toV x) (M.vertexOf d)
  rw [N.vertexDegree_def, M.vertexDegree_def, hfilt]
  change (Finset.univ.filter fun x : M.D ⊕ Fin 4 × Fin 3 ↦ toV x = M.vertexOf d).card = _
  rw [hsum]
  let SA := {i : Fin 3 // M.vertexOf ((M.facePerm ^ i.1) a₀) = M.vertexOf d}
  let SB := {j : Fin 3 // M.vertexOf ((M.facePerm ^ j.1) b₀) = M.vertexOf d}
  let eP : {p : Fin 4 × Fin 3 // toV (Sum.inr p) = M.vertexOf d} ≃ (SA ⊕ SA) ⊕ (SB ⊕ SB) :=
    { toFun := fun
        | ⟨(0, k), h⟩ => Sum.inl (Sum.inl ⟨k + 1, h⟩)
        | ⟨(3, k), h⟩ => Sum.inl (Sum.inr ⟨-k, h⟩)
        | ⟨(1, k), h⟩ => Sum.inr (Sum.inl ⟨-k, h⟩)
        | ⟨(2, k), h⟩ => Sum.inr (Sum.inr ⟨k + 1, h⟩)
      invFun := fun
        | Sum.inl (Sum.inl ⟨i, h⟩) => ⟨(0, i - 1), by simpa [toV] using h⟩
        | Sum.inl (Sum.inr ⟨i, h⟩) => ⟨(3, -i), by simpa [toV] using h⟩
        | Sum.inr (Sum.inl ⟨j, h⟩) => ⟨(1, -j), by simpa [toV] using h⟩
        | Sum.inr (Sum.inr ⟨j, h⟩) => ⟨(2, j - 1), by simpa [toV] using h⟩
      left_inv := fun ⟨⟨t, k⟩, h⟩ ↦ by fin_cases t <;> simp
      right_inv := by rintro ((⟨i, hi⟩ | ⟨i, hi⟩) | (⟨j, hj⟩ | ⟨j, hj⟩)) <;> simp }
  have hcard : (Finset.univ.filter fun p : Fin 4 × Fin 3 ↦ toV (Sum.inr p) = M.vertexOf d).card =
      2 * (Finset.univ.filter fun i : Fin 3 ↦
        M.vertexOf ((M.facePerm ^ i.1) a₀) = M.vertexOf d).card +
      2 * (Finset.univ.filter fun j : Fin 3 ↦
        M.vertexOf ((M.facePerm ^ j.1) b₀) = M.vertexOf d).card := by
    rw [← Fintype.card_subtype, Fintype.card_congr eP, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_sum, Fintype.card_subtype, Fintype.card_subtype]; omega
  rw [hcard]; ring

/-- In `M.tubeSurgery a₀ b₀ hne ha hb`, for each `k : Fin 3`, the upper wall face represented by
`Sum.inl ((M.facePerm ^ k.1) a₀)` and the lower wall face represented by
`Sum.inl ((M.facePerm ^ k.1) b₀)` are distinct triangular faces with explicitly determined
boundary vertices. -/
theorem tubeSurgery_wall {M : RibbonGraph.{u}} {a₀ b₀ : M.D}
    (hne : M.faceOf a₀ ≠ M.faceOf b₀) (ha : M.faceDegree (M.faceOf a₀) = 3)
    (hb : M.faceDegree (M.faceOf b₀) = 3) (k : Fin 3) :
    let N := M.tubeSurgery a₀ b₀ hne ha hb
    let a' : N.D := Sum.inl ((M.facePerm ^ k.1) a₀)
    let b' : N.D := Sum.inl ((M.facePerm ^ k.1) b₀)
    N.faceOf a' ≠ N.faceOf b' ∧ N.faceDegree (N.faceOf a') = 3 ∧
      N.faceDegree (N.faceOf b') = 3 ∧
      (N.vertexOf ((N.facePerm ^ 0) a') = N.vertexOf (Sum.inl ((M.facePerm ^ k.1) a₀)) ∧
        N.vertexOf ((N.facePerm ^ 1) a') = N.vertexOf (Sum.inl ((M.facePerm ^ (k + 1).1) a₀)) ∧
        N.vertexOf ((N.facePerm ^ 2) a') = N.vertexOf (Sum.inl ((M.facePerm ^ (-k).1) b₀))) ∧
      (N.vertexOf ((N.facePerm ^ 0) b') = N.vertexOf (Sum.inl ((M.facePerm ^ k.1) b₀)) ∧
        N.vertexOf ((N.facePerm ^ 1) b') = N.vertexOf (Sum.inl ((M.facePerm ^ (k + 1).1) b₀)) ∧
        N.vertexOf ((N.facePerm ^ 2) b') = N.vertexOf (Sum.inl ((M.facePerm ^ (-k).1) a₀))) := by
  dsimp only
  let N := M.tubeSurgery a₀ b₀ hne ha hb
  let a' : N.D := Sum.inl ((M.facePerm ^ k.1) a₀)
  let b' : N.D := Sum.inl ((M.facePerm ^ k.1) b₀)
  have hlr {d : M.D} {p : Fin 4 × Fin 3} : (Sum.inl d : N.D) ≠ Sum.inr p :=
    fun h ↦ Sum.inl_ne_inr h
  have hu0 : N.facePerm a' = Sum.inr (0, k) := M.facePerm_tubeSurgery_a k
  have hu1 : N.facePerm (Sum.inr (0, k)) = Sum.inr (1, k) := M.facePerm_tubeSurgery_inr 0 k
  have hu2 : N.facePerm (Sum.inr (1, k)) = a' := M.facePerm_tubeSurgery_inr 1 k
  have hl0 : N.facePerm b' = Sum.inr (2, k) := M.facePerm_tubeSurgery_b k
  have hl1 : N.facePerm (Sum.inr (2, k)) = Sum.inr (3, k) := M.facePerm_tubeSurgery_inr 2 k
  have hl2 : N.facePerm (Sum.inr (3, k)) = b' := M.facePerm_tubeSurgery_inr 3 k
  have hdeg_a' := minimalPeriod_eq_three_of_cycle hlr hlr hu0 hu1 hu2
  have hdeg_b' := minimalPeriod_eq_three_of_cycle hlr hlr hl0 hl1 hl2
  have hne' : N.faceOf a' ≠ N.faceOf b' := fun heq ↦ by
    obtain ⟨i, hi⟩ := (mem_faceTri_iff_exists hdeg_a' b').mp heq.symm
    fin_cases i
    · have hka : M.faceOf ((M.facePerm ^ k.1) a₀) = M.faceOf a₀ :=
        (M.faceOf_eq_faceOf_iff.mpr ⟨k.1, rfl⟩).symm
      have hkb : M.faceOf ((M.facePerm ^ k.1) b₀) = M.faceOf b₀ :=
        (M.faceOf_eq_faceOf_iff.mpr ⟨k.1, rfl⟩).symm
      exact hne (hka ▸ hkb ▸ congrArg M.faceOf (Sum.inl.inj hi).symm)
    · rw [pow_one, hu0] at hi; exact hlr hi
    · rw [pow_two, Equiv.Perm.mul_apply, hu0, hu1] at hi; exact hlr hi
  have hinj := (tubeSurgery_degree_formula hne ha hb).2.2.1
  have hua1 : N.vertexOf ((N.facePerm ^ 1) a') =
      N.vertexOf (Sum.inl ((M.facePerm ^ (k + 1).1) a₀)) := by
    rw [pow_one, hu0, ← N.vertexOf_rot (Sum.inr (0, k))]
    dsimp only [N]; rw [M.rot_tubeSurgery_inr]; dsimp only
    rw [hinj]; exact M.vertexOf_rot _
  have hua2 : N.vertexOf ((N.facePerm ^ 2) a') =
      N.vertexOf (Sum.inl ((M.facePerm ^ (-k).1) b₀)) := by
    rw [pow_two, Equiv.Perm.mul_apply, hu0, hu1]
    have hr := M.rot_tubeSurgery_b (hne := hne) (ha := ha) (hb := hb) (-k)
    rw [neg_neg] at hr; exact (congrArg N.vertexOf hr.symm).trans (N.vertexOf_rot _)
  have hlb1 : N.vertexOf ((N.facePerm ^ 1) b') =
      N.vertexOf (Sum.inl ((M.facePerm ^ (k + 1).1) b₀)) := by
    rw [pow_one, hl0, ← N.vertexOf_rot (Sum.inr (2, k))]
    dsimp only [N]; rw [M.rot_tubeSurgery_inr]; dsimp only
    rw [hinj]; exact M.vertexOf_rot _
  have hlb2 : N.vertexOf ((N.facePerm ^ 2) b') =
      N.vertexOf (Sum.inl ((M.facePerm ^ (-k).1) a₀)) := by
    rw [pow_two, Equiv.Perm.mul_apply, hl0, hl1]
    have hr := M.rot_tubeSurgery_a (hne := hne) (ha := ha) (hb := hb) (-k)
    rw [neg_neg] at hr; exact (congrArg N.vertexOf hr.symm).trans (N.vertexOf_rot _)
  exact ⟨hne', hdeg_a', hdeg_b', ⟨rfl, hua1, hua2⟩, ⟨rfl, hlb1, hlb2⟩⟩

/-- Any triangular face `M.faceOf c₀` distinct from `M.faceOf a₀` and `M.faceOf b₀` persists as
a triangular face `N.faceOf (Sum.inl c₀)` in `N := M.tubeSurgery a₀ b₀ hne ha hb`, with unchanged
face iterates `Sum.inl ((M.facePerm ^ k) c₀)` and preserved face distinctness. -/
theorem tubeSurgery_outside_face {M : RibbonGraph.{u}} {a₀ b₀ c₀ : M.D}
    (hne : M.faceOf a₀ ≠ M.faceOf b₀) (ha : M.faceDegree (M.faceOf a₀) = 3)
    (hb : M.faceDegree (M.faceOf b₀) = 3)
    (hca : M.faceOf c₀ ≠ M.faceOf a₀) (hcb : M.faceOf c₀ ≠ M.faceOf b₀)
    (hc : M.faceDegree (M.faceOf c₀) = 3) :
    let N := M.tubeSurgery a₀ b₀ hne ha hb
    N.faceDegree (N.faceOf (Sum.inl c₀)) = 3 ∧
      (∀ k : ℕ, (N.facePerm ^ k) (Sum.inl c₀) = Sum.inl ((M.facePerm ^ k) c₀)) ∧
      N.faceOf (Sum.inl c₀) ≠ N.faceOf (Sum.inl a₀) ∧
      N.faceOf (Sum.inl c₀) ≠ N.faceOf (Sum.inl b₀) ∧
      (∀ d₀ : M.D, M.faceOf c₀ ≠ M.faceOf d₀ →
        N.faceOf (Sum.inl c₀) ≠ N.faceOf (Sum.inl d₀)) := by
  dsimp only
  let N := M.tubeSurgery a₀ b₀ hne ha hb
  have hpow (k : ℕ) : (N.facePerm ^ k) (Sum.inl c₀) = Sum.inl ((M.facePerm ^ k) c₀) :=
    M.facePerm_pow_tubeSurgery_inl_ne k hca hcb
  have h1 : M.facePerm c₀ ≠ c₀ := fun h ↦ by
    have := (show Function.IsPeriodicPt M.facePerm 1 c₀ from h).minimalPeriod_le (by omega)
    rw [← M.faceDegree_faceOf_eq_minimalPeriod, hc] at this; omega
  have h2 : M.facePerm (M.facePerm c₀) ≠ c₀ := fun h ↦ by
    have := (show Function.IsPeriodicPt M.facePerm 2 c₀ from h).minimalPeriod_le (by omega)
    rw [← M.faceDegree_faceOf_eq_minimalPeriod, hc] at this; omega
  have h3 : M.facePerm (M.facePerm (M.facePerm c₀)) = c₀ := by
    have hp := Function.iterate_minimalPeriod (f := M.facePerm) (x := c₀)
    rwa [← M.faceDegree_faceOf_eq_minimalPeriod, hc] at hp
  have hc1 := M.facePerm_tubeSurgery_inl_ne (hne := hne) (ha := ha) (hb := hb) hca hcb
  have hc2 : N.facePerm (Sum.inl (M.facePerm c₀)) = Sum.inl (M.facePerm (M.facePerm c₀)) :=
    M.facePerm_tubeSurgery_inl_ne
      (by rw [M.faceOf_facePerm]; exact hca) (by rw [M.faceOf_facePerm]; exact hcb)
  have hc3 : N.facePerm (Sum.inl (M.facePerm (M.facePerm c₀))) = Sum.inl c₀ := by
    rw [M.facePerm_tubeSurgery_inl_ne (by rw [M.faceOf_facePerm, M.faceOf_facePerm]; exact hca)
      (by rw [M.faceOf_facePerm, M.faceOf_facePerm]; exact hcb), h3]
  have hdeg := minimalPeriod_eq_three_of_cycle (fun h ↦ h1 (Sum.inl.inj h).symm)
    (fun h ↦ h2 (Sum.inl.inj h).symm) hc1 hc2 hc3
  have hne_of {d₀ : M.D} (hcd : M.faceOf c₀ ≠ M.faceOf d₀) :
      N.faceOf (Sum.inl c₀) ≠ N.faceOf (Sum.inl d₀) := fun heq ↦ by
    obtain ⟨i, hi⟩ := (mem_faceTri_iff_exists hdeg (Sum.inl d₀)).mp heq.symm
    rw [hpow] at hi
    exact hcd (M.faceOf_eq_faceOf_iff.mpr ⟨i.1, (Sum.inl.inj hi).symm⟩)
  exact ⟨hdeg, hpow, hne_of hca, hne_of hcb, fun d₀ hcd ↦ hne_of hcd⟩

end TubeDegreeAndWall

end PaperLib.RibbonGraph
