/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery
public import PaperLib.Computability.QueryComplexity.CompressedOracleStep

/-!
# Multi-Coordinate Compressed Oracle Runs, Collision Filtration, and Multi-Pair Readout

This module lifts the single-coordinate compressed oracle from
`PaperLib.Computability.QueryComplexity.CompressedOracleStep` to full `T`-query quantum
group-addition algorithms over `ι → Option Y` in `namespace PaperLib.Computability.QueryComplexity`.
We prove exact equivalence between uncompressed runs and uniform-function `runValue` executions,
establish the Pascal-recurrence collision-excess filtration bound
`‖projExcessGe ℓ (runComp U ψ₀ t)‖ ≤ C(t, ℓ) (6 √(T / |Y|))^ℓ`, and prove the `(2 / √|Y|)^{K - |S|}`
multi-pair readout bound across `K` disjoint pairs. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Computability.QueryComplexity.wAt`,
  `PaperLib.Computability.QueryComplexity.wList`: single-coordinate and list-indexed Householder
  compression unitaries on `ℂ^{ι → Option Y}`.
* `PaperLib.Computability.QueryComplexity.JointState`,
  `PaperLib.Computability.QueryComplexity.liftAlg`,
  `PaperLib.Computability.QueryComplexity.compQuery`,
  `PaperLib.Computability.QueryComplexity.runComp`,
  `PaperLib.Computability.QueryComplexity.idProdWList`: joint algorithm-database state space,
  lifted algorithm step, global compressed query unitary, `t`-step compressed execution, and joint
  database uncompression unitary.
* `PaperLib.Computability.QueryComplexity.projExcessGe`: orthogonal projection onto database basis
  states with `collExcess D ≥ ℓ`.
* `PaperLib.Computability.QueryComplexity.pairEndpointsList`: flat list of `2 K` endpoints of `K`
  candidate pairs in `ι × ι`.

## Main results

* `PaperLib.Computability.QueryComplexity.idProdWList_uncompress_runComp`: uncompressing all
  coordinates of `runComp U ψ₀ t` recovers `|Y|^{-|ι|/2} ∑_f |runValue addStep U ψ₀ f t⟩ ⊗ |f⟩`.
* `PaperLib.Computability.QueryComplexity.norm_projExcessGe_runComp_le`: after `t ≤ T` compressed
  queries from a unit state `ψ₀`, the projection onto `collExcess D ≥ ℓ` has norm at most
  `Nat.choose t ℓ * (6 * √(T / |Y|)) ^ ℓ`.
* `PaperLib.Computability.QueryComplexity.pairList_readout_norm_le`: uncompressing `2 K` distinct
  pair endpoints on a state whose colliding pair set is `S` scales the all-colliding readout norm by
  at most `(2 / √|Y|) ^ (K - S.card)`.

## References

* M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum Indifferentiability*
  (2019), Advances in Cryptology – CRYPTO 2019, Lecture Notes in Computer Science 11693, 239–268,
  doi:10.1007/978-3-030-26951-7_9.
* Y. Hamoudi and F. Magniez, *Quantum Time-Space Tradeoff for Finding Multiple Collisions* (2023),
  ACM Transactions on Computation Theory 15(1–2), Article 4, 1–22, doi:10.1145/3589985.

## Tags

compressed oracle, collision filtration, quantum query complexity, multi-collisions
-/

public section

open Finset Cslib.Quantum

namespace PaperLib.Computability.QueryComplexity

/-! ### 1. Coordinatewise lifting of `wLocal` over `ι` -/

/-- Householder compression `wLocal Y` applied at database coordinate `x : ι` on
`ℂ^{ι → Option Y}`. -/
noncomputable def wAt {ι Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y]
    [DecidableEq Y] [Nonempty Y] (x : ι) :
    EuclideanSpace ℂ (ι → Option Y) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι → Option Y) where
  toFun Φ := WithLp.toLp 2 fun D =>
    (wLocal Y (WithLp.toLp 2 fun d => Φ.ofLp (Function.update D x d))).ofLp (D x)
  invFun Φ := WithLp.toLp 2 fun D =>
    ((wLocal Y).symm (WithLp.toLp 2 fun d => Φ.ofLp (Function.update D x d))).ofLp (D x)
  map_add' Φ₁ Φ₂ := by
    ext D
    have : (WithLp.toLp 2 fun d => (Φ₁ + Φ₂).ofLp (Function.update D x d)) =
        (WithLp.toLp 2 fun d => Φ₁.ofLp (Function.update D x d)) +
          (WithLp.toLp 2 fun d => Φ₂.ofLp (Function.update D x d)) := by ext d; rfl
    dsimp only; rw [this, map_add]; rfl
  map_smul' c Φ := by
    ext D
    have : (WithLp.toLp 2 fun d => (c • Φ).ofLp (Function.update D x d)) =
        c • (WithLp.toLp 2 fun d => Φ.ofLp (Function.update D x d)) := by ext d; rfl
    dsimp only; rw [this, map_smul]; rfl
  left_inv Φ := by
    ext D; dsimp only
    have hslice : (WithLp.toLp 2 fun d =>
        (wLocal Y (WithLp.toLp 2 fun d' =>
          Φ.ofLp (Function.update (Function.update D x d) x d'))).ofLp
          (Function.update D x d x)) =
        wLocal Y (WithLp.toLp 2 fun d' => Φ.ofLp (Function.update D x d')) := by
      ext d; simp only [Function.update_idem, Function.update_self]
    rw [hslice]
    simpa only [Function.update_eq_self] using
      congrArg (fun u => u.ofLp (D x))
        ((wLocal Y).symm_apply_apply (WithLp.toLp 2 fun d' => Φ.ofLp (Function.update D x d')))
  right_inv Φ := by
    ext D; dsimp only
    have hslice : (WithLp.toLp 2 fun d =>
        ((wLocal Y).symm (WithLp.toLp 2 fun d' =>
          Φ.ofLp (Function.update (Function.update D x d) x d'))).ofLp
          (Function.update D x d x)) =
        (wLocal Y).symm (WithLp.toLp 2 fun d' => Φ.ofLp (Function.update D x d')) := by
      ext d; simp only [Function.update_idem, Function.update_self]
    rw [hslice]
    simpa only [Function.update_eq_self] using
      congrArg (fun u => u.ofLp (D x))
        ((wLocal Y).apply_symm_apply (WithLp.toLp 2 fun d' => Φ.ofLp (Function.update D x d')))
  norm_map' Φ := by
    let e : (ι → Option Y) ≃ ({i // i ≠ x} → Option Y) × Option Y :=
      { toFun := fun D => (fun i => D i.1, D x)
        invFun := fun ⟨D₀, d⟩ i => if h : i = x then d else D₀ ⟨i, h⟩
        left_inv := fun D => by ext i; by_cases h : i = x <;> simp [h]
        right_inv := fun ⟨D₀, d⟩ => Prod.ext (funext fun i => by simp [i.2]) (by simp) }
    have hsq : ‖(WithLp.toLp 2 fun D =>
        (wLocal Y (WithLp.toLp 2 fun d => Φ.ofLp (Function.update D x d))).ofLp (D x) :
        EuclideanSpace ℂ (ι → Option Y))‖ ^ 2 = ‖Φ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun D₀ _ => ?_
      have hupd (d d' : Option Y) :
          Function.update (e.symm (D₀, d)) x d' = e.symm (D₀, d') := by
        ext i; by_cases h : i = x <;> simp [e, h]
      have hx (d : Option Y) : e.symm (D₀, d) x = d := by simp [e]
      simp_rw [hupd, hx]
      have h := congrArg (· ^ 2)
        ((wLocal Y).norm_map (WithLp.toLp 2 fun d' => Φ.ofLp (e.symm (D₀, d'))))
      dsimp only at h
      rwa [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem wAt_comm {ι Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y]
    [DecidableEq Y] [Nonempty Y] {x₁ x₂ : ι} (hne : x₁ ≠ x₂)
    (Φ : EuclideanSpace ℂ (ι → Option Y)) :
    wAt x₁ (wAt x₂ Φ) = wAt x₂ (wAt x₁ Φ) := by
  ext D
  change (wLocal Y (WithLp.toLp 2 fun d₁ =>
    (wLocal Y (WithLp.toLp 2 fun d₂ =>
      Φ.ofLp (Function.update (Function.update D x₁ d₁) x₂ d₂))).ofLp
      (Function.update D x₁ d₁ x₂))).ofLp (D x₁) =
    (wLocal Y (WithLp.toLp 2 fun d₂ =>
    (wLocal Y (WithLp.toLp 2 fun d₁ =>
      Φ.ofLp (Function.update (Function.update D x₂ d₂) x₁ d₁))).ofLp
      (Function.update D x₂ d₂ x₁))).ofLp (D x₂)
  simp_rw [Function.update_of_ne hne.symm, Function.update_of_ne hne]
  rw [wLocal_apply_eq_inner, wLocal_apply_eq_inner]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp_rw [wLocal_apply_eq_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₂ _ => Finset.sum_congr rfl fun d₁ _ => ?_
  rw [Function.update_comm hne]
  ring

/-- Iterated application of `wAt` across a list of coordinates `l : List ι`. -/
noncomputable def wList {ι Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y]
    [DecidableEq Y] [Nonempty Y] :
    List ι → (EuclideanSpace ℂ (ι → Option Y) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι → Option Y))
  | [] => .refl ℂ _
  | x :: l => (wList l).trans (wAt x)

/-- Applying `wList` over `l₁ ++ l₂` equals applying `wList l₂` followed by `wList l₁`. -/
theorem wList_append {ι Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y]
    [DecidableEq Y] [Nonempty Y] (l₁ l₂ : List ι)
    (Φ : EuclideanSpace ℂ (ι → Option Y)) :
    wList (l₁ ++ l₂) Φ = wList l₁ (wList l₂ Φ) := by
  induction l₁ with
  | nil => rfl
  | cons z zs ih => simp only [List.cons_append, wList, LinearIsometryEquiv.trans_apply, ih]

private theorem wList_erase {ι Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y]
    [DecidableEq Y] [Nonempty Y] :
    ∀ {l : List ι}, l.Nodup → ∀ {x : ι}, x ∈ l → ∀ Φ : EuclideanSpace ℂ (ι → Option Y),
      wList l Φ = wAt x (wList (l.erase x) Φ)
  | [], _, _, hx, _ => nomatch hx
  | z :: l, hnd, x, hx, Φ => by
    obtain ⟨_, hnd_l⟩ := List.nodup_cons.mp hnd
    by_cases hxz : x = z
    · subst hxz
      simp [wList]
    · have hxl : x ∈ l := List.mem_of_ne_of_mem hxz hx
      have hbeq : (z == x) = false := beq_false_of_ne (Ne.symm hxz)
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, wList,
        LinearIsometryEquiv.trans_apply]
      rw [wList_erase hnd_l hxl, wAt_comm (Ne.symm hxz)]

private theorem wList_ket_none_apply {ι Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y]
    [DecidableEq Y] [Nonempty Y] :
    ∀ {l : List ι}, l.Nodup → ∀ D : ι → Option Y,
      (wList l (ket (fun _ => (none : Option Y)))).ofLp D =
        if (∀ i ∈ l, (D i).isSome) ∧ (∀ i ∉ l, D i = none) then
          (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ) ^ l.length
        else 0
  | [], _, D => by
    change (ket (fun _ => (none : Option Y))).ofLp D = _
    simp [ket_apply, funext_iff]
  | x :: l, hnd, D => by
    obtain ⟨hx_not, hnd_l⟩ := List.nodup_cons.mp hnd
    change (wLocal Y (WithLp.toLp 2 fun d =>
      (wList l (ket fun _ => none)).ofLp (Function.update D x d))).ofLp (D x) = _
    have hslice : (WithLp.toLp 2 fun d =>
        (wList l (ket fun _ => none)).ofLp (Function.update D x d)) =
        (if (∀ i ∈ l, (D i).isSome) ∧ (∀ i, i ≠ x → i ∉ l → D i = none) then
          (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ) ^ l.length
        else 0) • ket (none : Option Y) := by
      ext d
      rw [wList_ket_none_apply hnd_l]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
      have hcond1 : (∀ i ∈ l, (Function.update D x d i).isSome) ↔ ∀ i ∈ l, (D i).isSome := by
        refine forall₂_congr fun i hi => ?_
        rw [Function.update_of_ne (by rintro rfl; exact hx_not hi)]
      simp only [hcond1]
      by_cases hd : d = none
      · subst hd
        have hcond2 : (∀ i ∉ l, Function.update D x none i = none) ↔
            (∀ i, i ≠ x → i ∉ l → D i = none) := by
          refine ⟨fun h i hix hil => ?_, fun h i hil => ?_⟩
          · simpa [hix] using h i hil
          · by_cases hix : i = x
            · simp [hix]
            · simpa [hix] using h i hix hil
        simp [hcond2]
      · simp only [hd, ↓reduceIte]
        refine ite_eq_right_iff.mpr fun h => ?_
        exact absurd (by simpa using h.2 x hx_not) hd
    rw [hslice, map_smul, wLocal_ket_none, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    cases hDx : D x with
    | none =>
      simp only [unifSome_none, mul_zero]
      symm
      refine ite_eq_right_iff.mpr fun h => ?_
      have := h.1 x List.mem_cons_self
      simp [hDx] at this
    | some y =>
      simp only [unifSome_some]
      split_ifs with h1 h2 h2
      · rw [List.length_cons, pow_succ]
      · refine absurd ⟨fun i hi => ?_, fun i hi => ?_⟩ h2
        · rcases List.mem_cons.mp hi with rfl | hil
          · simp [hDx]
          · exact h1.1 i hil
        · simp only [List.mem_cons, not_or] at hi
          exact h1.2 i hi.1 hi.2
      · exact absurd ⟨fun i hil => h2.1 i (List.mem_cons_of_mem _ hil),
          fun i hix hil => h2.2 i (by simp [hix, hil])⟩ h1
      · exact zero_mul _

/-! ### 2. Full compressed-oracle run and collision-excess filtration -/

/-- Joint algorithm-database Hilbert space `ℂ^{(ι × Y × W) × (ι → Option Y)}`. -/
abbrev JointState (ι Y W : Type*) :=
  EuclideanSpace ℂ ((ι × Y × W) × (ι → Option Y))

/-- Lift an algorithm step isometry `u` on `ValueState ι Y W` to `JointState ι Y W` acting as the
identity on the database register. -/
noncomputable def liftAlg {ι Y W : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype W]
    (u : ValueState ι Y W →ₗᵢ[ℂ] ValueState ι Y W) :
    JointState ι Y W →ₗᵢ[ℂ] JointState ι Y W where
  toFun Ψ := WithLp.toLp 2 fun ⟨o, D⟩ => (u (WithLp.toLp 2 fun o' => Ψ.ofLp (o', D))).ofLp o
  map_add' Ψ₁ Ψ₂ := by
    ext ⟨o, D⟩
    have : (WithLp.toLp 2 fun o' => (Ψ₁ + Ψ₂).ofLp (o', D)) =
        (WithLp.toLp 2 fun o' => Ψ₁.ofLp (o', D)) +
          (WithLp.toLp 2 fun o' => Ψ₂.ofLp (o', D)) := by ext o'; rfl
    dsimp only; rw [this, map_add]; rfl
  map_smul' c Ψ := by
    ext ⟨o, D⟩
    have : (WithLp.toLp 2 fun o' => (c • Ψ).ofLp (o', D)) =
        c • (WithLp.toLp 2 fun o' => Ψ.ofLp (o', D)) := by ext o'; rfl
    dsimp only; rw [this, map_smul]; rfl
  norm_map' Ψ := by
    have hsq : ‖(WithLp.toLp 2 fun ⟨o, D⟩ =>
        (u (WithLp.toLp 2 fun o' => Ψ.ofLp (o', D))).ofLp o :
        JointState ι Y W)‖ ^ 2 = ‖Ψ‖ ^ 2 := by
      conv_lhs => rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
      conv_rhs => rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun D _ => ?_
      have h := congrArg (· ^ 2) (u.norm_map (WithLp.toLp 2 fun o' => Ψ.ofLp (o', D)))
      dsimp only at h
      rwa [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Global compressed group-addition query unitary on `JointState ι Y W`. -/
noncomputable def compQuery {ι Y W : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Y] [DecidableEq Y] [AddGroup Y] [Nonempty Y] [Fintype W] :
    JointState ι Y W ≃ₗᵢ[ℂ] JointState ι Y W where
  toFun Ψ := WithLp.toLp 2 fun ⟨⟨x, y, w⟩, D⟩ =>
    (localCompIso Y (WithLp.toLp 2 fun p : Y × Option Y =>
      Ψ.ofLp ((x, p.1, w), Function.update D x p.2))).ofLp (y, D x)
  invFun Ψ := WithLp.toLp 2 fun ⟨⟨x, y, w⟩, D⟩ =>
    ((localCompIso Y).symm (WithLp.toLp 2 fun p : Y × Option Y =>
      Ψ.ofLp ((x, p.1, w), Function.update D x p.2))).ofLp (y, D x)
  map_add' Ψ₁ Ψ₂ := by
    ext ⟨⟨x, y, w⟩, D⟩
    have : (WithLp.toLp 2 fun p : Y × Option Y =>
        (Ψ₁ + Ψ₂).ofLp ((x, p.1, w), Function.update D x p.2)) =
        (WithLp.toLp 2 fun p : Y × Option Y => Ψ₁.ofLp ((x, p.1, w), Function.update D x p.2)) +
          (WithLp.toLp 2 fun p : Y × Option Y => Ψ₂.ofLp ((x, p.1, w), Function.update D x p.2)) :=
      by ext p; rfl
    dsimp only; rw [this, map_add]; rfl
  map_smul' c Ψ := by
    ext ⟨⟨x, y, w⟩, D⟩
    have : (WithLp.toLp 2 fun p : Y × Option Y =>
        (c • Ψ).ofLp ((x, p.1, w), Function.update D x p.2)) =
        c • (WithLp.toLp 2 fun p : Y × Option Y =>
          Ψ.ofLp ((x, p.1, w), Function.update D x p.2)) := by ext p; rfl
    dsimp only; rw [this, map_smul]; rfl
  left_inv Ψ := by
    ext ⟨⟨x, y, w⟩, D⟩; dsimp only
    have hslice : (WithLp.toLp 2 fun p : Y × Option Y =>
        (localCompIso Y (WithLp.toLp 2 fun q : Y × Option Y =>
          Ψ.ofLp ((x, q.1, w), Function.update (Function.update D x p.2) x q.2))).ofLp
          (p.1, Function.update D x p.2 x)) =
        localCompIso Y (WithLp.toLp 2 fun q : Y × Option Y =>
          Ψ.ofLp ((x, q.1, w), Function.update D x q.2)) := by
      ext p; simp only [Function.update_idem, Function.update_self]
    rw [hslice]
    simpa only [Function.update_eq_self] using
      congrArg (fun u => u.ofLp (y, D x)) ((localCompIso Y).symm_apply_apply
        (WithLp.toLp 2 fun q : Y × Option Y => Ψ.ofLp ((x, q.1, w), Function.update D x q.2)))
  right_inv Ψ := by
    ext ⟨⟨x, y, w⟩, D⟩; dsimp only
    have hslice : (WithLp.toLp 2 fun p : Y × Option Y =>
        ((localCompIso Y).symm (WithLp.toLp 2 fun q : Y × Option Y =>
          Ψ.ofLp ((x, q.1, w), Function.update (Function.update D x p.2) x q.2))).ofLp
          (p.1, Function.update D x p.2 x)) =
        (localCompIso Y).symm (WithLp.toLp 2 fun q : Y × Option Y =>
          Ψ.ofLp ((x, q.1, w), Function.update D x q.2)) := by
      ext p; simp only [Function.update_idem, Function.update_self]
    rw [hslice]
    simpa only [Function.update_eq_self] using
      congrArg (fun u => u.ofLp (y, D x)) ((localCompIso Y).apply_symm_apply
        (WithLp.toLp 2 fun q : Y × Option Y => Ψ.ofLp ((x, q.1, w), Function.update D x q.2)))
  norm_map' Ψ := by
    have hsq : ‖(WithLp.toLp 2 fun ⟨⟨x, y, w⟩, D⟩ =>
        (localCompIso Y (WithLp.toLp 2 fun p : Y × Option Y =>
          Ψ.ofLp ((x, p.1, w), Function.update D x p.2))).ofLp (y, D x) :
        JointState ι Y W)‖ ^ 2 = ‖Ψ‖ ^ 2 := by
      conv_lhs => rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
      conv_rhs => rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      conv_lhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
      conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      let e : (ι → Option Y) ≃ ({i // i ≠ x} → Option Y) × Option Y :=
        { toFun := fun D => (fun i => D i.1, D x)
          invFun := fun ⟨D₀, d⟩ i => if h : i = x then d else D₀ ⟨i, h⟩
          left_inv := fun D => by ext i; by_cases h : i = x <;> simp [h]
          right_inv := fun ⟨D₀, d⟩ => Prod.ext (funext fun i => by simp [i.2]) (by simp) }
      conv_lhs => rw [Finset.sum_comm, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      conv_rhs => rw [Finset.sum_comm, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun D₀ _ => ?_
      have hupd (d d' : Option Y) :
          Function.update (e.symm (D₀, d)) x d' = e.symm (D₀, d') := by
        ext i; by_cases h : i = x <;> simp [e, h]
      have hx (d : Option Y) : e.symm (D₀, d) x = d := by simp [e]
      simp_rw [hupd, hx]
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      have h := congrArg (· ^ 2) ((localCompIso Y).norm_map
        (WithLp.toLp 2 fun p : Y × Option Y => Ψ.ofLp ((x, p.1, w), e.symm (D₀, p.2))))
      dsimp only at h
      rwa [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        Fintype.sum_prod_type] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `t`-step compressed-oracle execution starting from `ψ₀ ⊗ |fun _ => none⟩`. -/
noncomputable def runComp {ι Y W : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Y] [DecidableEq Y] [AddGroup Y] [Nonempty Y] [Fintype W]
    (U : ℕ → ValueState ι Y W →ₗᵢ[ℂ] ValueState ι Y W)
    (ψ₀ : ValueState ι Y W) : ℕ → JointState ι Y W
  | 0 => liftAlg (U 0) (prodState ψ₀ (ket fun _ => none))
  | t + 1 => liftAlg (U (t + 1)) (compQuery (runComp U ψ₀ t))

/-- Tensor product `I_{ι × Y × W} ⊗ wList l` on `JointState ι Y W`. -/
noncomputable def idProdWList {ι Y W : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype W] (l : List ι) :
    JointState ι Y W ≃ₗᵢ[ℂ] JointState ι Y W where
  toFun Ψ :=
    WithLp.toLp 2 fun ⟨o, D⟩ => (wList l (WithLp.toLp 2 fun D' => Ψ.ofLp (o, D'))).ofLp D
  invFun Ψ := WithLp.toLp 2 fun ⟨o, D⟩ =>
    ((wList l).symm (WithLp.toLp 2 fun D' => Ψ.ofLp (o, D'))).ofLp D
  map_add' Ψ₁ Ψ₂ := by
    ext ⟨o, D⟩
    have : (WithLp.toLp 2 fun D' => (Ψ₁ + Ψ₂).ofLp (o, D')) =
        (WithLp.toLp 2 fun D' => Ψ₁.ofLp (o, D')) +
          (WithLp.toLp 2 fun D' => Ψ₂.ofLp (o, D')) := by ext D'; rfl
    dsimp only; rw [this, map_add]; rfl
  map_smul' c Ψ := by
    ext ⟨o, D⟩
    have : (WithLp.toLp 2 fun D' => (c • Ψ).ofLp (o, D')) =
        c • (WithLp.toLp 2 fun D' => Ψ.ofLp (o, D')) := by ext D'; rfl
    dsimp only; rw [this, map_smul]; rfl
  left_inv Ψ := by
    ext ⟨o, D⟩
    exact congrArg (fun u => u.ofLp D)
      ((wList l).symm_apply_apply (WithLp.toLp 2 fun D' => Ψ.ofLp (o, D')))
  right_inv Ψ := by
    ext ⟨o, D⟩
    exact congrArg (fun u => u.ofLp D)
      ((wList l).apply_symm_apply (WithLp.toLp 2 fun D' => Ψ.ofLp (o, D')))
  norm_map' Ψ := by
    have hsq : ‖(WithLp.toLp 2 fun ⟨o, D⟩ =>
        (wList l (WithLp.toLp 2 fun D' => Ψ.ofLp (o, D'))).ofLp D :
        JointState ι Y W)‖ ^ 2 = ‖Ψ‖ ^ 2 := by
      conv_lhs => rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      conv_rhs => rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun o _ => ?_
      have h := congrArg (· ^ 2) ((wList l).norm_map (WithLp.toLp 2 fun D' => Ψ.ofLp (o, D')))
      dsimp only at h
      rwa [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Coordinate evaluation of `idProdWList l`. -/
theorem idProdWList_apply {ι Y W : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype W] (l : List ι)
    (Ψ : JointState ι Y W) (o : ι × Y × W) (D : ι → Option Y) :
    (idProdWList l Ψ).ofLp (o, D) =
      (wList l (WithLp.toLp 2 fun D' => Ψ.ofLp (o, D'))).ofLp D := by
  rfl

/-- **Compressed-oracle uncompression theorem**: uncompressing a duplicate-free enumeration `l` of
`ι` on `runComp U ψ₀ t` produces `|Y|^{-|ι|/2} (runValue addStep U ψ₀ f t)(o)` on every total
database `D = some ∘ f` and `0` on every partial database containing `none`. -/
theorem idProdWList_uncompress_runComp {ι Y W : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Y] [DecidableEq Y] [AddGroup Y] [Nonempty Y] [Fintype W]
    (U : ℕ → ValueState ι Y W →ₗᵢ[ℂ] ValueState ι Y W)
    (ψ₀ : ValueState ι Y W) {l : List ι} (hnd : l.Nodup) (hall : ∀ x : ι, x ∈ l) (t : ℕ) :
    ∀ (o : ι × Y × W) (D : ι → Option Y),
      (idProdWList l (runComp U ψ₀ t)).ofLp (o, D) =
        if hD : ∀ x : ι, (D x).isSome then
          ((((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ) ^ l.length) *
            (runValue addStep U ψ₀ (fun x => (D x).get (hD x)) t).ofLp o
        else 0 := by
  classical
  have hcomm_alg (u : ValueState ι Y W →ₗᵢ[ℂ] ValueState ι Y W) (Ψ : JointState ι Y W) :
      idProdWList l (liftAlg u Ψ) = liftAlg u (idProdWList l Ψ) := by
    ext ⟨o, D⟩
    have hexp (Φ : JointState ι Y W) :
        Φ = ∑ o' : ι × Y × W, ∑ D' : ι → Option Y,
          Φ.ofLp (o', D') • prodState (ket o') (ket D') := by
      ext ⟨o₁, D₁⟩
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp_rw [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        prodState_apply, ket_apply, smul_eq_mul]
      rw [Finset.sum_eq_single o₁ (fun o' _ ho' =>
        Finset.sum_eq_zero fun D' _ => by simp [Ne.symm ho']) (by simp)]
      rw [Finset.sum_eq_single D₁ (fun D' _ hD' => by simp [Ne.symm hD']) (by simp)]
      simp
    have hact : ∀ (o₀ : ι × Y × W) (D₀ : ι → Option Y),
        idProdWList l (liftAlg u (prodState (ket o₀) (ket D₀))) =
          liftAlg u (idProdWList l (prodState (ket o₀) (ket D₀))) := by
      intro o₀ D₀
      have hL : liftAlg u (prodState (ket o₀) (ket D₀)) = prodState (u (ket o₀)) (ket D₀) := by
        ext ⟨o₂, D₂⟩
        have : (WithLp.toLp 2 fun o' =>
            (prodState (ket o₀ : ValueState ι Y W) (ket D₀)).ofLp (o', D₂) : ValueState ι Y W) =
            ((ket D₀ : EuclideanSpace ℂ (ι → Option Y)).ofLp D₂) • ket o₀ := by
          ext o'; dsimp only
          rw [prodState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
        change (u (WithLp.toLp 2 fun o' =>
          (prodState (ket o₀) (ket D₀)).ofLp (o', D₂))).ofLp o₂ = _
        rw [this, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm, prodState_apply]
      have hR : idProdWList l (prodState (ket o₀) (ket D₀)) =
          prodState (ket o₀) (wList l (ket D₀)) := by
        ext ⟨o₂, D₂⟩
        have : (WithLp.toLp 2 fun D' =>
            (prodState (ket o₀ : ValueState ι Y W) (ket D₀)).ofLp (o₂, D') :
            EuclideanSpace ℂ (ι → Option Y)) =
            ((ket o₀ : ValueState ι Y W).ofLp o₂) • ket D₀ := by
          ext D'; dsimp only; rw [prodState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        rw [idProdWList_apply, this, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          prodState_apply]
      have hWL : idProdWList l (prodState (u (ket o₀)) (ket D₀)) =
          prodState (u (ket o₀)) (wList l (ket D₀)) := by
        ext ⟨o₂, D₂⟩
        have : (WithLp.toLp 2 fun D' =>
            (prodState (u (ket o₀)) (ket D₀)).ofLp (o₂, D') :
            EuclideanSpace ℂ (ι → Option Y)) =
            ((u (ket o₀)).ofLp o₂) • ket D₀ := by
          ext D'; dsimp only; rw [prodState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        rw [idProdWList_apply, this, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          prodState_apply]
      have hUR : liftAlg u (prodState (ket o₀) (wList l (ket D₀))) =
          prodState (u (ket o₀)) (wList l (ket D₀)) := by
        ext ⟨o₂, D₂⟩
        have : (WithLp.toLp 2 fun o' =>
            (prodState (ket o₀ : ValueState ι Y W) (wList l (ket D₀))).ofLp (o', D₂) :
            ValueState ι Y W) = ((wList l (ket D₀)).ofLp D₂) • ket o₀ := by
          ext o'; dsimp only
          rw [prodState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
        change (u (WithLp.toLp 2 fun o' =>
          (prodState (ket o₀) (wList l (ket D₀))).ofLp (o', D₂))).ofLp o₂ = _
        rw [this, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm, prodState_apply]
      rw [hL, hR, hWL, hUR]
    have hlin : idProdWList l (liftAlg u Ψ) = liftAlg u (idProdWList l Ψ) := by
      conv_lhs => rw [hexp Ψ]
      conv_rhs => rw [hexp Ψ]
      simp only [map_sum, map_smul, hact]
    exact congrArg (fun V => V.ofLp (o, D)) hlin
  induction t with
  | zero =>
    intro o D
    rw [runComp, hcomm_alg]
    let noneDB : ι → Option Y := fun _ => none
    have hinit : idProdWList l (prodState ψ₀ (ket noneDB)) =
        prodState ψ₀ (wList l (ket noneDB)) := by
      ext ⟨o', D'⟩
      have : (WithLp.toLp 2 fun D'' => (prodState ψ₀ (ket noneDB)).ofLp (o', D'') :
          EuclideanSpace ℂ (ι → Option Y)) = (ψ₀.ofLp o') • ket noneDB := by
        ext D''; dsimp only; rw [prodState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      rw [idProdWList_apply, this, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        prodState_apply]
    rw [hinit]
    have hfactor : (WithLp.toLp 2 fun o' =>
        (prodState ψ₀ (wList l (ket noneDB))).ofLp (o', D) : ValueState ι Y W) =
        ((wList l (ket noneDB)).ofLp D) • ψ₀ := by
      ext o'; dsimp only
      rw [prodState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    change (U 0 (WithLp.toLp 2 fun o' =>
      (prodState ψ₀ (wList l (ket noneDB))).ofLp (o', D))).ofLp o = _
    rw [hfactor, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      wList_ket_none_apply hnd D]
    have hiff : ((∀ i ∈ l, (D i).isSome) ∧ (∀ i ∉ l, D i = none)) ↔ ∀ x : ι, (D x).isSome :=
      ⟨fun h x => h.1 x (hall x), fun h => ⟨fun x _ => h x, fun x hx => absurd (hall x) hx⟩⟩
    split_ifs with h1 h2 h2
    · rw [runValue]
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · exact zero_mul _
  | succ t ih =>
    intro o D
    rw [runComp, hcomm_alg]
    have hcomp_step : ∀ (o' : ι × Y × W) (D' : ι → Option Y),
        (idProdWList l (compQuery (runComp U ψ₀ t))).ofLp (o', D') =
          if hD' : ∀ x : ι, (D' x).isSome then
            ((((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ) ^ l.length) *
              (valueOracle addStep (fun x => (D' x).get (hD' x))
                (runValue addStep U ψ₀ (fun x => (D' x).get (hD' x)) t)).ofLp o'
          else 0 := by
      rintro ⟨x, y, w⟩ D'
      set m := l.erase x
      have hx_not_m : x ∉ m := hnd.not_mem_erase
      have hpull : (idProdWList l (compQuery (runComp U ψ₀ t))).ofLp ((x, y, w), D') =
          (wLocal Y (WithLp.toLp 2 fun d =>
            (localCompIso Y (WithLp.toLp 2 fun p : Y × Option Y =>
              (wList m (WithLp.toLp 2 fun D₂ =>
                (runComp U ψ₀ t).ofLp ((x, p.1, w), D₂))).ofLp
                (Function.update D' x p.2))).ofLp (y, d))).ofLp (D' x) := by
        change (wList l (WithLp.toLp 2 fun D₁ =>
          (localCompIso Y (WithLp.toLp 2 fun p : Y × Option Y =>
            (runComp U ψ₀ t).ofLp ((x, p.1, w), Function.update D₁ x p.2))).ofLp
            (y, D₁ x))).ofLp D' = _
        rw [wList_erase hnd (hall x)]
        change (wLocal Y (WithLp.toLp 2 fun d =>
          (wList m (WithLp.toLp 2 fun D₁ =>
            (localCompIso Y (WithLp.toLp 2 fun p : Y × Option Y =>
              (runComp U ψ₀ t).ofLp ((x, p.1, w), Function.update D₁ x p.2))).ofLp
              (y, D₁ x))).ofLp (Function.update D' x d))).ofLp (D' x) = _
        refine congrArg (fun u => (wLocal Y u).ofLp (D' x)) ?_
        ext d
        have hcomm_m : ∀ {k : List ι}, x ∉ k → ∀ (G : (Y × Option Y) → (ι → Option Y) → ℂ)
            (D₀ : ι → Option Y),
            (wList k (WithLp.toLp 2 fun D₁ =>
              (localCompIso Y (WithLp.toLp 2 fun yd =>
                G yd (Function.update D₁ x yd.2))).ofLp (y, d))).ofLp D₀ =
              (localCompIso Y (WithLp.toLp 2 fun yd =>
                (wList k (WithLp.toLp 2 fun D₂ => G yd D₂)).ofLp
                  (Function.update D₀ x yd.2))).ofLp (y, d) := by
          intro k
          induction k with
          | nil => intro _ _ _; rfl
          | cons z k ihk =>
            intro hxk G D₀
            simp only [List.mem_cons, not_or] at hxk
            have hne_zx : z ≠ x := Ne.symm hxk.1
            change (wLocal Y (WithLp.toLp 2 fun dz =>
              (wList k (WithLp.toLp 2 fun D₁ =>
                (localCompIso Y (WithLp.toLp 2 fun yd =>
                  G yd (Function.update D₁ x yd.2))).ofLp (y, d))).ofLp
                (Function.update D₀ z dz))).ofLp (D₀ z) = _
            simp_rw [ihk hxk.2 G]
            have hupd_comm (dz : Option Y) (yd : Y × Option Y) :
                Function.update (Function.update D₀ z dz) x yd.2 =
                  Function.update (Function.update D₀ x yd.2) z dz :=
              Function.update_comm hne_zx dz yd.2 D₀
            simp_rw [hupd_comm]
            have hlin_comm (H : (Y × Option Y) → Option Y → ℂ) :
                (wLocal Y (WithLp.toLp 2 fun dz =>
                  (localCompIso Y (WithLp.toLp 2 fun yd => H yd dz)).ofLp (y, d))).ofLp (D₀ z) =
                (localCompIso Y (WithLp.toLp 2 fun yd =>
                  (wLocal Y (WithLp.toLp 2 fun dz => H yd dz)).ofLp
                    (Function.update D₀ x yd.2 z))).ofLp (y, d) := by
              simp_rw [Function.update_of_ne hne_zx]
              have hexpH : (WithLp.toLp 2 fun dz =>
                  (localCompIso Y (WithLp.toLp 2 fun yd => H yd dz)).ofLp (y, d)) =
                  ∑ yd : Y × Option Y, ((localCompIso Y (ket yd)).ofLp (y, d)) •
                    WithLp.toLp 2 fun dz => H yd dz := by
                ext dz; dsimp only
                have h1 : (WithLp.toLp 2 fun yd => H yd dz) =
                    ∑ yd : Y × Option Y, H yd dz • ket yd := by
                  ext yd₁
                  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single yd₁
                    (fun yd _ hyd => by simp [ket_apply, hyd.symm]) (by simp)]
                  simp [ket_apply]
                rw [h1, map_sum, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_sum,
                  Finset.sum_apply]
                exact Finset.sum_congr rfl fun yd _ => by simp [mul_comm]
              have hexpR : (WithLp.toLp 2 fun yd =>
                  (wLocal Y (WithLp.toLp 2 fun dz => H yd dz)).ofLp (D₀ z)) =
                  ∑ yd : Y × Option Y,
                    ((wLocal Y (WithLp.toLp 2 fun dz => H yd dz)).ofLp (D₀ z)) • ket yd := by
                ext yd₁
                rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single yd₁
                  (fun yd _ hyd => by simp [ket_apply, hyd.symm]) (by simp)]
                simp [ket_apply]
              rw [hexpH, map_sum, WithLp.ofLp_sum, Finset.sum_apply, hexpR, map_sum,
                WithLp.ofLp_sum, Finset.sum_apply]
              exact Finset.sum_congr rfl fun yd _ => by simp [mul_comm]
            exact hlin_comm fun yd dz =>
              (wList k (WithLp.toLp 2 fun D₂ => G yd D₂)).ofLp
                (Function.update (Function.update D₀ x yd.2) z dz)
        have hfix : (wList m (WithLp.toLp 2 fun D₁ =>
            (localCompIso Y (WithLp.toLp 2 fun p : Y × Option Y =>
              (runComp U ψ₀ t).ofLp ((x, p.1, w), Function.update D₁ x p.2))).ofLp
              (y, D₁ x))).ofLp (Function.update D' x d) =
            (wList m (WithLp.toLp 2 fun D₁ =>
            (localCompIso Y (WithLp.toLp 2 fun p : Y × Option Y =>
              (runComp U ψ₀ t).ofLp ((x, p.1, w), Function.update D₁ x p.2))).ofLp
              (y, d))).ofLp (Function.update D' x d) := by
          have hdep : ∀ {k : List ι}, x ∉ k → ∀ (F₁ F₂ : (ι → Option Y) → ℂ)
              (D₀ : ι → Option Y),
              (∀ D₁, D₁ x = D₀ x → F₁ D₁ = F₂ D₁) →
              (wList k (WithLp.toLp 2 F₁)).ofLp D₀ = (wList k (WithLp.toLp 2 F₂)).ofLp D₀ := by
            intro k
            induction k with
            | nil => intro _ F₁ F₂ D₀ hF; exact hF D₀ rfl
            | cons z k ihk =>
              intro hxk F₁ F₂ D₀ hF
              simp only [List.mem_cons, not_or] at hxk
              change (wLocal Y (WithLp.toLp 2 fun dz =>
                (wList k (WithLp.toLp 2 F₁)).ofLp (Function.update D₀ z dz))).ofLp (D₀ z) =
                (wLocal Y (WithLp.toLp 2 fun dz =>
                (wList k (WithLp.toLp 2 F₂)).ofLp (Function.update D₀ z dz))).ofLp (D₀ z)
              refine congrArg (fun u => (wLocal Y u).ofLp (D₀ z)) ?_
              ext dz
              refine ihk hxk.2 F₁ F₂ (Function.update D₀ z dz) fun D₁ hD₁ => hF D₁ ?_
              rwa [Function.update_of_ne hxk.1] at hD₁
          refine hdep hx_not_m _ _ (Function.update D' x d) fun D₁ hD₁ => ?_
          rw [Function.update_self] at hD₁; rw [hD₁]
        rw [hfix, hcomm_m hx_not_m (fun yd D₂ => (runComp U ψ₀ t).ofLp ((x, yd.1, w), D₂))
          (Function.update D' x d)]
        refine congrArg (fun u => (localCompIso Y u).ofLp (y, d)) ?_
        ext p; simp only [Function.update_idem]
      rw [hpull]
      let G : EuclideanSpace ℂ (Y × Option Y) :=
        WithLp.toLp 2 fun p : Y × Option Y =>
          (wList m (WithLp.toLp 2 fun D₂ =>
            (runComp U ψ₀ t).ofLp ((x, p.1, w), D₂))).ofLp (Function.update D' x p.2)
      have hcancel : (wLocal Y (WithLp.toLp 2 fun d =>
          (localCompIso Y G).ofLp (y, d))).ofLp (D' x) =
          (localAddIso Y (idProdWLocal Y G)).ofLp (y, D' x) := by
        rw [← idProdWLocal_apply, idProdWLocal_localCompIso]
      rw [hcancel]
      have hG_eval (y₁ : Y) (d₁ : Option Y) :
          (idProdWLocal Y G).ofLp (y₁, d₁) =
            (idProdWList l (runComp U ψ₀ t)).ofLp ((x, y₁, w), Function.update D' x d₁) := by
        rw [idProdWLocal_apply, idProdWList_apply, wList_erase hnd (hall x)]
        change _ = (wLocal Y (WithLp.toLp 2 fun d' =>
          (wList m (WithLp.toLp 2 fun D₂ =>
            (runComp U ψ₀ t).ofLp ((x, y₁, w), D₂))).ofLp
            (Function.update (Function.update D' x d₁) x d'))).ofLp (Function.update D' x d₁ x)
        simp only [Function.update_idem, Function.update_self]; rfl
      cases hDx : D' x with
      | none =>
        rw [localAddIso_apply_none, hG_eval, ih]
        split_ifs with h1 h2 h2
        · exfalso; have := h1 x; simp at this
        · exfalso; have := h1 x; simp at this
        · exfalso; have := h2 x; simp [hDx] at this
        · rfl
      | some zx =>
        have hupd_eq : Function.update D' x (some zx) = D' := by
          ext i; by_cases h : i = x <;> simp [h, hDx]
        rw [localAddIso_apply_some, hG_eval, hupd_eq, ih]
        split_ifs with hD'
        · congr 1
          rw [valueOracle_apply, addStep_apply]
          have hget : (D' x).get (hD' x) = zx := by simp [hDx]
          rw [hget]
        · rfl
    change (U (t + 1) (WithLp.toLp 2 fun o' =>
      (idProdWList l (compQuery (runComp U ψ₀ t))).ofLp (o', D))).ofLp o = _
    by_cases hD : ∀ x : ι, (D x).isSome
    · have hslice : (WithLp.toLp 2 fun o' =>
          (idProdWList l (compQuery (runComp U ψ₀ t))).ofLp (o', D)) =
          ((((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ) ^ l.length) •
            valueOracle addStep (fun x => (D x).get (hD x))
              (runValue addStep U ψ₀ (fun x => (D x).get (hD x)) t) := by
        ext o'; rw [hcomp_step o' D]; split_ifs; rfl
      rw [hslice, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      split_ifs; rw [runValue]
    · have hslice : (WithLp.toLp 2 fun o' =>
          (idProdWList l (compQuery (runComp U ψ₀ t))).ofLp (o', D)) = 0 := by
        ext o'; rw [hcomp_step o' D]; split_ifs; rfl
      rw [hslice, map_zero]
      split_ifs; rfl

private theorem runComp_dbSize_support {ι Y W : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Y] [DecidableEq Y] [AddGroup Y] [Nonempty Y] [Fintype W]
    (U : ℕ → ValueState ι Y W →ₗᵢ[ℂ] ValueState ι Y W)
    (ψ₀ : ValueState ι Y W) (t : ℕ) :
    ∀ (o : ι × Y × W) (D : ι → Option Y), t < dbSize D → (runComp U ψ₀ t).ofLp (o, D) = 0 := by
  induction t with
  | zero =>
    intro o D hgt
    rw [runComp]
    have hD_ne : D ≠ fun _ => none := by
      rintro rfl
      simp at hgt
    have hzero : (WithLp.toLp 2 fun o' =>
        (prodState ψ₀ (ket fun _ => (none : Option Y))).ofLp (o', D)) = 0 := by
      ext o'
      simp [prodState_apply, ket_apply, hD_ne]
    change (U 0 (WithLp.toLp 2 fun o' =>
      (prodState ψ₀ (ket fun _ => none)).ofLp (o', D))).ofLp o = 0
    rw [hzero, map_zero]
    rfl
  | succ t ih =>
    intro o D hgt
    rw [runComp]
    have hzero : (WithLp.toLp 2 fun o' => (compQuery (runComp U ψ₀ t)).ofLp (o', D)) = 0 := by
      ext ⟨x, y, w⟩
      change (localCompIso Y (WithLp.toLp 2 fun p : Y × Option Y =>
        (runComp U ψ₀ t).ofLp ((x, p.1, w), Function.update D x p.2))).ofLp (y, D x) = 0
      have hslice0 : (WithLp.toLp 2 fun p : Y × Option Y =>
          (runComp U ψ₀ t).ofLp ((x, p.1, w), Function.update D x p.2)) = 0 := by
        ext ⟨y', d'⟩; dsimp only; apply ih
        have hsz1 := dbSize_update_none D x (D x)
        rw [Function.update_idem, Function.update_eq_self] at hsz1
        have hsz2 := dbSize_update_none D x d'
        have h1 : dbSize D ≤ dbSize (Function.update D x none) + 1 := by
          rw [hsz1]; split_ifs <;> omega
        have h2 : dbSize (Function.update D x none) ≤ dbSize (Function.update D x d') := by
          have : Function.update (Function.update D x none) x d' = Function.update D x d' :=
            Function.update_idem ..
          rw [this] at hsz2; omega
        omega
      rw [hslice0, map_zero]; rfl
    change
      (U (t + 1) (WithLp.toLp 2 fun o' => (compQuery (runComp U ψ₀ t)).ofLp (o', D))).ofLp o = 0
    rw [hzero, map_zero]; rfl

/-- Orthogonal projection of `Ψ : JointState ι Y W` onto basis states `(o, D)` with
`ℓ ≤ collExcess D`. -/
noncomputable def projExcessGe {ι Y W : Type*} [Fintype ι] [DecidableEq Y]
    (ℓ : ℕ) (Ψ : JointState ι Y W) : JointState ι Y W :=
  WithLp.toLp 2 fun ⟨o, D⟩ => if ℓ ≤ collExcess D then Ψ.ofLp (o, D) else 0

/-- Coordinate evaluation of `projExcessGe ℓ`. -/
@[simp]
theorem projExcessGe_apply {ι Y W : Type*} [Fintype ι] [DecidableEq Y]
    (ℓ : ℕ) (Ψ : JointState ι Y W) (o : ι × Y × W) (D : ι → Option Y) :
    (projExcessGe ℓ Ψ).ofLp (o, D) = if ℓ ≤ collExcess D then Ψ.ofLp (o, D) else 0 := by
  rfl

private theorem norm_projExcessGe_liftAlg {ι Y W : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq Y] [Fintype Y] [Fintype W] (ℓ : ℕ)
    (u : ValueState ι Y W →ₗᵢ[ℂ] ValueState ι Y W) (Ψ : JointState ι Y W) :
    ‖projExcessGe ℓ (liftAlg u Ψ)‖ = ‖projExcessGe ℓ Ψ‖ := by
  have hcomm : projExcessGe ℓ (liftAlg u Ψ) = liftAlg u (projExcessGe ℓ Ψ) := by
    ext ⟨o, D⟩
    by_cases h : ℓ ≤ collExcess D
    · simp only [projExcessGe, h, ↓reduceIte]
      change (u (WithLp.toLp 2 fun o' => Ψ.ofLp (o', D))).ofLp o =
        (u (WithLp.toLp 2 fun o' => if ℓ ≤ collExcess D then Ψ.ofLp (o', D) else 0)).ofLp o
      simp only [h, ↓reduceIte]
    · simp only [projExcessGe, h, ↓reduceIte]
      change 0 = (u (WithLp.toLp 2 fun o' =>
        if ℓ ≤ collExcess D then Ψ.ofLp (o', D) else 0)).ofLp o
      have : (WithLp.toLp 2 fun o' : ι × Y × W =>
          if ℓ ≤ collExcess D then Ψ.ofLp (o', D) else 0) = 0 := by
        ext o'; simp [h]
      rw [this, map_zero]
      rfl
  rw [hcomm, LinearIsometry.norm_map]

/-- **Compressed-oracle collision-excess filtration bound**: for any unit initial state `ψ₀`,
`t ≤ T`, and `ℓ : ℕ`, the projection of `runComp U ψ₀ t` onto databases with `collExcess D ≥ ℓ`
has Euclidean norm at most `Nat.choose t ℓ * (6 * √(T / |Y|)) ^ ℓ`. -/
theorem norm_projExcessGe_runComp_le {ι Y W : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Y] [DecidableEq Y] [AddGroup Y] [Nonempty Y] [Fintype W]
    (U : ℕ → ValueState ι Y W →ₗᵢ[ℂ] ValueState ι Y W)
    {ψ₀ : ValueState ι Y W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ) :
    ∀ t ≤ T, ∀ ℓ : ℕ,
      ‖projExcessGe ℓ (runComp U ψ₀ t)‖ ≤
        (Nat.choose t ℓ : ℝ) * (6 * Real.sqrt ((T : ℝ) / (Fintype.card Y : ℝ))) ^ ℓ := by
  set α := 6 * Real.sqrt ((T : ℝ) / (Fintype.card Y : ℝ))
  have hα_nn : 0 ≤ α := by positivity
  intro t
  induction t with
  | zero =>
    intro _ ℓ
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
      have hid : projExcessGe 0 (runComp U ψ₀ 0) = runComp U ψ₀ 0 := by
        ext ⟨o, D⟩; simp [projExcessGe]
      rw [hid, runComp, LinearIsometry.norm_map, norm_prodState, hψ₀, norm_ket, mul_one]
    · rw [Nat.choose_eq_zero_of_lt hℓ, Nat.cast_zero, zero_mul]
      have hzero : projExcessGe ℓ (runComp U ψ₀ 0) = 0 := by
        ext ⟨o, D⟩
        simp only [projExcessGe, WithLp.ofLp_zero, Pi.zero_apply, ite_eq_right_iff]
        intro hge
        apply runComp_dbSize_support U ψ₀ 0 o D
        have hle := collExcess_le_dbSize D
        omega
      rw [hzero, norm_zero]
  | succ t ih =>
    intro ht ℓ
    have ht_lt : t < T := Nat.lt_of_succ_le ht
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
    · simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
      have hid : projExcessGe 0 (runComp U ψ₀ (t + 1)) = runComp U ψ₀ (t + 1) := by
        ext ⟨o, D⟩; simp [projExcessGe]
      have hnorm : ∀ s, ‖runComp U ψ₀ s‖ = 1 := by
        intro s
        induction s with
        | zero => rw [runComp, LinearIsometry.norm_map, norm_prodState, hψ₀, norm_ket, mul_one]
        | succ s ihs =>
          rw [runComp, LinearIsometry.norm_map, LinearIsometryEquiv.norm_map, ihs]
      rw [hid, hnorm]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hℓ_pos.ne'
      rw [runComp, norm_projExcessGe_liftAlg]
      set Ψ := runComp U ψ₀ t
      let Ψ_hi := projExcessGe (k + 1) Ψ
      let Ψ_lo := Ψ - Ψ_hi
      have hΨ_split : Ψ = Ψ_hi + Ψ_lo := (add_sub_cancel Ψ_hi Ψ).symm
      have hhi_bnd : ‖projExcessGe (k + 1) (compQuery Ψ_hi)‖ ≤ ‖Ψ_hi‖ := by
        calc
          ‖projExcessGe (k + 1) (compQuery Ψ_hi)‖ ≤ ‖compQuery Ψ_hi‖ := by
            have hsq : ‖projExcessGe (k + 1) (compQuery Ψ_hi)‖ ^ 2 ≤ ‖compQuery Ψ_hi‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
              refine Finset.sum_le_sum fun ⟨o, D⟩ _ => ?_
              by_cases hD : k + 1 ≤ collExcess D <;> simp [hD]
            exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2
          _ = ‖Ψ_hi‖ := (compQuery).norm_map Ψ_hi
      have hlo_bnd : ‖projExcessGe (k + 1) (compQuery Ψ_lo)‖ ≤ α * ‖projExcessGe k Ψ‖ := by
        have hsq : ‖projExcessGe (k + 1) (compQuery Ψ_lo)‖ ^ 2 ≤
            α ^ 2 * ‖projExcessGe k Ψ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
            Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
            Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ => ?_
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
          conv_rhs => enter [2]; rw [Finset.sum_comm]
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun w _ => ?_
          let e : (ι → Option Y) ≃ ({i // i ≠ x} → Option Y) × Option Y :=
            { toFun := fun D => (fun i => D i.1, D x)
              invFun := fun ⟨D₀, d⟩ i => if h : i = x then d else D₀ ⟨i, h⟩
              left_inv := fun D => by ext i; by_cases h : i = x <;> simp [h]
              right_inv := fun ⟨D₀, d⟩ => Prod.ext (funext fun i => by simp [i.2]) (by simp) }
          rw [Finset.sum_comm]
          conv_rhs => enter [2]; rw [Finset.sum_comm]
          rw [← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type,
            Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_le_sum fun D₀ _ => ?_
          let Dbase : ι → Option Y := e.symm (D₀, none)
          have hupd (d : Option Y) : e.symm (D₀, d) = Function.update Dbase x d := by
            ext i; by_cases h : i = x <;> simp [Dbase, e, h]
          have hDbase_none : Function.update Dbase x none = Dbase := by
            ext i; by_cases h : i = x <;> simp [Dbase, e, h]
          simp_rw [hupd]
          by_cases hk₀ : collExcess Dbase = k
          · by_cases hsz₀ : dbSize Dbase ≤ t
            · let φ : EuclideanSpace ℂ (Y × Option Y) :=
                WithLp.toLp 2 fun p : Y × Option Y =>
                  Ψ_lo.ofLp ((x, p.1, w), Function.update Dbase x p.2)
              have hsupp : ∀ y' : Y, ∀ b ∈ dbImage Dbase, φ.ofLp (y', some b) = 0 := by
                intro y' b hb
                have hex := collExcess_update Dbase x (some b)
                simp only [hDbase_none, hb, ↓reduceIte] at hex
                change (Ψ - projExcessGe (k + 1) Ψ).ofLp
                  ((x, y', w), Function.update Dbase x (some b)) = 0
                have hge_k1 : k + 1 ≤ collExcess (Function.update Dbase x (some b)) := by omega
                simp only [WithLp.ofLp_sub, Pi.sub_apply, projExcessGe, hge_k1, ↓reduceIte,
                  sub_self]
              have hlhs_eq : (∑ d : Option Y, ∑ y : Y,
                  ‖(projExcessGe (k + 1) (compQuery Ψ_lo)).ofLp
                    ((x, y, w), Function.update Dbase x d)‖ ^ 2) =
                  ‖(WithLp.toLp 2 fun ⟨u, d⟩ =>
                    match d with
                    | none => 0
                    | some b =>
                      if b ∈ dbImage Dbase then (localCompIso Y φ).ofLp (u, some b) else 0 :
                    EuclideanSpace ℂ (Y × Option Y))‖ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq]
                conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
                refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun y _ => ?_
                have hex := collExcess_update Dbase x d
                simp only [hDbase_none] at hex
                have hcomp_val : (compQuery Ψ_lo).ofLp ((x, y, w), Function.update Dbase x d) =
                    (localCompIso Y φ).ofLp (y, d) := by
                  change (localCompIso Y (WithLp.toLp 2 fun p : Y × Option Y =>
                    Ψ_lo.ofLp ((x, p.1, w),
                      Function.update (Function.update Dbase x d) x p.2))).ofLp
                    (y, Function.update Dbase x d x) = _
                  simp only [Function.update_idem, Function.update_self]; rfl
                cases d with
                | none =>
                  have hnot_k1 : ¬(k + 1 ≤ k) := by omega
                  simp only [projExcessGe, hex, hk₀, add_zero, hnot_k1, ↓reduceIte]
                | some b =>
                  by_cases hb : b ∈ dbImage Dbase
                  · simp only [hb, ↓reduceIte] at hex
                    simp only [projExcessGe, hb, ↓reduceIte]
                    split_ifs with hge
                    · exact congrArg (fun z => ‖z‖ ^ 2) hcomp_val
                    · exfalso; omega
                  · have hnot_k1 : ¬(k + 1 ≤ k) := by omega
                    simp only [projExcessGe, hex, hk₀, hb, ↓reduceIte, add_zero, hnot_k1]
              have hbnd := norm_localCompIso_projB_le (dbImage Dbase) φ hsupp
              have hB_le_T : ((dbImage Dbase).card : ℝ) ≤ T := by
                have := (card_dbImage_le_dbSize Dbase).trans hsz₀
                exact_mod_cast (this.trans ht_lt.le)
              have hα_ge :
                  6 * Real.sqrt (((dbImage Dbase).card : ℝ) / (Fintype.card Y : ℝ)) ≤ α := by
                dsimp only [α]
                gcongr
              have hbnd' : ‖(WithLp.toLp 2 fun ⟨u, d⟩ =>
                  match d with
                  | none => 0
                  | some b =>
                    if b ∈ dbImage Dbase then (localCompIso Y φ).ofLp (u, some b) else 0 :
                  EuclideanSpace ℂ (Y × Option Y))‖ ≤ α * ‖φ‖ :=
                hbnd.trans (mul_le_mul_of_nonneg_right hα_ge (norm_nonneg φ))
              have hφ_le : ‖φ‖ ^ 2 ≤ ∑ d : Option Y, ∑ y : Y,
                  ‖(projExcessGe k Ψ).ofLp ((x, y, w), Function.update Dbase x d)‖ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
                refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun y _ => ?_
                have hex := collExcess_update Dbase x d
                simp only [hDbase_none] at hex
                have hk_ge : k ≤ collExcess (Function.update Dbase x d) := by
                  rw [hex, hk₀]
                  cases d with
                  | none => dsimp only; omega
                  | some _ => dsimp only; split_ifs <;> omega
                simp only [φ, Ψ_lo, Ψ_hi, WithLp.ofLp_sub, Pi.sub_apply, projExcessGe, hk_ge,
                  ↓reduceIte]
                split_ifs
                · rw [sub_self, norm_zero, zero_pow two_ne_zero]; positivity
                · rw [sub_zero]
              rw [hlhs_eq]
              calc
                _ ≤ (α * ‖φ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbnd' 2
                _ = α ^ 2 * ‖φ‖ ^ 2 := mul_pow α ‖φ‖ 2
                _ ≤ α ^ 2 * ∑ d : Option Y, ∑ y : Y,
                    ‖(projExcessGe k Ψ).ofLp ((x, y, w), Function.update Dbase x d)‖ ^ 2 :=
                  mul_le_mul_of_nonneg_left hφ_le (sq_nonneg α)
            · have hzero_lhs : (∑ d : Option Y, ∑ y : Y,
                  ‖(projExcessGe (k + 1) (compQuery Ψ_lo)).ofLp
                    ((x, y, w), Function.update Dbase x d)‖ ^ 2) = 0 := by
                refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun y _ => ?_
                have hφ0 : (WithLp.toLp 2 fun p : Y × Option Y =>
                    Ψ_lo.ofLp ((x, p.1, w), Function.update Dbase x p.2) :
                    EuclideanSpace ℂ (Y × Option Y)) = 0 := by
                  ext ⟨y', d'⟩
                  have hsz : t < dbSize (Function.update Dbase x d') := by
                    have h1 := dbSize_update_none Dbase x d'
                    rw [hDbase_none] at h1
                    omega
                  have hΨ0 :=
                    runComp_dbSize_support U ψ₀ t (x, y', w) (Function.update Dbase x d') hsz
                  simp [Ψ_lo, Ψ_hi, Ψ, projExcessGe, hΨ0]
                have hcomp_val :
                    (compQuery Ψ_lo).ofLp ((x, y, w), Function.update Dbase x d) = 0 := by
                  change (localCompIso Y (WithLp.toLp 2 fun p : Y × Option Y =>
                    Ψ_lo.ofLp ((x, p.1, w),
                      Function.update (Function.update Dbase x d) x p.2))).ofLp
                    (y, Function.update Dbase x d x) = 0
                  simp only [Function.update_idem, Function.update_self, hφ0, map_zero]
                  rfl
                simp [projExcessGe, hcomp_val]
              rw [hzero_lhs]
              exact mul_nonneg (sq_nonneg α)
                (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          · have hzero_lhs : (∑ d : Option Y, ∑ y : Y,
                ‖(projExcessGe (k + 1) (compQuery Ψ_lo)).ofLp
                  ((x, y, w), Function.update Dbase x d)‖ ^ 2) = 0 := by
              refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun y _ => ?_
              rcases lt_or_gt_of_ne hk₀ with hlt | hgt
              · have hex := collExcess_update Dbase x d
                simp only [hDbase_none] at hex
                have hnot_k1 : ¬(k + 1 ≤ collExcess (Function.update Dbase x d)) := by
                  rw [hex]
                  cases d with
                  | none => dsimp only; omega
                  | some _ => dsimp only; split_ifs <;> omega
                simp only [projExcessGe, hnot_k1, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
              · have hφ0 : (WithLp.toLp 2 fun p : Y × Option Y =>
                    Ψ_lo.ofLp ((x, p.1, w), Function.update Dbase x p.2) :
                    EuclideanSpace ℂ (Y × Option Y)) = 0 := by
                  ext ⟨y', d'⟩
                  have hex := collExcess_update Dbase x d'
                  simp only [hDbase_none] at hex
                  have hge : k < collExcess (Function.update Dbase x d') := by
                    rw [hex]
                    cases d' with
                    | none => dsimp only; omega
                    | some _ => dsimp only; split_ifs <;> omega
                  simp [Ψ_lo, Ψ_hi, projExcessGe, hge]
                have hcomp_val :
                    (compQuery Ψ_lo).ofLp ((x, y, w), Function.update Dbase x d) = 0 := by
                  change (localCompIso Y (WithLp.toLp 2 fun p : Y × Option Y =>
                    Ψ_lo.ofLp ((x, p.1, w),
                      Function.update (Function.update Dbase x d) x p.2))).ofLp
                    (y, Function.update Dbase x d x) = 0
                  simp only [Function.update_idem, Function.update_self, hφ0, map_zero]
                  rfl
                simp [projExcessGe, hcomp_val]
            rw [hzero_lhs]
            exact mul_nonneg (sq_nonneg α)
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        exact (abs_le_of_sq_le_sq' (by rwa [← mul_pow] at hsq)
          (mul_nonneg hα_nn (norm_nonneg _))).2
      have hproj_add : projExcessGe (k + 1) (compQuery Ψ) =
          projExcessGe (k + 1) (compQuery Ψ_hi) + projExcessGe (k + 1) (compQuery Ψ_lo) := by
        conv_lhs => rw [hΨ_split, map_add]
        ext ⟨o, D⟩
        simp only [projExcessGe, WithLp.ofLp_add, Pi.add_apply]
        split_ifs <;> simp
      calc
        ‖projExcessGe (k + 1) (compQuery Ψ)‖ ≤
            ‖projExcessGe (k + 1) (compQuery Ψ_hi)‖ +
              ‖projExcessGe (k + 1) (compQuery Ψ_lo)‖ := by
          rw [hproj_add]; exact norm_add_le _ _
        _ ≤ ‖Ψ_hi‖ + α * ‖projExcessGe k Ψ‖ := add_le_add hhi_bnd hlo_bnd
        _ ≤ (Nat.choose t (k + 1) : ℝ) * α ^ (k + 1) +
            α * ((Nat.choose t k : ℝ) * α ^ k) :=
          add_le_add (ih ht_lt.le (k + 1)) (mul_le_mul_of_nonneg_left (ih ht_lt.le k) hα_nn)
        _ = (Nat.choose (t + 1) (k + 1) : ℝ) * α ^ (k + 1) := by
          rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ']
          ring

/-! ### 3. Multi-pair readout bound -/

/-- Flat list of `2 K` endpoints `[(pairs 0).1, (pairs 0).2, ...]` of `K` pairs in `ι × ι`. -/
def pairEndpointsList {ι : Type*} : ∀ {K : ℕ}, (Fin K → ι × ι) → List ι
  | 0, _ => []
  | _ + 1, pairs =>
    (pairs 0).1 :: (pairs 0).2 :: pairEndpointsList (fun j => pairs j.succ)

/-- Both endpoints of every pair `j : Fin K` belong to `pairEndpointsList pairs`. -/
theorem mem_pairEndpointsList_endpoints {ι : Type*} {K : ℕ} (pairs : Fin K → ι × ι)
    (j : Fin K) :
    (pairs j).1 ∈ pairEndpointsList pairs ∧ (pairs j).2 ∈ pairEndpointsList pairs := by
  induction K with
  | zero => exact j.elim0
  | succ _ ih =>
    refine Fin.cases (by simp [pairEndpointsList]) (fun j' => ?_) j
    obtain ⟨h1, h2⟩ := ih (fun i => pairs i.succ) j'
    exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1),
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2)⟩

private theorem mem_pairEndpointsList_iff {ι : Type*} :
    ∀ {K : ℕ} (p : Fin K → ι × ι) (z : ι),
      z ∈ pairEndpointsList p ↔
        ∃ jb : Fin K × Bool, (if jb.2 then (p jb.1).2 else (p jb.1).1) = z
  | 0, _, _ => by simp [pairEndpointsList]
  | _ + 1, p, z => by
    simp only [pairEndpointsList, List.mem_cons, mem_pairEndpointsList_iff]
    refine ⟨fun h => ?_, fun ⟨⟨j, b⟩, hjb⟩ => ?_⟩
    · rcases h with rfl | rfl | ⟨⟨j, b⟩, rfl⟩
      · exact ⟨(0, false), rfl⟩
      · exact ⟨(0, true), rfl⟩
      · exact ⟨(j.succ, b), rfl⟩
    · revert hjb
      refine Fin.cases (fun hjb => ?_) (fun j' hjb => Or.inr (Or.inr ⟨(j', b), hjb⟩)) j
      cases b
      · exact Or.inl hjb.symm
      · exact Or.inr (Or.inl hjb.symm)

/-- If the `2 K`-endpoint map `Fin K × Bool → ι` is injective, `pairEndpointsList pairs` is
duplicate-free. -/
theorem nodup_pairEndpointsList {ι : Type*} {K : ℕ} (pairs : Fin K → ι × ι)
    (hinj : Function.Injective (fun jb : Fin K × Bool =>
      if jb.2 then (pairs jb.1).2 else (pairs jb.1).1)) :
    (pairEndpointsList pairs).Nodup := by
  induction K with
  | zero => exact List.nodup_nil
  | succ K ih_K =>
    have h12 : (pairs 0).1 ≠ (pairs 0).2 := fun h => by
      have := hinj (a₁ := (0, false)) (a₂ := (0, true)) (by simpa using h)
      simp at this
    have hinj' : Function.Injective (fun jb : Fin K × Bool =>
        if jb.2 then (pairs jb.1.succ).2 else (pairs jb.1.succ).1) := by
      intro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ h
      have := hinj (a₁ := (j₁.succ, b₁)) (a₂ := (j₂.succ, b₂)) h
      cases Prod.mk.inj this with
      | intro hj hb => exact Prod.ext (Fin.succ_inj.mp hj) hb
    have hnot1 :
        (pairs 0).1 ∉ (pairs 0).2 :: pairEndpointsList (fun j : Fin K => pairs j.succ) := by
      simp only [List.mem_cons, mem_pairEndpointsList_iff, not_or]
      refine ⟨h12, ?_⟩
      rintro ⟨⟨j, b⟩, h⟩
      have := hinj (a₁ := (j.succ, b)) (a₂ := (0, false)) h
      exact Fin.succ_ne_zero j (Prod.mk.inj this).1
    have hnot2 : (pairs 0).2 ∉ pairEndpointsList (fun j : Fin K => pairs j.succ) := by
      rw [mem_pairEndpointsList_iff]
      rintro ⟨⟨j, b⟩, h⟩
      have := hinj (a₁ := (j.succ, b)) (a₂ := (0, true)) h
      exact Fin.succ_ne_zero j (Prod.mk.inj this).1
    exact List.nodup_cons.mpr ⟨hnot1, List.nodup_cons.mpr ⟨hnot2, ih_K _ hinj'⟩⟩

/-- Duplicate-free lists with the same elements induce identical `wList` operators. -/
theorem wList_perm_eq {ι Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y]
    [DecidableEq Y] [Nonempty Y] {l₁ l₂ : List ι}
    (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup) (hmem : ∀ x : ι, x ∈ l₁ ↔ x ∈ l₂)
    (Φ : EuclideanSpace ℂ (ι → Option Y)) : wList l₁ Φ = wList l₂ Φ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons x _ =>
      have := (hmem x).mpr List.mem_cons_self
      simp at this
  | cons x l₁ ih =>
    obtain ⟨hx_not₁, hnd_l₁⟩ := List.nodup_cons.mp hnd₁
    have hx₂ : x ∈ l₂ := (hmem x).mp List.mem_cons_self
    rw [wList_erase hnd₂ hx₂]
    simp only [wList, LinearIsometryEquiv.trans_apply]
    congr 1
    refine ih hnd_l₁ (hnd₂.erase x) ?_
    intro z
    by_cases hzx : z = x
    · subst hzx; simp [hx_not₁, hnd₂.not_mem_erase]
    · rw [List.mem_erase_of_ne hzx, ← hmem z, List.mem_cons]; simp [hzx]

/-- If a database predicate `P` is invariant under updates at every coordinate `z ∈ l`, then
`wList l` preserves vanishing outside `P`. -/
theorem wList_preserve_off_support {ι Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y]
    [DecidableEq Y] [Nonempty Y] {l : List ι} {P : (ι → Option Y) → Prop}
    (hinv : ∀ z ∈ l, ∀ D d, P (Function.update D z d) ↔ P D)
    (Φ : EuclideanSpace ℂ (ι → Option Y))
    (hΦ : ∀ D, ¬P D → Φ.ofLp D = 0) :
    ∀ D, ¬P D → (wList l Φ).ofLp D = 0 := by
  induction l with
  | nil =>
    intro D hD
    simpa [wList] using hΦ D hD
  | cons z l ih =>
    intro D hD
    have hinv_l : ∀ w ∈ l, ∀ D' d, P (Function.update D' w d) ↔ P D' :=
      fun w hw => hinv w (List.mem_cons_of_mem _ hw)
    have ih' := ih hinv_l
    change (wLocal Y (WithLp.toLp 2 fun d =>
      (wList l Φ).ofLp (Function.update D z d))).ofLp (D z) = 0
    have hslice0 : (WithLp.toLp 2 fun d => (wList l Φ).ofLp (Function.update D z d) :
        EuclideanSpace ℂ (Option Y)) = 0 := by
      ext d
      exact ih' (Function.update D z d) (mt (hinv z List.mem_cons_self D d).mp hD)
    rw [hslice0, map_zero]
    rfl

/-- **Multi-pair readout bound**: for `|Y| ≥ 2`, `K` disjoint pairs `pairs`, and a state `Φ`
supported on databases whose colliding subset among `pairs` is `S : Finset (Fin K)`, uncompressing
`pairEndpointsList pairs` and projecting onto databases where all `K` pairs collide yields Euclidean
norm at most `(2 / √|Y|) ^ (K - S.card) * ‖Φ‖`. -/
theorem pairList_readout_norm_le {ι Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y]
    [DecidableEq Y] [Nonempty Y] (hN2 : 2 ≤ Fintype.card Y) :
    ∀ {K : ℕ} (pairs : Fin K → ι × ι),
      Function.Injective (fun jb : Fin K × Bool =>
        if jb.2 then (pairs jb.1).2 else (pairs jb.1).1) →
      ∀ (S : Finset (Fin K)) (Φ : EuclideanSpace ℂ (ι → Option Y)),
      (∀ D : ι → Option Y,
        (¬∀ j : Fin K, (j ∈ S ↔ ∃ y : Y, D (pairs j).1 = some y ∧ D (pairs j).2 = some y)) →
        Φ.ofLp D = 0) →
      ‖(WithLp.toLp 2 fun D : ι → Option Y =>
          if ∀ j : Fin K, ∃ y : Y, D (pairs j).1 = some y ∧ D (pairs j).2 = some y then
            (wList (pairEndpointsList pairs) Φ).ofLp D
          else 0 :
        EuclideanSpace ℂ (ι → Option Y))‖ ≤
        (2 / Real.sqrt (Fintype.card Y)) ^ (K - S.card) * ‖Φ‖
  | 0, pairs, _, S, Φ, _ => by
    have hS : S.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty S)
    rw [hS, Nat.sub_zero, pow_zero, one_mul]
    have heq : (WithLp.toLp 2 fun D : ι → Option Y =>
        if ∀ j : Fin 0, ∃ y : Y, D (pairs j).1 = some y ∧ D (pairs j).2 = some y then
          (wList (pairEndpointsList pairs) Φ).ofLp D
        else 0 : EuclideanSpace ℂ (ι → Option Y)) = Φ := by
      ext D; simp [pairEndpointsList, wList]
    rw [heq]
  | K + 1, pairs, hinj, S, Φ, hsupp => by
    let pairs' : Fin K → ι × ι := fun j => pairs j.succ
    let S' : Finset (Fin K) := S.preimage Fin.succ (Fin.succ_injective K).injOn
    have hinj' : Function.Injective (fun jb : Fin K × Bool =>
        if jb.2 then (pairs' jb.1).2 else (pairs' jb.1).1) := by
      intro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ h
      have := hinj (a₁ := (j₁.succ, b₁)) (a₂ := (j₂.succ, b₂)) h
      cases Prod.mk.inj this with
      | intro hj hb => exact Prod.ext (Fin.succ_inj.mp hj) hb
    let x₁ := (pairs 0).1
    let x₂ := (pairs 0).2
    have hx12 : x₁ ≠ x₂ := fun h => by
      have := hinj (a₁ := (0, false)) (a₂ := (0, true)) (by simpa using h)
      simp at this
    have hdisj_tail : ∀ z ∈ pairEndpointsList pairs', z ≠ x₁ ∧ z ≠ x₂ := by
      intro z hz
      rw [mem_pairEndpointsList_iff] at hz
      obtain ⟨⟨j, b⟩, rfl⟩ := hz
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := hinj (a₁ := (j.succ, b)) (a₂ := (0, false)) h
        exact Fin.succ_ne_zero j (Prod.mk.inj this).1
      · have := hinj (a₁ := (j.succ, b)) (a₂ := (0, true)) h
        exact Fin.succ_ne_zero j (Prod.mk.inj this).1
    let Ψ₁ : EuclideanSpace ℂ (ι → Option Y) :=
      WithLp.toLp 2 fun D =>
        if ∀ j : Fin K, ∃ y : Y, D (pairs' j).1 = some y ∧ D (pairs' j).2 = some y then
          (wList (pairEndpointsList pairs') Φ).ofLp D
        else 0
    have hrew_lhs : (WithLp.toLp 2 fun D : ι → Option Y =>
        if ∀ j : Fin (K + 1), ∃ y : Y, D (pairs j).1 = some y ∧ D (pairs j).2 = some y then
          (wList (pairEndpointsList pairs) Φ).ofLp D
        else 0 : EuclideanSpace ℂ (ι → Option Y)) =
        WithLp.toLp 2 fun D : ι → Option Y =>
          if ∃ y : Y, D x₁ = some y ∧ D x₂ = some y then
            (wAt x₁ (wAt x₂ Ψ₁)).ofLp D
          else 0 := by
      ext D
      have hsplit_all :
          (∀ j : Fin (K + 1), ∃ y : Y, D (pairs j).1 = some y ∧ D (pairs j).2 = some y) ↔
            (∃ y : Y, D x₁ = some y ∧ D x₂ = some y) ∧
              (∀ j : Fin K, ∃ y : Y, D (pairs' j).1 = some y ∧ D (pairs' j).2 = some y) :=
        ⟨fun h => ⟨h 0, fun j => h j.succ⟩,
         fun ⟨h0, hs⟩ j => Fin.cases h0 hs j⟩
      simp only [hsplit_all]
      by_cases h0 : ∃ y : Y, D x₁ = some y ∧ D x₂ = some y
      · simp only [h0, true_and, ↓reduceIte, pairEndpointsList, wList,
          LinearIsometryEquiv.trans_apply]
        change (if ∀ j : Fin K, ∃ y : Y, D (pairs' j).1 = some y ∧ D (pairs' j).2 = some y then
          (wAt x₁ (wAt x₂ (wList (pairEndpointsList pairs') Φ))).ofLp D else 0) =
          (wAt x₁ (wAt x₂ Ψ₁)).ofLp D
        have hinv_tail (D₀ : ι → Option Y) (d₁ d₂ : Option Y) :
            (∀ j : Fin K, ∃ y : Y,
              Function.update (Function.update D₀ x₁ d₁) x₂ d₂ (pairs' j).1 = some y ∧
              Function.update (Function.update D₀ x₁ d₁) x₂ d₂ (pairs' j).2 = some y) ↔
            (∀ j : Fin K, ∃ y : Y, D₀ (pairs' j).1 = some y ∧ D₀ (pairs' j).2 = some y) := by
          refine forall_congr' fun j => ?_
          obtain ⟨hm1, hm2⟩ := mem_pairEndpointsList_endpoints pairs' j
          obtain ⟨hne11, hne12⟩ := hdisj_tail _ hm1
          obtain ⟨hne21, hne22⟩ := hdisj_tail _ hm2
          simp only [Function.update_of_ne hne12, Function.update_of_ne hne11,
            Function.update_of_ne hne22, Function.update_of_ne hne21]
        split_ifs with htail
        · change (wLocal Y (WithLp.toLp 2 fun d₁ =>
            (wLocal Y (WithLp.toLp 2 fun d₂ =>
              (wList (pairEndpointsList pairs') Φ).ofLp
                (Function.update (Function.update D x₁ d₁) x₂ d₂))).ofLp
              (Function.update D x₁ d₁ x₂))).ofLp (D x₁) =
            (wLocal Y (WithLp.toLp 2 fun d₁ =>
            (wLocal Y (WithLp.toLp 2 fun d₂ =>
              Ψ₁.ofLp (Function.update (Function.update D x₁ d₁) x₂ d₂))).ofLp
              (Function.update D x₁ d₁ x₂))).ofLp (D x₁)
          refine congrArg (fun u => (wLocal Y u).ofLp (D x₁)) ?_
          ext d₁
          refine congrArg (fun u => (wLocal Y u).ofLp (Function.update D x₁ d₁ x₂)) ?_
          ext d₂
          dsimp only [Ψ₁]
          split_ifs with htail'
          · rfl
          · exact absurd ((hinv_tail D d₁ d₂).mpr htail) htail'
        · symm
          change (wLocal Y (WithLp.toLp 2 fun d₁ =>
            (wLocal Y (WithLp.toLp 2 fun d₂ =>
              Ψ₁.ofLp (Function.update (Function.update D x₁ d₁) x₂ d₂))).ofLp
              (Function.update D x₁ d₁ x₂))).ofLp (D x₁) = 0
          have h0_slice : (WithLp.toLp 2 fun d₁ =>
              (wLocal Y (WithLp.toLp 2 fun d₂ =>
                Ψ₁.ofLp (Function.update (Function.update D x₁ d₁) x₂ d₂))).ofLp
                (Function.update D x₁ d₁ x₂) : EuclideanSpace ℂ (Option Y)) = 0 := by
            ext d₁; dsimp only
            have h0_inner : (WithLp.toLp 2 fun d₂ =>
                Ψ₁.ofLp (Function.update (Function.update D x₁ d₁) x₂ d₂) :
                EuclideanSpace ℂ (Option Y)) = 0 := by
              ext d₂
              dsimp only [Ψ₁]
              split_ifs with htail'
              · exact absurd ((hinv_tail D d₁ d₂).mp htail') htail
              · rfl
            rw [h0_inner, map_zero]
            rfl
          rw [h0_slice, map_zero]
          rfl
      · simp [h0]
    rw [hrew_lhs]
    have hΨ₁_le : ‖Ψ₁‖ ≤ (2 / Real.sqrt (Fintype.card Y)) ^ (K - S'.card) * ‖Φ‖ := by
      refine pairList_readout_norm_le hN2 pairs' hinj' S' Φ
        fun D hnot => hsupp D fun hall => hnot ?_
      intro j
      simpa only [S', Finset.mem_preimage] using hall j.succ
    have hΨ₁_supp : ∀ D : ι → Option Y,
        ¬((0 ∈ S) ↔ ∃ y : Y, D x₁ = some y ∧ D x₂ = some y) → Ψ₁.ofLp D = 0 := by
      intro D hnot
      dsimp only [Ψ₁]
      split_ifs with htail
      · refine wList_preserve_off_support
          (P := fun D' => (0 ∈ S) ↔ ∃ y : Y, D' x₁ = some y ∧ D' x₂ = some y)
          (fun z hz D' d => ?_) Φ
          (fun D' hnot' => hsupp D' fun hall => hnot' (hall 0)) D hnot
        obtain ⟨hz1, hz2⟩ := hdisj_tail z hz
        simp only [Function.update_of_ne hz1.symm, Function.update_of_ne hz2.symm]
      · rfl
    have hcard_S : K + 1 - S.card = (K - S'.card) + if (0 : Fin (K + 1)) ∈ S then 0 else 1 := by
      have hS_le : S.card ≤ K + 1 := (Finset.card_le_univ S).trans_eq (Fintype.card_fin (K + 1))
      have hS'_le : S'.card ≤ K := (Finset.card_le_univ S').trans_eq (Fintype.card_fin K)
      have hrel : S.card = S'.card + if (0 : Fin (K + 1)) ∈ S then 1 else 0 := by
        have hbij : (S.erase 0).card = S'.card := by
          refine Finset.card_bij (fun j hj => j.pred (Finset.ne_of_mem_erase hj))
            (fun j hj => ?_) (fun _ _ _ _ h => ?_) (fun j' hj' => ?_)
          · simp only [S', Finset.mem_preimage, Fin.succ_pred]
            exact Finset.mem_of_mem_erase hj
          · exact Fin.pred_inj.mp h
          · simp only [S', Finset.mem_preimage] at hj'
            exact ⟨j'.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j', hj'⟩, Fin.pred_succ j'⟩
        by_cases h0 : (0 : Fin (K + 1)) ∈ S
        · simp only [h0, ↓reduceIte, ← hbij, Finset.card_erase_add_one h0]
        · simp only [h0, ↓reduceIte, add_zero, ← hbij, Finset.erase_eq_of_notMem h0]
      by_cases h0 : (0 : Fin (K + 1)) ∈ S <;> simp only [h0, ↓reduceIte] at hrel ⊢ <;> omega
    rw [hcard_S]
    by_cases h0S : (0 : Fin (K + 1)) ∈ S
    · simp only [h0S, ↓reduceIte, add_zero]
      refine le_trans ?_ hΨ₁_le
      calc
        ‖(WithLp.toLp 2 fun D : ι → Option Y =>
            if ∃ y : Y, D x₁ = some y ∧ D x₂ = some y then
              (wAt x₁ (wAt x₂ Ψ₁)).ofLp D
            else 0 : EuclideanSpace ℂ (ι → Option Y))‖ ≤ ‖wAt x₁ (wAt x₂ Ψ₁)‖ := by
          have hsq : ‖(WithLp.toLp 2 fun D : ι → Option Y =>
              if ∃ y : Y, D x₁ = some y ∧ D x₂ = some y then
                (wAt x₁ (wAt x₂ Ψ₁)).ofLp D
              else 0 : EuclideanSpace ℂ (ι → Option Y))‖ ^ 2 ≤ ‖wAt x₁ (wAt x₂ Ψ₁)‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            refine Finset.sum_le_sum fun D _ => ?_
            by_cases hD : ∃ y : Y, D x₁ = some y ∧ D x₂ = some y <;> simp [hD]
          exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2
        _ = ‖Ψ₁‖ := by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    · simp only [h0S, ↓reduceIte, pow_succ', mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hΨ₁_le (by positivity))
      let e : (ι → Option Y) ≃ ({i // i ≠ x₁ ∧ i ≠ x₂} → Option Y) × (Option Y × Option Y) :=
        { toFun := fun D => (fun i => D i.1, (D x₁, D x₂))
          invFun := fun ⟨D₀, d₁, d₂⟩ i =>
            if h₁ : i = x₁ then d₁ else if h₂ : i = x₂ then d₂ else D₀ ⟨i, ⟨h₁, h₂⟩⟩
          left_inv := fun D => by
            ext i
            by_cases h₁ : i = x₁
            · subst h₁; simp
            · by_cases h₂ : i = x₂
              · subst h₂; simp [h₁]
              · simp [h₁, h₂]
          right_inv := fun ⟨D₀, d₁, d₂⟩ => by
            ext i
            · simp [i.2.1, i.2.2]
            · simp
            · simp [hx12.symm] }
      have hsq : ‖(WithLp.toLp 2 fun D : ι → Option Y =>
          if ∃ y : Y, D x₁ = some y ∧ D x₂ = some y then
            (wAt x₁ (wAt x₂ Ψ₁)).ofLp D
          else 0 : EuclideanSpace ℂ (ι → Option Y))‖ ^ 2 ≤
          (2 / Real.sqrt (Fintype.card Y)) ^ 2 * ‖Ψ₁‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          ← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type,
          Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_le_sum fun D₀ _ => ?_
        let φ : EuclideanSpace ℂ (Option Y × Option Y) :=
          WithLp.toLp 2 fun p => Ψ₁.ofLp (e.symm (D₀, p))
        have hnon : ∀ y : Y, φ.ofLp (some y, some y) = 0 := by
          intro y
          apply hΨ₁_supp (e.symm (D₀, (some y, some y)))
          simp only [h0S, false_iff, not_exists]
          intro hall_not
          exact hall_not y ⟨by simp [e], by simp [e, hx12.symm]⟩
        have hwPair_eq (p : Option Y × Option Y) :
            (wAt x₁ (wAt x₂ Ψ₁)).ofLp (e.symm (D₀, p)) = (wPair Y φ).ofLp p := by
          obtain ⟨d₁, d₂⟩ := p
          rw [wPair_apply]
          change (wLocal Y (WithLp.toLp 2 fun d₁' =>
            (wLocal Y (WithLp.toLp 2 fun d₂' =>
              Ψ₁.ofLp (Function.update (Function.update (e.symm (D₀, d₁, d₂)) x₁ d₁')
                x₂ d₂'))).ofLp
              (Function.update (e.symm (D₀, d₁, d₂)) x₁ d₁' x₂))).ofLp
              (e.symm (D₀, d₁, d₂) x₁) = _
          have hx₁ : e.symm (D₀, d₁, d₂) x₁ = d₁ := by simp [e]
          have hx₂ (d₁' : Option Y) :
              Function.update (e.symm (D₀, d₁, d₂)) x₁ d₁' x₂ = d₂ := by
            rw [Function.update_of_ne hx12.symm]; simp [e, hx12.symm]
          have hupd (d₁' d₂' : Option Y) :
              Function.update (Function.update (e.symm (D₀, d₁, d₂)) x₁ d₁') x₂ d₂' =
                e.symm (D₀, d₁', d₂') := by
            ext i
            by_cases h₁ : i = x₁
            · subst h₁; rw [Function.update_of_ne hx12, Function.update_self]; simp [e]
            · by_cases h₂ : i = x₂
              · subst h₂; rw [Function.update_self]; simp [e, hx12.symm]
              · rw [Function.update_of_ne h₂, Function.update_of_ne h₁]; simp [e, h₁, h₂]
          simp_rw [hx₁, hx₂, hupd]; rfl
        have hlhs_fib : (∑ p : Option Y × Option Y,
            ‖(if ∃ y : Y, e.symm (D₀, p) x₁ = some y ∧ e.symm (D₀, p) x₂ = some y then
              (wAt x₁ (wAt x₂ Ψ₁)).ofLp (e.symm (D₀, p)) else 0)‖ ^ 2) =
            ‖(WithLp.toLp 2 fun y : Y => (wPair Y φ).ofLp (some y, some y) :
              EuclideanSpace ℂ Y)‖ ^ 2 := by
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_option]
          have hnone1 : (if ∃ y : Y, e.symm (D₀, none, none) x₁ = some y ∧
              e.symm (D₀, none, none) x₂ = some y then
              (wAt x₁ (wAt x₂ Ψ₁)).ofLp (e.symm (D₀, none, none)) else 0) = 0 :=
            ite_eq_right_iff.mpr fun ⟨_, h, _⟩ => by simp [e] at h
          have hnone2 (y₂ : Y) : (if ∃ y : Y, e.symm (D₀, none, some y₂) x₁ = some y ∧
              e.symm (D₀, none, some y₂) x₂ = some y then
              (wAt x₁ (wAt x₂ Ψ₁)).ofLp (e.symm (D₀, none, some y₂)) else 0) = 0 :=
            ite_eq_right_iff.mpr fun ⟨_, h, _⟩ => by simp [e] at h
          have hnone3 (y₁ : Y) : (if ∃ y : Y, e.symm (D₀, some y₁, none) x₁ = some y ∧
              e.symm (D₀, some y₁, none) x₂ = some y then
              (wAt x₁ (wAt x₂ Ψ₁)).ofLp (e.symm (D₀, some y₁, none)) else 0) = 0 :=
            ite_eq_right_iff.mpr fun ⟨_, _, h⟩ => by simp [e, hx12.symm] at h
          simp_rw [hnone1, hnone2, hnone3, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero,
            add_zero, zero_add]
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [Finset.sum_eq_single y₁ (fun y₂ _ hy₂ => ?_) (by simp)]
          · have hyy : ∃ y : Y, e.symm (D₀, some y₁, some y₁) x₁ = some y ∧
                e.symm (D₀, some y₁, some y₁) x₂ = some y :=
              ⟨y₁, by simp [e], by simp [e, hx12.symm]⟩
            simp only [hyy, ↓reduceIte, hwPair_eq]
          · have hnyy : ¬∃ y : Y, e.symm (D₀, some y₁, some y₂) x₁ = some y ∧
                e.symm (D₀, some y₁, some y₂) x₂ = some y := by
              rintro ⟨y, h₁, h₂⟩; simp [e, hx12.symm] at h₁ h₂; exact hy₂ (h₂.trans h₁.symm)
            simp [hnyy]
        rw [hlhs_fib]
        have hb := norm_wPair_diag_of_noncoll hN2 φ hnon
        calc
          _ ≤ ((2 / Real.sqrt (Fintype.card Y)) * ‖φ‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hb 2
          _ = (2 / Real.sqrt (Fintype.card Y)) ^ 2 * ∑ p : Option Y × Option Y,
              ‖Ψ₁.ofLp (e.symm (D₀, p))‖ ^ 2 := by
            rw [mul_pow, EuclideanSpace.norm_sq_eq]
      exact (abs_le_of_sq_le_sq' (by rwa [← mul_pow] at hsq) (by positivity)).2

-- Non-vacuity check on `Bool` and `Fin 2`: `0`-query compressed run has zero `collExcess ≥ 1` norm.
example : ‖projExcessGe 1 (runComp (ι := Bool) (Y := Fin 2) (W := Unit)
    (fun _ => LinearIsometry.id) (ket (false, 0, ())) 0)‖ ≤ 0 := by
  have h := norm_projExcessGe_runComp_le (ι := Bool) (Y := Fin 2) (W := Unit)
    (fun _ => LinearIsometry.id) (norm_ket (false, 0, ())) 0 0 le_rfl 1
  simpa using h

end PaperLib.Computability.QueryComplexity
