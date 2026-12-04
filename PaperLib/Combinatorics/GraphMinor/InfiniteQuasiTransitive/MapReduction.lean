module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.MapSplit
public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.MapGluing

/-!
# Planar Map Reduction & Surgery Helpers for Two-Disjoint-Paths Planarity

This module packages the four combinatorial-map lifting operations used in the
Robertson–Seymour–Thomassen planarity induction:

1. **Degree-`≤ 3` vertex re-insertion**: `exists_insert_deg_one`, `exists_insert_deg_two`, and
   `exists_insert_deg_le_three` (using `addLeaf`, `addEdgeInFace`, `stellarSubdivideTriangle`, and
   `exists_deleteNonEdges`).
2. **Degree-4 wheel-center deletion**: `exists_delete_wheel_center` removes a degree-4 interior
   vertex surrounded by four triangular faces and exposes the resulting 4-gon face cycle while
   preserving planarity, simplicity, connectivity, and the outer face cycle `C`.
3. **Boundary-edge uncontraction**: `exists_uncontract_boundary_edge` lifts a planar map of `G / xv`
   (`x ∈ C`, `v ∉ C`) back to `G` via `splitVertex` plus at most two `addEdgeInFace` calls whenever
   the neighbors of `x` and `v` do not interleave around `x`.

## Main declarations

* `SimpleGraph.CombMap.exists_sigma_period`
* `SimpleGraph.CombMap.exists_insert_deg_one`
* `SimpleGraph.CombMap.exists_insert_deg_two`
* `SimpleGraph.CombMap.exists_insert_deg_le_three`
* `SimpleGraph.CombMap.exists_delete_wheel_center`
* `SimpleGraph.CombMap.exists_uncontract_boundary_edge`
-/

@[expose] public section

namespace SimpleGraph

namespace CombMap

universe u v

variable {V : Type u} {D : Type v} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]

/-! ### Section 1: Basic `σ`-Orbit, Connectivity, and `inRotArc` Helpers -/

/-- A map with a nodup face cycle `C` of length `≥ 3` and connected underlying graph has no
isolated vertices. -/
lemma noIsolated_of_faceCycle (M : CombMap V D) (hconn : M.toSimpleGraph.Connected)
    {C : List V} (h3 : 3 ≤ C.length) (hnd : C.Nodup) :
    ∀ v : V, ∃ d : D, M.src d = v := by
  have hcard : 2 ≤ Fintype.card V := by
    have hle : (Finset.image C.get Finset.univ).card ≤ Fintype.card V := Finset.card_le_univ _
    rw [Finset.card_image_of_injective _ (List.nodup_iff_injective_get.mp hnd),
      Finset.card_univ, Fintype.card_fin] at hle
    omega
  exact noIsolated_of_connected M hconn hcard

/-- Every dart `d₀` has an exact positive `σ`-period `deg` such that `(M.σ ^ deg) d₀ = d₀` and
`(M.σ ^ t) d₀ ≠ d₀` for `0 < t < deg`, and `t ↦ (M.σ ^ t) d₀` enumerates all darts with
`M.src d = M.src d₀`. -/
theorem exists_sigma_period (M : CombMap V D) (d₀ : D) :
    ∃ deg : ℕ, 0 < deg ∧ (M.σ ^ deg) d₀ = d₀ ∧
      (∀ t, 0 < t → t < deg → (M.σ ^ t) d₀ ≠ d₀) ∧
      (∀ d : D, M.src d = M.src d₀ ↔ ∃ t < deg, (M.σ ^ t) d₀ = d) := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ (M.σ ^ n) d₀ = d₀ := by
    have hpos : 0 < orderOf M.σ := orderOf_pos M.σ
    exact ⟨orderOf M.σ, hpos, by rw [pow_orderOf_eq_one, Equiv.Perm.one_apply]⟩
  let deg := Nat.find hex
  have hdeg : 0 < deg ∧ (M.σ ^ deg) d₀ = d₀ := Nat.find_spec hex
  have hmin : ∀ t, 0 < t → t < deg → (M.σ ^ t) d₀ ≠ d₀ := fun t ht0 ht hEq ↦
    Nat.find_min hex ht ⟨ht0, hEq⟩
  refine ⟨deg, hdeg.1, hdeg.2, hmin, fun d ↦ ⟨fun hsrc ↦ ?_, ?_⟩⟩
  · obtain ⟨n, rfl⟩ := M.σ_trans d₀ d hsrc.symm
    refine ⟨n % deg, Nat.mod_lt _ hdeg.1, ?_⟩
    have hfix : ∀ m : ℕ, ((M.σ ^ deg) ^ m) d₀ = d₀ := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hdeg.2]
    have hdiv : n = n % deg + deg * (n / deg) := by
      rw [add_comm]; exact (Nat.div_add_mod n deg).symm
    conv_rhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, pow_mul, hfix]
  · rintro ⟨t, _, rfl⟩; exact M.src_σ_pow t d₀

/-- Injectivity of `t ↦ (M.σ ^ t) d₀` on `t < deg`. -/
lemma σ_pow_injective_of_period (M : CombMap V D) {d₀ : D} {deg : ℕ}
    (hmin : ∀ t, 0 < t → t < deg → (M.σ ^ t) d₀ ≠ d₀)
    {t₁ t₂ : ℕ} (h₁ : t₁ < deg) (h₂ : t₂ < deg)
    (heq : (M.σ ^ t₁) d₀ = (M.σ ^ t₂) d₀) : t₁ = t₂ := by
  by_contra hne
  wlog hlt : t₁ < t₂ generalizing t₁ t₂
  · exact this h₂ h₁ heq.symm (Ne.symm hne) (by omega)
  have hdiff : (M.σ ^ (t₂ - t₁)) d₀ = d₀ := by
    apply (M.σ ^ t₁).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, show t₁ + (t₂ - t₁) = t₂ by omega]
    exact heq.symm
  exact hmin (t₂ - t₁) (by omega) (by omega) hdiff

/-- Characterization of `inRotArc ((M.σ ^ a) d₀) ((M.σ ^ b) d₀)` along the `σ`-orbit at `d₀`
for `0 < a < b < deg`, proved solely from the public `inRotArc` API. -/
lemma inRotArc_σ_pow_iff (M : CombMap V D) {d₀ : D} {deg a b : ℕ}
    (hpow : (M.σ ^ deg) d₀ = d₀) (hmin : ∀ t, 0 < t → t < deg → (M.σ ^ t) d₀ ≠ d₀)
    (ha : 0 < a) (hab : a < b) (hb : b < deg) :
    ∀ t < deg, M.inRotArc ((M.σ ^ a) d₀) ((M.σ ^ b) d₀) ((M.σ ^ t) d₀) ↔ a ≤ t ∧ t < b := by
  let ds := (M.σ ^ a) d₀
  let de := (M.σ ^ b) d₀
  have hne : ds ≠ de := fun h ↦ by
    have := M.σ_pow_injective_of_period hmin (by omega) hb h; omega
  have hσ_symm_s : M.σ.symm ds = (M.σ ^ (a - 1)) d₀ := by
    apply M.σ.injective
    rw [M.σ.apply_symm_apply, ← Equiv.Perm.mul_apply, ← pow_succ', show a - 1 + 1 = a by omega]
  have hσ_symm_e : M.σ.symm de = (M.σ ^ (b - 1)) d₀ := by
    apply M.σ.injective
    rw [M.σ.apply_symm_apply, ← Equiv.Perm.mul_apply, ← pow_succ', show b - 1 + 1 = b by omega]
  have h_in : ∀ k, a + k < b → M.inRotArc ds de ((M.σ ^ (a + k)) d₀) := by
    intro k hk
    induction k with
    | zero => simpa [ds] using M.inRotArc_start hne
    | succ k ih =>
      have h1 : (M.σ ^ (a + (k + 1))) d₀ = M.σ ((M.σ ^ (a + k)) d₀) := by
        rw [show a + (k + 1) = (a + k) + 1 by omega, pow_succ', Equiv.Perm.mul_apply]
      rw [h1, M.inRotArc_σ_iff]
      · exact ih (by omega)
      · rw [hσ_symm_s]; intro h
        have := M.σ_pow_injective_of_period hmin (by omega) (by omega) h; omega
      · rw [hσ_symm_e]; intro h
        have := M.σ_pow_injective_of_period hmin (by omega) (by omega) h; omega
  have h_hi : ∀ k, b + k < deg → ¬ M.inRotArc ds de ((M.σ ^ (b + k)) d₀) := by
    intro k hk
    induction k with
    | zero => simp [de]
    | succ k ih =>
      have h1 : (M.σ ^ (b + (k + 1))) d₀ = M.σ ((M.σ ^ (b + k)) d₀) := by
        rw [show b + (k + 1) = (b + k) + 1 by omega, pow_succ', Equiv.Perm.mul_apply]
      rw [h1, M.inRotArc_σ_iff]
      · exact ih (by omega)
      · rw [hσ_symm_s]; intro h
        have := M.σ_pow_injective_of_period hmin (by omega) (by omega) h; omega
      · rw [hσ_symm_e]; intro h
        have := M.σ_pow_injective_of_period hmin (by omega) (by omega) h; omega
  have h_lo_zero : ¬ M.inRotArc ds de d₀ := by
    have h1 : d₀ = M.σ ((M.σ ^ (deg - 1)) d₀) := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', show deg - 1 + 1 = deg by omega, hpow]
    rw [h1, M.inRotArc_σ_iff]
    · have := h_hi (deg - 1 - b) (by omega)
      rwa [show b + (deg - 1 - b) = deg - 1 by omega] at this
    · rw [hσ_symm_s]; intro h
      have := M.σ_pow_injective_of_period hmin (by omega) (by omega) h; omega
    · rw [hσ_symm_e]; intro h
      have := M.σ_pow_injective_of_period hmin (by omega) (by omega) h; omega
  have h_lo : ∀ t < a, ¬ M.inRotArc ds de ((M.σ ^ t) d₀) := by
    intro t ht
    induction t with
    | zero => simpa [pow_zero] using h_lo_zero
    | succ t ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, M.inRotArc_σ_iff]
      · exact ih (by omega)
      · rw [hσ_symm_s]; intro h
        have := M.σ_pow_injective_of_period hmin (by omega) (by omega) h; omega
      · rw [hσ_symm_e]; intro h
        have := M.σ_pow_injective_of_period hmin (by omega) (by omega) h; omega
  intro t ht
  by_cases h1 : t < a
  · exact ⟨fun h ↦ absurd h (h_lo t h1), fun h ↦ by omega⟩
  · by_cases h2 : t < b
    · have hmem := h_in (t - a) (by omega)
      rw [show a + (t - a) = t by omega] at hmem
      exact ⟨fun _ ↦ ⟨by omega, h2⟩, fun _ ↦ hmem⟩
    · have hmem := h_hi (t - b) (by omega)
      rw [show b + (t - b) = t by omega] at hmem
      exact ⟨fun h ↦ absurd h hmem, fun h ↦ by omega⟩

omit [Fintype V] [DecidableEq V] in
/-- Adding a new vertex `none : Option V` with at least one neighbor in a connected graph `G`
on `V` yields a connected graph on `Option V`. -/
private lemma connected_option_of_exists_adj {G : SimpleGraph V} (hconn : G.Connected)
    {G' : SimpleGraph (Option V)}
    (hsub : ∀ a b : V, G.Adj a b → G'.Adj (some a) (some b))
    {x₀ : V} (hx₀ : G'.Adj none (some x₀)) : G'.Connected := by
  have hreach_some : ∀ a b : V, G'.Reachable (some a) (some b) := fun a b ↦ by
    obtain ⟨w⟩ := hconn a b
    induction w with
    | nil => exact Reachable.refl _
    | @cons u v t huv _ ih => exact (hsub u v huv).reachable.trans ih
  refine ⟨fun u v ↦ ?_⟩
  cases u with
  | none =>
    cases v with
    | none => exact Reachable.refl _
    | some b => exact hx₀.reachable.trans (hreach_some x₀ b)
  | some a =>
    cases v with
    | none => exact (hreach_some a x₀).trans hx₀.symm.reachable
    | some b => exact hreach_some a b

/-! ### Section 2: Re-inserting a Vertex of Degree `≤ 3` -/

/-- Re-insert a new degree-1 vertex `none : Option V` adjacent to `x : V`, preserving planarity,
simplicity, connectivity, and the outer face cycle `C`. -/
theorem exists_insert_deg_one (M : CombMap V D) (hP : M.IsPlanar) (hS : M.IsSimple)
    (hconn : M.toSimpleGraph.Connected) {C : List V} {d_out : D}
    (h3 : 3 ≤ C.length) (hnd : C.Nodup) (hfc : M.IsFaceCycleAt C d_out) (x : V) :
    ∃ (D' : Type v) (_ : Fintype D') (_ : DecidableEq D') (M' : CombMap (Option V) D'),
      M'.IsPlanar ∧ M'.IsSimple ∧ M'.toSimpleGraph.Connected ∧ M'.HasFaceCycle (C.map some) ∧
      ∀ a b : Option V, M'.toSimpleGraph.Adj a b ↔
        match a, b with
        | some u, some w => M.toSimpleGraph.Adj u w
        | some u, none => u = x
        | none, some w => w = x
        | none, none => False := by
  have hno := M.noIsolated_of_faceCycle hconn h3 hnd
  have hpos : 0 < C.length := by omega
  have hex_dart : ∃ d_after : D, M.src d_after = x ∧ M.faceOf (M.α d_after) ≠ M.faceOf d_out := by
    obtain ⟨d, hd⟩ := hno x
    by_cases hf : M.faceOf (M.α d) = M.faceOf d_out
    · obtain ⟨i, hi⟩ := (hfc.mem_orbit_iff hpos (M.α d)).mp hf
      let i' : Fin C.length := ⟨(i.1 + 1) % C.length, Nat.mod_lt _ hpos⟩
      refine ⟨(M.φ ^ i'.1) d_out, ?_, hfc.α_not_sameFace h3 hnd i'⟩
      rw [hfc.src_pow i', ← hfc.tgt_pow hpos i, ← hi, M.tgt_α, hd]
    · exact ⟨d, hd, hf⟩
  obtain ⟨d_after, hsrc, hdiff⟩ := hex_dart
  let M' := M.addLeaf d_after
  have hadj : ∀ a b : Option V, M'.toSimpleGraph.Adj a b ↔
      match a, b with
      | some u, some w => M.toSimpleGraph.Adj u w
      | some u, none => u = x
      | none, some w => w = x
      | none, none => False := fun a b ↦ by
    rw [M.toSimpleGraph_addLeaf_adj d_after, hsrc]
    cases a <;> cases b <;> rfl
  have hconn' : M'.toSimpleGraph.Connected :=
    connected_option_of_exists_adj hconn (fun a b h ↦ (hadj (some a) (some b)).mpr h)
      ((hadj none (some x)).mpr rfl)
  exact ⟨D ⊕ Bool, inferInstance, inferInstance, M',
    M.isPlanar_addLeaf d_after hno hP, M.isSimple_addLeaf hS d_after,
    hconn', ⟨_, hfc.addLeaf hdiff⟩, hadj⟩

/-- Re-insert a new degree-2 vertex `none : Option V` adjacent to the endpoints of an edge
`x — y` of `M`, preserving planarity, simplicity, connectivity, and the outer face cycle `C`. -/
theorem exists_insert_deg_two (M : CombMap V D) (hP : M.IsPlanar) (hS : M.IsSimple)
    (hconn : M.toSimpleGraph.Connected) {C : List V} {d_out : D}
    (h3 : 3 ≤ C.length) (hnd : C.Nodup) (hfc : M.IsFaceCycleAt C d_out)
    {x y : V} (hxy : M.toSimpleGraph.Adj x y) :
    ∃ (D' : Type v) (_ : Fintype D') (_ : DecidableEq D') (M' : CombMap (Option V) D'),
      M'.IsPlanar ∧ M'.IsSimple ∧ M'.toSimpleGraph.Connected ∧ M'.HasFaceCycle (C.map some) ∧
      ∀ a b : Option V, M'.toSimpleGraph.Adj a b ↔
        match a, b with
        | some u, some w => M.toSimpleGraph.Adj u w
        | some u, none => u = x ∨ u = y
        | none, some w => w = x ∨ w = y
        | none, none => False := by
  have hno := M.noIsolated_of_faceCycle hconn h3 hnd
  have hpos : 0 < C.length := by omega
  rcases hxy with ⟨hne_xy, d, hsd, htd⟩
  have hex_e : ∃ e : D, M.faceOf e ≠ M.faceOf d_out ∧
      ((M.src e = x ∧ M.tgt e = y) ∨ (M.src e = y ∧ M.tgt e = x)) := by
    by_cases hf : M.faceOf d = M.faceOf d_out
    · obtain ⟨i, hi⟩ := (hfc.mem_orbit_iff hpos d).mp hf
      refine ⟨M.α d, ?_, Or.inr ⟨by rw [M.src_α, htd], by rw [M.tgt_α, hsd]⟩⟩
      rw [hi]; exact hfc.α_not_sameFace h3 hnd i
    · exact ⟨d, hf, Or.inl ⟨hsd, htd⟩⟩
  obtain ⟨e, he_diff, he_ends⟩ := hex_e
  let M₁ := M.addLeaf (M.α e)
  have hP₁ : M₁.IsPlanar := M.isPlanar_addLeaf (M.α e) hno hP
  have hS₁ : M₁.IsSimple := M.isSimple_addLeaf hS (M.α e)
  have hno₁ : ∀ a : Option V, ∃ z : D ⊕ Bool, M₁.src z = a := fun a ↦ by
    cases a with
    | none => exact ⟨Sum.inr true, rfl⟩
    | some u => obtain ⟨z, hz⟩ := hno u; exact ⟨Sum.inl z, congrArg some hz⟩
  have hαα : M.α (M.α e) = e := M.α_invol e
  have hfc₁ : M₁.IsFaceCycleAt (C.map some) (Sum.inl d_out) :=
    hfc.addLeaf (by rw [hαα]; exact he_diff)
  let ep : D := M.φ.symm e
  have hep_ne : ep ≠ e := fun h ↦ by
    have h1 : M.tgt ep = M.src e := by rw [← M.src_φ, M.φ.apply_symm_apply]
    rw [h] at h1; exact (hS.1 e).symm h1
  have hφ₁_ep : M₁.φ (Sum.inl ep) = Sum.inl e := by
    rw [M.addLeaf_φ_inl_of_ne (M.α e) ep (by rw [hαα]; exact hep_ne)]
    exact congrArg Sum.inl (M.φ.apply_symm_apply e)
  have hφ₁_e : M₁.φ (Sum.inl e) = Sum.inr false := by
    simpa [hαα] using M.addLeaf_φ_α_after (M.α e)
  have hface_f_ep : M₁.faceOf (Sum.inr false) = M₁.faceOf (Sum.inl ep) := by
    rw [← hφ₁_e, M₁.faceOf_φ, ← hφ₁_ep, M₁.faceOf_φ]
  have hdiff₁ : M₁.faceOf (Sum.inr false) ≠ M₁.faceOf (Sum.inl d_out) := by
    intro hf
    rw [← hφ₁_e, M₁.faceOf_φ] at hf
    have hpos' : 0 < (C.map some).length := by simpa using hpos
    obtain ⟨i, hi⟩ := (hfc₁.mem_orbit_iff hpos' (Sum.inl e)).mp hf
    have hpow : ∀ n : ℕ, (M₁.φ ^ n) (Sum.inl d_out) = Sum.inl ((M.φ ^ n) d_out) := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
        apply M.addLeaf_φ_inl_of_ne
        intro hEq; rw [hαα] at hEq
        exact he_diff (by rw [← hEq, M.faceOf_φ_pow])
    rw [hpow] at hi
    exact he_diff (by rw [Sum.inl.inj hi, M.faceOf_φ_pow])
  have hne_d : (Sum.inr false : D ⊕ Bool) ≠ Sum.inl ep := by simp
  let M₂ := M₁.addEdgeInFace hface_f_ep hne_d
  have ht_f : M₁.tgt (Sum.inr false) = none := rfl
  have ht_ep : M₁.tgt (Sum.inl ep) = some (M.src e) := by
    change some (M.tgt ep) = some (M.src e)
    rw [← M.src_φ, M.φ.apply_symm_apply]
  have hsrc_αe : M.src (M.α e) = M.tgt e := M.src_α e
  have hP₂ : M₂.IsPlanar := M₁.isPlanar_addEdgeInFace hface_f_ep hne_d hno₁ hP₁
  have hS₂ : M₂.IsSimple := M₁.isSimple_addEdgeInFace hS₁ hface_f_ep hne_d
    (by rw [ht_f, ht_ep]; simp)
    (by rw [ht_f, ht_ep, M.toSimpleGraph_addLeaf_adj, hsrc_αe]; exact hS.1 e)
  have hfc₂ : M₂.IsFaceCycleAt (C.map some) (Sum.inl (Sum.inl d_out)) :=
    hfc₁.addEdgeInFace hface_f_ep hne_d hdiff₁
  have hadj : ∀ a b : Option V, M₂.toSimpleGraph.Adj a b ↔
      match a, b with
      | some u, some w => M.toSimpleGraph.Adj u w
      | some u, none => u = x ∨ u = y
      | none, some w => w = x ∨ w = y
      | none, none => False := fun a b ↦ by
    rw [M₁.toSimpleGraph_addEdgeInFace_adj hface_f_ep hne_d (by rw [ht_f, ht_ep]; simp),
      M.toSimpleGraph_addLeaf_adj, hsrc_αe, ht_f, ht_ep, Sym2.eq_iff]
    cases a with
    | none =>
      cases b with
      | none => simp
      | some w =>
        simp only [Option.some.injEq, false_and, or_false, reduceCtorEq, true_and]
        rcases he_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, or_comm]
    | some u =>
      cases b with
      | none =>
        simp only [Option.some.injEq, and_false, reduceCtorEq, and_true]
        rcases he_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, or_comm]
      | some w => simp
  have hconn₂ : M₂.toSimpleGraph.Connected :=
    connected_option_of_exists_adj hconn (fun a b h ↦ (hadj (some a) (some b)).mpr h)
      ((hadj none (some x)).mpr (Or.inl rfl))
  exact ⟨(D ⊕ Bool) ⊕ Bool, inferInstance, inferInstance, M₂, hP₂, hS₂, hconn₂, ⟨_, hfc₂⟩, hadj⟩

/-- Combined degree-`≤ 3` re-insertion: given a simple connected planar map `M` on `V` with outer
face cycle `C` (`3 ≤ C.length`, `C.Nodup`), and a target graph `G` on `Option V` such that
`G` agrees with `M.toSimpleGraph` on `some u, some w` except possibly deleting non-`C` edges among
`N_G(none)`, and either:
- `N_G(none) = {some x}` (degree 1),
- `N_G(none) = {some x, some y}` with `M.toSimpleGraph.Adj x y` (degree 2), or
- `N_G(none) = {some x, some y, some z}` bounding an exact triangular face `d₀` of `M` distinct
  from `d_out` (degree 3),
produces a simple planar map `M'` on `Option V` with `M'.toSimpleGraph = G` and
`M'.HasFaceCycle (C.map some)`. -/
theorem exists_insert_deg_le_three (M : CombMap V D) (hP : M.IsPlanar) (hS : M.IsSimple)
    (hconn : M.toSimpleGraph.Connected) {C : List V} {d_out : D}
    (h3 : 3 ≤ C.length) (hnd : C.Nodup) (hfc : M.IsFaceCycleAt C d_out)
    {G : SimpleGraph (Option V)}
    (hG_some : ∀ u w : V, G.Adj (some u) (some w) → M.toSimpleGraph.Adj u w)
    (hG_C : ∀ i : Fin C.length, G.Adj (some (C.get i))
      (some (C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩)))
    (hcase :
      (∃ x : V, ∀ u : V, G.Adj none (some u) ↔ u = x) ∨
      (∃ x y : V, M.toSimpleGraph.Adj x y ∧
        ∀ u : V, G.Adj none (some u) ↔ u = x ∨ u = y) ∨
      (∃ d₀ : D, (M.φ ^ 3) d₀ = d₀ ∧ M.faceOf d₀ ≠ M.faceOf d_out ∧
        M.src d₀ ≠ M.tgt d₀ ∧ M.tgt d₀ ≠ M.tgt (M.φ d₀) ∧ M.tgt (M.φ d₀) ≠ M.src d₀ ∧
        ∀ u : V, G.Adj none (some u) ↔
          u = M.src d₀ ∨ u = M.tgt d₀ ∨ u = M.tgt (M.φ d₀))) :
    ∃ (D' : Type v) (_ : Fintype D') (_ : DecidableEq D') (M' : CombMap (Option V) D'),
      M'.IsPlanar ∧ M'.IsSimple ∧ M'.toSimpleGraph = G ∧ M'.HasFaceCycle (C.map some) := by
  have hno := M.noIsolated_of_faceCycle hconn h3 hnd
  have hpos : 0 < C.length := by omega
  have hC_map_sub : ∀ i : Fin (C.map some).length,
      G.Adj ((C.map some).get i)
        ((C.map some).get ⟨(i.1 + 1) % (C.map some).length,
          Nat.mod_lt _ (by simp; omega)⟩) := fun i ↦ by
    have hi : i.1 < C.length := by simpa using i.2
    simp only [List.get_eq_getElem, List.getElem_map, List.length_map]
    exact hG_C ⟨i.1, hi⟩
  have h3_map : 3 ≤ (C.map some).length := by simpa using h3
  rcases hcase with ⟨x, hx⟩ | ⟨x, y, hxy, hxy_iff⟩ | ⟨d₀, htri, hdiff, hnd3a, hnd3b, hnd3c, h3_iff⟩
  · obtain ⟨D₁, _, _, M₁, hP₁, hS₁, _, hF₁, hadj₁⟩ :=
      M.exists_insert_deg_one hP hS hconn h3 hnd hfc x
    have hle : G ≤ M₁.toSimpleGraph := fun a b hab ↦ by
      rw [hadj₁]
      cases a with
      | none =>
        cases b with
        | none => exact absurd hab (G.loopless.irrefl _)
        | some w => exact (hx w).mp hab
      | some u =>
        cases b with
        | none => exact (hx u).mp hab.symm
        | some w => exact hG_some u w hab
    exact M₁.exists_deleteNonEdges hP₁ hS₁ hle h3_map hF₁ hC_map_sub
  · obtain ⟨D₁, _, _, M₁, hP₁, hS₁, _, hF₁, hadj₁⟩ :=
      M.exists_insert_deg_two hP hS hconn h3 hnd hfc hxy
    have hle : G ≤ M₁.toSimpleGraph := fun a b hab ↦ by
      rw [hadj₁]
      cases a with
      | none =>
        cases b with
        | none => exact absurd hab (G.loopless.irrefl _)
        | some w => exact (hxy_iff w).mp hab
      | some u =>
        cases b with
        | none => exact (hxy_iff u).mp hab.symm
        | some w => exact hG_some u w hab
    exact M₁.exists_deleteNonEdges hP₁ hS₁ hle h3_map hF₁ hC_map_sub
  · obtain ⟨D₁, _, _, M₁, hP₁, hS₁, hF₁, hadj₁⟩ :=
      M.stellarSubdivideTriangle hP hS hno hpos hfc htri hdiff ⟨hnd3a, hnd3b, hnd3c⟩
    have hle : G ≤ M₁.toSimpleGraph := fun a b hab ↦ by
      rw [hadj₁]
      cases a with
      | none =>
        cases b with
        | none => exact absurd hab (G.loopless.irrefl _)
        | some w => exact (h3_iff w).mp hab
      | some u =>
        cases b with
        | none => exact (h3_iff u).mp hab.symm
        | some w => exact hG_some u w hab
    exact M₁.exists_deleteNonEdges hP₁ hS₁ hle h3_map hF₁ hC_map_sub

/-! ### Section 3: Deleting a Degree-4 Wheel Center Surrounded by Four Triangular Faces -/

/-- Delete a degree-4 interior vertex `v₀` surrounded by four triangular faces in a simple
connected planar combinatorial map `M`, producing a simple connected planar map `M'` on
`{u : V // u ≠ v₀}` that preserves the outer face cycle `C` and exposes the 4-gon face cycle
`[s₀, s₃, s₂, s₁]` (where `sᵢ = M.tgt eᵢ` in cyclic `σ`-order around `v₀`). -/
theorem exists_delete_wheel_center (M : CombMap V D) (hP : M.IsPlanar) (hS : M.IsSimple)
    (hconn : M.toSimpleGraph.Connected) {C : List V} {d_out : D}
    (h3 : 3 ≤ C.length) (hnd : C.Nodup) (hfc : M.IsFaceCycleAt C d_out)
    {v₀ : V} (hv₀ : v₀ ∉ C)
    (e : Fin 4 → D)
    (hsrc_e : ∀ i : Fin 4, M.src (e i) = v₀)
    (hσ_e : M.σ (e 0) = e 1 ∧ M.σ (e 1) = e 2 ∧ M.σ (e 2) = e 3 ∧ M.σ (e 3) = e 0)
    (he_inj : Function.Injective e)
    (htri : ∀ i : Fin 4, (M.φ ^ 3) (e i) = e i) :
    let V' := {u : V // u ≠ v₀}
    let C' : List V' := C.pmap (fun u hu ↦ ⟨u, hu⟩) (fun u hu h ↦ hv₀ (h ▸ hu))
    let s : Fin 4 → V' := fun i ↦ ⟨M.tgt (e i), by rw [← hsrc_e i]; exact (hS.1 (e i)).symm⟩
    ∃ (D' : Type v) (_ : Fintype D') (_ : DecidableEq D') (M' : CombMap V' D'),
      M'.IsPlanar ∧ M'.IsSimple ∧ M'.toSimpleGraph.Connected ∧
      (∃ d_out' d_4 : D', M'.IsFaceCycleAt C' d_out' ∧
        M'.IsFaceCycleAt [s 0, s 3, s 2, s 1] d_4 ∧ M'.faceOf d_out' ≠ M'.faceOf d_4) ∧
      ∀ a b : V', M'.toSimpleGraph.Adj a b ↔ M.toSimpleGraph.Adj a.1 b.1 := by
  classical
  intro V' C' s
  have hpos : 0 < C.length := by omega
  have hno := M.noIsolated_of_faceCycle hconn h3 hnd
  -- Every dart with `M.src d = v₀` is `e i` for some `i : Fin 4`.
  have hall_v0 : ∀ d : D, M.src d = v₀ → ∃ i : Fin 4, e i = d := fun d hd ↦ by
    obtain ⟨n, rfl⟩ := M.σ_trans (e 0) d ((hsrc_e 0).trans hd.symm)
    have hpow4 : ∀ k : ℕ, ∃ i : Fin 4, (M.σ ^ k) (e 0) = e i := fun k ↦ by
      induction k with
      | zero => exact ⟨0, rfl⟩
      | succ k ih =>
        obtain ⟨i, hi⟩ := ih
        rw [pow_succ', Equiv.Perm.mul_apply, hi]
        fin_cases i
        · exact ⟨1, hσ_e.1⟩
        · exact ⟨2, hσ_e.2.1⟩
        · exact ⟨3, hσ_e.2.2.1⟩
        · exact ⟨0, hσ_e.2.2.2⟩
    obtain ⟨i, hi⟩ := hpow4 n
    exact ⟨i, hi.symm⟩
  -- Previous index mod 4 on `Fin 4`.
  let prev4 : Fin 4 → Fin 4 := fun i ↦
    match i with | 0 => 3 | 1 => 0 | 2 => 1 | 3 => 2
  let next4 : Fin 4 → Fin 4 := fun i ↦
    match i with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0
  have hσ_next : ∀ i : Fin 4, M.σ (e i) = e (next4 i) := fun i ↦ by
    fin_cases i <;> simp [next4, hσ_e]
  have hσ_prev : ∀ i : Fin 4, M.σ (e (prev4 i)) = e i := fun i ↦ by
    fin_cases i <;> simp [prev4, hσ_e]
  have hnext_prev : ∀ i : Fin 4, next4 (prev4 i) = i := fun i ↦ by fin_cases i <;> rfl
  have hprev_next : ∀ i : Fin 4, prev4 (next4 i) = i := fun i ↦ by fin_cases i <;> rfl
  -- Boundary darts `b i = M.φ (e i)` running `s i → s (prev4 i)`.
  let b : Fin 4 → D := fun i ↦ M.φ (e i)
  have hφ_b : ∀ i : Fin 4, M.φ (b i) = M.α (e (prev4 i)) := fun i ↦ by
    have h1 : M.φ (M.φ (b i)) = e i := by simpa [b, pow_succ'] using htri i
    have h2 : M.σ (M.α (M.φ (b i))) = e i := by rw [← M.φ_apply]; exact h1
    have h3 : M.α (M.φ (b i)) = e (prev4 i) := M.σ.injective (h2.trans (hσ_prev i).symm)
    rw [← h3, M.α_invol]
  have hsrc_b : ∀ i : Fin 4, M.src (b i) = (s i).1 := fun i ↦ M.src_φ (e i)
  have htgt_b : ∀ i : Fin 4, M.tgt (b i) = (s (prev4 i)).1 := fun i ↦ by
    rw [← M.src_φ, hφ_b i, M.src_α]
  have hs_inj : Function.Injective s := fun i j hij ↦
    he_inj (hS.2 (e i) (e j) ((hsrc_e i).trans (hsrc_e j).symm) (congrArg Subtype.val hij))
  have hb_inj : Function.Injective b := fun i j hij ↦ he_inj (M.φ.injective hij)
  have hσ_αe : ∀ i : Fin 4, M.σ (M.α (e i)) = b i := fun i ↦ (M.φ_apply (e i)).symm
  have hσ_αb : ∀ i : Fin 4, M.σ (M.α (b (next4 i))) = M.α (e i) := fun i ↦ by
    rw [← M.φ_apply, hφ_b (next4 i), hprev_next i]
  -- Darts kept after deleting `v₀` and its 4 incident edges.
  let D' := {d : D // M.src d ≠ v₀ ∧ M.tgt d ≠ v₀}
  have hb_mem : ∀ i : Fin 4, M.src (b i) ≠ v₀ ∧ M.tgt (b i) ≠ v₀ := fun i ↦
    ⟨by rw [hsrc_b i]; exact (s i).2, by rw [htgt_b i]; exact (s (prev4 i)).2⟩
  let b' : Fin 4 → D' := fun i ↦ ⟨b i, hb_mem i⟩
  have hα_closed : ∀ d : D', M.src (M.α d.1) ≠ v₀ ∧ M.tgt (M.α d.1) ≠ v₀ := fun d ↦
    ⟨by rw [M.src_α]; exact d.2.2, by rw [M.tgt_α]; exact d.2.1⟩
  let α' : Equiv.Perm D' :=
    { toFun := fun d ↦ ⟨M.α d.1, hα_closed d⟩
      invFun := fun d ↦ ⟨M.α d.1, hα_closed d⟩
      left_inv := fun d ↦ Subtype.ext (M.α_invol d.1)
      right_inv := fun d ↦ Subtype.ext (M.α_invol d.1) }
  -- Define `σ'` on `D'`: at `s i`, skip `M.α (e i)` by routing `M.α (b (next4 i)) ↦ b i`.
  have hαe_eq_iff : ∀ d : D, M.tgt d = v₀ ↔ ∃ i : Fin 4, M.α (e i) = d := fun d ↦ by
    constructor
    · intro ht
      obtain ⟨i, hi⟩ := hall_v0 (M.α d) (by rw [M.src_α]; exact ht)
      exact ⟨i, by rw [hi, M.α_invol]⟩
    · rintro ⟨i, rfl⟩; rw [M.tgt_α]; exact hsrc_e i
  have hαb_ne_αe : ∀ i j : Fin 4, M.α (b i) ≠ M.α (e j) := fun i j h ↦ by
    have h1 := M.α.injective h
    exact (hb_mem i).1 (by rw [h1, hsrc_e j])
  have hαb_inj : Function.Injective (fun i ↦ M.α (b (next4 i))) := fun i j h ↦ by
    have h1 := hb_inj (M.α.injective h)
    rw [← hprev_next i, ← hprev_next j, h1]
  have hσ_step_mem : ∀ d : D',
      M.src (if M.tgt (M.σ d.1) = v₀ then M.σ (M.σ d.1) else M.σ d.1) ≠ v₀ ∧
      M.tgt (if M.tgt (M.σ d.1) = v₀ then M.σ (M.σ d.1) else M.σ d.1) ≠ v₀ := fun d ↦ by
    by_cases ht : M.tgt (M.σ d.1) = v₀
    · simp only [ht, ↓reduceIte]
      obtain ⟨i, hi⟩ := (hαe_eq_iff (M.σ d.1)).mp ht
      rw [← hi, hσ_αe i]
      exact hb_mem i
    · simp only [ht, ↓reduceIte]
      exact ⟨by rw [M.src_σ]; exact d.2.1, ht⟩
  let σFun : D' → D' := fun d ↦
    ⟨if M.tgt (M.σ d.1) = v₀ then M.σ (M.σ d.1) else M.σ d.1, hσ_step_mem d⟩
  have hσ_inv_mem : ∀ d : D',
      M.src (if M.tgt (M.σ.symm d.1) = v₀ then M.σ.symm (M.σ.symm d.1) else M.σ.symm d.1) ≠ v₀ ∧
      M.tgt (if M.tgt (M.σ.symm d.1) = v₀ then M.σ.symm (M.σ.symm d.1) else M.σ.symm d.1) ≠ v₀ :=
    fun d ↦ by
      by_cases ht : M.tgt (M.σ.symm d.1) = v₀
      · simp only [ht, ↓reduceIte]
        obtain ⟨i, hi⟩ := (hαe_eq_iff (M.σ.symm d.1)).mp ht
        have hprev_eq : M.σ.symm (M.α (e i)) = M.α (b (next4 i)) := by
          apply M.σ.injective; rw [M.σ.apply_symm_apply, hσ_αb i]
        rw [← hi, hprev_eq]
        exact ⟨by rw [M.src_α]; exact (hb_mem _).2, by rw [M.tgt_α]; exact (hb_mem _).1⟩
      · simp only [ht, ↓reduceIte]
        have hsr : M.src (M.σ.symm d.1) = M.src d.1 := by
          have := M.src_σ (M.σ.symm d.1); simpa using this.symm
        exact ⟨by rw [hsr]; exact d.2.1, ht⟩
  let σInv : D' → D' := fun d ↦
    ⟨if M.tgt (M.σ.symm d.1) = v₀ then M.σ.symm (M.σ.symm d.1) else M.σ.symm d.1, hσ_inv_mem d⟩
  have hσ_left : Function.LeftInverse σInv σFun := fun d ↦ by
    apply Subtype.ext; dsimp [σFun, σInv]
    by_cases ht : M.tgt (M.σ d.1) = v₀
    · simp [ht]
    · simp [ht, d.2.2]
  have hσ_right : Function.RightInverse σInv σFun := fun d ↦ by
    apply Subtype.ext; dsimp [σFun, σInv]
    by_cases ht : M.tgt (M.σ.symm d.1) = v₀
    · simp [ht]
    · simp [ht, d.2.2]
  let σ' : Equiv.Perm D' := ⟨σFun, σInv, hσ_left, hσ_right⟩
  let src' : D' → V' := fun d ↦ ⟨M.src d.1, d.2.1⟩
  have hsrc_σ' : ∀ d : D', src' (σ' d) = src' d := fun d ↦ by
    apply Subtype.ext; dsimp [src', σ', σFun]
    split_ifs <;> simp [M.src_σ]
  -- Transitivity of `σ'` on fibers of `src'`.
  have hσ'_trans : ∀ d₁ d₂ : D', src' d₁ = src' d₂ → ∃ n : ℕ, (σ' ^ n) d₁ = d₂ := by
    intro d₁ d₂ h12
    have hsrc_eq : M.src d₁.1 = M.src d₂.1 := congrArg Subtype.val h12
    obtain ⟨n, hn⟩ := M.σ_trans d₁.1 d₂.1 hsrc_eq
    suffices ∀ m : ℕ, ∀ x : D', (M.σ ^ m) x.1 = d₂.1 → ∃ k : ℕ, (σ' ^ k) x = d₂ from
      this n d₁ hn
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro x hx
      cases m with
      | zero => exact ⟨0, Subtype.ext hx⟩
      | succ m =>
        by_cases ht : M.tgt (M.σ x.1) = v₀
        · cases m with
          | zero =>
            rw [pow_one] at hx; rw [hx] at ht; exact absurd ht d₂.2.2
          | succ m =>
            have hstep : (σ' x).1 = M.σ (M.σ x.1) := by dsimp [σ', σFun]; simp [ht]
            have hx2 : (M.σ ^ m) (σ' x).1 = d₂.1 := by
              rw [hstep, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
                ← pow_succ, ← pow_succ]
              exact hx
            obtain ⟨k, hk⟩ := ih m (by omega) (σ' x) hx2
            exact ⟨k + 1, by rw [pow_succ, Equiv.Perm.mul_apply, hk]⟩
        · have hstep : (σ' x).1 = M.σ x.1 := by dsimp [σ', σFun]; simp [ht]
          have hx1 : (M.σ ^ m) (σ' x).1 = d₂.1 := by
            rw [hstep, ← Equiv.Perm.mul_apply, ← pow_succ]; exact hx
          obtain ⟨k, hk⟩ := ih m (by omega) (σ' x) hx1
          exact ⟨k + 1, by rw [pow_succ, Equiv.Perm.mul_apply, hk]⟩
  let M' : CombMap V' D' :=
    { α := α'
      α_invol := fun d ↦ Subtype.ext (M.α_invol d.1)
      α_ne := fun d h ↦ M.α_ne d.1 (congrArg Subtype.val h)
      σ := σ'
      src := src'
      src_σ := hsrc_σ'
      σ_trans := hσ'_trans }
  -- Underlying graph of `M'` is exact `M.toSimpleGraph` restricted to `V'`.
  have hadj : ∀ a b : V', M'.toSimpleGraph.Adj a b ↔ M.toSimpleGraph.Adj a.1 b.1 := fun a b ↦ by
    simp only [toSimpleGraph_adj]
    constructor
    · rintro ⟨hne, d, hs, ht⟩
      exact ⟨fun h ↦ hne (Subtype.ext h), d.1, congrArg Subtype.val hs, congrArg Subtype.val ht⟩
    · rintro ⟨hne, d, hs, ht⟩
      have hd : M.src d ≠ v₀ ∧ M.tgt d ≠ v₀ := ⟨hs ▸ a.2, ht ▸ b.2⟩
      exact ⟨fun h ↦ hne (congrArg Subtype.val h), ⟨d, hd⟩, Subtype.ext hs, Subtype.ext ht⟩
  have hS' : M'.IsSimple :=
    ⟨fun d h ↦ hS.1 d.1 (congrArg Subtype.val h),
     fun d₁ d₂ hs ht ↦ Subtype.ext (hS.2 d₁.1 d₂.1
       (congrArg Subtype.val hs) (congrArg Subtype.val ht))⟩
  -- Action of `M'.φ` on `b' i` and on all other darts.
  have hφ'_b : ∀ i : Fin 4, M'.φ (b' (next4 i)) = b' i := fun i ↦ by
    apply Subtype.ext
    change (if M.tgt (M.σ (M.α (b (next4 i)))) = v₀
      then M.σ (M.σ (M.α (b (next4 i)))) else M.σ (M.α (b (next4 i)))) = b i
    rw [hσ_αb i]
    have ht : M.tgt (M.α (e i)) = v₀ := by rw [M.tgt_α]; exact hsrc_e i
    simp [ht, hσ_αe i]
  have hφ'_other : ∀ d : D', (∀ i : Fin 4, d ≠ b' i) → (M'.φ d).1 = M.φ d.1 := fun d hnb ↦ by
    change (if M.tgt (M.σ (M.α d.1)) = v₀ then M.σ (M.σ (M.α d.1)) else M.σ (M.α d.1)) = M.φ d.1
    rw [← M.φ_apply]
    have hnt : M.tgt (M.φ d.1) ≠ v₀ := fun ht ↦ by
      obtain ⟨i, hi⟩ := (hαe_eq_iff (M.φ d.1)).mp ht
      have h1 : M.φ d.1 = M.φ (b (next4 i)) := by rw [← hi, hφ_b (next4 i), hprev_next i]
      exact hnb (next4 i) (Subtype.ext (M.φ.injective h1))
    simp [hnt]
  -- 4-gon face `[s 0, s 3, s 2, s 1]` at `b' 0`.
  have hfc_4 : M'.IsFaceCycleAt [s 0, s 3, s 2, s 1] (b' 0) := by
    have h0 : M'.φ (b' 0) = b' 3 := hφ'_b 3
    have h3' : M'.φ (b' 3) = b' 2 := hφ'_b 2
    have h2 : M'.φ (b' 2) = b' 1 := hφ'_b 1
    have h1 : M'.φ (b' 1) = b' 0 := hφ'_b 0
    refine ⟨?_, ?_⟩
    · change M'.φ (M'.φ (M'.φ (M'.φ (b' 0)))) = b' 0
      rw [h0, h3', h2, h1]
    · intro ⟨i, hi⟩
      have hi4 : i < 4 := hi
      interval_cases i
      · exact Subtype.ext (hsrc_b 0)
      · rw [pow_one, h0]; exact Subtype.ext (hsrc_b 3)
      · rw [pow_two, Equiv.Perm.mul_apply, h0, h3']; exact Subtype.ext (hsrc_b 2)
      · change M'.src (M'.φ (M'.φ (M'.φ (b' 0)))) = s 1
        rw [h0, h3', h2]; exact Subtype.ext (hsrc_b 1)
  -- Outer face cycle `C'` preserved.
  have hface_e_ne_out : ∀ i : Fin 4, M.faceOf (e i) ≠ M.faceOf d_out := fun i hf ↦ by
    obtain ⟨j, hj⟩ := (hfc.mem_orbit_iff hpos (e i)).mp hf
    have : v₀ = C.get j := by rw [← hsrc_e i, hj, hfc.src_pow j]
    exact hv₀ (this ▸ List.get_mem C j)
  have hmem_out : ∀ n : ℕ, M.src ((M.φ ^ n) d_out) ≠ v₀ ∧ M.tgt ((M.φ ^ n) d_out) ≠ v₀ :=
    fun n ↦ by
      rw [hfc.pow_mod n]
      let j : Fin C.length := ⟨n % C.length, Nat.mod_lt _ hpos⟩
      refine ⟨by rw [hfc.src_pow j]; exact fun h ↦ hv₀ (h ▸ List.get_mem C j),
        by rw [hfc.tgt_pow hpos j]; exact fun h ↦ hv₀ (h ▸ List.get_mem C _)⟩
  let d_out' : D' := ⟨d_out, hmem_out 0⟩
  have hpow_out : ∀ n : ℕ, ((M'.φ ^ n) d_out').1 = (M.φ ^ n) d_out := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
      rw [hφ'_other _ (fun i heq ↦ hface_e_ne_out i (by
        have h1 : (M.φ ^ n) d_out = M.φ (e i) := ih.symm.trans (congrArg Subtype.val heq)
        rw [← M.faceOf_φ (e i), ← h1, M.faceOf_φ_pow])), ih]
  have hfc_out' : M'.IsFaceCycleAt C' d_out' := by
    have hlenC' : C'.length = C.length := List.length_pmap
    refine ⟨Subtype.ext (by rw [hlenC', hpow_out, hfc.1]), fun i ↦ ?_⟩
    apply Subtype.ext
    change M.src (((M'.φ ^ i.1) d_out').1) = (C'.get i).1
    rw [hpow_out i.1]
    have hi : i.1 < C.length := by rw [← hlenC']; exact i.2
    have hget : (C'.get i).1 = C.get ⟨i.1, hi⟩ := by
      simp [C', List.get_eq_getElem]
    rw [hget]; exact hfc.src_pow ⟨i.1, hi⟩
  -- Connectedness of `M'.toSimpleGraph`: walks through `v₀` reroute along `[s 0, s 3, s 2, s 1]`.
  have hs_adj : ∀ i : Fin 4, M'.toSimpleGraph.Adj (s i) (s (prev4 i)) := fun i ↦
    ⟨fun h ↦ hS'.1 (b' i) (by
        apply Subtype.ext; change M.src (b i) = M.tgt (b i)
        rw [hsrc_b i, htgt_b i]; exact congrArg Subtype.val h),
      b' i, Subtype.ext (hsrc_b i), Subtype.ext (htgt_b i)⟩
  have hs_reach : ∀ i j : Fin 4, M'.toSimpleGraph.Reachable (s i) (s j) := by
    have h03 := (hs_adj 0).reachable
    have h32 := (hs_adj 3).reachable
    have h21 := (hs_adj 2).reachable
    have h10 := (hs_adj 1).reachable
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | exact Reachable.refl _
      | exact h03 | exact h32 | exact h21 | exact h10
      | exact h03.symm | exact h32.symm | exact h21.symm | exact h10.symm
      | exact h03.trans h32 | exact h32.trans h21 | exact h21.trans h10 | exact h10.trans h03
  have _ : Nonempty V' := ⟨s 0⟩
  have hconn' : M'.toSimpleGraph.Connected := by
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨w⟩ := hconn a.1 b.1
    suffices ∀ (n : ℕ) {u v : V} (p : M.toSimpleGraph.Walk u v), p.length ≤ n →
        ∀ (hu : u ≠ v₀) (hv : v ≠ v₀), M'.toSimpleGraph.Reachable ⟨u, hu⟩ ⟨v, hv⟩ from
      this w.length w le_rfl a.2 b.2
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro u v p hlen hu hv
      cases p with
      | nil => exact Reachable.refl _
      | @cons _ y _ hxy q =>
        by_cases hy : y = v₀
        · cases q with
          | nil => exact absurd hy hv
          | @cons _ w _ hyw q' =>
            have hw : w ≠ v₀ := fun h ↦ hyw.ne (hy.trans h.symm)
            obtain ⟨d1, hs1, ht1⟩ := hxy.symm.2
            obtain ⟨i, rfl⟩ := hall_v0 d1 (hs1.trans hy)
            obtain ⟨d2, hs2, ht2⟩ := hyw.2
            obtain ⟨j, rfl⟩ := hall_v0 d2 (hs2.trans hy)
            have hxi : (⟨u, hu⟩ : V') = s i := Subtype.ext ht1.symm
            have hwj : (⟨w, hw⟩ : V') = s j := Subtype.ext ht2.symm
            have hlen' : q'.length < n := by simp only [Walk.length_cons] at hlen; omega
            exact (hxi ▸ hwj ▸ hs_reach i j).trans (ih q'.length hlen' q' le_rfl hw hv)
        · have hlen' : q.length < n := by simp only [Walk.length_cons] at hlen; omega
          exact ((hadj ⟨u, hu⟩ ⟨y, hy⟩).mpr hxy).reachable.trans
            (ih q.length hlen' q le_rfl hy hv)
  -- Euler count for `M'.IsPlanar`: `|V'| = |V| - 1`, `|E'| = |E| - 4`, `|F'| = |F| - 3`.
  have hcardV : Fintype.card V' + 1 = Fintype.card V := by
    have h1 := Fintype.card_subtype_compl (fun u : V ↦ u = v₀)
    have h2 : Fintype.card {u : V // u = v₀} = 1 := by simp
    have hle := Fintype.card_subtype_le (fun u : V ↦ u = v₀)
    change Fintype.card {u : V // ¬ u = v₀} + 1 = _; omega
  have hD_compl : Fintype.card D' + 8 = Fintype.card D := by
    let bad : D → Prop := fun d ↦ M.src d = v₀ ∨ M.tgt d = v₀
    have hbad_eq : Fintype.card {d : D // bad d} = 8 := by
      let f : Fin 4 ⊕ Fin 4 → {d : D // bad d} := fun x ↦ match x with
        | Sum.inl i => ⟨e i, Or.inl (hsrc_e i)⟩
        | Sum.inr i => ⟨M.α (e i), Or.inr (by rw [M.tgt_α]; exact hsrc_e i)⟩
      have hf_bij : Function.Bijective f := by
        refine ⟨?_, ?_⟩
        · intro x y hxy
          have hv := congrArg Subtype.val hxy
          cases x with
          | inl i =>
            cases y with
            | inl j => exact congrArg Sum.inl (he_inj hv)
            | inr j =>
              exfalso; apply (s j).2
              change M.tgt (e j) = v₀
              have hv' : e i = M.α (e j) := hv
              rw [← M.src_α, ← hv', hsrc_e i]
          | inr i =>
            cases y with
            | inl j =>
              exfalso; apply (s i).2
              change M.tgt (e i) = v₀
              have hv' : M.α (e i) = e j := hv
              rw [← M.src_α, hv', hsrc_e j]
            | inr j => exact congrArg Sum.inr (he_inj (M.α.injective hv))
        · rintro ⟨d, hbad⟩
          rcases hbad with hs | ht
          · obtain ⟨i, rfl⟩ := hall_v0 d hs; exact ⟨Sum.inl i, rfl⟩
          · obtain ⟨i, rfl⟩ := (hαe_eq_iff d).mp ht; exact ⟨Sum.inr i, rfl⟩
      have heq := Fintype.card_congr (Equiv.ofBijective f hf_bij).symm
      rw [heq, Fintype.card_sum, Fintype.card_fin]
    have hc := Fintype.card_subtype_compl bad
    have hle := Fintype.card_subtype_le bad
    have heq' : Fintype.card D' = Fintype.card {d : D // ¬ bad d} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun d ↦ by simp [bad])
    omega
  have hcardE : M'.numEdges + 4 = M.numEdges := by
    have h1 := M'.two_mul_numEdges; have h2 := M.two_mul_numEdges; omega
  -- Face count: 4 triangular faces `{e i, b i, α (e (prev4 i))}` merge into 1 face `{b' i}`.
  have hface_e_inj : Function.Injective (fun i : Fin 4 ↦ M.faceOf (e i)) := by
    intro i j hij
    have hsc : M.φ.SameCycle (e i) (e j) := Quotient.exact hij
    obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
    have hmod : (M.φ ^ n) (e i) = (M.φ ^ (n % 3)) (e i) := by
      have hfix : ∀ m : ℕ, ((M.φ ^ 3) ^ m) (e i) = e i := fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, htri i]
      have hdiv : n = n % 3 + 3 * (n / 3) := by rw [add_comm]; exact (Nat.div_add_mod n 3).symm
      conv_lhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, pow_mul, hfix]
    rw [hmod] at hn
    have hlt3 : n % 3 < 3 := Nat.mod_lt n (by omega)
    interval_cases (n % 3)
    · exact he_inj (by simpa using hn)
    · exfalso; rw [pow_one] at hn
      exact (hb_mem i).1 (by rw [show M.φ (e i) = b i from rfl] at hn; rw [hn, hsrc_e j])
    · exfalso; rw [pow_two, Equiv.Perm.mul_apply] at hn
      have h1 : M.φ (b i) = e j := hn
      rw [hφ_b i] at h1
      apply (s (prev4 i)).2
      change M.tgt (e (prev4 i)) = v₀
      rw [← M.src_α, h1, hsrc_e j]
  have hface_b_eq : ∀ i : Fin 4, M.faceOf (b i) = M.faceOf (e i) := fun i ↦ M.faceOf_φ (e i)
  have hmem_tri_iff : ∀ d : D, (∃ i : Fin 4, M.faceOf d = M.faceOf (e i)) ↔
      (∃ i : Fin 4, d = e i ∨ d = b i ∨ d = M.α (e (prev4 i))) := fun d ↦ by
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨n, rfl⟩ := (Quotient.exact hi).symm.exists_nat_pow_eq
      have hmod : (M.φ ^ n) (e i) = (M.φ ^ (n % 3)) (e i) := by
        have hfix : ∀ m : ℕ, ((M.φ ^ 3) ^ m) (e i) = e i := fun m ↦ by
          induction m with
          | zero => rfl
          | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, htri i]
        have hdiv : n = n % 3 + 3 * (n / 3) := by rw [add_comm]; exact (Nat.div_add_mod n 3).symm
        conv_lhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, pow_mul, hfix]
      rw [hmod]
      have hlt3 : n % 3 < 3 := Nat.mod_lt n (by omega)
      interval_cases (n % 3)
      · exact ⟨i, Or.inl rfl⟩
      · exact ⟨i, Or.inr (Or.inl (by simp [b]))⟩
      · exact ⟨i, Or.inr (Or.inr (by rw [pow_two, Equiv.Perm.mul_apply]; exact hφ_b i))⟩
    · rintro ⟨i, rfl | rfl | rfl⟩
      · exact ⟨i, rfl⟩
      · exact ⟨i, hface_b_eq i⟩
      · exact ⟨i, by rw [← hφ_b i, M.faceOf_φ, hface_b_eq i]⟩
  have hcardF : cmPermOrb M'.φ + 3 = cmPermOrb M.φ := by
    have _ : Finite M.Face := Quotient.finite _
    have _ : Fintype M.Face := Fintype.ofFinite _
    have _ : Finite M'.Face := Quotient.finite _
    have _ : Fintype M'.Face := Fintype.ofFinite _
    rw [permOrbitCount_eq_card, permOrbitCount_eq_card]
    let goodM : M.Face → Prop := fun f ↦ ∀ i : Fin 4, f ≠ M.faceOf (e i)
    let goodM' : M'.Face → Prop := fun f ↦ f ≠ M'.faceOf (b' 0)
    have h4 : Fintype.card {f : M.Face // ¬ goodM f} = 4 := by
      let g : Fin 4 → {f : M.Face // ¬ goodM f} := fun i ↦
        ⟨M.faceOf (e i), fun h ↦ h i rfl⟩
      have hbij : Function.Bijective g :=
        ⟨fun i j h ↦ hface_e_inj (congrArg Subtype.val h),
         fun ⟨f, hf⟩ ↦ by
           simp only [goodM, not_forall, not_not] at hf
           obtain ⟨i, rfl⟩ := hf; exact ⟨i, rfl⟩⟩
      rw [Fintype.card_congr (Equiv.ofBijective g hbij).symm, Fintype.card_fin]
    have h1 : Fintype.card {f : M'.Face // ¬ goodM' f} = 1 := by
      have heq : Fintype.card {f : M'.Face // ¬ goodM' f} =
          Fintype.card {f : M'.Face // f = M'.faceOf (b' 0)} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun f ↦ by simp [goodM'])
      rw [heq]; simp
    have h_other_pow : ∀ (d : D') (hd : ∀ i : Fin 4, d ≠ b' i) (n : ℕ),
        ((M'.φ ^ n) d).1 = (M.φ ^ n) d.1 := fun d hd n ↦ by
      have hnot_tri : ∀ i : Fin 4, M.faceOf d.1 ≠ M.faceOf (e i) := fun i hf ↦ by
        obtain ⟨j, hdj⟩ := (hmem_tri_iff d.1).mp ⟨i, hf⟩
        rcases hdj with h | h | h
        · exact d.2.1 (by rw [h, hsrc_e j])
        · exact hd j (Subtype.ext h)
        · exact d.2.2 (by rw [h, M.tgt_α, hsrc_e _])
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
        rw [hφ'_other _ (fun i hEq ↦ hnot_tri i (by
          have h1 : (M.φ ^ n) d.1 = b i := ih.symm.trans (congrArg Subtype.val hEq)
          rw [← M.faceOf_φ_pow n d.1, h1, hface_b_eq i])), ih]
    have hgood_eq :
        Fintype.card {f : M'.Face // goodM' f} = Fintype.card {f : M.Face // goodM f} := by
      have hb_orb : ∀ j : Fin 4, M'.faceOf (b' j) = M'.faceOf (b' 0) := fun j ↦ by
        have h10 : M'.faceOf (b' 1) = M'.faceOf (b' 0) := by rw [← hφ'_b 0, M'.faceOf_φ]
        have h21 : M'.faceOf (b' 2) = M'.faceOf (b' 1) := by rw [← hφ'_b 1, M'.faceOf_φ]
        have h32 : M'.faceOf (b' 3) = M'.faceOf (b' 2) := by rw [← hφ'_b 2, M'.faceOf_φ]
        fin_cases j
        · rfl
        · exact h10
        · exact h21.trans h10
        · exact h32.trans (h21.trans h10)
      have hnot_b_of_good : ∀ d : D', goodM' (M'.faceOf d) → ∀ i : Fin 4, d ≠ b' i :=
        fun d hgd i heq ↦ hgd (heq ▸ hb_orb i)
      have hmem_of_good : ∀ d : D, goodM (M.faceOf d) → M.src d ≠ v₀ ∧ M.tgt d ≠ v₀ :=
        fun d hgd ↦
          ⟨fun hs ↦ by obtain ⟨i, rfl⟩ := hall_v0 d hs; exact hgd i rfl,
           fun ht ↦ by
             obtain ⟨i, rfl⟩ := (hαe_eq_iff d).mp ht
             exact hgd (next4 i) (by
               have h1 : M.φ (b (next4 i)) = M.α (e i) := by rw [hφ_b, hprev_next]
               rw [← h1, M.faceOf_φ, hface_b_eq])⟩
      have hpow_b : ∀ k : ℕ, ∃ i : Fin 4, (M'.φ ^ k) (b' 0) = b' i := fun k ↦ by
        induction k with
        | zero => exact ⟨0, rfl⟩
        | succ k ih =>
          obtain ⟨i, hi⟩ := ih
          rw [pow_succ', Equiv.Perm.mul_apply, hi]
          refine ⟨prev4 i, ?_⟩
          have h1 := hφ'_b (prev4 i)
          rwa [hnext_prev i] at h1
      let fwd : {f : M'.Face // goodM' f} → {f : M.Face // goodM f} := fun ⟨f, hf⟩ ↦
        let d : D' := f.out
        have hd_eq : M'.faceOf d = f := Quotient.out_eq f
        ⟨M.faceOf d.1, fun i hEq ↦ by
          have hnb : ∀ j : Fin 4, d ≠ b' j := hnot_b_of_good d (hd_eq.symm ▸ hf)
          obtain ⟨j, hdj⟩ := (hmem_tri_iff d.1).mp ⟨i, hEq⟩
          rcases hdj with h | h | h
          · exact d.2.1 (by rw [h, hsrc_e j])
          · exact hnb j (Subtype.ext h)
          · exact d.2.2 (by rw [h, M.tgt_α, hsrc_e _])⟩
      let bwd : {f : M.Face // goodM f} → {f : M'.Face // goodM' f} := fun ⟨f, hf⟩ ↦
        let d : D := f.out
        have hd_eq : M.faceOf d = f := Quotient.out_eq f
        have hd_mem : M.src d ≠ v₀ ∧ M.tgt d ≠ v₀ := hmem_of_good d (hd_eq.symm ▸ hf)
        ⟨M'.faceOf ⟨d, hd_mem⟩, fun hEq ↦ by
          obtain ⟨n, hn⟩ := (Quotient.exact hEq).symm.exists_nat_pow_eq
          obtain ⟨i, hi⟩ := hpow_b n
          have hd_b : d = b i := (congrArg Subtype.val (hi.symm.trans hn)).symm
          exact (hd_eq.symm ▸ hf) i (by rw [hd_b, hface_b_eq i])⟩
      refine Fintype.card_congr
        { toFun := fwd
          invFun := bwd
          left_inv := fun ⟨f, hf⟩ ↦ by
            apply Subtype.ext
            dsimp [fwd, bwd]
            set d : D' := f.out with hd_def
            have hd_eq : M'.faceOf d = f := Quotient.out_eq f
            set d2 : D := (M.faceOf d.1).out with hd2_def
            have hd2_eq : M.faceOf d2 = M.faceOf d.1 := Quotient.out_eq _
            obtain ⟨n, hn⟩ := (Quotient.exact hd2_eq).symm.exists_nat_pow_eq
            have hnb : ∀ j : Fin 4, d ≠ b' j := hnot_b_of_good d (hd_eq.symm ▸ hf)
            have hpow_eq : ((M'.φ ^ n) d).1 = d2 := (h_other_pow d hnb n).trans hn
            have hd2_sub : ∀ hmem, (⟨d2, hmem⟩ : D') = (M'.φ ^ n) d :=
              fun _ ↦ Subtype.ext hpow_eq.symm
            change M'.faceOf ⟨d2, _⟩ = f
            rw [hd2_sub _, M'.faceOf_φ_pow, hd_eq]
          right_inv := fun ⟨f, hf⟩ ↦ by
            apply Subtype.ext
            dsimp [fwd, bwd]
            set d : D := f.out with hd_def
            have hd_eq : M.faceOf d = f := Quotient.out_eq f
            have hd_mem : M.src d ≠ v₀ ∧ M.tgt d ≠ v₀ := hmem_of_good d (hd_eq.symm ▸ hf)
            set d' : D' := ⟨d, hd_mem⟩
            set d2 : D' := (M'.faceOf d').out with hd2_def
            have hd2_eq : M'.faceOf d2 = M'.faceOf d' := Quotient.out_eq _
            obtain ⟨n, hn⟩ := (Quotient.exact hd2_eq).symm.exists_nat_pow_eq
            have hnb : ∀ j : Fin 4, d' ≠ b' j := fun j hEq ↦
              (hd_eq.symm ▸ hf) j (by
                have hval : d = b j := congrArg Subtype.val hEq
                rw [hval, hface_b_eq j])
            have hpow_eq : d2.1 = (M.φ ^ n) d := by
              rw [← hn]; exact h_other_pow d' hnb n
            change M.faceOf d2.1 = f
            rw [hpow_eq, M.faceOf_φ_pow, hd_eq] }
    have hc1 := Fintype.card_subtype_compl goodM
    have hle1 := Fintype.card_subtype_le goodM
    have hc2 := Fintype.card_subtype_compl goodM'
    have hle2 := Fintype.card_subtype_le goodM'
    have hEq1 : Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid M.φ)) = Fintype.card M.Face :=
      Fintype.card_congr (Equiv.refl _)
    have hEq2 : Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid M'.φ)) = Fintype.card M'.Face :=
      Fintype.card_congr (Equiv.refl _)
    rw [hEq1, hEq2]; omega
  have hP' : M'.IsPlanar := by
    have hcardV_ge : 4 ≤ Fintype.card V := by
      have hle : (Finset.image s Finset.univ).card ≤ Fintype.card V' := Finset.card_le_univ _
      rw [Finset.card_image_of_injective _ hs_inj, Finset.card_univ, Fintype.card_fin] at hle
      omega
    have he := euler_of_connected_planar M hP hconn (by omega)
    have hno' := noIsolated_of_connected M' hconn' (by omega)
    exact isPlanar_of_connected_euler M' hconn' hno' (by omega)
  have hface_ne : M'.faceOf d_out' ≠ M'.faceOf (b' 0) := fun hf ↦ by
    obtain ⟨n, hn⟩ := (Quotient.exact hf).exists_nat_pow_eq
    have hval : (M.φ ^ n) d_out = b 0 := (hpow_out n).symm.trans (congrArg Subtype.val hn)
    exact hface_e_ne_out 0 (by rw [← M.faceOf_φ_pow n d_out, hval, hface_b_eq 0])
  exact ⟨D', inferInstance, inferInstance, M', hP', hS', hconn',
    ⟨d_out', b' 0, hfc_out', hfc_4, hface_ne⟩, hadj⟩

/-! ### Section 4: Uncontracting a Boundary-Incident Edge via `splitVertex` + `addEdgeInFace` -/

/-- Uncontract a boundary-incident edge `x — v` (`x = C[0]`, `v` represented by `none : Option V`)
from a simple connected planar combinatorial map `M` of `G / xv` with outer face cycle `C` at
`d_out`, given that the `G`-neighbors of `v` lie in a contiguous interval `[a, b]` (`a + 2 ≤ b`)
of the `σ`-orbit around `x` and NO vertex strictly inside `(a, b)` is adjacent to `x` in `G`. -/
theorem exists_uncontract_boundary_edge (M : CombMap V D) (hP : M.IsPlanar) (hS : M.IsSimple)
    (hconn : M.toSimpleGraph.Connected) {C : List V} {d_out : D}
    (h3 : 3 ≤ C.length) (hnd : C.Nodup) (hfc : M.IsFaceCycleAt C d_out)
    {deg a b : ℕ} (hdeg_pos : 0 < deg) (hpow_deg : (M.σ ^ deg) d_out = d_out)
    (hmin : ∀ t, 0 < t → t < deg → (M.σ ^ t) d_out ≠ d_out)
    (hall_x : ∀ d : D, M.src d = M.src d_out ↔ ∃ t < deg, (M.σ ^ t) d_out = d)
    (adjX adjV : V → Prop)
    (hcov : ∀ t < deg, adjX (M.tgt ((M.σ ^ t) d_out)) ∨ adjV (M.tgt ((M.σ ^ t) d_out)))
    (hx0 : adjX (M.tgt d_out)) (hxlast : adjX (M.tgt ((M.σ ^ (deg - 1)) d_out)))
    (hab : a + 2 ≤ b) (hb : b < deg)
    (hva : adjV (M.tgt ((M.σ ^ a) d_out))) (hvb : adjV (M.tgt ((M.σ ^ b) d_out)))
    (hlo : ∀ t < a, ¬ adjV (M.tgt ((M.σ ^ t) d_out)))
    (hhi : ∀ t, b < t → t < deg → ¬ adjV (M.tgt ((M.σ ^ t) d_out)))
    (hmid : ∀ t, a < t → t < b → ¬ adjX (M.tgt ((M.σ ^ t) d_out))) :
    ∃ (D' : Type v) (_ : Fintype D') (_ : DecidableEq D') (M' : CombMap (Option V) D'),
      M'.IsPlanar ∧ M'.IsSimple ∧ M'.toSimpleGraph.Connected ∧ M'.HasFaceCycle (C.map some) ∧
      ∀ u w : Option V, M'.toSimpleGraph.Adj u w ↔
        match u, w with
        | some u', some w' =>
          M.toSimpleGraph.Adj u' w' ∧
          (u' = M.src d_out → adjX w') ∧ (w' = M.src d_out → adjX u')
        | some u', none => u' = M.src d_out ∨ (M.toSimpleGraph.Adj (M.src d_out) u' ∧ adjV u')
        | none, some w' => w' = M.src d_out ∨ (M.toSimpleGraph.Adj (M.src d_out) w' ∧ adjV w')
        | none, none => False := by
  classical
  have hpos : 0 < C.length := by omega
  have hno := M.noIsolated_of_faceCycle hconn h3 hnd
  let x := M.src d_out
  let nt : ℕ → V := fun t ↦ M.tgt ((M.σ ^ t) d_out)
  have hnt_inj : ∀ {t₁ t₂ : ℕ}, t₁ < deg → t₂ < deg → nt t₁ = nt t₂ → t₁ = t₂ := by
    intro t₁ t₂ h₁ h₂ hEq
    exact M.σ_pow_injective_of_period hmin h₁ h₂
      (hS.2 _ _ (by rw [M.src_σ_pow, M.src_σ_pow]) hEq)
  have hnt_ne_x : ∀ t, nt t ≠ x := fun t ↦ by
    dsimp [nt, x]; rw [← M.src_σ_pow t d_out]; exact (hS.1 _).symm
  let a' : ℕ := if adjX (nt a) then a + 1 else a
  let b' : ℕ := if adjX (nt b) then b else b + 1
  have ha'_pos : 0 < a' := by
    dsimp [a']; split_ifs with h
    · omega
    · by_contra h0; have ha0 : a = 0 := by omega
      subst ha0; exact h (by simpa [nt, pow_zero] using hx0)
  have hb'_lt : b' < deg := by
    dsimp [b']; split_ifs with h
    · exact hb
    · by_contra hge
      have hbl : b = deg - 1 := by omega
      subst hbl; exact h hxlast
  have ha'_lt_b' : a' < b' := by dsimp [a', b']; split_ifs <;> omega
  let d_start : D := (M.σ ^ a') d_out
  let d_end : D := (M.σ ^ b') d_out
  have hs : M.src d_start = M.src d_end := by rw [M.src_σ_pow, M.src_σ_pow]
  have hne : d_start ≠ d_end := fun h ↦ by
    have := M.σ_pow_injective_of_period hmin (by omega) hb'_lt h; omega
  have harc_iff : ∀ t < deg, M.inRotArc d_start d_end ((M.σ ^ t) d_out) ↔ a' ≤ t ∧ t < b' :=
    M.inRotArc_σ_pow_iff hpow_deg hmin ha'_pos ha'_lt_b' hb'_lt
  -- `d_out` is the ONLY dart at `x` lying on `M.faceOf d_out`.
  have hface_out_at_x : ∀ d : D, M.src d = x → M.faceOf d = M.faceOf d_out → d = d_out := by
    intro d hsd hfd
    obtain ⟨i, rfl⟩ := (hfc.mem_orbit_iff hpos d).mp hfd
    have h0 : C.get i = C.get ⟨0, hpos⟩ := by
      rw [← hfc.src_pow i, hsd]; exact (by simpa [pow_zero] using hfc.src_pow ⟨0, hpos⟩ : x = _ )
    have hi0 : i.1 = 0 := congrArg Fin.val (List.nodup_iff_injective_get.mp hnd h0)
    rw [hi0, pow_zero, Equiv.Perm.one_apply]
  have hds_nout : M.faceOf d_start ≠ M.faceOf d_out := fun hf ↦ by
    have h1 := hface_out_at_x d_start (M.src_σ_pow a' d_out) hf
    exact hmin a' ha'_pos (by omega) h1
  have hde_nout : M.faceOf d_end ≠ M.faceOf d_out := fun hf ↦ by
    have h1 := hface_out_at_x d_end (M.src_σ_pow b' d_out) hf
    exact hmin b' (by omega) hb'_lt h1
  have hno_arc_out : ∀ i : Fin C.length, ¬ M.inRotArc d_start d_end ((M.φ ^ i.1) d_out) := by
    intro i ha
    have hsd : M.src ((M.φ ^ i.1) d_out) = x := (M.src_eq_of_inRotArc ha).trans (M.src_σ_pow _ _)
    have heq : (M.φ ^ i.1) d_out = d_out := hface_out_at_x _ hsd (M.faceOf_φ_pow i.1 d_out)
    rw [heq] at ha
    have := (harc_iff 0 hdeg_pos).mp (by simpa [pow_zero] using ha)
    omega
  -- Step 1: `M₁ = M.splitVertex hs hne`.
  let M₁ := M.splitVertex hs hne
  have hP₁ : M₁.IsPlanar := M.isPlanar_splitVertex hs hne hno hP
  have hS₁ : M₁.IsSimple := M.isSimple_splitVertex hS hs hne
  have hno₁ : ∀ u : Option V, ∃ z : D ⊕ Bool, M₁.src z = u := fun u ↦ by
    cases u with
    | none => exact ⟨Sum.inr true, rfl⟩
    | some v =>
      by_cases hvx : v = x
      · subst hvx
        refine ⟨Sum.inr false, ?_⟩
        change some (M.src d_start) = some x
        exact congrArg some (M.src_σ_pow _ _)
      · obtain ⟨d, hd⟩ := hno v
        refine ⟨Sum.inl d, ?_⟩
        rw [M.splitVertex_src_inl hs hne d]
        have hna : ¬ M.inRotArc d_start d_end d := fun h ↦
          hvx (hd.symm.trans ((M.src_eq_of_inRotArc h).trans (M.src_σ_pow _ _)))
        simp [hna, hd]
  have hfc₁ : M₁.IsFaceCycleAt (C.map some) (Sum.inl d_out) :=
    hfc.splitVertex hs hne hds_nout hde_nout hno_arc_out
  -- Helper: adjacency characterization of `M₁` in terms of `t ∈ [a', b')`.
  have hM₁_adj : ∀ u w : Option V, M₁.toSimpleGraph.Adj u w ↔
      match u, w with
      | some u', some w' =>
        M.toSimpleGraph.Adj u' w' ∧
        (u' = x → ∀ t < deg, nt t = w' → t < a' ∨ b' ≤ t) ∧
        (w' = x → ∀ t < deg, nt t = u' → t < a' ∨ b' ≤ t)
      | some u', none => u' = x ∨ ∃ t < deg, a' ≤ t ∧ t < b' ∧ nt t = u'
      | none, some w' => w' = x ∨ ∃ t < deg, a' ≤ t ∧ t < b' ∧ nt t = w'
      | none, none => False := by
    intro u w
    rw [M.toSimpleGraph_splitVertex_adj hS hs hne u w]
    have hsrc_s : M.src d_start = x := M.src_σ_pow a' d_out
    cases u with
    | none =>
      cases w with
      | none => simp
      | some w' =>
        rw [hsrc_s]
        constructor
        · rintro (rfl | ⟨d, ha, rfl⟩)
          · exact Or.inl rfl
          · obtain ⟨t, ht, rfl⟩ := (hall_x d).mp ((M.src_eq_of_inRotArc ha).trans hsrc_s)
            have htb := (harc_iff t ht).mp ha
            exact Or.inr ⟨t, ht, htb.1, htb.2, rfl⟩
        · rintro (rfl | ⟨t, ht, h1, h2, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨(M.σ ^ t) d_out, (harc_iff t ht).mpr ⟨h1, h2⟩, rfl⟩
    | some u' =>
      cases w with
      | none =>
        rw [hsrc_s]
        constructor
        · rintro (rfl | ⟨d, rfl, ha⟩)
          · exact Or.inl rfl
          · obtain ⟨t, ht, hEq⟩ := (hall_x (M.α d)).mp ((M.src_eq_of_inRotArc ha).trans hsrc_s)
            have htb := (harc_iff t ht).mp (hEq ▸ ha)
            refine Or.inr ⟨t, ht, htb.1, htb.2, ?_⟩
            dsimp [nt]; rw [hEq, M.tgt_α]
        · rintro (rfl | ⟨t, ht, h1, h2, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨M.α ((M.σ ^ t) d_out), M.src_α _,
              by rw [M.α_invol]; exact (harc_iff t ht).mpr ⟨h1, h2⟩⟩
      | some w' =>
        constructor
        · rintro ⟨hne', d, rfl, rfl, ha1, ha2⟩
          refine ⟨⟨hne', d, rfl, rfl⟩, fun hx1 t ht hnt ↦ ?_, fun hx2 t ht hnt ↦ ?_⟩
          · have hd_eq : d = (M.σ ^ t) d_out :=
              hS.2 d _ (hx1.trans (M.src_σ_pow t d_out).symm) hnt.symm
            rw [hd_eq, harc_iff t ht] at ha1; omega
          · have hα_eq : M.α d = (M.σ ^ t) d_out :=
              hS.2 (M.α d) _ ((M.src_α d).trans (hx2.trans (M.src_σ_pow t d_out).symm))
                ((M.tgt_α d).trans hnt.symm)
            rw [hα_eq, harc_iff t ht] at ha2; omega
        · rintro ⟨⟨hne', d, rfl, rfl⟩, h1, h2⟩
          refine ⟨hne', d, rfl, rfl, fun ha1 ↦ ?_, fun ha2 ↦ ?_⟩
          · have hx1 : M.src d = x := (M.src_eq_of_inRotArc ha1).trans hsrc_s
            obtain ⟨t, ht, hEq⟩ := (hall_x d).mp hx1
            have := h1 hx1 t ht (by dsimp [nt]; rw [hEq])
            have := (harc_iff t ht).mp (hEq ▸ ha1); omega
          · have hx2 : M.tgt d = x := by
              rw [← M.src_α]; exact (M.src_eq_of_inRotArc ha2).trans hsrc_s
            obtain ⟨t, ht, hEq⟩ := (hall_x (M.α d)).mp (by rw [M.src_α]; exact hx2)
            have := h2 hx2 t ht (by dsimp [nt]; rw [hEq, M.tgt_α])
            have := (harc_iff t ht).mp (hEq ▸ ha2); omega
  -- Helper: face of `Sum.inr false` ≠ `f_out` and face of `Sum.inr true` ≠ `f_out` in `M₁`.
  have hpow₁_out : ∀ n : ℕ, (M₁.φ ^ n) (Sum.inl d_out) = Sum.inl ((M.φ ^ n) d_out) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
      exact M.splitVertex_φ_inl_of_ne hs hne
        (fun h1 ↦ hds_nout (by rw [← h1, M.faceOf_φ, M.faceOf_φ_pow]))
        (fun h2 ↦ hde_nout (by rw [← h2, M.faceOf_φ, M.faceOf_φ_pow]))
  have hdiff₁_f : M₁.faceOf (Sum.inr false) ≠ M₁.faceOf (Sum.inl d_out) := fun hf ↦ by
    have hφf : M₁.φ (Sum.inr false) = Sum.inl d_start := M.splitVertex_φ_false hs hne
    rw [← M₁.faceOf_φ (Sum.inr false), hφf] at hf
    obtain ⟨i, hi⟩ := (hfc₁.mem_orbit_iff (by simpa using hpos) (Sum.inl d_start)).mp hf
    rw [hpow₁_out] at hi
    exact hds_nout (by rw [Sum.inl.inj hi, M.faceOf_φ_pow])
  have hdiff₁_t : M₁.faceOf (Sum.inr true) ≠ M₁.faceOf (Sum.inl d_out) := fun hf ↦ by
    have hφt : M₁.φ (Sum.inr true) = Sum.inl d_end := M.splitVertex_φ_true hs hne
    rw [← M₁.faceOf_φ (Sum.inr true), hφt] at hf
    obtain ⟨i, hi⟩ := (hfc₁.mem_orbit_iff (by simpa using hpos) (Sum.inl d_end)).mp hf
    rw [hpow₁_out] at hi
    exact hde_nout (by rw [Sum.inl.inj hi, M.faceOf_φ_pow])
  -- Helper to add `(none, some (nt b))` on a map `M_cur` whenever `Sum.inl ... (M.α d_{b-1})`
  -- reaches `Sum.inl ... d_end` in two `φ`-steps and `adjX (nt b)` holds.
  -- Rather than generalizing awkwardly, we handle the 4 boolean combinations of `adjX (nt a)` and
  -- `adjX (nt b)` via two clean conditional edge-addition steps!
  -- Step 2: Build `(D₂, M₂)` adding `(none, some (nt a))` iff `adjX (nt a)`, tracking two darts
  -- `p₁` (`tgt = none`) and `p₂` (`tgt = some (nt b)`) on the same non-outer face if `adjX (nt b)`.
  have hstep2 : ∃ (D₂ : Type v) (_ : Fintype D₂) (_ : DecidableEq D₂) (M₂ : CombMap (Option V) D₂)
      (d_out₂ : D₂),
      M₂.IsPlanar ∧ M₂.IsSimple ∧ (∀ u : Option V, ∃ z : D₂, M₂.src z = u) ∧
      M₂.IsFaceCycleAt (C.map some) d_out₂ ∧
      (adjX (nt b) → ∃ p₁ p₂ : D₂, M₂.faceOf p₁ = M₂.faceOf p₂ ∧ p₁ ≠ p₂ ∧
        M₂.faceOf p₁ ≠ M₂.faceOf d_out₂ ∧ M₂.tgt p₁ = none ∧ M₂.tgt p₂ = some (nt b)) ∧
      (∀ u w : Option V, M₂.toSimpleGraph.Adj u w ↔
        M₁.toSimpleGraph.Adj u w ∨
        (adjX (nt a) ∧ s(u, w) = s(none, some (nt a)))) := by
    have hstep1_b : adjX (nt b) →
        ∃ p₁ p₂ : D ⊕ Bool, M₁.φ p₁ = Sum.inr true ∧ M₁.φ (Sum.inr true) = p₂ ∧
          M₁.tgt p₁ = none ∧ M₁.tgt p₂ = some (nt b) ∧
          p₁ = Sum.inl (M.α ((M.σ ^ (b - 1)) d_out)) ∧ p₂ = Sum.inl d_end := fun hxb ↦ by
      have hb'eq : b' = b := by dsimp [b']; simp [hxb]
      have hde_eq : d_end = (M.σ ^ b) d_out := by dsimp [d_end]; rw [hb'eq]
      let dbm := (M.σ ^ (b - 1)) d_out
      have hφ_dbm : M.φ (M.α dbm) = d_end := by
        rw [M.φ_apply, M.α_invol, hde_eq, ← Equiv.Perm.mul_apply, ← pow_succ',
          show b - 1 + 1 = b by omega]
      have hprev_e : M.φ.symm d_end = M.α dbm := by
        apply M.φ.injective; rw [M.φ.apply_symm_apply, hφ_dbm]
      refine ⟨Sum.inl (M.α dbm), Sum.inl d_end,
        by rw [← hprev_e]; exact M.splitVertex_φ_prev_end hs hne,
        M.splitVertex_φ_true hs hne, ?_, ?_, rfl, rfl⟩
      · rw [M.splitVertex_tgt_inl hs hne (M.α dbm), M.α_invol]
        have hin : M.inRotArc d_start d_end dbm :=
          (harc_iff (b - 1) (by omega)).mpr ⟨by dsimp [a']; split_ifs <;> omega, by omega⟩
        simp [hin]
      · rw [M.splitVertex_tgt_inl hs hne d_end]
        have hna : ¬ M.inRotArc d_start d_end (M.α d_end) := fun h ↦ by
          have h1 : M.tgt d_end = x := by
            rw [← M.src_α]; exact (M.src_eq_of_inRotArc h).trans (M.src_σ_pow _ _)
          exact hS.1 d_end ((M.src_σ_pow b' d_out).trans h1.symm)
        simp only [hna, ↓reduceIte, Option.some.injEq]
        dsimp [nt]; rw [hde_eq]
    by_cases hxa : adjX (nt a)
    · have ha'eq : a' = a + 1 := by dsimp [a']; simp [hxa]
      let da := (M.σ ^ a) d_out
      have hφ_da : M.φ (M.α da) = d_start := by
        rw [M.φ_apply, M.α_invol]; dsimp [d_start]; rw [ha'eq, pow_succ', Equiv.Perm.mul_apply]
      have hprev_s : M.φ.symm d_start = M.α da := by
        apply M.φ.injective; rw [M.φ.apply_symm_apply, hφ_da]
      have hφ₁_αda : M₁.φ (Sum.inl (M.α da)) = Sum.inr false := by
        rw [← hprev_s]; exact M.splitVertex_φ_prev_start hs hne
      let d_prev_a : D ⊕ Bool := M₁.φ.symm (Sum.inl (M.α da))
      have hφ₁_prev : M₁.φ d_prev_a = Sum.inl (M.α da) := M₁.φ.apply_symm_apply _
      have hsrc₁_αda : M₁.src (Sum.inl (M.α da)) = some (nt a) := by
        rw [M.splitVertex_src_inl hs hne (M.α da)]
        have hna : ¬ M.inRotArc d_start d_end (M.α da) := fun h ↦
          hnt_ne_x a ((M.src_α da).symm.trans ((M.src_eq_of_inRotArc h).trans (M.src_σ_pow _ _)))
        simp only [hna, ↓reduceIte, Option.some.injEq]
        exact M.src_α da
      have htgt₁_prev : M₁.tgt d_prev_a = some (nt a) := by
        rw [← M₁.src_φ, hφ₁_prev, hsrc₁_αda]
      have htgt₁_f : M₁.tgt (Sum.inr false) = none := rfl
      have hface_a : M₁.faceOf (Sum.inr false) = M₁.faceOf d_prev_a := by
        rw [← hφ₁_αda, M₁.faceOf_φ, ← hφ₁_prev, M₁.faceOf_φ]
      have hne_a : (Sum.inr false : D ⊕ Bool) ≠ d_prev_a := fun h ↦ by
        have := congrArg M₁.tgt h; rw [htgt₁_f, htgt₁_prev] at this; simp at this
      have hnadj_a : ¬ M₁.toSimpleGraph.Adj none (some (nt a)) := by
        rw [hM₁_adj]; rintro (h | ⟨t, ht, h1, _, hnt⟩)
        · exact hnt_ne_x a h
        · have := hnt_inj ht (by omega) hnt; omega
      let M₂ := M₁.addEdgeInFace hface_a hne_a
      have hP₂ : M₂.IsPlanar := M₁.isPlanar_addEdgeInFace hface_a hne_a hno₁ hP₁
      have hS₂ : M₂.IsSimple := M₁.isSimple_addEdgeInFace hS₁ hface_a hne_a
        (by rw [htgt₁_f, htgt₁_prev]; simp) (by rw [htgt₁_f, htgt₁_prev]; exact hnadj_a)
      have hno₂ : ∀ u : Option V, ∃ z : (D ⊕ Bool) ⊕ Bool, M₂.src z = u := fun u ↦ by
        obtain ⟨z, hz⟩ := hno₁ u; exact ⟨Sum.inl z, hz⟩
      have hfc₂ : M₂.IsFaceCycleAt (C.map some) (Sum.inl (Sum.inl d_out)) :=
        hfc₁.addEdgeInFace hface_a hne_a hdiff₁_f
      refine ⟨(D ⊕ Bool) ⊕ Bool, inferInstance, inferInstance, M₂, Sum.inl (Sum.inl d_out),
        hP₂, hS₂, hno₂, hfc₂, ?_, ?_⟩
      · intro hxb
        obtain ⟨p₁, p₂, hp1φ, hp2φ, hp1t, hp2t, hp1eq, hp2eq⟩ := hstep1_b hxb
        have hp1_ne_f : p₁ ≠ Sum.inr false := by rw [hp1eq]; simp
        have hp1_ne_pa : p₁ ≠ d_prev_a := fun h ↦ by
          have := congrArg M₁.φ h; rw [hp1φ, hφ₁_prev] at this; simp at this
        have ht_ne_f : (Sum.inr true : D ⊕ Bool) ≠ Sum.inr false := by simp
        have ht_ne_pa : (Sum.inr true : D ⊕ Bool) ≠ d_prev_a := fun h ↦ by
          have := congrArg M₁.φ h; rw [hp2φ, hp2eq, hφ₁_prev] at this
          have hsrc_eq := congrArg M.src (Sum.inl.inj this)
          rw [M.src_σ_pow, M.src_α] at hsrc_eq
          exact hnt_ne_x a hsrc_eq.symm
        have hφ₂_1 : M₂.φ (Sum.inl p₁) = Sum.inl (Sum.inr true) := by
          rw [M₁.addEdgeInFace_φ_inl_of_ne hface_a hne_a hp1_ne_f hp1_ne_pa, hp1φ]
        have hφ₂_2 : M₂.φ (Sum.inl (Sum.inr true)) = Sum.inl p₂ := by
          rw [M₁.addEdgeInFace_φ_inl_of_ne hface_a hne_a ht_ne_f ht_ne_pa, hp2φ]
        have hface₂ : M₂.faceOf (Sum.inl p₁) = M₂.faceOf (Sum.inl p₂) := by
          rw [← M₂.faceOf_φ (Sum.inl p₁), hφ₂_1, ← M₂.faceOf_φ (Sum.inl (Sum.inr true)), hφ₂_2]
        have hdiff₂ : M₂.faceOf (Sum.inl p₁) ≠ M₂.faceOf (Sum.inl (Sum.inl d_out)) := fun hf ↦ by
          rw [← M₂.faceOf_φ (Sum.inl p₁), hφ₂_1] at hf
          have hpos' : 0 < (C.map some).length := by simpa using hpos
          obtain ⟨i, hi⟩ := (hfc₂.mem_orbit_iff hpos' (Sum.inl (Sum.inr true))).mp hf
          have hpow₂ : ∀ n : ℕ, (M₂.φ ^ n) (Sum.inl (Sum.inl d_out)) =
              Sum.inl ((M₁.φ ^ n) (Sum.inl d_out)) := fun n ↦ by
            induction n with
            | zero => rfl
            | succ n ih =>
              rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
              exact M₁.addEdgeInFace_φ_inl_of_ne hface_a hne_a
                (fun h1 ↦ hdiff₁_f (by rw [← h1, M₁.faceOf_φ_pow]))
                (fun h2 ↦ hdiff₁_f (hface_a.trans (by rw [← h2, M₁.faceOf_φ_pow])))
          rw [hpow₂] at hi
          exact hdiff₁_t (by rw [Sum.inl.inj hi, M₁.faceOf_φ_pow])
        refine ⟨Sum.inl p₁, Sum.inl p₂, hface₂, fun h ↦ ?_, hdiff₂, hp1t, hp2t⟩
        have := congrArg M₂.tgt h; change M₁.tgt p₁ = M₁.tgt p₂ at this
        rw [hp1t, hp2t] at this; simp at this
      · intro u w
        rw [M₁.toSimpleGraph_addEdgeInFace_adj hface_a hne_a (by rw [htgt₁_f, htgt₁_prev]; simp),
          htgt₁_f, htgt₁_prev]
        simp [hxa]
    · refine ⟨D ⊕ Bool, inferInstance, inferInstance, M₁, Sum.inl d_out,
        hP₁, hS₁, hno₁, hfc₁, ?_, fun u w ↦ by simp [hxa]⟩
      intro hxb
      obtain ⟨p₁, p₂, hp1φ, hp2φ, hp1t, hp2t, _, _⟩ := hstep1_b hxb
      refine ⟨p₁, p₂, ?_, fun h ↦ ?_,
        by rw [← M₁.faceOf_φ p₁, hp1φ]; exact hdiff₁_t, hp1t, hp2t⟩
      · rw [← M₁.faceOf_φ p₁, hp1φ, ← M₁.faceOf_φ (Sum.inr true), hp2φ]
      · have := congrArg M₁.tgt h; rw [hp1t, hp2t] at this; simp at this
  obtain ⟨D₂, _, _, M₂, d_out₂, hP₂, hS₂, hno₂, hfc₂, hstep2_b, hM₂_adj⟩ := hstep2
  -- Step 3: Add `(none, some (nt b))` iff `adjX (nt b)`.
  have hstep3 : ∃ (D₃ : Type v) (_ : Fintype D₃) (_ : DecidableEq D₃) (M₃ : CombMap (Option V) D₃),
      M₃.IsPlanar ∧ M₃.IsSimple ∧ M₃.HasFaceCycle (C.map some) ∧
      (∀ u w : Option V, M₃.toSimpleGraph.Adj u w ↔
        M₂.toSimpleGraph.Adj u w ∨
        (adjX (nt b) ∧ s(u, w) = s(none, some (nt b)))) := by
    by_cases hxb : adjX (nt b)
    · obtain ⟨p₁, p₂, hface_b, hne_b, hdiff_b, hp1t, hp2t⟩ := hstep2_b hxb
      have hnadj_b : ¬ M₂.toSimpleGraph.Adj none (some (nt b)) := by
        rw [hM₂_adj]
        rintro (h1 | ⟨_, hEq⟩)
        · rw [hM₁_adj] at h1
          rcases h1 with h | ⟨t, ht, _, h2, hnt⟩
          · exact hnt_ne_x b h
          · have := hnt_inj ht hb hnt; dsimp [b'] at h2; simp [hxb] at h2; omega
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨_, h⟩ | ⟨h, _⟩
          · have := hnt_inj hb (by omega) (Option.some.inj h); omega
          · simp at h
      let M₃ := M₂.addEdgeInFace hface_b hne_b
      refine ⟨D₂ ⊕ Bool, inferInstance, inferInstance, M₃,
        M₂.isPlanar_addEdgeInFace hface_b hne_b hno₂ hP₂,
        M₂.isSimple_addEdgeInFace hS₂ hface_b hne_b (by rw [hp1t, hp2t]; simp)
          (by rw [hp1t, hp2t]; exact hnadj_b),
        ⟨_, hfc₂.addEdgeInFace hface_b hne_b hdiff_b⟩, fun u w ↦ ?_⟩
      rw [M₂.toSimpleGraph_addEdgeInFace_adj hface_b hne_b (by rw [hp1t, hp2t]; simp), hp1t, hp2t]
      simp [hxb]
    · exact ⟨D₂, inferInstance, inferInstance, M₂, hP₂, hS₂, ⟨_, hfc₂⟩, fun u w ↦ by simp [hxb]⟩
  obtain ⟨D₃, _, _, M₃, hP₃, hS₃, hF₃, hM₃_adj⟩ := hstep3
  -- Verify exact adjacency equivalence and connectedness of `M₃`.
  have hadj_final : ∀ u w : Option V, M₃.toSimpleGraph.Adj u w ↔
      match u, w with
      | some u', some w' =>
        M.toSimpleGraph.Adj u' w' ∧ (u' = x → adjX w') ∧ (w' = x → adjX u')
      | some u', none => u' = x ∨ (M.toSimpleGraph.Adj x u' ∧ adjV u')
      | none, some w' => w' = x ∨ (M.toSimpleGraph.Adj x w' ∧ adjV w')
      | none, none => False := by
    have hadj_x_iff : ∀ u' : V, M.toSimpleGraph.Adj x u' ↔ ∃ t < deg, nt t = u' := fun u' ↦ by
      constructor
      · rintro ⟨_, d, hs', ht'⟩
        obtain ⟨t, ht, rfl⟩ := (hall_x d).mp hs'
        exact ⟨t, ht, ht'⟩
      · rintro ⟨t, _, rfl⟩
        exact ⟨(hnt_ne_x t).symm, (M.σ ^ t) d_out, M.src_σ_pow t d_out, rfl⟩
    have hv_iff : ∀ t < deg, adjV (nt t) ↔ a ≤ t ∧ t ≤ b := fun t ht ↦ by
      constructor
      · intro h
        by_contra hnot
        have : t < a ∨ b < t := by omega
        rcases this with h1 | h2
        · exact hlo t h1 h
        · exact hhi t h2 ht h
      · rintro ⟨h1, h2⟩
        rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
        · exact hva
        · rcases Nat.eq_or_lt_of_le h2 with rfl | h2'
          · exact hvb
          · exact (hcov t ht).resolve_left (hmid t h1' h2')
    have hx_iff : ∀ t < deg, adjX (nt t) ↔ t < a' ∨ b' ≤ t := fun t ht ↦ by
      dsimp [a', b']
      by_cases hxa : adjX (nt a) <;> by_cases hxb : adjX (nt b) <;> simp only [hxa, hxb, ↓reduceIte]
      · constructor
        · intro h; by_contra hnot; exact hmid t (by omega) (by omega) h
        · intro h
          rcases (show t < a ∨ t = a ∨ t = b ∨ b < t by omega) with h1 | rfl | rfl | h2
          · exact (hcov t ht).resolve_right (hlo t h1)
          · exact hxa
          · exact hxb
          · exact (hcov t ht).resolve_right (hhi t h2 ht)
      · constructor
        · intro h; by_contra hnot
          rcases (show a < t ∧ t < b ∨ t = b by omega) with ⟨h1, h2⟩ | rfl
          · exact hmid t h1 h2 h
          · exact hxb h
        · intro h
          rcases (show t < a ∨ t = a ∨ b < t by omega) with h1 | rfl | h2
          · exact (hcov t ht).resolve_right (hlo t h1)
          · exact hxa
          · exact (hcov t ht).resolve_right (hhi t h2 ht)
      · constructor
        · intro h; by_contra hnot
          rcases (show t = a ∨ a < t ∧ t < b by omega) with rfl | ⟨h1, h2⟩
          · exact hxa h
          · exact hmid t h1 h2 h
        · intro h
          rcases (show t < a ∨ t = b ∨ b < t by omega) with h1 | rfl | h2
          · exact (hcov t ht).resolve_right (hlo t h1)
          · exact hxb
          · exact (hcov t ht).resolve_right (hhi t h2 ht)
      · constructor
        · intro h; by_contra hnot
          rcases (show t = a ∨ a < t ∧ t < b ∨ t = b by omega) with rfl | ⟨h1, h2⟩ | rfl
          · exact hxa h
          · exact hmid t h1 h2 h
          · exact hxb h
        · intro h
          rcases (show t < a ∨ b < t by omega) with h1 | h2
          · exact (hcov t ht).resolve_right (hlo t h1)
          · exact (hcov t ht).resolve_right (hhi t h2 ht)
    have hnone_some : ∀ w' : V, M₃.toSimpleGraph.Adj none (some w') ↔
        w' = x ∨ (M.toSimpleGraph.Adj x w' ∧ adjV w') := fun w' ↦ by
      rw [hM₃_adj, hM₂_adj, hM₁_adj, Sym2.eq_iff, Sym2.eq_iff, hadj_x_iff]
      simp only [Option.some.injEq, false_and, or_false, reduceCtorEq, true_and]
      constructor
      · rintro (((rfl | ⟨t, ht, h1, h2, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩)
        · exact Or.inl rfl
        · refine Or.inr ⟨⟨t, ht, rfl⟩, (hv_iff t ht).mpr ⟨?_, ?_⟩⟩
          · dsimp [a'] at h1; split_ifs at h1 <;> omega
          · dsimp [b'] at h2; split_ifs at h2 <;> omega
        · exact Or.inr ⟨⟨a, by omega, rfl⟩, hva⟩
        · exact Or.inr ⟨⟨b, hb, rfl⟩, hvb⟩
      · rintro (rfl | ⟨⟨t, ht, rfl⟩, hvt⟩)
        · exact Or.inl (Or.inl (Or.inl rfl))
        · obtain ⟨h1, h2⟩ := (hv_iff t ht).mp hvt
          by_cases hta : t = a
          · subst hta
            by_cases hxa : adjX (nt t)
            · exact Or.inl (Or.inr ⟨hxa, rfl⟩)
            · refine Or.inl (Or.inl (Or.inr ⟨t, ht, ?_, ?_, rfl⟩))
              · dsimp [a']; simp [hxa]
              · dsimp [b']; split_ifs <;> omega
          · by_cases htb : t = b
            · subst htb
              by_cases hxb : adjX (nt t)
              · exact Or.inr ⟨hxb, rfl⟩
              · refine Or.inl (Or.inl (Or.inr ⟨t, ht, ?_, ?_, rfl⟩))
                · dsimp [a']; split_ifs <;> omega
                · dsimp [b']; simp [hxb]
            · refine Or.inl (Or.inl (Or.inr ⟨t, ht, ?_, ?_, rfl⟩))
              · dsimp [a']; split_ifs <;> omega
              · dsimp [b']; split_ifs <;> omega
    intro u w
    cases u with
    | none =>
      cases w with
      | none =>
        rw [hM₃_adj, hM₂_adj, hM₁_adj, Sym2.eq_iff, Sym2.eq_iff]; simp
      | some w' => exact hnone_some w'
    | some u' =>
      cases w with
      | none => rw [M₃.toSimpleGraph.adj_comm]; exact hnone_some u'
      | some w' =>
        rw [hM₃_adj, hM₂_adj, hM₁_adj, Sym2.eq_iff, Sym2.eq_iff]
        simp only [reduceCtorEq, false_and, and_false, or_false]
        constructor
        · rintro ⟨hadjM, h1, h2⟩
          refine ⟨hadjM, fun hux ↦ ?_, fun hwx ↦ ?_⟩
          · obtain ⟨t, ht, rfl⟩ := (hadj_x_iff w').mp (hux ▸ hadjM)
            exact (hx_iff t ht).mpr (h1 hux t ht rfl)
          · obtain ⟨t, ht, rfl⟩ := (hadj_x_iff u').mp (hwx ▸ hadjM.symm)
            exact (hx_iff t ht).mpr (h2 hwx t ht rfl)
        · rintro ⟨hadjM, h1, h2⟩
          refine ⟨hadjM, fun hux t ht hnt ↦ ?_, fun hwx t ht hnt ↦ ?_⟩
          · rw [← hnt] at h1; exact (hx_iff t ht).mp (h1 hux)
          · rw [← hnt] at h2; exact (hx_iff t ht).mp (h2 hwx)
  -- Connectedness of `M₃`: edges of `M` stay in `M₃` or reroute via `none`.
  have hconn₃ : M₃.toSimpleGraph.Connected := by
    have hxn : M₃.toSimpleGraph.Adj (some x) none := (hadj_final (some x) none).mpr (Or.inl rfl)
    have hstep : ∀ u w : V, M.toSimpleGraph.Adj u w →
        M₃.toSimpleGraph.Reachable (some u) (some w) := by
      intro u w huw
      by_cases hux : u = x
      · subst hux
        by_cases hxw : adjX w
        · exact ((hadj_final (some x) (some w)).mpr
            ⟨huw, fun _ ↦ hxw, fun h ↦ absurd h huw.ne.symm⟩).reachable
        · have hvw : adjV w := by
            rcases huw with ⟨_, d, hs', ht'⟩
            obtain ⟨t, ht, rfl⟩ := (hall_x d).mp hs'
            rw [← ht']; exact (hcov t ht).resolve_left (by rw [ht']; exact hxw)
          exact hxn.reachable.trans ((hadj_final none (some w)).mpr (Or.inr ⟨huw, hvw⟩)).reachable
      · by_cases hwx : w = x
        · subst hwx
          by_cases hxu : adjX u
          · exact ((hadj_final (some u) (some x)).mpr
              ⟨huw, fun h ↦ absurd h hux, fun _ ↦ hxu⟩).reachable
          · have hvu : adjV u := by
              rcases huw.symm with ⟨_, d, hs', ht'⟩
              obtain ⟨t, ht, rfl⟩ := (hall_x d).mp hs'
              rw [← ht']; exact (hcov t ht).resolve_left (by rw [ht']; exact hxu)
            exact ((hadj_final (some u) none).mpr (Or.inr ⟨huw.symm, hvu⟩)).reachable.trans
              hxn.symm.reachable
        · exact ((hadj_final (some u) (some w)).mpr
            ⟨huw, fun h ↦ absurd h hux, fun h ↦ absurd h hwx⟩).reachable
    have hreach_some : ∀ u w : V, M₃.toSimpleGraph.Reachable (some u) (some w) := fun u w ↦ by
      obtain ⟨p⟩ := hconn u w
      induction p with
      | nil => exact Reachable.refl _
      | @cons a' b' c' hab' _ ih => exact (hstep a' b' hab').trans ih
    refine ⟨fun u w ↦ ?_⟩
    cases u with
    | none =>
      cases w with
      | none => exact Reachable.refl _
      | some w' => exact hxn.symm.reachable.trans (hreach_some x w')
    | some u' =>
      cases w with
      | none => exact (hreach_some u' x).trans hxn.reachable
      | some w' => exact hreach_some u' w'
  exact ⟨D₃, inferInstance, inferInstance, M₃, hP₃, hS₃, hconn₃, hF₃, hadj_final⟩

end CombMap

end SimpleGraph
