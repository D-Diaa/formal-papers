module

public import PaperLib.Geometry.Incidence.CosetGeometry.CGroup
public import PaperLib.Geometry.Incidence.CosetGeometry.CoxeterGraph
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.GroupTheory.Perm.Fin

/-!
# Coxeter C-Groups, Hypertope Diagrams, and Non-Flag-Transitive C-Groups

This module constructs the canonical C-group attached to any Coxeter system, proves Tits's theorem
that the standard coset geometry of every Coxeter system satisfies the flag-transitivity law
`SatisfiesFT` and therefore defines a regular hypertope (when the rank is finite), constructs the
Coxeter diagram and universal Coxeter quotient homomorphism of any C-group, and formalizes an
explicit rank-3 non-string C-group on `alternatingGroup (Fin 5)` whose coset geometry fails
flag-transitivity.

## Main declarations

* `PaperLib.CoxeterSystem.toCGroup`: the canonical C-group `(W, (s_v)_{v ∈ V})` of a Coxeter
  system.
* `PaperLib.CoxeterSystem.satisfiesFT`: Tits's double-coset intersection law
  `W_J W_K ∩ W_L W_K = W_{J ∩ L} W_K` for arbitrary Coxeter systems.
* `PaperLib.DiagramGeometry.CoxeterGraph.standardHypertope`,
  `PaperLib.DiagramGeometry.CoxeterGraph.isRegularHypertope_standardHypertope`: the standard
  regular hypertope attached to any finite Coxeter graph.
* `PaperLib.DiagramGeometry.CGroup.coxeterDiagram`,
  `PaperLib.DiagramGeometry.CGroup.coxeterDiagramHom`,
  `PaperLib.DiagramGeometry.CGroup.coxeterDiagramHom_surjective`: the Coxeter diagram `G(C)` of a
  C-group `C` and the canonical surjective homomorphism `W(G(C)) ↠ G`.
* `PaperLib.DiagramGeometry.CGroup.alternating5CGroup`,
  `PaperLib.DiagramGeometry.CGroup.alternating5CGroup_not_satisfiesFT`: explicit rank-3 non-string
  C-group on `alternatingGroup (Fin 5)` failing `SatisfiesFT`.

## Source correspondence

* Standard Coxeter hypertopes (`thm:coxeter-standard-hypertope`):
  `PaperLib.CoxeterSystem.toCGroup`, `PaperLib.CoxeterSystem.satisfiesFT`,
  `PaperLib.DiagramGeometry.CoxeterGraph.standardHypertope`,
  `PaperLib.DiagramGeometry.CoxeterGraph.isRegularHypertope_standardHypertope`.
* Coxeter diagram of a regular hypertope / C-group (`def:cg-hypertope-diagram`):
  `PaperLib.DiagramGeometry.CGroup.coxeterDiagram`,
  `PaperLib.DiagramGeometry.CGroup.coxeterDiagramHom`,
  `PaperLib.DiagramGeometry.CGroup.coxeterDiagramHom_surjective`.
* Non-flag-transitive C-group example (`ex:cg-a5-non-ft`):
  `PaperLib.DiagramGeometry.CGroup.alternating5CGroup`,
  `PaperLib.DiagramGeometry.CGroup.alternating5CGroup_not_satisfiesFT`,
  `PaperLib.DiagramGeometry.CGroup.alternating5CGroup_not_isRegularHypertope`.
-/

public section

section CoxeterCGroup

open PaperLib.DiagramGeometry

namespace PaperLib.CoxeterSystem

variable {V W : Type*} [Group W] {M : _root_.CoxeterMatrix V} (cs : _root_.CoxeterSystem M W)

private lemma closure_simple_eq_parabolic (J : Set V) :
    Subgroup.closure (cs.simple '' J) = cs.parabolic J := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.closure_le]
    rintro _ ⟨i, hi, rfl⟩
    exact cs.simple_mem_parabolic hi
  · intro w hw
    obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
    have hsub : cs.support (cs.wordProd ω) ⊆ J := cs.mem_parabolic_iff_support_subset.mp hw
    have hmem : ∀ l : List V, (∀ i ∈ l, i ∈ J) →
        cs.wordProd l ∈ Subgroup.closure (cs.simple '' J) := by
      intro l hl
      induction l with
      | nil => simp [cs.wordProd_nil]
      | cons i t ih =>
        rw [cs.wordProd_cons]
        exact (Subgroup.closure (cs.simple '' J)).mul_mem
          (Subgroup.subset_closure ⟨i, hl i List.mem_cons_self, rfl⟩)
          (ih fun j hj ↦ hl j (List.mem_cons_of_mem _ hj))
    refine hmem ω fun i hi ↦ hsub ?_
    rw [cs.support_eq_setOf_mem_of_isReduced hω, Set.mem_ofPred_eq]
    exact hi

/-- The canonical C-group `(W, (cs.simple v)_{v ∈ V})` of a Coxeter system `cs`
(`thm:coxeter-standard-hypertope`). -/
@[expose] noncomputable def toCGroup : CGroup W V where
  gen := cs.simple
  gen_sq i := by simp
  gen_ne_one i := fun h1 ↦ by
    have hlen := congrArg cs.length h1
    simp at hlen
  closure_gen := by
    rw [← Set.image_univ, closure_simple_eq_parabolic cs, cs.parabolic_univ]
  parabolic_inf J K := by
    rw [closure_simple_eq_parabolic cs, closure_simple_eq_parabolic cs,
      closure_simple_eq_parabolic cs, cs.parabolic_inf]

/-- Distinguished involution generators of `toCGroup cs`. -/
@[simp] theorem toCGroup_gen (v : V) : (toCGroup cs).gen v = cs.simple v := by
  change cs.simple v = cs.simple v
  rfl

/-- Standard parabolic subgroups of `toCGroup cs` coincide with `cs.parabolic`. -/
@[simp] theorem toCGroup_parabolic (J : Set V) : (toCGroup cs).parabolic J = cs.parabolic J := by
  change Subgroup.closure (cs.simple '' J) = cs.parabolic J
  exact closure_simple_eq_parabolic cs J

private lemma support_isMinimalCosetRep_subset {J K : Set V} {u a : W}
    (hu_min : cs.IsMinimalCosetRep K u)
    (ha : a ∈ cs.parabolic J) (hau : a⁻¹ * u ∈ cs.parabolic K) :
    cs.support u ⊆ J := by
  obtain ⟨⟨u_a, v_a⟩, ⟨hu_a, hv_a, ha_eq⟩, _⟩ := cs.existsUnique_isMinimalCosetRep_mul K a
  have hua_u : u_a⁻¹ * u ∈ cs.parabolic K := by
    have h1 : u_a⁻¹ * u = v_a * (a⁻¹ * u) := by
      calc u_a⁻¹ * u = (u_a⁻¹ * (u_a * v_a)) * (a⁻¹ * u) := by
            rw [← ha_eq]
            simp [mul_assoc]
        _ = v_a * (a⁻¹ * u) := by simp
    rw [h1]
    exact (cs.parabolic K).mul_mem hv_a hau
  have hua_eq : u_a = u :=
    _root_.CoxeterSystem.IsMinimalCosetRep.eq_of_inv_mul_mem cs hu_a hu_min hua_u
  have ha_uv : a = u * v_a := ha_eq.trans (hua_eq ▸ rfl)
  have hlen_a : cs.length a = cs.length u + cs.length v_a :=
    ha_uv ▸ cs.length_mul_of_isMinimalCosetRep hu_min hv_a
  obtain ⟨ω_u, hred_u, hω_u⟩ := cs.exists_isReduced u
  obtain ⟨ω_v, hred_v, hω_v⟩ := cs.exists_isReduced v_a
  have hred_a : cs.IsReduced (ω_u ++ ω_v) := by
    change cs.length (cs.wordProd (ω_u ++ ω_v)) = (ω_u ++ ω_v).length
    have hu_len : ω_u.length = cs.length u := hω_u ▸ hred_u.eq.symm
    have hv_len : ω_v.length = cs.length v_a := hω_v ▸ hred_v.eq.symm
    rw [cs.wordProd_append, ← hω_u, ← hω_v, ← ha_uv, List.length_append, hu_len, hv_len, hlen_a]
  have hsupp_u : cs.support u ⊆ cs.support a := by
    intro i hi
    have h1 : cs.support u = {x : V | x ∈ ω_u} := by
      rw [hω_u]
      exact cs.support_eq_setOf_mem_of_isReduced hred_u
    have h2 : cs.support a = {x : V | x ∈ ω_u ++ ω_v} := by
      rw [ha_uv, hω_u, hω_v, ← cs.wordProd_append]
      exact cs.support_eq_setOf_mem_of_isReduced hred_a
    rw [h1, Set.mem_ofPred_eq] at hi
    rw [h2, Set.mem_ofPred_eq, List.mem_append]
    exact Or.inl hi
  exact hsupp_u.trans ((cs.mem_parabolic_iff_support_subset).mp ha)

/-- Every Coxeter system satisfies Tits's double-coset intersection law `SatisfiesFT`
(`thm:coxeter-standard-hypertope`(1)). -/
theorem satisfiesFT : (toCGroup cs).SatisfiesFT := by
  open scoped Pointwise in
  intro J K L
  refine Set.Subset.antisymm (fun x ⟨hxJK, hxLK⟩ ↦ ?_) ?_
  · obtain ⟨a, ha, k₁, hk₁, rfl⟩ := hxJK
    obtain ⟨c, hc, k₂, hk₂, hcm⟩ := hxLK
    rw [toCGroup_parabolic] at ha hk₁ hc hk₂
    obtain ⟨⟨u, k_x⟩, ⟨hu_min, hk_x, hx_eq⟩, _⟩ :=
      cs.existsUnique_isMinimalCosetRep_mul K (a * k₁)
    have hau : a⁻¹ * u ∈ cs.parabolic K := by
      have h1 : a⁻¹ * u = k₁ * k_x⁻¹ := by
        rw [← mul_inv_cancel_right a k₁, hx_eq]
        group
      rw [h1]
      exact (cs.parabolic K).mul_mem hk₁ ((cs.parabolic K).inv_mem hk_x)
    have hcu : c⁻¹ * u ∈ cs.parabolic K := by
      have hck : c * k₂ = u * k_x := hcm.trans hx_eq
      have h1 : c⁻¹ * u = k₂ * k_x⁻¹ := by
        rw [← mul_inv_cancel_right c k₂, hck]
        group
      rw [h1]
      exact (cs.parabolic K).mul_mem hk₂ ((cs.parabolic K).inv_mem hk_x)
    have huJ : u ∈ (toCGroup cs).parabolic J := by
      rw [toCGroup_parabolic]
      exact (cs.mem_parabolic_iff_support_subset).mpr
        (support_isMinimalCosetRep_subset cs hu_min ha hau)
    have huL : u ∈ (toCGroup cs).parabolic L := by
      rw [toCGroup_parabolic]
      exact (cs.mem_parabolic_iff_support_subset).mpr
        (support_isMinimalCosetRep_subset cs hu_min hc hcu)
    have huJL : u ∈ (toCGroup cs).parabolic (J ∩ L) := by
      rw [toCGroup_parabolic] at huJ huL ⊢
      rw [cs.parabolic_inf]
      exact ⟨huJ, huL⟩
    have hkx : k_x ∈ (toCGroup cs).parabolic K := by
      rw [toCGroup_parabolic]
      exact hk_x
    exact ⟨u, huJL, k_x, hkx, hx_eq.symm⟩
  · rintro x ⟨u, hu, k, hk, rfl⟩
    rw [toCGroup_parabolic] at hu hk
    rw [cs.parabolic_inf] at hu
    have huJ : u ∈ (toCGroup cs).parabolic J := by
      rw [toCGroup_parabolic]
      exact hu.1
    have huL : u ∈ (toCGroup cs).parabolic L := by
      rw [toCGroup_parabolic]
      exact hu.2
    have hk' : k ∈ (toCGroup cs).parabolic K := by
      rw [toCGroup_parabolic]
      exact hk
    exact ⟨⟨u, huJ, k, hk', rfl⟩, ⟨u, huL, k, hk', rfl⟩⟩

end PaperLib.CoxeterSystem

end CoxeterCGroup

namespace PaperLib.DiagramGeometry

namespace CoxeterGraph

/-- The **standard coset hypertope** `Γ(G)` associated to a Coxeter graph `G`. -/
@[expose] noncomputable def standardHypertope {V : Type*} (G : CoxeterGraph V) :
    CosetGeometry G.Group V :=
  (PaperLib.CoxeterSystem.toCGroup G.toCoxeterSystem).toCosetGeometry

/-- Maximal parabolic subgroups of `G.standardHypertope`. -/
@[simp] theorem standardHypertope_parabolic {V : Type*} (G : CoxeterGraph V) (v : V) :
    G.standardHypertope.parabolic v = G.toCoxeterSystem.parabolic {v}ᶜ := by
  change (PaperLib.CoxeterSystem.toCGroup G.toCoxeterSystem).parabolic {v}ᶜ =
    G.toCoxeterSystem.parabolic {v}ᶜ
  exact PaperLib.CoxeterSystem.toCGroup_parabolic G.toCoxeterSystem {v}ᶜ

/-- For any finite Coxeter graph `G`, `G.standardHypertope` is a regular hypertope
(`thm:coxeter-standard-hypertope`(2)). -/
theorem isRegularHypertope_standardHypertope {V : Type*} [Finite V] (G : CoxeterGraph V) :
    G.standardHypertope.IsRegularHypertope :=
  ((PaperLib.CoxeterSystem.toCGroup G.toCoxeterSystem).isRegularHypertope_iff).mpr
    (PaperLib.CoxeterSystem.satisfiesFT G.toCoxeterSystem)

end CoxeterGraph

section HypertopeDiagram

namespace CGroup

private lemma enatOrderOf_symm {G : Type*} [Group G] {a b : G}
    (ha : a * a = 1) (hb : b * b = 1) :
    CoxeterGraph.enatOrderOf (a * b) = CoxeterGraph.enatOrderOf (b * a) := by
  have h1 : (a * b)⁻¹ = b * a := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_right ha, inv_eq_of_mul_eq_one_right hb]
  have hord : orderOf (a * b) = orderOf (b * a) := by
    rw [← h1, orderOf_inv]
  by_cases h0 : orderOf (a * b) = 0
  · rw [(CoxeterGraph.enatOrderOf_eq_top_iff _).mpr h0,
      (CoxeterGraph.enatOrderOf_eq_top_iff _).mpr (hord ▸ h0)]
  · rw [CoxeterGraph.enatOrderOf_eq_natCast h0,
      CoxeterGraph.enatOrderOf_eq_natCast (hord ▸ h0), hord]

private lemma enatOrderOf_self_inv {G : Type*} [Group G] {a : G} (ha : a * a = 1) :
    CoxeterGraph.enatOrderOf (a * a) = 1 := by
  rw [ha, CoxeterGraph.enatOrderOf_eq_natCast (by simp), orderOf_one, Nat.cast_one]

private lemma two_le_enatOrderOf_mul {G : Type*} [Group G] {a b : G}
    (_ha2 : a * a = 1) (hb2 : b * b = 1) (hab : a ≠ b) :
    2 ≤ CoxeterGraph.enatOrderOf (a * b) := by
  by_cases h0 : orderOf (a * b) = 0
  · rw [(CoxeterGraph.enatOrderOf_eq_top_iff _).mpr h0]
    exact le_top
  · rw [CoxeterGraph.enatOrderOf_eq_natCast h0]
    norm_cast
    have hpos : 0 < orderOf (a * b) := Nat.pos_of_ne_zero h0
    have hne1 : orderOf (a * b) ≠ 1 := by
      intro h1
      have hm : a * b = 1 := orderOf_eq_one_iff.mp h1
      have heq : a = b := by
        calc a = a * (b * b) := by rw [hb2, mul_one]
          _ = (a * b) * b := (mul_assoc _ _ _).symm
          _ = b := by rw [hm, one_mul]
      exact hab heq
    omega

/-- The **Coxeter diagram** `G(C)` attached to a C-group `C`, with edge labels `ord(ρ_u ρ_v)`
(`def:cg-hypertope-diagram`). -/
@[expose] noncomputable def coxeterDiagram {G : Type*} [Group G] {V : Type*} (C : CGroup G V) :
    CoxeterGraph V :=
  CoxeterGraph.ofLabel (fun u v ↦ CoxeterGraph.enatOrderOf (C.gen u * C.gen v))
    (fun u v ↦ by exact enatOrderOf_symm (C.gen_sq u) (C.gen_sq v))
    (fun u ↦ by exact enatOrderOf_self_inv (C.gen_sq u))
    (fun {u v} huv ↦ by
      exact two_le_enatOrderOf_mul (C.gen_sq u) (C.gen_sq v) (C.gen_injective.ne huv))

/-- Label of `C.coxeterDiagram` on a pair of vertices `(u, v)`. -/
@[simp] theorem coxeterDiagram_label {G : Type*} [Group G] {V : Type*} (C : CGroup G V)
    (u v : V) : C.coxeterDiagram.label u v = CoxeterGraph.enatOrderOf (C.gen u * C.gen v) := by
  unfold coxeterDiagram
  rfl

/-- The canonical group homomorphism `W(G(C)) →* G` sending each simple generator of
`C.coxeterDiagram.Group` to `C.gen v` (`def:cg-hypertope-diagram`). -/
@[expose] noncomputable def coxeterDiagramHom {G : Type*} [Group G] {V : Type*} (C : CGroup G V) :
    C.coxeterDiagram.Group →* G :=
  C.coxeterDiagram.toCoxeterSystem.lift
    ⟨C.gen, fun u v ↦ by
      change (C.gen u * C.gen v) ^ (C.coxeterDiagram.toCoxeterMatrix u v) = 1
      rw [CoxeterGraph.toCoxeterMatrix_apply, C.coxeterDiagram_label,
        CoxeterGraph.toNat_enatOrderOf, pow_orderOf_eq_one]⟩

@[simp] theorem coxeterDiagramHom_simple {G : Type*} [Group G] {V : Type*} (C : CGroup G V)
    (v : V) : C.coxeterDiagramHom (C.coxeterDiagram.simple v) = C.gen v :=
  C.coxeterDiagram.toCoxeterSystem.lift_apply_simple _ v

/-- The canonical homomorphism `C.coxeterDiagramHom : W(G(C)) →* G` is surjective
(`def:cg-hypertope-diagram`). -/
theorem coxeterDiagramHom_surjective {G : Type*} [Group G] {V : Type*} (C : CGroup G V) :
    Function.Surjective C.coxeterDiagramHom := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← C.closure_gen, Subgroup.closure_le]
  rintro g ⟨v, rfl⟩
  exact ⟨C.coxeterDiagram.simple v, C.coxeterDiagramHom_simple v⟩

section Alternating5Example

/-- Explicit generators `ρ₀ = (0 1)(2 3)`, `ρ₁ = (0 1)(2 4)`, `ρ₂ = (0 2)(3 4)` in
`alternatingGroup (Fin 5)` forming a non-flag-transitive rank-3 C-group (`ex:cg-a5-non-ft`). -/
@[expose] def a5Gen : Fin 3 → alternatingGroup (Fin 5)
  | 0 => ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  | 1 => ⟨Equiv.swap 0 1 * Equiv.swap 2 4, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  | 2 => ⟨Equiv.swap 0 2 * Equiv.swap 3 4, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

private def a5List0 : List (alternatingGroup (Fin 5)) := [1, a5Gen 0]

private def a5List1 : List (alternatingGroup (Fin 5)) := [1, a5Gen 1]

private def a5List2 : List (alternatingGroup (Fin 5)) := [1, a5Gen 2]

private def a5List01 : List (alternatingGroup (Fin 5)) :=
  [1, a5Gen 0, a5Gen 1, a5Gen 0 * a5Gen 1, a5Gen 1 * a5Gen 0, a5Gen 0 * a5Gen 1 * a5Gen 0]

private def a5List02 : List (alternatingGroup (Fin 5)) :=
  [1, a5Gen 0, a5Gen 2, a5Gen 0 * a5Gen 2, a5Gen 0 * a5Gen 2 * a5Gen 0,
    (a5Gen 0 * a5Gen 2) ^ 2, (a5Gen 0 * a5Gen 2) ^ 2 * a5Gen 0,
    (a5Gen 0 * a5Gen 2) ^ 3, (a5Gen 0 * a5Gen 2) ^ 3 * a5Gen 0,
    (a5Gen 0 * a5Gen 2) ^ 4]

private def a5List12 : List (alternatingGroup (Fin 5)) :=
  [1, a5Gen 1, a5Gen 2, a5Gen 1 * a5Gen 2, a5Gen 1 * a5Gen 2 * a5Gen 1,
    (a5Gen 1 * a5Gen 2) ^ 2, (a5Gen 1 * a5Gen 2) ^ 2 * a5Gen 1,
    (a5Gen 1 * a5Gen 2) ^ 3, (a5Gen 1 * a5Gen 2) ^ 3 * a5Gen 1,
    (a5Gen 1 * a5Gen 2) ^ 4]

private lemma subgroup_closure_eq_list {H : Type*} [Group H]
    (gens : Set H) (L : List H)
    (h1 : (1 : H) ∈ L) (hmul : ∀ x ∈ L, ∀ y ∈ L, x * y ∈ L)
    (hinv : ∀ x ∈ L, x⁻¹ ∈ L) (hgens : ∀ g ∈ gens, g ∈ L)
    (hback : ∀ x ∈ L, x ∈ Subgroup.closure gens) :
    (Subgroup.closure gens : Set H) = {x : H | x ∈ L} := by
  let S : Subgroup H :=
    { carrier := {x : H | x ∈ L}
      one_mem' := h1
      mul_mem' := fun hx hy ↦ hmul _ hx _ hy
      inv_mem' := fun hx ↦ hinv _ hx }
  have hle : Subgroup.closure gens ≤ S := (Subgroup.closure_le S).mpr hgens
  exact Set.Subset.antisymm (fun x hx ↦ hle hx) hback

private lemma d5_closure_eq {H : Type*} [Group H] (a b : H)
    (ha : a * a = 1) (hb : b * b = 1)
    (h5 : (a * b) ^ 5 = 1) :
    (Subgroup.closure {a, b} : Set H) =
      {x : H | x ∈ ([1, a, b, a * b, a * b * a, (a * b) ^ 2, (a * b) ^ 2 * a,
        (a * b) ^ 3, (a * b) ^ 3 * a, (a * b) ^ 4] : List H)} := by
  set r : H := a * b
  have ha_inv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hb_inv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have hr_inv : r⁻¹ = r ^ 4 := by
    calc r⁻¹ = r⁻¹ * r ^ 5 := by rw [h5, mul_one]
      _ = r⁻¹ * (r * r ^ 4) := by rw [pow_succ']
      _ = r ^ 4 := by simp
  have har : a * r = b := by
    dsimp [r]
    rw [← mul_assoc, ha, one_mul]
  have hr4a : r ^ 4 * a = b := by
    rw [← hr_inv]
    dsimp [r]
    rw [mul_inv_rev, ha_inv, hb_inv, mul_assoc, ha, mul_one]
  have har_conj : a * r * a = r ^ 4 := by
    rw [← hr_inv]
    dsimp [r]
    rw [mul_inv_rev, ha_inv, hb_inv, ← mul_assoc, ha, one_mul]
  have har_pow : ∀ k : ℕ, a * r ^ k = (r ^ 4) ^ k * a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc a * r ^ (k + 1) = (a * r ^ k) * r := by rw [pow_succ, ← mul_assoc]
        _ = (r ^ 4) ^ k * (a * r) := by rw [ih, mul_assoc]
        _ = (r ^ 4) ^ k * ((a * r * a) * a) := by
            rw [mul_assoc (a * r) a a, ha, mul_one]
        _ = (r ^ 4) ^ (k + 1) * a := by rw [har_conj, ← mul_assoc, ← pow_succ]
  have hr_pow_mem : ∀ m : ℕ,
      r ^ (m % 5) ∈ ([1, a, b, r, r * a, r ^ 2, r ^ 2 * a,
        r ^ 3, r ^ 3 * a, r ^ 4] : List H) := by
    intro m
    have hm : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
    rcases hm with h | h | h | h | h <;> rw [h] <;> simp
  have hra_pow_mem : ∀ m : ℕ,
      r ^ (m % 5) * a ∈ ([1, a, b, r, r * a, r ^ 2, r ^ 2 * a,
        r ^ 3, r ^ 3 * a, r ^ 4] : List H) := by
    intro m
    have hm : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
    rcases hm with h | h | h | h | h <;> rw [h] <;> simp [hr4a]
  have hr_mod : ∀ m : ℕ, r ^ m = r ^ (m % 5) := by
    intro m
    conv_lhs => rw [← Nat.div_add_mod m 5, pow_add, pow_mul, h5, one_pow, one_mul]
  let L : List H := [1, a, b, r, r * a, r ^ 2, r ^ 2 * a, r ^ 3, r ^ 3 * a, r ^ 4]
  have h1 : (1 : H) ∈ L := by simp [L]
  have haL : a ∈ L := by simp [L]
  have hbL : b ∈ L := by simp [L]
  have hform : ∀ x ∈ L, ∃ i : ℕ, x = r ^ i ∨ x = r ^ i * a := by
    simp only [L, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, Or.inl (pow_zero r).symm⟩
    · exact ⟨0, Or.inr (by simp)⟩
    · exact ⟨4, Or.inr hr4a.symm⟩
    · exact ⟨1, Or.inl (pow_one r).symm⟩
    · exact ⟨1, Or.inr (by simp)⟩
    · exact ⟨2, Or.inl rfl⟩
    · exact ⟨2, Or.inr rfl⟩
    · exact ⟨3, Or.inl rfl⟩
    · exact ⟨3, Or.inr rfl⟩
    · exact ⟨4, Or.inl rfl⟩
  have hmul : ∀ x ∈ L, ∀ y ∈ L, x * y ∈ L := by
    intro x hx y hy
    obtain ⟨i, rfl | rfl⟩ := hform x hx <;> obtain ⟨j, rfl | rfl⟩ := hform y hy
    · rw [← pow_add, hr_mod]
      exact hr_pow_mem _
    · rw [← mul_assoc, ← pow_add, hr_mod]
      exact hra_pow_mem _
    · have hprod : (r ^ i * a) * r ^ j = r ^ ((i + 4 * j) % 5) * a := by
        calc (r ^ i * a) * r ^ j = r ^ i * (a * r ^ j) := mul_assoc _ _ _
          _ = r ^ i * ((r ^ 4) ^ j * a) := by rw [har_pow]
          _ = (r ^ (i + 4 * j)) * a := by rw [← pow_mul, ← mul_assoc, ← pow_add]
          _ = r ^ ((i + 4 * j) % 5) * a := by rw [hr_mod]
      rw [hprod]
      exact hra_pow_mem _
    · have hprod : (r ^ i * a) * (r ^ j * a) = r ^ ((i + 4 * j) % 5) := by
        calc (r ^ i * a) * (r ^ j * a) = r ^ i * (a * r ^ j) * a := by simp [mul_assoc]
          _ = r ^ i * ((r ^ 4) ^ j * a) * a := by rw [har_pow]
          _ = r ^ (i + 4 * j) * (a * a) := by simp [pow_add, pow_mul, mul_assoc]
          _ = r ^ ((i + 4 * j) % 5) := by rw [ha, mul_one, hr_mod]
      rw [hprod]
      exact hr_pow_mem _
  have hinv : ∀ x ∈ L, x⁻¹ ∈ L := by
    intro x hx
    obtain ⟨i, rfl | rfl⟩ := hform x hx
    · have hinv_r : (r ^ i)⁻¹ = r ^ ((4 * (i % 5)) % 5) := by
        rw [hr_mod]
        calc (r ^ (i % 5))⁻¹ = (r⁻¹) ^ (i % 5) := (inv_pow r _).symm
          _ = (r ^ 4) ^ (i % 5) := by rw [hr_inv]
          _ = r ^ ((4 * (i % 5)) % 5) := by rw [← pow_mul, hr_mod]
      rw [hinv_r]
      exact hr_pow_mem _
    · have hinv_ra : (r ^ i * a)⁻¹ = r ^ ((4 * (4 * i)) % 5) * a := by
        calc (r ^ i * a)⁻¹ = a⁻¹ * (r ^ i)⁻¹ := mul_inv_rev _ _
          _ = a * (r ^ 4) ^ i := by rw [ha_inv, ← inv_pow, hr_inv]
          _ = a * r ^ (4 * i) := by rw [← pow_mul]
          _ = (r ^ 4) ^ (4 * i) * a := har_pow _
          _ = r ^ ((4 * (4 * i)) % 5) * a := by rw [← pow_mul, hr_mod]
      rw [hinv_ra]
      exact hra_pow_mem _
  have ga : a ∈ Subgroup.closure ({a, b} : Set H) := Subgroup.subset_closure (Or.inl rfl)
  have gb : b ∈ Subgroup.closure ({a, b} : Set H) := Subgroup.subset_closure (Or.inr rfl)
  have gr : r ∈ Subgroup.closure ({a, b} : Set H) :=
    (Subgroup.closure ({a, b} : Set H)).mul_mem ga gb
  refine subgroup_closure_eq_list {a, b} L h1 hmul hinv ?_ ?_
  · rintro g (rfl | rfl)
    · exact haL
    · exact hbL
  · simp only [L, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Subgroup.one_mem _
    · exact ga
    · exact gb
    · exact gr
    · exact (Subgroup.closure ({a, b} : Set H)).mul_mem gr ga
    · exact (Subgroup.closure ({a, b} : Set H)).pow_mem gr 2
    · exact (Subgroup.closure ({a, b} : Set H)).mul_mem
        ((Subgroup.closure ({a, b} : Set H)).pow_mem gr 2) ga
    · exact (Subgroup.closure ({a, b} : Set H)).pow_mem gr 3
    · exact (Subgroup.closure ({a, b} : Set H)).mul_mem
        ((Subgroup.closure ({a, b} : Set H)).pow_mem gr 3) ga
    · exact (Subgroup.closure ({a, b} : Set H)).pow_mem gr 4

private lemma closure_01_eq :
    (Subgroup.closure (a5Gen '' (({0, 1} : Finset (Fin 3)) : Set (Fin 3))) :
      Set (alternatingGroup (Fin 5))) = {x | x ∈ a5List01} := by
  have g0 : a5Gen 0 ∈ Subgroup.closure (a5Gen '' (({0, 1} : Finset (Fin 3)) : Set (Fin 3))) :=
    Subgroup.subset_closure ⟨0, by decide, rfl⟩
  have g1 : a5Gen 1 ∈ Subgroup.closure (a5Gen '' (({0, 1} : Finset (Fin 3)) : Set (Fin 3))) :=
    Subgroup.subset_closure ⟨1, by decide, rfl⟩
  refine subgroup_closure_eq_list _ a5List01 (by decide) (by decide) (by decide) ?_ ?_
  · rintro _ ⟨i, hi, rfl⟩
    fin_cases i
    · decide
    · decide
    · exact absurd hi (by decide)
  · simp only [a5List01, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Subgroup.one_mem _
    · exact g0
    · exact g1
    · exact Subgroup.mul_mem _ g0 g1
    · exact Subgroup.mul_mem _ g1 g0
    · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ g0 g1) g0

private lemma closure_02_eq :
    (Subgroup.closure (a5Gen '' (({0, 2} : Finset (Fin 3)) : Set (Fin 3))) :
      Set (alternatingGroup (Fin 5))) = {x | x ∈ a5List02} := by
  have himg : a5Gen '' (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) = {a5Gen 0, a5Gen 2} := by
    ext z
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [himg]
  exact d5_closure_eq (a5Gen 0) (a5Gen 2) (by decide) (by decide) (by decide)

private lemma closure_12_eq :
    (Subgroup.closure (a5Gen '' (({1, 2} : Finset (Fin 3)) : Set (Fin 3))) :
      Set (alternatingGroup (Fin 5))) = {x | x ∈ a5List12} := by
  have himg : a5Gen '' (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) = {a5Gen 1, a5Gen 2} := by
    ext z
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [himg]
  exact d5_closure_eq (a5Gen 1) (a5Gen 2) (by decide) (by decide) (by decide)

private lemma closure_0_eq :
    (Subgroup.closure (a5Gen '' (({0} : Finset (Fin 3)) : Set (Fin 3))) :
      Set (alternatingGroup (Fin 5))) = {x | x ∈ a5List0} := by
  have g0 : a5Gen 0 ∈ Subgroup.closure (a5Gen '' (({0} : Finset (Fin 3)) : Set (Fin 3))) :=
    Subgroup.subset_closure ⟨0, by decide, rfl⟩
  refine subgroup_closure_eq_list _ a5List0 (by decide) (by decide) (by decide) ?_ ?_
  · rintro _ ⟨i, hi, rfl⟩
    fin_cases i
    · decide
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
  · simp only [a5List0, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact g0

private lemma closure_1_eq :
    (Subgroup.closure (a5Gen '' (({1} : Finset (Fin 3)) : Set (Fin 3))) :
      Set (alternatingGroup (Fin 5))) = {x | x ∈ a5List1} := by
  have g1 : a5Gen 1 ∈ Subgroup.closure (a5Gen '' (({1} : Finset (Fin 3)) : Set (Fin 3))) :=
    Subgroup.subset_closure ⟨1, by decide, rfl⟩
  refine subgroup_closure_eq_list _ a5List1 (by decide) (by decide) (by decide) ?_ ?_
  · rintro _ ⟨i, hi, rfl⟩
    fin_cases i
    · exact absurd hi (by decide)
    · decide
    · exact absurd hi (by decide)
  · simp only [a5List1, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact g1

private lemma closure_2_eq :
    (Subgroup.closure (a5Gen '' (({2} : Finset (Fin 3)) : Set (Fin 3))) :
      Set (alternatingGroup (Fin 5))) = {x | x ∈ a5List2} := by
  have g2 : a5Gen 2 ∈ Subgroup.closure (a5Gen '' (({2} : Finset (Fin 3)) : Set (Fin 3))) :=
    Subgroup.subset_closure ⟨2, by decide, rfl⟩
  refine subgroup_closure_eq_list _ a5List2 (by decide) (by decide) (by decide) ?_ ?_
  · rintro _ ⟨i, hi, rfl⟩
    fin_cases i
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · decide
  · simp only [a5List2, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact g2

private lemma closure_012_eq :
    Subgroup.closure (a5Gen '' (({0, 1, 2} : Finset (Fin 3)) : Set (Fin 3))) = ⊤ := by
  let Q₃₀ : List (Equiv.Perm (Fin 5)) :=
    (a5List01.flatMap fun u ↦ a5List12.map fun v ↦ (u * v).1).eraseDups
  have hQ30_len : Q₃₀.length = 30 := by decide
  let extra : alternatingGroup (Fin 5) := a5Gen 0 * (a5Gen 1 * a5Gen 2) * a5Gen 0
  let L₃₁ : List (Equiv.Perm (Fin 5)) := extra.1 :: Q₃₀
  have hL31_nodup : L₃₁.Nodup := by decide
  have hL31_len : L₃₁.length = 31 := by simp [L₃₁, hQ30_len]
  classical
  set H : Subgroup (alternatingGroup (Fin 5)) :=
    Subgroup.closure (a5Gen '' (({0, 1, 2} : Finset (Fin 3)) : Set (Fin 3)))
  have g0 : a5Gen 0 ∈ H := Subgroup.subset_closure ⟨0, by decide, rfl⟩
  have g1 : a5Gen 1 ∈ H := Subgroup.subset_closure ⟨1, by decide, rfl⟩
  have g2 : a5Gen 2 ∈ H := Subgroup.subset_closure ⟨2, by decide, rfl⟩
  have hle01 : Subgroup.closure (a5Gen '' (({0, 1} : Finset (Fin 3)) : Set (Fin 3))) ≤ H := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, hi, rfl⟩
    fin_cases i
    · exact g0
    · exact g1
    · contradiction
  have hle12 : Subgroup.closure (a5Gen '' (({1, 2} : Finset (Fin 3)) : Set (Fin 3))) ≤ H := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, hi, rfl⟩
    fin_cases i
    · contradiction
    · exact g1
    · exact g2
  have hextra_memH : extra ∈ H := H.mul_mem (H.mul_mem g0 (H.mul_mem g1 g2)) g0
  have hex_in_H : ∀ p ∈ L₃₁, ∃ z : H, z.1.1 = p := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hpQ
    · exact ⟨⟨extra, hextra_memH⟩, rfl⟩
    · have hpFlat := (List.mem_eraseDups).mp hpQ
      obtain ⟨u, hu, hp1⟩ := List.mem_flatMap.mp hpFlat
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp1
      have hu' : u ∈ Subgroup.closure (a5Gen '' (({0, 1} : Finset (Fin 3)) : Set (Fin 3))) := by
        rw [← SetLike.mem_coe, closure_01_eq]
        exact hu
      have hv' : v ∈ Subgroup.closure (a5Gen '' (({1, 2} : Finset (Fin 3)) : Set (Fin 3))) := by
        rw [← SetLike.mem_coe, closure_12_eq]
        exact hv
      exact ⟨⟨u * v, H.mul_mem (hle01 hu') (hle12 hv')⟩, rfl⟩
  have hcard31 : 31 ≤ Nat.card H := by
    let f : Fin L₃₁.length → H :=
      fun i ↦ (hex_in_H L₃₁[i] (List.getElem_mem i.2)).choose
    have hinj : Function.Injective f := by
      intro i₁ i₂ hab
      have h1 : (f i₁).1.1 = L₃₁[i₁] :=
        (hex_in_H L₃₁[i₁] (List.getElem_mem i₁.2)).choose_spec
      have h2 : (f i₂).1.1 = L₃₁[i₂] :=
        (hex_in_H L₃₁[i₂] (List.getElem_mem i₂.2)).choose_spec
      have heq : L₃₁[i₁.1] = L₃₁[i₂.1] :=
        h1.symm.trans ((congrArg (fun x : H ↦ x.1.1) hab).trans h2)
      exact Fin.ext (hL31_nodup.getElem_inj_iff.mp heq)
    have hle := Fintype.card_le_of_injective f hinj
    rwa [Fintype.card_fin, hL31_len, ← Nat.card_eq_fintype_card] at hle
  have hdvd : Nat.card H ∣ 60 := by
    have hd := Subgroup.card_subgroup_dvd_card H
    have h60 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
      rw [Nat.card_eq_fintype_card]
      decide
    rwa [h60] at hd
  have hcard60 : Nat.card H = Nat.card (alternatingGroup (Fin 5)) := by
    have h60 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
      rw [Nat.card_eq_fintype_card]
      decide
    obtain ⟨k, hk⟩ := hdvd
    have hk1 : k = 1 := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp at hk
      · have h2 : 31 * k ≤ Nat.card H * k := Nat.mul_le_mul_right k hcard31
        rw [← hk] at h2
        omega
    rw [h60, hk, hk1, mul_one]
  exact Subgroup.eq_top_of_card_eq H hcard60

private def a5Finset (S : Finset (Fin 3)) : Finset (alternatingGroup (Fin 5)) :=
  if S = ∅ then {1}
  else if S = {0} then a5List0.toFinset
  else if S = {1} then a5List1.toFinset
  else if S = {2} then a5List2.toFinset
  else if S = {0, 1} then a5List01.toFinset
  else if S = {0, 2} then a5List02.toFinset
  else if S = {1, 2} then a5List12.toFinset
  else Finset.univ

private lemma a5Finset_e : a5Finset ∅ = {1} := by decide

private lemma a5Finset_0 : a5Finset {0} = a5List0.toFinset := by decide

private lemma a5Finset_1 : a5Finset {1} = a5List1.toFinset := by decide

private lemma a5Finset_2 : a5Finset {2} = a5List2.toFinset := by decide

private lemma a5Finset_01 : a5Finset {0, 1} = a5List01.toFinset := by decide

private lemma a5Finset_02 : a5Finset {0, 2} = a5List02.toFinset := by decide

private lemma a5Finset_12 : a5Finset {1, 2} = a5List12.toFinset := by decide

private lemma a5Finset_012 : a5Finset {0, 1, 2} = Finset.univ := by decide

private lemma a5_closed (S : Finset (Fin 3)) :
    (Subgroup.closure (a5Gen '' (S : Set (Fin 3))) : Set (alternatingGroup (Fin 5))) =
      a5Finset S := by
  have hS : ∀ T : Finset (Fin 3), T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = {2} ∨ T = {0, 1} ∨
      T = {0, 2} ∨ T = {1, 2} ∨ T = {0, 1, 2} := by
    decide
  rcases hS S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [a5Finset_e]
    ext g
    simp
  · rw [closure_0_eq, a5Finset_0]
    ext g
    simp
  · rw [closure_1_eq, a5Finset_1]
    ext g
    simp
  · rw [closure_2_eq, a5Finset_2]
    ext g
    simp
  · rw [closure_01_eq, a5Finset_01]
    ext g
    simp
  · rw [closure_02_eq, a5Finset_02]
    ext g
    simp
  · rw [closure_12_eq, a5Finset_12]
    ext g
    simp
  · rw [closure_012_eq, a5Finset_012]
    ext g
    simp

/-- Explicit rank-3 non-string C-group on `alternatingGroup (Fin 5)` generated by
`ρ₀ = (0 1)(2 3)`, `ρ₁ = (0 1)(2 4)`, and `ρ₂ = (0 2)(3 4)` (`ex:cg-a5-non-ft`). -/
@[expose] def alternating5CGroup : CGroup (alternatingGroup (Fin 5)) (Fin 3) where
  gen := a5Gen
  gen_sq i := by fin_cases i <;> decide
  gen_ne_one i := by fin_cases i <;> decide
  closure_gen := by
    have himg : Set.range a5Gen = a5Gen '' ({0, 1, 2} : Finset (Fin 3)) := by
      ext z
      refine ⟨?_, fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩⟩
      rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
    rw [himg]
    exact closure_012_eq
  parabolic_inf J K := by
    classical
    have hJ := Set.toFinite J
    have hK := Set.toFinite K
    rw [← hJ.coe_toFinset, ← hK.coe_toFinset, ← Finset.coe_inter]
    ext g
    rw [Subgroup.mem_inf, ← SetLike.mem_coe, ← SetLike.mem_coe, ← SetLike.mem_coe,
      a5_closed hJ.toFinset, a5_closed hK.toFinset, a5_closed (hJ.toFinset ∩ hK.toFinset),
      Finset.mem_coe, Finset.mem_coe, Finset.mem_coe, ← Finset.mem_inter]
    suffices h : ∀ s t : Finset (Fin 3), a5Finset s ∩ a5Finset t = a5Finset (s ∩ t) by
      rw [h hJ.toFinset hK.toFinset]
    decide

/-- `alternating5CGroup` is a non-string C-group whose coset geometry fails Tits's
double-coset flag-transitivity condition `SatisfiesFT` (`ex:cg-a5-non-ft`):
`G_{0,1} G_{1,2} ∩ G_{0,2} G_{1,2} ≠ G_0 G_{1,2}`. -/
theorem alternating5CGroup_not_satisfiesFT : ¬ alternating5CGroup.SatisfiesFT := by
  open scoped Pointwise in
  intro hft
  have h := hft {0, 1} {1, 2} {0, 2}
  set x : alternatingGroup (Fin 5) := a5Gen 1 * a5Gen 0
  have hx1 : x ∈ (alternating5CGroup.parabolic {0, 1} : Set (alternatingGroup (Fin 5))) *
      (alternating5CGroup.parabolic {1, 2} : Set (alternatingGroup (Fin 5))) := by
    have h1mem : (1 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := Or.inr rfl
    have h0mem : (0 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := Or.inl rfl
    have g1 : a5Gen 1 ∈ alternating5CGroup.parabolic {0, 1} :=
      alternating5CGroup.gen_mem_parabolic h1mem
    have g0 : a5Gen 0 ∈ alternating5CGroup.parabolic {0, 1} :=
      alternating5CGroup.gen_mem_parabolic h0mem
    exact ⟨x, (alternating5CGroup.parabolic {0, 1}).mul_mem g1 g0,
      1, (alternating5CGroup.parabolic {1, 2}).one_mem, mul_one x⟩
  have hx2 : x ∈ (alternating5CGroup.parabolic {0, 2} : Set (alternatingGroup (Fin 5))) *
      (alternating5CGroup.parabolic {1, 2} : Set (alternatingGroup (Fin 5))) := by
    have h02 : a5Gen 0 * a5Gen 2 * a5Gen 0 * a5Gen 2 * a5Gen 0 ∈
        alternating5CGroup.parabolic {0, 2} := by
      have h0mem : (0 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := Or.inl rfl
      have h2mem : (2 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := Or.inr rfl
      have g0 : a5Gen 0 ∈ alternating5CGroup.parabolic {0, 2} :=
        alternating5CGroup.gen_mem_parabolic h0mem
      have g2 : a5Gen 2 ∈ alternating5CGroup.parabolic {0, 2} :=
        alternating5CGroup.gen_mem_parabolic h2mem
      exact (alternating5CGroup.parabolic {0, 2}).mul_mem
        ((alternating5CGroup.parabolic {0, 2}).mul_mem
          ((alternating5CGroup.parabolic {0, 2}).mul_mem
            ((alternating5CGroup.parabolic {0, 2}).mul_mem g0 g2) g0) g2) g0
    have h12 : a5Gen 1 * a5Gen 2 * a5Gen 1 * a5Gen 2 ∈
        alternating5CGroup.parabolic {1, 2} := by
      have h1mem : (1 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := Or.inl rfl
      have h2mem : (2 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := Or.inr rfl
      have g1 : a5Gen 1 ∈ alternating5CGroup.parabolic {1, 2} :=
        alternating5CGroup.gen_mem_parabolic h1mem
      have g2 : a5Gen 2 ∈ alternating5CGroup.parabolic {1, 2} :=
        alternating5CGroup.gen_mem_parabolic h2mem
      exact (alternating5CGroup.parabolic {1, 2}).mul_mem
        ((alternating5CGroup.parabolic {1, 2}).mul_mem
          ((alternating5CGroup.parabolic {1, 2}).mul_mem g1 g2) g1) g2
    exact ⟨a5Gen 0 * a5Gen 2 * a5Gen 0 * a5Gen 2 * a5Gen 0, h02,
      a5Gen 1 * a5Gen 2 * a5Gen 1 * a5Gen 2, h12, by decide⟩
  have hx12 : x ∈ (alternating5CGroup.parabolic ({0, 1} ∩ {0, 2}) :
      Set (alternatingGroup (Fin 5))) *
      (alternating5CGroup.parabolic {1, 2} : Set (alternatingGroup (Fin 5))) :=
    h ▸ ⟨hx1, hx2⟩
  obtain ⟨u, hu, v, hv, huv⟩ := hx12
  have hu_mem : u = 1 ∨ u = a5Gen 0 := by
    have hu' := alternating5CGroup.mem_parabolic_singleton_iff 0 u
    have hinter : ({0, 1} ∩ {0, 2} : Set (Fin 3)) = {0} := by
      ext i
      fin_cases i <;> simp
    rw [hinter] at hu
    exact hu'.mp hu
  have hv_mem : v ∈ a5List12 := by
    have hv' : v ∈ (Subgroup.closure (a5Gen '' (({1, 2} : Finset (Fin 3)) : Set (Fin 3))) :
        Set (alternatingGroup (Fin 5))) := by
      simpa [CGroup.parabolic_def, alternating5CGroup] using hv
    rw [closure_12_eq] at hv'
    exact hv'
  have hprod_ne : ∀ a ∈ ({1, a5Gen 0} : Finset (alternatingGroup (Fin 5))),
      ∀ b ∈ a5List12.toFinset, a * b ≠ x := by
    decide
  rcases hu_mem with rfl | rfl
  · exact hprod_ne 1 (by decide) v (List.mem_toFinset.mpr hv_mem) huv
  · exact hprod_ne (a5Gen 0) (by decide) v (List.mem_toFinset.mpr hv_mem) huv

/-- The coset geometry of `alternating5CGroup` is not a regular hypertope (`ex:cg-a5-non-ft`). -/
theorem alternating5CGroup_not_isRegularHypertope :
    ¬ alternating5CGroup.toCosetGeometry.IsRegularHypertope := by
  rw [alternating5CGroup.isRegularHypertope_iff]
  exact alternating5CGroup_not_satisfiesFT

end Alternating5Example

end CGroup

end HypertopeDiagram

end PaperLib.DiagramGeometry
