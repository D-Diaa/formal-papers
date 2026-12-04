module

public import PaperLib.AlgebraicGeometry.NodalCurveSpecialization.DualGraphSmoothing.Smoothing
public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Contraction

import Mathlib.Tactic.Ring

/-!
# Valence-One Tail Contraction and Tree-Quotient Smoothing

Defines `contractTailPushforward` and `contractTailExtend` on a dual graph with a valence-one tail,
proves Picard and degree-zero Jacobian isomorphisms together with unconditional Baker–Norine rank
invariance under tail contraction, and deduces triviality of tree Jacobians ($b_1(G) = 0$) and
smoothing rank monotonicity whenever `G.smoothing S` is a tree (in particular for full smoothing).

## Main declarations

* `TauCeti.DualGraph.contractTailPushforward`, `TauCeti.DualGraph.contractTailExtend`,
  `TauCeti.DualGraph.halfEdgeLink_contractTail`, `TauCeti.DualGraph.contractTailPicEquiv`,
  `TauCeti.DualGraph.contractTailPicZeroEquiv`,
  `TauCeti.DualGraph.bakerNorineRank_contractTailPushforward`.
* `TauCeti.DualGraph.mem_prinSubmodule_iff_divDeg_eq_zero_of_firstBetti_eq_zero`,
  `TauCeti.DualGraph.picZeroSubmodule_eq_bot_of_firstBetti_eq_zero`,
  `TauCeti.DualGraph.picDegLinearEquivOfFirstBettiEqZero`,
  `TauCeti.DualGraph.bakerNorineRank_eq_max_divDeg_of_firstBetti_eq_zero`,
  `TauCeti.DualGraph.smoothingPicMapOfFirstBettiEqZero`,
  `TauCeti.DualGraph.bakerNorineRank_le_smoothing_of_firstBetti_eq_zero`,
  `TauCeti.DualGraph.smoothingUnivPicMap`,
  `TauCeti.DualGraph.bakerNorineRank_smoothingPushforward_univ`,
  `TauCeti.DualGraph.bakerNorineRank_le_smoothing_univ`.
* `TauCeti.DualGraph.singleEdgeTree`, `TauCeti.DualGraph.nontrivial_vertex_singleEdgeTree`,
  `TauCeti.DualGraph.valence_singleEdgeTree`, `TauCeti.DualGraph.firstBetti_singleEdgeTree`,
  `TauCeti.DualGraph.picZeroSubmodule_singleEdgeTree`,
  `TauCeti.DualGraph.bakerNorineRank_contractTailPushforward_singleEdgeTree`.
-/

@[expose] public section

namespace TauCeti.DualGraph

open Finset

universe u v

/-! ### Tail-contraction divisor pushforward and zero-extension -/

section TailContractionDefs
variable {ι : Type v} (G : DualGraph.{u, v} ι)

/-- Tail-contraction divisor pushforward $\kappa_{v_0} : \mathbb{Z}^{V(G)} \to
\mathbb{Z}^{V(G) \setminus \{v_0\}}$ moving the multiplicity at `v₀` onto `G.attachment hv`. -/
noncomputable def contractTailPushforward {v₀ : G.Vertex} (hv : G.valence v₀ = 1) :
    (G.Vertex → ℤ) →ₗ[ℤ] ((G.contractTail hv).Vertex → ℤ) where
  toFun D u := D u.1 + if u.1 = G.attachment hv then D v₀ else 0
  map_add' _ _ := by ext u; dsimp; split_ifs <;> ring
  map_smul' _ _ := by ext u; dsimp; split_ifs <;> simp [mul_add]

/-- Definitional formula for `G.contractTailPushforward hv D`. -/
lemma contractTailPushforward_def {v₀ : G.Vertex} (hv : G.valence v₀ = 1) (D : G.Vertex → ℤ) :
    G.contractTailPushforward hv D =
      fun u ↦ D u.1 + if u.1 = G.attachment hv then D v₀ else 0 := rfl

/-- Pointwise value of `G.contractTailPushforward hv D` at a remaining vertex `u`. -/
@[simp, grind =] lemma contractTailPushforward_apply {v₀ : G.Vertex} (hv : G.valence v₀ = 1)
    (D : G.Vertex → ℤ) (u : (G.contractTail hv).Vertex) :
    G.contractTailPushforward hv D u = D u.1 + if u.1 = G.attachment hv then D v₀ else 0 := rfl

/-- Tail-extension linear map $\varepsilon_{v_0} : \mathbb{Z}^{V(G) \setminus \{v_0\}} \to
\mathbb{Z}^{V(G)}$ extending a divisor on `G.contractTail hv` by `0` at `v₀`. -/
def contractTailExtend {v₀ : G.Vertex} (hv : G.valence v₀ = 1) :
    ((G.contractTail hv).Vertex → ℤ) →ₗ[ℤ] (G.Vertex → ℤ) where
  toFun D' w := if hw : w = v₀ then 0 else D' ⟨w, hw⟩
  map_add' _ _ := by ext w; dsimp; split_ifs <;> simp
  map_smul' _ _ := by ext w; dsimp; split_ifs <;> simp

/-- Definitional formula for `G.contractTailExtend hv D'`. -/
lemma contractTailExtend_def {v₀ : G.Vertex} (hv : G.valence v₀ = 1)
    (D' : (G.contractTail hv).Vertex → ℤ) :
    G.contractTailExtend hv D' = fun w ↦ if hw : w = v₀ then 0 else D' ⟨w, hw⟩ := rfl

/-- Pointwise value of `G.contractTailExtend hv D'` at a vertex `w`. -/
lemma contractTailExtend_apply {v₀ : G.Vertex} (hv : G.valence v₀ = 1)
    (D' : (G.contractTail hv).Vertex → ℤ) (w : G.Vertex) :
    G.contractTailExtend hv D' w = if hw : w = v₀ then 0 else D' ⟨w, hw⟩ := rfl

/-- `G.contractTailExtend hv D'` vanishes at the contracted tail vertex `v₀`. -/
@[simp, grind =] lemma contractTailExtend_apply_self {v₀ : G.Vertex} (hv : G.valence v₀ = 1)
    (D' : (G.contractTail hv).Vertex → ℤ) : G.contractTailExtend hv D' v₀ = 0 := by
  rw [G.contractTailExtend_apply hv D' v₀, dite_eq_left_iff]; exact fun h ↦ False.elim (h rfl)

/-- `G.contractTailExtend hv D'` agrees with `D'` on every remaining vertex `u`. -/
@[simp, grind =] lemma contractTailExtend_apply_coe {v₀ : G.Vertex} (hv : G.valence v₀ = 1)
    (D' : (G.contractTail hv).Vertex → ℤ) (u : (G.contractTail hv).Vertex) :
    G.contractTailExtend hv D' u.1 = D' u := by
  rw [G.contractTailExtend_apply hv D' u.1, dite_eq_right_of_eq_false (eq_false u.2)]

/-- Evaluation of `G.contractTailExtend hv D'` at any vertex `w ≠ v₀`. -/
lemma contractTailExtend_apply_of_ne {v₀ : G.Vertex} (hv : G.valence v₀ = 1)
    (D' : (G.contractTail hv).Vertex → ℤ) {w : G.Vertex} (hw : w ≠ v₀) :
    G.contractTailExtend hv D' w = D' ⟨w, hw⟩ := G.contractTailExtend_apply_coe hv D' ⟨w, hw⟩

end TailContractionDefs

/-! ### Valence-one tail contraction: Picard equivalence and Baker–Norine rank invariance -/

section TailContraction
variable {ι : Type v} (G : DualGraph.{u, v} ι)

private lemma halfEdgeLink_eq_of_valence_eq_one {v₀ : G.Vertex} (hv : G.valence v₀ = 1)
    (w : G.Vertex) : G.halfEdgeLink v₀ w = if w = G.attachment hv then 1 else 0 := by
  obtain ⟨⟨e₀, i₀⟩, he₀⟩ := exists_endpoint_eq_of_valence_pos (G := G) (by omega : 0 < G.valence v₀)
  have hrev := endpoint_rev_eq_attachment hv he₀
  rw [G.halfEdgeLink_def]; split_ifs with hw
  · subst hw
    have hset : ({h : G.Edge × Fin 2 | G.endpoint h.1 h.2 = v₀ ∧
        G.endpoint h.1 h.2.rev = G.attachment hv} : Finset (G.Edge × Fin 2)) = {(e₀, i₀)} := by
      ext h; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun hh ↦ eq_of_valence_eq_one hv h (e₀, i₀) hh.1 he₀, fun hh ↦ hh ▸ ⟨he₀, hrev⟩⟩
    rw [hset, card_singleton]
  · refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun h _ ⟨hh1, hh2⟩ ↦ hw ?_)
    rw [← hh2, eq_of_valence_eq_one hv h (e₀, i₀) hh1 he₀, hrev]

private lemma halfEdgeLink_right_eq_of_valence_eq_one {v₀ : G.Vertex} (hv : G.valence v₀ = 1)
    (w : G.Vertex) : G.halfEdgeLink w v₀ = if w = G.attachment hv then 1 else 0 := by
  rw [G.halfEdgeLink_comm, G.halfEdgeLink_eq_of_valence_eq_one hv w]

/-- Contracting a valence-one vertex `v₀` preserves half-edge link multiplicities between all
remaining vertices. -/
@[simp, grind =] theorem halfEdgeLink_contractTail {v₀ : G.Vertex} (hv : G.valence v₀ = 1)
    (u w : (G.contractTail hv).Vertex) :
    (G.contractTail hv).halfEdgeLink u w = G.halfEdgeLink u.1 w.1 := by
  rw [(G.contractTail hv).halfEdgeLink_def, G.halfEdgeLink_def]
  refine Finset.card_bij (fun h _ ↦ (h.1.1, h.2)) (fun h hh ↦ ?_) (fun h₁ _ h₂ _ heq ↦ ?_)
    (fun h hh ↦ ?_)
  · rcases (mem_filter.mp hh).2 with ⟨h1, h2⟩
    exact mem_filter.mpr ⟨mem_univ _, congrArg Subtype.val h1, congrArg Subtype.val h2⟩
  · rcases Prod.mk.inj heq with ⟨heq1, heq2⟩; exact Prod.ext (Subtype.ext heq1) heq2
  · rcases (mem_filter.mp hh).2 with ⟨h1, h2⟩
    exact ⟨(⟨h.1, forall_endpoint_ne_of_ne_of_rev_ne (h1 ▸ u.2) (h2 ▸ w.2)⟩, h.2),
      mem_filter.mpr ⟨mem_univ _, Subtype.ext h1, Subtype.ext h2⟩, rfl⟩

/-- `contractTailPushforward` is a left inverse to `contractTailExtend`. -/
@[simp, grind =] theorem contractTailPushforward_extend {v₀ : G.Vertex} (hv : G.valence v₀ = 1)
    (D' : (G.contractTail hv).Vertex → ℤ) :
    G.contractTailPushforward hv (G.contractTailExtend hv D') = D' := by
  ext u; rw [G.contractTailPushforward_apply, G.contractTailExtend_apply_coe,
    G.contractTailExtend_apply_self, ite_self, add_zero]

/-- Tail-contraction pushforward preserves total divisor degree. -/
@[simp, grind =] theorem divDeg_contractTailPushforward {v₀ : G.Vertex} (hv : G.valence v₀ = 1)
    (D : G.Vertex → ℤ) : divDeg (G.contractTailPushforward hv D) = divDeg D := by
  let a : (G.contractTail hv).Vertex := ⟨G.attachment hv, attachment_ne hv⟩
  rw [divDeg_def, divDeg_def, Fintype.sum_eq_add_sum_subtype_ne D v₀,
    sum_congr rfl fun u _ ↦ G.contractTailPushforward_apply hv D u, sum_add_distrib,
    sum_eq_single a (fun u _ hua ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hua (Subtype.ext h)))
      (fun ha ↦ False.elim (ha (mem_univ a))),
    ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
  exact add_comm _ _

/-- Zero-extension across a valence-one tail preserves total divisor degree. -/
@[simp, grind =] theorem divDeg_contractTailExtend {v₀ : G.Vertex} (hv : G.valence v₀ = 1)
    (D' : (G.contractTail hv).Vertex → ℤ) :
    divDeg (G.contractTailExtend hv D') = divDeg D' := by
  rw [divDeg_def, Fintype.sum_eq_add_sum_subtype_ne _ v₀, G.contractTailExtend_apply_self hv D',
    zero_add, divDeg_def]
  exact sum_congr rfl fun u _ ↦ G.contractTailExtend_apply_coe hv D' u

/-- Tail-contraction divisor pushforward preserves nonnegativity. -/
theorem contractTailPushforward_nonneg {v₀ : G.Vertex} (hv : G.valence v₀ = 1)
    {D : G.Vertex → ℤ} (hD : 0 ≤ D) : 0 ≤ G.contractTailPushforward hv D := fun u ↦ by
  rw [contractTailPushforward_apply]
  split_ifs <;> [exact add_nonneg (hD u.1) (hD v₀); simpa using hD u.1]

/-- Zero-extension across a valence-one tail preserves nonnegativity. -/
theorem contractTailExtend_nonneg {v₀ : G.Vertex} (hv : G.valence v₀ = 1)
    {D' : (G.contractTail hv).Vertex → ℤ} (hD' : 0 ≤ D') :
    0 ≤ G.contractTailExtend hv D' := fun w ↦ by
  rw [contractTailExtend_apply]; split_ifs with hw <;> [exact le_rfl; exact hD' ⟨w, hw⟩]

/-- For a valence-one vertex `v₀`, `D - ε_{v₀}(κ_{v₀}(D))` equals the principal divisor of the
tail-supported potential `Pi.single v₀ (D v₀)`. -/
theorem sub_contractTailExtend_pushforward_eq_prinDiv {v₀ : G.Vertex} (hv : G.valence v₀ = 1)
    (D : G.Vertex → ℤ) :
    D - G.contractTailExtend hv (G.contractTailPushforward hv D) =
      G.prinDiv (Pi.single v₀ (D v₀)) := by
  have hlink_att : G.halfEdgeLink v₀ (G.attachment hv) = 1 := by
    rw [halfEdgeLink_eq_of_valence_eq_one G hv (G.attachment hv)]
    exact ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)
  ext w; by_cases hw : w = v₀
  · subst hw
    rw [Pi.sub_apply, G.contractTailExtend_apply_self hv, sub_zero, G.prinDiv_apply,
      sum_eq_single (G.attachment hv)
        (fun u _ hua ↦ by simp [halfEdgeLink_eq_of_valence_eq_one G hv u, hua])
        (fun ha ↦ False.elim (ha (mem_univ _))),
      hlink_att, Nat.cast_one, one_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne (attachment_ne hv), sub_zero]
  · rw [Pi.sub_apply, G.contractTailExtend_apply_of_ne hv _ hw,
      G.contractTailPushforward_apply hv D ⟨w, hw⟩, G.prinDiv_apply,
      sum_eq_single v₀
        (fun u _ huv₀ ↦ by simp [Pi.single_eq_of_ne hw, Pi.single_eq_of_ne huv₀])
        (fun hv₀ ↦ False.elim (hv₀ (mem_univ v₀))),
      Pi.single_eq_of_ne hw, Pi.single_eq_same, halfEdgeLink_right_eq_of_valence_eq_one G hv w]
    split_ifs <;> ring

/-- Tail-contraction pushforward intertwines `G.prinDiv f` with `(G.contractTail hv).prinDiv` of the
restricted potential `fun u ↦ f u.1`. -/
theorem contractTailPushforward_prinDiv {v₀ : G.Vertex} (hv : G.valence v₀ = 1)
    (f : G.Vertex → ℤ) :
    G.contractTailPushforward hv (G.prinDiv f) = (G.contractTail hv).prinDiv (fun u ↦ f u.1) := by
  have hlink_att : G.halfEdgeLink v₀ (G.attachment hv) = 1 := by
    rw [halfEdgeLink_eq_of_valence_eq_one G hv (G.attachment hv)]
    exact ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)
  have hv₀ : G.prinDiv f v₀ = f v₀ - f (G.attachment hv) := by
    rw [G.prinDiv_apply, sum_eq_single (G.attachment hv)
      (fun u _ hua ↦ by simp [halfEdgeLink_eq_of_valence_eq_one G hv u, hua])
      (fun ha ↦ False.elim (ha (mem_univ _))), hlink_att, Nat.cast_one, one_mul]
  ext u; rw [G.contractTailPushforward_apply, (G.contractTail hv).prinDiv_apply, G.prinDiv_apply,
    Fintype.sum_eq_add_sum_subtype_ne _ v₀, halfEdgeLink_right_eq_of_valence_eq_one G hv u.1, hv₀]
  have hsub : (∑ x : {x // x ≠ v₀}, (G.halfEdgeLink u.1 x.1 : ℤ) * (f u.1 - f x.1)) =
      ∑ x : (G.contractTail hv).Vertex,
        ((G.contractTail hv).halfEdgeLink u x : ℤ) * (f u.1 - f x.1) :=
    sum_congr rfl fun x _ ↦ by rw [G.halfEdgeLink_contractTail hv u x]
  rw [hsub]; split_ifs with hua <;> [rw [hua]; skip] <;> ring

/-- Extending a potential `f'` on `G.contractTail hv` across `v₀` by its attachment value
`f' ⟨G.attachment hv, attachment_ne hv⟩` produces `G.contractTailExtend hv` of
`(G.contractTail hv).prinDiv f'`. -/
theorem prinDiv_extend_eq_contractTailExtend {v₀ : G.Vertex} (hv : G.valence v₀ = 1)
    (f' : (G.contractTail hv).Vertex → ℤ) :
    G.prinDiv (fun w ↦ if hw : w = v₀ then f' ⟨G.attachment hv, attachment_ne hv⟩ else f' ⟨w, hw⟩) =
      G.contractTailExtend hv ((G.contractTail hv).prinDiv f') := by
  let ftilde : G.Vertex → ℤ :=
    fun w ↦ if hw : w = v₀ then f' ⟨G.attachment hv, attachment_ne hv⟩ else f' ⟨w, hw⟩
  have hft_v₀ : ftilde v₀ = f' ⟨G.attachment hv, attachment_ne hv⟩ :=
    dite_eq_left_of_eq_true (eq_true rfl)
  have hft_ne (w : G.Vertex) (hw : w ≠ v₀) : ftilde w = f' ⟨w, hw⟩ :=
    dite_eq_right_of_eq_false (eq_false hw)
  have hft_att : ftilde (G.attachment hv) = f' ⟨G.attachment hv, attachment_ne hv⟩ :=
    hft_ne _ (attachment_ne hv)
  change G.prinDiv ftilde = G.contractTailExtend hv ((G.contractTail hv).prinDiv f')
  ext w; by_cases hw : w = v₀
  · rw [hw, G.contractTailExtend_apply_self hv, G.prinDiv_apply]
    refine sum_eq_zero fun u _ ↦ ?_
    by_cases hua : u = G.attachment hv
    · rw [hua, hft_v₀, hft_att, sub_self, mul_zero]
    · simp [halfEdgeLink_eq_of_valence_eq_one G hv u, hua]
  · rw [G.contractTailExtend_apply_of_ne hv _ hw, (G.contractTail hv).prinDiv_apply,
      G.prinDiv_apply, Fintype.sum_eq_add_sum_subtype_ne _ v₀]
    have hv₀_term : (G.halfEdgeLink w v₀ : ℤ) * (ftilde w - ftilde v₀) = 0 := by
      by_cases hwa : w = G.attachment hv
      · rw [hwa, hft_att, hft_v₀, sub_self, mul_zero]
      · simp [halfEdgeLink_right_eq_of_valence_eq_one G hv w, hwa]
    rw [hv₀_term, zero_add]
    exact sum_congr rfl fun u _ ↦ by
      rw [G.halfEdgeLink_contractTail hv ⟨w, hw⟩ u, hft_ne w hw, hft_ne u.1 u.2]

/-- `G.contractTailPushforward hv` maps `G.prinSubmodule` into
`(G.contractTail hv).prinSubmodule`. -/
lemma prinSubmodule_le_comap_contractTailPushforward {v₀ : G.Vertex} (hv : G.valence v₀ = 1) :
    G.prinSubmodule ≤ (G.contractTail hv).prinSubmodule.comap (G.contractTailPushforward hv) := by
  intro d hd; obtain ⟨f, rfl⟩ := G.mem_prinSubmodule_iff.mp hd
  exact (G.contractTail hv).mem_prinSubmodule_iff.mpr
    ⟨fun u ↦ f u.1, (G.contractTailPushforward_prinDiv hv f).symm⟩

/-- `G.contractTailExtend hv` maps `(G.contractTail hv).prinSubmodule` into `G.prinSubmodule`. -/
lemma prinSubmodule_le_comap_contractTailExtend {v₀ : G.Vertex} (hv : G.valence v₀ = 1) :
    (G.contractTail hv).prinSubmodule ≤ G.prinSubmodule.comap (G.contractTailExtend hv) := by
  intro d' hd'; obtain ⟨f', rfl⟩ := (G.contractTail hv).mem_prinSubmodule_iff.mp hd'
  exact G.mem_prinSubmodule_iff.mpr ⟨_, G.prinDiv_extend_eq_contractTailExtend hv f'⟩

/-- Contracting a valence-one vertex `v₀` induces a $\mathbb{Z}$-linear isomorphism of chip-firing
Picard groups $\mathrm{Pic}(G) \simeq_{\mathbb{Z}} \mathrm{Pic}(G / v_0)$, with inverse induced by
zero-extension `contractTailExtend`. -/
noncomputable def contractTailPicEquiv {v₀ : G.Vertex} (hv : G.valence v₀ = 1) :
    G.Pic ≃ₗ[ℤ] (G.contractTail hv).Pic :=
  LinearEquiv.ofLinearMap
    (Submodule.mapQ G.prinSubmodule (G.contractTail hv).prinSubmodule
      (G.contractTailPushforward hv) (G.prinSubmodule_le_comap_contractTailPushforward hv))
    (Submodule.mapQ (G.contractTail hv).prinSubmodule G.prinSubmodule
      (G.contractTailExtend hv) (G.prinSubmodule_le_comap_contractTailExtend hv))
    (LinearMap.ext fun x ↦ Submodule.Quotient.induction_on _ x fun D' ↦ by
      simp [Submodule.mapQ_apply, G.contractTailPushforward_extend hv D'])
    (LinearMap.ext fun x ↦ Submodule.Quotient.induction_on _ x fun D ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mapQ_apply]
      exact (G.pic_mk_eq_mk_iff).mpr ⟨Pi.single v₀ (D v₀),
        G.sub_contractTailExtend_pushforward_eq_prinDiv hv D⟩)

/-- Action of `G.contractTailPicEquiv hv` on a divisor class `Submodule.Quotient.mk D`. -/
@[simp, grind =] lemma contractTailPicEquiv_mk {v₀ : G.Vertex} (hv : G.valence v₀ = 1)
    (D : G.Vertex → ℤ) : G.contractTailPicEquiv hv (Submodule.Quotient.mk D) =
      Submodule.Quotient.mk (G.contractTailPushforward hv D) := rfl

/-- Action of `(G.contractTailPicEquiv hv).symm` on a divisor class `Submodule.Quotient.mk D'`. -/
@[simp, grind =] lemma contractTailPicEquiv_symm_mk {v₀ : G.Vertex} (hv : G.valence v₀ = 1)
    (D' : (G.contractTail hv).Vertex → ℤ) :
    (G.contractTailPicEquiv hv).symm (Submodule.Quotient.mk D') =
      Submodule.Quotient.mk (G.contractTailExtend hv D') := rfl

/-- `G.contractTailPicEquiv hv` preserves total Picard degree. -/
@[simp, grind =] lemma picDeg_contractTailPicEquiv {v₀ : G.Vertex} (hv : G.valence v₀ = 1)
    (x : G.Pic) : (G.contractTail hv).picDeg (G.contractTailPicEquiv hv x) = G.picDeg x :=
  Submodule.Quotient.induction_on _ x fun D ↦ by
    rw [contractTailPicEquiv_mk, picDeg_mk, picDeg_mk, G.divDeg_contractTailPushforward hv D]

/-- `(G.contractTailPicEquiv hv).symm` preserves total Picard degree. -/
@[simp, grind =] lemma picDeg_contractTailPicEquiv_symm {v₀ : G.Vertex} (hv : G.valence v₀ = 1)
    (y : (G.contractTail hv).Pic) :
    G.picDeg ((G.contractTailPicEquiv hv).symm y) = (G.contractTail hv).picDeg y :=
  Submodule.Quotient.induction_on _ y fun D' ↦ by
    rw [contractTailPicEquiv_symm_mk, picDeg_mk, picDeg_mk, G.divDeg_contractTailExtend hv D']

/-- Contracting a valence-one vertex `v₀` induces a $\mathbb{Z}$-linear isomorphism of degree-zero
chip-firing Jacobians $\mathrm{Pic}^0(G) \simeq_{\mathbb{Z}} \mathrm{Pic}^0(G / v_0)$. -/
noncomputable def contractTailPicZeroEquiv {v₀ : G.Vertex} (hv : G.valence v₀ = 1) :
    G.picZeroSubmodule ≃ₗ[ℤ] (G.contractTail hv).picZeroSubmodule where
  toFun x := ⟨G.contractTailPicEquiv hv x.1, ((G.contractTail hv).mem_picZeroSubmodule_iff).mpr
    ((G.picDeg_contractTailPicEquiv hv x.1).trans (G.picDeg_coe_picZeroSubmodule x))⟩
  map_add' x y := Subtype.ext (map_add (G.contractTailPicEquiv hv) x.1 y.1)
  map_smul' n x := Subtype.ext (map_smul (G.contractTailPicEquiv hv) n x.1)
  invFun y := ⟨(G.contractTailPicEquiv hv).symm y.1, G.mem_picZeroSubmodule_iff.mpr
    ((G.picDeg_contractTailPicEquiv_symm hv y.1).trans
      ((G.contractTail hv).picDeg_coe_picZeroSubmodule y))⟩
  left_inv x := Subtype.ext ((G.contractTailPicEquiv hv).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((G.contractTailPicEquiv hv).apply_symm_apply y.1)

/-- Coercion of `G.contractTailPicZeroEquiv hv x` to `(G.contractTail hv).Pic`. -/
@[simp, grind =] lemma coe_contractTailPicZeroEquiv {v₀ : G.Vertex} (hv : G.valence v₀ = 1)
    (x : G.picZeroSubmodule) :
    ((G.contractTailPicZeroEquiv hv x : (G.contractTail hv).picZeroSubmodule) :
      (G.contractTail hv).Pic) = G.contractTailPicEquiv hv x.1 := rfl

/-- Coercion of `(G.contractTailPicZeroEquiv hv).symm y` to `G.Pic`. -/
@[simp, grind =] lemma coe_contractTailPicZeroEquiv_symm {v₀ : G.Vertex} (hv : G.valence v₀ = 1)
    (y : (G.contractTail hv).picZeroSubmodule) :
    (((G.contractTailPicZeroEquiv hv).symm y : G.picZeroSubmodule) : G.Pic) =
      (G.contractTailPicEquiv hv).symm y.1 := rfl

/-- Tail-contraction pushforward preserves and reflects effective linear-system nonemptiness. -/
theorem hasEffectiveLinearlyEquiv_contractTailPushforward_iff {v₀ : G.Vertex}
    (hv : G.valence v₀ = 1) (D : G.Vertex → ℤ) :
    (G.contractTail hv).HasEffectiveLinearlyEquiv (G.contractTailPushforward hv D) ↔
      G.HasEffectiveLinearlyEquiv D := by
  refine ⟨fun ⟨E', hE', f', hf'⟩ ↦ ?_, fun ⟨E, hE, f, hf⟩ ↦ ?_⟩
  · refine ⟨G.contractTailExtend hv E', G.contractTailExtend_nonneg hv hE', ?_⟩
    have hlin₁ : G.LinearlyEquiv D (G.contractTailExtend hv (G.contractTailPushforward hv D)) :=
      LinearlyEquiv.symm ⟨Pi.single v₀ (D v₀), G.sub_contractTailExtend_pushforward_eq_prinDiv hv D⟩
    exact hlin₁.trans ⟨fun w ↦ if hw : w = v₀ then f' ⟨G.attachment hv, attachment_ne hv⟩
      else f' ⟨w, hw⟩, by rw [← map_sub, hf', (G.prinDiv_extend_eq_contractTailExtend hv f').symm]⟩
  · refine ⟨G.contractTailPushforward hv E, G.contractTailPushforward_nonneg hv hE,
      fun u ↦ f u.1, ?_⟩
    rw [← map_sub, hf, G.contractTailPushforward_prinDiv hv f]

/-- **Tail-contraction rank invariance:** contracting any valence-one vertex `v₀` preserves the
Baker–Norine rank of every divisor unconditionally. -/
@[simp, grind =] theorem bakerNorineRank_contractTailPushforward {v₀ : G.Vertex}
    (hv : G.valence v₀ = 1) (D : G.Vertex → ℤ) :
    (G.contractTail hv).bakerNorineRank (G.contractTailPushforward hv D) =
      G.bakerNorineRank D := by
  by_cases heff : G.HasEffectiveLinearlyEquiv D
  · have heff' := (G.hasEffectiveLinearlyEquiv_contractTailPushforward_iff hv D).mpr heff
    have hnn := (G.bakerNorineRank_nonneg_iff D).mpr heff
    have hnn' := ((G.contractTail hv).bakerNorineRank_nonneg_iff _).mpr heff'
    refine le_antisymm ?_ ?_
    · rw [G.le_bakerNorineRank_iff D hnn']; intro F hF hdegF
      have hsub := ((G.contractTail hv).le_bakerNorineRank_iff _ hnn').mp le_rfl
        (G.contractTailPushforward hv F) (G.contractTailPushforward_nonneg hv hF)
        ((G.divDeg_contractTailPushforward hv F).trans hdegF)
      rw [← map_sub] at hsub
      exact (G.hasEffectiveLinearlyEquiv_contractTailPushforward_iff hv (D - F)).mp hsub
    · rw [(G.contractTail hv).le_bakerNorineRank_iff _ hnn]; intro F' hF' hdegF'
      have hsub := (G.le_bakerNorineRank_iff D hnn).mp le_rfl (G.contractTailExtend hv F')
        (G.contractTailExtend_nonneg hv hF') ((G.divDeg_contractTailExtend hv F').trans hdegF')
      have hpush := (G.hasEffectiveLinearlyEquiv_contractTailPushforward_iff hv _).mpr hsub
      rwa [map_sub, G.contractTailPushforward_extend hv F'] at hpush
  · rw [((G.contractTail hv).bakerNorineRank_eq_neg_one_iff _).mpr
      (mt (G.hasEffectiveLinearlyEquiv_contractTailPushforward_iff hv D).mp heff),
      (G.bakerNorineRank_eq_neg_one_iff D).mpr heff]

/-- Zero-extension across a valence-one tail preserves Baker–Norine rank. -/
@[simp, grind =] theorem bakerNorineRank_contractTailExtend {v₀ : G.Vertex} (hv : G.valence v₀ = 1)
    (D' : (G.contractTail hv).Vertex → ℤ) :
    G.bakerNorineRank (G.contractTailExtend hv D') = (G.contractTail hv).bakerNorineRank D' := by
  rw [← G.bakerNorineRank_contractTailPushforward hv (G.contractTailExtend hv D'),
    G.contractTailPushforward_extend hv D']

end TailContraction

/-! ### Tree dual graphs ($b_1(G) = 0$) and smoothing onto trees -/

section TreeQuotients
variable {ι : Type v} (G : DualGraph.{u, v} ι)

private lemma exists_valence_eq_one_of_firstBetti_eq_zero (hB : G.firstBetti = 0)
    (hcard : 2 ≤ Fintype.card G.Vertex) : ∃ v₀ : G.Vertex, G.valence v₀ = 1 := by
  have hval_pos : ∀ v : G.Vertex, 1 ≤ G.valence v := fun v ↦ by
    by_contra hlt
    have hv0 : G.valence v = 0 := by omega
    have hall := G.eq_of_forall_endpoint_zero_eq_iff fun e ↦
      iff_of_false (G.valence_eq_zero_iff.mp hv0 e 0) (G.valence_eq_zero_iff.mp hv0 e 1)
    have hle1 : Fintype.card G.Vertex ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun a b ↦ (hall a).trans (hall b).symm
    omega
  by_contra! hno1
  have hsum : 2 * Fintype.card G.Vertex ≤ ∑ v : G.Vertex, G.valence v := by
    simpa [mul_comm 2] using sum_le_sum fun v (_ : v ∈ univ) ↦
      (by have := hval_pos v; have := hno1 v; omega : 2 ≤ G.valence v)
  have := G.sum_valence; have := G.firstBetti_add_card_vertex; omega

private lemma mem_prinSubmodule_of_card_of_firstBetti_eq_zero :
    ∀ (n : ℕ) (H : DualGraph.{u, v} ι), Fintype.card H.Vertex = n → H.firstBetti = 0 →
      ∀ D : H.Vertex → ℤ, divDeg D = 0 → D ∈ H.prinSubmodule
  | 0, _, hn, _, _, _ => False.elim (Nat.ne_of_gt Fintype.card_pos hn)
  | 1, H, hn, _, D, hdeg => by
      have hsub : Subsingleton H.Vertex := Fintype.card_le_one_iff_subsingleton.mp hn.le
      have hD0 : D = 0 := funext fun v ↦ by
        rw [divDeg_def, Fintype.sum_subsingleton D v] at hdeg; exact hdeg
      exact hD0 ▸ H.prinSubmodule.zero_mem
  | n + 2, H, hn, hB, D, hdeg => by
      obtain ⟨v₀, hv⟩ := exists_valence_eq_one_of_firstBetti_eq_zero H hB (by omega)
      have hcard' : Fintype.card (H.contractTail hv).Vertex = n + 1 := by
        have := card_vertex_contractTail hv; omega
      have hpush_mem := mem_prinSubmodule_of_card_of_firstBetti_eq_zero (n + 1) (H.contractTail hv)
        hcard' ((firstBetti_contractTail hv).trans hB) (H.contractTailPushforward hv D)
        ((H.divDeg_contractTailPushforward hv D).trans hdeg)
      have hdiff_mem :
          D - H.contractTailExtend hv (H.contractTailPushforward hv D) ∈ H.prinSubmodule := by
        rw [H.sub_contractTailExtend_pushforward_eq_prinDiv hv D]
        exact H.prinDiv_mem_prinSubmodule _
      simpa using H.prinSubmodule.add_mem hdiff_mem
        (H.prinSubmodule_le_comap_contractTailExtend hv hpush_mem)

/-- On a tree dual graph (`G.firstBetti = 0`), a divisor is principal iff it has degree `0`. -/
theorem mem_prinSubmodule_iff_divDeg_eq_zero_of_firstBetti_eq_zero (hB : G.firstBetti = 0)
    {D : G.Vertex → ℤ} : D ∈ G.prinSubmodule ↔ divDeg D = 0 :=
  ⟨G.divDeg_eq_zero_of_mem_prinSubmodule,
    mem_prinSubmodule_of_card_of_firstBetti_eq_zero (Fintype.card G.Vertex) G rfl hB D⟩

/-- On a tree dual graph (`G.firstBetti = 0`), the degree-zero chip-firing Jacobian is trivial. -/
theorem picZeroSubmodule_eq_bot_of_firstBetti_eq_zero (hB : G.firstBetti = 0) :
    G.picZeroSubmodule = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x
  refine Submodule.Quotient.induction_on _ x fun D hx ↦ ?_
  rw [Submodule.Quotient.mk_eq_zero,
    G.mem_prinSubmodule_iff_divDeg_eq_zero_of_firstBetti_eq_zero hB]
  exact (G.mk_mem_picZeroSubmodule_iff D).mp hx

/-- On a tree dual graph (`G.firstBetti = 0`), total degree `G.picDeg` is a $\mathbb{Z}$-linear
isomorphism $\mathrm{Pic}(G) \simeq_{\mathbb{Z}} \mathbb{Z}$. -/
noncomputable def picDegLinearEquivOfFirstBettiEqZero (hB : G.firstBetti = 0) : G.Pic ≃ₗ[ℤ] ℤ where
  toFun := G.picDeg
  map_add' := map_add G.picDeg
  map_smul' := map_smul G.picDeg
  invFun n := Submodule.Quotient.mk (Pi.single (Classical.choice G.vertexNonempty) n)
  left_inv x := Submodule.Quotient.induction_on _ x fun D ↦ by
    rw [picDeg_mk, Submodule.Quotient.eq,
      G.mem_prinSubmodule_iff_divDeg_eq_zero_of_firstBetti_eq_zero hB, divDeg_sub, divDeg_single,
      sub_self]
  right_inv n := by rw [picDeg_mk, divDeg_single]

/-- Forward map of `G.picDegLinearEquivOfFirstBettiEqZero hB` equals `G.picDeg`. -/
@[simp, grind =] lemma picDegLinearEquivOfFirstBettiEqZero_apply (hB : G.firstBetti = 0)
    (x : G.Pic) : G.picDegLinearEquivOfFirstBettiEqZero hB x = G.picDeg x := rfl

/-- Applying `G.picDeg` to the inverse of `G.picDegLinearEquivOfFirstBettiEqZero hB` recovers
`n`. -/
@[simp, grind =] lemma picDeg_picDegLinearEquivOfFirstBettiEqZero_symm (hB : G.firstBetti = 0)
    (n : ℤ) : G.picDeg ((G.picDegLinearEquivOfFirstBettiEqZero hB).symm n) = n :=
  (G.picDegLinearEquivOfFirstBettiEqZero hB).apply_symm_apply n

/-- On a tree dual graph (`G.firstBetti = 0`), every divisor has Baker–Norine rank
`max (divDeg D) (-1)`. -/
theorem bakerNorineRank_eq_max_divDeg_of_firstBetti_eq_zero (hB : G.firstBetti = 0)
    (D : G.Vertex → ℤ) : G.bakerNorineRank D = max (divDeg D) (-1) := by
  have hle := G.bakerNorineRank_le_max_divDeg D
  have hge := G.neg_one_le_bakerNorineRank D
  by_cases hdeg : 0 ≤ divDeg D
  · have hge_deg : divDeg D ≤ G.bakerNorineRank D := by
      rw [G.le_bakerNorineRank_iff D hdeg]; intro E _ hdegE
      refine ⟨0, le_rfl, (G.sub_mem_prinSubmodule_iff (D₁ := D - E) (D₂ := 0)).mp ?_⟩
      rw [G.mem_prinSubmodule_iff_divDeg_eq_zero_of_firstBetti_eq_zero hB, zero_sub, divDeg_neg,
        divDeg_sub, hdegE, sub_self, neg_zero]
    omega
  · omega

/-- Full smoothing of all edges (`S = Finset.univ`) produces a single-vertex tree (`b₁ = 0`). -/
@[simp] theorem firstBetti_smoothing_univ : (G.smoothing Finset.univ).firstBetti = 0 := by
  have h1 := (G.smoothing univ).firstBetti_add_card_vertex
  have h2 := G.card_vertex_smoothing_univ
  have h3 := G.card_edge_smoothing univ; rw [card_univ] at h3; omega

/-- Whenever `G.smoothing S` is a tree (`(G.smoothing S).firstBetti = 0`), smoothing pushforward
carries every principal divisor on `G` to a principal divisor on `G.smoothing S`. -/
theorem smoothingPushforward_mem_prinSubmodule_of_firstBetti_eq_zero {S : Finset G.Edge}
    (hS : (G.smoothing S).firstBetti = 0) {d : G.Vertex → ℤ} (hd : d ∈ G.prinSubmodule) :
    G.smoothingPushforward S d ∈ (G.smoothing S).prinSubmodule := by
  rw [(G.smoothing S).mem_prinSubmodule_iff_divDeg_eq_zero_of_firstBetti_eq_zero hS,
    G.divDeg_smoothingPushforward S d]
  exact G.divDeg_eq_zero_of_mem_prinSubmodule hd

/-- When `G.smoothing S` is a tree, `G.prinSubmodule` lies in the comap of
`(G.smoothing S).prinSubmodule`. -/
lemma prinSubmodule_le_comap_smoothingPushforward_of_firstBetti_eq_zero
    {S : Finset G.Edge} (hS : (G.smoothing S).firstBetti = 0) :
    G.prinSubmodule ≤ (G.smoothing S).prinSubmodule.comap (G.smoothingPushforward S) :=
  fun _ hd ↦ G.smoothingPushforward_mem_prinSubmodule_of_firstBetti_eq_zero hS hd

/-- Whenever `G.smoothing S` is a tree (`(G.smoothing S).firstBetti = 0`), smoothing pushforward
descends to a surjective $\mathbb{Z}$-linear homomorphism $\mathrm{Pic}(G) \to
\mathrm{Pic}(G / S)$. -/
noncomputable def smoothingPicMapOfFirstBettiEqZero {S : Finset G.Edge}
    (hS : (G.smoothing S).firstBetti = 0) : G.Pic →ₗ[ℤ] (G.smoothing S).Pic :=
  Submodule.mapQ G.prinSubmodule (G.smoothing S).prinSubmodule (G.smoothingPushforward S)
    (G.prinSubmodule_le_comap_smoothingPushforward_of_firstBetti_eq_zero hS)

/-- Action of `G.smoothingPicMapOfFirstBettiEqZero hS` on a divisor class
`Submodule.Quotient.mk D`. -/
@[simp, grind =] lemma smoothingPicMapOfFirstBettiEqZero_mk {S : Finset G.Edge}
    (hS : (G.smoothing S).firstBetti = 0) (D : G.Vertex → ℤ) :
    G.smoothingPicMapOfFirstBettiEqZero hS (Submodule.Quotient.mk D) =
      Submodule.Quotient.mk (G.smoothingPushforward S D) := rfl

/-- When `G.smoothing S` is a tree, `smoothingPicMapOfFirstBettiEqZero` is surjective. -/
theorem smoothingPicMapOfFirstBettiEqZero_surjective {S : Finset G.Edge}
    (hS : (G.smoothing S).firstBetti = 0) :
    Function.Surjective (G.smoothingPicMapOfFirstBettiEqZero hS) := fun y ↦
  Submodule.Quotient.induction_on _ y fun E ↦
    let ⟨D, hD⟩ := G.smoothingPushforward_surjective S E
    ⟨Submodule.Quotient.mk D, congrArg Submodule.Quotient.mk hD⟩

/-- `G.smoothingPicMapOfFirstBettiEqZero hS` preserves total Picard degree. -/
@[simp, grind =] lemma picDeg_smoothingPicMapOfFirstBettiEqZero {S : Finset G.Edge}
    (hS : (G.smoothing S).firstBetti = 0) (x : G.Pic) :
    (G.smoothing S).picDeg (G.smoothingPicMapOfFirstBettiEqZero hS x) = G.picDeg x :=
  Submodule.Quotient.induction_on _ x fun D ↦ by
    rw [smoothingPicMapOfFirstBettiEqZero_mk, picDeg_mk, picDeg_mk,
      G.divDeg_smoothingPushforward S D]

/-- Whenever `G.smoothing S` is a tree, the Baker–Norine rank of `G.smoothingPushforward S D` on
`G.smoothing S` equals `max (divDeg D) (-1)`. -/
theorem bakerNorineRank_smoothingPushforward_of_firstBetti_eq_zero {S : Finset G.Edge}
    (hS : (G.smoothing S).firstBetti = 0) (D : G.Vertex → ℤ) :
    (G.smoothing S).bakerNorineRank (G.smoothingPushforward S D) = max (divDeg D) (-1) := by
  rw [(G.smoothing S).bakerNorineRank_eq_max_divDeg_of_firstBetti_eq_zero hS,
    G.divDeg_smoothingPushforward S D]

/-- Whenever `G.smoothing S` is a tree (`(G.smoothing S).firstBetti = 0`), smoothing pushforward
cannot decrease the Baker–Norine rank: $r_G(D) \le r_{G / S}((\pi_S)_* D)$. -/
theorem bakerNorineRank_le_smoothing_of_firstBetti_eq_zero {S : Finset G.Edge}
    (hS : (G.smoothing S).firstBetti = 0) (D : G.Vertex → ℤ) :
    G.bakerNorineRank D ≤ (G.smoothing S).bakerNorineRank (G.smoothingPushforward S D) := by
  rw [G.bakerNorineRank_smoothingPushforward_of_firstBetti_eq_zero hS D]
  exact G.bakerNorineRank_le_max_divDeg D

/-- Full smoothing (`S = Finset.univ`) maps `G.prinSubmodule` into
`(G.smoothing Finset.univ).prinSubmodule` unconditionally. -/
theorem smoothingPushforward_univ_mem_prinSubmodule {d : G.Vertex → ℤ} (hd : d ∈ G.prinSubmodule) :
    G.smoothingPushforward Finset.univ d ∈ (G.smoothing Finset.univ).prinSubmodule :=
  G.smoothingPushforward_mem_prinSubmodule_of_firstBetti_eq_zero G.firstBetti_smoothing_univ hd

/-- Unconditional Picard pushforward $\mathrm{Pic}(G) \to \mathrm{Pic}(G / E(G))$ under full
smoothing `S = Finset.univ`. -/
noncomputable def smoothingUnivPicMap : G.Pic →ₗ[ℤ] (G.smoothing Finset.univ).Pic :=
  G.smoothingPicMapOfFirstBettiEqZero G.firstBetti_smoothing_univ

/-- Action of `G.smoothingUnivPicMap` on a divisor class `Submodule.Quotient.mk D`. -/
@[simp, grind =] lemma smoothingUnivPicMap_mk (D : G.Vertex → ℤ) :
    G.smoothingUnivPicMap (Submodule.Quotient.mk D) =
      Submodule.Quotient.mk (G.smoothingPushforward Finset.univ D) := rfl

/-- Full smoothing Picard pushforward `smoothingUnivPicMap` is surjective. -/
theorem smoothingUnivPicMap_surjective : Function.Surjective G.smoothingUnivPicMap :=
  G.smoothingPicMapOfFirstBettiEqZero_surjective G.firstBetti_smoothing_univ

/-- Under full smoothing `S = Finset.univ`, the pushed-forward Baker–Norine rank equals
`max (divDeg D) (-1)`. -/
@[simp, grind =] theorem bakerNorineRank_smoothingPushforward_univ (D : G.Vertex → ℤ) :
    (G.smoothing Finset.univ).bakerNorineRank (G.smoothingPushforward Finset.univ D) =
      max (divDeg D) (-1) :=
  G.bakerNorineRank_smoothingPushforward_of_firstBetti_eq_zero G.firstBetti_smoothing_univ D

/-- Full smoothing `S = Finset.univ` bounds `G.bakerNorineRank D` from above unconditionally. -/
theorem bakerNorineRank_le_smoothing_univ (D : G.Vertex → ℤ) :
    G.bakerNorineRank D ≤
      (G.smoothing Finset.univ).bakerNorineRank (G.smoothingPushforward Finset.univ D) :=
  G.bakerNorineRank_le_smoothing_of_firstBetti_eq_zero G.firstBetti_smoothing_univ D

end TreeQuotients

/-! ### Concrete two-vertex tree witness -/

section SingleEdgeTreeWitness

/-- Concrete two-vertex, one-edge genus-zero tree dual graph on `Fin 2`. -/
abbrev singleEdgeTree : DualGraph.{0, 0} Empty where
  Vertex := Fin 2
  Edge := PUnit
  endpoint _ i := i
  genus _ := 0
  marking := Empty.elim
  connected v w := match v, w with
    | 0, 0 => .refl
    | 0, 1 => .single ⟨PUnit.unit, Or.inl ⟨rfl, rfl⟩⟩
    | 1, 0 => .single ⟨PUnit.unit, Or.inr ⟨rfl, rfl⟩⟩
    | 1, 1 => .refl

/-- `singleEdgeTree` has a nontrivial vertex type (`0 ≠ 1 : Fin 2`). -/
theorem nontrivial_vertex_singleEdgeTree : Nontrivial singleEdgeTree.Vertex :=
  ⟨⟨(0 : Fin 2), (1 : Fin 2), by decide⟩⟩

/-- Both vertices of `singleEdgeTree` are valence-one tails. -/
theorem valence_singleEdgeTree (v : singleEdgeTree.Vertex) : singleEdgeTree.valence v = 1 := by
  rw [valence_def]; revert v; decide

/-- `singleEdgeTree` is a tree (`firstBetti = 0`). -/
theorem firstBetti_singleEdgeTree : singleEdgeTree.firstBetti = 0 := by
  have h := singleEdgeTree.firstBetti_add_card_vertex
  change singleEdgeTree.firstBetti + Fintype.card (Fin 2) = Fintype.card PUnit + 1 at h
  simp at h; omega

/-- The degree-zero chip-firing Jacobian of `singleEdgeTree` is trivial. -/
theorem picZeroSubmodule_singleEdgeTree : singleEdgeTree.picZeroSubmodule = ⊥ :=
  singleEdgeTree.picZeroSubmodule_eq_bot_of_firstBetti_eq_zero firstBetti_singleEdgeTree

/-- Contracting the valence-one tail `0` of `singleEdgeTree` preserves Baker–Norine rank and yields
the tree rank `max (divDeg D) (-1)`. -/
theorem bakerNorineRank_contractTailPushforward_singleEdgeTree (D : singleEdgeTree.Vertex → ℤ) :
    (singleEdgeTree.contractTail (valence_singleEdgeTree 0)).bakerNorineRank
        (singleEdgeTree.contractTailPushforward (valence_singleEdgeTree 0) D) =
      max (divDeg D) (-1) := by
  rw [singleEdgeTree.bakerNorineRank_contractTailPushforward (valence_singleEdgeTree 0) D,
    singleEdgeTree.bakerNorineRank_eq_max_divDeg_of_firstBetti_eq_zero firstBetti_singleEdgeTree]

end SingleEdgeTreeWitness

end TauCeti.DualGraph
