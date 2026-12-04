module

public import PaperLib.AlgebraicGeometry.Enumerative.GromovWitten.VirtualDimension
public import PaperLib.AlgebraicGeometry.NodalCurveSpecialization.DualGraphSmoothing.Smoothing

import PaperLib.AlgebraicGeometry.NodalCurveSpecialization.DualGraphSmoothing.TailContraction
import Mathlib.Tactic.Abel

/-!
# External Clutching Jacobians and Rank Upper Bounds

Develops divisor pushforward and degree-zero projection on externally clutched dual graphs
`G₁.clutch G₂`, establishes the compact-type degree-zero Jacobian splitting
$\mathrm{Pic}^0(G_1 \vee G_2) \simeq_{\mathbb{Z}} \mathrm{Pic}^0(G_1) \times
\mathrm{Pic}^0(G_2)$, proves the Baker–Norine rank upper bound under external clutching, and
exhibits a strict rank-drop witness on a single vertex clutched to `cycle 3`.

## Main declarations

* `TauCeti.DualGraph.clutchDivisorSum`, `TauCeti.DualGraph.clutchDegZeroProj`,
  `TauCeti.DualGraph.halfEdgeLink_clutch_inl_inl`, `TauCeti.DualGraph.halfEdgeLink_clutch_inr_inr`,
  `TauCeti.DualGraph.halfEdgeLink_clutch_inl_inr`, `TauCeti.DualGraph.halfEdgeLink_clutch_inr_inl`,
  `TauCeti.DualGraph.prinDiv_clutch_comp_inl`, `TauCeti.DualGraph.prinDiv_clutch_comp_inr`,
  `TauCeti.DualGraph.map_clutchDegZeroProj_prinSubmodule`, `TauCeti.DualGraph.clutchPicZeroEquiv`,
  `TauCeti.DualGraph.bakerNorineRank_clutch_le`.
* `TauCeti.DualGraph.addMarking`,
  `TauCeti.DualGraph.nontrivial_vertex_clutch_singleVertex_cycle_three`,
  `TauCeti.DualGraph.bakerNorineRank_clutch_singleVertex_cycle_three_lt`.
-/

@[expose] public section

namespace TauCeti.DualGraph

open Finset
open PaperLib.DualGraph (singleVertex firstBetti_singleVertex)

universe u u₁ u₂ v w

/-! ### Clutching divisor extension and degree-zero projection -/

section ClutchingDefs
variable {ι : Type v} {κ : Type w}
  (G₁ : DualGraph.{u₁, v} (Option ι)) (G₂ : DualGraph.{u₂, w} (Option κ))

/-- Disjoint-union divisor extension $(D_1, D_2) \mapsto D_1 \oplus D_2$ (`Sum.elim`) onto the
externally clutched dual graph `G₁.clutch G₂`. -/
def clutchDivisorSum :
    (G₁.Vertex → ℤ) × (G₂.Vertex → ℤ) →ₗ[ℤ] ((G₁.clutch G₂).Vertex → ℤ) where
  toFun p := Sum.elim p.1 p.2
  map_add' _ _ := by ext (_ | _) <;> rfl
  map_smul' _ _ := by ext (_ | _) <;> rfl

/-- Definitional formula for `G₁.clutchDivisorSum G₂ p` as `Sum.elim p.1 p.2`. -/
lemma clutchDivisorSum_def (p : (G₁.Vertex → ℤ) × (G₂.Vertex → ℤ)) :
    G₁.clutchDivisorSum G₂ p = Sum.elim p.1 p.2 := rfl

/-- Evaluation of `G₁.clutchDivisorSum G₂ p` on a left vertex `.inl v`. -/
@[simp, grind =] lemma clutchDivisorSum_apply_inl (p : (G₁.Vertex → ℤ) × (G₂.Vertex → ℤ))
    (v : G₁.Vertex) : G₁.clutchDivisorSum G₂ p (.inl v) = p.1 v := rfl

/-- Evaluation of `G₁.clutchDivisorSum G₂ p` on a right vertex `.inr v`. -/
@[simp, grind =] lemma clutchDivisorSum_apply_inr (p : (G₁.Vertex → ℤ) × (G₂.Vertex → ℤ))
    (v : G₂.Vertex) : G₁.clutchDivisorSum G₂ p (.inr v) = p.2 v := rfl

/-- Clutching degree-zero projection $\Psi_{G_1, G_2}(D) = (D_1 - \deg(D_1)[p_1],
D_2 - \deg(D_2)[p_2])$ subtracting each half's total degree at its gluing vertex `marking none`. -/
def clutchDegZeroProj :
    ((G₁.clutch G₂).Vertex → ℤ) →ₗ[ℤ] (G₁.Vertex → ℤ) × (G₂.Vertex → ℤ) where
  toFun D :=
    (D ∘ Sum.inl - divDeg (D ∘ Sum.inl) • Pi.single (G₁.marking none) 1,
      D ∘ Sum.inr - divDeg (D ∘ Sum.inr) • Pi.single (G₂.marking none) 1)
  map_add' D E := by
    have hinl : (D + E) ∘ (Sum.inl : G₁.Vertex → G₁.Vertex ⊕ G₂.Vertex) =
        D ∘ Sum.inl + E ∘ Sum.inl := rfl
    have hinr : (D + E) ∘ (Sum.inr : G₂.Vertex → G₁.Vertex ⊕ G₂.Vertex) =
        D ∘ Sum.inr + E ∘ Sum.inr := rfl
    ext v <;> simp only [Prod.fst_add, Prod.snd_add, hinl, hinr, divDeg_add, add_smul,
      Pi.sub_apply, Pi.add_apply] <;> abel
  map_smul' n D := by
    have hinl : (n • D) ∘ (Sum.inl : G₁.Vertex → G₁.Vertex ⊕ G₂.Vertex) = n • (D ∘ Sum.inl) := rfl
    have hinr : (n • D) ∘ (Sum.inr : G₂.Vertex → G₁.Vertex ⊕ G₂.Vertex) = n • (D ∘ Sum.inr) := rfl
    ext v <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, hinl, hinr, divDeg_zsmul,
      ← smul_assoc, smul_eq_mul, smul_sub]

/-- Definitional formula for `G₁.clutchDegZeroProj G₂ D`. -/
lemma clutchDegZeroProj_def (D : (G₁.clutch G₂).Vertex → ℤ) :
    G₁.clutchDegZeroProj G₂ D =
      (D ∘ Sum.inl - divDeg (D ∘ Sum.inl) • Pi.single (G₁.marking none) 1,
        D ∘ Sum.inr - divDeg (D ∘ Sum.inr) • Pi.single (G₂.marking none) 1) := rfl

/-- First component of `G₁.clutchDegZeroProj G₂ D` on `G₁.Vertex`. -/
@[simp, grind =] lemma clutchDegZeroProj_fst (D : (G₁.clutch G₂).Vertex → ℤ) :
    (G₁.clutchDegZeroProj G₂ D).1 =
      D ∘ Sum.inl - divDeg (D ∘ Sum.inl) • Pi.single (G₁.marking none) 1 := rfl

/-- Second component of `G₁.clutchDegZeroProj G₂ D` on `G₂.Vertex`. -/
@[simp, grind =] lemma clutchDegZeroProj_snd (D : (G₁.clutch G₂).Vertex → ℤ) :
    (G₁.clutchDegZeroProj G₂ D).2 =
      D ∘ Sum.inr - divDeg (D ∘ Sum.inr) • Pi.single (G₂.marking none) 1 := rfl

/-- The first component of `G₁.clutchDegZeroProj G₂ D` has total degree `0`. -/
@[simp, grind =] lemma divDeg_clutchDegZeroProj_fst (D : (G₁.clutch G₂).Vertex → ℤ) :
    divDeg (G₁.clutchDegZeroProj G₂ D).1 = 0 := by
  rw [clutchDegZeroProj_fst, divDeg_sub, divDeg_zsmul, divDeg_single, mul_one, sub_self]

/-- The second component of `G₁.clutchDegZeroProj G₂ D` has total degree `0`. -/
@[simp, grind =] lemma divDeg_clutchDegZeroProj_snd (D : (G₁.clutch G₂).Vertex → ℤ) :
    divDeg (G₁.clutchDegZeroProj G₂ D).2 = 0 := by
  rw [clutchDegZeroProj_snd, divDeg_sub, divDeg_zsmul, divDeg_single, mul_one, sub_self]

end ClutchingDefs

/-! ### External clutching: Jacobian direct-product decomposition and rank upper bound -/

section ExternalClutching
variable {ι : Type v} {κ : Type w}
  (G₁ : DualGraph.{u₁, v} (Option ι)) (G₂ : DualGraph.{u₂, w} (Option κ))

/-- Total degree of `Sum.elim D₁ D₂` on `G₁.clutch G₂` equals `divDeg D₁ + divDeg D₂`. -/
@[simp, grind =] theorem divDeg_sumElim (D₁ : G₁.Vertex → ℤ) (D₂ : G₂.Vertex → ℤ) :
    divDeg (Sum.elim D₁ D₂ : (G₁.clutch G₂).Vertex → ℤ) = divDeg D₁ + divDeg D₂ := by
  rw [divDeg_def, divDeg_def, divDeg_def, Fintype.sum_sum_type]; rfl

/-- Total degree of `G₁.clutchDivisorSum G₂ p` equals `divDeg p.1 + divDeg p.2`. -/
@[simp, grind =] theorem divDeg_clutchDivisorSum (p : (G₁.Vertex → ℤ) × (G₂.Vertex → ℤ)) :
    divDeg (G₁.clutchDivisorSum G₂ p) = divDeg p.1 + divDeg p.2 := G₁.divDeg_sumElim G₂ p.1 p.2

/-- Total degree of a divisor `D` on `G₁.clutch G₂` splits as the sum of degrees on the two
halves. -/
lemma divDeg_clutch_eq_add (D : (G₁.clutch G₂).Vertex → ℤ) :
    divDeg D = divDeg (D ∘ Sum.inl) + divDeg (D ∘ Sum.inr) := by
  rw [divDeg_def, divDeg_def, divDeg_def, Fintype.sum_sum_type]; rfl

/-- Half-edge link multiplicities inside `G₁.Vertex` are unchanged by external clutching. -/
@[simp, grind =] theorem halfEdgeLink_clutch_inl_inl (u v : G₁.Vertex) :
    (G₁.clutch G₂).halfEdgeLink (.inl u) (.inl v) = G₁.halfEdgeLink u v := by
  rw [(G₁.clutch G₂).halfEdgeLink_def, G₁.halfEdgeLink_def, card_filter, card_filter,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sum_type]
  simp [Fin.sum_univ_two, -sum_boole]

/-- Half-edge link multiplicities inside `G₂.Vertex` are unchanged by external clutching. -/
@[simp, grind =] theorem halfEdgeLink_clutch_inr_inr (u v : G₂.Vertex) :
    (G₁.clutch G₂).halfEdgeLink (.inr u) (.inr v) = G₂.halfEdgeLink u v := by
  rw [(G₁.clutch G₂).halfEdgeLink_def, G₂.halfEdgeLink_def, card_filter, card_filter,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sum_type]
  simp [Fin.sum_univ_two, -sum_boole]

/-- Across the separating clutching node, the half-edge link multiplicity between `.inl u` and
`.inr v` is `1` at `(G₁.marking none, G₂.marking none)` and `0` elsewhere. -/
@[simp, grind =] theorem halfEdgeLink_clutch_inl_inr (u : G₁.Vertex) (v : G₂.Vertex) :
    (G₁.clutch G₂).halfEdgeLink (.inl u) (.inr v) =
      if u = G₁.marking none ∧ v = G₂.marking none then 1 else 0 := by
  rw [(G₁.clutch G₂).halfEdgeLink_def, card_filter, Fintype.sum_prod_type, Fintype.sum_option,
    Fintype.sum_sum_type]
  simp [Fin.sum_univ_two, eq_comm, -sum_boole]

/-- Symmetric cross-half link multiplicity from `.inr u` to `.inl v` on `G₁.clutch G₂`. -/
@[simp, grind =] theorem halfEdgeLink_clutch_inr_inl (u : G₂.Vertex) (v : G₁.Vertex) :
    (G₁.clutch G₂).halfEdgeLink (.inr u) (.inl v) =
      if u = G₂.marking none ∧ v = G₁.marking none then 1 else 0 := by
  rw [(G₁.clutch G₂).halfEdgeLink_comm, G₁.halfEdgeLink_clutch_inl_inr G₂ v u]; simp [and_comm]

/-- Pointwise formula for `(G₁.clutch G₂).prinDiv f` on the left half `Sum.inl v`. -/
@[simp, grind =] theorem prinDiv_clutch_inl (f : (G₁.clutch G₂).Vertex → ℤ) (v : G₁.Vertex) :
    (G₁.clutch G₂).prinDiv f (.inl v) = G₁.prinDiv (f ∘ Sum.inl) v +
      ((f (.inl (G₁.marking none)) - f (.inr (G₂.marking none))) •
        Pi.single (M := fun _ : G₁.Vertex ↦ ℤ) (G₁.marking none) 1) v := by
  rw [(G₁.clutch G₂).prinDiv_apply, Fintype.sum_sum_type, G₁.prinDiv_apply]
  have hinl : (∑ w : G₁.Vertex,
      ((G₁.clutch G₂).halfEdgeLink (.inl v) (.inl w) : ℤ) * (f (.inl v) - f (.inl w))) =
      ∑ w : G₁.Vertex, (G₁.halfEdgeLink v w : ℤ) * (f (.inl v) - f (.inl w)) :=
    sum_congr rfl fun w _ ↦ by rw [G₁.halfEdgeLink_clutch_inl_inl G₂ v w]
  have hinr : (∑ w : G₂.Vertex,
      ((G₁.clutch G₂).halfEdgeLink (.inl v) (.inr w) : ℤ) * (f (.inl v) - f (.inr w))) =
      ((f (.inl (G₁.marking none)) - f (.inr (G₂.marking none))) •
        Pi.single (M := fun _ : G₁.Vertex ↦ ℤ) (G₁.marking none) 1) v := by
    rw [sum_eq_single (G₂.marking none)
      (fun w _ hw ↦ by simp [G₁.halfEdgeLink_clutch_inl_inr G₂ v w, hw])
      (fun hm ↦ False.elim (hm (mem_univ _))),
      G₁.halfEdgeLink_clutch_inl_inr G₂ v (G₂.marking none)]
    by_cases hv : v = G₁.marking none <;> [subst hv; skip] <;> simp [*]
  rw [hinl, hinr]; rfl

/-- Pointwise formula for `(G₁.clutch G₂).prinDiv f` on the right half `Sum.inr v`. -/
@[simp, grind =] theorem prinDiv_clutch_inr (f : (G₁.clutch G₂).Vertex → ℤ) (v : G₂.Vertex) :
    (G₁.clutch G₂).prinDiv f (.inr v) = G₂.prinDiv (f ∘ Sum.inr) v +
      ((f (.inr (G₂.marking none)) - f (.inl (G₁.marking none))) •
        Pi.single (M := fun _ : G₂.Vertex ↦ ℤ) (G₂.marking none) 1) v := by
  rw [(G₁.clutch G₂).prinDiv_apply, Fintype.sum_sum_type, G₂.prinDiv_apply]
  have hinl : (∑ w : G₁.Vertex,
      ((G₁.clutch G₂).halfEdgeLink (.inr v) (.inl w) : ℤ) * (f (.inr v) - f (.inl w))) =
      ((f (.inr (G₂.marking none)) - f (.inl (G₁.marking none))) •
        Pi.single (M := fun _ : G₂.Vertex ↦ ℤ) (G₂.marking none) 1) v := by
    rw [sum_eq_single (G₁.marking none)
      (fun w _ hw ↦ by simp [G₁.halfEdgeLink_clutch_inr_inl G₂ v w, hw])
      (fun hm ↦ False.elim (hm (mem_univ _))),
      G₁.halfEdgeLink_clutch_inr_inl G₂ v (G₁.marking none)]
    by_cases hv : v = G₂.marking none <;> [subst hv; skip] <;> simp [*]
  have hinr : (∑ w : G₂.Vertex,
      ((G₁.clutch G₂).halfEdgeLink (.inr v) (.inr w) : ℤ) * (f (.inr v) - f (.inr w))) =
      ∑ w : G₂.Vertex, (G₂.halfEdgeLink v w : ℤ) * (f (.inr v) - f (.inr w)) :=
    sum_congr rfl fun w _ ↦ by rw [G₁.halfEdgeLink_clutch_inr_inr G₂ v w]
  rw [hinl, hinr, add_comm]; rfl

/-- Restriction of `(G₁.clutch G₂).prinDiv f` to `G₁.Vertex`. -/
theorem prinDiv_clutch_comp_inl (f : (G₁.clutch G₂).Vertex → ℤ) :
    (G₁.clutch G₂).prinDiv f ∘ Sum.inl = G₁.prinDiv (f ∘ Sum.inl) +
      (f (.inl (G₁.marking none)) - f (.inr (G₂.marking none))) •
        Pi.single (G₁.marking none) 1 := by
  ext v; exact prinDiv_clutch_inl G₁ G₂ f v

/-- Restriction of `(G₁.clutch G₂).prinDiv f` to `G₂.Vertex`. -/
theorem prinDiv_clutch_comp_inr (f : (G₁.clutch G₂).Vertex → ℤ) :
    (G₁.clutch G₂).prinDiv f ∘ Sum.inr = G₂.prinDiv (f ∘ Sum.inr) +
      (f (.inr (G₂.marking none)) - f (.inl (G₁.marking none))) •
        Pi.single (G₂.marking none) 1 := by
  ext v; exact prinDiv_clutch_inr G₁ G₂ f v

/-- `G₁.clutchDegZeroProj G₂` sends `(G₁.clutch G₂).prinDiv f` to the pair of restricted principal
divisors. -/
@[simp, grind =] theorem clutchDegZeroProj_prinDiv (f : (G₁.clutch G₂).Vertex → ℤ) :
    G₁.clutchDegZeroProj G₂ ((G₁.clutch G₂).prinDiv f) =
      (G₁.prinDiv (f ∘ Sum.inl), G₂.prinDiv (f ∘ Sum.inr)) := by
  have hdeg₁ : divDeg ((G₁.clutch G₂).prinDiv f ∘ Sum.inl) =
      f (.inl (G₁.marking none)) - f (.inr (G₂.marking none)) := by
    rw [prinDiv_clutch_comp_inl G₁ G₂ f, divDeg_add, G₁.divDeg_prinDiv, divDeg_zsmul, divDeg_single,
      zero_add, mul_one]
  have hdeg₂ : divDeg ((G₁.clutch G₂).prinDiv f ∘ Sum.inr) =
      f (.inr (G₂.marking none)) - f (.inl (G₁.marking none)) := by
    rw [prinDiv_clutch_comp_inr G₁ G₂ f, divDeg_add, G₂.divDeg_prinDiv, divDeg_zsmul, divDeg_single,
      zero_add, mul_one]
  exact Prod.ext
    (by rw [clutchDegZeroProj_fst, hdeg₁, prinDiv_clutch_comp_inl G₁ G₂ f, add_sub_cancel_right])
    (by rw [clutchDegZeroProj_snd, hdeg₂, prinDiv_clutch_comp_inr G₁ G₂ f, add_sub_cancel_right])

/-- Any pair of principal divisors `(G₁.prinDiv f₁, G₂.prinDiv f₂)` glues via constant shifting on
`G₂` to a principal divisor on `G₁.clutch G₂`. -/
theorem clutchDivisorSum_prinDiv (f₁ : G₁.Vertex → ℤ) (f₂ : G₂.Vertex → ℤ) :
    G₁.clutchDivisorSum G₂ (G₁.prinDiv f₁, G₂.prinDiv f₂) =
      (G₁.clutch G₂).prinDiv (Sum.elim f₁
        (f₂ + Function.const G₂.Vertex (f₁ (G₁.marking none) - f₂ (G₂.marking none)))) := by
  let c : ℤ := f₁ (G₁.marking none) - f₂ (G₂.marking none)
  let f : (G₁.clutch G₂).Vertex → ℤ := Sum.elim f₁ (f₂ + Function.const G₂.Vertex c)
  have hf_eq : f (.inl (G₁.marking none)) = f (.inr (G₂.marking none)) := by simp [f, c]
  have hprin₂ : G₂.prinDiv (f ∘ Sum.inr) = G₂.prinDiv f₂ := by
    change G₂.prinDiv (f₂ + Function.const G₂.Vertex c) = G₂.prinDiv f₂
    rw [map_add, G₂.prinDiv_const, add_zero]
  ext (v | v)
  · rw [clutchDivisorSum_apply_inl, prinDiv_clutch_inl G₁ G₂ f v, hf_eq, sub_self, zero_smul,
      Pi.zero_apply, add_zero]; rfl
  · rw [clutchDivisorSum_apply_inr, prinDiv_clutch_inr G₁ G₂ f v, hf_eq, sub_self, zero_smul,
      Pi.zero_apply, add_zero, hprin₂]

/-- `clutchDegZeroProj` maps `(G₁.clutch G₂).prinSubmodule` onto
`G₁.prinSubmodule.prod G₂.prinSubmodule`. -/
theorem map_clutchDegZeroProj_prinSubmodule :
    Submodule.map (G₁.clutchDegZeroProj G₂) (G₁.clutch G₂).prinSubmodule =
      G₁.prinSubmodule.prod G₂.prinSubmodule := by
  ext ⟨d₁, d₂⟩; simp only [Submodule.mem_map, Submodule.mem_prod, mem_prinSubmodule_iff]
  constructor
  · rintro ⟨_, ⟨f, rfl⟩, heq⟩
    rw [(G₁.clutch G₂).prinDivLinear_apply, clutchDegZeroProj_prinDiv G₁ G₂ f] at heq
    exact ⟨⟨f ∘ Sum.inl, congrArg Prod.fst heq⟩, ⟨f ∘ Sum.inr, congrArg Prod.snd heq⟩⟩
  · rintro ⟨⟨f₁, rfl⟩, ⟨f₂, rfl⟩⟩
    let c : ℤ := f₁ (G₁.marking none) - f₂ (G₂.marking none)
    let f : (G₁.clutch G₂).Vertex → ℤ := Sum.elim f₁ (f₂ + Function.const G₂.Vertex c)
    refine ⟨(G₁.clutch G₂).prinDiv f, ⟨f, rfl⟩, ?_⟩
    rw [clutchDegZeroProj_prinDiv G₁ G₂ f]
    have hprin₂ : G₂.prinDiv (f ∘ Sum.inr) = G₂.prinDiv f₂ := by
      change G₂.prinDiv (f₂ + Function.const G₂.Vertex c) = G₂.prinDiv f₂
      rw [map_add, G₂.prinDiv_const, add_zero]
    exact Prod.ext rfl hprin₂

private lemma sub_clutchDivisorSum_degZeroProj_eq_prinDiv_of_divDeg_eq_zero
    {D : (G₁.clutch G₂).Vertex → ℤ} (hdeg : divDeg D = 0) :
    D - G₁.clutchDivisorSum G₂ (G₁.clutchDegZeroProj G₂ D) =
      (G₁.clutch G₂).prinDiv (Sum.elim 0 (Function.const G₂.Vertex (-divDeg (D ∘ Sum.inl)))) := by
  have hsum := G₁.divDeg_clutch_eq_add G₂ D
  have hdeg₂ : divDeg (D ∘ Sum.inr) = -divDeg (D ∘ Sum.inl) := by omega
  let f : (G₁.clutch G₂).Vertex → ℤ :=
    Sum.elim 0 (Function.const G₂.Vertex (-divDeg (D ∘ Sum.inl)))
  ext (v | v)
  · rw [Pi.sub_apply, clutchDivisorSum_apply_inl, prinDiv_clutch_inl G₁ G₂ f v,
      show G₁.prinDiv (f ∘ Sum.inl) = 0 from map_zero G₁.prinDiv, clutchDegZeroProj_fst]; simp [f]
  · rw [Pi.sub_apply, clutchDivisorSum_apply_inr, prinDiv_clutch_inr G₁ G₂ f v,
      show G₂.prinDiv (f ∘ Sum.inr) = 0 from G₂.prinDiv_const _, clutchDegZeroProj_snd, hdeg₂]
    simp [f]

/-- Quotient descent of `clutchDegZeroProj` from `(G₁.clutch G₂).Pic` to
`G₁.picZeroSubmodule × G₂.picZeroSubmodule`. -/
def clutchPicToProdZero :
    (G₁.clutch G₂).Pic →ₗ[ℤ] G₁.picZeroSubmodule × G₂.picZeroSubmodule :=
  (G₁.clutch G₂).prinSubmodule.liftQ
    (LinearMap.prod
      (LinearMap.codRestrict G₁.picZeroSubmodule
        (G₁.prinSubmodule.mkQ.comp ((LinearMap.fst ℤ _ _).comp (G₁.clutchDegZeroProj G₂)))
        fun D ↦ G₁.mem_picZeroSubmodule_iff.mpr
          ((G₁.picDeg_mk _).trans (G₁.divDeg_clutchDegZeroProj_fst G₂ D)))
      (LinearMap.codRestrict G₂.picZeroSubmodule
        (G₂.prinSubmodule.mkQ.comp ((LinearMap.snd ℤ _ _).comp (G₁.clutchDegZeroProj G₂)))
        fun D ↦ G₂.mem_picZeroSubmodule_iff.mpr
          ((G₂.picDeg_mk _).trans (G₁.divDeg_clutchDegZeroProj_snd G₂ D))))
    fun d hd ↦ by
      obtain ⟨f, rfl⟩ := (G₁.clutch G₂).mem_prinSubmodule_iff.mp hd
      exact Prod.ext
        (Subtype.ext <| by
          change Submodule.Quotient.mk (G₁.clutchDegZeroProj G₂ ((G₁.clutch G₂).prinDiv f)).1 = 0
          rw [clutchDegZeroProj_prinDiv G₁ G₂ f, Submodule.Quotient.mk_eq_zero]
          exact G₁.prinDiv_mem_prinSubmodule _)
        (Subtype.ext <| by
          change Submodule.Quotient.mk (G₁.clutchDegZeroProj G₂ ((G₁.clutch G₂).prinDiv f)).2 = 0
          rw [clutchDegZeroProj_prinDiv G₁ G₂ f, Submodule.Quotient.mk_eq_zero]
          exact G₂.prinDiv_mem_prinSubmodule _)

/-- Direct-sum Picard extension `G₁.Pic × G₂.Pic →ₗ[ℤ] (G₁.clutch G₂).Pic`. -/
def clutchSumPicMap : G₁.Pic × G₂.Pic →ₗ[ℤ] (G₁.clutch G₂).Pic :=
  (G₁.prinSubmodule.liftQ
    ((G₁.clutch G₂).prinSubmodule.mkQ.comp ((G₁.clutchDivisorSum G₂).comp (LinearMap.inl ℤ _ _)))
    fun d₁ hd₁ ↦ by
      obtain ⟨f₁, rfl⟩ := G₁.mem_prinSubmodule_iff.mp hd₁
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.inl_apply,
        ← map_zero G₂.prinDiv, clutchDivisorSum_prinDiv G₁ G₂ f₁ 0,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact (G₁.clutch G₂).prinDiv_mem_prinSubmodule _).coprod
    (G₂.prinSubmodule.liftQ
      ((G₁.clutch G₂).prinSubmodule.mkQ.comp ((G₁.clutchDivisorSum G₂).comp (LinearMap.inr ℤ _ _)))
      fun d₂ hd₂ ↦ by
        obtain ⟨f₂, rfl⟩ := G₂.mem_prinSubmodule_iff.mp hd₂
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.inr_apply,
          ← map_zero G₁.prinDiv, clutchDivisorSum_prinDiv G₁ G₂ 0 f₂,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact (G₁.clutch G₂).prinDiv_mem_prinSubmodule _)

/-- Action of `G₁.clutchSumPicMap G₂` on a pair of divisor classes. -/
@[simp, grind =] lemma clutchSumPicMap_mk (E₁ : G₁.Vertex → ℤ) (E₂ : G₂.Vertex → ℤ) :
    G₁.clutchSumPicMap G₂ (Submodule.Quotient.mk E₁, Submodule.Quotient.mk E₂) =
      Submodule.Quotient.mk (G₁.clutchDivisorSum G₂ (E₁, E₂)) := by
  change Submodule.Quotient.mk (G₁.clutchDivisorSum G₂ (E₁, 0)) +
      Submodule.Quotient.mk (G₁.clutchDivisorSum G₂ (0, E₂)) = _
  rw [← Submodule.Quotient.mk_add, ← map_add]; simp

/-- **Compact-type clutching Jacobian decomposition:** external clutching along a separating node
splits the degree-zero chip-firing Jacobian as a canonical direct product
$\mathrm{Pic}^0(G_1 \vee G_2) \simeq_{\mathbb{Z}} \mathrm{Pic}^0(G_1) \times
\mathrm{Pic}^0(G_2)$. -/
noncomputable def clutchPicZeroEquiv :
    (G₁.clutch G₂).picZeroSubmodule ≃ₗ[ℤ] G₁.picZeroSubmodule × G₂.picZeroSubmodule where
  toFun x := G₁.clutchPicToProdZero G₂ x.1
  map_add' x y := map_add (G₁.clutchPicToProdZero G₂) x.1 y.1
  map_smul' n x := map_smul (G₁.clutchPicToProdZero G₂) n x.1
  invFun p := ⟨G₁.clutchSumPicMap G₂ (p.1.1, p.2.1), by
    rcases p with ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩; revert hx₁ hx₂
    refine Submodule.Quotient.induction_on _ x₁ fun E₁ ↦
      Submodule.Quotient.induction_on _ x₂ fun E₂ hE₁ hE₂ ↦ ?_
    rw [G₁.clutchSumPicMap_mk G₂ E₁ E₂, (G₁.clutch G₂).mk_mem_picZeroSubmodule_iff,
      G₁.divDeg_clutchDivisorSum G₂ (E₁, E₂), (G₁.mk_mem_picZeroSubmodule_iff E₁).mp hE₁,
      (G₂.mk_mem_picZeroSubmodule_iff E₂).mp hE₂, add_zero]⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩; refine Subtype.ext ?_; revert hx
    refine Submodule.Quotient.induction_on _ x fun D hD ↦ ?_
    have hdeg := ((G₁.clutch G₂).mk_mem_picZeroSubmodule_iff D).mp hD
    change G₁.clutchSumPicMap G₂
      (Submodule.Quotient.mk (G₁.clutchDegZeroProj G₂ D).1,
        Submodule.Quotient.mk (G₁.clutchDegZeroProj G₂ D).2) = Submodule.Quotient.mk D
    rw [G₁.clutchSumPicMap_mk G₂]
    exact ((G₁.clutch G₂).pic_mk_eq_mk_iff).mpr
      ⟨_, sub_clutchDivisorSum_degZeroProj_eq_prinDiv_of_divDeg_eq_zero G₁ G₂ hdeg⟩
  right_inv p := by
    rcases p with ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩; revert hx₁ hx₂
    refine Submodule.Quotient.induction_on _ x₁ fun E₁ ↦
      Submodule.Quotient.induction_on _ x₂ fun E₂ hE₁ hE₂ ↦ ?_
    change G₁.clutchPicToProdZero G₂
      (G₁.clutchSumPicMap G₂ (Submodule.Quotient.mk E₁, Submodule.Quotient.mk E₂)) =
      (⟨Submodule.Quotient.mk E₁, hE₁⟩, ⟨Submodule.Quotient.mk E₂, hE₂⟩)
    rw [G₁.clutchSumPicMap_mk G₂ E₁ E₂]
    have h₁ := (G₁.mk_mem_picZeroSubmodule_iff E₁).mp hE₁
    have h₂ := (G₂.mk_mem_picZeroSubmodule_iff E₂).mp hE₂
    have heq₁ : (G₁.clutchDegZeroProj G₂ (G₁.clutchDivisorSum G₂ (E₁, E₂))).1 = E₁ := by
      rw [clutchDegZeroProj_fst]
      change E₁ - divDeg E₁ • Pi.single (G₁.marking none) 1 = E₁; simp [h₁]
    have heq₂ : (G₁.clutchDegZeroProj G₂ (G₁.clutchDivisorSum G₂ (E₁, E₂))).2 = E₂ := by
      rw [clutchDegZeroProj_snd]
      change E₂ - divDeg E₂ • Pi.single (G₂.marking none) 1 = E₂; simp [h₂]
    exact Prod.ext (Subtype.ext (congrArg Submodule.Quotient.mk heq₁))
      (Subtype.ext (congrArg Submodule.Quotient.mk heq₂))

/-- Coercion of the first component of `G₁.clutchPicZeroEquiv G₂` on a divisor class. -/
@[simp, grind =] lemma clutchPicZeroEquiv_fst_coe (D : (G₁.clutch G₂).Vertex → ℤ)
    (hD : (Submodule.Quotient.mk D : (G₁.clutch G₂).Pic) ∈ (G₁.clutch G₂).picZeroSubmodule) :
    ((G₁.clutchPicZeroEquiv G₂ ⟨Submodule.Quotient.mk D, hD⟩).1 : G₁.Pic) =
      Submodule.Quotient.mk (G₁.clutchDegZeroProj G₂ D).1 := rfl

/-- Coercion of the second component of `G₁.clutchPicZeroEquiv G₂` on a divisor class. -/
@[simp, grind =] lemma clutchPicZeroEquiv_snd_coe (D : (G₁.clutch G₂).Vertex → ℤ)
    (hD : (Submodule.Quotient.mk D : (G₁.clutch G₂).Pic) ∈ (G₁.clutch G₂).picZeroSubmodule) :
    ((G₁.clutchPicZeroEquiv G₂ ⟨Submodule.Quotient.mk D, hD⟩).2 : G₂.Pic) =
      Submodule.Quotient.mk (G₁.clutchDegZeroProj G₂ D).2 := rfl

/-- Coercion of `(G₁.clutchPicZeroEquiv G₂).symm` on a pair of degree-zero divisor classes. -/
@[simp, grind =] lemma coe_clutchPicZeroEquiv_symm (E₁ : G₁.Vertex → ℤ) (E₂ : G₂.Vertex → ℤ)
    (h₁ : (Submodule.Quotient.mk E₁ : G₁.Pic) ∈ G₁.picZeroSubmodule)
    (h₂ : (Submodule.Quotient.mk E₂ : G₂.Pic) ∈ G₂.picZeroSubmodule) :
    (((G₁.clutchPicZeroEquiv G₂).symm (⟨Submodule.Quotient.mk E₁, h₁⟩,
      ⟨Submodule.Quotient.mk E₂, h₂⟩) : (G₁.clutch G₂).picZeroSubmodule) :
        (G₁.clutch G₂).Pic) =
      Submodule.Quotient.mk (G₁.clutchDivisorSum G₂ (E₁, E₂)) :=
  G₁.clutchSumPicMap_mk G₂ E₁ E₂

private lemma bakerNorineRank_clutch_le_left (D₁ : G₁.Vertex → ℤ) (D₂ : G₂.Vertex → ℤ) :
    (G₁.clutch G₂).bakerNorineRank (Sum.elim D₁ D₂) ≤
      G₁.bakerNorineRank (D₁ + divDeg D₂ • Pi.single (G₁.marking none) 1) := by
  by_cases hs : 0 ≤ (G₁.clutch G₂).bakerNorineRank (Sum.elim D₁ D₂)
  · rw [G₁.le_bakerNorineRank_iff _ hs]; intro E₁ hE₁ hdegE₁
    have hE_nn : (0 : (G₁.clutch G₂).Vertex → ℤ) ≤ Sum.elim E₁ (0 : G₂.Vertex → ℤ) :=
      Sum.rec (fun v ↦ hE₁ v) (fun _ ↦ le_rfl)
    have hE_deg : divDeg (Sum.elim E₁ (0 : G₂.Vertex → ℤ) : (G₁.clutch G₂).Vertex → ℤ) =
        (G₁.clutch G₂).bakerNorineRank (Sum.elim D₁ D₂) := by
      rw [G₁.divDeg_sumElim G₂, hdegE₁, divDeg_zero, add_zero]
    obtain ⟨F, hF, f, hf⟩ := ((G₁.clutch G₂).le_bakerNorineRank_iff _ hs).mp le_rfl
      (Sum.elim E₁ (0 : G₂.Vertex → ℤ)) hE_nn hE_deg
    let F₁ : G₁.Vertex → ℤ := F ∘ Sum.inl
    let F₂ : G₂.Vertex → ℤ := F ∘ Sum.inr
    have heq₁ : F₁ - (D₁ - E₁) = G₁.prinDiv (f ∘ Sum.inl) +
        (f (.inl (G₁.marking none)) - f (.inr (G₂.marking none))) •
          Pi.single (G₁.marking none) 1 := by
      ext v; have hv := congr_fun hf (.inl v); rwa [prinDiv_clutch_inl G₁ G₂ f v] at hv
    have heq₂ : F₂ - D₂ = G₂.prinDiv (f ∘ Sum.inr) +
        (f (.inr (G₂.marking none)) - f (.inl (G₁.marking none))) •
          Pi.single (G₂.marking none) 1 := by
      ext v; have hv := congr_fun hf (.inr v)
      rw [prinDiv_clutch_inr G₁ G₂ f v] at hv; change F (.inr v) - (D₂ v - 0) = _ at hv
      rwa [sub_zero] at hv
    have hdeg₂ : divDeg F₂ - divDeg D₂ =
        f (.inr (G₂.marking none)) - f (.inl (G₁.marking none)) := by
      have h := congrArg divDeg heq₂
      rwa [divDeg_sub, divDeg_add, G₂.divDeg_prinDiv, divDeg_zsmul, divDeg_single, zero_add,
        mul_one] at h
    have hm_nn : 0 ≤ divDeg F₂ := divDeg_nonneg_of_nonneg fun v ↦ hF (.inr v)
    have hsingle_nn : (0 : G₁.Vertex → ℤ) ≤ divDeg F₂ • Pi.single (G₁.marking none) 1 := fun v ↦ by
      by_cases hv : v = G₁.marking none
      · subst hv; simpa using hm_nn
      · simp [hv]
    refine ⟨F₁ + divDeg F₂ • Pi.single (G₁.marking none) 1,
      fun v ↦ add_nonneg (hF (.inl v)) (hsingle_nn v), f ∘ Sum.inl, ?_⟩
    rw [show f (.inl (G₁.marking none)) - f (.inr (G₂.marking none)) = divDeg D₂ - divDeg F₂
      by omega, sub_smul] at heq₁
    ext v; have hv := congr_fun heq₁ v; simp only [Pi.add_apply, Pi.sub_apply] at hv ⊢; linarith
  · have hge := (G₁.clutch G₂).neg_one_le_bakerNorineRank (Sum.elim D₁ D₂)
    rw [show (G₁.clutch G₂).bakerNorineRank (Sum.elim D₁ D₂) = -1 by omega]
    exact G₁.neg_one_le_bakerNorineRank _

private lemma bakerNorineRank_clutch_swap (D₁ : G₁.Vertex → ℤ) (D₂ : G₂.Vertex → ℤ) :
    (G₁.clutch G₂).bakerNorineRank (Sum.elim D₁ D₂) ≤
      G₂.bakerNorineRank (D₂ + divDeg D₁ • Pi.single (G₂.marking none) 1) := by
  have hlink (u v : G₂.Vertex ⊕ G₁.Vertex) :
      (G₂.clutch G₁).halfEdgeLink u v = (G₁.clutch G₂).halfEdgeLink u.swap v.swap := by
    rcases u with u | u <;> rcases v with v | v <;> simp only [Sum.swap_inl, Sum.swap_inr]
    · rw [G₂.halfEdgeLink_clutch_inl_inl G₁, G₁.halfEdgeLink_clutch_inr_inr G₂]
    · rw [G₂.halfEdgeLink_clutch_inl_inr G₁, G₁.halfEdgeLink_clutch_inr_inl G₂]
    · rw [G₂.halfEdgeLink_clutch_inr_inl G₁, G₁.halfEdgeLink_clutch_inl_inr G₂]
    · rw [G₂.halfEdgeLink_clutch_inr_inr G₁, G₁.halfEdgeLink_clutch_inl_inl G₂]
  have hprin (f : (G₁.clutch G₂).Vertex → ℤ) (u : (G₂.clutch G₁).Vertex) :
      (G₂.clutch G₁).prinDiv (f ∘ Sum.swap) u = (G₁.clutch G₂).prinDiv f u.swap := by
    rw [(G₂.clutch G₁).prinDiv_apply, (G₁.clutch G₂).prinDiv_apply,
      ← (Equiv.sumComm G₂.Vertex G₁.Vertex).sum_comp]
    exact sum_congr rfl fun w _ ↦ by rw [hlink u w]; rfl
  have heff (E : (G₁.clutch G₂).Vertex → ℤ) :
      (G₁.clutch G₂).HasEffectiveLinearlyEquiv E →
        (G₂.clutch G₁).HasEffectiveLinearlyEquiv (E ∘ Sum.swap) := by
    rintro ⟨F, hF, f, hf⟩
    exact ⟨F ∘ Sum.swap, fun u ↦ hF u.swap, f ∘ Sum.swap,
      funext fun u ↦ (congr_fun hf u.swap).trans (hprin f u).symm⟩
  by_cases hs : 0 ≤ (G₁.clutch G₂).bakerNorineRank (Sum.elim D₁ D₂)
  · refine le_trans ?_ (bakerNorineRank_clutch_le_left G₂ G₁ D₂ D₁)
    rw [(G₂.clutch G₁).le_bakerNorineRank_iff _ hs]; intro E hE hdegE
    have hdeg_swap : divDeg (E ∘ Sum.swap) = divDeg E := by
      rw [divDeg_def, divDeg_def, ← (Equiv.sumComm G₁.Vertex G₂.Vertex).sum_comp]; rfl
    have hsub := ((G₁.clutch G₂).le_bakerNorineRank_iff _ hs).mp le_rfl (E ∘ Sum.swap)
      (fun x ↦ hE x.swap) (hdeg_swap.trans hdegE)
    have hswap_eq : (Sum.elim D₁ D₂ - E ∘ Sum.swap) ∘ Sum.swap = Sum.elim D₂ D₁ - E := by
      ext (_ | _) <;> rfl
    exact hswap_eq ▸ heff _ hsub
  · have hge := (G₁.clutch G₂).neg_one_le_bakerNorineRank (Sum.elim D₁ D₂)
    rw [show (G₁.clutch G₂).bakerNorineRank (Sum.elim D₁ D₂) = -1 by omega]
    exact G₂.neg_one_le_bakerNorineRank _

/-- **Baker–Norine rank upper bound under external clutching:** on `G₁.clutch G₂`, the rank of
`Sum.elim D₁ D₂` is bounded above by the minimum of the ranks of
`D₁ + divDeg D₂ • Pi.single (G₁.marking none) 1` on `G₁` and
`D₂ + divDeg D₁ • Pi.single (G₂.marking none) 1` on `G₂`. -/
theorem bakerNorineRank_clutch_le (D₁ : G₁.Vertex → ℤ) (D₂ : G₂.Vertex → ℤ) :
    (G₁.clutch G₂).bakerNorineRank (Sum.elim D₁ D₂) ≤
      min (G₁.bakerNorineRank (D₁ + divDeg D₂ • Pi.single (G₁.marking none) 1))
        (G₂.bakerNorineRank (D₂ + divDeg D₁ • Pi.single (G₂.marking none) 1)) :=
  le_min (bakerNorineRank_clutch_le_left G₁ G₂ D₁ D₂)
    (bakerNorineRank_clutch_swap G₁ G₂ D₁ D₂)

end ExternalClutching

/-! ### Pointed graph constructors and strict clutching rank witness -/

section ClutchingWitnesses

/-- Equip a dual graph `G` with an additional gluing marking `none : Option ι` placed at `p`. -/
abbrev addMarking {ι : Type v} (G : DualGraph.{u, v} ι) (p : G.Vertex) :
    DualGraph.{u, v} (Option ι) where
  Vertex := G.Vertex
  Edge := G.Edge
  endpoint := G.endpoint
  genus := G.genus
  marking o := o.elim p G.marking
  connected := G.connected

/-- The newly added gluing marking `none` of `G.addMarking p` lies at `p`. -/
lemma marking_addMarking_none {ι : Type v} (G : DualGraph.{u, v} ι) (p : G.Vertex) :
    (G.addMarking p).marking none = p := rfl

/-- Existing markings `some i` of `G.addMarking p` agree with `G.marking i`. -/
lemma marking_addMarking_some {ι : Type v} (G : DualGraph.{u, v} ι) (p : G.Vertex) (i : ι) :
    (G.addMarking p).marking (some i) = G.marking i := rfl

/-- Adding a gluing marking leaves half-edge link multiplicities unchanged. -/
lemma halfEdgeLink_addMarking {ι : Type v} (G : DualGraph.{u, v} ι) (p u v : G.Vertex) :
    (G.addMarking p).halfEdgeLink u v = G.halfEdgeLink u v := rfl

/-- Adding a gluing marking leaves principal divisors unchanged. -/
lemma prinDiv_addMarking {ι : Type v} (G : DualGraph.{u, v} ι) (p : G.Vertex)
    (f : G.Vertex → ℤ) : (G.addMarking p).prinDiv f = G.prinDiv f := by
  ext v; rw [(G.addMarking p).prinDiv_apply, G.prinDiv_apply]; rfl

/-- Adding a gluing marking leaves Baker–Norine ranks unchanged. -/
lemma bakerNorineRank_addMarking {ι : Type v} (G : DualGraph.{u, v} ι) (p : G.Vertex)
    (D : G.Vertex → ℤ) : (G.addMarking p).bakerNorineRank D = G.bakerNorineRank D := by
  have hset : (G.addMarking p).bakerNorineRankSet D = G.bakerNorineRankSet D := by
    ext r; simp only [mem_bakerNorineRankSet_iff, hasEffectiveLinearlyEquiv_iff, linearlyEquiv_iff]
    rfl
  rw [bakerNorineRank_def, bakerNorineRank_def, hset]

/-- Nontriviality of the vertex type of `singleVertex (ι := Option Empty) 0` clutched to
`cycle 3`. -/
theorem nontrivial_vertex_clutch_singleVertex_cycle_three :
    Nontrivial
      ((singleVertex (ι := Option Empty) 0).clutch
        ((cycle 3).addMarking (0 : ZMod 3))).Vertex :=
  ⟨⟨.inl ((singleVertex (ι := Option Empty) 0).marking none), .inr 0, by simp⟩⟩

/-- Gluing `G₁ = singleVertex (ι := Option Empty) 0` with `D₁ = Pi.single (G₁.marking none) 1` to
`G₂ = (cycle 3).addMarking 0` with `D₂ = 0` yields Baker–Norine rank `0` on `G₁.clutch G₂`,
strictly smaller than `G₁.bakerNorineRank (D₁ + divDeg D₂ • [p₁]) = 1`. -/
theorem bakerNorineRank_clutch_singleVertex_cycle_three_lt :
    let G₁ := singleVertex (ι := Option Empty) 0
    let G₂ := (cycle 3).addMarking (0 : ZMod 3)
    let D₁ : G₁.Vertex → ℤ := Pi.single (G₁.marking none) 1
    let D₂ : G₂.Vertex → ℤ := 0
    (G₁.clutch G₂).bakerNorineRank (Sum.elim D₁ D₂) = 0 ∧
      G₁.bakerNorineRank (D₁ + divDeg D₂ • Pi.single (G₁.marking none) 1) = 1 ∧
      (G₁.clutch G₂).bakerNorineRank (Sum.elim D₁ D₂) <
        G₁.bakerNorineRank (D₁ + divDeg D₂ • Pi.single (G₁.marking none) 1) := by
  intro G₁ G₂ D₁ D₂
  have hnn : 0 ≤ (G₁.clutch G₂).bakerNorineRank (Sum.elim D₁ D₂) :=
    ((G₁.clutch G₂).bakerNorineRank_nonneg_iff _).mpr <| .of_nonneg _ <| Sum.rec
      (fun v ↦ by simp only [Pi.zero_apply, Sum.elim_inl, D₁, Pi.single_apply]; split_ifs <;> omega)
      (fun _ ↦ by simp [D₂])
  have hle0 : (G₁.clutch G₂).bakerNorineRank (Sum.elim D₁ D₂) ≤ 0 := by
    have h := (G₁.bakerNorineRank_clutch_le G₂ D₁ D₂).trans (min_le_right _ _)
    have hD₂ : D₂ + divDeg D₁ • Pi.single (G₂.marking none) 1 =
        Pi.single (M := fun _ : ZMod 3 ↦ ℤ) 0 1 := by simp [D₁, D₂, G₂]
    rwa [hD₂, bakerNorineRank_addMarking, bakerNorineRank_single_zero_cycle_three] at h
  have hrank_G₁ : G₁.bakerNorineRank (D₁ + divDeg D₂ • Pi.single (G₁.marking none) 1) = 1 := by
    rw [G₁.bakerNorineRank_eq_max_divDeg_of_firstBetti_eq_zero (firstBetti_singleVertex 0)]
    simp [D₁, D₂]
  exact ⟨by omega, hrank_G₁, by omega⟩

end ClutchingWitnesses

end TauCeti.DualGraph
