module

public import PaperLib.AlgebraicGeometry.Curves.DualGraphDivisor
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Smoothing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dual-Graph Chip-Firing Picard Groups and Smoothing Divisor Pushforward

Upgrades chip-firing divisor theory on `TauCeti.DualGraph` to $\mathbb{Z}$-linear Picard and
degree-zero Jacobian quotients and proves how half-edge link multiplicities, total degree,
effectivity, canonical divisors, and principal divisors behave under `TauCeti.DualGraph.smoothing`,
together with the Kodaira $I_3$ partial-smoothing counterexample.

## Main declarations

* `TauCeti.DualGraph.divDegLinear`, `TauCeti.DualGraph.prinDivLinear`,
  `TauCeti.DualGraph.prinSubmodule`, `TauCeti.DualGraph.Pic`, `TauCeti.DualGraph.picDeg`,
  `TauCeti.DualGraph.picZeroSubmodule`: $\mathbb{Z}$-linear chip-firing Picard and Jacobian API.
* `TauCeti.DualGraph.smoothingPushforward`, `TauCeti.DualGraph.halfEdgeLink_smoothing_of_ne`,
  `TauCeti.DualGraph.halfEdgeLink_smoothing_self_add`,
  `TauCeti.DualGraph.divDeg_smoothingPushforward`,
  `TauCeti.DualGraph.smoothingPushforward_nonneg`,
  `TauCeti.DualGraph.smoothingPushforward_surjective`,
  `TauCeti.DualGraph.smoothingPushforward_canonicalDivisor`,
  `TauCeti.DualGraph.smoothingPushforward_prinDiv_comp`,
  `TauCeti.DualGraph.smoothingPushforward_prinDiv_notMem_prinSubmodule_cycle_three`.
-/

@[expose] public section

namespace TauCeti.DualGraph

open Finset

universe u v

/-! ### Chip-firing Picard groups and smoothing pushforward -/

section DivDegLinear

/-- Total divisor degree $\deg(D) = \sum_{v \in V} D(v)$ as a $\mathbb{Z}$-linear map on `V`. -/
def divDegLinear (V : Type*) [Fintype V] : (V → ℤ) →ₗ[ℤ] ℤ where
  toFun := divDeg
  map_add' := divDeg_add
  map_smul' := divDeg_zsmul

/-- Evaluation of `divDegLinear V` on a divisor `D` equals `divDeg D`. -/
@[simp, grind =] lemma divDegLinear_apply (V : Type*) [Fintype V] (D : V → ℤ) :
    divDegLinear V D = divDeg D := rfl

end DivDegLinear

section PicardAndPushforwardDefs
variable {ι : Type v} (G : DualGraph.{u, v} ι)

/-- Discrete Laplacian principal divisor map
$\mathrm{div}_G : (V(G) \to \mathbb{Z}) \to_{\mathbb{Z}} (V(G) \to \mathbb{Z})$ bundled as a
$\mathbb{Z}$-linear homomorphism. -/
def prinDivLinear : (G.Vertex → ℤ) →ₗ[ℤ] (G.Vertex → ℤ) where
  toFun := G.prinDiv
  map_add' := map_add G.prinDiv
  map_smul' n f := by
    ext v; change G.prinDiv (n • f) v = n * G.prinDiv f v
    rw [prinDiv_apply, prinDiv_apply, mul_sum]
    refine sum_congr rfl fun w _ ↦ ?_
    change (G.halfEdgeLink v w : ℤ) * (n * f v - n * f w) =
      n * ((G.halfEdgeLink v w : ℤ) * (f v - f w))
    ring

/-- Underlying function of `G.prinDivLinear` equals `G.prinDiv`. -/
lemma prinDivLinear_def : (G.prinDivLinear : (G.Vertex → ℤ) → (G.Vertex → ℤ)) = G.prinDiv := rfl

/-- Evaluation of `G.prinDivLinear` at a potential `f` equals `G.prinDiv f`. -/
@[simp, grind =] lemma prinDivLinear_apply (f : G.Vertex → ℤ) : G.prinDivLinear f = G.prinDiv f :=
  rfl

/-- The principal chip-firing submodule $\mathrm{Prin}(G) = \mathrm{im}(\mathrm{div}_G) \le
\mathbb{Z}^{V(G)}$ of `G`. -/
def prinSubmodule : Submodule ℤ (G.Vertex → ℤ) := LinearMap.range G.prinDivLinear

/-- Definitional equality for `G.prinSubmodule` as `LinearMap.range G.prinDivLinear`. -/
lemma prinSubmodule_def : G.prinSubmodule = LinearMap.range G.prinDivLinear := rfl

/-- A divisor belongs to `G.prinSubmodule` iff it equals `G.prinDiv f` for some potential `f`. -/
@[simp, grind =] theorem mem_prinSubmodule_iff {d : G.Vertex → ℤ} :
    d ∈ G.prinSubmodule ↔ ∃ f : G.Vertex → ℤ, G.prinDiv f = d := LinearMap.mem_range

/-- A divisor belongs to `G.prinSubmodule` if and only if it is linearly equivalent to `0`. -/
theorem mem_prinSubmodule_iff_linearlyEquiv_zero {d : G.Vertex → ℤ} :
    d ∈ G.prinSubmodule ↔ G.LinearlyEquiv 0 d := by
  simp [mem_prinSubmodule_iff, linearlyEquiv_iff, eq_comm]

/-- A difference `D₂ - D₁` lies in `G.prinSubmodule` iff `G.LinearlyEquiv D₁ D₂`. -/
theorem sub_mem_prinSubmodule_iff {D₁ D₂ : G.Vertex → ℤ} :
    D₂ - D₁ ∈ G.prinSubmodule ↔ G.LinearlyEquiv D₁ D₂ := by
  simp [mem_prinSubmodule_iff, linearlyEquiv_iff, eq_comm]

/-- Every discrete Laplacian principal divisor `G.prinDiv f` lies in `G.prinSubmodule`. -/
lemma prinDiv_mem_prinSubmodule (f : G.Vertex → ℤ) : G.prinDiv f ∈ G.prinSubmodule :=
  G.mem_prinSubmodule_iff.mpr ⟨f, rfl⟩

/-- Every principal divisor in `G.prinSubmodule` has total degree `0`. -/
lemma divDeg_eq_zero_of_mem_prinSubmodule {d : G.Vertex → ℤ} (hd : d ∈ G.prinSubmodule) :
    divDeg d = 0 := by
  obtain ⟨f, rfl⟩ := G.mem_prinSubmodule_iff.mp hd; exact G.divDeg_prinDiv f

/-- The principal submodule `G.prinSubmodule` lies in the kernel of `divDegLinear G.Vertex`. -/
lemma prinSubmodule_le_ker_divDegLinear :
    G.prinSubmodule ≤ LinearMap.ker (divDegLinear G.Vertex) :=
  fun _ hd ↦ G.divDeg_eq_zero_of_mem_prinSubmodule hd

/-- The chip-firing Picard group $\mathrm{Pic}(G) := \mathbb{Z}^{V(G)} / \mathrm{Prin}(G)$. -/
abbrev Pic : Type u := (G.Vertex → ℤ) ⧸ G.prinSubmodule

/-- Two divisors represent the same class in `G.Pic` iff they are linearly equivalent on `G`. -/
theorem pic_mk_eq_mk_iff {D₁ D₂ : G.Vertex → ℤ} :
    (Submodule.Quotient.mk D₁ : G.Pic) = Submodule.Quotient.mk D₂ ↔ G.LinearlyEquiv D₁ D₂ := by
  rw [Submodule.Quotient.eq, G.sub_mem_prinSubmodule_iff]
  exact ⟨LinearlyEquiv.symm, LinearlyEquiv.symm⟩

/-- Total divisor degree descended to $\mathrm{Pic}(G) \to \mathbb{Z}$. -/
def picDeg : G.Pic →ₗ[ℤ] ℤ :=
  G.prinSubmodule.liftQ (divDegLinear G.Vertex) G.prinSubmodule_le_ker_divDegLinear

/-- Definitional equality for `G.picDeg` as the quotient lift of `divDegLinear G.Vertex`. -/
lemma picDeg_def :
    G.picDeg = G.prinSubmodule.liftQ (divDegLinear G.Vertex) G.prinSubmodule_le_ker_divDegLinear :=
  rfl

/-- On a divisor class `Submodule.Quotient.mk D`, `G.picDeg` equals `divDeg D`. -/
@[simp, grind =] lemma picDeg_mk (D : G.Vertex → ℤ) :
    G.picDeg (Submodule.Quotient.mk D) = divDeg D := rfl

/-- Total degree $\deg_G : \mathrm{Pic}(G) \to \mathbb{Z}$ is surjective on every dual graph. -/
theorem picDeg_surjective : Function.Surjective G.picDeg := fun n ↦ by
  obtain ⟨v₀⟩ := G.vertexNonempty
  exact ⟨Submodule.Quotient.mk (Pi.single v₀ n), by rw [picDeg_mk, divDeg_single]⟩

/-- The degree-zero chip-firing Jacobian $\mathrm{Pic}^0(G) := \ker(\deg_G) \le \mathrm{Pic}(G)$. -/
def picZeroSubmodule : Submodule ℤ G.Pic := LinearMap.ker G.picDeg

/-- Definitional equality for `G.picZeroSubmodule` as `LinearMap.ker G.picDeg`. -/
lemma picZeroSubmodule_def : G.picZeroSubmodule = LinearMap.ker G.picDeg := rfl

/-- A class `x : G.Pic` lies in `G.picZeroSubmodule` iff `G.picDeg x = 0`. -/
@[simp, grind =] lemma mem_picZeroSubmodule_iff {x : G.Pic} :
    x ∈ G.picZeroSubmodule ↔ G.picDeg x = 0 := LinearMap.mem_ker

/-- A divisor class `Submodule.Quotient.mk D` lies in `G.picZeroSubmodule` iff `divDeg D = 0`. -/
lemma mk_mem_picZeroSubmodule_iff (D : G.Vertex → ℤ) :
    (Submodule.Quotient.mk D : G.Pic) ∈ G.picZeroSubmodule ↔ divDeg D = 0 := by
  rw [G.mem_picZeroSubmodule_iff, G.picDeg_mk]

/-- Every element of `G.picZeroSubmodule` has `G.picDeg` equal to `0`. -/
@[simp, grind =] lemma picDeg_coe_picZeroSubmodule (x : G.picZeroSubmodule) :
    G.picDeg (x : G.Pic) = 0 := (G.mem_picZeroSubmodule_iff).mp x.2

/-- Smoothing divisor pushforward $(\pi_S)_* : \mathbb{Z}^{V(G)} \to \mathbb{Z}^{V(G / S)}$
summing `D` over each `S`-smoothed fiber `G.smoothingVertex S ⁻¹' {x}`. -/
noncomputable def smoothingPushforward (S : Finset G.Edge) :
    (G.Vertex → ℤ) →ₗ[ℤ] ((G.smoothing S).Vertex → ℤ) where
  toFun D x := ∑ v with G.smoothingVertex S v = x, D v
  map_add' _ _ := by ext x; simp [sum_add_distrib]
  map_smul' _ _ := by ext x; simp [mul_sum]

/-- Definitional formula for `G.smoothingPushforward S D` as a function on smoothed vertices. -/
lemma smoothingPushforward_def (S : Finset G.Edge) (D : G.Vertex → ℤ) :
    G.smoothingPushforward S D = fun x ↦ ∑ v with G.smoothingVertex S v = x, D v := rfl

/-- Pointwise value of `G.smoothingPushforward S D` at a smoothed vertex `x`. -/
@[simp, grind =] lemma smoothingPushforward_apply (S : Finset G.Edge) (D : G.Vertex → ℤ)
    (x : (G.smoothing S).Vertex) :
    G.smoothingPushforward S D x = ∑ v with G.smoothingVertex S v = x, D v := rfl

/-- Smoothing pushforward sends a point mass `Pi.single v n` to
`Pi.single (G.smoothingVertex S v) n`. -/
@[simp, grind =] lemma smoothingPushforward_single (S : Finset G.Edge) (v : G.Vertex) (n : ℤ) :
    G.smoothingPushforward S (Pi.single v n) = Pi.single (G.smoothingVertex S v) n := by
  ext x; rw [smoothingPushforward_apply]
  by_cases hx : G.smoothingVertex S v = x
  · subst hx
    rw [Pi.single_eq_same]
    refine (sum_eq_single_of_mem v
      (s := univ.filter (fun w ↦ G.smoothingVertex S w = G.smoothingVertex S v))
      (mem_filter.mpr ⟨mem_univ v, rfl⟩)
      fun w _ hw ↦ Pi.single_eq_of_ne (M := fun _ ↦ ℤ) hw n).trans ?_
    exact Pi.single_eq_same (M := fun _ ↦ ℤ) v n
  · rw [Pi.single_eq_of_ne (Ne.symm hx)]
    refine sum_eq_zero fun w hw ↦ Pi.single_eq_of_ne (M := fun _ ↦ ℤ) (fun hwv ↦ hx ?_) n
    rw [← hwv, (mem_filter.mp hw).2]

end PicardAndPushforwardDefs

/-! ### Smoothing link aggregation, canonical divisor pushforward, and the $I_3$ counterexample -/

section SmoothingProperties
variable {ι : Type v} (G : DualGraph.{u, v} ι) (S : Finset G.Edge)

private lemma card_halfEdge_smoothingVertex_eq_sum_halfEdgeLink (x y : (G.smoothing S).Vertex) :
    #{h : G.Edge × Fin 2 | G.smoothingVertex S (G.endpoint h.1 h.2) = x ∧
        G.smoothingVertex S (G.endpoint h.1 h.2.rev) = y} =
      ∑ v with G.smoothingVertex S v = x,
        ∑ w with G.smoothingVertex S w = y, G.halfEdgeLink v w := by
  let f : G.Edge × Fin 2 → G.Vertex × G.Vertex :=
    fun h ↦ (G.endpoint h.1 h.2, G.endpoint h.1 h.2.rev)
  let Vx : Finset G.Vertex := {v | G.smoothingVertex S v = x}
  let Vy : Finset G.Vertex := {w | G.smoothingVertex S w = y}
  have hfib := sum_card_fiberwise_eq_card_filter
    (s := (univ : Finset (G.Edge × Fin 2))) (t := Vx ×ˢ Vy) (g := f)
  have hprod : (∑ p ∈ Vx ×ˢ Vy, #{h : G.Edge × Fin 2 | f h = p}) =
      ∑ v ∈ Vx, ∑ w ∈ Vy, G.halfEdgeLink v w := by
    rw [sum_product]
    exact sum_congr rfl fun v _ ↦ sum_congr rfl fun w _ ↦ by
      simp only [halfEdgeLink_def, f, Prod.mk.injEq]
  have hfilt : #{h : G.Edge × Fin 2 | f h ∈ Vx ×ˢ Vy} =
      #{h : G.Edge × Fin 2 | G.smoothingVertex S (G.endpoint h.1 h.2) = x ∧
        G.smoothingVertex S (G.endpoint h.1 h.2.rev) = y} := by
    congr 1; ext h; simp [f, Vx, Vy]
  exact hfilt ▸ hfib.symm.trans (by simpa using hprod)

private lemma halfEdgeLink_smoothing_eq_card_filter_notMem (x y : (G.smoothing S).Vertex) :
    (G.smoothing S).halfEdgeLink x y = #{h : G.Edge × Fin 2 | h.1 ∉ S ∧
      G.smoothingVertex S (G.endpoint h.1 h.2) = x ∧
        G.smoothingVertex S (G.endpoint h.1 h.2.rev) = y} := by
  rw [(G.smoothing S).halfEdgeLink_def, card_filter, card_filter,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  have lhs_eq : (∑ e : (G.smoothing S).Edge, ∑ i : Fin 2,
      if (G.smoothing S).endpoint e i = x ∧ (G.smoothing S).endpoint e i.rev = y then 1 else 0) =
      ∑ e ∈ Sᶜ, ∑ i : Fin 2, if G.smoothingVertex S (G.endpoint e i) = x ∧
        G.smoothingVertex S (G.endpoint e i.rev) = y then 1 else 0 :=
    (sum_subtype Sᶜ (fun _ ↦ mem_compl) fun e ↦ ∑ i : Fin 2,
      if G.smoothingVertex S (G.endpoint e i) = x ∧
        G.smoothingVertex S (G.endpoint e i.rev) = y then 1 else 0).symm
  rw [lhs_eq, ← sum_filter_add_sum_filter_not univ (· ∈ S)
    (fun e ↦ ∑ i : Fin 2, if e ∉ S ∧ G.smoothingVertex S (G.endpoint e i) = x ∧
      G.smoothingVertex S (G.endpoint e i.rev) = y then 1 else 0)]
  rw [sum_eq_zero (s := univ.filter (· ∈ S)) (fun e he ↦ by simp [(mem_filter.mp he).2]), zero_add]
  refine sum_congr (by ext e; simp) fun e he ↦ sum_congr rfl fun i _ ↦ ?_
  simp [(mem_filter.mp he).2]

/-- Off-diagonal link aggregation under partial smoothing: for `x ≠ y` in `(G.smoothing S).Vertex`,
`(G.smoothing S).halfEdgeLink x y` sums `G.halfEdgeLink v w` over `v` in `x` and `w` in `y`. -/
theorem halfEdgeLink_smoothing_of_ne {x y : (G.smoothing S).Vertex} (hxy : x ≠ y) :
    (G.smoothing S).halfEdgeLink x y =
      ∑ v with G.smoothingVertex S v = x,
        ∑ w with G.smoothingVertex S w = y, G.halfEdgeLink v w := by
  rw [G.halfEdgeLink_smoothing_eq_card_filter_notMem S x y,
    ← G.card_halfEdge_smoothingVertex_eq_sum_halfEdgeLink S x y]
  congr 1; ext ⟨e, i⟩; simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  exact fun ⟨hx, hy⟩ heS ↦ hxy (hx.symm.trans ((G.smoothingVertex_endpoint S heS i i.rev).trans hy))

/-- Diagonal half-edge link identity under partial smoothing: self-loop half-edges at `x` in
`G.smoothing S` plus twice the `S`-edges in class `x` equal the internal half-edge sum over `x`. -/
theorem halfEdgeLink_smoothing_self_add (x : (G.smoothing S).Vertex) :
    (G.smoothing S).halfEdgeLink x x + 2 * #{e ∈ S | G.smoothingVertex S (G.endpoint e 0) = x} =
      ∑ v with G.smoothingVertex S v = x,
        ∑ w with G.smoothingVertex S w = x, G.halfEdgeLink v w := by
  let P : Finset (G.Edge × Fin 2) := {h | G.smoothingVertex S (G.endpoint h.1 h.2) = x ∧
      G.smoothingVertex S (G.endpoint h.1 h.2.rev) = x}
  have hsplit := card_filter_add_card_filter_not (s := P) (fun h ↦ h.1 ∈ S)
  have hnot : #{h ∈ P | h.1 ∉ S} = (G.smoothing S).halfEdgeLink x x := by
    rw [G.halfEdgeLink_smoothing_eq_card_filter_notMem S x x]
    congr 1; ext h; simp only [P, mem_filter, mem_univ, true_and]; tauto
  have hmem : #{h ∈ P | h.1 ∈ S} = 2 * #{e ∈ S | G.smoothingVertex S (G.endpoint e 0) = x} := by
    rw [filter_filter, card_filter, card_filter, Fintype.sum_prod_type, mul_sum,
      ← sum_filter_add_sum_filter_not univ (· ∈ S)]
    rw [sum_eq_zero (s := univ.filter (· ∉ S)) (fun e he ↦ by simp [(mem_filter.mp he).2]),
      add_zero, filter_mem_eq_inter, univ_inter]
    refine sum_congr rfl fun e he ↦ ?_
    have h0 := G.smoothingVertex_endpoint S he; rw [Fin.sum_univ_two]
    by_cases hx0 : G.smoothingVertex S (G.endpoint e 0) = x
    · simp [he, hx0, (h0 1 0).trans hx0]
    · have hx1 : G.smoothingVertex S (G.endpoint e 1) ≠ x := fun h ↦ hx0 ((h0 0 1).trans h)
      simp [he, hx0, hx1]
  have hP := G.card_halfEdge_smoothingVertex_eq_sum_halfEdgeLink S x x
  change #P = _ at hP; omega

/-- Smoothing divisor pushforward preserves total degree. -/
@[simp, grind =] theorem divDeg_smoothingPushforward (D : G.Vertex → ℤ) :
    divDeg (G.smoothingPushforward S D) = divDeg D := by
  rw [divDeg_def, divDeg_def]
  exact (sum_congr rfl fun x _ ↦ G.smoothingPushforward_apply S D x).trans
    (sum_fiberwise (s := (univ : Finset G.Vertex)) (g := G.smoothingVertex S) (f := D))

/-- Smoothing divisor pushforward preserves nonnegativity (effectivity). -/
theorem smoothingPushforward_nonneg {D : G.Vertex → ℤ} (hD : 0 ≤ D) :
    0 ≤ G.smoothingPushforward S D := fun _ ↦ sum_nonneg fun v _ ↦ hD v

/-- Smoothing divisor pushforward $(\pi_S)_* : \mathbb{Z}^{V(G)} \to \mathbb{Z}^{V(G / S)}$ is
surjective. -/
theorem smoothingPushforward_surjective : Function.Surjective (G.smoothingPushforward S) :=
  fun E ↦ ⟨∑ x : (G.smoothing S).Vertex, Pi.single (G.smoothingVertex_surjective S x).choose (E x),
    by
      rw [map_sum]; ext y
      rw [Finset.sum_apply, sum_eq_single y
        (fun x _ hxy ↦ by
          rw [G.smoothingPushforward_single S _ (E x),
            (G.smoothingVertex_surjective S x).choose_spec, Pi.single_eq_of_ne (Ne.symm hxy)])
        (fun hy ↦ False.elim (hy (mem_univ y))),
        G.smoothingPushforward_single S _ (E y), (G.smoothingVertex_surjective S y).choose_spec,
        Pi.single_eq_same]⟩

/-- Smoothing divisor pushforward carries the unmarked canonical divisor of `G` to the unmarked
canonical divisor of `G.smoothing S`. -/
@[simp, grind =] theorem smoothingPushforward_canonicalDivisor :
    G.smoothingPushforward S G.canonicalDivisor = (G.smoothing S).canonicalDivisor := by
  ext x
  have h₁ := G.genus_smoothing_add_card S x
  have h₂ := G.valence_smoothing_add S x
  rw [G.smoothingPushforward_apply, (G.smoothing S).canonicalDivisor_apply]
  simp only [canonicalDivisor_apply, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
    nsmul_eq_mul]
  zify at h₁ h₂; linarith

/-- Pushing forward the principal divisor of a pulled-back potential `fbar ∘ G.smoothingVertex S`
yields the principal divisor of `fbar` on `G.smoothing S`. -/
@[simp, grind =] theorem smoothingPushforward_prinDiv_comp (fbar : (G.smoothing S).Vertex → ℤ) :
    G.smoothingPushforward S (G.prinDiv (fbar ∘ G.smoothingVertex S)) =
      (G.smoothing S).prinDiv fbar := by
  ext x; rw [smoothingPushforward_apply, (G.smoothing S).prinDiv_apply]
  have hinner (v : G.Vertex) (hv : G.smoothingVertex S v = x) :
      G.prinDiv (fbar ∘ G.smoothingVertex S) v = ∑ y : (G.smoothing S).Vertex,
        ∑ w with G.smoothingVertex S w = y, (G.halfEdgeLink v w : ℤ) * (fbar x - fbar y) := by
    rw [G.prinDiv_apply,
      ← sum_fiberwise_of_maps_to (g := G.smoothingVertex S) (t := univ) fun _ _ ↦ mem_univ _]
    exact sum_congr rfl fun y _ ↦ sum_congr rfl fun w hw ↦ by
      simp [Function.comp_apply, hv, (mem_filter.mp hw).2]
  rw [sum_congr rfl fun v hv ↦ hinner v (mem_filter.mp hv).2, sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  by_cases hxy : x = y
  · subst hxy; simp
  · have hlink : (∑ v with G.smoothingVertex S v = x,
        ∑ w with G.smoothingVertex S w = y, (G.halfEdgeLink v w : ℤ)) =
        ((G.smoothing S).halfEdgeLink x y : ℤ) := by
      exact_mod_cast (G.halfEdgeLink_smoothing_of_ne S hxy).symm
    simp_rw [← sum_mul, hlink]

end SmoothingProperties

section CycleThreeSmoothingCounterexample

private lemma smoothingVertex_two_ne_zero_cycle_three :
    (cycle 3).smoothingVertex {(0 : ZMod 3)} 2 ≠ (cycle 3).smoothingVertex {(0 : ZMod 3)} 0 := by
  intro h
  have hor := ((cycle 3).smoothingVertex_singleton_eq_iff (e := (0 : ZMod 3))).mp h
  revert hor; decide

/-- Smoothing a single edge `0` of `cycle 3` leaves a nontrivial two-vertex bigon. -/
theorem nontrivial_vertex_smoothing_singleton_zero_cycle_three :
    Nontrivial ((cycle 3).smoothing {(0 : ZMod 3)}).Vertex :=
  ⟨⟨(cycle 3).smoothingVertex {(0 : ZMod 3)} 2, (cycle 3).smoothingVertex {(0 : ZMod 3)} 0,
    smoothingVertex_two_ne_zero_cycle_three⟩⟩

private lemma prinDiv_apply_of_two_vertices {ι : Type*} (H : DualGraph ι)
    {x₀ x₂ : H.Vertex} (htwo : ∀ y : H.Vertex, y = x₀ ∨ y = x₂) (g : H.Vertex → ℤ) :
    H.prinDiv g x₂ = (H.halfEdgeLink x₂ x₀ : ℤ) * (g x₂ - g x₀) := by
  rw [H.prinDiv_apply]
  exact sum_eq_single x₀
    (fun y _ hy0 ↦ by
      rcases htwo y with rfl | rfl <;> [exact (hy0 rfl).elim; rw [sub_self, mul_zero]])
    (fun hx₀ ↦ False.elim (hx₀ (mem_univ x₀)))

private lemma smoothingPushforward_apply_of_unique {ι : Type*} (G : DualGraph ι)
    (S : Finset G.Edge) (D : G.Vertex → ℤ) (v₀ : G.Vertex)
    (huniq : ∀ w, G.smoothingVertex S w = G.smoothingVertex S v₀ ↔ w = v₀) :
    G.smoothingPushforward S D (G.smoothingVertex S v₀) = D v₀ := by
  rw [G.smoothingPushforward_apply]
  exact sum_eq_single v₀
    (fun w hw hwv ↦ False.elim (hwv ((huniq w).mp (mem_filter.mp hw).2)))
    (fun hv₀ ↦ False.elim (hv₀ (mem_filter.mpr ⟨mem_univ v₀, rfl⟩)))

private lemma halfEdgeLink_smoothing_of_unique_left {ι : Type*} (G : DualGraph ι)
    (S : Finset G.Edge) {v₀ : G.Vertex} {y : (G.smoothing S).Vertex}
    (hne : G.smoothingVertex S v₀ ≠ y)
    (huniq : ∀ w, G.smoothingVertex S w = G.smoothingVertex S v₀ ↔ w = v₀)
    (T : Finset G.Vertex) (hT : ∀ w, G.smoothingVertex S w = y ↔ w ∈ T) :
    (G.smoothing S).halfEdgeLink (G.smoothingVertex S v₀) y =
      ∑ w ∈ T, G.halfEdgeLink v₀ w := by
  rw [G.halfEdgeLink_smoothing_of_ne S hne, sum_eq_single v₀
    (fun w hw hwv ↦ False.elim (hwv ((huniq w).mp (mem_filter.mp hw).2)))
    (fun hv₀ ↦ False.elim (hv₀ (mem_filter.mpr ⟨mem_univ v₀, rfl⟩)))]
  exact sum_congr (by ext w; simp [hT w]) fun _ _ ↦ rfl

/-- On the Kodaira $I_3$ triangle `cycle 3`, smoothing the single edge `0` does not map
`(cycle 3).prinSubmodule` into `((cycle 3).smoothing {0}).prinSubmodule`: the principal divisor
`(cycle 3).prinDiv (Pi.single 1 1)` pushes forward to `(+1, -1)`, whereas every principal divisor
on the smoothed bigon has even coordinates. -/
theorem smoothingPushforward_prinDiv_notMem_prinSubmodule_cycle_three :
    (cycle 3).smoothingPushforward {(0 : ZMod 3)}
      ((cycle 3).prinDiv (Pi.single (1 : ZMod 3) 1)) ∉
        ((cycle 3).smoothing {(0 : ZMod 3)}).prinSubmodule := by
  rw [((cycle 3).smoothing {(0 : ZMod 3)}).mem_prinSubmodule_iff]; rintro ⟨g, hg⟩
  have hfib₂_prop (w : ZMod 3) :
      (cycle 3).smoothingVertex {(0 : ZMod 3)} w = (cycle 3).smoothingVertex {(0 : ZMod 3)} 2 ↔
        w = 2 :=
    (cycle 3).smoothingVertex_eq_iff_of_forall_endpoint_ne {(0 : ZMod 3)} (by decide)
  have hval : (cycle 3).smoothingPushforward {(0 : ZMod 3)}
      ((cycle 3).prinDiv (Pi.single (1 : ZMod 3) 1))
      ((cycle 3).smoothingVertex {(0 : ZMod 3)} 2) = -1 := by
    rw [smoothingPushforward_apply_of_unique (cycle 3) {(0 : ZMod 3)} _ 2 hfib₂_prop,
      (cycle 3).prinDiv_apply]
    simp only [halfEdgeLink_def]; decide
  have hlink2 : ((cycle 3).smoothing {(0 : ZMod 3)}).halfEdgeLink
      ((cycle 3).smoothingVertex {(0 : ZMod 3)} 2)
      ((cycle 3).smoothingVertex {(0 : ZMod 3)} 0) = 2 := by
    rw [halfEdgeLink_smoothing_of_unique_left (cycle 3) {(0 : ZMod 3)}
      smoothingVertex_two_ne_zero_cycle_three hfib₂_prop {0, 1} fun w ↦
        ((cycle 3).smoothingVertex_singleton_eq_iff (e := (0 : ZMod 3))).trans
          (by revert w; decide)]
    simp only [halfEdgeLink_def]; decide
  have htwo_cases (y : ((cycle 3).smoothing {(0 : ZMod 3)}).Vertex) :
      y = (cycle 3).smoothingVertex {(0 : ZMod 3)} 0 ∨
        y = (cycle 3).smoothingVertex {(0 : ZMod 3)} 2 :=
    (cycle 3).smoothingVertex_induction_on {(0 : ZMod 3)} y fun v ↦ by
      fin_cases v
      · exact .inl rfl
      · exact .inl ((cycle 3).smoothingVertex_endpoint {(0 : ZMod 3)}
          (mem_singleton_self (0 : ZMod 3)) 1 0)
      · exact .inr rfl
  have hprin_even := prinDiv_apply_of_two_vertices ((cycle 3).smoothing {(0 : ZMod 3)})
    htwo_cases g
  rw [hlink2] at hprin_even
  have heq := congr_fun hg ((cycle 3).smoothingVertex {(0 : ZMod 3)} 2)
  rw [hprin_even, hval] at heq; omega

end CycleThreeSmoothingCounterexample

end TauCeti.DualGraph
