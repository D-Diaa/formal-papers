module

public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Judicious Partitions and the Bollobás–Thomason Conjecture

This module defines vertex-set meeting counts for finite `r`-uniform hypergraphs
(`TauCeti.UniformHypergraph r V`), ordered vertex partitions, and the canonical formulation of the
Bollobás–Thomason conjecture on judicious `r`-partitions of `r`-uniform hypergraphs.

## Main declarations

- `Hypergraph.meetingEdges`, `Hypergraph.meetingCount`: hyperedges of `TauCeti.UniformHypergraph`
  meeting a given vertex subset `X`, and their cardinality `d_H(X)`.
- `Hypergraph.BollobasThomasonConjectureFor`, `Hypergraph.BollobasThomasonConjecture`: the
  Bollobás–Thomason conjecture asserting that every finite `r`-uniform hypergraph (`r ≥ 2`) with
  `m` edges admits a vertex partition `V₁ ∪ ⋯ ∪ V_r` such that `d_H(V_i) ≥ r m / (2r - 1)` for
  every part `V_i`.
- `Hypergraph.bollobasThomasonConjectureFor_iff`,
  `Hypergraph.bollobasThomasonConjecture_iff`: universe-polymorphic characterizations over
  arbitrary finite vertex types `V : Type u`.
- `Hypergraph.bollobasThomasonConjectureFor_one`, `Hypergraph.triangle_meetingCount_le_two`:
  unconditional `r = 1` base case and `K₃` sharpness witness for `r = 2`.

## References

- B. Bollobás, B. A. Reed, and A. Thomason, *An extremal function for the achromatic number*,
  in *Graph structure theory* (Seattle, WA, 1991), Contemp. Math. **147**, AMS, 1993, 161–165.
- B. Bollobás and A. D. Scott, *Judicious partitions of 3-uniform hypergraphs*, European J.
  Combin. **21** (2000), 289–300.
-/

@[expose] public section

open Finset

namespace Hypergraph

section MeetingEdges

variable {r : ℕ} {V : Type*} [DecidableEq V]

/-- The finite set of hyperedges of `H : TauCeti.UniformHypergraph r V` that intersect `X`. -/
def meetingEdges (H : TauCeti.UniformHypergraph r V) (X : Finset V) : Finset (Finset V) :=
  H.edges.filter fun e ↦ ¬Disjoint e X

/-- Definitional unfolding of `Hypergraph.meetingEdges`. -/
lemma meetingEdges_def (H : TauCeti.UniformHypergraph r V) (X : Finset V) :
    meetingEdges H X = H.edges.filter fun e ↦ ¬Disjoint e X := rfl

/-- Membership characterization for `Hypergraph.meetingEdges`. -/
@[simp, grind =]
lemma mem_meetingEdges_iff {H : TauCeti.UniformHypergraph r V} {X e : Finset V} :
    e ∈ meetingEdges H X ↔ e ∈ H.edges ∧ ¬Disjoint e X :=
  Finset.mem_filter

/-- No edges meet the empty vertex subset. -/
@[simp, grind =]
lemma meetingEdges_empty (H : TauCeti.UniformHypergraph r V) : meetingEdges H ∅ = ∅ := by
  ext e
  simp

/-- The number `d_H(X)` of hyperedges of `H` that meet `X`. -/
def meetingCount (H : TauCeti.UniformHypergraph r V) (X : Finset V) : ℕ :=
  #(meetingEdges H X)

/-- Definitional unfolding of `Hypergraph.meetingCount`. -/
lemma meetingCount_def (H : TauCeti.UniformHypergraph r V) (X : Finset V) :
    meetingCount H X = #(meetingEdges H X) := rfl

/-- The empty vertex subset meets zero edges. -/
@[simp, grind =]
lemma meetingCount_empty (H : TauCeti.UniformHypergraph r V) : meetingCount H ∅ = 0 := by
  simp [meetingCount_def]

/-- The meeting count is bounded above by the total number of edges. -/
lemma meetingCount_le_card_edges (H : TauCeti.UniformHypergraph r V) (X : Finset V) :
    meetingCount H X ≤ #H.edges :=
  Finset.card_le_card (Finset.filter_subset _ _)

/-- Monotonicity of `Hypergraph.meetingCount` under vertex-subset inclusion. -/
lemma meetingCount_mono (H : TauCeti.UniformHypergraph r V) {X Y : Finset V} (hXY : X ⊆ Y) :
    meetingCount H X ≤ meetingCount H Y := by
  refine Finset.card_le_card fun e he ↦ ?_
  rw [mem_meetingEdges_iff] at he ⊢
  exact ⟨he.1, fun hdisj ↦ he.2 (hdisj.mono_right hXY)⟩

end MeetingEdges

section BollobasThomason

/-- **Bollobás–Thomason conjecture at uniformity `r`** (Bollobás–Reed–Thomason 1993;
Bollobás–Scott 2000): every finite `r`-uniform hypergraph `H` with `m` edges admits an ordered
partition `V₁ ∪ ⋯ ∪ V_r` of its vertex set such that `(2r - 1) d_H(V_i) ≥ r m` for every
`i ∈ Fin r`. -/
def BollobasThomasonConjectureFor (r : ℕ) : Prop :=
  ∀ (n : ℕ) (H : TauCeti.UniformHypergraph r (Fin n)),
    ∃ P : Fin r → Finset (Fin n),
      Pairwise (Function.onFun Disjoint P) ∧
        Finset.univ.biUnion P = Finset.univ ∧
        ∀ i : Fin r, r * #H.edges ≤ (2 * r - 1) * meetingCount H (P i)

/-- Definitional unfolding of `Hypergraph.BollobasThomasonConjectureFor`. -/
lemma bollobasThomasonConjectureFor_def (r : ℕ) :
    BollobasThomasonConjectureFor r =
      ∀ (n : ℕ) (H : TauCeti.UniformHypergraph r (Fin n)),
        ∃ P : Fin r → Finset (Fin n),
          Pairwise (Function.onFun Disjoint P) ∧
            Finset.univ.biUnion P = Finset.univ ∧
            ∀ i : Fin r, r * #H.edges ≤ (2 * r - 1) * meetingCount H (P i) := rfl

/-- Characterization of `Hypergraph.BollobasThomasonConjectureFor`. -/
@[simp, grind =]
lemma bollobasThomasonConjectureFor_iff_fin (r : ℕ) :
    BollobasThomasonConjectureFor r ↔
      ∀ (n : ℕ) (H : TauCeti.UniformHypergraph r (Fin n)),
        ∃ P : Fin r → Finset (Fin n),
          Pairwise (Function.onFun Disjoint P) ∧
            Finset.univ.biUnion P = Finset.univ ∧
            ∀ i : Fin r, r * #H.edges ≤ (2 * r - 1) * meetingCount H (P i) := Iff.rfl

private def mapUniformHypergraph {r : ℕ} {U V : Type*} [DecidableEq V] (e : U ≃ V)
    (H : TauCeti.UniformHypergraph r U) : TauCeti.UniformHypergraph r V where
  edges := H.edges.image (Finset.image e)
  edge_card f hf := by
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    rw [Finset.card_image_of_injective g e.injective, H.edge_card g hg]

private lemma card_edges_mapUniformHypergraph {r : ℕ} {U V : Type*} [DecidableEq V]
    (e : U ≃ V) (H : TauCeti.UniformHypergraph r U) :
    #(mapUniformHypergraph e H).edges = #H.edges :=
  Finset.card_image_of_injective H.edges (Finset.image_injective e.injective)

private lemma meetingCount_mapUniformHypergraph {r : ℕ} {U V : Type*}
    [DecidableEq U] [DecidableEq V] (e : U ≃ V) (H : TauCeti.UniformHypergraph r U)
    (X : Finset U) :
    meetingCount (mapUniformHypergraph e H) (X.image e) = meetingCount H X := by
  classical
  refine Finset.card_bij (fun f _ ↦ f.image e.symm) ?_ ?_ ?_
  · intro f hf
    rw [mem_meetingEdges_iff] at hf ⊢
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf.1
    have himg : (g.image e).image e.symm = g := by
      ext u
      simp
    rw [himg]
    refine ⟨hg, fun hdisj ↦ hf.2 ?_⟩
    rw [Finset.disjoint_left] at hdisj ⊢
    intro v hv hvX
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hvX
    exact hdisj hx (e.injective hyx ▸ hy)
  · intro f₁ hf₁ f₂ hf₂ heq
    have h₁ : f₁ = (f₁.image e.symm).image e := by
      ext v
      simp
    have h₂ : f₂ = (f₂.image e.symm).image e := by
      ext v
      simp
    rw [h₁, h₂, heq]
  · intro g hg
    rw [mem_meetingEdges_iff] at hg
    refine ⟨g.image e, ?_, ?_⟩
    · rw [mem_meetingEdges_iff]
      refine ⟨Finset.mem_image_of_mem _ hg.1, fun hdisj ↦ hg.2 ?_⟩
      rw [Finset.disjoint_left] at hdisj ⊢
      intro u hu huX
      exact hdisj (Finset.mem_image_of_mem _ hu) (Finset.mem_image_of_mem _ huX)
    · ext u
      simp

/-- Universe-polymorphic characterization of `Hypergraph.BollobasThomasonConjectureFor` over all
finite vertex types `V : Type u`. -/
theorem bollobasThomasonConjectureFor_iff.{u} {r : ℕ} :
    BollobasThomasonConjectureFor r ↔
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (H : TauCeti.UniformHypergraph r V),
        ∃ P : Fin r → Finset V,
          Pairwise (Function.onFun Disjoint P) ∧
            Finset.univ.biUnion P = Finset.univ ∧
            ∀ i : Fin r, r * #H.edges ≤ (2 * r - 1) * meetingCount H (P i) := by
  constructor
  · intro h V _ _ H
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    obtain ⟨P, hdisj, hcov, hbound⟩ := h (Fintype.card V) (mapUniformHypergraph e H)
    refine ⟨fun i ↦ (P i).image e.symm, fun i j hij ↦ ?_, ?_, fun i ↦ ?_⟩
    · rw [Function.onFun, Finset.disjoint_left]
      intro v hv₁ hv₂
      obtain ⟨x₁, hx₁, hx₁v⟩ := Finset.mem_image.mp hv₁
      obtain ⟨x₂, hx₂, hx₂v⟩ := Finset.mem_image.mp hv₂
      have hxeq : x₁ = x₂ := e.symm.injective (hx₁v.trans hx₂v.symm)
      exact Finset.disjoint_left.mp (hdisj hij) hx₁ (hxeq ▸ hx₂)
    · ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, Finset.mem_image]
      have hev : e v ∈ Finset.univ.biUnion P := by
        rw [hcov]
        exact Finset.mem_univ _
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hev
      exact ⟨i, e v, hi, e.symm_apply_apply v⟩
    · have hPi : ((P i).image e.symm).image e = P i := by
        ext x
        simp
      have hcnt : meetingCount H ((P i).image e.symm) =
          meetingCount (mapUniformHypergraph e H) (P i) := by
        rw [← meetingCount_mapUniformHypergraph e H ((P i).image e.symm), hPi]
      rw [hcnt, ← card_edges_mapUniformHypergraph e H]
      exact hbound i
  · intro h n H
    let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    obtain ⟨P, hdisj, hcov, hbound⟩ := h (ULift.{u} (Fin n)) (mapUniformHypergraph e H)
    refine ⟨fun i ↦ (P i).image e.symm, fun i j hij ↦ ?_, ?_, fun i ↦ ?_⟩
    · rw [Function.onFun, Finset.disjoint_left]
      intro v hv₁ hv₂
      obtain ⟨x₁, hx₁, hx₁v⟩ := Finset.mem_image.mp hv₁
      obtain ⟨x₂, hx₂, hx₂v⟩ := Finset.mem_image.mp hv₂
      have hxeq : x₁ = x₂ := e.symm.injective (hx₁v.trans hx₂v.symm)
      exact Finset.disjoint_left.mp (hdisj hij) hx₁ (hxeq ▸ hx₂)
    · ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, Finset.mem_image]
      have hev : e v ∈ Finset.univ.biUnion P := by
        rw [hcov]
        exact Finset.mem_univ _
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hev
      exact ⟨i, e v, hi, e.symm_apply_apply v⟩
    · have hPi : ((P i).image e.symm).image e = P i := by
        ext x
        simp only [Finset.mem_image]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ by subst hyx; simpa [e] using hy,
          fun hx ↦ ⟨e.symm x, ⟨x, hx, rfl⟩, by simp [e]⟩⟩
      have hcnt : meetingCount H ((P i).image e.symm) =
          meetingCount (mapUniformHypergraph e H) (P i) := by
        rw [← meetingCount_mapUniformHypergraph e H ((P i).image e.symm), hPi]
      rw [hcnt, ← card_edges_mapUniformHypergraph e H]
      exact hbound i

/-- Real-ratio reformulation of `Hypergraph.BollobasThomasonConjectureFor` when `1 ≤ r`. -/
theorem bollobasThomasonConjectureFor_iff_real.{u} {r : ℕ} (hr : 1 ≤ r) :
    BollobasThomasonConjectureFor r ↔
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (H : TauCeti.UniformHypergraph r V),
        ∃ P : Fin r → Finset V,
          Pairwise (Function.onFun Disjoint P) ∧
            Finset.univ.biUnion P = Finset.univ ∧
            ∀ i : Fin r,
              ((r : ℝ) / (2 * (r : ℝ) - 1)) * (#H.edges : ℝ) ≤ (meetingCount H (P i) : ℝ) := by
  rw [bollobasThomasonConjectureFor_iff.{u}]
  have hden : (0 : ℝ) < 2 * (r : ℝ) - 1 := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  refine forall₄_congr fun V _ _ H ↦ exists_congr fun P ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ iff_of_eq (forall_congr fun i ↦ propext ?_)
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  have hcast : ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  constructor
  · intro h
    have hR : ((r * #H.edges : ℕ) : ℝ) ≤ (((2 * r - 1) * meetingCount H (P i) : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_mul, hcast, mul_comm (2 * (r : ℝ) - 1)] at hR
    exact hR
  · intro h
    have hR : ((r * #H.edges : ℕ) : ℝ) ≤ (((2 * r - 1) * meetingCount H (P i) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, hcast, mul_comm (2 * (r : ℝ) - 1)]
      exact h
    exact_mod_cast hR

/-- **Bollobás–Thomason conjecture** (Bollobás–Reed–Thomason 1993; Bollobás–Scott 2000): for
every `r ≥ 2`, every finite `r`-uniform hypergraph with `m` edges admits a vertex partition into
`r` classes each meeting at least `r m / (2r - 1)` edges. -/
def BollobasThomasonConjecture : Prop :=
  ∀ r : ℕ, 2 ≤ r → BollobasThomasonConjectureFor r

/-- Definitional unfolding of `Hypergraph.BollobasThomasonConjecture`. -/
lemma bollobasThomasonConjecture_def :
    BollobasThomasonConjecture = ∀ r : ℕ, 2 ≤ r → BollobasThomasonConjectureFor r := rfl

/-- Universe-polymorphic characterization of `Hypergraph.BollobasThomasonConjecture`. -/
theorem bollobasThomasonConjecture_iff.{u} :
    BollobasThomasonConjecture ↔
      ∀ r : ℕ, 2 ≤ r → ∀ (V : Type u) [Fintype V] [DecidableEq V]
        (H : TauCeti.UniformHypergraph r V),
        ∃ P : Fin r → Finset V,
          Pairwise (Function.onFun Disjoint P) ∧
            Finset.univ.biUnion P = Finset.univ ∧
            ∀ i : Fin r,
              ((r : ℝ) / (2 * (r : ℝ) - 1)) * (#H.edges : ℝ) ≤ (meetingCount H (P i) : ℝ) :=
  forall₂_congr fun r hr ↦ bollobasThomasonConjectureFor_iff_real.{u} (by omega)

/-- Unconditional `r = 1` base case: the single-part partition meets every edge. -/
theorem bollobasThomasonConjectureFor_one : BollobasThomasonConjectureFor 1 := by
  intro n H
  refine ⟨fun _ ↦ Finset.univ, fun i j hij ↦ absurd (Subsingleton.elim i j) hij, by simp,
    fun _ ↦ ?_⟩
  have hle : #H.edges ≤ meetingCount H Finset.univ := by
    refine Finset.card_le_card fun e he ↦ ?_
    rw [mem_meetingEdges_iff]
    refine ⟨he, ?_⟩
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [H.edge_card e he]; omega)
    exact Finset.not_disjoint_iff.mpr ⟨v, hv, Finset.mem_univ v⟩
  simpa using hle

/-- Sharpness witness for `r = 2`: in the triangle `K₃` on `Fin 3`, every vertex `2`-partition has
some part meeting at most `2 = (2 / (2 * 2 - 1)) * 3` edges. -/
theorem triangle_meetingCount_le_two :
    let K3 : TauCeti.UniformHypergraph 2 (Fin 3) := TauCeti.UniformHypergraph.complete 2 (Fin 3);
    #K3.edges = 3 ∧
      ∀ P : Fin 2 → Finset (Fin 3),
        Pairwise (Function.onFun Disjoint P) →
        Finset.univ.biUnion P = Finset.univ →
        ∃ i : Fin 2, meetingCount K3 (P i) ≤ 2 := by
  intro K3
  have hcardK3 : #K3.edges = 3 := by
    rw [TauCeti.UniformHypergraph.card_edges_complete, Fintype.card_fin]
    decide
  have hsing : ∀ v : Fin 3, meetingCount K3 {v} ≤ 2 := fun v ↦ by
    let e0 : Finset (Fin 3) := Finset.univ.erase v
    have he0_card : e0.card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
    have he0_mem : e0 ∈ K3.edges := TauCeti.UniformHypergraph.mem_edges_complete.mpr he0_card
    have he0_not : e0 ∉ meetingEdges K3 {v} := by
      rw [mem_meetingEdges_iff, not_and, not_not]
      intro _
      rw [Finset.disjoint_singleton_right]
      exact Finset.notMem_erase v Finset.univ
    have hsub : meetingEdges K3 {v} ⊆ K3.edges.erase e0 := fun e he ↦
      Finset.mem_erase.mpr ⟨fun h ↦ he0_not (h ▸ he), (mem_meetingEdges_iff.mp he).1⟩
    have hlt := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem he0_mem)
    rw [meetingCount_def]
    omega
  refine ⟨hcardK3, fun P hdisj hcov ↦ ?_⟩
  have hsum : #(P 0) + #(P 1) = 3 := by
    have hdisj01 : Disjoint (P 0) (P 1) := hdisj (by decide : (0 : Fin 2) ≠ 1)
    have hunion : P 0 ∪ P 1 = Finset.univ := by
      simpa [Fin.univ_succ] using hcov
    rw [← Finset.card_union_of_disjoint hdisj01, hunion, Finset.card_fin]
  by_cases h0 : #(P 0) ≤ 1
  · refine ⟨0, ?_⟩
    have hcard : #(P 0) = 0 ∨ #(P 0) = 1 := by omega
    rcases hcard with hcard | hcard
    · rw [Finset.card_eq_zero.mp hcard, meetingCount_empty]
      omega
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
      rw [hv]
      exact hsing v
  · refine ⟨1, ?_⟩
    have h1 : #(P 1) ≤ 1 := by omega
    have hcard : #(P 1) = 0 ∨ #(P 1) = 1 := by omega
    rcases hcard with hcard | hcard
    · rw [Finset.card_eq_zero.mp hcard, meetingCount_empty]
      omega
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
      rw [hv]
      exact hsing v

end BollobasThomason

end Hypergraph
