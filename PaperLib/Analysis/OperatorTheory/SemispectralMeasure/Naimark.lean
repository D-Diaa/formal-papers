/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorDilation.OperatorMeasure
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Basic

import Mathlib.Analysis.InnerProductSpace.Completion
import TauCeti.Analysis.Normed.Operator.Completion

/-!
# Naimark's Dilation Theorem for Semispectral Measures

Every operator-valued semispectral measure `F : SemispectralMeasure Ω H` acting on a complex
Hilbert space `H` dilates to a projection-valued spectral measure `P : TauCeti.ProjValMeasure Ω K`
acting on a larger complex Hilbert space `K` via a bounded linear operator `V : H →L[ℂ] K` such
that `F = P.toSemispectralMeasure.conj V`, preserving measurable support sets. When `F` is
normalized (`F(Ω) = 1`), `V` is a linear isometry `j : H →ₗᵢ[ℂ] K`.

## Main results

- `PaperLib.MeasureTheory.SemispectralMeasure.naimark_dilation_general`: Naimark dilation for an
  arbitrary (not necessarily normalized) semispectral measure `F`, preserving any measurable
  support set.
- `PaperLib.MeasureTheory.SemispectralMeasure.naimark_dilation`: Naimark dilation for a normalized
  semispectral measure `F`, producing a linear isometry `j : H →ₗᵢ[ℂ] K`.
- `PaperLib.MeasureTheory.SemispectralMeasure.naimark_dilation_isSupportedIn`: normalized Naimark
  dilation preserving a measurable support set `S`.
- `PaperLib.MeasureTheory.SemispectralMeasure.naimark_dilation_hasCompactSupport`: normalized
  Naimark dilation preserving compact support on a Hausdorff space with measurable open sets.

## References

- V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge Univ. Press, 2003,
  DOI: `10.1017/cbo9780511546631`.
- B. Sz.-Nagy, C. Foias, H. Bercovici, L. Kérchy, *Harmonic Analysis of Operators on Hilbert
  Space*, Springer, 2010, DOI: `10.1007/978-1-4419-6094-8`.
- W. F. Stinespring, *Positive functions on C*-algebras*, Proc. Amer. Math. Soc. **6** (1955),
  211–216, DOI: `10.1090/s0002-9939-1955-0069403-4`.
- A. S. Holevo, *Probabilistic and Statistical Aspects of Quantum Theory*, Edizioni della Normale,
  2011, DOI: `10.1007/978-88-7642-378-9`.
- K. Yosida, *Functional Analysis*, Springer, 1965, DOI: `10.1007/978-3-642-52814-9`.
- E. B. Davies, *Spectral Theory and Differential Operators*, Cambridge Univ. Press, 1995,
  DOI: `10.1017/cbo9780511623721`.
-/

public section

noncomputable section

open MeasureTheory Filter Function Set UniformSpace
open scoped InnerProduct InnerProductSpace ENNReal NNReal Topology ComplexOrder

namespace PaperLib.MeasureTheory.SemispectralMeasure

universe u₁ u₂

section Helpers

private abbrev MeasSet (Ω : Type u₁) [MeasurableSpace Ω] : Type u₁ :=
  {Δ : Set Ω // MeasurableSet Δ}

private abbrev PreVec (Ω : Type u₁) [MeasurableSpace Ω] (H : Type u₂) [AddCommMonoid H] :
    Type (max u₁ u₂) :=
  MeasSet Ω →₀ H

private def ip {Ω : Type u₁} [MeasurableSpace Ω] {H : Type u₂}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : SemispectralMeasure Ω H) (f g : PreVec Ω H) : ℂ :=
  ∑ A ∈ f.support, ∑ B ∈ g.support,
    ⟪f A, F.op (A.1 ∩ B.1) (A.2.inter B.2) (g B)⟫_ℂ

private lemma ip_sum {Ω : Type u₁} [MeasurableSpace Ω] {H : Type u₂}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : SemispectralMeasure Ω H) (f g : PreVec Ω H)
    (s t : Finset (MeasSet Ω)) (hs : f.support ⊆ s) (ht : g.support ⊆ t) :
    ip F f g = ∑ A ∈ s, ∑ B ∈ t, ⟪f A, F.op (A.1 ∩ B.1) (A.2.inter B.2) (g B)⟫_ℂ :=
  (Finset.sum_subset hs fun A _ hA ↦ Finset.sum_eq_zero fun B _ ↦ by
    simp [Finsupp.notMem_support_iff.mp hA]).trans
    (Finset.sum_congr rfl fun A _ ↦
      Finset.sum_subset ht fun B _ hB ↦ by simp [Finsupp.notMem_support_iff.mp hB])

private lemma ip_conj_symm {Ω : Type u₁} [MeasurableSpace Ω] {H : Type u₂}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : SemispectralMeasure Ω H) (f g : PreVec Ω H) :
    starRingEnd ℂ (ip F g f) = ip F f g := by
  dsimp only [ip]
  rw [map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ ↦ (map_sum _ _ _).trans (Finset.sum_congr rfl fun B _ ↦ ?_)
  rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
    (F.isSelfAdjoint_op (A.1 ∩ B.1) (A.2.inter B.2)).adjoint_eq,
    F.op_congr (Set.inter_comm A.1 B.1) (A.2.inter B.2) (B.2.inter A.2)]

private lemma ip_add_left {Ω : Type u₁} [MeasurableSpace Ω] {H : Type u₂}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : SemispectralMeasure Ω H) (f₁ f₂ g : PreVec Ω H) :
    ip F (f₁ + f₂) g = ip F f₁ g + ip F f₂ g := by
  classical
  let s := f₁.support ∪ f₂.support
  rw [ip_sum F (f₁ + f₂) g s g.support Finsupp.support_add Finset.Subset.rfl,
    ip_sum F f₁ g s g.support Finset.subset_union_left Finset.Subset.rfl,
    ip_sum F f₂ g s g.support Finset.subset_union_right Finset.Subset.rfl,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun A _ ↦ (Finset.sum_add_distrib.symm.trans
    (Finset.sum_congr rfl fun B _ ↦ by rw [Finsupp.add_apply, inner_add_left])).symm

private lemma ip_smul_left {Ω : Type u₁} [MeasurableSpace Ω] {H : Type u₂}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : SemispectralMeasure Ω H) (f g : PreVec Ω H) (c : ℂ) :
    ip F (c • f) g = starRingEnd ℂ c * ip F f g := by
  rw [ip_sum F (c • f) g f.support g.support Finsupp.support_smul Finset.Subset.rfl]
  dsimp only [ip]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun B _ ↦ by rw [Finsupp.smul_apply, inner_smul_left]

private lemma ip_add_right {Ω : Type u₁} [MeasurableSpace Ω] {H : Type u₂}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : SemispectralMeasure Ω H) (f g₁ g₂ : PreVec Ω H) :
    ip F f (g₁ + g₂) = ip F f g₁ + ip F f g₂ := by
  rw [← ip_conj_symm F f (g₁ + g₂), ip_add_left, map_add, ip_conj_symm, ip_conj_symm]

private lemma ip_smul_right {Ω : Type u₁} [MeasurableSpace Ω] {H : Type u₂}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : SemispectralMeasure Ω H) (f g : PreVec Ω H) (c : ℂ) :
    ip F f (c • g) = c * ip F f g := by
  rw [← ip_conj_symm F f (c • g), ip_smul_left, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply, ip_conj_symm]

private lemma ip_zero_left {Ω : Type u₁} [MeasurableSpace Ω] {H : Type u₂}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : SemispectralMeasure Ω H) (g : PreVec Ω H) : ip F 0 g = 0 := by
  simp [ip]

private lemma ip_zero_right {Ω : Type u₁} [MeasurableSpace Ω] {H : Type u₂}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : SemispectralMeasure Ω H) (f : PreVec Ω H) : ip F f 0 = 0 := by
  simp [ip]

private lemma ip_single {Ω : Type u₁} [MeasurableSpace Ω] {H : Type u₂}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : SemispectralMeasure Ω H) (A B : MeasSet Ω) (x y : H) :
    ip F (Finsupp.single A x) (Finsupp.single B y) =
      ⟪x, F.op (A.1 ∩ B.1) (A.2.inter B.2) y⟫_ℂ := by
  classical
  rw [ip_sum F _ _ {A} {B} Finsupp.support_single_subset Finsupp.support_single_subset,
    Finset.sum_singleton, Finset.sum_singleton, Finsupp.single_eq_same, Finsupp.single_eq_same]

private def atom {Ω : Type u₁} [MeasurableSpace Ω]
    (s : Finset (MeasSet Ω)) (α : s → Bool) : Set Ω :=
  ⋂ A : s, cond (α A) A.1.1 A.1.1ᶜ

private lemma measurableSet_atom {Ω : Type u₁} [MeasurableSpace Ω]
    (s : Finset (MeasSet Ω)) (α : s → Bool) : MeasurableSet (atom s α) :=
  MeasurableSet.iInter fun A ↦ by cases α A <;> simp [A.1.2, A.1.2.compl]

private lemma pairwise_disjoint_atom {Ω : Type u₁} [MeasurableSpace Ω]
    (s : Finset (MeasSet Ω)) : Pairwise (Disjoint on atom s) := by
  intro α β hne
  change Disjoint (atom s α) (atom s β)
  rw [Set.disjoint_left]
  intro x hxα hxβ
  obtain ⟨A, hA⟩ := Function.ne_iff.mp hne
  have h1 := Set.mem_iInter.mp hxα A
  have h2 := Set.mem_iInter.mp hxβ A
  cases hαA : α A <;> cases hβA : β A <;> simp_all

private lemma inter_eq_biUnion_atom {Ω : Type u₁} [MeasurableSpace Ω]
    (s : Finset (MeasSet Ω)) [DecidableEq s] (A B : s) :
    A.1.1 ∩ B.1.1 =
      ⋃ α ∈ Finset.univ.filter (fun α : s → Bool ↦ α A && α B), atom s α := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.and_eq_true, exists_prop]
  constructor
  · rintro ⟨hxA, hxB⟩
    classical
    refine ⟨fun C ↦ decide (x ∈ C.1.1), ⟨decide_eq_true hxA, decide_eq_true hxB⟩, ?_⟩
    rw [atom, Set.mem_iInter]
    intro C
    by_cases hxC : x ∈ C.1.1 <;> simp [hxC]
  · rintro ⟨α, ⟨hA, hB⟩, hx⟩
    have hx' := Set.mem_iInter.mp hx
    have hxA := hx' A
    have hxB := hx' B
    simp only [hA, hB, Bool.cond_true] at hxA hxB
    exact ⟨hxA, hxB⟩

private lemma ip_self_re_nonneg {Ω : Type u₁} [MeasurableSpace Ω] {H : Type u₂}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : SemispectralMeasure Ω H) (f : PreVec Ω H) :
    0 ≤ (ip F f f).re := by
  classical
  let s : Finset (MeasSet Ω) := f.support
  let v : (s → Bool) → H := fun α ↦ ∑ A ∈ s.attach, cond (α A) (f A.1) 0
  have hterm : ∀ (α : s → Bool) (A B : s),
      ⟪cond (α A) (f A.1) 0, F.op (atom s α) (measurableSet_atom s α) (cond (α B) (f B.1) 0)⟫_ℂ =
        if α A && α B then ⟪f A.1, F.op (atom s α) (measurableSet_atom s α) (f B.1)⟫_ℂ
        else 0 := by
    intro α A B
    cases hA : α A <;> cases hB : α B <;> simp
  have hdecomp :
      ip F f f = ∑ α : s → Bool, ⟪v α, F.op (atom s α) (measurableSet_atom s α) (v α)⟫_ℂ := by
    have hsum1 :
        ∑ α : s → Bool, ⟪v α, F.op (atom s α) (measurableSet_atom s α) (v α)⟫_ℂ =
          ∑ α : s → Bool, ∑ A ∈ s.attach, ∑ B ∈ s.attach,
            if α A && α B then ⟪f A.1, F.op (atom s α) (measurableSet_atom s α) (f B.1)⟫_ℂ
            else 0 := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      dsimp only [v]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [map_sum, inner_sum]
      exact Finset.sum_congr rfl fun B _ ↦ hterm α A B
    rw [hsum1, Finset.sum_comm]
    have hswap :
        (∑ A ∈ s.attach, ∑ α : s → Bool, ∑ B ∈ s.attach,
            if α A && α B then ⟪f A.1, F.op (atom s α) (measurableSet_atom s α) (f B.1)⟫_ℂ
            else 0) =
          ∑ A ∈ s.attach, ∑ B ∈ s.attach, ∑ α : s → Bool,
            if α A && α B then ⟪f A.1, F.op (atom s α) (measurableSet_atom s α) (f B.1)⟫_ℂ
            else 0 :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap]
    dsimp only [ip]
    rw [← Finset.sum_attach (s := s)
      fun A ↦ ∑ B ∈ s, ⟪f A, F.op (A.1 ∩ B.1) (A.2.inter B.2) (f B)⟫_ℂ]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [← Finset.sum_attach (s := s)
      fun B ↦ ⟪f A.1, F.op (A.1.1 ∩ B.1) (A.1.2.inter B.2) (f B)⟫_ℂ]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    let t : Finset (s → Bool) := Finset.univ.filter (fun α : s → Bool ↦ α A && α B)
    have ht_eq : A.1.1 ∩ B.1.1 = ⋃ α ∈ t, atom s α := inter_eq_biUnion_atom s A B
    have hop :
        F.op (A.1.1 ∩ B.1.1) (A.1.2.inter B.1.2) =
          ∑ α ∈ t, F.op (atom s α) (measurableSet_atom s α) := by
      have hbi := F.op_biUnion_finset t (atom s) (measurableSet_atom s) (pairwise_disjoint_atom s)
      exact (F.op_congr ht_eq (A.1.2.inter B.1.2)
        (Finset.measurableSet_biUnion t fun α _ ↦ measurableSet_atom s α)).trans hbi
    rw [hop, Finset.sum_filter, sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    cases hα : α A && α B <;> simp
  rw [hdecomp, Complex.re_sum]
  exact Finset.sum_nonneg fun α _ ↦
    (F.isPositive_op (atom s α) (measurableSet_atom s α)).re_inner_nonneg_right (v α)

private def p0 {Ω : Type u₁} [MeasurableSpace Ω] {H : Type u₂}
    [AddCommMonoid H] [Module ℂ H]
    (Δ : Set Ω) (hΔ : MeasurableSet Δ) : PreVec Ω H →ₗ[ℂ] PreVec Ω H :=
  Finsupp.lmapDomain H ℂ fun A : MeasSet Ω ↦ ⟨Δ ∩ A.1, hΔ.inter A.2⟩

private lemma p0_single {Ω : Type u₁} [MeasurableSpace Ω] {H : Type u₂}
    [AddCommMonoid H] [Module ℂ H]
    (Δ : Set Ω) (hΔ : MeasurableSet Δ) (A : MeasSet Ω) (ξ : H) :
    p0 Δ hΔ (Finsupp.single A ξ) = Finsupp.single ⟨Δ ∩ A.1, hΔ.inter A.2⟩ ξ :=
  Finsupp.mapDomain_single

private lemma p0_univ {Ω : Type u₁} [MeasurableSpace Ω] {H : Type u₂}
    [AddCommMonoid H] [Module ℂ H] :
    (p0 (Ω := Ω) (H := H) Set.univ MeasurableSet.univ) = LinearMap.id := by
  ext A ξ
  simp [p0]

private lemma p0_comp {Ω : Type u₁} [MeasurableSpace Ω] {H : Type u₂}
    [AddCommMonoid H] [Module ℂ H]
    {Δ₁ Δ₂ : Set Ω} (h₁ : MeasurableSet Δ₁) (h₂ : MeasurableSet Δ₂) :
    (p0 (Ω := Ω) (H := H) Δ₁ h₁).comp (p0 Δ₂ h₂) = p0 (Δ₁ ∩ Δ₂) (h₁.inter h₂) := by
  ext A ξ
  simp [p0, Set.inter_assoc]

private lemma p0_idem {Ω : Type u₁} [MeasurableSpace Ω] {H : Type u₂}
    [AddCommMonoid H] [Module ℂ H]
    {Δ : Set Ω} (hΔ : MeasurableSet Δ) (u : PreVec Ω H) :
    p0 Δ hΔ (p0 Δ hΔ u) = p0 Δ hΔ u := by
  have h := LinearMap.congr_fun (p0_comp (Ω := Ω) (H := H) hΔ hΔ) u
  simp only [LinearMap.comp_apply] at h
  rw [h]
  congr 1
  ext1
  simp

private lemma ip_p0_symm {Ω : Type u₁} [MeasurableSpace Ω] {H : Type u₂}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : SemispectralMeasure Ω H) {Δ : Set Ω} (hΔ : MeasurableSet Δ)
    (u v : PreVec Ω H) :
    ip F (p0 Δ hΔ u) v = ip F u (p0 Δ hΔ v) := by
  induction u using Finsupp.induction_linear with
  | zero => simp [ip_zero_left]
  | add u₁ u₂ ih₁ ih₂ => rw [map_add, ip_add_left, ip_add_left, ih₁, ih₂]
  | single A x =>
    induction v using Finsupp.induction_linear with
    | zero => simp [ip_zero_right]
    | add v₁ v₂ ih₁ ih₂ => rw [map_add, ip_add_right, ip_add_right, ih₁, ih₂]
    | single B y =>
      rw [p0_single, p0_single, ip_single, ip_single]
      have hset : (Δ ∩ A.1) ∩ B.1 = A.1 ∩ (Δ ∩ B.1) := by
        ext z; simp only [Set.mem_inter_iff]; tauto
      rw [F.op_congr hset _ _]

private lemma ip_p0_self_eq {Ω : Type u₁} [MeasurableSpace Ω] {H : Type u₂}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : SemispectralMeasure Ω H) {Δ : Set Ω} (hΔ : MeasurableSet Δ)
    (u : PreVec Ω H) :
    ip F (p0 Δ hΔ u) (p0 Δ hΔ u) = ip F u (p0 Δ hΔ u) := by
  rw [ip_p0_symm, p0_idem]

private lemma re_ip_p0_self_le {Ω : Type u₁} [MeasurableSpace Ω] {H : Type u₂}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : SemispectralMeasure Ω H) {Δ : Set Ω} (hΔ : MeasurableSet Δ)
    (u : PreVec Ω H) :
    (ip F (p0 Δ hΔ u) (p0 Δ hΔ u)).re ≤ (ip F u u).re := by
  have hcross1 : ip F (p0 Δ hΔ u) (u - p0 Δ hΔ u) = 0 := by
    rw [sub_eq_add_neg, ip_add_right, ← neg_one_smul ℂ (p0 Δ hΔ u), ip_smul_right,
      neg_one_mul, ← ip_p0_symm, p0_idem, add_neg_cancel]
  have hcross2 : ip F (u - p0 Δ hΔ u) (p0 Δ hΔ u) = 0 := by
    rw [← ip_conj_symm F (u - p0 Δ hΔ u) (p0 Δ hΔ u), hcross1, map_zero]
  have hdecomp :
      ip F u u =
        ip F (p0 Δ hΔ u) (p0 Δ hΔ u) + ip F (u - p0 Δ hΔ u) (u - p0 Δ hΔ u) := by
    conv_lhs => rw [show u = p0 Δ hΔ u + (u - p0 Δ hΔ u) by abel]
    rw [ip_add_left, ip_add_right, ip_add_right, hcross1, hcross2, add_zero, zero_add]
  rw [hdecomp, Complex.add_re]
  exact le_add_of_nonneg_right (ip_self_re_nonneg F (u - p0 Δ hΔ u))

private lemma ip_p0_empty_right {Ω : Type u₁} [MeasurableSpace Ω] {H : Type u₂}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : SemispectralMeasure Ω H) (u v : PreVec Ω H) :
    ip F u (p0 ∅ MeasurableSet.empty v) = 0 := by
  induction u using Finsupp.induction_linear with
  | zero => simp [ip_zero_left]
  | add u₁ u₂ ih₁ ih₂ => rw [ip_add_left, ih₁, ih₂, add_zero]
  | single A x =>
    induction v using Finsupp.induction_linear with
    | zero => simp [ip_zero_right]
    | add v₁ v₂ ih₁ ih₂ => rw [map_add, ip_add_right, ih₁, ih₂, add_zero]
    | single B y =>
      rw [p0_single, ip_single, F.op_congr (by simp) _ MeasurableSet.empty,
        F.op_empty, zero_apply, inner_zero_right]

private lemma ip_p0_empty_self {Ω : Type u₁} [MeasurableSpace Ω] {H : Type u₂}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : SemispectralMeasure Ω H) (u : PreVec Ω H) :
    ip F (p0 ∅ MeasurableSet.empty u) (p0 ∅ MeasurableSet.empty u) = 0 :=
  ip_p0_empty_right F _ _

private lemma ip_p0_union {Ω : Type u₁} [MeasurableSpace Ω] {H : Type u₂}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : SemispectralMeasure Ω H) {Δ₁ Δ₂ : Set Ω}
    (h₁ : MeasurableSet Δ₁) (h₂ : MeasurableSet Δ₂) (hd : Disjoint Δ₁ Δ₂)
    (u v : PreVec Ω H) :
    ip F u (p0 (Δ₁ ∪ Δ₂) (h₁.union h₂) v) =
      ip F u (p0 Δ₁ h₁ v) + ip F u (p0 Δ₂ h₂ v) := by
  induction u using Finsupp.induction_linear with
  | zero => simp [ip_zero_left]
  | add u₁ u₂ ih₁ ih₂ =>
    rw [ip_add_left, ip_add_left, ip_add_left, ih₁, ih₂]
    ring
  | single A x =>
    induction v using Finsupp.induction_linear with
    | zero => simp [ip_zero_right]
    | add v₁ v₂ ih₁ ih₂ =>
      rw [map_add, map_add, map_add, ip_add_right, ip_add_right, ip_add_right, ih₁, ih₂]
      ring
    | single B y =>
      rw [p0_single, p0_single, p0_single, ip_single, ip_single, ip_single]
      have hun : A.1 ∩ ((Δ₁ ∪ Δ₂) ∩ B.1) = (A.1 ∩ (Δ₁ ∩ B.1)) ∪ (A.1 ∩ (Δ₂ ∩ B.1)) := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_union]; tauto
      have hd' : Disjoint (A.1 ∩ (Δ₁ ∩ B.1)) (A.1 ∩ (Δ₂ ∩ B.1)) :=
        hd.mono (Set.inter_subset_right.trans Set.inter_subset_left)
          (Set.inter_subset_right.trans Set.inter_subset_left)
      rw [F.op_congr hun _ ((A.2.inter (h₁.inter B.2)).union (A.2.inter (h₂.inter B.2))),
        F.op_union (A.2.inter (h₁.inter B.2)) (A.2.inter (h₂.inter B.2)) hd',
        add_apply, inner_add_right]

private lemma re_ip_p0_sdiff_single_tendsto {Ω : Type u₁} [MeasurableSpace Ω] {H : Type u₂}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : SemispectralMeasure Ω H) {Δ : ℕ → Set Ω} (hΔ : ∀ i, MeasurableSet (Δ i))
    (hdisj : Pairwise (Disjoint on Δ)) (A : MeasSet Ω) (ξ : H) :
    Tendsto (fun n : ℕ ↦
      let T : Set Ω := (⋃ i, Δ i) \ ⋃ i ∈ Finset.range n, Δ i
      have hT : MeasurableSet T :=
        (MeasurableSet.iUnion hΔ).diff (Finset.measurableSet_biUnion _ fun i _ ↦ hΔ i)
      (ip F (p0 T hT (Finsupp.single A ξ)) (p0 T hT (Finsupp.single A ξ))).re) atTop (𝓝 0) := by
  let U : Set Ω := ⋃ i, Δ i
  have hU : MeasurableSet U := MeasurableSet.iUnion hΔ
  let μ := F.diag ξ
  have hdisjA : Pairwise (Disjoint on fun i ↦ Δ i ∩ A.1) := fun i j hij ↦
    (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
  have hUA : (⋃ i, Δ i ∩ A.1) = U ∩ A.1 := by ext x; simp [U]
  have hmass : Tendsto (fun n : ℕ ↦
      (μ (U ∩ A.1) - ∑ i ∈ Finset.range n, μ (Δ i ∩ A.1)).toReal) atTop (𝓝 0) := by
    have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_measure_iUnion_sub_sum_range (μ := μ)
        (fun i ↦ ((hΔ i).inter A.2).nullMeasurableSet) hdisjA.aedisjoint (measure_ne_top _ _))
    simpa only [Function.comp_def, ENNReal.toReal_zero, hUA] using ht
  refine hmass.congr fun n ↦ ?_
  set T : Set Ω := U \ ⋃ i ∈ Finset.range n, Δ i
  have hT : MeasurableSet T :=
    hU.diff (Finset.measurableSet_biUnion (Finset.range n) fun i _ ↦ hΔ i)
  have h_eq : (ip F (p0 T hT (Finsupp.single A ξ)) (p0 T hT (Finsupp.single A ξ))).re =
      μ.real (T ∩ A.1) := by
    rw [p0_single, ip_single,
      F.op_congr (by ext x; simp) _ (hT.inter A.2), F.re_inner_op (T ∩ A.1) (hT.inter A.2) ξ]
  rw [h_eq, measureReal_def]
  have hTA : T ∩ A.1 = (U ∩ A.1) \ ⋃ i ∈ Finset.range n, (Δ i ∩ A.1) := by
    ext x
    simp only [T, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range]
    constructor
    · rintro ⟨⟨hxU, hnot⟩, hxA⟩
      exact ⟨⟨hxU, hxA⟩, fun ⟨i, hi, hxΔ, _⟩ ↦ hnot ⟨i, hi, hxΔ⟩⟩
    · rintro ⟨⟨hxU, hxA⟩, hnot⟩
      exact ⟨⟨hxU, fun ⟨i, hi, hxΔ⟩ ↦ hnot ⟨i, hi, hxΔ, hxA⟩⟩, hxA⟩
  have hsub : (⋃ i ∈ Finset.range n, (Δ i ∩ A.1)) ⊆ U ∩ A.1 :=
    Set.iUnion₂_subset fun i _ ↦ Set.inter_subset_inter_left A.1 (Set.subset_iUnion Δ i)
  have hmeas_sum : μ (⋃ i ∈ Finset.range n, (Δ i ∩ A.1)) = ∑ i ∈ Finset.range n, μ (Δ i ∩ A.1) :=
    measure_biUnion_finset (hdisjA.pairwiseDisjoint (Finset.range n : Set ℕ))
      fun i _ ↦ (hΔ i).inter A.2
  rw [hTA, measure_sdiff hsub
    (Finset.measurableSet_biUnion _ fun i _ ↦ (hΔ i).inter A.2).nullMeasurableSet
    (measure_ne_top μ _), hmeas_sum]

private lemma re_ip_p0_compl_single_eq_zero {Ω : Type u₁} [MeasurableSpace Ω] {H : Type u₂}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : SemispectralMeasure Ω H} {S : Set Ω} (hS : MeasurableSet S)
    (hsupp : F.IsSupportedIn S) (A : MeasSet Ω) (ξ : H) :
    (ip F (p0 Sᶜ hS.compl (Finsupp.single A ξ))
      (p0 Sᶜ hS.compl (Finsupp.single A ξ))).re = 0 := by
  rw [p0_single, ip_single,
    F.op_congr (by ext x; simp) _ (hS.compl.inter A.2),
    F.op_eq_zero_of_disjoint_isSupportedIn hS hsupp (hS.compl.inter A.2)
      (disjoint_compl_left.mono_left Set.inter_subset_left),
    zero_apply, inner_zero_right, Complex.zero_re]

end Helpers

/-- **Naimark's dilation theorem (general unnormalized form)**: every operator-valued semispectral
measure `F` on `Ω` acting on `H` admits a complex Hilbert space `K`, a bounded linear operator
`V : H →L[ℂ] K`, and a projection-valued spectral measure `P : TauCeti.ProjValMeasure Ω K` such
that `F = P.toSemispectralMeasure.conj V`, preserving all measurable support sets of `F`. -/
theorem naimark_dilation_general {Ω : Type u₁} [MeasurableSpace Ω] {H : Type u₂}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : SemispectralMeasure Ω H) :
    ∃ (K : Type (max u₁ u₂)) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (V : H →L[ℂ] K) (P : TauCeti.ProjValMeasure Ω K),
      F = P.toSemispectralMeasure.conj V ∧
      (∀ S : Set Ω, MeasurableSet S → F.IsSupportedIn S →
        P.toSemispectralMeasure.IsSupportedIn S) := by
  classical
  let E₀ : Type (max u₁ u₂) := PreVec Ω H
  let core : PreInnerProductSpace.Core ℂ E₀ :=
    { inner := ip F
      conj_inner_symm := ip_conj_symm F
      re_inner_nonneg := ip_self_re_nonneg F
      add_left := ip_add_left F
      smul_left := ip_smul_left F }
  let _ : SeminormedAddCommGroup E₀ := InnerProductSpace.Core.toSeminormedAddCommGroup (c := core)
  let _ : InnerProductSpace ℂ E₀ := InnerProductSpace.ofCore core
  let K : Type (max u₁ u₂) := UniformSpace.Completion E₀
  let univSet : MeasSet Ω := ⟨Set.univ, MeasurableSet.univ⟩
  let V₀ : H →ₗ[ℂ] E₀ := Finsupp.lsingle univSet
  have hV₀_bound : ∀ ξ : H, ‖V₀ ξ‖ ≤ Real.sqrt ‖F.op Set.univ MeasurableSet.univ‖ * ‖ξ‖ :=
    fun ξ ↦ by
      rw [Finsupp.lsingle_apply]
      refine (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp (by
        rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ E₀]
        change (ip F (Finsupp.single univSet ξ) (Finsupp.single univSet ξ)).re ≤ _
        rw [ip_single, F.op_congr (Set.inter_self Set.univ) _ MeasurableSet.univ,
          mul_pow, Real.sq_sqrt (norm_nonneg _)]
        calc (⟪ξ, F.op Set.univ MeasurableSet.univ ξ⟫_ℂ).re
            ≤ ‖⟪ξ, F.op Set.univ MeasurableSet.univ ξ⟫_ℂ‖ := Complex.re_le_norm _
          _ ≤ ‖ξ‖ * ‖F.op Set.univ MeasurableSet.univ ξ‖ := norm_inner_le_norm _ _
          _ ≤ ‖ξ‖ * (‖F.op Set.univ MeasurableSet.univ‖ * ‖ξ‖) :=
              mul_le_mul_of_nonneg_left
                ((F.op Set.univ MeasurableSet.univ).le_opNorm ξ) (norm_nonneg ξ)
          _ = ‖F.op Set.univ MeasurableSet.univ‖ * ‖ξ‖ ^ 2 := by ring)
  let V : H →L[ℂ] K := (UniformSpace.Completion.toComplL (S := ℂ) (α := E₀)).comp
    (V₀.mkContinuous (Real.sqrt ‖F.op Set.univ MeasurableSet.univ‖) hV₀_bound)
  have hV_apply : ∀ ξ : H, V ξ = ((Finsupp.single univSet ξ : E₀) : K) := fun _ ↦ rfl
  let p0_clm : ∀ Δ : Set Ω, MeasurableSet Δ → (E₀ →L[ℂ] E₀) := fun Δ hΔ ↦
    (p0 Δ hΔ).mkContinuous 1 fun u ↦ by
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
        rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ E₀,
          @InnerProductSpace.norm_sq_eq_re_inner ℂ E₀]
        exact re_ip_p0_self_le F hΔ u)
  let P_op : ∀ Δ : Set Ω, MeasurableSet Δ → (K →L[ℂ] K) := fun Δ hΔ ↦
    (p0_clm Δ hΔ).completion
  have hP_coe : ∀ (Δ : Set Ω) (hΔ : MeasurableSet Δ) (u : E₀),
      P_op Δ hΔ (u : K) = ((p0 Δ hΔ u : E₀) : K) := fun Δ hΔ u ↦ by
    dsimp only [P_op]
    rw [ContinuousLinearMap.completion_apply_coe]
    rfl
  have hP_norm_le : ∀ (Δ : Set Ω) (hΔ : MeasurableSet Δ), ‖P_op Δ hΔ‖ ≤ 1 := fun Δ hΔ ↦ by
    dsimp only [P_op]
    rw [ContinuousLinearMap.norm_completion]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hP_apply_le : ∀ (Δ : Set Ω) (hΔ : MeasurableSet Δ) (x : K),
      ‖P_op Δ hΔ x‖ ≤ ‖x‖ := fun Δ hΔ x ↦ by
    simpa only [one_mul] using (P_op Δ hΔ).le_of_opNorm_le (hP_norm_le Δ hΔ) x
  have hP_congr : ∀ {Δ₁ Δ₂ : Set Ω}, Δ₁ = Δ₂ → ∀ (h₁ : MeasurableSet Δ₁)
      (h₂ : MeasurableSet Δ₂), P_op Δ₁ h₁ = P_op Δ₂ h₂ := by
    intro Δ₁ Δ₂ h h₁ h₂
    subst h
    rfl
  have hP_univ : P_op Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℂ K := by
    ext x
    induction x using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (P_op Set.univ MeasurableSet.univ).continuous continuous_id
    | ih u =>
      rw [hP_coe, ContinuousLinearMap.id_apply]
      congr 1
      exact LinearMap.congr_fun p0_univ u
  have hP_inter : ∀ (Δ₁ Δ₂ : Set Ω) (h₁ : MeasurableSet Δ₁) (h₂ : MeasurableSet Δ₂),
      P_op Δ₁ h₁ * P_op Δ₂ h₂ = P_op (Δ₁ ∩ Δ₂) (h₁.inter h₂) := fun Δ₁ Δ₂ h₁ h₂ ↦ by
    ext x
    induction x using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq (P_op Δ₁ h₁ * P_op Δ₂ h₂).continuous
        (P_op (Δ₁ ∩ Δ₂) (h₁.inter h₂)).continuous
    | ih u =>
      rw [mul_apply_eq_comp, hP_coe, hP_coe, hP_coe]
      congr 1
      exact LinearMap.congr_fun (p0_comp h₁ h₂) u
  have hP_idem : ∀ (Δ : Set Ω) (hΔ : MeasurableSet Δ),
      P_op Δ hΔ * P_op Δ hΔ = P_op Δ hΔ := fun Δ hΔ ↦
    (hP_inter Δ Δ hΔ hΔ).trans (hP_congr (Set.inter_self Δ) (hΔ.inter hΔ) hΔ)
  have hP_selfAdj : ∀ (Δ : Set Ω) (hΔ : MeasurableSet Δ),
      IsSelfAdjoint (P_op Δ hΔ) := fun Δ hΔ ↦ by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    ext x
    refine ext_inner_left ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    induction x using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih u =>
      induction y using UniformSpace.Completion.induction_on with
      | hp =>
        exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih v =>
        rw [hP_coe, hP_coe, UniformSpace.Completion.inner_coe,
          UniformSpace.Completion.inner_coe]
        exact ip_p0_symm F hΔ v u
  have hP_inner_self : ∀ (Δ : Set Ω) (hΔ : MeasurableSet Δ) (x : K),
      ⟪x, P_op Δ hΔ x⟫_ℂ = ((‖P_op Δ hΔ x‖ ^ 2 : ℝ) : ℂ) := fun Δ hΔ x ↦ by
    have hidem : P_op Δ hΔ (P_op Δ hΔ x) = P_op Δ hΔ x := by
      simpa [mul_apply_eq_comp] using
        congrArg (fun T : K →L[ℂ] K ↦ T x) (hP_idem Δ hΔ)
    calc ⟪x, P_op Δ hΔ x⟫_ℂ
        = ⟪x, P_op Δ hΔ (P_op Δ hΔ x)⟫_ℂ := by rw [hidem]
      _ = ⟪P_op Δ hΔ x, P_op Δ hΔ x⟫_ℂ :=
          ((hP_selfAdj Δ hΔ).isSymmetric x (P_op Δ hΔ x)).symm
      _ = ((‖P_op Δ hΔ x‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K]
          push_cast
          rfl
  have hP_empty : P_op ∅ MeasurableSet.empty = 0 := by
    ext x
    induction x using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (P_op ∅ MeasurableSet.empty).continuous continuous_zero
    | ih u =>
      rw [hP_coe, zero_apply]
      apply norm_eq_zero.mp
      rw [UniformSpace.Completion.norm_coe]
      refine eq_zero_of_pow_eq_zero (n := 2) ?_
      rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ E₀]
      change (ip F (p0 ∅ MeasurableSet.empty u) (p0 ∅ MeasurableSet.empty u)).re = 0
      rw [ip_p0_empty_self, Complex.zero_re]
  have hP_union : ∀ {Δ₁ Δ₂ : Set Ω} (h₁ : MeasurableSet Δ₁) (h₂ : MeasurableSet Δ₂),
      Disjoint Δ₁ Δ₂ → P_op (Δ₁ ∪ Δ₂) (h₁.union h₂) = P_op Δ₁ h₁ + P_op Δ₂ h₂ := by
    intro Δ₁ Δ₂ h₁ h₂ hd
    ext x
    refine ext_inner_left ℂ fun y ↦ ?_
    induction x using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih u =>
      induction y using UniformSpace.Completion.induction_on with
      | hp =>
        exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih v =>
        rw [add_apply, inner_add_right, hP_coe, hP_coe, hP_coe,
          UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe,
          UniformSpace.Completion.inner_coe]
        exact ip_p0_union F h₁ h₂ hd v u
  have hP_biUnion : ∀ (s : Finset ℕ) (Δ : ℕ → Set Ω) (hΔ : ∀ i, MeasurableSet (Δ i)),
      Pairwise (Disjoint on Δ) →
      P_op (⋃ i ∈ s, Δ i) (Finset.measurableSet_biUnion s fun i _ ↦ hΔ i) =
        ∑ i ∈ s, P_op (Δ i) (hΔ i) := by
    intro s Δ hΔ hdisj
    induction s using Finset.induction_on with
    | empty =>
      rw [hP_congr (by simp) _ MeasurableSet.empty, hP_empty, Finset.sum_empty]
    | insert a s ha ih =>
      have hd : Disjoint (Δ a) (⋃ i ∈ s, Δ i) :=
        Set.disjoint_iUnion₂_right.2 fun i hi ↦ hdisj (fun heq ↦ ha (heq ▸ hi))
      have hun : (⋃ i ∈ insert a s, Δ i) = Δ a ∪ ⋃ i ∈ s, Δ i := Finset.set_biUnion_insert a s Δ
      have hms : MeasurableSet (⋃ i ∈ s, Δ i) := Finset.measurableSet_biUnion s fun i _ ↦ hΔ i
      rw [hP_congr hun _ ((hΔ a).union hms), hP_union (hΔ a) hms hd, ih, Finset.sum_insert ha]
  have hP_diff : ∀ {Δ₁ Δ₂ : Set Ω}, Δ₁ ⊆ Δ₂ → ∀ (h₁ : MeasurableSet Δ₁)
      (h₂ : MeasurableSet Δ₂),
      P_op (Δ₂ \ Δ₁) (h₂.diff h₁) = P_op Δ₂ h₂ - P_op Δ₁ h₁ := by
    intro Δ₁ Δ₂ hsub h₁ h₂
    have hun : Δ₁ ∪ (Δ₂ \ Δ₁) = Δ₂ := Set.union_sdiff_cancel hsub
    have hu := hP_union h₁ (h₂.diff h₁) disjoint_sdiff_self_right
    rw [hP_congr hun (h₁.union (h₂.diff h₁)) h₂] at hu
    exact eq_sub_of_add_eq' hu.symm
  have hP_iUnion_sq : ∀ {Δ : ℕ → Set Ω} (hΔ : ∀ i, MeasurableSet (Δ i))
      (hdisj : Pairwise (Disjoint on Δ)) (x : K),
      ENNReal.ofReal (‖P_op (⋃ i, Δ i) (MeasurableSet.iUnion hΔ) x‖ ^ 2) =
        ∑' i : ℕ, ENNReal.ofReal (‖P_op (Δ i) (hΔ i) x‖ ^ 2) := by
    intro Δ hΔ hdisj x
    let U : Set Ω := ⋃ i, Δ i
    have hU : MeasurableSet U := MeasurableSet.iUnion hΔ
    let S : ℕ → (K →L[ℂ] K) := fun n ↦ ∑ i ∈ Finset.range n, P_op (Δ i) (hΔ i)
    let R : ℕ → (K →L[ℂ] K) := fun n ↦
      P_op (U \ ⋃ i ∈ Finset.range n, Δ i)
        (hU.diff (Finset.measurableSet_biUnion _ fun i _ ↦ hΔ i))
    have hR_eq : ∀ n, P_op U hU = S n + R n := fun n ↦ by
      have hsub : (⋃ i ∈ Finset.range n, Δ i) ⊆ U :=
        Set.iUnion₂_subset fun i _ ↦ Set.subset_iUnion Δ i
      have hd := hP_diff hsub (Finset.measurableSet_biUnion (Finset.range n) fun i _ ↦ hΔ i) hU
      have hb := hP_biUnion (Finset.range n) Δ hΔ hdisj
      dsimp only [S, R]
      rw [hd, hb, add_sub_cancel]
    have hS_adj : ∀ n, IsSelfAdjoint (S n) := fun n ↦ by
      induction n with
      | zero => simp [S, IsSelfAdjoint.zero]
      | succ n ih =>
        rw [show S (n + 1) = S n + P_op (Δ n) (hΔ n) by simp [S, Finset.sum_range_succ]]
        exact ih.add (hP_selfAdj (Δ n) (hΔ n))
    have hS_orth_R : ∀ n, ⟪S n x, R n x⟫_ℂ = 0 := fun n ↦ by
      have hSR : S n * R n = 0 := by
        dsimp only [S, R]
        rw [Finset.sum_mul]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [hP_inter]
        have hinter : Δ i ∩ (U \ ⋃ j ∈ Finset.range n, Δ j) = ∅ := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_iUnion,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro hz _ hznot
          exact hznot ⟨i, hi, hz⟩
        rw [hP_congr hinter _ MeasurableSet.empty, hP_empty]
      calc ⟪S n x, R n x⟫_ℂ
          = ⟪x, S n (R n x)⟫_ℂ := (hS_adj n).isSymmetric x (R n x)
        _ = ⟪x, (S n * R n) x⟫_ℂ := rfl
        _ = 0 := by rw [hSR, zero_apply, inner_zero_right]
    have hS_norm_sq : ∀ n, ‖S n x‖ ^ 2 = ∑ i ∈ Finset.range n, ‖P_op (Δ i) (hΔ i) x‖ ^ 2 := by
      intro n
      induction n with
      | zero => simp [S]
      | succ n ih =>
        have hstep : S (n + 1) x = S n x + P_op (Δ n) (hΔ n) x := by
          simp [S, Finset.sum_range_succ]
        have h_orth : ⟪S n x, P_op (Δ n) (hΔ n) x⟫_ℂ = 0 := by
          have hSP : S n * P_op (Δ n) (hΔ n) = 0 := by
            dsimp only [S]
            rw [Finset.sum_mul]
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            have hne : i ≠ n := ne_of_lt (Finset.mem_range.mp hi)
            rw [hP_inter, hP_congr (Disjoint.inter_eq (hdisj hne)) _ MeasurableSet.empty,
              hP_empty]
          calc ⟪S n x, P_op (Δ n) (hΔ n) x⟫_ℂ
              = ⟪x, S n (P_op (Δ n) (hΔ n) x)⟫_ℂ := (hS_adj n).isSymmetric x _
            _ = ⟪x, (S n * P_op (Δ n) (hΔ n)) x⟫_ℂ := rfl
            _ = 0 := by rw [hSP, zero_apply, inner_zero_right]
        have h_orth' : ⟪P_op (Δ n) (hΔ n) x, S n x⟫_ℂ = 0 := by
          rw [← inner_conj_symm, h_orth, map_zero]
        rw [hstep, Finset.sum_range_succ, ← ih]
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
          norm_sq_eq_re_inner (𝕜 := ℂ), inner_add_left, inner_add_right, inner_add_right,
          h_orth, h_orth']
        simp
    have hsplit : ∀ n,
        ‖P_op U hU x‖ ^ 2 = (∑ i ∈ Finset.range n, ‖P_op (Δ i) (hΔ i) x‖ ^ 2) + ‖R n x‖ ^ 2 := by
      intro n
      have h_orth' : ⟪R n x, S n x⟫_ℂ = 0 := by
        rw [← inner_conj_symm, hS_orth_R n, map_zero]
      rw [hR_eq n, add_apply, ← hS_norm_sq n,
        norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
        norm_sq_eq_re_inner (𝕜 := ℂ), inner_add_left, inner_add_right, inner_add_right,
        hS_orth_R n, h_orth']
      simp
    have hR_tend_single : ∀ (A : MeasSet Ω) (ξ : H),
        Tendsto (fun n ↦ ‖R n ((Finsupp.single A ξ : E₀) : K)‖) atTop (𝓝 0) := by
      intro A ξ
      have ht_sq := re_ip_p0_sdiff_single_tendsto F hΔ hdisj A ξ
      have ht_sq' : Tendsto (fun n ↦ ‖R n ((Finsupp.single A ξ : E₀) : K)‖ ^ 2) atTop (𝓝 0) := by
        refine ht_sq.congr fun n ↦ ?_
        dsimp only [R]
        rw [hP_coe, UniformSpace.Completion.norm_coe,
          @InnerProductSpace.norm_sq_eq_re_inner ℂ E₀]
        rfl
      simpa using ht_sq'.sqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
    have hR_tend_E₀ : ∀ u : E₀, Tendsto (fun n ↦ ‖R n (u : K)‖) atTop (𝓝 0) := fun u ↦ by
      induction u using Finsupp.induction_linear with
      | zero => simp
      | add u₁ u₂ ih₁ ih₂ =>
        have hbnd : ∀ n, ‖R n (((u₁ + u₂ : E₀) : K))‖ ≤
            ‖R n (u₁ : K)‖ + ‖R n (u₂ : K)‖ := fun n ↦ by
          rw [UniformSpace.Completion.coe_add, map_add]
          exact norm_add_le _ _
        have htsum : Tendsto (fun n ↦ ‖R n (u₁ : K)‖ + ‖R n (u₂ : K)‖) atTop (𝓝 0) := by
          simpa using ih₁.add ih₂
        exact squeeze_zero (fun _ ↦ norm_nonneg _) hbnd htsum
      | single A ξ => exact hR_tend_single A ξ
    have hR_tend_K : Tendsto (fun n ↦ ‖R n x‖) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hmem : x ∈ closure (Set.range (fun u : E₀ ↦ (u : K))) :=
        UniformSpace.Completion.denseRange_coe (α := E₀) x
      obtain ⟨u, hu⟩ := Metric.mem_closure_range_iff.mp hmem (ε / 2) (half_pos hε)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hR_tend_E₀ u) (ε / 2) (half_pos hε)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      have h1 : ‖R n x‖ ≤ ‖R n (x - (u : K))‖ + ‖R n (u : K)‖ := by
        calc ‖R n x‖ = ‖R n (x - (u : K)) + R n (u : K)‖ := by rw [← map_add, sub_add_cancel]
          _ ≤ ‖R n (x - (u : K))‖ + ‖R n (u : K)‖ := norm_add_le _ _
      have h2 : ‖R n (x - (u : K))‖ < ε / 2 := by
        calc ‖R n (x - (u : K))‖ ≤ ‖x - (u : K)‖ := hP_apply_le _ _ _
          _ = dist x (u : K) := (dist_eq_norm x (u : K)).symm
          _ < ε / 2 := hu
      have h3 : ‖R n (u : K)‖ < ε / 2 := by
        have := hN n hn
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
      linarith
    have hR_sq_tend : Tendsto (fun n ↦ ‖R n x‖ ^ 2) atTop (𝓝 0) := by
      simpa using hR_tend_K.pow 2
    have hpart_tend : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, ‖P_op (Δ i) (hΔ i) x‖ ^ 2)
        atTop (𝓝 (‖P_op U hU x‖ ^ 2)) := by
      have hsub : (fun n ↦ ∑ i ∈ Finset.range n, ‖P_op (Δ i) (hΔ i) x‖ ^ 2) =
          fun n ↦ ‖P_op U hU x‖ ^ 2 - ‖R n x‖ ^ 2 :=
        funext fun n ↦ eq_sub_of_add_eq (hsplit n).symm
      rw [hsub]
      simpa using tendsto_const_nhds.sub hR_sq_tend
    have h_enn_1 :
        Tendsto (fun n ↦ ∑ i ∈ Finset.range n, ENNReal.ofReal (‖P_op (Δ i) (hΔ i) x‖ ^ 2))
          atTop (𝓝 (∑' i : ℕ, ENNReal.ofReal (‖P_op (Δ i) (hΔ i) x‖ ^ 2))) :=
      ENNReal.tendsto_nat_tsum _
    have h_enn_2 :
        Tendsto (fun n ↦ ∑ i ∈ Finset.range n, ENNReal.ofReal (‖P_op (Δ i) (hΔ i) x‖ ^ 2))
          atTop (𝓝 (ENNReal.ofReal (‖P_op U hU x‖ ^ 2))) := by
      have hfun : (fun n ↦ ∑ i ∈ Finset.range n, ENNReal.ofReal (‖P_op (Δ i) (hΔ i) x‖ ^ 2)) =
          fun n ↦ ENNReal.ofReal (∑ i ∈ Finset.range n, ‖P_op (Δ i) (hΔ i) x‖ ^ 2) :=
        funext fun n ↦ (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _).symm
      rw [hfun]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hpart_tend
    exact tendsto_nhds_unique h_enn_2 h_enn_1
  let P_diag : K → Measure Ω := fun x ↦
    Measure.ofMeasurable (fun Δ hΔ ↦ ENNReal.ofReal (‖P_op Δ hΔ x‖ ^ 2))
      (by simp [hP_empty])
      (fun f hf hdisj ↦ hP_iUnion_sq hf hdisj x)
  let P : TauCeti.ProjValMeasure Ω K :=
    { proj := P_op
      diag := P_diag
      diag_finite := fun x ↦ ⟨by
        dsimp only [P_diag]
        rw [Measure.ofMeasurable_apply Set.univ MeasurableSet.univ]
        exact ENNReal.ofReal_lt_top⟩
      inner_proj := fun Δ hΔ x ↦ by
        dsimp only [P_diag]
        rw [Measure.ofMeasurable_apply Δ hΔ, ENNReal.toReal_ofReal (sq_nonneg _),
          hP_inner_self Δ hΔ x]
      proj_univ := hP_univ
      proj_inter := hP_inter }
  refine ⟨K, inferInstance, inferInstance, inferInstance, V, P, ?_, ?_⟩
  · refine _root_.MeasureTheory.SemispectralMeasure.ext fun Δ hΔ ↦ ?_
    apply ContinuousLinearMap.eq_of_diagonal
    intro ξ
    rw [_root_.MeasureTheory.SemispectralMeasure.conj_op,
      TauCeti.ProjValMeasure.toSemispectralMeasure_op, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, hV_apply]
    change _ = ⟪((Finsupp.single univSet ξ : E₀) : K),
      P_op Δ hΔ ((Finsupp.single univSet ξ : E₀) : K)⟫_ℂ
    rw [hP_coe, UniformSpace.Completion.inner_coe]
    change ⟪ξ, F.op Δ hΔ ξ⟫_ℂ =
      ip F (Finsupp.single univSet ξ) (p0 Δ hΔ (Finsupp.single univSet ξ))
    have hset : univSet.1 ∩ (Δ ∩ univSet.1) = Δ := by
      dsimp only [univSet]; ext x; simp
    rw [p0_single, ip_single, F.op_congr hset _ hΔ]
  · intro S hS hsupp
    rw [P.toSemispectralMeasure.isSupportedIn_iff_op_compl_eq_zero hS,
      TauCeti.ProjValMeasure.toSemispectralMeasure_op]
    change P_op Sᶜ hS.compl = 0
    ext x
    induction x using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (P_op Sᶜ hS.compl).continuous continuous_zero
    | ih u =>
      rw [zero_apply]
      induction u using Finsupp.induction_linear with
      | zero => simp
      | add u₁ u₂ ih₁ ih₂ =>
        rw [UniformSpace.Completion.coe_add, map_add, ih₁, ih₂, add_zero]
      | single A ξ =>
        rw [hP_coe]
        apply norm_eq_zero.mp
        rw [UniformSpace.Completion.norm_coe]
        refine eq_zero_of_pow_eq_zero (n := 2) ?_
        rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ E₀]
        exact re_ip_p0_compl_single_eq_zero hS hsupp A ξ

/-- **Naimark's dilation theorem (normalized form)**: every normalized semispectral measure `F`
on `Ω` acting on `H` dilates to a projection-valued spectral measure `P` acting on a larger
complex Hilbert space `K` via a linear isometry `j : H →ₗᵢ[ℂ] K` such that
`F = P.toSemispectralMeasure.conj j.toContinuousLinearMap`. -/
theorem naimark_dilation {Ω : Type u₁} [MeasurableSpace Ω] {H : Type u₂}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : SemispectralMeasure Ω H) (hnorm : F.IsNormalized) :
    ∃ (K : Type (max u₁ u₂)) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (j : H →ₗᵢ[ℂ] K) (P : TauCeti.ProjValMeasure Ω K),
      F = P.toSemispectralMeasure.conj j.toContinuousLinearMap := by
  obtain ⟨K, _, _, _, V, P, hconj, _⟩ := naimark_dilation_general F
  have hV_iso : ∀ ξ : H, ‖V ξ‖ = ‖ξ‖ := fun ξ ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
      have h1 : ⟪V ξ, V ξ⟫_ℂ = ⟪ξ, F.op Set.univ MeasurableSet.univ ξ⟫_ℂ := by
        calc ⟪V ξ, V ξ⟫_ℂ
            = ⟪V ξ, P.proj Set.univ MeasurableSet.univ (V ξ)⟫_ℂ := by rw [P.proj_univ]; rfl
          _ = ⟪ξ, (P.toSemispectralMeasure.conj V).op Set.univ MeasurableSet.univ ξ⟫_ℂ := by
              rw [_root_.MeasureTheory.SemispectralMeasure.conj_op,
                TauCeti.ProjValMeasure.toSemispectralMeasure_op,
                ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
                ContinuousLinearMap.adjoint_inner_right]
          _ = ⟪ξ, F.op Set.univ MeasurableSet.univ ξ⟫_ℂ := by rw [← hconj]
      rw [h1, (_root_.MeasureTheory.SemispectralMeasure.isNormalized_iff F).mp hnorm]
      rfl)
  let j : H →ₗᵢ[ℂ] K := ⟨V.toLinearMap, hV_iso⟩
  exact ⟨K, inferInstance, inferInstance, inferInstance, j, P, hconj⟩

/-- **Naimark's dilation theorem with measurable support preservation**: every normalized
semispectral measure `F` supported in a measurable set `S` admits an isometric Naimark dilation
`(K, j, P)` whose projection-valued measure `P` is also supported in `S`. -/
theorem naimark_dilation_isSupportedIn {Ω : Type u₁} [MeasurableSpace Ω] {H : Type u₂}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : SemispectralMeasure Ω H) (hnorm : F.IsNormalized) {S : Set Ω}
    (hS : MeasurableSet S) (hsupp : F.IsSupportedIn S) :
    ∃ (K : Type (max u₁ u₂)) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (j : H →ₗᵢ[ℂ] K) (P : TauCeti.ProjValMeasure Ω K),
      F = P.toSemispectralMeasure.conj j.toContinuousLinearMap ∧
      P.toSemispectralMeasure.IsSupportedIn S := by
  obtain ⟨K, _, _, _, V, P, hconj, hsupp_pres⟩ := naimark_dilation_general F
  have hV_iso : ∀ ξ : H, ‖V ξ‖ = ‖ξ‖ := fun ξ ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
      have h1 : ⟪V ξ, V ξ⟫_ℂ = ⟪ξ, F.op Set.univ MeasurableSet.univ ξ⟫_ℂ := by
        calc ⟪V ξ, V ξ⟫_ℂ
            = ⟪V ξ, P.proj Set.univ MeasurableSet.univ (V ξ)⟫_ℂ := by rw [P.proj_univ]; rfl
          _ = ⟪ξ, (P.toSemispectralMeasure.conj V).op Set.univ MeasurableSet.univ ξ⟫_ℂ := by
              rw [_root_.MeasureTheory.SemispectralMeasure.conj_op,
                TauCeti.ProjValMeasure.toSemispectralMeasure_op,
                ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
                ContinuousLinearMap.adjoint_inner_right]
          _ = ⟪ξ, F.op Set.univ MeasurableSet.univ ξ⟫_ℂ := by rw [← hconj]
      rw [h1, (_root_.MeasureTheory.SemispectralMeasure.isNormalized_iff F).mp hnorm]
      rfl)
  let j : H →ₗᵢ[ℂ] K := ⟨V.toLinearMap, hV_iso⟩
  exact ⟨K, inferInstance, inferInstance, inferInstance, j, P, hconj, hsupp_pres S hS hsupp⟩

/-- **Naimark's dilation theorem with compact support preservation**: on a Hausdorff topological
space with measurable open sets, every compactly supported normalized semispectral measure `F`
admits an isometric Naimark dilation `(K, j, P)` with compact support. -/
theorem naimark_dilation_hasCompactSupport {Ω : Type u₁} [MeasurableSpace Ω]
    [TopologicalSpace Ω] [T2Space Ω] [OpensMeasurableSpace Ω] {H : Type u₂}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : SemispectralMeasure Ω H) (hnorm : F.IsNormalized) (hsupp : F.HasCompactSupport) :
    ∃ (K : Type (max u₁ u₂)) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (j : H →ₗᵢ[ℂ] K) (P : TauCeti.ProjValMeasure Ω K),
      F = P.toSemispectralMeasure.conj j.toContinuousLinearMap ∧
      P.toSemispectralMeasure.HasCompactSupport := by
  obtain ⟨S, hSc, hSs⟩ :=
    (_root_.MeasureTheory.SemispectralMeasure.hasCompactSupport_iff F).mp hsupp
  obtain ⟨K, _, _, _, j, P, hconj, hPsupp⟩ :=
    naimark_dilation_isSupportedIn F hnorm hSc.isClosed.measurableSet hSs
  exact ⟨K, inferInstance, inferInstance, inferInstance, j, P, hconj,
    (_root_.MeasureTheory.SemispectralMeasure.hasCompactSupport_iff _).mpr ⟨S, hSc, hPsupp⟩⟩

end PaperLib.MeasureTheory.SemispectralMeasure
