module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.Order.Filter.Ultrafilter.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Compactness.Compact

/-!
# Projection Measures and Ultrafilter Vanishing Orthogonal to Subgroup-Fixed Vectors

This module establishes the finite-rank abelian subgroup countability, clopen Cantor-space
projection measure construction, and ultrafilter vanishing criterion for commuting orthogonal
projections indexed by a finitely generated free abelian group `Λ ≃+ (Fin M → ℤ)`, proved under
standard Lean axioms.

## Main definitions

- `PaperLib.Dynamics.clopenSetAlgebra`: the set algebra of clopen subsets of a topological space.

## Main results

- `PaperLib.Dynamics.addSubgroup_fg_of_addEquiv`,
  `PaperLib.Dynamics.countable_addSubgroup_fin_int`,
  `PaperLib.Dynamics.countable_addSubgroup_of_addEquiv`: finite generation and countability of
  additive subgroups of `Fin M → ℤ` and any isomorphic abelian group `Λ`.
- `PaperLib.Dynamics.isSetAlgebra_clopenSetAlgebra`,
  `PaperLib.Dynamics.exists_finset_cylinders_of_isClopen`: set algebra structure and finite
  cylinder representation of clopen subsets of `ℕ → Bool`.
- `PaperLib.Dynamics.exists_clopenProjectionMeasure`: existence of a finite Borel projection
  measure on `ℕ → Bool` induced by commuting orthogonal projections on a complex Hilbert space.
- `PaperLib.Dynamics.tendsto_proj_norm_zero_of_orthogonal_subgroupSpan`: for `g` orthogonal to
  the closed span of vectors ultrafilter-frequently fixed by `P (f δ)`,
  `Filter.Tendsto (fun δ ↦ ‖P (f δ) g‖) q (𝓝 0)`.

## References

* V. Bergelson, H. Furstenberg, and R. McCutcheon, *IP-sets and polynomial recurrence*, Ergodic
  Theory Dynam. Systems **16** (1996), no. 5, 963–974, doi:10.1017/S0143385700010142.
* V. Bergelson and R. McCutcheon, *An ergodic IP polynomial Szemerédi theorem*, Mem. Amer. Math.
  Soc. **146** (2000), no. 695, ISBN 978-0-8218-2038-4.

## Tags

ergodic theory, projection measure, Cantor space, ultrafilter limit, Hilbert space
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PaperLib.Dynamics

section Subgroups

/-- Every additive subgroup of a group `Λ` isomorphic to `Fin M → ℤ` is finitely generated. -/
theorem addSubgroup_fg_of_addEquiv {Λ : Type*} [AddCommGroup Λ] {M : ℕ}
    (e : Λ ≃+ (Fin M → ℤ)) (H : AddSubgroup Λ) :
    ∃ F : Finset Λ, AddSubgroup.closure (F : Set Λ) = H := by
  classical
  let H' : AddSubgroup (Fin M → ℤ) := H.map e.toAddMonoidHom
  have hfg : H'.toIntSubmodule.FG := IsNoetherian.noetherian H'.toIntSubmodule
  rcases hfg with ⟨G, hG⟩
  refine ⟨G.image e.symm, ?_⟩
  have hclosure : AddSubgroup.closure (G : Set (Fin M → ℤ)) = H' := by
    apply AddSubgroup.toIntSubmodule.injective
    rw [AddSubgroup.toIntSubmodule_closure, hG]
  have himg : AddSubgroup.closure (e.symm '' (G : Set (Fin M → ℤ))) =
      (AddSubgroup.closure (G : Set (Fin M → ℤ))).map e.symm.toAddMonoidHom := by
    simpa [AddEquiv.coe_toAddMonoidHom] using
      (AddMonoidHom.map_closure e.symm.toAddMonoidHom (G : Set (Fin M → ℤ))).symm
  rw [Finset.coe_image, himg, hclosure]
  ext x
  simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom, H']
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    simpa using hz
  · intro hx
    exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩

/-- The type of additive subgroups of `Fin M → ℤ` is countable for every `M : ℕ`. -/
theorem countable_addSubgroup_fin_int (M : ℕ) : Countable (AddSubgroup (Fin M → ℤ)) := by
  let gen : AddSubgroup (Fin M → ℤ) → Finset (Fin M → ℤ) :=
    fun H ↦ Classical.choose (IsNoetherian.noetherian H.toIntSubmodule)
  have hgen_inj : Function.Injective gen := by
    intro H₁ H₂ h
    have h₁ : Submodule.span ℤ (gen H₁ : Set (Fin M → ℤ)) = H₁.toIntSubmodule :=
      Classical.choose_spec (IsNoetherian.noetherian H₁.toIntSubmodule)
    have h₂ : Submodule.span ℤ (gen H₂ : Set (Fin M → ℤ)) = H₂.toIntSubmodule :=
      Classical.choose_spec (IsNoetherian.noetherian H₂.toIntSubmodule)
    apply AddSubgroup.toIntSubmodule.injective
    rw [← h₁, ← h₂, h]
  exact hgen_inj.countable

/-- The type of additive subgroups of any group `Λ` isomorphic to `Fin M → ℤ` is countable. -/
theorem countable_addSubgroup_of_addEquiv {Λ : Type*} [AddCommGroup Λ] {M : ℕ}
    (e : Λ ≃+ (Fin M → ℤ)) : Countable (AddSubgroup Λ) := by
  have : Countable (AddSubgroup (Fin M → ℤ)) := countable_addSubgroup_fin_int M
  let φ : AddSubgroup Λ → AddSubgroup (Fin M → ℤ) := fun H ↦ H.map e.toAddMonoidHom
  have hφ_inj : Function.Injective φ := by
    intro H₁ H₂ h
    ext x
    have hx : e x ∈ φ H₁ ↔ e x ∈ φ H₂ := by rw [h]
    simpa [φ] using hx
  exact hφ_inj.countable

end Subgroups

section ClopenAlgebra

/-- The collection of all clopen subsets of a topological space `Ω`. -/
@[expose] def clopenSetAlgebra (Ω : Type*) [TopologicalSpace Ω] : Set (Set Ω) :=
  {s : Set Ω | IsClopen s}

/-- Definitional expansion of `clopenSetAlgebra`. -/
theorem clopenSetAlgebra_def (Ω : Type*) [TopologicalSpace Ω] :
    clopenSetAlgebra Ω = {s : Set Ω | IsClopen s} := rfl

/-- Membership in `clopenSetAlgebra Ω` characterizes clopen subsets of `Ω`. -/
@[simp]
theorem mem_clopenSetAlgebra {Ω : Type*} [TopologicalSpace Ω] {s : Set Ω} :
    s ∈ clopenSetAlgebra Ω ↔ IsClopen s := Iff.rfl

/-- The clopen subsets of any topological space form a set algebra. -/
theorem isSetAlgebra_clopenSetAlgebra (Ω : Type*) [TopologicalSpace Ω] :
    MeasureTheory.IsSetAlgebra (clopenSetAlgebra Ω) where
  empty_mem := isClopen_empty
  compl_mem _ hs := hs.compl
  union_mem _ _ hs ht := hs.union ht

private def cylFin {N : ℕ} (v : Fin N → Bool) : Set (ℕ → Bool) :=
  {ω : ℕ → Bool | ∀ i : Fin N, ω i = v i}

private lemma isOpen_cylFin {N : ℕ} (v : Fin N → Bool) : IsOpen (cylFin v) := by
  have h_eq : cylFin v = ⋂ i : Fin N, Function.eval i.1 ⁻¹' ({v i} : Set Bool) := by
    ext ω
    simp [cylFin]
  rw [h_eq]
  exact isOpen_iInter_of_finite fun i ↦
    (isOpen_discrete ({v i} : Set Bool)).preimage (continuous_apply i.1)

private def extendZero {N : ℕ} (v : Fin N → Bool) : ℕ → Bool :=
  fun n ↦ if h : n < N then v ⟨n, h⟩ else false

private lemma extendZero_apply {N : ℕ} (v : Fin N → Bool) (i : Fin N) :
    extendZero v i.1 = v i := by
  simp [extendZero, i.isLt]

/-- Every clopen subset of `ℕ → Bool` is a finite union of cylinder sets over an initial segment
`Fin N`. -/
theorem exists_finset_cylinders_of_isClopen {s : Set (ℕ → Bool)} (hs : IsClopen s) :
    ∃ (N : ℕ) (S : Finset (Fin N → Bool)),
      s = {ω : ℕ → Bool | (fun i : Fin N ↦ ω i) ∈ S} := by
  classical
  let U : (Σ N : ℕ, Fin N → Bool) → Set (ℕ → Bool) :=
    fun p ↦ if cylFin p.2 ⊆ s then cylFin p.2 else ∅
  have hUo : ∀ p, IsOpen (U p) := by
    intro p
    by_cases hp : cylFin p.2 ⊆ s
    · simp [U, hp, isOpen_cylFin]
    · simp [U, hp]
  have hUs : ∀ p, U p ⊆ s := by
    intro p
    by_cases hp : cylFin p.2 ⊆ s
    · simp [U, hp]
    · simp [U, hp]
  have hsU : s ⊆ ⋃ p, U p := by
    intro ω hω
    rcases isOpen_pi_iff.mp hs.isOpen ω hω with ⟨I, u, hu, hIu⟩
    let N : ℕ := I.sup (· + 1)
    let v : Fin N → Bool := fun i ↦ ω i.1
    have hsub : cylFin v ⊆ s := by
      intro ω' hω'
      apply hIu
      intro a ha
      have haN : a < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (Finset.le_sup (f := (· + 1)) ha)
      have h_eq : ω' a = ω a := hω' ⟨a, haN⟩
      rw [h_eq]
      exact (hu a ha).2
    refine mem_iUnion.mpr ⟨⟨N, v⟩, ?_⟩
    simp only [U]
    rw [ite_eq_left_iff.mpr fun hn ↦ (hn hsub).elim]
    intro i
    rfl
  rcases hs.isClosed.isCompact.elim_finite_subcover U hUo hsU with ⟨t, ht⟩
  let N : ℕ := t.sup Sigma.fst
  let S : Finset (Fin N → Bool) := Finset.univ.filter fun v ↦ extendZero v ∈ s
  refine ⟨N, S, ?_⟩
  have h_agree : ∀ {ω₁ ω₂ : ℕ → Bool}, (∀ i : Fin N, ω₁ i = ω₂ i) → ω₁ ∈ s → ω₂ ∈ s := by
    intro ω₁ ω₂ h12 h1
    rcases mem_iUnion₂.mp (ht h1) with ⟨p, hpt, hpω⟩
    have hp_sub : cylFin p.2 ⊆ s := by
      by_contra hnot
      simp only [U] at hpω
      rw [ite_eq_right_iff.mpr fun hp ↦ (hnot hp).elim] at hpω
      exact hpω
    simp only [U] at hpω
    rw [ite_eq_left_iff.mpr fun hn ↦ (hn hp_sub).elim] at hpω
    apply hp_sub
    intro i
    have hiN : i.1 < N := Nat.lt_of_lt_of_le i.isLt (Finset.le_sup (f := Sigma.fst) hpt)
    rw [← h12 ⟨i.1, hiN⟩]
    exact hpω i
  ext ω
  simp only [mem_ofPred_eq, S, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hω
    exact h_agree (fun i ↦ (extendZero_apply (fun j : Fin N ↦ ω j.1) i).symm) hω
  · intro hext
    exact h_agree (fun i ↦ extendZero_apply (fun j : Fin N ↦ ω j.1) i) hext

end ClopenAlgebra

section ProjectionMeasure

private noncomputable def boolProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : ℕ → (H →L[ℂ] H)) (n : ℕ) (b : Bool) : H →L[ℂ] H :=
  if b then P n else 1 - P n

private lemma boolProj_true {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : ℕ → (H →L[ℂ] H)) (n : ℕ) : boolProj P n true = P n := rfl

private lemma boolProj_false {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : ℕ → (H →L[ℂ] H)) (n : ℕ) : boolProj P n false = 1 - P n := rfl

private lemma boolProj_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : ℕ → (H →L[ℂ] H)) (n : ℕ) : boolProj P n true + boolProj P n false = 1 := by
  simp [boolProj]

private lemma boolProj_mul_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : ℕ → (H →L[ℂ] H)) (hidem : ∀ i, P i * P i = P i) (n : ℕ) (b : Bool) :
    boolProj P n b * boolProj P n b = boolProj P n b := by
  cases b
  · simp only [boolProj_false, sub_mul, mul_sub, one_mul, mul_one, hidem n]
    abel
  · exact hidem n

private lemma boolProj_mul_ne {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : ℕ → (H →L[ℂ] H)) (hidem : ∀ i, P i * P i = P i) (n : ℕ) {b₁ b₂ : Bool}
    (hb : b₁ ≠ b₂) : boolProj P n b₁ * boolProj P n b₂ = 0 := by
  cases b₁ <;> cases b₂
  · exact (hb rfl).elim
  · simp [boolProj, sub_mul, hidem n]
  · simp [boolProj, mul_sub, hidem n]
  · exact (hb rfl).elim

private lemma boolProj_commute {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : ℕ → (H →L[ℂ] H)) (hcomm : ∀ i j, Commute (P i) (P j)) (i j : ℕ) (b₁ b₂ : Bool) :
    Commute (boolProj P i b₁) (boolProj P j b₂) := by
  cases b₁ <;> cases b₂
  · exact (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hcomm i j))
  · exact (Commute.one_left _).sub_left (hcomm i j)
  · exact (Commute.one_right _).sub_right (hcomm i j)
  · exact hcomm i j

private lemma boolProj_isSelfAdjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P : ℕ → (H →L[ℂ] H)) (hsa : ∀ i, IsSelfAdjoint (P i))
    (n : ℕ) (b : Bool) : IsSelfAdjoint (boolProj P n b) := by
  cases b
  · exact (IsSelfAdjoint.one (R := H →L[ℂ] H)).sub (hsa n)
  · exact hsa n

private lemma isSelfAdjoint_mul_of_commute {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A B : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hAB : Commute A B) :
    IsSelfAdjoint (A * B) := by
  rw [IsSelfAdjoint, star_mul, hB.star_eq, hA.star_eq, hAB.symm.eq]

private noncomputable def wordProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : ℕ → (H →L[ℂ] H)) : ∀ N : ℕ, (Fin N → Bool) → (H →L[ℂ] H)
  | 0, _ => 1
  | N + 1, v => wordProj P N (fun i ↦ v i.castSucc) * boolProj P N (v (Fin.last N))

private lemma wordProj_commute_boolProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : ℕ → (H →L[ℂ] H)) (hcomm : ∀ i j, Commute (P i) (P j)) :
    ∀ (N : ℕ) (v : Fin N → Bool) (k : ℕ) (b : Bool),
      Commute (wordProj P N v) (boolProj P k b)
  | 0, _, _, _ => Commute.one_left _
  | N + 1, v, k, b =>
    (wordProj_commute_boolProj P hcomm N (fun i ↦ v i.castSucc) k b).mul_left
      (boolProj_commute P hcomm N k (v (Fin.last N)) b)

private lemma wordProj_commute {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : ℕ → (H →L[ℂ] H)) (hcomm : ∀ i j, Commute (P i) (P j)) :
    ∀ (N₁ : ℕ) (v₁ : Fin N₁ → Bool) (N₂ : ℕ) (v₂ : Fin N₂ → Bool),
      Commute (wordProj P N₁ v₁) (wordProj P N₂ v₂)
  | 0, _, _, _ => Commute.one_left _
  | N₁ + 1, v₁, N₂, v₂ =>
    (wordProj_commute P hcomm N₁ (fun i ↦ v₁ i.castSucc) N₂ v₂).mul_left
      (wordProj_commute_boolProj P hcomm N₂ v₂ N₁ (v₁ (Fin.last N₁))).symm

private lemma wordProj_isSelfAdjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P : ℕ → (H →L[ℂ] H)) (hcomm : ∀ i j, Commute (P i) (P j))
    (hsa : ∀ i, IsSelfAdjoint (P i)) :
    ∀ (N : ℕ) (v : Fin N → Bool), IsSelfAdjoint (wordProj P N v)
  | 0, _ => IsSelfAdjoint.one _
  | N + 1, v =>
    isSelfAdjoint_mul_of_commute
      (wordProj_isSelfAdjoint P hcomm hsa N (fun i ↦ v i.castSucc))
      (boolProj_isSelfAdjoint P hsa N (v (Fin.last N)))
      (wordProj_commute_boolProj P hcomm N (fun i ↦ v i.castSucc) N (v (Fin.last N)))

private lemma wordProj_mul_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : ℕ → (H →L[ℂ] H)) (hcomm : ∀ i j, Commute (P i) (P j))
    (hidem : ∀ i, P i * P i = P i) :
    ∀ (N : ℕ) (v : Fin N → Bool), wordProj P N v * wordProj P N v = wordProj P N v
  | 0, _ => mul_one 1
  | N + 1, v => by
    let A := wordProj P N (fun i ↦ v i.castSucc)
    let B := boolProj P N (v (Fin.last N))
    have hAB : Commute A B := wordProj_commute_boolProj P hcomm N _ N _
    calc
      (A * B) * (A * B) = (A * A) * (B * B) := by
        rw [mul_assoc, ← mul_assoc B A B, hAB.symm.eq, mul_assoc, ← mul_assoc]
      _ = A * B := by
        rw [wordProj_mul_self P hcomm hidem N _, boolProj_mul_self P hidem N _]

private lemma wordProj_mul_ne {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : ℕ → (H →L[ℂ] H)) (hcomm : ∀ i j, Commute (P i) (P j))
    (hidem : ∀ i, P i * P i = P i) :
    ∀ (N : ℕ) {v₁ v₂ : Fin N → Bool}, v₁ ≠ v₂ → wordProj P N v₁ * wordProj P N v₂ = 0
  | 0, v₁, v₂, hne => (hne (Subsingleton.elim v₁ v₂)).elim
  | N + 1, v₁, v₂, hne => by
    let A₁ := wordProj P N (fun i ↦ v₁ i.castSucc)
    let A₂ := wordProj P N (fun i ↦ v₂ i.castSucc)
    let B₁ := boolProj P N (v₁ (Fin.last N))
    let B₂ := boolProj P N (v₂ (Fin.last N))
    have hcomm_B₁A₂ : Commute B₁ A₂ :=
      (wordProj_commute_boolProj P hcomm N (fun i ↦ v₂ i.castSucc) N (v₁ (Fin.last N))).symm
    have hprod : (A₁ * B₁) * (A₂ * B₂) = (A₁ * A₂) * (B₁ * B₂) := by
      rw [mul_assoc, ← mul_assoc B₁ A₂ B₂, hcomm_B₁A₂.eq, mul_assoc, ← mul_assoc]
    change (A₁ * B₁) * (A₂ * B₂) = 0
    rw [hprod]
    by_cases hlast : v₁ (Fin.last N) = v₂ (Fin.last N)
    · have hcast : (fun i : Fin N ↦ v₁ i.castSucc) ≠ (fun i : Fin N ↦ v₂ i.castSucc) := by
        intro heq
        apply hne
        ext i
        refine Fin.lastCases hlast ?_ i
        intro j
        exact congr_fun heq j
      rw [wordProj_mul_ne P hcomm hidem N hcast, zero_mul]
    · rw [boolProj_mul_ne P hidem N hlast, mul_zero]

private lemma boolProj_mul_wordProj_of_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (P : ℕ → (H →L[ℂ] H)) (hcomm : ∀ i j, Commute (P i) (P j))
    (hidem : ∀ i, P i * P i = P i) :
    ∀ (N : ℕ) (v : Fin N → Bool) (i : Fin N),
      boolProj P i.1 (v i) * wordProj P N v = wordProj P N v
  | 0, _, i => i.elim0
  | N + 1, v, i => by
    refine Fin.lastCases ?_ ?_ i
    · have hcomm1 : Commute (boolProj P N (v (Fin.last N)))
          (wordProj P N (fun j ↦ v j.castSucc)) :=
        (wordProj_commute_boolProj P hcomm N (fun j ↦ v j.castSucc) N (v (Fin.last N))).symm
      change boolProj P N (v (Fin.last N)) *
          (wordProj P N (fun j ↦ v j.castSucc) * boolProj P N (v (Fin.last N))) =
        wordProj P N (fun j ↦ v j.castSucc) * boolProj P N (v (Fin.last N))
      rw [← mul_assoc, hcomm1.eq, mul_assoc, boolProj_mul_self P hidem N _]
    · intro j
      change boolProj P j.1 (v j.castSucc) *
          (wordProj P N (fun k ↦ v k.castSucc) * boolProj P N (v (Fin.last N))) =
        wordProj P N (fun k ↦ v k.castSucc) * boolProj P N (v (Fin.last N))
      rw [← mul_assoc, boolProj_mul_wordProj_of_eq P hcomm hidem N (fun k ↦ v k.castSucc) j]

private def snocBool {N : ℕ} (w : Fin N → Bool) (b : Bool) : Fin (N + 1) → Bool :=
  Fin.snoc (α := fun _ ↦ Bool) w b

private lemma snocBool_castSucc {N : ℕ} (w : Fin N → Bool) (b : Bool) (i : Fin N) :
    snocBool w b i.castSucc = w i := by
  simp [snocBool]

private lemma snocBool_last {N : ℕ} (w : Fin N → Bool) (b : Bool) :
    snocBool w b (Fin.last N) = b := by
  simp [snocBool]

private def snocEquiv (N : ℕ) : (Fin N → Bool) × Bool ≃ (Fin (N + 1) → Bool) where
  toFun p := snocBool p.1 p.2
  invFun w := (fun i ↦ w i.castSucc, w (Fin.last N))
  left_inv p := by
    ext i
    · exact snocBool_castSucc p.1 p.2 i
    · exact snocBool_last p.1 p.2
  right_inv w := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · exact snocBool_last (fun j ↦ w j.castSucc) (w (Fin.last N))
    · intro j
      exact snocBool_castSucc (fun k ↦ w k.castSucc) (w (Fin.last N)) j

private lemma snocEquiv_apply (N : ℕ) (p : (Fin N → Bool) × Bool) :
    snocEquiv N p = snocBool p.1 p.2 := rfl

private lemma wordProj_snoc {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : ℕ → (H →L[ℂ] H)) (N : ℕ) (w : Fin N → Bool) (b : Bool) :
    wordProj P (N + 1) (snocBool w b) = wordProj P N w * boolProj P N b := by
  have h1 : (fun i : Fin N ↦ snocBool w b i.castSucc) = w := funext (snocBool_castSucc w b)
  have h2 : snocBool w b (Fin.last N) = b := snocBool_last w b
  change wordProj P N (fun i : Fin N ↦ snocBool w b i.castSucc) *
      boolProj P N (snocBool w b (Fin.last N)) = wordProj P N w * boolProj P N b
  rw [h1, h2]

private lemma sum_wordProj_filter_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : ℕ → (H →L[ℂ] H)) {N : ℕ} (S : Finset (Fin N → Bool)) :
    ∀ (M : ℕ) (hNM : N ≤ M),
      (∑ w ∈ Finset.univ.filter
        (fun w : Fin M → Bool ↦ (fun i : Fin N ↦ w (i.castLE hNM)) ∈ S),
        wordProj P M w) = ∑ v ∈ S, wordProj P N v := by
  intro M hNM
  induction M, hNM using Nat.le_induction with
  | base =>
    have h_eq : Finset.univ.filter
        (fun w : Fin N → Bool ↦ (fun i : Fin N ↦ w (i.castLE (le_refl N))) ∈ S) = S := by
      ext w
      simp
    rw [h_eq]
  | succ M hNM ih =>
    rw [Finset.sum_filter]
    rw [← Fintype.sum_equiv (snocEquiv M)
      (fun p ↦ if (fun i : Fin N ↦ (snocEquiv M p) (i.castLE hNM.step)) ∈ S then
        wordProj P (M + 1) (snocEquiv M p) else 0)
      (fun w ↦ if (fun i : Fin N ↦ w (i.castLE hNM.step)) ∈ S then
        wordProj P (M + 1) w else 0)
      (fun _ ↦ rfl)]
    simp_rw [snocEquiv_apply, wordProj_snoc]
    have hcast : ∀ (p : (Fin M → Bool) × Bool) (i : Fin N),
        snocBool p.1 p.2 (i.castLE hNM.step) = p.1 (i.castLE hNM) := by
      intro p i
      exact snocBool_castSucc p.1 p.2 (i.castLE hNM)
    simp_rw [hcast]
    rw [Fintype.sum_prod_type]
    have h_inner : ∀ w : Fin M → Bool,
        (∑ b : Bool, if (fun i : Fin N ↦ w (i.castLE hNM)) ∈ S then
          wordProj P M w * boolProj P M b else 0) =
        if (fun i : Fin N ↦ w (i.castLE hNM)) ∈ S then wordProj P M w else 0 := by
      intro w
      by_cases hw : (fun i : Fin N ↦ w (i.castLE hNM)) ∈ S
      · simp [hw, ← mul_add, boolProj_add]
      · simp [hw]
    simp_rw [h_inner, ← Finset.sum_filter]
    exact ih

private lemma sum_wordProj_eq_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : ℕ → (H →L[ℂ] H)) (N : ℕ) :
    ∑ v : Fin N → Bool, wordProj P N v = 1 := by
  have h := sum_wordProj_filter_le P (Finset.univ : Finset (Fin 0 → Bool)) N (Nat.zero_le N)
  have hfilt : Finset.univ.filter
      (fun w : Fin N → Bool ↦ (fun i : Fin 0 ↦ w (i.castLE (Nat.zero_le N))) ∈
        (Finset.univ : Finset (Fin 0 → Bool))) = Finset.univ := by
    ext w
    exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_univ _⟩⟩
  rw [hfilt] at h
  rw [h]
  simp [wordProj]

private lemma noncommProd_map_emb {α β γ : Type*} [Monoid β]
    (K : Finset α) (e : α ↪ γ) (f : γ → β)
    (comm_map : (↑(K.map e) : Set γ).Pairwise (Function.onFun Commute f))
    (comm : (K : Set α).Pairwise (Function.onFun Commute (f ∘ e))) :
    (K.map e).noncommProd f comm_map = K.noncommProd (f ∘ e) comm := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    have h1 : (∅ : Finset γ).noncommProd f
          (fun _ h _ _ _ ↦ (Finset.notMem_empty _ h).elim) = 1 :=
      Finset.noncommProd_empty f _
    have h2 : (∅ : Finset α).noncommProd (f ∘ e) comm = 1 :=
      Finset.noncommProd_empty (f ∘ e) comm
    exact (Finset.noncommProd_congr (Finset.map_empty e) (fun _ _ ↦ rfl) comm_map).trans
      (h1.trans h2.symm)
  | @insert a s ha ih =>
    have ha_map : e a ∉ s.map e := by simp [ha]
    have h1 : (insert a s).map e = insert (e a) (s.map e) := Finset.map_insert e a s
    calc
      ((insert a s).map e).noncommProd f comm_map
          = (insert (e a) (s.map e)).noncommProd f _ :=
            Finset.noncommProd_congr h1 (fun _ _ ↦ rfl) _
      _ = f (e a) * (s.map e).noncommProd f _ :=
            Finset.noncommProd_insert_of_notMem _ _ _ _ ha_map
      _ = f (e a) * s.noncommProd (f ∘ e) _ := by rw [ih]
      _ = (insert a s).noncommProd (f ∘ e) comm :=
            (Finset.noncommProd_insert_of_notMem s a (f ∘ e) comm ha).symm

private lemma sum_wordProj_filter_finset {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : ℕ → (H →L[ℂ] H)) (hcomm : ∀ i j, Commute (P i) (P j)) :
    ∀ (N : ℕ) (K : Finset (Fin N)) (b : Fin N → Bool),
      (∑ v ∈ Finset.univ.filter (fun v : Fin N → Bool ↦ ∀ i ∈ K, v i = b i),
        wordProj P N v) =
      K.noncommProd (fun i ↦ boolProj P i.1 (b i))
        (fun i _ j _ _ ↦ boolProj_commute P hcomm i.1 j.1 (b i) (b j))
  | 0, K, b => by
    have hK : K = ∅ := Finset.eq_empty_of_forall_notMem fun i ↦ i.elim0
    subst hK
    have h1 : (∅ : Finset (Fin 0)).noncommProd (fun i ↦ boolProj P i.1 (b i))
          (fun i _ j _ _ ↦ boolProj_commute P hcomm i.1 j.1 (b i) (b j)) = 1 :=
      Finset.noncommProd_empty _ _
    rw [h1]
    simp [wordProj]
  | N + 1, K, b => by
    classical
    let K' : Finset (Fin N) := K.preimage Fin.castSucc (Fin.castSucc_injective N).injOn
    let fEmb : Fin N ↪ Fin (N + 1) := ⟨Fin.castSucc, Fin.castSucc_injective N⟩
    rw [Finset.sum_filter]
    rw [← Fintype.sum_equiv (snocEquiv N)
      (fun p ↦ if ∀ i ∈ K, snocEquiv N p i = b i then wordProj P (N + 1) (snocEquiv N p) else 0)
      (fun v ↦ if ∀ i ∈ K, v i = b i then wordProj P (N + 1) v else 0)
      (fun _ ↦ rfl)]
    simp_rw [snocEquiv_apply, wordProj_snoc]
    have h_iff : ∀ (w : Fin N → Bool) (c : Bool),
        (∀ i ∈ K, snocBool w c i = b i) ↔
        ((Fin.last N ∈ K → c = b (Fin.last N)) ∧ ∀ j ∈ K', w j = b j.castSucc) := by
      intro w c
      constructor
      · intro h
        refine ⟨fun hlast ↦ ?_, fun j hj ↦ ?_⟩
        · have h1 := h (Fin.last N) hlast
          rwa [snocBool_last] at h1
        · have hjK : j.castSucc ∈ K := Finset.mem_preimage.mp hj
          have h1 := h j.castSucc hjK
          rwa [snocBool_castSucc] at h1
      · rintro ⟨hc, hw⟩ i hi
        revert hi
        refine Fin.lastCases ?_ ?_ i
        · intro hlast
          rw [snocBool_last]
          exact hc hlast
        · intro j hjK
          rw [snocBool_castSucc]
          exact hw j (Finset.mem_preimage.mpr hjK)
    simp_rw [h_iff]
    rw [Fintype.sum_prod_type]
    by_cases hlast : Fin.last N ∈ K
    · have h_inner : ∀ w : Fin N → Bool,
          (∑ c : Bool,
            if ((Fin.last N ∈ K → c = b (Fin.last N)) ∧ ∀ j ∈ K', w j = b j.castSucc) then
              wordProj P N w * boolProj P N c
            else 0) =
          if (∀ j ∈ K', w j = b j.castSucc) then
            wordProj P N w * boolProj P N (b (Fin.last N))
          else 0 := by
        intro w
        by_cases hw : ∀ j ∈ K', w j = b j.castSucc
        · cases hb : b (Fin.last N) <;> simp [hlast]
        · simp [hw]
      simp_rw [h_inner]
      have h_pull :
          (∑ w : Fin N → Bool,
            if (∀ j ∈ K', w j = b j.castSucc) then
              wordProj P N w * boolProj P N (b (Fin.last N))
            else 0) =
          (∑ w : Fin N → Bool,
            if (∀ j ∈ K', w j = b j.castSucc) then wordProj P N w else 0) *
            boolProj P N (b (Fin.last N)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        split_ifs <;> simp
      rw [h_pull, ← Finset.sum_filter,
        sum_wordProj_filter_finset P hcomm N K' (fun j ↦ b j.castSucc)]
      have hK_eq : insert (Fin.last N) (K'.map fEmb) = K := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [hlast, fEmb]
        · intro j
          simp [K', fEmb]
      have hnot_mem : Fin.last N ∉ K'.map fEmb := by simp [fEmb]
      have hcomm_map : (↑(K'.map fEmb) : Set (Fin (N + 1))).Pairwise
          (Function.onFun Commute fun i ↦ boolProj P i.1 (b i)) :=
        fun i _ j _ _ ↦ boolProj_commute P hcomm i.1 j.1 (b i) (b j)
      have hcomm_ins : (↑(insert (Fin.last N) (K'.map fEmb)) : Set (Fin (N + 1))).Pairwise
          (Function.onFun Commute fun i ↦ boolProj P i.1 (b i)) :=
        fun i _ j _ _ ↦ boolProj_commute P hcomm i.1 j.1 (b i) (b j)
      have hmap_eq : K'.noncommProd (fun j ↦ boolProj P j.1 (b j.castSucc))
            (fun i _ j _ _ ↦ boolProj_commute P hcomm i.1 j.1 (b i.castSucc) (b j.castSucc)) =
          (K'.map fEmb).noncommProd (fun i ↦ boolProj P i.1 (b i)) hcomm_map :=
        (noncommProd_map_emb K' fEmb (fun i ↦ boolProj P i.1 (b i)) hcomm_map _).symm
      have hins_eq : (insert (Fin.last N) (K'.map fEmb)).noncommProd
            (fun i ↦ boolProj P i.1 (b i)) hcomm_ins =
          (K'.map fEmb).noncommProd (fun i ↦ boolProj P i.1 (b i))
            (hcomm_ins.mono fun _ ↦ Finset.mem_insert_of_mem) * boolProj P N (b (Fin.last N)) :=
        Finset.noncommProd_insert_of_notMem' (K'.map fEmb) (Fin.last N)
          (fun i ↦ boolProj P i.1 (b i)) hcomm_ins hnot_mem
      have hcongr_eq : (insert (Fin.last N) (K'.map fEmb)).noncommProd
            (fun i ↦ boolProj P i.1 (b i)) hcomm_ins =
          K.noncommProd (fun i ↦ boolProj P i.1 (b i))
            (fun i _ j _ _ ↦ boolProj_commute P hcomm i.1 j.1 (b i) (b j)) :=
        Finset.noncommProd_congr hK_eq (fun _ _ ↦ rfl) hcomm_ins
      calc
        K'.noncommProd (fun j ↦ boolProj P j.1 (b j.castSucc)) _ *
            boolProj P N (b (Fin.last N))
            = (K'.map fEmb).noncommProd (fun i ↦ boolProj P i.1 (b i)) hcomm_map *
                boolProj P N (b (Fin.last N)) := by rw [hmap_eq]
        _ = (insert (Fin.last N) (K'.map fEmb)).noncommProd
              (fun i ↦ boolProj P i.1 (b i)) hcomm_ins := hins_eq.symm
        _ = K.noncommProd (fun i ↦ boolProj P i.1 (b i)) _ := hcongr_eq
    · have h_inner : ∀ w : Fin N → Bool,
          (∑ c : Bool,
            if ((Fin.last N ∈ K → c = b (Fin.last N)) ∧ ∀ j ∈ K', w j = b j.castSucc) then
              wordProj P N w * boolProj P N c
            else 0) =
          if (∀ j ∈ K', w j = b j.castSucc) then wordProj P N w else 0 := by
        intro w
        by_cases hw : ∀ j ∈ K', w j = b j.castSucc
        · simp [hlast, ← mul_add, boolProj_add]
        · simp [hw]
      simp_rw [h_inner, ← Finset.sum_filter,
        sum_wordProj_filter_finset P hcomm N K' (fun j ↦ b j.castSucc)]
      have hK_eq : K'.map fEmb = K := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [hlast, fEmb]
        · intro j
          simp [K', fEmb]
      have hcomm_map : (↑(K'.map fEmb) : Set (Fin (N + 1))).Pairwise
          (Function.onFun Commute fun i ↦ boolProj P i.1 (b i)) :=
        fun i _ j _ _ ↦ boolProj_commute P hcomm i.1 j.1 (b i) (b j)
      have hmap_eq : K'.noncommProd (fun j ↦ boolProj P j.1 (b j.castSucc))
            (fun i _ j _ _ ↦ boolProj_commute P hcomm i.1 j.1 (b i.castSucc) (b j.castSucc)) =
          (K'.map fEmb).noncommProd (fun i ↦ boolProj P i.1 (b i)) hcomm_map :=
        (noncommProd_map_emb K' fEmb (fun i ↦ boolProj P i.1 (b i)) hcomm_map _).symm
      calc
        K'.noncommProd (fun j ↦ boolProj P j.1 (b j.castSucc)) _
            = (K'.map fEmb).noncommProd (fun i ↦ boolProj P i.1 (b i)) hcomm_map := hmap_eq
        _ = K.noncommProd (fun i ↦ boolProj P i.1 (b i)) _ :=
              Finset.noncommProd_congr hK_eq (fun _ _ ↦ rfl) hcomm_map

private noncomputable def finsetProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : ℕ → (H →L[ℂ] H)) (N : ℕ) (S : Finset (Fin N → Bool)) : H →L[ℂ] H :=
  ∑ v ∈ S, wordProj P N v

private lemma finsetProj_ext {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : ℕ → (H →L[ℂ] H)) {N M : ℕ} {S : Finset (Fin N → Bool)} {T : Finset (Fin M → Bool)}
    (h_eq : {ω : ℕ → Bool | (fun i : Fin N ↦ ω i) ∈ S} =
      {ω : ℕ → Bool | (fun i : Fin M ↦ ω i) ∈ T}) :
    finsetProj P N S = finsetProj P M T := by
  classical
  let K : ℕ := max N M
  let S' : Finset (Fin K → Bool) := Finset.univ.filter
    (fun w : Fin K → Bool ↦ (fun i : Fin N ↦ w (i.castLE (le_max_left N M))) ∈ S)
  let T' : Finset (Fin K → Bool) := Finset.univ.filter
    (fun w : Fin K → Bool ↦ (fun i : Fin M ↦ w (i.castLE (le_max_right N M))) ∈ T)
  have hS'T' : S' = T' := by
    ext w
    simp only [S', T', Finset.mem_filter, Finset.mem_univ, true_and]
    have hmem : extendZero w ∈ {ω : ℕ → Bool | (fun i : Fin N ↦ ω i) ∈ S} ↔
        extendZero w ∈ {ω : ℕ → Bool | (fun i : Fin M ↦ ω i) ∈ T} := by
      rw [h_eq]
    have h1 : (fun i : Fin N ↦ extendZero w i.1) =
        fun i : Fin N ↦ w (i.castLE (le_max_left N M)) := by
      ext i
      exact extendZero_apply w (i.castLE (le_max_left N M))
    have h2 : (fun i : Fin M ↦ extendZero w i.1) =
        fun i : Fin M ↦ w (i.castLE (le_max_right N M)) := by
      ext i
      exact extendZero_apply w (i.castLE (le_max_right N M))
    simpa [h1, h2] using hmem
  calc
    finsetProj P N S = finsetProj P K S' :=
      (sum_wordProj_filter_le P S K (le_max_left N M)).symm
    _ = finsetProj P K T' := by rw [hS'T']
    _ = finsetProj P M T := sum_wordProj_filter_le P T K (le_max_right N M)

private lemma finsetProj_isSelfAdjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P : ℕ → (H →L[ℂ] H)) (hcomm : ∀ i j, Commute (P i) (P j))
    (hsa : ∀ i, IsSelfAdjoint (P i)) (N : ℕ) (S : Finset (Fin N → Bool)) :
    IsSelfAdjoint (finsetProj P N S) := by
  change IsSelfAdjoint (∑ v ∈ S, wordProj P N v)
  rw [IsSelfAdjoint, star_sum]
  exact Finset.sum_congr rfl fun v _ ↦ (wordProj_isSelfAdjoint P hcomm hsa N v).star_eq

private lemma finsetProj_mul_disjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : ℕ → (H →L[ℂ] H)) (hcomm : ∀ i j, Commute (P i) (P j))
    (hidem : ∀ i, P i * P i = P i) {N : ℕ} {S₁ S₂ : Finset (Fin N → Bool)}
    (hdisj : Disjoint S₁ S₂) :
    finsetProj P N S₁ * finsetProj P N S₂ = 0 := by
  rw [finsetProj, finsetProj, Finset.sum_mul]
  refine Finset.sum_eq_zero fun v₁ hv₁ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun v₂ hv₂ ↦ wordProj_mul_ne P hcomm hidem N ?_
  exact fun heq ↦ Finset.disjoint_left.mp hdisj hv₁ (heq ▸ hv₂)

private lemma norm_add_sq_of_orthogonal_proj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A B : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hAB : A * B = 0) (g : H) :
    ‖(A + B) g‖ ^ 2 = ‖A g‖ ^ 2 + ‖B g‖ ^ 2 := by
  have h_inner : inner ℂ (A g) (B g) = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right A g (B g), hA.adjoint_eq]
    have h0 : A (B g) = 0 := by
      change (A * B) g = 0
      rw [hAB, zero_apply]
    rw [h0, inner_zero_right]
  have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (A g) (B g) h_inner
  simpa [sq, add_apply] using hsq

private lemma measurableSpace_pi_bool_eq_generateFrom_clopen :
    (MeasurableSpace.pi : MeasurableSpace (ℕ → Bool)) =
      MeasurableSpace.generateFrom (clopenSetAlgebra (ℕ → Bool)) := by
  apply le_antisymm
  · rw [MeasurableSpace.pi_eq_generateFrom_projections]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨i, u, _, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom ?_
    exact (isClopen_discrete u).preimage (continuous_apply i)
  · refine MeasurableSpace.generateFrom_le ?_
    intro s hs
    rcases exists_finset_cylinders_of_isClopen hs with ⟨N, S, rfl⟩
    have heq : {ω : ℕ → Bool | (fun i : Fin N ↦ ω i) ∈ S} =
        ⋃ v ∈ S, ⋂ i : Fin N, Function.eval i.1 ⁻¹' ({v i} : Set Bool) := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, mem_preimage, mem_singleton_iff,
        Function.eval]
      exact ⟨fun h ↦ ⟨_, h, fun _ ↦ rfl⟩,
        fun ⟨v, hv, h⟩ ↦ by have hv' : (fun i : Fin N ↦ ω i.1) = v := funext h; rwa [hv']⟩
    rw [heq]
    refine Finset.measurableSet_biUnion S fun v _ ↦ MeasurableSet.iInter fun i ↦ ?_
    exact (measurableSet_singleton (v i)).preimage (measurable_pi_apply i.1)

private noncomputable def clopenProjVal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (P : ℕ → (H →L[ℂ] H)) (g : H) (s : Set (ℕ → Bool)) : ℝ≥0∞ :=
  @dite ℝ≥0∞ (IsClopen s) (Classical.propDecidable _)
    (fun hs ↦
      let N := Classical.choose (exists_finset_cylinders_of_isClopen hs)
      let S := Classical.choose (Classical.choose_spec (exists_finset_cylinders_of_isClopen hs))
      ENNReal.ofReal (‖finsetProj P N S g‖ ^ 2))
    (fun _ ↦ 0)

private lemma clopenProjVal_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : ℕ → (H →L[ℂ] H)) (g : H) {s : Set (ℕ → Bool)} (hs : IsClopen s)
    {N : ℕ} {S : Finset (Fin N → Bool)}
    (hrep : s = {ω : ℕ → Bool | (fun i : Fin N ↦ ω i) ∈ S}) :
    clopenProjVal P g s = ENNReal.ofReal (‖finsetProj P N S g‖ ^ 2) := by
  classical
  dsimp only [clopenProjVal]
  split_ifs
  let N₀ := Classical.choose (exists_finset_cylinders_of_isClopen hs)
  let S₀ := Classical.choose (Classical.choose_spec (exists_finset_cylinders_of_isClopen hs))
  have hrep₀ : s = {ω : ℕ → Bool | (fun i : Fin N₀ ↦ ω i) ∈ S₀} :=
    Classical.choose_spec (Classical.choose_spec (exists_finset_cylinders_of_isClopen hs))
  have hproj := finsetProj_ext P (hrep₀.symm.trans hrep)
  change ENNReal.ofReal (‖finsetProj P N₀ S₀ g‖ ^ 2) = ENNReal.ofReal (‖finsetProj P N S g‖ ^ 2)
  rw [hproj]

/-- Given a pairwise commuting family `P : ℕ → (H →L[ℂ] H)` of self-adjoint idempotent operators on
a complex Hilbert space `H` and a vector `g : H`, there exists a finite Borel measure `ν` on
`ℕ → Bool` matching `‖g‖²` on `univ`, `‖P n g‖²` on single-coordinate cylinders, zero on
subspace-implication triples, and `‖(∏_{i ∈ F} P i) g‖²` on finite intersections of cylinders. -/
theorem exists_clopenProjectionMeasure {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P : ℕ → (H →L[ℂ] H)) (hcomm : ∀ i j, Commute (P i) (P j))
    (hidem : ∀ i, P i * P i = P i) (hsa : ∀ i, IsSelfAdjoint (P i)) (g : H) :
    ∃ ν : MeasureTheory.Measure (ℕ → Bool),
      ν Set.univ = ENNReal.ofReal (‖g‖ ^ 2) ∧
      (∀ n : ℕ, ν {ω | ω n = true} = ENNReal.ofReal (‖P n g‖ ^ 2)) ∧
      (∀ n₁ n₂ n₃ : ℕ, (∀ h : H, P n₁ h = h → P n₂ h = h → P n₃ h = h) →
        ν {ω | ω n₁ = true ∧ ω n₂ = true ∧ ω n₃ = false} = 0) ∧
      (∀ F : Finset ℕ,
        ν (⋂ i ∈ F, {ω | ω i = true}) =
          ENNReal.ofReal (‖F.noncommProd P (fun i _ j _ _ ↦ hcomm i j) g‖ ^ 2)) := by
  classical
  let 𝒜 := clopenSetAlgebra (ℕ → Bool)
  have h𝒜 : IsSetAlgebra 𝒜 := isSetAlgebra_clopenSetAlgebra (ℕ → Bool)
  have hm_empty : clopenProjVal P g ∅ = 0 := by
    have hrep : (∅ : Set (ℕ → Bool)) =
        {ω : ℕ → Bool | (fun i : Fin 0 ↦ ω i) ∈ (∅ : Finset (Fin 0 → Bool))} := by
      ext ω
      simp
    rw [clopenProjVal_eq P g isClopen_empty hrep]
    simp [finsetProj]
  have hm_add : ∀ {s t : Set (ℕ → Bool)}, s ∈ 𝒜 → t ∈ 𝒜 → Disjoint s t →
      clopenProjVal P g (s ∪ t) = clopenProjVal P g s + clopenProjVal P g t := by
    intro s t hs ht hdisj
    rcases exists_finset_cylinders_of_isClopen hs with ⟨N₁, S₁, hs_rep⟩
    rcases exists_finset_cylinders_of_isClopen ht with ⟨N₂, S₂, ht_rep⟩
    let N := max N₁ N₂
    let T₁ : Finset (Fin N → Bool) := Finset.univ.filter
      (fun w ↦ (fun i : Fin N₁ ↦ w (i.castLE (le_max_left N₁ N₂))) ∈ S₁)
    let T₂ : Finset (Fin N → Bool) := Finset.univ.filter
      (fun w ↦ (fun i : Fin N₂ ↦ w (i.castLE (le_max_right N₁ N₂))) ∈ S₂)
    have hs_eq : s = {ω : ℕ → Bool | (fun i : Fin N ↦ ω i) ∈ T₁} := by
      rw [hs_rep]
      ext ω
      simp [T₁]
    have ht_eq : t = {ω : ℕ → Bool | (fun i : Fin N ↦ ω i) ∈ T₂} := by
      rw [ht_rep]
      ext ω
      simp [T₂]
    have hdisjT : Disjoint T₁ T₂ := by
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      have hex₁ : extendZero w ∈ {ω : ℕ → Bool | (fun i : Fin N ↦ ω i) ∈ T₁} := by
        simpa [extendZero_apply] using hw₁
      have hex₂ : extendZero w ∈ {ω : ℕ → Bool | (fun i : Fin N ↦ ω i) ∈ T₂} := by
        simpa [extendZero_apply] using hw₂
      rw [← hs_eq] at hex₁
      rw [← ht_eq] at hex₂
      exact Set.disjoint_left.mp hdisj hex₁ hex₂
    have hunion_eq : s ∪ t = {ω : ℕ → Bool | (fun i : Fin N ↦ ω i) ∈ T₁ ∪ T₂} := by
      rw [hs_eq, ht_eq]
      ext ω
      simp
    rw [clopenProjVal_eq P g (hs.union ht) hunion_eq,
      clopenProjVal_eq P g hs hs_eq, clopenProjVal_eq P g ht ht_eq]
    have hproj_union : finsetProj P N (T₁ ∪ T₂) = finsetProj P N T₁ + finsetProj P N T₂ := by
      simp only [finsetProj]
      exact Finset.sum_union hdisjT
    have hnorm : ‖finsetProj P N (T₁ ∪ T₂) g‖ ^ 2 =
        ‖finsetProj P N T₁ g‖ ^ 2 + ‖finsetProj P N T₂ g‖ ^ 2 := by
      rw [hproj_union]
      exact norm_add_sq_of_orthogonal_proj
        (finsetProj_isSelfAdjoint P hcomm hsa N T₁)
        (finsetProj_mul_disjoint P hcomm hidem hdisjT) g
    rw [hnorm, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  let m : AddContent ℝ≥0∞ 𝒜 := h𝒜.isSetRing.addContent_of_union (clopenProjVal P g) hm_empty hm_add
  have hm_sigma : m.IsSigmaSubadditive := by
    intro f hf hf_union
    have hs_comp : IsCompact (⋃ i, f i) := (hf_union.isClosed).isCompact
    rcases hs_comp.elim_finite_subcover f (fun i ↦ (hf i).isOpen) (Subset.refl _) with ⟨t, ht⟩
    have heq : (⋃ i, f i) = ⋃ i ∈ t, f i := by
      apply Subset.antisymm ht
      exact iUnion₂_subset fun i _ ↦ subset_iUnion f i
    calc
      m (⋃ i, f i) = m (⋃ i ∈ t, f i) := by rw [heq]
      _ ≤ ∑ i ∈ t, m (f i) := addContent_biUnion_le h𝒜.isSetRing fun i _ ↦ hf i
      _ ≤ ∑' i, m (f i) := sum_le_tsum t
  let ν : MeasureTheory.Measure (ℕ → Bool) :=
    m.measure h𝒜.isSetRing.isSetSemiring measurableSpace_pi_bool_eq_generateFrom_clopen.le hm_sigma
  have hν_eq : ∀ {s : Set (ℕ → Bool)}, IsClopen s → ν s = clopenProjVal P g s := by
    intro s hs
    exact m.measure_eq h𝒜.isSetRing.isSetSemiring measurableSpace_pi_bool_eq_generateFrom_clopen
      hm_sigma hs
  refine ⟨ν, ?_, ?_, ?_, ?_⟩
  · have huniv_rep : (Set.univ : Set (ℕ → Bool)) =
        {ω : ℕ → Bool | (fun i : Fin 0 ↦ ω i) ∈ (Finset.univ : Finset (Fin 0 → Bool))} := by
      ext ω
      simp only [mem_ofPred_eq, mem_univ, Finset.mem_univ]
    rw [hν_eq isClopen_univ, clopenProjVal_eq P g isClopen_univ huniv_rep]
    have h_id : finsetProj P 0 (Finset.univ : Finset (Fin 0 → Bool)) = 1 :=
      sum_wordProj_eq_one P 0
    rw [h_id]
    simp
  · intro n
    have hn_clopen : IsClopen {ω : ℕ → Bool | ω n = true} :=
      (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply n)
    let S : Finset (Fin (n + 1) → Bool) :=
      Finset.univ.filter (fun v : Fin (n + 1) → Bool ↦ ∀ i ∈ ({Fin.last n} : Finset (Fin (n + 1))),
        v i = true)
    have hrep : {ω : ℕ → Bool | ω n = true} =
        {ω : ℕ → Bool | (fun i : Fin (n + 1) ↦ ω i) ∈ S} := by
      ext ω
      simp [S, Fin.last]
    rw [hν_eq hn_clopen, clopenProjVal_eq P g hn_clopen hrep]
    have hproj : finsetProj P (n + 1) S = P n := by
      change (∑ v ∈ S, wordProj P (n + 1) v) = P n
      rw [sum_wordProj_filter_finset P hcomm (n + 1) {Fin.last n} (fun _ ↦ true)]
      simp [boolProj_true]
    rw [hproj]
  · intro n₁ n₂ n₃ hsub
    have h_clopen : IsClopen {ω : ℕ → Bool | ω n₁ = true ∧ ω n₂ = true ∧ ω n₃ = false} := by
      have h1 : IsClopen {ω : ℕ → Bool | ω n₁ = true} :=
        (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply n₁)
      have h2 : IsClopen {ω : ℕ → Bool | ω n₂ = true} :=
        (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply n₂)
      have h3 : IsClopen {ω : ℕ → Bool | ω n₃ = false} :=
        (isClopen_discrete ({false} : Set Bool)).preimage (continuous_apply n₃)
      exact h1.inter (h2.inter h3)
    let N := max n₁ (max n₂ n₃) + 1
    have hn₁ : n₁ < N := Nat.lt_succ_of_le (le_max_left _ _)
    have hn₂ : n₂ < N := Nat.lt_succ_of_le (le_trans (le_max_left _ _) (le_max_right _ _))
    have hn₃ : n₃ < N := Nat.lt_succ_of_le (le_trans (le_max_right _ _) (le_max_right _ _))
    let S : Finset (Fin N → Bool) := Finset.univ.filter
      (fun v : Fin N → Bool ↦ v ⟨n₁, hn₁⟩ = true ∧ v ⟨n₂, hn₂⟩ = true ∧ v ⟨n₃, hn₃⟩ = false)
    have hrep : {ω : ℕ → Bool | ω n₁ = true ∧ ω n₂ = true ∧ ω n₃ = false} =
        {ω : ℕ → Bool | (fun i : Fin N ↦ ω i) ∈ S} := by
      ext ω
      simp [S]
    rw [hν_eq h_clopen, clopenProjVal_eq P g h_clopen hrep]
    let Q := P n₁ * P n₂ * (1 - P n₃)
    have hQ_fix : ∀ v ∈ S, Q * wordProj P N v = wordProj P N v := by
      intro v hv
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have h1 : boolProj P n₁ true * wordProj P N v = wordProj P N v := by
        simpa [← hv.1] using boolProj_mul_wordProj_of_eq P hcomm hidem N v ⟨n₁, hn₁⟩
      have h2 : boolProj P n₂ true * wordProj P N v = wordProj P N v := by
        simpa [← hv.2.1] using boolProj_mul_wordProj_of_eq P hcomm hidem N v ⟨n₂, hn₂⟩
      have h3 : boolProj P n₃ false * wordProj P N v = wordProj P N v := by
        simpa [← hv.2.2] using boolProj_mul_wordProj_of_eq P hcomm hidem N v ⟨n₃, hn₃⟩
      change P n₁ * P n₂ * (1 - P n₃) * wordProj P N v = wordProj P N v
      rw [mul_assoc, ← boolProj_false P n₃, h3, mul_assoc, ← boolProj_true P n₂, h2,
        ← boolProj_true P n₁, h1]
    have hQ_finset : finsetProj P N S = finsetProj P N S * Q := by
      have h_mul : Q * finsetProj P N S = finsetProj P N S := by
        simp only [finsetProj, Finset.mul_sum]
        exact Finset.sum_congr rfl hQ_fix
      have hcomm_Q : Commute Q (finsetProj P N S) := by
        simp only [finsetProj]
        refine Commute.sum_right _ _ _ fun v _ ↦ ?_
        have c1 := (wordProj_commute_boolProj P hcomm N v n₁ true).symm
        have c2 := (wordProj_commute_boolProj P hcomm N v n₂ true).symm
        have c3 := (wordProj_commute_boolProj P hcomm N v n₃ false).symm
        exact (c1.mul_left c2).mul_left c3
      rw [← hcomm_Q.eq, h_mul]
    have hQg : Q g = 0 := by
      let w : H := Q g
      have hw₁ : P n₁ w = w := by
        change (P n₁ * (P n₁ * P n₂ * (1 - P n₃))) g = w
        rw [← mul_assoc, ← mul_assoc, hidem n₁]
      have hw₂ : P n₂ w = w := by
        change (P n₂ * (P n₁ * P n₂ * (1 - P n₃))) g = w
        have hc := hcomm n₂ n₁
        rw [← mul_assoc, ← mul_assoc, hc.eq, mul_assoc (P n₁) (P n₂) (P n₂), hidem n₂]
      have hw₃ : P n₃ w = w := hsub w hw₁ hw₂
      have h13 : (1 - P n₃) w = 0 := by
        simp [sub_apply, hw₃]
      have hQ_idem : (1 - P n₃) * Q = Q := by
        have hc1 := (Commute.one_left (P n₁)).sub_left (hcomm n₃ n₁)
        have hc2 := (Commute.one_left (P n₂)).sub_left (hcomm n₃ n₂)
        have hc12 : Commute (1 - P n₃) (P n₁ * P n₂) := hc1.mul_right hc2
        have h3idem : (1 - P n₃) * (1 - P n₃) = 1 - P n₃ :=
          boolProj_mul_self P hidem n₃ false
        calc
          (1 - P n₃) * (P n₁ * P n₂ * (1 - P n₃))
              = (P n₁ * P n₂) * ((1 - P n₃) * (1 - P n₃)) := by
                rw [← mul_assoc, hc12.eq, mul_assoc]
          _ = P n₁ * P n₂ * (1 - P n₃) := by rw [h3idem]
      change w = 0
      calc
        w = ((1 - P n₃) * Q) g := by rw [hQ_idem]
        _ = (1 - P n₃) w := rfl
        _ = 0 := h13
    have hzero : finsetProj P N S g = 0 := by
      calc
        finsetProj P N S g = (finsetProj P N S * Q) g := by rw [← hQ_finset]
        _ = finsetProj P N S (Q g) := rfl
        _ = finsetProj P N S 0 := by rw [hQg]
        _ = 0 := map_zero _
    rw [hzero, norm_zero, sq, mul_zero, ENNReal.ofReal_zero]
  · intro F
    have hF_clopen : IsClopen (⋂ i ∈ F, {ω : ℕ → Bool | ω i = true}) := by
      induction F using Finset.induction_on with
      | empty => simp [isClopen_univ]
      | @insert a s _ ih =>
        rw [Finset.set_biInter_insert]
        exact ((isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply a)).inter ih
    let N := F.sup (· + 1)
    let K : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.1 ∈ F
    let S : Finset (Fin N → Bool) := Finset.univ.filter fun v : Fin N → Bool ↦ ∀ i ∈ K, v i = true
    have hrep : (⋂ i ∈ F, {ω : ℕ → Bool | ω i = true}) =
        {ω : ℕ → Bool | (fun i : Fin N ↦ ω i) ∈ S} := by
      ext ω
      simp only [mem_iInter, mem_ofPred_eq, S, K, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h i hiF
        exact h i.1 hiF
      · intro h i hiF
        have hiN : i < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Finset.le_sup (f :=
          (· + 1)) hiF)
        exact h ⟨i, hiN⟩ hiF
    rw [hν_eq hF_clopen, clopenProjVal_eq P g hF_clopen hrep]
    have hK_map : K.map ⟨Fin.val, Fin.val_injective⟩ = F := by
      ext i
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, K]
      constructor
      · rintro ⟨j, hjF, rfl⟩
        exact hjF
      · intro hiF
        have hiN : i < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Finset.le_sup (f :=
          (· + 1)) hiF)
        exact ⟨⟨i, hiN⟩, hiF, rfl⟩
    let eVal : Fin N ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
    have hproj : finsetProj P N S = F.noncommProd P (fun i _ j _ _ ↦ hcomm i j) := by
      have h1 : (K.map eVal).noncommProd P (fun i _ j _ _ ↦ hcomm i j) =
          K.noncommProd (fun i ↦ P i.1) (fun i _ j _ _ ↦ hcomm i.1 j.1) :=
        noncommProd_map_emb K eVal P _ _
      have h2 : (K.map eVal).noncommProd P (fun i _ j _ _ ↦ hcomm i j) =
          F.noncommProd P (fun i _ j _ _ ↦ hcomm i j) :=
        Finset.noncommProd_congr hK_map (fun _ _ ↦ rfl) _
      calc
        finsetProj P N S = ∑ v ∈ S, wordProj P N v := rfl
        _ = K.noncommProd (fun i ↦ boolProj P i.1 true)
              (fun i _ j _ _ ↦ boolProj_commute P hcomm i.1 j.1 true true) :=
            sum_wordProj_filter_finset P hcomm N K (fun _ ↦ true)
        _ = K.noncommProd (fun i ↦ P i.1) (fun i _ j _ _ ↦ hcomm i.1 j.1) := rfl
        _ = (K.map eVal).noncommProd P (fun i _ j _ _ ↦ hcomm i j) := h1.symm
        _ = F.noncommProd P (fun i _ j _ _ ↦ hcomm i j) := h2
    rw [hproj]

end ProjectionMeasure

section UltrafilterVanishing

private lemma noncommProd_commute_of_mem_range {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ι : Type*} (s : Finset ι) (P : ι → (H →L[ℂ] H))
    (hcomm : ∀ i j, Commute (P i) (P j)) (k : ι) :
    Commute (P k) (s.noncommProd P fun i _ j _ _ ↦ hcomm i j) :=
  Finset.noncommProd_commute s P _ (P k) fun i _ ↦ hcomm k i

private lemma noncommProd_isSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*} (s : Finset ι)
    (P : ι → (H →L[ℂ] H)) (hcomm : ∀ i j, Commute (P i) (P j))
    (hsa : ∀ i, IsSelfAdjoint (P i)) :
    IsSelfAdjoint (s.noncommProd P fun i _ j _ _ ↦ hcomm i j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (∅ : Finset ι).noncommProd P (fun i _ j _ _ ↦ hcomm i j) = 1 :=
      Finset.noncommProd_empty P _
    rw [h0]
    exact IsSelfAdjoint.one _
  | @insert a s ha ih =>
    have hins := Finset.noncommProd_insert_of_notMem s a P (fun i _ j _ _ ↦ hcomm i j) ha
    rw [hins]
    exact isSelfAdjoint_mul_of_commute (hsa a) ih
      (noncommProd_commute_of_mem_range s P hcomm a)

private lemma noncommProd_idem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} (s : Finset ι) (P : ι → (H →L[ℂ] H)) (hcomm : ∀ i j, Commute (P i) (P j))
    (hidem : ∀ i, P i * P i = P i) :
    let Q := s.noncommProd P fun i _ j _ _ ↦ hcomm i j
    Q * Q = Q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    dsimp only
    have h0 : (∅ : Finset ι).noncommProd P (fun i _ j _ _ ↦ hcomm i j) = 1 :=
      Finset.noncommProd_empty P _
    rw [h0, mul_one]
  | @insert a s ha ih =>
    dsimp only
    have hins := Finset.noncommProd_insert_of_notMem s a P (fun i _ j _ _ ↦ hcomm i j) ha
    rw [hins]
    let B := s.noncommProd P fun i _ j _ _ ↦ hcomm i j
    have hc : Commute (P a) B := noncommProd_commute_of_mem_range s P hcomm a
    calc
      (P a * B) * (P a * B) = (P a * P a) * (B * B) := by
        rw [mul_assoc, ← mul_assoc B (P a) B, hc.symm.eq, mul_assoc, ← mul_assoc]
      _ = P a * B := by rw [hidem a, ih]

private lemma noncommProd_mul_self_of_mem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ι : Type*} (s : Finset ι)
    (P : ι → (H →L[ℂ] H)) (hcomm : ∀ i j, Commute (P i) (P j))
    (hidem : ∀ i, P i * P i = P i) {a : ι} (ha : a ∈ s) :
    P a * (s.noncommProd P fun i _ j _ _ ↦ hcomm i j) =
      s.noncommProd P fun i _ j _ _ ↦ hcomm i j := by
  classical
  have hmul := Finset.mul_noncommProd_erase s ha P (fun i _ j _ _ ↦ hcomm i j)
  rw [← hmul, ← mul_assoc, hidem a]

/-- If `Λ` is isomorphic to `Fin M → ℤ`, `P : Λ → (H →L[ℂ] H)` is a commuting family of
orthogonal projections satisfying `P 0 = 1` and the subgroup-invariance property
`P s₁ h = h → P s₂ h = h → P (s₁ - s₂) h = h`, and `g` is orthogonal to the closed linear span
of vectors ultrafilter-frequently fixed by `P (f δ)`, then `‖P (f δ) g‖ → 0` along `q`. -/
theorem tendsto_proj_norm_zero_of_orthogonal_subgroupSpan
    {α Λ H : Type*} [AddCommGroup Λ] {M : ℕ} (eΛ : Λ ≃+ (Fin M → ℤ))
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : Λ → (H →L[ℂ] H)) (h0 : P 0 = 1) (hcomm : ∀ s₁ s₂, Commute (P s₁) (P s₂))
    (hidem : ∀ s, P s * P s = P s) (hsa : ∀ s, IsSelfAdjoint (P s))
    (hsub : ∀ s₁ s₂ h, P s₁ h = h → P s₂ h = h → P (s₁ - s₂) h = h)
    (q : Ultrafilter α) (f : α → Λ)
    {g : H} (hg : g ∈ (Submodule.span ℂ {h : H | {δ : α | P (f δ) h =
      h} ∈ q}).topologicalClosureᗮ) :
    Filter.Tendsto (fun δ : α ↦ ‖P (f δ) g‖) q (𝓝 0) := by
  classical
  have : Countable Λ := eΛ.injective.countable
  have : Countable (AddSubgroup Λ) := countable_addSubgroup_of_addEquiv eΛ
  rcases exists_surjective_nat Λ with ⟨e, he⟩
  let idx : Λ → ℕ := fun s ↦ Classical.choose (he s)
  have hidx_spec : ∀ s : Λ, e (idx s) = s := fun s ↦ Classical.choose_spec (he s)
  let P' : ℕ → (H →L[ℂ] H) := fun n ↦ P (e n)
  have hcomm' : ∀ i j, Commute (P' i) (P' j) := fun i j ↦ hcomm (e i) (e j)
  have hidem' : ∀ i, P' i * P' i = P' i := fun i ↦ hidem (e i)
  have hsa' : ∀ i, IsSelfAdjoint (P' i) := fun i ↦ hsa (e i)
  rcases exists_clopenProjectionMeasure P' hcomm' hidem' hsa' g with
    ⟨ν, hν_univ, hν_single, hν_triple, hν_inter⟩
  have hfin : IsFiniteMeasure ν := ⟨by rw [hν_univ]; exact ENNReal.ofReal_lt_top⟩
  let E : AddSubgroup Λ → Set (ℕ → Bool) :=
    fun K ↦ {ω : ℕ → Bool | ∀ s : Λ, ω (idx s) = true ↔ s ∈ K}
  have hE_meas : ∀ K : AddSubgroup Λ, MeasurableSet (E K) := by
    intro K
    have heq : E K = ⋂ s : Λ, {ω : ℕ → Bool | ω (idx s) = decide (s ∈ K)} := by
      ext ω
      simp only [E, mem_iInter, mem_ofPred_eq]
      exact forall_congr' fun s ↦ by cases ω (idx s) <;> simp
    rw [heq]
    exact MeasurableSet.iInter fun s ↦
      (measurableSet_singleton (decide (s ∈ K))).preimage (measurable_pi_apply (idx s))
  have hE_disj : Pairwise (Function.onFun Disjoint E) := by
    intro K₁ K₂ hne
    change Disjoint (E K₁) (E K₂)
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    apply hne
    ext s
    exact (h₁ s).symm.trans (h₂ s)
  let Bad0 : Set (ℕ → Bool) := {ω | ω (idx 0) = false}
  have hBad0_null : ν Bad0 = 0 := by
    have h_univ_split : Bad0 = ({ω : ℕ → Bool | ω (idx 0) = true})ᶜ := by
      ext ω
      simp [Bad0]
    have h_true : ν {ω : ℕ → Bool | ω (idx 0) = true} = ENNReal.ofReal (‖g‖ ^ 2) := by
      rw [hν_single (idx 0)]
      simp [P', hidx_spec 0, h0]
    have h_meas : MeasurableSet {ω : ℕ → Bool | ω (idx 0) = true} :=
      (measurableSet_singleton true).preimage (measurable_pi_apply (idx 0))
    rw [h_univ_split, measure_compl h_meas (measure_ne_top ν _), h_true, hν_univ, tsub_self]
  let Bad1 : Set (ℕ → Bool) :=
    ⋃ p : Λ × Λ, {ω : ℕ →
      Bool | ω (idx p.1) = true ∧ ω (idx p.2) = true ∧ ω (idx (p.1 - p.2)) = false}
  have hBad1_null : ν Bad1 = 0 := by
    refine measure_iUnion_null fun p ↦ ?_
    refine hν_triple (idx p.1) (idx p.2) (idx (p.1 - p.2)) ?_
    intro h h1 h2
    simp only [P', hidx_spec] at h1 h2 ⊢
    exact hsub p.1 p.2 h h1 h2
  have h_compl_sub : (⋃ K : AddSubgroup Λ, E K)ᶜ ⊆ Bad0 ∪ Bad1 := by
    intro ω hω
    by_cases h0ω : ω (idx 0) = false
    · exact Or.inl h0ω
    have h0true : ω (idx 0) = true := Bool.eq_true_of_not_eq_false h0ω
    by_contra hnot1
    have h_sub : ∀ s₁ s₂ : Λ, ω (idx s₁) = true → ω (idx s₂) = true →
        ω (idx (s₁ - s₂)) = true := by
      intro s₁ s₂ hs₁ hs₂
      by_contra hfal
      have hfalse : ω (idx (s₁ - s₂)) = false := Bool.eq_false_iff.mpr hfal
      apply hnot1
      exact Or.inr (mem_iUnion.mpr ⟨(s₁, s₂), hs₁, hs₂, hfalse⟩)
    let K : AddSubgroup Λ :=
      { carrier := {s : Λ | ω (idx s) = true}
        zero_mem' := h0true
        add_mem' := by
          intro a b ha hb
          have hnb : ω (idx (0 - b)) = true := h_sub 0 b h0true hb
          rw [zero_sub] at hnb
          have hab : ω (idx (a - (-b))) = true := h_sub a (-b) ha hnb
          simpa using hab
        neg_mem' := by
          intro a ha
          simpa using h_sub 0 a h0true ha }
    apply hω
    exact mem_iUnion.mpr ⟨K, fun s ↦ Iff.rfl⟩
  have h_compl_null : ν (⋃ K : AddSubgroup Λ, E K)ᶜ = 0 :=
    measure_mono_null h_compl_sub (measure_union_null hBad0_null hBad1_null)
  have h_union_eq_univ : ν (⋃ K : AddSubgroup Λ, E K) = ν Set.univ := by
    have h_meas_union : MeasurableSet (⋃ K : AddSubgroup Λ, E K) :=
      MeasurableSet.iUnion hE_meas
    have := measure_add_measure_compl (μ := ν) h_meas_union
    rw [h_compl_null, add_zero] at this
    exact this
  let μ : AddSubgroup Λ → ℝ≥0∞ := fun K ↦ ν (E K)
  have hμ_sum : ∑' K : AddSubgroup Λ, μ K = ENNReal.ofReal (‖g‖ ^ 2) := by
    rw [← hν_univ, ← h_union_eq_univ, measure_iUnion hE_disj hE_meas]
  have hμ_single : ∀ s : Λ,
      ENNReal.ofReal (‖P s g‖ ^ 2) = ∑' K : AddSubgroup Λ, if s ∈ K then μ K else 0 := by
    intro s
    let A : Set (ℕ → Bool) := {ω | ω (idx s) = true}
    have hA_meas : MeasurableSet A :=
      (measurableSet_singleton true).preimage (measurable_pi_apply (idx s))
    have hA_eq : ν A = ν (A ∩ ⋃ K : AddSubgroup Λ, E K) := by
      apply le_antisymm
      · calc
          ν A ≤ ν ((A ∩ ⋃ K, E K) ∪ (⋃ K, E K)ᶜ) := measure_mono fun ω hω ↦ by
            by_cases h : ω ∈ ⋃ K, E K
            · exact Or.inl ⟨hω, h⟩
            · exact Or.inr h
          _ ≤ ν (A ∩ ⋃ K, E K) + ν (⋃ K, E K)ᶜ := measure_union_le _ _
          _ = ν (A ∩ ⋃ K, E K) := by rw [h_compl_null, add_zero]
      · exact measure_mono Set.inter_subset_left
    have hA_inter : A ∩ ⋃ K : AddSubgroup Λ, E K = ⋃ K : AddSubgroup Λ, A ∩ E K :=
      Set.inter_iUnion _ _
    have hA_disj : Pairwise (Function.onFun Disjoint fun K : AddSubgroup Λ ↦ A ∩ E K) :=
      fun K₁ K₂ hne ↦ (hE_disj hne).mono Set.inter_subset_right Set.inter_subset_right
    have hA_K : ∀ K : AddSubgroup Λ, ν (A ∩ E K) = if s ∈ K then μ K else 0 := by
      intro K
      by_cases hs : s ∈ K
      · have hsubE : E K ⊆ A := fun ω hω ↦ (hω s).mpr hs
        rw [ite_eq_left_iff.mpr fun h ↦ (h hs).elim, Set.inter_eq_right.mpr hsubE]
      · have hdisjE : A ∩ E K = ∅ := by
          ext ω
          simp only [A, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          intro hωA hωE
          exact hs ((hωE s).mp hωA)
        rw [ite_eq_right_iff.mpr fun h ↦ (hs h).elim, hdisjE, measure_empty]
    calc
      ENNReal.ofReal (‖P s g‖ ^ 2) = ν A := by
        rw [hν_single (idx s)]
        simp [P', hidx_spec s]
      _ = ν (⋃ K : AddSubgroup Λ, A ∩ E K) := by rw [hA_eq, hA_inter]
      _ = ∑' K : AddSubgroup Λ, ν (A ∩ E K) :=
        measure_iUnion hA_disj fun K ↦ hA_meas.inter (hE_meas K)
      _ = ∑' K : AddSubgroup Λ, if s ∈ K then μ K else 0 := by simp_rw [hA_K]
  have hμ_vanish : ∀ K : AddSubgroup Λ, {δ : α | f δ ∈ K} ∈ q → μ K = 0 := by
    intro K hKq
    rcases addSubgroup_fg_of_addEquiv eΛ K with ⟨F, hFK⟩
    let Q := (F.image idx).noncommProd P' fun i _ j _ _ ↦ hcomm' i j
    let v : H := Q g
    have hv_fix_F : ∀ s ∈ F, P s v = v := by
      intro s hsF
      have hidx_mem : idx s ∈ F.image idx := Finset.mem_image_of_mem idx hsF
      have hmul := noncommProd_mul_self_of_mem (F.image idx) P' hcomm' hidem' hidx_mem
      have hPs : P s = P' (idx s) := by simp [P', hidx_spec s]
      change P s (Q g) = Q g
      rw [hPs]
      exact congrArg (fun T : H →L[ℂ] H ↦ T g) hmul
    have hv_fix_K : ∀ s ∈ K, P s v = v := by
      let Kv : AddSubgroup Λ :=
        { carrier := {s : Λ | P s v = v}
          zero_mem' := by simp [h0]
          add_mem' := by
            intro a b ha hb
            have hnb : P (0 - b) v = v := hsub 0 b v (by simp [h0]) hb
            rw [zero_sub] at hnb
            simpa using hsub a (-b) v ha hnb
          neg_mem' := by
            intro a ha
            simpa using hsub 0 a v (by simp [h0]) ha }
      have hFKv : K ≤ Kv := by
        rw [← hFK, AddSubgroup.closure_le]
        exact hv_fix_F
      exact fun s hsK ↦ hFKv hsK
    have hv_mem : v ∈ {h : H | {δ : α | P (f δ) h = h} ∈ q} := by
      refine q.mem_of_superset hKq ?_
      intro δ hδ
      exact hv_fix_K (f δ) hδ
    have hv_span : v ∈ (Submodule.span ℂ {h : H | {δ : α | P (f δ) h =
      h} ∈ q}).topologicalClosure :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span hv_mem)
    have h_inner_zero : inner ℂ g v = 0 := (Submodule.mem_orthogonal' _ g).mp hg v hv_span
    have hQ_sa : IsSelfAdjoint Q := noncommProd_isSelfAdjoint (F.image idx) P' hcomm' hsa'
    have hQ_idem : Q * Q = Q := noncommProd_idem (F.image idx) P' hcomm' hidem'
    have hv_norm_sq : ‖v‖ ^ 2 = 0 := by
      have h1 : ‖Q g‖ ^ 2 = Complex.re (inner ℂ ((Q.adjoint ∘L Q) g) g) :=
        ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left Q g
      have h2 : Q.adjoint ∘L Q = Q := by
        rw [hQ_sa.adjoint_eq, ← ContinuousLinearMap.mul_def]
        exact hQ_idem
      rw [h2] at h1
      change ‖Q g‖ ^ 2 = 0
      rw [h1]
      have hgv : inner ℂ (Q g) g = 0 := by
        rw [← inner_eq_zero_symm]
        exact h_inner_zero
      simp [hgv]
    have hv0 : v = 0 := by
      rw [sq_eq_zero_iff, norm_eq_zero] at hv_norm_sq
      exact hv_norm_sq
    have hinter_null : ν (⋂ i ∈ F.image idx, {ω : ℕ → Bool | ω i = true}) = 0 := by
      rw [hν_inter (F.image idx)]
      change ENNReal.ofReal (‖v‖ ^ 2) = 0
      rw [hv0, norm_zero, sq, mul_zero, ENNReal.ofReal_zero]
    have hE_sub : E K ⊆ ⋂ i ∈ F.image idx, {ω : ℕ → Bool | ω i = true} := by
      intro ω hω
      rw [mem_iInter₂]
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨s, hsF, rfl⟩
      have hsK : s ∈ K := by
        rw [← hFK]
        exact AddSubgroup.subset_closure hsF
      exact (hω s).mpr hsK
    exact measure_mono_null hE_sub hinter_null
  have hμ_ne_top : ∀ K : AddSubgroup Λ, μ K ≠ ⊤ := fun K ↦ measure_ne_top ν (E K)
  have hμ_sum_ne_top : ∑' K : AddSubgroup Λ, μ K ≠ ⊤ := by
    rw [hμ_sum]
    exact ENNReal.ofReal_ne_top
  have h_summable : Summable (fun K : AddSubgroup Λ ↦ (μ K).toReal) :=
    ENNReal.summable_toReal hμ_sum_ne_top
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h_finset : ∃ 𝔎₀ : Finset (AddSubgroup Λ),
      ∑' (K : ↥(𝔎₀ : Set (AddSubgroup Λ))ᶜ), (μ K).toReal < ε ^ 2 := by
    have h_ev := (Metric.tendsto_nhds.mp h_summable.hasSum) (ε ^ 2) (sq_pos_of_pos hε)
    rcases Filter.eventually_atTop.mp h_ev with ⟨𝔎₀, h𝔎₀⟩
    refine ⟨𝔎₀, ?_⟩
    have h_dist := h𝔎₀ 𝔎₀ le_rfl
    have hsplit := h_summable.sum_add_tsum_compl (s := 𝔎₀)
    rw [Real.dist_eq, ← hsplit] at h_dist
    have h_nonneg : 0 ≤ ∑' (K : ↥(𝔎₀ : Set (AddSubgroup Λ))ᶜ), (μ K).toReal :=
      tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg
    simpa [sub_add_cancel_left, abs_neg, abs_of_nonneg h_nonneg] using h_dist
  rcases h_finset with ⟨𝔎₀, h𝔎₀_tail⟩
  let 𝔎 : Finset (AddSubgroup Λ) := 𝔎₀.filter fun K ↦ μ K ≠ 0
  have hU_mem : (⋂ K ∈ 𝔎, {δ : α | f δ ∉ K}) ∈ q :=
    (Filter.biInter_mem (Finset.finite_toSet 𝔎)).mpr fun K hK ↦
      (Ultrafilter.mem_or_compl_mem q {δ : α | f δ ∈ K}).resolve_left fun hmem ↦
        (Finset.mem_filter.mp hK).2 (hμ_vanish K hmem)
  refine q.mem_of_superset hU_mem fun δ hδ ↦ ?_
  change dist ‖P (f δ) g‖ 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have h_norm_sq : ‖P (f δ) g‖ ^ 2 = ∑' K : AddSubgroup Λ, if f δ ∈ K then (μ K).toReal else 0 := by
    have h1 := congrArg ENNReal.toReal (hμ_single (f δ))
    rw [ENNReal.toReal_ofReal (sq_nonneg _),
      ENNReal.tsum_toReal_eq fun K ↦ by split_ifs; exacts [hμ_ne_top K, ENNReal.zero_ne_top]] at h1
    simpa [apply_ite ENNReal.toReal] using h1
  have h_summable_s : Summable (fun K : AddSubgroup Λ ↦ if f δ ∈ K then (μ K).toReal else 0) :=
    h_summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      fun K ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg]
  have h_bound : ‖P (f δ) g‖ ^ 2 ≤ ∑' (K : ↥(𝔎₀ : Set (AddSubgroup Λ))ᶜ), (μ K).toReal := by
    rw [h_norm_sq]
    have h_head_zero : ∑ K ∈ 𝔎₀, (if f δ ∈ K then (μ K).toReal else 0) = 0 :=
      Finset.sum_eq_zero fun K hK₀ ↦ by
        by_cases hμ0 : μ K = 0
        · simp [hμ0]
        · have hnot : f δ ∉ K := mem_iInter₂.mp hδ K (Finset.mem_filter.mpr ⟨hK₀, hμ0⟩)
          rw [ite_eq_right_iff.mpr fun hmem ↦ (hnot hmem).elim]
    rw [← h_summable_s.sum_add_tsum_compl (s := 𝔎₀), h_head_zero, zero_add]
    exact Summable.tsum_le_tsum (fun K ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg])
      (h_summable_s.subtype _) (h_summable.subtype _)
  have h_lt : ‖P (f δ) g‖ ^ 2 < ε ^ 2 := lt_of_le_of_lt h_bound h𝔎₀_tail
  nlinarith [norm_nonneg (P (f δ) g)]

end UltrafilterVanishing

section Witnesses

/-- Explicit witness for `countable_addSubgroup_fin_int 1`: `⊥`, `2ℤ`, and `⊤` are pairwise
distinct subgroups of `Fin 1 → ℤ`, while `AddSubgroup (Fin 1 → ℤ)` is countable. -/
private theorem exists_three_distinct_addSubgroup_fin_one_int :
    Countable (AddSubgroup (Fin 1 → ℤ)) ∧
      ∃ H₀ H₁ H₂ : AddSubgroup (Fin 1 → ℤ), H₀ ≠ H₁ ∧ H₁ ≠ H₂ ∧ H₀ ≠ H₂ := by
  refine ⟨countable_addSubgroup_fin_int 1, ?_⟩
  let g₂ : Fin 1 → ℤ := fun _ ↦ 2
  let H₀ : AddSubgroup (Fin 1 → ℤ) := ⊥
  let H₁ : AddSubgroup (Fin 1 → ℤ) := AddSubgroup.closure {g₂}
  let H₂ : AddSubgroup (Fin 1 → ℤ) := ⊤
  refine ⟨H₀, H₁, H₂, ?_, ?_, ?_⟩
  · intro h
    have hm : g₂ ∈ H₁ := AddSubgroup.subset_closure (Set.mem_singleton g₂)
    rw [← h] at hm
    have h0 : g₂ 0 = 0 := congr_fun (AddSubgroup.mem_bot.mp hm) 0
    norm_num [g₂] at h0
  · intro h
    let g₁ : Fin 1 → ℤ := fun _ ↦ 1
    have hm : g₁ ∈ H₂ := trivial
    rw [← h] at hm
    have heven : ∀ x ∈ H₁, (2 : ℤ) ∣ x 0 := by
      intro x hx
      refine AddSubgroup.closure_induction (fun y hy ↦ ?_) (by simp)
        (fun x y _ _ hx hy ↦ dvd_add hx hy) (fun x _ hx ↦ dvd_neg.mpr hx) hx
      rcases Set.mem_singleton_iff.mp hy with rfl
      exact dvd_rfl
    have hdvd : (2 : ℤ) ∣ g₁ 0 := heven g₁ hm
    norm_num [g₁] at hdvd
  · intro h
    let g₁ : Fin 1 → ℤ := fun _ ↦ 1
    have hm : g₁ ∈ H₂ := trivial
    rw [← h] at hm
    have h0 : g₁ 0 = 0 := congr_fun (AddSubgroup.mem_bot.mp hm) 0
    norm_num [g₁] at h0

/-- Nontrivial witness for `tendsto_proj_norm_zero_of_orthogonal_subgroupSpan` on
`EuclideanSpace ℂ (Fin 2)` with a nonprincipal ultrafilter `hyperfilter ℕ`, nontrivial fixed
line `V`, orthogonal nonzero vector `g`, and `P s` collapsing onto `V` for `s ≠ 0`. -/
private theorem exists_nontrivial_proj_norm_zero_witness :
    ∃ (q : Ultrafilter ℕ) (f : ℕ → ℤ) (P : ℤ → (EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2))) (g : EuclideanSpace ℂ (Fin 2)),
      g ≠ 0 ∧
      P 0 = 1 ∧
      (∀ s₁ s₂, Commute (P s₁) (P s₂)) ∧
      (∀ s, P s * P s = P s) ∧
      (∀ s, IsSelfAdjoint (P s)) ∧
      (∀ s₁ s₂ h, P s₁ h = h → P s₂ h = h → P (s₁ - s₂) h = h) ∧
      g ∈ (Submodule.span ℂ {h | {n : ℕ | P (f n) h = h} ∈ q}).topologicalClosureᗮ ∧
      Filter.Tendsto (fun n : ℕ ↦ ‖P (f n) g‖) q (𝓝 0) := by
  classical
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
  let V : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := Submodule.span ℂ {e₀}
  have : CompleteSpace V := V.isClosed_of_finiteDimensional.completeSpace_coe
  have : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
  let projV := V.starProjection
  let P : ℤ → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    fun s ↦ if s = 0 then 1 else projV
  let f : ℕ → ℤ := fun n ↦ (n : ℤ) + 1
  let q : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let eΛ : ℤ ≃+ (Fin 1 → ℤ) :=
    { toFun := fun z _ ↦ z
      invFun := fun v ↦ v 0
      left_inv := fun _ ↦ rfl
      right_inv := fun v ↦ by ext i; fin_cases i; rfl
      map_add' := fun _ _ ↦ rfl }
  have h0 : P 0 = 1 := by simp [P]
  have hproj_idem : projV * projV = projV := by
    simpa [ContinuousLinearMap.mul_def] using V.isIdempotentElem_starProjection.eq
  have hproj_sa : IsSelfAdjoint projV := V.starProjection_isSymmetric.isSelfAdjoint
  have hcomm : ∀ s₁ s₂, Commute (P s₁) (P s₂) := by
    intro s₁ s₂
    dsimp only [P]
    split_ifs <;> simp [Commute.one_left, Commute.one_right, Commute.refl]
  have hidem : ∀ s, P s * P s = P s := by
    intro s
    dsimp only [P]
    split_ifs
    · exact mul_one 1
    · exact hproj_idem
  have hsa : ∀ s, IsSelfAdjoint (P s) := by
    intro s
    dsimp only [P]
    split_ifs
    · exact IsSelfAdjoint.one _
    · exact hproj_sa
  have hsub : ∀ s₁ s₂ h, P s₁ h = h → P s₂ h = h → P (s₁ - s₂) h = h := by
    intro s₁ s₂ h h1 h2
    by_cases hs1 : s₁ = 0
    · by_cases hs2 : s₂ = 0
      · simp [hs1, hs2, h0]
      · simp only [P, hs2, ↓reduceIte] at h2
        by_cases hdiff : s₁ - s₂ = 0
        · simp [P, hdiff]
        · simp [P, hdiff, h2]
    · simp only [P, hs1, ↓reduceIte] at h1
      by_cases hdiff : s₁ - s₂ = 0
      · simp [P, hdiff]
      · simp [P, hdiff, h1]
  have hg_ne : e₁ ≠ 0 := by
    intro h
    have hnorm := congrArg norm h
    simp [e₁] at hnorm
  have he_ortho : inner ℂ e₀ e₁ = 0 := by
    rw [EuclideanSpace.inner_single_left]
    simp [e₁]
  have hg_mem_ortho : e₁ ∈ Vᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    rw [inner_smul_left, he_ortho, mul_zero]
  have hS_le : {h : EuclideanSpace ℂ (Fin 2) | {n : ℕ | P (f n) h = h} ∈ q} ⊆ V := by
    intro h hh
    have hne_empty : ({n : ℕ | P (f n) h = h}).Nonempty := q.nonempty_of_mem hh
    rcases hne_empty with ⟨n, hn⟩
    have hfn : f n ≠ 0 := by
      dsimp only [f]
      omega
    change (if f n = 0 then 1 else projV) h = h at hn
    rw [ite_eq_right_iff.mpr fun h0' ↦ (hfn h0').elim] at hn
    exact V.starProjection_eq_self_iff.mp hn
  have hspan_le : (Submodule.span ℂ {h | {n : ℕ | P (f n) h = h} ∈ q}).topologicalClosure ≤ V :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hS_le)
      V.isClosed_of_finiteDimensional
  refine ⟨q, f, P, e₁, hg_ne, h0, hcomm, hidem, hsa, hsub, ?_, ?_⟩
  · exact Submodule.orthogonal_le hspan_le hg_mem_ortho
  · exact tendsto_proj_norm_zero_of_orthogonal_subgroupSpan eΛ P h0 hcomm hidem hsa hsub q f
      (Submodule.orthogonal_le hspan_le hg_mem_ortho)

/-- Edge-case witness for rank `M = 0` (`Subsingleton` group `Fin 0 → ℤ`), verifying that the
constant projection family `P _ = 1` and `g = 0` satisfy every hypothesis and the vanishing
conclusion of `tendsto_proj_norm_zero_of_orthogonal_subgroupSpan`. -/
private theorem proj_norm_zero_rank_zero_witness (q : Ultrafilter ℕ) (f : ℕ → (Fin 0 → ℤ)) :
    let P : (Fin 0 → ℤ) → (ℂ →L[ℂ] ℂ) := fun _ ↦ 1
    P 0 = 1 ∧ (∀ s₁ s₂, Commute (P s₁) (P s₂)) ∧ (∀ s, P s * P s = P s) ∧
      (∀ s, IsSelfAdjoint (P s)) ∧ (∀ s₁ s₂ h, P s₁ h = h → P s₂ h = h → P (s₁ - s₂) h = h) ∧
      (0 : ℂ) ∈
        (Submodule.span ℂ {h | {n : ℕ | P (f n) h = h} ∈ q}).topologicalClosureᗮ ∧
      Filter.Tendsto (fun n : ℕ ↦ ‖P (f n) (0 : ℂ)‖) q (𝓝 0) := by
  intro P
  refine ⟨rfl, fun _ _ ↦ Commute.one_left 1, fun _ ↦ mul_one 1, fun _ ↦ IsSelfAdjoint.one _,
    fun _ _ _ _ _ ↦ rfl, Submodule.zero_mem _, ?_⟩
  exact tendsto_proj_norm_zero_of_orthogonal_subgroupSpan (AddEquiv.refl (Fin 0 → ℤ))
    P rfl (fun _ _ ↦ Commute.one_left 1) (fun _ ↦ mul_one 1)
    (fun _ ↦ IsSelfAdjoint.one _) (fun _ _ _ _ _ ↦ rfl) q f (Submodule.zero_mem _)

end Witnesses

end PaperLib.Dynamics
