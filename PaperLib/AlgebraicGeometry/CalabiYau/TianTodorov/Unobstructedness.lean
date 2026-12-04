/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.CalabiYau.TianTodorov.Defs

/-!
# Algebraic Bogomolov--Tian--Todorov Unobstructedness and Commuting Derivations

This module proves the algebraic Bogomolov--Tian--Todorov unobstructedness theorem for differential
Batalin--Vilkovisky (dBV) algebras satisfying the degree-`4` `d Δ`-condition over commutative rings
where `2` and `3` (equivalently `6`) are invertible, together with the construction of BV operators
as compositions of commuting degree-`0` and square-zero degree-`(-1)` graded derivations. All
results are proved unconditionally under standard Lean axioms.

## Main results

- `TauCeti.IsDiffBVAlgebra.exists_isFormalBTTDeformation`: every divergence-free degree-`2`
  `d`-cocycle `γ₁ ∈ 𝒜 2` in a dBV algebra satisfying `TauCeti.HasDegreeFourDDelta` over a
  commutative ring with `[Invertible (2 : R)]` and `IsUnit (3 : R)` extends recursively to an
  all-order formal Maurer--Cartan deformation `TauCeti.IsFormalBTTDeformation`.
- `TauCeti.IsDiffBVAlgebra.exists_isFormalBTTDeformation_of_isUnit_six`: equivalent form assuming
  `IsUnit (6 : R)`.
- `TauCeti.isBVOperator_comp_of_comm`: the composition `D₀ ∘ₗ D₁` of a degree-`0` graded
  derivation `D₀` and a commuting square-zero degree-`(-1)` graded derivation `D₁` on a
  Koszul graded-commutative algebra is a BV operator.

## References

- F. A. Bogomolov (1978), *Hamiltonian Kählerian manifolds*, Dokl. Akad. Nauk SSSR **243**,
  1101--1104.
- G. Tian (1987), *Smoothness of the Universal Deformation Space of Compact Calabi--Yau Manifolds
  and Its Petersson--Weil Metric*, in *Mathematical Aspects of String Theory*, World Scientific,
  629--646, DOI `10.1142/9789812798411_0029`.
- W. M. Goldman and J. J. Millson (1988), *The deformation theory of representations of fundamental
  groups of compact Kähler manifolds*, Publ. Math. IHÉS **67**, 43--96,
  DOI `10.1007/bf02699127`.
- A. N. Todorov (1989), *The Weil--Petersson geometry of the moduli space of `SU(n ≥ 3)`
  (Calabi--Yau) manifolds I*, Comm. Math. Phys. **126**, 325--346, DOI `10.1007/bf02125128`.
- Y. Kawamata (1992), *Unobstructed deformations -- a remark on a paper of Z. Ran*,
  J. Algebraic Geom. **1**, 183--190.
- S. Barannikov and M. Kontsevich (1998), *Frobenius manifolds and formality of Lie algebras of
  polyvector fields*, Int. Math. Res. Not. **1998**(4), 201--215,
  DOI `10.1155/s1073792898000166`.
- M. Gross, D. Huybrechts, and D. Joyce (2003), *Calabi--Yau Manifolds and Related Geometries*,
  Springer, DOI `10.1007/978-3-642-19004-9`.
- D. Huybrechts (2004), *Complex Geometry: An Introduction*, Springer, DOI `10.1007/b137952`.

## Tags

Calabi-Yau, Bogomolov-Tian-Todorov, Batalin-Vilkovisky algebra, Maurer-Cartan deformation,
graded derivation
-/

public section

namespace TauCeti

/-! ### 1. Algebraic Bogomolov--Tian--Todorov unobstructedness theorem -/

section BogomolovTianTodorov

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]

/-- If `F a b c` satisfies the cyclic sum identity `F a b c + F b c a + F c a b = 0` on all
positive-integer triples summing to `m`, and `3` is a unit in `R`, then the ordered nested sum
over `1 ≤ a < k < m` vanishes. -/
private theorem sum_Ico_triple_eq_zero {M : Type*} [AddCommGroup M] [Module R M]
    (h3 : IsUnit (3 : R)) (m : ℕ) (F : ℕ → ℕ → ℕ → M)
    (hcyc : ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c → a + b + c = m →
      F a b c + F b c a + F c a b = 0) :
    ∑ k ∈ Finset.Ico 1 m, ∑ a ∈ Finset.Ico 1 k, F a (k - a) (m - k) = 0 := by
  let S : Finset ((ℕ × ℕ) × ℕ) :=
    ((Finset.Ico 1 m ×ˢ Finset.Ico 1 m) ×ˢ Finset.Ico 1 m).filter
      fun t ↦ t.1.1 + t.1.2 + t.2 = m
  -- Step 1: Reindex the nested sum onto the symmetric triple simplex `S`.
  have hbij : ∑ k ∈ Finset.Ico 1 m, ∑ a ∈ Finset.Ico 1 k, F a (k - a) (m - k) =
      ∑ t ∈ S, F t.1.1 t.1.2 t.2 := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ((p.2, p.1 - p.2), m - p.1))
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_sigma, Finset.mem_Ico] at hp
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
      omega
    · simp only [Finset.mem_sigma, Finset.mem_Ico] at hp₁ hp₂
      rcases Prod.mk.inj heq with ⟨hab, hmk⟩
      rcases Prod.mk.inj hab with ⟨ha, hka⟩
      exact Sigma.ext (by omega) (heq_of_eq ha)
    · simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at ht
      refine ⟨⟨t.1.1 + t.1.2, t.1.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Ico]
        omega
      · exact Prod.ext (Prod.ext rfl (by dsimp; omega)) (by dsimp; omega)
  -- Step 2: Average over the cyclic 3-cycle on `S` and cancel `3`.
  have hrot : ∀ G : ℕ → ℕ → ℕ → M,
      ∑ t ∈ S, G t.1.1 t.1.2 t.2 = ∑ t ∈ S, G t.1.2 t.2 t.1.1 := fun G ↦ by
    refine Finset.sum_bij (fun t _ ↦ ((t.2, t.1.1), t.1.2))
      (fun t ht ↦ ?_) (fun t₁ _ t₂ _ heq ↦ ?_) (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at ht ⊢
      omega
    · rcases Prod.mk.inj heq with ⟨h12, h3'⟩
      rcases Prod.mk.inj h12 with ⟨h1', h2'⟩
      ext <;> assumption
    · refine ⟨((t.1.2, t.2), t.1.1), ?_, by ext <;> rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at ht ⊢
      omega
  have hrot1 : ∑ t ∈ S, F t.1.1 t.1.2 t.2 = ∑ t ∈ S, F t.1.2 t.2 t.1.1 := hrot F
  have hrot2 : ∑ t ∈ S, F t.1.1 t.1.2 t.2 = ∑ t ∈ S, F t.2 t.1.1 t.1.2 :=
    hrot1.trans (hrot fun x y z ↦ F y z x)
  set tot : M := ∑ t ∈ S, F t.1.1 t.1.2 t.2
  have h3tot : (3 : R) • tot = 0 := by
    have hsum3 : tot + tot + tot =
        ∑ t ∈ S, (F t.1.1 t.1.2 t.2 + F t.1.2 t.2 t.1.1 + F t.2 t.1.1 t.1.2) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hrot1, ← hrot2]
    have hzero : ∑ t ∈ S, (F t.1.1 t.1.2 t.2 + F t.1.2 t.2 t.1.1 + F t.2 t.1.1 t.1.2) = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at ht
      exact hcyc t.1.1 t.1.2 t.2 ht.1.1.1.1 ht.1.1.2.1 ht.1.2.1 ht.2
    have h3eq : (3 : R) = 1 + 1 + 1 := by ring
    rw [h3eq, add_smul, add_smul, one_smul, hsum3, hzero]
  obtain ⟨u, hu⟩ := h3
  rw [hbij]
  calc
    tot = (↑u⁻¹ * (3 : R)) • tot := by rw [← hu, Units.inv_mul, one_smul]
    _ = ↑u⁻¹ • (3 : R) • tot := mul_smul _ _ _
    _ = 0 := by rw [h3tot, smul_zero]

/-- **Maurer--Cartan cocycle obstruction identity**: if `γ₁, …, γ_{m-1} ∈ 𝒜 2` satisfy the
Maurer--Cartan equation through order `m - 1` in a differential BV algebra over a ring where `2`
and `3` are invertible, then the order-`m` obstruction `∑_{j=1}^{m-1} {γ_j, γ_{m-j}}_Δ` is
`d`-closed. -/
private theorem map_d_sum_tianTodorovBracket_eq_zero [Invertible (2 : R)] (h3 : IsUnit (3 : R))
    {d Δ : A →ₗ[R] A} (hdBV : IsDiffBVAlgebra 𝒜 d Δ) {γ : ℕ → A} {m : ℕ}
    (hmem : ∀ k ∈ Finset.Ico 1 m, γ k ∈ 𝒜 2)
    (hmc : ∀ k ∈ Finset.Ico 1 m,
      d (γ k) + ⅟(2 : R) • ∑ a ∈ Finset.Ico 1 k, tianTodorovBracket 𝒜 Δ (γ a) (γ (k - a)) = 0) :
    d (∑ j ∈ Finset.Ico 1 m, tianTodorovBracket 𝒜 Δ (γ j) (γ (m - j))) = 0 := by
  have : IsGradedCommutative 𝒜 := hdBV.isCommDGAlgebra.isGradedCommutative
  have hΔ := hdBV.isBVOperator
  rw [map_sum]
  -- Step 1: Apply the graded Leibniz rule for `d` and skew-symmetry in degrees `(2, 3)`.
  have hstep1 : ∀ j ∈ Finset.Ico 1 m,
      d (tianTodorovBracket 𝒜 Δ (γ j) (γ (m - j))) =
        tianTodorovBracket 𝒜 Δ (d (γ j)) (γ (m - j)) +
          tianTodorovBracket 𝒜 Δ (d (γ (m - j))) (γ j) := by
    intro j hj
    have hj' := Finset.mem_Ico.mp hj
    have hmem1 : γ j ∈ 𝒜 2 := hmem j hj
    have hmem2 : γ (m - j) ∈ 𝒜 2 := hmem (m - j) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    rw [hdBV.map_d_tianTodorovBracket hmem1]
    have hs : (2 - 1 : ℤ).negOnePow = -1 := by decide
    have hd2_mem : d (γ (m - j)) ∈ 𝒜 3 := by simpa using hdBV.isDGAlgebra.map_mem hmem2
    have hskew : tianTodorovBracket 𝒜 Δ (γ j) (d (γ (m - j))) =
        -tianTodorovBracket 𝒜 Δ (d (γ (m - j))) (γ j) := by
      rw [hΔ.tianTodorovBracket_skew hmem1 hd2_mem,
        show ((2 - 1 : ℤ) * (3 - 1)).negOnePow = 1 by decide, one_smul]
    rw [hs, Units.neg_smul, one_smul, hskew, neg_neg]
  rw [Finset.sum_congr rfl hstep1, Finset.sum_add_distrib]
  -- Step 2: Reindex `j ↦ m - j` in the second sum to combine into `2 • ∑ {d γ_k, γ_{m - k}}_Δ`.
  have hrefl : ∑ j ∈ Finset.Ico 1 m, tianTodorovBracket 𝒜 Δ (d (γ (m - j))) (γ j) =
      ∑ k ∈ Finset.Ico 1 m, tianTodorovBracket 𝒜 Δ (d (γ k)) (γ (m - k)) := by
    refine Finset.sum_bij (fun j _ ↦ m - j)
      (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_) (fun k hk ↦ ?_) (fun j hj ↦ ?_)
    · simp only [Finset.mem_Ico] at hj ⊢; omega
    · simp only [Finset.mem_Ico] at hj₁ hj₂; omega
    · simp only [Finset.mem_Ico] at hk
      exact ⟨m - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · simp only [Finset.mem_Ico] at hj
      rw [show m - (m - j) = j by omega]
  rw [hrefl, ← two_smul R]
  -- Step 3: Substitute the inductive Maurer--Cartan equations and apply cyclic Jacobi.
  have hterm : ∀ k ∈ Finset.Ico 1 m,
      tianTodorovBracket 𝒜 Δ (d (γ k)) (γ (m - k)) =
        -⅟(2 : R) • ∑ a ∈ Finset.Ico 1 k,
          tianTodorovBracket 𝒜 Δ (tianTodorovBracket 𝒜 Δ (γ a) (γ (k - a))) (γ (m - k)) := by
    intro k hk
    have hdk : d (γ k) =
        -(⅟(2 : R) • ∑ a ∈ Finset.Ico 1 k, tianTodorovBracket 𝒜 Δ (γ a) (γ (k - a))) :=
      eq_neg_of_add_eq_zero_left (hmc k hk)
    rw [hdk, map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply,
      map_sum, LinearMap.sum_apply, neg_smul]
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, smul_smul,
    mul_neg, mul_invOf_self, neg_one_smul, neg_eq_zero]
  exact sum_Ico_triple_eq_zero h3 m
    (fun a b c ↦ tianTodorovBracket 𝒜 Δ (tianTodorovBracket 𝒜 Δ (γ a) (γ b)) (γ c))
    fun a b c ha hb hc habc ↦
      hΔ.cyclic_jacobi_of_mem_two
        (hmem a (Finset.mem_Ico.mpr ⟨ha, by omega⟩))
        (hmem b (Finset.mem_Ico.mpr ⟨hb, by omega⟩))
        (hmem c (Finset.mem_Ico.mpr ⟨hc, by omega⟩))

/-- **Algebraic Bogomolov--Tian--Todorov Unobstructedness Theorem**: over a commutative ring `R`
with `[Invertible (2 : R)]` and `IsUnit (3 : R)`, if `(𝒜, d, Δ)` is a differential
Batalin--Vilkovisky `R`-algebra satisfying the degree-`4` `d Δ`-condition `HasDegreeFourDDelta`,
then every divergence-free degree-`2` `d`-cocycle `γ₁ ∈ 𝒜 2` (`d γ₁ = 0`, `Δ γ₁ = 0`) extends to an
all-order formal Maurer--Cartan sequence `γ : ℕ → A`. -/
theorem IsDiffBVAlgebra.exists_isFormalBTTDeformation [Invertible (2 : R)] (h3 : IsUnit (3 : R))
    {d Δ : A →ₗ[R] A} (hdBV : IsDiffBVAlgebra 𝒜 d Δ) (hDDelta : HasDegreeFourDDelta 𝒜 d Δ)
    {γ₁ : A} (hγ₁_mem : γ₁ ∈ 𝒜 2) (hdγ₁ : d γ₁ = 0) (hΔγ₁ : Δ γ₁ = 0) :
    ∃ γ : ℕ → A, IsFormalBTTDeformation 𝒜 d Δ γ₁ γ := by
  classical
  have hΔ := hdBV.isBVOperator
  have hDD : ∀ w : A, w ∈ 𝒜 4 → d (Δ w) = 0 → ∃ u ∈ 𝒜 3, Δ w = d (Δ u) := hDDelta
  -- Step 1: Define `γ : ℕ → A` by well-founded recursion using the degree-`4` `d Δ`-lift.
  let liftDDelta : A → A := fun w ↦
    if hw : w ∈ 𝒜 4 ∧ d (Δ w) = 0 then
      -⅟(2 : R) • Δ (Classical.choose (hDD w hw.1 hw.2))
    else 0
  let step : ∀ m : ℕ, (∀ k < m, A) → A := fun m rec ↦
    match m with
    | 0 => 0
    | 1 => γ₁
    | n + 2 =>
      liftDDelta (∑ j ∈ Finset.Ico 1 (n + 2),
        (if hj : j < n + 2 then rec j hj else 0) *
          (if hnj : n + 2 - j < n + 2 then rec (n + 2 - j) hnj else 0))
  let γ : ℕ → A := WellFounded.fix Nat.lt_wfRel.wf step
  have hγ0 : γ 0 = 0 := WellFounded.fix_eq Nat.lt_wfRel.wf step 0
  have hγ1 : γ 1 = γ₁ := WellFounded.fix_eq Nat.lt_wfRel.wf step 1
  have hγ_succ2 : ∀ n : ℕ, γ (n + 2) =
      liftDDelta (∑ j ∈ Finset.Ico 1 (n + 2), γ j * γ (n + 2 - j)) := fun n ↦ by
    change WellFounded.fix Nat.lt_wfRel.wf step (n + 2) = _
    rw [WellFounded.fix_eq Nat.lt_wfRel.wf step (n + 2)]
    dsimp only [step]
    refine congrArg liftDDelta (Finset.sum_congr rfl fun j hj ↦ ?_)
    have hj' := Finset.mem_Ico.mp hj
    rw [dite_eq_left_iff.mpr fun h ↦ (h hj'.2).elim,
      dite_eq_left_iff.mpr fun h ↦ (h (by omega : n + 2 - j < n + 2)).elim]
  -- Step 2: Verify homogeneity, `Δ`-closedness, and Maurer--Cartan by strong induction on `m ≥ 1`.
  have hmain : ∀ m : ℕ, 1 ≤ m →
      γ m ∈ 𝒜 2 ∧ Δ (γ m) = 0 ∧
        d (γ m) +
          ⅟(2 : R) • ∑ j ∈ Finset.Ico 1 m, tianTodorovBracket 𝒜 Δ (γ j) (γ (m - j)) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      rcases eq_or_lt_of_le hm with rfl | hm2
      · rw [hγ1]
        simp [hγ₁_mem, hΔγ₁, hdγ₁]
      · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 2 := ⟨m - 2, by omega⟩
        set w : A := ∑ j ∈ Finset.Ico 1 (n + 2), γ j * γ (n + 2 - j)
        have hw4 : w ∈ 𝒜 4 := by
          refine Submodule.sum_mem _ fun j hj ↦ ?_
          have hj' := Finset.mem_Ico.mp hj
          simpa using SetLike.mul_mem_graded
            (ih j hj'.2 hj'.1).1 (ih (n + 2 - j) (by omega) (by omega)).1
        have hΔw : Δ w = ∑ j ∈ Finset.Ico 1 (n + 2),
            tianTodorovBracket 𝒜 Δ (γ j) (γ (n + 2 - j)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj' := Finset.mem_Ico.mp hj
          have ih1 := ih j hj'.2 hj'.1
          have ih2 := ih (n + 2 - j) (by omega) (by omega)
          exact (tianTodorovBracket_eq_map_mul_of_mem_two ih1.1 ih1.2.1 ih2.2.1).symm
        have hdΔw : d (Δ w) = 0 := by
          rw [hΔw]
          exact map_d_sum_tianTodorovBracket_eq_zero h3 hdBV
            (fun k hk ↦ (ih k (Finset.mem_Ico.mp hk).2 (Finset.mem_Ico.mp hk).1).1)
            (fun k hk ↦ (ih k (Finset.mem_Ico.mp hk).2 (Finset.mem_Ico.mp hk).1).2.2)
        have hγm : γ (n + 2) = -⅟(2 : R) • Δ (Classical.choose (hDD w hw4 hdΔw)) := by
          rw [hγ_succ2 n]
          dsimp only [liftDDelta]
          rw [dite_eq_left ⟨hw4, hdΔw⟩]
        have hu_spec := Classical.choose_spec (hDD w hw4 hdΔw)
        refine ⟨?_, ?_, ?_⟩
        · rw [hγm, neg_smul]
          refine neg_mem (Submodule.smul_mem _ _ ?_)
          simpa using hΔ.map_mem hu_spec.1
        · rw [hγm, neg_smul, map_neg, map_smul, hΔ.sq_zero, smul_zero, neg_zero]
        · rw [hγm, neg_smul, map_neg, map_smul, ← hu_spec.2, hΔw, neg_add_cancel]
  exact ⟨γ, hγ0, hγ1, hmain⟩

/-- **Algebraic Bogomolov--Tian--Todorov Unobstructedness Theorem (`IsUnit (6 : R)` form)**:
whenever `6` is a unit in `R`, every divergence-free degree-`2` `d`-cocycle in a differential BV
algebra satisfying `HasDegreeFourDDelta` extends to an all-order formal Maurer--Cartan sequence. -/
theorem IsDiffBVAlgebra.exists_isFormalBTTDeformation_of_isUnit_six (h6 : IsUnit (6 : R))
    {d Δ : A →ₗ[R] A} (hdBV : IsDiffBVAlgebra 𝒜 d Δ) (hDDelta : HasDegreeFourDDelta 𝒜 d Δ)
    {γ₁ : A} (hγ₁_mem : γ₁ ∈ 𝒜 2) (hdγ₁ : d γ₁ = 0) (hΔγ₁ : Δ γ₁ = 0) :
    let _ : Invertible (2 : R) :=
      (isUnit_of_mul_isUnit_left ((show (2 : R) * 3 = 6 by ring).symm ▸ h6)).invertible
    ∃ γ : ℕ → A, IsFormalBTTDeformation 𝒜 d Δ γ₁ γ := by
  have h23 : (2 : R) * 3 = 6 := by ring
  let : Invertible (2 : R) := (isUnit_of_mul_isUnit_left (h23.symm ▸ h6)).invertible
  exact hdBV.exists_isFormalBTTDeformation
    (isUnit_of_mul_isUnit_right (h23.symm ▸ h6)) hDDelta hγ₁_mem hdγ₁ hΔγ₁

end BogomolovTianTodorov

/-! ### 2. Batalin--Vilkovisky operators from commuting graded derivations -/

section CommutingDerivations

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] [IsGradedCommutative 𝒜]

/-- If `D₀` is a degree-`0` graded derivation and `D₁` is a square-zero degree-`(-1)` graded
derivation commuting with `D₀`, then their composition `D₀ ∘ₗ D₁` is a Batalin--Vilkovisky
operator on `(A, 𝒜)` (its Tian--Todorov bracket evaluates on `x ∈ 𝒜 i` as
`(-1)^i • (D₁ x * D₀ u) + D₀ x * D₁ u`, established inside the proof). -/
theorem isBVOperator_comp_of_comm {D₀ D₁ : A →ₗ[R] A}
    (hD₀ : IsGradedDerivation 𝒜 0 D₀) (hD₁ : IsGradedDerivation 𝒜 (-1) D₁)
    (hcomm : D₀ ∘ₗ D₁ = D₁ ∘ₗ D₀) (hsq : D₁ ∘ₗ D₁ = 0) :
    IsBVOperator 𝒜 (D₀ ∘ₗ D₁) := by
  -- Step 1: Establish the explicit Tian--Todorov bracket formula on homogeneous left arguments.
  have hbr : ∀ {i : ℤ} {x : A}, x ∈ 𝒜 i → ∀ u : A,
      tianTodorovBracket 𝒜 (D₀ ∘ₗ D₁) x u =
        i.negOnePow • (D₁ x * D₀ u) + D₀ x * D₁ u := by
    intro i x hx u
    rw [tianTodorovBracket_apply_of_mem hx]
    simp only [LinearMap.comp_apply]
    rw [hD₁.leibniz hx u, map_add, LinearMap.map_smul_of_tower,
      hD₀.leibniz (hD₁.map_mem hx) u, hD₀.leibniz hx (D₁ u)]
    simp only [zero_mul, Int.negOnePow_zero, one_smul, smul_add, smul_smul]
    have hs : i.negOnePow * ((-1 : ℤ) * i).negOnePow = 1 := by
      rw [show (-1 : ℤ) * i = -i by ring, Int.negOnePow_neg, Int.units_mul_self]
    rw [hs, one_smul, one_smul]
    abel
  -- Step 2: Verify degree `(-1)`, vanishing on `1`, square-zero, and the graded Poisson law.
  refine ⟨fun i x hx ↦ ?_, ⟨?_, ?_⟩, fun i j x hx y hy z ↦ ?_⟩
  · simp only [LinearMap.comp_apply]
    simpa only [add_zero, sub_eq_add_neg] using hD₀.map_mem (hD₁.map_mem hx)
  · simp only [LinearMap.comp_apply, hD₁.map_one, map_zero]
  · rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc D₁ D₀ D₁, ← hcomm,
      LinearMap.comp_assoc D₁ D₁ D₀, hsq, LinearMap.comp_zero, LinearMap.comp_zero]
  · rw [hbr hx (y * z), hbr hx y, hbr hx z, hD₁.leibniz hy z, hD₀.leibniz hy z]
    simp only [zero_mul, Int.negOnePow_zero, one_smul, mul_add, add_mul,
      mul_smul_comm, smul_mul_assoc, smul_add, smul_smul]
    have hc1 : D₀ x * (y * D₁ z) = (i * j).negOnePow • (y * (D₀ x * D₁ z)) := by
      have hx0 : D₀ x ∈ 𝒜 i := by simpa using hD₀.map_mem hx
      rw [← mul_assoc, IsGradedCommutative.mul_comm_koszul hx0 hy, smul_mul_assoc, mul_assoc]
    have hc2 : D₁ x * (y * D₀ z) = ((i - 1) * j).negOnePow • (y * (D₁ x * D₀ z)) := by
      have hx1 : D₁ x ∈ 𝒜 (i - 1) := by simpa [sub_eq_add_neg] using hD₁.map_mem hx
      rw [← mul_assoc, IsGradedCommutative.mul_comm_koszul hx1 hy, smul_mul_assoc, mul_assoc]
    rw [hc1, hc2, smul_smul, smul_smul, ← mul_assoc (D₀ x), ← mul_assoc (D₁ x)]
    have hs1 : i.negOnePow * ((i - 1) * j).negOnePow = ((i - 1) * j).negOnePow * i.negOnePow :=
      mul_comm _ _
    have hs2 : ((-1 : ℤ) * j).negOnePow * (i * j).negOnePow = ((i - 1) * j).negOnePow := by
      rw [← Int.negOnePow_add]; congr 1; ring
    rw [hs1, hs2]
    abel

end CommutingDerivations

end TauCeti
