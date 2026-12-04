module

public import PaperLib.Analysis.Normed.ExoticShift

import PaperLib.Meta.Megatheorem
import Mathlib.Analysis.Normed.Lp.LpEquiv
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Gowers--Maurey Shift Spaces and Classical Hyperplane Rigidity Counterexamples

This module formalizes base cases and classical counterexamples under standard Lean axioms for
Gowers--Maurey shift spaces (`PaperLib.Analysis.Normed.IsGowersMaureyShiftSpace`) and
proper-subspace rigidity, together with the canonical Gowers--Maurey shift-space megatheorem
over `[RCLike 𝕜]`:

1. **Base cases and classical sharpness counterexamples (standard Lean axioms)**:
   - `PaperLib.Analysis.Normed.IsGowersMaureyShiftSpace.isEmpty_unconditionalSchauderBasis` and
     `PaperLib.Analysis.Normed.not_lp_isGowersMaureyShiftSpace`: no `k₀`-fold Gowers--Maurey shift
     space admits an `ℕ`-indexed unconditional Schauder basis; in particular, classical sequence
     spaces `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`) are never Gowers--Maurey shift spaces.
   - `PaperLib.Analysis.Normed.lp_exists_closed_hyperplane_continuousLinearEquiv`: for every
     `1 ≤ p < ∞`, the classical unconditional-basis Banach space `ℓ^p(ℕ, 𝕜)` is linearly isometric
     (hence topologically linearly isomorphic) to a proper closed hyperplane `W < ⊤` via the
     unilateral shift, showing that hyperplane rigidity fails on classical `ℓ^p` spaces.
   - `PaperLib.Analysis.Normed.forall_proper_subspace_isEmpty_equiv_of_finiteDimensional`: every
     finite-dimensional normed vector space over a nontrivially normed field is non-isomorphic to
     every proper subspace `W < ⊤` (showing that the infinite-dimensionality hypothesis
     `¬ FiniteDimensional 𝕜 Z` in Banach's hyperplane problem is essential).
2. **Canonical Gowers--Maurey megatheorem**:
   - `PaperLib.Analysis.Normed.gowers_maurey_exists_shiftSpace`: for every `k₀ : ℕ` and
     `𝕜 ∈ {ℝ, ℂ}`, there exists a Banach space `X` over `𝕜` satisfying
     `IsGowersMaureyShiftSpace 𝕜 k₀ X`.
3. **Megatheorem `@[megatheorem_corollary]` consequences**:
   - `PaperLib.Analysis.Normed.gowersMaureyShiftStatement` (deducing
     `GowersMaureyShiftStatement 𝕜`).

## Main results

- `PaperLib.Analysis.Normed.IsGowersMaureyShiftSpace.isEmpty_unconditionalSchauderBasis`
- `PaperLib.Analysis.Normed.forall_proper_subspace_isEmpty_equiv_of_finiteDimensional`
- `PaperLib.Analysis.Normed.not_lp_isGowersMaureyShiftSpace`
- `PaperLib.Analysis.Normed.lp_exists_closed_hyperplane_continuousLinearEquiv`
- `PaperLib.Analysis.Normed.gowers_maurey_exists_shiftSpace`
- `PaperLib.Analysis.Normed.gowersMaureyShiftStatement`

## References

* W. T. Gowers and B. Maurey, *The unconditional basic sequence problem*, J. Amer. Math. Soc.
  **6** (1993), 851--874, DOI: `10.1090/s0894-0347-1993-1201238-0`.
* W. T. Gowers and B. Maurey, *Banach spaces with small spaces of operators*, Math. Ann. **307**
  (1997), 543--568, DOI: `10.1007/s002080050050`.
* S. A. Argyros and S. Todorcevic, *Ramsey Methods in Analysis*, Birkhäuser Basel, 2005, DOI:
  `10.1007/3-7643-7360-1`.
* J. Diestel, *Sequences and Series in Banach Spaces*, Springer, 1984, DOI:
  `10.1007/978-1-4612-5200-9`.

## Tags

Banach space, Gowers--Maurey space, shift space, unconditional Schauder basis, hyperplane problem
-/

public section

noncomputable section

open scoped ENNReal

namespace PaperLib.Analysis.Normed

/-! ### Part 1 (Standard Lean Axioms): Unconditional-Basis Obstructions, Classical Shift
Hyperplane, and Finite-Dimensional Base Case -/

section StandardShiftObstruction

/-- No `k₀`-fold Gowers--Maurey shift space admits an `ℕ`-indexed unconditional Schauder basis
(under standard Lean axioms). -/
theorem IsGowersMaureyShiftSpace.isEmpty_unconditionalSchauderBasis
    {𝕜 : Type*} [RCLike 𝕜] {k₀ : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hX : IsGowersMaureyShiftSpace 𝕜 k₀ X) :
    IsEmpty (UnconditionalSchauderBasis ℕ 𝕜 X) := by
  refine ⟨fun u ↦ ?_⟩
  have htop_inf : ¬ FiniteDimensional 𝕜 (⊤ : Submodule 𝕜 X) := fun _ ↦
    hX.not_finiteDimensional ((Submodule.topEquiv (R := 𝕜) (M := X)).finiteDimensional)
  let eTop : X ≃L[𝕜] (⊤ : Submodule 𝕜 X) :=
    ContinuousLinearEquiv.equivOfInverse
      ((ContinuousLinearMap.id 𝕜 X).codRestrict ⊤ fun _ ↦ trivial)
      (⊤ : Submodule 𝕜 X).subtypeL
      (fun _ ↦ rfl)
      (fun ⟨_, _⟩ ↦ rfl)
  exact ((isGowersMaureyShiftSpace_iff 𝕜 k₀ X).1 hX
    |>.2.2.2.2 ⊤ isClosed_univ htop_inf).false (u.map eTop)

/-- **Finite-dimensional base case of hyperplane rigidity (under standard Lean axioms)**: every
finite-dimensional normed vector space `Z` over `𝕜` is non-isomorphic to every proper subspace
`W < ⊤`, showing that the hypothesis `¬ FiniteDimensional 𝕜 Z` in Gowers' hyperplane theorem is
essential. -/
theorem forall_proper_subspace_isEmpty_equiv_of_finiteDimensional
    {𝕜 Z : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    [FiniteDimensional 𝕜 Z] (W : Submodule 𝕜 Z) (hW_ne : W ≠ ⊤) :
    IsEmpty (W ≃L[𝕜] Z) :=
  ⟨fun e ↦ hW_ne (Submodule.eq_top_of_finrank_eq e.toLinearEquiv.finrank_eq)⟩

end StandardShiftObstruction

section StandardClassicalCounterexamples

/-- For every `1 ≤ p < ∞` and `k₀ : ℕ`, the classical sequence space `ℓ^p(ℕ, 𝕜)` is not a
`k₀`-fold Gowers--Maurey shift space, since it admits an unconditional Schauder basis (under
standard Lean axioms). -/
theorem not_lp_isGowersMaureyShiftSpace (𝕜 : Type*) [RCLike 𝕜] (k₀ : ℕ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ¬ IsGowersMaureyShiftSpace 𝕜 k₀ (lp (fun _ : ℕ ↦ 𝕜) p) := fun h ↦
  h.isEmpty_unconditionalSchauderBasis.false (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp)

/-- **Failure of hyperplane rigidity on `ℓ^p(ℕ, 𝕜)` (under standard Lean axioms)**: for every
`1 ≤ p < ∞`, the unconditional-basis Banach space `ℓ^p(ℕ, 𝕜)` contains a closed hyperplane `W < ⊤`
(of codimension `1`, namely `{x ∈ ℓ^p | x 0 = 0}`) that is topologically `𝕜`-linearly isomorphic
(in fact linearly isometric) to `ℓ^p(ℕ, 𝕜)` via the unilateral right shift. -/
theorem lp_exists_closed_hyperplane_continuousLinearEquiv (𝕜 : Type*) [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ∃ W : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p),
      IsClosed (W : Set (lp (fun _ : ℕ ↦ 𝕜) p)) ∧ W ≠ ⊤ ∧
        Module.finrank 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p ⧸ W) = 1 ∧
        Nonempty (W ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p) := by
  have hinjR : (Set.univ : Set ℕ).InjOn Nat.succ :=
    fun _ _ _ _ h ↦ Nat.succ.inj h
  let sPos : Set ℕ := {m : ℕ | 1 ≤ m}
  have hinjPred : sPos.InjOn (fun m : ℕ ↦ m - 1) := by
    rintro m₁ hm₁ m₂ hm₂ h
    dsimp only at h
    change 1 ≤ m₁ at hm₁
    change 1 ≤ m₂ at hm₂
    omega
  let shiftLin : lp (fun _ : ℕ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
    { toFun := fun x ↦
        ⟨sPos.indicator (fun m ↦ x (m - 1)), (lp.memℓp x).indicator_comp hinjPred⟩
      map_add' := fun x y ↦ by
        ext m
        change sPos.indicator (fun k ↦ (x + y : lp (fun _ : ℕ ↦ 𝕜) p) (k - 1)) m =
          sPos.indicator (fun k ↦ x (k - 1)) m + sPos.indicator (fun k ↦ y (k - 1)) m
        by_cases hm : m ∈ sPos <;> simp [hm]
      map_smul' := fun c x ↦ by
        ext m
        change sPos.indicator (fun k ↦ (c • x : lp (fun _ : ℕ ↦ 𝕜) p) (k - 1)) m =
          c * sPos.indicator (fun k ↦ x (k - 1)) m
        by_cases hm : m ∈ sPos <;> simp [hm] }
  let unshiftLin : lp (fun _ : ℕ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
    { toFun := fun y ↦
        ⟨Set.univ.indicator (fun n ↦ y (n + 1)), (lp.memℓp y).indicator_comp hinjR⟩
      map_add' := fun x y ↦ by ext n; simp [Set.indicator_univ]; rfl
      map_smul' := fun c y ↦ by ext n; simp [Set.indicator_univ] }
  let R : lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
    shiftLin.mkContinuous 1 fun x ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_eq_indicator_comp hinjPred fun _ ↦ rfl
  let L : lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
    unshiftLin.mkContinuous 1 fun y ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_eq_indicator_comp hinjR fun _ ↦ rfl
  have hLR : Function.LeftInverse L R := fun x ↦ by
    ext n
    change Set.univ.indicator (fun k ↦ sPos.indicator (fun m ↦ x (m - 1)) (k + 1)) n = x n
    have hn1 : n + 1 ∈ sPos := Nat.le_add_left 1 n
    simp [Set.indicator_of_mem hn1]
  let b := (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp).toSchauderBasis
  have hb_apply : ∀ (i k : ℕ),
      (b i : lp (fun _ : ℕ ↦ 𝕜) p) k = if k = i then (1 : 𝕜) else 0 := fun i k ↦ by
    rw [UnconditionalSchauderBasis.coe_toSchauderBasis, lp.unconditionalBasis_apply]
    simp [lp.single_apply, Pi.single_apply]
  have hPair : IsShiftPair b 1 R L :=
    { map_rightShift := fun n ↦ by
        ext m
        have hR : (R (b n) : lp (fun _ : ℕ ↦ 𝕜) p) m =
            sPos.indicator (fun k ↦ (b n : lp (fun _ : ℕ ↦ 𝕜) p) (k - 1)) m := rfl
        rw [hR, hb_apply (n + 1) m]
        rcases m with _ | m
        · have h0 : (0 : ℕ) ∉ sPos := by simp [sPos]
          simp [Set.indicator_of_notMem h0]
        · have hm1 : m + 1 ∈ sPos := Nat.le_add_left 1 m
          rw [Set.indicator_of_mem hm1]
          simpa using hb_apply n m
      map_leftShift_lt := fun {j} hj ↦ by
        have hj0 : j = 0 := by omega
        subst hj0
        ext n
        have hL : (L (b 0) : lp (fun _ : ℕ ↦ 𝕜) p) n =
            Set.univ.indicator (fun k ↦ (b 0 : lp (fun _ : ℕ ↦ 𝕜) p) (k + 1)) n := rfl
        rw [hL, Set.indicator_univ, hb_apply 0 (n + 1)]
        simp
      map_leftShift_add := fun n ↦ by
        ext k
        have hL : (L (b (n + 1)) : lp (fun _ : ℕ ↦ 𝕜) p) k =
            Set.univ.indicator (fun m ↦ (b (n + 1) : lp (fun _ : ℕ ↦ 𝕜) p) (m + 1)) k := rfl
        rw [hL, Set.indicator_univ, hb_apply (n + 1) (k + 1), hb_apply n k]
        simp }
  let W : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) := R.range
  have hW_eq : W = (b.proj 1).ker := hPair.range_rightShift
  have hW_cl : IsClosed (W : Set (lp (fun _ : ℕ ↦ 𝕜) p)) := by
    rw [hW_eq]
    exact (b.proj 1).isClosed_ker
  have hcodim : Module.finrank 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p ⧸ W) = 1 := by
    rw [hW_eq, (b.proj 1).toLinearMap.quotKerEquivRange.finrank_eq, b.finrank_range_proj]
  have hW_ne : W ≠ ⊤ := fun htop ↦ by
    have h0 : Module.finrank 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p ⧸ W) = 0 := by
      rw [htop]
      exact Module.finrank_zero_of_subsingleton
    omega
  let eW : lp (fun _ : ℕ ↦ 𝕜) p ≃L[𝕜] W :=
    ContinuousLinearEquiv.equivOfInverse
      (R.codRestrict W fun x ↦ ⟨x, rfl⟩)
      (L.comp W.subtypeL)
      hLR
      fun ⟨_, ⟨x, rfl⟩⟩ ↦ Subtype.ext (congrArg R (hLR x))
  exact ⟨W, hW_cl, hW_ne, hcodim, ⟨eW.symm⟩⟩

example : ¬ IsGowersMaureyShiftSpace ℝ 1 (lp (fun _ : ℕ ↦ ℝ) 2) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  exact not_lp_isGowersMaureyShiftSpace ℝ 1 ENNReal.ofNat_ne_top

example : IsEmpty ((LinearMap.ker (LinearMap.fst ℝ ℝ ℝ) : Submodule ℝ (ℝ × ℝ)) ≃L[ℝ] (ℝ × ℝ)) := by
  refine forall_proper_subspace_isEmpty_equiv_of_finiteDimensional _ fun htop ↦ ?_
  have hmem : ((1, 0) : ℝ × ℝ) ∈ LinearMap.ker (LinearMap.fst ℝ ℝ ℝ) := by
    simp [htop]
  exact one_ne_zero hmem

end StandardClassicalCounterexamples

/-! ### Part 2: Canonical Gowers--Maurey Megatheorem and Corollary -/

section ExoticMegatheorems

/-- **Gowers--Maurey Shift-Space Theorem (`k₀`-fold Right/Left Shift Spaces).**
Over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, for every multiplicity $k_0 \in \mathbb{N}$,
there exists a Banach space $X$ over $\mathbb{K}$ satisfying `IsGowersMaureyShiftSpace 𝕜 k₀ X`:
1. $X$ has a normalized Schauder basis $(b_n)_{n=0}^\infty$ satisfying the lower $\log_2(n + 1)$
   successive-block estimate, an isometric $k_0$-fold right shift $R$, and a bounded $k_0$-fold
   left shift $L$;
2. $X$ is indecomposable (`IsIndecomposable 𝕜 X`);
3. the set of Fredholm indices of Fredholm operators on $X$ equals $k_0 \mathbb{Z}$, and a closed
   subspace $W \le X$ is isomorphic to $X$ if and only if $\dim(X / W) < \infty$ and
   $k_0 \mid \dim(X / W)$;
4. $X$ contains no closed infinite-dimensional subspace admitting an $\mathbb{N}$-indexed
   unconditional Schauder basis.

Formalizing this theorem from scratch exceeds 5,000 LOC because the construction requires
inductive mixed-norm norming sets of Schlumprecht type, conditional special functionals coded via
rapidly increasing sequences (RIS), the block-stabilization estimates showing that every bounded
operator on $X$ is a strictly singular perturbation of a shift-algebra element, and the resulting
Fredholm-index and subspace-isomorphism classification.

References:
- W. T. Gowers and B. Maurey, *The unconditional basic sequence problem*, J. Amer. Math. Soc.
  **6** (1993), 851--874, DOI: `10.1090/s0894-0347-1993-1201238-0` (case $k_0 = 0$, valid over
  both $\mathbb{R}$ and $\mathbb{C}$).
- W. T. Gowers and B. Maurey, *Banach spaces with small spaces of operators*, Math. Ann. **307**
  (1997), 543--568, §§(4.1)--(4.3), DOI: `10.1007/s002080050050` (general $k_0 \ge 1$ over both
  $\mathbb{R}$ and $\mathbb{C}$). -/
megatheorem gowers_maurey_exists_shiftSpace.{u}
    (𝕜 : Type u) [RCLike 𝕜] (k₀ : ℕ) :
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace 𝕜 X) (_ : CompleteSpace X),
      IsGowersMaureyShiftSpace 𝕜 k₀ X

/-- Deduction of `GowersMaureyShiftStatement 𝕜` from the canonical Gowers--Maurey
megatheorem. -/
@[megatheorem_corollary]
theorem gowersMaureyShiftStatement.{u} (𝕜 : Type u) [RCLike 𝕜] :
    GowersMaureyShiftStatement 𝕜 :=
  (gowersMaureyShiftStatement_iff 𝕜).2 (gowers_maurey_exists_shiftSpace 𝕜)

end ExoticMegatheorems

end PaperLib.Analysis.Normed

end
