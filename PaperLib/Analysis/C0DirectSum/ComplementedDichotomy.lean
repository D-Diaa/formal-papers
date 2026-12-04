module

public import PaperLib.Analysis.C0DirectSum.ProjectionLower
public import PaperLib.Analysis.Normed.UnconditionalBasis
public import PaperLib.Meta.Megatheorem
public import Mathlib.Topology.Algebra.Module.Complement

import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Nat

/-!
# Unified Complemented-Subspace Dichotomy for Unique-Unconditional-Basis $c_0$-Direct Sums

This module formalizes the unified complemented-subspace dichotomy for the $c_0$-direct sum
`b.c0InitSum` ($(\bigoplus_{n=0}^\infty \mathrm{span}_{\mathbb{K}}\{e_0, \dots, e_n\})_{c_0}$)
of the initial finite-dimensional spans of any normalized unconditional basis `b` of a Banach space
`E` over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`) having a unique normalized unconditional basis up to
equivalence (`HasUniqueUnconditionalBasis 𝕜 E`).

Combining this single published theorem with the standard-Lean-axiom proofs of uniqueness of
normalized unconditional bases in `ℓ_1` (`hasUniqueUnconditionalBasis_lp_one`) and `ℓ_2`
(`hasUniqueUnconditionalBasis_lp_two`) from `PaperLib.Analysis.Normed.UnconditionalBasis` yields
both the `c0SumL1` and `c0SumL2` Bourgain--Casazza--Lindenstrauss--Tzafriri /
Casazza--Kottman--Lin complemented-subspace dichotomies as `@[megatheorem_corollary]` consequences.

## Main results

- **Standard-axiom base cases and sharpness counterexamples**:
  * `PaperLib.NormedSpace.exists_closedComplemented_finrank_eq_one_c0SumLp`: every `c0SumLp 𝕜 p`
    contains a `1`-dimensional closed complemented subspace (showing that the
    infinite-dimensionality hypothesis `¬ FiniteDimensional 𝕜 W` cannot be omitted).
  * `PaperLib.NormedSpace.exists_closedComplemented_not_dichotomy_prod_c0SumL1_c0SumL2`: the
    Cartesian product `c0SumL1 𝕜 × c0SumL2 𝕜` fails the two-value dichotomy.
  * `PaperLib.NormedSpace.exists_closedComplemented_iso_zeroAtInfty_c0InitSum` and
    `PaperLib.NormedSpace.dichotomy_top_c0InitSum`: standard-axiom base cases realizing both
    branches (`W ≃L[𝕜] C₀(ℕ, 𝕜)` and `W = ⊤ ≃L[𝕜] b.c0InitSum`) for every normalized unconditional
    basis `b`.
  * `PaperLib.NormedSpace.exists_normalizedUnconditionalBasis_not_dichotomy_c0InitSum`: sharpness
    of `HasUniqueUnconditionalBasis 𝕜 E`, exhibiting an explicit interleaved normalized
    unconditional basis `b` of `lp (fun _ : ℕ ↦ 𝕜) 1 × lp (fun _ : ℕ ↦ 𝕜) 2` for which
    `b.c0InitSum` fails the two-value complemented-subspace dichotomy.
- **Single canonical published megatheorem**:
  * `PaperLib.NormedSpace.c0InitSum_complemented_dichotomy_of_hasUniqueUnconditionalBasis`: if `E`
    is a Banach space over `𝕜 ∈ {ℝ, ℂ}` with a unique normalized unconditional basis up to
    equivalence and `b` is a normalized unconditional basis of `E`, then every closed, topologically
    complemented, infinite-dimensional subspace `W` of `b.c0InitSum` is topologically `𝕜`-linearly
    isomorphic either to `C₀(ℕ, 𝕜)` or to `b.c0InitSum`.
- **Unconditional `@[megatheorem_corollary]` consequences**:
  * `PaperLib.NormedSpace.bclt_c0SumL1_complemented_dichotomy` and
    `PaperLib.NormedSpace.bclt_c0SumL2_complemented_dichotomy`: the `c0SumL1` and `c0SumL2`
    complemented-subspace dichotomies, deduced directly from the unified theorem via
    `hasUniqueUnconditionalBasis_lp_one` and `hasUniqueUnconditionalBasis_lp_two`.
  * `PaperLib.NormedSpace.bclt_c0SumL1_and_c0SumL2_complemented_dichotomy`: joint complemented
    dichotomy for `c0SumL1 𝕜` and `c0SumL2 𝕜`.
  * `PaperLib.NormedSpace.nonempty_prod_decomp_c0SumL1_c0SumL2` and
    `PaperLib.NormedSpace.nonempty_isTopCompl_decomp_c0SumL1_c0SumL2`: failure of maximal
    projectively incomparable splitting for `c0SumL1 𝕜` and `c0SumL2 𝕜`.

## References

* J. Lindenstrauss and M. Zippin, *Banach spaces with a unique unconditional basis*,
  J. Funct. Anal. **3** (1969), 115–125, Theorem 1.1; DOI: `10.1016/0022-1236(69)90054-8`,
  MR0236668, Zbl 0167.42802.
* A. Pełczyński, *Projections in certain Banach spaces*,
  Studia Math. **19** (1960), 209–228, Theorem 1; DOI: `10.4064/sm-19-2-209-228`,
  MR0126145, Zbl 0094.09302.
* P. G. Casazza, C. A. Kottman, and B.-L. Lin, *On some classes of primary Banach spaces*,
  Canad. J. Math. **29** (1977), 856–873, Theorems 8 and 11; DOI: `10.4153/CJM-1977-088-7`,
  MR0445283, Zbl 0365.46017.
* J. Bourgain, P. G. Casazza, J. Lindenstrauss, and L. Tzafriri, *Banach spaces with a unique
  unconditional basis, up to permutation*, Mem. Amer. Math. Soc. **54** (1985), No. 322, §8;
  DOI: `10.1090/memo/0322`, MR0782647, Zbl 0567.46007.
* J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces I: Sequence Spaces*,
  Ergebnisse der Mathematik und ihrer Grenzgebiete **92**, Springer, Berlin, 1977
  (reprinted in *Classical Banach Spaces I and II*, Classics in Mathematics, 1996),
  Theorem 2.b.10; ISBN 978-3-540-60628-4, DOI: `10.1007/978-3-662-53294-2`, MR0500056.
* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, 2nd ed.,
  Graduate Texts in Mathematics **233**, Springer, Cham, 2016, Theorem 7.3.1;
  ISBN 978-3-319-31555-3, DOI: `10.1007/978-3-319-31557-7`, MR3526021.
-/

public section

noncomputable section

open Filter Finset NormedSpace Topology
open scoped ENNReal ZeroAtInfty

namespace PaperLib.NormedSpace

/-! ### Part 1 (Standard Axioms): Base Cases and Sharpness Counterexamples -/

section StandardWitnesses

private theorem not_finiteDimensional_zeroAtInftyNat (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    ¬ FiniteDimensional 𝕜 C₀(ℕ, 𝕜) := fun _ ↦
  Module.Finite.not_linearIndependent_of_infinite _
    (ZeroAtInftyContinuousMap.linearIndependent_single_one (I := ℕ) (R := 𝕜))

/-- **Sharpness of infinite dimensionality (under standard Lean axioms)**: for every `1 ≤ p`,
the space `c0SumLp 𝕜 p` contains a `1`-dimensional closed complemented subspace `W` (namely the
`0`-th coordinate block `ℓ_p^1(𝕜) ≃L[𝕜] 𝕜`), which is neither isomorphic to `C₀(ℕ, 𝕜)` nor to
`c0SumLp 𝕜 p`. Thus the hypothesis `¬ FiniteDimensional 𝕜 W` in the complemented-subspace
dichotomy cannot be dropped. -/
theorem exists_closedComplemented_finrank_eq_one_c0SumLp (𝕜 : Type*) [RCLike 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ W : Submodule 𝕜 (c0SumLp 𝕜 p),
      W.ClosedComplemented ∧ FiniteDimensional 𝕜 W ∧ Module.finrank 𝕜 W = 1 ∧
        IsEmpty (W ≃L[𝕜] C₀(ℕ, 𝕜)) ∧ IsEmpty (W ≃L[𝕜] c0SumLp 𝕜 p) := by
  let J : PiLp p (fun _ : Fin 1 ↦ 𝕜) →L[𝕜] c0SumLp 𝕜 p :=
    C0DirectSum.single (𝕜 := 𝕜) (X := fun m : ℕ ↦ PiLp p (fun _ : Fin (m + 1) ↦ 𝕜)) 0
  let R : c0SumLp 𝕜 p →L[𝕜] PiLp p (fun _ : Fin 1 ↦ 𝕜) :=
    C0DirectSum.proj 𝕜 (fun m : ℕ ↦ PiLp p (fun _ : Fin (m + 1) ↦ 𝕜)) 0
  have hLeft : Function.LeftInverse R J := fun v ↦
    DFunLike.congr_fun
      (C0DirectSum.proj_comp_single_same (𝕜 := 𝕜)
        (X := fun m : ℕ ↦ PiLp p (fun _ : Fin (m + 1) ↦ 𝕜)) 0) v
  let W : Submodule 𝕜 (c0SumLp 𝕜 p) := J.range
  have hW_comp : W.ClosedComplemented := J.closedComplemented_range_of_leftInverse R hLeft
  let eW : PiLp p (fun _ : Fin 1 ↦ 𝕜) ≃L[𝕜] W :=
    ContinuousLinearEquiv.equivOfInverse
      (J.codRestrict W (LinearMap.mem_range_self J.toLinearMap))
      (R.comp W.subtypeL) hLeft fun y ↦ Subtype.ext <| by
        obtain ⟨v, hv⟩ := y.2
        change J (R y.1) = y.1
        rw [← hv]
        exact congrArg J (hLeft v)
  have hfin : FiniteDimensional 𝕜 W := eW.toLinearEquiv.finiteDimensional
  have hrank : Module.finrank 𝕜 W = 1 := by
    rw [← eW.toLinearEquiv.finrank_eq, (WithLp.linearEquiv p 𝕜 (Fin 1 → 𝕜)).finrank_eq,
      Module.finrank_fin_fun]
  have hEmpC0 : IsEmpty (W ≃L[𝕜] C₀(ℕ, 𝕜)) := ⟨fun f ↦
    not_finiteDimensional_zeroAtInftyNat 𝕜 f.toLinearEquiv.finiteDimensional⟩
  have hEmpAmb : IsEmpty (W ≃L[𝕜] c0SumLp 𝕜 p) := ⟨fun f ↦ by
    obtain ⟨Jc0, _, hRJc0⟩ := isComplementedSubspaceIso_zeroAtInfty_c0SumLp (𝕜 := 𝕜) (p := p)
    have hinj : Function.Injective Jc0 :=
      Function.LeftInverse.injective fun x ↦ DFunLike.congr_fun hRJc0 x
    have hZ_fin : FiniteDimensional 𝕜 (c0SumLp 𝕜 p) := f.toLinearEquiv.finiteDimensional
    exact not_finiteDimensional_zeroAtInftyNat 𝕜 (Module.Finite.of_injective Jc0.toLinearMap hinj)⟩
  exact ⟨W, hW_comp, hfin, hrank, hEmpC0, hEmpAmb⟩

/-- **Failure of two-value complemented dichotomy on `c0SumL1 𝕜 × c0SumL2 𝕜` (under standard Lean
axioms)**: the product `Z = c0SumL1 𝕜 × c0SumL2 𝕜` contains three pairwise non-isomorphic, closed,
topologically complemented, infinite-dimensional subspaces `W₀ ≃L[𝕜] C₀(ℕ, 𝕜)`,
`W₁ ≃L[𝕜] c0SumL1 𝕜`, and `W₂ ≃L[𝕜] c0SumL2 𝕜`, and therefore fails any dichotomy restricting
infinite-dimensional complemented subspaces to `{C₀(ℕ, 𝕜), Z}`. -/
theorem exists_closedComplemented_not_dichotomy_prod_c0SumL1_c0SumL2 (𝕜 : Type*) [RCLike 𝕜] :
    ¬ ∀ W : Submodule 𝕜 (c0SumL1 𝕜 × c0SumL2 𝕜),
        W.ClosedComplemented → ¬ FiniteDimensional 𝕜 W →
          Nonempty (W ≃L[𝕜] C₀(ℕ, 𝕜)) ∨ Nonempty (W ≃L[𝕜] c0SumL1 𝕜 × c0SumL2 𝕜) := by
  intro hdich
  let inl1 := ContinuousLinearMap.inl 𝕜 (c0SumL1 𝕜) (c0SumL2 𝕜)
  let fst1 := ContinuousLinearMap.fst 𝕜 (c0SumL1 𝕜) (c0SumL2 𝕜)
  let inr2 := ContinuousLinearMap.inr 𝕜 (c0SumL1 𝕜) (c0SumL2 𝕜)
  let snd2 := ContinuousLinearMap.snd 𝕜 (c0SumL1 𝕜) (c0SumL2 𝕜)
  have hL1 : Function.LeftInverse fst1 inl1 := fun x ↦ rfl
  have hL2 : Function.LeftInverse snd2 inr2 := fun y ↦ rfl
  let W₁ : Submodule 𝕜 (c0SumL1 𝕜 × c0SumL2 𝕜) := inl1.range
  let W₂ : Submodule 𝕜 (c0SumL1 𝕜 × c0SumL2 𝕜) := inr2.range
  let eW₁ : c0SumL1 𝕜 ≃L[𝕜] W₁ := ContinuousLinearEquiv.equivOfInverse
    (inl1.codRestrict W₁ (LinearMap.mem_range_self inl1.toLinearMap))
    (fst1.comp W₁.subtypeL) hL1 fun u ↦ Subtype.ext <| by
      obtain ⟨x, hx⟩ := u.2
      change inl1 (fst1 u.1) = u.1
      rw [← hx]
      exact congrArg inl1 (hL1 x)
  let eW₂ : c0SumL2 𝕜 ≃L[𝕜] W₂ := ContinuousLinearEquiv.equivOfInverse
    (inr2.codRestrict W₂ (LinearMap.mem_range_self inr2.toLinearMap))
    (snd2.comp W₂.subtypeL) hL2 fun v ↦ Subtype.ext <| by
      obtain ⟨y, hy⟩ := v.2
      change inr2 (snd2 v.1) = v.1
      rw [← hy]
      exact congrArg inr2 (hL2 y)
  have hW₁_inf : ¬ FiniteDimensional 𝕜 W₁ := fun hfin ↦ by
    have := hfin
    obtain ⟨Jc0, _, hRJc0⟩ := isComplementedSubspaceIso_zeroAtInfty_c0SumLp (𝕜 := 𝕜) (p := 1)
    have hinj : Function.Injective Jc0 :=
      Function.LeftInverse.injective fun x ↦ DFunLike.congr_fun hRJc0 x
    have : FiniteDimensional 𝕜 (c0SumL1 𝕜) := eW₁.symm.toLinearEquiv.finiteDimensional
    exact not_finiteDimensional_zeroAtInftyNat 𝕜 (Module.Finite.of_injective Jc0.toLinearMap hinj)
  have hW₂_inf : ¬ FiniteDimensional 𝕜 W₂ := fun hfin ↦ by
    have := hfin
    obtain ⟨Jc0, _, hRJc0⟩ := isComplementedSubspaceIso_zeroAtInfty_c0SumLp (𝕜 := 𝕜) (p := 2)
    have hinj : Function.Injective Jc0 :=
      Function.LeftInverse.injective fun x ↦ DFunLike.congr_fun hRJc0 x
    have : FiniteDimensional 𝕜 (c0SumL2 𝕜) := eW₂.symm.toLinearEquiv.finiteDimensional
    exact not_finiteDimensional_zeroAtInftyNat 𝕜 (Module.Finite.of_injective Jc0.toLinearMap hinj)
  rcases hdich W₁ (inl1.closedComplemented_range_of_leftInverse fst1 hL1) hW₁_inf with
    h₁ | h₁
  · obtain ⟨f₁⟩ := h₁
    exact (isEmpty_continuousLinearEquiv_c0SumL1_zeroAtInfty 𝕜).false (eW₁.trans f₁)
  · obtain ⟨f₁⟩ := h₁
    rcases hdich W₂ (inr2.closedComplemented_range_of_leftInverse snd2 hL2) hW₂_inf with
      h₂ | h₂
    · obtain ⟨f₂⟩ := h₂
      exact (isEmpty_continuousLinearEquiv_c0SumL2_zeroAtInfty 𝕜).false (eW₂.trans f₂)
    · obtain ⟨f₂⟩ := h₂
      exact (isEmpty_continuousLinearEquiv_c0SumL1_c0SumL2 𝕜).false
        (eW₁.trans (f₁.trans (f₂.symm.trans eW₂.symm)))

/-- **Standard-axiom base case (`C₀(ℕ, 𝕜)` branch)**: for every normed space `E` over `𝕜` equipped
with a normalized unconditional basis `b`, the closed subspace of `b.c0InitSum` spanned by the
`0`-th basis vector in each coordinate block is topologically complemented, infinite-dimensional,
and topologically isomorphic to `C₀(ℕ, 𝕜)`. -/
theorem exists_closedComplemented_iso_zeroAtInfty_c0InitSum {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (b : NormalizedUnconditionalBasis 𝕜 E) :
    ∃ W : Submodule 𝕜 b.c0InitSum,
      W.ClosedComplemented ∧ ¬ FiniteDimensional 𝕜 W ∧ Nonempty (W ≃L[𝕜] C₀(ℕ, 𝕜)) := by
  let J0 : C0DirectSum 𝕜 (fun _ : ℕ ↦ 𝕜) →L[𝕜] b.c0InitSum :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ C0DirectSum.mk
          (fun n ↦ ⟨f n • b.vec 0, Submodule.smul_mem _ _ (b.vec_mem_initSubspace (Nat.zero_le n))⟩)
          (by simpa [norm_smul, b.norm_vec 0] using f.tendsto_norm_cofinite)
        map_add' := fun f g ↦ C0DirectSum.ext <| funext fun n ↦ Subtype.ext (add_smul _ _ _)
        map_smul' := fun c f ↦ C0DirectSum.ext <| funext fun n ↦ Subtype.ext <| by
          change (c • f n) • b.vec 0 = c • (f n • b.vec 0); exact smul_assoc c (f n) (b.vec 0) }
      1 fun f ↦ (C0DirectSum.norm_le_iff (by positivity)).2 fun n ↦ by
        rw [one_mul]
        change ‖f n • b.vec 0‖ ≤ ‖f‖
        rw [norm_smul, b.norm_vec 0, mul_one]
        exact C0DirectSum.norm_apply_le_norm f n
  let R0 : b.c0InitSum →L[𝕜] C0DirectSum 𝕜 (fun _ : ℕ ↦ 𝕜) :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ C0DirectSum.mk (fun n ↦ b.coord 0 (x n).1) <|
          squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun n ↦ show ‖b.coord 0 (x n).1‖ ≤ ‖b.coord 0‖ * ‖x n‖ from
              (b.coord 0).le_opNorm (x n).1)
            (by simpa only [mul_zero] using x.tendsto_norm_cofinite.const_mul ‖b.coord 0‖)
        map_add' := fun x y ↦ C0DirectSum.ext <| funext fun n ↦ (b.coord 0).map_add _ _
        map_smul' := fun c x ↦ C0DirectSum.ext <| funext fun n ↦ (b.coord 0).map_smul _ _ }
      ‖b.coord 0‖ fun x ↦ (C0DirectSum.norm_le_iff (by positivity)).2 fun n ↦ by
        change ‖b.coord 0 (x n).1‖ ≤ ‖b.coord 0‖ * ‖x‖
        exact ((b.coord 0).le_opNorm (x n).1).trans <|
          mul_le_mul_of_nonneg_left (C0DirectSum.norm_apply_le_norm x n) (norm_nonneg _)
  let eC0 : C0DirectSum 𝕜 (fun _ : ℕ ↦ 𝕜) ≃L[𝕜] C₀(ℕ, 𝕜) :=
    (C0DirectSum.equivZeroAtInftyNat 𝕜).toContinuousLinearEquiv
  let J : C₀(ℕ, 𝕜) →L[𝕜] b.c0InitSum := J0.comp eC0.symm.toContinuousLinearMap
  let R : b.c0InitSum →L[𝕜] C₀(ℕ, 𝕜) := eC0.toContinuousLinearMap.comp R0
  have hLeft0 : Function.LeftInverse R0 J0 := fun f ↦ C0DirectSum.ext <| funext fun n ↦ by
    change b.coord 0 (f n • b.vec 0) = f n
    rw [map_smul, b.coord_vec, ite_eq_left_iff.2 fun h ↦ (h rfl).elim, smul_eq_mul, mul_one]
  have hLeft : Function.LeftInverse R J := fun f ↦ by
    change eC0 (R0 (J0 (eC0.symm f))) = f
    rw [hLeft0, eC0.apply_symm_apply]
  let W : Submodule 𝕜 b.c0InitSum := J.range
  let eW : C₀(ℕ, 𝕜) ≃L[𝕜] W := ContinuousLinearEquiv.equivOfInverse
    (J.codRestrict W (LinearMap.mem_range_self J.toLinearMap))
    (R.comp W.subtypeL) hLeft fun y ↦ Subtype.ext <| by
      obtain ⟨f, hf⟩ := y.2
      change J (R y.1) = y.1
      rw [← hf]
      exact congrArg J (hLeft f)
  refine ⟨W, J.closedComplemented_range_of_leftInverse R hLeft, ?_, ⟨eW.symm⟩⟩
  intro hfin
  have := hfin
  exact not_finiteDimensional_zeroAtInftyNat 𝕜 eW.symm.toLinearEquiv.finiteDimensional

/-- **Standard-axiom base case (`b.c0InitSum` branch)**: for every normed space `E` over `𝕜`
equipped with a normalized unconditional basis `b`, the full subspace `⊤ ≤ b.c0InitSum` is closed,
topologically complemented, infinite-dimensional, and topologically isomorphic to `b.c0InitSum`. -/
theorem dichotomy_top_c0InitSum {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (b : NormalizedUnconditionalBasis 𝕜 E) :
    (⊤ : Submodule 𝕜 b.c0InitSum).ClosedComplemented ∧
      ¬ FiniteDimensional 𝕜 (⊤ : Submodule 𝕜 b.c0InitSum) ∧
      Nonempty ((⊤ : Submodule 𝕜 b.c0InitSum) ≃L[𝕜] b.c0InitSum) := by
  let eTop : (⊤ : Submodule 𝕜 b.c0InitSum) ≃L[𝕜] b.c0InitSum :=
    ContinuousLinearEquiv.equivOfInverse
      (⊤ : Submodule 𝕜 b.c0InitSum).subtypeL
      ((ContinuousLinearMap.id 𝕜 b.c0InitSum).codRestrict ⊤ fun _ ↦ trivial)
      (fun _ ↦ Subtype.ext rfl) (fun _ ↦ rfl)
  refine ⟨⟨eTop.symm.toContinuousLinearMap, fun _ ↦ Subtype.ext rfl⟩, ?_, ⟨eTop⟩⟩
  intro hfin
  have := hfin
  have : FiniteDimensional 𝕜 b.c0InitSum := eTop.toLinearEquiv.finiteDimensional
  obtain ⟨W, _, hWinf, _⟩ := exists_closedComplemented_iso_zeroAtInfty_c0InitSum b
  exact hWinf inferInstance

private def interleavedL1L2Basis (𝕜 : Type*) [RCLike 𝕜] :
    NormalizedUnconditionalBasis 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1 × lp (fun _ : ℕ ↦ 𝕜) 2) := by
  let h1ne : (1 : ℝ≥0∞) ≠ ∞ := by simp
  let h2ne : (2 : ℝ≥0∞) ≠ ∞ := by simp
  let b₁ := standardBasisLp 𝕜 1 h1ne
  let b₂ := standardBasisLp 𝕜 2 h2ne
  let vec : ℕ → lp (fun _ : ℕ ↦ 𝕜) 1 × lp (fun _ : ℕ ↦ 𝕜) 2 := fun n ↦
    if Even n then (b₁.vec (n / 2), 0) else (0, b₂.vec (n / 2))
  let coord : ℕ → (lp (fun _ : ℕ ↦ 𝕜) 1 × lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] 𝕜) := fun n ↦
    if Even n then (b₁.coord (n / 2)).comp (ContinuousLinearMap.fst 𝕜 _ _)
    else (b₂.coord (n / 2)).comp (ContinuousLinearMap.snd 𝕜 _ _)
  have hnorm (n : ℕ) : ‖vec n‖ = 1 := by
    dsimp [vec]; split_ifs
    · rw [Prod.norm_def, b₁.norm_vec, norm_zero, max_eq_left zero_le_one]
    · rw [Prod.norm_def, norm_zero, b₂.norm_vec, max_eq_right zero_le_one]
  have hcoord_vec (m n : ℕ) : coord m (vec n) = if m = n then 1 else 0 := by
    dsimp [coord, vec]
    by_cases hm : Even m <;> by_cases hn : Even n
    · simp only [hm, hn, ↓reduceIte]
      change b₁.coord (m / 2) (b₁.vec (n / 2)) = if m = n then 1 else 0
      rw [b₁.coord_vec]
      have hiff : m / 2 = n / 2 ↔ m = n := by
        rcases hm with ⟨a, rfl⟩; rcases hn with ⟨c, rfl⟩; omega
      simp [hiff]
    · have hne : m ≠ n := fun h ↦ hn (h ▸ hm)
      simp [hm, hn, hne]
    · have hne : m ≠ n := fun h ↦ hm (h ▸ hn)
      simp [hm, hn, hne]
    · simp only [hm, hn, ↓reduceIte]
      change b₂.coord (m / 2) (b₂.vec (n / 2)) = if m = n then 1 else 0
      rw [b₂.coord_vec]
      have hiff : m / 2 = n / 2 ↔ m = n := by
        rw [Nat.not_even_iff_odd] at hm hn
        rcases hm with ⟨a, rfl⟩; rcases hn with ⟨c, rfl⟩; omega
      simp [hiff]
  have hrepr (z : lp (fun _ : ℕ ↦ 𝕜) 1 × lp (fun _ : ℕ ↦ 𝕜) 2) :
      HasSum (fun n ↦ coord n z • vec n) z := by
    have h1 : HasSum (fun n ↦ (coord n z • vec n).1) z.1 := by
      have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun _ _ h ↦ by dsimp only at h; omega
      have hsupp : ∀ n ∉ Set.range (fun k : ℕ ↦ 2 * k), (coord n z • vec n).1 = 0 := by
        intro n hnot
        have hnot_even : ¬ Even n := fun ⟨k, hk⟩ ↦ hnot ⟨k, by dsimp only; omega⟩
        simp [coord, vec, hnot_even]
      rw [← Function.Injective.hasSum_iff hinj hsupp]
      convert b₁.hasSum_repr z.1 using 1
      funext k
      have hev : Even (2 * k) := ⟨k, by omega⟩
      simp [coord, vec, hev]
    have h2 : HasSum (fun n ↦ (coord n z • vec n).2) z.2 := by
      have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) :=
        fun _ _ h ↦ by dsimp only at h; omega
      have hsupp : ∀ n ∉ Set.range (fun k : ℕ ↦ 2 * k + 1), (coord n z • vec n).2 = 0 := by
        intro n hnot
        have hev : Even n := by
          by_contra hodd
          rw [Nat.not_even_iff_odd] at hodd
          rcases hodd with ⟨k, hk⟩; exact hnot ⟨k, by dsimp only; omega⟩
        simp [coord, vec, hev]
      rw [← Function.Injective.hasSum_iff hinj hsupp]
      convert b₂.hasSum_repr z.2 using 1
      funext k
      have hnot_ev : ¬ Even (2 * k + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩
      simp [coord, vec, hnot_ev, show (2 * k + 1) / 2 = k by omega]
    have hprod : Tendsto (fun s : Finset ℕ ↦
          (∑ n ∈ s, (coord n z • vec n).1, ∑ n ∈ s, (coord n z • vec n).2))
        atTop (𝓝 (z.1, z.2)) := h1.prodMk_nhds h2
    refine hprod.congr fun s ↦ Prod.ext (Prod.fst_sum).symm (Prod.snd_sum).symm
  have hunc : ∃ K : ℝ, 0 < K ∧ ∀ (s : Finset ℕ) (a : ℕ → 𝕜) (ε : ℕ → ℤˣ),
      ‖∑ n ∈ s, ε n • (a n • vec n)‖ ≤ K * ‖∑ n ∈ s, a n • vec n‖ := by
    obtain ⟨K₁, hK₁, hunc₁⟩ := b₁.unconditional_const
    obtain ⟨K₂, hK₂, hunc₂⟩ := b₂.unconditional_const
    refine ⟨max K₁ K₂, lt_of_lt_of_le hK₁ (le_max_left _ _), fun s a ε ↦ ?_⟩
    classical
    let sE : Finset ℕ := (s.filter Even).image (· / 2)
    let sO : Finset ℕ := (s.filter (¬ Even ·)).image (· / 2)
    have hfst (f : ℕ → 𝕜) :
        (∑ n ∈ s, f n • vec n).1 = ∑ k ∈ sE, f (2 * k) • b₁.vec k := by
      rw [Prod.fst_sum, ← Finset.sum_filter_add_sum_filter_not s Even]
      have hz : ∑ n ∈ s.filter (fun n ↦ ¬ Even n), (f n • vec n).1 = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          have hne : ¬ Even n := (Finset.mem_filter.1 hn).2
          simp [vec, hne]
      rw [hz, add_zero]
      have hinj : Set.InjOn (· / 2) (s.filter Even : Set ℕ) := by
        intro m hm n hn hdiv
        dsimp only at hdiv
        rcases (Finset.mem_filter.1 hm).2 with ⟨a, rfl⟩
        rcases (Finset.mem_filter.1 hn).2 with ⟨c, rfl⟩
        omega
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hev : Even n := (Finset.mem_filter.1 hn).2
      rcases hev with ⟨k, rfl⟩
      have h2k : 2 * ((k + k) / 2) = k + k := by omega
      have hev' : Even (k + k) := ⟨k, rfl⟩
      simp [vec, hev', h2k]
    have hsnd (f : ℕ → 𝕜) :
        (∑ n ∈ s, f n • vec n).2 = ∑ k ∈ sO, f (2 * k + 1) • b₂.vec k := by
      rw [Prod.snd_sum, ← Finset.sum_filter_add_sum_filter_not s Even]
      have hz : ∑ n ∈ s.filter Even, (f n • vec n).2 = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          have hev : Even n := (Finset.mem_filter.1 hn).2
          simp [vec, hev]
      rw [hz, zero_add]
      have hinj : Set.InjOn (· / 2) (s.filter (fun n ↦ ¬ Even n) : Set ℕ) := by
        intro m hm n hn hdiv
        dsimp only at hdiv
        have hm' := Nat.not_even_iff_odd.1 (Finset.mem_filter.1 hm).2
        have hn' := Nat.not_even_iff_odd.1 (Finset.mem_filter.1 hn).2
        rcases hm' with ⟨a, rfl⟩; rcases hn' with ⟨c, rfl⟩; omega
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hodd := Nat.not_even_iff_odd.1 (Finset.mem_filter.1 hn).2
      rcases hodd with ⟨k, rfl⟩
      have h2k : 2 * ((2 * k + 1) / 2) + 1 = 2 * k + 1 := by omega
      have hnot_ev : ¬ Even (2 * k + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩
      simp [vec, hnot_ev, h2k]
    let a' : ℕ → 𝕜 := fun n ↦ ((ε n : ℤ) : 𝕜) * a n
    have ha'_eq : ∑ n ∈ s, ε n • (a n • vec n) = ∑ n ∈ s, a' n • vec n :=
      Finset.sum_congr rfl fun n _ ↦ by
        dsimp [a']; rcases Int.units_eq_one_or (ε n) with hε | hε <;> simp [hε]
    rw [ha'_eq, Prod.norm_def, Prod.norm_def]
    have hKpos : 0 ≤ max K₁ K₂ := le_trans hK₁.le (le_max_left _ _)
    rw [mul_max_of_nonneg _ _ hKpos]
    refine max_le_max ?_ ?_
    · rw [hfst a', hfst a]
      have hrew : ∑ k ∈ sE, a' (2 * k) • b₁.vec k =
          ∑ k ∈ sE, ε (2 * k) • (a (2 * k) • b₁.vec k) :=
        Finset.sum_congr rfl fun k _ ↦ by
          dsimp [a']; rcases Int.units_eq_one_or (ε (2 * k)) with hε | hε <;> simp [hε]
      rw [hrew]
      exact (hunc₁ sE (fun k ↦ a (2 * k)) (fun k ↦ ε (2 * k))).trans <|
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · rw [hsnd a', hsnd a]
      have hrew : ∑ k ∈ sO, a' (2 * k + 1) • b₂.vec k =
          ∑ k ∈ sO, ε (2 * k + 1) • (a (2 * k + 1) • b₂.vec k) :=
        Finset.sum_congr rfl fun k _ ↦ by
          dsimp [a']; rcases Int.units_eq_one_or (ε (2 * k + 1)) with hε | hε <;> simp [hε]
      rw [hrew]
      exact (hunc₂ sO (fun k ↦ a (2 * k + 1)) (fun k ↦ ε (2 * k + 1))).trans <|
        mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  exact
    { vec := vec
      norm_vec := hnorm
      coord := coord
      coord_vec := hcoord_vec
      hasSum_repr := hrepr
      unconditional_const := hunc }

private theorem interleavedL1L2Basis_vec_even (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) :
    (interleavedL1L2Basis 𝕜).vec (2 * k) =
      ((standardBasisLp 𝕜 1 (by simp)).vec k, 0) := by
  have hev : Even (2 * k) := ⟨k, by omega⟩
  change (if Even (2 * k) then ((standardBasisLp 𝕜 1 (by simp)).vec ((2 * k) / 2), 0)
    else (0, (standardBasisLp 𝕜 2 (by simp)).vec ((2 * k) / 2))) = _
  simp [hev]

private theorem interleavedL1L2Basis_vec_odd (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) :
    (interleavedL1L2Basis 𝕜).vec (2 * k + 1) =
      (0, (standardBasisLp 𝕜 2 (by simp)).vec k) := by
  have hnot : ¬ Even (2 * k + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩
  change (if Even (2 * k + 1) then ((standardBasisLp 𝕜 1 (by simp)).vec ((2 * k + 1) / 2), 0)
    else (0, (standardBasisLp 𝕜 2 (by simp)).vec ((2 * k + 1) / 2))) = _
  simp [hnot, show (2 * k + 1) / 2 = k by omega]

private theorem interleavedL1_mem_in (𝕜 : Type*) [RCLike 𝕜] (k : ℕ)
    {u : lp (fun _ : ℕ ↦ 𝕜) 1} (hu : u ∈ (standardBasisLp 𝕜 1 (by simp)).initSubspace k) :
    ((u, 0) : lp (fun _ : ℕ ↦ 𝕜) 1 × lp (fun _ : ℕ ↦ 𝕜) 2) ∈
      (interleavedL1L2Basis 𝕜).initSubspace (2 * k) := by
  rw [(standardBasisLp 𝕜 1 (by simp)).initSubspace_eq_span] at hu
  refine Submodule.span_induction
    (p := fun v _ ↦ ((v, 0) : lp (fun _ : ℕ ↦ 𝕜) 1 × lp (fun _ : ℕ ↦ 𝕜) 2) ∈
      (interleavedL1L2Basis 𝕜).initSubspace (2 * k)) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨m, hm, rfl⟩
    rw [Set.mem_Iic] at hm
    rw [← interleavedL1L2Basis_vec_even 𝕜 m]
    exact (interleavedL1L2Basis 𝕜).vec_mem_initSubspace (by omega)
  · exact Submodule.zero_mem _
  · intro x y _ _ hx hy; simpa using Submodule.add_mem _ hx hy
  · intro c x _ hx; simpa using Submodule.smul_mem _ c hx

private theorem interleavedL1_mem_out (𝕜 : Type*) [RCLike 𝕜] (k : ℕ)
    {w : lp (fun _ : ℕ ↦ 𝕜) 1 × lp (fun _ : ℕ ↦ 𝕜) 2}
    (hw : w ∈ (interleavedL1L2Basis 𝕜).initSubspace (2 * k)) :
    w.1 ∈ (standardBasisLp 𝕜 1 (by simp)).initSubspace k := by
  rw [(interleavedL1L2Basis 𝕜).initSubspace_eq_span] at hw
  refine Submodule.span_induction
    (p := fun (v : lp (fun _ : ℕ ↦ 𝕜) 1 × lp (fun _ : ℕ ↦ 𝕜) 2) _ ↦
      v.1 ∈ (standardBasisLp 𝕜 1 (by simp)).initSubspace k) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨m, hm, rfl⟩
    rw [Set.mem_Iic] at hm
    by_cases hev : Even m
    · rcases hev with ⟨j, rfl⟩
      have heq : (interleavedL1L2Basis 𝕜).vec (j + j) =
          ((standardBasisLp 𝕜 1 (by simp)).vec j, 0) := by
        rw [show j + j = 2 * j by omega]; exact interleavedL1L2Basis_vec_even 𝕜 j
      rw [heq]; exact (standardBasisLp 𝕜 1 (by simp)).vec_mem_initSubspace (by omega)
    · rw [Nat.not_even_iff_odd] at hev; rcases hev with ⟨j, rfl⟩
      rw [interleavedL1L2Basis_vec_odd 𝕜 j]; exact Submodule.zero_mem _
  · exact Submodule.zero_mem _
  · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; exact Submodule.smul_mem _ c hx

private theorem interleavedL2_mem_in (𝕜 : Type*) [RCLike 𝕜] (k : ℕ)
    {v : lp (fun _ : ℕ ↦ 𝕜) 2} (hv : v ∈ (standardBasisLp 𝕜 2 (by simp)).initSubspace k) :
    ((0, v) : lp (fun _ : ℕ ↦ 𝕜) 1 × lp (fun _ : ℕ ↦ 𝕜) 2) ∈
      (interleavedL1L2Basis 𝕜).initSubspace (2 * k + 1) := by
  rw [(standardBasisLp 𝕜 2 (by simp)).initSubspace_eq_span] at hv
  refine Submodule.span_induction
    (p := fun u _ ↦ ((0, u) : lp (fun _ : ℕ ↦ 𝕜) 1 × lp (fun _ : ℕ ↦ 𝕜) 2) ∈
      (interleavedL1L2Basis 𝕜).initSubspace (2 * k + 1)) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨m, hm, rfl⟩
    rw [Set.mem_Iic] at hm
    rw [← interleavedL1L2Basis_vec_odd 𝕜 m]
    exact (interleavedL1L2Basis 𝕜).vec_mem_initSubspace (by omega)
  · exact Submodule.zero_mem _
  · intro x y _ _ hx hy; simpa using Submodule.add_mem _ hx hy
  · intro c x _ hx; simpa using Submodule.smul_mem _ c hx

private theorem interleavedL2_mem_out (𝕜 : Type*) [RCLike 𝕜] (k : ℕ)
    {w : lp (fun _ : ℕ ↦ 𝕜) 1 × lp (fun _ : ℕ ↦ 𝕜) 2}
    (hw : w ∈ (interleavedL1L2Basis 𝕜).initSubspace (2 * k + 1)) :
    w.2 ∈ (standardBasisLp 𝕜 2 (by simp)).initSubspace k := by
  rw [(interleavedL1L2Basis 𝕜).initSubspace_eq_span] at hw
  refine Submodule.span_induction
    (p := fun (v : lp (fun _ : ℕ ↦ 𝕜) 1 × lp (fun _ : ℕ ↦ 𝕜) 2) _ ↦
      v.2 ∈ (standardBasisLp 𝕜 2 (by simp)).initSubspace k) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨m, hm, rfl⟩
    rw [Set.mem_Iic] at hm
    by_cases hev : Even m
    · rcases hev with ⟨j, rfl⟩
      have heq : (interleavedL1L2Basis 𝕜).vec (j + j) =
          ((standardBasisLp 𝕜 1 (by simp)).vec j, 0) := by
        rw [show j + j = 2 * j by omega]; exact interleavedL1L2Basis_vec_even 𝕜 j
      rw [heq]; exact Submodule.zero_mem _
    · rw [Nat.not_even_iff_odd] at hev; rcases hev with ⟨j, rfl⟩
      rw [interleavedL1L2Basis_vec_odd 𝕜 j]
      exact (standardBasisLp 𝕜 2 (by simp)).vec_mem_initSubspace (by omega)
  · exact Submodule.zero_mem _
  · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; exact Submodule.smul_mem _ c hx

private theorem interleavedL1_complemented (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (J₁ : c0SumL1 𝕜 →L[𝕜] (interleavedL1L2Basis 𝕜).c0InitSum)
      (R₁ : (interleavedL1L2Basis 𝕜).c0InitSum →L[𝕜] c0SumL1 𝕜),
      Function.LeftInverse R₁ J₁ := by
  let h1ne : (1 : ℝ≥0∞) ≠ ∞ := by simp
  let b₁ := standardBasisLp 𝕜 1 h1ne
  let j1Fun (x : b₁.c0InitSum) (n : ℕ) : (interleavedL1L2Basis 𝕜).initSubspace n :=
    if h : Even n then
      ⟨((x (n / 2)).1, 0), by
        have h2k : 2 * (n / 2) = n := by rcases h with ⟨k, rfl⟩; omega
        have hm := interleavedL1_mem_in 𝕜 (n / 2) (x (n / 2)).2
        rwa [h2k] at hm⟩
    else 0
  have hj1_norm (x : b₁.c0InitSum) (n : ℕ) :
      ‖j1Fun x n‖ = if Even n then ‖x (n / 2)‖ else 0 := by
    by_cases hev : Even n
    · simp only [j1Fun, hev, ↓reduceDIte, ↓reduceIte]
      change ‖((x (n / 2)).1, (0 : lp (fun _ : ℕ ↦ 𝕜) 2))‖ = ‖x (n / 2)‖
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]; rfl
    · simp only [j1Fun, hev, ↓reduceDIte, ↓reduceIte, norm_zero]
  have hj1_tend (x : b₁.c0InitSum) : Tendsto (fun n ↦ ‖j1Fun x n‖) cofinite (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hxf := (Metric.tendsto_nhds.1 x.tendsto_norm_cofinite) ε hε
    rw [Filter.eventually_cofinite] at hxf ⊢
    refine (hxf.image (fun k ↦ 2 * k)).subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hn
    by_cases hev : Even n
    · refine ⟨n / 2, ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero]
        rwa [hj1_norm, ite_eq_left_iff.2 fun h ↦ (h hev).elim] at hn
      · dsimp only; rcases hev with ⟨k, rfl⟩; omega
    · exfalso; apply hn
      rw [hj1_norm, ite_eq_right_iff.2 fun h ↦ (hev h).elim, abs_zero]; exact hε
  let J₁0 : b₁.c0InitSum →L[𝕜] (interleavedL1L2Basis 𝕜).c0InitSum :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ C0DirectSum.mk (j1Fun x) (hj1_tend x)
        map_add' := fun x y ↦ C0DirectSum.ext <| funext fun n ↦ by
          rw [C0DirectSum.add_apply, C0DirectSum.mk_apply, C0DirectSum.mk_apply,
            C0DirectSum.mk_apply]
          apply Subtype.ext
          by_cases hev : Even n
          · simp only [j1Fun, hev, ↓reduceDIte, Submodule.coe_add, C0DirectSum.add_apply,
              Prod.mk_add_mk, add_zero]
          · simp only [j1Fun, hev, ↓reduceDIte, add_zero]
        map_smul' := fun c x ↦ C0DirectSum.ext <| funext fun n ↦ by
          rw [RingHom.id_apply, C0DirectSum.smul_apply, C0DirectSum.mk_apply, C0DirectSum.mk_apply]
          apply Subtype.ext
          by_cases hev : Even n
          · simp only [j1Fun, hev, ↓reduceDIte, Submodule.coe_smul_of_tower,
              C0DirectSum.smul_apply, Prod.smul_mk, smul_zero]
          · simp only [j1Fun, hev, ↓reduceDIte, smul_zero] }
      1 fun x ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [one_mul, C0DirectSum.norm_le_iff (norm_nonneg x)]
        intro n
        rw [C0DirectSum.mk_apply, hj1_norm]
        split_ifs
        · exact C0DirectSum.norm_apply_le_norm x (n / 2)
        · exact norm_nonneg x
  let r1Fun (z : (interleavedL1L2Basis 𝕜).c0InitSum) (k : ℕ) : b₁.initSubspace k :=
    ⟨(z (2 * k)).1.1, interleavedL1_mem_out 𝕜 k (z (2 * k)).2⟩
  have hr1_tend (z : (interleavedL1L2Basis 𝕜).c0InitSum) :
      Tendsto (fun k ↦ ‖r1Fun z k‖) cofinite (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ show ‖(z (2 * k)).1.1‖ ≤ ‖z (2 * k)‖ from norm_fst_le (z (2 * k)).1)
      (z.tendsto_norm_cofinite.comp
        (Function.Injective.tendsto_cofinite fun _ _ h ↦ by omega))
  let R₁0 : (interleavedL1L2Basis 𝕜).c0InitSum →L[𝕜] b₁.c0InitSum :=
    LinearMap.mkContinuous
      { toFun := fun z ↦ C0DirectSum.mk (r1Fun z) (hr1_tend z)
        map_add' := fun z₁ z₂ ↦ C0DirectSum.ext <| funext fun k ↦ by
          rw [C0DirectSum.add_apply, C0DirectSum.mk_apply, C0DirectSum.mk_apply,
            C0DirectSum.mk_apply]
          apply Subtype.ext
          simp only [r1Fun, Submodule.coe_add, C0DirectSum.add_apply, Prod.fst_add]
        map_smul' := fun c z ↦ C0DirectSum.ext <| funext fun k ↦ by
          rw [RingHom.id_apply, C0DirectSum.smul_apply, C0DirectSum.mk_apply, C0DirectSum.mk_apply]
          apply Subtype.ext
          simp only [r1Fun, Submodule.coe_smul_of_tower, C0DirectSum.smul_apply, Prod.smul_fst] }
      1 fun z ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [one_mul, C0DirectSum.norm_le_iff (norm_nonneg z)]
        intro k
        rw [C0DirectSum.mk_apply]
        exact (norm_fst_le (z (2 * k)).1).trans (C0DirectSum.norm_apply_le_norm z (2 * k))
  let Φ₁ := (c0SumLpEquivC0InitSum 𝕜 1 h1ne).toContinuousLinearEquiv
  refine ⟨J₁0.comp Φ₁.toContinuousLinearMap, Φ₁.symm.toContinuousLinearMap.comp R₁0, fun x ↦ ?_⟩
  have h0 : R₁0 (J₁0 (Φ₁ x)) = Φ₁ x := C0DirectSum.ext <| funext fun k ↦ Subtype.ext <| by
    have hev : Even (2 * k) := ⟨k, by omega⟩
    simp only [R₁0, J₁0, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      C0DirectSum.mk_apply, r1Fun, j1Fun, hev, ↓reduceDIte]
    exact congrArg (fun m ↦ ((Φ₁ x).toFun m).1) (by omega)
  change Φ₁.symm (R₁0 (J₁0 (Φ₁ x))) = x
  rw [h0, Φ₁.symm_apply_apply]

private theorem interleavedL2_complemented (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (J₂ : c0SumL2 𝕜 →L[𝕜] (interleavedL1L2Basis 𝕜).c0InitSum)
      (R₂ : (interleavedL1L2Basis 𝕜).c0InitSum →L[𝕜] c0SumL2 𝕜),
      Function.LeftInverse R₂ J₂ := by
  let h2ne : (2 : ℝ≥0∞) ≠ ∞ := by simp
  let b₂ := standardBasisLp 𝕜 2 h2ne
  let j2Fun (y : b₂.c0InitSum) (n : ℕ) : (interleavedL1L2Basis 𝕜).initSubspace n :=
    if h : Odd n then
      ⟨(0, (y (n / 2)).1), by
        have h2k : 2 * (n / 2) + 1 = n := by rcases h with ⟨k, rfl⟩; omega
        have hm := interleavedL2_mem_in 𝕜 (n / 2) (y (n / 2)).2
        rwa [h2k] at hm⟩
    else 0
  have hj2_norm (y : b₂.c0InitSum) (n : ℕ) :
      ‖j2Fun y n‖ = if Odd n then ‖y (n / 2)‖ else 0 := by
    by_cases hodd : Odd n
    · simp only [j2Fun, hodd, ↓reduceDIte, ↓reduceIte]
      change ‖((0 : lp (fun _ : ℕ ↦ 𝕜) 1), (y (n / 2)).1)‖ = ‖y (n / 2)‖
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]; rfl
    · simp only [j2Fun, hodd, ↓reduceDIte, ↓reduceIte, norm_zero]
  have hj2_tend (y : b₂.c0InitSum) : Tendsto (fun n ↦ ‖j2Fun y n‖) cofinite (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hyf := (Metric.tendsto_nhds.1 y.tendsto_norm_cofinite) ε hε
    rw [Filter.eventually_cofinite] at hyf ⊢
    refine (hyf.image (fun k ↦ 2 * k + 1)).subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hn
    by_cases hodd : Odd n
    · refine ⟨n / 2, ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero]
        rwa [hj2_norm, ite_eq_left_iff.2 fun h ↦ (h hodd).elim] at hn
      · dsimp only; rcases hodd with ⟨k, rfl⟩; omega
    · exfalso; apply hn
      rw [hj2_norm, ite_eq_right_iff.2 fun h ↦ (hodd h).elim, abs_zero]; exact hε
  let J₂0 : b₂.c0InitSum →L[𝕜] (interleavedL1L2Basis 𝕜).c0InitSum :=
    LinearMap.mkContinuous
      { toFun := fun y ↦ C0DirectSum.mk (j2Fun y) (hj2_tend y)
        map_add' := fun x y ↦ C0DirectSum.ext <| funext fun n ↦ by
          rw [C0DirectSum.add_apply, C0DirectSum.mk_apply, C0DirectSum.mk_apply,
            C0DirectSum.mk_apply]
          apply Subtype.ext
          by_cases hodd : Odd n
          · simp only [j2Fun, hodd, ↓reduceDIte, Submodule.coe_add, C0DirectSum.add_apply,
              Prod.mk_add_mk, add_zero]
          · simp only [j2Fun, hodd, ↓reduceDIte, add_zero]
        map_smul' := fun c x ↦ C0DirectSum.ext <| funext fun n ↦ by
          rw [RingHom.id_apply, C0DirectSum.smul_apply, C0DirectSum.mk_apply, C0DirectSum.mk_apply]
          apply Subtype.ext
          by_cases hodd : Odd n
          · simp only [j2Fun, hodd, ↓reduceDIte, Submodule.coe_smul_of_tower,
              C0DirectSum.smul_apply, Prod.smul_mk, smul_zero]
          · simp only [j2Fun, hodd, ↓reduceDIte, smul_zero] }
      1 fun y ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [one_mul, C0DirectSum.norm_le_iff (norm_nonneg y)]
        intro n
        rw [C0DirectSum.mk_apply, hj2_norm]
        split_ifs
        · exact C0DirectSum.norm_apply_le_norm y (n / 2)
        · exact norm_nonneg y
  let r2Fun (z : (interleavedL1L2Basis 𝕜).c0InitSum) (k : ℕ) : b₂.initSubspace k :=
    ⟨(z (2 * k + 1)).1.2, interleavedL2_mem_out 𝕜 k (z (2 * k + 1)).2⟩
  have hr2_tend (z : (interleavedL1L2Basis 𝕜).c0InitSum) :
      Tendsto (fun k ↦ ‖r2Fun z k‖) cofinite (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ show ‖(z (2 * k + 1)).1.2‖ ≤ ‖z (2 * k + 1)‖ from
        norm_snd_le (z (2 * k + 1)).1)
      (z.tendsto_norm_cofinite.comp
        (Function.Injective.tendsto_cofinite fun _ _ h ↦ by omega))
  let R₂0 : (interleavedL1L2Basis 𝕜).c0InitSum →L[𝕜] b₂.c0InitSum :=
    LinearMap.mkContinuous
      { toFun := fun z ↦ C0DirectSum.mk (r2Fun z) (hr2_tend z)
        map_add' := fun z₁ z₂ ↦ C0DirectSum.ext <| funext fun k ↦ by
          rw [C0DirectSum.add_apply, C0DirectSum.mk_apply, C0DirectSum.mk_apply,
            C0DirectSum.mk_apply]
          apply Subtype.ext
          simp only [r2Fun, Submodule.coe_add, C0DirectSum.add_apply, Prod.snd_add]
        map_smul' := fun c z ↦ C0DirectSum.ext <| funext fun k ↦ by
          rw [RingHom.id_apply, C0DirectSum.smul_apply, C0DirectSum.mk_apply, C0DirectSum.mk_apply]
          apply Subtype.ext
          simp only [r2Fun, Submodule.coe_smul_of_tower, C0DirectSum.smul_apply, Prod.smul_snd] }
      1 fun z ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [one_mul, C0DirectSum.norm_le_iff (norm_nonneg z)]
        intro k
        rw [C0DirectSum.mk_apply]
        exact (norm_snd_le (z (2 * k + 1)).1).trans (C0DirectSum.norm_apply_le_norm z (2 * k + 1))
  let Φ₂ := (c0SumLpEquivC0InitSum 𝕜 2 h2ne).toContinuousLinearEquiv
  refine ⟨J₂0.comp Φ₂.toContinuousLinearMap, Φ₂.symm.toContinuousLinearMap.comp R₂0, fun y ↦ ?_⟩
  have h0 : R₂0 (J₂0 (Φ₂ y)) = Φ₂ y := C0DirectSum.ext <| funext fun k ↦ Subtype.ext <| by
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    simp only [R₂0, J₂0, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      C0DirectSum.mk_apply, r2Fun, j2Fun, hodd, ↓reduceDIte]
    exact congrArg (fun m ↦ ((Φ₂ y).toFun m).1) (by omega)
  change Φ₂.symm (R₂0 (J₂0 (Φ₂ y))) = y
  rw [h0, Φ₂.symm_apply_apply]

/-- **Sharpness of `HasUniqueUnconditionalBasis` (under standard Lean axioms)**: the Banach space
`E = lp (fun _ : ℕ ↦ 𝕜) 1 × lp (fun _ : ℕ ↦ 𝕜) 2` admits an explicit interleaved normalized
unconditional basis `b` whose initial-span $c_0$-direct sum `b.c0InitSum` contains complemented
copies of both `c0SumL1 𝕜` and `c0SumL2 𝕜`, and therefore fails the two-value complemented-subspace
dichotomy. Thus the hypothesis `HasUniqueUnconditionalBasis 𝕜 E` in
`c0InitSum_complemented_dichotomy_of_hasUniqueUnconditionalBasis` cannot be dropped. -/
theorem exists_normalizedUnconditionalBasis_not_dichotomy_c0InitSum (𝕜 : Type*) [RCLike 𝕜] :
    ∃ b : NormalizedUnconditionalBasis 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1 × lp (fun _ : ℕ ↦ 𝕜) 2),
      ¬ ∀ W : Submodule 𝕜 b.c0InitSum,
          W.ClosedComplemented → ¬ FiniteDimensional 𝕜 W →
            Nonempty (W ≃L[𝕜] C₀(ℕ, 𝕜)) ∨ Nonempty (W ≃L[𝕜] b.c0InitSum) := by
  refine ⟨interleavedL1L2Basis 𝕜, fun hdich ↦ ?_⟩
  obtain ⟨J₁, R₁, hLeft₁⟩ := interleavedL1_complemented 𝕜
  obtain ⟨J₂, R₂, hLeft₂⟩ := interleavedL2_complemented 𝕜
  let b := interleavedL1L2Basis 𝕜
  let W₁ : Submodule 𝕜 b.c0InitSum := J₁.range
  let W₂ : Submodule 𝕜 b.c0InitSum := J₂.range
  let eW₁ : c0SumL1 𝕜 ≃L[𝕜] W₁ := ContinuousLinearEquiv.equivOfInverse
    (J₁.codRestrict W₁ (LinearMap.mem_range_self J₁.toLinearMap))
    (R₁.comp W₁.subtypeL) hLeft₁ fun u ↦ Subtype.ext <| by
      obtain ⟨x, hx⟩ := u.2
      change J₁ (R₁ u.1) = u.1
      rw [← hx]; exact congrArg J₁ (hLeft₁ x)
  let eW₂ : c0SumL2 𝕜 ≃L[𝕜] W₂ := ContinuousLinearEquiv.equivOfInverse
    (J₂.codRestrict W₂ (LinearMap.mem_range_self J₂.toLinearMap))
    (R₂.comp W₂.subtypeL) hLeft₂ fun v ↦ Subtype.ext <| by
      obtain ⟨y, hy⟩ := v.2
      change J₂ (R₂ v.1) = v.1
      rw [← hy]; exact congrArg J₂ (hLeft₂ y)
  have hW₁_inf : ¬ FiniteDimensional 𝕜 W₁ := fun hfin ↦ by
    have := hfin
    obtain ⟨Jc0, _, hRJc0⟩ := isComplementedSubspaceIso_zeroAtInfty_c0SumLp (𝕜 := 𝕜) (p := 1)
    have hinj : Function.Injective Jc0 :=
      Function.LeftInverse.injective fun x ↦ DFunLike.congr_fun hRJc0 x
    have : FiniteDimensional 𝕜 (c0SumL1 𝕜) := eW₁.symm.toLinearEquiv.finiteDimensional
    exact not_finiteDimensional_zeroAtInftyNat 𝕜 (Module.Finite.of_injective Jc0.toLinearMap hinj)
  have hW₂_inf : ¬ FiniteDimensional 𝕜 W₂ := fun hfin ↦ by
    have := hfin
    obtain ⟨Jc0, _, hRJc0⟩ := isComplementedSubspaceIso_zeroAtInfty_c0SumLp (𝕜 := 𝕜) (p := 2)
    have hinj : Function.Injective Jc0 :=
      Function.LeftInverse.injective fun x ↦ DFunLike.congr_fun hRJc0 x
    have : FiniteDimensional 𝕜 (c0SumL2 𝕜) := eW₂.symm.toLinearEquiv.finiteDimensional
    exact not_finiteDimensional_zeroAtInftyNat 𝕜 (Module.Finite.of_injective Jc0.toLinearMap hinj)
  rcases hdich W₁ (J₁.closedComplemented_range_of_leftInverse R₁ hLeft₁) hW₁_inf with h₁ | h₁
  · obtain ⟨f₁⟩ := h₁
    exact (isEmpty_continuousLinearEquiv_c0SumL1_zeroAtInfty 𝕜).false (eW₁.trans f₁)
  · obtain ⟨f₁⟩ := h₁
    rcases hdich W₂ (J₂.closedComplemented_range_of_leftInverse R₂ hLeft₂) hW₂_inf with h₂ | h₂
    · obtain ⟨f₂⟩ := h₂
      exact (isEmpty_continuousLinearEquiv_c0SumL2_zeroAtInfty 𝕜).false (eW₂.trans f₂)
    · obtain ⟨f₂⟩ := h₂
      exact (isEmpty_continuousLinearEquiv_c0SumL1_c0SumL2 𝕜).false
        (eW₁.trans (f₁.trans (f₂.symm.trans eW₂.symm)))

end StandardWitnesses

/-! ### Part 2: Unified Unique-Unconditional-Basis Megatheorem and BCLT Corollaries -/

section BCLTMegatheorem

/-- **Unified Complemented-Subspace Dichotomy for Unique-Unconditional-Basis $c_0$-Direct Sums.**
Let $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ (`[RCLike 𝕜]`) and let `E` be a Banach space over
`𝕜` having a unique normalized unconditional basis up to equivalence
(`HasUniqueUnconditionalBasis 𝕜 E`). For every normalized unconditional basis `b` of `E`, every
closed, topologically complemented, infinite-dimensional subspace `W` of the initial-span
$c_0$-direct sum `b.c0InitSum` ($(\bigoplus_{n=0}^\infty \mathrm{span}_{\mathbb{K}}
\{b_0, \dots, b_n\})_{c_0}$) is topologically `𝕜`-linearly isomorphic either to `C₀(ℕ, 𝕜)` or to
`b.c0InitSum`.

By the Lindenstrauss–Zippin classification, `E` is isomorphic to $c_0$, $\ell_1$, or $\ell_2$ with
`b` equivalent to the canonical basis, so `b.c0InitSum` is isomorphic to $c_0$, `c0SumL1 𝕜`, or
`c0SumL2 𝕜`; in all three cases the complemented-subspace dichotomy holds by Pełczyński (1960),
Casazza–Kottman–Lin (1977), and Bourgain–Casazza–Lindenstrauss–Tzafriri (1985).

References:
* J. Lindenstrauss and M. Zippin, *Banach spaces with a unique unconditional basis*,
  *J. Funct. Anal.* **3** (1969), 115–125, Theorem 1.1; DOI `10.1016/0022-1236(69)90054-8`,
  MR0236668, Zbl 0167.42802.
* A. Pełczyński, *Projections in certain Banach spaces*, *Studia Math.* **19** (1960), 209–228,
  Theorem 1; DOI `10.4064/sm-19-2-209-228`, MR0126145, Zbl 0094.09302.
* P. G. Casazza, C. A. Kottman, and B.-L. Lin, *On some classes of primary Banach spaces*,
  *Canad. J. Math.* **29** (1977), 856–873, Theorems 8 and 11; DOI `10.4153/CJM-1977-088-7`,
  MR0445283, Zbl 0365.46017.
* J. Bourgain, P. G. Casazza, J. Lindenstrauss, and L. Tzafriri, *Banach spaces with a unique
  unconditional basis, up to permutation*, *Mem. Amer. Math. Soc.* **54** (1985), No. 322, §8;
  DOI `10.1090/memo/0322`, MR0782647, Zbl 0567.46007.
* J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces I*, Springer, 1977/1996,
  Theorem 2.b.10; ISBN 978-3-540-60628-4, DOI `10.1007/978-3-662-53294-2`.
* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, 2nd ed., Springer, 2016,
  Theorem 7.3.1; ISBN 978-3-319-31555-3, DOI `10.1007/978-3-319-31557-7`.
*
  (`\label{thm:c0sum-unique-ub-dichotomy}`).
-/
megatheorem c0InitSum_complemented_dichotomy_of_hasUniqueUnconditionalBasis.{u, v}
    {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E]
    (huniq : HasUniqueUnconditionalBasis 𝕜 E) (b : NormalizedUnconditionalBasis 𝕜 E)
    (W : Submodule 𝕜 b.c0InitSum) (hW : W.ClosedComplemented) (hinf : ¬ FiniteDimensional 𝕜 W) :
    Nonempty (W ≃L[𝕜] C₀(ℕ, 𝕜)) ∨ Nonempty (W ≃L[𝕜] b.c0InitSum)

@[megatheorem_corollary]
private theorem c0SumLp_complemented_dichotomy_of_unique.{u} {𝕜 : Type u} [RCLike 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (huniq : HasUniqueUnconditionalBasis 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p))
    (W : Submodule 𝕜 (c0SumLp 𝕜 p)) (hW : W.ClosedComplemented) (hinf : ¬ FiniteDimensional 𝕜 W) :
    Nonempty (W ≃L[𝕜] C₀(ℕ, 𝕜)) ∨ Nonempty (W ≃L[𝕜] c0SumLp 𝕜 p) := by
  let b := standardBasisLp 𝕜 p hp
  let e : c0SumLp 𝕜 p ≃L[𝕜] b.c0InitSum := (c0SumLpEquivC0InitSum 𝕜 p hp).toContinuousLinearEquiv
  let W' : Submodule 𝕜 b.c0InitSum := W.map e.toLinearMap
  let eW : W ≃L[𝕜] W' :=
    ContinuousLinearEquiv.equivOfInverse
      ((e.toContinuousLinearMap.comp W.subtypeL).codRestrict W' fun x ↦ ⟨x.1, x.2, rfl⟩)
      ((e.symm.toContinuousLinearMap.comp W'.subtypeL).codRestrict W fun y ↦ by
        rcases y.2 with ⟨x, hx, hxy⟩; simpa [← hxy] using hx)
      (fun x ↦ Subtype.ext (e.symm_apply_apply x.1))
      (fun y ↦ Subtype.ext (e.apply_symm_apply y.1))
  obtain ⟨P, hP⟩ := hW
  have hW' : W'.ClosedComplemented :=
    ⟨eW.toContinuousLinearMap.comp (P.comp e.symm.toContinuousLinearMap), fun y ↦ by
      rcases y with ⟨_, x, hx, rfl⟩
      apply Subtype.ext
      change e (P (e.symm (e x))) = e x
      rw [e.symm_apply_apply, hP ⟨x, hx⟩]⟩
  have hinf' : ¬ FiniteDimensional 𝕜 W' := fun hfin ↦ by
    have := hfin
    exact hinf eW.symm.toLinearEquiv.finiteDimensional
  rcases c0InitSum_complemented_dichotomy_of_hasUniqueUnconditionalBasis huniq b W' hW' hinf' with
    h | h
  · obtain ⟨f⟩ := h; exact Or.inl ⟨eW.trans f⟩
  · obtain ⟨f⟩ := h; exact Or.inr ⟨eW.trans (f.trans e.symm)⟩

/-- **Bourgain–Casazza–Lindenstrauss–Tzafriri / Casazza–Kottman–Lin `c0SumL1`
Complemented-Subspace Dichotomy.** Over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, every
topologically complemented, infinite-dimensional subspace $W$ of `c0SumL1 𝕜`
($(\bigoplus_{n=0}^\infty \ell_1^{n+1}(\mathbb{K}))_{c_0}$) is topologically
$\mathbb{K}$-linearly isomorphic either to `C₀(ℕ, 𝕜)` or to `c0SumL1 𝕜`.

Deduced from `c0InitSum_complemented_dichotomy_of_hasUniqueUnconditionalBasis` via the
Lindenstrauss–Pełczyński uniqueness of the normalized unconditional basis of $\ell_1$
(`hasUniqueUnconditionalBasis_lp_one`).

References: P. G. Casazza, C. A. Kottman, and B.-L. Lin, *On some classes of primary Banach
spaces*, *Canad. J. Math.* **29** (1977), 856–873, Theorems 8 and 11; J. Bourgain, P. G. Casazza,
J. Lindenstrauss, and L. Tzafriri, *Banach spaces with a unique unconditional basis, up to
permutation*, *Mem. Amer. Math. Soc.* **54** (1985), No. 322, §8
(`\label{thm:c0sum-bclt-l1-dichotomy}`).
-/
@[megatheorem_corollary]
theorem bclt_c0SumL1_complemented_dichotomy.{u} {𝕜 : Type u} [RCLike 𝕜]
    (W : Submodule 𝕜 (c0SumL1 𝕜)) (hW : W.ClosedComplemented) (hinf : ¬ FiniteDimensional 𝕜 W) :
    Nonempty (W ≃L[𝕜] C₀(ℕ, 𝕜)) ∨ Nonempty (W ≃L[𝕜] c0SumL1 𝕜) :=
  c0SumLp_complemented_dichotomy_of_unique 1 (by simp) (hasUniqueUnconditionalBasis_lp_one 𝕜)
    W hW hinf

/-- **Bourgain–Casazza–Lindenstrauss–Tzafriri / Casazza–Kottman–Lin `c0SumL2`
Complemented-Subspace Dichotomy.** Over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, every
topologically complemented, infinite-dimensional subspace $W$ of `c0SumL2 𝕜`
($(\bigoplus_{n=0}^\infty \ell_2^{n+1}(\mathbb{K}))_{c_0}$) is topologically
$\mathbb{K}$-linearly isomorphic either to `C₀(ℕ, 𝕜)` or to `c0SumL2 𝕜`.

Deduced from `c0InitSum_complemented_dichotomy_of_hasUniqueUnconditionalBasis` via the
Köthe–Toeplitz / Bari uniqueness of the normalized unconditional basis of $\ell_2$
(`hasUniqueUnconditionalBasis_lp_two`).

References: P. G. Casazza, C. A. Kottman, and B.-L. Lin, *On some classes of primary Banach
spaces*, *Canad. J. Math.* **29** (1977), 856–873, Theorems 8 and 11; J. Bourgain, P. G. Casazza,
J. Lindenstrauss, and L. Tzafriri, *Banach spaces with a unique unconditional basis, up to
permutation*, *Mem. Amer. Math. Soc.* **54** (1985), No. 322, §8
(`\label{thm:c0sum-bclt-l2-dichotomy}`).
-/
@[megatheorem_corollary]
theorem bclt_c0SumL2_complemented_dichotomy.{u} {𝕜 : Type u} [RCLike 𝕜]
    (W : Submodule 𝕜 (c0SumL2 𝕜)) (hW : W.ClosedComplemented) (hinf : ¬ FiniteDimensional 𝕜 W) :
    Nonempty (W ≃L[𝕜] C₀(ℕ, 𝕜)) ∨ Nonempty (W ≃L[𝕜] c0SumL2 𝕜) :=
  c0SumLp_complemented_dichotomy_of_unique 2 (by simp) (hasUniqueUnconditionalBasis_lp_two 𝕜)
    W hW hinf

/-- Joint complemented-subspace dichotomy for `c0SumL1 𝕜` and `c0SumL2 𝕜`, deduced from the
unified unique-unconditional-basis complemented-subspace dichotomy. -/
@[megatheorem_corollary]
theorem bclt_c0SumL1_and_c0SumL2_complemented_dichotomy.{u} (𝕜 : Type u) [RCLike 𝕜] :
    (∀ W : Submodule 𝕜 (c0SumL1 𝕜), W.ClosedComplemented → ¬ FiniteDimensional 𝕜 W →
      Nonempty (W ≃L[𝕜] C₀(ℕ, 𝕜)) ∨ Nonempty (W ≃L[𝕜] c0SumL1 𝕜)) ∧
    (∀ W : Submodule 𝕜 (c0SumL2 𝕜), W.ClosedComplemented → ¬ FiniteDimensional 𝕜 W →
      Nonempty (W ≃L[𝕜] C₀(ℕ, 𝕜)) ∨ Nonempty (W ≃L[𝕜] c0SumL2 𝕜)) :=
  ⟨fun W hW hinf ↦ bclt_c0SumL1_complemented_dichotomy W hW hinf,
    fun W hW hinf ↦ bclt_c0SumL2_complemented_dichotomy W hW hinf⟩

private theorem nonempty_c0_prod_c0 (𝕜 : Type*) [RCLike 𝕜] :
    Nonempty ((C₀(ℕ, 𝕜) × C₀(ℕ, 𝕜)) ≃L[𝕜] C₀(ℕ, 𝕜)) := by
  let eNat := (C0DirectSum.equivZeroAtInftyNat (𝕜 := 𝕜)).toContinuousLinearEquiv
  let eSum : C0DirectSum 𝕜 (fun _ : ℕ ↦ 𝕜) ≃L[𝕜]
      C0DirectSum 𝕜 (fun _ : ℕ ↦ 𝕜) × C0DirectSum 𝕜 (fun _ : ℕ ↦ 𝕜) :=
    ((C0DirectSum.congr (𝕜 := 𝕜) (X := fun _ : ℕ ↦ 𝕜) Equiv.natSumNatEquivNat).symm.trans
      (C0DirectSum.sumEquivProd (𝕜 := 𝕜) (fun _ : ℕ ⊕ ℕ ↦ 𝕜))).toContinuousLinearEquiv
  exact ⟨(eNat.symm.prodCongr eNat.symm).trans (eSum.symm.trans eNat)⟩

private theorem nonempty_finiteDim_prod_c0 (𝕜 : Type*) [RCLike 𝕜]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
    Nonempty ((E × C₀(ℕ, 𝕜)) ≃L[𝕜] C₀(ℕ, 𝕜)) := by
  let d : ℕ := Module.finrank 𝕜 E
  let eFin : E ≃L[𝕜] (Fin d → 𝕜) := (Module.finBasis 𝕜 E).equivFun.toContinuousLinearEquiv
  have hFin_c0 : ∀ m : ℕ, Nonempty (((Fin m → 𝕜) × C0DirectSum 𝕜 (fun _ : ℕ ↦ 𝕜)) ≃L[𝕜]
      C0DirectSum 𝕜 (fun _ : ℕ ↦ 𝕜)) := by
    intro m
    let eFinC0 : (Fin m → 𝕜) ≃L[𝕜] C0DirectSum 𝕜 (fun _ : Fin m ↦ 𝕜) :=
      ({ toFun := fun u ↦ C0DirectSum.mk u (by simp [Filter.cofinite_eq_bot])
         invFun := fun x ↦ x
         left_inv := fun _ ↦ rfl
         right_inv := fun _ ↦ rfl
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } :
        (Fin m → 𝕜) ≃ₗ[𝕜] C0DirectSum 𝕜 (fun _ : Fin m ↦ 𝕜)).toContinuousLinearEquiv
    let eSplit : C0DirectSum 𝕜 (fun _ : ℕ ↦ 𝕜) ≃L[𝕜]
        C0DirectSum 𝕜 (fun _ : Fin m ↦ 𝕜) × C0DirectSum 𝕜 (fun _ : ℕ ↦ 𝕜) :=
      ((C0DirectSum.congr (𝕜 := 𝕜) (X := fun _ : ℕ ↦ 𝕜) (finSumNatEquiv m)).symm.trans
        (C0DirectSum.sumEquivProd (𝕜 := 𝕜) (fun _ : Fin m ⊕ ℕ ↦ 𝕜))).toContinuousLinearEquiv
    exact ⟨(eFinC0.prodCongr (ContinuousLinearEquiv.refl 𝕜 _)).trans eSplit.symm⟩
  obtain ⟨eMid⟩ := hFin_c0 d
  let eNat := (C0DirectSum.equivZeroAtInftyNat (𝕜 := 𝕜)).toContinuousLinearEquiv
  exact ⟨(eFin.prodCongr eNat.symm).trans (eMid.trans eNat)⟩

private theorem nonempty_dichotomy_of_isComplementedSubspaceIso {𝕜 Z E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hBCLT : ∀ W : Submodule 𝕜 Z, W.ClosedComplemented → ¬ FiniteDimensional 𝕜 W →
      Nonempty (W ≃L[𝕜] C₀(ℕ, 𝕜)) ∨ Nonempty (W ≃L[𝕜] Z))
    (hEZ : ContinuousLinearMap.IsComplementedSubspaceIso 𝕜 E Z)
    (hinf : ¬ FiniteDimensional 𝕜 E) :
    Nonempty (E ≃L[𝕜] C₀(ℕ, 𝕜)) ∨ Nonempty (E ≃L[𝕜] Z) := by
  obtain ⟨J, R, hRJ⟩ := hEZ
  have hLeft : Function.LeftInverse R J := fun x ↦ DFunLike.congr_fun hRJ x
  have hW_comp : J.range.ClosedComplemented := J.closedComplemented_range_of_leftInverse R hLeft
  let eEW : E ≃L[𝕜] J.range := ContinuousLinearEquiv.equivOfInverse
    (J.codRestrict J.range (LinearMap.mem_range_self J.toLinearMap))
    (R.comp J.range.subtypeL) hLeft fun y ↦ Subtype.ext <| by
      obtain ⟨x, hx⟩ := y.2
      change J (R y.1) = y.1
      rw [← hx]
      exact congrArg J (hLeft x)
  have hW_inf : ¬ FiniteDimensional 𝕜 J.range := fun hfin ↦ by
    have := hfin
    exact hinf eEW.symm.toLinearEquiv.finiteDimensional
  rcases hBCLT J.range hW_comp hW_inf with hC0 | hZ
  · obtain ⟨eC0⟩ := hC0
    exact Or.inl ⟨eEW.trans eC0⟩
  · obtain ⟨eZ⟩ := hZ
    exact Or.inr ⟨eEW.trans eZ⟩

/-- **Failure of maximal projectively incomparable splitting for `c0SumL1 𝕜` and `c0SumL2 𝕜`**: if
`c0SumL1 𝕜 ≃L[𝕜] X₁ × X₂` and `c0SumL2 𝕜 ≃L[𝕜] Y₁ × Y₂` with `X₂ ≃L[𝕜] Y₂` infinite-dimensional,
then `X₁ ≃L[𝕜] c0SumL1 𝕜`, `Y₁ ≃L[𝕜] c0SumL2 𝕜`, `X₂ ≃L[𝕜] C₀(ℕ, 𝕜)`, `Y₂ ≃L[𝕜] C₀(ℕ, 𝕜)`, and
both `X₁` and `Y₁` contain a complemented subspace isomorphic to `C₀(ℕ, 𝕜)`. -/
@[megatheorem_corollary]
theorem nonempty_prod_decomp_c0SumL1_c0SumL2 {𝕜 X₁ X₂ Y₁ Y₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁] [NormedAddCommGroup Y₂] [NormedSpace 𝕜 Y₂]
    (eX : c0SumL1 𝕜 ≃L[𝕜] X₁ × X₂) (eY : c0SumL2 𝕜 ≃L[𝕜] Y₁ × Y₂)
    (e₂ : X₂ ≃L[𝕜] Y₂) (hinf : ¬ FiniteDimensional 𝕜 X₂) :
    Nonempty (X₁ ≃L[𝕜] c0SumL1 𝕜) ∧ Nonempty (Y₁ ≃L[𝕜] c0SumL2 𝕜) ∧
      Nonempty (X₂ ≃L[𝕜] C₀(ℕ, 𝕜)) ∧ Nonempty (Y₂ ≃L[𝕜] C₀(ℕ, 𝕜)) ∧
      ContinuousLinearMap.IsComplementedSubspaceIso 𝕜 C₀(ℕ, 𝕜) X₁ ∧
      ContinuousLinearMap.IsComplementedSubspaceIso 𝕜 C₀(ℕ, 𝕜) Y₁ := by
  have hInlX : ContinuousLinearMap.IsComplementedSubspaceIso 𝕜 X₁ (X₁ × X₂) :=
    ⟨ContinuousLinearMap.inl 𝕜 X₁ X₂, ContinuousLinearMap.fst 𝕜 X₁ X₂, by ext; simp⟩
  have hInrX : ContinuousLinearMap.IsComplementedSubspaceIso 𝕜 X₂ (X₁ × X₂) :=
    ⟨ContinuousLinearMap.inr 𝕜 X₁ X₂, ContinuousLinearMap.snd 𝕜 X₁ X₂, by ext; simp⟩
  have hInlY : ContinuousLinearMap.IsComplementedSubspaceIso 𝕜 Y₁ (Y₁ × Y₂) :=
    ⟨ContinuousLinearMap.inl 𝕜 Y₁ Y₂, ContinuousLinearMap.fst 𝕜 Y₁ Y₂, by ext; simp⟩
  have hInrY : ContinuousLinearMap.IsComplementedSubspaceIso 𝕜 Y₂ (Y₁ × Y₂) :=
    ⟨ContinuousLinearMap.inr 𝕜 Y₁ Y₂, ContinuousLinearMap.snd 𝕜 Y₁ Y₂, by ext; simp⟩
  have hX₁_emb : ContinuousLinearMap.IsComplementedSubspaceIso 𝕜 X₁ (c0SumL1 𝕜) :=
    hInlX.trans (ContinuousLinearMap.IsComplementedSubspaceIso.of_continuousLinearEquiv eX.symm)
  have hX₂_emb : ContinuousLinearMap.IsComplementedSubspaceIso 𝕜 X₂ (c0SumL1 𝕜) :=
    hInrX.trans (ContinuousLinearMap.IsComplementedSubspaceIso.of_continuousLinearEquiv eX.symm)
  have hY₁_emb : ContinuousLinearMap.IsComplementedSubspaceIso 𝕜 Y₁ (c0SumL2 𝕜) :=
    hInlY.trans (ContinuousLinearMap.IsComplementedSubspaceIso.of_continuousLinearEquiv eY.symm)
  have hY₂_emb : ContinuousLinearMap.IsComplementedSubspaceIso 𝕜 Y₂ (c0SumL2 𝕜) :=
    hInrY.trans (ContinuousLinearMap.IsComplementedSubspaceIso.of_continuousLinearEquiv eY.symm)
  have hinf_Y₂ : ¬ FiniteDimensional 𝕜 Y₂ := fun hfin ↦ by
    have := hfin
    exact hinf e₂.symm.toLinearEquiv.finiteDimensional
  have hX₂_dich : Nonempty (X₂ ≃L[𝕜] C₀(ℕ, 𝕜)) ∨ Nonempty (X₂ ≃L[𝕜] c0SumL1 𝕜) :=
    nonempty_dichotomy_of_isComplementedSubspaceIso bclt_c0SumL1_complemented_dichotomy hX₂_emb hinf
  have hY₂_dich : Nonempty (Y₂ ≃L[𝕜] C₀(ℕ, 𝕜)) ∨ Nonempty (Y₂ ≃L[𝕜] c0SumL2 𝕜) :=
    nonempty_dichotomy_of_isComplementedSubspaceIso bclt_c0SumL2_complemented_dichotomy
      hY₂_emb hinf_Y₂
  have hX₂_C0 : Nonempty (X₂ ≃L[𝕜] C₀(ℕ, 𝕜)) := by
    rcases hX₂_dich with hX | hX
    · exact hX
    · obtain ⟨f⟩ := hX
      rcases hY₂_dich with hY | hY
      · obtain ⟨g⟩ := hY
        exact ((isEmpty_continuousLinearEquiv_c0SumL1_zeroAtInfty 𝕜).false
          (f.symm.trans (e₂.trans g))).elim
      · obtain ⟨g⟩ := hY
        exact ((isEmpty_continuousLinearEquiv_c0SumL1_c0SumL2 𝕜).false
          (f.symm.trans (e₂.trans g))).elim
  obtain ⟨fX₂⟩ := hX₂_C0
  let fY₂ : Y₂ ≃L[𝕜] C₀(ℕ, 𝕜) := e₂.symm.trans fX₂
  obtain ⟨eC0Prod⟩ := nonempty_c0_prod_c0 𝕜
  have hX₁_inf : ¬ FiniteDimensional 𝕜 X₁ := fun hfin ↦ by
    have := hfin
    obtain ⟨eFin⟩ := nonempty_finiteDim_prod_c0 𝕜 X₁
    exact (isEmpty_continuousLinearEquiv_c0SumL1_zeroAtInfty 𝕜).false
      (eX.trans (((ContinuousLinearEquiv.refl 𝕜 X₁).prodCongr fX₂).trans eFin))
  have hY₁_inf : ¬ FiniteDimensional 𝕜 Y₁ := fun hfin ↦ by
    have := hfin
    obtain ⟨eFin⟩ := nonempty_finiteDim_prod_c0 𝕜 Y₁
    exact (isEmpty_continuousLinearEquiv_c0SumL2_zeroAtInfty 𝕜).false
      (eY.trans (((ContinuousLinearEquiv.refl 𝕜 Y₁).prodCongr fY₂).trans eFin))
  have hX₁_iso : Nonempty (X₁ ≃L[𝕜] c0SumL1 𝕜) := by
    rcases nonempty_dichotomy_of_isComplementedSubspaceIso
        bclt_c0SumL1_complemented_dichotomy hX₁_emb hX₁_inf with hX₁ | hX₁
    · obtain ⟨fX₁⟩ := hX₁
      exact ((isEmpty_continuousLinearEquiv_c0SumL1_zeroAtInfty 𝕜).false
        (eX.trans ((fX₁.prodCongr fX₂).trans eC0Prod))).elim
    · exact hX₁
  have hY₁_iso : Nonempty (Y₁ ≃L[𝕜] c0SumL2 𝕜) := by
    rcases nonempty_dichotomy_of_isComplementedSubspaceIso
        bclt_c0SumL2_complemented_dichotomy hY₁_emb hY₁_inf with hY₁ | hY₁
    · obtain ⟨fY₁⟩ := hY₁
      exact ((isEmpty_continuousLinearEquiv_c0SumL2_zeroAtInfty 𝕜).false
        (eY.trans ((fY₁.prodCongr fY₂).trans eC0Prod))).elim
    · exact hY₁
  obtain ⟨eX₁⟩ := hX₁_iso
  obtain ⟨eY₁⟩ := hY₁_iso
  refine ⟨⟨eX₁⟩, ⟨eY₁⟩, ⟨fX₂⟩, ⟨fY₂⟩, ?_, ?_⟩
  · exact (isComplementedSubspaceIso_zeroAtInfty_c0SumLp (𝕜 := 𝕜) (p := 1)).trans
      (ContinuousLinearMap.IsComplementedSubspaceIso.of_continuousLinearEquiv eX₁.symm)
  · exact (isComplementedSubspaceIso_zeroAtInfty_c0SumLp (𝕜 := 𝕜) (p := 2)).trans
      (ContinuousLinearMap.IsComplementedSubspaceIso.of_continuousLinearEquiv eY₁.symm)

/-- Topological-complement form of `PaperLib.NormedSpace.nonempty_prod_decomp_c0SumL1_c0SumL2`
for internal direct-sum decompositions `c0SumL1 𝕜 = X₁ ⊕ X₂` and `c0SumL2 𝕜 = Y₁ ⊕ Y₂`. -/
@[megatheorem_corollary]
theorem nonempty_isTopCompl_decomp_c0SumL1_c0SumL2 {𝕜 : Type*} [RCLike 𝕜]
    {X₁ X₂ : Submodule 𝕜 (c0SumL1 𝕜)} {Y₁ Y₂ : Submodule 𝕜 (c0SumL2 𝕜)}
    (hX12 : X₁.IsTopCompl X₂) (hY12 : Y₁.IsTopCompl Y₂)
    (e₂ : X₂ ≃L[𝕜] Y₂) (hinf : ¬ FiniteDimensional 𝕜 X₂) :
    Nonempty (X₁ ≃L[𝕜] c0SumL1 𝕜) ∧ Nonempty (Y₁ ≃L[𝕜] c0SumL2 𝕜) ∧
      Nonempty (X₂ ≃L[𝕜] C₀(ℕ, 𝕜)) ∧ Nonempty (Y₂ ≃L[𝕜] C₀(ℕ, 𝕜)) ∧
      ContinuousLinearMap.IsComplementedSubspaceIso 𝕜 C₀(ℕ, 𝕜) X₁ ∧
      ContinuousLinearMap.IsComplementedSubspaceIso 𝕜 C₀(ℕ, 𝕜) Y₁ :=
  nonempty_prod_decomp_c0SumL1_c0SumL2
    (Submodule.prodEquivOfIsTopCompl X₁ X₂ hX12).symm
    (Submodule.prodEquivOfIsTopCompl Y₁ Y₂ hY12).symm e₂ hinf

end BCLTMegatheorem

end PaperLib.NormedSpace

end
