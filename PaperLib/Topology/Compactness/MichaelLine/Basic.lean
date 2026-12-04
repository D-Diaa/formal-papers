module

public import PaperLib.Topology.ContinuousMap.PointwiseConvergence
public import PaperLib.Topology.Compactness.MichaelLine.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.LocallyConvex

import Mathlib.Data.Finsupp.Encodable
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Instances.Irrational
import PaperLib.Analysis.LocallyConvex.FreeSpace.BuchwalterSchmets

/-!
# Separability of $C_p(M, \mathbb{R})$ and a Closed Non-Separable Subspace

This module establishes a general separability criterion for $C_p(X, \mathbb{R})$ and
$C_p(X, \mathbb{C})$ whenever $X$ admits a continuous injection into $\mathbb{R}$, specializes it
to the Michael line $M = \mathrm{PaperLib.Topology.MichaelLine}$ and its irrational subspace, and
proves via Baire category that the closed linear subspace $M_0 \subseteq C_p(M, \mathbb{k})$ of
continuous functions vanishing on $\mathbb{Q}$ is not separable. This yields a closed non-separable
locally convex subspace inside the separable locally convex space $C_p(M, \mathbb{R})$ under
standard Lean axioms.

## Main declarations

* `PaperLib.PointwiseContinuousMap.separableSpace_of_continuous_injective_real`,
  `PaperLib.PointwiseContinuousMap.separableSpace_of_continuous_injective_complex`: if $X$ admits a
  continuous injection into $\mathbb{R}$, then $C_p(X, \mathbb{R})$ and $C_p(X, \mathbb{C})$ are
  separable (via rational-coefficient polynomials and Lagrange interpolation).
* `PaperLib.PointwiseContinuousMap.separableSpace_michaelLine_real`,
  `PaperLib.PointwiseContinuousMap.separableSpace_michaelLine_complex`,
  `PaperLib.PointwiseContinuousMap.separableSpace_irrational_real`,
  `PaperLib.PointwiseContinuousMap.separableSpace_irrational_complex`: separability of
  $C_p(M, \mathbb{R})$, $C_p(M, \mathbb{C})$, and the corresponding spaces on
  $\{x \in M \mid \mathrm{Irrational}(x)\}$ for $M = \mathrm{PaperLib.Topology.MichaelLine}$.
* `PaperLib.PointwiseContinuousMap.vanishingOnRationalsSubmodule`,
  `PaperLib.PointwiseContinuousMap.mem_vanishingOnRationalsSubmodule`,
  `PaperLib.PointwiseContinuousMap.coe_vanishingOnRationalsSubmodule`,
  `PaperLib.PointwiseContinuousMap.isClosed_vanishingOnRationals`,
  `PaperLib.PointwiseContinuousMap.not_separableSpace_vanishingOnRationals`,
  `PaperLib.PointwiseContinuousMap.michaelLine_closed_nonseparable_subspace`: the closed linear
  subspace $M_0 = \{f \in C_p(M, \mathbb{k}) \mid \forall q \in \mathbb{Q},\, f(q) = 0\}$ is not
  separable, yielding a closed non-separable locally convex subspace inside the separable locally
  convex space $C_p(M, \mathbb{R})$.

## References

* E. A. Michael, *The product of a normal space and a metric space need not be normal*,
  Bull. Amer. Math. Soc. **69** (1963), 375–376.
* A. V. Arhangel'skii, *Topological Function Spaces*, Kluwer Academic Publishers, 1992,
  DOI `10.1007/978-94-011-2598-7`.
* N. Bourbaki, *Topological Vector Spaces: Chapters 1–5*, Springer-Verlag, 1987,
  ISBN `3-540-13627-4`.
* R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, 1989,
  ISBN `3-88538-006-4`.
-/

public section

open Filter Set Topology TopologicalSpace
open PaperLib.Topology
open _root_.PointwiseContinuousMap

namespace PaperLib.PointwiseContinuousMap

section Separability

private noncomputable def evalRatPoly {X : Type*} [TopologicalSpace X]
    (φ : X → ℝ) (hφ_cont : Continuous φ) (P : Polynomial ℚ) :
    _root_.PointwiseContinuousMap X ℝ :=
  ofContinuousMap
    ⟨fun x ↦ P.eval₂ (Rat.castHom ℝ) (φ x),
      (P.continuous_eval₂ (Rat.castHom ℝ)).comp hφ_cont⟩

private lemma evalRatPoly_apply {X : Type*} [TopologicalSpace X]
    (φ : X → ℝ) (hφ_cont : Continuous φ) (P : Polynomial ℚ) (x : X) :
    evalRatPoly φ hφ_cont P x = P.eval₂ (Rat.castHom ℝ) (φ x) := rfl

private lemma denseRange_evalRatPoly {X : Type*} [TopologicalSpace X]
    {φ : X → ℝ} (hφ_cont : Continuous φ) (hφ_inj : Function.Injective φ) :
    DenseRange (evalRatPoly φ hφ_cont) := by
  classical
  refine dense_iff_inter_open.mpr fun U hU_open ⟨f, hfU⟩ ↦ ?_
  obtain ⟨W, hW_open, rfl⟩ := isInducing_coeFn.isOpen_iff.mp hU_open
  obtain ⟨s, u, hu, hpi_sub⟩ := isOpen_pi_iff.mp hW_open (⇑f) hfU
  have hδ_exists : ∀ x : X, ∃ δ : ℝ, 0 < δ ∧ (x ∈ s → Metric.ball (f x) δ ⊆ u x) := by
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (hu x hx).1 (f x) (hu x hx).2
      exact ⟨δ, hδ_pos, fun _ ↦ hball⟩
    · exact ⟨1, one_pos, fun hx' ↦ (hx hx').elim⟩
  choose δ hδ_pos hδ_sub using hδ_exists
  let ε : ℝ := if hs : s.Nonempty then s.inf' hs δ else 1
  have hε_pos : 0 < ε := by
    by_cases hs : s.Nonempty
    · simp only [ε, dite_eq_left hs, Finset.lt_inf'_iff]
      intro x _
      exact hδ_pos x
    · simp [ε, hs]
  let Q : Polynomial ℝ := Lagrange.interpolate s φ (fun x ↦ f x)
  have hQ_eval : ∀ x ∈ s, Q.eval (φ x) = f x := fun x hx ↦
    Lagrange.eval_interpolate_at_node (fun y ↦ f y) hφ_inj.injOn hx
  let B : ℝ := 1 + ∑ x ∈ s, |φ x|
  have hB_one : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hB_pow_pos : 0 < B ^ Q.natDegree := pow_pos (by linarith) _
  let η : ℝ := ε / ((Q.natDegree + 1 : ℝ) * B ^ Q.natDegree)
  have hη_pos : 0 < η := by positivity
  have hq_exists : ∀ i : ℕ, ∃ q : ℚ, |(q : ℝ) - Q.coeff i| < η := fun i ↦ by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : Q.coeff i - η < Q.coeff i + η)
    exact ⟨q, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hq_exists
  let P : Polynomial ℚ :=
    ∑ i ∈ Finset.range (Q.natDegree + 1), Polynomial.monomial i (q i)
  refine ⟨evalRatPoly φ hφ_cont P, hpi_sub fun x hx ↦ ?_, Set.mem_range_self P⟩
  have hε_le : ε ≤ δ x := by
    have hs : s.Nonempty := ⟨x, hx⟩
    simp only [ε, dite_eq_left hs]
    exact Finset.inf'_le δ hx
  have hx_le_B : |φ x| ≤ B :=
    (Finset.single_le_sum (f := fun y ↦ |φ y|) (fun _ _ ↦ abs_nonneg _) hx).trans
      (le_add_of_nonneg_left zero_le_one)
  have hP_eval :
      evalRatPoly φ hφ_cont P x =
        ∑ i ∈ Finset.range (Q.natDegree + 1), (q i : ℝ) * (φ x) ^ i := by
    simp only [evalRatPoly_apply, P, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]
    rfl
  have hQ_sum :
      Q.eval (φ x) = ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * (φ x) ^ i :=
    Polynomial.eval_eq_sum_range (φ x)
  have hdist : dist (evalRatPoly φ hφ_cont P x) (f x) < ε := by
    rw [Real.dist_eq, ← hQ_eval x hx, hP_eval, hQ_sum, ← Finset.sum_sub_distrib]
    have hterm_le :
        |∑ i ∈ Finset.range (Q.natDegree + 1),
            ((q i : ℝ) * (φ x) ^ i - Q.coeff i * (φ x) ^ i)| ≤
          ∑ i ∈ Finset.range (Q.natDegree + 1), |(q i : ℝ) - Q.coeff i| * |φ x| ^ i := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← sub_mul, abs_mul, abs_pow]
    refine hterm_le.trans_lt ?_
    have hsum_lt :
        ∑ i ∈ Finset.range (Q.natDegree + 1), |(q i : ℝ) - Q.coeff i| * |φ x| ^ i <
          ∑ _ ∈ Finset.range (Q.natDegree + 1), η * B ^ Q.natDegree := by
      refine Finset.sum_lt_sum_of_nonempty
        (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)) fun i hi ↦ ?_
      have hi_le : i ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpow_le : |φ x| ^ i ≤ B ^ Q.natDegree :=
        (pow_le_pow_left₀ (abs_nonneg _) hx_le_B i).trans (pow_le_pow_right₀ hB_one hi_le)
      have h1 :
          |(q i : ℝ) - Q.coeff i| * |φ x| ^ i ≤ |(q i : ℝ) - Q.coeff i| * B ^ Q.natDegree :=
        mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
      have h2 : |(q i : ℝ) - Q.coeff i| * B ^ Q.natDegree < η * B ^ Q.natDegree :=
        mul_lt_mul_of_pos_right (hq i) hB_pow_pos
      exact h1.trans_lt h2
    refine hsum_lt.trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    simp only [η]
    field_simp
  exact hδ_sub x hx (Metric.mem_ball.mpr (hdist.trans_le hε_le))

/-- If $X$ admits a continuous injection $\varphi : X \to \mathbb{R}$, then $C_p(X, \mathbb{R})$
is separable (witnessed by rational-coefficient polynomials evaluated along $\varphi$). -/
theorem separableSpace_of_continuous_injective_real {X : Type*} [TopologicalSpace X]
    {φ : X → ℝ} (hφ_cont : Continuous φ) (hφ_inj : Function.Injective φ) :
    SeparableSpace (_root_.PointwiseContinuousMap X ℝ) := by
  have : Countable (Polynomial ℚ) := by
    let f : Polynomial ℚ → ℕ →₀ ℚ := fun P ↦
      Finsupp.onFinset P.support P.coeff fun _ h ↦ Polynomial.mem_support_iff.mpr h
    exact Function.Injective.countable (f := f) fun P Q h ↦ by
      ext n
      exact DFunLike.congr_fun h n
  exact SeparableSpace.of_denseRange (evalRatPoly φ hφ_cont)
    (denseRange_evalRatPoly hφ_cont hφ_inj)

/-- If $X$ admits a continuous injection $\varphi : X \to \mathbb{R}$, then $C_p(X, \mathbb{C})$
is separable. -/
theorem separableSpace_of_continuous_injective_complex {X : Type*} [TopologicalSpace X]
    {φ : X → ℝ} (hφ_cont : Continuous φ) (hφ_inj : Function.Injective φ) :
    SeparableSpace (_root_.PointwiseContinuousMap X ℂ) := by
  have : SeparableSpace (_root_.PointwiseContinuousMap X ℝ) :=
    separableSpace_of_continuous_injective_real hφ_cont hφ_inj
  let eC : ℂ ≃ₜ+ ℝ × ℝ :=
    { Complex.equivRealProdCLM.toLinearEquiv.toAddEquiv with
      continuous_toFun := Complex.equivRealProdCLM.continuous
      continuous_invFun := Complex.equivRealProdCLM.symm.continuous }
  let e : _root_.PointwiseContinuousMap X ℂ ≃ₜ+
      _root_.PointwiseContinuousMap X ℝ × _root_.PointwiseContinuousMap X ℝ :=
    (congrRightAdd X eC).trans (prodAddEquiv X ℝ ℝ)
  exact e.symm.surjective.denseRange.separableSpace e.continuous_invFun

/-- $C_p(\mathrm{MichaelLine}, \mathbb{R})$ is separable. -/
theorem separableSpace_michaelLine_real :
    SeparableSpace (_root_.PointwiseContinuousMap MichaelLine ℝ) :=
  separableSpace_of_continuous_injective_real
    MichaelLine.continuous_toReal MichaelLine.toReal_injective

/-- $C_p(\mathrm{MichaelLine}, \mathbb{C})$ is separable. -/
theorem separableSpace_michaelLine_complex :
    SeparableSpace (_root_.PointwiseContinuousMap MichaelLine ℂ) :=
  separableSpace_of_continuous_injective_complex
    MichaelLine.continuous_toReal MichaelLine.toReal_injective

/-- $C_p(\{x \in \mathrm{MichaelLine} \mid \mathrm{Irrational}(x)\}, \mathbb{R})$ is
separable. -/
theorem separableSpace_irrational_real :
    SeparableSpace (_root_.PointwiseContinuousMap {x : MichaelLine // Irrational x.toReal} ℝ) :=
  separableSpace_of_continuous_injective_real
    (MichaelLine.continuous_toReal.comp continuous_subtype_val)
    (MichaelLine.toReal_injective.comp Subtype.val_injective)

/-- $C_p(\{x \in \mathrm{MichaelLine} \mid \mathrm{Irrational}(x)\}, \mathbb{C})$ is
separable. -/
theorem separableSpace_irrational_complex :
    SeparableSpace (_root_.PointwiseContinuousMap {x : MichaelLine // Irrational x.toReal} ℂ) :=
  separableSpace_of_continuous_injective_complex
    (MichaelLine.continuous_toReal.comp continuous_subtype_val)
    (MichaelLine.toReal_injective.comp Subtype.val_injective)

end Separability

section VanishingOnRationals

/-- The submodule of continuous maps `MichaelLine → 𝕜` that vanish at every rational point
`MichaelLine.ofRat q`. -/
@[expose]
def vanishingOnRationalsSubmodule (𝕜 : Type*) [Semiring 𝕜] [TopologicalSpace 𝕜]
    [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜] :
    Submodule 𝕜 (_root_.PointwiseContinuousMap MichaelLine 𝕜) where
  carrier := {f | ∀ q : ℚ, f (MichaelLine.ofRat q) = 0}
  add_mem' hf hg q := by simp [hf q, hg q]
  zero_mem' _ := rfl
  smul_mem' c _ hf q := by simp [hf q]

@[simp, grind =]
theorem mem_vanishingOnRationalsSubmodule {𝕜 : Type*} [Semiring 𝕜] [TopologicalSpace 𝕜]
    [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜] {f : _root_.PointwiseContinuousMap MichaelLine 𝕜} :
    f ∈ vanishingOnRationalsSubmodule 𝕜 ↔ ∀ q : ℚ, f (MichaelLine.ofRat q) = 0 := Iff.rfl

@[simp]
theorem coe_vanishingOnRationalsSubmodule (𝕜 : Type*) [Semiring 𝕜] [TopologicalSpace 𝕜]
    [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜] :
    (vanishingOnRationalsSubmodule 𝕜 : Set (_root_.PointwiseContinuousMap MichaelLine 𝕜)) =
      {f | ∀ q : ℚ, f (MichaelLine.ofRat q) = 0} := rfl

/-- When $\mathbb{k}$ is $T_1$, `vanishingOnRationalsSubmodule 𝕜` is closed in
$C_p(\mathrm{MichaelLine}, \mathbb{k})$. -/
theorem isClosed_vanishingOnRationals (𝕜 : Type*) [Semiring 𝕜] [TopologicalSpace 𝕜]
    [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜] [T1Space 𝕜] :
    IsClosed
      (vanishingOnRationalsSubmodule 𝕜 : Set (_root_.PointwiseContinuousMap MichaelLine 𝕜)) := by
  have hEq :
      (vanishingOnRationalsSubmodule 𝕜 : Set (_root_.PointwiseContinuousMap MichaelLine 𝕜)) =
        ⋂ q : ℚ,
          (fun f : _root_.PointwiseContinuousMap MichaelLine 𝕜 ↦ f (MichaelLine.ofRat q)) ⁻¹'
            ({0} : Set 𝕜) := by
    ext f
    simp
  rw [hEq]
  exact isClosed_iInter fun q ↦
    isClosed_singleton.preimage
      (_root_.PointwiseContinuousMap.continuous_eval_const (MichaelLine.ofRat q))

/-- When $\mathbb{k}$ is a nontrivial $T_1$ first-countable topological semiring with continuous
addition and scalar multiplication, the closed subspace `vanishingOnRationalsSubmodule 𝕜` of
$C_p(\mathrm{MichaelLine}, \mathbb{k})$ is **not** separable. -/
theorem not_separableSpace_vanishingOnRationals (𝕜 : Type*) [Semiring 𝕜] [Nontrivial 𝕜]
    [TopologicalSpace 𝕜] [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜]
    [T1Space 𝕜] [FirstCountableTopology 𝕜] :
    ¬ SeparableSpace (vanishingOnRationalsSubmodule 𝕜) := by
  intro hsep
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense (vanishingOnRationalsSubmodule 𝕜)
  obtain ⟨V, hV⟩ := (nhds (0 : 𝕜)).exists_antitone_basis
  let W : ℕ → Set 𝕜 := fun m ↦ interior (V m)
  have hW_open : ∀ m, IsOpen (W m) := fun _ ↦ isOpen_interior
  have hW_mem : ∀ m, (0 : 𝕜) ∈ W m := fun m ↦ mem_of_mem_nhds (interior_mem_nhds.mpr (hV.mem m))
  have hW_zero : ∀ y : 𝕜, (∀ m : ℕ, y ∈ W m) → y = 0 := by
    intro y hy
    by_contra hne
    have hnhds : ({y}ᶜ : Set 𝕜) ∈ 𝓝 (0 : 𝕜) :=
      isClosed_singleton.isOpen_compl.mem_nhds (Set.mem_compl_singleton_iff.mpr (Ne.symm hne))
    obtain ⟨m, hm⟩ := hV.mem_iff.mp hnhds
    exact (hm (interior_subset (hy m))) rfl
  let U : vanishingOnRationalsSubmodule 𝕜 → ℕ → Set ℝ :=
    fun f m ↦ (closure {r : ℝ | f.1 (MichaelLine.ofReal r) ∉ W m})ᶜ
  have hU_open : ∀ f m, IsOpen (U f m) := fun _ _ ↦ isClosed_closure.isOpen_compl
  have hU_rat : ∀ f m (q : ℚ), (q : ℝ) ∈ U f m := by
    intro f m q
    have hfq : f.1 (MichaelLine.ofRat q) ∈ W m := by
      rw [mem_vanishingOnRationalsSubmodule.mp f.2 q]
      exact hW_mem m
    have hnhds : f.1 ⁻¹' W m ∈ 𝓝 (MichaelLine.ofRat q) :=
      f.1.continuous.continuousAt.preimage_mem_nhds ((hW_open m).mem_nhds hfq)
    obtain ⟨O, hO_open, hqO, hO_sub⟩ := MichaelLine.mem_nhds_ofRat_iff.mp hnhds
    intro hcl
    obtain ⟨r, hrO, hrf⟩ := mem_closure_iff.mp hcl O hO_open hqO
    exact hrf (hO_sub hrO)
  have hU_dense : ∀ f m, Dense (U f m) := fun f m ↦
    Rat.denseRange_cast.mono (Set.range_subset_iff.mpr (hU_rat f m))
  let 𝒮 : Set (Set ℝ) :=
    (⋃ f ∈ D, Set.range (U f)) ∪ Set.range (fun q : ℚ ↦ ({(q : ℝ)}ᶜ : Set ℝ))
  have h𝒮_cnt : 𝒮.Countable :=
    (hDc.biUnion fun _ _ ↦ Set.countable_range _).union (Set.countable_range _)
  have h𝒮_open : ∀ S ∈ 𝒮, IsOpen S := by
    rintro S (hS | ⟨q, rfl⟩)
    · rcases Set.mem_iUnion₂.mp hS with ⟨f, _, m, rfl⟩
      exact hU_open f m
    · exact isClosed_singleton.isOpen_compl
  have h𝒮_dense : ∀ S ∈ 𝒮, Dense S := by
    rintro S (hS | ⟨q, rfl⟩)
    · rcases Set.mem_iUnion₂.mp hS with ⟨f, _, m, rfl⟩
      exact hU_dense f m
    · exact dense_irrational.mono
        (show {r : ℝ | Irrational r} ⊆ {(q : ℝ)}ᶜ from
          fun r hr hqr ↦ hr ⟨q, (Set.mem_singleton_iff.mp hqr).symm⟩)
  obtain ⟨r₀, hr₀⟩ := (dense_sInter_of_isOpen h𝒮_open h𝒮_cnt h𝒮_dense).nonempty
  have hr₀_irr : Irrational r₀ := by
    rintro ⟨q, rfl⟩
    have hq_mem : ({(q : ℝ)}ᶜ : Set ℝ) ∈ 𝒮 := Or.inr ⟨q, rfl⟩
    exact (hr₀ _ hq_mem) rfl
  have hr₀_vanish : ∀ f ∈ D, f.1 (MichaelLine.ofReal r₀) = 0 := by
    intro f hfD
    refine hW_zero _ fun m ↦ ?_
    have hU_mem : U f m ∈ 𝒮 := Or.inl (Set.mem_iUnion₂.mpr ⟨f, hfD, m, rfl⟩)
    have hr₀_U : r₀ ∈ U f m := hr₀ _ hU_mem
    by_contra hnot
    exact hr₀_U (subset_closure hnot)
  let x₀ : MichaelLine := MichaelLine.ofReal r₀
  have hx₀_irr : Irrational x₀.toReal := by simpa [x₀] using hr₀_irr
  let g₀ : _root_.PointwiseContinuousMap MichaelLine 𝕜 :=
    ofContinuousMap
      ⟨Set.indicator {x₀} (fun _ ↦ (1 : 𝕜)), MichaelLine.indicator_singleton_continuous hx₀_irr⟩
  have hg₀_mem : g₀ ∈ vanishingOnRationalsSubmodule 𝕜 := by
    intro q
    have hne : MichaelLine.ofRat q ≠ x₀ := by
      intro heq
      exact hr₀_irr ⟨q, by simpa [x₀] using congrArg MichaelLine.toReal heq⟩
    simp [g₀, hne]
  let g : vanishingOnRationalsSubmodule 𝕜 := ⟨g₀, hg₀_mem⟩
  let O : Set (vanishingOnRationalsSubmodule 𝕜) :=
    Subtype.val ⁻¹' subbaseSet x₀ ({(0 : 𝕜)}ᶜ)
  have hO_open : IsOpen O :=
    (isOpen_subbaseSet isClosed_singleton.isOpen_compl).preimage continuous_subtype_val
  have hgO : g ∈ O := by
    have h1 : g.1 x₀ = 1 := by simp [g, g₀]
    simp [O, h1]
  obtain ⟨f, hfO, hfD⟩ := hDd.inter_open_nonempty O hO_open ⟨g, hgO⟩
  exact hfO (hr₀_vanish f hfD)

/-- Combined real result: $C_p(\mathrm{MichaelLine}, \mathbb{R})$ is a separable locally convex
space, whereas `vanishingOnRationalsSubmodule ℝ` is a closed locally convex subspace that fails
to be separable. -/
theorem michaelLine_closed_nonseparable_subspace :
    SeparableSpace (_root_.PointwiseContinuousMap MichaelLine ℝ) ∧
      LocallyConvexSpace ℝ (_root_.PointwiseContinuousMap MichaelLine ℝ) ∧
      IsClosed
        (vanishingOnRationalsSubmodule ℝ : Set (_root_.PointwiseContinuousMap MichaelLine ℝ)) ∧
      LocallyConvexSpace ℝ (vanishingOnRationalsSubmodule ℝ) ∧
      ¬ SeparableSpace (vanishingOnRationalsSubmodule ℝ) :=
  ⟨separableSpace_michaelLine_real, inferInstance, isClosed_vanishingOnRationals ℝ,
    inferInstance, not_separableSpace_vanishingOnRationals ℝ⟩

end VanishingOnRationals

end PaperLib.PointwiseContinuousMap
