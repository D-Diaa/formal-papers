/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.InteractingParticleSystem.InterchangeProcess
public import Mathlib.GroupTheory.Perm.Support

/-!
# The Block Shuffle Process on the Symmetric Group and Piras' Spectral Gap Conjecture

This module defines the continuous-time block shuffle process on the symmetric group
$\mathrm{Equiv.Perm}\, V$ of a finite vertex set $V$ with subset weight function
$\alpha : \mathrm{Finset}\, V \to \mathbb{R}_{\ge 0}$, its right-action quotient Markov chains on
the left-coset space $\mathrm{Equiv.Perm}\, V / H$, and Piras' open block-shuffle spectral gap
conjecture.

## Main declarations

* `ProbabilityTheory.euclideanJumpGenerator`: Markov jump generator
  $(\mathcal{L}_q f)(x) = \sum_{y \in \Omega} q(x, y)(f(y) - f(x))$ on $\ell^2(\Omega, \mathbb{C})$.
* `ProbabilityTheory.blockShuffleStepWeight`: step weight
  $C_G(g) = \sum_{g.\mathrm{support} \subseteq A} \alpha(A)$ for $g \ne 1$ and $C_G(1) = 0$.
* `ProbabilityTheory.blockShuffleStepWeight_inv`: inversion symmetry $C_G(g^{-1}) = C_G(g)$.
* `ProbabilityTheory.blockShuffleStepWeight_swap_of_card_gt_two_eq_zero`,
  `ProbabilityTheory.blockShuffleStepWeight_eq_zero_of_two_lt_support_card`: reduction to
  transposition weights when $\alpha(A) = 0$ for all $|A| > 2$.
* `ProbabilityTheory.blockShuffleRate`, `ProbabilityTheory.blockShuffleGenerator`,
  `ProbabilityTheory.blockShuffleSpectralGap`: jump rate kernel, linear generator on
  $\ell^2(\mathrm{Equiv.Perm}\, V, \mathbb{C})$, and variational spectral gap of the block shuffle
  process.
* `ProbabilityTheory.PermRightCoset`, `ProbabilityTheory.blockShuffleCosetRate`,
  `ProbabilityTheory.blockShuffleCosetGenerator`,
  `ProbabilityTheory.blockShuffleCosetSpectralGap`: right-action quotient process on left cosets
  $\mathrm{Equiv.Perm}\, V / H$ and its variational spectral gap.
* `ProbabilityTheory.permPointStabilizer`: the point-stabilizer subgroup
  $\{g \in \mathrm{Equiv.Perm}\, V \mid g(v_0) = v_0\}$.
* `ProbabilityTheory.BlockShuffleSpectralGapConjectureAt`: Piras' open conjecture asserting that
  for every non-negative block weight $\alpha$, every vertex $v_0 \in V$, and every subgroup
  $H \le \mathrm{permPointStabilizer}(v_0)$, the quotient spectral gap on
  $\mathrm{Equiv.Perm}\, V / H$ equals the full block-shuffle spectral gap on
  $\mathrm{Equiv.Perm}\, V$.

## Formalization notes

None.
-/

public section

noncomputable section

namespace ProbabilityTheory

section EuclideanJumpGenerator

variable {Ω : Type*} [Fintype Ω]

/-- The continuous-time Markov jump generator on $\ell^2(\Omega, \mathbb{C})$ associated with a real
transition rate kernel $q : \Omega \to \Omega \to \mathbb{R}$, given by
$(\mathcal{L}_q f)(x) = \sum_{y \in \Omega} q(x, y) (f(y) - f(x))$
(`\label{def:ips-block-shuffle-generator-gap}`). -/
def euclideanJumpGenerator (q : Ω → Ω → ℝ) :
    Module.End ℂ (EuclideanSpace ℂ Ω) where
  toFun f := WithLp.toLp 2 (fun x ↦ ∑ y : Ω, (q x y : ℂ) * (f y - f x))
  map_add' f g := by
    ext x
    simp only [WithLp.ofLp_add, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  map_smul' c f := by
    ext x
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring

@[simp, grind =]
theorem euclideanJumpGenerator_apply (q : Ω → Ω → ℝ) (f : EuclideanSpace ℂ Ω) (x : Ω) :
    euclideanJumpGenerator q f x = ∑ y : Ω, (q x y : ℂ) * (f y - f x) := by
  rfl

@[simp]
theorem euclideanJumpGenerator_constOne (q : Ω → Ω → ℝ) :
    euclideanJumpGenerator q (constOne Ω) = 0 := by
  ext x
  simp

end EuclideanJumpGenerator

section BlockShuffle

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The step weight $C_G(g)$ of a permutation $g \in \mathrm{Equiv.Perm}\, V$ in the block shuffle
process with subset weight $\alpha : \mathrm{Finset}\, V \to \mathbb{R}$: zero at the identity
$g = 1$, and $\sum_{g.\mathrm{support} \subseteq A} \alpha(A)$ for $g \ne 1$
(`\label{def:ips-block-shuffle-step-weight}`). -/
def blockShuffleStepWeight (α : Finset V → ℝ) (g : Equiv.Perm V) : ℝ :=
  if g = 1 then 0 else
    ∑ A ∈ Finset.univ.filter (fun A : Finset V ↦ g.support ⊆ A), α A

theorem blockShuffleStepWeight_def (α : Finset V → ℝ) (g : Equiv.Perm V) :
    blockShuffleStepWeight α g =
      if g = 1 then 0 else
        ∑ A ∈ Finset.univ.filter (fun A : Finset V ↦ g.support ⊆ A), α A := by
  rfl

@[simp, grind =]
theorem blockShuffleStepWeight_one (α : Finset V → ℝ) :
    blockShuffleStepWeight α 1 = 0 := by
  simp [blockShuffleStepWeight]

theorem blockShuffleStepWeight_of_ne_one (α : Finset V → ℝ) {g : Equiv.Perm V} (hg : g ≠ 1) :
    blockShuffleStepWeight α g =
      ∑ A ∈ Finset.univ.filter (fun A : Finset V ↦ g.support ⊆ A), α A := by
  dsimp [blockShuffleStepWeight]
  exact ite_eq_right_iff.mpr fun h ↦ (hg h).elim

theorem blockShuffleStepWeight_nonneg {α : Finset V → ℝ}
    (hα : ∀ A : Finset V, 0 ≤ α A) (g : Equiv.Perm V) :
    0 ≤ blockShuffleStepWeight α g := by
  dsimp [blockShuffleStepWeight]
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun A _ ↦ hα A

/-- Inversion symmetry of the block shuffle step weight
(`\label{prop:ips-block-shuffle-symmetry-pair-reduction}`): since
$(g^{-1}).\mathrm{support} = g.\mathrm{support}$, we have $C_G(g^{-1}) = C_G(g)$ for every
$g \in \mathrm{Equiv.Perm}\, V$. -/
@[simp]
theorem blockShuffleStepWeight_inv (α : Finset V → ℝ) (g : Equiv.Perm V) :
    blockShuffleStepWeight α g⁻¹ = blockShuffleStepWeight α g := by
  dsimp [blockShuffleStepWeight]
  by_cases hg : g = 1
  · subst hg
    simp
  · have hginv : g⁻¹ ≠ 1 := inv_ne_one.mpr hg
    rw [ite_eq_right_iff.mpr fun h ↦ (hginv h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hg h).elim, Equiv.Perm.support_inv]

/-- When $\alpha(A) = 0$ for all subsets of cardinality $|A| > 2$, any permutation $g$ moving more
than two points has block shuffle step weight zero
(`\label{prop:ips-block-shuffle-symmetry-pair-reduction}`). -/
theorem blockShuffleStepWeight_eq_zero_of_two_lt_support_card {α : Finset V → ℝ}
    (hα2 : ∀ A : Finset V, 2 < A.card → α A = 0) {g : Equiv.Perm V}
    (hcard : 2 < g.support.card) :
    blockShuffleStepWeight α g = 0 := by
  dsimp [blockShuffleStepWeight]
  split_ifs
  · rfl
  · refine Finset.sum_eq_zero fun A hA ↦ hα2 A ?_
    exact lt_of_lt_of_le hcard (Finset.card_le_card (Finset.mem_filter.mp hA).2)

/-- When $\alpha(A) = 0$ for all subsets of cardinality $|A| > 2$, the block shuffle step weight of
a transposition $\mathrm{Equiv.swap}\, u\, w$ ($u \ne w$) equals $\alpha(\{u, w\})$
(`\label{prop:ips-block-shuffle-symmetry-pair-reduction}`). -/
theorem blockShuffleStepWeight_swap_of_card_gt_two_eq_zero {α : Finset V → ℝ}
    (hα2 : ∀ A : Finset V, 2 < A.card → α A = 0) {u w : V} (huw : u ≠ w) :
    blockShuffleStepWeight α (Equiv.swap u w) = α {u, w} := by
  have hne : Equiv.swap u w ≠ 1 := by
    intro h
    have h1 : Equiv.swap u w u = (1 : Equiv.Perm V) u := congrArg (fun σ : Equiv.Perm V ↦ σ u) h
    simp [Equiv.swap_apply_left] at h1
    exact huw h1.symm
  rw [blockShuffleStepWeight_of_ne_one α hne, Equiv.Perm.support_swap huw]
  have hmem : ({u, w} : Finset V) ∈
      Finset.univ.filter (fun A : Finset V ↦ ({u, w} : Finset V) ⊆ A) := by
    simp
  rw [← Finset.add_sum_erase _ _ hmem]
  have hrest : ∑ A ∈ (Finset.univ.filter (fun A : Finset V ↦ ({u, w} : Finset V) ⊆ A)).erase
      {u, w}, α A = 0 := by
    refine Finset.sum_eq_zero fun A hA ↦ hα2 A ?_
    have hneA : A ≠ {u, w} := (Finset.mem_erase.mp hA).1
    have hsub : ({u, w} : Finset V) ⊆ A := (Finset.mem_filter.mp (Finset.mem_erase.mp hA).2).2
    have hssub : ({u, w} : Finset V) ⊂ A := ssubset_iff_subset_ne.mpr ⟨hsub, hneA.symm⟩
    have hcard2 : ({u, w} : Finset V).card = 2 := Finset.card_pair huw
    rw [← hcard2]
    exact Finset.card_lt_card hssub
  linarith

/-- The transition rate kernel $C^{\mathrm{BS}}(\sigma, \tau) = C_G(\tau \sigma^{-1})$ of the block
shuffle process on $\mathrm{Equiv.Perm}\, V$ (`\label{def:ips-block-shuffle-generator-gap}`). -/
def blockShuffleRate (α : Finset V → ℝ) (σ τ : Equiv.Perm V) : ℝ :=
  blockShuffleStepWeight α (τ * σ⁻¹)

theorem blockShuffleRate_def (α : Finset V → ℝ) (σ τ : Equiv.Perm V) :
    blockShuffleRate α σ τ = blockShuffleStepWeight α (τ * σ⁻¹) := by
  rfl

@[simp, grind =]
theorem blockShuffleRate_apply (α : Finset V → ℝ) (σ τ : Equiv.Perm V) :
    blockShuffleRate α σ τ = blockShuffleStepWeight α (τ * σ⁻¹) := by
  rfl

theorem blockShuffleRate_self (α : Finset V → ℝ) (σ : Equiv.Perm V) :
    blockShuffleRate α σ σ = 0 := by
  simp [blockShuffleRate]

/-- The block shuffle jump rate kernel is symmetric:
$C^{\mathrm{BS}}(\sigma, \tau) = C^{\mathrm{BS}}(\tau, \sigma)$. -/
theorem blockShuffleRate_comm (α : Finset V → ℝ) (σ τ : Equiv.Perm V) :
    blockShuffleRate α σ τ = blockShuffleRate α τ σ := by
  rw [blockShuffleRate_apply, blockShuffleRate_apply,
    ← blockShuffleStepWeight_inv α (τ * σ⁻¹)]
  simp [mul_inv_rev]

theorem hasNonnegOffDiag_blockShuffleRate {α : Finset V → ℝ}
    (hα : ∀ A : Finset V, 0 ≤ α A) :
    HasNonnegOffDiag (blockShuffleRate α) :=
  fun σ τ _ ↦ blockShuffleStepWeight_nonneg hα (τ * σ⁻¹)

/-- The continuous-time Markov generator of the block shuffle process on
$\ell^2(\mathrm{Equiv.Perm}\, V, \mathbb{C})$ (`\label{def:ips-block-shuffle-generator-gap}`). -/
def blockShuffleGenerator (α : Finset V → ℝ) :
    Module.End ℂ (EuclideanSpace ℂ (Equiv.Perm V)) :=
  euclideanJumpGenerator (blockShuffleRate α)

theorem blockShuffleGenerator_def (α : Finset V → ℝ) :
    blockShuffleGenerator α = euclideanJumpGenerator (blockShuffleRate α) := by
  rfl

/-- The variational spectral gap $\lambda_1^{\mathrm{BS}}(\alpha)$ of the block shuffle process on
$\mathrm{Equiv.Perm}\, V$ (`\label{def:ips-block-shuffle-generator-gap}`). -/
def blockShuffleSpectralGap (α : Finset V → ℝ) : ℝ :=
  markovSpectralGap (blockShuffleGenerator α)

theorem blockShuffleSpectralGap_def (α : Finset V → ℝ) :
    blockShuffleSpectralGap α = markovSpectralGap (blockShuffleGenerator α) := by
  rfl

/-! ### Right-action quotient of the block shuffle process and Piras' conjecture -/

/-- The right-action equivalence relation $x \sim_H y \iff x^{-1} y \in H$ (i.e. $y H = x H$) on
$\mathrm{Equiv.Perm}\, V$ for a subgroup $H \le \mathrm{Equiv.Perm}\, V$, whose classes are the
left cosets $x H$ (`\label{def:ips-block-shuffle-coset-quotient}`). -/
def permRightCosetSetoid (H : Subgroup (Equiv.Perm V)) : Setoid (Equiv.Perm V) where
  r x y := x⁻¹ * y ∈ H
  iseqv := by
    refine ⟨fun x ↦ by simp [H.one_mem], fun {x y} hxy ↦ ?_, fun {x y z} hxy hyz ↦ ?_⟩
    · have hinv : (x⁻¹ * y)⁻¹ = y⁻¹ * x := by group
      rw [← hinv]
      exact H.inv_mem hxy
    · have hmul : (x⁻¹ * y) * (y⁻¹ * z) = x⁻¹ * z := by group
      rw [← hmul]
      exact H.mul_mem hxy hyz

/-- The right-action quotient state space $\mathrm{Equiv.Perm}\, V / H$ of left cosets $x H$
(`\label{def:ips-block-shuffle-coset-quotient}`). -/
abbrev PermRightCoset (H : Subgroup (Equiv.Perm V)) : Type _ :=
  Quotient (permRightCosetSetoid H)

/-- Canonical right-action quotient projection $x \mapsto x H$. -/
def permRightCosetMk (H : Subgroup (Equiv.Perm V)) (x : Equiv.Perm V) :
    PermRightCoset H :=
  Quotient.mk (permRightCosetSetoid H) x

omit [Fintype V] [DecidableEq V] in
theorem permRightCosetMk_surjective (H : Subgroup (Equiv.Perm V)) :
    Function.Surjective (permRightCosetMk H) :=
  Quotient.mk_surjective

omit [Fintype V] [DecidableEq V] in
theorem permRightCosetMk_eq_iff {H : Subgroup (Equiv.Perm V)} {x y : Equiv.Perm V} :
    permRightCosetMk H x = permRightCosetMk H y ↔ x⁻¹ * y ∈ H :=
  Quotient.eq

omit [Fintype V] [DecidableEq V] in
theorem permRightCosetMk_mul_right (H : Subgroup (Equiv.Perm V)) (x : Equiv.Perm V)
    {h : Equiv.Perm V} (hh : h ∈ H) :
    permRightCosetMk H (x * h) = permRightCosetMk H x := by
  symm
  rw [permRightCosetMk_eq_iff]
  simpa using hh

noncomputable instance instFintypePermRightCoset (H : Subgroup (Equiv.Perm V)) :
    Fintype (PermRightCoset H) := by
  classical
  exact Quotient.fintype (permRightCosetSetoid H)

instance instNonemptyPermRightCoset (H : Subgroup (Equiv.Perm V)) :
    Nonempty (PermRightCoset H) :=
  ⟨permRightCosetMk H 1⟩

/-- The finite set of permutations belonging to a left coset
$c \in \mathrm{Equiv.Perm}\, V / H$. -/
def permRightCosetFinset (H : Subgroup (Equiv.Perm V)) (c : PermRightCoset H) :
    Finset (Equiv.Perm V) := by
  classical
  exact Finset.univ.filter (fun y' : Equiv.Perm V ↦ permRightCosetMk H y' = c)

@[simp, grind =]
theorem mem_permRightCosetFinset {H : Subgroup (Equiv.Perm V)} {c : PermRightCoset H}
    {y' : Equiv.Perm V} :
    y' ∈ permRightCosetFinset H c ↔ permRightCosetMk H y' = c := by
  classical
  change y' ∈ Finset.univ.filter (fun z : Equiv.Perm V ↦ permRightCosetMk H z = c) ↔ _
  simp

/-- Representative independence of the right-action quotient transition rate sum
(`\label{prop:ips-block-shuffle-coset-well-defined}`): if $x H = x' H$, then for every left coset
$c \in \mathrm{Equiv.Perm}\, V / H$,
$\sum_{y' \in c} C_G(y' (x')^{-1}) = \sum_{y' \in c} C_G(y' x^{-1})$. -/
theorem sum_permRightCosetFinset_blockShuffleStepWeight_eq (α : Finset V → ℝ)
    {H : Subgroup (Equiv.Perm V)} {x x' : Equiv.Perm V}
    (hxx' : permRightCosetMk H x = permRightCosetMk H x') (c : PermRightCoset H) :
    (∑ y' ∈ permRightCosetFinset H c, blockShuffleStepWeight α (y' * (x')⁻¹)) =
      ∑ y' ∈ permRightCosetFinset H c, blockShuffleStepWeight α (y' * x⁻¹) := by
  have hh : x⁻¹ * x' ∈ H := permRightCosetMk_eq_iff.mp hxx'
  set h : Equiv.Perm V := x⁻¹ * x'
  have hx' : x' = x * h := by simp [h]
  rw [hx']
  refine Finset.sum_bij (fun y' _ ↦ y' * h⁻¹) ?_ ?_ ?_ ?_
  · intro y' hy'
    rw [mem_permRightCosetFinset] at hy' ⊢
    rw [permRightCosetMk_mul_right H y' (H.inv_mem hh), hy']
  · intro y₁ _ y₂ _ h1
    exact mul_right_cancel h1
  · intro z hz
    refine ⟨z * h, ?_, mul_inv_cancel_right z h⟩
    rw [mem_permRightCosetFinset] at hz ⊢
    rw [permRightCosetMk_mul_right H z hh, hz]
  · intro y' _
    have hmul : y' * (x * h)⁻¹ = y' * h⁻¹ * x⁻¹ := by group
    rw [hmul]

/-- The jump rate kernel of the right-action quotient block shuffle process on
$\mathrm{Equiv.Perm}\, V / H$ (`\label{def:ips-block-shuffle-coset-quotient}`). -/
def blockShuffleCosetRate (α : Finset V → ℝ) (H : Subgroup (Equiv.Perm V))
    (c₁ c₂ : PermRightCoset H) : ℝ := by
  classical
  exact if c₁ = c₂ then 0 else
    ∑ y' ∈ permRightCosetFinset H c₂, blockShuffleStepWeight α (y' * (Quotient.out c₁)⁻¹)

theorem blockShuffleCosetRate_self (α : Finset V → ℝ) (H : Subgroup (Equiv.Perm V))
    (c : PermRightCoset H) :
    blockShuffleCosetRate α H c c = 0 := by
  classical
  simp [blockShuffleCosetRate]

theorem blockShuffleCosetRate_mk_of_ne (α : Finset V → ℝ) (H : Subgroup (Equiv.Perm V))
    {x : Equiv.Perm V} {c₂ : PermRightCoset H} (hne : permRightCosetMk H x ≠ c₂) :
    blockShuffleCosetRate α H (permRightCosetMk H x) c₂ =
      ∑ y' ∈ permRightCosetFinset H c₂, blockShuffleStepWeight α (y' * x⁻¹) := by
  classical
  dsimp [blockShuffleCosetRate]
  rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
  have hout : permRightCosetMk H x = permRightCosetMk H (Quotient.out (permRightCosetMk H x)) :=
    (Quotient.out_eq (permRightCosetMk H x)).symm
  exact sum_permRightCosetFinset_blockShuffleStepWeight_eq α hout c₂

theorem hasNonnegOffDiag_blockShuffleCosetRate {α : Finset V → ℝ}
    (hα : ∀ A : Finset V, 0 ≤ α A) (H : Subgroup (Equiv.Perm V)) :
    HasNonnegOffDiag (blockShuffleCosetRate α H) := by
  classical
  intro c₁ c₂ _
  dsimp [blockShuffleCosetRate]
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun y' _ ↦ blockShuffleStepWeight_nonneg hα _

/-- The continuous-time Markov generator of the right-action quotient block shuffle process on
$\ell^2(\mathrm{Equiv.Perm}\, V / H, \mathbb{C})$
(`\label{def:ips-block-shuffle-coset-quotient}`). -/
def blockShuffleCosetGenerator (α : Finset V → ℝ) (H : Subgroup (Equiv.Perm V)) :
    Module.End ℂ (EuclideanSpace ℂ (PermRightCoset H)) :=
  euclideanJumpGenerator (blockShuffleCosetRate α H)

theorem blockShuffleCosetGenerator_def (α : Finset V → ℝ) (H : Subgroup (Equiv.Perm V)) :
    blockShuffleCosetGenerator α H = euclideanJumpGenerator (blockShuffleCosetRate α H) := by
  rfl

/-- The variational spectral gap of the right-action quotient block shuffle process on
$\mathrm{Equiv.Perm}\, V / H$ (`\label{def:ips-block-shuffle-coset-quotient}`). -/
def blockShuffleCosetSpectralGap (α : Finset V → ℝ) (H : Subgroup (Equiv.Perm V)) : ℝ :=
  markovSpectralGap (blockShuffleCosetGenerator α H)

theorem blockShuffleCosetSpectralGap_def (α : Finset V → ℝ) (H : Subgroup (Equiv.Perm V)) :
    blockShuffleCosetSpectralGap α H =
      markovSpectralGap (blockShuffleCosetGenerator α H) := by
  rfl

/-- The point-stabilizer subgroup $H_{v_0} = \{g \in \mathrm{Equiv.Perm}\, V \mid g(v_0) = v_0\}$ of
a vertex $v_0 \in V$ (`\label{def:ips-piras-block-shuffle-conjecture}`). -/
def permPointStabilizer (v₀ : V) : Subgroup (Equiv.Perm V) where
  carrier := {g : Equiv.Perm V | g v₀ = v₀}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change a (b v₀) = v₀
    rw [hb, ha]
  inv_mem' {a} ha := by
    change a⁻¹ v₀ = v₀
    exact (Equiv.Perm.inv_eq_iff_eq.mpr ha.symm)

omit [Fintype V] [DecidableEq V] in
@[simp, grind =]
theorem mem_permPointStabilizer_iff {v₀ : V} {g : Equiv.Perm V} :
    g ∈ permPointStabilizer v₀ ↔ g v₀ = v₀ := by
  rfl

end BlockShuffle

/-- Piras' open block-shuffle spectral gap conjecture on a finite vertex set $V$
(Piras 2010, Conjecture 3; `\label{def:ips-piras-block-shuffle-conjecture}`): for every
non-negative subset weight $\alpha : \mathrm{Finset}\, V \to \mathbb{R}_{\ge 0}$, every vertex
$v_0 \in V$, and every subgroup $H \le \mathrm{permPointStabilizer}(v_0)$, the variational spectral
gap of the right-action quotient process on $\mathrm{Equiv.Perm}\, V / H$ coincides with the
variational spectral gap of the full block shuffle process on $\mathrm{Equiv.Perm}\, V$. -/
def BlockShuffleSpectralGapConjectureAt (V : Type*) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (α : Finset V → ℝ), (∀ A : Finset V, 0 ≤ α A) →
    ∀ (v₀ : V) (H : Subgroup (Equiv.Perm V)), H ≤ permPointStabilizer v₀ →
      blockShuffleCosetSpectralGap α H = blockShuffleSpectralGap α

theorem blockShuffleSpectralGapConjectureAt_def (V : Type*) [Fintype V] [DecidableEq V] :
    BlockShuffleSpectralGapConjectureAt V =
      (∀ (α : Finset V → ℝ), (∀ A : Finset V, 0 ≤ α A) →
        ∀ (v₀ : V) (H : Subgroup (Equiv.Perm V)), H ≤ permPointStabilizer v₀ →
          blockShuffleCosetSpectralGap α H = blockShuffleSpectralGap α) := by
  rfl

@[simp, grind =]
theorem blockShuffleSpectralGapConjectureAt_iff {V : Type*} [Fintype V] [DecidableEq V] :
    BlockShuffleSpectralGapConjectureAt V ↔
      ∀ (α : Finset V → ℝ), (∀ A : Finset V, 0 ≤ α A) →
        ∀ (v₀ : V) (H : Subgroup (Equiv.Perm V)), H ≤ permPointStabilizer v₀ →
          blockShuffleCosetSpectralGap α H = blockShuffleSpectralGap α := by
  rfl

end ProbabilityTheory
