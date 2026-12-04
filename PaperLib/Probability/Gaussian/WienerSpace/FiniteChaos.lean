module

public import PaperLib.Probability.Gaussian.WienerSpace.Isonormal

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.ZeroOne
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Basis

/-!
# Zero-One Non-Vanishing on Finite Wiener Chaos

This module defines the finite-degree Wiener chaos subspaces of `L²(wienerSeqMeasure)` with respect
to the canonical infinite-dimensional multi-index Hermite basis
`PaperLib.ProbabilityTheory.wienerHermiteBasis` and proves the standard Lean axioms zero-one
non-vanishing theorem:

1. **Finite Wiener chaos**: `PaperLib.ProbabilityTheory.InFiniteWienerChaos` and
   `PaperLib.ProbabilityTheory.finiteWienerChaosSubmodule`, closed under `0`, `+`, `•`, and
   monotone in `d`.
2. **Zero-one non-vanishing**: `PaperLib.ProbabilityTheory.ae_ne_zero_of_inFiniteWienerChaos` — any
   nonzero element `F ∈ L²(wienerSeqMeasure)` of finite Wiener chaos is almost everywhere nonzero.
3. **Positive and sharpness witnesses**:
   `PaperLib.ProbabilityTheory.ae_ne_zero_wienerIso` (linear chaos witness for `h ≠ 0`),
   `PaperLib.ProbabilityTheory.ae_ne_zero_wienerHermiteBasis` (multi-index Hermite witness of any
   degree), `PaperLib.ProbabilityTheory.not_ae_ne_zero_zero_inFiniteWienerChaos` (sharpness of
   `F ≠ 0`), and `PaperLib.ProbabilityTheory.not_inFiniteWienerChaos_wienerPosFirstCoordIndLp`
   (sharpness of the finite chaos hypothesis via the coordinate half-space indicator `1_{ω 0 > 0}`).

## Main declarations

* `PaperLib.ProbabilityTheory.InFiniteWienerChaos`,
  `PaperLib.ProbabilityTheory.inFiniteWienerChaos_def`,
  `PaperLib.ProbabilityTheory.finiteWienerChaosSubmodule`,
  `PaperLib.ProbabilityTheory.mem_finiteWienerChaosSubmodule_iff`,
  `PaperLib.ProbabilityTheory.inFiniteWienerChaos_zero`,
  `PaperLib.ProbabilityTheory.InFiniteWienerChaos.add`,
  `PaperLib.ProbabilityTheory.InFiniteWienerChaos.smul`,
  `PaperLib.ProbabilityTheory.InFiniteWienerChaos.mono`.
* `PaperLib.ProbabilityTheory.ae_ne_zero_of_inFiniteWienerChaos`.
* `PaperLib.ProbabilityTheory.inFiniteWienerChaos_wienerL2Iso`,
  `PaperLib.ProbabilityTheory.ae_ne_zero_wienerIso`,
  `PaperLib.ProbabilityTheory.inFiniteWienerChaos_wienerHermiteBasis`,
  `PaperLib.ProbabilityTheory.ae_ne_zero_wienerHermiteBasis`,
  `PaperLib.ProbabilityTheory.not_ae_ne_zero_zero_inFiniteWienerChaos`,
  `PaperLib.ProbabilityTheory.wienerPosFirstCoordIndLp`,
  `PaperLib.ProbabilityTheory.wienerPosFirstCoordIndLp_ne_zero`,
  `PaperLib.ProbabilityTheory.not_ae_ne_zero_wienerPosFirstCoordIndLp`,
  `PaperLib.ProbabilityTheory.not_inFiniteWienerChaos_wienerPosFirstCoordIndLp`.
-/

public section

noncomputable section

open Filter MeasureTheory _root_.ProbabilityTheory Polynomial Set
open scoped ENNReal NNReal RealInnerProductSpace Topology lp

namespace PaperLib.ProbabilityTheory

/-! ### 1. Finite Wiener Chaos Submodules -/

section FiniteWienerChaosDefs

/-- `F ∈ L²(wienerSeqMeasure)` lies in the finite Wiener chaos of degree at most `d` if all
multi-index Hermite coordinates of total degree `> d` vanish. -/
def InFiniteWienerChaos (d : ℕ) (F : Lp ℝ 2 wienerSeqMeasure) : Prop :=
  ∀ α : ℕ →₀ ℕ, d < α.sum (fun _ k ↦ k) → wienerHermiteBasis.repr F α = 0

/-- Definitional characterization of `InFiniteWienerChaos`. -/
lemma inFiniteWienerChaos_def (d : ℕ) (F : Lp ℝ 2 wienerSeqMeasure) :
    InFiniteWienerChaos d F ↔
      ∀ α : ℕ →₀ ℕ, d < α.sum (fun _ k ↦ k) → wienerHermiteBasis.repr F α = 0 := by
  rfl

/-- The finite-chaos submodule of `L²(wienerSeqMeasure)` of total degree at most `d`. -/
def finiteWienerChaosSubmodule (d : ℕ) : Submodule ℝ (Lp ℝ 2 wienerSeqMeasure) where
  carrier := {F | InFiniteWienerChaos d F}
  zero_mem' α _ := by simp
  add_mem' {F G} hF hG α hα := by simp [hF α hα, hG α hα]
  smul_mem' c {F} hF α hα := by simp [hF α hα]

/-- Membership criterion for `finiteWienerChaosSubmodule`. -/
@[simp]
theorem mem_finiteWienerChaosSubmodule_iff (d : ℕ) (F : Lp ℝ 2 wienerSeqMeasure) :
    F ∈ finiteWienerChaosSubmodule d ↔ InFiniteWienerChaos d F := by
  rfl

/-- Zero belongs to every finite Wiener chaos. -/
theorem inFiniteWienerChaos_zero (d : ℕ) :
    InFiniteWienerChaos d (0 : Lp ℝ 2 wienerSeqMeasure) :=
  (finiteWienerChaosSubmodule d).zero_mem

/-- Finite Wiener chaos is closed under addition. -/
theorem InFiniteWienerChaos.add {d : ℕ} {F G : Lp ℝ 2 wienerSeqMeasure}
    (hF : InFiniteWienerChaos d F) (hG : InFiniteWienerChaos d G) :
    InFiniteWienerChaos d (F + G) :=
  (finiteWienerChaosSubmodule d).add_mem hF hG

/-- Finite Wiener chaos is closed under scalar multiplication. -/
theorem InFiniteWienerChaos.smul {d : ℕ} (c : ℝ) {F : Lp ℝ 2 wienerSeqMeasure}
    (hF : InFiniteWienerChaos d F) : InFiniteWienerChaos d (c • F) :=
  (finiteWienerChaosSubmodule d).smul_mem c hF

/-- Monotonicity of finite Wiener chaos in the degree bound `d`. -/
theorem InFiniteWienerChaos.mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {F : Lp ℝ 2 wienerSeqMeasure}
    (hF : InFiniteWienerChaos d₁ F) : InFiniteWienerChaos d₂ F :=
  fun α hα ↦ hF α (lt_of_le_of_lt hd hα)

end FiniteWienerChaosDefs

/-! ### 2. Tail Splitting and Zero-One Non-Vanishing -/

section ZeroOneChaos

private def shiftM (M : ℕ) (ω : WienerOmega) : WienerOmega := fun n ↦ ω (M + n)

private lemma measurable_shiftM (M : ℕ) : Measurable (shiftM M) :=
  measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (M + n)

private def wienerSplitEquiv (M : ℕ) : WienerOmega ≃ᵐ (Fin M → ℝ) × WienerOmega where
  toFun ω := (wienerResN M ω, shiftM M ω)
  invFun p k := if hk : k < M then p.1 ⟨k, hk⟩ else p.2 (k - M)
  left_inv ω := by
    ext k
    by_cases hk : k < M
    · simp [hk]
    · simp [hk, shiftM, Nat.add_sub_cancel' (Nat.le_of_not_lt hk)]
  right_inv p := by
    ext
    · simp
    · simp [shiftM]
  measurable_toFun := (measurable_wienerResN M).prodMk (measurable_shiftM M)
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    change Measurable (fun p : (Fin M → ℝ) × WienerOmega ↦
      if hk' : k < M then p.1 ⟨k, hk'⟩ else p.2 (k - M))
    by_cases hk : k < M
    · have heq : (fun p : (Fin M → ℝ) × WienerOmega ↦
          if hk' : k < M then p.1 ⟨k, hk'⟩ else p.2 (k - M)) =
          fun p ↦ p.1 (⟨k, hk⟩ : Fin M) := funext fun p ↦ by simp [hk]
      exact heq ▸ (measurable_pi_apply (⟨k, hk⟩ : Fin M)).comp measurable_fst
    · have heq : (fun p : (Fin M → ℝ) × WienerOmega ↦
          if hk' : k < M then p.1 ⟨k, hk'⟩ else p.2 (k - M)) =
          fun p ↦ p.2 (k - M) := funext fun p ↦ by simp [hk]
      exact heq ▸ (measurable_pi_apply (k - M)).comp measurable_snd

private lemma measurePreserving_wienerSplitEquiv (M : ℕ) :
    MeasurePreserving (wienerSplitEquiv M) wienerSeqMeasure
      ((Measure.pi fun _ : Fin M ↦ (gaussianReal 0 1 : Measure ℝ)).prod wienerSeqMeasure) := by
  refine MeasurePreserving.symm _ ⟨(wienerSplitEquiv M).symm.measurable, ?_⟩
  rw [wienerSeqMeasure_def]
  refine Measure.eq_infinitePi (fun _ : ℕ ↦ (gaussianReal 0 1 : Measure ℝ)) fun s t ht ↦ ?_
  rw [Measure.map_apply (wienerSplitEquiv M).symm.measurable
    (MeasurableSet.pi s.countable_toSet fun k _ ↦ ht k)]
  let A1 : Set (Fin M → ℝ) := Set.univ.pi fun i : Fin M ↦ if i.1 ∈ s then t i.1 else Set.univ
  let s2 : Finset ℕ := (s.filter (M ≤ ·)).image (· - M)
  let A2 : Set WienerOmega := Set.pi s2 fun n ↦ t (M + n)
  have hpre : (wienerSplitEquiv M).symm ⁻¹' (Set.pi s t) = A1 ×ˢ A2 := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, A1, A2, s2, Finset.mem_coe,
      Set.mem_univ, forall_true_left, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, fun n ⟨k, ⟨hks, hMk⟩, hkn⟩ ↦ ?_⟩
      · split_ifs with hi
        · have hval := h i.1 hi
          simpa [wienerSplitEquiv, i.2] using hval
        · trivial
      · have hnot : ¬ (M + n < M) := by omega
        have hk_eq : M + n = k := by omega
        have hval := h k hks
        simpa [wienerSplitEquiv, ← hk_eq, hnot] using hval
    · rintro ⟨hx, hy⟩ k hk
      by_cases hkM : k < M
      · have hxi := hx ⟨k, hkM⟩
        simp only [hk, ↓reduceIte] at hxi
        simpa [wienerSplitEquiv, hkM] using hxi
      · have hMk : M ≤ k := Nat.le_of_not_lt hkM
        have hyk := hy (k - M) ⟨k, ⟨hk, hMk⟩, rfl⟩
        have hk_eq : M + (k - M) = k := by omega
        simpa [wienerSplitEquiv, hkM, hk_eq] using hyk
  rw [hpre, Measure.prod_prod]
  have hA1 : (Measure.pi fun _ : Fin M ↦ (gaussianReal 0 1 : Measure ℝ)) A1 =
      ∏ k ∈ s.filter (· < M), gaussianReal 0 1 (t k) := by
    rw [Measure.pi_pi]
    have hprod1 : (∏ i : Fin M, gaussianReal 0 1 (if i.1 ∈ s then t i.1 else Set.univ)) =
        ∏ k ∈ Finset.range M, if k ∈ s then gaussianReal 0 1 (t k) else 1 := by
      rw [Fin.prod_univ_eq_prod_range
        (fun k ↦ gaussianReal 0 1 (if k ∈ s then t k else Set.univ)) M]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
    rw [hprod1, Finset.prod_ite, Finset.prod_const_one, mul_one]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext k; simp [and_comm]
  have hA2 : wienerSeqMeasure A2 = ∏ k ∈ s.filter (M ≤ ·), gaussianReal 0 1 (t k) := by
    rw [wienerSeqMeasure_def, Measure.infinitePi_pi]
    · rw [Finset.prod_image]
      · refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hMk : M ≤ k := (Finset.mem_filter.mp hk).2
        rw [Nat.add_sub_cancel' hMk]
      · intro a ha b hb hab
        dsimp only at hab
        have haM := (Finset.mem_filter.mp ha).2
        have hbM := (Finset.mem_filter.mp hb).2
        omega
    · rintro n hn
      rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
      have hMk := (Finset.mem_filter.mp hk).2
      rw [Nat.add_sub_cancel' hMk]
      exact ht k
  rw [← wienerSeqMeasure_def, hA1, hA2]
  have hsplit := Finset.prod_filter_mul_prod_filter_not s (· < M)
    (fun k ↦ (gaussianReal 0 1 : Measure ℝ) (t k))
  simpa only [not_lt] using hsplit

private lemma measurePreserving_shiftM (M : ℕ) :
    MeasurePreserving (shiftM M) wienerSeqMeasure wienerSeqMeasure :=
  MeasureTheory.measurePreserving_snd.comp (measurePreserving_wienerSplitEquiv M)

private def hermiteProdFin (N : ℕ) (a : Fin N → ℕ) (x : Fin N → ℝ) : ℝ :=
  ∏ i : Fin N, (aeval (x i) (hermite (a i)) / Real.sqrt (((a i).factorial : ℝ)))

private lemma measurable_hermiteProdFin (N : ℕ) (a : Fin N → ℕ) :
    Measurable (hermiteProdFin N a) := by
  refine Finset.measurable_prod _ fun i _ ↦ ?_
  have hpoly : Measurable (fun x : Fin N → ℝ ↦ aeval (x i) (hermite (a i))) := by
    have : (fun x : Fin N → ℝ ↦ aeval (x i) (hermite (a i))) =
        (fun y : ℝ ↦ (Polynomial.map (algebraMap ℤ ℝ) (hermite (a i))).eval y) ∘
          (fun x : Fin N → ℝ ↦ x i) := by
      ext x; simp [Polynomial.aeval_def, Polynomial.eval_map]
    rw [this]
    exact (Polynomial.map (algebraMap ℤ ℝ) (hermite (a i))).continuous.measurable.comp
      (measurable_pi_apply i)
  exact hpoly.div_const _

private lemma hermiteProdFin_ae_eq_basis (N : ℕ) (a : Fin N → ℕ) :
    hermiteProdFin N a =ᵐ[Measure.pi fun _ : Fin N ↦ (gaussianReal 0 1 : Measure ℝ)]
      ⇑(TauCeti.gaussianHermitePiBasis ℝ (Fin N) a) := by
  filter_upwards [TauCeti.coeFn_gaussianHermitePiBasis ℝ (Fin N) a] with x hx
  rw [hx]
  simp [hermiteProdFin]

private lemma coeFn_sum_smul_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → Lp ℝ 2 μ) :
    ⇑(∑ i ∈ s, c i • f i) =ᵐ[μ] fun x ↦ ∑ i ∈ s, c i * f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Lp.coeFn_zero ℝ 2 μ
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • f a) (∑ i ∈ s, c i • f i),
      Lp.coeFn_smul (c a) (f a), ih] with x hadd hsmul hih
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hih, Finset.sum_insert ha]

private def splitMultiIndex (M : ℕ) : (ℕ →₀ ℕ) ≃ (Fin M → ℕ) × (ℕ →₀ ℕ) where
  toFun α := (fun i ↦ α i.1, α.comapDomain (M + ·) (add_right_injective M).injOn)
  invFun p := (∑ i : Fin M, Finsupp.single i.1 (p.1 i)) + p.2.mapDomain (M + ·)
  left_inv α := by
    have hsum_k : ∀ (p : Fin M → ℕ) (k : ℕ),
        (∑ i : Fin M, Finsupp.single i.1 (p i)) k =
          ∑ i : Fin M, (Finsupp.single i.1 (p i) : ℕ →₀ ℕ) k := fun p k ↦ by
      have h : ∀ s : Finset (Fin M), (∑ i ∈ s, Finsupp.single i.1 (p i)) k =
          ∑ i ∈ s, (Finsupp.single i.1 (p i) : ℕ →₀ ℕ) k := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert j s hj ih => simp [hj]
      exact h Finset.univ
    ext k
    dsimp only
    rw [Finsupp.add_apply, hsum_k]
    by_cases hk : k < M
    · have hmap : (α.comapDomain (M + ·) (add_right_injective M).injOn).mapDomain (M + ·) k = 0 :=
        Finsupp.mapDomain_of_notMem_range _ k (by rintro ⟨n, hn⟩; dsimp only at hn; omega)
      rw [hmap, add_zero, Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj
        rw [Finsupp.single_apply, ite_eq_right]
        intro h; exact False.elim (hj (Fin.ext h))
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · have hsum : (∑ i : Fin M, (Finsupp.single i.1 (α i.1) : ℕ →₀ ℕ) k) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [Finsupp.single_apply, ite_eq_right]
        intro h; exact False.elim (hk (h ▸ j.2))
      have hMk : M ≤ k := Nat.le_of_not_lt hk
      rw [hsum, zero_add, ← Nat.add_sub_cancel' hMk,
        Finsupp.mapDomain_apply_of_injective (add_right_injective M), Finsupp.comapDomain_apply]
  right_inv p := by
    have hsum_k : ∀ (q : Fin M → ℕ) (k : ℕ),
        (∑ i : Fin M, Finsupp.single i.1 (q i)) k =
          ∑ i : Fin M, (Finsupp.single i.1 (q i) : ℕ →₀ ℕ) k := fun q k ↦ by
      have h : ∀ s : Finset (Fin M), (∑ i ∈ s, Finsupp.single i.1 (q i)) k =
          ∑ i ∈ s, (Finsupp.single i.1 (q i) : ℕ →₀ ℕ) k := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert j s hj ih => simp [hj]
      exact h Finset.univ
    rcases p with ⟨a, β⟩
    dsimp only
    ext1
    · ext i
      dsimp only
      have hmap : (β.mapDomain (M + ·)) i.1 = 0 :=
        Finsupp.mapDomain_of_notMem_range _ i.1
          (by rintro ⟨n, hn⟩; dsimp only at hn; have := i.2; omega)
      rw [Finsupp.add_apply, hsum_k, hmap, add_zero, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        rw [Finsupp.single_apply, ite_eq_right]
        intro h; exact False.elim (hj (Fin.ext h))
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · ext n
      have hsum : (∑ i : Fin M, (Finsupp.single i.1 (a i) : ℕ →₀ ℕ) (M + n)) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [Finsupp.single_apply, ite_eq_right]
        intro h; exact False.elim (by have := j.2; omega)
      rw [Finsupp.comapDomain_apply, Finsupp.add_apply, hsum_k, hsum, zero_add,
        Finsupp.mapDomain_apply_of_injective (add_right_injective M)]

private lemma sum_splitMultiIndex_symm (M : ℕ) (a : Fin M → ℕ) (β : ℕ →₀ ℕ) :
    ((splitMultiIndex M).symm (a, β)).sum (fun _ k ↦ k) =
      (∑ i : Fin M, a i) + β.sum (fun _ k ↦ k) := by
  have hsum_single : ∀ s : Finset (Fin M),
      (∑ i ∈ s, Finsupp.single i.1 (a i)).sum (fun _ k ↦ k) = ∑ i ∈ s, a i := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ih,
        Finsupp.sum_single_index rfl, Finset.sum_insert hj]
  change ((∑ i : Fin M, Finsupp.single i.1 (a i)) + β.mapDomain (M + ·)).sum (fun _ k ↦ k) = _
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hsum_single,
    Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]

private lemma wienerHermitePoly_splitMultiIndex_symm (M : ℕ) (a : Fin M → ℕ) (β : ℕ →₀ ℕ)
    (ω : WienerOmega) :
    wienerHermitePoly ((splitMultiIndex M).symm (a, β)) ω =
      hermiteProdFin M a (wienerResN M ω) * wienerHermitePoly β (shiftM M ω) := by
  let γ := (splitMultiIndex M).symm (a, β)
  let K := β.support.sup (· + 1)
  have hK : ∀ n ∈ β.support, n < K := fun n hn ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Finset.le_sup (f := (· + 1)) hn)
  have hsub : γ.support ⊆ Finset.range (M + K) := fun k hk ↦ by
    rw [Finset.mem_range]
    by_cases hkM : k < M
    · omega
    · have hkγ : γ k ≠ 0 := Finsupp.mem_support_iff.mp hk
      have hβk : β (k - M) ≠ 0 := by
        have hEq : γ k = β (k - M) := by
          have h1 : (splitMultiIndex M γ).2 (k - M) = γ (M + (k - M)) :=
            Finsupp.comapDomain_apply _ _ _ _
          have h2 : (splitMultiIndex M γ).2 = β := by simp [γ]
          rw [h2, Nat.add_sub_cancel' (Nat.le_of_not_lt hkM)] at h1
          exact h1.symm
        rwa [← hEq]
      have hlt : k - M < K := hK (k - M) (Finsupp.mem_support_iff.mpr hβk)
      omega
  have hprodγ : wienerHermitePoly γ ω = ∏ k ∈ Finset.range (M + K),
      (aeval (ω k) (hermite (γ k)) / Real.sqrt (((γ k).factorial : ℝ))) := by
    rw [wienerHermitePoly_apply]
    refine Finset.prod_subset hsub fun k _ hk ↦ ?_
    have hk0 : γ k = 0 := Finsupp.notMem_support_iff.mp hk
    simp [hk0]
  have hprodβ : wienerHermitePoly β (shiftM M ω) = ∏ n ∈ Finset.range K,
      (aeval (ω (M + n)) (hermite (β n)) / Real.sqrt (((β n).factorial : ℝ))) := by
    rw [wienerHermitePoly_apply]
    refine Finset.prod_subset (fun n hn ↦ Finset.mem_range.mpr (hK n hn)) fun n _ hn ↦ ?_
    have hn0 : β n = 0 := Finsupp.notMem_support_iff.mp hn
    simp [hn0]
  have hhead :
      (∏ k ∈ Finset.range M, aeval (ω k) (hermite (γ k)) / Real.sqrt (((γ k).factorial : ℝ))) =
        hermiteProdFin M a (wienerResN M ω) := by
    let f : ℕ → ℝ := fun k ↦
      if hk : k < M then aeval (ω k) (hermite (a ⟨k, hk⟩)) / Real.sqrt (((a ⟨k, hk⟩).factorial : ℝ))
      else 1
    have hfin : hermiteProdFin M a (wienerResN M ω) = ∏ k ∈ Finset.range M, f k := by
      rw [hermiteProdFin]
      have hcongr : (∏ i : Fin M, aeval (wienerResN M ω i) (hermite (a i)) /
          Real.sqrt (((a i).factorial : ℝ))) = ∏ i : Fin M, f i.1 := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp only [f, i.2, ↓reduceDIte, wienerResN_apply]
      rw [hcongr]
      exact Fin.prod_univ_eq_prod_range f M
    rw [hfin]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hkM : k < M := Finset.mem_range.mp hk
    have hγk : γ k = a ⟨k, hkM⟩ := by
      have h1 : (splitMultiIndex M γ).1 ⟨k, hkM⟩ = γ k := rfl
      have h2 : (splitMultiIndex M γ).1 = a := by simp [γ]
      rw [h2] at h1; exact h1.symm
    simp only [f, hkM, ↓reduceDIte, hγk]
  have htail :
      (∏ n ∈ Finset.range K,
        aeval (ω (M + n)) (hermite (γ (M + n))) / Real.sqrt (((γ (M + n)).factorial : ℝ))) =
        wienerHermitePoly β (shiftM M ω) := by
    rw [hprodβ]
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    have hγn : γ (M + n) = β n := by
      have h1 : (splitMultiIndex M γ).2 n = γ (M + n) := Finsupp.comapDomain_apply _ _ _ _
      have h2 : (splitMultiIndex M γ).2 = β := by simp [γ]
      rw [h2] at h1; exact h1.symm
    rw [hγn]
  rw [hprodγ, Finset.prod_range_add, hhead, htail]

private noncomputable def tensorFun (M : ℕ) (a : Fin M → ℕ) (G : Lp ℝ 2 wienerSeqMeasure)
    (ω : WienerOmega) : ℝ :=
  hermiteProdFin M a (wienerResN M ω) * G (shiftM M ω)

private lemma memLp_tensorFun (M : ℕ) (a : Fin M → ℕ) (G : Lp ℝ 2 wienerSeqMeasure) :
    MemLp (tensorFun M a G) 2 wienerSeqMeasure := by
  let μM : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M ↦ (gaussianReal 0 1 : Measure ℝ)
  let P : (Fin M → ℝ) × WienerOmega → ℝ := fun p ↦ hermiteProdFin M a p.1 * G p.2
  have hP_meas : AEStronglyMeasurable P (μM.prod wienerSeqMeasure) := by
    have h1 : AEStronglyMeasurable (fun p : (Fin M → ℝ) × WienerOmega ↦ hermiteProdFin M a p.1)
        (μM.prod wienerSeqMeasure) :=
      ((measurable_hermiteProdFin M a).comp measurable_fst).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun p : (Fin M → ℝ) × WienerOmega ↦ G p.2)
        (μM.prod wienerSeqMeasure) :=
      (Lp.aestronglyMeasurable G).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact h1.mul h2
  have hsq1 : Integrable (fun x : Fin M → ℝ ↦ hermiteProdFin M a x ^ 2) μM := by
    have hmem : MemLp (hermiteProdFin M a) 2 μM :=
      (Lp.memLp (TauCeti.gaussianHermitePiBasis ℝ (Fin M) a)).ae_eq
        (hermiteProdFin_ae_eq_basis M a).symm
    exact (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
  have hsq2 : Integrable (fun y : WienerOmega ↦ G y ^ 2) wienerSeqMeasure :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable G)).mp (Lp.memLp G)
  have hP_mem : MemLp P 2 (μM.prod wienerSeqMeasure) := by
    rw [memLp_two_iff_integrable_sq hP_meas]
    simpa only [P, mul_pow, smul_eq_mul] using hsq1.smul_prod hsq2
  have heq : tensorFun M a G = P ∘ wienerSplitEquiv M := rfl
  rw [heq]
  exact hP_mem.comp_measurePreserving (measurePreserving_wienerSplitEquiv M)

private noncomputable def tensorPsi (M : ℕ) (a : Fin M → ℕ) :
    Lp ℝ 2 wienerSeqMeasure →ₗᵢ[ℝ] Lp ℝ 2 wienerSeqMeasure where
  toFun G := (memLp_tensorFun M a G).toLp (tensorFun M a G)
  map_add' G1 G2 := by
    apply Lp.ext
    have hadd := (measurePreserving_shiftM M).quasiMeasurePreserving.tendsto_ae.eventually
      (Lp.coeFn_add G1 G2)
    filter_upwards [(memLp_tensorFun M a (G1 + G2)).coeFn_toLp,
      Lp.coeFn_add ((memLp_tensorFun M a G1).toLp _) ((memLp_tensorFun M a G2).toLp _),
      (memLp_tensorFun M a G1).coeFn_toLp, (memLp_tensorFun M a G2).coeFn_toLp, hadd]
      with ω h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4]
    simp only [tensorFun, h5, Pi.add_apply, mul_add]
  map_smul' c G := by
    apply Lp.ext
    have hsmul := (measurePreserving_shiftM M).quasiMeasurePreserving.tendsto_ae.eventually
      (Lp.coeFn_smul c G)
    filter_upwards [(memLp_tensorFun M a (c • G)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_tensorFun M a G).toLp _),
      (memLp_tensorFun M a G).coeFn_toLp, hsmul] with ω h1 h2 h3 h4
    rw [h1]
    simp only [RingHom.id_apply]
    rw [h2, Pi.smul_apply, smul_eq_mul, h3]
    simp only [tensorFun, h4, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  norm_map' G := by
    let μM : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M ↦ (gaussianReal 0 1 : Measure ℝ)
    let P : (Fin M → ℝ) × WienerOmega → ℝ := fun p ↦ hermiteProdFin M a p.1 * G p.2
    have hnorm_sq : ‖(memLp_tensorFun M a G).toLp (tensorFun M a G)‖ ^ 2 = ‖G‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← real_inner_self_eq_norm_sq, L2.inner_def]
      have hcongr : (fun ω ↦ inner ℝ ((memLp_tensorFun M a G).toLp (tensorFun M a G) ω)
            ((memLp_tensorFun M a G).toLp (tensorFun M a G) ω))
          =ᵐ[wienerSeqMeasure] fun ω ↦ P (wienerSplitEquiv M ω) ^ 2 := by
        filter_upwards [(memLp_tensorFun M a G).coeFn_toLp] with ω hω
        rw [hω, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]; rfl
      rw [integral_congr_ae hcongr,
        (measurePreserving_wienerSplitEquiv M).integral_comp' (g := fun p ↦ P p ^ 2)]
      have hmul : (fun p : (Fin M → ℝ) × WienerOmega ↦ P p ^ 2) =
          fun p ↦ hermiteProdFin M a p.1 ^ 2 * G p.2 ^ 2 := funext fun p ↦ mul_pow _ _ _
      rw [hmul, integral_prod_mul (f := fun x : Fin M → ℝ ↦ hermiteProdFin M a x ^ 2)
        (g := fun y : WienerOmega ↦ G y ^ 2)]
      have h1 : (∫ x : Fin M → ℝ, hermiteProdFin M a x ^ 2 ∂μM) = 1 := by
        have hcongr1 : (fun x : Fin M → ℝ ↦ hermiteProdFin M a x ^ 2) =ᵐ[μM]
            fun x ↦ inner ℝ (TauCeti.gaussianHermitePiBasis ℝ (Fin M) a x)
              (TauCeti.gaussianHermitePiBasis ℝ (Fin M) a x) := by
          filter_upwards [hermiteProdFin_ae_eq_basis M a] with x hx
          rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
        rw [integral_congr_ae hcongr1, ← L2.inner_def, real_inner_self_eq_norm_sq,
          (TauCeti.gaussianHermitePiBasis ℝ (Fin M)).orthonormal.1 a, one_pow]
      have h2 : (∫ y : WienerOmega, G y ^ 2 ∂wienerSeqMeasure) =
          ∫ y : WienerOmega, inner ℝ (G y) (G y) ∂wienerSeqMeasure := by
        congr 1 with y; rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      rw [h1, one_mul, h2]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_sq

private lemma tensorPsi_wienerHermiteBasis (M : ℕ) (a : Fin M → ℕ) (β : ℕ →₀ ℕ) :
    tensorPsi M a (wienerHermiteBasis β) =
      wienerHermiteBasis ((splitMultiIndex M).symm (a, β)) := by
  apply Lp.ext
  have hβ := (measurePreserving_shiftM M).quasiMeasurePreserving.tendsto_ae.eventually
    (coeFn_wienerHermiteBasis β)
  filter_upwards [(memLp_tensorFun M a (wienerHermiteBasis β)).coeFn_toLp, hβ,
    coeFn_wienerHermiteBasis ((splitMultiIndex M).symm (a, β))] with ω h1 h2 h3
  have htoFun : ⇑(tensorPsi M a (wienerHermiteBasis β)) =
      ⇑((memLp_tensorFun M a (wienerHermiteBasis β)).toLp
        (tensorFun M a (wienerHermiteBasis β))) := rfl
  rw [htoFun, h1]
  simp only [tensorFun]
  rw [h2, h3, wienerHermitePoly_splitMultiIndex_symm]

private def finDegShell (M d : ℕ) : Finset (Fin M → ℕ) :=
  (Fintype.piFinset fun _ : Fin M ↦ Finset.range (d + 1)).filter (fun a ↦ ∑ i, a i ≤ d)

private lemma mem_finDegShell_iff {M d : ℕ} {a : Fin M → ℕ} :
    a ∈ finDegShell M d ↔ ∑ i, a i ≤ d := by
  simp only [finDegShell, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have hle : a i ≤ ∑ j, a j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

private def hermiteProdMvPoly (M : ℕ) (a : Fin M → ℕ) : MvPolynomial (Fin M) ℝ :=
  ∏ i : Fin M, MvPolynomial.C (Real.sqrt (((a i).factorial : ℝ)))⁻¹ *
    (hermite (a i)).eval₂ (MvPolynomial.C.comp (algebraMap ℤ ℝ)) (MvPolynomial.X i)

private lemma eval_hermiteProdMvPoly (M : ℕ) (a : Fin M → ℕ) (x : Fin M → ℝ) :
    MvPolynomial.eval x (hermiteProdMvPoly M a) = hermiteProdFin M a x := by
  rw [hermiteProdMvPoly, hermiteProdFin, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C, div_eq_mul_inv, mul_comm]
  congr 1
  rw [Polynomial.aeval_def, ← RingHom.coe_coe, Polynomial.hom_eval₂]
  simp only [RingHom.coe_coe, MvPolynomial.eval_X]
  congr 1
  ext z
  simp

private lemma mvPolynomial_ne_zero_of_exists_ne_zero {M : ℕ} (s : Finset (Fin M → ℕ))
    (c : (Fin M → ℕ) → ℝ) (hcs : ∃ a ∈ s, c a ≠ 0) :
    ∑ a ∈ s, MvPolynomial.C (c a) * hermiteProdMvPoly M a ≠ 0 := by
  intro hzero
  have heval : ∀ x : Fin M → ℝ, ∑ a ∈ s, c a * hermiteProdFin M a x = 0 := fun x ↦ by
    have hx := congrArg (MvPolynomial.eval x) hzero
    simp only [map_sum, map_mul, MvPolynomial.eval_C, eval_hermiteProdMvPoly, map_zero] at hx
    exact hx
  have hLp : ∑ a ∈ s, c a • TauCeti.gaussianHermitePiBasis ℝ (Fin M) a = 0 := by
    apply Lp.ext
    let μM : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M ↦ (gaussianReal 0 1 : Measure ℝ)
    have hae : ∀ᵐ x ∂μM, ∀ a ∈ (s : Set _),
        TauCeti.gaussianHermitePiBasis ℝ (Fin M) a x = hermiteProdFin M a x :=
      (ae_ball_iff s.countable_toSet).mpr fun a _ ↦ (hermiteProdFin_ae_eq_basis M a).symm
    filter_upwards [coeFn_sum_smul_lp s c (fun a ↦ TauCeti.gaussianHermitePiBasis ℝ (Fin M) a),
      hae, Lp.coeFn_zero ℝ 2 μM] with x hsum hx h0
    rw [hsum, h0, Pi.zero_apply]
    calc ∑ a ∈ s, c a * TauCeti.gaussianHermitePiBasis ℝ (Fin M) a x
        = ∑ a ∈ s, c a * hermiteProdFin M a x :=
          Finset.sum_congr rfl fun a ha ↦ by rw [hx a ha]
      _ = 0 := heval x
  rcases hcs with ⟨a₀, ha₀, hc₀⟩
  have hrepr := congrArg (fun v ↦ (TauCeti.gaussianHermitePiBasis ℝ (Fin M)).repr v a₀) hLp
  simp only [map_sum, map_smul, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_self] at hrepr
  have hsingle : (∑ x ∈ s, c x *
      (lp.single 2 x (1 : ℝ) : lp (fun _ : Fin M → ℕ ↦ ℝ) 2) a₀) = c a₀ := by
    rw [Finset.sum_eq_single a₀]
    · simp [lp.single_apply]
    · intro b _ hba; simp [lp.single_apply, hba.symm]
    · intro hnot; exact False.elim (hnot ha₀)
  rw [hsingle] at hrepr
  exact hc₀ hrepr

/-- **standard Lean axioms Zero-One Non-Vanishing on Finite Wiener Chaos**: any nonzero element `F`
  of
`finiteWienerChaosSubmodule d` is almost everywhere nonzero under `wienerSeqMeasure`. -/
theorem ae_ne_zero_of_inFiniteWienerChaos {d : ℕ} {F : Lp ℝ 2 wienerSeqMeasure}
    (hF : F ≠ 0) (hd : InFiniteWienerChaos d F) :
    ∀ᵐ ω ∂wienerSeqMeasure, F ω ≠ 0 := by
  classical
  have hstep : ∀ M : ℕ, ∃ T_M : Set WienerOmega,
      (MeasurableSet[⨆ k ≥ M, MeasurableSpace.comap (fun ω : WienerOmega ↦ ω k) inferInstance]
        T_M) ∧
      ({ω : WienerOmega | F ω = 0} =ᵐ[wienerSeqMeasure] T_M) := by
    intro M
    let μM : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M ↦ (gaussianReal 0 1 : Measure ℝ)
    let coeff : (Fin M → ℕ) → (ℕ →₀ ℕ) → ℝ :=
      fun a β ↦ wienerHermiteBasis.repr F ((splitMultiIndex M).symm (a, β))
    have hcoeff_lp : ∀ a : Fin M → ℕ, Memℓp (coeff a) 2 := fun a ↦ by
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      have hF_sum : Summable fun α : ℕ →₀ ℕ ↦ ‖wienerHermiteBasis.repr F α‖ ^ (2 : ℝ) := by
        simp_rw [Real.rpow_two, wienerHermiteBasis.repr_apply_apply]
        exact (wienerHermiteBasis.hasSum_norm_sq_inner F).summable
      have hinj : Function.Injective (fun β : ℕ →₀ ℕ ↦ (splitMultiIndex M).symm (a, β)) :=
        fun β1 β2 h ↦ congrArg Prod.snd ((splitMultiIndex M).symm.injective h)
      exact (hF_sum.comp_injective hinj).congr fun β ↦ by simp [coeff]
    let G : (Fin M → ℕ) → Lp ℝ 2 wienerSeqMeasure := fun a ↦
      wienerHermiteBasis.repr.symm ⟨coeff a, hcoeff_lp a⟩
    let g : (Fin M → ℕ) → WienerOmega → ℝ := fun a ↦
      (Lp.aestronglyMeasurable (G a)).mk ⇑(G a)
    have hg_meas : ∀ a, Measurable (g a) := fun a ↦ (Lp.aestronglyMeasurable (G a)).measurable_mk
    have hg_ae : ∀ a, ⇑(G a) =ᵐ[wienerSeqMeasure] g a := fun a ↦
      (Lp.aestronglyMeasurable (G a)).ae_eq_mk
    have hF_split : F = ∑ a ∈ finDegShell M d, tensorPsi M a (G a) := by
      have hhas : HasSum (fun p : (Fin M → ℕ) × (ℕ →₀ ℕ) ↦
          coeff p.1 p.2 • wienerHermiteBasis ((splitMultiIndex M).symm p)) F :=
        ((splitMultiIndex M).symm.hasSum_iff).mpr (wienerHermiteBasis.hasSum_repr F)
      have hfib : ∀ a : Fin M → ℕ, HasSum (fun β : ℕ →₀ ℕ ↦
          coeff a β • wienerHermiteBasis ((splitMultiIndex M).symm (a, β)))
          (tensorPsi M a (G a)) := fun a ↦ by
        have hG : HasSum (fun β : ℕ →₀ ℕ ↦ coeff a β • wienerHermiteBasis β) (G a) :=
          wienerHermiteBasis.hasSum_repr_symm ⟨coeff a, hcoeff_lp a⟩
        refine (hG.mapL (tensorPsi M a).toContinuousLinearMap).congr_fun fun β ↦ ?_
        change _ = (tensorPsi M a) (coeff a β • wienerHermiteBasis β)
        rw [map_smul, tensorPsi_wienerHermiteBasis]
      have houter : HasSum (fun a : Fin M → ℕ ↦ tensorPsi M a (G a)) F :=
        hhas.prod_fiberwise hfib
      have hzero_out : ∀ a ∉ finDegShell M d, tensorPsi M a (G a) = 0 := fun a ha ↦ by
        have hda : d < ∑ i, a i := Nat.lt_of_not_le (fun hle ↦ ha (mem_finDegShell_iff.mpr hle))
        have hG0 : G a = 0 := by
          apply wienerHermiteBasis.repr.injective
          ext β
          simp only [G, LinearIsometryEquiv.apply_symm_apply, map_zero, lp.coeFn_zero,
            Pi.zero_apply]
          exact hd ((splitMultiIndex M).symm (a, β))
            (by rw [sum_splitMultiIndex_symm]; omega)
        simp [hG0]
      exact ((hasSum_sum_of_ne_finset_zero (s := finDegShell M d) hzero_out).unique houter).symm
    let S_M : WienerOmega → ℝ := fun ω ↦
      ∑ a ∈ finDegShell M d, hermiteProdFin M a (wienerResN M ω) * g a (shiftM M ω)
    have hF_ae : ⇑F =ᵐ[wienerSeqMeasure] S_M := by
      have hae_g : ∀ᵐ ω ∂wienerSeqMeasure, ∀ a ∈ (finDegShell M d : Set _),
          (G a) (shiftM M ω) = g a (shiftM M ω) :=
        (ae_ball_iff (finDegShell M d).countable_toSet).mpr fun a _ ↦
          (measurePreserving_shiftM M).quasiMeasurePreserving.tendsto_ae.eventually (hg_ae a)
      have hae_t : ∀ᵐ ω ∂wienerSeqMeasure, ∀ a ∈ (finDegShell M d : Set _),
          (tensorPsi M a (G a)) ω = hermiteProdFin M a (wienerResN M ω) * (G a) (shiftM M ω) :=
        (ae_ball_iff (finDegShell M d).countable_toSet).mpr fun a _ ↦
          (memLp_tensorFun M a (G a)).coeFn_toLp
      have hsum_lp : ⇑(∑ a ∈ finDegShell M d, tensorPsi M a (G a)) =ᵐ[wienerSeqMeasure]
          fun ω ↦ ∑ a ∈ finDegShell M d, (tensorPsi M a (G a)) ω := by
        simpa only [one_smul, one_mul] using coeFn_sum_smul_lp (finDegShell M d) (fun _ ↦ (1 : ℝ))
          (fun a ↦ tensorPsi M a (G a))
      filter_upwards [hsum_lp, hae_g, hae_t] with ω h1 h2 h3
      rw [hF_split, h1]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [h3 a ha, h2 a ha]
    let T_tail : Set WienerOmega := {y : WienerOmega | ∀ a ∈ finDegShell M d, g a y = 0}
    have hT_tail_meas : MeasurableSet T_tail := by
      have heq : T_tail = ⋂ a ∈ finDegShell M d, g a ⁻¹' {0} := by ext y; simp [T_tail]
      rw [heq]
      exact MeasurableSet.biInter (finDegShell M d).countable_toSet fun a _ ↦
        (hg_meas a) (measurableSet_singleton 0)
    let T_M : Set WienerOmega := shiftM M ⁻¹' T_tail
    let s_coord : ℕ → MeasurableSpace WienerOmega :=
      fun k ↦ MeasurableSpace.comap (fun ω : WienerOmega ↦ ω k) inferInstance
    have hT_M_meas : MeasurableSet[⨆ k ≥ M, s_coord k] T_M := by
      have hshift_meas : @Measurable WienerOmega WienerOmega (⨆ k ≥ M, s_coord k)
          MeasurableSpace.pi (shiftM M) := by
        refine @measurable_pi_iff _ _ _ (⨆ k ≥ M, s_coord k) _ _ |>.mpr fun n ↦ ?_
        exact @Measurable.of_comap_le WienerOmega ℝ (⨆ k ≥ M, s_coord k) inferInstance
          (fun ω ↦ ω (M + n)) (le_iSup₂ (f := fun k (_ : k ≥ M) ↦ s_coord k) (M + n) (by omega))
      exact hshift_meas hT_tail_meas
    let Z_M : Set ((Fin M → ℝ) × WienerOmega) :=
      {p | ∑ a ∈ finDegShell M d, hermiteProdFin M a p.1 * g a p.2 = 0}
    let U_M : Set ((Fin M → ℝ) × WienerOmega) := Set.univ ×ˢ T_tail
    have hZ_M_meas : MeasurableSet Z_M := by
      have hfn : Measurable (fun p : (Fin M → ℝ) × WienerOmega ↦
          ∑ a ∈ finDegShell M d, hermiteProdFin M a p.1 * g a p.2) :=
        Finset.measurable_sum _ fun a _ ↦
          ((measurable_hermiteProdFin M a).comp measurable_fst).mul
            ((hg_meas a).comp measurable_snd)
      exact hfn (measurableSet_singleton 0)
    have hU_M_meas : MeasurableSet U_M := MeasurableSet.univ.prod hT_tail_meas
    have hsymm_meas : MeasurableSet (symmDiff Z_M U_M) := hZ_M_meas.symmDiff hU_M_meas
    have hslice_zero : ∀ y : WienerOmega,
        μM ((fun x : Fin M → ℝ ↦ (x, y)) ⁻¹' symmDiff Z_M U_M) = 0 := by
      intro y
      by_cases hy : y ∈ T_tail
      · have hempty : ((fun x : Fin M → ℝ ↦ (x, y)) ⁻¹' symmDiff Z_M U_M) = ∅ := by
          ext x
          have hxZ : (x, y) ∈ Z_M := by
            simp only [Z_M, Set.mem_ofPred_eq]
            exact Finset.sum_eq_zero fun a ha ↦ by rw [hy a ha, mul_zero]
          have hxU : (x, y) ∈ U_M := ⟨trivial, hy⟩
          simp [symmDiff, hxZ, hxU]
        rw [hempty, measure_empty]
      · have hne : ∃ a ∈ finDegShell M d, g a y ≠ 0 := by
          by_contra hnot
          push Not at hnot
          exact hy hnot
        let P : MvPolynomial (Fin M) ℝ :=
          ∑ a ∈ finDegShell M d, MvPolynomial.C (g a y) * hermiteProdMvPoly M a
        have hP_ne : P ≠ 0 := mvPolynomial_ne_zero_of_exists_ne_zero (finDegShell M d) (g · y) hne
        let _ : NullSingletonClass (gaussianReal 0 1 : Measure ℝ) :=
          nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
        have hnull : μM {x : Fin M → ℝ | MvPolynomial.eval x P = 0} = 0 :=
          MvPolynomial.measure_pi_setOfPred_eval_eq_zero _ P hP_ne
        have hslice_eq : ((fun x : Fin M → ℝ ↦ (x, y)) ⁻¹' symmDiff Z_M U_M) =
            {x : Fin M → ℝ | MvPolynomial.eval x P = 0} := by
          ext x
          have hxU : (x, y) ∉ U_M := fun h ↦ hy h.2
          have hxZ : (x, y) ∈ Z_M ↔ MvPolynomial.eval x P = 0 := by
            simp only [Z_M, Set.mem_ofPred_eq, P, map_sum, map_mul, MvPolynomial.eval_C,
              eval_hermiteProdMvPoly]
            simp_rw [mul_comm (g _ y) (hermiteProdFin M _ x)]
          simp [symmDiff, hxU, hxZ]
        rw [hslice_eq, hnull]
    have hprod_zero : (μM.prod wienerSeqMeasure) (symmDiff Z_M U_M) = 0 := by
      rw [Measure.prod_apply_symm hsymm_meas]
      exact (lintegral_congr fun y ↦ hslice_zero y).trans lintegral_zero
    have hsplit_eq : (wienerSplitEquiv M) ⁻¹' symmDiff Z_M U_M =
        symmDiff {ω : WienerOmega | S_M ω = 0} T_M := by
      ext ω
      simp [symmDiff, Z_M, U_M, T_M, S_M, wienerSplitEquiv]
    have hSM_ae : {ω : WienerOmega | S_M ω = 0} =ᵐ[wienerSeqMeasure] T_M := by
      rw [← measure_symmDiff_eq_zero_iff, ← hsplit_eq,
        (measurePreserving_wienerSplitEquiv M).measure_preimage hsymm_meas.nullMeasurableSet,
        hprod_zero]
    have hFZ_ae :
        {ω : WienerOmega | F ω = 0} =ᵐ[wienerSeqMeasure] {ω : WienerOmega | S_M ω = 0} := by
      filter_upwards [hF_ae] with ω hω
      simp [hω]
    exact ⟨T_M, hT_M_meas, hFZ_ae.trans hSM_ae⟩
  choose T hT_meas hT_ae using hstep
  let T_lim : Set WienerOmega := ⋂ N : ℕ, ⋃ M ≥ N, T M
  let s : ℕ → MeasurableSpace WienerOmega :=
    fun k ↦ MeasurableSpace.comap (fun ω : WienerOmega ↦ ω k) inferInstance
  have h_le : ∀ k : ℕ, s k ≤ MeasurableSpace.pi := fun k ↦ (measurable_pi_apply k).comap_le
  have h_indep : iIndep s wienerSeqMeasure := by
    rw [wienerSeqMeasure_def]
    exact (iIndepFun_infinitePi (P := fun _ : ℕ ↦ (gaussianReal 0 1 : Measure ℝ))
      (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)).iIndep
  have hT_lim_meas : MeasurableSet[limsup s atTop] T_lim := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
    intro N
    have hT_eq : T_lim = ⋂ K : ℕ, ⋃ M ≥ N + K, T M := by
      ext ω
      simp only [T_lim, Set.mem_iInter, Set.mem_iUnion]
      constructor
      · intro h K; exact h (N + K)
      · intro h K
        obtain ⟨M, hMK, hω⟩ := h K
        exact ⟨M, le_trans (Nat.le_add_left K N) hMK, hω⟩
    rw [hT_eq]
    refine MeasurableSet.iInter fun K ↦ MeasurableSet.iUnion fun M ↦
      MeasurableSet.iUnion fun hM ↦ ?_
    have hmono : (⨆ k ≥ M, s k) ≤ (⨆ k ≥ N, s k) := by
      refine iSup₂_le fun k hk ↦ ?_
      exact le_iSup₂ (f := fun k (_ : k ≥ N) ↦ s k) k
        (le_trans (le_trans (Nat.le_add_right N K) hM) hk)
    exact hmono _ (hT_meas M)
  have hZ_ae_T : {ω : WienerOmega | F ω = 0} =ᵐ[wienerSeqMeasure] T_lim := by
    have hae_all : ∀ᵐ ω ∂wienerSeqMeasure, ∀ M : ℕ, F ω = 0 ↔ ω ∈ T M :=
      ae_all_iff.mpr hT_ae
    filter_upwards [hae_all] with ω hω
    simp only [T_lim, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro h0 N; exact ⟨N, le_rfl, (hω N).mp h0⟩
    · rintro hT
      obtain ⟨M, _, hTM⟩ := hT 0
      exact (hω M).mpr hTM
  have h01 := measure_zero_or_one_of_measurableSet_limsup_atTop h_le h_indep hT_lim_meas
  have hT_lim_pi : MeasurableSet T_lim :=
    (limsup_le_iSup.trans (iSup_le h_le)) T_lim hT_lim_meas
  rw [← measure_congr hZ_ae_T] at h01
  rcases h01 with hzero | hone
  · exact compl_mem_ae_iff.mpr hzero
  · exfalso
    have hT_one : wienerSeqMeasure T_lim = 1 := by
      rw [← measure_congr hZ_ae_T]
      exact hone
    have hT_ae : ∀ᵐ ω ∂wienerSeqMeasure, ω ∈ T_lim := by
      rw [ae_iff]
      change wienerSeqMeasure T_limᶜ = 0
      rw [prob_compl_eq_one_sub hT_lim_pi, hT_one, tsub_self]
    have hF0 : F =ᵐ[wienerSeqMeasure] 0 := by
      filter_upwards [hT_ae, hZ_ae_T] with ω hω hiff
      exact hiff.mpr hω
    exact hF (Lp.ext (hF0.trans (Lp.coeFn_zero ℝ 2 wienerSeqMeasure).symm))

end ZeroOneChaos

/-! ### 3. Positive and Sharpness Witnesses -/

section Witnesses

/-- Every linear chaos element `wienerL2Iso h` lies in the first finite Wiener chaos
(`d = 1`). -/
theorem inFiniteWienerChaos_wienerL2Iso (h : WienerH) :
    InFiniteWienerChaos 1 (wienerL2Iso h) := by
  intro α hα
  rw [wienerHermiteBasis.repr_apply_apply]
  have hsum := (hasSum_wienerL2Iso h).mapL (innerSL ℝ (wienerHermiteBasis α))
  have hzero : ∀ k : ℕ, (innerSL ℝ (wienerHermiteBasis α))
      ((TauCeti.hermiteHilbertBasis ℝ).repr h k • wienerCoordLp k) = 0 := fun k ↦ by
    rw [innerSL_apply_apply, real_inner_smul_right, ← wienerHermiteLp_single_one,
      ← coe_wienerHermiteBasis]
    have hne : α ≠ Finsupp.single k 1 := by
      intro heq
      have hdeg : α.sum (fun _ m ↦ m) = 1 := by simp [heq]
      omega
    rw [orthonormal_iff_ite.mp wienerHermiteBasis.orthonormal α (Finsupp.single k 1),
      ite_eq_right, mul_zero]
    exact fun h ↦ absurd h hne
  simp_rw [hzero] at hsum
  exact hsum.unique hasSum_zero

/-- **Positive linear witness**: for any nonzero `h : WienerH`, the Gaussian observable
`wienerIso h` is almost everywhere nonzero under `wienerSeqMeasure`. -/
theorem ae_ne_zero_wienerIso {h : WienerH} (hh : h ≠ 0) :
    ∀ᵐ ω ∂wienerSeqMeasure, wienerIso h ω ≠ 0 := by
  have hL2_ne : wienerL2Iso h ≠ 0 := fun h0 ↦ hh <| wienerL2Iso.injective (by simp [h0])
  filter_upwards [ae_ne_zero_of_inFiniteWienerChaos hL2_ne (inFiniteWienerChaos_wienerL2Iso h),
    wienerIso_ae_eq_coeFn_wienerL2Iso h] with ω h1 h2
  rwa [h2]

/-- Every multi-index Hermite basis element `wienerHermiteBasis α` belongs to finite Wiener chaos
of degree `α.sum (fun _ k ↦ k)`. -/
theorem inFiniteWienerChaos_wienerHermiteBasis (α : ℕ →₀ ℕ) :
    InFiniteWienerChaos (α.sum fun _ k ↦ k) (wienerHermiteBasis α) := by
  intro β hβ
  have hne : α ≠ β := by
    intro heq
    rw [heq] at hβ
    exact lt_irrefl _ hβ
  rw [wienerHermiteBasis.repr_apply_apply,
    orthonormal_iff_ite.mp wienerHermiteBasis.orthonormal β α, ite_eq_right]
  exact fun h ↦ absurd h hne.symm

/-- **Positive chaos witness**: every multi-index Hermite basis element `wienerHermiteBasis α`
(including quadratic degree-`2` chaos `Finsupp.single 0 2`) is almost everywhere nonzero. -/
theorem ae_ne_zero_wienerHermiteBasis (α : ℕ →₀ ℕ) :
    ∀ᵐ ω ∂wienerSeqMeasure, wienerHermiteBasis α ω ≠ 0 := by
  have hne : wienerHermiteBasis α ≠ 0 := fun h0 ↦ by
    have hnorm : ‖wienerHermiteBasis α‖ = 1 := wienerHermiteBasis.orthonormal.1 α
    simp [h0] at hnorm
  exact ae_ne_zero_of_inFiniteWienerChaos hne (inFiniteWienerChaos_wienerHermiteBasis α)

/-- **Sharpness witness (zero hypothesis)**: `0 ∈ L²(wienerSeqMeasure)` lies in every finite Wiener
chaos, yet is not almost everywhere nonzero. -/
theorem not_ae_ne_zero_zero_inFiniteWienerChaos (d : ℕ) :
    InFiniteWienerChaos d (0 : Lp ℝ 2 wienerSeqMeasure) ∧
      ¬ (∀ᵐ ω ∂wienerSeqMeasure, ((0 : Lp ℝ 2 wienerSeqMeasure) : WienerOmega → ℝ) ω ≠ 0) := by
  refine ⟨inFiniteWienerChaos_zero d, fun hne ↦ ?_⟩
  have hfalse : ∀ᵐ ω ∂wienerSeqMeasure, False := by
    filter_upwards [hne, Lp.coeFn_zero ℝ 2 wienerSeqMeasure] with ω h1 h2
    exact h1 (by rw [h2]; rfl)
  exact IsProbabilityMeasure.ne_zero wienerSeqMeasure (by simpa using hfalse)

private lemma measurableSet_posFirstCoord :
    MeasurableSet ((fun ω : WienerOmega ↦ ω 0) ⁻¹' Set.Ioi (0 : ℝ)) :=
  measurableSet_Ioi.preimage (measurable_pi_apply 0)

private lemma wienerSeqMeasure_posFirstCoord :
    wienerSeqMeasure ((fun ω : WienerOmega ↦ ω 0) ⁻¹' Set.Ioi (0 : ℝ)) = 2⁻¹ := by
  rw [← Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioi, wienerSeqMeasure_map_eval]
  have hreal : (gaussianReal 0 1).real (Set.Ioi 0) = 1 / 2 := by
    rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero 0, sub_zero,
      zero_div, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  rw [← MeasureTheory.ofReal_measureReal (μ := gaussianReal 0 1) (s := Set.Ioi 0), hreal,
    one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

/-- The `L²(wienerSeqMeasure)` indicator `1_{ω 0 > 0}` on the first coordinate half-space. -/
def wienerPosFirstCoordIndLp : Lp ℝ 2 wienerSeqMeasure :=
  indicatorConstLp 2 ((measurableSet_Ioi (a := (0 : ℝ))).preimage (measurable_pi_apply 0))
    (measure_ne_top _ _) (1 : ℝ)

/-- `wienerPosFirstCoordIndLp` is nonzero in `L²(wienerSeqMeasure)`. -/
theorem wienerPosFirstCoordIndLp_ne_zero : wienerPosFirstCoordIndLp ≠ 0 := by
  intro h0
  have hnorm : ‖wienerPosFirstCoordIndLp‖ = 0 := by simp [h0]
  have hreal : wienerSeqMeasure.real ((fun ω : WienerOmega ↦ ω 0) ⁻¹' Set.Ioi (0 : ℝ)) = 1 / 2 := by
    rw [Measure.real_def, wienerSeqMeasure_posFirstCoord]
    norm_num
  have hind : ‖wienerPosFirstCoordIndLp‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [wienerPosFirstCoordIndLp,
      norm_indicatorConstLp (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num), hreal]
    norm_num
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hnorm] at hind
  norm_num at hind

/-- `wienerPosFirstCoordIndLp` vanishes on `{ω | ω 0 ≤ 0}` of measure `1 / 2`, hence fails
almost-everywhere non-vanishing. -/
theorem not_ae_ne_zero_wienerPosFirstCoordIndLp :
    ¬ (∀ᵐ ω ∂wienerSeqMeasure, wienerPosFirstCoordIndLp ω ≠ 0) := by
  intro hne
  have hind_ae : ⇑wienerPosFirstCoordIndLp =ᵐ[wienerSeqMeasure]
      ((fun ω : WienerOmega ↦ ω 0) ⁻¹' Set.Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) :=
    indicatorConstLp_coeFn
  have hzero_on : ∀ᵐ ω ∂wienerSeqMeasure,
      ω ∈ ((fun ω : WienerOmega ↦ ω 0) ⁻¹' Set.Ioi (0 : ℝ))ᶜ → False := by
    filter_upwards [hne, hind_ae] with ω h1 h2 hc
    have hval : wienerPosFirstCoordIndLp ω = 0 := by
      rw [h2, Set.indicator_of_notMem hc]
    exact h1 hval
  have hnull : wienerSeqMeasure ((fun ω : WienerOmega ↦ ω 0) ⁻¹' Set.Ioi (0 : ℝ))ᶜ = 0 :=
    ae_iff.mp (by simpa [Set.compl_def] using hzero_on)
  rw [prob_compl_eq_one_sub measurableSet_posFirstCoord, wienerSeqMeasure_posFirstCoord] at hnull
  have hhalf : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by norm_num
  rw [hhalf] at hnull
  norm_num at hnull

/-- **Sharpness witness (finite-chaos hypothesis)**: `wienerPosFirstCoordIndLp = 1_{ω 0 > 0}`
belongs to no finite Wiener chaos `finiteWienerChaosSubmodule d`. -/
theorem not_inFiniteWienerChaos_wienerPosFirstCoordIndLp (d : ℕ) :
    ¬ InFiniteWienerChaos d wienerPosFirstCoordIndLp :=
  mt (ae_ne_zero_of_inFiniteWienerChaos wienerPosFirstCoordIndLp_ne_zero)
    not_ae_ne_zero_wienerPosFirstCoordIndLp

end Witnesses

end PaperLib.ProbabilityTheory
