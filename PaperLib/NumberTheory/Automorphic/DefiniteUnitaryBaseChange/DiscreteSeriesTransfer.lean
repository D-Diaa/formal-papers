/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.ArthurParameterWeights
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.CompactWeylCharacter
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.EndoscopicCharacterLift
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.KottwitzSignProduct

import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Archimedean Discrete-Series $L$-Packets, Shelstad Transfer, and Pseudocoefficient Traces

For $\mathrm{U}(p, q)$ with $K_\infty = \mathrm{U}(p) \times \mathrm{U}(q)$ and elliptic torus
$T = \mathrm{U}(1)^{p + q}$, this module proves under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
1. Discrete-series $L$-packets $\Pi(d; p, q) = W^K \subset \mathfrak{S}_{p + q}$ of size
   $\binom{p + q}{p}$, definite uniqueness, signature symmetry, Harish-Chandra parameters, and
   Vogan–Blattner minimal $K_\infty$-types.
2. Universal Kottwitz sign identity $e(\mathrm{U}(p, q))\,e(\mathrm{U}(p + q, 0)) = (-1)^{p q}$,
   Shelstad–Labesse inner-form transfer to $\mathrm{U}(p + q)$, and $L^2(K_\infty)$-orthonormality.
3. Clozel–Delorme / Labesse pseudocoefficient orthogonality, Kottwitz-weighted inner-form trace
   comparison, and twisted $\mathrm{GL}_n(\mathbb{C})$ Lefschetz trace identity.
4. Endoscopic $\kappa$-twisted packet sums, full and reduced $\overline{S}_\phi$ Fourier inversion,
   Lefschetz multiplicity sums, and balanced-signature odd-weight cancellation.
5. Concrete $\mathrm{U}(1, 1)$, $\mathrm{U}(2, 1)$, $\mathrm{U}(3, 1)$, $\mathrm{U}(2, 2)$
   realizations and sharpness counterexamples.

## References

- Harish-Chandra (1966); Shelstad (1979, 1982); Kottwitz (1983, 1990); Knapp (1986), Ch. IX.
- Clozel (1990); Clozel–Delorme (1990); Rogawski (1990); Labesse (1999 §3.3; 2011 §1.5 & §5.1).
-/

public noncomputable section

open Complex MeasureTheory
open scoped BigOperators ComplexConjugate Matrix

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### Private Helpers -/

private lemma units_int_sq_dst (u : ℤˣ) : u * u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rfl

private lemma units_int_complex_sq_dst (u : ℤˣ) : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

private lemma kottwitzRescale_eq_smul_dst (e : ℤˣ) (c : ℂ) : kottwitzRescale e c = e • c := by
  rcases Int.units_eq_one_or e with rfl | rfl <;>
    simp [kottwitzRescale_one, kottwitzRescale_neg_one, Units.smul_def]

private lemma perm_apply_inv_dst {α : Type*} (τ : Equiv.Perm α) (x : α) : τ (τ⁻¹ x) = x := by
  change (τ * τ⁻¹) x = x; rw [mul_inv_cancel, Equiv.Perm.one_apply]

private lemma perm_inv_apply_dst {α : Type*} (τ : Equiv.Perm α) (x : α) : τ⁻¹ (τ x) = x := by
  change (τ⁻¹ * τ) x = x; rw [inv_mul_cancel, Equiv.Perm.one_apply]

private lemma strictMono_perm_eq_one_dst {n : ℕ} {τ : Equiv.Perm (Fin n)} (hτ : StrictMono τ) :
    τ = 1 :=
  Equiv.ext <| congrFun <|
    (Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin n))) (by simp)
        (fun _ ↦ Finset.mem_univ _) hτ).trans
      (Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin n))) (by simp)
        (fun _ ↦ Finset.mem_univ _) strictMono_id).symm

private lemma eq_and_perm_eq_of_strictAnti_dst {n : ℕ} {α : Type*} [LinearOrder α]
    {μ₁ μ₂ : Fin n → α} (hμ₁ : StrictAnti μ₁) (hμ₂ : StrictAnti μ₂)
    {σ₁ σ₂ : Equiv.Perm (Fin n)} (hcomp : μ₁ ∘ σ₁ = μ₂ ∘ σ₂) : μ₁ = μ₂ ∧ σ₁ = σ₂ := by
  let τ : Equiv.Perm (Fin n) := σ₁ * σ₂⁻¹
  have hτ_eq : ∀ k : Fin n, μ₁ (τ k) = μ₂ k := fun k ↦ by
    change μ₁ (σ₁ (σ₂⁻¹ k)) = μ₂ k
    simpa only [Function.comp_apply, perm_apply_inv_dst] using congrFun hcomp (σ₂⁻¹ k)
  have hτ1 : τ = 1 := strictMono_perm_eq_one_dst fun i j hij ↦ by
    have hlt : μ₁ (τ j) < μ₁ (τ i) := by rw [hτ_eq i, hτ_eq j]; exact hμ₂ hij
    by_contra hnot; exact (not_le_of_gt hlt) (hμ₁.antitone (not_lt.mp hnot))
  exact ⟨funext fun k ↦ by simpa only [hτ1, Equiv.Perm.one_apply] using hτ_eq k,
    mul_inv_eq_one.mp hτ1⟩

private lemma strictMono_fin_step_le {k N : ℕ} {f : Fin k → Fin N} (hf : StrictMono f)
    {j₁ j₂ : Fin k} (hj : j₁ ≤ j₂) :
    (j₂.1 : ℤ) - (j₁.1 : ℤ) ≤ ((f j₂).1 : ℤ) - ((f j₁).1 : ℤ) := by
  suffices h : ∀ d a : ℕ, ∀ ha : a + d < k,
      (d : ℤ) ≤ ((f ⟨a + d, ha⟩).1 : ℤ) - ((f ⟨a, by omega⟩).1 : ℤ) by
    have hs := h (j₂.1 - j₁.1) j₁.1 (by have : j₁.1 ≤ j₂.1 := hj; omega)
    rwa [show (⟨j₁.1 + (j₂.1 - j₁.1), by have : j₁.1 ≤ j₂.1 := hj; omega⟩ : Fin k) = j₂ from
        Fin.ext (Nat.add_sub_of_le hj), show (⟨j₁.1, by omega⟩ : Fin k) = j₁ from Fin.ext rfl,
      Nat.cast_sub (show j₁.1 ≤ j₂.1 from hj)] at hs
  intro d; induction d with
  | zero => intro _ _; simp
  | succ d ih =>
    intro a ha; have := ih a (by omega)
    have : (f ⟨a + d, by omega⟩).1 < (f ⟨a + (d + 1), ha⟩).1 :=
      hf (show (⟨a + d, by omega⟩ : Fin k) < ⟨a + (d + 1), ha⟩ by simp [Fin.lt_def])
    omega

private lemma two_mul_sum_fin_val_dst (n : ℕ) :
    2 * (∑ k : Fin n, (k.1 : ℤ)) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, mul_add]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]; push_cast; ring

private lemma castAdd_ne_natAdd_dst {p q : ℕ} (i : Fin p) (j : Fin q) :
    Fin.castAdd q i ≠ Fin.natAdd p j := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega

private lemma compactWeylShift_eq_dst (n : ℕ) (k : Fin n) :
    compactWeylShift n k = (n : ℤ) - 1 - (k.1 : ℤ) := by
  have h := compactWeylShift_rev n (Fin.rev k); rw [Fin.rev_rev, Fin.val_rev] at h; omega

private lemma endoscopicWeightLeft_apply_dst {p q : ℕ} (d : TauCeti.DominantWeight (p + q))
    (w : Equiv.Perm (Fin (p + q))) (hw : IsShufflePerm p q w) (i : Fin p) :
    (endoscopicWeightLeft d w hw).1 i =
      d.1 (w (Fin.castAdd q i)) + compactWeylShift (p + q) (w (Fin.castAdd q i)) -
        compactWeylShift p i := by
  have h := congrFun (endoscopicWeight_shifted_append d w hw) (Fin.castAdd q i)
  simp only [Fin.append_left, Function.comp_apply] at h; omega

private lemma endoscopicWeightRight_apply_dst {p q : ℕ} (d : TauCeti.DominantWeight (p + q))
    (w : Equiv.Perm (Fin (p + q))) (hw : IsShufflePerm p q w) (j : Fin q) :
    (endoscopicWeightRight d w hw).1 j =
      d.1 (w (Fin.natAdd p j)) + compactWeylShift (p + q) (w (Fin.natAdd p j)) -
        compactWeylShift q j := by
  have h := congrFun (endoscopicWeight_shifted_append d w hw) (Fin.natAdd p j)
  simp only [Fin.append_right, Function.comp_apply] at h; omega

private lemma shuffleDual_apply_dst {p q : ℕ} {w : Equiv.Perm (Fin (p + q))}
    (hw : IsShufflePerm p q w) :
    (∀ i : Fin p, shuffleDual w (Fin.castAdd q i) = Fin.rev (w (Fin.castAdd q (Fin.rev i)))) ∧
    (∀ j : Fin q, shuffleDual w (Fin.natAdd p j) = Fin.rev (w (Fin.natAdd p (Fin.rev j)))) := by
  have hd : (0 : TauCeti.DominantWeight (p + q)).dual = 0 := Subtype.ext (funext fun _ ↦ by simp)
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have hL := congrArg (fun u : TauCeti.DominantWeight p ↦ u.1 i) (endoscopicWeight_dual 0 w hw).1
    rw [hd, endoscopicWeightLeft_apply_dst, TauCeti.DominantWeight.shift_apply,
      TauCeti.DominantWeight.dual_apply, endoscopicWeightLeft_apply_dst] at hL
    simp only [TauCeti.DominantWeight.zero_apply, zero_add, compactWeylShift_eq_dst,
      Fin.val_rev] at hL
    have := i.2; have := (w (Fin.castAdd q (Fin.rev i))).2
    exact Fin.ext (by rw [Fin.val_rev]; omega)
  · have hR := congrArg (fun u : TauCeti.DominantWeight q ↦ u.1 j) (endoscopicWeight_dual 0 w hw).2
    rw [hd, endoscopicWeightRight_apply_dst, TauCeti.DominantWeight.shift_apply,
      TauCeti.DominantWeight.dual_apply, endoscopicWeightRight_apply_dst] at hR
    simp only [TauCeti.DominantWeight.zero_apply, zero_add, compactWeylShift_eq_dst,
      Fin.val_rev] at hR
    have := j.2; have := (w (Fin.natAdd p (Fin.rev j))).2
    exact Fin.ext (by rw [Fin.val_rev]; omega)

private lemma continuous_finset_sum_dst {X A ι : Type*} [TopologicalSpace X] [AddCommMonoid A]
    [TopologicalSpace A] [ContinuousAdd A] (s : Finset ι) {f : ι → X → A}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact continuous_const
  | insert a t hat ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x from
      funext fun _ ↦ Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_dst {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {f : ι → X → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ :=
  (show Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧ (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ
    from by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t hat ih =>
        obtain ⟨hts, hti⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
        have ha := hf a (Finset.mem_insert_self a t); simp_rw [Finset.sum_insert hat]
        exact ⟨ha.add hts, by rw [MeasureTheory.integral_add ha hts, hti]⟩).2

private lemma eq_of_continuous_eq_on_weylReg_dst {n : ℕ} {f g : (Fin n → ℝ) → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (hreg : ∀ θ : Fin n → ℝ, compactWeylNumerator (compactWeylShift n) θ ≠ 0 → f θ = g θ)
    (θ : Fin n → ℝ) : f θ = g θ := by
  let φ : ℝ → Fin n → ℝ := fun ε k ↦ θ k + ε * (k.1 : ℝ)
  have hpair : ∀ p : Fin n × Fin n, p.1 < p.2 → ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      Complex.exp (Complex.I * (φ ε p.1 : ℂ)) ≠ Complex.exp (Complex.I * (φ ε p.2 : ℂ)) :=
    fun ⟨i, j⟩ hij ↦ by
      by_cases heq : Complex.exp (Complex.I * (θ i : ℂ)) = Complex.exp (Complex.I * (θ j : ℂ))
      · have hδ : (0 : ℝ) < Real.pi / ((n : ℝ) + 1) := by positivity
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with
          ε hε0 hε1 hce
        have h1 : Complex.exp (((ε * ((j.1 : ℝ) - (i.1 : ℝ)) : ℝ) : ℂ) * Complex.I) = 1 := by
          rw [show ((ε * ((j.1 : ℝ) - (i.1 : ℝ)) : ℝ) : ℂ) * Complex.I =
              (Complex.I * (φ ε j : ℂ) - Complex.I * (θ j : ℂ)) +
                -(Complex.I * (φ ε i : ℂ) - Complex.I * (θ i : ℂ)) by dsimp [φ]; push_cast; ring]
          simp only [Complex.exp_add, Complex.exp_sub, Complex.exp_neg, hce, heq]
          exact mul_inv_cancel₀ (div_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
        have him := congrArg Complex.im h1
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at him
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add, Complex.one_im] at him
        have hpos : (0 : ℝ) < (j.1 : ℝ) - (i.1 : ℝ) := sub_pos.mpr (by exact_mod_cast hij)
        have hlt : (j.1 : ℝ) - (i.1 : ℝ) < (n : ℝ) + 1 := by
          have : (j.1 : ℝ) < n := by exact_mod_cast j.2
          have : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _; linarith
        have hpi := (mul_lt_mul' hε1.le hlt hpos.le hδ).trans_eq (div_mul_cancel₀ _ (by positivity))
        exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos hε0 hpos) hpi).ne' him
      · filter_upwards [nhdsWithin_le_nhds ((show Continuous (fun ε : ℝ ↦
            Complex.exp (Complex.I * (φ ε i : ℂ)) - Complex.exp (Complex.I * (φ ε j : ℂ))) by
              fun_prop).continuousAt.eventually_ne (by simpa [φ] using sub_ne_zero.mpr heq))] with
          ε hε; exact sub_ne_zero.mp hε
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), f (φ ε) = g (φ ε) := by
    have hall : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ p : Fin n × Fin n, p.1 < p.2 →
        Complex.exp (Complex.I * (φ ε p.1 : ℂ)) ≠ Complex.exp (Complex.I * (φ ε p.2 : ℂ)) :=
      Filter.eventually_all.mpr fun p ↦ if hp : p.1 < p.2 then (hpair p hp).mono fun _ h _ ↦ h
        else Filter.Eventually.of_forall fun _ h ↦ absurd h hp
    filter_upwards [hall] with ε hε
    refine hreg (φ ε) ?_
    rw [compactWeylNumerator_compactWeylShift_eq_vandermondeProd, Finset.prod_ne_zero_iff]
    exact fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr (hε (i, j) (Finset.mem_Ioi.mp hj))
  have hφ : Filter.Tendsto φ (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds θ) := by
    simpa [φ] using ((continuous_pi fun _ ↦ by fun_prop : Continuous φ).tendsto 0).mono_left
      nhdsWithin_le_nhds
  exact tendsto_nhds_unique (((hf.tendsto θ).comp hφ).congr' hev) ((hg.tendsto θ).comp hφ)

private lemma eq_of_continuous_eq_on_weylReg_prod_dst {n₁ n₂ : ℕ}
    {f g : (Fin n₁ → ℝ) → (Fin n₂ → ℝ) → ℂ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (hreg : ∀ θ₁ θ₂, compactWeylNumerator (compactWeylShift n₁) θ₁ ≠ 0 →
      compactWeylNumerator (compactWeylShift n₂) θ₂ ≠ 0 → f θ₁ θ₂ = g θ₁ θ₂)
    (θ₁ : Fin n₁ → ℝ) (θ₂ : Fin n₂ → ℝ) : f θ₁ θ₂ = g θ₁ θ₂ :=
  eq_of_continuous_eq_on_weylReg_dst (hf.comp (continuous_id.prodMk continuous_const))
    (hg.comp (continuous_id.prodMk continuous_const)) (fun θ₁' h1 ↦
      eq_of_continuous_eq_on_weylReg_dst (hf.comp (continuous_const.prodMk continuous_id))
        (hg.comp (continuous_const.prodMk continuous_id)) (fun θ₂' h2 ↦ hreg θ₁' θ₂' h1 h2) θ₂) θ₁

private lemma compactWeyl_finCongr_dst {n m : ℕ} (h : n = m)
    (d₁ : TauCeti.DominantWeight n) (d₂ : TauCeti.DominantWeight m)
    (hd : ∀ k, d₁.1 k = d₂.1 (finCongr h k))
    (θ₁ : Fin n → ℝ) (θ₂ : Fin m → ℝ) (hθ : ∀ k, θ₁ k = θ₂ (finCongr h k)) :
    compactWeylNumerator (compactWeylShift n) θ₁ = compactWeylNumerator (compactWeylShift m) θ₂ ∧
      compactWeylCharacter d₁ θ₁ = compactWeylCharacter d₂ θ₂ := by
  subst h; rw [show d₁ = d₂ from Subtype.ext (funext hd), show θ₁ = θ₂ from funext hθ]
  exact ⟨rfl, rfl⟩

/-! ### 1. Harish-Chandra Discrete-Series $L$-Packets $\Pi(d; p, q)$ for $\mathrm{U}(p, q)$ -/

section DiscreteSeriesPackets

/-- Parameter set $\Pi(d; p, q) = W^K \subset \mathfrak{S}_{p + q}$ of the Harish-Chandra
discrete-series $L$-packet of $\mathrm{U}(p, q)$ (Harish-Chandra 1966; Shelstad 1979; Knapp 1986,
Ch. IX; Labesse 2011, §1.5). -/
@[ext]
structure DiscreteSeriesPacket (p q : ℕ) where
  /-- Underlying $(p, q)$-shuffle coset representative in $\mathfrak{S}_{p + q}$. -/
  perm : Equiv.Perm (Fin (p + q))
  /-- Proof that `perm` lies in the $(p, q)$-shuffle coset set $W^K$. -/
  isShuffle : IsShufflePerm p q perm

/-- Canonical bijection identifying `DiscreteSeriesPacket p q` with $p$-element subsets of
`Fin (p + q)`. -/
def discreteSeriesPacketEquivPowersetCard (p q : ℕ) :
    DiscreteSeriesPacket p q ≃ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))) :=
  (⟨fun w ↦ ⟨w.perm, w.isShuffle⟩, fun w ↦ ⟨w.1, w.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
    DiscreteSeriesPacket p q ≃ _).trans (shufflePermEquivPowersetCard p q)

instance instFintypeDiscreteSeriesPacket (p q : ℕ) : Fintype (DiscreteSeriesPacket p q) :=
  Fintype.ofEquiv _ (discreteSeriesPacketEquivPowersetCard p q).symm

instance instDecidableEqDiscreteSeriesPacket (p q : ℕ) : DecidableEq (DiscreteSeriesPacket p q) :=
  fun a b ↦ decidable_of_iff (a.perm = b.perm)
    ⟨fun h ↦ DiscreteSeriesPacket.ext h, fun h ↦ congrArg DiscreteSeriesPacket.perm h⟩

/-- Identity (holomorphic) member $w = 1 \in \Pi(d; p, q)$. -/
def DiscreteSeriesPacket.one (p q : ℕ) : DiscreteSeriesPacket p q := ⟨1, isShufflePerm_one p q⟩

/-- Contragredient involution $w \mapsto w^\vee$ on `DiscreteSeriesPacket p q`. -/
def DiscreteSeriesPacket.dual {p q : ℕ} (w : DiscreteSeriesPacket p q) :
    DiscreteSeriesPacket p q := ⟨shuffleDual w.perm, isShufflePerm_shuffleDual w.isShuffle⟩

@[simp]
theorem DiscreteSeriesPacket.dual_dual {p q : ℕ} (w : DiscreteSeriesPacket p q) :
    w.dual.dual = w := DiscreteSeriesPacket.ext (shuffleDual_involutive p q w.perm)

/-- **Exact Discrete-Series $L$-Packet Cardinality** (Harish-Chandra 1966; Knapp 1986, Thm. 9.20):
`Fintype.card (DiscreteSeriesPacket p q) = (p + q).choose p`. -/
@[simp]
theorem card_discreteSeriesPacket (p q : ℕ) :
    Fintype.card (DiscreteSeriesPacket p q) = (p + q).choose p := by
  rw [Fintype.card_congr (discreteSeriesPacketEquivPowersetCard p q), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Definite Uniqueness**: `DiscreteSeriesPacket n 0` and `DiscreteSeriesPacket 0 n` have size 1
and unique element `one`. -/
theorem card_discreteSeriesPacket_zero_right (n : ℕ) :
    Fintype.card (DiscreteSeriesPacket n 0) = 1 := by
  rw [card_discreteSeriesPacket, add_zero, Nat.choose_self]

theorem card_discreteSeriesPacket_zero_left (n : ℕ) :
    Fintype.card (DiscreteSeriesPacket 0 n) = 1 := by
  rw [card_discreteSeriesPacket, zero_add, Nat.choose_zero_right]

theorem discreteSeriesPacket_definite_unique {n : ℕ} (w₁ : DiscreteSeriesPacket n 0)
    (w₂ : DiscreteSeriesPacket 0 n) :
    w₁ = DiscreteSeriesPacket.one n 0 ∧ w₂ = DiscreteSeriesPacket.one 0 n :=
  ⟨DiscreteSeriesPacket.ext <| strictMono_perm_eq_one_dst fun i j hij ↦ by
      simpa only [show Fin.castAdd 0 i = i from Fin.ext rfl,
        show Fin.castAdd 0 j = j from Fin.ext rfl] using w₁.isShuffle.1 hij,
   DiscreteSeriesPacket.ext <| strictMono_perm_eq_one_dst fun i j hij ↦ by
      let e : Fin (0 + n) ≃ Fin n := finCongr (zero_add n)
      simpa only [show Fin.natAdd 0 (e i) = i from Fin.ext (zero_add i.1),
        show Fin.natAdd 0 (e j) = j from Fin.ext (zero_add j.1)] using
          w₂.isShuffle.2 (show e i < e j from hij)⟩

private def blockSwapEquiv (p q : ℕ) : Fin (q + p) ≃ Fin (p + q) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin q) (Fin p)).trans finSumFinEquiv)

private def swapShufflePerm (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) :
    Equiv.Perm (Fin (q + p)) := (blockSwapEquiv p q).trans (w.trans (finCongr (add_comm p q)))

private lemma blockSwapEquiv_apply_dst (p q : ℕ) :
    (∀ j : Fin q, blockSwapEquiv p q (Fin.castAdd p j) = Fin.natAdd p j) ∧
    (∀ i : Fin p, blockSwapEquiv p q (Fin.natAdd q i) = Fin.castAdd q i) :=
  ⟨fun _ ↦ by change finSumFinEquiv (Equiv.sumComm _ _ (finSumFinEquiv.symm _)) = _; simp,
   fun _ ↦ by change finSumFinEquiv (Equiv.sumComm _ _ (finSumFinEquiv.symm _)) = _; simp⟩

private lemma swapShufflePerm_apply_dst (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) :
    (∀ j : Fin q, swapShufflePerm p q w (Fin.castAdd p j) =
      finCongr (add_comm p q) (w (Fin.natAdd p j))) ∧
    (∀ i : Fin p, swapShufflePerm p q w (Fin.natAdd q i) =
      finCongr (add_comm p q) (w (Fin.castAdd q i))) :=
  ⟨fun _ ↦ by change finCongr (add_comm p q) (w (blockSwapEquiv p q _)) = _
              rw [(blockSwapEquiv_apply_dst p q).1],
   fun _ ↦ by change finCongr (add_comm p q) (w (blockSwapEquiv p q _)) = _
              rw [(blockSwapEquiv_apply_dst p q).2]⟩

private lemma isShufflePerm_swapShufflePerm {p q : ℕ} {w : Equiv.Perm (Fin (p + q))}
    (hw : IsShufflePerm p q w) : IsShufflePerm q p (swapShufflePerm p q w) :=
  ⟨fun _ _ hj ↦ by simp only [(swapShufflePerm_apply_dst p q w).1]; exact hw.2 hj,
   fun _ _ hi ↦ by simp only [(swapShufflePerm_apply_dst p q w).2]; exact hw.1 hi⟩

private lemma swapShufflePerm_inv (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) :
    swapShufflePerm q p (swapShufflePerm p q w) = w := by
  ext k; obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
  · simp only [finSumFinEquiv_apply_left, (swapShufflePerm_apply_dst q p _).1,
      (swapShufflePerm_apply_dst p q w).2, finCongr_apply, Fin.val_cast]
  · simp only [finSumFinEquiv_apply_right, (swapShufflePerm_apply_dst q p _).2,
      (swapShufflePerm_apply_dst p q w).1, finCongr_apply, Fin.val_cast]

/-- **Signature Symmetry Equivalence**: canonical involution $\Pi(d; p, q) \simeq \Pi(d; q, p)$. -/
def discreteSeriesPacketSymmEquiv (p q : ℕ) :
    DiscreteSeriesPacket p q ≃ DiscreteSeriesPacket q p :=
  ⟨fun w ↦ ⟨swapShufflePerm p q w.perm, isShufflePerm_swapShufflePerm w.isShuffle⟩,
   fun w ↦ ⟨swapShufflePerm q p w.perm, isShufflePerm_swapShufflePerm w.isShuffle⟩,
   fun w ↦ DiscreteSeriesPacket.ext (swapShufflePerm_inv p q w.perm),
   fun w ↦ DiscreteSeriesPacket.ext (swapShufflePerm_inv q p w.perm)⟩

/-- **Sign Law of Signature Symmetry**: swapping $(p, q) \leftrightarrow (q, p)$ multiplies
$\mathrm{sgn}(w)$ by $(-1)^{p q}$. -/
theorem sign_discreteSeriesPacketSymmEquiv (p q : ℕ) (w : DiscreteSeriesPacket p q) :
    Equiv.Perm.sign (discreteSeriesPacketSymmEquiv p q w).perm =
      (-1 : ℤˣ) ^ (p * q) * Equiv.Perm.sign w.perm := by
  let c : Fin (p + q) ≃ Fin (q + p) := finCongr (add_comm p q)
  have hfac : (discreteSeriesPacketSymmEquiv p q w).perm =
      c.permCongr w.perm * shuffleDual (1 : Equiv.Perm (Fin (q + p))) := by
    ext k
    change (c (w.perm (blockSwapEquiv p q k))).1 =
      (c (w.perm (c.symm (shuffleDual (1 : Equiv.Perm (Fin (q + p))) k)))).1
    refine congrArg (fun x ↦ (c (w.perm x)).1) (Fin.ext ?_)
    obtain ⟨j | i, rfl⟩ := finSumFinEquiv.surjective k
    · simp only [c, finSumFinEquiv_apply_left, (blockSwapEquiv_apply_dst p q).1,
        (shuffleDual_apply_dst (isShufflePerm_one q p)).1, Equiv.Perm.one_apply, finCongr_symm,
        finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.val_rev, Fin.val_castAdd]
      have := j.2; omega
    · simp only [c, finSumFinEquiv_apply_right, (blockSwapEquiv_apply_dst p q).2,
        (shuffleDual_apply_dst (isShufflePerm_one q p)).2, Equiv.Perm.one_apply, finCongr_symm,
        finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_rev, Fin.val_natAdd]
      have := i.2; omega
  rw [hfac, map_mul, Equiv.Perm.sign_permCongr, sign_shuffleDual, map_one, mul_one, mul_comm q p,
    mul_comm]

/-- Positive-block Harish-Chandra parameter $\lambda_+(d, w)$ on $\mathrm{U}(p)$. -/
@[expose]
def hcParamPos {p q : ℕ} (d : TauCeti.DominantWeight (p + q))
    (w : DiscreteSeriesPacket p q) (i : Fin p) : ℚ := hcInfChar d (w.perm (Fin.castAdd q i))

/-- Negative-block Harish-Chandra parameter $\lambda_-(d, w)$ on $\mathrm{U}(q)$. -/
@[expose]
def hcParamNeg {p q : ℕ} (d : TauCeti.DominantWeight (p + q))
    (w : DiscreteSeriesPacket p q) (j : Fin q) : ℚ := hcInfChar d (w.perm (Fin.natAdd p j))

/-- **Strict Monotonicity, Disjointness, and Full Injectivity of Harish-Chandra Parameters**. -/
theorem strictAnti_hcParam {p q : ℕ} (d : TauCeti.DominantWeight (p + q))
    (w : DiscreteSeriesPacket p q) :
    StrictAnti (hcParamPos d w) ∧ StrictAnti (hcParamNeg d w) :=
  ⟨(strictAnti_hcInfChar d).comp_strictMono w.isShuffle.1,
   (strictAnti_hcInfChar d).comp_strictMono w.isShuffle.2⟩

theorem hcParam_disjoint {p q : ℕ} (d : TauCeti.DominantWeight (p + q))
    (w : DiscreteSeriesPacket p q) (i : Fin p) (j : Fin q) :
    hcParamPos d w i ≠ hcParamNeg d w j := fun h ↦
  castAdd_ne_natAdd_dst i j (w.perm.injective (hcInfChar_injective_coord d h))

theorem hcParam_injective_pair {p q : ℕ}
    {d₁ d₂ : TauCeti.DominantWeight (p + q)} {w₁ w₂ : DiscreteSeriesPacket p q}
    (hpos : hcParamPos d₁ w₁ = hcParamPos d₂ w₂) (hneg : hcParamNeg d₁ w₁ = hcParamNeg d₂ w₂) :
    d₁ = d₂ ∧ w₁ = w₂ := by
  obtain ⟨hhc, hw⟩ := eq_and_perm_eq_of_strictAnti_dst
    (strictAnti_hcInfChar d₁) (strictAnti_hcInfChar d₂) (funext fun k ↦ by
      obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
      · exact congrFun hpos i
      · exact congrFun hneg j)
  exact ⟨injective_hcInfChar (p + q) hhc, DiscreteSeriesPacket.ext hw⟩

/-- Parity-shift bridge relating `(hcParamPos, hcParamNeg)` to `endoscopicWeightLeft/Right`. -/
theorem hcParam_endoscopicWeight_bridge {p q : ℕ} (d : TauCeti.DominantWeight (p + q))
    (w : DiscreteSeriesPacket p q) :
    (∀ i : Fin p, hcInfChar (endoscopicWeightLeft d w.perm w.isShuffle) i =
        hcParamPos d w i + (q : ℚ) / 2) ∧
    (∀ j : Fin q, hcInfChar (endoscopicWeightRight d w.perm w.isShuffle) j =
        hcParamNeg d w j + (p : ℚ) / 2) :=
  ⟨fun _ ↦ by
     dsimp only [hcParamPos]
     rw [hcInfChar_eq_compactWeylShift, hcInfChar_eq_compactWeylShift,
       endoscopicWeightLeft_apply_dst, sub_add_cancel]
     push_cast; ring,
   fun _ ↦ by
     dsimp only [hcParamNeg]
     rw [hcInfChar_eq_compactWeylShift, hcInfChar_eq_compactWeylShift,
       endoscopicWeightRight_apply_dst, sub_add_cancel]
     push_cast; ring⟩

/-- **Minimal $K_\infty$-Type Blattner Highest Weight** on $\mathrm{U}(p)$ (Knapp 1986, Thm. 9.20):
$\Lambda_+(d, w)_i = d_{w(i)} + q + 2i - 2w(i)$. -/
def blattnerWeightPos {p q : ℕ} (d : TauCeti.DominantWeight (p + q))
    (w : DiscreteSeriesPacket p q) : TauCeti.DominantWeight p :=
  ⟨fun i ↦ d.1 (w.perm (Fin.castAdd q i)) + (q : ℤ) + 2 * (i.1 : ℤ) -
      2 * ((w.perm (Fin.castAdd q i)).1 : ℤ),
   fun _ _ hi ↦ by
     have := strictMono_fin_step_le w.isShuffle.1 hi; have := d.antitone (w.isShuffle.1.monotone hi)
     linarith⟩

/-- Minimal $K_\infty$-type Blattner highest weight $\Lambda_-(d, w)$ on $\mathrm{U}(q)$. -/
def blattnerWeightNeg {p q : ℕ} (d : TauCeti.DominantWeight (p + q))
    (w : DiscreteSeriesPacket p q) : TauCeti.DominantWeight q :=
  ⟨fun j ↦ d.1 (w.perm (Fin.natAdd p j)) + (p : ℤ) + 2 * (j.1 : ℤ) -
      2 * ((w.perm (Fin.natAdd p j)).1 : ℤ),
   fun _ _ hj ↦ by
     have := strictMono_fin_step_le w.isShuffle.2 hj; have := d.antitone (w.isShuffle.2.monotone hj)
     linarith⟩

/-- **Central-Character Sum Conservation for Blattner Weights**. -/
theorem blattnerWeight_sum_eq {p q : ℕ} (d : TauCeti.DominantWeight (p + q))
    (w : DiscreteSeriesPacket p q) :
    (∑ i : Fin p, (blattnerWeightPos d w).1 i) + (∑ j : Fin q, (blattnerWeightNeg d w).1 j) =
      ∑ k : Fin (p + q), d.1 k := by
  have hsum : ∀ g : Fin (p + q) → ℤ,
      (∑ i : Fin p, g (w.perm (Fin.castAdd q i))) + (∑ j : Fin q, g (w.perm (Fin.natAdd p j))) =
        ∑ k : Fin (p + q), g k := fun g ↦
    ((Fintype.sum_sum_type fun x : Fin p ⊕ Fin q ↦ g (w.perm (finSumFinEquiv x))).symm.trans
      (Equiv.sum_comp (finSumFinEquiv.trans w.perm) g))
  have h1 := hsum d.1; have h2 := hsum (fun k ↦ (k.1 : ℤ))
  have hp := two_mul_sum_fin_val_dst p; have hq := two_mul_sum_fin_val_dst q
  have hpq := two_mul_sum_fin_val_dst (p + q); push_cast at hpq
  simp only [blattnerWeightPos, blattnerWeightNeg, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; linarith

/-- **Vogan–Blattner Minimal $K_\infty$-Type Uniqueness** across all `(d, w)`. -/
theorem blattnerWeight_injective_pair {p q : ℕ}
    {d₁ d₂ : TauCeti.DominantWeight (p + q)} {w₁ w₂ : DiscreteSeriesPacket p q}
    (hpos : blattnerWeightPos d₁ w₁ = blattnerWeightPos d₂ w₂)
    (hneg : blattnerWeightNeg d₁ w₁ = blattnerWeightNeg d₂ w₂) : d₁ = d₂ ∧ w₁ = w₂ := by
  let f : TauCeti.DominantWeight (p + q) → Fin (p + q) → ℤ := fun d k ↦ d.1 k - 2 * (k.1 : ℤ)
  have hf_anti : ∀ d, StrictAnti (f d) := fun d i j hij ↦ by
    have := d.antitone hij.le; have : (i.1 : ℤ) < (j.1 : ℤ) := by exact_mod_cast hij
    dsimp only [f]; omega
  obtain ⟨hf_eq, hw_eq⟩ := eq_and_perm_eq_of_strictAnti_dst (hf_anti d₁) (hf_anti d₂)
    (σ₁ := w₁.perm) (σ₂ := w₂.perm) (funext fun k ↦ by
      obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
      · have hi := congrArg (fun u : TauCeti.DominantWeight p ↦ u.1 i) hpos
        simp only [blattnerWeightPos, finSumFinEquiv_apply_left] at hi ⊢
        dsimp only [Function.comp_apply, f]; omega
      · have hj := congrArg (fun u : TauCeti.DominantWeight q ↦ u.1 j) hneg
        simp only [blattnerWeightNeg, finSumFinEquiv_apply_right] at hj ⊢
        dsimp only [Function.comp_apply, f]; omega)
  exact ⟨Subtype.ext (funext fun k ↦ by have hk := congrFun hf_eq k; dsimp only [f] at hk; omega),
    DiscreteSeriesPacket.ext hw_eq⟩

/-- **Contragredient Duality, Signature Symmetry, and Definite Reduction of Blattner Weights**. -/
theorem blattnerWeight_dual {p q : ℕ} (d : TauCeti.DominantWeight (p + q))
    (w : DiscreteSeriesPacket p q) :
    blattnerWeightPos d.dual w.dual = (blattnerWeightPos d w).dual ∧
      blattnerWeightNeg d.dual w.dual = (blattnerWeightNeg d w).dual := by
  refine ⟨Subtype.ext (funext fun i ↦ ?_), Subtype.ext (funext fun j ↦ ?_)⟩
  · have := i.2; have := (w.perm (Fin.castAdd q (Fin.rev i))).2
    rw [TauCeti.DominantWeight.dual_apply]; dsimp only [blattnerWeightPos,
      DiscreteSeriesPacket.dual]; rw [(shuffleDual_apply_dst w.isShuffle).1 i,
      TauCeti.DominantWeight.dual_apply, Fin.rev_rev, Fin.val_rev, Fin.val_rev]; omega
  · have := j.2; have := (w.perm (Fin.natAdd p (Fin.rev j))).2
    rw [TauCeti.DominantWeight.dual_apply]; dsimp only [blattnerWeightNeg,
      DiscreteSeriesPacket.dual]; rw [(shuffleDual_apply_dst w.isShuffle).2 j,
      TauCeti.DominantWeight.dual_apply, Fin.rev_rev, Fin.val_rev, Fin.val_rev]; omega

theorem blattnerWeight_definite {n : ℕ} (d₁ : TauCeti.DominantWeight (n + 0))
    (w₁ : DiscreteSeriesPacket n 0) (d₂ : TauCeti.DominantWeight (0 + n))
    (w₂ : DiscreteSeriesPacket 0 n) :
    (blattnerWeightPos d₁ w₁).1 = (fun i : Fin n ↦ d₁.1 (Fin.castAdd 0 i)) ∧
      (blattnerWeightNeg d₂ w₂).1 = (fun j : Fin n ↦ d₂.1 (Fin.natAdd 0 j)) := by
  obtain ⟨rfl, rfl⟩ := discreteSeriesPacket_definite_unique w₁ w₂
  exact ⟨funext fun _ ↦ by simp [blattnerWeightPos, DiscreteSeriesPacket.one],
    funext fun _ ↦ by simp [blattnerWeightNeg, DiscreteSeriesPacket.one]⟩

/-- **Harish-Chandra Discrete-Series Character Sign** $(-1)^{p q}\,\mathrm{sgn}(w)$. -/
@[expose]
def discreteSeriesSign (p q : ℕ) (w : DiscreteSeriesPacket p q) : ℤˣ :=
  (-1 : ℤˣ) ^ (p * q) * Equiv.Perm.sign w.perm

@[simp] theorem discreteSeriesSign_one (p q : ℕ) :
    discreteSeriesSign p q (DiscreteSeriesPacket.one p q) = (-1 : ℤˣ) ^ (p * q) := by
  simp [discreteSeriesSign, DiscreteSeriesPacket.one]

theorem discreteSeriesSign_dual_and_symm {p q : ℕ} (w : DiscreteSeriesPacket p q) :
    discreteSeriesSign p q w.dual = Equiv.Perm.sign w.perm ∧
      discreteSeriesSign q p (discreteSeriesPacketSymmEquiv p q w) = Equiv.Perm.sign w.perm :=
  ⟨by rw [discreteSeriesSign, DiscreteSeriesPacket.dual, sign_shuffleDual, ← mul_assoc,
      units_int_sq_dst, one_mul],
   by rw [discreteSeriesSign, sign_discreteSeriesPacketSymmEquiv, mul_comm q p, ← mul_assoc,
      units_int_sq_dst, one_mul]⟩

end DiscreteSeriesPackets

/-! ### 2. Kottwitz Inner-Form Sign Identity and Shelstad–Labesse Character Transfer -/

section ShelstadInnerFormTransfer

/-- **Universal Kottwitz Inner-Form Sign Identity** (Kottwitz 1983; Shelstad 1979; Labesse 2011,
§1.5): $e(\mathrm{U}(p, q))\,e(\mathrm{U}(p + q, 0)) = (-1)^{p q}$. -/
theorem kottwitzSignArch_mul_kottwitzSignDefinite (p q : ℕ) :
    kottwitzSignArch p q * kottwitzSignDefinite (p + q) = (-1 : ℤˣ) ^ (p * q) := by
  rw [kottwitzSignArch_eq_neg_one_pow_dist, kottwitzSignDefinite_eq,
    show (p + q) ^ 2 / 4 = (Nat.dist p q) ^ 2 / 4 + p * q from by
      have := add_sq_eq_four_mul_add_dist_sq p q; omega,
    pow_add, ← mul_assoc, units_int_sq_dst, one_mul]

/-- **Kottwitz Inner-Form Sign Relations** (archimedean-to-definite and general rank-$n$ pair). -/
theorem kottwitzSignArch_innerForm_relations {p₁ q₁ p₂ q₂ : ℕ} (h : p₁ + q₁ = p₂ + q₂) :
    kottwitzSignArch p₁ q₁ = (-1 : ℤˣ) ^ (p₁ * q₁) * kottwitzSignDefinite (p₁ + q₁) ∧
      kottwitzSignDefinite (p₁ + q₁) = (-1 : ℤˣ) ^ (p₁ * q₁) * kottwitzSignArch p₁ q₁ ∧
      kottwitzSignArch p₁ q₁ * kottwitzSignArch p₂ q₂ = (-1 : ℤˣ) ^ (p₁ * q₁ + p₂ * q₂) := by
  have h1 : ∀ a b, kottwitzSignArch a b = (-1 : ℤˣ) ^ (a * b) * kottwitzSignDefinite (a + b) :=
    fun a b ↦ by rw [← kottwitzSignArch_mul_kottwitzSignDefinite, mul_assoc, units_int_sq_dst,
      mul_one]
  refine ⟨h1 p₁ q₁, by rw [← kottwitzSignArch_mul_kottwitzSignDefinite,
      mul_comm (kottwitzSignArch _ _), mul_assoc, units_int_sq_dst, mul_one], ?_⟩
  rw [h1 p₁ q₁, h1 p₂ q₂, h, pow_add, mul_mul_mul_comm, units_int_sq_dst, mul_one]

/-- Harish-Chandra discrete-series Weyl numerator attached to $w \in \Pi(d; p, q)$. -/
@[expose]
def discreteSeriesMemberNumerator {p q : ℕ} (d : TauCeti.DominantWeight (p + q))
    (w : DiscreteSeriesPacket p q) (θ₁ : Fin p → ℝ) (θ₂ : Fin q → ℝ) : ℂ :=
  discreteSeriesSign p q w •
    (compactWeylNumerator (fun i : Fin p ↦
        d.1 (w.perm (Fin.castAdd q i)) + compactWeylShift (p + q) (w.perm (Fin.castAdd q i))) θ₁ *
      compactWeylNumerator (fun j : Fin q ↦
        d.1 (w.perm (Fin.natAdd p j)) + compactWeylShift (p + q) (w.perm (Fin.natAdd p j))) θ₂)

/-- Stable discrete-series Weyl numerator summed over $w \in \Pi(d; p, q)$. -/
@[expose]
def stableDiscreteSeriesNumerator {p q : ℕ} (d : TauCeti.DominantWeight (p + q))
    (θ₁ : Fin p → ℝ) (θ₂ : Fin q → ℝ) : ℂ :=
  ∑ w : DiscreteSeriesPacket p q, discreteSeriesMemberNumerator d w θ₁ θ₂

/-- Signed $K_\infty$-character transfer term for $w \in \Pi(d; p, q)$. -/
@[expose]
def discreteSeriesMemberTransfer {p q : ℕ} (d : TauCeti.DominantWeight (p + q))
    (w : DiscreteSeriesPacket p q) (θ₁ : Fin p → ℝ) (θ₂ : Fin q → ℝ) : ℂ :=
  discreteSeriesSign p q w •
    (compactWeylCharacter (endoscopicWeightLeft d w.perm w.isShuffle) θ₁ *
      compactWeylCharacter (endoscopicWeightRight d w.perm w.isShuffle) θ₂)

/-- Stable discrete-series $K_\infty$-character transfer summed over $\Pi(d; p, q)$. -/
@[expose]
def stableDiscreteSeriesTransfer {p q : ℕ} (d : TauCeti.DominantWeight (p + q))
    (θ₁ : Fin p → ℝ) (θ₂ : Fin q → ℝ) : ℂ :=
  ∑ w : DiscreteSeriesPacket p q, discreteSeriesMemberTransfer d w θ₁ θ₂

/-- Harish-Chandra elliptic regular torus character of $w \in \Pi(d; p, q)$. -/
@[expose]
def discreteSeriesEllipticChar {p q : ℕ} (d : TauCeti.DominantWeight (p + q))
    (w : DiscreteSeriesPacket p q) (θ₁ : Fin p → ℝ) (θ₂ : Fin q → ℝ) : ℂ :=
  discreteSeriesMemberNumerator d w θ₁ θ₂ /
    compactWeylNumerator (compactWeylShift (p + q)) (Fin.append θ₁ θ₂)

/-- Stable discrete-series elliptic regular character summed over $\Pi(d; p, q)$. -/
@[expose]
def stableDiscreteSeriesEllipticChar {p q : ℕ} (d : TauCeti.DominantWeight (p + q))
    (θ₁ : Fin p → ℝ) (θ₂ : Fin q → ℝ) : ℂ :=
  ∑ w : DiscreteSeriesPacket p q, discreteSeriesEllipticChar d w θ₁ θ₂

@[fun_prop]
theorem continuous_discreteSeriesMemberTransfer {p q : ℕ}
    (d : TauCeti.DominantWeight (p + q)) (w : DiscreteSeriesPacket p q) :
    Continuous (Function.uncurry (discreteSeriesMemberTransfer d w)) := by
  have h : Function.uncurry (discreteSeriesMemberTransfer d w) =
      fun x : (Fin p → ℝ) × (Fin q → ℝ) ↦ ((discreteSeriesSign p q w : ℤ) : ℂ) *
        (compactWeylCharacter (endoscopicWeightLeft d w.perm w.isShuffle) x.1 *
          compactWeylCharacter (endoscopicWeightRight d w.perm w.isShuffle) x.2) :=
    funext fun _ ↦ by simp [Function.uncurry, discreteSeriesMemberTransfer, Units.smul_def]
  rw [h]; fun_prop

@[fun_prop]
theorem continuous_stableDiscreteSeriesTransfer {p q : ℕ}
    (d : TauCeti.DominantWeight (p + q)) :
    Continuous (Function.uncurry (stableDiscreteSeriesTransfer d)) :=
  continuous_finset_sum_dst Finset.univ fun w _ ↦ continuous_discreteSeriesMemberTransfer d w

private lemma sum_discreteSeriesPacket_eq_shufflePermFinset {p q : ℕ} {A : Type*}
    [AddCommMonoid A] (f : Equiv.Perm (Fin (p + q)) → A) :
    (∑ w : DiscreteSeriesPacket p q, f w.perm) = ∑ w ∈ shufflePermFinset p q, f w :=
  Finset.sum_bij (fun w _ ↦ w.perm) (fun w _ ↦ (mem_shufflePermFinset w.perm).mpr w.isShuffle)
    (fun _ _ _ _ h ↦ DiscreteSeriesPacket.ext h)
    (fun w hw ↦ ⟨⟨w, (mem_shufflePermFinset w).mp hw⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

theorem discreteSeriesMemberTransfer_mul_compactDenom {p q : ℕ}
    (d : TauCeti.DominantWeight (p + q)) (w : DiscreteSeriesPacket p q)
    (θ₁ : Fin p → ℝ) (θ₂ : Fin q → ℝ) :
    compactWeylNumerator (compactWeylShift p) θ₁ * compactWeylNumerator (compactWeylShift q) θ₂ *
        discreteSeriesMemberTransfer d w θ₁ θ₂ =
      discreteSeriesMemberNumerator d w θ₁ θ₂ := by
  unfold discreteSeriesMemberTransfer discreteSeriesMemberNumerator
  rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
  have hL := compactWeylCharacter_mul_denom (endoscopicWeightLeft d w.perm w.isShuffle) θ₁
  have hR := compactWeylCharacter_mul_denom (endoscopicWeightRight d w.perm w.isShuffle) θ₂
  simp_rw [endoscopicWeightLeft_apply_dst, sub_add_cancel] at hL
  simp_rw [endoscopicWeightRight_apply_dst, sub_add_cancel] at hR
  linear_combination ((discreteSeriesSign p q w : ℤ) : ℂ) *
    (compactWeylCharacter (endoscopicWeightRight d w.perm w.isShuffle) θ₂ *
      compactWeylNumerator (compactWeylShift q) θ₂) * hL +
    ((discreteSeriesSign p q w : ℤ) : ℂ) *
    compactWeylNumerator (fun i : Fin p ↦
      d.1 (w.perm (Fin.castAdd q i)) + compactWeylShift (p + q) (w.perm (Fin.castAdd q i))) θ₁ * hR

/-- **Stable Discrete-Series Numerator and Weyl-Denominator Relations**. -/
theorem stableDiscreteSeriesNumerator_eq_compactWeylNumerator {p q : ℕ}
    (d : TauCeti.DominantWeight (p + q)) (θ₁ : Fin p → ℝ) (θ₂ : Fin q → ℝ) :
    stableDiscreteSeriesNumerator d θ₁ θ₂ =
      (-1 : ℤˣ) ^ (p * q) •
        compactWeylNumerator (fun k ↦ d.1 k + compactWeylShift (p + q) k) (Fin.append θ₁ θ₂) := by
  rw [← endoscopicNumeratorTransfer_eq_compactWeylNumerator]
  unfold stableDiscreteSeriesNumerator discreteSeriesMemberNumerator discreteSeriesSign
  change _ = (-1 : ℤˣ) ^ (p * q) • ∑ w ∈ shufflePermFinset p q, _
  rw [Finset.smul_sum, ← sum_discreteSeriesPacket_eq_shufflePermFinset]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_smul _ _ _

theorem stableDiscreteSeriesTransfer_mul_denom {p q : ℕ}
    (d : TauCeti.DominantWeight (p + q)) (θ₁ : Fin p → ℝ) (θ₂ : Fin q → ℝ) :
    compactWeylNumerator (compactWeylShift p) θ₁ * compactWeylNumerator (compactWeylShift q) θ₂ *
        stableDiscreteSeriesTransfer d θ₁ θ₂ =
      (-1 : ℤˣ) ^ (p * q) •
        (compactWeylNumerator (compactWeylShift (p + q)) (Fin.append θ₁ θ₂) *
          compactWeylCharacter d (Fin.append θ₁ θ₂)) := by
  unfold stableDiscreteSeriesTransfer; rw [Finset.mul_sum]
  simp_rw [discreteSeriesMemberTransfer_mul_compactDenom]
  rw [show ∑ w, discreteSeriesMemberNumerator d w θ₁ θ₂ = stableDiscreteSeriesNumerator d θ₁ θ₂ from
      rfl, stableDiscreteSeriesNumerator_eq_compactWeylNumerator,
    ← compactWeylCharacter_mul_denom d (Fin.append θ₁ θ₂), mul_comm (compactWeylCharacter d _)]

/-- **Bridge to `EndoscopicCharacterLift.endoscopicCharacterTransfer`** and everywhere-valid
cross-Vandermonde transfer identities (Euler–Poincaré and Kottwitz sign forms). -/
theorem stableDiscreteSeriesTransfer_eq_endoscopicCharacterTransfer {p q : ℕ}
    (d : TauCeti.DominantWeight (p + q)) (θ₁ : Fin p → ℝ) (θ₂ : Fin q → ℝ) :
    stableDiscreteSeriesTransfer d θ₁ θ₂ =
        (-1 : ℤˣ) ^ (p * q) • endoscopicCharacterTransfer d θ₁ θ₂ ∧
      stableDiscreteSeriesTransfer d θ₁ θ₂ =
        (-1 : ℤˣ) ^ (p * q) •
          (endoscopicCrossVandermonde θ₁ θ₂ * compactWeylCharacter d (Fin.append θ₁ θ₂)) ∧
      kottwitzRescale (kottwitzSignArch p q) (stableDiscreteSeriesTransfer d θ₁ θ₂) =
        kottwitzRescale (kottwitzSignDefinite (p + q))
          (endoscopicCrossVandermonde θ₁ θ₂ * compactWeylCharacter d (Fin.append θ₁ θ₂)) := by
  have hg : Continuous (Function.uncurry fun (φ₁ : Fin p → ℝ) (φ₂ : Fin q → ℝ) ↦
      (-1 : ℤˣ) ^ (p * q) • endoscopicCharacterTransfer d φ₁ φ₂) := by
    rw [show (Function.uncurry fun (φ₁ : Fin p → ℝ) (φ₂ : Fin q → ℝ) ↦ (-1 : ℤˣ) ^ (p * q) •
        endoscopicCharacterTransfer d φ₁ φ₂) = fun x ↦ (((-1 : ℤˣ) ^ (p * q) : ℤ) : ℂ) *
        Function.uncurry (endoscopicCharacterTransfer d) x from funext fun _ ↦ by
      simp [Function.uncurry, Units.smul_def]]
    exact continuous_const.mul (continuous_endoscopicCharacterTransfer d)
  have h0 : stableDiscreteSeriesTransfer d θ₁ θ₂ =
      (-1 : ℤˣ) ^ (p * q) • endoscopicCharacterTransfer d θ₁ θ₂ :=
    eq_of_continuous_eq_on_weylReg_prod_dst (continuous_stableDiscreteSeriesTransfer d) hg
      (fun φ₁ φ₂ h1 h2 ↦ mul_left_cancel₀ (mul_ne_zero h1 h2) <| by
        rw [stableDiscreteSeriesTransfer_mul_denom, Units.smul_def, Units.smul_def, zsmul_eq_mul,
          zsmul_eq_mul, ← endoscopicCharacterTransfer_mul_denom]; ring) θ₁ θ₂
  have h1 := h0.trans (congrArg _ (endoscopicCharacterTransfer_eq_crossVandermonde_mul d θ₁ θ₂))
  exact ⟨h0, h1, by rw [h1, ← kottwitzRescale_eq_smul_dst, kottwitzRescale_mul, mul_comm,
    ← (kottwitzSignArch_innerForm_relations (rfl : p + q = p + q)).2.1]⟩

/-- **Shelstad–Labesse Inner-Form Character Transfer Theorem** (Harish-Chandra 1966; Shelstad
1979, Thm. 4.1; Kottwitz 1983; Labesse 2011, §1.5 & §5.1). -/
theorem shelstad_labesse_discreteSeries_innerForm_transfer {p q : ℕ}
    (d : TauCeti.DominantWeight (p + q)) {θ₁ : Fin p → ℝ} {θ₂ : Fin q → ℝ}
    (hreg : compactWeylNumerator (compactWeylShift (p + q)) (Fin.append θ₁ θ₂) ≠ 0) :
    stableDiscreteSeriesEllipticChar d θ₁ θ₂ =
        (-1 : ℤˣ) ^ (p * q) • compactWeylCharacter d (Fin.append θ₁ θ₂) ∧
      kottwitzRescale (kottwitzSignArch p q) (stableDiscreteSeriesEllipticChar d θ₁ θ₂) =
        kottwitzRescale (kottwitzSignDefinite (p + q))
          (compactWeylCharacter d (Fin.append θ₁ θ₂)) := by
  have h1 : stableDiscreteSeriesEllipticChar d θ₁ θ₂ =
      (-1 : ℤˣ) ^ (p * q) • compactWeylCharacter d (Fin.append θ₁ θ₂) := by
    unfold stableDiscreteSeriesEllipticChar discreteSeriesEllipticChar; rw [← Finset.sum_div]
    rw [show ∑ w, discreteSeriesMemberNumerator d w θ₁ θ₂ = stableDiscreteSeriesNumerator d θ₁ θ₂
        from rfl, stableDiscreteSeriesNumerator_eq_compactWeylNumerator,
      ← compactWeylCharacter_mul_denom d (Fin.append θ₁ θ₂), Units.smul_def, Units.smul_def,
      zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc, mul_div_cancel_right₀ _ hreg]
  exact ⟨h1, by rw [h1, ← kottwitzRescale_eq_smul_dst, kottwitzRescale_mul, mul_comm,
    ← (kottwitzSignArch_innerForm_relations (rfl : p + q = p + q)).2.1]⟩

/-- **General Shelstad Inner-Form Character Comparison** between equal-rank $\mathrm{U}(p_1, q_1)$
and $\mathrm{U}(p_2, q_2)$. -/
theorem shelstad_innerForm_character_comparison {p₁ q₁ p₂ q₂ : ℕ} (h : p₁ + q₁ = p₂ + q₂)
    (d₁ : TauCeti.DominantWeight (p₁ + q₁)) (d₂ : TauCeti.DominantWeight (p₂ + q₂))
    (hd : ∀ k : Fin (p₁ + q₁), d₁.1 k = d₂.1 (finCongr h k))
    {θ₁ : Fin p₁ → ℝ} {φ₁ : Fin q₁ → ℝ} {θ₂ : Fin p₂ → ℝ} {φ₂ : Fin q₂ → ℝ}
    (hθ : ∀ k : Fin (p₁ + q₁), Fin.append θ₁ φ₁ k = Fin.append θ₂ φ₂ (finCongr h k))
    (hreg₁ : compactWeylNumerator (compactWeylShift (p₁ + q₁)) (Fin.append θ₁ φ₁) ≠ 0) :
    kottwitzRescale (kottwitzSignArch p₁ q₁) (stableDiscreteSeriesEllipticChar d₁ θ₁ φ₁) =
      kottwitzRescale (kottwitzSignArch p₂ q₂) (stableDiscreteSeriesEllipticChar d₂ θ₂ φ₂) := by
  obtain ⟨hnum, hchar⟩ := compactWeyl_finCongr_dst h d₁ d₂ hd _ _ hθ
  rw [(shelstad_labesse_discreteSeries_innerForm_transfer d₁ hreg₁).2,
    (shelstad_labesse_discreteSeries_innerForm_transfer d₂ (hnum ▸ hreg₁)).2,
    hchar, congrArg kottwitzSignDefinite h]

/-- **Individual Discrete-Series $L^2(K_\infty)$-Orthonormality** and stable packet norm. -/
theorem integral_discreteSeriesMemberTransfer_orthonormal {p q : ℕ}
    (d₁ d₂ : TauCeti.DominantWeight (p + q)) (w₁ w₂ : DiscreteSeriesPacket p q) :
    ∫ θ₁ in Set.Icc (0 : Fin p → ℝ) (fun _ ↦ 2 * Real.pi),
      ∫ θ₂ in Set.Icc (0 : Fin q → ℝ) (fun _ ↦ 2 * Real.pi),
        (compactWeylMeasureWeight p θ₁ : ℂ) * (compactWeylMeasureWeight q θ₂ : ℂ) *
          (discreteSeriesMemberTransfer d₁ w₁ θ₁ θ₂ *
            star (discreteSeriesMemberTransfer d₂ w₂ θ₁ θ₂)) =
    if d₁ = d₂ ∧ w₁ = w₂ then 1 else 0 := by
  let L₁ := endoscopicWeightLeft d₁ w₁.perm w₁.isShuffle
  let L₂ := endoscopicWeightLeft d₂ w₂.perm w₂.isShuffle
  let R₁ := endoscopicWeightRight d₁ w₁.perm w₁.isShuffle
  let R₂ := endoscopicWeightRight d₂ w₂.perm w₂.isShuffle
  simp_rw [show ∀ θ₁ θ₂, (compactWeylMeasureWeight p θ₁ : ℂ) * (compactWeylMeasureWeight q θ₂ : ℂ) *
      (discreteSeriesMemberTransfer d₁ w₁ θ₁ θ₂ * star (discreteSeriesMemberTransfer d₂ w₂ θ₁ θ₂)) =
    ((((discreteSeriesSign p q w₁ : ℤ) : ℂ) * ((discreteSeriesSign p q w₂ : ℤ) : ℂ)) *
      ((compactWeylMeasureWeight p θ₁ : ℂ) * (compactWeylCharacter L₁ θ₁ *
        star (compactWeylCharacter L₂ θ₁)))) * ((compactWeylMeasureWeight q θ₂ : ℂ) *
      (compactWeylCharacter R₁ θ₂ * star (compactWeylCharacter R₂ θ₂))) from fun _ _ ↦ by
      unfold discreteSeriesMemberTransfer; dsimp only [L₁, L₂, R₁, R₂]
      rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, star_mul', star_mul',
        star_intCast]; ring,
    MeasureTheory.integral_const_mul, integral_compactWeylCharacter_orthonormal,
    MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul,
    integral_compactWeylCharacter_orthonormal]
  by_cases hdw : d₁ = d₂ ∧ w₁ = w₂
  · rcases hdw with ⟨rfl, rfl⟩
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left ⟨rfl, rfl⟩, mul_one, mul_one]
    exact units_int_complex_sq_dst _
  · rw [ite_eq_right hdw]; by_cases hL : L₁ = L₂
    · by_cases hR : R₁ = R₂
      · obtain ⟨hd, hw⟩ := endoscopicWeight_injective_pair w₁.isShuffle w₂.isShuffle hL hR
        exact absurd ⟨hd, DiscreteSeriesPacket.ext hw⟩ hdw
      · simp [hR]
    · simp [hL]

theorem integral_stableDiscreteSeriesTransfer_orthogonality {p q : ℕ}
    (d₁ d₂ : TauCeti.DominantWeight (p + q)) :
    ∫ θ₁ in Set.Icc (0 : Fin p → ℝ) (fun _ ↦ 2 * Real.pi),
      ∫ θ₂ in Set.Icc (0 : Fin q → ℝ) (fun _ ↦ 2 * Real.pi),
        (compactWeylMeasureWeight p θ₁ : ℂ) * (compactWeylMeasureWeight q θ₂ : ℂ) *
          (stableDiscreteSeriesTransfer d₁ θ₁ θ₂ *
            star (stableDiscreteSeriesTransfer d₂ θ₁ θ₂)) =
    if d₁ = d₂ then ((p + q).choose p : ℂ) else 0 := by
  simp_rw [show ∀ θ₁ θ₂, stableDiscreteSeriesTransfer d₁ θ₁ θ₂ *
      star (stableDiscreteSeriesTransfer d₂ θ₁ θ₂) =
      endoscopicCharacterTransfer d₁ θ₁ θ₂ * star (endoscopicCharacterTransfer d₂ θ₁ θ₂) from
    fun _ _ ↦ by
      rw [(stableDiscreteSeriesTransfer_eq_endoscopicCharacterTransfer d₁ _ _).1,
        (stableDiscreteSeriesTransfer_eq_endoscopicCharacterTransfer d₂ _ _).1, Units.smul_def,
        Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, star_mul', star_intCast]
      linear_combination (endoscopicCharacterTransfer d₁ _ _ *
        star (endoscopicCharacterTransfer d₂ _ _)) *
          units_int_complex_sq_dst ((-1 : ℤˣ) ^ (p * q))]
  exact integral_endoscopicCharacterTransfer_orthogonality d₁ d₂

end ShelstadInnerFormTransfer

/-! ### 3. Clozel–Delorme / Labesse Pseudocoefficient Spectral Evaluation and Trace Formula -/

section PseudocoefficientAndLefschetzTrace

/-- **Clozel–Delorme / Labesse Euler–Poincaré Pseudocoefficient Trace** on $\mathrm{U}(p, q)$
(Clozel–Delorme 1990; Labesse 1999, §3.3; Labesse 2011, §1.5 & §5.1). -/
def pseudocoeffTrace {p q : ℕ} (d₀ d : TauCeti.DominantWeight (p + q))
    (w : DiscreteSeriesPacket p q) : ℂ :=
  ∫ θ₁ in Set.Icc (0 : Fin p → ℝ) (fun _ ↦ 2 * Real.pi),
    ∫ θ₂ in Set.Icc (0 : Fin q → ℝ) (fun _ ↦ 2 * Real.pi),
      (compactWeylMeasureWeight p θ₁ : ℂ) * (compactWeylMeasureWeight q θ₂ : ℂ) *
        (star (endoscopicCharacterTransfer d₀ θ₁ θ₂) * discreteSeriesMemberTransfer d w θ₁ θ₂)

/-- Normalized average of `pseudocoeffTrace` across $\Pi(d; p, q)$. -/
def stablePseudocoeffTrace {p q : ℕ} (d₀ d : TauCeti.DominantWeight (p + q)) : ℂ :=
  ((Fintype.card (DiscreteSeriesPacket p q) : ℂ))⁻¹ *
    ∑ w : DiscreteSeriesPacket p q, pseudocoeffTrace d₀ d w

/-- Definite $\mathrm{U}(n)$ Euler–Poincaré pseudocoefficient trace against $\chi_d$. -/
def definitePseudocoeffTrace {n : ℕ} (d₀ d : TauCeti.DominantWeight n) : ℂ :=
  ∫ θ in Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi),
    (compactWeylMeasureWeight n θ : ℂ) *
      (eulerPoincareTorusPseudocoeff d₀ θ * compactWeylCharacter d θ)

/-- Twisted $\mathrm{GL}_n(\mathbb{C})$ base-change Lefschetz trace against $\chi_d$. -/
def twistedGLLefschetzTrace {n : ℕ} (d₀ d : TauCeti.DominantWeight n) : ℂ :=
  ∫ θ in Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi),
    (compactWeylMeasureWeight n θ : ℂ) *
      (compactWeylCharacter d₀.dual θ * compactWeylCharacter d θ)

/-- **Clozel–Delorme / Labesse Pseudocoefficient Orthogonality Theorem** (Clozel–Delorme 1990;
Labesse 2011, §1.5): `pseudocoeffTrace d₀ d w = if d = d₀ then (-1)^(p * q) else 0`. -/
theorem pseudocoeffTrace_eq_ite {p q : ℕ} (d₀ d : TauCeti.DominantWeight (p + q))
    (w : DiscreteSeriesPacket p q) :
    pseudocoeffTrace d₀ d w = if d = d₀ then (-1 : ℂ) ^ (p * q) else 0 := by
  let s : ℂ := ((((-1 : ℤˣ) ^ (p * q) : ℤˣ) : ℤ) : ℂ)
  let F (w' : DiscreteSeriesPacket p q) (θ₁ : Fin p → ℝ) (θ₂ : Fin q → ℝ) : ℂ :=
    (compactWeylMeasureWeight p θ₁ : ℂ) * (compactWeylMeasureWeight q θ₂ : ℂ) *
      (discreteSeriesMemberTransfer d w θ₁ θ₂ * star (discreteSeriesMemberTransfer d₀ w' θ₁ θ₂))
  have hF_fac : ∀ w' θ₁ θ₂, F w' θ₁ θ₂ =
      ((((discreteSeriesSign p q w : ℤ) : ℂ) * ((discreteSeriesSign p q w' : ℤ) : ℂ)) *
        ((compactWeylMeasureWeight p θ₁ : ℂ) *
          (compactWeylCharacter (endoscopicWeightLeft d w.perm w.isShuffle) θ₁ *
            star (compactWeylCharacter (endoscopicWeightLeft d₀ w'.perm w'.isShuffle) θ₁)))) *
      ((compactWeylMeasureWeight q θ₂ : ℂ) *
        (compactWeylCharacter (endoscopicWeightRight d w.perm w.isShuffle) θ₂ *
          star (compactWeylCharacter (endoscopicWeightRight d₀ w'.perm w'.isShuffle) θ₂))) :=
    fun _ _ _ ↦ by
      dsimp only [F, discreteSeriesMemberTransfer]
      rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, star_mul', star_mul',
        star_intCast]; ring
  unfold pseudocoeffTrace
  simp_rw [show ∀ θ₁ θ₂, (compactWeylMeasureWeight p θ₁ : ℂ) * (compactWeylMeasureWeight q θ₂ : ℂ) *
      (star (endoscopicCharacterTransfer d₀ θ₁ θ₂) * discreteSeriesMemberTransfer d w θ₁ θ₂) =
      s * ∑ w' : DiscreteSeriesPacket p q, F w' θ₁ θ₂ from fun θ₁ θ₂ ↦ by
        rw [show endoscopicCharacterTransfer d₀ θ₁ θ₂ =
            (-1 : ℤˣ) ^ (p * q) • stableDiscreteSeriesTransfer d₀ θ₁ θ₂ from by
              rw [(stableDiscreteSeriesTransfer_eq_endoscopicCharacterTransfer d₀ θ₁ θ₂).1,
                ← mul_smul, units_int_sq_dst, one_smul],
          Units.smul_def, zsmul_eq_mul, star_mul', star_intCast]
        unfold stableDiscreteSeriesTransfer
        rw [star_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [s, F]; ring,
    MeasureTheory.integral_const_mul,
    show ∀ θ₁, (∫ θ₂ in Set.Icc (0 : Fin q → ℝ) (fun _ ↦ 2 * Real.pi),
        ∑ w' : DiscreteSeriesPacket p q, F w' θ₁ θ₂) =
      ∑ w' : DiscreteSeriesPacket p q,
        ∫ θ₂ in Set.Icc (0 : Fin q → ℝ) (fun _ ↦ 2 * Real.pi), F w' θ₁ θ₂ from fun θ₁ ↦
      integral_finset_sum_dst Finset.univ (f := fun w' θ₂ ↦ F w' θ₁ θ₂) fun _ _ ↦ by
        simp_rw [hF_fac]; exact (by fun_prop : Continuous _).integrableOn_Icc]
  rw [integral_finset_sum_dst Finset.univ
      (f := fun w' θ₁ ↦ ∫ θ₂ in Set.Icc (0 : Fin q → ℝ) (fun _ ↦ 2 * Real.pi), F w' θ₁ θ₂)
      fun _ _ ↦ by simp_rw [hF_fac, MeasureTheory.integral_const_mul]
                   exact (by fun_prop : Continuous _).integrableOn_Icc]
  simp_rw [show ∀ w', (∫ θ₁ in Set.Icc (0 : Fin p → ℝ) (fun _ ↦ 2 * Real.pi),
      ∫ θ₂ in Set.Icc (0 : Fin q → ℝ) (fun _ ↦ 2 * Real.pi), F w' θ₁ θ₂) =
      if d = d₀ ∧ w = w' then 1 else 0 from fun w' ↦
        integral_discreteSeriesMemberTransfer_orthonormal d d₀ w w']
  by_cases hd : d = d₀
  · subst hd
    rw [ite_eq_left rfl, Finset.sum_eq_single w (fun _ _ h ↦ ite_eq_right fun e ↦ h e.2.symm)
      (fun h ↦ False.elim (h (Finset.mem_univ w)))]; simp [s]
  · rw [ite_eq_right hd, Finset.sum_eq_zero (fun _ _ ↦ ite_eq_right fun h ↦ hd h.1), mul_zero]

/-- **Total Euler–Poincaré / Lefschetz Packet Sum and Normalized Stable Trace**. -/
theorem sum_pseudocoeffTrace_packet {p q : ℕ} (d₀ d : TauCeti.DominantWeight (p + q)) :
    (∑ w : DiscreteSeriesPacket p q, pseudocoeffTrace d₀ d w) =
      if d = d₀ then ((p + q).choose p : ℂ) * (-1 : ℂ) ^ (p * q) else 0 := by
  simp_rw [pseudocoeffTrace_eq_ite]; by_cases hd : d = d₀ <;> simp [hd, nsmul_eq_mul]

theorem stablePseudocoeffTrace_eq_ite {p q : ℕ} (d₀ d : TauCeti.DominantWeight (p + q)) :
    stablePseudocoeffTrace d₀ d = if d = d₀ then (-1 : ℂ) ^ (p * q) else 0 := by
  unfold stablePseudocoeffTrace; rw [sum_pseudocoeffTrace_packet, card_discreteSeriesPacket]
  have hpos : ((p + q).choose p : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right p q)).ne'
  by_cases hd : d = d₀
  · subst hd; rw [ite_eq_left rfl, ite_eq_left rfl, ← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
  · simp [hd]

theorem definitePseudocoeffTrace_eq_ite {n : ℕ} (d₀ d : TauCeti.DominantWeight n) :
    definitePseudocoeffTrace d₀ d = if d = d₀ then 1 else 0 := by
  have hcut := integral_eulerPoincare_isotypic_cutout ({d} : Finset (TauCeti.DominantWeight n))
    (fun _ ↦ (1 : ℂ)) d₀
  simp only [Finset.sum_singleton, one_mul, Finset.mem_singleton] at hcut
  rw [definitePseudocoeffTrace, hcut]; by_cases hd : d = d₀ <;> simp [hd, Ne.symm]

/-- **Stable Inner-Form Trace Comparison Identity** (Kottwitz 1990; Labesse 2011, §1.5 & §5.1). -/
theorem kottwitzRescale_stablePseudocoeffTrace_eq_definite {p q : ℕ}
    (d₀ d : TauCeti.DominantWeight (p + q)) :
    kottwitzRescale (kottwitzSignArch p q) (stablePseudocoeffTrace d₀ d) =
      kottwitzRescale (kottwitzSignDefinite (p + q)) (definitePseudocoeffTrace d₀ d) := by
  rw [stablePseudocoeffTrace_eq_ite, definitePseudocoeffTrace_eq_ite]
  by_cases hd : d = d₀
  · subst hd; rw [ite_eq_left rfl, ite_eq_left rfl,
      show (-1 : ℂ) ^ (p * q) = kottwitzRescale ((-1 : ℤˣ) ^ (p * q)) (1 : ℂ) from by
        rw [kottwitzRescale_eq_smul_dst, Units.smul_def, zsmul_eq_mul, mul_one]; simp,
      kottwitzRescale_mul, mul_comm,
      ← (kottwitzSignArch_innerForm_relations (rfl : p + q = p + q)).2.1]
  · simp [hd, kottwitzRescale_eq_smul_dst]

theorem kottwitzRescale_virtualChar_trace_comparison {p q : ℕ}
    (S : Finset (TauCeti.DominantWeight (p + q)))
    (m : TauCeti.DominantWeight (p + q) → ℂ) (d₀ : TauCeti.DominantWeight (p + q)) :
    kottwitzRescale (kottwitzSignArch p q) (∑ d ∈ S, m d * stablePseudocoeffTrace d₀ d) =
      kottwitzRescale (kottwitzSignDefinite (p + q))
        (∑ d ∈ S, m d * definitePseudocoeffTrace d₀ d) := by
  rw [kottwitzRescale_eq_smul_dst, kottwitzRescale_eq_smul_dst, Finset.smul_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [← mul_smul_comm, ← mul_smul_comm, ← kottwitzRescale_eq_smul_dst,
      ← kottwitzRescale_eq_smul_dst, kottwitzRescale_stablePseudocoeffTrace_eq_definite]

/-- **Twisted $\mathrm{GL}_n(\mathbb{C})$ Base-Change Lefschetz Trace Identity** (Clozel 1990;
Labesse 1999, §3.3; Labesse 2011, §1.5 & §5.1). -/
theorem twistedGLLefschetzTrace_eq_definite {n : ℕ} (d₀ d : TauCeti.DominantWeight n) :
    twistedGLLefschetzTrace d₀ d = (if d = d₀ then 1 else 0) ∧
      twistedGLLefschetzTrace d₀ d = definitePseudocoeffTrace d₀ d ∧
      twistedGLLefschetzTrace d₀.dual d.dual = twistedGLLefschetzTrace d₀ d := by
  have heval : ∀ a b : TauCeti.DominantWeight n,
      twistedGLLefschetzTrace a b = if b = a then 1 else 0 := fun a b ↦ by
    unfold twistedGLLefschetzTrace
    simp_rw [show ∀ θ, compactWeylCharacter a.dual θ * compactWeylCharacter b θ =
        compactWeylCharacter b θ * star (compactWeylCharacter a θ) from fun _ ↦ by
      rw [compactWeylCharacter_dual, mul_comm]]
    exact integral_compactWeylCharacter_orthonormal b a
  refine ⟨heval d₀ d, (heval d₀ d).trans (definitePseudocoeffTrace_eq_ite d₀ d).symm, ?_⟩
  rw [heval d₀.dual d.dual, heval d₀ d]
  have hiff : d.dual = d₀.dual ↔ d = d₀ :=
    ⟨fun h ↦ by simpa using congrArg TauCeti.DominantWeight.dual h, fun h ↦ h ▸ rfl⟩
  by_cases hd : d = d₀ <;> simp [hd, hiff]

/-- **Three-Way Archimedean Base-Change Lefschetz Identity**: unites $\mathrm{U}(p, q)$ stable
traces, definite $\mathrm{U}(p + q)$ traces, twisted $\mathrm{GL}_{p + q}(\mathbb{C})$ Lefschetz
traces, and Weyl dimension evaluation $\chi_d(0) = \dim V_d = \chi_{d^*}(0)$. -/
theorem twistedGL_innerForm_definite_three_way_trace {p q : ℕ}
    (S : Finset (TauCeti.DominantWeight (p + q))) (m : TauCeti.DominantWeight (p + q) → ℂ)
    (d₀ d : TauCeti.DominantWeight (p + q)) :
    kottwitzRescale (kottwitzSignArch p q) (stablePseudocoeffTrace d₀ d) =
        kottwitzRescale (kottwitzSignDefinite (p + q)) (twistedGLLefschetzTrace d₀ d) ∧
      compactWeylCharacter d 0 = (weylDimRat d : ℂ) ∧
      compactWeylCharacter d.dual 0 = (weylDimRat d : ℂ) ∧
      (∑ x ∈ S, m x * twistedGLLefschetzTrace d₀ x * compactWeylCharacter x 0) =
        if d₀ ∈ S then m d₀ * (weylDimRat d₀ : ℂ) else 0 := by
  refine ⟨(twistedGLLefschetzTrace_eq_definite d₀ d).2.1.symm ▸
      kottwitzRescale_stablePseudocoeffTrace_eq_definite d₀ d,
    compactWeylCharacter_zero_eq_weylDimRat d,
    by rw [compactWeylCharacter_zero_eq_weylDimRat, weylDimRat_dual], ?_⟩
  simp_rw [(twistedGLLefschetzTrace_eq_definite d₀ _).1, compactWeylCharacter_zero_eq_weylDimRat]
  by_cases hmem : d₀ ∈ S
  · rw [ite_eq_left hmem, Finset.sum_eq_single d₀ (fun _ _ h ↦ by simp [h])
      (fun h ↦ False.elim (h hmem))]; simp
  · rw [ite_eq_right hmem]
    exact Finset.sum_eq_zero fun x hx ↦ by simp [show x ≠ d₀ from fun h ↦ hmem (h ▸ hx)]

end PseudocoefficientAndLefschetzTrace

/-! ### 4. Endoscopic $\kappa$-Twisted Packet Sums and Shelstad Fourier Inversion -/

section KappaTwistedEndoscopicSums

/-- Canonical indicator bit-vector in $S_\phi = (\mathbb{Z} / 2\mathbb{Z})^{p + q}$ attached to
$w \in \Pi(d; p, q)$, marking $\{w(0), \dots, w(p - 1)\}$ via
$k \mapsto \mathbf{1}_{w^{-1}(k) < p}$ (Shelstad 1982; Kottwitz–Shelstad 1999; Labesse 2011,
§5.1). -/
@[expose]
def discreteSeriesBitVec {p q : ℕ} (w : DiscreteSeriesPacket p q) : Fin (p + q) → Bool :=
  fun k ↦ Nat.blt (w.perm⁻¹ k).1 p

private lemma discreteSeriesBitVec_true_iff {p q : ℕ} (w : DiscreteSeriesPacket p q)
    (k : Fin (p + q)) :
    discreteSeriesBitVec w k = true ↔ ∃ i : Fin p, w.perm (Fin.castAdd q i) = k := by
  unfold discreteSeriesBitVec; rw [Nat.blt_eq]
  refine ⟨fun h ↦ ⟨⟨(w.perm⁻¹ k).1, h⟩, ?_⟩, fun ⟨i, hi⟩ ↦ by
    rw [← hi, perm_inv_apply_dst]; exact i.2⟩
  rw [show Fin.castAdd q ⟨(w.perm⁻¹ k).1, h⟩ = w.perm⁻¹ k from Fin.ext rfl, perm_apply_inv_dst]

/-- Constant Hamming weight $p$ and full injectivity of `discreteSeriesBitVec`. -/
theorem discreteSeriesBitVec_card_true {p q : ℕ} (w : DiscreteSeriesPacket p q) :
    (Finset.univ.filter (fun k : Fin (p + q) ↦ discreteSeriesBitVec w k = true)).card = p := by
  rw [show Finset.univ.filter (fun k : Fin (p + q) ↦ discreteSeriesBitVec w k = true) =
        Finset.univ.image (fun i : Fin p ↦ w.perm (Fin.castAdd q i)) from by
      ext k; simp [discreteSeriesBitVec_true_iff],
    Finset.card_image_of_injective Finset.univ (f := fun i : Fin p ↦ w.perm (Fin.castAdd q i))
      (w.perm.injective.comp (Fin.castAdd_injective p q)), Finset.card_univ, Fintype.card_fin]

theorem discreteSeriesBitVec_injective (p q : ℕ) :
    Function.Injective (discreteSeriesBitVec (p := p) (q := q)) := fun w₁ w₂ h ↦ by
  let S : Finset (Fin (p + q)) := Finset.univ.filter (fun k ↦ discreteSeriesBitVec w₁ k = true)
  have hS : S.card = p := discreteSeriesBitVec_card_true w₁
  have hSc : Sᶜ.card = q := by rw [Finset.card_compl, Fintype.card_fin, hS]; omega
  have hmem : ∀ (w : DiscreteSeriesPacket p q) (i : Fin p), w.perm (Fin.castAdd q i) ∈
      Finset.univ.filter (fun k ↦ discreteSeriesBitVec w k = true) := fun w i ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (discreteSeriesBitVec_true_iff w _).mpr ⟨i, rfl⟩⟩
  have hnot : ∀ (w : DiscreteSeriesPacket p q) (j : Fin q), w.perm (Fin.natAdd p j) ∉
      Finset.univ.filter (fun k ↦ discreteSeriesBitVec w k = true) := fun w j hm ↦ by
    obtain ⟨i, hi⟩ := (discreteSeriesBitVec_true_iff w _).mp (Finset.mem_filter.mp hm).2
    exact castAdd_ne_natAdd_dst i j (w.perm.injective hi)
  have hL := (Finset.orderEmbOfFin_unique hS (hmem w₁) w₁.isShuffle.1).trans
    (Finset.orderEmbOfFin_unique hS (fun r ↦ by dsimp [S]; rw [h]; exact hmem w₂ r)
      w₂.isShuffle.1).symm
  have hR := (Finset.orderEmbOfFin_unique hSc (fun r ↦ Finset.mem_compl.mpr (hnot w₁ r))
      w₁.isShuffle.2).trans (Finset.orderEmbOfFin_unique hSc
        (fun r ↦ Finset.mem_compl.mpr (by dsimp [S]; rw [h]; exact hnot w₂ r)) w₂.isShuffle.2).symm
  exact DiscreteSeriesPacket.ext <| Equiv.ext fun k ↦ by
    obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
    · exact congrFun hL i
    · exact congrFun hR j

private lemma packetTwoGroupMul_apply_dst {r : ℕ} (s₁ s₂ : Fin r → Bool) (i : Fin r) :
    packetTwoGroupMul s₁ s₂ i = bne (s₁ i) (s₂ i) := rfl

private lemma packetTwoGroupSingle_apply_dst {r : ℕ} (i j : Fin r) :
    packetTwoGroupSingle i j = if j = i then true else false := rfl

private lemma packetSignChar_all_true_right_dst {r : ℕ} (ε : Fin r → Bool) :
    packetSignChar ε (fun _ ↦ true) =
      (-1 : ℂ) ^ (Finset.univ.filter (fun k ↦ ε k = true)).card := by
  change (∏ k : Fin r, if (ε k && true) = true then (-1 : ℂ) else 1) = _
  rw [show (∏ k : Fin r, if (ε k && true) = true then (-1 : ℂ) else 1) =
        ∏ _k ∈ Finset.univ.filter (fun k : Fin r ↦ ε k = true), (-1 : ℂ) from by
      rw [← Finset.prod_filter]; exact Finset.prod_congr (by ext k; simp) fun _ _ ↦ rfl,
    Finset.prod_const]

theorem packetSignChar_all_true_discreteSeriesBitVec {p q : ℕ} (w : DiscreteSeriesPacket p q) :
    packetSignChar (fun _ ↦ true) (discreteSeriesBitVec w) = (-1 : ℂ) ^ p := by
  rw [packetSignChar_comm, packetSignChar_all_true_right_dst, discreteSeriesBitVec_card_true]

/-- **$\kappa$-Twisted Discrete-Series $K_\infty$-Character Transfer Sum** over $\Pi(d; p, q)$. -/
@[expose]
def kappaTwistedTransfer {p q : ℕ} (d : TauCeti.DominantWeight (p + q))
    (κ : Fin (p + q) → Bool) (θ₁ : Fin p → ℝ) (θ₂ : Fin q → ℝ) : ℂ :=
  ∑ w : DiscreteSeriesPacket p q,
    packetSignChar κ (discreteSeriesBitVec w) * discreteSeriesMemberTransfer d w θ₁ θ₂

/-- $\kappa$-twisted sum of elliptic regular characters over $\Pi(d; p, q)$. -/
@[expose]
def kappaTwistedEllipticChar {p q : ℕ} (d : TauCeti.DominantWeight (p + q))
    (κ : Fin (p + q) → Bool) (θ₁ : Fin p → ℝ) (θ₂ : Fin q → ℝ) : ℂ :=
  ∑ w : DiscreteSeriesPacket p q,
    packetSignChar κ (discreteSeriesBitVec w) * discreteSeriesEllipticChar d w θ₁ θ₂

/-- $\kappa$-twisted packet multiplicity sum over $\Pi(d; p, q)$. -/
@[expose]
def kappaTwistedMultiplicitySum {p q : ℕ} (m : DiscreteSeriesPacket p q → ℂ)
    (κ : Fin (p + q) → Bool) : ℂ :=
  ∑ w : DiscreteSeriesPacket p q, packetSignChar κ (discreteSeriesBitVec w) * m w

/-- At trivial $\kappa = 1$, all three $\kappa$-twisted sums recover the stable packet sums. -/
theorem kappaTwisted_one {p q : ℕ} (d : TauCeti.DominantWeight (p + q))
    (m : DiscreteSeriesPacket p q → ℂ) (θ₁ : Fin p → ℝ) (θ₂ : Fin q → ℝ) :
    kappaTwistedTransfer d (packetTwoGroupOne (p + q)) θ₁ θ₂ =
        stableDiscreteSeriesTransfer d θ₁ θ₂ ∧
      kappaTwistedEllipticChar d (packetTwoGroupOne (p + q)) θ₁ θ₂ =
        stableDiscreteSeriesEllipticChar d θ₁ θ₂ ∧
      kappaTwistedMultiplicitySum m (packetTwoGroupOne (p + q)) =
        ∑ w : DiscreteSeriesPacket p q, m w :=
  ⟨by change ∑ w, packetSignChar (fun _ ↦ false) _ * _ = _; simp [stableDiscreteSeriesTransfer],
   by change ∑ w, packetSignChar (fun _ ↦ false) _ * _ = _; simp [stableDiscreteSeriesEllipticChar],
   by change ∑ w, packetSignChar (fun _ ↦ false) _ * _ = _; simp⟩

theorem kappaTwistedMultiplicitySum_flip_all {p q : ℕ} (m : DiscreteSeriesPacket p q → ℂ)
    (κ : Fin (p + q) → Bool) :
    kappaTwistedMultiplicitySum m (packetTwoGroupMul (fun _ ↦ true) κ) =
      (-1 : ℂ) ^ p * kappaTwistedMultiplicitySum m κ := by
  unfold kappaTwistedMultiplicitySum; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [packetSignChar_packetTwoGroupMul_left, packetSignChar_all_true_discreteSeriesBitVec]; ring

/-- **Exact Shelstad Fourier Inversion for Packet Multiplicities**. -/
theorem kappaTwistedMultiplicitySum_fourier_inversion {p q : ℕ}
    (m : DiscreteSeriesPacket p q → ℂ) (w₀ : DiscreteSeriesPacket p q) :
    ((2 : ℂ) ^ (p + q))⁻¹ *
        (∑ κ : Fin (p + q) → Bool,
          packetSignChar κ (discreteSeriesBitVec w₀) * kappaTwistedMultiplicitySum m κ) =
      m w₀ := by
  have hsum : (∑ κ : Fin (p + q) → Bool,
        packetSignChar κ (discreteSeriesBitVec w₀) * kappaTwistedMultiplicitySum m κ) =
      (2 : ℂ) ^ (p + q) * m w₀ := by
    unfold kappaTwistedMultiplicitySum; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, packetSignChar_orthogonality_left]
    rw [Finset.sum_eq_single w₀ (fun w _ h ↦ by simp [show discreteSeriesBitVec w₀ ≠
        discreteSeriesBitVec w from fun e ↦ h (discreteSeriesBitVec_injective p q e).symm])
      (fun h ↦ False.elim (h (Finset.mem_univ w₀)))]; simp
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero (p + q) (by norm_num : (2 : ℂ) ≠ 0)),
    one_mul]

/-- **Reduced Quotient $\overline{S}_\phi \cong (\mathbb{Z} / 2\mathbb{Z})^{p + q - 1}$ Fourier
Inversion** (Shelstad 1982; Labesse 2011, §5.1). -/
theorem kappaTwistedMultiplicitySum_reduced_fourier_inversion {p q n : ℕ}
    (h : p + q = n + 1) (m : DiscreteSeriesPacket p q → ℂ) (w₀ : DiscreteSeriesPacket p q) :
    ((2 : ℂ) ^ n)⁻¹ *
        (∑ κ : Fin n → Bool,
          let κ' : Fin (p + q) → Bool := (Fin.cons false κ) ∘ finCongr h
          packetSignChar κ' (discreteSeriesBitVec w₀) * kappaTwistedMultiplicitySum m κ') =
      m w₀ := by
  let fc : Fin (p + q) ≃ Fin (n + 1) := finCongr h
  let e : (Fin (p + q) → Bool) ≃ Bool × (Fin n → Bool) :=
    ⟨fun κ ↦ (κ (fc.symm 0), fun i ↦ κ (fc.symm i.succ)), fun p' ↦ (Fin.cons p'.1 p'.2) ∘ fc,
     fun κ ↦ funext fun k ↦ by
       obtain ⟨k', rfl⟩ := fc.symm.surjective k; exact Fin.cases (by simp) (fun _ ↦ by simp) k',
     fun ⟨_, _⟩ ↦ Prod.ext (by simp) (funext fun _ ↦ by simp)⟩
  let g : (Fin (p + q) → Bool) → ℂ := fun κ ↦
    packetSignChar κ (discreteSeriesBitVec w₀) * kappaTwistedMultiplicitySum m κ
  have hflip : ∀ κ, g (packetTwoGroupMul (fun _ ↦ true) κ) = g κ := fun κ ↦ by
    dsimp only [g]; rw [packetSignChar_packetTwoGroupMul_left,
      packetSignChar_all_true_discreteSeriesBitVec, kappaTwistedMultiplicitySum_flip_all]
    have hsq : (-1 : ℂ) ^ p * (-1 : ℂ) ^ p = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination (packetSignChar κ (discreteSeriesBitVec w₀) *
      kappaTwistedMultiplicitySum m κ) * hsq
  have hsum_full := kappaTwistedMultiplicitySum_fourier_inversion m w₀
  change ((2 : ℂ) ^ (p + q))⁻¹ * (∑ κ : Fin (p + q) → Bool, g κ) = m w₀ at hsum_full
  let notVec : (Fin n → Bool) ≃ (Fin n → Bool) :=
    ⟨fun f i ↦ !(f i), fun f i ↦ !(f i), fun _ ↦ funext fun _ ↦ Bool.not_not _,
     fun _ ↦ funext fun _ ↦ Bool.not_not _⟩
  have hsplit : (∑ κ : Fin (p + q) → Bool, g κ) =
      2 * ∑ κ : Fin n → Bool, g ((Fin.cons false κ) ∘ fc) := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_bool, add_comm, two_mul]
    congr 1; rw [← Equiv.sum_comp notVec]; refine Finset.sum_congr rfl fun κ _ ↦ ?_
    change g ((Fin.cons true (notVec κ)) ∘ fc) = _
    rw [show (Fin.cons true (notVec κ)) ∘ fc =
        packetTwoGroupMul (fun _ ↦ true) ((Fin.cons false κ) ∘ fc) from funext fun k ↦ by
      obtain ⟨k', rfl⟩ := fc.symm.surjective k
      rw [packetTwoGroupMul_apply_dst]
      refine Fin.cases (by simp) (fun i ↦ ?_) k'
      cases hb : κ i <;> simp [notVec, hb], hflip]
  rw [hsplit, congrArg (fun k ↦ ((2 : ℂ) ^ k)⁻¹) h, pow_succ, mul_inv] at hsum_full
  have h2 : (2 : ℂ)⁻¹ * 2 = 1 := inv_mul_cancel₀ (by norm_num)
  linear_combination hsum_full -
    ((2 : ℂ) ^ n)⁻¹ * (∑ κ : Fin n → Bool, g ((Fin.cons false κ) ∘ fc)) * h2

/-- **Exact Shelstad Character Inversion (Transfer and Elliptic Character Forms)**. -/
theorem kappaTwistedTransfer_fourier_inversion {p q : ℕ} (d : TauCeti.DominantWeight (p + q))
    (w₀ : DiscreteSeriesPacket p q) (θ₁ : Fin p → ℝ) (θ₂ : Fin q → ℝ) :
    ((2 : ℂ) ^ (p + q))⁻¹ * (∑ κ : Fin (p + q) → Bool,
        packetSignChar κ (discreteSeriesBitVec w₀) * kappaTwistedTransfer d κ θ₁ θ₂) =
        discreteSeriesMemberTransfer d w₀ θ₁ θ₂ ∧
      ((2 : ℂ) ^ (p + q))⁻¹ * (∑ κ : Fin (p + q) → Bool,
        packetSignChar κ (discreteSeriesBitVec w₀) * kappaTwistedEllipticChar d κ θ₁ θ₂) =
        discreteSeriesEllipticChar d w₀ θ₁ θ₂ :=
  ⟨kappaTwistedMultiplicitySum_fourier_inversion (fun w ↦ discreteSeriesMemberTransfer d w θ₁ θ₂)
      w₀,
   kappaTwistedMultiplicitySum_fourier_inversion (fun w ↦ discreteSeriesEllipticChar d w θ₁ θ₂) w₀⟩

/-- **Exact $\kappa$-Twisted Pseudocoefficient Lefschetz Evaluation**. -/
theorem kappaTwistedPseudocoeffTrace_eq {p q : ℕ} (d₀ d : TauCeti.DominantWeight (p + q))
    (κ : Fin (p + q) → Bool) :
    kappaTwistedMultiplicitySum (fun w ↦ pseudocoeffTrace d₀ d w) κ =
      if d = d₀ then (-1 : ℂ) ^ (p * q) *
        ∑ w : DiscreteSeriesPacket p q, packetSignChar κ (discreteSeriesBitVec w)
      else 0 := by
  unfold kappaTwistedMultiplicitySum; simp_rw [pseudocoeffTrace_eq_ite]
  by_cases hd : d = d₀
  · subst hd; simp only [↓reduceIte, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · simp [hd]

/-- **Balanced-Signature Odd-Weight Cancellation**: on $\mathrm{U}(p, p)$, for every $\kappa$ with
odd Hamming weight, $\sum_{w \in \Pi(d; p, p)} \langle \kappa, w \rangle = 0$. -/
theorem sum_packetSignChar_discreteSeries_balanced_odd_eq_zero {p : ℕ}
    {κ : Fin (p + p) → Bool} (hodd : Odd (Finset.univ.filter (fun k ↦ κ k = true)).card) :
    (∑ w : DiscreteSeriesPacket p p, packetSignChar κ (discreteSeriesBitVec w)) = 0 := by
  have hcomp : ∀ w : DiscreteSeriesPacket p p,
      discreteSeriesBitVec (discreteSeriesPacketSymmEquiv p p w) =
        packetTwoGroupMul (fun _ ↦ true) (discreteSeriesBitVec w) := fun w ↦ funext fun k ↦ by
    have hiff : discreteSeriesBitVec (discreteSeriesPacketSymmEquiv p p w) k = true ↔
        ¬ (discreteSeriesBitVec w k = true) := by
      rw [discreteSeriesBitVec_true_iff, discreteSeriesBitVec_true_iff]
      simp_rw [show ∀ j : Fin p, (discreteSeriesPacketSymmEquiv p p w).perm (Fin.castAdd p j) =
          w.perm (Fin.natAdd p j) from fun _ ↦ by
        change swapShufflePerm p p w.perm (Fin.castAdd p _) = _
        rw [(swapShufflePerm_apply_dst p p w.perm).1]; rfl]
      obtain ⟨r, rfl⟩ := w.perm.surjective k; obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective r
      · exact ⟨fun ⟨j, hj⟩ ↦ absurd (w.perm.injective hj) (castAdd_ne_natAdd_dst i j).symm,
          fun h ↦ False.elim (h ⟨i, rfl⟩)⟩
      · exact ⟨fun _ ⟨i, hi⟩ ↦ castAdd_ne_natAdd_dst i j (w.perm.injective hi), fun _ ↦ ⟨j, rfl⟩⟩
    rw [packetTwoGroupMul_apply_dst]
    cases h1 : discreteSeriesBitVec (discreteSeriesPacketSymmEquiv p p w) k <;>
      cases h2 : discreteSeriesBitVec w k <;> simp_all
  have hall : packetSignChar κ (fun _ ↦ true) = -1 := by
    rw [packetSignChar_all_true_right_dst, hodd.neg_one_pow]
  have hsum_eq := Equiv.sum_comp (discreteSeriesPacketSymmEquiv p p)
    (fun w ↦ packetSignChar κ (discreteSeriesBitVec w))
  have hneg : (∑ w : DiscreteSeriesPacket p p,
        packetSignChar κ (discreteSeriesBitVec (discreteSeriesPacketSymmEquiv p p w))) =
      -(∑ w : DiscreteSeriesPacket p p, packetSignChar κ (discreteSeriesBitVec w)) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun w _ ↦ by
      rw [hcomp w, packetSignChar_packetTwoGroupMul_right, hall]; ring
  exact (mul_eq_zero.mp (show (2 : ℂ) * _ = 0 by linear_combination hneg - hsum_eq)).resolve_left
    (by norm_num)

end KappaTwistedEndoscopicSums

/-! ### 5. Concrete Realizations and Hypothesis-Sharpness Counterexamples -/

section ConcreteRealizationsAndSharpness

private lemma compactWeylNumerator_one_dst (μ : Fin 1 → ℤ) (θ : Fin 1 → ℝ) :
    compactWeylNumerator μ θ = Complex.exp (Complex.I * (μ 0 : ℂ) * (θ 0 : ℂ)) := by
  rw [compactWeylNumerator_eq_det, Matrix.det_fin_one]; rfl

private lemma fin_two_lt_eq_dst {i j : Fin 2} (h : i < j) : i = 0 ∧ j = 1 :=
  ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

private lemma compactWeylNumerator_shift_two_zero_pi :
    compactWeylNumerator (compactWeylShift 2)
      (Fin.append (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ Real.pi)) = 2 := by
  rw [compactWeylNumerator_shift_two, show Fin.append (fun _ : Fin 1 ↦ (0 : ℝ))
      (fun _ : Fin 1 ↦ Real.pi) 0 = 0 from rfl, show Fin.append (fun _ : Fin 1 ↦ (0 : ℝ))
      (fun _ : Fin 1 ↦ Real.pi) 1 = Real.pi from rfl, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, show Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 from by
      rw [mul_comm, Complex.exp_pi_mul_I]]; norm_num

/-- **Concrete Realization #1 ($\mathrm{U}(1, 1) \leftrightarrow \mathrm{U}(2)$)**:
$|\Pi| = 2$, $e(\mathrm{U}(1, 1))\,e(\mathrm{U}(2, 0)) = -1$, Blattner weights $((1), (-1))$ and
$((-1), (1))$, Lefschetz sum $-2$, and explicit 2-term reduced Shelstad Fourier inversion. -/
theorem concrete_u11_discreteSeries_transfer (m : DiscreteSeriesPacket 1 1 → ℂ) :
    let w₀ : DiscreteSeriesPacket 1 1 := DiscreteSeriesPacket.one 1 1
    let w₁ : DiscreteSeriesPacket 1 1 := ⟨Equiv.swap 0 1,
      ⟨fun i j h ↦ absurd h (Subsingleton.elim i j ▸ lt_irrefl _),
       fun i j h ↦ absurd h (Subsingleton.elim i j ▸ lt_irrefl _)⟩⟩
    Fintype.card (DiscreteSeriesPacket 1 1) = 2 ∧
      kottwitzSignArch 1 1 = 1 ∧ kottwitzSignDefinite 2 = -1 ∧
      kottwitzSignArch 1 1 * kottwitzSignDefinite 2 = (-1 : ℤˣ) ^ (1 * 1) ∧
      (blattnerWeightPos (0 : TauCeti.DominantWeight 2) w₀).1 = ![1] ∧
      (blattnerWeightNeg (0 : TauCeti.DominantWeight 2) w₀).1 = ![-1] ∧
      (blattnerWeightPos (0 : TauCeti.DominantWeight 2) w₁).1 = ![-1] ∧
      (blattnerWeightNeg (0 : TauCeti.DominantWeight 2) w₁).1 = ![1] ∧
      (∑ w : DiscreteSeriesPacket 1 1, pseudocoeffTrace (0 : TauCeti.DominantWeight 2) 0 w) = -2 ∧
      kottwitzRescale (kottwitzSignArch 1 1)
          (stablePseudocoeffTrace (p := 1) (q := 1) (0 : TauCeti.DominantWeight 2) 0) =
        kottwitzRescale (kottwitzSignDefinite 2)
          (definitePseudocoeffTrace (0 : TauCeti.DominantWeight 2) 0) ∧
      m w₀ = (2 : ℂ)⁻¹ * (kappaTwistedMultiplicitySum m ![false, false] +
        kappaTwistedMultiplicitySum m ![false, true]) := by
  intro w₀ w₁
  have hinv := kappaTwistedMultiplicitySum_reduced_fourier_inversion (p := 1) (q := 1) (n := 1)
    rfl m w₀
  have hfin1 : (Finset.univ : Finset (Fin 1 → Bool)) = {![false], ![true]} := by
    ext f; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hf : f 0 <;> [left; right] <;> (funext i; fin_cases i; exact hf)
  rw [pow_one, hfin1, Finset.sum_pair (fun h ↦ by have := congrFun h 0; simp at this)] at hinv
  dsimp only at hinv
  rw [show (Fin.cons false (![false] : Fin 1 → Bool)) ∘ finCongr (rfl : 1 + 1 = 1 + 1) =
        ![false, false] from funext fun i ↦ by fin_cases i <;> rfl,
    show (Fin.cons false (![true] : Fin 1 → Bool)) ∘ finCongr (rfl : 1 + 1 = 1 + 1) =
        ![false, true] from funext fun i ↦ by fin_cases i <;> rfl,
    show discreteSeriesBitVec w₀ = ![true, false] from funext fun k ↦ by fin_cases k <;> rfl,
    show packetSignChar ![false, false] ![true, false] = 1 from by
      rw [show (![false, false] : Fin 2 → Bool) = fun _ ↦ false from
          funext fun i ↦ by fin_cases i <;> rfl, packetSignChar_false_left],
    show packetSignChar ![false, true] ![true, false] = 1 from by
      rw [show (![false, true] : Fin 2 → Bool) = packetTwoGroupSingle (1 : Fin 2) from
          funext fun i ↦ by fin_cases i <;> rfl, packetSignChar_single_left]; rfl,
    one_mul, one_mul] at hinv
  refine ⟨by rw [card_discreteSeriesPacket]; rfl, kottwitzSignArch_self 1, kottwitzSignDefinite_two,
    kottwitzSignArch_mul_kottwitzSignDefinite 1 1, funext fun i ↦ by fin_cases i; rfl,
    funext fun j ↦ by fin_cases j; rfl, funext fun i ↦ by fin_cases i; rfl,
    funext fun j ↦ by fin_cases j; rfl,
    by rw [sum_pseudocoeffTrace_packet, ite_eq_left rfl]; norm_num,
    kottwitzRescale_stablePseudocoeffTrace_eq_definite 0 0, hinv.symm⟩

/-- **Concrete Realization #2 ($\mathrm{U}(2, 1) \leftrightarrow \mathrm{U}(3)$, Picard / Rogawski)
**: $|\Pi| = 3$, $e = +1$, Blattner weights $((1, 1), (-2))$, $((1, -1), (0))$, $((-1, -1), (2))$,
and Lefschetz sum $+3$. -/
theorem concrete_u21_picard_discreteSeries_transfer :
    let w₀ : DiscreteSeriesPacket 2 1 := DiscreteSeriesPacket.one 2 1
    let w₁ : DiscreteSeriesPacket 2 1 := ⟨Equiv.swap 1 2,
      ⟨fun _ _ h ↦ by rcases fin_two_lt_eq_dst h with ⟨rfl, rfl⟩; decide,
       fun i j h ↦ absurd h (Subsingleton.elim i j ▸ lt_irrefl _)⟩⟩
    let w₂ : DiscreteSeriesPacket 2 1 := ⟨Equiv.swap 0 1 * Equiv.swap 1 2,
      ⟨fun _ _ h ↦ by rcases fin_two_lt_eq_dst h with ⟨rfl, rfl⟩; decide,
       fun i j h ↦ absurd h (Subsingleton.elim i j ▸ lt_irrefl _)⟩⟩
    Fintype.card (DiscreteSeriesPacket 2 1) = 3 ∧ kottwitzSignArch 2 1 = 1 ∧
      kottwitzSignDefinite 3 = 1 ∧
      kottwitzSignArch 2 1 * kottwitzSignDefinite 3 = (-1 : ℤˣ) ^ (2 * 1) ∧
      (blattnerWeightPos (0 : TauCeti.DominantWeight 3) w₀).1 = ![1, 1] ∧
      (blattnerWeightNeg (0 : TauCeti.DominantWeight 3) w₀).1 = ![-2] ∧
      (blattnerWeightPos (0 : TauCeti.DominantWeight 3) w₁).1 = ![1, -1] ∧
      (blattnerWeightNeg (0 : TauCeti.DominantWeight 3) w₁).1 = ![0] ∧
      (blattnerWeightPos (0 : TauCeti.DominantWeight 3) w₂).1 = ![-1, -1] ∧
      (blattnerWeightNeg (0 : TauCeti.DominantWeight 3) w₂).1 = ![2] ∧
      (∑ w : DiscreteSeriesPacket 2 1, pseudocoeffTrace (0 : TauCeti.DominantWeight 3) 0 w) = 3 ∧
      stablePseudocoeffTrace (p := 2) (q := 1) (0 : TauCeti.DominantWeight 3) 0 =
        definitePseudocoeffTrace (0 : TauCeti.DominantWeight 3) 0 := by
  intro w₀ w₁ w₂
  refine ⟨by rw [card_discreteSeriesPacket]; rfl, kottwitzSignArch_of_odd ⟨1, rfl⟩,
    kottwitzSignDefinite_three, kottwitzSignArch_mul_kottwitzSignDefinite 2 1,
    funext fun i ↦ by fin_cases i <;> rfl, funext fun j ↦ by fin_cases j; rfl,
    funext fun i ↦ by fin_cases i <;> rfl, funext fun j ↦ by fin_cases j; rfl,
    funext fun i ↦ by fin_cases i <;> rfl, funext fun j ↦ by fin_cases j; rfl,
    by rw [sum_pseudocoeffTrace_packet, ite_eq_left rfl]; norm_num,
    by rw [stablePseudocoeffTrace_eq_ite, definitePseudocoeffTrace_eq_ite]; norm_num⟩

/-- **Concrete Realization #3 ($\mathrm{U}(3, 1)$ and $\mathrm{U}(2, 2)$ vs $\mathrm{U}(4)$)**:
$|\Pi| = 4$ (sign $-1$, Lefschetz $-4$) and $|\Pi| = 6$ (sign $+1$, Lefschetz $+6$, vanishing
odd-weight twist). -/
theorem concrete_u31_and_u22_rank_four_discreteSeries :
    Fintype.card (DiscreteSeriesPacket 3 1) = 4 ∧ kottwitzSignArch 3 1 = -1 ∧
      kottwitzSignDefinite 4 = 1 ∧
      kottwitzSignArch 3 1 * kottwitzSignDefinite 4 = (-1 : ℤˣ) ^ (3 * 1) ∧
      (∑ w : DiscreteSeriesPacket 3 1, pseudocoeffTrace (0 : TauCeti.DominantWeight 4) 0 w) = -4 ∧
      Fintype.card (DiscreteSeriesPacket 2 2) = 6 ∧ kottwitzSignArch 2 2 = 1 ∧
      kottwitzSignArch 2 2 * kottwitzSignDefinite 4 = (-1 : ℤˣ) ^ (2 * 2) ∧
      (∑ w : DiscreteSeriesPacket 2 2, pseudocoeffTrace (0 : TauCeti.DominantWeight 4) 0 w) = 6 ∧
      (∑ w : DiscreteSeriesPacket 2 2,
        packetSignChar (packetTwoGroupSingle (0 : Fin 4)) (discreteSeriesBitVec w)) = 0 := by
  have hk31 : kottwitzSignArch 3 1 = -1 := by
    rw [(kottwitzSignArch_innerForm_relations (rfl : 3 + 1 = 3 + 1)).1,
      kottwitzSignDefinite_four, mul_one]; exact Units.ext (by norm_num)
  have hodd : Odd (Finset.univ.filter
      (fun k : Fin (2 + 2) ↦ packetTwoGroupSingle (0 : Fin 4) k = true)).card := by
    rw [show Finset.univ.filter (fun k : Fin (2 + 2) ↦ packetTwoGroupSingle (0 : Fin 4) k = true) =
      {0} from by ext k; simp [packetTwoGroupSingle_apply_dst], Finset.card_singleton]
    exact ⟨0, rfl⟩
  refine ⟨by rw [card_discreteSeriesPacket]; rfl, hk31, kottwitzSignDefinite_four,
    kottwitzSignArch_mul_kottwitzSignDefinite 3 1,
    by rw [sum_pseudocoeffTrace_packet, ite_eq_left rfl]; norm_num,
    by rw [card_discreteSeriesPacket]; rfl, kottwitzSignArch_self 2,
    kottwitzSignArch_mul_kottwitzSignDefinite 2 2,
    by rw [sum_pseudocoeffTrace_packet, ite_eq_left rfl]; norm_num [Nat.choose],
    sum_packetSignChar_discreteSeries_balanced_odd_eq_zero hodd⟩

/-- **Sharpness Counterexample #1 (Necessity of the Kottwitz Inner-Form Sign $(-1)^{p q}$)**:
omitting the Kottwitz sign breaks stable trace transfer on $\mathrm{U}(1, 1) \leftrightarrow
\mathrm{U}(2)$ and $\mathrm{U}(3, 1) \leftrightarrow \mathrm{U}(4)$ ($-1 \neq +1$) and elliptic
regular character matching. -/
theorem exists_unweighted_stableTrace_ne_definite :
    stablePseudocoeffTrace (p := 1) (q := 1) (0 : TauCeti.DominantWeight 2) 0 = -1 ∧
      definitePseudocoeffTrace (0 : TauCeti.DominantWeight 2) 0 = 1 ∧
      stablePseudocoeffTrace (p := 1) (q := 1) (0 : TauCeti.DominantWeight 2) 0 ≠
        definitePseudocoeffTrace (0 : TauCeti.DominantWeight 2) 0 ∧
      stablePseudocoeffTrace (p := 3) (q := 1) (0 : TauCeti.DominantWeight 4) 0 = -1 ∧
      definitePseudocoeffTrace (0 : TauCeti.DominantWeight 4) 0 = 1 ∧
      stablePseudocoeffTrace (p := 3) (q := 1) (0 : TauCeti.DominantWeight 4) 0 ≠
        definitePseudocoeffTrace (0 : TauCeti.DominantWeight 4) 0 ∧
      ∃ (θ₁ θ₂ : Fin 1 → ℝ), compactWeylNumerator (compactWeylShift 2) (Fin.append θ₁ θ₂) ≠ 0 ∧
        stableDiscreteSeriesEllipticChar (0 : TauCeti.DominantWeight 2) θ₁ θ₂ = -1 ∧
        compactWeylCharacter (0 : TauCeti.DominantWeight 2) (Fin.append θ₁ θ₂) = 1 ∧
        stableDiscreteSeriesEllipticChar (0 : TauCeti.DominantWeight 2) θ₁ θ₂ ≠
          compactWeylCharacter (0 : TauCeti.DominantWeight 2) (Fin.append θ₁ θ₂) := by
  let θ₁ : Fin 1 → ℝ := fun _ ↦ 0; let θ₂ : Fin 1 → ℝ := fun _ ↦ Real.pi
  have hreg : compactWeylNumerator (compactWeylShift (1 + 1)) (Fin.append θ₁ θ₂) ≠ 0 := by
    change compactWeylNumerator (compactWeylShift 2) _ ≠ 0
    rw [compactWeylNumerator_shift_two_zero_pi]; norm_num
  have hchi : compactWeylCharacter (0 : TauCeti.DominantWeight 2) (Fin.append θ₁ θ₂) = 1 :=
    compactWeylCharacter_zero 2 _
  have hst : stableDiscreteSeriesEllipticChar (0 : TauCeti.DominantWeight 2) θ₁ θ₂ = -1 := by
    rw [(shelstad_labesse_discreteSeries_innerForm_transfer (p := 1) (q := 1)
        (0 : TauCeti.DominantWeight (1 + 1)) hreg).1, hchi, Units.smul_def, zsmul_eq_mul, mul_one]
    norm_num
  refine ⟨by rw [stablePseudocoeffTrace_eq_ite]; norm_num,
    by rw [definitePseudocoeffTrace_eq_ite]; simp,
    by rw [stablePseudocoeffTrace_eq_ite, definitePseudocoeffTrace_eq_ite]; norm_num,
    by rw [stablePseudocoeffTrace_eq_ite]; norm_num, by rw [definitePseudocoeffTrace_eq_ite]; simp,
    by rw [stablePseudocoeffTrace_eq_ite, definitePseudocoeffTrace_eq_ite]; norm_num,
    θ₁, θ₂, hreg, hst, hchi, by rw [hst, hchi]; norm_num⟩

/-- **Sharpness Counterexample #2 (Necessity of the Shuffle Sign $\mathrm{sgn}(w)$)**: dropping
`Equiv.Perm.sign w.perm` on $\mathrm{U}(1, 1) \leftrightarrow \mathrm{U}(2)$ at $d = 0$, $(0, \pi)$
makes the unsigned sum vanish ($0 \neq -2$). -/
theorem exists_unsigned_shuffle_discreteSeries_transfer_fails :
    ∃ (θ₁ θ₂ : Fin 1 → ℝ),
      let S : ℂ := ∑ w : DiscreteSeriesPacket 1 1, (-1 : ℤˣ) ^ (1 * 1) •
        (compactWeylNumerator (fun i : Fin 1 ↦ compactWeylShift 2 (w.perm (Fin.castAdd 1 i))) θ₁ *
          compactWeylNumerator (fun j : Fin 1 ↦ compactWeylShift 2 (w.perm (Fin.natAdd 1 j))) θ₂)
      compactWeylNumerator (compactWeylShift 2) (Fin.append θ₁ θ₂) = 2 ∧ S = 0 ∧
        stableDiscreteSeriesNumerator (0 : TauCeti.DominantWeight 2) θ₁ θ₂ = -2 ∧
        S ≠ stableDiscreteSeriesNumerator (0 : TauCeti.DominantWeight 2) θ₁ θ₂ := by
  let θ₁ : Fin 1 → ℝ := fun _ ↦ 0; let θ₂ : Fin 1 → ℝ := fun _ ↦ Real.pi
  have hst : stableDiscreteSeriesNumerator (0 : TauCeti.DominantWeight 2) θ₁ θ₂ = -2 := by
    rw [stableDiscreteSeriesNumerator_eq_compactWeylNumerator,
      show (fun k : Fin 2 ↦ (0 : TauCeti.DominantWeight 2).1 k + compactWeylShift 2 k) =
        compactWeylShift 2 from funext fun _ ↦ by simp, compactWeylNumerator_shift_two_zero_pi,
      Units.smul_def, zsmul_eq_mul]; norm_num
  have huns : (∑ w : DiscreteSeriesPacket 1 1, (-1 : ℤˣ) ^ (1 * 1) •
      (compactWeylNumerator (fun i : Fin 1 ↦ compactWeylShift 2 (w.perm (Fin.castAdd 1 i))) θ₁ *
        compactWeylNumerator (fun j : Fin 1 ↦ compactWeylShift 2 (w.perm (Fin.natAdd 1 j))) θ₂)) =
      0 := by
    rw [sum_discreteSeriesPacket_eq_shufflePermFinset (fun w ↦ (-1 : ℤˣ) ^ (1 * 1) •
      (compactWeylNumerator (fun i : Fin 1 ↦ compactWeylShift 2 (w (Fin.castAdd 1 i))) θ₁ *
        compactWeylNumerator (fun j : Fin 1 ↦ compactWeylShift 2 (w (Fin.natAdd 1 j))) θ₂)),
      shufflePermFinset_one_one.1, Finset.sum_pair (fun h ↦ Fin.zero_ne_one
        (congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) h))]
    have hexp : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm, Complex.exp_pi_mul_I]
    simp only [compactWeylNumerator_one_dst, Units.smul_def, zsmul_eq_mul]
    simp [θ₁, θ₂, compactWeylShift_eq_dst, hexp]
  exact ⟨θ₁, θ₂, compactWeylNumerator_shift_two_zero_pi, huns, hst, by rw [huns, hst]; norm_num⟩

end ConcreteRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
