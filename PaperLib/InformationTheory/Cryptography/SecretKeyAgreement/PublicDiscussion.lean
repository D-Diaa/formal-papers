/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Cryptography.SecretKeyAgreement.Basic
public import PaperLib.InformationTheory.MutualInformation.ChainDpiFano

import PaperLib.Combinatorics.Additive.EntropicRuzsaDistance
import PaperLib.InformationTheory.Entropy.SourceCoding
import PaperLib.InformationTheory.KullbackLeibler.RelativeEntropyCoupling

/-!
# Public-Discussion Secret-Key Agreement: the Conditional Mutual-Information Upper Bound

Multi-round public-discussion secret-key agreement in the source model: Alice and Bob observe
`m` i.i.d. samples `(X_i, Y_i)` of a source law `P` on `X × Y × Z` (Eve observes `Z_i`), hold
independent private coins, and alternately broadcast messages over an authenticated public
channel. For every channel `W : Z → PMF U` producing a degraded copy `Ū` of Eve's observation,
the keys satisfy $I(K_A; K_B \mid Ū^m, M) \le m \cdot I(X; Y \mid Ū)$ (natural base), where
`M` is the final public transcript. Proved under standard Lean axioms.

## Main definitions

* `PublicDiscussionSKAProtocol`: deterministic-strategy, private-coin, `r`-round protocol with
  Alice speaking in even rounds and Bob in odd rounds.
* `PublicDiscussionSKAProtocol.transcript`: the public transcript after `t` rounds.
* `pushEveChannel`: the source law with Eve's component passed through `W`.
* `eveJoint`: joint law of the source block, the coins, and Eve's degraded block `Ū^m`.
* `pdLaw`, `pdErrorProb`, `pdEveRealView`, `pdEveIdealView`, `pdStrongSecrecyDist`: the plain
  protocol law, key-disagreement probability, and strong-secrecy distance.
* `OneWaySKAProtocol.toPublicDiscussion`: one-way protocols as one-round public discussion.

## Main results

* `publicDiscussion_cmi_le`: $I(K_A; K_B \mid Ū^m, M) \le m \cdot I(X; Y \mid Ū)$.
* `condEntropy_aliceKey_eveSource_le`: $H(K_A \mid Z^m, M) \le H(K_A \mid Ū^m, M)$.
* `cmi_views_transcriptAt_le`, `cmi_views_eq`: public discussion does not increase the
  conditional mutual information of the views, and its single-letterization.
* `OneWaySKAProtocol.pdErrorProb_toPublicDiscussion`,
  `OneWaySKAProtocol.pdStrongSecrecyDist_toPublicDiscussion_le`: the embedding preserves the
  error probability and does not increase the strong-secrecy distance.
* Generic tools: `discreteCondMutualInfo_eq_add_of_det`, `discreteCondMutualInfo_prod_pmf`,
  `discreteCondMutualInfo_pi_const`, `discreteCondMutualInfo_bind_kernel_eq_zero`.

## References

* U. M. Maurer, *Secret key agreement by public discussion from common information* (1993),
  *IEEE Transactions on Information Theory* 39, no. 3, 733–742, doi:10.1109/18.256484.
* R. Ahlswede and I. Csiszár, *Common randomness in information theory and cryptography. I.
  Secret sharing* (1993), *IEEE Transactions on Information Theory* 39, no. 4, 1121–1132,
  doi:10.1109/18.243431.
* U. M. Maurer and S. Wolf, *Unconditionally secure key agreement and the intrinsic conditional
  information* (1999), *IEEE Transactions on Information Theory* 45, no. 2, 499–514,
  doi:10.1109/18.748999.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open InformationTheory PaperLib.InformationTheory.MutualInfoChain

namespace PaperLib.InformationTheory.Cryptography.SecretKeyAgreement

/-! ### 1. Product and i.i.d. laws -/

section PMFLemmas

variable {α β γ δ : Type*}

private lemma pmf_pi_bind {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, Finite (α i)] (p : ∀ i, PMF (α i)) (f : ∀ i, α i → PMF (β i)) :
    (PMF.pi p).bind (fun x ↦ PMF.pi fun i ↦ f i (x i)) = PMF.pi fun i ↦ (p i).bind (f i) := by
  classical
  have := fun i ↦ Fintype.ofFinite (α i)
  ext y
  simp only [PMF.bind_apply, PMF.pi_apply, tsum_fintype]
  rw [Fintype.prod_sum]
  simp [Finset.prod_mul_distrib]

private lemma pmf_pi_pure {ι : Type*} [Fintype ι] {α : ι → Type*} (y : ∀ i, α i) :
    (PMF.pi fun i ↦ PMF.pure (y i)) = PMF.pure y := by
  classical
  ext z
  simp only [PMF.pi_apply, PMF.pure_apply]
  rw [Finset.prod_boole]
  simp [funext_iff]

private lemma pmf_pi_map {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, Finite (α i)] (p : ∀ i, PMF (α i)) (f : ∀ i, α i → β i) :
    (PMF.pi p).map (fun x i ↦ f i (x i)) = PMF.pi fun i ↦ (p i).map (f i) := by
  have h2 : ∀ i, (p i).map (f i) = (p i).bind fun a ↦ PMF.pure (f i a) :=
    fun i ↦ (PMF.bind_pure_comp _ _).symm
  simp only [h2, ← pmf_pi_bind, pmf_pi_pure]
  exact (PMF.bind_pure_comp _ _).symm

private lemma pmf_prod_eq_bind (p : PMF α) (q : PMF β) :
    p.prod q = p.bind fun a ↦ q.map (Prod.mk a) := by
  classical
  ext ⟨x, y⟩
  rw [PMF.prod_apply, PMF.bind_apply, tsum_eq_single x]
  · rw [PMF.map_apply, tsum_eq_single y]
    · simp
    · intro b hb; simp [Ne.symm hb]
  · intro a ha
    rw [PMF.map_apply]
    simp [Ne.symm ha]

private lemma pmf_pi_map_eval {ι : Type*} [Fintype ι] {γ : ι → Type*}
    (p : ∀ j, PMF (γ j)) (i : ι) : (PMF.pi p).map (fun y ↦ y i) = p i := by
  classical
  let eqv := (Equiv.piSplitAt i γ).symm
  ext a; rw [PMF.map_apply, ← eqv.tsum_eq, _root_.tsum_prod']
  have hprod : ∀ (b : γ i) (g : ∀ j : {j // j ≠ i}, γ j.1),
      PMF.pi p (eqv (b, g)) = p i b * PMF.pi (fun j : {j // j ≠ i} ↦ p j.1) g := fun b g ↦ by
    rw [PMF.pi_apply, PMF.pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      show eqv (b, g) i = b by simp [eqv]]; congr 1
    let esub : ↥(Finset.univ.erase i) ≃ {j : ι // j ≠ i} :=
      ⟨fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩,
       fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Finset.prod_coe_sort (Finset.univ.erase i), ← esub.symm.prod_comp]
    exact Finset.prod_congr rfl fun j _ ↦ by
      simpa [esub] using congrArg (p j.1) (show eqv (b, g) j.1 = g j by simp [eqv, j.2])
  have hrow : ∀ b : γ i, (∑' g : ∀ j : {j // j ≠ i}, γ j.1,
      if a = eqv (b, g) i then PMF.pi p (eqv (b, g)) else 0) = if a = b then p i b else 0 :=
        fun b ↦ by
    simp_rw [show ∀ g, eqv (b, g) i = b from fun g ↦ by simp [eqv], hprod b]
    by_cases hab : a = b <;>
      [simp only [hab, ↓reduceIte, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]; simp [hab]]
  simp_rw [hrow]; rw [tsum_eq_single a] <;> [simp; (intro b hb; simp [hb.symm])]

private lemma pmf_bind_prod [Finite α] [Finite β] [Finite γ]
    (p : PMF α) (k : α → PMF γ) (q : PMF β) :
    (p.bind k).prod q = (p.prod q).bind fun ω ↦ (k ω.1).map fun x ↦ (x, ω.2) := by
  classical
  have := Fintype.ofFinite α; have := Fintype.ofFinite β; have := Fintype.ofFinite γ
  ext ⟨x, c⟩
  simp only [PMF.prod_apply, PMF.bind_apply, PMF.map_apply, tsum_fintype,
    Fintype.sum_prod_type, Prod.ext_iff]
  simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma pmf_prod_map_right (p : PMF α) (q : PMF β) (g : β → γ) :
    (p.prod q).map (fun x ↦ (x.1, g x.2)) = p.prod (q.map g) := by
  rw [show (fun x : α × β ↦ (x.1, g x.2)) = Prod.map id g from rfl, PMF.prod_map, PMF.map_id]

private lemma discreteEntropy_prod_pmf [Fintype α] [Fintype β] (R₁ : PMF γ) (R₂ : PMF δ)
    (f : γ → α) (g : δ → β) :
    discreteEntropy (R₁.prod R₂) (fun ω ↦ (f ω.1, g ω.2)) =
      discreteEntropy R₁ f + discreteEntropy R₂ g := by
  rw [discreteEntropy_def, discreteEntropy_def, discreteEntropy_def,
    show (fun ω : γ × δ ↦ (f ω.1, g ω.2)) = Prod.map f g from rfl, PMF.prod_map,
    ← pmfEntropy_eq_pmfShannonEntropyReal, ← pmfEntropy_eq_pmfShannonEntropyReal,
    ← pmfEntropy_eq_pmfShannonEntropyReal, pmfEntropy_prod (Set.toFinite _) (Set.toFinite _)]

private lemma discreteEntropy_pi_const [Fintype α] {m : ℕ} (Q : PMF γ) (φ : γ → α) :
    discreteEntropy (PMF.pi fun _ : Fin m ↦ Q) (fun v i ↦ φ (v i)) =
      m * discreteEntropy Q φ := by
  rw [discreteEntropy_def, discreteEntropy_def, map_coordTuple_pi]
  have h := congrArg (Real.log 2 * ·) (pmfEntropyBase_pi_const 2 m (Q.map φ))
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  simp only [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def] at h
  rw [mul_div_cancel₀ _ h2.ne'] at h; rw [h]; field_simp

end PMFLemmas

/-! ### 2. Generic information-theoretic tools -/

section Tools

variable {Ω α β γ δ : Type*}

/-- Shannon entropy is invariant under mutually determined relabelings of a random variable. -/
theorem discreteEntropy_congr [Fintype α] [Fintype β] (P : PMF Ω) {X : Ω → α} {Y : Ω → β}
    (f : α → β) (g : β → α) (hf : ∀ ω, Y ω = f (X ω)) (hg : ∀ ω, X ω = g (Y ω)) :
    discreteEntropy P X = discreteEntropy P Y := by
  have hY : Y = f ∘ X := funext hf
  have hX : X = g ∘ Y := funext hg
  refine le_antisymm ?_ ?_
  · rw [hX]; exact discreteEntropy_comp_le P g Y
  · rw [hY]; exact discreteEntropy_comp_le P f X

/-- Conditional entropy is invariant under mutually determined relabelings of the
conditioning variable. -/
theorem discreteCondEntropy_congr_right [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (X : Ω → α) {Y : Ω → β} {Y' : Ω → γ} (f : β → γ) (g : γ → β)
    (hf : ∀ ω, Y' ω = f (Y ω)) (hg : ∀ ω, Y ω = g (Y' ω)) :
    discreteCondEntropy P X Y = discreteCondEntropy P X Y' := by
  have hY' : Y' = f ∘ Y := funext hf
  have hY : Y = g ∘ Y' := funext hg
  refine le_antisymm ?_ ?_
  · conv_rhs => rw [hY']
    exact discreteCondEntropy_le_comp_right P X Y f
  · conv_rhs => rw [hY]
    exact discreteCondEntropy_le_comp_right P X Y' g

/-- Conditional mutual information is invariant under mutually determined relabelings of the
conditioning variable. -/
theorem discreteCondMutualInfo_congr_cond [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (P : PMF Ω) (X : Ω → α) (Y : Ω → β) {Z : Ω → γ} {Z' : Ω → δ} (f : γ → δ) (g : δ → γ)
    (hf : ∀ ω, Z' ω = f (Z ω)) (hg : ∀ ω, Z ω = g (Z' ω)) :
    discreteCondMutualInfo P X Y Z = discreteCondMutualInfo P X Y Z' := by
  simp only [discreteCondMutualInfo_def, discreteCondEntropy_congr_right P _ f g hf hg]

/-- Conditional chain rule for a side variable determined by the first argument and the
condition: if `F = f(A, C)` then $I(A; B \mid C) = I(F; B \mid C) + I(A; B \mid F, C)$. -/
theorem discreteCondMutualInfo_eq_add_of_det [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (P : PMF Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) {F : Ω → δ} (f : α → γ → δ)
    (hF : ∀ ω, F ω = f (A ω) (C ω)) :
    discreteCondMutualInfo P A B C =
      discreteCondMutualInfo P F B C +
        discreteCondMutualInfo P A B (fun ω ↦ (F ω, C ω)) := by
  simp only [discreteCondMutualInfo_eq_joint]
  have h1 : discreteEntropy P (fun ω ↦ (A ω, (F ω, C ω))) =
      discreteEntropy P (fun ω ↦ (A ω, C ω)) :=
    discreteEntropy_congr P (fun p ↦ (p.1, p.2.2)) (fun q ↦ (q.1, (f q.1 q.2, q.2)))
      (fun _ ↦ rfl) (fun ω ↦ by simp [hF])
  have h2 : discreteEntropy P (fun ω ↦ (B ω, (F ω, C ω))) =
      discreteEntropy P (fun ω ↦ ((F ω, B ω), C ω)) :=
    discreteEntropy_congr P (fun p ↦ ((p.2.1, p.1), p.2.2)) (fun q ↦ (q.1.2, (q.1.1, q.2)))
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  have h3 : discreteEntropy P (fun ω ↦ ((A ω, B ω), (F ω, C ω))) =
      discreteEntropy P (fun ω ↦ ((A ω, B ω), C ω)) :=
    discreteEntropy_congr P (fun p ↦ (p.1, p.2.2)) (fun q ↦ (q.1, (f q.1.1 q.2, q.2)))
      (fun _ ↦ rfl) (fun ω ↦ by simp [hF])
  rw [h1, h2, h3]; ring

/-- Data processing with side information: if `F = f(A, C)` then
$I(F; B \mid C) \le I(A; B \mid C)$. -/
theorem discreteCondMutualInfo_le_of_det_left [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (P : PMF Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) {F : Ω → δ} (f : α → γ → δ)
    (hF : ∀ ω, F ω = f (A ω) (C ω)) :
    discreteCondMutualInfo P F B C ≤ discreteCondMutualInfo P A B C := by
  rw [discreteCondMutualInfo_eq_add_of_det P A B C f hF]
  linarith [discreteCondMutualInfo_nonneg P A B (fun ω ↦ (F ω, C ω))]

/-- Revealing a function of one argument and the condition cannot increase conditional mutual
information: if `F = f(A, C)` then $I(A; B \mid F, C) \le I(A; B \mid C)$. -/
theorem discreteCondMutualInfo_cond_le_of_det [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (P : PMF Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) {F : Ω → δ} (f : α → γ → δ)
    (hF : ∀ ω, F ω = f (A ω) (C ω)) :
    discreteCondMutualInfo P A B (fun ω ↦ (F ω, C ω)) ≤ discreteCondMutualInfo P A B C := by
  rw [discreteCondMutualInfo_eq_add_of_det P A B C f hF]
  linarith [discreteCondMutualInfo_nonneg P F B C]

/-- Transport of conditional mutual information along a measurable reparametrization. -/
theorem discreteCondMutualInfo_comp_map {Ω' : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : PMF Ω) (G : Ω → Ω') (X : Ω' → α) (Y : Ω' → β) (Z : Ω' → γ) :
    discreteCondMutualInfo P (X ∘ G) (Y ∘ G) (Z ∘ G) = discreteCondMutualInfo (P.map G) X Y Z := by
  simp only [discreteCondMutualInfo_def, discreteCondEntropy_def, PMF.map_comp]
  rfl

/-- Two-block product rule: under an independent product law `R₁.prod R₂`, the conditional
mutual information of blockwise pairs is the sum of the blockwise conditional mutual
informations. -/
theorem discreteCondMutualInfo_prod_pmf {Ω₁ Ω₂ α₁ α₂ β₁ β₂ γ₁ γ₂ : Type*} [Fintype α₁]
    [Fintype α₂] [Fintype β₁] [Fintype β₂] [Fintype γ₁] [Fintype γ₂] (R₁ : PMF Ω₁)
    (R₂ : PMF Ω₂) (X₁ : Ω₁ → α₁) (X₂ : Ω₂ → α₂) (Y₁ : Ω₁ → β₁) (Y₂ : Ω₂ → β₂) (Z₁ : Ω₁ → γ₁)
    (Z₂ : Ω₂ → γ₂) :
    discreteCondMutualInfo (R₁.prod R₂) (fun ω ↦ (X₁ ω.1, X₂ ω.2)) (fun ω ↦ (Y₁ ω.1, Y₂ ω.2))
        (fun ω ↦ (Z₁ ω.1, Z₂ ω.2)) =
      discreteCondMutualInfo R₁ X₁ Y₁ Z₁ + discreteCondMutualInfo R₂ X₂ Y₂ Z₂ := by
  simp only [discreteCondMutualInfo_eq_joint]
  have e1 := discreteEntropy_congr (R₁.prod R₂)
    (X := fun ω ↦ ((X₁ ω.1, X₂ ω.2), (Z₁ ω.1, Z₂ ω.2)))
    (Y := fun ω ↦ ((X₁ ω.1, Z₁ ω.1), (X₂ ω.2, Z₂ ω.2)))
    (fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) (fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2)))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  have e2 := discreteEntropy_congr (R₁.prod R₂)
    (X := fun ω ↦ ((Y₁ ω.1, Y₂ ω.2), (Z₁ ω.1, Z₂ ω.2)))
    (Y := fun ω ↦ ((Y₁ ω.1, Z₁ ω.1), (Y₂ ω.2, Z₂ ω.2)))
    (fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) (fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2)))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  have e3 := discreteEntropy_congr (R₁.prod R₂)
    (X := fun ω ↦ (((X₁ ω.1, X₂ ω.2), (Y₁ ω.1, Y₂ ω.2)), (Z₁ ω.1, Z₂ ω.2)))
    (Y := fun ω ↦ (((X₁ ω.1, Y₁ ω.1), Z₁ ω.1), ((X₂ ω.2, Y₂ ω.2), Z₂ ω.2)))
    (fun p ↦ (((p.1.1.1, p.1.2.1), p.2.1), ((p.1.1.2, p.1.2.2), p.2.2)))
    (fun q ↦ (((q.1.1.1, q.2.1.1), (q.1.1.2, q.2.1.2)), (q.1.2, q.2.2)))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  have h1 := discreteEntropy_prod_pmf R₁ R₂ (fun a ↦ (X₁ a, Z₁ a)) (fun b ↦ (X₂ b, Z₂ b))
  have h2 := discreteEntropy_prod_pmf R₁ R₂ (fun a ↦ (Y₁ a, Z₁ a)) (fun b ↦ (Y₂ b, Z₂ b))
  have h3 := discreteEntropy_prod_pmf R₁ R₂ (fun a ↦ ((X₁ a, Y₁ a), Z₁ a))
    (fun b ↦ ((X₂ b, Y₂ b), Z₂ b))
  have h4 := discreteEntropy_prod_pmf R₁ R₂ Z₁ Z₂
  beta_reduce at h1 h2 h3 h4
  rw [e1, e2, e3, h1, h2, h3, h4]
  ring

/-- Tensorization of conditional mutual information over i.i.d. coordinates:
$I(f(S^m); g(S^m) \mid h(S^m)) = m \cdot I(f(S); g(S) \mid h(S))$ under `PMF.pi`. -/
theorem discreteCondMutualInfo_pi_const [Fintype α] [Fintype β] [Fintype γ] {m : ℕ}
    (Q : PMF Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    discreteCondMutualInfo (PMF.pi fun _ : Fin m ↦ Q) (fun v i ↦ f (v i)) (fun v i ↦ g (v i))
        (fun v i ↦ h (v i)) =
      m * discreteCondMutualInfo Q f g h := by
  simp only [discreteCondMutualInfo_eq_joint]
  have e1 := discreteEntropy_congr (PMF.pi fun _ : Fin m ↦ Q)
    (X := fun v ↦ ((fun i ↦ f (v i)), (fun i ↦ h (v i)))) (Y := fun v i ↦ (f (v i), h (v i)))
    (fun p i ↦ (p.1 i, p.2 i)) (fun q ↦ ((fun i ↦ (q i).1), (fun i ↦ (q i).2)))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  have e2 := discreteEntropy_congr (PMF.pi fun _ : Fin m ↦ Q)
    (X := fun v ↦ ((fun i ↦ g (v i)), (fun i ↦ h (v i)))) (Y := fun v i ↦ (g (v i), h (v i)))
    (fun p i ↦ (p.1 i, p.2 i)) (fun q ↦ ((fun i ↦ (q i).1), (fun i ↦ (q i).2)))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  have e3 := discreteEntropy_congr (PMF.pi fun _ : Fin m ↦ Q)
    (X := fun v ↦ (((fun i ↦ f (v i)), (fun i ↦ g (v i))), (fun i ↦ h (v i))))
    (Y := fun v i ↦ ((f (v i), g (v i)), h (v i)))
    (fun p i ↦ ((p.1.1 i, p.1.2 i), p.2 i))
    (fun q ↦ (((fun i ↦ (q i).1.1), (fun i ↦ (q i).1.2)), (fun i ↦ (q i).2)))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  have h1 := discreteEntropy_pi_const (m := m) Q (fun s ↦ (f s, h s))
  have h2 := discreteEntropy_pi_const (m := m) Q (fun s ↦ (g s, h s))
  have h3 := discreteEntropy_pi_const (m := m) Q (fun s ↦ ((f s, g s), h s))
  have h4 := discreteEntropy_pi_const (m := m) Q h
  beta_reduce at h1 h2 h3 h4
  rw [e1, e2, e3, h1, h2, h3, h4]
  ring

/-- **Fresh-noise conditional independence**: if `U` is drawn from a kernel `K` applied to a
function `g` of `V`, then $I(V; U \mid g(V)) = 0$. -/
theorem discreteCondMutualInfo_bind_kernel_eq_zero [Fintype α] [Fintype β] [Fintype γ]
    (P₁ : PMF α) (g : α → β) (K : β → PMF γ) :
    discreteCondMutualInfo (P₁.bind fun v ↦ (K (g v)).map fun u ↦ (v, u)) Prod.fst Prod.snd
      (fun ω ↦ g ω.1) = 0 := by
  classical
  have hJ : ∀ x y, (P₁.bind fun v ↦ (K (g v)).map fun u ↦ (v, u)) (x, y) = P₁ x * K (g x) y :=
    fun x y ↦ by
      simp [PMF.map_apply, PMF.bind_apply, tsum_fintype, Prod.ext_iff, ite_and,
        Finset.sum_ite_eq]
  have hK : ∀ w, ∑ i, K w i = 1 := fun w ↦ by simpa [tsum_fintype] using (K w).tsum_coe
  refine (condMutualInfo_nonneg_eq_zero_iff_condIndep _ _ _ _).2.2 fun x y z ↦ ?_
  simp only [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, hJ, Prod.ext_iff, ite_and]
  simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const_zero, ite_mul, zero_mul, ← Finset.mul_sum, hK, mul_one]
  split_ifs with h
  · subst h
    have : (∑ x', if g x = g x' then P₁ x' * K (g x') y else 0) =
        (∑ x', if g x = g x' then P₁ x' else 0) * K (g x) y := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      split_ifs with h' <;> simp [h']
    rw [this]; ring
  · rfl

end Tools

/-! ### 3. Public-discussion protocols and their joint law -/

section Protocol

variable {X Y Z U : Type*} {m r : ℕ}

/-- A deterministic-strategy, private-coin, `r`-round public-discussion secret-key agreement
protocol on `m` source samples. Alice observes `x : Fin m → X` and a private coin, Bob observes
`y : Fin m → Y` and a private coin; in round `t < r` Alice (for even `t`) or Bob (for odd `t`)
broadcasts a message computed from their view and the transcript so far, and at the end each
party outputs a key computed from their view and the final transcript. -/
structure PublicDiscussionSKAProtocol (X Y : Type*) (m r : ℕ) where
  /-- Alice's private-coin alphabet. -/
  CoinA : Type
  /-- Bob's private-coin alphabet. -/
  CoinB : Type
  /-- Public message alphabet. -/
  Msg : Type
  /-- Key alphabet. -/
  Key : Type
  /-- Finiteness of Alice's coin alphabet. -/
  fintypeCoinA : Fintype CoinA
  /-- Finiteness of Bob's coin alphabet. -/
  fintypeCoinB : Fintype CoinB
  /-- Finiteness of the message alphabet. -/
  fintypeMsg : Fintype Msg
  /-- Finiteness of the key alphabet. -/
  fintypeKey : Fintype Key
  /-- Decidable equality on keys. -/
  decEqKey : DecidableEq Key
  /-- The key alphabet is nonempty. -/
  keyNonempty : Nonempty Key
  /-- Law of Alice's private coin. -/
  coinA : PMF CoinA
  /-- Law of Bob's private coin. -/
  coinB : PMF CoinB
  /-- Alice's message in round `t`, from her samples, coin, and the current transcript. -/
  aliceMsg : ℕ → (Fin m → X) → CoinA → (Fin r → Option Msg) → Msg
  /-- Bob's message in round `t`, from his samples, coin, and the current transcript. -/
  bobMsg : ℕ → (Fin m → Y) → CoinB → (Fin r → Option Msg) → Msg
  /-- Alice's key, from her samples, coin, and the final transcript. -/
  keyA : (Fin m → X) → CoinA → (Fin r → Option Msg) → Key
  /-- Bob's key, from his samples, coin, and the final transcript. -/
  keyB : (Fin m → Y) → CoinB → (Fin r → Option Msg) → Key

attribute [instance] PublicDiscussionSKAProtocol.fintypeCoinA
  PublicDiscussionSKAProtocol.fintypeCoinB PublicDiscussionSKAProtocol.fintypeMsg
  PublicDiscussionSKAProtocol.fintypeKey PublicDiscussionSKAProtocol.decEqKey
  PublicDiscussionSKAProtocol.keyNonempty

namespace PublicDiscussionSKAProtocol

variable (prot : PublicDiscussionSKAProtocol X Y m r)

/-- The public transcript after `t` rounds: slot `i` holds `some` message once round `i` has
been played and `none` otherwise; Alice speaks in even rounds, Bob in odd rounds. The final
transcript is `prot.transcript x a y b r`. -/
@[expose] def transcript (x : Fin m → X) (a : prot.CoinA) (y : Fin m → Y) (b : prot.CoinB) :
    ℕ → Fin r → Option prot.Msg
  | 0 => fun _ ↦ none
  | t + 1 => fun i ↦
      if (i : ℕ) = t then
        some (if Even t then prot.aliceMsg t x a (transcript x a y b t)
          else prot.bobMsg t y b (transcript x a y b t))
      else transcript x a y b t i

/-- Slots not yet played are empty. -/
theorem transcript_eq_none (x : Fin m → X) (a : prot.CoinA) (y : Fin m → Y) (b : prot.CoinB) :
    ∀ (t : ℕ) (i : Fin r), t ≤ (i : ℕ) → prot.transcript x a y b t i = none
  | 0, _, _ => rfl
  | t + 1, i, h => by
    simp only [transcript, (show ¬((i : ℕ) = t) by omega), ↓reduceIte]
    exact transcript_eq_none x a y b t i (by omega)

/-- The transcript after `t` rounds is the truncation of the transcript after `t + 1` rounds. -/
theorem transcript_eq_mask (x : Fin m → X) (a : prot.CoinA) (y : Fin m → Y) (b : prot.CoinB)
    (t : ℕ) : prot.transcript x a y b t =
      fun i : Fin r ↦ if (i : ℕ) < t then prot.transcript x a y b (t + 1) i else none := by
  funext i
  split_ifs with h
  · simp only [transcript, (show ¬((i : ℕ) = t) by omega), ↓reduceIte]
  · exact prot.transcript_eq_none x a y b t i (by omega)

/-- Sample space of the protocol run together with Eve's degraded observation: the `m` source
triples, the two private coins, and Eve's `m` degraded symbols. -/
abbrev Sample (Z U : Type*) :=
  ((Fin m → X × Y × Z) × prot.CoinA × prot.CoinB) × (Fin m → U)

/-- Alice's view: her source samples and her private coin. -/
@[expose] def aliceView (ω : prot.Sample Z U) : (Fin m → X) × prot.CoinA :=
  (fun i ↦ (ω.1.1 i).1, ω.1.2.1)

/-- Bob's view: his source samples and his private coin. -/
@[expose] def bobView (ω : prot.Sample Z U) : (Fin m → Y) × prot.CoinB :=
  (fun i ↦ (ω.1.1 i).2.1, ω.1.2.2)

/-- Transcript after `t` rounds as a random variable on the sample space. -/
@[expose] def transcriptAt (t : ℕ) (ω : prot.Sample Z U) : Fin r → Option prot.Msg :=
  prot.transcript (prot.aliceView ω).1 (prot.aliceView ω).2 (prot.bobView ω).1
    (prot.bobView ω).2 t

/-- Final public transcript (after `r` rounds). -/
@[expose] def finalTranscript (ω : prot.Sample Z U) : Fin r → Option prot.Msg :=
  prot.transcriptAt r ω

/-- Alice's final key as a random variable. -/
@[expose] def aliceKey (ω : prot.Sample Z U) : prot.Key :=
  prot.keyA (prot.aliceView ω).1 (prot.aliceView ω).2 (prot.finalTranscript ω)

/-- Bob's final key as a random variable. -/
@[expose] def bobKey (ω : prot.Sample Z U) : prot.Key :=
  prot.keyB (prot.bobView ω).1 (prot.bobView ω).2 (prot.finalTranscript ω)

/-- Eve's original source observations `z : Fin m → Z`. -/
@[expose] def eveSource (ω : prot.Sample Z U) : Fin m → Z := fun i ↦ (ω.1.1 i).2.2

end PublicDiscussionSKAProtocol

open PublicDiscussionSKAProtocol

/-- Eve's degraded source: pass Eve's component of a source law through a channel `W`. -/
@[expose] def pushEveChannel (P : PMF (X × Y × Z)) (W : Z → PMF U) : PMF (X × Y × U) :=
  P.bind fun t ↦ (W t.2.2).map fun u ↦ (t.1, t.2.1, u)

/-- Joint law of the `m` i.i.d. source triples and the two independent private coins. -/
@[expose] def pdLaw (P : PMF (X × Y × Z)) (prot : PublicDiscussionSKAProtocol X Y m r) :
    PMF ((Fin m → X × Y × Z) × prot.CoinA × prot.CoinB) :=
  (PMF.pi fun _ : Fin m ↦ P).prod (prot.coinA.prod prot.coinB)

/-- Joint law of `m` i.i.d. source triples, independent private coins, and Eve's degraded copy
`Ū^m` obtained by passing her observations `Z^m` through the memoryless channel `W`. -/
@[expose] def eveJoint (P : PMF (X × Y × Z)) (W : Z → PMF U)
    (prot : PublicDiscussionSKAProtocol X Y m r) : PMF (prot.Sample Z U) :=
  (pdLaw P prot).bind fun ω ↦
    (PMF.pi fun i ↦ W (ω.1 i).2.2).map fun u ↦ (ω, u)

/-- The source-and-coins marginal of `eveJoint` is the plain protocol law `pdLaw`. -/
theorem eveJoint_map_fst (P : PMF (X × Y × Z)) (W : Z → PMF U)
    (prot : PublicDiscussionSKAProtocol X Y m r) :
    (eveJoint P W prot).map Prod.fst = pdLaw P prot := by
  simp only [eveJoint, PMF.map_bind, PMF.map_comp, Function.comp_def]
  calc _ = (pdLaw P prot).bind PMF.pure := by
        congr 1; funext a; exact PMF.map_const _ a
    _ = _ := PMF.bind_pure _

/-- Law of the triples `(X_i, Y_i, Ū_i)` and the coins under `eveJoint`: i.i.d. copies of
`pushEveChannel P W`, independent of the two independent coins. -/
theorem eveJoint_map_degraded [Finite X] [Finite Y] [Finite Z] [Finite U]
    (P : PMF (X × Y × Z)) (W : Z → PMF U)
    (prot : PublicDiscussionSKAProtocol X Y m r) :
    (eveJoint P W prot).map
        (fun ω ↦ ((fun i ↦ ((ω.1.1 i).1, (ω.1.1 i).2.1, ω.2 i)), ω.1.2)) =
      (PMF.pi fun _ : Fin m ↦ pushEveChannel P W).prod (prot.coinA.prod prot.coinB) := by
  have hQ : (PMF.pi fun _ : Fin m ↦ pushEveChannel P W) =
      (PMF.pi fun _ : Fin m ↦ P).bind fun v ↦
        (PMF.pi fun i ↦ W (v i).2.2).map fun u i ↦ ((v i).1, (v i).2.1, u i) := by
    rw [show (fun v : Fin m → X × Y × Z ↦
        (PMF.pi fun i ↦ W (v i).2.2).map fun u i ↦ ((v i).1, (v i).2.1, u i)) =
        fun v ↦ PMF.pi fun i ↦ (W (v i).2.2).map fun u ↦ ((v i).1, (v i).2.1, u) from
      funext fun v ↦ pmf_pi_map (fun i ↦ W (v i).2.2) fun i u ↦ ((v i).1, (v i).2.1, u),
      pmf_pi_bind (fun _ : Fin m ↦ P) fun _ t ↦ (W t.2.2).map fun u ↦ (t.1, t.2.1, u)]
    rfl
  rw [hQ, pmf_bind_prod, eveJoint, PMF.map_bind]
  congr 1; funext ω; rw [PMF.map_comp, PMF.map_comp]; rfl

end Protocol

/-! ### 4. The multi-round conditional mutual-information upper bound -/

section MainBound

open PublicDiscussionSKAProtocol

variable {X Y Z U : Type*} {m r : ℕ}

/-- One round of public discussion: if the new transcript `T'` is computed from `A` and the
old condition `(E, T)`, and the old transcript is recovered from the new one, then conditioning
on `(E, T')` instead of `(E, T)` cannot increase $I(A; B \mid \cdot)$. -/
private lemma cmi_step {Ω α β ε τ : Type*} [Fintype α] [Fintype β] [Fintype ε] [Fintype τ]
    (P : PMF Ω) (A : Ω → α) (B : Ω → β) (E : Ω → ε) (T T' : Ω → τ) (f : α → ε × τ → τ)
    (μ : τ → τ) (hT' : ∀ ω, T' ω = f (A ω) (E ω, T ω)) (hT : ∀ ω, T ω = μ (T' ω)) :
    discreteCondMutualInfo P A B (fun ω ↦ (E ω, T' ω)) ≤
      discreteCondMutualInfo P A B (fun ω ↦ (E ω, T ω)) := by
  have h1 := discreteCondMutualInfo_cond_le_of_det P A B (fun ω ↦ (E ω, T ω)) f hT'
  rwa [discreteCondMutualInfo_congr_cond P A B (Z := fun ω ↦ (T' ω, (E ω, T ω)))
    (Z' := fun ω ↦ (E ω, T' ω)) (fun p ↦ (p.2.1, p.1)) (fun q ↦ (q.2, (q.1, μ q.2)))
    (fun _ ↦ rfl) (fun ω ↦ by rw [← hT ω])] at h1

/-- Public discussion cannot increase the conditional mutual information between the two
parties' views given Eve's degraded observations: for every round `t`,
$I(A; B \mid Ū^m, T_t) \le I(A; B \mid Ū^m)$. -/
theorem cmi_views_transcriptAt_le [Fintype X] [Fintype Y] [Fintype U] (P : PMF (X × Y × Z))
    (W : Z → PMF U) (prot : PublicDiscussionSKAProtocol X Y m r) (t : ℕ) :
    discreteCondMutualInfo (eveJoint P W prot) prot.aliceView prot.bobView
        (fun ω ↦ (ω.2, prot.transcriptAt t ω)) ≤
      discreteCondMutualInfo (eveJoint P W prot) prot.aliceView prot.bobView Prod.snd := by
  induction t with
  | zero =>
    exact le_of_eq (discreteCondMutualInfo_congr_cond _ _ _ (fun p ↦ p.1)
      (fun u ↦ (u, fun _ ↦ none)) (fun _ ↦ rfl) (fun _ ↦ rfl))
  | succ t ih =>
    refine le_trans ?_ ih
    by_cases ht : Even t
    · refine cmi_step _ _ _ (fun ω ↦ ω.2) (prot.transcriptAt t) (prot.transcriptAt (t + 1))
        (fun av c i ↦ if (i : ℕ) = t then some (prot.aliceMsg t av.1 av.2 c.2) else c.2 i)
        (fun s i ↦ if (i : ℕ) < t then s i else none) (fun ω ↦ ?_) (fun ω ↦ ?_)
      · simp only [transcriptAt, transcript, ht, ↓reduceIte]
      · exact prot.transcript_eq_mask _ _ _ _ t
    · rw [discreteCondMutualInfo_comm _ prot.aliceView,
        discreteCondMutualInfo_comm _ prot.aliceView]
      refine cmi_step _ _ _ (fun ω ↦ ω.2) (prot.transcriptAt t) (prot.transcriptAt (t + 1))
        (fun bv c i ↦ if (i : ℕ) = t then some (prot.bobMsg t bv.1 bv.2 c.2) else c.2 i)
        (fun s i ↦ if (i : ℕ) < t then s i else none) (fun ω ↦ ?_) (fun ω ↦ ?_)
      · simp only [transcriptAt, transcript, ht, ↓reduceIte]
      · exact prot.transcript_eq_mask _ _ _ _ t

/-- Single-letterization: given Eve's degraded observations, the views of the two parties
carry exactly `m` times the single-letter conditional mutual information
$I(X; Y \mid Ū)$ of `pushEveChannel P W` (private coins are independent of everything). -/
theorem cmi_views_eq [Fintype X] [Fintype Y] [Finite Z] [Fintype U] (P : PMF (X × Y × Z))
    (W : Z → PMF U) (prot : PublicDiscussionSKAProtocol X Y m r) :
    discreteCondMutualInfo (eveJoint P W prot) prot.aliceView prot.bobView Prod.snd =
      m * discreteCondMutualInfo (pushEveChannel P W) Prod.fst (Prod.fst ∘ Prod.snd)
        (Prod.snd ∘ Prod.snd) := by
  have := Fintype.ofFinite Z
  let G : prot.Sample Z U → (Fin m → X × Y × U) × prot.CoinA × prot.CoinB :=
    fun ω ↦ ((fun i ↦ ((ω.1.1 i).1, (ω.1.1 i).2.1, ω.2 i)), ω.1.2)
  have hG := discreteCondMutualInfo_comp_map (eveJoint P W prot) G
    (fun ω ↦ ((fun i ↦ (ω.1 i).1), ω.2.1)) (fun ω ↦ ((fun i ↦ (ω.1 i).2.1), ω.2.2))
    (fun ω ↦ fun i ↦ (ω.1 i).2.2)
  rw [eveJoint_map_degraded] at hG
  have hU := discreteCondMutualInfo_congr_cond
    ((PMF.pi fun _ : Fin m ↦ pushEveChannel P W).prod (prot.coinA.prod prot.coinB))
    (fun ω ↦ ((fun i ↦ (ω.1 i).1), ω.2.1)) (fun ω ↦ ((fun i ↦ (ω.1 i).2.1), ω.2.2))
    (Z := fun ω i ↦ (ω.1 i).2.2) (Z' := fun ω ↦ ((fun i ↦ (ω.1 i).2.2), ()))
    (fun u ↦ (u, ())) (fun p ↦ p.1) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [show discreteCondMutualInfo (eveJoint P W prot) prot.aliceView prot.bobView Prod.snd = _
    from hG, hU]
  refine (discreteCondMutualInfo_prod_pmf (PMF.pi fun _ : Fin m ↦ pushEveChannel P W)
    (prot.coinA.prod prot.coinB) (fun v i ↦ (v i).1) Prod.fst (fun v i ↦ (v i).2.1) Prod.snd
    (fun v i ↦ (v i).2.2) (fun _ ↦ ())).trans ?_
  have hpi := discreteCondMutualInfo_pi_const (m := m) (pushEveChannel P W) Prod.fst
    (Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd)
  have hcoin : discreteCondMutualInfo (prot.coinA.prod prot.coinB) Prod.fst Prod.snd
      (fun _ ↦ ()) = 0 := by
    have hj := discreteEntropy_prod_pmf prot.coinA prot.coinB id id
    rw [discreteCondMutualInfo_const_cond, discreteMutualInfo_eq_add_sub_joint,
      show (discreteEntropy (prot.coinA.prod prot.coinB) fun ω ↦ (ω.1, ω.2)) = _ from hj,
      discreteEntropy_def,
      discreteEntropy_def, PMF.prod_map_fst, PMF.prod_map_snd, discreteEntropy_def,
      discreteEntropy_def, PMF.map_id, PMF.map_id]
    ring
  rw [hcoin, add_zero]
  exact hpi

/-- **Maurer–Ahlswede–Csiszár public-discussion upper bound** (natural base): for every
`r`-round public-discussion protocol on `m` i.i.d. samples of `P` and every channel `W` from
Eve's observation to a degraded copy `Ū`,
$I(K_A; K_B \mid Ū^m, M) \le m \cdot I(X; Y \mid Ū)$, where `M` is the final public
transcript. -/
theorem publicDiscussion_cmi_le [Fintype X] [Fintype Y] [Finite Z] [Fintype U]
    (P : PMF (X × Y × Z)) (W : Z → PMF U) (prot : PublicDiscussionSKAProtocol X Y m r) :
    discreteCondMutualInfo (eveJoint P W prot) prot.aliceKey prot.bobKey
        (fun ω ↦ (ω.2, prot.finalTranscript ω)) ≤
      m * discreteCondMutualInfo (pushEveChannel P W) Prod.fst (Prod.fst ∘ Prod.snd)
        (Prod.snd ∘ Prod.snd) := by
  have h1 := discreteCondMutualInfo_le_of_det_left (eveJoint P W prot) prot.aliceView
    prot.bobKey (fun ω ↦ (ω.2, prot.finalTranscript ω)) (F := prot.aliceKey)
    (fun av c ↦ prot.keyA av.1 av.2 c.2) (fun _ ↦ rfl)
  have h2 := discreteCondMutualInfo_le_of_det_left (eveJoint P W prot) prot.bobView
    prot.aliceView (fun ω ↦ (ω.2, prot.finalTranscript ω)) (F := prot.bobKey)
    (fun bv c ↦ prot.keyB bv.1 bv.2 c.2) (fun _ ↦ rfl)
  rw [discreteCondMutualInfo_comm _ prot.bobKey, discreteCondMutualInfo_comm _ prot.bobView]
    at h2
  have h3 := cmi_views_transcriptAt_le P W prot r
  have h4 := cmi_views_eq P W prot
  exact h1.trans (h2.trans (h3.trans h4.le))

/-- **Eve-degradation lemma**: replacing Eve's observations `Z^m` by a degraded copy `Ū^m`
(generated from `Z^m` by fresh channel noise) can only increase the residual uncertainty of
Alice's key: $H(K_A \mid Z^m, M) \le H(K_A \mid Ū^m, M)$. -/
theorem condEntropy_aliceKey_eveSource_le [Finite X] [Finite Y] [Fintype Z] [Fintype U]
    (P : PMF (X × Y × Z)) (W : Z → PMF U) (prot : PublicDiscussionSKAProtocol X Y m r) :
    discreteCondEntropy (eveJoint P W prot) prot.aliceKey
        (fun ω ↦ (prot.eveSource ω, prot.finalTranscript ω)) ≤
      discreteCondEntropy (eveJoint P W prot) prot.aliceKey
        (fun ω ↦ (ω.2, prot.finalTranscript ω)) := by
  have := Fintype.ofFinite X; have := Fintype.ofFinite Y
  have h0 : discreteCondMutualInfo (eveJoint P W prot) Prod.fst Prod.snd prot.eveSource = 0 :=
    discreteCondMutualInfo_bind_kernel_eq_zero
      ((PMF.pi fun _ : Fin m ↦ P).prod (prot.coinA.prod prot.coinB))
      (fun ω₁ i ↦ (ω₁.1 i).2.2) (fun z ↦ PMF.pi fun i ↦ W (z i))
  have h1 := discreteCondMutualInfo_le_of_det_left (eveJoint P W prot) Prod.fst Prod.snd
    (fun ω ↦ (prot.eveSource ω, prot.finalTranscript ω)) (F := prot.aliceKey)
    (fun v _ ↦ prot.keyA (fun i ↦ (v.1 i).1) v.2.1
      (prot.transcript (fun i ↦ (v.1 i).1) v.2.1 (fun i ↦ (v.1 i).2.1) v.2.2 r)) (fun _ ↦ rfl)
  have h2 := discreteCondMutualInfo_cond_le_of_det (eveJoint P W prot) Prod.fst Prod.snd
    prot.eveSource (F := prot.finalTranscript)
    (fun v _ ↦ prot.transcript (fun i ↦ (v.1 i).1) v.2.1 (fun i ↦ (v.1 i).2.1) v.2.2 r)
    (fun _ ↦ rfl)
  rw [← discreteCondMutualInfo_congr_cond _ _ _
    (Z := fun ω ↦ (prot.eveSource ω, prot.finalTranscript ω))
    (Z' := fun ω ↦ (prot.finalTranscript ω, prot.eveSource ω)) Prod.swap Prod.swap
    (fun _ ↦ rfl) (fun _ ↦ rfl)] at h2
  have h4 := discreteCondMutualInfo_nonneg (eveJoint P W prot) prot.aliceKey Prod.snd
    (fun ω ↦ (prot.eveSource ω, prot.finalTranscript ω))
  rw [discreteCondMutualInfo_eq_cond_sub] at h1 h4
  have h5 := discreteCondEntropy_congr_right (eveJoint P W prot) prot.aliceKey
    (Y := fun ω ↦ (ω.2, (prot.eveSource ω, prot.finalTranscript ω)))
    (Y' := fun ω ↦ (prot.eveSource ω, (ω.2, prot.finalTranscript ω)))
    (fun p ↦ (p.2.1, (p.1, p.2.2))) (fun q ↦ (q.2.1, (q.1, q.2.2))) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have h6 := discreteCondEntropy_prod_right_le (eveJoint P W prot) prot.aliceKey
    prot.eveSource (fun ω ↦ (ω.2, prot.finalTranscript ω))
  linarith

/-- Non-vacuity: a one-round protocol in which Alice broadcasts her sample and both parties
output it as the key. -/
example : PublicDiscussionSKAProtocol Bool Bool 1 1 where
  CoinA := Unit
  CoinB := Unit
  Msg := Bool
  Key := Bool
  fintypeCoinA := inferInstance
  fintypeCoinB := inferInstance
  fintypeMsg := inferInstance
  fintypeKey := inferInstance
  decEqKey := inferInstance
  keyNonempty := inferInstance
  coinA := PMF.pure ()
  coinB := PMF.pure ()
  aliceMsg _ x _ _ := x 0
  bobMsg _ y _ _ := y 0
  keyA x _ _ := x 0
  keyB _ _ T := (T 0).getD false

end MainBound

/-! ### 5. Plain-law views, strong secrecy, and the one-way embedding -/

section PlainLaw

variable {X Y Z : Type*} {m r : ℕ}

namespace PublicDiscussionSKAProtocol

variable (prot : PublicDiscussionSKAProtocol X Y m r)

/-- Final transcript as a function of the source block and the coins. -/
@[expose] def pdTranscript (ω : (Fin m → X × Y × Z) × prot.CoinA × prot.CoinB) :
    Fin r → Option prot.Msg :=
  prot.transcript (fun i ↦ (ω.1 i).1) ω.2.1 (fun i ↦ (ω.1 i).2.1) ω.2.2 r

/-- Alice's key as a function of the source block and the coins. -/
@[expose] def pdKeyA (ω : (Fin m → X × Y × Z) × prot.CoinA × prot.CoinB) : prot.Key :=
  prot.keyA (fun i ↦ (ω.1 i).1) ω.2.1 (prot.pdTranscript ω)

/-- Bob's key as a function of the source block and the coins. -/
@[expose] def pdKeyB (ω : (Fin m → X × Y × Z) × prot.CoinA × prot.CoinB) : prot.Key :=
  prot.keyB (fun i ↦ (ω.1 i).2.1) ω.2.2 (prot.pdTranscript ω)

/-- Eve's observation: her source block `Z^m` and the final public transcript. -/
@[expose] def pdEveObs (ω : (Fin m → X × Y × Z) × prot.CoinA × prot.CoinB) :
    (Fin m → Z) × (Fin r → Option prot.Msg) :=
  (fun i ↦ (ω.1 i).2.2, prot.pdTranscript ω)

/-- `aliceKey` on the extended sample space factors through the plain sample space. -/
theorem aliceKey_eq_comp {U : Type*} :
    (prot.aliceKey : prot.Sample Z U → prot.Key) = prot.pdKeyA ∘ Prod.fst := rfl

/-- `bobKey` on the extended sample space factors through the plain sample space. -/
theorem bobKey_eq_comp {U : Type*} :
    (prot.bobKey : prot.Sample Z U → prot.Key) = prot.pdKeyB ∘ Prod.fst := rfl

/-- Eve's observation on the extended sample space factors through the plain sample space. -/
theorem eveSource_finalTranscript_eq_comp {U : Type*} :
    (fun ω : prot.Sample Z U ↦ (prot.eveSource ω, prot.finalTranscript ω)) =
      prot.pdEveObs ∘ Prod.fst := rfl

end PublicDiscussionSKAProtocol

/-- Key-disagreement probability $\Pr[K_A \ne K_B]$ of a public-discussion protocol. -/
@[expose] def pdErrorProb (P : PMF (X × Y × Z)) (prot : PublicDiscussionSKAProtocol X Y m r) :
    ℝ :=
  discreteErrorProb (pdLaw P prot) prot.pdKeyA prot.pdKeyB

/-- Definitional unfolding of `pdErrorProb`. -/
theorem pdErrorProb_def (P : PMF (X × Y × Z)) (prot : PublicDiscussionSKAProtocol X Y m r) :
    pdErrorProb P prot = discreteErrorProb (pdLaw P prot) prot.pdKeyA prot.pdKeyB := rfl

/-- Eve's real joint view `(K_A, (Z^m, M))` in a public-discussion protocol. -/
@[expose] def pdEveRealView (P : PMF (X × Y × Z)) (prot : PublicDiscussionSKAProtocol X Y m r) :
    PMF (prot.Key × ((Fin m → Z) × (Fin r → Option prot.Msg))) :=
  (pdLaw P prot).map fun ω ↦ (prot.pdKeyA ω, prot.pdEveObs ω)

/-- Definitional unfolding of `pdEveRealView`. -/
theorem pdEveRealView_def (P : PMF (X × Y × Z)) (prot : PublicDiscussionSKAProtocol X Y m r) :
    pdEveRealView P prot = (pdLaw P prot).map fun ω ↦ (prot.pdKeyA ω, prot.pdEveObs ω) := rfl

/-- Ideal view: a uniform key independent of Eve's observation `(Z^m, M)`. -/
@[expose] def pdEveIdealView (P : PMF (X × Y × Z))
    (prot : PublicDiscussionSKAProtocol X Y m r) :
    PMF (prot.Key × ((Fin m → Z) × (Fin r → Option prot.Msg))) :=
  (PMF.uniformFintype prot.Key).prod ((pdEveRealView P prot).map Prod.snd)

/-- Definitional unfolding of `pdEveIdealView`. -/
theorem pdEveIdealView_def (P : PMF (X × Y × Z)) (prot : PublicDiscussionSKAProtocol X Y m r) :
    pdEveIdealView P prot =
      (PMF.uniformFintype prot.Key).prod ((pdEveRealView P prot).map Prod.snd) := rfl

/-- Strong-secrecy distance of a public-discussion protocol: statistical distance between the
real view `(K_A, Z^m, M)` and the ideal view `U ⊗ (Z^m, M)`. -/
@[expose] def pdStrongSecrecyDist [Fintype Z] (P : PMF (X × Y × Z))
    (prot : PublicDiscussionSKAProtocol X Y m r) : ℝ :=
  Computability.statisticalDistance (pdEveRealView P prot) (pdEveIdealView P prot)

/-- Definitional unfolding of `pdStrongSecrecyDist`. -/
theorem pdStrongSecrecyDist_def [Fintype Z] (P : PMF (X × Y × Z))
    (prot : PublicDiscussionSKAProtocol X Y m r) :
    pdStrongSecrecyDist P prot =
      Computability.statisticalDistance (pdEveRealView P prot) (pdEveIdealView P prot) := rfl

end PlainLaw

section OneWayEmbedding

variable {X Y Z : Type*} {m l : ℕ}

/-- Embedding of a one-way protocol as a one-round public-discussion protocol: Alice's private
coin is a table of independent draws of her randomized key-and-message map, one per possible
source block (indexed through `Finite.equivFin`); she broadcasts the message, and Bob decodes
from it. -/
@[expose] def OneWaySKAProtocol.toPublicDiscussion [Finite X] (prot : OneWaySKAProtocol X Y m l) :
    PublicDiscussionSKAProtocol X Y m 1 :=
  { CoinA := Fin (Nat.card (Fin m → X)) → (Fin l → Bool) × prot.Msg
    CoinB := Unit
    Msg := Option prot.Msg
    Key := Fin l → Bool
    fintypeCoinA := inferInstance
    fintypeCoinB := inferInstance
    fintypeMsg := inferInstance
    fintypeKey := inferInstance
    decEqKey := inferInstance
    keyNonempty := inferInstance
    coinA := PMF.pi fun j ↦ prot.alice ((Finite.equivFin (Fin m → X)).symm j)
    coinB := PMF.pure ()
    aliceMsg := fun _ x a _ ↦ some (a (Finite.equivFin (Fin m → X) x)).2
    bobMsg := fun _ _ _ _ ↦ none
    keyA := fun x a _ ↦ (a (Finite.equivFin (Fin m → X) x)).1
    keyB := fun y _ T ↦ match T 0 with
      | some (some μ) => prot.bob y μ
      | _ => fun _ ↦ false }

/-- The embedded protocol produces `l`-bit keys. -/
theorem OneWaySKAProtocol.card_toPublicDiscussion_key [Finite X]
    (prot : OneWaySKAProtocol X Y m l) :
    Fintype.card (prot.toPublicDiscussion).Key = 2 ^ l := by
  change Fintype.card (Fin l → Bool) = 2 ^ l
  simp

private lemma map_pi_prod_eval {ι κ β W : Type*} [Fintype ι] (p : ι → PMF κ) (q : PMF β)
    (w : W) (j : ι) :
    ((PMF.pi p).prod q).map (fun c ↦ (w, c.1 j)) = (p j).map fun km ↦ (w, km) := by
  rw [show (fun c : (ι → κ) × β ↦ (w, c.1 j)) = (fun km ↦ (w, km)) ∘ (fun a ↦ a j) ∘ Prod.fst
    from rfl, ← PMF.map_comp, ← PMF.map_comp, PMF.prod_map_fst, pmf_pi_map_eval]

/-- The plain law of the embedded protocol, pushed to `(source, Alice's table entry)`, is the
joint law of the one-way protocol. -/
private lemma toPublicDiscussion_pdLaw_map [Finite X] (P : PMF (X × Y × Z))
    (prot : OneWaySKAProtocol X Y m l) :
    (pdLaw P prot.toPublicDiscussion).map
        (fun ω ↦ (ω.1, ω.2.1 (Finite.equivFin (Fin m → X) fun i ↦ (ω.1 i).1))) =
      skaJointDist P prot := by
  rw [skaJointDist_def, pdLaw, pmf_prod_eq_bind, PMF.map_bind]
  congr 1; funext w
  rw [PMF.map_comp]
  have h := map_pi_prod_eval (fun j ↦ prot.alice ((Finite.equivFin (Fin m → X)).symm j))
    (PMF.pure ()) w (Finite.equivFin (Fin m → X) fun i ↦ (w i).1)
  simp only [Equiv.symm_apply_apply] at h
  exact h

private lemma toPublicDiscussion_pdKeyB [Finite X] (prot : OneWaySKAProtocol X Y m l)
    (ω : (Fin m → X × Y × Z) × prot.toPublicDiscussion.CoinA ×
      prot.toPublicDiscussion.CoinB) :
    prot.toPublicDiscussion.pdKeyB ω =
      prot.bob (fun i ↦ (ω.1 i).2.1) (ω.2.1 (Finite.equivFin (Fin m → X) fun i ↦ (ω.1 i).1)).2 :=
  rfl

/-- The embedded protocol has the same key-disagreement probability as the one-way protocol. -/
theorem OneWaySKAProtocol.pdErrorProb_toPublicDiscussion [Finite X] (P : PMF (X × Y × Z))
    (prot : OneWaySKAProtocol X Y m l) :
    pdErrorProb P prot.toPublicDiscussion = skaErrorProb P prot := by
  rw [pdErrorProb_def, discreteErrorProb_def, skaErrorProb_def,
    ← toPublicDiscussion_pdLaw_map, PMF.toOuterMeasure_map_apply,
    ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  congr 2
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, decide_eq_true_iff]
  exact Iff.rfl

/-- The embedded protocol leaks no more than the one-way protocol: its strong-secrecy distance
is at most that of the one-way protocol (Eve's view is an injective relabeling of the
one-way view). -/
theorem OneWaySKAProtocol.pdStrongSecrecyDist_toPublicDiscussion_le [Finite X] [Fintype Z]
    (P : PMF (X × Y × Z)) (prot : OneWaySKAProtocol X Y m l) :
    pdStrongSecrecyDist P prot.toPublicDiscussion ≤ skaStrongSecrecyDist P prot := by
  let ι : prot.Msg → Fin 1 → Option prot.toPublicDiscussion.Msg := fun μ _ ↦ some (some μ)
  let G : (Fin l → Bool) × ((Fin m → Z) × prot.Msg) →
      prot.toPublicDiscussion.Key × ((Fin m → Z) × (Fin 1 → Option prot.toPublicDiscussion.Msg)) :=
    fun x ↦ (x.1, (x.2.1, ι x.2.2))
  have hreal : pdEveRealView P prot.toPublicDiscussion = (skaEveRealView P prot).map G := by
    rw [pdEveRealView_def, skaEveRealView_def, ← toPublicDiscussion_pdLaw_map, PMF.map_comp,
      PMF.map_comp]
    congr 1; funext ω
    refine Prod.ext rfl (Prod.ext rfl (funext fun i ↦ ?_))
    rw [Subsingleton.elim i 0]; rfl
  have hideal : pdEveIdealView P prot.toPublicDiscussion = (skaEveIdealView P prot).map G := by
    rw [pdEveIdealView_def, skaEveIdealView_def, hreal, PMF.map_comp,
      show Prod.snd ∘ G = Prod.map id ι ∘ Prod.snd from rfl, ← PMF.map_comp]
    exact (pmf_prod_map_right _ _ _).symm
  rw [pdStrongSecrecyDist_def, skaStrongSecrecyDist_def, hreal, hideal, ← PMF.bind_pure_comp,
    ← PMF.bind_pure_comp]
  exact Computability.statisticalDistance_bind_le _ _ _

end OneWayEmbedding

end PaperLib.InformationTheory.Cryptography.SecretKeyAgreement
