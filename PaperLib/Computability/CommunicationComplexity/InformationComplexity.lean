module

public import PaperLib.Computability.CommunicationComplexity.RandomizedProtocol
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Cslib.Probability.PMF

import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.MutualInformation
import Mathlib.Algebra.BigOperators.Fin

/-!
# Interactive Information Complexity: Majority Boosting and Binary XOR Lower Bounds

Odd-repetition majority-vote error boosting for interactive information complexity, quantitative
logarithmic error reduction, the zero-cost threshold at $\varepsilon \ge 1/2$, and the Fano lower
bound for two-bit Boolean exclusive-or under the uniform prior (Braverman 2015;
Rao--Yehudayoff 2020).

## Main definitions

- `PaperLib.CommunicationComplexity.RandomizedProtocol.repeatMajority`: odd-repetition
  majority-vote protocol.
- `PaperLib.CommunicationComplexity.bxor`: two-bit Boolean exclusive-or.

## Main results

- `PaperLib.CommunicationComplexity.RandomizedProtocol.inputError_repeatMajority_le`,
  `PaperLib.CommunicationComplexity.RandomizedProtocol.internalInfoCost_repeatMajority_le`,
  `PaperLib.CommunicationComplexity.exists_nat_infoComplexity_le_mul_of_lt_half`,
  `PaperLib.CommunicationComplexity.infoComplexity_le_mul_of_lt`.
- `PaperLib.CommunicationComplexity.infoComplexity_eq_zero_of_half_le`,
  `PaperLib.CommunicationComplexity.distInfoComplexity_bxor_uniform_ge`.

## References

- M. Braverman, *Interactive information complexity*, SIAM J. Comput. 44(6), 2015, pp. 1698--1739.
- A. Rao and A. Yehudayoff, *Communication Complexity and Applications*, Cambridge University
  Press, 2020.
-/

noncomputable section
open scoped BigOperators ENNReal NNReal
open Set
namespace PaperLib.CommunicationComplexity
universe u v w

private abbrev pmfH {α : Type*} [Fintype α] (p : PMF α) : ℝ :=
  Cslib.Probability.PMF.entropy p * Real.log 2

private lemma pmfHD {α : Type*} [Fintype α] (p : PMF α) :
    pmfH p = ∑ a : α, Real.negMulLog (p a).toReal := by
  rw [pmfH, Cslib.Probability.PMF.entropy_eq_sum, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']

private lemma pmfHInj {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) {f : α → β}
    (hf : Function.Injective f) : pmfH (p.map f) = pmfH p := by
  rw [pmfH, pmfH, Cslib.Probability.PMF.entropy_map_of_injective p hf]

private lemma pmfH_uniform {α : Type*} [Fintype α] [Nonempty α] :
    pmfH (Cslib.Probability.PMF.uniformOfFintype α) = Real.log (Fintype.card α) := by
  rw [pmfH, Cslib.Probability.PMF.entropy_uniform, Real.logb,
    div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']

private abbrev cEntP {Ω α β : Type*} [Fintype α] [Fintype β]
    (p : PMF Ω) (U : Ω → α) (V : Ω → β) : ℝ :=
  Cslib.Probability.PMF.conditionalEntropy (p.map fun w ↦ (V w, U w)) * Real.log 2

private lemma pmf_cEntP {Ω α β : Type*} [Fintype α] [Fintype β] (p : PMF Ω) (U : Ω → α)
    (V : Ω → β) : pmfH (p.map fun w ↦ (U w, V w)) - pmfH (p.map V) = cEntP p U V := by
  have hsw : Cslib.Probability.PMF.entropy (p.map fun w ↦ (U w, V w)) =
      Cslib.Probability.PMF.entropy (p.map fun w ↦ (V w, U w)) := by
    rw [show (fun w : Ω ↦ (U w, V w)) = Prod.swap ∘ (fun w ↦ (V w, U w)) from rfl, ← PMF.map_comp]
    exact Cslib.Probability.PMF.entropy_map_of_injective _ Prod.swap_injective
  rw [cEntP, Cslib.Probability.PMF.conditionalEntropy, PMF.map_comp]
  change _ = (Cslib.Probability.PMF.entropy (p.map fun w ↦ (V w, U w)) -
    Cslib.Probability.PMF.entropy (p.map V)) * Real.log 2
  rw [← hsw]; dsimp only [pmfH]; ring

public section
section PMFHelpers
private def eFin (α : Type*) [Fintype α] [Nonempty α] : α ≃ Fin (Fintype.card α - 1 + 1) :=
  (Fintype.equivFin α).trans (finCongr (Nat.sub_add_cancel Fintype.card_pos).symm)

private lemma pSum1 {α : Type*} [Fintype α] (p : PMF α) : ∑ a : α, p a = 1 := by
  simpa [tsum_fintype] using p.tsum_coe

private lemma pSum1R {α : Type*} [Fintype α] (p : PMF α) : ∑ a : α, ENNReal.toReal (p a) = 1 := by
  rw [← ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top a, pSum1, ENNReal.toReal_one]

private lemma pProd1 {n : ℕ} {α : Type*} [Fintype α] (P : Fin n → PMF α) :
    ∑ z : Fin n → α, ∏ i, P i (z i) = 1 := by
  rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun _ _ ↦ pSum1 _

private lemma pMapE {α β : Type*} (p : PMF α) (e : α ≃ β) (b : β) : p.map e b = p (e.symm b) := by
  classical rw [PMF.map_apply, tsum_eq_single (e.symm b)]; · simp
  · exact fun a ha ↦ by simp [show b ≠ e a from fun h ↦ ha (by simpa using congrArg e.symm h.symm)]

private lemma pMapS {α β : Type*} [Fintype α] (p : PMF α) (f : α → β) (b : β) :
    p.map f b = ∑ a : α, @ite ℝ≥0∞ (b = f a) (Classical.propDecidable _) (p a) 0 := by
      classical rw [PMF.map_apply, tsum_fintype]

private lemma pMapU {α β : Type*} [Finite α] (p : PMF α) (f : α → β) (b : β) (a₀ : α)
    (h0 : b = f a₀) (hu : ∀ a, b = f a → a = a₀) : p.map f b = p a₀ := by
  classical let _ := Fintype.ofFinite α
  rw [pMapS, Finset.sum_eq_single a₀ (fun a _ ha ↦ ite_eq_right fun h ↦ ha (hu a h))
    (fun h ↦ (h (Finset.mem_univ _)).elim), ite_eq_left h0]

private lemma pMapZ {α β : Type*} [Finite α] (p : PMF α) (f : α → β) (b : β) (hz : ∀ a, b ≠ f a) :
    p.map f b = 0 := by
  classical let _ :=
    Fintype.ofFinite α; rw [pMapS]; exact Finset.sum_eq_zero fun a _ ↦ ite_eq_right (hz a)

private lemma iInv {A B : Type*} (g : A → B) (inv : B →
    A) (h : ∀ a, inv (g a) = a) : Function.Injective g :=
  fun _ _ e ↦ by simpa [h] using congrArg inv e

private lemma sumImg0 {A B M : Type*} [Fintype A] [Fintype B] [AddCommMonoid M] (emb : A → B)
    (hinj : Function.Injective emb) (g : B → M) (hz : ∀ b, (¬ ∃ a, b = emb a) → g b = 0) :
    ∑ b, g b = ∑ a, g (emb a) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb)),
    Finset.sum_image fun _ _ _ _ h ↦ hinj h]
  exact fun b _ hb ↦ hz b fun ⟨a, ha⟩ ↦ hb (Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha.symm⟩)

private lemma prodImg1 {A B M : Type*} [Fintype A] [Fintype B] [CommMonoid M] (emb : A → B)
    (hinj : Function.Injective emb) (g : B → M) (h1 : ∀ b, (¬ ∃ a, b = emb a) → g b = 1) :
    ∏ b, g b = ∏ a, g (emb a) := by
  classical
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image emb)),
    Finset.prod_image fun _ _ _ _ h ↦ hinj h]
  exact fun b _ hb ↦ h1 b fun ⟨a, ha⟩ ↦ hb (Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha.symm⟩)

private lemma pMapPS {α β γ : Type*} [Finite α] [Fintype β] (p : PMF (α × β)) (f : α × β → γ)
    (c : γ) (a₀ : α) (hc : ∀ a b, c = f (a, b) → a = a₀) :
    p.map f c = ∑ b : β, @ite ℝ≥0∞ (c = f (a₀, b)) (Classical.propDecidable _) (p (a₀, b)) 0 := by
  classical let _ := Fintype.ofFinite α
  rw [pMapS, Fintype.sum_prod_type]
  exact Finset.sum_eq_single a₀
    (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ ite_eq_right fun h ↦ ha (hc a b h))
    (fun h ↦ (h (Finset.mem_univ _)).elim)

private lemma prod_pi_coord {n : ℕ} {α : Type*} [Fintype α] (f : Fin n → α → ℝ≥0∞)
    (h : ∀ i, ∑ a : α, f i a = 1) (k : Fin n) (b : α) :
    (∑ x : Fin n →
      α, @ite ℝ≥0∞ (b = x k) (Classical.propDecidable _) (∏ i, f i (x i)) 0) = f k b := by
  classical
  have h1 : (∑ x : Fin n → α, @ite ℝ≥0∞ (b = x k) (Classical.propDecidable _) (∏ i, f i (x i)) 0) =
      ∑ x : Fin n → α, ∏ i, if i = k then (if x i = b then f i (x i) else 0) else f i (x i) :=
    Finset.sum_congr rfl fun x _ ↦ by
      by_cases hxk : b = x k
      · rw [ite_eq_left hxk]; exact Finset.prod_congr rfl fun i _ ↦ by by_cases hik : i =
        k <;> simp [hik, hxk.symm]
      · rw [ite_eq_right hxk]
        exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [Ne.symm hxk])).symm
  rw [h1, ← Fintype.prod_sum (fun i a ↦ if i = k then (if a = b then f i a else 0) else f i a),
    Finset.prod_eq_single k (fun i _ hik ↦ by simp_rw [ite_eq_right hik]; exact h i)
      (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp

private lemma eInj {Ω A B : Type*} [Fintype A] [Fintype B] (p : PMF Ω) (f : Ω → A) (g : A → B)
    (hg : Function.Injective g) : pmfH (p.map fun w ↦ g (f w)) = pmfH (p.map f) := by
  rw [show (fun w ↦ g (f w)) = g ∘ f from rfl, ← PMF.map_comp, pmfHInj _ hg]

private lemma eKer {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (K : α → PMF β)
    (q : PMF (α × β)) (hq : ∀ a b, q (a, b) = p a * K a b) :
    pmfH q = pmfH p + ∑ a : α, ENNReal.toReal (p a) * pmfH (K a) := by
  rw [pmfHD, pmfHD, Fintype.sum_prod_type]
  simp_rw [hq, ENNReal.toReal_mul, Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, pSum1R, one_mul, ← pmfHD]

private def rIC {X Y M T : Type*} [Fintype X] [Fintype Y] [Fintype M] [Fintype T]
    (q : PMF (X × Y × M × T)) : ℝ :=
  (pmfH (q.map fun w ↦ (w.2.2.2, w.2.1, w.2.2.1)) - pmfH (q.map fun w ↦ (w.2.1, w.2.2.1)) -
   pmfH (q.map fun w ↦ (w.2.2.2, w.1, w.2.1, w.2.2.1)) +
     pmfH (q.map fun w ↦ (w.1, w.2.1, w.2.2.1))) +
  (pmfH (q.map fun w ↦ (w.2.2.2, w.1, w.2.2.1)) - pmfH (q.map fun w ↦ (w.1, w.2.2.1)) -
   pmfH (q.map fun w ↦ (w.2.2.2, w.1, w.2.1, w.2.2.1)) +
     pmfH (q.map fun w ↦ (w.1, w.2.1, w.2.2.1)))

private lemma rIC_inj {X Y R₁ R₂ T₁ T₂ : Type*} [Fintype X] [Fintype Y] [Fintype R₁] [Fintype R₂]
    [Fintype T₁] [Fintype T₂] (q : PMF (X × Y × R₁ × T₁)) (f₀ : R₁ → R₂) (fT : T₁ → T₂)
    (h₀ : Function.Injective f₀) (hT : Function.Injective fT) :
    rIC (q.map fun w ↦ (w.1, w.2.1, f₀ w.2.2.1, fT w.2.2.2)) = rIC q := by
  rw [rIC, rIC]; simp only [PMF.map_comp, Function.comp_def]
  rw [eInj q (fun w ↦ (w.2.2.2, w.2.1, w.2.2.1)) (fun v ↦ (fT v.1, v.2.1, f₀ v.2.2))
      (fun ⟨_,_,_⟩ ⟨_,_,_⟩ h ↦ by aesop),
    eInj q (fun w ↦ (w.2.1, w.2.2.1)) (fun v ↦ (v.1, f₀ v.2)) (fun ⟨_,_⟩ ⟨_,_⟩ h ↦ by aesop),
    eInj q (fun w ↦ (w.2.2.2, w.1, w.2.1, w.2.2.1)) (fun v ↦ (fT v.1, v.2.1, v.2.2.1, f₀ v.2.2.2))
      (fun ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ h ↦ by aesop),
    eInj q (fun w ↦ (w.1, w.2.1, w.2.2.1)) (fun v ↦ (v.1, v.2.1, f₀ v.2.2))
      (fun ⟨_,_,_⟩ ⟨_,_,_⟩ h ↦ by aesop),
    eInj q (fun w ↦ (w.2.2.2, w.1, w.2.2.1)) (fun v ↦ (fT v.1, v.2.1, f₀ v.2.2))
      (fun ⟨_,_,_⟩ ⟨_,_,_⟩ h ↦ by aesop),
    eInj q (fun w ↦ (w.1, w.2.2.1)) (fun v ↦ (v.1, f₀ v.2)) (fun ⟨_,_⟩ ⟨_,_⟩ h ↦ by aesop)]

private lemma ent_prod_pi {α : Type*} [Fintype α] :
    ∀ (n : ℕ) (P : Fin n → PMF α) (q : PMF (Fin n → α)),
      (∀ z, q z = ∏ i : Fin n, P i (z i)) → pmfH q = ∑ i : Fin n, pmfH (P i)
  | 0, _, q, hq => by simp [pmfHD, show q default = 1 by simp [hq]]
  | n + 1, P, q, hq => by
    let e : (Fin (n + 1) → α) ≃ (Fin n → α) × α :=
      ⟨fun z ↦ (fun j ↦ z j.castSucc, z (Fin.last n)), fun p ↦ Fin.snoc p.1 p.2,
        fun _ ↦ funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i,
        fun ⟨_, _⟩ ↦ Prod.ext (by ext; simp) (by simp)⟩
    let q0 : PMF (Fin n → α) := PMF.ofFintype (fun z ↦ ∏ j, P j.castSucc (z j)) (pProd1 _)
    have hk := eKer q0 (fun _ ↦ P (Fin.last n)) (q.map e) fun _ _ ↦ by
      rw [pMapE]; simp [e, hq, Fin.prod_univ_castSucc, q0, PMF.ofFintype_apply]
    rw [pmfHInj _ e.injective, ← Finset.sum_mul, pSum1R, one_mul,
      ent_prod_pi n _ q0 (fun _ ↦ rfl)] at hk
    exact hk.trans (Fin.sum_univ_castSucc (fun i ↦ pmfH (P i))).symm

private lemma cEntP_le_comp_right {Ω α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (p : PMF Ω) (U : Ω → α) (V : Ω → β) (h : β → γ) :
    cEntP p U V ≤ cEntP p U (h ∘ V) := by
  have hle := Cslib.Probability.PMF.conditionalEntropy_map_fst_ge (p.map fun w ↦ (V w, U w)) h
  rw [PMF.map_comp] at hle
  exact mul_le_mul_of_nonneg_right hle (Real.log_nonneg (by norm_num))

private lemma cEntP_prod_right_le {Ω α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (p : PMF Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ) :
    cEntP p U (fun w ↦ (V w, W w)) ≤ cEntP p U W :=
  cEntP_le_comp_right p U (fun w ↦ (V w, W w)) Prod.snd

private lemma condEnt_pi_le {Ω α β : Type*} [Fintype α] [Fintype β] (p : PMF Ω) (V : Ω → β) :
    ∀ (n : ℕ) (U : Fin n → Ω → α), cEntP p (fun w i ↦ U i w) V ≤ ∑ i : Fin n, cEntP p (U i) V
  | 0, U => by
    rw [Finset.univ_eq_empty, Finset.sum_empty, cEntP, Cslib.Probability.PMF.conditionalEntropy]
    simp only [PMF.map_comp, Function.comp_def]
    have h1 : Cslib.Probability.PMF.entropy (p.map fun w ↦ (V w, fun i : Fin 0 ↦ U i w)) =
        Cslib.Probability.PMF.entropy (p.map V) := by
      have heq : (p.map fun w ↦ (V w, fun i : Fin 0 ↦ U i w)) =
          (p.map V).map fun v ↦ (v, (default : Fin 0 → α)) := by
        rw [PMF.map_comp]; congr 1; funext w; exact Prod.ext rfl (Subsingleton.elim _ _)
      rw [heq]
      exact Cslib.Probability.PMF.entropy_map_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)
    rw [h1, sub_self, zero_mul]
  | n + 1, U => by
    let e : β × (Fin (n + 1) → α) ≃ (β × (Fin n → α)) × α :=
      ⟨fun x ↦ ((x.1, fun j ↦ x.2 j.castSucc), x.2 (Fin.last n)),
        fun y ↦ (y.1.1, Fin.snoc y.1.2 y.2),
        fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i),
        fun ⟨⟨_, _⟩, _⟩ ↦ Prod.ext (Prod.ext rfl (by ext; simp)) (by simp)⟩
    have hsw : Cslib.Probability.PMF.conditionalEntropy (p.map fun w ↦ (V w, fun i ↦ U i w)) =
        Cslib.Probability.PMF.conditionalEntropy (p.map fun w ↦
          (V w, fun j : Fin n ↦ U j.castSucc w)) + Cslib.Probability.PMF.conditionalEntropy
          (p.map fun w ↦ ((V w, fun j : Fin n ↦ U j.castSucc w), U (Fin.last n) w)) := by
      simp only [Cslib.Probability.PMF.conditionalEntropy, PMF.map_comp, Function.comp_def]
      have hmap : (p.map fun w ↦ ((V w, fun j : Fin n ↦ U j.castSucc w), U (Fin.last n) w)) =
          (p.map fun w ↦ (V w, fun i ↦ U i w)).map e := by rw [PMF.map_comp]; rfl
      rw [hmap, Cslib.Probability.PMF.entropy_map_of_injective _ e.injective]; ring
    have hdrop := Cslib.Probability.PMF.conditionalEntropy_map_fst_ge
      (p.map fun w ↦ ((V w, fun j : Fin n ↦ U j.castSucc w), U (Fin.last n) w)) Prod.fst
    simp only [PMF.map_comp, Function.comp_def] at hdrop
    have hrec := condEnt_pi_le p V n (fun j ↦ U j.castSucc)
    have hsum : ∑ i : Fin (n + 1), cEntP p (U i) V =
        (∑ j : Fin n, cEntP p (U j.castSucc) V) + cEntP p (U (Fin.last n)) V :=
      Fin.sum_univ_castSucc _
    rw [hsum, cEntP, hsw, add_mul]
    linarith [mul_le_mul_of_nonneg_right hdrop (Real.log_nonneg (by norm_num) : (0 : ℝ) ≤
      Real.log 2)]
end PMFHelpers

section SharedHelpers
open RandomizedProtocol
variable {X : Type u} {Y : Type v} {Z : Type w}
private abbrev sum_exec_tr := @RandomizedProtocol.sum_execPMF_transcript

private lemma joint_map_xym₀ [Fintype X] [Fintype Y] (P : RandomizedProtocol X Y Z)
    (μ : PMF (X × Y)) (x : X) (y : Y) (m₀ : P.Pub) :
    (P.jointPMF μ).map (fun w ↦ (w.1, w.2.1, w.2.2.1)) (x, y, m₀) = μ (x, y) * P.pubCoin m₀ := by
  classical rw [pMapS, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h.symm])
      (fun h ↦ (h (Finset.mem_univ _)).elim),
    Finset.sum_eq_single y (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [h.symm])
      (fun h ↦ (h (Finset.mem_univ _)).elim),
    Finset.sum_eq_single m₀ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h.symm])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp only [↓reduceIte]; simp_rw [jointPMF_apply, ← Finset.mul_sum, sum_exec_tr]

private lemma ent_joint_xym₀ [Fintype X] [Fintype Y] (P : RandomizedProtocol X Y Z)
    (μ : PMF (X × Y)) :
    pmfH ((P.jointPMF μ).map fun w ↦ (w.1, w.2.1, w.2.2.1)) = pmfH μ + pmfH P.pubCoin := by
  let e2 : (X × Y × P.Pub) ≃ ((X × Y) × P.Pub) :=
    ⟨fun w ↦ ((w.1, w.2.1), w.2.2), fun v ↦ (v.1.1, v.1.2, v.2), fun ⟨_,_,_⟩ ↦ rfl,
      fun ⟨⟨_,_⟩,_⟩ ↦ rfl⟩
  rw [← pmfHInj _ e2.injective, eKer μ (fun _ ↦ P.pubCoin)
    (((P.jointPMF μ).map fun w ↦ (w.1, w.2.1, w.2.2.1)).map e2)
    fun ⟨x, y⟩ m₀ ↦ by rw [pMapE]; exact joint_map_xym₀ P μ x y m₀, ← Finset.sum_mul, pSum1R,
      one_mul]

private lemma ic_eq_raw [Fintype X] [Fintype Y] (P : RandomizedProtocol X Y Z) (μ : PMF (X × Y)) :
    P.internalInfoCost μ = (Real.log 2)⁻¹ * rIC (P.jointPMF μ) := by
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [internalInfoCost_def, rIC]; dsimp only [pmfH]; field_simp [h2]

private lemma ic_ofFintype_eqv [Fintype X] [Fintype Y] {R₀ R₀' : Type*} {r : ℕ}
    {Ω : Fin r → Type*} [Fintype R₀] [Nonempty R₀] [Fintype R₀'] [∀ t, Fintype (Ω t)]
    [∀ t, Nonempty (Ω t)] (pub : PMF R₀)
    (aStep : ∀ t : Fin r, X → R₀ → (∀ j : Fin t.1, Ω ⟨j.1, j.2.trans t.2⟩) → PMF (Ω t))
    (bStep : ∀ t : Fin r, Y → R₀ → (∀ j : Fin t.1, Ω ⟨j.1, j.2.trans t.2⟩) → PMF (Ω t))
    (out : R₀ → (∀ t : Fin r, Ω t) → Z) (μ : PMF (X × Y))
    (q : PMF (X × Y × R₀' × (∀ t : Fin r, Ω t))) (eR : R₀' ≃ R₀)
    (hq : ∀ x y r₀' ω, μ (x, y) * (pub (eR r₀') * ∏ t : Fin r,
      (if Even t.1 then aStep t x (eR r₀') (fun j ↦ ω ⟨j.1, j.2.trans t.2⟩) (ω t)
       else bStep t y (eR r₀') (fun j ↦ ω ⟨j.1, j.2.trans t.2⟩) (ω t))) = q (x, y, r₀', ω)) :
    (ofFintype pub aStep bStep out).internalInfoCost μ = (Real.log 2)⁻¹ * rIC q := by
  let e₀ := eFin R₀
  let eTr : (∀ t : Fin r, Ω t) ≃ (ofFintype pub aStep bStep out).Transcript :=
    Equiv.piCongrRight fun t ↦ eFin (Ω t)
  let eAll : (X × Y × R₀' × (∀ t : Fin r, Ω t)) ≃
      (X × Y × (ofFintype pub aStep bStep out).Pub × (ofFintype pub aStep bStep out).Transcript) :=
    Equiv.prodCongr (Equiv.refl X) (Equiv.prodCongr (Equiv.refl Y)
      (Equiv.prodCongr (eR.trans e₀) eTr))
  have hJm : (ofFintype pub aStep bStep out).jointPMF μ = q.map eAll := by
    ext ⟨x, y, p₀, ptr⟩; rw [pMapE, jointPMF_apply]
    have h1 : (p₀, ptr) = ofFintypeExecEquiv pub aStep bStep out (e₀.symm p₀, eTr.symm ptr) :=
      Prod.ext (e₀.apply_symm_apply p₀).symm (funext fun t ↦
          (congrFun (eTr.apply_symm_apply ptr) t).symm)
    have hq0 := hq x y (eR.symm (e₀.symm p₀)) (eTr.symm ptr); rw [eR.apply_symm_apply] at hq0
    rw [h1, execPMF_ofFintype_apply, hq0, ← h1]; rfl
  rw [ic_eq_raw, hJm]
  exact congrArg ((Real.log 2)⁻¹ * ·)
    (rIC_inj q (eR.trans e₀) eTr (eR.trans e₀).injective eTr.injective)

private def inRev [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (f : X × Y → Z) :
    RandomizedProtocol X Y Z :=
  ofFintype (Ω := fun _ : Fin 2 ↦ X ⊕ Y) (PMF.pure (0 : Fin 1))
    (fun _ x _ _ ↦ PMF.pure (Sum.inl x)) (fun _ y _ _ ↦ PMF.pure (Sum.inr y))
    (fun _ tr ↦ match tr 0, tr 1 with
      | Sum.inl x, Sum.inr y => f (x, y)
      | _, _ => f (Classical.arbitrary X, Classical.arbitrary Y))

private lemma inputErr_rev [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (f : X × Y → Z)
    (x : X) (y : Y) : (inRev f).inputError f x y = 0 := by
  classical rw [inRev, inputError_ofFintype]
  refine Finset.sum_eq_zero fun ⟨_, ω⟩ _ ↦ ?_; split_ifs with hne; swap; · rfl
  rw [Fin.prod_univ_two, ite_eq_left (by decide : Even (0 : Fin 2).1),
      ite_eq_right (by decide : ¬ Even (1 : Fin 2).1)]
  by_cases hx : ω 0 = Sum.inl x
  · have hy : ω 1 ≠ Sum.inr y := fun hy ↦ hne (by
      change (match ω 0, ω 1 with
        | Sum.inl x, Sum.inr y => f (x, y)
        | _, _ => _) = f (x, y)
      rw [hx, hy])
    simp [PMF.pure_apply, ite_eq_right hy]
  · simp [PMF.pure_apply, ite_eq_right hx]

private lemma distErr_rev [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (f : X × Y → Z)
    (μ : PMF (X × Y)) : (inRev f).distError f μ = 0 := by rw [distError_def]; simp [inputErr_rev]
end SharedHelpers

/-! ### Majority-Vote Boosting, Zero-Cost Threshold, and Binary XOR Fano Bounds -/
section BoostingAndLowerBounds
open RandomizedProtocol
variable {X : Type u} {Y : Type v} {Z : Type w}
private def padR (r : ℕ) : ℕ := if Even r then max 2 r else r + 1

private lemma padR_pos (r : ℕ) : 0 < padR r := by dsimp only [padR]; split_ifs <;> omega

private lemma le_padR (r : ℕ) : r ≤ padR r := by dsimp only [padR]; split_ifs <;> omega

private lemma even_mod_padR (r m : ℕ) : Even (m % padR r) ↔ Even m := by
  have he : Even (padR r) := by
    dsimp only [padR]; split_ifs with h
    · rcases le_total 2 r with hr | hr; · simpa [max_eq_right hr] using h
      · rw [max_eq_left hr]; exact ⟨1, rfl⟩
    · obtain ⟨m', _⟩ := Nat.not_even_iff_odd.1 h; exact ⟨m' + 1, by omega⟩
  conv_rhs => rw [← Nat.div_add_mod m (padR r), Nat.mul_comm (padR r), Nat.even_add,
      iff_true_left (he.mul_left _)]

private lemma rep_lt {r k : ℕ} (i : Fin (2 * k + 1)) {s : ℕ} (hs : s < padR r) :
    i.1 * padR r + s < (2 * k + 1) * padR r :=
  (Nat.add_lt_add_left hs _).trans_le
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right (padR r) i.2)

private lemma rep_div {r : ℕ} (i s : ℕ) (hs : s < padR r) : (i * padR r + s) / padR r = i := by
  rw [Nat.mul_comm i, Nat.mul_add_div (padR_pos r), Nat.div_eq_of_lt hs, add_zero]

private lemma rep_mod {r : ℕ} (i s : ℕ) (hs : s < padR r) : (i * padR r + s) % padR r = s := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]

private lemma rep_prev {r k : ℕ} (t : Fin ((2 * k + 1) * padR r)) {j : ℕ} (hj : j < t.1 % padR r) :
    (t.1 / padR r) * padR r + j < t.1 := by
  have := Nat.div_add_mod t.1 (padR r); rw [Nat.mul_comm] at this; linarith

private lemma rep_blk {r k : ℕ} (t : Fin ((2 * k + 1) * padR r)) : t.1 / padR r < 2 * k + 1 :=
  Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq t.2 (Nat.mul_comm _ _))

private def repIdx (r k : ℕ) : Fin (2 * k + 1) × Fin (padR r) ≃ Fin ((2 * k + 1) * padR r) :=
  ⟨fun p ↦ ⟨p.1.1 * padR r + p.2.1, rep_lt p.1 p.2.2⟩,
   fun t ↦ (⟨t.1 / padR r, rep_blk t⟩, ⟨t.1 % padR r, Nat.mod_lt _ (padR_pos r)⟩),
   fun ⟨i, s⟩ ↦ Prod.ext (Fin.ext (rep_div i.1 s.1 s.2)) (Fin.ext (rep_mod i.1 s.1 s.2)),
   fun t ↦ Fin.ext (by have := Nat.div_add_mod t.1 (padR r); rw [Nat.mul_comm] at this; exact this)⟩

private abbrev repΩ (P : RandomizedProtocol X Y Z) (k : ℕ) (t : Fin ((2 * k +
    1) * padR P.rounds)) :=
  Fin ((if hs : t.1 % padR P.rounds < P.rounds then P.msgCard ⟨t.1 % padR P.rounds, hs⟩ else 0) + 1)

private lemma rep_mc_eq (P : RandomizedProtocol X Y Z) {m : ℕ} {s : Fin P.rounds}
    (hmod : m % padR P.rounds = s.1) :
    (if hs : m % padR P.rounds < P.rounds then P.msgCard ⟨m % padR P.rounds, hs⟩ else 0) + 1 =
      P.msgCard s + 1 := by
  split_ifs with hs; exacts [congrArg (· + 1) (congrArg P.msgCard (Fin.ext hmod)),
    absurd (hmod.symm ▸ s.2) hs]

private def repSide (P : RandomizedProtocol X Y Z) (k : ℕ)
    (fn : ∀ t : Fin P.rounds, P.Pub → (∀ j : Fin t.1, P.Msg ⟨j.1, j.2.trans t.2⟩) → PMF (P.Msg t))
    (t : Fin ((2 * k + 1) * padR P.rounds)) (r₀ : Fin (2 * k + 1) → P.Pub)
    (h : ∀ j : Fin t.1, repΩ P k ⟨j.1, j.2.trans t.2⟩) : PMF (repΩ P k t) :=
  let i : Fin (2 * k + 1) := ⟨t.1 / padR P.rounds, rep_blk t⟩
  if hs : t.1 % padR P.rounds < P.rounds then
    (fn ⟨t.1 % padR P.rounds, hs⟩ (r₀ i) fun j ↦
      finCongr (rep_mc_eq P (rep_mod i.1 j.1 ((j.2.trans hs).trans_le (le_padR P.rounds))))
        (h ⟨i.1 * padR P.rounds + j.1, rep_prev t j.2⟩)).map
      (finCongr (rep_mc_eq P (s := ⟨_, hs⟩) rfl).symm)
  else PMF.pure 0

private def repExtr (P : RandomizedProtocol X Y Z) (k : ℕ)
    (tr : ∀ t : Fin ((2 * k + 1) * padR P.rounds), repΩ P k t) (i : Fin (2 * k + 1)) :
    P.Transcript := fun s ↦
  finCongr (rep_mc_eq P (rep_mod i.1 s.1 (s.2.trans_le (le_padR P.rounds))))
    (tr ⟨i.1 * padR P.rounds + s.1, rep_lt i (s.2.trans_le (le_padR P.rounds))⟩)

private def repEmb (P : RandomizedProtocol X Y Z) (k : ℕ) (trs : Fin (2 * k + 1) → P.Transcript) :
    ∀ t : Fin ((2 * k + 1) * padR P.rounds), repΩ P k t := fun t ↦
  let i : Fin (2 * k + 1) := ⟨t.1 / padR P.rounds, rep_blk t⟩
  if hs : t.1 % padR P.rounds < P.rounds then
    finCongr (rep_mc_eq P (s := ⟨_, hs⟩) rfl).symm (trs i ⟨t.1 % padR P.rounds, hs⟩) else 0

private lemma repEmb_val (P : RandomizedProtocol X Y Z) (k : ℕ)
    (trs : Fin (2 * k + 1) → P.Transcript) (i : Fin (2 * k + 1)) (s : Fin P.rounds) :
    (repEmb P k trs ⟨i.1 * padR P.rounds + s.1,
      rep_lt i (s.2.trans_le (le_padR P.rounds))⟩).1 = (trs i s).1 := by
  have hsR := s.2.trans_le (le_padR P.rounds); have hm := rep_mod i.1 s.1 hsR
  dsimp only [repEmb]; split_ifs with h
  · have hi : (⟨(i.1 * padR P.rounds + s.1) / padR P.rounds, rep_blk ⟨i.1 * padR P.rounds + s.1,
      rep_lt i hsR⟩⟩ : Fin (2 * k + 1)) = i := Fin.ext (rep_div i.1 s.1 hsR)
    simp only [finCongr_apply, Fin.val_cast, hi]
    rw [show (⟨_, h⟩ : Fin P.rounds) = s from Fin.ext hm]
  · exact absurd (hm.symm ▸ s.2) h

private lemma repExtr_repEmb (P : RandomizedProtocol X Y Z) (k : ℕ)
    (trs : Fin (2 * k + 1) → P.Transcript) : repExtr P k (repEmb P k trs) = trs :=
  funext fun _ ↦ funext fun _ ↦ Fin.ext (by simp [repExtr, repEmb_val])

private lemma repEmb_inj (P : RandomizedProtocol X Y Z) (k : ℕ) : Function.Injective (repEmb P k) :=
  iInv (repEmb P k) (repExtr P k) (repExtr_repEmb P k)

private def repPub (P : RandomizedProtocol X Y Z) (k : ℕ) : PMF (Fin (2 * k + 1) → P.Pub) :=
  PMF.ofFintype (fun r₀ : Fin (2 * k + 1) → P.Pub ↦ ∏ i, P.pubCoin (r₀ i))
    (by rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun _ _ ↦ pSum1 _)

private def repOut (P : RandomizedProtocol X Y Bool) (k : ℕ) (r₀ : Fin (2 * k + 1) → P.Pub)
    (tr : ∀ t : Fin ((2 * k + 1) * padR P.rounds), repΩ P k t) : Bool :=
  decide (k + 1 ≤ Finset.card (Finset.univ.filter fun i : Fin (2 * k + 1) ↦
    P.out (r₀ i) (repExtr P k tr i) = true))

/-- Odd-repetition majority-vote protocol executing `2 * k + 1` independent copies of `P`. -/
def RandomizedProtocol.repeatMajority (P : RandomizedProtocol X Y Bool) (k : ℕ) :
    RandomizedProtocol X Y Bool :=
  let _ : Nonempty (Fin (2 * k + 1) → P.Pub) := ⟨fun _ ↦ 0⟩
  ofFintype (R₀ := Fin (2 * k + 1) → P.Pub) (r := (2 * k + 1) * padR P.rounds) (Ω := repΩ P k)
    (repPub P k) (fun t x ↦ repSide P k (fun s r h ↦ P.aliceStep s x r h) t)
    (fun t y ↦ repSide P k (fun s r h ↦ P.bobStep s y r h) t) (repOut P k)

private lemma stepPMF_cast_eq (P : RandomizedProtocol X Y Z) (x : X) (y : Y) (m₀ m₁ : P.Pub)
    {s' s : Fin P.rounds} (hm : m₀ = m₁) (hs : s' = s)
    {h₁ : ∀ j : Fin s'.1, P.Msg ⟨j.1, j.2.trans s'.2⟩}
    {h₂ : ∀ j : Fin s.1, P.Msg ⟨j.1, j.2.trans s.2⟩} {a₁ : P.Msg s'} {a₂ : P.Msg s}
    (hh : ∀ j : Fin s'.1, (h₁ j).1 = (h₂ ⟨j.1, hs ▸ j.2⟩).1) (ha : a₁.1 = a₂.1) :
    P.stepPMF x y m₀ s' h₁ a₁ = P.stepPMF x y m₁ s h₂ a₂ := by
  subst hm hs; rw [show h₁ = h₂ from funext fun j ↦ Fin.ext (hh j), Fin.ext ha]

private lemma rep_prod_eq (P : RandomizedProtocol X Y Z) (k : ℕ) (x : X) (y : Y)
    (r₀ : Fin (2 * k + 1) → P.Pub) (tr : ∀ t : Fin ((2 * k + 1) * padR P.rounds), repΩ P k t) :
    (∏ i : Fin (2 * k + 1), P.pubCoin (r₀ i)) * (∏ t : Fin ((2 * k + 1) * padR P.rounds),
      if Even t.1 then repSide P k (fun s r h ↦ P.aliceStep s x r h) t r₀
        (fun j ↦ tr ⟨j.1, j.2.trans t.2⟩) (tr t)
      else repSide P k (fun s r h ↦ P.bobStep s y r h) t r₀
        (fun j ↦ tr ⟨j.1, j.2.trans t.2⟩) (tr t)) =
      @dite ℝ≥0∞ (∃ trs : Fin (2 * k + 1) → P.Transcript, tr = repEmb P k trs)
        (Classical.propDecidable _) (fun h ↦ ∏ i, P.execPMF x y (r₀ i,
          h.choose i)) (fun _ ↦ 0) := by
  classical
  let term (t : Fin ((2 * k + 1) * padR P.rounds)) : ℝ≥0∞ :=
    let i : Fin (2 * k + 1) := ⟨t.1 / padR P.rounds, rep_blk t⟩
    if hs : t.1 % padR P.rounds < P.rounds then P.stepPMF x y (r₀ i) ⟨t.1 % padR P.rounds, hs⟩
      (fun j ↦ finCongr (rep_mc_eq P (rep_mod i.1 j.1 ((j.2.trans hs).trans_le (le_padR P.rounds))))
        (tr ⟨i.1 * padR P.rounds + j.1, (rep_prev t j.2).trans t.2⟩))
      (finCongr (rep_mc_eq P (s := ⟨_, hs⟩) rfl) (tr t))
    else if tr t = 0 then 1 else 0
  have hprod : (∏ t, if Even t.1 then repSide P k (fun s r h ↦ P.aliceStep s x r h) t r₀
      (fun j ↦ tr ⟨j.1, j.2.trans t.2⟩) (tr t)
      else repSide P k (fun s r h ↦ P.bobStep s y r h) t r₀
        (fun j ↦ tr ⟨j.1, j.2.trans t.2⟩) (tr t)) = ∏ t, term t :=
          Finset.prod_congr rfl fun t _ ↦ by
    dsimp only [term, repSide]
    by_cases he : Even t.1 <;> by_cases hs : t.1 % padR P.rounds < P.rounds
    · simp only [he, hs, ↓reduceIte, ↓reduceDIte, pMapE, P.stepPMF_of_even x y _ (t := ⟨_, hs⟩)
        ((even_mod_padR P.rounds t.1).2 he)]; congr 2
    · simp only [he, hs, ↓reduceIte, ↓reduceDIte, PMF.pure_apply]; by_cases h0 : tr t =
      0 <;> simp [h0]
    · simp only [he, hs, ↓reduceIte, ↓reduceDIte, pMapE, P.stepPMF_of_not_even x y _ (t := ⟨_, hs⟩)
        (mt (even_mod_padR P.rounds t.1).1 he)]; congr 2
    · simp only [he, hs, ↓reduceIte, ↓reduceDIte, PMF.pure_apply]; by_cases h0 : tr t =
      0 <;> simp [h0]
  rw [hprod]; split_ifs with h
  · have hsplit : (∏ t, term t) = ∏ i : Fin (2 * k + 1), ∏ s : Fin P.rounds,
        P.stepPMF x y (r₀ i) s (fun j ↦ h.choose i ⟨j.1, j.2.trans s.2⟩) (h.choose i s) := by
      rw [← (repIdx P.rounds k).prod_comp,
        Fintype.prod_prod_type]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [prodImg1 (Fin.castLE (le_padR P.rounds)) (fun _ _ e ↦ Fin.ext (Fin.mk.inj e))
        (fun s ↦ term (repIdx P.rounds k (i, s)))]
      · refine Finset.prod_congr rfl fun s _ ↦ ?_
        have hsR := s.2.trans_le (le_padR P.rounds)
        have hd := rep_div i.1 s.1 hsR; have hm := rep_mod i.1 s.1 hsR
        dsimp only [term, repIdx, Equiv.coe_fn_mk,
          Fin.val_castLE]; rw [dite_eq_left (hm.symm ▸ s.2)]
        have hv (u : Fin P.rounds) : (tr ⟨i.1 * padR P.rounds + u.1,
            rep_lt i (u.2.trans_le (le_padR P.rounds))⟩).1 = (h.choose i u).1 := by
          rw [congrFun h.choose_spec _]; exact repEmb_val P k h.choose i u
        refine stepPMF_cast_eq P x y _ _ (congrArg r₀ (Fin.ext hd)) (Fin.ext hm)
          (fun j ↦ ?_) (by simp [hv s])
        have htv {a b : Fin ((2 * k + 1) * padR P.rounds)} (e : a.1 = b.1) : (tr a).1 = (tr b).1 :=
          by cases Fin.ext e; rfl
        simp only [finCongr_apply, Fin.val_cast]
        have hidx : (⟨(i.1 * padR P.rounds + s.1) / padR P.rounds * padR P.rounds + j.1,
            rep_lt ⟨(i.1 * padR P.rounds + s.1) / padR P.rounds, by rw [hd]; exact i.2⟩
              ((j.2.trans_eq hm).trans s.2 |>.trans_le (le_padR P.rounds))⟩ :
            Fin ((2 * k + 1) * padR P.rounds)) = ⟨i.1 * padR P.rounds + j.1, rep_lt i
              ((j.2.trans_eq hm).trans s.2 |>.trans_le (le_padR P.rounds))⟩ :=
          Fin.ext (by dsimp only; rw [hd])
        exact (htv (congrArg Fin.val hidx)).trans (hv ⟨j.1, (j.2.trans_eq hm).trans s.2⟩)
      · intro s hni; have hns : ¬ s.1 < P.rounds := fun hlt ↦ hni ⟨⟨s.1, hlt⟩, Fin.ext rfl⟩
        have hm := rep_mod i.1 s.1 s.2; have htr :=
          congrFun h.choose_spec (repIdx P.rounds k (i, s))
        dsimp only [repEmb, repIdx,
          Equiv.coe_fn_mk] at htr; rw [dite_eq_right (hm.symm ▸ hns)] at htr
        dsimp only [term, repIdx, Equiv.coe_fn_mk]; rw [dite_eq_right (hm.symm ▸ hns),
          ite_eq_left htr]
    rw [hsplit, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (P.execPMF_apply x y (r₀ i, h.choose i)).symm
  · by_contra hne
    have hall : ∀ t, term t ≠ 0 :=
      fun t ht0 ↦ hne (by rw [Finset.prod_eq_zero (Finset.mem_univ t) ht0, mul_zero])
    refine h ⟨repExtr P k tr, funext fun t ↦ ?_⟩; by_cases hs : t.1 % padR P.rounds < P.rounds
    · dsimp only [repEmb]; rw [dite_eq_left hs]
      have ht_eq : (⟨(t.1 / padR P.rounds) * padR P.rounds + t.1 % padR P.rounds, rep_lt
          ⟨t.1 / padR P.rounds, rep_blk t⟩ (hs.trans_le (le_padR P.rounds))⟩ :
          Fin ((2 * k + 1) * padR P.rounds)) = t :=
        Fin.ext (by have :=
          Nat.div_add_mod t.1 (padR P.rounds); rw [Nat.mul_comm] at this; exact this)
      have htv {a b : Fin ((2 * k + 1) * padR P.rounds)} (e : a = b) : (tr a).1 = (tr b).1 :=
        by cases e; rfl
      exact Fin.ext (by simp only [repExtr, finCongr_apply, Fin.val_cast]; exact htv ht_eq.symm)
    · dsimp only [repEmb]; rw [dite_eq_right hs]
      exact by_contra fun h0 ↦ hall t (by simp [term, hs, h0])

private lemma prod_bern_fail_tail {Ω : Type*} [Fintype Ω] (k : ℕ) (pμ : PMF Ω) (bad : Ω → Prop)
    [DecidablePred bad] {ε : ℝ} (hp : ∑ ω : Ω, (if bad ω then (pμ ω).toReal else 0) ≤ ε)
    (hε_half : ε ≤ 1 / 2) :
    (∑ ωs : Fin (2 * k + 1) → Ω, if k + 1 ≤ (Finset.univ.filter fun i ↦ bad (ωs i)).card
      then (∏ i : Fin (2 * k + 1), pμ (ωs i)).toReal else 0) ≤ (4 * ε * (1 - ε)) ^ k := by
  let p := ∑ ω : Ω, if bad ω then (pμ ω).toReal else 0
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hp1 : ∑ ω : Ω, (if ¬ bad ω then (pμ ω).toReal else 0) = 1 - p := by
    rw [← pSum1R pμ,
      ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> ring
  have hpp0 : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
  rcases hp0.eq_or_lt with hp_eq | hp_pos
  · have hz ω (hb : bad ω) : pμ ω = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).1 (le_antisymm (((ite_eq_left hb).symm.le.trans
        (Finset.single_le_sum (f := fun x ↦ if bad x then (pμ x).toReal else 0)
          (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ ω))).trans_eq hp_eq.symm)
        ENNReal.toReal_nonneg)).resolve_right (pμ.apply_ne_top ω)
    rw [Finset.sum_eq_zero fun ωs _ ↦ ?_]; · exact pow_nonneg (by nlinarith) k
    split_ifs with hc; swap; · rfl
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (lt_of_lt_of_le (Nat.succ_pos k) hc)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (hz _ (Finset.mem_filter.1 hi).2),
      ENNReal.toReal_zero]
  · let t := Real.sqrt ((1 - p) / p)
    have ht1 : 1 ≤ t := Real.one_le_sqrt.2 ((one_le_div hp_pos).2 (by linarith))
    have htp : 0 < t := lt_of_lt_of_le one_pos ht1
    have hterm (ωs : Fin (2 * k + 1) → Ω) :
        (if k + 1 ≤ (Finset.univ.filter fun i ↦ bad (ωs i)).card then (∏ i,
          pμ (ωs i)).toReal else 0) ≤
          t⁻¹ * ∏ i : Fin (2 * k + 1), (pμ (ωs i)).toReal * (if bad (ωs i) then t else t⁻¹) := by
      rw [ENNReal.toReal_prod, Finset.prod_mul_distrib, mul_left_comm]
      split_ifs with hcard; swap; · positivity
      refine le_mul_of_one_le_right (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) ?_
      set S := Finset.univ.filter fun i : Fin (2 * k + 1) ↦ bad (ωs i)
      have hS_le : S.card ≤ 2 * k + 1 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
      have hc2 : (Finset.univ.filter fun i : Fin (2 * k + 1) ↦ ¬ bad (ωs i)).card =
        2 * k + 1 - S.card := by
        have hc := Finset.univ.card_filter_add_card_filter_not (fun i : Fin (2 * k +
          1) ↦ bad (ωs i))
        rw [Finset.card_univ, Fintype.card_fin] at hc; change S.card + _ = _ at hc; omega
      have hS_prod : (∏ i : Fin (2 * k + 1), if bad (ωs i) then t else t⁻¹) =
          t ^ S.card * (t⁻¹) ^ (2 * k + 1 - S.card) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ fun i ↦ bad (ωs i),
          Finset.prod_congr rfl (fun i hi ↦ ite_eq_left (Finset.mem_filter.1 hi).2),
          Finset.prod_congr rfl (fun i hi ↦ ite_eq_right (Finset.mem_filter.1 hi).2),
          Finset.prod_const, Finset.prod_const, hc2]
      rw [hS_prod, show t ^ S.card = t ^ ((2 * k + 1 - S.card) + (2 * S.card - (2 * k + 1))) by
          congr 1; omega,
        pow_add, mul_right_comm, ← mul_pow, mul_inv_cancel₀ htp.ne', one_pow, one_mul]
      have hpg : t ≤ t ^ (2 * S.card - (2 * k + 1)) := by
        rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 * S.card - (2 * k + 1)), pow_succ']
        exact le_mul_of_one_le_right htp.le (one_le_pow₀ ht1)
      have hm := mul_le_mul_of_nonneg_left hpg (inv_nonneg.2 htp.le)
      rwa [inv_mul_cancel₀ htp.ne'] at hm
    refine (Finset.sum_le_sum fun ωs _ ↦ hterm ωs).trans ?_
    rw [← Finset.mul_sum, ← Fintype.prod_sum (f := fun (_ : Fin (2 * k + 1)) ω ↦
      (pμ ω).toReal * (if bad ω then t else t⁻¹))]
    have h1 : (∑ ω : Ω, (pμ ω).toReal * (if bad ω then t else t⁻¹)) = p * t + (1 - p) * t⁻¹ := by
      simp_rw [show ∀ ω, (pμ ω).toReal * (if bad ω then t else t⁻¹) =
        (if bad ω then (pμ ω).toReal else 0) * t + (if ¬ bad ω then (pμ ω).toReal else 0) * t⁻¹ from
        fun ω ↦ by by_cases h : bad ω <;> simp [h], Finset.sum_add_distrib, ← Finset.sum_mul,
          hp1]; rfl
    have htm : p * t = Real.sqrt (p * (1 - p)) := by
      rw [← Real.sqrt_sq (mul_nonneg hp_pos.le htp.le), mul_pow,
        Real.sq_sqrt (div_nonneg (by linarith) hp_pos.le)]; congr 1; field_simp
    have hti : (1 - p) * t⁻¹ = Real.sqrt (p * (1 - p)) := by
      rw [inv_eq_one_div, mul_one_div, div_eq_iff htp.ne', ← Real.sqrt_mul hpp0,
        show p * (1 - p) * ((1 - p) / p) = (1 - p) ^ 2 by field_simp, Real.sqrt_sq (by linarith)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1, htm, hti, ← two_mul, pow_add,
      pow_one, mul_pow,
      show (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k by rw [pow_mul]; norm_num,
      show Real.sqrt (p * (1 - p)) ^ (2 * k) = (p * (1 - p)) ^ k by rw [pow_mul, Real.sq_sqrt hpp0]]
    have h2p : t⁻¹ * (2 * Real.sqrt (p * (1 - p))) = 2 * p := by
      rw [inv_eq_one_div, mul_comm, ← div_eq_mul_one_div, div_eq_iff htp.ne']; linarith
    calc t⁻¹ * ((4 : ℝ) ^ k * (p * (1 - p)) ^ k * (2 * Real.sqrt (p * (1 - p))))
        = (t⁻¹ * (2 * Real.sqrt (p * (1 - p)))) * (4 * p * (1 - p)) ^ k := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ 1 * (4 * ε * (1 - ε)) ^ k := by
          rw [h2p]; exact mul_le_mul (by linarith)
            (pow_le_pow_left₀ (by nlinarith) (by nlinarith) k)
            (pow_nonneg (by nlinarith) k) (by norm_num)
      _ = (4 * ε * (1 - ε)) ^ k := one_mul _

/-- Per-input error of the `(2k + 1)`-copy majority protocol decays as `(4 * ε * (1 - ε)) ^ k`. -/
theorem RandomizedProtocol.inputError_repeatMajority_le (P : RandomizedProtocol X Y Bool) (k : ℕ)
    (g : X × Y → Bool) (x : X) (y : Y) {ε : ℝ} (hε : P.inputError g x y ≤ ε)
    (hε_half : ε ≤ 1 / 2) : (P.repeatMajority k).inputError g x y ≤ (4 * ε * (1 - ε)) ^ k := by
  classical rw [repeatMajority, inputError_ofFintype, Fintype.sum_prod_type]
  have hsub r₀ : (∑ tr : ∀ t : Fin ((2 * k + 1) * padR P.rounds), repΩ P k t,
      @ite ℝ (repOut P k r₀ tr ≠ g (x, y)) (Classical.propDecidable _) ((repPub P k r₀ * ∏ t,
        if Even t.1 then repSide P k (fun s r h ↦ P.aliceStep s x r h) t r₀
          (fun j ↦ tr ⟨j.1, j.2.trans t.2⟩) (tr t)
        else repSide P k (fun s r h ↦ P.bobStep s y r h) t r₀
          (fun j ↦ tr ⟨j.1, j.2.trans t.2⟩) (tr t)).toReal) 0) =
      ∑ trs : Fin (2 * k + 1) → P.Transcript, @ite ℝ (decide (k + 1 ≤
        (Finset.univ.filter fun i : Fin (2 * k + 1) ↦ P.out (r₀ i) (trs i) =
          true).card) ≠ g (x, y)) (Classical.propDecidable _)
        (∏ i : Fin (2 * k + 1), P.execPMF x y (r₀ i, trs i)).toReal 0 := by
    rw [sumImg0 (repEmb P k) (repEmb_inj P k)]
    · refine Finset.sum_congr rfl fun trs _ ↦ ?_; have hex : ∃ trs', repEmb P k trs =
      repEmb P k trs' := ⟨trs, rfl⟩
      rw [repPub, PMF.ofFintype_apply, rep_prod_eq, dite_eq_left hex,
        repEmb_inj P k hex.choose_spec.symm,
        show repOut P k r₀ (repEmb P k trs) =
          decide (k + 1 ≤ (Finset.univ.filter fun i : Fin (2 * k + 1) ↦
          P.out (r₀ i) (trs i) = true).card) by simp [repOut, repExtr_repEmb]]
    · intro tr hne; rw [repPub, PMF.ofFintype_apply, rep_prod_eq, dite_eq_right hne]; simp
  refine le_of_eq_of_le (Finset.sum_congr rfl fun r₀ _ ↦ hsub r₀) ?_
  let ePi : (Fin (2 * k + 1) → P.Pub × P.Transcript) ≃
      (Fin (2 * k + 1) → P.Pub) × (Fin (2 * k + 1) → P.Transcript) :=
    ⟨fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2), fun p i ↦ (p.1 i, p.2 i),
      fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [← Fintype.sum_prod_type', ← ePi.sum_comp]
  have hf_iff (mts : Fin (2 * k + 1) → P.Pub × P.Transcript) :
      (decide (k + 1 ≤ (Finset.univ.filter fun i : Fin (2 * k + 1) ↦
        P.out (mts i).1 (mts i).2 = true).card) ≠ g (x, y)) ↔
      k + 1 ≤ (Finset.univ.filter fun i ↦ P.out (mts i).1 (mts i).2 ≠ g (x, y)).card := by
    cases g (x, y); · simp
    · simp only [ne_eq, decide_eq_true_eq, not_le]
      have hs := Finset.univ.card_filter_add_card_filter_not
        (fun i : Fin (2 * k + 1) ↦ P.out (mts i).1 (mts i).2 = true)
      simp only [Finset.card_univ, Fintype.card_fin] at hs; omega
  have hp : ∑ mt : P.Pub × P.Transcript,
      (if P.out mt.1 mt.2 ≠ g (x, y) then (P.execPMF x y mt).toReal else 0) ≤ ε := by
    rw [P.inputError_def] at hε
    exact (Finset.sum_congr rfl fun mt _ ↦ by
      by_cases h : P.out mt.1 mt.2 ≠ g (x, y) <;> simp [h]).trans_le hε
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun mts _ ↦ ?_))
    (prod_bern_fail_tail k (P.execPMF x y)
    (fun mt ↦ P.out mt.1 mt.2 ≠ g (x, y)) hp hε_half)
  dsimp only [ePi, Equiv.coe_fn_mk]
  by_cases hc : k + 1 ≤ (Finset.univ.filter fun i ↦ P.out (mts i).1 (mts i).2 ≠ g (x, y)).card
  · rw [ite_eq_left ((hf_iff mts).2 hc), ite_eq_left hc]
  · rw [ite_eq_right (mt (hf_iff mts).1 hc), ite_eq_right hc]

private lemma subadd_cmi {W M T B : Type*} [Fintype W] [Fintype M] [Fintype T] [Fintype B]
    (n : ℕ) (μ : PMF W) (K : W → PMF (M × T)) (pM : PMF M)
    (hKM : ∀ w m, ∑ tr : T, K w (m, tr) = pM m) (fB : W → B)
    (q : PMF (W × (Fin n → M × T))) (q1 : PMF (W × M × T))
    (hq : ∀ u, q u = μ u.1 * ∏ i : Fin n, K u.1 (u.2 i)) (hq1 : ∀ w mt, q1 (w, mt) = μ w * K w mt) :
    (pmfH (q.map fun u ↦ (fun i ↦ (u.2 i).2, fB u.1, fun i ↦ (u.2 i).1)) -
     pmfH (q.map fun u ↦ (fB u.1, fun i ↦ (u.2 i).1)) -
     pmfH (q.map fun u ↦ (fun i ↦ (u.2 i).2, u.1, fun i ↦ (u.2 i).1)) +
     pmfH (q.map fun u ↦ (u.1, fun i ↦ (u.2 i).1))) ≤
    (n : ℝ) * (pmfH (q1.map fun u ↦ (u.2.2, fB u.1, u.2.1)) -
      pmfH (q1.map fun u ↦ (fB u.1, u.2.1)) - pmfH (q1.map fun u ↦ (u.2.2, u.1, u.2.1)) +
      pmfH (q1.map fun u ↦ (u.1, u.2.1))) := by
  classical
  have hcoord i : q.map (fun u ↦ (u.1, u.2 i)) = q1 := by
    ext ⟨w, mt⟩; rw [pMapPS q _ (w, mt) w (fun _ _ h ↦ (Prod.mk.inj h).1.symm), hq1,
      ← prod_pi_coord (fun _ ↦ K w) (fun _ ↦ pSum1 _) i mt, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by
      by_cases hmt : mt = z i
      · rw [ite_eq_left (congrArg (w, ·) hmt), ite_eq_left hmt, hq]
      · rw [ite_eq_right fun h ↦ hmt (Prod.mk.inj h).2, ite_eq_right hmt, mul_zero]
  have h1 := condEnt_pi_le q (fun u ↦ (fB u.1, fun i ↦ (u.2 i).1)) n (fun i u ↦ (u.2 i).2)
  have h1_i i : cEntP q (fun u ↦ (u.2 i).2) (fun u ↦ (fB u.1, fun j ↦ (u.2 j).1)) ≤
      pmfH (q1.map fun u ↦ (u.2.2, fB u.1, u.2.1)) - pmfH (q1.map fun u ↦ (fB u.1, u.2.1)) := by
    have hdp := cEntP_le_comp_right q (fun u ↦ (u.2 i).2)
      (fun u ↦ (fB u.1, fun j ↦ (u.2 j).1)) (fun p : B × (Fin n → M) ↦ (p.1, p.2 i))
    have he1 := pmf_cEntP q (fun u ↦ (u.2 i).2) (fun u ↦ (fB u.1, (u.2 i).1))
    rw [show q.map (fun u ↦ ((u.2 i).2, fB u.1, (u.2 i).1)) =
      q1.map (fun u ↦ (u.2.2, fB u.1, u.2.1))
        from by rw [← hcoord i, PMF.map_comp]; rfl,
      show q.map (fun u ↦ (fB u.1, (u.2 i).1)) = q1.map (fun u ↦ (fB u.1, u.2.1)) from by
        rw [← hcoord i, PMF.map_comp]; rfl] at he1
    exact hdp.trans_eq he1.symm
  have h1' : pmfH (q.map fun u ↦ (fun i ↦ (u.2 i).2, fB u.1, fun i ↦ (u.2 i).1)) -
      pmfH (q.map fun u ↦ (fB u.1, fun i ↦ (u.2 i).1)) ≤
      (n : ℝ) * (pmfH (q1.map fun u ↦ (u.2.2, fB u.1, u.2.1)) -
        pmfH (q1.map fun u ↦ (fB u.1, u.2.1))) := by
    have he := pmf_cEntP q (fun u i ↦ (u.2 i).2) (fun u ↦ (fB u.1, fun i ↦ (u.2 i).1))
    rw [eInj q (fun u ↦ ((fun i ↦ (u.2 i).2), (fB u.1, fun i ↦ (u.2 i).1)))
      (fun v ↦ (v.1, v.2.1, v.2.2)) (fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by cases h; rfl)] at he
    calc _ = _ := he
      _ ≤ ∑ i : Fin n, _ := h1.trans (Finset.sum_le_sum fun i _ ↦ h1_i i)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let qK w : PMF (Fin n → M × T) := PMF.ofFintype (fun z ↦ ∏ i, K w (z i)) (pProd1 _)
  let qM : PMF (Fin n → M) := PMF.ofFintype (fun r₀ ↦ ∏ i, pM (r₀ i)) (pProd1 _)
  have hK_all : pmfH (q.map fun u ↦ (fun i ↦ (u.2 i).2, u.1, fun i ↦ (u.2 i).1)) =
      pmfH μ + (n : ℝ) * ∑ w : W, (μ w).toReal * pmfH (K w) := by
    let eW : W × (Fin n → M × T) ≃ (Fin n → T) × W × (Fin n → M) :=
      ⟨fun u ↦ (fun i ↦ (u.2 i).2, u.1, fun i ↦ (u.2 i).1),
        fun v ↦ (v.2.1, fun i ↦ (v.2.2 i, v.1 i)), fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
    rw [show (q.map fun u ↦ (fun i ↦ (u.2 i).2, u.1, fun i ↦ (u.2 i).1)) = q.map eW from rfl,
      pmfHInj q eW.injective, eKer μ qK q fun w z ↦ by simp [qK, PMF.ofFintype_apply, hq],
        Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [ent_prod_pi n (fun _ ↦ K w) (qK w) (fun _ ↦ rfl), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
  let eMT : (Fin n → M × T) ≃ (Fin n → M) × (Fin n → T) :=
    ⟨fun z ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2), fun p i ↦ (p.1 i, p.2 i),
      fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have hM_all : pmfH (q.map fun u ↦ (u.1, fun i ↦ (u.2 i).1)) = pmfH μ + (n : ℝ) * pmfH pM := by
    rw [eKer μ (fun _ ↦ qM) _ fun w r₀ ↦ ?_, ← Finset.sum_mul, pSum1R, one_mul,
      ent_prod_pi n (fun _ ↦ pM) qM (fun _ ↦ rfl), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [pMapPS q _ (w, r₀) w (fun _ _ h ↦ (Prod.mk.inj h).1.symm), ← eMT.symm.sum_comp,
      Fintype.sum_prod_type]
    simp only [eMT, Equiv.coe_fn_symm_mk]
    rw [Finset.sum_eq_single r₀
      (fun _ _ hm ↦ Finset.sum_eq_zero fun x _ ↦ ite_eq_right fun h ↦ hm (Prod.mk.inj h).2.symm)
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [↓reduceIte, hq, ← Finset.mul_sum, ← Fintype.prod_sum (f :=
      fun i t ↦ K w (r₀ i, t)), qM, PMF.ofFintype_apply, hKM]
  have hK_1 : pmfH (q1.map fun u ↦ (u.2.2, u.1, u.2.1)) =
      pmfH μ + ∑ w : W, (μ w).toReal * pmfH (K w) := by
    let e1 : W × M × T ≃ T × W × M := ⟨fun u ↦ (u.2.2, u.1, u.2.1), fun v ↦ (v.2.1, v.2.2, v.1),
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
    rw [show (q1.map fun u ↦ (u.2.2, u.1, u.2.1)) = q1.map e1 from rfl, pmfHInj q1 e1.injective,
      eKer μ K q1 hq1]
  have hM_1 : pmfH (q1.map fun u ↦ (u.1, u.2.1)) = pmfH μ + pmfH pM := by
    rw [eKer μ (fun _ ↦ pM) _ fun w m ↦ ?_, ← Finset.sum_mul, pSum1R, one_mul]
    rw [pMapPS q1 _ (w, m) w (fun _ _ h ↦ (Prod.mk.inj h).1.symm), Fintype.sum_prod_type]
    simp only [Prod.mk.injEq, true_and]
    rw [Finset.sum_eq_single m
      (fun _ _ hm' ↦ Finset.sum_eq_zero fun t _ ↦ ite_eq_right fun h ↦ hm' h.symm)
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    exact (Finset.sum_congr rfl fun t _ ↦ by rw [ite_eq_left rfl,
      hq1]).trans (by rw [← Finset.mul_sum, hKM])
  rw [hK_all, hM_all, hK_1, hM_1]; linarith

/-- Subadditivity of internal information cost across `2k + 1` independent copies. -/
theorem RandomizedProtocol.internalInfoCost_repeatMajority_le [Fintype X] [Fintype Y]
    (P : RandomizedProtocol X Y Bool) (k : ℕ) (μ : PMF (X × Y)) :
    (P.repeatMajority k).internalInfoCost μ ≤ (2 * k + 1 : ℝ) * P.internalInfoCost μ := by
  classical let n := 2 * k + 1
  let q : PMF ((X × Y) × (Fin n → P.Pub × P.Transcript)) :=
    PMF.ofFintype (fun u ↦ μ u.1 * ∏ i : Fin n, P.execPMF u.1.1 u.1.2 (u.2 i))
      (by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, ← Fintype.prod_sum,
        show ∀ xy : X × Y, (∏ _ : Fin n, ∑ mt,
          P.execPMF xy.1 xy.2 mt) = 1 from fun _ ↦ Finset.prod_eq_one fun _ _ ↦ pSum1 _,
        mul_one, pSum1])
  let q0 := q.map fun u ↦ (u.1.1, u.1.2, fun i ↦ (u.2 i).1, fun i ↦ (u.2 i).2)
  have hRep := ic_ofFintype_eqv (Z := Bool) (repPub P k)
    (fun t x ↦ repSide P k (fun s r h ↦ P.aliceStep s x r h) t)
    (fun t y ↦ repSide P k (fun s r h ↦ P.bobStep s y r h) t) (repOut P k) μ
    (q0.map fun w ↦ (w.1, w.2.1, w.2.2.1, repEmb P k w.2.2.2)) (Equiv.refl (Fin n → P.Pub))
    fun x y r₀ tr ↦ by
      rw [Equiv.refl_apply, repPub, PMF.ofFintype_apply, rep_prod_eq, PMF.map_comp]; dsimp only [q0,
        Function.comp_def]
      split_ifs with hex
      · rw [pMapU q _ (x, y, r₀, tr) ((x, y), fun i ↦ (r₀ i, hex.choose i))
          (by simp [← hex.choose_spec]) fun ⟨_, _⟩ h ↦ by
          rcases Prod.mk.inj h with ⟨hx, h2⟩; rcases Prod.mk.inj h2 with ⟨hy,
            h3⟩; rcases Prod.mk.inj h3 with ⟨hm, htr⟩
          exact Prod.ext (Prod.ext hx.symm hy.symm) (funext fun i ↦ Prod.ext (congrFun hm i).symm
            (congrFun (repEmb_inj P k (htr.symm.trans hex.choose_spec)) i))]; rfl
      · rw [mul_zero]
        exact (pMapZ q _ _ fun u h ↦ hex ⟨fun i ↦ (u.2 i).2,
          (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2⟩).symm
  let q1 := (P.jointPMF μ).map fun w ↦ ((w.1, w.2.1), (w.2.2.1, w.2.2.2))
  have hq1 xy mt : q1 (xy, mt) = μ xy * P.execPMF xy.1 xy.2 mt := by
    rw [pMapU (P.jointPMF μ) _ (xy, mt) (xy.1, xy.2, mt.1, mt.2) rfl
      (fun ⟨_,_,_,_⟩ h ↦ by cases h; rfl), jointPMF_apply]
  have h1 := subadd_cmi n μ (fun xy ↦ P.execPMF xy.1 xy.2) P.pubCoin (fun xy m₀ ↦
    sum_exec_tr P xy.1 xy.2 m₀) Prod.snd q q1 (fun _ ↦ rfl) hq1
  have h2 := subadd_cmi n μ (fun xy ↦ P.execPMF xy.1 xy.2) P.pubCoin (fun xy m₀ ↦
    sum_exec_tr P xy.1 xy.2 m₀) Prod.fst q q1 (fun _ ↦ rfl) hq1
  rw [repeatMajority, hRep, rIC_inj q0 (fun r ↦ r) (repEmb P k) (fun _ _ h ↦ h) (repEmb_inj P k),
    ic_eq_raw, rIC]
  dsimp only [q0, q1] at h1 h2 ⊢; simp only [PMF.map_comp, Function.comp_def] at h1 h2 ⊢
  rw [eInj q (fun u ↦ (u.1, fun i ↦ (u.2 i).1)) (fun v ↦ (v.1.1, v.1.2, v.2))
      (fun ⟨⟨_,_⟩,_⟩ ⟨⟨_,_⟩,_⟩ h ↦ by cases h; rfl),
    eInj q (fun u ↦ (fun i ↦ (u.2 i).2, u.1, fun i ↦ (u.2 i).1))
      (fun v ↦ (v.1, v.2.1.1, v.2.1.2, v.2.2)) (fun ⟨_,⟨_,_⟩,_⟩ ⟨_,⟨_,_⟩,_⟩ h ↦ by cases h; rfl)]
  rw [eInj (P.jointPMF μ) (fun w ↦ (w.2.2.2, w.1, w.2.1, w.2.2.1))
      (fun v ↦ (v.1, (v.2.1, v.2.2.1), v.2.2.2)) (fun ⟨_, _, _, _⟩ ⟨_, _, _,
        _⟩ h ↦ by cases h; rfl),
    eInj (P.jointPMF μ) (fun w ↦ (w.1, w.2.1, w.2.2.1)) (fun v ↦ ((v.1, v.2.1), v.2.2)) (fun ⟨_, _,
      _⟩ ⟨_, _, _⟩ h ↦ by cases h; rfl)]
    at h1 h2
  rw [rIC]
  refine (mul_le_mul_of_nonneg_left ((add_le_add h1 h2).trans_eq (mul_add (n : ℝ) _ _).symm)
    (inv_nonneg.2 (Real.log_nonneg (by norm_num)))).trans_eq ?_
  push_cast [n]; ring

private lemma ic_rep_mul [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (g : X × Y → Bool)
    (k : ℕ) {ε ε' : ℝ} (hε₀ : 0 ≤ ε) (hε_half : ε ≤ 1 / 2) (hpow : (4 * ε * (1 - ε)) ^ k ≤ ε') :
    infoComplexity g ε' ≤ (2 * k + 1 : ℝ) * infoComplexity g ε := by
  have hk : (0 : ℝ) < 2 * k + 1 := by positivity
  rw [← div_le_iff₀' hk]
  refine le_csInf ⟨_, inRev g, fun x y ↦ by rw [inputErr_rev]; exact hε₀, rfl⟩ ?_
  rintro c ⟨P, herr, rfl⟩; rw [div_le_iff₀' hk]
  refine (infoComplexity_le_of_inputError_le (P := P.repeatMajority k) fun x y ↦
    (P.inputError_repeatMajority_le k g x y (herr x y) hε_half).trans hpow).trans ?_
  exact worstCaseInfoCost_le _ fun μ ↦
    (P.internalInfoCost_repeatMajority_le k μ).trans
      (mul_le_mul_of_nonneg_left (internalInfoCost_le_worstCaseInfoCost P μ) hk.le)

/-- Constant-factor error reduction for Boolean functions: for every $0 < \varepsilon'$ and
$0 \le \varepsilon < 1/2$, there exists $T \in \mathbb{N}$ independent of the domains and function
$g : X \times Y \to \mathrm{Bool}$ such that
$\mathrm{IC}(g, \varepsilon') \le T \cdot \mathrm{IC}(g, \varepsilon)$. -/
theorem exists_nat_infoComplexity_le_mul_of_lt_half {ε' ε : ℝ} (hε' : 0 < ε') (hε₀ : 0 ≤ ε)
    (hε : ε < 1 / 2) :
    ∃ T : ℕ, ∀ {X : Type u} {Y : Type v} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
      (g : X × Y → Bool), infoComplexity g ε' ≤ (T : ℝ) * infoComplexity g ε := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε'
    (by nlinarith [sq_nonneg (1 - 2 * ε)] : 4 * ε * (1 - ε) < 1)
  exact ⟨2 * k + 1, fun g ↦ by push_cast; exact ic_rep_mul g k hε₀ hε.le hk.le⟩

/-- Quantitative logarithmic error-reduction bound: for $0 < \varepsilon' < \varepsilon < 1/5$,
$\mathrm{IC}(g, \varepsilon') \le C \frac{\log(1/\varepsilon')}{\log(1/\varepsilon)}
\mathrm{IC}(g, \varepsilon)$. -/
theorem infoComplexity_le_mul_of_lt :
    ∃ C > 0, ∀ {X : Type u} {Y : Type v} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
      (g : X × Y → Bool) {ε' ε : ℝ}, 0 < ε' → ε' < ε → ε < 1 / 5 →
      infoComplexity g ε' ≤ C * (Real.log (1 / ε') / Real.log (1 / ε)) * infoComplexity g ε := by
  let c := 1 - Real.log 4 / Real.log 5
  have hc₀ : 0 < c := by
    rw [sub_pos, div_lt_one (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  refine ⟨3 / c + 3, by positivity, fun {X} {Y} _ _ _ _ g {ε' ε} hε' hε'ε hε_ub ↦ ?_⟩
  have hεp : 0 < ε := hε'.trans hε'ε
  let L1 := Real.log (1 / ε'); let L2 := Real.log (1 / ε); let L3 :=
    Real.log (1 / (4 * ε)); let k := ⌈L1 / L3⌉₊
  have hlε : Real.log 5 < L2 := Real.log_lt_log (by norm_num) (by rw [lt_div_iff₀ hεp]; linarith)
  have hl4 : 0 < L3 := Real.log_pos (by rw [lt_div_iff₀ (by positivity)]; linarith)
  have hlε' : L2 < L1 := Real.log_lt_log (by positivity) (one_div_lt_one_div_of_lt hε' hε'ε)
  have hlεp : 0 < L2 := (Real.log_pos (by norm_num)).trans hlε
  have hk_l : (k : ℝ) < L1 / L3 + 1 := Nat.ceil_lt_add_one (div_nonneg (hlεp.trans hlε').le hl4.le)
  have hrel : c * L2 ≤ L3 := by
    dsimp only [c, L2, L3]
    rw [show (1 / (4 * ε) : ℝ) = (1 / ε) / 4 by ring,
      Real.log_div (one_div_pos.2 hεp).ne' (by norm_num), sub_mul, one_mul, div_mul_eq_mul_div,
      sub_le_sub_iff_left, le_div_iff₀ (Real.log_pos (by norm_num))]
    exact mul_le_mul_of_nonneg_left hlε.le (Real.log_nonneg (by norm_num))
  have hdl : L1 / L3 ≤ (1 / c) * (L1 / L2) := by
    rw [one_div_mul_eq_div, div_div, mul_comm L2 _, div_le_div_iff₀ hl4 (mul_pos hc₀ hlεp)]
    exact mul_le_mul_of_nonneg_left hrel (hlεp.trans hlε').le
  have hk1 : (1 : ℝ) ≤ k := by
    have h1 : 1 ≤ L1 / L3 := (le_div_iff₀ hl4).2 <| (one_mul L3).symm ▸
      (Real.log_lt_log (by positivity) (one_div_lt_one_div_of_lt (by positivity)
        (by linarith))).le.trans hlε'.le
    linarith [Nat.le_ceil (L1 / L3)]
  have h2k : (2 * k + 1 : ℝ) ≤ (3 / c + 3) * (L1 / L2) := by
    have hratio : 1 < L1 / L2 := (one_lt_div hlεp).2 hlε'
    calc (2 * k + 1 : ℝ) ≤ 3 * (k : ℝ) := by linarith
      _ ≤ 3 * (L1 / L3 + 1) := by linarith
      _ ≤ 3 * ((1 / c) * (L1 / L2) + (L1 / L2)) := by linarith
      _ = _ := by ring
  have hpow : (4 * ε * (1 - ε)) ^ k ≤ ε' := by
    refine (pow_le_pow_left₀ (by nlinarith) (by nlinarith : 4 * ε * (1 - ε) ≤ 4 * ε) k).trans ?_
    have hi : 1 / ε' ≤ (1 / (4 * ε)) ^ k := by
      rw [← Real.log_le_log_iff (one_div_pos.2 hε') (pow_pos (one_div_pos.2 (by positivity)) k),
        Real.log_pow]
      exact (div_le_iff₀ hl4).1 (Nat.le_ceil _)
    rw [one_div_pow] at hi; exact (one_div_le_one_div hε' (pow_pos (by positivity) k)).1 hi
  exact (ic_rep_mul g k hεp.le (by linarith) hpow).trans
    (mul_le_mul_of_nonneg_right h2k (infoComplexity_nonneg g ε))

/-- Zero-cost threshold: at error $\varepsilon \ge 1/2$, any Boolean function has zero interactive
information complexity (achieved by a 0-round random-coin guess). -/
theorem infoComplexity_eq_zero_of_half_le [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (g : X × Y → Bool) {ε : ℝ} (hε : 1 / 2 ≤ ε) : infoComplexity g ε = 0 := by
  let P0 : RandomizedProtocol X Y Bool :=
    { rounds := 0, pubCard := 1, msgCard := fun t ↦ Fin.elim0 t,
      pubCoin := Cslib.Probability.PMF.uniformOfFintype _,
      aliceStep := fun t ↦ Fin.elim0 t, bobStep := fun t ↦ Fin.elim0 t,
      out := fun m₀ _ ↦ decide (m₀ = 0) }
  refine le_antisymm ((infoComplexity_le_of_inputError_le (P := P0) fun x y ↦ ?_).trans
    (worstCaseInfoCost_le P0 fun μ ↦ by rw [P0.internalInfoCost_zero_rounds rfl μ]))
    (infoComplexity_nonneg g ε)
  rw [P0.inputError_def, Fintype.sum_prod_type, Fin.sum_univ_two]; let tr0 : P0.Transcript :=
    fun t ↦ Fin.elim0 t
  have hu : Finset.univ = ({tr0} : Finset P0.Transcript) := by
    ext tr; simp only [Finset.mem_univ, Finset.mem_singleton,
      true_iff]; exact funext fun t ↦ Fin.elim0 t
  have he m₀ : P0.execPMF x y (m₀, tr0) = 1 / 2 := by
    rw [P0.execPMF_apply, Finset.univ_eq_empty_iff.2 ⟨Fin.elim0⟩, Finset.prod_empty, mul_one]
    simp [P0, Cslib.Probability.PMF.uniformOfFintype_apply, one_div]
  simp_rw [hu, Finset.sum_singleton, he]
  change @ite ℝ (decide ((0 : P0.Pub) = 0) ≠ g (x, y)) _ _ _ +
    @ite ℝ (decide ((1 : P0.Pub) = 0) ≠ g (x, y)) _ _ _ ≤ ε
  cases g (x, y) <;> norm_num at hε ⊢ <;> linarith

/-- Two-bit Boolean exclusive-or $\mathrm{XOR}(x, y) = x \oplus y$. -/
@[expose] def bxor (xy : Bool × Bool) : Bool := xor xy.1 xy.2

@[simp] theorem bxor_apply (xy : Bool × Bool) : bxor xy = xor xy.1 xy.2 := rfl

private def unif4 : PMF (Bool × Bool) := PMF.ofFintype (fun _ : Bool × Bool ↦ (4 : ℝ≥0∞)⁻¹) (by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

private lemma cEntP_bool_le_binEntropy {Ω : Type*} [Fintype Ω] (p : PMF Ω) (U V : Ω → Bool) :
    cEntP p U V ≤ Real.binEntropy (∑ w : Ω, if U w ≠ V w then (p w).toReal else 0) := by
  classical let E : Ω → Bool := fun w ↦ decide (U w ≠ V w)
  have hbi : ∀ w, U w = xor (V w) (E w) := fun w ↦ by dsimp [E]; cases U w <;> cases V w <;> decide
  have hmap : cEntP p U V = cEntP p E V := by
    rw [← pmf_cEntP, ← pmf_cEntP]; congr 1
    let e : Bool × Bool ≃ Bool × Bool := ⟨fun ab ↦ (xor ab.2 ab.1, ab.2),
      fun ab ↦ (xor ab.2 ab.1, ab.2), fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl,
      fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl⟩
    rw [show (p.map fun w ↦ (U w, V w)) = (p.map fun w ↦ (E w, V w)).map e by
      rw [PMF.map_comp]; congr 1; funext w; exact Prod.ext (hbi w) rfl, pmfHInj _ e.injective]
  have hle : cEntP p E V ≤ pmfH (p.map E) := by
    have h := Cslib.Probability.PMF.conditionalEntropy_map_fst_ge
      (p.map fun w ↦ (V w, E w)) (fun _ ↦ ())
    simp only [PMF.map_comp, Function.comp_def] at h
    have h0 : Cslib.Probability.PMF.conditionalEntropy (p.map fun w ↦ ((), E w)) =
        Cslib.Probability.PMF.entropy (p.map E) := by
      rw [Cslib.Probability.PMF.conditionalEntropy, PMF.map_comp]
      have h1 : (p.map fun w ↦ ((), E w)) = (p.map E).map fun e ↦ ((), e) := by
        rw [PMF.map_comp]; rfl
      have h2 : p.map (Prod.fst ∘ fun w ↦ ((), E w)) = PMF.pure () := by
        ext ⟨⟩; rw [PMF.map_apply, PMF.pure_apply_self,
          ← p.tsum_coe]; exact tsum_congr fun _ ↦ by simp
      rw [h1, Cslib.Probability.PMF.entropy_map_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), h2,
        Cslib.Probability.PMF.entropy_pure, sub_zero]
    rw [h0] at h; exact mul_le_mul_of_nonneg_right h (Real.log_nonneg (by norm_num))
  have hE : pmfH (p.map E) = Real.binEntropy (∑ w : Ω, if U w ≠ V w then (p w).toReal else 0) := by
    have hpt : (p.map E true).toReal = ∑ w : Ω, if U w ≠ V w then (p w).toReal else 0 := by
      rw [pMapS, ENNReal.toReal_sum fun _ _ ↦ by
        split_ifs <;> [exact p.apply_ne_top _; exact ENNReal.zero_ne_top]]
      exact Finset.sum_congr rfl fun w _ ↦ by dsimp [E]; by_cases h : U w ≠ V w <;> simp [h]
    have hpf : (p.map E false).toReal = 1 - (p.map E true).toReal := by
      have hsum := pSum1R (p.map E); rw [Fintype.sum_bool] at hsum; linarith
    rw [pmfHD, Fintype.sum_bool, hpf, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, hpt]
  exact hmap.le.trans (hle.trans_eq hE)

/-- Fano-type distributional information complexity lower bound for binary XOR under the uniform
input distribution on $\mathrm{Bool} \times \mathrm{Bool}$. -/
theorem distInfoComplexity_bxor_uniform_ge {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 2) :
    2 - 2 * (Real.binEntropy δ / Real.log 2) ≤
      distInfoComplexity bxor (Cslib.Probability.PMF.uniformOfFintype (Bool × Bool)) δ := by
  classical
  have hunif : unif4 = Cslib.Probability.PMF.uniformOfFintype (Bool × Bool) := PMF.ext fun xy ↦ by
    simp [unif4, PMF.ofFintype_apply, Cslib.Probability.PMF.uniformOfFintype_apply]
  have hmu : pmfH unif4 = 2 * Real.log 2 := by
    rw [hunif, pmfH_uniform, Fintype.card_prod, Fintype.card_bool,
      show ((2 * 2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hbool : pmfH (Cslib.Probability.PMF.uniformOfFintype Bool) = Real.log 2 := by
    rw [pmfH_uniform, Fintype.card_bool]; norm_num
  rw [← hunif]
  refine le_csInf ⟨_, inRev bxor, by rw [distErr_rev]; exact hδ₀, rfl⟩ ?_
  rintro c ⟨P, herr, rfl⟩; set J := P.jointPMF unif4
  have herr_eq : (∑ w : Bool × Bool × P.Pub × P.Transcript,
      if bxor (w.1, w.2.1) ≠ P.out w.2.2.1 w.2.2.2 then (J w).toReal else 0) =
      P.distError bxor unif4 := by
    rw [P.distError_eq_sum_jointPMF]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases h : bxor (w.1, w.2.1) = P.out w.2.2.1 w.2.2.2
    · rw [ite_eq_right (not_not.2 h), ite_eq_right (not_not.2 h.symm)]
    · rw [ite_eq_left h, ite_eq_left (Ne.symm h)]
  have hpart (fB : Bool × Bool → Bool) (inv : Bool × Bool → Bool × Bool)
      (hinv : ∀ xy, inv (bxor xy, fB xy) = xy) :
      (pmfH (J.map fun w ↦ (w.1, w.2.1, w.2.2.1)) -
        pmfH (J.map fun w ↦ (fB (w.1, w.2.1), w.2.2.1)) = Real.log 2) ∧
      (pmfH (J.map fun w ↦ (w.2.2.2, w.1, w.2.1, w.2.2.1)) -
        pmfH (J.map fun w ↦ (w.2.2.2, fB (w.1, w.2.1), w.2.2.1)) ≤ Real.binEntropy δ) := by
    have hinj := iInv (fun xy ↦ (bxor xy, fB xy)) inv hinv
    have hK2 := eKer (Cslib.Probability.PMF.uniformOfFintype Bool) (fun _ ↦ P.pubCoin)
        (J.map fun w ↦ (fB (w.1, w.2.1), w.2.2.1)) fun b m₀ ↦ by
      rw [show (J.map fun w ↦ (fB (w.1, w.2.1), w.2.2.1)) = (J.map fun w ↦ (w.1, w.2.1,
        w.2.2.1)).map fun v ↦ (fB (v.1, v.2.1), v.2.2) from by rw [PMF.map_comp]; rfl, pMapS,
          Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hsum : (∑ x : Bool, ∑ y : Bool, ∑ m' : P.Pub,
          @ite ℝ≥0∞ ((b, m₀) = (fB (x, y), m')) (Classical.propDecidable _)
          ((J.map fun w ↦ (w.1, w.2.1, w.2.2.1)) (x, y, m')) 0) =
          ∑ xy : Bool × Bool, if fB xy = b then (4 : ℝ≥0∞)⁻¹ * P.pubCoin m₀ else 0 := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
          rw [Finset.sum_eq_single m₀ (fun m' _ hm ↦ by simp [hm.symm])
            (fun h ↦ (h (Finset.mem_univ _)).elim), joint_map_xym₀]
          by_cases hb : fB (x, y) = b
          · rw [ite_eq_left (by simp [hb]), ite_eq_left hb]; simp [unif4, PMF.ofFintype_apply]
          · rw [ite_eq_right (by simp [Ne.symm hb]), ite_eq_right hb]
      have hfib : (∑ xy : Bool × Bool, if fB xy = b then (4 : ℝ≥0∞)⁻¹ * P.pubCoin m₀ else 0) =
          2 * ((4 : ℝ≥0∞)⁻¹ * P.pubCoin m₀) :=
        (((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp⟩).sum_comp
          fun ab : Bool × Bool ↦ if ab.2 = b then (4 : ℝ≥0∞)⁻¹ * P.pubCoin m₀ else 0).trans
          (by cases b <;> simp [Fintype.sum_prod_type, two_mul])
      rw [hsum, hfib, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, ← mul_assoc]
      congr 1; rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]; norm_num
    simp_rw [← Finset.sum_mul, pSum1R, one_mul] at hK2
    refine ⟨by rw [ent_joint_xym₀ P unif4, hK2, hmu, hbool]; ring, ?_⟩
    have he := pmf_cEntP J (fun w ↦ bxor (w.1, w.2.1)) (fun w ↦ (fB (w.1, w.2.1), w.2.2.1, w.2.2.2))
    rw [eInj J (fun w ↦ (w.2.2.2, w.1, w.2.1, w.2.2.1))
        (fun v ↦ (bxor (v.2.1, v.2.2.1), fB (v.2.1, v.2.2.1), v.2.2.2, v.1))
        (iInv _ (fun v ↦ (v.2.2.2, (inv (v.1, v.2.1)).1, (inv (v.1, v.2.1)).2, v.2.2.1))
          fun ⟨_,_,_,_⟩ ↦ by simp [-bxor_apply, hinv]),
      ← eInj J (fun w ↦ (fB (w.1, w.2.1), w.2.2.1, w.2.2.2)) (fun v ↦ (v.2.2, v.1, v.2.1)) (fun ⟨_,
        _, _⟩ ⟨_, _, _⟩ h ↦ by cases h; rfl)]
      at he
    have hdp1 := cEntP_le_comp_right J (fun w ↦ bxor (w.1, w.2.1))
      (fun w ↦ (fB (w.1, w.2.1), w.2.2.1, w.2.2.2)) (fun v ↦ (v.1, P.out v.2.1 v.2.2))
    have hdp2 := cEntP_prod_right_le J (fun w ↦ bxor (w.1, w.2.1))
      (fun w ↦ fB (w.1, w.2.1)) (fun w ↦ P.out w.2.2.1 w.2.2.2)
    have hbin := cEntP_bool_le_binEntropy J (fun w ↦ bxor (w.1, w.2.1))
      (fun w ↦ P.out w.2.2.1 w.2.2.2)
    rw [herr_eq] at hbin
    have hδ₁' : δ ≤ 2⁻¹ := by norm_num at hδ₁ ⊢; exact hδ₁
    exact he.le.trans (hdp1.trans (hdp2.trans (hbin.trans
      (Real.binEntropy_strictMonoOn.monotoneOn ⟨P.distError_nonneg bxor unif4,
        herr.trans hδ₁'⟩ ⟨hδ₀, hδ₁'⟩ herr))))
  have hS := hpart Prod.snd (fun uv ↦ (bxor uv, uv.2)) fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl
  have hF := hpart Prod.fst (fun uv ↦ (uv.2, bxor uv)) fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl
  rw [ic_eq_raw P unif4, rIC, show P.jointPMF unif4 = J from rfl]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc 2 - 2 * (Real.binEntropy δ / Real.log 2)
      = (Real.log 2)⁻¹ * (2 * Real.log 2 - 2 * Real.binEntropy δ) := by have := hlog.ne'; field_simp
    _ ≤ (Real.log 2)⁻¹ * _ :=
      mul_le_mul_of_nonneg_left (by linarith [hS.1, hS.2, hF.1, hF.2]) (inv_nonneg.2 hlog.le)
end BoostingAndLowerBounds

end

end PaperLib.CommunicationComplexity
