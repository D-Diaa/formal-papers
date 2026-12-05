module

public import PaperLib.Computability.CommunicationComplexity.RandomizedProtocol

import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.MutualInformation
import Mathlib.Topology.Sion
import Mathlib.Algebra.BigOperators.Fin

/-!
# Protocol Multiplexing, Prior Concavity, and Braverman's Minimax Theorem

Convex multiplexing of public-coin randomized interactive protocols, prior concavity of internal
information cost, and Braverman's minimax theorem relating worst-case and max-distributional
interactive information complexity (Braverman 2015; Rao--Yehudayoff 2020).

## Main definitions

- `PaperLib.CommunicationComplexity.RandomizedProtocol.mux`: convex multiplexing of protocols.

## Main results

- `PaperLib.CommunicationComplexity.RandomizedProtocol.inputError_mux`,
  `PaperLib.CommunicationComplexity.RandomizedProtocol.internalInfoCost_mux`: linearity of error
  and internal information cost under convex multiplexing.
- `PaperLib.CommunicationComplexity.infoComplexity_le_div_maxDistInfoComplexity`: Braverman's
  minimax theorem
  $\mathrm{IC}(f, \varepsilon / \alpha) \le \mathrm{IC}_D(f, \varepsilon) / (1 - \alpha)$.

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

private lemma pmfHInjOn {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) {f : α → β}
    (hf : Set.InjOn f p.support) : pmfH (p.map f) = pmfH p := by
  rw [pmfH, pmfH, Cslib.Probability.PMF.entropy_map_of_injOn p hf]

public section
section PMFHelpers
private def eFin (α : Type*) [Fintype α] [Nonempty α] : α ≃ Fin (Fintype.card α - 1 + 1) :=
  (Fintype.equivFin α).trans (finCongr (Nat.sub_add_cancel Fintype.card_pos).symm)

private lemma pSum1 {α : Type*} [Fintype α] (p : PMF α) : ∑ a : α, p a = 1 := by
  simpa [tsum_fintype] using p.tsum_coe

private lemma pSum1R {α : Type*} [Fintype α] (p : PMF α) : ∑ a : α, ENNReal.toReal (p a) = 1 := by
  rw [← ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top a, pSum1, ENNReal.toReal_one]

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

private lemma eInj {Ω A B : Type*} [Fintype A] [Fintype B] (p : PMF Ω) (f : Ω → A) (g : A → B)
    (hg : Function.Injective g) : pmfH (p.map fun w ↦ g (f w)) = pmfH (p.map f) := by
  rw [show (fun w ↦ g (f w)) = g ∘ f from rfl, ← PMF.map_comp, pmfHInj _ hg]

private lemma eKer {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (K : α → PMF β)
    (q : PMF (α × β)) (hq : ∀ a b, q (a, b) = p a * K a b) :
    pmfH q = pmfH p + ∑ a : α, ENNReal.toReal (p a) * pmfH (K a) := by
  rw [pmfHD, pmfHD, Fintype.sum_prod_type]
  simp_rw [hq, ENNReal.toReal_mul, Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, pSum1R, one_mul, ← pmfHD]

private lemma ent_sigma {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, Fintype (β i)] (w : ι → ℝ)
    (hw₀ : ∀ i, 0 ≤ w i) (K : ∀ i, PMF (β i)) (q : PMF (Σ i, β i))
    (hq : ∀ i b, q ⟨i, b⟩ = ENNReal.ofReal (w i) * K i b) :
    pmfH q = (∑ i : ι, Real.negMulLog (w i)) + ∑ i : ι, w i * pmfH (K i) := by
  rw [pmfHD, Fintype.sum_sigma]
  simp_rw [fun i ↦ show ∑ b : β i, Real.negMulLog (ENNReal.toReal (q ⟨i, b⟩)) =
    Real.negMulLog (w i) + w i * pmfH (K i) by
    simp_rw [hq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw₀ i), Real.negMulLog_mul,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, pSum1R, one_mul,
      ← pmfHD], Finset.sum_add_distrib]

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

private lemma joint_condEnt_exec [Fintype X] [Fintype Y] (P : RandomizedProtocol X Y Z)
    (μ : PMF (X × Y)) :
    pmfH ((P.jointPMF μ).map fun w ↦ (w.2.2.2, w.1, w.2.1, w.2.2.1)) -
        pmfH ((P.jointPMF μ).map fun w ↦ (w.1, w.2.1, w.2.2.1)) =
      ∑ xy : X × Y, (μ xy).toReal * (pmfH (P.execPMF xy.1 xy.2) - pmfH P.pubCoin) := by
  let e1 : (X × Y × P.Pub × P.Transcript) ≃ ((X × Y) × (P.Pub × P.Transcript)) :=
    ⟨fun w ↦ ((w.1, w.2.1), (w.2.2.1, w.2.2.2)), fun v ↦ (v.1.1, v.1.2, v.2.1, v.2.2),
        fun ⟨_,_,_,_⟩ ↦ rfl, fun ⟨⟨_,_⟩,⟨_,_⟩⟩ ↦ rfl⟩
  have hH1 : pmfH ((P.jointPMF μ).map fun w ↦ (w.2.2.2, w.1, w.2.1, w.2.2.1)) =
      pmfH μ + ∑ xy : X × Y, (μ xy).toReal * pmfH (P.execPMF xy.1 xy.2) := by
    have hJ4 : pmfH ((P.jointPMF μ).map fun w ↦ (w.2.2.2, w.1, w.2.1, w.2.2.1)) =
        pmfH (P.jointPMF μ) :=
      pmfHInj (P.jointPMF μ) (f :=
        fun w ↦ (w.2.2.2, w.1, w.2.1, w.2.2.1)) (fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h ↦ by cases h; rfl)
    rw [hJ4, ← pmfHInj (P.jointPMF μ) e1.injective]
    exact eKer μ (fun xy ↦ P.execPMF xy.1 xy.2) ((P.jointPMF μ).map e1)
      fun ⟨_, _⟩ ⟨_, _⟩ ↦ by rw [pMapE]; rfl
  rw [hH1, ent_joint_xym₀]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, pSum1R,
    one_mul]; ring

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

/-! ### Protocol Multiplexing, Prior Concavity, and Braverman's Minimax Theorem -/
section Minimax
open RandomizedProtocol
variable {X : Type u} {Y : Type v} {Z : Type w}
@[reducible] private def muxR {N : ℕ} (Ps : Fin N → RandomizedProtocol X Y Z) : ℕ :=
  Finset.univ.sup fun j ↦ (Ps j).rounds

@[reducible] private def muxMC {N : ℕ} (Ps : Fin N → RandomizedProtocol X Y Z)
    (t : Fin (muxR Ps)) : ℕ :=
  Finset.univ.sup fun j ↦ if h : t.1 < (Ps j).rounds then (Ps j).msgCard ⟨t.1, h⟩ else 0

private lemma le_muxR {N : ℕ} (Ps : Fin N → RandomizedProtocol X Y Z) (j : Fin N) :
    (Ps j).rounds ≤ muxR Ps := Finset.le_sup (f := fun i ↦ (Ps i).rounds) (Finset.mem_univ j)

private lemma le_muxMC {N : ℕ} (Ps : Fin N → RandomizedProtocol X Y Z) (j : Fin N)
    (t : Fin (muxR Ps)) (ht : t.1 < (Ps j).rounds) : (Ps j).msgCard ⟨t.1, ht⟩ ≤ muxMC Ps t :=
  (by simp [ht] : (Ps j).msgCard ⟨t.1, ht⟩ ≤ _).trans
    (Finset.le_sup (f := fun i ↦ if h : t.1 < (Ps i).rounds then (Ps i).msgCard ⟨t.1, h⟩ else 0)
      (Finset.mem_univ j))

private def muxTr {N : ℕ} (Ps : Fin N → RandomizedProtocol X Y Z) (j : Fin N)
    (tr : (Ps j).Transcript) : ∀ t : Fin (muxR Ps), Fin (muxMC Ps t + 1) := fun t ↦
  if ht : t.1 < (Ps j).rounds then
    Fin.castLE (Nat.succ_le_succ (le_muxMC Ps j t ht)) (tr ⟨t.1, ht⟩) else 0

private def muxExtr {N : ℕ} (Ps : Fin N → RandomizedProtocol X Y Z) (j : Fin N)
    (tr : ∀ t : Fin (muxR Ps), Fin (muxMC Ps t + 1)) : (Ps j).Transcript := fun t ↦
  if hm : (tr ⟨t.1, t.2.trans_le (le_muxR Ps j)⟩).1 < (Ps j).msgCard t + 1 then ⟨_, hm⟩ else 0

private lemma muxExtr_muxTr {N : ℕ} (Ps : Fin N → RandomizedProtocol X Y Z) (j : Fin N)
    (tr : (Ps j).Transcript) : muxExtr Ps j (muxTr Ps j tr) = tr := funext fun t ↦
  Fin.ext (by simp [muxExtr, muxTr, t.2, Nat.lt_succ_iff.1 (tr t).2])

private lemma muxTr_inj {N : ℕ} (Ps : Fin N → RandomizedProtocol X Y Z) (j : Fin N) :
    Function.Injective (muxTr Ps j) := iInv (muxTr Ps j) (muxExtr Ps j) (muxExtr_muxTr Ps j)

private lemma castLE_pmf {a b : ℕ} (hab : a ≤ b) (p : PMF (Fin a)) (m : Fin b) :
    p.map (Fin.castLE hab) m = if hm : m.1 < a then p ⟨m.1, hm⟩ else 0 := by
  classical rw [PMF.map_apply]; split_ifs with hm
  · rw [tsum_eq_single ⟨m.1, hm⟩]; · simp
    · exact fun _ hk ↦ by simp [show m ≠ Fin.castLE hab _ from fun he ↦
        hk (Fin.ext (congrArg Fin.val he).symm)]
  · rw [tsum_fintype, Finset.sum_eq_zero fun k _ ↦ by simp [show m ≠ Fin.castLE hab k from
      fun he ↦ hm (by rw [congrArg Fin.val he]; exact k.2)]]

private lemma sum_sigma_ofReal_mul {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (w : ι → ℝ) (hw₀ : ∀ j, 0 ≤ w j) (hw₁ : ∑ j, w j = 1) (K : ∀ i, PMF (α i)) :
    ∑ s : (Σ j, α j), ENNReal.ofReal (w s.1) * K s.1 s.2 = 1 := by
  rw [Fintype.sum_sigma, Finset.sum_congr rfl fun j _ ↦ (show (∑ y : α j,
    ENNReal.ofReal (w j) * K j y) = ENNReal.ofReal (w j) by
      rw [← Finset.mul_sum, pSum1, mul_one]),
    ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hw₀ j), hw₁, ENNReal.ofReal_one]

private def muxPub {N : ℕ} (w : Fin N → ℝ) (hw₀ : ∀ j, 0 ≤ w j) (hw₁ : ∑ j, w j = 1)
    (Ps : Fin N → RandomizedProtocol X Y Z) : PMF (Σ j : Fin N, (Ps j).Pub) :=
  PMF.ofFintype (fun jm ↦ ENNReal.ofReal (w jm.1) * (Ps jm.1).pubCoin jm.2)
    (sum_sigma_ofReal_mul w hw₀ hw₁ fun j ↦ (Ps j).pubCoin)

private def muxStep {N : ℕ} (Ps : Fin N → RandomizedProtocol X Y Z)
    (fn : ∀ (j : Fin N) (t : Fin (Ps j).rounds), (Ps j).Pub →
      (∀ s : Fin t.1, (Ps j).Msg ⟨s.1, s.2.trans t.2⟩) → PMF ((Ps j).Msg t))
    (t : Fin (muxR Ps)) (jm : Σ j : Fin N, (Ps j).Pub)
    (h : ∀ s : Fin t.1, Fin (muxMC Ps ⟨s.1, s.2.trans t.2⟩ + 1)) : PMF (Fin (muxMC Ps t + 1)) :=
  if ht : t.1 < (Ps jm.1).rounds then
    (fn jm.1 ⟨t.1, ht⟩ jm.2 fun s ↦ if hm : (h s).1 < (Ps jm.1).msgCard ⟨s.1, s.2.trans ht⟩ + 1
      then ⟨_, hm⟩ else 0).map (Fin.castLE (Nat.succ_le_succ (le_muxMC Ps jm.1 t ht)))
  else PMF.pure 0

/-- Convex mixture (multiplexing) of protocols `Ps` weighted by `w` (`w j ≥ 0`, `∑ j, w j = 1`). -/
def RandomizedProtocol.mux {N : ℕ} [NeZero N] (w : Fin N → ℝ) (hw₀ : ∀ j, 0 ≤ w j)
    (hw₁ : ∑ j, w j = 1) (Ps : Fin N → RandomizedProtocol X Y Z) : RandomizedProtocol X Y Z :=
  let _ : Nonempty (Σ j : Fin N, (Ps j).Pub) := ⟨⟨0, 0⟩⟩
  ofFintype (R₀ := Σ j : Fin N, (Ps j).Pub) (r := muxR Ps) (Ω := fun t ↦ Fin (muxMC Ps t + 1))
    (muxPub w hw₀ hw₁ Ps) (fun t x ↦ muxStep Ps (fun j s m h ↦ (Ps j).aliceStep s x m h) t)
    (fun t y ↦ muxStep Ps (fun j s m h ↦ (Ps j).bobStep s y m h) t)
    (fun jm tr ↦ (Ps jm.1).out jm.2 (muxExtr Ps jm.1 tr))

private lemma mux_prod_eq {N : ℕ} (Ps : Fin N → RandomizedProtocol X Y Z) (x : X) (y : Y)
    (j : Fin N) (m₀ : (Ps j).Pub) (tr : ∀ t : Fin (muxR Ps), Fin (muxMC Ps t + 1)) :
    (∏ t : Fin (muxR Ps),
      if Even t.1 then muxStep Ps (fun i s m h ↦ (Ps i).aliceStep s x m h) t ⟨j, m₀⟩
        (fun s ↦ tr ⟨s.1, s.2.trans t.2⟩) (tr t)
      else muxStep Ps (fun i s m h ↦ (Ps i).bobStep s y m h) t ⟨j, m₀⟩
        (fun s ↦ tr ⟨s.1, s.2.trans t.2⟩) (tr t)) =
      @dite ℝ≥0∞ (∃ tr' : (Ps j).Transcript, tr = muxTr Ps j tr') (Classical.propDecidable _)
        (fun h ↦ ∏ t : Fin (Ps j).rounds, (Ps j).stepPMF x y m₀ t
          (fun s ↦ h.choose ⟨s.1, s.2.trans t.2⟩) (h.choose t)) (fun _ ↦ 0) := by
  classical
  let term (t : Fin (muxR Ps)) : ℝ≥0∞ := if ht : t.1 < (Ps j).rounds then
    if hm : (tr t).1 < (Ps j).msgCard ⟨t.1, ht⟩ + 1 then (Ps j).stepPMF x y m₀ ⟨t.1, ht⟩
      (fun s ↦ muxExtr Ps j tr ⟨s.1, s.2.trans ht⟩) ⟨(tr t).1, hm⟩ else 0
    else if tr t = 0 then 1 else 0
  have hprod : (∏ t, if Even t.1 then muxStep Ps (fun i s m h ↦ (Ps i).aliceStep s x m h) t
      ⟨j, m₀⟩ (fun s ↦ tr ⟨s.1, s.2.trans t.2⟩) (tr t)
      else muxStep Ps (fun i s m h ↦ (Ps i).bobStep s y m h) t ⟨j, m₀⟩
        (fun s ↦ tr ⟨s.1, s.2.trans t.2⟩) (tr t)) = ∏ t, term t :=
          Finset.prod_congr rfl fun t _ ↦ by
    dsimp only [term, muxStep, muxExtr]
    by_cases he : Even t.1 <;> by_cases ht : t.1 < (Ps j).rounds
    · rw [ite_eq_left he, dite_eq_left ht, dite_eq_left ht, castLE_pmf,
      (Ps j).stepPMF_of_even _ _ _ he]
    · rw [ite_eq_left he, dite_eq_right ht, dite_eq_right ht,
      PMF.pure_apply]; split_ifs <;> simp [*]
    · rw [ite_eq_right he, dite_eq_left ht, dite_eq_left ht, castLE_pmf,
      (Ps j).stepPMF_of_not_even _ _ _ he]
    · rw [ite_eq_right he, dite_eq_right ht, dite_eq_right ht,
      PMF.pure_apply]; split_ifs <;> simp [*]
  rw [hprod]; split_ifs with h
  · rw [prodImg1 (Fin.castLE (le_muxR Ps j)) (fun _ _ e ↦ Fin.ext (Fin.mk.inj e)) term]
    · refine Finset.prod_congr rfl fun t _ ↦ ?_
      have hx := congrArg (muxExtr Ps j ·) h.choose_spec; rw [muxExtr_muxTr] at hx
      have hv : (tr (Fin.castLE (le_muxR Ps j) t)).1 = (h.choose t).1 := by
        rw [congrFun h.choose_spec]; simp [muxTr, t.2]
      dsimp only [term]; simp only [Fin.val_castLE, t.2, ↓reduceDIte, hv, (h.choose t).2]
      congr 1; · congr 1; funext s; rw [hx]
    · intro t hni; have hns : ¬ t.1 < (Ps j).rounds := fun hlt ↦ hni ⟨⟨t.1, hlt⟩, Fin.ext rfl⟩
      have htr := congrFun h.choose_spec t; dsimp only [muxTr] at htr
      rw [dite_eq_right hns] at htr; simp [term, hns, htr]
  · by_contra hne; have hall : ∀ t, term t ≠ 0 :=
    fun t h0 ↦ hne (Finset.prod_eq_zero (Finset.mem_univ t) h0)
    refine h ⟨muxExtr Ps j tr, funext fun t ↦ ?_⟩; by_cases ht : t.1 < (Ps j).rounds
    · have hm : (tr ⟨t.1, t.2⟩).1 < (Ps j).msgCard ⟨t.1, ht⟩ + 1 :=
        by_contra fun hge ↦ hall t (by dsimp only [term]; rw [dite_eq_left ht, dite_eq_right hge])
      exact Fin.ext (by simp [muxTr, muxExtr, ht, hm])
    · dsimp only [muxTr]; rw [dite_eq_right ht]
      exact by_contra fun h0 ↦ hall t (by dsimp only [term]; rw [dite_eq_right ht, ite_eq_right h0])

/-- Per-input error of a multiplexed protocol is the `w`-weighted average of component errors. -/
theorem RandomizedProtocol.inputError_mux {N : ℕ} [NeZero N] (w : Fin N → ℝ)
    (hw₀ : ∀ j, 0 ≤ w j) (hw₁ : ∑ j, w j = 1) (Ps : Fin N → RandomizedProtocol X Y Z)
    (f : X × Y → Z) (x : X) (y : Y) :
    (RandomizedProtocol.mux w hw₀ hw₁ Ps).inputError f x y =
      ∑ j : Fin N, w j * (Ps j).inputError f x y := by
  classical rw [mux, inputError_ofFintype, Fintype.sum_prod_type, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [inputError_def, Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₀ _ ↦ ?_; rw [Finset.mul_sum,
    sumImg0 (muxTr Ps j) (muxTr_inj Ps j)]
  · refine Finset.sum_congr rfl fun tr' _ ↦ ?_
    have hex : ∃ tr'', muxTr Ps j tr' = muxTr Ps j tr'' := ⟨tr', rfl⟩
    rw [muxPub, PMF.ofFintype_apply, mul_assoc, mux_prod_eq, dite_eq_left hex,
      muxTr_inj Ps j hex.choose_spec.symm,
      ← (Ps j).execPMF_apply x y (m₀, tr'), muxExtr_muxTr, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (hw₀ j)]; split_ifs <;> simp
  · intro tr hne; rw [muxPub, PMF.ofFintype_apply, mul_assoc, mux_prod_eq, dite_eq_right hne]; simp

private lemma mux_sigma_ent {ι : Type*} [Fintype ι] {α β : ι → Type*} {A B : Type*}
    [∀ i, Fintype (β i)] [Fintype B] (w : ι → ℝ) (hw₀ : ∀ i, 0 ≤ w i) (K : ∀ i, PMF (α i))
    (qS : PMF (Σ i, α i)) (hqS : ∀ i a, qS ⟨i, a⟩ = ENNReal.ofReal (w i) * K i a)
    (emb : (Σ i, α i) → A) (g : A → B) (h : ∀ i, α i → β i) (κ : (Σ i, β i) → B)
    (hκ : Function.Injective κ) (hcomm : ∀ i a, g (emb ⟨i, a⟩) = κ ⟨i, h i a⟩) :
    pmfH ((qS.map emb).map g) =
      (∑ i : ι, Real.negMulLog (w i)) + ∑ i : ι, w i * pmfH ((K i).map (h i)) := by
  classical rw [PMF.map_comp, show g ∘ emb = κ ∘ fun s : Σ i, α i ↦ (⟨s.1, h s.1 s.2⟩ : Σ i, β i)
      from funext fun ⟨i, a⟩ ↦ hcomm i a, ← PMF.map_comp, pmfHInjOn _ hκ.injOn]
  refine ent_sigma w hw₀ (fun i ↦ (K i).map (h i)) _ fun i b ↦ ?_
  rw [PMF.map_apply, tsum_sigma', tsum_eq_single i]
  · rw [PMF.map_apply]; refine (tsum_congr fun a ↦ ?_).trans ENNReal.tsum_mul_left
    by_cases hb : b = h i a; · subst hb; simp [hqS i a]
    · simp [hb, show (⟨i, b⟩ : Σ k, β k) ≠ ⟨i,
        h i a⟩ from fun he ↦ hb (eq_of_heq (Sigma.mk.inj he).2)]
  · exact fun j hji ↦ tsum_eq_zero_iff.2 fun a ↦
      ite_eq_right fun he ↦ hji (congrArg Sigma.fst he).symm

private def muxEmb {N : ℕ} (Ps : Fin N → RandomizedProtocol X Y Z)
    (s : Σ j : Fin N, X × Y × (Ps j).Pub × (Ps j).Transcript) :
    X × Y × (Σ j : Fin N, (Ps j).Pub) × (∀ t : Fin (muxR Ps), Fin (muxMC Ps t + 1)) :=
  (s.2.1, s.2.2.1, ⟨s.1, s.2.2.2.1⟩, muxTr Ps s.1 s.2.2.2.2)

private lemma muxEmb_inj {N : ℕ} (Ps : Fin N →
    RandomizedProtocol X Y Z) : Function.Injective (muxEmb Ps) := by
  rintro ⟨i, _, _, _, _⟩ ⟨j, _, _, _, _⟩ h
  rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl,
    h3⟩; rcases Prod.mk.inj h3 with ⟨hm, htr⟩
  rcases Sigma.mk.inj hm with ⟨rfl, hm'⟩; cases eq_of_heq hm'; cases muxTr_inj Ps i htr; rfl

private lemma mux_ent_aux {N : ℕ} {X : Type u} {Y : Type v} {Z : Type w} [Fintype X] [Fintype Y]
    (w : Fin N → ℝ) (hw₀ : ∀ j, 0 ≤ w j) (Ps : Fin N → RandomizedProtocol X Y Z) (μ : PMF (X × Y))
    (qS : PMF (Σ j : Fin N, X × Y × (Ps j).Pub × (Ps j).Transcript))
    (hqS : ∀ j u, qS ⟨j, u⟩ = ENNReal.ofReal (w j) * (Ps j).jointPMF μ u) {C : Type*} [Fintype C]
    (b : X × Y → C) :
    pmfH ((qS.map (muxEmb Ps)).map fun u ↦ (u.2.2.2, b (u.1, u.2.1), u.2.2.1)) =
      (∑ j, Real.negMulLog (w j)) + ∑ j, w j * pmfH (((Ps j).jointPMF μ).map fun u ↦
        (u.2.2.2, b (u.1, u.2.1), u.2.2.1)) ∧
    pmfH ((qS.map (muxEmb Ps)).map fun u ↦ (b (u.1, u.2.1), u.2.2.1)) =
      (∑ j, Real.negMulLog (w j)) + ∑ j, w j * pmfH (((Ps j).jointPMF μ).map fun u ↦
        (b (u.1, u.2.1), u.2.2.1)) := by
  classical
  let R₀ := Σ j : Fin N, (Ps j).Pub; let Tr := ∀ t : Fin (muxR Ps), Fin (muxMC Ps t + 1)
  refine ⟨mux_sigma_ent (α := fun j ↦ X × Y × (Ps j).Pub × (Ps j).Transcript)
      (β := fun i ↦ (Ps i).Transcript × C × (Ps i).Pub) (B := Tr × C × R₀)
      w hw₀ (fun j ↦ (Ps j).jointPMF μ) qS hqS (muxEmb Ps)
      (fun u ↦ (u.2.2.2, b (u.1, u.2.1), u.2.2.1)) (fun _ u ↦ (u.2.2.2, b (u.1, u.2.1), u.2.2.1))
      (fun s ↦ (muxTr Ps s.1 s.2.1, s.2.2.1, (⟨s.1, s.2.2.2⟩ : R₀)))
      (fun ⟨j₁, _, _, _⟩ ⟨_, _, _, _⟩ he ↦ by
        rcases Prod.mk.inj he with ⟨htr, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, hm⟩
        rcases Sigma.mk.inj hm with ⟨rfl, hm'⟩
        cases eq_of_heq hm'; cases muxTr_inj Ps j₁ htr; rfl) (fun _ _ ↦ rfl),
    mux_sigma_ent (α := fun j ↦ X × Y × (Ps j).Pub × (Ps j).Transcript)
      (β := fun i ↦ C × (Ps i).Pub) (B := C × R₀) w hw₀ (fun j ↦ (Ps j).jointPMF μ) qS hqS
      (muxEmb Ps) (fun u ↦ (b (u.1, u.2.1), u.2.2.1)) (fun _ u ↦ (b (u.1, u.2.1), u.2.2.1))
      (fun s ↦ (s.2.1, (⟨s.1, s.2.2⟩ : R₀))) (fun ⟨_, _, _⟩ ⟨_, _, _⟩ he ↦ by
        rcases Prod.mk.inj he with ⟨rfl, hm⟩; rcases Sigma.mk.inj hm with ⟨rfl, hm'⟩
        cases eq_of_heq hm'; rfl) (fun _ _ ↦ rfl)⟩

/-- Internal information cost of a multiplexed protocol is the `w`-weighted average of costs. -/
theorem RandomizedProtocol.internalInfoCost_mux [Fintype X] [Fintype Y] {N : ℕ} [NeZero N]
    (w : Fin N → ℝ) (hw₀ : ∀ j, 0 ≤ w j) (hw₁ : ∑ j, w j = 1)
    (Ps : Fin N → RandomizedProtocol X Y Z) (μ : PMF (X × Y)) :
    (RandomizedProtocol.mux w hw₀ hw₁ Ps).internalInfoCost μ =
      ∑ j : Fin N, w j * (Ps j).internalInfoCost μ := by
  classical let _ : Nonempty (Σ j : Fin N, (Ps j).Pub) := ⟨⟨0, 0⟩⟩
  let R₀ := Σ j : Fin N, (Ps j).Pub
  let qS : PMF (Σ j : Fin N, X × Y × (Ps j).Pub × (Ps j).Transcript) :=
    PMF.ofFintype (fun s ↦ ENNReal.ofReal (w s.1) * (Ps s.1).jointPMF μ s.2)
      (sum_sigma_ofReal_mul w hw₀ hw₁ fun j ↦ (Ps j).jointPMF μ)
  have hY := mux_ent_aux w hw₀ Ps μ qS (fun _ _ ↦ rfl) Prod.snd
  have hX := mux_ent_aux w hw₀ Ps μ qS (fun _ _ ↦ rfl) Prod.fst
  have hXY := mux_ent_aux w hw₀ Ps μ qS (fun _ _ ↦ rfl) (fun xy : X × Y ↦ xy)
  rw [mux, ic_ofFintype_eqv _ _ _ _ μ (qS.map (muxEmb Ps)) (Equiv.refl R₀) fun x y ⟨j, m₀⟩ tr ↦ ?_]
  · have e3 {R' T' : Type} [Fintype R'] [Fintype T'] (q : PMF (X × Y × R' × T')) :
        pmfH (q.map fun u ↦ (u.2.2.2, u.1, u.2.1, u.2.2.1)) =
          pmfH (q.map fun u ↦ (u.2.2.2, (u.1, u.2.1), u.2.2.1)) :=
      (eInj q (fun u ↦ (u.2.2.2, u.1, u.2.1, u.2.2.1)) (fun v ↦ (v.1, (v.2.1, v.2.2.1),
        v.2.2.2)) (fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h ↦ by cases h; rfl)).symm
    have e4 {R' T' : Type} [Fintype R'] [Fintype T'] (q : PMF (X × Y × R' × T')) :
        pmfH (q.map fun u ↦ (u.1, u.2.1, u.2.2.1)) = pmfH (q.map fun u ↦ ((u.1, u.2.1), u.2.2.1)) :=
      (eInj q (fun u ↦ (u.1, u.2.1, u.2.2.1)) (fun v ↦ ((v.1, v.2.1), v.2.2)) (fun ⟨_, _, _⟩ ⟨_, _,
        _⟩ h ↦ by cases h; rfl)).symm
    rw [rIC, hY.1, hY.2, hX.1, hX.2, e3, hXY.1, e4, hXY.2]
    have hc (a b c d e f g : ℝ) : (a + b) - (a + c) - (a + d) + (a + e) +
        ((a + f) - (a + g) - (a + d) + (a + e)) = (b - c - d + e) + (f - g - d + e) := by ring
    rw [hc]; simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [ic_eq_raw, rIC, ← e3 ((Ps j).jointPMF μ), ← e4 ((Ps j).jointPMF μ)]; ring
  · rw [Equiv.refl_apply, muxPub,
    PMF.ofFintype_apply]; dsimp only; rw [mux_prod_eq]; split_ifs with hex
    · rw [pMapU qS (muxEmb Ps) (x, y, ⟨j, m₀⟩, tr) ⟨j, (x, y, m₀, hex.choose)⟩
        (by simp [muxEmb, ← hex.choose_spec]) fun a h ↦ muxEmb_inj Ps (by
          simpa [muxEmb, ← hex.choose_spec] using h.symm)]
      simp [qS, PMF.ofFintype_apply, jointPMF_apply, execPMF_apply]; ring
    · rw [mul_zero, mul_zero]; symm; refine pMapZ qS (muxEmb Ps) _ fun s h ↦ ?_
      rcases Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2 with ⟨hm,
        htr⟩; rcases Sigma.mk.inj hm with ⟨rfl, _⟩
      exact hex ⟨s.2.2.2.2, htr⟩

private def simplexSet (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {v | (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1}

private lemma simplex_ne {ι : Type*} [Fintype ι] [Nonempty ι] : (simplexSet ι).Nonempty := by
  classical
  let i₀ := Classical.arbitrary ι
  exact ⟨fun i ↦ if i = i₀ then 1 else 0, fun i ↦ by dsimp only; split_ifs <;> norm_num, by simp⟩

private lemma simplex_conv (ι : Type*) [Fintype ι] : Convex ℝ (simplexSet ι) := by
  rintro u ⟨hu0, hu1⟩ v ⟨hv0, hv1⟩ a b ha hb hab
  exact ⟨fun i ↦ add_nonneg (mul_nonneg ha (hu0 i)) (mul_nonneg hb (hv0 i)),
    by simp [Finset.sum_add_distrib, ← Finset.mul_sum,
      hu1, hv1, hab]⟩

private lemma simplex_cpt (ι : Type*) [Fintype ι] : IsCompact (simplexSet ι) :=
  IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1))
    ((show IsClosed {v : ι → ℝ | ∀ i, 0 ≤ v i} by
      rw [show {v : ι → ℝ | ∀ i, 0 ≤ v i} = ⋂ i, {v | 0 ≤ v i} by ext; simp]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const))
    fun v ⟨hv0, hv1⟩ i _ ↦ ⟨hv0 i, hv1 ▸ Finset.single_le_sum (fun j _ ↦ hv0 j) (Finset.mem_univ i)⟩

private def pmfSimp {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : v ∈ simplexSet ι) : PMF ι :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (v i))
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hv.1 i), hv.2, ENNReal.ofReal_one])

private lemma simplex_linear_conc {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    ConcaveOn ℝ (simplexSet ι) (fun v ↦ ∑ i, v i * c i) :=
  ⟨simplex_conv _, fun _ _ _ _ _ _ _ _ _ ↦ by
    simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply, add_mul, Finset.sum_add_distrib, mul_assoc,
      ← Finset.mul_sum]; linarith⟩

private lemma negMulLog_sub_concave {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    (K : ι → α → β → ℝ) (hK : ∀ i a b, 0 ≤ K i a b) :
    ConcaveOn ℝ (simplexSet ι) fun v ↦ (∑ a : α, ∑ b : β, Real.negMulLog (∑ i : ι, v i * K i a b)) -
      ∑ b : β, Real.negMulLog (∑ i : ι, v i * ∑ a : α, K i a b) := by
  refine ⟨simplex_conv ι, fun v₁ hv₁ v₂ hv₂ t₁ t₂ ht₁ ht₂ _ ↦ ?_⟩
  simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  let F (v : ι → ℝ) a b := ∑ i : ι, v i * K i a b
  let G (v : ι → ℝ) b := ∑ i : ι, v i * ∑ a : α, K i a b
  have hp_nn {t : ℝ} {v : ι → ℝ} (ht : 0 ≤ t) (hv : ∀ i, 0 ≤ v i) (a : α) (b : β) :
      0 ≤ t * F v a b := mul_nonneg ht (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hv i) (hK i _ _))
  have hsum (v : ι → ℝ) (b : β) : (∑ a, F v a b) = G v b := by
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, G]
  have hrew (p : α → β → ℝ) (q : β → ℝ) (hp : ∀ a b, 0 ≤ p a b) (hq : ∀ b, ∑ a, p a b = q b) :
      (∑ a, ∑ b, Real.negMulLog (p a b)) - ∑ b, Real.negMulLog (q b) =
        -(∑ a, ∑ b, p a b * Real.log (p a b / q b)) := by
    have h1 (a : α) (b : β) : p a b * Real.log (p a b / q b) =
      -Real.negMulLog (p a b) - p a b * Real.log (q b) := by
      rcases (hp a b).eq_or_lt with h0 | hpos; · simp [← h0]
      · have hqb := lt_of_lt_of_le hpos
          (hq b ▸ Finset.single_le_sum (fun a' _ ↦ hp a' b) (Finset.mem_univ a))
        rw [Real.log_div hpos.ne' hqb.ne', Real.negMulLog]; ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_comm (f :=
      fun a b ↦ p a b * Real.log (q b))]
    have h2 : ∑ b, ∑ a, p a b * Real.log (q b) = -∑ b, Real.negMulLog (q b) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [← Finset.sum_mul, hq b, Real.negMulLog]; ring
    rw [h2]; ring
  have hsc (t : ℝ) (ht : 0 ≤ t) (p : α → β → ℝ) (q : β → ℝ) :
      ∑ a, ∑ b, (t * p a b) * Real.log ((t * p a b) / (t * q b)) =
        t * ∑ a, ∑ b, p a b * Real.log (p a b / q b) := by
    rcases ht.eq_or_lt with rfl | htp; · simp
    · simp_rw [mul_div_mul_left _ _ htp.ne', mul_assoc, ← Finset.mul_sum]
  have hF a b : (∑ i : ι, (t₁ * v₁ i + t₂ * v₂ i) * K i a b) = t₁ * F v₁ a b + t₂ * F v₂ a b := by
    simp_rw [F, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have hG b : (∑ i : ι, (t₁ * v₁ i + t₂ * v₂ i) * ∑ a : α, K i a b) = t₁ * G v₁ b + t₂ * G v₂ b :=
    by simp_rw [G, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  simp_rw [hF, hG]
  rw [hrew _ _ (fun a b ↦ add_nonneg (hp_nn ht₁ hv₁.1 a b) (hp_nn ht₂ hv₂.1 a b)) (fun b ↦ by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum]),
    hrew (F v₁) (G v₁) (fun a b ↦ (hp_nn zero_le_one hv₁.1 a b).trans_eq (one_mul _)) (hsum v₁),
    hrew (F v₂) (G v₂) (fun a b ↦ (hp_nn zero_le_one hv₂.1 a b).trans_eq (one_mul _)) (hsum v₂)]
  have hs1 := hsc t₁ ht₁ (F v₁) (G v₁); have hs2 := hsc t₂ ht₂ (F v₂) (G v₂)
  have hle : ∑ a : α, ∑ b : β, (t₁ * F v₁ a b + t₂ * F v₂ a b) *
      Real.log ((t₁ * F v₁ a b + t₂ * F v₂ a b) / (t₁ * G v₁ b + t₂ * G v₂ b)) ≤
      (∑ a : α, ∑ b : β, (t₁ * F v₁ a b) * Real.log ((t₁ * F v₁ a b) / (t₁ * G v₁ b))) +
        ∑ a : α, ∑ b : β, (t₂ * F v₂ a b) * Real.log ((t₂ * F v₂ a b) / (t₂ * G v₂ b)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun b _ ↦ ?_
    have hp1 := hp_nn ht₁ hv₁.1 a b; have hp2 := hp_nn ht₂ hv₂.1 a b
    have hg1 : t₁ * F v₁ a b ≤ t₁ * G v₁ b := by
      rw [← hsum v₁]; exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun a' _ ↦
        (hp_nn zero_le_one hv₁.1 a' b).trans_eq (one_mul _)) (Finset.mem_univ a)) ht₁
    have hg2 : t₂ * F v₂ a b ≤ t₂ * G v₂ b := by
      rw [← hsum v₂]; exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun a' _ ↦
        (hp_nn zero_le_one hv₂.1 a' b).trans_eq (one_mul _)) (Finset.mem_univ a)) ht₂
    rcases (hp1.trans hg1).eq_or_lt with h1z | h1p
    · rw [le_antisymm (hg1.trans_eq h1z.symm) hp1, ← h1z]; simp
    · rcases (hp2.trans hg2).eq_or_lt with h2z | h2p
      · rw [le_antisymm (hg2.trans_eq h2z.symm) hp2, ← h2z]; simp
      · set a₁ := t₁ * F v₁ a b; set a₂ := t₂ * F v₂ a b
        set b₁ := t₁ * G v₁ b; set b₂ := t₂ * G v₂ b; have hB : 0 < b₁ + b₂ := add_pos h1p h2p
        have hconv := Real.convexOn_mul_log.2 (show 0 ≤ a₁ / b₁ by positivity)
          (show 0 ≤ a₂ / b₂ by positivity) (show 0 ≤ b₁ / (b₁ + b₂) by positivity)
          (show 0 ≤ b₂ / (b₁ + b₂) by positivity) (by field_simp [hB.ne'])
        simp only [smul_eq_mul] at hconv
        rw [show b₁ / (b₁ + b₂) * (a₁ / b₁) + b₂ / (b₁ + b₂) * (a₂ / b₂) = (a₁ + a₂) / (b₁ + b₂)
          by field_simp [h1p.ne', h2p.ne', hB.ne']] at hconv
        have hmul := mul_le_mul_of_nonneg_left hconv hB.le
        rw [show (b₁ + b₂) * ((a₁ + a₂) / (b₁ + b₂) * Real.log ((a₁ + a₂) / (b₁ + b₂))) =
            (a₁ + a₂) * Real.log ((a₁ + a₂) / (b₁ + b₂)) by field_simp [hB.ne'],
          show (b₁ + b₂) * (b₁ / (b₁ + b₂) * (a₁ / b₁ * Real.log (a₁ / b₁)) +
            b₂ / (b₁ + b₂) * (a₂ / b₂ * Real.log (a₂ / b₂))) =
              a₁ * Real.log (a₁ / b₁) + a₂ * Real.log (a₂ / b₂)
            by field_simp [h1p.ne', h2p.ne', hB.ne']] at hmul
        exact hmul
  linarith

private def kerCoord {C : Type*} (P : RandomizedProtocol X Y Z) (coord : X × Y → C)
    (xy : X × Y) (tr : P.Transcript) (cm₀ : C × P.Pub) : ℝ :=
  @ite ℝ (coord xy = cm₀.1) (Classical.propDecidable _) (P.execPMF xy.1 xy.2 (cm₀.2, tr)).toReal 0

private def icVec [Fintype X] [Fintype Y] (P : RandomizedProtocol X Y Z) (v : X × Y → ℝ) : ℝ :=
  (Real.log 2)⁻¹ * (((∑ tr, ∑ ym₀, Real.negMulLog (∑ xy, v xy * kerCoord P Prod.snd xy tr ym₀)) -
      ∑ ym₀, Real.negMulLog (∑ xy, v xy * ∑ tr, kerCoord P Prod.snd xy tr ym₀)) +
    ((∑ tr, ∑ xm₀, Real.negMulLog (∑ xy, v xy * kerCoord P Prod.fst xy tr xm₀)) -
      ∑ xm₀, Real.negMulLog (∑ xy, v xy * ∑ tr, kerCoord P Prod.fst xy tr xm₀)) -
    2 * ∑ xy, v xy * (pmfH (P.execPMF xy.1 xy.2) - pmfH P.pubCoin))

private lemma ent_joint_coord [Fintype X] [Fintype Y] {C : Type*} [Fintype C]
    (P : RandomizedProtocol X Y Z) {v : X × Y → ℝ} (hv : v ∈ simplexSet (X × Y))
    (coord : X × Y → C) : let μ := pmfSimp hv
    pmfH ((P.jointPMF μ).map fun w ↦ (w.2.2.2, coord (w.1, w.2.1), w.2.2.1)) =
      ∑ tr : P.Transcript, ∑ cm₀ : C × P.Pub,
        Real.negMulLog (∑ xy : X × Y, v xy * kerCoord P coord xy tr cm₀) ∧
    pmfH ((P.jointPMF μ).map fun w ↦ (coord (w.1, w.2.1), w.2.2.1)) =
      ∑ cm₀ : C × P.Pub, Real.negMulLog (∑ xy : X × Y, v xy * ∑ tr : P.Transcript,
        kerCoord P coord xy tr cm₀) := by
  classical
  intro μ
  have hμ xy : (μ xy).toReal = v xy := by simp [μ, pmfSimp, ENNReal.toReal_ofReal (hv.1 xy)]
  have hmass tr c m₀ : ((P.jointPMF μ).map (fun w ↦ (w.2.2.2, coord (w.1, w.2.1), w.2.2.1))
      (tr, c, m₀)).toReal = ∑ xy : X × Y, v xy * kerCoord P coord xy tr (c, m₀) := by
    rw [pMapS, ENNReal.toReal_sum fun _ _ ↦ by split_ifs <;> [exact PMF.apply_ne_top _ _;
      exact ENNReal.zero_ne_top], Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_eq_single m₀ _ (fun h ↦ (h (Finset.mem_univ _)).elim),
      Finset.sum_eq_single tr _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
    · by_cases hc : coord (x, y) = c
      · simp [hc, kerCoord, jointPMF_apply, ENNReal.toReal_mul, hμ]
      · simp [hc, kerCoord, Prod.mk.injEq, Ne.symm hc, Ne.symm]
    · exact fun _ _ hne ↦ by simp [show (tr, c, m₀) ≠ _ from fun h ↦ hne (Prod.mk.inj h).1.symm]
    · exact fun _ _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hne.symm]
  refine ⟨by rw [pmfHD, Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun tr _ ↦
    Finset.sum_congr rfl fun cm₀ _ ↦ congrArg Real.negMulLog (hmass tr cm₀.1 cm₀.2), ?_⟩
  rw [pmfHD]; refine Finset.sum_congr rfl fun cm₀ _ ↦ congrArg Real.negMulLog ?_
  have hproj : ((P.jointPMF μ).map fun w ↦ (coord (w.1, w.2.1), w.2.2.1)) (cm₀.1, cm₀.2) =
      ∑ tr, ((P.jointPMF μ).map fun w ↦ (w.2.2.2, coord (w.1, w.2.1), w.2.2.1))
        (tr, cm₀.1, cm₀.2) := by
    rw [show ((P.jointPMF μ).map fun w ↦ (coord (w.1, w.2.1), w.2.2.1)) =
        ((P.jointPMF μ).map fun w ↦ (w.2.2.2, coord (w.1, w.2.1), w.2.2.1)).map Prod.snd by
          rw [PMF.map_comp]; rfl, pMapS, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun tr _ ↦ ?_; rw [Fintype.sum_prod_type,
      Finset.sum_eq_single cm₀.1 _ (fun h ↦ (h (Finset.mem_univ _)).elim),
        Finset.sum_eq_single cm₀.2 _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
    · simp
    · exact fun _ _ hm ↦ ite_eq_right fun h ↦ hm (Prod.mk.inj h).2.symm
    · exact fun _ _ hc ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦ hc (Prod.mk.inj h).1.symm
  rw [hproj, ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _]; simp_rw [hmass]
  rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]

private lemma icVec_eq [Fintype X] [Fintype Y] (P : RandomizedProtocol X Y Z) {v : X × Y → ℝ}
    (hv : v ∈ simplexSet (X × Y)) : icVec P v = P.internalInfoCost (pmfSimp hv) := by
  set μ := pmfSimp hv; have hY := ent_joint_coord P hv Prod.snd
  have hX := ent_joint_coord P hv Prod.fst; have h5 := joint_condEnt_exec P μ
  simp_rw [show ∀ xy, (μ xy).toReal =
    v xy from fun xy ↦ by simp [μ, pmfSimp, ENNReal.toReal_ofReal (hv.1 xy)]] at h5
  rw [icVec, ic_eq_raw, rIC, hY.1, hY.2, hX.1, hX.2]; congr 1; linarith

private lemma concaveOn_icVec [Fintype X] [Fintype Y] (P : RandomizedProtocol X Y Z) :
    ConcaveOn ℝ (simplexSet (X × Y)) (icVec P) := by
  have hA := (negMulLog_sub_concave (kerCoord P Prod.snd) fun _ _ _ ↦ by
    dsimp only [kerCoord]; split_ifs <;> positivity).2
  have hB := (negMulLog_sub_concave (kerCoord P Prod.fst) fun _ _ _ ↦ by
    dsimp only [kerCoord]; split_ifs <;> positivity).2
  refine ⟨simplex_conv _, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have hA2 := hA hu hv ha hb hab; have hB2 := hB hu hv ha hb hab
  simp only [icVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hA2 hB2 ⊢
  rw [mul_left_comm a, mul_left_comm b, ← mul_add,
    mul_le_mul_iff_right₀ (inv_pos.2 (Real.log_pos (by norm_num)))]
  have hL : (∑ xy : X × Y, (a * u xy + b * v xy) * (pmfH (P.execPMF xy.1 xy.2) - pmfH P.pubCoin)) =
      a * (∑ xy, u xy * (pmfH (P.execPMF xy.1 xy.2) - pmfH P.pubCoin)) +
      b * (∑ xy, v xy * (pmfH (P.execPMF xy.1 xy.2) - pmfH P.pubCoin)) := by
    simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [hL]; linarith

/-- **Braverman's Minimax Theorem** (Braverman 2015):
$\mathrm{IC}(f, \varepsilon / \alpha) \le \mathrm{IC}_D(f, \varepsilon) / (1 - \alpha)$. -/
theorem infoComplexity_le_div_maxDistInfoComplexity [Fintype X] [Fintype Y] [Nonempty X]
    [Nonempty Y] (f : X × Y → Z) {ε α : ℝ} (hε : 0 < ε) (hα₀ : 0 < α) (hα₁ : α < 1) :
    infoComplexity f (ε / α) ≤ maxDistInfoComplexity f ε / (1 - α) := by
  classical have h1α : 0 < 1 - α := sub_pos.2 hα₁
  suffices hδ : ∀ δ > 0, infoComplexity f (ε / α) ≤ (maxDistInfoComplexity f ε + δ) / (1 - α) by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have h1 := hδ (η * (1 - α)) (mul_pos hη h1α)
    rwa [add_div, mul_div_cancel_right₀ _ h1α.ne'] at h1
  intro δ hδ; set I' := maxDistInfoComplexity f ε + δ
  have hI'_pos : 0 < I' := add_pos_of_nonneg_of_pos (maxDistInfoComplexity_nonneg f ε) hδ
  let Φ (P : RandomizedProtocol X Y Z) (v : X × Y → ℝ) : ℝ :=
    (α / ε) * (∑ xy, v xy * P.inputError f xy.1 xy.2) + ((1 - α) / I') * icVec P v
  have hΦ_cont (P : RandomizedProtocol X Y Z) : Continuous (Φ P) := by
    dsimp only [Φ, icVec]; fun_prop
  have hΦ_conc (P : RandomizedProtocol X Y Z) : ConcaveOn ℝ (simplexSet (X × Y)) (Φ P) :=
    ((simplex_linear_conc fun xy ↦ (α / ε) * P.inputError f xy.1 xy.2).congr fun v _ ↦
        by simp [Finset.mul_sum, mul_left_comm]).add
      ((concaveOn_icVec P).smul (div_nonneg h1α.le hI'_pos.le))
  have hcov v (hv : v ∈ simplexSet (X × Y)) : ∃ P : RandomizedProtocol X Y Z, Φ P v < 1 := by
    set μ := pmfSimp hv
    have hlt : distInfoComplexity f μ ε < I' :=
        (distInfoComplexity_le_maxDistInfoComplexity f μ hε.le).trans_lt (by linarith)
    rw [distInfoComplexity_def] at hlt
    have hne : ({c : ℝ | ∃ P : RandomizedProtocol X Y Z,
        P.distError f μ ≤ ε ∧ P.internalInfoCost μ = c}).Nonempty :=
      ⟨_, inRev f, by rw [distErr_rev]; exact hε.le, rfl⟩
    obtain ⟨_, ⟨P, herr, rfl⟩, hc⟩ := exists_lt_of_csInf_lt hne hlt
    refine ⟨P, ?_⟩
    have hd : ∑ xy, v xy * P.inputError f xy.1 xy.2 = P.distError f μ := by
      rw [distError_def]; exact Finset.sum_congr rfl fun xy _ ↦ by simp [μ, pmfSimp,
        ENNReal.toReal_ofReal (hv.1 xy)]
    have h1 : (α / ε) * P.distError f μ ≤ α := by rw [div_mul_eq_mul_div, div_le_iff₀ hε]; nlinarith
    have h2 : ((1 - α) / I') * P.internalInfoCost μ < 1 - α := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hI'_pos]; nlinarith
    rw [show Φ P v = (α / ε) * P.distError f μ +
        ((1 - α) / I') * P.internalInfoCost μ by dsimp only [Φ]; rw [hd, icVec_eq P hv]]; linarith
  obtain ⟨S, hS⟩ := (simplex_cpt (X × Y)).elim_finite_subcover (fun P ↦ {v | Φ P v < 1})
    (fun P ↦ isOpen_lt (hΦ_cont P) continuous_const) fun v hv ↦ Set.mem_iUnion.2 (hcov v hv)
  have hSne : S.Nonempty := by
    obtain ⟨_, hv₀⟩ := simplex_ne (ι := X × Y)
    obtain ⟨P, hP, _⟩ := Set.mem_iUnion₂.1 (hS hv₀); exact ⟨P, hP⟩
  let N := S.card; have _ : NeZero N := ⟨Finset.card_ne_zero.2 hSne⟩
  let eS : Fin N ≃ {P // P ∈ S} :=
      (finCongr (Fintype.card_coe S).symm).trans (Fintype.equivFin {P // P ∈ S}).symm
  let Ps (j : Fin N) := (eS j).1
  let L (v : X × Y → ℝ) (w : Fin N → ℝ) : ℝ := -∑ j : Fin N, w j * Φ (Ps j) v
  obtain ⟨v₀, hv₀, w, hw, hsp⟩ := Sion.exists_isSaddlePointOn
    (X := simplexSet (X × Y)) (Y := simplexSet (Fin N)) (f := L)
    simplex_ne (simplex_conv _) (simplex_cpt _)
    (fun w _ ↦ (by have := hΦ_cont; fun_prop :
      Continuous fun v : X × Y → ℝ ↦ L v w).continuousOn.lowerSemicontinuousOn)
    (fun w hw ↦ by
      have hconv : ConvexOn ℝ (simplexSet (X × Y)) (fun v ↦ L v w) :=
        (ConcaveOn.neg ⟨simplex_conv _, fun u hu v hv a b ha hb hab ↦ by
          simp only [smul_eq_mul, Finset.mul_sum]; rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun j _ ↦ by
            have hle := (hΦ_conc (Ps j)).2 hu hv ha hb hab
            simp only [smul_eq_mul] at hle; nlinarith [hw.1 j]⟩)
      exact hconv.quasiconvexOn)
    (simplex_conv _) simplex_ne (simplex_cpt _)
    (fun v _ ↦ (by fun_prop :
      Continuous fun w : Fin N → ℝ ↦ L v w).continuousOn.upperSemicontinuousOn)
    (fun v _ ↦ ((simplex_linear_conc fun j ↦ -Φ (Ps j) v).congr fun w _ ↦ by
      simp [Finset.sum_neg_distrib]; rfl).quasiconcaveOn)
  have hLw : ∀ v ∈ simplexSet (X × Y), -1 ≤ L v w := fun v hv ↦ by
    obtain ⟨P, hPS, hPv⟩ := Set.mem_iUnion₂.1 (hS hv₀)
    let j₀ : Fin N := eS.symm ⟨P, hPS⟩
    have hj₀ : (fun j : Fin N ↦ if j = j₀ then (1 : ℝ) else 0) ∈ simplexSet (Fin N) :=
      ⟨fun j ↦ by by_cases h : j = j₀ <;> simp [h], by simp⟩
    have h1 : (-1 : ℝ) ≤ L v₀ (fun j ↦ if j = j₀ then 1 else 0) := by
      change Φ P v₀ < 1 at hPv; dsimp only [L]; simp [show Ps j₀ = P by simp [Ps, j₀]]; linarith
    exact h1.trans (hsp v hv _ hj₀)
  let Q := mux w hw.1 hw.2 Ps
  have hQ_bound (μ : PMF (X × Y)) : (α / ε) * Q.distError f μ +
      ((1 - α) / I') * Q.internalInfoCost μ ≤ 1 := by
    let v xy := (μ xy).toReal; have hv : v ∈ simplexSet (X × Y) :=
      ⟨fun _ ↦ ENNReal.toReal_nonneg, pSum1R μ⟩
    have hμeq : pmfSimp hv = μ := PMF.ext fun xy ↦ by simp [pmfSimp, v,
        ENNReal.ofReal_toReal (μ.apply_ne_top xy)]
    have hle := hLw v hv
    have hd : ∑ j, w j * ∑ xy, v xy * (Ps j).inputError f xy.1 xy.2 = Q.distError f μ := by
      rw [distError_def]; simp_rw [Q, inputError_mux, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun xy _ ↦ by ring
    have hi : ∑ j, w j * icVec (Ps j) v = Q.internalInfoCost μ := by
      rw [internalInfoCost_mux w hw.1 hw.2 Ps μ]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [icVec_eq (Ps j) hv, hμeq]
    have hLval : L v w = -((α / ε) * Q.distError f μ + ((1 - α) / I') * Q.internalInfoCost μ) := by
      dsimp only [L, Φ]; simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm (w _),
        mul_assoc, ← Finset.mul_sum]
      rw [hd, hi]
    linarith
  refine (infoComplexity_le_of_inputError_le fun x y ↦ ?_).trans (worstCaseInfoCost_le Q fun μ ↦ ?_)
  · have h := hQ_bound (PMF.pure (x, y)); rw [Q.distError_pure, Q.internalInfoCost_pure, mul_zero,
      add_zero, div_mul_eq_mul_div, div_le_iff₀ hε] at h; rw [le_div_iff₀ hα₀]; linarith
  · have h := hQ_bound μ; have hnn := mul_nonneg (div_nonneg hα₀.le hε.le) (Q.distError_nonneg f μ)
    rw [le_div_iff₀ h1α]; have h2 : ((1 - α) / I') * Q.internalInfoCost μ ≤ 1 := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hI'_pos] at h2; linarith
end Minimax

end

end PaperLib.CommunicationComplexity
