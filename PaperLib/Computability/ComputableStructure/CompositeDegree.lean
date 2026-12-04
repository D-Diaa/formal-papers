module

public import PaperLib.Computability.ComputableStructure.CompositeEquiv

import PaperLib.Computability.TuringDegree.Enumeration.Basic
import TauCeti.Computability.RecursiveIn

/-!
# Turing Degree Bounds and Computable Stability for Composite Structures

This module develops Turing degree bounds for composite structure isomorphisms and the
computable-stability decomposition of composite copies, building on
`PaperLib.Computability.ComputableStructure.CompositeEquiv`:

1. **Lower degree bounds (`codedMapDeg_compositeBaseEquiv_le`,
   `codedMapDeg_compositeFiberEquiv_le`, `isoDeg_compositeBaseEquiv_le`,
   `isoDeg_compositeFiberEquiv_le`)**: every isomorphism between composite structures computes
   both its induced base isomorphism and each induced fiber isomorphism along
   `compCarrierTagEmb` and on `ComputableCopy.composite`.
2. **Upper degree bounds (`familyFiberCodedMap`, `codedMapDeg_compositeIsoOfFamily_le`,
   `isoDeg_compositeIsoOfFamily_le`, `ofFun_familyFiberCodedMap_le_sup`)**: the composite
   isomorphism assembled from a base isomorphism `θ` and fiber family `ψ` has degree bounded
   by the join of the degree of `θ` and the uniform coded fiber map `familyFiberCodedMap`,
   specializing on finite bases to the finite supremum of fiber isomorphism degrees.
3. **Computably stable bases (`copies_are_composite_of_isComputablyStable`,
   `exists_composite_isomorphismSpectrum_eq_of_isComputablyStable`)**: when the base copy `S`
   is computably stable, every computable copy `M` of `S[A]` is computably isomorphic
   (`isoDeg = ⊥`) to a composite copy `S[B']` over the *same* base copy `S` with
   `A x ≃[L_C] B' x` fiberwise, and `isomorphismSpectrum` with `M` reduces to
   `isomorphismSpectrum` with `S[B']`.

## Main declarations

- `FirstOrder.Language.codedMapDeg_compositeBaseEquiv_le`,
  `FirstOrder.Language.codedMapDeg_compositeFiberEquiv_le`,
  `FirstOrder.Language.ComputableCopy.compositeBaseEquiv`,
  `FirstOrder.Language.ComputableCopy.compositeFiberEquiv`,
  `FirstOrder.Language.ComputableCopy.compositeIsoOfFamily`,
  `FirstOrder.Language.ComputableCopy.compositeIsoEquiv`,
  `FirstOrder.Language.isoDeg_compositeBaseEquiv_le`,
  `FirstOrder.Language.isoDeg_compositeFiberEquiv_le`.
- `FirstOrder.Language.familyFiberCodedMap`,
  `FirstOrder.Language.codedMapDeg_compositeIsoOfFamily_le`,
  `FirstOrder.Language.ofFun_familyFiberCodedMap_le_sup`,
  `FirstOrder.Language.codedMapDeg_compositeIsoOfFamily_le_of_fintype`,
  `FirstOrder.Language.isoDeg_compositeIsoOfFamily_le`,
  `FirstOrder.Language.isoDeg_compositeIsoOfFamily_le_of_fintype`,
  `FirstOrder.Language.isoDeg_compositeIsoOfFamily_le_of_finite`.
- `FirstOrder.Language.ComputableCopy.IsUniformlyComputableOn.comp_of_isoDeg_eq_bot`,
  `FirstOrder.Language.copies_are_composite_of_isComputablyStable`,
  `FirstOrder.Language.exists_composite_isomorphismSpectrum_eq_of_isComputablyStable`.
-/

@[expose] public section

open scoped Computability

namespace FirstOrder.Language

open FirstOrder
open PaperLib.FirstOrder.Language

/-! ### Private Helpers -/

section Helpers

private lemma computablePred_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a ↦ p a ∧ q a := by
  classical
  exact (Computable.computablePred (p := fun a ↦ (decide (p a) && decide (q a)) = true)
    (Primrec.and.to_comp.comp hp.decide hq.decide)).of_eq fun _ ↦ by simp

private lemma computablePred_comp_pred {α β : Type*} [Primcodable α] [Primcodable β]
    (p : β → Prop) {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred fun a ↦ p (f a) := by
  classical
  exact (Computable.computablePred (p := fun a ↦ decide (p (f a)) = true)
    (hp.decide.comp hf)).of_eq fun _ ↦ by simp

private lemma computableIn_self (f : ℕ → ℕ) :
    ComputableIn {(f : ℕ →. ℕ)} f :=
  (Nat.RecursiveIn.oracle (f : ℕ →. ℕ) rfl).of_eq fun _ ↦ by simp [Encodable.encode_nat]

private lemma computableIn_natPair {O : Set (ℕ →. ℕ)} {f g : ℕ → ℕ}
    (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O fun n ↦ Nat.pair (f n) (g n) :=
  Primrec₂.natPair.computableIn.comp (hf.pair hg)

private lemma computableIn_if {O : Set (ℕ →. ℕ)} {p : ℕ → Prop} [DecidablePred p]
    (hp : ComputableIn O fun n ↦ decide (p n)) {f g : ℕ → ℕ}
    (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O fun n ↦ if p n then f n else g n :=
  (Nat.RecursiveIn.cond hp hf hg).of_eq fun n ↦ by by_cases h : p n <;> simp [h]

private lemma computableIn_turingJoin_left (f g : ℕ → ℕ) :
    ComputableIn {((f : ℕ →. ℕ).turingJoin (g : ℕ →. ℕ))} f :=
  ((Nat.RecursiveIn.oracle _ rfl).comp_primrec
    (Primrec.nat_iff.mp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))).map_primrec
      (Primrec.nat_iff.mp (Primrec.nat_div.comp Primrec.id (Primrec.const 2))) |>.of_eq
      fun n ↦ by simp [PFun.turingJoin_two_mul]

private lemma computableIn_turingJoin_right (f g : ℕ → ℕ) :
    ComputableIn {((f : ℕ →. ℕ).turingJoin (g : ℕ →. ℕ))} g :=
  ((Nat.RecursiveIn.oracle _ rfl).comp_primrec
    (Primrec.nat_iff.mp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1)))).map_primrec
      (Primrec.nat_iff.mp (Primrec.nat_div.comp Primrec.id (Primrec.const 2))) |>.of_eq
      fun n ↦ by simp [PFun.turingJoin_two_mul_add_one]; omega

private lemma codedMapFun_congr_idx {S G : Type*} {A : S → Type*} {B : G → Type*}
    (ι_A : ∀ x, A x ↪ ℕ) (ι_B : ∀ g, B g ↪ ℕ)
    (θ : S → G) (ψ : ∀ x : S, A x → B (θ x))
    {x₁ x₂ : S} (h : x₁ = x₂) (n : ℕ) :
    codedMapFun (ι_A x₁) (ι_B (θ x₁)) (ψ x₁) n =
      codedMapFun (ι_A x₂) (ι_B (θ x₂)) (ψ x₂) n := by
  subst h; rfl

private lemma codedMapFun_conj_eq {M₁ M₂ N₁ N₂ : Type*}
    {ι_M₁ : M₁ ↪ ℕ} {ι_M₂ : M₂ ↪ ℕ} {ι_N₁ : N₁ ↪ ℕ} {ι_N₂ : N₂ ↪ ℕ}
    (e₁ : M₁ ≃ M₂) (e₂ : N₁ ≃ N₂)
    (he₁ : ∀ x : M₁, ι_M₂ (e₁ x) = ι_M₁ x)
    (he₂ : ∀ y : N₁, ι_N₂ (e₂ y) = ι_N₁ y)
    (f : M₁ → N₁) :
    codedMapFun ι_M₂ ι_N₂ (fun u ↦ e₂ (f (e₁.symm u))) = codedMapFun ι_M₁ ι_N₁ f := by
  ext n
  by_cases hn : n ∈ Set.range ι_M₁
  · obtain ⟨x, rfl⟩ := hn
    rw [← he₁ x, codedMapFun_apply, he₁ x, codedMapFun_apply, e₁.symm_apply_apply, he₂]
  · have hn₂ : n ∉ Set.range ι_M₂ := by
      rintro ⟨u, rfl⟩
      exact hn ⟨e₁.symm u, by rw [← he₁, e₁.apply_symm_apply]⟩
    rw [codedMapFun_of_notMem _ _ _ hn₂, codedMapFun_of_notMem _ _ _ hn]

private lemma pair_zero_notMem_compCarrierTagEmb {S : Type*} {A : S → Type*}
    {ι_S : S ↪ ℕ} {ι_A : ∀ x, A x ↪ ℕ} {n : ℕ} (hn : n ∉ Set.range ι_S) :
    Nat.pair 0 n ∉ Set.range (compCarrierTagEmb ι_S ι_A) := by
  rintro ⟨x | ⟨x, a⟩, hz⟩
  · simp only [compCarrierTagEmb_inl, Nat.pair_eq_pair, true_and] at hz
    exact hn ⟨x, hz⟩
  · simp only [compCarrierTagEmb_inr, Nat.pair_eq_pair] at hz
    omega

private lemma pair_one_notMem_compCarrierTagEmb {S : Type*} {A : S → Type*}
    {ι_S : S ↪ ℕ} {ι_A : ∀ x, A x ↪ ℕ} {q : ℕ}
    (hq : ¬ ∃ x : S, ι_S x = q.unpair.1 ∧ q.unpair.2 ∈ Set.range (ι_A x)) :
    Nat.pair 1 q ∉ Set.range (compCarrierTagEmb ι_S ι_A) := by
  rintro ⟨x | ⟨x, a⟩, hz⟩
  · simp only [compCarrierTagEmb_inl, Nat.pair_eq_pair] at hz
    omega
  · simp only [compCarrierTagEmb_inr, Nat.pair_eq_pair, true_and] at hz
    subst hz
    exact hq ⟨x, by simp, ⟨a, by simp⟩⟩

end Helpers

/-! ### 1. Lower Degree Bounds Along `compCarrierTagEmb` and `ComputableCopy.composite` -/

section LowerDegreeBounds

/-- Every composite isomorphism `ρ` computes its induced base isomorphism `compositeBaseEquiv ρ`
along `compCarrierTagEmb`. -/
theorem codedMapDeg_compositeBaseEquiv_le {L_S L_C : Language.{0, 0}} [L_S.IsRelational]
    {S G : Type*} {A : S → Type*} {B : G → Type*}
    [L_S.Structure S] [L_S.Structure G] [∀ x, L_C.Structure (A x)] [∀ g, L_C.Structure (B g)]
    (ι_S : S ↪ ℕ) (ι_G : G ↪ ℕ) (ι_A : ∀ x, A x ↪ ℕ) (ι_B : ∀ g, B g ↪ ℕ)
    (ρ : @Language.Equiv (compositeLanguage L_S L_C)
      (CompositeCarrier S A) (CompositeCarrier G B)
      (compositeStructure L_S L_C S A) (compositeStructure L_S L_C G B)) :
    codedMapDeg ι_S ι_G (compositeBaseEquiv ρ) ≤
      codedMapDeg (compCarrierTagEmb ι_S ι_A) (compCarrierTagEmb ι_G ι_B) ρ := by
  let cRho := codedMapFun (compCarrierTagEmb ι_S ι_A) (compCarrierTagEmb ι_G ι_B) ρ
  rw [codedMapDeg_def, codedMapDeg_def, TuringDegree.ofFun_eq_ofPFun_coe cRho,
    TuringDegree.ofFun_le_ofPFun_iff]
  have hq : ComputableIn {(cRho : ℕ →. ℕ)} fun n : ℕ ↦ cRho (Nat.pair 0 n) :=
    (computableIn_self cRho).comp
      (computableIn_natPair (Primrec.const 0).computableIn Primrec.id.computableIn)
  have hdec : ComputableIn {(cRho : ℕ →. ℕ)} fun n : ℕ ↦
      if cRho (Nat.pair 0 n) = 0 then 0 else (cRho (Nat.pair 0 n) - 1).unpair.2 + 1 :=
    computableIn_if
      (((Primrec.eq (α := ℕ)).decide.comp Primrec.id (Primrec.const 0)).computableIn.comp hq)
      (Primrec.const 0).computableIn
      ((Primrec.succ.comp
        (Primrec.snd.comp (Primrec.unpair.comp Primrec.pred))).computableIn.comp hq)
  refine hdec.of_eq fun n ↦ ?_
  by_cases hn : n ∈ Set.range ι_S
  · obtain ⟨x, rfl⟩ := hn
    have hc : cRho (Nat.pair 0 (ι_S x)) = Nat.pair 0 (ι_G (compositeBaseEquiv ρ x)) + 1 := by
      change codedMapFun (compCarrierTagEmb ι_S ι_A) (compCarrierTagEmb ι_G ι_B) ρ
          (compCarrierTagEmb ι_S ι_A (Sum.inl x)) = _
      rw [codedMapFun_apply, compositeBaseEquiv_inl, compCarrierTagEmb_inl]
    simp [hc]
  · have hc : cRho (Nat.pair 0 n) = 0 :=
      codedMapFun_of_notMem _ _ _ (pair_zero_notMem_compCarrierTagEmb hn)
    simp [hc, hn]

/-- Every composite isomorphism `ρ` computes each induced fiber isomorphism
`compositeFiberEquiv ρ x` along `compCarrierTagEmb`. -/
theorem codedMapDeg_compositeFiberEquiv_le {L_S L_C : Language.{0, 0}}
    [L_S.IsRelational] [L_C.IsRelational] [IsEmpty (L_C.Relations 0)]
    {S G : Type*} {A : S → Type*} {B : G → Type*}
    [L_S.Structure S] [L_S.Structure G] [∀ x, L_C.Structure (A x)] [∀ g, L_C.Structure (B g)]
    (ι_S : S ↪ ℕ) (ι_G : G ↪ ℕ) (ι_A : ∀ x, A x ↪ ℕ) (ι_B : ∀ g, B g ↪ ℕ)
    (ρ : @Language.Equiv (compositeLanguage L_S L_C)
      (CompositeCarrier S A) (CompositeCarrier G B)
      (compositeStructure L_S L_C S A) (compositeStructure L_S L_C G B))
    (x : S) :
    codedMapDeg (ι_A x) (ι_B (compositeBaseEquiv ρ x)) (compositeFiberEquiv ρ x) ≤
      codedMapDeg (compCarrierTagEmb ι_S ι_A) (compCarrierTagEmb ι_G ι_B) ρ := by
  let cRho := codedMapFun (compCarrierTagEmb ι_S ι_A) (compCarrierTagEmb ι_G ι_B) ρ
  rw [codedMapDeg_def, codedMapDeg_def, TuringDegree.ofFun_eq_ofPFun_coe cRho,
    TuringDegree.ofFun_le_ofPFun_iff]
  have hq : ComputableIn {(cRho : ℕ →. ℕ)} fun n : ℕ ↦
      cRho (Nat.pair 1 (Nat.pair (ι_S x) n)) :=
    (computableIn_self cRho).comp
      (computableIn_natPair (Primrec.const 1).computableIn
        (computableIn_natPair (Primrec.const (ι_S x)).computableIn Primrec.id.computableIn))
  have hdec : ComputableIn {(cRho : ℕ →. ℕ)} fun n : ℕ ↦
      if cRho (Nat.pair 1 (Nat.pair (ι_S x) n)) = 0 then 0
      else (cRho (Nat.pair 1 (Nat.pair (ι_S x) n)) - 1).unpair.2.unpair.2 + 1 :=
    computableIn_if
      (((Primrec.eq (α := ℕ)).decide.comp Primrec.id (Primrec.const 0)).computableIn.comp hq)
      (Primrec.const 0).computableIn
      ((Primrec.succ.comp (Primrec.snd.comp (Primrec.unpair.comp
        (Primrec.snd.comp (Primrec.unpair.comp Primrec.pred))))).computableIn.comp hq)
  refine hdec.of_eq fun n ↦ ?_
  by_cases hn : n ∈ Set.range (ι_A x)
  · obtain ⟨a, rfl⟩ := hn
    have hc : cRho (Nat.pair 1 (Nat.pair (ι_S x) (ι_A x a))) =
        Nat.pair 1 (Nat.pair (ι_G (compositeBaseEquiv ρ x))
          (ι_B (compositeBaseEquiv ρ x) (compositeFiberEquiv ρ x a))) + 1 := by
      change codedMapFun (compCarrierTagEmb ι_S ι_A) (compCarrierTagEmb ι_G ι_B) ρ
          (compCarrierTagEmb ι_S ι_A (Sum.inr ⟨x, a⟩)) = _
      rw [codedMapFun_apply, compositeFiberEquiv_inr, compCarrierTagEmb_inr]
    simp [hc]
  · have hnot : Nat.pair 1 (Nat.pair (ι_S x) n) ∉ Set.range (compCarrierTagEmb ι_S ι_A) := by
      refine pair_one_notMem_compCarrierTagEmb ?_
      rintro ⟨x', hx', ha⟩
      simp only [Nat.unpair_pair] at hx' ha
      obtain rfl : x' = x := ι_S.injective hx'
      exact hn ha
    have hc : cRho (Nat.pair 1 (Nat.pair (ι_S x) n)) = 0 :=
      codedMapFun_of_notMem _ _ _ hnot
    simp [hc, hn]

section CopyLevelLowerBounds

variable {L_S L_C : Language.{0, 0}} [ComputableLanguage L_S] [ComputableLanguage L_C]
  [L_S.IsRelational] [IsEmpty (L_C.Relations 0)]
  {S G : ComputableCopy L_S}
  {A : S.carrier → ComputableCopy L_C} {B : G.carrier → ComputableCopy L_C}

/-- Induced base isomorphism `S.carrier ≃[L_S] G.carrier` extracted from an isomorphism between
composite computable copies `ComputableCopy.composite S A hA` and
`ComputableCopy.composite G B hB`. -/
noncomputable def ComputableCopy.compositeBaseEquiv
    {hA : ComputableCopy.IsUniformlyComputableOn S.carrier A}
    {hB : ComputableCopy.IsUniformlyComputableOn G.carrier B}
    (ρ : (ComputableCopy.composite S A hA).carrier ≃[compositeLanguage L_S L_C]
      (ComputableCopy.composite G B hB).carrier) :
    S.carrier ≃[L_S] G.carrier :=
  let _ := compositeStructure L_S L_C S.carrier (fun x ↦ (A x).carrier)
  let _ := compositeStructure L_S L_C G.carrier (fun g ↦ (B g).carrier)
  FirstOrder.Language.compositeBaseEquiv
    ((ComputableCopy.compositeEquiv G B hB).symm.comp
      (ρ.comp (ComputableCopy.compositeEquiv S A hA)))

/-- Induced fiber isomorphism `(A x).carrier ≃[L_C] (B (compositeBaseEquiv ρ x)).carrier`
extracted from an isomorphism between composite computable copies. -/
noncomputable def ComputableCopy.compositeFiberEquiv [L_C.IsRelational]
    {hA : ComputableCopy.IsUniformlyComputableOn S.carrier A}
    {hB : ComputableCopy.IsUniformlyComputableOn G.carrier B}
    (ρ : (ComputableCopy.composite S A hA).carrier ≃[compositeLanguage L_S L_C]
      (ComputableCopy.composite G B hB).carrier)
    (x : S.carrier) :
    (A x).carrier ≃[L_C] (B (ComputableCopy.compositeBaseEquiv ρ x)).carrier :=
  let _ := compositeStructure L_S L_C S.carrier (fun x ↦ (A x).carrier)
  let _ := compositeStructure L_S L_C G.carrier (fun g ↦ (B g).carrier)
  FirstOrder.Language.compositeFiberEquiv
    ((ComputableCopy.compositeEquiv G B hB).symm.comp
      (ρ.comp (ComputableCopy.compositeEquiv S A hA))) x

/-- Assembles an isomorphism between composite computable copies
`ComputableCopy.composite S A hA` and `ComputableCopy.composite G B hB` from a base
isomorphism `θ` and fiber isomorphisms `ψ`. -/
noncomputable def ComputableCopy.compositeIsoOfFamily
    (hA : ComputableCopy.IsUniformlyComputableOn S.carrier A)
    (hB : ComputableCopy.IsUniformlyComputableOn G.carrier B)
    (θ : S.carrier ≃[L_S] G.carrier)
    (ψ : ∀ x : S.carrier, (A x).carrier ≃[L_C] (B (θ x)).carrier) :
    (ComputableCopy.composite S A hA).carrier ≃[compositeLanguage L_S L_C]
      (ComputableCopy.composite G B hB).carrier :=
  let _ := compositeStructure L_S L_C S.carrier (fun x ↦ (A x).carrier)
  let _ := compositeStructure L_S L_C G.carrier (fun g ↦ (B g).carrier)
  (ComputableCopy.compositeEquiv G B hB).comp
    ((FirstOrder.Language.compositeIsoOfFamily θ ψ).comp
      (ComputableCopy.compositeEquiv S A hA).symm)

/-- Canonical bijection between composite copy isomorphisms and pairs `(θ, ψ)` of a base copy
isomorphism and fiber copy isomorphisms. -/
noncomputable def ComputableCopy.compositeIsoEquiv [L_C.IsRelational]
    (hA : ComputableCopy.IsUniformlyComputableOn S.carrier A)
    (hB : ComputableCopy.IsUniformlyComputableOn G.carrier B) :
    ((ComputableCopy.composite S A hA).carrier ≃[compositeLanguage L_S L_C]
      (ComputableCopy.composite G B hB).carrier) ≃
    Σ θ : S.carrier ≃[L_S] G.carrier,
      ∀ x : S.carrier, (A x).carrier ≃[L_C] (B (θ x)).carrier where
  toFun ρ := ⟨ComputableCopy.compositeBaseEquiv ρ, ComputableCopy.compositeFiberEquiv ρ⟩
  invFun p := ComputableCopy.compositeIsoOfFamily hA hB p.1 p.2
  left_inv ρ := by
    let _ := compositeStructure L_S L_C S.carrier (fun x ↦ (A x).carrier)
    let _ := compositeStructure L_S L_C G.carrier (fun g ↦ (B g).carrier)
    let eS := ComputableCopy.compositeEquiv S A hA
    let eG := ComputableCopy.compositeEquiv G B hB
    let ρ₀ := eG.symm.comp (ρ.comp eS)
    have h₀ : FirstOrder.Language.compositeIsoOfFamily
        (FirstOrder.Language.compositeBaseEquiv ρ₀)
        (FirstOrder.Language.compositeFiberEquiv ρ₀) = ρ₀ :=
      (FirstOrder.Language.compositeEquiv (L_S := L_S) (L_C := L_C)).left_inv ρ₀
    apply FirstOrder.Language.Equiv.ext
    intro u
    change eG (FirstOrder.Language.compositeIsoOfFamily
      (FirstOrder.Language.compositeBaseEquiv ρ₀)
      (FirstOrder.Language.compositeFiberEquiv ρ₀) (eS.symm u)) = ρ u
    rw [h₀]; simp [ρ₀]
  right_inv p := by
    let _ := compositeStructure L_S L_C S.carrier (fun x ↦ (A x).carrier)
    let _ := compositeStructure L_S L_C G.carrier (fun g ↦ (B g).carrier)
    let eS := ComputableCopy.compositeEquiv S A hA
    let eG := ComputableCopy.compositeEquiv G B hB
    have hconj : eG.symm.comp
        ((eG.comp ((FirstOrder.Language.compositeIsoOfFamily p.1 p.2).comp eS.symm)).comp eS) =
        FirstOrder.Language.compositeIsoOfFamily p.1 p.2 := by
      apply FirstOrder.Language.Equiv.ext; intro z; simp
    change FirstOrder.Language.compositeEquiv (eG.symm.comp
      ((eG.comp ((FirstOrder.Language.compositeIsoOfFamily p.1 p.2).comp eS.symm)).comp eS)) = p
    rw [hconj]
    exact (FirstOrder.Language.compositeEquiv (L_S := L_S) (L_C := L_C)
      (S := S.carrier) (G := G.carrier)
      (A := fun x ↦ (A x).carrier) (B := fun g ↦ (B g).carrier)).right_inv p

@[simp, grind =]
theorem ComputableCopy.compositeIsoEquiv_apply [L_C.IsRelational]
    (hA : ComputableCopy.IsUniformlyComputableOn S.carrier A)
    (hB : ComputableCopy.IsUniformlyComputableOn G.carrier B)
    (ρ : (ComputableCopy.composite S A hA).carrier ≃[compositeLanguage L_S L_C]
      (ComputableCopy.composite G B hB).carrier) :
    ComputableCopy.compositeIsoEquiv hA hB ρ =
      ⟨ComputableCopy.compositeBaseEquiv ρ, ComputableCopy.compositeFiberEquiv ρ⟩ := rfl

@[simp, grind =]
theorem ComputableCopy.compositeIsoEquiv_symm_apply [L_C.IsRelational]
    (hA : ComputableCopy.IsUniformlyComputableOn S.carrier A)
    (hB : ComputableCopy.IsUniformlyComputableOn G.carrier B)
    (p : Σ θ : S.carrier ≃[L_S] G.carrier,
      ∀ x : S.carrier, (A x).carrier ≃[L_C] (B (θ x)).carrier) :
    (ComputableCopy.compositeIsoEquiv hA hB).symm p =
      ComputableCopy.compositeIsoOfFamily hA hB p.1 p.2 := rfl

private lemma isoDeg_composite_eq_codedMapDeg_carrier
    (hA : ComputableCopy.IsUniformlyComputableOn S.carrier A)
    (hB : ComputableCopy.IsUniformlyComputableOn G.carrier B)
    (ρ : (ComputableCopy.composite S A hA).carrier ≃[compositeLanguage L_S L_C]
      (ComputableCopy.composite G B hB).carrier) :
    let _ := compositeStructure L_S L_C S.carrier (fun x ↦ (A x).carrier)
    let _ := compositeStructure L_S L_C G.carrier (fun g ↦ (B g).carrier)
    (ComputableCopy.composite S A hA).isoDeg ρ =
      codedMapDeg (ComputableCopy.compositeEmb S A) (ComputableCopy.compositeEmb G B)
        ((ComputableCopy.compositeEquiv G B hB).symm.comp
          (ρ.comp (ComputableCopy.compositeEquiv S A hA))) := by
  let _ := compositeStructure L_S L_C S.carrier (fun x ↦ (A x).carrier)
  let _ := compositeStructure L_S L_C G.carrier (fun g ↦ (B g).carrier)
  let eS := ComputableCopy.compositeEquiv S A hA
  let eG := ComputableCopy.compositeEquiv G B hB
  let ρ₀ := eG.symm.comp (ρ.comp eS)
  dsimp only
  have hfun : (⇑ρ : (ComputableCopy.composite S A hA).carrier →
      (ComputableCopy.composite G B hB).carrier) =
      fun u ↦ eG.toEquiv (ρ₀ (eS.toEquiv.symm u)) := by
    ext u
    change (ρ u : ℕ) = (eG (eG.symm (ρ (eS (eS.symm u)))) : ℕ)
    simp
  rw [ComputableCopy.isoDeg_def, hfun, codedMapDeg_def, codedMapDeg_def]
  exact congrArg TuringDegree.ofFun
    (codedMapFun_conj_eq eS.toEquiv eG.toEquiv
      (ComputableCopy.compositeEquiv_val S A hA)
      (ComputableCopy.compositeEquiv_val G B hB) (⇑ρ₀))

/-- Copy-level lower degree bound: the degree of the induced base isomorphism is at most the
degree of the composite isomorphism `ρ`. -/
theorem isoDeg_compositeBaseEquiv_le
    {hA : ComputableCopy.IsUniformlyComputableOn S.carrier A}
    {hB : ComputableCopy.IsUniformlyComputableOn G.carrier B}
    (ρ : (ComputableCopy.composite S A hA).carrier ≃[compositeLanguage L_S L_C]
      (ComputableCopy.composite G B hB).carrier) :
    S.isoDeg (ComputableCopy.compositeBaseEquiv ρ) ≤
      (ComputableCopy.composite S A hA).isoDeg ρ := by
  let _ := compositeStructure L_S L_C S.carrier (fun x ↦ (A x).carrier)
  let _ := compositeStructure L_S L_C G.carrier (fun g ↦ (B g).carrier)
  rw [isoDeg_composite_eq_codedMapDeg_carrier hA hB ρ]
  exact codedMapDeg_compositeBaseEquiv_le
    ⟨Subtype.val, Subtype.val_injective⟩ ⟨Subtype.val, Subtype.val_injective⟩
    (fun x ↦ (⟨Subtype.val, Subtype.val_injective⟩ : (A x).carrier ↪ ℕ))
    (fun g ↦ (⟨Subtype.val, Subtype.val_injective⟩ : (B g).carrier ↪ ℕ)) _

/-- Copy-level lower degree bound: for every base vertex `x : S.carrier`, the degree of the
induced fiber isomorphism at `x` is at most the degree of the composite isomorphism `ρ`. -/
theorem isoDeg_compositeFiberEquiv_le [L_C.IsRelational]
    {hA : ComputableCopy.IsUniformlyComputableOn S.carrier A}
    {hB : ComputableCopy.IsUniformlyComputableOn G.carrier B}
    (ρ : (ComputableCopy.composite S A hA).carrier ≃[compositeLanguage L_S L_C]
      (ComputableCopy.composite G B hB).carrier)
    (x : S.carrier) :
    (A x).isoDeg (ComputableCopy.compositeFiberEquiv ρ x) ≤
      (ComputableCopy.composite S A hA).isoDeg ρ := by
  let _ := compositeStructure L_S L_C S.carrier (fun x ↦ (A x).carrier)
  let _ := compositeStructure L_S L_C G.carrier (fun g ↦ (B g).carrier)
  rw [isoDeg_composite_eq_codedMapDeg_carrier hA hB ρ]
  exact codedMapDeg_compositeFiberEquiv_le
    ⟨Subtype.val, Subtype.val_injective⟩ ⟨Subtype.val, Subtype.val_injective⟩
    (fun y ↦ (⟨Subtype.val, Subtype.val_injective⟩ : (A y).carrier ↪ ℕ))
    (fun g ↦ (⟨Subtype.val, Subtype.val_injective⟩ : (B g).carrier ↪ ℕ)) _ x

end CopyLevelLowerBounds

end LowerDegreeBounds

/-! ### 2. Upper Degree Bounds for `compositeIsoOfFamily` -/

section UpperDegreeBounds

/-- Uniform totalized coding `ℕ → ℕ` of a fiberwise map family `ψ : ∀ x : S, A x → B (θ x)` on
Cantor-paired inputs `Nat.pair (ι_S x) (ι_A x a)`, returning `0` outside valid `(x, a)`
codes. -/
noncomputable def familyFiberCodedMap {S G : Type*} {A : S → Type*} {B : G → Type*}
    (ι_S : S ↪ ℕ) (ι_A : ∀ x, A x ↪ ℕ) (ι_B : ∀ g, B g ↪ ℕ)
    (θ : S → G) (ψ : ∀ x : S, A x → B (θ x)) : ℕ → ℕ :=
  fun p ↦ by
    classical
    exact if hx : ∃ x : S, ι_S x = p.unpair.1 then
      codedMapFun (ι_A hx.choose) (ι_B (θ hx.choose)) (ψ hx.choose) p.unpair.2
    else 0

theorem familyFiberCodedMap_def {S G : Type*} {A : S → Type*} {B : G → Type*}
    (ι_S : S ↪ ℕ) (ι_A : ∀ x, A x ↪ ℕ) (ι_B : ∀ g, B g ↪ ℕ)
    (θ : S → G) (ψ : ∀ x : S, A x → B (θ x)) (p : ℕ) :
    familyFiberCodedMap ι_S ι_A ι_B θ ψ p =
      let : Decidable (∃ x : S, ι_S x = p.unpair.1) := Classical.propDecidable _
      if hx : ∃ x : S, ι_S x = p.unpair.1 then
        codedMapFun (ι_A hx.choose) (ι_B (θ hx.choose)) (ψ hx.choose) p.unpair.2
      else 0 := by classical rfl

@[simp, grind =]
theorem familyFiberCodedMap_pair {S G : Type*} {A : S → Type*} {B : G → Type*}
    (ι_S : S ↪ ℕ) (ι_A : ∀ x, A x ↪ ℕ) (ι_B : ∀ g, B g ↪ ℕ)
    (θ : S → G) (ψ : ∀ x : S, A x → B (θ x)) (x : S) (n : ℕ) :
    familyFiberCodedMap ι_S ι_A ι_B θ ψ (Nat.pair (ι_S x) n) =
      codedMapFun (ι_A x) (ι_B (θ x)) (ψ x) n := by
  classical
  have hex : ∃ x' : S, ι_S x' = (Nat.pair (ι_S x) n).unpair.1 := ⟨x, by simp⟩
  dsimp only [familyFiberCodedMap]
  split_ifs
  have hxeq : hex.choose = x :=
    ι_S.injective (hex.choose_spec.trans (congrArg Prod.fst (Nat.unpair_pair (ι_S x) n)))
  exact (codedMapFun_congr_idx ι_A ι_B θ ψ hxeq _).trans (by simp)

@[simp, grind =]
theorem familyFiberCodedMap_of_notMem {S G : Type*} {A : S → Type*} {B : G → Type*}
    (ι_S : S ↪ ℕ) (ι_A : ∀ x, A x ↪ ℕ) (ι_B : ∀ g, B g ↪ ℕ)
    (θ : S → G) (ψ : ∀ x : S, A x → B (θ x)) {p : ℕ}
    (hp : p.unpair.1 ∉ Set.range ι_S) :
    familyFiberCodedMap ι_S ι_A ι_B θ ψ p = 0 := by
  classical
  dsimp only [familyFiberCodedMap]
  split_ifs with hx <;> [exact absurd hx hp; rfl]

theorem familyFiberCodedMap_ne_zero_iff {S G : Type*} {A : S → Type*} {B : G → Type*}
    (ι_S : S ↪ ℕ) (ι_A : ∀ x, A x ↪ ℕ) (ι_B : ∀ g, B g ↪ ℕ)
    (θ : S → G) (ψ : ∀ x : S, A x → B (θ x)) (p : ℕ) :
    familyFiberCodedMap ι_S ι_A ι_B θ ψ p ≠ 0 ↔
      ∃ x : S, ι_S x = p.unpair.1 ∧ p.unpair.2 ∈ Set.range (ι_A x) := by
  constructor
  · intro hne
    by_cases hp : p.unpair.1 ∈ Set.range ι_S
    · obtain ⟨x, hx⟩ := hp
      have hpEq : p = Nat.pair (ι_S x) p.unpair.2 := by rw [hx, Nat.pair_unpair]
      rw [hpEq, familyFiberCodedMap_pair, codedMapFun_ne_zero_iff] at hne
      exact ⟨x, hx, hne⟩
    · exact absurd (familyFiberCodedMap_of_notMem ι_S ι_A ι_B θ ψ hp) hne
  · rintro ⟨x, hx, ha⟩
    have hpEq : p = Nat.pair (ι_S x) p.unpair.2 := by rw [hx, Nat.pair_unpair]
    rw [hpEq, familyFiberCodedMap_pair]
    exact (codedMapFun_ne_zero_iff _ _ _ _).mpr ha

/-- Upper degree bound for `compositeIsoOfFamily θ ψ`: the composite isomorphism is Turing
reducible to the join of `codedMapDeg ι_S ι_G θ` and the uniform fiber map
`familyFiberCodedMap ι_S ι_A ι_B θ (fun x ↦ ψ x)`. -/
theorem codedMapDeg_compositeIsoOfFamily_le {L_S L_C : Language.{0, 0}}
    [IsEmpty (L_C.Relations 0)]
    {S G : Type*} {A : S → Type*} {B : G → Type*}
    [L_S.Structure S] [L_S.Structure G] [∀ x, L_C.Structure (A x)] [∀ g, L_C.Structure (B g)]
    (ι_S : S ↪ ℕ) (ι_G : G ↪ ℕ) (ι_A : ∀ x, A x ↪ ℕ) (ι_B : ∀ g, B g ↪ ℕ)
    (θ : S ≃[L_S] G) (ψ : ∀ x : S, A x ≃[L_C] B (θ x)) :
    codedMapDeg (compCarrierTagEmb ι_S ι_A) (compCarrierTagEmb ι_G ι_B)
      (compositeIsoOfFamily θ ψ) ≤
      codedMapDeg ι_S ι_G θ ⊔
        TuringDegree.ofFun (familyFiberCodedMap ι_S ι_A ι_B θ fun x ↦ ψ x) := by
  let cBase := codedMapFun ι_S ι_G θ
  let cFib := familyFiberCodedMap ι_S ι_A ι_B θ fun x ↦ ψ x
  let joinOr : ℕ →. ℕ := (cBase : ℕ →. ℕ).turingJoin (cFib : ℕ →. ℕ)
  rw [codedMapDeg_def, codedMapDeg_def, TuringDegree.ofFun_eq_ofPFun_coe cBase,
    TuringDegree.ofFun_eq_ofPFun_coe cFib, TuringDegree.ofPFun_sup_ofPFun,
    TuringDegree.ofFun_le_ofPFun_iff]
  have hcBase : ComputableIn {joinOr} cBase := computableIn_turingJoin_left cBase cFib
  have hcFib : ComputableIn {joinOr} cFib := computableIn_turingJoin_right cBase cFib
  have htag : ComputableIn {joinOr} fun z : ℕ ↦ z.unpair.1 :=
    (Primrec.fst.comp Primrec.unpair).computableIn
  have hbody : ComputableIn {joinOr} fun z : ℕ ↦ z.unpair.2 :=
    (Primrec.snd.comp Primrec.unpair).computableIn
  have hcb : ComputableIn {joinOr} fun z : ℕ ↦ cBase z.unpair.2 := hcBase.comp hbody
  have hcf : ComputableIn {joinOr} fun z : ℕ ↦ cFib z.unpair.2 := hcFib.comp hbody
  have hcb1 : ComputableIn {joinOr} fun z : ℕ ↦ cBase z.unpair.2.unpair.1 :=
    hcBase.comp ((Primrec.fst.comp Primrec.unpair).computableIn.comp hbody)
  have hbr0 : ComputableIn {joinOr} fun z : ℕ ↦
      if cBase z.unpair.2 = 0 then 0 else Nat.pair 0 (cBase z.unpair.2 - 1) + 1 :=
    computableIn_if
      (((Primrec.eq (α := ℕ)).decide.comp Primrec.id (Primrec.const 0)).computableIn.comp hcb)
      (Primrec.const 0).computableIn
      (Primrec.succ.computableIn.comp <|
        computableIn_natPair (Primrec.const 0).computableIn
          (Primrec.pred.computableIn.comp hcb))
  have hbr1 : ComputableIn {joinOr} fun z : ℕ ↦
      if cFib z.unpair.2 = 0 then 0
      else Nat.pair 1 (Nat.pair (cBase z.unpair.2.unpair.1 - 1) (cFib z.unpair.2 - 1)) + 1 :=
    computableIn_if
      (((Primrec.eq (α := ℕ)).decide.comp Primrec.id (Primrec.const 0)).computableIn.comp hcf)
      (Primrec.const 0).computableIn
      (Primrec.succ.computableIn.comp
        (computableIn_natPair (Primrec.const 1).computableIn
          (computableIn_natPair
            (Primrec.pred.computableIn.comp hcb1)
            (Primrec.pred.computableIn.comp hcf))))
  have hout : ComputableIn {joinOr} fun z : ℕ ↦
      if z.unpair.1 = 0 then
        if cBase z.unpair.2 = 0 then 0 else Nat.pair 0 (cBase z.unpair.2 - 1) + 1
      else if z.unpair.1 = 1 then
        if cFib z.unpair.2 = 0 then 0
        else Nat.pair 1 (Nat.pair (cBase z.unpair.2.unpair.1 - 1) (cFib z.unpair.2 - 1)) + 1
      else 0 :=
    computableIn_if
      (((Primrec.eq (α := ℕ)).decide.comp Primrec.id (Primrec.const 0)).computableIn.comp htag)
      hbr0 <|
      computableIn_if
        (((Primrec.eq (α := ℕ)).decide.comp Primrec.id
          (Primrec.const 1)).computableIn.comp htag)
        hbr1 (Primrec.const 0).computableIn
  refine hout.of_eq fun z ↦ ?_
  simp only [Part.some_inj]
  by_cases hz0 : z.unpair.1 = 0
  · have hzEq : z = Nat.pair 0 z.unpair.2 := by rw [← hz0, Nat.pair_unpair]
    simp only [hz0, ↓reduceIte]
    by_cases hm : z.unpair.2 ∈ Set.range ι_S
    · obtain ⟨x, hx⟩ := hm
      have hzInl : z = compCarrierTagEmb ι_S ι_A (Sum.inl x) := by
        rw [hzEq, ← hx, compCarrierTagEmb_inl]
      have hcbx : cBase z.unpair.2 = ι_G (θ x) + 1 := by
        rw [← hx]; exact codedMapFun_apply ι_S ι_G θ x
      rw [hcbx]
      conv_rhs => rw [hzInl, codedMapFun_apply, compositeIsoOfFamily_inl, compCarrierTagEmb_inl]
      simp
    · have hnot : z ∉ Set.range (compCarrierTagEmb ι_S ι_A) :=
        hzEq ▸ pair_zero_notMem_compCarrierTagEmb hm
      have hcb0 : cBase z.unpair.2 = 0 := codedMapFun_of_notMem _ _ _ hm
      rw [hcb0, codedMapFun_of_notMem _ _ _ hnot]
      simp
  · simp only [hz0, ↓reduceIte]
    by_cases hz1 : z.unpair.1 = 1
    · have hzEq : z = Nat.pair 1 z.unpair.2 := by rw [← hz1, Nat.pair_unpair]
      simp only [hz1, ↓reduceIte]
      by_cases hf : cFib z.unpair.2 = 0
      · have hnotFib : ¬ ∃ x : S,
            ι_S x = z.unpair.2.unpair.1 ∧ z.unpair.2.unpair.2 ∈ Set.range (ι_A x) :=
          fun hex ↦ ((familyFiberCodedMap_ne_zero_iff ι_S ι_A ι_B θ _ z.unpair.2).mpr hex) hf
        have hnot : z ∉ Set.range (compCarrierTagEmb ι_S ι_A) :=
          hzEq ▸ pair_one_notMem_compCarrierTagEmb hnotFib
        rw [hf, codedMapFun_of_notMem _ _ _ hnot]
        simp
      · obtain ⟨x, hx, a, ha⟩ :=
          (familyFiberCodedMap_ne_zero_iff ι_S ι_A ι_B θ _ z.unpair.2).mp hf
        have hqEq : z.unpair.2 = Nat.pair (ι_S x) (ι_A x a) := by
          rw [hx, ha, Nat.pair_unpair]
        have hzInr : z = compCarrierTagEmb ι_S ι_A (Sum.inr ⟨x, a⟩) := by
          rw [hzEq, hqEq, compCarrierTagEmb_inr]
        have hcfx : cFib z.unpair.2 = ι_B (θ x) (ψ x a) + 1 := by
          dsimp only [cFib]
          rw [hqEq, familyFiberCodedMap_pair, codedMapFun_apply]
        have hcbx : cBase z.unpair.2.unpair.1 = ι_G (θ x) + 1 := by
          rw [← hx]; exact codedMapFun_apply ι_S ι_G θ x
        rw [hcfx, hcbx]
        conv_rhs =>
          rw [hzInr, codedMapFun_apply, compositeIsoOfFamily_inr, compCarrierTagEmb_inr]
        simp
    · have hnot : z ∉ Set.range (compCarrierTagEmb ι_S ι_A) := by
        rintro ⟨x | ⟨x, a⟩, rfl⟩
        · exact hz0 (by simp)
        · exact hz1 (by simp)
      simp [hz1, codedMapFun_of_notMem _ _ _ hnot]

/-- Over a finite base `S`, the degree of `familyFiberCodedMap` is bounded above by the finite
supremum of the individual fiber map degrees `codedMapDeg (ι_A x) (ι_B (θ x)) (ψ x)`. -/
theorem ofFun_familyFiberCodedMap_le_sup {S G : Type*} [Fintype S]
    {A : S → Type*} {B : G → Type*}
    (ι_S : S ↪ ℕ) (ι_A : ∀ x, A x ↪ ℕ) (ι_B : ∀ g, B g ↪ ℕ)
    (θ : S → G) (ψ : ∀ x : S, A x → B (θ x)) :
    TuringDegree.ofFun (familyFiberCodedMap ι_S ι_A ι_B θ ψ) ≤
      Finset.univ.sup (fun x : S ↦ codedMapDeg (ι_A x) (ι_B (θ x)) (ψ x)) := by
  classical
  let trunc : Finset S → ℕ → ℕ := fun s p ↦
    if hx : ∃ x ∈ s, ι_S x = p.unpair.1 then
      codedMapFun (ι_A hx.choose) (ι_B (θ hx.choose)) (ψ hx.choose) p.unpair.2
    else 0
  have htrunc : ∀ s : Finset S,
      TuringDegree.ofFun (trunc s) ≤
        s.sup (fun x : S ↦ codedMapDeg (ι_A x) (ι_B (θ x)) (ψ x)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h0 : trunc ∅ = fun _ ↦ 0 := by ext p; simp [trunc]
      rw [h0, Finset.sup_empty, TuringDegree.ofFun_eq_bot_iff.mpr (Computable.const 0)]
    | @insert x₀ s hx₀ ih =>
      let f₁ := codedMapFun (ι_A x₀) (ι_B (θ x₀)) (ψ x₀)
      let f₂ := trunc s
      have hEq : trunc (insert x₀ s) = fun p ↦
          if p.unpair.1 = ι_S x₀ then f₁ p.unpair.2 else f₂ p := by
        ext p
        dsimp only [trunc, f₁, f₂]
        by_cases hp : p.unpair.1 = ι_S x₀
        · have hex : ∃ x ∈ insert x₀ s, ι_S x = p.unpair.1 :=
            ⟨x₀, Finset.mem_insert_self x₀ s, hp.symm⟩
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
          split_ifs
          exact codedMapFun_congr_idx ι_A ι_B θ ψ
            (ι_S.injective (hex.choose_spec.2.trans hp)) p.unpair.2
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
          by_cases hexS : ∃ x ∈ s, ι_S x = p.unpair.1
          · have ⟨w, hws, hwp⟩ := hexS
            have hexI : ∃ x ∈ insert x₀ s, ι_S x = p.unpair.1 :=
              ⟨w, Finset.mem_insert_of_mem hws, hwp⟩
            split_ifs
            exact codedMapFun_congr_idx ι_A ι_B θ ψ
              (ι_S.injective (hexI.choose_spec.2.trans hexS.choose_spec.2.symm)) p.unpair.2
          · have hnotI : ¬ ∃ x ∈ insert x₀ s, ι_S x = p.unpair.1 := by
              rintro ⟨w, hw, hwp⟩
              rcases Finset.mem_insert.mp hw with rfl | hws
              · exact hp hwp.symm
              · exact hexS ⟨w, hws, hwp⟩
            split_ifs
            rfl
      have hle : TuringDegree.ofFun (trunc (insert x₀ s)) ≤
          TuringDegree.ofFun f₁ ⊔ TuringDegree.ofFun f₂ := by
        let joinOr : ℕ →. ℕ := (f₁ : ℕ →. ℕ).turingJoin (f₂ : ℕ →. ℕ)
        rw [TuringDegree.ofFun_eq_ofPFun_coe f₁, TuringDegree.ofFun_eq_ofPFun_coe f₂,
          TuringDegree.ofPFun_sup_ofPFun, TuringDegree.ofFun_le_ofPFun_iff, hEq]
        exact computableIn_if
          (((Primrec.eq (α := ℕ)).decide.comp (Primrec.fst.comp Primrec.unpair)
            (Primrec.const (ι_S x₀))).computableIn)
          ((computableIn_turingJoin_left f₁ f₂).comp
            (Primrec.snd.comp Primrec.unpair).computableIn)
          (computableIn_turingJoin_right f₁ f₂)
      rw [Finset.sup_insert]
      exact hle.trans (sup_le_sup le_rfl ih)
  have huniv : familyFiberCodedMap ι_S ι_A ι_B θ ψ = trunc Finset.univ := by
    ext p
    dsimp only [familyFiberCodedMap, trunc]
    by_cases hex : ∃ x : S, ι_S x = p.unpair.1
    · have ⟨w, hw⟩ := hex
      have hexU : ∃ x ∈ (Finset.univ : Finset S), ι_S x = p.unpair.1 :=
        ⟨w, Finset.mem_univ w, hw⟩
      split_ifs
      exact codedMapFun_congr_idx ι_A ι_B θ ψ
        (ι_S.injective (hex.choose_spec.trans hexU.choose_spec.2.symm)) p.unpair.2
    · have hnotU : ¬ ∃ x ∈ (Finset.univ : Finset S), ι_S x = p.unpair.1 :=
        fun ⟨w, _, hw⟩ ↦ hex ⟨w, hw⟩
      split_ifs
      rfl
  rw [huniv]
  exact htrunc Finset.univ

/-- Over a finite base `S`, the degree of `compositeIsoOfFamily θ ψ` is bounded above by the
join of `codedMapDeg ι_S ι_G θ` and the finite supremum of the fiber isomorphism degrees. -/
theorem codedMapDeg_compositeIsoOfFamily_le_of_fintype {L_S L_C : Language.{0, 0}}
    [IsEmpty (L_C.Relations 0)]
    {S G : Type*} [Fintype S] {A : S → Type*} {B : G → Type*}
    [L_S.Structure S] [L_S.Structure G] [∀ x, L_C.Structure (A x)] [∀ g, L_C.Structure (B g)]
    (ι_S : S ↪ ℕ) (ι_G : G ↪ ℕ) (ι_A : ∀ x, A x ↪ ℕ) (ι_B : ∀ g, B g ↪ ℕ)
    (θ : S ≃[L_S] G) (ψ : ∀ x : S, A x ≃[L_C] B (θ x)) :
    codedMapDeg (compCarrierTagEmb ι_S ι_A) (compCarrierTagEmb ι_G ι_B)
      (compositeIsoOfFamily θ ψ) ≤
      codedMapDeg ι_S ι_G θ ⊔
        Finset.univ.sup (fun x : S ↦ codedMapDeg (ι_A x) (ι_B (θ x)) (ψ x)) :=
  (codedMapDeg_compositeIsoOfFamily_le ι_S ι_G ι_A ι_B θ ψ).trans
    (sup_le_sup le_rfl (ofFun_familyFiberCodedMap_le_sup ι_S ι_A ι_B θ fun x ↦ ψ x))

section CopyLevelUpperBounds

variable {L_S L_C : Language.{0, 0}} [ComputableLanguage L_S] [ComputableLanguage L_C]
  {S G : ComputableCopy L_S}
  {A : S.carrier → ComputableCopy L_C} {B : G.carrier → ComputableCopy L_C}

/-- Copy-level specialization of `familyFiberCodedMap` on `ComputableCopy` carriers. -/
noncomputable def ComputableCopy.familyFiberCodedMap
    (θ : S.carrier → G.carrier)
    (ψ : ∀ x : S.carrier, (A x).carrier → (B (θ x)).carrier) : ℕ → ℕ :=
  FirstOrder.Language.familyFiberCodedMap
    ⟨Subtype.val, Subtype.val_injective⟩
    (fun x ↦ (⟨Subtype.val, Subtype.val_injective⟩ : (A x).carrier ↪ ℕ))
    (fun g ↦ (⟨Subtype.val, Subtype.val_injective⟩ : (B g).carrier ↪ ℕ)) θ ψ

theorem ComputableCopy.familyFiberCodedMap_def
    (θ : S.carrier → G.carrier)
    (ψ : ∀ x : S.carrier, (A x).carrier → (B (θ x)).carrier) :
    ComputableCopy.familyFiberCodedMap θ ψ =
      FirstOrder.Language.familyFiberCodedMap
        ⟨Subtype.val, Subtype.val_injective⟩
        (fun x ↦ (⟨Subtype.val, Subtype.val_injective⟩ : (A x).carrier ↪ ℕ))
        (fun g ↦ (⟨Subtype.val, Subtype.val_injective⟩ : (B g).carrier ↪ ℕ)) θ ψ := rfl

@[simp, grind =]
theorem ComputableCopy.familyFiberCodedMap_pair
    (θ : S.carrier → G.carrier)
    (ψ : ∀ x : S.carrier, (A x).carrier → (B (θ x)).carrier)
    (x : S.carrier) (n : ℕ) :
    ComputableCopy.familyFiberCodedMap θ ψ (Nat.pair x.1 n) =
      codedMapFun (⟨Subtype.val, Subtype.val_injective⟩ : (A x).carrier ↪ ℕ)
        ⟨Subtype.val, Subtype.val_injective⟩ (ψ x) n :=
  FirstOrder.Language.familyFiberCodedMap_pair
    (⟨Subtype.val, Subtype.val_injective⟩ : S.carrier ↪ ℕ)
    (fun y ↦ (⟨Subtype.val, Subtype.val_injective⟩ : (A y).carrier ↪ ℕ))
    (fun g ↦ (⟨Subtype.val, Subtype.val_injective⟩ : (B g).carrier ↪ ℕ)) θ ψ x n

@[simp, grind =]
theorem ComputableCopy.familyFiberCodedMap_of_notMem
    (θ : S.carrier → G.carrier)
    (ψ : ∀ x : S.carrier, (A x).carrier → (B (θ x)).carrier)
    {p : ℕ} (hp : p.unpair.1 ∉ S.carrier) :
    ComputableCopy.familyFiberCodedMap θ ψ p = 0 := by
  have hnot : p.unpair.1 ∉ Set.range (⟨Subtype.val, Subtype.val_injective⟩ : S.carrier ↪ ℕ) :=
    fun ⟨⟨_, hk⟩, heq⟩ ↦ hp (heq ▸ hk)
  exact FirstOrder.Language.familyFiberCodedMap_of_notMem
    (⟨Subtype.val, Subtype.val_injective⟩ : S.carrier ↪ ℕ)
    (fun y ↦ (⟨Subtype.val, Subtype.val_injective⟩ : (A y).carrier ↪ ℕ))
    (fun g ↦ (⟨Subtype.val, Subtype.val_injective⟩ : (B g).carrier ↪ ℕ)) θ ψ hnot

/-- Copy-level upper degree bound for `ComputableCopy.compositeIsoOfFamily`. -/
theorem isoDeg_compositeIsoOfFamily_le [L_S.IsRelational] [IsEmpty (L_C.Relations 0)]
    (hA : ComputableCopy.IsUniformlyComputableOn S.carrier A)
    (hB : ComputableCopy.IsUniformlyComputableOn G.carrier B)
    (θ : S.carrier ≃[L_S] G.carrier)
    (ψ : ∀ x : S.carrier, (A x).carrier ≃[L_C] (B (θ x)).carrier) :
    (ComputableCopy.composite S A hA).isoDeg
      (ComputableCopy.compositeIsoOfFamily hA hB θ ψ) ≤
      S.isoDeg θ ⊔
        TuringDegree.ofFun
          (ComputableCopy.familyFiberCodedMap (A := A) (B := B) θ fun x ↦ ψ x) := by
  let _ := compositeStructure L_S L_C S.carrier (fun x ↦ (A x).carrier)
  let _ := compositeStructure L_S L_C G.carrier (fun g ↦ (B g).carrier)
  let eS := ComputableCopy.compositeEquiv S A hA
  let eG := ComputableCopy.compositeEquiv G B hB
  have hconj : eG.symm.comp ((ComputableCopy.compositeIsoOfFamily hA hB θ ψ).comp eS) =
      FirstOrder.Language.compositeIsoOfFamily θ ψ := by
    apply FirstOrder.Language.Equiv.ext
    intro z
    change eG.symm (eG (FirstOrder.Language.compositeIsoOfFamily θ ψ (eS.symm (eS z)))) = _
    simp
  rw [isoDeg_composite_eq_codedMapDeg_carrier hA hB
    (ComputableCopy.compositeIsoOfFamily hA hB θ ψ), hconj]
  exact codedMapDeg_compositeIsoOfFamily_le
    ⟨Subtype.val, Subtype.val_injective⟩ ⟨Subtype.val, Subtype.val_injective⟩
    (fun x ↦ (⟨Subtype.val, Subtype.val_injective⟩ : (A x).carrier ↪ ℕ))
    (fun g ↦ (⟨Subtype.val, Subtype.val_injective⟩ : (B g).carrier ↪ ℕ)) θ ψ

/-- Copy-level finite-base upper degree bound for `ComputableCopy.compositeIsoOfFamily`: when
`S.carrier` is a `Fintype`, the composite isomorphism degree is bounded above by the join of
`S.isoDeg θ` and `Finset.univ.sup (fun x ↦ (A x).isoDeg (ψ x))`. -/
theorem isoDeg_compositeIsoOfFamily_le_of_fintype (S : ComputableCopy L_S)
    {G : ComputableCopy L_S} {A : S.carrier → ComputableCopy L_C}
    {B : G.carrier → ComputableCopy L_C}
    [L_S.IsRelational] [IsEmpty (L_C.Relations 0)] [Fintype S.carrier]
    (hA : ComputableCopy.IsUniformlyComputableOn S.carrier A)
    (hB : ComputableCopy.IsUniformlyComputableOn G.carrier B)
    (θ : S.carrier ≃[L_S] G.carrier)
    (ψ : ∀ x : S.carrier, (A x).carrier ≃[L_C] (B (θ x)).carrier) :
    (ComputableCopy.composite S A hA).isoDeg
      (ComputableCopy.compositeIsoOfFamily hA hB θ ψ) ≤
      S.isoDeg θ ⊔ Finset.univ.sup (fun x : S.carrier ↦ (A x).isoDeg (ψ x)) :=
  (isoDeg_compositeIsoOfFamily_le hA hB θ ψ).trans
    (sup_le_sup le_rfl (ofFun_familyFiberCodedMap_le_sup
      ⟨Subtype.val, Subtype.val_injective⟩
      (fun x ↦ (⟨Subtype.val, Subtype.val_injective⟩ : (A x).carrier ↪ ℕ))
      (fun g ↦ (⟨Subtype.val, Subtype.val_injective⟩ : (B g).carrier ↪ ℕ))
      (⇑θ) fun x ↦ ⇑(ψ x)))

/-- Copy-level finite-base upper degree bound under `S.carrier.Finite`: if `S.isoDeg θ ≤ d` and
`(A x).isoDeg (ψ x) ≤ d` for every `x : S.carrier`, then the assembled composite isomorphism has
degree at most `d`. -/
theorem isoDeg_compositeIsoOfFamily_le_of_finite
    [L_S.IsRelational] [IsEmpty (L_C.Relations 0)] (hS : S.carrier.Finite)
    (hA : ComputableCopy.IsUniformlyComputableOn S.carrier A)
    (hB : ComputableCopy.IsUniformlyComputableOn G.carrier B)
    (θ : S.carrier ≃[L_S] G.carrier)
    (ψ : ∀ x : S.carrier, (A x).carrier ≃[L_C] (B (θ x)).carrier)
    {d : TuringDegree} (hθ : S.isoDeg θ ≤ d)
    (hψ : ∀ x : S.carrier, (A x).isoDeg (ψ x) ≤ d) :
    (ComputableCopy.composite S A hA).isoDeg
      (ComputableCopy.compositeIsoOfFamily hA hB θ ψ) ≤ d := by
  let _ : Fintype S.carrier := hS.fintype
  exact (isoDeg_compositeIsoOfFamily_le_of_fintype S hA hB θ ψ).trans
    (sup_le hθ (Finset.sup_le fun x _ ↦ hψ x))

end CopyLevelUpperBounds

end UpperDegreeBounds

/-! ### 3. Composite Copy Decomposition Over Computably Stable Bases -/

section ComputablyStableBase

/-- Pulling back a uniformly computable family `B : G.carrier → ComputableCopy L_C` along a
computable isomorphism `θ : S.carrier ≃[L_S] G.carrier` (`S.isoDeg θ = ⊥`) preserves uniform
computability on `S.carrier`. -/
theorem ComputableCopy.IsUniformlyComputableOn.comp_of_isoDeg_eq_bot
    {L_S L_C : Language.{0, 0}} [ComputableLanguage L_S] [ComputableLanguage L_C]
    {S G : ComputableCopy L_S} {B : G.carrier → ComputableCopy L_C}
    (hB : ComputableCopy.IsUniformlyComputableOn G.carrier B)
    (θ : S.carrier ≃[L_S] G.carrier) (hθ : S.isoDeg θ = ⊥) :
    ComputableCopy.IsUniformlyComputableOn S.carrier (fun x ↦ B (θ x)) := by
  have hcθ : Computable
      (codedMapFun (⟨Subtype.val, Subtype.val_injective⟩ : S.carrier ↪ ℕ)
        ⟨Subtype.val, Subtype.val_injective⟩ θ) := by
    rwa [ComputableCopy.isoDeg_def, codedMapDeg_def, TuringDegree.ofFun_eq_bot_iff] at hθ
  let θNat : ℕ → ℕ := fun n ↦
    codedMapFun (⟨Subtype.val, Subtype.val_injective⟩ : S.carrier ↪ ℕ)
      ⟨Subtype.val, Subtype.val_injective⟩ θ n - 1
  have hθNat : Computable θNat := Primrec.pred.to_comp.comp hcθ
  have hθVal : ∀ x : S.carrier, θNat x.1 = (θ x).1 := fun x ↦ by
    dsimp only [θNat]
    have happ := @codedMapFun_apply S.carrier G.carrier
      ⟨Subtype.val, Subtype.val_injective⟩ ⟨Subtype.val, Subtype.val_injective⟩ θ x
    dsimp only [Function.Embedding.coeFn_mk] at happ
    rw [happ]; simp
  have hmap : Computable fun p : ℕ × ℕ ↦ (θNat p.1, p.2) :=
    (hθNat.comp Computable.fst).pair Computable.snd
  have hpull : ∀ P : ComputableCopy L_C → Set ℕ,
      ComputablePred (fun q : ℕ × ℕ ↦ ∃ hg : q.1 ∈ G.carrier, q.2 ∈ P (B ⟨q.1, hg⟩)) →
      ComputablePred (fun p : ℕ × ℕ ↦ ∃ hs : p.1 ∈ S.carrier, p.2 ∈ P (B (θ ⟨p.1, hs⟩))) := by
    intro P hP
    refine (computablePred_and
      (computablePred_comp_pred (· ∈ S.carrier) S.carrier_computable Computable.fst)
      (computablePred_comp_pred _ hP hmap)).of_eq fun ⟨n, k⟩ ↦ ⟨?_, ?_⟩
    · rintro ⟨hs, hg, hk⟩
      dsimp only at hs hg hk ⊢
      have hgEq : (⟨θNat n, hg⟩ : G.carrier) = θ ⟨n, hs⟩ := Subtype.ext (hθVal ⟨n, hs⟩)
      exact ⟨hs, hgEq ▸ hk⟩
    · rintro ⟨hs, hk⟩
      dsimp only at hs hk ⊢
      have hg : θNat n ∈ G.carrier := (hθVal ⟨n, hs⟩).symm ▸ (θ ⟨n, hs⟩).2
      have hgEq : (⟨θNat n, hg⟩ : G.carrier) = θ ⟨n, hs⟩ := Subtype.ext (hθVal ⟨n, hs⟩)
      exact ⟨hs, hg, hgEq.symm ▸ hk⟩
  exact ⟨S.carrier_computable, hpull ComputableCopy.carrier hB.2.1,
    hpull ComputableCopy.diagram hB.2.2⟩

/-- **Computably stable base decomposition**: if the base copy `S : ComputableCopy L_S` is
computably stable and `M : ComputableCopy (compositeLanguage L_S L_C)` is isomorphic to
`ComputableCopy.composite S A hA`, then there exists a uniformly computable fiber family
`B' : S.carrier → ComputableCopy L_C` over the *same* base copy `S` with fiberwise
`(A x).carrier ≃[L_C] (B' x).carrier` such that `ComputableCopy.composite S B' hB'` is
computably isomorphic (`isoDeg = ⊥`) to `M`. -/
theorem copies_are_composite_of_isComputablyStable {L_S L_C : Language.{0, 0}}
    [ComputableLanguage L_S] [ComputableLanguage L_C]
    [L_S.IsRelational] [L_C.IsRelational] [IsEmpty (L_C.Relations 0)]
    (S : ComputableCopy L_S) (hS_stable : @IsComputablyStable L_S _ S.carrier S.str)
    (A : S.carrier → ComputableCopy L_C)
    (hA : ComputableCopy.IsUniformlyComputableOn S.carrier A)
    (M : ComputableCopy (compositeLanguage L_S L_C))
    (ρ : (ComputableCopy.composite S A hA).carrier ≃[compositeLanguage L_S L_C] M.carrier) :
    ∃ (B' : S.carrier → ComputableCopy L_C)
      (hB' : ComputableCopy.IsUniformlyComputableOn S.carrier B'),
      (∀ x : S.carrier, Nonempty ((A x).carrier ≃[L_C] (B' x).carrier)) ∧
      ∃ η' : (ComputableCopy.composite S B' hB').carrier ≃[compositeLanguage L_S L_C] M.carrier,
        (ComputableCopy.composite S B' hB').isoDeg η' = ⊥ := by
  classical
  obtain ⟨⟨θ, hFib⟩, η, hη⟩ := copies_are_composite S A hA M ρ
  let G := extractedBaseCopy L_S L_C M
  let B₀ := extractedFiberCopy L_S L_C M
  let hB₀ := extractedFiberCopy_isUniformlyComputableOn L_S L_C M
  have hθ_bot : S.isoDeg θ = ⊥ :=
    hS_stable.2 ⟨S, ⟨Equiv.refl L_S S.carrier⟩⟩ ⟨G, ⟨θ⟩⟩ θ
  let B' : S.carrier → ComputableCopy L_C := fun x ↦ B₀ (θ x)
  have hB' : ComputableCopy.IsUniformlyComputableOn S.carrier B' :=
    hB₀.comp_of_isoDeg_eq_bot θ hθ_bot
  let ψRefl : ∀ x : S.carrier, (B' x).carrier ≃[L_C] (B₀ (θ x)).carrier :=
    fun x ↦ Equiv.refl L_C (B₀ (θ x)).carrier
  let δ : (ComputableCopy.composite S B' hB').carrier ≃[compositeLanguage L_S L_C]
      (ComputableCopy.composite G B₀ hB₀).carrier :=
    ComputableCopy.compositeIsoOfFamily hB' hB₀ θ ψRefl
  have hFibComp : Computable
      (ComputableCopy.familyFiberCodedMap (A := B') (B := B₀) θ fun x ↦ ψRefl x) := by
    have hpred : ComputablePred fun p : ℕ ↦
        ∃ hs : p.unpair.1 ∈ S.carrier, p.unpair.2 ∈ (B' ⟨p.unpair.1, hs⟩).carrier :=
      computablePred_comp_pred
        (fun q : ℕ × ℕ ↦ ∃ hs : q.1 ∈ S.carrier, q.2 ∈ (B' ⟨q.1, hs⟩).carrier)
        hB'.2.1 Computable.unpair
    refine (ComputablePred.ite
      (Computable.succ.comp (Computable.snd.comp Computable.unpair))
      (Computable.const 0) hpred).of_eq fun p ↦ ?_
    by_cases hp : p.unpair.1 ∈ S.carrier
    · have hpPair : p = Nat.pair (⟨p.unpair.1, hp⟩ : S.carrier).1 p.unpair.2 :=
        (Nat.pair_unpair p).symm
      conv_rhs => rw [hpPair, ComputableCopy.familyFiberCodedMap_pair]
      by_cases hb : p.unpair.2 ∈ (B' ⟨p.unpair.1, hp⟩).carrier
      · have hex : ∃ hs : p.unpair.1 ∈ S.carrier,
            p.unpair.2 ∈ (B' ⟨p.unpair.1, hs⟩).carrier := ⟨hp, hb⟩
        have happ := @codedMapFun_apply (B' ⟨p.unpair.1, hp⟩).carrier
          (B₀ (θ ⟨p.unpair.1, hp⟩)).carrier
          ⟨Subtype.val, Subtype.val_injective⟩ ⟨Subtype.val, Subtype.val_injective⟩
          (ψRefl ⟨p.unpair.1, hp⟩) ⟨p.unpair.2, hb⟩
        dsimp only [Function.Embedding.coeFn_mk] at happ
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hex h, happ]
        rfl
      · have hnot : ¬ ∃ hs : p.unpair.1 ∈ S.carrier,
            p.unpair.2 ∈ (B' ⟨p.unpair.1, hs⟩).carrier := fun ⟨_, hb'⟩ ↦ hb hb'
        have hnotR : p.unpair.2 ∉ Set.range
            (⟨Subtype.val, Subtype.val_injective⟩ : (B' ⟨p.unpair.1, hp⟩).carrier ↪ ℕ) :=
          fun ⟨⟨_, hk⟩, heq⟩ ↦ hb (heq ▸ hk)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, codedMapFun_of_notMem _ _ _ hnotR]
    · have hnot : ¬ ∃ hs : p.unpair.1 ∈ S.carrier,
          p.unpair.2 ∈ (B' ⟨p.unpair.1, hs⟩).carrier := fun ⟨hs, _⟩ ↦ hp hs
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
        ComputableCopy.familyFiberCodedMap_of_notMem _ _ hp]
  have hδ_bot : (ComputableCopy.composite S B' hB').isoDeg δ = ⊥ := by
    have hle := isoDeg_compositeIsoOfFamily_le hB' hB₀ θ ψRefl
    rw [hθ_bot, TuringDegree.ofFun_eq_bot_iff.mpr hFibComp, bot_sup_eq] at hle
    exact le_antisymm hle bot_le
  refine ⟨B', hB', hFib, η.comp δ, ?_⟩
  have hcomp := ComputableCopy.isoDeg_comp_le η δ
  rw [hδ_bot, hη, bot_sup_eq] at hcomp
  exact le_antisymm hcomp bot_le

/-- Over a computably stable base `S`, the isomorphism spectrum between `S[A]` and any
isomorphic computable copy `M` equals the isomorphism spectrum between `S[A]` and a composite
copy `S[B']` over the same base `S` with fiberwise `A x ≃[L_C] B' x`. -/
theorem exists_composite_isomorphismSpectrum_eq_of_isComputablyStable
    {L_S L_C : Language.{0, 0}} [ComputableLanguage L_S] [ComputableLanguage L_C]
    [L_S.IsRelational] [L_C.IsRelational] [IsEmpty (L_C.Relations 0)]
    (S : ComputableCopy L_S) (hS_stable : @IsComputablyStable L_S _ S.carrier S.str)
    (A : S.carrier → ComputableCopy L_C)
    (hA : ComputableCopy.IsUniformlyComputableOn S.carrier A)
    (M : ComputableCopy (compositeLanguage L_S L_C))
    (ρ : (ComputableCopy.composite S A hA).carrier ≃[compositeLanguage L_S L_C] M.carrier) :
    ∃ (B' : S.carrier → ComputableCopy L_C)
      (hB' : ComputableCopy.IsUniformlyComputableOn S.carrier B'),
      (∀ x : S.carrier, Nonempty ((A x).carrier ≃[L_C] (B' x).carrier)) ∧
      isomorphismSpectrum (compositeLanguage L_S L_C) (ComputableCopy.composite S A hA) M =
        isomorphismSpectrum (compositeLanguage L_S L_C)
          (ComputableCopy.composite S A hA) (ComputableCopy.composite S B' hB') := by
  obtain ⟨B', hB', hFib, η', hη'⟩ :=
    copies_are_composite_of_isComputablyStable S hS_stable A hA M ρ
  refine ⟨B', hB', hFib, ?_⟩
  exact isomorphismSpectrum_eq_of_computable_equiv
    (Equiv.refl _ _) (ComputableCopy.isoDeg_refl _)
    η'.symm (by simpa using hη')

end ComputablyStableBase

end FirstOrder.Language
