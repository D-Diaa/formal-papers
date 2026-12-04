/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Definability.ChangMakkaiPadoaSvenonius.ChangMakkaiOrbit

import PaperLib.ModelTheory.Saturation.DefinableSetDichotomy
import Mathlib.Tactic.FinCases

/-!
# Saturated Bounded-Orbit Dichotomy and Chang–Makkai Separating Witness

This module complements
`PaperLib.ModelTheory.Definability.ChangMakkaiPadoaSvenonius.ChangMakkaiOrbit` by proving the
saturated bounded-orbit dichotomy for `addRelAutOrbit` and constructing a concrete `[Nontrivial]`
separating witness between Chang–Makkai finite-multiplicity definability and Svenonius
`Aut_L`-invariance inside `PaperLib.ModelTheory.Definability`, strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.ModelTheory.Definability.isSaturated_definable_and_finite_orbit_of_card_lt`: in any
  infinite `(addRelLang L n)`-saturated model `M` whose `L`-reduct is strongly elementarily
  `#M`-homogeneous, `#(addRelAutOrbit L M) < #M` forces `addRelPred L M` to be `L`-definable
  with parameters from `M` and `addRelAutOrbit L M` to be finite.
* `PaperLib.ModelTheory.Definability.exists_nontrivial_changMakkai_finiteMult_not_svenonius`: over
  a language with one binary relation `E` axiomatizing an equivalence relation with two
  nontrivial classes and unary `P` naming one class, `T` explicitly defines `P` with finite
  multiplicity `2`, fails Svenonius `Aut_L`-invariance, and admits an infinite model on `ℤ ⊕ ℤ`
  whose `Aut_L`-orbit has cardinality exactly `2`.

## References

* C. C. Chang, *Some new results in definability*, Bull. Amer. Math. Soc. **70** (1964),
  808–813.
* C. C. Chang and H. J. Keisler, *Model Theory*, 3rd ed., North-Holland, 1990, §5.3.
* W. Hodges, *Model Theory* (1993), Cambridge University Press, §§10.4–10.5,
  ISBN 978-0-521-30442-9, doi:10.1017/cbo9780511551574.
* [W. Hodges, *A Shorter Model Theory*][Hodges97] (1997), Cambridge University Press, §§8.6–8.7,
  ISBN 0521587131.
* D. W. Kueker, *Generalized interpolation and definability*, Ann. Math. Logic **1** (1970),
  423–468.
* M. Makkai, *On a generalization of a theorem of E. W. Beth*, Acta Math. Acad. Sci. Hungar.
  **15** (1964), 227–235.
* G. E. Reyes, *Local definability theory*, Ann. Math. Logic **1** (1970), 95–137.
* [K. Tent and M. Ziegler, *A Course in Model Theory*][Tent_Ziegler] (2012), Lecture Notes in
  Logic, Cambridge University Press, Ch. 4 & Ch. 6, doi:10.1017/cbo9781139015417.

## Tags

model theory, definability, Chang-Makkai theorem, Svenonius theorem, saturated models
-/

public section

namespace PaperLib.ModelTheory.Definability

open Cardinal FirstOrder FirstOrder.Language

universe u v w

section SaturatedDichotomy

variable {L : Language.{u, v}} {n : ℕ}

private lemma mem_addRelPred_iff' {M : Type w} [(addRelLang L n).Structure M] {x : Fin n → M} :
    x ∈ addRelPred (n := n) L M ↔ Structure.RelMap (addRelSymb L n) x :=
  Iff.rfl

private lemma definable_univ_of_card_lt {M : Type w} [Infinite M] [(addRelLang L n).Structure M]
    (hsat : (addRelLang L n).IsSaturated M)
    (hhom : let _ := (addRelLHom L n).reduct M; L.IsStronglyElementarilyHomogeneous M (#M))
    (hcard : #(addRelAutOrbit (n := n) L M) < #M) :
    let _ := (addRelLHom L n).reduct M
    (Set.univ : Set M).Definable L (addRelPred (n := n) L M) := by
  classical
  let strL : L.Structure M := (addRelLHom L n).reduct M
  have hM_inf : ℵ₀ ≤ #M := Cardinal.aleph0_le_mk M
  -- Step 1: Collect separating tuples from every non-trivial orbit element into `c : I → M`.
  let Sdiff : Set (Set (Fin n → M)) := addRelAutOrbit (n := n) L M \ {addRelPred L M}
  have hSdiff_lt : #Sdiff < #M := (Cardinal.mk_le_mk_of_subset Set.sdiff_subset).trans_lt hcard
  have hex_wit : ∀ R : Sdiff, ∃ x : Fin n → M, ¬ (x ∈ R.1 ↔ x ∈ addRelPred L M) := fun R ↦ by
    by_contra hall
    push Not at hall
    exact R.2.2 (Set.ext hall)
  let I : Type w := Sdiff × ULift.{w} (Fin n)
  let c : I → M := fun p ↦ Classical.choose (hex_wit p.1) p.2.down
  have hI_lt : #I < #M := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_uLift, Cardinal.mk_fin,
      Cardinal.lift_natCast]
    exact Cardinal.mul_lt_of_lt hM_inf hSdiff_lt (Cardinal.natCast_lt_aleph0.trans_le hM_inf)
  have hfix_pres : ∀ (σ : @Language.Equiv L M M strL strL),
      σ ∘ c = c → ∀ x : Fin n → M, (σ ∘ x) ∈ addRelPred L M ↔ x ∈ addRelPred L M := by
    intro σ hfix
    let R : Set (Fin n → M) := { x : Fin n → M | (σ ∘ x) ∈ addRelPred L M }
    by_cases hR : R = addRelPred L M
    · exact fun x ↦ Set.ext_iff.mp hR x
    · exfalso
      let R' : Sdiff := ⟨R, ⟨σ, rfl⟩, hR⟩
      let w : Fin n → M := Classical.choose (hex_wit R')
      have hσw : σ ∘ w = w := by
        ext t
        exact congrFun hfix (R', ULift.up t)
      exact Classical.choose_spec (hex_wit R')
        (by dsimp only [R', R]; rw [Set.mem_ofPred_eq, hσw])
  -- Step 2: Deduce `∅`-definability in `L[[I]]` via Svenonius pair type and saturation.
  let strMC : L[[I]].Structure M := @withConstantsStructure L M strL I (constantsOn.structure c)
  have hdefC : @Set.Definable M (∅ : Set M) (L[[I]]) strMC (Fin n) (addRelPred L M) := by
    by_contra hndef
    obtain ⟨z, hz⟩ := hsat.exists_realize_fin_type hM_inf hI_lt c _
      (exists_svenonius_pair_type_finitelySatisfiable c hndef)
    let a' : Fin n → M := fun j ↦ z (Fin.castAdd n j)
    let b' : Fin n → M := fun j ↦ z (Fin.natAdd n j)
    have ha'_mem : a' ∈ addRelPred L M := by
      rw [mem_addRelPred_iff']
      simpa [a', Formula.realize_rel] using hz _ (Or.inr (Or.inl rfl))
    have hb'_nmem : b' ∉ addRelPred L M := by
      rw [mem_addRelPred_iff']
      simpa [b', Formula.realize_not, Formula.realize_rel] using hz _ (Or.inr (Or.inr rfl))
    let J : Type w := I ⊕ ULift.{w} (Fin n)
    have hJ_lt : #J < #M := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_uLift, Cardinal.mk_fin,
        Cardinal.lift_natCast]
      exact Cardinal.add_lt_of_lt hM_inf hI_lt (Cardinal.natCast_lt_aleph0.trans_le hM_inf)
    have heq_J : @ElementarilyEquivalentOnTuples L M M strL strL J
        (Sum.elim c (fun j ↦ a' j.down)) (Sum.elim c (fun j ↦ b' j.down)) := fun ψ ↦ by
      let _ := strL
      have _ : (addRelLHom L n).IsExpansionOn M := addRelLHom_reduct_isExpansionOn M
      let φ : L.Formula (I ⊕ Fin n) := ψ.relabel (Sum.map id _root_.Equiv.ulift)
      have h := hz _ (Or.inl ⟨φ, rfl⟩)
      rw [Formula.realize_iff, LHom.realize_onFormula (addRelLHom L n),
        LHom.realize_onFormula (addRelLHom L n),
        Formula.realize_relabel (g := Sum.map id (Fin.castAdd n)),
        Formula.realize_relabel (g := Sum.map id (Fin.natAdd n))] at h
      have h1 : Sum.elim c z ∘ Sum.map id (Fin.castAdd n) = Sum.elim c a' := by
        ext (i | j) <;> rfl
      have h2 : Sum.elim c z ∘ Sum.map id (Fin.natAdd n) = Sum.elim c b' := by
        ext (i | j) <;> rfl
      rw [h1, h2, Formula.realize_relabel, Formula.realize_relabel] at h
      have ha1 : Sum.elim c a' ∘ Sum.map id _root_.Equiv.ulift =
          Sum.elim c (fun j : ULift.{w} (Fin n) ↦ a' j.down) := by
        ext (i | j) <;> rfl
      have hb1 : Sum.elim c b' ∘ Sum.map id _root_.Equiv.ulift =
          Sum.elim c (fun j : ULift.{w} (Fin n) ↦ b' j.down) := by
        ext (i | j) <;> rfl
      rwa [ha1, hb1] at h
    obtain ⟨σ, hσ⟩ := (isStronglyElementarilyHomogeneous_iff.mp hhom) hJ_lt _ _ heq_J
    exact hb'_nmem ((by ext j; exact congrFun hσ (Sum.inr (ULift.up j)) : σ ∘ a' = b') ▸
      (hfix_pres σ (by ext i; exact congrFun hσ (Sum.inl i)) a').mpr ha'_mem)
  -- Step 3: Translate the parameter-free `L[[I]]`-formula to `L`-definability over `Set.univ`.
  obtain ⟨θ, hθ⟩ := (@Set.empty_definable_iff M (L[[I]]) strMC (Fin n) _).mp hdefC
  let _ := strL
  let _ := strMC
  have hExpC : @LHom.IsExpansionOn L (L[[I]]) (L.lhomWithConstants I) M strL strMC :=
    @LHom.sumInl_isExpansionOn L (constantsOn I) M strL (constantsOn.structure c)
  rw [Set.definable_iff_exists_formula_sum]
  refine ⟨Formula.relabel
    (Sum.map (fun i : I ↦ (⟨c i, Set.mem_univ _⟩ : (Set.univ : Set M))) id)
    (BoundedFormula.constantsVarsEquiv θ), ?_⟩
  ext x
  rw [Set.ext_iff.mp hθ x]
  change BoundedFormula.Realize θ x default ↔
    (Formula.relabel (Sum.map (fun i : I ↦ (⟨c i, Set.mem_univ _⟩ : (Set.univ : Set M))) id)
      (BoundedFormula.constantsVarsEquiv θ)).Realize (Sum.elim Subtype.val x)
  rw [Formula.realize_relabel,
    ← @BoundedFormula.realize_constantsVarsEquiv L M strL I (Fin n) strMC hExpC 0 θ x default]
  have hc : Sum.elim Subtype.val x ∘
      Sum.map (fun i : I ↦ (⟨c i, Set.mem_univ _⟩ : (Set.univ : Set M))) id =
      Sum.elim (fun i : I ↦ (L.con i : M)) x := by
    ext (i | j) <;> rfl
  change (BoundedFormula.constantsVarsEquiv θ).Realize _ default ↔
    (BoundedFormula.constantsVarsEquiv θ).Realize _ default
  rw [hc]

private lemma finite_addRelAutOrbit_of_definable_univ {M : Type w} [Infinite M]
    [(addRelLang L n).Structure M]
    (hsat : (addRelLang L n).IsSaturated M)
    (hhom : let _ := (addRelLHom L n).reduct M; L.IsStronglyElementarilyHomogeneous M (#M))
    (hcard : #(addRelAutOrbit (n := n) L M) < #M)
    (hdef_univ : let _ := (addRelLHom L n).reduct M
      (Set.univ : Set M).Definable L (addRelPred (n := n) L M)) :
    (addRelAutOrbit (n := n) L M).Finite := by
  classical
  let strL : L.Structure M := (addRelLHom L n).reduct M
  let _ := strL
  have hM_inf : ℵ₀ ≤ #M := Cardinal.aleph0_le_mk M
  -- Step 1: Extract a finite parameter tuple `a : Fin k → M` and `L`-formula `φ` defining `P^M`.
  obtain ⟨A₀, -, hA₀⟩ := Set.definable_iff_finitely_definable.mp hdef_univ
  obtain ⟨ψ₀, hψ₀⟩ := Set.definable_iff_exists_formula_sum.mp hA₀
  let k : ℕ := A₀.card
  let eA : (A₀ : Set M) ≃ Fin k := Fintype.equivFinOfCardEq (by simp [k])
  let a : Fin k → M := fun j ↦ (eA.symm j).1
  let φ : L.Formula (Fin n ⊕ Fin k) := (ψ₀.relabel (Sum.map eA id)).relabel Sum.swap
  have hdef_a : ∀ x : Fin n → M, x ∈ addRelPred L M ↔ φ.Realize (Sum.elim x a) := fun x ↦ by
    rw [Set.ext_iff.mp hψ₀ x]
    change ψ₀.Realize _ ↔ φ.Realize (Sum.elim x a)
    simp only [φ, Formula.realize_relabel]
    have hc : (Sum.elim x a ∘ Sum.swap) ∘ Sum.map eA id = Sum.elim Subtype.val x := by
      ext (i | j)
      · simp [a]
      · rfl
    rw [hc]
  -- Step 2: Represent every element `R` of the orbit as a fiber `φ(M^n, bRep R)`.
  have hOrbit_ex : ∀ R : addRelAutOrbit (n := n) L M,
      ∃ b : Fin k → M, R.1 = { x : Fin n → M | φ.Realize (Sum.elim x b) } := fun R ↦ by
    obtain ⟨σ, hσ⟩ := R.2
    refine ⟨σ.symm ∘ a, ?_⟩
    rw [hσ]
    ext x
    change (σ ∘ x) ∈ addRelPred L M ↔ φ.Realize (Sum.elim x (σ.symm ∘ a))
    rw [hdef_a (σ ∘ x)]
    have hc : Sum.elim (σ ∘ x) a = σ ∘ Sum.elim x (σ.symm ∘ a) := by
      ext (j | i) <;> simp
    rw [hc]
    exact StrongHomClass.realize_formula σ φ
  let bRep : addRelAutOrbit (n := n) L M → Fin k → M := fun R ↦ Classical.choose (hOrbit_ex R)
  have hbRep_eq : ∀ R, R.1 = { x : Fin n → M | φ.Realize (Sum.elim x (bRep R)) } :=
    fun R ↦ Classical.choose_spec (hOrbit_ex R)
  -- Step 3: Show the partial type of realizations of `tp_L(a)` differing from all `bRep R`
  -- cannot be finitely satisfiable, using saturation and strong elementary homogeneity.
  let J : Type w := addRelAutOrbit (n := n) L M × ULift.{w} (Fin k)
  let d : J → M := fun p ↦ bRep p.1 p.2.down
  have hJ_lt : #J < #M := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_uLift, Cardinal.mk_fin,
      Cardinal.lift_natCast]
    exact Cardinal.mul_lt_of_lt hM_inf hcard (Cardinal.natCast_lt_aleph0.trans_le hM_inf)
  let tp_a : Set (L.Formula (Fin k)) := { ψ | ψ.Realize a }
  let diffR (R : addRelAutOrbit (n := n) L M) : L.Formula (J ⊕ Fin k) :=
    Formula.iExs (Fin n)
      (∼((φ.relabel (Sum.elim Sum.inr (fun i ↦ Sum.inl (Sum.inr i)))).iff
        (φ.relabel (Sum.elim Sum.inr (fun i ↦ Sum.inl (Sum.inl (R, ULift.up i)))))))
  have hreal_diffR : ∀ (R : addRelAutOrbit (n := n) L M) (u : Fin k → M),
      (diffR R).Realize (Sum.elim d u) ↔
        ∃ x : Fin n → M, ¬ (φ.Realize (Sum.elim x u) ↔ φ.Realize (Sum.elim x (bRep R))) := by
    intro R u
    rw [Formula.realize_iExs]
    refine exists_congr fun x ↦ ?_
    rw [Formula.realize_not, Formula.realize_iff,
      Formula.realize_relabel (φ := φ), Formula.realize_relabel (φ := φ)]
    have h1 : Sum.elim (Sum.elim d u) x ∘ Sum.elim Sum.inr (fun i ↦ Sum.inl (Sum.inr i)) =
        Sum.elim x u := by
      ext (j | i) <;> rfl
    have h2 : Sum.elim (Sum.elim d u) x ∘
        Sum.elim Sum.inr (fun i ↦ Sum.inl (Sum.inl (R, ULift.up i))) =
        Sum.elim x (bRep R) := by
      ext (j | i) <;> rfl
    rw [h1, h2]
  let q : Set (L.Formula (J ⊕ Fin k)) :=
    ((fun ψ : L.Formula (Fin k) ↦ ψ.relabel Sum.inr) '' tp_a) ∪ Set.range diffR
  have hq_unsat : ¬ L.IsFinitelySatisfiableOver d q := fun hq_sat ↦ by
    have hsatL : L.IsLambdaSaturated M (#M) :=
      isLambdaSaturated_reduct_of_lHom (addRelLHom L n) (isSaturated_iff.mp hsat)
    obtain ⟨bStar, hbStar⟩ := hsatL.exists_realize_fin_type hM_inf hJ_lt d q hq_sat
    let Ku := ULift.{w} (Fin k)
    have hKu : #Ku < #M := by
      rw [Cardinal.mk_uLift, Cardinal.mk_fin, Cardinal.lift_natCast]
      exact Cardinal.natCast_lt_aleph0.trans_le hM_inf
    have heq_b : L.ElementarilyEquivalentOnTuples (fun i : Ku ↦ bStar i.down)
        (fun i : Ku ↦ a i.down) := fun ψ ↦ by
      let ψ' : L.Formula (Fin k) := ψ.relabel _root_.Equiv.ulift
      have htp_b : ∀ χ ∈ tp_a, χ.Realize bStar := fun χ hχ ↦ by
        simpa [Formula.realize_relabel] using hbStar _ (Or.inl ⟨χ, hχ, rfl⟩)
      have hiff : ψ'.Realize bStar ↔ ψ'.Realize a := by
        by_cases hψ' : ψ'.Realize a
        · exact ⟨fun _ ↦ hψ', fun _ ↦ htp_b ψ' hψ'⟩
        · have hn := Formula.realize_not.mp (htp_b (∼ψ') (Formula.realize_not.mpr hψ'))
          exact ⟨fun h ↦ False.elim (hn h), fun h ↦ False.elim (hψ' h)⟩
      rw [Formula.realize_relabel, Formula.realize_relabel] at hiff
      exact hiff
    obtain ⟨σ, hσ⟩ := (isStronglyElementarilyHomogeneous_iff.mp hhom) hKu _ _ heq_b
    let RStar : Set (Fin n → M) := { x : Fin n → M | φ.Realize (Sum.elim x bStar) }
    have hRStar_mem : RStar ∈ addRelAutOrbit (n := n) L M := by
      refine ⟨σ, ?_⟩
      ext x
      change φ.Realize (Sum.elim x bStar) ↔ (σ ∘ x) ∈ addRelPred L M
      rw [hdef_a (σ ∘ x)]
      have hc : Sum.elim (σ ∘ x) a = σ ∘ Sum.elim x bStar := by
        ext (j | i)
        · rfl
        · exact (congrFun hσ (ULift.up i)).symm
      rw [hc]
      exact (StrongHomClass.realize_formula σ φ).symm
    obtain ⟨x, hx⟩ := (hreal_diffR ⟨RStar, hRStar_mem⟩ bStar).mp
      (hbStar (diffR ⟨RStar, hRStar_mem⟩) (Or.inr ⟨⟨RStar, hRStar_mem⟩, rfl⟩))
    exact hx (Set.ext_iff.mp (hbRep_eq ⟨RStar, hRStar_mem⟩) x)
  -- Step 4: Cover `addRelAutOrbit L M` by the orbit elements appearing in an unsatisfiable `s ⊆ q`.
  rw [isFinitelySatisfiableOver_iff] at hq_unsat
  push Not at hq_unsat
  obtain ⟨s, hs_sub, hs_unsat⟩ := hq_unsat
  let F : Finset (Set (Fin n → M)) :=
    (s.filter fun χ ↦ ∃ R : addRelAutOrbit (n := n) L M, diffR R = χ).image fun χ ↦
      if h : ∃ R : addRelAutOrbit (n := n) L M, diffR R = χ then (Classical.choose h).1 else ∅
  refine F.finite_toSet.subset fun R hR ↦ ?_
  obtain ⟨σ, rfl⟩ := hR
  let b : Fin k → M := σ.symm ∘ a
  have hb_eq : { x : Fin n → M | (σ ∘ x) ∈ addRelPred L M } =
      { x : Fin n → M | φ.Realize (Sum.elim x b) } := by
    ext x
    change (σ ∘ x) ∈ addRelPred L M ↔ φ.Realize (Sum.elim x b)
    rw [hdef_a (σ ∘ x)]
    have hc : Sum.elim (σ ∘ x) a = σ ∘ Sum.elim x b := by
      ext (j | i) <;> simp [b]
    rw [hc]
    exact StrongHomClass.realize_formula σ φ
  obtain ⟨χ, hχs, hχ_nreal⟩ := hs_unsat b
  rcases hs_sub hχs with ⟨ψ, hψ, rfl⟩ | ⟨R₀, rfl⟩
  · exfalso
    apply hχ_nreal
    rw [Formula.realize_relabel]
    exact (StrongHomClass.realize_formula σ.symm ψ).mpr hψ
  · have hex : ∃ R' : addRelAutOrbit (n := n) L M, diffR R' = diffR R₀ := ⟨R₀, rfl⟩
    let R' := Classical.choose hex
    rw [← Classical.choose_spec hex] at hχ_nreal
    have hR'_eq : { x : Fin n → M | φ.Realize (Sum.elim x b) } = R'.1 := by
      rw [hbRep_eq R']
      ext x
      by_contra hne
      exact hχ_nreal ((hreal_diffR R' b).mpr ⟨x, hne⟩)
    rw [hb_eq, hR'_eq]
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨diffR R₀, Finset.mem_filter.mpr ⟨hχs, hex⟩, by simp [R', hex]⟩)

/-- **Saturated Bounded-Orbit Dichotomy**: in an infinite `(addRelLang L n)`-saturated structure
`M : Type w` whose `L`-reduct is strongly elementarily `#M`-homogeneous, if
`#(addRelAutOrbit L M) < #M`, then `addRelPred L M` is `L`-definable with parameters in `M` and
its `Aut_L(M)`-orbit is finite. -/
theorem isSaturated_definable_and_finite_orbit_of_card_lt {M : Type w} [Infinite M]
    [(addRelLang L n).Structure M]
    (hsat : (addRelLang L n).IsSaturated M)
    (hhom : let _ := (addRelLHom L n).reduct M; L.IsStronglyElementarilyHomogeneous M (#M))
    (hcard : #(addRelAutOrbit (n := n) L M) < #M) :
    (let _ := (addRelLHom L n).reduct M;
      (Set.univ : Set M).Definable L (addRelPred (n := n) L M)) ∧
    (addRelAutOrbit (n := n) L M).Finite :=
  have hdef := definable_univ_of_card_lt hsat hhom hcard
  ⟨hdef, finite_addRelAutOrbit_of_definable_univ hsat hhom hcard hdef⟩

end SaturatedDichotomy

section SeparatingWitness

private noncomputable def witnessDefWithParamFormula {L : Language.{u, v}} (n k : ℕ)
    (φ : L.Formula (Fin n ⊕ Fin k)) : (addRelLang L n).Formula (Fin k) :=
  Formula.iAlls (Fin n) (((addRelSymb L n).formula (fun i ↦ Term.var (Sum.inr i))).iff
    (((addRelLHom L n).onFormula φ).relabel Sum.swap))

private noncomputable def witnessDefWithParamSentence {L : Language.{u, v}} (n k : ℕ)
    (φ : L.Formula (Fin n ⊕ Fin k)) (ψ : L.Formula (Fin k)) : (addRelLang L n).Sentence :=
  Formula.iExs (Fin k)
    ((((addRelLHom L n).onFormula ψ) ⊓ witnessDefWithParamFormula n k φ).relabel Sum.inr)

private lemma realize_witnessDefWithParamSentence_iff {L : Language.{u, v}} {n k : ℕ}
    (φ : L.Formula (Fin n ⊕ Fin k)) (ψ : L.Formula (Fin k)) (M : Type w)
    [(addRelLang L n).Structure M] :
    M ⊨ witnessDefWithParamSentence n k φ ψ ↔
      let _ := (addRelLHom L n).reduct M
      ∃ a : Fin k → M, ψ.Realize a ∧
        ∀ x : Fin n → M, x ∈ addRelPred L M ↔ φ.Realize (Sum.elim x a) := by
  let _ := (addRelLHom L n).reduct M
  have _ : (addRelLHom L n).IsExpansionOn M := addRelLHom_reduct_isExpansionOn M
  change (Formula.iExs (Fin k) _).Realize default ↔ _
  rw [Formula.realize_iExs]
  refine exists_congr fun a ↦ ?_
  rw [Formula.realize_relabel]
  have hcomp : Sum.elim (default : Empty → M) a ∘ Sum.inr = a := rfl
  rw [hcomp, Formula.realize_inf, LHom.realize_onFormula (addRelLHom L n) ψ,
    witnessDefWithParamFormula, Formula.realize_iAlls]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  rw [Formula.realize_iff, Formula.realize_rel, Formula.realize_relabel,
    LHom.realize_onFormula (addRelLHom L n) φ]
  have hswap : Sum.elim a x ∘ Sum.swap = Sum.elim x a := by ext (i | j) <;> rfl
  rw [hswap]
  rfl

private inductive EquivRelSymb : ℕ → Type
  | rel : EquivRelSymb 2

private def equivRelLang : Language.{0, 0} where
  Functions _ := Empty
  Relations := EquivRelSymb

private noncomputable def eRel : equivRelLang.Relations 2 := EquivRelSymb.rel

private noncomputable def eFormula {α : Type*} (t₁ t₂ : equivRelLang.Term α) :
    equivRelLang.Formula α :=
  eRel.formula ![t₁, t₂]

private lemma realize_eFormula {M : Type*} [equivRelLang.Structure M] {α : Type*}
    (t₁ t₂ : equivRelLang.Term α) (v : α → M) :
    (eFormula t₁ t₂).Realize v ↔ Structure.RelMap eRel ![t₁.realize v, t₂.realize v] := by
  simp only [eFormula, Formula.realize_rel]
  refine iff_of_eq (congrArg (Structure.RelMap eRel) ?_)
  ext i
  fin_cases i <;> rfl

private noncomputable def twoClassReflSentence : equivRelLang.Sentence :=
  Formula.iAlls (Fin 1) (eFormula (Term.var (Sum.inr 0)) (Term.var (Sum.inr 0)))

private noncomputable def twoClassSymmSentence : equivRelLang.Sentence :=
  Formula.iAlls (Fin 2)
    ((eFormula (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))).imp
      (eFormula (Term.var (Sum.inr 1)) (Term.var (Sum.inr 0))))

private noncomputable def twoClassTransSentence : equivRelLang.Sentence :=
  Formula.iAlls (Fin 3)
    ((eFormula (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))).imp
      ((eFormula (Term.var (Sum.inr 1)) (Term.var (Sum.inr 2))).imp
        (eFormula (Term.var (Sum.inr 0)) (Term.var (Sum.inr 2)))))

private noncomputable def twoClassAtMostTwoSentence : equivRelLang.Sentence :=
  Formula.iAlls (Fin 3)
    ((eFormula (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))) ⊔
      ((eFormula (Term.var (Sum.inr 0)) (Term.var (Sum.inr 2))) ⊔
        (eFormula (Term.var (Sum.inr 1)) (Term.var (Sum.inr 2)))))

private noncomputable def twoClassAtLeastTwoSentence : equivRelLang.Sentence :=
  Formula.iExs (Fin 2) (∼(eFormula (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))))

private noncomputable def twoClassGeTwoSentence : equivRelLang.Sentence :=
  Formula.iAlls (Fin 1) (Formula.iExs (Fin 1)
    ((∼((Term.var (Sum.inr (0 : Fin 1))).equal (Term.var (Sum.inl (Sum.inr (0 : Fin 1)))))) ⊓
      eFormula (Term.var (Sum.inl (Sum.inr (0 : Fin 1)))) (Term.var (Sum.inr (0 : Fin 1)))))

private noncomputable def twoClassDefFormula : equivRelLang.Formula (Fin 1 ⊕ Fin 1) :=
  eFormula (Term.var (Sum.inl 0)) (Term.var (Sum.inr 0))

private noncomputable def twoClassDefPSentence : (addRelLang equivRelLang 1).Sentence :=
  witnessDefWithParamSentence 1 1 twoClassDefFormula ⊤

private noncomputable def twoClassTheory : (addRelLang equivRelLang 1).Theory :=
  {(addRelLHom equivRelLang 1).onSentence twoClassReflSentence,
   (addRelLHom equivRelLang 1).onSentence twoClassSymmSentence,
   (addRelLHom equivRelLang 1).onSentence twoClassTransSentence,
   (addRelLHom equivRelLang 1).onSentence twoClassAtMostTwoSentence,
   (addRelLHom equivRelLang 1).onSentence twoClassAtLeastTwoSentence,
   (addRelLHom equivRelLang 1).onSentence twoClassGeTwoSentence,
   twoClassDefPSentence}

private lemma twoClassTheory_explicitlyDefinesFiniteMult :
    Theory.ExplicitlyDefinesFiniteMultAddRel twoClassTheory := by
  refine ⟨[⟨1, twoClassDefFormula, ⊤, 2⟩], List.cons_ne_nil _ _, fun N _ _ hNT ↦
    ⟨⟨1, twoClassDefFormula, ⊤, 2⟩, List.mem_cons_self,
      (realize_witnessDefWithParamSentence_iff twoClassDefFormula ⊤ N).mp
        (hNT.realize_of_mem twoClassDefPSentence (by simp [twoClassTheory])), ?_⟩⟩
  let _ := (addRelLHom equivRelLang 1).reduct N
  have _ : (addRelLHom equivRelLang 1).IsExpansionOn N := addRelLHom_reduct_isExpansionOn N
  -- Step 1: Extract symmetry, transitivity, and the at-most-two-classes axioms from `N ⊨ T`.
  have hSymm : ∀ x y : N, Structure.RelMap eRel ![x, y] → Structure.RelMap eRel ![y, x] :=
    fun x y hxy ↦ by
      have h := (Formula.realize_iAlls.mp
        (((addRelLHom equivRelLang 1).realize_onSentence N twoClassSymmSentence).mp
          (hNT.realize_of_mem _ (by simp [twoClassTheory])))) ![x, y]
      rw [Formula.realize_imp, realize_eFormula, realize_eFormula] at h
      exact h hxy
  have hTrans : ∀ x y z : N, Structure.RelMap eRel ![x, y] → Structure.RelMap eRel ![y, z] →
      Structure.RelMap eRel ![x, z] := fun x y z hxy hyz ↦ by
    have h := (Formula.realize_iAlls.mp
      (((addRelLHom equivRelLang 1).realize_onSentence N twoClassTransSentence).mp
        (hNT.realize_of_mem _ (by simp [twoClassTheory])))) ![x, y, z]
    rw [Formula.realize_imp, Formula.realize_imp, realize_eFormula, realize_eFormula,
      realize_eFormula] at h
    exact h hxy hyz
  have hTwo : ∀ x y z : N, Structure.RelMap eRel ![x, y] ∨ Structure.RelMap eRel ![x, z] ∨
      Structure.RelMap eRel ![y, z] := fun x y z ↦ by
    have h := (Formula.realize_iAlls.mp
      (((addRelLHom equivRelLang 1).realize_onSentence N twoClassAtMostTwoSentence).mp
        (hNT.realize_of_mem _ (by simp [twoClassTheory])))) ![x, y, z]
    rw [Formula.realize_sup, Formula.realize_sup, realize_eFormula, realize_eFormula,
      realize_eFormula] at h
    exact h
  -- Step 2: Obtain two inequivalent representatives `p 0, p 1` and cover all `E`-fibers by them.
  obtain ⟨p, hp⟩ := Formula.realize_iExs.mp
    (((addRelLHom equivRelLang 1).realize_onSentence N twoClassAtLeastTwoSentence).mp
      (hNT.realize_of_mem _ (by simp [twoClassTheory])))
  rw [Formula.realize_not, realize_eFormula] at hp
  have hp' : ¬ Structure.RelMap eRel ![p 0, p 1] := by simpa using hp
  let Ru : Set (Fin 1 → N) := { x | twoClassDefFormula.Realize (Sum.elim x ![p 0]) }
  let Rv : Set (Fin 1 → N) := { x | twoClassDefFormula.Realize (Sum.elim x ![p 1]) }
  have hsub : { R : Set (Fin 1 → N) | ∃ b : Fin 1 → N,
      (⊤ : equivRelLang.Formula (Fin 1)).Realize b ∧
      R = { x : Fin 1 → N | twoClassDefFormula.Realize (Sum.elim x b) } } ⊆
      ({Ru, Rv} : Set (Set (Fin 1 → N))) := by
    rintro R ⟨b, -, rfl⟩
    rcases hTwo (p 0) (p 1) (b 0) with h | h | h
    · exact False.elim (hp' h)
    · left
      ext x
      change twoClassDefFormula.Realize (Sum.elim x b) ↔
        twoClassDefFormula.Realize (Sum.elim x ![p 0])
      simp only [twoClassDefFormula, realize_eFormula]
      exact ⟨fun hxb ↦ hTrans (x 0) (b 0) (p 0) hxb (hSymm _ _ h),
        fun hxu ↦ hTrans (x 0) (p 0) (b 0) hxu h⟩
    · right
      ext x
      change twoClassDefFormula.Realize (Sum.elim x b) ↔
        twoClassDefFormula.Realize (Sum.elim x ![p 1])
      simp only [twoClassDefFormula, realize_eFormula]
      exact ⟨fun hxb ↦ hTrans (x 0) (b 0) (p 1) hxb (hSymm _ _ h),
        fun hxv ↦ hTrans (x 0) (p 1) (b 0) hxv h⟩
  exact (Set.encard_le_encard hsub).trans
    ((Set.encard_insert_le ({Rv} : Set (Set (Fin 1 → N))) Ru).trans (by norm_num))

private lemma twoClassModel_witness :
    ∃ (strM : (addRelLang equivRelLang 1).Structure (ℤ ⊕ ℤ)),
      @Theory.Model (addRelLang equivRelLang 1) (ℤ ⊕ ℤ) strM twoClassTheory ∧
      (¬ ∀ (N : Type) [Nonempty N] [(addRelLang equivRelLang 1).Structure N],
        N ⊨ twoClassTheory →
          ∀ (σ : let _ := (addRelLHom equivRelLang 1).reduct N; N ≃[equivRelLang] N)
            (x : Fin 1 → N),
            (σ ∘ x) ∈ addRelPred equivRelLang N ↔ x ∈ addRelPred equivRelLang N) ∧
      (@addRelAutOrbit equivRelLang 1 (ℤ ⊕ ℤ) strM).encard = 2 := by
  let M := ℤ ⊕ ℤ
  let strML : equivRelLang.Structure M :=
    { funMap := fun f _ ↦ Empty.elim f
      RelMap := fun {m} r x ↦
        match m, r with
        | _, EquivRelSymb.rel => (x 0).isLeft = (x 1).isLeft }
  let P : Set (Fin 1 → M) := { x | (x 0).isLeft = true }
  let strM : (addRelLang equivRelLang 1).Structure M := @addRelStructure equivRelLang M strML 1 P
  let _ := strM
  have hredM : (addRelLHom equivRelLang 1).reduct M = strML := by ext m f xs <;> rfl
  -- Step 1: Verify `M ⊨ twoClassTheory` on each of the seven axioms.
  have hM_T : M ⊨ twoClassTheory := by
    let _ := strML
    have _ : (addRelLHom equivRelLang 1).IsExpansionOn M :=
      addRelLHom_isExpansionOn equivRelLang M P
    refine (Theory.model_iff twoClassTheory).mpr fun σ hσ ↦ ?_
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [(addRelLHom equivRelLang 1).realize_onSentence M twoClassReflSentence]
      exact Formula.realize_iAlls.mpr fun x ↦ (realize_eFormula _ _ _).mpr rfl
    · rw [(addRelLHom equivRelLang 1).realize_onSentence M twoClassSymmSentence]
      exact Formula.realize_iAlls.mpr fun x ↦ Formula.realize_imp.mpr fun h ↦
        (realize_eFormula _ _ _).mpr ((realize_eFormula _ _ _).mp h).symm
    · rw [(addRelLHom equivRelLang 1).realize_onSentence M twoClassTransSentence]
      exact Formula.realize_iAlls.mpr fun x ↦ Formula.realize_imp.mpr fun h1 ↦
        Formula.realize_imp.mpr fun h2 ↦ (realize_eFormula _ _ _).mpr
          (((realize_eFormula _ _ _).mp h1).trans ((realize_eFormula _ _ _).mp h2))
    · rw [(addRelLHom equivRelLang 1).realize_onSentence M twoClassAtMostTwoSentence]
      refine Formula.realize_iAlls.mpr fun x ↦ ?_
      rw [Formula.realize_sup, Formula.realize_sup, realize_eFormula, realize_eFormula,
        realize_eFormula]
      change (x 0).isLeft = (x 1).isLeft ∨ (x 0).isLeft = (x 2).isLeft ∨
        (x 1).isLeft = (x 2).isLeft
      cases (x 0).isLeft <;> cases (x 1).isLeft <;> cases (x 2).isLeft <;> decide
    · rw [(addRelLHom equivRelLang 1).realize_onSentence M twoClassAtLeastTwoSentence]
      refine Formula.realize_iExs.mpr ⟨![Sum.inl 0, Sum.inr 0], Formula.realize_not.mpr ?_⟩
      rw [realize_eFormula]
      change ¬ ((Sum.inl (0 : ℤ) : M).isLeft = (Sum.inr (0 : ℤ) : M).isLeft)
      decide
    · rw [(addRelLHom equivRelLang 1).realize_onSentence M twoClassGeTwoSentence]
      refine Formula.realize_iAlls.mpr fun x ↦ Formula.realize_iExs.mpr ?_
      cases hx : x 0 with
      | inl k =>
        refine ⟨![Sum.inl (k + 1)], ?_⟩
        rw [Formula.realize_inf, Formula.realize_not, Formula.realize_equal, realize_eFormula]
        refine ⟨fun h ↦ ?_, ?_⟩
        · simp only [Term.realize_var, Sum.elim_inr, Sum.elim_inl,
            Matrix.cons_val_zero, hx] at h
          exact (by omega : k + 1 ≠ k) (Sum.inl.inj h)
        · change (x 0).isLeft = (Sum.inl (k + 1) : M).isLeft
          simp [hx]
      | inr k =>
        refine ⟨![Sum.inr (k + 1)], ?_⟩
        rw [Formula.realize_inf, Formula.realize_not, Formula.realize_equal, realize_eFormula]
        refine ⟨fun h ↦ ?_, ?_⟩
        · simp only [Term.realize_var, Sum.elim_inr, Sum.elim_inl,
            Matrix.cons_val_zero, hx] at h
          exact (by omega : k + 1 ≠ k) (Sum.inr.inj h)
        · change (x 0).isLeft = (Sum.inr (k + 1) : M).isLeft
          simp [hx]
    · refine (realize_witnessDefWithParamSentence_iff twoClassDefFormula ⊤ M).mpr
        ⟨![Sum.inl 0], by simp, fun x ↦ ?_⟩
      rw [hredM, twoClassDefFormula, realize_eFormula]
      rfl
  -- Step 2: Construct the summand-swapping `L`-automorphism `σM` that does not preserve `P^M`.
  let σM : let _ := (addRelLHom equivRelLang 1).reduct M; M ≃[equivRelLang] M :=
    { toEquiv := _root_.Equiv.sumComm ℤ ℤ
      map_fun' := fun f _ ↦ Empty.elim f
      map_rel' := fun {m} r x ↦ by
        match m, r with
        | _, EquivRelSymb.rel =>
          change ((_root_.Equiv.sumComm ℤ ℤ (x 0)).isLeft =
            (_root_.Equiv.sumComm ℤ ℤ (x 1)).isLeft) ↔ ((x 0).isLeft = (x 1).isLeft)
          cases x 0 <;> cases x 1 <;> simp }
  have hσ_npres : ¬ ((σM ∘ (![Sum.inl 0] : Fin 1 → M)) ∈ addRelPred equivRelLang M ↔
      (![Sum.inl 0] : Fin 1 → M) ∈ addRelPred equivRelLang M) := by
    change ¬ ((Sum.inr (0 : ℤ) : M).isLeft = true ↔ (Sum.inl (0 : ℤ) : M).isLeft = true)
    decide
  -- Step 3: Show `addRelAutOrbit equivRelLang M = {P, Pᶜ}` has `encard = 2`.
  have horb_le : (addRelAutOrbit (n := 1) equivRelLang M).encard ≤ 2 := by
    have hsub : addRelAutOrbit (n := 1) equivRelLang M ⊆ ({P, Pᶜ} : Set (Set (Fin 1 → M))) := by
      rintro R ⟨σ, rfl⟩
      by_cases h0 : (σ (Sum.inl 0)).isLeft = true
      · left
        ext x
        have heq := σ.map_rel eRel ![x 0, Sum.inl 0]
        change (σ (x 0)).isLeft = (σ (Sum.inl 0)).isLeft ↔ (x 0).isLeft = true at heq
        change (σ (x 0)).isLeft = true ↔ (x 0).isLeft = true
        rwa [h0] at heq
      · right
        ext x
        have heq := σ.map_rel eRel ![x 0, Sum.inl 0]
        change (σ (x 0)).isLeft = (σ (Sum.inl 0)).isLeft ↔ (x 0).isLeft = true at heq
        change (σ (x 0)).isLeft = true ↔ ¬ ((x 0).isLeft = true)
        rw [Bool.eq_false_iff.mpr h0] at heq
        revert heq
        cases (x 0).isLeft <;> cases (σ (x 0)).isLeft <;> decide
    exact (Set.encard_le_encard hsub).trans
      ((Set.encard_insert_le ({Pᶜ} : Set (Set (Fin 1 → M))) P).trans (by norm_num))
  have horb_ge : (2 : ℕ∞) ≤ (addRelAutOrbit (n := 1) equivRelLang M).encard := by
    let R₁ : Set (Fin 1 → M) := addRelPred equivRelLang M
    let R₂ : Set (Fin 1 → M) := { x | (σM ∘ x) ∈ addRelPred equivRelLang M }
    have hne : R₁ ≠ R₂ := fun heq ↦ hσ_npres (Set.ext_iff.mp heq ![Sum.inl 0]).symm
    have hpair : ({R₁, R₂} : Set (Set (Fin 1 → M))).encard = 2 := by
      rw [Set.encard_insert_of_notMem (by simpa [Set.mem_singleton_iff] using hne),
        Set.encard_singleton]
      rfl
    exact hpair ▸ Set.encard_le_encard (by
      rintro R (rfl | rfl)
      · exact addRelPred_mem_addRelAutOrbit equivRelLang M
      · exact ⟨σM, rfl⟩)
  exact ⟨strM, hM_T, fun hall ↦ hσ_npres (hall M hM_T σM ![Sum.inl 0]),
    le_antisymm horb_le horb_ge⟩

/-- Concrete `[Nontrivial]` separating witness between Chang–Makkai finite-multiplicity
definability and Svenonius's theorem: over the language with a single binary relation `E`, the
theory `T` axiomatizing an equivalence relation with two nontrivial equivalence classes and a
unary predicate `P` naming one equivalence class is satisfiable and explicitly defines `P` with
finite multiplicity `2`, yet fails Svenonius `Aut_L`-invariance and admits an infinite model on
`ℤ ⊕ ℤ` whose `Aut_L`-orbit has cardinality exactly `2`. -/
theorem exists_nontrivial_changMakkai_finiteMult_not_svenonius :
    ∃ (L : Language.{0, 0}) (n : ℕ) (T : (addRelLang L n).Theory)
      (M : Type) (_ : Nontrivial M) (_ : Infinite M) (_ : (addRelLang L n).Structure M),
      T.IsSatisfiable ∧ M ⊨ T ∧ Theory.ExplicitlyDefinesFiniteMultAddRel T ∧
      (¬ ∀ (N : Type) [Nonempty N] [(addRelLang L n).Structure N],
        N ⊨ T → ∀ (σ : let _ := (addRelLHom L n).reduct N; N ≃[L] N) (x : Fin n → N),
          (σ ∘ x) ∈ addRelPred L N ↔ x ∈ addRelPred L N) ∧
      (addRelAutOrbit (n := n) L M).encard = 2 :=
  let ⟨strM, hM_T, hNotSv, hOrb⟩ := twoClassModel_witness
  ⟨equivRelLang, 1, twoClassTheory, ℤ ⊕ ℤ, inferInstance, inferInstance, strM,
    @Theory.Model.isSatisfiable _ twoClassTheory (ℤ ⊕ ℤ) inferInstance strM hM_T,
    hM_T, twoClassTheory_explicitlyDefinesFiniteMult, hNotSv, hOrb⟩

end SeparatingWitness

end PaperLib.ModelTheory.Definability
