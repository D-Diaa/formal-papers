module

public import PaperLib.NumberTheory.ArithmeticInterpretability.IdealFormula

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# First-Order Interpretation of `ℤ` in Dedekind Domains via Prime-Pair Formulas

This module constructs a $4$-dimensional parameterized interpretation of `ℤ` in any Dedekind
domain `D` equipped with a nonzero element `M₀` avoiding infinitely many height-one primes,
a definable family `IsTestPrime` of height-one primes, and a definable binary relation `Rel`
between primes avoiding `M₀` and test primes realizing every finite bipartition
(`interpretable_int_of_primePairFormula`).

## Main declarations

- `FirstOrder.Ring.interpretable_int_of_primePairFormula`
-/

@[expose] public section

namespace FirstOrder.Ring

open FirstOrder FirstOrder.Language IsDedekindDomain
open scoped BigOperators

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-! ### Cardinality formulas and 4D interpretation of `ℤ` -/

section PrimeCardInterpretation

/-- Formula expressing that two disjoint squarefree ideals have equal prime-factor cardinality,
witnessed by a bipartite matching `edgeFormula`. -/
private noncomputable def disjEqCardFormula {D α : Type*}
    (testF : Language.ring[[(Set.univ : Set D)]].Formula (Fin 2))
    (legF : Language.ring[[(Set.univ : Set D)]].Formula (Fin 4))
    (a₁ a₂ : IdealPairTerm D α) : Language.ring[[(Set.univ : Set D)]].Formula α :=
  let a₁b := idealPairRelabel (Sum.inl : α → α ⊕ Fin 2) a₁
  let a₂b := idealPairRelabel (Sum.inl : α → α ⊕ Fin 2) a₂
  let bV : IdealPairTerm D (α ⊕ Fin 2) := varPair (Sum.inr 0) (Sum.inr 1)
  -- Forward: ∀ p ∣ a₁, ∃ q ∣ a₂, Edge(a₁, a₂, b, p, q) ∧ ∀ q' ∣ a₂, Edge(a₁, a₂, b, p, q') → q' = q
  let a₁p := idealPairRelabel (Sum.inl : (α ⊕ Fin 2) → (α ⊕ Fin 2) ⊕ Fin 2) a₁b
  let a₂p := idealPairRelabel (Sum.inl : (α ⊕ Fin 2) → (α ⊕ Fin 2) ⊕ Fin 2) a₂b
  let bp := idealPairRelabel (Sum.inl : (α ⊕ Fin 2) → (α ⊕ Fin 2) ⊕ Fin 2) bV
  let pV : IdealPairTerm D ((α ⊕ Fin 2) ⊕ Fin 2) := varPair (Sum.inr 0) (Sum.inr 1)
  let a₁pq := idealPairRelabel (Sum.inl : _ → ((α ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2) a₁p
  let a₂pq := idealPairRelabel (Sum.inl : _ → ((α ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2) a₂p
  let bpq := idealPairRelabel (Sum.inl : _ → ((α ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2) bp
  let ppq := idealPairRelabel (Sum.inl : _ → ((α ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2) pV
  let qV : IdealPairTerm D (((α ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2) := varPair (Sum.inr 0) (Sum.inr 1)
  let a₁pqq := idealPairRelabel (Sum.inl : _ → (((α ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2) a₁pq
  let a₂pqq := idealPairRelabel (Sum.inl : _ → (((α ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2) a₂pq
  let bpqq := idealPairRelabel (Sum.inl : _ → (((α ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2) bpq
  let ppqq := idealPairRelabel (Sum.inl : _ → (((α ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2) ppq
  let qpqq := idealPairRelabel (Sum.inl : _ → (((α ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2) qV
  let q'V : IdealPairTerm D ((((α ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2) :=
    varPair (Sum.inr 0) (Sum.inr 1)
  let fwd := ((idealPrimeFormula pV ⊓ idealLeFormula a₁p pV).imp
    ((idealPrimeFormula qV ⊓ idealLeFormula a₂pq qV ⊓
      edgeFormula testF legF a₁pq a₂pq bpq ppq qV ⊓
      ((idealPrimeFormula q'V ⊓ idealLeFormula a₂pqq q'V ⊓
        edgeFormula testF legF a₁pqq a₂pqq bpqq ppqq q'V).imp
        (idealEqFormula q'V qpqq)).iAlls (Fin 2)).iExs (Fin 2))).iAlls (Fin 2)
  let bwd := ((idealPrimeFormula pV ⊓ idealLeFormula a₂p pV).imp
    ((idealPrimeFormula qV ⊓ idealLeFormula a₁pq qV ⊓
      edgeFormula testF legF a₁pq a₂pq bpq qV ppq ⊓
      ((idealPrimeFormula q'V ⊓ idealLeFormula a₁pqq q'V ⊓
        edgeFormula testF legF a₁pqq a₂pqq bpqq q'V ppqq).imp
        (idealEqFormula q'V qpqq)).iAlls (Fin 2)).iExs (Fin 2))).iAlls (Fin 2)
  (idealNonzeroFormula bV ⊓ fwd ⊓ bwd).iExs (Fin 2)

private lemma realize_disjEqCardFormula_iff {D α : Type*} [CommRing D] [IsDedekindDomain D]
    {M₀ : D} {IsTestPrime : HeightOneSpectrum D → Prop}
    {testF : Language.ring[[(Set.univ : Set D)]].Formula (Fin 2)}
    (htest : ∀ a b : D, ∀ P : HeightOneSpectrum D,
      Ideal.span {a, b} = P.asIdeal → (testF.Realize ![a, b] ↔ IsTestPrime P))
    {Rel : HeightOneSpectrum D → HeightOneSpectrum D → Prop}
    {legF : Language.ring[[(Set.univ : Set D)]].Formula (Fin 4)}
    (hleg : ∀ p₁ p₂ q₁ q₂ : D, ∀ P Q : HeightOneSpectrum D,
      Ideal.span {p₁, p₂} = P.asIdeal → Ideal.span {q₁, q₂} = Q.asIdeal →
      M₀ ∉ P.asIdeal → IsTestPrime Q → P ≠ Q → (legF.Realize ![p₁, p₂, q₁, q₂] ↔ Rel P Q))
    (huniv : ∀ (S T : Finset (HeightOneSpectrum D)),
      (∀ P ∈ S, M₀ ∉ P.asIdeal) → T ⊆ S →
      ∃ Q : HeightOneSpectrum D, IsTestPrime Q ∧ Q ∉ S ∧ ∀ P ∈ S, Rel P Q ↔ P ∉ T)
    {a₁ a₂ : IdealPairTerm D α} {v : α → D}
    {S₁ S₂ : Finset (HeightOneSpectrum D)} (hdisj : Disjoint S₁ S₂)
    (hS₁ : ∀ X ∈ S₁, M₀ ∉ X.asIdeal) (hS₂ : ∀ Y ∈ S₂, M₀ ∉ Y.asIdeal)
    (ha₁ : idealPairSpan a₁ v = ∏ X ∈ S₁, X.asIdeal)
    (ha₂ : idealPairSpan a₂ v = ∏ Y ∈ S₂, Y.asIdeal) :
    (disjEqCardFormula testF legF a₁ a₂).Realize v ↔ S₁.card = S₂.card := by
  classical
  let ERel (B : Ideal D) (P Q : HeightOneSpectrum D) : Prop :=
    ∃ R : HeightOneSpectrum D, IsTestPrime R ∧ B ≤ R.asIdeal ∧ R ∉ S₁ ∧ R ∉ S₂ ∧
      ¬Rel P R ∧ ¬Rel Q R ∧ ∀ X, (X ∈ S₁ ∨ X ∈ S₂) → ¬Rel X R → X = P ∨ X = Q
  have hiff : (disjEqCardFormula testF legF a₁ a₂).Realize v ↔
      ∃ B : Ideal D, B ≠ ⊥ ∧
        (∀ P ∈ S₁, ∃! Q, Q ∈ S₂ ∧ ERel B P Q) ∧
        (∀ Q ∈ S₂, ∃! P, P ∈ S₁ ∧ ERel B P Q) := by
    rw [disjEqCardFormula, Formula.realize_iExs]
    constructor
    · rintro ⟨wb, hwb⟩
      simp only [Formula.realize_inf, realize_idealNonzeroFormula_iff, Formula.realize_iAlls,
        Formula.realize_imp, Formula.realize_iExs, realize_idealPrimeFormula_iff,
        realize_idealLeFormula_iff, realize_idealEqFormula_iff, idealPairSpan_relabel,
        idealPairSpan_varPair, Sum.elim_inr] at hwb
      rcases hwb with ⟨⟨hb0, hfwd⟩, hbwd⟩
      let B := Ideal.span {wb 0, wb 1}
      refine ⟨B, hb0, fun P hPS₁ ↦ ?_, fun Q hQS₂ ↦ ?_⟩
      · obtain ⟨p₁, p₂, hp⟩ := exists_pair_eq_ideal P.ne_bot
        have hfp := hfwd ![p₁, p₂]
        obtain ⟨wq, ⟨⟨⟨⟨Q, hQ⟩, hQle⟩, hedge⟩, huniq⟩⟩ := hfp ⟨⟨P, by simpa using hp.symm⟩, by
          simpa [Function.comp_def, ha₁, hp, prod_heightOneSpectrum_le_iff] using hPS₁⟩
        have hQS₂ : Q ∈ S₂ := by
          simpa [Function.comp_def, ha₂, ← hQ, prod_heightOneSpectrum_le_iff] using hQle
        have hER : ERel B P Q := by
          have h1 := (realize_edgeFormula_iff htest hleg hS₁ hS₂
            (a₁ := idealPairRelabel Sum.inl
              (idealPairRelabel Sum.inl (idealPairRelabel Sum.inl a₁)))
            (a₂ := idealPairRelabel Sum.inl
              (idealPairRelabel Sum.inl (idealPairRelabel Sum.inl a₂)))
            (b := idealPairRelabel Sum.inl
              (idealPairRelabel Sum.inl (varPair (Sum.inr 0) (Sum.inr 1))))
            (p := idealPairRelabel Sum.inl (varPair (Sum.inr 0) (Sum.inr 1)))
            (q := varPair (Sum.inr 0) (Sum.inr 1))
            (v := Sum.elim (Sum.elim (Sum.elim v wb) ![p₁, p₂]) wq)
            (by simpa [Function.comp_def] using ha₁)
            (by simpa [Function.comp_def] using ha₂)
            (by simpa [idealPairSpan_varPair, Function.comp_def] using hp)
            (by simpa [idealPairSpan_varPair] using hQ.symm) hPS₁ hQS₂).mp hedge
          simpa [ERel, B, idealPairSpan_varPair, Function.comp_def] using h1
        refine ⟨Q, ⟨hQS₂, hER⟩, fun Q' ⟨hQ'S₂, hER'⟩ ↦ ?_⟩
        obtain ⟨q₁', q₂', hq'⟩ := exists_pair_eq_ideal Q'.ne_bot
        have hedge' := (realize_edgeFormula_iff htest hleg hS₁ hS₂
          (a₁ := idealPairRelabel Sum.inl (idealPairRelabel Sum.inl
            (idealPairRelabel Sum.inl (idealPairRelabel Sum.inl a₁))))
          (a₂ := idealPairRelabel Sum.inl (idealPairRelabel Sum.inl
            (idealPairRelabel Sum.inl (idealPairRelabel Sum.inl a₂))))
          (b := idealPairRelabel Sum.inl (idealPairRelabel Sum.inl
            (idealPairRelabel Sum.inl (varPair (Sum.inr 0) (Sum.inr 1)))))
          (p := idealPairRelabel Sum.inl
            (idealPairRelabel Sum.inl (varPair (Sum.inr 0) (Sum.inr 1))))
          (q := varPair (Sum.inr 0) (Sum.inr 1))
          (v := Sum.elim (Sum.elim (Sum.elim (Sum.elim v wb) ![p₁, p₂]) wq) ![q₁', q₂'])
          (by simpa [Function.comp_def] using ha₁)
          (by simpa [Function.comp_def] using ha₂)
          (by simpa [idealPairSpan_varPair, Function.comp_def] using hp)
          (by simpa [idealPairSpan_varPair] using hq') hPS₁ hQ'S₂).mpr
            (by simpa [ERel, B, idealPairSpan_varPair, Function.comp_def] using hER')
        have hu := huniq ![q₁', q₂'] ⟨⟨⟨Q', by simpa using hq'.symm⟩, by
          simpa [hq', Function.comp_def, ha₂, prod_heightOneSpectrum_le_iff] using hQ'S₂⟩,
          hedge'⟩
        have hEq : Q'.asIdeal = Q.asIdeal := by
          simpa [hq', ← hQ, Function.comp_def] using hu
        exact HeightOneSpectrum.ext hEq
      · obtain ⟨q₁, q₂, hq⟩ := exists_pair_eq_ideal Q.ne_bot
        have hbq := hbwd ![q₁, q₂]
        obtain ⟨wp, ⟨⟨⟨⟨P, hP⟩, hPle⟩, hedge⟩, huniq⟩⟩ := hbq ⟨⟨Q, by simpa using hq.symm⟩, by
          simpa [Function.comp_def, ha₂, hq, prod_heightOneSpectrum_le_iff] using hQS₂⟩
        have hPS₁ : P ∈ S₁ := by
          simpa [Function.comp_def, ha₁, ← hP, prod_heightOneSpectrum_le_iff] using hPle
        have hER : ERel B P Q := by
          have h1 := (realize_edgeFormula_iff htest hleg hS₁ hS₂
            (a₁ := idealPairRelabel Sum.inl
              (idealPairRelabel Sum.inl (idealPairRelabel Sum.inl a₁)))
            (a₂ := idealPairRelabel Sum.inl
              (idealPairRelabel Sum.inl (idealPairRelabel Sum.inl a₂)))
            (b := idealPairRelabel Sum.inl
              (idealPairRelabel Sum.inl (varPair (Sum.inr 0) (Sum.inr 1))))
            (p := varPair (Sum.inr 0) (Sum.inr 1))
            (q := idealPairRelabel Sum.inl (varPair (Sum.inr 0) (Sum.inr 1)))
            (v := Sum.elim (Sum.elim (Sum.elim v wb) ![q₁, q₂]) wp)
            (by simpa [Function.comp_def] using ha₁)
            (by simpa [Function.comp_def] using ha₂)
            (by simpa [idealPairSpan_varPair] using hP.symm)
            (by simpa [idealPairSpan_varPair, Function.comp_def] using hq) hPS₁ hQS₂).mp hedge
          simpa [ERel, B, idealPairSpan_varPair, Function.comp_def] using h1
        refine ⟨P, ⟨hPS₁, hER⟩, fun P' ⟨hP'S₁, hER'⟩ ↦ ?_⟩
        obtain ⟨p₁', p₂', hp'⟩ := exists_pair_eq_ideal P'.ne_bot
        have hedge' := (realize_edgeFormula_iff htest hleg hS₁ hS₂
          (a₁ := idealPairRelabel Sum.inl (idealPairRelabel Sum.inl
            (idealPairRelabel Sum.inl (idealPairRelabel Sum.inl a₁))))
          (a₂ := idealPairRelabel Sum.inl (idealPairRelabel Sum.inl
            (idealPairRelabel Sum.inl (idealPairRelabel Sum.inl a₂))))
          (b := idealPairRelabel Sum.inl (idealPairRelabel Sum.inl
            (idealPairRelabel Sum.inl (varPair (Sum.inr 0) (Sum.inr 1)))))
          (p := varPair (Sum.inr 0) (Sum.inr 1))
          (q := idealPairRelabel Sum.inl
            (idealPairRelabel Sum.inl (varPair (Sum.inr 0) (Sum.inr 1))))
          (v := Sum.elim (Sum.elim (Sum.elim (Sum.elim v wb) ![q₁, q₂]) wp) ![p₁', p₂'])
          (by simpa [Function.comp_def] using ha₁)
          (by simpa [Function.comp_def] using ha₂)
          (by simpa [idealPairSpan_varPair] using hp')
          (by simpa [idealPairSpan_varPair, Function.comp_def] using hq) hP'S₁ hQS₂).mpr
            (by simpa [ERel, B, idealPairSpan_varPair, Function.comp_def] using hER')
        have hu := huniq ![p₁', p₂'] ⟨⟨⟨P', by simpa using hp'.symm⟩, by
          simpa [hp', Function.comp_def, ha₁, prod_heightOneSpectrum_le_iff] using hP'S₁⟩,
          hedge'⟩
        have hEq : P'.asIdeal = P.asIdeal := by
          simpa [hp', ← hP, Function.comp_def] using hu
        exact HeightOneSpectrum.ext hEq
    · rintro ⟨B, hB0, hfwd, hbwd⟩
      obtain ⟨b₁, b₂, hb⟩ := exists_pair_eq_ideal hB0
      refine ⟨![b₁, b₂], ?_⟩
      simp only [Formula.realize_inf, realize_idealNonzeroFormula_iff, Formula.realize_iAlls,
        Formula.realize_imp, Formula.realize_iExs, realize_idealPrimeFormula_iff,
        realize_idealLeFormula_iff, realize_idealEqFormula_iff, idealPairSpan_relabel,
        idealPairSpan_varPair, Sum.elim_inr]
      refine ⟨⟨by simpa [hb] using hB0, fun wp ⟨⟨P, hP⟩, hPle⟩ ↦ ?_⟩,
        fun wq ⟨⟨Q, hQ⟩, hQle⟩ ↦ ?_⟩
      · have hPS₁ : P ∈ S₁ := by
          simpa [Function.comp_def, ha₁, ← hP, prod_heightOneSpectrum_le_iff] using hPle
        obtain ⟨Q, ⟨hQS₂, hER⟩, hQuniq⟩ := hfwd P hPS₁
        obtain ⟨q₁, q₂, hq⟩ := exists_pair_eq_ideal Q.ne_bot
        refine ⟨![q₁, q₂], ⟨⟨⟨⟨Q, by simpa using hq.symm⟩, ?_⟩, ?_⟩, ?_⟩⟩
        · simpa [Function.comp_def, ha₂, hq, prod_heightOneSpectrum_le_iff] using hQS₂
        · exact (realize_edgeFormula_iff htest hleg hS₁ hS₂
            (a₁ := idealPairRelabel Sum.inl
              (idealPairRelabel Sum.inl (idealPairRelabel Sum.inl a₁)))
            (a₂ := idealPairRelabel Sum.inl
              (idealPairRelabel Sum.inl (idealPairRelabel Sum.inl a₂)))
            (b := idealPairRelabel Sum.inl
              (idealPairRelabel Sum.inl (varPair (Sum.inr 0) (Sum.inr 1))))
            (p := idealPairRelabel Sum.inl (varPair (Sum.inr 0) (Sum.inr 1)))
            (q := varPair (Sum.inr 0) (Sum.inr 1))
            (v := Sum.elim (Sum.elim (Sum.elim v ![b₁, b₂]) wp) ![q₁, q₂])
            (by simpa [Function.comp_def] using ha₁)
            (by simpa [Function.comp_def] using ha₂)
            (by simpa [idealPairSpan_varPair, Function.comp_def] using hP.symm)
            (by simpa [idealPairSpan_varPair] using hq) hPS₁ hQS₂).mpr
              (by simpa [ERel, idealPairSpan_varPair, Function.comp_def, hb] using hER)
        · rintro wq' ⟨⟨⟨Q', hQ'⟩, hQ'le⟩, hedge'⟩
          have hQ'S₂ : Q' ∈ S₂ := by
            simpa [Function.comp_def, ha₂, ← hQ', prod_heightOneSpectrum_le_iff] using hQ'le
          have hER' : ERel B P Q' := by
            have h1 := (realize_edgeFormula_iff htest hleg hS₁ hS₂
              (a₁ := idealPairRelabel Sum.inl (idealPairRelabel Sum.inl
                (idealPairRelabel Sum.inl (idealPairRelabel Sum.inl a₁))))
              (a₂ := idealPairRelabel Sum.inl (idealPairRelabel Sum.inl
                (idealPairRelabel Sum.inl (idealPairRelabel Sum.inl a₂))))
              (b := idealPairRelabel Sum.inl (idealPairRelabel Sum.inl
                (idealPairRelabel Sum.inl (varPair (Sum.inr 0) (Sum.inr 1)))))
              (p := idealPairRelabel Sum.inl
                (idealPairRelabel Sum.inl (varPair (Sum.inr 0) (Sum.inr 1))))
              (q := varPair (Sum.inr 0) (Sum.inr 1))
              (v := Sum.elim (Sum.elim (Sum.elim (Sum.elim v ![b₁, b₂]) wp) ![q₁, q₂]) wq')
              (by simpa [Function.comp_def] using ha₁)
              (by simpa [Function.comp_def] using ha₂)
              (by simpa [idealPairSpan_varPair, Function.comp_def] using hP.symm)
              (by simpa [idealPairSpan_varPair] using hQ'.symm) hPS₁ hQ'S₂).mp hedge'
            simpa [ERel, idealPairSpan_varPair, Function.comp_def, hb] using h1
          have hEq := hQuniq Q' ⟨hQ'S₂, hER'⟩
          simp [← hQ', hq, hEq]
      · have hQS₂ : Q ∈ S₂ := by
          simpa [Function.comp_def, ha₂, ← hQ, prod_heightOneSpectrum_le_iff] using hQle
        obtain ⟨P, ⟨hPS₁, hER⟩, hPuniq⟩ := hbwd Q hQS₂
        obtain ⟨p₁, p₂, hp⟩ := exists_pair_eq_ideal P.ne_bot
        refine ⟨![p₁, p₂], ⟨⟨⟨⟨P, by simpa using hp.symm⟩, ?_⟩, ?_⟩, ?_⟩⟩
        · simpa [Function.comp_def, ha₁, hp, prod_heightOneSpectrum_le_iff] using hPS₁
        · exact (realize_edgeFormula_iff htest hleg hS₁ hS₂
            (a₁ := idealPairRelabel Sum.inl
              (idealPairRelabel Sum.inl (idealPairRelabel Sum.inl a₁)))
            (a₂ := idealPairRelabel Sum.inl
              (idealPairRelabel Sum.inl (idealPairRelabel Sum.inl a₂)))
            (b := idealPairRelabel Sum.inl
              (idealPairRelabel Sum.inl (varPair (Sum.inr 0) (Sum.inr 1))))
            (p := varPair (Sum.inr 0) (Sum.inr 1))
            (q := idealPairRelabel Sum.inl (varPair (Sum.inr 0) (Sum.inr 1)))
            (v := Sum.elim (Sum.elim (Sum.elim v ![b₁, b₂]) wq) ![p₁, p₂])
            (by simpa [Function.comp_def] using ha₁)
            (by simpa [Function.comp_def] using ha₂)
            (by simpa [idealPairSpan_varPair] using hp)
            (by simpa [idealPairSpan_varPair, Function.comp_def] using hQ.symm) hPS₁ hQS₂).mpr
              (by simpa [ERel, idealPairSpan_varPair, Function.comp_def, hb] using hER)
        · rintro wp' ⟨⟨⟨P', hP'⟩, hP'le⟩, hedge'⟩
          have hP'S₁ : P' ∈ S₁ := by
            simpa [Function.comp_def, ha₁, ← hP', prod_heightOneSpectrum_le_iff] using hP'le
          have hER' : ERel B P' Q := by
            have h1 := (realize_edgeFormula_iff htest hleg hS₁ hS₂
              (a₁ := idealPairRelabel Sum.inl (idealPairRelabel Sum.inl
                (idealPairRelabel Sum.inl (idealPairRelabel Sum.inl a₁))))
              (a₂ := idealPairRelabel Sum.inl (idealPairRelabel Sum.inl
                (idealPairRelabel Sum.inl (idealPairRelabel Sum.inl a₂))))
              (b := idealPairRelabel Sum.inl (idealPairRelabel Sum.inl
                (idealPairRelabel Sum.inl (varPair (Sum.inr 0) (Sum.inr 1)))))
              (p := varPair (Sum.inr 0) (Sum.inr 1))
              (q := idealPairRelabel Sum.inl
                (idealPairRelabel Sum.inl (varPair (Sum.inr 0) (Sum.inr 1))))
              (v := Sum.elim (Sum.elim (Sum.elim (Sum.elim v ![b₁, b₂]) wq) ![p₁, p₂]) wp')
              (by simpa [Function.comp_def] using ha₁)
              (by simpa [Function.comp_def] using ha₂)
              (by simpa [idealPairSpan_varPair] using hP'.symm)
              (by simpa [idealPairSpan_varPair, Function.comp_def] using hQ.symm) hP'S₁ hQS₂).mp
                hedge'
            simpa [ERel, idealPairSpan_varPair, Function.comp_def, hb] using h1
          have hEq := hPuniq P' ⟨hP'S₁, hER'⟩
          simp [← hP', hp, hEq]
  rw [hiff]
  constructor
  · rintro ⟨B, _, hfwd, hbwd⟩
    refine Finset.card_bij (fun P hP ↦ Classical.choose (hfwd P hP))
      (fun P hP ↦ (Classical.choose_spec (hfwd P hP)).1.1)
      (fun P₁ hP₁ P₂ hP₂ heq ↦ ?_) (fun Q hQ ↦ ?_)
    · have h1 := (Classical.choose_spec (hfwd P₁ hP₁)).1
      have h2 := (Classical.choose_spec (hfwd P₂ hP₂)).1
      obtain ⟨P₀, _, hP₀u⟩ := hbwd (Classical.choose (hfwd P₁ hP₁)) h1.1
      rw [← heq] at h2
      exact (hP₀u P₁ ⟨hP₁, h1.2⟩).trans (hP₀u P₂ ⟨hP₂, h2.2⟩).symm
    · obtain ⟨P, ⟨hPS₁, hER⟩, _⟩ := hbwd Q hQ
      refine ⟨P, hPS₁, ?_⟩
      exact ((Classical.choose_spec (hfwd P hPS₁)).2 Q ⟨hQ, hER⟩).symm
  · intro hcard
    have hfc : Fintype.card S₁ = Fintype.card S₂ := by simpa using hcard
    let e : S₁ ≃ S₂ := Fintype.equivOfCardEq hfc
    let E : Finset (HeightOneSpectrum D × HeightOneSpectrum D) :=
      Finset.univ.image (fun x : S₁ ↦ (x.1, (e x).1))
    have hE : ∀ p ∈ E, p.1 ∈ S₁ ∧ p.2 ∈ S₂ := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
      exact ⟨x.2, (e x).2⟩
    obtain ⟨B, hB0, hBrel⟩ := exists_ideal_realizing_bipartite huniv hdisj hS₁ hS₂ E hE
    refine ⟨B, hB0, fun P hPS₁ ↦ ?_, fun Q hQS₂ ↦ ?_⟩
    · refine ⟨(e ⟨P, hPS₁⟩).1, ⟨(e ⟨P, hPS₁⟩).2, (hBrel P hPS₁ _ (e ⟨P, hPS₁⟩).2).mpr ?_⟩, ?_⟩
      · exact Finset.mem_image.mpr ⟨⟨P, hPS₁⟩, Finset.mem_univ _, rfl⟩
      · rintro Q ⟨hQS₂, hER⟩
        rcases Finset.mem_image.mp ((hBrel P hPS₁ Q hQS₂).mp hER) with ⟨x, _, hx⟩
        have hx1 : x = ⟨P, hPS₁⟩ := Subtype.ext (congrArg Prod.fst hx)
        exact (congrArg Prod.snd hx).symm.trans (by rw [hx1])
    · refine ⟨(e.symm ⟨Q, hQS₂⟩).1, ⟨(e.symm ⟨Q, hQS₂⟩).2,
        (hBrel _ (e.symm ⟨Q, hQS₂⟩).2 Q hQS₂).mpr ?_⟩, ?_⟩
      · refine Finset.mem_image.mpr ⟨e.symm ⟨Q, hQS₂⟩, Finset.mem_univ _, ?_⟩
        simp
      · rintro P ⟨hPS₁, hER⟩
        rcases Finset.mem_image.mp ((hBrel P hPS₁ Q hQS₂).mp hER) with ⟨x, _, hx⟩
        have hx2 : e x = ⟨Q, hQS₂⟩ := Subtype.ext (congrArg Prod.snd hx)
        have hxs : x = e.symm ⟨Q, hQS₂⟩ := (e.eq_symm_apply).mpr hx2
        exact (congrArg Prod.fst hx).symm.trans (congrArg Subtype.val hxs)

private noncomputable def eqCardFormula {D α : Type*} (M₀ : D)
    (testF : Language.ring[[(Set.univ : Set D)]].Formula (Fin 2))
    (legF : Language.ring[[(Set.univ : Set D)]].Formula (Fin 4))
    (a₁ a₂ : IdealPairTerm D α) : Language.ring[[(Set.univ : Set D)]].Formula α :=
  let a₁' := idealPairRelabel (Sum.inl : α → α ⊕ Fin 2) a₁
  let a₂' := idealPairRelabel (Sum.inl : α → α ⊕ Fin 2) a₂
  let cV : IdealPairTerm D (α ⊕ Fin 2) := varPair (Sum.inr 0) (Sum.inr 1)
  (sqFreeGoodFormula M₀ cV ⊓ idealCoprimeFormula a₁' cV ⊓ idealCoprimeFormula a₂' cV ⊓
    disjEqCardFormula testF legF a₁' cV ⊓ disjEqCardFormula testF legF a₂' cV).iExs (Fin 2)

private lemma realize_eqCardFormula_iff {D α : Type*} [CommRing D] [IsDedekindDomain D]
    {M₀ : D} (hinf : {P : HeightOneSpectrum D | M₀ ∉ P.asIdeal}.Infinite)
    {IsTestPrime : HeightOneSpectrum D → Prop}
    {testF : Language.ring[[(Set.univ : Set D)]].Formula (Fin 2)}
    (htest : ∀ a b : D, ∀ P : HeightOneSpectrum D,
      Ideal.span {a, b} = P.asIdeal → (testF.Realize ![a, b] ↔ IsTestPrime P))
    {Rel : HeightOneSpectrum D → HeightOneSpectrum D → Prop}
    {legF : Language.ring[[(Set.univ : Set D)]].Formula (Fin 4)}
    (hleg : ∀ p₁ p₂ q₁ q₂ : D, ∀ P Q : HeightOneSpectrum D,
      Ideal.span {p₁, p₂} = P.asIdeal → Ideal.span {q₁, q₂} = Q.asIdeal →
      M₀ ∉ P.asIdeal → IsTestPrime Q → P ≠ Q → (legF.Realize ![p₁, p₂, q₁, q₂] ↔ Rel P Q))
    (huniv : ∀ (S T : Finset (HeightOneSpectrum D)),
      (∀ P ∈ S, M₀ ∉ P.asIdeal) → T ⊆ S →
      ∃ Q : HeightOneSpectrum D, IsTestPrime Q ∧ Q ∉ S ∧ ∀ P ∈ S, Rel P Q ↔ P ∉ T)
    {a₁ a₂ : IdealPairTerm D α} {v : α → D}
    {S₁ S₂ : Finset (HeightOneSpectrum D)}
    (hS₁ : ∀ X ∈ S₁, M₀ ∉ X.asIdeal) (hS₂ : ∀ Y ∈ S₂, M₀ ∉ Y.asIdeal)
    (ha₁ : idealPairSpan a₁ v = ∏ X ∈ S₁, X.asIdeal)
    (ha₂ : idealPairSpan a₂ v = ∏ Y ∈ S₂, Y.asIdeal) :
    (eqCardFormula M₀ testF legF a₁ a₂).Realize v ↔ S₁.card = S₂.card := by
  classical
  rw [eqCardFormula, Formula.realize_iExs]
  constructor
  · rintro ⟨wc, hwc⟩
    simp only [Formula.realize_inf, realize_sqFreeGoodFormula_iff,
      realize_idealCoprimeFormula_iff] at hwc
    rcases hwc with ⟨⟨⟨⟨⟨S₃, hS₃, hC⟩, hcop1⟩, hcop2⟩, hd1⟩, hd2⟩
    have ha1' : idealPairSpan (idealPairRelabel Sum.inl a₁) (Sum.elim v wc) =
        ∏ X ∈ S₁, X.asIdeal := by simpa [idealPairSpan_relabel, Function.comp_def] using ha₁
    have ha2' : idealPairSpan (idealPairRelabel Sum.inl a₂) (Sum.elim v wc) =
        ∏ Y ∈ S₂, Y.asIdeal := by simpa [idealPairSpan_relabel, Function.comp_def] using ha₂
    rw [ha1', hC, isCoprime_prod_heightOneSpectrum_iff] at hcop1
    rw [ha2', hC, isCoprime_prod_heightOneSpectrum_iff] at hcop2
    have h1 := (realize_disjEqCardFormula_iff htest hleg huniv hcop1 hS₁ hS₃ ha1' hC).mp hd1
    have h2 := (realize_disjEqCardFormula_iff htest hleg huniv hcop2 hS₂ hS₃ ha2' hC).mp hd2
    exact h1.trans h2.symm
  · intro hcard
    obtain ⟨S₃, hdisj, hS₃, hS₃card⟩ := exists_goodSqFree_disjoint_card hinf (S₁ ∪ S₂) S₁.card
    obtain ⟨c₁, c₂, hc⟩ := exists_pair_eq_ideal (prod_heightOneSpectrum_ne_bot S₃)
    refine ⟨![c₁, c₂], ?_⟩
    simp only [Formula.realize_inf, realize_sqFreeGoodFormula_iff, realize_idealCoprimeFormula_iff]
    have hC : idealPairSpan (varPair (Sum.inr 0) (Sum.inr 1)) (Sum.elim v ![c₁, c₂]) =
        ∏ Z ∈ S₃, Z.asIdeal := by simpa [idealPairSpan_varPair] using hc
    have hdisj1 : Disjoint S₁ S₃ := (Finset.disjoint_union_right.mp hdisj).1.symm
    have hdisj2 : Disjoint S₂ S₃ := (Finset.disjoint_union_right.mp hdisj).2.symm
    have ha1' : idealPairSpan (idealPairRelabel Sum.inl a₁) (Sum.elim v ![c₁, c₂]) =
        ∏ X ∈ S₁, X.asIdeal := by simpa [idealPairSpan_relabel, Function.comp_def] using ha₁
    have ha2' : idealPairSpan (idealPairRelabel Sum.inl a₂) (Sum.elim v ![c₁, c₂]) =
        ∏ Y ∈ S₂, Y.asIdeal := by simpa [idealPairSpan_relabel, Function.comp_def] using ha₂
    refine ⟨⟨⟨⟨⟨S₃, hS₃, hC⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [ha1', hC, isCoprime_prod_heightOneSpectrum_iff]; exact hdisj1
    · rw [ha2', hC, isCoprime_prod_heightOneSpectrum_iff]; exact hdisj2
    · exact (realize_disjEqCardFormula_iff htest hleg huniv hdisj1 hS₁ hS₃ ha1' hC).mpr hS₃card.symm
    · exact (realize_disjEqCardFormula_iff htest hleg huniv hdisj2 hS₂ hS₃ ha2' hC).mpr
        (hcard.symm.trans hS₃card.symm)

private noncomputable def addCardFormula {D α : Type*} (M₀ : D)
    (testF : Language.ring[[(Set.univ : Set D)]].Formula (Fin 2))
    (legF : Language.ring[[(Set.univ : Set D)]].Formula (Fin 4))
    (a₁ a₂ a₃ : IdealPairTerm D α) : Language.ring[[(Set.univ : Set D)]].Formula α :=
  let a₁' := idealPairRelabel (Sum.inl : α → α ⊕ Fin 4) a₁
  let a₂' := idealPairRelabel (Sum.inl : α → α ⊕ Fin 4) a₂
  let a₃' := idealPairRelabel (Sum.inl : α → α ⊕ Fin 4) a₃
  let cV : IdealPairTerm D (α ⊕ Fin 4) := varPair (Sum.inr 0) (Sum.inr 1)
  let dV : IdealPairTerm D (α ⊕ Fin 4) := varPair (Sum.inr 2) (Sum.inr 3)
  (sqFreeGoodFormula M₀ cV ⊓ sqFreeGoodFormula M₀ dV ⊓ idealCoprimeFormula cV dV ⊓
    idealMulFormula cV dV a₃' ⊓ eqCardFormula M₀ testF legF cV a₁' ⊓
    eqCardFormula M₀ testF legF dV a₂').iExs (Fin 4)

private lemma realize_addCardFormula_iff {D α : Type*} [CommRing D] [IsDedekindDomain D]
    {M₀ : D} (hinf : {P : HeightOneSpectrum D | M₀ ∉ P.asIdeal}.Infinite)
    {IsTestPrime : HeightOneSpectrum D → Prop}
    {testF : Language.ring[[(Set.univ : Set D)]].Formula (Fin 2)}
    (htest : ∀ a b : D, ∀ P : HeightOneSpectrum D,
      Ideal.span {a, b} = P.asIdeal → (testF.Realize ![a, b] ↔ IsTestPrime P))
    {Rel : HeightOneSpectrum D → HeightOneSpectrum D → Prop}
    {legF : Language.ring[[(Set.univ : Set D)]].Formula (Fin 4)}
    (hleg : ∀ p₁ p₂ q₁ q₂ : D, ∀ P Q : HeightOneSpectrum D,
      Ideal.span {p₁, p₂} = P.asIdeal → Ideal.span {q₁, q₂} = Q.asIdeal →
      M₀ ∉ P.asIdeal → IsTestPrime Q → P ≠ Q → (legF.Realize ![p₁, p₂, q₁, q₂] ↔ Rel P Q))
    (huniv : ∀ (S T : Finset (HeightOneSpectrum D)),
      (∀ P ∈ S, M₀ ∉ P.asIdeal) → T ⊆ S →
      ∃ Q : HeightOneSpectrum D, IsTestPrime Q ∧ Q ∉ S ∧ ∀ P ∈ S, Rel P Q ↔ P ∉ T)
    {a₁ a₂ a₃ : IdealPairTerm D α} {v : α → D}
    {S₁ S₂ S₃ : Finset (HeightOneSpectrum D)}
    (hS₁ : ∀ X ∈ S₁, M₀ ∉ X.asIdeal) (hS₂ : ∀ Y ∈ S₂, M₀ ∉ Y.asIdeal)
    (hS₃ : ∀ Z ∈ S₃, M₀ ∉ Z.asIdeal)
    (ha₁ : idealPairSpan a₁ v = ∏ X ∈ S₁, X.asIdeal)
    (ha₂ : idealPairSpan a₂ v = ∏ Y ∈ S₂, Y.asIdeal)
    (ha₃ : idealPairSpan a₃ v = ∏ Z ∈ S₃, Z.asIdeal) :
    (addCardFormula M₀ testF legF a₁ a₂ a₃).Realize v ↔ S₁.card + S₂.card = S₃.card := by
  classical
  rw [addCardFormula, Formula.realize_iExs]
  constructor
  · rintro ⟨w, hw⟩
    simp only [Formula.realize_inf, realize_sqFreeGoodFormula_iff, realize_idealCoprimeFormula_iff,
      realize_idealMulFormula_iff] at hw
    rcases hw with ⟨⟨⟨⟨⟨⟨SC, hSC, hC⟩, ⟨SD, hSD, hD⟩⟩, hcop⟩, hmul⟩, heq1⟩, heq2⟩
    have ha1' : idealPairSpan (idealPairRelabel Sum.inl a₁) (Sum.elim v w) =
        ∏ X ∈ S₁, X.asIdeal := by simpa [idealPairSpan_relabel, Function.comp_def] using ha₁
    have ha2' : idealPairSpan (idealPairRelabel Sum.inl a₂) (Sum.elim v w) =
        ∏ Y ∈ S₂, Y.asIdeal := by simpa [idealPairSpan_relabel, Function.comp_def] using ha₂
    have ha3' : idealPairSpan (idealPairRelabel Sum.inl a₃) (Sum.elim v w) =
        ∏ Z ∈ S₃, Z.asIdeal := by simpa [idealPairSpan_relabel, Function.comp_def] using ha₃
    rw [hC, hD, isCoprime_prod_heightOneSpectrum_iff] at hcop
    rw [hC, hD, ha3', ← Finset.prod_union hcop] at hmul
    have hunion : SC ∪ SD = S₃ := prod_heightOneSpectrum_inj hmul
    have hc1 := (realize_eqCardFormula_iff hinf htest hleg huniv hSC hS₁ hC ha1').mp heq1
    have hc2 := (realize_eqCardFormula_iff hinf htest hleg huniv hSD hS₂ hD ha2').mp heq2
    rw [← hc1, ← hc2, ← Finset.card_union_of_disjoint hcop, hunion]
  · intro hsum
    obtain ⟨SC, hSCsub, hSCcard⟩ := Finset.exists_subset_card_eq (show S₁.card ≤ S₃.card by omega)
    let SD := S₃ \ SC
    have hdisj : Disjoint SC SD := Finset.disjoint_sdiff
    have hunion : SC ∪ SD = S₃ := Finset.union_sdiff_of_subset hSCsub
    have hSDcard : SD.card = S₂.card := by
      have := Finset.card_union_of_disjoint hdisj
      rw [hunion, hSCcard] at this
      omega
    have hSC : ∀ X ∈ SC, M₀ ∉ X.asIdeal := fun X hX ↦ hS₃ X (hSCsub hX)
    have hSD : ∀ Y ∈ SD, M₀ ∉ Y.asIdeal := fun Y hY ↦ hS₃ Y (Finset.sdiff_subset hY)
    obtain ⟨c₁, c₂, hc⟩ := exists_pair_eq_ideal (prod_heightOneSpectrum_ne_bot SC)
    obtain ⟨d₁, d₂, hd⟩ := exists_pair_eq_ideal (prod_heightOneSpectrum_ne_bot SD)
    refine ⟨![c₁, c₂, d₁, d₂], ?_⟩
    simp only [Formula.realize_inf, realize_sqFreeGoodFormula_iff, realize_idealCoprimeFormula_iff,
      realize_idealMulFormula_iff]
    have hC : idealPairSpan (varPair (Sum.inr 0) (Sum.inr 1)) (Sum.elim v ![c₁, c₂, d₁, d₂]) =
        ∏ X ∈ SC, X.asIdeal := by simpa [idealPairSpan_varPair] using hc
    have hD : idealPairSpan (varPair (Sum.inr 2) (Sum.inr 3)) (Sum.elim v ![c₁, c₂, d₁, d₂]) =
        ∏ Y ∈ SD, Y.asIdeal := by simpa [idealPairSpan_varPair] using hd
    have ha1' : idealPairSpan (idealPairRelabel Sum.inl a₁) (Sum.elim v ![c₁, c₂, d₁, d₂]) =
        ∏ X ∈ S₁, X.asIdeal := by simpa [idealPairSpan_relabel, Function.comp_def] using ha₁
    have ha2' : idealPairSpan (idealPairRelabel Sum.inl a₂) (Sum.elim v ![c₁, c₂, d₁, d₂]) =
        ∏ Y ∈ S₂, Y.asIdeal := by simpa [idealPairSpan_relabel, Function.comp_def] using ha₂
    have ha3' : idealPairSpan (idealPairRelabel Sum.inl a₃) (Sum.elim v ![c₁, c₂, d₁, d₂]) =
        ∏ Z ∈ S₃, Z.asIdeal := by simpa [idealPairSpan_relabel, Function.comp_def] using ha₃
    refine ⟨⟨⟨⟨⟨⟨SC, hSC, hC⟩, ⟨SD, hSD, hD⟩⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [hC, hD, isCoprime_prod_heightOneSpectrum_iff]; exact hdisj
    · rw [hC, hD, ha3', ← Finset.prod_union hdisj, hunion]
    · exact (realize_eqCardFormula_iff hinf htest hleg huniv hSC hS₁ hC ha1').mpr hSCcard
    · exact (realize_eqCardFormula_iff hinf htest hleg huniv hSD hS₂ hD ha2').mpr hSDcard

private noncomputable def mulCardFormula {D α : Type*} (M₀ : D)
    (testF : Language.ring[[(Set.univ : Set D)]].Formula (Fin 2))
    (legF : Language.ring[[(Set.univ : Set D)]].Formula (Fin 4))
    (a₁ a₂ a₃ : IdealPairTerm D α) : Language.ring[[(Set.univ : Set D)]].Formula α :=
  let a₁w := idealPairRelabel (Sum.inl : α → α ⊕ Fin 6) a₁
  let a₂w := idealPairRelabel (Sum.inl : α → α ⊕ Fin 6) a₂
  let a₃w := idealPairRelabel (Sum.inl : α → α ⊕ Fin 6) a₃
  let uV : IdealPairTerm D (α ⊕ Fin 6) := varPair (Sum.inr 0) (Sum.inr 1)
  let wV : IdealPairTerm D (α ⊕ Fin 6) := varPair (Sum.inr 2) (Sum.inr 3)
  let bV : IdealPairTerm D (α ⊕ Fin 6) := varPair (Sum.inr 4) (Sum.inr 5)
  -- Part 1: ∀ q ∣ w, ∃! p ∣ u, Edge(u, w, b, p, q)
  let uq := idealPairRelabel (Sum.inl : (α ⊕ Fin 6) → (α ⊕ Fin 6) ⊕ Fin 2) uV
  let wq := idealPairRelabel (Sum.inl : (α ⊕ Fin 6) → (α ⊕ Fin 6) ⊕ Fin 2) wV
  let bq := idealPairRelabel (Sum.inl : (α ⊕ Fin 6) → (α ⊕ Fin 6) ⊕ Fin 2) bV
  let qV : IdealPairTerm D ((α ⊕ Fin 6) ⊕ Fin 2) := varPair (Sum.inr 0) (Sum.inr 1)
  let uqp := idealPairRelabel (Sum.inl : _ → ((α ⊕ Fin 6) ⊕ Fin 2) ⊕ Fin 2) uq
  let wqp := idealPairRelabel (Sum.inl : _ → ((α ⊕ Fin 6) ⊕ Fin 2) ⊕ Fin 2) wq
  let bqp := idealPairRelabel (Sum.inl : _ → ((α ⊕ Fin 6) ⊕ Fin 2) ⊕ Fin 2) bq
  let qqp := idealPairRelabel (Sum.inl : _ → ((α ⊕ Fin 6) ⊕ Fin 2) ⊕ Fin 2) qV
  let pV : IdealPairTerm D (((α ⊕ Fin 6) ⊕ Fin 2) ⊕ Fin 2) := varPair (Sum.inr 0) (Sum.inr 1)
  let uqpp := idealPairRelabel (Sum.inl : _ → (((α ⊕ Fin 6) ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2) uqp
  let wqpp := idealPairRelabel (Sum.inl : _ → (((α ⊕ Fin 6) ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2) wqp
  let bqpp := idealPairRelabel (Sum.inl : _ → (((α ⊕ Fin 6) ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2) bqp
  let qqpp := idealPairRelabel (Sum.inl : _ → (((α ⊕ Fin 6) ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2) qqp
  let pqpp := idealPairRelabel (Sum.inl : _ → (((α ⊕ Fin 6) ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2) pV
  let p'V : IdealPairTerm D ((((α ⊕ Fin 6) ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2) :=
    varPair (Sum.inr 0) (Sum.inr 1)
  let part1 := ((idealPrimeFormula qV ⊓ idealLeFormula wq qV).imp
    ((idealPrimeFormula pV ⊓ idealLeFormula uqp pV ⊓
      edgeFormula testF legF uqp wqp bqp pV qqp ⊓
      ((idealPrimeFormula p'V ⊓ idealLeFormula uqpp p'V ⊓
        edgeFormula testF legF uqpp wqpp bqpp p'V qqpp).imp
        (idealEqFormula p'V pqpp)).iAlls (Fin 2)).iExs (Fin 2))).iAlls (Fin 2)
  -- Part 2: ∀ p ∣ u, ∃ c GoodSqFree with fiber = {q ∣ w : Edge(u,w,b,p,q)} and EqCard(c, a₂)
  let a₂p := idealPairRelabel (Sum.inl : (α ⊕ Fin 6) → (α ⊕ Fin 6) ⊕ Fin 2) a₂w
  let a₂pc := idealPairRelabel (Sum.inl : _ → ((α ⊕ Fin 6) ⊕ Fin 2) ⊕ Fin 2) a₂p
  let upc := idealPairRelabel (Sum.inl : _ → ((α ⊕ Fin 6) ⊕ Fin 2) ⊕ Fin 2) uq
  let wpc := idealPairRelabel (Sum.inl : _ → ((α ⊕ Fin 6) ⊕ Fin 2) ⊕ Fin 2) wq
  let bpc := idealPairRelabel (Sum.inl : _ → ((α ⊕ Fin 6) ⊕ Fin 2) ⊕ Fin 2) bq
  let ppc := idealPairRelabel (Sum.inl : _ → ((α ⊕ Fin 6) ⊕ Fin 2) ⊕ Fin 2) qV
  let cV : IdealPairTerm D (((α ⊕ Fin 6) ⊕ Fin 2) ⊕ Fin 2) := varPair (Sum.inr 0) (Sum.inr 1)
  let upcq := idealPairRelabel (Sum.inl : _ → (((α ⊕ Fin 6) ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2) upc
  let wpcq := idealPairRelabel (Sum.inl : _ → (((α ⊕ Fin 6) ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2) wpc
  let bpcq := idealPairRelabel (Sum.inl : _ → (((α ⊕ Fin 6) ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2) bpc
  let ppcq := idealPairRelabel (Sum.inl : _ → (((α ⊕ Fin 6) ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2) ppc
  let cpcq := idealPairRelabel (Sum.inl : _ → (((α ⊕ Fin 6) ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2) cV
  let qfV : IdealPairTerm D ((((α ⊕ Fin 6) ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2) :=
    varPair (Sum.inr 0) (Sum.inr 1)
  let part2 := ((idealPrimeFormula qV ⊓ idealLeFormula uq qV).imp
    ((sqFreeGoodFormula M₀ cV ⊓ eqCardFormula M₀ testF legF cV a₂pc ⊓
      ((idealPrimeFormula qfV).imp
        ((idealLeFormula cpcq qfV).iff
          (idealLeFormula wpcq qfV ⊓ edgeFormula testF legF upcq wpcq bpcq ppcq qfV))).iAlls
            (Fin 2)).iExs (Fin 2))).iAlls (Fin 2)
  (sqFreeGoodFormula M₀ uV ⊓ sqFreeGoodFormula M₀ wV ⊓ idealCoprimeFormula uV wV ⊓
    idealNonzeroFormula bV ⊓ eqCardFormula M₀ testF legF uV a₁w ⊓
    eqCardFormula M₀ testF legF wV a₃w ⊓ part1 ⊓ part2).iExs (Fin 6)

private lemma realize_mulCardFormula_iff {D α : Type*} [CommRing D] [IsDedekindDomain D]
    {M₀ : D} (hinf : {P : HeightOneSpectrum D | M₀ ∉ P.asIdeal}.Infinite)
    {IsTestPrime : HeightOneSpectrum D → Prop}
    {testF : Language.ring[[(Set.univ : Set D)]].Formula (Fin 2)}
    (htest : ∀ a b : D, ∀ P : HeightOneSpectrum D,
      Ideal.span {a, b} = P.asIdeal → (testF.Realize ![a, b] ↔ IsTestPrime P))
    {Rel : HeightOneSpectrum D → HeightOneSpectrum D → Prop}
    {legF : Language.ring[[(Set.univ : Set D)]].Formula (Fin 4)}
    (hleg : ∀ p₁ p₂ q₁ q₂ : D, ∀ P Q : HeightOneSpectrum D,
      Ideal.span {p₁, p₂} = P.asIdeal → Ideal.span {q₁, q₂} = Q.asIdeal →
      M₀ ∉ P.asIdeal → IsTestPrime Q → P ≠ Q → (legF.Realize ![p₁, p₂, q₁, q₂] ↔ Rel P Q))
    (huniv : ∀ (S T : Finset (HeightOneSpectrum D)),
      (∀ P ∈ S, M₀ ∉ P.asIdeal) → T ⊆ S →
      ∃ Q : HeightOneSpectrum D, IsTestPrime Q ∧ Q ∉ S ∧ ∀ P ∈ S, Rel P Q ↔ P ∉ T)
    {a₁ a₂ a₃ : IdealPairTerm D α} {v : α → D}
    {S₁ S₂ S₃ : Finset (HeightOneSpectrum D)}
    (hS₁ : ∀ X ∈ S₁, M₀ ∉ X.asIdeal) (hS₂ : ∀ Y ∈ S₂, M₀ ∉ Y.asIdeal)
    (hS₃ : ∀ Z ∈ S₃, M₀ ∉ Z.asIdeal)
    (ha₁ : idealPairSpan a₁ v = ∏ X ∈ S₁, X.asIdeal)
    (ha₂ : idealPairSpan a₂ v = ∏ Y ∈ S₂, Y.asIdeal)
    (ha₃ : idealPairSpan a₃ v = ∏ Z ∈ S₃, Z.asIdeal) :
    (mulCardFormula M₀ testF legF a₁ a₂ a₃).Realize v ↔ S₁.card * S₂.card = S₃.card := by
  classical
  rw [mulCardFormula, Formula.realize_iExs]
  constructor
  · rintro ⟨w, hw⟩
    simp only [Formula.realize_inf, realize_sqFreeGoodFormula_iff, realize_idealCoprimeFormula_iff,
      realize_idealNonzeroFormula_iff, Formula.realize_iAlls, Formula.realize_imp,
      Formula.realize_iExs, realize_idealPrimeFormula_iff, realize_idealLeFormula_iff,
      realize_idealEqFormula_iff, Formula.realize_iff] at hw
    rcases hw with ⟨⟨⟨⟨⟨⟨⟨⟨SU, hSU, hU⟩, ⟨SW, hSW, hW⟩⟩, hcop⟩, hB0⟩, heqU⟩, heqW⟩, hp1⟩, hp2⟩
    let B := Ideal.span {w 4, w 5}
    have hU_span : Ideal.span {w 0, w 1} = ∏ X ∈ SU, X.asIdeal := by
      simpa [idealPairSpan_varPair] using hU
    have hW_span : Ideal.span {w 2, w 3} = ∏ Y ∈ SW, Y.asIdeal := by
      simpa [idealPairSpan_varPair] using hW
    have ha1' : idealPairSpan (idealPairRelabel Sum.inl a₁) (Sum.elim v w) =
        ∏ X ∈ S₁, X.asIdeal := by simpa [idealPairSpan_relabel, Function.comp_def] using ha₁
    have ha3' : idealPairSpan (idealPairRelabel Sum.inl a₃) (Sum.elim v w) =
        ∏ Z ∈ S₃, Z.asIdeal := by simpa [idealPairSpan_relabel, Function.comp_def] using ha₃
    rw [hU, hW, isCoprime_prod_heightOneSpectrum_iff] at hcop
    have hUcard : SU.card = S₁.card :=
      (realize_eqCardFormula_iff hinf htest hleg huniv hSU hS₁ hU ha1').mp heqU
    have hWcard : SW.card = S₃.card :=
      (realize_eqCardFormula_iff hinf htest hleg huniv hSW hS₃ hW ha3').mp heqW
    let ERel (P Q : HeightOneSpectrum D) : Prop :=
      ∃ R : HeightOneSpectrum D, IsTestPrime R ∧ B ≤ R.asIdeal ∧ R ∉ SU ∧ R ∉ SW ∧
        ¬Rel P R ∧ ¬Rel Q R ∧ ∀ X, (X ∈ SU ∨ X ∈ SW) → ¬Rel X R → X = P ∨ X = Q
    have huniqP : ∀ Q ∈ SW, ∃! P, P ∈ SU ∧ ERel P Q := by
      intro Q hQSW
      obtain ⟨q₁, q₂, hq⟩ := exists_pair_eq_ideal Q.ne_bot
      obtain ⟨wp, ⟨⟨⟨⟨P, hP⟩, hPle⟩, hedge⟩, huniq⟩⟩ := hp1 ![q₁, q₂]
        ⟨⟨Q, by simpa [idealPairSpan_varPair] using hq.symm⟩, by
          simpa [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def, hW_span, hq,
            prod_heightOneSpectrum_le_iff] using hQSW⟩
      have hPSU : P ∈ SU := by
        simpa [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def, hU_span,
          ← (by simpa [idealPairSpan_varPair] using hP : P.asIdeal = Ideal.span {wp 0, wp 1}),
          prod_heightOneSpectrum_le_iff] using hPle
      have hER : ERel P Q := by
        have h1 := (realize_edgeFormula_iff htest hleg hSU hSW
          (a₁ := idealPairRelabel Sum.inl
            (idealPairRelabel Sum.inl (varPair (Sum.inr 0) (Sum.inr 1))))
          (a₂ := idealPairRelabel Sum.inl
            (idealPairRelabel Sum.inl (varPair (Sum.inr 2) (Sum.inr 3))))
          (b := idealPairRelabel Sum.inl
            (idealPairRelabel Sum.inl (varPair (Sum.inr 4) (Sum.inr 5))))
          (p := varPair (Sum.inr 0) (Sum.inr 1))
          (q := idealPairRelabel Sum.inl (varPair (Sum.inr 0) (Sum.inr 1)))
          (v := Sum.elim (Sum.elim (Sum.elim v w) ![q₁, q₂]) wp)
          (by simpa [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def] using hU_span)
          (by simpa [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def] using hW_span)
          hP.symm
          (by simpa [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def] using hq)
          hPSU hQSW).mp hedge
        simpa [ERel, B, idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def] using h1
      refine ⟨P, ⟨hPSU, hER⟩, fun P' ⟨hP'SU, hER'⟩ ↦ ?_⟩
      obtain ⟨p₁', p₂', hp'⟩ := exists_pair_eq_ideal P'.ne_bot
      have hedge' := (realize_edgeFormula_iff htest hleg hSU hSW
        (a₁ := idealPairRelabel Sum.inl (idealPairRelabel Sum.inl
          (idealPairRelabel Sum.inl (varPair (Sum.inr 0) (Sum.inr 1)))))
        (a₂ := idealPairRelabel Sum.inl (idealPairRelabel Sum.inl
          (idealPairRelabel Sum.inl (varPair (Sum.inr 2) (Sum.inr 3)))))
        (b := idealPairRelabel Sum.inl (idealPairRelabel Sum.inl
          (idealPairRelabel Sum.inl (varPair (Sum.inr 4) (Sum.inr 5)))))
        (p := varPair (Sum.inr 0) (Sum.inr 1))
        (q := idealPairRelabel Sum.inl
          (idealPairRelabel Sum.inl (varPair (Sum.inr 0) (Sum.inr 1))))
        (v := Sum.elim (Sum.elim (Sum.elim (Sum.elim v w) ![q₁, q₂]) wp) ![p₁', p₂'])
        (by simpa [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def] using hU_span)
        (by simpa [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def] using hW_span)
        (by simpa [idealPairSpan_varPair] using hp')
        (by simpa [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def] using hq)
        hP'SU hQSW).mpr
          (by simpa [ERel, B, idealPairSpan_relabel, idealPairSpan_varPair,
            Function.comp_def] using hER')
      have hu := huniq ![p₁', p₂'] ⟨⟨⟨P', by simpa [idealPairSpan_varPair] using hp'.symm⟩, by
        simpa [idealPairSpan_relabel, idealPairSpan_varPair, hp', Function.comp_def, hU_span,
          prod_heightOneSpectrum_le_iff] using hP'SU⟩, hedge'⟩
      have hEq : P'.asIdeal = P.asIdeal := by
        have hP' : P.asIdeal = Ideal.span {wp 0, wp 1} := by simpa [idealPairSpan_varPair] using hP
        simpa [idealPairSpan_relabel, idealPairSpan_varPair, hp', ← hP',
          Function.comp_def] using hu
      exact HeightOneSpectrum.ext hEq
    let fiberFn : HeightOneSpectrum D → HeightOneSpectrum D := fun Q ↦
      if h : Q ∈ SW then Classical.choose (huniqP Q h) else Q
    have hfiber_mem : ∀ Q ∈ SW, fiberFn Q ∈ SU := fun Q hQ ↦ by
      simp only [fiberFn, hQ, ↓reduceDIte]
      exact (Classical.choose_spec (huniqP Q hQ)).1.1
    have hfiber_eq : ∀ P ∈ SU, ∀ Q ∈ SW, fiberFn Q = P ↔ ERel P Q := by
      intro P hPSU Q hQSW
      simp only [fiberFn, hQSW, ↓reduceDIte]
      have hspec := Classical.choose_spec (huniqP Q hQSW)
      constructor
      · intro h; exact h ▸ hspec.1.2
      · intro h; exact (hspec.2 P ⟨hPSU, h⟩).symm
    have hfiber_card : ∀ P ∈ SU, (SW.filter (fun Q ↦ fiberFn Q = P)).card = S₂.card := by
      intro P hPSU
      obtain ⟨p₁, p₂, hp⟩ := exists_pair_eq_ideal P.ne_bot
      obtain ⟨wc, ⟨⟨⟨SC, hSC, hC⟩, heqC⟩, hallQ⟩⟩ := hp2 ![p₁, p₂]
        ⟨⟨P, by simpa [idealPairSpan_varPair] using hp.symm⟩, by
          simpa [idealPairSpan_relabel, idealPairSpan_varPair, hp, Function.comp_def, hU_span,
            prod_heightOneSpectrum_le_iff] using hPSU⟩
      have hSCcard : SC.card = S₂.card := (realize_eqCardFormula_iff hinf htest hleg huniv hSC hS₂
        hC (by simpa [idealPairSpan_relabel, Function.comp_def] using ha₂)).mp heqC
      have hC_span : Ideal.span {wc 0, wc 1} = ∏ X ∈ SC, X.asIdeal := by
        simpa [idealPairSpan_varPair] using hC
      have hSCeq : SW.filter (fun Q ↦ fiberFn Q = P) = SC := by
        ext Q
        simp only [Finset.mem_filter]
        obtain ⟨q₁, q₂, hq⟩ := exists_pair_eq_ideal Q.ne_bot
        have hiffQ := hallQ ![q₁, q₂] ⟨Q, by simpa [idealPairSpan_varPair] using hq.symm⟩
        simp only [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def, Sum.elim_inl,
          Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          hC_span, hW_span, hq, prod_heightOneSpectrum_le_iff] at hiffQ
        constructor
        · rintro ⟨hQSW, hfQP⟩
          have hER : ERel P Q := (hfiber_eq P hPSU Q hQSW).mp hfQP
          have hedge := (realize_edgeFormula_iff htest hleg hSU hSW
            (a₁ := idealPairRelabel Sum.inl (idealPairRelabel Sum.inl
              (idealPairRelabel Sum.inl (varPair (Sum.inr 0) (Sum.inr 1)))))
            (a₂ := idealPairRelabel Sum.inl (idealPairRelabel Sum.inl
              (idealPairRelabel Sum.inl (varPair (Sum.inr 2) (Sum.inr 3)))))
            (b := idealPairRelabel Sum.inl (idealPairRelabel Sum.inl
              (idealPairRelabel Sum.inl (varPair (Sum.inr 4) (Sum.inr 5)))))
            (p := idealPairRelabel Sum.inl
              (idealPairRelabel Sum.inl (varPair (Sum.inr 0) (Sum.inr 1))))
            (q := varPair (Sum.inr 0) (Sum.inr 1))
            (v := Sum.elim (Sum.elim (Sum.elim (Sum.elim v w) ![p₁, p₂]) wc) ![q₁, q₂])
            (by simpa [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def] using
              hU_span)
            (by simpa [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def] using
              hW_span)
            (by simpa [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def] using hp)
            (by simpa [idealPairSpan_varPair] using hq) hPSU hQSW).mpr
              (by simpa [ERel, B, idealPairSpan_relabel, idealPairSpan_varPair,
                Function.comp_def] using hER)
          exact hiffQ.mpr ⟨hQSW, hedge⟩
        · intro hQSC
          obtain ⟨hQSW, hedge⟩ := hiffQ.mp hQSC
          have hER : ERel P Q := by
            have h1 := (realize_edgeFormula_iff htest hleg hSU hSW
              (a₁ := idealPairRelabel Sum.inl (idealPairRelabel Sum.inl
                (idealPairRelabel Sum.inl (varPair (Sum.inr 0) (Sum.inr 1)))))
              (a₂ := idealPairRelabel Sum.inl (idealPairRelabel Sum.inl
                (idealPairRelabel Sum.inl (varPair (Sum.inr 2) (Sum.inr 3)))))
              (b := idealPairRelabel Sum.inl (idealPairRelabel Sum.inl
                (idealPairRelabel Sum.inl (varPair (Sum.inr 4) (Sum.inr 5)))))
              (p := idealPairRelabel Sum.inl
                (idealPairRelabel Sum.inl (varPair (Sum.inr 0) (Sum.inr 1))))
              (q := varPair (Sum.inr 0) (Sum.inr 1))
              (v := Sum.elim (Sum.elim (Sum.elim (Sum.elim v w) ![p₁, p₂]) wc) ![q₁, q₂])
              (by simpa [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def] using
                hU_span)
              (by simpa [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def] using
                hW_span)
              (by simpa [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def] using hp)
              (by simpa [idealPairSpan_varPair] using hq) hPSU hQSW).mp hedge
            simpa [ERel, B, idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def] using
              h1
          exact ⟨hQSW, (hfiber_eq P hPSU Q hQSW).mpr hER⟩
      rw [hSCeq, hSCcard]
    have hsum := Finset.card_eq_sum_card_fiberwise (f := fiberFn) (s := SW) (t := SU) hfiber_mem
    rw [Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul, hUcard, hWcard] at hsum
    exact hsum.symm
  · intro hmul
    obtain ⟨SU, _, hSU, hSUcard⟩ := exists_goodSqFree_disjoint_card hinf ∅ S₁.card
    obtain ⟨SW, hdisj, hSW, hSWcard⟩ := exists_goodSqFree_disjoint_card hinf SU S₃.card
    have hdisj' : Disjoint SU SW := hdisj.symm
    have hfc : Fintype.card (SU × S₂) = Fintype.card SW := by
      simp [hSUcard, hSWcard, hmul]
    let e : SU × S₂ ≃ SW := Fintype.equivOfCardEq hfc
    let E : Finset (HeightOneSpectrum D × HeightOneSpectrum D) :=
      Finset.univ.image (fun p : SU × S₂ ↦ (p.1.1, (e p).1))
    have hE : ∀ x ∈ E, x.1 ∈ SU ∧ x.2 ∈ SW := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
      exact ⟨p.1.2, (e p).2⟩
    obtain ⟨B, hB0, hBrel⟩ := exists_ideal_realizing_bipartite huniv hdisj' hSU hSW E hE
    obtain ⟨u₁, u₂, hu⟩ := exists_pair_eq_ideal (prod_heightOneSpectrum_ne_bot SU)
    obtain ⟨w₁, w₂, hw⟩ := exists_pair_eq_ideal (prod_heightOneSpectrum_ne_bot SW)
    obtain ⟨b₁, b₂, hb⟩ := exists_pair_eq_ideal hB0
    let w6 : Fin 6 → D := ![u₁, u₂, w₁, w₂, b₁, b₂]
    refine ⟨w6, ?_⟩
    simp only [Formula.realize_inf, realize_sqFreeGoodFormula_iff, realize_idealCoprimeFormula_iff,
      realize_idealNonzeroFormula_iff, Formula.realize_iAlls, Formula.realize_imp,
      Formula.realize_iExs, realize_idealPrimeFormula_iff, realize_idealLeFormula_iff,
      realize_idealEqFormula_iff, Formula.realize_iff]
    have hU : idealPairSpan (varPair (Sum.inr 0) (Sum.inr 1)) (Sum.elim v w6) =
        ∏ X ∈ SU, X.asIdeal := by simpa [idealPairSpan_varPair, w6] using hu
    have hW : idealPairSpan (varPair (Sum.inr 2) (Sum.inr 3)) (Sum.elim v w6) =
        ∏ Y ∈ SW, Y.asIdeal := by simpa [idealPairSpan_varPair, w6] using hw
    have hB : idealPairSpan (varPair (Sum.inr 4) (Sum.inr 5)) (Sum.elim v w6) = B := by
      simpa [idealPairSpan_varPair, w6] using hb
    have hU_span : Ideal.span {w6 0, w6 1} = ∏ X ∈ SU, X.asIdeal := by simpa [w6] using hu
    have hW_span : Ideal.span {w6 2, w6 3} = ∏ Y ∈ SW, Y.asIdeal := by simpa [w6] using hw
    refine ⟨⟨⟨⟨⟨⟨⟨⟨SU, hSU, hU⟩, ⟨SW, hSW, hW⟩⟩, ?_⟩, hB.symm ▸ hB0⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [hU, hW, isCoprime_prod_heightOneSpectrum_iff]; exact hdisj'
    · exact (realize_eqCardFormula_iff hinf htest hleg huniv hSU hS₁ hU
        (by simpa [idealPairSpan_relabel, Function.comp_def] using ha₁)).mpr hSUcard
    · exact (realize_eqCardFormula_iff hinf htest hleg huniv hSW hS₃ hW
        (by simpa [idealPairSpan_relabel, Function.comp_def] using ha₃)).mpr hSWcard
    · rintro wq ⟨⟨Q, hQ⟩, hQle⟩
      have hQ_span : Q.asIdeal = Ideal.span {wq 0, wq 1} := by
        simpa [idealPairSpan_varPair] using hQ
      have hQSW : Q ∈ SW := by
        simpa [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def, hW_span, ← hQ_span,
          prod_heightOneSpectrum_le_iff] using hQle
      let P := (e.symm ⟨Q, hQSW⟩).1.1
      have hPSU : P ∈ SU := (e.symm ⟨Q, hQSW⟩).1.2
      obtain ⟨p₁, p₂, hp⟩ := exists_pair_eq_ideal P.ne_bot
      have hPQinE : (P, Q) ∈ E := by
        refine Finset.mem_image.mpr ⟨e.symm ⟨Q, hQSW⟩, Finset.mem_univ _, ?_⟩
        simp [P]
      refine ⟨![p₁, p₂], ⟨⟨⟨⟨P, by simpa [idealPairSpan_varPair] using hp.symm⟩, ?_⟩, ?_⟩, ?_⟩⟩
      · simpa [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def, hU_span, hp,
          prod_heightOneSpectrum_le_iff] using hPSU
      · exact (realize_edgeFormula_iff htest hleg hSU hSW
          (a₁ := idealPairRelabel Sum.inl
            (idealPairRelabel Sum.inl (varPair (Sum.inr 0) (Sum.inr 1))))
          (a₂ := idealPairRelabel Sum.inl
            (idealPairRelabel Sum.inl (varPair (Sum.inr 2) (Sum.inr 3))))
          (b := idealPairRelabel Sum.inl
            (idealPairRelabel Sum.inl (varPair (Sum.inr 4) (Sum.inr 5))))
          (p := varPair (Sum.inr 0) (Sum.inr 1))
          (q := idealPairRelabel Sum.inl (varPair (Sum.inr 0) (Sum.inr 1)))
          (v := Sum.elim (Sum.elim (Sum.elim v w6) wq) ![p₁, p₂])
          (by simpa [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def] using hU_span)
          (by simpa [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def] using hW_span)
          (by simpa [idealPairSpan_varPair] using hp)
          (by simpa [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def] using
            hQ_span.symm) hPSU hQSW).mpr
            (by simpa [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def, w6,
              hb] using (hBrel P hPSU Q hQSW).mpr hPQinE)
      · rintro wp' ⟨⟨⟨P', hP'⟩, hP'le⟩, hedge'⟩
        have hP'_span : P'.asIdeal = Ideal.span {wp' 0, wp' 1} := by
          simpa [idealPairSpan_varPair] using hP'
        have hP'SU : P' ∈ SU := by
          simpa [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def, hU_span,
            ← hP'_span, prod_heightOneSpectrum_le_iff] using hP'le
        have hER' := (realize_edgeFormula_iff htest hleg hSU hSW
          (a₁ := idealPairRelabel Sum.inl (idealPairRelabel Sum.inl
            (idealPairRelabel Sum.inl (varPair (Sum.inr 0) (Sum.inr 1)))))
          (a₂ := idealPairRelabel Sum.inl (idealPairRelabel Sum.inl
            (idealPairRelabel Sum.inl (varPair (Sum.inr 2) (Sum.inr 3)))))
          (b := idealPairRelabel Sum.inl (idealPairRelabel Sum.inl
            (idealPairRelabel Sum.inl (varPair (Sum.inr 4) (Sum.inr 5)))))
          (p := varPair (Sum.inr 0) (Sum.inr 1))
          (q := idealPairRelabel Sum.inl
            (idealPairRelabel Sum.inl (varPair (Sum.inr 0) (Sum.inr 1))))
          (v := Sum.elim (Sum.elim (Sum.elim (Sum.elim v w6) wq) ![p₁, p₂]) wp')
          (by simpa [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def] using hU_span)
          (by simpa [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def] using hW_span)
          hP'.symm
          (by simpa [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def] using
            hQ_span.symm) hP'SU hQSW).mp hedge'
        have hP'QinE : (P', Q) ∈ E := (hBrel P' hP'SU Q hQSW).mp
          (by simpa [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def, w6, hb] using
            hER')
        rcases Finset.mem_image.mp hP'QinE with ⟨pr, _, hpr⟩
        have hpr2 : e pr = ⟨Q, hQSW⟩ := Subtype.ext (congrArg Prod.snd hpr)
        have hpr_eq : pr = e.symm ⟨Q, hQSW⟩ := e.eq_symm_apply.mpr hpr2
        have hP'eq : P' = P := (congrArg Prod.fst hpr).symm.trans (by rw [hpr_eq])
        simp [idealPairSpan_relabel, idealPairSpan_varPair, ← hP'_span, hp, Function.comp_def,
          hP'eq]
    · rintro wp ⟨⟨P, hP⟩, hPle⟩
      have hP_span : P.asIdeal = Ideal.span {wp 0, wp 1} := by
        simpa [idealPairSpan_varPair] using hP
      have hPSU : P ∈ SU := by
        simpa [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def, hU_span, ← hP_span,
          prod_heightOneSpectrum_le_iff] using hPle
      let SC : Finset (HeightOneSpectrum D) :=
        Finset.univ.image (fun y : S₂ ↦ (e (⟨P, hPSU⟩, y)).1)
      have hSCsub : SC ⊆ SW := by
        intro Q hQ
        rcases Finset.mem_image.mp hQ with ⟨y, _, rfl⟩
        exact (e (⟨P, hPSU⟩, y)).2
      have hSC : ∀ Z ∈ SC, M₀ ∉ Z.asIdeal := fun Z hZ ↦ hSW Z (hSCsub hZ)
      have hSCcard : SC.card = S₂.card := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro y₁ y₂ h
          have heq : e (⟨P, hPSU⟩, y₁) = e (⟨P, hPSU⟩, y₂) := Subtype.ext h
          exact congrArg Prod.snd (e.injective heq)
      obtain ⟨c₁, c₂, hc⟩ := exists_pair_eq_ideal (prod_heightOneSpectrum_ne_bot SC)
      have hC : idealPairSpan (varPair (Sum.inr 0) (Sum.inr 1))
          (Sum.elim (Sum.elim (Sum.elim v w6) wp) ![c₁, c₂]) = ∏ Z ∈ SC, Z.asIdeal := by
        simpa [idealPairSpan_varPair] using hc
      refine ⟨![c₁, c₂], ⟨⟨⟨SC, hSC, hC⟩, ?_⟩, ?_⟩⟩
      · exact (realize_eqCardFormula_iff hinf htest hleg huniv hSC hS₂ hC
          (by simpa [idealPairSpan_relabel, Function.comp_def] using ha₂)).mpr hSCcard
      · rintro wq ⟨Q, hQ⟩
        have hQ_span : Q.asIdeal = Ideal.span {wq 0, wq 1} := by
          simpa [idealPairSpan_varPair] using hQ
        simp only [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def, Sum.elim_inl,
          Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hc,
          hW_span, ← hQ_span, prod_heightOneSpectrum_le_iff]
        constructor
        · intro hQSC
          have hQSW := hSCsub hQSC
          refine ⟨hQSW, ?_⟩
          rcases Finset.mem_image.mp hQSC with ⟨y, _, hy⟩
          have hPQinE : (P, Q) ∈ E := by
            refine Finset.mem_image.mpr ⟨(⟨P, hPSU⟩, y), Finset.mem_univ _, ?_⟩
            simp [hy]
          exact (realize_edgeFormula_iff htest hleg hSU hSW
            (a₁ := idealPairRelabel Sum.inl (idealPairRelabel Sum.inl
              (idealPairRelabel Sum.inl (varPair (Sum.inr 0) (Sum.inr 1)))))
            (a₂ := idealPairRelabel Sum.inl (idealPairRelabel Sum.inl
              (idealPairRelabel Sum.inl (varPair (Sum.inr 2) (Sum.inr 3)))))
            (b := idealPairRelabel Sum.inl (idealPairRelabel Sum.inl
              (idealPairRelabel Sum.inl (varPair (Sum.inr 4) (Sum.inr 5)))))
            (p := idealPairRelabel Sum.inl
              (idealPairRelabel Sum.inl (varPair (Sum.inr 0) (Sum.inr 1))))
            (q := varPair (Sum.inr 0) (Sum.inr 1))
            (v := Sum.elim (Sum.elim (Sum.elim (Sum.elim v w6) wp) ![c₁, c₂]) wq)
            (by simpa [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def] using
              hU_span)
            (by simpa [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def] using
              hW_span)
            (by simpa [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def] using
              hP_span.symm)
            hQ.symm hPSU hQSW).mpr
              (by simpa [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def, w6,
                hb] using (hBrel P hPSU Q hQSW).mpr hPQinE)
        · rintro ⟨hQSW, hedge⟩
          have hER := (realize_edgeFormula_iff htest hleg hSU hSW
            (a₁ := idealPairRelabel Sum.inl (idealPairRelabel Sum.inl
              (idealPairRelabel Sum.inl (varPair (Sum.inr 0) (Sum.inr 1)))))
            (a₂ := idealPairRelabel Sum.inl (idealPairRelabel Sum.inl
              (idealPairRelabel Sum.inl (varPair (Sum.inr 2) (Sum.inr 3)))))
            (b := idealPairRelabel Sum.inl (idealPairRelabel Sum.inl
              (idealPairRelabel Sum.inl (varPair (Sum.inr 4) (Sum.inr 5)))))
            (p := idealPairRelabel Sum.inl
              (idealPairRelabel Sum.inl (varPair (Sum.inr 0) (Sum.inr 1))))
            (q := varPair (Sum.inr 0) (Sum.inr 1))
            (v := Sum.elim (Sum.elim (Sum.elim (Sum.elim v w6) wp) ![c₁, c₂]) wq)
            (by simpa [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def] using
              hU_span)
            (by simpa [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def] using
              hW_span)
            (by simpa [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def] using
              hP_span.symm)
            hQ.symm hPSU hQSW).mp hedge
          have hPQinE : (P, Q) ∈ E := (hBrel P hPSU Q hQSW).mp
            (by simpa [idealPairSpan_relabel, idealPairSpan_varPair, Function.comp_def, w6,
              hb] using hER)
          rcases Finset.mem_image.mp hPQinE with ⟨⟨p', y⟩, _, hpy⟩
          have hp' : p' = ⟨P, hPSU⟩ := Subtype.ext (congrArg Prod.fst hpy)
          refine Finset.mem_image.mpr ⟨y, Finset.mem_univ _, ?_⟩
          rw [← hp']
          exact congrArg Prod.snd hpy

private noncomputable def diffEqFormula {D α : Type*} (M₀ : D)
    (testF : Language.ring[[(Set.univ : Set D)]].Formula (Fin 2))
    (legF : Language.ring[[(Set.univ : Set D)]].Formula (Fin 4))
    (a b c d : IdealPairTerm D α) : Language.ring[[(Set.univ : Set D)]].Formula α :=
  let a' := idealPairRelabel (Sum.inl : α → α ⊕ Fin 2) a
  let b' := idealPairRelabel (Sum.inl : α → α ⊕ Fin 2) b
  let c' := idealPairRelabel (Sum.inl : α → α ⊕ Fin 2) c
  let d' := idealPairRelabel (Sum.inl : α → α ⊕ Fin 2) d
  let sV : IdealPairTerm D (α ⊕ Fin 2) := varPair (Sum.inr 0) (Sum.inr 1)
  (sqFreeGoodFormula M₀ sV ⊓ addCardFormula M₀ testF legF a' d' sV ⊓
    addCardFormula M₀ testF legF b' c' sV).iExs (Fin 2)

private lemma realize_diffEqFormula_iff {D α : Type*} [CommRing D] [IsDedekindDomain D]
    {M₀ : D} (hinf : {P : HeightOneSpectrum D | M₀ ∉ P.asIdeal}.Infinite)
    {IsTestPrime : HeightOneSpectrum D → Prop}
    {testF : Language.ring[[(Set.univ : Set D)]].Formula (Fin 2)}
    (htest : ∀ a b : D, ∀ P : HeightOneSpectrum D,
      Ideal.span {a, b} = P.asIdeal → (testF.Realize ![a, b] ↔ IsTestPrime P))
    {Rel : HeightOneSpectrum D → HeightOneSpectrum D → Prop}
    {legF : Language.ring[[(Set.univ : Set D)]].Formula (Fin 4)}
    (hleg : ∀ p₁ p₂ q₁ q₂ : D, ∀ P Q : HeightOneSpectrum D,
      Ideal.span {p₁, p₂} = P.asIdeal → Ideal.span {q₁, q₂} = Q.asIdeal →
      M₀ ∉ P.asIdeal → IsTestPrime Q → P ≠ Q → (legF.Realize ![p₁, p₂, q₁, q₂] ↔ Rel P Q))
    (huniv : ∀ (S T : Finset (HeightOneSpectrum D)),
      (∀ P ∈ S, M₀ ∉ P.asIdeal) → T ⊆ S →
      ∃ Q : HeightOneSpectrum D, IsTestPrime Q ∧ Q ∉ S ∧ ∀ P ∈ S, Rel P Q ↔ P ∉ T)
    {a b c d : IdealPairTerm D α} {v : α → D}
    {SA SB SC SD : Finset (HeightOneSpectrum D)}
    (hSA : ∀ X ∈ SA, M₀ ∉ X.asIdeal) (hSB : ∀ X ∈ SB, M₀ ∉ X.asIdeal)
    (hSC : ∀ X ∈ SC, M₀ ∉ X.asIdeal) (hSD : ∀ X ∈ SD, M₀ ∉ X.asIdeal)
    (ha : idealPairSpan a v = ∏ X ∈ SA, X.asIdeal)
    (hb : idealPairSpan b v = ∏ X ∈ SB, X.asIdeal)
    (hc : idealPairSpan c v = ∏ X ∈ SC, X.asIdeal)
    (hd : idealPairSpan d v = ∏ X ∈ SD, X.asIdeal) :
    (diffEqFormula M₀ testF legF a b c d).Realize v ↔
      (SA.card : ℤ) - (SB.card : ℤ) = (SC.card : ℤ) - (SD.card : ℤ) := by
  rw [diffEqFormula, Formula.realize_iExs]
  constructor
  · rintro ⟨ws, hws⟩
    simp only [Formula.realize_inf, realize_sqFreeGoodFormula_iff] at hws
    rcases hws with ⟨⟨⟨SS, hSS, hS⟩, h1⟩, h2⟩
    have e1 := (realize_addCardFormula_iff hinf htest hleg huniv hSA hSD hSS
      (by simpa [idealPairSpan_relabel, Function.comp_def] using ha)
      (by simpa [idealPairSpan_relabel, Function.comp_def] using hd) hS).mp h1
    have e2 := (realize_addCardFormula_iff hinf htest hleg huniv hSB hSC hSS
      (by simpa [idealPairSpan_relabel, Function.comp_def] using hb)
      (by simpa [idealPairSpan_relabel, Function.comp_def] using hc) hS).mp h2
    omega
  · intro heq
    obtain ⟨SS, _, hSS, hSScard⟩ := exists_goodSqFree_disjoint_card hinf ∅ (SA.card + SD.card)
    obtain ⟨s₁, s₂, hs⟩ := exists_pair_eq_ideal (prod_heightOneSpectrum_ne_bot SS)
    refine ⟨![s₁, s₂], ?_⟩
    simp only [Formula.realize_inf, realize_sqFreeGoodFormula_iff]
    have hS : idealPairSpan (varPair (Sum.inr 0) (Sum.inr 1)) (Sum.elim v ![s₁, s₂]) =
        ∏ X ∈ SS, X.asIdeal := by simpa [idealPairSpan_varPair] using hs
    refine ⟨⟨⟨SS, hSS, hS⟩, ?_⟩, ?_⟩
    · exact (realize_addCardFormula_iff hinf htest hleg huniv hSA hSD hSS
        (by simpa [idealPairSpan_relabel, Function.comp_def] using ha)
        (by simpa [idealPairSpan_relabel, Function.comp_def] using hd) hS).mpr hSScard.symm
    · exact (realize_addCardFormula_iff hinf htest hleg huniv hSB hSC hSS
        (by simpa [idealPairSpan_relabel, Function.comp_def] using hb)
        (by simpa [idealPairSpan_relabel, Function.comp_def] using hc) hS).mpr (by omega)

private noncomputable def primeCardDomFormula {D : Type*} (M₀ : D) :
    Language.ring[[(Set.univ : Set D)]].Formula (Fin 4) :=
  sqFreeGoodFormula M₀ (varPair 0 1) ⊓ sqFreeGoodFormula M₀ (varPair 2 3)

private noncomputable def primeCardFunFormula {D : Type*} (M₀ p₀₁ p₀₂ : D)
    (testF : Language.ring[[(Set.univ : Set D)]].Formula (Fin 2))
    (legF : Language.ring[[(Set.univ : Set D)]].Formula (Fin 4)) :
    ∀ {l : ℕ}, Language.ring.Functions l →
      Language.ring[[(Set.univ : Set D)]].Formula ((Fin l × Fin 4) ⊕ Fin 4)
  | _, .add =>
    let lift : ((Fin 2 × Fin 4) ⊕ Fin 4) → (((Fin 2 × Fin 4) ⊕ Fin 4) ⊕ Fin 4) := Sum.inl
    let a : IdealPairTerm D _ := varPair (lift (Sum.inl (0, 0))) (lift (Sum.inl (0, 1)))
    let b : IdealPairTerm D _ := varPair (lift (Sum.inl (0, 2))) (lift (Sum.inl (0, 3)))
    let c : IdealPairTerm D _ := varPair (lift (Sum.inl (1, 0))) (lift (Sum.inl (1, 1)))
    let d : IdealPairTerm D _ := varPair (lift (Sum.inl (1, 2))) (lift (Sum.inl (1, 3)))
    let r1 : IdealPairTerm D _ := varPair (lift (Sum.inr 0)) (lift (Sum.inr 1))
    let r2 : IdealPairTerm D _ := varPair (lift (Sum.inr 2)) (lift (Sum.inr 3))
    let s1 : IdealPairTerm D _ := varPair (Sum.inr 0) (Sum.inr 1)
    let s2 : IdealPairTerm D _ := varPair (Sum.inr 2) (Sum.inr 3)
    (sqFreeGoodFormula M₀ s1 ⊓ sqFreeGoodFormula M₀ s2 ⊓
      addCardFormula M₀ testF legF a c s1 ⊓ addCardFormula M₀ testF legF b d s2 ⊓
      diffEqFormula M₀ testF legF s1 s2 r1 r2).iExs (Fin 4)
  | _, .mul =>
    let lift : ((Fin 2 × Fin 4) ⊕ Fin 4) → (((Fin 2 × Fin 4) ⊕ Fin 4) ⊕ Fin 12) := Sum.inl
    let a : IdealPairTerm D _ := varPair (lift (Sum.inl (0, 0))) (lift (Sum.inl (0, 1)))
    let b : IdealPairTerm D _ := varPair (lift (Sum.inl (0, 2))) (lift (Sum.inl (0, 3)))
    let c : IdealPairTerm D _ := varPair (lift (Sum.inl (1, 0))) (lift (Sum.inl (1, 1)))
    let d : IdealPairTerm D _ := varPair (lift (Sum.inl (1, 2))) (lift (Sum.inl (1, 3)))
    let r1 : IdealPairTerm D _ := varPair (lift (Sum.inr 0)) (lift (Sum.inr 1))
    let r2 : IdealPairTerm D _ := varPair (lift (Sum.inr 2)) (lift (Sum.inr 3))
    let m1 : IdealPairTerm D _ := varPair (Sum.inr 0) (Sum.inr 1)
    let m2 : IdealPairTerm D _ := varPair (Sum.inr 2) (Sum.inr 3)
    let m3 : IdealPairTerm D _ := varPair (Sum.inr 4) (Sum.inr 5)
    let m4 : IdealPairTerm D _ := varPair (Sum.inr 6) (Sum.inr 7)
    let s1 : IdealPairTerm D _ := varPair (Sum.inr 8) (Sum.inr 9)
    let s2 : IdealPairTerm D _ := varPair (Sum.inr 10) (Sum.inr 11)
    (sqFreeGoodFormula M₀ m1 ⊓ sqFreeGoodFormula M₀ m2 ⊓
      sqFreeGoodFormula M₀ m3 ⊓ sqFreeGoodFormula M₀ m4 ⊓
      sqFreeGoodFormula M₀ s1 ⊓ sqFreeGoodFormula M₀ s2 ⊓
      mulCardFormula M₀ testF legF a c m1 ⊓ mulCardFormula M₀ testF legF b d m2 ⊓
      mulCardFormula M₀ testF legF a d m3 ⊓ mulCardFormula M₀ testF legF b c m4 ⊓
      addCardFormula M₀ testF legF m1 m2 s1 ⊓ addCardFormula M₀ testF legF m3 m4 s2 ⊓
      diffEqFormula M₀ testF legF s1 s2 r1 r2).iExs (Fin 12)
  | _, .neg =>
    diffEqFormula M₀ testF legF
      (varPair (Sum.inl (0, 2)) (Sum.inl (0, 3)))
      (varPair (Sum.inl (0, 0)) (Sum.inl (0, 1)))
      (varPair (Sum.inr 0) (Sum.inr 1))
      (varPair (Sum.inr 2) (Sum.inr 3))
  | _, .zero =>
    eqCardFormula M₀ testF legF
      (varPair (Sum.inr 0) (Sum.inr 1)) (varPair (Sum.inr 2) (Sum.inr 3))
  | _, .one =>
    addCardFormula M₀ testF legF
      (varPair (Sum.inr 2) (Sum.inr 3)) (rCon p₀₁, rCon p₀₂)
      (varPair (Sum.inr 0) (Sum.inr 1))

/-- **Prime-pair graph-cardinality interpretation of `ℤ`**: in any Dedekind domain `D` equipped
with a nonzero element `M₀` avoiding infinitely many height-one primes, a definable family
`IsTestPrime` of height-one primes, and a definable relation `Rel` between primes avoiding `M₀`
and test primes realizing every finite bipartition, the ring `ℤ` is interpretable with parameters
in `D`. -/
theorem interpretable_int_of_primePairFormula {D : Type*} [CommRing D] [IsDedekindDomain D]
    {M₀ : D} (hinf : {P : HeightOneSpectrum D | M₀ ∉ P.asIdeal}.Infinite)
    (IsTestPrime : HeightOneSpectrum D → Prop)
    (testF : Language.ring[[(Set.univ : Set D)]].Formula (Fin 2))
    (htest : ∀ a b : D, ∀ P : HeightOneSpectrum D,
      Ideal.span {a, b} = P.asIdeal → (testF.Realize ![a, b] ↔ IsTestPrime P))
    (Rel : HeightOneSpectrum D → HeightOneSpectrum D → Prop)
    (legF : Language.ring[[(Set.univ : Set D)]].Formula (Fin 4))
    (hleg : ∀ p₁ p₂ q₁ q₂ : D, ∀ P Q : HeightOneSpectrum D,
      Ideal.span {p₁, p₂} = P.asIdeal → Ideal.span {q₁, q₂} = Q.asIdeal →
      M₀ ∉ P.asIdeal → IsTestPrime Q → P ≠ Q → (legF.Realize ![p₁, p₂, q₁, q₂] ↔ Rel P Q))
    (huniv : ∀ (S T : Finset (HeightOneSpectrum D)),
      (∀ P ∈ S, M₀ ∉ P.asIdeal) → T ⊆ S →
      ∃ Q : HeightOneSpectrum D, IsTestPrime Q ∧ Q ∉ S ∧ ∀ P ∈ S, Rel P Q ↔ P ∉ T) :
    Interpretable Language.ring ℤ Language.ring D := by
  classical
  obtain ⟨P₀, hP₀⟩ := hinf.nonempty
  obtain ⟨p₀₁, p₀₂, hp₀⟩ := exists_pair_eq_ideal P₀.ne_bot
  have hP₀span : ∀ {α : Type} (v : α → D),
      idealPairSpan (rCon p₀₁, rCon p₀₂) v = ∏ X ∈ ({P₀} : Finset _), X.asIdeal := fun v ↦ by
    simpa [idealPairSpan_def] using hp₀
  have hP₀mem : ∀ X ∈ ({P₀} : Finset (HeightOneSpectrum D)), M₀ ∉ X.asIdeal := by
    intro X hX
    rw [Finset.mem_singleton.mp hX]
    exact hP₀
  have hdomReal : ∀ v : Fin 4 → D, (primeCardDomFormula M₀).Realize v ↔
      GoodSqFree M₀ (Ideal.span {v 0, v 1}) ∧ GoodSqFree M₀ (Ideal.span {v 2, v 3}) := by
    intro v
    simp only [primeCardDomFormula, Formula.realize_inf, realize_sqFreeGoodFormula_iff,
      idealPairSpan_varPair]
  let posSet : {v : Fin 4 → D // (primeCardDomFormula M₀).Realize v} →
      Finset (HeightOneSpectrum D) := fun x ↦ Classical.choose ((hdomReal x.1).mp x.2).1
  let negSet : {v : Fin 4 → D // (primeCardDomFormula M₀).Realize v} →
      Finset (HeightOneSpectrum D) := fun x ↦ Classical.choose ((hdomReal x.1).mp x.2).2
  have hpos_mem : ∀ x, ∀ P ∈ posSet x, M₀ ∉ P.asIdeal := fun x ↦
    (Classical.choose_spec ((hdomReal x.1).mp x.2).1).1
  have hpos_eq : ∀ x, Ideal.span {x.1 0, x.1 1} = ∏ P ∈ posSet x, P.asIdeal := fun x ↦
    (Classical.choose_spec ((hdomReal x.1).mp x.2).1).2
  have hneg_mem : ∀ x, ∀ P ∈ negSet x, M₀ ∉ P.asIdeal := fun x ↦
    (Classical.choose_spec ((hdomReal x.1).mp x.2).2).1
  have hneg_eq : ∀ x, Ideal.span {x.1 2, x.1 3} = ∏ P ∈ negSet x, P.asIdeal := fun x ↦
    (Classical.choose_spec ((hdomReal x.1).mp x.2).2).2
  let coord : {v : Fin 4 → D // (primeCardDomFormula M₀).Realize v} → ℤ := fun x ↦
    ((posSet x).card : ℤ) - ((negSet x).card : ℤ)
  refine ⟨Set.univ, ⟨?_⟩⟩
  refine Interpretation.ofAtomic 4 (primeCardDomFormula M₀)
    (diffEqFormula M₀ testF legF
      (varPair (Sum.inl 0) (Sum.inl 1)) (varPair (Sum.inl 2) (Sum.inl 3))
      (varPair (Sum.inr 0) (Sum.inr 1)) (varPair (Sum.inr 2) (Sum.inr 3)))
    coord (fun n ↦ ?_) (fun x y ↦ ?_)
    (primeCardFunFormula M₀ p₀₁ p₀₂ testF legF)
    (fun f x y ↦ ?_) (fun r ↦ Empty.elim r) (fun r ↦ Empty.elim r)
  · obtain ⟨SA, _, hSA, hSAc⟩ := exists_goodSqFree_disjoint_card hinf ∅ n.toNat
    obtain ⟨SB, _, hSB, hSBc⟩ := exists_goodSqFree_disjoint_card hinf ∅ (-n).toNat
    obtain ⟨a₁, a₂, ha⟩ := exists_pair_eq_ideal (prod_heightOneSpectrum_ne_bot SA)
    obtain ⟨b₁, b₂, hb⟩ := exists_pair_eq_ideal (prod_heightOneSpectrum_ne_bot SB)
    have hmem : (primeCardDomFormula M₀).Realize ![a₁, a₂, b₁, b₂] :=
      (hdomReal ![a₁, a₂, b₁, b₂]).mpr ⟨⟨SA, hSA, ha⟩, ⟨SB, hSB, hb⟩⟩
    let pt : {v : Fin 4 → D // (primeCardDomFormula M₀).Realize v} := ⟨![a₁, a₂, b₁, b₂], hmem⟩
    refine ⟨pt, ?_⟩
    have h1 : posSet pt = SA := prod_heightOneSpectrum_inj ((hpos_eq pt).symm.trans ha)
    have h2 : negSet pt = SB := prod_heightOneSpectrum_inj ((hneg_eq pt).symm.trans hb)
    dsimp only [coord]
    rw [h1, h2, hSAc, hSBc]
    omega
  · rw [realize_diffEqFormula_iff hinf htest hleg huniv
      (hpos_mem x) (hneg_mem x) (hpos_mem y) (hneg_mem y)
      (by simpa [idealPairSpan_varPair] using hpos_eq x)
      (by simpa [idealPairSpan_varPair] using hneg_eq x)
      (by simpa [idealPairSpan_varPair] using hpos_eq y)
      (by simpa [idealPairSpan_varPair] using hneg_eq y)]
  · cases f with
    | add =>
      simp only [primeCardFunFormula, CompatibleRing.funMap_add, Formula.realize_iExs]
      constructor
      · rintro ⟨w, hw⟩
        simp only [Formula.realize_inf, realize_sqFreeGoodFormula_iff] at hw
        rcases hw with ⟨⟨⟨⟨⟨S1, hS1, hs1⟩, ⟨S2, hS2, hs2⟩⟩, ha1⟩, ha2⟩, hdiff⟩
        rw [realize_addCardFormula_iff hinf htest hleg huniv (hpos_mem (x 0)) (hpos_mem (x 1)) hS1
          (by simpa [idealPairSpan_varPair] using hpos_eq (x 0))
          (by simpa [idealPairSpan_varPair] using hpos_eq (x 1)) hs1] at ha1
        rw [realize_addCardFormula_iff hinf htest hleg huniv (hneg_mem (x 0)) (hneg_mem (x 1)) hS2
          (by simpa [idealPairSpan_varPair] using hneg_eq (x 0))
          (by simpa [idealPairSpan_varPair] using hneg_eq (x 1)) hs2] at ha2
        rw [realize_diffEqFormula_iff hinf htest hleg huniv hS1 hS2 (hpos_mem y) (hneg_mem y)
          hs1 hs2
          (by simpa [idealPairSpan_varPair] using hpos_eq y)
          (by simpa [idealPairSpan_varPair] using hneg_eq y)] at hdiff
        dsimp only [coord]
        omega
      · intro hadd
        obtain ⟨S1, _, hS1, hS1c⟩ := exists_goodSqFree_disjoint_card hinf ∅
          ((posSet (x 0)).card + (posSet (x 1)).card)
        obtain ⟨S2, _, hS2, hS2c⟩ := exists_goodSqFree_disjoint_card hinf ∅
          ((negSet (x 0)).card + (negSet (x 1)).card)
        obtain ⟨u₁, u₂, hu⟩ := exists_pair_eq_ideal (prod_heightOneSpectrum_ne_bot S1)
        obtain ⟨v₁, v₂, hv⟩ := exists_pair_eq_ideal (prod_heightOneSpectrum_ne_bot S2)
        refine ⟨![u₁, u₂, v₁, v₂], ?_⟩
        simp only [Formula.realize_inf, realize_sqFreeGoodFormula_iff]
        have hs1 : idealPairSpan (varPair (Sum.inr 0) (Sum.inr 1))
            (Sum.elim (Sum.elim (fun p : Fin 2 × Fin 4 ↦ (x p.1).1 p.2) y.1)
              ![u₁, u₂, v₁, v₂]) = ∏ P ∈ S1, P.asIdeal := by simpa [idealPairSpan_varPair] using hu
        have hs2 : idealPairSpan (varPair (Sum.inr 2) (Sum.inr 3))
            (Sum.elim (Sum.elim (fun p : Fin 2 × Fin 4 ↦ (x p.1).1 p.2) y.1)
              ![u₁, u₂, v₁, v₂]) = ∏ P ∈ S2, P.asIdeal := by simpa [idealPairSpan_varPair] using hv
        refine ⟨⟨⟨⟨⟨S1, hS1, hs1⟩, ⟨S2, hS2, hs2⟩⟩, ?_⟩, ?_⟩, ?_⟩
        · rw [realize_addCardFormula_iff hinf htest hleg huniv (hpos_mem (x 0)) (hpos_mem (x 1))
            hS1 (by simpa [idealPairSpan_varPair] using hpos_eq (x 0))
            (by simpa [idealPairSpan_varPair] using hpos_eq (x 1)) hs1]
          exact hS1c.symm
        · rw [realize_addCardFormula_iff hinf htest hleg huniv (hneg_mem (x 0)) (hneg_mem (x 1))
            hS2 (by simpa [idealPairSpan_varPair] using hneg_eq (x 0))
            (by simpa [idealPairSpan_varPair] using hneg_eq (x 1)) hs2]
          exact hS2c.symm
        · rw [realize_diffEqFormula_iff hinf htest hleg huniv hS1 hS2 (hpos_mem y) (hneg_mem y)
            hs1 hs2 (by simpa [idealPairSpan_varPair] using hpos_eq y)
            (by simpa [idealPairSpan_varPair] using hneg_eq y)]
          dsimp only [coord] at hadd
          omega
    | mul =>
      simp only [primeCardFunFormula, CompatibleRing.funMap_mul, Formula.realize_iExs]
      constructor
      · rintro ⟨w, hw⟩
        simp only [Formula.realize_inf, realize_sqFreeGoodFormula_iff] at hw
        rcases hw with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨M1, hM1, hm1⟩, ⟨M2, hM2, hm2⟩⟩, ⟨M3, hM3, hm3⟩⟩,
          ⟨M4, hM4, hm4⟩⟩, ⟨S1, hS1, hs1⟩⟩, ⟨S2, hS2, hs2⟩⟩, e1⟩, e2⟩, e3⟩, e4⟩, ea1⟩, ea2⟩, hd⟩
        rw [realize_mulCardFormula_iff hinf htest hleg huniv (hpos_mem (x 0)) (hpos_mem (x 1)) hM1
          (by simpa [idealPairSpan_varPair] using hpos_eq (x 0))
          (by simpa [idealPairSpan_varPair] using hpos_eq (x 1)) hm1] at e1
        rw [realize_mulCardFormula_iff hinf htest hleg huniv (hneg_mem (x 0)) (hneg_mem (x 1)) hM2
          (by simpa [idealPairSpan_varPair] using hneg_eq (x 0))
          (by simpa [idealPairSpan_varPair] using hneg_eq (x 1)) hm2] at e2
        rw [realize_mulCardFormula_iff hinf htest hleg huniv (hpos_mem (x 0)) (hneg_mem (x 1)) hM3
          (by simpa [idealPairSpan_varPair] using hpos_eq (x 0))
          (by simpa [idealPairSpan_varPair] using hneg_eq (x 1)) hm3] at e3
        rw [realize_mulCardFormula_iff hinf htest hleg huniv (hneg_mem (x 0)) (hpos_mem (x 1)) hM4
          (by simpa [idealPairSpan_varPair] using hneg_eq (x 0))
          (by simpa [idealPairSpan_varPair] using hpos_eq (x 1)) hm4] at e4
        rw [realize_addCardFormula_iff hinf htest hleg huniv hM1 hM2 hS1 hm1 hm2 hs1] at ea1
        rw [realize_addCardFormula_iff hinf htest hleg huniv hM3 hM4 hS2 hm3 hm4 hs2] at ea2
        rw [realize_diffEqFormula_iff hinf htest hleg huniv hS1 hS2 (hpos_mem y) (hneg_mem y)
          hs1 hs2 (by simpa [idealPairSpan_varPair] using hpos_eq y)
          (by simpa [idealPairSpan_varPair] using hneg_eq y)] at hd
        dsimp only [coord]
        have hS1z : (S1.card : ℤ) = (posSet (x 0)).card * (posSet (x 1)).card +
            (negSet (x 0)).card * (negSet (x 1)).card := by
          exact_mod_cast (by omega : S1.card = _)
        have hS2z : (S2.card : ℤ) = (posSet (x 0)).card * (negSet (x 1)).card +
            (negSet (x 0)).card * (posSet (x 1)).card := by
          exact_mod_cast (by omega : S2.card = _)
        linarith
      · intro hmul
        let n1 := (posSet (x 0)).card * (posSet (x 1)).card
        let n2 := (negSet (x 0)).card * (negSet (x 1)).card
        let n3 := (posSet (x 0)).card * (negSet (x 1)).card
        let n4 := (negSet (x 0)).card * (posSet (x 1)).card
        obtain ⟨M1, _, hM1, hM1c⟩ := exists_goodSqFree_disjoint_card hinf ∅ n1
        obtain ⟨M2, _, hM2, hM2c⟩ := exists_goodSqFree_disjoint_card hinf ∅ n2
        obtain ⟨M3, _, hM3, hM3c⟩ := exists_goodSqFree_disjoint_card hinf ∅ n3
        obtain ⟨M4, _, hM4, hM4c⟩ := exists_goodSqFree_disjoint_card hinf ∅ n4
        obtain ⟨S1, _, hS1, hS1c⟩ := exists_goodSqFree_disjoint_card hinf ∅ (n1 + n2)
        obtain ⟨S2, _, hS2, hS2c⟩ := exists_goodSqFree_disjoint_card hinf ∅ (n3 + n4)
        obtain ⟨a1, b1, h1⟩ := exists_pair_eq_ideal (prod_heightOneSpectrum_ne_bot M1)
        obtain ⟨a2, b2, h2⟩ := exists_pair_eq_ideal (prod_heightOneSpectrum_ne_bot M2)
        obtain ⟨a3, b3, h3⟩ := exists_pair_eq_ideal (prod_heightOneSpectrum_ne_bot M3)
        obtain ⟨a4, b4, h4⟩ := exists_pair_eq_ideal (prod_heightOneSpectrum_ne_bot M4)
        obtain ⟨c1, d1, h5⟩ := exists_pair_eq_ideal (prod_heightOneSpectrum_ne_bot S1)
        obtain ⟨c2, d2, h6⟩ := exists_pair_eq_ideal (prod_heightOneSpectrum_ne_bot S2)
        let w : Fin 12 → D := ![a1, b1, a2, b2, a3, b3, a4, b4, c1, d1, c2, d2]
        refine ⟨w, ?_⟩
        simp only [Formula.realize_inf, realize_sqFreeGoodFormula_iff]
        let v12 := Sum.elim (Sum.elim (fun p : Fin 2 × Fin 4 ↦ (x p.1).1 p.2) y.1) w
        have hm1 : idealPairSpan (varPair (Sum.inr 0) (Sum.inr 1)) v12 =
            ∏ P ∈ M1, P.asIdeal := by simpa [idealPairSpan_varPair, v12, w] using h1
        have hm2 : idealPairSpan (varPair (Sum.inr 2) (Sum.inr 3)) v12 =
            ∏ P ∈ M2, P.asIdeal := by simpa [idealPairSpan_varPair, v12, w] using h2
        have hm3 : idealPairSpan (varPair (Sum.inr 4) (Sum.inr 5)) v12 =
            ∏ P ∈ M3, P.asIdeal := by simpa [idealPairSpan_varPair, v12, w] using h3
        have hm4 : idealPairSpan (varPair (Sum.inr 6) (Sum.inr 7)) v12 =
            ∏ P ∈ M4, P.asIdeal := by simpa [idealPairSpan_varPair, v12, w] using h4
        have hs1 : idealPairSpan (varPair (Sum.inr 8) (Sum.inr 9)) v12 =
            ∏ P ∈ S1, P.asIdeal := by simpa [idealPairSpan_varPair, v12, w] using h5
        have hs2 : idealPairSpan (varPair (Sum.inr 10) (Sum.inr 11)) v12 =
            ∏ P ∈ S2, P.asIdeal := by simpa [idealPairSpan_varPair, v12, w] using h6
        refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨M1, hM1, hm1⟩, ⟨M2, hM2, hm2⟩⟩, ⟨M3, hM3, hm3⟩⟩,
          ⟨M4, hM4, hm4⟩⟩, ⟨S1, hS1, hs1⟩⟩, ⟨S2, hS2, hs2⟩⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · rw [realize_mulCardFormula_iff hinf htest hleg huniv (hpos_mem (x 0)) (hpos_mem (x 1))
            hM1 (by simpa [idealPairSpan_varPair, v12] using hpos_eq (x 0))
            (by simpa [idealPairSpan_varPair, v12] using hpos_eq (x 1)) hm1]
          exact hM1c.symm
        · rw [realize_mulCardFormula_iff hinf htest hleg huniv (hneg_mem (x 0)) (hneg_mem (x 1))
            hM2 (by simpa [idealPairSpan_varPair, v12] using hneg_eq (x 0))
            (by simpa [idealPairSpan_varPair, v12] using hneg_eq (x 1)) hm2]
          exact hM2c.symm
        · rw [realize_mulCardFormula_iff hinf htest hleg huniv (hpos_mem (x 0)) (hneg_mem (x 1))
            hM3 (by simpa [idealPairSpan_varPair, v12] using hpos_eq (x 0))
            (by simpa [idealPairSpan_varPair, v12] using hneg_eq (x 1)) hm3]
          exact hM3c.symm
        · rw [realize_mulCardFormula_iff hinf htest hleg huniv (hneg_mem (x 0)) (hpos_mem (x 1))
            hM4 (by simpa [idealPairSpan_varPair, v12] using hneg_eq (x 0))
            (by simpa [idealPairSpan_varPair, v12] using hpos_eq (x 1)) hm4]
          exact hM4c.symm
        · rw [realize_addCardFormula_iff hinf htest hleg huniv hM1 hM2 hS1 hm1 hm2 hs1]
          omega
        · rw [realize_addCardFormula_iff hinf htest hleg huniv hM3 hM4 hS2 hm3 hm4 hs2]
          omega
        · rw [realize_diffEqFormula_iff hinf htest hleg huniv hS1 hS2 (hpos_mem y) (hneg_mem y)
            hs1 hs2 (by simpa [idealPairSpan_varPair, v12] using hpos_eq y)
            (by simpa [idealPairSpan_varPair, v12] using hneg_eq y)]
          dsimp only [coord] at hmul
          have hS1z : (S1.card : ℤ) = (posSet (x 0)).card * (posSet (x 1)).card +
              (negSet (x 0)).card * (negSet (x 1)).card := by
            exact_mod_cast (show S1.card = n1 + n2 from hS1c)
          have hS2z : (S2.card : ℤ) = (posSet (x 0)).card * (negSet (x 1)).card +
              (negSet (x 0)).card * (posSet (x 1)).card := by
            exact_mod_cast (show S2.card = n3 + n4 from hS2c)
          linarith
    | neg =>
      simp only [primeCardFunFormula, CompatibleRing.funMap_neg]
      rw [realize_diffEqFormula_iff hinf htest hleg huniv
        (hneg_mem (x 0)) (hpos_mem (x 0)) (hpos_mem y) (hneg_mem y)
        (by simpa [idealPairSpan_varPair] using hneg_eq (x 0))
        (by simpa [idealPairSpan_varPair] using hpos_eq (x 0))
        (by simpa [idealPairSpan_varPair] using hpos_eq y)
        (by simpa [idealPairSpan_varPair] using hneg_eq y)]
      dsimp only [coord]
      omega
    | zero =>
      simp only [primeCardFunFormula, CompatibleRing.funMap_zero]
      rw [realize_eqCardFormula_iff hinf htest hleg huniv
        (hpos_mem y) (hneg_mem y)
        (by simpa [idealPairSpan_varPair] using hpos_eq y)
        (by simpa [idealPairSpan_varPair] using hneg_eq y)]
      dsimp only [coord]
      omega
    | one =>
      simp only [primeCardFunFormula, CompatibleRing.funMap_one]
      rw [realize_addCardFormula_iff hinf htest hleg huniv
        (hneg_mem y) hP₀mem (hpos_mem y)
        (by simpa [idealPairSpan_varPair] using hneg_eq y) (hP₀span _)
        (by simpa [idealPairSpan_varPair] using hpos_eq y)]
      dsimp only [coord]
      simp only [Finset.card_singleton]
      omega

end PrimeCardInterpretation

end FirstOrder.Ring
