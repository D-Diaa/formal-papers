module

public import PaperLib.Computability.Automata.AntimirovChart
public import PaperLib.Logic.Bisimulation.OneChart

/-!
# Bisimulation Characterization, Milner's Laws, and Product Charts for Regular Expressions

This module develops the process-semantics bisimulation theory for `RegularExpression A` and
product constructions for $1$-free charts (`PaperLib.Bisimulation.OneChart`), proved under standard
Lean axioms:

- **Direct bisimulation characterization (`PaperLib.RegularExpression.ExprBisim`)**:
  characterizes `PaperLib.RegularExpression.ProcSemEq` directly via syntactic bisimulations
  (`PaperLib.RegularExpression.procSemEq_iff_exists_exprBisim`,
  `PaperLib.RegularExpression.exprBisim_procSemEq`) without passing through reachable vertex
  subtypes.
- **Congruence (`PaperLib.RegularExpression.ProcSemEq.add`,
  `PaperLib.RegularExpression.ProcSemEq.mul`, `PaperLib.RegularExpression.ProcSemEq.star`)**:
  proves that `ProcSemEq` is a congruence for sum, concatenation, and Kleene star.
- **Milner's $11$ algebraic laws and guarded fixed-point rules**:
  establishes soundness of all $11$ equational laws (`procSemEq_add_assoc`, `procSemEq_add_zero`,
  `procSemEq_add_comm`, `procSemEq_add_idem`, `procSemEq_mul_assoc`, `procSemEq_add_mul`,
  `procSemEq_one_mul`, `procSemEq_mul_one`, `procSemEq_zero_mul`, `procSemEq_star_unfold`,
  `procSemEq_star_one_add`), together with single-equation star solving (`procSemEq_rspStar`),
  single-equation unique solution (`procSemEq_usp1`), and finite guarded linear system unique
  solution (`procSemEq_usp`).
- **Product and factor charts (`PaperLib.Bisimulation.OneChart.prodChart`)**:
  constructs the synchronized product chart of two $1$-bisimilar $1$-free charts, proves
  $1$-freeness (`isOneFree_prodChart`), functional $1$-bisimilarity of both projections
  (`prodChart_fst_funOneBisimilar`, `prodChart_snd_funOneBisimilar`), termination agreement
  (`prodChart_terminates_iff_snd`), and factor-chart lemmas for $1$-bisimulations
  (`factorChart_funOneBisimilar_of_isOneBisimulation`).

## Main definitions

- `PaperLib.RegularExpression.ExprBisim`: direct syntactic process-semantics bisimulation on
  `RegularExpression A`.
- `PaperLib.Bisimulation.OneChart.prodChart`: synchronized product chart of two $1$-bisimilar
  $1$-free charts.

## Main results

- `PaperLib.RegularExpression.exprBisim_def`, `PaperLib.RegularExpression.exprBisim_iff`,
  `PaperLib.RegularExpression.procSemEq_iff_exists_exprBisim`,
  `PaperLib.RegularExpression.exprBisim_procSemEq`: direct bisimulation characterization of
  `ProcSemEq`.
- `PaperLib.RegularExpression.ProcSemEq.add`, `PaperLib.RegularExpression.ProcSemEq.mul`,
  `PaperLib.RegularExpression.ProcSemEq.star`: congruence of `ProcSemEq` for alternation,
  concatenation, and Kleene star.
- `PaperLib.RegularExpression.procSemEq_add_assoc`,
  `PaperLib.RegularExpression.procSemEq_add_zero`,
  `PaperLib.RegularExpression.procSemEq_add_comm`,
  `PaperLib.RegularExpression.procSemEq_add_idem`,
  `PaperLib.RegularExpression.procSemEq_mul_assoc`,
  `PaperLib.RegularExpression.procSemEq_add_mul`,
  `PaperLib.RegularExpression.procSemEq_one_mul`,
  `PaperLib.RegularExpression.procSemEq_mul_one`,
  `PaperLib.RegularExpression.procSemEq_zero_mul`,
  `PaperLib.RegularExpression.procSemEq_star_unfold`,
  `PaperLib.RegularExpression.procSemEq_star_one_add`: soundness of Milner's $11$ equational laws.
- `PaperLib.RegularExpression.exprTerminates_sumExpr_iff`,
  `PaperLib.RegularExpression.exprStep_sumExpr_iff`,
  `PaperLib.RegularExpression.procSemEq_rspStar`, `PaperLib.RegularExpression.procSemEq_usp1`,
  `PaperLib.RegularExpression.procSemEq_usp`: sum-expression step characterizations and guarded
  fixed-point rules (`RSP*`, `USP₁`, `USP`).
- `PaperLib.Bisimulation.OneChart.isOneFree_prodChart`,
  `PaperLib.Bisimulation.OneChart.prodChart_terminates_iff_snd`,
  `PaperLib.Bisimulation.OneChart.prodChart_fst_funOneBisimilar`,
  `PaperLib.Bisimulation.OneChart.prodChart_snd_funOneBisimilar`,
  `PaperLib.Bisimulation.OneChart.factorChart_funOneBisimilar_of_isOneBisimulation`: $1$-freeness,
  functional $1$-bisimilarity, and factor-chart properties.

## References

* R. Milner, *A complete inference system for a class of regular behaviours* (1984),
  Journal of Computer and System Sciences, doi:10.1016/0022-0000(84)90023-0.
* C. Grabmayer and W. Fokkink, *A Complete Proof System for 1-Free Regular Expressions Modulo
  Bisimilarity* (2020), Proceedings of the 35th Annual ACM/IEEE Symposium on Logic in Computer
  Science (LICS 2020), arXiv:2004.12740, doi:10.48550/arxiv.2004.12740.
* V. Antimirov, *Partial derivatives of regular expressions and finite automaton constructions*
  (1996), Theoretical Computer Science, doi:10.1016/0304-3975(95)00182-4.
-/

public section

namespace PaperLib

universe u v w

namespace RegularExpression

section BisimulationCharacterization

variable {A : Type u}

/-- A direct process-semantics bisimulation on `RegularExpression A`: a binary relation `R`
preserving immediate termination and matching one-step labeled partial derivatives in both
directions. -/
@[expose]
def ExprBisim (R : _root_.RegularExpression A → _root_.RegularExpression A → Prop) : Prop :=
  ∀ e₁ e₂, R e₁ e₂ →
    (ExprTerminates e₁ ↔ ExprTerminates e₂) ∧
    (∀ a e₁', ExprStep e₁ a e₁' → ∃ e₂', ExprStep e₂ a e₂' ∧ R e₁' e₂') ∧
    (∀ a e₂', ExprStep e₂ a e₂' → ∃ e₁', ExprStep e₁ a e₁' ∧ R e₁' e₂')

/-- Definitional expansion of `PaperLib.RegularExpression.ExprBisim`. -/
theorem exprBisim_def (R : _root_.RegularExpression A → _root_.RegularExpression A → Prop) :
    ExprBisim R =
      ∀ e₁ e₂, R e₁ e₂ →
        (ExprTerminates e₁ ↔ ExprTerminates e₂) ∧
        (∀ a e₁', ExprStep e₁ a e₁' → ∃ e₂', ExprStep e₂ a e₂' ∧ R e₁' e₂') ∧
        (∀ a e₂', ExprStep e₂ a e₂' → ∃ e₁', ExprStep e₁ a e₁' ∧ R e₁' e₂') := rfl

/-- Unfolding characterization of `PaperLib.RegularExpression.ExprBisim`. -/
@[grind =]
theorem exprBisim_iff {R : _root_.RegularExpression A → _root_.RegularExpression A → Prop} :
    ExprBisim R ↔
      ∀ e₁ e₂, R e₁ e₂ →
        (ExprTerminates e₁ ↔ ExprTerminates e₂) ∧
        (∀ a e₁', ExprStep e₁ a e₁' → ∃ e₂', ExprStep e₂ a e₂' ∧ R e₁' e₂') ∧
        (∀ a e₂', ExprStep e₂ a e₂' → ∃ e₁', ExprStep e₁ a e₁' ∧ R e₁' e₂') := Iff.rfl

/-- Two regular expressions are process-semantically equal (`ProcSemEq e₁ e₂`) if and only if they
are related by some direct bisimulation `R` (`ExprBisim R`). -/
theorem procSemEq_iff_exists_exprBisim {e₁ e₂ : _root_.RegularExpression A} :
    ProcSemEq e₁ e₂ ↔ ∃ R, ExprBisim R ∧ R e₁ e₂ := by
  have hfree₁ := chartOf_isOneFree e₁
  have hfree₂ := chartOf_isOneFree e₂
  rw [procSemEq_iff, Bisimulation.OneChart.oneBisimilar_iff]
  constructor
  · rintro ⟨S, hS⟩
    rw [Bisimulation.OneChart.IsOneBisimulation.of_isOneFree hfree₁ hfree₂] at hS
    let R : _root_.RegularExpression A → _root_.RegularExpression A → Prop :=
      fun x y ↦ ∃ (hx : Relation.ReflTransGen (fun u v ↦ ∃ a, ExprStep u a v) e₁ x)
        (hy : Relation.ReflTransGen (fun u v ↦ ∃ a, ExprStep u a v) e₂ y),
        S ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨R, fun x y ⟨hx, hy, huv⟩ ↦ ?_, ⟨.refl, .refl, hS.1⟩⟩
    obtain ⟨hf, hb, ht⟩ := hS.2 ⟨x, hx⟩ ⟨y, hy⟩ huv
    refine ⟨ht, fun a x' hx' ↦ ?_, fun a y' hy' ↦ ?_⟩
    · let hx'rt : Relation.ReflTransGen (fun u v ↦ ∃ b, ExprStep u b v) e₁ x' :=
        Relation.ReflTransGen.tail hx ⟨a, hx'⟩
      obtain ⟨v', ⟨b, hbEq, hy'⟩, huv'⟩ := hf ⟨x', hx'rt⟩ a ⟨a, rfl, hx'⟩
      cases hbEq
      exact ⟨v'.1, hy', ⟨hx'rt, v'.2, huv'⟩⟩
    · let hy'rt : Relation.ReflTransGen (fun u v ↦ ∃ b, ExprStep u b v) e₂ y' :=
        Relation.ReflTransGen.tail hy ⟨a, hy'⟩
      obtain ⟨u', ⟨b, hbEq, hx'⟩, huv'⟩ := hb ⟨y', hy'rt⟩ a ⟨a, rfl, hy'⟩
      cases hbEq
      exact ⟨u'.1, hx', ⟨u'.2, hy'rt, huv'⟩⟩
  · rintro ⟨R, hR, he⟩
    refine ⟨fun u v ↦ R u.1 v.1, ?_⟩
    rw [Bisimulation.OneChart.IsOneBisimulation.of_isOneFree hfree₁ hfree₂]
    refine ⟨he, fun u v huv ↦ ?_⟩
    obtain ⟨ht, hf, hb⟩ := hR u.1 v.1 huv
    refine ⟨fun u' a ⟨b, hbEq, hx'⟩ ↦ ?_, fun v' a ⟨b, hbEq, hy'⟩ ↦ ?_, ht⟩
    · cases hbEq
      obtain ⟨y', hy', hr'⟩ := hf a u'.1 hx'
      exact ⟨⟨y', Relation.ReflTransGen.tail v.2 ⟨a, hy'⟩⟩, ⟨a, rfl, hy'⟩, hr'⟩
    · cases hbEq
      obtain ⟨x', hx', hr'⟩ := hb a v'.1 hy'
      exact ⟨⟨x', Relation.ReflTransGen.tail u.2 ⟨a, hx'⟩⟩, ⟨a, rfl, hx'⟩, hr'⟩

/-- `ProcSemEq` is itself a direct process-semantics bisimulation. -/
theorem exprBisim_procSemEq : ExprBisim (ProcSemEq (A := A)) := by
  intro e₁ e₂ he
  obtain ⟨R, hR, hr⟩ := procSemEq_iff_exists_exprBisim.mp he
  obtain ⟨ht, hf, hb⟩ := hR e₁ e₂ hr
  refine ⟨ht, fun a e₁' hx ↦ ?_, fun a e₂' hy ↦ ?_⟩
  · obtain ⟨e₂', hy, hr'⟩ := hf a e₁' hx
    exact ⟨e₂', hy, procSemEq_iff_exists_exprBisim.mpr ⟨R, hR, hr'⟩⟩
  · obtain ⟨e₁', hx, hr'⟩ := hb a e₂' hy
    exact ⟨e₁', hx, procSemEq_iff_exists_exprBisim.mpr ⟨R, hR, hr'⟩⟩

/-- Process-semantically equal regular expressions have equivalent immediate termination. -/
theorem ProcSemEq.exprTerminates_iff {e₁ e₂ : _root_.RegularExpression A} (h : ProcSemEq e₁ e₂) :
    ExprTerminates e₁ ↔ ExprTerminates e₂ :=
  (exprBisim_procSemEq e₁ e₂ h).1

/-- Forward partial-derivative simulation along `ProcSemEq`. -/
theorem ProcSemEq.exprStep_left {e₁ e₂ : _root_.RegularExpression A} (h : ProcSemEq e₁ e₂)
    {a : A} {e₁' : _root_.RegularExpression A} (hs : ExprStep e₁ a e₁') :
    ∃ e₂', ExprStep e₂ a e₂' ∧ ProcSemEq e₁' e₂' :=
  (exprBisim_procSemEq e₁ e₂ h).2.1 a e₁' hs

/-- Backward partial-derivative simulation along `ProcSemEq`. -/
theorem ProcSemEq.exprStep_right {e₁ e₂ : _root_.RegularExpression A} (h : ProcSemEq e₁ e₂)
    {a : A} {e₂' : _root_.RegularExpression A} (hs : ExprStep e₂ a e₂') :
    ∃ e₁', ExprStep e₁ a e₁' ∧ ProcSemEq e₁' e₂' :=
  (exprBisim_procSemEq e₁ e₂ h).2.2 a e₂' hs

end BisimulationCharacterization

section Congruence

variable {A : Type u}

/-- `ProcSemEq` is a congruence with respect to alternation (`+`). -/
theorem ProcSemEq.add {e₁ e₂ f₁ f₂ : _root_.RegularExpression A}
    (h₁ : ProcSemEq e₁ e₂) (h₂ : ProcSemEq f₁ f₂) : ProcSemEq (e₁ + f₁) (e₂ + f₂) := by
  refine procSemEq_iff_exists_exprBisim.mpr
    ⟨fun x y ↦ (x = e₁ + f₁ ∧ y = e₂ + f₂) ∨ ProcSemEq x y, ?_, Or.inl ⟨rfl, rfl⟩⟩
  rintro x y (⟨rfl, rfl⟩ | hxy)
  · refine ⟨by simp [h₁.exprTerminates_iff, h₂.exprTerminates_iff],
      fun a x' hx ↦ ?_, fun a y' hy ↦ ?_⟩
    · rcases (exprStep_add_iff e₁ f₁ a x').mp hx with hx₁ | hx₂
      · obtain ⟨y', hy', h'⟩ := h₁.exprStep_left hx₁
        exact ⟨y', ExprStep.plus_left hy', Or.inr h'⟩
      · obtain ⟨y', hy', h'⟩ := h₂.exprStep_left hx₂
        exact ⟨y', ExprStep.plus_right hy', Or.inr h'⟩
    · rcases (exprStep_add_iff e₂ f₂ a y').mp hy with hy₁ | hy₂
      · obtain ⟨x', hx', h'⟩ := h₁.exprStep_right hy₁
        exact ⟨x', ExprStep.plus_left hx', Or.inr h'⟩
      · obtain ⟨x', hx', h'⟩ := h₂.exprStep_right hy₂
        exact ⟨x', ExprStep.plus_right hx', Or.inr h'⟩
  · exact ⟨hxy.exprTerminates_iff,
      fun a x' hx ↦ let ⟨y', hy', h'⟩ := hxy.exprStep_left hx; ⟨y', hy', Or.inr h'⟩,
      fun a y' hy ↦ let ⟨x', hx', h'⟩ := hxy.exprStep_right hy; ⟨x', hx', Or.inr h'⟩⟩

private lemma procSemEq_mul_step_aux {f₁ f₂ : _root_.RegularExpression A} (hf : ProcSemEq f₁ f₂)
    {x y a₁ a₂ : _root_.RegularExpression A} (ha : ProcSemEq a₁ a₂)
    (hx : ProcSemEq x (a₁ * f₁)) (hy : ProcSemEq y (a₂ * f₂))
    {a : A} {x' : _root_.RegularExpression A} (hxstep : ExprStep x a x') :
    ∃ y', ExprStep y a y' ∧
      (ProcSemEq x' y' ∨
        ∃ b₁ b₂, ProcSemEq b₁ b₂ ∧ ProcSemEq x' (b₁ * f₁) ∧ ProcSemEq y' (b₂ * f₂)) := by
  obtain ⟨z, hz, hxz⟩ := hx.exprStep_left hxstep
  rcases (exprStep_mul_iff a₁ f₁ a z).mp hz with ⟨a₁', rfl, ha₁⟩ | ⟨hta₁, hf₁⟩
  · obtain ⟨a₂', ha₂, ha'⟩ := ha.exprStep_left ha₁
    obtain ⟨y', hy', hyz⟩ := hy.exprStep_right (ExprStep.comp_left ha₂)
    exact ⟨y', hy', Or.inr ⟨a₁', a₂', ha', hxz, hyz⟩⟩
  · obtain ⟨z₂, hz₂, hfz⟩ := hf.exprStep_left hf₁
    obtain ⟨y', hy', hyz⟩ :=
      hy.exprStep_right (ExprStep.comp_right (ha.exprTerminates_iff.mp hta₁) hz₂)
    exact ⟨y', hy', Or.inl (hxz.trans (hfz.trans hyz.symm))⟩

/-- `ProcSemEq` is a congruence with respect to sequential composition (`*`). -/
theorem ProcSemEq.mul {e₁ e₂ f₁ f₂ : _root_.RegularExpression A}
    (h₁ : ProcSemEq e₁ e₂) (h₂ : ProcSemEq f₁ f₂) : ProcSemEq (e₁ * f₁) (e₂ * f₂) := by
  let R : _root_.RegularExpression A → _root_.RegularExpression A → Prop :=
    fun x y ↦ ProcSemEq x y ∨
      ∃ a₁ a₂, ProcSemEq a₁ a₂ ∧ ProcSemEq x (a₁ * f₁) ∧ ProcSemEq y (a₂ * f₂)
  refine procSemEq_iff_exists_exprBisim.mpr
    ⟨R, ?_, Or.inr ⟨e₁, e₂, h₁, ProcSemEq.refl _, ProcSemEq.refl _⟩⟩
  rintro x y (hxy | ⟨a₁, a₂, ha, hx, hy⟩)
  · exact ⟨hxy.exprTerminates_iff,
      fun a x' hx ↦ let ⟨y', hy', h'⟩ := hxy.exprStep_left hx; ⟨y', hy', Or.inl h'⟩,
      fun a y' hy ↦ let ⟨x', hx', h'⟩ := hxy.exprStep_right hy; ⟨x', hx', Or.inl h'⟩⟩
  · refine ⟨?_, fun a x' hxstep ↦ procSemEq_mul_step_aux h₂ ha hx hy hxstep,
      fun a y' hystep ↦ ?_⟩
    · have ht₁ : ExprTerminates x ↔ ExprTerminates a₁ ∧ ExprTerminates f₁ :=
        hx.exprTerminates_iff.trans (exprTerminates_mul_iff a₁ f₁)
      have ht₂ : ExprTerminates y ↔ ExprTerminates a₂ ∧ ExprTerminates f₂ :=
        hy.exprTerminates_iff.trans (exprTerminates_mul_iff a₂ f₂)
      rw [ht₁, ht₂, ha.exprTerminates_iff, h₂.exprTerminates_iff]
    · obtain ⟨x', hx', hr⟩ := procSemEq_mul_step_aux h₂.symm ha.symm hy hx hystep
      rcases hr with h' | ⟨b₂, b₁, hb, hyEq, hxEq⟩
      · exact ⟨x', hx', Or.inl h'.symm⟩
      · exact ⟨x', hx', Or.inr ⟨b₁, b₂, hb.symm, hxEq, hyEq⟩⟩

private lemma procSemEq_star_step_aux {e₁ e₂ : _root_.RegularExpression A} (he : ProcSemEq e₁ e₂)
    {x y a₁ a₂ : _root_.RegularExpression A} (ha : ProcSemEq a₁ a₂)
    (hx : ProcSemEq x (a₁ * .star e₁)) (hy : ProcSemEq y (a₂ * .star e₂))
    {a : A} {x' : _root_.RegularExpression A} (hxstep : ExprStep x a x') :
    ∃ y', ExprStep y a y' ∧
      (ProcSemEq x' y' ∨
        ∃ b₁ b₂, ProcSemEq b₁ b₂ ∧ ProcSemEq x' (b₁ * .star e₁) ∧
          ProcSemEq y' (b₂ * .star e₂)) := by
  obtain ⟨z, hz, hxz⟩ := hx.exprStep_left hxstep
  rcases (exprStep_mul_iff a₁ (.star e₁) a z).mp hz with ⟨a₁', rfl, ha₁⟩ | ⟨hta₁, hs₁⟩
  · obtain ⟨a₂', ha₂, ha'⟩ := ha.exprStep_left ha₁
    obtain ⟨y', hy', hyz⟩ := hy.exprStep_right (ExprStep.comp_left ha₂)
    exact ⟨y', hy', Or.inr ⟨a₁', a₂', ha', hxz, hyz⟩⟩
  · obtain ⟨f₁, rfl, hf₁⟩ := (exprStep_star_iff e₁ a z).mp hs₁
    obtain ⟨f₂, hf₂, hf'⟩ := he.exprStep_left hf₁
    obtain ⟨y', hy', hyz⟩ :=
      hy.exprStep_right (ExprStep.comp_right (ha.exprTerminates_iff.mp hta₁) (ExprStep.star hf₂))
    exact ⟨y', hy', Or.inr ⟨f₁, f₂, hf', hxz, hyz⟩⟩

/-- `ProcSemEq` is a congruence with respect to Kleene star (`.star`). -/
theorem ProcSemEq.star {e₁ e₂ : _root_.RegularExpression A} (h : ProcSemEq e₁ e₂) :
    ProcSemEq (.star e₁) (.star e₂) := by
  let R : _root_.RegularExpression A → _root_.RegularExpression A → Prop :=
    fun x y ↦ (x = .star e₁ ∧ y = .star e₂) ∨ ProcSemEq x y ∨
      ∃ a₁ a₂, ProcSemEq a₁ a₂ ∧ ProcSemEq x (a₁ * .star e₁) ∧ ProcSemEq y (a₂ * .star e₂)
  refine procSemEq_iff_exists_exprBisim.mpr ⟨R, ?_, Or.inl ⟨rfl, rfl⟩⟩
  rintro x y (⟨rfl, rfl⟩ | hxy | ⟨a₁, a₂, ha, hx, hy⟩)
  · refine ⟨by simp, fun a x' hx ↦ ?_, fun a y' hy ↦ ?_⟩
    · obtain ⟨f₁, rfl, hf₁⟩ := (exprStep_star_iff e₁ a x').mp hx
      obtain ⟨f₂, hf₂, hf'⟩ := h.exprStep_left hf₁
      exact ⟨f₂ * .star e₂, ExprStep.star hf₂,
        Or.inr (Or.inr ⟨f₁, f₂, hf', ProcSemEq.refl _, ProcSemEq.refl _⟩)⟩
    · obtain ⟨f₂, rfl, hf₂⟩ := (exprStep_star_iff e₂ a y').mp hy
      obtain ⟨f₁, hf₁, hf'⟩ := h.exprStep_right hf₂
      exact ⟨f₁ * .star e₁, ExprStep.star hf₁,
        Or.inr (Or.inr ⟨f₁, f₂, hf', ProcSemEq.refl _, ProcSemEq.refl _⟩)⟩
  · exact ⟨hxy.exprTerminates_iff,
      fun a x' hx ↦ let ⟨y', hy', h'⟩ := hxy.exprStep_left hx; ⟨y', hy', Or.inr (Or.inl h')⟩,
      fun a y' hy ↦ let ⟨x', hx', h'⟩ := hxy.exprStep_right hy; ⟨x', hx', Or.inr (Or.inl h')⟩⟩
  · refine ⟨?_, ?_, ?_⟩
    · have ht₁ : ExprTerminates x ↔ ExprTerminates a₁ := by
        simpa [exprTerminates_mul_iff, exprTerminates_star] using hx.exprTerminates_iff
      have ht₂ : ExprTerminates y ↔ ExprTerminates a₂ := by
        simpa [exprTerminates_mul_iff, exprTerminates_star] using hy.exprTerminates_iff
      rw [ht₁, ht₂, ha.exprTerminates_iff]
    · intro a x' hxstep
      obtain ⟨y', hy', hr⟩ := procSemEq_star_step_aux h ha hx hy hxstep
      exact ⟨y', hy', Or.inr hr⟩
    · intro a y' hystep
      obtain ⟨x', hx', hr⟩ := procSemEq_star_step_aux h.symm ha.symm hy hx hystep
      rcases hr with h' | ⟨b₂, b₁, hb, hyEq, hxEq⟩
      · exact ⟨x', hx', Or.inr (Or.inl h'.symm)⟩
      · exact ⟨x', hx', Or.inr (Or.inr ⟨b₁, b₂, hb.symm, hxEq, hyEq⟩)⟩

end Congruence

section AlgebraicLawsAndFixedPoints

variable {A : Type u}

private lemma procSemEq_of_same_behavior {e₁ e₂ : _root_.RegularExpression A}
    (ht : ExprTerminates e₁ ↔ ExprTerminates e₂)
    (hs : ∀ a z, ExprStep e₁ a z ↔ ExprStep e₂ a z) : ProcSemEq e₁ e₂ := by
  refine procSemEq_iff_exists_exprBisim.mpr
    ⟨fun x y ↦ (x = e₁ ∧ y = e₂) ∨ x = y, ?_, Or.inl ⟨rfl, rfl⟩⟩
  rintro x y (⟨rfl, rfl⟩ | rfl)
  · exact ⟨ht, fun a z h ↦ ⟨z, (hs a z).mp h, Or.inr rfl⟩,
      fun a z h ↦ ⟨z, (hs a z).mpr h, Or.inr rfl⟩⟩
  · exact ⟨Iff.rfl, fun a z h ↦ ⟨z, h, Or.inr rfl⟩, fun a z h ↦ ⟨z, h, Or.inr rfl⟩⟩

/-- Associativity of `+` under process semantics. -/
theorem procSemEq_add_assoc (e₁ e₂ e₃ : _root_.RegularExpression A) :
    ProcSemEq ((e₁ + e₂) + e₃) (e₁ + (e₂ + e₃)) := by
  refine procSemEq_of_same_behavior ?_ ?_ <;> simp [or_assoc]

/-- Right identity `e + 0 = e` under process semantics. -/
theorem procSemEq_add_zero (e : _root_.RegularExpression A) : ProcSemEq (e + 0) e := by
  refine procSemEq_of_same_behavior ?_ ?_ <;> simp

/-- Commutativity of `+` under process semantics. -/
theorem procSemEq_add_comm (e₁ e₂ : _root_.RegularExpression A) :
    ProcSemEq (e₁ + e₂) (e₂ + e₁) := by
  refine procSemEq_of_same_behavior ?_ ?_ <;> simp [or_comm]

/-- Idempotence of `+` under process semantics. -/
theorem procSemEq_add_idem (e : _root_.RegularExpression A) : ProcSemEq (e + e) e := by
  refine procSemEq_of_same_behavior ?_ ?_ <;> simp

/-- Associativity of `*` under process semantics. -/
theorem procSemEq_mul_assoc (e₁ e₂ e₃ : _root_.RegularExpression A) :
    ProcSemEq ((e₁ * e₂) * e₃) (e₁ * (e₂ * e₃)) := by
  refine procSemEq_iff_exists_exprBisim.mpr
    ⟨fun x y ↦ (∃ u, x = (u * e₂) * e₃ ∧ y = u * (e₂ * e₃)) ∨ x = y,
      ?_, Or.inl ⟨e₁, rfl, rfl⟩⟩
  rintro x y (⟨u, rfl, rfl⟩ | rfl)
  · refine ⟨by simp [and_assoc], fun a x' hx ↦ ?_, fun a y' hy ↦ ?_⟩
    · rcases (exprStep_mul_iff (u * e₂) e₃ a x').mp hx with ⟨z, rfl, hz⟩ | ⟨ht, hte₃⟩
      · rcases (exprStep_mul_iff u e₂ a z).mp hz with ⟨u', rfl, hu'⟩ | ⟨htu, he₂'⟩
        · exact ⟨u' * (e₂ * e₃), ExprStep.comp_left hu', Or.inl ⟨u', rfl, rfl⟩⟩
        · exact ⟨z * e₃, ExprStep.comp_right htu (ExprStep.comp_left he₂'), Or.inr rfl⟩
      · rw [exprTerminates_mul_iff] at ht
        exact ⟨x', ExprStep.comp_right ht.1 (ExprStep.comp_right ht.2 hte₃), Or.inr rfl⟩
    · rcases (exprStep_mul_iff u (e₂ * e₃) a y').mp hy with ⟨u', rfl, hu'⟩ | ⟨htu, hy'⟩
      · exact ⟨(u' * e₂) * e₃, ExprStep.comp_left (ExprStep.comp_left hu'), Or.inl ⟨u', rfl, rfl⟩⟩
      · rcases (exprStep_mul_iff e₂ e₃ a y').mp hy' with ⟨e₂', rfl, he₂'⟩ | ⟨hte₂, he₃'⟩
        · exact ⟨e₂' * e₃, ExprStep.comp_left (ExprStep.comp_right htu he₂'), Or.inr rfl⟩
        · exact ⟨y', ExprStep.comp_right (ExprTerminates.comp htu hte₂) he₃', Or.inr rfl⟩
  · exact ⟨Iff.rfl, fun a z h ↦ ⟨z, h, Or.inr rfl⟩, fun a z h ↦ ⟨z, h, Or.inr rfl⟩⟩

/-- Right distributivity `(e₁ + e₂) * e₃ = e₁ * e₃ + e₂ * e₃` under process semantics. -/
theorem procSemEq_add_mul (e₁ e₂ e₃ : _root_.RegularExpression A) :
    ProcSemEq ((e₁ + e₂) * e₃) (e₁ * e₃ + e₂ * e₃) := by
  refine procSemEq_of_same_behavior (by simp [or_and_right]) fun a z ↦ ?_
  simp only [exprStep_add_iff, exprStep_mul_iff, exprTerminates_add_iff]
  constructor
  · rintro (⟨f, rfl, h1 | h2⟩ | ⟨ht1 | ht2, h3⟩)
    · exact Or.inl (Or.inl ⟨f, rfl, h1⟩)
    · exact Or.inr (Or.inl ⟨f, rfl, h2⟩)
    · exact Or.inl (Or.inr ⟨ht1, h3⟩)
    · exact Or.inr (Or.inr ⟨ht2, h3⟩)
  · rintro ((⟨f, rfl, h1⟩ | ⟨ht1, h3⟩) | (⟨f, rfl, h2⟩ | ⟨ht2, h3⟩))
    · exact Or.inl ⟨f, rfl, Or.inl h1⟩
    · exact Or.inr ⟨Or.inl ht1, h3⟩
    · exact Or.inl ⟨f, rfl, Or.inr h2⟩
    · exact Or.inr ⟨Or.inr ht2, h3⟩

/-- Left identity `1 * e = e` under process semantics. -/
theorem procSemEq_one_mul (e : _root_.RegularExpression A) : ProcSemEq (1 * e) e := by
  refine procSemEq_of_same_behavior (by simp) (fun a z ↦ by simp [exprStep_mul_iff])

/-- Right identity `e * 1 = e` under process semantics. -/
theorem procSemEq_mul_one (e : _root_.RegularExpression A) : ProcSemEq (e * 1) e := by
  refine procSemEq_iff_exists_exprBisim.mpr
    ⟨fun x y ↦ (∃ u, x = u * 1 ∧ y = u) ∨ x = y, ?_, Or.inl ⟨e, rfl, rfl⟩⟩
  rintro x y (⟨u, rfl, rfl⟩ | rfl)
  · refine ⟨by simp, fun a x' hx ↦ ?_, fun a y' hy ↦ ?_⟩
    · rcases (exprStep_mul_iff y 1 a x').mp hx with ⟨u', rfl, hu'⟩ | ⟨_, h1⟩
      · exact ⟨u', hu', Or.inl ⟨u', rfl, rfl⟩⟩
      · simp at h1
    · exact ⟨y' * 1, ExprStep.comp_left hy, Or.inl ⟨y', rfl, rfl⟩⟩
  · exact ⟨Iff.rfl, fun a z h ↦ ⟨z, h, Or.inr rfl⟩, fun a z h ↦ ⟨z, h, Or.inr rfl⟩⟩

/-- Left annihilation `0 * e = 0` under process semantics. -/
theorem procSemEq_zero_mul (e : _root_.RegularExpression A) : ProcSemEq (0 * e) 0 := by
  refine procSemEq_of_same_behavior (by simp) (fun a z ↦ by simp [exprStep_mul_iff])

/-- Star unfolding law `.star e = 1 + e * .star e` under process semantics. -/
theorem procSemEq_star_unfold (e : _root_.RegularExpression A) :
    ProcSemEq (.star e) (1 + e * .star e) := by
  refine procSemEq_of_same_behavior (by simp) fun a z ↦ ?_
  simp only [exprStep_star_iff, exprStep_add_iff, not_exprStep_one, false_or, exprStep_mul_iff]
  exact ⟨Or.inl, fun h ↦ h.elim id And.right⟩

/-- Star sum-with-one law `.star e = .star (1 + e)` under process semantics. -/
theorem procSemEq_star_one_add (e : _root_.RegularExpression A) :
    ProcSemEq (.star e) (.star (1 + e)) := by
  refine procSemEq_iff_exists_exprBisim.mpr
    ⟨fun x y ↦ (x = .star e ∧ y = .star (1 + e)) ∨ (∃ f, x = f * .star e ∧ y = f * .star (1 + e)),
      ?_, Or.inl ⟨rfl, rfl⟩⟩
  rintro x y (⟨rfl, rfl⟩ | ⟨f, rfl, rfl⟩)
  · refine ⟨by simp, fun a x' hx ↦ ?_, fun a y' hy ↦ ?_⟩
    · obtain ⟨f, rfl, hf⟩ := (exprStep_star_iff e a x').mp hx
      exact ⟨f * .star (1 + e), ExprStep.star (ExprStep.plus_right hf), Or.inr ⟨f, rfl, rfl⟩⟩
    · obtain ⟨f, rfl, hf⟩ := (exprStep_star_iff (1 + e) a y').mp hy
      rcases (exprStep_add_iff 1 e a f).mp hf with h1 | he
      · simp at h1
      · exact ⟨f * .star e, ExprStep.star he, Or.inr ⟨f, rfl, rfl⟩⟩
  · refine ⟨by simp, fun a x' hx ↦ ?_, fun a y' hy ↦ ?_⟩
    · rcases (exprStep_mul_iff f (.star e) a x').mp hx with ⟨f', rfl, hf'⟩ | ⟨htf, hs⟩
      · exact ⟨f' * .star (1 + e), ExprStep.comp_left hf', Or.inr ⟨f', rfl, rfl⟩⟩
      · obtain ⟨g, rfl, hg⟩ := (exprStep_star_iff e a x').mp hs
        exact ⟨g * .star (1 + e),
          ExprStep.comp_right htf (ExprStep.star (ExprStep.plus_right hg)), Or.inr ⟨g, rfl, rfl⟩⟩
    · rcases (exprStep_mul_iff f (.star (1 + e)) a y').mp hy with ⟨f', rfl, hf'⟩ | ⟨htf, hs⟩
      · exact ⟨f' * .star e, ExprStep.comp_left hf', Or.inr ⟨f', rfl, rfl⟩⟩
      · obtain ⟨g, rfl, hg⟩ := (exprStep_star_iff (1 + e) a y').mp hs
        rcases (exprStep_add_iff 1 e a g).mp hg with h1 | he
        · simp at h1
        · exact ⟨g * .star e, ExprStep.comp_right htf (ExprStep.star he), Or.inr ⟨g, rfl, rfl⟩⟩

private lemma procSemEq_rspStar_forth {e b c : _root_.RegularExpression A}
    (hnb : ¬ ExprTerminates b) (heq : ProcSemEq e (b * e + c))
    {x y f : _root_.RegularExpression A} (hx : ProcSemEq x (f * e))
    (hy : ProcSemEq y (f * (.star b * c)))
    {a : A} {x' : _root_.RegularExpression A} (hxstep : ExprStep x a x') :
    ∃ y', ExprStep y a y' ∧
      (ProcSemEq x' y' ∨ ∃ g, ProcSemEq x' (g * e) ∧ ProcSemEq y' (g * (.star b * c))) := by
  obtain ⟨z, hz, hxz⟩ := hx.exprStep_left hxstep
  rcases (exprStep_mul_iff f e a z).mp hz with ⟨f', rfl, hf'⟩ | ⟨htf, hze⟩
  · obtain ⟨y', hy', hyz⟩ := hy.exprStep_right (ExprStep.comp_left hf')
    exact ⟨y', hy', Or.inr ⟨f', hxz, hyz⟩⟩
  · obtain ⟨w, hw, hzw⟩ := heq.exprStep_left hze
    rcases (exprStep_add_iff (b * e) c a w).mp hw with hbe | hc
    · rcases (exprStep_mul_iff b e a w).mp hbe with ⟨b', rfl, hb'⟩ | ⟨htb, _⟩
      · obtain ⟨y', hy', hyz⟩ := hy.exprStep_right
          (ExprStep.comp_right htf (ExprStep.comp_left (ExprStep.star hb')))
        exact ⟨y', hy', Or.inr ⟨b', hxz.trans hzw, hyz.trans (procSemEq_mul_assoc b' (.star b) c)⟩⟩
      · exact False.elim (hnb htb)
    · obtain ⟨y', hy', hyz⟩ := hy.exprStep_right
        (ExprStep.comp_right htf (ExprStep.comp_right (exprTerminates_star b) hc))
      exact ⟨y', hy', Or.inl (hxz.trans (hzw.trans hyz.symm))⟩

private lemma procSemEq_rspStar_back {e b c : _root_.RegularExpression A}
    (heq : ProcSemEq e (b * e + c))
    {x y f : _root_.RegularExpression A} (hx : ProcSemEq x (f * e))
    (hy : ProcSemEq y (f * (.star b * c)))
    {a : A} {y' : _root_.RegularExpression A} (hystep : ExprStep y a y') :
    ∃ x', ExprStep x a x' ∧
      (ProcSemEq x' y' ∨ ∃ g, ProcSemEq x' (g * e) ∧ ProcSemEq y' (g * (.star b * c))) := by
  obtain ⟨z, hz, hyz⟩ := hy.exprStep_left hystep
  rcases (exprStep_mul_iff f (.star b * c) a z).mp hz with ⟨f', rfl, hf'⟩ | ⟨htf, hzbc⟩
  · obtain ⟨x', hx', hxz⟩ := hx.exprStep_right (ExprStep.comp_left hf')
    exact ⟨x', hx', Or.inr ⟨f', hxz, hyz⟩⟩
  · rcases (exprStep_mul_iff (.star b) c a z).mp hzbc with ⟨u, rfl, hu⟩ | ⟨_, hc⟩
    · obtain ⟨b', rfl, hb'⟩ := (exprStep_star_iff b a u).mp hu
      obtain ⟨w, hw, hzw⟩ := heq.exprStep_right (ExprStep.plus_left (ExprStep.comp_left hb'))
      obtain ⟨x', hx', hxw⟩ := hx.exprStep_right (ExprStep.comp_right htf hw)
      exact ⟨x', hx', Or.inr ⟨b', hxw.trans hzw, hyz.trans (procSemEq_mul_assoc b' (.star b) c)⟩⟩
    · obtain ⟨w, hw, hzw⟩ := heq.exprStep_right (ExprStep.plus_right hc)
      obtain ⟨x', hx', hxw⟩ := hx.exprStep_right (ExprStep.comp_right htf hw)
      exact ⟨x', hx', Or.inl (hxw.trans (hzw.trans hyz.symm))⟩

/-- Soundness of Salomaa/Milner's recursive specification principle (`RSP*`): if `b` does not
terminate immediately and `ProcSemEq e (b * e + c)`, then `ProcSemEq e (.star b * c)`. -/
theorem procSemEq_rspStar {e b c : _root_.RegularExpression A}
    (hnb : ¬ ExprTerminates b) (heq : ProcSemEq e (b * e + c)) :
    ProcSemEq e (.star b * c) := by
  let R : _root_.RegularExpression A → _root_.RegularExpression A → Prop :=
    fun x y ↦ ProcSemEq x y ∨ ∃ f, ProcSemEq x (f * e) ∧ ProcSemEq y (f * (.star b * c))
  refine procSemEq_iff_exists_exprBisim.mpr
    ⟨R, ?_, Or.inr ⟨1, (procSemEq_one_mul e).symm, (procSemEq_one_mul (.star b * c)).symm⟩⟩
  rintro x y (hxy | ⟨f, hx, hy⟩)
  · exact ⟨hxy.exprTerminates_iff,
      fun a x' hx ↦ let ⟨y', hy', h'⟩ := hxy.exprStep_left hx; ⟨y', hy', Or.inl h'⟩,
      fun a y' hy ↦ let ⟨x', hx', h'⟩ := hxy.exprStep_right hy; ⟨x', hx', Or.inl h'⟩⟩
  · refine ⟨?_, fun a x' hxstep ↦ procSemEq_rspStar_forth hnb heq hx hy hxstep,
      fun a y' hystep ↦ procSemEq_rspStar_back heq hx hy hystep⟩
    have ht₁ : ExprTerminates x ↔ ExprTerminates f ∧ ExprTerminates e :=
      hx.exprTerminates_iff.trans (exprTerminates_mul_iff f e)
    have ht₂ : ExprTerminates y ↔ ExprTerminates f ∧ ExprTerminates c := by
      simpa [exprTerminates_mul_iff, exprTerminates_star] using hy.exprTerminates_iff
    rw [ht₁, ht₂, heq.exprTerminates_iff, exprTerminates_add_iff, exprTerminates_mul_iff]
    tauto

/-- Unique solution of a single guarded linear equation (`USP₁`). -/
theorem procSemEq_usp1 {e₁ e₂ b c : _root_.RegularExpression A}
    (hnb : ¬ ExprTerminates b) (h₁ : ProcSemEq e₁ (b * e₁ + c)) (h₂ : ProcSemEq e₂ (b * e₂ + c)) :
    ProcSemEq e₁ e₂ :=
  (procSemEq_rspStar hnb h₁).trans (procSemEq_rspStar hnb h₂).symm

/-- Immediate termination of a finite sum `sumExpr n f` holds if and only if some summand `f i`
terminates immediately. -/
theorem exprTerminates_sumExpr_iff :
    ∀ (n : ℕ) (f : Fin n → _root_.RegularExpression A),
      ExprTerminates (sumExpr n f) ↔ ∃ i : Fin n, ExprTerminates (f i)
  | 0, f => by
    simp only [sumExpr_zero, not_exprTerminates_zero, false_iff, not_exists]
    exact fun i ↦ Fin.elim0 i
  | 1, f => by
    simp only [sumExpr_one]
    exact ⟨fun h ↦ ⟨0, h⟩, fun ⟨i, hi⟩ ↦ by rw [Fin.eq_zero i] at hi; exact hi⟩
  | n + 2, f => by
    rw [sumExpr_succ_succ, exprTerminates_add_iff, exprTerminates_sumExpr_iff (n + 1)]
    refine ⟨?_, fun ⟨i, hi⟩ ↦ Fin.lastCases Or.inr (fun j hj ↦ Or.inl ⟨j, hj⟩) i hi⟩
    rintro (⟨j, hj⟩ | hlast)
    · exact ⟨j.castSucc, hj⟩
    · exact ⟨Fin.last (n + 1), hlast⟩

/-- One-step partial derivative of a finite sum `sumExpr n f` holds if and only if some summand
`f i` performs that step. -/
theorem exprStep_sumExpr_iff :
    ∀ (n : ℕ) (f : Fin n → _root_.RegularExpression A) (a : A) (e' : _root_.RegularExpression A),
      ExprStep (sumExpr n f) a e' ↔ ∃ i : Fin n, ExprStep (f i) a e'
  | 0, f, a, e' => by
    simp only [sumExpr_zero, not_exprStep_zero, false_iff, not_exists]
    exact fun i ↦ Fin.elim0 i
  | 1, f, a, e' => by
    simp only [sumExpr_one]
    exact ⟨fun h ↦ ⟨0, h⟩, fun ⟨i, hi⟩ ↦ by rw [Fin.eq_zero i] at hi; exact hi⟩
  | n + 2, f, a, e' => by
    rw [sumExpr_succ_succ, exprStep_add_iff, exprStep_sumExpr_iff (n + 1)]
    refine ⟨?_, fun ⟨i, hi⟩ ↦ Fin.lastCases Or.inr (fun j hj ↦ Or.inl ⟨j, hj⟩) i hi⟩
    rintro (⟨j, hj⟩ | hlast)
    · exact ⟨j.castSucc, hj⟩
    · exact ⟨Fin.last (n + 1), hlast⟩

private lemma procSemEq_usp_step_aux {n : ℕ}
    {e₁ e₂ g : Fin (n + 1) → _root_.RegularExpression A}
    {f : Fin (n + 1) → Fin (n + 1) → _root_.RegularExpression A}
    (hnf : ∀ i j, ¬ ExprTerminates (f i j))
    (h₁ : ∀ i, ProcSemEq (e₁ i) (sumExpr (n + 1) (fun j ↦ f i j * e₁ j) + g i))
    (h₂ : ∀ i, ProcSemEq (e₂ i) (sumExpr (n + 1) (fun j ↦ f i j * e₂ j) + g i))
    {i : Fin (n + 1)} {x y h : _root_.RegularExpression A}
    (hx : ProcSemEq x (h * e₁ i)) (hy : ProcSemEq y (h * e₂ i))
    {a : A} {x' : _root_.RegularExpression A} (hxstep : ExprStep x a x') :
    ∃ y', ExprStep y a y' ∧
      (ProcSemEq x' y' ∨ ∃ j k, ProcSemEq x' (k * e₁ j) ∧ ProcSemEq y' (k * e₂ j)) := by
  obtain ⟨z, hz, hxz⟩ := hx.exprStep_left hxstep
  rcases (exprStep_mul_iff h (e₁ i) a z).mp hz with ⟨h', rfl, hh'⟩ | ⟨hth, hze⟩
  · obtain ⟨y', hy', hyz⟩ := hy.exprStep_right (ExprStep.comp_left hh')
    exact ⟨y', hy', Or.inr ⟨i, h', hxz, hyz⟩⟩
  · obtain ⟨w, hw, hzw⟩ := (h₁ i).exprStep_left hze
    rw [exprStep_add_iff, exprStep_sumExpr_iff] at hw
    rcases hw with ⟨j, hwj⟩ | hwg
    · rcases (exprStep_mul_iff (f i j) (e₁ j) a w).mp hwj with ⟨f', rfl, hf'⟩ | ⟨htf, _⟩
      · have hstep₂ :
            ExprStep (sumExpr (n + 1) (fun k ↦ f i k * e₂ k) + g i) a (f' * e₂ j) :=
          ExprStep.plus_left
            ((exprStep_sumExpr_iff (n + 1) _ a _).mpr ⟨j, ExprStep.comp_left hf'⟩)
        obtain ⟨u, hu, hwu⟩ := (h₂ i).exprStep_right hstep₂
        obtain ⟨y', hy', hyu⟩ := hy.exprStep_right (ExprStep.comp_right hth hu)
        exact ⟨y', hy', Or.inr ⟨j, f', hxz.trans hzw, hyu.trans hwu⟩⟩
      · exact False.elim (hnf i j htf)
    · obtain ⟨u, hu, hwu⟩ := (h₂ i).exprStep_right (ExprStep.plus_right hwg)
      obtain ⟨y', hy', hyu⟩ := hy.exprStep_right (ExprStep.comp_right hth hu)
      exact ⟨y', hy', Or.inl (hxz.trans (hzw.trans (hwu.symm.trans hyu.symm)))⟩

/-- Unique solution of finite guarded systems of left-linear equations (`USP`). -/
theorem procSemEq_usp {n : ℕ} {e₁ e₂ g : Fin (n + 1) → _root_.RegularExpression A}
    {f : Fin (n + 1) → Fin (n + 1) → _root_.RegularExpression A}
    (hnf : ∀ i j, ¬ ExprTerminates (f i j))
    (h₁ : ∀ i, ProcSemEq (e₁ i) (sumExpr (n + 1) (fun j ↦ f i j * e₁ j) + g i))
    (h₂ : ∀ i, ProcSemEq (e₂ i) (sumExpr (n + 1) (fun j ↦ f i j * e₂ j) + g i)) :
    ∀ i, ProcSemEq (e₁ i) (e₂ i) := by
  let R : _root_.RegularExpression A → _root_.RegularExpression A → Prop :=
    fun x y ↦ ProcSemEq x y ∨ ∃ i h, ProcSemEq x (h * e₁ i) ∧ ProcSemEq y (h * e₂ i)
  have hBisim : ExprBisim R := by
    rintro x y (hxy | ⟨i, h, hx, hy⟩)
    · exact ⟨hxy.exprTerminates_iff,
        fun a x' hx ↦ let ⟨y', hy', h'⟩ := hxy.exprStep_left hx; ⟨y', hy', Or.inl h'⟩,
        fun a y' hy ↦ let ⟨x', hx', h'⟩ := hxy.exprStep_right hy; ⟨x', hx', Or.inl h'⟩⟩
    · refine ⟨?_, fun a x' hxstep ↦ procSemEq_usp_step_aux hnf h₁ h₂ hx hy hxstep,
        fun a y' hystep ↦ ?_⟩
      · have ht₁ : ExprTerminates (e₁ i) ↔ ExprTerminates (g i) := by
          refine (h₁ i).exprTerminates_iff.trans ?_
          simp only [exprTerminates_add_iff, exprTerminates_sumExpr_iff, exprTerminates_mul_iff]
          exact ⟨fun h ↦ h.elim (fun ⟨j, htf, _⟩ ↦ False.elim (hnf i j htf)) id, Or.inr⟩
        have ht₂ : ExprTerminates (e₂ i) ↔ ExprTerminates (g i) := by
          refine (h₂ i).exprTerminates_iff.trans ?_
          simp only [exprTerminates_add_iff, exprTerminates_sumExpr_iff, exprTerminates_mul_iff]
          exact ⟨fun h ↦ h.elim (fun ⟨j, htf, _⟩ ↦ False.elim (hnf i j htf)) id, Or.inr⟩
        have htx : ExprTerminates x ↔ ExprTerminates h ∧ ExprTerminates (e₁ i) :=
          hx.exprTerminates_iff.trans (exprTerminates_mul_iff h (e₁ i))
        have hty : ExprTerminates y ↔ ExprTerminates h ∧ ExprTerminates (e₂ i) :=
          hy.exprTerminates_iff.trans (exprTerminates_mul_iff h (e₂ i))
        rw [htx, hty, ht₁, ht₂]
      · obtain ⟨x', hx', hr⟩ := procSemEq_usp_step_aux hnf h₂ h₁ hy hx hystep
        rcases hr with h' | ⟨j, k, hyEq, hxEq⟩
        · exact ⟨x', hx', Or.inl h'.symm⟩
        · exact ⟨x', hx', Or.inr ⟨j, k, hxEq, hyEq⟩⟩
  intro i
  exact procSemEq_iff_exists_exprBisim.mpr
    ⟨R, hBisim, Or.inr ⟨i, 1, (procSemEq_one_mul (e₁ i)).symm, (procSemEq_one_mul (e₂ i)).symm⟩⟩

/-- Sharpness witness: right annihilation `e * 0 = 0` fails in process semantics even though
left annihilation `0 * e = 0` holds. -/
theorem exists_not_procSemEq_mul_zero :
    ∃ e : _root_.RegularExpression Unit, ¬ ProcSemEq (e * 0) 0 := by
  refine ⟨.char (), fun h ↦ ?_⟩
  obtain ⟨z, hz, _⟩ := h.exprStep_left (ExprStep.comp_left (ExprStep.char ()))
  exact not_exprStep_zero () z hz

end AlgebraicLawsAndFixedPoints

end RegularExpression

namespace Bisimulation.OneChart

section ProductAndFactorCharts

/-- The synchronized product chart of two $1$-charts `C₁` and `C₂` over a $1$-bisimulation `R`,
whose vertices are `R`-related pairs `(u₁, u₂)` and whose transitions execute matching steps in both
coordinates. -/
@[expose] def prodChart {V₁ : Type u} {V₂ : Type w} {A : Type v}
    (C₁ : OneChart V₁ A) (C₂ : OneChart V₂ A) (R : V₁ → V₂ → Prop)
    (hR : IsOneBisimulation C₁ C₂ R) :
    OneChart { p : V₁ × V₂ // R p.1 p.2 } A where
  start := ⟨(C₁.start, C₂.start), hR.1⟩
  transSet := { t | C₁.trans t.1.1.1 t.2.1 t.2.2.1.1 ∧ C₂.trans t.1.1.2 t.2.1 t.2.2.1.2 }
  terminatesSet := { u | C₁.terminates u.1.1 }
  finiteVerts := by
    have := C₁.finiteVerts
    have := C₂.finiteVerts
    infer_instance
  finiteTrans := by
    have := C₁.finiteTrans
    have := C₂.finiteVerts
    let proj :
        { t : { p : V₁ × V₂ // R p.1 p.2 } × Option A × { p : V₁ × V₂ // R p.1 p.2 } //
          C₁.trans t.1.1.1 t.2.1 t.2.2.1.1 ∧ C₂.trans t.1.1.2 t.2.1 t.2.2.1.2 } →
        { s : V₁ × Option A × V₁ // C₁.trans s.1 s.2.1 s.2.2 } × V₂ × V₂ :=
      fun t ↦ (⟨(t.1.1.1.1, t.1.2.1, t.1.2.2.1.1), t.2.1⟩, t.1.1.1.2, t.1.2.2.1.2)
    refine Finite.of_injective proj ?_
    rintro ⟨⟨⟨⟨u₁, u₂⟩, hu⟩, α, ⟨v₁, v₂⟩, hv⟩, ht₁, ht₂⟩
      ⟨⟨⟨⟨u₁', u₂'⟩, hu'⟩, α', ⟨v₁', v₂'⟩, hv'⟩, ht₁', ht₂'⟩ hEq
    simp only [proj, Prod.mk.injEq, Subtype.mk.injEq] at hEq
    rcases hEq with ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩
    rfl

/-- Start vertex of the synchronized product chart `prodChart C₁ C₂ R hR`. -/
@[simp]
theorem prodChart_start {V₁ : Type u} {V₂ : Type w} {A : Type v}
    (C₁ : OneChart V₁ A) (C₂ : OneChart V₂ A) (R : V₁ → V₂ → Prop)
    (hR : IsOneBisimulation C₁ C₂ R) :
    (prodChart C₁ C₂ R hR).start = ⟨(C₁.start, C₂.start), hR.1⟩ := rfl

/-- Transition characterization of the synchronized product chart `prodChart C₁ C₂ R hR`. -/
@[grind =]
theorem prodChart_trans_iff {V₁ : Type u} {V₂ : Type w} {A : Type v}
    (C₁ : OneChart V₁ A) (C₂ : OneChart V₂ A) (R : V₁ → V₂ → Prop)
    (hR : IsOneBisimulation C₁ C₂ R)
    {u v : { p : V₁ × V₂ // R p.1 p.2 }} {α : Option A} :
    (prodChart C₁ C₂ R hR).trans u α v ↔ C₁.trans u.1.1 α v.1.1 ∧ C₂.trans u.1.2 α v.1.2 :=
  Iff.rfl

/-- Immediate termination in `prodChart C₁ C₂ R hR` agrees with termination in `C₁`. -/
@[simp, grind =]
theorem prodChart_terminates_iff {V₁ : Type u} {V₂ : Type w} {A : Type v}
    (C₁ : OneChart V₁ A) (C₂ : OneChart V₂ A) (R : V₁ → V₂ → Prop)
    (hR : IsOneBisimulation C₁ C₂ R)
    {u : { p : V₁ × V₂ // R p.1 p.2 }} :
    (prodChart C₁ C₂ R hR).terminates u ↔ C₁.terminates u.1.1 := Iff.rfl

/-- Silent $1$-step characterization of the synchronized product chart `prodChart C₁ C₂ R hR`. -/
theorem prodChart_oneStep_iff {V₁ : Type u} {V₂ : Type w} {A : Type v}
    (C₁ : OneChart V₁ A) (C₂ : OneChart V₂ A) (R : V₁ → V₂ → Prop)
    (hR : IsOneBisimulation C₁ C₂ R)
    {u v : { p : V₁ × V₂ // R p.1 p.2 }} :
    (prodChart C₁ C₂ R hR).oneStep u v ↔ C₁.oneStep u.1.1 v.1.1 ∧ C₂.oneStep u.1.2 v.1.2 :=
  Iff.rfl

/-- Labeled step characterization of the synchronized product chart `prodChart C₁ C₂ R hR`. -/
theorem prodChart_properStep_iff {V₁ : Type u} {V₂ : Type w} {A : Type v}
    (C₁ : OneChart V₁ A) (C₂ : OneChart V₂ A) (R : V₁ → V₂ → Prop)
    (hR : IsOneBisimulation C₁ C₂ R)
    {a : A} {u v : { p : V₁ × V₂ // R p.1 p.2 }} :
    (prodChart C₁ C₂ R hR).properStep a u v ↔
      C₁.properStep a u.1.1 v.1.1 ∧ C₂.properStep a u.1.2 v.1.2 :=
  Iff.rfl

/-- If `C₁` (or `C₂`) is $1$-free, then `prodChart C₁ C₂ R hR` is $1$-free. -/
theorem isOneFree_prodChart {V₁ : Type u} {V₂ : Type w} {A : Type v}
    {C₁ : OneChart V₁ A} {C₂ : OneChart V₂ A} {R : V₁ → V₂ → Prop}
    (hR : IsOneBisimulation C₁ C₂ R) (hfree₁ : C₁.IsOneFree) :
    (prodChart C₁ C₂ R hR).IsOneFree :=
  fun u v ⟨h1, _⟩ ↦ hfree₁ u.1.1 v.1.1 h1

/-- When both `C₁` and `C₂` are $1$-free, immediate termination in `prodChart C₁ C₂ R hR` also
agrees with immediate termination in the second coordinate `C₂`. -/
theorem prodChart_terminates_iff_snd {V₁ : Type u} {V₂ : Type w} {A : Type v}
    {C₁ : OneChart V₁ A} {C₂ : OneChart V₂ A} {R : V₁ → V₂ → Prop}
    (hR : IsOneBisimulation C₁ C₂ R) (hfree₁ : C₁.IsOneFree) (hfree₂ : C₂.IsOneFree)
    (u : { p : V₁ × V₂ // R p.1 p.2 }) :
    (prodChart C₁ C₂ R hR).terminates u ↔ C₂.terminates u.1.2 := by
  rw [prodChart_terminates_iff, ← hfree₁.inducedTerminates_iff, ← hfree₂.inducedTerminates_iff]
  exact (hR.2 u.1.1 u.1.2 u.2).2.2

/-- The first coordinate projection is a functional $1$-bisimulation from `prodChart C₁ C₂ R hR` to
`C₁` when `C₁` and `C₂` are $1$-free. -/
theorem prodChart_fst_funOneBisimilar {V₁ : Type u} {V₂ : Type w} {A : Type v}
    {C₁ : OneChart V₁ A} {C₂ : OneChart V₂ A} {R : V₁ → V₂ → Prop}
    (hR : IsOneBisimulation C₁ C₂ R) (hfree₁ : C₁.IsOneFree) (hfree₂ : C₂.IsOneFree) :
    IsFunOneBisimulation (prodChart C₁ C₂ R hR) C₁ (fun u ↦ u.1.1) := by
  have hfreeP := isOneFree_prodChart hR hfree₁
  rw [isFunOneBisimulation_iff]
  refine ⟨rfl, fun u ↦ ?_⟩
  simp only [hfreeP.inducedTrans_iff, hfree₁.inducedTrans_iff,
    hfreeP.inducedTerminates_iff, hfree₁.inducedTerminates_iff,
    prodChart_properStep_iff, prodChart_terminates_iff]
  refine ⟨fun u' a h ↦ h.1, fun v₁' a htr₁ ↦ ?_, trivial⟩
  obtain ⟨v₂', htr₂, hr'⟩ := (hR.2 u.1.1 u.1.2 u.2).1 v₁' a (InducedTrans.of_properStep htr₁)
  exact ⟨⟨(v₁', v₂'), hr'⟩, ⟨htr₁, hfree₂.inducedTrans_iff.mp htr₂⟩, rfl⟩

/-- The second coordinate projection is a functional $1$-bisimulation from `prodChart C₁ C₂ R hR`
to `C₂` when `C₁` and `C₂` are $1$-free. -/
theorem prodChart_snd_funOneBisimilar {V₁ : Type u} {V₂ : Type w} {A : Type v}
    {C₁ : OneChart V₁ A} {C₂ : OneChart V₂ A} {R : V₁ → V₂ → Prop}
    (hR : IsOneBisimulation C₁ C₂ R) (hfree₁ : C₁.IsOneFree) (hfree₂ : C₂.IsOneFree) :
    IsFunOneBisimulation (prodChart C₁ C₂ R hR) C₂ (fun u ↦ u.1.2) := by
  have hfreeP := isOneFree_prodChart hR hfree₁
  rw [isFunOneBisimulation_iff]
  refine ⟨rfl, fun u ↦ ?_⟩
  simp only [hfreeP.inducedTrans_iff, hfree₂.inducedTrans_iff,
    hfreeP.inducedTerminates_iff, hfree₂.inducedTerminates_iff,
    prodChart_properStep_iff]
  refine ⟨fun u' a h ↦ h.2, fun v₂' a htr₂ ↦ ?_, prodChart_terminates_iff_snd hR hfree₁ hfree₂ u⟩
  obtain ⟨v₁', htr₁, hr'⟩ := (hR.2 u.1.1 u.1.2 u.2).2.1 v₂' a (InducedTrans.of_properStep htr₂)
  exact ⟨⟨(v₁', v₂'), hr'⟩, ⟨hfree₁.inducedTrans_iff.mp htr₁, htr₂⟩, rfl⟩

/-- If a setoid `s` on a $1$-free chart `C` is a $1$-bisimulation on `C`, then `Quotient.mk'` is a
functional $1$-bisimulation from `C` to `factorChart C s`. -/
theorem factorChart_funOneBisimilar_of_isOneBisimulation {V : Type u} {A : Type v}
    {C : OneChart V A} (hfree : C.IsOneFree) (s : Setoid V)
    (hR : IsOneBisimulation C C s.r) :
    IsFunOneBisimulation C (factorChart C s) Quotient.mk' :=
  factorChart_funOneBisimilar hfree s ((IsOneBisimulation.of_isOneFree hfree hfree).mp hR).2

/-- The kernel setoid of a functional $1$-bisimulation between $1$-free charts is a
$1$-bisimulation on the domain chart. -/
theorem isOneBisimulation_ker_of_isFunOneBisimulation {V₁ : Type u} {V₂ : Type w} {A : Type v}
    {C₁ : OneChart V₁ A} {C₂ : OneChart V₂ A} {φ : V₁ → V₂}
    (hfree₁ : C₁.IsOneFree) (hfree₂ : C₂.IsOneFree) (hφ : IsFunOneBisimulation C₁ C₂ φ) :
    IsOneBisimulation C₁ C₁ (Setoid.ker φ).r := by
  rw [isFunOneBisimulation_iff] at hφ
  simp only [hfree₁.inducedTrans_iff, hfree₂.inducedTrans_iff,
    hfree₁.inducedTerminates_iff, hfree₂.inducedTerminates_iff] at hφ
  rw [IsOneBisimulation.of_isOneFree hfree₁ hfree₁]
  refine ⟨rfl, fun u₁ u₂ hu ↦ ?_⟩
  change φ u₁ = φ u₂ at hu
  obtain ⟨hf₁, _, ht₁⟩ := hφ.2 u₁
  obtain ⟨hf₂, hb₂, ht₂⟩ := hφ.2 u₂
  refine ⟨fun u₁' a hstep ↦ ?_, fun u₂' a hstep ↦ ?_, ht₁.trans (hu ▸ ht₂.symm)⟩
  · obtain ⟨u₂', hu₂', heq⟩ := hb₂ (φ u₁') a (hu ▸ hf₁ u₁' a hstep)
    exact ⟨u₂', hu₂', heq.symm⟩
  · obtain ⟨u₁', hu₁', heq⟩ := (hφ.2 u₁).2.1 (φ u₂') a (hu.symm ▸ hf₂ u₂' a hstep)
    exact ⟨u₁', hu₁', heq⟩

/-- Factoring the domain chart of a functional $1$-bisimulation `φ` between $1$-free charts by
`Setoid.ker φ` yields an induced functional $1$-bisimulation `Quotient.lift φ _` to `C₂`. -/
theorem factorChart_lift_isFunOneBisimulation {V₁ : Type u} {V₂ : Type w} {A : Type v}
    {C₁ : OneChart V₁ A} {C₂ : OneChart V₂ A} {φ : V₁ → V₂}
    (hfree₁ : C₁.IsOneFree) (hfree₂ : C₂.IsOneFree) (hφ : IsFunOneBisimulation C₁ C₂ φ) :
    IsFunOneBisimulation (factorChart C₁ (Setoid.ker φ)) C₂
      (Quotient.lift φ (fun _ _ h ↦ h)) := by
  have hfreeq := isOneFree_factorChart_of_isOneFree hfree₁ (Setoid.ker φ)
  rw [isFunOneBisimulation_iff] at hφ ⊢
  simp only [hfree₁.inducedTrans_iff, hfree₂.inducedTrans_iff,
    hfreeq.inducedTrans_iff, hfree₁.inducedTerminates_iff,
    hfree₂.inducedTerminates_iff, hfreeq.inducedTerminates_iff] at hφ ⊢
  refine ⟨hφ.1, fun q ↦ ?_⟩
  induction q using Quotient.inductionOn with
  | h v₁ =>
    obtain ⟨_, hb, ht⟩ := hφ.2 v₁
    refine ⟨?_, ?_, ?_⟩
    · rintro q' a ⟨u₁, u₂, hu₁, rfl, htr⟩
      have heq : φ u₁ = φ v₁ := Quotient.eq.mp hu₁
      change C₂.properStep a (φ v₁) (φ u₂)
      rw [← heq]
      exact (hφ.2 u₁).1 u₂ a htr
    · intro v₂' a htr
      obtain ⟨v₁', hv₁', rfl⟩ := hb v₂' a htr
      exact ⟨⟦v₁'⟧, ⟨v₁, v₁', rfl, rfl, hv₁'⟩, rfl⟩
    · refine Iff.trans ?_ ht
      exact factorChart_terminates_iff_of_respects C₁ (Setoid.ker φ)
        (fun a b hab ↦ (hφ.2 a).2.2.trans (hab ▸ (hφ.2 b).2.2.symm)) v₁

/-- Non-vacuity witness for `prodChart`: two distinct $1$-free charts over `Unit` admit a
$1$-free synchronized product chart with functional $1$-bisimulation projections. -/
theorem exists_nontrivial_prodChart :
    ∃ (C₁ : OneChart (Fin 2) Unit) (C₂ : OneChart Unit Unit) (R : Fin 2 → Unit → Prop)
      (hR : IsOneBisimulation C₁ C₂ R),
      (prodChart C₁ C₂ R hR).IsOneFree ∧
      IsFunOneBisimulation (prodChart C₁ C₂ R hR) C₁ (fun u ↦ u.1.1) ∧
      IsFunOneBisimulation (prodChart C₁ C₂ R hR) C₂ (fun u ↦ u.1.2) := by
  let C₁ : OneChart (Fin 2) Unit :=
    { start := 0
      transSet := { t | t.2.1 = some () ∧ t.2.2 = 1 }
      terminatesSet := Set.univ
      finiteVerts := inferInstance
      finiteTrans := inferInstance }
  let C₂ : OneChart Unit Unit :=
    { start := ()
      transSet := { t | t.2.1 = some () }
      terminatesSet := Set.univ
      finiteVerts := inferInstance
      finiteTrans := inferInstance }
  have hfree₁ : C₁.IsOneFree := fun _ _ ⟨h, _⟩ ↦ by cases h
  have hfree₂ : C₂.IsOneFree := fun _ _ h ↦ by cases h
  let R : Fin 2 → Unit → Prop := fun _ _ ↦ True
  have hR : IsOneBisimulation C₁ C₂ R := by
    rw [IsOneBisimulation.of_isOneFree hfree₁ hfree₂]
    exact ⟨trivial, fun _ _ _ ↦
      ⟨fun _ _ _ ↦ ⟨(), rfl, trivial⟩, fun _ _ _ ↦ ⟨1, ⟨rfl, rfl⟩, trivial⟩, Iff.rfl⟩⟩
  exact ⟨C₁, C₂, R, hR, isOneFree_prodChart hR hfree₁,
    prodChart_fst_funOneBisimilar hR hfree₁ hfree₂,
    prodChart_snd_funOneBisimilar hR hfree₁ hfree₂⟩

end ProductAndFactorCharts

end Bisimulation.OneChart

end PaperLib
