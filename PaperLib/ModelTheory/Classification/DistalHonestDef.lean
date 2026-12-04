module

public import PaperLib.ModelTheory.Classification.Distal
public import PaperLib.ModelTheory.Classification.Forking
public import PaperLib.ModelTheory.Saturation.KappaSaturatedExtension
public import Mathlib.Order.Filter.Ultrafilter.Basic

import PaperLib.ModelTheory.Saturation.Basic
import Mathlib.Data.Finset.Card
import Mathlib.ModelTheory.Satisfiability

/-!
# Strong Honest Definitions in Distal Structures

This module proves the **Strong Honest Definitions** theorem for distal first-order structures
(Chernikov–Simon 2013, Proposition 19; Simon 2015, Theorem 9.19) under standard Lean axioms.

Given a $\kappa$-saturated distal $L$-structure $M$ ($\aleph_0 < \kappa$), any expansion
$\iota : L \to L'$ with a unary formula $\varphi_P(x) \in L'(\mathrm{Unit})$ defining a subset
$A = \{m \in M \mid M \models \varphi_P(m)\} \subseteq M$, a $(\max(\aleph_0, |M|))^+$-saturated
$L'$-elementary extension $e_1 : M \hookrightarrow_{L'} M'$ with
$N' = \{x \in M' \mid M' \models \varphi_P(x)\}$, a finite variable type $\alpha$, a partitioned
formula $\varphi(x; y) \in L(\alpha \oplus \mathrm{Fin}\,d)$, and a parameter tuple
$b : \mathrm{Fin}\,d \to M$, there exists an $L(N')$-formula $\theta(x)$ satisfying
- $\varphi(a, b) \implies \theta(e_1(a))$ for every tuple $a : \alpha \to A$ in $M$, and
- $\theta(x) \implies \varphi(x, e_1(b))$ for every tuple $x : \alpha \to M'$ in $M'$.

## Main declarations

- `FirstOrder.Language.ElementaryEmbedding.reduct`,
  `FirstOrder.Language.ElementaryEmbedding.reduct_apply`: elementary-embedding reducts along a
  language expansion $\iota : L' \to L$.
- `FirstOrder.Language.IsLambdaSaturated.isTypeSaturated`,
  `FirstOrder.Language.IsTypeSaturated.exists_realize_countable`: saturation bridges from
  $\lambda$-saturation to type saturation and countable tuple realization across elementarily
  equivalent structures.
- `FirstOrder.Language.ultrafilterCoheir`,
  `FirstOrder.Language.formula_mem_ultrafilterCoheir_iff`,
  `FirstOrder.Language.isCoheirOver_ultrafilterCoheir`: global coheir complete types induced by
  ultrafilters along elementary embeddings.
- `FirstOrder.Language.exists_strongHonestDef_of_isDistalIn`: Strong Honest Definitions in distal
  structures for an arbitrary unary expansion formula $\varphi_P$.
- `FirstOrder.Language.exists_nontrivial_strongHonestDef`: nontrivial base witness on `Fin 2`.
-/

public section

universe u v w w' w'' u' v' u₁

open FirstOrder Cardinal

namespace FirstOrder.Language

/-! ### 1. Elementary Embedding Reducts -/

section ElementaryReduct

/-- Reduct of an `L`-elementary embedding along an expansion `ι : L' →ᴸ L`. -/
@[expose] def ElementaryEmbedding.reduct {L' : Language.{u', v'}} {L : Language.{u, v}}
    {M : Type w} {M' : Type w'} [Language.Structure L' M] [Language.Structure L M]
    [Language.Structure L' M'] [Language.Structure L M']
    (ι : L' →ᴸ L) [ι.IsExpansionOn M] [ι.IsExpansionOn M'] (e : M ↪ₑ[L] M') : M ↪ₑ[L'] M' where
  toFun := e
  map_formula' {n} φ x := by
    have h1 : (ι.onFormula φ).Realize (e ∘ x) ↔ φ.Realize (e ∘ x) := LHom.realize_onFormula ι φ
    have h2 : (ι.onFormula φ).Realize x ↔ φ.Realize x := LHom.realize_onFormula ι φ
    exact h1.symm.trans ((e.map_formula (ι.onFormula φ) x).trans h2)

/-- Evaluation of `ElementaryEmbedding.reduct` agrees with the underlying embedding. -/
@[simp] theorem ElementaryEmbedding.reduct_apply {L' : Language.{u', v'}} {L : Language.{u, v}}
    {M : Type w} {M' : Type w'} [Language.Structure L' M] [Language.Structure L M]
    [Language.Structure L' M'] [Language.Structure L M']
    (ι : L' →ᴸ L) [ι.IsExpansionOn M] [ι.IsExpansionOn M'] (e : M ↪ₑ[L] M') (x : M) :
    (e.reduct ι) x = e x := rfl

end ElementaryReduct

/-! ### 2. Saturation Bridges -/

section SaturationBridges

/-- Every `κ`-lambda-saturated `L`-structure is `κ`-type-saturated. -/
theorem IsLambdaSaturated.isTypeSaturated {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {κ : Cardinal.{w}} (hM : L.IsLambdaSaturated M κ) : L.IsTypeSaturated M κ := by
  rw [isTypeSaturated_iff]; intro A hA Φ hΦ
  let p : Set (L.Formula (↥A ⊕ Unit)) :=
    { φ | ∃ Δ : Finset (L[[A]].Formula Unit), (Δ : Set (L[[A]].Formula Unit)) ⊆ Φ ∧
      ∀ d : M, (∀ ψ ∈ Δ, ψ.Realize (fun _ ↦ d)) → φ.Realize (Sum.elim Subtype.val (fun _ ↦ d)) }
  have h_top : ⊤ ∈ p := ⟨∅, by simp, fun _ _ ↦ Formula.realize_top.mpr trivial⟩
  have h_inf : ∀ φ₁ ∈ p, ∀ φ₂ ∈ p, φ₁ ⊓ φ₂ ∈ p := by
    classical
    rintro φ₁ ⟨Δ₁, hΔ₁, h₁⟩ φ₂ ⟨Δ₂, hΔ₂, h₂⟩
    exact ⟨Δ₁ ∪ Δ₂, by simpa [Finset.coe_union] using Set.union_subset hΔ₁ hΔ₂,
      fun d hd ↦ Formula.realize_inf.mpr
        ⟨h₁ d fun ψ hψ ↦ hd ψ (Finset.mem_union_left Δ₂ hψ),
         h₂ d fun ψ hψ ↦ hd ψ (Finset.mem_union_right Δ₁ hψ)⟩⟩
  have h_sat : ∀ φ ∈ p, ∃ x : M, φ.Realize (Sum.elim Subtype.val (fun _ ↦ x)) := by
    rintro φ ⟨Δ, hΔ, h⟩; obtain ⟨d, hd⟩ := hΦ Δ hΔ; exact ⟨d, h d hd⟩
  obtain ⟨c, hc⟩ := hM.exists_realize_of_directed_one_type hA Subtype.val p h_top h_inf h_sat
  refine ⟨c, fun ψ hψ ↦ BoundedFormula.realize_constantsVarsEquiv.mp (hc _ ⟨{ψ}, by simpa using hψ,
    fun d hd ↦ BoundedFormula.realize_constantsVarsEquiv.mpr (hd ψ (Finset.mem_singleton_self ψ))⟩)⟩

private theorem realize_empty_iff_of_elemEquiv {L : Language.{u, v}} {M : Type w} {M' : Type w'}
    [L.Structure M] [L.Structure M'] (heq : L.ElementarilyEquivalent M M')
    {J : Type*} [IsEmpty J] (φ : L.Formula J) (u : J → M) (v : J → M') :
    φ.Realize u ↔ φ.Realize v := by
  let σ : L.Sentence := φ.relabel isEmptyElim
  have hM : φ.Realize u ↔ M ⊨ σ := by
    change φ.Realize u ↔ Formula.Realize (φ.relabel isEmptyElim) (default : Empty → M)
    rw [Formula.realize_relabel]; exact Eq.to_iff (congrArg φ.Realize (Subsingleton.elim _ _))
  have hM' : φ.Realize v ↔ M' ⊨ σ := by
    change φ.Realize v ↔ Formula.Realize (φ.relabel isEmptyElim) (default : Empty → M')
    rw [Formula.realize_relabel]; exact Eq.to_iff (congrArg φ.Realize (Subsingleton.elim _ _))
  exact hM.trans ((heq.realize_sentence σ).trans hM'.symm)

/-- In a `κ`-saturated structure `M` (`ℵ₀ ≤ κ`) elementarily equivalent to `M'`, any countable
tuple `v : J → M'` has a tuple `u : J → M` realizing the exact same `L`-formulas. -/
theorem IsTypeSaturated.exists_realize_countable {L : Language.{u, v}} {M : Type w} {M' : Type w'}
    [L.Structure M] [L.Structure M'] {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ)
    (hM : L.IsTypeSaturated M κ) (heq : L.ElementarilyEquivalent M M')
    {J : Type u₁} [Countable J] (v : J → M') :
    ∃ u : J → M, ∀ φ : L.Formula J, φ.Realize u ↔ φ.Realize v := by
  classical
  rcases isEmpty_or_nonempty J with hJ | hJ
  · exact ⟨isEmptyElim, fun φ ↦ realize_empty_iff_of_elemEquiv heq φ isEmptyElim v⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat J
  have hstep : ∀ (n : ℕ) (x : Fin n → M),
      (∀ ψ : L.Formula (Fin n), ψ.Realize x ↔ ψ.Realize (fun k : Fin n ↦ v (f k.1))) →
      ∃ y : M, ∀ ψ : L.Formula (Fin (n + 1)),
        ψ.Realize (Fin.snoc x y) ↔ ψ.Realize (fun k : Fin (n + 1) ↦ v (f k.1)) := by
    intro n x hx
    let A : Set M := Set.range x
    have hA : #A < κ := by
      have : Finite A := Finite.of_surjective
        (fun k : Fin n ↦ (⟨x k, ⟨k, rfl⟩⟩ : A)) fun ⟨_, k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩
      exact (Cardinal.lt_aleph0_of_finite A).trans_le hκ
    let t : Fin (n + 1) → L[[A]].Term Unit :=
      Fin.lastCases (Term.var ()) fun k ↦ (L.con (⟨x k, ⟨k, rfl⟩⟩ : A)).term
    let substX (ψ : L.Formula (Fin (n + 1))) : L[[A]].Formula Unit :=
      ((L.lhomWithConstants A).onFormula ψ).subst t
    have hsubstX : ∀ (ψ : L.Formula (Fin (n + 1))) (d : M),
        (substX ψ).Realize (fun _ ↦ d) ↔ ψ.Realize (Fin.snoc x d) := fun ψ d ↦ by
      dsimp only [substX]
      rw [Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize,
        LHom.realize_onFormula]
      refine Eq.to_iff (congrArg ψ.Realize ?_)
      ext k; exact Fin.lastCases (by simp [t]) (fun _ ↦ by simp [t]) k
    let Φ : Set (L[[A]].Formula Unit) :=
      { θ | ∃ ψ : L.Formula (Fin (n + 1)), ψ.Realize (fun k : Fin (n + 1) ↦ v (f k.1)) ∧
        θ = substX ψ }
    have hΦ : ∀ Δ : Finset (L[[A]].Formula Unit), (Δ : Set (L[[A]].Formula Unit)) ⊆ Φ →
        ∃ d : M, ∀ θ ∈ Δ, θ.Realize (fun _ ↦ d) := by
      intro Δ hΔ
      let pick (θ : Δ) : L.Formula (Fin (n + 1)) := Classical.choose (hΔ θ.2)
      let χ : L.Formula (Fin (n + 1)) := Formula.iInf pick
      let split : Fin (n + 1) → Fin n ⊕ Unit := Fin.lastCases (Sum.inr ()) Sum.inl
      let exχ : L.Formula (Fin n) := (toBoundedFormula1 (χ.relabel split)).ex
      have hcompM' : Sum.elim (fun k : Fin n ↦ v (f k.1)) (fun _ : Unit ↦ v (f n)) ∘ split =
          fun k : Fin (n + 1) ↦ v (f k.1) := by
        ext k; exact Fin.lastCases (by simp [split]) (fun _ ↦ by simp [split]) k
      have hcompM : ∀ d : M, Sum.elim x (fun _ : Unit ↦ d) ∘ split = Fin.snoc x d := fun d ↦ by
        ext k; exact Fin.lastCases (by simp [split]) (fun _ ↦ by simp [split]) k
      have hex_M' : exχ.Realize (fun k : Fin n ↦ v (f k.1)) := by
        rw [realize_ex_toBoundedFormula1]; refine ⟨v (f n), ?_⟩
        rw [Formula.realize_relabel, hcompM', Formula.realize_iInf]
        exact fun θ ↦ (Classical.choose_spec (hΔ θ.2)).1
      obtain ⟨d, hd⟩ := (realize_ex_toBoundedFormula1 _ _).mp ((hx exχ).mpr hex_M')
      rw [Formula.realize_relabel, hcompM d, Formula.realize_iInf] at hd
      refine ⟨d, fun θ hθ ↦ ?_⟩
      rw [(Classical.choose_spec (hΔ hθ)).2, hsubstX]; exact hd ⟨θ, hθ⟩
    obtain ⟨y, hy⟩ := hM A hA Φ hΦ
    refine ⟨y, fun ψ ↦ ⟨fun hreal ↦ ?_, fun hreal ↦ (hsubstX ψ y).mp (hy _ ⟨ψ, hreal, rfl⟩)⟩⟩
    by_contra hnot
    exact (Formula.realize_not.mp ((hsubstX (∼ψ) y).mp
      (hy _ ⟨∼ψ, Formula.realize_not.mpr hnot, rfl⟩))) hreal
  let State (n : ℕ) :=
    { x : Fin n → M // ∀ ψ : L.Formula (Fin n),
      ψ.Realize x ↔ ψ.Realize (fun k : Fin n ↦ v (f k.1)) }
  let pref : ∀ n : ℕ, State n := Nat.rec
    ⟨Fin.elim0, fun ψ ↦ realize_empty_iff_of_elemEquiv heq ψ _ _⟩
    fun n s ↦ ⟨Fin.snoc s.1 (Classical.choose (hstep n s.1 s.2)),
      Classical.choose_spec (hstep n s.1 s.2)⟩
  have hcoh : ∀ {m n : ℕ} (hmn : m ≤ n) (k : Fin m),
      (pref n).1 (Fin.castLE hmn k) = (pref m).1 k := by
    intro m n hmn; induction hmn with
    | refl => intro _; rfl
    | @step r hmr ih => exact fun k ↦ (@Fin.snoc_castSucc r (fun _ ↦ M) _ _ _).trans (ih k)
  let seq (k : ℕ) : M := (pref (k + 1)).1 (Fin.last k)
  let u (j : J) : M := seq (Classical.choose (hf j))
  refine ⟨u, fun φ ↦ ?_⟩
  let S : Finset J := φ.freeVarFinset
  let g (x : ↥S) : ℕ := Classical.choose (hf x.1)
  let N : ℕ := S.attach.sup (fun x ↦ g x + 1)
  let idx (x : ↥S) : Fin N :=
    ⟨g x, Nat.lt_of_succ_le (Finset.le_sup (f := fun z : ↥S ↦ g z + 1) (Finset.mem_attach S x))⟩
  let φ₀ : L.Formula (Fin N) := φ.restrictFreeVar idx
  have hu_iff : φ₀.Realize (pref N).1 ↔ φ.Realize u :=
    BoundedFormula.realize_restrictFreeVar (f := idx) u fun x ↦ by
      have hidx_eq : Fin.castLE (idx x).2 (Fin.last (g x)) = idx x := Fin.ext rfl
      rw [← hidx_eq, hcoh (idx x).2 (Fin.last (g x))]
  have hv_iff : φ₀.Realize (fun k : Fin N ↦ v (f k.1)) ↔ φ.Realize v :=
    BoundedFormula.realize_restrictFreeVar (f := idx) v fun x ↦
      congrArg v (Classical.choose_spec (hf x.1))
  exact hu_iff.symm.trans (((pref N).2 φ₀).trans hv_iff)

end SaturationBridges

/-! ### 3. Ultrafilter Global Coheir -/

section UltrafilterCoheir

/-- Global complete type over `M''` induced by an ultrafilter `𝒰` on `α → M'` pushed forward
along an elementary embedding `e : M' ↪ₑ[L] M''`. -/
@[expose] noncomputable def ultrafilterCoheir {L : Language.{u, v}} {M' : Type w'} {M'' : Type w''}
    [L.Structure M'] [L.Structure M''] [Nonempty M''] {α : Type u₁}
    (𝒰 : Ultrafilter (α → M')) (e : M' ↪ₑ[L] M'') :
    (L[[M'']].completeTheory M'').CompleteType α where
  toTheory := { σ | { a' : α → M' | (Formula.equivSentence.symm σ).Realize (e ∘ a') } ∈ 𝒰 }
  subset' := by
    rintro σ ⟨τ, hτ, rfl⟩
    have huniv : { a' : α → M' |
        (Formula.equivSentence.symm ((L[[M'']].lhomWithConstants α).onSentence τ)).Realize
          (e ∘ a') } = Set.univ := by
      ext a'; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      let instC : (constantsOn α).Structure M'' := constantsOn.structure (e ∘ a')
      let instM : L[[M'']][[α]].Structure M'' :=
        @Language.withConstantsStructure L[[M'']] M'' _ α instC
      have hexp : @LHom.IsExpansionOn L[[M'']] L[[M'']][[α]]
          (L[[M'']].lhomWithConstants α) M'' _ instM :=
        @Language.withConstants_expansion L[[M'']] M'' _ α instC
      rw [Formula.realize_equivSentence_symm M'' _ (e ∘ a'),
        @LHom.realize_onSentence L[[M'']] L[[M'']][[α]] M'' _ instM
          (L[[M'']].lhomWithConstants α) hexp τ]
      exact hτ
    change _ ∈ 𝒰; rw [huniv]; exact Filter.univ_mem
  isMaximal' := by
    refine ⟨?_, fun σ ↦ ?_⟩
    · rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]; intro T₀ hT₀
      have hinter : (⋂ σ ∈ T₀, { a' : α → M' |
          (Formula.equivSentence.symm σ).Realize (e ∘ a') }) ∈ (𝒰 : Filter (α → M')) :=
        (Filter.biInter_finset_mem T₀).mpr fun σ hσ ↦ hT₀ hσ
      obtain ⟨a', ha'⟩ := 𝒰.nonempty_of_mem hinter
      let instC : (constantsOn α).Structure M'' := constantsOn.structure (e ∘ a')
      let instM : L[[M'']][[α]].Structure M'' :=
        @Language.withConstantsStructure L[[M'']] M'' _ α instC
      have hmod : @Theory.Model L[[M'']][[α]] M'' instM (T₀ : L[[M'']][[α]].Theory) :=
        ⟨fun σ hσ ↦ (Formula.realize_equivSentence_symm M'' σ (e ∘ a')).mp
          (Set.mem_iInter₂.mp ha' σ hσ)⟩
      exact @Theory.Model.isSatisfiable L[[M'']][[α]] (T₀ : L[[M'']][[α]].Theory) M''
        inferInstance instM hmod
    · rcases 𝒰.mem_or_compl_mem
        { a' : α → M' | (Formula.equivSentence.symm σ).Realize (e ∘ a') } with h | h
      · exact Or.inl h
      · refine Or.inr ?_
        have heq : { a' : α → M' | (Formula.equivSentence.symm (∼σ)).Realize (e ∘ a') } =
            { a' : α → M' | (Formula.equivSentence.symm σ).Realize (e ∘ a') }ᶜ := by
          ext a'; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
          let instC : (constantsOn α).Structure M'' := constantsOn.structure (e ∘ a')
          let instM : L[[M'']][[α]].Structure M'' :=
            @Language.withConstantsStructure L[[M'']] M'' _ α instC
          rw [Formula.realize_equivSentence_symm M'' (∼σ) (e ∘ a'),
            @Sentence.realize_not L[[M'']][[α]] M'' instM,
            ← Formula.realize_equivSentence_symm M'' σ (e ∘ a')]
        change _ ∈ 𝒰; rw [heq]; exact h

/-- Membership of a formula `ψ : L[[M'']].Formula α` in `ultrafilterCoheir 𝒰 e`. -/
@[simp] theorem formula_mem_ultrafilterCoheir_iff {L : Language.{u, v}} {M' : Type w'}
    {M'' : Type w''} [L.Structure M'] [L.Structure M''] [Nonempty M'']
    {α : Type u₁} (𝒰 : Ultrafilter (α → M')) (e : M' ↪ₑ[L] M'')
    (ψ : L[[M'']].Formula α) :
    Formula.equivSentence ψ ∈ ultrafilterCoheir 𝒰 e ↔
      { a' : α → M' | ψ.Realize (e ∘ a') } ∈ 𝒰 := by
  change { a' : α → M' | (Formula.equivSentence.symm (Formula.equivSentence ψ)).Realize (e ∘ a') } ∈
    𝒰 ↔ _
  simp only [_root_.Equiv.symm_apply_apply]

/-- If `𝒰` concentrates on `A`-tuples, then `ultrafilterCoheir 𝒰 e` is a global coheir over
`e '' A`. -/
theorem isCoheirOver_ultrafilterCoheir {L : Language.{u, v}} {M' : Type w'} {M'' : Type w''}
    [L.Structure M'] [L.Structure M''] [Nonempty M'']
    {α : Type u₁} (𝒰 : Ultrafilter (α → M')) (e : M' ↪ₑ[L] M'') {A : Set M'}
    (hA : { a' : α → M' | ∀ i, a' i ∈ A } ∈ 𝒰) :
    (ultrafilterCoheir 𝒰 e).IsCoheirOver (e '' A) := fun ψ hψ ↦ by
  obtain ⟨a', ha'A, ha'ψ⟩ := 𝒰.nonempty_of_mem
    (Filter.inter_mem hA ((formula_mem_ultrafilterCoheir_iff 𝒰 e ψ).mp hψ))
  exact ⟨e ∘ a', fun i ↦ ⟨a' i, ha'A i, rfl⟩, ha'ψ⟩

end UltrafilterCoheir

/-! ### 4. Strong Honest Definitions in Distal Structures -/

section StrongHonestDef

private theorem lhomWithConstantsMap_comp_onFormula {L : Language.{u, v}} {γ δ ε α : Type*}
    (g : δ → ε) (f : γ → δ) (ψ : L[[γ]].Formula α) :
    (L.lhomWithConstantsMap g).onFormula ((L.lhomWithConstantsMap f).onFormula ψ) =
      (L.lhomWithConstantsMap (g ∘ f)).onFormula ψ := by
  have hcomp : (L.lhomWithConstantsMap g).comp (L.lhomWithConstantsMap f) =
      L.lhomWithConstantsMap (g ∘ f) := by
    ext (_ | _) (_ | c) <;> first | rfl | exact isEmptyElim c
  change ((L.lhomWithConstantsMap g).onBoundedFormula ∘
    (L.lhomWithConstantsMap f).onBoundedFormula) ψ = _
  rw [← LHom.comp_onBoundedFormula, hcomp]; rfl

private theorem realize_onFormula_lhomWithConstantsMap_emb {L : Language.{u, v}}
    {M' : Type w'} {M'' : Type w''} [L.Structure M'] [L.Structure M''] (e : M' ↪ₑ[L] M'')
    {C : Set M'} {α : Type*} (ψ : L[[C]].Formula α) (x : α → M') :
    ((L.lhomWithConstantsMap (fun c : C ↦ e c.1)).onFormula ψ).Realize (e ∘ x) ↔
      ψ.Realize x := by
  let _ : (constantsOn C).Structure M'' := constantsOn.structure (fun c : C ↦ e c.1)
  have _ : (L.lhomWithConstantsMap (fun c : C ↦ e c.1)).IsExpansionOn M'' :=
    ⟨fun {n} f v ↦ by
      cases f with
      | inl _ => rfl
      | inr c =>
        cases n with
        | zero =>
          exact (withConstants_funMap_sumInr (L := L) (α := M'') (a := e c.1)).trans
            (withConstants_funMap_sumInr (L := L) (α := C) (a := c)).symm
        | succ _ => exact isEmptyElim c,
     fun {n} R v ↦ by cases R with | inl _ => rfl | inr r => exact isEmptyElim r⟩
  rw [LHom.realize_onFormula, Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv,
    Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]
  change Formula.Realize (BoundedFormula.constantsVarsEquiv ψ)
      (Sum.elim (fun c : C ↦ (L.con c : M'')) (e ∘ x)) ↔
    Formula.Realize (BoundedFormula.constantsVarsEquiv ψ)
      (Sum.elim (fun c : C ↦ (L.con c : M')) x)
  have hsum : Sum.elim (fun c : C ↦ (L.con c : M'')) (e ∘ x) =
      e ∘ Sum.elim (fun c : C ↦ (L.con c : M')) x := by
    ext (c | i)
    · rfl
    · rfl
  rw [hsum]
  exact e.map_formula (BoundedFormula.constantsVarsEquiv ψ) _

private noncomputable def pullImage {M' : Type w'} {M'' : Type w''} (e : M' → M'') (C : Set M')
    (x : ↥(e '' C)) : ↥C :=
  ⟨Classical.choose x.2, (Classical.choose_spec x.2).1⟩

private theorem realize_pullImage_iff {L : Language.{u, v}} {M' : Type w'} {M'' : Type w''}
    [L.Structure M'] [L.Structure M''] (e : M' ↪ₑ[L] M'') (C : Set M') {α : Type*}
    (ψ : L[[e '' C]].Formula α) (x : α → M') :
    ((L.lhomWithConstantsMap (pullImage e C)).onFormula ψ).Realize x ↔ ψ.Realize (e ∘ x) := by
  have hfn : (fun c : C ↦ e c.1) ∘ pullImage e C = Subtype.val :=
    funext fun y ↦ (Classical.choose_spec y.2).2
  have htoAmb : (L.lhomWithConstantsMap (fun c : C ↦ e c.1)).onFormula
      ((L.lhomWithConstantsMap (pullImage e C)).onFormula ψ) = ψ.toAmbient := by
    rw [lhomWithConstantsMap_comp_onFormula, hfn, Formula.toAmbient_def]
  rw [← realize_onFormula_lhomWithConstantsMap_emb e, htoAmb, Formula.realize_toAmbient]

private theorem exists_ultrafilter_of_not_strongHonestDef
    {L L' : Language.{u, v}} {M : Type w} [Language.Structure L M] [Language.Structure L' M]
    (ι : L →ᴸ L') [ι.IsExpansionOn M] (φP : L'.Formula Unit)
    {M' : Type w'} [Language.Structure L' M'] [Language.Structure L M'] [ι.IsExpansionOn M']
    (e₁ : M ↪ₑ[L'] M')
    {α : Type u₁} {d : ℕ} (φ : L.Formula (α ⊕ Fin d)) (b : Fin d → M)
    (hno : ¬ ∃ θ : L[[{ x : M' | φP.Realize (fun _ ↦ x) }]].Formula α,
      (∀ a : α → M, (∀ i, φP.Realize (fun _ ↦ a i)) →
        φ.Realize (Sum.elim a b) → θ.Realize (e₁ ∘ a)) ∧
      (∀ x : α → M', θ.Realize x → φ.Realize (Sum.elim x (e₁ ∘ b)))) :
    ∃ 𝒰 : Ultrafilter (α → M'),
      { a' : α → M' | (∀ i, a' i ∈ e₁ '' { m : M | φP.Realize (fun _ ↦ m) }) ∧
        φ.Realize (Sum.elim a' (e₁ ∘ b)) } ∈ 𝒰 ∧
      ∀ θ : L[[{ x : M' | φP.Realize (fun _ ↦ x) }]].Formula α,
        (∀ x : α → M', θ.Realize x → φ.Realize (Sum.elim x (e₁ ∘ b))) →
        { a' : α → M' | ¬ θ.Realize a' } ∈ 𝒰 := by
  classical
  let A : Set M := { m : M | φP.Realize (fun _ ↦ m) }
  let N' : Set M' := { x : M' | φP.Realize (fun _ ↦ x) }
  let b' : Fin d → M' := e₁ ∘ b
  let e₁_L : M ↪ₑ[L] M' := e₁.reduct ι
  let S_pos : Set (α → M') := { a' | (∀ i, a' i ∈ e₁ '' A) ∧ φ.Realize (Sum.elim a' b') }
  let ℱ : Set (L[[N']].Formula α) := { θ | ∀ x : α → M', θ.Realize x → φ.Realize (Sum.elim x b') }
  let negSet (θ : L[[N']].Formula α) : Set (α → M') := { a' | ¬ θ.Realize a' }
  let G : Filter (α → M') := Filter.generate (insert S_pos (negSet '' ℱ))
  have hG : G.NeBot := by
    rw [Filter.generate_neBot_iff]; intro Y hY hYfin
    let Y' : Finset (Set (α → M')) := hYfin.toFinset
    let pick (s : Y') : Option (L[[N']].Formula α) :=
      if h : ∃ θ ∈ ℱ, negSet θ = s.1 then some (Classical.choose h) else none
    let Δ : Finset (L[[N']].Formula α) := Y'.attach.biUnion fun s ↦
      match pick s with | some θ => {θ} | none => ∅
    have hΔ_ℱ : ∀ θ ∈ Δ, θ ∈ ℱ := fun θ hθ ↦ by
      rcases Finset.mem_biUnion.mp hθ with ⟨s, -, hs⟩
      dsimp only [pick] at hs; split_ifs at hs with h
      · rcases Finset.mem_singleton.mp hs with rfl; exact (Classical.choose_spec h).1
      · simp at hs
    let θ_sup : L[[N']].Formula α := Formula.iSup (fun θ : Δ ↦ θ.1)
    have hθ_sup_ℱ : ∀ x : α → M', θ_sup.Realize x → φ.Realize (Sum.elim x b') := fun x hx ↦
      let ⟨θ, hθ⟩ := Formula.realize_iSup.mp hx; hΔ_ℱ θ.1 θ.2 x hθ
    have hfail : ¬ ∀ a : α → M, (∀ i, a i ∈ A) → φ.Realize (Sum.elim a b) →
        θ_sup.Realize (e₁ ∘ a) := fun hall ↦ hno ⟨θ_sup, hall, hθ_sup_ℱ⟩
    push Not at hfail; obtain ⟨a, haA, haφ, ha_not⟩ := hfail
    refine ⟨e₁ ∘ a, Set.mem_sInter.mpr fun s hs ↦ ?_⟩
    rcases hY hs with rfl | ⟨θ, hθℱ, rfl⟩
    · refine ⟨fun i ↦ ⟨a i, haA i, rfl⟩, ?_⟩
      have hsum : Sum.elim (e₁ ∘ a) b' = e₁_L ∘ Sum.elim a b := by ext (_ | _) <;> rfl
      rw [hsum]; exact (e₁_L.map_formula φ (Sum.elim a b)).mpr haφ
    · intro hreal; apply ha_not
      have hex : ∃ θ' ∈ ℱ, negSet θ' = negSet θ := ⟨θ, hθℱ, rfl⟩
      have hθ'_mem : Classical.choose hex ∈ Δ := Finset.mem_biUnion.mpr
        ⟨⟨negSet θ, hYfin.mem_toFinset.mpr hs⟩, Finset.mem_attach _ _, by
          dsimp only [pick]; rw [dite_eq_left hex]; exact Finset.mem_singleton_self _⟩
      refine Formula.realize_iSup.mpr ⟨⟨Classical.choose hex, hθ'_mem⟩, ?_⟩
      by_contra hnot'; exact ((Classical.choose_spec hex).2 ▸ hnot' : e₁ ∘ a ∈ negSet θ) hreal
  exact ⟨Ultrafilter.of G, Ultrafilter.of_le G (Filter.mem_generate_of_mem (Set.mem_insert _ _)),
    fun θ hθ ↦ Ultrafilter.of_le G
      (Filter.mem_generate_of_mem (Set.mem_insert_of_mem _ ⟨θ, hθ, rfl⟩))⟩

private theorem exists_seq_in_unaryPredSet
    {L L' : Language.{u, v}} {M : Type w} [Language.Structure L' M]
    (ι : L →ᴸ L') (φP : L'.Formula Unit)
    {M' : Type (max u v w)} [Language.Structure L' M'] [Language.Structure L M']
    [ι.IsExpansionOn M']
    (e₁ : M ↪ₑ[L'] M')
    (hM' : L'.IsLambdaSaturated M'
      (Order.succ (max ℵ₀ (Cardinal.lift.{max u v} #M))))
    {M'' : Type (max u v w)} [Language.Structure L M''] [Nonempty M'']
    (e₂ : M' ↪ₑ[L] M'') {α : Type u₁} [Finite α] {d : ℕ} (b : Fin d → M)
    (𝒰 : Ultrafilter (α → M'))
    (hA_𝒰 : { a' : α → M' | ∀ i, a' i ∈ e₁ '' { m : M | φP.Realize (fun _ ↦ m) } } ∈ 𝒰) :
    ∃ a : ℕ → α → M',
      (∀ n i, φP.Realize (fun _ ↦ a n i)) ∧
      ∀ (n : ℕ) (ψ : L[[e₂ '' (e₁ '' { m : M | φP.Realize (fun _ ↦ m) } ∪ Set.range (e₁ ∘ b) ∪
          { m : M' | ∃ k < n, ∃ i : α, a k i = m })]].Formula α),
        Formula.equivSentence ψ.toAmbient ∈ ultrafilterCoheir 𝒰 e₂ →
        ψ.Realize (e₂ ∘ a n) := by
  classical
  let A : Set M := { m : M | φP.Realize (fun _ ↦ m) }
  let N' : Set M' := { x : M' | φP.Realize (fun _ ↦ x) }
  let A_im : Set M' := e₁ '' A; let b' : Fin d → M' := e₁ ∘ b
  let κ₁ : Cardinal.{max u v w} := Order.succ (max ℵ₀ (Cardinal.lift.{max u v} #M))
  have hκ₁_aleph0 : ℵ₀ < κ₁ := (le_max_left _ _).trans_lt (Order.lt_succ _)
  have hA_im_card : #A_im < κ₁ := by
    have hrange : #(Set.range e₁) = Cardinal.lift.{max u v} #M := by
      have heq : ↥(Set.range e₁) ≃ ULift.{max u v} M :=
        (_root_.Equiv.ofInjective e₁ e₁.injective).symm.trans _root_.Equiv.ulift.symm
      rw [Cardinal.mk_congr heq, Cardinal.mk_uLift]
    exact ((Cardinal.mk_le_mk_of_subset (Set.image_subset_range e₁ A)).trans_eq hrange).trans_lt
      ((le_max_right _ _).trans_lt (Order.lt_succ _))
  have hM'_sat : L'.IsTypeSaturated M' κ₁ := hM'.isTypeSaturated
  let baseAt (n : ℕ) (prev : Fin n → α → M') : Set M' :=
    A_im ∪ Set.range b' ∪ Set.range (fun q : Fin n × α ↦ prev q.1 q.2)
  have hbase_card : ∀ (n : ℕ) (prev : Fin n → α → M'), #(baseAt n prev) < κ₁ := fun n prev ↦ by
    have : Finite (Set.range b') := Finite.of_surjective
      (fun k : Fin d ↦ (⟨b' k, ⟨k, rfl⟩⟩ : Set.range b')) fun ⟨_, k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩
    have : Finite (Set.range (fun q : Fin n × α ↦ prev q.1 q.2)) := Finite.of_surjective
      (fun q : Fin n × α ↦ ⟨prev q.1 q.2, ⟨q, rfl⟩⟩) fun ⟨_, q, hq⟩ ↦ ⟨q, Subtype.ext hq⟩
    exact (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ₁_aleph0.le
      ((Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ₁_aleph0.le hA_im_card
        ((Cardinal.lt_aleph0_of_finite _).trans hκ₁_aleph0)))
      ((Cardinal.lt_aleph0_of_finite _).trans hκ₁_aleph0))
  have hex_step : ∀ (n : ℕ) (prev : Fin n → α → M'), ∃ x : α → M',
      (∀ i, x i ∈ N') ∧ ∀ ψ : L[[e₂ '' baseAt n prev]].Formula α,
        Formula.equivSentence ψ.toAmbient ∈ ultrafilterCoheir 𝒰 e₂ → ψ.Realize (e₂ ∘ x) := by
    intro n prev
    let C := baseAt n prev
    let ιC : L[[C]] →ᴸ L'[[C]] := LHom.sumMap ι (LHom.id (constantsOn C))
    have _ : ιC.IsExpansionOn M' := LHom.sumMap_isExpansionOn _ _ M'
    let P_form (i : α) : L'[[C]].Formula α :=
      (L'.lhomWithConstants C).onFormula (φP.relabel (fun _ : Unit ↦ i))
    have hP_real : ∀ (i : α) (x : α → M'), (P_form i).Realize x ↔ x i ∈ N' := fun i x ↦ by
      simp only [P_form, LHom.realize_onFormula, Formula.realize_relabel]; rfl
    let Φ : Set (L'[[C]].Formula α) :=
      Set.range P_form ∪ { θ | ∃ ψ : L[[e₂ '' C]].Formula α,
        Formula.equivSentence ψ.toAmbient ∈ ultrafilterCoheir 𝒰 e₂ ∧
        θ = ιC.onFormula ((L.lhomWithConstantsMap (pullImage e₂ C)).onFormula ψ) }
    have hΦ_mem_𝒰 : ∀ θ ∈ Φ, { a' : α → M' | θ.Realize a' } ∈ 𝒰 := by
      rintro θ (⟨i, rfl⟩ | ⟨ψ, hψ, rfl⟩)
      · refine Filter.mem_of_superset hA_𝒰 fun a' ha' ↦ (hP_real i a').mpr ?_
        rcases ha' i with ⟨m, hm, hm_eq⟩; rw [← hm_eq]
        exact (e₁.map_formula φP (fun _ : Unit ↦ m)).mpr hm
      · have hmem := (formula_mem_ultrafilterCoheir_iff 𝒰 e₂ ψ.toAmbient).mp hψ
        have heq : { a' : α → M' |
            (ιC.onFormula ((L.lhomWithConstantsMap (pullImage e₂ C)).onFormula ψ)).Realize a' } =
            { a' : α → M' | ψ.toAmbient.Realize (e₂ ∘ a') } := by
          ext a'
          simp only [Set.mem_ofPred_eq, LHom.realize_onFormula, realize_pullImage_iff,
            Formula.realize_toAmbient]
        rw [heq]; exact hmem
    obtain ⟨x, hx⟩ := hM'_sat.realize_finite hκ₁_aleph0.le (hbase_card n prev) (Φ := Φ)
      fun Δ hΔ ↦ by
        obtain ⟨a', ha'⟩ := 𝒰.nonempty_of_mem
          ((Filter.biInter_finset_mem Δ).mpr fun θ hθ ↦ hΦ_mem_𝒰 θ (hΔ hθ))
        exact ⟨a', fun θ hθ ↦ Set.mem_iInter₂.mp ha' θ hθ⟩
    refine ⟨x, fun i ↦ (hP_real i x).mp (hx _ (Set.mem_union_left _ ⟨i, rfl⟩)), fun ψ hψ ↦ ?_⟩
    have hxψ := hx _ (Set.mem_union_right _ ⟨ψ, hψ, rfl⟩)
    rw [LHom.realize_onFormula] at hxψ; exact (realize_pullImage_iff e₂ C ψ x).mp hxψ
  let seqPrefix : ∀ n : ℕ, Fin n → α → M' :=
    Nat.rec (fun i ↦ i.elim0) fun n prev ↦ Fin.snoc prev (Classical.choose (hex_step n prev))
  have hcoh : ∀ {m n : ℕ} (hmn : m ≤ n) (j : Fin m),
      seqPrefix n (Fin.castLE hmn j) = seqPrefix m j := by
    intro m n hmn; induction hmn with
    | refl => intro _; rfl
    | @step k hmk ih => exact fun j ↦ (@Fin.snoc_castSucc k (fun _ ↦ α → M') _ _ _).trans (ih j)
  let a (i : ℕ) : α → M' := seqPrefix (i + 1) (Fin.last i)
  refine ⟨a, fun n i ↦ ?_, fun n ψ hψ ↦ ?_⟩
  · rw [show a n = Classical.choose (hex_step n (seqPrefix n)) from Fin.snoc_last _ _]
    exact (Classical.choose_spec (hex_step n (seqPrefix n))).1 i
  · have hset : (A_im ∪ Set.range b' ∪ { m : M' | ∃ k < n, ∃ i : α, a k i = m }) =
        baseAt n (seqPrefix n) := by
      ext m; simp only [baseAt, Set.mem_union, Set.mem_ofPred_eq, Set.mem_range, Prod.exists]
      exact or_congr_right
        ⟨fun ⟨k, hk, i, h⟩ ↦ ⟨⟨k, hk⟩, i, (congrFun (hcoh hk (Fin.last k)) i).trans h⟩,
         fun ⟨⟨k, hk⟩, i, h⟩ ↦ ⟨k, hk, i, (congrFun (hcoh hk (Fin.last k)).symm i).trans h⟩⟩
    have hsub := Set.image_mono (f := e₂) hset.subset
    let ψ' := (L.lhomWithConstantsMap (Set.inclusion hsub)).onFormula ψ
    have hreal := (Classical.choose_spec (hex_step n (seqPrefix n))).2 ψ'
      ((Formula.toAmbient_onFormula_inclusion hsub ψ).symm ▸ hψ)
    rw [show a n = Classical.choose (hex_step n (seqPrefix n)) from Fin.snoc_last _ _]
    simpa [ψ'] using hreal

private theorem exists_cut_realization
    {L : Language.{u, v}} {M' : Type w'} {M'' : Type w''}
    [L.Structure M'] [L.Structure M''] [Nonempty M'']
    (e₂ : M' ↪ₑ[L] M'') {κ₂ : Cardinal.{w''}} (hκ₂ : ℵ₀ < κ₂) (hM'' : L.IsTypeSaturated M'' κ₂)
    (N' : Set M') (hN'_card : #(e₂ '' N') < κ₂)
    {α : Type u₁} [Finite α] {d : ℕ} (φ : L.Formula (α ⊕ Fin d)) (b' : Fin d → M')
    (𝒰 : Ultrafilter (α → M'))
    (hℱ : ∀ θ : L[[N']].Formula α,
      (∀ x : α → M', θ.Realize x → φ.Realize (Sum.elim x b')) →
      { a' : α → M' | ¬ θ.Realize a' } ∈ 𝒰) :
    ∃ c : α → M'', ¬ φ.Realize (Sum.elim c (e₂ ∘ b')) ∧
      ∀ ψ : L[[e₂ '' N']].Formula α,
        Formula.equivSentence ψ.toAmbient ∈ ultrafilterCoheir 𝒰 e₂ → ψ.Realize c := by
  classical
  let D : Set M'' := e₂ '' N' ∪ Set.range (e₂ ∘ b')
  have hD_card : #D < κ₂ := by
    have : Finite (Set.range (e₂ ∘ b')) := Finite.of_surjective
      (fun k : Fin d ↦ (⟨e₂ (b' k), ⟨k, rfl⟩⟩ : Set.range (e₂ ∘ b')))
      fun ⟨_, k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩
    exact (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ₂.le hN'_card
      ((Cardinal.lt_aleph0_of_finite _).trans hκ₂))
  let φ_neg_D : L[[D]].Formula α :=
    ∼(((L.lhomWithConstants D).onFormula φ).subst
      (Sum.elim Term.var fun j ↦ (L.con (⟨e₂ (b' j), Set.mem_union_right _ ⟨j, rfl⟩⟩ : D)).term))
  have hφ_neg_D : ∀ x : α → M'', φ_neg_D.Realize x ↔ ¬ φ.Realize (Sum.elim x (e₂ ∘ b')) :=
    fun x ↦ by
      rw [Formula.realize_not, Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize,
        LHom.realize_onFormula]
      refine not_congr (Eq.to_iff (congrArg φ.Realize ?_)); ext (_ | _) <;> simp
  let liftD : L[[e₂ '' N']].Formula α → L[[D]].Formula α :=
    (L.lhomWithConstantsMap (Set.inclusion Set.subset_union_left)).onFormula
  let Φ : Set (L[[D]].Formula α) :=
    insert φ_neg_D { θ | ∃ ψ : L[[e₂ '' N']].Formula α,
      Formula.equivSentence ψ.toAmbient ∈ ultrafilterCoheir 𝒰 e₂ ∧ θ = liftD ψ }
  have hΦ : ∀ Δ : Finset (L[[D]].Formula α), (Δ : Set (L[[D]].Formula α)) ⊆ Φ →
      ∃ c : α → M'', ∀ θ ∈ Δ, θ.Realize c := by
    intro Δ hΔ
    let pick (θ : Δ) : Option (L[[e₂ '' N']].Formula α) :=
      if h : ∃ ψ : L[[e₂ '' N']].Formula α,
          Formula.equivSentence ψ.toAmbient ∈ ultrafilterCoheir 𝒰 e₂ ∧ θ.1 = liftD ψ then
        some (Classical.choose h) else none
    let Γ : Finset (L[[e₂ '' N']].Formula α) := Δ.attach.biUnion fun θ ↦
      match pick θ with | some ψ => {ψ} | none => ∅
    have hΓ_mem : ∀ ψ ∈ Γ, Formula.equivSentence ψ.toAmbient ∈ ultrafilterCoheir 𝒰 e₂ :=
      fun ψ hψ ↦ by
        rcases Finset.mem_biUnion.mp hψ with ⟨θ, -, hθ⟩
        dsimp only [pick] at hθ; split_ifs at hθ with h
        · rcases Finset.mem_singleton.mp hθ with rfl; exact (Classical.choose_spec h).1
        · simp at hθ
    let ψ_conj : L[[e₂ '' N']].Formula α := Formula.iInf (fun ψ : Γ ↦ ψ.1)
    let θ₀ : L[[N']].Formula α := (L.lhomWithConstantsMap (pullImage e₂ N')).onFormula ψ_conj
    by_contra hno; push Not at hno
    have himp_M'' : ∀ x'' : α → M'', ψ_conj.Realize x'' → φ.Realize (Sum.elim x'' (e₂ ∘ b')) := by
      intro x'' hx''; by_contra hnotφ
      obtain ⟨θ, hθΔ, hθ_not⟩ := hno x''
      rcases hΔ hθΔ with rfl | ⟨ψ, hψ_mem, rfl⟩
      · exact hθ_not ((hφ_neg_D x'').mpr hnotφ)
      · have hex : ∃ ψ' : L[[e₂ '' N']].Formula α,
            Formula.equivSentence ψ'.toAmbient ∈ ultrafilterCoheir 𝒰 e₂ ∧ liftD ψ = liftD ψ' :=
          ⟨ψ, hψ_mem, rfl⟩
        have hψ'_mem : Classical.choose hex ∈ Γ := Finset.mem_biUnion.mpr
          ⟨⟨liftD ψ, hθΔ⟩, Finset.mem_attach _ _, by
            dsimp only [pick]; rw [dite_eq_left hex]; exact Finset.mem_singleton_self _⟩
        have hreal' := (Formula.realize_iInf.mp hx'') ⟨Classical.choose hex, hψ'_mem⟩
        exact hθ_not (by rw [(Classical.choose_spec hex).2]; simpa [liftD] using hreal')
    have hθ₀_ℱ : ∀ x : α → M', θ₀.Realize x → φ.Realize (Sum.elim x b') := fun x hx ↦ by
      have hφ'' := himp_M'' (e₂ ∘ x) ((realize_pullImage_iff e₂ N' ψ_conj x).mp hx)
      have hsum : Sum.elim (e₂ ∘ x) (e₂ ∘ b') = e₂ ∘ Sum.elim x b' := by ext (_ | _) <;> rfl
      rw [hsum] at hφ''; exact (e₂.map_formula φ (Sum.elim x b')).mp hφ''
    have hpos_mem : { a' : α → M' | θ₀.Realize a' } ∈ 𝒰 :=
      Filter.mem_of_superset ((Filter.biInter_finset_mem Γ).mpr fun ψ hψ ↦
        (formula_mem_ultrafilterCoheir_iff 𝒰 e₂ ψ.toAmbient).mp (hΓ_mem ψ hψ)) fun a' ha' ↦ by
          change θ₀.Realize a'; dsimp only [θ₀]
          rw [realize_pullImage_iff, Formula.realize_iInf]
          exact fun ψ ↦ (Formula.realize_toAmbient ψ.1).mp (Set.mem_iInter₂.mp ha' ψ.1 ψ.2)
    obtain ⟨a', h1, h2⟩ := 𝒰.nonempty_of_mem (Filter.inter_mem (hℱ θ₀ hθ₀_ℱ) hpos_mem)
    exact h1 h2
  obtain ⟨c, hc⟩ := hM''.realize_finite hκ₂.le hD_card hΦ
  exact ⟨c, (hφ_neg_D c).mp (hc _ (Set.mem_insert _ _)), fun ψ hψ ↦ by
    simpa [liftD] using hc (liftD ψ) (Set.mem_insert_of_mem _ ⟨ψ, hψ, rfl⟩)⟩

private theorem exists_morley_combined
    {L : Language.{u, v}} {M'' : Type w''} [L.Structure M''] [Nonempty M'']
    {κ₂ : Cardinal.{w''}} (hκ₂ : ℵ₀ < κ₂) (hM'' : L.IsTypeSaturated M'' κ₂)
    {A_im N'' : Set M''} (hAN : A_im ⊆ N'') (hA_card : #A_im < κ₂)
    {α : Type u₁} [Finite α] {d : ℕ} (b'' : Fin d → M'')
    (pG : (L[[M'']].completeTheory M'').CompleteType α) (hpG_inv : pG.IsInvariantOver A_im)
    (a : ℕ → α → M'') (haN : ∀ n i, a n i ∈ N'')
    (ha_real : ∀ (n : ℕ) (ψ : L[[(A_im ∪ Set.range b'' ∪
      { m : M'' | ∃ k < n, ∃ i : α, a k i = m } : Set M'')]].Formula α),
      Formula.equivSentence ψ.toAmbient ∈ pG → ψ.Realize (a n))
    (c : α → M'')
    (hc_real : ∀ ψ : L[[N'']].Formula α, Formula.equivSentence ψ.toAmbient ∈ pG → ψ.Realize c) :
    ∃ seq : ((ℕ ⊕ₗ Unit) ⊕ₗ ℕ) → α → M'',
      seq (toLex (Sum.inl (toLex (Sum.inl 0)))) = a 0 ∧
      seq (toLex (Sum.inl (toLex (Sum.inr ())))) = c ∧
      L.IsIndiscernibleSeq (∅ : Set M'') seq ∧
      L.IsIndiscernibleSeq (Set.range b'') (seq ∘ distalCutEmbed) := by
  let B_cut : Set M'' := A_im ∪ Set.range b'' ∪
    { m : M'' | ∃ n : ℕ, ∃ i : α, a n i = m } ∪ Set.range c
  have hB_card : #B_cut < κ₂ := by
    have : Finite (Set.range b'') := Finite.of_surjective
      (fun k : Fin d ↦ (⟨b'' k, ⟨k, rfl⟩⟩ : Set.range b'')) fun ⟨_, k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩
    have : Finite (Set.range c) := Finite.of_surjective
      (fun i : α ↦ (⟨c i, ⟨i, rfl⟩⟩ : Set.range c)) fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩
    have : Countable { m : M'' | ∃ n : ℕ, ∃ i : α, a n i = m } :=
      Function.Surjective.countable (f := fun q : ℕ × α ↦
        (⟨a q.1 q.2, q.1, q.2, rfl⟩ : { m : M'' | ∃ n : ℕ, ∃ i : α, a n i = m }))
        fun ⟨_, n, i, h⟩ ↦ ⟨(n, i), Subtype.ext h⟩
    exact (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ₂.le
      ((Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ₂.le
        ((Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ₂.le hA_card
          ((Cardinal.lt_aleph0_of_finite _).trans hκ₂)))
        (Cardinal.mk_le_aleph0.trans_lt hκ₂)))
      ((Cardinal.lt_aleph0_of_finite _).trans hκ₂))
  obtain ⟨g, hg⟩ := pG.exists_morleySeq_nat hκ₂ hB_card hM''
  let seq : ((ℕ ⊕ₗ Unit) ⊕ₗ ℕ) → α → M'' := fun idx ↦
    match ofLex idx with
    | Sum.inl y => match ofLex y with | Sum.inl n => a n | Sum.inr () => c
    | Sum.inr m => g m
  have hMorley0 : pG.IsMorleySeq A_im seq := by
    intro idx ψ hψ
    rcases hidx : ofLex idx with y | m
    · rcases hy : ofLex y with n | ⟨⟩
      · have hsub : A_im ∪ { m : M'' | ∃ j < idx, ∃ i : α, seq j i = m } ⊆
            A_im ∪ Set.range b'' ∪ { m : M'' | ∃ k < n, ∃ i : α, a k i = m } := by
          rintro z (hz | ⟨j, hj, i, rfl⟩)
          · exact Or.inl (Or.inl hz)
          · rcases hj' : ofLex j with yj | mj
            · rcases hyj : ofLex yj with k | ⟨⟩
              · rw [Sum.Lex.lt_def, hj', hidx] at hj; cases hj with | inl h1 =>
                  rw [Sum.Lex.lt_def, hyj, hy] at h1; cases h1 with | inl h2 =>
                    exact Or.inr ⟨k, h2, i, by simp [seq, hj', hyj]⟩
              · rw [Sum.Lex.lt_def, hj', hidx] at hj; cases hj with | inl h1 =>
                  rw [Sum.Lex.lt_def, hyj, hy] at h1; cases h1
            · rw [Sum.Lex.lt_def, hj', hidx] at hj; cases hj
        let ψ' := (L.lhomWithConstantsMap (Set.inclusion hsub)).onFormula ψ
        rw [show seq idx = a n by simp [seq, hidx, hy] ]
        simpa [ψ'] using ha_real n ψ' ((Formula.toAmbient_onFormula_inclusion hsub ψ).symm ▸ hψ)
      · have hsub : A_im ∪ { m : M'' | ∃ j < idx, ∃ i : α, seq j i = m } ⊆ N'' := by
          rintro z (hz | ⟨j, hj, i, rfl⟩)
          · exact hAN hz
          · rcases hj' : ofLex j with yj | mj
            · rcases hyj : ofLex yj with k | ⟨⟩
              · simpa [seq, hj', hyj] using haN k i
              · rw [Sum.Lex.lt_def, hj', hidx] at hj; cases hj with | inl h1 =>
                  rw [Sum.Lex.lt_def, hyj, hy] at h1; cases h1 with | inr h2 =>
                    exact (lt_irrefl () h2).elim
            · rw [Sum.Lex.lt_def, hj', hidx] at hj; cases hj
        let ψ' := (L.lhomWithConstantsMap (Set.inclusion hsub)).onFormula ψ
        rw [show seq idx = c by simp [seq, hidx, hy] ]
        simpa [ψ'] using hc_real ψ' ((Formula.toAmbient_onFormula_inclusion hsub ψ).symm ▸ hψ)
    · have hsub : A_im ∪ { m' : M'' | ∃ j < idx, ∃ i : α, seq j i = m' } ⊆
          B_cut ∪ { m' : M'' | ∃ k < m, ∃ i : α, g k i = m' } := by
        rintro z (hz | ⟨j, hj, i, rfl⟩)
        · exact Or.inl (Or.inl (Or.inl (Or.inl hz)))
        · rcases hj' : ofLex j with yj | k
          · rcases hyj : ofLex yj with n | ⟨⟩
            · exact Or.inl (Or.inl (Or.inr ⟨n, i, by simp [seq, hj', hyj]⟩))
            · exact Or.inl (Or.inr ⟨i, by simp [seq, hj', hyj]⟩)
          · rw [Sum.Lex.lt_def, hj', hidx] at hj; cases hj with | inr hlt =>
              exact Or.inr ⟨k, hlt, i, by simp [seq, hj']⟩
      let ψ' := (L.lhomWithConstantsMap (Set.inclusion hsub)).onFormula ψ
      rw [show seq idx = g m by simp [seq, hidx] ]
      simpa [ψ'] using hg m ψ' ((Formula.toAmbient_onFormula_inclusion hsub ψ).symm ▸ hψ)
  have hMorleyB : pG.IsMorleySeq (A_im ∪ Set.range b'') (seq ∘ distalCutEmbed) := by
    intro idx ψ hψ
    rcases hidx : ofLex idx with n | m
    · have hsub : A_im ∪ Set.range b'' ∪
          { m' : M'' | ∃ j < idx, ∃ i : α, (seq ∘ distalCutEmbed) j i = m' } ⊆
          A_im ∪ Set.range b'' ∪ { m' : M'' | ∃ k < n, ∃ i : α, a k i = m' } := by
        rintro z (hz | ⟨j, hj, i, rfl⟩)
        · exact Or.inl hz
        · rcases hj' : ofLex j with k | mj
          · rw [Sum.Lex.lt_def, hj', hidx] at hj; cases hj with | inl hlt =>
              exact Or.inr ⟨k, hlt, i, by
                simp only [Function.comp_apply, distalCutEmbed_def, seq, hj', ofLex_toLex]⟩
          · rw [Sum.Lex.lt_def, hj', hidx] at hj; cases hj
      let ψ' := (L.lhomWithConstantsMap (Set.inclusion hsub)).onFormula ψ
      rw [show (seq ∘ distalCutEmbed) idx = a n by
        simp only [Function.comp_apply, distalCutEmbed_def, seq, hidx, ofLex_toLex] ]
      simpa [ψ'] using ha_real n ψ' ((Formula.toAmbient_onFormula_inclusion hsub ψ).symm ▸ hψ)
    · have hsub : A_im ∪ Set.range b'' ∪
          { m' : M'' | ∃ j < idx, ∃ i : α, (seq ∘ distalCutEmbed) j i = m' } ⊆
          B_cut ∪ { m' : M'' | ∃ k < m, ∃ i : α, g k i = m' } := by
        rintro z (hz | ⟨j, hj, i, rfl⟩)
        · exact Or.inl (Or.inl (Or.inl hz))
        · rcases hj' : ofLex j with n | k
          · exact Or.inl (Or.inl (Or.inr ⟨n, i, by
              simp only [Function.comp_apply, distalCutEmbed_def, seq, hj', ofLex_toLex]⟩))
          · rw [Sum.Lex.lt_def, hj', hidx] at hj; cases hj with | inr hlt =>
              exact Or.inr ⟨k, hlt, i, by
                simp only [Function.comp_apply, distalCutEmbed_def, seq, hj', ofLex_toLex]⟩
      let ψ' := (L.lhomWithConstantsMap (Set.inclusion hsub)).onFormula ψ
      rw [show (seq ∘ distalCutEmbed) idx = g m by
        simp only [Function.comp_apply, distalCutEmbed_def, seq, hidx, ofLex_toLex] ]
      simpa [ψ'] using hg m ψ' ((Formula.toAmbient_onFormula_inclusion hsub ψ).symm ▸ hψ)
  exact ⟨seq, rfl, rfl,
    (hMorley0.isIndiscernibleSeq hpG_inv subset_rfl).mono_params (Set.empty_subset _),
    (hMorleyB.isIndiscernibleSeq hpG_inv Set.subset_union_left).mono_params Set.subset_union_right⟩

private theorem card_filter_lt_strictAnti {F₂ : Finset ℕ} {n₁ n₂ : ℕ}
    (hn₁ : n₁ ∈ F₂) (hlt : n₂ < n₁) :
    (F₂.filter (fun m ↦ n₁ < m)).card < (F₂.filter (fun m ↦ n₂ < m)).card :=
  Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun m hm ↦ by
    rw [Finset.mem_filter] at hm ⊢; exact ⟨hm.1, hlt.trans hm.2⟩).mpr
    ⟨n₁, Finset.mem_filter.mpr ⟨hn₁, hlt⟩, by simp⟩)

private theorem realize_subst_con_sentence {L : Language.{u, v}} {J γ : Type*}
    {N : Type*} [sJ : L[[J]].Structure N] (ψ : L.Formula γ) (idx : γ → J) :
    let _ : L.Structure N := (L.lhomWithConstants J).reduct N
    let v : J → N := fun j ↦ @Structure.funMap L[[J]] N sJ 0 (Sum.inr j) Fin.elim0
    @Sentence.Realize L[[J]] N sJ
      (((L.lhomWithConstants J).onFormula ψ).subst
        (fun x ↦ (L.con (idx x)).term : γ → L[[J]].Term Empty)) ↔
      @Formula.Realize L N ((L.lhomWithConstants J).reduct N) γ ψ (v ∘ idx) := by
  let _ : L.Structure N := (L.lhomWithConstants J).reduct N
  have _ : (L.lhomWithConstants J).IsExpansionOn N :=
    LHom.isExpansionOn_reduct (L.lhomWithConstants J) N
  change Formula.Realize (((L.lhomWithConstants J).onFormula ψ).subst
      (fun x ↦ (L.con (idx x)).term : γ → L[[J]].Term Empty)) default ↔ _
  rw [Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize,
    LHom.realize_onFormula (L.lhomWithConstants J) ψ]
  refine Eq.to_iff (congrArg (@Formula.Realize L N ((L.lhomWithConstants J).reduct N) γ ψ) ?_)
  ext x
  exact congrArg (@Structure.funMap L[[J]] N sJ 0 (Sum.inr (idx x))) (Subsingleton.elim _ _)

private theorem exists_compactness_cut_model
    {L : Language.{u, v}} {M : Type w} {M'' : Type w''}
    [L.Structure M] [L.Structure M''] [Nonempty M'']
    (heq_M'' : L.ElementarilyEquivalent M M'')
    {α : Type u₁} {d : ℕ} (φ : L.Formula (α ⊕ Fin d)) (b'' : Fin d → M'')
    (seq : ((ℕ ⊕ₗ Unit) ⊕ₗ ℕ) → α → M'')
    (hind0 : L.IsIndiscernibleSeq (∅ : Set M'') seq)
    (hindB : L.IsIndiscernibleSeq (Set.range b'') (seq ∘ distalCutEmbed))
    (hpos : φ.Realize (Sum.elim (seq (toLex (Sum.inl (toLex (Sum.inl 0))))) b''))
    (hneg : ¬ φ.Realize (Sum.elim (seq (toLex (Sum.inl (toLex (Sum.inr ()))))) b'')) :
    let I := (ULift.{w} ℕ ⊕ₗ Unit) ⊕ₗ ULift.{w} ℕᵒᵈ
    let J := Fin d ⊕ (I × α)
    ∃ (N : Type (max u v w u₁)) (_ : L.Structure N) (_ : Nonempty N) (v : J → N),
      L.ElementarilyEquivalent M N ∧
      (∀ (n : ℕ) (f g : Fin n → I), StrictMono f → StrictMono g →
        ∀ ψ : L.Formula (Fin n × α),
          ψ.Realize (fun p ↦ v (Sum.inr (f p.1, p.2))) ↔
          ψ.Realize (fun p ↦ v (Sum.inr (g p.1, p.2)))) ∧
      (∀ (n : ℕ) (f g : Fin n → (ULift.{w} ℕ ⊕ₗ ULift.{w} ℕᵒᵈ)), StrictMono f → StrictMono g →
        ∀ ψ : L.Formula (Fin d ⊕ (Fin n × α)),
          ψ.Realize (Sum.elim (fun k ↦ v (Sum.inl k))
            (fun p ↦ v (Sum.inr (distalCutEmbed (f p.1), p.2)))) ↔
          ψ.Realize (Sum.elim (fun k ↦ v (Sum.inl k))
            (fun p ↦ v (Sum.inr (distalCutEmbed (g p.1), p.2))))) ∧
      φ.Realize (Sum.elim (fun x ↦ v (Sum.inr (toLex (Sum.inl (toLex (Sum.inl ⟨0⟩))), x)))
        (fun k ↦ v (Sum.inl k))) ∧
      ¬ φ.Realize (Sum.elim (fun x ↦ v (Sum.inr (toLex (Sum.inl (toLex (Sum.inr ()))), x)))
        (fun k ↦ v (Sum.inl k))) := by
  classical
  let I₁ := ULift.{w} ℕ; let I₂ := ULift.{w} ℕᵒᵈ
  let I := (I₁ ⊕ₗ Unit) ⊕ₗ I₂; let J := Fin d ⊕ (I × α)
  let mkSent {γ : Type u₁} (ψ : L.Formula γ) (idx : γ → J) : L[[J]].Sentence :=
    ((L.lhomWithConstants J).onFormula ψ).subst
      (fun x ↦ (L.con (idx x)).term : γ → L[[J]].Term Empty)
  let ind0Sent {n : ℕ} (f g : Fin n → I) (ψ : L.Formula (Fin n × α)) : L[[J]].Sentence :=
    (mkSent ψ (fun p : Fin n × α ↦ Sum.inr (f p.1, p.2))) ⇔
      (mkSent ψ (fun p : Fin n × α ↦ Sum.inr (g p.1, p.2)))
  let indBSent {n : ℕ} (f g : Fin n → (I₁ ⊕ₗ I₂)) (ψ : L.Formula (Fin d ⊕ (Fin n × α))) :
      L[[J]].Sentence :=
    (mkSent ψ (Sum.elim Sum.inl fun p : Fin n × α ↦ Sum.inr (distalCutEmbed (f p.1), p.2))) ⇔
      (mkSent ψ (Sum.elim Sum.inl fun p : Fin n × α ↦ Sum.inr (distalCutEmbed (g p.1), p.2)))
  let posSent : L[[J]].Sentence :=
    mkSent φ (Sum.elim (fun x ↦ Sum.inr (toLex (Sum.inl (toLex (Sum.inl ⟨0⟩))), x)) Sum.inl)
  let negSent : L[[J]].Sentence :=
    ∼(mkSent φ (Sum.elim (fun x ↦ Sum.inr (toLex (Sum.inl (toLex (Sum.inr ()))), x)) Sum.inl))
  let S_ind0 : L[[J]].Theory := { σ | ∃ (n : ℕ) (f g : Fin n → I), StrictMono f ∧ StrictMono g ∧
      ∃ ψ : L.Formula (Fin n × α), σ = ind0Sent f g ψ }
  let S_indB : L[[J]].Theory := { σ | ∃ (n : ℕ) (f g : Fin n → (I₁ ⊕ₗ I₂)),
      StrictMono f ∧ StrictMono g ∧ ∃ ψ : L.Formula (Fin d ⊕ (Fin n × α)), σ = indBSent f g ψ }
  let T_J : L[[J]].Theory :=
    (L.lhomWithConstants J).onTheory (L.completeTheory M) ∪ S_ind0 ∪ S_indB ∪ {posSent, negSent}
  have hsat : T_J.IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]; intro Δ hΔ
    let extI (z : I) : Finset ℕ := match ofLex z with
      | Sum.inl _ => ∅ | Sum.inr k => {OrderDual.ofDual k.down}
    let extC (z : I₁ ⊕ₗ I₂) : Finset ℕ := match ofLex z with
      | Sum.inl _ => ∅ | Sum.inr k => {OrderDual.ofDual k.down}
    let extSent (σ : L[[J]].Sentence) : Finset ℕ :=
      (if h : σ ∈ S_ind0 then
        Finset.univ.biUnion fun r : Fin (Classical.choose h) ↦
          extI (Classical.choose (Classical.choose_spec h) r) ∪
          extI (Classical.choose (Classical.choose_spec (Classical.choose_spec h)) r) else ∅) ∪
      (if h : σ ∈ S_indB then
        Finset.univ.biUnion fun r : Fin (Classical.choose h) ↦
          extC (Classical.choose (Classical.choose_spec h) r) ∪
          extC (Classical.choose (Classical.choose_spec (Classical.choose_spec h)) r) else ∅)
    let F₂ : Finset ℕ := Δ.biUnion extSent
    let η (z : I) : ((ℕ ⊕ₗ Unit) ⊕ₗ ℕ) := match ofLex z with
      | Sum.inl y => match ofLex y with
        | Sum.inl n => toLex (Sum.inl (toLex (Sum.inl n.down)))
        | Sum.inr () => toLex (Sum.inl (toLex (Sum.inr ())))
      | Sum.inr k => toLex (Sum.inr ((F₂.filter (fun m ↦ OrderDual.ofDual k.down < m)).card))
    let η_cut (z : I₁ ⊕ₗ I₂) : (ℕ ⊕ₗ ℕ) := match ofLex z with
      | Sum.inl n => toLex (Sum.inl n.down)
      | Sum.inr k => toLex (Sum.inr ((F₂.filter (fun m ↦ OrderDual.ofDual k.down < m)).card))
    have hη_cut : ∀ z : I₁ ⊕ₗ I₂, η (distalCutEmbed z) = distalCutEmbed (η_cut z) := fun z ↦ by
      rcases hz : ofLex z with n | k <;> simp only [distalCutEmbed_def, η, η_cut, hz, ofLex_toLex]
    have hη_mono : ∀ {n : ℕ} {f : Fin n → I}, StrictMono f →
        (∀ r : Fin n, extI (f r) ⊆ F₂) → StrictMono (η ∘ f) := by
      intro n f hf hsub r₁ r₂ hr
      have hlt := hf hr; dsimp only [Function.comp_apply, η]
      rcases h1 : ofLex (f r₁) with y₁ | k₁ <;> rcases h2 : ofLex (f r₂) with y₂ | k₂ <;>
        rw [Sum.Lex.lt_def, h1, h2] at hlt <;> dsimp only
      · rcases hy1 : ofLex y₁ with n₁ | ⟨⟩ <;> rcases hy2 : ofLex y₂ with n₂ | ⟨⟩ <;> dsimp only
        · cases hlt with | inl h =>
            rw [Sum.Lex.lt_def, hy1, hy2] at h
            cases h with | inl h' =>
              exact Sum.Lex.inl (Sum.Lex.inl h')
        · exact Sum.Lex.inl (Sum.Lex.inl_lt_inr _ _)
        · cases hlt with | inl h => rw [Sum.Lex.lt_def, hy1, hy2] at h; cases h
        · cases hlt with | inl h => rw [Sum.Lex.lt_def, hy1, hy2] at h; cases h with
            | inr h' => exact (lt_irrefl () h').elim
      · cases ofLex y₁ <;> dsimp only <;> exact Sum.Lex.inl_lt_inr _ _
      · cases hlt
      · cases hlt with | inr h =>
          exact Sum.Lex.inr (card_filter_lt_strictAnti (hsub r₁ (by simp [extI, h1])) h)
    have hη_cut_mono : ∀ {n : ℕ} {f : Fin n → (I₁ ⊕ₗ I₂)}, StrictMono f →
        (∀ r : Fin n, extC (f r) ⊆ F₂) → StrictMono (η_cut ∘ f) := by
      intro n f hf hsub r₁ r₂ hr
      have hlt := hf hr; dsimp only [Function.comp_apply, η_cut]
      rcases h1 : ofLex (f r₁) with n₁ | k₁ <;> rcases h2 : ofLex (f r₂) with n₂ | k₂ <;>
        rw [Sum.Lex.lt_def, h1, h2] at hlt <;> dsimp only
      · cases hlt with | inl h => exact Sum.Lex.inl h
      · exact Sum.Lex.inl_lt_inr _ _
      · cases hlt
      · cases hlt with | inr h =>
          exact Sum.Lex.inr (card_filter_lt_strictAnti (hsub r₁ (by simp [extC, h1])) h)
    let interp : J → M'' := Sum.elim b'' (fun q ↦ seq (η q.1) q.2)
    let instC : (constantsOn J).Structure M'' := constantsOn.structure interp
    let instM'' : L[[J]].Structure M'' := @Language.withConstantsStructure L M'' _ J instC
    have hexp : @LHom.IsExpansionOn L L[[J]] (L.lhomWithConstants J) M'' _ instM'' :=
      @Language.withConstants_expansion L M'' _ J instC
    have hmk : ∀ {γ : Type u₁} (ψ : L.Formula γ) (idx : γ → J),
        @Sentence.Realize L[[J]] M'' instM'' (mkSent ψ idx) ↔ ψ.Realize (interp ∘ idx) := by
      intro γ ψ idx
      have hval : (fun j : J ↦ @Structure.funMap L[[J]] M'' instM'' 0 (Sum.inr j) Fin.elim0) =
          interp := funext fun j ↦ rfl
      have h := @realize_subst_con_sentence L J γ M'' instM'' ψ idx
      dsimp only at h
      rw [hval] at h
      exact h
    have hmod : @Theory.Model L[[J]] M'' instM'' (Δ : L[[J]].Theory) := ⟨fun σ hσ ↦ by
      rcases hΔ hσ with ((⟨τ, hτ, rfl⟩ | h0) | hB) | (rfl | rfl)
      · exact (@LHom.realize_onSentence L L[[J]] M'' _ instM'' (L.lhomWithConstants J) hexp τ).mpr
          ((heq_M''.realize_sentence τ).mp hτ)
      · let n := Classical.choose h0; let f := Classical.choose (Classical.choose_spec h0)
        let g := Classical.choose (Classical.choose_spec (Classical.choose_spec h0))
        obtain ⟨hf, hg, ψ, hσ_eq⟩ :=
          Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h0))
        have hsub_f : ∀ r : Fin n, extI (f r) ⊆ F₂ := fun r z hz ↦ Finset.mem_biUnion.mpr
          ⟨σ, hσ, Finset.mem_union_left _ (by
            rw [dite_eq_left h0]
            exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_union_left _ hz⟩)⟩
        have hsub_g : ∀ r : Fin n, extI (g r) ⊆ F₂ := fun r z hz ↦ Finset.mem_biUnion.mpr
          ⟨σ, hσ, Finset.mem_union_left _ (by
            rw [dite_eq_left h0]
            exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_union_right _ hz⟩)⟩
        rw [hσ_eq, @Sentence.realize_iff L[[J]] M'' instM'', hmk, hmk]
        simpa [interp, Function.comp_def] using (isIndiscernibleSeq_iff.mp hind0) n (η ∘ f) (η ∘ g)
          (hη_mono hf hsub_f) (hη_mono hg hsub_g) ((L.lhomWithConstants (∅ : Set M'')).onFormula ψ)
      · let n := Classical.choose hB; let f := Classical.choose (Classical.choose_spec hB)
        let g := Classical.choose (Classical.choose_spec (Classical.choose_spec hB))
        obtain ⟨hf, hg, ψ, hσ_eq⟩ :=
          Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hB))
        have hsub_f : ∀ r : Fin n, extC (f r) ⊆ F₂ := fun r z hz ↦ Finset.mem_biUnion.mpr
          ⟨σ, hσ, Finset.mem_union_right _ (by
            rw [dite_eq_left hB]
            exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_union_left _ hz⟩)⟩
        have hsub_g : ∀ r : Fin n, extC (g r) ⊆ F₂ := fun r z hz ↦ Finset.mem_biUnion.mpr
          ⟨σ, hσ, Finset.mem_union_right _ (by
            rw [dite_eq_left hB]
            exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_union_right _ hz⟩)⟩
        rw [hσ_eq, @Sentence.realize_iff L[[J]] M'' instM'', hmk, hmk]
        let ψB : L[[Set.range b'']].Formula (Fin n × α) :=
          ((L.lhomWithConstants (Set.range b'')).onFormula ψ).subst
            (Sum.elim (fun k ↦ (L.con (⟨b'' k, ⟨k, rfl⟩⟩ : Set.range b'')).term) Term.var)
        have hψB : ∀ w : Fin n × α → M'', ψB.Realize w ↔ ψ.Realize (Sum.elim b'' w) := fun w ↦ by
          rw [Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize,
            LHom.realize_onFormula]
          refine Eq.to_iff (congrArg ψ.Realize ?_); ext (_ | _) <;> simp
        have h1 := (isIndiscernibleSeq_iff.mp hindB) n (η_cut ∘ f) (η_cut ∘ g)
          (hη_cut_mono hf hsub_f) (hη_cut_mono hg hsub_g) ψB
        rw [hψB, hψB] at h1
        have heq_s : ∀ h : Fin n → (I₁ ⊕ₗ I₂), interp ∘ Sum.elim Sum.inl (fun p : Fin n × α ↦
            Sum.inr (distalCutEmbed (h p.1), p.2)) = Sum.elim b'' (fun p : Fin n × α ↦
            (seq ∘ distalCutEmbed) ((η_cut ∘ h) p.1) p.2) := fun h ↦ by
          ext (k | p)
          · rfl
          · simp [interp, hη_cut]
        rw [heq_s f, heq_s g]; exact h1
      · rw [hmk]
        have heq_p : interp ∘ Sum.elim
            (fun x ↦ Sum.inr (toLex (Sum.inl (toLex (Sum.inl (ULift.up 0)))), x)) Sum.inl =
            Sum.elim (seq (toLex (Sum.inl (toLex (Sum.inl 0))))) b'' := by
          ext (_ | _) <;> rfl
        rw [heq_p]; exact hpos
      · rw [@Sentence.realize_not L[[J]] M'' instM'', hmk]
        have heq_n : interp ∘ Sum.elim
            (fun x ↦ Sum.inr (toLex (Sum.inl (toLex (Sum.inr ()))), x)) Sum.inl =
            Sum.elim (seq (toLex (Sum.inl (toLex (Sum.inr ()))))) b'' := by
          ext (_ | _) <;> rfl
        rw [heq_n]; exact hneg⟩
    exact @Theory.Model.isSatisfiable L[[J]] (Δ : L[[J]].Theory) M'' inferInstance instM'' hmod
  obtain ⟨N⟩ := hsat
  let _ : L.Structure N := (L.lhomWithConstants J).reduct N
  have hexpN : (L.lhomWithConstants J).IsExpansionOn N :=
    LHom.isExpansionOn_reduct (L.lhomWithConstants J) N
  let v : J → N := fun j ↦ @Structure.funMap L[[J]] N inferInstance 0 (Sum.inr j) Fin.elim0
  have hN_T : N ⊨ T_J := N.is_model
  have hmk_N : ∀ {γ : Type u₁} (ψ : L.Formula γ) (idx : γ → J),
      N ⊨ mkSent ψ idx ↔ ψ.Realize (v ∘ idx) :=
    fun {γ} ψ idx ↦ @realize_subst_con_sentence L J γ N inferInstance ψ idx
  have heq_N : L.ElementarilyEquivalent M N := by
    rw [ElementarilyEquivalent]; ext τ; simp only [mem_completeTheory]
    refine ⟨fun hτ ↦ (@LHom.realize_onSentence L L[[J]] N _ inferInstance
        (L.lhomWithConstants J) hexpN τ).mp
      (hN_T.realize_of_mem _ (Set.mem_union_left _ (Set.mem_union_left _
        (Set.mem_union_left _ ⟨τ, hτ, rfl⟩)))), fun hτ ↦ ?_⟩
    by_contra hnot
    exact (@Sentence.realize_not L N _ τ).mp
      ((@LHom.realize_onSentence L L[[J]] N _ inferInstance
        (L.lhomWithConstants J) hexpN (∼τ)).mp
      (hN_T.realize_of_mem _ (Set.mem_union_left _ (Set.mem_union_left _
        (Set.mem_union_left _ ⟨∼τ, (@Sentence.realize_not L M _ τ).mpr hnot, rfl⟩))))) hτ
  refine ⟨N, (L.lhomWithConstants J).reduct N, inferInstance, v, heq_N,
    fun n f g hf hg ψ ↦ ?_, fun n f g hf hg ψ ↦ ?_, ?_, ?_⟩
  · have h1 := hN_T.realize_of_mem _ (Set.mem_union_left _ (Set.mem_union_left _
      (Set.mem_union_right _ ⟨n, f, g, hf, hg, ψ, rfl⟩)))
    rwa [Sentence.realize_iff, hmk_N, hmk_N] at h1
  · have h1 := hN_T.realize_of_mem _ (Set.mem_union_left _
      (Set.mem_union_right _ ⟨n, f, g, hf, hg, ψ, rfl⟩))
    rw [Sentence.realize_iff, hmk_N, hmk_N] at h1
    have heq_s : ∀ h : Fin n → (I₁ ⊕ₗ I₂), v ∘ Sum.elim Sum.inl (fun p : Fin n × α ↦
        Sum.inr (distalCutEmbed (h p.1), p.2)) = Sum.elim (fun k ↦ v (Sum.inl k))
        (fun p : Fin n × α ↦ v (Sum.inr (distalCutEmbed (h p.1), p.2))) := fun _ ↦ by
      ext (_ | _) <;> rfl
    simpa [heq_s f, heq_s g] using h1
  · have h1 := hN_T.realize_of_mem _ (Set.mem_union_right _ (Or.inl rfl))
    rw [hmk_N] at h1
    have heq_p : v ∘ Sum.elim
        (fun x ↦ Sum.inr (toLex (Sum.inl (toLex (Sum.inl (ULift.up 0)))), x)) Sum.inl =
        Sum.elim (fun x ↦ v (Sum.inr (toLex (Sum.inl (toLex (Sum.inl (ULift.up 0)))), x)))
          (fun k ↦ v (Sum.inl k)) := by ext (_ | _) <;> rfl
    rwa [heq_p] at h1
  · have h1 := hN_T.realize_of_mem _ (Set.mem_union_right _ (Or.inr rfl))
    rw [Sentence.realize_not, hmk_N] at h1
    have heq_n : v ∘ Sum.elim
        (fun x ↦ Sum.inr (toLex (Sum.inl (toLex (Sum.inr ()))), x)) Sum.inl =
        Sum.elim (fun x ↦ v (Sum.inr (toLex (Sum.inl (toLex (Sum.inr ()))), x)))
          (fun k ↦ v (Sum.inl k)) := by ext (_ | _) <;> rfl
    rwa [heq_n] at h1

/-- **Strong Honest Definitions in Distal Structures** (Chernikov–Simon 2013, Prop. 19;
Simon 2015, Thm. 9.19): in a `κ`-saturated distal `L`-structure `M` (`ℵ₀ < κ`), given any
expansion `ι : L →ᴸ L'`, any unary `L'`-formula `φP : L'.Formula Unit`, a `(max ℵ₀ #M)^+`-saturated
`L'`-elementary extension `e₁ : M ↪ₑ[L'] M'` with `N' = { x : M' | φP.Realize (fun _ ↦ x) }`, a
finite tuple type `α`, a formula `φ : L.Formula (α ⊕ Fin d)`, and parameters `b : Fin d → M`, there
exists an `L[[N']]`-formula `θ(x)` separating `φ(A, b)` from `¬φ(M', e₁(b))`, where
`A = { m : M | φP.Realize (fun _ ↦ m) }`. -/
theorem exists_strongHonestDef_of_isDistalIn
    {L L' : Language.{u, v}} {M : Type w}
    [Language.Structure L M] [Language.Structure L' M] [Nonempty M]
    (ι : L →ᴸ L') [ι.IsExpansionOn M]
    {κ : Cardinal.{w}} (hκ : ℵ₀ < κ) (hM : L.IsTypeSaturated M κ)
    (hdist : L.IsDistalIn M) (φP : L'.Formula Unit)
    {M' : Type (max u v w)} [Language.Structure L' M']
    [Language.Structure L M'] [ι.IsExpansionOn M']
    (e₁ : M ↪ₑ[L'] M')
    (hM' : L'.IsLambdaSaturated M'
      (Order.succ (max ℵ₀ (Cardinal.lift.{max u v} #M))))
    {α : Type u₁} [Finite α] {d : ℕ}
    (φ : L.Formula (α ⊕ Fin d)) (b : Fin d → M) :
    ∃ θ : L[[{ x : M' | φP.Realize (fun _ ↦ x) }]].Formula α,
      (∀ a : α → M, (∀ i, φP.Realize (fun _ ↦ a i)) →
        φ.Realize (Sum.elim a b) → θ.Realize (e₁ ∘ a)) ∧
      (∀ x : α → M', θ.Realize x → φ.Realize (Sum.elim x (e₁ ∘ b))) := by
  classical
  let A : Set M := { m : M | φP.Realize (fun _ ↦ m) }
  let N' : Set M' := { x : M' | φP.Realize (fun _ ↦ x) }
  let e₁_L : M ↪ₑ[L] M' := e₁.reduct ι
  rcases isEmpty_or_nonempty α with hα | hα
  · by_cases hφ : φ.Realize (Sum.elim isEmptyElim b)
    · refine ⟨⊤, fun _ _ _ ↦ Formula.realize_top.mpr trivial, fun x _ ↦ ?_⟩
      have hsum : Sum.elim x (e₁ ∘ b) = e₁_L ∘ Sum.elim isEmptyElim b := by
        ext (i | j)
        · exact isEmptyElim i
        · rfl
      rw [hsum]; exact (e₁_L.map_formula φ (Sum.elim isEmptyElim b)).mpr hφ
    · exact ⟨⊥, fun a _ ha ↦ False.elim (hφ (Subsingleton.elim isEmptyElim a ▸ ha)),
        fun _ h ↦ False.elim (Formula.realize_bot.mp h)⟩
  by_contra hno
  have _ : Nonempty M' := e₁_L.nonempty_iff.mpr inferInstance
  obtain ⟨𝒰, hS_pos, hℱ⟩ := exists_ultrafilter_of_not_strongHonestDef ι φP e₁ φ b hno
  let κ₂ : Cardinal.{max u v w} := Order.succ (max ℵ₀ #M')
  have hκ₂ : ℵ₀ < κ₂ := (le_max_left _ _).trans_lt (Order.lt_succ _)
  obtain ⟨M'', sM'', e₂, hM''_lam⟩ := L.exists_elementaryEmbedding_isLambdaSaturated M' κ₂
  have _ : Nonempty M'' := e₂.nonempty_iff.mpr inferInstance
  have hM'' : L.IsTypeSaturated M'' κ₂ := hM''_lam.isTypeSaturated
  let pG := ultrafilterCoheir 𝒰 e₂
  have hA_𝒰 : { a' : α → M' | ∀ i, a' i ∈ e₁ '' A } ∈ 𝒰 :=
    Filter.mem_of_superset hS_pos fun _ h ↦ h.1
  have hpG_inv : pG.IsInvariantOver (e₂ '' (e₁ '' A)) :=
    (isCoheirOver_ultrafilterCoheir 𝒰 e₂ hA_𝒰).isInvariantOver
  obtain ⟨a, ha_N', ha_real⟩ := exists_seq_in_unaryPredSet ι φP e₁ hM' e₂ b 𝒰 hA_𝒰
  have hN'_card : #(e₂ '' N') < κ₂ :=
    (Cardinal.mk_image_le.trans (Cardinal.mk_subtype_le _)).trans_lt
      ((le_max_right _ _).trans_lt (Order.lt_succ _))
  obtain ⟨c, hc_notφ, hc_real⟩ := exists_cut_realization e₂ hκ₂ hM'' N' hN'_card φ (e₁ ∘ b) 𝒰 hℱ
  have hA_im_sub : e₂ '' (e₁ '' A) ⊆ e₂ '' N' :=
    Set.image_mono fun y ⟨m, hm, hm_eq⟩ ↦ hm_eq ▸ (e₁.map_formula φP (fun _ : Unit ↦ m)).mpr hm
  have ha_real' : ∀ (n : ℕ) (ψ : L[[(e₂ '' (e₁ '' A) ∪ Set.range (e₂ ∘ (e₁ ∘ b)) ∪
      { m : M'' | ∃ k < n, ∃ i : α, e₂ (a k i) = m } : Set M'')]].Formula α),
      Formula.equivSentence ψ.toAmbient ∈ pG → ψ.Realize (e₂ ∘ a n) := fun n ψ hψ ↦ by
    have hsub : e₂ '' (e₁ '' A) ∪ Set.range (e₂ ∘ (e₁ ∘ b)) ∪
        { m : M'' | ∃ k < n, ∃ i : α, e₂ (a k i) = m } ⊆
        e₂ '' (e₁ '' A ∪ Set.range (e₁ ∘ b) ∪ { m : M' | ∃ k < n, ∃ i : α, a k i = m }) := by
      rintro z ((⟨y, hy, rfl⟩ | ⟨k, rfl⟩) | ⟨k, hk, i, rfl⟩)
      · exact ⟨y, Or.inl (Or.inl hy), rfl⟩
      · exact ⟨e₁ (b k), Or.inl (Or.inr ⟨k, rfl⟩), rfl⟩
      · exact ⟨a k i, Or.inr ⟨k, hk, i, rfl⟩, rfl⟩
    let ψ' := (L.lhomWithConstantsMap (Set.inclusion hsub)).onFormula ψ
    simpa [ψ'] using ha_real n ψ' ((Formula.toAmbient_onFormula_inclusion hsub ψ).symm ▸ hψ)
  obtain ⟨seq, hseq0, hseqc, hind0_M'', hindB_M''⟩ := exists_morley_combined hκ₂ hM'' hA_im_sub
    ((Cardinal.mk_le_mk_of_subset hA_im_sub).trans_lt hN'_card) (e₂ ∘ (e₁ ∘ b)) pG hpG_inv
    (fun n ↦ e₂ ∘ a n) (fun n i ↦ ⟨a n i, ha_N' n i, rfl⟩) ha_real' c hc_real
  have hpos_M'' : φ.Realize (Sum.elim (seq (toLex (Sum.inl (toLex (Sum.inl 0)))))
      (e₂ ∘ (e₁ ∘ b))) := by
    rw [hseq0]
    let B₀ : Set M'' := e₂ '' (e₁ '' A) ∪ Set.range (e₂ ∘ (e₁ ∘ b)) ∪
      { m : M'' | ∃ k < 0, ∃ i : α, e₂ (a k i) = m }
    let φ_B₀ : L[[B₀]].Formula α := ((L.lhomWithConstants B₀).onFormula φ).subst
      (Sum.elim Term.var fun j ↦ (L.con (⟨e₂ (e₁ (b j)), Or.inl (Or.inr ⟨j, rfl⟩)⟩ : B₀)).term)
    have hφ_B₀ : ∀ x : α → M'', φ_B₀.Realize x ↔ φ.Realize (Sum.elim x (e₂ ∘ (e₁ ∘ b))) :=
      fun x ↦ by
        rw [Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize,
          LHom.realize_onFormula]
        refine Eq.to_iff (congrArg φ.Realize ?_); ext (_ | _) <;> simp
    refine (hφ_B₀ (e₂ ∘ a 0)).mp (ha_real' 0 φ_B₀ ((formula_mem_ultrafilterCoheir_iff 𝒰 e₂ _).mpr
      (Filter.mem_of_superset hS_pos fun a' ha' ↦ ?_)))
    change φ_B₀.toAmbient.Realize (e₂ ∘ a')
    rw [Formula.realize_toAmbient, hφ_B₀]
    have hsum : Sum.elim (e₂ ∘ a') (e₂ ∘ (e₁ ∘ b)) = e₂ ∘ Sum.elim a' (e₁ ∘ b) := by
      ext (_ | _) <;> rfl
    rw [hsum]; exact (e₂.map_formula φ (Sum.elim a' (e₁ ∘ b))).mpr ha'.2
  obtain ⟨N, sN, hN_ne, v, heq_N, hv_ind0, hv_indB, hv_pos, hv_neg⟩ :=
    exists_compactness_cut_model (e₂.comp e₁_L).elementarilyEquivalent φ (e₂ ∘ (e₁ ∘ b)) seq
      hind0_M'' hindB_M'' hpos_M'' (by rwa [hseqc])
  let I₁ := ULift.{w} ℕ; let I₂ := ULift.{w} ℕᵒᵈ
  let I := (I₁ ⊕ₗ Unit) ⊕ₗ I₂; let J := Fin d ⊕ (I × α)
  have _ : Countable I₁ := Equiv.ulift.injective.countable
  have _ : Countable I₂ := (Equiv.ulift.trans OrderDual.ofDual).injective.countable
  have _ : Countable (I₁ ⊕ₗ Unit) := ofLex.injective.countable
  have _ : Countable I := ofLex.injective.countable
  obtain ⟨u, hu⟩ := hM.exists_realize_countable hκ.le heq_N v
  obtain ⟨m, ⟨eα⟩⟩ := Finite.exists_equiv_fin α
  let b_M (k : Fin d) : M := u (Sum.inl k)
  let a_M (i : I) (r : Fin m) : M := u (Sum.inr (i, eα.symm r))
  have hind0_M : L.IsIndiscernibleSeq (∅ : Set M) a_M := fun n f g hf hg χ ↦ by
    let ψ : L.Formula (Fin n × α) := Formula.relabel
      (Sum.elim (fun x : ↥(∅ : Set M) ↦ x.2.elim) fun p : Fin n × Fin m ↦ (p.1, eα.symm p.2))
      (BoundedFormula.constantsVarsEquiv χ)
    have hψ : ∀ h : Fin n → I, χ.Realize (fun p ↦ a_M (h p.1) p.2) ↔
        (ψ.relabel (fun p ↦ Sum.inr (h p.1, p.2))).Realize u := fun h ↦ by
      rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv, Formula.realize_relabel,
        Formula.realize_relabel]
      refine Eq.to_iff (congrArg (Formula.Realize (BoundedFormula.constantsVarsEquiv χ)) ?_)
      ext (x | p)
      · exact x.2.elim
      · rfl
    rw [hψ f, hψ g, hu, hu]
    exact Formula.realize_relabel.trans ((hv_ind0 n f g hf hg ψ).trans Formula.realize_relabel.symm)
  have hindB_M : L.IsIndiscernibleSeq (Set.range b_M) (a_M ∘ distalCutEmbed) :=
    fun n f g hf hg χ ↦ by
      let ψ : L.Formula (Fin d ⊕ (Fin n × α)) := Formula.relabel
        (Sum.elim (fun x : ↥(Set.range b_M) ↦ Sum.inl (Classical.choose x.2))
          fun p : Fin n × Fin m ↦ Sum.inr (p.1, eα.symm p.2))
        (BoundedFormula.constantsVarsEquiv χ)
      have hψ : ∀ h : Fin n → (I₁ ⊕ₗ I₂), χ.Realize (fun p ↦ (a_M ∘ distalCutEmbed) (h p.1) p.2) ↔
          (ψ.relabel (Sum.elim Sum.inl fun p ↦ Sum.inr (distalCutEmbed (h p.1), p.2))).Realize u :=
        fun h ↦ by
          rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv, Formula.realize_relabel,
            Formula.realize_relabel]
          refine Eq.to_iff (congrArg (Formula.Realize (BoundedFormula.constantsVarsEquiv χ)) ?_)
          ext (x | p)
          · exact (Classical.choose_spec x.2).symm
          · rfl
      rw [hψ f, hψ g, hu, hu]
      have hcomp_v : ∀ h : Fin n → (I₁ ⊕ₗ I₂),
          v ∘ Sum.elim Sum.inl (fun p : Fin n × α ↦ Sum.inr (distalCutEmbed (h p.1), p.2)) =
          Sum.elim (fun k ↦ v (Sum.inl k))
            (fun p : Fin n × α ↦ v (Sum.inr (distalCutEmbed (h p.1), p.2))) := fun _ ↦ by
        ext (_ | _) <;> rfl
      refine Formula.realize_relabel.trans (Iff.trans ?_ Formula.realize_relabel.symm)
      rw [hcomp_v f, hcomp_v g]
      exact hv_indB n f g hf hg ψ
  have hI₁_noMax : NoMaxOrder I₁ := ⟨fun ⟨n⟩ ↦ ⟨⟨n + 1⟩, Nat.lt_succ_self n⟩⟩
  have hI₁_ne : Nonempty I₁ := ⟨⟨0⟩⟩
  have hI₂_noMin : NoMinOrder I₂ :=
    ⟨fun ⟨k⟩ ↦ ⟨⟨OrderDual.toDual (OrderDual.ofDual k + 1)⟩, Nat.lt_succ_self _⟩⟩
  have hI₂_ne : Nonempty I₂ := ⟨⟨OrderDual.toDual 0⟩⟩
  have hind_full : L.IsIndiscernibleSeq (Set.range b_M) a_M :=
    @hdist m I₁ I₂ inferInstance hI₁_noMax hI₁_ne inferInstance hI₂_noMin hI₂_ne
      (Set.range b_M) a_M hind0_M hindB_M
  let φ_B : L[[Set.range b_M]].Formula (Fin m) :=
    ((L.lhomWithConstants (Set.range b_M)).onFormula (φ.relabel (Sum.map eα id))).subst
      (Sum.elim Term.var fun k ↦ (L.con (⟨b_M k, ⟨k, rfl⟩⟩ : Set.range b_M)).term)
  have hφ_B : ∀ i : I, φ_B.Realize (a_M i) ↔
      (φ.relabel (Sum.elim (fun x ↦ Sum.inr (i, x)) Sum.inl)).Realize u := fun i ↦ by
    rw [Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize,
      LHom.realize_onFormula, Formula.realize_relabel, Formula.realize_relabel]
    refine Eq.to_iff (congrArg φ.Realize ?_); ext (x | k) <;> simp [a_M, b_M]
  have hsame := hind_full.sameTupleTypeOver
    (toLex (Sum.inl (toLex (Sum.inl ⟨0⟩)))) (toLex (Sum.inl (toLex (Sum.inr ())))) φ_B
  rw [hφ_B, hφ_B, hu, hu, Formula.realize_relabel, Formula.realize_relabel] at hsame
  have hcomp : ∀ i : I, v ∘ Sum.elim (fun x ↦ Sum.inr (i, x)) Sum.inl =
      Sum.elim (fun x ↦ v (Sum.inr (i, x))) (fun k ↦ v (Sum.inl k)) :=
    fun _ ↦ by ext (_ | _) <;> rfl
  rw [hcomp, hcomp] at hsame
  exact hv_neg (hsame.mp hv_pos)

end StrongHonestDef

/-! ### 5. Nontrivial Base Witness -/

section Witnesses

/-- Nontrivial witness instantiating `exists_strongHonestDef_of_isDistalIn` on the two-element
ordered structure `Fin 2` with the unary formula `∀ y, x ≤ y` (defining `{0}`), formula `x ≤ y`,
and parameter `b = ![0]`. -/
theorem exists_nontrivial_strongHonestDef :
    let _ : Language.order.Structure (Fin 2) := Language.orderStructure (Fin 2)
    let φP : Language.order.Formula Unit :=
      (Term.le (Term.var (Sum.inl ())) (Term.var (Sum.inr 0))).all
    let e₁ := ElementaryEmbedding.refl Language.order (Fin 2)
    let φ : Language.order.Formula (Unit ⊕ Fin 1) :=
      Term.le (Term.var (Sum.inl (Sum.inl ()))) (Term.var (Sum.inl (Sum.inr 0)))
    Nontrivial (Fin 2) ∧
    (∀ x : Fin 2, φP.Realize (fun _ ↦ x) ↔ x = 0) ∧
    ∃ θ : Language.order[[{ x : Fin 2 | φP.Realize (fun _ ↦ x) }]].Formula Unit,
      (∀ a : Unit → Fin 2, (∀ i, φP.Realize (fun _ ↦ a i)) →
        φ.Realize (Sum.elim a ![0]) → θ.Realize (e₁ ∘ a)) ∧
      (∀ x : Unit → Fin 2, θ.Realize x → φ.Realize (Sum.elim x (e₁ ∘ ![0]))) := by
  classical
  dsimp only
  let _ : Language.order.Structure (Fin 2) := Language.orderStructure (Fin 2)
  let φP : Language.order.Formula Unit :=
    (Term.le (Term.var (Sum.inl ())) (Term.var (Sum.inr 0))).all
  have hφP : ∀ x : Fin 2, φP.Realize (fun _ ↦ x) ↔ x = 0 := fun x ↦ by
    change (∀ y : Fin 2, x ≤ y) ↔ x = 0
    constructor
    · intro h; exact le_antisymm (h 0) (Fin.zero_le x)
    · rintro rfl y; exact Fin.zero_le y
  have hsat : Language.order.IsTypeSaturated (Fin 2) ℵ₁ := by
    intro B _ Φ hΦ; by_contra hno; push Not at hno
    let pick (d : Fin 2) := Classical.choose (hno d)
    have hsub : (Finset.univ.image pick : Set _) ⊆ Φ := fun ψ hψ ↦ by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hψ) with ⟨d, -, rfl⟩
      exact (Classical.choose_spec (hno d)).1
    obtain ⟨d, hd⟩ := hΦ (Finset.univ.image pick) hsub
    exact (Classical.choose_spec (hno d)).2
      (hd (pick d) (Finset.mem_image_of_mem _ (Finset.mem_univ d)))
  have hdist : Language.order.IsDistalIn (Fin 2) := by
    intro m I₁ I₂ _ _ _ _ _ _ B a hind0 _
    have hconst : ∀ i j, a i = a j := by
      rcases hind0.const_or_injective with h | hinj
      · exact h
      · exfalso
        have hinf : Infinite I₁ := Infinite.of_not_fintype fun _ ↦ by
          obtain ⟨y, hy⟩ := exists_gt (Finset.univ.max' Finset.univ_nonempty : I₁)
          exact hy.not_ge (Finset.le_max' Finset.univ y (Finset.mem_univ y))
        have hinj₁ : Function.Injective (fun i₁ : I₁ ↦ a (toLex (Sum.inl (toLex (Sum.inl i₁))))) :=
          hinj.comp fun x y h ↦ by
            have h' := ofLex.congr_arg h; simp only [ofLex_toLex, Sum.inl.injEq] at h'
            simpa using ofLex.congr_arg h'
        exact absurd (Infinite.of_injective _ hinj₁) (not_infinite_iff_finite.mpr inferInstance)
    exact fun n f g _ _ ψ ↦
      Eq.to_iff (congrArg ψ.Realize (funext fun p ↦ congrFun (hconst (f p.1) (g p.1)) p.2))
  have hsatP : Language.order.IsLambdaSaturated (Fin 2)
      (Order.succ (max ℵ₀ (Cardinal.lift.{0} #(Fin 2)))) := by
    rw [isLambdaSaturated_iff_forall_directed_one_type]
    intro I _ a p _ hinf h_sat; by_contra hno; push Not at hno
    obtain ⟨d, hd⟩ := h_sat _
      (hinf _ (Classical.choose_spec (hno 0)).1 _ (Classical.choose_spec (hno 1)).1)
    rcases d with ⟨_ | _ | k, hk⟩
    · exact (Classical.choose_spec (hno 0)).2 (Formula.realize_inf.mp hd).1
    · exact (Classical.choose_spec (hno 1)).2 (Formula.realize_inf.mp hd).2
    · omega
  exact ⟨inferInstance, hφP, exists_strongHonestDef_of_isDistalIn (LHom.id Language.order)
    Cardinal.aleph0_lt_aleph_one hsat hdist φP (ElementaryEmbedding.refl Language.order (Fin 2))
    hsatP (Term.le (Term.var (Sum.inl (Sum.inl ()))) (Term.var (Sum.inl (Sum.inr 0)))) ![0]⟩

end Witnesses

end FirstOrder.Language
