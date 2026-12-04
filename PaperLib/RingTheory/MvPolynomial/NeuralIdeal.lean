module

public import PaperLib.RingTheory.MvPolynomial.BooleanRing

/-!
# Neural Codes, Pseudo-Monomials, and Neural Ideals

Develops the algebraic theory of binary neural codes $\mathcal{C} \subseteq \mathbb{F}_2^m$,
pseudo-monomials, characteristic polynomials, and neural ideals in
$\mathbb{F}_2[x_0, \dots, x_{m-1}]$ and `MvPolynomial.BooleanPolynomialRing (ZMod 2) m`:

- Defines `MvPolynomial.NeuralCode`, `MvPolynomial.pseudoMonomial`,
  `MvPolynomial.IsPseudoMonomial`, and the codeword characteristic pseudo-monomial
  `MvPolynomial.codewordCharPoly`, proving product factorizations and Kronecker indicator
  evaluation (`MvPolynomial.codewordCharPoly_eq_prod_one_sub_sub`,
  `MvPolynomial.codewordCharPoly_eq_prod_convex`, `MvPolynomial.eval_codewordCharPoly_eq_ite`).
- Defines `MvPolynomial.neuralIdeal` and `MvPolynomial.quotNeuralIdeal`, establishes vanishing
  characterizations (`MvPolynomial.mem_neuralIdeal_iff`, `MvPolynomial.mem_quotNeuralIdeal_iff`),
  exact ideal-code injectivity (`MvPolynomial.quotNeuralIdeal_eq_iff`), generator membership tests
  (`MvPolynomial.mem_code_iff_forall_eval_eq_zero`,
  `MvPolynomial.mem_code_iff_forall_mvEval_eq_zero`), and antitonicity
  (`MvPolynomial.neuralIdeal_antitone`, `MvPolynomial.quotNeuralIdeal_antitone`).
- Provides concrete non-vacuity and separation witnesses on `Fin 2`.

## Main declarations

- `MvPolynomial.NeuralCode`, `MvPolynomial.pseudoMonomial`, `MvPolynomial.IsPseudoMonomial`,
  `MvPolynomial.codewordCharPoly`, `MvPolynomial.isPseudoMonomial_codewordCharPoly`,
  `MvPolynomial.codewordCharPoly_eq_prod_one_sub_sub`,
  `MvPolynomial.codewordCharPoly_eq_prod_convex`, `MvPolynomial.eval_codewordCharPoly_eq_ite`,
  `MvPolynomial.eval_codewordCharPoly_self`, `MvPolynomial.eval_codewordCharPoly_ne`.
- `MvPolynomial.neuralIdeal`, `MvPolynomial.quotNeuralIdeal`, `MvPolynomial.mem_neuralIdeal_iff`,
  `MvPolynomial.mk_mem_quotNeuralIdeal_iff`, `MvPolynomial.mem_quotNeuralIdeal_iff`,
  `MvPolynomial.quotNeuralIdeal_eq_iff`, `MvPolynomial.mem_code_iff_forall_eval_eq_zero`,
  `MvPolynomial.mem_code_iff_forall_mvEval_eq_zero`, `MvPolynomial.neuralIdeal_antitone`,
  `MvPolynomial.quotNeuralIdeal_antitone`.
- `MvPolynomial.exists_isPseudoMonomial_fin_two`,
  `MvPolynomial.exists_not_isPseudoMonomial_fin_two`,
  `MvPolynomial.exists_mem_quotNeuralIdeal_fin_two`.
-/

@[expose] public section

namespace MvPolynomial

private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

section NeuralCodesAndIdeals

/-- A binary neural code of length `m`, represented as a subset of `Fin m → ZMod 2`. -/
abbrev NeuralCode (m : ℕ) : Type := Set (Fin m → ZMod 2)

/-- The pseudo-monomial `(∏ i ∈ σ, X i) * (∏ j ∈ τ, (1 - X j))` in
`MvPolynomial (Fin m) (ZMod 2)`. -/
noncomputable def pseudoMonomial {m : ℕ} (σ τ : Finset (Fin m)) :
    MvPolynomial (Fin m) (ZMod 2) :=
  (∏ i ∈ σ, X i) * (∏ j ∈ τ, (1 - X j))

/-- Definitional unfolding of `MvPolynomial.pseudoMonomial`. -/
lemma pseudoMonomial_def {m : ℕ} (σ τ : Finset (Fin m)) :
    pseudoMonomial σ τ = (∏ i ∈ σ, X i) * (∏ j ∈ τ, (1 - X j)) := rfl

/-- Evaluating `pseudoMonomial σ τ` at `x : Fin m → ZMod 2`. -/
@[simp, grind =]
theorem eval_pseudoMonomial {m : ℕ} (σ τ : Finset (Fin m)) (x : Fin m → ZMod 2) :
    MvPolynomial.eval x (pseudoMonomial σ τ) = (∏ i ∈ σ, x i) * (∏ j ∈ τ, (1 - x j)) := by
  rw [pseudoMonomial_def, map_mul, map_prod, map_prod]
  simp

/-- Kronecker indicator characterization for `pseudoMonomial σ τ`: evaluation at `x` equals `1` if
`x` takes `1` on `σ` and `0` on `τ`, and `0` otherwise. -/
theorem eval_pseudoMonomial_eq_ite {m : ℕ} (σ τ : Finset (Fin m)) (x : Fin m → ZMod 2) :
    MvPolynomial.eval x (pseudoMonomial σ τ) =
      if (∀ i ∈ σ, x i = 1) ∧ (∀ j ∈ τ, x j = 0) then 1 else 0 := by
  rw [eval_pseudoMonomial]
  split_ifs with h
  · rw [Finset.prod_eq_one h.1, Finset.prod_eq_one (fun j hj ↦ by rw [h.2 j hj, sub_zero]),
      one_mul]
  · rw [not_and_or] at h
    rcases h with hσ | hτ
    · push Not at hσ
      rcases hσ with ⟨i, hi, hxi⟩
      have hxi0 : x i = 0 := (zmod2_cases (x i)).resolve_right hxi
      rw [Finset.prod_eq_zero hi hxi0, zero_mul]
    · push Not at hτ
      rcases hτ with ⟨j, hj, hxj⟩
      have hxj1 : 1 - x j = 0 := by
        rw [(zmod2_cases (x j)).resolve_left hxj, sub_self]
      rw [Finset.prod_eq_zero hj hxj1, mul_zero]

/-- A polynomial `f : MvPolynomial (Fin m) (ZMod 2)` is a *pseudo-monomial* if it is of the form
`pseudoMonomial σ τ` for disjoint subsets `σ, τ : Finset (Fin m)`. -/
def IsPseudoMonomial {m : ℕ} (f : MvPolynomial (Fin m) (ZMod 2)) : Prop :=
  ∃ σ τ : Finset (Fin m), Disjoint σ τ ∧ f = pseudoMonomial σ τ

/-- Definitional unfolding of `MvPolynomial.IsPseudoMonomial`. -/
lemma isPseudoMonomial_def {m : ℕ} (f : MvPolynomial (Fin m) (ZMod 2)) :
    IsPseudoMonomial f = ∃ σ τ : Finset (Fin m), Disjoint σ τ ∧ f = pseudoMonomial σ τ := rfl

/-- Equivalence characterization of `MvPolynomial.IsPseudoMonomial`. -/
@[simp, grind =]
theorem isPseudoMonomial_iff {m : ℕ} (f : MvPolynomial (Fin m) (ZMod 2)) :
    IsPseudoMonomial f ↔ ∃ σ τ : Finset (Fin m), Disjoint σ τ ∧ f = pseudoMonomial σ τ :=
  Iff.rfl

/-- Characteristic pseudo-monomial of a binary codeword `v : Fin m → ZMod 2`, evaluating to `1` at
`v` and `0` elsewhere. -/
noncomputable def codewordCharPoly {m : ℕ} (v : Fin m → ZMod 2) : MvPolynomial (Fin m) (ZMod 2) :=
  pseudoMonomial (Finset.univ.filter fun i ↦ v i = 1) (Finset.univ.filter fun j ↦ v j = 0)

/-- Definitional unfolding of `MvPolynomial.codewordCharPoly`. -/
lemma codewordCharPoly_def {m : ℕ} (v : Fin m → ZMod 2) :
    codewordCharPoly v =
      pseudoMonomial (Finset.univ.filter fun i ↦ v i = 1)
        (Finset.univ.filter fun j ↦ v j = 0) := rfl

/-- Every codeword characteristic polynomial `codewordCharPoly v` is a pseudo-monomial. -/
theorem isPseudoMonomial_codewordCharPoly {m : ℕ} (v : Fin m → ZMod 2) :
    IsPseudoMonomial (codewordCharPoly v) := by
  refine ⟨_, _, Finset.disjoint_filter.mpr fun i _ h1 h0 ↦ ?_, rfl⟩
  exact absurd (h1.symm.trans h0) (by decide)

private lemma neg_X_zmod2 {m : ℕ} (i : Fin m) :
    -(X i : MvPolynomial (Fin m) (ZMod 2)) = X i := by
  have h : (-1 : ZMod 2) = 1 := by decide
  rw [← neg_one_mul, ← C_1, ← map_neg, h, C_1, one_mul]

/-- Product representation `codewordCharPoly v = ∏ i : Fin m, (1 - C (v i) - X i)`. -/
theorem codewordCharPoly_eq_prod_one_sub_sub {m : ℕ} (v : Fin m → ZMod 2) :
    codewordCharPoly v = ∏ i : Fin m, (1 - C (v i) - X i) := by
  let σ : Finset (Fin m) := Finset.univ.filter fun i ↦ v i = 1
  let τ : Finset (Fin m) := Finset.univ.filter fun j ↦ v j = 0
  have hdisj : Disjoint σ τ := Finset.disjoint_filter.mpr fun i _ h1 h0 ↦
    absurd (h1.symm.trans h0) (by decide)
  have hunion : σ ∪ τ = Finset.univ := by
    ext i
    simp only [σ, τ, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (zmod2_cases (v i)).symm
  have hσ : (∏ i ∈ σ, (X i : MvPolynomial (Fin m) (ZMod 2))) =
      ∏ i ∈ σ, (1 - C (v i) - X i) :=
    Finset.prod_congr rfl fun i hi ↦ by
      rw [(Finset.mem_filter.mp hi).2, map_one, sub_self, zero_sub, neg_X_zmod2]
  have hτ : (∏ j ∈ τ, (1 - X j : MvPolynomial (Fin m) (ZMod 2))) =
      ∏ j ∈ τ, (1 - C (v j) - X j) :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [(Finset.mem_filter.mp hj).2, map_zero, sub_zero]
  rw [codewordCharPoly_def, pseudoMonomial_def, hσ, hτ, ← Finset.prod_union hdisj, hunion]

/-- Convex-combination product representation
`codewordCharPoly v = ∏ k : Fin m, (C (v k) * X k + C (1 - v k) * (1 - X k))`. -/
theorem codewordCharPoly_eq_prod_convex {m : ℕ} (v : Fin m → ZMod 2) :
    codewordCharPoly v = ∏ k : Fin m, (C (v k) * X k + C (1 - v k) * (1 - X k)) := by
  rw [codewordCharPoly_eq_prod_one_sub_sub]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rcases zmod2_cases (v k) with hvk | hvk <;> rw [hvk]
  · simp
  · simp [sub_eq_add_neg, neg_X_zmod2]

/-- Evaluating `codewordCharPoly v` at `x : Fin m → ZMod 2` yields `1` if `x = v` and `0`
otherwise. -/
@[simp, grind =]
theorem eval_codewordCharPoly_eq_ite {m : ℕ} (v x : Fin m → ZMod 2) :
    MvPolynomial.eval x (codewordCharPoly v) = if x = v then 1 else 0 := by
  rw [codewordCharPoly_def, eval_pseudoMonomial_eq_ite]
  have hiff : ((∀ i ∈ Finset.univ.filter (fun i ↦ v i = 1), x i = 1) ∧
      (∀ j ∈ Finset.univ.filter (fun j ↦ v j = 0), x j = 0)) ↔ x = v := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨h1, h0⟩ ↦ funext fun i ↦ ?_, fun h ↦ h ▸ ⟨fun _ hi ↦ hi, fun _ hj ↦ hj⟩⟩
    rcases zmod2_cases (v i) with hvi | hvi
    · exact (h0 i hvi).trans hvi.symm
    · exact (h1 i hvi).trans hvi.symm
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

/-- Evaluating `codewordCharPoly v` at `v` itself yields `1`. -/
@[grind =]
theorem eval_codewordCharPoly_self {m : ℕ} (v : Fin m → ZMod 2) :
    MvPolynomial.eval v (codewordCharPoly v) = 1 := by
  rw [eval_codewordCharPoly_eq_ite, ite_eq_left rfl]

/-- Evaluating `codewordCharPoly v` at any `x ≠ v` yields `0`. -/
theorem eval_codewordCharPoly_ne {m : ℕ} {v x : Fin m → ZMod 2} (h : x ≠ v) :
    MvPolynomial.eval x (codewordCharPoly v) = 0 := by
  rw [eval_codewordCharPoly_eq_ite, ite_eq_right h]

/-- The neural ideal of `C : Set (Fin m → ZMod 2)` in `MvPolynomial (Fin m) (ZMod 2)`, generated
by `{codewordCharPoly v | v ∉ C}` together with `fieldEqIdeal (ZMod 2) m`. -/
noncomputable def neuralIdeal {m : ℕ} (C : Set (Fin m → ZMod 2)) :
    Ideal (MvPolynomial (Fin m) (ZMod 2)) :=
  Ideal.span (codewordCharPoly '' Cᶜ) ⊔ fieldEqIdeal (ZMod 2) m

/-- Definitional unfolding of `MvPolynomial.neuralIdeal`. -/
lemma neuralIdeal_def {m : ℕ} (C : Set (Fin m → ZMod 2)) :
    neuralIdeal C = Ideal.span (codewordCharPoly '' Cᶜ) ⊔ fieldEqIdeal (ZMod 2) m := rfl

/-- The quotient neural ideal of `C : Set (Fin m → ZMod 2)` in `BooleanPolynomialRing (ZMod 2) m`,
defined as the image of `neuralIdeal C` under `BooleanPolynomialRing.mk (ZMod 2) m`. -/
noncomputable def quotNeuralIdeal {m : ℕ} (C : Set (Fin m → ZMod 2)) :
    Ideal (BooleanPolynomialRing (ZMod 2) m) :=
  Ideal.map (BooleanPolynomialRing.mk (ZMod 2) m) (neuralIdeal C)

/-- Definitional unfolding of `MvPolynomial.quotNeuralIdeal`. -/
lemma quotNeuralIdeal_def {m : ℕ} (C : Set (Fin m → ZMod 2)) :
    quotNeuralIdeal C = Ideal.map (BooleanPolynomialRing.mk (ZMod 2) m) (neuralIdeal C) := rfl

/-- Vanishing characterization of `neuralIdeal C`: a polynomial `f : MvPolynomial (Fin m) (ZMod 2)`
belongs to `neuralIdeal C` if and only if `MvPolynomial.eval v f = 0` for all `v ∈ C`. -/
theorem mem_neuralIdeal_iff {m : ℕ} (C : Set (Fin m → ZMod 2))
    (f : MvPolynomial (Fin m) (ZMod 2)) :
    f ∈ neuralIdeal C ↔ ∀ v ∈ C, MvPolynomial.eval v f = 0 := by
  classical
  refine ⟨fun hf v hv ↦ ?_, fun hf ↦ ?_⟩
  · have hle : neuralIdeal C ≤ RingHom.ker (MvPolynomial.eval v) := by
      rw [neuralIdeal_def]
      refine sup_le (Ideal.span_le.mpr ?_) ((fieldEqIdeal_le_iff _).mpr fun i ↦ ?_)
      · rintro _ ⟨w, hw, rfl⟩
        exact eval_codewordCharPoly_ne fun hvw ↦ hw (hvw ▸ hv)
      · rw [RingHom.mem_ker, map_sub, map_pow, MvPolynomial.eval_X]
        rcases zmod2_cases (v i) with hvi | hvi <;> rw [hvi] <;> decide
    exact hle hf
  · let offCode : Finset (Fin m → ZMod 2) := Finset.univ.filter fun w ↦ w ∉ C
    let corr : MvPolynomial (Fin m) (ZMod 2) :=
      ∑ w ∈ offCode, MvPolynomial.C (MvPolynomial.eval w f) * codewordCharPoly w
    have hcorr_mem : corr ∈ Ideal.span (codewordCharPoly '' Cᶜ) := by
      refine Submodule.sum_mem _ fun w hw ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
      exact ⟨w, (Finset.mem_filter.mp hw).2, rfl⟩
    have hdiff_eval : ∀ x : Fin m → ZMod 2, MvPolynomial.eval x (f - corr) = 0 := by
      intro x
      rw [map_sub, map_sum]
      have hsum : (∑ w ∈ offCode, MvPolynomial.eval x
          (MvPolynomial.C (MvPolynomial.eval w f) * codewordCharPoly w)) =
          if x ∈ offCode then MvPolynomial.eval x f else 0 := by
        have hterm : ∀ w ∈ offCode,
            MvPolynomial.eval x (MvPolynomial.C (MvPolynomial.eval w f) * codewordCharPoly w) =
              if w = x then MvPolynomial.eval x f else 0 := fun w _ ↦ by
          rw [map_mul, MvPolynomial.eval_C, eval_codewordCharPoly_eq_ite]
          split_ifs with h1 h2 h2
          · rw [h2, mul_one]
          · exact absurd h1.symm h2
          · exact absurd h2.symm h1
          · rw [mul_zero]
        rw [Finset.sum_congr rfl hterm]
        simp
      rw [hsum]
      by_cases hx : x ∈ C
      · have hx_not : x ∉ offCode := fun hmem ↦ (Finset.mem_filter.mp hmem).2 hx
        rw [ite_eq_right hx_not, hf x hx, sub_zero]
      · have hx_mem : x ∈ offCode := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
        rw [ite_eq_left hx_mem, sub_self]
    have hmk : BooleanPolynomialRing.mk (ZMod 2) m (f - corr) = 0 := by
      apply (BooleanPolynomialRing.equivFun m).injective
      ext x
      rw [BooleanPolynomialRing.equivFun_apply, BooleanPolynomialRing.evalZMod_mk, hdiff_eval,
        map_zero, Pi.zero_apply]
    have hdiff_mem : f - corr ∈ fieldEqIdeal (ZMod 2) m :=
      (BooleanPolynomialRing.mk_eq_zero_iff (f - corr)).mp hmk
    have hdecomp : f = corr + (f - corr) := by ring
    rw [hdecomp, neuralIdeal_def]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hcorr_mem) (Ideal.mem_sup_right hdiff_mem)

/-- A representative `f : MvPolynomial (Fin m) (ZMod 2)` maps into `quotNeuralIdeal C` if and only
if `f ∈ neuralIdeal C`. -/
@[simp]
theorem mk_mem_quotNeuralIdeal_iff {m : ℕ} (C : Set (Fin m → ZMod 2))
    (f : MvPolynomial (Fin m) (ZMod 2)) :
    BooleanPolynomialRing.mk (ZMod 2) m f ∈ quotNeuralIdeal C ↔ f ∈ neuralIdeal C := by
  rw [quotNeuralIdeal_def,
    Ideal.mem_map_iff_of_surjective _ (BooleanPolynomialRing.mk_surjective (ZMod 2) m)]
  refine ⟨fun ⟨g, hg, hgf⟩ ↦ ?_, fun hf ↦ ⟨f, hf, rfl⟩⟩
  have hdiff : f - g ∈ fieldEqIdeal (ZMod 2) m :=
    (BooleanPolynomialRing.mk_eq_iff f g).mp hgf.symm
  have hdecomp : f = g + (f - g) := by ring
  rw [hdecomp]
  exact Ideal.add_mem _ hg (Ideal.mem_sup_right hdiff)

/-- Vanishing characterization of `quotNeuralIdeal C`: an element
`p : BooleanPolynomialRing (ZMod 2) m` belongs to `quotNeuralIdeal C` if and only if
`BooleanPolynomialRing.evalZMod v p = 0` for all `v ∈ C`. -/
theorem mem_quotNeuralIdeal_iff {m : ℕ} (C : Set (Fin m → ZMod 2))
    (p : BooleanPolynomialRing (ZMod 2) m) :
    p ∈ quotNeuralIdeal C ↔ ∀ v ∈ C, BooleanPolynomialRing.evalZMod v p = 0 := by
  induction p using BooleanPolynomialRing.induction_on with
  | h f =>
    simp_rw [mk_mem_quotNeuralIdeal_iff, BooleanPolynomialRing.evalZMod_mk]
    exact mem_neuralIdeal_iff C f

/-- Generator membership test in `BooleanPolynomialRing (ZMod 2) m`: if
`Ideal.span G = quotNeuralIdeal C`, then `x₀ ∈ C` if and only if
`BooleanPolynomialRing.evalZMod x₀ g = 0` for all `g ∈ G`. -/
theorem mem_code_iff_forall_eval_eq_zero {m : ℕ} {C : Set (Fin m → ZMod 2)}
    {G : Set (BooleanPolynomialRing (ZMod 2) m)} (hG : Ideal.span G = quotNeuralIdeal C)
    (x₀ : Fin m → ZMod 2) :
    x₀ ∈ C ↔ ∀ g ∈ G, BooleanPolynomialRing.evalZMod x₀ g = 0 := by
  refine ⟨fun hx₀ g hg ↦ ?_, fun hx₀ ↦ ?_⟩
  · have hgI : g ∈ quotNeuralIdeal C := hG ▸ Ideal.subset_span hg
    exact (mem_quotNeuralIdeal_iff C g).mp hgI x₀ hx₀
  · by_contra hx₀C
    have hchar : BooleanPolynomialRing.mk (ZMod 2) m (codewordCharPoly x₀) ∈
        quotNeuralIdeal C := by
      rw [mk_mem_quotNeuralIdeal_iff, neuralIdeal_def]
      exact Ideal.mem_sup_left (Ideal.subset_span ⟨x₀, hx₀C, rfl⟩)
    rw [← hG] at hchar
    have hle : Ideal.span G ≤ RingHom.ker (BooleanPolynomialRing.evalZMod x₀) :=
      Ideal.span_le.mpr fun g hg ↦ hx₀ g hg
    have hev : BooleanPolynomialRing.evalZMod x₀
        (BooleanPolynomialRing.mk (ZMod 2) m (codewordCharPoly x₀)) = 0 := hle hchar
    rw [BooleanPolynomialRing.evalZMod_mk, eval_codewordCharPoly_self] at hev
    exact one_ne_zero hev

/-- Generator membership test in `MvPolynomial (Fin m) (ZMod 2)`: if
`Ideal.span G = neuralIdeal C`, then `x₀ ∈ C` if and only if `MvPolynomial.eval x₀ g = 0` for all
`g ∈ G`. -/
theorem mem_code_iff_forall_mvEval_eq_zero {m : ℕ} {C : Set (Fin m → ZMod 2)}
    {G : Set (MvPolynomial (Fin m) (ZMod 2))} (hG : Ideal.span G = neuralIdeal C)
    (x₀ : Fin m → ZMod 2) :
    x₀ ∈ C ↔ ∀ g ∈ G, MvPolynomial.eval x₀ g = 0 := by
  refine ⟨fun hx₀ g hg ↦ ?_, fun hx₀ ↦ ?_⟩
  · have hgI : g ∈ neuralIdeal C := hG ▸ Ideal.subset_span hg
    exact (mem_neuralIdeal_iff C g).mp hgI x₀ hx₀
  · by_contra hx₀C
    have hchar : codewordCharPoly x₀ ∈ neuralIdeal C := by
      rw [neuralIdeal_def]
      exact Ideal.mem_sup_left (Ideal.subset_span ⟨x₀, hx₀C, rfl⟩)
    rw [← hG] at hchar
    have hle : Ideal.span G ≤ RingHom.ker (MvPolynomial.eval x₀) :=
      Ideal.span_le.mpr fun g hg ↦ hx₀ g hg
    have hev : MvPolynomial.eval x₀ (codewordCharPoly x₀) = 0 := hle hchar
    rw [eval_codewordCharPoly_self] at hev
    exact one_ne_zero hev

/-- Two neural codes have the same quotient neural ideal if and only if they are equal. -/
theorem quotNeuralIdeal_eq_iff {m : ℕ} {C₁ C₂ : Set (Fin m → ZMod 2)} :
    quotNeuralIdeal C₁ = quotNeuralIdeal C₂ ↔ C₁ = C₂ := by
  refine ⟨fun h ↦ Set.ext fun v ↦ ?_, fun h ↦ congrArg quotNeuralIdeal h⟩
  have h1 := mem_code_iff_forall_eval_eq_zero (C := C₁) (G := (quotNeuralIdeal C₁ : Set _))
    (Ideal.span_eq _) v
  have h2 := mem_code_iff_forall_eval_eq_zero (C := C₂) (G := (quotNeuralIdeal C₂ : Set _))
    (Ideal.span_eq _) v
  rw [h1, h2, h]

/-- `neuralIdeal` reverses inclusion of neural codes (`C₁ ⊆ C₂ → neuralIdeal C₂ ≤ neuralIdeal C₁`).
-/
theorem neuralIdeal_antitone {m : ℕ} : Antitone (neuralIdeal (m := m)) := by
  intro C₁ C₂ hC
  rw [neuralIdeal_def, neuralIdeal_def]
  exact sup_le_sup (Ideal.span_mono (Set.image_mono (Set.compl_subset_compl.mpr hC))) le_rfl

/-- `quotNeuralIdeal` reverses inclusion of neural codes
(`C₁ ⊆ C₂ → quotNeuralIdeal C₂ ≤ quotNeuralIdeal C₁`). -/
theorem quotNeuralIdeal_antitone {m : ℕ} : Antitone (quotNeuralIdeal (m := m)) :=
  fun _ _ hC ↦ Ideal.map_mono (neuralIdeal_antitone hC)

/-! ### Concrete Witnesses on `Fin 2` -/

/-- Positive non-vacuity witness on `Fin 2`: `pseudoMonomial {0} {1}` is a pseudo-monomial. -/
theorem exists_isPseudoMonomial_fin_two :
    ∃ f : MvPolynomial (Fin 2) (ZMod 2), IsPseudoMonomial f :=
  ⟨pseudoMonomial {0} {1}, {0}, {1}, by decide, rfl⟩

/-- Negative witness on `Fin 2`: `X 0 + X 1` is not a pseudo-monomial. -/
theorem exists_not_isPseudoMonomial_fin_two :
    ∃ f : MvPolynomial (Fin 2) (ZMod 2), ¬ IsPseudoMonomial f := by
  refine ⟨X 0 + X 1, ?_⟩
  rintro ⟨σ, τ, _, hEq⟩
  let x₁ : Fin 2 → ZMod 2 := ![1, 0]
  let x₂ : Fin 2 → ZMod 2 := ![0, 1]
  have hx₁ : MvPolynomial.eval x₁ (pseudoMonomial σ τ) = 1 := by
    rw [← hEq, map_add, MvPolynomial.eval_X, MvPolynomial.eval_X]
    decide
  have hx₂ : MvPolynomial.eval x₂ (pseudoMonomial σ τ) = 1 := by
    rw [← hEq, map_add, MvPolynomial.eval_X, MvPolynomial.eval_X]
    decide
  rw [eval_pseudoMonomial_eq_ite] at hx₁ hx₂
  split_ifs at hx₁ with h1
  · split_ifs at hx₂ with h2
    · have hσ : σ = ∅ := by
        ext i
        simp only [Finset.notMem_empty, iff_false]
        intro hi
        fin_cases i
        · exact absurd (h2.1 0 hi) (by decide)
        · exact absurd (h1.1 1 hi) (by decide)
      have hτ : τ = ∅ := by
        ext j
        simp only [Finset.notMem_empty, iff_false]
        intro hj
        fin_cases j
        · exact absurd (h1.2 0 hj) (by decide)
        · exact absurd (h2.2 1 hj) (by decide)
      subst hσ hτ
      have h0 : MvPolynomial.eval (0 : Fin 2 → ZMod 2) (pseudoMonomial ∅ ∅) = 1 := by
        rw [eval_pseudoMonomial_eq_ite, ite_eq_left]
        simp
      rw [← hEq, map_add, MvPolynomial.eval_X, MvPolynomial.eval_X] at h0
      simp at h0
    · exact absurd hx₂ (by decide)
  · exact absurd hx₁ (by decide)

/-- Non-vacuity and non-tautology witness on `Fin 2`: for the two-word repetition code
`{![0, 0], ![1, 1]}`, the nonzero quotient class of `X 0 - X 1` lies in `quotNeuralIdeal C`
while the quotient class of `X 0` does not. -/
theorem exists_mem_quotNeuralIdeal_fin_two :
    ∃ (C : NeuralCode 2) (p q : BooleanPolynomialRing (ZMod 2) 2),
      p ≠ 0 ∧ p ∈ quotNeuralIdeal C ∧ q ∉ quotNeuralIdeal C := by
  refine ⟨{![0, 0], ![1, 1]},
    BooleanPolynomialRing.mk (ZMod 2) 2 (X 0 - X 1),
    BooleanPolynomialRing.mk (ZMod 2) 2 (X 0), ?_, ?_, ?_⟩
  · intro hp0
    have h10 : BooleanPolynomialRing.evalZMod ![1, 0]
        (BooleanPolynomialRing.mk (ZMod 2) 2 (X 0 - X 1)) = 0 := by
      rw [hp0, map_zero]
    simp at h10
  · rw [mem_quotNeuralIdeal_iff]
    rintro v (rfl | rfl) <;> simp
  · rw [mem_quotNeuralIdeal_iff]
    push Not
    exact ⟨![1, 1], by simp, by simp⟩

end NeuralCodesAndIdeals

end MvPolynomial
