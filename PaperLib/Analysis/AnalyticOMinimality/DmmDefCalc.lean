/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.OrderedFieldCalculus
public import PaperLib.Analysis.AnalyticOMinimality.UniformDerivativeBounds

/-!
# Uniformly Definable Families and Calculus Transfer for $\mathbb{R}_{\mathrm{an}}^*$

Constructs uniformly definable function families `graphFun φ a` across ordered-field models of
`realExpansionTheory anStarFamily`, proves their closure under algebraic operations, rational power
modifications, inversion, derivative scaling, and local inverses, and transfers monotonicity,
the intermediate value theorem, finiteness of non-differentiability points, monotone right limits in
substructures, and Uniformity Schemas (A)–(C) from `ℝ` to every model `M ⊨ T_an^*`.

## Main declarations

* `Real.graphFun`, `Real.substGraph`, `Real.definable₁_of_boundedFormula_fin`
* `Real.hasDerivFormula`, `Real.isContFormula`, `Real.hasRightLimFormula`
* `Real.termGraphFormula`, `Real.negGraphFormula`, `Real.constMulGraphFormula`,
  `Real.divRpowGraphFormula`, `Real.addRpowGraphFormula`, `Real.compInvGraphFormula`,
  `Real.compNegGraphFormula`, `Real.mulDerivGraphFormula`, `Real.localInvGraphFormula`
* `Real.monotoneOn_of_hasDerivAtM_nonneg_graphFun`, `Real.strictMonoOn_of_hasDerivAtM_pos_graphFun`,
  `Real.isConst_of_hasDerivAtM_zero_graphFun`, `Real.ivt_graphFun`,
  `Real.finite_not_hasDerivAtM_graphFun`, `Real.exists_rightLim_in_substructure_graphFun`
* `Real.transfer_schemaA_graphFun`, `Real.transfer_schemaB_graphFun`,
  `Real.transfer_schemaC_graphFun`
-/

public section

open FirstOrder FirstOrder.Language Filter Topology

universe w

namespace Real

private noncomputable abbrev L_anStar : Language := realExpansion anStarFamily

/-! ### 1. Uniformly Definable Families `graphFun` -/

/-- The uniformly definable unary function family associated with a formula
`φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2)` and parameter tuple `a : Fin m → M`:
maps `t` to the unique `y` satisfying `φ(a, t, y)` if it exists, and to `0` otherwise. -/
noncomputable def graphFun {m : ℕ} (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2))
    {M : Type w} [(realExpansion anStarFamily).Structure M] [Zero M]
    (a : Fin m → M) (t : M) : M :=
  @dite _ (∃! y : M, φ.Realize (Sum.elim a ![t, y])) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h.exists) (fun _ ↦ 0)

lemma graphFun_eq_of_unique {m : ℕ} {φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2)}
    {M : Type w} [(realExpansion anStarFamily).Structure M] [Zero M]
    {a : Fin m → M} {t y : M}
    (hy : φ.Realize (Sum.elim a ![t, y]))
    (huniq : ∀ y' : M, φ.Realize (Sum.elim a ![t, y']) → y' = y) :
    graphFun φ a t = y := by
  have hex : ∃! z : M, φ.Realize (Sum.elim a ![t, z]) := ⟨y, hy, huniq⟩
  simp only [graphFun, hex, ↓reduceDIte]
  exact huniq _ (Classical.choose_spec hex.exists)

lemma graphFun_eq_zero_of_not_unique {m : ℕ}
    {φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2)}
    {M : Type w} [(realExpansion anStarFamily).Structure M] [Zero M]
    {a : Fin m → M} {t : M}
    (hnot : ¬ ∃! y : M, φ.Realize (Sum.elim a ![t, y])) :
    graphFun φ a t = 0 := by
  simp only [graphFun, hnot, ↓reduceDIte]

private noncomputable def evalRel {m k : ℕ} (φ : L_anStar.Formula (Fin m ⊕ Fin 2))
    (s u : L_anStar.Term (Fin m ⊕ Fin k)) : L_anStar.BoundedFormula (Fin m) k :=
  BoundedFormula.relabel id (φ.subst (Sum.elim (fun i ↦ Term.var (Sum.inl i)) ![s, u]))

private lemma realize_evalRel {m k : ℕ} (φ : L_anStar.Formula (Fin m ⊕ Fin 2))
    (s u : L_anStar.Term (Fin m ⊕ Fin k))
    {M : Type w} [(realExpansion anStarFamily).Structure M]
    (a : Fin m → M) (xs : Fin k → M) :
    (evalRel φ s u).Realize a xs ↔
      φ.Realize (Sum.elim a ![Term.realize (Sum.elim a xs) s, Term.realize (Sum.elim a xs) u]) := by
  simp only [evalRel, BoundedFormula.realize_relabel, BoundedFormula.realize_subst]
  change BoundedFormula.Realize φ _ _ ↔ BoundedFormula.Realize φ _ _
  refine iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) ?_ (Subsingleton.elim _ _))
  ext (i | j)
  · simp only [Function.comp_apply, Sum.elim_inl, Term.realize_var, id_eq]
  · fin_cases j <;> rfl

private noncomputable def liftTerm1 {α : Type*} {k : ℕ} (s : L_anStar.Term (α ⊕ Fin k)) :
    L_anStar.Term (α ⊕ Fin (k + 1)) :=
  s.relabel (Sum.map id Fin.castSucc)

private lemma realize_liftTerm1 {α : Type*} {k : ℕ} (s : L_anStar.Term (α ⊕ Fin k))
    {M : Type w} [(realExpansion anStarFamily).Structure M]
    (v : α → M) (xs : Fin k → M) (y : M) :
    Term.realize (Sum.elim v (Fin.snoc xs y)) (liftTerm1 s) = Term.realize (Sum.elim v xs) s := by
  rw [liftTerm1, Term.realize_relabel]
  congr 1
  ext (a | i)
  · rfl
  · simp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr, Fin.snoc_castSucc]

private noncomputable def hasUniqueVal {m k : ℕ} (φ : L_anStar.Formula (Fin m ⊕ Fin 2))
    (s : L_anStar.Term (Fin m ⊕ Fin k)) : L_anStar.BoundedFormula (Fin m) k :=
  (evalRel φ (liftTerm1 s) (anStarVar (Fin.last k)) ⊓
    (evalRel φ (liftTerm1 (liftTerm1 s)) (anStarVar (Fin.last (k + 1))) ⟹
      (anStarVar (Fin.last (k + 1)) =' anStarVar (Fin.last k).castSucc)).all).ex

private lemma realize_hasUniqueVal {m k : ℕ} (φ : L_anStar.Formula (Fin m ⊕ Fin 2))
    (s : L_anStar.Term (Fin m ⊕ Fin k))
    {M : Type w} [(realExpansion anStarFamily).Structure M]
    (a : Fin m → M) (xs : Fin k → M) :
    (hasUniqueVal φ s).Realize a xs ↔
      ∃! y : M, φ.Realize (Sum.elim a ![Term.realize (Sum.elim a xs) s, y]) := by
  simp only [hasUniqueVal, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
    realize_evalRel, realize_liftTerm1, realize_anStarVar, Fin.snoc_last, Fin.snoc_castSucc]
  rfl

/-- First-order formula expressing `u = graphFun φ a s` uniformly across models of `T_an^*`. -/
noncomputable def substGraph {m k : ℕ} (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2))
    (s u : (realExpansion anStarFamily).Term (Fin m ⊕ Fin k)) :
    (realExpansion anStarFamily).BoundedFormula (Fin m) k :=
  (hasUniqueVal φ s ⊓ evalRel φ s u) ⊔ (∼(hasUniqueVal φ s) ⊓ (u =' anStarConst 0))

@[simp] lemma realize_substGraph {m k : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2))
    (s u : (realExpansion anStarFamily).Term (Fin m ⊕ Fin k))
    {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M]
    (a : Fin m → M) (xs : Fin k → M) :
    (substGraph φ s u).Realize a xs ↔
      Term.realize (Sum.elim a xs) u = graphFun φ a (Term.realize (Sum.elim a xs) s) := by
  simp only [substGraph, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_hasUniqueVal,
    realize_evalRel, realize_anStarConst, realEmbed_zero]
  by_cases h : ∃! y : M, φ.Realize (Sum.elim a ![Term.realize (Sum.elim a xs) s, y])
  · constructor
    · rintro (⟨_, hy⟩ | ⟨hn, _⟩)
      · exact (graphFun_eq_of_unique hy fun y' hy' ↦ by
          obtain ⟨y₀, _, h0⟩ := h
          exact (h0 y' hy').trans (h0 _ hy).symm).symm
      · exact absurd h hn
    · intro heq
      left
      refine ⟨h, ?_⟩
      simp only [heq, graphFun, h, ↓reduceDIte]
      exact Classical.choose_spec h.exists
  · constructor
    · rintro (⟨h', _⟩ | ⟨_, h0⟩)
      · exact absurd h' h
      · rw [h0, graphFun_eq_zero_of_not_unique h]
    · intro heq
      right
      exact ⟨h, heq.trans (graphFun_eq_zero_of_not_unique h)⟩

/-- Helper turning a `BoundedFormula (Fin m) 1` and parameter tuple `a : Fin m → A` into
`(A : Set M).Definable₁ (realExpansion anStarFamily)`. -/
lemma definable₁_of_boundedFormula_fin {m : ℕ}
    {M : Type w} [(realExpansion anStarFamily).Structure M]
    (A : (realExpansion anStarFamily).Substructure M)
    (ψ : (realExpansion anStarFamily).BoundedFormula (Fin m) 1)
    (a : Fin m → A) :
    (A : Set M).Definable₁ (realExpansion anStarFamily)
      {t : M | ψ.Realize (fun i ↦ (a i : M)) ![t]} := by
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum]
  refine ⟨Formula.relabel (Sum.map a id) ψ.toFormula, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Formula.realize_relabel, BoundedFormula.realize_toFormula]
  refine iff_of_eq (congrArg₂ ψ.Realize ?_ ?_)
  · ext i; simp only [Function.comp_apply, Sum.map_inl, Sum.elim_inl]
  · ext j; fin_cases j; rfl

private lemma graphFun_relabel_param {m m' : ℕ} (f : Fin m → Fin m')
    (φ : L_anStar.Formula (Fin m ⊕ Fin 2))
    {M : Type w} [(realExpansion anStarFamily).Structure M] [Zero M]
    (a' : Fin m' → M) (t : M) :
    graphFun (φ.relabel (Sum.map f id)) a' t = graphFun φ (a' ∘ f) t := by
  have h1 : ∀ z : M, (φ.relabel (Sum.map f id)).Realize (Sum.elim a' ![t, z]) ↔
      φ.Realize (Sum.elim (a' ∘ f) ![t, z]) := fun z ↦ by
    simp only [Formula.realize_relabel]
    refine iff_of_eq (congrArg φ.Realize ?_)
    ext (i | j)
    · rfl
    · rfl
  by_cases h : ∃! z : M, φ.Realize (Sum.elim (a' ∘ f) ![t, z])
  · obtain ⟨z, hz, hu⟩ := h
    rw [graphFun_eq_of_unique hz hu]
    exact graphFun_eq_of_unique ((h1 z).mpr hz) fun z' hz' ↦ hu z' ((h1 z').mp hz')
  · rw [graphFun_eq_zero_of_not_unique h, graphFun_eq_zero_of_not_unique]
    intro h'; exact h (by simpa only [h1] using h')

lemma graphFun_mem_substructure {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2))
    {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M] [M ⊨ realExpansionTheory anStarFamily]
    (A : (realExpansion anStarFamily).Substructure M)
    (a : Fin m → A) {t : M} (ht : t ∈ A) :
    graphFun φ (fun i ↦ (a i : M)) t ∈ A := by
  let a' : Fin (m + 1) → A := Fin.snoc a ⟨t, ht⟩
  let φ' : L_anStar.Formula (Fin (m + 1) ⊕ Fin 2) := φ.relabel (Sum.map Fin.castSucc id)
  let ψ : L_anStar.BoundedFormula (Fin (m + 1)) 1 :=
    substGraph φ' (anStarFree (Fin.last m)) (anStarVar 0)
  have hgf : graphFun φ' (fun i ↦ (a' i : M)) t = graphFun φ (fun i ↦ (a i : M)) t := by
    rw [graphFun_relabel_param]
    congr 1; ext i; simp [a']
  have hset : {y : M | ψ.Realize (fun i ↦ (a' i : M)) ![y]} =
      {graphFun φ (fun i ↦ (a i : M)) t} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, ψ, realize_substGraph,
      realize_anStarFree, realize_anStarVar, Matrix.cons_val_zero, a', Fin.snoc_last]
    rw [hgf]
  have hdef : (A : Set M).Definable₁ L_anStar {graphFun φ (fun i ↦ (a i : M)) t} := by
    rw [← hset]; exact definable₁_of_boundedFormula_fin A ψ a'
  exact finite_definable_subset_substructure_anStar A hdef (Set.finite_singleton _) rfl

/-- On `ℝ`, the bivariate evaluation `(a, t) ↦ graphFun φ a t` is definable in
`anStarOMinimalStructure`. -/
lemma graphFun_isDefinableFun_real {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2)) :
    anStarOMinimalStructure.IsDefinableFun Set.univ
      (fun z : Fin (m + 1) → ℝ ↦ graphFun φ (Fin.init z) (z (Fin.last m))) := by
  rw [OMinimalStructure.isDefinableFun_iff, anStarOMinimalStructure_isDefinable_iff,
    Set.definable_iff_exists_formula_sum]
  let ψ : L_anStar.BoundedFormula (Fin m) 2 := substGraph φ (anStarVar 0) (anStarVar 1)
  let χ : L_anStar.Formula (Fin (m + 2)) :=
    (BoundedFormula.relabel (Sum.inr : Fin m → Empty ⊕ Fin m) ψ).toFormula.relabel
      (Sum.elim Empty.elim id)
  refine ⟨Formula.relabel (Sum.inr : Fin (m + 2) → (Set.univ : Set ℝ) ⊕ Fin (m + 2)) χ, ?_⟩
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Formula.realize_relabel, χ,
    BoundedFormula.realize_toFormula, BoundedFormula.realize_relabel, ψ, realize_substGraph,
    realize_anStarVar, Sum.elim_comp_inr]
  have harg0 : Fin.init w (Fin.last m) =
      (((w ∘ Sum.elim Empty.elim id) ∘ Sum.inr) ∘ Fin.natAdd m) (0 : Fin 2) :=
    congrArg w (Fin.ext (by simp))
  have harg1 : w (Fin.last (m + 1)) =
      (((w ∘ Sum.elim Empty.elim id) ∘ Sum.inr) ∘ Fin.natAdd m) (1 : Fin 2) :=
    congrArg w (Fin.ext (by simp))
  have hinit : Fin.init (Fin.init w) =
      ((w ∘ Sum.elim Empty.elim id) ∘ Sum.inr) ∘ Fin.castAdd 2 :=
    funext fun i ↦ congrArg w (Fin.ext (by simp))
  rw [harg0, harg1, hinit]

/-! ### 2. First-Order Formulas for Derivative, Continuity, and Right Limits -/

/-- Formula in `Fin m` parameters and 2 bound variables `(x, d)` expressing
`HasDerivAtM (graphFun φ a) d x`. -/
noncomputable def hasDerivFormula {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2)) :
    (realExpansion anStarFamily).BoundedFormula (Fin m) 2 :=
  let xT : L_anStar.Term (Fin m ⊕ Fin 7) := anStarVar 0
  let dT : L_anStar.Term (Fin m ⊕ Fin 7) := anStarVar 1
  let epsT : L_anStar.Term (Fin m ⊕ Fin 7) := anStarVar 2
  let delT : L_anStar.Term (Fin m ⊕ Fin 7) := anStarVar 3
  let tT : L_anStar.Term (Fin m ⊕ Fin 7) := anStarVar 4
  let yxT : L_anStar.Term (Fin m ⊕ Fin 7) := anStarVar 5
  let ytT : L_anStar.Term (Fin m ⊕ Fin 7) := anStarVar 6
  let diffT : L_anStar.Term (Fin m ⊕ Fin 7) :=
    anStarSub (anStarSub ytT yxT) (anStarMul dT (anStarSub tT xT))
  let body7 : L_anStar.BoundedFormula (Fin m) 7 :=
    anStarAbsLt (anStarSub tT xT) delT ⟹ substGraph φ xT yxT ⟹ substGraph φ tT ytT ⟹
      (anStarAbsLe diffT (anStarMul epsT (anStarSub tT xT)) ⊔
        anStarAbsLe diffT (anStarMul epsT (anStarSub xT tT)))
  (anStarLt (anStarConst 0) (anStarVar 2) ⟹
    (anStarLt (anStarConst 0) (anStarVar 3) ⊓ body7.all.all.all).ex).all

@[simp] lemma realize_hasDerivFormula {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2))
    {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M]
    (a : Fin m → M) (x d : M) :
    (hasDerivFormula φ).Realize a ![x, d] ↔ HasDerivAtM (graphFun φ a) d x := by
  simp only [hasDerivFormula, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    realize_anStarLt, realize_anStarAbsLt, realize_anStarAbsLe, realize_substGraph,
    realize_anStarSub, realize_anStarMul, realize_anStarConst, realize_anStarVar,
    realEmbed_zero, hasDerivAtM_def]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, H⟩ := h ε hε
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    exact (abs_le_mul_abs_sub_iff hε.le).mpr (H t (graphFun φ a x) (graphFun φ a t) ht rfl rfl)
  · intro h ε hε
    obtain ⟨δ, hδ, H⟩ := h ε hε
    refine ⟨δ, hδ, fun t yx yt ht hyx hyt ↦ ?_⟩
    have hyx' : yx = graphFun φ a x := hyx
    have hyt' : yt = graphFun φ a t := hyt
    rw [hyx', hyt']
    exact (abs_le_mul_abs_sub_iff hε.le).mp (H t ht)

/-- Formula in `Fin m` parameters and 1 bound variable `x` expressing
`IsContAtM (graphFun φ a) x`. -/
noncomputable def isContFormula {m : ℕ} (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2)) :
    (realExpansion anStarFamily).BoundedFormula (Fin m) 1 :=
  let xT : L_anStar.Term (Fin m ⊕ Fin 6) := anStarVar 0
  let epsT : L_anStar.Term (Fin m ⊕ Fin 6) := anStarVar 1
  let delT : L_anStar.Term (Fin m ⊕ Fin 6) := anStarVar 2
  let tT : L_anStar.Term (Fin m ⊕ Fin 6) := anStarVar 3
  let yxT : L_anStar.Term (Fin m ⊕ Fin 6) := anStarVar 4
  let ytT : L_anStar.Term (Fin m ⊕ Fin 6) := anStarVar 5
  let body6 : L_anStar.BoundedFormula (Fin m) 6 :=
    anStarAbsLt (anStarSub tT xT) delT ⟹ substGraph φ xT yxT ⟹ substGraph φ tT ytT ⟹
      anStarAbsLt (anStarSub ytT yxT) epsT
  (anStarLt (anStarConst 0) (anStarVar 1) ⟹
    (anStarLt (anStarConst 0) (anStarVar 2) ⊓ body6.all.all.all).ex).all

@[simp] lemma realize_isContFormula {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2))
    {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M]
    (a : Fin m → M) (x : M) :
    (isContFormula φ).Realize a ![x] ↔ IsContAtM (graphFun φ a) x := by
  simp only [isContFormula, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_anStarLt, realize_anStarAbsLt,
    realize_substGraph, realize_anStarSub, realize_anStarConst, realize_anStarVar,
    realEmbed_zero, isContAtM_def]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, H⟩ := h ε hε
    exact ⟨δ, hδ, fun t ht ↦ H t (graphFun φ a x) (graphFun φ a t) ht rfl rfl⟩
  · intro h ε hε
    obtain ⟨δ, hδ, H⟩ := h ε hε
    refine ⟨δ, hδ, fun t yx yt ht hyx hyt ↦ ?_⟩
    have hyx' : yx = graphFun φ a x := hyx
    have hyt' : yt = graphFun φ a t := hyt
    rw [hyx', hyt']
    exact H t ht

/-- Formula in `Fin m` parameters and 2 bound variables `(c, l)` expressing
`HasRightLimAtM (graphFun φ a) c l`. -/
noncomputable def hasRightLimFormula {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2)) :
    (realExpansion anStarFamily).BoundedFormula (Fin m) 2 :=
  let cT : L_anStar.Term (Fin m ⊕ Fin 6) := anStarVar 0
  let lT : L_anStar.Term (Fin m ⊕ Fin 6) := anStarVar 1
  let epsT : L_anStar.Term (Fin m ⊕ Fin 6) := anStarVar 2
  let delT : L_anStar.Term (Fin m ⊕ Fin 6) := anStarVar 3
  let tT : L_anStar.Term (Fin m ⊕ Fin 6) := anStarVar 4
  let ytT : L_anStar.Term (Fin m ⊕ Fin 6) := anStarVar 5
  let body6 : L_anStar.BoundedFormula (Fin m) 6 :=
    anStarLt cT tT ⟹ anStarLt tT (anStarAdd cT delT) ⟹ substGraph φ tT ytT ⟹
      anStarAbsLt (anStarSub ytT lT) epsT
  (anStarLt (anStarConst 0) (anStarVar 2) ⟹
    (anStarLt (anStarConst 0) (anStarVar 3) ⊓ body6.all.all).ex).all

@[simp] lemma realize_hasRightLimFormula {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2))
    {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M]
    (a : Fin m → M) (c l : M) :
    (hasRightLimFormula φ).Realize a ![c, l] ↔ HasRightLimAtM (graphFun φ a) c l := by
  simp only [hasRightLimFormula, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_anStarLt, realize_anStarAbsLt,
    realize_substGraph, realize_anStarAdd, realize_anStarSub, realize_anStarConst,
    realize_anStarVar, realEmbed_zero, hasRightLimAtM_def]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, H⟩ := h ε hε
    exact ⟨δ, hδ, fun t hct ht ↦ H t (graphFun φ a t) hct ht rfl⟩
  · intro h ε hε
    obtain ⟨δ, hδ, H⟩ := h ε hε
    refine ⟨δ, hδ, fun t yt hct ht hyt ↦ ?_⟩
    have hyt' : yt = graphFun φ a t := hyt
    rw [hyt']
    exact H t hct ht

/-- Substitute two terms `(s, u)` into a `BoundedFormula (Fin m) 2`. -/
noncomputable def subst2 {m k : ℕ} (ψ : (realExpansion anStarFamily).BoundedFormula (Fin m) 2)
    (s u : (realExpansion anStarFamily).Term (Fin m ⊕ Fin k)) :
    (realExpansion anStarFamily).BoundedFormula (Fin m) k :=
  evalRel ψ.toFormula s u

@[simp] lemma realize_subst2 {m k : ℕ} (ψ : (realExpansion anStarFamily).BoundedFormula (Fin m) 2)
    (s u : (realExpansion anStarFamily).Term (Fin m ⊕ Fin k))
    {M : Type w} [(realExpansion anStarFamily).Structure M]
    (a : Fin m → M) (xs : Fin k → M) :
    (subst2 ψ s u).Realize a xs ↔
      ψ.Realize a ![Term.realize (Sum.elim a xs) s, Term.realize (Sum.elim a xs) u] := by
  rw [subst2, realize_evalRel, BoundedFormula.realize_toFormula, Sum.elim_comp_inl,
    Sum.elim_comp_inr]

/-- Substitute one term `s` into a `BoundedFormula (Fin m) 1`. -/
noncomputable def subst1 {m k : ℕ} (ψ : (realExpansion anStarFamily).BoundedFormula (Fin m) 1)
    (s : (realExpansion anStarFamily).Term (Fin m ⊕ Fin k)) :
    (realExpansion anStarFamily).BoundedFormula (Fin m) k :=
  BoundedFormula.relabel id (ψ.toFormula.subst (Sum.elim (fun i ↦ Term.var (Sum.inl i)) ![s]))

@[simp] lemma realize_subst1 {m k : ℕ} (ψ : (realExpansion anStarFamily).BoundedFormula (Fin m) 1)
    (s : (realExpansion anStarFamily).Term (Fin m ⊕ Fin k))
    {M : Type w} [(realExpansion anStarFamily).Structure M]
    (a : Fin m → M) (xs : Fin k → M) :
    (subst1 ψ s).Realize a xs ↔ ψ.Realize a ![Term.realize (Sum.elim a xs) s] := by
  simp only [subst1, BoundedFormula.realize_relabel, BoundedFormula.realize_subst]
  have h0 : xs ∘ Fin.natAdd k = (default : Fin 0 → M) := Subsingleton.elim _ _
  rw [h0]
  change ψ.toFormula.Realize (M := M) _ ↔ _
  rw [BoundedFormula.realize_toFormula]
  refine iff_of_eq (congrArg₂ ψ.Realize ?_ ?_)
  · ext i; simp only [Function.comp_apply, Sum.elim_inl, Term.realize_var, id_eq]
  · ext j; fin_cases j; rfl

/-! ### 3. Closure Operations on `graphFun` -/

private lemma fin_snoc_pair_0 {α : Type*} (t y z : α) :
    @Fin.snoc 2 (fun _ ↦ α) ![t, y] z 0 = t := rfl

private lemma fin_snoc_pair_1 {α : Type*} (t y z : α) :
    @Fin.snoc 2 (fun _ ↦ α) ![t, y] z 1 = y := rfl

private lemma fin_snoc_pair_2 {α : Type*} (t y z : α) :
    @Fin.snoc 2 (fun _ ↦ α) ![t, y] z 2 = z := rfl

/-- Graph formula for a term `τ : L_anStar.Term (Fin m ⊕ Fin 1)`. -/
noncomputable def termGraphFormula {m : ℕ} (τ : (realExpansion anStarFamily).Term (Fin m ⊕ Fin 1)) :
    (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2) :=
  Term.equal (Term.var (Sum.inr 1)) (τ.relabel (Sum.map id (fun _ ↦ (0 : Fin 2))))

@[simp] lemma graphFun_termGraphFormula {m : ℕ}
    (τ : (realExpansion anStarFamily).Term (Fin m ⊕ Fin 1))
    {M : Type w} [(realExpansion anStarFamily).Structure M] [Zero M]
    (a : Fin m → M) (t : M) :
    graphFun (termGraphFormula τ) a t = Term.realize (Sum.elim a ![t]) τ := by
  have hev : ∀ y : M, (termGraphFormula τ).Realize (Sum.elim a ![t, y]) ↔
      y = Term.realize (Sum.elim a ![t]) τ := fun y ↦ by
    rw [termGraphFormula, Formula.Realize]
    change y = Term.realize (Sum.elim (Sum.elim a ![t, y]) default)
        (Term.relabel Sum.inl (τ.relabel (Sum.map id (fun _ ↦ (0 : Fin 2))))) ↔ _
    rw [Term.realize_relabel, Term.realize_relabel]
    refine iff_of_eq (congrArg (y = ·) (congrArg (fun v ↦ Term.realize v τ) ?_))
    ext (i | j)
    · rfl
    · fin_cases j; rfl
  exact graphFun_eq_of_unique ((hev _).mpr rfl) fun y' hy' ↦ (hev y').mp hy'

/-- Graph formula for `t ↦ -(graphFun φ a t)`. -/
noncomputable def negGraphFormula {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2)) :
    (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2) :=
  (substGraph φ (anStarVar 0) (anStarNeg (anStarVar 1))).toFormula

lemma graphFun_negGraphFormula {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2))
    {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M]
    (a : Fin m → M) (t : M) :
    graphFun (negGraphFormula φ) a t = -graphFun φ a t := by
  have hiff : ∀ y : M, (negGraphFormula φ).Realize (Sum.elim a ![t, y]) ↔
      y = -graphFun φ a t := fun y ↦ by
    simp only [negGraphFormula, BoundedFormula.realize_toFormula, Sum.elim_comp_inl,
      Sum.elim_comp_inr, realize_substGraph, realize_anStarNeg, realize_anStarVar,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_eq_iff_eq_neg]
  exact graphFun_eq_of_unique ((hiff _).mpr rfl) fun y' hy' ↦ (hiff y').mp hy'

/-- Graph formula for `t ↦ c * graphFun φ a t`, with parameter `Fin.snoc a c`. -/
noncomputable def constMulGraphFormula {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2)) :
    (realExpansion anStarFamily).Formula (Fin (m + 1) ⊕ Fin 2) :=
  let φ' : L_anStar.Formula (Fin (m + 1) ⊕ Fin 2) := φ.relabel (Sum.map Fin.castSucc id)
  ((substGraph φ' (anStarVar 0) (anStarVar 2) ⊓
    (anStarVar 1 =' anStarMul (anStarFree (Fin.last m)) (anStarVar 2))).ex).toFormula

lemma graphFun_constMulGraphFormula {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2))
    {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M]
    (a : Fin m → M) (c t : M) :
    graphFun (constMulGraphFormula φ) (Fin.snoc a c) t = c * graphFun φ a t := by
  have hgf : graphFun (φ.relabel (Sum.map Fin.castSucc id)) (Fin.snoc a c) t = graphFun φ a t := by
    rw [graphFun_relabel_param]; congr 1; ext i; simp
  have hiff : ∀ y : M, (constMulGraphFormula φ).Realize (Sum.elim (Fin.snoc a c) ![t, y]) ↔
      y = c * graphFun φ a t := fun y ↦ by
    simp only [constMulGraphFormula, BoundedFormula.realize_toFormula, Sum.elim_comp_inl,
      Sum.elim_comp_inr, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_substGraph,
      BoundedFormula.realize_bdEqual, realize_anStarMul, realize_anStarVar, realize_anStarFree,
      Fin.snoc_last, fin_snoc_pair_0, fin_snoc_pair_1, fin_snoc_pair_2]
    rw [hgf]
    exact ⟨fun ⟨z, hz, hy⟩ ↦ by rw [hy, hz], fun hy ↦ ⟨_, rfl, hy⟩⟩
  exact graphFun_eq_of_unique ((hiff _).mpr rfl) fun y' hy' ↦ (hiff y').mp hy'

/-- Graph formula for `t ↦ graphFun φ a t / rpowM anStarFamily anStarFamily_root_mem t q`. -/
noncomputable def divRpowGraphFormula {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2))
    (q : ℚ) : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2) :=
  ((substGraph φ (anStarVar 0) (anStarVar 2) ⊓
    (anStarVar 1 =' anStarDiv (anStarVar 2) (rpowTerm q (anStarVar 0)))).ex).toFormula

lemma graphFun_divRpowGraphFormula {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2)) (q : ℚ)
    {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M]
    [M ⊨ (realExpansionTheory anStarFamily).universalConsequences]
    (a : Fin m → M) (t : M) :
    graphFun (divRpowGraphFormula φ q) a t =
      graphFun φ a t / rpowM anStarFamily anStarFamily_root_mem t q := by
  have hiff : ∀ y : M, (divRpowGraphFormula φ q).Realize (Sum.elim a ![t, y]) ↔
      y = graphFun φ a t / rpowM anStarFamily anStarFamily_root_mem t q := fun y ↦ by
    simp only [divRpowGraphFormula, BoundedFormula.realize_toFormula, Sum.elim_comp_inl,
      Sum.elim_comp_inr, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_substGraph,
      BoundedFormula.realize_bdEqual, realize_anStarDiv, realize_rpowTerm, realize_anStarVar,
      fin_snoc_pair_0, fin_snoc_pair_1, fin_snoc_pair_2]
    exact ⟨fun ⟨z, hz, hy⟩ ↦ by rw [hy, hz], fun hy ↦ ⟨_, rfl, hy⟩⟩
  exact graphFun_eq_of_unique ((hiff _).mpr rfl) fun y' hy' ↦ (hiff y').mp hy'

/-- Graph formula for `t ↦ graphFun φ a t + c * rpowM ... t q`, with parameter `Fin.snoc a c`. -/
noncomputable def addRpowGraphFormula {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2))
    (q : ℚ) : (realExpansion anStarFamily).Formula (Fin (m + 1) ⊕ Fin 2) :=
  let φ' : L_anStar.Formula (Fin (m + 1) ⊕ Fin 2) := φ.relabel (Sum.map Fin.castSucc id)
  ((substGraph φ' (anStarVar 0) (anStarVar 2) ⊓
    (anStarVar 1 =' anStarAdd (anStarVar 2)
      (anStarMul (anStarFree (Fin.last m)) (rpowTerm q (anStarVar 0))))).ex).toFormula

lemma graphFun_addRpowGraphFormula {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2)) (q : ℚ)
    {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M]
    [M ⊨ (realExpansionTheory anStarFamily).universalConsequences]
    (a : Fin m → M) (c t : M) :
    graphFun (addRpowGraphFormula φ q) (Fin.snoc a c) t =
      graphFun φ a t + c * rpowM anStarFamily anStarFamily_root_mem t q := by
  have hgf : graphFun (φ.relabel (Sum.map Fin.castSucc id)) (Fin.snoc a c) t = graphFun φ a t := by
    rw [graphFun_relabel_param]; congr 1; ext i; simp
  have hiff : ∀ y : M, (addRpowGraphFormula φ q).Realize (Sum.elim (Fin.snoc a c) ![t, y]) ↔
      y = graphFun φ a t + c * rpowM anStarFamily anStarFamily_root_mem t q := fun y ↦ by
    simp only [addRpowGraphFormula, BoundedFormula.realize_toFormula, Sum.elim_comp_inl,
      Sum.elim_comp_inr, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_substGraph,
      BoundedFormula.realize_bdEqual, realize_anStarAdd, realize_anStarMul, realize_rpowTerm,
      realize_anStarVar, realize_anStarFree, Fin.snoc_last,
      fin_snoc_pair_0, fin_snoc_pair_1, fin_snoc_pair_2]
    rw [hgf]
    exact ⟨fun ⟨z, hz, hy⟩ ↦ by rw [hy, hz], fun hy ↦ ⟨_, rfl, hy⟩⟩
  exact graphFun_eq_of_unique ((hiff _).mpr rfl) fun y' hy' ↦ (hiff y').mp hy'

/-- Graph formula for `t ↦ graphFun φ a t⁻¹`. -/
noncomputable def compInvGraphFormula {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2)) :
    (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2) :=
  (substGraph φ (anStarInv (anStarVar 0)) (anStarVar 1)).toFormula

lemma graphFun_compInvGraphFormula {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2))
    {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M]
    [M ⊨ (realExpansionTheory anStarFamily).universalConsequences]
    (a : Fin m → M) (t : M) :
    graphFun (compInvGraphFormula φ) a t = graphFun φ a t⁻¹ := by
  have hiff : ∀ y : M, (compInvGraphFormula φ).Realize (Sum.elim a ![t, y]) ↔
      y = graphFun φ a t⁻¹ := fun y ↦ by
    simp only [compInvGraphFormula, BoundedFormula.realize_toFormula, Sum.elim_comp_inl,
      Sum.elim_comp_inr, realize_substGraph, realize_anStarInv, realize_anStarVar,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact graphFun_eq_of_unique ((hiff _).mpr rfl) fun y' hy' ↦ (hiff y').mp hy'

/-- Graph formula for `t ↦ graphFun φ a (-t)`. -/
noncomputable def compNegGraphFormula {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2)) :
    (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2) :=
  (substGraph φ (anStarNeg (anStarVar 0)) (anStarVar 1)).toFormula

lemma graphFun_compNegGraphFormula {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2))
    {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M]
    (a : Fin m → M) (t : M) :
    graphFun (compNegGraphFormula φ) a t = graphFun φ a (-t) := by
  have hiff : ∀ y : M, (compNegGraphFormula φ).Realize (Sum.elim a ![t, y]) ↔
      y = graphFun φ a (-t) := fun y ↦ by
    simp only [compNegGraphFormula, BoundedFormula.realize_toFormula, Sum.elim_comp_inl,
      Sum.elim_comp_inr, realize_substGraph, realize_anStarNeg, realize_anStarVar,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact graphFun_eq_of_unique ((hiff _).mpr rfl) fun y' hy' ↦ (hiff y').mp hy'

/-- Graph formula for `t ↦ t * (graphFun φ a)'(t)` (equal to `0` where not differentiable). -/
noncomputable def mulDerivGraphFormula {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2)) :
    (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2) :=
  ((subst2 (hasDerivFormula φ) (anStarVar 0) (anStarVar 2) ⊓
    (anStarVar 1 =' anStarMul (anStarVar 0) (anStarVar 2))).ex).toFormula

lemma graphFun_mulDerivGraphFormula_of_hasDerivAtM {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2))
    {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M]
    {a : Fin m → M} {t d : M} (hd : HasDerivAtM (graphFun φ a) d t) :
    graphFun (mulDerivGraphFormula φ) a t = t * d := by
  have hiff : ∀ y : M, (mulDerivGraphFormula φ).Realize (Sum.elim a ![t, y]) ↔
      y = t * d := fun y ↦ by
    simp only [mulDerivGraphFormula, BoundedFormula.realize_toFormula, Sum.elim_comp_inl,
      Sum.elim_comp_inr, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst2,
      realize_hasDerivFormula, BoundedFormula.realize_bdEqual, realize_anStarMul, realize_anStarVar,
      fin_snoc_pair_0, fin_snoc_pair_1, fin_snoc_pair_2]
    constructor
    · rintro ⟨d', hd', hy⟩
      rw [hy, hasDerivAtM_unique hd' hd]
    · intro hy; exact ⟨d, hd, hy⟩
  exact graphFun_eq_of_unique ((hiff _).mpr rfl) fun y' hy' ↦ (hiff y').mp hy'

/-- Graph formula for the local inverse of `graphFun φ a` restricted to the open interval
`{t | (if lo then u < t else True) ∧ (if hi then t < v else True)}`, with parameter
`Fin.snoc (Fin.snoc a u) v`. -/
noncomputable def localInvGraphFormula {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2))
    (lo hi : Bool) : (realExpansion anStarFamily).Formula (Fin (m + 2) ⊕ Fin 2) :=
  let φ' : L_anStar.Formula (Fin (m + 2) ⊕ Fin 2) :=
    φ.relabel (Sum.map (fun i ↦ i.castSucc.castSucc) id)
  let condLo : L_anStar.BoundedFormula (Fin (m + 2)) 2 :=
    if lo then anStarLt (anStarFree (Fin.last m).castSucc) (anStarVar 1) else ⊤
  let condHi : L_anStar.BoundedFormula (Fin (m + 2)) 2 :=
    if hi then anStarLt (anStarVar 1) (anStarFree (Fin.last (m + 1))) else ⊤
  (condLo ⊓ condHi ⊓ substGraph φ' (anStarVar 1) (anStarVar 0)).toFormula

lemma graphFun_localInvGraphFormula_apply {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2)) (lo hi : Bool)
    {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M]
    {a : Fin m → M} {u v t : M}
    (hlo : lo = true → u < t) (hhi : hi = true → t < v)
    (hinj : ∀ t' : M, (lo = true → u < t') → (hi = true → t' < v) →
      graphFun φ a t' = graphFun φ a t → t' = t) :
    graphFun (localInvGraphFormula φ lo hi) (Fin.snoc (Fin.snoc a u) v) (graphFun φ a t) = t := by
  let a2 : Fin (m + 2) → M := Fin.snoc (Fin.snoc a u) v
  let φ' : L_anStar.Formula (Fin (m + 2) ⊕ Fin 2) :=
    φ.relabel (Sum.map (fun i ↦ i.castSucc.castSucc) id)
  have hgf : ∀ z : M, graphFun φ' a2 z = graphFun φ a z := fun z ↦ by
    rw [graphFun_relabel_param]; congr 1; ext i; simp [a2]
  have hiff : ∀ y : M, (localInvGraphFormula φ lo hi).Realize
      (Sum.elim a2 ![graphFun φ a t, y]) ↔
      (lo = true → u < y) ∧ (hi = true → y < v) ∧ graphFun φ a y = graphFun φ a t := fun y ↦ by
    simp only [localInvGraphFormula, BoundedFormula.realize_toFormula, Sum.elim_comp_inl,
      Sum.elim_comp_inr, BoundedFormula.realize_inf, realize_substGraph]
    have h1 : (if lo then anStarLt (anStarFree (Fin.last m).castSucc) (anStarVar 1) else ⊤).Realize
        a2 ![graphFun φ a t, y] ↔ (lo = true → u < y) := by
      cases lo
      · simp
      · simp only [↓reduceIte, realize_anStarLt, realize_anStarFree, realize_anStarVar,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, true_imp_iff, a2,
          Fin.snoc_castSucc, Fin.snoc_last]
    have h2 : (if hi then anStarLt (anStarVar 1) (anStarFree (Fin.last (m + 1))) else ⊤).Realize
        a2 ![graphFun φ a t, y] ↔ (hi = true → y < v) := by
      cases hi
      · simp
      · simp only [↓reduceIte, realize_anStarLt, realize_anStarFree, realize_anStarVar,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, true_imp_iff, a2, Fin.snoc_last]
    have h3 : (Term.realize (Sum.elim a2 ![graphFun φ a t, y]) (anStarVar 0) =
        graphFun φ' a2 (Term.realize (Sum.elim a2 ![graphFun φ a t, y]) (anStarVar 1))) ↔
        graphFun φ a y = graphFun φ a t := by
      change graphFun φ a t = graphFun φ' a2 y ↔ _
      rw [hgf y, eq_comm]
    rw [h1, h2, h3, and_assoc]
  exact graphFun_eq_of_unique ((hiff t).mpr ⟨hlo, hhi, rfl⟩) fun t' ht' ↦ by
    obtain ⟨h1, h2, h3⟩ := (hiff t').mp ht'
    exact hinj t' h1 h2 h3

/-! ### 4. First-Order Transfer of Calculus Theorems for `graphFun` -/

/-- Monotonicity from nonnegative derivative on a closed interval `[u, v]` for `graphFun φ a`
in any ordered-field model `M ⊨ realExpansionTheory anStarFamily`. -/
theorem monotoneOn_of_hasDerivAtM_nonneg_graphFun {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2))
    {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M] [M ⊨ realExpansionTheory anStarFamily]
    {a : Fin m → M} {u v : M} (huv : u ≤ v)
    (hderiv : ∀ t : M, u ≤ t → t ≤ v → ∃ d : M, HasDerivAtM (graphFun φ a) d t ∧ 0 ≤ d) :
    graphFun φ a u ≤ graphFun φ a v := by
  let hyp : L_anStar.BoundedFormula (Fin m) 2 :=
    (anStarLe (anStarVar 0) (anStarVar 2) ⟹ anStarLe (anStarVar 2) (anStarVar 1) ⟹
      (subst2 (hasDerivFormula φ) (anStarVar 2) (anStarVar 3) ⊓
        anStarLe (anStarConst 0) (anStarVar 3)).ex).all
  let concl : L_anStar.BoundedFormula (Fin m) 2 :=
    (substGraph φ (anStarVar 0) (anStarVar 2) ⟹ substGraph φ (anStarVar 1) (anStarVar 3) ⟹
      anStarLe (anStarVar 2) (anStarVar 3)).all.all
  let body : L_anStar.BoundedFormula (Fin m) 2 :=
    anStarLe (anStarVar 0) (anStarVar 1) ⟹ hyp ⟹ concl
  have hσℝ : Sentence.Realize (M := ℝ) (anStarCloseAll body) := by
    rw [realize_anStarCloseAll]
    intro aR xs
    simp only [body, hyp, concl, BoundedFormula.realize_imp, BoundedFormula.realize_all,
      BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_anStarLe, realize_subst2,
      realize_hasDerivFormula, realize_substGraph, realize_anStarConst, realize_anStarVar,
      realEmbed_zero]
    intro hle hd yu yv hyu hyv
    have hyu' : yu = graphFun φ aR (xs 0) := hyu
    have hyv' : yv = graphFun φ aR (xs 1) := hyv
    rw [hyu', hyv']
    have hD : ∀ t ∈ Set.Icc (xs 0) (xs 1),
        ∃ d : ℝ, HasDerivAt (graphFun φ aR) d t ∧ 0 ≤ d := fun t ht ↦ by
      obtain ⟨d, hdt, hd0⟩ := hd t ht.1 ht.2
      exact ⟨d, hasDerivAtM_real_iff.mp hdt, hd0⟩
    have hcont : ContinuousOn (graphFun φ aR) (Set.Icc (xs 0) (xs 1)) := fun t ht ↦ by
      obtain ⟨d, hdt, _⟩ := hD t ht
      exact hdt.continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ (graphFun φ aR) (interior (Set.Icc (xs 0) (xs 1))) :=
      fun t ht ↦ by
        obtain ⟨d, hdt, _⟩ := hD t (interior_subset ht)
        exact hdt.differentiableAt.differentiableWithinAt
    have hnn : ∀ t ∈ interior (Set.Icc (xs 0) (xs 1)), 0 ≤ deriv (graphFun φ aR) t := fun t ht ↦ by
      obtain ⟨d, hdt, hd0⟩ := hD t (interior_subset ht)
      rwa [hdt.deriv]
    exact monotoneOn_of_deriv_nonneg (convex_Icc (xs 0) (xs 1)) hcont hdiff hnn
      ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  have hσM := (realize_anStarCloseAll body (M := M)).mp (realize_of_sentence_real hσℝ) a ![u, v]
  simp only [body, hyp, concl, BoundedFormula.realize_imp, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_anStarLe, realize_subst2,
    realize_hasDerivFormula, realize_substGraph, realize_anStarConst, realize_anStarVar,
    realEmbed_zero] at hσM
  exact hσM huv (fun t h1 h2 ↦ hderiv t h1 h2) (graphFun φ a u) (graphFun φ a v) rfl rfl

/-- Strict monotonicity from strictly positive derivative on `[u, v]` for `graphFun φ a`
in any ordered-field model `M ⊨ realExpansionTheory anStarFamily`. -/
theorem strictMonoOn_of_hasDerivAtM_pos_graphFun {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2))
    {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M] [M ⊨ realExpansionTheory anStarFamily]
    {a : Fin m → M} {u v : M} (huv : u < v)
    (hderiv : ∀ t : M, u ≤ t → t ≤ v → ∃ d : M, HasDerivAtM (graphFun φ a) d t ∧ 0 < d) :
    graphFun φ a u < graphFun φ a v := by
  let hyp : L_anStar.BoundedFormula (Fin m) 2 :=
    (anStarLe (anStarVar 0) (anStarVar 2) ⟹ anStarLe (anStarVar 2) (anStarVar 1) ⟹
      (subst2 (hasDerivFormula φ) (anStarVar 2) (anStarVar 3) ⊓
        anStarLt (anStarConst 0) (anStarVar 3)).ex).all
  let concl : L_anStar.BoundedFormula (Fin m) 2 :=
    (substGraph φ (anStarVar 0) (anStarVar 2) ⟹ substGraph φ (anStarVar 1) (anStarVar 3) ⟹
      anStarLt (anStarVar 2) (anStarVar 3)).all.all
  let body : L_anStar.BoundedFormula (Fin m) 2 :=
    anStarLt (anStarVar 0) (anStarVar 1) ⟹ hyp ⟹ concl
  have hσℝ : Sentence.Realize (M := ℝ) (anStarCloseAll body) := by
    rw [realize_anStarCloseAll]
    intro aR xs
    simp only [body, hyp, concl, BoundedFormula.realize_imp, BoundedFormula.realize_all,
      BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_anStarLe, realize_anStarLt,
      realize_subst2, realize_hasDerivFormula, realize_substGraph, realize_anStarConst,
      realize_anStarVar, realEmbed_zero]
    intro hlt hd yu yv hyu hyv
    have hyu' : yu = graphFun φ aR (xs 0) := hyu
    have hyv' : yv = graphFun φ aR (xs 1) := hyv
    rw [hyu', hyv']
    have hD : ∀ t ∈ Set.Icc (xs 0) (xs 1),
        ∃ d : ℝ, HasDerivAt (graphFun φ aR) d t ∧ 0 < d := fun t ht ↦ by
      obtain ⟨d, hdt, hd0⟩ := hd t ht.1 ht.2
      exact ⟨d, hasDerivAtM_real_iff.mp hdt, hd0⟩
    have hcont : ContinuousOn (graphFun φ aR) (Set.Icc (xs 0) (xs 1)) := fun t ht ↦ by
      obtain ⟨d, hdt, _⟩ := hD t ht
      exact hdt.continuousAt.continuousWithinAt
    have hpos : ∀ t ∈ interior (Set.Icc (xs 0) (xs 1)), 0 < deriv (graphFun φ aR) t := fun t ht ↦ by
      obtain ⟨d, hdt, hd0⟩ := hD t (interior_subset ht)
      rwa [hdt.deriv]
    exact strictMonoOn_of_deriv_pos (convex_Icc (xs 0) (xs 1)) hcont hpos
      ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  have hσM := (realize_anStarCloseAll body (M := M)).mp (realize_of_sentence_real hσℝ) a ![u, v]
  simp only [body, hyp, concl, BoundedFormula.realize_imp, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_anStarLe, realize_anStarLt,
    realize_subst2, realize_hasDerivFormula, realize_substGraph, realize_anStarConst,
    realize_anStarVar, realEmbed_zero] at hσM
  exact hσM huv (fun t h1 h2 ↦ hderiv t h1 h2) (graphFun φ a u) (graphFun φ a v) rfl rfl

/-- Constancy from zero derivative on `[u, v]` for `graphFun φ a`. -/
lemma isConst_of_hasDerivAtM_zero_graphFun {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2))
    {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M] [M ⊨ realExpansionTheory anStarFamily]
    {a : Fin m → M} {u v : M} (huv : u ≤ v)
    (hderiv : ∀ t : M, u ≤ t → t ≤ v → HasDerivAtM (graphFun φ a) 0 t) :
    graphFun φ a u = graphFun φ a v := by
  have h1 : graphFun φ a u ≤ graphFun φ a v :=
    monotoneOn_of_hasDerivAtM_nonneg_graphFun φ huv fun t h1 h2 ↦ ⟨0, hderiv t h1 h2, le_rfl⟩
  have h2 : graphFun (negGraphFormula φ) a u ≤ graphFun (negGraphFormula φ) a v := by
    refine monotoneOn_of_hasDerivAtM_nonneg_graphFun (negGraphFormula φ) huv fun t h1 h2 ↦ ?_
    refine ⟨0, ?_, le_rfl⟩
    have hneg : HasDerivAtM (fun s ↦ -graphFun φ a s) (-0) t :=
      hasDerivAtM_neg (hderiv t h1 h2)
    rw [neg_zero] at hneg
    exact hasDerivAtM_congr_eventually
      ⟨1, zero_lt_one, fun s _ ↦ (graphFun_negGraphFormula φ a s).symm⟩ hneg
  rw [graphFun_negGraphFormula, graphFun_negGraphFormula, neg_le_neg_iff] at h2
  exact le_antisymm h1 h2

/-- Intermediate value theorem on `[u, v]` for `graphFun φ a` in any ordered-field model
`M ⊨ realExpansionTheory anStarFamily`. -/
theorem ivt_graphFun {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2))
    {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M] [M ⊨ realExpansionTheory anStarFamily]
    {a : Fin m → M} {u v s : M} (huv : u ≤ v)
    (hcont : ∀ t : M, u ≤ t → t ≤ v → IsContAtM (graphFun φ a) t)
    (hbet : (graphFun φ a u ≤ s ∧ s ≤ graphFun φ a v) ∨
      (graphFun φ a v ≤ s ∧ s ≤ graphFun φ a u)) :
    ∃ t : M, u ≤ t ∧ t ≤ v ∧ graphFun φ a t = s := by
  let hcontF : L_anStar.BoundedFormula (Fin m) 3 :=
    (anStarLe (anStarVar 0) (anStarVar 3) ⟹ anStarLe (anStarVar 3) (anStarVar 1) ⟹
      subst1 (isContFormula φ) (anStarVar 3)).all
  let hbetF : L_anStar.BoundedFormula (Fin m) 3 :=
    (substGraph φ (anStarVar 0) (anStarVar 3) ⟹ substGraph φ (anStarVar 1) (anStarVar 4) ⟹
      ((anStarLe (anStarVar 3) (anStarVar 2) ⊓ anStarLe (anStarVar 2) (anStarVar 4)) ⊔
        (anStarLe (anStarVar 4) (anStarVar 2) ⊓ anStarLe (anStarVar 2) (anStarVar 3)))).all.all
  let conclF : L_anStar.BoundedFormula (Fin m) 3 :=
    (anStarLe (anStarVar 0) (anStarVar 3) ⊓ anStarLe (anStarVar 3) (anStarVar 1) ⊓
      substGraph φ (anStarVar 3) (anStarVar 2)).ex
  let body : L_anStar.BoundedFormula (Fin m) 3 :=
    anStarLe (anStarVar 0) (anStarVar 1) ⟹ hcontF ⟹ hbetF ⟹ conclF
  have hσℝ : Sentence.Realize (M := ℝ) (anStarCloseAll body) := by
    rw [realize_anStarCloseAll]
    intro aR xs
    simp only [body, hcontF, hbetF, conclF, BoundedFormula.realize_imp, BoundedFormula.realize_all,
      BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
      realize_anStarLe, realize_subst1, realize_isContFormula, realize_substGraph,
      realize_anStarVar]
    intro hle hc hb
    have hcontR : ContinuousOn (graphFun φ aR) (Set.Icc (xs 0) (xs 1)) := fun t ht ↦
      (isContAtM_real_iff.mp (hc t ht.1 ht.2)).continuousWithinAt
    rcases hb (graphFun φ aR (xs 0)) (graphFun φ aR (xs 1)) rfl rfl with h1 | h2
    · obtain ⟨t, ⟨ht1, ht2⟩, hts⟩ := intermediate_value_Icc hle hcontR h1
      exact ⟨t, ⟨ht1, ht2⟩, hts.symm⟩
    · obtain ⟨t, ⟨ht1, ht2⟩, hts⟩ := intermediate_value_Icc' hle hcontR h2
      exact ⟨t, ⟨ht1, ht2⟩, hts.symm⟩
  have hσM := (realize_anStarCloseAll body (M := M)).mp (realize_of_sentence_real hσℝ) a ![u, v, s]
  simp only [body, hcontF, hbetF, conclF, BoundedFormula.realize_imp, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    realize_anStarLe, realize_subst1, realize_isContFormula, realize_substGraph,
    realize_anStarVar] at hσM
  obtain ⟨t, ⟨ht1, ht2⟩, hts⟩ := hσM huv hcont (fun yu yv hyu hyv ↦ by
    have hyu' : yu = graphFun φ a u := hyu
    have hyv' : yv = graphFun φ a v := hyv
    rwa [hyu', hyv'])
  exact ⟨t, ht1, ht2, hts.symm⟩

/-- Every non-differentiability point of `graphFun φ a` (with `a : Fin m → A`) lies in `A`. -/
theorem finite_not_hasDerivAtM_graphFun {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2))
    {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M] [M ⊨ realExpansionTheory anStarFamily]
    (A : (realExpansion anStarFamily).Substructure M) (a : Fin m → A) :
    {t : M | ¬ ∃ d : M, HasDerivAtM (graphFun φ (fun i ↦ (a i : M))) d t} ⊆ (A : Set M) := by
  let body : L_anStar.BoundedFormula (Fin m) 2 :=
    anStarLt (anStarVar 0) (anStarVar 1) ⟹
      (anStarLt (anStarVar 0) (anStarVar 2) ⊓ anStarLt (anStarVar 2) (anStarVar 1) ⊓
        (subst2 (hasDerivFormula φ) (anStarVar 2) (anStarVar 3)).ex).ex
  have hσℝ : Sentence.Realize (M := ℝ) (anStarCloseAll body) := by
    rw [realize_anStarCloseAll]
    intro aR xs
    simp only [body, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, realize_anStarLt, realize_subst2, realize_hasDerivFormula,
      realize_anStarVar]
    intro hlt
    have hf_def : anStarOMinimalStructure.IsDefinableFun Set.univ
        (fun x : Fin 1 → ℝ ↦ graphFun φ aR (x 0)) := by
      have hfam := graphFun_isDefinableFun_real φ
      have huniv : anStarOMinimalStructure.IsDefinable (Set.univ : Set (Fin 1 → ℝ)) :=
        OMinimalStructure.IsDefinable.univ anStarOMinimalStructure 1
      let mp : (Fin 1 → ℝ) → (Fin (m + 1) → ℝ) := fun x ↦ Fin.snoc aR (x 0)
      have hmp : anStarOMinimalStructure.IsDefinableMap Set.univ mp :=
        ⟨huniv,
          Fin.lastCases
            ((OMinimalStructure.IsDefinableFun.proj huniv 0).congr fun _ _ ↦ by
              simp only [mp, Fin.snoc_last])
            (fun i ↦ (OMinimalStructure.IsDefinableFun.const huniv (aR i)).congr fun _ _ ↦ by
              simp only [mp, Fin.snoc_castSucc])⟩
      exact (hfam.comp_map hmp (Set.mapsTo_univ _ _)).congr fun x _ ↦ by
        simp only [Function.comp_apply, mp, Fin.init_snoc, Fin.snoc_last]
    obtain ⟨S, hSfin, hSan⟩ := exists_finite_not_analyticAt_of_definable_anStar hf_def
    have hinf : (Set.Ioo (xs 0) (xs 1)).Infinite := Set.Ioo_infinite hlt
    obtain ⟨t, htIoo, htS⟩ := (hinf.sdiff hSfin).nonempty
    have hdiff := (hSan t htS).differentiableAt.hasDerivAt
    exact ⟨t, ⟨htIoo.1, htIoo.2⟩, deriv (graphFun φ aR) t, hasDerivAtM_real_iff.mpr hdiff⟩
  have hdense : ∀ u v : M, u < v →
      ∃ t : M, u < t ∧ t < v ∧ ∃ d : M, HasDerivAtM (graphFun φ (fun i ↦ (a i : M))) d t := by
    intro u v huv
    have hM := (realize_anStarCloseAll body (M := M)).mp (realize_of_sentence_real hσℝ)
      (fun i ↦ (a i : M)) ![u, v]
    simp only [body, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, realize_anStarLt, realize_subst2, realize_hasDerivFormula,
      realize_anStarVar] at hM
    obtain ⟨t, ⟨h1, h2⟩, d, hd⟩ := hM huv
    exact ⟨t, h1, h2, d, hd⟩
  let S : Set M := {t : M | ¬ ∃ d : M, HasDerivAtM (graphFun φ (fun i ↦ (a i : M))) d t}
  have hSdef : (A : Set M).Definable₁ L_anStar S := by
    let ψ : L_anStar.BoundedFormula (Fin m) 1 := ∼(hasDerivFormula φ).ex
    have hEq : {t : M | ψ.Realize (fun i ↦ (a i : M)) ![t]} = S := by
      ext t
      simp only [Set.mem_ofPred_eq, S, ψ, BoundedFormula.realize_not, BoundedFormula.realize_ex]
      refine not_congr (exists_congr fun d ↦ ?_)
      have hsnoc : Fin.snoc (![t] : Fin 1 → M) d = ![t, d] := by ext j; fin_cases j <;> rfl
      rw [hsnoc, realize_hasDerivFormula]
    rw [← hEq]
    exact definable₁_of_boundedFormula_fin A ψ a
  have hSfin : S.Finite := by
    have hOmin := isOMinimal_of_models_anStar (M := M)
    obtain ⟨F, ℐ, hFfin, _, hIopen, hS_eq⟩ := hOmin.isFiniteUnionOfPointsAndIntervals_of_definable₁
      (hSdef.mono (Set.subset_univ _))
    have hnoIoo : ∀ u v : M, u < v → ¬ Set.Ioo u v ⊆ S := fun u v huv hsub ↦ by
      obtain ⟨t, h1, h2, hd⟩ := hdense u v huv
      exact hsub ⟨h1, h2⟩ hd
    have hIempty : ∀ I ∈ ℐ, I = ∅ := fun I hI ↦ by
      have hIsub : I ⊆ S := by
        rw [hS_eq]; exact (Set.subset_sUnion_of_mem hI).trans Set.subset_union_right
      rcases Set.isOpenIntervalOrRay_iff.mp (hIopen I hI) with
        rfl | rfl | ⟨v, rfl⟩ | ⟨u, rfl⟩ | ⟨u, v, rfl⟩
      · rfl
      · exact absurd (fun _ _ ↦ hIsub (Set.mem_univ _)) (hnoIoo 0 1 zero_lt_one)
      · exact absurd (fun t ht ↦ hIsub ht.2) (hnoIoo (v - 1) v (sub_one_lt v))
      · exact absurd (fun t ht ↦ hIsub ht.1) (hnoIoo u (u + 1) (lt_add_one u))
      · rcases lt_or_ge u v with huv | hvu
        · exact absurd hIsub (hnoIoo u v huv)
        · exact Set.Ioo_eq_empty_of_le hvu
    have hSsubF : S ⊆ F := by
      intro x hx
      rw [hS_eq] at hx
      rcases hx with hxF | ⟨I, hI, hxI⟩
      · exact hxF
      · rw [hIempty I hI] at hxI; exact hxI.elim
    exact hFfin.subset hSsubF
  exact finite_definable_subset_substructure_anStar A hSdef hSfin

/-- If `graphFun φ a` (`a : Fin m → A`) is monotone and bounded below on `(c₁, z)` (`c₁ ∈ A`,
`c₁ < z`), then its right limit at `c₁` exists and lies in `A`. -/
theorem exists_rightLim_in_substructure_graphFun {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2))
    {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M] [M ⊨ realExpansionTheory anStarFamily]
    (A : (realExpansion anStarFamily).Substructure M) (a : Fin m → A)
    {c₁ : M} (hc₁ : c₁ ∈ A) {z B : M} (hcz : c₁ < z)
    (hmono : ∀ x y : M, c₁ < x → x ≤ y → y < z →
      graphFun φ (fun i ↦ (a i : M)) x ≤ graphFun φ (fun i ↦ (a i : M)) y)
    (hbdd : ∀ t : M, c₁ < t → t < z → B ≤ graphFun φ (fun i ↦ (a i : M)) t) :
    ∃ l : M, l ∈ A ∧ HasRightLimAtM (graphFun φ (fun i ↦ (a i : M))) c₁ l := by
  let hmonoF : L_anStar.BoundedFormula (Fin m) 3 :=
    (anStarLt (anStarVar 0) (anStarVar 3) ⟹ anStarLe (anStarVar 3) (anStarVar 4) ⟹
      anStarLt (anStarVar 4) (anStarVar 1) ⟹
      substGraph φ (anStarVar 3) (anStarVar 5) ⟹ substGraph φ (anStarVar 4) (anStarVar 6) ⟹
      anStarLe (anStarVar 5) (anStarVar 6)).all.all.all.all
  let hbddF : L_anStar.BoundedFormula (Fin m) 3 :=
    (anStarLt (anStarVar 0) (anStarVar 3) ⟹ anStarLt (anStarVar 3) (anStarVar 1) ⟹
      substGraph φ (anStarVar 3) (anStarVar 4) ⟹
      anStarLe (anStarVar 2) (anStarVar 4)).all.all
  let conclF : L_anStar.BoundedFormula (Fin m) 3 :=
    (subst2 (hasRightLimFormula φ) (anStarVar 0) (anStarVar 3)).ex
  let body : L_anStar.BoundedFormula (Fin m) 3 :=
    anStarLt (anStarVar 0) (anStarVar 1) ⟹ hmonoF ⟹ hbddF ⟹ conclF
  have hσℝ : Sentence.Realize (M := ℝ) (anStarCloseAll body) := by
    rw [realize_anStarCloseAll]
    intro aR xs
    simp only [body, hmonoF, hbddF, conclF, BoundedFormula.realize_imp, BoundedFormula.realize_all,
      BoundedFormula.realize_ex, realize_anStarLt, realize_anStarLe, realize_substGraph,
      realize_subst2, realize_hasRightLimFormula, realize_anStarVar]
    intro hlt hm hb
    have hne : (Set.Ioo (xs 0) (xs 1)).Nonempty := Set.nonempty_Ioo.mpr hlt
    have hmonR : MonotoneOn (graphFun φ aR) (Set.Ioo (xs 0) (xs 1)) := fun x hx y hy hxy ↦
      hm x y (graphFun φ aR x) (graphFun φ aR y) hx.1 hxy hy.2 rfl rfl
    have hbddR : BddBelow (graphFun φ aR '' Set.Ioo (xs 0) (xs 1)) :=
      ⟨xs 2, by rintro _ ⟨t, ht, rfl⟩; exact hb t (graphFun φ aR t) ht.1 ht.2 rfl⟩
    exact ⟨sInf (graphFun φ aR '' Set.Ioo (xs 0) (xs 1)),
      hasRightLimAtM_real_iff.mpr (hmonR.tendsto_nhdsWithin_Ioo_right hne hbddR)⟩
  have hσM := (realize_anStarCloseAll body (M := M)).mp (realize_of_sentence_real hσℝ)
    (fun i ↦ (a i : M)) ![c₁, z, B]
  simp only [body, hmonoF, hbddF, conclF, BoundedFormula.realize_imp, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, realize_anStarLt, realize_anStarLe, realize_substGraph,
    realize_subst2, realize_hasRightLimFormula, realize_anStarVar] at hσM
  obtain ⟨l, hl⟩ := hσM hcz
    (fun x y yx yy h1 h2 h3 hyx hyy ↦ by
      have hyx' : yx = graphFun φ (fun i ↦ (a i : M)) x := hyx
      have hyy' : yy = graphFun φ (fun i ↦ (a i : M)) y := hyy
      rw [hyx', hyy']; exact hmono x y h1 h2 h3)
    (fun t yt h1 h2 hyt ↦ by
      have hyt' : yt = graphFun φ (fun i ↦ (a i : M)) t := hyt
      rw [hyt']; exact hbdd t h1 h2)
  have hlA : l ∈ A := by
    let a1 : Fin (m + 1) → A := Fin.snoc a ⟨c₁, hc₁⟩
    let φ' : L_anStar.Formula (Fin (m + 1) ⊕ Fin 2) := φ.relabel (Sum.map Fin.castSucc id)
    let ψ : L_anStar.BoundedFormula (Fin (m + 1)) 1 :=
      subst2 (hasRightLimFormula φ') (anStarFree (Fin.last m)) (anStarVar 0)
    have hgf : graphFun φ' (fun i ↦ (a1 i : M)) = graphFun φ (fun i ↦ (a i : M)) := by
      ext t; rw [graphFun_relabel_param]; congr 1; ext i; simp [a1]
    have hset : {y : M | ψ.Realize (fun i ↦ (a1 i : M)) ![y]} = {l} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, ψ, realize_subst2,
        realize_hasRightLimFormula, realize_anStarFree, realize_anStarVar, Matrix.cons_val_zero,
        a1, Fin.snoc_last]
      rw [hgf]
      exact ⟨fun hy ↦ hasRightLimAtM_unique hy hl, fun hy ↦ hy ▸ hl⟩
    have hdef : (A : Set M).Definable₁ L_anStar {l} := by
      rw [← hset]; exact definable₁_of_boundedFormula_fin A ψ a1
    exact finite_definable_subset_substructure_anStar A hdef (Set.finite_singleton l) rfl
  exact ⟨l, hlA, hl⟩

/-! ### 5. First-Order Transfer of Uniformity Schemas (A), (B), (C) -/

private lemma transfer_not_exists_pos_interval {m : ℕ}
    (inner : L_anStar.BoundedFormula (Fin m) 2)
    {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M] [M ⊨ realExpansionTheory anStarFamily]
    (hR : ¬ ∃ (aR : Fin m → ℝ) (d₁ : ℝ), 0 < d₁ ∧ ∀ t : ℝ, inner.Realize aR ![d₁, t]) :
    ¬ ∃ (a : Fin m → M) (d₁ : M), 0 < d₁ ∧ ∀ t : M, inner.Realize a ![d₁, t] := by
  let body : L_anStar.BoundedFormula (Fin m) 1 :=
    ∼(anStarLt (anStarConst 0) (anStarVar 0) ⊓ inner.all)
  have hσℝ : Sentence.Realize (M := ℝ) (anStarCloseAll body) := by
    rw [realize_anStarCloseAll]
    intro aR xs
    simp only [body, BoundedFormula.realize_not, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, realize_anStarLt, realize_anStarConst, realize_anStarVar,
      realEmbed_zero]
    rintro ⟨hd1, hall⟩
    refine hR ⟨aR, xs 0, hd1, fun t ↦ ?_⟩
    have hsnoc : Fin.snoc xs t = ![xs 0, t] := by ext j; fin_cases j <;> rfl
    simpa only [hsnoc] using hall t
  have hσM := (realize_anStarCloseAll body (M := M)).mp (realize_of_sentence_real hσℝ)
  rintro ⟨a, d₁, hd₁, hall⟩
  have hM := hσM a ![d₁]
  simp only [body, BoundedFormula.realize_not, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, realize_anStarLt, realize_anStarConst, realize_anStarVar,
    realEmbed_zero, Matrix.cons_val_zero] at hM
  refine hM ⟨hd₁, fun t ↦ ?_⟩
  have hsnoc : Fin.snoc (![d₁] : Fin 1 → M) t = ![d₁, t] := by ext j; fin_cases j <;> rfl
  simpa only [hsnoc] using hall t

/-- **Transfer of Uniformity Schema (A)** to any ordered-field model `M ⊨ T_an^*`. -/
theorem transfer_schemaA_graphFun {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2))
    {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M] [M ⊨ realExpansionTheory anStarFamily] :
    ∃ N : ℕ, ¬ ∃ (a : Fin m → M) (d₁ : M), 0 < d₁ ∧
      ∀ t : M, d₁ < t → t < dmmEmbed anStarFamily M 3 * d₁ →
        graphFun φ a t ≠ 0 ∧
        ∃ d : M, HasDerivAtM (graphFun φ a) d t ∧ (N : M) < |t * d / graphFun φ a t| := by
  obtain ⟨N, hN⟩ := exists_nat_not_logDeriv_gt_anStar (graphFun_isDefinableFun_real φ)
  refine ⟨N, ?_⟩
  let cond : L_anStar.BoundedFormula (Fin m) 4 :=
    substGraph φ (anStarVar 1) (anStarVar 2) ⊓ ∼(anStarVar 2 =' anStarConst 0) ⊓
      subst2 (hasDerivFormula φ) (anStarVar 1) (anStarVar 3) ⊓
      (anStarLt (anStarConst (N : ℝ)) (anStarDiv (anStarMul (anStarVar 1) (anStarVar 3))
          (anStarVar 2)) ⊔
        anStarLt (anStarConst (N : ℝ)) (anStarNeg (anStarDiv (anStarMul (anStarVar 1) (anStarVar 3))
          (anStarVar 2))))
  let inner : L_anStar.BoundedFormula (Fin m) 2 :=
    anStarLt (anStarVar 0) (anStarVar 1) ⟹
      anStarLt (anStarVar 1) (anStarMul (anStarConst 3) (anStarVar 0)) ⟹ cond.ex.ex
  have huc : M ⊨ (realExpansionTheory anStarFamily).universalConsequences :=
    models_universalConsequences_of_realExpansionTheory
  have hMno := transfer_not_exists_pos_interval inner (M := M) (by
    rintro ⟨aR, d₁, hd₁, hall⟩
    refine hN ⟨aR, d₁, hd₁, fun t ht ↦ ?_⟩
    have h1 := hall t
    simp only [inner, cond, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, BoundedFormula.realize_sup, BoundedFormula.realize_not,
      BoundedFormula.realize_bdEqual, realize_anStarLt, realize_substGraph, realize_subst2,
      realize_hasDerivFormula, realize_anStarConst, realize_anStarMul, realize_anStarDiv,
      realize_anStarNeg, realize_anStarVar, realEmbed_zero] at h1
    obtain ⟨y, d, ⟨⟨⟨hy, hne⟩, hd⟩, hlt⟩⟩ := h1 ht.1 ht.2
    have hy' : y = graphFun φ aR t := hy
    rw [hy'] at hne hlt
    refine ⟨hne, d, hasDerivAtM_real_iff.mp hd, ?_⟩
    rcases hlt with hpos | hneg
    · exact lt_of_lt_of_le hpos (le_abs_self _)
    · exact lt_of_lt_of_le hneg (neg_le_abs _))
  rintro ⟨a, d₁, hd₁, hall⟩
  refine hMno ⟨a, d₁, hd₁, fun t ↦ ?_⟩
  simp only [inner, cond, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_sup, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, realize_anStarLt, realize_substGraph, realize_subst2,
    realize_hasDerivFormula, realize_anStarConst, realize_anStarMul,
    @realize_anStarDiv M _ _ _ _ _ _ huc, realize_anStarNeg, realize_anStarVar,
    realEmbed_zero, @realEmbed_natCast anStarFamily M _ _ _ _ _ _ huc]
  intro ht1 ht2
  obtain ⟨hne, d, hd, hlt⟩ := hall t ht1 ht2
  refine ⟨graphFun φ a t, d, ⟨⟨⟨rfl, hne⟩, hd⟩, ?_⟩⟩
  rcases lt_or_ge (t * d / graphFun φ a t) 0 with hneg | hpos
  · right; rwa [abs_of_neg hneg] at hlt
  · left; rwa [abs_of_nonneg hpos] at hlt

/-- **Transfer of Uniformity Schema (B)** to any ordered-field model `M ⊨ T_an^*`. -/
theorem transfer_schemaB_graphFun {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2))
    {r : ℝ} (hr : ∀ q : ℚ, (q : ℝ) ≠ r)
    {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M] [M ⊨ realExpansionTheory anStarFamily] :
    ∃ (ε K : ℝ), 0 < ε ∧ 1 < K ∧ ¬ ∃ (a : Fin m → M) (d₁ : M), 0 < d₁ ∧
      ∀ t : M, d₁ < t → t < dmmEmbed anStarFamily M K * d₁ →
        graphFun φ a t ≠ 0 ∧
        ∃ d : M, HasDerivAtM (graphFun φ a) d t ∧
          |t * d / graphFun φ a t - dmmEmbed anStarFamily M r| <
            dmmEmbed anStarFamily M ε := by
  obtain ⟨ε, K, hε, hK, hno⟩ :=
    exists_eps_not_logDeriv_near_irrational_anStar (graphFun_isDefinableFun_real φ) hr
  refine ⟨ε, K, hε, hK, ?_⟩
  let inner : L_anStar.BoundedFormula (Fin m) 2 :=
    anStarLt (anStarVar 0) (anStarVar 1) ⟹
      anStarLt (anStarVar 1) (anStarMul (anStarConst K) (anStarVar 0)) ⟹
      (substGraph φ (anStarVar 1) (anStarVar 2) ⊓ ∼(anStarVar 2 =' anStarConst 0) ⊓
        subst2 (hasDerivFormula φ) (anStarVar 1) (anStarVar 3) ⊓
        anStarAbsLt (anStarSub (anStarDiv (anStarMul (anStarVar 1) (anStarVar 3)) (anStarVar 2))
          (anStarConst r)) (anStarConst ε)).ex.ex
  have huc : M ⊨ (realExpansionTheory anStarFamily).universalConsequences :=
    models_universalConsequences_of_realExpansionTheory
  have hMno := transfer_not_exists_pos_interval inner (M := M) (by
    rintro ⟨aR, d₁, hd₁, hall⟩
    refine hno ⟨aR, d₁, hd₁, fun t ht ↦ ?_⟩
    have h1 := hall t
    simp only [inner, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
      realize_anStarLt, realize_anStarAbsLt, realize_substGraph, realize_subst2,
      realize_hasDerivFormula, realize_anStarConst, realize_anStarMul, realize_anStarDiv,
      realize_anStarSub, realize_anStarVar, realEmbed_zero] at h1
    obtain ⟨y, d, ⟨⟨⟨hy, hne⟩, hd⟩, hlt⟩⟩ := h1 ht.1 ht.2
    have hy' : y = graphFun φ aR t := hy
    rw [hy'] at hne hlt
    exact ⟨hne, d, hasDerivAtM_real_iff.mp hd, hlt⟩)
  rintro ⟨a, d₁, hd₁, hall⟩
  refine hMno ⟨a, d₁, hd₁, fun t ↦ ?_⟩
  simp only [inner, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    realize_anStarLt, realize_anStarAbsLt, realize_substGraph, realize_subst2,
    realize_hasDerivFormula, realize_anStarConst, realize_anStarMul,
    @realize_anStarDiv M _ _ _ _ _ _ huc, realize_anStarSub, realize_anStarVar, realEmbed_zero]
  intro ht1 ht2
  obtain ⟨hne, d, hd, hlt⟩ := hall t ht1 ht2
  exact ⟨graphFun φ a t, d, ⟨⟨⟨rfl, hne⟩, hd⟩, hlt⟩⟩

/-- **Transfer of Uniformity Schema (C)** to any ordered-field model `M ⊨ T_an^*`. -/
theorem transfer_schemaC_graphFun {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2))
    {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M] [M ⊨ realExpansionTheory anStarFamily] :
    ∃ K : ℝ, 8 < K ∧ ¬ ∃ (a : Fin m → M) (d₁ : M), 0 < d₁ ∧
      ∀ t : M, d₁ < t → t < dmmEmbed anStarFamily M K * d₁ →
        ∃ d : M, HasDerivAtM (graphFun φ a) d t ∧
          dmmEmbed anStarFamily M (1 / 2 : ℝ) / t < d ∧
          d < dmmEmbed anStarFamily M (3 / 2 : ℝ) / t := by
  obtain ⟨K, hK, hno⟩ := exists_bound_not_deriv_near_inv_anStar (graphFun_isDefinableFun_real φ)
  refine ⟨K, hK, ?_⟩
  let inner : L_anStar.BoundedFormula (Fin m) 2 :=
    anStarLt (anStarVar 0) (anStarVar 1) ⟹
      anStarLt (anStarVar 1) (anStarMul (anStarConst K) (anStarVar 0)) ⟹
      (subst2 (hasDerivFormula φ) (anStarVar 1) (anStarVar 2) ⊓
        anStarLt (anStarDiv (anStarConst (1 / 2 : ℝ)) (anStarVar 1)) (anStarVar 2) ⊓
        anStarLt (anStarVar 2) (anStarDiv (anStarConst (3 / 2 : ℝ)) (anStarVar 1))).ex
  have huc : M ⊨ (realExpansionTheory anStarFamily).universalConsequences :=
    models_universalConsequences_of_realExpansionTheory
  have hMno := transfer_not_exists_pos_interval inner (M := M) (by
    rintro ⟨aR, d₁, hd₁, hall⟩
    refine hno ⟨aR, d₁, hd₁, fun t ht ↦ ?_⟩
    have h1 := hall t
    simp only [inner, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, realize_anStarLt, realize_subst2, realize_hasDerivFormula,
      realize_anStarConst, realize_anStarMul, realize_anStarDiv, realize_anStarVar] at h1
    obtain ⟨d, ⟨hd, h1⟩, h2⟩ := h1 ht.1 ht.2
    exact ⟨d, hasDerivAtM_real_iff.mp hd, h1, h2⟩)
  rintro ⟨a, d₁, hd₁, hall⟩
  refine hMno ⟨a, d₁, hd₁, fun t ↦ ?_⟩
  simp only [inner, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_anStarLt, realize_subst2, realize_hasDerivFormula,
    realize_anStarConst, realize_anStarMul, @realize_anStarDiv M _ _ _ _ _ _ huc,
    realize_anStarVar]
  intro ht1 ht2
  obtain ⟨d, hd, h1, h2⟩ := hall t ht1 ht2
  exact ⟨d, ⟨hd, h1⟩, h2⟩

end Real
