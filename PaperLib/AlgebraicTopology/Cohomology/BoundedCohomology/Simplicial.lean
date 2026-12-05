module

public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Point

import Mathlib.Analysis.Convex.Contractible

/-!
# Bounded Simplicial and Singular Cohomology and Homotopy Invariance

For a simplicial set or topological space $X$ and a seminormed $k$-module $V$ over a seminormed
commutative ring $k$ with bounded scalar multiplication, uniformly bounded cochains form a cochain
subcomplex $C_b^\bullet(X; V) \subseteq C^\bullet(X; V)$ with coboundary operator bound $(n + 2)$
in degree $n$. Its cohomology $H_b^n(X; V)$ carries Gromov's $\ell^\infty$-seminorm, $1$-Lipschitz
contravariant functoriality, and the canonical comparison homomorphism
$c^n \colon H_b^n(X; V) \to H^n(X; V)$. Combinatorial simplicial homotopies act on bounded cochains
with $(n + 1)$-prism operator bound, establishing homotopy invariance on topological spaces,
isometric isomorphisms under homotopy equivalences, contractible-space vanishing in positive
degrees, isometric degree-zero identification with $V$, and Euclidean-line witnesses.

## Main declarations

* `PaperLib.SSet.cochainComplex`, `PaperLib.SSet.cochainEval`, `PaperLib.SSet.mkCochain`,
  `PaperLib.SSet.cochain_ext`, `PaperLib.SSet.IsBoundedCochain`,
  `PaperLib.SSet.cochainSupSeminorm`, `PaperLib.SSet.boundedCochainSubmodule`.
* `PaperLib.SSet.boundedCochainComplex`, `PaperLib.SSet.boundedCochainInclusion`,
  `PaperLib.SSet.boundedCohomology`, `PaperLib.SSet.boundedCohomologyComparison`,
  `PaperLib.SSet.boundedCohomologySeminorm`, `PaperLib.SSet.boundedCochainMap`,
  `PaperLib.SSet.boundedCohomologyMap`,
  `PaperLib.SSet.boundedCohomologySeminorm_homologyMap_le_mul`.
* `PaperLib.TopCat.boundedSingularCochainComplex`, `PaperLib.TopCat.boundedSingularCohomology`,
  `PaperLib.TopCat.boundedSingularCohomologyMap`,
  `PaperLib.TopCat.boundedSingularCohomologyComparison`,
  `PaperLib.TopCat.boundedSingularCohomologySeminorm`.
* `PaperLib.CategoryTheory.SimplicialObject.Homotopy.cochainPrism`,
  `PaperLib.CategoryTheory.SimplicialObject.Homotopy.boundedCochainHomotopy`,
  `PaperLib.TopCat.Homotopy.congr_boundedSingularCohomologyMap`,
  `PaperLib.ContinuousMap.HomotopyEquiv.boundedSingularCohomologyIso`,
  `PaperLib.TopCat.isZero_boundedSingularCohomology_of_contractibleSpace`,
  `PaperLib.TopCat.boundedSingularCohomologyZeroEquiv`.
* `PaperLib.TopCat.constOneBoundedClassReal`, `PaperLib.TopCat.coordZeroCochainReal`.

## References

* M. Gromov, *Volume and bounded cohomology*, Inst. Hautes Études Sci. Publ. Math. 56 (1982),
  5–99.
* R. Frigerio, *Bounded cohomology of discrete groups*, Math. Surveys Monogr. 227, Amer. Math.
  Soc., Providence, RI, 2017, Chapters 5–7.
-/

public section
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open scoped Simplicial
universe u

namespace PaperLib.SSet
/-- The simplicial cochain complex `C^•(X; V) = Hom_k(C_•(X; k), V)` of a simplicial set `X` with
coefficients in a `k`-module `V`. -/
abbrev cochainComplex (X : _root_.SSet.{u}) (k V : Type u) [CommRing k] [AddCommGroup V]
    [Module k V] : CochainComplex (ModuleCat.{u} k) ℕ :=
  (X.chainComplex (ModuleCat.of k k)).linearYonedaObj k (ModuleCat.of k V)

section CochainEval
variable (X : _root_.SSet.{u}) {k V : Type u} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
/-- Evaluation of a simplicial `n`-cochain `φ ∈ C^n(X; V)` on the basis `n`-chain `1 · σ`. -/
def cochainEval (σ : X _⦋n⦌) (φ : (cochainComplex X k V).X n) : V :=
  ConcreteCategory.hom (X := (X.chainComplex (ModuleCat.of k k)).X n) (Y := ModuleCat.of k V) φ
    (X.ιChainComplex (R := ModuleCat.of k k) σ (1 : k))

/-- Definitional characterization of `PaperLib.SSet.cochainEval`. -/
theorem cochainEval_def (σ : X _⦋n⦌) (φ : (cochainComplex X k V).X n) : cochainEval X σ φ =
    ConcreteCategory.hom (X := (X.chainComplex (ModuleCat.of k k)).X n) (Y := ModuleCat.of k V) φ
      (X.ιChainComplex (R := ModuleCat.of k k) σ (1 : k)) := by rfl

variable (k) in
/-- Reconstructs a simplicial `n`-cochain in `C^n(X; V)` from its values `X_n → V`. -/
def mkCochain (f : X _⦋n⦌ → V) : (cochainComplex X k V).X n :=
  Cofan.IsColimit.desc (X.isColimitChainComplexXCofan (ModuleCat.of k k) n)
    fun σ ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton k V (f σ))

/-- Definitional characterization of `PaperLib.SSet.mkCochain`. -/
theorem mkCochain_def (f : X _⦋n⦌ → V) : mkCochain X k f =
    Cofan.IsColimit.desc (X.isColimitChainComplexXCofan (ModuleCat.of k k) n)
      fun σ ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton k V (f σ)) := by rfl

/-- Evaluating `PaperLib.SSet.mkCochain X k f` on an `n`-simplex `σ` recovers `f σ`. -/
@[simp, grind =] theorem cochainEval_mkCochain (f : X _⦋n⦌ → V) (σ : X _⦋n⦌) :
    cochainEval X σ (mkCochain X k f) = f σ :=
  (ConcreteCategory.congr_hom (Cofan.IsColimit.fac
    (X.isColimitChainComplexXCofan (ModuleCat.of k k) n)
    (fun σ ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton k V (f σ))) σ) (1 : k)).trans
    (one_smul k (f σ))

variable {X} in
/-- Two simplicial `n`-cochains in `C^n(X; V)` are equal when they agree on every `n`-simplex. -/
theorem cochain_ext {φ ψ : (cochainComplex X k V).X n}
    (h : ∀ σ : X _⦋n⦌, cochainEval X σ φ = cochainEval X σ ψ) : φ = ψ :=
  let ⟨_, rfl⟩ : ∃ a : (X.chainComplex (ModuleCat.of k k)).X n ⟶ ModuleCat.of k V, φ = a :=
    ⟨_, rfl⟩
  let ⟨_, rfl⟩ : ∃ b : (X.chainComplex (ModuleCat.of k k)).X n ⟶ ModuleCat.of k V, ψ = b :=
    ⟨_, rfl⟩
  X.chainComplex_hom_ext fun σ ↦ ModuleCat.hom_ext (LinearMap.ext_ring (h σ))

/-- Evaluating the zero simplicial `n`-cochain on any simplex yields `0`. -/
@[simp, grind =] theorem cochainEval_zero (σ : X _⦋n⦌) :
    cochainEval X σ (0 : (cochainComplex X k V).X n) = 0 := by rfl

/-- Evaluation of simplicial `n`-cochains is additive. -/
@[simp, grind =] theorem cochainEval_add (σ : X _⦋n⦌) (φ ψ : (cochainComplex X k V).X n) :
    cochainEval X σ (φ + ψ) = cochainEval X σ φ + cochainEval X σ ψ := by rfl

/-- Evaluation of simplicial `n`-cochains preserves subtraction. -/
@[simp, grind =] theorem cochainEval_sub (σ : X _⦋n⦌) (φ ψ : (cochainComplex X k V).X n) :
    cochainEval X σ (φ - ψ) = cochainEval X σ φ - cochainEval X σ ψ := by rfl

/-- Evaluation of simplicial `n`-cochains preserves negation. -/
@[simp, grind =] theorem cochainEval_neg (σ : X _⦋n⦌) (φ : (cochainComplex X k V).X n) :
    cochainEval X σ (-φ) = -cochainEval X σ φ := by rfl

/-- Evaluation of simplicial `n`-cochains preserves scalar multiplication. -/
@[simp, grind =] theorem cochainEval_smul (σ : X _⦋n⦌) (r : k) (φ : (cochainComplex X k V).X n) :
    cochainEval X σ (r • φ) = r • cochainEval X σ φ := by rfl

/-- Evaluates the simplicial coboundary of an `n`-cochain on an `(n + 1)`-simplex as the
alternating sum over its `(n + 2)` faces. -/
theorem cochainEval_d (τ : X _⦋n + 1⦌) (φ : (cochainComplex X k V).X n) :
    cochainEval X τ ((cochainComplex X k V).d n (n + 1) φ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • cochainEval X (X.δ i τ) φ := by
  obtain ⟨a, ha⟩ : ∃ a : (X.chainComplex (ModuleCat.of k k)).X n ⟶ ModuleCat.of k V, φ = a :=
    ⟨_, rfl⟩
  rw [cochainEval, TauCeti.ChainComplex.linearYonedaObj_d_apply, ha,
    ← ConcreteCategory.comp_apply, _root_.SSet.ιChainComplex_d_assoc]
  simp [cochainEval, Preadditive.sum_comp]

/-- Evaluates the pullback of a simplicial `n`-cochain along `f : X ⟶ Y` on an `n`-simplex `σ` by
evaluating on `f_n(σ)`. -/
theorem cochainEval_cochainComplexMap {Y : _root_.SSet.{u}} (f : X ⟶ Y) (σ : X _⦋n⦌)
    (φ : (cochainComplex Y k V).X n) : cochainEval X σ
      ((_root_.SSet.cochainComplexMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k V)
        f).f n φ) = cochainEval Y (f.app (Opposite.op ⦋n⦌) σ) φ := by
  obtain ⟨a, ha⟩ : ∃ a : (Y.chainComplex (ModuleCat.of k k)).X n ⟶ ModuleCat.of k V, φ = a :=
    ⟨_, rfl⟩
  rw [cochainEval, _root_.SSet.cochainComplexMap_f_apply, ha, ← ConcreteCategory.comp_apply,
    _root_.SSet.ι_chainComplexMap_f_assoc, ConcreteCategory.comp_apply]; rfl

/-- Evaluating the constant `0`-cochain with value `v` on any vertex `σ` returns `v`. -/
@[simp, grind =] theorem cochainEval_constCochain (v : V) (σ : X _⦋0⦌) :
    cochainEval X σ (X.constCochain (ModuleCat.ofHom (LinearMap.toSpanSingleton k V v)) :
      (cochainComplex X k V).X 0) = v :=
  (ConcreteCategory.congr_hom
    (_root_.SSet.ιChainComplex_constCochain X
      (ModuleCat.ofHom (LinearMap.toSpanSingleton k V v)) σ)
    (1 : k)).trans (one_smul k v)
end CochainEval

private lemma norm_neg_one_pow_zsmul {V : Type u} [SeminormedAddCommGroup V] (m : ℕ) (v : V) :
    ‖((-1 : ℤ) ^ m) • v‖ = ‖v‖ := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, mul_neg, mul_one, neg_zsmul, norm_neg, ih]

section BoundedCochains
variable (X : _root_.SSet.{u}) {k V : Type u} [SeminormedCommRing k] [SeminormedAddCommGroup V]
  [Module k V]
/-- Uniform boundedness of a simplicial `n`-cochain on `n`-simplices. -/
def IsBoundedCochain (n : ℕ) (φ : (cochainComplex X k V).X n) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : X _⦋n⦌, ‖cochainEval X σ φ‖ ≤ C

/-- Unfolding equivalence for `PaperLib.SSet.IsBoundedCochain`. -/
@[grind =] theorem isBoundedCochain_iff (n : ℕ) (φ : (cochainComplex X k V).X n) :
    IsBoundedCochain X n φ ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : X _⦋n⦌, ‖cochainEval X σ φ‖ ≤ C := Iff.rfl

/-- The `ℓ∞`-supremum seminorm `‖φ‖_∞ = sup ({0} ∪ {‖φ(e_σ)‖ : σ ∈ X_n})`. -/
def cochainSupSeminorm (n : ℕ) (φ : (cochainComplex X k V).X n) : ℝ :=
  sSup (insert 0 (Set.range fun σ : X _⦋n⦌ ↦ ‖cochainEval X σ φ‖))

/-- Definitional characterization of `PaperLib.SSet.cochainSupSeminorm`. -/
theorem cochainSupSeminorm_def (n : ℕ) (φ : (cochainComplex X k V).X n) :
    cochainSupSeminorm X n φ =
      sSup (insert 0 (Set.range fun σ : X _⦋n⦌ ↦ ‖cochainEval X σ φ‖)) := by rfl

/-- The `ℓ∞`-supremum seminorm of any simplicial cochain is nonnegative. -/
theorem cochainSupSeminorm_nonneg (n : ℕ) (φ : (cochainComplex X k V).X n) :
    0 ≤ cochainSupSeminorm X n φ := by
  by_cases h : BddAbove (insert (0 : ℝ) (Set.range fun σ : X _⦋n⦌ ↦ ‖cochainEval X σ φ‖))
  · exact le_csSup h (Set.mem_insert 0 _)
  · rw [cochainSupSeminorm, Real.sSup_of_not_bddAbove h]

/-- The `ℓ∞`-supremum seminorm of the zero simplicial `n`-cochain is `0`. -/
@[simp, grind =] theorem cochainSupSeminorm_zero (n : ℕ) :
    cochainSupSeminorm X n (0 : (cochainComplex X k V).X n) = 0 := by
  have hsub : insert (0 : ℝ) (Set.range fun σ : X _⦋n⦌ ↦
      ‖cochainEval X σ (0 : (cochainComplex X k V).X n)‖) = {0} := by ext x; simp [eq_comm]
  rw [cochainSupSeminorm, hsub, csSup_singleton]

/-- The `ℓ∞`-supremum seminorm on simplicial `n`-cochains is invariant under negation. -/
@[simp, grind =] theorem cochainSupSeminorm_neg (n : ℕ) (φ : (cochainComplex X k V).X n) :
    cochainSupSeminorm X n (-φ) = cochainSupSeminorm X n φ := by simp [cochainSupSeminorm]

/-- Every simplex evaluation of a bounded cochain is bounded in norm by `‖φ‖_∞`. -/
theorem norm_cochainEval_le_cochainSupSeminorm {n : ℕ} {φ : (cochainComplex X k V).X n}
    (hφ : IsBoundedCochain X n φ) (σ : X _⦋n⦌) :
    ‖cochainEval X σ φ‖ ≤ cochainSupSeminorm X n φ :=
  let ⟨C, hC, h⟩ := hφ
  le_csSup ⟨C, by rintro x (rfl | ⟨τ, rfl⟩); exacts [hC, h τ]⟩ (Set.mem_insert_of_mem 0 ⟨σ, rfl⟩)

/-- For a bounded cochain `φ` and `C ≥ 0`, `‖φ‖_∞ ≤ C ↔ ∀ σ, ‖φ(e_σ)‖ ≤ C`. -/
theorem cochainSupSeminorm_le_iff {n : ℕ} {φ : (cochainComplex X k V).X n}
    (hφ : IsBoundedCochain X n φ) {C : ℝ} (hC : 0 ≤ C) :
    cochainSupSeminorm X n φ ≤ C ↔ ∀ σ : X _⦋n⦌, ‖cochainEval X σ φ‖ ≤ C :=
  ⟨fun h σ ↦ (norm_cochainEval_le_cochainSupSeminorm X hφ σ).trans h, fun h ↦
    csSup_le ⟨0, Set.mem_insert 0 _⟩ (by rintro x (rfl | ⟨σ, rfl⟩); exacts [hC, h σ])⟩

/-- The zero simplicial `n`-cochain is bounded. -/
theorem isBoundedCochain_zero (n : ℕ) :
    IsBoundedCochain X n (0 : (cochainComplex X k V).X n) :=
  ⟨0, le_rfl, fun σ ↦ by rw [cochainEval_zero, norm_zero]⟩

/-- Bounded simplicial `n`-cochains are closed under negation. -/
theorem isBoundedCochain_neg {n : ℕ} {φ : (cochainComplex X k V).X n}
    (hφ : IsBoundedCochain X n φ) : IsBoundedCochain X n (-φ) :=
  let ⟨C, hC, h⟩ := hφ; ⟨C, hC, fun σ ↦ by simpa using h σ⟩

/-- Bounded simplicial `n`-cochains are closed under addition. -/
theorem isBoundedCochain_add {n : ℕ} {φ ψ : (cochainComplex X k V).X n}
    (hφ : IsBoundedCochain X n φ) (hψ : IsBoundedCochain X n ψ) :
    IsBoundedCochain X n (φ + ψ) :=
  let ⟨C₁, hC₁, h₁⟩ := hφ; let ⟨C₂, hC₂, h₂⟩ := hψ
  ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun σ ↦ (norm_add_le _ _).trans (add_le_add (h₁ σ) (h₂ σ))⟩

/-- Triangle inequality for the `ℓ∞`-supremum seminorm on bounded simplicial cochains. -/
theorem cochainSupSeminorm_add_le {n : ℕ} {φ ψ : (cochainComplex X k V).X n}
    (hφ : IsBoundedCochain X n φ) (hψ : IsBoundedCochain X n ψ) :
    cochainSupSeminorm X n (φ + ψ) ≤ cochainSupSeminorm X n φ + cochainSupSeminorm X n ψ :=
  (cochainSupSeminorm_le_iff X (isBoundedCochain_add X hφ hψ)
    (add_nonneg (cochainSupSeminorm_nonneg X n φ) (cochainSupSeminorm_nonneg X n ψ))).2 fun σ ↦
    (norm_add_le _ _).trans (add_le_add (norm_cochainEval_le_cochainSupSeminorm X hφ σ)
      (norm_cochainEval_le_cochainSupSeminorm X hψ σ))

private lemma norm_alternatingFaceSum_le {n : ℕ} {φ : (cochainComplex X k V).X n}
    (hφ : IsBoundedCochain X n φ) (τ : X _⦋n + 1⦌) :
    ‖∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • cochainEval X (X.δ i τ) φ‖ ≤
      (n + 2 : ℝ) * cochainSupSeminorm X n φ :=
  (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ (norm_neg_one_pow_zsmul i.val _).trans_le
    (norm_cochainEval_le_cochainSupSeminorm X hφ (X.δ i τ))).trans_eq (by simp [Nat.cast_add]))

/-- The simplicial coboundary preserves boundedness of cochains. -/
theorem isBoundedCochain_d (n : ℕ) {φ : (cochainComplex X k V).X n}
    (hφ : IsBoundedCochain X n φ) :
    IsBoundedCochain X (n + 1) ((cochainComplex X k V).d n (n + 1) φ) :=
  ⟨(n + 2 : ℝ) * cochainSupSeminorm X n φ,
    mul_nonneg (by positivity) (cochainSupSeminorm_nonneg X n φ),
    fun τ ↦ by rw [cochainEval_d]; exact norm_alternatingFaceSum_le X hφ τ⟩

/-- Operator bound `‖δ^n φ‖_∞ ≤ (n + 2) ‖φ‖_∞` for the simplicial coboundary. -/
theorem cochainSupSeminorm_d_le (n : ℕ) {φ : (cochainComplex X k V).X n}
    (hφ : IsBoundedCochain X n φ) :
    cochainSupSeminorm X (n + 1) ((cochainComplex X k V).d n (n + 1) φ) ≤
      (n + 2 : ℝ) * cochainSupSeminorm X n φ :=
  (cochainSupSeminorm_le_iff X (isBoundedCochain_d X n hφ)
    (mul_nonneg (by positivity) (cochainSupSeminorm_nonneg X n φ))).2 fun τ ↦ by
    rw [cochainEval_d]; exact norm_alternatingFaceSum_le X hφ τ

/-- Pulling back a bounded cochain along a morphism of simplicial sets preserves boundedness. -/
theorem isBoundedCochain_cochainComplexMap {Y : _root_.SSet.{u}} (f : X ⟶ Y) (n : ℕ)
    {φ : (cochainComplex Y k V).X n} (hφ : IsBoundedCochain Y n φ) : IsBoundedCochain X n
      ((_root_.SSet.cochainComplexMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k V)
        f).f n φ) :=
  ⟨cochainSupSeminorm Y n φ, cochainSupSeminorm_nonneg Y n φ, fun σ ↦ by
    rw [cochainEval_cochainComplexMap]; exact norm_cochainEval_le_cochainSupSeminorm Y hφ _⟩

/-- Pulling back a bounded cochain along a morphism of simplicial sets is `1`-Lipschitz. -/
theorem cochainSupSeminorm_cochainComplexMap_le {Y : _root_.SSet.{u}} (f : X ⟶ Y) (n : ℕ)
    {φ : (cochainComplex Y k V).X n} (hφ : IsBoundedCochain Y n φ) : cochainSupSeminorm X n
      ((_root_.SSet.cochainComplexMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k V)
        f).f n φ) ≤ cochainSupSeminorm Y n φ :=
  (cochainSupSeminorm_le_iff X (isBoundedCochain_cochainComplexMap X f n hφ)
    (cochainSupSeminorm_nonneg Y n φ)).2 fun σ ↦ by
    rw [cochainEval_cochainComplexMap]; exact norm_cochainEval_le_cochainSupSeminorm Y hφ _

/-- When `X_n` has a unique `n`-simplex, `‖φ‖_∞` equals the norm of evaluation at that simplex. -/
theorem cochainSupSeminorm_eq_norm_of_unique (n : ℕ) [Unique (X _⦋n⦌)]
    (φ : (cochainComplex X k V).X n) :
    cochainSupSeminorm X n φ = ‖cochainEval X default φ‖ := by
  have hset : insert (0 : ℝ) (Set.range fun σ : X _⦋n⦌ ↦ ‖cochainEval X σ φ‖) =
      {0, ‖cochainEval X default φ‖} := by ext x; simp [Unique.eq_default]
  rw [cochainSupSeminorm, hset, csSup_pair, max_eq_right (norm_nonneg _)]
end BoundedCochains

section BoundedComplexDefs
variable (X : _root_.SSet.{u}) (k V : Type u) [SeminormedCommRing k] [SeminormedAddCommGroup V]
  [Module k V] [IsBoundedSMul k V]
/-- The `k`-submodule `C_b^n(X; V) ⊆ C^n(X; V)` of bounded simplicial `n`-cochains. -/
def boundedCochainSubmodule (n : ℕ) : Submodule k ((cochainComplex X k V).X n) where
  carrier := Set.ofPred (IsBoundedCochain X n)
  zero_mem' := isBoundedCochain_zero X n
  add_mem' {_ _} hφ hψ := isBoundedCochain_add X hφ hψ
  smul_mem' r φ := fun ⟨C, hC, h⟩ ↦ ⟨‖r‖ * C, mul_nonneg (norm_nonneg r) hC, fun σ ↦
    (norm_smul_le r (cochainEval X σ φ)).trans (mul_le_mul_of_nonneg_left (h σ) (norm_nonneg r))⟩

/-- Membership in `PaperLib.SSet.boundedCochainSubmodule` is equivalent to
`PaperLib.SSet.IsBoundedCochain`. -/
@[simp, grind =] theorem mem_boundedCochainSubmodule {n : ℕ} {φ : (cochainComplex X k V).X n} :
    φ ∈ boundedCochainSubmodule X k V n ↔ IsBoundedCochain X n φ := Iff.rfl

/-- The cochain complex `C_b^•(X; V)` of bounded simplicial cochains of `X`. -/
@[expose] def boundedCochainComplex : CochainComplex (ModuleCat.{u} k) ℕ where
  X n := ModuleCat.of k (boundedCochainSubmodule X k V n)
  d i j := ModuleCat.ofHom ((((cochainComplex X k V).d i j).hom.comp
    (boundedCochainSubmodule X k V i).subtype).codRestrict (boundedCochainSubmodule X k V j)
      fun φ ↦ by
        by_cases hij : i + 1 = j
        · subst hij
          exact (mem_boundedCochainSubmodule X k V).2
            (isBoundedCochain_d X i ((mem_boundedCochainSubmodule X k V).1 φ.2))
        · rw [(cochainComplex X k V).shape i j (by simpa [ComplexShape.up_Rel] using hij)]
          exact (boundedCochainSubmodule X k V j).zero_mem)
  shape i j hij := by
    ext φ; change ((cochainComplex X k V).d i j).hom φ.1 = 0
    rw [(cochainComplex X k V).shape i j hij]; rfl
  d_comp_d' i j l _ _ := by ext φ; exact (cochainComplex X k V).d_comp_d_apply i j l φ.1

/-- The degreewise monomorphic cochain inclusion `ι : C_b^•(X; V) ↪ C^•(X; V)`. -/
def boundedCochainInclusion : boundedCochainComplex X k V ⟶ cochainComplex X k V where
  f n := ModuleCat.ofHom (X := (boundedCochainComplex X k V).X n) (Y := (cochainComplex X k V).X n)
    (boundedCochainSubmodule X k V n).subtype
  comm' _ _ _ := rfl

/-- Applying the degree-`n` component of `PaperLib.SSet.boundedCochainInclusion` returns the
underlying simplicial cochain. -/
@[simp, grind =] theorem boundedCochainInclusion_f_apply (n : ℕ)
    (φ : (boundedCochainComplex X k V).X n) :
    (boundedCochainInclusion X k V).f n φ = φ.1 := by rfl

/-- The underlying cochain of the differential in `PaperLib.SSet.boundedCochainComplex` agrees with
the differential in `PaperLib.SSet.cochainComplex`. -/
@[simp, grind =] theorem boundedCochainComplex_d_val (i j : ℕ)
    (φ : (boundedCochainComplex X k V).X i) :
    ((boundedCochainComplex X k V).d i j φ).1 = (cochainComplex X k V).d i j φ.1 := rfl

/-- Every degreewise component of `PaperLib.SSet.boundedCochainInclusion` is a monomorphism. -/
instance mono_boundedCochainInclusion_f (n : ℕ) : Mono ((boundedCochainInclusion X k V).f n) :=
  (ModuleCat.mono_iff_injective _).2 fun _ _ hxy ↦ Subtype.ext hxy

/-- Bounded simplicial cohomology `H_b^n(X; V) := H^n(C_b^•(X; V))` as a `k`-module. -/
abbrev boundedCohomology (n : ℕ) : ModuleCat.{u} k := (boundedCochainComplex X k V).homology n

/-- The canonical comparison homomorphism `c^n : H_b^n(X; V) ⟶ H^n(X; V)`. -/
def boundedCohomologyComparison (n : ℕ) :
    boundedCohomology X k V n ⟶ (cochainComplex X k V).homology n :=
  HomologicalComplex.homologyMap (boundedCochainInclusion X k V) n

/-- Definitional characterization of `PaperLib.SSet.boundedCohomologyComparison`. -/
theorem boundedCohomologyComparison_def (n : ℕ) : boundedCohomologyComparison X k V n =
    HomologicalComplex.homologyMap (boundedCochainInclusion X k V) n := by rfl
end BoundedComplexDefs

section BoundedSeminormAndMap
variable (X : _root_.SSet.{u}) {k V : Type u} [SeminormedCommRing k] [SeminormedAddCommGroup V]
  [Module k V] [IsBoundedSMul k V]
/-- Gromov's `ℓ∞`-seminorm `‖α‖_∞ = inf {‖φ‖_∞ : φ ∈ Z_b^n(X; V), [φ]_b = α}` on `H_b^n(X; V)`. -/
def boundedCohomologySeminorm {n : ℕ} (α : boundedCohomology X k V n) : ℝ :=
  ⨅ z : {z : (boundedCochainComplex X k V).cycles n //
      (boundedCochainComplex X k V).homologyπ n z = α},
    cochainSupSeminorm X n ((boundedCochainComplex X k V).iCycles n z.1).1

/-- Definitional characterization of `PaperLib.SSet.boundedCohomologySeminorm`. -/
theorem boundedCohomologySeminorm_def {n : ℕ} (α : boundedCohomology X k V n) :
    boundedCohomologySeminorm X α = ⨅ z : {z : (boundedCochainComplex X k V).cycles n //
      (boundedCochainComplex X k V).homologyπ n z = α},
      cochainSupSeminorm X n ((boundedCochainComplex X k V).iCycles n z.1).1 := by
  rw [boundedCohomologySeminorm]

private lemma nonempty_boundedCocycleRep {n : ℕ} (α : boundedCohomology X k V n) :
    Nonempty {z : (boundedCochainComplex X k V).cycles n //
      (boundedCochainComplex X k V).homologyπ n z = α} :=
  let ⟨z, hz⟩ := (boundedCochainComplex X k V).moduleCat_homologyπ_surjective n α; ⟨⟨z, hz⟩⟩

/-- Gromov's `ℓ∞`-seminorm is at most the supremum seminorm of any representing bounded cocycle. -/
theorem boundedCohomologySeminorm_le_cochainSupSeminorm {n : ℕ} {α : boundedCohomology X k V n}
    (z : (boundedCochainComplex X k V).cycles n)
    (hz : (boundedCochainComplex X k V).homologyπ n z = α) : boundedCohomologySeminorm X α ≤
      cochainSupSeminorm X n ((boundedCochainComplex X k V).iCycles n z).1 := by
  rw [boundedCohomologySeminorm_def]
  exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ cochainSupSeminorm_nonneg X n _⟩
    (⟨z, hz⟩ : {w // (boundedCochainComplex X k V).homologyπ n w = α})

/-- Gromov's `ℓ∞`-seminorm on bounded simplicial cohomology is nonnegative. -/
theorem boundedCohomologySeminorm_nonneg {n : ℕ} (α : boundedCohomology X k V n) :
    0 ≤ boundedCohomologySeminorm X α := by
  have := nonempty_boundedCocycleRep X α
  rw [boundedCohomologySeminorm_def]; exact le_ciInf fun _ ↦ cochainSupSeminorm_nonneg X n _

/-- A bound `x ≤ C * ‖φ‖_∞` (`C ≥ 0`) on every bounded cocycle representing `α` gives
`x ≤ C * ‖α‖_∞`. -/
theorem le_mul_boundedCohomologySeminorm {n : ℕ} {α : boundedCohomology X k V n} {x C : ℝ}
    (hC : 0 ≤ C) (h : ∀ z : (boundedCochainComplex X k V).cycles n,
      (boundedCochainComplex X k V).homologyπ n z = α →
        x ≤ C * cochainSupSeminorm X n ((boundedCochainComplex X k V).iCycles n z).1) :
    x ≤ C * boundedCohomologySeminorm X α := by
  have := nonempty_boundedCocycleRep X α
  rw [boundedCohomologySeminorm_def, Real.mul_iInf_of_nonneg hC]; exact le_ciInf fun z ↦ h z.1 z.2

/-- A lower bound on `‖φ‖_∞` for every bounded cocycle representing `α` bounds `‖α‖_∞` below. -/
theorem le_boundedCohomologySeminorm {n : ℕ} {α : boundedCohomology X k V n} {x : ℝ}
    (h : ∀ z : (boundedCochainComplex X k V).cycles n,
      (boundedCochainComplex X k V).homologyπ n z = α →
        x ≤ cochainSupSeminorm X n ((boundedCochainComplex X k V).iCycles n z).1) :
    x ≤ boundedCohomologySeminorm X α := by
  simpa using le_mul_boundedCohomologySeminorm X zero_le_one fun z hz ↦ by simpa using h z hz

/-- Whenever `‖α‖_∞ < r`, some bounded cocycle representing `α` has supremum seminorm `< r`. -/
theorem exists_cochainSupSeminorm_lt {n : ℕ} {α : boundedCohomology X k V n} {r : ℝ}
    (h : boundedCohomologySeminorm X α < r) : ∃ z : (boundedCochainComplex X k V).cycles n,
      (boundedCochainComplex X k V).homologyπ n z = α ∧
        cochainSupSeminorm X n ((boundedCochainComplex X k V).iCycles n z).1 < r := by
  have := nonempty_boundedCocycleRep X α; rw [boundedCohomologySeminorm_def] at h
  obtain ⟨z, hz⟩ := exists_lt_of_ciInf_lt h; exact ⟨z.1, z.2, hz⟩

variable (k V) in
/-- The zero bounded cohomology class has Gromov `ℓ∞`-seminorm `0`. -/
@[simp, grind =] theorem boundedCohomologySeminorm_zero (n : ℕ) :
    boundedCohomologySeminorm X (0 : boundedCohomology X k V n) = 0 := by
  have h0 : ((boundedCochainComplex X k V).iCycles n 0).1 = 0 := by rw [map_zero]; rfl
  refine le_antisymm ?_ (boundedCohomologySeminorm_nonneg X 0)
  exact (boundedCohomologySeminorm_le_cochainSupSeminorm X 0 (map_zero _)).trans_eq
    (by rw [h0, cochainSupSeminorm_zero])

/-- Gromov's `ℓ∞`-seminorm on bounded simplicial cohomology is invariant under negation. -/
@[simp, grind =] theorem boundedCohomologySeminorm_neg {n : ℕ} (α : boundedCohomology X k V n) :
    boundedCohomologySeminorm X (-α) = boundedCohomologySeminorm X α := by
  have hle (β : boundedCohomology X k V n) :
      boundedCohomologySeminorm X (-β) ≤ boundedCohomologySeminorm X β :=
    le_boundedCohomologySeminorm X fun z hz ↦
      (boundedCohomologySeminorm_le_cochainSupSeminorm X (-z) (by rw [map_neg, hz])).trans_eq
        (by rw [show ((boundedCochainComplex X k V).iCycles n (-z)).1 =
          -((boundedCochainComplex X k V).iCycles n z).1 by rw [map_neg]; rfl,
          cochainSupSeminorm_neg])
  exact le_antisymm (hle α) (by simpa using hle (-α))

/-- Triangle inequality for Gromov's `ℓ∞`-seminorm on bounded simplicial cohomology. -/
theorem boundedCohomologySeminorm_add_le {n : ℕ} (α β : boundedCohomology X k V n) :
    boundedCohomologySeminorm X (α + β) ≤
      boundedCohomologySeminorm X α + boundedCohomologySeminorm X β := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨z, hz, hzε⟩ := exists_cochainSupSeminorm_lt X (α := α)
    (r := boundedCohomologySeminorm X α + ε / 2) (by linarith)
  obtain ⟨w, hw, hwε⟩ := exists_cochainSupSeminorm_lt X (α := β)
    (r := boundedCohomologySeminorm X β + ε / 2) (by linarith)
  have hzw : ((boundedCochainComplex X k V).iCycles n (z + w)).1 =
      ((boundedCochainComplex X k V).iCycles n z).1 +
        ((boundedCochainComplex X k V).iCycles n w).1 := by rw [map_add]; rfl
  have hadd : cochainSupSeminorm X n ((boundedCochainComplex X k V).iCycles n (z + w)).1 ≤
      cochainSupSeminorm X n ((boundedCochainComplex X k V).iCycles n z).1 +
        cochainSupSeminorm X n ((boundedCochainComplex X k V).iCycles n w).1 := by
    rw [hzw]; exact cochainSupSeminorm_add_le X
      ((boundedCochainComplex X k V).iCycles n z).2 ((boundedCochainComplex X k V).iCycles n w).2
  exact (boundedCohomologySeminorm_le_cochainSupSeminorm X (z + w)
    (by rw [map_add, hz, hw])).trans_lt (by linarith)

variable {X} in
/-- Bounded cochain map `Φ` with `‖Φ_n(φ)‖_∞ ≤ C * ‖φ‖_∞` (`C ≥ 0`) is `C`-Lipschitz on `H_b^n`. -/
theorem boundedCohomologySeminorm_homologyMap_le_mul {Y : _root_.SSet.{u}}
    {W : Type u} [SeminormedAddCommGroup W] [Module k W] [IsBoundedSMul k W]
    (Φ : boundedCochainComplex Y k W ⟶ boundedCochainComplex X k V) {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hΦ : ∀ φ : (boundedCochainComplex Y k W).X n,
      cochainSupSeminorm X n (Φ.f n φ).1 ≤ C * cochainSupSeminorm Y n φ.1)
    (α : boundedCohomology Y k W n) :
    boundedCohomologySeminorm X (HomologicalComplex.homologyMap Φ n α) ≤
      C * boundedCohomologySeminorm Y α := by
  refine le_mul_boundedCohomologySeminorm Y hC fun z hz ↦ ?_
  have hπ := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality Φ n) z
  have hi := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i Φ n) z
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hz] at hπ
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hi
  exact (boundedCohomologySeminorm_le_cochainSupSeminorm X _ hπ.symm).trans (hi ▸ hΦ _)

variable {X} in
/-- Contravariant cochain map `f^* : C_b^•(Y; V) ⟶ C_b^•(X; V)` induced by `f : X ⟶ Y`. -/
def boundedCochainMap {Y : _root_.SSet.{u}} (f : X ⟶ Y) :
    boundedCochainComplex Y k V ⟶ boundedCochainComplex X k V where
  f n := ModuleCat.ofHom (X := (boundedCochainComplex Y k V).X n)
    (Y := (boundedCochainComplex X k V).X n)
    (((_root_.SSet.cochainComplexMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k V)
      f).f n).hom.comp (boundedCochainSubmodule Y k V n).subtype |>.codRestrict
        (boundedCochainSubmodule X k V n) fun φ ↦
          isBoundedCochain_cochainComplexMap X f n φ.2)
  comm' i j _ := by
    ext φ; apply Subtype.ext
    exact HomologicalComplex.Hom.comm_apply (_root_.SSet.cochainComplexMap f) i j φ.1

variable {X} in
/-- The underlying cochain of `PaperLib.SSet.boundedCochainMap f` agrees with
`SSet.cochainComplexMap f`. -/
@[simp, grind =] theorem boundedCochainMap_f_val {Y : _root_.SSet.{u}} (f : X ⟶ Y) (n : ℕ)
    (φ : (boundedCochainComplex Y k V).X n) :
    ((boundedCochainMap (k := k) (V := V) f).f n φ).1 =
      (_root_.SSet.cochainComplexMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k V)
        f).f n φ.1 := by
  rfl

variable {X} in
/-- Naturality of `PaperLib.SSet.boundedCochainInclusion` with respect to
`PaperLib.SSet.boundedCochainMap`. -/
@[reassoc (attr := simp)] theorem boundedCochainMap_comp_inclusion {Y : _root_.SSet.{u}}
    (f : X ⟶ Y) :
    boundedCochainMap (k := k) (V := V) f ≫ boundedCochainInclusion X k V =
      boundedCochainInclusion Y k V ≫
        _root_.SSet.cochainComplexMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k V)
          f := by
  ext n φ; rfl

/-- The identity simplicial map induces the identity on bounded cochain complexes. -/
@[simp, grind =] theorem boundedCochainMap_id :
    boundedCochainMap (k := k) (V := V) (𝟙 X) = 𝟙 (boundedCochainComplex X k V) := by
  ext n φ; apply Subtype.ext
  change (_root_.SSet.cochainComplexMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k V)
    (𝟙 X)).f n φ.1 = φ.1; simp

variable {X} in
/-- Contravariant functoriality of `PaperLib.SSet.boundedCochainMap` under composition of
simplicial maps. -/
@[reassoc] theorem boundedCochainMap_comp {Y Z : _root_.SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    boundedCochainMap (k := k) (V := V) (f ≫ g) =
      boundedCochainMap g ≫ boundedCochainMap f := by
  ext n φ; apply Subtype.ext; exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
    (_root_.SSet.cochainComplexMap_comp (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k V)
      f g) n) φ.1

variable {X} in
/-- Contravariant homomorphism `f^* : H_b^n(Y; V) ⟶ H_b^n(X; V)` induced by `f : X ⟶ Y`. -/
abbrev boundedCohomologyMap {Y : _root_.SSet.{u}} (f : X ⟶ Y) (n : ℕ) :
    boundedCohomology Y k V n ⟶ boundedCohomology X k V n :=
  HomologicalComplex.homologyMap (boundedCochainMap f) n

/-- The identity simplicial map induces the identity on bounded simplicial cohomology. -/
@[simp] theorem boundedCohomologyMap_id (n : ℕ) :
    boundedCohomologyMap (k := k) (V := V) (𝟙 X) n = 𝟙 (boundedCohomology X k V n) := by
  rw [boundedCohomologyMap, boundedCochainMap_id, HomologicalComplex.homologyMap_id]

variable {X} in
/-- Contravariant functoriality of `PaperLib.SSet.boundedCohomologyMap` under composition. -/
@[reassoc] theorem boundedCohomologyMap_comp {Y Z : _root_.SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (n : ℕ) :
    boundedCohomologyMap (k := k) (V := V) (f ≫ g) n =
      boundedCohomologyMap g n ≫ boundedCohomologyMap f n := by
  rw [boundedCohomologyMap, boundedCochainMap_comp, HomologicalComplex.homologyMap_comp]

variable {X} in
/-- Naturality of `c^n : H_b^n(-; V) ⟶ H^n(-; V)` with respect to simplicial maps. -/
@[reassoc] theorem boundedCohomologyMap_comp_comparison {Y : _root_.SSet.{u}} (f : X ⟶ Y) (n : ℕ) :
    boundedCohomologyMap (k := k) (V := V) f n ≫ boundedCohomologyComparison X k V n =
      boundedCohomologyComparison Y k V n ≫ HomologicalComplex.homologyMap
        (_root_.SSet.cochainComplexMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k V)
          f) n := by
  rw [boundedCohomologyComparison_def, boundedCohomologyComparison_def,
    ← HomologicalComplex.homologyMap_comp, boundedCochainMap_comp_inclusion,
    HomologicalComplex.homologyMap_comp]

variable {X} in
/-- Pullback along any morphism of simplicial sets is `1`-Lipschitz for Gromov's `ℓ∞`-seminorm. -/
theorem boundedCohomologySeminorm_map_le {Y : _root_.SSet.{u}} (f : X ⟶ Y) (n : ℕ)
    (α : boundedCohomology Y k V n) :
    boundedCohomologySeminorm X (boundedCohomologyMap f n α) ≤
      boundedCohomologySeminorm Y α := by
  simpa using boundedCohomologySeminorm_homologyMap_le_mul (boundedCochainMap f) zero_le_one
    (fun φ ↦ by simpa using cochainSupSeminorm_cochainComplexMap_le X f n φ.2) α
end BoundedSeminormAndMap
end PaperLib.SSet

namespace PaperLib.TopCat
section BoundedSingular
variable (X : _root_.TopCat.{u}) (k V : Type u) [SeminormedCommRing k] [SeminormedAddCommGroup V]
  [Module k V] [IsBoundedSMul k V]
/-- The bounded singular cochain complex `C_b^•(X; V)` of a topological space `X`. -/
abbrev boundedSingularCochainComplex : CochainComplex (ModuleCat.{u} k) ℕ :=
  PaperLib.SSet.boundedCochainComplex (_root_.TopCat.toSSet.obj X) k V

/-- Bounded singular cohomology `H_b^n(X; V)` of a topological space `X` in degree `n`. -/
abbrev boundedSingularCohomology (n : ℕ) : ModuleCat.{u} k :=
  PaperLib.SSet.boundedCohomology (_root_.TopCat.toSSet.obj X) k V n

/-- The canonical singular comparison homomorphism `c^n : H_b^n(X; V) ⟶ H^n(X; V)`. -/
abbrev boundedSingularCohomologyComparison (n : ℕ) : boundedSingularCohomology X k V n ⟶
    X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k V) n :=
  PaperLib.SSet.boundedCohomologyComparison (_root_.TopCat.toSSet.obj X) k V n
variable {X k V}
/-- Contravariant cochain map `f^* : C_b^•(Y; V) ⟶ C_b^•(X; V)` induced by `f : X ⟶ Y`. -/
abbrev boundedSingularCochainMap {Y : _root_.TopCat.{u}} (f : X ⟶ Y) :
    boundedSingularCochainComplex Y k V ⟶ boundedSingularCochainComplex X k V :=
  PaperLib.SSet.boundedCochainMap (_root_.TopCat.toSSet.map f)

/-- Contravariant homomorphism `f^* : H_b^n(Y; V) ⟶ H_b^n(X; V)` induced by `f : X ⟶ Y`. -/
protected abbrev boundedSingularCohomologyMap {Y : _root_.TopCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    boundedSingularCohomology Y k V n ⟶ boundedSingularCohomology X k V n :=
  PaperLib.SSet.boundedCohomologyMap (_root_.TopCat.toSSet.map f) n

/-- The identity continuous map induces the identity on bounded singular cohomology. -/
@[simp] theorem boundedSingularCohomologyMap_id (X : _root_.TopCat.{u}) (n : ℕ) :
    PaperLib.TopCat.boundedSingularCohomologyMap (k := k) (V := V) (𝟙 X) n =
      𝟙 (boundedSingularCohomology X k V n) := by
  rw [PaperLib.TopCat.boundedSingularCohomologyMap, CategoryTheory.Functor.map_id,
    PaperLib.SSet.boundedCohomologyMap_id]

/-- Contravariant functoriality of `PaperLib.TopCat.boundedSingularCohomologyMap` under
composition. -/
@[reassoc] theorem boundedSingularCohomologyMap_comp {X Y Z : _root_.TopCat.{u}} (f : X ⟶ Y)
    (g : Y ⟶ Z) (n : ℕ) :
    PaperLib.TopCat.boundedSingularCohomologyMap (k := k) (V := V) (f ≫ g) n =
      PaperLib.TopCat.boundedSingularCohomologyMap g n ≫
        PaperLib.TopCat.boundedSingularCohomologyMap f n := by
  rw [PaperLib.TopCat.boundedSingularCohomologyMap, Functor.map_comp,
    PaperLib.SSet.boundedCohomologyMap_comp]

/-- Naturality of the singular comparison homomorphism `c^n : H_b^n(-; V) ⟶ H^n(-; V)` with
respect to continuous maps. -/
@[reassoc] theorem boundedSingularCohomologyMap_comp_comparison {X Y : _root_.TopCat.{u}}
    (f : X ⟶ Y) (n : ℕ) :
    PaperLib.TopCat.boundedSingularCohomologyMap (k := k) (V := V) f n ≫
      boundedSingularCohomologyComparison X k V n =
      boundedSingularCohomologyComparison Y k V n ≫
      _root_.TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
        (M := ModuleCat.of k V) f n :=
  PaperLib.SSet.boundedCohomologyMap_comp_comparison (_root_.TopCat.toSSet.map f) n

/-- Gromov's `ℓ∞`-seminorm `‖α‖_∞` on bounded singular cohomology `H_b^n(X; V)`. -/
abbrev boundedSingularCohomologySeminorm (X : _root_.TopCat.{u}) {n : ℕ}
    (α : boundedSingularCohomology X k V n) : ℝ :=
  PaperLib.SSet.boundedCohomologySeminorm (_root_.TopCat.toSSet.obj X) α

/-- Continuous maps are `1`-Lipschitz for Gromov's `ℓ∞`-seminorm on bounded singular cohomology. -/
theorem boundedSingularCohomologySeminorm_map_le {X Y : _root_.TopCat.{u}} (f : X ⟶ Y) (n : ℕ)
    (α : boundedSingularCohomology Y k V n) :
    boundedSingularCohomologySeminorm X
      (PaperLib.TopCat.boundedSingularCohomologyMap f n α) ≤
      boundedSingularCohomologySeminorm Y α :=
  PaperLib.SSet.boundedCohomologySeminorm_map_le (_root_.TopCat.toSSet.map f) n α
end BoundedSingular
end PaperLib.TopCat

namespace PaperLib.CategoryTheory.SimplicialObject.Homotopy
section Prism
variable {X Y : _root_.SSet.{u}} {f g : X ⟶ Y} (H : SimplicialObject.Homotopy f g)
  {k V : Type u} [SeminormedCommRing k] [SeminormedAddCommGroup V] [Module k V]
/-- Dual prism cochain operator `H^* : C^{n+1}(Y; V) ⟶ C^n(X; V)` of a simplicial homotopy `H`. -/
def cochainPrism (n : ℕ) :
    (PaperLib.SSet.cochainComplex Y k V).X (n + 1) ⟶ (PaperLib.SSet.cochainComplex X k V).X n :=
  ((H.sSetChainComplexMap (ModuleCat.of k k)).linearYonedaFunctorMap k (ModuleCat.of k V)).hom
    (n + 1) n

/-- Evaluates the dual prism operator on an `n`-simplex as the signed sum over the `n + 1` prism
simplices. -/
@[simp, grind =] theorem cochainEval_cochainPrism (n : ℕ) (σ : X _⦋n⦌)
    (φ : (PaperLib.SSet.cochainComplex Y k V).X (n + 1)) :
    PaperLib.SSet.cochainEval X σ (cochainPrism H n φ) =
      -∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • PaperLib.SSet.cochainEval Y (H.h i σ) φ := by
  obtain ⟨a, ha⟩ : ∃ a : (Y.chainComplex (ModuleCat.of k k)).X (n + 1) ⟶ ModuleCat.of k V, φ = a :=
    ⟨_, rfl⟩
  have hhom := (H.sSetChainComplexMap (ModuleCat.of k k)).linearYonedaFunctorMap_hom_apply
    k (ModuleCat.of k V) (n + 1) n φ
  change PaperLib.SSet.cochainEval X σ (ConcreteCategory.hom
    (X := (PaperLib.SSet.cochainComplex Y k V).X (n + 1))
    (Y := (PaperLib.SSet.cochainComplex X k V).X n)
    (((H.sSetChainComplexMap (ModuleCat.of k k)).linearYonedaFunctorMap k (ModuleCat.of k V)).hom
      (n + 1) n) φ) = _; rw [hhom, ha]
  have heval : PaperLib.SSet.cochainEval X σ
      ((H.sSetChainComplexMap (ModuleCat.of k k)).hom n (n + 1) ≫ a) =
      (X.ιChainComplex (R := ModuleCat.of k k) σ ≫
        (H.sSetChainComplexMap (ModuleCat.of k k)).hom n (n + 1) ≫ a) (1 : k) := rfl
  have hchain : X.ιChainComplex (R := ModuleCat.of k k) σ ≫
      (H.sSetChainComplexMap (ModuleCat.of k k)).hom n (n + 1) =
      -∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • Y.ιChainComplex (H.h i σ) := by
    dsimp [SimplicialObject.Homotopy.sSetChainComplexMap, SimplicialObject.Homotopy.toChainHomotopy]
    rw [SimplicialObject.Homotopy.ToChainHomotopy.hom_eq]
    simp [Preadditive.comp_neg, Preadditive.comp_sum, SimplicialObject.Homotopy.whiskerRight,
      _root_.SSet.ιChainComplex]
  rw [heval, ← Category.assoc, hchain]
  simp only [Preadditive.neg_comp, Preadditive.sum_comp, Preadditive.zsmul_comp, ModuleCat.hom_neg,
    ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.neg_apply, LinearMap.sum_apply,
    LinearMap.smul_apply]; rfl

private lemma norm_prismSum_le (n : ℕ) {φ : (PaperLib.SSet.cochainComplex Y k V).X (n + 1)}
    (hφ : PaperLib.SSet.IsBoundedCochain Y (n + 1) φ) (σ : X _⦋n⦌) :
    ‖-∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • PaperLib.SSet.cochainEval Y (H.h i σ) φ‖ ≤
      (n + 1 : ℝ) * PaperLib.SSet.cochainSupSeminorm Y (n + 1) φ := by
  rw [norm_neg]; exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦
    (PaperLib.SSet.norm_neg_one_pow_zsmul i.val _).trans_le
      (PaperLib.SSet.norm_cochainEval_le_cochainSupSeminorm Y hφ (H.h i σ))).trans_eq (by simp))

/-- The dual prism operator of a combinatorial simplicial homotopy preserves bounded cochains. -/
theorem isBoundedCochain_cochainPrism (n : ℕ) {φ : (PaperLib.SSet.cochainComplex Y k V).X (n + 1)}
    (hφ : PaperLib.SSet.IsBoundedCochain Y (n + 1) φ) :
    PaperLib.SSet.IsBoundedCochain X n (cochainPrism H n φ) :=
  ⟨(n + 1 : ℝ) * PaperLib.SSet.cochainSupSeminorm Y (n + 1) φ,
    mul_nonneg (by positivity) (PaperLib.SSet.cochainSupSeminorm_nonneg Y (n + 1) φ),
    fun σ ↦ by rw [cochainEval_cochainPrism]; exact norm_prismSum_le H n hφ σ⟩

/-- Operator bound `‖H^*(φ)‖_∞ ≤ (n + 1) ‖φ‖_∞` for the dual prism operator on bounded cochains. -/
theorem cochainSupSeminorm_prism_le (n : ℕ) {φ : (PaperLib.SSet.cochainComplex Y k V).X (n + 1)}
    (hφ : PaperLib.SSet.IsBoundedCochain Y (n + 1) φ) :
    PaperLib.SSet.cochainSupSeminorm X n (cochainPrism H n φ) ≤
      (n + 1 : ℝ) * PaperLib.SSet.cochainSupSeminorm Y (n + 1) φ :=
  (PaperLib.SSet.cochainSupSeminorm_le_iff X (isBoundedCochain_cochainPrism H n hφ)
    (mul_nonneg (by positivity) (PaperLib.SSet.cochainSupSeminorm_nonneg Y (n + 1) φ))).2
    fun σ ↦ by rw [cochainEval_cochainPrism]; exact norm_prismSum_le H n hφ σ
variable (k V) [IsBoundedSMul k V]
/-- Cochain homotopy between `PaperLib.SSet.boundedCochainMap f` and
`PaperLib.SSet.boundedCochainMap g` induced by a combinatorial simplicial homotopy
`H : Homotopy f g`. -/
def boundedCochainHomotopy :
    _root_.Homotopy (PaperLib.SSet.boundedCochainMap (k := k) (V := V) f)
      (PaperLib.SSet.boundedCochainMap (k := k) (V := V) g) := by
  let Ha : _root_.Homotopy
      (_root_.SSet.cochainComplexMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k V) f)
      (_root_.SSet.cochainComplexMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k V) g) :=
    (H.sSetChainComplexMap (ModuleCat.of k k)).linearYonedaFunctorMap k (ModuleCat.of k V)
  let h : ∀ i j,
      (PaperLib.SSet.boundedCochainComplex Y k V).X i ⟶
        (PaperLib.SSet.boundedCochainComplex X k V).X j :=
    fun i j ↦ ModuleCat.ofHom (X := (PaperLib.SSet.boundedCochainComplex Y k V).X i)
      (Y := (PaperLib.SSet.boundedCochainComplex X k V).X j)
      (((Ha.hom i j).hom.comp (PaperLib.SSet.boundedCochainSubmodule Y k V i).subtype).codRestrict
        (PaperLib.SSet.boundedCochainSubmodule X k V j) fun φ ↦ by
          by_cases hij : j + 1 = i
          · subst hij; exact isBoundedCochain_cochainPrism H j φ.2
          · rw [Ha.zero i j (by simpa [ComplexShape.up_Rel] using hij)]
            exact (PaperLib.SSet.boundedCochainSubmodule X k V j).zero_mem)
  have hcomp (i j : ℕ) : h i j ≫ (PaperLib.SSet.boundedCochainInclusion X k V).f j =
      (PaperLib.SSet.boundedCochainInclusion Y k V).f i ≫ Ha.hom i j := rfl
  refine { hom := h, zero := fun i j hij ↦ ?_, comm := fun i ↦ ?_ }
  · rw [← cancel_mono ((PaperLib.SSet.boundedCochainInclusion X k V).f j), hcomp, Ha.zero i j hij,
      Limits.comp_zero, Limits.zero_comp]
  · rw [← cancel_mono ((PaperLib.SSet.boundedCochainInclusion X k V).f i)]
    have hdN : _root_.dNext i h ≫ (PaperLib.SSet.boundedCochainInclusion X k V).f i =
        (PaperLib.SSet.boundedCochainInclusion Y k V).f i ≫ _root_.dNext i Ha.hom := by
      rw [_root_.dNext_eq _ (ComplexShape.up_mk i (i + 1) rfl),
        _root_.dNext_eq _ (ComplexShape.up_mk i (i + 1) rfl), Category.assoc, hcomp,
        ← Category.assoc, ← (PaperLib.SSet.boundedCochainInclusion Y k V).comm i (i + 1),
        Category.assoc]
    have hpD : _root_.prevD i h ≫ (PaperLib.SSet.boundedCochainInclusion X k V).f i =
        (PaperLib.SSet.boundedCochainInclusion Y k V).f i ≫ _root_.prevD i Ha.hom := by
      cases i with
      | zero => rw [_root_.prevD_eq_zero _ _ (by simp), _root_.prevD_eq_zero _ _ (by simp),
          Limits.zero_comp, Limits.comp_zero]
      | succ m => rw [_root_.prevD_eq _ (ComplexShape.up_mk m (m + 1) rfl),
          _root_.prevD_eq _ (ComplexShape.up_mk m (m + 1) rfl), Category.assoc,
          ← (PaperLib.SSet.boundedCochainInclusion X k V).comm m (m + 1), ← Category.assoc, hcomp,
          Category.assoc]
    have hf : (PaperLib.SSet.boundedCochainMap (k := k) (V := V) f).f i ≫
        (PaperLib.SSet.boundedCochainInclusion X k V).f i =
        (PaperLib.SSet.boundedCochainInclusion Y k V).f i ≫
          (_root_.SSet.cochainComplexMap (R := ModuleCat.of k k) (k := k)
            (M := ModuleCat.of k V) f).f i :=
      HomologicalComplex.congr_hom
        (PaperLib.SSet.boundedCochainMap_comp_inclusion (k := k) (V := V) f) i
    have hg : (PaperLib.SSet.boundedCochainMap (k := k) (V := V) g).f i ≫
        (PaperLib.SSet.boundedCochainInclusion X k V).f i =
        (PaperLib.SSet.boundedCochainInclusion Y k V).f i ≫
          (_root_.SSet.cochainComplexMap (R := ModuleCat.of k k) (k := k)
            (M := ModuleCat.of k V) g).f i :=
      HomologicalComplex.congr_hom
        (PaperLib.SSet.boundedCochainMap_comp_inclusion (k := k) (V := V) g) i
    rw [hf, Preadditive.add_comp, Preadditive.add_comp, hdN, hpD, hg,
      ← Preadditive.comp_add, ← Preadditive.comp_add]
    exact congrArg ((PaperLib.SSet.boundedCochainInclusion Y k V).f i ≫ ·) (Ha.comm i)

include H in
/-- Combinatorially simplicially homotopic maps induce identical maps on bounded cohomology. -/
theorem congr_boundedCohomologyMap (n : ℕ) :
    PaperLib.SSet.boundedCohomologyMap (k := k) (V := V) f n =
      PaperLib.SSet.boundedCohomologyMap (k := k) (V := V) g n :=
  (boundedCochainHomotopy H k V).homologyMap_eq n
end Prism
end PaperLib.CategoryTheory.SimplicialObject.Homotopy

namespace PaperLib.TopCat.Homotopy
variable {X Y : _root_.TopCat.{u}} {f g : X ⟶ Y} (H : _root_.TopCat.Homotopy f g)
  (k V : Type u) [SeminormedCommRing k] [SeminormedAddCommGroup V] [Module k V] [IsBoundedSMul k V]
/-- A homotopy between continuous maps induces a cochain homotopy on bounded singular cochains. -/
def boundedSingularCochainMap :
    _root_.Homotopy (PaperLib.TopCat.boundedSingularCochainMap (k := k) (V := V) f)
      (PaperLib.TopCat.boundedSingularCochainMap (k := k) (V := V) g) :=
  PaperLib.CategoryTheory.SimplicialObject.Homotopy.boundedCochainHomotopy
    H.toSSet.toSimplicialObjectHomotopy k V

include H in
/-- Homotopic continuous maps induce identical homomorphisms on bounded singular cohomology. -/
theorem congr_boundedSingularCohomologyMap (n : ℕ) :
    PaperLib.TopCat.boundedSingularCohomologyMap (k := k) (V := V) f n =
      PaperLib.TopCat.boundedSingularCohomologyMap (k := k) (V := V) g n :=
  PaperLib.CategoryTheory.SimplicialObject.Homotopy.congr_boundedCohomologyMap
    H.toSSet.toSimplicialObjectHomotopy k V n
end PaperLib.TopCat.Homotopy

namespace PaperLib.ContinuousMap.HomotopyEquiv
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  (e : _root_.ContinuousMap.HomotopyEquiv X Y)
  (k V : Type u) [SeminormedCommRing k] [SeminormedAddCommGroup V] [Module k V] [IsBoundedSMul k V]
/-- A homotopy equivalence `e : X ≃_h Y` induces an isomorphism `H_b^n(Y; V) ≅ H_b^n(X; V)`. -/
def boundedSingularCohomologyIso (n : ℕ) :
    PaperLib.TopCat.boundedSingularCohomology (_root_.TopCat.of Y) k V n ≅
      PaperLib.TopCat.boundedSingularCohomology (_root_.TopCat.of X) k V n where
  hom := PaperLib.TopCat.boundedSingularCohomologyMap (_root_.TopCat.ofHom e.toFun) n
  inv := PaperLib.TopCat.boundedSingularCohomologyMap (_root_.TopCat.ofHom e.invFun) n
  hom_inv_id := by
    rw [← PaperLib.TopCat.boundedSingularCohomologyMap_comp,
      PaperLib.TopCat.Homotopy.congr_boundedSingularCohomologyMap
        (f := _root_.TopCat.ofHom e.invFun ≫ _root_.TopCat.ofHom e.toFun)
        (g := 𝟙 (_root_.TopCat.of Y)) e.right_inv.some k V n,
      PaperLib.TopCat.boundedSingularCohomologyMap_id]
  inv_hom_id := by
    rw [← PaperLib.TopCat.boundedSingularCohomologyMap_comp,
      PaperLib.TopCat.Homotopy.congr_boundedSingularCohomologyMap
        (f := _root_.TopCat.ofHom e.toFun ≫ _root_.TopCat.ofHom e.invFun)
        (g := 𝟙 (_root_.TopCat.of X)) e.left_inv.some k V n,
      PaperLib.TopCat.boundedSingularCohomologyMap_id]

/-- The forward morphism of `boundedSingularCohomologyIso` is pullback along `e.toFun`. -/
@[simp] theorem boundedSingularCohomologyIso_hom (n : ℕ) :
    (boundedSingularCohomologyIso e k V n).hom =
      PaperLib.TopCat.boundedSingularCohomologyMap (_root_.TopCat.ofHom e.toFun) n := by rfl

/-- The inverse morphism of `boundedSingularCohomologyIso` is pullback along `e.invFun`. -/
@[simp] theorem boundedSingularCohomologyIso_inv (n : ℕ) :
    (boundedSingularCohomologyIso e k V n).inv =
      PaperLib.TopCat.boundedSingularCohomologyMap (_root_.TopCat.ofHom e.invFun) n := by rfl

variable {k V} in
/-- Every homotopy equivalence preserves Gromov's `ℓ∞`-seminorm on bounded singular cohomology. -/
theorem boundedSingularCohomologySeminorm_map (n : ℕ)
    (α : PaperLib.TopCat.boundedSingularCohomology (_root_.TopCat.of Y) k V n) :
    PaperLib.TopCat.boundedSingularCohomologySeminorm (_root_.TopCat.of X)
      (PaperLib.TopCat.boundedSingularCohomologyMap (_root_.TopCat.ofHom e.toFun) n α) =
      PaperLib.TopCat.boundedSingularCohomologySeminorm (_root_.TopCat.of Y) α := by
  refine le_antisymm (PaperLib.TopCat.boundedSingularCohomologySeminorm_map_le _ n α) ?_
  have hinv := ConcreteCategory.congr_hom (boundedSingularCohomologyIso e k V n).hom_inv_id α
  rw [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hinv
  exact (congrArg _ hinv.symm).trans_le
    (PaperLib.TopCat.boundedSingularCohomologySeminorm_map_le _ n _)
end PaperLib.ContinuousMap.HomotopyEquiv

namespace PaperLib.SSet
section DegreeZeroAndUnique
variable (X : _root_.SSet.{u}) (k V : Type u) [SeminormedCommRing k] [SeminormedAddCommGroup V]
  [Module k V] [IsBoundedSMul k V]
/-- When every degree of `X` has at most one simplex, `PaperLib.SSet.boundedCochainInclusion` is
an iso. -/
theorem isIso_boundedCochainInclusion_of_subsingleton [∀ n, Subsingleton (X _⦋n⦌)] :
    IsIso (boundedCochainInclusion X k V) := by
  have : ∀ n, IsIso ((boundedCochainInclusion X k V).f n) := fun n ↦
    (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun _ _ hxy ↦ Subtype.ext hxy, fun φ ↦ by
      by_cases hne : Nonempty (X _⦋n⦌)
      · obtain ⟨σ₀⟩ := hne
        exact ⟨(⟨φ, ‖cochainEval X σ₀ φ‖, norm_nonneg _,
          fun σ ↦ by rw [Subsingleton.elim σ σ₀]⟩ : boundedCochainSubmodule X k V n), rfl⟩
      · exact ⟨(⟨φ, 0, le_rfl, fun σ ↦ (hne ⟨σ⟩).elim⟩ :
          boundedCochainSubmodule X k V n), rfl⟩⟩
  exact HomologicalComplex.Hom.isIso_of_components _

/-- In degree zero, Gromov's `ℓ∞`-seminorm of `[z]_b` equals `‖z‖_∞`. -/
@[simp] theorem boundedCohomologySeminorm_homologyπ_zero
    (z : (boundedCochainComplex X k V).cycles 0) :
    boundedCohomologySeminorm X ((boundedCochainComplex X k V).homologyπ 0 z) =
      cochainSupSeminorm X 0 ((boundedCochainComplex X k V).iCycles 0 z).1 := by
  have hinj : Function.Injective ((boundedCochainComplex X k V).homologyπ 0) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun w hw ↦ (boundedCochainComplex X k V).moduleCat_eq_zero_of_homologyπ_eq_zero
      (by simp [CochainComplex.prev_nat_zero]) w hw
  exact le_antisymm (boundedCohomologySeminorm_le_cochainSupSeminorm X z rfl)
    (le_boundedCohomologySeminorm X fun w hw ↦ by rw [hinj hw])

private def constBoundedCochainZero (v : V) : (boundedCochainComplex X k V).X 0 :=
  ⟨mkCochain X k fun _ ↦ v, (mem_boundedCochainSubmodule X k V).2
    ((isBoundedCochain_iff X 0 _).2 ⟨‖v‖, norm_nonneg v, fun _ ↦ by simp⟩)⟩

private lemma d_constBoundedCochainZero (v : V) :
    (boundedCochainComplex X k V).d 0 (0 + 1) (constBoundedCochainZero X k V v) = 0 := by
  apply Subtype.ext
  rw [boundedCochainComplex_d_val X k V 0 (0 + 1) (constBoundedCochainZero X k V v)]
  refine cochain_ext fun τ ↦ ?_
  change cochainEval X τ ((cochainComplex X k V).d 0 1 (mkCochain X k fun _ ↦ v)) = 0
  rw [cochainEval_d X (n := 0), Fin.sum_univ_two]; simp

/-- Constant bounded `0`-cocycle on `X` taking value `v ∈ V` on every vertex. -/
def constBoundedCocycle (v : V) : (boundedCochainComplex X k V).cycles 0 :=
  (boundedCochainComplex X k V).moduleCatCyclesMk (constBoundedCochainZero X k V v)
    (0 + 1) (CochainComplex.next ℕ 0) (d_constBoundedCochainZero X k V v)

/-- The underlying cochain of `PaperLib.SSet.constBoundedCocycle` is the constant `0`-cochain
`fun _ ↦ v`. -/
@[simp, grind =] theorem iCycles_constBoundedCocycle_val (v : V) :
    ((boundedCochainComplex X k V).iCycles 0 (constBoundedCocycle X k V v)).1 =
      mkCochain X k fun _ ↦ v :=
  congrArg Subtype.val ((boundedCochainComplex X k V).iCycles_moduleCatCyclesMk 0
    (constBoundedCochainZero X k V v) (0 + 1) (CochainComplex.next ℕ 0)
    (d_constBoundedCochainZero X k V v))

variable {X k V} in
/-- Pulling back the cohomology class of a constant bounded `0`-cocycle along any simplicial map
yields the corresponding constant bounded `0`-cocycle class. -/
@[simp] theorem boundedCohomologyMap_homologyπ_constBoundedCocycle {Y : _root_.SSet.{u}}
    (f : X ⟶ Y) (v : V) :
    boundedCohomologyMap (k := k) (V := V) f 0
      ((boundedCochainComplex Y k V).homologyπ 0 (constBoundedCocycle Y k V v)) =
      (boundedCochainComplex X k V).homologyπ 0 (constBoundedCocycle X k V v) := by
  rw [HomologicalComplex.moduleCat_homologyMap_homologyπ]; congr 1
  apply (boundedCochainComplex X k V).moduleCat_iCycles_injective 0; apply Subtype.ext
  rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, boundedCochainMap_f_val,
    iCycles_constBoundedCocycle_val Y k V v, iCycles_constBoundedCocycle_val X k V v]
  exact cochain_ext fun _ ↦ by
    rw [cochainEval_cochainComplexMap, cochainEval_mkCochain, cochainEval_mkCochain]
end DegreeZeroAndUnique
end PaperLib.SSet

namespace PaperLib.TopCat
section Contractible
variable (X : Type u) [TopologicalSpace X] [ContractibleSpace X]
  (k V : Type u) [SeminormedCommRing k] [SeminormedAddCommGroup V] [Module k V] [IsBoundedSMul k V]
private def contractibleHomotopyEquivPUnit : _root_.ContinuousMap.HomotopyEquiv X PUnit.{u + 1}
    where
  toFun := ContinuousMap.const X PUnit.unit
  invFun := ContinuousMap.const PUnit.{u + 1} (id_nullhomotopic X).choose
  left_inv := (id_nullhomotopic X).choose_spec.symm
  right_inv := ContinuousMap.Homotopic.refl _

/-- Every degree of `TopCat.toSSet.obj (TopCat.of PUnit)` has a unique simplex. -/
private local instance instUniqueToSSetPUnit (n : ℕ) :
    Unique ((_root_.TopCat.toSSet.obj (_root_.TopCat.of PUnit.{u + 1})) _⦋n⦌) where
  default := ((_root_.TopCat.of PUnit.{u + 1}).toSSetObjEquiv _).symm
    (ContinuousMap.const _ PUnit.unit)
  uniq σ := ((_root_.TopCat.of PUnit.{u + 1}).toSSetObjEquiv _).injective (by ext)

/-- Positive-degree bounded singular cohomology of any contractible space vanishes. -/
theorem isZero_boundedSingularCohomology_of_contractibleSpace (n : ℕ) :
    IsZero (boundedSingularCohomology (_root_.TopCat.of X) k V (n + 1)) := by
  let pt : _root_.TopCat.{u} := _root_.TopCat.of PUnit.{u + 1}
  have : IsIso (PaperLib.SSet.boundedCochainInclusion (_root_.TopCat.toSSet.obj pt) k V) :=
    PaperLib.SSet.isIso_boundedCochainInclusion_of_subsingleton (_root_.TopCat.toSSet.obj pt) k V
  exact ((TauCeti.isZero_singularCohomology_point (ModuleCat.of k k) k (ModuleCat.of k V) pt
    (Nat.succ_ne_zero n)).of_iso ((HomologicalComplex.homologyFunctor _ _ (n + 1)).mapIso
      (asIso (PaperLib.SSet.boundedCochainInclusion (_root_.TopCat.toSSet.obj pt) k V)))).of_iso
    (PaperLib.ContinuousMap.HomotopyEquiv.boundedSingularCohomologyIso
      (contractibleHomotopyEquivPUnit X) k V (n + 1)).symm

private def pointBoundedCohomologyZeroEquiv :
    boundedSingularCohomology (_root_.TopCat.of PUnit.{u + 1}) k V 0 ≃ₗ[k] V :=
  let pt : _root_.TopCat.{u} := _root_.TopCat.of PUnit.{u + 1}
  have : IsIso (PaperLib.SSet.boundedCochainInclusion (_root_.TopCat.toSSet.obj pt) k V) :=
    PaperLib.SSet.isIso_boundedCochainInclusion_of_subsingleton (_root_.TopCat.toSSet.obj pt) k V
  (((HomologicalComplex.homologyFunctor _ _ 0).mapIso
      (asIso (PaperLib.SSet.boundedCochainInclusion (_root_.TopCat.toSSet.obj pt) k V))) ≪≫
    TauCeti.singularCohomologyPointZeroIso (ModuleCat.of k k) k (ModuleCat.of k V)
      pt).toLinearEquiv.trans
    { toFun f := f (1 : k), invFun v := ModuleCat.ofHom (LinearMap.toSpanSingleton k V v),
      left_inv f := ModuleCat.hom_ext (LinearMap.ext_ring (one_smul k (f (1 : k)))),
      right_inv v := one_smul k v, map_add' _ _ := rfl, map_smul' _ _ := rfl }

/-- On a contractible space `X`, `H_b^0(X; V) ≃ₗ[k] V` sends constant cocycles to their value. -/
def boundedSingularCohomologyZeroEquiv :
    boundedSingularCohomology (_root_.TopCat.of X) k V 0 ≃ₗ[k] V :=
  (PaperLib.ContinuousMap.HomotopyEquiv.boundedSingularCohomologyIso
    (contractibleHomotopyEquivPUnit X) k V 0).symm.toLinearEquiv.trans
    (pointBoundedCohomologyZeroEquiv k V)

/-- The inverse of `boundedSingularCohomologyZeroEquiv` sends `v ∈ V` to the class of the constant
bounded `0`-cocycle with value `v`. -/
@[simp] theorem boundedSingularCohomologyZeroEquiv_symm_apply (v : V) :
    (boundedSingularCohomologyZeroEquiv X k V).symm v =
      (boundedSingularCochainComplex (_root_.TopCat.of X) k V).homologyπ 0
        (PaperLib.SSet.constBoundedCocycle (_root_.TopCat.toSSet.obj (_root_.TopCat.of X))
          k V v) := by
  let pt : _root_.TopCat.{u} := _root_.TopCat.of PUnit.{u + 1}
  apply (boundedSingularCohomologyZeroEquiv X k V).injective
  rw [LinearEquiv.apply_symm_apply]; dsimp [boundedSingularCohomologyZeroEquiv]
  have hp := PaperLib.SSet.boundedCohomologyMap_homologyπ_constBoundedCocycle
    (k := k) (V := V)
    (_root_.TopCat.toSSet.map (_root_.TopCat.ofHom (contractibleHomotopyEquivPUnit X).invFun)) v
  change v = pointBoundedCohomologyZeroEquiv k V (PaperLib.TopCat.boundedSingularCohomologyMap
    (_root_.TopCat.ofHom (contractibleHomotopyEquivPUnit X).invFun) 0 _); rw [hp]
  have h1 : HomologicalComplex.homologyMap
      (PaperLib.SSet.boundedCochainInclusion (_root_.TopCat.toSSet.obj pt) k V) 0
      ((boundedSingularCochainComplex pt k V).homologyπ 0
        (PaperLib.SSet.constBoundedCocycle (_root_.TopCat.toSSet.obj pt) k V v)) =
      (pt.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k V)).homologyπ 0
        (pt.constSingularCocycle k (ModuleCat.ofHom (LinearMap.toSpanSingleton k V v))) := by
    rw [HomologicalComplex.moduleCat_homologyMap_homologyπ]; congr 1
    apply (pt.singularCochainComplex (ModuleCat.of k k) k
      (ModuleCat.of k V)).moduleCat_iCycles_injective 0
    rw [_root_.TopCat.iCycles_constSingularCocycle,
      HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
      PaperLib.SSet.boundedCochainInclusion_f_apply,
      PaperLib.SSet.iCycles_constBoundedCocycle_val (_root_.TopCat.toSSet.obj pt) k V v]
    exact PaperLib.SSet.cochain_ext fun _ ↦ by
      rw [PaperLib.SSet.cochainEval_constCochain, PaperLib.SSet.cochainEval_mkCochain]
  dsimp [pointBoundedCohomologyZeroEquiv]
  change v = ((TauCeti.singularCohomologyPointZeroIso (ModuleCat.of k k) k (ModuleCat.of k V)
    pt).hom (HomologicalComplex.homologyMap
      (PaperLib.SSet.boundedCochainInclusion (_root_.TopCat.toSSet.obj pt) k V) 0 _)) 1
  rw [h1, TauCeti.singularCohomologyPointZeroIso_hom_constSingularCocycle]
  exact (one_smul k v).symm

/-- Applying `boundedSingularCohomologyZeroEquiv` to the class of the constant bounded `0`-cocycle
with value `v` returns `v`. -/
@[simp] theorem boundedSingularCohomologyZeroEquiv_homologyπ_constBoundedCocycle (v : V) :
    boundedSingularCohomologyZeroEquiv X k V
      ((boundedSingularCochainComplex (_root_.TopCat.of X) k V).homologyπ 0
        (PaperLib.SSet.constBoundedCocycle (_root_.TopCat.toSSet.obj (_root_.TopCat.of X))
          k V v)) = v := by
  rw [← boundedSingularCohomologyZeroEquiv_symm_apply, LinearEquiv.apply_symm_apply]

/-- On any contractible space `X`, `PaperLib.TopCat.boundedSingularCohomologyZeroEquiv.symm` is an
isometry for Gromov's `ℓ∞`-seminorm. -/
theorem boundedSingularCohomologySeminorm_zeroEquiv_symm (v : V) :
    boundedSingularCohomologySeminorm (_root_.TopCat.of X)
      ((boundedSingularCohomologyZeroEquiv X k V).symm v) = ‖v‖ := by
  let pt : _root_.TopCat.{u} := _root_.TopCat.of PUnit.{u + 1}
  have hheq := PaperLib.ContinuousMap.HomotopyEquiv.boundedSingularCohomologySeminorm_map
    (contractibleHomotopyEquivPUnit X) (k := k) (V := V) 0
    ((boundedSingularCochainComplex pt k V).homologyπ 0
      (PaperLib.SSet.constBoundedCocycle (_root_.TopCat.toSSet.obj pt) k V v))
  rw [boundedSingularCohomologyZeroEquiv_symm_apply,
    ← PaperLib.SSet.boundedCohomologyMap_homologyπ_constBoundedCocycle
      (_root_.TopCat.toSSet.map (_root_.TopCat.ofHom (contractibleHomotopyEquivPUnit X).toFun)) v]
  refine hheq.trans ?_
  change PaperLib.SSet.boundedCohomologySeminorm (_root_.TopCat.toSSet.obj pt) _ = ‖v‖
  rw [PaperLib.SSet.boundedCohomologySeminorm_homologyπ_zero,
    PaperLib.SSet.iCycles_constBoundedCocycle_val,
    PaperLib.SSet.cochainSupSeminorm_eq_norm_of_unique, PaperLib.SSet.cochainEval_mkCochain]

/-- On any contractible space `X`, Gromov's `ℓ∞`-seminorm on `H_b^0(X; V)` equals the norm under
`PaperLib.TopCat.boundedSingularCohomologyZeroEquiv`. -/
theorem boundedSingularCohomologySeminorm_eq_norm_zeroEquiv
    (α : boundedSingularCohomology (_root_.TopCat.of X) k V 0) :
    boundedSingularCohomologySeminorm (_root_.TopCat.of X) α =
      ‖boundedSingularCohomologyZeroEquiv X k V α‖ := by
  have h := boundedSingularCohomologySeminorm_zeroEquiv_symm X k V
    (boundedSingularCohomologyZeroEquiv X k V α)
  rwa [LinearEquiv.symm_apply_apply] at h
end Contractible

section RealWitnesses
/-- The constant `0`-cocycle `1` on `ℝ`, as a bounded singular cohomology class in `H_b^0(ℝ; ℝ)`. -/
def constOneBoundedClassReal : boundedSingularCohomology (_root_.TopCat.of ℝ) ℝ ℝ 0 :=
  (boundedSingularCohomologyZeroEquiv ℝ ℝ ℝ).symm 1

/-- Characterization of `constOneBoundedClassReal` as the cohomology class of the constant
bounded `0`-cocycle `1`. -/
theorem constOneBoundedClassReal_def : constOneBoundedClassReal =
    (boundedSingularCochainComplex (_root_.TopCat.of ℝ) ℝ ℝ).homologyπ 0
      (PaperLib.SSet.constBoundedCocycle (_root_.TopCat.toSSet.obj (_root_.TopCat.of ℝ))
        ℝ ℝ 1) := by
  rw [constOneBoundedClassReal, boundedSingularCohomologyZeroEquiv_symm_apply]

/-- Positive witness in degree zero: the constant `0`-cocycle `1` on `ℝ` has Gromov seminorm `1`. -/
@[simp] theorem boundedSingularCohomologySeminorm_constOne_real :
    boundedSingularCohomologySeminorm (_root_.TopCat.of ℝ) constOneBoundedClassReal = 1 := by
  rw [constOneBoundedClassReal, boundedSingularCohomologySeminorm_zeroEquiv_symm, norm_one]

/-- The constant `0`-cocycle `1` defines a nonzero bounded singular cohomology class on `ℝ`. -/
theorem constOne_boundedSingularCohomology_real_ne_zero : constOneBoundedClassReal ≠ 0 := by
  intro h0; have hnorm := boundedSingularCohomologySeminorm_constOne_real; rw [h0] at hnorm
  change PaperLib.SSet.boundedCohomologySeminorm
    (_root_.TopCat.toSSet.obj (_root_.TopCat.of ℝ)) 0 = 1 at hnorm
  rw [PaperLib.SSet.boundedCohomologySeminorm_zero] at hnorm; norm_num at hnorm

/-- The coordinate `0`-cochain `η(e_x) = x` on the Euclidean line `ℝ`. -/
def coordZeroCochainReal :
    ((_root_.TopCat.of ℝ).singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)).X 0 :=
  PaperLib.SSet.mkCochain (_root_.TopCat.toSSet.obj (_root_.TopCat.of ℝ)) ℝ
    fun σ ↦ _root_.TopCat.toSSetObj₀Equiv σ

/-- Negative witness in degree zero: the coordinate `0`-cochain on `ℝ` is unbounded. -/
theorem not_isBoundedCochain_coordZero_real :
    ¬ PaperLib.SSet.IsBoundedCochain (_root_.TopCat.toSSet.obj (_root_.TopCat.of ℝ)) 0
        coordZeroCochainReal := by
  rintro ⟨C, -, hC⟩; have hσ := hC (_root_.TopCat.toSSetObj₀Equiv.symm (|C| + 1))
  simp only [coordZeroCochainReal, PaperLib.SSet.cochainEval_mkCochain, Equiv.apply_symm_apply,
    Real.norm_eq_abs] at hσ
  rw [abs_of_nonneg (by positivity)] at hσ; linarith [le_abs_self C]

/-- Strict inclusion `C_b^0(ℝ; ℝ) ⊊ C^0(ℝ; ℝ)` of bounded `0`-cochains on `ℝ`. -/
theorem boundedCochainSubmodule_real_zero_ne_top :
    PaperLib.SSet.boundedCochainSubmodule (_root_.TopCat.toSSet.obj (_root_.TopCat.of ℝ)) ℝ ℝ 0 ≠
      ⊤ := fun htop ↦
  not_isBoundedCochain_coordZero_real
    ((PaperLib.SSet.mem_boundedCochainSubmodule _ ℝ ℝ).1 (htop ▸ Submodule.mem_top))

/-- Degree-one vanishing witness: `H_b^1(ℝ; ℝ) = 0`. -/
theorem isZero_boundedSingularCohomology_real_one :
    IsZero (boundedSingularCohomology (_root_.TopCat.of ℝ) ℝ ℝ 1) :=
  isZero_boundedSingularCohomology_of_contractibleSpace ℝ ℝ ℝ 0
end RealWitnesses
end PaperLib.TopCat
