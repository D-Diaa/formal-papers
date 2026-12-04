module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.SnapperInvariant
public import PaperLib.AlgebraicGeometry.TangentPositivity.KleimanAmpleness
public import PaperLib.AlgebraicGeometry.TangentPositivity.SnapperIntersection

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.FlasqueLeray
import TauCeti.AlgebraicGeometry.Cohomology.Spec
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine

/-!
# Snapper–Kleiman Intersection, Multivariate Finite Difference, and Hilbert Polynomial Bridges

This module bridges the two parallel Kleiman–Snapper intersection stacks (`snapperDiff` /
`hilbertPoly` in `TangentPositivity.SnapperIntersection` and `snapperIntersection` /
`snapperSheaf` in `NonarchimedeanMongeAmpere.GP.SnapperInvariant`), together with Kleiman nef
nonnegativity (`TangentPositivity.KleimanAmpleness`) and asymptotic Euler-characteristic
normalization, proved completely under standard Lean axioms:

1. **Sheaf-level and top-intersection identification**:
   Descends `sheafChi k (F ⊗ L.obj)` to `sheafChiTensorClass` on `LineBundleClass X`, proves
   agreement with `eulerCharTensorClass` above `topologicalKrullDim X`, and proves
   `snapperSheaf k m n F Ls = snapperDiff k (List.ofFn Ls) F` and
   `snapperIntersection k n Ls = snapperDiff k (List.ofFn Ls) (𝟙_ X.Modules)`.
2. **Multivariate Euler-characteristic finite differences**:
   Defines single-coordinate backward differences `backwardDiff` and iterated multivariate finite
   differences `iteratedFiniteDiff`, proves commutativity of `backwardDiff`, links `backwardDiff`
   to `iteratedFiniteDiff`, proves the inclusion–exclusion alternating-sum formula, and
   establishes `Δ_1 ⋯ Δ_n χ(X, F ⊗ L_1^{⊗ m_1} ⊗ ⋯ ⊗ L_n^{⊗ m_n}) = snapperDiff k (List.ofFn Ls) F`
   for every shift `m : Fin n → ℤ` (and `= snapperIntersection k n Ls` for `F = 𝒪_X`).
3. **Hilbert-polynomial leading coefficient and asymptotics**:
   Identifies `(hilbertPoly k d (𝟙_ X.Modules) L).coeff d = (L^d) / d!`, proves the explicit
   $O(m^{d-1})$ polynomial remainder bound on $\chi(X, L^{\otimes m}) - (L^d / d!) m^d$, and
   proves the $d!$-normalized asymptotic limit
   $d! \, \chi_{\le d}(X, L^{\otimes m}) / m^d \to \mathrm{snapperIntersection}_k(L, \dots, L)$.
4. **Multilinearity, symmetry, projection-formula, and Kleiman nef nonnegativity transfers**:
   Transfers coordinate tensor-product additivity, dual negation, integer-power scaling, trivial
   vanishing, and permutation symmetry to `snapperIntersection`; transfers closed-immersion
   pushforward and proper-morphism Leray formulas between `snapperDiff` and `snapperSheaf` /
   `snapperIntersection`; transfers Kleiman's nef and ample intersection nonnegativity to
   `snapperIntersection`; and supplies concrete witnesses on `Spec k` and `ℙ¹_k`.

## Main declarations

* `AlgebraicGeometry.SnapperInterop.sheafChiTensorClass`
* `AlgebraicGeometry.SnapperInterop.sheafChiTensorClass_def`
* `AlgebraicGeometry.SnapperInterop.sheafChiTensorClass_mk`
* `AlgebraicGeometry.SnapperInterop.sheafChiTensorClass_eq_eulerCharTensorClass`
* `AlgebraicGeometry.SnapperInterop.backwardDiff`
* `AlgebraicGeometry.SnapperInterop.backwardDiff_comm`
* `AlgebraicGeometry.SnapperInterop.iteratedFiniteDiff`
* `AlgebraicGeometry.SnapperInterop.iteratedFiniteDiff_succ_eq_backwardDiff`
* `AlgebraicGeometry.SnapperInterop.iteratedFiniteDiff_one_eq_backwardDiff`
* `AlgebraicGeometry.SnapperInterop.iteratedFiniteDiff_eq_alternating_sum`
* `AlgebraicGeometry.SnapperInterop.snapperSheaf_eq_snapperDiff`
* `AlgebraicGeometry.SnapperInterop.snapperInvariant_eq_snapperIntersection_bridge`
* `AlgebraicGeometry.SnapperInterop.eulerChar_finiteDifference_eq_intersection`
* `AlgebraicGeometry.SnapperInterop.eulerChar_finiteDifference_unit_eq_snapperIntersection`
* `AlgebraicGeometry.SnapperInterop.snapperPoly_leadingCoeff_eq_intersection`
* `AlgebraicGeometry.SnapperInterop.hilbertPoly_asymptotic_remainder_bound`
* `AlgebraicGeometry.SnapperInterop.tendsto_normalized_eulerCharThrough_eq_snapperIntersection`
* `AlgebraicGeometry.SnapperInterop.snapperIntersection_multilinear_symm_transfer`
* `AlgebraicGeometry.SnapperInterop.snapperDiff_pullback_eq_sum_higherDirectImage`
* `AlgebraicGeometry.SnapperInterop.snapperIntersection_pushforward_closedImmersion`
* `AlgebraicGeometry.SnapperInterop.nef_snapperDegree_nonneg_transfer`
* `AlgebraicGeometry.SnapperInterop.ample_snapperIntersection_nonneg_transfer`
* `AlgebraicGeometry.SnapperInterop.nef_ample_snapperIntersection_nonneg_transfer`
* `AlgebraicGeometry.SnapperInterop.spec_field_snapper_bridge_witness`
* `AlgebraicGeometry.SnapperInterop.projectiveLine_snapper_bridge_witness`
-/

public section

open CategoryTheory Filter MonoidalCategory BraidedCategory TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Topology

universe u

namespace AlgebraicGeometry.SnapperInterop

/-! ### 1. Sheaf Euler Characteristic on `LineBundleClass` and Multivariate Finite Differences -/

section ChiClassAndFiniteDiff

/-- The sheaf Euler characteristic `χ(X, F ⊗ L)` descended to `LineBundleClass X`. -/
noncomputable def sheafChiTensorClass (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (F : X.Modules) : LineBundleClass X → ℤ :=
  LineBundleClass.lift (fun L ↦ sheafChi k (F ⊗ L.obj))
    (fun _ _ ⟨e⟩ ↦ sheafChi_congr k (whiskerLeftIso F e))

/-- Definitional unfolding of `sheafChiTensorClass`. -/
theorem sheafChiTensorClass_def (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (F : X.Modules) (a : LineBundleClass X) :
    sheafChiTensorClass k F a =
      LineBundleClass.lift (fun L ↦ sheafChi k (F ⊗ L.obj))
        (fun _ _ ⟨e⟩ ↦ sheafChi_congr k (whiskerLeftIso F e)) a := by rfl

/-- Evaluating `sheafChiTensorClass` on the Picard class of an invertible sheaf `L`. -/
@[simp, grind =]
theorem sheafChiTensorClass_mk (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (F : X.Modules) (L : InvertibleSheaf X) :
    sheafChiTensorClass k F (LineBundleClass.mk L) = sheafChi k (F ⊗ L.obj) :=
  LineBundleClass.lift_mk L

/-- Above `topologicalKrullDim X` on a Noetherian scheme, `sheafChiTensorClass` agrees with
`eulerCharTensorClass`. -/
theorem sheafChiTensorClass_eq_eulerCharTensorClass (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [NoetherianSpace X] {m : ℕ} (hm : topologicalKrullDim X ≤ m)
    (F : X.Modules) (a : LineBundleClass X) :
    sheafChiTensorClass k F a = eulerCharTensorClass k m F a := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  rw [sheafChiTensorClass_mk, eulerCharTensorClass_mk, sheafChi_congr k (β_ F L.obj)]
  exact sheafChi_eq_eulerCharBelow k (L.obj ⊗ F) (m + 1) fun i hi ↦
    subsingleton_cohomology_of_topologicalKrullDim_le hm (L.obj ⊗ F) (by omega)

/-- Single-coordinate backward finite difference `(Δ_i f)(m) = f(m) - f(m - e_i)` on `Fin n → ℤ`. -/
def backwardDiff {n : ℕ} (i : Fin n) (f : (Fin n → ℤ) → ℤ) (m : Fin n → ℤ) : ℤ :=
  f m - f (Function.update m i (m i - 1))

/-- Definitional unfolding of `backwardDiff`. -/
theorem backwardDiff_def {n : ℕ} (i : Fin n) (f : (Fin n → ℤ) → ℤ) (m : Fin n → ℤ) :
    backwardDiff i f m = f m - f (Function.update m i (m i - 1)) := by rfl

/-- Single-coordinate backward finite differences commute: `Δ_i (Δ_j f) = Δ_j (Δ_i f)`. -/
theorem backwardDiff_comm {n : ℕ} (i j : Fin n) (f : (Fin n → ℤ) → ℤ) (m : Fin n → ℤ) :
    backwardDiff i (backwardDiff j f) m = backwardDiff j (backwardDiff i f) m := by
  simp only [backwardDiff_def]
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    have hupd :
        Function.update (Function.update m i (m i - 1)) j
          (Function.update m i (m i - 1) j - 1) =
        Function.update (Function.update m j (m j - 1)) i
          (Function.update m j (m j - 1) i - 1) := by
      rw [Function.update_of_ne hji, Function.update_of_ne hij, Function.update_comm hij]
    rw [hupd]; ring

/-- Iterated multivariate backward finite difference `Δ_0 ⋯ Δ_{n-1} f` evaluated at
`m : Fin n → ℤ`. -/
def iteratedFiniteDiff : ∀ {n : ℕ}, ((Fin n → ℤ) → ℤ) → (Fin n → ℤ) → ℤ
  | 0, f, m => f m
  | _ + 1, f, m =>
    iteratedFiniteDiff
      (fun t ↦ f (Fin.cons (m 0) t) - f (Fin.cons (m 0 - 1) t)) (m ∘ Fin.succ)

/-- Base case `n = 0` of `iteratedFiniteDiff`. -/
@[simp, grind =]
theorem iteratedFiniteDiff_zero (f : (Fin 0 → ℤ) → ℤ) (m : Fin 0 → ℤ) :
    iteratedFiniteDiff f m = f m := by rfl

/-- Inductive step of `iteratedFiniteDiff` peeling off coordinate `0`. -/
theorem iteratedFiniteDiff_succ {n : ℕ} (f : (Fin (n + 1) → ℤ) → ℤ) (m : Fin (n + 1) → ℤ) :
    iteratedFiniteDiff f m =
      iteratedFiniteDiff
        (fun t ↦ f (Fin.cons (m 0) t) - f (Fin.cons (m 0 - 1) t)) (m ∘ Fin.succ) := by rfl

/-- The inductive step of `iteratedFiniteDiff` applies `backwardDiff 0` before iterating on the
remaining coordinates. -/
theorem iteratedFiniteDiff_succ_eq_backwardDiff {n : ℕ} (f : (Fin (n + 1) → ℤ) → ℤ)
    (m : Fin (n + 1) → ℤ) :
    iteratedFiniteDiff f m =
      iteratedFiniteDiff (fun t ↦ backwardDiff 0 f (Fin.cons (m 0) t)) (m ∘ Fin.succ) := by
  rw [iteratedFiniteDiff_succ]
  congr 1; funext t
  rw [backwardDiff_def, Fin.cons_zero]
  congr 2; funext i
  refine Fin.cases (by simp) (fun j ↦ by simp [Fin.cons_succ]) i

/-- In dimension `n = 1`, `iteratedFiniteDiff` agrees with `backwardDiff 0`. -/
@[simp, grind =]
theorem iteratedFiniteDiff_one_eq_backwardDiff (f : (Fin 1 → ℤ) → ℤ) (m : Fin 1 → ℤ) :
    iteratedFiniteDiff f m = backwardDiff 0 f m := by
  rw [iteratedFiniteDiff_succ_eq_backwardDiff, iteratedFiniteDiff_zero]
  congr 1; funext i
  refine Fin.cases (by simp) (fun j ↦ Fin.elim0 j) i

private lemma iteratedFiniteDiff_sub {n : ℕ} (f g : (Fin n → ℤ) → ℤ) (m : Fin n → ℤ) :
    iteratedFiniteDiff (fun t ↦ f t - g t) m =
      iteratedFiniteDiff f m - iteratedFiniteDiff g m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedFiniteDiff_succ, iteratedFiniteDiff_succ, iteratedFiniteDiff_succ]
    have hfun :
        (fun t ↦ (f (Fin.cons (m 0) t) - g (Fin.cons (m 0) t)) -
          (f (Fin.cons (m 0 - 1) t) - g (Fin.cons (m 0 - 1) t))) =
        (fun t ↦ (f (Fin.cons (m 0) t) - f (Fin.cons (m 0 - 1) t)) -
          (g (Fin.cons (m 0) t) - g (Fin.cons (m 0 - 1) t))) := by
      funext t; ring
    rw [hfun, ih]

/-- Inclusion–exclusion alternating-sum formula for `iteratedFiniteDiff`:
`(Δ_0 ⋯ Δ_{n-1} f)(m) = ∑_{S ⊆ Fin n} (-1)^{|S|} f(m - 1_S)`. -/
theorem iteratedFiniteDiff_eq_alternating_sum {n : ℕ} (f : (Fin n → ℤ) → ℤ) (m : Fin n → ℤ) :
    iteratedFiniteDiff f m =
      ∑ S : Finset (Fin n),
        (-1 : ℤ) ^ S.card * f (fun i ↦ m i - if i ∈ S then 1 else 0) := by
  classical
  induction n with
  | zero =>
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S; simp [Finset.eq_empty_of_isEmpty]
    rw [iteratedFiniteDiff_zero, huniv, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul]
    congr 1; funext i; exact Fin.elim0 i
  | succ n ih =>
    rw [iteratedFiniteDiff_succ, iteratedFiniteDiff_sub, ih, ih]
    let term : Finset (Fin (n + 1)) → ℤ := fun S ↦
      (-1 : ℤ) ^ S.card * f (fun i ↦ m i - if i ∈ S then 1 else 0)
    have hsplit : ∑ S : Finset (Fin (n + 1)), term S =
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) ↦ (0 : Fin (n + 1)) ∉ S),
          term S) +
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) ↦ (0 : Fin (n + 1)) ∈ S),
          term S) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun S : Finset (Fin (n + 1)) ↦ (0 : Fin (n + 1)) ∈ S) term).symm.trans (add_comm _ _)
    change _ = ∑ S : Finset (Fin (n + 1)), term S
    rw [hsplit, sub_eq_add_neg]
    congr 1
    · refine Finset.sum_bij (fun S _ ↦ S.map (Fin.succEmb n))
        (fun S _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
        (fun _ _ _ _ h ↦ Finset.map_injective (Fin.succEmb n) h)
        (fun T hT ↦ ?_) (fun S _ ↦ ?_)
      · have h0 : (0 : Fin (n + 1)) ∉ T := (Finset.mem_filter.mp hT).2
        refine ⟨Finset.univ.filter (fun i : Fin n ↦ i.succ ∈ T), Finset.mem_univ _, ?_⟩
        ext j; refine Fin.cases (by simp [h0]) (fun i ↦ by simp) j
      · dsimp only [term]
        rw [Finset.card_map]
        congr 2; funext j
        refine Fin.cases (by simp) (fun i ↦ by simp [Fin.cons_succ]) j
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun S _ ↦ insert 0 (S.map (Fin.succEmb n)))
        (fun S _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩)
        (fun S₁ _ S₂ _ h ↦ ?_) (fun T hT ↦ ?_) (fun S _ ↦ ?_)
      · apply Finset.map_injective (Fin.succEmb n)
        have h1 : (0 : Fin (n + 1)) ∉ S₁.map (Fin.succEmb n) := by simp
        have h2 : (0 : Fin (n + 1)) ∉ S₂.map (Fin.succEmb n) := by simp
        have heq := congrArg (fun U ↦ U.erase 0) h
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using heq
      · have h0 : (0 : Fin (n + 1)) ∈ T := (Finset.mem_filter.mp hT).2
        refine ⟨Finset.univ.filter (fun i : Fin n ↦ i.succ ∈ T), Finset.mem_univ _, ?_⟩
        ext j; refine Fin.cases (by simp [h0]) (fun i ↦ by simp) j
      · dsimp only [term]
        have h0not : (0 : Fin (n + 1)) ∉ S.map (Fin.succEmb n) := by simp
        rw [Finset.card_insert_of_notMem h0not, Finset.card_map, pow_succ]
        have harg : (fun j : Fin (n + 1) ↦
              m j - if j ∈ insert 0 (S.map (Fin.succEmb n)) then 1 else 0) =
            Fin.cons (m 0 - 1) (fun i ↦ (m ∘ Fin.succ) i - if i ∈ S then 1 else 0) := by
          funext j
          refine Fin.cases (by simp) (fun i ↦ by simp [Fin.cons_succ]) j
        rw [harg]; ring

end ChiClassAndFiniteDiff

/-! ### 2. Exact Agreement Between `snapperSheaf`/`snapperIntersection` and `snapperDiff` -/

section StackAgreement

private noncomputable def isoOfMkEq {X : Scheme.{u}} {L₁ L₂ : InvertibleSheaf X}
    (h : LineBundleClass.mk L₁ = LineBundleClass.mk L₂) : L₁.obj ≅ L₂.obj :=
  Classical.choice (LineBundleClass.mk_eq_mk_iff.mp h)

/-- **Sheaf-level Snapper bridge**: on any Noetherian $k$-scheme with `topologicalKrullDim X ≤ m`,
`snapperSheaf k m n F Ls` equals `snapperDiff k (List.ofFn Ls) F`. -/
theorem snapperSheaf_eq_snapperDiff (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [NoetherianSpace X] {m : ℕ} (hm : topologicalKrullDim X ≤ m)
    (n : ℕ) (F : X.Modules) (Ls : Fin n → InvertibleSheaf X) :
    snapperSheaf k m n F Ls = snapperDiff k (List.ofFn Ls) F := by
  induction n generalizing F with
  | zero =>
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S; simp [Finset.eq_empty_of_isEmpty]
    rw [snapperSheaf_def, huniv, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul,
      Finset.prod_empty, List.ofFn_zero, snapperDiff_nil,
      ← sheafChiTensorClass_eq_eulerCharTensorClass k hm F 1,
      ← LineBundleClass.mk_trivial, sheafChiTensorClass_mk]
    exact sheafChi_congr k (whiskerLeftIso F (InvertibleSheaf.trivialObjIsoUnit X) ≪≫ (ρ_ F))
  | succ n ih =>
    rw [snapperSheaf_succ, ih F (Ls ∘ Fin.succ),
      ih ((InvertibleSheaf.dual (Ls 0)).obj ⊗ F) (Ls ∘ Fin.succ),
      List.ofFn_succ, snapperDiff_cons,
      snapperDiff_congr k (List.ofFn (Ls ∘ Fin.succ)) (β_ (InvertibleSheaf.dual (Ls 0)).obj F)]
    rfl

/-- **Primary Snapper cross-stack bridge**: on any Noetherian $k$-scheme with
`topologicalKrullDim X ≤ n`, `snapperIntersection k n Ls`, `snapperSheaf k n n (𝟙_ X.Modules) Ls`,
and `snapperDiff k (List.ofFn Ls) (𝟙_ X.Modules)` all coincide. -/
theorem snapperInvariant_eq_snapperIntersection_bridge (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [NoetherianSpace X] {n : ℕ} (hn : topologicalKrullDim X ≤ n)
    (Ls : Fin n → InvertibleSheaf X) :
    snapperIntersection k n Ls = snapperDiff k (List.ofFn Ls) (𝟙_ X.Modules) ∧
      snapperSheaf k n n (𝟙_ X.Modules) Ls = snapperDiff k (List.ofFn Ls) (𝟙_ X.Modules) := by
  have h1 := snapperSheaf_eq_snapperDiff k hn n (𝟙_ X.Modules) Ls
  rw [snapperSheaf_unit_eq_snapperIntersection] at h1
  exact ⟨h1, (snapperSheaf_unit_eq_snapperIntersection k n Ls).trans h1⟩

private lemma iteratedFiniteDiff_sheafChiTensorClass_eq_snapperDiff (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] {n : ℕ} (F : X.Modules)
    (Ls : Fin n → InvertibleSheaf X) (m : Fin n → ℤ) (M : InvertibleSheaf X)
    (hM : LineBundleClass.mk M = ∏ i : Fin n, (LineBundleClass.mk (Ls i)) ^ m i) :
    iteratedFiniteDiff
        (fun t ↦ sheafChiTensorClass k F (∏ i : Fin n, (LineBundleClass.mk (Ls i)) ^ t i)) m =
      snapperDiff k (List.ofFn Ls) (F ⊗ M.obj) := by
  induction n generalizing F M with
  | zero =>
    rw [iteratedFiniteDiff_zero, Finset.univ_eq_empty, Finset.prod_empty, List.ofFn_zero,
      snapperDiff_nil, ← LineBundleClass.mk_trivial, sheafChiTensorClass_mk]
    rw [Finset.univ_eq_empty, Finset.prod_empty] at hM
    exact sheafChi_congr k (whiskerLeftIso F
      (isoOfMkEq (LineBundleClass.mk_trivial.trans hM.symm)))
  | succ n ih =>
    rw [iteratedFiniteDiff_succ, iteratedFiniteDiff_sub]
    let L₀ : InvertibleSheaf X := (Ls 0).zpow (m 0)
    let L₀' : InvertibleSheaf X := L₀.tensorProduct (Ls 0).dual
    obtain ⟨M', hM'⟩ := LineBundleClass.mk_surjective
      (∏ i : Fin n, (LineBundleClass.mk ((Ls ∘ Fin.succ) i)) ^ (m ∘ Fin.succ) i)
    have hfun1 :
        (fun t : Fin n → ℤ ↦ sheafChiTensorClass k F
          (∏ i : Fin (n + 1),
            (LineBundleClass.mk (Ls i)) ^ (Fin.cons (α := fun _ ↦ ℤ) (m 0) t i))) =
        (fun t : Fin n → ℤ ↦ sheafChiTensorClass k (F ⊗ L₀.obj)
          (∏ i : Fin n, (LineBundleClass.mk ((Ls ∘ Fin.succ) i)) ^ t i)) := by
      funext t
      obtain ⟨N, hN⟩ := LineBundleClass.mk_surjective
        (∏ i : Fin n, (LineBundleClass.mk ((Ls ∘ Fin.succ) i)) ^ t i)
      rw [Fin.prod_univ_succ, Fin.cons_zero]
      have hprod : (LineBundleClass.mk (Ls 0)) ^ m 0 *
            (∏ i : Fin n,
              (LineBundleClass.mk (Ls i.succ)) ^ (Fin.cons (α := fun _ ↦ ℤ) (m 0) t i.succ)) =
          LineBundleClass.mk (L₀.tensorProduct N) := by
        simp only [Fin.cons_succ, Function.comp_apply] at hN ⊢
        rw [LineBundleClass.mk_tensorProduct, ← hN, InvertibleSheaf.mk_zpow]
      rw [hprod, ← hN, sheafChiTensorClass_mk, sheafChiTensorClass_mk]
      exact sheafChi_congr k
        (whiskerLeftIso F (InvertibleSheaf.tensorProductObjIso L₀ N) ≪≫ (α_ F L₀.obj N.obj).symm)
    have hfun2 :
        (fun t : Fin n → ℤ ↦ sheafChiTensorClass k F
          (∏ i : Fin (n + 1),
            (LineBundleClass.mk (Ls i)) ^ (Fin.cons (α := fun _ ↦ ℤ) (m 0 - 1) t i))) =
        (fun t : Fin n → ℤ ↦ sheafChiTensorClass k ((F ⊗ L₀.obj) ⊗ (Ls 0).dual.obj)
          (∏ i : Fin n, (LineBundleClass.mk ((Ls ∘ Fin.succ) i)) ^ t i)) := by
      funext t
      obtain ⟨N, hN⟩ := LineBundleClass.mk_surjective
        (∏ i : Fin n, (LineBundleClass.mk ((Ls ∘ Fin.succ) i)) ^ t i)
      rw [Fin.prod_univ_succ, Fin.cons_zero]
      have hprod : (LineBundleClass.mk (Ls 0)) ^ (m 0 - 1) *
            (∏ i : Fin n,
              (LineBundleClass.mk (Ls i.succ)) ^
                (Fin.cons (α := fun _ ↦ ℤ) (m 0 - 1) t i.succ)) =
          LineBundleClass.mk (L₀'.tensorProduct N) := by
        simp only [Fin.cons_succ, Function.comp_apply] at hN ⊢
        rw [LineBundleClass.mk_tensorProduct, LineBundleClass.mk_tensorProduct,
          InvertibleSheaf.mk_zpow, ← LineBundleClass.inv_mk, ← zpow_sub_one, ← hN]
      rw [hprod, ← hN, sheafChiTensorClass_mk, sheafChiTensorClass_mk]
      have eL₀' : L₀'.obj ≅ L₀.obj ⊗ (Ls 0).dual.obj :=
        InvertibleSheaf.tensorProductObjIso L₀ (Ls 0).dual
      exact sheafChi_congr k
        (whiskerLeftIso F (InvertibleSheaf.tensorProductObjIso L₀' N ≪≫ whiskerRightIso eL₀' N.obj)
          ≪≫ (α_ F (L₀.obj ⊗ (Ls 0).dual.obj) N.obj).symm
          ≪≫ whiskerRightIso (α_ F L₀.obj (Ls 0).dual.obj).symm N.obj)
    rw [hfun1, hfun2, ih (F ⊗ L₀.obj) (Ls ∘ Fin.succ) (m ∘ Fin.succ) M' hM',
      ih ((F ⊗ L₀.obj) ⊗ (Ls 0).dual.obj) (Ls ∘ Fin.succ) (m ∘ Fin.succ) M' hM',
      List.ofFn_succ, snapperDiff_cons]
    have hM_eq : LineBundleClass.mk M = LineBundleClass.mk (L₀.tensorProduct M') := by
      rw [hM, Fin.prod_univ_succ, LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_zpow, hM']
      rfl
    have e1 : (F ⊗ L₀.obj) ⊗ M'.obj ≅ F ⊗ M.obj :=
      (α_ F L₀.obj M'.obj) ≪≫
        whiskerLeftIso F ((InvertibleSheaf.tensorProductObjIso L₀ M').symm ≪≫ isoOfMkEq hM_eq.symm)
    have e2 : ((F ⊗ L₀.obj) ⊗ (Ls 0).dual.obj) ⊗ M'.obj ≅ (F ⊗ M.obj) ⊗ (Ls 0).dual.obj :=
      (α_ (F ⊗ L₀.obj) (Ls 0).dual.obj M'.obj) ≪≫
        whiskerLeftIso (F ⊗ L₀.obj) (β_ (Ls 0).dual.obj M'.obj) ≪≫
        (α_ (F ⊗ L₀.obj) M'.obj (Ls 0).dual.obj).symm ≪≫
        whiskerRightIso e1 (Ls 0).dual.obj
    rw [snapperDiff_congr k (List.ofFn (Ls ∘ Fin.succ)) e1,
      snapperDiff_congr k (List.ofFn (Ls ∘ Fin.succ)) e2]
    rfl

/-- **Multivariate Euler-characteristic finite-difference extraction**: on a proper $k$-scheme
over an infinite field carrying an ample invertible sheaf $H$, for every coherent sheaf $F$ with
$\dim \mathrm{Supp}(F) \le n$, every $n$-tuple `Ls`, and every integer shift `m : Fin n → ℤ`, the
iterated multivariate backward finite difference
$\Delta_0 \cdots \Delta_{n-1} \chi(X, F \otimes \bigotimes_i L_i^{\otimes m_i})$ equals
`snapperDiff k (List.ofFn Ls) F`. -/
theorem eulerChar_finiteDifference_eq_intersection (k : Type u) [Field k] [Infinite k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (H : InvertibleSheaf X) (hH : H.IsAmple) {n : ℕ} (F : X.Modules) [F.IsCoherent]
    (hdim : supportDim F ≤ (n : WithBot ℕ∞)) (Ls : Fin n → InvertibleSheaf X)
    (m : Fin n → ℤ) :
    iteratedFiniteDiff
        (fun t ↦ sheafChiTensorClass k F (∏ i : Fin n, (LineBundleClass.mk (Ls i)) ^ t i)) m =
      snapperDiff k (List.ofFn Ls) F := by
  obtain ⟨M, hM⟩ := LineBundleClass.mk_surjective
    (∏ i : Fin n, (LineBundleClass.mk (Ls i)) ^ m i)
  rw [iteratedFiniteDiff_sheafChiTensorClass_eq_snapperDiff k F Ls m M hM]
  have hdim' : supportDim F ≤ ((List.ofFn Ls).length : WithBot ℕ∞) := by
    rw [List.length_ofFn]; exact hdim
  exact snapperDiff_tensor_right_eq_of_supportDim_le k H hH (List.ofFn Ls) F hdim' M

/-- **Structure-sheaf multivariate finite-difference extraction for `snapperIntersection`**: on a
proper $k$-scheme over an infinite field carrying an ample bundle $H$ with
`topologicalKrullDim X ≤ n`, for every `Ls` and every shift `m : Fin n → ℤ`, the iterated
multivariate backward finite difference of $\chi(X, \bigotimes_i L_i^{\otimes m_i})$ equals
`snapperIntersection k n Ls`. -/
theorem eulerChar_finiteDifference_unit_eq_snapperIntersection (k : Type u) [Field k] [Infinite k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (H : InvertibleSheaf X) (hH : H.IsAmple) {n : ℕ} (hn : topologicalKrullDim X ≤ n)
    (Ls : Fin n → InvertibleSheaf X) (m : Fin n → ℤ) :
    iteratedFiniteDiff
        (fun t ↦ sheafChiTensorClass k (𝟙_ X.Modules)
          (∏ i : Fin n, (LineBundleClass.mk (Ls i)) ^ t i)) m =
      snapperIntersection k n Ls := by
  have _ : IsNoetherian X := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have _ : NoetherianSpace X := inferInstance
  have hsupp : supportDim (𝟙_ X.Modules) ≤ (n : WithBot ℕ∞) :=
    ((Topology.IsEmbedding.subtypeVal).isInducing.topologicalKrullDim_le).trans hn
  rw [eulerChar_finiteDifference_eq_intersection k H hH (𝟙_ X.Modules) hsupp Ls m,
    (snapperInvariant_eq_snapperIntersection_bridge k hn Ls).1]

end StackAgreement

/-! ### 3. Hilbert-Polynomial Leading Coefficient and Asymptotic Expansion -/

section HilbertPolyAndAsymptotics

/-- **Hilbert-polynomial leading coefficient bridge**: on a Noetherian $k$-scheme with
`topologicalKrullDim X ≤ d`, the degree-$d$ coefficient of `hilbertPoly k d (𝟙_ X.Modules) L`
equals `snapperIntersection k d (fun _ ↦ L) / d!`, and `natDegree ≤ d`. -/
theorem snapperPoly_leadingCoeff_eq_intersection (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [NoetherianSpace X] {d : ℕ} (hd : topologicalKrullDim X ≤ d)
    (L : InvertibleSheaf X) :
    (hilbertPoly k d (𝟙_ X.Modules) L).coeff d =
        ((snapperIntersection k d (fun _ ↦ L) : ℤ) : ℚ) / (d.factorial : ℚ) ∧
      (hilbertPoly k d (𝟙_ X.Modules) L).natDegree ≤ d := by
  refine ⟨?_, hilbertPoly_natDegree_le k d (𝟙_ X.Modules) L⟩
  rw [hilbertPoly_coeff_top, (snapperInvariant_eq_snapperIntersection_bridge k hd (fun _ ↦ L)).1,
    List.ofFn_const]

/-- **$O(m^d)$ asymptotic remainder bound for the Euler characteristic in dimension `d + 1`**: on a
proper $k$-scheme over an infinite field with ample $H$ and `topologicalKrullDim X ≤ d + 1`, there
exists $C \ge 0$ such that for every integer $m \ge 1$,
$|\chi(X, L^{\otimes m}) - (L^{d + 1} / (d + 1)!) \, m^{d + 1}| \le C \, m^d$. -/
theorem hilbertPoly_asymptotic_remainder_bound (k : Type u) [Field k] [Infinite k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (H : InvertibleSheaf X) (hH : H.IsAmple) {d : ℕ}
    (hd : topologicalKrullDim X ≤ (d + 1 : ℕ)) (L : InvertibleSheaf X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
      |(sheafChi k ((L.zpow (m : ℤ)).obj) : ℝ) -
        ((snapperIntersection k (d + 1) (fun _ ↦ L) : ℝ) / ((d + 1).factorial : ℝ)) *
          (m : ℝ) ^ (d + 1)| ≤
        C * (m : ℝ) ^ d := by
  have _ : IsNoetherian X := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have _ : NoetherianSpace X := inferInstance
  have hsupp : supportDim (𝟙_ X.Modules) ≤ ((d + 1 : ℕ) : WithBot ℕ∞) :=
    ((Topology.IsEmbedding.subtypeVal).isInducing.topologicalKrullDim_le).trans hd
  set P : Polynomial ℚ := hilbertPoly k (d + 1) (𝟙_ X.Modules) L
  have hdegP : P.natDegree ≤ d + 1 := hilbertPoly_natDegree_le k (d + 1) (𝟙_ X.Modules) L
  have hleadP : P.coeff (d + 1) =
      ((snapperIntersection k (d + 1) (fun _ ↦ L) : ℤ) : ℚ) / ((d + 1).factorial : ℚ) :=
    (snapperPoly_leadingCoeff_eq_intersection k hd L).1
  refine ⟨∑ j ∈ Finset.range (d + 1), |(P.coeff j : ℝ)|,
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun m hm ↦ ?_⟩
  have hevalQ : P.eval ((m : ℤ) : ℚ) = ((sheafChi k ((L.zpow (m : ℤ)).obj) : ℤ) : ℚ) := by
    have h := hilbertPoly_eval_int k H hH (d + 1) (𝟙_ X.Modules) hsupp L (m : ℤ)
    rw [sheafChi_congr k (λ_ (L.zpow (m : ℤ)).obj)] at h
    exact h
  have hsumQ : P.eval ((m : ℤ) : ℚ) =
      ∑ j ∈ Finset.range (d + 2), P.coeff j * ((m : ℤ) : ℚ) ^ j := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdegP)]
  have hsumR : (sheafChi k ((L.zpow (m : ℤ)).obj) : ℝ) =
      ∑ j ∈ Finset.range (d + 2), (P.coeff j : ℝ) * (m : ℝ) ^ j := by
    have hcast := congrArg (Rat.cast (K := ℝ)) (hevalQ.symm.trans hsumQ)
    simpa [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow] using hcast
  rw [hsumR, Finset.sum_range_succ, hleadP]
  have htop :
      ((((snapperIntersection k (d + 1) (fun _ ↦ L) : ℤ) : ℚ) / ((d + 1).factorial : ℚ) : ℚ) : ℝ) =
      (snapperIntersection k (d + 1) (fun _ ↦ L) : ℝ) / ((d + 1).factorial : ℝ) := by
    push_cast; rfl
  rw [htop, add_sub_cancel_right]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  calc |∑ j ∈ Finset.range (d + 1), (P.coeff j : ℝ) * (m : ℝ) ^ j|
      ≤ ∑ j ∈ Finset.range (d + 1), |(P.coeff j : ℝ) * (m : ℝ) ^ j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.range (d + 1), |(P.coeff j : ℝ)| * (m : ℝ) ^ j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg m) j : (0 : ℝ) ≤ (m : ℝ) ^ j)]
    _ ≤ ∑ j ∈ Finset.range (d + 1), |(P.coeff j : ℝ)| * (m : ℝ) ^ d := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm1 hjle) (abs_nonneg _)
    _ = (∑ j ∈ Finset.range (d + 1), |(P.coeff j : ℝ)|) * (m : ℝ) ^ d :=
        (Finset.sum_mul _ _ _).symm

/-- **$d!$-normalized asymptotic Euler-characteristic limit**: on a proper $k$-scheme over an
infinite field with ample $H$ and `topologicalKrullDim X ≤ d` ($d \ge 1$),
$d! \, \chi_{\le d}(X, L^{\otimes m}) / m^d \to \mathrm{snapperIntersection}_k(L, \dots, L)$
as $m \to \infty$. -/
theorem tendsto_normalized_eulerCharThrough_eq_snapperIntersection (k : Type u) [Field k]
    [Infinite k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (H : InvertibleSheaf X) (hH : H.IsAmple) {d : ℕ} (hd1 : 1 ≤ d)
    (hd : topologicalKrullDim X ≤ d) (L : InvertibleSheaf X) :
    Filter.Tendsto
      (fun m : ℕ ↦
        (d.factorial : ℝ) * (((LineBundleClass.mk L) ^ m).eulerCharThrough k d : ℝ) /
          ((m : ℝ) ^ d))
      Filter.atTop (nhds (snapperIntersection k d (fun _ ↦ L) : ℝ)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have _ : IsNoetherian X := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have _ : NoetherianSpace X := inferInstance
  obtain ⟨C, hC0, hC⟩ := hilbertPoly_asymptotic_remainder_bound k H hH hd L
  have hchi_eq : ∀ m : ℕ,
      (((LineBundleClass.mk L) ^ m).eulerCharThrough k (r + 1) : ℝ) =
        (sheafChi k ((L.zpow (m : ℤ)).obj) : ℝ) := by
    intro m
    have hmk : (LineBundleClass.mk L) ^ m = LineBundleClass.mk (L.zpow (m : ℤ)) := by
      rw [InvertibleSheaf.mk_zpow, zpow_natCast]
    rw [hmk, LineBundleClass.eulerCharThrough_mk]
    congr 1
    exact (sheafChi_eq_eulerCharBelow k (L.zpow (m : ℤ)).obj (r + 2) fun i hi ↦
      subsingleton_cohomology_of_topologicalKrullDim_le hd _ (by omega)).symm
  have hbound : ∀ m : ℕ, 1 ≤ m →
      |((r + 1).factorial : ℝ) * (((LineBundleClass.mk L) ^ m).eulerCharThrough k (r + 1) : ℝ) /
          ((m : ℝ) ^ (r + 1)) - (snapperIntersection k (r + 1) (fun _ ↦ L) : ℝ)| ≤
        (((r + 1).factorial : ℝ) * C) / (m : ℝ) := by
    intro m hm
    rw [hchi_eq m]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hmd_pos : (0 : ℝ) < (m : ℝ) ^ (r + 1) := pow_pos hm_pos (r + 1)
    have hdf_pos : (0 : ℝ) < ((r + 1).factorial : ℝ) := by positivity
    have hrewrite :
        ((r + 1).factorial : ℝ) * (sheafChi k ((L.zpow (m : ℤ)).obj) : ℝ) / ((m : ℝ) ^ (r + 1)) -
          (snapperIntersection k (r + 1) (fun _ ↦ L) : ℝ) =
        (((r + 1).factorial : ℝ) / (m : ℝ) ^ (r + 1)) *
          ((sheafChi k ((L.zpow (m : ℤ)).obj) : ℝ) -
            ((snapperIntersection k (r + 1) (fun _ ↦ L) : ℝ) / ((r + 1).factorial : ℝ)) *
              (m : ℝ) ^ (r + 1)) := by
      field_simp
    rw [hrewrite, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ((r + 1).factorial : ℝ) / (m : ℝ) ^ (r + 1))]
    calc (((r + 1).factorial : ℝ) / (m : ℝ) ^ (r + 1)) *
            |(sheafChi k ((L.zpow (m : ℤ)).obj) : ℝ) -
              ((snapperIntersection k (r + 1) (fun _ ↦ L) : ℝ) / ((r + 1).factorial : ℝ)) *
                (m : ℝ) ^ (r + 1)|
        ≤ (((r + 1).factorial : ℝ) / (m : ℝ) ^ (r + 1)) * (C * (m : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_left (hC m hm) (by positivity)
      _ = (((r + 1).factorial : ℝ) * C) / (m : ℝ) := by
          rw [pow_succ]; field_simp
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((((r + 1).factorial : ℝ) * C) / ε)
  refine ⟨max N 1, fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right N 1) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hmN : (((r + 1).factorial : ℝ) * C) / ε < (m : ℝ) :=
    lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hm)
  have hlt : (((r + 1).factorial : ℝ) * C) / (m : ℝ) < ε := by
    rw [div_lt_iff₀ hm_pos]
    have h1 := (div_lt_iff₀ hε).mp hmN
    linarith
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hbound m hm1) hlt

end HilbertPolyAndAsymptotics

/-! ### 4. Multilinearity, Symmetry, Projection Formula, and Kleiman Nef Transfer -/

section MultilinearityProjectionAndNef

private lemma list_ofFn_update_comp_swap {α : Type*} {m : ℕ} (Ls : Fin (m + 1) → α)
    (i : Fin (m + 1)) (x : α) :
    List.ofFn ((Function.update Ls i x) ∘ Equiv.swap 0 i) =
      x :: List.ofFn (fun j : Fin m ↦ Ls (Equiv.swap 0 i j.succ)) := by
  rw [List.ofFn_succ]
  congr 1
  · simp
  · congr 1; funext j
    have hne : Equiv.swap (0 : Fin (m + 1)) i j.succ ≠ i := by
      intro h
      have h0 : j.succ = (0 : Fin (m + 1)) := by
        simpa using congrArg (Equiv.swap (0 : Fin (m + 1)) i) h
      exact Fin.succ_ne_zero j h0
    simp [Function.update_of_ne hne]

/-- **Multilinearity and symmetry transfer for `snapperIntersection`**: on a proper $k$-scheme over
an infinite field carrying an ample invertible sheaf $H$ with `topologicalKrullDim X ≤ n`,
`snapperIntersection k n` is permutation-invariant, additive in each coordinate under
`InvertibleSheaf.tensorProduct`, negates under `InvertibleSheaf.dual`, scales linearly under
`InvertibleSheaf.zpow`, and vanishes whenever any coordinate is trivial. -/
theorem snapperIntersection_multilinear_symm_transfer (k : Type u) [Field k] [Infinite k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (H : InvertibleSheaf X) (hH : H.IsAmple) {n : ℕ} (hn : topologicalKrullDim X ≤ n) :
    (∀ (σ : Equiv.Perm (Fin n)) (Ls : Fin n → InvertibleSheaf X),
      snapperIntersection k n (Ls ∘ σ) = snapperIntersection k n Ls) ∧
    (∀ (Ls : Fin n → InvertibleSheaf X) (i : Fin n) (L₁ L₂ : InvertibleSheaf X),
      snapperIntersection k n (Function.update Ls i (L₁.tensorProduct L₂)) =
        snapperIntersection k n (Function.update Ls i L₁) +
          snapperIntersection k n (Function.update Ls i L₂)) ∧
    (∀ (Ls : Fin n → InvertibleSheaf X) (i : Fin n) (L : InvertibleSheaf X),
      snapperIntersection k n (Function.update Ls i L.dual) =
        -snapperIntersection k n (Function.update Ls i L)) ∧
    (∀ (Ls : Fin n → InvertibleSheaf X) (i : Fin n) (L : InvertibleSheaf X) (m : ℤ),
      snapperIntersection k n (Function.update Ls i (L.zpow m)) =
        m * snapperIntersection k n (Function.update Ls i L)) ∧
    (∀ (Ls : Fin n → InvertibleSheaf X) (i : Fin n),
      snapperIntersection k n (Function.update Ls i (InvertibleSheaf.trivial X)) = 0) := by
  have _ : IsNoetherian X := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have _ : NoetherianSpace X := inferInstance
  have hsupp : supportDim (𝟙_ X.Modules) ≤ (n : WithBot ℕ∞) :=
    ((Topology.IsEmbedding.subtypeVal).isInducing.topologicalKrullDim_le).trans hn
  refine ⟨fun σ Ls ↦ snapperIntersection_perm k σ Ls, ?_, ?_, ?_, ?_⟩
  · intro Ls i L₁ L₂
    cases n with
    | zero => exact Fin.elim0 i
    | succ r =>
      rw [← snapperIntersection_perm k (Equiv.swap 0 i) (Function.update Ls i _),
        ← snapperIntersection_perm k (Equiv.swap 0 i) (Function.update Ls i L₁),
        ← snapperIntersection_perm k (Equiv.swap 0 i) (Function.update Ls i L₂),
        (snapperInvariant_eq_snapperIntersection_bridge k hn _).1,
        (snapperInvariant_eq_snapperIntersection_bridge k hn _).1,
        (snapperInvariant_eq_snapperIntersection_bridge k hn _).1,
        list_ofFn_update_comp_swap, list_ofFn_update_comp_swap, list_ofFn_update_comp_swap]
      exact snapperDiff_tensor_left k H hH L₁ L₂ _ (𝟙_ X.Modules) (by rwa [List.length_ofFn])
  · intro Ls i L
    cases n with
    | zero => exact Fin.elim0 i
    | succ r =>
      rw [← snapperIntersection_perm k (Equiv.swap 0 i) (Function.update Ls i L.dual),
        ← snapperIntersection_perm k (Equiv.swap 0 i) (Function.update Ls i L),
        (snapperInvariant_eq_snapperIntersection_bridge k hn _).1,
        (snapperInvariant_eq_snapperIntersection_bridge k hn _).1,
        list_ofFn_update_comp_swap, list_ofFn_update_comp_swap]
      exact snapperDiff_dual_left k H hH L _ (𝟙_ X.Modules) (by rwa [List.length_ofFn])
  · intro Ls i L m
    cases n with
    | zero => exact Fin.elim0 i
    | succ r =>
      rw [← snapperIntersection_perm k (Equiv.swap 0 i) (Function.update Ls i (L.zpow m)),
        ← snapperIntersection_perm k (Equiv.swap 0 i) (Function.update Ls i L),
        (snapperInvariant_eq_snapperIntersection_bridge k hn _).1,
        (snapperInvariant_eq_snapperIntersection_bridge k hn _).1,
        list_ofFn_update_comp_swap, list_ofFn_update_comp_swap]
      exact snapperDiff_zpow_left k H hH L m _ (𝟙_ X.Modules) (by rwa [List.length_ofFn])
  · intro Ls i
    cases n with
    | zero => exact Fin.elim0 i
    | succ r =>
      rw [← snapperIntersection_perm k (Equiv.swap 0 i) (Function.update Ls i _),
        (snapperInvariant_eq_snapperIntersection_bridge k hn _).1,
        list_ofFn_update_comp_swap, snapperDiff_trivial_left]

/-- **Leray projection-formula transfer for `snapperDiff`**: for a proper $k$-morphism
$g : W \to V$ between proper $k$-schemes with $\dim W, \dim V \le m$, every coherent sheaf $F$ on
$W$, and every `Ls : Fin n → InvertibleSheaf V`,
`snapperDiff k (List.ofFn (g^* Ls)) F` equals
`∑_{q=0}^m (-1)^q snapperDiff k (List.ofFn Ls) (R^q g_* F)`. -/
theorem snapperDiff_pullback_eq_sum_higherDirectImage (k : Type u) [Field k]
    {W V : Scheme.{u}} [Scheme.Over W (Spec (.of k))] [Scheme.Over V (Spec (.of k))]
    [IsProper (W ↘ Spec (.of k))] [IsProper (V ↘ Spec (.of k))]
    (g : W ⟶ V) [g.IsOver (Spec (.of k))]
    {m : ℕ} (hW : topologicalKrullDim W ≤ m) (hV : topologicalKrullDim V ≤ m)
    (n : ℕ) (F : W.Modules) [F.IsCoherent] (Ls : Fin n → InvertibleSheaf V) :
    snapperDiff k (List.ofFn (fun j ↦ (InvertibleSheaf.pullback g).obj (Ls j))) F =
      ∑ q ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ q * snapperDiff k (List.ofFn Ls) ((g.higherDirectImage q).obj F) := by
  have _ : IsNoetherian W := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (W ↘ Spec (.of k))
  have _ : IsNoetherian V := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (V ↘ Spec (.of k))
  have _ : NoetherianSpace W := inferInstance
  have _ : NoetherianSpace V := inferInstance
  rw [← snapperSheaf_eq_snapperDiff k hW n F (fun j ↦ (InvertibleSheaf.pullback g).obj (Ls j)),
    snapperSheaf_pullback_eq_sum_higherDirectImage k g hW hV n F Ls]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [snapperSheaf_eq_snapperDiff k hV n ((g.higherDirectImage q).obj F) Ls]

/-- **Closed-immersion projection-formula compatibility**: for a closed immersion
$i : Z \hookrightarrow X$ of $k$-schemes with `X` Noetherian and `topologicalKrullDim X ≤ n`,
`snapperIntersection k n (i^* Ls) = snapperDiff k (List.ofFn Ls) (i_* 𝒪_Z)`. -/
theorem snapperIntersection_pushforward_closedImmersion (k : Type u) [Field k]
    {Z X : Scheme.{u}} [Scheme.Over Z (Spec (.of k))] [Scheme.Over X (Spec (.of k))]
    [NoetherianSpace X]
    (i : Z ⟶ X) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]
    {n : ℕ} (hX : topologicalKrullDim X ≤ n)
    (Ls : Fin n → InvertibleSheaf X) :
    snapperIntersection k n (fun j ↦ (InvertibleSheaf.pullback i).obj (Ls j)) =
      snapperDiff k (List.ofFn Ls) ((Scheme.Modules.pushforward i).obj (𝟙_ Z.Modules)) := by
  rw [← snapperSheaf_unit_eq_snapperIntersection,
    ← snapperSheaf_pushforward_of_isClosedImmersion k i n n (𝟙_ Z.Modules) Ls,
    snapperSheaf_eq_snapperDiff k hX n ((Scheme.Modules.pushforward i).obj (𝟙_ Z.Modules)) Ls]

/-- **Kleiman nef nonnegativity transfer**: on an integral proper $k$-scheme over an infinite field
of positive dimension $d \ge 1$ carrying an ample invertible sheaf $H$, every nef invertible sheaf
$D$ satisfies `0 ≤ snapperIntersection k d (fun _ ↦ D)` and
`0 ≤ (hilbertPoly k d (𝟙_ X.Modules) D).coeff d`. -/
theorem nef_snapperDegree_nonneg_transfer (k : Type u) [Field k] [Infinite k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] [IsIntegral X]
    {d : ℕ} (hd1 : 1 ≤ d) (hdim : topologicalKrullDim X = (d : WithBot ℕ∞))
    (H : InvertibleSheaf X) (hH : H.IsAmple) (D : InvertibleSheaf X) (hD : IsNef k D) :
    0 ≤ snapperIntersection k d (fun _ ↦ D) ∧
      0 ≤ (hilbertPoly k d (𝟙_ X.Modules) D).coeff d := by
  have _ : IsNoetherian X := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have _ : NoetherianSpace X := inferInstance
  have hnonneg : 0 ≤ snapperDiff k (List.replicate d D) (𝟙_ X.Modules) :=
    snapperDiff_replicate_nonneg_of_isNef k hd1 hdim H hH D hD
  have hbridge : snapperIntersection k d (fun _ ↦ D) =
      snapperDiff k (List.replicate d D) (𝟙_ X.Modules) := by
    rw [(snapperInvariant_eq_snapperIntersection_bridge k hdim.le (fun _ ↦ D)).1, List.ofFn_const]
  refine ⟨hbridge ▸ hnonneg, ?_⟩
  rw [(snapperPoly_leadingCoeff_eq_intersection k hdim.le D).1]
  exact div_nonneg (by exact_mod_cast (hbridge ▸ hnonneg)) (by positivity)

/-- **Mixed ample intersection nonnegativity transfer**: on an integral proper $k$-scheme over an
infinite field of dimension $d$ carrying an ample bundle $H$, every $d$-tuple `Ls` of ample
invertible sheaves has `0 ≤ snapperIntersection k d Ls`. -/
theorem ample_snapperIntersection_nonneg_transfer (k : Type u) [Field k] [Infinite k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] [IsIntegral X]
    {d : ℕ} (hdim : topologicalKrullDim X = (d : WithBot ℕ∞))
    (H : InvertibleSheaf X) (hH : H.IsAmple) (Ls : Fin d → InvertibleSheaf X)
    (hLs : ∀ i, (Ls i).IsAmple) :
    0 ≤ snapperIntersection k d Ls := by
  have _ : IsNoetherian X := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have _ : NoetherianSpace X := inferInstance
  rw [(snapperInvariant_eq_snapperIntersection_bridge k hdim.le Ls).1]
  refine snapperDiff_ample_list_nonneg k d hdim H hH (List.ofFn Ls) (List.length_ofFn) ?_
  intro M hM
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hM
  exact hLs i

/-- **Mixed nef–ample intersection nonnegativity transfer**: on an integral proper $k$-scheme over
an infinite field of dimension $s + 1$ carrying an ample bundle $H$, for any nef invertible sheaf
$D$ and any $s$-tuple `Ms` of ample invertible sheaves,
`0 ≤ snapperIntersection k (s + 1) (Fin.cons D Ms)`. -/
theorem nef_ample_snapperIntersection_nonneg_transfer (k : Type u) [Field k] [Infinite k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] [IsIntegral X]
    {s : ℕ} (hdim : topologicalKrullDim X = ((s + 1 : ℕ) : WithBot ℕ∞))
    (H : InvertibleSheaf X) (hH : H.IsAmple) (D : InvertibleSheaf X) (hD : IsNef k D)
    (Ms : Fin s → InvertibleSheaf X) (hMs : ∀ i, (Ms i).IsAmple) :
    0 ≤ snapperIntersection k (s + 1) (Fin.cons D Ms) := by
  have _ : IsNoetherian X := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have _ : NoetherianSpace X := inferInstance
  rw [(snapperInvariant_eq_snapperIntersection_bridge k hdim.le (Fin.cons D Ms)).1,
    List.ofFn_succ, Fin.cons_zero]
  simp only [Fin.cons_succ]
  refine snapperDiff_nef_ample_list_nonneg k s hdim H hH D hD (List.ofFn Ms) (List.length_ofFn) ?_
  intro M hM
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hM
  exact hMs i

end MultilinearityProjectionAndNef

/-! ### 5. Concrete Witnesses on `Spec k` and `ℙ¹_k` -/

section ConcreteWitnesses

/-- **Concrete $0$-dimensional witness on `Spec k`**: `snapperIntersection`, `snapperDiff`, and
the leading coefficient of `hilbertPoly` all agree and equal `1` on `Spec k`. -/
theorem spec_field_snapper_bridge_witness (k : Type u) [Field k]
    (Ls : Fin 0 → InvertibleSheaf (Spec (.of k))) :
    snapperIntersection k 0 Ls = 1 ∧
      snapperDiff k [] (𝟙_ (Spec (.of k)).Modules) = 1 ∧
      (hilbertPoly k 0 (𝟙_ (Spec (.of k)).Modules) (InvertibleSheaf.trivial (Spec (.of k)))).coeff 0
        = 1 := by
  have hdim : topologicalKrullDim (Spec (.of k)) ≤ (0 : ℕ) := by
    change topologicalKrullDim (PrimeSpectrum k) ≤ (0 : ℕ)
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]
    simp
  have h1 := snapperIntersection_zero_spec_self k Ls
  have hbridge := (snapperInvariant_eq_snapperIntersection_bridge k hdim Ls).1
  rw [List.ofFn_zero] at hbridge
  have hlead := (snapperPoly_leadingCoeff_eq_intersection k hdim
    (InvertibleSheaf.trivial (Spec (.of k)))).1
  rw [snapperIntersection_zero_spec_self] at hlead
  exact ⟨h1, hbridge.symm.trans h1, by simpa using hlead⟩

/-- **Concrete $1$-dimensional witness on `ℙ¹_k`**: for every integer $n \in \mathbb{Z}$, the
twisting sheaf $\mathcal{O}_{\mathbb{P}^1_k}(n)$ satisfies
`snapperIntersection k 1 (fun _ ↦ 𝒪(n)) = n`, `snapperDiff k [𝒪(n)] (𝟙_) = n`, and
`(hilbertPoly k 1 (𝟙_) 𝒪(n)).coeff 1 = n`. -/
theorem projectiveLine_snapper_bridge_witness (k : Type u) [Field k] (n : ℤ) :
    let L : InvertibleSheaf (projectiveLine k) :=
      ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) n,
        inferInstance⟩
    snapperIntersection k 1 (fun _ ↦ L) = n ∧
      snapperDiff k [L] (𝟙_ (projectiveLine k).Modules) = n ∧
      (hilbertPoly k 1 (𝟙_ (projectiveLine k).Modules) L).coeff 1 = (n : ℚ) := by
  intro L
  have _ : IsNoetherian (projectiveLine k) :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (projectiveLine k ↘ Spec (.of k))
  have _ : NoetherianSpace (projectiveLine k) := inferInstance
  have hdim : topologicalKrullDim (projectiveLine k) ≤ (1 : ℕ) := by
    rw [Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := projectiveLine k) k]
    exact le_rfl
  have h1 : snapperIntersection k 1 (fun _ ↦ L) = n :=
    snapperIntersection_projectiveLine_twistingSheaf k n
  have hbridge := (snapperInvariant_eq_snapperIntersection_bridge k hdim (fun _ ↦ L)).1
  rw [List.ofFn_succ, List.ofFn_zero] at hbridge
  have hlead := (snapperPoly_leadingCoeff_eq_intersection k hdim L).1
  rw [h1] at hlead
  exact ⟨h1, hbridge.symm.trans h1, by simpa using hlead⟩

end ConcreteWitnesses

end AlgebraicGeometry.SnapperInterop
