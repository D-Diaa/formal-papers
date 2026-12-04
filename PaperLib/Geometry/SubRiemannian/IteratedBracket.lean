module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.LinearAlgebra.Dimension.Finrank

import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Iterated Lie Brackets and Filtration-Adapted Commutator Bases

Right-associated iterated Lie commutators, bracket-flag filtrations, bracket generation, pullback
equivariance, and existence of filtration-adapted commutator bases on manifolds
(`namespace Manifold`):

1. **Iterated Lie commutators and bracket flags**: recursive definition `Manifold.iteratedBracket`
   of right-associated iterated commutators `X_{(i₁, …, i_ℓ)}`, `C^ω` regularity on `C^ω` manifolds
   (`Manifold.contMDiff_omega_iteratedBracket`), reduction to `VectorField.lieBracket ℝ` on
   `Fin n → ℝ` (`Manifold.iteratedBracket_eq_on_model`), step-`ℓ` bracket flag submodules
   `Manifold.bracketFlag`, bracket-generating condition `Manifold.IsBracketGeneratingAt`, and
   filtration-adapted commutator bases `Manifold.IsAdaptedCommutatorBasisAt` with nondecreasing
   word-length weights `Manifold.adaptedWeights`.
2. **Pullback equivariance and existence of adapted commutator bases**: pullback by a `C^ω` partial
   diffeomorphism commutes with `Manifold.iteratedBracket` on its open source
   (`Manifold.mpullbackWithin_iteratedBracket`), and any finite-dimensional bracket-generating
   linearly independent family at `p` extends to a filtration-adapted commutator basis
   (`Manifold.exists_isAdaptedCommutatorBasisAt`).

## Main declarations

* `Manifold.iteratedBracket`, `Manifold.iteratedBracket_nil`, `Manifold.iteratedBracket_cons`,
  `Manifold.contMDiff_omega_iteratedBracket`, `Manifold.iteratedBracket_eq_on_model`.
* `Manifold.bracketFlag`, `Manifold.monotone_bracketFlag`, `Manifold.mem_bracketFlag_of_le`,
  `Manifold.bracketFlag_zero`, `Manifold.bracketFlag_one`, `Manifold.IsBracketGeneratingAt`,
  `Manifold.exists_bracketFlag_eq_top`.
* `Manifold.adaptedWeights`, `Manifold.IsAdaptedCommutatorBasisAt`,
  `Manifold.IsAdaptedCommutatorBasisAt.span_adapted_eq_bracketFlag`,
  `Manifold.IsAdaptedCommutatorBasisAt.two_le_adaptedWeights_of_le`.
* `Manifold.mpullbackWithin_iteratedBracket`, `Manifold.exists_isAdaptedCommutatorBasisAt`.
-/

public section

open Filter Function Set
open scoped Bundle ContDiff Manifold Topology

noncomputable section

namespace Manifold

/-! ### 1. Right-Associated Iterated Lie Commutators and Bracket Flags -/

section IteratedBracket

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The right-associated iterated Lie commutator of a family of vector fields `X` along the
nonempty word `a :: l` (of length `l.length + 1`), defined recursively by
`iteratedBracket I X a [] = X a` and
`iteratedBracket I X a (b :: rest) = [X a, iteratedBracket I X b rest]`. -/
def iteratedBracket (I : ModelWithCorners ℝ E H) {k : ℕ}
    (X : Fin k → (x : M) → TangentSpace I x) (a : Fin k) :
    List (Fin k) → (x : M) → TangentSpace I x
  | [] => X a
  | b :: rest => VectorField.mlieBracket I (X a) (iteratedBracket I X b rest)

/-- Base step of `Manifold.iteratedBracket` on a single-letter word. -/
@[simp, grind =]
theorem iteratedBracket_nil (I : ModelWithCorners ℝ E H) {k : ℕ}
    (X : Fin k → (x : M) → TangentSpace I x) (a : Fin k) :
    iteratedBracket I X a [] = X a := by rfl

/-- Recursive step of `Manifold.iteratedBracket` prepending a letter `a`. -/
@[simp, grind =]
theorem iteratedBracket_cons (I : ModelWithCorners ℝ E H) {k : ℕ}
    (X : Fin k → (x : M) → TangentSpace I x) (a b : Fin k) (rest : List (Fin k)) :
    iteratedBracket I X a (b :: rest) =
      VectorField.mlieBracket I (X a) (iteratedBracket I X b rest) := by rfl

private theorem contMDiff_omega_mlieBracket [CompleteSpace E] {I : ModelWithCorners ℝ E H}
    [IsManifold I ω M] {U V : (x : M) → TangentSpace I x}
    (hU : CMDiff ω (fun y ↦ (⟨y, U y⟩ : TangentBundle I M)))
    (hV : CMDiff ω (fun y ↦ (⟨y, V y⟩ : TangentBundle I M))) :
    CMDiff ω (fun y ↦ (⟨y, VectorField.mlieBracket I U V y⟩ : TangentBundle I M)) := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ω) (by simp)
  have : IsManifold I ((ω : ℕ∞ω) + 1) M := IsManifold.of_le (n := ω) (by simp)
  intro x
  have h := (hU x).contMDiffWithinAt.mlieBracketWithin_vectorField (hV x).contMDiffWithinAt
    uniqueMDiffOn_univ (mem_univ x) (m := ω) (by simp)
  simpa only [contMDiffWithinAt_univ, VectorField.mlieBracketWithin_univ] using h

/-- **Real-analyticity of iterated Lie commutators.** On a `C^ω` manifold modelled on a complete
normed space, if every generator `X i` is `C^ω`, then every right-associated iterated commutator
`iteratedBracket I X a l` is `C^ω`. -/
theorem contMDiff_omega_iteratedBracket [CompleteSpace E] {I : ModelWithCorners ℝ E H}
    [IsManifold I ω M] {k : ℕ} {X : Fin k → (x : M) → TangentSpace I x}
    (hX : ∀ i : Fin k, CMDiff ω (fun y ↦ (⟨y, X i y⟩ : TangentBundle I M)))
    (a : Fin k) (l : List (Fin k)) :
    CMDiff ω (fun y ↦ (⟨y, iteratedBracket I X a l y⟩ : TangentBundle I M)) := by
  induction l generalizing a with
  | nil => exact hX a
  | cons b rest ih => exact contMDiff_omega_mlieBracket (hX a) (ih b)

/-- On the model space `Fin n → ℝ`, `iteratedBracket` agrees with the right-associated fold of
`VectorField.lieBracket ℝ`. -/
theorem iteratedBracket_eq_on_model {n k : ℕ}
    (X : Fin k → (x : Fin n → ℝ) → TangentSpace 𝓘(ℝ, Fin n → ℝ) x)
    (a : Fin k) (l : List (Fin k)) :
    iteratedBracket 𝓘(ℝ, Fin n → ℝ) X a l =
      List.foldr (fun i V ↦ VectorField.lieBracket ℝ (X i) V)
        (X ((a :: l).getLast (List.cons_ne_nil a l))) (a :: l).dropLast := by
  induction l generalizing a with
  | nil => rfl
  | cons b rest ih =>
    rw [iteratedBracket_cons, VectorField.mlieBracket_eq_lieBracket, ih b,
      List.dropLast_cons_of_ne_nil (List.cons_ne_nil b rest),
      List.getLast_cons (List.cons_ne_nil b rest)]
    rfl

section FlagAndBasis

variable (I : ModelWithCorners ℝ E H) {k : ℕ}
  (X : Fin k → (x : M) → TangentSpace I x) (p : M)

/-- The step-`ℓ` bracket flag subspace generated by `X` at `p`, spanned by all right-associated
iterated commutators of word length at most `ℓ`. -/
def bracketFlag (ℓ : ℕ) : Submodule ℝ (TangentSpace I p) :=
  Submodule.span ℝ
    {v | ∃ (a : Fin k) (l : List (Fin k)), l.length + 1 ≤ ℓ ∧ v = iteratedBracket I X a l p}

/-- Definitional expansion of `Manifold.bracketFlag`. -/
theorem bracketFlag_def (ℓ : ℕ) :
    bracketFlag I X p ℓ = Submodule.span ℝ
      {v | ∃ (a : Fin k) (l : List (Fin k)), l.length + 1 ≤ ℓ ∧ v = iteratedBracket I X a l p} :=
  by rfl

/-- `Manifold.bracketFlag I X p` is monotone in the step bound `ℓ`. -/
theorem monotone_bracketFlag : Monotone (bracketFlag I X p) := fun _ _ hle ↦
  Submodule.span_mono fun _ ⟨a, l, hl, hv⟩ ↦ ⟨a, l, hl.trans hle, hv⟩

/-- Any right-associated iterated commutator of word length `≤ ℓ` belongs to
`Manifold.bracketFlag I X p ℓ`. -/
theorem mem_bracketFlag_of_le {a : Fin k} {l : List (Fin k)} {ℓ : ℕ} (hl : l.length + 1 ≤ ℓ) :
    iteratedBracket I X a l p ∈ bracketFlag I X p ℓ :=
  Submodule.subset_span ⟨a, l, hl, rfl⟩

/-- At step `0`, the bracket flag subspace is trivial. -/
@[simp]
theorem bracketFlag_zero : bracketFlag I X p 0 = ⊥ := by
  rw [bracketFlag_def, Submodule.span_eq_bot]; rintro _ ⟨_, _, hl, _⟩; omega

/-- At step `1`, the bracket flag subspace is spanned by the evaluated generators `X a p`. -/
@[simp]
theorem bracketFlag_one :
    bracketFlag I X p 1 = Submodule.span ℝ (range fun a : Fin k ↦ X a p) := by
  rw [bracketFlag_def]; congr 1; ext v
  refine ⟨?_, fun ⟨a, ha⟩ ↦ ⟨a, [], le_rfl, ha.symm⟩⟩
  rintro ⟨a, l, hl, rfl⟩
  have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hl0; exact ⟨a, rfl⟩

/-- A family of vector fields `X` is bracket-generating (satisfies Hörmander's condition) at `p`
if the supremum of its bracket flag subspaces equals the full tangent space `TangentSpace I p`. -/
def IsBracketGeneratingAt : Prop :=
  ⨆ ℓ, bracketFlag I X p ℓ = ⊤

/-- Definitional expansion of `Manifold.IsBracketGeneratingAt`. -/
theorem isBracketGeneratingAt_def :
    IsBracketGeneratingAt I X p = (⨆ ℓ, bracketFlag I X p ℓ = ⊤) := by rfl

/-- Characterization of `Manifold.IsBracketGeneratingAt` as `⨆ ℓ, bracketFlag I X p ℓ = ⊤`. -/
@[grind =]
theorem isBracketGeneratingAt_iff :
    IsBracketGeneratingAt I X p ↔ ⨆ ℓ, bracketFlag I X p ℓ = ⊤ := by rfl

/-- On a finite-dimensional manifold, a family `X` bracket-generating at `p` attains the full
tangent space at some finite step `s : ℕ`. -/
theorem exists_bracketFlag_eq_top [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} {k : ℕ}
    {X : Fin k → (x : M) → TangentSpace I x} {p : M}
    (hbg : IsBracketGeneratingAt I X p) :
    ∃ s : ℕ, bracketFlag I X p s = ⊤ := by
  have : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℝ) (M := TangentSpace I p)
  have hmem : ∀ v : TangentSpace I p, ∃ ℓ : ℕ, v ∈ bracketFlag I X p ℓ := fun v ↦
    (Submodule.mem_iSup_of_directed (bracketFlag I X p)
      (monotone_bracketFlag I X p).directed_le).mp (by rw [hbg]; trivial)
  choose step hstep using hmem
  refine ⟨S.sup step, top_unique ?_⟩
  rw [← hS, Submodule.span_le]
  exact fun v hv ↦ monotone_bracketFlag I X p (Finset.le_sup (f := step) hv) (hstep v)

/-- The word-length weight assigned to each word in a tuple `words : Fin n → Fin k × List (Fin k)`.
A word `(a, l)` represents the nonempty commutator `a :: l` of weight `l.length + 1`. -/
def adaptedWeights {n k : ℕ} (words : Fin n → Fin k × List (Fin k)) (i : Fin n) : ℕ :=
  (words i).2.length + 1

/-- Definitional expansion of `Manifold.adaptedWeights`. -/
theorem adaptedWeights_def {n k : ℕ} (words : Fin n → Fin k × List (Fin k)) (i : Fin n) :
    adaptedWeights words i = (words i).2.length + 1 := by rfl

/-- A generator word with empty tail has weight `1`. -/
@[simp]
theorem adaptedWeights_of_snd_nil {n k : ℕ} {words : Fin n → Fin k × List (Fin k)} {i : Fin n}
    (h : (words i).2 = []) : adaptedWeights words i = 1 := by simp [adaptedWeights, h]

/-- Every word-length weight is nonzero. -/
@[simp]
theorem adaptedWeights_ne_zero {n k : ℕ} (words : Fin n → Fin k × List (Fin k)) (i : Fin n) :
    adaptedWeights words i ≠ 0 := Nat.succ_ne_zero _

/-- Every word-length weight is strictly positive. -/
theorem adaptedWeights_pos {n k : ℕ} (words : Fin n → Fin k × List (Fin k)) (i : Fin n) :
    0 < adaptedWeights words i := Nat.succ_pos _

/-- Every word-length weight is at least `1`. -/
theorem one_le_adaptedWeights {n k : ℕ} (words : Fin n → Fin k × List (Fin k)) (i : Fin n) :
    1 ≤ adaptedWeights words i := Nat.succ_le_succ (Nat.zero_le _)

/-- A tuple of commutator words `words : Fin n → Fin k × List (Fin k)` is a *filtration-adapted
commutator basis* for `X` at `p` if its first `k` entries are the length-`1` generators, its
word-length weights are nondecreasing, the evaluated commutators form an `ℝ`-basis of
`TangentSpace I p`, and every iterated commutator of word length `ℓ` lies in the span of basis
elements of weight at most `ℓ`. -/
def IsAdaptedCommutatorBasisAt {n : ℕ} (words : Fin n → Fin k × List (Fin k)) : Prop :=
  (∀ (i : Fin n) (hi : i.val < k), words i = (⟨i.val, hi⟩, [])) ∧
  Monotone (fun i : Fin n ↦ (words i).2.length + 1) ∧
  LinearIndependent ℝ (fun i : Fin n ↦ iteratedBracket I X (words i).1 (words i).2 p) ∧
  Submodule.span ℝ
    (range (fun i : Fin n ↦ iteratedBracket I X (words i).1 (words i).2 p)) = ⊤ ∧
  ∀ (a : Fin k) (l : List (Fin k)),
    iteratedBracket I X a l p ∈
      Submodule.span ℝ
        {v | ∃ i : Fin n, (words i).2.length + 1 ≤ l.length + 1 ∧
          v = iteratedBracket I X (words i).1 (words i).2 p}

/-- Definitional expansion of `Manifold.IsAdaptedCommutatorBasisAt`. -/
theorem isAdaptedCommutatorBasisAt_def {n : ℕ} (words : Fin n → Fin k × List (Fin k)) :
    IsAdaptedCommutatorBasisAt I X p words =
      ((∀ (i : Fin n) (hi : i.val < k), words i = (⟨i.val, hi⟩, [])) ∧
      Monotone (fun i : Fin n ↦ (words i).2.length + 1) ∧
      LinearIndependent ℝ (fun i : Fin n ↦ iteratedBracket I X (words i).1 (words i).2 p) ∧
      Submodule.span ℝ
        (range (fun i : Fin n ↦ iteratedBracket I X (words i).1 (words i).2 p)) = ⊤ ∧
      ∀ (a : Fin k) (l : List (Fin k)),
        iteratedBracket I X a l p ∈
          Submodule.span ℝ
            {v | ∃ i : Fin n, (words i).2.length + 1 ≤ l.length + 1 ∧
              v = iteratedBracket I X (words i).1 (words i).2 p}) := by rfl

/-- Characterization of `Manifold.IsAdaptedCommutatorBasisAt`. -/
@[grind =]
theorem isAdaptedCommutatorBasisAt_iff {n : ℕ} (words : Fin n → Fin k × List (Fin k)) :
    IsAdaptedCommutatorBasisAt I X p words ↔
      (∀ (i : Fin n) (hi : i.val < k), words i = (⟨i.val, hi⟩, [])) ∧
      Monotone (fun i : Fin n ↦ (words i).2.length + 1) ∧
      LinearIndependent ℝ (fun i : Fin n ↦ iteratedBracket I X (words i).1 (words i).2 p) ∧
      Submodule.span ℝ
        (range (fun i : Fin n ↦ iteratedBracket I X (words i).1 (words i).2 p)) = ⊤ ∧
      ∀ (a : Fin k) (l : List (Fin k)),
        iteratedBracket I X a l p ∈
          Submodule.span ℝ
            {v | ∃ i : Fin n, (words i).2.length + 1 ≤ l.length + 1 ∧
              v = iteratedBracket I X (words i).1 (words i).2 p} := by rfl

end FlagAndBasis

/-- For a filtration-adapted commutator basis, the basis elements of weight at most `ℓ` span
exactly the step-`ℓ` bracket flag subspace `bracketFlag I X p ℓ`. -/
theorem IsAdaptedCommutatorBasisAt.span_adapted_eq_bracketFlag {I : ModelWithCorners ℝ E H}
    {n k : ℕ} {X : Fin k → (x : M) → TangentSpace I x} {p : M}
    {words : Fin n → Fin k × List (Fin k)} (h : IsAdaptedCommutatorBasisAt I X p words) (ℓ : ℕ) :
    Submodule.span ℝ
      {v | ∃ i : Fin n, adaptedWeights words i ≤ ℓ ∧
        v = iteratedBracket I X (words i).1 (words i).2 p} =
      bracketFlag I X p ℓ := by
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨i, hi, hv⟩ ↦ hv ▸ mem_bracketFlag_of_le I X p hi)
    (Submodule.span_le.mpr ?_)
  rintro _ ⟨a, l, hl, rfl⟩
  have hsub :
      {w | ∃ i : Fin n, (words i).2.length + 1 ≤ l.length + 1 ∧
        w = iteratedBracket I X (words i).1 (words i).2 p} ⊆
      {w | ∃ i : Fin n, adaptedWeights words i ≤ ℓ ∧
        w = iteratedBracket I X (words i).1 (words i).2 p} := by
    rintro w ⟨i, hi, hw⟩; exact ⟨i, hi.trans hl, hw⟩
  exact Submodule.span_mono hsub (h.2.2.2.2 a l)

/-- For a filtration-adapted commutator basis with `k ≤ n`, every weight at index `i ≥ k` is at
least `2`. -/
theorem IsAdaptedCommutatorBasisAt.two_le_adaptedWeights_of_le {I : ModelWithCorners ℝ E H}
    {n k : ℕ} {X : Fin k → (x : M) → TangentSpace I x} {p : M}
    {words : Fin n → Fin k × List (Fin k)} (h : IsAdaptedCommutatorBasisAt I X p words)
    (hkn : k ≤ n) {i : Fin n} (hi : k ≤ i.val) :
    2 ≤ adaptedWeights words i := by
  by_contra hlt
  have hlen : (words i).2 = [] := List.eq_nil_of_length_eq_zero (by
    rw [adaptedWeights_def] at hlt; omega)
  let j : Fin n := ⟨(words i).1.val, lt_of_lt_of_le (words i).1.isLt hkn⟩
  have hj : words j = ((words i).1, []) := h.1 j (words i).1.isLt
  have hji : j = i := h.2.2.1.injective (by rw [hj, hlen])
  have : j.val < k := (words i).1.isLt
  omega

end IteratedBracket

/-! ### 2. Pullback Equivariance and Existence of Adapted Commutator Bases -/

section PullbackAndExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Pullback equivariance of iterated Lie commutators.** Pulling back `C^ω` vector fields `X`
along a `C^ω` partial diffeomorphism `Φ` commutes with `Manifold.iteratedBracket` throughout
`Φ.source`. -/
theorem mpullbackWithin_iteratedBracket [CompleteSpace E]
    {I : ModelWithCorners ℝ E H} [IsManifold I ω M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ω N]
    (Φ : PartialDiffeomorph J I N M ω) {k : ℕ}
    {X : Fin k → (x : M) → TangentSpace I x}
    (hX : ∀ i : Fin k, CMDiff ω (fun y ↦ (⟨y, X i y⟩ : TangentBundle I M)))
    (a : Fin k) (l : List (Fin k)) :
    ∀ x ∈ Φ.source,
      iteratedBracket J (fun i ↦ VectorField.mpullbackWithin J I Φ (X i) Φ.source) a l x =
        VectorField.mpullbackWithin J I Φ (iteratedBracket I X a l) Φ.source x := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ω) (by simp)
  have : IsManifold J (minSmoothness ℝ 2) N := IsManifold.of_le (n := ω) (by simp)
  induction l generalizing a with
  | nil => intro x _; rfl
  | cons b rest ih =>
    intro x hx
    have hF : CompleteSpace F := by
      let e : F ≃L[ℝ] E :=
        (TauCeti.isLocalDiffeomorphAt_of_eqOn hx (eqOn_refl _ _)).mfderivToContinuousLinearEquiv
          (by simp)
      exact (completeSpace_congr (e := e.symm.toEquiv) e.symm.isUniformEmbedding).mp inferInstance
    have hcongr :
        iteratedBracket J (fun i ↦ VectorField.mpullbackWithin J I Φ (X i) Φ.source) b rest
          =ᶠ[𝓝 x]
        VectorField.mpullbackWithin J I Φ (iteratedBracket I X b rest) Φ.source :=
      Filter.eventuallyEq_of_mem (Φ.open_source.mem_nhds hx) (ih b)
    have hEqV : VectorField.mpullbackWithin J I Φ (X a) Φ.source =ᶠ[𝓝 x]
        VectorField.mpullbackWithin J I Φ (X a) Φ.source := EventuallyEq.rfl
    rw [iteratedBracket_cons, hEqV.mlieBracket_vectorField_eq hcongr,
      ← VectorField.mlieBracketWithin_of_isOpen Φ.open_source hx, iteratedBracket_cons]
    have hXa : MDiffAt[univ] (T% (X a)) (Φ x) :=
      ((hX a (Φ x)).mdifferentiableAt (by simp)).mdifferentiableWithinAt
    have hXbr : MDiffAt[univ] (T% (iteratedBracket I X b rest)) (Φ x) :=
      ((contMDiff_omega_iteratedBracket hX b rest (Φ x)).mdifferentiableAt
        (by simp)).mdifferentiableWithinAt
    have hpull := VectorField.mpullbackWithin_mlieBracketWithin (I := J) (I' := I)
      (f := Φ) (V := X a) (W := iteratedBracket I X b rest) (s := Φ.source) (t := univ)
      hXa hXbr Φ.open_source.uniqueMDiffOn (Φ.contMDiffOn x hx) hx (by simp) (by simp)
      (subset_closure (by rwa [Φ.open_source.interior_eq]))
    simpa only [VectorField.mlieBracketWithin_univ] using hpull.symm

/-- Inductive filtration-basis invariant up to step `s` (private helper). -/
private def IsAdaptedUpTo {I : ModelWithCorners ℝ E H} {k m : ℕ}
    (X : Fin k → (x : M) → TangentSpace I x) (p : M) (s : ℕ)
    (words : Fin m → Fin k × List (Fin k)) : Prop :=
  k ≤ m ∧
  (∀ (i : Fin m) (hi : i.val < k), words i = (⟨i.val, hi⟩, [])) ∧
  Monotone (fun i : Fin m ↦ (words i).2.length + 1) ∧
  (∀ i : Fin m, (words i).2.length + 1 ≤ s) ∧
  LinearIndependent ℝ (fun i : Fin m ↦ iteratedBracket I X (words i).1 (words i).2 p) ∧
  ∀ ℓ ≤ s, Submodule.span ℝ
    {v | ∃ i : Fin m, (words i).2.length + 1 ≤ ℓ ∧
      v = iteratedBracket I X (words i).1 (words i).2 p} = bracketFlag I X p ℓ

private theorem bracketFlag_succ_eq_sup {I : ModelWithCorners ℝ E H} {k : ℕ}
    (X : Fin k → (x : M) → TangentSpace I x) (p : M) (s : ℕ) :
    bracketFlag I X p (s + 1) =
      bracketFlag I X p s ⊔ Submodule.span ℝ
        {v | ∃ (a : Fin k) (l : List (Fin k)), l.length + 1 = s + 1 ∧
          v = iteratedBracket I X a l p} := by
  refine le_antisymm ?_ (sup_le (monotone_bracketFlag I X p (Nat.le_succ s))
    (Submodule.span_mono fun _ ⟨a, l, hl, hv⟩ ↦ ⟨a, l, le_of_eq hl, hv⟩))
  rw [bracketFlag_def, Submodule.span_le]
  rintro _ ⟨a, l, hl, rfl⟩
  rcases Nat.lt_or_eq_of_le hl with hlt | heq
  · exact Submodule.mem_sup_left (mem_bracketFlag_of_le I X p (Nat.lt_succ_iff.mp hlt))
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨a, l, heq, rfl⟩)

private theorem extend_adapted_codim [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} {k : ℕ}
    {X : Fin k → (x : M) → TangentSpace I x} {p : M} {s m : ℕ}
    (words : Fin m → Fin k × List (Fin k))
    (hprev_span : Submodule.span ℝ
      (range (fun i : Fin m ↦ iteratedBracket I X (words i).1 (words i).2 p)) =
      bracketFlag I X p s) :
    ∀ (r m' : ℕ) (words' : Fin m' → Fin k × List (Fin k)),
      m ≤ m' → Module.finrank ℝ (TangentSpace I p) - m' ≤ r →
      (∀ (i : Fin m') (hi : i.val < m), words' i = words ⟨i.val, hi⟩) →
      (∀ (i : Fin m'), m ≤ i.val → (words' i).2.length + 1 = s + 1) →
      LinearIndependent ℝ (fun i : Fin m' ↦ iteratedBracket I X (words' i).1 (words' i).2 p) →
      Submodule.span ℝ
        (range (fun i : Fin m' ↦ iteratedBracket I X (words' i).1 (words' i).2 p)) ≤
        bracketFlag I X p (s + 1) →
      ∃ (m'' : ℕ) (words'' : Fin m'' → Fin k × List (Fin k)),
        m ≤ m'' ∧
        (∀ (i : Fin m'') (hi : i.val < m), words'' i = words ⟨i.val, hi⟩) ∧
        (∀ (i : Fin m''), m ≤ i.val → (words'' i).2.length + 1 = s + 1) ∧
        LinearIndependent ℝ
          (fun i : Fin m'' ↦ iteratedBracket I X (words'' i).1 (words'' i).2 p) ∧
        Submodule.span ℝ
          (range (fun i : Fin m'' ↦ iteratedBracket I X (words'' i).1 (words'' i).2 p)) =
          bracketFlag I X p (s + 1) := by
  have : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
  intro r
  induction r with
  | zero =>
    intro m' words' hmm' hr hhead htail hlin' hsub
    have hm'_le : m' ≤ Module.finrank ℝ (TangentSpace I p) := by
      simpa only [Fintype.card_fin] using hlin'.fintype_card_le_finrank
    have htop : Submodule.span ℝ
        (range (fun i : Fin m' ↦ iteratedBracket I X (words' i).1 (words' i).2 p)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card hlin', Fintype.card_fin]; omega)
    exact ⟨m', words', hmm', hhead, htail, hlin', le_antisymm hsub (htop ▸ le_top)⟩
  | succ r ih =>
    intro m' words' hmm' hr hhead htail hlin' hsub
    by_cases hdone : Submodule.span ℝ
        (range (fun i : Fin m' ↦ iteratedBracket I X (words' i).1 (words' i).2 p)) =
        bracketFlag I X p (s + 1)
    · exact ⟨m', words', hmm', hhead, htail, hlin', hdone⟩
    · have hprev : bracketFlag I X p s ≤ Submodule.span ℝ
          (range (fun i : Fin m' ↦ iteratedBracket I X (words' i).1 (words' i).2 p)) := by
        rw [← hprev_span, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        refine Submodule.subset_span ⟨⟨i.val, lt_of_lt_of_le i.isLt hmm'⟩, ?_⟩
        dsimp only; rw [hhead ⟨i.val, lt_of_lt_of_le i.isLt hmm'⟩ i.isLt]
      have hex : ∃ (a : Fin k) (l : List (Fin k)), l.length + 1 = s + 1 ∧
          iteratedBracket I X a l p ∉ Submodule.span ℝ
            (range (fun i : Fin m' ↦ iteratedBracket I X (words' i).1 (words' i).2 p)) := by
        by_contra hall; push Not at hall; apply hdone
        refine le_antisymm hsub (bracketFlag_succ_eq_sup X p s ▸
          sup_le hprev (Submodule.span_le.mpr fun _ ⟨a, l, hl, hv⟩ ↦ hv ▸ hall a l hl))
      obtain ⟨a, l, hl, hnotmem⟩ := hex
      let words'' : Fin (m' + 1) → Fin k × List (Fin k) := Fin.snoc words' (a, l)
      have hfun_eq :
          (fun i : Fin (m' + 1) ↦ iteratedBracket I X (words'' i).1 (words'' i).2 p) =
            Fin.snoc (fun i : Fin m' ↦ iteratedBracket I X (words' i).1 (words' i).2 p)
              (iteratedBracket I X a l p) := by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [words'']
      have hlin'' : LinearIndependent ℝ
          (fun i : Fin (m' + 1) ↦ iteratedBracket I X (words'' i).1 (words'' i).2 p) :=
        hfun_eq ▸ hlin'.finSnoc hnotmem
      have hsub'' : Submodule.span ℝ
          (range (fun i : Fin (m' + 1) ↦ iteratedBracket I X (words'' i).1 (words'' i).2 p)) ≤
          bracketFlag I X p (s + 1) := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [words'', Fin.snoc_last]; exact mem_bracketFlag_of_le I X p (le_of_eq hl)
        · simp only [words'', Fin.snoc_castSucc]; exact hsub (Submodule.subset_span ⟨j, rfl⟩)
      refine ih (m' + 1) words'' (hmm'.trans (Nat.le_succ m')) (by omega) ?_ ?_ hlin'' hsub''
      · intro i; refine Fin.lastCases ?_ (fun j hj ↦ ?_) i
        · intro hi; simp only [Fin.val_last] at hi; omega
        · simp only [words'', Fin.snoc_castSucc, Fin.val_castSucc] at hj ⊢; exact hhead j hj
      · intro i; refine Fin.lastCases ?_ (fun j hj ↦ ?_) i
        · intro _; simp [words'', hl]
        · simp only [words'', Fin.snoc_castSucc, Fin.val_castSucc] at hj ⊢; exact htail j hj

private theorem extend_adapted_step [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} {k : ℕ}
    {X : Fin k → (x : M) → TangentSpace I x} {p : M} {s m : ℕ}
    {words : Fin m → Fin k × List (Fin k)} (h : IsAdaptedUpTo X p s words) :
    ∃ (m' : ℕ) (words' : Fin m' → Fin k × List (Fin k)), IsAdaptedUpTo X p (s + 1) words' := by
  obtain ⟨hkm, hprefix, hmono, hbound, hlin, hspan⟩ := h
  have hprev_span : Submodule.span ℝ
      (range (fun i : Fin m ↦ iteratedBracket I X (words i).1 (words i).2 p)) =
      bracketFlag I X p s := by
    rw [← hspan s le_rfl]; congr 1; ext v
    exact ⟨fun ⟨i, hv⟩ ↦ ⟨i, hbound i, hv.symm⟩, fun ⟨i, _, hv⟩ ↦ ⟨i, hv.symm⟩⟩
  obtain ⟨m', words', hmm', hhead, htail, hlin', hspan_top⟩ :=
    extend_adapted_codim words hprev_span (Module.finrank ℝ (TangentSpace I p) - m) m words
      le_rfl le_rfl (fun _ _ ↦ rfl) (fun i hi ↦ absurd i.isLt (not_lt.mpr hi)) hlin
      (hprev_span ▸ monotone_bracketFlag I X p (Nat.le_succ s))
  refine ⟨m', words', hkm.trans hmm', fun i hi ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_, hlin',
    fun ℓ hℓ ↦ ?_⟩
  · rw [hhead i (lt_of_lt_of_le hi hkm), hprefix ⟨i.val, lt_of_lt_of_le hi hkm⟩ hi]
  · dsimp only
    by_cases hj : j.val < m
    · have hi : i.val < m := lt_of_le_of_lt hij hj
      rw [hhead i hi, hhead j hj]; exact hmono hij
    · rw [htail j (not_lt.mp hj)]
      by_cases hi : i.val < m
      · rw [hhead i hi]; exact (hbound _).trans (Nat.le_succ s)
      · rw [htail i (not_lt.mp hi)]
  · by_cases hi : i.val < m
    · rw [hhead i hi]; exact (hbound _).trans (Nat.le_succ s)
    · rw [htail i (not_lt.mp hi)]
  · rcases Nat.lt_or_eq_of_le hℓ with hlt | rfl
    · rw [← hspan ℓ (Nat.lt_succ_iff.mp hlt)]; congr 1; ext v
      constructor
      · rintro ⟨i, hiw, rfl⟩
        have him : i.val < m := by by_contra hge; have := htail i (not_lt.mp hge); omega
        exact ⟨⟨i.val, him⟩, by rwa [← hhead i him], by rw [← hhead i him]⟩
      · rintro ⟨i, hiw, rfl⟩
        exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hmm'⟩, by rw [hhead _ i.isLt]; exact hiw,
          by rw [hhead _ i.isLt]⟩
    · rw [← hspan_top]; congr 1; ext v
      refine ⟨fun ⟨i, _, hv⟩ ↦ ⟨i, hv.symm⟩, fun ⟨i, hv⟩ ↦ ⟨i, ?_, hv.symm⟩⟩
      by_cases hi : i.val < m
      · rw [hhead i hi]; exact (hbound _).trans (Nat.le_succ s)
      · rw [htail i (not_lt.mp hi)]

/-- **Existence of filtration-adapted commutator bases.** On a finite-dimensional manifold of
dimension `n`, any family `X : Fin k → ...` that is linearly independent and bracket-generating at
`p` admits a filtration-adapted commutator basis `words : Fin n → Fin k × List (Fin k)` at `p`.
No manifold regularity hypothesis is needed here because `iteratedBracket` is total on sections
and the basis extraction is pointwise linear algebra in `TangentSpace I p`. -/
theorem exists_isAdaptedCommutatorBasisAt [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H}
    {n k : ℕ} {X : Fin k → (x : M) → TangentSpace I x} {p : M}
    (hdim : Module.finrank ℝ E = n)
    (hlin : LinearIndependent ℝ (fun i : Fin k ↦ X i p))
    (hbg : IsBracketGeneratingAt I X p) :
    ∃ words : Fin n → Fin k × List (Fin k), IsAdaptedCommutatorBasisAt I X p words := by
  have : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
  have hbuild : ∀ s : ℕ, ∃ (m : ℕ) (words : Fin m → Fin k × List (Fin k)),
      IsAdaptedUpTo X p (s + 1) words := by
    intro s
    induction s with
    | zero =>
      refine ⟨k, fun i ↦ (i, []), le_rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl,
        hlin, fun ℓ hℓ ↦ ?_⟩
      interval_cases ℓ
      · rw [bracketFlag_zero, Submodule.span_eq_bot]; rintro _ ⟨_, hi, _⟩; omega
      · rw [bracketFlag_one]; congr 1; ext v; simp [iteratedBracket_nil, eq_comm]
    | succ s ih =>
      obtain ⟨_, _, h⟩ := ih; exact extend_adapted_step h
  obtain ⟨s₀, hs₀⟩ := exists_bracketFlag_eq_top hbg
  obtain ⟨m, words, _, hpre, hmono, hbd, hli, hsp⟩ := hbuild s₀
  have hflag_top : bracketFlag I X p (s₀ + 1) = ⊤ :=
    top_unique (hs₀ ▸ monotone_bracketFlag I X p (Nat.le_succ s₀))
  have hspan_top : Submodule.span ℝ
      (range (fun i : Fin m ↦ iteratedBracket I X (words i).1 (words i).2 p)) = ⊤ := by
    rw [← hflag_top, ← hsp (s₀ + 1) le_rfl]; congr 1; ext v
    exact ⟨fun ⟨i, hv⟩ ↦ ⟨i, hbd i, hv.symm⟩, fun ⟨i, _, hv⟩ ↦ ⟨i, hv.symm⟩⟩
  have hmn : m = n := by
    have hcard := Module.finrank_eq_card_basis (Module.Basis.mk hli hspan_top.ge)
    rw [Fintype.card_fin] at hcard; exact hcard.symm.trans hdim
  subst hmn
  refine ⟨words, hpre, hmono, hli, hspan_top, fun a l ↦ ?_⟩
  rcases le_total (l.length + 1) (s₀ + 1) with hle | hge
  · rw [hsp (l.length + 1) hle]; exact mem_bracketFlag_of_le I X p le_rfl
  · have hsub :
        {v | ∃ i : Fin m, (words i).2.length + 1 ≤ s₀ + 1 ∧
          v = iteratedBracket I X (words i).1 (words i).2 p} ⊆
        {v | ∃ i : Fin m, (words i).2.length + 1 ≤ l.length + 1 ∧
          v = iteratedBracket I X (words i).1 (words i).2 p} := by
      rintro v ⟨i, hi, hv⟩; exact ⟨i, hi.trans hge, hv⟩
    exact Submodule.span_mono hsub (by rw [hsp (s₀ + 1) le_rfl, hflag_top]; trivial)

end PullbackAndExistence

end Manifold
