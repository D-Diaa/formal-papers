module

public import PaperLib.AlgebraicTopology.PersistentHomology.BoundedInterleaving.Erosion

/-!
# Simplicial Subcomplex Squeeze Stability and `ZMod 2` Sharpness Witnesses

This module specializes bounded-domain two-way and three-way interleavings to face-monotone weight
filtrations on `PreAbstractSimplicialComplex`, establishing simplicial subcomplex squeeze and
weight-shift interleavings (both bounded and global), real interleaving distance stability bounds
for three-way squeezes and single-vertex threshold diagrams (`vertexThresholdInterleaving`), and
domain-authentic non-vacuity and sharpness witnesses on `constZModTwoDiagram` in
`ModuleCat (ZMod 2)`.

## Main declarations

- `PreAbstractSimplicialComplex.boundedThreeWayInterleavingOfSqueeze`,
  `PreAbstractSimplicialComplex.persistentHomologyBoundedThreeWayInterleavingOfSqueeze`: bounded
  three-way `v`-interleavings on `(-∞, a₀]` induced by a subcomplex squeeze below `a₀`.
- `PreAbstractSimplicialComplex.interleavingFirstSecondOfSqueeze`,
  `PreAbstractSimplicialComplex.interleavingSecondThirdOfSqueeze`,
  `PreAbstractSimplicialComplex.boundedInterleavingOfWeightShift`,
  `PreAbstractSimplicialComplex.interleavingOfWeightShift`: global and bounded pairwise
  `v`-interleavings induced by subcomplex squeezes and mutual weight shifts.
- `PreAbstractSimplicialComplex.realInterleavingDist_firstSecond_of_squeeze_le`,
  `PreAbstractSimplicialComplex.realInterleavingDist_secondThird_of_squeeze_le`,
  `PreAbstractSimplicialComplex.realInterleavingDist_of_weight_shift_le`,
  `PreAbstractSimplicialComplex.vertexThresholdInterleaving`,
  `PreAbstractSimplicialComplex.realInterleavingDist_vertexThresholdDiagram_le`: real interleaving
  distance stability bounds for simplicial squeezes, weight shifts, and single-vertex thresholds.
- `CategoryTheory.constZModTwoDiagram`, `CategoryTheory.stepCutoffZModTwoHom`,
  `CategoryTheory.not_naturality_stepCutoffZModTwoHom`,
  `CategoryTheory.not_triangle_zero_constZModTwoDiagram`,
  `CategoryTheory.nonempty_boundedInterleaving_constZModTwoDiagram`: non-vacuity and sharpness
  witnesses for bounded-domain naturality and triangle commutativity on `ModuleCat (ZMod 2)`.
-/

@[expose] public section

open CategoryTheory PaperLib.CategoryTheory

universe u

/-! ### Simplicial subcomplex squeeze, threshold stability, and sharpness witnesses -/

namespace PreAbstractSimplicialComplex

section SimplicialSqueezeStability

variable {V : Type u}

section GeneralMonoidPoset

variable {P : Type*} [AddCommMonoid P] [Preorder P] [IsOrderedAddMonoid P]

/-- Bounded three-way `v`-interleaving on `(-∞, a₀]` in `PreAbstractSimplicialComplex V` induced by
a subcomplex squeeze below `a₀`. -/
def boundedThreeWayInterleavingOfSqueeze
    {K₁ K₂ K₃ : PreAbstractSimplicialComplex V} {w₁ w₂ w₃ : Finset V → P}
    (hw₁ : K₁.IsFaceMonotone w₁) (hw₂ : K₂.IsFaceMonotone w₂) (hw₃ : K₃.IsFaceMonotone w₃)
    (a₀ : P) {v : P} (hv : 0 ≤ v)
    (h₁₂ : ∀ a : P, a ≤ a₀ → K₁.weightSublevel hw₁ a ≤ K₂.weightSublevel hw₂ a)
    (h₂₃ : ∀ a : P, a ≤ a₀ → K₂.weightSublevel hw₂ a ≤ K₃.weightSublevel hw₃ a)
    (h₃₁ : ∀ a : P, a ≤ a₀ → K₃.weightSublevel hw₃ a ≤ K₁.weightSublevel hw₁ (a + v)) :
    BoundedThreeWayInterleaving
      (K₁.weightSublevelFunctor hw₁) (K₂.weightSublevelFunctor hw₂)
      (K₃.weightSublevelFunctor hw₃) a₀ hv where
  f a ha := homOfLE (h₁₂ a ha)
  g a ha := homOfLE (h₂₃ a ha)
  h a ha := homOfLE (h₃₁ a ha)
  naturality_f _ _ := Subsingleton.elim _ _
  naturality_g _ _ := Subsingleton.elim _ _
  naturality_h _ _ := Subsingleton.elim _ _
  f_g_h _ := Subsingleton.elim _ _
  g_h_f _ := Subsingleton.elim _ _
  h_f_g _ := Subsingleton.elim _ _

/-- First stage component of `boundedThreeWayInterleavingOfSqueeze`. -/
@[simp, grind =] lemma boundedThreeWayInterleavingOfSqueeze_f
    {K₁ K₂ K₃ : PreAbstractSimplicialComplex V} {w₁ w₂ w₃ : Finset V → P}
    (hw₁ : K₁.IsFaceMonotone w₁) (hw₂ : K₂.IsFaceMonotone w₂) (hw₃ : K₃.IsFaceMonotone w₃)
    (a₀ : P) {v : P} (hv : 0 ≤ v)
    (h₁₂ : ∀ a : P, a ≤ a₀ → K₁.weightSublevel hw₁ a ≤ K₂.weightSublevel hw₂ a)
    (h₂₃ : ∀ a : P, a ≤ a₀ → K₂.weightSublevel hw₂ a ≤ K₃.weightSublevel hw₃ a)
    (h₃₁ : ∀ a : P, a ≤ a₀ → K₃.weightSublevel hw₃ a ≤ K₁.weightSublevel hw₁ (a + v))
    (a : P) (ha : a ≤ a₀) :
    (boundedThreeWayInterleavingOfSqueeze hw₁ hw₂ hw₃ a₀ hv h₁₂ h₂₃ h₃₁).f a ha =
      homOfLE (h₁₂ a ha) := rfl

/-- Second stage component of `boundedThreeWayInterleavingOfSqueeze`. -/
@[simp, grind =] lemma boundedThreeWayInterleavingOfSqueeze_g
    {K₁ K₂ K₃ : PreAbstractSimplicialComplex V} {w₁ w₂ w₃ : Finset V → P}
    (hw₁ : K₁.IsFaceMonotone w₁) (hw₂ : K₂.IsFaceMonotone w₂) (hw₃ : K₃.IsFaceMonotone w₃)
    (a₀ : P) {v : P} (hv : 0 ≤ v)
    (h₁₂ : ∀ a : P, a ≤ a₀ → K₁.weightSublevel hw₁ a ≤ K₂.weightSublevel hw₂ a)
    (h₂₃ : ∀ a : P, a ≤ a₀ → K₂.weightSublevel hw₂ a ≤ K₃.weightSublevel hw₃ a)
    (h₃₁ : ∀ a : P, a ≤ a₀ → K₃.weightSublevel hw₃ a ≤ K₁.weightSublevel hw₁ (a + v))
    (a : P) (ha : a ≤ a₀) :
    (boundedThreeWayInterleavingOfSqueeze hw₁ hw₂ hw₃ a₀ hv h₁₂ h₂₃ h₃₁).g a ha =
      homOfLE (h₂₃ a ha) := rfl

/-- Third stage component of `boundedThreeWayInterleavingOfSqueeze`. -/
@[simp, grind =] lemma boundedThreeWayInterleavingOfSqueeze_h
    {K₁ K₂ K₃ : PreAbstractSimplicialComplex V} {w₁ w₂ w₃ : Finset V → P}
    (hw₁ : K₁.IsFaceMonotone w₁) (hw₂ : K₂.IsFaceMonotone w₂) (hw₃ : K₃.IsFaceMonotone w₃)
    (a₀ : P) {v : P} (hv : 0 ≤ v)
    (h₁₂ : ∀ a : P, a ≤ a₀ → K₁.weightSublevel hw₁ a ≤ K₂.weightSublevel hw₂ a)
    (h₂₃ : ∀ a : P, a ≤ a₀ → K₂.weightSublevel hw₂ a ≤ K₃.weightSublevel hw₃ a)
    (h₃₁ : ∀ a : P, a ≤ a₀ → K₃.weightSublevel hw₃ a ≤ K₁.weightSublevel hw₁ (a + v))
    (a : P) (ha : a ≤ a₀) :
    (boundedThreeWayInterleavingOfSqueeze hw₁ hw₂ hw₃ a₀ hv h₁₂ h₂₃ h₃₁).h a ha =
      homOfLE (h₃₁ a ha) := rfl

/-- Bounded three-way `v`-interleaving on `(-∞, a₀]` between degree-`k` simplicial persistent
homology diagrams induced by a subcomplex squeeze below `a₀`. -/
noncomputable def persistentHomologyBoundedThreeWayInterleavingOfSqueeze
    {K₁ K₂ K₃ : PreAbstractSimplicialComplex V} {w₁ w₂ w₃ : Finset V → P}
    (hw₁ : K₁.IsFaceMonotone w₁) (hw₂ : K₂.IsFaceMonotone w₂) (hw₃ : K₃.IsFaceMonotone w₃)
    (k : ℕ) (a₀ : P) {v : P} (hv : 0 ≤ v)
    (h₁₂ : ∀ a : P, a ≤ a₀ → K₁.weightSublevel hw₁ a ≤ K₂.weightSublevel hw₂ a)
    (h₂₃ : ∀ a : P, a ≤ a₀ → K₂.weightSublevel hw₂ a ≤ K₃.weightSublevel hw₃ a)
    (h₃₁ : ∀ a : P, a ≤ a₀ → K₃.weightSublevel hw₃ a ≤ K₁.weightSublevel hw₁ (a + v)) :
    BoundedThreeWayInterleaving
      (K₁.persistentHomologyDiagram hw₁ k) (K₂.persistentHomologyDiagram hw₂ k)
      (K₃.persistentHomologyDiagram hw₃ k) a₀ hv :=
  (boundedThreeWayInterleavingOfSqueeze hw₁ hw₂ hw₃ a₀ hv h₁₂ h₂₃ h₃₁).whiskerRight
    (zmodTwoHomologyFunctor V k)

/-- Definitional unfolding of `persistentHomologyBoundedThreeWayInterleavingOfSqueeze`. -/
lemma persistentHomologyBoundedThreeWayInterleavingOfSqueeze_def
    {K₁ K₂ K₃ : PreAbstractSimplicialComplex V} {w₁ w₂ w₃ : Finset V → P}
    (hw₁ : K₁.IsFaceMonotone w₁) (hw₂ : K₂.IsFaceMonotone w₂) (hw₃ : K₃.IsFaceMonotone w₃)
    (k : ℕ) (a₀ : P) {v : P} (hv : 0 ≤ v)
    (h₁₂ : ∀ a : P, a ≤ a₀ → K₁.weightSublevel hw₁ a ≤ K₂.weightSublevel hw₂ a)
    (h₂₃ : ∀ a : P, a ≤ a₀ → K₂.weightSublevel hw₂ a ≤ K₃.weightSublevel hw₃ a)
    (h₃₁ : ∀ a : P, a ≤ a₀ → K₃.weightSublevel hw₃ a ≤ K₁.weightSublevel hw₁ (a + v)) :
    persistentHomologyBoundedThreeWayInterleavingOfSqueeze hw₁ hw₂ hw₃ k a₀ hv h₁₂ h₂₃ h₃₁ =
      (boundedThreeWayInterleavingOfSqueeze hw₁ hw₂ hw₃ a₀ hv h₁₂ h₂₃ h₃₁).whiskerRight
        (zmodTwoHomologyFunctor V k) := rfl

/-- First stage component of `persistentHomologyBoundedThreeWayInterleavingOfSqueeze`. -/
@[simp, grind =]
lemma persistentHomologyBoundedThreeWayInterleavingOfSqueeze_f
    {K₁ K₂ K₃ : PreAbstractSimplicialComplex V} {w₁ w₂ w₃ : Finset V → P}
    (hw₁ : K₁.IsFaceMonotone w₁) (hw₂ : K₂.IsFaceMonotone w₂) (hw₃ : K₃.IsFaceMonotone w₃)
    (k : ℕ) (a₀ : P) {v : P} (hv : 0 ≤ v)
    (h₁₂ : ∀ a : P, a ≤ a₀ → K₁.weightSublevel hw₁ a ≤ K₂.weightSublevel hw₂ a)
    (h₂₃ : ∀ a : P, a ≤ a₀ → K₂.weightSublevel hw₂ a ≤ K₃.weightSublevel hw₃ a)
    (h₃₁ : ∀ a : P, a ≤ a₀ → K₃.weightSublevel hw₃ a ≤ K₁.weightSublevel hw₁ (a + v))
    (a : P) (ha : a ≤ a₀) :
    (persistentHomologyBoundedThreeWayInterleavingOfSqueeze hw₁ hw₂ hw₃ k a₀ hv h₁₂ h₂₃ h₃₁).f
        a ha = (zmodTwoHomologyFunctor V k).map (homOfLE (h₁₂ a ha)) := rfl

/-- Second stage component of `persistentHomologyBoundedThreeWayInterleavingOfSqueeze`. -/
@[simp, grind =]
lemma persistentHomologyBoundedThreeWayInterleavingOfSqueeze_g
    {K₁ K₂ K₃ : PreAbstractSimplicialComplex V} {w₁ w₂ w₃ : Finset V → P}
    (hw₁ : K₁.IsFaceMonotone w₁) (hw₂ : K₂.IsFaceMonotone w₂) (hw₃ : K₃.IsFaceMonotone w₃)
    (k : ℕ) (a₀ : P) {v : P} (hv : 0 ≤ v)
    (h₁₂ : ∀ a : P, a ≤ a₀ → K₁.weightSublevel hw₁ a ≤ K₂.weightSublevel hw₂ a)
    (h₂₃ : ∀ a : P, a ≤ a₀ → K₂.weightSublevel hw₂ a ≤ K₃.weightSublevel hw₃ a)
    (h₃₁ : ∀ a : P, a ≤ a₀ → K₃.weightSublevel hw₃ a ≤ K₁.weightSublevel hw₁ (a + v))
    (a : P) (ha : a ≤ a₀) :
    (persistentHomologyBoundedThreeWayInterleavingOfSqueeze hw₁ hw₂ hw₃ k a₀ hv h₁₂ h₂₃ h₃₁).g
        a ha = (zmodTwoHomologyFunctor V k).map (homOfLE (h₂₃ a ha)) := rfl

/-- Third stage component of `persistentHomologyBoundedThreeWayInterleavingOfSqueeze`. -/
@[simp, grind =]
lemma persistentHomologyBoundedThreeWayInterleavingOfSqueeze_h
    {K₁ K₂ K₃ : PreAbstractSimplicialComplex V} {w₁ w₂ w₃ : Finset V → P}
    (hw₁ : K₁.IsFaceMonotone w₁) (hw₂ : K₂.IsFaceMonotone w₂) (hw₃ : K₃.IsFaceMonotone w₃)
    (k : ℕ) (a₀ : P) {v : P} (hv : 0 ≤ v)
    (h₁₂ : ∀ a : P, a ≤ a₀ → K₁.weightSublevel hw₁ a ≤ K₂.weightSublevel hw₂ a)
    (h₂₃ : ∀ a : P, a ≤ a₀ → K₂.weightSublevel hw₂ a ≤ K₃.weightSublevel hw₃ a)
    (h₃₁ : ∀ a : P, a ≤ a₀ → K₃.weightSublevel hw₃ a ≤ K₁.weightSublevel hw₁ (a + v))
    (a : P) (ha : a ≤ a₀) :
    (persistentHomologyBoundedThreeWayInterleavingOfSqueeze hw₁ hw₂ hw₃ k a₀ hv h₁₂ h₂₃ h₃₁).h
        a ha = (zmodTwoHomologyFunctor V k).map (homOfLE (h₃₁ a ha)) := rfl

/-- Global pairwise `v`-interleaving between `K₁.persistentHomologyDiagram hw₁ k` and
`K₂.persistentHomologyDiagram hw₂ k` induced by a global subcomplex squeeze across all `a : P`. -/
noncomputable def interleavingFirstSecondOfSqueeze
    {K₁ K₂ K₃ : PreAbstractSimplicialComplex V} {w₁ w₂ w₃ : Finset V → P}
    (hw₁ : K₁.IsFaceMonotone w₁) (hw₂ : K₂.IsFaceMonotone w₂) (hw₃ : K₃.IsFaceMonotone w₃)
    (k : ℕ) {v : P} (hv : 0 ≤ v)
    (h₁₂ : ∀ a : P, K₁.weightSublevel hw₁ a ≤ K₂.weightSublevel hw₂ a)
    (h₂₃ : ∀ a : P, K₂.weightSublevel hw₂ a ≤ K₃.weightSublevel hw₃ a)
    (h₃₁ : ∀ a : P, K₃.weightSublevel hw₃ a ≤ K₁.weightSublevel hw₁ (a + v)) :
    Interleaving (K₁.persistentHomologyDiagram hw₁ k) (K₂.persistentHomologyDiagram hw₂ k) hv :=
  (BoundedInterleaving.toInterleaving
    (fun a₀ ↦ (boundedThreeWayInterleavingOfSqueeze hw₁ hw₂ hw₃ a₀ hv
      (fun a _ ↦ h₁₂ a) (fun a _ ↦ h₂₃ a) (fun a _ ↦ h₃₁ a)).toFirstSecond)
    (fun _ _ ↦ Subsingleton.elim _ _) (fun _ _ ↦ Subsingleton.elim _ _)).whiskerRight
    (zmodTwoHomologyFunctor V k)

/-- Definitional unfolding of `interleavingFirstSecondOfSqueeze`. -/
lemma interleavingFirstSecondOfSqueeze_def
    {K₁ K₂ K₃ : PreAbstractSimplicialComplex V} {w₁ w₂ w₃ : Finset V → P}
    (hw₁ : K₁.IsFaceMonotone w₁) (hw₂ : K₂.IsFaceMonotone w₂) (hw₃ : K₃.IsFaceMonotone w₃)
    (k : ℕ) {v : P} (hv : 0 ≤ v)
    (h₁₂ : ∀ a : P, K₁.weightSublevel hw₁ a ≤ K₂.weightSublevel hw₂ a)
    (h₂₃ : ∀ a : P, K₂.weightSublevel hw₂ a ≤ K₃.weightSublevel hw₃ a)
    (h₃₁ : ∀ a : P, K₃.weightSublevel hw₃ a ≤ K₁.weightSublevel hw₁ (a + v)) :
    interleavingFirstSecondOfSqueeze hw₁ hw₂ hw₃ k hv h₁₂ h₂₃ h₃₁ =
      (BoundedInterleaving.toInterleaving
        (fun a₀ ↦ (boundedThreeWayInterleavingOfSqueeze hw₁ hw₂ hw₃ a₀ hv
          (fun a _ ↦ h₁₂ a) (fun a _ ↦ h₂₃ a) (fun a _ ↦ h₃₁ a)).toFirstSecond)
        (fun _ _ ↦ Subsingleton.elim _ _) (fun _ _ ↦ Subsingleton.elim _ _)).whiskerRight
        (zmodTwoHomologyFunctor V k) := rfl

/-- Forward component of `interleavingFirstSecondOfSqueeze` at parameter `a`. -/
@[simp]
lemma interleavingFirstSecondOfSqueeze_φ
    {K₁ K₂ K₃ : PreAbstractSimplicialComplex V} {w₁ w₂ w₃ : Finset V → P}
    (hw₁ : K₁.IsFaceMonotone w₁) (hw₂ : K₂.IsFaceMonotone w₂) (hw₃ : K₃.IsFaceMonotone w₃)
    (k : ℕ) {v : P} (hv : 0 ≤ v)
    (h₁₂ : ∀ a : P, K₁.weightSublevel hw₁ a ≤ K₂.weightSublevel hw₂ a)
    (h₂₃ : ∀ a : P, K₂.weightSublevel hw₂ a ≤ K₃.weightSublevel hw₃ a)
    (h₃₁ : ∀ a : P, K₃.weightSublevel hw₃ a ≤ K₁.weightSublevel hw₁ (a + v)) (a : P) :
    (interleavingFirstSecondOfSqueeze hw₁ hw₂ hw₃ k hv h₁₂ h₂₃ h₃₁).φ a =
      (zmodTwoHomologyFunctor V k).map
        (homOfLE ((h₁₂ a).trans (K₂.weightSublevel_mono hw₂ (le_add_of_nonneg_right hv)))) := rfl

/-- Backward component of `interleavingFirstSecondOfSqueeze` at parameter `a`. -/
@[simp]
lemma interleavingFirstSecondOfSqueeze_ψ
    {K₁ K₂ K₃ : PreAbstractSimplicialComplex V} {w₁ w₂ w₃ : Finset V → P}
    (hw₁ : K₁.IsFaceMonotone w₁) (hw₂ : K₂.IsFaceMonotone w₂) (hw₃ : K₃.IsFaceMonotone w₃)
    (k : ℕ) {v : P} (hv : 0 ≤ v)
    (h₁₂ : ∀ a : P, K₁.weightSublevel hw₁ a ≤ K₂.weightSublevel hw₂ a)
    (h₂₃ : ∀ a : P, K₂.weightSublevel hw₂ a ≤ K₃.weightSublevel hw₃ a)
    (h₃₁ : ∀ a : P, K₃.weightSublevel hw₃ a ≤ K₁.weightSublevel hw₁ (a + v)) (a : P) :
    (interleavingFirstSecondOfSqueeze hw₁ hw₂ hw₃ k hv h₁₂ h₂₃ h₃₁).ψ a =
      (zmodTwoHomologyFunctor V k).map (homOfLE ((h₂₃ a).trans (h₃₁ a))) := rfl

/-- Global pairwise `v`-interleaving between `K₂.persistentHomologyDiagram hw₂ k` and
`K₃.persistentHomologyDiagram hw₃ k` induced by a global subcomplex squeeze across all `a : P`. -/
noncomputable def interleavingSecondThirdOfSqueeze
    {K₁ K₂ K₃ : PreAbstractSimplicialComplex V} {w₁ w₂ w₃ : Finset V → P}
    (hw₁ : K₁.IsFaceMonotone w₁) (hw₂ : K₂.IsFaceMonotone w₂) (hw₃ : K₃.IsFaceMonotone w₃)
    (k : ℕ) {v : P} (hv : 0 ≤ v)
    (h₁₂ : ∀ a : P, K₁.weightSublevel hw₁ a ≤ K₂.weightSublevel hw₂ a)
    (h₂₃ : ∀ a : P, K₂.weightSublevel hw₂ a ≤ K₃.weightSublevel hw₃ a)
    (h₃₁ : ∀ a : P, K₃.weightSublevel hw₃ a ≤ K₁.weightSublevel hw₁ (a + v)) :
    Interleaving (K₂.persistentHomologyDiagram hw₂ k) (K₃.persistentHomologyDiagram hw₃ k) hv :=
  (BoundedInterleaving.toInterleaving
    (fun a₀ ↦ (boundedThreeWayInterleavingOfSqueeze hw₁ hw₂ hw₃ (a₀ + v) hv
      (fun a _ ↦ h₁₂ a) (fun a _ ↦ h₂₃ a) (fun a _ ↦ h₃₁ a)).toSecondThirdOfAdd)
    (fun _ _ ↦ Subsingleton.elim _ _) (fun _ _ ↦ Subsingleton.elim _ _)).whiskerRight
    (zmodTwoHomologyFunctor V k)

/-- Definitional unfolding of `interleavingSecondThirdOfSqueeze`. -/
lemma interleavingSecondThirdOfSqueeze_def
    {K₁ K₂ K₃ : PreAbstractSimplicialComplex V} {w₁ w₂ w₃ : Finset V → P}
    (hw₁ : K₁.IsFaceMonotone w₁) (hw₂ : K₂.IsFaceMonotone w₂) (hw₃ : K₃.IsFaceMonotone w₃)
    (k : ℕ) {v : P} (hv : 0 ≤ v)
    (h₁₂ : ∀ a : P, K₁.weightSublevel hw₁ a ≤ K₂.weightSublevel hw₂ a)
    (h₂₃ : ∀ a : P, K₂.weightSublevel hw₂ a ≤ K₃.weightSublevel hw₃ a)
    (h₃₁ : ∀ a : P, K₃.weightSublevel hw₃ a ≤ K₁.weightSublevel hw₁ (a + v)) :
    interleavingSecondThirdOfSqueeze hw₁ hw₂ hw₃ k hv h₁₂ h₂₃ h₃₁ =
      (BoundedInterleaving.toInterleaving
        (fun a₀ ↦ (boundedThreeWayInterleavingOfSqueeze hw₁ hw₂ hw₃ (a₀ + v) hv
          (fun a _ ↦ h₁₂ a) (fun a _ ↦ h₂₃ a) (fun a _ ↦ h₃₁ a)).toSecondThirdOfAdd)
        (fun _ _ ↦ Subsingleton.elim _ _) (fun _ _ ↦ Subsingleton.elim _ _)).whiskerRight
        (zmodTwoHomologyFunctor V k) := rfl

/-- Forward component of `interleavingSecondThirdOfSqueeze` at parameter `a`. -/
@[simp]
lemma interleavingSecondThirdOfSqueeze_φ
    {K₁ K₂ K₃ : PreAbstractSimplicialComplex V} {w₁ w₂ w₃ : Finset V → P}
    (hw₁ : K₁.IsFaceMonotone w₁) (hw₂ : K₂.IsFaceMonotone w₂) (hw₃ : K₃.IsFaceMonotone w₃)
    (k : ℕ) {v : P} (hv : 0 ≤ v)
    (h₁₂ : ∀ a : P, K₁.weightSublevel hw₁ a ≤ K₂.weightSublevel hw₂ a)
    (h₂₃ : ∀ a : P, K₂.weightSublevel hw₂ a ≤ K₃.weightSublevel hw₃ a)
    (h₃₁ : ∀ a : P, K₃.weightSublevel hw₃ a ≤ K₁.weightSublevel hw₁ (a + v)) (a : P) :
    (interleavingSecondThirdOfSqueeze hw₁ hw₂ hw₃ k hv h₁₂ h₂₃ h₃₁).φ a =
      (zmodTwoHomologyFunctor V k).map
        (homOfLE ((h₂₃ a).trans (K₃.weightSublevel_mono hw₃ (le_add_of_nonneg_right hv)))) := rfl

/-- Backward component of `interleavingSecondThirdOfSqueeze` at parameter `a`. -/
@[simp]
lemma interleavingSecondThirdOfSqueeze_ψ
    {K₁ K₂ K₃ : PreAbstractSimplicialComplex V} {w₁ w₂ w₃ : Finset V → P}
    (hw₁ : K₁.IsFaceMonotone w₁) (hw₂ : K₂.IsFaceMonotone w₂) (hw₃ : K₃.IsFaceMonotone w₃)
    (k : ℕ) {v : P} (hv : 0 ≤ v)
    (h₁₂ : ∀ a : P, K₁.weightSublevel hw₁ a ≤ K₂.weightSublevel hw₂ a)
    (h₂₃ : ∀ a : P, K₂.weightSublevel hw₂ a ≤ K₃.weightSublevel hw₃ a)
    (h₃₁ : ∀ a : P, K₃.weightSublevel hw₃ a ≤ K₁.weightSublevel hw₁ (a + v)) (a : P) :
    (interleavingSecondThirdOfSqueeze hw₁ hw₂ hw₃ k hv h₁₂ h₂₃ h₃₁).ψ a =
      (zmodTwoHomologyFunctor V k).map (homOfLE ((h₃₁ a).trans (h₁₂ (a + v)))) := rfl

/-- Bounded two-way `v`-interleaving on `(-∞, a₀]` between persistent homology diagrams induced by
mutual sublevel shift inclusions below `a₀`. -/
noncomputable def boundedInterleavingOfWeightShift
    {K₁ K₂ : PreAbstractSimplicialComplex V} {w₁ w₂ : Finset V → P}
    (hw₁ : K₁.IsFaceMonotone w₁) (hw₂ : K₂.IsFaceMonotone w₂) (k : ℕ) (a₀ : P)
    {v : P} (hv : 0 ≤ v)
    (h₁₂ : ∀ a : P, a ≤ a₀ → K₁.weightSublevel hw₁ a ≤ K₂.weightSublevel hw₂ (a + v))
    (h₂₁ : ∀ a : P, a ≤ a₀ → K₂.weightSublevel hw₂ a ≤ K₁.weightSublevel hw₁ (a + v)) :
    BoundedInterleaving
      (K₁.persistentHomologyDiagram hw₁ k) (K₂.persistentHomologyDiagram hw₂ k) a₀ hv :=
  ({ φ := fun a ha ↦ homOfLE (h₁₂ a ha)
     ψ := fun a ha ↦ homOfLE (h₂₁ a ha)
     naturality_φ := fun _ _ ↦ Subsingleton.elim _ _
     naturality_ψ := fun _ _ ↦ Subsingleton.elim _ _
     φ_ψ := fun _ ↦ Subsingleton.elim _ _
     ψ_φ := fun _ ↦ Subsingleton.elim _ _ } :
    BoundedInterleaving (K₁.weightSublevelFunctor hw₁) (K₂.weightSublevelFunctor hw₂)
      a₀ hv).whiskerRight (zmodTwoHomologyFunctor V k)

/-- Definitional unfolding of `boundedInterleavingOfWeightShift`. -/
lemma boundedInterleavingOfWeightShift_def
    {K₁ K₂ : PreAbstractSimplicialComplex V} {w₁ w₂ : Finset V → P}
    (hw₁ : K₁.IsFaceMonotone w₁) (hw₂ : K₂.IsFaceMonotone w₂) (k : ℕ) (a₀ : P)
    {v : P} (hv : 0 ≤ v)
    (h₁₂ : ∀ a : P, a ≤ a₀ → K₁.weightSublevel hw₁ a ≤ K₂.weightSublevel hw₂ (a + v))
    (h₂₁ : ∀ a : P, a ≤ a₀ → K₂.weightSublevel hw₂ a ≤ K₁.weightSublevel hw₁ (a + v)) :
    boundedInterleavingOfWeightShift hw₁ hw₂ k a₀ hv h₁₂ h₂₁ =
      ({ φ := fun a ha ↦ homOfLE (h₁₂ a ha)
         ψ := fun a ha ↦ homOfLE (h₂₁ a ha)
         naturality_φ := fun _ _ ↦ Subsingleton.elim _ _
         naturality_ψ := fun _ _ ↦ Subsingleton.elim _ _
         φ_ψ := fun _ ↦ Subsingleton.elim _ _
         ψ_φ := fun _ ↦ Subsingleton.elim _ _ } :
        BoundedInterleaving (K₁.weightSublevelFunctor hw₁) (K₂.weightSublevelFunctor hw₂)
          a₀ hv).whiskerRight (zmodTwoHomologyFunctor V k) := rfl

/-- Forward component of `boundedInterleavingOfWeightShift` at `a ≤ a₀`. -/
@[simp, grind =]
lemma boundedInterleavingOfWeightShift_φ
    {K₁ K₂ : PreAbstractSimplicialComplex V} {w₁ w₂ : Finset V → P}
    (hw₁ : K₁.IsFaceMonotone w₁) (hw₂ : K₂.IsFaceMonotone w₂) (k : ℕ) (a₀ : P)
    {v : P} (hv : 0 ≤ v)
    (h₁₂ : ∀ a : P, a ≤ a₀ → K₁.weightSublevel hw₁ a ≤ K₂.weightSublevel hw₂ (a + v))
    (h₂₁ : ∀ a : P, a ≤ a₀ → K₂.weightSublevel hw₂ a ≤ K₁.weightSublevel hw₁ (a + v))
    (a : P) (ha : a ≤ a₀) :
    (boundedInterleavingOfWeightShift hw₁ hw₂ k a₀ hv h₁₂ h₂₁).φ a ha =
      (zmodTwoHomologyFunctor V k).map (homOfLE (h₁₂ a ha)) := rfl

/-- Backward component of `boundedInterleavingOfWeightShift` at `a ≤ a₀`. -/
@[simp, grind =]
lemma boundedInterleavingOfWeightShift_ψ
    {K₁ K₂ : PreAbstractSimplicialComplex V} {w₁ w₂ : Finset V → P}
    (hw₁ : K₁.IsFaceMonotone w₁) (hw₂ : K₂.IsFaceMonotone w₂) (k : ℕ) (a₀ : P)
    {v : P} (hv : 0 ≤ v)
    (h₁₂ : ∀ a : P, a ≤ a₀ → K₁.weightSublevel hw₁ a ≤ K₂.weightSublevel hw₂ (a + v))
    (h₂₁ : ∀ a : P, a ≤ a₀ → K₂.weightSublevel hw₂ a ≤ K₁.weightSublevel hw₁ (a + v))
    (a : P) (ha : a ≤ a₀) :
    (boundedInterleavingOfWeightShift hw₁ hw₂ k a₀ hv h₁₂ h₂₁).ψ a ha =
      (zmodTwoHomologyFunctor V k).map (homOfLE (h₂₁ a ha)) := rfl

/-- Global `v`-interleaving between persistent homology diagrams induced by mutual sublevel shift
inclusions across all `a : P`. -/
noncomputable def interleavingOfWeightShift
    {K₁ K₂ : PreAbstractSimplicialComplex V} {w₁ w₂ : Finset V → P}
    (hw₁ : K₁.IsFaceMonotone w₁) (hw₂ : K₂.IsFaceMonotone w₂) (k : ℕ) {v : P} (hv : 0 ≤ v)
    (h₁₂ : ∀ a : P, K₁.weightSublevel hw₁ a ≤ K₂.weightSublevel hw₂ (a + v))
    (h₂₁ : ∀ a : P, K₂.weightSublevel hw₂ a ≤ K₁.weightSublevel hw₁ (a + v)) :
    Interleaving (K₁.persistentHomologyDiagram hw₁ k) (K₂.persistentHomologyDiagram hw₂ k) hv :=
  (BoundedInterleaving.toInterleaving
    (fun _ ↦
      { φ := fun a _ ↦ homOfLE (h₁₂ a)
        ψ := fun a _ ↦ homOfLE (h₂₁ a)
        naturality_φ := fun _ _ ↦ Subsingleton.elim _ _
        naturality_ψ := fun _ _ ↦ Subsingleton.elim _ _
        φ_ψ := fun _ ↦ Subsingleton.elim _ _
        ψ_φ := fun _ ↦ Subsingleton.elim _ _ })
    (fun _ _ ↦ Subsingleton.elim _ _) (fun _ _ ↦ Subsingleton.elim _ _)).whiskerRight
    (zmodTwoHomologyFunctor V k)

/-- Definitional unfolding of `interleavingOfWeightShift`. -/
lemma interleavingOfWeightShift_def
    {K₁ K₂ : PreAbstractSimplicialComplex V} {w₁ w₂ : Finset V → P}
    (hw₁ : K₁.IsFaceMonotone w₁) (hw₂ : K₂.IsFaceMonotone w₂) (k : ℕ) {v : P} (hv : 0 ≤ v)
    (h₁₂ : ∀ a : P, K₁.weightSublevel hw₁ a ≤ K₂.weightSublevel hw₂ (a + v))
    (h₂₁ : ∀ a : P, K₂.weightSublevel hw₂ a ≤ K₁.weightSublevel hw₁ (a + v)) :
    interleavingOfWeightShift hw₁ hw₂ k hv h₁₂ h₂₁ =
      (BoundedInterleaving.toInterleaving
        (fun _ ↦
          { φ := fun a _ ↦ homOfLE (h₁₂ a)
            ψ := fun a _ ↦ homOfLE (h₂₁ a)
            naturality_φ := fun _ _ ↦ Subsingleton.elim _ _
            naturality_ψ := fun _ _ ↦ Subsingleton.elim _ _
            φ_ψ := fun _ ↦ Subsingleton.elim _ _
            ψ_φ := fun _ ↦ Subsingleton.elim _ _ })
        (fun _ _ ↦ Subsingleton.elim _ _) (fun _ _ ↦ Subsingleton.elim _ _)).whiskerRight
        (zmodTwoHomologyFunctor V k) := rfl

/-- Forward component of `interleavingOfWeightShift` at parameter `a`. -/
@[simp, grind =]
lemma interleavingOfWeightShift_φ
    {K₁ K₂ : PreAbstractSimplicialComplex V} {w₁ w₂ : Finset V → P}
    (hw₁ : K₁.IsFaceMonotone w₁) (hw₂ : K₂.IsFaceMonotone w₂) (k : ℕ) {v : P} (hv : 0 ≤ v)
    (h₁₂ : ∀ a : P, K₁.weightSublevel hw₁ a ≤ K₂.weightSublevel hw₂ (a + v))
    (h₂₁ : ∀ a : P, K₂.weightSublevel hw₂ a ≤ K₁.weightSublevel hw₁ (a + v)) (a : P) :
    (interleavingOfWeightShift hw₁ hw₂ k hv h₁₂ h₂₁).φ a =
      (zmodTwoHomologyFunctor V k).map (homOfLE (h₁₂ a)) := rfl

/-- Backward component of `interleavingOfWeightShift` at parameter `a`. -/
@[simp, grind =]
lemma interleavingOfWeightShift_ψ
    {K₁ K₂ : PreAbstractSimplicialComplex V} {w₁ w₂ : Finset V → P}
    (hw₁ : K₁.IsFaceMonotone w₁) (hw₂ : K₂.IsFaceMonotone w₂) (k : ℕ) {v : P} (hv : 0 ≤ v)
    (h₁₂ : ∀ a : P, K₁.weightSublevel hw₁ a ≤ K₂.weightSublevel hw₂ (a + v))
    (h₂₁ : ∀ a : P, K₂.weightSublevel hw₂ a ≤ K₁.weightSublevel hw₁ (a + v)) (a : P) :
    (interleavingOfWeightShift hw₁ hw₂ k hv h₁₂ h₂₁).ψ a =
      (zmodTwoHomologyFunctor V k).map (homOfLE (h₂₁ a)) := rfl

end GeneralMonoidPoset

section RealSqueezeAndThresholdStability

/-- Real interleaving distance bound `d_I(H_k(K₁, w₁), H_k(K₂, w₂)) ≤ ε` induced by a global
simplicial subcomplex squeeze over `ℝ` (`0 ≤ ε`). -/
theorem realInterleavingDist_firstSecond_of_squeeze_le
    {K₁ K₂ K₃ : PreAbstractSimplicialComplex V} {w₁ w₂ w₃ : Finset V → ℝ}
    (hw₁ : K₁.IsFaceMonotone w₁) (hw₂ : K₂.IsFaceMonotone w₂) (hw₃ : K₃.IsFaceMonotone w₃)
    (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (h₁₂ : ∀ a : ℝ, K₁.weightSublevel hw₁ a ≤ K₂.weightSublevel hw₂ a)
    (h₂₃ : ∀ a : ℝ, K₂.weightSublevel hw₂ a ≤ K₃.weightSublevel hw₃ a)
    (h₃₁ : ∀ a : ℝ, K₃.weightSublevel hw₃ a ≤ K₁.weightSublevel hw₁ (a + ε)) :
    realInterleavingDist (K₁.persistentHomologyDiagram hw₁ k)
      (K₂.persistentHomologyDiagram hw₂ k) ≤ ENNReal.ofReal ε := by
  rw [realInterleavingDist_def, ENNReal.ofReal_eq_coe_nnreal hε]
  exact interleavingDist_le_of_interleaving (hσ := Preorder.monotone_realShiftRay) (δ := ⟨ε, hε⟩)
    (interleavingFirstSecondOfSqueeze hw₁ hw₂ hw₃ k hε h₁₂ h₂₃ h₃₁)

/-- Real interleaving distance bound `d_I(H_k(K₂, w₂), H_k(K₃, w₃)) ≤ ε` induced by a global
simplicial subcomplex squeeze over `ℝ` (`0 ≤ ε`). -/
theorem realInterleavingDist_secondThird_of_squeeze_le
    {K₁ K₂ K₃ : PreAbstractSimplicialComplex V} {w₁ w₂ w₃ : Finset V → ℝ}
    (hw₁ : K₁.IsFaceMonotone w₁) (hw₂ : K₂.IsFaceMonotone w₂) (hw₃ : K₃.IsFaceMonotone w₃)
    (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (h₁₂ : ∀ a : ℝ, K₁.weightSublevel hw₁ a ≤ K₂.weightSublevel hw₂ a)
    (h₂₃ : ∀ a : ℝ, K₂.weightSublevel hw₂ a ≤ K₃.weightSublevel hw₃ a)
    (h₃₁ : ∀ a : ℝ, K₃.weightSublevel hw₃ a ≤ K₁.weightSublevel hw₁ (a + ε)) :
    realInterleavingDist (K₂.persistentHomologyDiagram hw₂ k)
      (K₃.persistentHomologyDiagram hw₃ k) ≤ ENNReal.ofReal ε := by
  rw [realInterleavingDist_def, ENNReal.ofReal_eq_coe_nnreal hε]
  exact interleavingDist_le_of_interleaving (hσ := Preorder.monotone_realShiftRay) (δ := ⟨ε, hε⟩)
    (interleavingSecondThirdOfSqueeze hw₁ hw₂ hw₃ k hε h₁₂ h₂₃ h₃₁)

/-- Real interleaving distance bound `d_I(H_k(K₁, w₁), H_k(K₂, w₂)) ≤ ε` under mutual sublevel
shift inclusions over `ℝ` (`0 ≤ ε`). -/
theorem realInterleavingDist_of_weight_shift_le
    {K₁ K₂ : PreAbstractSimplicialComplex V} {w₁ w₂ : Finset V → ℝ}
    (hw₁ : K₁.IsFaceMonotone w₁) (hw₂ : K₂.IsFaceMonotone w₂) (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (h₁₂ : ∀ a : ℝ, K₁.weightSublevel hw₁ a ≤ K₂.weightSublevel hw₂ (a + ε))
    (h₂₁ : ∀ a : ℝ, K₂.weightSublevel hw₂ a ≤ K₁.weightSublevel hw₁ (a + ε)) :
    realInterleavingDist (K₁.persistentHomologyDiagram hw₁ k)
      (K₂.persistentHomologyDiagram hw₂ k) ≤ ENNReal.ofReal ε := by
  rw [realInterleavingDist_def, ENNReal.ofReal_eq_coe_nnreal hε]
  exact interleavingDist_le_of_interleaving (hσ := Preorder.monotone_realShiftRay) (δ := ⟨ε, hε⟩)
    (interleavingOfWeightShift hw₁ hw₂ k hε h₁₂ h₂₁)

/-- Sublevel shift inclusion for single-vertex constant weights across `|t₁ - t₂|`. -/
theorem weightSublevel_ofVertex_const_le_add_abs (v₀ : V) (t₁ t₂ a : ℝ) :
    (ofVertex v₀).weightSublevel (isFaceMonotone_const (ofVertex v₀) t₁) a ≤
      (ofVertex v₀).weightSublevel (isFaceMonotone_const (ofVertex v₀) t₂) (a + |t₁ - t₂|) := by
  intro σ hσ
  change σ ∈ (ofVertex v₀).weightSublevel _ _ at hσ ⊢
  rw [mem_weightSublevel_iff] at hσ ⊢
  have hdiff : t₂ - t₁ ≤ |t₁ - t₂| := neg_sub t₁ t₂ ▸ neg_le_abs (t₁ - t₂)
  exact ⟨hσ.1, (sub_le_iff_le_add'.mp hdiff).trans (add_le_add_left hσ.2 |t₁ - t₂|)⟩

/-- Explicit `|t₁ - t₂|`-interleaving between `vertexThresholdDiagram v₀ t₁ k` and
`vertexThresholdDiagram v₀ t₂ k`. -/
noncomputable def vertexThresholdInterleaving (v₀ : V) (t₁ t₂ : ℝ) (k : ℕ) :
    Interleaving (vertexThresholdDiagram v₀ t₁ k) (vertexThresholdDiagram v₀ t₂ k)
      (abs_nonneg (t₁ - t₂)) :=
  interleavingOfWeightShift
    (isFaceMonotone_const (ofVertex v₀) t₁) (isFaceMonotone_const (ofVertex v₀) t₂) k
    (abs_nonneg (t₁ - t₂))
    (weightSublevel_ofVertex_const_le_add_abs v₀ t₁ t₂)
    (fun a ↦ abs_sub_comm t₂ t₁ ▸ weightSublevel_ofVertex_const_le_add_abs v₀ t₂ t₁ a)

/-- Definitional unfolding of `vertexThresholdInterleaving`. -/
lemma vertexThresholdInterleaving_def (v₀ : V) (t₁ t₂ : ℝ) (k : ℕ) :
    vertexThresholdInterleaving v₀ t₁ t₂ k =
      interleavingOfWeightShift
        (isFaceMonotone_const (ofVertex v₀) t₁) (isFaceMonotone_const (ofVertex v₀) t₂) k
        (abs_nonneg (t₁ - t₂))
        (weightSublevel_ofVertex_const_le_add_abs v₀ t₁ t₂)
        (fun a ↦ abs_sub_comm t₂ t₁ ▸ weightSublevel_ofVertex_const_le_add_abs v₀ t₂ t₁ a) :=
  rfl

/-- Single-vertex threshold stability:
`realInterleavingDist (vertexThresholdDiagram v₀ t₁ k) (vertexThresholdDiagram v₀ t₂ k) ≤
  ENNReal.ofReal |t₁ - t₂|`. -/
theorem realInterleavingDist_vertexThresholdDiagram_le (v₀ : V) (t₁ t₂ : ℝ) (k : ℕ) :
    realInterleavingDist (vertexThresholdDiagram v₀ t₁ k) (vertexThresholdDiagram v₀ t₂ k) ≤
      ENNReal.ofReal |t₁ - t₂| := by
  rw [realInterleavingDist_def, ENNReal.ofReal_eq_coe_nnreal (abs_nonneg (t₁ - t₂))]
  exact interleavingDist_le_of_interleaving (hσ := Preorder.monotone_realShiftRay)
    (δ := ⟨|t₁ - t₂|, abs_nonneg (t₁ - t₂)⟩) (vertexThresholdInterleaving v₀ t₁ t₂ k)

end RealSqueezeAndThresholdStability

end SimplicialSqueezeStability

end PreAbstractSimplicialComplex

/-! ### Non-vacuity and sharpness witnesses on `ModuleCat (ZMod 2)` -/

namespace CategoryTheory

section ZModTwoWitnesses

/-- Constant persistence module `ℝ ⥤ ModuleCat.{0} (ZMod 2)` with fiber `ZMod 2` at every real
parameter and identity transition maps. -/
def constZModTwoDiagram : ℝ ⥤ ModuleCat.{0} (ZMod 2) :=
  (Functor.const ℝ).obj (ModuleCat.of (ZMod 2) (ZMod 2))

/-- Definitional unfolding of `CategoryTheory.constZModTwoDiagram`. -/
lemma constZModTwoDiagram_def :
    constZModTwoDiagram = (Functor.const ℝ).obj (ModuleCat.of (ZMod 2) (ZMod 2)) := rfl

/-- Fiber of `CategoryTheory.constZModTwoDiagram` at `a : ℝ`. -/
@[simp, grind =] lemma constZModTwoDiagram_obj (a : ℝ) :
    constZModTwoDiagram.obj a = ModuleCat.of (ZMod 2) (ZMod 2) := rfl

/-- Transition morphism of `CategoryTheory.constZModTwoDiagram` along `f : a ⟶ b`. -/
@[simp] lemma constZModTwoDiagram_map {a b : ℝ} (f : a ⟶ b) :
    constZModTwoDiagram.map f = 𝟙 (ModuleCat.of (ZMod 2) (ZMod 2)) := rfl

/-- Step-cutoff morphism family on `constZModTwoDiagram` equal to `𝟙 _` for `a ≤ 0` and `0` for
`0 < a`, witnessing failure of naturality across `0 ≤ 1`. -/
noncomputable def stepCutoffZModTwoHom (a : ℝ) :
    constZModTwoDiagram.obj a ⟶ constZModTwoDiagram.obj (a + 1) := by
  classical
  exact if a ≤ 0 then 𝟙 (ModuleCat.of (ZMod 2) (ZMod 2)) else 0

/-- Explicit piecewise presentation of `CategoryTheory.stepCutoffZModTwoHom`. -/
lemma stepCutoffZModTwoHom_def (a : ℝ) :
    stepCutoffZModTwoHom a =
      @ite (constZModTwoDiagram.obj a ⟶ constZModTwoDiagram.obj (a + 1)) (a ≤ 0)
        (Classical.propDecidable (a ≤ 0)) (𝟙 (ModuleCat.of (ZMod 2) (ZMod 2))) 0 := rfl

/-- Negative witness for bounded-domain naturality: on `constZModTwoDiagram`,
`stepCutoffZModTwoHom` violates naturality along `0 ≤ 1 ≤ 1`. -/
theorem not_naturality_stepCutoffZModTwoHom :
    ¬ (∀ {a b : ℝ} (hab : a ≤ b), b ≤ 1 →
      constZModTwoDiagram.map (homOfLE hab) ≫ stepCutoffZModTwoHom b =
        stepCutoffZModTwoHom a ≫
          constZModTwoDiagram.map (homOfLE (add_le_add_left hab 1))) := by
  intro hnat
  have h01 := hnat (zero_le_one : (0 : ℝ) ≤ 1) le_rfl
  have h01' :
      (stepCutoffZModTwoHom 1 : ModuleCat.of (ZMod 2) (ZMod 2) ⟶ ModuleCat.of (ZMod 2) (ZMod 2)) =
        stepCutoffZModTwoHom 0 :=
    (Category.id_comp (stepCutoffZModTwoHom 1 :
      ModuleCat.of (ZMod 2) (ZMod 2) ⟶ ModuleCat.of (ZMod 2) (ZMod 2))).symm.trans
      (h01.trans (Category.comp_id (stepCutoffZModTwoHom 0 :
        ModuleCat.of (ZMod 2) (ZMod 2) ⟶ ModuleCat.of (ZMod 2) (ZMod 2))))
  have h0 :
      (stepCutoffZModTwoHom 0 : ModuleCat.of (ZMod 2) (ZMod 2) ⟶ ModuleCat.of (ZMod 2) (ZMod 2)) =
        𝟙 (ModuleCat.of (ZMod 2) (ZMod 2)) :=
    ite_eq_left (le_rfl : (0 : ℝ) ≤ 0)
  have h1 :
      (stepCutoffZModTwoHom 1 : ModuleCat.of (ZMod 2) (ZMod 2) ⟶ ModuleCat.of (ZMod 2) (ZMod 2)) =
        0 :=
    ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 0)
  have heq :
      (0 : ModuleCat.of (ZMod 2) (ZMod 2) ⟶ ModuleCat.of (ZMod 2) (ZMod 2)) =
        𝟙 (ModuleCat.of (ZMod 2) (ZMod 2)) :=
    h1.symm.trans (h01'.trans h0)
  have hval : (0 : ZMod 2) = 1 :=
    congrArg (fun f : ModuleCat.of (ZMod 2) (ZMod 2) ⟶ ModuleCat.of (ZMod 2) (ZMod 2) ↦
      ModuleCat.Hom.hom f (1 : ZMod 2)) heq
  exact zero_ne_one hval

/-- Negative witness for bounded-domain triangle commutativity: on `constZModTwoDiagram`, the
natural zero morphism family `a ↦ 0` fails the two-step triangle identity at `a = 0`. -/
theorem not_triangle_zero_constZModTwoDiagram :
    ¬ ((0 : constZModTwoDiagram.obj 0 ⟶ constZModTwoDiagram.obj (0 + 1)) ≫
        (0 : constZModTwoDiagram.obj (0 + 1) ⟶ constZModTwoDiagram.obj ((0 + 1) + 1)) =
      constZModTwoDiagram.map
        (homOfLE ((le_add_of_nonneg_right (add_nonneg zero_le_one zero_le_one)).trans
          (add_assoc (0 : ℝ) 1 1).symm.le))) := by
  intro htri
  rw [Limits.zero_comp, constZModTwoDiagram_map] at htri
  have hval :
      (0 : ModuleCat.of (ZMod 2) (ZMod 2) ⟶ ModuleCat.of (ZMod 2) (ZMod 2)).hom (1 : ZMod 2) =
        (𝟙 (ModuleCat.of (ZMod 2) (ZMod 2)) :
          ModuleCat.of (ZMod 2) (ZMod 2) ⟶ ModuleCat.of (ZMod 2) (ZMod 2)).hom (1 : ZMod 2) :=
    congrArg (fun f : ModuleCat.of (ZMod 2) (ZMod 2) ⟶ ModuleCat.of (ZMod 2) (ZMod 2) ↦
      f.hom (1 : ZMod 2)) htri
  rw [ModuleCat.hom_zero, ModuleCat.hom_id, LinearMap.zero_apply, LinearMap.id_apply] at hval
  exact zero_ne_one hval

/-- Positive non-vacuity witness on `constZModTwoDiagram`: `constZModTwoDiagram` admits a genuine
bounded `1`-interleaving on `(-∞, 1]`. -/
theorem nonempty_boundedInterleaving_constZModTwoDiagram :
    Nonempty (BoundedInterleaving constZModTwoDiagram constZModTwoDiagram 1
      (zero_le_one : (0 : ℝ) ≤ 1)) :=
  ⟨BoundedInterleaving.ofInterleaving
    ((Interleaving.refl constZModTwoDiagram).mono zero_le_one) 1⟩

end ZModTwoWitnesses

end CategoryTheory

end
