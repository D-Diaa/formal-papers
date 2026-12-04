module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.PullbackCarrier

import PaperLib.AlgebraicGeometry.Divisor.Numerical.Monodromy
import PaperLib.Data.Set.DoubleCounting

/-!
# Scheme-Theoretic Witness Sets, Base-Change Slices, and Adapted Linear Projections

This module develops scheme-theoretic witness sets and witness supersets cut out by pairs of
closed immersions into an ambient scheme $A$, compatibility with scheme-theoretic intersections
$V \times_A L$, base-change pullbacks along arbitrary scheme morphisms $f : B \longrightarrow A$,
fiber transport along pullback homotopy families $A \times_U T$, closed-point hyperplane slices on
the affine line $\mathrm{Spec}(K[X])$ over an arbitrary field $K$, coordinate witness sets and
degree-fiber decompositions, and adapted block-matrix image witness sections over semirings and
rings.

## Main declarations

- `AlgebraicGeometry.IsSchemeWitnessSet`, `AlgebraicGeometry.IsSchemeWitnessSuperset`,
  `AlgebraicGeometry.IsSchemeWitnessSet.eq_of_isSchemeWitnessSet`,
  `AlgebraicGeometry.IsSchemeWitnessSet.degree_unique`,
  `AlgebraicGeometry.IsSchemeWitnessSet.isSchemeWitnessSuperset`,
  `AlgebraicGeometry.IsSchemeWitnessSet.isClosed_of_isClosed`,
  `AlgebraicGeometry.isSchemeWitnessSuperset_inter_of_subset`,
  `AlgebraicGeometry.IsSchemeWitnessSuperset.closure_image_eq`: scheme-theoretic witness sets and
  supersets cut out by closed immersions, uniqueness, Zariski closedness, and monodromy subgroup
  generation.
- `AlgebraicGeometry.IsSchemeWitnessSuperset.subset_range_pullback`,
  `AlgebraicGeometry.IsSchemeWitnessSet.eq_range_pullback_of_eq_range`,
  `AlgebraicGeometry.IsSchemeWitnessSuperset.preimage`,
  `AlgebraicGeometry.IsSchemeWitnessSet.preimage`,
  `AlgebraicGeometry.IsSchemeWitnessSet.preimage_of_injOn`,
  `AlgebraicGeometry.Scheme.image_inter_preimage_pullback_singleton`,
  `AlgebraicGeometry.Scheme.image_preimage_pullback_singleton`: fiber-product range identities,
  stability of witness sets and supersets under base change, and pullback homotopy fiber
  transport.
- `AlgebraicGeometry.affineLinePointImmersion`, `AlgebraicGeometry.affineLineClosedPoint`,
  `AlgebraicGeometry.instIsClosedImmersionAffineLinePointImmersion`,
  `AlgebraicGeometry.range_affineLinePointImmersion`,
  `AlgebraicGeometry.affineLineClosedPoint_injective`,
  `AlgebraicGeometry.affineLineClosedPoint_inj`,
  `AlgebraicGeometry.nontrivial_spec_polynomial_of_field`,
  `AlgebraicGeometry.isSchemeWitnessSet_affineLine`,
  `AlgebraicGeometry.not_isSchemeWitnessSet_affineLine_ne`: closed-point evaluation slices and
  `[Nontrivial]` non-vacuity/non-tautology witnesses on $\mathrm{Spec}(K[X])$.
- `AlgebraicGeometry.IsWitnessSet`, `AlgebraicGeometry.IsWitnessSuperset`,
  `AlgebraicGeometry.IsWitnessSet.eq_mul_of_ncard_fiber_eq`,
  `AlgebraicGeometry.imageWitnessSection`, `AlgebraicGeometry.adaptedTopMatrix_mulVec`,
  `AlgebraicGeometry.ker_adaptedTopMatrix_eq_preimage`,
  `AlgebraicGeometry.imageWitnessSection_eq`,
  `AlgebraicGeometry.imageWitnessSection_eq_inter_preimage_zero`: coordinate witness sets,
  degree-fiber cardinality decomposition, and adapted linear-projection sections.
-/

@[expose] public section

namespace AlgebraicGeometry

section SchemeWitnessSets

open CategoryTheory Limits Polynomial

universe u

/-- Given scheme morphisms $i_V : V \longrightarrow A$ and $i_L : L \longrightarrow A$ into an
ambient scheme $A$, a subset $W \subseteq A$ is a scheme-theoretic witness set of degree $d$ for a
subset $X \subseteq A$ cut out by $(i_V, i_L)$ if $i_V$ and $i_L$ are closed immersions,
$X \subseteq \mathrm{range}(i_V)$, $W$ is finite, $W = X \cap \mathrm{range}(i_L)$, and
$W.\mathrm{ncard} = d$. -/
def IsSchemeWitnessSet {A V L : Scheme.{u}} (iV : V ⟶ A) (X : Set A) (iL : L ⟶ A)
    (W : Set A) (d : ℕ) : Prop :=
  IsClosedImmersion iV ∧ IsClosedImmersion iL ∧
    X ⊆ Set.range iV ∧ W.Finite ∧ W = X ∩ Set.range iL ∧ W.ncard = d

/-- Unfolding equivalence for `AlgebraicGeometry.IsSchemeWitnessSet`. -/
@[grind =]
lemma isSchemeWitnessSet_iff {A V L : Scheme.{u}} (iV : V ⟶ A) (X : Set A) (iL : L ⟶ A)
    (W : Set A) (d : ℕ) :
    IsSchemeWitnessSet iV X iL W d ↔
      IsClosedImmersion iV ∧ IsClosedImmersion iL ∧
        X ⊆ Set.range iV ∧ W.Finite ∧ W = X ∩ Set.range iL ∧ W.ncard = d :=
  Iff.rfl

/-- Given scheme morphisms $i_V : V \longrightarrow A$ and $i_L : L \longrightarrow A$ into an
ambient scheme $A$, a subset $W' \subseteq A$ is a scheme-theoretic witness superset for
$(i_V, X, i_L)$ if $i_V$ and $i_L$ are closed immersions, $W'$ is finite,
$X \cap \mathrm{range}(i_L) \subseteq W'$, and
$W' \subseteq \mathrm{range}(i_V) \cap \mathrm{range}(i_L)$. -/
def IsSchemeWitnessSuperset {A V L : Scheme.{u}} (iV : V ⟶ A) (X : Set A) (iL : L ⟶ A)
    (W' : Set A) : Prop :=
  IsClosedImmersion iV ∧ IsClosedImmersion iL ∧
    W'.Finite ∧ X ∩ Set.range iL ⊆ W' ∧ W' ⊆ Set.range iV ∩ Set.range iL

/-- Unfolding equivalence for `AlgebraicGeometry.IsSchemeWitnessSuperset`. -/
@[grind =]
lemma isSchemeWitnessSuperset_iff {A V L : Scheme.{u}} (iV : V ⟶ A) (X : Set A) (iL : L ⟶ A)
    (W' : Set A) :
    IsSchemeWitnessSuperset iV X iL W' ↔
      IsClosedImmersion iV ∧ IsClosedImmersion iL ∧
        W'.Finite ∧ X ∩ Set.range iL ⊆ W' ∧ W' ⊆ Set.range iV ∩ Set.range iL :=
  Iff.rfl

/-- Any two scheme-theoretic witness sets $W_1$ and $W_2$ for $(i_V, X, i_L)$ are equal. -/
theorem IsSchemeWitnessSet.eq_of_isSchemeWitnessSet {A V L : Scheme.{u}}
    {iV : V ⟶ A} {X : Set A} {iL : L ⟶ A} {W₁ W₂ : Set A} {d₁ d₂ : ℕ}
    (h₁ : IsSchemeWitnessSet iV X iL W₁ d₁) (h₂ : IsSchemeWitnessSet iV X iL W₂ d₂) :
    W₁ = W₂ :=
  h₁.2.2.2.2.1.trans h₂.2.2.2.2.1.symm

/-- Any two scheme-theoretic witness sets for $(i_V, X, i_L)$ have the same degree. -/
theorem IsSchemeWitnessSet.degree_unique {A V L : Scheme.{u}}
    {iV : V ⟶ A} {X : Set A} {iL : L ⟶ A} {W₁ W₂ : Set A} {d₁ d₂ : ℕ}
    (h₁ : IsSchemeWitnessSet iV X iL W₁ d₁) (h₂ : IsSchemeWitnessSet iV X iL W₂ d₂) :
    d₁ = d₂ := by
  rw [← h₁.2.2.2.2.2, ← h₂.2.2.2.2.2, h₁.eq_of_isSchemeWitnessSet h₂]

/-- Every scheme-theoretic witness set $W$ of degree $d$ for $(i_V, X, i_L)$ is a
scheme-theoretic witness superset for $(i_V, X, i_L)$. -/
theorem IsSchemeWitnessSet.isSchemeWitnessSuperset {A V L : Scheme.{u}}
    {iV : V ⟶ A} {X : Set A} {iL : L ⟶ A} {W : Set A} {d : ℕ}
    (hW : IsSchemeWitnessSet iV X iL W d) :
    IsSchemeWitnessSuperset iV X iL W :=
  ⟨hW.1, hW.2.1, hW.2.2.2.1, hW.2.2.2.2.1.symm.subset,
    hW.2.2.2.2.1.subset.trans (Set.inter_subset_inter_left _ hW.2.2.1)⟩

/-- Whenever $X \subseteq A$ is Zariski-closed in $A$, every scheme-theoretic witness set $W$ for
$(i_V, X, i_L)$ is Zariski-closed in $A$. -/
theorem IsSchemeWitnessSet.isClosed_of_isClosed {A V L : Scheme.{u}}
    {iV : V ⟶ A} {X : Set A} {iL : L ⟶ A} {W : Set A} {d : ℕ}
    (hW : IsSchemeWitnessSet iV X iL W d) (hX : IsClosed X) : IsClosed W := by
  have hiL : IsClosedImmersion iL := hW.2.1
  rw [hW.2.2.2.2.1]
  exact hX.inter iL.isClosedEmbedding.isClosed_range

/-- If $i_V : V \longrightarrow A$ and $i_L : L \longrightarrow A$ are closed immersions,
$X \subseteq X' \subseteq \mathrm{range}(i_V)$, and $X' \cap \mathrm{range}(i_L)$ is finite, then
$X' \cap \mathrm{range}(i_L)$ is a scheme-theoretic witness superset for $(i_V, X, i_L)$. -/
theorem isSchemeWitnessSuperset_inter_of_subset {A V L : Scheme.{u}}
    (iV : V ⟶ A) [hV : IsClosedImmersion iV] {X X' : Set A}
    (iL : L ⟶ A) [hL : IsClosedImmersion iL]
    (hXX' : X ⊆ X') (hX'V : X' ⊆ Set.range iV) (hfin : (X' ∩ Set.range iL).Finite) :
    IsSchemeWitnessSuperset iV X iL (X' ∩ Set.range iL) :=
  ⟨hV, hL, hfin, Set.inter_subset_inter_left _ hXX', Set.inter_subset_inter_left _ hX'V⟩

/-- For any group $G$, map $\sigma : A \to G$, subgroup $\mathcal{G} \le G$, and scheme-theoretic
witness superset $W'$ for $(i_V, X, i_L)$, if $\sigma(X \cap \mathrm{range}(i_L))$ generates
$\mathcal{G}$ and $\sigma(w) \in \mathcal{G}$ for all $w \in W'$, then $\sigma(W')$ generates
$\mathcal{G}$. -/
theorem IsSchemeWitnessSuperset.closure_image_eq {A V L : Scheme.{u}} {G : Type*} [Group G]
    {iV : V ⟶ A} {X : Set A} {iL : L ⟶ A} {W' : Set A} {σ : A → G} {𝒢 : Subgroup G}
    (hW' : IsSchemeWitnessSuperset iV X iL W')
    (hgen : Subgroup.closure (σ '' (X ∩ Set.range iL)) = 𝒢) (hmem : ∀ w ∈ W', σ w ∈ 𝒢) :
    Subgroup.closure (σ '' W') = 𝒢 :=
  PaperLib.AlgebraicGeometry.closure_image_eq_of_subset hW'.2.2.2.1 hgen hmem

/-- Every scheme-theoretic witness superset $W'$ for $(i_V, X, i_L)$ is contained in the
set-theoretic range of the fiber-product morphism
$i_V \circ \mathrm{pr}_1 : V \times_A L \longrightarrow A$. -/
theorem IsSchemeWitnessSuperset.subset_range_pullback {A V L : Scheme.{u}}
    {iV : V ⟶ A} {X : Set A} {iL : L ⟶ A} {W' : Set A}
    (hW' : IsSchemeWitnessSuperset iV X iL W') :
    W' ⊆ Set.range (pullback.fst iV iL ≫ iV) := by
  rw [Scheme.Pullback.range_fst_comp iV iL]
  exact hW'.2.2.2.2

/-- Whenever $X = \mathrm{range}(i_V)$, every scheme-theoretic witness set $W$ of degree $d$ for
$(i_V, X, i_L)$ equals the set-theoretic range of the fiber-product morphism
$i_V \circ \mathrm{pr}_1 : V \times_A L \longrightarrow A$. -/
theorem IsSchemeWitnessSet.eq_range_pullback_of_eq_range {A V L : Scheme.{u}}
    {iV : V ⟶ A} {X : Set A} {iL : L ⟶ A} {W : Set A} {d : ℕ}
    (hW : IsSchemeWitnessSet iV X iL W d) (hX : X = Set.range iV) :
    W = Set.range (pullback.fst iV iL ≫ iV) := by
  rw [hW.2.2.2.2.1, hX, Scheme.Pullback.range_fst_comp iV iL]

/-- Pulling back a scheme-theoretic witness superset $W'$ for $(i_V, X, i_L)$ along any scheme
morphism $f : B \longrightarrow A$ with finite preimage $f^{-1}(W')$ yields a scheme-theoretic
witness superset $f^{-1}(W')$ for
$(\mathrm{pr}_2 : V \times_A B \to B,\, f^{-1}(X),\, \mathrm{pr}_2 : L \times_A B \to B)$. -/
theorem IsSchemeWitnessSuperset.preimage {A B V L : Scheme.{u}}
    {iV : V ⟶ A} {X : Set A} {iL : L ⟶ A} {W' : Set A}
    (hW' : IsSchemeWitnessSuperset iV X iL W') (f : B ⟶ A) (hfin : (f ⁻¹' W').Finite) :
    IsSchemeWitnessSuperset (pullback.snd iV f) (f ⁻¹' X) (pullback.snd iL f) (f ⁻¹' W') := by
  have hiV : IsClosedImmersion iV := hW'.1
  have hiL : IsClosedImmersion iL := hW'.2.1
  refine ⟨inferInstance, inferInstance, hfin, ?_, ?_⟩
  · rw [Scheme.Pullback.range_snd iL f, ← Set.preimage_inter]
    exact Set.preimage_mono hW'.2.2.2.1
  · rw [Scheme.Pullback.range_snd iV f, Scheme.Pullback.range_snd iL f, ← Set.preimage_inter]
    exact Set.preimage_mono hW'.2.2.2.2

/-- Pulling back a scheme-theoretic witness set $W$ of degree $d$ for $(i_V, X, i_L)$ along any
scheme morphism $f : B \longrightarrow A$ with finite preimage $f^{-1}(W)$ yields a
scheme-theoretic witness set $f^{-1}(W)$ of degree $(f^{-1}(W)).\mathrm{ncard}$ for
$(\mathrm{pr}_2 : V \times_A B \to B,\, f^{-1}(X),\, \mathrm{pr}_2 : L \times_A B \to B)$. -/
theorem IsSchemeWitnessSet.preimage {A B V L : Scheme.{u}}
    {iV : V ⟶ A} {X : Set A} {iL : L ⟶ A} {W : Set A} {d : ℕ}
    (hW : IsSchemeWitnessSet iV X iL W d) (f : B ⟶ A) (hfin : (f ⁻¹' W).Finite) :
    IsSchemeWitnessSet (pullback.snd iV f) (f ⁻¹' X) (pullback.snd iL f)
      (f ⁻¹' W) (f ⁻¹' W).ncard := by
  have hiV : IsClosedImmersion iV := hW.1
  have hiL : IsClosedImmersion iL := hW.2.1
  refine ⟨inferInstance, inferInstance, ?_, hfin, ?_, rfl⟩
  · rw [Scheme.Pullback.range_snd iV f]
    exact Set.preimage_mono hW.2.2.1
  · rw [Scheme.Pullback.range_snd iL f, ← Set.preimage_inter, ← hW.2.2.2.2.1]

/-- If $W$ is a scheme-theoretic witness set of degree $d$ for $(i_V, X, i_L)$ and a scheme
morphism $f : B \longrightarrow A$ is injective on $f^{-1}(W)$ with $W \subseteq \mathrm{range}(f)$,
then $f^{-1}(W)$ is finite and is a scheme-theoretic witness set of degree $d$ for
$(\mathrm{pr}_2 : V \times_A B \to B,\, f^{-1}(X),\, \mathrm{pr}_2 : L \times_A B \to B)$. -/
theorem IsSchemeWitnessSet.preimage_of_injOn {A B V L : Scheme.{u}}
    {iV : V ⟶ A} {X : Set A} {iL : L ⟶ A} {W : Set A} {d : ℕ}
    (hW : IsSchemeWitnessSet iV X iL W d) (f : B ⟶ A)
    (hinj : Set.InjOn f (f ⁻¹' W)) (hrange : W ⊆ Set.range f) :
    IsSchemeWitnessSet (pullback.snd iV f) (f ⁻¹' X) (pullback.snd iL f) (f ⁻¹' W) d := by
  have himg : f '' (f ⁻¹' W) = W := Set.image_preimage_eq_iff.mpr hrange
  have hfin : (f ⁻¹' W).Finite := hW.2.2.2.1.preimage hinj
  have hcard : (f ⁻¹' W).ncard = d := by
    rw [← hinj.ncard_image, himg, hW.2.2.2.2.2]
  exact hcard ▸ hW.preimage f hfin

/-- For any scheme family $p : A \longrightarrow U$, base morphism $g : T \longrightarrow U$, and
point $t \in T$, the image in $A$ of the fiber of $A \times_U T$ above $t$ equals
$p^{-1}(\{g(t)\})$. -/
theorem Scheme.image_preimage_pullback_singleton {A T U : Scheme.{u}}
    (p : A ⟶ U) (g : T ⟶ U) (t : T) :
    (pullback.fst p g).base '' ((pullback.snd p g).base ⁻¹' {t}) = p.base ⁻¹' {g.base t} := by
  rw [Scheme.image_preimage_eq_of_isPullback (IsPullback.of_hasPullback p g).flip,
    Set.image_singleton]

/-- Pullback homotopy fiber transport: for any scheme family $p : A \longrightarrow U$, base
morphism $g : T \longrightarrow U$, subset $W \subseteq A$, and point $t \in T$, projecting the
slice $\mathrm{pr}_1^{-1}(W) \cap \mathrm{pr}_2^{-1}(\{t\}) \subseteq A \times_U T$ to $A$ yields
$W \cap p^{-1}(\{g(t)\})$. -/
theorem Scheme.image_inter_preimage_pullback_singleton {A T U : Scheme.{u}}
    (p : A ⟶ U) (g : T ⟶ U) (W : Set A) (t : T) :
    (pullback.fst p g).base ''
        ((pullback.fst p g).base ⁻¹' W ∩ (pullback.snd p g).base ⁻¹' {t}) =
      W ∩ p.base ⁻¹' {g.base t} := by
  rw [Set.image_preimage_inter, Scheme.image_preimage_pullback_singleton]

/-- Affine-line point immersion $\mathrm{Spec}(K) \longrightarrow \mathrm{Spec}(K[X])$ induced by
evaluation $f \mapsto f(a)$ at $a \in K$ over a field $K$. -/
noncomputable def affineLinePointImmersion (K : Type u) [Field K] (a : K) :
    Spec (.of K) ⟶ Spec (.of K[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))

/-- Explicit formula for `AlgebraicGeometry.affineLinePointImmersion` as the affine spectrum map of
polynomial evaluation at $a \in K$. -/
lemma affineLinePointImmersion_def (K : Type u) [Field K] (a : K) :
    affineLinePointImmersion K a = Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a)) :=
  rfl

/-- Evaluation at $a \in K$ is surjective on $K[X]$, so `AlgebraicGeometry.affineLinePointImmersion`
is a closed immersion. -/
instance instIsClosedImmersionAffineLinePointImmersion (K : Type u) [Field K] (a : K) :
    IsClosedImmersion (affineLinePointImmersion K a) :=
  IsClosedImmersion.spec_of_surjective _ fun c ↦ ⟨Polynomial.C c, Polynomial.eval_C⟩

/-- The closed prime-ideal point $\langle X - a \rangle \in \mathrm{Spec}(K[X])$ corresponding to
$a \in K$ over a field $K$. -/
noncomputable def affineLineClosedPoint (K : Type u) [Field K] (a : K) : Spec (.of K[X]) :=
  (⟨Ideal.span {Polynomial.X - Polynomial.C a},
    (Ideal.span_singleton_prime (Polynomial.X_sub_C_ne_zero a)).mpr
      (Polynomial.irreducible_X_sub_C a).prime⟩ : PrimeSpectrum K[X])

/-- Explicit formula for `AlgebraicGeometry.affineLineClosedPoint` as the prime ideal generated by
$X - a \in K[X]$. -/
lemma affineLineClosedPoint_def (K : Type u) [Field K] (a : K) :
    affineLineClosedPoint K a =
      (⟨Ideal.span {Polynomial.X - Polynomial.C a},
        (Ideal.span_singleton_prime (Polynomial.X_sub_C_ne_zero a)).mpr
          (Polynomial.irreducible_X_sub_C a).prime⟩ : PrimeSpectrum K[X]) :=
  rfl

/-- The set-theoretic range of `AlgebraicGeometry.affineLinePointImmersion` at $a \in K$ is the
singleton $\{\langle X - a \rangle\} \subseteq \mathrm{Spec}(K[X])$. -/
@[simp, grind =]
theorem range_affineLinePointImmersion (K : Type u) [Field K] (a : K) :
    Set.range (affineLinePointImmersion K a) = {affineLineClosedPoint K a} := by
  have hsurj : Function.Surjective (Polynomial.evalRingHom a) :=
    fun c ↦ ⟨Polynomial.C c, Polynomial.eval_C⟩
  have hrange : Set.range (affineLinePointImmersion K a) =
      PrimeSpectrum.zeroLocus (RingHom.ker (Polynomial.evalRingHom a)) :=
    range_comap_of_surjective _ _ hsurj
  rw [hrange, affineLineClosedPoint_def]
  ext p
  simp only [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
  have hker :
      RingHom.ker (Polynomial.evalRingHom a) = Ideal.span {Polynomial.X - Polynomial.C a} := by
    ext f
    rw [RingHom.mem_ker, Polynomial.coe_evalRingHom, Ideal.mem_span_singleton,
      Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
  rw [hker]
  have hmax : (Ideal.span ({Polynomial.X - Polynomial.C a} : Set K[X])).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Polynomial.irreducible_X_sub_C a)
  refine ⟨fun hle ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  exact PrimeSpectrum.ext (hmax.eq_of_le (p : PrimeSpectrum K[X]).isPrime.ne_top hle).symm

/-- Distinct field elements $a, b \in K$ define distinct closed points on $\mathrm{Spec}(K[X])$. -/
theorem affineLineClosedPoint_injective (K : Type u) [Field K] :
    Function.Injective (affineLineClosedPoint K) := by
  intro a b hab
  have hideal : Ideal.span ({Polynomial.X - Polynomial.C a} : Set K[X]) =
      Ideal.span {Polynomial.X - Polynomial.C b} :=
    congrArg (fun p : Spec (.of K[X]) ↦ (p : PrimeSpectrum K[X]).asIdeal) hab
  have hmem : Polynomial.X - Polynomial.C a ∈
      Ideal.span ({Polynomial.X - Polynomial.C b} : Set K[X]) :=
    hideal ▸ Ideal.subset_span rfl
  rcases Ideal.mem_span_singleton.mp hmem with ⟨q, hq⟩
  have hev := congrArg (Polynomial.eval b) hq
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul,
    sub_self, zero_mul, sub_eq_zero] at hev
  exact hev.symm

/-- Two closed points $\langle X - a \rangle$ and $\langle X - b \rangle$ on $\mathrm{Spec}(K[X])$
coincide if and only if $a = b$ in $K$. -/
@[simp, grind =]
theorem affineLineClosedPoint_inj {K : Type u} [Field K] {a b : K} :
    affineLineClosedPoint K a = affineLineClosedPoint K b ↔ a = b :=
  (affineLineClosedPoint_injective K).eq_iff

/-- For any field $K$, the affine line $\mathrm{Spec}(K[X])$ is nontrivial, witnessed by the
distinct closed points $\langle X - 0 \rangle \neq \langle X - 1 \rangle$. -/
theorem nontrivial_spec_polynomial_of_field (K : Type u) [Field K] :
    Nontrivial (Spec (.of K[X])) :=
  ⟨⟨affineLineClosedPoint K 0, affineLineClosedPoint K 1,
    affineLineClosedPoint_inj.not.mpr zero_ne_one⟩⟩

/-- Slicing $\mathrm{Spec}(K[X])$ by `AlgebraicGeometry.affineLinePointImmersion` at $a \in K$
yields a degree-$1$ scheme-theoretic witness set $\{\langle X - a \rangle\}$. -/
theorem isSchemeWitnessSet_affineLine (K : Type u) [Field K] (a : K) :
    IsSchemeWitnessSet (𝟙 (Spec (.of K[X]))) Set.univ (affineLinePointImmersion K a)
      {affineLineClosedPoint K a} 1 := by
  refine ⟨inferInstance, inferInstance, by simp, Set.finite_singleton _, ?_, Set.ncard_singleton _⟩
  rw [range_affineLinePointImmersion, Set.univ_inter]

/-- When $a \neq b$ in a field $K$, $\{\langle X - b \rangle\}$ is not a scheme-theoretic witness
set of degree $1$ for slicing $\mathrm{Spec}(K[X])$ at $a$. -/
theorem not_isSchemeWitnessSet_affineLine_ne (K : Type u) [Field K] {a b : K} (hab : a ≠ b) :
    ¬ IsSchemeWitnessSet (𝟙 (Spec (.of K[X]))) Set.univ (affineLinePointImmersion K a)
      {affineLineClosedPoint K b} 1 := by
  intro h
  have heq := h.2.2.2.2.1
  rw [range_affineLinePointImmersion, Set.univ_inter, Set.singleton_eq_singleton_iff] at heq
  exact hab (affineLineClosedPoint_injective K heq.symm)

/-- Slicing $\mathrm{Spec}(K[X])$ at $a \in K$ makes $\{\langle X - a \rangle\}$ a
scheme-theoretic witness superset. -/
theorem isSchemeWitnessSuperset_affineLine (K : Type u) [Field K] (a : K) :
    IsSchemeWitnessSuperset (𝟙 (Spec (.of K[X]))) Set.univ (affineLinePointImmersion K a)
      {affineLineClosedPoint K a} :=
  (isSchemeWitnessSet_affineLine K a).isSchemeWitnessSuperset

/-- When $a \neq b$ in a field $K$, $\{\langle X - b \rangle\}$ is not a scheme-theoretic witness
superset for slicing $\mathrm{Spec}(K[X])$ at $a$. -/
theorem not_isSchemeWitnessSuperset_affineLine_ne (K : Type u) [Field K] {a b : K} (hab : a ≠ b) :
    ¬ IsSchemeWitnessSuperset (𝟙 (Spec (.of K[X]))) Set.univ (affineLinePointImmersion K a)
      {affineLineClosedPoint K b} := by
  intro h
  have hsub := h.2.2.2.1
  rw [range_affineLinePointImmersion, Set.univ_inter, Set.singleton_subset_singleton] at hsub
  exact hab (affineLineClosedPoint_injective K hsub)

end SchemeWitnessSets

section CoordinateWitnessSets

/-- Given maps $F : A \to Y$ and $L : A \to Z$ into types with zero elements, a subset
$W \subseteq A$ is a coordinate witness set of degree $d$ for $X \subseteq A$ cut out by $(F, L)$
if $X \subseteq F^{-1}(\{0\})$, $W$ is finite, $W = X \cap L^{-1}(\{0\})$, and
$W.\mathrm{ncard} = d$. -/
def IsWitnessSet {A Y Z : Type*} [Zero Y] [Zero Z] (F : A → Y) (X : Set A) (L : A → Z)
    (W : Set A) (d : ℕ) : Prop :=
  X ⊆ F ⁻¹' {0} ∧ W.Finite ∧ W = X ∩ L ⁻¹' {0} ∧ W.ncard = d

/-- Unfolding equivalence for `AlgebraicGeometry.IsWitnessSet`. -/
@[grind =]
lemma isWitnessSet_iff {A Y Z : Type*} [Zero Y] [Zero Z] (F : A → Y) (X : Set A)
    (L : A → Z) (W : Set A) (d : ℕ) :
    IsWitnessSet F X L W d ↔ X ⊆ F ⁻¹' {0} ∧ W.Finite ∧ W = X ∩ L ⁻¹' {0} ∧ W.ncard = d :=
  Iff.rfl

/-- Given maps $F : A \to Y$ and $L : A \to Z$ into types with zero elements, a subset
$W' \subseteq A$ is a coordinate witness superset for $(F, X, L)$ if $W'$ is finite,
$X \cap L^{-1}(\{0\}) \subseteq W'$, and $W' \subseteq F^{-1}(\{0\}) \cap L^{-1}(\{0\})$. -/
def IsWitnessSuperset {A Y Z : Type*} [Zero Y] [Zero Z] (F : A → Y) (X : Set A) (L : A → Z)
    (W' : Set A) : Prop :=
  W'.Finite ∧ X ∩ L ⁻¹' {0} ⊆ W' ∧ W' ⊆ F ⁻¹' {0} ∩ L ⁻¹' {0}

/-- Unfolding equivalence for `AlgebraicGeometry.IsWitnessSuperset`. -/
@[grind =]
lemma isWitnessSuperset_iff {A Y Z : Type*} [Zero Y] [Zero Z] (F : A → Y)
    (X : Set A) (L : A → Z) (W' : Set A) :
    IsWitnessSuperset F X L W' ↔ W'.Finite ∧ X ∩ L ⁻¹' {0} ⊆ W' ∧ W' ⊆ F ⁻¹' {0} ∩ L ⁻¹' {0} :=
  Iff.rfl

/-- Any two coordinate witness sets $W_1$ and $W_2$ for $(F, X, L)$ are equal. -/
theorem IsWitnessSet.eq_of_isWitnessSet {A Y Z : Type*} [Zero Y] [Zero Z]
    {F : A → Y} {X : Set A} {L : A → Z} {W₁ W₂ : Set A} {d₁ d₂ : ℕ}
    (h₁ : IsWitnessSet F X L W₁ d₁) (h₂ : IsWitnessSet F X L W₂ d₂) : W₁ = W₂ :=
  h₁.2.2.1.trans h₂.2.2.1.symm

/-- Any two coordinate witness sets for $(F, X, L)$ have the same degree. -/
theorem IsWitnessSet.degree_unique {A Y Z : Type*} [Zero Y] [Zero Z]
    {F : A → Y} {X : Set A} {L : A → Z} {W₁ W₂ : Set A} {d₁ d₂ : ℕ}
    (h₁ : IsWitnessSet F X L W₁ d₁) (h₂ : IsWitnessSet F X L W₂ d₂) : d₁ = d₂ := by
  rw [← h₁.2.2.2, ← h₂.2.2.2, h₁.eq_of_isWitnessSet h₂]

/-- Every coordinate witness set $W$ of degree $d$ for $(F, X, L)$ is a coordinate witness
superset for $(F, X, L)$. -/
theorem IsWitnessSet.isWitnessSuperset {A Y Z : Type*} [Zero Y] [Zero Z] {F : A → Y} {X : Set A}
    {L : A → Z} {W : Set A} {d : ℕ} (hW : IsWitnessSet F X L W d) : IsWitnessSuperset F X L W :=
  ⟨hW.2.1, hW.2.2.1.symm.subset, hW.2.2.1.subset.trans (Set.inter_subset_inter_left _ hW.1)⟩

/-- If $X \subseteq X' \subseteq F^{-1}(\{0\})$ and $X' \cap L^{-1}(\{0\})$ is finite, then
$X' \cap L^{-1}(\{0\})$ is a coordinate witness superset for $(F, X, L)$. -/
theorem isWitnessSuperset_inter_of_subset {A Y Z : Type*} [Zero Y] [Zero Z] {F : A → Y}
    {X X' : Set A} {L : A → Z} (hXX' : X ⊆ X') (hX'F : X' ⊆ F ⁻¹' {0})
    (hfin : (X' ∩ L ⁻¹' {0}).Finite) : IsWitnessSuperset F X L (X' ∩ L ⁻¹' {0}) :=
  ⟨hfin, Set.inter_subset_inter_left _ hXX', Set.inter_subset_inter_left _ hX'F⟩

/-- For any group $G$, map $\sigma : A \to G$, subgroup $\mathcal{G} \le G$, and coordinate
witness superset $W'$ for $(F, X, L)$, if $\sigma(X \cap L^{-1}(\{0\}))$ generates $\mathcal{G}$
and $\sigma(w) \in \mathcal{G}$ for all $w \in W'$, then $\sigma(W')$ generates $\mathcal{G}$. -/
theorem IsWitnessSuperset.closure_image_eq {A Y Z G : Type*} [Zero Y] [Zero Z] [Group G]
    {F : A → Y} {X : Set A} {L : A → Z} {W' : Set A} {σ : A → G} {𝒢 : Subgroup G}
    (hW' : IsWitnessSuperset F X L W') (hgen : Subgroup.closure (σ '' (X ∩ L ⁻¹' {0})) = 𝒢)
    (hmem : ∀ w ∈ W', σ w ∈ 𝒢) : Subgroup.closure (σ '' W') = 𝒢 :=
  PaperLib.AlgebraicGeometry.closure_image_eq_of_subset hW'.2.1 hgen hmem

/-- Degree-fiber decomposition: if $W$ is a coordinate witness set of degree $d$ for $(F, X, L)$
and $\pi : A \to B$ satisfies $(\pi(W)).\mathrm{ncard} = \delta$ and
$\{x \in W \mid \pi(x) = u\}.\mathrm{ncard} = d_{\mathrm{fib}}$ for every $u \in \pi(W)$, then
$d = \delta \cdot d_{\mathrm{fib}}$. -/
theorem IsWitnessSet.eq_mul_of_ncard_fiber_eq {A B Y Z : Type*} [Zero Y] [Zero Z]
    {F : A → Y} {X : Set A} {L : A → Z} {W : Set A} {d δ dFib : ℕ}
    (hW : IsWitnessSet F X L W d) {π : A → B} (hδ : (π '' W).ncard = δ)
    (hfib : ∀ u ∈ π '' W, {x ∈ W | π x = u}.ncard = dFib) :
    d = δ * dFib := by
  rw [← hW.2.2.2, ← hδ]
  exact PaperLib.Set.ncard_eq_mul_of_ncard_fiber_eq hW.2.1 (hW.2.1.image π)
    (Set.mapsTo_image π W) hfib

/-- Non-vacuity witness: $\{1\} \subseteq \mathbb{Q}$ is a degree-$1$ coordinate witness set for
$x \mapsto x - 1$. -/
theorem isWitnessSet_singleton_one :
    IsWitnessSet (fun x : ℚ ↦ x - 1) ({1} : Set ℚ) (fun x : ℚ ↦ x - 1) ({1} : Set ℚ) 1 :=
  ⟨by simp, Set.finite_singleton 1, by simp, Set.ncard_singleton 1⟩

/-- Non-tautology witness: $\{0\} \subseteq \mathbb{Q}$ is not a coordinate witness set for
$x \mapsto x - 1$. -/
theorem not_isWitnessSet_singleton_zero :
    ¬ IsWitnessSet (fun x : ℚ ↦ x - 1) ({0} : Set ℚ) (fun x : ℚ ↦ x - 1) ({0} : Set ℚ) 1 := by
  intro h
  have h0 : (0 : ℚ) - 1 = 0 := h.1 (Set.mem_singleton 0)
  rw [zero_sub, neg_eq_zero] at h0
  exact one_ne_zero h0

/-- Non-vacuity witness: $\{1\} \subseteq \mathbb{Q}$ is a coordinate witness superset for
$x \mapsto x - 1$. -/
theorem isWitnessSuperset_singleton_one :
    IsWitnessSuperset (fun x : ℚ ↦ x - 1) ({1} : Set ℚ) (fun x : ℚ ↦ x - 1) ({1} : Set ℚ) :=
  isWitnessSet_singleton_one.isWitnessSuperset

/-- Non-tautology witness: $\{0\} \subseteq \mathbb{Q}$ is not a coordinate witness superset for
$X = \{1\}$ under $x \mapsto x - 1$. -/
theorem not_isWitnessSuperset_singleton_zero :
    ¬ IsWitnessSuperset (fun x : ℚ ↦ x - 1) ({1} : Set ℚ) (fun x : ℚ ↦ x - 1) ({0} : Set ℚ) := by
  intro h
  have h1 := h.2.1 ⟨Set.mem_singleton 1, sub_self 1⟩
  exact one_ne_zero (Set.mem_singleton_iff.mp h1)

end CoordinateWitnessSets

section AdaptedImageWitnessSections

/-- Over a semiring $R$ with finite index types $p$ and $n$, the adapted top matrix product
$M A$ satisfies $(M A) x = M(A x)$ for every vector $x \in R^n$. -/
theorem adaptedTopMatrix_mulVec {p q n R : Type*} [Fintype p] [Fintype n] [Semiring R]
    (M : Matrix q p R) (A : Matrix p n R) (x : n → R) :
    (M * A).mulVec x = M.mulVec (A.mulVec x) :=
  (Matrix.mulVec_mulVec x M A).symm

/-- Over a semiring $R$ with finite index types $p$ and $n$, the right nullspace of $M A$ equals
the preimage under $x \mapsto A x$ of the right nullspace of $M$. -/
theorem ker_adaptedTopMatrix_eq_preimage {p q n R : Type*} [Fintype p] [Fintype n] [Semiring R]
    (M : Matrix q p R) (A : Matrix p n R) :
    {x : n → R | (M * A).mulVec x = 0} =
      (fun x ↦ A.mulVec x) ⁻¹' {u : p → R | M.mulVec u = 0} := by
  ext x
  change (M * A).mulVec x = 0 ↔ M.mulVec (A.mulVec x) = 0
  rw [adaptedTopMatrix_mulVec]

/-- Adapted image witness section $\{x \in V \mid (M A) x = v_1 \wedge B_2 x = v_2\}$ over a
semiring $R$ with finite index types $p$ and $n$ and arbitrary index types $q$ and $s$. -/
def imageWitnessSection {p q s n R : Type*} [Fintype p] [Fintype n] [Semiring R]
    (V : Set (n → R)) (M : Matrix q p R) (A : Matrix p n R) (B₂ : Matrix s n R)
    (v₁ : q → R) (v₂ : s → R) : Set (n → R) :=
  {x : n → R | x ∈ V ∧ (M * A).mulVec x = v₁ ∧ B₂.mulVec x = v₂}

/-- Explicit set-comprehension formula for `AlgebraicGeometry.imageWitnessSection`. -/
lemma imageWitnessSection_def {p q s n R : Type*} [Fintype p] [Fintype n] [Semiring R]
    (V : Set (n → R)) (M : Matrix q p R) (A : Matrix p n R) (B₂ : Matrix s n R)
    (v₁ : q → R) (v₂ : s → R) :
    imageWitnessSection V M A B₂ v₁ v₂ =
      {x : n → R | x ∈ V ∧ (M * A).mulVec x = v₁ ∧ B₂.mulVec x = v₂} :=
  rfl

/-- Membership characterization for `AlgebraicGeometry.imageWitnessSection`. -/
@[simp, grind =]
lemma mem_imageWitnessSection_iff {p q s n R : Type*} [Fintype p] [Fintype n] [Semiring R]
    (V : Set (n → R)) (M : Matrix q p R) (A : Matrix p n R) (B₂ : Matrix s n R)
    (v₁ : q → R) (v₂ : s → R) (x : n → R) :
    x ∈ imageWitnessSection V M A B₂ v₁ v₂ ↔
      x ∈ V ∧ (M * A).mulVec x = v₁ ∧ B₂.mulVec x = v₂ :=
  Iff.rfl

/-- Membership in `AlgebraicGeometry.imageWitnessSection` depends on the top slice only through
the linear projection $x \mapsto A x$. -/
theorem mem_imageWitnessSection_iff_mulVec {p q s n R : Type*} [Fintype p] [Fintype n]
    [Semiring R] (V : Set (n → R)) (M : Matrix q p R) (A : Matrix p n R) (B₂ : Matrix s n R)
    (v₁ : q → R) (v₂ : s → R) (x : n → R) :
    x ∈ imageWitnessSection V M A B₂ v₁ v₂ ↔
      x ∈ V ∧ M.mulVec (A.mulVec x) = v₁ ∧ B₂.mulVec x = v₂ := by
  rw [mem_imageWitnessSection_iff, adaptedTopMatrix_mulVec]

/-- Explicit characterization of `AlgebraicGeometry.imageWitnessSection` via $M(A x) = v_1$. -/
theorem imageWitnessSection_eq {p q s n R : Type*} [Fintype p] [Fintype n] [Semiring R]
    (V : Set (n → R)) (M : Matrix q p R) (A : Matrix p n R) (B₂ : Matrix s n R)
    (v₁ : q → R) (v₂ : s → R) :
    imageWitnessSection V M A B₂ v₁ v₂ =
      {x : n → R | x ∈ V ∧ M.mulVec (A.mulVec x) = v₁ ∧ B₂.mulVec x = v₂} := by
  ext x
  exact mem_imageWitnessSection_iff_mulVec V M A B₂ v₁ v₂ x

/-- Over a ring $R$, the adapted image witness section equals the coordinate slice
$V \cap \mathcal{L}^{-1}(\{0\})$ for $\mathcal{L}(x) = ((M A) x - v_1,\, B_2 x - v_2)$. -/
theorem imageWitnessSection_eq_inter_preimage_zero {p q s n R : Type*} [Fintype p] [Fintype n]
    [Ring R] (V : Set (n → R)) (M : Matrix q p R) (A : Matrix p n R) (B₂ : Matrix s n R)
    (v₁ : q → R) (v₂ : s → R) :
    imageWitnessSection V M A B₂ v₁ v₂ =
      V ∩ (fun x ↦ ((M * A).mulVec x - v₁, B₂.mulVec x - v₂)) ⁻¹' {0} := by
  ext x
  rw [mem_imageWitnessSection_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
    Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, sub_eq_zero, sub_eq_zero]

/-- Non-vacuity witness on $\mathrm{Fin}\,2 \to \mathbb{Q}$: the all-ones vector belongs to the
identity adapted image witness section with target vectors $(1, 1)$. -/
theorem mem_imageWitnessSection_one_fin_two :
    (1 : Fin 2 → ℚ) ∈
      imageWitnessSection (Set.univ : Set (Fin 2 → ℚ))
        (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 1 := by
  rw [mem_imageWitnessSection_iff, Matrix.one_mul, Matrix.one_mulVec]
  exact ⟨trivial, rfl, rfl⟩

/-- Non-tautology witness on $\mathrm{Fin}\,2 \to \mathbb{Q}$: the zero vector does not belong to
the identity adapted image witness section with target vectors $(1, 1)$. -/
theorem not_mem_imageWitnessSection_zero_fin_two :
    (0 : Fin 2 → ℚ) ∉
      imageWitnessSection (Set.univ : Set (Fin 2 → ℚ))
        (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 1 := by
  rw [mem_imageWitnessSection_iff, Matrix.one_mul, Matrix.one_mulVec]
  intro h
  exact zero_ne_one (congrFun h.2.1 0)

end AdaptedImageWitnessSections

end AlgebraicGeometry
