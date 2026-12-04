/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Flow.ConleyIndex

/-!
# Conley Index Filtrations, Transport Maps, and Transition Groups

This module builds on `PaperLib.Dynamics.Flow.ConleyIndex` to develop classical Conley index
filtrations for continuous $\mathbb{R}$-flows, unconditionally under standard Lean axioms:

1. **Conley index filtrations (`Flow.IndexFiltration`)**: finite monotone chains
   $(N_0, L_0) \subseteq \dots \subseteq (N_m, L_m)$ of index pairs for isolated invariant sets
   $S_0, \dots, S_m$ satisfying the exit-set compatibility condition $L_i = L_j \cap N_i$ for
   $i \le j$, together with the adjacent-step constructor `Flow.IndexFiltration.ofStep`, the
   trapping-filtration constructor `Flow.IndexFiltration.ofEmptyExit`, and monotonicity of exit
   sets, index differences, closures, and invariant sets.
2. **Inclusion morphisms and homological Conley transport maps
   (`Flow.IndexFiltration.inclusionHom`, `Flow.IndexFiltration.transportMap`,
   `Flow.IndexFiltration.transportFunctor`)**: morphisms of topological pairs
   $(N_i, L_i) \to (N_j, L_j)$, induced maps on homological Conley indices
   $CH_q(P_i; R) \to CH_q(P_j; R)$, functoriality, and the resulting persistence functor
   $\mathrm{Fin}\,(m + 1) \to \mathcal{C}$.
3. **Death, inherit, and birth modules (`Flow.IndexFiltration.deathSubmodule`,
   `Flow.IndexFiltration.inheritSubmodule`, `Flow.IndexFiltration.birthQuotient`)**: for any
   commutative ring $R$, the kernel (death submodule), image (inherit submodule), and cokernel
   quotient (birth quotient) of the transport map on $R$-module Conley homology.
4. **Transition chain complexes and transition homology groups
   (`Flow.IndexFiltration.chainInclusionMap`, `Flow.IndexFiltration.transitionChainComplex`,
   `Flow.IndexFiltration.transitionGroup`, `Flow.IndexFiltration.transitionShortComplex`)**:
   the relative chain inclusion map, its cokernel chain complex in an abelian category with
   coproducts, its homology groups, and the associated short complex.
5. **Concrete witnesses on $\mathbb{R}$**: the empty index pair `Flow.emptyIndexPair`, a
   two-level trapping index filtration `Flow.contractingTwoLevelFiltration` for the linear
   contracting flow $t, x \mapsto e^{-t} x$, and a negative witness demonstrating that
   monotonicity of $N_i$ and $L_i$ alone does not imply exit-set compatibility $L_i = L_j \cap N_i$.

## Main definitions

* `Flow.IndexFiltration`, `Flow.IndexFiltration.ofStep`, `Flow.IndexFiltration.ofEmptyExit`.
* `Flow.IndexFiltration.inclusionHom`, `Flow.IndexFiltration.transportMap`,
  `Flow.IndexFiltration.transportFunctor`.
* `Flow.IndexFiltration.deathSubmodule`, `Flow.IndexFiltration.inheritSubmodule`,
  `Flow.IndexFiltration.birthQuotient`.
* `Flow.IndexFiltration.chainInclusionMap`, `Flow.IndexFiltration.transitionChainComplex`,
  `Flow.IndexFiltration.transitionGroup`, `Flow.IndexFiltration.transitionShortComplex`.
* `Flow.emptyIndexPair`, `Flow.contractingTwoLevelFiltration`.

## Main results

* `Flow.IndexFiltration.mono_L`, `Flow.IndexFiltration.diff_subset_of_le`,
  `Flow.IndexFiltration.closure_diff_subset_of_le`, `Flow.IndexFiltration.S_subset_of_le`.
* `Flow.IndexFiltration.inclusionHom_refl`, `Flow.IndexFiltration.inclusionHom_comp`,
  `Flow.IndexFiltration.transportMap_refl`, `Flow.IndexFiltration.transportMap_comp`.
* `Flow.IndexFiltration.deathSubmodule_refl`, `Flow.IndexFiltration.inheritSubmodule_refl`,
  `Flow.IndexFiltration.deathSubmodule_mono`, `Flow.IndexFiltration.inheritSubmodule_anti`.
* `Flow.contractingTwoLevelFiltration_S_subset`, `Flow.not_exit_compat_of_monotone_pairs`.

## References

* [H. Cartan and S. Eilenberg, *Homological algebra*][cartan-eilenberg-1956] (1956), Princeton
  University Press, Princeton, NJ, Chapters IV--V, MR77480.
* [J. H. Hubbard and B. H. West, *Differential Equations: A Dynamical Systems
  Approach*][HubbardWest-ode] (1991), Texts in Applied Mathematics 5, Chapter 8,
  doi:10.1007/978-1-4612-4192-8, ISBN 978-1-4612-8693-6.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press,
  Chapter 2, Section 2.1, ISBN 0-521-79540-0, Zbl 1044.55001.
* C. C. Conley, *Isolated Invariant Sets and the Morse Index*, CBMS Regional Conf. Ser. Math.
  **38**, American Mathematical Society, Providence, RI, 1978.
* D. Salamon, *Connected simple systems and the Conley index of isolated invariant sets*, Trans.
  Amer. Math. Soc. (1985).
* R. D. Franzosa, *Index filtrations and the homology index braid for partially ordered Morse
  decompositions*, Trans. Amer. Math. Soc. (1986).
* K. Mischaikow and M. Mrozek, *Conley index*, in *Handbook of Dynamical Systems*, Vol. 2,
  North-Holland, Amsterdam, 2002.

## Tags

conley index, index filtration, transport map, transition homology, dynamical systems
-/

public section

open CategoryTheory Limits Set Topology

universe u v w

namespace Flow

/-! ### Index filtrations and constructors -/

/-- A Conley index filtration of length $m + 1$ for a continuous $\mathbb{R}$-flow $\varphi$:
a monotone chain of index pairs $(N_i, L_i)$ for $S_i$ ($i \in \mathrm{Fin}\,(m + 1)$) whose exit
sets satisfy the compatibility identity $L_i = L_j \cap N_i$ whenever $i \le j$. -/
structure IndexFiltration {X : Type u} [TopologicalSpace X] (φ : Flow ℝ X) (m : ℕ) where
  /-- The filtered family of isolated invariant sets. -/
  S : Fin (m + 1) → Set X
  /-- The Conley index pair at each filtration level. -/
  pair : (i : Fin (m + 1)) → φ.IndexPair (S i)
  /-- Monotonicity of the ambient neighborhoods: $N_i \subseteq N_j$ whenever $i \le j$. -/
  mono_N : ∀ {i j : Fin (m + 1)}, i ≤ j → (pair i).N ⊆ (pair j).N
  /-- Exit-set compatibility: $L_i = L_j \cap N_i$ whenever $i \le j$. -/
  exit_compat : ∀ {i j : Fin (m + 1)}, i ≤ j → (pair i).L = (pair j).L ∩ (pair i).N

namespace IndexFiltration

section Basic

variable {X : Type u} [TopologicalSpace X] {φ : Flow ℝ X} {m : ℕ}

/-- Construct a `Flow.IndexFiltration` from adjacent-step monotonicity and exit-set
compatibility conditions on `Fin m`. -/
@[expose]
def ofStep (S : Fin (m + 1) → Set X) (pair : (i : Fin (m + 1)) → φ.IndexPair (S i))
    (hstepN : ∀ i : Fin m, (pair i.castSucc).N ⊆ (pair i.succ).N)
    (hstepL : ∀ i : Fin m, (pair i.castSucc).L = (pair i.succ).L ∩ (pair i.castSucc).N) :
    φ.IndexFiltration m :=
  have hmono : ∀ {i j : Fin (m + 1)}, i ≤ j → (pair i).N ⊆ (pair j).N := by
    intro i j hij
    induction j using Fin.induction with
    | zero =>
      have hi0 : i = 0 := Fin.le_zero_iff.mp hij
      subst hi0
      exact Subset.rfl
    | succ j ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact Subset.rfl
      · exact (ih (Fin.le_castSucc_iff.mpr hlt)).trans (hstepN j)
  { S := S
    pair := pair
    mono_N := hmono
    exit_compat := by
      intro i j hij
      induction j using Fin.induction with
      | zero =>
        have hi0 : i = 0 := Fin.le_zero_iff.mp hij
        subst hi0
        exact (inter_eq_left.mpr (pair 0).subset).symm
      | succ j ih =>
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact (inter_eq_left.mpr (pair j.succ).subset).symm
        · have hle : i ≤ j.castSucc := Fin.le_castSucc_iff.mpr hlt
          calc
            (pair i).L = (pair j.castSucc).L ∩ (pair i).N := ih hle
            _ = ((pair j.succ).L ∩ (pair j.castSucc).N) ∩ (pair i).N := by rw [hstepL j]
            _ = (pair j.succ).L ∩ ((pair j.castSucc).N ∩ (pair i).N) := inter_assoc _ _ _
            _ = (pair j.succ).L ∩ (pair i).N := by rw [inter_eq_right.mpr (hmono hle)] }

@[simp]
theorem ofStep_S (S : Fin (m + 1) → Set X) (pair : (i : Fin (m + 1)) → φ.IndexPair (S i))
    (hstepN : ∀ i : Fin m, (pair i.castSucc).N ⊆ (pair i.succ).N)
    (hstepL : ∀ i : Fin m, (pair i.castSucc).L = (pair i.succ).L ∩ (pair i.castSucc).N) :
    (ofStep S pair hstepN hstepL).S = S := rfl

@[simp]
theorem ofStep_pair (S : Fin (m + 1) → Set X) (pair : (i : Fin (m + 1)) → φ.IndexPair (S i))
    (hstepN : ∀ i : Fin m, (pair i.castSucc).N ⊆ (pair i.succ).N)
    (hstepL : ∀ i : Fin m, (pair i.castSucc).L = (pair i.succ).L ∩ (pair i.castSucc).N) :
    (ofStep S pair hstepN hstepL).pair = pair := rfl

/-- Construct a trapping `Flow.IndexFiltration` from a monotone family of index pairs whose exit
sets are all empty. -/
@[expose]
def ofEmptyExit (S : Fin (m + 1) → Set X) (pair : (i : Fin (m + 1)) → φ.IndexPair (S i))
    (hmono : ∀ {i j : Fin (m + 1)}, i ≤ j → (pair i).N ⊆ (pair j).N)
    (hempty : ∀ i : Fin (m + 1), (pair i).L = ∅) :
    φ.IndexFiltration m where
  S := S
  pair := pair
  mono_N := hmono
  exit_compat := fun {i j} _ ↦ by rw [hempty i, hempty j, empty_inter]

@[simp]
theorem ofEmptyExit_S (S : Fin (m + 1) → Set X) (pair : (i : Fin (m + 1)) → φ.IndexPair (S i))
    (hmono : ∀ {i j : Fin (m + 1)}, i ≤ j → (pair i).N ⊆ (pair j).N)
    (hempty : ∀ i : Fin (m + 1), (pair i).L = ∅) :
    (ofEmptyExit S pair hmono hempty).S = S := rfl

@[simp]
theorem ofEmptyExit_pair (S : Fin (m + 1) → Set X) (pair : (i : Fin (m + 1)) → φ.IndexPair (S i))
    (hmono : ∀ {i j : Fin (m + 1)}, i ≤ j → (pair i).N ⊆ (pair j).N)
    (hempty : ∀ i : Fin (m + 1), (pair i).L = ∅) :
    (ofEmptyExit S pair hmono hempty).pair = pair := rfl

/-- Exit sets in an index filtration are monotone: $L_i \subseteq L_j$ whenever $i \le j$. -/
theorem mono_L (F : φ.IndexFiltration m) {i j : Fin (m + 1)} (hij : i ≤ j) :
    (F.pair i).L ⊆ (F.pair j).L := by
  rw [F.exit_compat hij]
  exact inter_subset_left

/-- Index-pair differences are monotone: $N_i \setminus L_i \subseteq N_j \setminus L_j$ whenever
$i \le j$. -/
theorem diff_subset_of_le (F : φ.IndexFiltration m) {i j : Fin (m + 1)} (hij : i ≤ j) :
    (F.pair i).N \ (F.pair i).L ⊆ (F.pair j).N \ (F.pair j).L := by
  rintro x ⟨hxN, hxL⟩
  refine ⟨F.mono_N hij hxN, fun hLj ↦ hxL ?_⟩
  rw [F.exit_compat hij]
  exact ⟨hLj, hxN⟩

/-- Closures of index-pair differences are monotone along the filtration. -/
theorem closure_diff_subset_of_le (F : φ.IndexFiltration m) {i j : Fin (m + 1)} (hij : i ≤ j) :
    closure ((F.pair i).N \ (F.pair i).L) ⊆ closure ((F.pair j).N \ (F.pair j).L) :=
  closure_mono (F.diff_subset_of_le hij)

/-- The filtered invariant sets are monotone: $S_i \subseteq S_j$ whenever $i \le j$. -/
theorem S_subset_of_le (F : φ.IndexFiltration m) {i j : Fin (m + 1)} (hij : i ≤ j) :
    F.S i ⊆ F.S j := by
  rw [← (F.pair i).inv_eq, ← (F.pair j).inv_eq]
  exact φ.maximalInvariantSet_mono (F.closure_diff_subset_of_le hij)

end Basic

/-! ### Inclusion morphisms and homological Conley transport maps -/

section Transport

variable {X : Type u} [TopologicalSpace X] {φ : Flow ℝ X} {m : ℕ}

/-- The inclusion morphism $(N_i, L_i) \to (N_j, L_j)$ in `TopPair` induced by $i \le j$. -/
@[expose]
def inclusionHom (F : φ.IndexFiltration m) {i j : Fin (m + 1)} (hij : i ≤ j) :
    (F.pair i).toTopPair ⟶ (F.pair j).toTopPair :=
  TopPair.ofInclusionMap (F.pair i).subset (F.pair j).subset
    (ContinuousMap.inclusion (F.mono_N hij)) (fun _ hx ↦ F.mono_L hij hx)

theorem inclusionHom_def (F : φ.IndexFiltration m) {i j : Fin (m + 1)} (hij : i ≤ j) :
    F.inclusionHom hij =
      TopPair.ofInclusionMap (F.pair i).subset (F.pair j).subset
        (ContinuousMap.inclusion (F.mono_N hij)) (fun _ hx ↦ F.mono_L hij hx) := rfl

private lemma inclusionHom_fst_val (F : φ.IndexFiltration m) {i j : Fin (m + 1)} (hij : i ≤ j)
    (x : (F.pair i).toTopPair.fst) :
    ((TopPair.Hom.fst (F.inclusionHom hij)) x).1 = x.1 :=
  congrArg Subtype.val <|
    TopPair.ofInclusionMap_fst_apply (hst := (F.pair i).subset) (hst' := (F.pair j).subset)
      (ContinuousMap.inclusion (F.mono_N hij)) (fun _ hx ↦ F.mono_L hij hx) x

/-- The inclusion morphism from level $i$ to itself is the identity in `TopPair`. -/
@[simp]
theorem inclusionHom_refl (F : φ.IndexFiltration m) (i : Fin (m + 1)) :
    F.inclusionHom (le_refl i) = 𝟙 (F.pair i).toTopPair := by
  apply TopPair.hom_ext_of_fst
  ext x
  rw [TopPair.Hom.fst_id]
  exact TopPair.ofInclusionMap_fst_apply (hst := (F.pair i).subset) (hst' := (F.pair i).subset)
    (ContinuousMap.inclusion (F.mono_N (le_refl i))) (fun _ hx ↦ F.mono_L (le_refl i) hx) x

/-- Inclusion morphisms compose coherently along any filtration chain $i \le j \le k$. -/
theorem inclusionHom_comp (F : φ.IndexFiltration m) {i j k : Fin (m + 1)}
    (hij : i ≤ j) (hjk : j ≤ k) :
    F.inclusionHom hij ≫ F.inclusionHom hjk = F.inclusionHom (hij.trans hjk) := by
  apply TopPair.hom_ext_of_fst
  ext x
  rw [TopPair.Hom.fst_comp]
  apply Subtype.ext
  exact (inclusionHom_fst_val F hjk _).trans
    ((inclusionHom_fst_val F hij x).trans (inclusionHom_fst_val F (hij.trans hjk) x).symm)

/-- The Conley transport map $CH_q(P_i; R) \to CH_q(P_j; R)$ induced on relative singular
homology by the filtration inclusion $(N_i, L_i) \hookrightarrow (N_j, L_j)$. -/
@[expose]
noncomputable def transportMap (F : φ.IndexFiltration m)
    {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (q : ℕ) {i j : Fin (m + 1)} (hij : i ≤ j) :
    (F.pair i).conleyHomology R q ⟶ (F.pair j).conleyHomology R q :=
  TopPair.singularHomologyMap (F.inclusionHom hij) R q

theorem transportMap_def (F : φ.IndexFiltration m)
    {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (q : ℕ) {i j : Fin (m + 1)} (hij : i ≤ j) :
    F.transportMap R q hij = TopPair.singularHomologyMap (F.inclusionHom hij) R q := rfl

/-- The transport map across a trivial filtration step $i \le i$ is the identity morphism. -/
@[simp]
theorem transportMap_refl (F : φ.IndexFiltration m)
    {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (q : ℕ) (i : Fin (m + 1)) :
    F.transportMap R q (le_refl i) = 𝟙 ((F.pair i).conleyHomology R q) := by
  rw [transportMap_def, inclusionHom_refl, TopPair.singularHomologyMap_id]
  rfl

/-- Transport maps compose functorially along any filtration chain $i \le j \le k$. -/
theorem transportMap_comp (F : φ.IndexFiltration m)
    {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (q : ℕ) {i j k : Fin (m + 1)} (hij : i ≤ j) (hjk : j ≤ k) :
    F.transportMap R q hij ≫ F.transportMap R q hjk = F.transportMap R q (hij.trans hjk) := by
  simp only [transportMap_def, IndexPair.conleyHomology_def]
  rw [← TopPair.singularHomologyMap_comp, inclusionHom_comp]

/-- The persistence functor `Fin (m + 1) ⥤ C` sending each filtration level $i$ to its degree-$q$
homological Conley index $CH_q(P_i; R)$ and each inequality $i \le j$ to `F.transportMap`. -/
@[expose]
noncomputable def transportFunctor (F : φ.IndexFiltration m)
    {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (q : ℕ) : Fin (m + 1) ⥤ C where
  obj i := (F.pair i).conleyHomology R q
  map f := F.transportMap R q (leOfHom f)
  map_id i := F.transportMap_refl R q i
  map_comp f g := (F.transportMap_comp R q (leOfHom f) (leOfHom g)).symm

@[simp]
theorem transportFunctor_obj (F : φ.IndexFiltration m)
    {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (q : ℕ) (i : Fin (m + 1)) :
    (F.transportFunctor R q).obj i = (F.pair i).conleyHomology R q := rfl

@[simp]
theorem transportFunctor_map (F : φ.IndexFiltration m)
    {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (q : ℕ) {i j : Fin (m + 1)} (hij : i ≤ j) :
    (F.transportFunctor R q).map (homOfLE hij) = F.transportMap R q hij := rfl

end Transport

/-! ### Death, inherit, and birth algebraic modules -/

section BirthDeathInherit

variable {X : Type u} [TopologicalSpace X] {φ : Flow ℝ X} {m : ℕ}

/-- The death submodule $\ker(CH_q(P_i; R) \to CH_q(P_j; R))$ of homology classes born by level
$i$ that vanish by level $j$. -/
noncomputable def deathSubmodule (F : φ.IndexFiltration m)
    (R : Type u) [CommRing R] (q : ℕ) {i j : Fin (m + 1)} (hij : i ≤ j) :
    Submodule R ((F.pair i).conleyHomology (C := ModuleCat.{u} R) (ModuleCat.of R R) q) :=
  LinearMap.ker (F.transportMap (C := ModuleCat.{u} R) (ModuleCat.of R R) q hij).hom

theorem deathSubmodule_def (F : φ.IndexFiltration m)
    (R : Type u) [CommRing R] (q : ℕ) {i j : Fin (m + 1)} (hij : i ≤ j) :
    F.deathSubmodule R q hij =
      LinearMap.ker (F.transportMap (C := ModuleCat.{u} R) (ModuleCat.of R R) q hij).hom := by
  ext x; rfl

/-- Membership characterization for `Flow.IndexFiltration.deathSubmodule`. -/
@[simp, grind =]
theorem mem_deathSubmodule_iff (F : φ.IndexFiltration m)
    (R : Type u) [CommRing R] (q : ℕ) {i j : Fin (m + 1)} (hij : i ≤ j)
    (x : (F.pair i).conleyHomology (C := ModuleCat.{u} R) (ModuleCat.of R R) q) :
    x ∈ F.deathSubmodule R q hij ↔
      (F.transportMap (C := ModuleCat.{u} R) (ModuleCat.of R R) q hij).hom x = 0 :=
  Iff.rfl

/-- The inherit submodule $\mathrm{im}(CH_q(P_i; R) \to CH_q(P_j; R))$ of homology classes at
level $j$ inherited from level $i$. -/
noncomputable def inheritSubmodule (F : φ.IndexFiltration m)
    (R : Type u) [CommRing R] (q : ℕ) {i j : Fin (m + 1)} (hij : i ≤ j) :
    Submodule R ((F.pair j).conleyHomology (C := ModuleCat.{u} R) (ModuleCat.of R R) q) :=
  LinearMap.range (F.transportMap (C := ModuleCat.{u} R) (ModuleCat.of R R) q hij).hom

theorem inheritSubmodule_def (F : φ.IndexFiltration m)
    (R : Type u) [CommRing R] (q : ℕ) {i j : Fin (m + 1)} (hij : i ≤ j) :
    F.inheritSubmodule R q hij =
      LinearMap.range (F.transportMap (C := ModuleCat.{u} R) (ModuleCat.of R R) q hij).hom := by
  ext x; rfl

/-- Membership characterization for `Flow.IndexFiltration.inheritSubmodule`. -/
@[simp, grind =]
theorem mem_inheritSubmodule_iff (F : φ.IndexFiltration m)
    (R : Type u) [CommRing R] (q : ℕ) {i j : Fin (m + 1)} (hij : i ≤ j)
    (y : (F.pair j).conleyHomology (C := ModuleCat.{u} R) (ModuleCat.of R R) q) :
    y ∈ F.inheritSubmodule R q hij ↔
      ∃ x, (F.transportMap (C := ModuleCat.{u} R) (ModuleCat.of R R) q hij).hom x = y :=
  Iff.rfl

/-- The birth quotient $CH_q(P_j; R) / \mathrm{im}(CH_q(P_i; R) \to CH_q(P_j; R))$ measuring
homology classes newly created between levels $i$ and $j$. -/
noncomputable abbrev birthQuotient (F : φ.IndexFiltration m)
    (R : Type u) [CommRing R] (q : ℕ) {i j : Fin (m + 1)} (hij : i ≤ j) : Type u :=
  ((F.pair j).conleyHomology (C := ModuleCat.{u} R) (ModuleCat.of R R) q) ⧸
    F.inheritSubmodule R q hij

/-- No nonzero class dies across a trivial filtration step $i \le i$. -/
@[simp]
theorem deathSubmodule_refl (F : φ.IndexFiltration m)
    (R : Type u) [CommRing R] (q : ℕ) (i : Fin (m + 1)) :
    F.deathSubmodule R q (le_refl i) = ⊥ := by
  ext x
  simp [mem_deathSubmodule_iff]

/-- Every class is inherited across a trivial filtration step $i \le i$. -/
@[simp]
theorem inheritSubmodule_refl (F : φ.IndexFiltration m)
    (R : Type u) [CommRing R] (q : ℕ) (i : Fin (m + 1)) :
    F.inheritSubmodule R q (le_refl i) = ⊤ := by
  ext y
  simp [mem_inheritSubmodule_iff]

/-- The death submodule grows monotonically as the target level $j \le k$ increases. -/
theorem deathSubmodule_mono (F : φ.IndexFiltration m)
    (R : Type u) [CommRing R] (q : ℕ) {i j k : Fin (m + 1)} (hij : i ≤ j) (hjk : j ≤ k) :
    F.deathSubmodule R q hij ≤ F.deathSubmodule R q (hij.trans hjk) := by
  intro x hx
  rw [mem_deathSubmodule_iff] at hx ⊢
  rw [← F.transportMap_comp (C := ModuleCat.{u} R) (ModuleCat.of R R) q hij hjk,
    ModuleCat.hom_comp, LinearMap.comp_apply, hx, LinearMap.map_zero]

/-- The inherit submodule shrinks antitonically as the source level $i \le j$ decreases. -/
theorem inheritSubmodule_anti (F : φ.IndexFiltration m)
    (R : Type u) [CommRing R] (q : ℕ) {i j k : Fin (m + 1)} (hij : i ≤ j) (hjk : j ≤ k) :
    F.inheritSubmodule R q (hij.trans hjk) ≤ F.inheritSubmodule R q hjk := by
  rintro y ⟨x, rfl⟩
  rw [← F.transportMap_comp (C := ModuleCat.{u} R) (ModuleCat.of R R) q hij hjk]
  exact ⟨(F.transportMap (C := ModuleCat.{u} R) (ModuleCat.of R R) q hij).hom x, rfl⟩

end BirthDeathInherit

/-! ### Transition chain complexes and transition homology groups -/

section Transition

variable {X : Type u} [TopologicalSpace X] {φ : Flow ℝ X} {m : ℕ}

/-- The relative singular chain map $C_\bullet(N_i, L_i; R) \to C_\bullet(N_j, L_j; R)$ induced
by the filtration inclusion $i \le j$. -/
@[expose]
noncomputable def chainInclusionMap (F : φ.IndexFiltration m)
    {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Preadditive C]
    (R : C) {i j : Fin (m + 1)} (hij : i ≤ j) :
    (F.pair i).toTopPair.singularChainComplex R ⟶ (F.pair j).toTopPair.singularChainComplex R :=
  TopPair.singularChainComplexMap (F.inclusionHom hij) R

theorem chainInclusionMap_def (F : φ.IndexFiltration m)
    {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Preadditive C]
    (R : C) {i j : Fin (m + 1)} (hij : i ≤ j) :
    F.chainInclusionMap R hij = TopPair.singularChainComplexMap (F.inclusionHom hij) R := rfl

/-- The transition chain complex $\mathrm{coker}(C_\bullet(N_i, L_i; R) \to C_\bullet(N_j, L_j;
R))$ associated to a filtration step $i \le j$. -/
@[expose]
noncomputable def transitionChainComplex (F : φ.IndexFiltration m)
    {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C]
    (R : C) {i j : Fin (m + 1)} (hij : i ≤ j) : ChainComplex C ℕ :=
  cokernel (F.chainInclusionMap R hij)

theorem transitionChainComplex_def (F : φ.IndexFiltration m)
    {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C]
    (R : C) {i j : Fin (m + 1)} (hij : i ≤ j) :
    F.transitionChainComplex R hij = cokernel (F.chainInclusionMap R hij) := rfl

/-- The degree-$q$ transition homology group $H_q(\mathrm{coker}(C_\bullet(P_i; R) \to
C_\bullet(P_j; R)))$ associated to a filtration step $i \le j$. -/
@[expose]
noncomputable def transitionGroup (F : φ.IndexFiltration m)
    {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C]
    (R : C) (q : ℕ) {i j : Fin (m + 1)} (hij : i ≤ j) : C :=
  (F.transitionChainComplex R hij).homology q

theorem transitionGroup_def (F : φ.IndexFiltration m)
    {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C]
    (R : C) (q : ℕ) {i j : Fin (m + 1)} (hij : i ≤ j) :
    F.transitionGroup R q hij = (F.transitionChainComplex R hij).homology q := rfl

/-- The short complex $C_\bullet(P_i; R) \to C_\bullet(P_j; R) \to \mathrm{coker}$ of relative
singular chain complexes associated to a filtration step $i \le j$. -/
@[expose]
noncomputable def transitionShortComplex (F : φ.IndexFiltration m)
    {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C]
    (R : C) {i j : Fin (m + 1)} (hij : i ≤ j) : ShortComplex (ChainComplex C ℕ) :=
  ShortComplex.mk (F.chainInclusionMap R hij) (cokernel.π (F.chainInclusionMap R hij))
    (cokernel.condition _)

theorem transitionShortComplex_def (F : φ.IndexFiltration m)
    {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C]
    (R : C) {i j : Fin (m + 1)} (hij : i ≤ j) :
    F.transitionShortComplex R hij =
      ShortComplex.mk (F.chainInclusionMap R hij) (cokernel.π (F.chainInclusionMap R hij))
        (cokernel.condition _) := rfl

end Transition

end IndexFiltration

/-! ### Concrete witnesses on $\mathbb{R}$ -/

section Witnesses

/-- The trivial empty index pair $(\emptyset, \emptyset)$ for the empty invariant set $\emptyset$
of any continuous $\mathbb{R}$-flow. -/
@[expose]
def emptyIndexPair {X : Type u} [TopologicalSpace X] (φ : Flow ℝ X) : φ.IndexPair ∅ where
  N := ∅
  L := ∅
  isCompact_N := isCompact_empty
  isCompact_L := isCompact_empty
  subset := Subset.rfl
  mem_nhdsSet := by simp
  inv_eq := by simp
  posInvariant := φ.isPosInvariantIn_empty ∅
  exitSet := φ.isExitSet_self ∅

private def contractingTwoLevelS : Fin 2 → Set ℝ
  | ⟨0, _⟩ => ∅
  | ⟨1, _⟩ => {0}

private noncomputable def contractingTwoLevelPair :
    (i : Fin 2) → expScalingFlow.reverse.IndexPair (contractingTwoLevelS i)
  | ⟨0, _⟩ => emptyIndexPair expScalingFlow.reverse
  | ⟨1, _⟩ => contractingZeroIndexPair

/-- Positive witness: a two-level trapping index filtration
$(\emptyset, \emptyset) \subseteq ([-1, 1], \emptyset)$ for the linear contracting flow
`Flow.expScalingFlow.reverse` on $\mathbb{R}$, filtering $\emptyset \subseteq \{0\}$. -/
noncomputable def contractingTwoLevelFiltration : expScalingFlow.reverse.IndexFiltration 1 :=
  IndexFiltration.ofEmptyExit contractingTwoLevelS contractingTwoLevelPair
    (fun {i j} hij ↦ by
      fin_cases i <;> fin_cases j
      · exact Subset.rfl
      · exact empty_subset _
      · exact absurd hij (by decide)
      · exact Subset.rfl)
    (fun i ↦ by fin_cases i <;> rfl)

/-- Level-0 isolated invariant set of `Flow.contractingTwoLevelFiltration` is $\emptyset$. -/
@[simp]
theorem contractingTwoLevelFiltration_S_zero :
    contractingTwoLevelFiltration.S 0 = ∅ := by
  rfl

/-- Level-1 isolated invariant set of `Flow.contractingTwoLevelFiltration` is $\{0\}$. -/
@[simp]
theorem contractingTwoLevelFiltration_S_one :
    contractingTwoLevelFiltration.S 1 = {0} := by
  rfl

/-- Level-0 ambient set of `Flow.contractingTwoLevelFiltration` is $\emptyset$. -/
@[simp]
theorem contractingTwoLevelFiltration_N_zero :
    (contractingTwoLevelFiltration.pair 0).N = ∅ := by
  rfl

/-- Level-1 ambient set of `Flow.contractingTwoLevelFiltration` is $[-1, 1]$. -/
@[simp]
theorem contractingTwoLevelFiltration_N_one :
    (contractingTwoLevelFiltration.pair 1).N = Set.Icc (-1 : ℝ) 1 := by
  rfl

/-- Level-0 exit set of `Flow.contractingTwoLevelFiltration` is $\emptyset$. -/
@[simp]
theorem contractingTwoLevelFiltration_L_zero :
    (contractingTwoLevelFiltration.pair 0).L = ∅ := by
  rfl

/-- Level-1 exit set of `Flow.contractingTwoLevelFiltration` is $\emptyset$. -/
@[simp]
theorem contractingTwoLevelFiltration_L_one :
    (contractingTwoLevelFiltration.pair 1).L = ∅ := by
  rfl

/-- In `Flow.contractingTwoLevelFiltration`, level 0 is $\emptyset$ and level 1 is $\{0\}$,
confirming $S_0 \subseteq S_1$. -/
theorem contractingTwoLevelFiltration_S_subset :
    contractingTwoLevelFiltration.S 0 ⊆ contractingTwoLevelFiltration.S 1 :=
  contractingTwoLevelFiltration.S_subset_of_le (by decide : (0 : Fin 2) ≤ 1)

/-- Negative witness: the pairs $(\{0\}, \emptyset)$ and $([-1, 1], [-1, 1])$ satisfy both
$N_0 \subseteq N_1$ and $L_0 \subseteq L_1$, yet fail the exit-set compatibility condition
$L_0 = L_1 \cap N_0$. -/
theorem not_exit_compat_of_monotone_pairs :
    ({0} : Set ℝ) ⊆ Set.Icc (-1 : ℝ) 1 ∧
      (∅ : Set ℝ) ⊆ Set.Icc (-1 : ℝ) 1 ∧
      (∅ : Set ℝ) ≠ Set.Icc (-1 : ℝ) 1 ∩ ({0} : Set ℝ) := by
  refine ⟨by simp, empty_subset _, fun h ↦ ?_⟩
  have hmem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∩ ({0} : Set ℝ) :=
    ⟨⟨by norm_num, by norm_num⟩, rfl⟩
  rw [← h] at hmem
  exact hmem

end Witnesses

end Flow
