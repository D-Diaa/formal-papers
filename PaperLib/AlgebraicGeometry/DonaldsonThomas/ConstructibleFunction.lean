module

public import PaperLib.AlgebraicGeometry.SingularityTheory.SebastianiThom
public import PaperLib.Topology.Sets.Constructible
public import Mathlib.MeasureTheory.Measure.AddContent

/-!
# Constructible Functions, Weighted Euler Integration, and Milnor--Behrend Critical Weights

Topological algebra of constructible functions, finitely additive weighted Euler integration, and
local Milnor--Behrend critical weights for Donaldson--Thomas invariants: constructible functions and
indicators over `Topology.constructibleSubalgebra`, finitely additive Euler contents and their
unique $R$-linear weighted Euler integral with external product and fiberwise pushforward Fubini
identities, and guarded formal-power-series Milnor--Behrend critical weights with Milnor positivity,
Brieskorn--Pham/Morse evaluations, Sebastiani--Thom multiplicativity, and virtual excision.

## Main declarations
- `Topology.IsConstructibleFun`, `Topology.ConstructibleFunction`,
  `Topology.constructibleIndicator`, `Topology.ConstructibleFunction.indicator`,
  `Topology.isSetRing_constructibleSubalgebra`, `Topology.ConstructibleEulerContent`,
  `Topology.ConstructibleFunction.mapRingHom`, `Topology.ConstructibleFunction.comap`.
- `Topology.constructibleEulerIntegral`, `Topology.eq_constructibleEulerIntegral`,
  `Topology.constructibleEulerIntegral_boxProd`, `Topology.ConstructibleFunction.pushforward`,
  `Topology.ConstructibleFunction.pushforward_mul_comap`,
  `Topology.constructibleEulerIntegral_pushforward`.
- `MvPowerSeries.milnorFiberEulerChar`, `MvPowerSeries.behrendCritWeight`,
  `MvPowerSeries.stabilizedBehrendWeight`, `MvPowerSeries.behrendZeroWeight`,
  `MvPowerSeries.behrendCritWeight_eq_toNat_of_one_le`,
  `MvPowerSeries.behrendCritWeight_brieskornPham`, `MvPowerSeries.behrendCritWeight_morseQuadric`,
  `MvPowerSeries.behrendCritWeight_sebastianiThomJoin`, `Topology.behrendVirtualCount`,
  `Topology.behrendVirtualCount_excision`, `Topology.behrendVirtualCount_eq_fixedLocus`.
-/

public section

open Set

namespace Topology

section ConstructibleIndicator
variable {X : Type*}
/-- Characteristic indicator $1_S \colon X \to R$ taking value $1$ on $S$ and $0$ outside $S$. -/
noncomputable def constructibleIndicator (R : Type*) [Zero R] [One R] (S : Set X) : X → R :=
  Set.indicator S 1
/-- Definitional unfolding of `Topology.constructibleIndicator` via `Set.indicator`. -/
theorem constructibleIndicator_def (R : Type*) [Zero R] [One R] (S : Set X) :
    constructibleIndicator R S = Set.indicator S 1 := by rfl
/-- Evaluating `Topology.constructibleIndicator R S` at a point of `S` returns `1`. -/
@[simp, grind =] theorem constructibleIndicator_of_mem (R : Type*) [Zero R] [One R] {S : Set X}
    {x : X} (hx : x ∈ S) : constructibleIndicator R S x = 1 := by simp [constructibleIndicator, hx]
/-- Evaluating `Topology.constructibleIndicator R S` outside `S` returns `0`. -/
@[simp, grind =] theorem constructibleIndicator_of_notMem (R : Type*) [Zero R] [One R] {S : Set X}
    {x : X} (hx : x ∉ S) : constructibleIndicator R S x = 0 := by simp [constructibleIndicator, hx]
/-- The indicator $1_\emptyset \colon X \to R$ vanishes identically. -/
@[simp] theorem constructibleIndicator_empty (R : Type*) [Zero R] [One R] :
    constructibleIndicator R (∅ : Set X) = 0 := by ext x; simp [constructibleIndicator]
/-- The indicator $1_X \colon X \to R$ is identically $1$. -/
@[simp] theorem constructibleIndicator_univ (R : Type*) [Zero R] [One R] :
    constructibleIndicator R (univ : Set X) = 1 := by ext x; simp [constructibleIndicator]
/-- Multiplicativity of characteristic indicators: $1_{S \cap T} = 1_S \cdot 1_T$. -/
theorem constructibleIndicator_inter (R : Type*) [MulZeroOneClass R] (S T : Set X) :
    constructibleIndicator R (S ∩ T) = constructibleIndicator R S * constructibleIndicator R T := by
  ext x; by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;> simp [hxS, hxT]
/-- Complementation law for characteristic indicators: $1_{X \setminus S} = 1 - 1_S$. -/
theorem constructibleIndicator_compl (R : Type*) [AddGroupWithOne R] (S : Set X) :
    constructibleIndicator R Sᶜ = 1 - constructibleIndicator R S := by
  ext x; by_cases hx : x ∈ S <;> simp [hx]
/-- Inclusion--exclusion identity: $1_{S \cup T} + 1_{S \cap T} = 1_S + 1_T$. -/
theorem constructibleIndicator_union_add_inter (R : Type*) [AddCommMonoidWithOne R] (S T : Set X) :
    constructibleIndicator R (S ∪ T) + constructibleIndicator R (S ∩ T) =
      constructibleIndicator R S + constructibleIndicator R T := by
  ext x; by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;> simp [hxS, hxT, add_comm]
/-- Disjoint additivity: $1_{S \cup T} = 1_S + 1_T$ when $S \cap T = \emptyset$. -/
theorem constructibleIndicator_union_of_disjoint (R : Type*) [AddCommMonoidWithOne R]
    {S T : Set X} (hST : Disjoint S T) :
    constructibleIndicator R (S ∪ T) = constructibleIndicator R S + constructibleIndicator R T := by
  have h := constructibleIndicator_union_add_inter R S T
  rwa [hST.inter_eq, constructibleIndicator_empty, add_zero] at h
/-- Precomposition of an indicator with $\pi \colon X \to Y$ satisfies
$1_T \circ \pi = 1_{\pi^{-1}(T)}$. -/
theorem constructibleIndicator_comp {Y : Type*} (R : Type*) [Zero R] [One R] (π : X → Y)
    (T : Set Y) : constructibleIndicator R T ∘ π = constructibleIndicator R (π ⁻¹' T) := by
  ext x; by_cases hx : π x ∈ T <;> simp [hx]
end ConstructibleIndicator

section IsConstructibleFun
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
/-- A function $f \colon X \to R$ on $X$ is **constructible** if its image $f(X) \subseteq R$ is
finite and every fiber $f^{-1}(\{r\})$ is topologically constructible. -/
def IsConstructibleFun {R : Type*} (f : X → R) : Prop :=
  (range f).Finite ∧ ∀ r : R, IsTopConstructible (f ⁻¹' {r})
/-- Definitional unfolding of `Topology.IsConstructibleFun`. -/
theorem isConstructibleFun_def {R : Type*} (f : X → R) :
    IsConstructibleFun f = ((range f).Finite ∧ ∀ r : R, IsTopConstructible (f ⁻¹' {r})) := by rfl
/-- Characterization of `Topology.IsConstructibleFun` by finite image and constructible fibers. -/
@[grind =] theorem isConstructibleFun_iff {R : Type*} {f : X → R} :
    IsConstructibleFun f ↔ (range f).Finite ∧ ∀ r : R, IsTopConstructible (f ⁻¹' {r}) := by rfl
/-- Every constant function $x \mapsto c$ on a topological space is constructible. -/
theorem isConstructibleFun_const {R : Type*} (c : R) : IsConstructibleFun (fun _ : X ↦ c) := by
  refine ⟨(finite_singleton c).subset range_const_subset, fun r ↦ ?_⟩
  by_cases h : c = r
  · subst h; simpa using IsTopConstructible.univ
  · simpa [h] using IsTopConstructible.empty
/-- Postcomposition with an arbitrary map $\varphi \colon R \to R'$ preserves constructibility. -/
theorem IsConstructibleFun.comp {R R' : Type*} {f : X → R} (hf : IsConstructibleFun f)
    (φ : R → R') : IsConstructibleFun (φ ∘ f) := by
  refine ⟨by rw [range_comp]; exact hf.1.image φ, fun s ↦ ?_⟩
  have hpre : (φ ∘ f) ⁻¹' {s} = ⋃ r ∈ range f ∩ φ ⁻¹' {s}, f ⁻¹' {r} := by ext x; simp [eq_comm]
  exact hpre ▸ IsTopConstructible.biUnion (hf.1.inter_of_left _) fun r _ ↦ hf.2 r
/-- Pointwise combination of constructible functions $f \colon X \to A$ and $g \colon X \to B$
under any binary operation $F \colon A \to B \to C$ is constructible. -/
theorem IsConstructibleFun.comp₂ {A B C : Type*} {f : X → A} {g : X → B}
    (hf : IsConstructibleFun f) (hg : IsConstructibleFun g) (F : A → B → C) :
    IsConstructibleFun (fun x ↦ F (f x) (g x)) := by
  refine ⟨((hf.1.prod hg.1).image fun p : A × B ↦ F p.1 p.2).subset ?_, fun c ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩; exact ⟨(f x, g x), ⟨mem_range_self x, mem_range_self x⟩, rfl⟩
  · have hpre : (fun x ↦ F (f x) (g x)) ⁻¹' {c} =
        ⋃ p ∈ (range f ×ˢ range g) ∩ {p : A × B | F p.1 p.2 = c},
          f ⁻¹' {p.1} ∩ g ⁻¹' {p.2} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, mem_prod, mem_range,
        mem_ofPred_eq, Prod.exists]
      exact ⟨fun h ↦ ⟨f x, g x, ⟨⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, h⟩, rfl, rfl⟩,
        fun ⟨a, b, ⟨_, hc⟩, hfa, hgb⟩ ↦ by rw [hfa, hgb, hc]⟩
    exact hpre ▸ IsTopConstructible.biUnion ((hf.1.prod hg.1).inter_of_left _)
      fun p _ ↦ (hf.2 p.1).inter (hg.2 p.2)
/-- Precomposition of a constructible function along a continuous map $\pi \colon X \to Y$ is
constructible. -/
theorem IsConstructibleFun.preimage {R : Type*} {π : X → Y} (hπ : Continuous π) {g : Y → R}
    (hg : IsConstructibleFun g) : IsConstructibleFun (g ∘ π) :=
  ⟨hg.1.subset (range_comp_subset_range π g), fun r ↦ (hg.2 r).preimage hπ⟩
/-- For every $S \in \mathcal{C}(X)$, the indicator $1_S \colon X \to R$ is constructible. -/
theorem isConstructibleFun_constructibleIndicator (R : Type*) [Zero R] [One R] {S : Set X}
    (hS : IsTopConstructible S) : IsConstructibleFun (constructibleIndicator R S) := by
  refine ⟨(({0, 1} : Set R).toFinite).subset ?_, fun r ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩; by_cases hx : x ∈ S <;> simp [hx]
  · classical
    by_cases h1 : (1 : R) = r <;> by_cases h0 : (0 : R) = r
    · have heq : constructibleIndicator R S ⁻¹' {r} = univ := by
        ext x; by_cases hx : x ∈ S <;> simp [hx, h1, h0]
      exact heq ▸ IsTopConstructible.univ
    · have heq : constructibleIndicator R S ⁻¹' {r} = S := by
        ext x; by_cases hx : x ∈ S <;> simp [hx, h1, h0]
      rw [heq]; exact hS
    · have heq : constructibleIndicator R S ⁻¹' {r} = Sᶜ := by
        ext x; by_cases hx : x ∈ S <;> simp [hx, h1, h0]
      exact heq ▸ hS.compl
    · have heq : constructibleIndicator R S ⁻¹' {r} = ∅ := by
        ext x; by_cases hx : x ∈ S <;> simp [hx, h1, h0]
      exact heq ▸ IsTopConstructible.empty
variable (X) in
/-- Topologically constructible subsets of $X$ form a set ring (`MeasureTheory.IsSetRing`). -/
theorem isSetRing_constructibleSubalgebra :
    MeasureTheory.IsSetRing (constructibleSubalgebra X : Set (Set X)) where
  empty_mem := isTopConstructible_iff.mp IsTopConstructible.empty
  union_mem _ _ hS hT := isTopConstructible_iff.mp
    ((isTopConstructible_iff.mpr hS).union (isTopConstructible_iff.mpr hT))
  sdiff_mem _ _ hS hT := isTopConstructible_iff.mp
    ((isTopConstructible_iff.mpr hS).sdiff (isTopConstructible_iff.mpr hT))
variable (X) in
/-- A **constructible Euler content** on $X$ with values in an additive commutative monoid $M$ is a
finitely additive content (`MeasureTheory.AddContent`) on $\mathcal{C}(X)$. -/
abbrev ConstructibleEulerContent (M : Type*) [AddCommMonoid M] :=
  MeasureTheory.AddContent M (constructibleSubalgebra X : Set (Set X))
end IsConstructibleFun
/-- The commutative $R$-subalgebra $\mathrm{CF}(X, R) \subseteq R^X$ of constructible $R$-valued
functions on a topological space $X$. -/
def ConstructibleFunction (X R : Type*) [TopologicalSpace X] [CommRing R] :
    Subalgebra R (X → R) where
  carrier := {f : X → R | IsConstructibleFun f}
  mul_mem' hf hg := hf.comp₂ hg (· * ·)
  add_mem' hf hg := hf.comp₂ hg (· + ·)
  algebraMap_mem' r := isConstructibleFun_const r

namespace ConstructibleFunction
section Subalgebra
variable {X Y Z R R' : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [CommRing R] [CommRing R']
/-- Membership in `Topology.ConstructibleFunction X R` is `Topology.IsConstructibleFun`. -/
@[simp, grind =] theorem mem_iff {f : X → R} :
    f ∈ ConstructibleFunction X R ↔ IsConstructibleFun f := by rfl
/-- Two constructible functions are equal if they agree pointwise on `X`. -/
@[ext] theorem ext {f g : ConstructibleFunction X R} (h : ∀ x : X, (f : X → R) x = (g : X → R) x) :
    f = g := Subtype.ext (funext h)
/-- Coercion of a bundled constructible function `⟨f, hf⟩` recovers the underlying map `f`. -/
@[simp] theorem coe_mk (f : X → R) (hf : f ∈ ConstructibleFunction X R) :
    ((⟨f, hf⟩ : ConstructibleFunction X R) : X → R) = f := by rfl
/-- The zero constructible function evaluates to `0` at every point of `X`. -/
@[simp] theorem zero_apply (x : X) : ((0 : ConstructibleFunction X R) : X → R) x = 0 := by rfl
/-- The unit constructible function evaluates to `1` at every point of `X`. -/
@[simp] theorem one_apply (x : X) : ((1 : ConstructibleFunction X R) : X → R) x = 1 := by rfl
/-- Addition in `Topology.ConstructibleFunction X R` is evaluated pointwise. -/
@[simp] theorem add_apply (f g : ConstructibleFunction X R) (x : X) :
    ((f + g : ConstructibleFunction X R) : X → R) x = (f : X → R) x + (g : X → R) x := by rfl
/-- Negation in `Topology.ConstructibleFunction X R` is evaluated pointwise. -/
@[simp] theorem neg_apply (f : ConstructibleFunction X R) (x : X) :
    ((-f : ConstructibleFunction X R) : X → R) x = -(f : X → R) x := by rfl
/-- Subtraction in `Topology.ConstructibleFunction X R` is evaluated pointwise. -/
@[simp] theorem sub_apply (f g : ConstructibleFunction X R) (x : X) :
    ((f - g : ConstructibleFunction X R) : X → R) x = (f : X → R) x - (g : X → R) x := by rfl
/-- Multiplication in `Topology.ConstructibleFunction X R` is evaluated pointwise. -/
@[simp] theorem mul_apply (f g : ConstructibleFunction X R) (x : X) :
    ((f * g : ConstructibleFunction X R) : X → R) x = (f : X → R) x * (g : X → R) x := by rfl
/-- Scalar multiplication in `Topology.ConstructibleFunction X R` is evaluated pointwise. -/
@[simp] theorem smul_apply (c : R) (f : ConstructibleFunction X R) (x : X) :
    ((c • f : ConstructibleFunction X R) : X → R) x = c * (f : X → R) x := by rfl
/-- The algebra map from `R` sends a scalar `c` to the constant constructible function `c`. -/
@[simp] theorem algebraMap_apply (c : R) (x : X) :
    ((algebraMap R (ConstructibleFunction X R) c : ConstructibleFunction X R) : X → R) x = c :=
  by rfl
/-- Bundled constructible indicator $1_S \in \mathrm{CF}(X, R)$ of $S \in \mathcal{C}(X)$. -/
noncomputable def indicator {S : Set X} (hS : IsTopConstructible S) : ConstructibleFunction X R :=
  ⟨constructibleIndicator R S, mem_iff.mpr (isConstructibleFun_constructibleIndicator R hS)⟩
/-- Coercion of `ConstructibleFunction.indicator hS` equals `Topology.constructibleIndicator`. -/
theorem indicator_def {S : Set X} (hS : IsTopConstructible S) :
    ((indicator hS : ConstructibleFunction X R) : X → R) = constructibleIndicator R S := by rfl
/-- Evaluating `ConstructibleFunction.indicator hS` at a point of `S` returns `1`. -/
@[simp, grind =] theorem indicator_of_mem {S : Set X} (hS : IsTopConstructible S) {x : X}
    (hx : x ∈ S) : ((indicator hS : ConstructibleFunction X R) : X → R) x = 1 :=
  constructibleIndicator_of_mem R hx
/-- Evaluating `ConstructibleFunction.indicator hS` outside `S` returns `0`. -/
@[simp, grind =] theorem indicator_of_notMem {S : Set X} (hS : IsTopConstructible S) {x : X}
    (hx : x ∉ S) : ((indicator hS : ConstructibleFunction X R) : X → R) x = 0 :=
  constructibleIndicator_of_notMem R hx
/-- Bundled empty-set indicator law $1_\emptyset = 0$ in $\mathrm{CF}(X, R)$. -/
@[simp] theorem indicator_empty :
    (indicator IsTopConstructible.empty : ConstructibleFunction X R) = 0 := by ext x; simp
/-- Bundled ambient-space indicator law $1_X = 1$ in $\mathrm{CF}(X, R)$. -/
@[simp] theorem indicator_univ :
    (indicator IsTopConstructible.univ : ConstructibleFunction X R) = 1 := by ext x; simp
/-- Bundled intersection indicator law $1_{S \cap T} = 1_S \cdot 1_T$ in $\mathrm{CF}(X, R)$. -/
theorem indicator_inter {S T : Set X} (hS : IsTopConstructible S) (hT : IsTopConstructible T) :
    (indicator (hS.inter hT) : ConstructibleFunction X R) = indicator hS * indicator hT := by
  ext x; exact congrFun (constructibleIndicator_inter R S T) x
/-- Bundled complement indicator law $1_{X \setminus S} = 1 - 1_S$ in $\mathrm{CF}(X, R)$. -/
theorem indicator_compl {S : Set X} (hS : IsTopConstructible S) :
    (indicator hS.compl : ConstructibleFunction X R) = 1 - indicator hS := by
  ext x; exact congrFun (constructibleIndicator_compl R S) x
/-- Bundled inclusion--exclusion law $1_{S \cup T} + 1_{S \cap T} = 1_S + 1_T$ in
$\mathrm{CF}(X, R)$. -/
theorem indicator_union_add_inter {S T : Set X} (hS : IsTopConstructible S)
    (hT : IsTopConstructible T) :
    (indicator (hS.union hT) : ConstructibleFunction X R) + indicator (hS.inter hT) =
      indicator hS + indicator hT := by
  ext x; exact congrFun (constructibleIndicator_union_add_inter R S T) x
/-- Bundled disjoint union indicator law $1_{S \cup T} = 1_S + 1_T$ in $\mathrm{CF}(X, R)$. -/
theorem indicator_union_of_disjoint {S T : Set X} (hS : IsTopConstructible S)
    (hT : IsTopConstructible T) (hST : Disjoint S T) :
    (indicator (hS.union hT) : ConstructibleFunction X R) = indicator hS + indicator hT := by
  ext x; exact congrFun (constructibleIndicator_union_of_disjoint R hST) x
/-- Every $f \in \mathrm{CF}(X, R)$ satisfies `Topology.IsConstructibleFun`. -/
theorem isConstructibleFun (f : ConstructibleFunction X R) : IsConstructibleFun (f : X → R) :=
  mem_iff.mp f.2
/-- The finite image $\mathrm{im}(f) \subseteq R$ of $f \in \mathrm{CF}(X, R)$ as a `Finset R`. -/
noncomputable def rangeFinset (f : ConstructibleFunction X R) : Finset R :=
  (isConstructibleFun f).1.toFinset
/-- Membership in `ConstructibleFunction.rangeFinset f` characterizes values in `Set.range f`. -/
@[simp, grind =] theorem mem_rangeFinset_iff {f : ConstructibleFunction X R} {r : R} :
    r ∈ rangeFinset f ↔ r ∈ range (f : X → R) := (isConstructibleFun f).1.mem_toFinset
/-- Every singleton fiber $f^{-1}(\{r\})$ of $f \in \mathrm{CF}(X, R)$ is topologically
constructible. -/
theorem isTopConstructible_preimage_singleton (f : ConstructibleFunction X R) (r : R) :
    IsTopConstructible ((f : X → R) ⁻¹' {r}) := (isConstructibleFun f).2 r
/-- Canonical finite-image level-set decomposition:
$f = \sum_{r \in \mathrm{im}(f)} r \cdot 1_{f^{-1}(\{r\})}$. -/
theorem eq_sum_rangeFinset_indicator (f : ConstructibleFunction X R) :
    f = ∑ r ∈ rangeFinset f, r • indicator (isTopConstructible_preimage_singleton f r) := by
  classical
  ext x
  have hx : (f : X → R) x ∈ rangeFinset f := mem_rangeFinset_iff.mpr ⟨x, rfl⟩
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single ((f : X → R) x)]
  · rw [smul_apply, indicator_of_mem _ rfl, mul_one]
  · intro r _ hne
    rw [smul_apply, indicator_of_notMem _ (fun h : (f : X → R) x = r ↦ hne h.symm), mul_zero]
  · exact fun hnot ↦ absurd hx hnot
/-- Postcomposition along a ring homomorphism $\varphi \colon R \to+* R'$ induces
$\mathrm{CF}(X, R) \to+* \mathrm{CF}(X, R')$. -/
def mapRingHom (φ : R →+* R') : ConstructibleFunction X R →+* ConstructibleFunction X R' where
  toFun f := ⟨φ ∘ (f : X → R), mem_iff.mpr ((isConstructibleFun f).comp φ)⟩
  map_one' := by ext x; exact φ.map_one
  map_mul' f g := by ext x; exact φ.map_mul ((f : X → R) x) ((g : X → R) x)
  map_zero' := by ext x; exact φ.map_zero
  map_add' f g := by ext x; exact φ.map_add ((f : X → R) x) ((g : X → R) x)
/-- Pointwise evaluation of `ConstructibleFunction.mapRingHom φ f`. -/
@[simp, grind =] theorem mapRingHom_apply (φ : R →+* R') (f : ConstructibleFunction X R) (x : X) :
    ((mapRingHom φ f : ConstructibleFunction X R') : X → R') x = φ ((f : X → R) x) := by rfl
variable (R) in
/-- Contravariant pullback $\pi^* \colon \mathrm{CF}(Y, R) \to \mathrm{CF}(X, R)$ along a
continuous map $\pi \colon X \to Y$ as an $R$-algebra homomorphism. -/
def comap {π : X → Y} (hπ : Continuous π) :
    ConstructibleFunction Y R →ₐ[R] ConstructibleFunction X R where
  toFun g := ⟨(g : Y → R) ∘ π, mem_iff.mpr ((isConstructibleFun g).preimage hπ)⟩
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl
  map_zero' := by ext x; rfl
  map_add' _ _ := by ext x; rfl
  commutes' _ := by ext x; rfl
/-- Pointwise evaluation of the pullback `ConstructibleFunction.comap R hπ g`. -/
@[simp, grind =] theorem comap_apply {π : X → Y} (hπ : Continuous π) (g : ConstructibleFunction Y R)
    (x : X) : ((comap R hπ g : ConstructibleFunction X R) : X → R) x = (g : Y → R) (π x) := by rfl
/-- Contravariant identity law $(\mathrm{id}_X)^* = \mathrm{id}$. -/
@[simp] theorem comap_id :
    comap R (continuous_id : Continuous (id : X → X)) = AlgHom.id R (ConstructibleFunction X R) :=
  by ext f x; rfl
/-- Contravariant composition law $(\pi_2 \circ \pi_1)^* = \pi_1^* \circ \pi_2^*$. -/
theorem comap_comp {π₁ : X → Y} {π₂ : Y → Z} (hπ₁ : Continuous π₁) (hπ₂ : Continuous π₂) :
    comap R (hπ₂.comp hπ₁) = (comap R hπ₁).comp (comap R hπ₂) := by ext h x; rfl
/-- Pulling back a constructible indicator along $\pi \colon X \to Y$ yields
$\pi^*(1_T) = 1_{\pi^{-1}(T)}$. -/
@[simp] theorem comap_indicator {π : X → Y} (hπ : Continuous π) {T : Set Y}
    (hT : IsTopConstructible T) : comap R hπ (indicator hT) = indicator (hT.preimage hπ) := by
  ext x; exact congrFun (constructibleIndicator_comp R π T) x
/-- External Cartesian product $(f \boxtimes g)(x, y) = f(x) g(y)$ of constructible functions. -/
def boxProd (f : ConstructibleFunction X R) (g : ConstructibleFunction Y R) :
    ConstructibleFunction (X × Y) R := comap R continuous_fst f * comap R continuous_snd g
/-- Definitional unfolding of `ConstructibleFunction.boxProd` via coordinate pullbacks. -/
theorem boxProd_def (f : ConstructibleFunction X R) (g : ConstructibleFunction Y R) :
    boxProd f g = comap R continuous_fst f * comap R continuous_snd g := by rfl
/-- Pointwise evaluation of the external product `ConstructibleFunction.boxProd f g`. -/
@[simp, grind =] theorem boxProd_apply (f : ConstructibleFunction X R)
    (g : ConstructibleFunction Y R) (p : X × Y) :
    ((boxProd f g : ConstructibleFunction (X × Y) R) : X × Y → R) p =
      (f : X → R) p.1 * (g : Y → R) p.2 := by rfl
/-- Cartesian product of topologically constructible subsets is topologically constructible. -/
theorem _root_.Topology.IsTopConstructible.prod {S : Set X} {T : Set Y}
    (hS : IsTopConstructible S) (hT : IsTopConstructible T) : IsTopConstructible (S ×ˢ T) :=
  (hS.preimage continuous_fst).inter (hT.preimage continuous_snd)
/-- External product of constructible indicators: $1_S \boxtimes 1_T = 1_{S \times T}$. -/
@[simp] theorem indicator_prod {S : Set X} {T : Set Y} (hS : IsTopConstructible S)
    (hT : IsTopConstructible T) :
    boxProd (indicator hS : ConstructibleFunction X R) (indicator hT) =
      indicator (hS.prod hT) := by
  ext ⟨x, y⟩; by_cases hx : x ∈ S <;> by_cases hy : y ∈ T <;> simp [hx, hy]
end Subalgebra
end ConstructibleFunction

section RealWitnesses
/-- On $\mathbb{R}$, the half-open interval indicator $1_{[0, 1)} \colon \mathbb{R} \to \mathbb{Z}$
belongs to $\mathrm{CF}(\mathbb{R}, \mathbb{Z})$. -/
theorem isConstructibleFun_indicator_Ico_zero_one :
    constructibleIndicator ℤ (Ico (0 : ℝ) 1) ∈ ConstructibleFunction ℝ ℤ :=
  ConstructibleFunction.mem_iff.mpr
    (isConstructibleFun_constructibleIndicator ℤ isTopConstructible_Ico_zero_one.1)
/-- On $\mathbb{R}$, the rational indicator $1_{\mathbb{Q}} \colon \mathbb{R} \to \mathbb{Z}$ has
finite image $\{0, 1\}$ yet does not belong to $\mathrm{CF}(\mathbb{R}, \mathbb{Z})$. -/
theorem not_isConstructibleFun_indicator_range_ratCast :
    range (constructibleIndicator ℤ (range ((↑) : ℚ → ℝ))) = {0, 1} ∧
      constructibleIndicator ℤ (range ((↑) : ℚ → ℝ)) ∉ ConstructibleFunction ℝ ℤ := by
  refine ⟨Subset.antisymm ?_ ?_, fun hmem ↦ not_isTopConstructible_range_ratCast ?_⟩
  · rintro _ ⟨x, rfl⟩; by_cases hx : x ∈ range ((↑) : ℚ → ℝ) <;> simp [hx]
  · intro r hr; rcases mem_insert_iff.mp hr with rfl | hr1
    · obtain ⟨x, hx⟩ : (range ((↑) : ℚ → ℝ))ᶜ.Nonempty := by
        by_contra hemp; rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
        exact not_isTopConstructible_range_ratCast (hemp ▸ IsTopConstructible.univ)
      exact ⟨x, constructibleIndicator_of_notMem ℤ hx⟩
    · rw [mem_singleton_iff.mp hr1]
      exact ⟨((0 : ℚ) : ℝ), constructibleIndicator_of_mem ℤ ⟨0, rfl⟩⟩
  · have hpre : constructibleIndicator ℤ (range ((↑) : ℚ → ℝ)) ⁻¹' {(1 : ℤ)} =
        range ((↑) : ℚ → ℝ) := by ext x; by_cases hx : x ∈ range ((↑) : ℚ → ℝ) <;> simp [hx]
    exact hpre ▸ (ConstructibleFunction.mem_iff.mp hmem).2 1
/-- Positive non-vacuity witness for `Topology.IsConstructibleFun` on nontrivial carriers. -/
theorem exists_nontrivial_isConstructibleFun :
    ∃ (X R : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (_ : CommRing R) (_ : Nontrivial R)
      (f : X → R), (range f).Nontrivial ∧ IsConstructibleFun f :=
  ⟨ℝ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    constructibleIndicator ℤ (Ico (0 : ℝ) 1),
    ⟨0, ⟨1, by simp⟩, 1, ⟨0, constructibleIndicator_of_mem ℤ ⟨le_rfl, zero_lt_one⟩⟩, by decide⟩,
    ConstructibleFunction.mem_iff.mp isConstructibleFun_indicator_Ico_zero_one⟩
/-- Non-tautology witness for `Topology.IsConstructibleFun`: a finite-image non-constructible
function on $\mathbb{R}$. -/
theorem exists_nontrivial_not_isConstructibleFun :
    ∃ (X R : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (_ : CommRing R) (_ : Nontrivial R)
      (f : X → R), (range f).Finite ∧ ¬ IsConstructibleFun f :=
  ⟨ℝ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    constructibleIndicator ℤ (range ((↑) : ℚ → ℝ)),
    by rw [not_isConstructibleFun_indicator_range_ratCast.1]; exact ({0, 1} : Set ℤ).toFinite,
    fun h ↦ not_isConstructibleFun_indicator_range_ratCast.2 (ConstructibleFunction.mem_iff.mpr h)⟩
end RealWitnesses

section EulerIntegral
variable {X Y R : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CommRing R]
private noncomputable def constructibleEulerIntegralFun
    (χ : ConstructibleEulerContent X R) (f : ConstructibleFunction X R) : R :=
  ∑ r ∈ ConstructibleFunction.rangeFinset f, r * χ ((f : X → R) ⁻¹' {r})
private lemma constructibleEulerIntegralFun_indicator (χ : ConstructibleEulerContent X R)
    {S : Set X} (hS : IsTopConstructible S) :
    constructibleEulerIntegralFun χ (ConstructibleFunction.indicator hS) = χ S := by
  classical
  by_cases h01 : (1 : R) = 0
  · have : Subsingleton R := subsingleton_of_zero_eq_one h01.symm; exact Subsingleton.elim _ _
  · by_cases hSe : S = ∅
    · subst hSe
      have hr : ConstructibleFunction.rangeFinset
          (ConstructibleFunction.indicator IsTopConstructible.empty :
            ConstructibleFunction X R) ⊆ ({0} : Finset R) := by
        intro r hr; obtain ⟨x, hx⟩ := ConstructibleFunction.mem_rangeFinset_iff.mp hr
        simpa [ConstructibleFunction.indicator_def] using hx.symm
      rw [constructibleEulerIntegralFun, MeasureTheory.addContent_empty]
      exact Finset.sum_eq_zero fun r hr' ↦ by rw [Finset.mem_singleton.mp (hr hr'), zero_mul]
    · obtain ⟨x₀, hx₀⟩ := nonempty_iff_ne_empty.mpr hSe
      by_cases hSu : S = univ
      · subst hSu
        have hr : ConstructibleFunction.rangeFinset
            (ConstructibleFunction.indicator IsTopConstructible.univ :
              ConstructibleFunction X R) = ({1} : Finset R) := by
          ext r; simp only [ConstructibleFunction.mem_rangeFinset_iff, Finset.mem_singleton,
            ConstructibleFunction.indicator_def, mem_range]
          exact ⟨fun ⟨x, hx⟩ ↦ by simpa using hx.symm, fun hr1 ↦ ⟨x₀, by simpa using hr1.symm⟩⟩
        rw [constructibleEulerIntegralFun, hr, Finset.sum_singleton, one_mul]
        congr 1; ext x; simp
      · obtain ⟨x₁, hx₁⟩ : Sᶜ.Nonempty := nonempty_compl.mpr hSu
        have hr : ConstructibleFunction.rangeFinset
            (ConstructibleFunction.indicator hS : ConstructibleFunction X R) =
              ({0, 1} : Finset R) := by
          ext r; simp only [ConstructibleFunction.mem_rangeFinset_iff, Finset.mem_insert,
            Finset.mem_singleton, ConstructibleFunction.indicator_def, mem_range]
          exact ⟨fun ⟨x, hx⟩ ↦ by by_cases h : x ∈ S <;> simp [h] at hx <;> simp [hx.symm],
            fun h ↦ h.elim (fun h0 ↦ ⟨x₁, h0 ▸ constructibleIndicator_of_notMem R hx₁⟩)
              (fun h1 ↦ ⟨x₀, h1 ▸ constructibleIndicator_of_mem R hx₀⟩)⟩
        have hpre1 : ((ConstructibleFunction.indicator hS : ConstructibleFunction X R) : X → R) ⁻¹'
            {1} = S := by
          ext x; by_cases hx : x ∈ S <;> simp [ConstructibleFunction.indicator_def, hx, Ne.symm h01]
        rw [constructibleEulerIntegralFun, hr, Finset.sum_pair (Ne.symm h01), zero_mul, zero_add,
          one_mul, hpre1]
private lemma constructibleEulerIntegralFun_eq_sum_partition (χ : ConstructibleEulerContent X R)
    (f : ConstructibleFunction X R) {ι : Type*} (J : Finset ι) (P : ι → Set X)
    (hP : ∀ i ∈ J, IsTopConstructible (P i))
    (hdisj : (J : Set ι).PairwiseDisjoint P) (hcov : ⋃ i ∈ J, P i = univ)
    (val : ι → R) (hval : ∀ i ∈ J, ∀ x ∈ P i, (f : X → R) x = val i) :
    constructibleEulerIntegralFun χ f = ∑ i ∈ J, val i * χ (P i) := by
  classical
  have hC := isSetRing_constructibleSubalgebra X
  have hpart (r : R) : (f : X → R) ⁻¹' {r} = ⋃ i ∈ J.filter (fun i ↦ val i = r), P i := by
    ext x; obtain ⟨i₀, hi₀J, hxi₀⟩ := mem_iUnion₂.mp (hcov.symm ▸ mem_univ x)
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion, Finset.mem_filter]
    exact ⟨fun hfx ↦ ⟨i₀, ⟨hi₀J, (hval i₀ hi₀J x hxi₀).symm.trans hfx⟩, hxi₀⟩,
      fun ⟨i, ⟨hiJ, hvr⟩, hxi⟩ ↦ (hval i hiJ x hxi).trans hvr⟩
  have hχ (r : R) : χ ((f : X → R) ⁻¹' {r}) = ∑ i ∈ J.filter (fun i ↦ val i = r), χ (P i) := by
    rw [hpart r]
    exact MeasureTheory.addContent_biUnion_eq hC
      (fun i hi ↦ isTopConstructible_iff.mp (hP i (Finset.mem_filter.mp hi).1))
      (hdisj.subset fun i hi ↦ (Finset.mem_filter.mp hi).1)
  have hzero : ∀ i ∈ J, val i ∉ ConstructibleFunction.rangeFinset f → χ (P i) = 0 := by
    intro i hiJ hnot
    have hPe : P i = ∅ := eq_empty_iff_forall_notMem.mpr fun x hxi ↦
      hnot (ConstructibleFunction.mem_rangeFinset_iff.mpr ⟨x, hval i hiJ x hxi⟩)
    rw [hPe, MeasureTheory.addContent_empty]
  calc
    constructibleEulerIntegralFun χ f
      = ∑ r ∈ ConstructibleFunction.rangeFinset f,
          ∑ i ∈ J.filter (fun i ↦ val i = r), val i * χ (P i) := by
          rw [constructibleEulerIntegralFun]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hχ r, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    _ = ∑ i ∈ J.filter (fun i ↦ val i ∈ ConstructibleFunction.rangeFinset f), val i * χ (P i) := by
          rw [← Finset.sum_fiberwise_of_maps_to (fun _ hi ↦ (Finset.mem_filter.mp hi).2)]
          refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
          rw [Finset.filter_filter]
          exact Finset.filter_congr fun i _ ↦ ⟨fun h ↦ ⟨h ▸ hr, h⟩, fun ⟨_, h⟩ ↦ h⟩
    _ = ∑ i ∈ J, val i * χ (P i) :=
          Finset.sum_subset (Finset.filter_subset _ _) fun i hiJ hnot ↦ by
            rw [hzero i hiJ (fun hm ↦ hnot (Finset.mem_filter.mpr ⟨hiJ, hm⟩)), mul_zero]
/-- The **weighted constructible Euler integral**
$\int_X f \, d\chi = \sum_{r \in \mathrm{im}(f)} r \cdot \chi(f^{-1}(\{r\}))$ as an $R$-linear
functional $\mathrm{CF}(X, R) \toₗ[R] R$. -/
noncomputable def constructibleEulerIntegral
    (χ : ConstructibleEulerContent X R) : ConstructibleFunction X R →ₗ[R] R where
  toFun := constructibleEulerIntegralFun χ
  map_add' f g := by
    classical
    let J := ConstructibleFunction.rangeFinset f ×ˢ ConstructibleFunction.rangeFinset g
    let P (p : R × R) : Set X := (f : X → R) ⁻¹' {p.1} ∩ (g : X → R) ⁻¹' {p.2}
    have hP : ∀ p ∈ J, IsTopConstructible (P p) := fun p _ ↦
      (ConstructibleFunction.isTopConstructible_preimage_singleton f p.1).inter
        (ConstructibleFunction.isTopConstructible_preimage_singleton g p.2)
    have hdisj : (J : Set (R × R)).PairwiseDisjoint P := fun p₁ _ p₂ _ hne ↦
      Set.disjoint_left.mpr fun x ⟨h1f, h1g⟩ ⟨h2f, h2g⟩ ↦
        hne (Prod.ext (h1f.symm.trans h2f) (h1g.symm.trans h2g))
    have hcov : ⋃ p ∈ J, P p = univ := by
      ext x; simp only [mem_iUnion, Finset.mem_product, ConstructibleFunction.mem_rangeFinset_iff,
        mem_univ, iff_true, P, mem_inter_iff, mem_preimage, mem_singleton_iff, Prod.exists, J]
      exact ⟨(f : X → R) x, (g : X → R) x, ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, rfl, rfl⟩
    rw [constructibleEulerIntegralFun_eq_sum_partition χ (f + g) J P hP hdisj hcov
          (fun p ↦ p.1 + p.2) (fun p _ x hx ↦ by rw [ConstructibleFunction.add_apply, hx.1, hx.2]),
        constructibleEulerIntegralFun_eq_sum_partition χ f J P hP hdisj hcov
          (fun p ↦ p.1) (fun p _ x hx ↦ hx.1),
        constructibleEulerIntegralFun_eq_sum_partition χ g J P hP hdisj hcov
          (fun p ↦ p.2) (fun p _ x hx ↦ hx.2), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ add_mul p.1 p.2 (χ (P p))
  map_smul' c f := by
    classical
    let J := ConstructibleFunction.rangeFinset f
    let P (r : R) : Set X := (f : X → R) ⁻¹' {r}
    have hP : ∀ r ∈ J, IsTopConstructible (P r) :=
      fun r _ ↦ ConstructibleFunction.isTopConstructible_preimage_singleton f r
    have hdisj : (J : Set R).PairwiseDisjoint P := fun r₁ _ r₂ _ hne ↦
      Set.disjoint_left.mpr fun x h1 h2 ↦ hne (h1.symm.trans h2)
    have hcov : ⋃ r ∈ J, P r = univ := by
      ext x; simp only [mem_iUnion, ConstructibleFunction.mem_rangeFinset_iff, mem_univ, iff_true,
        P, mem_preimage, mem_singleton_iff, J]
      exact ⟨(f : X → R) x, ⟨x, rfl⟩, rfl⟩
    rw [RingHom.id_apply,
        constructibleEulerIntegralFun_eq_sum_partition χ (c • f) J P hP hdisj hcov
          (fun r ↦ c * r) (fun r _ x hx ↦ by rw [ConstructibleFunction.smul_apply, hx]),
        constructibleEulerIntegralFun_eq_sum_partition χ f J P hP hdisj hcov
          (fun r ↦ r) (fun r _ x hx ↦ hx), smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ mul_assoc c r (χ (P r))
/-- Explicit finite-image sum formula for `Topology.constructibleEulerIntegral`. -/
theorem constructibleEulerIntegral_def (χ : ConstructibleEulerContent X R)
    (f : ConstructibleFunction X R) :
    constructibleEulerIntegral χ f =
      ∑ r ∈ ConstructibleFunction.rangeFinset f, r * χ ((f : X → R) ⁻¹' {r}) := by rfl
/-- Evaluating the constructible Euler integral on $1_S$ recovers $\chi(S)$. -/
@[simp, grind =] theorem constructibleEulerIntegral_indicator (χ : ConstructibleEulerContent X R)
    {S : Set X} (hS : IsTopConstructible S) :
    constructibleEulerIntegral χ (ConstructibleFunction.indicator hS) = χ S :=
  constructibleEulerIntegralFun_indicator χ hS
/-- Linearity of `Topology.constructibleEulerIntegral` on finite linear combinations of indicators.
-/
theorem constructibleEulerIntegral_sum_smul_indicator {ι : Type*}
    (χ : ConstructibleEulerContent X R) (I : Finset ι) (c : ι → R) (S : ι → Set X)
    (hS : ∀ i : ι, IsTopConstructible (S i)) :
    constructibleEulerIntegral χ
        (∑ i ∈ I, c i • ConstructibleFunction.indicator (hS i) : ConstructibleFunction X R) =
      ∑ i ∈ I, c i * χ (S i) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, constructibleEulerIntegral_indicator, smul_eq_mul]
/-- **Uniqueness of the constructible Euler integral**: any $R$-linear functional
$L \colon \mathrm{CF}(X, R) \toₗ[R] R$ agreeing with $\chi$ on all constructible indicators equals
`Topology.constructibleEulerIntegral χ`. -/
theorem eq_constructibleEulerIntegral (χ : ConstructibleEulerContent X R)
    (L : ConstructibleFunction X R →ₗ[R] R)
    (hL : ∀ (S : Set X) (hS : IsTopConstructible S),
      L (ConstructibleFunction.indicator hS) = χ S) :
    L = constructibleEulerIntegral χ := by
  ext f; rw [ConstructibleFunction.eq_sum_rangeFinset_indicator f, map_sum, map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [map_smul, map_smul, hL, constructibleEulerIntegral_indicator]
/-- **External product multiplicativity (Fubini identity)**: if $\chi_{X \times Y}(S \times T) =
\chi_X(S) \cdot \chi_Y(T)$ for all $S \in \mathcal{C}(X)$ and $T \in \mathcal{C}(Y)$, then
$\int_{X \times Y} (f \boxtimes g) \, d\chi_{X \times Y} =
(\int_X f \, d\chi_X) \cdot (\int_Y g \, d\chi_Y)$. -/
theorem constructibleEulerIntegral_boxProd (χX : ConstructibleEulerContent X R)
    (χY : ConstructibleEulerContent Y R) (χXY : ConstructibleEulerContent (X × Y) R)
    (hprod : ∀ ⦃S : Set X⦄ ⦃T : Set Y⦄,
      IsTopConstructible S → IsTopConstructible T → χXY (S ×ˢ T) = χX S * χY T)
    (f : ConstructibleFunction X R) (g : ConstructibleFunction Y R) :
    constructibleEulerIntegral χXY (ConstructibleFunction.boxProd f g) =
      constructibleEulerIntegral χX f * constructibleEulerIntegral χY g := by
  have hbox : ConstructibleFunction.boxProd f g =
      ∑ a ∈ ConstructibleFunction.rangeFinset f,
        ∑ b ∈ ConstructibleFunction.rangeFinset g,
          (a * b) • ConstructibleFunction.indicator
            ((ConstructibleFunction.isTopConstructible_preimage_singleton f a).prod
              (ConstructibleFunction.isTopConstructible_preimage_singleton g b)) := by
    conv_lhs =>
      rw [ConstructibleFunction.eq_sum_rangeFinset_indicator f,
        ConstructibleFunction.eq_sum_rangeFinset_indicator g, ConstructibleFunction.boxProd_def]
    rw [map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [map_smul, map_smul, smul_mul_smul_comm, ← ConstructibleFunction.boxProd_def,
        ConstructibleFunction.indicator_prod]
  rw [hbox, map_sum]
  conv_rhs =>
    rw [ConstructibleFunction.eq_sum_rangeFinset_indicator f,
      ConstructibleFunction.eq_sum_rangeFinset_indicator g, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    constructibleEulerIntegral_indicator, constructibleEulerIntegral_indicator,
    constructibleEulerIntegral_indicator,
    hprod (ConstructibleFunction.isTopConstructible_preimage_singleton f a)
      (ConstructibleFunction.isTopConstructible_preimage_singleton g b)]
  ring
/-- **Fiberwise constructible pushforward** $\pi_* \colon \mathrm{CF}(X, R) \toₗ[R]
\mathrm{CF}(Y, R)$ along a continuous map $\pi \colon X \to Y$ with constructible singletons in $Y$
and constructible fiberwise Euler functions $y \mapsto \chi(S \cap \pi^{-1}(\{y\}))$. -/
noncomputable def ConstructibleFunction.pushforward (χ : ConstructibleEulerContent X R)
    {π : X → Y} (hπ : Continuous π) (hsing : ∀ y : Y, IsTopConstructible ({y} : Set Y))
    (hfib : ∀ ⦃S : Set X⦄, IsTopConstructible S →
      IsConstructibleFun (fun y : Y ↦ χ (S ∩ π ⁻¹' {y}))) :
    ConstructibleFunction X R →ₗ[R] ConstructibleFunction Y R where
  toFun f :=
    ⟨fun y ↦ constructibleEulerIntegral χ
        (f * ConstructibleFunction.indicator ((hsing y).preimage hπ)), by
      let g : ConstructibleFunction Y R :=
        ∑ r ∈ ConstructibleFunction.rangeFinset f,
          r • ⟨fun y ↦ χ (((f : X → R) ⁻¹' {r}) ∩ π ⁻¹' {y}),
            ConstructibleFunction.mem_iff.mpr
              (hfib (ConstructibleFunction.isTopConstructible_preimage_singleton f r))⟩
      have heq : (fun y ↦ constructibleEulerIntegral χ
          (f * ConstructibleFunction.indicator ((hsing y).preimage hπ))) = (g : Y → R) := by
        funext y; conv_lhs => rw [ConstructibleFunction.eq_sum_rangeFinset_indicator f]
        rw [Finset.sum_mul, map_sum]; dsimp only [g]
        rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun r _ ↦ by
          rw [smul_mul_assoc, map_smul, ← ConstructibleFunction.indicator_inter,
            constructibleEulerIntegral_indicator, smul_eq_mul, ConstructibleFunction.smul_apply]
      exact heq ▸ g.2⟩
  map_add' f₁ f₂ := by
    ext y
    change constructibleEulerIntegral χ ((f₁ + f₂) * _) =
      constructibleEulerIntegral χ (f₁ * _) + constructibleEulerIntegral χ (f₂ * _)
    rw [add_mul, map_add]
  map_smul' c f := by
    ext y
    change constructibleEulerIntegral χ ((c • f) * _) =
      c * constructibleEulerIntegral χ (f * _)
    rw [smul_mul_assoc, map_smul, smul_eq_mul]
/-- Pointwise fiber-integral evaluation of `ConstructibleFunction.pushforward`. -/
@[simp, grind =] theorem ConstructibleFunction.pushforward_apply (χ : ConstructibleEulerContent X R)
    {π : X → Y} (hπ : Continuous π) (hsing : ∀ y : Y, IsTopConstructible ({y} : Set Y))
    (hfib : ∀ ⦃S : Set X⦄, IsTopConstructible S →
      IsConstructibleFun (fun y : Y ↦ χ (S ∩ π ⁻¹' {y})))
    (f : ConstructibleFunction X R) (y : Y) :
    ((ConstructibleFunction.pushforward χ hπ hsing hfib f : ConstructibleFunction Y R) : Y → R) y =
      constructibleEulerIntegral χ
        (f * ConstructibleFunction.indicator ((hsing y).preimage hπ)) := by rfl
/-- Evaluating `ConstructibleFunction.pushforward` on $1_S$ gives $y \mapsto \chi(S \cap
\pi^{-1}(\{y\}))$. -/
theorem ConstructibleFunction.pushforward_indicator (χ : ConstructibleEulerContent X R)
    {π : X → Y} (hπ : Continuous π) (hsing : ∀ y : Y, IsTopConstructible ({y} : Set Y))
    (hfib : ∀ ⦃S : Set X⦄, IsTopConstructible S →
      IsConstructibleFun (fun y : Y ↦ χ (S ∩ π ⁻¹' {y})))
    {S : Set X} (hS : IsTopConstructible S) (y : Y) :
    ((ConstructibleFunction.pushforward χ hπ hsing hfib (ConstructibleFunction.indicator hS) :
        ConstructibleFunction Y R) : Y → R) y = χ (S ∩ π ⁻¹' {y}) := by
  rw [ConstructibleFunction.pushforward_apply, ← ConstructibleFunction.indicator_inter,
    constructibleEulerIntegral_indicator]
/-- **Projection formula** for fiberwise constructible pushforward:
$\pi_*(f \cdot \pi^* g) = (\pi_* f) \cdot g$. -/
theorem ConstructibleFunction.pushforward_mul_comap (χ : ConstructibleEulerContent X R)
    {π : X → Y} (hπ : Continuous π) (hsing : ∀ y : Y, IsTopConstructible ({y} : Set Y))
    (hfib : ∀ ⦃S : Set X⦄, IsTopConstructible S →
      IsConstructibleFun (fun y : Y ↦ χ (S ∩ π ⁻¹' {y})))
    (f : ConstructibleFunction X R) (g : ConstructibleFunction Y R) :
    ConstructibleFunction.pushforward χ hπ hsing hfib
        (f * ConstructibleFunction.comap R hπ g) =
      ConstructibleFunction.pushforward χ hπ hsing hfib f * g := by
  ext y
  rw [ConstructibleFunction.pushforward_apply, ConstructibleFunction.mul_apply,
    ConstructibleFunction.pushforward_apply]
  have hpt : (f * ConstructibleFunction.comap R hπ g) *
        ConstructibleFunction.indicator ((hsing y).preimage hπ) =
      (g : Y → R) y • (f * ConstructibleFunction.indicator ((hsing y).preimage hπ)) := by
    ext x; by_cases hx : π x = y
    · have hmem : x ∈ π ⁻¹' ({y} : Set Y) := hx; simp [hmem, hx, mul_left_comm, mul_comm]
    · have hnot : x ∉ π ⁻¹' ({y} : Set Y) := hx; simp [hnot]
  rw [hpt, map_smul, smul_eq_mul, mul_comm]
/-- **Fubini pushforward identity**: whenever $\chi(S) = \int_Y \phi_S \, d\chi_Y$ for all
$S \in \mathcal{C}(X)$, $\int_Y (\pi_* f) \, d\chi_Y = \int_X f \, d\chi$. -/
theorem constructibleEulerIntegral_pushforward (χ : ConstructibleEulerContent X R)
    (χY : ConstructibleEulerContent Y R) {π : X → Y} (hπ : Continuous π)
    (hsing : ∀ y : Y, IsTopConstructible ({y} : Set Y))
    (hfib : ∀ ⦃S : Set X⦄, IsTopConstructible S →
      IsConstructibleFun (fun y : Y ↦ χ (S ∩ π ⁻¹' {y})))
    (hFubini : ∀ (S : Set X) (hS : IsTopConstructible S),
      χ S = constructibleEulerIntegral χY
        ⟨fun y ↦ χ (S ∩ π ⁻¹' {y}), ConstructibleFunction.mem_iff.mpr (hfib hS)⟩)
    (f : ConstructibleFunction X R) :
    constructibleEulerIntegral χY (ConstructibleFunction.pushforward χ hπ hsing hfib f) =
      constructibleEulerIntegral χ f := by
  have heq := eq_constructibleEulerIntegral χ
    ((constructibleEulerIntegral χY).comp (ConstructibleFunction.pushforward χ hπ hsing hfib))
    fun S hS ↦ by
      rw [LinearMap.comp_apply, hFubini S hS]
      congr 1; ext y; exact ConstructibleFunction.pushforward_indicator χ hπ hsing hfib hS y
  exact LinearMap.congr_fun heq f
end EulerIntegral

section BehrendVirtualCount
variable {M : Type*} [TopologicalSpace M]
/-- The **Behrend-weighted virtual Donaldson--Thomas invariant**
$\tilde{\chi}(M, \nu; \chi) = \int_M \nu \, d\chi \in \mathbb{Z}$ of $M$ with integer Euler content
$\chi$ and constructible weight $\nu \in \mathrm{CF}(M, \mathbb{Z})$. -/
noncomputable def behrendVirtualCount (χ : ConstructibleEulerContent M ℤ)
    (ν : ConstructibleFunction M ℤ) : ℤ := constructibleEulerIntegral χ ν
/-- Definitional unfolding of `Topology.behrendVirtualCount` as `constructibleEulerIntegral`. -/
theorem behrendVirtualCount_def (χ : ConstructibleEulerContent M ℤ)
    (ν : ConstructibleFunction M ℤ) : behrendVirtualCount χ ν = constructibleEulerIntegral χ ν :=
  by rfl
/-- Finite-image level-set sum expansion for `Topology.behrendVirtualCount`. -/
theorem behrendVirtualCount_apply (χ : ConstructibleEulerContent M ℤ)
    (ν : ConstructibleFunction M ℤ) :
    behrendVirtualCount χ ν =
      ∑ m ∈ ConstructibleFunction.rangeFinset ν, m * χ ((ν : M → ℤ) ⁻¹' {m}) := by rfl
/-- **Smooth-variety specialization**: for constant smooth Behrend weight $\nu = (-1)^d \cdot 1_M$,
$\tilde{\chi}(M, \nu; \chi) = (-1)^d \chi(M)$. -/
theorem behrendVirtualCount_const_smooth (χ : ConstructibleEulerContent M ℤ) (d : ℕ) :
    behrendVirtualCount χ
        ((-1 : ℤ) ^ d • ConstructibleFunction.indicator IsTopConstructible.univ) =
      (-1 : ℤ) ^ d * χ univ := by
  rw [behrendVirtualCount_def, map_smul, constructibleEulerIntegral_indicator, smul_eq_mul]
/-- **Open--closed virtual excision**: for $U \in \mathcal{C}(M)$ and $Z = M \setminus U$, the
Behrend virtual count splits additively across $U$ and $Z$. -/
theorem behrendVirtualCount_excision (χ : ConstructibleEulerContent M ℤ)
    (ν : ConstructibleFunction M ℤ) {U : Set M} (hU : IsTopConstructible U) :
    behrendVirtualCount χ ν =
      constructibleEulerIntegral χ (ν * ConstructibleFunction.indicator hU) +
        constructibleEulerIntegral χ (ν * ConstructibleFunction.indicator hU.compl) := by
  rw [behrendVirtualCount_def, ← map_add, ← mul_add,
    ConstructibleFunction.indicator_compl hU, add_sub_cancel, mul_one]
/-- **Torus fixed-locus virtual localization**: if $M^T \in \mathcal{C}(M)$ and
$\chi(\nu^{-1}(\{m\}) \setminus M^T) = 0$ for every $m \in \mathrm{im}(\nu)$, then
$\tilde{\chi}(M, \nu; \chi) = \int_M (\nu \cdot 1_{M^T}) \, d\chi$. -/
theorem behrendVirtualCount_eq_fixedLocus (χ : ConstructibleEulerContent M ℤ)
    (ν : ConstructibleFunction M ℤ) {MT : Set M} (hMT : IsTopConstructible MT)
    (hfree : ∀ m ∈ ConstructibleFunction.rangeFinset ν, χ ((ν : M → ℤ) ⁻¹' {m} \ MT) = 0) :
    behrendVirtualCount χ ν =
      constructibleEulerIntegral χ (ν * ConstructibleFunction.indicator hMT) := by
  rw [behrendVirtualCount_excision χ ν hMT]
  suffices hzero : constructibleEulerIntegral χ
      (ν * ConstructibleFunction.indicator hMT.compl) = 0 by omega
  have hexp : ν * ConstructibleFunction.indicator hMT.compl =
      ∑ m ∈ ConstructibleFunction.rangeFinset ν,
        m • ConstructibleFunction.indicator
          ((ConstructibleFunction.isTopConstructible_preimage_singleton ν m).sdiff hMT) := by
    conv_lhs => rw [ConstructibleFunction.eq_sum_rangeFinset_indicator ν]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [smul_mul_assoc, ← ConstructibleFunction.indicator_inter]; rfl
  rw [hexp, map_sum]
  exact Finset.sum_eq_zero fun m hm ↦ by
    rw [map_smul, constructibleEulerIntegral_indicator, hfree m hm, smul_zero]
/-- Nontrivial global witness for `Topology.behrendVirtualCount` on `Fin 2`. -/
theorem exists_nontrivial_behrendVirtualCount :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : Nontrivial M)
      (χ : ConstructibleEulerContent M ℤ) (ν : ConstructibleFunction M ℤ),
      behrendVirtualCount χ ν ≠ 0 := by
  let _ : TopologicalSpace (Fin 2) := ⊥
  let χ : ConstructibleEulerContent (Fin 2) ℤ :=
    MeasureTheory.IsSetRing.addContent_of_union
      (fun S : Set (Fin 2) ↦ (S.toFinite.toFinset.card : ℤ))
      (isSetRing_constructibleSubalgebra (Fin 2)) (by simp)
      (fun {S T} _ _ hdisj ↦ by
        classical
        have hfin : (S ∪ T).toFinite.toFinset = S.toFinite.toFinset ∪ T.toFinite.toFinset := by
          ext x; simp
        have hd : Disjoint S.toFinite.toFinset T.toFinite.toFinset :=
          Finset.disjoint_left.mpr fun x hxS hxT ↦
            Set.disjoint_left.mp hdisj (S.toFinite.mem_toFinset.mp hxS)
              (T.toFinite.mem_toFinset.mp hxT)
        rw [hfin, Finset.card_union_of_disjoint hd, Nat.cast_add])
  refine ⟨Fin 2, ⊥, inferInstance, χ,
    (3 : ℤ) • ConstructibleFunction.indicator IsTopConstructible.univ, ?_⟩
  rw [behrendVirtualCount_def, map_smul, constructibleEulerIntegral_indicator, smul_eq_mul]
  change (3 : ℤ) * ((univ : Set (Fin 2)).toFinite.toFinset.card : ℤ) ≠ 0
  have hcard : (univ : Set (Fin 2)).toFinite.toFinset.card = 2 := by
    have heq : (univ : Set (Fin 2)).toFinite.toFinset = Finset.univ := by ext x; simp
    rw [heq]; decide
  rw [hcard]; decide
end BehrendVirtualCount

end Topology

namespace MvPowerSeries
section BehrendMilnor
variable {σ σ₁ σ₂ k : Type*} [Field k]
/-- For $W \in k\llbracket \sigma \rrbracket$ over a field $k$, $\mu(W) = 0 \iff J(W) = \top$. -/
theorem milnorNumber_eq_zero_iff_jacobianIdeal_eq_top (W : MvPowerSeries σ k) :
    milnorNumber W = 0 ↔ jacobianIdeal W = ⊤ := by
  rw [milnorNumber_def, Module.length_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun htop ↦ ⟨fun x y ↦ ?_⟩⟩
  · rw [Ideal.eq_top_iff_one]
    exact (RingTheory.mkMilnor_eq_zero_iff (D := MvPowerSeries.pderiv (R := k))).mp
      (Subsingleton.elim (mkMilnor W 1) 0)
  · obtain ⟨a, rfl⟩ := RingTheory.mkMilnor_surjective (MvPowerSeries.pderiv (R := k)) W x
    obtain ⟨b, rfl⟩ := RingTheory.mkMilnor_surjective (MvPowerSeries.pderiv (R := k)) W y
    refine (RingTheory.mkMilnor_eq_iff (D := MvPowerSeries.pderiv (R := k))).mpr ?_
    change a - b ∈ jacobianIdeal W; exact htop ▸ Submodule.mem_top
/-- The origin is a critical germ of $W \in k\llbracket \sigma \rrbracket$ ($J(W) \subseteq
\mathfrak{m}_\sigma$) if and only if $\mu(W) \ge 1$. -/
theorem one_le_milnorNumber_iff_jacobianIdeal_le_maximalIdeal (W : MvPowerSeries σ k) :
    1 ≤ milnorNumber W ↔ jacobianIdeal W ≤ IsLocalRing.maximalIdeal (MvPowerSeries σ k) := by
  rw [Order.one_le_iff_ne_zero, ne_eq, milnorNumber_eq_zero_iff_jacobianIdeal_eq_top]
  exact ⟨IsLocalRing.le_maximalIdeal, fun hle htop ↦
    (IsLocalRing.maximalIdeal.isMaximal (MvPowerSeries σ k)).ne_top (top_unique (htop ▸ hle))⟩
/-- The **algebraic Milnor fiber Euler characteristic** $\chi_{\mathrm{Mil}}(W) \in \mathbb{Z}$ of
$W \in k\llbracket \sigma \rrbracket$ with $\mu(W) < \infty$ ($0$ when $\mu(W) = 0$ and
$1 - (-1)^{|\sigma|} \bar{\mu}(W)$ when $1 \le \mu(W) < \infty$). -/
noncomputable def milnorFiberEulerChar (W : MvPowerSeries σ k)
    (hW : HasFiniteMilnorNumber W) : ℤ :=
  if milnorNumber W = 0 then 0
  else 1 - (-1 : ℤ) ^ Nat.card σ * ((milnorNumber W).lift ((hasFiniteMilnorNumber_def W).mp hW) : ℤ)
/-- Definitional unfolding of `MvPowerSeries.milnorFiberEulerChar`. -/
theorem milnorFiberEulerChar_def (W : MvPowerSeries σ k) (hW : HasFiniteMilnorNumber W) :
    milnorFiberEulerChar W hW = if milnorNumber W = 0 then 0
      else 1 - (-1 : ℤ) ^ Nat.card σ *
        ((milnorNumber W).lift ((hasFiniteMilnorNumber_def W).mp hW) : ℤ) := by rfl
/-- At a non-critical germ ($\mu(W) = 0$), $\chi_{\mathrm{Mil}}(W) = 0$. -/
theorem milnorFiberEulerChar_of_milnorNumber_eq_zero {W : MvPowerSeries σ k}
    (hW : HasFiniteMilnorNumber W) (h0 : milnorNumber W = 0) :
    milnorFiberEulerChar W hW = 0 := by simp [milnorFiberEulerChar, h0]
/-- At an isolated critical germ ($1 \le \mu(W) < \infty$),
$\chi_{\mathrm{Mil}}(W) = 1 - (-1)^{|\sigma|} \bar{\mu}(W)$. -/
theorem milnorFiberEulerChar_of_one_le_milnorNumber {W : MvPowerSeries σ k}
    (hW : HasFiniteMilnorNumber W) (h1 : 1 ≤ milnorNumber W) :
    milnorFiberEulerChar W hW =
      1 - (-1 : ℤ) ^ Nat.card σ * ((milnorNumber W).toNat : ℤ) := by
  have hne0 : milnorNumber W ≠ 0 := Order.one_le_iff_ne_zero.mp h1
  simp [milnorFiberEulerChar, hne0, ENat.lift_eq_toNat_of_lt_top]
/-- The **local Behrend critical weight**
$\nu_{\mathrm{crit}}(W) = (-1)^{|\sigma|}(1 - \chi_{\mathrm{Mil}}(W)) \in \mathbb{Z}$ of $W \in
k\llbracket \sigma \rrbracket$ with $\mu(W) < \infty$. -/
noncomputable def behrendCritWeight (W : MvPowerSeries σ k)
    (hW : HasFiniteMilnorNumber W) : ℤ :=
  (-1 : ℤ) ^ Nat.card σ * (1 - milnorFiberEulerChar W hW)
/-- Definitional unfolding of `MvPowerSeries.behrendCritWeight`. -/
theorem behrendCritWeight_def (W : MvPowerSeries σ k)
    (hW : HasFiniteMilnorNumber W) :
    behrendCritWeight W hW = (-1 : ℤ) ^ Nat.card σ * (1 - milnorFiberEulerChar W hW) := by rfl
/-- The **$d$-stabilized Behrend weight** $(-1)^d \nu_{\mathrm{crit}}(W) \in \mathbb{Z}$ of a
smooth $d$-dimensional component transversely stabilized by $W$. -/
noncomputable def stabilizedBehrendWeight (d : ℕ) (W : MvPowerSeries σ k)
    (hW : HasFiniteMilnorNumber W) : ℤ := (-1 : ℤ) ^ d * behrendCritWeight W hW
/-- Definitional unfolding of `MvPowerSeries.stabilizedBehrendWeight`. -/
theorem stabilizedBehrendWeight_def (d : ℕ) (W : MvPowerSeries σ k)
    (hW : HasFiniteMilnorNumber W) :
    stabilizedBehrendWeight d W hW = (-1 : ℤ) ^ d * behrendCritWeight W hW := by rfl
/-- Extended Behrend weight $\nu_{\mathrm{crit}}(0) = (-1)^{|\sigma|}$ of the zero potential on a
smooth ambient germ of dimension $|\sigma|$. -/
noncomputable def behrendZeroWeight (σ : Type*) : ℤ := (-1 : ℤ) ^ Nat.card σ
/-- Definitional unfolding of `MvPowerSeries.behrendZeroWeight`. -/
theorem behrendZeroWeight_def (σ : Type*) :
    behrendZeroWeight σ = (-1 : ℤ) ^ Nat.card σ := by rfl
/-- **Dimension-independent Milnor positivity**: when $1 \le \mu(W) < \infty$, the ambient parity
sign $(-1)^{|\sigma|}$ cancels so $\nu_{\mathrm{crit}}(W) = \bar{\mu}(W) \ge 1$. -/
theorem behrendCritWeight_eq_toNat_of_one_le {W : MvPowerSeries σ k}
    (hW : HasFiniteMilnorNumber W) (h1 : 1 ≤ milnorNumber W) :
    behrendCritWeight W hW = ((milnorNumber W).toNat : ℤ) ∧ 1 ≤ behrendCritWeight W hW := by
  have hχ := milnorFiberEulerChar_of_one_le_milnorNumber hW h1
  have hval : behrendCritWeight W hW = ((milnorNumber W).toNat : ℤ) := by
    rw [behrendCritWeight_def, hχ, sub_sub_cancel, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
      one_pow, one_mul]
  have hpos : 0 < (milnorNumber W).toNat :=
    ENat.toNat_pos (Order.one_le_iff_ne_zero.mp h1) ((hasFiniteMilnorNumber_def W).mp hW).ne
  exact ⟨hval, by omega⟩
/-- Every Brieskorn--Pham series $W_a = \sum_{i \in \sigma} X_i^{a_i}$ with $(a_i : k) \neq 0$ has
finite Milnor number. -/
theorem hasFiniteMilnorNumber_brieskornPham {σ : Type*} [Fintype σ] {a : σ → ℕ}
    (ha₀ : ∀ i, (a i : k) ≠ 0) : HasFiniteMilnorNumber (brieskornPham a : MvPowerSeries σ k) := by
  rw [hasFiniteMilnorNumber_def, milnorNumber_brieskornPham a ha₀, ← Nat.cast_prod]
  exact ENat.natCast_lt_top _
/-- Every Brieskorn--Pham series $W_a = \sum_{i \in \sigma} X_i^{a_i}$ with $a_i \ge 2$ and
$(a_i : k) \neq 0$ satisfies $1 \le \mu(W_a)$. -/
theorem one_le_milnorNumber_brieskornPham {σ : Type*} [Fintype σ] {a : σ → ℕ}
    (ha₂ : ∀ i, 2 ≤ a i) (ha₀ : ∀ i, (a i : k) ≠ 0) :
    1 ≤ milnorNumber (brieskornPham a : MvPowerSeries σ k) := by
  rw [milnorNumber_brieskornPham a ha₀, ← Nat.cast_prod]
  exact Nat.one_le_cast.mpr (Finset.one_le_prod fun i _ ↦ by have := ha₂ i; omega)
/-- **Brieskorn--Pham Behrend weight**: for $a_i \ge 2$ and $(a_i : k) \neq 0$,
$\nu_{\mathrm{crit}}(\sum_{i \in \sigma} X_i^{a_i}) = \prod_{i \in \sigma} (a_i - 1)$. -/
theorem behrendCritWeight_brieskornPham {σ : Type*} [Fintype σ] (a : σ → ℕ)
    (ha₂ : ∀ i, 2 ≤ a i) (ha₀ : ∀ i, (a i : k) ≠ 0) :
    behrendCritWeight (brieskornPham a : MvPowerSeries σ k)
      (hasFiniteMilnorNumber_brieskornPham ha₀) = ∏ i : σ, ((a i : ℤ) - 1) := by
  rw [(behrendCritWeight_eq_toNat_of_one_le (hasFiniteMilnorNumber_brieskornPham ha₀)
    (one_le_milnorNumber_brieskornPham ha₂ ha₀)).1,
    milnorNumber_brieskornPham a ha₀, ← Nat.cast_prod, ENat.toNat_natCast, Nat.cast_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by have := ha₂ i; omega
/-- **Morse quadric Behrend weight**: when $(2 : k) \neq 0$, $\nu_{\mathrm{crit}}(\sum_i X_i^2) = 1$
in every dimension $|\sigma|$. -/
theorem behrendCritWeight_morseQuadric {σ : Type*} [Fintype σ] (h2 : (2 : k) ≠ 0) :
    behrendCritWeight (brieskornPham (Function.const σ 2) : MvPowerSeries σ k)
      (hasFiniteMilnorNumber_brieskornPham (Function.const σ h2)) = 1 := by
  rw [behrendCritWeight_brieskornPham (Function.const σ 2) (fun _ ↦ le_rfl) (Function.const σ h2)]
  simp
/-- **Morse stabilization**: transversely stabilizing a smooth $d$-dimensional germ by
$\sum_i X_i^2$ ($(2 : k) \neq 0$) yields $d$-stabilized Behrend weight $(-1)^d$. -/
theorem stabilizedBehrendWeight_morseQuadric {σ : Type*} [Fintype σ] (d : ℕ) (h2 : (2 : k) ≠ 0) :
    stabilizedBehrendWeight d (brieskornPham (Function.const σ 2) : MvPowerSeries σ k)
      (hasFiniteMilnorNumber_brieskornPham (Function.const σ h2)) = (-1 : ℤ) ^ d := by
  rw [stabilizedBehrendWeight_def, behrendCritWeight_morseQuadric h2, mul_one]
/-- Joining critical germs ($1 \le \mu(W_1), \mu(W_2) < \infty$) preserves
$1 \le \mu(W_1 \boxplus W_2)$. -/
theorem one_le_milnorNumber_sebastianiThomJoin [Finite σ₁] [Finite σ₂]
    {W₁ : MvPowerSeries σ₁ k} {W₂ : MvPowerSeries σ₂ k}
    (hW₁ : HasFiniteMilnorNumber W₁) (hW₂ : HasFiniteMilnorNumber W₂)
    (h₁ : 1 ≤ milnorNumber W₁) (h₂ : 1 ≤ milnorNumber W₂) :
    1 ≤ milnorNumber (sebastianiThomJoin W₁ W₂) := by
  rw [milnorNumber_sebastianiThomJoin hW₁ hW₂]; simpa using mul_le_mul' h₁ h₂
/-- **Sebastiani--Thom multiplicativity of reduced Milnor Euler characteristics**:
$1 - \chi_{\mathrm{Mil}}(W_1 \boxplus W_2) =
(1 - \chi_{\mathrm{Mil}}(W_1)) \cdot (1 - \chi_{\mathrm{Mil}}(W_2))$. -/
theorem one_sub_milnorFiberEulerChar_sebastianiThomJoin [Finite σ₁] [Finite σ₂]
    {W₁ : MvPowerSeries σ₁ k} {W₂ : MvPowerSeries σ₂ k}
    (hW₁ : HasFiniteMilnorNumber W₁) (hW₂ : HasFiniteMilnorNumber W₂)
    (h₁ : 1 ≤ milnorNumber W₁) (h₂ : 1 ≤ milnorNumber W₂) :
    1 - milnorFiberEulerChar (sebastianiThomJoin W₁ W₂)
        (hasFiniteMilnorNumber_sebastianiThomJoin hW₁ hW₂) =
      (1 - milnorFiberEulerChar W₁ hW₁) * (1 - milnorFiberEulerChar W₂ hW₂) := by
  have h12 := one_le_milnorNumber_sebastianiThomJoin hW₁ hW₂ h₁ h₂
  rw [milnorFiberEulerChar_of_one_le_milnorNumber
        (hasFiniteMilnorNumber_sebastianiThomJoin hW₁ hW₂) h12,
      milnorFiberEulerChar_of_one_le_milnorNumber hW₁ h₁,
      milnorFiberEulerChar_of_one_le_milnorNumber hW₂ h₂,
      sub_sub_cancel, sub_sub_cancel, sub_sub_cancel,
      milnorNumber_sebastianiThomJoin hW₁ hW₂, ENat.toNat_mul, Nat.cast_mul, Nat.card_sum, pow_add]
  ring
/-- **Sebastiani--Thom multiplicativity of Behrend critical weights**:
$\nu_{\mathrm{crit}}(W_1 \boxplus W_2) = \nu_{\mathrm{crit}}(W_1) \cdot \nu_{\mathrm{crit}}(W_2)$.
-/
theorem behrendCritWeight_sebastianiThomJoin [Finite σ₁] [Finite σ₂]
    {W₁ : MvPowerSeries σ₁ k} {W₂ : MvPowerSeries σ₂ k}
    (hW₁ : HasFiniteMilnorNumber W₁) (hW₂ : HasFiniteMilnorNumber W₂)
    (h₁ : 1 ≤ milnorNumber W₁) (h₂ : 1 ≤ milnorNumber W₂) :
    behrendCritWeight (sebastianiThomJoin W₁ W₂)
        (hasFiniteMilnorNumber_sebastianiThomJoin hW₁ hW₂) =
      behrendCritWeight W₁ hW₁ * behrendCritWeight W₂ hW₂ := by
  have h12 := one_le_milnorNumber_sebastianiThomJoin hW₁ hW₂ h₁ h₂
  rw [(behrendCritWeight_eq_toNat_of_one_le
        (hasFiniteMilnorNumber_sebastianiThomJoin hW₁ hW₂) h12).1,
      (behrendCritWeight_eq_toNat_of_one_le hW₁ h₁).1,
      (behrendCritWeight_eq_toNat_of_one_le hW₂ h₂).1,
      milnorNumber_sebastianiThomJoin hW₁ hW₂, ENat.toNat_mul, Nat.cast_mul]
/-- Concrete Brieskorn--Pham witness over $\mathbb{Q}$: $W(x, y) = x^3 + y^4 \in
\mathbb{Q}\llbracket x, y \rrbracket$ has nontrivial Milnor algebra and
$\nu_{\mathrm{crit}}(x^3 + y^4) = 6$. -/
theorem exists_brieskornPham_behrendCritWeight_six :
    ∃ (W : MvPowerSeries (Fin 2) ℚ) (hW : HasFiniteMilnorNumber W),
      Nontrivial (MilnorAlgebra W) ∧ 1 ≤ milnorNumber W ∧ behrendCritWeight W hW = 6 := by
  have ha₂ : ∀ i : Fin 2, 2 ≤ (![3, 4] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> norm_num
  have ha₀ : ∀ i : Fin 2, ((![3, 4] i : ℕ) : ℚ) ≠ 0 := fun i ↦ by fin_cases i <;> norm_num
  let W : MvPowerSeries (Fin 2) ℚ := brieskornPham ![3, 4]
  have hW : HasFiniteMilnorNumber W := hasFiniteMilnorNumber_brieskornPham ha₀
  have h1 : 1 ≤ milnorNumber W := one_le_milnorNumber_brieskornPham ha₂ ha₀
  have h6 : behrendCritWeight W hW = 6 := by
    rw [behrendCritWeight_brieskornPham ![3, 4] ha₂ ha₀, Fin.prod_univ_two]; norm_num
  refine ⟨W, hW, (Module.length_pos_iff (R := ℚ)).mp ?_, h1, h6⟩
  rw [← milnorNumber_def]; exact lt_of_lt_of_le zero_lt_one h1
end BehrendMilnor
end MvPowerSeries
