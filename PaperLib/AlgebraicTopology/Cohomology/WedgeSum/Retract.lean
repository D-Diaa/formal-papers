module

public import PaperLib.AlgebraicTopology.Cohomology.Reduced
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative

/-!
# Pair Retraction Splittings and Cup-Module Compatibility in Singular Cohomology

If the subspace inclusion `P.map : P.snd ⟶ P.fst` of a topological pair `P = (X, A)` admits a
continuous retraction `r : P.fst ⟶ P.snd` (`P.map ≫ r = 𝟙 P.snd`), then for any objects `R` and
`M` of a `k`-linear abelian category `C` admitting small coproducts and in every degree `n : ℕ`:

- the restriction `i^*` is an epimorphism with section `r^*`;
- the ordinary and reduced coboundary morphisms `δⁿ` and `δ̃ⁿ` vanish;
- the relative-to-ambient morphism `πⁿ` is a monomorphism;
- the pair short complex `Hⁿ(X, A; R, M) ⟶ Hⁿ(X; R, M) ⟶ Hⁿ(A; R, M)` admits a canonical
  `ShortComplex.Splitting` (hence is short exact) and yields a biproduct decomposition
  `Hⁿ(X; R, M) ≅ Hⁿ(X, A; R, M) ⊞ Hⁿ(A; R, M)`.

In monoidal categories with `k`-bilinear cup products, for any continuous map `r : P.fst ⟶ P.snd`
(in particular a retraction), `r^*` preserves cup products, `π^*` intertwines the pullback
`H^*(A)`-action on `H^*(X, A)` with cup multiplication in `H^*(X)`, and
`Set.range (P.singularCohomologyπ ...)` is closed under left and right cup multiplication (forming
a two-sided graded ideal in `H^*(X; k)`).

## Main declarations

- `TopPair.singularCohomologyShortComplex`, `TopPair.exact_singularCohomologyShortComplex`: the
  exact pair cohomology short complex `Hⁿ(X, A; R, M) ⟶ Hⁿ(X; R, M) ⟶ Hⁿ(A; R, M)`.
- `TopPair.epi_singularCohomologyMap_of_retraction`,
  `TopPair.singularCohomologyδ_eq_zero_of_retraction`,
  `TopPair.reducedSingularCohomologyδ_eq_zero_of_retraction`,
  `TopPair.mono_singularCohomologyπ_of_retraction`: epimorphy of `i^*`, vanishing of `δⁿ` and `δ̃ⁿ`,
  and monomorphy of `πⁿ` for pairs admitting a continuous retraction.
- `TopPair.singularCohomologyRetractSplitting`,
  `TopPair.shortExact_singularCohomologyShortComplex_of_retraction`,
  `TopPair.singularCohomologyRetractIso`: canonical `ShortComplex.Splitting`, short exactness, and
  biproduct decomposition `Hⁿ(X; R, M) ≅ Hⁿ(X, A; R, M) ⊞ Hⁿ(A; R, M)`.
- `TopPair.singularCohomologyMap_retraction_singularCup`,
  `TopPair.singularCohomologyπ_retraction_singularCup`,
  `TopPair.singularCup_mem_range_singularCohomologyπ_left`,
  `TopPair.singularCup_mem_range_singularCohomologyπ_right`: cup-product preservation by `r^*`,
  `H^*(A)`-action compatibility under `π^*`, and two-sided graded ideal absorption of `im(π^*)`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology

universe w v u

namespace TopPair

section RetractSplitting

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (P : TopPair.{w}) (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

/-- The singular cohomology short complex `Hⁿ(X, A; R, M) ⟶ Hⁿ(X; R, M) ⟶ Hⁿ(A; R, M)` associated
to a topological pair `P = (X, A)` in degree `n`. -/
abbrev singularCohomologyShortComplex (n : ℕ) : ShortComplex (ModuleCat.{v} k) :=
  ShortComplex.mk (P.singularCohomologyπ R k M n)
    (TopCat.singularCohomologyMap P.map n)
    (P.singularCohomologyπ_comp_singularCohomologyMap R k M n)

/-- Explicit definition of `TopPair.singularCohomologyShortComplex`. -/
theorem singularCohomologyShortComplex_def (n : ℕ) :
    P.singularCohomologyShortComplex R k M n =
      ShortComplex.mk (P.singularCohomologyπ R k M n)
        (TopCat.singularCohomologyMap P.map n)
        (P.singularCohomologyπ_comp_singularCohomologyMap R k M n) :=
  (rfl)

/-- The pair singular cohomology short complex `Hⁿ(X, A; R, M) ⟶ Hⁿ(X; R, M) ⟶ Hⁿ(A; R, M)` is
exact in every degree `n`. -/
theorem exact_singularCohomologyShortComplex (n : ℕ) :
    (P.singularCohomologyShortComplex R k M n).Exact :=
  P.singularCohomology_exact_space R k M n

private lemma singularCohomologyMap_retraction_comp_map {r : P.fst ⟶ P.snd}
    (hr : P.map ≫ r = 𝟙 P.snd) (n : ℕ) :
    TopCat.singularCohomologyMap (R := R) (k := k) (M := M) r n ≫
        TopCat.singularCohomologyMap P.map n = 𝟙 _ := by
  rw [← TopCat.singularCohomologyMap_comp, hr, TopCat.singularCohomologyMap_id]

/-- When `P.map ≫ r = 𝟙 P.snd`, the subspace restriction `i^* : Hⁿ(X; R, M) ⟶ Hⁿ(A; R, M)` is an
epimorphism in every degree `n`. -/
theorem epi_singularCohomologyMap_of_retraction {r : P.fst ⟶ P.snd}
    (hr : P.map ≫ r = 𝟙 P.snd) (n : ℕ) :
    Epi (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) P.map n) :=
  (IsSplitEpi.mk' ⟨TopCat.singularCohomologyMap r n,
    singularCohomologyMap_retraction_comp_map P R k M hr n⟩).epi

/-- **Vanishing of the pair coboundary morphism under a retraction.** If `P.map ≫ r = 𝟙 P.snd`,
then the coboundary morphism `δⁿ : Hⁿ(A; R, M) ⟶ Hᵐ(X, A; R, M)` (`n + 1 = m`) vanishes. -/
theorem singularCohomologyδ_eq_zero_of_retraction {r : P.fst ⟶ P.snd}
    (hr : P.map ≫ r = 𝟙 P.snd) (n m : ℕ) (hm : n + 1 = m := by lia) :
    P.singularCohomologyδ R k M n m hm = 0 := by
  have hepi := P.epi_singularCohomologyMap_of_retraction R k M hr n
  apply (cancel_epi (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) P.map n)).1
  exact (P.singularCohomologyMap_comp_singularCohomologyδ R k M n m hm).trans comp_zero.symm

/-- When `P.map ≫ r = 𝟙 P.snd`, the reduced coboundary morphism
`δ̃ⁿ : H̃ⁿ(A; R, M) ⟶ Hᵐ(X, A; R, M)` (`n + 1 = m`) also vanishes in every degree `n`. -/
theorem reducedSingularCohomologyδ_eq_zero_of_retraction {r : P.fst ⟶ P.snd}
    (hr : P.map ≫ r = 𝟙 P.snd) (n m : ℕ) (hm : n + 1 = m := by lia) :
    P.reducedSingularCohomologyδ R k M n m hm = 0 := by
  rw [← cancel_epi (P.snd.reducedSingularCohomologyπ R k M n), comp_zero,
    P.reducedSingularCohomologyπ_comp_reducedSingularCohomologyδ R k M n m hm]
  exact P.singularCohomologyδ_eq_zero_of_retraction R k M hr n m hm

/-- When `P.map ≫ r = 𝟙 P.snd`, the relative-to-ambient morphism
`πⁿ : Hⁿ(X, A; R, M) ⟶ Hⁿ(X; R, M)` is a monomorphism in every degree `n`. -/
theorem mono_singularCohomologyπ_of_retraction {r : P.fst ⟶ P.snd}
    (hr : P.map ≫ r = 𝟙 P.snd) (n : ℕ) :
    Mono (P.singularCohomologyπ R k M n) := by
  cases n with
  | zero => infer_instance
  | succ m =>
    exact (P.singularCohomology_exact_relative R k M m (m + 1) rfl).mono_g
      (P.singularCohomologyδ_eq_zero_of_retraction R k M hr m (m + 1) rfl)

/-- **Cohomological pair retraction splitting.** A continuous retraction `r : P.fst ⟶ P.snd` of
`P.map` (`P.map ≫ r = 𝟙 P.snd`) induces a canonical `ShortComplex.Splitting` of
`P.singularCohomologyShortComplex R k M n`
(`0 ⟶ Hⁿ(X, A; R, M) ⟶ Hⁿ(X; R, M) ⟶ Hⁿ(A; R, M) ⟶ 0`) with section `r^*`. -/
def singularCohomologyRetractSplitting {r : P.fst ⟶ P.snd}
    (hr : P.map ≫ r = 𝟙 P.snd) (n : ℕ) :
    (P.singularCohomologyShortComplex R k M n).Splitting :=
  ShortComplex.Splitting.ofExactOfSection
    (P.singularCohomologyShortComplex R k M n)
    (P.exact_singularCohomologyShortComplex R k M n)
    (TopCat.singularCohomologyMap r n)
    (singularCohomologyMap_retraction_comp_map P R k M hr n)
    (P.mono_singularCohomologyπ_of_retraction R k M hr n)

/-- The right section component of `TopPair.singularCohomologyRetractSplitting` is `r^*`. -/
@[simp, grind =]
theorem singularCohomologyRetractSplitting_s {r : P.fst ⟶ P.snd}
    (hr : P.map ≫ r = 𝟙 P.snd) (n : ℕ) :
    (P.singularCohomologyRetractSplitting R k M hr n).s =
      TopCat.singularCohomologyMap r n :=
  (rfl)

/-- Left inverse identity `πⁿ ≫ r_split = 𝟙` for `TopPair.singularCohomologyRetractSplitting`. -/
@[reassoc (attr := simp)]
theorem singularCohomologyRetractSplitting_f_r {r : P.fst ⟶ P.snd}
    (hr : P.map ≫ r = 𝟙 P.snd) (n : ℕ) :
    P.singularCohomologyπ R k M n ≫
      (P.singularCohomologyRetractSplitting R k M hr n).r = 𝟙 _ :=
  (P.singularCohomologyRetractSplitting R k M hr n).f_r

/-- Following the retraction component `(singularCohomologyRetractSplitting).r` by `πⁿ` gives the
idempotent projector `𝟙 - i^* ≫ r^*` (`id - r^* ∘ i^*` on elements) onto `im(πⁿ)`. -/
@[reassoc]
theorem singularCohomologyRetractSplitting_r_comp_π {r : P.fst ⟶ P.snd}
    (hr : P.map ≫ r = 𝟙 P.snd) (n : ℕ) :
    (P.singularCohomologyRetractSplitting R k M hr n).r ≫
      P.singularCohomologyπ R k M n =
        𝟙 _ - TopCat.singularCohomologyMap P.map n ≫ TopCat.singularCohomologyMap r n :=
  eq_sub_of_add_eq (P.singularCohomologyRetractSplitting R k M hr n).id

/-- When `P.map` admits a continuous retraction `r`, the pair cohomology short complex
`Hⁿ(X, A; R, M) ⟶ Hⁿ(X; R, M) ⟶ Hⁿ(A; R, M)` is short exact in every degree `n`. -/
theorem shortExact_singularCohomologyShortComplex_of_retraction {r : P.fst ⟶ P.snd}
    (hr : P.map ≫ r = 𝟙 P.snd) (n : ℕ) :
    (P.singularCohomologyShortComplex R k M n).ShortExact :=
  (P.singularCohomologyRetractSplitting R k M hr n).shortExact

/-- **Biproduct decomposition of singular cohomology for a retract pair.** A continuous retraction
`r : P.fst ⟶ P.snd` (`P.map ≫ r = 𝟙 P.snd`) decomposes ambient singular cohomology as a direct sum
`Hⁿ(X; R, M) ≅ Hⁿ(X, A; R, M) ⊞ Hⁿ(A; R, M)` in every degree `n`. -/
def singularCohomologyRetractIso {r : P.fst ⟶ P.snd}
    (hr : P.map ≫ r = 𝟙 P.snd) (n : ℕ) :
    P.fst.singularCohomology R k M n ≅
      P.singularCohomology R k M n ⊞ P.snd.singularCohomology R k M n :=
  (P.singularCohomologyRetractSplitting R k M hr n).isoBinaryBiproduct

/-- Explicit definition of `TopPair.singularCohomologyRetractIso`. -/
theorem singularCohomologyRetractIso_def {r : P.fst ⟶ P.snd}
    (hr : P.map ≫ r = 𝟙 P.snd) (n : ℕ) :
    P.singularCohomologyRetractIso R k M hr n =
      (P.singularCohomologyRetractSplitting R k M hr n).isoBinaryBiproduct :=
  (rfl)

/-- Projecting `TopPair.singularCohomologyRetractIso` onto `Hⁿ(X, A; R, M)` recovers the splitting
retraction `(singularCohomologyRetractSplitting).r`. -/
@[reassoc (attr := simp)]
theorem singularCohomologyRetractIso_hom_fst {r : P.fst ⟶ P.snd}
    (hr : P.map ≫ r = 𝟙 P.snd) (n : ℕ) :
    (P.singularCohomologyRetractIso R k M hr n).hom ≫ biprod.fst =
      (P.singularCohomologyRetractSplitting R k M hr n).r :=
  biprod.lift_fst _ _

/-- Projecting `TopPair.singularCohomologyRetractIso` onto `Hⁿ(A; R, M)` recovers `i^*`. -/
@[reassoc (attr := simp)]
theorem singularCohomologyRetractIso_hom_snd {r : P.fst ⟶ P.snd}
    (hr : P.map ≫ r = 𝟙 P.snd) (n : ℕ) :
    (P.singularCohomologyRetractIso R k M hr n).hom ≫ biprod.snd =
      TopCat.singularCohomologyMap P.map n :=
  biprod.lift_snd _ _

/-- Including `Hⁿ(X, A; R, M)` along `(TopPair.singularCohomologyRetractIso).inv` recovers `πⁿ`. -/
@[reassoc (attr := simp)]
theorem inl_singularCohomologyRetractIso_inv {r : P.fst ⟶ P.snd}
    (hr : P.map ≫ r = 𝟙 P.snd) (n : ℕ) :
    biprod.inl ≫ (P.singularCohomologyRetractIso R k M hr n).inv =
      P.singularCohomologyπ R k M n :=
  biprod.inl_desc _ _

/-- Including `Hⁿ(A; R, M)` along `(TopPair.singularCohomologyRetractIso).inv` recovers `r^*`. -/
@[reassoc (attr := simp)]
theorem inr_singularCohomologyRetractIso_inv {r : P.fst ⟶ P.snd}
    (hr : P.map ≫ r = 𝟙 P.snd) (n : ℕ) :
    biprod.inr ≫ (P.singularCohomologyRetractIso R k M hr n).inv =
      TopCat.singularCohomologyMap r n :=
  biprod.inr_desc _ _

end RetractSplitting

section RetractCup

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] [MonoidalCategory C]
  [MonoidalPreadditive C] {R S T M N L : C}
  (P : TopPair.{w}) (k : Type*) [CommRing k] [Linear k C] [MonoidalLinear k C]

/-- Cup-product preservation for any continuous map `r : P.fst ⟶ P.snd` (in particular a
retraction): `r^*(a ⌣ b) = r^*(a) ⌣ r^*(b)`. No retraction hypothesis is needed; this is a
specialization of `TopCat.singularCup_naturality`. -/
theorem singularCohomologyMap_retraction_singularCup (r : P.fst ⟶ P.snd)
    (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) (p q n : ℕ) (h : p + q = n)
    (a : P.snd.singularCohomology R k M p) (b : P.snd.singularCohomology S k N q) :
    TopCat.singularCohomologyMap r n (P.snd.singularCup k u μ p q n h a b) =
      P.fst.singularCup k u μ p q n h
        (TopCat.singularCohomologyMap r p a) (TopCat.singularCohomologyMap r q b) :=
  (TopCat.singularCup_naturality r k u μ p q n h a b).symm

/-- Intertwining of the pullback `H^*(A)`-action with `π^*` for any continuous map
`r : P.fst ⟶ P.snd` (in particular a retraction): under the action
`a • y := P.singularCup k u μ p q n h (r^* a) y` of `Hᵖ(A)` on `H^q(X, A)`, `πⁿ` satisfies
`πⁿ(r^*(a) ⌣_rel y) = r^*(a) ⌣ π^q(y)`. No retraction hypothesis is needed; this is a
specialization of `TopPair.singularCohomologyπ_singularCup`. -/
theorem singularCohomologyπ_retraction_singularCup (r : P.fst ⟶ P.snd)
    (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) (p q n : ℕ) (h : p + q = n)
    (a : P.snd.singularCohomology R k M p) (y : P.singularCohomology S k N q) :
    P.singularCohomologyπ T k L n
        (P.singularCup k u μ p q n h (TopCat.singularCohomologyMap r p a) y) =
      P.fst.singularCup k u μ p q n h
        (TopCat.singularCohomologyMap r p a) (P.singularCohomologyπ S k N q y) :=
  P.singularCohomologyπ_singularCup k u μ p q n h (TopCat.singularCohomologyMap r p a) y

/-- **Left graded-ideal absorption of `im(π^*)` in `H^*(X)`**: for any ambient class `x ∈ Hᵖ(X)` and
any class `z ∈ range(π^q)`, the cup product `x ⌣ z` lies in `range(π^{p+q})` (with no hypothesis on
`P`). -/
theorem singularCup_mem_range_singularCohomologyπ_left
    (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) (p q n : ℕ) (h : p + q = n)
    (x : P.fst.singularCohomology R k M p) {z : P.fst.singularCohomology S k N q}
    (hz : z ∈ Set.range (P.singularCohomologyπ S k N q)) :
    P.fst.singularCup k u μ p q n h x z ∈ Set.range (P.singularCohomologyπ T k L n) := by
  obtain ⟨y, rfl⟩ := hz
  exact ⟨P.singularCup k u μ p q n h x y, P.singularCohomologyπ_singularCup k u μ p q n h x y⟩

/-- **Right graded-ideal absorption of `im(π^*)` in `H^*(X)`**: because `im(π^*) = ker(i^*)` by
exactness of the pair sequence and `i^*` preserves cup products, for any `z ∈ range(πᵖ)` and any
ambient class `x ∈ H^q(X)`, the cup product `z ⌣ x` lies in `range(π^{p+q})`. Together with
`singularCup_mem_range_singularCohomologyπ_left`, this shows `im(π^*)` is a two-sided graded ideal
inside `H^*(X; k)` complementing `r^*(H^*(A; k))` when `P.map ≫ r = 𝟙 P.snd`. -/
theorem singularCup_mem_range_singularCohomologyπ_right
    (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) (p q n : ℕ) (h : p + q = n)
    {z : P.fst.singularCohomology R k M p}
    (hz : z ∈ Set.range (P.singularCohomologyπ R k M p))
    (x : P.fst.singularCohomology S k N q) :
    P.fst.singularCup k u μ p q n h z x ∈ Set.range (P.singularCohomologyπ T k L n) := by
  obtain ⟨y, rfl⟩ := hz
  have hy0 : TopCat.singularCohomologyMap P.map p (P.singularCohomologyπ R k M p y) = 0 :=
    ConcreteCategory.congr_hom (P.singularCohomologyπ_comp_singularCohomologyMap R k M p) y
  have hprod0 : TopCat.singularCohomologyMap P.map n
      (P.fst.singularCup k u μ p q n h (P.singularCohomologyπ R k M p y) x) = 0 := by
    rw [← TopCat.singularCup_naturality P.map k u μ p q n h, hy0, map_zero, LinearMap.zero_apply]
  exact (ShortComplex.moduleCat_exact_iff _).1
    (P.exact_singularCohomologyShortComplex T k L n) _ hprod0

end RetractCup

end TopPair
