module

public import PaperLib.AlgebraicGeometry.Singularity.SchemeStratification.Frontier
public import Mathlib.AlgebraicGeometry.Scheme

import PaperLib.AlgebraicGeometry.OpenImmersion.OpenSubscheme
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# Dimension-Graded Posets and Zariski Scheme Stratifications

This module develops strictly dimension-graded and pointed stratum posets (`Order.IsGradedStrata`,
`Order.IsPointedGradedStrata`), Zariski dimension-graded frontier stratifications on
`AlgebraicGeometry.Scheme` (`AlgebraicGeometry.Scheme.IsGradedStratification`), automatic
derivation of strict Krull-dimension grading from irreducible strata, and the canonical
two-stratum origin/complement stratification of the affine line $\mathbb{A}^1_K$.

## Main declarations

* `Order.IsGradedStrata`, `Order.IsPointedGradedStrata`, `Order.instIsPointedGradedStrataBool`:
  strictly dimension-graded and pointed dimension-graded stratum posets.
* `AlgebraicGeometry.Scheme.IsGradedStratification`,
  `AlgebraicGeometry.Scheme.IsGradedStratification.isFrontierStratification`,
  `AlgebraicGeometry.Scheme.IsGradedStratification.subset_closure_iff_le`,
  `AlgebraicGeometry.Scheme.IsGradedStratification.of_isIrreducible`: Zariski dimension-graded
  stratifications on `AlgebraicGeometry.Scheme` and automatic derivation of `Order.IsGradedStrata`.
* `AlgebraicGeometry.affineLineOriginPoint`, `AlgebraicGeometry.affineLineOriginStrata`,
  `AlgebraicGeometry.isGradedStratification_affineLineOriginStrata`,
  `AlgebraicGeometry.exists_isGradedStratification_and_not`: Zariski dimension-graded
  stratification of $\mathbb{A}^1_K = \mathrm{Spec}(K[T])$ and rational witnesses.
-/

@[expose] public section

section SchemeStratification

open CategoryTheory AlgebraicGeometry Polynomial TopologicalSpace PaperLib.TopologicalSpace
  Topology Order Function Set

namespace Order

/-- A partially ordered stratum set $A$ is strictly dimension-graded by $d : A \to \mathbb{N}$ if
$a < b \implies d(a) < d(b)$. -/
def IsGradedStrata {A : Type*} [PartialOrder A] (d : A → ℕ) : Prop :=
  ∀ ⦃a b : A⦄, a < b → d a < d b

/-- Unfolding characterization of `IsGradedStrata d` as strict monotonicity $a < b \implies
d(a) < d(b)$. -/
@[grind =]
theorem isGradedStrata_iff {A : Type*} [PartialOrder A] {d : A → ℕ} :
    IsGradedStrata d ↔ ∀ ⦃a b : A⦄, a < b → d a < d b := Iff.rfl

/-- Weak dimension monotonicity $a \le b \implies d(a) \le d(b)$ from `IsGradedStrata d`. -/
theorem IsGradedStrata.le_of_le {A : Type*} [PartialOrder A] {d : A → ℕ}
    (hd : IsGradedStrata d) {a b : A} (hab : a ≤ b) : d a ≤ d b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (hd hlt).le

/-- Positive and negative witnesses for `IsGradedStrata` on `Fin 3` and `Fin 2`. -/
theorem exists_isGradedStrata_and_not :
    (∃ d : Fin 3 → ℕ, (∃ a b : Fin 3, a < b) ∧ IsGradedStrata d) ∧
      ∃ d : Fin 2 → ℕ, ¬ IsGradedStrata d :=
  ⟨⟨Fin.val, ⟨0, 2, by decide⟩, fun _ _ hab ↦ hab⟩,
    ⟨fun _ ↦ 0, fun h ↦ Nat.lt_irrefl 0 (h (show (0 : Fin 2) < 1 by decide))⟩⟩

/-- Mixin predicate asserting that a partially ordered stratum set $A$ with dimension map
$d : A \to \mathbb{N}$ is pointed by a $0$-dimensional origin $a_0 \in A$ and a unique top stratum
$a_{\max} \in A$ of positive dimension $d(a_{\max}) > 0$. -/
class IsPointedGradedStrata {A : Type*} [PartialOrder A] (d : A → ℕ) (a₀ a_max : A) : Prop where
  /-- Strict dimension monotonicity along specializations in $A$. -/
  isGradedStrata : IsGradedStrata d
  /-- The origin stratum $a_0$ has dimension $0$. -/
  dim_origin : d a₀ = 0
  /-- The top regular stratum $a_{\max}$ has positive dimension. -/
  dim_top_pos : 0 < d a_max
  /-- Every stratum $a \in A$ specializes $a_{\max}$. -/
  le_top : ∀ a : A, a ≤ a_max

/-- Unfolding characterization of `IsPointedGradedStrata d a₀ a_max`. -/
@[grind =]
theorem isPointedGradedStrata_iff {A : Type*} [PartialOrder A] {d : A → ℕ} {a₀ a_max : A} :
    IsPointedGradedStrata d a₀ a_max ↔
      IsGradedStrata d ∧ d a₀ = 0 ∧ 0 < d a_max ∧ ∀ a : A, a ≤ a_max :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- In a pointed dimension-graded poset, the $0$-dimensional origin $a_0$ is distinct from
$a_{\max}$. -/
theorem IsPointedGradedStrata.origin_ne_top {A : Type*} [PartialOrder A] {d : A → ℕ}
    {a₀ a_max : A} [h : IsPointedGradedStrata d a₀ a_max] : a₀ ≠ a_max := by
  intro heq; have h0 := h.dim_origin; have hpos := h.dim_top_pos; rw [heq] at h0; omega

/-- Scoped witness instance on `Bool` (`false < true`) with $d(\mathrm{false}) = 0$ and
$d(\mathrm{true}) = 1$ satisfying `IsPointedGradedStrata`. -/
scoped instance instIsPointedGradedStrataBool :
    IsPointedGradedStrata (fun b : Bool ↦ if b then 1 else 0) false true where
  isGradedStrata a b hab := by cases a <;> cases b <;> first | decide | exact absurd hab (by decide)
  dim_origin := rfl
  dim_top_pos := Nat.zero_lt_one
  le_top := Bool.le_true

/-- Positive and negative witnesses for `IsPointedGradedStrata` on `Bool`. -/
theorem exists_isPointedGradedStrata_and_not :
    (∃ (d : Bool → ℕ) (a₀ a_max : Bool), IsPointedGradedStrata d a₀ a_max) ∧
      ∃ (d : Bool → ℕ) (b₀ b_max : Bool), ¬ IsPointedGradedStrata d b₀ b_max :=
  ⟨⟨fun b ↦ if b then 1 else 0, false, true, inferInstance⟩,
    ⟨fun _ ↦ 0, false, true, fun h ↦ Nat.lt_irrefl 0 h.dim_top_pos⟩⟩

end Order

universe u

namespace AlgebraicGeometry

namespace Scheme

/-- Mixin predicate asserting that $S : A \to \mathcal{P}(X)$ on a scheme $X$ is a Zariski
dimension-graded frontier stratification of $X$ with stratum closure dimensions $d : A \to
\mathbb{N}$. -/
class IsGradedStratification (X : Scheme.{u}) {A : Type*} [PartialOrder A]
    (S : A → Set X) (d : A → ℕ) : Prop where
  /-- The union of all strata covers $X$. -/
  union_eq : (⋃ a, S a) = univ
  /-- Distinct strata are pairwise disjoint. -/
  pairwise_disjoint : Pairwise (Disjoint on S)
  /-- Every stratum $S_a$ is nonempty. -/
  nonempty_stratum : ∀ a : A, (S a).Nonempty
  /-- The Zariski closure of each stratum $S_b$ equals $\bigcup_{a \le b} S_a$. -/
  closure_eq_biUnion_Iic : ∀ b : A, closure (S b) = ⋃ a ≤ b, S a
  /-- The Zariski closure $\overline{S_a}$ has topological Krull dimension $d(a)$. -/
  krullDim_closure_eq : ∀ a : A, topologicalKrullDim ↥(closure (S a)) = (d a : WithBot ℕ∞)
  /-- Strict specializations strictly increase stratum dimension. -/
  isGradedStrata : Order.IsGradedStrata d

/-- Unfolding characterization of `Scheme.IsGradedStratification` into its six axioms. -/
@[grind =]
theorem isGradedStratification_iff {X : Scheme.{u}} {A : Type*} [PartialOrder A]
    {S : A → Set X} {d : A → ℕ} :
    X.IsGradedStratification S d ↔
      (⋃ a, S a) = univ ∧ Pairwise (Disjoint on S) ∧ (∀ a : A, (S a).Nonempty) ∧
        (∀ b : A, closure (S b) = ⋃ a ≤ b, S a) ∧
        (∀ a : A, topologicalKrullDim ↥(closure (S a)) = (d a : WithBot ℕ∞)) ∧
        Order.IsGradedStrata d :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩⟩

/-- Every `Scheme.IsGradedStratification` is a Zariski `IsFrontierStratification` of `Set.univ`. -/
theorem IsGradedStratification.isFrontierStratification {X : Scheme.{u}} {A : Type*}
    [PartialOrder A] {S : A → Set X} {d : A → ℕ} (h : X.IsGradedStratification S d) :
    IsFrontierStratification univ S :=
  isFrontierStratification_iff.mpr
    ⟨h.union_eq, h.pairwise_disjoint,
      fun b ↦ ⟨Iic b, (inter_univ _).trans (h.closure_eq_biUnion_Iic b)⟩⟩

/-- In a Zariski dimension-graded stratification, $S_a \subseteq \overline{S_b} \iff a \le b$. -/
theorem IsGradedStratification.subset_closure_iff_le {X : Scheme.{u}} {A : Type*}
    [PartialOrder A] {S : A → Set X} {d : A → ℕ} (h : X.IsGradedStratification S d) {a b : A} :
    S a ⊆ closure (S b) ↔ a ≤ b := by
  rw [h.closure_eq_biUnion_Iic b]
  refine ⟨fun hsub ↦ ?_, fun hab _ hx ↦ mem_iUnion₂.mpr ⟨a, hab, hx⟩⟩
  obtain ⟨x, hx⟩ := h.nonempty_stratum a; rcases mem_iUnion₂.mp (hsub hx) with ⟨c, hcb, hxc⟩
  have hac : a = c := by by_contra hne; exact disjoint_left.mp (h.pairwise_disjoint hne) hx hxc
  exact hac ▸ hcb

/-- Constructor for `Scheme.IsGradedStratification` from irreducible strata: nonemptiness and
`Order.IsGradedStrata d` follow automatically from `IsIrreducible.topologicalKrullDim_lt`. -/
theorem IsGradedStratification.of_isIrreducible {X : Scheme.{u}} {A : Type*} [PartialOrder A]
    {S : A → Set X} {d : A → ℕ} (hunion : (⋃ a, S a) = univ)
    (hdisj : Pairwise (Disjoint on S)) (hirr : ∀ a : A, IsIrreducible (S a))
    (hcl : ∀ b : A, closure (S b) = ⋃ a ≤ b, S a)
    (hdim : ∀ a : A, topologicalKrullDim ↥(closure (S a)) = (d a : WithBot ℕ∞)) :
    X.IsGradedStratification S d where
  union_eq := hunion
  pairwise_disjoint := hdisj
  nonempty_stratum a := (hirr a).nonempty
  closure_eq_biUnion_Iic := hcl
  krullDim_closure_eq := hdim
  isGradedStrata a b hab := by
    have hsub : closure (S a) ⊆ closure (S b) :=
      isClosed_closure.closure_subset_iff.mpr fun x hx ↦
        (hcl b).symm ▸ mem_iUnion₂.mpr ⟨a, hab.le, hx⟩
    have hss : closure (S a) ⊂ closure (S b) := ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ by
      obtain ⟨x, hx⟩ := (hirr b).nonempty
      rcases mem_iUnion₂.mp (hcl a ▸ (heq ▸ subset_closure hx)) with ⟨c, hca, hxc⟩
      have hbc : b = c := by by_contra hne; exact disjoint_left.mp (hdisj hne) hx hxc
      exact not_le_of_gt hab (hbc ▸ hca)⟩
    have hlt := (hirr b).closure.topologicalKrullDim_lt isClosed_closure hss
      (by rw [hdim b]; exact ne_of_beq_false rfl)
    rw [hdim a, hdim b] at hlt; exact_mod_cast hlt

end Scheme

/-- A nonempty open subset of a preirreducible space is irreducible. -/
theorem isIrreducible_of_isOpen_nonempty {X : Type*} [TopologicalSpace X]
    [PreirreducibleSpace X] {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) : IsIrreducible U := by
  refine ⟨hne, fun V₁ V₂ hV₁ hV₂ ⟨x₁, hx₁U, hx₁V₁⟩ ⟨x₂, hx₂U, hx₂V₂⟩ ↦ ?_⟩
  obtain ⟨z, _, ⟨hzU, hzV₁⟩, ⟨_, hzV₂⟩⟩ := PreirreducibleSpace.isPreirreducible_univ
    (U ∩ V₁) (U ∩ V₂) (hU.inter hV₁) (hU.inter hV₂) ⟨x₁, trivial, hx₁U, hx₁V₁⟩
    ⟨x₂, trivial, hx₂U, hx₂V₂⟩
  exact ⟨z, hzU, hzV₁, hzV₂⟩

/-- Every singleton subspace of a topological space has topological Krull dimension $0$. -/
theorem topologicalKrullDim_singleton {X : Type*} [TopologicalSpace X] (x : X) :
    topologicalKrullDim ↥({x} : Set X) = 0 := by
  have : IrreducibleSpace ↥({x} : Set X) := Subtype.irreducibleSpace isIrreducible_singleton
  have : T0Space ↥({x} : Set X) := ⟨fun a b _ ↦ Subsingleton.elim a b⟩
  exact TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mpr inferInstance

/-- Origin closed point $\mathfrak{m}_0 = \ker(\mathrm{eval}_0)$ of $\mathbb{A}^1_K =
\mathrm{Spec}(K[T])$. -/
noncomputable def affineLineOriginPoint (K : Type u) [Field K] : Spec (.of K[X]) :=
  (⟨RingHom.ker (Polynomial.evalRingHom (0 : K)),
    (RingHom.ker_isMaximal_of_surjective _
      (fun c ↦ ⟨Polynomial.C c, Polynomial.eval_C⟩)).isPrime⟩ : PrimeSpectrum K[X])

/-- Definitional unfolding of `affineLineOriginPoint K`. -/
theorem affineLineOriginPoint_def (K : Type u) [Field K] :
    affineLineOriginPoint K =
      (⟨RingHom.ker (Polynomial.evalRingHom (0 : K)),
        (RingHom.ker_isMaximal_of_surjective _
          (fun c ↦ ⟨Polynomial.C c, Polynomial.eval_C⟩)).isPrime⟩ : PrimeSpectrum K[X]) := rfl

/-- Membership in the maximal ideal of `affineLineOriginPoint K` is vanishing at $0 \in K$. -/
@[simp, grind =]
theorem mem_asIdeal_affineLineOriginPoint_iff {K : Type u} [Field K] (p : K[X]) :
    p ∈ (affineLineOriginPoint K).asIdeal ↔ p.eval 0 = 0 := Iff.rfl

/-- Two-stratum origin/complement partition of $\mathbb{A}^1_K = \mathrm{Spec}(K[T])$. -/
noncomputable def affineLineOriginStrata (K : Type u) [Field K] : Bool → Set (Spec (.of K[X]))
  | false => {affineLineOriginPoint K}
  | true => {affineLineOriginPoint K}ᶜ

/-- Definitional unfolding of `affineLineOriginStrata K b`. -/
theorem affineLineOriginStrata_def (K : Type u) [Field K] (b : Bool) :
    affineLineOriginStrata K b =
      if b then {affineLineOriginPoint K}ᶜ else {affineLineOriginPoint K} := by cases b <;> rfl

/-- The closed origin stratum (`false`) of `affineLineOriginStrata K`. -/
@[simp, grind =] theorem affineLineOriginStrata_false (K : Type u) [Field K] :
    affineLineOriginStrata K false = {affineLineOriginPoint K} := rfl

/-- The open punctured-line stratum (`true`) of `affineLineOriginStrata K`. -/
@[simp, grind =] theorem affineLineOriginStrata_true (K : Type u) [Field K] :
    affineLineOriginStrata K true = {affineLineOriginPoint K}ᶜ := rfl

/-- The origin point of $\mathbb{A}^1_K$ is Zariski closed. -/
theorem isClosed_singleton_affineLineOriginPoint (K : Type u) [Field K] :
    IsClosed ({affineLineOriginPoint K} : Set (Spec (.of K[X]))) :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal (affineLineOriginPoint K)).mpr
    (RingHom.ker_isMaximal_of_surjective _ (fun c ↦ ⟨Polynomial.C c, Polynomial.eval_C⟩))

/-- The punctured affine line $\mathbb{A}^1_K \setminus \{0\}$ is nonempty. -/
theorem nonempty_compl_affineLineOriginPoint (K : Type u) [Field K] :
    ({affineLineOriginPoint K}ᶜ : Set (Spec (.of K[X]))).Nonempty := by
  refine ⟨(⟨⊥, inferInstance⟩ : PrimeSpectrum K[X]), fun h ↦ ?_⟩
  have hX := (mem_asIdeal_affineLineOriginPoint_iff (K := K) Polynomial.X).mpr Polynomial.eval_X
  have heq : (⟨⊥, inferInstance⟩ : Spec (.of K[X])) = affineLineOriginPoint K := h
  rw [← heq] at hX; exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hX)

/-- Over any field $K$, the affine line $\mathbb{A}^1_K = \mathrm{Spec}(K[T])$ has topological
Krull dimension $1$. -/
theorem topologicalKrullDim_spec_polynomial (K : Type u) [Field K] :
    topologicalKrullDim (Spec (.of K[X])) = 1 := by
  change topologicalKrullDim (PrimeSpectrum K[X]) = 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

/-- Over any field $K$, `affineLineOriginStrata K` is a Zariski dimension-graded stratification of
$\mathbb{A}^1_K = \mathrm{Spec}(K[T])$ with $d(\mathrm{false}) = 0$ and $d(\mathrm{true}) = 1$. -/
theorem isGradedStratification_affineLineOriginStrata (K : Type u) [Field K] :
    (Spec (.of K[X])).IsGradedStratification (affineLineOriginStrata K)
      (fun b ↦ if b then 1 else 0) := by
  have hclosed := isClosed_singleton_affineLineOriginPoint K
  have hne_open := nonempty_compl_affineLineOriginPoint K
  have : IrreducibleSpace (Spec (.of K[X])) := PrimeSpectrum.irreducibleSpace (R := K[X])
  have hunion : (⋃ b, affineLineOriginStrata K b) = univ :=
    Set.ext fun x ↦ by simp [Bool.exists_bool, em (x = affineLineOriginPoint K)]
  have hcl_true : closure (affineLineOriginStrata K true) = univ := by
    rw [affineLineOriginStrata_true]; exact (hclosed.isOpen_compl.dense hne_open).closure_eq
  refine Scheme.IsGradedStratification.of_isIrreducible hunion
    (fun b₁ b₂ hne ↦ by cases b₁ <;> cases b₂ <;>
      first | exact (hne rfl).elim | exact disjoint_compl_right | exact disjoint_compl_left)
    (fun b ↦ by cases b; · exact isIrreducible_singleton
                · exact isIrreducible_of_isOpen_nonempty hclosed.isOpen_compl hne_open)
    (fun b ↦ by cases b
                · rw [affineLineOriginStrata_false, hclosed.closure_eq]; ext x; simp
                · rw [hcl_true, ← hunion]; ext x; simp [Bool.exists_bool])
    fun b ↦ by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero]
        rw [affineLineOriginStrata_false, hclosed.closure_eq]
        exact topologicalKrullDim_singleton (affineLineOriginPoint K)
      · simp only [↓reduceIte, Nat.cast_one]; rw [hcl_true]
        exact (Homeomorph.Set.univ _).isHomeomorph.topologicalKrullDim_eq.trans
          (topologicalKrullDim_spec_polynomial K)

/-- Positive and negative witnesses for `Scheme.IsGradedStratification` on
$\mathbb{A}^1_{\mathbb{Q}}$. -/
theorem exists_isGradedStratification_and_not :
    Nontrivial (Spec (.of ℚ[X])) ∧
      (∃ (S : Bool → Set (Spec (.of ℚ[X]))) (d : Bool → ℕ),
        (Spec (.of ℚ[X])).IsGradedStratification S d) ∧
      ∃ (T : Bool → Set (Spec (.of ℚ[X]))) (e : Bool → ℕ),
        ¬ (Spec (.of ℚ[X])).IsGradedStratification T e := by
  refine ⟨nontrivial_Spec_polynomial_field ℚ,
    ⟨affineLineOriginStrata ℚ, fun b ↦ if b then 1 else 0,
      isGradedStratification_affineLineOriginStrata ℚ⟩,
    ⟨affineLineOriginStrata ℚ, fun b ↦ if b then 2 else 0, fun hbad ↦ ?_⟩⟩
  have hd := (isGradedStratification_affineLineOriginStrata ℚ).krullDim_closure_eq true ▸
    hbad.krullDim_closure_eq true
  exact absurd hd (by decide)

end AlgebraicGeometry

end SchemeStratification
