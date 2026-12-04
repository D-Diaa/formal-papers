module

public import PaperLib.Algebra.Universal.CongruencePermutability.Regular
public import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Ideal Terms, Variety Ideals, Congruence Kernels, and Finite Ideal Bases

This module builds on `PaperLib.Algebra.Universal.CongruencePermutability.Regular` to develop
partitioned `(n, m)`-ary ideal terms, variety ideals, congruence kernels `Congruence.constClass θ c`
at a distinguished closed constant term `c : L.Term Empty`, bases of ideal terms, and the
Chajda–Eigenthaler–Länger ideal–kernel correspondence and explicit ideal-basis theorems over
`FirstOrder.Language`, implemented in
`PaperLib.Algebra.Universal.CongruencePermutability.IdealTerm` under standard Lean axioms.

## Main definitions

- `PaperLib.FirstOrder.Language.IsIdealTerm`,
  `PaperLib.FirstOrder.Language.IsClosedUnderIdealTerm`,
  `PaperLib.FirstOrder.Language.IsVarietyIdeal`,
  `PaperLib.FirstOrder.Language.PartitionedTerm`,
  `PaperLib.FirstOrder.Language.IsBasisOfIdealTerms`: partitioned `(n, m)`-ary ideal terms,
  closure under ideal terms, variety ideals (`K`-ideals) at `c`, and bases of ideal terms.
- `PaperLib.FirstOrder.Language.pwrIdealConstTerm`,
  `PaperLib.FirstOrder.Language.pwrIdealFunTerm`,
  `PaperLib.FirstOrder.Language.pwrIdealReconTerm`,
  `PaperLib.FirstOrder.Language.pwrIdealBinTerm`,
  `PaperLib.FirstOrder.Language.permutableWeaklyRegularIdealBasis`: explicit ideal-basis
  generators associated to permutable weakly regular term tuples `(tbin, trecon)` at `c`.
- `PaperLib.FirstOrder.Language.congruenceOfIdeal`,
  `PaperLib.FirstOrder.Language.congruenceOfVarietyIdeal`: canonical bundled `L`-congruence
  `(x, y) ↦ ∀ i, (tbin i).realize ![x, y] ∈ I` recovered from an ideal.
- `PaperLib.FirstOrder.Language.MaxZeroOp`, `PaperLib.FirstOrder.Language.maxZeroLanguage`,
  `PaperLib.FirstOrder.Language.MaxZeroChain3`, `PaperLib.FirstOrder.Language.maxZeroConstTerm`:
  join-semilattice countermodel `({0, 1, 2}, max, 0)` witnessing sharpness of Mal'cev permutability.

## Main results

- `PaperLib.FirstOrder.Language.IsVarietyIdeal.{const_mem, inter, sInter}`,
  `PaperLib.FirstOrder.Language.{isIdealTerm_classHSP_iff, isVarietyIdeal_classHSP_iff}`,
  `PaperLib.FirstOrder.Language.IsBasisOfIdealTerms.of_closure_imp`: ideal calculus, `classHSP`
  invariance, and the basis reduction criterion.
- `PaperLib.FirstOrder.Language.Congruence.{isVarietyIdeal_constClass_of_satisfies,`
  `isVarietyIdeal_constClass, isVarietyIdeal_constClass_of_mem_classHSP}`,
  `PaperLib.FirstOrder.Language.IsMaltsevTerm.{exists_congruence_constClass_of_isVarietyIdeal,`
  `isVarietyIdeal_iff_exists_congruence_constClass,`
  `isVarietyIdeal_iff_exists_congruence_constClass_of_mem_classHSP}`,
  `PaperLib.FirstOrder.Language.IsEquationalVariety.isVarietyIdeal_iff_exists_congruence_constClass`
  (kernel-to-ideal compatibility and the Mal'cev ideal–kernel correspondence).
- `PaperLib.FirstOrder.Language.{constClass_congruenceOfIdeal,`
  `eq_congruenceOfIdeal_of_constClass_eq, existsUnique_congruence_constClass_eq,`
  `constClass_congruenceOfVarietyIdeal, existsUnique_congruence_constClass_eq_of_isVarietyIdeal,`
  `isBasisOfIdealTerms_permutableWeaklyRegularIdealBasis}`: kernel recovery, uniqueness, and the
  explicit ideal-basis theorem for permutable weakly regular classes.
- `PaperLib.FirstOrder.Language.{isIdealTerm_commRing_mul, not_isIdealTerm_commRing_add_one,`
  `isVarietyIdeal_of_ideal_commRing, not_isVarietyIdeal_singleton_one_of_commRing,`
  `exists_isVarietyIdeal_not_exists_constClass}`: commutative ring witnesses and Mal'cev sharpness.

## References

- A. Ursini, *Sulle varietà di algebre con una buona teoria degli ideali*, Boll. Un. Mat. Ital.
  (4) **6** (1972), 90–95.
- H. P. Gumm and A. Ursini, *Ideals in universal algebras*, Algebra Universalis **19** (1984),
  no. 1, 45–54, `doi:10.1007/BF01191491`.
- I. Chajda, G. Eigenthaler, and H. Länger, *Congruence Classes in Universal Algebra*, Research
  and Exposition in Mathematics **26**, Heldermann Verlag, Lemgo, 2003.
- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in
  Mathematics **78**, Springer, 1981, `doi:10.1007/978-1-4613-8130-3`.

## Tags

universal algebra, ideal terms, variety ideals, ideal-determined varieties, congruence kernels,
congruence permutability, weak regularity
-/

public section

universe u v w w'

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder
open _root_.FirstOrder.Language
open scoped _root_.FirstOrder.Language
open CategoryTheory (Bundled)

private lemma exists_sigma_fin_equiv_ideal :
    ∀ (k : ℕ) (r : Fin k → ℕ), ∃ N : ℕ, Nonempty ((Σ i : Fin k, Fin (r i)) ≃ Fin N)
  | 0, _ => ⟨0, ⟨⟨fun ⟨i, _⟩ ↦ i.elim0, fun i ↦ i.elim0, fun ⟨i, _⟩ ↦ i.elim0, fun i ↦ i.elim0⟩⟩⟩
  | k + 1, r => by
    obtain ⟨N, ⟨e⟩⟩ := exists_sigma_fin_equiv_ideal k (fun i ↦ r i.succ)
    let split : (Σ i : Fin (k + 1), Fin (r i)) ≃ Fin (r 0) ⊕ (Σ i : Fin k, Fin (r i.succ)) :=
      { toFun := fun ⟨i, j⟩ ↦ Fin.cases (fun j₀ ↦ Sum.inl j₀) (fun j' jj ↦ Sum.inr ⟨j', jj⟩) i j
        invFun := Sum.elim (fun j₀ ↦ ⟨0, j₀⟩) (fun ⟨j', jj⟩ ↦ ⟨j'.succ, jj⟩)
        left_inv := fun ⟨i, j⟩ ↦ Fin.cases (fun _ ↦ rfl) (fun _ _ ↦ rfl) i j
        right_inv := by rintro (j₀ | ⟨j', jj⟩) <;> rfl }
    exact ⟨r 0 + N, ⟨(split.trans (Equiv.sumCongr (Equiv.refl _) e)).trans finSumFinEquiv⟩⟩

/-! ### Ideal Terms, Closure, Variety Ideals, and Bases of Ideal Terms -/

section DefinitionsAndCalculus
variable {L : Language.{u, v}}

private lemma realize_relabel_empty {M : Type*} [L.Structure M] {α : Type*} (c : L.Term Empty)
    (v : α → M) : (c.relabel Empty.elim).realize v = c.realize Empty.elim := by
  rw [Term.realize_relabel]; exact congrArg c.realize (funext fun e ↦ Empty.elim e)

/-- An `(n, m)`-ary syntactic term `t : L.Term (Fin n ⊕ Fin m)` is an *ideal term* for `K` at the
closed constant term `c : L.Term Empty` if substituting `c` into all `m` ideal variables evaluates
identically to `c` across every `A ∈ K`. -/
def IsIdealTerm (K : Set (Bundled.{w} L.Structure)) (c : L.Term Empty) {n m : ℕ}
    (t : L.Term (Fin n ⊕ Fin m)) : Prop :=
  ∀ A ∈ K, ∀ x : Fin n → A,
    t.realize (Sum.elim x fun _ ↦ c.realize Empty.elim) = c.realize Empty.elim

theorem isIdealTerm_def (K : Set (Bundled.{w} L.Structure)) (c : L.Term Empty) {n m : ℕ}
    (t : L.Term (Fin n ⊕ Fin m)) : IsIdealTerm K c t = ∀ A ∈ K, ∀ x : Fin n → A,
      t.realize (Sum.elim x fun _ ↦ c.realize Empty.elim) = c.realize Empty.elim := by rfl

@[grind =] theorem isIdealTerm_iff {K : Set (Bundled.{w} L.Structure)} {c : L.Term Empty}
    {n m : ℕ} {t : L.Term (Fin n ⊕ Fin m)} : IsIdealTerm K c t ↔ ∀ A ∈ K, ∀ x : Fin n → A,
      t.realize (Sum.elim x fun _ ↦ c.realize Empty.elim) = c.realize Empty.elim := Iff.rfl

/-- A subset `I : Set M` is *closed under* an `(n, m)`-ary term `t : L.Term (Fin n ⊕ Fin m)` if
`t.realize (Sum.elim a b) ∈ I` whenever `b j ∈ I` for all `j : Fin m`. -/
def IsClosedUnderIdealTerm (M : Type w) [L.Structure M] (I : Set M) {n m : ℕ}
    (t : L.Term (Fin n ⊕ Fin m)) : Prop :=
  ∀ (a : Fin n → M) (b : Fin m → M), (∀ j, b j ∈ I) → t.realize (Sum.elim a b) ∈ I

theorem isClosedUnderIdealTerm_def (M : Type w) [L.Structure M] (I : Set M) {n m : ℕ}
    (t : L.Term (Fin n ⊕ Fin m)) : IsClosedUnderIdealTerm M I t =
      ∀ (a : Fin n → M) (b : Fin m → M), (∀ j, b j ∈ I) → t.realize (Sum.elim a b) ∈ I := by rfl

@[grind =] theorem isClosedUnderIdealTerm_iff {M : Type w} [L.Structure M] {I : Set M}
    {n m : ℕ} {t : L.Term (Fin n ⊕ Fin m)} : IsClosedUnderIdealTerm M I t ↔
      ∀ (a : Fin n → M) (b : Fin m → M), (∀ j, b j ∈ I) → t.realize (Sum.elim a b) ∈ I := Iff.rfl

/-- A subset `I : Set M` is a *variety ideal* (or *`K`-ideal*) at `c` if `I` is closed under every
`(n, m)`-ary ideal term for `K` at `c`. -/
def IsVarietyIdeal (K : Set (Bundled.{w} L.Structure)) (c : L.Term Empty) {M : Type w'}
    [L.Structure M] (I : Set M) : Prop :=
  ∀ (n m : ℕ) (t : L.Term (Fin n ⊕ Fin m)), IsIdealTerm K c t → IsClosedUnderIdealTerm M I t

theorem isVarietyIdeal_def (K : Set (Bundled.{w} L.Structure)) (c : L.Term Empty) {M : Type w'}
    [L.Structure M] (I : Set M) : IsVarietyIdeal K c I =
      ∀ (n m : ℕ) (t : L.Term (Fin n ⊕ Fin m)), IsIdealTerm K c t →
        IsClosedUnderIdealTerm M I t := by rfl

@[grind =] theorem isVarietyIdeal_iff {K : Set (Bundled.{w} L.Structure)} {c : L.Term Empty}
    {M : Type w'} [L.Structure M] {I : Set M} : IsVarietyIdeal K c I ↔
      ∀ (n m : ℕ) (t : L.Term (Fin n ⊕ Fin m)), IsIdealTerm K c t → IsClosedUnderIdealTerm M I t :=
  Iff.rfl

/-- Bundled arity-annotated `(n, m)`-ary partitioned syntactic term `Σ n : ℕ, Σ m : ℕ, L.Term _`. -/
abbrev PartitionedTerm (L : Language.{u, v}) : Type u :=
  Σ n : ℕ, Σ m : ℕ, L.Term (Fin n ⊕ Fin m)

/-- A set `B : Set (PartitionedTerm L)` is a *basis of ideal terms* for `K` at `c` if every member
of `B` is an ideal term for `K` at `c` and, on every `A ∈ K`, closure under `B` characterizes
`IsVarietyIdeal K c`. -/
def IsBasisOfIdealTerms (K : Set (Bundled.{w} L.Structure)) (c : L.Term Empty)
    (B : Set (PartitionedTerm L)) : Prop :=
  (∀ s ∈ B, IsIdealTerm K c s.2.2) ∧
  (∀ A ∈ K, ∀ I : Set A, IsVarietyIdeal K c I ↔ ∀ s ∈ B, IsClosedUnderIdealTerm A I s.2.2)

theorem isBasisOfIdealTerms_def (K : Set (Bundled.{w} L.Structure)) (c : L.Term Empty)
    (B : Set (PartitionedTerm L)) : IsBasisOfIdealTerms K c B =
      ((∀ s ∈ B, IsIdealTerm K c s.2.2) ∧
       (∀ A ∈ K, ∀ I : Set A,
         IsVarietyIdeal K c I ↔ ∀ s ∈ B, IsClosedUnderIdealTerm A I s.2.2)) := by rfl

@[grind =] theorem isBasisOfIdealTerms_iff {K : Set (Bundled.{w} L.Structure)} {c : L.Term Empty}
    {B : Set (PartitionedTerm L)} : IsBasisOfIdealTerms K c B ↔
      (∀ s ∈ B, IsIdealTerm K c s.2.2) ∧
      (∀ A ∈ K, ∀ I : Set A, IsVarietyIdeal K c I ↔ ∀ s ∈ B, IsClosedUnderIdealTerm A I s.2.2) :=
  Iff.rfl

/-- The `(0, 0)`-ary constant term `c.relabel Empty.elim` is always an ideal term at `c`. -/
theorem isIdealTerm_const (K : Set (Bundled.{w} L.Structure)) (c : L.Term Empty) :
    IsIdealTerm K c (c.relabel Empty.elim : L.Term (Fin 0 ⊕ Fin 0)) :=
  fun _ _ _ ↦ realize_relabel_empty c _

/-- Every ideal variable projection `Term.var (Sum.inr j)` is an ideal term at `c`. -/
theorem isIdealTerm_var_inr (K : Set (Bundled.{w} L.Structure)) (c : L.Term Empty) {n m : ℕ}
    (j : Fin m) : IsIdealTerm K c (Term.var (Sum.inr j) : L.Term (Fin n ⊕ Fin m)) :=
  fun _ _ _ ↦ rfl

/-- Every variety ideal `I : Set M` at `c` contains the constant `c.realize Empty.elim`. -/
theorem IsVarietyIdeal.const_mem {K : Set (Bundled.{w} L.Structure)} {c : L.Term Empty}
    {M : Type w'} [L.Structure M] {I : Set M} (hI : IsVarietyIdeal K c I) :
    c.realize Empty.elim ∈ I := by
  have h0 := hI 0 0 (c.relabel Empty.elim) (isIdealTerm_const K c) Fin.elim0 Fin.elim0
    (fun j ↦ j.elim0)
  rwa [realize_relabel_empty] at h0

/-- The entire carrier `Set.univ : Set M` is a `K`-ideal at `c`. -/
@[simp] theorem isVarietyIdeal_univ (K : Set (Bundled.{w} L.Structure)) (c : L.Term Empty)
    (M : Type w') [L.Structure M] : IsVarietyIdeal K c (Set.univ : Set M) :=
  fun _ _ _ _ _ _ _ ↦ trivial

/-- Binary intersection of `K`-ideals on `M` is a `K`-ideal on `M`. -/
theorem IsVarietyIdeal.inter {K : Set (Bundled.{w} L.Structure)} {c : L.Term Empty} {M : Type w'}
    [L.Structure M] {I₁ I₂ : Set M} (h₁ : IsVarietyIdeal K c I₁) (h₂ : IsVarietyIdeal K c I₂) :
    IsVarietyIdeal K c (I₁ ∩ I₂) :=
  fun n m t ht a b hb ↦ ⟨h₁ n m t ht a b fun j ↦ (hb j).1, h₂ n m t ht a b fun j ↦ (hb j).2⟩

/-- Arbitrary set intersection of `K`-ideals on `M` is a `K`-ideal on `M`. -/
theorem IsVarietyIdeal.sInter {K : Set (Bundled.{w} L.Structure)} {c : L.Term Empty} {M : Type w'}
    [L.Structure M] {S : Set (Set M)} (hS : ∀ I ∈ S, IsVarietyIdeal K c I) :
    IsVarietyIdeal K c (⋂₀ S) :=
  fun n m t ht a b hb I hIS ↦ hS I hIS n m t ht a b fun j ↦ hb j I hIS

private lemma isIdealTerm_iff_satisfiesEquation {K : Set (Bundled.{w} L.Structure)}
    {c : L.Term Empty} {n m : ℕ} {t : L.Term (Fin n ⊕ Fin m)} :
    IsIdealTerm K c t ↔ ∀ A ∈ K, SatisfiesEquation A
      (t.subst (Sum.elim Term.var fun _ ↦ c.relabel Empty.elim)) (c.relabel Empty.elim) := by
  refine forall₂_congr fun A _ ↦ ⟨fun h ↦ satisfiesEquation_iff.mpr fun x ↦ ?_,
    fun h x ↦ ?_⟩
  · rw [Term.realize_subst, realize_relabel_empty]; refine Eq.trans ?_ (h x)
    exact congrArg t.realize
      (funext fun s ↦ Sum.rec (fun _ ↦ rfl) (fun _ ↦ realize_relabel_empty c x) s)
  · have h₀ := satisfiesEquation_iff.mp h x
    rw [Term.realize_subst, realize_relabel_empty] at h₀
    refine Eq.trans ?_ h₀
    exact congrArg t.realize (funext fun s ↦
      Sum.rec (fun _ ↦ rfl) (fun _ ↦ (realize_relabel_empty c x).symm) s)

/-- `IsIdealTerm` is invariant under passing from `K` to `classHSP K`. -/
@[simp] theorem isIdealTerm_classHSP_iff {K : Set (Bundled.{w} L.Structure)} {c : L.Term Empty}
    {n m : ℕ} {t : L.Term (Fin n ⊕ Fin m)} :
    IsIdealTerm (classHSP K) c t ↔ IsIdealTerm K c t := by
  rw [isIdealTerm_iff_satisfiesEquation, isIdealTerm_iff_satisfiesEquation]
  refine ⟨fun h A hA ↦ h A (subset_classHSP K hA), fun h B hB ↦ ?_⟩
  exact mem_modelsFinEquations_iff.mp
    (classHSP_subset_modelsFinEquations_finEquationalTheory K hB)
    ⟨n, t.subst (Sum.elim Term.var fun _ ↦ c.relabel Empty.elim), c.relabel Empty.elim⟩
    (mem_finEquationalTheory_iff.mpr h)

/-- `IsVarietyIdeal` is invariant under replacing `K` by `classHSP K`. -/
@[simp] theorem isVarietyIdeal_classHSP_iff {K : Set (Bundled.{w} L.Structure)} {c : L.Term Empty}
    {M : Type w'} [L.Structure M] {I : Set M} :
    IsVarietyIdeal (classHSP K) c I ↔ IsVarietyIdeal K c I :=
  forall₃_congr fun _ _ _ ↦ imp_congr_left isIdealTerm_classHSP_iff

/-- **Basis Reduction Criterion**: if every member of `B₁` is an ideal term for `K` at `c`, `B₂` is
a basis of ideal terms for `K` at `c`, and on every `A ∈ K` closure under `B₁` implies closure
under `B₂`, then `B₁` is a basis of ideal terms for `K` at `c`. -/
theorem IsBasisOfIdealTerms.of_closure_imp {K : Set (Bundled.{w} L.Structure)} {c : L.Term Empty}
    {B₁ B₂ : Set (PartitionedTerm L)} (hB₁_ideal : ∀ s ∈ B₁, IsIdealTerm K c s.2.2)
    (hB₂ : IsBasisOfIdealTerms K c B₂)
    (himp : ∀ A ∈ K, ∀ I : Set A,
      (∀ s ∈ B₁, IsClosedUnderIdealTerm A I s.2.2) →
        (∀ s ∈ B₂, IsClosedUnderIdealTerm A I s.2.2)) :
    IsBasisOfIdealTerms K c B₁ :=
  ⟨hB₁_ideal, fun A hA I ↦
    ⟨fun hI s hs ↦ hI s.1 s.2.1 s.2.2 (hB₁_ideal s hs),
     fun hcl ↦ (hB₂.2 A hA I).mpr (himp A hA I hcl)⟩⟩
end DefinitionsAndCalculus

/-! ### Ideals vs. Congruence Kernels `Congruence.constClass θ c` -/

section IdealsVsKernels
variable {L : Language.{u, v}}

/-- **Kernel-to-Ideal Compatibility (General Form)**: on any `L`-structure `M` satisfying the
ideal-term equations of `K` at `c`, every congruence kernel `Congruence.constClass θ c` is a
`K`-ideal at `c`. -/
theorem Congruence.isVarietyIdeal_constClass_of_satisfies {K : Set (Bundled.{w} L.Structure)}
    {c : L.Term Empty} {M : Type w'} [L.Structure M]
    (hM : ∀ {n m : ℕ} (t : L.Term (Fin n ⊕ Fin m)), IsIdealTerm K c t →
      ∀ a : Fin n → M, t.realize (Sum.elim a fun _ ↦ c.realize Empty.elim) = c.realize Empty.elim)
    (θ : L.Congruence M) : IsVarietyIdeal K c (Congruence.constClass θ c) := by
  intro n m t ht a b hb
  rw [Congruence.mem_constClass_iff, ← hM t ht a]
  exact θ.realize_term_equiv t fun s ↦
    Sum.rec (fun i ↦ θ.refl (a i)) (fun j ↦ Congruence.mem_constClass_iff.mp (hb j)) s

/-- **Kernel-to-Ideal Compatibility**: for every `A ∈ K` and `θ : L.Congruence A`,
`Congruence.constClass θ c` is a `K`-ideal at `c`. -/
theorem Congruence.isVarietyIdeal_constClass {K : Set (Bundled.{w} L.Structure)} {c : L.Term Empty}
    {A : Bundled.{w} L.Structure} (hA : A ∈ K) (θ : L.Congruence A) :
    IsVarietyIdeal K c (Congruence.constClass θ c) :=
  Congruence.isVarietyIdeal_constClass_of_satisfies (fun _ ht ↦ ht A hA) θ

/-- For every `B ∈ classHSP K` and `θ : L.Congruence B`, `Congruence.constClass θ c` is a `K`-ideal
at `c`. -/
theorem Congruence.isVarietyIdeal_constClass_of_mem_classHSP {K : Set (Bundled.{w} L.Structure)}
    {c : L.Term Empty} {B : Bundled.{w} L.Structure} (hB : B ∈ classHSP K)
    (θ : L.Congruence B) : IsVarietyIdeal K c (Congruence.constClass θ c) :=
  isVarietyIdeal_classHSP_iff.mp (Congruence.isVarietyIdeal_constClass hB θ)

private def idealPairRel {M : Type w} [L.Structure M] (I : Set M) (x y : M) : Prop :=
  ∃ (n m : ℕ) (u : L.Term (Fin n ⊕ Fin m)) (a : Fin n → M) (b₁ b₂ : Fin m → M),
    (∀ j, b₁ j ∈ I) ∧ (∀ j, b₂ j ∈ I) ∧
      x = u.realize (Sum.elim a b₁) ∧ y = u.realize (Sum.elim a b₂)

private lemma idealPairRel_refl {M : Type w} [L.Structure M] (I : Set M) (x : M) :
    idealPairRel (L := L) I x x :=
  ⟨1, 0, Term.var (Sum.inl 0), ![x], Fin.elim0, Fin.elim0,
    fun j ↦ j.elim0, fun j ↦ j.elim0, rfl, rfl⟩

private lemma idealPairRel_funMap {M : Type w} [L.Structure M] (I : Set M) {k : ℕ}
    (f : L.Functions k) {x y : Fin k → M}
    (hxy : ∀ r : Fin k, idealPairRel (L := L) I (x r) (y r)) :
    idealPairRel (L := L) I (Structure.funMap f x) (Structure.funMap f y) := by
  choose n m u a b₁ b₂ hb₁ hb₂ hx hy using hxy
  obtain ⟨N, ⟨eN⟩⟩ := exists_sigma_fin_equiv_ideal k n
  obtain ⟨M', ⟨eM⟩⟩ := exists_sigma_fin_equiv_ideal k m
  let aFlat : Fin N → M := fun idx ↦ a (eN.symm idx).1 (eN.symm idx).2
  let b₁Flat : Fin M' → M := fun idx ↦ b₁ (eM.symm idx).1 (eM.symm idx).2
  let b₂Flat : Fin M' → M := fun idx ↦ b₂ (eM.symm idx).1 (eM.symm idx).2
  refine ⟨N, M',
    Term.func f (fun r ↦ (u r).relabel (Sum.map (fun i ↦ eN ⟨r, i⟩) (fun j ↦ eM ⟨r, j⟩))),
    aFlat, b₁Flat, b₂Flat, fun idx ↦ hb₁ _ _, fun idx ↦ hb₂ _ _, ?_, ?_⟩
  · rw [Term.realize_func]; refine congrArg (Structure.funMap f) (funext fun r ↦ ?_)
    rw [hx r, Term.realize_relabel]
    refine congrArg (u r).realize (funext fun s ↦ ?_)
    rcases s with i | j
    · exact congrArg (fun p : Σ r, Fin (n r) ↦ a p.1 p.2) (eN.symm_apply_apply ⟨r, i⟩).symm
    · exact congrArg (fun p : Σ r, Fin (m r) ↦ b₁ p.1 p.2) (eM.symm_apply_apply ⟨r, j⟩).symm
  · rw [Term.realize_func]; refine congrArg (Structure.funMap f) (funext fun r ↦ ?_)
    rw [hy r, Term.realize_relabel]
    refine congrArg (u r).realize (funext fun s ↦ ?_)
    rcases s with i | j
    · exact congrArg (fun p : Σ r, Fin (n r) ↦ a p.1 p.2) (eN.symm_apply_apply ⟨r, i⟩).symm
    · exact congrArg (fun p : Σ r, Fin (m r) ↦ b₂ p.1 p.2) (eM.symm_apply_apply ⟨r, j⟩).symm

/-- **Mal'cev Ideal–Kernel Construction**: if `K` admits a Mal'cev term `p`, then for every `A`
with `IsMaltsevTermOn L A p` (in particular `A ∈ K` or `A ∈ classHSP K`) and every `K`-ideal
`I : Set A` at `c`, there exists `θ : L.Congruence A` with `Congruence.constClass θ c = I`. -/
theorem IsMaltsevTerm.exists_congruence_constClass_of_isVarietyIdeal
    {K : Set (Bundled.{w} L.Structure)} {p : L.Term (Fin 3)} (hp : IsMaltsevTerm K p)
    {c : L.Term Empty} {A : Type w'} [L.Structure A] (hpA : IsMaltsevTermOn L A p) {I : Set A}
    (hI : IsVarietyIdeal K c I) : ∃ θ : L.Congruence A, Congruence.constClass θ c = I := by
  let θ : L.Congruence A :=
    IsMaltsevTermOn.congruenceOfReflCompat hpA (idealPairRel (L := L) I) (idealPairRel_refl I)
      fun {_} f {_ _} h ↦ idealPairRel_funMap I f h
  refine ⟨θ, Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · rw [Congruence.mem_constClass_iff] at hx
    have hx' : idealPairRel (L := L) I x (c.realize Empty.elim) :=
      (IsMaltsevTermOn.congruenceOfReflCompat_rel hpA (idealPairRel_refl I) _).mp hx
    rcases hx' with ⟨n, m, u, a, b₁, b₂, hb₁, hb₂, rfl, hc_eq⟩
    let u₁ : L.Term (Fin n ⊕ Fin (m + m)) :=
      u.relabel (Sum.map id fun j ↦ finSumFinEquiv (Sum.inl j))
    let u₂ : L.Term (Fin n ⊕ Fin (m + m)) :=
      u.relabel (Sum.map id fun j ↦ finSumFinEquiv (Sum.inr j))
    let t : L.Term (Fin n ⊕ Fin (m + m)) :=
      p.subst ![u₁, u₂, c.relabel Empty.elim]
    have ht : IsIdealTerm K c t := fun B hB xB ↦ by
      rw [Term.realize_subst]
      have heval_u₁ : u₁.realize (Sum.elim xB fun _ ↦ c.realize Empty.elim) =
          u.realize (Sum.elim xB fun _ ↦ c.realize Empty.elim) := by
        rw [Term.realize_relabel]
        exact congrArg u.realize (funext fun s ↦ by rcases s with _ | _ <;> rfl)
      have heval_u₂ : u₂.realize (Sum.elim xB fun _ ↦ c.realize Empty.elim) =
          u.realize (Sum.elim xB fun _ ↦ c.realize Empty.elim) := by
        rw [Term.realize_relabel]
        exact congrArg u.realize (funext fun s ↦ by rcases s with _ | _ <;> rfl)
      have hargs : (fun k : Fin 3 ↦
          (![u₁, u₂, c.relabel Empty.elim] k).realize (Sum.elim xB fun _ ↦ c.realize Empty.elim)) =
          ![u.realize (Sum.elim xB fun _ ↦ c.realize Empty.elim),
            u.realize (Sum.elim xB fun _ ↦ c.realize Empty.elim), c.realize Empty.elim] :=
        funext fun k ↦ by
          fin_cases k
          exacts [heval_u₁, heval_u₂, realize_relabel_empty c _]
      rw [hargs, IsMaltsevTermOn.realize_left (isMaltsevTerm_iff.mp hp B hB)]
    let bComb : Fin (m + m) → A := Sum.elim b₁ b₂ ∘ finSumFinEquiv.symm
    have hbComb : ∀ k : Fin (m + m), bComb k ∈ I := fun k ↦ by
      rcases hsym : finSumFinEquiv.symm k with j | j <;> simp [bComb, hsym, hb₁, hb₂]
    have hmem := hI n (m + m) t ht a bComb hbComb
    have ht_eval : t.realize (Sum.elim a bComb) = u.realize (Sum.elim a b₁) := by
      rw [Term.realize_subst]
      have hu₁ : u₁.realize (Sum.elim a bComb) = u.realize (Sum.elim a b₁) := by
        rw [Term.realize_relabel]
        refine congrArg u.realize (funext fun s ↦ ?_)
        rcases s with i | j
        · rfl
        · change Sum.elim b₁ b₂ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j))) = b₁ j
          rw [finSumFinEquiv.symm_apply_apply]; rfl
      have hu₂ : u₂.realize (Sum.elim a bComb) = c.realize Empty.elim := by
        rw [hc_eq, Term.realize_relabel]
        refine congrArg u.realize (funext fun s ↦ ?_)
        rcases s with i | j
        · rfl
        · change Sum.elim b₁ b₂ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = b₂ j
          rw [finSumFinEquiv.symm_apply_apply]; rfl
      have hargs : (fun k : Fin 3 ↦
          (![u₁, u₂, c.relabel Empty.elim] k).realize (Sum.elim a bComb)) =
          ![u.realize (Sum.elim a b₁), c.realize Empty.elim, c.realize Empty.elim] :=
        funext fun k ↦ by fin_cases k; exacts [hu₁, hu₂, realize_relabel_empty c _]
      rw [hargs, IsMaltsevTermOn.realize_right hpA]
    rwa [ht_eval] at hmem
  · rw [Congruence.mem_constClass_iff, IsMaltsevTermOn.congruenceOfReflCompat_rel hpA]
    exact ⟨0, 1, Term.var (Sum.inr 0), Fin.elim0, ![x], ![c.realize Empty.elim],
      fun j ↦ by rw [Subsingleton.elim j 0]; exact hx,
      fun j ↦ by rw [Subsingleton.elim j 0]; exact hI.const_mem, rfl, rfl⟩

/-- **Chajda–Eigenthaler–Länger Ideal–Kernel Theorem**: if `K` admits a Mal'cev term `p`, then for
every `A ∈ K` and `I : Set A`,
`IsVarietyIdeal K c I ↔ ∃ θ : L.Congruence A, Congruence.constClass θ c = I`. -/
theorem IsMaltsevTerm.isVarietyIdeal_iff_exists_congruence_constClass
    {K : Set (Bundled.{w} L.Structure)} {p : L.Term (Fin 3)} (hp : IsMaltsevTerm K p)
    {c : L.Term Empty} {A : Bundled.{w} L.Structure} (hA : A ∈ K) (I : Set A) :
    IsVarietyIdeal K c I ↔ ∃ θ : L.Congruence A, Congruence.constClass θ c = I :=
  ⟨IsMaltsevTerm.exists_congruence_constClass_of_isVarietyIdeal hp (isMaltsevTerm_iff.mp hp A hA),
   by rintro ⟨θ, rfl⟩; exact Congruence.isVarietyIdeal_constClass hA θ⟩

/-- **Chajda–Eigenthaler–Länger Ideal–Kernel Theorem (`classHSP` form)**: if `K` admits a Mal'cev
term `p`, then on every `B ∈ classHSP K`,
`IsVarietyIdeal K c I ↔ ∃ θ, Congruence.constClass θ c = I`. -/
theorem IsMaltsevTerm.isVarietyIdeal_iff_exists_congruence_constClass_of_mem_classHSP
    {K : Set (Bundled.{w} L.Structure)} {p : L.Term (Fin 3)} (hp : IsMaltsevTerm K p)
    {c : L.Term Empty} {B : Bundled.{w} L.Structure} (hB : B ∈ classHSP K) (I : Set B) :
    IsVarietyIdeal K c I ↔ ∃ θ : L.Congruence B, Congruence.constClass θ c = I :=
  ⟨IsMaltsevTerm.exists_congruence_constClass_of_isVarietyIdeal hp
      (hp.isMaltsevTermOn_of_mem_classHSP hB),
   by rintro ⟨θ, rfl⟩; exact Congruence.isVarietyIdeal_constClass_of_mem_classHSP hB θ⟩

/-- **Chajda–Eigenthaler–Länger Ideal–Kernel Theorem (Variety Form)**: over an algebraic language
`L`, if `V` is a congruence-permutable equational variety in universe `max u w`, then on every
`A ∈ V`, `V`-ideals at `c` coincide with congruence kernels `Congruence.constClass θ c`. -/
theorem IsEquationalVariety.isVarietyIdeal_iff_exists_congruence_constClass [L.IsAlgebraic]
    {V : Set (Bundled.{max u w} L.Structure)} (hV : IsEquationalVariety V)
    (hperm : IsCongruencePermutableClass V) (c : L.Term Empty)
    {A : Bundled.{max u w} L.Structure} (hA : A ∈ V) (I : Set A) :
    IsVarietyIdeal V c I ↔ ∃ θ : L.Congruence A, Congruence.constClass θ c = I := by
  obtain ⟨p, hp⟩ := hV.isCongruencePermutableClass_iff.mp hperm
  exact IsMaltsevTerm.isVarietyIdeal_iff_exists_congruence_constClass hp hA I
end IdealsVsKernels

/-! ### Explicit Basis of Ideal Terms & Canonical Congruence Formula -/

section PermutableWeaklyRegularBasis
variable {L : Language.{u, v}}

/-- Generator `(0)` of `permutableWeaklyRegularIdealBasis`: the `(0, 0)`-ary constant term `c`. -/
@[expose] def pwrIdealConstTerm (c : L.Term Empty) : PartitionedTerm L :=
  ⟨0, 0, c.relabel Empty.elim⟩

theorem pwrIdealConstTerm_def (c : L.Term Empty) :
    pwrIdealConstTerm c = ⟨0, 0, c.relabel Empty.elim⟩ := by rfl

/-- Generator `(i)` of `permutableWeaklyRegularIdealBasis` for `m : ℕ` (`0 < m`),
`f : L.Functions m`, and `i : Fin n`: the `(m * 2, m * n)`-ary term (via `finProdFinEquiv`)
representing `t_i(f(t(x_j, x_j', y_{j, *})_{j < m}), f(x_0', ..., x_{m-1}'))`. -/
@[expose] def pwrIdealFunTerm {n : ℕ} (tbin : Fin n → L.Term (Fin 2))
    (trecon : L.Term (Fin (n + 2))) {m : ℕ} (f : L.Functions m) (i : Fin n) : PartitionedTerm L :=
  let xVar : Fin m → L.Term (Fin (m * 2) ⊕ Fin (m * n)) :=
    fun j ↦ Term.var (Sum.inl (finProdFinEquiv (j, 0)))
  let x'Var : Fin m → L.Term (Fin (m * 2) ⊕ Fin (m * n)) :=
    fun j ↦ Term.var (Sum.inl (finProdFinEquiv (j, 1)))
  let yVar : Fin m → Fin n → L.Term (Fin (m * 2) ⊕ Fin (m * n)) :=
    fun j r ↦ Term.var (Sum.inr (finProdFinEquiv (j, r)))
  let argL : Fin m → L.Term (Fin (m * 2) ⊕ Fin (m * n)) :=
    fun j ↦ trecon.subst (Fin.cons (xVar j) (Fin.cons (x'Var j) (yVar j)))
  ⟨m * 2, m * n, (tbin i).subst ![Term.func f argL, Term.func f x'Var]⟩

theorem pwrIdealFunTerm_def {n : ℕ} (tbin : Fin n → L.Term (Fin 2))
    (trecon : L.Term (Fin (n + 2))) {m : ℕ} (f : L.Functions m) (i : Fin n) :
    pwrIdealFunTerm tbin trecon f i =
      ⟨m * 2, m * n, (tbin i).subst
        ![Term.func f (fun j ↦ trecon.subst
            (Fin.cons (Term.var (Sum.inl (finProdFinEquiv (j, 0))))
              (Fin.cons (Term.var (Sum.inl (finProdFinEquiv (j, 1))))
                fun r ↦ Term.var (Sum.inr (finProdFinEquiv (j, r)))))),
          Term.func f (fun j ↦ Term.var (Sum.inl (finProdFinEquiv (j, 1))))]⟩ := by rfl

/-- Generator `(ii)` of `permutableWeaklyRegularIdealBasis`: the `(1, n)`-ary term
`t(x_0, c, y_0, ..., y_{n-1})`. -/
@[expose] def pwrIdealReconTerm (c : L.Term Empty) {n : ℕ} (trecon : L.Term (Fin (n + 2))) :
    PartitionedTerm L :=
  ⟨1, n, trecon.subst (Fin.cons (Term.var (Sum.inl 0))
    (Fin.cons (c.relabel Empty.elim) fun r ↦ Term.var (Sum.inr r)))⟩

theorem pwrIdealReconTerm_def (c : L.Term Empty) {n : ℕ} (trecon : L.Term (Fin (n + 2))) :
    pwrIdealReconTerm c trecon =
      ⟨1, n, trecon.subst (Fin.cons (Term.var (Sum.inl 0))
        (Fin.cons (c.relabel Empty.elim) fun r ↦ Term.var (Sum.inr r)))⟩ := by rfl

/-- Generator `(iii)` of `permutableWeaklyRegularIdealBasis` at `i : Fin n`: the `(0, 1)`-ary term
`t_i(y_0, c)`. -/
@[expose] def pwrIdealBinTerm (c : L.Term Empty) {n : ℕ} (tbin : Fin n → L.Term (Fin 2))
    (i : Fin n) : PartitionedTerm L :=
  ⟨0, 1, (tbin i).subst ![Term.var (Sum.inr 0), c.relabel Empty.elim]⟩

theorem pwrIdealBinTerm_def (c : L.Term Empty) {n : ℕ} (tbin : Fin n → L.Term (Fin 2))
    (i : Fin n) :
    pwrIdealBinTerm c tbin i =
      ⟨0, 1, (tbin i).subst ![Term.var (Sum.inr 0), c.relabel Empty.elim]⟩ := by rfl

/-- **Chajda–Eigenthaler–Länger Explicit Ideal Basis**: the set of partitioned ideal terms `(0)`,
`(i)` (for `0 < m`, `f : L.Functions m`, `i : Fin n`), `(ii)`, and `(iii)` associated to
`(c, tbin, trecon)`. -/
def permutableWeaklyRegularIdealBasis (c : L.Term Empty) {n : ℕ}
    (tbin : Fin n → L.Term (Fin 2)) (trecon : L.Term (Fin (n + 2))) : Set (PartitionedTerm L) :=
  {pwrIdealConstTerm c, pwrIdealReconTerm c trecon} ∪
  {s | ∃ (m : ℕ) (_ : 0 < m) (f : L.Functions m) (i : Fin n),
    s = pwrIdealFunTerm tbin trecon f i} ∪
  Set.range (pwrIdealBinTerm c tbin)

theorem permutableWeaklyRegularIdealBasis_def (c : L.Term Empty) {n : ℕ}
    (tbin : Fin n → L.Term (Fin 2)) (trecon : L.Term (Fin (n + 2))) :
    permutableWeaklyRegularIdealBasis c tbin trecon =
      {pwrIdealConstTerm c, pwrIdealReconTerm c trecon} ∪
      {s | ∃ (m : ℕ) (_ : 0 < m) (f : L.Functions m) (i : Fin n),
        s = pwrIdealFunTerm tbin trecon f i} ∪
      Set.range (pwrIdealBinTerm c tbin) := by rfl

private lemma realize_pwrIdealFunTerm {M : Type w} [L.Structure M] {n : ℕ}
    (tbin : Fin n → L.Term (Fin 2)) (trecon : L.Term (Fin (n + 2))) {m : ℕ} (f : L.Functions m)
    (i : Fin n) (a : Fin (m * 2) → M) (b : Fin (m * n) → M) :
    (pwrIdealFunTerm tbin trecon f i).2.2.realize (Sum.elim a b) =
      (tbin i).realize
        ![Structure.funMap f (fun j ↦ trecon.realize
            (Fin.cons (a (finProdFinEquiv (j, 0)))
              (Fin.cons (a (finProdFinEquiv (j, 1))) fun r ↦ b (finProdFinEquiv (j, r))))),
          Structure.funMap f (fun j ↦ a (finProdFinEquiv (j, 1)))] := by
  dsimp [pwrIdealFunTerm]; rw [Term.realize_subst]
  refine congrArg (tbin i).realize (funext fun k ↦ ?_)
  fin_cases k
  · refine congrArg (Structure.funMap f) (funext fun j ↦ ?_)
    rw [Term.realize_subst]
    exact congrArg trecon.realize (funext (Fin.cases rfl (Fin.cases rfl fun _ ↦ rfl)))
  · rfl

private lemma realize_pwrIdealReconTerm {M : Type w} [L.Structure M] (c : L.Term Empty) {n : ℕ}
    (trecon : L.Term (Fin (n + 2))) (a : Fin 1 → M) (b : Fin n → M) :
    (pwrIdealReconTerm c trecon).2.2.realize (Sum.elim a b) =
      trecon.realize (Fin.cons (a 0) (Fin.cons (c.realize Empty.elim) b)) := by
  dsimp [pwrIdealReconTerm]; rw [Term.realize_subst]
  exact congrArg trecon.realize
    (funext (Fin.cases rfl (Fin.cases (realize_relabel_empty c _) fun _ ↦ rfl)))

private lemma realize_pwrIdealBinTerm {M : Type w} [L.Structure M] (c : L.Term Empty) {n : ℕ}
    (tbin : Fin n → L.Term (Fin 2)) (i : Fin n) (a : Fin 0 → M) (b : Fin 1 → M) :
    (pwrIdealBinTerm c tbin i).2.2.realize (Sum.elim a b) =
      (tbin i).realize ![b 0, c.realize Empty.elim] := by
  dsimp [pwrIdealBinTerm]; rw [Term.realize_subst]
  exact congrArg (tbin i).realize
    (funext fun k ↦ by fin_cases k; exacts [rfl, realize_relabel_empty c _])

@[simp, grind =]
theorem isClosedUnderIdealTerm_pwrIdealConstTerm_iff {M : Type w} [L.Structure M] {I : Set M}
    (c : L.Term Empty) :
    IsClosedUnderIdealTerm M I (pwrIdealConstTerm c).2.2 ↔ c.realize Empty.elim ∈ I := by
  rw [pwrIdealConstTerm_def, isClosedUnderIdealTerm_iff]
  exact ⟨fun h ↦ by
      simpa only [realize_relabel_empty] using h Fin.elim0 Fin.elim0 (fun j ↦ j.elim0),
    fun h a b _ ↦ by simpa only [realize_relabel_empty] using h⟩

@[grind =]
theorem isClosedUnderIdealTerm_pwrIdealFunTerm_iff {M : Type w} [L.Structure M] {I : Set M}
    {n : ℕ} (tbin : Fin n → L.Term (Fin 2)) (trecon : L.Term (Fin (n + 2))) {m : ℕ}
    (f : L.Functions m) (i : Fin n) :
    IsClosedUnderIdealTerm M I (pwrIdealFunTerm tbin trecon f i).2.2 ↔
      ∀ (u v : Fin m → M) (y : Fin m → Fin n → M), (∀ j r, y j r ∈ I) →
        (tbin i).realize
          ![Structure.funMap f (fun j ↦ trecon.realize (Fin.cons (u j) (Fin.cons (v j) (y j)))),
            Structure.funMap f v] ∈ I := by
  change (∀ (a : Fin (m * 2) → M) (b : Fin (m * n) → M), (∀ idx, b idx ∈ I) →
    (pwrIdealFunTerm tbin trecon f i).2.2.realize (Sum.elim a b) ∈ I) ↔ _
  refine ⟨fun h u v y hy ↦ ?_, fun h a b hb ↦ ?_⟩
  · let aFn : Fin m × Fin 2 → M := fun p ↦ match p.2 with | 0 => u p.1 | 1 => v p.1
    let bFn : Fin m × Fin n → M := fun p ↦ y p.1 p.2
    let aPair : Fin (m * 2) → M := aFn ∘ finProdFinEquiv.symm
    let bPair : Fin (m * n) → M := bFn ∘ finProdFinEquiv.symm
    have hcl := h aPair bPair fun idx ↦ hy _ _
    rw [realize_pwrIdealFunTerm] at hcl
    have ha0 : ∀ j : Fin m, aPair (finProdFinEquiv (j, 0)) = u j := fun j ↦
      congrArg aFn (finProdFinEquiv.symm_apply_apply (j, 0))
    have ha1 : ∀ j : Fin m, aPair (finProdFinEquiv (j, 1)) = v j := fun j ↦
      congrArg aFn (finProdFinEquiv.symm_apply_apply (j, 1))
    have hb0 : ∀ (j : Fin m) (r : Fin n), bPair (finProdFinEquiv (j, r)) = y j r := fun j r ↦
      congrArg bFn (finProdFinEquiv.symm_apply_apply (j, r))
    have hL : (fun j : Fin m ↦ trecon.realize
        (Fin.cons (aPair (finProdFinEquiv (j, 0)))
          (Fin.cons (aPair (finProdFinEquiv (j, 1)))
            fun r ↦ bPair (finProdFinEquiv (j, r))))) =
        fun j ↦ trecon.realize (Fin.cons (u j) (Fin.cons (v j) (y j))) :=
      funext fun j ↦ by rw [ha0 j, ha1 j, show (fun r ↦ bPair (finProdFinEquiv (j, r))) = y j from
        funext (hb0 j)]
    have hR : (fun j : Fin m ↦ aPair (finProdFinEquiv (j, 1))) = v := funext ha1
    rwa [hL, hR] at hcl
  · rw [realize_pwrIdealFunTerm]
    exact h (fun j ↦ a (finProdFinEquiv (j, 0))) (fun j ↦ a (finProdFinEquiv (j, 1)))
      (fun j r ↦ b (finProdFinEquiv (j, r))) fun j r ↦ hb _

@[grind =]
theorem isClosedUnderIdealTerm_pwrIdealReconTerm_iff {M : Type w} [L.Structure M] {I : Set M}
    (c : L.Term Empty) {n : ℕ} (trecon : L.Term (Fin (n + 2))) :
    IsClosedUnderIdealTerm M I (pwrIdealReconTerm c trecon).2.2 ↔
      ∀ (x : M) (b : Fin n → M), (∀ j, b j ∈ I) →
        trecon.realize (Fin.cons x (Fin.cons (c.realize Empty.elim) b)) ∈ I := by
  change (∀ (a : Fin 1 → M) (b : Fin n → M), (∀ j, b j ∈ I) →
    (pwrIdealReconTerm c trecon).2.2.realize (Sum.elim a b) ∈ I) ↔ _
  refine ⟨fun h x b hb ↦ ?_, fun h a b hb ↦ ?_⟩
  · simpa only [realize_pwrIdealReconTerm, Matrix.cons_val_zero] using h ![x] b hb
  · rw [realize_pwrIdealReconTerm]; exact h (a 0) b hb

@[grind =]
theorem isClosedUnderIdealTerm_pwrIdealBinTerm_iff {M : Type w} [L.Structure M] {I : Set M}
    (c : L.Term Empty) {n : ℕ} (tbin : Fin n → L.Term (Fin 2)) (i : Fin n) :
    IsClosedUnderIdealTerm M I (pwrIdealBinTerm c tbin i).2.2 ↔
      ∀ y ∈ I, (tbin i).realize ![y, c.realize Empty.elim] ∈ I := by
  change (∀ (a : Fin 0 → M) (b : Fin 1 → M), (∀ j, b j ∈ I) →
    (pwrIdealBinTerm c tbin i).2.2.realize (Sum.elim a b) ∈ I) ↔ _
  refine ⟨fun h y hy ↦ ?_, fun h a b hb ↦ ?_⟩
  · simpa only [realize_pwrIdealBinTerm, Matrix.cons_val_zero] using
      h Fin.elim0 ![y] fun (j : Fin 1) ↦ by rw [Subsingleton.elim j 0]; exact hy
  · rw [realize_pwrIdealBinTerm]; exact h (b 0) (hb 0)

/-- Every generator in `permutableWeaklyRegularIdealBasis c tbin trecon` is an ideal term for `K`
at `c` whenever `IsPermutableWeaklyRegularTerms K c tbin trecon` holds. -/
theorem isIdealTerm_of_mem_permutableWeaklyRegularIdealBasis
    {K : Set (Bundled.{w} L.Structure)} {c : L.Term Empty} {n : ℕ}
    {tbin : Fin n → L.Term (Fin 2)} {trecon : L.Term (Fin (n + 2))}
    (ht : IsPermutableWeaklyRegularTerms K c tbin trecon)
    {s : PartitionedTerm L} (hs : s ∈ permutableWeaklyRegularIdealBasis c tbin trecon) :
    IsIdealTerm K c s.2.2 := by
  rcases hs with ((rfl | rfl) | ⟨m, _, f, i, rfl⟩) | ⟨i, rfl⟩
  · exact isIdealTerm_const K c
  · intro A hA x
    exact (realize_pwrIdealReconTerm c trecon x _).trans
      ((isPermutableWeaklyRegularTerms_iff.mp ht A hA).realize_trecon_const _ _)
  · intro A hA x
    have hA' := isPermutableWeaklyRegularTerms_iff.mp ht A hA
    refine (realize_pwrIdealFunTerm tbin trecon f i x _).trans ?_
    have hinner : (fun j : Fin m ↦ trecon.realize
        (Fin.cons (x (finProdFinEquiv (j, 0)))
          (Fin.cons (x (finProdFinEquiv (j, 1))) fun _ ↦ (c.realize Empty.elim : A)))) =
        fun j ↦ x (finProdFinEquiv (j, 1)) :=
      funext fun j ↦ hA'.realize_trecon_const _ _
    rw [hinner, hA'.realize_tbin_self]
  · intro A hA x
    exact (realize_pwrIdealBinTerm c tbin i x _).trans
      ((isPermutableWeaklyRegularTerms_iff.mp ht A hA).realize_tbin_self i _)

section CongruenceFormula
variable {M : Type w} [L.Structure M] {c : L.Term Empty} {n : ℕ}
  {tbin : Fin n → L.Term (Fin 2)} {trecon : L.Term (Fin (n + 2))}

private lemma idealBinRel_refl (hM : IsPermutableWeaklyRegularTermsOn L M c tbin trecon)
    {I : Set M}
    (hI : ∀ s ∈ permutableWeaklyRegularIdealBasis c tbin trecon,
      IsClosedUnderIdealTerm M I s.2.2)
    (x : M) (i : Fin n) : (tbin i).realize ![x, x] ∈ I := by
  have hcI : c.realize Empty.elim ∈ I := by
    have h0 := hI (pwrIdealConstTerm c) (.inl (.inl (.inl rfl))) Fin.elim0 Fin.elim0
      (fun j ↦ j.elim0)
    simpa only [pwrIdealConstTerm, realize_relabel_empty] using h0
  rw [hM.realize_tbin_self i x]; exact hcI

private lemma idealBinRel_funMap (hM : IsPermutableWeaklyRegularTermsOn L M c tbin trecon)
    {I : Set M}
    (hI : ∀ s ∈ permutableWeaklyRegularIdealBasis c tbin trecon,
      IsClosedUnderIdealTerm M I s.2.2)
    {m : ℕ} (f : L.Functions m) {u v : Fin m → M}
    (huv : ∀ (j : Fin m) (i : Fin n), (tbin i).realize ![u j, v j] ∈ I) (i : Fin n) :
    (tbin i).realize ![Structure.funMap f u, Structure.funMap f v] ∈ I := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have huv_eq : u = v := funext fun j ↦ j.elim0
    rw [huv_eq]; exact idealBinRel_refl hM hI _ i
  · let aFn : Fin m × Fin 2 → M := fun p ↦ match p.2 with | 0 => u p.1 | 1 => v p.1
    let bFn : Fin m × Fin n → M := fun p ↦ (tbin p.2).realize ![u p.1, v p.1]
    let aPair : Fin (m * 2) → M := aFn ∘ finProdFinEquiv.symm
    let bPair : Fin (m * n) → M := bFn ∘ finProdFinEquiv.symm
    have hbPair : ∀ idx, bPair idx ∈ I := fun idx ↦ huv _ _
    have hcl : (pwrIdealFunTerm tbin trecon f i).2.2.realize (Sum.elim aPair bPair) ∈ I :=
      hI (pwrIdealFunTerm tbin trecon f i) (.inl (.inr ⟨m, hm, f, i, rfl⟩)) aPair bPair hbPair
    rw [realize_pwrIdealFunTerm] at hcl
    have ha0 : ∀ j : Fin m, aPair (finProdFinEquiv (j, 0)) = u j := fun j ↦
      congrArg aFn (finProdFinEquiv.symm_apply_apply (j, 0))
    have ha1 : ∀ j : Fin m, aPair (finProdFinEquiv (j, 1)) = v j := fun j ↦
      congrArg aFn (finProdFinEquiv.symm_apply_apply (j, 1))
    have hb : ∀ (j : Fin m) (r : Fin n),
        bPair (finProdFinEquiv (j, r)) = (tbin r).realize ![u j, v j] := fun j r ↦
      congrArg bFn (finProdFinEquiv.symm_apply_apply (j, r))
    have hL : (fun j : Fin m ↦ trecon.realize
        (Fin.cons (aPair (finProdFinEquiv (j, 0)))
          (Fin.cons (aPair (finProdFinEquiv (j, 1)))
            fun r ↦ bPair (finProdFinEquiv (j, r))))) = u := funext fun j ↦ by
      rw [ha0 j, ha1 j, show (fun r ↦ bPair (finProdFinEquiv (j, r))) =
        fun r ↦ (tbin r).realize ![u j, v j] from funext (hb j)]
      exact hM.realize_trecon_tbin (u j) (v j)
    have hR : (fun j : Fin m ↦ aPair (finProdFinEquiv (j, 1))) = v := funext ha1
    rwa [hL, hR] at hcl

/-- **Canonical Congruence Formula from an Ideal**: on any `M` satisfying
`IsPermutableWeaklyRegularTermsOn L M c tbin trecon`, for any subset `I : Set M` closed under
`permutableWeaklyRegularIdealBasis c tbin trecon`, the relation
`fun x y ↦ ∀ i : Fin n, (tbin i).realize ![x, y] ∈ I` is a bundled `L`-congruence on `M`. -/
def congruenceOfIdeal (hM : IsPermutableWeaklyRegularTermsOn L M c tbin trecon) (I : Set M)
    (hI : ∀ s ∈ permutableWeaklyRegularIdealBasis c tbin trecon,
      IsClosedUnderIdealTerm M I s.2.2) : L.Congruence M :=
  IsMaltsevTermOn.congruenceOfReflCompat hM.isMaltsevTermOn
    (fun x y ↦ ∀ i : Fin n, (tbin i).realize ![x, y] ∈ I)
    (idealBinRel_refl hM hI) (fun {_} f {_ _} huv ↦ idealBinRel_funMap hM hI f huv)

theorem congruenceOfIdeal_def (hM : IsPermutableWeaklyRegularTermsOn L M c tbin trecon)
    (I : Set M)
    (hI : ∀ s ∈ permutableWeaklyRegularIdealBasis c tbin trecon,
      IsClosedUnderIdealTerm M I s.2.2) :
    (congruenceOfIdeal hM I hI : M → M → Prop) =
      fun x y ↦ ∀ i : Fin n, (tbin i).realize ![x, y] ∈ I :=
  IsMaltsevTermOn.congruenceOfReflCompat_def hM.isMaltsevTermOn _
    (idealBinRel_refl hM hI) (fun {_} f {_ _} huv ↦ idealBinRel_funMap hM hI f huv)

@[simp, grind =] theorem congruenceOfIdeal_rel
    (hM : IsPermutableWeaklyRegularTermsOn L M c tbin trecon) {I : Set M}
    (hI : ∀ s ∈ permutableWeaklyRegularIdealBasis c tbin trecon,
      IsClosedUnderIdealTerm M I s.2.2)
    {x y : M} : congruenceOfIdeal hM I hI x y ↔ ∀ i : Fin n, (tbin i).realize ![x, y] ∈ I :=
  IsMaltsevTermOn.congruenceOfReflCompat_rel hM.isMaltsevTermOn
    (idealBinRel_refl hM hI) (fun {_} f {_ _} huv ↦ idealBinRel_funMap hM hI f huv)

/-- **Canonical Congruence Kernel Recovery**:
`Congruence.constClass (congruenceOfIdeal hM I hI) c = I`. -/
@[simp] theorem constClass_congruenceOfIdeal
    (hM : IsPermutableWeaklyRegularTermsOn L M c tbin trecon) (I : Set M)
    (hI : ∀ s ∈ permutableWeaklyRegularIdealBasis c tbin trecon,
      IsClosedUnderIdealTerm M I s.2.2) :
    Congruence.constClass (congruenceOfIdeal hM I hI) c = I := by
  ext x; rw [Congruence.mem_constClass_iff, congruenceOfIdeal_rel]
  refine ⟨fun hx ↦ ?_, fun hx i ↦ ?_⟩
  · have hcl : (pwrIdealReconTerm c trecon).2.2.realize
        (Sum.elim ![x] fun r ↦ (tbin r).realize ![x, c.realize Empty.elim]) ∈ I :=
      hI (pwrIdealReconTerm c trecon) (.inl (.inl (.inr rfl)))
        ![x] (fun r ↦ (tbin r).realize ![x, c.realize Empty.elim]) hx
    rwa [realize_pwrIdealReconTerm, Matrix.cons_val_zero,
      hM.realize_trecon_tbin x (c.realize Empty.elim)] at hcl
  · have hcl : (pwrIdealBinTerm c tbin i).2.2.realize (Sum.elim Fin.elim0 ![x]) ∈ I :=
      hI (pwrIdealBinTerm c tbin i) (.inr ⟨i, rfl⟩) Fin.elim0 ![x]
        fun (j : Fin 1) ↦ by rw [Subsingleton.elim j 0]; exact hx
    rwa [realize_pwrIdealBinTerm, Matrix.cons_val_zero] at hcl

/-- **Canonical Congruence Uniqueness**: `congruenceOfIdeal hM I hI` is the unique congruence
`θ : L.Congruence M` satisfying `Congruence.constClass θ c = I`. -/
theorem eq_congruenceOfIdeal_of_constClass_eq
    (hM : IsPermutableWeaklyRegularTermsOn L M c tbin trecon) {I : Set M}
    (hI : ∀ s ∈ permutableWeaklyRegularIdealBasis c tbin trecon,
      IsClosedUnderIdealTerm M I s.2.2)
    {θ : L.Congruence M} (hθ : Congruence.constClass θ c = I) : θ = congruenceOfIdeal hM I hI :=
  isWeaklyRegularAt_iff.mp hM.isWeaklyRegularAt θ (congruenceOfIdeal hM I hI)
    (hθ.trans (constClass_congruenceOfIdeal hM I hI).symm)

/-- **Unique Congruence with Prescribed Kernel (`∃!` Form)**: for any `I : Set M` closed under
`permutableWeaklyRegularIdealBasis c tbin trecon`, there exists a unique congruence
`θ : L.Congruence M` with `Congruence.constClass θ c = I`, namely `congruenceOfIdeal hM I hI`. -/
theorem existsUnique_congruence_constClass_eq
    (hM : IsPermutableWeaklyRegularTermsOn L M c tbin trecon) {I : Set M}
    (hI : ∀ s ∈ permutableWeaklyRegularIdealBasis c tbin trecon,
      IsClosedUnderIdealTerm M I s.2.2) :
    ∃! θ : L.Congruence M, Congruence.constClass θ c = I :=
  ⟨congruenceOfIdeal hM I hI, constClass_congruenceOfIdeal hM I hI,
   fun _ hθ ↦ eq_congruenceOfIdeal_of_constClass_eq hM hI hθ⟩

/-- Bundled congruence associated directly to a `K`-ideal `I : Set A` (`A ∈ K`) when
`IsPermutableWeaklyRegularTerms K c tbin trecon` holds. -/
def congruenceOfVarietyIdeal {K : Set (Bundled.{w} L.Structure)}
    (ht : IsPermutableWeaklyRegularTerms K c tbin trecon) {A : Bundled.{w} L.Structure}
    (hA : A ∈ K) (I : Set A) (hI : IsVarietyIdeal K c I) : L.Congruence A :=
  congruenceOfIdeal (isPermutableWeaklyRegularTerms_iff.mp ht A hA) I fun s hs ↦
    hI s.1 s.2.1 s.2.2 (isIdealTerm_of_mem_permutableWeaklyRegularIdealBasis ht hs)

theorem congruenceOfVarietyIdeal_def {K : Set (Bundled.{w} L.Structure)}
    (ht : IsPermutableWeaklyRegularTerms K c tbin trecon) {A : Bundled.{w} L.Structure}
    (hA : A ∈ K) (I : Set A) (hI : IsVarietyIdeal K c I) :
    (congruenceOfVarietyIdeal ht hA I hI : A → A → Prop) =
      fun x y ↦ ∀ i : Fin n, (tbin i).realize ![x, y] ∈ I :=
  congruenceOfIdeal_def _ _ _

@[simp, grind =] theorem congruenceOfVarietyIdeal_rel {K : Set (Bundled.{w} L.Structure)}
    (ht : IsPermutableWeaklyRegularTerms K c tbin trecon) {A : Bundled.{w} L.Structure}
    (hA : A ∈ K) {I : Set A} (hI : IsVarietyIdeal K c I) {x y : A} :
    congruenceOfVarietyIdeal ht hA I hI x y ↔ ∀ i : Fin n, (tbin i).realize ![x, y] ∈ I :=
  congruenceOfIdeal_rel _ _

@[simp] theorem constClass_congruenceOfVarietyIdeal {K : Set (Bundled.{w} L.Structure)}
    (ht : IsPermutableWeaklyRegularTerms K c tbin trecon) {A : Bundled.{w} L.Structure}
    (hA : A ∈ K) (I : Set A) (hI : IsVarietyIdeal K c I) :
    Congruence.constClass (congruenceOfVarietyIdeal ht hA I hI) c = I :=
  constClass_congruenceOfIdeal (isPermutableWeaklyRegularTerms_iff.mp ht A hA) I _

/-- Unique congruence existence (`∃!`) for any `K`-ideal `I : Set A` (`A ∈ K`) under
`IsPermutableWeaklyRegularTerms K c tbin trecon`. -/
theorem existsUnique_congruence_constClass_eq_of_isVarietyIdeal
    {K : Set (Bundled.{w} L.Structure)} (ht : IsPermutableWeaklyRegularTerms K c tbin trecon)
    {A : Bundled.{w} L.Structure} (hA : A ∈ K) {I : Set A} (hI : IsVarietyIdeal K c I) :
    ∃! θ : L.Congruence A, Congruence.constClass θ c = I :=
  existsUnique_congruence_constClass_eq (isPermutableWeaklyRegularTerms_iff.mp ht A hA) fun s hs ↦
    hI s.1 s.2.1 s.2.2 (isIdealTerm_of_mem_permutableWeaklyRegularIdealBasis ht hs)
end CongruenceFormula

/-- **Chajda–Eigenthaler–Länger Explicit Ideal Basis Theorem**: under
`IsPermutableWeaklyRegularTerms K c tbin trecon`, `permutableWeaklyRegularIdealBasis c tbin trecon`
is a basis of ideal terms for `K` at `c`. -/
theorem isBasisOfIdealTerms_permutableWeaklyRegularIdealBasis
    {K : Set (Bundled.{w} L.Structure)} {c : L.Term Empty} {n : ℕ}
    {tbin : Fin n → L.Term (Fin 2)} {trecon : L.Term (Fin (n + 2))}
    (ht : IsPermutableWeaklyRegularTerms K c tbin trecon) :
    IsBasisOfIdealTerms K c (permutableWeaklyRegularIdealBasis c tbin trecon) :=
  ⟨fun _ hs ↦ isIdealTerm_of_mem_permutableWeaklyRegularIdealBasis ht hs,
   fun A hA I ↦
     ⟨fun hI s hs ↦
        hI s.1 s.2.1 s.2.2 (isIdealTerm_of_mem_permutableWeaklyRegularIdealBasis ht hs),
      fun hcl ↦ by
        have hA' := isPermutableWeaklyRegularTerms_iff.mp ht A hA
        rw [← constClass_congruenceOfIdeal hA' I hcl]
        exact Congruence.isVarietyIdeal_constClass hA (congruenceOfIdeal hA' I hcl)⟩⟩
end PermutableWeaklyRegularBasis

/-! ### Ring Witnesses and Sharpness Counterexample for Mal'cev Permutability -/

section SeparationAndSharpness

private lemma exists_commRing_of_mem_commRingClass {R : Type w} {str : Language.ring.Structure R}
    (hA : Bundled.mk R str ∈ commRingClass.{w}) :
    ∃ inst : CommRing R, (@Ring.compatibleRingOfRing R
      inst.toAdd inst.toMul inst.toNeg inst.toOne inst.toZero).toStructure = str :=
  mem_commRingClass_iff.mp hA

/-- Over `commRingClass` with constant `0`, the `(1, 1)`-ary product `x₀ * y₀` is an ideal term. -/
theorem isIdealTerm_commRing_mul :
    IsIdealTerm commRingClass.{w} (0 : Language.ring.Term Empty)
      (Term.var (Sum.inl 0) * Term.var (Sum.inr 0) : Language.ring.Term (Fin 1 ⊕ Fin 1)) := by
  rintro ⟨R, str⟩ hA x
  obtain ⟨instCR, rfl⟩ := exists_commRing_of_mem_commRingClass hA
  let _ : CommRing R := instCR
  let _ : Ring.CompatibleRing R :=
    @Ring.compatibleRingOfRing R instCR.toAdd instCR.toMul instCR.toNeg instCR.toOne instCR.toZero
  simp only [Ring.realize_mul, Ring.realize_zero, Term.realize_var]
  exact mul_zero (x 0)

/-- Over `commRingClass.{w}` with constant `0`, `x₀ + 1` is *not* an ideal term. -/
theorem not_isIdealTerm_commRing_add_one :
    ¬ IsIdealTerm commRingClass.{w} (0 : Language.ring.Term Empty)
      (Term.var (Sum.inl 0) + 1 : Language.ring.Term (Fin 1 ⊕ Fin 0)) := by
  intro h
  let _ : Ring.CompatibleRing (ULift.{w} ℤ) := Ring.compatibleRingOfRing (ULift.{w} ℤ)
  have hZ : Bundled.of (c := Language.ring.Structure) (ULift.{w} ℤ) ∈ commRingClass.{w} :=
    mem_commRingClass_iff.mpr ⟨(inferInstance : CommRing (ULift.{w} ℤ)), rfl⟩
  have h01 := isIdealTerm_iff.mp h (Bundled.of (c := Language.ring.Structure) (ULift.{w} ℤ)) hZ
    ![ULift.up (0 : ℤ)]
  change @Term.realize Language.ring (ULift.{w} ℤ) _ _
      (Sum.elim (![ULift.up (0 : ℤ)] : Fin 1 → ULift.{w} ℤ) fun _ : Fin 0 ↦
        @Term.realize Language.ring (ULift.{w} ℤ) _ Empty Empty.elim 0)
      (Term.var (Sum.inl 0) + 1) =
    @Term.realize Language.ring (ULift.{w} ℤ) _ Empty Empty.elim 0 at h01
  rw [Ring.realize_add, Term.realize_var, Ring.realize_one, Ring.realize_zero,
    Sum.elim_inl, Matrix.cons_val_zero] at h01
  have h01' : (0 : ℤ) + 1 = 0 := congrArg ULift.down h01
  omega

/-- Every ring-theoretic ideal `J : Ideal R` of a commutative ring `R` is a variety ideal for
`commRingClass` at `0`. -/
theorem isVarietyIdeal_of_ideal_commRing (R : Type w) [CommRing R] [Ring.CompatibleRing R]
    (J : Ideal R) :
    IsVarietyIdeal commRingClass.{w} (0 : Language.ring.Term Empty) (J : Set R) := by
  let _ : Ring.CompatibleRing (R ⧸ J) := Ring.compatibleRingOfRing (R ⧸ J)
  let π : R →[Language.ring] R ⧸ J :=
    { toFun := Ideal.Quotient.mk J
      map_fun' := fun {_} f _ ↦ by cases f <;> simp
      map_rel' := fun {_} r ↦ Empty.elim r }
  have hker :
      Congruence.constClass (_root_.FirstOrder.Language.Congruence.ker π)
        (0 : Language.ring.Term Empty) = (J : Set R) := by
    ext x
    rw [Congruence.mem_constClass_iff, _root_.FirstOrder.Language.Congruence.ker_rel,
      Ring.realize_zero]
    change Ideal.Quotient.mk J x = Ideal.Quotient.mk J 0 ↔ x ∈ J
    rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]
  rw [← hker]
  refine Congruence.isVarietyIdeal_constClass_of_satisfies (fun t ht a ↦ ?_)
    (_root_.FirstOrder.Language.Congruence.ker π)
  have hstr_eq :
      (Ring.compatibleRingOfRing R).toStructure = (inferInstance : Language.ring.Structure R) := by
    refine Structure.ext (funext fun _ ↦ funext₂ fun f x ↦ ?_)
      (funext fun _ ↦ funext fun r ↦ Empty.elim r)
    cases f
    · exact (Ring.CompatibleRing.funMap_add x).symm
    · exact (Ring.CompatibleRing.funMap_mul x).symm
    · exact (Ring.CompatibleRing.funMap_neg x).symm
    · exact (Ring.CompatibleRing.funMap_zero x).symm
    · exact (Ring.CompatibleRing.funMap_one x).symm
  exact isIdealTerm_iff.mp ht ⟨R, inferInstance⟩
    (mem_commRingClass_iff.mpr ⟨(inferInstance : CommRing R), hstr_eq⟩) a

/-- In any nontrivial commutative ring `R`, `{1}` is *not* a `commRingClass`-ideal at `0`. -/
theorem not_isVarietyIdeal_singleton_one_of_commRing (R : Type w) [CommRing R] [Nontrivial R]
    [Ring.CompatibleRing R] :
    ¬ IsVarietyIdeal commRingClass.{w} (0 : Language.ring.Term Empty) ({(1 : R)} : Set R) := by
  intro hI
  have h0 : (0 : R) ∈ ({(1 : R)} : Set R) := by
    simpa only [Ring.realize_zero] using hI.const_mem
  exact zero_ne_one (Set.mem_singleton_iff.mp h0)

/-- Signature `(∨, 0)` with one binary join symbol and one nullary zero symbol. -/
inductive MaxZeroOp : ℕ → Type
  /-- Nullary constant `0`. -/
  | zero : MaxZeroOp 0
  /-- Binary join `∨`. -/
  | sup : MaxZeroOp 2

/-- Algebraic language `(∨, 0)` for the Mal'cev sharpness counterexample. -/
@[expose] def maxZeroLanguage : Language.{0, 0} := ⟨MaxZeroOp, fun _ ↦ Empty⟩

/-- `maxZeroLanguage` is algebraic. -/
instance instIsAlgebraicMaxZeroLanguage : maxZeroLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Three-element join-semilattice `{0, 1, 2}` with `max` and `0` over `maxZeroLanguage`. -/
@[ext] structure MaxZeroChain3 : Type where
  /-- Construct an element of `MaxZeroChain3` from `Fin 3`. -/
  ofFin ::
  /-- Underlying `Fin 3` value of `MaxZeroChain3`. -/
  toFin : Fin 3

namespace MaxZeroChain3
/-- Decidable equality on `MaxZeroChain3` induced by `toFin : MaxZeroChain3 → Fin 3`. -/
instance instDecidableEq : DecidableEq MaxZeroChain3 :=
  fun a b ↦ decidable_of_iff (a.toFin = b.toFin) MaxZeroChain3.ext_iff.symm

/-- `MaxZeroChain3` is nontrivial (`⟨0⟩ ≠ ⟨2⟩`). -/
instance instNontrivial : Nontrivial MaxZeroChain3 :=
  ⟨⟨0⟩, ⟨2⟩, fun h ↦ (by decide : (0 : Fin 3) ≠ 2) (congrArg MaxZeroChain3.toFin h)⟩

/-- `maxZeroLanguage`-structure on `MaxZeroChain3` interpreting `zero` as `0` and `sup` as `max`. -/
instance instStructure : maxZeroLanguage.Structure MaxZeroChain3 where
  funMap f x := match f with | .zero => ⟨0⟩ | .sup => ⟨max (x 0).toFin (x 1).toFin⟩
  RelMap r _ := Empty.elim r
end MaxZeroChain3

/-- Closed constant term `0` over `maxZeroLanguage`. -/
@[expose] def maxZeroConstTerm : maxZeroLanguage.Term Empty :=
  Term.func MaxZeroOp.zero Fin.elim0

theorem maxZeroConstTerm_def :
    maxZeroConstTerm = (Term.func MaxZeroOp.zero Fin.elim0 : maxZeroLanguage.Term Empty) := rfl

@[simp, grind =] theorem realize_maxZeroConstTerm :
    maxZeroConstTerm.realize (Empty.elim : Empty → MaxZeroChain3) = ⟨0⟩ := rfl

private lemma maxZero_eval_eq_two_or_mem_zero_two {n m : ℕ}
    (t : maxZeroLanguage.Term (Fin n ⊕ Fin m)) :
    (t.realize (Sum.elim (fun _ ↦ (⟨2⟩ : MaxZeroChain3)) (fun _ ↦ ⟨0⟩)) = ⟨2⟩) ∨
      (∀ (a : Fin n → MaxZeroChain3) (b : Fin m → MaxZeroChain3),
        (∀ j, b j ∈ ({⟨0⟩, ⟨2⟩} : Set MaxZeroChain3)) →
          t.realize (Sum.elim a b) ∈ ({⟨0⟩, ⟨2⟩} : Set MaxZeroChain3)) := by
  let v20 : Fin n ⊕ Fin m → MaxZeroChain3 := Sum.elim (fun _ ↦ ⟨2⟩) (fun _ ↦ ⟨0⟩)
  induction t with
  | var s =>
    rcases s with i | j
    · exact .inl rfl
    · exact .inr fun _ b hb ↦ hb j
  | @func k f ts ih =>
    cases f with
    | zero => exact .inr fun _ _ _ ↦ .inl rfl
    | sup =>
      rcases ih 0 with h0 | h0
      · left
        change MaxZeroChain3.ofFin
          (max ((ts 0).realize v20).toFin ((ts 1).realize v20).toFin) = ⟨2⟩
        rw [h0]; generalize ((ts 1).realize v20).toFin = u; revert u; decide
      · rcases ih 1 with h1 | h1
        · left
          change MaxZeroChain3.ofFin
            (max ((ts 0).realize v20).toFin ((ts 1).realize v20).toFin) = ⟨2⟩
          rw [h1]; generalize ((ts 0).realize v20).toFin = u; revert u; decide
        · right; intro a b hb
          rcases h0 a b hb with hL | hL <;> rcases h1 a b hb with hR | hR <;>
            change MaxZeroChain3.ofFin
              (max ((ts 0).realize (Sum.elim a b)).toFin
                ((ts 1).realize (Sum.elim a b)).toFin) ∈ ({⟨0⟩, ⟨2⟩} : Set MaxZeroChain3) <;>
            rw [hL, hR] <;> decide

/-- On `MaxZeroChain3 = ({0, 1, 2}, max, 0)`, `{0, 2}` is a variety ideal for `{MaxZeroChain3}` at
`maxZeroConstTerm`. -/
theorem isVarietyIdeal_maxZeroChain3_zero_two :
    IsVarietyIdeal {Bundled.of (c := maxZeroLanguage.Structure) MaxZeroChain3} maxZeroConstTerm
      ({⟨0⟩, ⟨2⟩} : Set MaxZeroChain3) := by
  intro n m t ht a b hb
  rcases maxZero_eval_eq_two_or_mem_zero_two t with h2 | hmem
  · have hid : t.realize (Sum.elim (fun _ ↦ (⟨2⟩ : MaxZeroChain3)) (fun _ ↦ ⟨0⟩)) = ⟨0⟩ :=
      isIdealTerm_iff.mp ht (Bundled.of (c := maxZeroLanguage.Structure) MaxZeroChain3)
        (Set.mem_singleton _) (fun _ ↦ ⟨2⟩)
    have h20 : (⟨2⟩ : MaxZeroChain3) = ⟨0⟩ := h2.symm.trans hid
    exact absurd (congrArg MaxZeroChain3.toFin h20) (by decide)
  · exact hmem a b hb

/-- On `MaxZeroChain3`, no congruence `θ` has kernel
`Congruence.constClass θ maxZeroConstTerm = {0, 2}`. -/
theorem not_exists_constClass_maxZeroChain3_zero_two :
    ¬ ∃ θ : maxZeroLanguage.Congruence MaxZeroChain3,
        Congruence.constClass θ maxZeroConstTerm = ({⟨0⟩, ⟨2⟩} : Set MaxZeroChain3) := by
  rintro ⟨θ, hθ⟩
  have h20 : θ ⟨2⟩ ⟨0⟩ := by
    have hmem : (⟨2⟩ : MaxZeroChain3) ∈ Congruence.constClass θ maxZeroConstTerm :=
      hθ.symm ▸ .inr rfl
    rwa [Congruence.mem_constClass_iff, realize_maxZeroConstTerm] at hmem
  have h21 : θ ⟨2⟩ ⟨1⟩ := θ.fun_equiv MaxZeroOp.sup (x := ![⟨2⟩, ⟨1⟩]) (y := ![⟨0⟩, ⟨1⟩])
    fun j ↦ by fin_cases j; exacts [h20, θ.refl ⟨1⟩]
  have h10_rel : θ ⟨1⟩ (maxZeroConstTerm.realize Empty.elim) := by
    rw [realize_maxZeroConstTerm]; exact θ.trans (θ.symm h21) h20
  have h10 : (⟨1⟩ : MaxZeroChain3) ∈ ({⟨0⟩, ⟨2⟩} : Set MaxZeroChain3) :=
    hθ ▸ Congruence.mem_constClass_iff.mpr h10_rel
  rcases h10 with h | h <;> exact absurd (congrArg MaxZeroChain3.toFin h) (by decide)

/-- **Sharpness of Mal'cev Permutability in the Ideal–Kernel Correspondence**: on
`MaxZeroChain3 = ({0, 1, 2}, max, 0)`, there exists a variety ideal `I` for `{MaxZeroChain3}` at `0`
such that *no* congruence `θ` on `MaxZeroChain3` satisfies
`Congruence.constClass θ maxZeroConstTerm = I`. -/
theorem exists_isVarietyIdeal_not_exists_constClass :
    ∃ I : Set MaxZeroChain3,
      IsVarietyIdeal {Bundled.of (c := maxZeroLanguage.Structure) MaxZeroChain3}
        maxZeroConstTerm I ∧
      ¬ ∃ θ : maxZeroLanguage.Congruence MaxZeroChain3,
          Congruence.constClass θ maxZeroConstTerm = I :=
  ⟨{⟨0⟩, ⟨2⟩}, isVarietyIdeal_maxZeroChain3_zero_two,
   not_exists_constClass_maxZeroChain3_zero_two⟩

end SeparationAndSharpness

end PaperLib.FirstOrder.Language
