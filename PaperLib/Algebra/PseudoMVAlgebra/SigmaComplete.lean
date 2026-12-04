module

public import PaperLib.Algebra.PseudoMVAlgebra.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Countable

import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# $\sigma$-Complete Pseudo MV-Algebras

This module develops $\sigma$-completeness (`PseudoMVAlgebra.IsSigmaCompletePseudoMV`) on
Georgescu–Iorgulescu pseudo MV-algebras (`PseudoMVAlgebra`), requiring every countable nonempty
subset $S \subseteq M$ to admit a least upper bound in $M$.

Because every pseudo MV-algebra has bottom element $0$ and top element $1$, the empty subset always
admits least upper bound $0$ and greatest lower bound $1$; consequently, countable nonempty least
upper bounds, arbitrary countable least upper bounds, countable nonempty greatest lower bounds,
arbitrary countable greatest lower bounds, and sequence suprema/infima are all mutually equivalent
via the order-reversing De Morgan negations `PseudoMVAlgebra.pNegL` and `PseudoMVAlgebra.pNegR`.
We further establish preservation and reflection under pseudo MV-algebra isomorphisms, additive
opposite duality, binary and arbitrary dependent products, Dedekind-complete
(`ConditionallyCompleteLattice`) unit-interval pseudo MV-algebras $\Gamma(G, u)$ (specializing to
$\Gamma(\mathbb{R}, 1)$), and Chang's nontrivial non-$\sigma$-complete lexicographic pseudo
MV-algebra $\Gamma(\mathbb{Z} \times_{\mathrm{lex}} \mathbb{Z}, (1, 0))$.

## Main declarations

- `PseudoMVAlgebra.IsSigmaCompletePseudoMV`, `PseudoMVAlgebra.isSigmaCompletePseudoMV_iff`:
  $\sigma$-completeness predicate requiring every countable nonempty subset of $M$ to admit a
  least upper bound.
- `PseudoMVAlgebra.isLUB_pNegL_image_iff`, `PseudoMVAlgebra.isLUB_pNegR_image_iff`,
  `PseudoMVAlgebra.isGLB_pNegL_image_iff`, `PseudoMVAlgebra.isGLB_pNegR_image_iff`,
  `PseudoMVAlgebra.IsSigmaCompletePseudoMV.exists_isGLB`,
  `PseudoMVAlgebra.isSigmaCompletePseudoMV_iff_forall_isGLB`: De Morgan duality between `IsLUB` and
  `IsGLB` under `pNegL` and `pNegR`, and equivalence between countable nonempty joins and countable
  nonempty meets.
- `PseudoMVAlgebra.isSigmaCompletePseudoMV_iff_forall_countable`,
  `PseudoMVAlgebra.isSigmaCompletePseudoMV_iff_forall_countable_isGLB`,
  `PseudoMVAlgebra.isSigmaCompletePseudoMV_iff_forall_seq`,
  `PseudoMVAlgebra.isSigmaCompletePseudoMV_iff_forall_seq_isGLB`,
  `PseudoMVAlgebra.IsSigmaCompletePseudoMV.exists_isLUB_range`,
  `PseudoMVAlgebra.IsSigmaCompletePseudoMV.exists_isGLB_range`,
  `PseudoMVAlgebra.isSigmaCompletePseudoMV_tfae`: countable-set, sequence (`ℕ → M`), and seven-way
  `List.TFAE` characterizations of $\sigma$-completeness.
- `PseudoMVEquiv.isSigmaCompletePseudoMV_iff`, `PseudoMVAlgebra.IsSigmaCompletePseudoMV.of_equiv`,
  `AddOpposite.isSigmaCompletePseudoMV_iff`, `PseudoMVAlgebra.IsSigmaCompletePseudoMV.prod`,
  `PseudoMVAlgebra.isSigmaCompletePseudoMV_prod_iff`, `PseudoMVAlgebra.IsSigmaCompletePseudoMV.pi`,
  `PseudoMVAlgebra.isSigmaCompletePseudoMV_pi_iff`: isomorphism invariance, additive-opposite
  invariance, and binary and dependent product preservation and reflection.
- `UnitIntervalPseudoMV.isSigmaCompletePseudoMV_of_conditionallyCompleteLattice`,
  `PseudoMVAlgebra.isSigmaCompletePseudoMV_unitIntervalPseudoMV_real`,
  `PseudoMVAlgebra.exists_nontrivial_isSigmaCompletePseudoMV`,
  `PseudoMVAlgebra.not_isSigmaCompletePseudoMV_changLex`,
  `PseudoMVAlgebra.exists_nontrivial_not_isSigmaCompletePseudoMV`: Dedekind-complete unit-interval
  criterion, real unit-interval positive witness, and Chang's lexicographic negative witness.
-/

@[expose] public section

section SigmaCompleteDefinitionAndDuality

namespace PseudoMVAlgebra

variable {M : Type*} [PseudoMVAlgebra M]

variable (M) in
/-- A pseudo MV-algebra `M` is *$\sigma$-complete* (`IsSigmaCompletePseudoMV M`) if every countable
nonempty subset `S ⊆ M` admits a least upper bound in `M`. -/
def IsSigmaCompletePseudoMV : Prop :=
  ∀ S : Set M, S.Nonempty → S.Countable → ∃ a : M, IsLUB S a

/-- Definitional `@[simp, grind =]` characterization of `IsSigmaCompletePseudoMV`. -/
@[simp, grind =]
lemma isSigmaCompletePseudoMV_iff :
    IsSigmaCompletePseudoMV M ↔ ∀ S : Set M, S.Nonempty → S.Countable → ∃ a : M, IsLUB S a :=
  Iff.rfl

/-- Every subsingleton pseudo MV-algebra is $\sigma$-complete. -/
theorem IsSigmaCompletePseudoMV.of_subsingleton [Subsingleton M] :
    IsSigmaCompletePseudoMV M :=
  fun _ _ _ ↦ ⟨0, fun x _ ↦ (Subsingleton.elim x 0).le, fun b _ ↦ (Subsingleton.elim 0 b).le⟩

/-- Left negation `pNegL` swaps greatest lower bounds and least upper bounds: `a` is the least
upper bound of `Set.image pNegL S` if and only if `pNegR a` is the greatest lower bound of `S`. -/
theorem isLUB_pNegL_image_iff {S : Set M} {a : M} :
    IsLUB (Set.image pNegL S) a ↔ IsGLB S (pNegR a) := by
  refine ⟨fun ⟨hub, hleast⟩ ↦ ⟨fun x hx ↦ ?_, fun b hb ↦ ?_⟩,
    fun ⟨hlb, hgreat⟩ ↦ ⟨?_, fun b hb ↦ ?_⟩⟩
  · rw [← pNegL_le_pNegL_iff, pNegL_pNegR_eq]
    exact hub (Set.mem_image_of_mem pNegL hx)
  · rw [← pNegL_le_pNegL_iff, pNegL_pNegR_eq]
    refine hleast ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (pNegL_le_pNegL_iff b x).mpr (hb hx)
  · rintro _ ⟨x, hx, rfl⟩
    exact (pNegL_le_iff_pNegR_le x a).mpr (hlb hx)
  · rw [← pNegR_le_pNegR_iff a b]
    exact hgreat fun x hx ↦ (pNegL_le_iff_pNegR_le x b).mp (hb (Set.mem_image_of_mem pNegL hx))

/-- Right negation `pNegR` swaps greatest lower bounds and least upper bounds: `a` is the least
upper bound of `Set.image pNegR S` if and only if `pNegL a` is the greatest lower bound of `S`. -/
theorem isLUB_pNegR_image_iff {S : Set M} {a : M} :
    IsLUB (Set.image pNegR S) a ↔ IsGLB S (pNegL a) := by
  refine ⟨fun ⟨hub, hleast⟩ ↦ ⟨fun x hx ↦ ?_, fun b hb ↦ ?_⟩,
    fun ⟨hlb, hgreat⟩ ↦ ⟨?_, fun b hb ↦ ?_⟩⟩
  · rw [← pNegR_le_pNegR_iff, pNegR_pNegL_eq]
    exact hub (Set.mem_image_of_mem pNegR hx)
  · rw [← pNegR_le_pNegR_iff, pNegR_pNegL_eq]
    refine hleast ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (pNegR_le_pNegR_iff b x).mpr (hb hx)
  · rintro _ ⟨x, hx, rfl⟩
    exact (pNegL_le_iff_pNegR_le a x).mp (hlb hx)
  · rw [← pNegL_le_pNegL_iff a b]
    exact hgreat fun x hx ↦ (pNegL_le_iff_pNegR_le b x).mpr (hb (Set.mem_image_of_mem pNegR hx))

/-- Left negation `pNegL` sends least upper bounds to greatest lower bounds: `a` is the greatest
lower bound of `Set.image pNegL S` if and only if `pNegR a` is the least upper bound of `S`. -/
theorem isGLB_pNegL_image_iff {S : Set M} {a : M} :
    IsGLB (Set.image pNegL S) a ↔ IsLUB S (pNegR a) := by
  rw [← pNegL_pNegR_eq a, ← isLUB_pNegR_image_iff, Set.image_image]
  simp only [pNegR_pNegL_eq, Set.image_id']

/-- Right negation `pNegR` sends least upper bounds to greatest lower bounds: `a` is the greatest
lower bound of `Set.image pNegR S` if and only if `pNegL a` is the least upper bound of `S`. -/
theorem isGLB_pNegR_image_iff {S : Set M} {a : M} :
    IsGLB (Set.image pNegR S) a ↔ IsLUB S (pNegL a) := by
  rw [← pNegR_pNegL_eq a, ← isLUB_pNegL_image_iff, Set.image_image]
  simp only [pNegL_pNegR_eq, Set.image_id']

/-- In a $\sigma$-complete pseudo MV-algebra `M`, every countable subset `S ⊆ M` (including `∅`,
whose least upper bound is `0`) admits a least upper bound in `M`. -/
theorem IsSigmaCompletePseudoMV.exists_isLUB (hM : IsSigmaCompletePseudoMV M) {S : Set M}
    (hS : S.Countable) : ∃ a : M, IsLUB S a := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun _ hx ↦ False.elim hx, fun b _ ↦ zero_le b⟩
  · exact hM S hne hS

/-- Since `∅` always has least upper bound `0` in a pseudo MV-algebra, `IsSigmaCompletePseudoMV M`
is equivalent to existence of least upper bounds for all (possibly empty) countable subsets. -/
theorem isSigmaCompletePseudoMV_iff_forall_countable :
    IsSigmaCompletePseudoMV M ↔ ∀ S : Set M, S.Countable → ∃ a : M, IsLUB S a :=
  ⟨fun hM _ hS ↦ hM.exists_isLUB hS, fun h S _ hS ↦ h S hS⟩

/-- De Morgan duality for $\sigma$-complete pseudo MV-algebras: every countable subset `S ⊆ M`
(including `∅`, whose greatest lower bound is `1`) admits a greatest lower bound in `M`. -/
theorem IsSigmaCompletePseudoMV.exists_isGLB (hM : IsSigmaCompletePseudoMV M) {S : Set M}
    (hS : S.Countable) : ∃ a : M, IsGLB S a := by
  obtain ⟨b, hb⟩ := hM.exists_isLUB (hS.image pNegL)
  exact ⟨pNegR b, isLUB_pNegL_image_iff.mp hb⟩

/-- De Morgan duality characterization: a pseudo MV-algebra `M` is $\sigma$-complete if and only if
every countable nonempty subset `S ⊆ M` admits a greatest lower bound in `M`. -/
theorem isSigmaCompletePseudoMV_iff_forall_isGLB :
    IsSigmaCompletePseudoMV M ↔ ∀ S : Set M, S.Nonempty → S.Countable → ∃ a : M, IsGLB S a := by
  refine ⟨fun hM S _ hS ↦ hM.exists_isGLB hS, fun h S hne hS ↦ ?_⟩
  obtain ⟨b, hb⟩ := h (Set.image pNegL S) (hne.image pNegL) (hS.image pNegL)
  exact ⟨pNegR b, isGLB_pNegL_image_iff.mp hb⟩

/-- Since `∅` always has greatest lower bound `1` in a pseudo MV-algebra,
`IsSigmaCompletePseudoMV M` is equivalent to existence of greatest lower bounds for all (possibly
empty) countable subsets. -/
theorem isSigmaCompletePseudoMV_iff_forall_countable_isGLB :
    IsSigmaCompletePseudoMV M ↔ ∀ S : Set M, S.Countable → ∃ a : M, IsGLB S a := by
  rw [isSigmaCompletePseudoMV_iff_forall_isGLB]
  refine ⟨fun h S hS ↦ ?_, fun h S _ hS ↦ h S hS⟩
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, fun _ hx ↦ False.elim hx, fun b _ ↦ le_one b⟩
  · exact h S hne hS

/-- Sequence characterization of `IsSigmaCompletePseudoMV M`: `M` is $\sigma$-complete if and only
if every sequence `f : ℕ → M` admits a least upper bound in `M`. -/
theorem isSigmaCompletePseudoMV_iff_forall_seq :
    IsSigmaCompletePseudoMV M ↔ ∀ f : ℕ → M, ∃ a : M, IsLUB (Set.range f) a := by
  rw [isSigmaCompletePseudoMV_iff]
  refine ⟨fun h f ↦ h (Set.range f) (Set.range_nonempty f) (Set.countable_range f),
    fun h S hne hS ↦ ?_⟩
  obtain ⟨f, rfl⟩ := hS.exists_eq_range hne
  exact h f

/-- In a $\sigma$-complete pseudo MV-algebra `M`, every sequence `f : ℕ → M` admits a least upper
bound in `M`. -/
theorem IsSigmaCompletePseudoMV.exists_isLUB_range (hM : IsSigmaCompletePseudoMV M) (f : ℕ → M) :
    ∃ a : M, IsLUB (Set.range f) a :=
  isSigmaCompletePseudoMV_iff_forall_seq.mp hM f

/-- In a $\sigma$-complete pseudo MV-algebra `M`, every sequence `f : ℕ → M` admits a greatest
lower bound in `M`. -/
theorem IsSigmaCompletePseudoMV.exists_isGLB_range (hM : IsSigmaCompletePseudoMV M) (f : ℕ → M) :
    ∃ a : M, IsGLB (Set.range f) a :=
  hM.exists_isGLB (Set.countable_range f)

/-- Dual sequence characterization of `IsSigmaCompletePseudoMV M`: `M` is $\sigma$-complete if and
only if every sequence `f : ℕ → M` admits a greatest lower bound in `M`. -/
theorem isSigmaCompletePseudoMV_iff_forall_seq_isGLB :
    IsSigmaCompletePseudoMV M ↔ ∀ f : ℕ → M, ∃ a : M, IsGLB (Set.range f) a := by
  rw [isSigmaCompletePseudoMV_iff_forall_isGLB]
  refine ⟨fun h f ↦ h (Set.range f) (Set.range_nonempty f) (Set.countable_range f),
    fun h S hne hS ↦ ?_⟩
  obtain ⟨f, rfl⟩ := hS.exists_eq_range hne
  exact h f

/-- Seven-way `List.TFAE` equivalence characterizing $\sigma$-completeness of a pseudo MV-algebra
`M` via countable nonempty joins, arbitrary countable joins, countable nonempty meets, arbitrary
countable meets, sequence joins, and sequence meets. -/
theorem isSigmaCompletePseudoMV_tfae :
    List.TFAE
      [IsSigmaCompletePseudoMV M,
       ∀ S : Set M, S.Nonempty → S.Countable → ∃ a : M, IsLUB S a,
       ∀ S : Set M, S.Countable → ∃ a : M, IsLUB S a,
       ∀ S : Set M, S.Nonempty → S.Countable → ∃ a : M, IsGLB S a,
       ∀ S : Set M, S.Countable → ∃ a : M, IsGLB S a,
       ∀ f : ℕ → M, ∃ a : M, IsLUB (Set.range f) a,
       ∀ f : ℕ → M, ∃ a : M, IsGLB (Set.range f) a] := by
  refine List.tfae_of_forall (b := IsSigmaCompletePseudoMV M) ?_
  rintro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact isSigmaCompletePseudoMV_iff.symm
  · exact isSigmaCompletePseudoMV_iff_forall_countable.symm
  · exact isSigmaCompletePseudoMV_iff_forall_isGLB.symm
  · exact isSigmaCompletePseudoMV_iff_forall_countable_isGLB.symm
  · exact isSigmaCompletePseudoMV_iff_forall_seq.symm
  · exact isSigmaCompletePseudoMV_iff_forall_seq_isGLB.symm

end PseudoMVAlgebra

export PseudoMVAlgebra (IsSigmaCompletePseudoMV)

end SigmaCompleteDefinitionAndDuality

section SigmaCompleteEquivAndProducts

variable {M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N]

/-- Transfer `IsSigmaCompletePseudoMV` along a pseudo MV-algebra isomorphism `PseudoMVEquiv M N`. -/
theorem PseudoMVAlgebra.IsSigmaCompletePseudoMV.of_equiv (hM : IsSigmaCompletePseudoMV M)
    (e : PseudoMVEquiv M N) : IsSigmaCompletePseudoMV N := by
  rw [PseudoMVAlgebra.isSigmaCompletePseudoMV_iff_forall_seq] at hM ⊢
  intro f
  obtain ⟨a, ha⟩ := hM fun n ↦ e.symm (f n)
  refine ⟨e a, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    rw [← e.apply_symm_apply (f n)]
    exact e.map_le_map_iff.mpr (ha.1 ⟨n, rfl⟩)
  · intro b hb
    rw [← e.apply_symm_apply b]
    refine e.map_le_map_iff.mpr (ha.2 ?_)
    rintro _ ⟨n, rfl⟩
    exact e.symm.map_le_map_iff.mpr (hb ⟨n, rfl⟩)

/-- Pseudo MV-algebra isomorphisms preserve and reflect `IsSigmaCompletePseudoMV`. -/
theorem PseudoMVEquiv.isSigmaCompletePseudoMV_iff (e : PseudoMVEquiv M N) :
    IsSigmaCompletePseudoMV M ↔ IsSigmaCompletePseudoMV N :=
  ⟨fun hM ↦ hM.of_equiv e, fun hN ↦ hN.of_equiv e.symm⟩

/-- Additive-opposite duality preserves and reflects `IsSigmaCompletePseudoMV` because `Mᵃᵒᵖ`
shares the underlying lattice order of `M`. -/
theorem AddOpposite.isSigmaCompletePseudoMV_iff :
    IsSigmaCompletePseudoMV Mᵃᵒᵖ ↔ IsSigmaCompletePseudoMV M := by
  rw [PseudoMVAlgebra.isSigmaCompletePseudoMV_iff_forall_seq,
    PseudoMVAlgebra.isSigmaCompletePseudoMV_iff_forall_seq]
  refine ⟨fun h f ↦ ?_, fun h f ↦ ?_⟩
  · obtain ⟨a, ha⟩ := h fun n ↦ AddOpposite.op (f n)
    refine ⟨a.unop, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact (PseudoMVAlgebra.unop_le_unop (x := AddOpposite.op (f n)) (y := a)).mpr
        (ha.1 (Set.mem_range_self n))
    · intro b hb
      refine (PseudoMVAlgebra.unop_le_unop (x := a) (y := AddOpposite.op b)).mpr (ha.2 ?_)
      rintro _ ⟨n, rfl⟩
      exact (PseudoMVAlgebra.unop_le_unop (x := AddOpposite.op (f n))
        (y := AddOpposite.op b)).mp (hb (Set.mem_range_self n))
  · obtain ⟨a, ha⟩ := h fun n ↦ (f n).unop
    refine ⟨AddOpposite.op a, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact (PseudoMVAlgebra.unop_le_unop (x := f n) (y := AddOpposite.op a)).mp
        (ha.1 (Set.mem_range_self n))
    · intro b hb
      refine (PseudoMVAlgebra.unop_le_unop (x := AddOpposite.op a) (y := b)).mp (ha.2 ?_)
      rintro _ ⟨n, rfl⟩
      exact (PseudoMVAlgebra.unop_le_unop (x := f n) (y := b)).mpr (hb (Set.mem_range_self n))

/-- Binary product of $\sigma$-complete pseudo MV-algebras is $\sigma$-complete. -/
theorem PseudoMVAlgebra.IsSigmaCompletePseudoMV.prod (hM : IsSigmaCompletePseudoMV M)
    (hN : IsSigmaCompletePseudoMV N) : IsSigmaCompletePseudoMV (M × N) := by
  intro S hne hS
  obtain ⟨a, ha⟩ := hM (Set.image Prod.fst S) (hne.image Prod.fst) (hS.image Prod.fst)
  obtain ⟨b, hb⟩ := hN (Set.image Prod.snd S) (hne.image Prod.snd) (hS.image Prod.snd)
  exact ⟨(a, b), isLUB_prod.mpr ⟨ha, hb⟩⟩

/-- A binary product `M × N` of pseudo MV-algebras is $\sigma$-complete if and only if both factors
`M` and `N` are $\sigma$-complete. -/
theorem PseudoMVAlgebra.isSigmaCompletePseudoMV_prod_iff :
    IsSigmaCompletePseudoMV (M × N) ↔ IsSigmaCompletePseudoMV M ∧ IsSigmaCompletePseudoMV N := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hM, hN⟩ ↦ hM.prod hN⟩
  · rw [PseudoMVAlgebra.isSigmaCompletePseudoMV_iff_forall_seq] at h ⊢
    intro f
    obtain ⟨p, hp⟩ := h fun n ↦ (f n, 0)
    refine ⟨p.1, ?_⟩
    have hp1 := (isLUB_prod.mp hp).1
    have himg : Set.image Prod.fst (Set.range fun n ↦ (f n, (0 : N))) = Set.range f := by
      ext x
      simp
    rwa [himg] at hp1
  · rw [PseudoMVAlgebra.isSigmaCompletePseudoMV_iff_forall_seq] at h ⊢
    intro g
    obtain ⟨p, hp⟩ := h fun n ↦ (0, g n)
    refine ⟨p.2, ?_⟩
    have hp2 := (isLUB_prod.mp hp).2
    have himg : Set.image Prod.snd (Set.range fun n ↦ ((0 : M), g n)) = Set.range g := by
      ext y
      simp
    rwa [himg] at hp2

end SigmaCompleteEquivAndProducts

section SigmaCompletePi

variable {ι : Type*} {F : ι → Type*} [∀ i : ι, PseudoMVAlgebra (F i)]

/-- Arbitrary dependent product `∀ i, F i` of $\sigma$-complete pseudo MV-algebras is
$\sigma$-complete. -/
theorem PseudoMVAlgebra.IsSigmaCompletePseudoMV.pi (h : ∀ i : ι, IsSigmaCompletePseudoMV (F i)) :
    IsSigmaCompletePseudoMV (∀ i : ι, F i) := by
  intro S hne hS
  choose a ha using fun i : ι ↦
    h i (Set.image (Function.eval i) S) (hne.image (Function.eval i)) (hS.image (Function.eval i))
  exact ⟨a, isLUB_pi.mpr ha⟩

/-- A dependent product `∀ i, F i` of pseudo MV-algebras is $\sigma$-complete if and only if every
factor `F i` is $\sigma$-complete. -/
theorem PseudoMVAlgebra.isSigmaCompletePseudoMV_pi_iff :
    IsSigmaCompletePseudoMV (∀ i : ι, F i) ↔ ∀ i : ι, IsSigmaCompletePseudoMV (F i) := by
  refine ⟨fun h i ↦ ?_, PseudoMVAlgebra.IsSigmaCompletePseudoMV.pi⟩
  rw [PseudoMVAlgebra.isSigmaCompletePseudoMV_iff_forall_seq] at h ⊢
  intro f
  classical
  obtain ⟨g, hg⟩ := h fun n ↦ Function.update (0 : ∀ j : ι, F j) i (f n)
  refine ⟨g i, ?_⟩
  have hgi := isLUB_pi.mp hg i
  have himg : Set.image (Function.eval i)
      (Set.range fun n ↦ Function.update (0 : ∀ j : ι, F j) i (f n)) = Set.range f := by
    ext x
    simp
  rwa [himg] at hgi

end SigmaCompletePi

section SigmaCompleteUnitIntervalAndWitnesses

/-- Dedekind-complete unit-interval criterion: if an additive $\ell$-group `G` is conditionally
complete as a lattice (`[ConditionallyCompleteLattice G]`), then for every `u ≥ 0` the unit-interval
pseudo MV-algebra `UnitIntervalPseudoMV G u` is $\sigma$-complete. -/
theorem UnitIntervalPseudoMV.isSigmaCompletePseudoMV_of_conditionallyCompleteLattice
    {G : Type*} [AddGroup G] [ConditionallyCompleteLattice G] [AddLeftMono G] [AddRightMono G]
    {u : G} [Fact (0 ≤ u)] :
    IsSigmaCompletePseudoMV (UnitIntervalPseudoMV G u) := by
  rw [PseudoMVAlgebra.isSigmaCompletePseudoMV_iff_forall_seq]
  intro f
  let T : Set G := Set.range fun n : ℕ ↦ (f n).val
  have hne : T.Nonempty := ⟨(f 0).val, 0, rfl⟩
  have hbdd : BddAbove T := ⟨u, by rintro _ ⟨n, rfl⟩; exact (f n).val_le_unit⟩
  have hlub : IsLUB T (sSup T) := isLUB_csSup hne hbdd
  have hs0 : 0 ≤ sSup T := (f 0).val_nonneg.trans (hlub.1 ⟨0, rfl⟩)
  have hsu : sSup T ≤ u := hlub.2 (by rintro _ ⟨n, rfl⟩; exact (f n).val_le_unit)
  refine ⟨⟨sSup T, hs0, hsu⟩, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact hlub.1 ⟨n, rfl⟩
  · intro b hb
    exact hlub.2 (by rintro _ ⟨n, rfl⟩; exact hb ⟨n, rfl⟩)

namespace PseudoMVAlgebra

local instance instFactZeroLeOneReal : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩

/-- Nonnegativity fact `0 ≤ (1, 0)` in Chang's lexicographic $\ell$-group
`LexLatticeProd ℤ ℤ`. -/
instance instFactZeroLeChangLexUnit : Fact ((0 : LexLatticeProd ℤ ℤ) ≤ ⟨1, 0⟩) :=
  ⟨LexLatticeProd.le_iff.mpr (Or.inl Int.zero_lt_one)⟩

/-- The standard real unit-interval pseudo MV-algebra `UnitIntervalPseudoMV ℝ (1 : ℝ)` is
$\sigma$-complete. -/
theorem isSigmaCompletePseudoMV_unitIntervalPseudoMV_real :
    IsSigmaCompletePseudoMV (UnitIntervalPseudoMV ℝ (1 : ℝ)) :=
  UnitIntervalPseudoMV.isSigmaCompletePseudoMV_of_conditionallyCompleteLattice

/-- Unconditional `[Nontrivial]` positive witness for `IsSigmaCompletePseudoMV` on the standard
real unit interval `UnitIntervalPseudoMV ℝ (1 : ℝ)`. -/
theorem exists_nontrivial_isSigmaCompletePseudoMV :
    ∃ (M : Type) (_ : PseudoMVAlgebra M) (_ : Nontrivial M), IsSigmaCompletePseudoMV M := by
  have hnt : Nontrivial (UnitIntervalPseudoMV ℝ (1 : ℝ)) :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (congr_arg UnitIntervalPseudoMV.val h)⟩⟩
  exact ⟨UnitIntervalPseudoMV ℝ (1 : ℝ), inferInstance, hnt,
    isSigmaCompletePseudoMV_unitIntervalPseudoMV_real⟩

/-- Chang's nontrivial lexicographic pseudo MV-algebra
`UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩` is not $\sigma$-complete: the countable sequence
`n ↦ (0, n)` in the infinitesimal fiber has no least upper bound in `[0, (1, 0)]`. -/
theorem not_isSigmaCompletePseudoMV_changLex :
    ¬ IsSigmaCompletePseudoMV (UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩) := by
  rw [isSigmaCompletePseudoMV_iff_forall_seq]
  push Not
  let f : ℕ → UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩ := fun n ↦
    ⟨⟨0, (n : ℤ)⟩, LexLatticeProd.le_iff.mpr (Or.inr ⟨rfl, Int.natCast_nonneg n⟩),
      LexLatticeProd.le_iff.mpr (Or.inl Int.zero_lt_one)⟩
  refine ⟨f, fun a ha ↦ ?_⟩
  rcases lt_trichotomy a.val.fst 0 with hlt | hfst0 | hpos
  · have ha0 := a.val_nonneg
    rw [LexLatticeProd.le_iff] at ha0
    simp only [LexLatticeProd.zero_fst] at ha0
    rcases ha0 with h0lt | ⟨h0eq, _⟩ <;> omega
  · have hmem : f (a.val.snd.toNat + 1) ≤ a := ha.1 ⟨a.val.snd.toNat + 1, rfl⟩
    rw [UnitIntervalPseudoMV.le_def, LexLatticeProd.le_iff] at hmem
    dsimp only [f] at hmem
    rcases hmem with hlt | ⟨_, hsnd⟩ <;> omega
  · have ha1 := a.val_le_unit
    rw [LexLatticeProd.le_iff] at ha1
    dsimp only at ha1
    have hfst1 : a.val.fst = 1 ∧ a.val.snd ≤ 0 := by
      rcases ha1 with hlt1 | ⟨heq1, hsnd1⟩
      · omega
      · exact ⟨heq1, hsnd1⟩
    let b : UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩ :=
      ⟨⟨1, a.val.snd - 1⟩, LexLatticeProd.le_iff.mpr (Or.inl Int.zero_lt_one),
        LexLatticeProd.le_iff.mpr
          (Or.inr ⟨rfl, (Int.sub_le_self a.val.snd zero_le_one).trans hfst1.2⟩)⟩
    have hab : a ≤ b := ha.2 (by
      rintro _ ⟨n, rfl⟩
      exact UnitIntervalPseudoMV.le_def.mpr (LexLatticeProd.le_iff.mpr (Or.inl Int.zero_lt_one)))
    rw [UnitIntervalPseudoMV.le_def, LexLatticeProd.le_iff] at hab
    dsimp only [b] at hab
    rcases hab with hlt | ⟨_, hsnd⟩
    · exact absurd hlt (by rw [hfst1.1]; exact lt_irrefl 1)
    · omega

/-- Unconditional `[Nontrivial]` negative witness for `IsSigmaCompletePseudoMV` on Chang's
lexicographic pseudo MV-algebra `UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩`. -/
theorem exists_nontrivial_not_isSigmaCompletePseudoMV :
    ∃ (M : Type) (_ : PseudoMVAlgebra M) (_ : Nontrivial M), ¬ IsSigmaCompletePseudoMV M := by
  have hnt : Nontrivial (UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩) :=
    ⟨⟨0, 1, fun h ↦ Int.zero_ne_one (congr_arg (fun z ↦ z.val.fst) h)⟩⟩
  exact ⟨UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩, inferInstance, hnt,
    not_isSigmaCompletePseudoMV_changLex⟩

end PseudoMVAlgebra

end SigmaCompleteUnitIntervalAndWitnesses
