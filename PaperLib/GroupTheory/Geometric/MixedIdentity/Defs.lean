module

public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import Mathlib.GroupTheory.Coprod.Basic

import TauCeti.GroupTheory.FreeGroup.BigPowers
import TauCeti.GroupTheory.FreeGroup.CSA
import TauCeti.GroupTheory.FreeGroup.Linear
import TauCeti.GroupTheory.FreeGroup.Syllables

/-!
# Mixed Identities, Mixed-Identity-Free Groups, and MIF Complexity Growth

This module develops the basic algebraic and asymptotic framework of mixed identities in groups,
proved under standard Lean axioms:

- **Mixed-identity evaluation and mixed-identity-free (MIF) groups**: for a group $G$, words in
  $G ∗ \mathbb{Z}$ (`G ∗ Multiplicative ℤ`) with indeterminate `PaperLib.Group.mixedIdentityGen`
  are evaluated at $g \in G$ via `PaperLib.Group.mixedIdentityEvalHom g` and
  `PaperLib.Group.mixedIdentityEval`. A nontrivial word $w \in G ∗ \mathbb{Z}$ vanishing under
  every evaluation $g \in G$ is a mixed identity (`PaperLib.Group.IsMixedIdentity`), and groups
  admitting no mixed identities form the class `PaperLib.Group.IsMixedIdentityFree`, which is
  invariant under group isomorphisms (`PaperLib.MulEquiv.isMixedIdentityFree_iff`).
- **MIF complexity and growth**: for a subset $S \subseteq G$, `PaperLib.Group.mifAlphabet S`
  adjoins the indeterminate `PaperLib.Group.mixedIdentityGen` to the image of $S$ in
  $G ∗ \mathbb{Z}$. For $w \in G ∗ \mathbb{Z}$, `PaperLib.Group.mixedIdentityComplexity S w` is
  the minimal $S$-word length of a witness $g \in \langle S \rangle$ with
  `PaperLib.Group.mixedIdentityEval w g ≠ 1` (defaulting to $0$ when no such witness exists), and
  `PaperLib.Group.mifGrowth S n` is the supremum of `PaperLib.Group.mixedIdentityComplexity S w`
  over nontrivial words $w \in \langle \mathrm{mifAlphabet}(S) \rangle$ of word length at most
  $n$. When $S$ is finite, the growth set is finite and hence bounded above
  (`PaperLib.Group.bddAbove_mifGrowthSet`), `PaperLib.Group.mifGrowth` is monotone in $n$
  (`PaperLib.Group.mifGrowth_mono`), and switching between finite generating sets changes
  `PaperLib.Group.mifGrowth` by at most a linear multiplicative factor in both argument and value
  (`PaperLib.Group.mifGrowth_le_mifGrowth_mul`).
- **Positive and negative witnesses**: trivial groups
  (`PaperLib.Group.not_isMixedIdentityFree_of_subsingleton`) and nontrivial abelian groups
  (`PaperLib.Group.not_isMixedIdentityFree_of_abelian`,
  `PaperLib.Group.not_isMixedIdentityFree_int`) fail `PaperLib.Group.IsMixedIdentityFree`, whereas
  nonabelian free groups (`PaperLib.Group.isMixedIdentityFree_freeGroup`,
  `PaperLib.Group.isMixedIdentityFree_freeGroup_fin_two`) are mixed-identity-free.

## Main definitions

- `PaperLib.Group.mixedIdentityGen`, `PaperLib.Group.mixedIdentityEvalHom`,
  `PaperLib.Group.mixedIdentityEval`.
- `PaperLib.Group.IsMixedIdentity`, `PaperLib.Group.IsMixedIdentityFree`,
  `PaperLib.Group.mifAlphabet`, `PaperLib.Group.mixedIdentityComplexity`,
  `PaperLib.Group.mifGrowthSet`, `PaperLib.Group.mifGrowth`.

## Main results

- `PaperLib.Group.isMixedIdentityFree_iff`,
  `PaperLib.Group.isMixedIdentityFree_iff_forall_ne_one`,
  `PaperLib.Group.IsMixedIdentityFree.exists_eval_ne_one`,
  `PaperLib.MulEquiv.isMixedIdentityFree_iff`.
- `PaperLib.Group.closure_mifAlphabet_eq_top`,
  `PaperLib.Group.exists_eval_ne_one_wordLength_eq_mixedIdentityComplexity`,
  `PaperLib.Group.le_mixedIdentityComplexity_of_forall_eq_one`,
  `PaperLib.Group.bddAbove_mifGrowthSet`,
  `PaperLib.Group.mixedIdentityComplexity_le_mifGrowth`, `PaperLib.Group.mifGrowth_mono`,
  `PaperLib.Group.mifGrowth_le_mifGrowth_mul`.
- `PaperLib.Group.commutator_inl_mixedIdentityGen_ne_one`,
  `PaperLib.Group.not_isMixedIdentityFree_of_subsingleton`,
  `PaperLib.Group.not_isMixedIdentityFree_of_abelian`,
  `PaperLib.Group.not_isMixedIdentityFree_int`,
  `PaperLib.Group.IsMixedIdentityFree.nontrivial`,
  `PaperLib.Group.IsMixedIdentityFree.not_isMulCommutative`,
  `PaperLib.Group.isMixedIdentityFree_freeGroup`,
  `PaperLib.Group.isMixedIdentityFree_freeGroup_fin_two`.

## References

* M. Hull and D. Osin, *Transitivity degrees of countable groups and acylindrical hyperbolicity*,
  Israel J. Math. 216 (2016), 307–353, doi:10.1007/s11856-016-1411-9.
* R. C. Lyndon, *Equations in free groups*, Trans. Amer. Math. Soc. 96 (1960), 445–457,
  doi:10.1090/s0002-9947-1960-0151503-8.
* K. I. Appel, *One-variable equations in free groups*, Proc. Amer. Math. Soc. 19 (1968),
  912–918, doi:10.1090/s0002-9939-1968-0232826-3.
* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory* (2001, reprint of 1977 ed.),
  Classics in Mathematics, Springer-Verlag, Berlin, doi:10.1007/978-3-642-61896-3.
-/

public section

open scoped commutatorElement Monoid.Coprod Pointwise

namespace PaperLib

namespace Group

open _root_.Group

section MixedIdentityEval

variable {G : Type*} [_root_.Group G]

/-- The distinguished free variable $x \in G ∗ \mathbb{Z}$, embedded as the generator
`Multiplicative.ofAdd 1` of the second free factor. -/
@[expose] def mixedIdentityGen : G ∗ Multiplicative ℤ :=
  Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ))

/-- Definitional unfolding of `PaperLib.Group.mixedIdentityGen`. -/
lemma mixedIdentityGen_def :
    (mixedIdentityGen : G ∗ Multiplicative ℤ) =
      Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ)) := rfl

/-- The evaluation homomorphism $G ∗ \mathbb{Z} \to G$ fixing $G$ pointwise and sending the
free variable `PaperLib.Group.mixedIdentityGen` to $g \in G$. -/
@[expose] def mixedIdentityEvalHom (g : G) : G ∗ Multiplicative ℤ →* G :=
  Monoid.Coprod.lift (MonoidHom.id G) (zpowersHom G g)

/-- Definitional unfolding of `PaperLib.Group.mixedIdentityEvalHom`. -/
lemma mixedIdentityEvalHom_def (g : G) :
    mixedIdentityEvalHom g = Monoid.Coprod.lift (MonoidHom.id G) (zpowersHom G g) := rfl

/-- Evaluating `PaperLib.Group.mixedIdentityEvalHom g` on a constant element `Monoid.Coprod.inl a`
returns `a`. -/
@[simp, grind =] lemma mixedIdentityEvalHom_inl (g a : G) :
    mixedIdentityEvalHom g (Monoid.Coprod.inl a) = a := rfl

/-- Evaluating `PaperLib.Group.mixedIdentityEvalHom g` on `Monoid.Coprod.inr k` returns
`g ^ k.toAdd`. -/
@[simp, grind =] lemma mixedIdentityEvalHom_inr (g : G) (k : Multiplicative ℤ) :
    mixedIdentityEvalHom g (Monoid.Coprod.inr k) = g ^ k.toAdd := rfl

/-- Evaluating `PaperLib.Group.mixedIdentityEvalHom g` on the free variable
`PaperLib.Group.mixedIdentityGen` returns `g`. -/
@[simp, grind =] lemma mixedIdentityEvalHom_gen (g : G) :
    mixedIdentityEvalHom g mixedIdentityGen = g := by
  simp [mixedIdentityGen_def]

/-- Evaluation of a mixed-identity word $w \in G ∗ \mathbb{Z}$ at $g \in G$, obtained by
substituting $g$ for the indeterminate `PaperLib.Group.mixedIdentityGen`. -/
@[expose] def mixedIdentityEval (w : G ∗ Multiplicative ℤ) (g : G) : G :=
  mixedIdentityEvalHom g w

/-- Definitional unfolding of `PaperLib.Group.mixedIdentityEval`. -/
lemma mixedIdentityEval_def (w : G ∗ Multiplicative ℤ) (g : G) :
    mixedIdentityEval w g = mixedIdentityEvalHom g w := rfl

/-- Evaluating a constant `Monoid.Coprod.inl a` at any `g : G` returns `a`. -/
@[simp, grind =] lemma mixedIdentityEval_inl (a g : G) :
    mixedIdentityEval (Monoid.Coprod.inl a) g = a := rfl

/-- Evaluating `Monoid.Coprod.inr k` at `g : G` returns `g ^ k.toAdd`. -/
@[simp, grind =] lemma mixedIdentityEval_inr (k : Multiplicative ℤ) (g : G) :
    mixedIdentityEval (Monoid.Coprod.inr k) g = g ^ k.toAdd := rfl

/-- Evaluating the free variable `PaperLib.Group.mixedIdentityGen` at `g : G` returns `g`. -/
@[simp, grind =] lemma mixedIdentityEval_gen (g : G) :
    mixedIdentityEval mixedIdentityGen g = g := by
  simp [mixedIdentityEval_def]

/-- Evaluation of mixed-identity words preserves multiplication. -/
@[simp, grind =] lemma mixedIdentityEval_mul (u v : G ∗ Multiplicative ℤ) (g : G) :
    mixedIdentityEval (u * v) g = mixedIdentityEval u g * mixedIdentityEval v g :=
  (mixedIdentityEvalHom g).map_mul u v

/-- Evaluation of mixed-identity words preserves inversion. -/
@[simp, grind =] lemma mixedIdentityEval_inv (u : G ∗ Multiplicative ℤ) (g : G) :
    mixedIdentityEval u⁻¹ g = (mixedIdentityEval u g)⁻¹ :=
  (mixedIdentityEvalHom g).map_inv u

/-- Evaluation of the trivial word `1 : G ∗ Multiplicative ℤ` returns `1 : G`. -/
@[simp, grind =] lemma mixedIdentityEval_one (g : G) :
    mixedIdentityEval (1 : G ∗ Multiplicative ℤ) g = 1 :=
  (mixedIdentityEvalHom g).map_one

/-- Evaluation of mixed-identity words preserves natural powers. -/
@[simp, grind =] lemma mixedIdentityEval_pow (u : G ∗ Multiplicative ℤ) (n : ℕ) (g : G) :
    mixedIdentityEval (u ^ n) g = mixedIdentityEval u g ^ n :=
  (mixedIdentityEvalHom g).map_pow u n

/-- Evaluation of mixed-identity words preserves integer powers. -/
@[simp, grind =] lemma mixedIdentityEval_zpow (u : G ∗ Multiplicative ℤ) (k : ℤ) (g : G) :
    mixedIdentityEval (u ^ k) g = mixedIdentityEval u g ^ k :=
  (mixedIdentityEvalHom g).map_zpow u k

/-- Evaluation of mixed-identity words preserves commutators. -/
@[simp, grind =] lemma mixedIdentityEval_commutator (u v : G ∗ Multiplicative ℤ) (g : G) :
    mixedIdentityEval ⁅u, v⁆ g = ⁅mixedIdentityEval u g, mixedIdentityEval v g⁆ := by
  simp [commutatorElement_def]

/-- A word $w \in G ∗ \mathbb{Z}$ is a *mixed identity* for $G$ if $w \neq 1$ and
`PaperLib.Group.mixedIdentityEval w g = 1` for every $g \in G$. -/
@[expose] def IsMixedIdentity (w : G ∗ Multiplicative ℤ) : Prop :=
  w ≠ 1 ∧ ∀ g : G, mixedIdentityEval w g = 1

/-- Definitional unfolding of `PaperLib.Group.IsMixedIdentity`. -/
lemma isMixedIdentity_def (w : G ∗ Multiplicative ℤ) :
    IsMixedIdentity w = (w ≠ 1 ∧ ∀ g : G, mixedIdentityEval w g = 1) := rfl

/-- Characterization of `PaperLib.Group.IsMixedIdentity`. -/
@[grind =] lemma isMixedIdentity_iff {w : G ∗ Multiplicative ℤ} :
    IsMixedIdentity w ↔ w ≠ 1 ∧ ∀ g : G, mixedIdentityEval w g = 1 := Iff.rfl

end MixedIdentityEval

/-- A group $G$ is *mixed-identity-free* (MIF) if no word $w \in G ∗ \mathbb{Z}$ is a mixed
identity for $G$. -/
class IsMixedIdentityFree (G : Type*) [_root_.Group G] : Prop where
  /-- Every word in `G ∗ Multiplicative ℤ` fails to be a mixed identity. -/
  not_isMixedIdentity : ∀ w : G ∗ Multiplicative ℤ, ¬ IsMixedIdentity w

section MixedIdentityFree

variable {G : Type*} [_root_.Group G]

/-- Characterization of `PaperLib.Group.IsMixedIdentityFree`. -/
@[grind =] lemma isMixedIdentityFree_iff :
    IsMixedIdentityFree G ↔ ∀ w : G ∗ Multiplicative ℤ, ¬ IsMixedIdentity w :=
  ⟨fun h ↦ h.not_isMixedIdentity, fun h ↦ ⟨h⟩⟩

/-- Every nontrivial word $w \in G ∗ \mathbb{Z}$ over a mixed-identity-free group $G$ has a
nonvanishing evaluation $g \in G$. -/
lemma isMixedIdentityFree_iff_forall_ne_one :
    IsMixedIdentityFree G ↔
      ∀ w : G ∗ Multiplicative ℤ, w ≠ 1 → ∃ g : G, mixedIdentityEval w g ≠ 1 := by
  simp only [isMixedIdentityFree_iff, isMixedIdentity_iff, not_and, not_forall]

/-- In a mixed-identity-free group $G$, every nontrivial word $w \in G ∗ \mathbb{Z}$ admits an
element $g \in G$ with `PaperLib.Group.mixedIdentityEval w g ≠ 1`. -/
lemma IsMixedIdentityFree.exists_eval_ne_one [IsMixedIdentityFree G] {w : G ∗ Multiplicative ℤ}
    (hw : w ≠ 1) : ∃ g : G, mixedIdentityEval w g ≠ 1 :=
  isMixedIdentityFree_iff_forall_ne_one.mp inferInstance w hw

end MixedIdentityFree

end Group

namespace MulEquiv

open _root_.PaperLib.Group

/-- Mixed-identity evaluation commutes with a group isomorphism extended by the identity on the
free variable factor. -/
lemma mixedIdentityEval_coprodCongr {G H : Type*} [_root_.Group G] [_root_.Group H] (e : G ≃* H)
    (w : G ∗ Multiplicative ℤ) (g : G) :
    mixedIdentityEval (e.coprodCongr (.refl _) w) (e g) = e (mixedIdentityEval w g) := by
  have h : (mixedIdentityEvalHom (e g)).comp (e.coprodCongr (.refl _)).toMonoidHom =
      e.toMonoidHom.comp (mixedIdentityEvalHom g) := by
    apply Monoid.Coprod.hom_ext
    · ext a; simp
    · ext; simp
  exact DFunLike.congr_fun h w

/-- A group isomorphism preserves `PaperLib.Group.IsMixedIdentity` on
`G ∗ Multiplicative ℤ`. -/
lemma isMixedIdentity_coprodCongr {G H : Type*} [_root_.Group G] [_root_.Group H] (e : G ≃* H)
    {w : G ∗ Multiplicative ℤ} :
    IsMixedIdentity (e.coprodCongr (.refl _) w) ↔ IsMixedIdentity w := by
  simp only [isMixedIdentity_iff, (e.coprodCongr (.refl _)).injective.ne_iff' (map_one _)]
  refine and_congr_right fun _ ↦ ⟨fun h g ↦ ?_, fun h y ↦ ?_⟩
  · exact e.injective (by simpa only [mixedIdentityEval_coprodCongr, map_one] using h (e g))
  · obtain ⟨g, rfl⟩ := e.surjective y
    rw [mixedIdentityEval_coprodCongr, h g, map_one]

/-- Being mixed-identity-free is invariant under group isomorphism. -/
theorem isMixedIdentityFree_iff {G H : Type*} [_root_.Group G] [_root_.Group H] (e : G ≃* H) :
    IsMixedIdentityFree G ↔ IsMixedIdentityFree H := by
  simp only [Group.isMixedIdentityFree_iff]
  refine ⟨fun h w hw ↦ ?_, fun h w hw ↦ h _ (isMixedIdentity_coprodCongr e |>.mpr hw)⟩
  obtain ⟨u, rfl⟩ := (e.coprodCongr (.refl _)).surjective w
  exact h u ((isMixedIdentity_coprodCongr e).mp hw)

end MulEquiv

namespace Group

open _root_.Group

section ComplexityAndGrowth

variable {G : Type*} [_root_.Group G]

/-- The MIF alphabet associated to $S \subseteq G$: the image of $S$ in $G ∗ \mathbb{Z}$ together
with the indeterminate `PaperLib.Group.mixedIdentityGen`. -/
@[expose] def mifAlphabet (S : Set G) : Set (G ∗ Multiplicative ℤ) :=
  insert mixedIdentityGen (Monoid.Coprod.inl '' S)

/-- Definitional unfolding of `PaperLib.Group.mifAlphabet`. -/
lemma mifAlphabet_def (S : Set G) :
    mifAlphabet S = insert mixedIdentityGen (Monoid.Coprod.inl '' S) := rfl

/-- Membership criterion for `PaperLib.Group.mifAlphabet`. -/
@[grind =] lemma mem_mifAlphabet_iff {S : Set G} {w : G ∗ Multiplicative ℤ} :
    w ∈ mifAlphabet S ↔ w = mixedIdentityGen ∨ ∃ s ∈ S, Monoid.Coprod.inl s = w := by
  simp [mifAlphabet_def]

/-- Finiteness of `PaperLib.Group.mifAlphabet S` when `S` is finite. -/
lemma finite_mifAlphabet {S : Set G} (hS : S.Finite) : (mifAlphabet S).Finite :=
  (hS.image Monoid.Coprod.inl).insert mixedIdentityGen

/-- When $S$ generates $G$, `PaperLib.Group.mifAlphabet S` generates $G ∗ \mathbb{Z}$. -/
theorem closure_mifAlphabet_eq_top {S : Set G} (hS : Subgroup.closure S = ⊤) :
    Subgroup.closure (mifAlphabet S) = ⊤ := by
  rw [eq_top_iff, ← Monoid.Coprod.closure_range_inl_union_inr, Subgroup.closure_le]
  rintro w (⟨g, rfl⟩ | ⟨k, rfl⟩)
  · have hg : g ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem s hs => exact Subgroup.subset_closure (mem_mifAlphabet_iff.mpr (Or.inr ⟨s, hs, rfl⟩))
    | one => rw [map_one]; exact Subgroup.one_mem _
    | mul _ _ _ _ ih₁ ih₂ => rw [map_mul]; exact Subgroup.mul_mem _ ih₁ ih₂
    | inv _ _ ih => rw [map_inv]; exact Subgroup.inv_mem _ ih
  · have hk : Monoid.Coprod.inr k = (mixedIdentityGen : G ∗ Multiplicative ℤ) ^ k.toAdd := by
      rw [mixedIdentityGen_def, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
    rw [hk]
    exact Subgroup.zpow_mem _ (Subgroup.subset_closure (mem_mifAlphabet_iff.mpr (Or.inl rfl))) _

/-- The MIF complexity $\kappa_S(w) \in \mathbb{N}$ of a word $w \in G ∗ \mathbb{Z}$ with respect
to $S \subseteq G$: the minimal $S$-word length of an element $g \in \langle S \rangle$ at which
`PaperLib.Group.mixedIdentityEval w g ≠ 1`, defaulting to $0$ when no such $g \in \langle S \rangle$
exists. -/
@[expose] noncomputable def mixedIdentityComplexity (S : Set G) (w : G ∗ Multiplicative ℤ) : ℕ :=
  sInf { k : ℕ | ∃ g : G, mixedIdentityEval w g ≠ 1 ∧ g ∈ Subgroup.closure S ∧ wordLength S g = k }

/-- Definitional unfolding of `PaperLib.Group.mixedIdentityComplexity`. -/
lemma mixedIdentityComplexity_def (S : Set G) (w : G ∗ Multiplicative ℤ) :
    mixedIdentityComplexity S w =
      sInf { k : ℕ | ∃ g : G, mixedIdentityEval w g ≠ 1 ∧
        g ∈ Subgroup.closure S ∧ wordLength S g = k } := rfl

/-- Any witness $g \in \langle S \rangle$ with `PaperLib.Group.mixedIdentityEval w g ≠ 1` bounds
`PaperLib.Group.mixedIdentityComplexity S w` from above by $|g|_S$. -/
lemma mixedIdentityComplexity_le_of_eval_ne_one {S : Set G} {w : G ∗ Multiplicative ℤ} {g : G}
    (hg : g ∈ Subgroup.closure S) (hw : mixedIdentityEval w g ≠ 1) :
    mixedIdentityComplexity S w ≤ wordLength S g :=
  Nat.sInf_le ⟨g, hw, hg, rfl⟩

/-- When no element of $\langle S \rangle$ witnesses `PaperLib.Group.mixedIdentityEval w g ≠ 1`,
`PaperLib.Group.mixedIdentityComplexity S w` takes the default value $0$. -/
lemma mixedIdentityComplexity_eq_zero_of_forall_eq_one {S : Set G} {w : G ∗ Multiplicative ℤ}
    (h : ∀ g ∈ Subgroup.closure S, mixedIdentityEval w g = 1) :
    mixedIdentityComplexity S w = 0 := by
  have hempty :
      { k : ℕ | ∃ g : G, mixedIdentityEval w g ≠ 1 ∧ g ∈ Subgroup.closure S ∧ wordLength S g = k } =
        ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨g, hne, hg, _⟩ ↦ hne (h g hg)
  rw [mixedIdentityComplexity_def, hempty, Nat.sInf_empty]

/-- If there exists $g \in \langle S \rangle$ with `PaperLib.Group.mixedIdentityEval w g ≠ 1`, then
this minimum complexity is attained by some witness $g \in \langle S \rangle$. -/
theorem exists_eval_ne_one_wordLength_eq_mixedIdentityComplexity {S : Set G}
    {w : G ∗ Multiplicative ℤ} (h : ∃ g ∈ Subgroup.closure S, mixedIdentityEval w g ≠ 1) :
    ∃ g : G, mixedIdentityEval w g ≠ 1 ∧ g ∈ Subgroup.closure S ∧
      wordLength S g = mixedIdentityComplexity S w := by
  obtain ⟨g₀, hg₀, hne₀⟩ := h
  exact Nat.sInf_mem
    (s := { k : ℕ | ∃ g : G, mixedIdentityEval w g ≠ 1 ∧
      g ∈ Subgroup.closure S ∧ wordLength S g = k })
    ⟨wordLength S g₀, g₀, hne₀, hg₀, rfl⟩

/-- If $w$ vanishes on every $g \in \langle S \rangle$ of word length at most $N$, and $w$ is
nonvanishing on some element of $\langle S \rangle$, then
`N + 1 ≤ PaperLib.Group.mixedIdentityComplexity S w`. -/
theorem le_mixedIdentityComplexity_of_forall_eq_one {S : Set G} {w : G ∗ Multiplicative ℤ}
    {N : ℕ} (hforall : ∀ g ∈ Subgroup.closure S, wordLength S g ≤ N → mixedIdentityEval w g = 1)
    (hex : ∃ g ∈ Subgroup.closure S, mixedIdentityEval w g ≠ 1) :
    N + 1 ≤ mixedIdentityComplexity S w := by
  obtain ⟨g, hne, hg, hlen⟩ := exists_eval_ne_one_wordLength_eq_mixedIdentityComplexity hex
  by_contra! hlt
  exact hne (hforall g hg (by omega))

/-- If $w$ vanishes on every $g \in \langle S \rangle$ of word length strictly less than $N$, and
$w$ is nonvanishing on some element of $\langle S \rangle$, then
`N ≤ PaperLib.Group.mixedIdentityComplexity S w`. -/
theorem le_mixedIdentityComplexity_of_forall_lt_eq_one {S : Set G} {w : G ∗ Multiplicative ℤ}
    {N : ℕ} (hforall : ∀ g ∈ Subgroup.closure S, wordLength S g < N → mixedIdentityEval w g = 1)
    (hex : ∃ g ∈ Subgroup.closure S, mixedIdentityEval w g ≠ 1) :
    N ≤ mixedIdentityComplexity S w := by
  obtain ⟨g, hne, hg, hlen⟩ := exists_eval_ne_one_wordLength_eq_mixedIdentityComplexity hex
  by_contra! hlt
  exact hne (hforall g hg (by omega))

/-- The set of complexities `PaperLib.Group.mixedIdentityComplexity S w` realized by nontrivial
words $w \in \langle \mathrm{mifAlphabet}(S) \rangle$ of word length at most $n$. -/
@[expose] def mifGrowthSet (S : Set G) (n : ℕ) : Set ℕ :=
  { k : ℕ | ∃ w : G ∗ Multiplicative ℤ, w ≠ 1 ∧ w ∈ Subgroup.closure (mifAlphabet S) ∧
    wordLength (mifAlphabet S) w ≤ n ∧ mixedIdentityComplexity S w = k }

/-- Definitional unfolding of `PaperLib.Group.mifGrowthSet`. -/
lemma mifGrowthSet_def (S : Set G) (n : ℕ) :
    mifGrowthSet S n =
      { k : ℕ | ∃ w : G ∗ Multiplicative ℤ, w ≠ 1 ∧ w ∈ Subgroup.closure (mifAlphabet S) ∧
        wordLength (mifAlphabet S) w ≤ n ∧ mixedIdentityComplexity S w = k } := rfl

/-- Membership criterion for `PaperLib.Group.mifGrowthSet`. -/
@[grind =] lemma mem_mifGrowthSet_iff {S : Set G} {n k : ℕ} :
    k ∈ mifGrowthSet S n ↔ ∃ w : G ∗ Multiplicative ℤ, w ≠ 1 ∧
      w ∈ Subgroup.closure (mifAlphabet S) ∧ wordLength (mifAlphabet S) w ≤ n ∧
      mixedIdentityComplexity S w = k := Iff.rfl

/-- The mixed-identity growth function $\mathrm{MIF}_S(n)$ of a subset $S \subseteq G$: the
supremum of `PaperLib.Group.mixedIdentityComplexity S w` over all nontrivial words
$w \in \langle \mathrm{mifAlphabet}(S) \rangle$ of word length at most $n$. -/
@[expose] noncomputable def mifGrowth (S : Set G) (n : ℕ) : ℕ :=
  sSup (mifGrowthSet S n)

/-- Definitional unfolding of `PaperLib.Group.mifGrowth`. -/
lemma mifGrowth_def (S : Set G) (n : ℕ) : mifGrowth S n = sSup (mifGrowthSet S n) := rfl

private lemma finite_symmUnit_pow {H : Type*} [_root_.Group H] {A : Set H} (hA : A.Finite) :
    ∀ n : ℕ, (symmUnit A ^ n).Finite
  | 0 => by rw [pow_zero]; exact Set.finite_one
  | n + 1 => by
    rw [pow_succ]
    exact (finite_symmUnit_pow hA n).mul ((hA.union hA.inv).union (Set.finite_singleton 1))

/-- For any finite subset $S \subseteq G$ and $n \in \mathbb{N}$, the set of complexities
`PaperLib.Group.mifGrowthSet S n` is finite and hence bounded above. -/
theorem bddAbove_mifGrowthSet {S : Set G} (hS : S.Finite) (n : ℕ) :
    BddAbove (mifGrowthSet S n) := by
  let ball : Set (G ∗ Multiplicative ℤ) := symmUnit (mifAlphabet S) ^ n
  have hball : ball.Finite := finite_symmUnit_pow (finite_mifAlphabet hS) n
  refine (hball.image (mixedIdentityComplexity S)).bddAbove.mono ?_
  rintro k ⟨w, _, hwcl, hwlen, rfl⟩
  exact ⟨w, mem_symmUnit_pow_of_wordLength_le hwcl hwlen, rfl⟩

/-- When $S \subseteq G$ is finite, every nontrivial word
$w \in \langle \mathrm{mifAlphabet}(S) \rangle$ of word length at most $n$ satisfies
`PaperLib.Group.mixedIdentityComplexity S w ≤ PaperLib.Group.mifGrowth S n`. -/
theorem mixedIdentityComplexity_le_mifGrowth {S : Set G} (hS : S.Finite) {n : ℕ}
    {w : G ∗ Multiplicative ℤ} (hw : w ≠ 1) (hwcl : w ∈ Subgroup.closure (mifAlphabet S))
    (hwlen : wordLength (mifAlphabet S) w ≤ n) :
    mixedIdentityComplexity S w ≤ mifGrowth S n :=
  le_csSup (bddAbove_mifGrowthSet hS n) ⟨w, hw, hwcl, hwlen, rfl⟩

/-- When $S \subseteq G$ is finite, `PaperLib.Group.mifGrowth S` is monotone in the word-length
bound. -/
theorem mifGrowth_mono {S : Set G} (hS : S.Finite) {m n : ℕ} (hmn : m ≤ n) :
    mifGrowth S m ≤ mifGrowth S n := by
  by_cases hne : (mifGrowthSet S m).Nonempty
  · exact csSup_le_csSup (bddAbove_mifGrowthSet hS n) hne fun _ ⟨w, hw, hwcl, hwlen, hk⟩ ↦
      ⟨w, hw, hwcl, hwlen.trans hmn, hk⟩
  · rw [mifGrowth_def, Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le _

/-- Changing between two finite generating sets $S_1, S_2$ of $G$ changes
`PaperLib.Group.mifGrowth` by at most a linear multiplicative factor in both argument and value. -/
theorem mifGrowth_le_mifGrowth_mul {S₁ S₂ : Set G}
    (hS₁ : S₁.Finite) (hgen₁ : Subgroup.closure S₁ = ⊤)
    (hS₂ : S₂.Finite) (hgen₂ : Subgroup.closure S₂ = ⊤) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, mifGrowth S₁ n ≤ C * mifGrowth S₂ (C * n) := by
  obtain ⟨K₁, hK₁_pos, hK₁⟩ := exists_wordLength_le_mul_wordLength hgen₂ hS₂ hgen₁
  have hgen₁' : Subgroup.closure (mifAlphabet S₁) = ⊤ := closure_mifAlphabet_eq_top hgen₁
  have hgen₂' : Subgroup.closure (mifAlphabet S₂) = ⊤ := closure_mifAlphabet_eq_top hgen₂
  obtain ⟨K₂, hK₂_pos, hK₂⟩ :=
    exists_wordLength_le_mul_wordLength hgen₁' (finite_mifAlphabet hS₁) hgen₂'
  refine ⟨max K₁ K₂, lt_of_lt_of_le hK₁_pos (le_max_left _ _), fun n ↦ ?_⟩
  by_cases hne : (mifGrowthSet S₁ n).Nonempty
  · refine csSup_le hne ?_
    rintro k ⟨w, hw, _, hwlen, rfl⟩
    have hcomp : mixedIdentityComplexity S₁ w ≤ K₁ * mixedIdentityComplexity S₂ w := by
      by_cases hex : ∃ g : G, mixedIdentityEval w g ≠ 1
      · obtain ⟨g, hge⟩ := hex
        obtain ⟨g₂, hne₂, _, hlen₂⟩ := exists_eval_ne_one_wordLength_eq_mixedIdentityComplexity
          ⟨g, hgen₂ ▸ Subgroup.mem_top g, hge⟩
        calc
          mixedIdentityComplexity S₁ w ≤ wordLength S₁ g₂ :=
            mixedIdentityComplexity_le_of_eval_ne_one (hgen₁ ▸ Subgroup.mem_top g₂) hne₂
          _ ≤ K₁ * wordLength S₂ g₂ := hK₁ g₂
          _ = K₁ * mixedIdentityComplexity S₂ w := by rw [hlen₂]
      · rw [mixedIdentityComplexity_eq_zero_of_forall_eq_one fun g _ ↦ by
          by_contra h; exact hex ⟨g, h⟩]
        exact Nat.zero_le _
    have hgrowth : mixedIdentityComplexity S₂ w ≤ mifGrowth S₂ (max K₁ K₂ * n) :=
      mixedIdentityComplexity_le_mifGrowth hS₂ hw (hgen₂' ▸ Subgroup.mem_top w)
        ((hK₂ w).trans (Nat.mul_le_mul (le_max_right _ _) hwlen))
    exact hcomp.trans (Nat.mul_le_mul (le_max_left _ _) hgrowth)
  · rw [mifGrowth_def, Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le _

end ComplexityAndGrowth

section Witnesses

/-- For any group $G$ and nonidentity element $a \in G$, the commutator
`⁅Monoid.Coprod.inl a, PaperLib.Group.mixedIdentityGen⁆` is nontrivial in $G ∗ \mathbb{Z}$. -/
lemma commutator_inl_mixedIdentityGen_ne_one {G : Type*} [_root_.Group G] {a : G} (ha : a ≠ 1) :
    ⁅Monoid.Coprod.inl (N := Multiplicative ℤ) a, mixedIdentityGen (G := G)⁆ ≠ 1 := by
  classical
  let φ₁ : G →* Equiv.Perm (Option G) :=
    { toFun := fun g ↦
        { toFun := Option.map (g * ·)
          invFun := Option.map (g⁻¹ * ·)
          left_inv := fun x ↦ by cases x <;> simp
          right_inv := fun x ↦ by cases x <;> simp }
      map_one' := by ext x; cases x <;> simp
      map_mul' := fun g h ↦ by ext x; cases x <;> simp [mul_assoc] }
  let τ : Equiv.Perm (Option G) := Equiv.swap none (some 1)
  let φ : G ∗ Multiplicative ℤ →* Equiv.Perm (Option G) := Monoid.Coprod.lift φ₁ (zpowersHom _ τ)
  let w : G ∗ Multiplicative ℤ :=
    ⁅Monoid.Coprod.inl (N := Multiplicative ℤ) a, mixedIdentityGen (G := G)⁆
  intro hcomm
  have hnone : (φ w) none = none := by
    rw [show w = 1 from hcomm, map_one, Equiv.Perm.coe_one, id_eq]
  have hcalc : (φ w) none = some 1 := by
    have hτ : φ (mixedIdentityGen (G := G)) = τ := by
      rw [mixedIdentityGen_def]
      simp [φ]
    have ha' : (some a⁻¹ : Option G) ≠ none ∧ (some a⁻¹ : Option G) ≠ some 1 :=
      ⟨Option.some_ne_none _, by simp [inv_eq_one, ha]⟩
    simp only [w, commutatorElement_def, map_mul, map_inv, Equiv.Perm.coe_mul,
      Function.comp_apply, Monoid.Coprod.lift_apply_inl, hτ, φ]
    rw [← map_inv φ₁]
    dsimp only [τ]
    rw [Equiv.swap_inv, Equiv.swap_apply_left]
    change φ₁ a (τ (φ₁ a⁻¹ (some 1))) = some 1
    have h1 : φ₁ a⁻¹ (some (1 : G)) = some a⁻¹ := by simp [φ₁]
    rw [h1, Equiv.swap_apply_of_ne_of_ne ha'.1 ha'.2]
    simp [φ₁]
  exact Option.some_ne_none 1 (hcalc.symm.trans hnone)

/-- A trivial group is never mixed-identity-free, since `PaperLib.Group.mixedIdentityGen` is a
mixed identity. -/
theorem not_isMixedIdentityFree_of_subsingleton {G : Type*} [_root_.Group G] [Subsingleton G] :
    ¬ IsMixedIdentityFree G := fun h ↦
  h.not_isMixedIdentity mixedIdentityGen
    ⟨by
      rw [mixedIdentityGen_def, ← map_one (Monoid.Coprod.inr : Multiplicative ℤ →* _),
        Monoid.Coprod.inr_injective.ne_iff]
      decide,
      fun _ ↦ Subsingleton.elim _ _⟩

/-- Every mixed-identity-free group is nontrivial. -/
theorem IsMixedIdentityFree.nontrivial {G : Type*} [_root_.Group G] [IsMixedIdentityFree G] :
    Nontrivial G := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  exact not_isMixedIdentityFree_of_subsingleton ‹_›

/-- Positive witness of a mixed identity: no nontrivial abelian group is mixed-identity-free, as
`⁅Monoid.Coprod.inl a, PaperLib.Group.mixedIdentityGen⁆` vanishes identically for any $a \neq 1$. -/
theorem not_isMixedIdentityFree_of_abelian {G : Type*} [_root_.Group G] [IsMulCommutative G]
    [Nontrivial G] : ¬ IsMixedIdentityFree G := fun h ↦ by
  obtain ⟨a, ha⟩ := exists_ne (1 : G)
  exact h.not_isMixedIdentity ⁅Monoid.Coprod.inl a, mixedIdentityGen⁆
    ⟨commutator_inl_mixedIdentityGen_ne_one ha,
      fun g ↦ by simp [commutatorElement_def, mul_comm' a g]⟩

/-- Every mixed-identity-free group is nonabelian. -/
theorem IsMixedIdentityFree.not_isMulCommutative {G : Type*} [_root_.Group G]
    [IsMixedIdentityFree G] : ¬ IsMulCommutative G := fun _ ↦
  have : Nontrivial G := IsMixedIdentityFree.nontrivial
  not_isMixedIdentityFree_of_abelian ‹_›

/-- Concrete positive witness: `Multiplicative ℤ` fails `PaperLib.Group.IsMixedIdentityFree`. -/
theorem not_isMixedIdentityFree_int : ¬ IsMixedIdentityFree (Multiplicative ℤ) :=
  not_isMixedIdentityFree_of_abelian

private def coprodFreeGroupEquiv {α : Type*} :
    FreeGroup α ∗ Multiplicative ℤ ≃* FreeGroup (Option α) :=
  MonoidHom.toMulEquiv
    (Monoid.Coprod.lift (FreeGroup.map Option.some) (zpowersHom _ (FreeGroup.of none)))
    (FreeGroup.lift (fun x ↦ x.elim mixedIdentityGen (Monoid.Coprod.inl ∘ FreeGroup.of)))
    (Monoid.Coprod.hom_ext (FreeGroup.ext_hom _ _ fun a ↦ by simp)
      (MonoidHom.ext_mint (by simp [mixedIdentityGen_def])))
    (FreeGroup.ext_hom _ _ fun x ↦ by
      cases x with
      | none => simp [mixedIdentityGen_def]
      | some a => simp)

private lemma lift_option_coprodFreeGroupEquiv {α : Type*} (w : FreeGroup α ∗ Multiplicative ℤ)
    (g : FreeGroup α) :
    FreeGroup.lift (fun x ↦ x.elim g FreeGroup.of) (coprodFreeGroupEquiv w) =
      mixedIdentityEval w g := by
  have h : (FreeGroup.lift (fun x ↦ x.elim g FreeGroup.of)).comp
      coprodFreeGroupEquiv.toMonoidHom = mixedIdentityEvalHom g :=
    Monoid.Coprod.hom_ext (FreeGroup.ext_hom _ _ fun a ↦ by simp [coprodFreeGroupEquiv])
      (MonoidHom.ext_mint (by simp [coprodFreeGroupEquiv]))
  exact DFunLike.congr_fun h w

private def syllableWord {X : Type*} (s : List (X × ℤ)) : List (X × Bool) :=
  s.flatMap fun p ↦ List.replicate p.2.natAbs (p.1, decide (0 ≤ p.2))

private lemma mk_syllableWord {X : Type*} (s : List (X × ℤ)) :
    FreeGroup.mk (syllableWord s) = FreeGroup.syllableProd s := by
  classical
  induction s with
  | nil => simp [syllableWord, ← FreeGroup.one_eq_mk]
  | cons p s ih =>
    simp only [syllableWord, List.flatMap_cons, ← FreeGroup.mul_mk, FreeGroup.syllableProd_cons]
    rw [← ih, ← FreeGroup.toWord_of_zpow p.1 p.2, FreeGroup.mk_toWord]
    rfl

private lemma isReduced_syllableWord {X : Type*} :
    ∀ {s : List (X × ℤ)}, FreeGroup.IsSyllableNormal s → FreeGroup.IsReduced (syllableWord s)
  | [], _ => .nil
  | [(x, e)], _ => by
    simp only [syllableWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact List.isChain_replicate_of_rel _ (fun _ ↦ rfl)
  | (x, e) :: (y, f) :: s, hs => by
    rw [FreeGroup.isSyllableNormal_iff] at hs
    have hs' : FreeGroup.IsSyllableNormal ((y, f) :: s) :=
      FreeGroup.isSyllableNormal_iff.mpr ⟨fun a ha ↦ hs.1 a (.tail _ ha), hs.2.tail⟩
    have ih := isReduced_syllableWord hs'
    rw [syllableWord, List.flatMap_cons]
    refine List.IsChain.append (List.isChain_replicate_of_rel _ (fun _ ↦ rfl)) ih ?_
    intro a ha b hb hxy
    have ha1 : a = (x, decide (0 ≤ e)) :=
      List.eq_of_mem_replicate (List.mem_of_mem_getLast? ha)
    have hne : f.natAbs ≠ 0 := Int.natAbs_eq_zero.not.mpr (hs.1 (y, f) (by simp))
    rw [List.flatMap_cons, List.head?_append_of_ne_nil _ (by simp [hne]),
      List.head?_replicate] at hb
    simp only [hne, ↓reduceIte, Option.mem_def, Option.some.injEq] at hb
    rw [ha1, ← hb] at hxy
    exact absurd hxy (List.isChain_cons_cons.mp hs.2).1

private lemma syllableProd_ne_one_of_isSyllableNormal {X : Type*} {s : List (X × ℤ)}
    (hs : FreeGroup.IsSyllableNormal s) (hne : s ≠ []) : FreeGroup.syllableProd s ≠ 1 := by
  classical
  have hred := (isReduced_syllableWord hs).reduce_eq
  rw [FreeGroup.isSyllableNormal_iff] at hs
  have hne' : syllableWord s ≠ [] := by
    cases s with
    | nil => exact absurd rfl hne
    | cons p s =>
      simp only [syllableWord, List.flatMap_cons, ne_eq, List.append_eq_nil_iff,
        List.replicate_eq_nil_iff]
      intro h
      exact hs.1 p List.mem_cons_self (Int.natAbs_eq_zero.mp h.1)
  intro h1
  rw [← FreeGroup.toWord_mk, mk_syllableWord, h1, FreeGroup.toWord_one] at hred
  exact hne' hred.symm

private def splitNone {α : Type*} :
    List (Option α × ℤ) → List (α × ℤ) × List (ℤ × List (α × ℤ))
  | [] => ([], [])
  | (none, e) :: rest => ([], (e, (splitNone rest).1) :: (splitNone rest).2)
  | (some a, e) :: rest => ((a, e) :: (splitNone rest).1, (splitNone rest).2)

private lemma lift_syllableProd_splitNone {α : Type*} (g : FreeGroup α)
    (s : List (Option α × ℤ)) :
    FreeGroup.lift (fun x ↦ x.elim g FreeGroup.of) (FreeGroup.syllableProd s) =
      FreeGroup.syllableProd (splitNone s).1 *
        ((splitNone s).2.map fun p ↦ g ^ p.1 * FreeGroup.syllableProd p.2).prod := by
  induction s with
  | nil => simp [splitNone]
  | cons p s ih =>
    rcases p with ⟨_ | a, e⟩
    · simp [splitNone, ih, mul_assoc]
    · simp [splitNone, ih, mul_assoc]

private lemma splitNone_props {α : Type*} :
    ∀ {s : List (Option α × ℤ)}, FreeGroup.IsSyllableNormal s →
      FreeGroup.IsSyllableNormal (splitNone s).1 ∧
      (∀ p ∈ (splitNone s).2, p.1 ≠ 0 ∧ FreeGroup.IsSyllableNormal p.2) ∧
      (∀ p ∈ (splitNone s).2.dropLast, p.2 ≠ []) ∧
      (s ≠ [] → (splitNone s).1 ≠ [] ∨ (splitNone s).2 ≠ [])
  | [], _ =>
    ⟨FreeGroup.isSyllableNormal_iff.mpr ⟨by simp [splitNone], .nil⟩, by simp [splitNone],
      by simp [splitNone], fun h ↦ absurd rfl h⟩
  | (none, e) :: s, hs => by
    rw [FreeGroup.isSyllableNormal_iff] at hs
    obtain ⟨hs_ne, hs_ch⟩ := hs
    have hs' : FreeGroup.IsSyllableNormal s :=
      FreeGroup.isSyllableNormal_iff.mpr ⟨fun a ha ↦ hs_ne a (.tail _ ha), hs_ch.tail⟩
    obtain ⟨hhd, htl, hdrop, _⟩ := splitNone_props hs'
    have he : e ≠ 0 := hs_ne (none, e) List.mem_cons_self
    refine ⟨FreeGroup.isSyllableNormal_iff.mpr ⟨by simp [splitNone], .nil⟩, ?_, ?_,
      fun _ ↦ Or.inr (by simp [splitNone])⟩
    · simp only [splitNone, List.mem_cons, forall_eq_or_imp]
      exact ⟨⟨he, hhd⟩, htl⟩
    · cases htl_eq : (splitNone s).2 with
      | nil => simp [splitNone, htl_eq]
      | cons q l =>
        rw [splitNone, htl_eq, List.dropLast_cons_of_ne_nil (by simp)]
        simp only [List.mem_cons, forall_eq_or_imp]
        refine ⟨?_, ?_⟩
        · cases s with
          | nil => simp [splitNone] at htl_eq
          | cons r s' =>
            rcases r with ⟨_ | a, f⟩
            · exact absurd rfl ((List.isChain_cons_cons.mp hs_ch).1)
            · simp [splitNone]
        · rw [← htl_eq]
          exact hdrop
  | (some a, e) :: s, hs => by
    rw [FreeGroup.isSyllableNormal_iff] at hs
    obtain ⟨hs_ne, hs_ch⟩ := hs
    have hs' : FreeGroup.IsSyllableNormal s :=
      FreeGroup.isSyllableNormal_iff.mpr ⟨fun x hx ↦ hs_ne x (.tail _ hx), hs_ch.tail⟩
    obtain ⟨hhd, htl, hdrop, _⟩ := splitNone_props hs'
    have he : e ≠ 0 := hs_ne (some a, e) List.mem_cons_self
    rw [FreeGroup.isSyllableNormal_iff] at hhd
    refine ⟨FreeGroup.isSyllableNormal_iff.mpr ⟨?_, ?_⟩, htl, hdrop,
      fun _ ↦ Or.inl (by simp [splitNone])⟩
    · simp only [splitNone, List.mem_cons, forall_eq_or_imp]
      exact ⟨he, hhd.1⟩
    · rcases s with _ | ⟨⟨_ | b, f⟩, s'⟩
      · simp [splitNone]
      · simp [splitNone]
      · have hab : a ≠ b := by simpa using (List.isChain_cons_cons.mp hs_ch).1
        rw [splitNone] at hhd ⊢
        exact List.isChain_cons_cons.mpr ⟨hab, hhd.2⟩

/-- Negative witness of a mixed identity: every nonabelian free group (rank at least $2$) is
mixed-identity-free. -/
theorem isMixedIdentityFree_freeGroup {α : Type*} [Nontrivial α] :
    IsMixedIdentityFree (FreeGroup α) := by
  classical
  rw [isMixedIdentityFree_iff_forall_ne_one]
  intro w hw
  have hu : coprodFreeGroupEquiv w ≠ 1 := by
    simpa [map_eq_one_iff _ coprodFreeGroupEquiv.injective] using hw
  obtain ⟨s, hs, hsu⟩ := FreeGroup.exists_isSyllableNormal (coprodFreeGroupEquiv w)
  have hs_ne : s ≠ [] := by
    rintro rfl
    exact hu (by simpa using hsu.symm)
  obtain ⟨hhd, htl, hdrop, hnon⟩ := splitNone_props hs
  rcases eq_or_ne (splitNone s).2 [] with htl_empty | htl_ne
  · have hhd_ne : (splitNone s).1 ≠ [] := (hnon hs_ne).resolve_right (not_not.mpr htl_empty)
    refine ⟨1, ?_⟩
    rw [← lift_option_coprodFreeGroupEquiv, ← hsu, lift_syllableProd_splitNone, htl_empty,
      List.map_nil, List.prod_nil, mul_one]
    exact syllableProd_ne_one_of_isSyllableNormal hhd hhd_ne
  · obtain ⟨a₀, a₁, ha₀₁⟩ := exists_pair_ne α
    let emb : FreeGroup (Fin 2) →* FreeGroup α :=
      FreeGroup.map (Fin.cases a₀ (fun _ ↦ a₁))
    have hemb : Function.Injective emb := by
      refine FreeGroup.map_injective fun i j hij ↦ ?_
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij ha₀₁
      · exact absurd hij.symm ha₀₁
      · rfl
    let conjLift : FreeGroup ℤ →* FreeGroup (Fin 2) :=
      FreeGroup.lift fun k : ℤ ↦
        FreeGroup.of (1 : Fin 2) ^ k * FreeGroup.of 0 * (FreeGroup.of 1 ^ k)⁻¹
    let conjMap : FreeGroup ℤ →* FreeGroup α := emb.comp conjLift
    have hconj : Function.Injective conjMap := by
      refine hemb.comp (Function.Injective.of_comp (f := FreeGroup.lift
        ![Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (2 : ℤ),
          Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (2 : ℤ)]) ?_)
      have hcomp : (FreeGroup.lift
          ![Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (2 : ℤ),
            Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (2 : ℤ)]).comp
          conjLift = FreeGroup.lift fun k : ℤ ↦
            Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (2 : ℤ) ^ k *
              Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (2 : ℤ) *
              (Matrix.SpecialLinearGroup.transvection
                (one_ne_zero : (1 : Fin 2) ≠ 0) (2 : ℤ) ^ k)⁻¹ := by
        ext k; simp [conjLift]
      simpa only [← MonoidHom.coe_comp, hcomp, id_eq] using
        TauCeti.injective_freeGroup_lift_conj_transvection_two Function.injective_id
    let f : ℤ → FreeGroup α := fun k ↦ conjMap (FreeGroup.of k)
    have hf_ne : ∀ k : ℤ, f k ≠ 1 := fun k hk ↦
      FreeGroup.of_ne_one k (hconj (hk.trans (map_one conjMap).symm))
    have hf_ncomm : ∀ {k₁ k₂ : ℤ}, k₁ ≠ k₂ → ¬ Commute (f k₁) (f k₂) := by
      intro k₁ k₂ hne hc
      refine hne (FreeGroup.eq_of_commute_of_of ?_)
      exact show Commute (FreeGroup.of k₁) (FreeGroup.of k₂) from
        hconj (by simpa [f, ← map_mul] using hc.eq)
    let seps : List (FreeGroup α) :=
      ((splitNone s).2.dropLast).map (fun p ↦ FreeGroup.syllableProd p.2)
    have hseps_ne : ∀ b ∈ seps, b ≠ 1 := by
      intro b hb
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
      have hp' := List.dropLast_subset _ hp
      exact syllableProd_ne_one_of_isSyllableNormal (htl p hp').2 (hdrop p hp)
    have hex_k : ∃ k : ℤ, ∀ b ∈ seps, ¬ Commute b (f k) := by
      have hfin : ∀ b ∈ seps, ∃ k₀ : ℤ, ∀ k : ℤ, Commute b (f k) → k = k₀ := by
        intro b hb
        by_cases hex : ∃ k₀ : ℤ, Commute b (f k₀)
        · obtain ⟨k₀, hk₀⟩ := hex
          refine ⟨k₀, fun k hk ↦ ?_⟩
          by_contra hne
          exact hf_ncomm hne ((_root_.Group.isCommTransitive_iff _).mp
            IsFreeGroup.isCommTransitive (f k) b (f k₀) (hseps_ne b hb) hk.symm hk₀)
        · exact ⟨0, fun k hk ↦ absurd ⟨k, hk⟩ hex⟩
      choose bad hbad using fun b : { x // x ∈ seps } ↦ hfin b.1 b.2
      have : Finite { x // x ∈ seps } := seps.finite_toSet
      obtain ⟨k, hk⟩ :=
        Infinite.exists_notMem_finset ((Finset.univ : Finset { x // x ∈ seps }).image bad)
      refine ⟨k, fun b hb hcomm ↦ hk ?_⟩
      exact Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_univ _, (hbad ⟨b, hb⟩ k hcomm).symm⟩
    obtain ⟨k, hk⟩ := hex_k
    let l : List (ℤ × FreeGroup α) :=
      (splitNone s).2.map fun p ↦ (p.1, FreeGroup.syllableProd p.2)
    have hl_ne : l ≠ [] := by simpa [l] using htl_ne
    have hl_exp : ∀ p ∈ l, p.1 ≠ 0 := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact (htl q hq).1
    have hl_chain : l.IsChain fun p q ↦
        p.2 ∈ Subgroup.centralizer {f k} → p.1.sign = q.1.sign := by
      rw [List.isChain_iff_getElem]
      intro i hi hcent
      have hi' : i < (splitNone s).2.dropLast.length := by
        simp only [l, List.length_map] at hi
        rw [List.length_dropLast]
        omega
      have hi_len : i < (splitNone s).2.length := by
        simp only [l, List.length_map] at hi
        omega
      have hmem : l[i].2 ∈ seps := by
        simp only [l, seps, List.getElem_map, List.mem_map]
        refine ⟨(splitNone s).2[i], ?_, rfl⟩
        rw [← List.getElem_dropLast hi']
        exact List.getElem_mem _
      exact absurd (Subgroup.mem_centralizer_singleton_iff.mp hcent) (hk _ hmem)
    obtain ⟨N, hN⟩ := _root_.Group.IsBP.exists_forall_mul_prod_ne_one
      FreeGroup.isBP IsFreeGroup.isCSA (hf_ne k) (FreeGroup.syllableProd (splitNone s).1)
      hl_ne hl_exp hl_chain
    refine ⟨f k ^ N, ?_⟩
    rw [← lift_option_coprodFreeGroupEquiv, ← hsu, lift_syllableProd_splitNone]
    have hprod : ((splitNone s).2.map fun p ↦ (f k ^ N) ^ p.1 * FreeGroup.syllableProd p.2) =
        l.map fun p ↦ f k ^ ((N : ℤ) * p.1) * p.2 := by
      rw [List.map_map]
      refine List.map_congr_left fun p _ ↦ ?_
      simp [← zpow_natCast, ← zpow_mul, mul_comm]
    rw [hprod]
    exact hN N le_rfl

/-- Concrete mixed-identity-free witness: the free group of rank $2$ is mixed-identity-free. -/
instance instIsMixedIdentityFreeFreeGroupFinTwo : IsMixedIdentityFree (FreeGroup (Fin 2)) :=
  isMixedIdentityFree_freeGroup

/-- Concrete theorem form of mixed-identity-freeness for `FreeGroup (Fin 2)`. -/
theorem isMixedIdentityFree_freeGroup_fin_two : IsMixedIdentityFree (FreeGroup (Fin 2)) :=
  inferInstance

end Witnesses

end Group

end PaperLib
