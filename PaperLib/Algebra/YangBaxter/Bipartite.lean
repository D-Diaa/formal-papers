module

public import PaperLib.Algebra.YangBaxter.SetTheoretic

import Mathlib.Tactic.Group

/-!
# Bipartite Set-Theoretic Solutions of the Yang--Baxter Equation

This module develops the theory of **bipartite set-theoretic solutions** of the braid equation and
the quantum Yang--Baxter equation (QYBE) on a disjoint union $Y \oplus Z$, associated to an
arbitrary family $g : Y \to \mathrm{Perm}(Z)$ of permutations of $Z$, together with their
intrinsic summand partition, isomorphism classification in the non-split case, and explicit
automorphism group isomorphisms.

## Main declarations

- `YangBaxter.Bipartite.braidMap`, `YangBaxter.Bipartite.qybeMap`,
  `YangBaxter.Bipartite.IsSplit`, `YangBaxter.Bipartite.IsBipartiteBraid`,
  `YangBaxter.Bipartite.IsBipartiteQYBE`: core bipartite braid/QYBE maps, split predicate, and
  isomorphism-invariant bipartite solution predicates.
- `YangBaxter.Bipartite.involutive_braidMap`, `YangBaxter.Bipartite.bijective_braidMap`,
  `YangBaxter.Bipartite.isYBESolution_braidMap`,
  `YangBaxter.Bipartite.isInvolutiveYBESolution_braidMap`,
  `YangBaxter.Bipartite.isQYBESolution_qybeMap`, `YangBaxter.Bipartite.isUnitary_qybeMap`,
  `YangBaxter.Bipartite.bijective_qybeMap`, `YangBaxter.Bipartite.isDiagonal_qybeMap`,
  `YangBaxter.Bipartite.isLyubashenkoType_qybeMap`: involutivity, bijectivity, braid/QYBE
  satisfaction, unitarity, diagonal type, and Lyubashenko type.
- `YangBaxter.Bipartite.HasPropertyP`, `YangBaxter.Bipartite.solEquivOfSumCongr`,
  `YangBaxter.Bipartite.extractSumCongrOfNotIsSplit`,
  `YangBaxter.Bipartite.nonempty_solEquiv_braidMap_iff_of_not_isSplit`: intrinsic property `(P)`,
  summand preservation, and isomorphism classification of non-split bipartite solutions.
- `YangBaxter.Bipartite.autSubgroup`, `YangBaxter.Bipartite.autSubgroupHom`,
  `YangBaxter.Bipartite.autSubgroupMulEquiv`: subgroup $H \le \mathrm{Perm}(Y) \times
  \mathrm{Perm}(Z)$ and its group isomorphism onto $\mathrm{Aut}(Y \oplus Z, R_g)$ in the non-split
  case.
- `YangBaxter.Bipartite.setNormalizer`, `YangBaxter.Bipartite.uniqueConjPerm`,
  `YangBaxter.Bipartite.autEquivSetNormalizer`,
  `YangBaxter.Bipartite.qybeAutEquivBraidAut`,
  `YangBaxter.Bipartite.qybeAutEquivSetNormalizer`: set normalizer in $\mathrm{Perm}(Z)$ and
  explicit group isomorphisms $\mathrm{Aut}(Y \oplus Z, R_g) \simeq \mathrm{Aut}(Y \oplus Z, r_g)
  \simeq N(\mathrm{range}\,g)$ for non-split injective families $g$.
- `YangBaxter.Bipartite.exists_nontrivial_isSplit`,
  `YangBaxter.Bipartite.exists_nontrivial_not_isSplit`,
  `YangBaxter.Bipartite.exists_nontrivial_isBipartiteBraid`,
  `YangBaxter.Bipartite.exists_nontrivial_not_isBipartiteBraid`,
  `YangBaxter.Bipartite.exists_nontrivial_isBipartiteQYBE`,
  `YangBaxter.Bipartite.exists_nontrivial_not_isBipartiteQYBE`: nontrivial positive and negative
  separation witnesses.
-/

@[expose] public section

namespace YangBaxter.Bipartite

/-! ### Section 1: Core Bipartite Maps, Split Predicate, and Isomorphism-Invariant Classes -/

section Defs
variable {Y Z : Type*}

/-- The bipartite braid map $R_g : (Y \oplus Z) \times (Y \oplus Z) \to (Y \oplus Z) \times
(Y \oplus Z)$ associated to a family of permutations $g : Y \to \mathrm{Perm}(Z)$.
It acts as the identity on pairs in the same summand, sends $(\mathrm{inl}\,y, \mathrm{inr}\,z)$
to $(\mathrm{inr}(g(y)(z)), \mathrm{inl}\,y)$, and sends $(\mathrm{inr}\,z, \mathrm{inl}\,y)$ to
$(\mathrm{inl}\,y, \mathrm{inr}(g(y)^{-1}(z)))$. -/
def braidMap (g : Y → Equiv.Perm Z) : (Y ⊕ Z) × (Y ⊕ Z) → (Y ⊕ Z) × (Y ⊕ Z)
  | (Sum.inl y, Sum.inl y') => (Sum.inl y, Sum.inl y')
  | (Sum.inr z, Sum.inr z') => (Sum.inr z, Sum.inr z')
  | (Sum.inl y, Sum.inr z) => (Sum.inr (g y z), Sum.inl y)
  | (Sum.inr z, Sum.inl y) => (Sum.inl y, Sum.inr ((g y)⁻¹ z))

lemma braidMap_def (g : Y → Equiv.Perm Z) (p : (Y ⊕ Z) × (Y ⊕ Z)) :
    braidMap g p =
      match p with
      | (Sum.inl y, Sum.inl y') => (Sum.inl y, Sum.inl y')
      | (Sum.inr z, Sum.inr z') => (Sum.inr z, Sum.inr z')
      | (Sum.inl y, Sum.inr z) => (Sum.inr (g y z), Sum.inl y)
      | (Sum.inr z, Sum.inl y) => (Sum.inl y, Sum.inr ((g y)⁻¹ z)) := rfl

@[simp, grind =]
lemma braidMap_inl_inl (g : Y → Equiv.Perm Z) (y y' : Y) :
    braidMap g (Sum.inl y, Sum.inl y') = (Sum.inl y, Sum.inl y') := rfl

@[simp, grind =]
lemma braidMap_inr_inr (g : Y → Equiv.Perm Z) (z z' : Z) :
    braidMap g (Sum.inr z, Sum.inr z') = (Sum.inr z, Sum.inr z') := rfl

@[simp, grind =]
lemma braidMap_inl_inr (g : Y → Equiv.Perm Z) (y : Y) (z : Z) :
    braidMap g (Sum.inl y, Sum.inr z) = (Sum.inr (g y z), Sum.inl y) := rfl

@[simp, grind =]
lemma braidMap_inr_inl (g : Y → Equiv.Perm Z) (z : Z) (y : Y) :
    braidMap g (Sum.inr z, Sum.inl y) = (Sum.inl y, Sum.inr ((g y)⁻¹ z)) := rfl

/-- The bipartite QYBE map $r_g = \tau_{Y \oplus Z} \circ R_g$ on
$(Y \oplus Z) \times (Y \oplus Z)$ associated to a family of permutations
$g : Y \to \mathrm{Perm}(Z)$. -/
def qybeMap (g : Y → Equiv.Perm Z) : (Y ⊕ Z) × (Y ⊕ Z) → (Y ⊕ Z) × (Y ⊕ Z) :=
  Prod.swap ∘ braidMap g

lemma qybeMap_def (g : Y → Equiv.Perm Z) :
    qybeMap g = Prod.swap ∘ braidMap g := rfl

@[simp, grind =]
lemma qybeMap_inl_inl (g : Y → Equiv.Perm Z) (y y' : Y) :
    qybeMap g (Sum.inl y, Sum.inl y') = (Sum.inl y', Sum.inl y) := rfl

@[simp, grind =]
lemma qybeMap_inr_inr (g : Y → Equiv.Perm Z) (z z' : Z) :
    qybeMap g (Sum.inr z, Sum.inr z') = (Sum.inr z', Sum.inr z) := rfl

@[simp, grind =]
lemma qybeMap_inl_inr (g : Y → Equiv.Perm Z) (y : Y) (z : Z) :
    qybeMap g (Sum.inl y, Sum.inr z) = (Sum.inl y, Sum.inr (g y z)) := rfl

@[simp, grind =]
lemma qybeMap_inr_inl (g : Y → Equiv.Perm Z) (z : Z) (y : Y) :
    qybeMap g (Sum.inr z, Sum.inl y) = (Sum.inr ((g y)⁻¹ z), Sum.inl y) := rfl

/-- A family of permutations $g : Y \to \mathrm{Perm}(Z)$ is **split** if $g(y) = 1$ for every
$y \in Y$. -/
def IsSplit (g : Y → Equiv.Perm Z) : Prop := ∀ y : Y, g y = 1

lemma isSplit_def (g : Y → Equiv.Perm Z) : IsSplit g = (∀ y : Y, g y = 1) := rfl

@[simp, grind =]
lemma isSplit_iff (g : Y → Equiv.Perm Z) : IsSplit g ↔ ∀ y : Y, g y = 1 := Iff.rfl

/-- Every family $g : Y \to \mathrm{Perm}(Z)$ with empty $Y$ is split. -/
theorem isSplit_of_isEmpty_left [IsEmpty Y] (g : Y → Equiv.Perm Z) : IsSplit g :=
  fun y ↦ isEmptyElim y

/-- Every family $g : Y \to \mathrm{Perm}(Z)$ with subsingleton $Z$ is split. -/
theorem isSplit_of_subsingleton_right [Subsingleton Z] (g : Y → Equiv.Perm Z) : IsSplit g :=
  fun y ↦ Equiv.ext fun z ↦ Subsingleton.elim (g y z) z

/-- Conjugating `YangBaxter.Bipartite.braidMap g` by `Prod.swap` inverts every permutation in the
family: $\tau \circ R_g \circ \tau = R_{y \mapsto g(y)^{-1}}$. -/
theorem braidMap_swap_conj (g : Y → Equiv.Perm Z) :
    Prod.swap ∘ braidMap g ∘ Prod.swap = braidMap (fun y ↦ (g y)⁻¹) :=
  funext fun ⟨x, x'⟩ ↦ by cases x <;> cases x' <;> simp

end Defs

/-! ### Section 2: Involutivity, Braid/QYBE Satisfaction, and Unitarity -/

section SolutionProperties
variable {Y Z : Type*}

/-- For every family $g : Y \to \mathrm{Perm}(Z)$, `YangBaxter.Bipartite.braidMap g` is
involutive. -/
theorem involutive_braidMap (g : Y → Equiv.Perm Z) : Function.Involutive (braidMap g) :=
  fun ⟨x, x'⟩ ↦ by cases x <;> cases x' <;> simp

/-- For every family $g : Y \to \mathrm{Perm}(Z)$, `YangBaxter.Bipartite.braidMap g` is
bijective. -/
theorem bijective_braidMap (g : Y → Equiv.Perm Z) : Function.Bijective (braidMap g) :=
  (involutive_braidMap g).bijective

/-- For every family $g : Y \to \mathrm{Perm}(Z)$, `YangBaxter.Bipartite.braidMap g` satisfies the
set-theoretic braid (Yang--Baxter) equation. -/
theorem isYBESolution_braidMap (g : Y → Equiv.Perm Z) : IsYBESolution (braidMap g) :=
  (isYBESolution_iff_forall _).mpr fun x₁ x₂ x₃ ↦ by
    cases x₁ <;> cases x₂ <;> cases x₃ <;> simp

/-- For every family $g : Y \to \mathrm{Perm}(Z)$, `YangBaxter.Bipartite.braidMap g` is an
involutive set-theoretic solution of the braid equation. -/
theorem isInvolutiveYBESolution_braidMap (g : Y → Equiv.Perm Z) :
    IsInvolutiveYBESolution (braidMap g) :=
  ⟨isYBESolution_braidMap g, involutive_braidMap g⟩

/-- For every family $g : Y \to \mathrm{Perm}(Z)$, `YangBaxter.Bipartite.qybeMap g` is a
set-theoretic solution of the quantum Yang--Baxter equation. -/
theorem isQYBESolution_qybeMap (g : Y → Equiv.Perm Z) : IsQYBESolution (qybeMap g) :=
  (isYBESolution_iff_isQYBESolution_swap_comp (braidMap g)).mp (isYBESolution_braidMap g)

/-- For every family $g : Y \to \mathrm{Perm}(Z)$, `YangBaxter.Bipartite.qybeMap g` is unitary. -/
theorem isUnitary_qybeMap (g : Y → Equiv.Perm Z) : IsUnitary (qybeMap g) :=
  (isUnitary_swap_comp_iff_involutive (braidMap g)).mpr (involutive_braidMap g)

/-- For every family $g : Y \to \mathrm{Perm}(Z)$, `YangBaxter.Bipartite.qybeMap g` is
bijective. -/
theorem bijective_qybeMap (g : Y → Equiv.Perm Z) : Function.Bijective (qybeMap g) :=
  (isUnitary_qybeMap g).bijective

/-- For every family $g : Y \to \mathrm{Perm}(Z)$, `YangBaxter.Bipartite.qybeMap g` is of diagonal
type. -/
theorem isDiagonal_qybeMap (g : Y → Equiv.Perm Z) : IsDiagonal (qybeMap g) :=
  fun x ↦ by cases x <;> rfl

/-- For every family $g : Y \to \mathrm{Perm}(Z)$, `YangBaxter.Bipartite.qybeMap g` is a QYBE
solution of Lyubashenko type. -/
theorem isLyubashenkoType_qybeMap (g : Y → Equiv.Perm Z) : IsLyubashenkoType (qybeMap g) :=
  (isDiagonal_qybeMap g).isLyubashenkoType (isQYBESolution_qybeMap g)

end SolutionProperties

section BipartitePredicates
universe u
variable {X X' : Type u}

/-- A map $R : X \times X \to X \times X$ is a **bipartite braid solution** if it is isomorphic via
`YangBaxter.SolEquiv` to `YangBaxter.Bipartite.braidMap g` for some $Y, Z$ and
$g : Y \to \mathrm{Perm}(Z)$. -/
def IsBipartiteBraid (R : X × X → X × X) : Prop :=
  ∃ (Y Z : Type u) (g : Y → Equiv.Perm Z), Nonempty (SolEquiv R (braidMap g))

lemma isBipartiteBraid_def (R : X × X → X × X) :
    IsBipartiteBraid R =
      ∃ (Y Z : Type u) (g : Y → Equiv.Perm Z), Nonempty (SolEquiv R (braidMap g)) := rfl

@[simp, grind =]
lemma isBipartiteBraid_iff (R : X × X → X × X) :
    IsBipartiteBraid R ↔
      ∃ (Y Z : Type u) (g : Y → Equiv.Perm Z), Nonempty (SolEquiv R (braidMap g)) := Iff.rfl

/-- Every `YangBaxter.Bipartite.braidMap g` satisfies `YangBaxter.Bipartite.IsBipartiteBraid`. -/
theorem isBipartiteBraid_braidMap {Y Z : Type u} (g : Y → Equiv.Perm Z) :
    IsBipartiteBraid (braidMap g) :=
  ⟨Y, Z, g, ⟨SolEquiv.refl _⟩⟩

/-- Invariance of `YangBaxter.Bipartite.IsBipartiteBraid` under `YangBaxter.SolEquiv`. -/
theorem isBipartiteBraid_congr {R : X × X → X × X} {R' : X' × X' → X' × X'}
    (e : SolEquiv R R') : IsBipartiteBraid R ↔ IsBipartiteBraid R' :=
  ⟨fun ⟨Y, Z, g, ⟨φ⟩⟩ ↦ ⟨Y, Z, g, ⟨(SolEquiv.symm e).trans φ⟩⟩,
   fun ⟨Y, Z, g, ⟨φ⟩⟩ ↦ ⟨Y, Z, g, ⟨e.trans φ⟩⟩⟩

/-- Every bipartite braid solution is involutive. -/
theorem IsBipartiteBraid.involutive {R : X × X → X × X} (h : IsBipartiteBraid R) :
    Function.Involutive R :=
  let ⟨_, _, g, ⟨φ⟩⟩ := h; φ.involutive_iff.mpr (involutive_braidMap g)

/-- Every bipartite braid solution is bijective. -/
theorem IsBipartiteBraid.bijective {R : X × X → X × X} (h : IsBipartiteBraid R) :
    Function.Bijective R :=
  h.involutive.bijective

/-- Every bipartite braid solution satisfies the set-theoretic braid equation. -/
theorem IsBipartiteBraid.isYBESolution {R : X × X → X × X} (h : IsBipartiteBraid R) :
    IsYBESolution R :=
  let ⟨_, _, g, ⟨φ⟩⟩ := h; φ.isYBESolution_iff.mpr (isYBESolution_braidMap g)

/-- Every bipartite braid solution is an involutive set-theoretic solution of the braid equation. -/
theorem IsBipartiteBraid.isInvolutiveYBESolution {R : X × X → X × X} (h : IsBipartiteBraid R) :
    IsInvolutiveYBESolution R :=
  ⟨h.isYBESolution, h.involutive⟩

/-- A map $r : X \times X \to X \times X$ is a **bipartite QYBE solution** if it is isomorphic via
`YangBaxter.SolEquiv` to `YangBaxter.Bipartite.qybeMap g` for some $Y, Z$ and
$g : Y \to \mathrm{Perm}(Z)$. -/
def IsBipartiteQYBE (r : X × X → X × X) : Prop :=
  ∃ (Y Z : Type u) (g : Y → Equiv.Perm Z), Nonempty (SolEquiv r (qybeMap g))

lemma isBipartiteQYBE_def (r : X × X → X × X) :
    IsBipartiteQYBE r =
      ∃ (Y Z : Type u) (g : Y → Equiv.Perm Z), Nonempty (SolEquiv r (qybeMap g)) := rfl

@[simp, grind =]
lemma isBipartiteQYBE_iff (r : X × X → X × X) :
    IsBipartiteQYBE r ↔
      ∃ (Y Z : Type u) (g : Y → Equiv.Perm Z), Nonempty (SolEquiv r (qybeMap g)) := Iff.rfl

/-- Every `YangBaxter.Bipartite.qybeMap g` satisfies `YangBaxter.Bipartite.IsBipartiteQYBE`. -/
theorem isBipartiteQYBE_qybeMap {Y Z : Type u} (g : Y → Equiv.Perm Z) :
    IsBipartiteQYBE (qybeMap g) :=
  ⟨Y, Z, g, ⟨SolEquiv.refl _⟩⟩

/-- Invariance of `YangBaxter.Bipartite.IsBipartiteQYBE` under `YangBaxter.SolEquiv`. -/
theorem isBipartiteQYBE_congr {r : X × X → X × X} {r' : X' × X' → X' × X'}
    (e : SolEquiv r r') : IsBipartiteQYBE r ↔ IsBipartiteQYBE r' :=
  ⟨fun ⟨Y, Z, g, ⟨φ⟩⟩ ↦ ⟨Y, Z, g, ⟨(SolEquiv.symm e).trans φ⟩⟩,
   fun ⟨Y, Z, g, ⟨φ⟩⟩ ↦ ⟨Y, Z, g, ⟨e.trans φ⟩⟩⟩

private theorem swap_comp_swap_comp (f : X × X → X × X) :
    Prod.swap ∘ (Prod.swap ∘ f) = f :=
  funext fun p ↦ Prod.swap_swap (f p)

/-- Dictionary between bipartite QYBE and bipartite braid solutions: $r$ is a bipartite QYBE
solution if and only if $\tau_X \circ r$ is a bipartite braid solution. -/
theorem isBipartiteQYBE_iff_swap_comp (r : X × X → X × X) :
    IsBipartiteQYBE r ↔ IsBipartiteBraid (Prod.swap ∘ r) :=
  ⟨fun ⟨Y, Z, g, ⟨φ⟩⟩ ↦ ⟨Y, Z, g, ⟨by
      rw [qybeMap_def] at φ
      simpa only [swap_comp_swap_comp] using SolEquiv.toSwapComp φ⟩⟩,
   fun ⟨Y, Z, g, ⟨φ⟩⟩ ↦ ⟨Y, Z, g, ⟨by
      simpa only [swap_comp_swap_comp, ← qybeMap_def] using SolEquiv.toSwapComp φ⟩⟩⟩

/-- Dual dictionary: $R$ is a bipartite braid solution if and only if $\tau_X \circ R$ is a
bipartite QYBE solution. -/
theorem isBipartiteBraid_iff_swap_comp (R : X × X → X × X) :
    IsBipartiteBraid R ↔ IsBipartiteQYBE (Prod.swap ∘ R) := by
  rw [isBipartiteQYBE_iff_swap_comp, swap_comp_swap_comp]

/-- Every bipartite QYBE solution satisfies `YangBaxter.IsQYBESolution`. -/
theorem IsBipartiteQYBE.isQYBESolution {r : X × X → X × X} (h : IsBipartiteQYBE r) :
    IsQYBESolution r :=
  let ⟨_, _, g, ⟨φ⟩⟩ := h; φ.isQYBESolution_iff.mpr (isQYBESolution_qybeMap g)

/-- Every bipartite QYBE solution is unitary. -/
theorem IsBipartiteQYBE.isUnitary {r : X × X → X × X} (h : IsBipartiteQYBE r) : IsUnitary r :=
  let ⟨_, _, g, ⟨φ⟩⟩ := h; φ.isUnitary_iff.mpr (isUnitary_qybeMap g)

/-- Every bipartite QYBE solution is bijective. -/
theorem IsBipartiteQYBE.bijective {r : X × X → X × X} (h : IsBipartiteQYBE r) :
    Function.Bijective r :=
  h.isUnitary.bijective

/-- Every bipartite QYBE solution is of diagonal type. -/
theorem IsBipartiteQYBE.isDiagonal {r : X × X → X × X} (h : IsBipartiteQYBE r) : IsDiagonal r :=
  let ⟨_, _, g, ⟨φ⟩⟩ := h; φ.isDiagonal_iff.mpr (isDiagonal_qybeMap g)

/-- Every bipartite QYBE solution is of Lyubashenko type. -/
theorem IsBipartiteQYBE.isLyubashenkoType {r : X × X → X × X} (h : IsBipartiteQYBE r) :
    IsLyubashenkoType r :=
  let ⟨_, _, g, ⟨φ⟩⟩ := h; φ.isLyubashenkoType_iff.mpr (isLyubashenkoType_qybeMap g)

end BipartitePredicates

/-! ### Section 3: Intrinsic Partition, Property `(P)`, and Non-Split Isomorphisms -/

section IntrinsicAndIsomorphisms

/-- Two elements $x, x' \in Y \oplus Z$ satisfy $(R_g(x, x'))_1 = x$ if and only if they belong to
the same summand of $Y \oplus Z$. -/
theorem braidMap_fst_eq_iff {Y Z : Type*} (g : Y → Equiv.Perm Z) (x x' : Y ⊕ Z) :
    (braidMap g (x, x')).1 = x ↔ (x.isLeft ↔ x'.isLeft) := by
  cases x <;> cases x' <;> simp

/-- Intrinsic property `(P)` of an element $x \in X$ with respect to a map
$R : X \times X \to X \times X$: for every $u \in X$, either $(R(x, u))_1 = x$ or
$(R(x, u))_2 = x$. -/
def HasPropertyP {X : Type*} (R : X × X → X × X) (x : X) : Prop :=
  ∀ u : X, (R (x, u)).1 = x ∨ (R (x, u)).2 = x

lemma hasPropertyP_def {X : Type*} (R : X × X → X × X) (x : X) :
    HasPropertyP R x = ∀ u : X, (R (x, u)).1 = x ∨ (R (x, u)).2 = x := rfl

@[simp, grind =]
lemma hasPropertyP_iff {X : Type*} (R : X × X → X × X) (x : X) :
    HasPropertyP R x ↔ ∀ u : X, (R (x, u)).1 = x ∨ (R (x, u)).2 = x := Iff.rfl

private theorem hasPropertyP_mp {X X' : Type*} {R : X × X → X × X} {R' : X' × X' → X' × X'}
    (φ : SolEquiv R R') {x : X} (hx : HasPropertyP R x) : HasPropertyP R' (φ x) := fun u' ↦ by
  have hmap := φ.map_pair x (SolEquiv.symm φ u')
  rw [SolEquiv.apply_symm_apply] at hmap
  rcases hx (SolEquiv.symm φ u') with h1 | h2
  · exact Or.inl ((congr_arg Prod.fst hmap).trans (congr_arg φ h1))
  · exact Or.inr ((congr_arg Prod.snd hmap).trans (congr_arg φ h2))

/-- Invariance of `YangBaxter.Bipartite.HasPropertyP` under `YangBaxter.SolEquiv`. -/
theorem hasPropertyP_congr {X X' : Type*} {R : X × X → X × X} {R' : X' × X' → X' × X'}
    (φ : SolEquiv R R') (x : X) : HasPropertyP R x ↔ HasPropertyP R' (φ x) :=
  ⟨hasPropertyP_mp φ, fun h ↦ by
    have h' := hasPropertyP_mp (SolEquiv.symm φ) h
    rwa [SolEquiv.symm_apply_apply] at h'⟩

/-- Every element of the left summand $Y$ satisfies `YangBaxter.Bipartite.HasPropertyP` for
`YangBaxter.Bipartite.braidMap g`. -/
theorem hasPropertyP_braidMap_inl {Y Z : Type*} (g : Y → Equiv.Perm Z) (y : Y) :
    HasPropertyP (braidMap g) (Sum.inl y) := fun u ↦ by
  cases u with
  | inl y' => exact Or.inl rfl
  | inr z => exact Or.inr rfl

/-- An element $\mathrm{inr}\,z$ of the right summand $Z$ satisfies
`YangBaxter.Bipartite.HasPropertyP` for `YangBaxter.Bipartite.braidMap g` if and only if
$g(y)(z) = z$ for all $y \in Y$. -/
theorem hasPropertyP_braidMap_inr_iff {Y Z : Type*} (g : Y → Equiv.Perm Z) (z : Z) :
    HasPropertyP (braidMap g) (Sum.inr z) ↔ ∀ y : Y, g y z = z := by
  constructor
  · intro h y
    rcases h (Sum.inl y) with h1 | h2
    · simp at h1
    · simp only [braidMap_inr_inl, Sum.inr.injEq] at h2
      exact ((Equiv.symm_apply_eq (g y)).mp h2).symm
  · intro h u
    cases u with
    | inl y =>
      refine Or.inr ?_
      simp only [braidMap_inr_inl, Sum.inr.injEq]
      exact (Equiv.symm_apply_eq (g y)).mpr (h y).symm
    | inr z' => exact Or.inl rfl

/-- A family $g : Y \to \mathrm{Perm}(Z)$ is split if and only if every element of $Y \oplus Z$
satisfies `YangBaxter.Bipartite.HasPropertyP` for `YangBaxter.Bipartite.braidMap g`. -/
theorem isSplit_iff_forall_hasPropertyP {Y Z : Type*} (g : Y → Equiv.Perm Z) :
    IsSplit g ↔ ∀ x : Y ⊕ Z, HasPropertyP (braidMap g) x := by
  constructor
  · intro hg x
    cases x with
    | inl y => exact hasPropertyP_braidMap_inl g y
    | inr z => rw [hasPropertyP_braidMap_inr_iff]; intro y; simp [hg y]
  · intro h y
    ext z
    exact (hasPropertyP_braidMap_inr_iff g z).mp (h (Sum.inr z)) y

private theorem solEquiv_braidMap_samePart_iff {Y Z Y' Z' : Type*}
    {g : Y → Equiv.Perm Z} {g' : Y' → Equiv.Perm Z'}
    (φ : SolEquiv (braidMap g) (braidMap g')) (x₁ x₂ : Y ⊕ Z) :
    ((φ x₁).isLeft ↔ (φ x₂).isLeft) ↔ (x₁.isLeft ↔ x₂.isLeft) := by
  rw [← braidMap_fst_eq_iff g', ← braidMap_fst_eq_iff g, congr_arg Prod.fst (φ.map_pair x₁ x₂)]
  exact ⟨fun h ↦ φ.injective h, fun h ↦ congr_arg φ h⟩

private theorem solEquiv_braidMap_sameSide {Y Z Y' Z' : Type*}
    {g : Y → Equiv.Perm Z} {g' : Y' → Equiv.Perm Z'}
    (φ : SolEquiv (braidMap g) (braidMap g'))
    {x₀ x : Y ⊕ Z} {b : Bool} (h : (φ x₀).isLeft = b) :
    (φ x).isLeft = (if x.isLeft == x₀.isLeft then b else !b) := by
  have hiff := solEquiv_braidMap_samePart_iff φ x x₀
  rw [h] at hiff
  cases hx : (φ x).isLeft <;> cases hb : b <;> cases hx1 : x.isLeft <;> cases hx0 : x₀.isLeft <;>
    simp_all

private theorem exists_inr_not_hasPropertyP_of_not_isSplit {Y Z : Type*} {g : Y → Equiv.Perm Z}
    (hg : ¬ IsSplit g) : ∃ z₀ : Z, ¬ HasPropertyP (braidMap g) (Sum.inr z₀) := by
  by_contra hall
  push Not at hall
  apply hg
  rw [isSplit_iff_forall_hasPropertyP]
  intro x
  cases x with
  | inl y => exact hasPropertyP_braidMap_inl g y
  | inr z => exact hall z

/-- Any isomorphism from a non-split bipartite braid solution preserves both summands pointwise:
it maps elements of $Y$ into $Y'$ and elements of $Z$ into $Z'$. -/
theorem solEquiv_maps_parts_of_not_isSplit {Y Z Y' Z' : Type*}
    {g : Y → Equiv.Perm Z} {g' : Y' → Equiv.Perm Z'} (hg : ¬ IsSplit g)
    (φ : SolEquiv (braidMap g) (braidMap g')) :
    (∀ y : Y, ∃ y' : Y', φ (Sum.inl y) = Sum.inl y') ∧
      (∀ z : Z, ∃ z' : Z', φ (Sum.inr z) = Sum.inr z') := by
  obtain ⟨z₀, hz₀⟩ := exists_inr_not_hasPropertyP_of_not_isSplit hg
  have hz₀_right : (φ (Sum.inr z₀)).isLeft = false := by
    cases hφ : φ (Sum.inr z₀) with
    | inl y' =>
      exfalso; apply hz₀; rw [hasPropertyP_congr φ, hφ]
      exact hasPropertyP_braidMap_inl g' y'
    | inr _ => rfl
  refine ⟨fun y ↦ ?_, fun z ↦ ?_⟩
  · have hside := solEquiv_braidMap_sameSide φ (x := Sum.inl y) hz₀_right
    cases hφ : φ (Sum.inl y) with
    | inl y' => exact ⟨y', rfl⟩
    | inr _ => simp [hφ] at hside
  · have hside := solEquiv_braidMap_sameSide φ (x := Sum.inr z) hz₀_right
    cases hφ : φ (Sum.inr z) with
    | inr z' => exact ⟨z', rfl⟩
    | inl _ => simp [hφ] at hside

/-- Construct a `YangBaxter.SolEquiv` between `YangBaxter.Bipartite.braidMap g` and
`YangBaxter.Bipartite.braidMap g'` from bijections $\alpha : Y \simeq Y'$ and $\beta : Z \simeq Z'$
intertwining the permutation families via $g'(\alpha(y)) = \beta \circ g(y) \circ \beta^{-1}$. -/
def solEquivOfSumCongr {Y Z Y' Z' : Type*} {g : Y → Equiv.Perm Z} {g' : Y' → Equiv.Perm Z'}
    (α : Y ≃ Y') (β : Z ≃ Z') (h : ∀ y : Y, g' (α y) = Equiv.permCongr β (g y)) :
    SolEquiv (braidMap g) (braidMap g') where
  toEquiv := Equiv.sumCongr α β
  map_sol x₁ x₂ := by
    cases x₁ with
    | inl y₁ =>
      cases x₂ with
      | inl _ => rfl
      | inr _ => simp [h y₁]
    | inr _ =>
      cases x₂ with
      | inl y₂ =>
        have hinv : (g' (α y₂))⁻¹ = Equiv.permCongr β (g y₂)⁻¹ := by
          rw [h y₂]; ext z'; rfl
        simp [hinv]
      | inr _ => rfl

@[simp, grind =]
lemma solEquivOfSumCongr_inl {Y Z Y' Z' : Type*} {g : Y → Equiv.Perm Z} {g' : Y' → Equiv.Perm Z'}
    (α : Y ≃ Y') (β : Z ≃ Z') (h : ∀ y : Y, g' (α y) = Equiv.permCongr β (g y)) (y : Y) :
    solEquivOfSumCongr α β h (Sum.inl y) = Sum.inl (α y) := rfl

@[simp, grind =]
lemma solEquivOfSumCongr_inr {Y Z Y' Z' : Type*} {g : Y → Equiv.Perm Z} {g' : Y' → Equiv.Perm Z'}
    (α : Y ≃ Y') (β : Z ≃ Z') (h : ∀ y : Y, g' (α y) = Equiv.permCongr β (g y)) (z : Z) :
    solEquivOfSumCongr α β h (Sum.inr z) = Sum.inr (β z) := rfl

/-- Extract the component bijections $\alpha : Y \simeq Y'$ and $\beta : Z \simeq Z'$ together with
the conjugation identity $g'(\alpha(y)) = \beta \circ g(y) \circ \beta^{-1}$ from any solution
isomorphism between two non-split bipartite braid solutions. -/
noncomputable def extractSumCongrOfNotIsSplit {Y Z Y' Z' : Type*}
    {g : Y → Equiv.Perm Z} {g' : Y' → Equiv.Perm Z'}
    (hg : ¬ IsSplit g) (hg' : ¬ IsSplit g')
    (φ : SolEquiv (braidMap g) (braidMap g')) :
    { p : (Y ≃ Y') × (Z ≃ Z') //
      (∀ y : Y, φ (Sum.inl y) = Sum.inl (p.1 y)) ∧
      (∀ z : Z, φ (Sum.inr z) = Sum.inr (p.2 z)) ∧
      (∀ y : Y, g' (p.1 y) = Equiv.permCongr p.2 (g y)) } := by
  have hfwd := solEquiv_maps_parts_of_not_isSplit hg φ
  have hbwd := solEquiv_maps_parts_of_not_isSplit hg' (SolEquiv.symm φ)
  let α : Y ≃ Y' :=
    { toFun := fun y ↦ Classical.choose (hfwd.1 y)
      invFun := fun y' ↦ Classical.choose (hbwd.1 y')
      left_inv := fun y ↦ by
        apply Sum.inl_injective
        rw [← Classical.choose_spec (hbwd.1 _), ← Classical.choose_spec (hfwd.1 y),
          SolEquiv.symm_apply_apply]
      right_inv := fun y' ↦ by
        apply Sum.inl_injective
        rw [← Classical.choose_spec (hfwd.1 _), ← Classical.choose_spec (hbwd.1 y'),
          SolEquiv.apply_symm_apply] }
  let β : Z ≃ Z' :=
    { toFun := fun z ↦ Classical.choose (hfwd.2 z)
      invFun := fun z' ↦ Classical.choose (hbwd.2 z')
      left_inv := fun z ↦ by
        apply Sum.inr_injective
        rw [← Classical.choose_spec (hbwd.2 _), ← Classical.choose_spec (hfwd.2 z),
          SolEquiv.symm_apply_apply]
      right_inv := fun z' ↦ by
        apply Sum.inr_injective
        rw [← Classical.choose_spec (hfwd.2 _), ← Classical.choose_spec (hbwd.2 z'),
          SolEquiv.apply_symm_apply] }
  have hα : ∀ y : Y, φ (Sum.inl y) = Sum.inl (α y) := fun y ↦ Classical.choose_spec (hfwd.1 y)
  have hβ : ∀ z : Z, φ (Sum.inr z) = Sum.inr (β z) := fun z ↦ Classical.choose_spec (hfwd.2 z)
  refine ⟨(α, β), hα, hβ, fun y ↦ ?_⟩
  ext z'
  have hpair := congr_arg Prod.fst (φ.map_pair (Sum.inl y) (Sum.inr (β.symm z')))
  simp only [hα, hβ, braidMap_inl_inr, Sum.inr.injEq, Equiv.apply_symm_apply] at hpair
  simpa only [Equiv.permCongr_apply] using hpair

/-- A split bipartite braid solution is never isomorphic to a non-split bipartite braid solution. -/
theorem isEmpty_solEquiv_braidMap_of_isSplit_of_not_isSplit {Y Z Y' Z' : Type*}
    {g : Y → Equiv.Perm Z} {g' : Y' → Equiv.Perm Z'}
    (hg : IsSplit g) (hg' : ¬ IsSplit g') :
    IsEmpty (SolEquiv (braidMap g) (braidMap g')) := by
  refine ⟨fun φ ↦ hg' ((isSplit_iff_forall_hasPropertyP g').mpr fun x' ↦ ?_)⟩
  have hx := (isSplit_iff_forall_hasPropertyP g).mp hg (SolEquiv.symm φ x')
  simpa only [SolEquiv.apply_symm_apply] using (hasPropertyP_congr φ (SolEquiv.symm φ x')).mp hx

/-- Classification of isomorphisms between non-split bipartite braid solutions: two non-split
bipartite braid solutions are isomorphic if and only if there exist bijections
$\alpha : Y \simeq Y'$ and $\beta : Z \simeq Z'$ such that
$g'(\alpha(y)) = \beta \circ g(y) \circ \beta^{-1}$ for all $y \in Y$. -/
theorem nonempty_solEquiv_braidMap_iff_of_not_isSplit {Y Z Y' Z' : Type*}
    {g : Y → Equiv.Perm Z} {g' : Y' → Equiv.Perm Z'}
    (hg : ¬ IsSplit g) (hg' : ¬ IsSplit g') :
    Nonempty (SolEquiv (braidMap g) (braidMap g')) ↔
      ∃ (α : Y ≃ Y') (β : Z ≃ Z'), ∀ y : Y, g' (α y) = Equiv.permCongr β (g y) :=
  ⟨fun ⟨φ⟩ ↦ let ⟨⟨α, β⟩, _, _, hconj⟩ := extractSumCongrOfNotIsSplit hg hg' φ
             ⟨α, β, hconj⟩,
   fun ⟨α, β, hconj⟩ ↦ ⟨solEquivOfSumCongr α β hconj⟩⟩

/-- Classification of isomorphisms between non-split bipartite QYBE solutions: two non-split
bipartite QYBE solutions are isomorphic if and only if there exist bijections
$\alpha : Y \simeq Y'$ and $\beta : Z \simeq Z'$ such that
$g'(\alpha(y)) = \beta \circ g(y) \circ \beta^{-1}$ for all $y \in Y$. -/
theorem nonempty_solEquiv_qybeMap_iff_of_not_isSplit {Y Z Y' Z' : Type*}
    {g : Y → Equiv.Perm Z} {g' : Y' → Equiv.Perm Z'}
    (hg : ¬ IsSplit g) (hg' : ¬ IsSplit g') :
    Nonempty (SolEquiv (qybeMap g) (qybeMap g')) ↔
      ∃ (α : Y ≃ Y') (β : Z ≃ Z'), ∀ y : Y, g' (α y) = Equiv.permCongr β (g y) := by
  rw [qybeMap_def, qybeMap_def, ← nonempty_solEquiv_braidMap_iff_of_not_isSplit hg hg']
  exact SolEquiv.toSwapComp.symm.nonempty_congr

end IntrinsicAndIsomorphisms

/-! ### Section 4: Automorphism Subgroup for Non-Split Data -/

section NonSplitAutomorphisms
variable {Y Z : Type*}

private lemma permCongr_eq_conj (β h : Equiv.Perm Z) : Equiv.permCongr β h = β * h * β⁻¹ := by
  ext z; simp [Equiv.Perm.mul_apply]

/-- The subgroup of $\mathrm{Perm}(Y) \times \mathrm{Perm}(Z)$ consisting of pairs $(\alpha, \beta)$
intertwining $g : Y \to \mathrm{Perm}(Z)$ via $\beta g(y) \beta^{-1} = g(\alpha(y))$ for all
$y \in Y$. -/
def autSubgroup (g : Y → Equiv.Perm Z) : Subgroup (Equiv.Perm Y × Equiv.Perm Z) where
  carrier := {p | ∀ y : Y, p.2 * g y * p.2⁻¹ = g (p.1 y)}
  mul_mem' {p₁ p₂} h₁ h₂ y := by
    calc (p₁.2 * p₂.2) * g y * (p₁.2 * p₂.2)⁻¹
      _ = p₁.2 * (p₂.2 * g y * p₂.2⁻¹) * p₁.2⁻¹ := by group
      _ = g (p₁.1 (p₂.1 y)) := by rw [h₂ y, h₁ (p₂.1 y)]
  one_mem' y := by simp
  inv_mem' {p} hp y := by
    have h := hp (p.1.symm y); rw [p.1.apply_symm_apply y] at h
    calc p.2⁻¹ * g y * p.2⁻¹⁻¹
      _ = p.2⁻¹ * (p.2 * g (p.1.symm y) * p.2⁻¹) * p.2 := by rw [h, inv_inv]
      _ = g (p.1.symm y) := by group

@[simp, grind =]
lemma mem_autSubgroup_iff (g : Y → Equiv.Perm Z) (p : Equiv.Perm Y × Equiv.Perm Z) :
    p ∈ autSubgroup g ↔ ∀ y : Y, p.2 * g y * p.2⁻¹ = g (p.1 y) := Iff.rfl

/-- The canonical group homomorphism `autSubgroup g →* SolAut (braidMap g)` sending
$(\alpha, \beta)$ to the disjoint union automorphism $\alpha \oplus \beta$ on $Y \oplus Z$. -/
def autSubgroupHom (g : Y → Equiv.Perm Z) : autSubgroup g →* SolAut (braidMap g) where
  toFun p := solEquivOfSumCongr p.1.1 p.1.2 fun y ↦ by
    rw [← p.2 y]; exact (permCongr_eq_conj p.1.2 (g y)).symm
  map_one' := SolEquiv.ext fun x ↦ by cases x <;> rfl
  map_mul' _ _ := SolEquiv.ext fun x ↦ by cases x <;> rfl

@[simp, grind =]
lemma autSubgroupHom_apply_inl (g : Y → Equiv.Perm Z) (p : autSubgroup g) (y : Y) :
    autSubgroupHom g p (Sum.inl y) = Sum.inl (p.1.1 y) := rfl

@[simp, grind =]
lemma autSubgroupHom_apply_inr (g : Y → Equiv.Perm Z) (p : autSubgroup g) (z : Z) :
    autSubgroupHom g p (Sum.inr z) = Sum.inr (p.1.2 z) := rfl

/-- The homomorphism `YangBaxter.Bipartite.autSubgroupHom g` is injective for every family $g$. -/
theorem autSubgroupHom_injective (g : Y → Equiv.Perm Z) :
    Function.Injective (autSubgroupHom g) := fun _ _ h ↦
  Subtype.ext <| Prod.ext
    (Equiv.ext fun y ↦ Sum.inl_injective (DFunLike.congr_fun h (Sum.inl y)))
    (Equiv.ext fun z ↦ Sum.inr_injective (DFunLike.congr_fun h (Sum.inr z)))

/-- For any non-split family $g : Y \to \mathrm{Perm}(Z)$, `YangBaxter.Bipartite.autSubgroupHom g`
is a group isomorphism `autSubgroup g ≃* SolAut (braidMap g)`. -/
noncomputable def autSubgroupMulEquiv {g : Y → Equiv.Perm Z} (hg : ¬ IsSplit g) :
    autSubgroup g ≃* SolAut (braidMap g) :=
  MulEquiv.ofBijective (autSubgroupHom g)
    ⟨autSubgroupHom_injective g, fun φ ↦ by
      let ex := extractSumCongrOfNotIsSplit hg hg φ
      refine ⟨⟨ex.1, fun y ↦ (permCongr_eq_conj ex.1.2 (g y)).symm.trans (ex.2.2.2 y).symm⟩, ?_⟩
      ext x; cases x with | inl y => exact (ex.2.1 y).symm | inr z => exact (ex.2.2.1 z).symm⟩

@[simp, grind =]
lemma autSubgroupMulEquiv_apply {g : Y → Equiv.Perm Z} (hg : ¬ IsSplit g) (p : autSubgroup g) :
    autSubgroupMulEquiv hg p = autSubgroupHom g p := rfl

@[simp]
lemma autSubgroupMulEquiv_symm_autSubgroupHom {g : Y → Equiv.Perm Z} (hg : ¬ IsSplit g)
    (p : autSubgroup g) :
    (autSubgroupMulEquiv hg).symm (autSubgroupHom g p) = p :=
  (autSubgroupMulEquiv hg).symm_apply_apply p

/-- Action of the left component of `(autSubgroupMulEquiv hg).symm φ` on `Sum.inl y`. -/
theorem autSubgroupMulEquiv_symm_inl {g : Y → Equiv.Perm Z} (hg : ¬ IsSplit g)
    (φ : SolAut (braidMap g)) (y : Y) :
    Sum.inl (((autSubgroupMulEquiv hg).symm φ).1.1 y) = φ (Sum.inl y) := by
  simpa only [autSubgroupMulEquiv_apply, autSubgroupHom_apply_inl] using
    DFunLike.congr_fun ((autSubgroupMulEquiv hg).apply_symm_apply φ) (Sum.inl y)

/-- Action of the right component of `(autSubgroupMulEquiv hg).symm φ` on `Sum.inr z`. -/
theorem autSubgroupMulEquiv_symm_inr {g : Y → Equiv.Perm Z} (hg : ¬ IsSplit g)
    (φ : SolAut (braidMap g)) (z : Z) :
    Sum.inr (((autSubgroupMulEquiv hg).symm φ).1.2 z) = φ (Sum.inr z) := by
  simpa only [autSubgroupMulEquiv_apply, autSubgroupHom_apply_inr] using
    DFunLike.congr_fun ((autSubgroupMulEquiv hg).apply_symm_apply φ) (Sum.inr z)

end NonSplitAutomorphisms

/-! ### Section 5: Set Normalizer and Automorphism Groups for Injective Families -/

section SetNormalizerAndInjective
variable {Y Z : Type*}

/-- The normalizer in $\mathrm{Perm}(Z)$ of a subset $S \subseteq \mathrm{Perm}(Z)$, defined via
`Subgroup.normalizer S` as the subgroup of permutations $\beta \in \mathrm{Perm}(Z)$ satisfying
$\beta S \beta^{-1} = S$. -/
def setNormalizer (S : Set (Equiv.Perm Z)) : Subgroup (Equiv.Perm Z) :=
  Subgroup.normalizer S

lemma setNormalizer_def (S : Set (Equiv.Perm Z)) : setNormalizer S = Subgroup.normalizer S := rfl

/-- Membership in `YangBaxter.Bipartite.setNormalizer S` in terms of elementwise conjugation
equivalence. -/
@[simp, grind =]
lemma mem_setNormalizer_iff (S : Set (Equiv.Perm Z)) (β : Equiv.Perm Z) :
    β ∈ setNormalizer S ↔ ∀ h : Equiv.Perm Z, β * h * β⁻¹ ∈ S ↔ h ∈ S :=
  ⟨fun hβ h ↦ (Subgroup.mem_set_normalizer_iff.mp hβ h).symm,
   fun hβ ↦ Subgroup.mem_set_normalizer_iff.mpr fun h ↦ (hβ h).symm⟩

/-- Image-equality characterization of `YangBaxter.Bipartite.setNormalizer S`: a permutation
$\beta \in \mathrm{Perm}(Z)$ belongs to `setNormalizer S` if and only if
$(\tau \mapsto \beta \tau \beta^{-1})'' S = S$. -/
theorem mem_setNormalizer_iff_image_eq (S : Set (Equiv.Perm Z)) (β : Equiv.Perm Z) :
    β ∈ setNormalizer S ↔ (fun h ↦ β * h * β⁻¹) '' S = S := by
  rw [mem_setNormalizer_iff]
  constructor
  · intro hβ
    ext k
    constructor
    · rintro ⟨h, hh, rfl⟩; exact (hβ h).mpr hh
    · intro hk
      refine ⟨β⁻¹ * k * β, ?_, by group⟩
      have heq : β * (β⁻¹ * k * β) * β⁻¹ = k := by group
      exact (hβ _).mp (heq.symm ▸ hk)
  · intro him h
    constructor
    · intro hmem
      rw [← him] at hmem
      rcases hmem with ⟨h', hh', heq⟩
      exact (mul_left_cancel (mul_right_cancel heq)) ▸ hh'
    · intro hh
      rw [← him]
      exact ⟨h, hh, rfl⟩

/-- For an injective family $g : Y \to \mathrm{Perm}(Z)$ and $\beta \in N(\mathrm{range}\,g)$,
every $y \in Y$ admits a unique $y' \in Y$ such that $g(y') = \beta g(y) \beta^{-1}$. -/
theorem existsUnique_conj_of_mem_setNormalizer {g : Y → Equiv.Perm Z}
    (hinj : Function.Injective g) (β : setNormalizer (Set.range g)) (y : Y) :
    ∃! y' : Y, g y' = β.1 * g y * β.1⁻¹ := by
  obtain ⟨y', hy'⟩ := (mem_setNormalizer_iff (Set.range g) β.1).mp β.2 (g y) |>.mpr ⟨y, rfl⟩
  exact ⟨y', hy', fun y'' hy'' ↦ hinj (hy''.trans hy'.symm)⟩

/-- For an injective family $g : Y \to \mathrm{Perm}(Z)$ and $\beta \in N(\mathrm{range}\,g)$,
`uniqueConjPerm hinj β` is the unique permutation $\alpha_\beta \in \mathrm{Perm}(Y)$ satisfying
$g(\alpha_\beta(y)) = \beta g(y) \beta^{-1}$ for all $y \in Y$. -/
noncomputable def uniqueConjPerm {g : Y → Equiv.Perm Z} (hinj : Function.Injective g)
    (β : setNormalizer (Set.range g)) : Equiv.Perm Y where
  toFun y := Classical.choose (existsUnique_conj_of_mem_setNormalizer hinj β y).exists
  invFun y := Classical.choose (existsUnique_conj_of_mem_setNormalizer hinj β⁻¹ y).exists
  left_inv y := hinj <| by
    have h1 := Classical.choose_spec (existsUnique_conj_of_mem_setNormalizer hinj β y).exists
    have h2 := Classical.choose_spec
      (existsUnique_conj_of_mem_setNormalizer hinj β⁻¹
        (Classical.choose (existsUnique_conj_of_mem_setNormalizer hinj β y).exists)).exists
    rw [h2, h1]
    change β.1⁻¹ * (β.1 * g y * β.1⁻¹) * β.1⁻¹⁻¹ = g y
    group
  right_inv y := hinj <| by
    have h1 := Classical.choose_spec (existsUnique_conj_of_mem_setNormalizer hinj β⁻¹ y).exists
    have h2 := Classical.choose_spec
      (existsUnique_conj_of_mem_setNormalizer hinj β
        (Classical.choose (existsUnique_conj_of_mem_setNormalizer hinj β⁻¹ y).exists)).exists
    rw [h2, h1]
    change β.1 * (β.1⁻¹ * g y * β.1⁻¹⁻¹) * β.1⁻¹ = g y
    group

/-- Defining conjugation property of `YangBaxter.Bipartite.uniqueConjPerm`:
$g(\alpha_\beta(y)) = \beta g(y) \beta^{-1}$ for all $y \in Y$. -/
theorem uniqueConjPerm_spec {g : Y → Equiv.Perm Z} (hinj : Function.Injective g)
    (β : setNormalizer (Set.range g)) (y : Y) :
    g (uniqueConjPerm hinj β y) = β.1 * g y * β.1⁻¹ :=
  Classical.choose_spec (existsUnique_conj_of_mem_setNormalizer hinj β y).exists

/-- Uniqueness characterization of `YangBaxter.Bipartite.uniqueConjPerm`: for $y, y' \in Y$,
$\alpha_\beta(y) = y'$ if and only if $g(y') = \beta g(y) \beta^{-1}$. -/
theorem uniqueConjPerm_apply_eq_iff {g : Y → Equiv.Perm Z} (hinj : Function.Injective g)
    (β : setNormalizer (Set.range g)) (y y' : Y) :
    uniqueConjPerm hinj β y = y' ↔ g y' = β.1 * g y * β.1⁻¹ :=
  ⟨fun h ↦ h ▸ uniqueConjPerm_spec hinj β y,
   fun h ↦ hinj ((uniqueConjPerm_spec hinj β y).trans h.symm)⟩

/-- `YangBaxter.Bipartite.uniqueConjPerm` maps `1` to `1`. -/
@[simp, grind =]
theorem uniqueConjPerm_one {g : Y → Equiv.Perm Z} (hinj : Function.Injective g) :
    uniqueConjPerm hinj 1 = 1 :=
  Equiv.ext fun y ↦ (uniqueConjPerm_apply_eq_iff hinj 1 y y).mpr (by simp)

/-- `YangBaxter.Bipartite.uniqueConjPerm` is multiplicative in $\beta \in N(\mathrm{range}\,g)$. -/
theorem uniqueConjPerm_mul {g : Y → Equiv.Perm Z} (hinj : Function.Injective g)
    (β₁ β₂ : setNormalizer (Set.range g)) :
    uniqueConjPerm hinj (β₁ * β₂) = uniqueConjPerm hinj β₁ * uniqueConjPerm hinj β₂ :=
  Equiv.ext fun y ↦ (uniqueConjPerm_apply_eq_iff hinj (β₁ * β₂) y _).mpr <| by
    simp only [Equiv.Perm.mul_apply, uniqueConjPerm_spec]
    change β₁.1 * (β₂.1 * g y * β₂.1⁻¹) * β₁.1⁻¹ = (β₁.1 * β₂.1) * g y * (β₁.1 * β₂.1)⁻¹
    group

/-- Group isomorphism between `autSubgroup g` and `setNormalizer (Set.range g)` when
$g : Y \to \mathrm{Perm}(Z)$ is injective, projecting $(\alpha, \beta) \mapsto \beta$ and
reconstructing $(\alpha_\beta, \beta)$ from $\beta \in N(\mathrm{range}\,g)$. -/
noncomputable def autSubgroupEquivSetNormalizer {g : Y → Equiv.Perm Z}
    (hinj : Function.Injective g) :
    autSubgroup g ≃* setNormalizer (Set.range g) where
  toFun p := ⟨p.1.2, (mem_setNormalizer_iff (Set.range g) p.1.2).mpr fun h ↦ by
    constructor
    · rintro ⟨y', hy'⟩
      refine ⟨p.1.1.symm y', ?_⟩
      have hp := p.2 (p.1.1.symm y')
      rw [p.1.1.apply_symm_apply, hy'] at hp
      exact mul_left_cancel (mul_right_cancel hp)
    · rintro ⟨y, rfl⟩
      exact ⟨p.1.1 y, (p.2 y).symm⟩⟩
  invFun β := ⟨(uniqueConjPerm hinj β, β.1), fun y ↦ (uniqueConjPerm_spec hinj β y).symm⟩
  left_inv p := Subtype.ext <| Prod.ext
    (Equiv.ext fun y ↦ (uniqueConjPerm_apply_eq_iff hinj _ y (p.1.1 y)).mpr (p.2 y).symm) rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

@[simp, grind =]
lemma autSubgroupEquivSetNormalizer_apply_coe {g : Y → Equiv.Perm Z} (hinj : Function.Injective g)
    (p : autSubgroup g) :
    (autSubgroupEquivSetNormalizer hinj p : Equiv.Perm Z) = p.1.2 := rfl

@[simp, grind =]
lemma autSubgroupEquivSetNormalizer_symm_apply_fst {g : Y → Equiv.Perm Z}
    (hinj : Function.Injective g) (β : setNormalizer (Set.range g)) :
    (autSubgroupEquivSetNormalizer hinj).symm β |>.1.1 = uniqueConjPerm hinj β := rfl

@[simp, grind =]
lemma autSubgroupEquivSetNormalizer_symm_apply_snd {g : Y → Equiv.Perm Z}
    (hinj : Function.Injective g) (β : setNormalizer (Set.range g)) :
    (autSubgroupEquivSetNormalizer hinj).symm β |>.1.2 = β.1 := rfl

/-- When $g : Y \to \mathrm{Perm}(Z)$ is non-split and injective, the automorphism group of
`YangBaxter.Bipartite.braidMap g` is canonically isomorphic to
`YangBaxter.Bipartite.setNormalizer (Set.range g)` via restriction to $Z$, with inverse sending
$\beta \in N(\mathrm{range}\,g)$ to $\alpha_\beta \oplus \beta$. -/
noncomputable def autEquivSetNormalizer {g : Y → Equiv.Perm Z} (hg : ¬ IsSplit g)
    (hinj : Function.Injective g) :
    SolAut (braidMap g) ≃* setNormalizer (Set.range g) :=
  (autSubgroupMulEquiv hg).symm.trans (autSubgroupEquivSetNormalizer hinj)

/-- Forward action of `YangBaxter.Bipartite.autEquivSetNormalizer`: for every automorphism
$\varphi \in \mathrm{Aut}(Y \oplus Z, R_g)$ and $z \in Z$, the permutation
`autEquivSetNormalizer hg hinj φ` satisfies $\mathrm{inr}(\beta(z)) = \varphi(\mathrm{inr}\,z)$. -/
theorem autEquivSetNormalizer_apply_inr {g : Y → Equiv.Perm Z} (hg : ¬ IsSplit g)
    (hinj : Function.Injective g) (φ : SolAut (braidMap g)) (z : Z) :
    Sum.inr ((autEquivSetNormalizer hg hinj φ : Equiv.Perm Z) z) = φ (Sum.inr z) :=
  autSubgroupMulEquiv_symm_inr hg φ z

@[simp, grind =]
lemma autEquivSetNormalizer_symm_inl {g : Y → Equiv.Perm Z} (hg : ¬ IsSplit g)
    (hinj : Function.Injective g) (β : setNormalizer (Set.range g)) (y : Y) :
    (autEquivSetNormalizer hg hinj).symm β (Sum.inl y) = Sum.inl (uniqueConjPerm hinj β y) := rfl

@[simp, grind =]
lemma autEquivSetNormalizer_symm_inr {g : Y → Equiv.Perm Z} (hg : ¬ IsSplit g)
    (hinj : Function.Injective g) (β : setNormalizer (Set.range g)) (z : Z) :
    (autEquivSetNormalizer hg hinj).symm β (Sum.inr z) = Sum.inr (β.1 z) := rfl

/-- Canonical group isomorphism $\mathrm{Aut}(Y \oplus Z, r_g) \simeq
\mathrm{Aut}(Y \oplus Z, R_g)$ between the automorphism groups of the bipartite QYBE and braid
solutions. -/
def qybeAutEquivBraidAut (g : Y → Equiv.Perm Z) :
    SolAut (qybeMap g) ≃* SolAut (braidMap g) :=
  (solAutSwapCompMulEquiv (braidMap g)).symm

@[simp, grind =]
lemma qybeAutEquivBraidAut_apply (g : Y → Equiv.Perm Z) (φ : SolAut (qybeMap g)) (x : Y ⊕ Z) :
    qybeAutEquivBraidAut g φ x = φ x := rfl

@[simp, grind =]
lemma qybeAutEquivBraidAut_symm_apply (g : Y → Equiv.Perm Z) (φ : SolAut (braidMap g))
    (x : Y ⊕ Z) :
    (qybeAutEquivBraidAut g).symm φ x = φ x := rfl

/-- When $g : Y \to \mathrm{Perm}(Z)$ is non-split and injective, the automorphism group of the
bipartite QYBE solution `YangBaxter.Bipartite.qybeMap g` is canonically isomorphic to
`YangBaxter.Bipartite.setNormalizer (Set.range g)`, with inverse sending
$\beta \in N(\mathrm{range}\,g)$ to the disjoint union bijection $\alpha_\beta \oplus \beta$
acting as `uniqueConjPerm hinj β` on $Y$ and as $\beta$ on $Z$. -/
noncomputable def qybeAutEquivSetNormalizer {g : Y → Equiv.Perm Z} (hg : ¬ IsSplit g)
    (hinj : Function.Injective g) :
    SolAut (qybeMap g) ≃* setNormalizer (Set.range g) :=
  (qybeAutEquivBraidAut g).trans (autEquivSetNormalizer hg hinj)

/-- Forward action of `YangBaxter.Bipartite.qybeAutEquivSetNormalizer`: for every automorphism
$\varphi \in \mathrm{Aut}(Y \oplus Z, r_g)$ and $z \in Z$,
$\mathrm{inr}(\beta(z)) = \varphi(\mathrm{inr}\,z)$. -/
theorem qybeAutEquivSetNormalizer_apply_inr {g : Y → Equiv.Perm Z} (hg : ¬ IsSplit g)
    (hinj : Function.Injective g) (φ : SolAut (qybeMap g)) (z : Z) :
    Sum.inr ((qybeAutEquivSetNormalizer hg hinj φ : Equiv.Perm Z) z) = φ (Sum.inr z) :=
  autEquivSetNormalizer_apply_inr hg hinj (qybeAutEquivBraidAut g φ) z

@[simp, grind =]
lemma qybeAutEquivSetNormalizer_symm_inl {g : Y → Equiv.Perm Z} (hg : ¬ IsSplit g)
    (hinj : Function.Injective g) (β : setNormalizer (Set.range g)) (y : Y) :
    (qybeAutEquivSetNormalizer hg hinj).symm β (Sum.inl y) =
      Sum.inl (uniqueConjPerm hinj β y) := rfl

@[simp, grind =]
lemma qybeAutEquivSetNormalizer_symm_inr {g : Y → Equiv.Perm Z} (hg : ¬ IsSplit g)
    (hinj : Function.Injective g) (β : setNormalizer (Set.range g)) (z : Z) :
    (qybeAutEquivSetNormalizer hg hinj).symm β (Sum.inr z) = Sum.inr (β.1 z) := rfl

end SetNormalizerAndInjective

/-! ### Section 6: Nontrivial Positive and Negative Separation Witnesses -/

section Witnesses

/-- Positive non-vacuity witness on nontrivial carriers: the constant-identity family on `Bool` and
`Bool` satisfies `YangBaxter.Bipartite.IsSplit`. -/
theorem exists_nontrivial_isSplit :
    ∃ (Y Z : Type) (g : Y → Equiv.Perm Z),
      Nontrivial Y ∧ Nontrivial Z ∧ IsSplit g :=
  ⟨Bool, Bool, fun _ ↦ 1, inferInstance, inferInstance, fun _ ↦ rfl⟩

/-- Negative separation witness on nontrivial carriers: the family sending `true` to `Equiv.swap
false true` and `false` to `1` on `Bool` is non-split and injective. -/
theorem exists_nontrivial_not_isSplit :
    ∃ (Y Z : Type) (g : Y → Equiv.Perm Z),
      Nontrivial Y ∧ Nontrivial Z ∧ Function.Injective g ∧ ¬ IsSplit g := by
  let g : Bool → Equiv.Perm Bool := fun b ↦ if b then Equiv.swap false true else 1
  refine ⟨Bool, Bool, g, inferInstance, inferInstance, ?_, fun h ↦ ?_⟩
  · intro b₁ b₂ hb
    cases b₁ <;> cases b₂
    · rfl
    · have h0 : g false false = g true false := congr_arg (fun σ : Equiv.Perm Bool ↦ σ false) hb
      revert h0; decide
    · have h0 : g true false = g false false := congr_arg (fun σ : Equiv.Perm Bool ↦ σ false) hb
      revert h0; decide
    · rfl
  · have h0 : g true false = (1 : Equiv.Perm Bool) false :=
      congr_arg (fun σ : Equiv.Perm Bool ↦ σ false) (h true)
    revert h0; decide

/-- Positive witness for `YangBaxter.Bipartite.IsBipartiteBraid` on a nontrivial carrier. -/
theorem exists_nontrivial_isBipartiteBraid :
    ∃ (X : Type) (R : X × X → X × X), Nontrivial X ∧ IsBipartiteBraid R :=
  ⟨Bool ⊕ Bool, braidMap (fun _ ↦ 1), inferInstance, isBipartiteBraid_braidMap _⟩

/-- Negative witness for `YangBaxter.Bipartite.IsBipartiteBraid` on a nontrivial carrier: the
coordinate twist `Prod.swap` on `Fin 3` is an involutive braid solution that is not bipartite
(every bipartite braid map on $Y \oplus Z$ fixes pairs in the same summand, whereas `Prod.swap` on
`Fin 3` fixes only diagonal pairs, incompatible with the pigeonhole principle on $3$ elements). -/
theorem exists_nontrivial_not_isBipartiteBraid :
    ∃ (X : Type) (R : X × X → X × X),
      Nontrivial X ∧ IsInvolutiveYBESolution R ∧ ¬ IsBipartiteBraid R := by
  refine ⟨Fin 3, Prod.swap, inferInstance, isInvolutiveYBESolution_swap, ?_⟩
  rintro ⟨Y, Z, g, ⟨φ⟩⟩
  have hfix : ∀ a b : Fin 3, ((φ a).isLeft ↔ (φ b).isLeft) → a = b := fun a b hab ↦ by
    have heq : (braidMap g (φ a, φ b)).1 = φ a := (braidMap_fst_eq_iff g (φ a) (φ b)).mpr hab
    have hmap := congr_arg Prod.fst (φ.map_pair a b)
    simp only [Prod.swap_prod_mk] at hmap
    exact (φ.injective (hmap.symm.trans heq)).symm
  by_cases h0 : (φ 0).isLeft <;> by_cases h1 : (φ 1).isLeft <;> by_cases h2 : (φ 2).isLeft
  · exact absurd (hfix 0 1 (iff_of_true h0 h1)) (by decide)
  · exact absurd (hfix 0 1 (iff_of_true h0 h1)) (by decide)
  · exact absurd (hfix 0 2 (iff_of_true h0 h2)) (by decide)
  · exact absurd (hfix 1 2 (iff_of_false h1 h2)) (by decide)
  · exact absurd (hfix 1 2 (iff_of_true h1 h2)) (by decide)
  · exact absurd (hfix 0 2 (iff_of_false h0 h2)) (by decide)
  · exact absurd (hfix 0 1 (iff_of_false h0 h1)) (by decide)
  · exact absurd (hfix 0 1 (iff_of_false h0 h1)) (by decide)

/-- Positive witness for `YangBaxter.Bipartite.IsBipartiteQYBE` on a nontrivial carrier. -/
theorem exists_nontrivial_isBipartiteQYBE :
    ∃ (X : Type) (r : X × X → X × X), Nontrivial X ∧ IsBipartiteQYBE r :=
  ⟨Bool ⊕ Bool, qybeMap (fun _ ↦ 1), inferInstance, isBipartiteQYBE_qybeMap _⟩

/-- Negative witness for `YangBaxter.Bipartite.IsBipartiteQYBE` on a nontrivial carrier: the
identity map on `Fin 3 × Fin 3` is a unitary QYBE solution that is not bipartite. -/
theorem exists_nontrivial_not_isBipartiteQYBE :
    ∃ (X : Type) (r : X × X → X × X),
      Nontrivial X ∧ IsQYBESolution r ∧ IsUnitary r ∧ ¬ IsBipartiteQYBE r := by
  obtain ⟨X, R, hnt, hinv, hnb⟩ := exists_nontrivial_not_isBipartiteBraid
  refine ⟨X, Prod.swap ∘ R, hnt,
    (isYBESolution_iff_isQYBESolution_swap_comp R).mp hinv.1,
    (isUnitary_swap_comp_iff_involutive R).mpr hinv.2, ?_⟩
  rwa [← isBipartiteBraid_iff_swap_comp]

end Witnesses

end YangBaxter.Bipartite
