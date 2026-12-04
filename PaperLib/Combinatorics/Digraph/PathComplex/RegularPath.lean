module

public import PaperLib.Combinatorics.Digraph.PathComplex.PathAlgebra
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases

/-!
# Regular Paths, Orthogonal Decomposition, and Regular Quotient Spaces

Regular path subspaces, orthogonal decomposition, quotient spaces, canonical orthogonal sections,
and finite-set dimension formulas of Grigor'yan--Lin--Muranov--Yau path complexes over an
arbitrary vertex type `V`:

1. **Regular paths and subspaces**: `IsRegularPath`, `Complex.regular` (via `Complex.ofDigraph`
   on `{ Adj := (· ≠ ·) }`), `RegularElementaryPath`, `irregularSubmodule`, and `regularSubmodule`.
2. **Orthogonal decomposition and two-sided ideal structure**: complementary direct-sum identities
   `irregularSubmodule V n ⊓ regularSubmodule V n = ⊥` and
   `irregularSubmodule V n ⊔ regularSubmodule V n = ⊤`, exact orthogonal-complement
   characterizations under `pathInner`, and two-sided ideal invariance under `pathJoin`.
3. **Regular quotient spaces and canonical lifts**: `RegularPathSpace`, `regElemPath`,
   `regularProj`, `regularPathSpaceEquiv`, `regularLift`, `regularPathInner`, `regPathJoin`,
   $\mathbb{Z}$-graded `RegularPathSpaceAt` projections/lifts, and `finrank_regularPathSpace`.

## Main declarations

- `PathComplex.IsRegularPath`, `PathComplex.Complex.regular`, `PathComplex.RegularElementaryPath`,
  `PathComplex.irregularSubmodule`, `PathComplex.regularSubmodule`
- `PathComplex.irregularSubmodule_inf_regularSubmodule`,
  `PathComplex.irregularSubmodule_sup_regularSubmodule`,
  `PathComplex.pathInner_eq_zero_of_mem_irregular_of_mem_regular`,
  `PathComplex.mem_regularSubmodule_iff_forall_pathInner_irregular`,
  `PathComplex.mem_irregularSubmodule_iff_forall_pathInner_regular`
- `PathComplex.pathJoin_mem_irregularSubmodule_left`,
  `PathComplex.pathJoin_mem_irregularSubmodule_right`
- `PathComplex.RegularPathSpace`, `PathComplex.regElemPath`, `PathComplex.GradedRegularPathSpace`,
  `PathComplex.RegularPathSpaceAt`, `PathComplex.regularProj`, `PathComplex.regPathJoin`,
  `PathComplex.regularPathSpaceEquiv`, `PathComplex.regularPathSpace_linearMap_ext`,
  `PathComplex.regularLift`, `PathComplex.regularLift_regularProj_of_mem_regularSubmodule`,
  `PathComplex.sub_regularLift_regularProj_mem_irregularSubmodule`,
  `PathComplex.regularPathInner`, `PathComplex.regularPathInner_self_nonneg`,
  `PathComplex.finrank_regularPathSpace`
- `PathComplex.regularPathSpaceAtCast`, `PathComplex.regularPathSpaceAtOfNat`,
  `PathComplex.regularPathSpaceAtNegOne`, `PathComplex.regularPathSpaceAtSuccSubOne`,
  `PathComplex.regularProjAt`, `PathComplex.regularLiftAt`
-/

@[expose] public section

namespace PathComplex

/-! ### Regular paths, irregular/regular subspaces, and orthogonal decomposition -/

/-- An elementary $n$-path $p : \mathrm{Fin}(n + 1) \to V$ is *regular* if consecutive vertices
are distinct: $p_i \neq p_{i + 1}$ for all $i \in \mathrm{Fin}\, n$. -/
def IsRegularPath {V : Type*} {n : ℕ} (p : Fin (n + 1) → V) : Prop :=
  ∀ i : Fin n, p i.castSucc ≠ p i.succ

@[simp, grind =]
theorem isRegularPath_iff {V : Type*} {n : ℕ} (p : Fin (n + 1) → V) :
    IsRegularPath p ↔ ∀ i : Fin n, p i.castSucc ≠ p i.succ := Iff.rfl

/-- Every elementary $0$-path is vacuously regular. -/
theorem isRegularPath_zero {V : Type*} (p : Fin 1 → V) : IsRegularPath p := fun i ↦ Fin.elim0 i

/-- Decidability of `PathComplex.IsRegularPath` when $V$ has decidable equality. -/
instance instDecidablePredIsRegularPath {V : Type*} [DecidableEq V] {n : ℕ} :
    DecidablePred (IsRegularPath (V := V) (n := n)) := fun _ ↦ Fintype.decidableForallFintype

/-- The regular path complex on $V$ consisting of all regular elementary $n$-paths, realized as
`Complex.ofDigraph` on the loopless complete digraph `{ Adj := fun u v ↦ u ≠ v }`. -/
def Complex.regular (V : Type*) : Complex V := Complex.ofDigraph { Adj := fun u v ↦ u ≠ v }

@[simp, grind =]
theorem Complex.mem_regular {V : Type*} {n : ℕ} (p : ElementaryPath V n) :
    p ∈ (Complex.regular V).carrier n ↔ IsRegularPath p := Iff.rfl

/-- Subtype of regular elementary $n$-paths on $V$. -/
abbrev RegularElementaryPath (V : Type*) (n : ℕ) := {p : Fin (n + 1) → V // IsRegularPath p}

/-- The irregular subspace $I_n(V) \subseteq \Lambda_n(V)$ supported on irregular $n$-paths. -/
def irregularSubmodule (V : Type*) (n : ℕ) : Submodule ℝ (PathSpace V n) where
  carrier := {ξ : PathSpace V n | ∀ p, IsRegularPath p → ξ p = 0}
  zero_mem' _ _ := rfl
  add_mem' {ξ η} hξ hη p hp := by simp [hξ p hp, hη p hp]
  smul_mem' _ {ξ} hξ p hp := by simp [hξ p hp]

@[simp, grind =]
theorem mem_irregularSubmodule_iff {V : Type*} {n : ℕ} (ξ : PathSpace V n) :
    ξ ∈ irregularSubmodule V n ↔ ∀ p, IsRegularPath p → ξ p = 0 := Iff.rfl

/-- In degree $0$, every elementary path is regular, so `irregularSubmodule V 0 = ⊥`. -/
@[simp, grind =]
theorem irregularSubmodule_zero_eq_bot (V : Type*) : irregularSubmodule V 0 = ⊥ := by
  rw [eq_bot_iff]; intro ξ hξ; ext p; exact hξ p (isRegularPath_zero p)

/-- The regular subspace $R_n(V) \subseteq \Lambda_n(V)$ supported on regular $n$-paths. -/
def regularSubmodule (V : Type*) (n : ℕ) : Submodule ℝ (PathSpace V n) where
  carrier := {ξ : PathSpace V n | ∀ p, ¬ IsRegularPath p → ξ p = 0}
  zero_mem' _ _ := rfl
  add_mem' {ξ η} hξ hη p hp := by simp [hξ p hp, hη p hp]
  smul_mem' _ {ξ} hξ p hp := by simp [hξ p hp]

@[simp, grind =]
theorem mem_regularSubmodule_iff {V : Type*} {n : ℕ} (ξ : PathSpace V n) :
    ξ ∈ regularSubmodule V n ↔ ∀ p, ¬ IsRegularPath p → ξ p = 0 := Iff.rfl

/-- An irregular elementary $n$-path spans an element of `irregularSubmodule V n`. -/
theorem elemPath_mem_irregularSubmodule_of_not {V : Type*} {n : ℕ}
    {p : Fin (n + 1) → V} (hp : ¬ IsRegularPath p) : elemPath p ∈ irregularSubmodule V n :=
  fun _ hq ↦ elemPath_apply_of_ne fun h ↦ hp (h ▸ hq)

/-- A regular elementary $n$-path spans an element of `regularSubmodule V n`. -/
theorem elemPath_mem_regularSubmodule_of {V : Type*} {n : ℕ}
    {p : Fin (n + 1) → V} (hp : IsRegularPath p) : elemPath p ∈ regularSubmodule V n :=
  fun _ hq ↦ elemPath_apply_of_ne fun h ↦ hq (h ▸ hp)

/-- Direct-sum disjointness $I_n(V) \cap R_n(V) = \{0\}$. -/
theorem irregularSubmodule_inf_regularSubmodule (V : Type*) (n : ℕ) :
    irregularSubmodule V n ⊓ regularSubmodule V n = ⊥ := by
  rw [eq_bot_iff]; intro ξ ⟨h₁, h₂⟩; ext p
  by_cases hp : IsRegularPath p
  · exact h₁ p hp
  · exact h₂ p hp

/-- Direct-sum spanning $I_n(V) + R_n(V) = \Lambda_n(V)$. -/
theorem irregularSubmodule_sup_regularSubmodule (V : Type*) (n : ℕ) :
    irregularSubmodule V n ⊔ regularSubmodule V n = ⊤ := by
  classical
  rw [eq_top_iff]; intro ξ _
  have hsum : ξ.filter (fun p ↦ ¬ IsRegularPath p) + ξ.filter IsRegularPath = ξ := by
    ext p
    rw [Finsupp.coe_add, Pi.add_apply, Finsupp.filter_apply, Finsupp.filter_apply]
    by_cases hp : IsRegularPath p
    · rw [ite_eq_right (not_not.mpr hp), ite_eq_left hp, zero_add]
    · rw [ite_eq_left hp, ite_eq_right hp, add_zero]
  rw [← hsum]
  exact Submodule.add_mem_sup
    (fun p hp ↦ by rw [Finsupp.filter_apply, ite_eq_right (not_not.mpr hp)])
    (fun p hp ↦ by rw [Finsupp.filter_apply, ite_eq_right hp])

/-- Orthogonality $I_n(V) \perp R_n(V)$ with respect to `pathInner`. -/
theorem pathInner_eq_zero_of_mem_irregular_of_mem_regular {V : Type*} {n : ℕ}
    {ξ η : PathSpace V n} (hξ : ξ ∈ irregularSubmodule V n) (hη : η ∈ regularSubmodule V n) :
    pathInner V n ξ η = 0 := by
  rw [pathInner_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  by_cases hp : IsRegularPath p
  · rw [hξ p hp, zero_mul]
  · rw [hη p hp, mul_zero]

/-- Exact orthogonal-complement characterization $R_n(V) = I_n(V)^\perp$. -/
theorem mem_regularSubmodule_iff_forall_pathInner_irregular {V : Type*} {n : ℕ}
    (η : PathSpace V n) :
    η ∈ regularSubmodule V n ↔ ∀ ξ ∈ irregularSubmodule V n, pathInner V n ξ η = 0 := by
  refine ⟨fun hη ξ hξ ↦ pathInner_eq_zero_of_mem_irregular_of_mem_regular hξ hη, fun h p hp ↦ ?_⟩
  have heval := h (elemPath p) (elemPath_mem_irregularSubmodule_of_not hp)
  rwa [pathInner_apply, elemPath_def, Finsupp.sum_single_index (zero_mul (η p)), one_mul] at heval

/-- Exact orthogonal-complement characterization $I_n(V) = R_n(V)^\perp$. -/
theorem mem_irregularSubmodule_iff_forall_pathInner_regular {V : Type*} {n : ℕ}
    (ξ : PathSpace V n) :
    ξ ∈ irregularSubmodule V n ↔ ∀ η ∈ regularSubmodule V n, pathInner V n ξ η = 0 := by
  refine ⟨fun hξ η hη ↦ pathInner_eq_zero_of_mem_irregular_of_mem_regular hξ hη, fun h p hp ↦ ?_⟩
  have heval := h (elemPath p) (elemPath_mem_regularSubmodule_of hp)
  rwa [pathInner_symm, pathInner_apply, elemPath_def,
    Finsupp.sum_single_index (zero_mul (ξ p)), one_mul] at heval

private theorem not_isRegularPath_appendPath_left {V : Type*} {n m : ℕ}
    {p : Fin (n + 1) → V} (hp : ¬ IsRegularPath p) (q : Fin (m + 1) → V) :
    ¬ IsRegularPath (appendPath p q) := by
  simp only [isRegularPath_iff, not_forall, not_not] at hp ⊢
  obtain ⟨i, hi⟩ := hp
  refine ⟨⟨i.val, by omega⟩, ?_⟩
  have h1 : (⟨i.val, by omega⟩ : Fin (n + m + 1)).castSucc =
      (i.castSucc.castAdd (m + 1)).cast (by omega) := Fin.ext rfl
  have h2 : (⟨i.val, by omega⟩ : Fin (n + m + 1)).succ =
      (i.succ.castAdd (m + 1)).cast (by omega) := Fin.ext rfl
  rw [h1, h2, appendPath_castAdd, appendPath_castAdd, hi]

private theorem not_isRegularPath_appendPath_right {V : Type*} {n m : ℕ}
    (p : Fin (n + 1) → V) {q : Fin (m + 1) → V} (hq : ¬ IsRegularPath q) :
    ¬ IsRegularPath (appendPath p q) := by
  simp only [isRegularPath_iff, not_forall, not_not] at hq ⊢
  obtain ⟨j, hj⟩ := hq
  refine ⟨⟨n + 1 + j.val, by omega⟩, ?_⟩
  have h1 : (⟨n + 1 + j.val, by omega⟩ : Fin (n + m + 1)).castSucc =
      (Fin.natAdd (n + 1) j.castSucc).cast (by omega) := Fin.ext rfl
  have h2 : (⟨n + 1 + j.val, by omega⟩ : Fin (n + m + 1)).succ =
      (Fin.natAdd (n + 1) j.succ).cast (by omega) := Fin.ext (by simp; omega)
  rw [h1, h2, appendPath_natAdd, appendPath_natAdd, hj]

/-- Left two-sided ideal property of $I_*(V)$ under `pathJoin`. -/
theorem pathJoin_mem_irregularSubmodule_left {V : Type*} {n m : ℕ}
    {ξ : PathSpace V n} (hξ : ξ ∈ irregularSubmodule V n) (η : PathSpace V m) :
    pathJoin ξ η ∈ irregularSubmodule V (n + m + 1) := by
  rw [← Finsupp.sum_single ξ, Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun p hp ↦ ?_
  have hirreg : ¬ IsRegularPath p := fun hreg ↦ Finsupp.mem_support_iff.mp hp (hξ p hreg)
  rw [single_eq_smul_elemPath p (ξ p), map_smul, LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ ?_
  induction η using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
  | single q b =>
    rw [single_eq_smul_elemPath q b, map_smul, pathJoin_elemPath]
    exact Submodule.smul_mem _ _
      (elemPath_mem_irregularSubmodule_of_not (not_isRegularPath_appendPath_left hirreg q))

/-- Right two-sided ideal property of $I_*(V)$ under `pathJoin`. -/
theorem pathJoin_mem_irregularSubmodule_right {V : Type*} {n m : ℕ}
    (ξ : PathSpace V n) {η : PathSpace V m} (hη : η ∈ irregularSubmodule V m) :
    pathJoin ξ η ∈ irregularSubmodule V (n + m + 1) := by
  rw [← Finsupp.sum_single η, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun q hq ↦ ?_
  have hirreg : ¬ IsRegularPath q := fun hreg ↦ Finsupp.mem_support_iff.mp hq (hη q hreg)
  rw [single_eq_smul_elemPath q (η q), map_smul]
  refine Submodule.smul_mem _ _ ?_
  induction ξ using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ih₁ ih₂
  | single p a =>
    rw [single_eq_smul_elemPath p a, map_smul, LinearMap.smul_apply, pathJoin_elemPath]
    exact Submodule.smul_mem _ _
      (elemPath_mem_irregularSubmodule_of_not (not_isRegularPath_appendPath_right p hirreg))

/-! ### Regular quotient spaces, canonical lifts, and dimension formula -/

/-- The regular $n$-path quotient space $\mathcal{R}_n(V) = \Lambda_n(V) / I_n(V)$. -/
abbrev RegularPathSpace (V : Type*) (n : ℕ) := PathSpace V n ⧸ irregularSubmodule V n

/-- The canonical image $[e_p] \in \mathcal{R}_n(V)$ of a regular elementary $n$-path $p$. -/
noncomputable def regElemPath {V : Type*} {n : ℕ} (p : RegularElementaryPath V n) :
    RegularPathSpace V n := Submodule.Quotient.mk (elemPath p.1)

theorem regElemPath_def {V : Type*} {n : ℕ} (p : RegularElementaryPath V n) :
    regElemPath p = Submodule.Quotient.mk (elemPath p.1) := rfl

/-- The direct-sum graded regular path space $\mathcal{R}_*(V) = \bigoplus_{n \in \mathbb{N}}
\mathcal{R}_n(V)$. -/
abbrev GradedRegularPathSpace (V : Type*) := DirectSum ℕ (fun n ↦ RegularPathSpace V n)

/-- The $\mathbb{Z}$-indexed family of augmented regular path spaces $\mathcal{R}_k(V)$, equal to
$\mathcal{R}_n(V)$ for $k = n \ge 0$, $\Lambda_{-1}(V)$ for $k = -1$, and $\{0\}$ for $k \le -2$. -/
def RegularPathSpaceAt (V : Type*) : ℤ → Type _
  | Int.ofNat n => RegularPathSpace V n
  | Int.negSucc 0 => EmptyPathSpace V
  | Int.negSucc (_ + 1) => PUnit

/-- Additive commutative group structure on `RegularPathSpaceAt V k` for $k \in \mathbb{Z}$. -/
noncomputable instance instAddCommGroupRegularPathSpaceAt (V : Type*) (k : ℤ) :
    AddCommGroup (RegularPathSpaceAt V k) :=
  match k with
  | Int.ofNat _ => inferInstanceAs (AddCommGroup (RegularPathSpace V _))
  | Int.negSucc 0 => inferInstanceAs (AddCommGroup (EmptyPathSpace V))
  | Int.negSucc (_ + 1) => inferInstanceAs (AddCommGroup PUnit)

/-- Real vector space structure on `RegularPathSpaceAt V k` for every $k \in \mathbb{Z}$. -/
noncomputable instance instModuleRegularPathSpaceAt (V : Type*) (k : ℤ) :
    Module ℝ (RegularPathSpaceAt V k) :=
  match k with
  | Int.ofNat _ => inferInstanceAs (Module ℝ (RegularPathSpace V _))
  | Int.negSucc 0 => inferInstanceAs (Module ℝ (EmptyPathSpace V))
  | Int.negSucc (_ + 1) => inferInstanceAs (Module ℝ PUnit)

/-- Canonical quotient projection $\Lambda_n(V) \twoheadrightarrow \mathcal{R}_n(V)$. -/
noncomputable def regularProj (V : Type*) (n : ℕ) : PathSpace V n →ₗ[ℝ] RegularPathSpace V n :=
  Submodule.mkQ (irregularSubmodule V n)

theorem regularProj_def (V : Type*) (n : ℕ) :
    regularProj V n = Submodule.mkQ (irregularSubmodule V n) := rfl

@[grind =]
theorem regularProj_elemPath_of_isRegularPath {V : Type*} {n : ℕ}
    {p : Fin (n + 1) → V} (hp : IsRegularPath p) :
    regularProj V n (elemPath p) = regElemPath ⟨p, hp⟩ := rfl

@[grind =]
theorem regularProj_elemPath_of_not_isRegularPath {V : Type*} {n : ℕ}
    {p : Fin (n + 1) → V} (hp : ¬ IsRegularPath p) : regularProj V n (elemPath p) = 0 :=
  (Submodule.Quotient.mk_eq_zero (irregularSubmodule V n)).mpr
    (elemPath_mem_irregularSubmodule_of_not hp)

theorem regularProj_eq_zero_iff {V : Type*} {n : ℕ} (ξ : PathSpace V n) :
    regularProj V n ξ = 0 ↔ ξ ∈ irregularSubmodule V n :=
  Submodule.Quotient.mk_eq_zero (irregularSubmodule V n)

/-- Induced $\mathbb{R}$-bilinear join product on regular quotient spaces
$\mathcal{R}_n(V) \otimes_{\mathbb{R}} \mathcal{R}_m(V) \to \mathcal{R}_{n + m + 1}(V)$. -/
noncomputable def regPathJoin (V : Type*) (n m : ℕ) :
    RegularPathSpace V n →ₗ[ℝ] RegularPathSpace V m →ₗ[ℝ] RegularPathSpace V (n + m + 1) :=
  Submodule.liftQ (irregularSubmodule V n)
    { toFun := fun ξ ↦
        Submodule.liftQ (irregularSubmodule V m)
          ((regularProj V (n + m + 1)).comp (pathJoin ξ))
          fun _ hη ↦ LinearMap.mem_ker.mpr
            ((Submodule.Quotient.mk_eq_zero _).mpr (pathJoin_mem_irregularSubmodule_right ξ hη))
      map_add' := fun _ _ ↦ LinearMap.ext fun y ↦
        Submodule.Quotient.induction_on _ y fun _ ↦ by simp [map_add]
      map_smul' := fun _ _ ↦ LinearMap.ext fun y ↦
        Submodule.Quotient.induction_on _ y fun _ ↦ by simp [map_smul] }
    fun _ hξ ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun y ↦
      Submodule.Quotient.induction_on _ y fun η ↦
        (Submodule.Quotient.mk_eq_zero _).mpr (pathJoin_mem_irregularSubmodule_left hξ η)

@[simp, grind =]
theorem regPathJoin_regularProj (V : Type*) (n m : ℕ) (ξ : PathSpace V n) (η : PathSpace V m) :
    regPathJoin V n m (regularProj V n ξ) (regularProj V m η) =
      regularProj V (n + m + 1) (pathJoin ξ η) := rfl

/-- Linear restriction map from $\Lambda_n(V)$ to finitely supported functions on regular
elementary $n$-paths. -/
protected noncomputable def restrictToRegularLinear (V : Type*) (n : ℕ) :
    PathSpace V n →ₗ[ℝ] (RegularElementaryPath V n →₀ ℝ) where
  toFun ξ := ξ.subtypeDomain IsRegularPath
  map_add' _ _ := Finsupp.subtypeDomain_add
  map_smul' _ _ := Finsupp.ext fun _ ↦ by simp

/-- Canonical subtype embedding of regular elementary $n$-paths into all elementary $n$-paths. -/
protected def regularSubtypeEmb (V : Type*) (n : ℕ) :
    RegularElementaryPath V n ↪ (Fin (n + 1) → V) := ⟨Subtype.val, Subtype.val_injective⟩

/-- Linear extension map embedding finitely supported functions on regular elementary $n$-paths
into $\Lambda_n(V)$. -/
protected noncomputable def extendFromRegularLinear (V : Type*) (n : ℕ) :
    (RegularElementaryPath V n →₀ ℝ) →ₗ[ℝ] PathSpace V n where
  toFun f := f.embDomain (PathComplex.regularSubtypeEmb V n)
  map_add' f g := Finsupp.ext fun p ↦ by
    classical
    by_cases hp : p ∈ Set.range (PathComplex.regularSubtypeEmb V n)
    · obtain ⟨q, rfl⟩ := hp
      rw [Finsupp.coe_add, Pi.add_apply, Finsupp.embDomain_apply_self,
        Finsupp.embDomain_apply_self, Finsupp.embDomain_apply_self, Finsupp.coe_add, Pi.add_apply]
    · simp [Finsupp.embDomain_of_notMem_range (PathComplex.regularSubtypeEmb V n) _ p hp]
  map_smul' r f := Finsupp.ext fun p ↦ by
    classical
    by_cases hp : p ∈ Set.range (PathComplex.regularSubtypeEmb V n)
    · obtain ⟨q, rfl⟩ := hp
      rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.embDomain_apply_self,
        Finsupp.embDomain_apply_self, Finsupp.coe_smul, Pi.smul_apply, RingHom.id_apply,
        smul_eq_mul]
    · simp [Finsupp.embDomain_of_notMem_range (PathComplex.regularSubtypeEmb V n) _ p hp]

/-- Canonical $\mathbb{R}$-linear isomorphism between $\mathcal{R}_n(V)$ and the free
$\mathbb{R}$-vector space on `RegularElementaryPath V n`. -/
noncomputable def regularPathSpaceEquiv (V : Type*) (n : ℕ) :
    RegularPathSpace V n ≃ₗ[ℝ] (RegularElementaryPath V n →₀ ℝ) :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ (irregularSubmodule V n) (PathComplex.restrictToRegularLinear V n)
      fun _ hξ ↦ LinearMap.mem_ker.mpr (Finsupp.subtypeDomain_eq_zero_iff'.mpr hξ))
    ((regularProj V n).comp (PathComplex.extendFromRegularLinear V n))
    (LinearMap.ext fun f ↦ by
      induction f using Finsupp.induction_linear with
      | zero => simp only [map_zero]
      | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | single p r =>
        ext q
        simp only [LinearMap.comp_apply, LinearMap.id_apply, PathComplex.extendFromRegularLinear,
          LinearMap.coe_mk, AddHom.coe_mk, Finsupp.embDomain_single, PathComplex.regularSubtypeEmb,
          Function.Embedding.coeFn_mk, regularProj, Submodule.mkQ_apply, Submodule.liftQ_apply,
          PathComplex.restrictToRegularLinear, Finsupp.subtypeDomain_apply]
        classical
        simp [Finsupp.single_apply, Subtype.ext_iff])
    (LinearMap.ext fun x ↦ Submodule.Quotient.induction_on _ x fun ξ ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, regularProj, Submodule.mkQ_apply,
        Submodule.liftQ_apply, Submodule.Quotient.eq]
      intro p hp
      change ((ξ.subtypeDomain IsRegularPath).embDomain
        (PathComplex.regularSubtypeEmb V n)) p - ξ p = 0
      have heq : (PathComplex.regularSubtypeEmb V n) ⟨p, hp⟩ = p := rfl
      rw [← heq, Finsupp.embDomain_apply_self, heq, Finsupp.subtypeDomain_apply, sub_self])

private theorem regularPathSpaceEquiv_apply (V : Type*) (n : ℕ) (x : RegularPathSpace V n) :
    regularPathSpaceEquiv V n x =
      Submodule.liftQ (irregularSubmodule V n) (PathComplex.restrictToRegularLinear V n)
        (fun _ hξ ↦ LinearMap.mem_ker.mpr (Finsupp.subtypeDomain_eq_zero_iff'.mpr hξ)) x := rfl

@[simp, grind =]
theorem regularPathSpaceEquiv_regElemPath {V : Type*} {n : ℕ} (p : RegularElementaryPath V n) :
    regularPathSpaceEquiv V n (regElemPath p) = Finsupp.single p 1 := by
  ext q
  rw [regularPathSpaceEquiv_apply, regElemPath_def, Submodule.liftQ_apply]
  simp only [PathComplex.restrictToRegularLinear, LinearMap.coe_mk, AddHom.coe_mk,
    Finsupp.subtypeDomain_apply, elemPath_def]
  classical
  simp [Finsupp.single_apply, Subtype.ext_iff]

@[simp, grind =]
theorem regularPathSpaceEquiv_symm_single {V : Type*} {n : ℕ}
    (p : RegularElementaryPath V n) (r : ℝ) :
    (regularPathSpaceEquiv V n).symm (Finsupp.single p r) = r • regElemPath p :=
  (regularPathSpaceEquiv V n).injective (by simp)

/-- Two $\mathbb{R}$-linear maps out of `RegularPathSpace V n` are equal if they agree on all
regular elementary basis paths `regElemPath p`. -/
theorem regularPathSpace_linearMap_ext {V : Type*} {n : ℕ} {M : Type*}
    [AddCommMonoid M] [Module ℝ M] {φ ψ : RegularPathSpace V n →ₗ[ℝ] M}
    (h : ∀ p : RegularElementaryPath V n, φ (regElemPath p) = ψ (regElemPath p)) : φ = ψ := by
  have hcomp : φ.comp (regularPathSpaceEquiv V n).symm.toLinearMap =
      ψ.comp (regularPathSpaceEquiv V n).symm.toLinearMap :=
    Finsupp.lhom_ext' fun p ↦ LinearMap.ext fun r ↦ by
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        Finsupp.lsingle_apply, regularPathSpaceEquiv_symm_single, map_smul, h p]
  ext x; simpa using DFunLike.congr_fun hcomp (regularPathSpaceEquiv V n x)

/-- Canonical section $\mathcal{R}_n(V) \hookrightarrow \Lambda_n(V)$ sending $[e_p] \mapsto e_p$
and landing in `regularSubmodule V n`. -/
noncomputable def regularLift (V : Type*) (n : ℕ) : RegularPathSpace V n →ₗ[ℝ] PathSpace V n :=
  (PathComplex.extendFromRegularLinear V n).comp (regularPathSpaceEquiv V n).toLinearMap

@[simp, grind =]
theorem regularLift_regElemPath {V : Type*} {n : ℕ} (p : RegularElementaryPath V n) :
    regularLift V n (regElemPath p) = elemPath p.1 := by
  rw [regularLift, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    regularPathSpaceEquiv_regElemPath]
  simp [PathComplex.extendFromRegularLinear, PathComplex.regularSubtypeEmb, elemPath_def]

/-- Every element in the image of `regularLift V n` lies in `regularSubmodule V n`. -/
theorem regularLift_mem_regularSubmodule {V : Type*} {n : ℕ} (x : RegularPathSpace V n) :
    regularLift V n x ∈ regularSubmodule V n := fun p hp ↦
  Finsupp.embDomain_of_notMem_range (PathComplex.regularSubtypeEmb V n)
    (regularPathSpaceEquiv V n x) p (by rintro ⟨q, rfl⟩; exact hp q.2)

/-- `regularLift V n` is a right inverse section to `regularProj V n`. -/
theorem regularProj_comp_regularLift (V : Type*) (n : ℕ) :
    regularProj V n ∘ₗ regularLift V n = LinearMap.id :=
  LinearMap.ext fun x ↦ (regularPathSpaceEquiv V n).symm_apply_apply x

@[simp, grind =]
theorem regularProj_regularLift (V : Type*) (n : ℕ) (x : RegularPathSpace V n) :
    regularProj V n (regularLift V n x) = x :=
  DFunLike.congr_fun (regularProj_comp_regularLift V n) x

/-- The canonical lift `regularLift V n` is injective. -/
theorem regularLift_injective (V : Type*) (n : ℕ) : Function.Injective (regularLift V n) :=
  Function.LeftInverse.injective (regularProj_regularLift V n)

theorem regElemPath_ne_zero {V : Type*} {n : ℕ} (p : RegularElementaryPath V n) :
    regElemPath p ≠ 0 := fun h ↦ by
  have h1 := congrArg (regularLift V n) h
  rw [regularLift_regElemPath, map_zero] at h1
  exact elemPath_ne_zero p.1 h1

@[simp]
theorem regElemPath_inj {V : Type*} {n : ℕ} {p q : RegularElementaryPath V n} :
    regElemPath p = regElemPath q ↔ p = q := by
  refine ⟨fun h ↦ ?_, congrArg _⟩
  have h1 := congrArg (regularLift V n) h
  rw [regularLift_regElemPath, regularLift_regElemPath, elemPath_inj] at h1
  exact Subtype.ext h1

/-- For any $\xi \in \Lambda_n(V)$, $\xi - \sigma_n(\pi_n(\xi)) \in I_n(V)$. -/
theorem sub_regularLift_regularProj_mem_irregularSubmodule {V : Type*} {n : ℕ}
    (ξ : PathSpace V n) :
    ξ - regularLift V n (regularProj V n ξ) ∈ irregularSubmodule V n := by
  rw [← regularProj_eq_zero_iff, map_sub, regularProj_regularLift, sub_self]

/-- On `regularSubmodule V n`, `regularLift V n ∘ regularProj V n` is the identity. -/
theorem regularLift_regularProj_of_mem_regularSubmodule {V : Type*} {n : ℕ}
    {ξ : PathSpace V n} (hξ : ξ ∈ regularSubmodule V n) :
    regularLift V n (regularProj V n ξ) = ξ := by
  have hbot : ξ - regularLift V n (regularProj V n ξ) ∈
      irregularSubmodule V n ⊓ regularSubmodule V n :=
    ⟨sub_regularLift_regularProj_mem_irregularSubmodule ξ,
      Submodule.sub_mem _ hξ (regularLift_mem_regularSubmodule _)⟩
  rw [irregularSubmodule_inf_regularSubmodule, Submodule.mem_bot, sub_eq_zero] at hbot
  exact hbot.symm

/-- Canonical inner product on $\mathcal{R}_n(V)$ transferred from $\Lambda_n(V)$ via
`regularLift V n`. -/
noncomputable def regularPathInner (V : Type*) (n : ℕ) :
    RegularPathSpace V n →ₗ[ℝ] RegularPathSpace V n →ₗ[ℝ] ℝ :=
  LinearMap.compl₁₂ (pathInner V n) (regularLift V n) (regularLift V n)

theorem regularPathInner_def (V : Type*) (n : ℕ) (x y : RegularPathSpace V n) :
    regularPathInner V n x y = pathInner V n (regularLift V n x) (regularLift V n y) := rfl

@[simp, grind =]
theorem regularPathInner_regElemPath {V : Type*} {n : ℕ}
    (p q : RegularElementaryPath V n) [Decidable (p = q)] :
    regularPathInner V n (regElemPath p) (regElemPath q) = if p = q then 1 else 0 := by
  rw [regularPathInner_def, regularLift_regElemPath, regularLift_regElemPath]
  classical
  rw [pathInner_elemPath]; simp [Subtype.ext_iff]

/-- Symmetry of `regularPathInner` on $\mathcal{R}_n(V)$. -/
theorem regularPathInner_symm {V : Type*} {n : ℕ} (x y : RegularPathSpace V n) :
    regularPathInner V n x y = regularPathInner V n y x := pathInner_symm _ _

/-- Nonnegativity $\langle x, x \rangle_{\mathcal{R}_n(V)} \ge 0$ of `regularPathInner`. -/
theorem regularPathInner_self_nonneg {V : Type*} {n : ℕ} (x : RegularPathSpace V n) :
    0 ≤ regularPathInner V n x x :=
  pathInner_self_nonneg (regularLift V n x)

/-- Positive definiteness $\langle x, x \rangle_{\mathcal{R}_n(V)} = 0 \iff x = 0$ of
`regularPathInner`. -/
theorem regularPathInner_self_eq_zero_iff {V : Type*} {n : ℕ} (x : RegularPathSpace V n) :
    regularPathInner V n x x = 0 ↔ x = 0 := by
  rw [regularPathInner_def, pathInner_self_eq_zero_iff]
  exact ⟨fun h ↦ regularLift_injective V n (h.trans (map_zero _).symm), fun h ↦ by simp [h]⟩

/-! ### $\mathbb{Z}$-graded casts, projections, lifts, and finite-set dimensions -/

/-- Canonical $\mathbb{R}$-linear equivalence `RegularPathSpaceAt V i ≃ₗ[ℝ] RegularPathSpaceAt V j`
for $i = j$. -/
noncomputable def regularPathSpaceAtCast {V : Type*} {i j : ℤ} (h : i = j) :
    RegularPathSpaceAt V i ≃ₗ[ℝ] RegularPathSpaceAt V j where
  toFun x := h ▸ x
  invFun x := h.symm ▸ x
  left_inv x := by subst h; rfl
  right_inv x := by subst h; rfl
  map_add' x y := by subst h; rfl
  map_smul' r x := by subst h; rfl

theorem regularPathSpaceAtCast_def {V : Type*} {i j : ℤ} (h : i = j)
    (x : RegularPathSpaceAt V i) : regularPathSpaceAtCast h x = h ▸ x := rfl

@[simp, grind =]
theorem regularPathSpaceAtCast_rfl {V : Type*} {i : ℤ} (x : RegularPathSpaceAt V i) :
    regularPathSpaceAtCast (rfl : i = i) x = x := rfl

/-- Canonical $\mathbb{R}$-linear equivalence
`RegularPathSpace V m ≃ₗ[ℝ] RegularPathSpaceAt V (Int.ofNat m)`. -/
noncomputable def regularPathSpaceAtOfNat (V : Type*) (m : ℕ) :
    RegularPathSpace V m ≃ₗ[ℝ] RegularPathSpaceAt V (Int.ofNat m) :=
  LinearEquiv.refl ℝ (RegularPathSpace V m)

theorem regularPathSpaceAtOfNat_def (V : Type*) (m : ℕ) (x : RegularPathSpace V m) :
    regularPathSpaceAtOfNat V m x = x := rfl

/-- Canonical $\mathbb{R}$-linear equivalence
`EmptyPathSpace V ≃ₗ[ℝ] RegularPathSpaceAt V (Int.negSucc 0)`. -/
noncomputable def regularPathSpaceAtNegOne (V : Type*) :
    EmptyPathSpace V ≃ₗ[ℝ] RegularPathSpaceAt V (Int.negSucc 0) :=
  LinearEquiv.refl ℝ (EmptyPathSpace V)

theorem regularPathSpaceAtNegOne_def (V : Type*) (x : EmptyPathSpace V) :
    regularPathSpaceAtNegOne V x = x := rfl

/-- Canonical $\mathbb{R}$-linear equivalence
`RegularPathSpace V m ≃ₗ[ℝ] RegularPathSpaceAt V (((m + 1 : ℕ) : ℤ) - 1)`. -/
noncomputable def regularPathSpaceAtSuccSubOne (V : Type*) (m : ℕ) :
    RegularPathSpace V m ≃ₗ[ℝ] RegularPathSpaceAt V (((m + 1 : ℕ) : ℤ) - 1) :=
  (regularPathSpaceAtOfNat V m).trans
    (regularPathSpaceAtCast (by rw [Int.ofNat_eq_natCast]; omega :
      Int.ofNat m = ((m + 1 : ℕ) : ℤ) - 1))

@[grind =]
theorem regularPathSpaceAtSuccSubOne_symm_self (V : Type*) (m : ℕ) (x : RegularPathSpace V m) :
    (regularPathSpaceAtSuccSubOne V m).symm (regularPathSpaceAtSuccSubOne V m x) = x :=
  (regularPathSpaceAtSuccSubOne V m).left_inv x

@[grind =]
theorem regularPathSpaceAtSuccSubOne_self_symm (V : Type*) (m : ℕ)
    (y : RegularPathSpaceAt V (((m + 1 : ℕ) : ℤ) - 1)) :
    regularPathSpaceAtSuccSubOne V m ((regularPathSpaceAtSuccSubOne V m).symm y) = y :=
  (regularPathSpaceAtSuccSubOne V m).right_inv y

/-- Graded quotient projection `PathSpaceAt V k →ₗ[ℝ] RegularPathSpaceAt V k`
for $k \in \mathbb{Z}$. -/
noncomputable def regularProjAt (V : Type*) :
    ∀ k : ℤ, PathSpaceAt V k →ₗ[ℝ] RegularPathSpaceAt V k
  | Int.ofNat n => regularProj V n
  | Int.negSucc 0 => LinearMap.id
  | Int.negSucc (_ + 1) => LinearMap.id

@[simp, grind =]
theorem regularProjAt_ofNat (V : Type*) (n : ℕ) :
    regularProjAt V (n : ℤ) = regularProj V n := rfl

@[simp, grind =]
theorem regularProjAt_negOne (V : Type*) : regularProjAt V (Int.negSucc 0) = LinearMap.id := rfl

@[simp, grind =]
theorem regularProjAt_negSucc_succ (V : Type*) (k : ℕ) :
    regularProjAt V (Int.negSucc (k + 1)) = LinearMap.id := rfl

/-- Graded canonical lift `RegularPathSpaceAt V k →ₗ[ℝ] PathSpaceAt V k` for $k \in \mathbb{Z}$. -/
noncomputable def regularLiftAt (V : Type*) :
    ∀ k : ℤ, RegularPathSpaceAt V k →ₗ[ℝ] PathSpaceAt V k
  | Int.ofNat n => regularLift V n
  | Int.negSucc 0 => LinearMap.id
  | Int.negSucc (_ + 1) => LinearMap.id

@[simp, grind =]
theorem regularLiftAt_ofNat (V : Type*) (n : ℕ) :
    regularLiftAt V (n : ℤ) = regularLift V n := rfl

@[simp, grind =]
theorem regularLiftAt_negOne (V : Type*) : regularLiftAt V (Int.negSucc 0) = LinearMap.id := rfl

@[simp, grind =]
theorem regularLiftAt_negSucc_succ (V : Type*) (k : ℕ) :
    regularLiftAt V (Int.negSucc (k + 1)) = LinearMap.id := rfl

@[simp, grind =]
theorem regularProjAt_regularLiftAt (V : Type*) (k : ℤ) (x : RegularPathSpaceAt V k) :
    regularProjAt V k (regularLiftAt V k x) = x := by
  rcases k with n | (_ | k)
  · exact regularProj_regularLift V n x
  · rfl
  · rfl

@[simp, grind =]
theorem regularProjAt_pathSpaceAtCast {V : Type*} {i j : ℤ} (h : i = j) (x : PathSpaceAt V i) :
    regularProjAt V j (pathSpaceAtCast h x) = regularPathSpaceAtCast h (regularProjAt V i x) := by
  subst h; rfl

@[simp, grind =]
theorem regularLiftAt_regularPathSpaceAtCast {V : Type*} {i j : ℤ} (h : i = j)
    (x : RegularPathSpaceAt V i) :
    regularLiftAt V j (regularPathSpaceAtCast h x) = pathSpaceAtCast h (regularLiftAt V i x) := by
  subst h; rfl

@[grind =]
theorem regularProjAt_pathSpaceAtSuccSubOne (V : Type*) (m : ℕ) (ξ : PathSpace V m) :
    regularProjAt V (((m + 1 : ℕ) : ℤ) - 1) (pathSpaceAtSuccSubOne V m ξ) =
      regularPathSpaceAtSuccSubOne V m (regularProj V m ξ) := by
  simp only [pathSpaceAtSuccSubOne_def, regularPathSpaceAtSuccSubOne, LinearEquiv.trans_apply,
    regularProjAt_pathSpaceAtCast]
  rfl

@[grind =]
theorem regularLiftAt_regularPathSpaceAtSuccSubOne (V : Type*) (m : ℕ)
    (x : RegularPathSpace V m) :
    regularLiftAt V (((m + 1 : ℕ) : ℤ) - 1) (regularPathSpaceAtSuccSubOne V m x) =
      pathSpaceAtSuccSubOne V m (regularLift V m x) := by
  simp only [pathSpaceAtSuccSubOne_def, regularPathSpaceAtSuccSubOne, LinearEquiv.trans_apply,
    regularLiftAt_regularPathSpaceAtCast]
  rfl

private def regularElementaryPathZeroEquiv (V : Type*) : RegularElementaryPath V 0 ≃ V where
  toFun p := p.1 0
  invFun v := ⟨fun _ ↦ v, isRegularPath_zero _⟩
  left_inv p := by ext i; fin_cases i; rfl
  right_inv _ := rfl

private def regularElementaryPathSuccEquiv (V : Type*) (n : ℕ) :
    RegularElementaryPath V (n + 1) ≃
      Σ p : RegularElementaryPath V n, {v : V // v ≠ p.1 (Fin.last n)} where
  toFun p :=
    ⟨⟨fun i ↦ p.1 i.castSucc, fun i ↦ by
      dsimp only
      have hsucc : (i.castSucc).succ = (i.succ).castSucc := Fin.ext rfl
      rw [← hsucc]; exact p.2 i.castSucc⟩,
     ⟨p.1 (Fin.last (n + 1)), by
      have hn := p.2 (Fin.last n)
      rw [Fin.succ_last] at hn; exact hn.symm⟩⟩
  invFun q :=
    ⟨Fin.snoc q.1.1 q.2.1, fun i ↦ Fin.lastCases
      (by rw [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]; exact q.2.2.symm)
      (fun j ↦ by
        have hsucc : (j.castSucc).succ = (j.succ).castSucc := Fin.ext rfl
        rw [hsucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact q.1.2 j) i⟩
  left_inv p := by ext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp) i
  right_inv q := by rcases q with ⟨⟨_, _⟩, ⟨_, _⟩⟩; ext <;> simp

private theorem card_regularElementaryPath (V : Type*) [Fintype V] [DecidableEq V] (n : ℕ) :
    Fintype.card (RegularElementaryPath V n) = Fintype.card V * (Fintype.card V - 1) ^ n := by
  induction n with
  | zero => rw [Fintype.card_congr (regularElementaryPathZeroEquiv V), pow_zero, mul_one]
  | succ n ih =>
    rw [Fintype.card_congr (regularElementaryPathSuccEquiv V n), Fintype.card_sigma]
    have hcard : ∀ p : RegularElementaryPath V n,
        Fintype.card {v : V // v ≠ p.1 (Fin.last n)} = Fintype.card V - 1 := fun p ↦ by
      have heq : {v : V // v = p.1 (Fin.last n)} ≃ Unit :=
        ⟨fun _ ↦ (), fun _ ↦ ⟨p.1 (Fin.last n), rfl⟩,
          fun ⟨_, hv⟩ ↦ Subtype.ext hv.symm, fun _ ↦ rfl⟩
      rw [Fintype.card_subtype_compl, Fintype.card_congr heq, Fintype.card_punit]
    simp only [hcard, Finset.sum_const, Finset.card_univ, smul_eq_mul, ih, pow_succ, mul_assoc]

/-- When $V$ is finite, the dimension of $\mathcal{R}_n(V)$ over $\mathbb{R}$ equals
$|V|(|V| - 1)^n$. -/
theorem finrank_regularPathSpace (V : Type*) [Fintype V] (n : ℕ) :
    Module.finrank ℝ (RegularPathSpace V n) = Fintype.card V * (Fintype.card V - 1) ^ n := by
  classical
  rw [(regularPathSpaceEquiv V n).finrank_eq, Module.finrank_finsupp_self,
    card_regularElementaryPath]

/-! ### Separating and non-vacuity witnesses on `Fin 3` -/

/-- Separating witness: the irregular $1$-path subspace $I_1(\mathrm{Fin}\, 3)$ is nonzero. -/
theorem irregularSubmodule_fin_three_one_ne_bot : irregularSubmodule (Fin 3) 1 ≠ ⊥ := by
  intro hbot
  have hmem : elemPath (![0, 0] : ElementaryPath (Fin 3) 1) ∈ irregularSubmodule (Fin 3) 1 :=
    elemPath_mem_irregularSubmodule_of_not fun hreg ↦ absurd (hreg 0) (by decide)
  rw [hbot, Submodule.mem_bot] at hmem; exact elemPath_ne_zero _ hmem

/-- Separating witness: the regular $1$-path subspace $R_1(\mathrm{Fin}\, 3)$ is nonzero. -/
theorem regularSubmodule_fin_three_one_ne_bot : regularSubmodule (Fin 3) 1 ≠ ⊥ := by
  intro hbot
  have hmem : elemPath (![0, 1] : ElementaryPath (Fin 3) 1) ∈ regularSubmodule (Fin 3) 1 :=
    elemPath_mem_regularSubmodule_of fun i ↦ by fin_cases i; decide
  rw [hbot, Submodule.mem_bot] at hmem; exact elemPath_ne_zero _ hmem

/-- Separating witness: $R_1(\mathrm{Fin}\, 3)$ is a proper subspace of
$\Lambda_1(\mathrm{Fin}\, 3)$. -/
theorem regularSubmodule_fin_three_one_ne_top : regularSubmodule (Fin 3) 1 ≠ ⊤ := by
  intro htop
  have hmem : elemPath (![0, 0] : ElementaryPath (Fin 3) 1) ∈ regularSubmodule (Fin 3) 1 :=
    htop ▸ Submodule.mem_top
  have hirreg : ¬ IsRegularPath (![0, 0] : ElementaryPath (Fin 3) 1) :=
    fun hreg ↦ absurd (hreg 0) (by decide)
  have hzero := hmem _ hirreg
  rw [elemPath_apply_self] at hzero; exact one_ne_zero hzero

/-- Non-vacuity witness: the regular quotient space $\mathcal{R}_1(\mathrm{Fin}\, 3)$ is
nontrivial. -/
theorem nontrivial_regularPathSpace_fin_three_one : Nontrivial (RegularPathSpace (Fin 3) 1) :=
  ⟨⟨regElemPath ⟨![0, 1], fun i ↦ by fin_cases i; decide⟩, 0, regElemPath_ne_zero _⟩⟩

/-- Dimension witness: $\dim_{\mathbb{R}} \mathcal{R}_1(\mathrm{Fin}\, 3) = 6$. -/
theorem finrank_regularPathSpace_fin_three_one :
    Module.finrank ℝ (RegularPathSpace (Fin 3) 1) = 6 := by
  rw [finrank_regularPathSpace, Fintype.card_fin]; norm_num

end PathComplex
