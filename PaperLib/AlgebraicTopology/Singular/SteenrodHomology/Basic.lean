module

public import PaperLib.AlgebraicTopology.Singular.SteenrodHomology.LimitDuality
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.BigOperators

/-!
# Axiomatic Steenrod, Borel–Moore, and Continuous Čech-Type Homology

This module formalizes the reusable algebraic and axiomatic core of Steenrod (Borel–Moore) and
Čech-type continuous homology theories: closed-pair long exact sequences, excision isomorphisms on
open complements, downward closed-filtration vanishing induction, disjoint open-union products,
Milnor $\mathrm{lim}^1$ and Universal Coefficient Kronecker pairings, fundamental classes of
oriented manifolds under open-submanifold restriction and finite coverings, boundary null-homology,
and dual Čech continuity via Rotman's Hom–colimit duality.

## Main definitions

* **Closed-pair exactness and excision equivalences**:
  `PaperLib.AlgebraicTopology.IsClosedPairExact`,
  `PaperLib.AlgebraicTopology.IsClosedPairExact.resLinearEquivOfSubsingleton`,
  `PaperLib.AlgebraicTopology.IsClosedPairExact.resLinearEquivOfZero`.
* **Disjoint open-union component inclusions**:
  `PaperLib.AlgebraicTopology.openComponentIncl`.
* **Milnor $\mathrm{lim}^1$ and Universal Coefficient pairings**:
  `PaperLib.AlgebraicTopology.milnorLimLinearEquivOfSubsingleton`,
  `PaperLib.AlgebraicTopology.kroneckerEval`,
  `PaperLib.AlgebraicTopology.uctLinearEquivOfSubsingleton`.
* **Degree-sum and dual continuous homology**:
  `PaperLib.AlgebraicTopology.finSumLinearMap`,
  `PaperLib.AlgebraicTopology.DualCohomology`,
  `PaperLib.AlgebraicTopology.dualCohomologyMap`,
  `PaperLib.AlgebraicTopology.dualCechContinuityLinearEquiv`,
  `PaperLib.AlgebraicTopology.VfcHomologyKind`,
  `PaperLib.AlgebraicTopology.IsContinuousHomology`.

## Main results

* **Closed-pair long exact sequences and filtration vanishing**:
  `PaperLib.AlgebraicTopology.isClosedPairExact_iff`,
  `PaperLib.AlgebraicTopology.IsClosedPairExact.res_comp_incl_eq_zero`,
  `PaperLib.AlgebraicTopology.IsClosedPairExact.bdry_comp_res_eq_zero`,
  `PaperLib.AlgebraicTopology.IsClosedPairExact.incl_comp_bdry_eq_zero`,
  `PaperLib.AlgebraicTopology.IsClosedPairExact.injective_res_of_subsingleton`,
  `PaperLib.AlgebraicTopology.IsClosedPairExact.surjective_res_of_subsingleton`,
  `PaperLib.AlgebraicTopology.subsingleton_closedFiltration_of_step`,
  `PaperLib.AlgebraicTopology.subsingleton_closedFiltration_zero`.
* **Disjoint open-union product decompositions**:
  `PaperLib.AlgebraicTopology.injective_openComponentIncl`,
  `PaperLib.AlgebraicTopology.proj_comp_openComponentIncl_same`,
  `PaperLib.AlgebraicTopology.proj_comp_openComponentIncl_of_ne`,
  `PaperLib.AlgebraicTopology.eq_symm_of_openRestriction`.
* **Universal Coefficient Kronecker pairing**:
  `PaperLib.AlgebraicTopology.kroneckerEval_extIncl_eq_zero`.
* **Oriented manifold fundamental classes, coverings, and boundaries**:
  `PaperLib.AlgebraicTopology.resComp_fundamental_eq`,
  `PaperLib.AlgebraicTopology.openSubmanifold_res_fundamental_eq`,
  `PaperLib.AlgebraicTopology.covering_pushforward_eq_nsmul`,
  `PaperLib.AlgebraicTopology.covering_pushforward_eq_weighted_sum`,
  `PaperLib.AlgebraicTopology.IsClosedPairExact.incl_fundamental_bdry_eq_zero`.
* **Dual Čech continuity and Spanier compatibility**:
  `PaperLib.AlgebraicTopology.dualCechContinuityLinearEquiv_proj`,
  `PaperLib.AlgebraicTopology.existsUnique_dualCohomology_of_compatible`,
  `PaperLib.AlgebraicTopology.isContinuousHomology_dualCohomology`,
  `PaperLib.AlgebraicTopology.inverseLimit_lift_comp_natTrans`,
  `PaperLib.AlgebraicTopology.dualCohomology_pullback_eq_pushforward`,
  `PaperLib.AlgebraicTopology.kroneckerEval_pullback_eq_pushforward`.

## References

* N. E. Steenrod, *Regular Cycles of Compact Metric Spaces*, Annals of Mathematics, 1940,
  doi:10.2307/1968863.
* A. Borel and J. C. Moore, *Homology theory for locally compact spaces*, Michigan Mathematical
  Journal, 1960, doi:10.1307/mmj/1028998385.
* J. Kaminker and C. Schochet, *K-theory and Steenrod homology: applications to the
  Brown–Douglas–Fillmore theory of operator algebras*, Transactions of the American Mathematical
  Society, 1977, doi:10.1090/s0002-9947-1977-0431136-9.
* S. C. Ferry, *Remarks on Steenrod homology*, Novikov Conjectures, Index Theorems and Rigidity,
  1995, doi:10.1017/cbo9780511629365.006.
* W. S. Massey, *Homology and Cohomology Theory*, Marcel Dekker, New York, 1978.
-/

public section

namespace PaperLib.AlgebraicTopology

/-! ### Part 1: Closed-Pair Long Exact Sequences and Filtration Vanishing -/

section ClosedPairExact

variable {R : Type*} [Semiring R]

/-- Closed-pair long exact sequence condition for $\mathbb{Z}$-graded $R$-modules $H_*(A)$,
$H_*(X)$, $H_*(U)$ linked by closed inclusion `incl`, open restriction `res`, and connecting
boundary `bdry` of degree $-1$. -/
@[expose] def IsClosedPairExact {HA HX HU : ℤ → Type*}
    [∀ n, AddCommMonoid (HA n)] [∀ n, Module R (HA n)]
    [∀ n, AddCommMonoid (HX n)] [∀ n, Module R (HX n)]
    [∀ n, AddCommMonoid (HU n)] [∀ n, Module R (HU n)]
    (incl : ∀ n, HA n →ₗ[R] HX n)
    (res : ∀ n, HX n →ₗ[R] HU n)
    (bdry : ∀ n, HU n →ₗ[R] HA (n - 1)) : Prop :=
  ∀ n : ℤ, Function.Exact (incl n) (res n) ∧
    Function.Exact (res n) (bdry n) ∧
    Function.Exact (bdry n) (incl (n - 1))

lemma isClosedPairExact_iff {HA HX HU : ℤ → Type*}
    [∀ n, AddCommMonoid (HA n)] [∀ n, Module R (HA n)]
    [∀ n, AddCommMonoid (HX n)] [∀ n, Module R (HX n)]
    [∀ n, AddCommMonoid (HU n)] [∀ n, Module R (HU n)]
    (incl : ∀ n, HA n →ₗ[R] HX n)
    (res : ∀ n, HX n →ₗ[R] HU n)
    (bdry : ∀ n, HU n →ₗ[R] HA (n - 1)) :
    IsClosedPairExact incl res bdry ↔
      ∀ n : ℤ, Function.Exact (incl n) (res n) ∧
        Function.Exact (res n) (bdry n) ∧
        Function.Exact (bdry n) (incl (n - 1)) :=
  Iff.rfl

namespace IsClosedPairExact

section Monoid

variable {HA HX HU : ℤ → Type*}
variable [∀ n, AddCommMonoid (HA n)] [∀ n, Module R (HA n)]
  [∀ n, AddCommMonoid (HX n)] [∀ n, Module R (HX n)]
  [∀ n, AddCommMonoid (HU n)] [∀ n, Module R (HU n)]
variable {incl : ∀ n, HA n →ₗ[R] HX n} {res : ∀ n, HX n →ₗ[R] HU n}
  {bdry : ∀ n, HU n →ₗ[R] HA (n - 1)}

/-- Exactness at $H_n(X)$ implies $\mathrm{res}_n \circ \mathrm{incl}_n = 0$. -/
lemma res_comp_incl_eq_zero (h : IsClosedPairExact incl res bdry) (n : ℤ) :
    (res n).comp (incl n) = 0 :=
  (h n).1.linearMap_comp_eq_zero

/-- Exactness at $H_n(U)$ implies $\partial_n \circ \mathrm{res}_n = 0$. -/
lemma bdry_comp_res_eq_zero (h : IsClosedPairExact incl res bdry) (n : ℤ) :
    (bdry n).comp (res n) = 0 :=
  (h n).2.1.linearMap_comp_eq_zero

/-- Exactness at $H_{n-1}(A)$ implies $\mathrm{incl}_{n-1} \circ \partial_n = 0$. -/
lemma incl_comp_bdry_eq_zero (h : IsClosedPairExact incl res bdry) (n : ℤ) :
    (incl (n - 1)).comp (bdry n) = 0 :=
  (h n).2.2.linearMap_comp_eq_zero

/-- If $H_{n-1}(A)$ is subsingleton, then the open restriction $\mathrm{res}_n$ is surjective. -/
theorem surjective_res_of_subsingleton (h : IsClosedPairExact incl res bdry) (n : ℤ)
    [Subsingleton (HA (n - 1))] : Function.Surjective (res n) :=
  surjective_of_exact_of_subsingleton (h n).2.1

/-- Manifold-with-boundary null-homology: if $\partial_n(\mu_U) = \mu_A$ in a closed-pair exact
sequence, then $\mathrm{incl}_{n-1}(\mu_A) = 0$ in $H_{n-1}(X)$. -/
theorem incl_fundamental_bdry_eq_zero (h : IsClosedPairExact incl res bdry) {n : ℤ}
    {μU : HU n} {μA : HA (n - 1)} (hbdry : bdry n μU = μA) :
    incl (n - 1) μA = 0 := by
  rw [← hbdry]
  exact (h n).2.2.apply_apply_eq_zero μU

end Monoid

section Group

variable {HA HX HU : ℤ → Type*}
variable [∀ n, AddCommMonoid (HA n)] [∀ n, Module R (HA n)]
  [∀ n, AddCommGroup (HX n)] [∀ n, Module R (HX n)]
  [∀ n, AddCommGroup (HU n)] [∀ n, Module R (HU n)]
variable {incl : ∀ n, HA n →ₗ[R] HX n} {res : ∀ n, HX n →ₗ[R] HU n}
  {bdry : ∀ n, HU n →ₗ[R] HA (n - 1)}

/-- If $H_n(A)$ is subsingleton, then the open restriction $\mathrm{res}_n$ is injective. -/
theorem injective_res_of_subsingleton (h : IsClosedPairExact incl res bdry) (n : ℤ)
    [Subsingleton (HA n)] : Function.Injective (res n) :=
  injective_of_exact_of_subsingleton (h n).1

/-- Open-complement excision isomorphism when $H_n(A)$ and $H_{n-1}(A)$ are subsingleton. -/
noncomputable def resLinearEquivOfSubsingleton (h : IsClosedPairExact incl res bdry) (n : ℤ)
    [Subsingleton (HA n)] [Subsingleton (HA (n - 1))] : HX n ≃ₗ[R] HU n :=
  linearEquivOfExactSubsingleton (res n) (h n).1 (h n).2.1

@[simp, grind =]
lemma resLinearEquivOfSubsingleton_apply (h : IsClosedPairExact incl res bdry) (n : ℤ)
    [Subsingleton (HA n)] [Subsingleton (HA (n - 1))] (x : HX n) :
    h.resLinearEquivOfSubsingleton n x = res n x :=
  linearEquivOfExactSubsingleton_apply (res n) (h n).1 (h n).2.1 x

/-- Open-complement excision isomorphism when $\mathrm{incl}_n = 0$ and $\partial_n = 0$. -/
noncomputable def resLinearEquivOfZero (h : IsClosedPairExact incl res bdry) (n : ℤ)
    (hincl : incl n = 0) (hbdry : bdry n = 0) : HX n ≃ₗ[R] HU n :=
  linearEquivOfExactZero (res n) (h n).1 (h n).2.1 hincl hbdry

@[simp, grind =]
lemma resLinearEquivOfZero_apply (h : IsClosedPairExact incl res bdry) (n : ℤ)
    (hincl : incl n = 0) (hbdry : bdry n = 0) (x : HX n) :
    h.resLinearEquivOfZero n hincl hbdry x = res n x :=
  linearEquivOfExactZero_apply (res n) (h n).1 (h n).2.1 hincl hbdry x

end Group

end IsClosedPairExact

/-- Downward closed-filtration vanishing induction across all filtration stages `k : Fin (m + 1)`:
if `HT (Fin.last m) n` and every complementary open stratum `HOpen k n` are subsingleton for
`n > d₀`, and each step `(T_{k+1}, T_k, U_k)` satisfies
`PaperLib.AlgebraicTopology.IsClosedPairExact`, then `HT k n` is subsingleton for every `k` and
every `n > d₀`. -/
theorem subsingleton_closedFiltration_of_step {m : ℕ}
    {HT : Fin (m + 1) → ℤ → Type*} {HOpen : Fin m → ℤ → Type*}
    [∀ k n, AddCommMonoid (HT k n)] [∀ k n, Module R (HT k n)]
    [∀ k n, AddCommMonoid (HOpen k n)] [∀ k n, Module R (HOpen k n)]
    (incl : ∀ (k : Fin m) (n : ℤ), HT k.succ n →ₗ[R] HT k.castSucc n)
    (res : ∀ (k : Fin m) (n : ℤ), HT k.castSucc n →ₗ[R] HOpen k n)
    (bdry : ∀ (k : Fin m) (n : ℤ), HOpen k n →ₗ[R] HT k.succ (n - 1))
    (hexact : ∀ k : Fin m, IsClosedPairExact (incl k) (res k) (bdry k))
    {d₀ : ℤ}
    (htop : ∀ n : ℤ, d₀ < n → Subsingleton (HT (Fin.last m) n))
    (hopen : ∀ (k : Fin m) (n : ℤ), d₀ < n → Subsingleton (HOpen k n))
    (k : Fin (m + 1)) {n : ℤ} (hn : d₀ < n) :
    Subsingleton (HT k n) := by
  induction k using Fin.reverseInduction with
  | last => exact htop n hn
  | cast k ih =>
      have := ih
      have := hopen k n hn
      exact subsingleton_of_exact_of_flanking_subsingleton ((hexact k n).1)

/-- Downward closed-filtration vanishing at the initial stage `0 : Fin (m + 1)` above degree `d₀`.
-/
theorem subsingleton_closedFiltration_zero {m : ℕ}
    {HT : Fin (m + 1) → ℤ → Type*} {HOpen : Fin m → ℤ → Type*}
    [∀ k n, AddCommMonoid (HT k n)] [∀ k n, Module R (HT k n)]
    [∀ k n, AddCommMonoid (HOpen k n)] [∀ k n, Module R (HOpen k n)]
    (incl : ∀ (k : Fin m) (n : ℤ), HT k.succ n →ₗ[R] HT k.castSucc n)
    (res : ∀ (k : Fin m) (n : ℤ), HT k.castSucc n →ₗ[R] HOpen k n)
    (bdry : ∀ (k : Fin m) (n : ℤ), HOpen k n →ₗ[R] HT k.succ (n - 1))
    (hexact : ∀ k : Fin m, IsClosedPairExact (incl k) (res k) (bdry k))
    {d₀ : ℤ}
    (htop : ∀ n : ℤ, d₀ < n → Subsingleton (HT (Fin.last m) n))
    (hopen : ∀ (k : Fin m) (n : ℤ), d₀ < n → Subsingleton (HOpen k n))
    {n : ℤ} (hn : d₀ < n) :
    Subsingleton (HT 0 n) :=
  subsingleton_closedFiltration_of_step incl res bdry hexact htop hopen 0 hn

end ClosedPairExact

/-! ### Part 2: Disjoint Open Union Products and Component Inclusions -/

section DisjointOpenProduct

variable {R α HX : Type*} [Semiring R] [AddCommMonoid HX] [Module R HX]
variable {HU : α → Type*} [∀ a, AddCommMonoid (HU a)] [∀ a, Module R (HU a)]

/-- Inclusion $H(U_a) \to_R H(X)$ of a disjoint open component associated to a product
decomposition $e : H(X) \simeq_R \prod_a H(U_a)$. -/
noncomputable def openComponentIncl (e : HX ≃ₗ[R] ∀ a, HU a) (a : α) :
    HU a →ₗ[R] HX :=
  have := Classical.decEq α
  (e.symm : (∀ b, HU b) →ₗ[R] HX).comp (LinearMap.single R HU a)

lemma openComponentIncl_def [DecidableEq α] (e : HX ≃ₗ[R] ∀ a, HU a) (a : α) :
    openComponentIncl e a = (e.symm : (∀ b, HU b) →ₗ[R] HX).comp (LinearMap.single R HU a) := by
  unfold openComponentIncl
  congr!

@[simp, grind =]
lemma apply_openComponentIncl_same (e : HX ≃ₗ[R] ∀ a, HU a) (a : α) (u : HU a) :
    e (openComponentIncl e a u) a = u := by
  classical
  rw [openComponentIncl_def]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    LinearMap.single_apply, Pi.single_eq_same]

@[simp]
lemma apply_openComponentIncl_of_ne (e : HX ≃ₗ[R] ∀ a, HU a) {a b : α} (hab : b ≠ a) (u : HU a) :
    e (openComponentIncl e a u) b = 0 := by
  classical
  rw [openComponentIncl_def]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    LinearMap.single_apply, Pi.single_eq_of_ne hab]

/-- Left-inverse law $\rho_a \circ \iota_a = \mathrm{id}$ for open-component restriction and
inclusion. -/
lemma proj_comp_openComponentIncl_same (e : HX ≃ₗ[R] ∀ a, HU a) (a : α) :
    ((LinearMap.proj a).comp (e : HX →ₗ[R] ∀ b, HU b)).comp (openComponentIncl e a) =
      LinearMap.id := by
  ext u
  exact apply_openComponentIncl_same e a u

/-- Orthogonality $\rho_b \circ \iota_a = 0$ for distinct disjoint open components $b \neq a$. -/
lemma proj_comp_openComponentIncl_of_ne (e : HX ≃ₗ[R] ∀ a, HU a) {a b : α} (hab : b ≠ a) :
    ((LinearMap.proj b).comp (e : HX →ₗ[R] ∀ c, HU c)).comp (openComponentIncl e a) = 0 := by
  ext u
  exact apply_openComponentIncl_of_ne e hab u

/-- Every open-component inclusion `PaperLib.AlgebraicTopology.openComponentIncl e a` is
injective. -/
theorem injective_openComponentIncl (e : HX ≃ₗ[R] ∀ a, HU a) (a : α) :
    Function.Injective (openComponentIncl e a) := by
  intro u₁ u₂ hu
  have h := congrArg (fun x ↦ e x a) hu
  simpa only [apply_openComponentIncl_same] using h

/-- Reconstruction of any homology class $x \in H(X)$ from its family of open restrictions. -/
theorem eq_symm_of_openRestriction (e : HX ≃ₗ[R] ∀ a, HU a)
    (res : ∀ a, HX →ₗ[R] HU a) (hres : ∀ a x, res a x = e x a) (x : HX) :
    x = e.symm (fun a ↦ res a x) := by
  have hfun : (fun a ↦ res a x) = e x := funext fun a ↦ hres a x
  rw [hfun, e.symm_apply_apply]

end DisjointOpenProduct

/-! ### Part 3: Milnor `lim¹` Continuity and UCT Kronecker Pairing -/

section MilnorAndUCT

/-- Milnor $\mathrm{lim}^1$ continuity isomorphism: if
$0 \to L^1 \to H(Y) \xrightarrow{\mathrm{toLim}} \varprojlim_i H(Y_i) \to 0$ is short exact over a
semiring $R$ and $L^1$ is subsingleton, then `toLim` induces
$H(Y) \simeq_R \varprojlim_i H(Y_i)$. -/
noncomputable def milnorLimLinearEquivOfSubsingleton
    {R I L₁ HY : Type*} [Semiring R] [Preorder I]
    [AddCommMonoid L₁] [Module R L₁] [Subsingleton L₁]
    [AddCommGroup HY] [Module R HY]
    {M : I → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {π : ∀ ⦃i j : I⦄, i ≤ j → M j →ₗ[R] M i}
    {limOneIncl : L₁ →ₗ[R] HY} {toLim : HY →ₗ[R] InverseLimit π}
    (h : IsShortExact limOneIncl toLim) :
    HY ≃ₗ[R] InverseLimit π :=
  LinearEquiv.ofBijective toLim ⟨fun y₁ y₂ hy ↦ by
    have h0 : toLim (y₁ - y₂) = 0 := inverseLimit_ext fun i ↦ by
      have hadd := congrArg (inverseLimitProj π i) (map_add toLim (y₁ - y₂) y₂)
      rw [sub_add_cancel, hy, map_add] at hadd
      rw [map_zero]
      exact add_right_cancel (hadd.symm.trans (zero_add _).symm)
    obtain ⟨l, hl⟩ := (h.2.1 (y₁ - y₂)).mp h0
    rw [Subsingleton.elim l 0, map_zero] at hl
    exact sub_eq_zero.mp hl.symm, h.2.2⟩

@[simp, grind =]
lemma milnorLimLinearEquivOfSubsingleton_apply
    {R I L₁ HY : Type*} [Semiring R] [Preorder I]
    [AddCommMonoid L₁] [Module R L₁] [Subsingleton L₁]
    [AddCommGroup HY] [Module R HY]
    {M : I → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {π : ∀ ⦃i j : I⦄, i ≤ j → M j →ₗ[R] M i}
    {limOneIncl : L₁ →ₗ[R] HY} {toLim : HY →ₗ[R] InverseLimit π}
    (h : IsShortExact limOneIncl toLim) (y : HY) :
    milnorLimLinearEquivOfSubsingleton h y = toLim y := by
  rfl

/-- Kronecker evaluation $\langle c, \alpha \rangle \in G$ associated to a UCT map
`toCohomDual : Hd →ₗ[R] (Cohd →ₗ[R] G)`. -/
def kroneckerEval {R Hd Cohd G : Type*} [Semiring R]
    [AddCommMonoid Hd] [Module R Hd] [AddCommMonoid Cohd] [Module R Cohd]
    [AddCommMonoid G] [Module R G] [SMulCommClass R R G]
    (toCohomDual : Hd →ₗ[R] (Cohd →ₗ[R] G)) (c : Hd) (α : Cohd) : G :=
  toCohomDual c α

lemma kroneckerEval_def {R Hd Cohd G : Type*} [Semiring R]
    [AddCommMonoid Hd] [Module R Hd] [AddCommMonoid Cohd] [Module R Cohd]
    [AddCommMonoid G] [Module R G] [SMulCommClass R R G]
    (toCohomDual : Hd →ₗ[R] (Cohd →ₗ[R] G)) (c : Hd) (α : Cohd) :
    kroneckerEval toCohomDual c α = toCohomDual c α := by
  rfl

@[simp, grind =]
lemma kroneckerEval_add_left {R Hd Cohd G : Type*} [Semiring R]
    [AddCommMonoid Hd] [Module R Hd] [AddCommMonoid Cohd] [Module R Cohd]
    [AddCommMonoid G] [Module R G] [SMulCommClass R R G]
    (toCohomDual : Hd →ₗ[R] (Cohd →ₗ[R] G)) (c₁ c₂ : Hd) (α : Cohd) :
    kroneckerEval toCohomDual (c₁ + c₂) α =
      kroneckerEval toCohomDual c₁ α + kroneckerEval toCohomDual c₂ α := by
  simp only [kroneckerEval_def, map_add, LinearMap.add_apply]

@[simp, grind =]
lemma kroneckerEval_add_right {R Hd Cohd G : Type*} [Semiring R]
    [AddCommMonoid Hd] [Module R Hd] [AddCommMonoid Cohd] [Module R Cohd]
    [AddCommMonoid G] [Module R G] [SMulCommClass R R G]
    (toCohomDual : Hd →ₗ[R] (Cohd →ₗ[R] G)) (c : Hd) (α₁ α₂ : Cohd) :
    kroneckerEval toCohomDual c (α₁ + α₂) =
      kroneckerEval toCohomDual c α₁ + kroneckerEval toCohomDual c α₂ := by
  simp only [kroneckerEval_def, map_add]

@[simp, grind =]
lemma kroneckerEval_zero_left {R Hd Cohd G : Type*} [Semiring R]
    [AddCommMonoid Hd] [Module R Hd] [AddCommMonoid Cohd] [Module R Cohd]
    [AddCommMonoid G] [Module R G] [SMulCommClass R R G]
    (toCohomDual : Hd →ₗ[R] (Cohd →ₗ[R] G)) (α : Cohd) :
    kroneckerEval toCohomDual 0 α = 0 := by
  simp only [kroneckerEval_def, map_zero, LinearMap.zero_apply]

/-- Classes in the $\mathrm{Ext}$ kernel of a Universal Coefficient short exact sequence pair to
zero against all cohomology classes. -/
theorem kroneckerEval_extIncl_eq_zero {R ExtGroup Hd Cohd G : Type*} [Semiring R]
    [AddCommMonoid ExtGroup] [Module R ExtGroup]
    [AddCommMonoid Hd] [Module R Hd] [AddCommMonoid Cohd] [Module R Cohd]
    [AddCommMonoid G] [Module R G] [SMulCommClass R R G]
    {extIncl : ExtGroup →ₗ[R] Hd} {toCohomDual : Hd →ₗ[R] (Cohd →ₗ[R] G)}
    (h : IsShortExact extIncl toCohomDual) (e : ExtGroup) (α : Cohd) :
    kroneckerEval toCohomDual (extIncl e) α = 0 := by
  rw [kroneckerEval_def, h.2.1.apply_apply_eq_zero e, LinearMap.zero_apply]

/-- Universal Coefficient duality isomorphism $H_d \simeq_R \mathrm{Hom}_R(H^d, G)$ when the
$\mathrm{Ext}$ kernel is subsingleton. -/
noncomputable def uctLinearEquivOfSubsingleton {R ExtGroup Hd Cohd G : Type*} [Semiring R]
    [AddCommMonoid ExtGroup] [Module R ExtGroup] [Subsingleton ExtGroup]
    [AddCommGroup Hd] [Module R Hd] [AddCommMonoid Cohd] [Module R Cohd]
    [AddCommGroup G] [Module R G] [SMulCommClass R R G]
    {extIncl : ExtGroup →ₗ[R] Hd} {toCohomDual : Hd →ₗ[R] (Cohd →ₗ[R] G)}
    (h : IsShortExact extIncl toCohomDual) :
    Hd ≃ₗ[R] (Cohd →ₗ[R] G) :=
  h.linearEquivOfSubsingletonLeft

@[simp, grind =]
lemma uctLinearEquivOfSubsingleton_apply {R ExtGroup Hd Cohd G : Type*} [Semiring R]
    [AddCommMonoid ExtGroup] [Module R ExtGroup] [Subsingleton ExtGroup]
    [AddCommGroup Hd] [Module R Hd] [AddCommMonoid Cohd] [Module R Cohd]
    [AddCommGroup G] [Module R G] [SMulCommClass R R G]
    {extIncl : ExtGroup →ₗ[R] Hd} {toCohomDual : Hd →ₗ[R] (Cohd →ₗ[R] G)}
    (h : IsShortExact extIncl toCohomDual) (c : Hd) :
    uctLinearEquivOfSubsingleton h c = toCohomDual c :=
  h.linearEquivOfSubsingletonLeft_apply c

end MilnorAndUCT

/-! ### Part 4: Oriented Manifold Fundamental Classes, Coverings, and Boundaries -/

section ManifoldFundamentalClass

variable {R : Type*} [Semiring R]

/-- Componentwise open-submanifold fundamental-class restriction: if ball restrictions
$\rho_{M, a} : H(M_a) \simeq_R R$ and $\rho_{U, b} : H(U_b) \simeq_R R$ normalize the component
fundamental classes to $1 \in R$ and satisfy $\rho_{U, b} \circ \mathrm{resComp}_b =
\rho_{M, \mathrm{compOf}(b)}$, then $\mathrm{resComp}_b([M_{\mathrm{compOf}(b)}]) = [U_b]$. -/
theorem resComp_fundamental_eq {α β : Type*}
    {HMComp : α → Type*} {HUComp : β → Type*}
    [∀ a, AddCommMonoid (HMComp a)] [∀ a, Module R (HMComp a)]
    [∀ b, AddCommMonoid (HUComp b)] [∀ b, Module R (HUComp b)]
    (compOf : β → α)
    (ρM : ∀ a, HMComp a ≃ₗ[R] R) (μM : ∀ a, HMComp a) (hμM : ∀ a, ρM a (μM a) = 1)
    (ρU : ∀ b, HUComp b ≃ₗ[R] R) (μU : ∀ b, HUComp b) (hμU : ∀ b, ρU b (μU b) = 1)
    (resComp : ∀ b, HMComp (compOf b) →ₗ[R] HUComp b)
    (hcomm : ∀ b, (ρU b : HUComp b →ₗ[R] R).comp (resComp b) =
      (ρM (compOf b) : HMComp (compOf b) →ₗ[R] R))
    (b : β) :
    resComp b (μM (compOf b)) = μU b := by
  apply (ρU b).injective
  have hc := DFunLike.congr_fun (hcomm b) (μM (compOf b))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hc
  rw [hc, hμM (compOf b), hμU b]

/-- Global open-submanifold restriction of fundamental classes $\rho_{M, U}([M]) = [U]$ across
arbitrary product decompositions into connected components. -/
theorem openSubmanifold_res_fundamental_eq {α β HM HU : Type*}
    [AddCommMonoid HM] [Module R HM] [AddCommMonoid HU] [Module R HU]
    {HMComp : α → Type*} {HUComp : β → Type*}
    [∀ a, AddCommMonoid (HMComp a)] [∀ a, Module R (HMComp a)]
    [∀ b, AddCommMonoid (HUComp b)] [∀ b, Module R (HUComp b)]
    (eM : HM ≃ₗ[R] ∀ a, HMComp a) (eU : HU ≃ₗ[R] ∀ b, HUComp b)
    (compOf : β → α)
    (ρM : ∀ a, HMComp a ≃ₗ[R] R) (μM : ∀ a, HMComp a) (hμM : ∀ a, ρM a (μM a) = 1)
    (ρU : ∀ b, HUComp b ≃ₗ[R] R) (μU : ∀ b, HUComp b) (hμU : ∀ b, ρU b (μU b) = 1)
    (resComp : ∀ b, HMComp (compOf b) →ₗ[R] HUComp b)
    (hcomm : ∀ b, (ρU b : HUComp b →ₗ[R] R).comp (resComp b) =
      (ρM (compOf b) : HMComp (compOf b) →ₗ[R] R))
    (resGlobal : HM →ₗ[R] HU)
    (hglobal : ∀ (x : HM) (b : β), eU (resGlobal x) b = resComp b (eM x (compOf b))) :
    resGlobal (eM.symm μM) = eU.symm μU := by
  apply eU.injective
  ext b
  rw [hglobal (eM.symm μM) b, eM.apply_symm_apply, eU.apply_symm_apply]
  exact resComp_fundamental_eq compOf ρM μM hμM ρU μU hμU resComp hcomm b

/-- The $R$-linear coordinate sum $(R^k) \to_R R$, $v \mapsto \sum_{j : \mathrm{Fin}\, k} v_j$. -/
def finSumLinearMap (k : ℕ) : (Fin k → R) →ₗ[R] R where
  toFun v := ∑ j : Fin k, v j
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]

lemma finSumLinearMap_def (k : ℕ) (v : Fin k → R) :
    finSumLinearMap (R := R) k v = ∑ j : Fin k, v j := by
  rfl

@[simp, grind =]
lemma finSumLinearMap_apply (k : ℕ) (v : Fin k → R) :
    finSumLinearMap (R := R) k v = ∑ j : Fin k, v j := by
  rfl

/-- Degree-$k$ covering pushforward formula $f_*([\widetilde{N}]) = k \cdot [N]$ from the local
ball restriction diagram. -/
theorem covering_pushforward_eq_nsmul {HTilde HN : Type*}
    [AddCommMonoid HTilde] [Module R HTilde] [AddCommMonoid HN] [Module R HN]
    (k : ℕ) (fPush : HTilde →ₗ[R] HN)
    (ρTilde : HTilde →ₗ[R] Fin k → R) (ρN : HN ≃ₗ[R] R)
    (μTilde : HTilde) (μN : HN)
    (hμTilde : ρTilde μTilde = fun _ ↦ 1) (hμN : ρN μN = 1)
    (hcomm : (ρN : HN →ₗ[R] R).comp fPush = (finSumLinearMap k).comp ρTilde) :
    fPush μTilde = k • μN := by
  apply ρN.injective
  have hc := DFunLike.congr_fun hcomm μTilde
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, finSumLinearMap_apply, hμTilde,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hc
  rw [hc, map_nsmul, hμN]

/-- General weighted multi-component covering pushforward formula
$f_*([\widetilde{N}]) = \sum_{b} \mathrm{deg}(b) \cdot
\iota_{\mathrm{compOf}(b)}([N_{\mathrm{compOf}(b)}])$. -/
theorem covering_pushforward_eq_weighted_sum {α β HTilde HN : Type*} [DecidableEq α] [Fintype β]
    [AddCommMonoid HTilde] [Module R HTilde] [AddCommMonoid HN] [Module R HN]
    {HNComp : α → Type*} [∀ a, AddCommMonoid (HNComp a)] [∀ a, Module R (HNComp a)]
    (eN : HN ≃ₗ[R] ∀ a, HNComp a) (compOf : β → α) (deg : β → R)
    (fPush : HTilde →ₗ[R] HN) (μTilde : HTilde) (μN : ∀ a, HNComp a)
    (hcoord : ∀ a : α,
      eN (fPush μTilde) a = (∑ b ∈ Finset.univ.filter (fun b ↦ compOf b = a), deg b) • μN a) :
    fPush μTilde = ∑ b : β, deg b • openComponentIncl eN (compOf b) (μN (compOf b)) := by
  apply eN.injective
  ext a
  rw [hcoord a, map_sum, Finset.sum_apply, Finset.sum_smul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smul, Pi.smul_apply]
  by_cases hba : compOf b = a
  · subst hba
    simp only [↓reduceIte, apply_openComponentIncl_same]
  · have hne : a ≠ compOf b := Ne.symm hba
    simp only [hba, ↓reduceIte, apply_openComponentIncl_of_ne eN hne, smul_zero]

end ManifoldFundamentalClass

/-! ### Part 5: Continuous Homology, Dual Čech Continuity, and Spanier Comparison -/

section ContinuousHomology

/-- The $G$-valued linear dual homology module $\mathrm{Hom}_R(\mathrm{Coh}, G)$ associated to a
cohomology $R$-module `Coh`. -/
abbrev DualCohomology {R : Type*} (Coh G : Type*) [Semiring R]
    [AddCommMonoid Coh] [Module R Coh] [AddCommMonoid G] [Module R G] :
    Type _ :=
  Coh →ₗ[R] G

/-- Contravariant-to-covariant pushforward on `PaperLib.AlgebraicTopology.DualCohomology`
induced by a cohomology pullback `fPull : CohY →ₗ[R] CohX`. -/
def dualCohomologyMap {R CohX CohY G : Type*} [Semiring R]
    [AddCommMonoid CohX] [Module R CohX] [AddCommMonoid CohY] [Module R CohY]
    [AddCommMonoid G] [Module R G] [SMulCommClass R R G]
    (fPull : CohY →ₗ[R] CohX) :
    DualCohomology (R := R) CohX G →ₗ[R] DualCohomology (R := R) CohY G where
  toFun φ := φ.comp fPull
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

lemma dualCohomologyMap_def {R CohX CohY G : Type*} [Semiring R]
    [AddCommMonoid CohX] [Module R CohX] [AddCommMonoid CohY] [Module R CohY]
    [AddCommMonoid G] [Module R G] [SMulCommClass R R G]
    (fPull : CohY →ₗ[R] CohX) (φ : DualCohomology (R := R) CohX G) :
    dualCohomologyMap fPull φ = φ.comp fPull := by
  rfl

@[simp, grind =]
lemma dualCohomologyMap_apply {R CohX CohY G : Type*} [Semiring R]
    [AddCommMonoid CohX] [Module R CohX] [AddCommMonoid CohY] [Module R CohY]
    [AddCommMonoid G] [Module R G] [SMulCommClass R R G]
    (fPull : CohY →ₗ[R] CohX) (φ : DualCohomology (R := R) CohX G) (α : CohY) :
    dualCohomologyMap fPull φ α = φ (fPull α) := by
  rfl

@[simp]
lemma dualCohomologyMap_id (R Coh G : Type*) [Semiring R]
    [AddCommMonoid Coh] [Module R Coh] [AddCommMonoid G] [Module R G] [SMulCommClass R R G] :
    dualCohomologyMap (LinearMap.id : Coh →ₗ[R] Coh) =
      (LinearMap.id : DualCohomology (R := R) Coh G →ₗ[R] DualCohomology (R := R) Coh G) := by
  ext φ α
  rfl

lemma dualCohomologyMap_comp {R CohX CohY CohZ G : Type*} [Semiring R]
    [AddCommMonoid CohX] [Module R CohX] [AddCommMonoid CohY] [Module R CohY]
    [AddCommMonoid CohZ] [Module R CohZ]
    [AddCommMonoid G] [Module R G] [SMulCommClass R R G]
    (fPull : CohY →ₗ[R] CohX) (gPull : CohZ →ₗ[R] CohY) :
    dualCohomologyMap (G := G) (fPull.comp gPull) =
      (dualCohomologyMap gPull).comp (dualCohomologyMap fPull) := by
  ext φ α
  rfl

/-- Dual Čech Continuity isomorphism via Rotman's Hom–colimit duality: if Čech cohomology
`colimMap : ∀ i, Coh i →ₗ[R] CohY` satisfies `PaperLib.AlgebraicTopology.IsDirectColimitOn` with
respect to $G$, then
`DualCohomology (R := R) CohY G ≃ₗ[R] InverseLimit (dualTransition ι G)`. -/
noncomputable def dualCechContinuityLinearEquiv {R I CohY G : Type*} [Semiring R] [Preorder I]
    {Coh : I → Type*} [∀ i, AddCommMonoid (Coh i)] [∀ i, Module R (Coh i)]
    [AddCommMonoid CohY] [Module R CohY]
    [AddCommMonoid G] [Module R G] [SMulCommClass R R G]
    {ι : ∀ ⦃i j : I⦄, i ≤ j → Coh i →ₗ[R] Coh j}
    {colimMap : ∀ i, Coh i →ₗ[R] CohY}
    (hC : IsDirectColimitOn ι colimMap G) :
    DualCohomology (R := R) CohY G ≃ₗ[R] InverseLimit (dualTransition ι G) :=
  hC.homLinearEquivInverseLimit

lemma dualCechContinuityLinearEquiv_proj {R I CohY G : Type*} [Semiring R] [Preorder I]
    {Coh : I → Type*} [∀ i, AddCommMonoid (Coh i)] [∀ i, Module R (Coh i)]
    [AddCommMonoid CohY] [Module R CohY]
    [AddCommMonoid G] [Module R G] [SMulCommClass R R G]
    {ι : ∀ ⦃i j : I⦄, i ≤ j → Coh i →ₗ[R] Coh j}
    {colimMap : ∀ i, Coh i →ₗ[R] CohY}
    (hC : IsDirectColimitOn ι colimMap G) (φ : DualCohomology (R := R) CohY G) (i : I) :
    inverseLimitProj (dualTransition ι G) i (dualCechContinuityLinearEquiv hC φ) =
      dualCohomologyMap (colimMap i) φ := by
  rw [dualCechContinuityLinearEquiv, inverseLimitProj_apply,
    IsDirectColimitOn.homLinearEquivInverseLimit_apply, dualCohomologyMap_def]

/-- Unique extension of any compatible inverse-system family of dual Čech classes to a class in
`PaperLib.AlgebraicTopology.DualCohomology (R := R) CohY G`. -/
theorem existsUnique_dualCohomology_of_compatible {R I CohY G : Type*} [Semiring R] [Preorder I]
    {Coh : I → Type*} [∀ i, AddCommMonoid (Coh i)] [∀ i, Module R (Coh i)]
    [AddCommMonoid CohY] [Module R CohY]
    [AddCommMonoid G] [Module R G] [SMulCommClass R R G]
    {ι : ∀ ⦃i j : I⦄, i ≤ j → Coh i →ₗ[R] Coh j}
    {colimMap : ∀ i, Coh i →ₗ[R] CohY}
    (hC : IsDirectColimitOn ι colimMap G)
    (f : ∀ i, DualCohomology (R := R) (Coh i) G)
    (hf : ∀ ⦃i j : I⦄ (h : i ≤ j), dualCohomologyMap (ι h) (f j) = f i) :
    ∃! φ : DualCohomology (R := R) CohY G, ∀ i, dualCohomologyMap (colimMap i) φ = f i :=
  hC.2 f hf

/-- Enumeration of the three standard continuous homology choices for relative fundamental classes:
integral Čech homology, dual integral Čech cohomology, and rational Čech homology. -/
inductive VfcHomologyKind : Type
  /-- Integral Čech homology $\check{H}_*(-; \mathbb{Z})$. -/
  | cechInt
  /-- Dual integral Čech cohomology
  $\mathrm{Hom}_{\mathbb{Z}}(\check{H}^*(-; \mathbb{Z}), \mathbb{Z})$. -/
  | dualCechInt
  /-- Rational Čech homology $\check{H}_*(-; \mathbb{Q})$. -/
  | cechRat
  deriving DecidableEq, Repr

/-- Continuity predicate for a homology module `HY` equipped with projections
`proj : ∀ i, HY →ₗ[R] H i` to an inverse system `(H_i, π)`: the projections commute with `π` and
induce a bijective map onto `PaperLib.AlgebraicTopology.InverseLimit π`. -/
@[expose] def IsContinuousHomology {R I HY : Type*} [Semiring R] [Preorder I]
    [AddCommMonoid HY] [Module R HY]
    {H : I → Type*} [∀ i, AddCommMonoid (H i)] [∀ i, Module R (H i)]
    (π : ∀ ⦃i j : I⦄, i ≤ j → H j →ₗ[R] H i)
    (proj : ∀ i, HY →ₗ[R] H i) : Prop :=
  ∃ hp : ∀ ⦃i j : I⦄ (h : i ≤ j), (π h).comp (proj j) = proj i,
    Function.Bijective (InverseLimit.lift π proj hp)

lemma isContinuousHomology_iff {R I HY : Type*} [Semiring R] [Preorder I]
    [AddCommMonoid HY] [Module R HY]
    {H : I → Type*} [∀ i, AddCommMonoid (H i)] [∀ i, Module R (H i)]
    (π : ∀ ⦃i j : I⦄, i ≤ j → H j →ₗ[R] H i)
    (proj : ∀ i, HY →ₗ[R] H i) :
    IsContinuousHomology π proj ↔
      ∃ hp : ∀ ⦃i j : I⦄ (h : i ≤ j), (π h).comp (proj j) = proj i,
        Function.Bijective (InverseLimit.lift π proj hp) :=
  Iff.rfl

/-- Dual Čech cohomology satisfies `PaperLib.AlgebraicTopology.IsContinuousHomology` whenever Čech
cohomology satisfies `PaperLib.AlgebraicTopology.IsDirectColimitOn`. -/
theorem isContinuousHomology_dualCohomology {R I CohY G : Type*} [Semiring R] [Preorder I]
    {Coh : I → Type*} [∀ i, AddCommMonoid (Coh i)] [∀ i, Module R (Coh i)]
    [AddCommMonoid CohY] [Module R CohY]
    [AddCommMonoid G] [Module R G] [SMulCommClass R R G]
    {ι : ∀ ⦃i j : I⦄, i ≤ j → Coh i →ₗ[R] Coh j}
    {colimMap : ∀ i, Coh i →ₗ[R] CohY}
    (hC : IsDirectColimitOn ι colimMap G) :
    IsContinuousHomology (dualTransition ι G)
      (fun i ↦ dualCohomologyMap (G := G) (colimMap i)) := by
  have hp : ∀ ⦃i j : I⦄ (h : i ≤ j),
      (dualTransition ι G h).comp (dualCohomologyMap (G := G) (colimMap j)) =
        dualCohomologyMap (G := G) (colimMap i) := by
    intro i j hij
    ext φ a
    exact DFunLike.congr_fun (congrArg φ.comp (hC.colimMap_comp_transition hij)) a
  refine ⟨hp, ?_⟩
  have heq : InverseLimit.lift (dualTransition ι G)
      (fun i ↦ dualCohomologyMap (G := G) (colimMap i)) hp =
      (dualCechContinuityLinearEquiv hC : _ →ₗ[R] _) := by
    refine LinearMap.ext fun φ ↦ inverseLimit_ext fun i ↦ ?_
    rw [LinearEquiv.coe_coe, inverseLimitProj_apply, InverseLimit.lift_val]
    exact (dualCechContinuityLinearEquiv_proj hC φ i).symm
  rw [heq]
  exact (dualCechContinuityLinearEquiv hC).bijective

/-- Natural transformations between inverse systems of homology modules commute with the canonical
cone lifts into `PaperLib.AlgebraicTopology.InverseLimit`. -/
theorem inverseLimit_lift_comp_natTrans {R I HY KY : Type*} [Semiring R] [Preorder I]
    [AddCommMonoid HY] [Module R HY] [AddCommMonoid KY] [Module R KY]
    {H K : I → Type*} [∀ i, AddCommMonoid (H i)] [∀ i, Module R (H i)]
    [∀ i, AddCommMonoid (K i)] [∀ i, Module R (K i)]
    {π : ∀ ⦃i j : I⦄, i ≤ j → H j →ₗ[R] H i}
    {σ : ∀ ⦃i j : I⦄, i ≤ j → K j →ₗ[R] K i}
    (p : ∀ i, HY →ₗ[R] H i) (hp : ∀ ⦃i j : I⦄ (h : i ≤ j), (π h).comp (p j) = p i)
    (q : ∀ i, KY →ₗ[R] K i) (hq : ∀ ⦃i j : I⦄ (h : i ≤ j), (σ h).comp (q j) = q i)
    (τY : HY →ₗ[R] KY) (τ : ∀ i, H i →ₗ[R] K i)
    (hτ : ∀ ⦃i j : I⦄ (h : i ≤ j), (τ i).comp (π h) = (σ h).comp (τ j))
    (hnat : ∀ i, (q i).comp τY = (τ i).comp (p i)) :
    (InverseLimit.lift σ q hq).comp τY =
      (InverseLimit.map τ hτ).comp (InverseLimit.lift π p hp) := by
  ext x i
  simp only [LinearMap.comp_apply, inverseLimitProj_apply, InverseLimit.lift_val,
    InverseLimit.map_val]
  exact DFunLike.congr_fun (hnat i) x

/-- Spanier Kronecker pullback–pushforward adjointness on
`PaperLib.AlgebraicTopology.DualCohomology`:
$\langle c, f^*(\alpha) \rangle = \langle f_*(c), \alpha \rangle$. -/
theorem dualCohomology_pullback_eq_pushforward {R CohX CohY G : Type*} [Semiring R]
    [AddCommMonoid CohX] [Module R CohX] [AddCommMonoid CohY] [Module R CohY]
    [AddCommMonoid G] [Module R G] [SMulCommClass R R G]
    (fPull : CohY →ₗ[R] CohX) (c : DualCohomology (R := R) CohX G) (α : CohY) :
    c (fPull α) = dualCohomologyMap fPull c α := by
  rfl

/-- General Spanier Kronecker pullback–pushforward identity
$\langle c, f^*(\alpha) \rangle_X = \langle f_*(c), \alpha \rangle_Y$ for natural UCT maps. -/
theorem kroneckerEval_pullback_eq_pushforward {R HX HY CohX CohY G : Type*} [Semiring R]
    [AddCommMonoid HX] [Module R HX] [AddCommMonoid HY] [Module R HY]
    [AddCommMonoid CohX] [Module R CohX] [AddCommMonoid CohY] [Module R CohY]
    [AddCommMonoid G] [Module R G] [SMulCommClass R R G]
    (κX : HX →ₗ[R] (CohX →ₗ[R] G)) (κY : HY →ₗ[R] (CohY →ₗ[R] G))
    (fPush : HX →ₗ[R] HY) (fPull : CohY →ₗ[R] CohX)
    (hnat : κY.comp fPush = (dualCohomologyMap fPull).comp κX)
    (c : HX) (α : CohY) :
    kroneckerEval κX c (fPull α) = kroneckerEval κY (fPush c) α := by
  have hc := DFunLike.congr_fun (DFunLike.congr_fun hnat c) α
  exact hc.symm

end ContinuousHomology

/-! ### Part 6: Domain-Authentic `[Nontrivial]` Witnesses -/

section Witnesses

/-- Nontrivial $\mathbb{Z}$-graded `ℤ`-submodule of `ℤ` concentrated in degree $0$ (where it is
$\top$, isomorphic to $\mathbb{Z}$) and equal to $\bot$ in all nonzero degrees. -/
@[expose] def degZeroInt (n : ℤ) : Submodule ℤ ℤ where
  carrier := { x : ℤ | n = 0 ∨ x = 0 }
  zero_mem' := Or.inr rfl
  add_mem' {a b} ha hb := by
    rcases ha with rfl | rfl
    · exact Or.inl rfl
    · rcases hb with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (add_zero 0)
  smul_mem' r {a} ha := by
    rcases ha with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (mul_zero r)

@[simp, grind =]
lemma mem_degZeroInt_iff (n : ℤ) (x : ℤ) :
    x ∈ degZeroInt n ↔ n = 0 ∨ x = 0 :=
  Iff.rfl

private lemma subsingleton_degZeroInt_of_ne {n : ℤ} (hn : n ≠ 0) :
    Subsingleton (degZeroInt n) :=
  ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext <| by
    rcases hx with rfl | rfl
    · exact absurd rfl hn
    · rcases hy with rfl | rfl
      · exact absurd rfl hn
      · rfl⟩

/-- Positive `[Nontrivial]` witness for `PaperLib.AlgebraicTopology.IsClosedPairExact` on
nontrivial `ℤ × ℤ` and `degZeroInt`: vanishing closed subspace `(⊥ : Submodule ℤ (ℤ × ℤ))` and
nontrivial `HX 0 = HU 0 = degZeroInt 0`. -/
theorem exists_nontrivial_isClosedPairExact_int :
    ∃ (incl : ∀ n, (⊥ : Submodule ℤ (ℤ × ℤ)) →ₗ[ℤ] degZeroInt n)
      (res : ∀ n, degZeroInt n →ₗ[ℤ] degZeroInt n)
      (bdry : ∀ n, degZeroInt n →ₗ[ℤ] (⊥ : Submodule ℤ (ℤ × ℤ))),
      IsClosedPairExact incl res bdry ∧ ∃ x : degZeroInt 0, res 0 x ≠ 0 := by
  refine ⟨fun _ ↦ 0, fun _ ↦ LinearMap.id, fun _ ↦ 0, fun n ↦ ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · exact (LinearMap.exact_zero_iff_injective _ _).mpr Function.injective_id
    · exact (LinearMap.exact_zero_iff_surjective _ _).mpr Function.surjective_id
    · intro u
      exact ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun _ ↦ rfl⟩
  · refine ⟨⟨1, Or.inl rfl⟩, ?_⟩
    intro h0
    have hval : (1 : ℤ) = 0 := congrArg Subtype.val h0
    omega

/-- Negative witness for `PaperLib.AlgebraicTopology.IsClosedPairExact`: when `res = 0` and
`incl = 0` on nontrivial `degZeroInt`, exactness fails in degree `0`. -/
theorem exists_not_isClosedPairExact_int :
    ∃ (incl : ∀ n, (⊥ : Submodule ℤ (ℤ × ℤ)) →ₗ[ℤ] degZeroInt n)
      (res : ∀ n, degZeroInt n →ₗ[ℤ] degZeroInt n)
      (bdry : ∀ n, degZeroInt n →ₗ[ℤ] (⊥ : Submodule ℤ (ℤ × ℤ))),
      ¬ IsClosedPairExact incl res bdry := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun h ↦ ?_⟩
  obtain ⟨_, hu⟩ := ((h 0).1 ⟨1, Or.inl rfl⟩).mp rfl
  have hval : (0 : ℤ) = 1 := congrArg Subtype.val hu
  omega

/-- Positive `[Nontrivial]` witness for
`PaperLib.AlgebraicTopology.subsingleton_closedFiltration_zero`: a 2-step filtration where `HT 0 0`
is nontrivial in degree `0`, while all stages vanish above degree `0`. -/
theorem subsingleton_closedFiltration_zero_degZeroInt {n : ℤ} (hn : 0 < n) :
    Subsingleton ((fun (_ : Fin 2) (m : ℤ) ↦ (degZeroInt m : Type)) 0 n) := by
  have hexact : ∀ _ : Fin 1,
      IsClosedPairExact (R := ℤ) (HA := fun m ↦ degZeroInt m) (HX := fun m ↦ degZeroInt m)
        (HU := fun _ ↦ (⊥ : Submodule ℤ ℤ)) (fun _ ↦ LinearMap.id) (fun _ ↦ 0) (fun _ ↦ 0) := by
    intro _ m
    refine ⟨(LinearMap.exact_zero_iff_surjective _ _).mpr Function.surjective_id, ?_, ?_⟩
    · intro u
      exact ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun _ ↦ rfl⟩
    · exact (LinearMap.exact_zero_iff_injective _ _).mpr Function.injective_id
  exact subsingleton_closedFiltration_zero (R := ℤ)
    (HT := fun (_ : Fin 2) m ↦ degZeroInt m) (HOpen := fun (_ : Fin 1) _ ↦ (⊥ : Submodule ℤ ℤ))
    (fun _ _ ↦ LinearMap.id) (fun _ _ ↦ 0) (fun _ _ ↦ 0) hexact
    (fun _ hm ↦ subsingleton_degZeroInt_of_ne (by omega))
    (fun _ _ _ ↦ inferInstance) hn

/-- Positive `[Nontrivial]` witness on `Bool → ℚ` for
`PaperLib.AlgebraicTopology.openSubmanifold_res_fundamental_eq` across a component swap. -/
theorem openSubmanifold_res_fundamental_eq_bool_rat :
    LinearMap.funLeft ℚ ℚ (!·) (fun _ ↦ 1) = (fun _ ↦ (1 : ℚ)) :=
  openSubmanifold_res_fundamental_eq (R := ℚ)
    (LinearEquiv.refl ℚ (Bool → ℚ))
    (LinearEquiv.refl ℚ (Bool → ℚ))
    (!·)
    (fun _ ↦ LinearEquiv.refl ℚ ℚ) (fun _ ↦ 1) (fun _ ↦ rfl)
    (fun _ ↦ LinearEquiv.refl ℚ ℚ) (fun _ ↦ 1) (fun _ ↦ rfl)
    (fun _ ↦ LinearMap.id) (fun _ ↦ rfl)
    (LinearMap.funLeft ℚ ℚ (!·))
    (fun _ _ ↦ rfl)

/-- Positive `[Nontrivial]` witness on `ℤ × ℤ` and `ℤ` for
`PaperLib.AlgebraicTopology.covering_pushforward_eq_nsmul` of degree `3`. -/
theorem covering_pushforward_eq_nsmul_int_three :
    (3 • LinearMap.fst ℤ ℤ ℤ : ℤ × ℤ →ₗ[ℤ] ℤ) (1, 0) = 3 • (1 : ℤ) :=
  covering_pushforward_eq_nsmul (R := ℤ) 3 (3 • LinearMap.fst ℤ ℤ ℤ)
    (LinearMap.pi fun _ : Fin 3 ↦ LinearMap.fst ℤ ℤ ℤ) (LinearEquiv.refl ℤ ℤ) (1, 0) 1 rfl rfl
    (by ext <;> simp [finSumLinearMap])

/-- Positive `[Nontrivial]` witness for `PaperLib.AlgebraicTopology.IsContinuousHomology` on
`DualCohomology (R := ℤ) ℤ ℤ` over `ℕ`. -/
theorem isContinuousHomology_dual_int :
    IsContinuousHomology
      (dualTransition (R := ℤ) (I := ℕ) (A := fun _ ↦ ℤ) (fun _ _ _ ↦ LinearMap.id) ℤ)
      (fun _ ↦ dualCohomologyMap (R := ℤ) (G := ℤ) (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) :=
  isContinuousHomology_dualCohomology isDirectColimitOn_const_int

/-- Negative `[Nontrivial]` witness for `PaperLib.AlgebraicTopology.IsContinuousHomology`: the
zero projection family on `DualCohomology (R := ℤ) ℤ ℤ` over `ℕ` fails injectivity of the cone
lift. -/
theorem not_isContinuousHomology_zero_dual_int :
    ¬ IsContinuousHomology
      (dualTransition (R := ℤ) (I := ℕ) (A := fun _ ↦ ℤ) (fun _ _ _ ↦ LinearMap.id) ℤ)
      (fun _ ↦
        (0 : DualCohomology (R := ℤ) ℤ ℤ →ₗ[ℤ] DualCohomology (R := ℤ) ℤ ℤ)) := by
  rintro ⟨hp, hbij⟩
  have h01 : (0 : DualCohomology (R := ℤ) ℤ ℤ) = LinearMap.id :=
    hbij.1 (inverseLimit_ext fun i ↦ by
      rw [inverseLimitProj_apply, InverseLimit.lift_val, inverseLimitProj_apply,
        InverseLimit.lift_val]
      simp only [LinearMap.zero_apply])
  have hval := DFunLike.congr_fun h01 (1 : ℤ)
  simp only [LinearMap.zero_apply, LinearMap.id_apply] at hval
  omega

end Witnesses

end PaperLib.AlgebraicTopology
