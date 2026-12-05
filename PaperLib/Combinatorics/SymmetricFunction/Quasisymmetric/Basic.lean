module

public import PaperLib.Combinatorics.SymmetricFunction.Quasisymmetric.Compositions
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.RingTheory.MvPowerSeries.Order
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Quasisymmetric Formal Power Series and Classical Bases

This module develops $\mathrm{QSym}(R) \subseteq R[[x_1, x_2, \dots]]$ over a commutative
semiring $R$, its degree-$n$ components $\mathrm{QSym}_n(R)$, the monomial and fundamental bases
$M_\alpha$, $M_{n, E}$, $F_{n, E}$, and $F_\alpha$, M\"obius inversion between them, and principal
specialization $\mathrm{ps}_m : \mathrm{QSym}(R) \to R$ ($f \mapsto f(1^m)$).

## Main declarations

- **Exponent-support compositions**: `PaperLib.Quasisymmetric.suppVals`,
  `PaperLib.Quasisymmetric.compOfFinsupp`, `PaperLib.Quasisymmetric.finsuppOfComp`,
  `PaperLib.Quasisymmetric.canonicalFinsupp`.
- **Bounded-degree & quasisymmetric series**: `PaperLib.MvPowerSeries.IsBoundedDegree`,
  `PaperLib.MvPowerSeries.IsQuasisymmetricSeries`,
  `PaperLib.MvPowerSeries.isQuasisymmetricSeries_iff_suppVals`, ring closure.
- **Graded algebra & submodules**: `PaperLib.Quasisymmetric.QSym`,
  `PaperLib.Quasisymmetric.QSymHomogeneous`, `PaperLib.Quasisymmetric.QSymHomogeneous.toQSym`,
  `PaperLib.Quasisymmetric.QSymHomogeneous.mul`,
  `PaperLib.Quasisymmetric.QSym.homogeneousComponent`,
  `PaperLib.Quasisymmetric.QSym.eq_sum_homogeneousComponent`.
- **Monomial & fundamental bases**: `PaperLib.Quasisymmetric.monomialQSym`,
  `PaperLib.Quasisymmetric.monomialSubsetQSym`, `PaperLib.Quasisymmetric.fundamentalSubsetQSym`,
  `PaperLib.Quasisymmetric.fundamentalQSym`,
  `PaperLib.Quasisymmetric.fundamentalSubsetQSym_eq_sum_monomialSubsetQSym`,
  `PaperLib.Quasisymmetric.monomialSubsetQSym_eq_sum_fundamentalSubsetQSym`,
  `PaperLib.Quasisymmetric.monomialQSymBasis`, `PaperLib.Quasisymmetric.monomialSubsetQSymBasis`,
  `PaperLib.Quasisymmetric.fundamentalSubsetQSymBasis`.
- **Principal specialization**: `PaperLib.Quasisymmetric.principalSpecialization`,
  `PaperLib.Quasisymmetric.principalSpecialization_monomialQSym`,
  `PaperLib.Quasisymmetric.principalSpecialization_fundamentalSubsetQSym`, $n = 4$ checks.
-/

public section

noncomputable section

namespace PaperLib

/-! ### Exponent-Support Compositions on `ℕ+ →₀ ℕ` -/

namespace Quasisymmetric

/-- The list of nonzero exponents `(u i₁, ..., u iₛ)` of `u : ℕ+ →₀ ℕ` in increasing order. -/
def suppVals (u : ℕ+ →₀ ℕ) : List ℕ := (u.support.sort (· ≤ ·)).map u

/-- Definitional unfolding of `Quasisymmetric.suppVals`. -/
theorem suppVals_def (u : ℕ+ →₀ ℕ) : suppVals u = (u.support.sort (· ≤ ·)).map u := by rfl

@[simp] theorem suppVals_zero : suppVals (0 : ℕ+ →₀ ℕ) = [] := by simp [suppVals]

@[simp] theorem suppVals_eq_nil_iff {u : ℕ+ →₀ ℕ} : suppVals u = [] ↔ u = 0 := by
  rw [suppVals_def, ← List.length_eq_zero_iff, List.length_map, u.support.length_sort,
    Finset.card_eq_zero, Finsupp.support_eq_empty]

theorem length_suppVals (u : ℕ+ →₀ ℕ) : (suppVals u).length = u.support.card := by simp [suppVals]

theorem pos_of_mem_suppVals {u : ℕ+ →₀ ℕ} {k : ℕ} (hk : k ∈ suppVals u) : 0 < k := by
  rcases List.mem_map.mp hk with ⟨i, hi, rfl⟩
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ((u.support.mem_sort (· ≤ ·)).mp hi))

@[simp] theorem sum_suppVals (u : ℕ+ →₀ ℕ) : (suppVals u).sum = u.degree := by
  have hm : ((u.support.sort (· ≤ ·)).map u : Multiset ℕ) = u.support.val.map u := by
    rw [← Multiset.map_coe, u.support.sort_eq (· ≤ ·)]
  have hs : (suppVals u).sum = (u.support.val.map u).sum := by
    simpa [suppVals] using congrArg Multiset.sum hm
  rw [hs, Finsupp.degree_apply]; rfl

/-- Strong composition of `u.degree` formed by the nonzero exponents of `u : ℕ+ →₀ ℕ`. -/
def compOfFinsupp (u : ℕ+ →₀ ℕ) : Composition u.degree where
  blocks := suppVals u; blocks_pos hk := pos_of_mem_suppVals hk; blocks_sum := sum_suppVals u

@[simp] theorem blocks_compOfFinsupp (u : ℕ+ →₀ ℕ) :
    (compOfFinsupp u).blocks = suppVals u := by rfl

@[simp] theorem length_compOfFinsupp (u : ℕ+ →₀ ℕ) :
    (compOfFinsupp u).length = u.support.card := length_suppVals u

private theorem sum_single_apply_eq {ι : Type*} (s : Finset ι) {f : ι → ℕ+} (hf : Set.InjOn f s)
    (c : ι → ℕ) {k : ι} (hk : k ∈ s) : (∑ j ∈ s, Finsupp.single (f j) (c j)) (f k) = c k := by
  rw [Finset.sum_apply', Finset.sum_eq_single k (fun _ hj hne ↦ by
    rw [Finsupp.single_apply, ite_eq_right_iff]; exact fun h ↦ absurd (hf hj hk h) hne)
    (fun h ↦ absurd hk h), Finsupp.single_eq_same]

private theorem sum_single_apply_eq_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ+) (c : ι → ℕ)
    {x : ℕ+} (hx : ∀ j ∈ s, f j ≠ x) : (∑ j ∈ s, Finsupp.single (f j) (c j)) x = 0 := by
  rw [Finset.sum_apply', Finset.sum_eq_zero]; intro j hj
  rw [Finsupp.single_apply, ite_eq_right_iff]; exact fun h ↦ absurd h (hx j hj)

private theorem sum_single_strictMono_apply {m : ℕ} {f : Fin m → ℕ+} (hf : StrictMono f)
    (c : Fin m → ℕ) (k : Fin m) : (∑ j : Fin m, Finsupp.single (f j) (c j)) (f k) = c k :=
  sum_single_apply_eq Finset.univ hf.injective.injOn c (Finset.mem_univ k)

private theorem sum_single_apply_of_notMem_range {m : ℕ} {f : Fin m → ℕ+} (c : Fin m → ℕ)
    {x : ℕ+} (hx : x ∉ Set.range f) : (∑ j : Fin m, Finsupp.single (f j) (c j)) x = 0 :=
  sum_single_apply_eq_zero Finset.univ f c fun k _ h ↦ hx ⟨k, h⟩

private theorem support_sum_single_strictMono {m : ℕ} {f : Fin m → ℕ+} (hf : StrictMono f)
    {c : Fin m → ℕ} (hc : ∀ k, 0 < c k) :
    (∑ j : Fin m, Finsupp.single (f j) (c j)).support = Finset.univ.image f := by
  ext x; rw [Finsupp.mem_support_iff, Finset.mem_image]
  refine ⟨fun hx ↦ ?_, fun ⟨k, _, hk⟩ ↦ hk ▸ (sum_single_strictMono_apply hf c k ▸ (hc k).ne')⟩
  by_contra hnot
  exact hx (sum_single_apply_of_notMem_range c fun ⟨k, hk⟩ ↦ hnot ⟨k, Finset.mem_univ k, hk⟩)

private theorem suppVals_sum_single_strictMono {m : ℕ} {f : Fin m → ℕ+} (hf : StrictMono f)
    {c : Fin m → ℕ} (hc : ∀ k, 0 < c k) :
    suppVals (∑ j : Fin m, Finsupp.single (f j) (c j)) = List.ofFn c := by
  have hpair : (List.ofFn f).Pairwise (· < ·) := List.pairwise_iff_getElem.mpr fun i j hi hj h ↦
    by simp only [List.length_ofFn, List.getElem_ofFn] at hi hj ⊢; exact hf (Fin.mk_lt_mk.mpr h)
  have hfin : (List.ofFn f).toFinset = (∑ j : Fin m, Finsupp.single (f j) (c j)).support := by
    rw [support_sum_single_strictMono hf hc]; ext x; simp
  have hsort : (∑ j : Fin m, Finsupp.single (f j) (c j)).support.sort (· ≤ ·) = List.ofFn f := by
    rw [← hfin]; exact (List.toFinset_sort (· ≤ ·) hpair.nodup).mpr (hpair.imp le_of_lt)
  rw [suppVals_def, hsort, List.map_ofFn]
  exact congrArg (List.ofFn ·) (funext (sum_single_strictMono_apply hf c))

/-- Exponent vector `∑ k, Finsupp.single (f k) (α.blocksFun k)` placing `α` at positions `f`. -/
def finsuppOfComp {n : ℕ} (α : Composition n) (f : Fin α.length → ℕ+) : ℕ+ →₀ ℕ :=
  ∑ k : Fin α.length, Finsupp.single (f k) (α.blocksFun k)

/-- Definitional unfolding of `Quasisymmetric.finsuppOfComp`. -/
theorem finsuppOfComp_def {n : ℕ} (α : Composition n) (f : Fin α.length → ℕ+) :
    finsuppOfComp α f = ∑ k : Fin α.length, Finsupp.single (f k) (α.blocksFun k) := by rfl

@[simp] theorem degree_finsuppOfComp {n : ℕ} (α : Composition n) (f : Fin α.length → ℕ+) :
    (finsuppOfComp α f).degree = n := by
  rw [finsuppOfComp_def, map_sum]; simp only [Finsupp.degree_single]; exact α.sum_blocksFun

theorem finsuppOfComp_apply_self {n : ℕ} {α : Composition n} {f : Fin α.length → ℕ+}
    (hf : StrictMono f) (k : Fin α.length) : finsuppOfComp α f (f k) = α.blocksFun k :=
  sum_single_strictMono_apply hf α.blocksFun k

theorem finsuppOfComp_apply_of_notMem_range {n : ℕ} {α : Composition n}
    {f : Fin α.length → ℕ+} {x : ℕ+} (hx : x ∉ Set.range f) : finsuppOfComp α f x = 0 :=
  sum_single_apply_of_notMem_range α.blocksFun hx

@[simp] theorem support_finsuppOfComp {n : ℕ} {α : Composition n} {f : Fin α.length → ℕ+}
    (hf : StrictMono f) : (finsuppOfComp α f).support = Finset.univ.image f :=
  support_sum_single_strictMono hf α.one_le_blocksFun

@[simp] theorem suppVals_finsuppOfComp {n : ℕ} {α : Composition n} {f : Fin α.length → ℕ+}
    (hf : StrictMono f) : suppVals (finsuppOfComp α f) = α.blocks := by
  rw [finsuppOfComp_def, suppVals_sum_single_strictMono hf α.one_le_blocksFun, α.ofFn_blocksFun]

/-- Canonical exponent vector $x_1^{\alpha_1} \cdots x_s^{\alpha_s}$ of $\alpha \vDash n$. -/
def canonicalFinsupp {n : ℕ} (α : Composition n) : ℕ+ →₀ ℕ :=
  finsuppOfComp α fun k ↦ ⟨k.1 + 1, Nat.succ_pos k.1⟩

/-- Definitional unfolding of `Quasisymmetric.canonicalFinsupp`. -/
theorem canonicalFinsupp_def {n : ℕ} (α : Composition n) :
    canonicalFinsupp α = finsuppOfComp α fun k ↦ ⟨k.1 + 1, Nat.succ_pos k.1⟩ := by rfl

@[simp] theorem suppVals_canonicalFinsupp {n : ℕ} (α : Composition n) :
    suppVals (canonicalFinsupp α) = α.blocks :=
  suppVals_finsuppOfComp fun _ _ h ↦ Nat.succ_lt_succ h

@[simp] theorem degree_canonicalFinsupp {n : ℕ} (α : Composition n) :
    (canonicalFinsupp α).degree = n := degree_finsuppOfComp α _

private theorem eq_finsuppOfComp_of_suppVals_eq {n : ℕ} {α : Composition n} {u : ℕ+ →₀ ℕ}
    (h : suppVals u = α.blocks) :
    ∃ f : Fin α.length → ℕ+, StrictMono f ∧ finsuppOfComp α f = u := by
  have hlen : u.support.card = α.length := by
    simpa [length_suppVals, Composition.blocks_length] using congrArg List.length h
  let f := u.support.orderEmbOfFin hlen; refine ⟨f, f.strictMono, ?_⟩; ext x
  by_cases hx : x ∈ u.support
  · obtain ⟨k, rfl⟩ : x ∈ Set.range f := by
      rwa [show Set.range f = u.support from Finset.range_orderEmbOfFin _ _]
    rw [finsuppOfComp_apply_self f.strictMono k]
    have hget := congrArg (fun l : List ℕ ↦ l[k.1]?) h
    rw [suppVals_def, List.getElem?_map,
      List.getElem?_eq_getElem (by rw [u.support.length_sort, hlen]; exact k.2),
      List.getElem?_eq_getElem (by rw [Composition.blocks_length]; exact k.2)] at hget
    simpa [f, Finset.orderEmbOfFin_apply, Composition.blocksFun] using (Option.some.inj hget).symm
  · rw [finsuppOfComp_apply_of_notMem_range fun ⟨k, hk⟩ ↦
      hx (hk ▸ Finset.orderEmbOfFin_mem u.support hlen k)]
    exact (Finsupp.notMem_support_iff.mp hx).symm

end Quasisymmetric

/-! ### Bounded-Degree and Quasisymmetric Formal Power Series -/

namespace MvPowerSeries
open _root_.MvPowerSeries
section BoundedDegree
variable {σ R : Type*} [Semiring R]

/-- A power series `f` has bounded degree if all monomials above some degree `N` vanish. -/
def IsBoundedDegree (f : MvPowerSeries σ R) : Prop :=
  ∃ N : ℕ, ∀ u : σ →₀ ℕ, N < u.degree → coeff u f = 0

/-- Definitional unfolding of `MvPowerSeries.IsBoundedDegree`. -/
theorem isBoundedDegree_def (f : MvPowerSeries σ R) :
    IsBoundedDegree f = (∃ N : ℕ, ∀ u : σ →₀ ℕ, N < u.degree → coeff u f = 0) := by rfl

@[simp] theorem isBoundedDegree_zero : IsBoundedDegree (0 : MvPowerSeries σ R) :=
  ⟨0, fun _ _ ↦ coeff_zero _⟩

@[simp] theorem isBoundedDegree_C (r : R) : IsBoundedDegree (C r : MvPowerSeries σ R) :=
  ⟨0, fun u hu ↦ coeff_C_of_ne_zero (fun h0 ↦ by rw [h0, map_zero] at hu; omega) r⟩

@[simp] theorem isBoundedDegree_one : IsBoundedDegree (1 : MvPowerSeries σ R) := by
  simpa using isBoundedDegree_C (σ := σ) (1 : R)

@[simp] theorem isBoundedDegree_monomial (d : σ →₀ ℕ) (r : R) :
    IsBoundedDegree (monomial d r : MvPowerSeries σ R) :=
  ⟨d.degree, fun u hu ↦ coeff_monomial_ne (fun h ↦ by rw [h] at hu; exact lt_irrefl _ hu) r⟩

theorem IsBoundedDegree.add {f g : MvPowerSeries σ R}
    (hf : IsBoundedDegree f) (hg : IsBoundedDegree g) : IsBoundedDegree (f + g) :=
  let ⟨N₁, hN₁⟩ := hf; let ⟨N₂, hN₂⟩ := hg
  ⟨max N₁ N₂, fun u hu ↦ by rw [map_add, hN₁ u (by omega), hN₂ u (by omega), add_zero]⟩

theorem IsBoundedDegree.smul {f : MvPowerSeries σ R} (c : R) (hf : IsBoundedDegree f) :
    IsBoundedDegree (c • f) :=
  let ⟨N, hN⟩ := hf; ⟨N, fun u hu ↦ by rw [(coeff u).map_smul, hN u hu, smul_zero]⟩

theorem IsBoundedDegree.neg {R' : Type*} [Ring R'] {f : MvPowerSeries σ R'}
    (hf : IsBoundedDegree f) : IsBoundedDegree (-f) :=
  let ⟨N, hN⟩ := hf; ⟨N, fun u hu ↦ by rw [map_neg, hN u hu, neg_zero]⟩

theorem IsBoundedDegree.sub {R' : Type*} [Ring R'] {f g : MvPowerSeries σ R'}
    (hf : IsBoundedDegree f) (hg : IsBoundedDegree g) : IsBoundedDegree (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

private theorem coeff_mul_eq_zero_of_add_lt {f g : MvPowerSeries σ R} {N₁ N₂ : ℕ}
    (hN₁ : ∀ u, N₁ < u.degree → coeff u f = 0) (hN₂ : ∀ u, N₂ < u.degree → coeff u g = 0)
    {u : σ →₀ ℕ} (hu : N₁ + N₂ < u.degree) : coeff u (f * g) = 0 := by
  classical
  rw [coeff_mul]; refine Finset.sum_eq_zero fun ⟨p, q⟩ hpq ↦ ?_
  have hdeg : u.degree = p.degree + q.degree := by rw [← Finset.mem_antidiagonal.mp hpq, map_add]
  by_cases hp : N₁ < p.degree <;> [rw [hN₁ p hp, zero_mul]; rw [hN₂ q (by omega), mul_zero]]

theorem IsBoundedDegree.mul {f g : MvPowerSeries σ R}
    (hf : IsBoundedDegree f) (hg : IsBoundedDegree g) : IsBoundedDegree (f * g) :=
  let ⟨N₁, hN₁⟩ := hf; let ⟨N₂, hN₂⟩ := hg
  ⟨N₁ + N₂, fun _ hu ↦ coeff_mul_eq_zero_of_add_lt hN₁ hN₂ hu⟩

theorem isBoundedDegree_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ R)
    (hf : ∀ i ∈ s, IsBoundedDegree (f i)) : IsBoundedDegree (∑ i ∈ s, f i) :=
  Finset.sum_induction f (fun g ↦ IsBoundedDegree g) (fun _ _ ha hb ↦ ha.add hb)
    isBoundedDegree_zero hf

theorem IsHomogeneous.isBoundedDegree {f : MvPowerSeries σ R} {p : ℕ} (hf : f.IsHomogeneous p) :
    IsBoundedDegree f := ⟨p, fun _ hu ↦ hf.coeff_eq_zero (Nat.ne_of_gt hu)⟩

theorem isBoundedDegree_homogeneousComponent (f : MvPowerSeries σ R) (p : ℕ) :
    IsBoundedDegree (f.homogeneousComponent p) :=
  IsHomogeneous.isBoundedDegree (isHomogeneous_homogeneousComponent f p)
end BoundedDegree

section QuasisymmetricSeries
variable {R : Type*} [Semiring R]

/-- `f : MvPowerSeries ℕ+ R` is quasisymmetric if coefficients of `∏ k, x_{i k}^{a k}` depend
only on `a : List ℕ+` for strictly increasing `i : Fin a.length → ℕ+`. -/
def IsQuasisymmetricSeries (f : MvPowerSeries ℕ+ R) : Prop :=
  ∀ (a : List ℕ+) (i j : Fin a.length → ℕ+), StrictMono i → StrictMono j →
    coeff (∑ k, Finsupp.single (i k) (a[k.1] : ℕ)) f =
      coeff (∑ k, Finsupp.single (j k) (a[k.1] : ℕ)) f

/-- Definitional unfolding of `MvPowerSeries.IsQuasisymmetricSeries`. -/
theorem isQuasisymmetricSeries_def (f : MvPowerSeries ℕ+ R) :
    IsQuasisymmetricSeries f =
      (∀ (a : List ℕ+) (i j : Fin a.length → ℕ+), StrictMono i → StrictMono j →
        coeff (∑ k, Finsupp.single (i k) (a[k.1] : ℕ)) f =
          coeff (∑ k, Finsupp.single (j k) (a[k.1] : ℕ)) f) := by rfl

private theorem list_sum_single_eq_finsupp (u : ℕ+ →₀ ℕ) :
    (∑ k : Fin (u.support.sort (· ≤ ·)).length,
      Finsupp.single ((u.support.sort (· ≤ ·))[k.1]) (u (u.support.sort (· ≤ ·))[k.1])) = u := by
  ext x; by_cases hx : x ∈ u.support
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((u.support.mem_sort (· ≤ ·)).mpr hx)
    exact Quasisymmetric.sum_single_apply_eq Finset.univ
      (fun _ _ _ _ h ↦ Fin.ext (u.support.sortedLT_sort.pairwise.nodup.getElem_inj_iff.mp h))
      _ (Finset.mem_univ ⟨k, hk⟩)
  · rw [Finsupp.notMem_support_iff.mp hx]
    exact Quasisymmetric.sum_single_apply_eq_zero Finset.univ _ _ fun k _ h ↦
      hx (h ▸ (u.support.mem_sort (· ≤ ·)).mp (List.getElem_mem k.2))

/-- `f` is quasisymmetric iff `coeff u f` depends only on `Quasisymmetric.suppVals u`. -/
theorem isQuasisymmetricSeries_iff_suppVals {f : MvPowerSeries ℕ+ R} :
    IsQuasisymmetricSeries f ↔ ∀ u v : ℕ+ →₀ ℕ,
      Quasisymmetric.suppVals u = Quasisymmetric.suppVals v → coeff u f = coeff v f := by
  constructor
  · intro hf u v huv; let α := Quasisymmetric.compOfFinsupp u
    obtain ⟨i, hi, hiu⟩ := Quasisymmetric.eq_finsuppOfComp_of_suppVals_eq (α := α) rfl
    obtain ⟨j, hj, hjv⟩ := Quasisymmetric.eq_finsuppOfComp_of_suppVals_eq (α := α) huv.symm
    let a : List ℕ+ := List.ofFn fun k ↦ ⟨α.blocksFun k, α.one_le_blocksFun k⟩
    let e : Fin a.length ≃ Fin α.length := finCongr List.length_ofFn
    have hsum : ∀ g : Fin α.length → ℕ+,
        (∑ k : Fin a.length, Finsupp.single (g (e k)) (a[k.1] : ℕ)) =
          Quasisymmetric.finsuppOfComp α g := fun g ↦ by
      have ha : ∀ k : Fin a.length, (a[k.1] : ℕ) = α.blocksFun (e k) := fun k ↦ by
        change ((List.ofFn fun k ↦ (⟨α.blocksFun k, α.one_le_blocksFun k⟩ : ℕ+))[k.1] : ℕ) = _
        rw [List.getElem_ofFn]; rfl
      simp_rw [ha]; exact Equiv.sum_comp e fun k ↦ Finsupp.single (g k) (α.blocksFun k)
    have hm := hf a (i ∘ e) (j ∘ e) (hi.comp fun _ _ h ↦ h) (hj.comp fun _ _ h ↦ h)
    rwa [Function.comp_def, Function.comp_def, hsum i, hsum j, hiu, hjv] at hm
  · intro h a i j hi hj; apply h
    rw [Quasisymmetric.suppVals_sum_single_strictMono hi (fun k ↦ (a[k.1]).pos),
      Quasisymmetric.suppVals_sum_single_strictMono hj (fun k ↦ (a[k.1]).pos)]

theorem IsQuasisymmetricSeries.coeff_eq_of_suppVals_eq {f : MvPowerSeries ℕ+ R}
    (hf : IsQuasisymmetricSeries f) {u v : ℕ+ →₀ ℕ}
    (h : Quasisymmetric.suppVals u = Quasisymmetric.suppVals v) : coeff u f = coeff v f :=
  isQuasisymmetricSeries_iff_suppVals.mp hf u v h

theorem isQuasisymmetricSeries_zero : IsQuasisymmetricSeries (0 : MvPowerSeries ℕ+ R) :=
  isQuasisymmetricSeries_iff_suppVals.mpr fun _ _ _ ↦ rfl

theorem isQuasisymmetricSeries_C (r : R) : IsQuasisymmetricSeries (C r : MvPowerSeries ℕ+ R) :=
  isQuasisymmetricSeries_iff_suppVals.mpr fun u v huv ↦ by
    classical
    simp only [coeff_C, show u = 0 ↔ v = 0 by
      rw [← Quasisymmetric.suppVals_eq_nil_iff, huv, Quasisymmetric.suppVals_eq_nil_iff]]

theorem isQuasisymmetricSeries_one : IsQuasisymmetricSeries (1 : MvPowerSeries ℕ+ R) := by
  simpa using isQuasisymmetricSeries_C (1 : R)

theorem IsQuasisymmetricSeries.add {f g : MvPowerSeries ℕ+ R}
    (hf : IsQuasisymmetricSeries f) (hg : IsQuasisymmetricSeries g) :
    IsQuasisymmetricSeries (f + g) :=
  isQuasisymmetricSeries_iff_suppVals.mpr fun _ _ h ↦ by
    rw [map_add, map_add, hf.coeff_eq_of_suppVals_eq h, hg.coeff_eq_of_suppVals_eq h]

theorem IsQuasisymmetricSeries.smul {f : MvPowerSeries ℕ+ R} (c : R) (hf : IsQuasisymmetricSeries f)
    :
    IsQuasisymmetricSeries (c • f) := isQuasisymmetricSeries_iff_suppVals.mpr fun _ _ h ↦ by
  rw [(coeff _).map_smul, (coeff _).map_smul, hf.coeff_eq_of_suppVals_eq h]

theorem IsQuasisymmetricSeries.neg {R' : Type*} [Ring R'] {f : MvPowerSeries ℕ+ R'}
    (hf : IsQuasisymmetricSeries f) : IsQuasisymmetricSeries (-f) :=
      isQuasisymmetricSeries_iff_suppVals.mpr
  fun _ _ h ↦ by rw [map_neg, map_neg, hf.coeff_eq_of_suppVals_eq h]

theorem IsQuasisymmetricSeries.sub {R' : Type*} [Ring R'] {f g : MvPowerSeries ℕ+ R'}
    (hf : IsQuasisymmetricSeries f) (hg : IsQuasisymmetricSeries g) :
    IsQuasisymmetricSeries (f - g) :=
  isQuasisymmetricSeries_iff_suppVals.mpr fun _ _ h ↦ by
    rw [map_sub, map_sub, hf.coeff_eq_of_suppVals_eq h, hg.coeff_eq_of_suppVals_eq h]

private def transportSupport (s t : List ℕ+) (h : s.length = t.length) (p : ℕ+ →₀ ℕ) :
    ℕ+ →₀ ℕ := ∑ k : Fin s.length, Finsupp.single (t[k.1]'(lt_of_lt_of_eq k.2 h)) (p s[k.1])

private theorem transportSupport_apply_getElem {s t : List ℕ+} (ht : t.Pairwise (· < ·))
    (h : s.length = t.length) (p : ℕ+ →₀ ℕ) (k : Fin s.length) :
    transportSupport s t h p (t[k.1]'(lt_of_lt_of_eq k.2 h)) = p s[k.1] :=
  Quasisymmetric.sum_single_strictMono_apply
    (fun _ _ hlt ↦ List.pairwise_iff_getElem.mp ht _ _ _ _ hlt) _ k

private theorem transportSupport_invol {s t : List ℕ+} (hs : s.Pairwise (· < ·))
    (ht : t.Pairwise (· < ·)) (h : s.length = t.length) {p : ℕ+ →₀ ℕ}
    (hp : p.support ⊆ s.toFinset) :
    transportSupport t s h.symm (transportSupport s t h p) = p := by
  ext x; rw [transportSupport]; by_cases hx : x ∈ s
  · obtain ⟨k, hk_lt, rfl⟩ := List.getElem_of_mem hx
    rw [Quasisymmetric.sum_single_apply_eq Finset.univ
      (fun _ _ _ _ heq ↦ Fin.ext (hs.nodup.getElem_inj_iff.mp heq))
      _ (Finset.mem_univ ⟨k, lt_of_lt_of_eq hk_lt h⟩)]
    exact transportSupport_apply_getElem ht h p ⟨k, hk_lt⟩
  · rw [Finsupp.notMem_support_iff.mp fun hmem ↦ hx (List.mem_toFinset.mp (hp hmem))]
    exact Quasisymmetric.sum_single_apply_eq_zero Finset.univ _ _ fun k _ heq ↦
      hx (heq ▸ List.getElem_mem _)

private theorem transportSupport_add {s t : List ℕ+} (h : s.length = t.length) (p q : ℕ+ →₀ ℕ) :
    transportSupport s t h (p + q) = transportSupport s t h p + transportSupport s t h q := by
  simp only [transportSupport, Finsupp.add_apply, Finsupp.single_add, Finset.sum_add_distrib]

private theorem transportSupport_self {u v : ℕ+ →₀ ℕ}
    (huv : Quasisymmetric.suppVals u = Quasisymmetric.suppVals v) :
    let s := u.support.sort (· ≤ ·); let t := v.support.sort (· ≤ ·)
    have hlen : s.length = t.length := by
      simpa [s, t, Quasisymmetric.suppVals_def] using congrArg List.length huv
    transportSupport s t hlen u = v := by
  intro s t hlen
  have hval : ∀ k : Fin s.length, u s[k.1] = v (t[k.1]'(lt_of_lt_of_eq k.2 hlen)) := fun k ↦ by
    have hget := congrArg (fun l : List ℕ ↦ l[k.1]?) huv
    rw [Quasisymmetric.suppVals_def, List.getElem?_map, List.getElem?_eq_getElem k.2,
      Quasisymmetric.suppVals_def, List.getElem?_map,
      List.getElem?_eq_getElem (lt_of_lt_of_eq k.2 hlen)] at hget
    exact Option.some.inj hget
  rw [transportSupport]; simp_rw [hval, ← Equiv.sum_comp (finCongr hlen).symm]
  exact list_sum_single_eq_finsupp v

private theorem sort_image_eq_map {m : ℕ} {F : Finset (Fin m)} {g : Fin m → ℕ+}
    (hg : StrictMono g) : (F.image g).sort (· ≤ ·) = (F.sort (· ≤ ·)).map g := by
  have hpair : ((F.sort (· ≤ ·)).map g).Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj h ↦ by
      simp only [List.length_map, List.getElem_map] at hi hj ⊢
      exact hg (List.pairwise_iff_getElem.mp F.sortedLT_sort.pairwise i j hi hj h)
  have hfin : ((F.sort (· ≤ ·)).map g).toFinset = F.image g := by ext x; simp
  rw [← hfin]; exact (List.toFinset_sort (· ≤ ·) hpair.nodup).mpr (hpair.imp le_of_lt)

private theorem suppVals_transportSupport_eq {s t : List ℕ+} (hs : s.Pairwise (· < ·))
    (ht : t.Pairwise (· < ·)) (h : s.length = t.length) {p : ℕ+ →₀ ℕ}
    (hp : p.support ⊆ s.toFinset) :
    Quasisymmetric.suppVals (transportSupport s t h p) = Quasisymmetric.suppVals p := by
  let F : Finset (Fin s.length) := Finset.univ.filter fun k : Fin s.length ↦ p s[k.1] ≠ 0
  have hp_supp : p.support = F.image (fun k : Fin s.length ↦ s[k.1]) := by
    ext x; rw [Finsupp.mem_support_iff, Finset.mem_image]
    refine ⟨fun hx ↦ ?_, fun ⟨k, hk, hk_eq⟩ ↦ hk_eq ▸ (Finset.mem_filter.mp hk).2⟩
    obtain ⟨k, hk, rfl⟩ :=
      List.getElem_of_mem (List.mem_toFinset.mp (hp (Finsupp.mem_support_iff.mpr hx)))
    exact ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  have hq_supp : (transportSupport s t h p).support =
      F.image (fun k : Fin s.length ↦ t[k.1]'(lt_of_lt_of_eq k.2 h)) := by
    ext x; rw [Finsupp.mem_support_iff, Finset.mem_image]
    refine ⟨fun hx ↦ ?_, fun ⟨k, hk, hk_eq⟩ ↦
      hk_eq ▸ (transportSupport_apply_getElem ht h p k ▸ (Finset.mem_filter.mp hk).2)⟩
    by_contra hnot; apply hx; rw [transportSupport, Finset.sum_apply', Finset.sum_eq_zero]
    intro k _; by_cases h0 : p s[k.1] = 0
    · simp [h0]
    · rw [Finsupp.single_apply, ite_eq_right_iff]
      exact fun hk ↦ absurd ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, h0⟩, hk⟩ hnot
  rw [Quasisymmetric.suppVals_def, hq_supp, sort_image_eq_map (fun _ _ hlt ↦
    List.pairwise_iff_getElem.mp ht _ _ _ _ hlt), List.map_map, Quasisymmetric.suppVals_def,
    hp_supp, sort_image_eq_map (fun _ _ hlt ↦ List.pairwise_iff_getElem.mp hs _ _ _ _ hlt),
    List.map_map]
  exact List.map_congr_left fun k _ ↦ transportSupport_apply_getElem ht h p k

private theorem support_subset_of_add {p q w : ℕ+ →₀ ℕ} {S : Finset ℕ+}
    (hw : w.support ⊆ S) (hpq : p + q = w) : p.support ⊆ S ∧ q.support ⊆ S := by
  have h1 : ∀ {a b : ℕ+ →₀ ℕ}, a + b = w → a.support ⊆ S := fun {a b} hab x hx ↦ hw (by
    rw [Finsupp.mem_support_iff] at hx ⊢; intro h0
    exact hx (Nat.eq_zero_of_add_eq_zero_right (by rw [← Finsupp.add_apply, hab, h0])))
  exact ⟨h1 hpq, h1 (add_comm p q ▸ hpq)⟩

theorem IsQuasisymmetricSeries.mul {f g : MvPowerSeries ℕ+ R}
    (hf : IsQuasisymmetricSeries f) (hg : IsQuasisymmetricSeries g)
      : IsQuasisymmetricSeries (f * g) := by
  classical
  refine isQuasisymmetricSeries_iff_suppVals.mpr fun u v huv ↦ ?_
  set s := u.support.sort (· ≤ ·); set t := v.support.sort (· ≤ ·)
  have hlen : s.length = t.length := by
    simpa [s, t, Quasisymmetric.suppVals_def] using congrArg List.length huv
  have hs := u.support.sortedLT_sort.pairwise; have ht := v.support.sortedLT_sort.pairwise
  have hws : u.support = s.toFinset := by ext x; simp [s]
  have hwt : v.support = t.toFinset := by ext x; simp [t]
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_nbij'
    (fun pq ↦ (transportSupport s t hlen pq.1, transportSupport s t hlen pq.2))
    (fun rs ↦ (transportSupport t s hlen.symm rs.1, transportSupport t s hlen.symm rs.2))
    (fun ⟨p, q⟩ hpq ↦ by
      rw [Finset.mem_antidiagonal] at hpq ⊢
      rw [← transportSupport_add hlen p q, hpq, transportSupport_self huv])
    (fun ⟨r, w⟩ hrw ↦ by
      rw [Finset.mem_antidiagonal] at hrw ⊢
      rw [← transportSupport_add hlen.symm r w, hrw, transportSupport_self huv.symm])
    (fun ⟨p, q⟩ hpq ↦ by
      rcases support_subset_of_add hws.le (Finset.mem_antidiagonal.mp hpq) with ⟨hp, hq⟩
      ext1 <;> exact transportSupport_invol hs ht hlen ‹_›)
    (fun ⟨r, w⟩ hrw ↦ by
      rcases support_subset_of_add hwt.le (Finset.mem_antidiagonal.mp hrw) with ⟨hr, hw⟩
      ext1 <;> exact transportSupport_invol ht hs hlen.symm ‹_›)
    (fun ⟨p, q⟩ hpq ↦ by
      rcases support_subset_of_add hws.le (Finset.mem_antidiagonal.mp hpq) with ⟨hp, hq⟩
      rw [hf.coeff_eq_of_suppVals_eq (suppVals_transportSupport_eq hs ht hlen hp),
        hg.coeff_eq_of_suppVals_eq (suppVals_transportSupport_eq hs ht hlen hq)])

theorem IsQuasisymmetricSeries.homogeneousComponent {f : MvPowerSeries ℕ+ R}
    (hf : IsQuasisymmetricSeries f) (p : ℕ) : IsQuasisymmetricSeries (f.homogeneousComponent p) :=
  isQuasisymmetricSeries_iff_suppVals.mpr fun u v huv ↦ by
    have hdeg : u.degree = v.degree := by
      rw [← Quasisymmetric.sum_suppVals u, huv, Quasisymmetric.sum_suppVals v]
    simp only [coeff_homogeneousComponent, hdeg]; split_ifs
    · exact hf.coeff_eq_of_suppVals_eq huv
    · rfl

theorem isQuasisymmetricSeries_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries ℕ+ R)
    (hf : ∀ i ∈ s, IsQuasisymmetricSeries (f i)) : IsQuasisymmetricSeries (∑ i ∈ s, f i) :=
  Finset.sum_induction f (fun g ↦ IsQuasisymmetricSeries g) (fun _ _ ha hb ↦ ha.add hb)
    isQuasisymmetricSeries_zero hf
end QuasisymmetricSeries
end MvPowerSeries

/-! ### Graded Ring `QSym R` and Homogeneous Submodules `QSymHomogeneous R n` -/

namespace Quasisymmetric

private theorem isHomogeneous_zero {σ R : Type*} [Semiring R] (n : ℕ) :
    (0 : MvPowerSeries σ R).IsHomogeneous n := fun {d} hd ↦ by simp at hd

private theorem isHomogeneous_smul {σ R : Type*} [CommSemiring R] {n : ℕ} (c : R)
    {f : MvPowerSeries σ R} (hf : f.IsHomogeneous n) : (c • f).IsHomogeneous n := fun {d} hd ↦
  hf fun h0 ↦ hd (by rw [(MvPowerSeries.coeff d).map_smul, h0, smul_zero])

private theorem isHomogeneous_one {σ R : Type*} [Semiring R] :
    (1 : MvPowerSeries σ R).IsHomogeneous 0 := fun {d} hd ↦ by
  classical
  rw [MvPowerSeries.coeff_one] at hd
  split_ifs at hd with h0 <;> [rw [h0, map_zero]; exact absurd rfl hd]

/-- The graded `R`-subalgebra $\mathrm{QSym}(R) \subseteq R[[x_1, x_2, \dots]]$ of bounded-degree
quasisymmetric formal power series. -/
def QSym (R : Type*) [CommSemiring R] : Subalgebra R (MvPowerSeries ℕ+ R) where
  carrier := {f : MvPowerSeries ℕ+ R |
    MvPowerSeries.IsQuasisymmetricSeries f ∧ MvPowerSeries.IsBoundedDegree f}
  mul_mem' ha hb := ⟨ha.1.mul hb.1, ha.2.mul hb.2⟩
  add_mem' ha hb := ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  algebraMap_mem' r := by
    rw [← MvPowerSeries.c_eq_algebraMap]
    exact ⟨MvPowerSeries.isQuasisymmetricSeries_C r, MvPowerSeries.isBoundedDegree_C r⟩

@[simp] theorem mem_QSym_iff {R : Type*} [CommSemiring R] {f : MvPowerSeries ℕ+ R} :
    f ∈ QSym R ↔ MvPowerSeries.IsQuasisymmetricSeries f ∧ MvPowerSeries.IsBoundedDegree f := Iff.rfl
namespace QSym
variable {R : Type*} [CommSemiring R]
theorem isQuasisymmetricSeries (f : QSym R) :
    MvPowerSeries.IsQuasisymmetricSeries (f : MvPowerSeries ℕ+ R) :=
    f.2.1

theorem isBoundedDegree (f : QSym R) :
    MvPowerSeries.IsBoundedDegree (f : MvPowerSeries ℕ+ R) := f.2.2

theorem ext_coeff {f g : QSym R} (h : ∀ u : ℕ+ →₀ ℕ, MvPowerSeries.coeff u
    (f : MvPowerSeries ℕ+ R) = MvPowerSeries.coeff u (g : MvPowerSeries ℕ+ R)) : f = g :=
  Subtype.ext (MvPowerSeries.ext h)

theorem homogeneousComponent_mem (f : QSym R) (p : ℕ) :
    MvPowerSeries.homogeneousComponent p (f : MvPowerSeries ℕ+ R) ∈ QSym R :=
  ⟨(QSym.isQuasisymmetricSeries f).homogeneousComponent p,
    MvPowerSeries.isBoundedDegree_homogeneousComponent _ p⟩

/-- Projection of an element of `QSym R` onto its degree-`p` homogeneous component. -/
def homogeneousComponent (p : ℕ) : QSym R →ₗ[R] QSym R where
  toFun f := ⟨MvPowerSeries.homogeneousComponent p f.1, homogeneousComponent_mem f p⟩
  map_add' f g := Subtype.ext (map_add (MvPowerSeries.homogeneousComponent p) f.1 g.1)
  map_smul' c f := Subtype.ext (map_smul (MvPowerSeries.homogeneousComponent p) c f.1)

@[simp] theorem coe_homogeneousComponent (p : ℕ) (f : QSym R) :
    (homogeneousComponent p f : MvPowerSeries ℕ+ R) =
      MvPowerSeries.homogeneousComponent p (f : MvPowerSeries ℕ+ R) := by rfl

theorem coeff_homogeneousComponent (p : ℕ) (u : ℕ+ →₀ ℕ) (f : QSym R) :
    MvPowerSeries.coeff u (homogeneousComponent p f : MvPowerSeries ℕ+ R) =
      if u.degree = p then MvPowerSeries.coeff u (f : MvPowerSeries ℕ+ R) else 0 :=
  MvPowerSeries.coeff_homogeneousComponent p u f.1

theorem eq_sum_homogeneousComponent_of_le (f : QSym R) {N : ℕ}
    (hN : ∀ u : ℕ+ →₀ ℕ, N < u.degree → MvPowerSeries.coeff u (f : MvPowerSeries ℕ+ R) = 0) :
    f = ∑ p ∈ Finset.range (N + 1), homogeneousComponent p f := by
  apply ext_coeff; intro u
  change MvPowerSeries.coeff u f.1 =
    MvPowerSeries.coeff u ((QSym R).val (∑ p ∈ Finset.range (N + 1), homogeneousComponent p f))
  simp only [map_sum, Subalgebra.coe_val, coe_homogeneousComponent,
    MvPowerSeries.coeff_homogeneousComponent]
  by_cases hu : u.degree ≤ N
  · rw [Finset.sum_eq_single u.degree (fun _ _ h ↦ by simp [h.symm])
      (fun hm ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hu)) hm)]; simp
  · rw [hN u (Nat.lt_of_not_ge hu), Finset.sum_eq_zero]
    exact fun p hp ↦ ite_eq_right_iff.mpr fun _ ↦ by have := Finset.mem_range.mp hp; omega

theorem eq_sum_homogeneousComponent (f : QSym R) :
    ∃ N : ℕ, f = ∑ p ∈ Finset.range (N + 1), homogeneousComponent p f :=
  let ⟨N, hN⟩ := QSym.isBoundedDegree f; ⟨N, eq_sum_homogeneousComponent_of_le f hN⟩
end QSym

/-- The `R`-submodule $\mathrm{QSym}_n(R)$ of degree-$n$ homogeneous quasisymmetric series. -/
def QSymHomogeneous (R : Type*) [CommSemiring R] (n : ℕ) :
    Submodule R (MvPowerSeries ℕ+ R) where
  carrier := {f : MvPowerSeries ℕ+ R | MvPowerSeries.IsQuasisymmetricSeries f ∧ f.IsHomogeneous n}
  add_mem' ha hb := ⟨ha.1.add hb.1, MvPowerSeries.IsHomogeneous.add ha.2 hb.2⟩
  zero_mem' := ⟨MvPowerSeries.isQuasisymmetricSeries_zero, isHomogeneous_zero n⟩
  smul_mem' c _ hf := ⟨hf.1.smul c, isHomogeneous_smul c hf.2⟩

@[simp] theorem mem_QSymHomogeneous_iff {R : Type*} [CommSemiring R] {n : ℕ}
    {f : MvPowerSeries ℕ+ R} :
    f ∈ QSymHomogeneous R n ↔ MvPowerSeries.IsQuasisymmetricSeries f ∧ f.IsHomogeneous n := Iff.rfl
namespace QSymHomogeneous
section
variable {R : Type*} [CommSemiring R]
theorem isQuasisymmetricSeries {n : ℕ} (f : QSymHomogeneous R n) :
    MvPowerSeries.IsQuasisymmetricSeries (f : MvPowerSeries ℕ+ R) := f.2.1

theorem isHomogeneous {n : ℕ} (f : QSymHomogeneous R n) :
    (f : MvPowerSeries ℕ+ R).IsHomogeneous n := f.2.2

theorem ext_coeff {n : ℕ} {f g : QSymHomogeneous R n} (h : ∀ u : ℕ+ →₀ ℕ, MvPowerSeries.coeff u
    (f : MvPowerSeries ℕ+ R) = MvPowerSeries.coeff u (g : MvPowerSeries ℕ+ R)) : f = g :=
  Subtype.ext (MvPowerSeries.ext h)
end

/-- Canonical `R`-linear embedding $\mathrm{QSym}_n(R) \hookrightarrow \mathrm{QSym}(R)$. -/
def toQSym (R : Type*) [CommSemiring R] (n : ℕ) : QSymHomogeneous R n →ₗ[R] QSym R where
  toFun f := ⟨f.1, f.2.1, MvPowerSeries.IsHomogeneous.isBoundedDegree f.2.2⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
section
variable {R : Type*} [CommSemiring R]
@[simp] theorem coe_toQSym {n : ℕ} (f : QSymHomogeneous R n) :
    ((toQSym R n f : QSym R) : MvPowerSeries ℕ+ R) = f := by rfl

theorem toQSym_injective (n : ℕ) : Function.Injective (toQSym R n) := fun _ _ h ↦
  Subtype.ext (congrArg (fun x : QSym R ↦ (x : MvPowerSeries ℕ+ R)) h)

/-- Graded multiplication $\mathrm{QSym}_m(R) \times \mathrm{QSym}_n(R) \to
\mathrm{QSym}_{m+n}(R)$. -/
def mul {m n : ℕ} (f : QSymHomogeneous R m) (g : QSymHomogeneous R n) :
    QSymHomogeneous R (m + n) :=
  ⟨f.1 * g.1, f.2.1.mul g.2.1, MvPowerSeries.IsHomogeneous.mul f.2.2 g.2.2⟩

@[simp] theorem coe_mul {m n : ℕ} (f : QSymHomogeneous R m) (g : QSymHomogeneous R n) :
    (mul f g : MvPowerSeries ℕ+ R) = (f : MvPowerSeries ℕ+ R) * (g : MvPowerSeries ℕ+ R) := by rfl

@[simp] theorem toQSym_mul {m n : ℕ} (f : QSymHomogeneous R m) (g : QSymHomogeneous R n) :
    toQSym R (m + n) (mul f g) = toQSym R m f * toQSym R n g := by rfl
end
end QSymHomogeneous

/-! ### Monomial and Fundamental Quasisymmetric Functions -/

private def monomialSeries (R : Type*) [CommSemiring R] {n : ℕ} (α : Composition n) :
    MvPowerSeries ℕ+ R := fun u ↦ if suppVals u = α.blocks then 1 else 0

private theorem isQuasisymmetricSeries_monomialSeries (R : Type*) [CommSemiring R] {n : ℕ}
    (α : Composition n) : MvPowerSeries.IsQuasisymmetricSeries (monomialSeries R α) :=
  MvPowerSeries.isQuasisymmetricSeries_iff_suppVals.mpr fun u v huv ↦ by
    change (if suppVals u = α.blocks then (1 : R) else 0) =
      (if suppVals v = α.blocks then 1 else 0); rw [huv]

private theorem isHomogeneous_monomialSeries (R : Type*) [CommSemiring R] {n : ℕ}
    (α : Composition n) : (monomialSeries R α).IsHomogeneous n := fun {u} hu ↦ by
  change (if suppVals u = α.blocks then (1 : R) else 0) ≠ 0 at hu; split_ifs at hu with h
  · simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
    change u.degree = n; rw [← sum_suppVals u, h, α.blocks_sum]
  · exact absurd rfl hu

/-- Monomial quasisymmetric function $M_\alpha \in \mathrm{QSym}(R)$ for $\alpha \vDash n$. -/
def monomialQSym (R : Type*) [CommSemiring R] {n : ℕ} (α : Composition n) : QSym R :=
  ⟨monomialSeries R α, isQuasisymmetricSeries_monomialSeries R α,
    MvPowerSeries.IsHomogeneous.isBoundedDegree (isHomogeneous_monomialSeries R α)⟩

@[simp] theorem coeff_monomialQSym (R : Type*) [CommSemiring R] {n : ℕ} (α : Composition n)
    (u : ℕ+ →₀ ℕ) : MvPowerSeries.coeff u (monomialQSym R α : MvPowerSeries ℕ+ R) =
      if suppVals u = α.blocks then 1 else 0 := by rfl

@[simp] theorem monomialQSym_zero (R : Type*) [CommSemiring R] (α : Composition 0) :
    monomialQSym R α = 1 := by
  classical
  apply QSym.ext_coeff; intro u
  simp only [coeff_monomialQSym, α.blocks_eq_nil.mpr rfl, suppVals_eq_nil_iff,
    OneMemClass.coe_one, MvPowerSeries.coeff_one]

theorem monomialQSym_mem_homogeneous (R : Type*) [CommSemiring R] {n : ℕ} (α : Composition n) :
    (monomialQSym R α : MvPowerSeries ℕ+ R) ∈ QSymHomogeneous R n :=
  ⟨isQuasisymmetricSeries_monomialSeries R α, isHomogeneous_monomialSeries R α⟩

/-- `monomialQSym R α` viewed in `QSymHomogeneous R n`. -/
def monomialQSymHom (R : Type*) [CommSemiring R] {n : ℕ} (α : Composition n) :
    QSymHomogeneous R n := ⟨monomialQSym R α, monomialQSym_mem_homogeneous R α⟩

@[simp] theorem coe_monomialQSymHom (R : Type*) [CommSemiring R] {n : ℕ} (α : Composition n) :
    (monomialQSymHom R α : MvPowerSeries ℕ+ R) = (monomialQSym R α : MvPowerSeries ℕ+ R) := by rfl

@[simp] theorem toQSym_monomialQSymHom (R : Type*) [CommSemiring R] {n : ℕ} (α : Composition n) :
    QSymHomogeneous.toQSym R n (monomialQSymHom R α) = monomialQSym R α := by rfl

theorem monomialQSym_ne_zero (R : Type*) [CommSemiring R] [Nontrivial R] {n : ℕ}
    (α : Composition n) : monomialQSym R α ≠ 0 := fun h0 ↦ by
  have hc := congrArg (fun f : QSym R ↦ MvPowerSeries.coeff (canonicalFinsupp α) f.1) h0
  simp [coeff_monomialQSym, suppVals_canonicalFinsupp] at hc

/-- Subset-indexed monomial quasisymmetric function $M_{n, E} \in \mathrm{QSym}(R)$. -/
def monomialSubsetQSym (R : Type*) [CommSemiring R] (n : ℕ) (E : Finset ℕ) : QSym R :=
  if 0 < n then monomialQSym R (subsetToComp n E) else 1

/-- Definitional unfolding of `Quasisymmetric.monomialSubsetQSym`. -/
theorem monomialSubsetQSym_def (R : Type*) [CommSemiring R] (n : ℕ) (E : Finset ℕ) :
    monomialSubsetQSym R n E =
      if 0 < n then monomialQSym R (subsetToComp n E) else 1 := by rfl

@[simp] theorem monomialSubsetQSym_zero (R : Type*) [CommSemiring R] (E : Finset ℕ) :
    monomialSubsetQSym R 0 E = 1 := by simp [monomialSubsetQSym_def]

theorem monomialSubsetQSym_pos (R : Type*) [CommSemiring R] {n : ℕ} (hn : 0 < n)
    (E : Finset ℕ) : monomialSubsetQSym R n E = monomialQSym R (subsetToComp n E) := by
  simp [monomialSubsetQSym_def, hn]

@[simp] theorem monomialSubsetQSym_inter_Icc (R : Type*) [CommSemiring R] (n : ℕ) (E : Finset ℕ) :
    monomialSubsetQSym R n (E ∩ Finset.Icc 1 (n - 1)) = monomialSubsetQSym R n E := by
  by_cases hn : 0 < n
  · simp [monomialSubsetQSym_pos R hn]
  · obtain rfl : n = 0 := by omega
    simp

theorem monomialSubsetQSym_mem_homogeneous (R : Type*) [CommSemiring R] (n : ℕ) (E : Finset ℕ) :
    (monomialSubsetQSym R n E : MvPowerSeries ℕ+ R) ∈ QSymHomogeneous R n := by
  by_cases hn : 0 < n
  · rw [monomialSubsetQSym_pos R hn]; exact monomialQSym_mem_homogeneous R _
  · obtain rfl : n = 0 := by omega
    rw [monomialSubsetQSym_zero]; exact ⟨MvPowerSeries.isQuasisymmetricSeries_one,
      isHomogeneous_one⟩

/-- `monomialSubsetQSym R n E` viewed in `QSymHomogeneous R n`. -/
def monomialSubsetQSymHom (R : Type*) [CommSemiring R] (n : ℕ) (E : Finset ℕ) :
    QSymHomogeneous R n := ⟨monomialSubsetQSym R n E, monomialSubsetQSym_mem_homogeneous R n E⟩

@[simp] theorem coe_monomialSubsetQSymHom (R : Type*) [CommSemiring R] (n : ℕ) (E : Finset ℕ) :
    (monomialSubsetQSymHom R n E : MvPowerSeries ℕ+ R) =
      (monomialSubsetQSym R n E : MvPowerSeries ℕ+ R) := by rfl

@[simp] theorem toQSym_monomialSubsetQSymHom (R : Type*) [CommSemiring R] (n : ℕ) (E : Finset ℕ) :
    QSymHomogeneous.toQSym R n (monomialSubsetQSymHom R n E) = monomialSubsetQSym R n E := by rfl

private theorem eq_of_monotone_sum_single_eq {n : ℕ} {w₁ w₂ : Fin n → ℕ+}
    (hw₁ : Monotone w₁) (hw₂ : Monotone w₂)
    (heq : (∑ i : Fin n, Finsupp.single (w₁ i) 1) = ∑ i : Fin n, Finsupp.single (w₂ i) 1) :
    w₁ = w₂ := by
  have hlt : ∀ {u₁ u₂ : Fin n → ℕ+}, Monotone u₂ →
      (∑ i : Fin n, Finsupp.single (u₁ i) 1) = (∑ i : Fin n, Finsupp.single (u₂ i) 1) →
      ∀ i₀ : Fin n, (∀ j : Fin n, j < i₀ → u₁ j = u₂ j) → ¬ u₁ i₀ < u₂ i₀ := by
    intro u₁ u₂ hu₂ hu i₀ hmin hlt; let x := u₁ i₀
    have hcnt : ∀ w : Fin n → ℕ+, (∑ j : Fin n, Finsupp.single (w j) 1) x =
        (Finset.univ.filter (w · = x)).card := fun w ↦ by
      rw [Finset.sum_apply']; simp [Finsupp.single_apply, Finset.sum_boole, eq_comm]
    have hcard : (Finset.univ.filter (u₁ · = x)).card = (Finset.univ.filter (u₂ · = x)).card := by
      rw [← hcnt u₁, ← hcnt u₂, hu]
    have hss : Finset.univ.filter (u₂ · = x) ⊂ Finset.univ.filter (u₁ · = x) :=
      (Finset.ssubset_iff_of_subset fun j hj ↦ by
        have hw₂j : u₂ j = x := (Finset.mem_filter.mp hj).2
        have hjlt : j < i₀ := by
          by_contra hge; exact (lt_of_lt_of_le hlt (hu₂ (not_lt.mp hge))).ne hw₂j.symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hmin j hjlt).trans hw₂j⟩).mpr
        ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩,
          fun h ↦ hlt.ne (Finset.mem_filter.mp h).2.symm⟩
    exact (Finset.card_lt_card hss).ne hcard.symm
  by_contra hne; let S := Finset.univ.filter fun i : Fin n ↦ w₁ i ≠ w₂ i
  have hS : S.Nonempty := let ⟨i, hi⟩ := Function.ne_iff.mp hne; ⟨i, by simp [S, hi]⟩
  let i₀ := S.min' hS
  have hmin : ∀ j : Fin n, j < i₀ → w₁ j = w₂ j := fun j hj ↦ by
    by_contra hjne; exact absurd (S.min'_le j (by simp [S, hjne])) (not_le.mpr hj)
  rcases lt_or_gt_of_ne (Finset.mem_filter.mp (S.min'_mem hS)).2 with h12 | h21
  · exact hlt hw₂ heq i₀ hmin h12
  · exact hlt hw₁ heq.symm i₀ (fun j hj ↦ (hmin j hj).symm) h21

private theorem monotone_index_of_composition {n : ℕ} (α : Composition n) :
    Monotone α.index := fun i j hij ↦ by
  by_contra hlt
  have h1 : (j : ℕ) < α.sizeUpTo ((α.index j).1 + 1) := α.lt_sizeUpTo_index_succ j
  have h2 : α.sizeUpTo ((α.index j).1 + 1) ≤ α.sizeUpTo (α.index i).1 :=
    α.monotone_sizeUpTo (Nat.succ_le_of_lt (not_le.mp hlt))
  exact absurd hij (not_le.mpr (Fin.mk_lt_mk.mpr (lt_of_lt_of_le (lt_of_lt_of_le h1 h2)
    (α.sizeUpTo_index_le i))))

private theorem index_lt_succ_iff_mem_compToSubset {n : ℕ} (α : Composition n)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k < n) :
    α.index ⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk⟩ < α.index ⟨k, hk⟩ ↔
      k ∈ compToSubset α := by
  rw [compToSubset_eq_image_sizeUpTo, Finset.mem_image]; constructor
  · intro hlt; let i₁ : Fin n := ⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk⟩
    let i₂ : Fin n := ⟨k, hk⟩; let q := (α.index i₂).1
    have hq_pos : 1 ≤ q := by have : (α.index i₁).1 < q := hlt; omega
    have hle : α.sizeUpTo q ≤ k := α.sizeUpTo_index_le i₂
    have hlt_k : k - 1 < α.sizeUpTo q :=
      lt_of_lt_of_le (α.lt_sizeUpTo_index_succ i₁) (α.monotone_sizeUpTo (Nat.succ_le_of_lt hlt))
    exact ⟨q, Finset.mem_Ico.mpr ⟨hq_pos, (α.index i₂).2⟩, by omega⟩
  · rintro ⟨q, hq, rfl⟩; rw [Finset.mem_Ico] at hq
    let i₁ : Fin n := ⟨α.sizeUpTo q - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hk⟩
    let i₂ : Fin n := ⟨α.sizeUpTo q, hk⟩
    have h1 : (α.index i₁).1 < q := by
      by_contra hge
      have hc : α.sizeUpTo q ≤ α.sizeUpTo q - 1 :=
        (α.monotone_sizeUpTo (not_lt.mp hge)).trans (α.sizeUpTo_index_le i₁)
      have _hpos : 0 < α.sizeUpTo q := lt_of_lt_of_le (by
        simpa using α.sizeUpTo_strict_mono (by omega : 0 < α.length)) (α.monotone_sizeUpTo hq.1)
      omega
    have h2 : q ≤ (α.index i₂).1 := by
      by_contra hlt_q; exact lt_irrefl (α.sizeUpTo q)
        (lt_of_lt_of_le (α.lt_sizeUpTo_index_succ i₂)
          (α.monotone_sizeUpTo (Nat.succ_le_of_lt (not_le.mp hlt_q))))
    exact Fin.mk_lt_mk.mpr (lt_of_lt_of_le h1 h2)

private theorem canonicalTuple_of_degree_eq {n : ℕ} {u : ℕ+ →₀ ℕ} (hdeg : u.degree = n) :
    ∃ w : Fin n → ℕ+, Monotone w ∧ (∑ i : Fin n, Finsupp.single (w i) 1) = u ∧
      ∀ k ∈ Finset.Icc 1 (n - 1), ∀ hk : k < n,
        (w ⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk⟩ < w ⟨k, hk⟩ ↔
          k ∈ compToSubset (hdeg ▸ compOfFinsupp u)) := by
  subst hdeg; set α := compOfFinsupp u; set s := u.support.sort (· ≤ ·)
  have hlen_s : s.length = α.length := by simp [s, α]
  let w : Fin u.degree → ℕ+ := fun i ↦ s[(α.index i).1]'(lt_of_lt_of_eq (α.index i).2 hlen_s.symm)
  have hs_pair := u.support.sortedLT_sort.pairwise
  have hw_mono : Monotone w := fun i j hij ↦ by
    rcases eq_or_lt_of_le (monotone_index_of_composition α hij) with heq | hlt
    · simp [w, heq]
    · exact (List.pairwise_iff_getElem.mp hs_pair _ _ _ _ hlt).le
  have hw_sum : (∑ i : Fin u.degree, Finsupp.single (w i) 1) = u := by
    rw [← Composition.sum_sum_apply_embedding (fun i ↦ Finsupp.single (w i) 1) α]
    have hinner : ∀ q : Fin α.length,
        (∑ j : Fin (α.blocksFun q), Finsupp.single (w (α.embedding q j)) 1) =
          Finsupp.single (s[q.1]'(lt_of_lt_of_eq q.2 hlen_s.symm))
            (u (s[q.1]'(lt_of_lt_of_eq q.2 hlen_s.symm))) := fun q ↦ by
      have hidx : ∀ j : Fin (α.blocksFun q),
          w (α.embedding q j) = s[q.1]'(lt_of_lt_of_eq q.2 hlen_s.symm) :=
        fun j ↦ by simp [w, α.index_embedding]
      simp only [hidx, Finset.sum_const, Finset.card_fin, Finsupp.smul_single,
        smul_eq_mul, mul_one]
      have hblock : α.blocksFun q = u (s[q.1]'(lt_of_lt_of_eq q.2 hlen_s.symm)) := by
        simp [α, Composition.blocksFun, suppVals_def, s]
      rw [hblock]
    simp_rw [hinner, ← Equiv.sum_comp (finCongr hlen_s.symm).symm]
    exact MvPowerSeries.list_sum_single_eq_finsupp u
  refine ⟨w, hw_mono, hw_sum, fun k hk_mem hk ↦ ?_⟩
  rw [Finset.mem_Icc] at hk_mem; rw [← index_lt_succ_iff_mem_compToSubset α hk_mem.1 hk]
  refine ⟨fun hw_lt ↦ ?_, fun hidx_lt ↦ List.pairwise_iff_getElem.mp hs_pair _ _ _ _ hidx_lt⟩
  by_contra hnot
  have heq : α.index ⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk⟩ = α.index ⟨k, hk⟩ :=
    le_antisymm (monotone_index_of_composition α (Fin.mk_le_mk.mpr (Nat.sub_le k 1)))
      (not_lt.mp hnot)
  exact absurd hw_lt (not_lt.mpr (by dsimp only [w]; rw [heq] :
    w ⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk⟩ = w ⟨k, hk⟩).symm.le)

private abbrev AscentTuple (n : ℕ) (E : Finset ℕ) (u : ℕ+ →₀ ℕ) : Type :=
  {w : Fin n → ℕ+ // Monotone w ∧ (∀ k ∈ E ∩ Finset.Icc 1 (n - 1), ∀ hk : k < n,
    w ⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk⟩ < w ⟨k, hk⟩) ∧
    (∑ i : Fin n, Finsupp.single (w i) 1) = u}

private def fundamentalSeries (R : Type*) [CommSemiring R] (n : ℕ) (E : Finset ℕ) :
    MvPowerSeries ℕ+ R := fun u ↦ (Nat.card (AscentTuple n E u) : R)

private theorem coeff_fundamentalSeries_zero (R : Type*) [CommSemiring R] (E : Finset ℕ)
    (u : ℕ+ →₀ ℕ) : MvPowerSeries.coeff u (fundamentalSeries R 0 E) =
      MvPowerSeries.coeff u (1 : MvPowerSeries ℕ+ R) := by
  classical
  rw [MvPowerSeries.coeff_one]; change (Nat.card (AscentTuple 0 E u) : R) = if u = 0 then 1 else 0
  by_cases hu : u = 0
  · subst hu; rw [Nat.card_eq_one_iff_exists.mpr ⟨⟨Fin.elim0, fun i ↦ Fin.elim0 i,
      fun _ hk ↦ by simp at hk, by simp⟩, fun _ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩,
      Nat.cast_one, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · rw [@Nat.card_of_isEmpty _ ⟨fun ⟨_, _, _, hs⟩ ↦ hu (by simpa using hs.symm)⟩,
      Nat.cast_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hu]

private theorem coeff_fundamentalSeries_pos (R : Type*) [CommSemiring R] {n : ℕ} (hn : 0 < n)
    (E : Finset ℕ) (u : ℕ+ →₀ ℕ) : MvPowerSeries.coeff u (fundamentalSeries R n E) =
      ∑ L ∈ (Finset.Icc 1 (n - 1)).powerset with E ∩ Finset.Icc 1 (n - 1) ⊆ L,
        MvPowerSeries.coeff u (monomialSubsetQSym R n L : MvPowerSeries ℕ+ R) := by
  classical
  change (Nat.card (AscentTuple n E u) : R) = _
  by_cases hdeg : u.degree = n
  · obtain ⟨w₀, hw₀_mono, hw₀_sum, hw₀_asc⟩ := canonicalTuple_of_degree_eq hdeg
    let α : Composition n := hdeg ▸ compOfFinsupp u; let K : Finset ℕ := compToSubset α
    have hK_mem := Finset.mem_powerset.mpr (compToSubset_subset_Icc α)
    have hterm : ∀ L ∈ (Finset.Icc 1 (n - 1)).powerset,
        MvPowerSeries.coeff u (monomialSubsetQSym R n L : MvPowerSeries ℕ+ R) =
          if L = K then 1 else 0 := fun L hL ↦ by
      rw [monomialSubsetQSym_pos R hn, coeff_monomialQSym]
      have hblocks : suppVals u = (subsetToComp n L).blocks ↔ L = K := by
        have hα : α.blocks = suppVals u := by subst hdeg; rfl
        rw [← hα, ← Composition.ext_iff]
        exact ⟨fun hc ↦ by
          simpa [K, compToSubset_subsetToComp_of_subset (Finset.mem_powerset.mp hL)] using
            (congrArg compToSubset hc).symm,
          fun hLK ↦ by rw [hLK]; exact (subsetToComp_compToSubset α).symm⟩
      simp only [hblocks]
    by_cases hEK : E ∩ Finset.Icc 1 (n - 1) ⊆ K
    · have hrhs : (∑ L ∈ (Finset.Icc 1 (n - 1)).powerset with E ∩ Finset.Icc 1 (n - 1) ⊆ L,
          MvPowerSeries.coeff u (monomialSubsetQSym R n L : MvPowerSeries ℕ+ R)) = 1 := by
        rw [Finset.sum_eq_single K (fun L hL hLne ↦ by
          rw [hterm L (Finset.mem_filter.mp hL).1, ite_eq_right_iff.mpr fun h ↦ absurd h hLne])
          (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨hK_mem, hEK⟩) hnot)]
        simp [hterm K hK_mem]
      have huniq : ∃ x : AscentTuple n E u, ∀ y, y = x :=
        ⟨⟨w₀, hw₀_mono, fun k hk hkn ↦ (hw₀_asc k (Finset.mem_inter.mp hk).2 hkn).mpr (hEK hk),
          hw₀_sum⟩, fun ⟨w, hw_m, _, hw_s⟩ ↦
          Subtype.ext (eq_of_monotone_sum_single_eq hw_m hw₀_mono (hw_s.trans hw₀_sum.symm))⟩
      rw [hrhs, Nat.card_eq_one_iff_exists.mpr huniq, Nat.cast_one]
    · have hrhs : (∑ L ∈ (Finset.Icc 1 (n - 1)).powerset with E ∩ Finset.Icc 1 (n - 1) ⊆ L,
          MvPowerSeries.coeff u (monomialSubsetQSym R n L : MvPowerSeries ℕ+ R)) = 0 :=
        Finset.sum_eq_zero fun L hL ↦ by
          have hL' := Finset.mem_filter.mp hL
          rw [hterm L hL'.1, ite_eq_right_iff.mpr fun (hLK : L = K) ↦ absurd (hLK ▸ hL'.2) hEK]
      have hemp : IsEmpty (AscentTuple n E u) := ⟨fun ⟨w, hw_m, hw_c, hw_s⟩ ↦ hEK fun k hk ↦ by
        have hw_eq := eq_of_monotone_sum_single_eq hw_m hw₀_mono (hw_s.trans hw₀_sum.symm)
        have hk_Icc := Finset.mem_Icc.mp (Finset.mem_inter.mp hk).2; have hkn : k < n := by omega
        exact (hw₀_asc k (Finset.mem_inter.mp hk).2 hkn).mp (hw_eq ▸ hw_c k hk hkn)⟩
      rw [hrhs, Nat.card_of_isEmpty, Nat.cast_zero]
  · rw [@Nat.card_of_isEmpty _ ⟨fun ⟨_, _, _, hw_s⟩ ↦ hdeg (by
      have hsum_deg := congrArg Finsupp.degree hw_s; simpa using hsum_deg.symm)⟩,
      Nat.cast_zero, Eq.comm]
    refine Finset.sum_eq_zero fun L _ ↦ ?_; rw [monomialSubsetQSym_pos R hn]
    exact MvPowerSeries.IsHomogeneous.coeff_eq_zero
      (isHomogeneous_monomialSeries R (subsetToComp n L)) hdeg

private theorem fundamentalSeries_mem_QSym (R : Type*) [CommSemiring R] (n : ℕ)
    (E : Finset ℕ) : fundamentalSeries R n E ∈ QSym R := by
  by_cases hn : 0 < n
  · have heq : fundamentalSeries R n E =
        ((∑ L ∈ (Finset.Icc 1 (n - 1)).powerset with E ∩ Finset.Icc 1 (n - 1) ⊆ L,
          monomialSubsetQSym R n L : QSym R) : MvPowerSeries ℕ+ R) := by
      ext u; change MvPowerSeries.coeff u (fundamentalSeries R n E) = MvPowerSeries.coeff u
        ((QSym R).val (∑ L ∈ (Finset.Icc 1 (n - 1)).powerset with E ∩ Finset.Icc 1 (n - 1) ⊆ L,
          monomialSubsetQSym R n L))
      rw [map_sum, map_sum]; exact coeff_fundamentalSeries_pos R hn E u
    rw [heq]; exact SetLike.coe_mem _
  · obtain rfl : n = 0 := by omega
    rw [show fundamentalSeries R 0 E = 1 from
      MvPowerSeries.ext (coeff_fundamentalSeries_zero R E)]; exact one_mem (QSym R)

/-- Fundamental quasisymmetric function $F_{n, E} \in \mathrm{QSym}(R)$ (with $F_{0, E} = 1$). -/
def fundamentalSubsetQSym (R : Type*) [CommSemiring R] (n : ℕ) (E : Finset ℕ) : QSym R :=
  ⟨fundamentalSeries R n E, fundamentalSeries_mem_QSym R n E⟩

@[simp] theorem fundamentalSubsetQSym_zero (R : Type*) [CommSemiring R] (E : Finset ℕ) :
    fundamentalSubsetQSym R 0 E = 1 := QSym.ext_coeff fun u ↦ coeff_fundamentalSeries_zero R E u

@[simp] theorem fundamentalSubsetQSym_inter_Icc (R : Type*) [CommSemiring R] (n : ℕ)
    (E : Finset ℕ) :
    fundamentalSubsetQSym R n (E ∩ Finset.Icc 1 (n - 1)) = fundamentalSubsetQSym R n E := by
  apply QSym.ext_coeff; intro u
  change (Nat.card (AscentTuple n (E ∩ Finset.Icc 1 (n - 1)) u) : R) =
    (Nat.card (AscentTuple n E u) : R)
  simp only [AscentTuple, Finset.inter_assoc, Finset.inter_self]

theorem coeff_fundamentalSubsetQSym_eq_natCard (R : Type*) [CommSemiring R] (n : ℕ)
    (E : Finset ℕ) (u : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff u (fundamentalSubsetQSym R n E : MvPowerSeries ℕ+ R) =
      (Nat.card {w : Fin n → ℕ+ // Monotone w ∧ (∀ k ∈ E ∩ Finset.Icc 1 (n - 1), ∀ hk : k < n,
        w ⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk⟩ < w ⟨k, hk⟩) ∧
        (∑ i : Fin n, Finsupp.single (w i) 1) = u} : R) := by rfl

/-- Exact monomial coefficient formula for $F_{n, E}$ when $E \subseteq [n - 1]$. -/
theorem coeff_fundamentalSubsetQSym_eq_card (R : Type*) [CommSemiring R] {n : ℕ}
    {E : Finset ℕ} (hE : E ⊆ Finset.Icc 1 (n - 1)) (u : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff u (fundamentalSubsetQSym R n E : MvPowerSeries ℕ+ R) =
      (Nat.card {w : Fin n → ℕ+ // Monotone w ∧ (∀ k ∈ E, ∃ hk : k < n, 1 ≤ k →
        w ⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk⟩ < w ⟨k, hk⟩) ∧
        (∑ i : Fin n, Finsupp.single (w i) 1) = u} : R) := by
  rw [coeff_fundamentalSubsetQSym_eq_natCard]; congr 1; apply Nat.card_congr
  refine ⟨fun ⟨w, hm, hc, hs⟩ ↦ ⟨w, hm, fun k hk ↦ ?_, hs⟩,
    fun ⟨w, hm, hc, hs⟩ ↦ ⟨w, hm, fun k hk _ ↦ ?_, hs⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · have hk' := Finset.mem_Icc.mp (hE hk)
    exact ⟨by omega, fun _ ↦ hc k (Finset.mem_inter.mpr ⟨hk, hE hk⟩) (by omega)⟩
  · exact (hc k (Finset.mem_inter.mp hk).1).2 (Finset.mem_Icc.mp (Finset.mem_inter.mp hk).2).1

/-- Expansion $F_{n, E} = \sum_{E \subseteq L \subseteq [n - 1]} M_{n, L}$ for `0 < n` and
$E \subseteq [n - 1]$. -/
theorem fundamentalSubsetQSym_eq_sum_monomialSubsetQSym (R : Type*) [CommSemiring R]
    {n : ℕ} (hn : 0 < n) {E : Finset ℕ} (hE : E ⊆ Finset.Icc 1 (n - 1)) :
    fundamentalSubsetQSym R n E =
      ∑ L ∈ (Finset.Icc 1 (n - 1)).powerset with E ⊆ L, monomialSubsetQSym R n L := by
  apply QSym.ext_coeff; intro u
  change MvPowerSeries.coeff u (fundamentalSeries R n E) = MvPowerSeries.coeff u ((QSym R).val
    (∑ L ∈ (Finset.Icc 1 (n - 1)).powerset with E ⊆ L, monomialSubsetQSym R n L))
  rw [map_sum, map_sum]
  have h1 := coeff_fundamentalSeries_pos R hn E u; rwa [Finset.inter_eq_left.mpr hE] at h1

theorem fundamentalSubsetQSym_mem_homogeneous (R : Type*) [CommSemiring R] (n : ℕ)
    (E : Finset ℕ) :
    (fundamentalSubsetQSym R n E : MvPowerSeries ℕ+ R) ∈ QSymHomogeneous R n := by
  by_cases hn : 0 < n
  · rw [← fundamentalSubsetQSym_inter_Icc,
      fundamentalSubsetQSym_eq_sum_monomialSubsetQSym R hn Finset.inter_subset_right]
    change ((QSym R).val _) ∈ QSymHomogeneous R n; rw [map_sum]
    exact Submodule.sum_mem _ fun L _ ↦ monomialSubsetQSym_mem_homogeneous R n L
  · obtain rfl : n = 0 := by omega
    rw [fundamentalSubsetQSym_zero]; exact ⟨MvPowerSeries.isQuasisymmetricSeries_one,
      isHomogeneous_one⟩

/-- `fundamentalSubsetQSym R n E` viewed in `QSymHomogeneous R n`. -/
def fundamentalSubsetQSymHom (R : Type*) [CommSemiring R] (n : ℕ) (E : Finset ℕ) :
    QSymHomogeneous R n :=
  ⟨fundamentalSubsetQSym R n E, fundamentalSubsetQSym_mem_homogeneous R n E⟩

@[simp] theorem coe_fundamentalSubsetQSymHom (R : Type*) [CommSemiring R] (n : ℕ) (E : Finset ℕ) :
    (fundamentalSubsetQSymHom R n E : MvPowerSeries ℕ+ R) =
      (fundamentalSubsetQSym R n E : MvPowerSeries ℕ+ R) := by rfl

@[simp] theorem toQSym_fundamentalSubsetQSymHom (R : Type*) [CommSemiring R] (n : ℕ)
    (E : Finset ℕ) : QSymHomogeneous.toQSym R n (fundamentalSubsetQSymHom R n E) =
      fundamentalSubsetQSym R n E := by rfl

/-- Fundamental quasisymmetric function $F_\alpha \in \mathrm{QSym}(R)$ for $\alpha \vDash n$. -/
def fundamentalQSym (R : Type*) [CommSemiring R] {n : ℕ} (α : Composition n) : QSym R :=
  if _hn : 0 < n then fundamentalSubsetQSym R n (compToSubset α) else 1

/-- Definitional unfolding of `Quasisymmetric.fundamentalQSym`. -/
theorem fundamentalQSym_def (R : Type*) [CommSemiring R] {n : ℕ} (α : Composition n) :
    fundamentalQSym R α =
      if _hn : 0 < n then fundamentalSubsetQSym R n (compToSubset α) else 1 := by rfl

@[simp] theorem fundamentalQSym_zero (R : Type*) [CommSemiring R] (α : Composition 0) :
    fundamentalQSym R α = 1 := by simp [fundamentalQSym_def]

theorem fundamentalQSym_pos (R : Type*) [CommSemiring R] {n : ℕ} (hn : 0 < n)
    (α : Composition n) : fundamentalQSym R α = fundamentalSubsetQSym R n (compToSubset α) := by
  simp [fundamentalQSym_def, hn]

theorem fundamentalQSym_mem_homogeneous (R : Type*) [CommSemiring R] {n : ℕ}
    (α : Composition n) : (fundamentalQSym R α : MvPowerSeries ℕ+ R) ∈ QSymHomogeneous R n := by
  by_cases hn : 0 < n
  · rw [fundamentalQSym_pos R hn]; exact fundamentalSubsetQSym_mem_homogeneous R n _
  · obtain rfl : n = 0 := by omega
    rw [fundamentalQSym_zero]; exact ⟨MvPowerSeries.isQuasisymmetricSeries_one, isHomogeneous_one⟩

private theorem sum_powerset_subset_swap {M : Type*} [AddCommMonoid M]
    (U E : Finset ℕ) (f : Finset ℕ → Finset ℕ → M) :
    (∑ L ∈ U.powerset with E ⊆ L, ∑ K ∈ U.powerset with L ⊆ K, f L K) =
      ∑ K ∈ U.powerset with E ⊆ K, ∑ L ∈ U.powerset with E ⊆ L ∧ L ⊆ K, f L K := by
  have h1 : ∀ L, (if E ⊆ L then ∑ K ∈ U.powerset, if L ⊆ K then f L K else 0 else 0) =
      ∑ K ∈ U.powerset, if E ⊆ L ∧ L ⊆ K then f L K else 0 :=
    fun L ↦ by by_cases hEL : E ⊆ L <;> simp [hEL]
  have h2 : ∀ K, (if E ⊆ K then ∑ L ∈ U.powerset, if E ⊆ L ∧ L ⊆ K then f L K else 0 else 0) =
      ∑ L ∈ U.powerset, if E ⊆ L ∧ L ⊆ K then f L K else 0 := fun K ↦ by
    by_cases hEK : E ⊆ K <;> [simp [hEK]; (simp only [hEK, ↓reduceIte]; exact (Finset.sum_eq_zero
      fun L _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h.1.trans h.2) hEK).symm)]
  simp only [Finset.sum_filter, h1, h2]; exact Finset.sum_comm

private theorem sum_powerset_filter_sdiff_image {M : Type*} [AddCommMonoid M]
    {U E : Finset ℕ} (hE : E ⊆ U) (f : Finset ℕ → M) :
    (∑ L ∈ U.powerset with E ⊆ L, f (L \ E)) = ∑ S ∈ (U \ E).powerset, f S :=
  Finset.sum_nbij' (· \ E) (E ∪ ·)
    (fun _ hL ↦ Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hL).1) le_rfl))
    (fun _ hS ↦ Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset hE
      ((Finset.mem_powerset.mp hS).trans Finset.sdiff_subset)), Finset.subset_union_left⟩)
    (fun _ hL ↦ Finset.union_sdiff_of_subset (Finset.mem_filter.mp hL).2)
    (fun _ hS ↦ Finset.union_sdiff_cancel_left
      (disjoint_sdiff_self_right.mono_right (Finset.mem_powerset.mp hS))) fun _ _ ↦ rfl

private theorem sum_filter_powerset_neg_one_pow (useSdiff : Bool) {U E K : Finset ℕ}
    (hEK : E ⊆ K) (hKU : K ⊆ U) :
    (∑ L ∈ U.powerset with E ⊆ L ∧ L ⊆ K,
      (-1 : ℤ) ^ (if useSdiff then (K \ L).card else (L \ E).card)) = if K = E then 1 else 0 := by
  have hiff : K \ E = ∅ ↔ K = E :=
    Finset.sdiff_eq_empty_iff_subset.trans ⟨fun hKE ↦ le_antisymm hKE hEK, fun h ↦ h ▸ le_rfl⟩
  have hcard : (∑ S ∈ (K \ E).powerset, (-1 : ℤ) ^ S.card) = if K = E then 1 else 0 := by
    rw [Finset.sum_powerset_neg_one_pow_card]; simp only [hiff]
  rw [← hcard]; cases useSdiff
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact Finset.sum_nbij' (· \ E) (E ∪ ·)
      (fun _ hL ↦ Finset.mem_powerset.mpr
        (Finset.sdiff_subset_sdiff (Finset.mem_filter.mp hL).2.2 le_rfl))
      (fun _ hS ↦ Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset
        (hEK.trans hKU) ((Finset.mem_powerset.mp hS).trans Finset.sdiff_subset |>.trans hKU)),
        Finset.subset_union_left,
        Finset.union_subset hEK ((Finset.mem_powerset.mp hS).trans Finset.sdiff_subset)⟩)
      (fun _ hL ↦ Finset.union_sdiff_of_subset (Finset.mem_filter.mp hL).2.1)
      (fun _ hS ↦ Finset.union_sdiff_cancel_left
        (disjoint_sdiff_self_right.mono_right (Finset.mem_powerset.mp hS))) fun _ _ ↦ rfl
  · simp only [↓reduceIte]
    exact Finset.sum_nbij' (K \ ·) (K \ ·)
      (fun _ hL ↦ Finset.mem_powerset.mpr
        (Finset.sdiff_subset_sdiff le_rfl (Finset.mem_filter.mp hL).2.1))
      (fun _ hS ↦ Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans hKU),
        Finset.subset_sdiff.mpr ⟨hEK, disjoint_sdiff_self_right.mono_right
          (Finset.mem_powerset.mp hS)⟩, Finset.sdiff_subset⟩)
      (fun _ hL ↦ Finset.sdiff_sdiff_eq_self (Finset.mem_filter.mp hL).2.2)
      (fun _ hS ↦ Finset.sdiff_sdiff_eq_self
        ((Finset.mem_powerset.mp hS).trans Finset.sdiff_subset)) fun _ _ ↦ rfl

private theorem sum_powerset_mobius_cancel {M : Type*} [AddCommGroup M]
    (useSdiff : Bool) {U E : Finset ℕ} (hE : E ⊆ U) (b : Finset ℕ → M) :
    (∑ L ∈ U.powerset with E ⊆ L, ∑ K ∈ U.powerset with L ⊆ K,
      ((-1 : ℤ) ^ (if useSdiff then (K \ L).card else (L \ E).card)) • b K) = b E := by
  rw [sum_powerset_subset_swap, Finset.sum_eq_single E]
  · simp_rw [← Finset.sum_smul]
    rw [sum_filter_powerset_neg_one_pow useSdiff le_rfl hE,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_zsmul]
  · intro K hK hKE; have hK' := Finset.mem_filter.mp hK; simp_rw [← Finset.sum_smul]
    rw [sum_filter_powerset_neg_one_pow useSdiff hK'.2 (Finset.mem_powerset.mp hK'.1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hKE), zero_zsmul]
  · exact fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hE, le_rfl⟩) hnot

/-- M\"obius inversion $M_{n, E} = \sum_{E \subseteq L \subseteq [n - 1]} (-1)^{|L \setminus E|}
F_{n, L}$ for `0 < n` and $E \subseteq [n - 1]$. -/
theorem monomialSubsetQSym_eq_sum_fundamentalSubsetQSym (R : Type*) [CommRing R]
    {n : ℕ} (hn : 0 < n) {E : Finset ℕ} (hE : E ⊆ Finset.Icc 1 (n - 1)) :
    monomialSubsetQSym R n E = ∑ L ∈ (Finset.Icc 1 (n - 1)).powerset with E ⊆ L,
        ((-1 : ℤ) ^ (L \ E).card) • fundamentalSubsetQSym R n L := by
  have hsub : ∀ L ∈ (Finset.Icc 1 (n - 1)).powerset.filter (E ⊆ ·),
      ((-1 : ℤ) ^ (L \ E).card) • fundamentalSubsetQSym R n L =
        ∑ K ∈ (Finset.Icc 1 (n - 1)).powerset with L ⊆ K,
          ((-1 : ℤ) ^ (L \ E).card) • monomialSubsetQSym R n K := fun L hL ↦ by
    rw [fundamentalSubsetQSym_eq_sum_monomialSubsetQSym R hn
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hL).1)]
    simp only [zsmul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl hsub]
  exact (sum_powerset_mobius_cancel false hE (monomialSubsetQSym R n)).symm

/-! ### Free `R`-Module Bases of `QSymHomogeneous R n` -/

private def monomialCoordEquiv (R : Type*) [CommSemiring R] (n : ℕ) :
    QSymHomogeneous R n ≃ₗ[R] (Composition n → R) where
  toFun f α := MvPowerSeries.coeff (canonicalFinsupp α) (f : MvPowerSeries ℕ+ R)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  invFun c := ∑ α : Composition n, c α • monomialQSymHom R α
  left_inv f := by
    apply QSymHomogeneous.ext_coeff; intro u; rw [Submodule.coe_sum, map_sum]
    by_cases hdeg : u.degree = n
    · let β : Composition n := hdeg ▸ compOfFinsupp u
      have hsupp : suppVals u = β.blocks := by subst hdeg; rfl
      rw [Finset.sum_eq_single β (fun α _ hαβ ↦ by
        simp only [SetLike.val_smul, coe_monomialQSymHom, map_smul, coeff_monomialQSym, hsupp]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (Composition.ext_iff.mpr h.symm) hαβ, smul_zero])
        (fun hnot ↦ absurd (Finset.mem_univ β) hnot)]
      simp only [SetLike.val_smul, coe_monomialQSymHom, map_smul, coeff_monomialQSym,
        hsupp, smul_eq_mul, ↓reduceIte, mul_one]
      exact (QSymHomogeneous.isQuasisymmetricSeries f).coeff_eq_of_suppVals_eq
        ((suppVals_canonicalFinsupp β).trans hsupp.symm)
    · rw [MvPowerSeries.IsHomogeneous.coeff_eq_zero (QSymHomogeneous.isHomogeneous f) hdeg,
        Eq.comm, Finset.sum_eq_zero]; intro α _
      have hm0 := MvPowerSeries.IsHomogeneous.coeff_eq_zero
        (monomialQSym_mem_homogeneous R α).2 hdeg
      simp only [SetLike.val_smul, coe_monomialQSymHom, map_smul, hm0, smul_zero]
  right_inv c := by
    ext β; simp only [Submodule.coe_sum, SetLike.val_smul, coe_monomialQSymHom, map_sum,
      map_smul, coeff_monomialQSym, suppVals_canonicalFinsupp, smul_eq_mul]
    rw [Finset.sum_eq_single β (fun _ _ hαβ ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (Composition.ext_iff.mpr h.symm) hαβ, mul_zero])
      (fun hnot ↦ absurd (Finset.mem_univ β) hnot)]; simp

/-- The monomial basis $\{M_\alpha\}_{\alpha \in \mathrm{Comp}_n}$ of $\mathrm{QSym}_n(R)$. -/
def monomialQSymBasis (R : Type*) [CommSemiring R] (n : ℕ) :
    Module.Basis (Composition n) R (QSymHomogeneous R n) :=
  Module.Basis.ofEquivFun (monomialCoordEquiv R n)

@[simp] theorem monomialQSymBasis_apply (R : Type*) [CommSemiring R] (n : ℕ) (α : Composition n) :
    monomialQSymBasis R n α = monomialQSymHom R α := by
  classical
  rw [monomialQSymBasis, Module.Basis.coe_ofEquivFun]
  change ∑ β : Composition n, ((Pi.single α (1 : R) : Composition n → R) β) •
      monomialQSymHom R β = monomialQSymHom R α
  rw [Finset.sum_eq_single α (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ α) h)]
  simp

@[simp] theorem monomialQSymBasis_repr_apply (R : Type*) [CommSemiring R] (n : ℕ)
    (f : QSymHomogeneous R n) (α : Composition n) :
    (monomialQSymBasis R n).repr f α =
      MvPowerSeries.coeff (canonicalFinsupp α) (f : MvPowerSeries ℕ+ R) := by rfl

/-- Subset-indexed monomial basis $\{M_{n, E}\}_{E \subseteq [n - 1]}$ of $\mathrm{QSym}_n(R)$. -/
def monomialSubsetQSymBasis (R : Type*) [CommSemiring R] {n : ℕ} (_hn : 0 < n) :
    Module.Basis {E : Finset ℕ // E ⊆ Finset.Icc 1 (n - 1)} R (QSymHomogeneous R n) :=
  (monomialQSymBasis R n).reindex (subsetIccCompEquiv n).symm

@[simp] theorem monomialSubsetQSymBasis_apply (R : Type*) [CommSemiring R] {n : ℕ} (hn : 0 < n)
    (E : {E : Finset ℕ // E ⊆ Finset.Icc 1 (n - 1)}) :
    monomialSubsetQSymBasis R hn E = monomialSubsetQSymHom R n E.1 := by
  rw [monomialSubsetQSymBasis, Module.Basis.reindex_apply, Equiv.symm_symm,
    monomialQSymBasis_apply, subsetIccCompEquiv_apply]
  apply QSymHomogeneous.ext_coeff; intro u; simp [monomialSubsetQSym_pos R hn]

private def fundamentalTransition (R : Type*) [CommRing R] {n : ℕ} (hn : 0 < n) :
    QSymHomogeneous R n ≃ₗ[R] QSymHomogeneous R n :=
  let U := Finset.Icc 1 (n - 1); let b := monomialSubsetQSymBasis R hn
  let Φ := b.constr R fun E ↦ fundamentalSubsetQSymHom R n E.1
  let Ψ := b.constr R fun E ↦
    ∑ L ∈ U.powerset with E.1 ⊆ L, ((-1 : ℤ) ^ (L \ E.1).card) • monomialSubsetQSymHom R n L
  have hΦ_m : ∀ L ∈ U.powerset, Φ (monomialSubsetQSymHom R n L) =
      fundamentalSubsetQSymHom R n L := fun L hL ↦ by
    have hL' : L ⊆ U := Finset.mem_powerset.mp hL
    rw [← monomialSubsetQSymBasis_apply R hn ⟨L, hL'⟩]; exact b.constr_basis R _ ⟨L, hL'⟩
  have hΦΨ : Φ.comp Ψ = LinearMap.id := b.ext fun E ↦ by
    apply QSymHomogeneous.toQSym_injective n
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Ψ, Module.Basis.constr_basis, map_sum,
      map_zsmul]
    rw [Finset.sum_congr rfl fun L hL ↦ by
      rw [hΦ_m L (Finset.mem_filter.mp hL).1, toQSym_fundamentalSubsetQSymHom],
      monomialSubsetQSymBasis_apply, toQSym_monomialSubsetQSymHom]
    exact (monomialSubsetQSym_eq_sum_fundamentalSubsetQSym R hn E.2).symm
  have hΨΦ : Ψ.comp Φ = LinearMap.id := b.ext fun E ↦ by
    apply QSymHomogeneous.toQSym_injective n
    have hΦE : Φ (b E) = ∑ L ∈ U.powerset with E.1 ⊆ L, monomialSubsetQSymHom R n L := by
      apply QSymHomogeneous.toQSym_injective n
      simp only [Φ, Module.Basis.constr_basis, toQSym_fundamentalSubsetQSymHom, map_sum,
        toQSym_monomialSubsetQSymHom]
      exact fundamentalSubsetQSym_eq_sum_monomialSubsetQSym R hn E.2
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hΦE, map_sum]
    have hΨ_m : ∀ L ∈ U.powerset, QSymHomogeneous.toQSym R n (Ψ (monomialSubsetQSymHom R n L)) =
        ∑ K ∈ U.powerset with L ⊆ K, ((-1 : ℤ) ^ (K \ L).card) • monomialSubsetQSym R n K :=
      fun L hL ↦ by
        have hL' : L ⊆ U := Finset.mem_powerset.mp hL
        rw [← monomialSubsetQSymBasis_apply R hn ⟨L, hL'⟩]
        change QSymHomogeneous.toQSym R n (Ψ (b ⟨L, hL'⟩)) = _
        dsimp only [Ψ]; rw [b.constr_basis]
        simp only [map_sum, map_zsmul, toQSym_monomialSubsetQSymHom]
    rw [Finset.sum_congr rfl fun L hL ↦ hΨ_m L (Finset.mem_filter.mp hL).1,
      monomialSubsetQSymBasis_apply, toQSym_monomialSubsetQSymHom]
    exact sum_powerset_mobius_cancel true E.2 (monomialSubsetQSym R n)
  LinearEquiv.ofLinearMap Φ Ψ hΦΨ hΨΦ

/-- Fundamental basis $\{F_{n, E}\}_{E \subseteq [n - 1]}$ of $\mathrm{QSym}_n(R)$. -/
def fundamentalSubsetQSymBasis (R : Type*) [CommRing R] {n : ℕ} (hn : 0 < n) :
    Module.Basis {E : Finset ℕ // E ⊆ Finset.Icc 1 (n - 1)} R (QSymHomogeneous R n) :=
  (monomialSubsetQSymBasis R hn).map (fundamentalTransition R hn)

@[simp] theorem fundamentalSubsetQSymBasis_apply (R : Type*) [CommRing R] {n : ℕ} (hn : 0 < n)
    (E : {E : Finset ℕ // E ⊆ Finset.Icc 1 (n - 1)}) :
    fundamentalSubsetQSymBasis R hn E = fundamentalSubsetQSymHom R n E.1 := by
  rw [fundamentalSubsetQSymBasis, Module.Basis.map_apply]
  exact (monomialSubsetQSymBasis R hn).constr_basis R _ E

/-! ### Principal Specialization and Concrete Checks -/

/-- The finite set `{1, ..., m} ⊆ ℕ+` of the first `m` positive integer indeterminates. -/
def pnatIcc (m : ℕ) : Finset ℕ+ := (Finset.range m).map
  ⟨fun k ↦ ⟨k + 1, Nat.succ_pos k⟩, fun _ _ h ↦ by simpa using congrArg PNat.val h⟩

@[simp] theorem mem_pnatIcc {m : ℕ} {x : ℕ+} : x ∈ pnatIcc m ↔ (x : ℕ) ≤ m := by
  simp only [pnatIcc, Finset.mem_map, Finset.mem_range]
  refine ⟨fun ⟨k, hk, hkx⟩ ↦ ?_, fun hxm ↦ ⟨(x : ℕ) - 1, ?_, ?_⟩⟩
  · have h1 : k + 1 = (x : ℕ) := congrArg PNat.val hkx; omega
  · have := x.pos; omega
  · exact Subtype.ext (by change ((x : ℕ) - 1) + 1 = (x : ℕ); have := x.pos; omega)

@[simp] theorem card_pnatIcc (m : ℕ) : (pnatIcc m).card = m := by simp [pnatIcc]

/-- Exponent vectors `u : ℕ+ →₀ ℕ` supported on `pnatIcc m` with `u.degree ≤ N`. -/
def boundedSupportFinset (m N : ℕ) : Finset (ℕ+ →₀ ℕ) :=
  (((pnatIcc m).pi fun _ ↦ Finset.range (N + 1)).image fun g ↦
    ∑ x ∈ (pnatIcc m).attach, Finsupp.single x.1 (g x.1 x.2)).filter fun u ↦ u.degree ≤ N

@[simp] theorem mem_boundedSupportFinset {m N : ℕ} {u : ℕ+ →₀ ℕ} :
    u ∈ boundedSupportFinset m N ↔ u.support ⊆ pnatIcc m ∧ u.degree ≤ N := by
  rw [boundedSupportFinset, Finset.mem_filter, Finset.mem_image]; constructor
  · rintro ⟨⟨g, _, rfl⟩, hdeg⟩; refine ⟨fun y hy ↦ ?_, hdeg⟩; by_contra hy_not
    exact Finsupp.mem_support_iff.mp hy
      (sum_single_apply_eq_zero (pnatIcc m).attach Subtype.val _ fun x _ h ↦ hy_not (h ▸ x.2))
  · rintro ⟨hsupp, hdeg⟩
    refine ⟨⟨fun x _ ↦ u x, Finset.mem_pi.mpr fun x _ ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finsupp.le_degree x u).trans hdeg)), ?_⟩, hdeg⟩
    ext y; by_cases hy : y ∈ pnatIcc m
    · exact sum_single_apply_eq (pnatIcc m).attach (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun x ↦ u x.1) (Finset.mem_attach _ ⟨y, hy⟩)
    · rw [Finsupp.notMem_support_iff.mp fun h ↦ hy (hsupp h)]
      exact sum_single_apply_eq_zero (pnatIcc m).attach Subtype.val _ fun x _ h ↦ hy (h ▸ x.2)

@[simp] theorem boundedSupportFinset_zero_right (m : ℕ) : boundedSupportFinset m 0 = {0} := by
  ext u; rw [Finset.mem_singleton, mem_boundedSupportFinset, Nat.le_zero,
    Finsupp.degree_eq_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ by simp, h⟩⟩

private theorem principalSpecialization_sum_eq_of_le {R : Type*} [CommSemiring R] (m : ℕ)
    (f : QSym R) {N M : ℕ} (hNM : N ≤ M)
    (hN : ∀ u : ℕ+ →₀ ℕ, N < u.degree → MvPowerSeries.coeff u (f : MvPowerSeries ℕ+ R) = 0) :
    (∑ u ∈ boundedSupportFinset m N, MvPowerSeries.coeff u (f : MvPowerSeries ℕ+ R)) =
      ∑ u ∈ boundedSupportFinset m M, MvPowerSeries.coeff u (f : MvPowerSeries ℕ+ R) :=
  Finset.sum_subset (fun _ hu ↦ mem_boundedSupportFinset.mpr
      ⟨(mem_boundedSupportFinset.mp hu).1, (mem_boundedSupportFinset.mp hu).2.trans hNM⟩)
    fun u hu hnot ↦ hN u (lt_of_not_ge fun hle ↦
      hnot (mem_boundedSupportFinset.mpr ⟨(mem_boundedSupportFinset.mp hu).1, hle⟩))

private theorem principalSpecialization_sum_indep {R : Type*} [CommSemiring R] (m : ℕ)
    (f : QSym R) {N₁ N₂ : ℕ}
    (h₁ : ∀ u : ℕ+ →₀ ℕ, N₁ < u.degree → MvPowerSeries.coeff u (f : MvPowerSeries ℕ+ R) = 0)
    (h₂ : ∀ u : ℕ+ →₀ ℕ, N₂ < u.degree → MvPowerSeries.coeff u (f : MvPowerSeries ℕ+ R) = 0) :
    (∑ u ∈ boundedSupportFinset m N₁, MvPowerSeries.coeff u (f : MvPowerSeries ℕ+ R)) =
      ∑ u ∈ boundedSupportFinset m N₂, MvPowerSeries.coeff u (f : MvPowerSeries ℕ+ R) :=
  (principalSpecialization_sum_eq_of_le m f (le_max_left N₁ N₂) h₁).trans
    (principalSpecialization_sum_eq_of_le m f (le_max_right N₁ N₂) h₂).symm

/-- Principal specialization $R$-algebra homomorphism $\mathrm{ps}_m : \mathrm{QSym}(R) \to R$,
$f \mapsto f(1^m)$. -/
def principalSpecialization (R : Type*) [CommSemiring R] (m : ℕ) : QSym R →ₐ[R] R where
  toFun f := ∑ u ∈ boundedSupportFinset m (Classical.choose (QSym.isBoundedDegree f)),
    MvPowerSeries.coeff u (f : MvPowerSeries ℕ+ R)
  map_one' := by
    rw [principalSpecialization_sum_indep m (1 : QSym R) (N₂ := 0)
      (Classical.choose_spec (QSym.isBoundedDegree (1 : QSym R))) fun u hu ↦ by
        classical
        exact MvPowerSeries.coeff_C_of_ne_zero (fun h0 ↦ by rw [h0, map_zero] at hu; omega) 1,
      boundedSupportFinset_zero_right, Finset.sum_singleton]; exact MvPowerSeries.coeff_zero_one
  map_mul' f g := by
    classical
    set Nf := Classical.choose (QSym.isBoundedDegree f)
    set Ng := Classical.choose (QSym.isBoundedDegree g)
    have hf := Classical.choose_spec (QSym.isBoundedDegree f)
    have hg := Classical.choose_spec (QSym.isBoundedDegree g)
    rw [principalSpecialization_sum_indep m (f * g)
      (Classical.choose_spec (QSym.isBoundedDegree (f * g)))
      (fun _ hu ↦ MvPowerSeries.coeff_mul_eq_zero_of_add_lt hf hg hu)]
    change (∑ w ∈ boundedSupportFinset m (Nf + Ng), MvPowerSeries.coeff w (f.1 * g.1)) = _
    simp_rw [MvPowerSeries.coeff_mul, Finset.sum_mul, Finset.mul_sum]
    have hright : (∑ u ∈ boundedSupportFinset m Nf, ∑ v ∈ boundedSupportFinset m Ng,
        MvPowerSeries.coeff u f.1 * MvPowerSeries.coeff v g.1) =
        ∑ uv ∈ boundedSupportFinset m Nf ×ˢ boundedSupportFinset m Ng,
          MvPowerSeries.coeff uv.1 f.1 * MvPowerSeries.coeff uv.2 g.1 := by
      rw [Finset.sum_product]
    rw [Finset.sum_sigma', hright, Eq.comm]
    refine Finset.sum_bij_ne_zero
      (fun (uv : (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ)) _ _ ↦ Sigma.mk (uv.1 + uv.2) uv)
      (fun ⟨u, v⟩ huv _ ↦ by
        rw [Finset.mem_product, mem_boundedSupportFinset, mem_boundedSupportFinset] at huv
        rw [Finset.mem_sigma, mem_boundedSupportFinset, Finset.mem_antidiagonal]
        exact ⟨⟨Finsupp.support_add.trans (Finset.union_subset huv.1.1 huv.2.1),
          by rw [map_add]; exact add_le_add huv.1.2 huv.2.2⟩, rfl⟩)
      (fun _ _ _ _ _ _ heq ↦ have h2 := Sigma.ext_iff.mp heq
        Prod.ext (congrArg Prod.fst (eq_of_heq h2.2)) (congrArg Prod.snd (eq_of_heq h2.2)))
      (fun ⟨w, ⟨u, v⟩⟩ hmem hne ↦ by
        rw [Finset.mem_sigma, mem_boundedSupportFinset, Finset.mem_antidiagonal] at hmem
        have hu_deg : u.degree ≤ Nf := by
          by_contra hlt; exact hne (by rw [hf u (not_le.mp hlt), zero_mul])
        have hv_deg : v.degree ≤ Ng := by
          by_contra hlt; exact hne (by rw [hg v (not_le.mp hlt), mul_zero])
        rcases MvPowerSeries.support_subset_of_add hmem.1.1 hmem.2 with ⟨hu_s, hv_s⟩
        exact ⟨(u, v), Finset.mem_product.mpr ⟨mem_boundedSupportFinset.mpr ⟨hu_s, hu_deg⟩,
          mem_boundedSupportFinset.mpr ⟨hv_s, hv_deg⟩⟩, hne, Sigma.ext hmem.2 (heq_of_eq rfl)⟩)
      fun _ _ _ ↦ rfl
  map_zero' := by simp [MvPowerSeries.coeff_zero]
  map_add' f g := by
    set Nf := Classical.choose (QSym.isBoundedDegree f)
    set Ng := Classical.choose (QSym.isBoundedDegree g)
    have hf := Classical.choose_spec (QSym.isBoundedDegree f)
    have hg := Classical.choose_spec (QSym.isBoundedDegree g)
    have hfg : ∀ u : ℕ+ →₀ ℕ, max Nf Ng < u.degree →
        MvPowerSeries.coeff u ((f + g : QSym R) : MvPowerSeries ℕ+ R) = 0 := fun u hu ↦ by
      change MvPowerSeries.coeff u (f.1 + g.1) = 0
      rw [map_add, hf u (by omega), hg u (by omega), add_zero]
    rw [principalSpecialization_sum_indep m (f + g)
      (Classical.choose_spec (QSym.isBoundedDegree (f + g))) hfg,
      principalSpecialization_sum_eq_of_le m f (le_max_left Nf Ng) hf,
      principalSpecialization_sum_eq_of_le m g (le_max_right Nf Ng) hg, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ map_add (MvPowerSeries.coeff u) f.1 g.1
  commutes' r := by
    have hr : ∀ u : ℕ+ →₀ ℕ, 0 < u.degree →
        MvPowerSeries.coeff u ((algebraMap R (QSym R) r : QSym R) : MvPowerSeries ℕ+ R) = 0 :=
      fun u hu ↦ by
        change MvPowerSeries.coeff u (MvPowerSeries.C r) = 0
        exact MvPowerSeries.coeff_C_of_ne_zero (fun h0 ↦ by rw [h0, map_zero] at hu; omega) r
    rw [principalSpecialization_sum_indep m (algebraMap R (QSym R) r) (N₂ := 0)
      (Classical.choose_spec (QSym.isBoundedDegree (algebraMap R (QSym R) r))) hr,
      boundedSupportFinset_zero_right, Finset.sum_singleton]; exact MvPowerSeries.coeff_zero_C r

theorem principalSpecialization_eq_sum_of_bound {R : Type*} [CommSemiring R] (m : ℕ)
    (f : QSym R) {N : ℕ}
    (hN : ∀ u : ℕ+ →₀ ℕ, N < u.degree → MvPowerSeries.coeff u (f : MvPowerSeries ℕ+ R) = 0) :
    principalSpecialization R m f =
      ∑ u ∈ boundedSupportFinset m N, MvPowerSeries.coeff u (f : MvPowerSeries ℕ+ R) :=
  principalSpecialization_sum_indep m f (Classical.choose_spec (QSym.isBoundedDegree f)) hN

@[simp] theorem principalSpecialization_monomialQSym (R : Type*) [CommSemiring R] (m : ℕ)
    {n : ℕ} (α : Composition n) :
    principalSpecialization R m (monomialQSym R α) = ((Nat.choose m α.length : ℕ) : R) := by
  classical
  have hbound : ∀ u : ℕ+ →₀ ℕ, n < u.degree →
      MvPowerSeries.coeff u (monomialQSym R α : MvPowerSeries ℕ+ R) = 0 := fun u hu ↦ by
    rw [coeff_monomialQSym, ite_eq_right_iff]; intro hsupp
    have hdeg : u.degree = n := by rw [← sum_suppVals u, hsupp, α.blocks_sum]
    omega
  rw [principalSpecialization_eq_sum_of_bound m _ hbound]
  simp_rw [coeff_monomialQSym]; rw [Finset.sum_boole]; congr 1
  have hcard : ((boundedSupportFinset m n).filter fun u ↦ suppVals u = α.blocks).card =
      ((pnatIcc m).powersetCard α.length).card := by
    refine Finset.card_bij (fun u _ ↦ u.support)
      (fun u hu ↦ by
        rw [Finset.mem_filter, mem_boundedSupportFinset] at hu
        rw [Finset.mem_powersetCard, ← length_suppVals u, hu.2, Composition.blocks_length]
        exact ⟨hu.1.1, rfl⟩)
      (fun u₁ hu₁ u₂ hu₂ hsupp ↦ by
        rw [Finset.mem_filter] at hu₁ hu₂
        have hmap : (u₁.support.sort (· ≤ ·)).map u₁ = (u₁.support.sort (· ≤ ·)).map u₂ := by
          simpa [suppVals_def, hsupp] using hu₁.2.trans hu₂.2.symm
        ext x; by_cases hx : x ∈ u₁.support
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((u₁.support.mem_sort (· ≤ ·)).mpr hx)
          have hget := congrArg (fun l : List ℕ ↦ l[k]?) hmap
          simp only [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some,
            Option.some.injEq] at hget; exact hget
        · rw [Finsupp.notMem_support_iff.mp hx, Finsupp.notMem_support_iff.mp (hsupp ▸ hx)])
      fun s hs ↦ by
        rw [Finset.mem_powersetCard] at hs
        have himg : (finsuppOfComp α (s.orderEmbOfFin hs.2)).support = s := by
          rw [support_finsuppOfComp (s.orderEmbOfFin hs.2).strictMono]
          simp only [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ,
            Finset.range_orderEmbOfFin]
        exact ⟨finsuppOfComp α (s.orderEmbOfFin hs.2), by
          rw [Finset.mem_filter, mem_boundedSupportFinset, himg,
            suppVals_finsuppOfComp (s.orderEmbOfFin hs.2).strictMono, degree_finsuppOfComp]
          exact ⟨⟨hs.1, le_rfl⟩, rfl⟩, himg⟩
  rw [hcard, Finset.card_powersetCard, card_pnatIcc]

@[simp] theorem principalSpecialization_monomialSubsetQSym (R : Type*) [CommSemiring R] (m : ℕ)
    {n : ℕ} (hn : 0 < n) {E : Finset ℕ} (hE : E ⊆ Finset.Icc 1 (n - 1)) :
    principalSpecialization R m (monomialSubsetQSym R n E) =
      ((Nat.choose m (E.card + 1) : ℕ) : R) := by
  rw [monomialSubsetQSym_pos R hn, principalSpecialization_monomialQSym,
    length_subsetToComp_of_subset hn hE]

private theorem sum_range_choose_mul_choose_add (a m b : ℕ) :
    (∑ r ∈ Finset.range (a + 1), a.choose r * m.choose (r + b)) = (m + a).choose (a + b) := by
  rw [add_comm m a, Nat.add_choose_eq a m (a + b),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ a.choose i * m.choose j)]
  have hsub : (∑ i ∈ Finset.range (a + b + 1), a.choose i * m.choose (a + b - i)) =
      ∑ i ∈ Finset.range (a + 1), a.choose i * m.choose (a + b - i) := by
    rw [Eq.comm]; refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hnot ↦ ?_
    rw [Finset.mem_range] at hnot; rw [Nat.choose_eq_zero_of_lt (not_lt.mp hnot), zero_mul]
  rw [hsub, ← Finset.sum_range_reflect (fun i ↦ a.choose i * m.choose (a + b - i)) (a + 1)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [Finset.mem_range, Nat.lt_succ_iff] at hr
  rw [show a + 1 - 1 - r = a - r by omega, Nat.choose_symm hr,
    show a + b - (a - r) = r + b by omega]

theorem principalSpecialization_fundamentalSubsetQSym_zero (R : Type*) [CommSemiring R]
    (m : ℕ) (E : Finset ℕ) : principalSpecialization R m (fundamentalSubsetQSym R 0 E) = 1 := by
  rw [fundamentalSubsetQSym_zero, map_one]

/-- Principal specialization: $F_{n, E}(1^m) = \binom{m + n - 1 - |E|}{n} \cdot 1_R$. -/
@[simp] theorem principalSpecialization_fundamentalSubsetQSym (R : Type*) [CommSemiring R] (m : ℕ)
    {n : ℕ} (hn : 0 < n) {E : Finset ℕ} (hE : E ⊆ Finset.Icc 1 (n - 1)) :
    principalSpecialization R m (fundamentalSubsetQSym R n E) =
      ((Nat.choose (m + n - 1 - E.card) n : ℕ) : R) := by
  rw [fundamentalSubsetQSym_eq_sum_monomialSubsetQSym R hn hE, map_sum]
  set U := Finset.Icc 1 (n - 1)
  have hterm : ∀ L ∈ U.powerset.filter (E ⊆ ·),
      principalSpecialization R m (monomialSubsetQSym R n L) =
        ((Nat.choose m (L.card + 1) : ℕ) : R) := fun L hL ↦
    principalSpecialization_monomialSubsetQSym R m hn
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hL).1)
  rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum]; congr 1
  have hbij : (∑ L ∈ U.powerset with E ⊆ L, m.choose (L.card + 1)) =
      ∑ S ∈ (U \ E).powerset, m.choose (S.card + (E.card + 1)) := by
    have hcongr : (∑ L ∈ U.powerset with E ⊆ L, m.choose (L.card + 1)) =
        ∑ L ∈ U.powerset with E ⊆ L, m.choose ((L \ E).card + (E.card + 1)) :=
      Finset.sum_congr rfl fun L hL ↦ by
        rw [show L.card + 1 = (L \ E).card + (E.card + 1) by
          rw [← Finset.card_sdiff_add_card_eq_card (Finset.mem_filter.mp hL).2]; omega]
    exact hcongr.trans
      (sum_powerset_filter_sdiff_image hE fun S ↦ m.choose (S.card + (E.card + 1)))
  rw [hbij, Finset.sum_powerset_apply_card (fun k ↦ m.choose (k + (E.card + 1)))]
  have hcard : (U \ E).card = n - 1 - E.card := by rw [Finset.card_sdiff_of_subset hE]; simp [U]
  have hE_le : E.card ≤ n - 1 := (Finset.card_le_card hE).trans_eq (by simp [U])
  rw [hcard]; simp_rw [smul_eq_mul]
  rw [sum_range_choose_mul_choose_add (n - 1 - E.card) m (E.card + 1),
    show m + (n - 1 - E.card) = m + n - 1 - E.card by omega,
    show n - 1 - E.card + (E.card + 1) = n by omega]

/-! ### Concrete $n = 4$ Sanity Checks -/

/-- For $n = 4$ and $E = \{1, 3\}$, $F_{4, \{1, 3\}} = M_{4, \{1, 3\}} + M_{4, \{1, 2, 3\}}$. -/
theorem fundamentalSubsetQSym_four_one_three (R : Type*) [CommSemiring R] :
    fundamentalSubsetQSym R 4 ({1, 3} : Finset ℕ) =
      monomialSubsetQSym R 4 ({1, 3} : Finset ℕ) +
        monomialSubsetQSym R 4 ({1, 2, 3} : Finset ℕ) := by
  rw [fundamentalSubsetQSym_eq_sum_monomialSubsetQSym R (by decide : 0 < 4) (by decide)]
  rw [show ((Finset.Icc 1 (4 - 1)).powerset.filter ({1, 3} ⊆ ·)) = {{1, 3}, {1, 2, 3}} by decide,
    Finset.sum_pair (by decide)]

/-- For $n = 4$ and $E = \{1, 3\}$, $F_{4, \{1, 3\}}(1^m) = \binom{m + 1}{4} \cdot 1_R$. -/
theorem principalSpecialization_fundamentalSubsetQSym_four_one_three (R : Type*) [CommSemiring R]
    (m : ℕ) :
    principalSpecialization R m (fundamentalSubsetQSym R 4 ({1, 3} : Finset ℕ)) =
      ((Nat.choose (m + 1) 4 : ℕ) : R) := by
  rw [principalSpecialization_fundamentalSubsetQSym R m (by decide : 0 < 4) (by decide)]; rfl

end Quasisymmetric

end PaperLib

end
